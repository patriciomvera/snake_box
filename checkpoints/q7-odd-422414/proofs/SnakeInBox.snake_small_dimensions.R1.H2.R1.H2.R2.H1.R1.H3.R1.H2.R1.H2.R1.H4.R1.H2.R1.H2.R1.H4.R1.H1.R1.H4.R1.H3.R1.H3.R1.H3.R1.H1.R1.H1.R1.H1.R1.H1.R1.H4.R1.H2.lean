import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H1_R1_H4_R1_H3_R1_H3_R1_H3_R1_H1_R1_H1_R1_H1_R1_H1_R1_H4_R1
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
private def s1779136 : Store4 := (node (node (node (node (node (lf 155655) (lf 97318524477583) (lf 1558296054712582170) (lf 3457359)) (node (lf 113811198697611) (lf 16711688373) (lf 135805324288199) (lf 9663922192)) (node (lf 10805780631) (lf 14564270217) (lf 1974385) (lf 1335386)) (node (lf 417827) (lf 123709085556881) (lf 1958111) (lf 15033172058))) (node (node (lf 13355835527) (lf 62126769446929) (lf 139103322218701) (lf 3375457)) (node (lf 7674638247921714299016) (lf 68723570810909) (lf 66528037642281) (lf 100065759117336)) (node (lf 33537051025429) (lf 128656552321162) (lf 203417436569650) (lf 123156980039726)) (node (lf 100617059377319) (lf 7852466261) (lf 3490059) (lf 16644874360))) (node (node (lf 80396297311661228071944203) (lf 12282405043) (lf 12986944727638820388896) (lf 3506539)) (node (lf 29139004497941) (lf 1679561) (lf 9224444023324234498218) (lf 10469720092)) (node (lf 1318945) (lf 1695823) (lf 16712130775) (lf 126456051843126)) (node (lf 11879653513) (lf 8191327264458147414166) (lf 3522847) (lf 11879653513))) (node (node (lf 918828891648401546) (lf 16577388723) (lf 1053968771944571042) (lf 3408249)) (node (lf 118207768879239) (lf 127007486173319) (lf 139104127393965) (lf 15033171998)) (node (lf 53330676293661) (lf 44535523123217) (lf 2072701) (lf 138551351017536)) (node (lf 4094042157) (lf 123709622509781) (lf 3244349) (lf 4094042157)))) (node (node (node (lf 1335431) (lf 131403384938639) (lf 53332555817037) (lf 3424599)) (node (lf 26939175854093) (lf 1116992775226982552) (lf 9076870068535266394278) (lf 105562780467216)) (node (lf 50029859676187) (lf 50033081294923) (lf 1657386792259289136) (lf 15704809578)) (node (lf 1859747) (lf 8855378520966094717072) (lf 3195139) (lf 16107044954))) (node (node (lf 7305658333200028598407) (lf 132503030849709) (lf 139103053652125) (lf 3490145)) (node (lf 3422724115) (lf 532527) (lf 9150666052579048063144) (lf 10201284632)) (node (lf 85837127663781805736230924) (lf 6241787981) (lf 8389599349) (lf 128654538260526)) (node (lf 100617059360903) (lf 14832836821) (lf 3490065) (lf 136354877866086))) (node (node (lf 11476787339) (lf 1482805) (lf 123710025113761) (lf 3441009)) (node (lf 17044108140563) (lf 125358554317000) (lf 1941613) (lf 131951865233436)) (node (lf 53328528793629) (lf 1504246261309030414) (lf 16577650871) (lf 138550679928886)) (node (lf 1400875) (lf 9076798001593970114710) (lf 3260709) (lf 1400875))) (node (node (lf 43431850270727) (lf 100617327796375) (lf 860261) (lf 3506553)) (node (lf 819738705199775878) (lf 1035945575462789254) (lf 9298226494919463764140) (lf 15704342558)) (node (lf 53330676293649) (lf 62127843418129) (lf 1711436585662906428) (lf 13825163342)) (node (lf 15906218155) (lf 136904298930391) (lf 3547567) (lf 15906218155)))) (node (node (node (lf 89070240874630) (lf 1071953480082833550) (lf 68725718605853) (lf 3359067)) (node (lf 44533509398541) (lf 16845791387) (lf 9076870067985174806694) (lf 15369109520)) (node (lf 50029859659787) (lf 50033081278475) (lf 132507057660081) (lf 16912449571)) (node (lf 1482915) (lf 6107603027) (lf 3326211) (lf 126458870415456))) (node (node (lf 110510650499207) (lf 132504104607919) (lf 15101321423) (lf 3424615)) (node (lf 10403111059) (lf 385055) (lf 1925227) (lf 136349643374616)) (node (lf 990879889489084564) (lf 14832738507) (lf 8389566517) (lf 105565330604086)) (node (lf 8486285992611741450374) (lf 1761367) (lf 3244315) (lf 138554169589866))) (node (node (lf 13624500363) (lf 1482931) (lf 123709622460577) (lf 3359091)) (node (lf 30238247673863) (lf 56630687899719) (lf 68727060930605) (lf 1335326)) (node (lf 35736342749201) (lf 114912858267791) (lf 206716307144792) (lf 12885639232)) (node (lf 15772000427) (lf 66526426882121) (lf 3309867) (lf 15772000427))) (node (node (lf 43432789794827) (lf 16711606453) (lf 1941733) (lf 3375485)) (node (lf 1253401) (lf 7047159881) (lf 16175194319) (lf 11677319203)) (node (lf 106113677861009) (lf 123709085573325) (lf 139105000128748) (lf 131955220676686)) (node (lf 1433647) (lf 9150593986187843240088) (lf 3293509) (lf 1433647)))) (node (node (node (lf 9597689991) (lf 62126769446959) (lf 68725718491165) (lf 3490139)) (node (lf 88520417992845) (lf 16778674330) (lf 62129454243881) (lf 85772107743256)) (node (lf 10537361547) (lf 129206509461643) (lf 1085498367919390896) (lf 11677491246)) (node (lf 1876141) (lf 14228807826) (lf 3514795) (lf 138553498501216))) (node (node (lf 1138699) (lf 106114751733905) (lf 1585320401323098192) (lf 3359083)) (node (lf 14161240211) (lf 12953452704) (lf 1630362445917274154) (lf 95667980976156)) (node (lf 2080595991) (lf 14027432077) (lf 1135043461982748852) (lf 12214550582)) (node (lf 11879653543) (lf 1540278906820018198) (lf 3359007) (lf 11879653543))) (node (node (lf 42333143965709) (lf 1499191) (lf 1013431976446263456) (lf 3506547)) (node (lf 47830836371463) (lf 118211393167559) (lf 130307900154029) (lf 548894)) (node (lf 35736342732825) (lf 8781650092566125297806) (lf 1121531563521933528) (lf 126456722931776)) (node (lf 8633859947400709554314) (lf 66526426865689) (lf 3277107) (lf 8633859947400709554314))) (node (node (lf 96216999387275) (lf 12282306713) (lf 1612345848116297798) (lf 3473789)) (node (lf 10330320810210796666888) (lf 15638012103) (lf 16040943791) (lf 12885426211)) (node (lf 864779649611399312) (lf 132506252353743) (lf 2056431) (lf 126458199326806)) (node (lf 3154436111) (lf 51133398278219) (lf 3457357) (lf 3154436111))))) (node (node (node (node (lf 9518817198302440800262) (lf 96218744414351) (lf 1558295504352788506) (lf 3490127)) (node (lf 113811198697607) (lf 12953395353) (lf 135805324288167) (lf 10939924496)) (node (lf 14563942553) (lf 15638012041) (lf 1657386792527921232) (lf 15033720928)) (node (lf 1368227) (lf 132506252353737) (lf 137455464202462) (lf 1876058))) (node (node (lf 11208417415) (lf 91880723694654925561987088) (lf 123709890863261) (lf 3408225)) (node (lf 7674638256168252850316) (lf 68723570745373) (lf 62129453998121) (lf 105563317338136)) (node (lf 51131384569877) (lf 1679437) (lf 203417436438578) (lf 11677769774)) (node (lf 96218610196615) (lf 14564368595) (lf 3326221) (lf 16913309820))) (node (node (lf 9597722763) (lf 12148170899) (lf 123710025212113) (lf 3285391)) (node (lf 46731190542357) (lf 1745097) (lf 9224444023324234301610) (lf 123155772080156)) (node (lf 18144022470681) (lf 1504246261309063238) (lf 16712130743) (lf 128655075131446)) (node (lf 15637815465) (lf 9076798002144061571222) (lf 3178789) (lf 15637815465))) (node (node (lf 918828892453707914) (lf 12282290327) (lf 126459139874978) (lf 3424633)) (node (lf 118209782161559) (lf 127008023044231) (lf 9298240007368016167116) (lf 827422)) (node (lf 35736342700049) (lf 62128917192783) (lf 68727329366109) (lf 16643981379)) (node (lf 90673421238059478307651596) (lf 136903762043093) (lf 3277117) (lf 90673421238059478307651596)))) (node (node (node (lf 1204363) (lf 792729753094504590) (lf 68725987057755) (lf 3473751)) (node (lf 44531361898509) (lf 1116998272785121432) (lf 8781695141208057757862) (lf 113259361976336)) (node (lf 50029725442067) (lf 58829174317131) (lf 132507192107217) (lf 16107462768)) (node (lf 10773348927599370633250) (lf 1728595) (lf 3227907) (lf 16643981402))) (node (node (lf 13745036271623) (lf 106114751783081) (lf 1008927826794610844) (lf 3514795)) (node (lf 1812127763) (lf 532511) (lf 8855486620552901755048) (lf 123155503644696)) (node (lf 88521223397517) (lf 5436448781) (lf 8121131093) (lf 131953073193006)) (node (lf 127005875364007) (lf 16443449557) (lf 3522833) (lf 138553901154406))) (node (node (lf 13624270987) (lf 7852171315) (lf 123709890961617) (lf 3457393)) (node (lf 17044108140551) (lf 1630279) (lf 68727060930667) (lf 136349911810076)) (node (lf 18144022437905) (lf 1504245711217672206) (lf 1117028512710705334) (lf 12885450816)) (node (lf 10994466657705893576714) (lf 1777753) (lf 3309861) (lf 10994466657705893576714))) (node (node (lf 25840603766799) (lf 1107986125593821334) (lf 958565) (lf 3539321)) (node (lf 963853893275631750) (lf 1035945575865442438) (lf 9298240007367613317292) (lf 16107044894)) (node (lf 106113677893785) (lf 62128917192777) (lf 1711436585126035516) (lf 123159127523406)) (node (lf 11879686285) (lf 136903762043081) (lf 3178821) (lf 11879686285)))) (node (node (node (lf 1105927) (lf 1071952929991475342) (lf 68725987057741) (lf 3391835)) (node (lf 82208726765350394861289480) (lf 16845725851) (lf 1908841) (lf 131951059927056)) (node (lf 10404098780955983101962) (lf 58829174300683) (lf 132506789224625) (lf 16912769148)) (node (lf 1417385) (lf 6107619411) (lf 3350935) (lf 128657893703776))) (node (node (lf 756688309946753158) (lf 132503030849681) (lf 14967038159) (lf 3457383)) (node (lf 12013723795) (lf 1581121) (lf 59930565173323) (lf 138548666662936)) (node (lf 990879889489084556) (lf 15906480331) (lf 68727597867093) (lf 12214362166)) (node (lf 8486322021408760414342) (lf 1540279456911474758) (lf 3277083) (lf 136355548954736))) (node (node (lf 7453250302387237781643) (lf 16443154611) (lf 1013431976714764496) (lf 3391859)) (node (lf 47830433718279) (lf 56630687948871) (lf 139104396091627) (lf 11677319198)) (node (lf 53328528793617) (lf 8781650092566125297862) (lf 206716307046488) (lf 123158187999296)) (node (lf 11745452171) (lf 48934106505241) (lf 3326251) (lf 11745452171))) (node (node (lf 43433863667727) (lf 12953510057) (lf 2007269) (lf 3391869)) (node (lf 13745439023113) (lf 99135754527527676485877768) (lf 16175194287) (lf 11678277678)) (node (lf 123705863905425) (lf 132505178595533) (lf 139105000128732) (lf 136353267253326)) (node (lf 3288719403) (lf 9150562459341049888920) (lf 3342661) (lf 3288719403)))) (node (node (node (lf 11208302727) (lf 62125695688721) (lf 105181121517887267174711324) (lf 3539291)) (node (lf 114908697059469) (lf 16778608794) (lf 66527500755017) (lf 10200793112)) (node (lf 85772310036618) (lf 128656686547147) (lf 1085498367650955440) (lf 113261375242286)) (node (lf 1026919682631073954) (lf 1744981) (lf 3547567) (lf 15436914790))) (node (node (lf 1812045835) (lf 132504104607913) (lf 1585320401323098144) (lf 3391851)) (node (lf 14161436819) (lf 614467) (lf 1630361895557480490) (lf 100066027552796)) (node (lf 2080595983) (lf 15906611405) (lf 1117027413064843444) (lf 123157516910646)) (node (lf 1384615) (lf 135804250415303) (lf 3408159) (lf 1384615))) (node (node (lf 9887797121271134814221) (lf 3691405335) (lf 1013430876934635680) (lf 3539315)) (node (lf 47832447049751) (lf 127008023060679) (lf 139104396091597) (lf 13825064990)) (node (lf 53328528777241) (lf 8781650092566125265038) (lf 16980599019) (lf 128655746220096)) (node (lf 1417261) (lf 53332287234073) (lf 3309875) (lf 1417261))) (node (node (lf 96216999387271) (lf 16711606441) (lf 1612345848116297766) (lf 3506557)) (node (lf 10330573015638421454868) (lf 14564335817) (lf 16040911055) (lf 12886237248)) (node (lf 1008894837687255184) (lf 123709085573265) (lf 2056415) (lf 131955757547606)) (node (lf 97318524510375) (lf 51133398212635) (lf 3359055) (lf 97318524510375))))) (node (node (node (node (lf 1138823) (lf 131403384971431) (lf 1810525) (lf 3359063)) (node (lf 927820697673220230) (lf 16711688361) (lf 128108608413863) (lf 95667175669776)) (node (lf 14563877001) (lf 8560262142083443769480) (lf 1657386792527921200) (lf 1876131)) (node (lf 1400995) (lf 132505178546321) (lf 3162371) (lf 15435874394))) (node (node (lf 13355901063) (lf 106114751783085) (lf 139103322218653) (lf 3440993)) (node (lf 7674638256168252833928) (lf 11658630518499183001628) (lf 136905372803303) (lf 113259898847256)) (node (lf 85837127663781805736280084) (lf 7315497035) (lf 203416228479026) (lf 15369355310)) (node (lf 127005338443943) (lf 14832804051) (lf 3211535) (lf 128658296356966))) (node (node (lf 10403029131) (lf 12282388627) (lf 123710025212065) (lf 3375473)) (node (lf 954862087250813074) (lf 1745101) (lf 9224435015574619766954) (lf 15369207836)) (node (lf 18144022470673) (lf 12322785372643846045710) (lf 16577781975) (lf 131953610063926)) (node (lf 1384585) (lf 9076770979996205891734) (lf 3195173) (lf 1384585))) (node (node (lf 918828892453732493) (lf 16577388711) (lf 128658163130530) (lf 3449251)) (node (lf 118209782145171) (lf 963883583378350214) (lf 9298240007368016167084) (lf 1875998)) (node (lf 53328528744465) (lf 53331750412305) (lf 1711436585663037532) (lf 16912449603)) (node (lf 11879686315) (lf 119311441764505) (lf 3350935) (lf 11879686315)))) (node (node (node (lf 1335435) (lf 1071953480082866342) (lf 53332555816989) (lf 3490135)) (node (lf 26939175837705) (lf 12013887643) (lf 9076843046387410583718) (lf 9664413712)) (node (lf 50029725442059) (lf 58829979623499) (lf 132507057856721) (lf 16643981347)) (node (lf 1384611) (lf 50033618231379) (lf 3260675) (lf 16912449626))) (node (node (lf 22541666230281) (lf 132503030849705) (lf 1135028616360984732) (lf 3359079)) (node (lf 5570453523) (lf 450607) (lf 9150634525732254580904) (lf 15369175064)) (node (lf 121506840682651) (lf 100344827939109294114947084) (lf 8121131061) (lf 136351119769646)) (node (lf 127005338427527) (lf 16443482325) (lf 3490073) (lf 131957099724906))) (node (node (lf 11476885643) (lf 7852236853) (lf 123709890961569) (lf 3482023)) (node (lf 30238650343447) (lf 47834058006599) (lf 68726792478765) (lf 138548935098396)) (node (lf 35736342749209) (lf 114912858300559) (lf 1693419988130267224) (lf 113262583201856)) (node (lf 11745468587) (lf 66526963769431) (lf 3326245) (lf 11745468587))) (node (node (lf 43432789811215) (lf 12953510069) (lf 1876195) (lf 3187075)) (node (lf 963870386017198226) (lf 5436416071) (lf 16175194347) (lf 16643981342)) (node (lf 106113677893777) (lf 62127843385361) (lf 139104664527069) (lf 15369617486)) (node (lf 15906250925) (lf 119311441666201) (lf 3227973) (lf 15906250925)))) (node (node (node (lf 4764852231) (lf 1450033) (lf 68725987057693) (lf 3440987)) (node (lf 82209907356971112272592904) (lf 11946770586) (lf 66528037642343) (lf 136349106503696)) (node (lf 10404368998033136959498) (lf 58829979607051) (lf 1085498367919587536) (lf 100067235512366)) (node (lf 1482921) (lf 50033618214931) (lf 3449251) (lf 131956428636256))) (node (node (lf 900812294652502150) (lf 106114751766673) (lf 123160269340878) (lf 3506535)) (node (lf 14161207443) (lf 1441187618913386528) (lf 1630362445917470794) (lf 10469228572)) (node (lf 990878240020267148) (lf 14832771277) (lf 68727597867061) (lf 113261912113206)) (node (lf 3288670247) (lf 1540279456911474710) (lf 3490077) (lf 138554572243056))) (node (node (lf 15944059559947) (lf 1482901) (lf 1013431976714764448) (lf 3424627)) (node (lf 47832447000599) (lf 47834057990151) (lf 132507057873069) (lf 12214255646)) (node (lf 53330676293663) (lf 8191291231262545068174) (lf 16712114393) (lf 12885729344)) (node (lf 15772016811) (lf 66526426882073) (lf 3522861) (lf 15772016811))) (node (node (lf 81605370723237347941498886) (lf 12953510041) (lf 1892455) (lf 3416479)) (node (lf 48929945346069) (lf 14027399367) (lf 16040943847) (lf 12214255651)) (node (lf 123708011454617) (lf 123709085573321) (lf 139105000063196) (lf 138552290541646)) (node (lf 3288719399) (lf 9150593986187843141784) (lf 3375433) (lf 3288719399)))) (node (node (node (lf 10134610055) (lf 62125695672337) (lf 139103322218709) (lf 3244381)) (node (lf 114909770817679) (lf 137450900242586) (lf 66527500754985) (lf 10939990040)) (node (lf 1286173) (lf 113263389532298) (lf 1085497268139327664) (lf 117659421818926)) (node (lf 1368103) (lf 6241820755) (lf 3383707) (lf 15705350250))) (node (node (lf 5033385995) (lf 1466419) (lf 1585320401323032608) (lf 3441003)) (node (lf 7748434236364146507923) (lf 680003) (lf 138004481728683) (lf 105563585773596)) (node (lf 2080563215) (lf 14832738445) (lf 1135041811574325428) (lf 12214640694)) (node (lf 15637749927) (lf 135804250415255) (lf 3440927) (lf 15637749927))) (node (node (lf 95118293082253) (lf 12282388647) (lf 1859683) (lf 3252619)) (node (lf 100615582834835) (lf 127008023109831) (lf 139104396091565) (lf 14362001438)) (node (lf 35736342732817) (lf 8781650092016033906830) (lf 2072827) (lf 131954281152576)) (node (lf 3288703019) (lf 66526963769369) (lf 3326259) (lf 3288703019))) (node (node (lf 113809185431687) (lf 16711606425) (lf 1612345848116068390) (lf 3539325)) (node (lf 10330573015638421454856) (lf 15638077641) (lf 16040911023) (lf 13825761358)) (node (lf 1008911880453030032) (lf 132505178595473) (lf 2023663) (lf 136353804124246)) (node (lf 97318524510351) (lf 1558296054712647754) (lf 3408207) (lf 97318524510351))))) (node (node (node (node (lf 1204359) (lf 131403384971407) (lf 53332555817045) (lf 3408215)) (node (lf 1187857) (lf 16711688345) (lf 9076870068535266394310) (lf 100065222246416)) (node (lf 1269787) (lf 1663051) (lf 1657386792527724592) (lf 15436374118)) (node (lf 1466531) (lf 132506252353681) (lf 3187075) (lf 15704342618))) (node (node (lf 13356032135) (lf 97318524526737) (lf 139103053717661) (lf 3473761)) (node (lf 1204243) (lf 532535) (lf 132506789404873) (lf 117657945423896)) (node (lf 85837127663781805736280076) (lf 5167996941) (lf 2007157) (lf 126455514972206)) (node (lf 127005875314855) (lf 16443416787) (lf 3244303) (lf 131956831289446))) (node (node (lf 10403045515) (lf 819754100241744018) (lf 123710025179297) (lf 3408241)) (node (lf 1237015) (lf 1876173) (lf 9224444022773874507946) (lf 126454307012636)) (node (lf 35736342749213) (lf 1504246261309063182) (lf 16577781943) (lf 136351656640566)) (node (lf 1908905) (lf 9076798002144061472918) (lf 3227941) (lf 1908905))) (node (node (lf 1171471) (lf 16577388695) (lf 827491) (lf 3473785)) (node (lf 118209782145159) (lf 1035941177416278150) (lf 8855504637150434525356) (lf 15435874334)) (node (lf 53330676293657) (lf 62127843434513) (lf 1711436585663037500) (lf 117661569302606)) (node (lf 11611234445) (lf 123709622509769) (lf 3522881) (lf 11611234445)))) (node (node (node (lf 1335443) (lf 1071953480082866318) (lf 68725718605901) (lf 3539287)) (node (lf 44531361882121) (lf 16845791403) (lf 9076870068535266164902) (lf 123154966773776)) (node (lf 50029859659795) (lf 58829979639883) (lf 132507057856689) (lf 16644333688)) (node (lf 1417379) (lf 5839167571) (lf 3293443) (lf 15369764960))) (node (node (lf 40133852274697) (lf 106114751783057) (lf 15101321431) (lf 3408231)) (node (lf 12013707411) (lf 450591) (lf 9150666052578913616040) (lf 131951596797976)) (node (lf 720662262378037388) (lf 14027432139) (lf 8389566549) (lf 138550143057966)) (node (lf 127005875298439) (lf 14832803989) (lf 3522841) (lf 136355146301546))) (node (node (lf 13624369291) (lf 11363716799950764785684) (lf 123709890896033) (lf 3506545)) (node (lf 47830836387863) (lf 56630151028807) (lf 68727060930637) (lf 286750)) (node (lf 53328528793625) (lf 131405666967751) (lf 206716307144808) (lf 117660629778496)) (node (lf 11611234443) (lf 53332287348761) (lf 3162411) (lf 11611234443))) (node (node (lf 43433863553039) (lf 12282405017) (lf 1908965) (lf 3219847)) (node (lf 963870386017198214) (lf 7047028807) (lf 16175194343) (lf 16912449566)) (node (lf 123708011454621) (lf 62128917192721) (lf 1139548161054703836) (lf 126457662455886)) (node (lf 1062946280693907596) (lf 123709622493337) (lf 3260741) (lf 1062946280693907596)))) (node (node (node (lf 79187223900077411688054791) (lf 62125695688745) (lf 68725718556701) (lf 3473755)) (node (lf 82209907429036952849072136) (lf 16778674346) (lf 62129454243913) (lf 138548129792016)) (node (lf 10537361555) (lf 99739700883462732043010058) (lf 1085498367919587504) (lf 105564793733166)) (node (lf 1482925) (lf 6107586579) (lf 3482023) (lf 136354475212896))) (node (node (lf 900812294652559497) (lf 132504104607917) (lf 1843297) (lf 3539303)) (node (lf 12013756563) (lf 12953460897) (lf 1630362445917470762) (lf 10940022812)) (node (lf 990879889489035404) (lf 15906513101) (lf 136905641074869) (lf 117659958689846)) (node (lf 7046832169) (lf 1540279456911376406) (lf 3522845) (lf 138555109113976))) (node (node (lf 24740957921293) (lf 2007221) (lf 1013431976714698912) (lf 3473779)) (node (lf 47830836371475) (lf 56630151012359) (lf 139104127639725) (lf 12885426206)) (node (lf 18143888220177) (lf 8781587041621250719886) (lf 16712016089) (lf 15369502784)) (node (lf 15771984011) (lf 53332287332377) (lf 3211569) (lf 15771984011))) (node (node (lf 81605370723245044522893318) (lf 16711688375) (lf 57731273482311) (lf 3441021)) (node (lf 48929945329673) (lf 14564270279) (lf 16040943823) (lf 12215148598)) (node (lf 123708011454609) (lf 132505178595529) (lf 2056439) (lf 123159664394326)) (node (lf 3288719375) (lf 9150593986187708924056) (lf 3342667) (lf 3288719375)))) (node (node (node (lf 11208351879) (lf 62125695639569) (lf 123709890928797) (lf 3318163)) (node (lf 114910844559501) (lf 68723839311901) (lf 66528037642313) (lf 95667712540696)) (node (lf 15944730714125) (lf 1053955576194228362) (lf 203417436569682) (lf 11677679662)) (node (lf 30239321546759) (lf 5704933397) (lf 3408135) (lf 16108003440))) (node (node (lf 5033517067) (lf 11289650596080848748562) (lf 1585320401054597152) (lf 3457387)) (node (lf 15944596496403) (lf 11953940565911115726914) (lf 9224444023324234498250) (lf 113260167282716)) (node (lf 10551681742394114621454) (lf 15906480269) (lf 16712130791) (lf 15369420854)) (node (lf 1450153) (lf 9076798002144061571270) (lf 3473695) (lf 1450153))) (node (node (lf 918820095555379338) (lf 12282388631) (lf 7181492323) (lf 3375481)) (node (lf 100615582834823) (lf 118211393151111) (lf 132507057627309) (lf 737310)) (node (lf 53328528777233) (lf 1712209) (lf 2056427) (lf 136352327729216)) (node (lf 3020251149) (lf 66526426767385) (lf 3522869) (lf 3020251149))) (node (node (lf 113811198713999) (lf 12953493657) (lf 1612345298024710182) (lf 3383707)) (node (lf 10330573015638421438472) (lf 15638143177) (lf 16040714415) (lf 14362632278)) (node (lf 352291) (lf 132506252353741) (lf 2023647) (lf 138552827412566)) (node (lf 131403519221931) (lf 1558296054712647706) (lf 3440975) (lf 131403519221931))))))
set_option maxRecDepth 65536 in
private def prog0 : Prog := (q (q (q (q (q (q (q (q (q (w 0x1ee610d82210e2d 0x1ee434282190d11 0x18b23dcc5090433 0x19fc2dc47bb8cfe) (w 0x1e541ee86ae8b73 0xaac37646af8f66 0x153c2cb86668f7b 0x166c2f347bf8c66)) (q (w 0x1f0633286628bcf 0x1f0e33186650c91 0xb223e2c54f0a12 0xa9c38a43ed87da) (w 0x199431247c78552 0x10fc3e5c6630f93 0x14223e7c5510f9b 0x12542a647d18442))) (q (q (w 0x165433185508fa7 0x1f5e3dd865e8fab 0x1f6624a87d308f2 0x11ea319c5970c65) (w 0x6f425747bf8f7e 0x1f7633f86448fb7 0x16a22cdc59b0b81 0x170632785a98c56)) (q (w 0xd723efc1d50425 0xb2c1ad47e18596 0x1f960ea86d28fc7 0x1cc639882af0dad) (w 0x1ee2070c0e1078d 0x54434747b9892a 0x1214256415182aa 0xcdc28b468f85f2)))) (q (q (q (w 0x14123f3c5790a36 0xf1a10bc2170942 0x18b23f4c2f505f6 0x1f0c282462d8fba) (w 0x132c24a87eb8aa6 0x1fbe0f485708fdb 0x188a3f8c1ab0911 0x160a3f9c6730cea)) (q (w 0x1bfc00847f58a8a 0x1fde2ce86708dff 0x18023fcc62b0c51 0x18ac30146018c9a) (w 0x1fee33f86108c07 0x1c0400847fd8c42 0x1ffe08b81190e03 0x42400c7fb0ce1))) (q (q (w 0x1bec00848038e26 0x1c0e38180108df7 0x173415f85930be5 0x201e16e8352900b) (w 0x2026210841d0591 0x15d4405c1ed0571 0xf961f283ec901b 0xfb63a684ff0e2d)) (q (w 0x42407c3710591 0x199430447058e0a 0xedc2dec5bd1023 0x181633f86049027) (w 0x205e1db88158cbe 0x17fa37bc6f70021 0xd241db88199022 0x207611282b89037))))) (q (q (q (q (w 0x1cec39b83cd0e8d 0x20863028620903f 0x10f2339c6750ce5 0x66a2ccc5990c52) (w 0x1e8c389872f044a 0x204e409813e9047 0x208e411822b0e5d 0x15c2412c5eb057d)) (q (w 0x66a413c47108e6 0x1732389c7a30e26 0x84a2c9c18b0b26 0x84a2e6c1d30102) (w 0x9740088829808e 0x73414d8297016e 0x20b62ae85829057 0xa6a417c2a70da9))) (q (q (w 0x61c13548318aba 0x75410648338306 0x157c0ea84c2906b 0x20e63fb85fa906f) (w 0x17ea41dc4310b05 0x20fe310883d8cfe 0xe0c40448418692 0x211633a86129087)) (q (w 0x21261ff88478c0e 0x1b9437788430dd5 0x212e1c987509087 0xd24426c6010b7d) (w 0x21461c986de909f 0x214e0d584fd091d 0x4242ac1ab0425 0x1cba2e6c4ff0b9a)))) (q (q (q (w 0x1b4a42bc6b9053e 0x1c5a42cc6d70552 0x216642c82ab0562 0xa6a42dc49508f9) (w 0x16042bd81d31052 0x1bce379801090bb 0x20ce2a488330021 0x206e3a7881b0e99)) (q (w 0x1ba237ec6fd0021 0x74c107485f88be 0x8a43f348618102 0x6c60c181b08fcf) (w 0x146428b82fd0959 0x2196115821090c7 0x90414b48678342 0xbec17f851a90d3))) (q (q (w 0x165e2cb864a90d7 0x130c232464b8a12 0xf34396486d809e 0x10443c0486f8e3a) (w 0x13aa438c6c30f32 0x1542439c471066e 0x21d62ca86630a52 0x18e243bc5070c92)) (q (w 0x21ee32f88798cfe 0xa2243ec2e106b5 0x195243fc193032e 0x1f7431c46558cca) (w 0x19fe33f86509103 0x1912441c5290ad1 0x1fdc32848858cfe 0x1fde32f85528ca3)))))) (q (q (q (q (q (w 0x220628388810971 0x198c2b485950ced 0x221e23884e88b2b 0x1982444c2510531) (w 0x22362b2888b8ce6 0x19b42c2488f8a9e 0x62c00185c31123 0x225629585509127)) (q (w 0x1bb244bc3dd0aa1 0x19d432948998a52 0x227633f865e9137 0x14a43d5489f8a42) (w 0x194c33a862e9143 0x1ea42a2877c8ca7 0x14fc2a087789147 0x2264377453f9146))) (q (q (w 0x161c2c280028ef3 0xbd617a82e88b0b 0x12da2c3c7d50ced 0x191a31cc59d0c72) (w 0x8c428d47d58ce6 0xd7417a83589133 0x228e1bb82c885eb 0x22960c4846d08c5)) (q (w 0x229e026804f098d 0x22a6024804b098d 0x22ae22087cb0aa5 0x8422fdc7dd0bf5) (w 0x70401b47dd804e 0x7061dd80290602 0x15ca1ddc3ab0a75 0x193431f48ad8a4e)))) (q (q (q (w 0x6e60dc820e915f 0x18ea458c2530a75 0x117c23f463b8cea 0x14fe22f853e9167) (w 0x22aa45ac3ad0ae9 0x11e2455c36f092a 0xde422948b78926 0x22ee265856a9173)) (q (w 0xb9a45ec5750ec1 0xf241e188bf85ee 0x230e26585069183 0xd72318c6650c61) (w 0x201a462c4fb05ba 0xea4164480789f6 0xcd43f483c3118f 0x14a42ac875e9193))) (q (q (w 0x70c25648cb8a4e 0x1d3a466c5150a32 0x13c19048cf8792 0xf841f382c891a3) (w 0x2356278858291a7 0x154246bc2df0791 0xf0246cc51f113a 0x8f413548db91a6)) (q (w 0x237e0c9828a91bb 0x238626284f51149 0x238e2ac82570a79 0x232a472c3d50aa1) (w 0x1d6a465c51f0926 0xe941cc48e788be 0x15640e384aa91d3 0xdd61ba880e91d7))))) (q (q (q (q (w 0xd4a405c80b10e5 0x12fa407c4f106f2 0x6ec0d848738abe 0x1a7634e80108363) (w 0x15f422c834f077d 0x1674338856a91db 0xc44885ea8b3b 0x224601585eb857e)) (q (w 0x3f406180bf005e 0x11820abc15701f6 0x42230c4fd09f2 0xe0c164418d831a) (w 0xe8e1d1839891df 0x84478c3c9078e 0x116419a845491e7 0xb0416283f311eb))) (q (q (w 0xeac273856e91ef 0xa6a47cc5790592 0x20140c548fb8af2 0x23f629a8533100b) (w 0xbee22b82fb08a9 0x193a47fc36f087d 0xf9407049018c56 0xf962b9872e81c3)) (q (w 0x115a2ddc6750b75 0x118a1c0c1770702 0xc442f544638a8a 0xcec27446758612) (w 0xff42ce861089d3 0x18461c987368b3b 0x203a481c4cb0969 0x208421f480f8862)))) (q (q (q (w 0x16ec3094821876e 0x184e2bc85748b77 0xe361ca838d0bd5 0x10021bfc37f11dd) (w 0x185a1cac30f0212 0xa5a31fc63f0c9a 0x1f342a9425384a6 0x23be24a87cd87ba)) (q (w 0x29405180190069 0x10cc16e83c88033 0x241620584008147 0x6e627f81b90425) (w 0x241e027804706b1 0x24261ff87fd0875 0x186428f862b0cb1 0x18a648086289217))) (q (q (w 0x240621f883f0685 0x182630487c90875 0x10ea3e4c3630a05 0x102c1f2490d87ba) (w 0x17cc15f490f880a 0x244615787148be7 0x125423c87d70aa5 0x245628685589227)) (q (w 0x245e281862d08f1 0xe22306c62b0c19 0x13b4229845502e6 0x1f4c3e1850282e7) (w 0x2466393872b092a 0xf0a48dc1090da5 0xd4a48ec3bf004a 0x841a9491f86be))))))) (q (q (q (q (q (q (w 0x741ae492186b2 0x185246bc8d705be 0xefa331c6630cca 0xba2332c91d05ce) (w 0x23aa491c3531242 0xfa4229492587d2 0x24a63fe843c924f 0x24ae19d833708a5)) (q (w 0xed2496c49508f1 0x1222497c6251022 0x17b415f41a7834e 0x140c3ea85648bdb) (w 0x122401382e49263 0x1f6c2484933890e 0x124c28147db890e 0x17c62f882be926b))) (q (q (w 0x10f249bc7cb0a99 0x1b449cc347107e 0x2106420843e9277 0x153230cc62b0c31) (w 0x12541ea80cf102e 0x1cac34f86d305a6 0x13dc27681730e36 0x205e0ba885882e7)) (q (w 0x130425f80510639 0x1c9c496872a80a3 0x244648886d2925b 0x15fc22b83a908b1) (w 0x24fe1698342927b 0xefa45cc4311171 0x5dc42c494185ba 0x25160ce847a9287)))) (q (q (q (w 0xd224a3c8150765 0x1b434249498596 0xd7c1c383491297 0xd7c1bd87b8929b) (w 0x14ee239853a8f73 0x119229ec4730a79 0x61c12344658312 0x7660c281d8848f)) (q (w 0x1a3a0d9c1830365 0x11cc29c468f88de 0x139e23884e68a73 0x12aa254c46f0951) (w 0x11bc25744ab88de 0x13ae23884ea895f 0x1392271c47109c5 0x11bc25644e588e2))) (q (q (w 0x214e2a38852895b 0xeea403c433100d 0x62423043bb88e6 0x22c623988b088c3) (w 0x28a231c18908c5 0xacc42c40a38a8a 0x249e2178926929f 0x8fa18bc2bb062d)) (q (w 0x5fc0e541818302 0x8fe27f88608397 0x21b22e6c6d10b99 0xef40e048618312) (w 0x19d615d86748383 0x20aa1c6c2bd0719 0x163c001482b831e 0x16462c880028b1f))))) (q (q (q (q (w 0xa2c4c5890005 0x1634001458b8b16 0x5e2cf80168007 0x62a020c5a10081) (w 0x17140c5458d8b86 0x16862e3818a8b3f 0x62a2e1c5c90315 0x17540f1418b8b96)) (q (w 0x93e2ef824e83c7 0xbca15fc5ef057d 0x17e419642f38bea 0x18ac2d6432d8c9a) (w 0x16d631585b48b5b 0x16aa020c62b0081 0x17a42d745ab8bd2 0x16de2f485b68b5f))) (q (q (w 0x93a0f1c5e903c5 0x19b42e7424f8bd2 0x162633785888b8b 0x162a2cfc66f0b3d) (w 0x19742d0458b8cba 0x171e32e85ec8b43 0x170a001c6430005 0x190c15f45c38c86)) (q (w 0x163e30f858e857f 0x168a2e4c61f0be1 0x17942e945a38bca 0x173e2f285dc8b97) (w 0x422c8c5e50b21 0x64400841838306 0x6260c480108323 0x420c2c1850021)))) (q (q (q (w 0x63c0084187830e 0x174e3688010831f 0x422eac7070021 0x1adc00845dd8e16) (w 0x179638780108bbf 0x422f4c7090021 0x240cd40118d06 0x36006819a8013)) (q (w 0x1192007c00f0335 0x6f4347419b88da 0x1186236846088cb 0x21822f6c3a71161) (w 0xb2c1a945ef809a 0x17d64a387d28be3 0x17e61ea88170d3d 0x17f230fc30f127d))) (q (q (w 0x187c38d462b908a 0x146a321c35f06f2 0x221c0f68193095a 0x9dc38a464d919a) (w 0x3400481868cbb 0x126c24e88048cdb 0x19be02681d8893b 0x176a0d8c1b104d5)) (q (w 0x20541da45db8b1e 0x20641a546838aa2 0x1ade27d85828d1f 0xc82368c4ef0b05) (w 0x12e1ad83530096 0x23e2383c9410e35 0x7b44434709901a 0x141a28ac5150a36)))))) (q (q (q (q (q (w 0x8661af837b0432 0x1f6a1bdc8010801 0x103c1c6470b8596 0xae21c6c4010806) (w 0x864283840f842a 0xe3210cc45706be 0xb5416680710276 0xd1a038c343068e)) (q (w 0xe361af83871296 0x159a387c4110729 0x1bca3eac5070faa 0x3400788198012) (w 0xa0c13f823710c3 0x12d2436c7250572 0xb8c1e448b18c76 0xee412d852291f3))) (q (q (w 0x197c49fc6050cfe 0x1a7c13a854f0e2a 0x1c6c16985f507aa 0x15924a3c72b092a) (w 0x117c265851f0ca2 0x13dc4a346518a52 0x194439485830e4e 0x1cac39385290726)) (q (w 0x19944768582928f 0xea420289470e3a 0x1c7c20e872f074a 0x113c22187250592) (w 0x251e3e0854e91db 0x1c5c42b85690cee 0x107c20288ed1297 0xb2420e872f0a52)))) (q (q (q (w 0x1c9c39584950e4a 0x165c207850891db 0x246c200440f8c2e 0x15f425f83070e3e) (w 0x107c35c880b081e 0x132c394844f114a 0x1cac202835f1262 0x1c94164841d0e5e)) (q (w 0x191c3398568881f 0x14438b87b910ae 0x132c394840f0992 0x1254476857d1262) (w 0x14a420f84050e56 0x1c94164841d0e5e 0x103e1af88a50e4e 0x147c25fc6550bfd))) (q (q (w 0x1ca422f86430bff 0x1c741c9858309da 0x1ee61bc87270cca 0xf54476c2750d3d) (w 0x2546396871d0a96 0x1a603482d70691 0x244216bc3970ce9 0x15444a889538a92)) (q (w 0x13242b286770f82 0x2294396852900a2 0xff24a8c57d06f2 0xc3c1c986430c56) (w 0xd1a4aac3790e36 0xd0a25fc521097e 0x254c38e49578596 0x2544394895512a7))))) (q (q (q (q (w 0xe941d484050f72 0x110c20e872f0a52 0x1c7c396840f0e4e 0x1ca23dcc7250592) (w 0x160c38e84ed0c86 0x190e1bc87270cca 0xc2408583d10bd5 0xff41ff83b30622)) (q (w 0x152438e839305a6 0x1fec03487c70c86 0x15a4338883d0c0a 0x1a143dc871710ae) (w 0x103c1bc83870e36 0x1c64391835f0886 0xea4202839b0de2 0x1c7c20f86b9074a))) (q (q (w 0x1074397872d0a52 0x1a639387250592 0xf541ff86630fa5 0x19cc31743098726) (w 0x117c265892d0aca 0x160c27b87290623 0x1c7433283bf0596 0x1b4c34f81090612)) (q (w 0xe941d4840502ea 0x14a438f841f0d72 0x1c94164841d0e5e 0x11644a5872b0e4e) (w 0x14a420f83a9080a 0x1c94164841d0e5e 0xf46393872b092a 0x19c4207c4c90ac9)))) (q (q (q (w 0xffc39487fb00a2 0x1b4c1c981090ca2 0x160421784310e3a 0x107c35c840507a2) (w 0x107439785290e3e 0x1cac45287250592 0xc244a943d18e4e 0x5d4369869f0212)) (q (w 0x1cbc29486b91296 0x1cac1e8893d092a 0x107438f841f080a 0xc2639387250592) (w 0x15941e8c80107fd 0x1b4c26483930212 0x160421788cd0e3a 0x15a639685290e4a))) (q (q (w 0x190e1ff88470769 0x198e1c983d5019e 0x198c38e88d50cc9 0x5d4369869f0212) (w 0x1ae42b48459074a 0x1c7c20e872f083e 0xea43968309080a 0x1ee603487250592)) (q (w 0x1ee442bc94f0e2d 0x42433189528f73 0x24b60ba86d30d3e 0x246e1c9891b07fd) (w 0x15243e3493d8e3a 0x1fec4968717127a 0x233426485650ce2 0x15a422c87b90afa)))))))) (q (q (q (q (q (q (q (w 0x107c35c83a9080a 0x107439785290e3e 0x1a418487250592 0x20041fe40698e5a) (w 0x1c6c265830f0aca 0xc2627a84fb0e52 0x20e41a145698b06 0x1ee6265830f0aca)) (q (w 0x1ca4400c4f50b05 0xefc38d82cb0f72 0x15a41c9871d1282 0xd7c39784051073) (w 0x24f62a38910925b 0x1a43958443125a 0x1c7c396872f0a52 0xb241d4841d074a))) (q (q (w 0x1c1c38e492d8e4a 0x20e4342839306ce 0x116442b81770ad2 0x1cb4202872f0a52) (w 0x14439445698e56 0x159422e84c90996 0x1fec32a86710a3e 0xe4c08483ff0c2a)) (q (w 0x10bc218871d0da6 0x24b449e85690b02 0x1ae41d283a9080a 0x1cb4294871f083e) (w 0x1c94164841d0e5e 0x1422b4c72b00d2 0x147c2b2845d0992 0x18543fd86550ce2)))) (q (q (q (w 0x354341470787fe 0x21b434f83d50d07 0x1c5a41cc3930a52 0x1c7438a88390f8e) (w 0x113c2c185450a8e 0x13bc397871f0886 0x1f04249854e8887 0xffc38386150a2a)) (q (w 0x1c7436983930212 0x24f4368842f0862 0x1a42b484ef0886 0x1cbc202872d0a52) (w 0x1c7c20f86b9083a 0x17f2034c7250592 0x132c30f830f1162 0x1c6c028872908be))) (q (q (w 0x9dc48844438e3e 0xabc32e88588ad3 0x150449246d18da6 0x1976157865c8f8f) (w 0x1ca2034c6d100d1 0x22c626588398abe 0x14a439384951262 0x1c2c3dc49258e56)) (q (w 0x14a439287290336 0x246a385c72b0e5a 0x132c2b286710ff6 0x1cb4294855f0e52) (w 0x157c38547b98e56 0x1ee438e89410e36 0x15ec202835f124a 0x1ee639685790aee))))) (q (q (q (q (w 0xc4248dc6511071 0xc46393872b0a52 0x1c741df82cb1072 0x15ec393891b0726) (w 0xeca48dc72b0aee 0xb2c33886050bf2 0x66c26587db0aca 0x1c941c9855f0e52)) (q (w 0x1cb429485790aee 0xd9c34247db8e56 0x157c38b870b02ee 0x1cac2bc8577129e) (w 0x22c64588564924b 0x1c744a089250e35 0x1ee422c891b0fb6 0x101439685770af6))) (q (q (w 0x107c35c83a50752 0x107439780690e3e 0x15923dcc7250592 0x233432a84c90cee) (w 0x1ca422f89550a3e 0x15e439283930abe 0x1f6e393872d0a52 0x145427481930959)) (q (w 0x19941bc855f119a 0xea420287db0e3a 0x15dc2bd871f074a 0x107439780690af2) (w 0x1f6e3dc87250592 0xff448dc9470c29 0x1c6c499830f0926 0x14a438e839306f2)))) (q (q (q (w 0x12cc2b24925880a 0x12ce33983fd0a3e 0x197c33087fb0cfe 0x17e42a6492d8a52) (w 0x116428a8493125a 0x157c394819b124a 0xea4202871d0726 0x15e42bb857b0e3e)) (q (w 0x1cbc396852900d2 0x1ee439282c9083a 0x1c3c36945f98fb6 0xd7c1a185fd108a) (w 0x18041a545fd861e 0x1a1430b806d0f73 0x1c5c36981770e1e 0x17f422c830f129e))) (q (q (w 0x1c6c165855f0e52 0x1f6c2fc8941077e 0x107c35c83a50752 0x1a42bb857b0e3e) (w 0x1c94164841d0e5e 0x19f42f382b480d3 0x1a63688068883f 0x17e628185fb0685)) (q (w 0x14a439381730b05 0xae20b9c80100d2 0xe2404fc133013e 0x1ae442c816f08b6) (w 0x1c1c36981070212 0x1a40b985810862 0x21620b9c5290726 0x8d440c45fd82de)))))) (q (q (q (q (q (w 0x46408b826d037e 0xabc04f87150572 0x27e369872510b2 0x115422d84310712) (w 0x5cc20886b90bfa 0x5ce39680690e5e 0x160a383c1090cc5 0x250c1c447db89ee)) (q (w 0x114c22a87db1003 0x6fc430481980d2 0x203415c857304ae 0x4fa492c72510b2) (w 0x24b61da85bd8b7a 0x1a141ea80cf00da 0x216440b81770d3e 0x5042fe86b90212))) (q (q (w 0x10c438d86d3124a 0x1cb403481731032 0x200422941738726 0x2066034842f08aa) (w 0x5cc38e842f0fb6 0x1f6e250880482e7 0x1ae439384110e15 0x1cbc405809f0886)) (q (w 0x66c3958859124a 0x1c741c4871b06be 0x116c2c0842f0862 0x110e0b9806908aa) (w 0xed4385c6050fed 0x1a7c1ea86d3019e 0x1fde24a8393102e 0x1cac40084fb0e4e)))) (q (q (q (w 0xf9420886509003 0x253c38b816f0d72 0x1c9c1df838b074e 0x1c7440c84fb069e) (w 0xb2422985831002 0xd3e39580690e4a 0x181c08488450805 0x33c0b783b50d72)) (q (w 0x21641c983d5061e 0x10c438e871b0da6 0x205c34f834f085e 0x5cc394872d0886) (w 0xd3e499872682e7 0x152439387f70e39 0x15fc22a89110a8e 0x1cac396806902e6))) (q (q (w 0x15bc264850282e7 0x14a4305872f0b2e 0x125416985f50766 0x14a420883088887) (w 0xc2404f86b88613 0x1c9c27a87090e5e 0x1cac38d83890886 0x1c9416483ab0796)) (q (w 0x246204fc35f0726 0x1c2439785290996 0x27c27b84fb0e52 0x1a422b858306be) (w 0xf8438e83cb0e56 0xd3a04fc7250592 0x15343e9845d0926 0x181444d865f0a3e))))) (q (q (q (q (w 0x1cbc1da85290c0e 0x10c43698925019e 0x60a184c71d0b02 0x27c42c434f803e) (w 0xf2c39580690612 0x1c741c983ef0d3e 0x1cb439282c907c2 0x33c369409f82e6)) (q (w 0x1f4c32f8605076a 0x1a0c38a85470e4e 0x1cba184c72b0a52 0x27c1c98309124a) (w 0x1a7c1e5872d00d2 0x5cc1f0871d07de 0xf9204fc7250592 0x1b4c08486630822))) (q (q (w 0xa7c2ca85508613 0x1ae2221c5290822 0x1a7c04f85fd0612 0xf841f783ab0e3a) (w 0x1a439282c902e6 0xb3433a409f8e5a 0x25341c6810f05aa 0x182c2cd8601027e)) (q (w 0x33c0a583b50c1e 0x2164436869f07aa 0x10bc38e86f10e46 0x1b4c1c3868500da) (w 0x1c6c217871d0726 0xe6c45c845508b6 0x1cb403487250592 0x226c28f410f813e)))) (q (q (q (w 0x181432f855082e7 0x33c39783b50a52 0xe4c1e586d3124a 0xfbc34f80690e3a) (w 0x43c39282c907c2 0x1044383410f8e5a 0x5bc35c86d3059b 0xb5640b869f10b2)) (q (w 0x33c03681091259 0x5dc35c86d30d0a 0xf5442c814102de 0x1c6c184c8170d3e) (w 0x160a1cdc3931172 0x1b4a22dc4ef0a8e 0x147c32b8601071a 0xe9c2b7872f0a52))) (q (q (w 0x1994187845f0716 0x13bc28587290e4e 0x24442a4858309da 0x10bc22988b90e36) (w 0x1c94164839b0e3a 0x22bc305439b80d2 0xb4c22f83b3096a 0xf922b7c393061e)) (q (w 0x1c741d5806905aa 0x1c94164839b07c2 0x27e396809f021e 0x117c3e9887b1205) (w 0x1b4409410f8a52 0x27c38f439b85a6 0xeae2ae872e813f 0x20e2184c3930611))))))) (q (q (q (q (q (q (w 0x16fc3008345061e 0x1b4c0368109027e 0x5dc0b786850d72 0xb2c42b80c70282) (w 0xc2438e83bf0786 0xc262bb857b0e36 0xc4216ac2d50755 0x1574394872f0822)) (q (w 0x25040b786b90abe 0x15ec2bb83bf0596 0x22e416a871d10ae 0x114c1af84550612) (w 0x18ac1c643098af6 0x1ca4397830f0e1e 0x1ae4369855f0aba 0x11540bb816f0712))) (q (q (w 0x1a404f857b08a6 0x22c2188c8590e36 0xeac294841107a2 0x5bc35c86d30212) (w 0xc4445c88590e56 0x115439683090716 0x1c7c04f80690af6 0x180442280708613)) (q (w 0x1cbc3058607061e 0x157c2ae83b50e52 0x1bc439186d3019e 0xd7c1f7869f0796) (w 0x1a404f857b08ae 0xc241f0871d0726 0x1c638d87250592 0x862188c5290e5d)))) (q (q (q (w 0x1ca430584cb0b2e 0x1b4c067855f076a 0x115c1bc872b0726 0x133c40242198af6) (w 0xf2c10c434589a2 0xf8438e83ef0d3e 0x1c439282c90612 0x27c1d58069013e)) (q (w 0x1c611e852080d3 0x1c7a034c0690e3d 0xf8438e806905aa 0x1cb439282c90612) (w 0x8dc15c4069813e 0x1a63688068813f 0x11e210cc5bb027d 0x10441ff42d585a6))) (q (q (w 0x242c1fe43098212 0xeae16583c8871b 0xb221e8c72510c1 0x15921f2c4270852) (w 0xe2c1df43ef8996 0xe62214c3fd0596 0x133e1e383bf016a 0x145a2cac55f0b05)) (q (w 0x106a2ddc51905fa 0x23e220dc5c70c3a 0x14a41f745bf81ce 0x124417c848887df) (w 0x17d6497843a8b8f 0xb8e2a282e3078d 0x75c2fec1190535 0x19461bf84568c3b))))) (q (q (q (q (w 0x13aa332c2d30765 0x13ae263887303a2 0x114a33ac1d10535 0xb6c26746d18706) (w 0x145216dc2c30a8a 0x1c2616084ef094e 0x10f238bc84d068d 0x1fcc2b547f7882a)) (q (w 0xfac1f182c88fe7 0xb8e07382e287c7 0x15d2400c3ad11c5 0x18c050480589ae) (w 0xa6c05b82469017 0x17140e54813852e 0x91413545c58b1a 0xa6240cc0e5102f))) (q (q (w 0xb1403448398482 0xcc449348578586 0x65429e4861865e 0xec2f544ab8956) (w 0xb5e1c882d68077 0x14f627a855b0b05 0x21b621d87fd0801 0x1462332c3930cc9)) (q (w 0x13742b8487386be 0x23e622e84c49163 0xd4a2f8c3070be1 0xb74243490b860e) (w 0x167c2eb491989f6 0xee403387e08b3f 0xdbc0af843c8baf 0x249631485068fc3)))) (q (q (q (w 0xb64267492d887a 0x1f2c21d42d98586 0x24be16584788f97 0x15ca451c3731145) (w 0x18a421f4427884e 0xb841ae46298a06 0x24f6205871e9267 0x10cc1e380b51281)) (q (w 0x28a4a5c2dd0a8a 0x10fa4a6c0b90162 0x183432c4937926e 0x254616284e6929f) (w 0xeca4a9c3930769 0xe4c34149558726 0x211c1dc46838a52 0xb624acc39307fa))) (q (q (w 0x173c2f942d98a82 0x180e30186408b9f 0x15c20b9c1730c0d 0x1fcc21d464183da) (w 0x249447f47f3882a 0x21d4312495b86de 0x15aa4aec43b10eb 0x178c2f982a50826)) (q (w 0x76c2e18593068a 0x128424f85350a66 0x9cc2a9855107a2 0x1c5433987c104da) (w 0x23fc15786230c4a 0x4740b686850da6 0xacc37887190e46 0x14cc1a244138282)))))) (q (q (q (q (q (w 0x12842a943458a6a 0x53c47687148a67 0x14a43964535855e 0xdac24f85088b87) (w 0x1a141a2895a86d7 0x8d4299836b0aa2 0x18941e885970f82 0x1c5421d826d0c4e)) (q (w 0x1c6439182af0a6a 0x1b4c0df82150de2 0x24f415c85690e5a 0x9d448843458e56) (w 0x1cb41ee869f06d7 0x1cba1a2c3450ad2 0x15a4396814112ba 0x14ce3978721068a))) (q (q (w 0x14d6369865d0e59 0x14cc20a86b90826 0x1cbc39083450e56 0xd141ee8534868b) (w 0xd16390836b0d3e 0x104e01180b50305 0x2422299c1d30535 0x75414e45358726)) (q (w 0x20f44a483c68ad3 0x197620587388bc7 0x1ce2476c3cf0e6d 0x14a43a3493d861e) (w 0x257e03f820e9293 0x1cfc007800d0ded 0x258e294851e92c3 0x25824b2c40d1211)))) (q (q (q (w 0x120c10649618012 0x25a603d821092cf 0x8424b5c233041d 0x8a410745138a26) (w 0x144e241851292db 0x6e60dc81b30425 0x21264aa83931091 0xae24b7c55d0ae9)) (q (w 0x132443949718282 0x19cc3fc85650882 0x1d22220c6610cd2 0x1a3c33248738ae6) (w 0x211c1d9497385a6 0x104443943b38806 0xccc18e4847880a 0x20da18ec4c70982))) (q (q (w 0x20fc1a34873860e 0x12ec31f8400907f 0xfc416183f48c7f 0xfd639f896087e3) (w 0x25862be807f0421 0xbe449185410959 0x12062be857f0902 0x15062a987d708f9)) (q (w 0xa5a3ebc1bd0365 0x1ce24bac29b016e 0x1fec1838107120a 0x197632e843c92ef) (w 0x8324bbc9770c42 0x86c38a820f003e 0xd1c39a4979842a 0x254a4bdc0670106))))) (q (q (q (q (w 0xd9c343497d8c0a 0xa0c1fa497f8e8a 0x15f441a498184fe 0x26161d3853a9307) (w 0xda4c3c19b0921 0xd6a01bc105038a 0x156203ec2df00fa 0x12ac47541059002)) (q (w 0x132425b41c591c6 0x12ae329851e85bf 0x1324283465388fe 0xefc20983c69003) (w 0x23ae11488628827 0x227428f49898326 0x2cc0c3489d8fa6 0x263625287d69317))) (q (q (w 0x263e0c281830425 0x21f2325c64b0cad 0xb2c23f487d89f6 0x264e27b85949323) (w 0x265617f82f9078d 0x11fc25d863b0c5d 0xf0c01088be932f 0x8424848bf8792)) (q (w 0x266e0cd8999803e 0xf0a4cec2dd130d 0xd7c283499f87ee 0x222e44585669343) (w 0xfba4d1c45f096d 0x67446e45878b0e 0x26960f7800c91bb 0x224e02a80571125)))) (q (q (q (w 0x269e08580bf0249 0xa5c0f4842109cd 0x10862ae85710ae6 0x1be03780730d01) (w 0x1bc36d806b0d15 0x1be169834880d7 0x18a2039c3670a11 0xab436a462986c6)) (q (w 0x20fc21f42ad8562 0x13124d4c363107f 0x53c36f44c583a2 0x53c37746a98d52) (w 0x10fc354840b0d66 0x1302354c3630872 0x10b24d5c4ed09aa 0x26b62298459025a))) (q (q (w 0x11f24d7c363068d 0x20f43dd834903f2 0x24a420041f985a6 0xfb41064929881a) (w 0x26c615882ab10b2 0x163e0e5858f0ba1 0x174611582250011 0x1cec4c081751039)) (q (w 0x3a4c0c275055e 0x14643a249b38dca 0xd1a4dac35f06ce 0x26de200862b8c56) (w 0x8324dcc1750571 0x3400481850306 0x174c372800c9377 0x26f43728008937b))))))))) (q (q (q (q (q (q (q (q (w 0xabc4d9c9b3137b 0x1fe432c49bf87ea 0x21441e685230876 0x1de405d83c30dba) (w 0x8f43778247082a 0xa542bd85770aba 0x24224e0c6ed0536 0x104442889c3879a)) (q (w 0x157436f86dd0dde 0x174c04289751296 0x83400f81b3008e 0x204a4e2c107041e) (w 0x1ad44e089c50af2 0x27060e686e10dda 0xd3a4e2c40d0e71 0xd3e107820d008e))) (q (q (w 0x10f440f85e30c41 0x27141b187471156 0x1cd43a0874500da 0x15f427f84fd09e6) (w 0xabc0e6834f0b02 0x1cdc40f85348bc7 0xf0c3a4840b0a6b 0x15ec2bb855d0e72)) (q (w 0x41c2f189750172 0x14d22f1c2af039a 0x105405d81090786 0x15743a482470e72) (w 0xa6c14a857b0aee 0x260435d86870bc6 0x5ac08189c1055e 0xae40a0810102e2)))) (q (q (q (w 0x9fc13a89bf039a 0x4064dc8283050e 0x40e13a82ad06d5 0xc3c49441018202) (w 0x3400785d2850f 0xfd415786e50ba2 0xa0c13f8275044a 0xab448841018202)) (q (w 0x91e123829484ff 0x101420885750e91 0x9d4080827e8507 0xdae4ba834e8203) (w 0xa6a29ac00f1375 0x178e0e6836b86d6 0x20ba40fc6e50a6a 0x3a398c7310556))) (q (q (w 0xd1a417c0071056 0x180446186e910e6 0xe4c29186570b2e 0x21ce1b385290dbe) (w 0x20bc14d81cd1379 0xd9c3e2482f8dca 0x20c37386db092a 0x17ec1a347c59332)) (q (w 0x24461b3830f1186 0x19c3e285cd0db6 0x1a04375825d0426 0x7941138229052a) (w 0x1ba42bb8215137a 0x14a436f855f0336 0x1736417855d0dde 0x3c12281e50529))))) (q (q (q (q (w 0x22ea2e6c6e50b9a 0xa7c0ae8411083e 0x6a43e2821282bb 0x57435a81190ba6) (w 0x1ba40cd86df0a52 0x15dc2ae855f0dde 0x5a42058598883f 0x148437086df0cb2)) (q (w 0x1f1436e845d085e 0xd9c033852910e6 0x14ea2ccc0830db6 0x15d43e2c571075a) (w 0x160c2cc86ef105f 0x6a411e82610426 0x1666376882b052e 0x1b7c08b815d0d69))) (q (q (w 0x107c37788738dd2 0x1bac2cc855d0abe 0x89c11485cd0d02 0x1bb410a81e503da) (w 0x21cc20f45999366 0x73440f82950abe 0x107e37682211366 0x16722e6c55d1055)) (q (w 0xc3c14f86dd10a2 0x1ad445f84cb0822 0x45c05c86e90dbe 0x207c14a857b0abe) (w 0x1b6c4d981cd041e 0x217c3bc87be8b3b 0x22ea439c6ed0abe 0x174a1bdc30f06f6)))) (q (q (q (w 0x1a0403f80790b3a 0x6ac0d4820f083e 0x1bbc4d981cd041a 0x1b7442883fe883f) (w 0xf2c33883c30ff6 0x110c208829f0ace 0x2e436f86b50ef2 0x15ec083834f022e)) (q (w 0x218c264881f052a 0x1734377841f0dd6 0x98c12e82650352 0x1bb42cc820d0356) (w 0x107e4d981cd0dca 0x1de4221c89f0a9d 0x159e376823d10be 0xa5a2ccc88b0a9d))) (q (q (w 0x222e37684950ace 0x1ec48b83670d01 0x11c36e85d305a6 0x7b4474820b117e) (w 0x1b6c2b885730992 0x149c221489f8dce 0x97442f889f1253 0x25d414d823d04be)) (q (w 0x1bac24a888b052e 0x13fc27e84f30dce 0x16042bc857d09f2 0x1b5c4d981cd083e) (w 0x9f413788590dda 0x107e080873104f2 0x8f413580e30e9d 0x11e4290819d05a6)))))) (q (q (q (q (q (w 0xfb43ad845f08f6 0x227e0f8857d09f2 0x244c0c00f0df5 0x26e63ab81cd03a6) (w 0x7b429084c111cd 0x19fc44f834f114a 0x12542a7865f0f76 0x19b411e829b08ea)) (q (w 0x26e414b875712ea 0x1484249864a913f 0x1d3422e848f06ce 0x20c4cc80210d12) (w 0x1734325c215044e 0x1d6427e834f0426 0xa6c13e875f113e 0x19b412e8261047a))) (q (q (w 0x26e414b875712ea 0x157442c826f04f2 0x40420f82ab0e62 0x13f4320834e8b9b) (w 0x157414d897510b2 0x19062ae864091cf 0x1d3c1b382d3122d 0x1ec01080e10d12)) (q (w 0x1bec26484e108be 0x13e402385710eb6 0x83410589b10b02 0x239c3ac84950c82) (w 0x97433685cd0a4e 0xa5c4ba829b04c2 0x26e413e875f0eae 0x2164398826f04f2)))) (q (q (q (w 0x40420f82ab0aba 0x24006898081c3 0x8a41a745cd8eae 0xa6c3ae864189e6) (w 0x26e42ae80e112ea 0x107c15585cd10b2 0x404398826f04f2 0x84c325882a81c3)) (q (w 0x227c3ac84fd069e 0x97429486410eba 0xa5c14d823d04c2 0x21644dc827d0ebe) (w 0x1cc413782790b9a 0xaac08080e10ec2 0x37c135464b883e 0x12544a340df8352))) (q (q (w 0x6ac2b287590cee 0x11c35e82130822 0xa4406f86fb0232 0x14a43a885790aee) (w 0x37e2af875b0996 0x1d3404180810df5 0x89c03386891222 0x9741068213042a)) (q (w 0x9f43af80df052a 0x9e42e688591372 0x3843b0873104de 0x1d442af875b0af2) (w 0x107c15581010c96 0x83412e829481bf 0x1d741148641113f 0x26e4325857901be))))) (q (q (q (q (w 0x107c15585cd10b2 0x404398826f04f2 0xe4c16588ce81bf 0x1fec3dd830908fe) (w 0x1324475464b8556 0x19c41f785650eba 0x10443ac845f0c96 0x1af40ce81ab0a52)) (q (w 0x45c135875b0ea2 0x15dc2bc855f0172 0x9144ba82950af6 0x1d7c3ab80df01ba) (w 0x173442c89b904fa 0x1d84398826f04f2 0x107c155810101c2 0x37e279898881bb))) (q (q (w 0x221a070c4f30419 0x40628b851b066e 0x24e2137c7cb0aa1 0x12fa13ec365061e) (w 0x1304261845d060e 0x1d64169874e883f 0x6fc0dd820c897f 0x156c3e288048c97)) (q (w 0xe4c4e1455b89ae 0x201645a853a8f8b 0x76419d84f309cd 0x15e43f785730ae2) (w 0x233e206827c916b 0xa6a06fc4dd01bd 0xb0c1cc48e7839a 0xa5a475c3c705ce)))) (q (q (q (w 0x6ec105491784a2 0x201429c4939837e 0xd941b78770900b 0x102c20686cc9303) (w 0x16fe2df88be8d9b 0x12b21d1c3a311d5 0xdfc28d48eb932a 0x21061b288409313)) (q (w 0x26c60b2836f11dd 0x122231cc6390c41 0xb6c1c449bb8336 0xd1a16dc8f508b2) (w 0x13f446049bd907a 0xc3c1a349c18afa 0x180e30183469387 0x185a16fc87905bd))) (q (q (w 0x6a413547b98f72 0xa1400449c58a92 0xc0401b49c78502 0x13e42af831c806f) (w 0x252c2ab89188603 0x223644685509393 0x2ee14a80bb048d 0xb041628399133d)) (q (w 0xa5412880ba933f 0x1b0420a878c8177 0x14a434b46c18d9a 0x25761ee895c8d9b) (w 0x1a0a478c57711e1 0x2cc123468387aa 0x18244a949cb852a 0xd2441e82f28c13))))))) (q (q (q (q (q (q (w 0xbce1b0802f0936 0x84a1b0c39312c9 0x245a24dc5830526 0x139a4e6c57903fe) (w 0x15c40ea89cf8676 0x95c4e8c9170ae6 0x275606e86a093a7 0x27524ebc0dd0d35)) (q (w 0x233a4eac9d7055e 0xabc2e9415f82be 0xcf403046f78dee 0xc02098c12f0262) (w 0x13e43ef430183aa 0x1f7e2bd8916867b 0x220618783671101 0x122e0cd848b0a95))) (q (q (w 0x21c2467c4c9106d 0xabc39d48718d82 0xabc37549d98dc2 0x1de413747458e8a) (w 0x1bb435a83dd02b6 0x27764ae874693b7 0x1ce24efc2b90e61 0xf5436e49e18822)) (q (w 0x45c09849e38aa2 0x233c37441318016 0xfbc2b28307119f 0x41c36f84110802) (w 0x1984339865f0ff6 0x1b7c20883ee93cb 0x2794444855f0dd2 0xb6a4f2c6610ce6)))) (q (q (q (w 0x1b74373842f1296 0x1b841e583d5092a 0x279444b85510a9e 0x1bb43bc81310d6a) (w 0x8bc14089cd04aa 0x27543778231044a 0x8ac4df82310e8a 0x9fc39889df044a)) (q (w 0x15c44e7857285b7 0x7544f2c257139f 0x1d024f3c55d12ea 0x19c44a688791346) (w 0x22042b287370e6a 0x1ce426582830cc6 0x754083874309ca 0x14a44ba82990392))) (q (q (w 0x1d02141c2af0e92 0x1cd424a83cb1282 0x1c3c28285510716 0x1fec2cb87c10612) (w 0x1cdc33886790cee 0x42420886630aca 0x157c3a187390996 0x14a4141857b0aee)) (q (w 0x9543a381310d76 0x1d1410a89d50502 0xabc34387490486 0x8ac4df89e705b6) (w 0x277c11782250462 0x256a098c27f0e62 0x10c443e424387ba 0x21dc1af83670e6a))))) (q (q (q (q (w 0xa0e26587ed0e82 0x1d0429484951261 0x11542a2835f080a 0x1cdc217858308b2) (w 0x1cec14183cb07aa 0x6143a184cb0486 0x245c0ea81d303fa 0xa043a3813113aa)) (q (w 0x8bc34389cd042a 0x9fc39882310e8a 0xf2c20285868507 0xb6e294845908ae) (w 0x154420283cb08a9 0x192433987c107de 0xb6c1af85070c8e 0x132c29482430e76))) (q (q (w 0xa0c2bd855f0e86 0x854140874713aa 0x8c43a2822f0d0e 0x2742121c27f0e62) (w 0x52c12187490aba 0x9fc11782310d0e 0x95c0cb82af13aa 0x90e39882b90e62)) (q (w 0x38427981d50201 0x89411589be8507 0x1cc413f824313be 0x13962ae89d28487) (w 0x1b8436d84311241 0xc1c1af836f06ce 0x21e42cb84b90a0e 0xfba2c3c6710cf2)))) (q (q (q (w 0x1b82323c6e9080a 0x21f636e8877885e 0xfbc36f86830816 0x1bb437786d50b06) (w 0x141c3e18550929b 0xb6c22a835f0796 0x5944ad47c38996 0xb841c4495b87ba)) (q (w 0x3b447b86e70052 0xf2c01b81c10fda 0x15fc22a845705f6 0x1b840788647129a) (w 0x275414086ed12b6 0x6142c381fb03fa 0x132c0e481d30262 0x273437484e50dde))) (q (q (w 0x1d14112822b137e 0x1cc411786810462 0xa6121821504fe 0x1de41f784050f85) (w 0x6142c380290af6 0x273409881c903a6 0x1ba4265895b0dc2 0xa0437684e50dde)) (q (w 0x1d14112822b137e 0x1cc411786810462 0x90c4ea821504fe 0xf0c48e80e88053) (w 0x112c36e88e9006f 0x1de416d86830f86 0x1f7c14b85770dbe 0x132c4ad86e10052)))))) (q (q (q (q (q (w 0x4c44ea80f10dd2 0x8bc34082150daa 0x8c427286ef0e8a 0x26fc14086ed04a2) (w 0x1cc413f82250456 0x157c14b40298486 0x7c412880290fca 0x89411589bf0486)) (q (w 0x25a2014c73104fe 0x74c0c289b30346 0x1e40c14131839a 0x4c4107820d00f6) (w 0x70620886de8263 0xa639880290571 0x90e2bb855f1375 0xb8646188cf0a0d))) (q (q (w 0x8e00e80230421 0xbee11682291365 0xf9419a88090855 0x157c40f4335875a) (w 0x7b427c8193032e 0x139623d86e68897 0x8322c3c40b0dbd 0x191e2c081e903da)) (q (w 0x25c23efc3630879 0x1fe428387df042a 0xd8c33c867b0b2e 0xb0c1bf87088fcb) (w 0x15c419a85748e13 0x233e1c986dc866b 0x50447bc27d0dbd 0x1ac2ba82b9080a)))) (q (q (q (w 0x13b436988590dd2 0x1b6c37085bb09e6 0x8dc42c45bb8d02 0xddc1c285bb0452) (w 0x1b9419a84dd0706 0x13bc256433589ba 0x1cc21c1c5190a3a 0x1b6a1c2c28104e2)) (q (w 0x9ec398456f8ade 0xe161c289b3050a 0x22622ddc37d02f5 0xa6402681d9116a) (w 0x22662b884d3052e 0x1b6c48ec30f0dbd 0x5ec43c837d0972 0xae421c812d0c42))) (q (q (w 0x210c28886e1129b 0xa6444c81c906be 0x14042b08251052e 0x1bb434d86dd07aa) (w 0x1ba42648573080a 0x14461c2857109a6 0x59c4b4c7c50dbd 0x1b9a4b8c107080a)) (q (w 0x15fc2a3804b0ade 0x2c4424826b0596 0x262436f811b03f6 0x1b84421841d084a) (w 0xa640e9810712e2 0x1cc42798241052e 0x1ba428886d710b2 0x101426484d309b6))))) (q (q (q (q (w 0x1b741ea85730ae2 0x1bb428085610dca 0x1162288c69b070a 0x10bc44c823302f2) (w 0x210c20e84251312 0x14042b086e511a6 0x22d40ec84db0ae6 0x134c14b8299009a)) (q (w 0xc3c200456f8ae2 0x10cc3fd86db0dbe 0x152421d85830c42 0x101436b873102ce) (w 0xd7c4a64971820e 0xf744b888990462 0x76445a856f0dc2 0xa5c14c81c9009a))) (q (q (w 0x101434d83850dda 0x134c37484c90ae6 0x19c21c2c5110ae2 0x11e2288c565127e) (w 0xbfc25744ab8956 0x10ea2abc557038e 0x10142ba456f8b0e 0xcd619a85189133)) (q (w 0xd561aa858106ad 0x12a1abc4f10a35 0x15ec49182e90662 0x21bc39042e98af2) (w 0x1cb41ea871c90df 0x1c5434f85430a92 0x1d1c1ea86a08e2b 0xf341ea86aa9247)))) (q (q (q (w 0x1ac41e78796927f 0xf74353493f927e 0xb141c4494d8eee 0x238c22989718586) (w 0x17fc30f4105820a 0x1df22ffc45f0726 0x1bb249fc93f129a 0x20cc37f494d84ee)) (q (w 0x215627e88549067 0x1fda4d1c0490419 0x5ac34086b506de 0x8423fbc14102e2) (w 0xcfc03049a39346 0x8ec11b89b29377 0xde41c3806a939b 0xa1414089b280d7))) (q (q (w 0x254c4a78524870f 0x6f4108494f8726 0xabc37441bd8386 0x14d40e6889e8387) (w 0x208244fc27304da 0x74c4c5482185a6 0x1b824e8c2990536 0x5460a8868102d2)) (q (w 0x23a20b4c46d08c5 0x11c427444638172 0x23a62a2891889d3 0x20da33ac55f0ce9) (w 0x10cc462483789f2 0x24662198940918b 0x259a30ec55f0c39 0x10cc03e49418afa)))))))) (q (q (q (q (q (q (q (w 0x19b6007866c80fb 0x90a06fc19901bd 0x39c4e242438af2 0x17be23685ee92cf) (w 0xb6246bc43311ad 0x13cc28942d98866 0x27062c089c08a27 0x156a478c57b11e1)) (q (w 0x15144e4455b832e 0x6e627f81b8938b 0x13aa0d8c5490361 0x5fc2c744eb8abe) (w 0x16fe00e85be8b1f 0xbca234c4690939 0x1c07742cf859e 0x151448c40ed81da))) (q (q (w 0xb661f582d881df 0x16fa179c4ff1381 0x15144ce43eb8a92 0x576110815c893b) (w 0x176a167c3df059d 0x34c1258181007a 0x147c1ff83fd0156 0x117c1c989530a4a)) (q (w 0x1bdc0d1886481a7 0xa6c47381d30cda 0x1d2125c73104fe 0x4fc00a858b0b4e) (w 0xf3c0678087076e 0x1bd439986a102f6 0x18142dc84370282 0xfd203ac2ad0daa)))) (q (q (q (w 0x6944ba81cd04ae 0xfd61198988834b 0x162e117823112fd 0x121601384850fad) (w 0x14d22d3c7f90875 0x16fe13985b984da 0x1f122edc2c1110d 0x124c08047c58816)) (q (w 0xb1c238805090cb 0x7a413b886280a3 0x6ac433820f0332 0xf42163c4f30422) (w 0x145a433c27304da 0x218a473c46f08e2 0x246627981ab0342 0x12b24bfc3790109))) (q (q (w 0x19cc45d45db8bb6 0x187e30f86de9313 0x12ba25ec4bd0335 0x1b7a257c4890b8e) (w 0x1c2c1db45c7919e 0x233e16984950e17 0x1a02410c3631041 0xd8c1b386e102ee)) (q (w 0x1eac24a87b6933b 0xe941c484529383 0x4a21c4c2c3058a 0xfba1d2c0ff011a) (w 0x103443649c98ce6 0xece1c983b290db 0x174a4e9c9550dbd 0x1b7a4eac0830102))))) (q (q (q (q (w 0x279e30289df92a6 0xb2c16988530dcd 0x34007898e93d3 0x263e112822b0ba2) (w 0x1744006800f0ba9 0x9b42e8c22b044a 0x17924f5c79b0eb2 0x1e84004800d001e)) (q (w 0x894136827713db 0xc3c20149ef837e 0x1dfe294877e93e3 0x1b824f9c30f0975) (w 0x146c4ed809d12fe 0x21cc35a84930822 0x1bbc36f86e7022e 0x15740ce81ab0ba6))) (q (q (w 0x207c070801f008e 0x1a6c0e682c7113e 0x16fc136827704e6 0x13cc11888e701ba) (w 0x157c0ea836a858f 0x45c43889da90e7 0x4040e3881f1112 0x1a6c4ba81cd070e)) (q (w 0x8c4279887301ba 0x174c0e9836a92ff 0x25fe279823112fe 0x1e436d827d0d01) (w 0x38213ec067047e 0x26360e6887f131a 0x1de44fac3dd04dd 0x1bbc36f840b0dda)))) (q (q (q (w 0x9f41a8808493ef 0x6cc107809d090e 0x2634070851b050a 0x102c4fb8387039a) (w 0x25fc2bb819b0dbe 0x1ba406e869b0282 0x276411884f310e6 0x1904123427d8dde)) (q (w 0x25fe0038197039a 0x154c33487f90add 0x404376849307ba 0x1bbc13e897f070e) (w 0x21cc06e869b0282 0x9f64ec823109e6 0x10142b7c7cb0aa5 0x95c1c285730926))) (q (q (w 0x37434d83dd0aba 0x15cc29387ce8f97 0x5ec28d812d06be 0x1f2c1448131038e) (w 0x15740a084f3051a 0x1a6c4ec86ed07ba 0x101447b49f981ba 0xd7c3e785270ae6)) (q (w 0x19c041851b0db6 0x4c412581c70d02 0x27e444482990512 0xdac1c386ed07ba) (w 0x504473800712fe 0x21cc37480dd0d36 0x15744ec823109e6 0xf9409a413184fa)))))) (q (q (q (q (q (w 0x214030817b06ee 0x146c10884db013a 0x71c0dd80af0a2e 0xa640e982890dee) (w 0x13cc473829b1112 0x5ea030c55d01ba 0x8444fc809d022e 0x71c0dd864b0a36)) (q (w 0x1f2a057c0dd09e6 0x184057881f04a2 0x13cc11883870dda 0x9f42ae89d90282) (w 0x137419a40af8262 0x8c413e855d015e 0xe9c1e140af89e6 0xb9416489150263))) (q (q (w 0x121c384837908a2 0x145c28d87e70336 0x15ec2bb855d0366 0x25fc40f80e1131a) (w 0x65c0c981cd10fe 0x4d6279887311ce 0x1b6c1e3830f12ad 0x14641af837908a2)) (q (w 0x20f433985650992 0x153c36e865f0cc2 0x1b7c3bc86830822 0x1bbc376857b0aee) (w 0x9f6003811a8497 0x160c28982e5810a 0x1464431844906f2 0x5bc279823111ce)))) (q (q (q (w 0x247425c433582ee 0x1de42a7865f10f2 0x23521bbc4c90dda 0x1b6c218880f0902) (w 0x221c286833306ee 0x22240e481d3066a 0x71c29a824b122e 0x1b5447381010926)) (q (w 0x13cc43986e90d36 0x4d41c3816f0d6a 0x8c416380dd015e 0xbe41e0854a8497) (w 0x20b423182c9094e 0x15cc226841d088a 0x71c29a82571112 0x1574279823111ce))) (q (q (w 0x19c30184b88593 0x1b7c10881c9061e 0x95c14481bb0c96 0x210c1bc85730db6) (w 0x136c164851b06be 0x21cc37485010992 0x2bc09a838709e6 0x158411882c701ba)) (q (w 0x146209ac24b0aba 0x158409a896f1086 0x140416380af0496 0x16fa09ac4f30462) (w 0x8c44738029013e 0x2c408d424b89e6 0x14d448b888903a6 0x1404421851b038e))))) (q (q (q (q (w 0x15742b084f311ce 0x268c00e8084866b 0x95c14481bb0422 0xef419a85731172) (w 0x13cc118855d105a 0xcd61c380ed085e 0x15141de86d10959 0x10a41a14377885e)) (q (w 0xde422886db061e 0x1594264851906be 0x198441e87fb0ce6 0x1de4208854f0cbe) (w 0x1bbc376842f0dbe 0xddc2748862874f 0x124c0e383a70a8a 0x239c1c383350202))) (q (q (w 0x5dc06e813501da 0x8c427988730dd2 0xb1c057816f0d6a 0x2c407440af8496) (w 0x65c0e6897f1396 0x4d406e82c7015e 0x239c44f40af8496 0x221a076c4f30462)) (q (w 0x2c407641358666 0x2784294888e81db 0x157414087490e8e 0x71c4c68299137e) (w 0x146c28c84930992 0x2bc15784f30462 0xc3c38b42c782ea 0x4243a18333827e)))) (q (q (q (w 0x83c39c81d5066b 0xde439a808500da 0x5dc34382c706be 0x8c06380af055e) (w 0x2c4005823109e6 0xb1e07681410166 0xa1e39c8109050d 0x83c39a81d50e86)) (q (w 0x13cc0bd809d06fa 0xabc39d86bb0282 0xb1c11880dd06be 0x2bc15780ed0d76) (w 0x1d2436089dc86ef 0xa644df855d0502 0x37435081c7131a 0xb1c39d83770a36))) (q (q (w 0x8c05782af0d76 0x2cc058823109e6 0x2772163c0ed0282 0x71c20589bf0502) (w 0x73408087490e72 0x1a8439d855f0aba 0x5ac0b78299052a 0x8c40a080ed058e)) (q (w 0x2c405782af09e6 0x73407040b38166 0x13cc47385bf04c6 0xc0c01a40ed8462) (w 0x3b406e80e8806b 0x13cc11880230166 0x236c24540b38496 0x11242b98583130a))))))) (q (q (q (q (q (w 0x146c19b88e7089e 0x24f44bd40ed8a2e 0xf7421f8621107a 0xd7c2ae80ed0e76) (w 0x71c3a3851b0506 0x843a18735138e 0x38410881d50106 0x239c0ca81930346)) (q (w 0x92c0a084f30462 0xabc06e86a10166 0x4b40bd40ed815e 0x15742b98889089e) (w 0x95c279851b0506 0xa0e1b287cc8347 0x1cdc478811b1111 0xa2400380051246))) (q (q (w 0xc0e49e8742858f 0x12e44bd84c91369 0x197c41e88790606 0x27640b782c70aa6) (w 0x1a1c0d184930506 0x75403d80210e86 0x50407082110392 0x1d1c35080b30496)) (q (w 0x239c4bf89c70512 0x3b406e84f30462 0x221a0d1c0af055e 0x218c25682c10592) (w 0xb1e279823111ce 0x404227855d0ae5 0x13cc11882c70a36 0x146c1af82868593)))) (q (q (q (w 0x202a143c2af0e86 0xa1c256850d0582 0x218c0a086bb02f6 0xc0e157873b11ce) (w 0x210421f84770c71 0x1b414183dd06ca 0x1cec181816d0d0e 0x7240ea87430592)) (q (w 0x1d04431820f0992 0x68c0d6801f0036 0x1a84059824b0282 0xa2412b8747000a) (w 0x8c4473897f138e 0xabc07680dd09e6 0x1574213401b815e 0x239c28d81011146))) (q (q (w 0xb0419083548347 0xc0e00284ad0a1a 0xc0c28d81a30b75 0x9c0ea88630592) (w 0x20c108820f035a 0xa2412b801b0e6a 0x239c076897f138e 0x92c15784f30462)) (q (w 0x6e06e80b3015e 0x3b61be837902f5 0x282031c33f00c5 0x11941ad40a180fe) (w 0xe2c05e42898422 0x181409f83b5020e 0x154c335865f0b36 0x127439b8923019e))))) (q (q (q (w 0x10c414480670406 0x18c050817b058e 0x146c28c8493006a 0x2cc125814101da) (w 0x95412880dd0d42 0x239c00782810e8e 0x74c37b84f30462 0x2bc15781cd0036)) (q (w 0x1ce42058440806b 0xf743a485530a52 0x68c39d80610926 0x1d1c01a816f022e) (w 0x239c00782570502 0x92c0a084f30462 0x2bc15780dd0d42 0x6c0e986f7039a))) (w 0x6b 0x0 0x0 0x0))))))
set_option maxRecDepth 65536 in
private def delta0 : List (Nat × Nat) := [(1,14794586003383372562438),(4,1026919682631073927),(6,1026919682631073931),(7,1026919682631073939),(8,657604719695413264),(11,125730867955240634914242567),(12,515043509127709532471063355532),(13,1085473625283616903),(17,1071953480082710663),(20,1491104),(26,596757828733822089619238641832),(27,609133602681357536392912240786),(29,16617053857906804222867419894030376966),(32,129660024460957366941220875),(37,71939720343210412343918790),(40,9224444022774076031182),(48,344406966280474424047266377878337295171718),(52,1013422079767593006),(53,1085491219280551951),(55,12322888959833724805134),(56,203421664575586),(57,13577312602188029493265),(58,4605351635813569969361220366757387449361645578),(62,8781618567368733237383),(79,132504104575136),(81,1040449725517127830),(87,132504104591390),(89,132504104591511),(93,116010691936410),(105,33801083857720534242867136353181743058564153622553),(110,153),(111,9335169526511208620205),(112,1085464278964977830),(118,8892272009660383592600),(119,1040450275608510671),(128,76171219038350535755694252),(129,12953436313),(130,343046003067741820520903908487029113602192),(135,37783396483988588098945098),(152,74357977810813690886922390),(154,1135037413930393772),(168,123154966519841),(171,381132868086438622483239765877504878977034),(174,37783101309053012338253841),(175,32342344752912628822712334),(180,16577749207),(185,188574029594706),(192,1378131176279400466),(193,91819019944070),(194,94018043199622),(195,98416089710726),(196,124804368777350),(197,14905419600110310195234),(198,92918531571846),(199,95117554827398),(200,99515601338502),(205,1917155),(210,619044074872357046890982957110),(211,74357719601440902302064809),(216,69521167552049472674644102),(217,1035927981128999046),(220,69520872399639044158505094),(222,1071984816164249742),(224,68725718106141),(225,15704342583),(226,5111783788617578445619955035177160),(229,1342097980676988938),(236,1053937981860438154),(241,130870204740245898366631948),(252,124825428261896389619474479),(267,13577348635934796931113),(268,12802184519386679918606),(287,113811266068619),(289,138004280434854),(291,819754099637698706),(293,132504104591520),(295,15975402818378152689684),(297,137455396626602),(311,4464634536726975152160),(318,85772309971079),(319,1491118),(321,36573843403002460833521681),(323,328071750991317586471249788747647813935133),(342,1490991),(351,14794739153262386675778),(358,37783396384898396348194841),(359,36573806428446221117038606),(362,13208337187768711700559),(363,247615513981987629636415406086),(364,136903627759817),(365,557140120735975914954952679531),(367,1860116945413357610),(368,7464516054659725371000093319495710),(369,8523395679932774801543),(370,7600761205132021063818),(372,5091464235976343886985853390094470),(377,8818512056613516525702),(378,589328980125787104889837568134),(381,1085466478122491934),(384,1058470171071864970),(388,12765709898993713274909),(392,1135002771730112558),(395,12175256455500821782538),(398,75566645434563580237529226),(406,128452353245149422426865676),(409,2170443156859309796560849382588430),(410,318534537220799876854692193471059435110414),(414,129204361674894),(418,9298240000218438680622),(423,8781442908838840983698),(426,936862535504150670),(427,1085495067505451184),(432,29319808829440770737152026),(437,1126030760538923178),(442,1026944424327389391),(445,309519165923766794971609792538),(447,1085492869623087313),(448,8302034753246612430993),(449,74962293209714411527602344),(450,42041906573286462910190740254600921118),(451,136902151077918),(452,594279229125663118201359810704),(454,4280086028447740739658),(458,104576031414278396255133725),(461,2089306092920087586909012038434833),(465,4990042282019698238153872857251974),(466,386607293668238145668508312490921693446161),(469,9076798001593969721415),(473,3357703786016069435418),(477,136355885293748),(488,810743601982406702),(497,1121521666105204940),(501,67103316034432798030946439),(502,1076465869292830766),(503,14020088512500718198876),(504,1117015867454570648),(506,596759038582136557562831954065),(519,1711498158918238300),(521,74357129233564151586283658),(525,2515266406971510306941989988876316),(527,41543202666143019332822165899757109262),(528,9335151511563212169394),(545,544999333566365746),(549,1067482316048539678),(557,1126032413497737399),(560,16040878255),(561,14832787611),(562,136355079839911),(564,2454431560583041301546289728946210),(578,128106460790951),(589,74357719556374115676020878),(596,1117024664621465768),(597,4280113056093288677446),(598,1117020816129196200),(599,614092617278964055144869986470),(601,8458680984928513353349666960007250),(606,16846184619),(607,8486466149785069477952),(610,9224435015574619766957),(615,9076798002144061587654),(625,1135039063399416012),(626,13208904641871515795486),(627,1080994218401956012),(629,76171182144862937689981130),(648,309520072655024991892088078391),(650,76171219038350535755956428),(665,137450698784907),(666,71939498793112749145948328),(668,138555110105268),(669,136355885252788),(670,1139545961427427550),(671,1112455085839638614),(672,4464580496829713006630),(683,16108036313),(685,139104865837229),(691,76171477274722924019638302),(692,1126029111405699226),(695,4464580493531446706208),(706,14351864145614343323654),(707,68725987057694),(708,14499438098204019736582),(709,58337386208482034704834614),(710,14315123789751604543522),(711,19948973322278186973741062),(712,15089733908562725388294),(713,15089887040847405711394),(714,135255904051422),(715,3481969),(716,4612231017761222754364),(717,3547423),(718,1508153725966936489550675282415755470007947581639524622366),(719,11252964273515818975266),(720,14647165183078376472610),(721,3350797),(723,1932097572630626336),(724,3514641),(725,3547409),(726,3514649),(727,3547417),(730,3514653),(731,3547421),(732,589328374592826512667405811880),(734,12654610566797003505678),(735,71939498851663392659595436),(736,3023121),(737,1116988373489066030),(738,247603725590029681966163705866),(739,14361976862),(740,14942313105852063088706),(741,3350827),(742,864790096045736000),(743,11326751267404990971970),(744,69521647212432485109850214),(745,80273610948638),(746,1035908187906162790),(747,6937173411010591976434205861265423),(749,623996741945458426917663637672),(750,1080944184179867760),(751,702641815480746012),(753,1126030760538923181),(754,1116972981198831736),(755,3547457),(756,1053922586415644778),(757,2028448957264014187361744988487686),(758,136355885244595),(759,9224444023323697045643),(760,8781650092566124257351),(761,15052993570294320398402),(762,29319845722928921511723030),(764,34156139369251542462447686),(765,3023183),(766,137450363265163),(767,35062796835976815147876431),(768,3481935),(770,3383639),(772,29319845736440270485192726),(774,3514711),(776,963870381923000374),(777,139104261865692),(780,3514715),(782,15771869323),(783,100949254004971905676337182),(788,34156139369260888915304480),(789,1562793056464879630),(790,3023207),(792,3449191),(793,3481959),(797,3416427),(799,32342381650910975959056410),(800,8892118868581959295122),(801,27808651554922487624187926),(803,1067475718978773158),(805,130853629149353),(806,41875712501565594266667604023073931464),(808,72846193360510996046315680),(809,4280108549743808397350),(810,3449203),(814,106392187303933482755342368),(817,36573400654127492019470361),(818,12618036867212637823055),(822,1026919683100868776),(823,1053937981860438171),(825,3416445),(826,15772000410),(831,3383667),(833,4612231004015917719577),(839,1544778107864006670),(846,684627416971264024),(852,106394769969709789265723471),(855,9150666047626010296409),(859,1126035162276806863),(864,138548934877277),(870,1134986279055695888),(889,783706608773414958),(891,100065357152390),(893,864771402066083904),(894,927821796849270862),(895,963850593868234838),(896,80273610948698),(897,1008886590141939808),(898,125903880405126),(899,36573400654127492019494937),(901,4464580488583308689430),(903,104576695564619044209549341),(905,1135006073687965820),(906,9113475282316537806894),(920,1573046),(930,16107618416),(956,138555109056542),(959,1135024761962668118),(988,1562792506373488654),(989,3383655),(990,16643981377),(991,4464634540576004128806),(992,3449209),(993,37389040621124748526836613744331415600),(994,37783396411922196893794330),(995,616567892894588977933727752392),(996,13577312604388730871887),(999,4464634536726706651168),(1000,13577312602188096741393),(1001,13872496542763753201752),(1002,37783212016548399215509552),(1003,1049465169229701254),(1004,36574286196931022469922886),(1005,164715443065075300034506988143020549177378),(1006,8781546492180361756807),(1007,12987016787981905813536),(1008,12987016787981905403921),(1009,8781650092566124806215),(1010,115157305270472018808766543),(1012,9076798001593903030422),(1013,4464621031976212299824),(1014,37783396483988588098945072),(1015,1139548161054187691),(1016,74357719601440902302064815),(1017,37782916796574629366071325),(1018,1126030764230295767),(1019,871568124268244830591187165214),(1020,3514721),(1021,3383643),(1022,2892123),(1023,86322065752154),(1024,1657454962584191024),(1025,1134987379708313724),(1026,1126036262728073396),(1027,1040449725382910154),(1028,1139536065151606984),(1030,9335178522163108225184),(1031,1085491219147604166),(1032,3449175),(1033,137451168759978),(1034,3088727),(1035,1107986124788383891),(1036,1108003718115410067),(1037,4340945744509329376183600873127950),(1038,106114617548960),(1039,75566645186838110861066270),(1040,279805582297415733729370046486),(1041,9298028306845622304814),(1042,14315123807345938333762),(1043,16980590821),(1044,8781438402490166108299),(1045,9224443994183149396102),(1046,139104731644126),(1047,1139548161323139252),(1048,16979935386),(1049,6752183951195412414550),(1050,1071985915743035558),(1051,129758144315567),(1052,137451235877018),(1053,1126035162746593487),(1054,3383631),(1055,29319698112943136232964110),(1058,3416411),(1059,75566866556728559259795485),(1060,3394610785512998879258),(1061,105558955417664),(1062,2744607),(1063,1292577078822617102),(1064,5839151134),(1065,1044962120432017583),(1066,1040432130981970062),(1067,123709353738286),(1068,1573038),(1069,13208413754460270542886),(1070,122607291908235),(1071,128649773473822),(1072,1121520016703463627),(1073,614091106047893552814687125672),(1074,76171219038350531997565033),(1075,869295345074798638),(1076,137451235877034),(1077,1085498366644265136),(1078,29319808829433623911571482),(1079,9150593984535890436142),(1080,138553498763357),(1081,130857655730351),(1082,194072191901784),(1083,122609975689246),(1084,3383659),(1085,3088747),(1086,122601989652510),(1087,136351657074840),(1088,279807093823638639888784769041),(1089,1711436585998450748),(1090,3039601),(1092,16778698906),(1093,623997346814196569211392548894),(1094,4612231017761222656088),(1096,136126905203972540193729894764697861832713),(1097,16616688715103144019930474951534026758),(1098,206716306915413),(1099,1693419988130209817),(1100,139105000063069),(1101,3416435),(1102,36574286196931022469922898),(1103,71939498851663392659595418),(1104,1135033558055690342),(1106,1884387),(1107,9224444022773874122891),(1108,9224444022773874024587),(1109,299615645461932318731236802577),(1110,139104999932021),(1111,3481963),(1112,1139548161054744749),(1113,1612347497383510054),(1114,9335151511013455913098),(1115,1612416766616289350),(1117,14020088508102268911676),(1118,9224435007326000218176),(1119,609136020754357694537386868879),(1120,609136020754357694537386868870),(1121,13577366650333239574576),(1122,1040449725315760270),(1123,1026942225639637192),(1124,609135416291474911569611726998),(1125,7505100685139524835877697606008896),(1126,614091106047893552814687387848),(1127,36574175471422336863428630),(1128,128656552321179),(1129,1026944424662982860),(1131,74357719524868162489761927),(1132,544999333163630674),(1134,1107986123713830951),(1135,1116998272785162392),(1136,9224448526923861672106),(1137,76171514222283412347748564),(1138,1693419988130127897),(1139,132507124932784),(1140,1044962122311327951),(1141,614092617020673604367376777366),(1142,7896026172012156600345),(1143,36574175471427284195606553),(1145,74357129229024814341152903),(1146,1013431976446238880),(1148,9224435015573008892003),(1149,16040411290),(1150,20771641895409547508742027653908070434),(1151,12987016787981636993041),(1152,29319698112943136233275424),(1153,13356005721448725102666),(1154,12765709902292852490266),(1155,8781650092566124912779),(1156,29319845736440270149648410),(1157,8781650092566125264971),(1158,12987052816778924392473),(1159,75566866520701961398607918),(1160,309519165923762284772831928334),(1161,4464621029227030577222),(1163,16778698922),(1164,614091105974070521880817033383),(1165,190773388542056),(1166,58829174300702),(1167,8781650092016033906769),(1168,8781650092566125297799),(1169,9150404799260976144438),(1170,1589832798117167152),(1171,1121520017039089872),(1172,1103448436139376690),(1173,1067476821644869837),(1174,34156139337732942207516704),(1175,1612398074985767010),(1176,37783212016548400826384464),(1177,71939609662745419994742919),(1178,1657452763561164880),(1179,36574286156395326617550880),(1180,96218677321870),(1181,240188175867049786649616834577),(1183,1117015867252736089),(1184,9113741038131101425834),(1185,123706736386193),(1186,1612380482799722594),(1187,231455318769768),(1188,1116992771535577142),(1189,1040450275608486035),(1190,106115153985566),(1191,3615971714397513334806),(1192,1080994218402029740),(1193,1540281106246066198),(1194,1540281106246066246),(1196,3394610784962370650134),(1197,36574175493945280184918033),(1198,4612231007314787958809),(1199,8781582520977380950161),(1200,9113623914304152846481),(1201,1666400589724794962),(1202,29319808829438021958082586),(1203,968374537145409671),(1204,36573585126071828809498650),(1205,8892402596457995182222),(1206,8892402596458196713614),(1207,16980476124),(1208,1080981022584717456),(1209,31133197558862717653696526),(1210,16778608787),(1211,502658667793710523371558977568),(1212,589314471097134509616406077457),(1214,1860036679789371414),(1216,1080977166776803345),(1217,1112518312389370022),(1219,9076870069634777792678),(1220,15385147569556775731260),(1221,98416425255046),(1223,71939498851661743459262606),(1224,1612398074918617126),(1225,135255702618319),(1226,9076847545038497456278),(1227,32342566145363964701524006),(1228,9076870067985174356103),(1229,9076870069634777342087),(1230,7121168354119737008158),(1231,5030646715912979893408759540793490),(1232,1657439569421631536),(1233,1071953480082833547),(1234,584376613956038117154964471947),(1235,703177750965524787600633831443),(1236,34155733468823776722681870),(1237,9224457533572756381866),(1238,623989790068512244248981635227),(1239,12322934001327489499150),(1240,4464621029226962952209),(1241,98967590600734),(1243,27808651518889292021841934),(1244,7084360468456138932288),(1245,1067447679351627914),(1246,1860030631871332366),(1247,100067639132328),(1248,9298276032309361516649),(1249,12322906976431257542670),(1250,9187519004480523329683),(1252,15385147573955225018460),(1254,1085473625149415454),(1255,9335178535360402374828),(1256,1125996124446056582),(1257,1540279456911376414),(1258,932341339932188702),(1259,245784),(1260,15033876576),(1261,76171476923397072302096409),(1263,1540279456911048726),(1265,13872915380278078455833),(1266,9335178533160976031916),(1267,1860035030454353942),(1268,70124449834157238676676638),(1269,8486326529956726489152),(1270,1116991675178483832),(1271,869295345276149880),(1272,12765628834200420999194),(1273,13355924648408021327914),(1274,4464634536726974693401),(1275,9298275959185663574041)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready0 : fits4 (runProg 6 (evenMask 217) (s1779136,get4 s1779136 0) prog0).1 delta0 = true := by rfl
set_option maxRecDepth 65536 in
private def bank0 : Store4 := carry4 6 s1779136 delta0
set_option maxRecDepth 65536 in
private def prog1 : Prog := (q (q (q (q (q (q (q (q (q (w 0x71c14280610201 0x13cc118816f022e 0x74c37b81cd0496 0x71c28d40638036) (w 0x8c401a806301da 0xd606e824b09e6 0x1ce4294891b0e1d 0x286157855d0e92)) (q (w 0x1ce439b88470cc5 0x22242c18107085e 0x129412b87470142 0x6f40d98483001e) (w 0x239c0bb80850422 0x1a8412584f30462 0x1cd400d86f701ba 0x68e24980af055e))) (q (q (w 0x1fec39c88470729 0xf7405085530cbe 0x3c12b82810e8e 0x1cec24982af038e) (w 0x13cc11888e70346 0x6c37b80dd0d42 0x2bc15786bb0e6a 0x504143873a8143)) (q (w 0x6ca0d1c2af0d76 0x15cc10881bb034a 0x68c0bb844f010a 0x28428d81010aba) (w 0x1d0c12584f30462 0x6c0e986f7039a 0x2bc15780350e6a 0x18443282828347)))) (q (q (q (w 0x1cec00782810e8e 0x5bc08b80630d0e 0xd439a81a302da 0x239c0e981cd0dee) (w 0x92c0a084f30462 0x2bc15780dd0d42 0x94414a40358036 0x1860058047048e)) (q (w 0xe4c06783cf0be9 0x1d2439c87370816 0x45c05d88310146 0x6cc03086f7010a) (w 0x5b40b7873b0c96 0x1a84059824b0282 0x6c05782af01ba 0x8c4279820f01c2))) (q (q (w 0x20b443f813480c7 0x1f5c4a084a5101e 0x146c28c8431090a 0x8c403f80ed02f6) (w 0x18410740a389e6 0x18611884f3006a 0x2843eb84a510fd 0x184042809d0a36)) (q (w 0x38410780630146 0x13cc1188743006a 0x374057824b055e 0x25d437b40358036) (w 0x157c023853280c3 0x75411884f3041e 0x157c0ea8061006a 0x12a00dc01b006a))))) (q (q (q (q (w 0xb0426a882b0af6 0x9dc25684650b7e 0x13cc11888e70a32 0xd60d581a90342) (w 0xd444f80470109 0x13cc11888e70a1a 0x1f1440140358352 0x20cc2f287030097)) (q (w 0xde407687ff022e 0x41c02384dd010a 0x50444f80dd0b7e 0xd428d81a90496) (w 0x239c05982771232 0x13cc00d80e1041e 0x19943be40358462 0x154c3d487730f16))) (q (q (w 0x188431286050f82 0x1e5c331878080c3 0x18421d86ab0eee 0x124c4ca8871127e) (w 0xa5c28d864d0af6 0x27426a84dd09be 0x41c0b6817700fe 0x3742df826504ba)) (q (w 0x9dc48c889f006a 0x239c070820f0356 0x92c0a084f30462 0xd600d80b3015e) (w 0x239c01a81cd0b7d 0xd600d84f30462 0xf42030c44908b5 0x9fa031c9cd0562)))) (q (q (q (w 0x174a04ec03504ee 0x19bc14c40a18562 0x1bca051c19710d2 0x9b413f40a18142) (w 0x243c4ae40af806a 0x1cb438f87210e5e 0x9ba059c5390d3e 0x1b843bc83dd0816)) (q (w 0x1bbc34d86ed0dbe 0x27401a80b30562 0x134c41740b3815e 0x157c057809d0166) (w 0x8dc11d80628177 0x282031c0af006a 0x286004800d001e 0x2ee0a080dd0175))) (q (q (w 0x26ac4ba85ef0235 0x2840e884d50cea 0x157c057827f04e6 0x13b403188e7006a) (w 0x165205dc0bb02de 0x28209ac549085e 0x239c05d809f04e6 0x2bc01a827f09da)) (q (w 0xac44d940a180c6 0x27c13980bb90ce 0x68e057803504fe 0x2bc01a80bb04fd) (w 0x696331871c8177 0x10444358453085e 0x137c397842d00d2 0xdfc084851909ba)))))) (q (q (q (q (q (w 0x6640b788570d72 0x169a0dec2b10e3e 0x154c39786690816 0x146c28c849309ba) (w 0x145c26e8310846f 0x18943e085530926 0x8dc1af843f0f9e 0x5040de872107ba)) (q (w 0xac434f871f0e5a 0x15c405941bd81ba 0xd7c28587cf0a4e 0x15e40d180dd0282) (w 0x10ac30980b2846f 0xb0c141868502da 0x14741c184930582 0xf7411b85790282))) (q (q (w 0x1c6c39080dd0d3e 0x68c05d81bd09e2 0xd4158872d00c6 0x13740594237813a) (w 0x15e406e8141046e 0x18c0d180bb037a 0x69211bc035013a 0x1cbc4d6841111a6)) (q (w 0x7a426e84df11f6 0x66442b837f0b02 0x696158871f0212 0x15c430a8527128d) (w 0x114c202842d072a 0xe0c24982c105fe 0x1ae41bf81a50a3a 0x1c6c11b816f10ae)))) (q (q (q (w 0x6f42c0857909e2 0x1cb4394871f0d3e 0x18c04e80350562 0x6640d180dd0142) (w 0x157441741a58176 0x41c0e4863e837b 0x147211bc299052e 0x97c47583c308a2)) (q (w 0xe2c1c986dd046e 0xc3c42f8779071a 0x13c427786db0dce 0x8de37485810afa) (w 0x8dc28c806110c5 0x197c18789bc80c3 0x1ac3bc854f0db6 0x1464249835f06f2))) (q (q (w 0x104403085790a2e 0x66413f81bd0dde 0x1b7c37686e90da6 0x270c36d40618d6a) (w 0x14541af837900d6 0x20f43e0854f0926 0x1de42b286710cee 0x1bbc37686e90af2)) (q (w 0x1b6c076835680d7 0x10042a7830f0926 0x19c433b87fb0f82 0xa6c08387790aca) (w 0x137c377841100d6 0x18426481e909ba 0x18c057816f0d6a 0x1b4c05d81a301ba))))) (q (q (q (q (w 0x1bb405086e9006a 0x1860d286df013a 0x9bc29388b10165 0x15d2031c1a30282) (w 0x101420586ef09ba 0x1b841ee86df00c6 0x18e34d809d0dda 0x1b84031855d13ed)) (q (w 0x2ec0d2869b00c2 0x68c0a0809d01ba 0xd601a827f04e6 0x18637382b10e4d) (w 0x18e37782b10e5d 0x1ae26e88051161 0x9ba04ec1e9052d 0x9ba050c4050a4e))) (q (q (w 0x1542057c3dd082a 0x10bc1e187c10796 0x198c2b2871d0cee 0x97c38f83990822) (w 0xa5c4ba810704c2 0x215c36980630536 0x7a4264816f0d72 0x2232059c27f10ce)) (q (w 0x1c7c49584110796 0x2cc2bd855f09c6 0x1ae403180350992 0x23a439340b382de) (w 0x153c38d8493092a 0x19dc3fd87c1072a 0x198c2b2871d0ce2 0x1c7c26584110212)))) (q (q (q (w 0x2ee2af87290336 0xd9c187806d136d 0x13d438d872901db 0x131439441a389f6) (w 0x19cc20083ef060e 0x153c32f86610ff6 0x68c4528061092a 0x1c742a4842f0b06)) (q (w 0x9fc20881090cc6 0x1f6a030c6d30176 0x2ee2a8854f07be 0x1cac05980610e3d) (w 0x9fc4338063006a 0x5dc342816f0d72 0xb6c1af88c28167 0xf0c21188d28347))) (q (q (w 0x1ae438e8137085e 0xe2c38f80610726 0x98412f80c50a46 0x1cac14b8975047a) (w 0x3c442b8725006a 0x7b40f581e504da 0x219c15c82350d0a 0x18632f867f04fe)) (q (w 0x15ec2af81a30e51 0x1cac333859700c2 0x18615c8215006a 0x98c12f8243052d) (w 0x116447a80690fd2 0x125438e8727085e 0xf2c1ea87150926 0x79403085510a9e))))))) (q (q (q (q (q (q (w 0x1cac43380b30572 0x9fc12c8063006a 0x25f432f406181e2 0x374030869e8167) (w 0x147c1fc83ee80c3 0x9dc030872c826f 0x9dc2e1406184fe 0x18613f806300c2)) (q (w 0x18e15b85e30b7d 0xae414b81fd131d 0x1e8429487a2834b 0x1794294880283d7) (w 0x7ac004800d001e 0x324189858e846f 0x22bc09f8347096e 0x196c32b859b0c02))) (q (q (w 0xb4c427813e8193 0xe2c45f877d019e 0x117c1b380c90a4a 0x1dcc083823d0996) (w 0x7414b87a90f5e 0x13e427f88fb00ce 0x16042bc857d09fa 0x4c0d4820d0416)) (q (w 0x1d8c0e6822503b6 0x32c18a858e8193 0x18ec09f8401096e 0x18d4317859b0c32) (w 0x17c0f7423b8c6e 0x1724191824789c6 0x11ec24c84970316 0x10443d4845f0476)))) (q (q (q (w 0x6740d580670996 0x83410787af0f16 0xa542bc855f020e 0x1794053824512ea) (w 0x1c343d981cd03b6 0x227a128c6cb0ec6 0xa0e0e6822511f6 0x15e4105825d052d)) (q (w 0x2c1a78047050f 0xa1e143820e8513 0x1ecc34a80c90d61 0x37401a87790a52) (w 0xa1c27f808504ee 0x9cc11b8225039a 0x1ac2064c26d04ee 0x14a4297853104a2))) (q (q (w 0x32410681a90ef2 0x50423580dd006a 0xa2415c817702de 0x8940e681eb0506) (w 0x9b413b8273046e 0xf0c3bf40c980c2 0x4fc2a980cf0796 0x18dc3dd859b0cbe)) (q (w 0x264c3d8845f08f6 0x99405c89c10f56 0x200c0ce81ab04c6 0x13fc0418431041a) (w 0x1acc3db8067020e 0x170404b425181ba 0x62c10f802d00e6 0x91c16783230b92))))) (q (q (q (q (w 0x13f427c89c10f56 0x1dd40038367069e 0x14ac2968251010a 0x1c443b286b30d2e) (w 0x32437787b50f6e 0xa0c144828700ce 0xae40a0816f02ee 0x8dc0ed8225039a)) (q (w 0x37401a846b03d6 0x184139827704da 0xa241728286805b 0x5bc0e681990506) (w 0x18411282b902ee 0x1e1420886c6812f 0xf2416585410193 0x101422983cb07e6))) (q (q (w 0x216c2f8840083d7 0x1fec1f787a50f0e 0x1984339865f0f76 0x7ac24a80c884a3) (w 0x114c1e182e88193 0x32412841eb8862 0x22cc3d640c98862 0x3243d542518f4e)) (q (w 0x197c3dd825110b6 0x8ec23f40c98aa2 0x1e2c208845f0996 0x1ac436587a90f5e) (w 0x1bb43d987630f6e 0xfcc1e482cb0192 0x29c05c81eb0796 0xb0416283710236)))) (q (q (q (w 0x9944c98583048e 0x8340ce81ab04c6 0x25c27f80830862 0x5040b7817700ce) (w 0xae414381070512 0x76c11281cd0506 0x9dc06e80350332 0x16fa04bc02d00c2)) (q (w 0x32613b87a113de 0x9b42df8201131d 0x125422f87be83d7 0x7ac3cf879b0f3a) (w 0x240a0f5c0c9033a 0x21e433f8673026e 0x117c2a7865f0cc2 0x1e0c3cd879d092a))) (q (q (w 0xefa09bc79f0f46 0x3ac14a83cb08c6 0x1fb416d87c306a2 0x9ac2ee85e9030a) (w 0xadc411898f0ba2 0x19b4006800f042a 0x7ac09b85bf0012 0xb406e80351326)) (q (w 0x324218827304da 0x7ae030809709fe 0x18e13680630349 0x4dc0d2c1d50981) (w 0x15dc130806308e2 0xd427f80c903d6 0x1844528097005a 0x4dc2af81a480c7)))))) (q (q (q (q (q (w 0x263a0d2c8a508e2 0x24006822f010a 0xd406481a50b7e 0xa5a064c27304da) (w 0x19b4006800f030a 0x4dc3d041a58012 0x15e409bc4f9034a 0x9b401a80630192)) (q (w 0xb4030827304ee 0x3c0c44063812e 0x3262368009001a 0x18c2a381ab095d) (w 0x32413b8061006a 0x18e1368273012e 0x18c2bc84fd026d 0x9dc139802d012e))) (q (q (w 0xb6030803504da 0x1ed2030c2410cd9 0x10443c540638a52 0xd9c19940978d96) (w 0x16dc33e41378212 0xa8c02b88bb024e 0x6960e187428313 0x1a6c37786830dd9)) (q (w 0x14120e1c2af0dbe 0x117c24a8521110a 0x16842f082a483d7 0x1ad415786ba8477) (w 0x1fe42c3843c84a3 0x1a041b785070c9e 0x5b401a87450282 0xa4398816f13b2)))) (q (q (q (w 0x193c3fc865c8507 0xabc343836f0a0e 0x5b40b789d90506 0x78426882a304a2) (w 0xd43a280290282 0x50432e41e18e62 0x8ea141c36f0052 0x230c2b2821f049a)) (q (w 0x200441b423b8996 0xa6c37b897712f2 0x75427c861d12ea 0x1ce4205823b0e86) (w 0x1cf437a814104fe 0x19cc313859706de 0x5b434382830c46 0x944014816f13b2))) (q (q (w 0xacc01a874503c2 0x102c11d424d8e62 0x1bd42af87430e72 0x19cc126836f0e7a) (w 0xa0c31386230b2e 0xd43a282b30d0e 0x5bc4ec816d03c2 0x936014873104a2)) (q (w 0xb8436f83070801 0x21cc14d8215020e 0x1ba42af81d509f2 0x1fec2cb86730476) (w 0x10f431086270c46 0x7840a082b304fe 0x1a041b786e30d9e 0x27640b6824d055e))))) (q (q (q (q (w 0x1d14014825102de 0xabc2c38731006a 0x9440b789d9049a 0x1ce211dc0290e62) (w 0xd72126c6df055e 0x107a141c0830fba 0x1a0436d82a586ce 0x1a1c15287348587)) (q (w 0x932152c2c3055e 0xb1e11d82c38822 0x1cc401a82a50e89 0x1de2152c27f09f2) (w 0x1cd2164c949055e 0x267436d42e18b16 0xa413f82e1055e 0xb8639880350e8a))) (q (q (w 0x46a164c5610591 0xa044df42e5809e 0xb92174c731050a 0x734172c29b12ea) (w 0xbfc17482c885ff 0x159413f823b023a 0x132c25c88af0cf2 0xb940e481d5034a)) (q (w 0x47401a874504fe 0xc1c39882c70476 0xff408485c685d3 0x3544a942ff8802) (w 0xc0e34d86d50dba 0x1a8439b80cf12a5 0x18544088303055e 0x2ea188c24d05fe)))) (q (q (q (w 0x119c34d86ed0722 0x240c08482bd02fe 0x1f0420083fd0972 0x19c433b87fb10f2) (w 0xc4443082c90aca 0xcbc19884530796 0x8ec15081e10646 0x15ec1838175058e)) (q (w 0x157c0d284cb049a 0xd43a2802905d2 0xadc11f42bd8e62 0x157c15e831b0642) (w 0xa4398827f05d2 0x8544d08358857b 0x1b6a174c23f0102 0x1cda189c735055e))) (q (q (w 0x70c36e431b9246 0x1c1c39b41c3855e 0x70c36a86a10e8e 0xc3405d4321849a) (w 0x1a843a384010722 0x42439986f50e7a 0x19c43fd82af0612 0x132c2b286770f82)) (q (w 0x164186832c8647 0x15441ec80bb06d2 0x1b8c34d86810dda 0xd43a286d90d9e) (w 0xa4398817502ee 0x19dc3e08323065b 0x78416485650cf2 0x5d4163823b0542)))))))) (q (q (q (q (q (q (q (w 0x157c0d284cb049a 0x1cc401a87450052 0x23144cc86f68647 0x1cc401a87c7138a) (w 0x14dc0e689be865f 0x262c05881c5052a 0x235c01b83c301de 0x19c43fd83090716)) (q (w 0x158419785270aca 0x15dc2bd82bd02ea 0xa14265819b0af2 0xb641f4873f04fe) (w 0xabc34380ed0626 0x93411d810902ee 0xb1c014855f034a 0xc8c39880350e8a))) (q (q (w 0x20446281b8806f 0x9fc01b800503a6 0x1a1c0768313057a 0x8ec0848177055e) (w 0xa42af81a5049a 0x1cc401a8745058e 0x20442eb813e806f 0xffc30d86150b36)) (q (w 0xdc39b80cf0726 0x1a1c35080ed0626 0x1d140a082af0212 0x5dc163823b006a) (w 0x15ec15e873102ea 0xa42af81a50af2 0x24d42ac4037849a 0x144430585270b2e)))) (q (q (q (w 0xb2c1af84510772 0x2242076c35d06b2 0x4840ab80f907a6 0x14bc2d7884507fe) (w 0xc3418a860f0c0e 0x3544ac83b90a22 0x73412340ef814e 0x4861b882b7070e)) (q (w 0x275407782cb06a6 0x214406a80ed0102 0x8ec08e81410ac2 0x15dc2bd82bd058e) (w 0x694265824d0af2 0xc8c01a87450abe 0x1b8c36786d904fe 0x5dc34081750d36))) (q (q (w 0xdc36a87310052 0x4742b0812081db 0xdc19181770476 0x157c0d284cb05d2) (w 0xaf42bd85790052 0x9fc39880350e8a 0x249c1d681c481df 0x19e42cb80ef100e)) (q (w 0xb1c2b085270aca 0x6942658577057a 0x1cc401a87450abe 0x1b7416c83e90dca) (w 0x3be191803701da 0x1f1c19780811189 0x3b436e82d901de 0xaf4398803504fe))))) (q (q (q (q (w 0x157c0cd85790aee 0x3b601b86e50646 0xefc00f80b501d1 0xb2c107820d078e) (w 0xadc1c385f9039a 0x9fc1f481050926 0x1b6c1b386e502ea 0x1d1401481770d02)) (q (w 0x41200fc731006a 0x185c1e58597126a 0xd43a282ff0622 0xa4398817502ee) (w 0x7c12685770af6 0x3b436d8367061e 0xc8c01b86e50d02 0x157c0d2824d0996))) (q (q (w 0x15842bd85770af2 0xb1c11d80350e8a 0x7e398802902ee 0x26741b382af0d0d) (w 0x1cc401a87450052 0x1b4067813e806f 0xabc34386a10e6e 0x132c41b81a4816b)) (q (w 0x217c16a40e98992 0x204a076c6dd0dce 0xa04077c9bf039a 0x1cc413f801f050a) (w 0xa04077827e820b 0x15f42bf828281df 0x6e6082854a8243 0x117c0e2c2af0e81)))) (q (q (q (w 0x72412684b7065a 0x85409086f712ea 0x165c3e082e90a0e 0x19c433c867710f2) (w 0xb242758565034a 0xd7c1b881b902d2 0x8ec15081e10ac2 0xaf4074801f058e)) (q (w 0x9fc39880350e8a 0x4862be857f020a 0x153a0b4c1c50dcd 0x1f0425b853f092a) (w 0x1594338867710f2 0xd43a283b10592 0x6940b4854b0e62 0x1bdc4ba81c903aa))) (q (q (w 0x48449083590102 0xaf4074801f058e 0x9fc39880350e8a 0x4862be857f020a) (w 0xcb40dcc6110611 0x7842b0824d0386 0xa40ba823b0542 0x1f0433887fb0cf2)) (q (w 0x41416485650cee 0xd43a282bd01d2 0x70e163827f0e62 0x15f42bf80831265) (w 0x7540e181a4838b 0xba40e286f712ea 0xb242b286790b2e 0x7c16381210a8a)))))) (q (q (q (q (q (w 0xd43a282bd01d2 0x15fc082827f0e62 0x151436e41218afa 0x12542a886e707aa) (w 0xc6a0e1c69b0dda 0x12542a887410a8a 0x1f040e182af0e8e 0xb1c2b289310cee)) (q (w 0x1d1415e80e902ea 0xdc082827f006a 0xa40bb81210626 0xf5446741218e62) (w 0x41416481208387 0x71627f883a8243 0x2d2141c1050591 0x278c37640b58212))) (q (q (w 0x10bc12680b50d36 0x1cc40ba81770282 0xabc37640b58052 0x13f40b484950e8e) (w 0x166c3e080b50b06 0x1594498867d0cee 0x71418980370506 0x7c07481050242)) (q (w 0xa413f8177057a 0x8ec39880350e8a 0x3740bd401f858e 0xa411d811d016b) (w 0x167c11140e9803e 0x1f242838105836e 0x13e41b5412186c6 0x88e2af81d5036f)))) (q (q (q (w 0x8bc09084cb0e86 0x1bd439e80e9010e 0xacc156827f055e 0x165c11d82a103c2) (w 0xa40a087df0c4e 0x1cc401a8745058e 0x1ba2141c01f13b2 0x48411784cb0446)) (q (w 0xacc156827f0d02 0x165c11d82a103c2 0xa40a087df0c4e 0x1cc401a8745058e) (w 0x1b8c367801f13b2 0x21c05a41218506 0x8ec08e80290242 0x7344af40b5803e))) (q (q (w 0x1cc406e838702f6 0x48613f84ff0052 0x7c05a83130592 0x1a6a141c23b023a) (w 0x1fe43e087f7112e 0xa0c2b2867b0cee 0x1d1401481210dda 0x8ec08e8731006a)) (q (w 0xc4c00f89d9058e 0xdbc4924121816a 0x8bc0bd86810fee 0xa413f8121042a) (w 0x47439880350e8a 0x48600f89d90476 0x8bc343836f1259 0x4142814283842a))))) (q (q (q (q (w 0x29c03a41058a0e 0x1cdc37b8109062a 0xd542198027049a 0xc1c082835f06b2) (w 0x7240ea87430972 0x1fc0b8820f0422 0x21e42cb80e9010e 0xacc15686210c4e)) (q (w 0x8ec150811d03c2 0x8fc39e86f509fe 0x276409082af0506 0xd43a282c7003e) (w 0x9fc39880290282 0x6ca013c0b50626 0x1f414286f71296 0xf3c1ee87370e8e))) (q (q (w 0x1fc0b882110d42 0xf2c1af836f0d0e 0x8fc013843b087a 0x50409082af0506) (w 0x1cc401a87450052 0x13fc00f89d9058e 0x7e13f80b50626 0x157c0ea82e5106d)) (q (w 0x7c26484cb034a 0x1d1413f823b023a 0x229200fc731006a 0x1bdc0418213035a) (w 0x20dc18c827f12ea 0x157c26481d50982 0x1d1426581a509f2 0x9e13f8731006a)))) (q (q (q (w 0xa942b189b70499 0x22940d6821300ce 0x13c11782e10dee 0xa6c1b5823d020e) (w 0x9c189829712ea 0x13e441b84c1060e 0x132c0d2855f03aa 0xd43a2827f0992)) (q (w 0xadc01440278e62 0x5dc4ec40758e62 0xd1c4d78037806e 0x1cc401a87450052) (w 0xa41b1803680fb 0xde39880350e8a 0x1d42af81b704fd 0x21e22f81a480eb))) (q (q (w 0xe7c0e585cb0be5 0x49c09283ff03be 0x6e205ac03f0576 0x238c1e58303055e) (w 0x26fc0cc8247058a 0x158447483210502 0x3740cd857700fe 0x47410681bb0366)) (q (w 0x22ec33887fb0c0a 0x1bdc4ba824d0822 0x8fc27f820f0106 0x7c03a81a504fe) (w 0x3a639880350e8a 0x104c1af890b05fd 0x124c2ab84850a06 0x19e43fd859701d2))))))) (q (q (q (q (q (q (w 0x1d1420888bb0ce2 0x694013801f006a 0x15dc2bd820d00ea 0x1bdc4ba824d0e62) (w 0x8fc27f820f0106 0xabc34040e984fe 0x1fe421e836f0d0e 0x276420588bb0cf6)) (q (w 0x934074825102de 0xa40a0820f00fe 0x7c39880350e8a 0x9fc27f8075034a) (w 0x416161825081d3 0x12dc090c85f02d1 0xc1c05a86dd100e 0xab41ff840110a2))) (q (q (w 0x1b8c0d280290282 0xadc07441ad849a 0x163a074c7310052 0x12e4283801503ba) (w 0x21e42cb807d0686 0x19e4086810b107a 0x104445d837b0ce2 0x1cc401a8745055a)) (q (w 0xc3c01b8027003e 0x1d40d280e90626 0x102c3f288ba802b 0x54128816f13b2) (w 0xd43a28029049a 0x694013801f0e62 0x56074831300ea 0x49405f80c11125)))) (q (q (q (w 0xc2d94075824e 0x1b6400a407d822a 0x42e27e87f481d3 0x3a415787330029) (w 0x1a8421988ec802b 0x1a1c03f817106b2 0xc4c1af836f09fe 0x1f7c21e843b060e)) (q (w 0x19ec43c87f90972 0xa40a088bb0ce2 0x7c39880350e8a 0x7540d281c9004e) (w 0x932074c27f002a 0x3a6074810d8816 0x27640d9c16f0209 0x6de398802901d2))) (q (q (w 0x4fc2f980cb0b21 0x22c02a80bf0186 0x166c2db8127024a 0xda41b688bb0cfa) (w 0x32e0d98028817f 0x2fc0d9c1090499 0xd43a28141036e 0x540ea81a5003e)) (q (w 0x1bd439986d504fe 0x1a1c0b782510e7a 0x27640ba86a102ee 0x2fe014873101d2) (w 0x6cc0938089027d 0x1b540a08737019e 0x5dc343816f04a2 0xa439881750d42))))) (q (q (q (q (w 0x42c22f81688113 0x69413f8089085e 0xe4c16e87368113 0xc3c18484870626) (w 0x15e4043824d0e82 0x117424980890aee 0x12dc25c85070a06 0x16dc3fd88790b2e)) (q (w 0x19f433886790b36 0x7c01a87451176 0x7540d281c9004e 0x94436a827f002a) (w 0x1cc407489d902de 0x94416180bf0052 0x1cc407489d902de 0x34403a40878052))) (q (q (w 0x5bc0ba82510d36 0x504398843d13b2 0x1b8c36786d90052 0x4344ec4089855e) (w 0x944074c16f017f 0x141c10f80890586 0x19ec2db85970ff2 0x1d14014867d0cf2)) (q (w 0x9c00f8731006a 0x3a43984089810e 0x1d1445d81050052 0x69400f8731006a) (w 0x3a613f801503aa 0x5bc12882c30359 0xdb41b4831313b2 0x21e41af899d06de)))) (q (q (q (w 0x19c404485b70ff6 0x1d1401480e90cfa 0x9c00f8731006a 0xabc13f801503aa) (w 0x16dc0924089810e 0x1fcc45d80f50cfa 0x2764128869b082a 0x1a040bb816d02e2)) (q (w 0x1d1401481410112 0x9c00f8731006a 0x9fc00a81d5034a 0xea044c087055e) (w 0x1fe4094843d0656 0x3d433e867b0b6e 0x34445d83db07ae 0x94434d84150fe6))) (q (q (w 0x5dc0b6817113b2 0xd43a280290282 0x694013801f0e62 0x1b6413f801503aa) (w 0x21c15786e30d9e 0x48201dc0890156 0x41636e835f100e 0x16342f983a1049d)) (q (w 0x141c281821f05e2 0x3d40948057020a 0xd43a280290282 0x1b8c36786d90e62) (w 0x23c46140578b6e 0x3d61d2812901fe 0x3cc2f9836d0129 0x15c07a811f0186)))))) (q (q (q (q (q (w 0xc3c18680770626 0x16142c4807d0b4a 0xab406a80d10b22 0xd43a280290282) (w 0x1b3c36c801f0e62 0x1a04055825b0dc6 0x16bc2d58087055e 0x19e42cb867d0b6e)) (q (w 0x12e401e8307096e 0xec074867110f2 0x7540d280270392 0xee044827f002a) (w 0xa40ba87f713b1 0xabc39880350e8a 0xec0894057810e 0xc03e85b307f6))) (q (q (w 0xf402b869b01a2 0x19ec43c87f90972 0x22405580e90ce2 0x7540d281c9004e) (w 0x1b3c36c827f002a 0x55a001c087055e 0xc37186cf0db2 0x21c15786810b5a)) (q (w 0x224c10e81e28077 0x23428340898b1a 0x16b407c8129011e 0x87c044408d8b6a) (w 0x47c06080f70126 0xa40a0803b011a 0x19f42d480030dc6 0x161434086790b2e)))) (q (q (q (w 0x12e41878077061a 0x7c45d867110f2 0x72439880350e8a 0x540ea81a5004e) (w 0x1b642c485a504fe 0x21c15782ad0d9e 0x17cc25185048077 0x49403a80c3043e)) (q (w 0xa40a0830d0076 0x19e42cb85b50dc6 0x22ec33888790972 0x1cc401a8745003e) (w 0x7540d280270392 0x1644340827f002a 0x21c15786d90d9e 0xc5c01b88c28077))) (q (q (w 0x49c03a8059043e 0x16442fb803b00fa 0x1b3c36c80290282 0x19e42cb85b50dc6) (w 0x22ec33888790972 0x1cc401a8745003e 0x7540d280270392 0xabc340827f002a)) (q (w 0x269c126403b810e 0x7c2da81410076 0x154093403b8052 0xbc40ab403d807a) (w 0x2440c585030b92 0x16433c8597043e 0xb2c0cf801680ab 0x13fc21883530b26))))) (q (q (q (q (w 0xdb404583130be6 0x154461835f133a 0x62402c80c30182 0x1b3c36c8127024a) (w 0x19cc2d680030dc6 0x5ec18386790b2e 0xec015811d01e2 0x19c443c84b9007a)) (q (w 0x1cc401a87451176 0x7540d280270392 0x7c2da827f002a 0xabc34080290282) (w 0x47c0464017810e 0x50439880350e8a 0x231436e40558052 0xbbc03383b70dce))) (q (q (w 0x140c04a82f1092e 0xc3418985c906da 0x62c2d88115061e 0x50410f821d0b42) (w 0x1cc401a87450052 0x16a437186cf0db2 0xd6202cc3070c1a 0x19c18984ff0862)) (q (w 0x230c049835f133a 0x4a406180c100b2 0x4015801700aa 0x1a040bd803d0076) (w 0x21c15780290282 0x16d42d480f10006 0x12e418386790b2e 0x7c45d867110f2)))) (q (q (q (w 0x72439880350e8a 0x540ea81a5004e 0xd62000c11d04fe 0x1b7427f807f0866) (w 0x1f7c1e7835f0626 0x5dc4ec843b087a 0x1d14014814104fe 0x10f2001c731006a)) (q (w 0x9440b789d906de 0xc1c00186810002 0x22ec33888790972 0xd43a280290282) (w 0x724013801f0e62 0x9fc00a81d5034a 0x1bb2000c087055e 0x276447f83dd070e))) (q (q (w 0x5040b6816f0d02 0x1cc401a87450052 0xabc13f8015039a 0xb0c0004003810e) (w 0x22ea000c00304a2 0x944000867b0586 0x1cc401a87450006 0x540ea81a5003e)) (q (w 0x32c45d400184fe 0x69400086230ce6 0x7c13f801503aa 0x2fc39880350e8a) (w 0x431186731176 0x7c39880350e8a 0x9fc00a81d5034a 0x188c20a89888003))))))))) (q (q (q (q (q (q (q (w 0x5ac02b89d904a2 0xabc000869b02ea 0x540ea81a5010e 0xa401a8745003e) (w 0x1de2000c73104fe 0x13cc4b540038a86 0x5e1208294802b 0xc1c00fc8e10985)) (q (w 0xa6c08386df120a 0x141c37484c90abe 0x189c3fd85971186 0xdbc0b2843d0c42) (w 0xd437586d30436 0x8e4030402790b2 0x103c0f7403b846a 0x198401d805d0ce6))) (q (q (w 0x9c1ee85510d02 0x276c376877900c2 0x42b0827704e6 0x21644eb86e10dca) (w 0x9c0b68680807b 0x15e42c80558572 0x26ca02cc11b0529 0x17611a823904da)) (q (w 0x16402b80270d02 0x275c3708001007a 0x9c340403d90b2 0x408c82950076) (w 0x7a013c8590dca 0x13242af829b009e 0x165c46185070dd2 0x1a043f0836f0c4e)))) (q (q (q (w 0x1bac37280010076 0x253200fc215006a 0x1bac370868112b6 0x1ba4265805d006a) (w 0x400f82970abe 0x85442c80350dd6 0x1b8401e80270d6a 0x2574376401f93ae)) (q (w 0x435a815b04ee 0x21644eb86e1004f 0x275c370801f00aa 0x45c14a401f90b2) (w 0x158413b89f68077 0x91401d86b502b6 0x275c370801f0002 0x45c013401f90b2))) (q (q (w 0x9144eb86e10532 0x5044fb40278002 0x7640f282770572 0x158400580270abe) (w 0x21644eb86e10002 0x27243114027803e 0xc400c403d8dda 0xf421c835f014a)) (q (w 0x7440f385d30dd2 0x26cc1ee81cf03ca 0x9b413b82730dda 0xd437580f10002) (w 0x21640b286810282 0x10ec01e86e88033 0x1bb44d983dd03a2 0x64136827704e6))))) (q (q (q (q (w 0xd4375801f004e 0x275c370800110b2 0x7e13889b28033 0xc1c24888370335) (w 0x19c1a483470596 0x734106821303da 0x734106402789fa 0x1a0413d801f044e)) (q (w 0xc60d584fd06ce 0x129428d827105f5 0x216427e80310dd6 0x20aa018c35f04ee) (w 0x215424782430042 0xf60d584fd039a 0xc403985fb004d 0x89c34082150a86))) (q (q (w 0x7340d584fd041a 0xc60588294804f 0x1564ea8245102e 0xf424980270db6) (w 0x215410682fb0dd6 0x7342a184fd0356 0x9e13d82711366 0x73427f80550425)) (q (w 0x1b7c0338910807b 0x157424d86e90dde 0xa542bd85790abe 0x244436f4055852e) (w 0x1b7c2ff86dc80af 0x118c2938555078a 0x15c37785750ae2 0x7401080dd0516)))) (q (q (q (w 0x11c26080850dd2 0x1b6c34083670522 0x15c377405980ce 0xa6c2af855d0dd2) (w 0x65c109806700b2 0x1b6c34080550326 0x15c202ac1cd007a 0x70435a405d8aba)) (q (w 0xd417d885880eb 0x2c402385d280ef 0x1f6135829d003a 0x1bbc043c91d1205) (w 0x19fc29085270ae2 0x187a044c64510f2 0xf0c32b86dd0c02 0x118c29385550a42))) (q (q (w 0x230c37785750ae2 0x374145825f0112 0x8f43988193032e 0x1b6c044c36708be) (w 0xa5c14d86e90dce 0x15f427c84fd09fe 0x7b410a85810af2 0x1a040cb80770dd6)) (q (w 0x22e0e68225044e 0x1bbc43c885f010d 0x1ba40cb80770dd6 0x1484293805c810f) (w 0x21c2ae8297047a 0x19fc42c81cd10be 0x157c260408783da 0x7344528087011b)))))) (q (q (q (q (q (w 0x22c0f6847510b2 0xfac36e408790b2 0x11c1a485d305a6 0xe2c143834100ce) (w 0x25d442f823d0a4a 0x15e427c82970536 0x24741a3408f8b02 0x83c43980670dd2)) (q (w 0x20f433f8087011e 0x21640e6873106ce 0x9ec0448008810f 0xa6c4ba80470ba6) (w 0x1b94103820900fa 0x16042a185070992 0x13e437482710af2 0x125437688590e62))) (q (q (w 0xd9c36b82210a12 0x12dc4a3863c80fb 0x1ba4265885f092a 0x151c0e384888113) (w 0xc04486ec811f 0x1c2a048c6ef0a86 0x1bb406386dd07aa 0xb2c00f881701ca)) (q (w 0x124404784930ba6 0x37434d84891332 0xed43bc8172811f 0x222442883d50aba) (w 0x174c07280b10dba 0x18413580c70046 0x37434d86e51366 0x66c04786e710be)))) (q (q (q (w 0x1cc40e681d30422 0x24e376885903aa 0x132424a85170dd5 0x22bc32f84b70aa6) (w 0x256376860b0c0a 0x31c36e83d513be 0x1ba40e4881701ca 0x1b9c42f80dd0d36)) (q (w 0x74c108819b011e 0x21640ea8731039a 0x29604981c70dda 0x2ae36d86650dbd) (w 0x1b7c1b282d7107d 0xe2c1e4842f0dc2 0x1de205fc6e30d9e 0x154426485270ae2))) (q (q (w 0x19fc457865f096e 0x58c05f85250cae 0x1ec36d8681059e 0xa3c03389d50042) (w 0x6a44b38211047a 0x1b5c2e980130046 0x75437481d30392 0x1bb406e869b10b2)) (q (w 0x1baa05fc7310a92 0x1de424a855d070a 0x1bb406e85510aa6 0x14ac2e740c184ae) (w 0x30e292851f0302 0x247436d843306b9 0x11fc25d82cb060e 0x30432f87bb10f2))))) (q (q (q (q (w 0x6740d082031366 0x72405f8245014a 0x21640ea86e9039a 0x1b9a065c7310a92) (w 0x1cc42a480cb0fe2 0x32e42c81d50336 0x6740d587bb09c9 0x71c2a980930cbe)) (q (w 0x1bb442c87310926 0x9c42a480cb01a3 0x217c0e681a11366 0x75439881ab0dce) (w 0x226c06140cb90b2 0x265c36f862f061a 0xf0c165838b08fe 0xf74370842f078e))) (q (q (w 0x1bb406583cb07be 0x29c124827110be 0x98c2e989b30dce 0x6740d481a10356) (w 0x1b5c15386e30db2 0x1ba40e981cd0392 0x37434d885903aa 0xf1a053c7310a92)) (q (w 0x841e583dd10ee 0x2942e980bf0046 0x217c06e869b0dda 0x66c108808f0dce) (w 0x7340e980a70a92 0x8642c81d50e62 0x8400fc27b003d 0x8642c81cd0e62)))) (q (q (q (w 0x71c4ea80950155 0x1bb404980a507aa 0x23c373885f003e 0x7340e487310422) (w 0x37434d86e903a6 0x1b7442c81d50336 0x246437540238042 0x11ec25b84950992)) (q (w 0x30432f87bb10f2 0x217c37683d501a2 0x9744d986e704e2 0x8c0ce81a10356) (w 0x7340e487310dca 0x1a6c42c81d50dd2 0x8601086dd01ba 0x15c428b80910dd5))) (q (q (w 0x197c43c84b70992 0x15f42bb86e90182 0x151c373885f04c2 0x1a6c2a186ed07aa) (w 0x95c2a486dd01ba 0x218c16f865e8047 0x8c24984a90aa6 0x217c2be86e90dca)) (q (w 0x1bb41ea85470dce 0x1b7406e869b0a86 0x1b6a011c9b30a92 0x197c1ad87bb01da) (w 0x12b42a982fd05f2 0xafa047c6ed0926 0x11a42ec847905a2 0x1484056838f0302))))))) (q (q (q (q (q (q (w 0x1bbc3bc84cd0a3e 0x12dc26483250ae2 0x1eec43c867f0976 0x7f404780c10cbe) (w 0x26cc12482570046 0xa9c37186cf0db2 0x1ba40e681c90dae 0x9842be85770afe)) (q (w 0x7542a386e710be 0x150c37683d510b2 0x152436e80dd0d36 0xd7c3e840238e62) (w 0x165c4b083530d02 0x3b416586670db6 0x1bac24a89130aa6 0x12dc18384c90a2e))) (q (q (w 0x15fc3dd88790976 0x260c42f86e90afa 0x54421f408f8dce 0x1b6c4b0880f0dc2) (w 0x152436e82cb13d2 0x274c2be851b06be 0xc7a049c5490dba 0x146c26d8093069a)) (q (w 0xc24a86eb0a2e 0x188432f85510aa6 0x1ba442f8095011e 0x21644c189a30422) (w 0x9cc0e381bf0dae 0x151c37382650afa 0x1a6c2a486dd07aa 0x242001c6ed01ba)))) (q (q (q (w 0x7440f4880500ba 0xd413686eb1366 0x151c37380030046 0x2792001c5770392) (w 0x15ca011c577032e 0x139c162833b0a76 0x1cc413f801b0aee 0xa1441780010dde)) (q (w 0x21cc011881f0326 0x400d82b70dde 0x15dc398827f0052 0x192c42c40238afa) (w 0xc14b408f84e6 0x15dc011854304c2 0x1b841ee856e8007 0x149c2b98405088a))) (q (q (w 0x7b415c81410886 0x222c42f882d105e 0x66c25786e7092a 0x1bac00180dd0d36) (w 0x8f413b86ed006a 0x9b44d9829704ba 0x1b7c1cb85848047 0x164c150805b0082)) (q (w 0xbb441285f30b46 0x7cc0fb832908fa 0x140c1ce821b03ea 0x148c2b282170a0a) (w 0x1eec33f86730b2e 0x197c33086670cd2 0x174c2cc854f0026 0xc1c02786ef0ef2))))) (q (q (q (q (w 0x130426384c909ae 0x1b6423a8495114a 0x76c37686e30d9e 0x4d43704013820e) (w 0x1a6c1ea83dd0dba 0x112c00986d28083 0x117425784c10dce 0x154432f867f0a42)) (q (w 0x8c2ad87790082 0xa6c4ba823d04ba 0x1bac00180dd052e 0x26cc13b86ed006a) (w 0x8540d1401384da 0x1ad4370816f0572 0x165c1f784110816 0x1bac33086670ce6))) (q (q (w 0x5dc1c44023806a 0x2e4231839908aa 0x97413182950786 0x1b8437388e9095e) (w 0xf7424984950dba 0x15442a783cb07aa 0x1bbc3bc86df0046 0x157c2ae86e90336)) (q (w 0x37434d80130af6 0x1bb401a86eb0006 0x220436d401384ee 0x1b7434082dd0436) (w 0xf542498177090e 0x15442a786e10dce 0x132c01189f70112 0x1bbc36f81410a52)))) (q (q (q (w 0x15ec2ae84bd0572 0x1bac00180dd0d36 0x1ba40e486ed006a 0xf7443e85828083) (w 0x1de202dc69b07aa 0x16c2a885270fde 0x7440e686d30082 0xc13b86ed03ca)) (q (w 0x45c03a409181ba 0x9740d782990ba6 0x217c1f786e7095e 0x1bbc26584b708ba) (w 0x1bb401a86eb0006 0x10437481cf0392 0x7940e881cd0da6 0x19cc32f887904ee))) (q (q (w 0x26cc00980910cc2 0x10ec370407584da 0x1d44b78405088a 0x1fe42c182b90282) (w 0x10402d80910cd2 0x7940e881e90da6 0xc06e8013039a 0x9b44d982770dda)) (q (w 0x9b40f4882e8027 0x15ca020c57904ee 0x231a02dc5ed08c6 0x1d61e183c905ee) (w 0x1ca048c44d07e1 0x1b6c10d85970926 0xd543698617060a 0xffc16580331012)))))) (q (q (q (q (q (w 0x212400280470512 0x1a0436f811b0726 0xd43758177089e 0xf54096810712ea) (w 0x244376869b0dba 0x138447d805b00ea 0xc2c0829704be 0x7b415c85730dca)) (q (w 0x9b44d98579105e 0x24606e82770026 0x1b7404889690dc1 0x1b942b988d100ea) (w 0x41c2c086ed0006 0xae40a084e104be 0xa5c02d882f03da 0x4c2bc804111f6))) (q (q (w 0x24613b826d1366 0x1b9c369821b03d5 0x1a044b884fb09fe 0x27d4370817708a6) (w 0x149c29d856d0776 0x7b415c81410122 0xa5c417823d0992 0x37434d86e90082)) (q (w 0x9dc37680350dd6 0x15e42c0826d1366 0x214429140418026 0xf542a8865f0cfe) (w 0x16c1e186dd0123 0xa5c1dd823d04be 0x15cc0f4852711f6 0x156c020840512de)))) (q (q (q (w 0x1bb400180dd0d36 0x160413689b304ee 0x1f3a020c0130af2 0x5044ce86e107ba) (w 0x7b427182b91256 0xd437580dd0d36 0x8e01186de8127 0x174c15b804503dd)) (q (w 0x1bb404982e308aa 0x1b841e582770ef2 0x15441ea83dd0dba 0x1b9c27d86db0046) (w 0x37434d86e91116 0x160437680350dd6 0x15e44ba88fb0dde 0x1ca011c2770ef2))) (q (q (w 0xe0442d868103ea 0x1b941e488d30596 0x11601a86eb092a 0x7e41af899d08ad) (w 0x1bac24a80450dba 0x1b82022c7bb006a 0x3741e580450d52 0x101401a86eb0006)) (q (w 0xd8c22986e080e7 0xf0c36e81f906be 0x1fe4291838b00e6 0x199c334867f0b2e) (w 0x1b6c24a854f0cbe 0x13d427b86d30dce 0xc202802309f2 0x160437680350dd6))))) (w 0x15e414b825f047a 0x39c2770ef2 0x0 0x0)))))
set_option maxRecDepth 65536 in
private def delta1 : List (Nat × Nat) := [(0,1491069),(1,2023454),(4,1026919682631073927),(6,1026919682631073931),(7,1026919682631073939),(8,657604719695413264),(9,1071962826468556830),(10,1085463728873414798),(11,100617462038682),(12,1008901982431969310),(13,132504104648879),(15,136901479989278),(16,9076870046541342400542),(17,5111759026189277242749693036150814),(19,1121523313090617374),(20,1491104),(22,1135030814108999726),(24,97867944616083),(26,1974465),(27,12214476879),(29,97867944665235),(30,74356575682601160686223390),(32,1139516820879114270),(34,2531958026276044543416992614299146800937325315647363997726),(37,41873643440738937462622829682213781530),(40,9224444022774076031182),(42,184100796693752762125992864061108702347240041263530014),(43,309519165923708224533665292302),(44,101210483323803270506537561006572741463587812133026014730704519198),(45,9335178537557479022747),(46,16980541676),(48,1026921332368310440),(49,1135039055613829232),(52,1013422079767593006),(53,9335178537559492296877),(55,12322888959833724805134),(56,203421664575586),(57,623994020238821098945208098846),(58,609135416291474911569611686038),(59,132503232192542),(62,7464518527516308747054659615834129),(67,1022596507272148022158610907153),(68,579393721782055471338305699870),(69,1076457629466075166),(70,1071986469458690218),(71,130854166020265),(72,4464634531226597965849),(75,1116978477884440669),(78,137454859731117),(79,132504104575136),(80,9039899958162292932640),(81,9224425979785042608302),(87,37783396497493884657704985),(89,1697907093204033558),(90,258933880825669236251485454218540471619247552109715482),(93,4192704813265444983604922207921324914406342681),(96,7626800099356889688758990024671262),(100,124806650757288),(105,33801083857720534242867136353181743058564153622553),(110,153),(111,9335169526511208620205),(112,1085464278964977830),(119,1126036808993783976),(128,76171219038350535755694252),(129,12953436313),(135,37783396483988588098945098),(152,74357977810813690886922390),(155,18777515883618492049109484290443452430),(174,37783101309053012338253841),(175,32342344752912628822712334),(193,91819019944070),(194,94018043199622),(195,98416089710726),(198,92918531571846),(199,95117554827398),(200,99515601338502),(205,1917155),(211,74357719601440902302064809),(216,69521167552049472674644102),(222,139104865845428),(225,36574175471421786570301462),(226,1126035161874030767),(252,124825428261896389619474479),(267,13577348635934796931113),(268,12802184519386679918606),(273,15772025007),(283,9298276004824792498293),(287,113811266068619),(289,138004280434854),(293,132504104591520),(294,1491034),(297,137455396626602),(311,4464634536726975152160),(318,85772309971079),(319,1491118),(323,824255500577489038),(324,6752301060730790305931),(358,37783396384898396348194841),(365,557140120735975914954952679531),(370,137452577964188),(377,8818512056613516525702),(378,589328980125787104889837568134),(381,1085466478122491934),(384,1058470171071864970),(388,12765709898993713274909),(393,13825917006),(398,75566645434563580237529226),(410,318534537220799876854692193471059435110414),(414,129204361674894),(418,9298240000218438680622),(423,8781442908838840983698),(432,29319808829440770737152026),(437,1126030760538923178),(442,1026944424327389391),(450,42041906573286462910190740254600921118),(458,104576031414278396255133725),(461,2089306092920087586909012038434833),(465,4990042282019698238153872857251974),(469,9076798001593969721415),(473,3357703786016069435418),(477,136355885293748),(497,1121521666105204940),(502,1076465869292830766),(503,14020088512500718198876),(506,596759038582136557562831954065),(521,74357129233564151586283658),(525,2515266406971510306941989988876316),(528,9335151511563212169394),(545,544999333566365746),(560,16040878255),(561,14832787611),(564,2454431560583041301546289728946210),(596,1117024664621465768),(597,4280113056093288677446),(599,614092617278964055144869986470),(601,8458680984928513353349666960007250),(607,8486466149785069477952),(615,9076798002144061587654),(625,1135039063399416012),(627,1080994218401956012),(665,137450698784907),(666,71939498793112749145948328),(669,136355885252788),(670,1139545961427427550),(672,4464580496829713006630),(685,139104865837229),(691,76171477274722924019638302),(692,1126029111405699226),(712,15089733908562725388294),(713,15089887040847405711394),(714,135255904051422),(715,3481969),(718,1508153725966936489550675282415755470007947581639524622366),(727,3547417),(731,3547421),(732,589328374592826512667405811880),(734,12654610566797003505678),(738,247603725590029681966163705866),(742,864790096045736000),(745,80273610948638),(746,1035908187906162790),(749,623996741945458426917663637672),(750,1080944184179867760),(751,702641815480746012),(754,1116972981198831736),(755,3547457),(756,1053922586415644778),(757,2028448957264014187361744988487686),(761,15052993570294320398402),(762,29319845722928921511723030),(766,137450363265163),(768,3481935),(770,3383639),(772,29319845736440270485192726),(774,3514711),(788,34156139369260888915304480),(789,1562793056464879630),(790,3023207),(792,3449191),(793,3481959),(800,8892118868581959295122),(801,27808651554922487624187926),(803,1067475718978773158),(805,130853629149353),(808,72846193360510996046315680),(809,4280108549743808397350),(810,3449203),(822,1026919683100868776),(825,3416445),(831,3383667),(839,1544778107864006670),(846,684627416971264024),(855,9150666047626010296409),(859,1126035162276806863),(864,138548934877277),(870,1134986279055695888),(893,864771402066083904),(894,927821796849270862),(895,963850593868234838),(896,80273610948698),(897,1008886590141939808),(898,125903880405126),(903,104576695564619044209549341),(905,1135006073687965820),(920,1573046),(956,138555109056542),(959,1135024761962668118),(988,1562792506373488654),(989,3383655),(990,16643981377),(992,3449209),(999,4464634536726706651168),(1001,13872496542763753201752),(1002,37783212016548399215509552),(1004,36574286196931022469922886),(1009,8781650092566124806215),(1013,4464621031976212299824),(1014,37783396483988588098945072),(1016,74357719601440902302064815),(1020,3514721),(1021,3383643),(1022,2892123),(1027,1040449725382910154),(1030,9335178522163108225184),(1032,3449175),(1033,137451168759978),(1034,3088727),(1035,1107986124788383891),(1036,1108003718115410067),(1037,4340945744509329376183600873127950),(1038,106114617548960),(1039,75566645186838110861066270),(1040,279805582297415733729370046486),(1041,9298028306845622304814),(1043,16980590821),(1044,8781438402490166108299),(1046,139104731644126),(1047,1139548161323139252),(1048,16979935386),(1049,6752183951195412414550),(1050,1071985915743035558),(1051,129758144315567),(1052,137451235877018),(1054,3383631),(1058,3416411),(1061,105558955417664),(1062,2744607),(1064,5839151134),(1065,1044962120432017583),(1066,1040432130981970062),(1068,1573038),(1070,122607291908235),(1071,128649773473822),(1073,614091106047893552814687125672),(1075,869295345074798638),(1076,137451235877034),(1078,29319808829433623911571482),(1079,9150593984535890436142),(1080,138553498763357),(1082,194072191901784),(1084,3383659),(1085,3088747),(1087,136351657074840),(1089,1711436585998450748),(1092,16778698906),(1093,623997346814196569211392548894),(1098,206716306915413),(1100,139105000063069),(1101,3416435),(1102,36574286196931022469922898),(1104,1135033558055690342),(1106,1884387),(1107,9224444022773874122891),(1108,9224444022773874024587),(1109,299615645461932318731236802577),(1110,139104999932021),(1111,3481963),(1114,9335151511013455913098),(1115,1612416766616289350),(1118,9224435007326000218176),(1119,609136020754357694537386868879),(1120,609136020754357694537386868870),(1121,13577366650333239574576),(1124,609135416291474911569611726998),(1125,7505100685139524835877697606008896),(1126,614091106047893552814687387848),(1127,36574175471422336863428630),(1129,1026944424662982860),(1132,544999333163630674),(1134,1107986123713830951),(1135,1116998272785162392),(1138,1693419988130127897),(1139,132507124932784),(1141,614092617020673604367376777366),(1143,36574175471427284195606553),(1145,74357129229024814341152903),(1148,9224435015573008892003),(1149,16040411290),(1150,20771641895409547508742027653908070434),(1151,12987016787981636993041),(1152,29319698112943136233275424),(1153,13356005721448725102666),(1155,8781650092566124912779),(1156,29319845736440270149648410),(1158,12987052816778924392473),(1160,309519165923762284772831928334),(1161,4464621029227030577222),(1163,16778698922),(1167,8781650092016033906769),(1172,1103448436139376690),(1175,1612398074985767010),(1179,36574286156395326617550880),(1180,96218677321870),(1181,240188175867049786649616834577),(1183,1117015867252736089),(1185,123706736386193),(1186,1612380482799722594),(1191,3615971714397513334806),(1192,1080994218402029740),(1193,1540281106246066198),(1194,1540281106246066246),(1197,36574175493945280184918033),(1201,1666400589724794962),(1202,29319808829438021958082586),(1203,968374537145409671),(1206,8892402596458196713614),(1207,16980476124),(1209,31133197558862717653696526),(1210,16778608787),(1216,1080977166776803345),(1219,9076870069634777792678),(1221,98416425255046),(1224,1612398074918617126),(1229,9076870069634777342087),(1230,7121168354119737008158),(1231,5030646715912979893408759540793490),(1233,1071953480082833547),(1234,584376613956038117154964471947),(1236,34155733468823776722681870),(1237,9224457533572756381866),(1240,4464621029226962952209),(1241,98967590600734),(1243,27808651518889292021841934),(1244,7084360468456138932288),(1245,1067447679351627914),(1248,9298276032309361516649),(1255,9335178535360402374828),(1256,1125996124446056582),(1267,1860035030454353942),(1269,8486326529956726489152),(1270,1116991675178483832),(1271,869295345276149880),(1272,12765628834200420999194),(1273,13355924648408021327914),(1274,4464634536726974693401)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready1 : fits4 (runProg 6 (evenMask 217) (bank0,get4 bank0 0) prog1).1 delta1 = true := by rfl
set_option maxRecDepth 65536 in
private def bank1 : Store4 := carry4 6 s1779136 delta1
set_option maxRecDepth 65536 in
private def prog2 : Prog := (q (q (q (q (q (q (q (q (q (w 0x114c36e835f03f1 0x148c1c580450786 0x197c333867f0b2e 0x1b9c36d84950a9e) (w 0x13d427b86d30032 0x1bac001802309f2 0x1bbc2c086ed006a 0x15e414b825f047a)) (q (w 0x8e03982770ef2 0x11606e80910d35 0xb6c29088f90dd1 0xfdc32f844d0cfe) (w 0xbdc19d83310aa2 0x232403a83cb0752 0x11436e83c30792 0x97c3bc802308c6))) (q (q (w 0x1b9447d8297047a 0xd4375800301ba 0x15e42c082770dda 0xd9c46140238dde) (w 0x19e427d85970db6 0x1bb442f83ef0dce 0x23f2022c6e90dde 0x230c2b2836d06d2)) (q (w 0x21e43228671042e 0x1a0410d8045096e 0x1b3c36c801902ee 0x1b4c13b86ed0dc6) (w 0x1bac37786e90996 0x7d42824019806a 0x1b82022c49508f6 0x5b44a186b5082a)))) (q (q (q (w 0x267427d86da80e7 0x191402288c30dce 0x12dc31e88790c62 0x11601a86eb0996) (w 0x192415087c10175 0x1b6c4ce88c30faa 0x217c3bc86e709f6 0x1ad420b8419008a)) (q (w 0x86c4ad86e102de 0x132c00c80730d02 0x74436982b90dd2 0x8c0e481cd03ca) (w 0x76c00980410dde 0x9b437586ed1366 0x1b3c36c803504ee 0x4e06e869b0dc6))) (q (q (w 0x7c37687790111 0x13e42b081c9039a 0x13f437384f30dd6 0x15a00cc01310b2) (w 0x174c03d86810442 0x22c105828900ce 0xa5c14d897504ba 0x13cc37585790dae)) (q (w 0x13fc36d84f90dd2 0x6448b89b310b2 0x17a00cc0130af2 0xce414a85d3022e) (w 0x6a412e80430136 0x38428c820f03de 0x8e0e6819705f6 0x1ad403f815d0d01))))) (q (q (q (q (w 0x11c2e981170b3a 0x157c37480030402 0x4642e940418dbe 0x1a040ae86b5022e) (w 0xa54020820f044e 0x1b5c0d4825d04c6 0x21640e681970032 0x1b7c2af86e90026)) (q (w 0x85411380548083 0x8c3758041041a 0x157c0cd80190006 0x1b9c0098859039a) (w 0xc9c17780b48047 0x100423d847f096e 0x1fec3dd8879024e 0x15ac33e86710b6e))) (q (q (w 0x1ad40ac829f0822 0x41c02385d3022e 0x6740d4825d052a 0x13240f6820d041e) (w 0x1b8c373885f0046 0x1b5c15480dd0d36 0x4c42c81cd0032 0x8e36f855f0dd2)) (q (w 0x89c12e80550dd5 0xa5c10a807703da 0x1b9c4528023103e 0x65c0e6828b004e) (w 0x4c42c800301ba 0x279c32f40238032 0x259c36e83d50aa2 0x9ac06380b10ba6)))) (q (q (q (w 0x1a6c010877903f6 0x1bb42b0800301ba 0xa5c14c885903a6 0x1161ea89528083) (w 0x74c14a804710a9 0x11436e80e50ba6 0x942a7865f0c0a 0x122424880c70926)) (q (w 0x37434d81ab04d6 0x20a414a40558006 0x98c07285d303a6 0x6744c8405792ce) (w 0x1b7402b826b0792 0x19fc28f838b10a2 0x217c2bd80030f76 0xe2c329405f8abe))) (q (q (w 0x9ac1e182cb033a 0xf5436e8057078e 0x17c32f85510796 0x1de402a86e710be) (w 0x15ec2af819b0dbe 0x26cc13886ed0082 0x158400c802300c2 0xc06e869b0dca)) (q (w 0x8200cc01310b2 0xa5c13581fb040a 0x157400988590006 0x1baa011c0190dde) (w 0x1dc0f6822700b2 0x90440f8213042a 0x1840e6829b007a 0x1912020c8590dca)))))) (q (q (q (q (q (w 0x1ec340807d010e 0x1bac14382890ba6 0x229402084f30116 0x9c36d829b0dce) (w 0x184145803d039a 0x1b94120824504ba 0x4c42c800301ba 0x9e00c86ef0aba)) (q (w 0x15741c2850f00b9 0x48c1cf841a807b 0x254c1da843b0652 0x1fe447782b501f6) (w 0x19a42f385af0c0a 0x304168866b0cbe 0x1b9c42f84a91226 0x1b8c36c819b0922))) (q (q (w 0x1bac37683d50006 0x95c21086e102ce 0x37434d86ef1366 0x1b741088215007a) (w 0x259c00e8025116a 0x26cc2e9801f04ae 0x75405880c704c6 0xa6401181cd03a6)) (q (w 0x1bbc2ae8027052e 0x4c36b88590032 0x84106401381ba 0x21640df81bb0006) (w 0x1b7200cc01304e6 0x31c2e989670386 0x1a6c14c826b0162 0x1bb40dd800301ba)))) (q (q (q (w 0x13cc375857904f6 0x13fc36d84fd0dce 0x4c13988590032 0x217c49488b48007) (w 0x74c001823d0ace 0x13f4373849509f2 0x13cc375827b0dda 0x4c13988590032)) (q (w 0x110c19d88ac8007 0x20bc42f823d09ce 0x654001888b052e 0x125427c85790326) (w 0x9ec37684fd0dce 0x216400c84f30dd6 0x204a001c01304e6 0x662ae8013922e))) (q (q (w 0x14ea00fc55d139d 0x7c2ae882f12a2 0xf741b787ce8043 0x7c12b80208047) (w 0x21fc00c81d5003f 0x1cc413f801b01ba 0x6600180010dde 0x1cc400c828501dd)) (q (w 0xc00086ef0aba 0x660d482128007 0x131a00bc119002d 0x13e4454401b89f2) (w 0x840f6882e804f 0x1062ed8100807b 0x1a7202ac55d0531 0x24356800d001e))))) (q (q (q (q (w 0x242f440578d5a 0x1663ce800f001a 0x61202fc1cd12e9 0x1bf2039c00f0012) (w 0x1db4007800d0012 0x1f62ae829680ef 0x21e3b5830f0f01 0x22606d80cd0d4d)) (q (w 0x3400780090e05 0x1a8406787368117 0x3400840898112 0x22e3c7808a8023) (w 0xa048c2ab0005 0x10c4d240938562 0xc3c3d240438092 0x1261a4834705a6))) (q (q (w 0x5dc04ac22f0571 0xa5c12e820c8137 0x1dc052c1cd044a 0x1d3438d827304da) (w 0x15ec04880930626 0x65c46f40778b02 0x2ae0d58646814f 0xa62056c1d3052d)) (q (w 0x245c14540b5822e 0x13cc2c140bb8c96 0x30604486dc817f 0x69a061c2570ae1) (w 0x182065c547038e 0x74c2fe40cd839a 0x340c1826a81a3 0x15fc030800f0012)))) (q (q (q (w 0x3860f4829a81b7 0x3a60e884d90985 0x1a4a076c0830425 0x3be4c0868b06c6) (w 0x400182af0e91 0x734113820e81e7 0x22406a869a81eb 0x3403940d58762)) (q (w 0x11cc238805c80e7 0x3c006811a81ef 0x2762bd809c81f3 0x3fe3da840b0f11) (w 0x41634b840b0d19 0xa72070c57b01c1 0xa6a085c66d00e6 0x15ec41c410d839e))) (q (q (w 0x456002827c8227 0x43208ec06100a9 0x3c008410d8af6 0x91405a40118012) (w 0x16042bd831c816b 0x2400785de823f 0x3c2ee4121801a 0x17ca007c00d0012)) (q (w 0x1af2091c409080e 0xc5420141258292 0x79403941118222 0x4a601a8344824f) (w 0x15ec08f805100e5 0x2162028c0c90b02 0x24c09441038206 0x5540a786a2823f))))))) (q (q (q (q (q (q (w 0x5540b3869a826b 0x3e3cf800e8293 0x54635283dd0ee5 0x3dc030807300f9) (w 0x46348801082af 0x1aba0aec3610d79 0x10ec21e815106c6 0xd843b44151886e)) (q (w 0x1e320b1c7670d7e 0x1dba0b3c78b10ea 0x1dcc34587711362 0xebc06241698d4a) (w 0xeda062c12f0266 0x13d42ca412f8fc6 0x151c35b41338a8e 0x28e12080a282d7))) (q (q (w 0x14ea0b8c99f09c5 0x15ca098c3bb0262 0x48203ac13100ea 0x8dc4fa41218d8a) (w 0x16520b9c05713da 0x10c403b418189da 0x35612c80d480ef 0x1fc2086c1190219)) (q (w 0x157c074418989fa 0x3b627f80ec81d3 0xb20c5c8e710c5 0x65c035402d8126) (w 0x5fe0bf85c480d7 0x8a057c15b015d 0x157401e402382ca 0x56e2a38188807b)))) (q (q (q (w 0x130414b84710cd9 0x61c14e416590d2 0x67e0f480728313 0x1e243bd83610d91) (w 0x1e0404389728347 0x226c25940878ed6 0x9cc0cf41a5908a 0x69e0de80f71062)) (q (w 0x6b62bb8261052d 0x1ba01dc2450075 0x21c3c8406f86ce 0x16f2043c7770f26) (w 0x13e441a41af8212 0x5cc04541b38342 0x1dfc41e804882e7 0x68c1b1862102ce))) (q (q (w 0x21c0b1843b04de 0x63c1228295020e 0x19c03f807900f6 0x21c40a081cd050e) (w 0x33c3044163927e 0x1df437686b10f16 0x5ec0b981630f2e 0x9d449f814110e2)) (q (w 0x18c45588a082c7 0x15a031c26f0d9a 0x8e11b800f0046 0x1f042a985291381) (w 0x23fc1b786250f9e 0x18e031810501fe 0x14a41c9845f1139 0x1e543c987910f02))))) (q (q (q (q (w 0x18e03187990eee 0xe4c067840b0be9 0x1edc37686b10f16 0x5b403187970efa) (w 0x9b413a893f02c6 0xd141398141056e 0x2bc09040638126 0x3fe11b871300ae)) (q (w 0x151c0d584fd095d 0x9cc0cd8063020b 0x592031c093068a 0x48627c855f03aa) (w 0x24c1a282b70445 0x88a031c02d00c6 0x18a0b1c121044a 0x1040c54063806a))) (q (q (w 0x90c0e384ae8083 0x6ac27e85830336 0x1620b2c5470266 0x208c0b1800f0fda) (w 0x85411289eb127e 0x9d413681bf13de 0xacc0b288a50572 0xb4049834500c6)) (q (w 0x27c125886682c7 0x18e049806302c6 0x27e049802d0689 0xb2c461862d08fd) (w 0x58e1ac835d06be 0x15c04583dd0fd9 0x27bc4118059001e 0xacc10a822513d6)))) (q (q (q (w 0x3e139826d03e2 0x8c205816d0d19 0x504045817301fe 0x83413188328047) (w 0x16627f823f0106 0x4ac12f817103dd 0x15242bc88fb052e 0x138c02140ff8076)) (q (w 0x6a4131899f010a 0xec02c80ff041a 0x9b42a483b102f6 0xa1c0cc82b904e6) (w 0xfdc2674043839a 0x138c16082c505ce 0x1fc04c807b03de 0x8c0e682870086))) (q (q (w 0x9cc13685490572 0x1dd2011c02d001e 0x10c1b1828700fe 0x1acc38988ef039a) (w 0x5043cc87b50f56 0x9cc13682b90046 0xe52011c02d001e 0x1b2c3b981510ffa)) (q (w 0x5b403f80970f16 0xae40e68043050e 0x1ac43d789ed029e 0x3c01187970f6e) (w 0xc1368273005a 0x1652007c09f00c6 0x27c007802389f2 0x3e13a80630a92)))))) (q (q (q (q (q (w 0xfe0da803f02fd 0x66c04f82730209 0x3e01a800f0266 0x11ec25a803f096d) (w 0x14b432f87bb10f2 0xf5422185530fd6 0x9d403e869f047a 0x64c0ed84c9033e)) (q (w 0x1ca401081bd08be 0x1c8c07b855d0146 0xfe396872b092a 0x1c9c01f855b10cd) (w 0xfe00780930e3a 0x1f412f805b00e9 0x6f40c984e1033e 0x157405181a70042))) (q (q (w 0x55a021c54901ee 0x10c2ad826d04e6 0x55a01fc00f007e 0x9cc2ae806b04da) (w 0x21a201fc00f007e 0x1662ae803d03fe 0x1c0c37e84950c51 0x18e2ee85d50bca)) (q (w 0x20f43be80490f15 0x10fc29386210f9e 0x4b40b480ef0ae6 0x18c03d817b010e) (w 0x157402f8141127e 0x46a024c04700ce 0x11c27f804902de 0x17c0d68287105a)))) (q (q (q (w 0x55c0d384c9033e 0x9b413a8273037a 0x3c07b855d056e 0x8ac0d94049807e) (w 0x22fa031c55b0242 0x1f4143825f00b6 0x9cc0de81a7033e 0x20b427f805904da)) (q (w 0x18c07b855d0a92 0x9b401e4059914a 0x164024803d8572 0x3c01f88a500c6) (w 0x13cc06f85b88093 0xfc02482730462 0x11201fc00f01ee 0x9cc29a4045835e))) (q (q (w 0x149446e847e8093 0xf0c1e3838b0596 0xc2c48040598a92 0x12342c985f30596) (w 0x128424f852d0a56 0x18a43e7825d0926 0x1c8438d807d06c6 0x1c64395872910de)) (q (w 0x7a439687230de2 0x8404984c903b6 0x28c0cd8043037a 0x15740b585470a7a) (w 0xf40a0803f001e 0x3c01f85470a7a 0x33c03680448043 0x1a7c36986850e3e))))) (q (q (q (q (w 0x1c74396871b0d72 0x15740b580430126 0x3c01f85470a7a 0x5dc0ba816f0282) (w 0x151c29e803d0042 0x20b2010c00f007e 0xfc2a3802109fa 0x2742007c035001e)) (q (w 0x1ca010c0eb0162 0x834382803f839a 0x10e122825d1346 0x2162022c1a11345) (w 0x52436b405b801e 0x1fc0974063826a 0xdbc32f86890c0a 0xfb449b87d306be))) (q (q (w 0x208424a85290e9a 0x1d643ae8761019e 0x7c4155874f0d46 0x10dc49f800f0006) (w 0x1ae007806300b6 0x24dc1f6891f0e99 0xc1c16580630c52 0x14a4087845f0fb2)) (q (w 0x1d6c1ee84950996 0x1a8c3ac875d0ec2 0x7c401180030556 0x1ac2a4800f00b6) (w 0x91407281b080d7 0x216048875c80eb 0x1aa043c9530ea1 0x38c419406b81ba)))) (q (q (q (w 0x2662ae89d0812f 0xfb43dd89450425 0x243422f830f0c42 0x6c436840d0eb6) (w 0x11c02786bd0ea2 0x74c04c81070232 0x26624a81f10aba 0x1bec4c580b100a9)) (q (w 0x1eec49740998132 0xe2c22f86210792 0x25943ad890d0e9e 0x1d4400d840d06c2) (w 0x41c08c804f0d7a 0x12542ae81d31062 0x80c1ad874c813f 0xb2c1af8363040a))) (q (q (w 0xa2c2a088ef122e 0x1bec40b819d0342 0x12542ae8099013e 0x26600780630d46) (w 0x20c204fc40d0c11 0x1d3404082f5009e 0x74c00180cf1042 0x1d42051c74f0eb2)) (q (w 0x154083811702ba 0x1d3c05186fb048a 0x18c04c857d0a92 0x26600787590d46) (w 0x157406880b50df5 0x26606e80988147 0x2d61ee80dd0d45 0x244452800f0132)))))))) (q (q (q (q (q (q (q (w 0x3c042806b00b6 0x20c40e7811c80d7 0xa641228184810b 0x49436b40998536) (w 0x25e04b869c81bf 0x3be0ea82450539 0x6340c880f10515 0x1ad204bc3b1012e)) (q (w 0x37e06f816102aa 0x1d6c3a889f10e99 0x3c3de875e81e3 0x75c14d406b80d6) (w 0x4241b040ff8abe 0xaac3a786bd079a 0x48a087c00f020b 0x255421d859105a2))) (q (q (w 0xf344a980d901ae 0x1d5437c87590e9e 0x35e3fc860d0e96 0x117c3b0865912c5) (w 0x1d6c05180d70726 0x216415587590e9e 0x83a01cc039001e 0x11c40068859045a)) (q (w 0x130445489ab002e 0xe4276855f03ae 0xc035800f021e 0xaac3a84017914a) (w 0xc00780170073 0x8a41b98064802f 0x8fc1ac8053002a 0xc1c187874d0102)))) (q (q (q (w 0x1a8a00ac1d309e6 0x18cc32a805901c6 0x185c30a83cb07ba 0x42400a840110da) (w 0x1af43ad845f081a 0x16c07f82ab0eb2 0x5c001806b001e 0x19fc0388294802b)) (q (w 0x2d4205843b0c42 0x28c22f87610a52 0x3c15587590eb6 0x5402d81d30006) (w 0x5c2a4806b0302 0xc0078038802b 0x188a00ac015002f 0xe4c294843b034a))) (q (q (w 0x1d3c3ad8761016a 0x14e03a80968073 0x2443b0840b0071 0x4140014039801e) (w 0xe400780910146 0x7ec020403980b6 0x3740538055052a 0x39440b82450342)) (q (w 0x3c01c8549012e 0x1ac02d84f3002a 0x3bc0ea81888073 0x5402d80390abe) (w 0xe8c4604015802e 0xe61168044802f 0x1d32020c5330131 0x4143a84045897e))))) (q (q (q (q (w 0x11a202cc0910006 0x15341518391061a 0x220c48484010492 0x1d6c2e686bd0a52) (w 0x1be43ac87510ec2 0x19cc31087fb0e96 0x10ec31287c10c46 0xc15580658d82)) (q (w 0x13408c80390c82 0x54083800f0016 0xe6035805b09e6 0x12e380804b0dfd) (w 0x41c025811700b1 0x37405380648097 0x45c13581a10122 0x152404b80b70162))) (q (q (w 0x41c00780390096 0x2d201cc05b002a 0xe600780390122 0x229c2a4802300a5) (w 0x229c007804b0abe 0xe403584ed0abe 0x2fa011c015114a 0xe602c88590a92)) (q (w 0x1bea025c55d0232 0x1ac007804b0122 0xe2025c023002a 0x12c08b800f0aba) (w 0x56011801500d6 0x3c00a80dd00c5 0x84c0df803e802b 0x1c47940238422)))) (q (q (q (w 0xce0198304800f 0x233201cc0d50181 0x12e198833b100e 0x1af435181430dad) (w 0x51c0a68698809b 0x166187890280a7 0x1b8202dc4f307e9 0x37c3a986c3028e)) (q (w 0x1ae0b6809480cb 0x14c34d81590d69 0xd9449d404d809a 0x45c0c2834e80a7) (w 0x22bc02c40718232 0x54c02940598c2e 0x1d618685ea80a7 0x9ac4b380e50309))) (q (q (w 0x245c06d40958a92 0x25e2c0864b0af6 0x1b5200cc01d0031 0xca01cc0890072) (w 0x3e4085403385d6 0x157414088128113 0xa04413803e8133 0x6a01fc2850132)) (q (w 0x204a00dc1d505ca 0x6cc0cd40998aba 0x29c03081bf0196 0x28e0d584fd04d6) (w 0x259c105827b0199 0x13cc4b640b78352 0x1400580ea817f 0x4f43dc80f08183)))))) (q (q (q (q (q (w 0x3c2065c3410272 0x1804422834b0276 0x32c1dc860b0c0e 0x12c418786d70682) (w 0x181404340cb85a6 0x1d7424a85530cbe 0x1b5c06e86a3019e 0xac0548074810f)) (q (w 0x12ec0888895005e 0x211432f80fd01f6 0x181c30285af115e 0x254c4a7860f0c16) (w 0x1d440a580cf0726 0x724119802b8d12 0x21c27982130422 0x1d54138875f08be))) (q (q (w 0x1d6c398874b0df2 0x1a8c42c833d0eb2 0xe6a017c6d701ba 0xa6c34481070296) (w 0x17344dc820b044e 0x1d74467875f04f6 0x8c2bc84f307da 0x21640498757005e)) (q (w 0x1a8c06787590e62 0x1ba017c6d701ba 0x52c036813f109a 0x89c14d8689020e) (w 0x13cc1f6820b0eba 0x8c2e689b90af2 0xf543af827104f6 0x1b5c3ab80cf005e)))) (q (q (q (w 0x1a8c39888590126 0x2062017c75901ba 0x15ec02f406f8a92 0x2e414a40758786) (w 0x1734122854900ea 0x6a40c182711372 0x1d639888590342 0x117c3ae84950955)) (q (w 0x1d843ad81010a52 0x1540ea820503f6 0xb2c1c580b9052a 0x10bc20983c311d6) (w 0x1d7c05380b50ea6 0x6842a483cb00ea 0x37412281ab0eb2 0x1cc442c81a90306))) (q (q (w 0x14a422f88d8810f 0x2f42af838b0eb6 0x9c412a88890ebe 0xa52054c731048a) (w 0x1543b080a91372 0x9140d587590342 0x1cc442c81a90306 0x10cc1d540b5810e)) (q (w 0xe5422f874d08fe 0x3a43fd87bb0eb6 0x21b421d83070c42 0xf8c1f48753081a) (w 0x1b5c3ab80a700ea 0x15240d58759033a 0x1af43a88107010e 0xbcc06e8117009a))))) (q (q (q (q (w 0x6a40c180b50172 0x1d3203ac8590e62 0x544368433061e 0x5e432840a78ebe) (w 0xf841ba804b00b6 0x10bc3ab83e711a6 0x150424a875d0786 0x23ac46083c90596)) (q (w 0x6ac3ac819d085e 0x37408b80870a92 0x1d7c05a80b905e6 0x68403a85cd04e2) (w 0x1cc442c81a90306 0x15ec00d875a8097 0x12c3a98015014e 0x1734138875f114a))) (q (q (w 0x1d4435e804d00ea 0x2d4083811701ba 0x6ac0d48183010e 0x6e39888590342) (w 0x25c26380ab1149 0xc3c3ad81d5106e 0x16042bd8757060e 0x3144dd85168097)) (q (w 0x1ec4d4817d0eba 0x8c0e381bf00ce 0x61414682410cda 0x74c00d806f04d6) (w 0x1cc442c8757012e 0x18c2c0857f086e 0x1d7403389a880b7 0x6c02f86410426)))) (q (q (q (w 0x16c0e6810d0536 0x21641a0804b086a 0x16042bd84370e62 0x6a4076405b80c6) (w 0x734086805f031e 0x20c01140638af6 0x205c13581850482 0x1d60e985810afe)) (q (w 0x7ec2e680710225 0x25c03a81a90342 0x1cc442c875700c6 0x39400d40638b02) (w 0x1cc40d481d3030a 0x684030829710b2 0x15ec39888590eae 0x7442e86fa80e3))) (q (q (w 0x21643ab80970426 0x1cc4038806f0b02 0x57c02d86bc810f 0x1a8c3af868907ba) (w 0x9e413d806700f6 0x39c120866d0046 0x74c0c280950eb6 0x1c4037808703aa)) (q (w 0x160439888590eae 0x22f202dc4330e9a 0x12c02984050816 0x1bec03d80e70d12) (w 0x1bc323885d0426 0x16042bd87310dae 0x16c0e684330e9a 0x1e407a407190b2))))))) (q (q (q (q (q (q (w 0x1af420680530d12 0x1b5c025801b021a 0x1d342c0873110b2 0x14e038805b0866) (w 0x39413480ad031d 0x16c03881a900a6 0x14e2bd873110b2 0x27a02dc2630e61)) (q (w 0x37435180cf079e 0x16c03186bd00ca 0x14c21a874f0dae 0x61a02dc7530ea2) (w 0x90401180ed0102 0x15fc135881700ea 0x261c01740638b02 0x3b400e802503aa))) (q (q (w 0x1cc403185810afe 0x374010875710b2 0x1d44029874f0af6 0x1d5c42c873100c6) (w 0x1d44029843500b6 0x2c414e40218ea6 0x214c25f4053848a 0x1a3c1db405b8596)) (q (w 0x1961c980ca80c7 0x2c405180450765 0x15fc39888590eae 0xf5408387510862) (w 0x84217874f0ebe 0x21ec4f940718d46 0x1244249845d0aa6 0x74012802f10a6)))) (q (q (q (w 0x1c437d81a904d6 0x1d7c3ad83d5061e 0x22240e481d503a6 0x2164120891704e2) (w 0x16042bf857b0e62 0x1d44217874f00ee 0x1c606e86a30042 0x2b203ac01901d5)) (q (w 0x15ec42e807b84ba 0x41c3158402810f 0x1d7414d839306ce 0x89c11480670d12) (w 0x1bec0d4820d0046 0x15ec3ab80750096 0x10bc3a780770b02 0x26e406e80210ea2))) (q (q (w 0x1cc403885cd010e 0x1c42e6805f10b2 0x18a025c57b10b2 0x33c3ad83d5061e) (w 0x75402d875f00ce 0x71c13d80230d46 0x1b5c3ab80dd011e 0x10bc3a780770b02)) (q (w 0x6840ca80210ea2 0x8639888590096 0x160a025c5470921 0x104398405b8042) (w 0x4da020c859000a 0x89c3ae868900da 0x9a4030820b0c82 0x46435e804d052e))))) (q (q (q (q (w 0x1b5c3ab8041008e 0x21640e9800b0e62 0x862026c751018e 0x17e084870f028a) (w 0x85411489110eb9 0x18e08c829480c3 0x1d3a02cc0590e1d 0x1fc015406580ca)) (q (w 0x1b5c3a586f90eaa 0x1a8c2a1875f07aa 0x1d3c01781c901ba 0x1d6c22f82650a92) (w 0x151c3ac885903aa 0x22dc28d402b8e62 0x1d74305835f0c66 0x11446783b71036))) (q (q (w 0x1d6c22f802b0e9a 0x15f442c81d503fa 0xf5436b80cf0eb2 0x37435185430ebe) (w 0x15243a7802f00ce 0x2ec39882650a8e 0x15dc2be87310a86 0x1d82015c85901ba)) (q (w 0x16c2ae82930152 0x26e4138875f07aa 0x68406e86a3040a 0x1cc442c81ab0eb2) (w 0x1954465847a80b7 0x185c30a83cb0c66 0x42420883090c86 0x1d6c22f87511096)))) (q (q (q (w 0x71402240718abe 0xf3c40887530772 0x216418486430c2a 0x374351874f019e) (w 0x1d441c984110dae 0x1af4038829d020e 0x16c03e87610076 0x60c3ac874f019e)) (q (w 0x6740d481ab0036 0x216436b802b04d6 0x6e06e86a30e62 0x2392015c4fd0b05) (w 0x32c3ad403b902a 0x1162af884b0ea2 0xe4c06583010eb5 0x20c02dc7510e9a))) (q (q (w 0x21643ac88a5005e 0x1cc4122818704ba 0x8c2af899a80e3 0x1c4015c4fd0056) (w 0x98412e8245030e 0x1cc4010801b0482 0x61a038c75710b2 0x6c1308245000e)) (q (w 0x1c43a787310042 0x22d42948760800f 0xa2c24a89390886 0x1d3c11e875f0262) (w 0x8c279875d00e2 0x1d6419e875b08be 0x97412281870056 0x8406e824104c2)))))) (q (q (q (q (q (w 0x1cc400d875710b2 0x26dc44c87608057 0x41c03683671222 0x7b4113829b0d12) (w 0x2dc00489b9042a 0x1d44187802b04f6 0x13cc1f6875b0eba 0x1c011833d0af2)) (q (w 0x216404986d70eae 0x9140c3825d0482 0x1c43a787310036 0x1d4400b8064800f) (w 0x1cc43ab80a30eb2 0x1d3400580050042 0x37400388590102 0x15dc130829c8013))) (q (q (w 0x22942af80268037 0x1d5c00480a30eb6 0x74c023801b01ba 0x263988859000e) (w 0x8e00380470081 0x1d6400b80450e9d 0x1d6c03089a30356 0x8c2bc855f0ea2)) (q (w 0x9ec2e680850ec2 0x1a2400d800904e2 0x20402380790e9a 0x84398875700ce) (w 0x1c0e9800b000a 0x58c3a6400990b2 0xa54027845f00b2 0x8436b80bf0eba)))) (q (q (q (w 0x8540ce88550eb2 0x1d8403186bd041e 0x1cc4109825d00fa 0x216400381d30012) (w 0x241c1bc875c8037 0x1d4c3a7801702c6 0x13c00a82cd08be 0x3413882950ebe)) (q (w 0x1b5c3ab87510036 0x1406e86a30042 0x67442a87590016 0x1af4107821504ca) (w 0x97403e876100c6 0x2449c87310426 0x3642c800703a6 0x97400b802f0e9d))) (q (q (w 0x215400580050042 0x1c0e987310012 0xa5c42c84ff0afa 0x1c0e9800d0af2) (w 0x1ec19e400590b2 0x24002875b0abe 0x163988859000e 0x21642af81d5052d)) (q (w 0x1e398800504be 0x14c14e80470df5 0x26398800504be 0x1af43a6805f0d11) (w 0x1b5c031808100f2 0x1d8403380c710b2 0x1cc4002825f00fa 0x2c01886fa8017))))) (q (q (q (q (w 0x216400c82130ea2 0x1cc4002825f04c6 0x2392005c0070eb6 0x14a41ea87510166) (w 0x15413887610ebe 0x31c06e86a31372 0x97c13180950e9e 0x2c442c81d30e62)) (q (w 0x14a401d400d800a 0x15744258761076a 0x1a8c1ea8005018e 0x9ec3af858301ba) (w 0x8400e86fb001a 0x98c04a874f04ce 0x74c398800504be 0x12a00ac8590016))) (q (q (w 0x3437d80250336 0x54108802f037e 0x2c0e980950e9e 0x97c1318859000e) (w 0x132003c731000a 0x1bec0e980091272 0x98c06e806f01ce 0xfb42bc8731000a)) (q (w 0x1c27c875b0126 0x30402d400990b2 0x11843ac80090e9e 0x1400384ff09fa) (w 0x15a2002c85901ba 0x24400240078abe 0x12004c02d000b 0x2404e81bd04ee)))) (q (q (q (w 0x10940b7880c8013 0x9dc01e400b8af6 0x13840498068801b 0x111c21884a90066) (w 0x66c13b84af0892 0x10bc12e857f0b02 0x15d4070811502ee 0x2c2bd800d088a)) (q (w 0x38408a804304ea 0x34222857503da 0x242c0857b0016 0x19b407c80068013) (w 0x2074006827304da 0x9b4044400781ee 0x135c004401581ee 0x11142ba8015032e))) (q (q (w 0x9cc01a857b000e 0x341368050800f 0x1c0b7800b01a2 0xd4218857b04e6) (w 0x7541298812800f 0xcd2005c57b0ae6 0x1b435d800b0072 0x504222816f02ea)) (q (w 0xa43438037049a 0xabc217809b000e 0x3ca001c0770006 0x9fa001c003005a) (w 0x1e049800310ce 0x64c00482770ab5 0x1cbc13f8007032e 0xe01a80930006))))))))) (q (q (q (q (w 0xc2b0802d0001 0x734112836a8003 0x157406181bc8007 0xae40df8126800f) (w 0x2e27c808c8013 0x15ec2c080030091 0x562c085b8801b 0xc00a81950019)) (q (w 0xe2c0857b0d22 0x362c0857b0149 0x34008822b0005 0xd4002400384da) (w 0x56006811e8023 0x1c7c38e840501a5 0x18143fd867f0ae6 0x1c6c32f85270866))) (q (q (w 0x125431485530886 0x1ca439383dd08be 0x1bc438c869f0e56 0x40c2bd872d0e42) (w 0x66c0a084af0126 0x1c2ad84c9007a 0x15fc12c825d04ee 0x340c9823d0b02)) (q (w 0x19b2003c015006a 0x1c12080f704e6 0x1e740ea800a802b 0x197c33f852108be) (w 0xf743cd88670aa2 0x11bc23884890126 0x22c4f6823700ae 0x9d4139866d0192)))) (q (q (q (w 0x8f42c0857f04ba 0x9dc00a80070482 0x160411888e6800f 0x2bc03586c48017) (w 0x2c3cf89b10006 0x1e8c433815b0f36 0x1ab402e8093046e 0x11bc23887a10f1e)) (q (w 0x9dc23684730332 0xe139826d04ea 0x15ec0068073052d 0x219a005c27304da) (w 0x2844b7400d8126 0x4a439683dd00ba 0x50404987210d3e 0x3414b81e90012))) (q (q (w 0x9d413680030016 0xe2bd800704ee 0x262003c55d007d 0xc0074009832e) (w 0xc000800e8007 0xe13f800184ee 0x4c0ea8011003d 0x1e00080070aba)) (q (w 0x400381cd0011 0x407980050006 0xa 0x0) (w 0x0 0x0 0x0 0x0))))))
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
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H1_R1_H4_R1_H3_R1_H3_R1_H3_R1_H1_R1_H1_R1_H1_R1_H1_R1_H4_R1.H2 := by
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
  have Z18 := (m.lowC 0 0 [1, 2, 4, 8, 16, 32] (by decide))
  have Z24 := (m.upC 0 1 [2, 4] (by decide))
  have Z25 := (m.upC 0 1 [2, 8] (by decide))
  have Z26 := (m.upC 0 1 [2, 16] (by decide))
  have Z28 := (m.upC 0 1 [4, 8] (by decide))
  have Z29 := (m.upC 0 1 [4, 16] (by decide))
  have Z31 := (m.upC 0 1 [8, 16] (by decide))
  have Z34 := (m.lowC 0 1 [1, 2, 4, 8, 16, 32] (by decide))
  have Z88 := (m.sepC 2 (by decide))
  have Z101 := (m.upC 2 0 [0, 6, 34] (by decide))
  have Z113 := (m.lowC 2 0 [3, 6, 10, 18, 34] (by decide))
  have Z115 := (m.upC 2 1 [3, 0, 6] (by decide))
  have Z117 := (m.upC 2 1 [3, 0, 18] (by decide))
  have Z125 := (m.upC 2 1 [0, 6, 10] (by decide))
  have Z126 := (m.upC 2 1 [0, 6, 18] (by decide))
  have Z127 := (m.upC 2 1 [0, 6, 34] (by decide))
  have Z128 := (m.upC 2 1 [0, 10, 18] (by decide))
  have Z129 := (m.upC 2 1 [0, 10, 34] (by decide))
  have Z130 := (m.upC 2 1 [0, 18, 34] (by decide))
  have Z139 := (m.lowC 2 1 [3, 6, 10, 18, 34] (by decide))
  have Z146 := (m.upC 3 0 [2, 7, 11] (by decide))
  have Z158 := (m.upC 3 0 [7, 11, 19] (by decide))
  have Z159 := (m.upC 3 0 [7, 11, 35] (by decide))
  have Z174 := (m.upC 3 1 [2, 7, 35] (by decide))
  have Z188 := (m.lowC 3 1 [2, 1, 7, 11, 19] (by decide))
  have Z191 := (m.lowC 3 1 [2, 1, 11, 19, 35] (by decide))
  have Z193 := (m.lowC 3 1 [1, 7, 11, 19, 35] (by decide))
  have Z194 := (m.sepC 4 (by decide))
  have Z199 := (m.upC 4 0 [5, 0, 12] (by decide))
  have Z212 := (m.upC 4 0 [0, 12, 36] (by decide))
  have Z213 := (m.upC 4 0 [0, 20, 36] (by decide))
  have Z218 := (m.lowC 4 0 [5, 6, 12, 20, 36] (by decide))
  have Z221 := (m.upC 4 1 [5, 6, 0] (by decide))
  have Z225 := (m.upC 4 1 [5, 0, 12] (by decide))
  have Z231 := (m.upC 4 1 [6, 0, 12] (by decide))
  have Z232 := (m.upC 4 1 [6, 0, 20] (by decide))
  have Z233 := (m.upC 4 1 [6, 0, 36] (by decide))
  have Z237 := (m.upC 4 1 [0, 12, 20] (by decide))
  have Z238 := (m.upC 4 1 [0, 12, 36] (by decide))
  have Z239 := (m.upC 4 1 [0, 20, 36] (by decide))
  have Z244 := (m.lowC 4 1 [5, 6, 12, 20, 36] (by decide))
  have Z249 := (m.upC 5 0 [4, 7, 13] (by decide))
  have Z261 := (m.upC 5 0 [7, 13, 21] (by decide))
  have Z262 := (m.upC 5 0 [7, 13, 37] (by decide))
  have Z273 := (m.lowC 5 0 [7, 1, 13, 21, 37] (by decide))
  have Z287 := (m.upC 5 1 [7, 13, 21] (by decide))
  have Z295 := (m.lowC 5 1 [4, 7, 1, 13, 37] (by decide))
  have Z296 := (m.lowC 5 1 [4, 7, 1, 21, 37] (by decide))
  have Z298 := (m.lowC 5 1 [4, 1, 13, 21, 37] (by decide))
  have Z299 := (m.lowC 5 1 [7, 1, 13, 21, 37] (by decide))
  have Z300 := (m.sepC 6 (by decide))
  have Z307 := (m.upC 6 0 [7, 2, 38] (by decide))
  have Z308 := (m.upC 6 0 [7, 14, 22] (by decide))
  have Z309 := (m.upC 6 0 [7, 14, 38] (by decide))
  have Z310 := (m.upC 6 0 [7, 22, 38] (by decide))
  have Z315 := (m.upC 6 0 [4, 14, 38] (by decide))
  have Z320 := (m.upC 6 0 [14, 22, 38] (by decide))
  have Z323 := (m.lowC 6 0 [7, 4, 2, 22, 38] (by decide))
  have Z326 := (m.lowC 6 0 [4, 2, 14, 22, 38] (by decide))
  have Z329 := (m.upC 6 1 [7, 4, 22] (by decide))
  have Z332 := (m.upC 6 1 [7, 2, 22] (by decide))
  have Z333 := (m.upC 6 1 [7, 2, 38] (by decide))
  have Z336 := (m.upC 6 1 [7, 22, 38] (by decide))
  have Z342 := (m.upC 6 1 [4, 22, 38] (by decide))
  have Z345 := (m.upC 6 1 [2, 22, 38] (by decide))
  have Z348 := (m.lowC 6 1 [7, 4, 2, 14, 38] (by decide))
  have Z353 := (m.sepC 7 (by decide))
  have Z356 := (m.upC 7 0 [6, 5, 23] (by decide))
  have Z357 := (m.upC 7 0 [6, 5, 39] (by decide))
  have Z365 := (m.upC 7 0 [5, 3, 23] (by decide))
  have Z366 := (m.upC 7 0 [5, 3, 39] (by decide))
  have Z369 := (m.upC 7 0 [5, 23, 39] (by decide))
  have Z374 := (m.lowC 7 0 [6, 5, 3, 15, 23] (by decide))
  have Z375 := (m.lowC 7 0 [6, 5, 3, 15, 39] (by decide))
  have Z378 := (m.lowC 7 0 [6, 3, 15, 23, 39] (by decide))
  have Z381 := (m.upC 7 1 [6, 5, 15] (by decide))
  have Z383 := (m.upC 7 1 [6, 5, 39] (by decide))
  have Z388 := (m.upC 7 1 [6, 15, 39] (by decide))
  have Z395 := (m.upC 7 1 [5, 23, 39] (by decide))
  have Z402 := (m.lowC 7 1 [6, 5, 3, 23, 39] (by decide))
  have Z403 := (m.lowC 7 1 [6, 5, 15, 23, 39] (by decide))
  have Z405 := (m.lowC 7 1 [5, 3, 15, 23, 39] (by decide))
  have Z406 := (m.sepC 8 (by decide))
  have Z414 := (m.upC 8 0 [9, 0, 24] (by decide))
  have Z417 := (m.upC 8 0 [10, 12, 0] (by decide))
  have Z426 := (m.upC 8 0 [0, 24, 40] (by decide))
  have Z440 := (m.upC 8 1 [9, 0, 24] (by decide))
  have Z443 := (m.upC 8 1 [10, 12, 0] (by decide))
  have Z446 := (m.upC 8 1 [10, 0, 24] (by decide))
  have Z447 := (m.upC 8 1 [10, 0, 40] (by decide))
  have Z449 := (m.upC 8 1 [12, 0, 24] (by decide))
  have Z450 := (m.upC 8 1 [12, 0, 40] (by decide))
  have Z452 := (m.upC 8 1 [0, 24, 40] (by decide))
  have Z455 := (m.lowC 8 1 [9, 10, 12, 24, 40] (by decide))
  have Z460 := (m.upC 9 0 [8, 11, 13] (by decide))
  have Z471 := (m.upC 9 0 [11, 13, 25] (by decide))
  have Z472 := (m.upC 9 0 [11, 13, 41] (by decide))
  have Z509 := (m.lowC 9 1 [8, 11, 1, 25, 41] (by decide))
  have Z512 := (m.sepC 10 (by decide))
  have Z513 := (m.upC 10 0 [11, 8, 14] (by decide))
  have Z517 := (m.upC 10 0 [11, 14, 2] (by decide))
  have Z518 := (m.upC 10 0 [11, 14, 26] (by decide))
  have Z519 := (m.upC 10 0 [11, 14, 42] (by decide))
  have Z520 := (m.upC 10 0 [11, 2, 26] (by decide))
  have Z521 := (m.upC 10 0 [11, 2, 42] (by decide))
  have Z522 := (m.upC 10 0 [11, 26, 42] (by decide))
  have Z525 := (m.upC 10 0 [8, 14, 42] (by decide))
  have Z530 := (m.upC 10 0 [14, 2, 42] (by decide))
  have Z531 := (m.upC 10 0 [14, 26, 42] (by decide))
  have Z541 := (m.upC 10 1 [11, 8, 26] (by decide))
  have Z546 := (m.upC 10 1 [11, 2, 26] (by decide))
  have Z547 := (m.upC 10 1 [11, 2, 42] (by decide))
  have Z548 := (m.upC 10 1 [11, 26, 42] (by decide))
  have Z554 := (m.upC 10 1 [8, 26, 42] (by decide))
  have Z558 := (m.upC 10 1 [2, 26, 42] (by decide))
  have Z559 := (m.lowC 10 1 [11, 8, 14, 2, 26] (by decide))
  have Z560 := (m.lowC 10 1 [11, 8, 14, 2, 42] (by decide))
  have Z561 := (m.lowC 10 1 [11, 8, 14, 26, 42] (by decide))
  have Z563 := (m.lowC 10 1 [11, 14, 2, 26, 42] (by decide))
  have Z565 := (m.sepC 11 (by decide))
  have Z567 := (m.upC 11 0 [10, 9, 3] (by decide))
  have Z569 := (m.upC 11 0 [10, 9, 43] (by decide))
  have Z580 := (m.upC 11 0 [9, 3, 43] (by decide))
  have Z586 := (m.lowC 11 0 [10, 9, 15, 3, 27] (by decide))
  have Z588 := (m.lowC 11 0 [10, 9, 15, 27, 43] (by decide))
  have Z590 := (m.lowC 11 0 [10, 15, 3, 27, 43] (by decide))
  have Z591 := (m.lowC 11 0 [9, 15, 3, 27, 43] (by decide))
  have Z597 := (m.upC 11 1 [10, 15, 27] (by decide))
  have Z610 := (m.upC 11 1 [15, 27, 43] (by decide))
  have Z611 := (m.upC 11 1 [3, 27, 43] (by decide))
  have Z618 := (m.sepC 12 (by decide))
  have Z622 := (m.upC 12 0 [13, 14, 44] (by decide))
  have Z625 := (m.upC 12 0 [13, 8, 44] (by decide))
  have Z627 := (m.upC 12 0 [13, 4, 44] (by decide))
  have Z631 := (m.upC 12 0 [14, 8, 44] (by decide))
  have Z633 := (m.upC 12 0 [14, 4, 44] (by decide))
  have Z639 := (m.lowC 12 0 [13, 14, 8, 4, 28] (by decide))
  have Z644 := (m.lowC 12 0 [14, 8, 4, 28, 44] (by decide))
  have Z650 := (m.upC 12 1 [13, 8, 28] (by decide))
  have Z652 := (m.upC 12 1 [13, 4, 28] (by decide))
  have Z666 := (m.lowC 12 1 [13, 14, 8, 4, 44] (by decide))
  have Z671 := (m.sepC 13 (by decide))
  have Z676 := (m.upC 13 0 [12, 9, 5] (by decide))
  have Z677 := (m.upC 13 0 [12, 9, 29] (by decide))
  have Z690 := (m.upC 13 0 [9, 29, 45] (by decide))
  have Z694 := (m.lowC 13 0 [12, 15, 9, 29, 45] (by decide))
  have Z695 := (m.lowC 13 0 [12, 15, 5, 29, 45] (by decide))
  have Z697 := (m.lowC 13 0 [15, 9, 5, 29, 45] (by decide))
  have Z699 := (m.upC 13 1 [12, 15, 5] (by decide))
  have Z701 := (m.upC 13 1 [12, 15, 45] (by decide))
  have Z718 := (m.lowC 13 1 [12, 15, 9, 5, 29] (by decide))
  have Z720 := (m.lowC 13 1 [12, 15, 9, 29, 45] (by decide))
  have Z721 := (m.lowC 13 1 [12, 15, 5, 29, 45] (by decide))
  have Z722 := (m.lowC 13 1 [12, 9, 5, 29, 45] (by decide))
  have Z723 := (m.lowC 13 1 [15, 9, 5, 29, 45] (by decide))
  have Z736 := (m.upC 14 0 [12, 10, 30] (by decide))
  have Z738 := (m.upC 14 0 [12, 6, 30] (by decide))
  have Z741 := (m.upC 14 0 [10, 6, 30] (by decide))
  have Z746 := (m.lowC 14 0 [15, 12, 10, 6, 46] (by decide))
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
  have Z815 := (m.upC 15 1 [13, 11, 31] (by decide))
  have Z817 := (m.upC 15 1 [13, 7, 31] (by decide))
  have Z819 := (m.upC 15 1 [13, 31, 47] (by decide))
  have Z820 := (m.upC 15 1 [11, 7, 31] (by decide))
  have Z821 := (m.upC 15 1 [11, 7, 47] (by decide))
  have Z822 := (m.upC 15 1 [11, 31, 47] (by decide))
  have Z823 := (m.upC 15 1 [7, 31, 47] (by decide))
  have Z824 := (m.lowC 15 1 [14, 13, 11, 7, 31] (by decide))
  have Z825 := (m.lowC 15 1 [14, 13, 11, 7, 47] (by decide))
  have Z828 := (m.lowC 15 1 [14, 11, 7, 31, 47] (by decide))
  have Z836 := (m.upC 16 0 [17, 20, 0] (by decide))
  have Z838 := (m.upC 16 0 [17, 24, 0] (by decide))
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
  have Z910 := (m.upC 17 1 [21, 25] (by decide))
  have Z912 := (m.upC 17 1 [21, 49] (by decide))
  have Z916 := (m.lowC 17 1 [16, 19, 21, 25, 1, 49] (by decide))
  have Z917 := (m.sepC 18 (by decide))
  have Z925 := (m.upC 18 0 [19, 26, 2] (by decide))
  have Z948 := (m.upC 18 1 [19, 22, 26] (by decide))
  have Z949 := (m.upC 18 1 [19, 22, 2] (by decide))
  have Z950 := (m.upC 18 1 [19, 22, 50] (by decide))
  have Z952 := (m.upC 18 1 [19, 26, 50] (by decide))
  have Z960 := (m.upC 18 1 [22, 26, 2] (by decide))
  have Z961 := (m.upC 18 1 [22, 26, 50] (by decide))
  have Z962 := (m.upC 18 1 [22, 2, 50] (by decide))
  have Z963 := (m.upC 18 1 [26, 2, 50] (by decide))
  have Z966 := (m.lowC 18 1 [19, 16, 22, 2, 50] (by decide))
  have Z967 := (m.lowC 18 1 [19, 16, 26, 2, 50] (by decide))
  have Z971 := (m.upC 19 0 [18, 17, 23] (by decide))
  have Z983 := (m.upC 19 0 [17, 23, 51] (by decide))
  have Z997 := (m.upC 19 1 [18, 17, 23] (by decide))
  have Z998 := (m.upC 19 1 [18, 17, 27] (by decide))
  have Z1000 := (m.upC 19 1 [18, 17, 51] (by decide))
  have Z1007 := (m.upC 19 1 [17, 23, 27] (by decide))
  have Z1008 := (m.upC 19 1 [17, 23, 3] (by decide))
  have Z1009 := (m.upC 19 1 [17, 23, 51] (by decide))
  have Z1010 := (m.upC 19 1 [17, 27, 3] (by decide))
  have Z1011 := (m.upC 19 1 [17, 27, 51] (by decide))
  have Z1023 := (m.sepC 20 (by decide))
  have Z1044 := (m.lowC 20 0 [21, 22, 16, 28, 4] (by decide))
  have Z1051 := (m.upC 20 1 [21, 22, 28] (by decide))
  have Z1057 := (m.upC 20 1 [21, 28, 4] (by decide))
  have Z1058 := (m.upC 20 1 [21, 28, 52] (by decide))
  have Z1063 := (m.upC 20 1 [22, 28, 4] (by decide))
  have Z1064 := (m.upC 20 1 [22, 28, 52] (by decide))
  have Z1069 := (m.upC 20 1 [28, 4, 52] (by decide))
  have Z1072 := (m.lowC 20 1 [21, 22, 16, 4, 52] (by decide))
  have Z1076 := (m.sepC 21 (by decide))
  have Z1077 := (m.upC 21 0 [20, 23, 17] (by decide))
  have Z1082 := (m.upC 21 0 [20, 17, 5] (by decide))
  have Z1087 := (m.upC 21 0 [23, 17, 29] (by decide))
  have Z1100 := (m.lowC 21 0 [20, 23, 29, 5, 53] (by decide))
  have Z1103 := (m.upC 21 1 [20, 23, 17] (by decide))
  have Z1108 := (m.upC 21 1 [20, 17, 5] (by decide))
  have Z1109 := (m.upC 21 1 [20, 17, 53] (by decide))
  have Z1114 := (m.upC 21 1 [23, 17, 5] (by decide))
  have Z1115 := (m.upC 21 1 [23, 17, 53] (by decide))
  have Z1126 := (m.lowC 21 1 [20, 23, 29, 5, 53] (by decide))
  have Z1129 := (m.sepC 22 (by decide))
  have Z1131 := (m.upC 22 0 [23, 20, 30] (by decide))
  have Z1134 := (m.upC 22 0 [23, 18, 30] (by decide))
  have Z1137 := (m.upC 22 0 [23, 30, 6] (by decide))
  have Z1146 := (m.upC 22 0 [18, 30, 6] (by decide))
  have Z1156 := (m.upC 22 1 [23, 20, 18] (by decide))
  have Z1158 := (m.upC 22 1 [23, 20, 6] (by decide))
  have Z1159 := (m.upC 22 1 [23, 20, 54] (by decide))
  have Z1161 := (m.upC 22 1 [23, 18, 6] (by decide))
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
  have Z1189 := (m.upC 23 0 [22, 19, 55] (by decide))
  have Z1191 := (m.upC 23 0 [22, 31, 55] (by decide))
  have Z1192 := (m.upC 23 0 [22, 7, 55] (by decide))
  have Z1198 := (m.upC 23 0 [21, 7, 55] (by decide))
  have Z1201 := (m.upC 23 0 [19, 7, 55] (by decide))
  have Z1202 := (m.upC 23 0 [31, 7, 55] (by decide))
  have Z1203 := (m.lowC 23 0 [22, 21, 19, 31, 7] (by decide))
  have Z1210 := (m.upC 23 1 [22, 21, 31] (by decide))
  have Z1211 := (m.upC 23 1 [22, 21, 7] (by decide))
  have Z1212 := (m.upC 23 1 [22, 21, 55] (by decide))
  have Z1213 := (m.upC 23 1 [22, 19, 31] (by decide))
  have Z1215 := (m.upC 23 1 [22, 19, 55] (by decide))
  have Z1216 := (m.upC 23 1 [22, 31, 7] (by decide))
  have Z1217 := (m.upC 23 1 [22, 31, 55] (by decide))
  have Z1218 := (m.upC 23 1 [22, 7, 55] (by decide))
  have Z1222 := (m.upC 23 1 [21, 31, 7] (by decide))
  have Z1223 := (m.upC 23 1 [21, 31, 55] (by decide))
  have Z1225 := (m.upC 23 1 [19, 31, 7] (by decide))
  have Z1226 := (m.upC 23 1 [19, 31, 55] (by decide))
  have Z1235 := (m.sepC 24 (by decide))
  have Z1256 := (m.lowC 24 0 [25, 26, 28, 16, 8] (by decide))
  have Z1262 := (m.upC 24 1 [25, 26, 28] (by decide))
  have Z1267 := (m.upC 24 1 [25, 28, 8] (by decide))
  have Z1273 := (m.upC 24 1 [26, 28, 8] (by decide))
  have Z1285 := (m.lowC 24 1 [25, 26, 16, 8, 56] (by decide))
  have Z1288 := (m.sepC 25 (by decide))
  have Z1297 := (m.upC 25 0 [24, 17, 57] (by decide))
  have Z1306 := (m.upC 25 0 [29, 17, 57] (by decide))
  have Z1311 := (m.lowC 25 0 [24, 27, 29, 9, 57] (by decide))
  have Z1316 := (m.upC 25 1 [24, 27, 17] (by decide))
  have Z1323 := (m.upC 25 1 [24, 17, 57] (by decide))
  have Z1328 := (m.upC 25 1 [27, 17, 9] (by decide))
  have Z1329 := (m.upC 25 1 [27, 17, 57] (by decide))
  have Z1341 := (m.sepC 26 (by decide))
  have Z1353 := (m.upC 26 0 [24, 30, 10] (by decide))
  have Z1369 := (m.upC 26 1 [27, 24, 18] (by decide))
  have Z1370 := (m.upC 26 1 [27, 24, 10] (by decide))
  have Z1371 := (m.upC 26 1 [27, 24, 58] (by decide))
  have Z1375 := (m.upC 26 1 [27, 18, 10] (by decide))
  have Z1376 := (m.upC 26 1 [27, 18, 58] (by decide))
  have Z1377 := (m.upC 26 1 [27, 10, 58] (by decide))
  have Z1381 := (m.upC 26 1 [24, 18, 10] (by decide))
  have Z1393 := (m.lowC 26 1 [24, 30, 18, 10, 58] (by decide))
  have Z1394 := (m.sepC 27 (by decide))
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
  have Z1437 := (m.upC 27 1 [31, 19, 11] (by decide))
  have Z1438 := (m.upC 27 1 [31, 19, 59] (by decide))
  have Z1439 := (m.upC 27 1 [31, 11, 59] (by decide))
  have Z1444 := (m.lowC 27 1 [26, 25, 19, 11, 59] (by decide))
  have Z1446 := (m.lowC 27 1 [25, 31, 19, 11, 59] (by decide))
  have Z1447 := (m.sepC 28 (by decide))
  have Z1490 := (m.upC 28 1 [24, 20, 12] (by decide))
  have Z1491 := (m.upC 28 1 [24, 20, 60] (by decide))
  have Z1492 := (m.upC 28 1 [24, 12, 60] (by decide))
  have Z1493 := (m.upC 28 1 [20, 12, 60] (by decide))
  have Z1494 := (m.lowC 28 1 [29, 30, 24, 20, 12] (by decide))
  have Z1495 := (m.lowC 28 1 [29, 30, 24, 20, 60] (by decide))
  have Z1496 := (m.lowC 28 1 [29, 30, 24, 12, 60] (by decide))
  have Z1497 := (m.lowC 28 1 [29, 30, 20, 12, 60] (by decide))
  have Z1499 := (m.lowC 28 1 [30, 24, 20, 12, 60] (by decide))
  have Z1516 := (m.upC 29 0 [31, 13, 61] (by decide))
  have Z1519 := (m.upC 29 0 [25, 13, 61] (by decide))
  have Z1520 := (m.upC 29 0 [21, 13, 61] (by decide))
  have Z1521 := (m.lowC 29 0 [28, 31, 25, 21, 13] (by decide))
  have Z1560 := (m.upC 30 0 [31, 26, 62] (by decide))
  have Z1562 := (m.upC 30 0 [31, 22, 62] (by decide))
  have Z1563 := (m.upC 30 0 [31, 14, 62] (by decide))
  have Z1571 := (m.upC 30 0 [26, 22, 62] (by decide))
  have Z1572 := (m.upC 30 0 [26, 14, 62] (by decide))
  have Z1573 := (m.upC 30 0 [22, 14, 62] (by decide))
  have Z1606 := (m.sepC 31 (by decide))
  have Z1632 := (m.lowC 31 0 [29, 27, 23, 15, 63] (by decide))
  have Z1649 := (m.upC 31 1 [27, 23, 15] (by decide))
  have Z1656 := (m.lowC 31 1 [30, 29, 23, 15, 63] (by decide))
  have Z1666 := (m.upC 32 0 [33, 36, 0] (by decide))
  have Z1668 := (m.upC 32 0 [33, 40, 0] (by decide))
  have Z1712 := (m.pinC 33 0 (by decide))
  have Z1713 := (m.pinC 33 1 (by decide))
  have Z1729 := (m.lowC 33 0 [32, 35, 37, 41, 49, 1] (by decide))
  have Z1735 := (m.upC 33 1 [35, 37] (by decide))
  have Z1736 := (m.upC 33 1 [35, 41] (by decide))
  have Z1739 := (m.upC 33 1 [37, 41] (by decide))
  have Z1740 := (m.upC 33 1 [37, 49] (by decide))
  have Z1745 := (m.lowC 33 1 [32, 35, 37, 41, 49, 1] (by decide))
  have Z1746 := (m.sepC 34 (by decide))
  have Z1751 := (m.upC 34 0 [35, 38, 42] (by decide))
  have Z1752 := (m.upC 34 0 [35, 38, 50] (by decide))
  have Z1754 := (m.upC 34 0 [35, 42, 50] (by decide))
  have Z1763 := (m.upC 34 0 [38, 42, 50] (by decide))
  have Z1764 := (m.upC 34 0 [38, 42, 2] (by decide))
  have Z1765 := (m.upC 34 0 [38, 50, 2] (by decide))
  have Z1777 := (m.upC 34 1 [35, 38, 42] (by decide))
  have Z1780 := (m.upC 34 1 [35, 42, 50] (by decide))
  have Z1789 := (m.upC 34 1 [38, 42, 50] (by decide))
  have Z1790 := (m.upC 34 1 [38, 42, 2] (by decide))
  have Z1791 := (m.upC 34 1 [38, 50, 2] (by decide))
  have Z1792 := (m.upC 34 1 [42, 50, 2] (by decide))
  have Z1794 := (m.lowC 34 1 [35, 32, 38, 42, 2] (by decide))
  have Z1795 := (m.lowC 34 1 [35, 32, 38, 50, 2] (by decide))
  have Z1796 := (m.lowC 34 1 [35, 32, 42, 50, 2] (by decide))
  have Z1798 := (m.lowC 34 1 [32, 38, 42, 50, 2] (by decide))
  have Z1800 := (m.upC 35 0 [34, 33, 39] (by decide))
  have Z1802 := (m.upC 35 0 [34, 33, 51] (by decide))
  have Z1813 := (m.upC 35 0 [33, 43, 51] (by decide))
  have Z1824 := (m.lowC 35 0 [34, 39, 43, 51, 3] (by decide))
  have Z1826 := (m.upC 35 1 [34, 33, 39] (by decide))
  have Z1827 := (m.upC 35 1 [34, 33, 43] (by decide))
  have Z1828 := (m.upC 35 1 [34, 33, 51] (by decide))
  have Z1836 := (m.upC 35 1 [33, 39, 43] (by decide))
  have Z1837 := (m.upC 35 1 [33, 39, 51] (by decide))
  have Z1839 := (m.upC 35 1 [33, 43, 51] (by decide))
  have Z1840 := (m.upC 35 1 [33, 43, 3] (by decide))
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
  have Z1874 := (m.lowC 36 0 [37, 38, 32, 44, 4] (by decide))
  have Z1894 := (m.upC 36 1 [38, 52, 4] (by decide))
  have Z1899 := (m.lowC 36 1 [37, 38, 32, 44, 52] (by decide))
  have Z1900 := (m.lowC 36 1 [37, 38, 32, 44, 4] (by decide))
  have Z1901 := (m.lowC 36 1 [37, 38, 32, 52, 4] (by decide))
  have Z1903 := (m.lowC 36 1 [37, 32, 44, 52, 4] (by decide))
  have Z1905 := (m.sepC 37 (by decide))
  have Z1911 := (m.upC 37 0 [36, 33, 53] (by decide))
  have Z1912 := (m.upC 37 0 [36, 33, 5] (by decide))
  have Z1916 := (m.upC 37 0 [39, 33, 45] (by decide))
  have Z1918 := (m.upC 37 0 [39, 33, 5] (by decide))
  have Z1929 := (m.lowC 37 0 [36, 39, 45, 53, 5] (by decide))
  have Z1932 := (m.upC 37 1 [36, 39, 33] (by decide))
  have Z1936 := (m.upC 37 1 [36, 33, 45] (by decide))
  have Z1937 := (m.upC 37 1 [36, 33, 53] (by decide))
  have Z1942 := (m.upC 37 1 [39, 33, 45] (by decide))
  have Z1943 := (m.upC 37 1 [39, 33, 53] (by decide))
  have Z1944 := (m.upC 37 1 [39, 33, 5] (by decide))
  have Z1948 := (m.upC 37 1 [33, 45, 53] (by decide))
  have Z1949 := (m.upC 37 1 [33, 45, 5] (by decide))
  have Z1950 := (m.upC 37 1 [33, 53, 5] (by decide))
  have Z1958 := (m.sepC 38 (by decide))
  have Z1979 := (m.lowC 38 0 [39, 36, 34, 46, 54] (by decide))
  have Z1980 := (m.lowC 38 0 [39, 36, 34, 46, 6] (by decide))
  have Z1982 := (m.lowC 38 0 [39, 36, 46, 54, 6] (by decide))
  have Z1983 := (m.lowC 38 0 [39, 34, 46, 54, 6] (by decide))
  have Z1984 := (m.lowC 38 0 [36, 34, 46, 54, 6] (by decide))
  have Z1988 := (m.upC 38 1 [39, 36, 6] (by decide))
  have Z1990 := (m.upC 38 1 [39, 34, 54] (by decide))
  have Z1991 := (m.upC 38 1 [39, 34, 6] (by decide))
  have Z2005 := (m.lowC 38 1 [39, 36, 34, 46, 54] (by decide))
  have Z2006 := (m.lowC 38 1 [39, 36, 34, 46, 6] (by decide))
  have Z2007 := (m.lowC 38 1 [39, 36, 34, 54, 6] (by decide))
  have Z2008 := (m.lowC 38 1 [39, 36, 46, 54, 6] (by decide))
  have Z2009 := (m.lowC 38 1 [39, 34, 46, 54, 6] (by decide))
  have Z2010 := (m.lowC 38 1 [36, 34, 46, 54, 6] (by decide))
  have Z2011 := (m.sepC 39 (by decide))
  have Z2018 := (m.upC 39 0 [38, 35, 7] (by decide))
  have Z2019 := (m.upC 39 0 [38, 47, 55] (by decide))
  have Z2020 := (m.upC 39 0 [38, 47, 7] (by decide))
  have Z2021 := (m.upC 39 0 [38, 55, 7] (by decide))
  have Z2027 := (m.upC 39 0 [37, 55, 7] (by decide))
  have Z2028 := (m.upC 39 0 [35, 47, 55] (by decide))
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
  have Z2052 := (m.upC 39 1 [37, 47, 7] (by decide))
  have Z2054 := (m.upC 39 1 [35, 47, 55] (by decide))
  have Z2056 := (m.upC 39 1 [35, 55, 7] (by decide))
  have Z2057 := (m.upC 39 1 [47, 55, 7] (by decide))
  have Z2060 := (m.lowC 39 1 [38, 37, 35, 55, 7] (by decide))
  have Z2064 := (m.sepC 40 (by decide))
  have Z2065 := (m.upC 40 0 [41, 42, 44] (by decide))
  have Z2067 := (m.upC 40 0 [41, 42, 56] (by decide))
  have Z2070 := (m.upC 40 0 [41, 44, 56] (by decide))
  have Z2076 := (m.upC 40 0 [42, 44, 56] (by decide))
  have Z2077 := (m.upC 40 0 [42, 44, 8] (by decide))
  have Z2083 := (m.upC 40 0 [44, 56, 8] (by decide))
  have Z2115 := (m.lowC 40 1 [41, 44, 32, 56, 8] (by decide))
  have Z2117 := (m.sepC 41 (by decide))
  have Z2122 := (m.upC 41 0 [40, 45, 33] (by decide))
  have Z2126 := (m.upC 41 0 [40, 33, 9] (by decide))
  have Z2131 := (m.upC 41 0 [43, 33, 57] (by decide))
  have Z2145 := (m.upC 41 1 [40, 43, 33] (by decide))
  have Z2148 := (m.upC 41 1 [40, 45, 33] (by decide))
  have Z2151 := (m.upC 41 1 [40, 33, 57] (by decide))
  have Z2154 := (m.upC 41 1 [43, 45, 33] (by decide))
  have Z2157 := (m.upC 41 1 [43, 33, 57] (by decide))
  have Z2160 := (m.upC 41 1 [45, 33, 57] (by decide))
  have Z2161 := (m.upC 41 1 [45, 33, 9] (by decide))
  have Z2170 := (m.sepC 42 (by decide))
  have Z2191 := (m.lowC 42 0 [43, 40, 46, 34, 58] (by decide))
  have Z2193 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
  have Z2195 := (m.lowC 42 0 [43, 46, 34, 58, 10] (by decide))
  have Z2196 := (m.lowC 42 0 [40, 46, 34, 58, 10] (by decide))
  have Z2204 := (m.upC 42 1 [43, 34, 58] (by decide))
  have Z2206 := (m.upC 42 1 [43, 58, 10] (by decide))
  have Z2217 := (m.lowC 42 1 [43, 40, 46, 34, 58] (by decide))
  have Z2218 := (m.lowC 42 1 [43, 40, 46, 34, 10] (by decide))
  have Z2219 := (m.lowC 42 1 [43, 40, 46, 58, 10] (by decide))
  have Z2220 := (m.lowC 42 1 [43, 40, 34, 58, 10] (by decide))
  have Z2221 := (m.lowC 42 1 [43, 46, 34, 58, 10] (by decide))
  have Z2222 := (m.lowC 42 1 [40, 46, 34, 58, 10] (by decide))
  have Z2223 := (m.sepC 43 (by decide))
  have Z2229 := (m.upC 43 0 [42, 47, 59] (by decide))
  have Z2230 := (m.upC 43 0 [42, 47, 11] (by decide))
  have Z2231 := (m.upC 43 0 [42, 35, 59] (by decide))
  have Z2232 := (m.upC 43 0 [42, 35, 11] (by decide))
  have Z2233 := (m.upC 43 0 [42, 59, 11] (by decide))
  have Z2236 := (m.upC 43 0 [41, 47, 11] (by decide))
  have Z2239 := (m.upC 43 0 [41, 59, 11] (by decide))
  have Z2241 := (m.upC 43 0 [47, 35, 11] (by decide))
  have Z2242 := (m.upC 43 0 [47, 59, 11] (by decide))
  have Z2243 := (m.upC 43 0 [35, 59, 11] (by decide))
  have Z2250 := (m.upC 43 1 [42, 41, 47] (by decide))
  have Z2252 := (m.upC 43 1 [42, 41, 59] (by decide))
  have Z2253 := (m.upC 43 1 [42, 41, 11] (by decide))
  have Z2254 := (m.upC 43 1 [42, 47, 35] (by decide))
  have Z2255 := (m.upC 43 1 [42, 47, 59] (by decide))
  have Z2257 := (m.upC 43 1 [42, 35, 59] (by decide))
  have Z2258 := (m.upC 43 1 [42, 35, 11] (by decide))
  have Z2262 := (m.upC 43 1 [41, 47, 11] (by decide))
  have Z2272 := (m.lowC 43 1 [42, 41, 47, 59, 11] (by decide))
  have Z2273 := (m.lowC 43 1 [42, 41, 35, 59, 11] (by decide))
  have Z2274 := (m.lowC 43 1 [42, 47, 35, 59, 11] (by decide))
  have Z2275 := (m.lowC 43 1 [41, 47, 35, 59, 11] (by decide))
  have Z2281 := (m.upC 44 0 [45, 40, 36] (by decide))
  have Z2285 := (m.upC 44 0 [45, 36, 12] (by decide))
  have Z2297 := (m.lowC 44 0 [45, 46, 40, 36, 60] (by decide))
  have Z2299 := (m.lowC 44 0 [45, 46, 40, 60, 12] (by decide))
  have Z2300 := (m.lowC 44 0 [45, 46, 36, 60, 12] (by decide))
  have Z2302 := (m.lowC 44 0 [46, 40, 36, 60, 12] (by decide))
  have Z2329 := (m.sepC 45 (by decide))
  have Z2330 := (m.upC 45 0 [44, 47, 41] (by decide))
  have Z2331 := (m.upC 45 0 [44, 47, 37] (by decide))
  have Z2332 := (m.upC 45 0 [44, 47, 61] (by decide))
  have Z2333 := (m.upC 45 0 [44, 47, 13] (by decide))
  have Z2337 := (m.upC 45 0 [44, 37, 61] (by decide))
  have Z2339 := (m.upC 45 0 [44, 61, 13] (by decide))
  have Z2343 := (m.upC 45 0 [47, 37, 61] (by decide))
  have Z2345 := (m.upC 45 0 [47, 61, 13] (by decide))
  have Z2348 := (m.upC 45 0 [41, 61, 13] (by decide))
  have Z2349 := (m.upC 45 0 [37, 61, 13] (by decide))
  have Z2354 := (m.lowC 45 0 [44, 41, 37, 61, 13] (by decide))
  have Z2367 := (m.upC 45 1 [47, 41, 61] (by decide))
  have Z2368 := (m.upC 45 1 [47, 41, 13] (by decide))
  have Z2369 := (m.upC 45 1 [47, 37, 61] (by decide))
  have Z2370 := (m.upC 45 1 [47, 37, 13] (by decide))
  have Z2371 := (m.upC 45 1 [47, 61, 13] (by decide))
  have Z2374 := (m.upC 45 1 [41, 61, 13] (by decide))
  have Z2375 := (m.upC 45 1 [37, 61, 13] (by decide))
  have Z2377 := (m.lowC 45 1 [44, 47, 41, 37, 13] (by decide))
  have Z2380 := (m.lowC 45 1 [44, 41, 37, 61, 13] (by decide))
  have Z2414 := (m.upC 46 1 [47, 42, 62] (by decide))
  have Z2416 := (m.upC 46 1 [47, 38, 62] (by decide))
  have Z2425 := (m.upC 46 1 [42, 38, 62] (by decide))
  have Z2430 := (m.lowC 46 1 [47, 44, 42, 38, 14] (by decide))
  have Z2435 := (m.sepC 47 (by decide))
  have Z2456 := (m.lowC 47 0 [46, 45, 43, 39, 63] (by decide))
  have Z2458 := (m.lowC 47 0 [46, 45, 43, 63, 15] (by decide))
  have Z2459 := (m.lowC 47 0 [46, 45, 39, 63, 15] (by decide))
  have Z2460 := (m.lowC 47 0 [46, 43, 39, 63, 15] (by decide))
  have Z2461 := (m.lowC 47 0 [45, 43, 39, 63, 15] (by decide))
  have Z2463 := (m.upC 47 1 [46, 45, 39] (by decide))
  have Z2465 := (m.upC 47 1 [46, 45, 15] (by decide))
  have Z2468 := (m.upC 47 1 [46, 43, 15] (by decide))
  have Z2470 := (m.upC 47 1 [46, 39, 15] (by decide))
  have Z2472 := (m.upC 47 1 [45, 43, 39] (by decide))
  have Z2474 := (m.upC 47 1 [45, 43, 15] (by decide))
  have Z2476 := (m.upC 47 1 [45, 39, 15] (by decide))
  have Z2479 := (m.upC 47 1 [43, 39, 15] (by decide))
  have Z2482 := (m.lowC 47 1 [46, 45, 43, 39, 63] (by decide))
  have Z2484 := (m.lowC 47 1 [46, 45, 43, 63, 15] (by decide))
  have Z2485 := (m.lowC 47 1 [46, 45, 39, 63, 15] (by decide))
  have Z2486 := (m.lowC 47 1 [46, 43, 39, 63, 15] (by decide))
  have Z2487 := (m.lowC 47 1 [45, 43, 39, 63, 15] (by decide))
  have Z2488 := (m.sepC 48 (by decide))
  have Z2499 := (m.upC 48 0 [50, 52, 56] (by decide))
  have Z2537 := (m.lowC 48 1 [49, 50, 52, 32, 16] (by decide))
  have Z2538 := (m.lowC 48 1 [49, 50, 56, 32, 16] (by decide))
  have Z2539 := (m.lowC 48 1 [49, 52, 56, 32, 16] (by decide))
  have Z2551 := (m.upC 49 0 [48, 33, 17] (by decide))
  have Z2557 := (m.upC 49 0 [51, 33, 17] (by decide))
  have Z2561 := (m.upC 49 0 [57, 33, 17] (by decide))
  have Z2577 := (m.upC 49 1 [48, 33, 17] (by decide))
  have Z2583 := (m.upC 49 1 [51, 33, 17] (by decide))
  have Z2586 := (m.upC 49 1 [53, 33, 17] (by decide))
  have Z2587 := (m.upC 49 1 [57, 33, 17] (by decide))
  have Z2594 := (m.sepC 50 (by decide))
  have Z2597 := (m.upC 50 0 [51, 48, 34] (by decide))
  have Z2615 := (m.lowC 50 0 [51, 48, 54, 58, 34] (by decide))
  have Z2616 := (m.lowC 50 0 [51, 48, 54, 58, 18] (by decide))
  have Z2619 := (m.lowC 50 0 [51, 54, 58, 34, 18] (by decide))
  have Z2620 := (m.lowC 50 0 [48, 54, 58, 34, 18] (by decide))
  have Z2628 := (m.upC 50 1 [51, 58, 34] (by decide))
  have Z2629 := (m.upC 50 1 [51, 58, 18] (by decide))
  have Z2630 := (m.upC 50 1 [51, 34, 18] (by decide))
  have Z2641 := (m.lowC 50 1 [51, 48, 54, 58, 34] (by decide))
  have Z2642 := (m.lowC 50 1 [51, 48, 54, 58, 18] (by decide))
  have Z2643 := (m.lowC 50 1 [51, 48, 54, 34, 18] (by decide))
  have Z2644 := (m.lowC 50 1 [51, 48, 58, 34, 18] (by decide))
  have Z2645 := (m.lowC 50 1 [51, 54, 58, 34, 18] (by decide))
  have Z2646 := (m.lowC 50 1 [48, 54, 58, 34, 18] (by decide))
  have Z2647 := (m.sepC 51 (by decide))
  have Z2652 := (m.upC 51 0 [50, 55, 59] (by decide))
  have Z2653 := (m.upC 51 0 [50, 55, 35] (by decide))
  have Z2654 := (m.upC 51 0 [50, 55, 19] (by decide))
  have Z2655 := (m.upC 51 0 [50, 59, 35] (by decide))
  have Z2656 := (m.upC 51 0 [50, 59, 19] (by decide))
  have Z2664 := (m.upC 51 0 [55, 59, 35] (by decide))
  have Z2665 := (m.upC 51 0 [55, 59, 19] (by decide))
  have Z2666 := (m.upC 51 0 [55, 35, 19] (by decide))
  have Z2678 := (m.upC 51 1 [50, 55, 59] (by decide))
  have Z2679 := (m.upC 51 1 [50, 55, 35] (by decide))
  have Z2695 := (m.lowC 51 1 [50, 49, 55, 59, 19] (by decide))
  have Z2696 := (m.lowC 51 1 [50, 49, 55, 35, 19] (by decide))
  have Z2697 := (m.lowC 51 1 [50, 49, 59, 35, 19] (by decide))
  have Z2699 := (m.lowC 51 1 [49, 55, 59, 35, 19] (by decide))
  have Z2700 := (m.sepC 52 (by decide))
  have Z2706 := (m.upC 52 0 [53, 48, 36] (by decide))
  have Z2721 := (m.lowC 52 0 [53, 54, 48, 60, 36] (by decide))
  have Z2722 := (m.lowC 52 0 [53, 54, 48, 60, 20] (by decide))
  have Z2724 := (m.lowC 52 0 [53, 54, 60, 36, 20] (by decide))
  have Z2726 := (m.lowC 52 0 [54, 48, 60, 36, 20] (by decide))
  have Z2744 := (m.upC 52 1 [48, 60, 20] (by decide))
  have Z2747 := (m.lowC 52 1 [53, 54, 48, 60, 36] (by decide))
  have Z2748 := (m.lowC 52 1 [53, 54, 48, 60, 20] (by decide))
  have Z2750 := (m.lowC 52 1 [53, 54, 60, 36, 20] (by decide))
  have Z2751 := (m.lowC 52 1 [53, 48, 60, 36, 20] (by decide))
  have Z2752 := (m.lowC 52 1 [54, 48, 60, 36, 20] (by decide))
  have Z2753 := (m.sepC 53 (by decide))
  have Z2755 := (m.upC 53 0 [52, 55, 61] (by decide))
  have Z2762 := (m.upC 53 0 [52, 61, 21] (by decide))
  have Z2767 := (m.upC 53 0 [55, 61, 37] (by decide))
  have Z2768 := (m.upC 53 0 [55, 61, 21] (by decide))
  have Z2781 := (m.upC 53 1 [52, 55, 61] (by decide))
  have Z2783 := (m.upC 53 1 [52, 55, 21] (by decide))
  have Z2788 := (m.upC 53 1 [52, 61, 21] (by decide))
  have Z2789 := (m.upC 53 1 [52, 37, 21] (by decide))
  have Z2793 := (m.upC 53 1 [55, 61, 37] (by decide))
  have Z2794 := (m.upC 53 1 [55, 61, 21] (by decide))
  have Z2795 := (m.upC 53 1 [55, 37, 21] (by decide))
  have Z2799 := (m.upC 53 1 [61, 37, 21] (by decide))
  have Z2800 := (m.lowC 53 1 [52, 55, 49, 61, 37] (by decide))
  have Z2801 := (m.lowC 53 1 [52, 55, 49, 61, 21] (by decide))
  have Z2802 := (m.lowC 53 1 [52, 55, 49, 37, 21] (by decide))
  have Z2804 := (m.lowC 53 1 [52, 49, 61, 37, 21] (by decide))
  have Z2805 := (m.lowC 53 1 [55, 49, 61, 37, 21] (by decide))
  have Z2834 := (m.upC 54 1 [55, 52, 62] (by decide))
  have Z2837 := (m.upC 54 1 [55, 50, 62] (by decide))
  have Z2840 := (m.upC 54 1 [55, 62, 38] (by decide))
  have Z2841 := (m.upC 54 1 [55, 62, 22] (by decide))
  have Z2843 := (m.upC 54 1 [52, 50, 62] (by decide))
  have Z2846 := (m.upC 54 1 [52, 62, 38] (by decide))
  have Z2847 := (m.upC 54 1 [52, 62, 22] (by decide))
  have Z2849 := (m.upC 54 1 [50, 62, 38] (by decide))
  have Z2850 := (m.upC 54 1 [50, 62, 22] (by decide))
  have Z2852 := (m.upC 54 1 [62, 38, 22] (by decide))
  have Z2859 := (m.sepC 55 (by decide))
  have Z2880 := (m.lowC 55 0 [54, 53, 51, 63, 39] (by decide))
  have Z2881 := (m.lowC 55 0 [54, 53, 51, 63, 23] (by decide))
  have Z2883 := (m.lowC 55 0 [54, 53, 63, 39, 23] (by decide))
  have Z2884 := (m.lowC 55 0 [54, 51, 63, 39, 23] (by decide))
  have Z2888 := (m.upC 55 1 [54, 53, 39] (by decide))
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
  have Z2965 := (m.sepC 57 (by decide))
  have Z2966 := (m.upC 57 0 [56, 59, 61] (by decide))
  have Z2968 := (m.upC 57 0 [56, 59, 41] (by decide))
  have Z2969 := (m.upC 57 0 [56, 59, 25] (by decide))
  have Z2971 := (m.upC 57 0 [56, 61, 41] (by decide))
  have Z2972 := (m.upC 57 0 [56, 61, 25] (by decide))
  have Z2977 := (m.upC 57 0 [59, 61, 41] (by decide))
  have Z2978 := (m.upC 57 0 [59, 61, 25] (by decide))
  have Z3007 := (m.upC 57 1 [59, 41, 25] (by decide))
  have Z3013 := (m.lowC 57 1 [56, 59, 61, 49, 25] (by decide))
  have Z3015 := (m.lowC 57 1 [56, 59, 49, 41, 25] (by decide))
  have Z3016 := (m.lowC 57 1 [56, 61, 49, 41, 25] (by decide))
  have Z3049 := (m.upC 58 1 [59, 62, 50] (by decide))
  have Z3050 := (m.upC 58 1 [59, 62, 42] (by decide))
  have Z3051 := (m.upC 58 1 [59, 62, 26] (by decide))
  have Z3061 := (m.upC 58 1 [62, 50, 42] (by decide))
  have Z3062 := (m.upC 58 1 [62, 50, 26] (by decide))
  have Z3063 := (m.upC 58 1 [62, 42, 26] (by decide))
  have Z3068 := (m.lowC 58 1 [59, 56, 50, 42, 26] (by decide))
  have Z3092 := (m.lowC 59 0 [58, 57, 63, 51, 43] (by decide))
  have Z3093 := (m.lowC 59 0 [58, 57, 63, 51, 27] (by decide))
  have Z3094 := (m.lowC 59 0 [58, 57, 63, 43, 27] (by decide))
  have Z3096 := (m.lowC 59 0 [58, 63, 51, 43, 27] (by decide))
  have Z3113 := (m.upC 59 1 [57, 43, 27] (by decide))
  have Z3117 := (m.upC 59 1 [51, 43, 27] (by decide))
  have Z3118 := (m.lowC 59 1 [58, 57, 63, 51, 43] (by decide))
  have Z3152 := (m.upC 60 1 [61, 62, 52] (by decide))
  have Z3154 := (m.upC 60 1 [61, 62, 28] (by decide))
  have Z3165 := (m.upC 60 1 [62, 52, 28] (by decide))
  have Z3177 := (m.sepC 61 (by decide))
  have Z3194 := (m.upC 61 0 [57, 53, 45] (by decide))
  have Z3198 := (m.lowC 61 0 [60, 63, 57, 53, 45] (by decide))
  have Z3199 := (m.lowC 61 0 [60, 63, 57, 53, 29] (by decide))
  have Z3200 := (m.lowC 61 0 [60, 63, 57, 45, 29] (by decide))
  have Z3201 := (m.lowC 61 0 [60, 63, 53, 45, 29] (by decide))
  have Z3220 := (m.upC 61 1 [57, 53, 45] (by decide))
  have Z3224 := (m.lowC 61 1 [60, 63, 57, 53, 45] (by decide))
  have Z3225 := (m.lowC 61 1 [60, 63, 57, 53, 29] (by decide))
  have Z3226 := (m.lowC 61 1 [60, 63, 57, 45, 29] (by decide))
  have Z3227 := (m.lowC 61 1 [60, 63, 53, 45, 29] (by decide))
  have Z3230 := (m.pinC 62 0 (by decide))
  have Z3231 := (m.pinC 62 1 (by decide))
  have Z3236 := (m.upC 62 0 [63, 30] (by decide))
  have Z3246 := (m.upC 62 0 [46, 30] (by decide))
  have Z3253 := (m.upC 62 1 [60, 58] (by decide))
  have Z3254 := (m.upC 62 1 [60, 54] (by decide))
  have Z3255 := (m.upC 62 1 [60, 46] (by decide))
  have Z3257 := (m.upC 62 1 [58, 54] (by decide))
  have Z3258 := (m.upC 62 1 [58, 46] (by decide))
  have Z3260 := (m.upC 62 1 [54, 46] (by decide))
  have Z3263 := (m.lowC 62 1 [63, 60, 58, 54, 46, 30] (by decide))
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
  have Z3342 := (m.bitC 2 1 (by decide))
  have Z3368 := (m.bitC 4 4 (by decide))
  have Z3380 := (m.bitC 5 5 (by decide))
  have Z3384 := (m.bitC 6 1 (by decide))
  have Z3385 := (m.bitC 6 2 (by decide))
  have Z3397 := (m.bitC 7 4 (by decide))
  have Z3399 := (m.bitC 7 5 (by decide))
  have Z3437 := (m.bitC 11 4 (by decide))
  have Z3439 := (m.bitC 11 5 (by decide))
  have Z3445 := (m.bitC 12 2 (by decide))
  have Z3446 := (m.bitC 12 3 (by decide))
  have Z3456 := (m.bitC 13 4 (by decide))
  have Z3458 := (m.bitC 13 5 (by decide))
  have Z3460 := (m.bitC 14 0 (by decide))
  have Z3462 := (m.bitC 14 1 (by decide))
  have Z3463 := (m.bitC 14 2 (by decide))
  have Z3464 := (m.bitC 14 3 (by decide))
  have Z3467 := (m.bitC 14 5 (by decide))
  have Z3488 := (m.bitC 17 0 (by decide))
  have Z3489 := (m.bitC 17 1 (by decide))
  have Z3491 := (m.bitC 17 2 (by decide))
  have Z3493 := (m.bitC 17 3 (by decide))
  have Z3495 := (m.bitC 17 4 (by decide))
  have Z3496 := (m.bitC 17 5 (by decide))
  have Z3517 := (m.bitC 20 0 (by decide))
  have Z3524 := (m.bitC 20 4 (by decide))
  have Z3525 := (m.bitC 20 5 (by decide))
  have Z3534 := (m.bitC 21 5 (by decide))
  have Z3546 := (m.bitC 23 1 (by decide))
  have Z3559 := (m.bitC 24 3 (by decide))
  have Z3560 := (m.bitC 24 4 (by decide))
  have Z3561 := (m.bitC 24 5 (by decide))
  have Z3570 := (m.bitC 25 5 (by decide))
  have Z3601 := (m.bitC 29 2 (by decide))
  have Z3602 := (m.bitC 29 3 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3619 := (m.bitC 31 5 (by decide))
  have Z3620 := (m.conC 11 (by decide))
  have Z3632 := (m.bitC 33 0 (by decide))
  have Z3635 := (m.bitC 33 2 (by decide))
  have Z3637 := (m.bitC 33 3 (by decide))
  have Z3639 := (m.bitC 33 4 (by decide))
  have Z3641 := (m.bitC 33 5 (by decide))
  have Z3652 := (m.bitC 35 0 (by decide))
  have Z3670 := (m.bitC 36 5 (by decide))
  have Z3675 := (m.bitC 37 3 (by decide))
  have Z3680 := (m.bitC 38 0 (by decide))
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
  have Z3738 := (m.bitC 44 3 (by decide))
  have Z3739 := (m.bitC 44 4 (by decide))
  have Z3741 := (m.bitC 44 5 (by decide))
  have Z3745 := (m.bitC 45 2 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3758 := (m.bitC 47 0 (by decide))
  have Z3759 := (m.bitC 47 1 (by decide))
  have Z3760 := (m.bitC 47 2 (by decide))
  have Z3761 := (m.bitC 47 3 (by decide))
  have Z3762 := (m.bitC 47 4 (by decide))
  have Z3763 := (m.conC 10 (by decide))
  have Z3784 := (m.bitC 50 0 (by decide))
  have Z3786 := (m.bitC 50 1 (by decide))
  have Z3787 := (m.bitC 50 2 (by decide))
  have Z3789 := (m.bitC 50 3 (by decide))
  have Z3791 := (m.bitC 50 4 (by decide))
  have Z3792 := (m.bitC 50 5 (by decide))
  have Z3801 := (m.bitC 52 0 (by decide))
  have Z3803 := (m.bitC 52 1 (by decide))
  have Z3805 := (m.bitC 52 2 (by decide))
  have Z3806 := (m.bitC 52 3 (by decide))
  have Z3808 := (m.bitC 52 4 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3826 := (m.bitC 55 0 (by decide))
  have Z3827 := (m.bitC 55 1 (by decide))
  have Z3828 := (m.bitC 55 2 (by decide))
  have Z3829 := (m.bitC 55 3 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3831 := (m.bitC 55 4 (by decide))
  have Z3833 := (m.bitC 56 0 (by decide))
  have Z3835 := (m.bitC 56 1 (by decide))
  have Z3837 := (m.bitC 56 2 (by decide))
  have Z3839 := (m.bitC 56 3 (by decide))
  have Z3840 := (m.bitC 56 4 (by decide))
  have Z3841 := (m.bitC 56 5 (by decide))
  have Z3854 := (m.conC 2 (by decide))
  have Z3858 := (m.bitC 59 0 (by decide))
  have Z3859 := (m.bitC 59 1 (by decide))
  have Z3860 := (m.bitC 59 2 (by decide))
  have Z3861 := (m.conC 8 (by decide))
  have Z3862 := (m.bitC 59 3 (by decide))
  have Z3863 := (m.bitC 59 4 (by decide))
  have Z3864 := (m.bitC 59 5 (by decide))
  have Z3866 := (m.conC 0 (by decide))
  have Z3868 := (m.conC 1 (by decide))
  have Z3873 := (m.bitC 61 0 (by decide))
  have Z3874 := (m.bitC 61 1 (by decide))
  have Z3875 := (m.conC 7 (by decide))
  have Z3876 := (m.bitC 61 2 (by decide))
  have Z3877 := (m.bitC 61 3 (by decide))
  have Z3878 := (m.bitC 61 4 (by decide))
  have Z3879 := (m.bitC 61 5 (by decide))
  have Z3881 := (m.conC 6 (by decide))
  have Z3893 := (m.unitC 1 0 (by decide))
  have Z3894 := (m.unitC 1 1 (by decide))
  have Z3897 := (m.pairC 7 0 14 0 (by decide))
  have Z3899 := (m.pairC 7 0 16 1 (by decide))
  have Z3900 := (m.pairC 7 0 22 0 (by decide))
  have Z3901 := (m.pairC 7 0 26 0 (by decide))
  have Z3903 := (m.pairC 7 0 31 0 (by decide))
  have Z3906 := (m.pairC 7 0 38 0 (by decide))
  have Z3908 := (m.pairC 7 0 44 0 (by decide))
  have Z3909 := (m.pairC 7 0 47 0 (by decide))
  have Z3911 := (m.pairC 7 0 49 1 (by decide))
  have Z3914 := (m.pairC 7 0 55 0 (by decide))
  have Z3916 := (m.pairC 7 0 59 0 (by decide))
  have Z3917 := (m.pairC 7 0 61 0 (by decide))
  have Z3918 := (m.pairC 11 0 13 0 (by decide))
  have Z3919 := (m.pairC 11 0 14 0 (by decide))
  have Z3921 := (m.pairC 11 0 16 1 (by decide))
  have Z3922 := (m.pairC 11 0 22 0 (by decide))
  have Z3923 := (m.pairC 11 0 26 0 (by decide))
  have Z3925 := (m.pairC 11 0 31 0 (by decide))
  have Z3928 := (m.pairC 11 0 38 0 (by decide))
  have Z3929 := (m.pairC 11 0 42 0 (by decide))
  have Z3930 := (m.pairC 11 0 44 0 (by decide))
  have Z3931 := (m.pairC 11 0 47 0 (by decide))
  have Z3933 := (m.pairC 11 0 49 1 (by decide))
  have Z3936 := (m.pairC 11 0 55 0 (by decide))
  have Z3938 := (m.pairC 11 0 59 0 (by decide))
  have Z3939 := (m.pairC 11 0 61 0 (by decide))
  have Z3940 := (m.pairC 13 0 14 0 (by decide))
  have Z3942 := (m.pairC 13 0 16 1 (by decide))
  have Z3943 := (m.pairC 13 0 22 0 (by decide))
  have Z3944 := (m.pairC 13 0 26 0 (by decide))
  have Z3946 := (m.pairC 13 0 31 0 (by decide))
  have Z3949 := (m.pairC 13 0 38 0 (by decide))
  have Z3951 := (m.pairC 13 0 44 0 (by decide))
  have Z3952 := (m.pairC 13 0 47 0 (by decide))
  have Z3954 := (m.pairC 13 0 49 1 (by decide))
  have Z3955 := (m.pairC 13 0 50 0 (by decide))
  have Z3957 := (m.pairC 13 0 55 0 (by decide))
  have Z3959 := (m.pairC 13 0 59 0 (by decide))
  have Z3960 := (m.pairC 13 0 61 0 (by decide))
  have Z3961 := (m.pairC 14 0 16 0 (by decide))
  have Z3962 := (m.pairC 14 0 16 1 (by decide))
  have Z3963 := (m.pairC 14 0 22 0 (by decide))
  have Z3964 := (m.pairC 14 0 26 0 (by decide))
  have Z3966 := (m.pairC 14 0 31 0 (by decide))
  have Z3967 := (m.pairC 14 0 32 0 (by decide))
  have Z3969 := (m.pairC 14 0 38 0 (by decide))
  have Z3970 := (m.pairC 14 0 42 0 (by decide))
  have Z3971 := (m.pairC 14 0 44 0 (by decide))
  have Z3972 := (m.pairC 14 0 47 0 (by decide))
  have Z3973 := (m.pairC 14 0 49 0 (by decide))
  have Z3974 := (m.pairC 14 0 49 1 (by decide))
  have Z3975 := (m.pairC 14 0 50 0 (by decide))
  have Z3976 := (m.pairC 14 0 52 0 (by decide))
  have Z3977 := (m.pairC 14 0 55 0 (by decide))
  have Z3979 := (m.pairC 14 0 59 0 (by decide))
  have Z3980 := (m.pairC 14 0 61 0 (by decide))
  have Z3981 := (m.pairC 16 0 22 0 (by decide))
  have Z3982 := (m.pairC 16 1 22 0 (by decide))
  have Z3983 := (m.pairC 16 0 26 0 (by decide))
  have Z3984 := (m.pairC 16 1 26 0 (by decide))
  have Z3987 := (m.pairC 16 0 31 0 (by decide))
  have Z3988 := (m.pairC 16 1 31 0 (by decide))
  have Z3994 := (m.pairC 16 1 38 0 (by decide))
  have Z3996 := (m.pairC 16 1 42 0 (by decide))
  have Z3998 := (m.pairC 16 1 44 0 (by decide))
  have Z4000 := (m.pairC 16 1 47 0 (by decide))
  have Z4004 := (m.pairC 16 1 49 1 (by decide))
  have Z4006 := (m.pairC 16 1 50 0 (by decide))
  have Z4008 := (m.pairC 16 1 52 0 (by decide))
  have Z4010 := (m.pairC 16 1 55 0 (by decide))
  have Z4013 := (m.pairC 16 0 59 0 (by decide))
  have Z4014 := (m.pairC 16 1 59 0 (by decide))
  have Z4015 := (m.pairC 16 0 61 0 (by decide))
  have Z4016 := (m.pairC 16 1 61 0 (by decide))
  have Z4017 := (m.pairC 22 0 26 0 (by decide))
  have Z4019 := (m.pairC 22 0 31 0 (by decide))
  have Z4020 := (m.pairC 22 0 32 0 (by decide))
  have Z4022 := (m.pairC 22 0 38 0 (by decide))
  have Z4023 := (m.pairC 22 0 42 0 (by decide))
  have Z4024 := (m.pairC 22 0 44 0 (by decide))
  have Z4025 := (m.pairC 22 0 47 0 (by decide))
  have Z4026 := (m.pairC 22 0 49 0 (by decide))
  have Z4027 := (m.pairC 22 0 49 1 (by decide))
  have Z4028 := (m.pairC 22 0 50 0 (by decide))
  have Z4029 := (m.pairC 22 0 52 0 (by decide))
  have Z4030 := (m.pairC 22 0 55 0 (by decide))
  have Z4032 := (m.pairC 22 0 59 0 (by decide))
  have Z4033 := (m.pairC 22 0 61 0 (by decide))
  have Z4035 := (m.pairC 26 0 31 0 (by decide))
  have Z4036 := (m.pairC 26 0 32 0 (by decide))
  have Z4038 := (m.pairC 26 0 38 0 (by decide))
  have Z4039 := (m.pairC 26 0 42 0 (by decide))
  have Z4040 := (m.pairC 26 0 44 0 (by decide))
  have Z4041 := (m.pairC 26 0 47 0 (by decide))
  have Z4042 := (m.pairC 26 0 49 0 (by decide))
  have Z4043 := (m.pairC 26 0 49 1 (by decide))
  have Z4044 := (m.pairC 26 0 50 0 (by decide))
  have Z4045 := (m.pairC 26 0 52 0 (by decide))
  have Z4046 := (m.pairC 26 0 55 0 (by decide))
  have Z4048 := (m.pairC 26 0 59 0 (by decide))
  have Z4049 := (m.pairC 26 0 61 0 (by decide))
  have Z4065 := (m.pairC 31 0 32 0 (by decide))
  have Z4067 := (m.pairC 31 0 38 0 (by decide))
  have Z4068 := (m.pairC 31 0 42 0 (by decide))
  have Z4069 := (m.pairC 31 0 44 0 (by decide))
  have Z4070 := (m.pairC 31 0 47 0 (by decide))
  have Z4071 := (m.pairC 31 0 49 0 (by decide))
  have Z4072 := (m.pairC 31 0 49 1 (by decide))
  have Z4073 := (m.pairC 31 0 50 0 (by decide))
  have Z4074 := (m.pairC 31 0 52 0 (by decide))
  have Z4075 := (m.pairC 31 0 55 0 (by decide))
  have Z4077 := (m.pairC 31 0 59 0 (by decide))
  have Z4078 := (m.pairC 31 0 61 0 (by decide))
  have Z4099 := (m.pairC 32 0 59 0 (by decide))
  have Z4101 := (m.pairC 32 0 61 0 (by decide))
  have Z4103 := (m.pairC 38 0 42 0 (by decide))
  have Z4104 := (m.pairC 38 0 44 0 (by decide))
  have Z4105 := (m.pairC 38 0 47 0 (by decide))
  have Z4107 := (m.pairC 38 0 49 1 (by decide))
  have Z4108 := (m.pairC 38 0 50 0 (by decide))
  have Z4110 := (m.pairC 38 0 55 0 (by decide))
  have Z4112 := (m.pairC 38 0 59 0 (by decide))
  have Z4113 := (m.pairC 38 0 61 0 (by decide))
  have Z4115 := (m.pairC 42 0 47 0 (by decide))
  have Z4118 := (m.pairC 42 0 50 0 (by decide))
  have Z4120 := (m.pairC 42 0 55 0 (by decide))
  have Z4122 := (m.pairC 42 0 59 0 (by decide))
  have Z4123 := (m.pairC 42 0 61 0 (by decide))
  have Z4124 := (m.pairC 44 0 47 0 (by decide))
  have Z4126 := (m.pairC 44 0 49 1 (by decide))
  have Z4127 := (m.pairC 44 0 50 0 (by decide))
  have Z4128 := (m.pairC 44 0 52 0 (by decide))
  have Z4129 := (m.pairC 44 0 55 0 (by decide))
  have Z4131 := (m.pairC 44 0 59 0 (by decide))
  have Z4132 := (m.pairC 44 0 61 0 (by decide))
  have Z4134 := (m.pairC 47 0 49 1 (by decide))
  have Z4135 := (m.pairC 47 0 50 0 (by decide))
  have Z4136 := (m.pairC 47 0 52 0 (by decide))
  have Z4137 := (m.pairC 47 0 55 0 (by decide))
  have Z4139 := (m.pairC 47 0 59 0 (by decide))
  have Z4140 := (m.pairC 47 0 61 0 (by decide))
  have Z4142 := (m.pairC 49 1 50 0 (by decide))
  have Z4144 := (m.pairC 49 1 52 0 (by decide))
  have Z4146 := (m.pairC 49 1 55 0 (by decide))
  have Z4150 := (m.pairC 49 1 59 0 (by decide))
  have Z4152 := (m.pairC 49 1 61 0 (by decide))
  have Z4153 := (m.pairC 50 0 52 0 (by decide))
  have Z4154 := (m.pairC 50 0 55 0 (by decide))
  have Z4156 := (m.pairC 50 0 59 0 (by decide))
  have Z4157 := (m.pairC 50 0 61 0 (by decide))
  have Z4158 := (m.pairC 52 0 55 0 (by decide))
  have Z4160 := (m.pairC 52 0 59 0 (by decide))
  have Z4161 := (m.pairC 52 0 61 0 (by decide))
  have Z4163 := (m.pairC 55 0 59 0 (by decide))
  have Z4164 := (m.pairC 55 0 61 0 (by decide))
  have Z4167 := (m.pairC 59 0 61 0 (by decide))
  intro h31 h55 h57 h59 h61 h79 h92 h93 h94 h95 h97 h109 h128
  have u31 := posOk (f:=f) (i:=31) ((cell (p:=z) (x:=30) (s:=0) (by decide) (by decide)).mpr h31)
  have u55 := negOk (f:=f) (i:=55) (fun eq => h55 ((cell (p:=z) (x:=54) (s:=0) (by decide) (by decide)).mp eq))
  have u57 := posOk (f:=f) (i:=57) ((cell (p:=z) (x:=56) (s:=0) (by decide) (by decide)).mpr h57)
  have u59 := negOk (f:=f) (i:=59) (fun eq => h59 ((cell (p:=z) (x:=58) (s:=0) (by decide) (by decide)).mp eq))
  have u61 := negOk (f:=f) (i:=61) (fun eq => h61 ((cell (p:=z) (x:=60) (s:=0) (by decide) (by decide)).mp eq))
  have u79 := negOk (f:=f) (i:=79) (fun eq => h79 ((cell (p:=z) (x:=14) (s:=1) (by decide) (by decide)).mp eq))
  have u92 := posOk (f:=f) (i:=92) ((cell (p:=z) (x:=27) (s:=1) (by decide) (by decide)).mpr h92)
  have u93 := posOk (f:=f) (i:=93) ((cell (p:=z) (x:=28) (s:=1) (by decide) (by decide)).mpr h93)
  have u94 := negOk (f:=f) (i:=94) (fun eq => h94 ((cell (p:=z) (x:=29) (s:=1) (by decide) (by decide)).mp eq))
  have u95 := negOk (f:=f) (i:=95) (fun eq => h95 ((cell (p:=z) (x:=30) (s:=1) (by decide) (by decide)).mp eq))
  have u97 := negOk (f:=f) (i:=97) (fun eq => h97 ((cell (p:=z) (x:=32) (s:=1) (by decide) (by decide)).mp eq))
  have u109 := negOk (f:=f) (i:=109) (fun eq => h109 ((cell (p:=z) (x:=44) (s:=1) (by decide) (by decide)).mp eq))
  have u128 := negOk (f:=f) (i:=128) (fun eq => h128 ((cell (p:=z) (x:=63) (s:=1) (by decide) (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u18 := Z883
  have u82 := Z884
  have u28 := (R u92 Z1394 92)
  have u29 := (R u93 Z1447 93)
  have u34 := Z1712
  have u98 := Z1713
  have u121 := (R u57 Z2912 57)
  have u63 := Z3230
  have u127 := Z3231
  have u64 := (R u63 (R u31 Z3236 31) 63)
  have u47 := (R u63 (R u31 Z3246 31) 63)
  have u2 := Z3893
  have u66 := Z3894
  have good : Claims4 f s1779136 := ⟨⟨⟨⟨⟨(R u1 Z9 1),Z1161,(R (R Z2300 u47 47) u61 61),Z3684⟩,⟨Z342,(R u92 Z1433 92),Z2628,(R Z3897 u79 79)⟩,⟨(R u92 Z597 92),(R u98 Z1840 98),Z2859,(R Z3998 u109 109)⟩,⟨(R u18 (R u1 Z838 1) 18),Z2052,(R u127 Z3260 127),(R Z4124 u109 109)⟩⟩,⟨⟨(R u65 Z127 65),Z1202,Z2369,Z3758⟩,⟨Z402,Z1519,Z2665,Z3923⟩,⟨Z677,(R (R Z1903 u97 97) u109 109),(R (R (R u57 Z2934 57) u59 59) u61 61),Z4025⟩,⟨Z948,(R u34 Z2131 34),Z3368,Z4150⟩⟩,⟨⟨Z218,(R u93 Z1262 93),(R Z2461 u64 64),Z3808⟩,⟨Z471,(R u98 Z1735 98),Z2748,(R Z3951 u109 109)⟩,⟨Z777,Z1958,(R u127 Z3050 127),Z4044⟩,⟨(R u82 Z1008 82),Z2218,Z3467,(R u82 Z1008 82)⟩⟩,⟨⟨(R Z296 u66 66),(R u92 Z1371 92),(R Z2537 u97 97),Z3859⟩,⟨Z547,Z1791,Z2799,(R Z3972 u79 79)⟩,⟨Z793,Z2018,Z3177,Z4078⟩,⟨(R u18 Z1087 18),Z2250,Z3601,(R u18 Z1087 18)⟩⟩⟩,⟨⟨⟨(R u65 Z26 65),Z1174,Z2331,Z3719⟩,⟨Z356,(R u92 Z1444 92),Z2642,Z3903⟩,⟨Z622,Z1854,(R (R Z2884 u55 55) u64 64),Z4008⟩,⟨(R u82 (R u65 Z866 65) 82),Z2060,Z3319,(R Z4129 u109 109)⟩⟩,⟨⟨Z139,Z1212,Z2375,Z3762⟩,⟨(R u1 Z414 1),(R u63 (R u31 Z1562 31) 63),Z2695,(R Z3930 u109 109)⟩,⟨Z697,(R u34 Z1916 34),(R u57 Z2966 57),Z4029⟩,⟨Z960,(R u98 Z2154 98),Z3397,Z4156⟩⟩,⟨⟨(R u65 Z232 65),Z1288,Z2470,Z3828⟩,⟨Z513,(R u98 (R (R Z1745 u66 66) u97 97) 98),Z2753,Z3957⟩,⟨Z781,(R (R Z1983 u47 47) u55 55),(R u127 Z3063 127),Z4049⟩,⟨Z1023,Z2222,Z3493,Z1023⟩⟩,⟨⟨Z307,Z1381,(R u34 (R u18 Z2557 18) 34),Z3863⟩,⟨(R Z559 u79 79),(R Z1796 u97 97),Z2804,(R Z3976 u79 79)⟩,⟨Z797,Z2027,(R (R Z3200 u61 61) u64 64),(R Z4104 u109 109)⟩,⟨(R u82 Z1109 82),Z2255,Z3620,(R u82 Z1109 82)⟩⟩⟩,⟨⟨⟨(R (R (R u65 Z34 65) u66 66) u97 97),(R Z1180 u95 95),Z2339,Z3733⟩,⟨Z369,(R u93 Z1492 93),Z2646,Z3911⟩,⟨Z633,Z1867,Z2901,Z4015⟩,⟨(R u82 Z903 82),(R u57 Z2070 57),Z3327,Z4135⟩⟩,⟨⟨Z174,Z1217,(R u127 Z2416 127),Z3787⟩,⟨(R u65 Z443 65),(R u63 (R u31 Z1573 31) 63),Z2700,Z3938⟩,⟨(R Z720 u94 94),(R u98 Z1936 98),(R u57 Z2972 57),Z4035⟩,⟨Z966,Z2170,Z3445,Z4161⟩⟩,⟨⟨(R u65 Z239 65),(R u92 (R u82 Z1316 82) 92),Z2479,Z3833⟩,⟨Z520,Z1754,Z2768,(R Z3962 u79 79)⟩,⟨Z785,Z1991,(R (R (R Z3094 u28 28) u59 59) u64 64),(R Z4069 u109 109)⟩,⟨(R u93 Z1058 93),Z2231,Z3524,(R u93 Z1058 93)⟩⟩,⟨⟨Z315,(R u92 Z1424 92),(R u98 (R u82 Z2586 82) 98),Z3873⟩,⟨Z565,(R u34 Z1813 34),(R u127 Z2840 127),Z3981⟩,⟨Z820,Z2039,(R (R Z3225 u94 94) u128 128),Z4110⟩,⟨Z1129,Z2272,Z3639,Z1129⟩⟩⟩,⟨⟨⟨(R u65 Z115 65),Z1191,Z2349,Z3739⟩,⟨Z381,(R (R (R u93 Z1496 93) u94 94) u95 95),Z2654,Z3918⟩,⟨(R u93 Z652 93),Z1894,(R Z2909 u128 128),Z4020⟩,⟨(R u82 Z912 82),(R (R (R Z2115 u97 97) u109 109) u121 121),Z3337,Z4140⟩⟩,⟨⟨Z194,Z1225,(R (R Z2456 u47 47) u64 64),Z3801⟩,⟨(R u65 Z450 65),(R (R (R Z1656 u94 94) u95 95) u128 128),(R (R Z2724 u55 55) u61 61),Z3943⟩,⟨(R u31 Z736 31),(R u98 Z1944 98),(R Z3013 u121 121),(R Z4040 u109 109)⟩,⟨(R u82 Z997 82),(R (R Z2196 u47 47) u59 59),Z3460,(R u82 Z997 82)⟩⟩,⟨⟨Z262,Z1341,(R Z2486 u128 128),Z3840⟩,⟨Z530,Z1777,Z2789,(R Z3967 u79 79)⟩,⟨Z789,Z2008,(R Z3118 u128 128),Z4073⟩,⟨Z1072,Z2239,Z3559,Z1072⟩⟩,⟨⟨Z329,(R u92 Z1428 92),(R (R Z2615 u55 55) u59 59),Z3877⟩,⟨(R Z586 u28 28),(R u98 Z1828 98),(R u127 Z2847 127),Z3987⟩,⟨(R Z824 u79 79),Z2045,(R u127 Z3254 127),Z4118⟩,⟨(R u31 Z1146 31),Z2281,Z3675,(R u31 Z1146 31)⟩⟩⟩⟩,⟨⟨⟨⟨(R (R u1 Z18 1) u2 2),Z1167,(R (R Z2302 u47 47) u61 61),Z3686⟩,⟨Z345,(R u92 Z1437 92),Z2629,Z3899⟩,⟨(R u92 Z610 92),(R u98 Z1841 98),(R (R Z2880 u55 55) u64 64),Z4000⟩,⟨(R u82 (R u65 Z859 65) 82),Z2054,(R (R u127 (R Z3263 u95 95) 127) u128 128),(R Z4126 u109 109)⟩⟩,⟨⟨(R u65 Z128 65),Z1203,Z2370,Z3759⟩,⟨Z403,Z1520,Z2666,Z3925⟩,⟨Z690,Z1905,(R (R (R u57 Z2935 57) u59 59) u61 61),Z4026⟩,⟨Z949,(R u98 Z2145 98),Z3380,Z4152⟩⟩,⟨⟨(R u65 Z221 65),(R u93 Z1267 93),Z2463,Z3823⟩,⟨Z472,(R u98 Z1736 98),Z2750,Z3952⟩,⟨Z778,(R (R Z1979 u47 47) u55 55),(R u127 Z3051 127),Z4045⟩,⟨(R u82 Z1009 82),Z2219,Z3488,(R u82 Z1009 82)⟩⟩,⟨⟨(R Z298 u66 66),(R u92 Z1375 92),(R (R Z2538 u97 97) u121 121),Z3860⟩,⟨Z548,Z1792,Z2800,(R Z3973 u79 79)⟩,⟨Z794,Z2019,Z3194,Z4099⟩,⟨Z1100,Z2252,Z3602,Z1100⟩⟩⟩,⟨⟨⟨(R u65 Z28 65),(R Z1176 u95 95),Z2332,Z3721⟩,⟨Z357,(R u92 Z1446 92),Z2643,Z3906⟩,⟨Z625,Z1855,Z2888,Z4010⟩,⟨(R u18 (R Z900 u2 2) 18),Z2064,Z3321,(R Z4131 u109 109)⟩⟩,⟨⟨Z146,Z1213,(R Z2377 u109 109),Z3763⟩,⟨(R u1 Z417 1),(R u63 (R u31 Z1563 31) 63),Z2696,Z3931⟩,⟨Z699,(R u34 Z1918 34),(R u57 Z2968 57),Z4030⟩,⟨Z961,(R u98 Z2157 98),Z3399,Z4157⟩⟩,⟨⟨(R u65 Z233 65),(R u18 Z1297 18),Z2472,Z3829⟩,⟨Z517,Z1746,Z2755,Z3959⟩,⟨Z782,(R (R Z1984 u47 47) u55 55),(R Z3068 u121 121),Z4065⟩,⟨(R Z1044 u29 29),Z2223,Z3495,(R Z1044 u29 29)⟩⟩,⟨⟨Z308,(R Z1393 u95 95),(R u34 (R u18 Z2561 18) 34),Z3864⟩,⟨(R Z560 u79 79),(R Z1798 u97 97),Z2805,(R Z3977 u79 79)⟩,⟨Z815,Z2028,(R (R Z3201 u61 61) u64 64),Z4105⟩,⟨(R u82 Z1114 82),Z2257,Z3632,(R u82 Z1114 82)⟩⟩⟩,⟨⟨⟨Z88,(R Z1181 u95 95),Z2343,Z3735⟩,⟨Z374,(R u93 Z1493 93),Z2647,Z3914⟩,⟨(R Z639 u29 29),Z1868,Z2904,Z4016⟩,⟨(R u82 Z906 82),(R u57 Z2076 57),Z3328,Z4136⟩⟩,⟨⟨(R Z188 u66 66),Z1218,(R u127 Z2425 127),Z3789⟩,⟨(R u65 Z446 65),Z1606,Z2706,Z3939⟩,⟨(R Z721 u94 94),(R u98 Z1937 98),Z2977,Z4036⟩,⟨Z967,(R (R Z2191 u47 47) u59 59),Z3446,Z4163⟩⟩,⟨⟨Z244,(R u82 Z1323 82),(R Z2482 u128 128),Z3835⟩,⟨Z521,Z1763,Z2781,(R Z3963 u79 79)⟩,⟨Z786,Z2005,(R (R (R Z3096 u28 28) u59 59) u64 64),Z4070⟩,⟨(R u93 Z1063 93),Z2232,Z3525,(R u93 Z1063 93)⟩⟩,⟨⟨Z320,(R u92 Z1425 92),(R u98 (R u82 Z2587 82) 98),Z3874⟩,⟨Z567,Z1824,(R u127 Z2841 127),Z3982⟩,⟨Z821,Z2040,(R (R Z3226 u94 94) u128 128),Z4112⟩,⟨(R u31 Z1131 31),Z2273,Z3641,(R u31 Z1131 31)⟩⟩⟩,⟨⟨⟨(R u65 Z117 65),Z1192,Z2354,Z3741⟩,⟨Z383,(R (R (R u93 Z1497 93) u94 94) u95 95),Z2655,(R Z3919 u79 79)⟩,⟨(R (R Z666 u79 79) u109 109),(R (R Z1899 u97 97) u109 109),(R Z2910 u128 128),Z4022⟩,⟨(R u82 (R Z916 u66 66) 82),Z2117,Z3339,Z4142⟩⟩,⟨⟨(R u1 Z199 1),Z1226,(R (R Z2458 u47 47) u64 64),Z3803⟩,⟨(R u65 Z452 65),(R u34 (R u1 Z1666 1) 34),(R (R Z2726 u55 55) u61 61),Z3944⟩,⟨(R u31 Z738 31),(R u98 Z1948 98),(R Z3015 u121 121),Z4041⟩,⟨(R u92 (R u82 Z998 82) 92),Z2204,Z3462,(R u92 (R u82 Z998 82) 92)⟩⟩,⟨⟨(R Z273 u2 2),(R u31 Z1353 31),(R Z2487 u128 128),Z3841⟩,⟨Z531,Z1780,Z2793,(R Z3969 u79 79)⟩,⟨Z790,Z2009,(R u127 Z3152 127),Z4074⟩,⟨Z1076,Z2241,Z3560,Z1076⟩⟩,⟨⟨Z332,(R u92 Z1429 92),(R (R Z2616 u55 55) u59 59),Z3878⟩,⟨(R Z588 u28 28),(R u98 Z1836 98),(R u127 Z2849 127),Z3988⟩,⟨(R Z825 u79 79),Z2046,(R u127 Z3255 127),Z4120⟩,⟨Z1156,Z2285,Z3680,Z1156⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z24 65),Z1168,Z2329,Z3716⟩,⟨(R Z348 u79 79),(R u92 Z1438 92),Z2630,Z3900⟩,⟨(R u92 Z611 92),Z1850,(R (R Z2881 u55 55) u64 64),Z4004⟩,⟨(R u82 (R u65 Z862 65) 82),Z2056,Z3317,(R Z4127 u109 109)⟩⟩,⟨⟨(R u65 Z129 65),Z1210,Z2371,Z3760⟩,⟨Z405,(R Z1521 u29 29),Z2678,Z3928⟩,⟨Z694,(R u34 Z1911 34),(R (R (R u57 Z2938 57) u59 59) u61 61),Z4027⟩,⟨Z950,(R u98 Z2148 98),Z3384,Z4153⟩⟩,⟨⟨(R u65 Z225 65),(R u93 Z1273 93),Z2465,Z3826⟩,⟨(R Z509 u66 66),(R u98 Z1739 98),Z2751,Z3954⟩,⟨Z779,(R Z1980 u47 47),(R u127 Z3061 127),Z4046⟩,⟨(R u92 (R u82 Z1010 82) 92),Z2220,Z3489,(R u92 (R u82 Z1010 82) 92)⟩⟩,⟨⟨(R Z299 u66 66),(R u92 Z1376 92),(R (R Z2539 u97 97) u121 121),Z3861⟩,⟨Z554,(R Z1794 u97 97),Z2801,(R Z3974 u79 79)⟩,⟨Z795,Z2020,(R (R Z3198 u61 61) u64 64),Z4101⟩,⟨(R u82 Z1103 82),Z2253,Z3613,(R u82 Z1103 82)⟩⟩⟩,⟨⟨⟨(R u65 Z29 65),(R Z1177 u95 95),Z2333,Z3722⟩,⟨Z365,(R u93 Z1490 93),Z2644,(R Z3908 u109 109)⟩,⟨Z627,Z1860,Z2897,Z4013⟩,⟨(R u82 Z901 82),Z2065,Z3323,(R Z4132 u109 109)⟩⟩,⟨⟨Z158,Z1215,(R Z2380 u109 109),Z3784⟩,⟨(R u1 Z426 1),(R u63 (R u31 Z1571 31) 63),Z2697,Z3933⟩,⟨Z701,Z1929,(R u57 Z2969 57),Z4032⟩,⟨Z962,(R u98 Z2160 98),Z3437,Z4158⟩⟩,⟨⟨(R u65 Z237 65),(R u18 Z1306 18),Z2474,Z3830⟩,⟨Z518,Z1751,Z2762,Z3960⟩,⟨Z783,Z1988,(R (R Z3092 u59 59) u64 64),Z4067⟩,⟨(R u93 Z1051 93),Z2229,Z3496,(R u93 Z1051 93)⟩⟩,⟨⟨Z309,(R u92 Z1421 92),(R u98 (R u82 Z2577 82) 98),Z3866⟩,⟨(R Z561 u79 79),(R u34 Z1800 34),(R u127 Z2834 127),(R Z3979 u79 79)⟩,⟨Z817,Z2030,Z3220,Z4107⟩,⟨(R u82 Z1115 82),Z2258,Z3635,(R u82 Z1115 82)⟩⟩⟩,⟨⟨⟨(R u1 Z101 1),Z1182,Z2345,Z3737⟩,⟨Z375,(R (R (R u93 Z1494 93) u94 94) u95 95),Z2652,Z3916⟩,⟨(R Z644 u29 29),Z1872,(R Z2906 u128 128),Z4017⟩,⟨(R u82 Z907 82),Z2077,Z3333,Z4137⟩⟩,⟨⟨(R Z191 u66 66),Z1222,(R (R Z2430 u79 79) u109 109),Z3791⟩,⟨(R u65 Z447 65),(R (R Z1632 u28 28) u64 64),(R (R Z2721 u55 55) u61 61),(R Z3940 u79 79)⟩,⟨(R Z722 u94 94),(R u98 Z1942 98),Z2978,Z4038⟩,⟨(R u18 Z971 18),(R (R Z2193 u47 47) u59 59),Z3456,Z4164⟩⟩,⟨⟨Z249,(R u92 (R u82 Z1328 82) 92),(R Z2484 u128 128),Z3837⟩,⟨Z522,Z1764,Z2783,(R Z3964 u79 79)⟩,⟨Z787,Z2006,(R u92 Z3113 92),Z4071⟩,⟨(R u93 Z1064 93),Z2233,Z3534,(R u93 Z1064 93)⟩⟩,⟨⟨Z323,(R u92 Z1426 92),Z2594,Z3875⟩,⟨Z569,(R u98 Z1826 98),(R u127 Z2843 127),Z3983⟩,⟨Z822,Z2042,(R (R Z3227 u94 94) u128 128),Z4113⟩,⟨(R u31 Z1134 31),Z2274,Z3652,(R u31 Z1134 31)⟩⟩⟩,⟨⟨⟨(R u65 Z125 65),Z1198,Z2367,Z3745⟩,⟨Z388,(R (R u93 Z1499 93) u95 95),Z2656,Z3921⟩,⟨Z671,(R (R Z1900 u97 97) u109 109),(R Z2911 u128 128),Z4023⟩,⟨Z917,(R u34 Z2122 34),Z3341,Z4144⟩⟩,⟨⟨(R u1 Z212 1),Z1235,(R (R Z2459 u47 47) u64 64),Z3805⟩,⟨Z455,(R u34 (R u1 Z1668 1) 34),Z2744,Z3946⟩,⟨(R u31 Z741 31),(R u98 Z1949 98),(R Z3016 u121 121),Z4042⟩,⟨(R u82 Z1000 82),Z2206,Z3463,(R u82 Z1000 82)⟩⟩,⟨⟨Z287,(R u92 Z1369 92),Z2488,Z3854⟩,⟨Z541,Z1789,Z2794,(R Z3970 u79 79)⟩,⟨Z791,Z2010,(R u127 (R u93 Z3154 93) 127),Z4075⟩,⟨(R u18 Z1077 18),Z2242,Z3561,(R u18 Z1077 18)⟩⟩,⟨⟨Z333,(R u92 Z1430 92),(R (R Z2619 u55 55) u59 59),Z3879⟩,⟨(R Z590 u28 28),(R u98 Z1837 98),(R u127 Z2850 127),Z3994⟩,⟨(R Z828 u79 79),Z2047,(R u127 Z3257 127),Z4122⟩,⟨Z1158,(R (R Z2297 u47 47) u61 61),Z3682,Z1158⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),Z1171,Z2330,Z3718⟩,⟨Z353,(R u92 Z1439 92),Z2641,Z3901⟩,⟨Z618,Z1852,(R (R Z2883 u55 55) u64 64),Z4006⟩,⟨(R u82 (R u65 Z864 65) 82),Z2057,Z3318,(R Z4128 u109 109)⟩⟩,⟨⟨(R u65 Z130 65),Z1211,Z2374,Z3761⟩,⟨Z406,(R u63 (R u31 Z1560 31) 63),Z2679,Z3929⟩,⟨Z695,(R u34 Z1912 34),Z2965,Z4028⟩,⟨Z952,(R u98 Z2151 98),Z3385,Z4154⟩⟩,⟨⟨(R u65 Z231 65),(R Z1285 u121 121),Z2468,Z3827⟩,⟨Z512,(R u98 Z1740 98),Z2752,Z3955⟩,⟨Z780,(R (R Z1982 u47 47) u55 55),(R u127 Z3062 127),Z4048⟩,⟨(R u92 (R u82 Z1011 82) 92),Z2221,Z3491,(R u92 (R u82 Z1011 82) 92)⟩⟩,⟨⟨Z300,(R u92 Z1377 92),(R u34 (R u18 Z2551 18) 34),Z3862⟩,⟨Z558,(R Z1795 u97 97),Z2802,(R Z3975 u79 79)⟩,⟨Z796,Z2021,(R (R Z3199 u61 61) u64 64),Z4103⟩,⟨(R u82 Z1108 82),Z2254,Z3619,(R u82 Z1108 82)⟩⟩⟩,⟨⟨⟨(R u65 Z31 65),(R Z1179 u95 95),Z2337,Z3724⟩,⟨Z366,(R u93 Z1491 93),Z2645,Z3909⟩,⟨Z631,Z1866,Z2898,Z4014⟩,⟨(R u82 Z902 82),(R u57 Z2067 57),Z3325,Z4134⟩⟩,⟨⟨Z159,Z1216,(R u127 Z2414 127),Z3786⟩,⟨(R u65 Z440 65),(R u63 (R u31 Z1572 31) 63),Z2699,Z3936⟩,⟨(R Z718 u94 94),(R u98 Z1932 98),(R u57 Z2971 57),Z4033⟩,⟨Z963,(R u98 Z2161 98),Z3439,Z4160⟩⟩,⟨⟨(R u65 Z238 65),(R Z1311 u28 28),Z2476,Z3831⟩,⟨Z519,Z1752,Z2767,(R Z3961 u79 79)⟩,⟨Z784,Z1990,(R (R (R Z3093 u28 28) u59 59) u64 64),Z4068⟩,⟨(R u93 Z1057 93),Z2230,Z3517,(R u93 Z1057 93)⟩⟩,⟨⟨Z310,(R u92 Z1423 92),(R u98 (R u82 Z2583 82) 98),Z3868⟩,⟨(R Z563 u79 79),(R u34 Z1802 34),(R u127 Z2837 127),(R Z3980 u79 79)⟩,⟨Z819,Z2031,(R Z3224 u128 128),Z4108⟩,⟨(R Z1126 u94 94),Z2262,Z3637,(R Z1126 u94 94)⟩⟩⟩,⟨⟨⟨Z113,Z1189,Z2348,Z3738⟩,⟨Z378,(R (R (R u93 Z1495 93) u94 94) u95 95),Z2653,Z3917⟩,⟨(R u93 Z650 93),Z1874,(R Z2907 u128 128),Z4019⟩,⟨(R u82 Z910 82),(R u57 Z2083 57),Z3335,Z4139⟩⟩,⟨⟨(R Z193 u66 66),Z1223,Z2435,Z3792⟩,⟨(R u65 Z449 65),(R u92 Z1649 92),(R (R Z2722 u55 55) u61 61),Z3942⟩,⟨(R Z723 u94 94),(R u98 Z1943 98),Z3007,Z4039⟩,⟨(R u18 Z983 18),(R (R Z2195 u47 47) u59 59),Z3458,Z4167⟩⟩,⟨⟨Z261,(R u92 (R u82 Z1329 82) 92),(R Z2485 u128 128),Z3839⟩,⟨Z525,Z1765,Z2788,(R Z3966 u79 79)⟩,⟨Z788,Z2007,(R u92 Z3117 92),Z4072⟩,⟨(R u93 Z1069 93),Z2236,Z3546,(R u93 Z1069 93)⟩⟩,⟨⟨Z326,(R u92 Z1427 92),Z2597,Z3876⟩,⟨Z580,(R u98 Z1827 98),(R u127 Z2846 127),Z3984⟩,⟨Z823,Z2043,(R u127 Z3253 127),Z4115⟩,⟨(R u31 Z1137 31),Z2275,Z3670,(R u31 Z1137 31)⟩⟩⟩,⟨⟨⟨(R u65 Z126 65),Z1201,Z2368,Z3756⟩,⟨Z395,Z1516,Z2664,Z3922⟩,⟨Z676,(R Z1901 u97 97),(R (R (R u57 Z2933 57) u59 59) u61 61),(R Z4024 u109 109)⟩,⟨Z925,(R u34 Z2126 34),Z3342,Z4146⟩⟩,⟨⟨(R u1 Z213 1),(R Z1256 u29 29),(R (R Z2460 u47 47) u64 64),Z3806⟩,⟨Z460,(R u34 (R Z1729 u2 2) 34),Z2747,Z3949⟩,⟨(R Z746 u47 47),(R u98 Z1950 98),(R u127 Z3049 127),Z4043⟩,⟨(R u92 (R u82 Z1007 82) 92),Z2217,Z3464,(R u92 (R u82 Z1007 82) 92)⟩⟩,⟨⟨(R Z295 u66 66),(R u92 Z1370 92),(R u57 Z2499 57),Z3858⟩,⟨Z546,Z1790,Z2795,(R (R Z3971 u79 79) u109 109)⟩,⟨Z792,Z2011,(R u127 (R u93 Z3165 93) 127),Z4077⟩,⟨(R u18 Z1082 18),Z2243,Z3570,(R u18 Z1082 18)⟩⟩,⟨⟨Z336,(R u92 Z1432 92),(R (R Z2620 u55 55) u59 59),Z3881⟩,⟨(R Z591 u28 28),(R u98 Z1839 98),(R u127 Z2852 127),Z3996⟩,⟨(R u18 (R u1 Z836 1) 18),Z2051,(R u127 Z3258 127),Z4123⟩,⟨Z1159,(R (R Z2299 u47 47) u61 61),Z3683,Z1159⟩⟩⟩⟩⟩
  have baseGood := init4 good
  have checked0 : Good4 f bank0 := spliceBase (depth:=6) (n:=217) (p:=prog0) (a:=delta0) baseGood baseGood ready0
  have checked1 : Good4 f bank1 := spliceBase (depth:=6) (n:=217) (p:=prog1) (a:=delta1) baseGood checked0 ready1
  exact refute (finish_target 6 217 checked1 prog2 ready2)
