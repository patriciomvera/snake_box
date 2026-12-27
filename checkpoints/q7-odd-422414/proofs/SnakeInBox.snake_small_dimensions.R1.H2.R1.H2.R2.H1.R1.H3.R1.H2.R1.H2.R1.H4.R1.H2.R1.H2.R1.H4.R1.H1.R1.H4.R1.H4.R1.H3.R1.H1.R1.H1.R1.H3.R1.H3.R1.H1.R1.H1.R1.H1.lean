import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H1_R1_H4_R1_H4_R1_H3_R1_H1_R1_H1_R1_H3_R1_H3_R1_H1_R1_H1_R1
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
private def s2563730 : Store4 := (node (node (node (node (node (lf 1161964990027153414) (lf 9002857885867424759956) (lf 68725987057693) (lf 15369207836)) (node (lf 84023517546404981246148614) (lf 4228309023) (lf 1908841) (lf 117660227125306)) (node (lf 53328528777233) (lf 14027432077) (lf 133605831098546) (lf 128657893703776)) (node (lf 15772115115) (lf 16443416787) (lf 3293509) (lf 15772115115))) (node (node (lf 1400987) (lf 1515577) (lf 6510338079) (lf 1875998)) (node (lf 7969822190145161576596) (lf 125358554317000) (lf 59380809351242) (lf 15435874368)) (node (lf 811043) (lf 114363102478478) (lf 7986798679) (lf 133056342933606)) (node (lf 279249018239107086) (lf 4353854988144777674774) (lf 3187075) (lf 279249018239107086))) (node (node (lf 43433863667727) (lf 279256166205571098) (lf 15101272273) (lf 100067235512366)) (node (lf 103914386186389) (lf 14564270279) (lf 68727060930605) (lf 117661569302606)) (node (lf 127005875364007) (lf 114912858284177) (lf 68727262249020) (lf 127005875364007)) (node (lf 97318524526737) (lf 53332287234073) (lf 131951059927056) (lf 97318524526737))) (node (node (lf 1812127763) (lf 68723839311917) (lf 1908965) (lf 12214337590)) (node (lf 3468267126628559273998) (lf 13893214411) (lf 16175177905) (lf 131955757547606)) (node (lf 15637881001) (lf 102158438002440724053245970) (lf 3293463) (lf 15637881001)) (node (lf 133603213631667) (lf 121510733439179) (lf 126454038577176) (lf 133603213631667)))) (node (node (node (lf 92919001391241) (lf 65424633258023) (lf 121510733455517) (lf 133051376877596)) (node (lf 14362787991) (lf 292768064666533920) (lf 66527500755017) (lf 126456320278586)) (node (lf 53330676293657) (lf 8707854109071898132620) (lf 68727329415221) (lf 15033401440)) (node (lf 11879686315) (lf 14564368533) (lf 3342667) (lf 11879686315))) (node (node (lf 10537279629) (lf 35737953542169) (lf 6376054863) (lf 16241279006)) (node (lf 32437673631771) (lf 98530627489893313900199942) (lf 130307900334283) (lf 983104)) (node (lf 1876137) (lf 53331750412365) (lf 66528440393833) (lf 133056611369066)) (node (lf 96768768688270) (lf 119311441649815) (lf 9663922192) (lf 96768768688270))) (node (node (lf 13892968591) (lf 103366643826858) (lf 106993846205060452603936802) (lf 113261375242286)) (node (lf 121508719730829) (lf 15638077641) (lf 1080994218402152652) (lf 126457662455886)) (node (lf 126456052433063) (lf 132506252353741) (lf 974911) (lf 126456052433063)) (node (lf 132503030849681) (lf 123709622509769) (lf 85772107743256) (lf 132503030849681))) (node (node (lf 116560313385109) (lf 103916332548268) (lf 65427989127207) (lf 119858981978166)) (node (lf 18144022470673) (lf 14698537163) (lf 16174948529) (lf 123159932829786)) (node (lf 58827831877675) (lf 133605361377491) (lf 3227941) (lf 58827831877675)) (node (lf 1482805) (lf 120960977617050) (lf 10201530392) (lf 1482805)))) (node (node (node (lf 109962438312073) (lf 101717107957927) (lf 1008927827197329612) (lf 12214255646)) (node (lf 119307280507029) (lf 614467) (lf 108807751456828358694338600) (lf 12483231802)) (node (lf 123705863938193) (lf 423382350740144142) (lf 134705476960436) (lf 16108003440)) (node (lf 15906250925) (lf 9003002018649834406036) (lf 3309923) (lf 15906250925))) (node (node (lf 95118293082253) (lf 94300641405253634983526424) (lf 436900847076180048) (lf 12214255651)) (node (lf 50031738740763) (lf 127008023109831) (lf 129758144512170) (lf 14630469699)) (node (lf 125356406571176) (lf 62127843434513) (lf 66528440295481) (lf 16107110512)) (node (lf 35737416622125) (lf 118761685827734) (lf 9664200720) (lf 35737416622125))) (node (node (lf 114908697043081) (lf 1548349) (lf 128658297356515) (lf 15369355310)) (node (lf 8117414157133615939724) (lf 15638012041) (lf 1974385) (lf 13825409102)) (node (lf 11879653543) (lf 123709085524113) (lf 1966304) (lf 11879653543)) (node (lf 1080961229026295952) (lf 123709622395033) (lf 102264782405656) (lf 1080961229026295952))) (node (node (lf 17044108140551) (lf 4362592315) (lf 531481387455791142) (lf 128655075131446)) (node (lf 35736342749209) (lf 1679437) (lf 531488535422451762) (lf 128657491050586)) (node (lf 102816082665643) (lf 133055538446547) (lf 3244331) (lf 102816082665643)) (node (lf 12148170901) (lf 53332555817045) (lf 100066027552796) (lf 12148170901)))) (node (node (node (lf 1663117) (lf 101167352135846) (lf 1008927826794610844) (lf 13825064990)) (node (lf 119309428007061) (lf 1679561) (lf 1049465172316979368) (lf 14362001472)) (node (lf 123156108083344) (lf 114912858267791) (lf 8121147447) (lf 1876088)) (node (lf 1433647) (lf 52232641470487) (lf 3285391) (lf 1433647))) (node (node (lf 25840603766799) (lf 101716906541208) (lf 123709890961617) (lf 15033172003)) (node (lf 120409073885339) (lf 1646665) (lf 68727060930667) (lf 16107044931)) (node (lf 88858040197222780681601030) (lf 132505178595533) (lf 545000433883349048) (lf 1015928)) (node (lf 62125695688721) (lf 53332287348761) (lf 119856431841296) (lf 62125695688721))) (node (node (lf 7674638247921714299016) (lf 68723839311931) (lf 860261) (lf 133052584837166)) (node (lf 52229017165839) (lf 12175256455500821782594) (lf 62129655382064) (lf 14362124374)) (node (lf 12416589993) (lf 8855378520966094717072) (lf 3293443) (lf 12416589993)) (node (lf 92487031301390908245950482) (lf 423388948615282762) (lf 117657945423896) (lf 92487031301390908245950482))) (node (node (lf 30238650327059) (lf 4228341815) (lf 127558852821190) (lf 12214829110)) (node (lf 53330676293663) (lf 14832738507) (lf 133605898215603) (lf 14630748250)) (node (lf 15772000427) (lf 7852466261) (lf 3350935) (lf 15772000427)) (node (lf 16443187381) (lf 68725718605909) (lf 113260167282716) (lf 16443187381))))) (node (node (node (node (lf 1543626759) (lf 1499191) (lf 123709890978005) (lf 126454307012636)) (node (lf 118209782161559) (lf 4228243487) (lf 66528037642343) (lf 119859250413626)) (node (lf 53330676293661) (lf 15906611405) (lf 2007157) (lf 131956428636256)) (node (lf 1053944579064430763) (lf 14295916693) (lf 3342661) (lf 1053944579064430763))) (node (node (lf 1663131) (lf 35737953558553) (lf 6376087639) (lf 15435874334)) (node (lf 7969822190145161576584) (lf 1630279) (lf 59380809351210) (lf 15704342592)) (node (lf 10773348927599370633250) (lf 114363102445710) (lf 7986798647) (lf 15436021862)) (node (lf 97318524477583) (lf 4353854987594686316566) (lf 3219847) (lf 97318524477583))) (node (node (lf 11745239183) (lf 279255615845777434) (lf 1013430876934635680) (lf 102266258800686)) (node (lf 121508719730843) (lf 15638012103) (lf 132507057873101) (lf 119860592590926)) (node (lf 100067236446375) (lf 132506252353743) (lf 68727262117948) (lf 100067236446375)) (node (lf 132503030849709) (lf 66526963769369) (lf 133050571571216) (lf 132503030849709))) (node (node (lf 3422740499) (lf 68723839311901) (lf 1941733) (lf 12214362166)) (node (lf 3468267126078467915790) (lf 129207314784459) (lf 132507057660081) (lf 133055269191766)) (node (lf 15637749897) (lf 120410953392339) (lf 3293467) (lf 15637749897)) (node (lf 102266796671155) (lf 121510733439131) (lf 128653061865496) (lf 102266796671155)))) (node (node (node (lf 110511187435657) (lf 4353710855362368127014) (lf 121510733389981) (lf 10469965852)) (node (lf 1253401) (lf 292768064666468384) (lf 66528037642313) (lf 128655343566906)) (node (lf 53330676293649) (lf 1695823) (lf 68727597867093) (lf 15435874405)) (node (lf 12684992683) (lf 16443482325) (lf 3342675) (lf 12684992683))) (node (node (lf 11611021453) (lf 66524816023605) (lf 6376054815) (lf 983070)) (node (lf 50029859676187) (lf 118211393167559) (lf 130307900334251) (lf 1015872)) (node (lf 1482925) (lf 53331750412361) (lf 66528440393817) (lf 15704457322)) (node (lf 96768768655502) (lf 118211661586583) (lf 95667175669776) (lf 96768768655502))) (node (node (lf 79724190736521) (lf 103366643826842) (lf 106994141352965631956762658) (lf 117659421818926)) (node (lf 6936696433977169445004) (lf 14027399305) (lf 1080994218402152620) (lf 128656685744206)) (node (lf 1384489) (lf 123709085556881) (lf 778303) (lf 1384489)) (node (lf 132503030833297) (lf 123709622509721) (lf 10200793112) (lf 132503030833297))) (node (node (lf 116560313417877) (lf 103916332548252) (lf 531481937547378758) (lf 123157516910646)) (node (lf 35736342749213) (lf 15772278987) (lf 1085497268139327664) (lf 14630559834)) (node (lf 58827831894059) (lf 119861130461395) (lf 3309861) (lf 58827831894059)) (node (lf 4094107701) (lf 120960977551514) (lf 10201563160) (lf 4094107701)))) (node (node (node (lf 1171597) (lf 101717107957911) (lf 1008927827197329564) (lf 12482723870)) (node (lf 101715094462601) (lf 680003) (lf 132506789404873) (lf 12483264570)) (node (lf 123705863905425) (lf 423382350740111374) (lf 8121147507) (lf 16241279077)) (node (lf 15906349229) (lf 1761367) (lf 3342691) (lf 15906349229))) (node (node (lf 112710479126669) (lf 101717107974297) (lf 436900847076180000) (lf 13825064995)) (node (lf 10404369013426366930962) (lf 117661570236615) (lf 129758144315562) (lf 15033172035)) (node (lf 1368103) (lf 62128917192777) (lf 66528440164409) (lf 16107143280)) (node (lf 35737416622121) (lf 118211594469526) (lf 9664225296) (lf 35737416622121))) (node (node (lf 114910844559497) (lf 35738222026805) (lf 133056343867619) (lf 126455514972206)) (node (lf 8117414155484147122316) (lf 8560262142083443769480) (lf 62129722695729) (lf 13825441870)) (node (lf 12416524455) (lf 132505178546321) (lf 3162371) (lf 12416524455)) (node (lf 1080961228892078224) (lf 1008925627771322520) (lf 10201071640) (lf 1080961228892078224))) (node (node (lf 30238650343447) (lf 4362592311) (lf 128108608643271) (lf 131953610063926)) (node (lf 53328528793625) (lf 6241787981) (lf 531488535422320690) (lf 131956025983066)) (node (lf 11745468587) (lf 1744981) (lf 3326251) (lf 11745468587)) (node (lf 16443154611) (lf 53332555817037) (lf 102265050841116) (lf 16443154611)))) (node (node (node (lf 1269903) (lf 101167352135830) (lf 6510338139) (lf 14362001438)) (node (lf 119309428007049) (lf 1745097) (lf 1080992018976014504) (lf 14630469696)) (node (lf 319523) (lf 113813078204559) (lf 7986896999) (lf 1876092)) (node (lf 279249568330498086) (lf 65426781003799) (lf 3252619) (lf 279249568330498086))) (node (node (lf 43432789811215) (lf 1531963) (lf 15101305049) (lf 15435874339)) (node (lf 14698373275) (lf 7047094345) (lf 62129722712141) (lf 16241279043)) (node (lf 100617059377319) (lf 114912858316945) (lf 545000433883217976) (lf 100617059377319)) (node (lf 62126769446957) (lf 66526426882073) (lf 123154966773776) (lf 62126769446957))) (node (node (lf 7674638256168252850316) (lf 68723570860085) (lf 893029) (lf 11677925422)) (node (lf 34636696870935) (lf 12175328513094859710530) (lf 62129386946608) (lf 15369683030)) (node (lf 11879653513) (lf 8855446076609772716176) (lf 3326211) (lf 11879653513)) (node (lf 102816619602099) (lf 423388948615282714) (lf 119856968712216) (lf 102816619602099))) (node (node (lf 47830836371475) (lf 4228341807) (lf 127558852821158) (lf 12482773050)) (node (lf 18143888220177) (lf 15906480331) (lf 134156727894226) (lf 15033213024)) (node (lf 12550791339) (lf 7852499029) (lf 3178821) (lf 12550791339)) (node (lf 12685058197) (lf 68725718605853) (lf 117658213859356) (lf 12685058197))))) (node (node (node (node (lf 4764917767) (lf 65424767508519) (lf 123709890977997) (lf 128653330300956)) (node (lf 12215058583) (lf 35738356260921) (lf 62129454243913) (lf 123157785346106)) (node (lf 35736342700049) (lf 14832738445) (lf 68727597867123) (lf 133055940280416)) (node (lf 1417261) (lf 14832836821) (lf 3342663) (lf 1417261))) (node (node (lf 1663147) (lf 66524816023607) (lf 6376087631) (lf 15704342558)) (node (lf 7969822190145161560200) (lf 56630151028807) (lf 59380809154602) (lf 16107044928)) (node (lf 1417385) (lf 113813011087502) (lf 7986667575) (lf 15436054630)) (node (lf 792729753094504590) (lf 119311441748167) (lf 83572547584016) (lf 792729753094504590))) (node (node (lf 13892722831) (lf 103916399648923) (lf 1859683) (lf 11677466670)) (node (lf 121508719763613) (lf 13490512009) (lf 132507057873069) (lf 123159127523406)) (node (lf 126455515512999) (lf 123709085573265) (lf 68726725247036) (lf 126455515512999)) (node (lf 97318524493969) (lf 123709622509781) (lf 9664659472) (lf 97318524493969))) (node (node (lf 99516339658901) (lf 103916399665309) (lf 2007269) (lf 113261912113206)) (node (lf 1318945) (lf 14698520779) (lf 16175145137) (lf 14362280022)) (node (lf 8560118009301034123400) (lf 133605092925651) (lf 3178789) (lf 8560118009301034123400)) (node (lf 133053122248883) (lf 120960977617098) (lf 131951596797976) (lf 133053122248883)))) (node (node (node (lf 110512261243017) (lf 4353710855362368126998) (lf 123709890928797) (lf 10469998620)) (node (lf 84122774184073) (lf 292768064398032928) (lf 66528037642281) (lf 131953878499386)) (node (lf 88521223381137) (lf 52232238784583) (lf 68727597867061) (lf 15436914790)) (node (lf 15906218155) (lf 14832803989) (lf 3318163) (lf 15906218155))) (node (node (lf 13758505101) (lf 66524816023593) (lf 6375989279) (lf 1015838)) (node (lf 50031738724379) (lf 127007486189767) (lf 130307900137643) (lf 13825065027)) (node (lf 1876141) (lf 62128917192783) (lf 66528440393785) (lf 15704490090)) (node (lf 96218677297294) (lf 118761685926086) (lf 100065222246416) (lf 96218677297294))) (node (node (lf 97316511015049) (lf 103366643761306) (lf 106994141370980030466244642) (lf 119858445107246)) (node (lf 8117288054694580748428) (lf 15638143177) (lf 1067481769849749676) (lf 131955220676686)) (node (lf 7046766631) (lf 132505178579089) (lf 7919616062) (lf 7046766631)) (node (lf 132503030800529) (lf 119311441666201) (lf 95667712540696) (lf 132503030800529))) (node (node (lf 1237015) (lf 103916332482716) (lf 531481937547378726) (lf 15369420854)) (node (lf 53328528793629) (lf 15772377291) (lf 1990771) (lf 15369715802)) (node (lf 10994736874783114616866) (lf 133055269994707) (lf 3326245) (lf 10994736874783114616866)) (node (lf 12416622771) (lf 120410617757850) (lf 10469228572) (lf 12416622771)))) (node (node (node (lf 1269901) (lf 101717107859607) (lf 1008927827197264028) (lf 524318)) (node (lf 119307280507017) (lf 811075) (lf 132506789404841) (lf 548928)) (node (lf 123156108116120) (lf 423381800648753166) (lf 8121147495) (lf 16242221170)) (node (lf 15906218125) (lf 65426915254343) (lf 3211625) (lf 15906218125))) (node (node (lf 918828892453732493) (lf 101717107875993) (lf 436900847076114464) (lf 14362001443)) (node (lf 12550643867) (lf 126457663258823) (lf 129207784521898) (lf 15435874371)) (node (lf 56628540203047) (lf 62128917192721) (lf 66528305946681) (lf 16241328242)) (node (lf 35737416622097) (lf 1777753) (lf 113259361976336) (lf 35737416622097))) (node (node (lf 6493974569610265067656) (lf 35738222026797) (lf 133056612303075) (lf 128654538260526)) (node (lf 8117414157133615890572) (lf 1663051) (lf 62129655578704) (lf 119861129461846)) (node (lf 11342766217) (lf 132506252353681) (lf 3187075) (lf 11342766217)) (node (lf 1466419) (lf 1794139) (lf 10201096216) (lf 1466419))) (node (node (lf 47830836387863) (lf 4362592303) (lf 128108608413863) (lf 133053121708086)) (node (lf 35736342749201) (lf 7315628109) (lf 531487984525656114) (lf 133055537627226)) (node (lf 129204361732267) (lf 6241820755) (lf 3309875) (lf 129204361732267)) (node (lf 12685090997) (lf 68725987057755) (lf 10469507100) (lf 12685090997)))) (node (node (node (lf 1400975) (lf 101167352037526) (lf 6510338135) (lf 14630469662)) (node (lf 6789122479188201341064) (lf 1745101) (lf 1925227) (lf 15033172032)) (node (lf 352291) (lf 114363102478534) (lf 7986896983) (lf 128658296356966)) (node (lf 279249568330498062) (lf 4353854988144777773126) (lf 3277175) (lf 279249568330498062))) (node (node (lf 43433863553039) (lf 279256166205636650) (lf 15101305041) (lf 16241279011)) (node (lf 119859250954395) (lf 7047159881) (lf 68726792478765) (lf 983107)) (node (lf 127005338443943) (lf 123709085573321) (lf 545000433077911608) (lf 127005338443943)) (node (lf 62126769446953) (lf 53332287332377) (lf 126453501706256) (lf 62126769446953))) (node (node (lf 7674638256168252850312) (lf 68723570860061) (lf 958565) (lf 11677958190)) (node (lf 3468267126628559306774) (lf 120410416455883) (lf 16175177961) (lf 126458199326806)) (node (lf 15637815465) (lf 1728595) (lf 3350935) (lf 15637815465)) (node (lf 133602945179827) (lf 423388948615217178) (lf 123155503644696) (lf 133602945179827))) (node (node (lf 30238650327047) (lf 4228341791) (lf 127558852591782) (lf 12482797626)) (node (lf 35736342732825) (lf 14832771277) (lf 134156727894194) (lf 15369764960)) (node (lf 129205167055019) (lf 14564368595) (lf 3195205) (lf 129205167055019)) (node (lf 16443220149) (lf 68725987057749) (lf 119857237147676) (lf 16443220149))))) (node (node (node (node (lf 4765048839) (lf 65424767508503) (lf 123709890977949) (lf 131951865233436)) (node (lf 14362542231) (lf 292768064666533936) (lf 62129454243881) (lf 15369453626)) (node (lf 53328528744465) (lf 15906480269) (lf 68727329415253) (lf 15033368672)) (node (lf 4094009387) (lf 16443449557) (lf 3162443) (lf 4094009387))) (node (node (lf 909820593553129612) (lf 66524279136281) (lf 6376087583) (lf 16107044894)) (node (lf 1269787) (lf 56630687948871) (lf 58830449360938) (lf 16241279040)) (node (lf 1482921) (lf 1712209) (lf 113038991888536552793096246) (lf 131957099724906)) (node (lf 96768768688294) (lf 119311441748119) (lf 85771570872336) (lf 96768768688294))) (node (node (lf 113811198713999) (lf 846779546229620890) (lf 63229100089443) (lf 11677491246)) (node (lf 121508719730837) (lf 14564335817) (lf 132507057627309) (lf 15369617486)) (node (lf 126456052383911) (lf 132505178595473) (lf 974943) (lf 126456052383911)) (node (lf 132503030849705) (lf 119311441764505) (lf 9664692240) (lf 132503030849705))) (node (node (lf 117108525703317) (lf 103916399599773) (lf 1892455) (lf 117659958689846)) (node (lf 18144022470681) (lf 129207314800843) (lf 132506789224625) (lf 14362312790)) (node (lf 1400875) (lf 133605361361107) (lf 3195173) (lf 1400875)) (node (lf 133053390684339) (lf 990912328639266970) (lf 133051108442136) (lf 133053390684339)))) (node (node (node (lf 109962438246537) (lf 4353710855362368028694) (lf 123709890863261) (lf 11677319198)) (node (lf 101715094462613) (lf 581699) (lf 62129453998121) (lf 133053390143546)) (node (lf 123705863938201) (lf 423382350740144198) (lf 134706483601589) (lf 15705350250)) (node (lf 12685025453) (lf 16443416725) (lf 3162467) (lf 12685025453))) (node (node (lf 13758603405) (lf 66524816023577) (lf 1843297) (lf 11677319203)) (node (lf 32437673615379) (lf 127008023060679) (lf 129758144512202) (lf 14362001475)) (node (lf 1876149) (lf 53331750412305) (lf 66528440295513) (lf 133057014022256)) (node (lf 1450033) (lf 118761685926038) (lf 102264245534736) (lf 1450033))) (node (node (lf 114908697059465) (lf 102816283967642) (lf 133606435250403) (lf 123156980039726)) (node (lf 8117414157133615939732) (lf 14564270217) (lf 1080994217999302828) (lf 133054732320846)) (node (lf 7046897705) (lf 132506252353737) (lf 1974497) (lf 7046897705)) (node (lf 1080961229026328744) (lf 123709622493337) (lf 100065759117336) (lf 1080961229026328744))) (node (node (lf 17044108140563) (lf 103915929829532) (lf 531481937547149350) (lf 126456051843126)) (node (lf 18144022437905) (lf 1053962173398221003) (lf 531488535422451794) (lf 126458467762266)) (node (lf 10994736881380184383522) (lf 133055538430163) (lf 3162407) (lf 10994736881380184383522)) (node (lf 12685058227) (lf 1810525) (lf 95667980976156) (lf 12685058227)))) (node (node (node (lf 1400973) (lf 100617327796375) (lf 995415378645057692) (lf 548894)) (node (lf 119307280490633) (lf 11953940565911115726914) (lf 8855486620552901755048) (lf 13825065024)) (node (lf 123156108116112) (lf 114912858300615) (lf 8121147479) (lf 983141)) (node (lf 8707709976289488486540) (lf 65426915254295) (lf 3342697) (lf 8707709976289488486540))) (node (node (lf 1171471) (lf 101717040857256) (lf 436900846807679008) (lf 14630469667)) (node (lf 14698127515) (lf 126458200129735) (lf 1941613) (lf 15704342595)) (node (lf 56628540137479) (lf 123709085573325) (lf 545000433883349080) (lf 16241361010)) (node (lf 62126769446959) (lf 66526963769431) (lf 117657408552976) (lf 62126769446959))) (node (node (lf 7674566190327676371080) (lf 35738222026781) (lf 827491) (lf 131953073193006)) (node (lf 52229017165851) (lf 58829979639883) (lf 62129655578672) (lf 123159664394326)) (node (lf 15637749927) (lf 8265082710607389065360) (lf 3260675) (lf 15637749927)) (node (lf 63225878470707) (lf 51133398278171) (lf 113259898847256) (lf 63225878470707))) (node (node (lf 47832447000599) (lf 4362592287) (lf 127008828350631) (lf 12214796342)) (node (lf 53328528793617) (lf 14027432139) (lf 134706483716275) (lf 14630715482)) (node (lf 12550774955) (lf 6241853525) (lf 3211577) (lf 12550774955)) (node (lf 12416622741) (lf 53332555816989) (lf 10469531676) (lf 12416622741)))) (node (node (node (lf 1663119) (lf 100617260679318) (lf 6510338127) (lf 15033171998)) (node (lf 7969714099905612644488) (lf 1876181) (lf 59930564976683) (lf 1876032)) (node (lf 417827) (lf 936862535504150670) (lf 7986896951) (lf 131956831289446)) (node (lf 279249568330465294) (lf 4353854988144777773078) (lf 3309943) (lf 279249568330465294))) (node (node (lf 43432789794823) (lf 279256166205636634) (lf 15101304993) (lf 983075)) (node (lf 121506840682651) (lf 14027399367) (lf 68727060930637) (lf 1015875)) (node (lf 127005875314855) (lf 132505178595529) (lf 68727262249052) (lf 127005875314855)) (node (lf 62126769446929) (lf 66526963769417) (lf 128652524994576) (lf 62126769446929))) (node (node (lf 7674638256168252833928) (lf 68723839311925) (lf 1876195) (lf 102266795671606)) (node (lf 3468267126628559306766) (lf 129206509478091) (lf 16175177937) (lf 128657222615126)) (node (lf 12416524425) (lf 63228026216531) (lf 3277079) (lf 12416524425)) (node (lf 133603213615283) (lf 423388398255423514) (lf 15369175064) (lf 133603213615283))) (node (node (lf 47832447049751) (lf 4228309039) (lf 127008761233574) (lf 113262180548666)) (node (lf 35736342732817) (lf 15906513101) (lf 134156727763122) (lf 126458870415456)) (node (lf 15772016811) (lf 14832804051) (lf 3260741) (lf 15772016811)) (node (lf 16443154581) (lf 68725987057741) (lf 123155772080156) (lf 16443154581))))))
set_option maxRecDepth 65536 in
private def prog0 : Prog := (q (q (q (q (q (q (q (q (q (q (w 0x193a39dc3690759 0x191239ec5bb0372 0x16c239fc1b9037e 0x1cfe39f85ab036e) (w 0x1d06196841f061d 0xc823a1c2c70541 0x11aa3a2c325057e 0x1cfc26d47478a2a)) (q (w 0x1d2e0da828c8e93 0x3e413b80b101b9 0x1bdc31586910836 0x1d3e00e83208e9b) (w 0x1d46023833b0641 0xa323a9c0a70495 0x89429c4755837e 0x1d6605886848eaf))) (q (q (w 0xa823adc44f08f1 0x145429b475d879a 0x9cc32045378906 0x8bc146475f84ea) (w 0x1d8e13b80e08ec3 0x1d9631383350b51 0xf923b3c1530435 0x8bc29c476985ce)) (q (w 0x1db6110821a8ed7 0xf923b7c1570935 0xbdc3a1477186d2 0xa823bac3230ee7) (w 0x7c191477785c2 0xcec1a082a08ef3 0x1df618482a08ef7 0x1dfe1928745056d)))) (q (q (q (w 0x86a3c0c17d0359 0x6dc146478383c2 0x198414086148f0b 0x9c4139865e8f0f) (w 0x145428b86dc8f13 0x1c8c29086e48f17 0x2c406f478b8f16 0x192a3c7c0f90f1b)) (q (w 0x19da3c8c65b0a2e 0x199a3c9c5170a4a 0x1e563c986e50a32 0x11400981d1032d) (w 0xc920e8c01d0092 0x74409847758eea 0x145428c866e83a3 0x19dc29187228f2f))) (q (q (w 0x4fc33947978f2e 0x6c1f547998e3e 0xba43cec3250f37 0x11f40b082188f3f) (w 0x120c3a447a1827e 0x106c210861c8e93 0x1ba4213861e8f47 0x5ac0ce47a38f46)) (q (w 0x3e407a85ba8f4b 0x9d413886428f4f 0x1eae1a283228f53 0xd941d7838709f5) (w 0x1ebe12c82868f5b 0x66a3d8c1f90a21 0x1ed613d87b3836e 0x96e286825b0a81))))) (q (q (q (q (w 0x1ede15f82c70761 0x14f23dcc48308dd 0x7c259453d8906 0x9443a947bb8352) (w 0x3cc03980e08ea7 0x7b40f147bd8502 0x1f0612c82888f7f 0xa2a3e1c14108f5)) (q (w 0x9c414547c584ee 0x1f26211861c8f8f 0x1f2e05a80b70d05 0x15b414b855d0b05) (w 0x1f3e19e82a08f9b 0x1f3a3e8c2b10639 0xf1c3ae47cf880a 0x1f4e19b82a08ebb))) (q (q (w 0x1b9a3eac69f0d2e 0x1b023ebc62d0856 0x1a623ecc6190856 0x186a3edc6150856) (w 0x1f643eec42d0852 0x1f7e0ea823e8fb3 0x1f8637385170e71 0x1f8e36885190cc9)) (q (w 0x1f96138827d0c29 0x1f9e30885250c35 0x1b923f4c1730351 0x1fae34c8667044a) (w 0x19da3f6c141043d 0x1fbe3358667076e 0x48c2bb85a30acd 0x1b5c28b87068acf)))) (q (q (q (w 0x1fc636d81308aef 0x4c23f9c57b052d 0x145c34847f58e36 0x145c31547f78d02) (w 0xf2c3ca47f98c36 0x1ff628c862a8ff7 0x15742b647ff8c22 0x1240d6455d8246)) (q (w 0x200600d81ac8adb 0x5c412682490422 0x201617483ea9007 0x187a403c2730c21) (w 0x13f2404c42b083a 0x203622f880b88ca 0x922407c3ab0649 0x204e12588118042))) (q (q (w 0x191240ac17d034d 0x5f4259481784fe 0x1aa428986a69033 0x198428c86a89037) (w 0x19ac28c8706903b 0x1a6428e86a6903f 0x208e22784b09043 0xc8a412c44f0a01)) (q (w 0x31c03548278562 0x192a414c1fb071a 0xc72415c60f0856 0x1b6a416c323003e) (w 0x190a36dc6210856 0x184a417c60f04fa 0x20c6417828304f6 0x20ce324842d0c1d)))))) (q (q (q (q (q (w 0x1b523e4c7c90c35 0x1f263e4842b084e 0x11f241ac2e907c9 0x5040d648378282) (w 0xc8415b80251073 0x183241dc0490646 0x1a9241ec25904ae 0x20fe2a786a90906)) (q (w 0x21062f782630cb9 0x210e30a82750c1d 0x210c13b82830c89 0x18ac21386f69087) (w 0x18ac21686d0908b 0x18ac21586e4908f 0x1c5c2b382309093 0x1b5c210861a8463))) (q (q (w 0x108431145679012 0x111c31248098dfe 0x111c380484b8c52 0x213642584210e0a) (w 0x1bf20f8c1f100d5 0x13ea427c6210842 0x6a2428c45f08ca 0x67a429c04902f6)) (q (w 0x131c27548558506 0x146c37148578672 0x2a430148598a42 0xd6a42dc6890c46) (w 0xc8c19282c705ee 0x192c1db865a90bb 0x1c241fd86e890bf 0x64c25948618bfe)))) (q (q (q (w 0xbfc26748638316 0xa741ad486588c6 0x98c14448678536 0x9740b5824090d3) (w 0x21b60eb823e90d7 0x21be00b801d00a9 0x8da438c48309a9 0x13ba439c1250256)) (q (w 0x12e429f487586ba 0x21e60eb84f090ef 0x67243dc1d509e1 0xc9c191487d835e) (w 0x7b40fa824a90ff 0x220e12e85449103 0x14e2442c16b0341 0x141431548878902))) (q (q (w 0x13cc1cc820c9113 0xb3c00743998a96 0x2226444862c859f 0x2445c25d0a85) (w 0x150a2a9c5550aa6 0x12e42a245558a0a 0x223e28284f2911b 0xa2a448c37f0831)) (q (w 0x8942f44893835e 0x5ac32d48958446 0x89432248978d22 0x9412748998c82) (w 0x227620085429137 0x222a44fc33f0541 0x117c22948a18802 0x228e01184b488a7))))) (q (q (q (q (w 0x222c2ff48a58042 0x229e17383249117 0x12cc454c4b70a89 0x7400f84b49157) (w 0xe662828398915b 0x1862457c2250519 0x187a458c41f0842 0x22c645886c5085a)) (q (w 0x82a459c7a305ce 0x89430a420b83ae 0x19ac2108610916b 0x22e625b84d8916f) (w 0x152c327873d0339 0x22f609a819e9177 0x183a45fc0730419 0x1892460c64f0842))) (q (q (w 0x6a2461c7010842 0x6a2462c18b031e 0x16842c348c782a2 0x1f3e20187ce8b0f) (w 0x1d52464c2e707d9 0x6d42e048cb8a96 0x6640db88cd8cae 0x233639f88cc919f)) (q (w 0x1aa2468c73f09b1 0x5ac25348d3844e 0xaac1e282a091ab 0x1a6a46bc3b3075e) (w 0x236630a842705d2 0x1a5c46dc42d0c29 0xf2415583b091bb 0x236646c88dc91bf)))) (q (q (q (w 0x136246ec36907d9 0x1d9c0a248e18972 0x238e15883248ecf 0x1f5634b833d0fa9) (w 0xaac150840507d5 0xc82472c31d06c6 0x1f5447288e78036 0x239634b869f06c6)) (q (w 0x101418f82ab0541 0x23a61f688350036 0xf92475c4050541 0x10141f248ed8806) (w 0x23a647688e891df 0x239447488ed0fa9 0x1084213869d0d36 0x236446d86970c2a))) (q (q (w 0x17d23eac7db0d3e 0x120c29c47db84ba 0x236e1c282a091b3 0x239617e87b7075e) (w 0x6a2474c2ab0639 0xb041d748ed804a 0xf141e482a091e3 0x23d628284ee91e7)) (q (w 0x49411c48f78d56 0x23ee17c83e891f3 0x23aa47ec37f0541 0x4d423648ff8806) (w 0x240e0ea824e9203 0xf94482c02307d1 0xeb2484c369120f 0x8c1f24317862e))))))) (q (q (q (q (q (q (w 0x243624184d69217 0x1352487c4450941 0xcf43e949118972 0x244e2a587a48fa7) (w 0x51248ac3430639 0x1d9c10f491782a6 0x240624189009233 0x240248dc1fd0a21)) (q (w 0x78410f491d8a8e 0x24860dc819e923f 0x48a491c1e1049d 0xcc426c47cd8f9a) (w 0x1924214864a924b 0x192c211864c924f 0x24ae1fd85449253 0x193a228c45f08a1))) (q (q (w 0xaca496c649083e 0xa7420a492f8582 0xcd421b44138826 0x24c60118324882b) (w 0x13ea499c369075d 0xd9c1f489358716 0x24e612b87c6926f 0x1f4c49dc2e70639)) (q (w 0x113c32982a70c92 0xeca49ec2a30ca2 0x226410648f191e2 0x190401c85ac841b) (w 0x6bc0d488cc927f 0x23ee47d83ec9283 0x8fa4a1c1e10a01 0x144c2a6494584b2)))) (q (q (q (w 0x252620d854c928f 0x252e16482bf08f9 0x1532266c3030999 0xea41c8494d8ebe) (w 0xcb418843918756 0x128625c84a0929f 0x3724a8c2c50021 0xf724a9c0b104fa)) (q (w 0xf3c15049558162 0x2ac1ee43cf87a2 0xb5c253495785ae 0x7cc0fe824892b3) (w 0x257601d80de92b7 0x257e13e80a901b9 0x25862d280e90b91 0x6b24b1c2b10765))) (q (q (w 0x8c47348c7918e 0x259628e854c91cf 0x15e42c4496784ee 0xb6e00082db0ab6) (w 0x13f22c4c5150a99 0xcb426a496983c2 0x25b61fa853e92d7 0x25be01d832f0621)) (q (w 0x3724b8c03b01c1 0x9a4b9c28100fe 0x60449149758052 0x4fc24a847a92ef) (w 0x25ee195843692f3 0x10ca4bec3c30865 0xfbc219497f87ea 0x260e0a881449303))))) (q (q (q (q (w 0xfec12880d30bdd 0x10ca4c2c53f0a82 0x254c32149878802 0xfd432e49898c1e) (w 0x140c4b6865c9317 0x160e2c18296931b 0x14dc47384df0cad 0x263e0c081e1049e)) (q (w 0x183c21380f31311 0x153c29b86569313 0x194c4c789890c9e 0x12d427b8218931f) (w 0x4940bc81450472 0xf0c327854f099e 0x1b404185cd131e 0x140c2878387075e))) (q (q (w 0x13de32d829d0ca2 0xf6c1f982db07bd 0x156c2bc858b06c2 0x2624038806f0002) (w 0x191c1d783c70b9a 0xe4c1b9849d0c5e 0x190c30780b10836 0x20c4c485cc85b7)) (q (w 0xb6e18582db00da 0x195c317c4830e8d 0xeb4151854f131f 0x2646329865111e6) (w 0x193a4c9c0830b99 0x11140f0899105b6 0x196c27b84fb09fe 0x25b216dc29d09da)))) (q (q (q (w 0x13de32e8503096e 0x63425a84450e8d 0x153c32b84cf0906 0xeb415184f70c9e) (w 0x194c14e8651070e 0x263e4c7865289ef 0x148c3078281117d 0x173411381d50ca6)) (q (w 0x13dc27f8641078e 0x1904140820c844f 0x183c32086530a46 0x89c1d7806d03aa) (w 0xb6c32d84f709fe 0xfd4218420d8c9a 0x21c432b42278cba 0x217c193822685b7))) (q (q (w 0xb6a113c2b7063a 0x196c113864f122a 0x24a415b831d064e 0x193432984b7041a) (w 0x1914212894c841b 0x262216dc515044f 0x173432d82db03c2 0xe1c1e3864f09fe)) (q (w 0xecc1d6806d11e6 0xb6e329829d0ca2 0x1532113c521044d 0x13de0f086450f52) (w 0x14844c684ff044e 0x89e32584b7084a 0x11aa45fc48308d5 0x63425a8915888a)))))) (q (q (q (q (q (w 0x194432b84cf0906 0xa9c290854f053a 0x192c113864f0cb6 0x83432482b505b6) (w 0x263a106c6530c9a 0x97411f4227888a 0x2ec321883105b7 0x2dc2f780a703aa)) (q (w 0xf941c5865d09fe 0x2612106c20d07da 0x19344c2c0190046 0xe2c1c78503096e) (w 0xbb425484fb0cba 0x424219420d841a 0x262619384308953 0x196a4a6c94d0c89))) (q (q (w 0xa8c3a3498d8c5e 0x25b6281896c9323 0xa224cac4f71299 0xc9c26a499781f2) (w 0x266e12486429333 0x4c44cec97903c5 0x113c0c68181099e 0x267c4c284b4933f)) (q (w 0x140c328829d096e 0x14041c5838f0a1e 0x83422784fb0cba 0x11e417582b2930b) (w 0x2614326499f896a 0x26144858936930b 0x83422784fb0716 0x242e15a83ac841b)))) (q (q (q (w 0x261632085231299 0xadc18e49a18ca6 0x12d4222898c9347 0xa8c3298657003a) (w 0x25324c6c31d0642 0x196c28a84f70a2a 0x263432484250ca6 0xa8417d84c305fe)) (q (w 0x86227bc20d0ca2 0x49c4c2894d828a 0x13dc27f87b10a22 0xbec4c68649084a) (w 0xa84261865305fe 0x51227bc651041a 0x19324c2c219024e 0xc0c17d84f707ca))) (q (q (w 0x13de328820d0542 0x13ec28081f30a21 0x13dc4d2c44f131b 0x8f2106c651041a) (w 0x59c322827104b2 0x13e40f084b50c86 0xf6a27bc20d03aa 0x9644cd49a78162)) (q (w 0x13f4255854504a2 0x268427b864512da 0x106c25b865d07ea 0x106c4c444ab8c9e) (w 0x106c1ec44f787ea 0x19741fa83d892db 0xd7420d84ab05aa 0x1922255c64f041a))))) (q (q (q (q (w 0x196c241896b1346 0xbec26182ff0cae 0x19341b483670542 0x12dc328864f0956) (w 0x135a255c653041a 0x25ae19080450e7e 0xec24cdc1130b99 0x210c2a649a1856a)) (q (w 0x25ac32484251353 0x120c28a83690c9a 0x15ea4b5c6530cae 0x15ee14b858f0b42) (w 0x26ae15385150739 0x44c2d5833109a9 0xed41dd84430b9a 0x268c32489271356))) (q (q (w 0xc0c17f896b0c96 0x8341ae84b705f6 0x196c32b84830956 0xbac4d1496b8ca6) (w 0x25ac10682a106ca 0xb541ec49ab8ca2 0x11142f784b507f6 0xeec2e688bf021e)) (q (w 0x26ac32482a7073a 0x110c32e84cf031a 0x24a432586570a2a 0xdfc1b3864d06ca) (w 0x25ac32882a106fa 0xd7432984ab0cb6 0x195c2418999041a 0x153c329865b096e)))) (q (q (q (w 0x56410e44ab8956 0x10c6196843092d7 0xfaa4d5c13f08f5 0xc0c4d6c4b50042) (w 0x26be1b382a105f6 0x4940c6849b133d 0x26c61598478933f 0x1dbe23c876f08fd)) (q (w 0x26ce1ea836b0419 0x183c12c80b10481 0x60441786430c8a 0xbec25a865d02ce) (w 0x83432883650542 0x12ac4d989b5889e 0xa744cf84ce9367 0x194422789b51366))) (q (q (w 0x26bc326499f8956 0x113c1068651133e 0x1d3c25a499f8956 0x26be227874f85d6) (w 0x774159814308fd 0x113c4d884950262 0x193c42f84f69367 0x26cc32e854f135e)) (q (w 0xd941c0864d09fa 0x131426182a106ce 0x113c1068651133e 0xfd44b6420d8956) (w 0x90e05882428957 0xa843e982df1345 0x23be17188ee89ef 0x55c24b496d8c9a)))))))) (q (q (q (q (q (q (q (w 0x9e40c08642892f 0x12cc32d85150a9a 0x83432882a105be 0xecc04183d284f3) (w 0x19044c8899f875a 0x196c241841b04f2 0xb7c25784450c9e 0x9e610686510542)) (q (w 0x19344c8c02111f5 0x83416f84b304f2 0xa5a13cc6510542 0xb8c1f245818b02) (w 0x10c41f783f50c9a 0x1924496890b076a 0xa84329864f04f2 0x153213cc6570ca2))) (q (q (w 0x263c32d49af884e 0x183c42189ae931f 0x26ce329865b0a2a 0x1944150827912da) (w 0xb7c4c489a284f3 0x217c1fa84310c92 0x1d1a211c64b0846 0x193c27b8649054e)) (q (w 0x196c24182a10846 0x263422286530cae 0x108e13c864b0ca2 0x1924493885f0861) (w 0xbf420289a30c9e 0x193417183e507de 0x194415082790846 0x60425942798cae)))) (q (q (q (w 0x8bc07e82888847 0x9e613c865c8863 0x13fc3d889850a21 0x3e430744f783c2) (w 0x1d7c27b87a88e8f 0x145432786451292 0x153c32886530cb6 0xed4219427984f2)) (q (w 0x8344c884b289ef 0x193432882a105c6 0x2ec1f6427984f2 0x262601083ec92db) (w 0x249c4c8c3c51215 0x7843af492d925a 0x26d62a687a98f52 0x12c44dbc025095d))) (q (q (w 0x196c28a89a89373 0x8bc4c949bb8ca6 0x242a44cc6451132 0x264e1e284030ed2) (w 0x10743b484030c9d 0x183a4dec64b1252 0x264c4dfc64d084e 0x26ec460892d137a)) (q (w 0xac41d6427984f2 0x264e1518740925b 0x26de411844f136d 0xa2213cc20d04f2) (w 0x88c14649bb845e 0x192c290854c8447 0x26f642189290ca6 0x1ec24e0c1550021))))) (q (q (q (q (w 0x119428847b188ca 0x126e230849a8a23 0x1322267c463099d 0x118c26544c988c6) (w 0x126623084988997 0x5b248dc38b1235 0xa4416c416d823a 0x47608e816e85b3)) (q (w 0x7620b7c4590921 0x46c09c411f823e 0x4e614983608237 0x112a0ecc28f0551) (w 0x48422442a98242 0x1126090844c86c3 0x254a225c4210f79 0x9c43d7444d884e))) (q (q (w 0x1e3e210878e8923 0xe62118c63f0461 0x10741d043998a2e 0x1ef620f84368f5f) (w 0x25fa4aec42d12b9 0x108406e49c38836 0x271e20d83da938b 0x22acc5590001)) (q (w 0x155c000455b8ab6 0x155e2b281228003 0x48a2b2c5690245 0x15f414b41238ad6) (w 0xa5e2bf82968ad3 0x149a2b5c59d0a4d 0x16842c745278b3e 0x15be2d0856e8afb)))) (q (q (q (w 0x15922b4c5a30ad1 0x166400045658b36 0xa5e2cc82968003 0x158a2b0c58d0ac1) (w 0x16342ac45638b1a 0x15fe2c685808ab3 0x156a2b9c5790ae5 0xa54154455b8af2)) (q (w 0xd8614a83608553 0xaa2224c2950891 0x115c1b042a988ae 0x112622b844886c3) (w 0x246a22ac45f08a9 0x10ac4b9445788ca 0x160613e878e8af3 0x253a13dc27b10d5))) (q (q (w 0x109c4aa458d883e 0x166607b895c8b1f 0xa841b283671379 0x1d222cdc65104f2) (w 0x19322cec3270696 0x153c4c7459f9366 0x24f417184af088a 0xda4171864b095e)) (q (w 0xa7413c820d0b3e 0x8344db42798b36 0x84c3df427984f2 0x1eb444c85388b37) (w 0x120c28a854d1252 0x195c32d85030f52 0x153c28084fb0c8a 0x1944150865308a2)))))) (q (q (q (q (q (w 0x265427e45a184f2 0xe0432589290a42 0x194c22885a106ca 0x168632882a104f2) (w 0x16841b38403120d 0xf622d0c6510542 0x1d4c1ed45a385ae 0x1e3e12c87c68ea7)) (q (w 0x268a3d4c2d707bd 0x249c2a647ad85ba 0x14542ce88430f5a 0x263432b865b06d2) (w 0x168414e859f0a9e 0x9e432984510ca2 0x167e1bf89348b3b 0x168627e83810a01))) (q (q (w 0x15323dfc2d70941 0x128432b486b8f22 0xd94483864c9133 0x246e3248927084a) (w 0x249e1b383651251 0x103449ac8410a89 0x24f632e84b907de 0x22624a7c9b50b41)) (q (w 0x226632a865d0a9e 0x190c30780b11289 0x153428c86411286 0x226422285a103aa) (w 0x241c32682d71086 0x192449e865d0cb6 0xa84322854f0cae 0x226613c86550ca2)))) (q (q (q (w 0x195432b84450941 0x19343c882d7129e 0x192432e836706ca 0x9e432a86450a9e) (w 0x226632882a11132 0x26a24a2c2610ab9 0x2556496894f8f22 0xe1c3c889b509fd)) (q (w 0x1e463228955078a 0x255639f88410515 0x22643c88365129d 0x1e4632882a10b3a) (w 0x226632a893d1235 0xe14201892d1251 0x24a641a89289237 0x246c49483c51259))) (q (q (w 0x195c3c889271132 0x167413c854f0c8a 0x24aa3c8c6510542 0xfec4ab489984ba) (w 0xc9c1a588d09237 0x16ac39f892491a3 0xfbc2078934924f 0x249e08889269253)) (q (w 0x24ae2f788411255 0x23444948443124e 0x153c32286570972 0x234613c86550f22) (w 0xcdc17c87d110d5 0x24a64958644924f 0x1d862e6873f0ec1 0x1914494810f0222))))) (q (q (q (q (w 0x249c22180e50cb6 0xcdc2a786570972 0x167442188d10c92 0x167613c86550f22) (w 0x234606881fb00d1 0x1efa493c1fd1025 0x7844094929888a 0x24d614482511257)) (q (w 0x190449a87c10c85 0x8bc078854d0a32 0xf2c2e6860f0cb6 0x210c2ce864510d6) (w 0x24d628c854c8b3b 0x197249ec35d09fd 0x7543b6459d8b3a 0x25ce03f80e08edb))) (q (q (w 0xf944c682d5121d 0x195c25c894f06d2 0x1954328854f0cba 0x1934202829d04f2) (w 0xf9213cc7910b3a 0x1014415836905ca 0x9e63c88279137e 0x150a2cec44709dd)) (q (w 0x19741f786451082 0x197432c8505081a 0x196c13c86510542 0x253e22284ee8f23) (w 0x150a4c7c0ad07b5 0x14141fd899584c6 0x196428989a89347 0x19124d9c65b04f2)))) (q (q (q (w 0x133a3b0c10f0ec2 0x26f625a89b5831a 0x1b41d849c9895e 0x273617383ea9397) (w 0x8624e7c9470cb5 0xd8c48349d183ce 0x27564e7865893a7 0x20aa4ebc2e90641)) (q (w 0xa844d989bf13a6 0xc3a3c8c7910ca2 0x12fc3e6430f85ae 0x98c4dd44bf8982) (w 0x276603a80e09367 0xfaa4edc51b0a99 0x27224eec2d5014e 0x29c2bc49c985ce))) (q (q (w 0x27861ae83ae93bf 0x278e05583fb07b5 0x1d8608880e50ec1 0x168a4f2c1d50495) (w 0xf624f3c65506ba 0x59c41149e986ba 0x27b6282853e93d7 0xf64151835d0759)) (q (w 0xdbc1d649ef8e82 0xabc249847893e3 0x27d61ae83da93e7 0x1d1e32287470865) (w 0x19724fbc44f13e5 0x279a29fc4b70a7e 0x20c29f83af136e 0x146429586530c82))))))) (q (q (q (q (q (q (w 0xf0c2e6854d0a2a 0x196432d83b510be 0x12ba29fc747139e 0x20c1d849e7889e) (w 0x14fe4c5853e93f3 0x262e26182e3095d 0xbb44fdc0b707d5 0x24244a3865893fb)) (q (w 0x193432d83ef10d6 0x15742cb49ff8a7e 0x280615783ac8b2f 0x21da4ffc9ff0e8d) (w 0x2dc46e4a038a0a 0x19640418932940b 0x153428c85130c82 0xed442f83c30b9a))) (q (q (w 0x196c29f864d13fe 0x2ec17683ea8a7f 0x596004816493ff 0x133a503c1810969) (w 0x12d4106818d0532 0x26b2106c44f13ce 0xb0c23d4a0985da 0xcb421b4a0b88fe)) (q (w 0x226e44d83ea941b 0x2612507c2210511 0x14424c2c5110f62 0x7bc0f24a1183fa) (w 0x9320f2c24f049a 0x28560c08a13816a 0xfa427f80a70fbd 0x6f41168490942f)))) (q (q (q (w 0x134e26985389433 0x150a50dc2d513d1 0x255432245358a6a 0x17bc420843092ab) (w 0x191407f89548863 0x266a2d5c5ab0bde 0x10c632285ab0862 0x13643ad84b90ca9)) (q (w 0xafc3a4873f0ca6 0x9e419383510592 0x8b40de82868b57 0x150c286850b097e) (w 0x1d8421844bf8a8a 0xa6c15789f08863 0x16ac21884428a17 0x197432d854f0cae))) (q (q (w 0x21ac4ea82790792 0x89a218c53f0c9e 0x1cec4c682a3055e 0xa6c32d865106d2) (w 0x89e13c83c90a9e 0x8c2c789770c85 0x1952106c20d05aa 0xd74307820d0b46)) (q (w 0x194c32082af075a 0x19342a685150a32 0xf2432d854f044e 0x193c43589d504f2) (w 0x83621883ef0a7e 0x862113c36d120d 0x100421a443183c2 0x102c20482a08a7f))))) (q (q (q (q (w 0x12d418189b48817 0xcb421a45ab895e 0x19560a1847a8c87 0x87c10e81ed03cd) (w 0x1d261be87728caf 0x1d0a3b0c4c3095d 0xf923a1c38505fa 0x24051484186da)) (q (w 0xa6c14e879092ab 0x266e03689c48f23 0xa822bdc57b0551 0x78412549b585fa) (w 0x28760f0894c93ab 0x155a50fc19100b1 0x2102510c4490afa 0x21064e485ab053a))) (q (q (w 0xc92511c2b108f1 0xe043b44a25808a 0x11419043818716 0x28a63bc87d0944f) (w 0xb9c4204a2b8562 0x28b60fe824a9083 0x238a517c40b07d5 0xb7c3b04a3185d6)) (q (w 0x28ce47383ea8ec3 0x157251ac2e90fa1 0x193a51bc1bb037a 0xbe446d47478e8e) (w 0x28ee193882c9473 0xf6a4ebc04513ad 0x2ec4bb49e193c2 0x28fe1758320947b)))) (q (q (q (w 0xac44fc4a41808a 0x145428c86530c82 0x217c1e185cd0a9a 0x196c1068649076a) (w 0xc722e6c64f0e8e 0xb7c18e4653874a 0x217e19c889e8e8f 0x217a44fc33f11d1)) (q (w 0x290e4968a2b06ca 0xcfc522c2ab1059 0x23f617c88fc948f 0x2012524c1d509f9) (w 0x10042f783ef016e 0x173432e83f50c9a 0x173610686490c9e 0x17be23c82cd0edd))) (q (q (w 0x20d2327c1510285 0xba43a24a4b86ce 0x293e3c5854c949b 0x21aa528c7d31059) (w 0x273c32c8279148a 0x83432487910fa6 0x1cea106c5cd0ca2 0xaac1d645cd8556)) (q (w 0x1946055895c8c93 0x128a435c44508d9 0x57424d49cf82ce 0x113c3b74a53859a) (w 0x144409584ce94ab 0x1fbc20e843294af 0x3e4308441d8cce 0x12cc27081a88fdf)))))) (q (q (q (q (q (w 0x26064c083ea94b3 0x1e5a52dc2590cbd 0x93252ec7950562 0x59c0ce4a5f82f6) (w 0x298e1e583b094c3 0x15341898395086d 0x8bc33b43958852 0xebc1da84368853)) (q (w 0x5f41274a65883e 0x29a61e189c294cf 0x19e2535c44f0969 0x1241904a6d84c6) (w 0x99c132813094df 0x29ce0db828a94e3 0x29d6115825f0511 0x29de0d881b30aad))) (q (q (w 0x29e6207840d0541 0x48e0d881b30245 0x93a53dc0eb0515 0x4c253ec24d03de) (w 0x29b42f84a7f8cda 0x68c3274a6d881e 0xe1c1be84fa8347 0x2a060e481a88c9f)) (q (w 0x6a2327c44f0c9d 0x1241924a838386 0x2a1e1be836a950b 0x2a2646381470359) (w 0x6aa475c38511d5 0x4f423d4a8b8392 0x1ef619787bc951b 0x2542547c2770a99)))) (q (q (q (w 0x2a4602b805b02b6 0x26f2549c0470355 0x14ea4dec9e7089e 0x4f40d34a958a92) (w 0x2a66056827a952f 0x37a54dc2d707b9 0xa8254ec0ab084e 0x6c1f64a9f855a)) (q (w 0xc6c2b387a30756 0x27c11c4aa19162 0x45c1378125001e 0x7b40f881e7049a) (w 0x4d445b821d043e 0x23041bf840b074a 0x12446e83eb07da 0x213c00e80450036))) (q (q (w 0xc6c15581330f46 0x159c45882b11012 0x152c144431b9542 0xac400d8324916f) (w 0x17b2550c8b10ace 0x223446141018202 0x84309825d1156 0x102c31685ed0176)) (q (w 0x189c1f283ed07de 0x159c3d182a106c6 0x1e8c45882e9109e 0x22c419d8341068e) (w 0x2a960b584a29547 0x2a8e5518a271161 0x67a553c3ed0f45 0xba45514aa98266))))) (q (q (q (q (w 0xf9a551c7a31162 0xc7419287430036 0x22c44278aab85d2 0x2ab62b383ad0f46) (w 0x167c31488891141 0x2ec17e86130542 0x102c2f68aa711ce 0x18b430f87a3109e)) (q (w 0x2ab4155846708a2 0x22c441a85671162 0x22c43d182e90f46 0x2a9e44484ee9143) (w 0x5a428485070f99 0x12142a384a309de 0xc6c2384169890e 0xd742a38aa68637))) (q (q (w 0x22841b4884d0c52 0x2382242c5670f46 0xbfc3a74487837e 0x213c15582a10a0f) (w 0x22cc45884af0ace 0x219444f82a09143 0x634450893b05fe 0xd8c22984af096a)) (q (w 0x22c42b3884f06d2 0xeb2553c8b30f46 0x2abe3b4893b0e86 0x12cc30984b71105) (w 0xfb41f780210176 0xaac20585ed1166 0x22c43b48567155e 0x1214553884f0f46)))) (q (q (q (w 0x13d2242c4670c5a 0x2aac49648839206 0x2ac6158884f1207 0x1e8a559c9210c4d) (w 0x106255ac8b105d2 0xfac1b183030816 0x11fc22a8aaf0966 0x23743e8884f1296)) (q (w 0xc9400e87a31542 0x188c2b382b1156a 0x2aca557c8b1090a 0xfac17e82a1113e) (w 0xac419280370fa2 0x2a8c2d4884f0a96 0x12446087a31542 0x159c1588ab5064a))) (q (q (w 0x4cc45884850c46 0xd8c4814aa1955e 0x121431182b11542 0x1e8c4588567109e) (w 0x22c45588566890b 0xbf447349038f46 0xb7447d83e51543 0x2abe3d188b11547)) (q (w 0x75405d82db0d09 0x102427f80a70bfe 0x1da41c088dd0e12 0xa843d1854b1166) (w 0x22c455682ab155e 0x1214210884f0ace 0x11442cf883485b7 0x213c55782a105b6))))))))) (q (q (q (q (q (q (q (q (w 0x2ab415589030f46 0x222a16dc5671162 0x10843d183ef0812 0x2352445c505090a) (w 0x6b42c388c105b2 0x11c424481330fe6 0x22c4185854708d6 0x1bec35987a307aa)) (q (w 0x150417a84850842 0x2dc2ff825d0a86 0x222c1f3801b0042 0x25b434287070a0a) (w 0x230c42682e90e12 0xa8c48188090f46 0xb6c38288b1155a 0xb661b984850842))) (q (q (w 0xb6445989890969 0x240c16d84530f46 0xb6455182a085b3 0x22c44278aad0556) (w 0x136a16cc5670f46 0xfaa16dc47d0902 0x1c2217ac7a31166 0xbd439e88c311c2)) (q (w 0xc9c192801b0092 0x22c419c87030676 0x135217ac4850842 0x1bec35984b902d2) (w 0xda4382835d0c72 0x10842b387a305b2 0x1c2440482f1090a 0x21341f580bb0d0a)))) (q (q (q (w 0x202422988a11186 0xce438182f50562 0xa841b488b1064e 0x1e8c2b382d906c6) (w 0x28cc2428421109e 0x1e720b4c7a31162 0x159c45881690556 0x1e8c45882e90f46)) (q (w 0xbc602288b082d3 0x59c0b588830d09 0x1c141ae85471176 0x2134461816907c6) (w 0xda42428421154e 0x20242b387a305b2 0xbc617880371182 0xc7419082a30635))) (q (q (w 0x1f444048aa7109a 0x159c1b488b10a8e 0x1e8c16c816907c2 0xcfc178870285eb) (w 0xa8445883e10e8a 0x213c1b1816905fa 0xb6417a84850842 0x252a178c5670f46)) (q (w 0x1cf42a582f11552 0x230401c833f0e06 0xbf415083410b76 0x159c16c836302d2) (w 0x22c417a884f0f46 0xaac54284850842 0xf8417a82fd0542 0x1e8c16c836302d2))))) (q (q (q (q (w 0x5a642785671162 0x63c16cc1ef04dd 0xfac1bf89b485e3 0xc6e15f82f587da) (w 0x140427d81f303c5 0xd060108a88867f 0xdce19187490761 0xad2235c4bd0a81)) (q (w 0x11c61d983af0582 0x1402242c3690a01 0x12261b484fb03e6 0xda424481e30a01) (w 0x159e0bd81e4897b 0x8722c3c1bf0f1d 0xeac1f646398282 0xac40128a888df7))) (q (q (w 0x50a39ec3230642 0x1d2623c847f02ae 0x16ea3cec0ff1271 0x6dc0da8703068e) (w 0x151c2a5820e8f47 0x202616a84a6841f 0x11fa426c303099d 0x4d4107484f8562)) (q (w 0xc9418d8320841f 0x220e15782a08637 0x86a445c2b10e91 0x514093815303ce) (w 0x120426b41e78cae 0x88e0db82229143 0x1c32458c2fd06b5 0x22ce22f84611446)))) (q (q (q (w 0x258a45dc2e911c5 0xdce15888e306e6 0x23061be83a50ee9 0x9a461c1af0f1d) (w 0x129246ac18d032a 0x64c26749038972 0x26d615783b09313 0xec2551c1b70339)) (q (w 0x1edc5224aa7876a 0xdb41bf83ea955b 0x4cc0cd4aaf92da 0xe660eb83989563) (w 0x8f2559c37f06d9 0x6d41454ab583aa 0x16762a3859c956f 0x5a255cc1970261))) (q (q (w 0xb0415b4abb8a9e 0x2afe1128490957b 0x12d2560c44709e1 0x16a2561c4b105f6) (w 0x16d2562c03d0082 0x2b1656286190072 0x1982563c33109b5 0x3823afc75f102e)) (q (w 0x3dc2d848178082 0x12c2564c69d0c2a 0x26241264acb898a 0x18524c4cac30962) (w 0x4c2566c6970082 0x1a1c0984acf8e2a 0x2b4e00d81a895a3 0x93256ac35f138d)))))) (q (q (q (q (q (w 0x4c40b88ad795a6 0x9dc4034ad98c42 0x155431447878f0e 0x844569824e900f) (w 0x4c40c58adb834e 0x8d4119884315b2 0x18843c387e50c26 0x2b7e0c7880295bb)) (q (w 0x184a570c37f06dd 0x1e1c571c7e51006 0x18840984ae59086 0x2b9c0c78ae495cf) (w 0x1e1c11a823315ba 0x2b9619888e095bb 0x98c574c3fb1119 0x2bb634f813095d7))) (q (q (w 0x19ea577c1c315a5 0x2bb442187e51006 0x9dc3c38233046a 0x16843d8480395ba) (w 0x63c56d47b189fa 0x19ec0bd8aed1006 0x8cc11a8add04ee 0x200e3f288430f0e)) (q (w 0x256256dc4010aa9 0x153c34e4add888e 0x2bce197843495e3 0x11fa57aca0b0565) (w 0x113c23d4af7889e 0x2bee0fa824895f3 0x2bf60ac8153034d 0x93257fc37f06d5)))) (q (q (q (w 0x2bea580c171118a 0x54c0d24afb83da 0xfdc3064b0382b2 0xfdc56a4b0587ea) (w 0x182c1e185c895ab 0x1bdc1e185da960f 0x15742c982a89613 0x271e1fa89c69617)) (q (w 0x2c142fe84010df1 0x14ea586c433160b 0x7c46e453b876a 0x2c464708624961f) (w 0x2c4e2f882730be9 0x1a6a49ec5031279 0x105a58ac66904e6 0x218258bc2990536))) (q (q (w 0x22343794861960a 0x2c6e25c86249633 0x6a258ec085075d 0xa8258fc17b0086) (w 0x2b9a590c34b06a2 0x2b62591c1c70386 0x64c0c881250256 0x93c0c78ad295b3)) (q (w 0x2c9e0f08b258492 0xd5a0bac1751595 0x740d54357853a 0x2ca60ac815315fa) (w 0x2b9a595c1b71219 0x251a596c1cb039a 0x5a42544b2f884a 0x212c27844a9885e))))) (q (q (q (q (w 0xd4e1a982a09663 0xfa2599c7ff0a99 0xfd430e4b358172 0xb34160875a966f) (w 0x2cee09f81e29673 0xbac4f3844f0a0d 0x187c1db839c967b 0x1f2417589bd0a9e)) (q (w 0x2cfe30d835d06ce 0x6340c0899d15cd 0x113c4f384b5137a 0x2d0624a84ea933b) (w 0x6540c980d30bd9 0x18b425b84cf1132 0x2d1624d86549687 0x13ec28782eb1339))) (q (q (w 0x2cf415085a1167e 0xac4156862b0ff2 0x2cf6151844f0c42 0xdaa59fc1610439) (w 0xa6c157898d05da 0x19525a3c44f0c42 0x2d0c3098ad903c2 0x12c45738acb0936)) (q (w 0x2b0c15085a10b3e 0x15325a1c44f0c42 0x4fc09e87ff0ebe 0x494267849508f6) (w 0x13ec287838f1686 0x109401182b306ca 0x2d1c15082ed0c3a 0x188401284b11586)))) (q (q (q (w 0x2d0e59e8619089e 0xd9427d850f1339 0x143e227829d0b42 0x7744cec7b10435) (w 0x2d1e093849b0caa 0x78c09f8b3f08f5 0x2d1c2888ae709fa 0xa84261898d0756)) (q (w 0x5fc0c082b30a1e 0x279c0c68b3d0c42 0x143e2278b43096a 0x66c56281af00b1) (w 0x153c30f4b3f8342 0x183c4188b3e968f 0x22b40bf8181002e 0xafc5a184b502ce))) (q (q (w 0x282c0998b3d058a 0x78a287c44f0a1e 0x124c1504b3d843a 0xa644de4b3f8986) (w 0x7742d08b3f0936 0x5e44f3874915ce 0x55c310802502fe 0x143c3ad844f08fe)) (q (w 0x2d260cc87489687 0x4ac0a08ad903c5 0x16a456289209697 0x20c445682eb00b2) (w 0x12d4287847f0266 0x183e307844f1686 0x2d2c30781e10e91 0xb24168851109fa))))))) (q (q (q (q (q (q (w 0x11fc0ab849b0536 0x4ac313850f0eb6 0x2b0c26781950322 0x13742278b430962) (w 0x2d0c258850f0eb6 0xb9c19042d1889e 0x183e3ec854c8a1f 0x24861a280470641)) (q (w 0x9ae135812b04d9 0x1772136c2c90935 0x1c1a5a1c3b70776 0xee65a185e90772) (w 0x2d0e36b83c30bb1 0x2d2e14d829d06b1 0xee61dc8b430dc9 0x2d0e1d682c31215))) (q (q (w 0x1cf25a6c01d034d 0x5fc3dd473d8092 0x2d365a681aa8f77 0x188c5a7c2d10c51) (w 0x2d4e28a851316a3 0x239c01084e90351 0xfbc1f4886096ab 0x16a4085861e96af)) (q (w 0xcb433247a78f4e 0x2a411f4b598ce6 0x1940524b5b84ba 0x2d7e020866496bb) (w 0x1332475c3c911d5 0x118424b44cd88c6 0x2b263d38ac8892f 0x278a4abc42512ad)))) (q (q (q (w 0x109448d49e3884e 0x1e36213878c9237 0x2a3a4b9c42b12e5 0x118c59f4b618842) (w 0x2636428898c967f 0x2a8a111c2730445 0x40c4c34aa384ea 0x1eb614c87ac96c7)) (q (w 0x15325b2c2750339 0x10ac4ec427184e2 0x2d9e13a878493b3 0x25ca13ec27d0f19) (w 0x107c321478d8502 0x25ce20f8a0c8c87 0x1532506c41f0a99 0x4244dd4b69884a))) (q (q (w 0x168428884fc9377 0x2dae11088688a23 0x46a5b6c2b30eb5 0x9ac1004007800e) (w 0x8060bf81a88237 0x2dbe22f84631371 0x2b4a5b8c1ef0435 0x282c24d4b738042)) (q (w 0x941904b7588f6 0x2de627c845296ef 0x1b122cbc59702dd 0x133a5bdc5bb0662) (w 0x4c25bec4b11586 0x23843554b7f8e32 0x11fa5c1c6a31703 0xbac3bf4af595ea))))) (q (q (q (q (w 0x1b8c28286e6970b 0x2e262388698970f 0x86a5c5c91b0cd1 0x7843d84b8d8106) (w 0x144409f8450971f 0x23ca5c8c1e10862 0x12e426b4b93881e 0x1c54282871a972b)) (q (w 0x117c0984b978e32 0x2e6e0ed81309733 0x932560c5491581 0x5f456b4b9d8046) (w 0x2e861b484fa973f 0xfaa5d1c0710ab5 0x98c4464ba58172 0x2ea6176896c974f))) (q (q (w 0x114a426c84d0965 0x99c5cd4bab9072 0x91a5d6c24f049a 0x9225d7c26503b6) (w 0x9444464bb183c2 0x114c00f88389767 0x2b6440c84b1164e 0x2b663f2861302fa)) (q (w 0x18b2593c01b0499 0x5ec4214bb591c2 0x236a5dbc7e50c26 0xb061d783b30582) (w 0x93a46dc2510491 0x1f943098bb98036 0x1f94309884302e2 0x63c46281a70422)))) (q (q (q (w 0x184c0fa8ae702e2 0x210a5ddc8430fca 0x922571cbbb15c6 0x210c3f2861302f6) (w 0x2efe00d8838977b 0x2eec5718b9b1779 0x2b8e3f286130c42 0x5640a98bb7034d)) (q (w 0x2b8e3c38ae31086 0x2eba591cb23034d 0x2d43094baf816a 0x27d427f4bbb8fca) (w 0x2c94573895b100e 0x944315854b07f6 0x18745dd85ed014e 0x1f94309824f0176))) (q (q (w 0x1e1c10c88430276 0x16a2403c62d15c6 0x6bc0df81a50086 0x27d604185ca834b) (w 0x1892571c1db04dd 0x136425b84b90966 0x7c02185a90662 0x18540248619034a)) (q (w 0x76c59186270c5a 0x1f943098787100e 0x188c5608624834b 0x7540d288390f02) (w 0x201c0f086291112 0x6963f286130f0e 0x2e6c3118ad91661 0x22240d2813b0282)))))) (q (q (q (q (q (w 0x18a40ea85490c42 0x184c3c3880703c2 0x9240d2c8430fca 0x12c2403c7e50c26) (w 0x16a2560cb7d0322 0x228c1264ad98372 0x2cc40d287e50c26 0x119c229880703aa)) (q (w 0x6945d886290a92 0x201e3f286130f0e 0x9344218bbf0f0d 0x2dd2403c8070c46) (w 0x201c30948a382ba 0x18a444481a50fca 0x184c3c381a51762 0x50410c41a58fca))) (q (q (w 0x6965db81a4900f 0x2e6a591c01d16ed 0x2cc610d821d027e 0x24f61ed893d0a85) (w 0x18925bbc5550c55 0x2eee3148bb785a2 0x2ef657d8afd1731 0x2372516ca2d12d1)) (q (w 0xc725dfc021004a 0xeb25e0c3ad07c2 0x1b1c0984bc387c2 0x2f1e3f28240978b) (w 0x17f2417c82f0419 0x37c13e8bc98152 0x2f363f287a49797 0xa825e7c16b0949)))) (q (q (q (w 0x2c45e44bd1869a 0x2f4e16b858e9793 0x17620a3c1471699 0x11ba2ecc07f00e6) (w 0x1742237c1350a46 0x25f60b4868512fa 0x82e3f2851f0415 0x2f5605680b10bd9)) (q (w 0x2f5e21284270c31 0x199a5ecc0ab0be5 0x1d62ec85cf00ea 0x2f6e07780f30b75) (w 0x4c25eec7e50339 0xe45ee46fd8dfa 0xb041f44bdd82d6 0x1cea5efc36911f6))) (q (q (w 0x1cea166c2c3059a 0x2d0a5f0c2bf058e 0x167c39d847305d2 0x237416682a11472) (w 0xb361b483e911f6 0x153218ac42d0629 0x1f9411f44738fca 0x12d45bc824e91f7)) (q (w 0x2d0e4b680bb0302 0x2b0625884e11581 0x5b63f2816d0479 0x5ba183c307099d) (w 0x1b120a6c469029a 0x10442a416f8082 0x215601c876288d3 0x6925bcc2770349))))) (q (q (q (q (w 0x4c55c4be38506 0x1cfc3524ab9803a 0x4d438e473f919e 0x4d60cf87a50ce2) (w 0x2a923d2c159039d 0x56c0e74be58972 0x188a0e7c05b00ae 0x13fa5f3c5e101e2)) (q (w 0x4ac47c4be983c2 0x94c115828691f3 0x14c426b4beb8a92 0x6540c8805a97db) (w 0x2fc61f780d097df 0x2fce058803901bd 0x14e25fac03704f9 0x164c2ae8bf78a1a))) (q (q (w 0x14e25fcc4ed0892 0x18d436c8bf9170e 0x2fee07c861a97f3 0x2ffe2a78bfd8dae) (w 0x2aec2a64c018d32 0x3016233878b1807 0x2886282850d1441 0x94412c8b9f0d01)) (q (w 0x1b825cfc6990dce 0x301634c8b79180a 0x25122bfc3fd0afd 0x3004145494584be) (w 0xd2c3d64c018d32 0x1f6407a89c90b6e 0x1534145861b0f92 0x154436f878b088a)))) (q (q (q (w 0x301e602846709a2 0x1a040be8ac115ad 0x301c604c25104b2 0x301e37386df088a) (w 0x26e2605ca150bf5 0x11145958c0d896e 0x192c3728c050dbe 0x1e2c5fc4c07980e)) (q (w 0x1f625fcc6e70dca 0x1534420c7c91082 0x1b7c3c58445181f 0x28dc2c9844909da) (w 0x6ec0de8bf90456 0x1b9423384d10906 0x301c60286d90c6a 0x64c56b44498d32))) (q (q (w 0x5f42588b7d1582 0x301e60684d697f3 0x30462818969170d 0x2fe432582750d31) (w 0x11243f2868109a2 0x112622286df180a 0x8fc06bc0d70c35 0x140c27e823f83aa)) (q (w 0x301612c878f0a82 0x1f243ec82e91241 0x135c0df85b70a9a 0x1b9424184670f16) (w 0x13442a886e70972 0x304c595864a9827 0x112437384b90dca 0x2ec1b544498d32)))))))) (q (q (q (q (q (q (q (w 0x250c2888a2d0b42 0x1b82609c68103c2 0x1e2c2248c159806 0x2de434c444988ce) (w 0x1e3a224c449182f 0xff42c14c1997f6 0x140c5244c1b87fe 0x219419087d89493)) (q (w 0x944dc88ad0a9a 0x8ac2ae818516fa 0x1b6434084911432 0x164c36f84450c6a) (w 0x153c370844906c2 0x6045be4c1d8dca 0x8b4115855d030a 0x1b7c22286350db2))) (q (q (w 0x153c22483610b26 0x4740cd41858dca 0x15740a58b750266 0x614143825f04c2) (w 0x307411d8bf90c96 0x1b7422286350db2 0xd842c985730dbe 0x150208ec54f0892)) (q (w 0x8ac296855d0982 0x1a0412c84911432 0xd842c986350db2 0x4742a786e10892) (w 0x6044ad414b8dca 0x6164b481e10a22 0x1e5428986e30296 0x1b7c22286e5023a)))) (q (q (q (w 0x52e1df897a823b 0x1502260c3ff0afd 0x306436b4573981a 0x4ac5be457f823a) (w 0x75411e81e302ce 0x15fc340497b89fa 0x9441318c0a8aff 0x1b8a605cbfb0516)) (q (w 0x1b943ca8513030a 0x1b5c605857e9833 0x192a08ec6df023a 0x15fe3708bf9036e) (w 0x8ac12d84d30dc1 0x28640dd8a371442 0x1b9431a86d90dc2 0x11241b08593023a))) (q (q (w 0x134e0a08b4c84b7 0x1b5c5fd82890fd6 0x1b74325825b0a9e 0x112408e8259035e) (w 0x6c4510857284b7 0x964372825b0366 0x1b7c22286350db2 0x5043f5425b823a)) (q (w 0x5f45cf81a70512 0x2fec53a8a770c96 0x15fc2a786d70dca 0x18d436c825b0d02) (w 0x15f436f86dd088a 0x4740d7844906c2 0x112426986dc84b7 0x1b845ff8a748ae7))))) (q (q (q (q (w 0x15cc32581b714ee 0x6bc12d86e50f2a 0x1b641b0857d023a 0x15ea08ec4490c6a) (w 0xaec179837b0a0a 0x2384446854109ae 0x1434585425b8972 0x6f42a083618a0a)) (q (w 0x13ca1bdc4b90376 0xfe41ba87cb13ca 0x280c28282f30b06 0x12342ae85930552) (w 0x12e447084d70916 0x1b64357825a85e7 0x47437282590892 0x96c1bd86e484b7))) (q (q (w 0x112431a86d90dc2 0x96e3408259023a 0xa2411088070fd5 0x300c12d437597f6) (w 0x1fac608854087f3 0xfe43728445050e 0x1b841bd811d0972 0x1b9422486350db2)) (q (w 0x228a1bdcc03023a 0x122e26987c30282 0x18d436c86af05e5 0x17ec37086e50476) (w 0x94412f826104c6 0x112408e83f906f6 0x1f0c27284d285e7 0x123622486dd088a)))) (q (q (q (w 0x2e92179cc0305e5 0x12943e482d5080e 0x192c56b81670a9a 0x1b842a884b9036e) (w 0xfe412882630bf6 0xdec17981af023a 0xdee24a8a8c85e7 0x1e52179cc0305e5)) (q (w 0x14b42a043f98916 0x7844938510894b 0x1e5428986e312d2 0xbcc222825b0dca) (w 0x8b4235855c84b7 0x9645f582870a5a 0x7a455a851088d7 0x9640b5846b14ee))) (q (q (w 0x47422286350db2 0x1124154857d0b26 0x144c371848d0c96 0x96c17987950dca) (w 0x1e5428986e31826 0x1b9c22282f30dca 0x2c9208ecc170d32 0x120c603425b82f6)) (q (w 0x1b94268848b0dba 0xbcc5ca86de85e7 0x134424586dd0906 0x1b9a179c6e70dca) (w 0x25ec5c344498f1e 0xa1a235c6810a06 0x2e43e4448d9812 0x15342518167049a)))))) (q (q (q (q (q (w 0x15ce12882630bf6 0x15ee2488681050e 0x47424686df0972 0xbcc3f586e70f2a) (w 0x30145c342f38d32 0x3034372854d0a82 0x1a040c28c0e891b 0x1236268848d0afb)) (q (w 0x134424682590af9 0x12dc5f68286891b 0x1a0412c86e51372 0x123634c848d1832) (w 0x1f6420380b91399 0x17ec2a6857d8f92 0xa1c24882630d02 0x12343f587950aa2))) (q (q (w 0x123634c84d10dbe 0x30442b984b90a81 0x1b9408e8be50d02 0xbcc32586990972) (w 0x256c2884573891a 0x59c4b481e10aff 0x4745f284a30d02 0x1b9428986e30972)) (q (w 0x1234179864b0ae6 0x4743f5857a85e7 0xbcc24684b90d32 0xbce37382f30f2a) (w 0x1e02246c9010db9 0x88414345738092 0x13c40ea82190b27 0x5fc2b648a3970e)))) (q (q (q (w 0x228c37149018282 0x96408e844f0282 0x24ec3e448a38dce 0xa8c193830d0d82) (w 0x88411f8218861b 0xc3426d423f850e 0xc3636e8483117e 0x1b9408e854d1146)) (q (w 0x15ce2b987d89147 0x4cc2b9495b8282 0x256c36e848308da 0x1a04372811d0a9a) (w 0x15ce32586df1146 0x924451c251050d 0x256e5c384f103aa 0x21e63718b8710f1))) (q (q (w 0x1b9c34c87eb0921 0x4744ad86e292f7 0x98c2be85fa92b7 0x256c227830c8afb) (w 0x1b940be811d0a9a 0x1a644bd86810fd6 0x1a64325857305e6 0x186a186c6df05e6)) (q (w 0x864099819f01b2 0x7543c782870442 0x4743718b8709e2 0x1b9c12c854d0dca) (w 0x4cc11f878e81b3 0x113c36e848308da 0x1b9c08e825901b2 0x1f2206cc54d0dca))))) (q (q (q (q (w 0x15f40b4423f9752 0x13bc1ae823e8ae7 0x1b9408e86e3170e 0x164c218423f8d02) (w 0x1b74241846d0266 0x1a042b9823f089e 0x4742a686e501b2 0x15cc14340d98dce)) (q (w 0x1b9c08e88790d02 0x113c246423f8dca 0x153437287eb047e 0xbcc06c8667023a) (w 0x36636f830d0d32 0x8fe37185130dc9 0xa1e11f844f0f15 0x36617980d90dbe))) (q (q (w 0xc3625c811d0af5 0x123641c80490fb1 0x78412780bb0f91 0x12343258be50d02) (w 0x128c0b3830d0fd6 0x1a6408e84b90a9a 0x36424e845108aa 0x1242186c6e705e6)) (q (w 0x1122246c4b917da 0x1234372444997fa 0x1502246c6810dce 0x2ec412884d70a52) (w 0x128c0b386e50f2a 0x127422a811d0972 0x364186848d0dce 0x199a06cc2f30d32)))) (q (q (q (w 0xbce372811d10f2 0x11ca186c5390dc9 0x27aa246c4d11082 0x35c2a08241096e) (w 0x9642a6828908d6 0x11aa06bc6e70d02 0x11ae373868104b2 0x192c24587eb01ad)) (q (w 0x134437280d9036e 0x35e340848d0d32 0x1e45f800708d9 0x15940ea857102d9) (w 0x5b6281850d09fa 0x155c2b78483000d 0xc34115c22b000f 0x18d436c820302da))) (q (q (w 0x6dc0de81bb023a 0x1b9c34c825901b2 0x1b9424186df091a 0x1fac235853882db) (w 0x35c36e848302da 0x1a0437286df09a2 0x11c30740d78d32 0xc360a081ab02db)) (q (w 0x6dc0de80070dc9 0x47434c80d90376 0x120c5fb86d90c6a 0xc3436e822b0dca) (w 0x47431a86d90406 0x192c0de81bb035e 0x3640df85b7036e 0x1e37386990dca))))))) (q (q (q (q (q (q (w 0xa940998a930d81 0x120c08e88bf08da 0x4dc3ee81d88377 0x47445f846d0376) (w 0x143451b85850906 0x16dc0db864b035e 0x1b742398667037e 0x35c36f82f3089e)) (q (w 0x1b943738681000e 0x1b6431a869901b2 0x113c36e84830a72 0x35c00387eb05e6) (w 0x1e37286df0d02 0x1c0be816d0351 0x16dc0db864b035e 0x1b7c34c80d9037e))) (q (q (w 0x35e4568200800f 0x1e543c582870915 0x192c26886df000e 0x1e34c80d9036e) (w 0x6a209bc0470fb1 0x12e42398137139e 0x6dc32581af023a 0x1a6406c81bf0b6e)) (q (w 0x1a0209bc6e7000e 0x192c0d78137163e 0x3640df85b7036e 0x13441fc41378d32) (w 0x1a6406c81b70c96 0x5b609b878b026e 0x1e520ddc0430fd1 0x5b422881d989a6)))) (q (q (q (w 0x3640db864b035e 0x4dc003849d0d32 0x36602481a8800f 0xb542c6413782fe) (w 0x8ae1768b4282db 0x1b7a152c0071829 0x1d3a179c1af026e 0xd1c520430d868e)) (q (w 0x1a642a7844887f3 0x1b7c1438c190d02 0x112600386e1054a 0x2fec235c52d0511) (w 0x1b9434c854f0dae 0x11b600386e1054a 0x192c0da830d0b6d 0x1b7c143869905e6))) (q (q (w 0x112400386e1054a 0x1fc40ee837485e7 0x153c36b817506f6 0x1b8c3c587950d32) (w 0xa9414386e50a26 0x26c20bac0070dc2 0x130415c89b909ba 0x192c2a18a750246)) (q (w 0x112423682f302ea 0x1b6435786df050e 0x2fec3c586e70c6a 0xa9434c854f0dae) (w 0x5d600386e10dca 0xa1e0038c010dc1 0x1e2a179c46b0a85 0xa9414381af03b2))))) (q (q (q (q (w 0x9044ee84a683b3 0x1a040ec864b02d6 0x1b541f78175023a 0xa945fd82f307ea) (w 0x153c36b86990dca 0x47600386e10dce 0x4740f080b91135 0xfd420086d50bf6)) (q (w 0x1e5437382f307de 0x1a642a786d717f6 0x1b9415285130dc6 0x1a02003c0070dc2) (w 0x1c12882591256 0xa943ca85130dc6 0x2de437386990dca 0x23e40bd8bbc800f))) (q (q (w 0x5d643a8b34823b 0xa22003c0070d31 0x150a0ecc2590fca 0xb7c259424187de) (w 0x3d42c342878986 0x14042d0836a854b 0xc3619b87ac85bf 0x2d6a1bac25d15d1)) (q (w 0x10844a9437b8fca 0x11ae3f2886c8893 0x11b63a288b10641 0x8f2246c1b70f1d) (w 0x2d920cdc19b0412 0x1f940cd42098082 0xc9c470419b84b2 0x68602081a0847b)))) (q (q (q (w 0x186a268c7e51569 0x94423544dd80ea 0xfd4058893c89df 0x22b4010831a8a1b) (w 0x13040914529896a 0x14e612c85548a5b 0x1f9405887df0a19 0x6240c884b28a1b)) (q (w 0xd4e1a683528acb 0x26aa2b7c03100b5 0x434068457182c2 0x15ee24184da8ae7) (w 0x8622bec3ef0c85 0x9f210cc1ef03ea 0x4ec4e845858082 0xf601e8b648b1b))) (q (q (w 0x15922c9c06504d1 0x1f945f9460f803e 0x190e11282888c6b 0x192e28b851d0e69) (w 0x1b5e39c83f50ded 0x1b6639c89c30ded 0x1b9e132826714fd 0x2eb23d6c17b1425)) (q (w 0x6d45b247dd816a 0x1fa60da87c48fbf 0x3723f5cb790a99 0x231a420c433072e) (w 0x5c069486d8092 0x21e61fa854290eb 0x38244dc2630bf1 0x22c630a820d159a)))))) (q (q (q (q (q (w 0x19aa45fc8170da1 0x148433749538f1a 0x7040d4495b8a4a 0x2d7c308497b82e2) (w 0x225421485ce9357 0x225446985d28853 0x1d403b85ca912b 0x4ec0d540778726)) (q (w 0x8943c248d3838a 0x2106420854c8f0b 0x16e201ec1b50079 0x2a724e6c5c707ea) (w 0x2a742fa49cf8082 0x279659b862c93bb 0x27ae30382630e65 0x18aa509c519135d))) (q (q (w 0xa3250cc6110c86 0x2c442045338a66 0x28860ea88fa9083 0x17ca4e8c13f13a1) (w 0x14643054987930e 0x59c5b24a378be2 0x15be0e5856e94ef 0x1822546c16711b5)) (q (w 0x7cc0984a938802 0x182c131873883e7 0x2c2e058865e956b 0x332592c0330199) (w 0xc222c9c0d10b26 0x19c0664b378046 0x2725adc4091687 0x55410e4b5f80ca)))) (q (q (q (w 0x225e44b872a972b 0x1b3a102c20508d1 0x8d44aa44698a26 0x8cc0ee8b8c92ab) (w 0x2f960148056973f 0x1c1a59bcb3701a1 0x42c2d34bed926a 0x192c11f4bf38206)) (q (w 0x148c28f8b50847f 0x2fde1fa872496a3 0x2b9e133826515cd 0x2fee36584b90d99) (w 0x2ff62fc82651789 0x2ffe53f822516fd 0x199a600c0670149 0x256e4ad86dd0a46))) (q (q (w 0x216436e851d0e41 0x300e13a828a90b3 0x301631585150c45 0x1f32603c1030bf1) (w 0x18de37586370d62 0x512375c00b17c9 0x2ac410e47cd82aa 0x2e565ca80a29563)) (q (w 0x20742a64c09846a 0x303607685f49817 0x255a121c16b0485 0x2ec1274c0f87ee) (w 0x304e0c481309823 0x305628f851b0cdd 0x19a260bc7970a99 0x169a60cc6f70a32))))) (q (q (q (q (w 0x2dd260ec0ed01ee 0x2b643134c1f8286 0x19e428c873895b3 0x307408085a89843) (w 0x19fc02086128203 0x18b44708626983b 0x309628d871c9847 0x309e36681b90b69)) (q (w 0x1842614c0ed12bd 0x2a743414b5196a2 0x24d43684a9d8be6 0x14643484c2b8cca) (w 0x3a42ff4c2d8cbe 0x30c628b86d0985f 0x30ce31185890c55 0x174a31ac0f70c69))) (q (q (w 0x172a61ac0f901e6 0x1cc261bc0f90212 0x30ee3398c398a32 0x30f62e785230bc1) (w 0x276261fc7110261 0xf0c36849d98082 0xf0c3484c418bae 0x29ac0c689e69887)) (q (w 0x17ac1e18738988b 0x310e62185d0988f 0x312639c84010c15 0x1b4a3f8c5170fe1) (w 0x172a4e7c60d139e 0x169207bc0f7020e 0x3ce07b85a901e6 0x1b5207bcc310d81)))) (q (q (q (w 0x17ea618c6f70a2e 0x1cc2625c60b0a2e 0x1512626c6e10a2e 0x1142627c6d317f6) (w 0x11343614c5192ee 0x1a32629c8170cfe 0x2e1262ac6f3089a 0x113c0c24c57915a)) (q (w 0x316643284b2830b 0x112662184491611 0xeca62dc2f9004d 0x2f8c6294c5d88ee) (w 0x1a4c05886f898a7 0x318617e841098bf 0x318e34485150d21 0xe42dc80b10b5d))) (q (q (w 0x1c82632c0e101ba 0x1cd2390c5130a2a 0x2dc1f34c678a36 0x31a628985c487cf) (w 0xdec3054c6b8b86 0xc8a636c6910e72 0xbac5124c6f808a 0x9b451a850a98e3)) (q (w 0x22cc51185ef0ede 0x2742136c4670562 0x319c39149d1824e 0x118423c47218e42) (w 0x319e390854c946b 0x1b42639c5130e61 0x146c38f446988d2 0xec263bc72f18eb)))))))))) (q (q (q (q (q (w 0x30943944c798562 0x31ee28d8724984b 0xdea63ec3a9125d 0xe0c0f84c7f83aa) (w 0x20c5c683af0142 0x87409f813083e3 0x17f2640c083173e 0x11ea641c95f089a)) (q (w 0x186a642c13f02ba 0x14843704c878a3a 0x14842fd4c898e3e 0xbfc5f74c8b8c06) (w 0x3a264c4cb0992 0x1a42007c0a3172a 0xb2c008497d92fa 0x263a165c05500b6))) (q (q (w 0x654183498f86ba 0xc1e0cc873e832b 0x6ea166c4610599 0x80c03b41bb8382) (w 0xc3e212830e80ef 0x28b2210c4211851 0x107c0a5473f83b6 0x107e13a874a8297)) (q (w 0x165a516c1f516e1 0x4841b0445988b2 0xd863f28bca8243 0x22f22cbc41b0c69) (w 0x3d43f4463584fe 0x215607a88548fd3 0x4d213fc27f0f09 0x9cc45741358fca)))) (q (q (q (w 0x1e16216881684e7 0x51a457c1271721 0x1f9450b4147824a 0x285e0d28a18917b) (w 0x2d5220dc41b0a19 0x109454d450d8092 0x48622e8120884b 0x90a22ec28313b1)) (q (w 0x9dc4cb42438fca 0x27661418784932f 0x2aba179c54905e5 0xa6c1ab4a19803e) (w 0x6360c6813086af 0x2d562db85170b89 0x18723f8c7f116fd 0x11343424a999532))) (q (q (w 0x18325c8c6e916e3 0x3bc2ed40ad815a 0x169a5cac61d0b72 0x21842aa4bcb81de) (w 0x2fbe38387050e12 0x2f2a4b0c9610b95 0x2df25e5c96101ce 0x4ec40a4b7d8326)) (q (w 0x1b6636c8706902b 0x1a12614c14116e9 0x18aa646c681076e 0x276c3924c6d98da) (w 0x30bc30f4c8f8e6e 0x1a12080c1010b76 0x16f24c3c693130e 0xc82617c71f0372))))) (q (w 0xa8c4e5423d847a 0x2c1e58385fe9397 0x9b22c6c1270b19 0x9b6511884f02ae) (w 0x308a648c50509e1 0x2b642d486190662 0xc238c4a 0x0))))
set_option maxRecDepth 65536 in
private def delta0 : List (Nat × Nat) := [(0,1805979736741134342),(3,1753174),(7,534850550051491076043279876240),(30,355820107844632593),(58,963870386016215063),(59,83568722632727),(86,702629717698109467),(107,129207784308911),(108,113811266068650),(121,83572548182049),(123,117661569572942),(128,123155772473377),(141,73751338014049648795418772),(142,1022419932166873240),(143,11289920813158069854226),(144,37783396502000237560561704),(145,122105197422654854925770786),(154,70730646769417284110114830),(155,129206509240495),(156,12470512451469814947858),(163,1035927981665935533),(165,544988886527975456),(166,13282196230454150496295),(178,70124486732194071539032209),(180,1835103),(182,914292853273387022),(183,8265069139324829949967),(186,544759812873980635490770903138),(194,1094503917570973879),(198,1067478468093370536),(202,16108069005),(205,309520977762821076142776508458),(208,2914864812664348262431),(209,100067437764751),(210,516126),(221,11745468561),(231,594274089419844137426158207116),(232,594282553892987441173482504335),(236,562985691509096480),(242,1089973926376063130),(243,8929260061856581927062),(248,65289927187904618030137497),(249,1103507265045233832),(256,129204428857486),(258,35968457975834282608156703),(260,2914878324013321764895),(261,517946396499173414),(262,95663820357678),(263,3800457151938784780310),(268,103916131229862),(273,4169256924873861890073),(275,1089992070801309908),(277,129208053096635),(280,36269877760486248263516184),(286,62569364289242712597422128),(287,16242098295),(288,121504424427580),(289,3948013091778883608607),(301,102816284008621),(309,12685099164),(310,8929305122594753274063),(312,64877494804539),(313,544971292731113504),(316,1094498417932353582),(317,4612167936026263920666),(318,409860003831472142),(319,4464621008333423632416),(323,1085496716705767594),(331,14794739153262386675778),(338,4612194960923368349713),(340,194621209362531),(352,8412710711340798935190),(357,53198934889711963091353740),(358,1094502817254269082),(359,119308287082633),(360,133606435250206),(364,103915862720668),(365,8523287566047081267248),(367,1094498968896454834),(376,103915862761628),(377,37783396511001936975593504),(378,8412701700842472407194),(387,131951059410991),(390,8486515704233438339277),(391,481935193277063238),(394,355825057190371342),(395,7969961829225159319755),(397,8412701699742960402574),(415,1094498968359354550),(416,1035927981598662798),(425,1085492868750647441),(427,1008923428546789520),(432,65892212976519090115174414),(441,8523422700980246069390),(442,4612194984015260246045),(445,562982392370028573),(448,1103511116020621519),(456,73752592532275843088703636),(458,29319661219454988008554510),(460,309521584070567438007828676663),(476,123159664853081),(487,1026944424662892697),(499,990912328639266973),(508,132506923425937),(517,1026942225773822109),(521,123160135155868),(522,4169401061505165950993),(525,73446855664506345412321311),(526,67707741924591246141472800),(527,292764765259038737),(528,436881601528569878),(529,129758144315579),(530,481935743771074586),(532,100065759207481),(536,1094477526137757862),(548,539798077787284976614615801878),(549,436879402505281550),(550,409860003831472150),(552,15705358563),(553,16242229475),(554,16242262243),(555,16443482301),(556,297137347494716228791800496162),(558,3210089279036695240729),(564,133054732361806),(565,517946946456313882),(566,72543814313632103021019278),(567,468430990793433135),(568,1035946125889749142),(569,7919616059),(578,1094498968963571890),(579,4612194984014522097681),(580,1094498968963571893),(581,1080990919330029743),(582,4612194960923368480800),(584,562985691509096496),(587,1080992019110232231),(588,128108541313192),(589,131957033337000),(592,563012083009732682),(594,4612231019410489835577),(596,436899747295928345),(597,563003285842837578),(606,8966135553749580988598),(607,170161290326065379612711287315088955375650),(608,122408351372412926619615298),(612,8855504637145870639246),(613,131957302050988),(614,130307833176236),(615,131957301805228),(616,98410317701162),(617,127005875372207),(622,963870386016665623),(631,851243555451494426),(635,977334451762331680),(643,1067482319471370445),(645,8929264583050610270409),(646,132505044115611),(647,1058466322915647630),(648,133605830852786),(659,122105935535646271603392566),(660,8670996659618042208458),(662,170157800778040553344717729201773397532706),(665,36574396769288180533166112),(666,4612231004565807792185),(667,544999334170386520),(668,4612231017210392879163),(669,977347647512674360),(670,4464643552723061112888),(671,4612122919273658318877),(681,1751936541212688390),(682,563016481593065532),(683,14315123789751604543522),(684,1823994135250616326),(685,1842008533760098310),(686,15089887040847405711394),(688,3318039),(689,3318043),(690,129206173704365),(691,1089973926376104090),(692,14499591248083033849922),(693,120897009716031642428686390),(694,113811198918822),(695,72845455256526777952116878),(696,1040455771153162409),(697,66497856761726133561598092),(699,123159664582752),(700,391843406298734618),(701,544997684231667760),(702,995357646566055968),(703,9039999095084496076970),(704,3579078213603831308302),(705,15052993570294320398402),(706,3357663238224448061471),(707,4612194960923368357905),(708,66527366463550),(710,8929061902373466005673),(711,414381198463688735),(713,544749838682580024830702329996),(715,3579078210304491118609),(716,3579024168757156331537),(717,102266997989527),(718,4280162597888548659282),(719,133605831188693),(720,133605831123122),(721,3948026620722459328591),(725,1080993118353596618),(742,8966104026902922125513),(748,963853886832238615),(759,8855477612254001307846),(775,129204495949967),(791,544997684231815238),(794,463901001410535438),(795,539769061058762446553242501160),(796,1040432681274695830),(801,4464404833902378016800),(804,972895731106570441),(805,16241320023),(807,1094503917571219669),(808,27505977261037230997348369),(809,8006855317922267128010),(810,8560329705972183711912),(811,1089973376687325334),(875,119854821285981),(876,1008926171352203296),(877,15369683039),(883,6973711533059362496566),(885,62871558931740610635374734),(893,8080642289268698595479),(894,1008905284121591904),(912,16242229367),(925,1094495120471548102),(926,968388282986971311),(927,8966135536155247419546),(928,508960089509019718),(929,125359158403281),(930,113813011112078),(931,1058460275534569670),(932,1040455772025569454),(933,2398355983548618637329),(934,8043618151645263175702),(935,129207784571087),(936,932357836364963985),(937,56523849531263103133171773),(938,4169256928722756567057),(939,4464643554372395474999),(940,8264979067335235330075),(941,1094503917638443206),(942,1026940026482163865),(943,12215238719),(944,1085496717980852429),(945,3468280637427441385486),(946,1080943081916342302),(947,8486326530506415726742),(948,1058466873409683663),(949,4464643554372395474969),(950,100615380738099),(951,8855477612254001168582),(952,1094495670428688586),(953,1026940026280878283),(954,8412692695292820635790),(955,1026937277166215368),(956,114363102486726),(957,1026937277300465809),(958,584376615431939793531317059724),(959,1035945575932575886),(960,1058448728514674830),(961,1094477526137757846),(962,2914864812663677116438),(963,1491007),(964,102266795728959),(965,15436791927),(966,391843406298734606),(967,562985691509030944),(968,123709353738286),(969,12214788183),(970,14362787959),(971,15436529783),(972,8855198355534348337206),(973,120960977551503),(974,292766414593564689),(975,120960977592518),(976,1040440377856114857),(977,67707557569739948162424879),(978,1080965627274182828),(979,123154966519841),(980,3948026620172099510298),(981,1013423728900579470),(982,103366643802269),(983,4353868498943659786262),(984,133605830893746),(985,4169256928722152669222),(986,4169256927072885227558),(987,118211527385238),(988,4464643552723060965414),(989,129758144102575),(990,436897547668422673),(991,4612194984015730270287),(992,4611978786491987329056),(993,1044962122311065775),(994,292766964349403167),(995,292766965087731744),(996,14631485535),(997,86322065391674),(998,126455515504777),(999,8412728729038447321295),(1000,1040449725382910154),(1001,1026944424327389391),(1002,778304),(1003,14362312799),(1004,14362984543),(1005,702630265642000443),(1006,8412557571358597644445),(1007,292759817121046542),(1008,14362312823),(1009,113261912449102),(1010,516155),(1011,117659958960158),(1012,292766964282286097),(1013,7919616065),(1014,1040432131183337622),(1015,819708462857895969),(1016,963869287847886967),(1017,14315123807345938333762),(1018,98967590600828),(1019,117660227395642),(1020,14362271774),(1021,1013429225385042039),(1022,7986405406),(1023,12214788126),(1024,96218677297307),(1025,12416393279),(1026,120960977592474),(1027,1040432681274720431),(1028,111607611670570),(1029,133606032556210),(1030,16309330098),(1031,7933050325029493072014),(1032,103366643826843),(1033,12617998514),(1034,8670811988390934077609),(1035,28412671625756449282711574),(1036,1062978718233223343),(1037,16241320000),(1038,12214788160),(1039,123157517099104),(1040,133055269232704),(1041,1094504467595583658),(1042,1094503917571162290),(1043,1040449725382910094),(1044,14832607381),(1045,117659421892654),(1046,13960339654),(1047,102266259095598),(1048,12483674175),(1049,113261375381550),(1050,120960977617103),(1051,1044962120432017583),(1052,1040432130981970062),(1053,7896143326083057901743),(1054,85766269542459),(1055,123702105399360),(1056,1967626492090249233019706968113183),(1057,1425471),(1058,14630715487),(1059,13825409119),(1060,14362280031),(1061,1089999759597133854),(1062,8855495622802609111210),(1063,1040455773166624934),(1064,16309330130),(1065,113812004274351),(1066,3468280645673778593809),(1067,8892375592454766067885),(1068,133056343752823),(1069,1035930179346415643),(1070,72543814295617704243101838),(1071,1085492868750647503),(1072,123159933321309),(1073,129206173802669),(1074,131957301846188),(1075,1080987070167130256),(1076,4611978786491785805853),(1077,1022381993579307046),(1078,113811198918825),(1079,792727553399988360),(1080,544997684567400528),(1081,12416630957),(1082,8117414163180929892500),(1083,563013732679901276),(1084,563013731606028348),(1085,806209212270927970),(1086,797171222059499534),(1087,113812742193233),(1088,102816753819802),(1089,8523422700980582056135),(1090,3947882487389488463886),(1091,1049405241550602296),(1092,7852679198),(1093,8523413693780991590574),(1094,563012083009683516),(1095,4612231018861203963954),(1096,1008927826727501980),(1097,797172872333721632),(1098,10201014327),(1099,1053944579064004651),(1100,563009333156601885),(1101,7600761188634916823101),(1102,563013731605774365),(1103,1085485721589465289),(1104,128100688822320),(1105,851216067862134832),(1106,15772434587),(1107,1058466322848465038),(1108,130300517253180),(1109,8670879535235095822396),(1110,15772434575),(1111,8966171564952333508777),(1112,62266099600464606927257622),(1113,125908511481958),(1114,66524279136286),(1115,427877702755090464),(1116,130299711848496),(1117,1040451924875927694),(1118,73753441105024531137265723),(1119,510067567428432247008644030486),(1120,8412692696942356586638),(1121,797205857883873312),(1122,103915594293390),(1123,96218677321870),(1124,1058466323049865370),(1125,4169392038360845123601),(1126,1080959577744744497),(1127,1080943079768596527),(1128,544757696257672149703024877708),(1129,824254950418817166),(1130,1067464173972308110),(1131,68917073721256414755258518),(1132,4464643554372999766072),(1133,102816283967549),(1134,1094495120404332698),(1135,1013428127551529110),(1136,563012083009585200),(1137,1040449725315760270),(1138,8412710711340798976150),(1139,13960339611),(1140,968388282987135177),(1141,8412728729038447386839),(1142,111612242813070),(1143,1058469622188753101),(1144,118211594494102),(1145,1026944424662982860),(1146,4612231018861204095058),(1147,4464643553822237147200),(1148,12416557208),(1149,32989308665882),(1150,1026942225236975816),(1151,1026944424931451080),(1152,1058472919918108847),(1153,563012083009536042),(1154,120960977617099),(1155,14765744338),(1156,133605428519127),(1157,8486475169637500305608),(1158,544997684567400496),(1159,124801818386506),(1160,563012083009781840),(1161,3948031106177258872846),(1162,1022381993579307078),(1163,126456253759655),(1164,1035928531555958934),(1165,4612167953620597465117),(1166,36574175471427834958241839),(1167,1094477526070509718),(1168,1013423729169260689),(1169,1094477526070542490),(1170,508966136822759441),(1171,134702725243058),(1172,8375384821547146109007),(1173,133603280773303),(1174,1040450275608510671),(1175,119311374598343),(1176,113812742299790),(1177,1094495120471548054),(1178,66526762221623),(1179,1094498968963555482),(1180,292766414593589277),(1181,1058466322915647686),(1182,601692660903777071975251804186),(1183,6715398548333900587023),(1184,8855202846491604951089),(1185,1094498968359362743),(1186,123617277192009961460531234),(1187,66528171769918),(1188,64877696344126),(1189,127007620407462),(1190,8486331036855090659496),(1191,1022381994384711762),(1192,109412682498185),(1193,67706560945655459191447566),(1194,65288746528717261354746001),(1195,3948017612972643049501),(1196,481939042305957930),(1197,126458199982199),(1198,2914864804417272758289),(1199,3468253615829677219862),(1200,702645114417455128),(1201,1040449725517127830),(1202,63228227543102),(1203,517965640033116191),(1204,1099011914909311159),(1205,824256049930616982),(1206,120410617757883),(1207,3579091732100301447185),(1208,28412671625748202878320657),(1209,508960090113040416),(1210,7453250304037310570638),(1211,1094503914618151066),(1212,1085494518957400233),(1213,842269349196734606),(1214,8264979098121628237856),(1215,4612122919274396975136),(1216,66196141802114401211973664),(1217,126455716888743),(1218,9039940540592490430638),(1219,67706708789827878559105056),(1220,8855495625550381531290),(1221,1085496717980950733),(1222,133605831114962),(1223,7784949388054045876253),(1224,69521536631065378811396296),(1225,896278454763905098),(1226,563013731270271005),(1227,436884902009831455),(1228,114906549289064),(1229,5571353593511147724826),(1230,1094498966547349654),(1231,67707778953249512037597367),(1232,8486475169637231820950),(1233,4612231017210325770269),(1234,8966176092744169717970),(1235,3468402267056396263455),(1236,11677909086),(1237,927841582420713487),(1238,1058470172011749578),(1239,64877293453343),(1240,8560329705974331457736),(1241,37783396267791062208323609),(1242,1040450275608436886),(1243,133606502392039),(1244,15839617250),(1245,4464548950739855573017),(1246,8966198612941531087050),(1247,119858445148206),(1248,109962371203209),(1249,563003285842886688),(1250,3578947591070816616470),(1251,563003285842837530),(1252,8855495625552529318092),(1253,118761684787223),(1254,981863890114289680),(1255,510078448867744035730327076895),(1256,8929264565456276480169),(1257,120960977658069),(1258,1094478076094898330),(1259,120410483581073),(1260,355810211233259542),(1261,63228831580222),(1262,47151464560656416111845390),(1263,698105774689484831),(1264,65289927034733297868169242),(1265,562999986703556637),(1266,119853277749278),(1267,1094504467595583690),(1268,950311204596441162),(1269,1080949679992610877),(1270,563016481593196636),(1271,4381532822761387020943335354916938),(1272,8929206035155875692742),(1273,1085494518957662409),(1274,968374535332282392),(1275,8966203116541158547657),(1276,972895730301067417),(1277,120960977551517),(1278,129207382007965),(1279,129207382007995),(1280,1040450275608510665),(1281,4612231017211802509404),(1282,1094495120404332701),(1283,129207784521915),(1284,129207784669403),(1285,127008761258150),(1286,64877696245822),(1287,833201669352685600),(1288,16443408573),(1289,544985586852093983),(1290,129205234262173),(1291,819690870336127006),(1292,8929210537654111912079),(1293,950371128114380891),(1294,73450729886136926427529384),(1295,71636529436903901433528456),(1296,98410317701146),(1297,1044962122311327951),(1298,113813011087505),(1299,114363102478481),(1300,1040449725382910150),(1301,127008023118031),(1302,103916131229846),(1303,8412701696994047139994),(1304,1058472920455176334),(1305,990912328505090250),(1306,127008962789574),(1307,100066028085276),(1308,1026942225639629000),(1309,13893156945),(1310,1094503916765667511),(1311,129206576603278),(1312,129206576603281),(1313,73451135912689123112706255),(1314,118211460325577),(1315,132505581248713),(1316,133605830336563),(1317,1094495670428672207),(1318,120410416423054),(1319,126458199261246),(1320,1026944424327372998),(1321,131957033476273),(1322,73451099037217024275710150),(1323,1103513866007642316),(1324,8892389100502855794830),(1325,6863008519275973943350),(1326,113812809629815),(1327,103366643802266),(1328,770149624362426382),(1329,1013428126947156118),(1330,64987511112390551941013536),(1331,1058448728716075162),(1332,4612231007314720849945),(1333,1094503917571096746),(1334,68010231737541454230691894),(1335,114363102478511),(1336,1026924631440031901),(1337,4169256928723025125408),(1338,4612230989720588820512),(1339,770151273629868046),(1340,1026944424931295389),(1341,2398355985747708993565),(1342,102816485294234),(1343,819754099772031030),(1344,1085463728873414798),(1345,1085463729074946190),(1346,113813011087535),(1347,119861331804371),(1348,1035927981598785678),(1349,1085463728604979342),(1350,102816283074603),(1351,64877494804511),(1352,62871485144761566481203340),(1353,8928926761944420720733),(1354,544999332492337208),(1355,1040428282691272873),(1356,65891069336933316285415453),(1357,3948026620722459303962),(1358,539798077934701286174904016910),(1359,8523422699330979070151),(1360,121509928083611),(1361,508942495175229454),(1362,486447590205251631),(1363,118210788769881),(1364,752135225852944398),(1365,8412701705241055846598),(1366,118211393167510),(1367,8929210537655118815386),(1368,55617339886177951920021546),(1369,133055739773139),(1370,85769960562749),(1371,2398355985747641892881),(1372,71335035919336430667890831),(1373,1974367),(1374,126458401571015),(1375,4612230989720387510320),(1376,129207784317098),(1377,129207784546474),(1378,113259361722383),(1379,508963937799503889),(1380,15033565217),(1381,1085496717980573866),(1382,113253993013263),(1383,1089970077414260850),(1384,837768498281513018),(1385,96768768688283),(1386,4243188036150669582362),(1387,846779546095444138),(1388,1080943078694838302),(1389,4612231017210728382493),(1390,4243233078744281899050),(1391,6899915550115629490349),(1392,133055739805907),(1393,6973711533609856630940),(1394,4612194984014454849553),(1395,851283145185796126),(1396,4612194984015260254237),(1397,4612194984015260295197),(1398,98967590600768),(1399,1085463729074946203),(1400,16174022720),(1401,3579091739247462580241),(1402,1040455773099507878),(1403,1094503917571063974),(1404,1094503917638443174),(1405,102816753819818),(1406,101716571013289),(1407,121510666354899),(1408,842269349196808334),(1409,833262149740863630),(1410,119857237205085),(1411,1008892088639234076),(1412,981868288160776281),(1413,6863008500583537827867),(1414,8043483031011857203232),(1415,1094495120403939471),(1416,8633639238577267539998),(1417,100066027626524),(1418,119858981978175),(1419,121510666248348),(1420,72543592520302671315025980),(1421,1053911039865626654),(1422,972895731106365592),(1423,102816149790865),(1424,1026944424327389329),(1425,13960339627),(1426,66498483964537087903039633),(1427,103366643761295),(1428,12416573609),(1429,4464621031976145002543),(1430,1085466478122246174),(1431,544998782937980990),(1432,69823878640316744065187990),(1433,100061866868766),(1434,990912328639144093),(1435,584374197137547170308611612812),(1436,1094503917571219657),(1437,8523233530552564129959),(1438,6863017556719449718934),(1439,8892398125847945208020),(1440,8892393620047616409769),(1441,66498779112442267255906444),(1442,72544072590563283458965672),(1443,16174022686),(1444,1040455772025569327),(1445,1080981022584717456),(1446,11812593830),(1447,129208119345182),(1448,129204831051806),(1449,129200737411102),(1450,117657408823312),(1451,1008921775722152029),(1452,8855364996965891448886),(1453,66196547657538609962229900),(1454,65288783476248604570755208),(1455,55617266144289887205113992),(1456,64877696131103),(1457,4612122919274195460125),(1458,292760367212609550),(1459,508942495779250208),(1460,64877293592638),(1461,6825858292964244324381),(1462,73450914556265487358607560),(1463,1925349),(1464,67706708519610247891116054),(1465,11812593819),(1466,1080990919329906854),(1467,563013181514416158),(1468,532543),(1469,8265069165717538734161),(1470,8855504637700055998634),(1471,98967590600824),(1472,508965587134185520),(1473,1053904440580898864),(1474,1058472370632253582),(1475,1089988765688963158),(1476,8486448143087906242624),(1477,539796867865386212505317269533),(1478,968375087236792473),(1479,1094498966815842487),(1480,67707889516557680544833558),(1481,8412728729038313152669),(1482,981868291314892833),(1483,16242221173),(1484,124806650757288),(1485,8412557571359201657000),(1486,111613048217770),(1487,1094492919233421465),(1488,1099011914909573335),(1489,123615100178952994213257234),(1490,990912328102273181),(1491,4612194984015327404061),(1492,129207314825403),(1493,8929246549407895470222),(1494,68915671624569631903293594),(1495,842273747780321437),(1496,1094478076094898346),(1497,851249056633938012),(1498,508965587134054430),(1499,133606165790750),(1500,102816283967631),(1501,127001244287006),(1502,8375664084311025746090),(1503,133605361377451),(1504,66801232180508277658476742),(1505,8154447287659701821638),(1506,927840490828922958),(1507,32989308600346),(1508,981870484633411611),(1509,702645114417455135),(1510,481917598943272974),(1511,486447588594638895),(1512,8892357580805304287377),(1513,3948017612972643278879),(1514,85768014356507),(1515,13825204315),(1516,6862891406993494630427),(1517,1008885483583037465),(1518,3947868970543292342289),(1519,8966144560948835467414),(1520,1094495120404390089),(1521,516143),(1522,7674566196924947480712),(1523,1035911484024561697),(1524,1099011913835569335),(1525,4464648029931456340016),(1526,1008859099397865527),(1527,8929233057849191170108),(1528,6936696433977169379421),(1529,702640713217089569),(1530,644064778452729887),(1531,1035883995898552411),(1532,1080993118353318063),(1533,8855491110951476633678),(1534,62266653421680964301078556),(1535,6715425585332478287929),(1536,65289853400915678606860424),(1537,292766964349526048),(1538,15436013598),(1539,7600761173241754034209),(1540,7969817691493806317718),(1541,100061866885182),(1542,702614872478982175),(1543,3948040130970779901981),(1544,120409074057386),(1545,1026919682966642856),(1546,126456051982451),(1547,126456051777598),(1548,119858982215770),(1549,123315045737123898500644930),(1550,927843781712404495),(1551,8855477611151536537768),(1552,12214829175),(1553,72544183180924942211735582),(1554,1089999768120123498),(1555,8855364976073895190575),(1556,8855477611151603654824),(1557,927841585105322046),(1558,102266796171322),(1559,8855473062466562695215),(1560,119861129699418),(1561,126450145935390),(1562,83569393541151),(1563,83569393803297),(1564,131949382205495),(1565,131953610121328),(1566,1035927980054863896),(1567,1080962878159519856),(1568,927825092632322126),(1569,837753100084912186),(1570,1094503917571096749),(1571,83571206004825),(1572,85769960824925),(1573,117658214129692),(1574,131955757604976),(1575,8855491110949261787196),(1576,8966153572544257908890),(1577,539804123670748112884112547862),(1578,72543592795024993336680470),(1579,1058472371437617359),(1580,8855495616205539344554),(1581,8154384211972057055372),(1582,8523418197380820164758),(1583,981886981669904411),(1584,1008927827197329617),(1585,126456320417850),(1586,4422025850815476087144288507650070),(1587,133056342769726),(1588,79172824096784),(1589,133050571612176),(1590,102265051349042),(1591,114363102445713),(1592,129206509420689),(1593,131949382230128),(1594,1080990362393010288),(1595,1090003066655006832),(1596,1040450275608486038),(1597,126452159668339),(1598,119310837670039),(1599,806213056735731741),(1600,601708682971461231134605934745),(1601,65892212976519090115174422),(1602,1040455771018895529),(1603,117655731068958),(1604,1080990368768385136),(1605,1035945572509343772),(1606,8265105217604838694970),(1607,1089997561983123518),(1608,4612231018861204095026)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready0 : fits4 (runProg 6 (evenMask 217) (s2563730,get4 s2563730 0) prog0).1 delta0 = true := by rfl
set_option maxRecDepth 65536 in
private def bank0 : Store4 := carry4 6 s2563730 delta0
set_option maxRecDepth 65536 in
private def prog1 : Prog := (q (q (q (q (q (q (q (q (q (w 0x184c3128a990bd9 0x280650082a09533 0x2632649c06d13b1 0xda44838c958b3e) (w 0x32660d78bcc992f 0x25842f680fb0b51 0x323434840fb9796 0xa8c09987b892c3)) (q (w 0x2f545e4861c8f73 0x32360b881309797 0x28fa64dc13b1699 0x2c3a51fc2eb18b2) (w 0x2c3e5df81a915a6 0x1852100c0430401 0x91a61bcc35186e 0x1cfc2884c5984ce))) (q (q (w 0x7844bb8c9d88a2 0x7843b3891e993f 0x2c3605a8b0c8ecf 0x12cc190819110c9) (w 0x5fc17580490352 0x328e12c89ba9943 0x327a2b9c0290ae5 0x9643474ca5816a)) (q (w 0x32a60228b84994f 0x1542655c0b7145d 0x200c5c64cad885e 0xedc1e186990ba6) (w 0x29de53b824e995f 0x6dc2a6852f09b5 0xedc1d780069963 0x303430a4cb3876a)))) (q (q (q (w 0x20c22485ca981b 0x434065444980da 0x40c07c85ec996b 0x3e430c4103981a) (w 0x3e43114c0d8d2e 0x2d40814cb78d42 0x1a6c3d486969973 0x162465b47a98d46)) (q (w 0x284167809c9977 0x32f60058056859f 0x1c8265fc897178d 0x266c4f04cc19246) (w 0x2c43f28433076a 0x278637b86910c56 0x330e4f083f50e71 0x2682662c2e70efd))) (q (q (w 0x11c41b7829b06fa 0x30140d2854c9343 0x9345658ae2998f 0x2b52571c181049e) (w 0x1a9c34c85f50156 0x1e2c2a68ad584ee 0x111c47b4cc9993e 0x1a9c34c86a306be)) (q (w 0x1e2c54748f78d42 0x23de64f878b11ee 0x6a2665c843149d 0x118c0988ccb038e) (w 0x12c44568acb175e 0x32b466488f70302 0x23de64f8453198e 0x1a6c37a89670da9))))) (q (q (q (q (w 0x1b566638c9f11ee 0xd247bc7211351 0x9c54081c30672 0x1a5c02488530642) (w 0xf740bd82d505ae 0x17d435183f70156 0x15342298ae304ee 0x1c846638cad11ee)) (q (w 0x25fc43d8cae806b 0x1a8c22386ab0a0a 0x9de13b86a10d4e 0x1aaa1eec0431501) (w 0x21ee39089c3151e 0x4ec4b3c1c30261 0x177c01b81ad0352 0x25fe036808301c2))) (q (q (w 0xad4429886d12cd 0xec41b7829b053e 0xed41e1897f075e 0x331c656827710f6) (w 0x5ec5d787210daa 0x23da01ac03511ee 0x22b40c08ac10352 0xd664f803508a6)) (q (w 0x14546638a8f0d35 0x1a9a01ac0350dde 0x327213bc6a113b6 0x1b560f0824f02fa) (w 0x19ea43dc5890ddd 0x319c4bfc7e516f2 0x2b8e4bf854c9353 0xfd464ec25905e5)))) (q (q (q (w 0x14543508725198f 0x332601a8ae318c6 0x12ca665cc630a99 0xbac09b8a6f09c6) (w 0x71c64d413782fe 0x5fc56080d689c7 0x21e41428a9481af 0x19ec34786930a0a)) (q (w 0x1f9443d42858fca 0x4ec0d348798d06 0x332443c487b838e 0xfbc0ba4035806a) (w 0x94444e85430bea 0x1a8c223884314be 0x1a84390854d0d4e 0x1a9c28280350456))) (q (q (w 0x5d66338b790d56 0x2b8a296ca750a59 0x293a0bac72102ea 0xfa41b48c9f12fe) (w 0x1c9201ac03502ea 0x318c28a86a1193a 0x5d464f854d113b 0x25fa01ac03507de)) (q (w 0xd60ba8035193e 0x1a6a0bac85f0639 0x2a565bc81a515aa 0x153256acb0d0069) (w 0x268c2e94a95952a 0x176c62385e7160e 0x2d454a83af0106 0xed43908035085e)))))) (q (q (q (q (q (w 0x32ba4d1cad50786 0x2bbc5cd854d16f2 0xdbc14f802109c6 0x1c8401a8ad51346) (w 0x323a14fccad11ee 0xa7c43c82851386 0x143422489a0850b 0xa141db83c3000e)) (q (w 0xa7c65688f7006a 0x10bc2398986850b 0x2ec4d4429f816e 0x1dfa142c035050a) (w 0x15fa224c0230036 0x7842bfc9690042 0x21e62288285006a 0x145444e8bf70ddd))) (q (q (w 0x21e643c8ae3113b 0x1e2c00383b7053d 0x325c43c80350176 0xa7e142845110f2) (w 0x9bc0938afb1439 0x8405a881310c6 0x153243cc1e10046 0xa7c43c8831113a)) (q (w 0x296247bc035050a 0x261e011801b0042 0xa7c656803511ee 0x242c26f850e91ef) (w 0xf9420c829b070a 0x12cc2618a4f06d2 0x8c00d8021016e 0xd421788791062)))) (q (q (q (w 0x23dc142829f195a 0x32b401a829f130e 0xd44218cba806b 0x1a8c56e8696850b) (w 0x186214fc6a70d36 0x1874312884b12b2 0x104214fc29f01f2 0xa7c2c9884b8b3e)) (q (w 0x16c228834d068e 0x8040b3817302f6 0x3941ee80290086 0x72465b8103186e) (w 0xa1401a842f1592 0x7245b94173995a 0xd421781731592 0x1a7a0b9ccad050a))) (q (q (w 0x2f4214fc62101f2 0x21bc5ad805b0016 0x7241ee80290086 0x30dc14280e5195a) (w 0xa7c081842f1592 0x40c05b803502e6 0x1aa201ac03502e6 0xd1c4eb41738fd6)) (q (w 0xd43908172850b 0x5ce01a8172869b 0x1bdc31580f91985 0x106e12c841a8b27) (w 0x5cc3c58c9f0b25 0x5ce1a680350d52 0x2f7c174806d117d 0x196c38c878b11ba))))) (q (q (q (q (w 0x2de41a681730a9a 0xd4354862b01f2 0x18ac07c89e082e7 0x2de437b83f5149e) (w 0x164e01a86a90e72 0xba402488dd0efd 0x9c613886908cb7 0x70c228848916fd)) (q (w 0x1e2c46e8b0f05da 0xd3436a859304e2 0x1aa4656817309c6 0x1db447d4173806a) (w 0xd9c3e942718512 0x189421586de869b 0x187421686c28913 0x8bc20f459397ae))) (q (q (w 0x1db641e87c68dbf 0x2caa43cc79d0c15 0x7843d048bf8972 0x1c445cb85368f43) (w 0x10b436348f78e1a 0x10b436446c78c42 0x3c42eb49878c46 0x189c21686cc9347)) (q (w 0x6b40ac8c8c9353 0x10b42eb49d78356 0x109c31149e18b96 0x109c3164a1d8dde) (w 0x109c3764a4f8df2 0x107c2dc4a598c42 0x244e4898612952b 0x10ac01b8045119e)))) (q (q (q (w 0xba4003877f0faa 0x84c3d848cf8862 0x85c093851095ab 0x20ac56a88cf028a) (w 0x196e224865a828b 0x5162288489028a 0xdc02288cd1225 0x1c3bf87d50856)) (q (w 0x196c3b382e91056 0x93a0a2c1450912 0x5143ec465b82f6 0x233e2488612828b) (w 0x8843ea83070856 0x1f5c415894d000e 0x13e425984cf024a 0x315c654801d07da))) (q (q (w 0x3314024844912ee 0x5a40a2830d05ce 0x10b436941458fb2 0x18bc423430d8c5a) (w 0x26a44c382a3088a 0xf9420182a10556 0x23bc479873b05da 0x21440b48c9708a2)) (q (w 0x189a0a2c14506d2 0xc72415c6f3084e 0xf141d488ef8fa6 0xeac528491382d2) (w 0x1a0a4a6c16906ca 0x293c54c84270eda 0x109c2e5476d836e 0x120c3b54a518bb6))))))) (q (q (q (q (q (q (w 0x13ec28188450faa 0x164c50e8547129a 0x20c5288a591056 0x23ba528c1450f92) (w 0x23be0b483650756 0x20ac50e862f1089 0x23bc1d68a998546 0x111422882eb1226)) (q (w 0x1f2452c859314a2 0x14dc42248ef828a 0x194a29bc3b50a06 0x237c1b282a105c2) (w 0x1f244778a5902d2 0x1a40694653828a 0xc2408784cb0326 0x20ac072843f0eda))) (q (q (w 0x3ea489c1690faa 0x9ac3b681d11812 0x244c221840f0606 0x26fc0ee8013008a) (w 0x239c19087d50ece 0xb843298a6f1232 0x5a446f83650542 0x1f24477882b14b2)) (q (w 0x14dc1d741d1828a 0x20ac3a781d109f6 0x5143e488ef143a 0x1f4c1b288d683a3) (w 0x2a6418e426b866e 0x744222845105d6 0x1f244778a5904d6 0x5142c98169028a)))) (q (q (q (w 0x1b742158622828b 0x1b84215862683a3 0x194e05d8aae8a6f 0xfb41f5840306d9) (w 0x1f24174844902d2 0xf921b6c7d9028a 0x109c3124317862e 0x4b40e946dd8de2)) (q (w 0x29bc4908ad30fa6 0x8440781e7118e 0xfac1b180bb0036 0xdb40a28169106a) (w 0x280c38c46e185d2 0x1c4438a870f0e36 0x239c37d831c8ecf 0xba41b68169087a))) (q (q (w 0x1d9c15046fb8dc2 0x101420186fb11be 0x5140b486e107de 0x10b436746e186da) (w 0x189421686ca8df7 0x1bee37d86288edb 0x1f5424185050ed5 0x151c04189e1108e)) (q (w 0x1bec18689a906da 0x1dae3708987028a 0xd7442385050b39 0xc341b6876b08e2) (w 0x261c3b681450df6 0x114c4d6436d8dc2 0x16ac1b6814505da 0x514229836d05da))))) (q (q (q (q (w 0x287459589be86db 0x1ee40d646e18faa 0x1242a38b230646 0x120c2c986e11332) (w 0x293c25c8a1d108a 0x1b861b686dd1056 0x1dae37a84270c51 0x12bc19b88d5099d)) (q (w 0xbac3a788ad114a 0x5a41b685930dc2 0x18ba0a2c14508a6 0x5ac5b2436d8546) (w 0x1ee613185448dc3 0x512407c94d0759 0xfaa0a2c1690a9e 0x28ca46ac2e50176))) (q (q (w 0x1f643e488d785d2 0x10ac3dc85ec91df 0x122425c80070faa 0x1f5c15082ad1276) (w 0xfbc2028403080e 0x1f240b4853711de 0x153c0a287d90db6 0x28d42f747b982d2)) (q (w 0x1ee451581448bdf 0x309c5e6867e91df 0x1db44d48c23085a 0x11543b74913958a) (w 0x184a3b7c369074a 0x11e24a6c67f085a 0x22860db81451142 0x44c26589c1143d)))) (q (q (q (w 0x6c00a89130612 0x2354172865707d6 0x228415783ab0542 0xd8c22a848b1066) (w 0x1ee40a2890706d2 0x1db425c87d50d8e 0x23bc0b4830d1352 0xf243b789069143)) (q (w 0x1ee40a288a10886 0x1dbe0b488ef0d8e 0x1bec450c44511e9 0xfac1ae8369114a) (w 0x1ee42a382ed07ca 0x211c3b788ef061a 0x280c3b6476f91de 0x244e37d88471352))) (q (q (w 0x244c4ccc94f0b55 0x1bec1ae83e10a0a 0xa84157873b075a 0x1014201830d11e6) (w 0x1b1c423876f07de 0x1ee40a281690a8e 0x161c341476f91de 0x23bc3b785928f73)) (q (w 0x16a23b7c1690a9e 0x274a477c5b5085a 0x1b1c2c982a10806 0xd0c1a783490fb2) (w 0x13621a4c76f02d2 0xd8c4198b21060e 0x115448384b90916 0x1b1c19381450eda)))))) (q (q (q (q (q (w 0x5a43b783491352 0x22921a7c5930fb2 0xf941f5835d129e 0x211c282834f05da) (w 0x1bec2c98547061a 0x10f42c987d91212 0x1f4a1a7c76f02d2 0x10ac309483386c6)) (q (w 0xd8c49646818d02 0x1dbc19b87d311e6 0x51423388b302d2 0x9b445088449227) (w 0xd743b583490a8e 0x119c45988f3125a 0xd3c0b4876f066e 0xd3c4898a4f028a))) (q (q (w 0xc9c47084889143 0xd3c1a285a9037e 0xd2429b87d50ede 0x244e0b480070856) (w 0x27244a7c35d129d 0x18a428289130ed2 0x151c00388490856 0x5a43b7834f066e)) (q (w 0x22843eb83490f92 0x24b43e78ae08693 0x10e40a284671166 0x1f3a450c76f02d2) (w 0x5a445087c90db6 0xd261a4834f0ede 0x23cc450c3651259 0x51423388b30fa6)))) (q (q (q (w 0x5a43b7834f066e 0x1f3c52541458692 0x5143e486db0fa6 0x1dbc0b4834f0692) (w 0xd262b889d0828b 0x514308842d0cc9 0x2ec52f8748869f 0xd8c46a82a1055e)) (q (w 0x94412c894d120e 0x141436381450a82 0x1db425c87d9108e 0x23644c3442d9352) (w 0x151c22a842d0edf 0xc34282854f1352 0x211c3ea82250df6 0x14ea216c34f02d2))) (q (q (w 0x39445b453b8a8e 0x5a412c853b0886 0x253229dc2250a0a 0x10b429d88b793fe) (w 0x1bec423830d0faa 0x75c447453b869e 0x6fc55f88b6911f 0x241c1b18b2111de)) (q (w 0x153c42389a90faa 0xd3c36387d902d2 0x10b6186842d0a76 0x10ac333453b91ae) (w 0x18a2333c1450c22 0x9b447b48b78856 0xed4479845f0e32 0x167438648d582d2))))) (q (q (q (q (w 0x1f4c38a8b970e1e 0x1f4a2cec35d06c6 0x1da44e4836308be 0xc5a477c3370686) (w 0x23bc22a826d0b3a 0x14ec19b834311aa 0x22da18bc169085a 0x14ee3eb8b870a0a)) (q (w 0xc5c2cec2e90ca5 0x8943ea442d885a 0x10ac31483990ca7 0x199c21680070d02) (w 0xc5e18b88490fae 0xe662db842b0b51 0x51430884270cd1 0x120c3ab87d4884f))) (q (q (w 0x20ac136842d943a 0x164c3e485471576 0x1dac4228505084e 0x28722dbc455062e) (w 0x1f42340c4b910e2 0x22de216875785d6 0x5a42a3854f1056 0x141421385930f92)) (q (w 0x293c2db876b108a 0x23cc0b445b7862e 0x24b246aca590f92 0x1f242a3826d129e) (w 0xc5c46a85930ed6 0xd0c19b882b085a 0x151c42285050b6e 0x109c3b5859302d2)))) (q (q (q (w 0x109a18bc317149e 0xc5a107ca1d041e 0x235c3ec442d9212 0x5a4220842d0b6f) (w 0xe6408885ec91df 0x5a42a588cb10d2 0x153c29b844301ca 0x894003842b0fae)) (q (w 0x199c42481690faa 0xd1424383988a97 0x14dc3ea854b064e 0x12243eb88ef0a9e) (w 0xe660b4842d0fb2 0x150203bc07709b9 0x16da243c16711b6 0x1f6436d8769069a))) (q (q (w 0xc5c0b48399085a 0xe660368962869b 0x22fc216c73d137d 0x293c3ea8a2b143a) (w 0x5a4422854f1056 0x1b743e48593028a 0x21122a5c34d09bb 0x293c50e84b910e2)) (q (w 0x20ac4798365125a 0xc9c1a183370fa6 0x164c0b486dd0a96 0xc5c1a687c914b2) (w 0x11bc02489be8a97 0x1d5c50e8483084e 0x1f242a7882b108a 0xc74151832102d2)))))))) (q (q (q (q (q (q (q (w 0xbac1a685930a96 0x11be1a685930a96 0xd344228653084d 0x83c65089be8b6f) (w 0xd94036892d0b6e 0xcdc3e9826b11aa 0x29642a5846f0686 0xc5c1a687c90b26)) (q (w 0x194c423420f82d2 0x211c50189a884d7 0x1bec1f7876d0a9e 0xc5e0b4820f061a) (w 0x2662135c26b069d 0x151c1d6835d07c2 0x141420286c711e6 0xd361078169061a))) (q (q (w 0x14141a682af0edd 0x9ac2a788471352 0x1bec18682a1062e 0x100c20285470d8e) (w 0x1152135c169041e 0xa82186c26d0eae 0x1d9a18bc3c90e32 0xaac22982a11392)) (q (w 0x153c21d8bc1061a 0x5a4201840507de 0x2452135c20f04d6 0x211c4c689a90906) (w 0xa8c15789870a9e 0x151c47982a10e76 0x83c0b484050806 0xc36135836910a2)))) (q (q (q (w 0x214447985cd0541 0x1014135830d06d2 0x9ae0b4820f0806 0x9ac0b4843d041d) (w 0x17ec21585ec84d7 0x9ac1078169080e 0x9ac3298666861b 0x151c46c81d0869b)) (q (w 0xd3e13585370a76 0x24ec22a888708f1 0x2aec1a6834f055a 0x1f643e785470a76) (w 0x100c20286db0542 0x21241358169041e 0x98c3ea434d84d6 0x12e418683ef0a8a))) (q (q (w 0x9ac3eb8abb0a6e 0xc361358489041e 0x1114151862f03a1 0xb9c4e4893b137a) (w 0x101455d8537061a 0x1f6410786db0f9e 0x9ac424834d02d2 0x2aec501882a83a3)) (q (w 0x1dac42283ef0dba 0x9ae0e8820f149e 0x14142138547116d 0x2aec4158845149e) (w 0x1dac3e4859304d6 0x83c0b4843d03a2 0xc360e884dc84d7 0xd94527892d0d01))))) (q (q (q (q (w 0x10e41a187d31056 0x5a436e830d064e 0x211452c8593041e 0xc360e887c904d6) (w 0x167c4c688fd0b55 0x287448e842c869b 0x20ac1a68445089e 0x83c0a281690a9e)) (q (w 0x1f24422842714b2 0x7442c9830d04d6 0xaac40788de828b 0x29640b481450792) (w 0x7442c987c904d6 0xeb41b68a1c828b 0xd341b28445089e 0xd0c19e87d31056))) (q (q (w 0x9ac18681450872 0x1f241078169108a 0x5160e88a590b26 0xa320b4c367120d) (w 0x220c39d41d18852 0x1a345d38692841f 0x2a22135c5f30d16 0xafc1d6430d82f6)) (q (w 0xdb60b58bc6869f 0x12ca213c2ed0ee1 0x7dc035442b832a 0x19c2035c09f0146) (w 0x51449a442d8a32 0x11be0a2854c8873 0x182a244c8950cc1 0x1376395873904f6)))) (q (q (q (w 0x1cb436984250df1 0x2b605686f88a6f 0x1a2229dcb190de1 0x14da2a3c65f0c6a) (w 0x51464140ad815a 0x17b41ba86268a6f 0xa222a5c61d0c4a 0x2f4c37c45938852)) (q (w 0x16de316872d0da6 0x169a2fdcbd50849 0x18522d3c0f501d6 0x2da430c46538b0e) (w 0x5144d346678c3a 0x1b4428a86c88d03 0x1b6e1ae86808d8f 0x318236ec1450b45))) (q (q (w 0x514605435786ae 0x1d5e60c854c8df7 0x172a3b3cbed0cd5 0x187c30a862b1946) (w 0x1e3c30a47698fca 0x17745ed861e8ed7 0x303436240f381e6 0x1c0407c86a28edb)) (q (w 0x1f2607c869a8edf 0x1f5634b8259189d 0x18923e4c7c90c39 0x2f4c2a547d78ede) (w 0x203e0db8bcc8fb3 0x20ae30e80eb0bf9 0x17d42e980e70c29 0x211607885c881cf)))))) (q (q (q (q (q (w 0x514423ca370a99 0x11ce0a284729093 0x14ea438c1450865 0x1caa443c69b04b2) (w 0x167c20b442d885a 0x22564db844f0606 0xf245bca3716d1 0x3ac1b048bf82d6)) (q (w 0x17ec31286050082 0x109435145fb828a 0x2356039844c9197 0x236614c829b0821) (w 0x1b4246dc14515e5 0x14d44cb48ef85e6 0x82229ac1450866 0x2f4c351420982d6))) (q (q (w 0x244e34b88f78c2a 0x1dbe3b780b11535 0x212a48ac7c90dd1 0x212e4db844f0606) (w 0x252248eca2109fd 0x1f9430f862b198e 0x253e5e98700929b 0x253423988ef0836)) (q (w 0x27a41d7494d84b2 0x11cc3ff8083130f 0x1db4312876905ae 0x1dbc0a283ef129a) (w 0x5141f7894d0eda 0x30ca3b4c3ef1226 0xd740a287e50d02 0x1da4425890b0d03)))) (q (q (q (w 0x1da62a788d907de 0x1bdc3b7c2590a69 0x1ba430e869b0f92 0x153c1f787691227) (w 0x25362228c948ed3 0x11ba4cbc5230cd1 0xfbc2db49998a46 0x11cc28a87388b6f)) (q (w 0x16dc42589a78e4a 0x28022dbc7690a9e 0x103c441476990a2 0x28dc42883ad081a) (w 0x12e436e889906ba 0x21461f78c3b085a 0x103c36e835d0ed1 0x18642a58625081a))) (q (q (w 0x1f522a5c5b707de 0x1f642df47d587de 0x2c43f285a712ba 0x103c36d87688fb3) (w 0xfbc3ec8899881a 0x2e7c54847d98b6e 0x126c5cc8017106e 0x6ec02181c51072)) (q (w 0x50421e843f169a 0x2c5c2fd882f0916 0x22640a2823b07de 0x232c2db83ef0fb2) (w 0x2c423987d510a2 0x152e2db83ef0a96 0x17ee35485150d41 0x11442cf86811319))))) (q (q (q (q (w 0xfbc44383ef0a96 0x2234216454b8b6e 0x152c2a846819876 0x286c4de454b8b6e) (w 0x180a3ecc9a50fab 0x2c5c44a890b131e 0x152c239851507de 0x1f6438f4851828a)) (q (w 0x1f660a283ef0e22 0x5141f787d50ed1 0x1c2c3f284be8fab 0xae4350863b0d6a) (w 0xfbc3ea870d14f2 0x2144206840f0fb2 0x16dc2a584730a2a 0x4ac10b85108573))) (q (q (w 0xabc2678a0b0762 0x29e425fc9b7089e 0x96434f881d0d42 0x1454428840f0572) (w 0xae62db854b08e6 0x140c36d80b11239 0xfbc2a183ef04b2 0xae4354862b04b2)) (q (w 0x1bfc65b889c8573 0x18ee11d84730a2a 0x1c1c354841b0c55 0xae4425863b0837) (w 0x22a44db42b98a96 0x96423985150dde 0xae434d86f707de 0x223435142b98a96)))) (q (q (q (w 0x2c6c313454b8d4a 0x1c7c29186728c77 0x1c2e29185ac8db7 0x2b221ac1450869) (w 0x2b615c83ef112a 0x17ac31680f10899 0x2da23eac06d0106 0xabc1d887d51842)) (q (w 0x1c6c3f280ad14f2 0x2b615c86f90da6 0x1cb416b814513dd 0xfbc05687091096) (w 0x1ccc35586f90da6 0xae44d385b70572 0xae636e870e815b 0x21122dbc51508e5))) (q (q (w 0x10ec056471b81d6 0x18643b685348fab 0x1b4434b82590d8a 0x21164a7861e8fb3) (w 0x20ba428c7ef103d 0x87431c8133110a 0x16c02f80370136 0x211407c8625165a)) (q (w 0x2b244288083173e 0x8ec3f28c9d01ca 0x23dc0a285190aa2 0xfbc3ec84730836) (w 0x212c208830505fa 0x1f5446c838507a6 0x1f541f78913015a 0xc1628a871e8137))))))) (q (q (q (q (q (q (w 0x1c7e37487c90865 0x270a2dbc5b70dfd 0x5143f285b71976 0xfbc38f83b50836) (w 0x26c3ea80ad076a 0xcb4379409b828a 0x265c377441b8d86 0x10cc07c862c8b6f)) (q (w 0x2b438483b507de 0x5143ea809b0d56 0x186407a85b48137 0x161441740ad8d2e) (w 0x10b238fc1450476 0x10ca2d1c46f0b46 0x1f560a286e91612 0x117c09484610ca9))) (q (q (w 0x17fc075861e8fb3 0x18e2081c1030d3a 0x51406e4845941e 0xc16182873081bb) (w 0x2832428c5230cd5 0xabc3a448859832 0x1a5a44cc44f110f 0x12a42eb489d980e)) (q (w 0x20c45b444a98d2e 0x25a40f089849153 0x23de3af8c169197 0x1a8c2fa89570c29) (w 0x51460b49138d2e 0x23de46588f6929f 0x19ea4c2c54f0825 0x164c605426b84d6)))) (q (q (q (w 0x9fc55a4593828a 0x16c213fc9eb14da 0x26cc2f2498f95ca 0x265e53987310c0e) (w 0x152a4d3c9cf0c59 0x17b22a5c9a7132e 0x39c38d85cb01fa 0x2ac5b485f881cf)) (q (w 0x1e5c3c3866707b6 0x226c36940fd828a 0x1cb44ab862c87b7 0xb5c481466784c6) (w 0xf6c333860d0c0a 0x6bc1068ad702ce 0x74413f89eb04a2 0xfbc3c389130b26))) (q (q (w 0x864137427f828a 0x164e409814104b6 0x164c13c88430a95 0x9fc0f0881304a2) (w 0x26141358417162e 0x152e20983ef0136 0x9fc0f0857f193d 0x9ac20b854b08a2)) (q (w 0x104c1f7809b130a 0x10fc209427f81ce 0x11bc3408c208a97 0x6f409084a08aff) (w 0x98413982d710ee 0x199c306860b0c0a 0x15fc53689eb07b6 0x104c1f787871226))))) (q (q (q (q (w 0xec423b899c8243 0x4840f08083043e 0x48620983cb08ce 0xd7407e8b8f03e1) (w 0x152c09084511216 0x9fc1e58417162e 0x104c4c2809b04d6 0x2e9c31340fd87de)) (q (w 0x486075862d0c4a 0x244c09088b70bf1 0x11dc15a41218f0e 0x20c10f83b1133a) (w 0xf2c07e812103c2 0x26c1f7826b04fe 0x3f64c28413162e 0x1a2c34987bf0d19))) (q (q (w 0x199c42341218cfe 0x1e1c489857f07b6 0x11140908be9028a 0x3f41bf838b0b3e) (w 0x3f604d83ef130a 0x2642090c14515c5 0x318c09041bd86fe 0x3f444a809b04d7)) (q (w 0x1e5c3c3854c84ff 0xc1c0ce43db828a 0x108c13f454b958a 0x6f420b830305f2) (w 0x3f458b8413112a 0x183407586aa81fb 0x153613a8a7284ff 0x14ea2bfc0eb0c39)))) (q (q (q (w 0x17f413183ef130a 0x164e07e869b0df2 0x206413c857f0a99 0x1bcc20b830305f2) (w 0x164c44a854f037a 0x1a0c2fe869b04c6 0x2c5c04d80fd0df2 0x246c30a40fd8826)) (q (w 0x16bc46d8684837b 0xe141e942798cfe 0x284c32f441391b2 0x259a20bc6130d22) (w 0x105c26984e3173e 0x4643d6868712fe 0x4343d6897c882f 0x39404d83ef082e))) (q (q (w 0x105e07e854f018a 0x26c20b87ad0d05 0x12a220bc0fd018a 0x2cca254c6c51882) (w 0x21f4106457f828a 0x2d040984593828a 0x1f642c98177099a 0x92c0b381df03c2)) (q (w 0xd5c5628279049a 0x314072809b07de 0x83407e854f017e 0x168a1abc1451086) (w 0x78458e84a906ba 0xd5c086897d0496 0x314072809b07de 0x210c07e854f017e)))))) (q (q (q (q (q (w 0x2a52125c145082e 0x19a43ea8225021a 0x1a0c34d86f713aa 0x105c421820d0496) (w 0x314072809b07de 0x51407e854f017e 0x92e21986e8844b 0x6740da89c30b75)) (q (w 0x275437d824d02ce 0x8341da83ef04f2 0x834562824b028a 0x104c08684171086) (w 0x26c1f78225076a 0x153c05f80c501ca 0x17aa112c14501fa 0x236c2e3810d0896))) (q (q (w 0x19e43d6865d0082 0x1a4c316870913aa 0x2fc2a782250da6 0x26c1f780e5018a) (w 0x5144b740bf81fa 0x92e0e484d2844b 0x1a441abc51916c1 0x8942d7824b0cbe)) (q (w 0x153c342867b0c26 0x184a209c68b05ae 0x104c33f441781f2 0x207c5b444138136) (w 0x51461544338d8a 0x133646d85a88953 0x8944d782d70859 0x17141ab85ac8b27)))) (q (q (q (w 0x10cc25484cd0b26 0xfbc219c7870df6 0x4745c745938a9e 0x50410f84310106) (w 0x104c2c9811d83c2 0x17f609e8b4c8b27 0x2b9c57685350df9 0xfbc2fe87f516fe)) (q (w 0x1eb4133826504a2 0x104c2a785930392 0xa7c37e459381fa 0x99413385fd0262) (w 0x164c56481c90f5a 0xa7e07e854f0826 0x26c341811d0ead 0xa7c34d8b79028a))) (q (q (w 0xfbc2a78278853f 0x104e053895c84f3 0x10cc0da81e114ee 0x1b1434e85bb0c3e) (w 0x29845d84593958a 0x16d447781b504a2 0x51406f45b5958a 0x6d417985c481bf)) (q (w 0x29c4ea8a7704a2 0x2b142da84cd01be 0x236c2d844cd83c2 0x236c2e345b58d2e) (w 0x11bc2da84cd0da6 0x210c10685930866 0xfbc13c854f028a 0x2b4213cc29f0136))))) (q (q (q (q (w 0x32020e5c1cb039a 0x2e7c3438ad1046a 0xc0c55c856e8867 0x32c1c6841105fa) (w 0x72c21981250062 0x37c0538687173e 0x14d41ab82510cbe 0x1a443098c1d12fa)) (q (w 0x20bc13c80bf07de 0x19ec349829f1062 0x26c07e854f0d0a 0x5143b341cb828a) (w 0x5144218c2a86af 0x13360a289868867 0xb5c40b806d09ee 0x10cc2bf846f085a))) (q (q (w 0x153c421820d06ae 0xd5e0a283ef053e 0x22bc0e6815f00a9 0x99c1278131003a) (w 0x24ac06182650192 0x3f41ab81e1101a 0x3260e58279017e 0x72e0a282750ead)) (q (w 0x24ac12885350c39 0x193434186f70396 0x1a6c2a786e90397 0x26c1f780c90df2) (w 0x105c34240c9853e 0x153c3b342798cf6 0x2cca1abc1450ebe 0xd5c605814501f2)))) (q (q (q (w 0x51414f80c90ebe 0x2b240af886e853f 0x93c09888af02b2 0x24ac061826504ce) (w 0x9e414f81e1101a 0x3f42a780c9017e 0x25fc5b440bf8136 0x253a064c67f18c6)) (q (w 0x2d436a429f817e 0xd5c3c3829e86af 0x2fc04d80fd0192 0x19fc63188a88193) (w 0x1e5c3af846e853f 0x32414f84511196 0x2fc228859f0136 0xa7e0a283d88193))) (q (q (w 0x1bdc28a87eb0d35 0x3241abc1450dde 0x214437f40bf817e 0x103c5c987688193) (w 0x25343df43d9881a 0x1a4c34686dd06ba 0x105e1f7867f0d16 0x168c0a28753189d)) (q (w 0x5141ae83ef09f2 0x4f453887ac8867 0xae427bca791416 0x1da41ae84330952) (w 0xfbc08e843b0f0e 0x10ca2bfc40f081a 0x21bc2a544338ebe 0x59c45787a502be))))))))) (q (q (q (q (q (q (q (q (w 0x314106824f0262 0x210c05a826504ce 0xf6427c84331256 0x3160a2857f08be) (w 0x3142bf888714f1 0xfbc3af84a90572 0x3144c6835d0afe 0x115c49542b9881a)) (q (w 0x154406282b912d2 0x26c07e80bf082e 0xae6061865a818b 0x1b4c3658bfb0945) (w 0x10ce44686aa882f 0x13e42518a8d0a75 0x12e41f784f7088a 0xf6437986f90de2))) (q (q (w 0x24ac3ab43d98dda 0xf644218bb3028a 0x1bcc37886f907de 0x128e58a888487b3) (w 0x128c08e87c90395 0x1be41f783d90dd2 0x314361869b0d06 0x2fe05f80fd0136)) (q (w 0x1a2a062c0a701bd 0x4761f7867f0dba 0x1eb40618c9f07b5 0x3f44c6835d023a) (w 0x2fc228859f0136 0x26341ae811d11ee 0x26c05f84510b3e 0x2fe05f8357028a)))) (q (q (q (w 0x4760f082b91255 0x24d201ac1450069 0x514348865f0f12 0x113c6318ae28397) (w 0x51404d80bf01ae 0x72e0e5867a8573 0xd5e0a289f71995 0xd5c66584bf017d)) (q (w 0x103c5c98a790396 0x26c34380bf01fa 0x72e0a282b91062 0x2fc0e5884b1995) (w 0x51415c88310136 0x2c7400680a48137 0x2e645de811d09f2 0x31c1338989049e))) (q (q (w 0x10fc3d680c304ca 0x153c5b788f30542 0x5f407e840d081e 0xbe440c400d817e) (w 0xe14485411d8606 0x47420881cb86fe 0x2fc00688d91096 0x22641a6400d8136)) (q (w 0x188a08ec44f0fb2 0x305a15cc5bd01ea 0x1d7c05f854f023a 0x3292006c145001a) (w 0x3f4006811d830a 0x108a006c09b017e 0x72c208830305f2 0x3442588d90136))))) (q (q (q (q (w 0x3fc2d4400d817e 0x2d9c366409b8bda 0x1c1c07c862a817f 0x3fe3f7866a81fb) (w 0x26a0c2c2d70999 0x147c39a409b8b4e 0x144c33b41cb8a32 0x142a181c1cb0cea)) (q (w 0x3821a6ca791726 0x5141ce40e1828a 0xe160a2843686af 0xe82071c14501c5) (w 0x5141d1439d828a 0xe7e0a2839e8743 0xc421d1c14507bd 0x5141894311828a))) (q (q (w 0xf660a287628627 0x251a1efc1450829 0x5144af4415828a 0x10de0a2853e8847) (w 0x2d8a106c1450419 0x5144ed44a3828a 0x12fe0a289648953 0x20ba1b0c14506c1)) (q (w 0x51449e44f7828a 0x14fe0a288408a77 0x21522bfc1451161 0x5144b84593828a) (w 0x16d60a28a8e8b47 0x31922c4c1450b11 0x51462945fd828a 0x9de0a282768c0b)))) (q (q (q (w 0x32c2326c1450f51 0x5144c0465d828a 0x5160a281728ccf 0x8320b9c0a70745) (w 0x2a406f46818352 0x1d403b86108dab 0x1de07785b080eb 0x38236ec1ab0419)) (q (w 0xd8454e46ed80da 0x1bf616a831086c3 0x1c6e06e844d17b1 0x1f423a9c03901c1) (w 0x1cc1ec475785ba 0x1d8e15183128ebf 0x1d9e0db820516cd 0x10d23b4c9cb0625))) (q (q (w 0xa4066478987de 0x7040e281308f4b 0x1efe0df87c48f53 0x1c541a6c4070699) (w 0x1f5602083d88f93 0xef61de83c10b05 0x3821e0c5490519 0xb5c188458381de)) (q (w 0x1d5611087548fb3 0x6bc3f5c4d30419 0x205e01b80e08fdf 0x1fbe145854d0fdd) (w 0x20e4417c03707b1 0x6dc2a7872e9063 0x182413187369083 0x3d43a548478d4e)))))) (q (q (q (q (q (w 0x15c440a84548e97 0x87c47c8b9b02b2 0x20c22b8c1410c72 0x8342b8806d02f6) (w 0x1c542f3822f0e96 0x3d439087350a92 0x18a40e586750d4e 0x5ec0c78b268e97)) (q (w 0x8cc11a8acf13ae 0x1c540a08639169a 0x1c840e586750106 0x2adc32c4831847e) (w 0x1d2c08788471062 0x1a9c63580f50a92 0x257436748478c52 0x298c30482b10152))) (q (q (w 0x1c842a4810f0106 0x19d411f86a701ea 0x212e34786290396 0x1962428c1410cad) (w 0x3d43908851083e 0x1a9c2f3822f0c52 0x31ac39a81cb0cea 0xdc45d86f4883f)) (q (w 0x168c070844d0d9e 0x212c20f885180da 0x1c842a488470d1e 0x8fc3538c6b01ea) (w 0x214434748478c52 0x1c842a4874b083e 0x8fc3538c6b01ea 0x1d54397441f8c52)))) (q (q (q (w 0x298c157854f001e 0x211c20f80830796 0x1c842a48c6b01ea 0x72c33a823f0d4e) (w 0x6dc3f5400f8c52 0x1a9c2a4841f835e 0x19d4390854f0e5e 0x2d4068474b8396)) (q (w 0x2cc40f8802b0f92 0x1e3c11082510d1e 0x1a9c2a4828d0516 0x44c39b80830796) (w 0x19d4390823f001e 0x1a3e3a587150396 0x1c840a088310cad 0x8fc0e586750106))) (q (q (w 0x11541338a148eab 0x87c32b8b751736 0x1a3c07586091552 0x1d2c3aa86590082) (w 0x2554158854f0d9e 0x44c04183cb14c6 0x1a9c39085490e2a 0x18a40e58675047e)) (q (w 0x2104353468f801e 0x19d439081410cb2 0x18a407883c10396 0x1a9c34785e7045e) (w 0x1eac367474b8e6a 0x1a23aac0370082 0x29c06680d10432 0xf14479803301be))))) (q (q (q (q (w 0x1c5408887c90886 0x3c400787210a92 0x1a9c34785e70c52 0x1d2c0e58675047e) (w 0x152443487368f93 0x1a9c117862901e2 0x179c3e486090e6a 0x1da407047c98d1e)) (q (w 0xf1436787eb8a92 0x1f241938b21068a 0x3c38a80370f93 0x1a3c2f3862901e2) (w 0x1f22418c23f0d4e 0x18a4078800f0e2a 0x8fc353868f0bce 0x1d5415886ce8d1f))) (q (q (w 0x5fc22a47558082 0x20e40d581c916ea 0x1a3c3aa820d11a6 0x19d42a4874b1062) (w 0x18a411f87210396 0x209c367400f801e 0x1a9a347c0370082 0xfd439b474b836e)) (q (w 0x152429987348eab 0x1c1431486a701f2 0x1041894533801e 0x209e03683d88f93) (w 0x2eb2418c3270869 0x5642c648418172 0x18a461b83d88b1b 0x18e4423c06d0106)))) (q (q (q (w 0x8fc353800f0e0a 0x19d43908839006e 0x211c33a484b8396 0x1a9c00787050396) (w 0x170c085828c908f 0x5640f68acf0382 0x212c1108847043e 0x20e40d38037035e)) (q (w 0x1a9c00787050a92 0x19d43908141047e 0x15c432b48478396 0x50410e8715046a) (w 0x212e0e586750e42 0x212c56781710cad 0x87410f81ed108e 0x72c33a87210282))) (q (q (w 0xec0e485c29097 0x238c1ec8c290d9e 0x18a461b858d08aa 0x5ec0bf8b4d004a) (w 0x212c0368083003a 0x1c8411f8141108e 0x3c38281cb0cea 0x14cc1c2458d8d4e)) (q (w 0xe12423c72f0e96 0x3e4314484b864e 0x1a9c007870510a3 0x21de32586e290ab) (w 0x1c141938347108d 0x1043678855001e 0x211e314858d0cb2 0x1964423868f0e41))))))) (q (q (q (q (q (q (w 0x38443b86290b1a 0x18a442a806d0a92 0x1a3c3a985c28d1f 0x152403688550c52) (w 0x2ac2347c58d0cb2 0x72c33a8549030e 0x61e347858d0cb2 0x1c543908373047d)) (q (w 0xe1438248478d1e 0x306c1794855801e 0x1cd4296873690ef 0x18f435d871310e2) (w 0x163432c86a70a92 0x1c1442a86cf0656 0x8b439a452d801e 0xa2c31e8713128a))) (q (q (w 0x306c3538549051a 0x1c1435d87130e6e 0x2154367832b001e 0x21c4296800f0e0a) (w 0x1c12116c00f0e0a 0x1bd2296c00f10e2 0x179c3ae82dd0eaa 0x1f44158822f0762)) (q (w 0x1c1438a823f0e6a 0x2154193868f001e 0x1524146852d045a 0x170a296c7210d4e) (w 0x14b40da8847008a 0x163432c86a7045a 0xec41588720845b 0x192c37183b50d1e)))) (q (q (q (w 0xfd40c2452d845a 0xa8439483630dea 0x1c1438a84c7098a 0x61634783af001e) (w 0x15745988ca710ed 0x1c5456781e90466 0x19d431e86bb0e26 0x1a9c00787050396)) (q (w 0x2a4c2a144c58d1e 0xac0cb825104ce 0x13ac23a865702ee 0x1b3c0e58675030a) (w 0x19640da85c30a5a 0xec4157852b0d4e 0x1c1429981af0e6a 0xed4347858d001e))) (q (q (w 0x8b432586e30e42 0x125411a8164830b 0x131439b4165827e 0x5941df81b10366) (w 0x1c1439a83c30bce 0x19640da85c3001e 0x14cc0d786a70b1a 0x72c33a8721045a)) (q (w 0x65c0c28736832f 0x1b8c1da87ea830b 0x163432c80410c96 0x1b3c19381978c52) (w 0x6160c2822d0a5a 0x72e3258c790dc5 0x8b62a4865d0709 0x1c142e183350e6a))))) (q (q (q (q (w 0x19640c2872f001e 0x1cda19ac6a70b1a 0x1cbc52087290972 0x53c22c43bf830a) (w 0x61c1df84d7029f 0x1d2c31e822103d6 0xc9c19a858d0cb2 0x215419686cf0666)) (q (w 0x1cbc007870508ce 0x19643538b67030a 0x15340c2872f0b1a 0x19640c2872f0d4e) (w 0x8bc1e041878b1a 0x11543a3875d0bce 0x1b3c13682b118f2 0xe1411f8327065a))) (q (q (w 0x3c3828715030e 0x1cbc3a5868f0d4e 0x61e2c68659030a 0x3c382832d032d) (w 0x6160c381850e5e 0xed40c281cb0d9d 0x2144390868f030e 0x3e00787050d4e)) (q (w 0x29606687430149 0x38a0c2c0b101c5 0x2f920c3c2830082 0x2de42374197808a) (w 0xcd6353800f0397 0xefe184801f00b5 0x133c0ca819301a9 0x8340d78b72832b)))) (q (q (q (w 0x33404b805e88b3 0x126a262c033092b 0x9d423744c7824e 0x14ae020831484eb) (w 0x21c2296cbe308dd 0x20c418e4533876a 0x19322e1c2ad0b1b 0x15241d0830b01b6)) (q (w 0xa9c24e83d50c2a 0xa9e021897a81b7 0x2492189c3310625 0x6bc40c85b1096e) (w 0x1e0440a801f0086 0x1a9443686970276 0x1f9433d817b10f6 0x10ca24ec7871086))) (q (q (w 0xfac52f83ef04a2 0xcc418882d70d36 0xdc00d801f0b62 0x4ec0d381ad038a) (w 0x21ec352886d0d2e 0x210c3f2867b02f6 0x10ce24e86a30f0e 0x69a24ecae90d49)) (q (w 0x2eb452f821705e2 0x5ec3c3869f049e 0x179e42187e50cf6 0x2d42fa81bd0d55) (w 0x179e3f2867b0bce 0x297c10b82f11699 0x1a6c05d8841049e 0x10cc3c3869f0bce)))))) (q (q (q (q (q (w 0x210c3f2867b02f6 0x2d462c8aec8bcf 0x18f63f2867b175e 0x2e6c0d3860f0359) (w 0x2292307c17b042e 0x183c127801b1756 0x1e1c34f85e70d46 0x1f9433d817b0866)) (q (w 0xd7c5c445e79086 0x1a8c22384f506ba 0x2ec011869b096a 0x114c350830b0a92) (w 0x179c10d81d50c72 0x1f9433d817b0d4e 0x2312307c7871086 0x13d41ae84711432))) (q (q (w 0x1a8c22381bd0d36 0x17d417881930f76 0x183c5d68a5f0d56 0x18e4350830b0a92) (w 0x179c10d8b9b03aa 0x1e1c421817b0d4e 0x1f9433d84330d3e 0x1a6c1fd853a837b)) (q (w 0x29c05d85f50d56 0x78412782510c7a 0x19ec0bd81bd1256 0x10cc3c388430fca) (w 0x1a641af80da837b 0x4de09b8ca081b7 0x944286849d0d35 0x5ec12782490176)))) (q (q (q (w 0x1f9433d86971086 0x1aac2fa81370d46 0x1240d682170c7a 0x210c3f2867b02f6) (w 0x6f434b84330f0e 0x1a8c11e86aa826f 0x2c0435284b10046 0x114c5cd8a830322)) (q (w 0x1240d787830436 0x19ec34f817b10a6 0x6f434b84330fca 0x1e1c42181370c72) (w 0x297c203826e826f 0x36a0dec3eb1102 0x1a740de869b1342 0x1a7c2b886a1006a))) (q (q (w 0x6c3c387e50cf6 0x210c0248697003e 0x4dc40188f90d52 0x114c45640db8d4e) (w 0x1a7c06d85710d46 0x1e1c09b88431006 0x5ec49187e50cf6 0x19ec00d87871086)) (q (w 0x8f434b40db8fca 0x1a9412380231236 0x6bc30a8a83118a 0x1aac31e85f50352) (w 0x2c0c3c381ad0422 0x19ec0bd813701b6 0x4c20dec8430fca 0x1a7c34d81bd15f6))))) (q (q (q (q (w 0x5ec09b80db1606 0x304442187e50cf6 0x4dc3c381ad0422 0x210c3f2867b02f6) (w 0x96c57641bd81b6 0x1a8c3c08afb0422 0x5ec06d8b03037a 0x1e1c42187e50cf6)) (q (w 0x2ee433d40db826e 0x1e1c06d82130fca 0x85442181ad026e 0x5ec09b878701b6) (w 0x36e42187e50cf6 0x6a209bc14108fd 0x39c06e41bd85e2 0x84e16b83a28423))) (q (q (w 0x187a11ec327061d 0xd7e2dd870117ba 0x239c5918049004d 0x10a4244443385d2) (w 0x111e01d83108853 0x151a238c03901bd 0x17f41064135826a 0x12265bc80da88ff)) (q (w 0x127629b871b0d05 0x13d64d882bf08f1 0x1b4c5fd8487082d 0xe6e1cd80dc882f) (w 0x11ba243c48908dd 0x103c592450d8f2a 0x14ee16b82248a6f 0xf022a3c2070781)))) (q (q (q (w 0x1d8c23e4205840a 0x2a5c0d6815d006e 0xfdc21a4571827a 0xc8c16e8a9e87ef) (w 0xc8a2f3c77b0642 0x155433b460f8346 0x196612c85448c7b 0x2e6c61f81f50435)) (q (w 0x86a32ec13b0e22 0x189c24480eb16d6 0x181c3528733048a 0x11ba122c65d04ce) (w 0x248c244867598ee 0x50432e818b048a 0x19d232eca5f048b 0x5c41228bb10282))) (q (q (w 0x5c45cd881082e3 0x1974122813b0e22 0x91610e81718912 0x170435280f50519) (w 0x6b40d38043035e 0x5ec12286270442 0x2d320b8c48902e2 0x122453d424582b2)) (q (w 0x94456981af0d4a 0x93c05a86070c4e 0x189c07a87c48cbb 0x10c0d785c10d4a) (w 0x197410b81ad034e 0x200232ec17104a2 0x1974124824d042e 0x3720b8c17b02e2)))))))) (q (q (q (q (q (q (w 0x2c0cb465d81d6 0x46a33ac44314f2 0x1cf4044411b849e 0x46e050811b042e) (w 0xf3a347c82b0d35 0xf3c22146a785c2 0x1b3e1a288e68d77 0x121a353c6a71241)) (q (w 0x46c11986e394ba 0x29e4150838b071a 0x640d680570016 0xbe436783231646) (w 0x4c449083450886 0x71402381c10d4e 0x145c5ea84dc8237 0x121c17ccc310fee))) (q (q (w 0x24e04983af000e 0x29740f882f9000d 0x63c5ce809308de 0x1eac3c88489039e) (w 0x110c53c88fd0542 0x15c1e7800b0a9e 0x9400c82e105d6 0xba408d8345003e)) (q (w 0x24c1a28a268127 0x1aa4075860a8127 0x73e28b846e8237 0x7c637980b10d19) (w 0x11ca17ccc350d39 0x71c54b438d8a3e 0xb1e163835a89bb 0xe8a1adc51b001d)))) (q (q (q (w 0xa040d246a786ba 0x1b3e45c84ae8503 0x1e02294c2e70a51 0x1bd60be81a902a2) (w 0x1b760d781b70db9 0x1c161f5889107d9 0x382388c0f50f7d 0xd6c23747138506)) (q (w 0x21ec4b381a686b7 0x12242a5471583b6 0x187c07882f88a97 0x1aaa17ccc370bba) (w 0x187a38dc733036e 0x29cc34b472993ca 0x2d43d2472f8d9a 0x1cd607281031592))) (q (q (w 0x1cde05d80b510c1 0x213c47182eb08a9 0x1d2e1ad86fe8e7b 0xb2a3aac8a51311) (w 0x12e4351402b8056 0x136c26a871b036e 0x2ac1cd89e28597 0xe6e24485170c56)) (q (w 0x135634b853b0d39 0x1aa23b1c3f50a7d 0x99c49547818a2e 0xe6c28b860b0f23) (w 0xaec0a747ab8c96 0x14943d58676829f 0x78416f42bb8a2e 0x113c08e8c8a8f57))))) (q (q (q (q (w 0x182a08ec64b0726 0x1eee09f813104ca 0x21c3dfc2350261 0x1eec218891f0432) (w 0x78440985170726 0x117c08e84510c96 0x54c4408130823b 0x1e4c08e87aa8f77)) (q (w 0xf5432583930576 0x270c342411d8736 0x145c08e86908577 0x38e14080e2823b) (w 0xa0601088390891 0xe6e19282f70645 0x1cfa23ac475092d 0x125e0f085110176))) (q (q (w 0x99444e80250ccd 0x153c36286c1076e 0x2ec4ea89230da2 0x2e6411a88ae8c97) (w 0x248c4ea818b0c96 0x1b1401a80bb089e 0x125e24b86d10a9e 0x128c5cc87910bf1)) (q (w 0x21c2251c697046a 0x1b4436083b70eda 0x125c36183f50d8a 0x125e2a786c50da6) (w 0x192e49582511375 0x153c36284970bae 0x125e34b84890da2 0x192e34b84890c95)))) (q (q (q (w 0x87c2518477154d 0x2e7c5c680830a22 0x125c01a864b0bae 0x78436286d30da2) (w 0x96c48c44978a9e 0x2e3404182350262 0x290c01a85e9173e 0x512251c1e1101a)) (q (w 0x32e441844498892 0x1efa325c8e70e6e 0x168423b84310432 0x74012885f064a) (w 0x192c4918b230316 0x128c1dc84491256 0x199e0f0880d076a 0x8d42f485170f5d))) (q (q (w 0x10c410c806d0262 0xa8c23b8007123e 0x217c19288e30b42 0x2c8c0c5801d004a) (w 0x1b0649581e1101a 0x784360864b049d 0x5f414346678cce 0x1d74288891908a2)) (q (w 0x11242518b9f0106 0x203433380350bd2 0x239c127428783c2 0x1fa410644499646) (w 0xd1c27485bb10a6 0x187c49582510892 0xa1c251c69d03c2 0xe1c1be8be8850f)))))) (q (q (q (q (q (w 0x20342248a4310be 0x212c224438783c2 0xe12274c1e10212 0xd1c2d88107820e) (w 0xee42748449064e 0xa1c04581e1070e 0x31442d042878946 0xa1c224885f0c96)) (q (w 0xa1e0f0880d0946 0x125a1c3c3b70709 0xa1e244854f050e 0x1b1c241886b171d) (w 0x1b2414386cd0da2 0x228c49544838266 0x1fb410681b70442 0x1a5c244821503c2))) (q (q (w 0x120e14384830d9a 0x14444118445082d 0x4ac49581770326 0x4ae28181e1050e) (w 0x78409589271789 0x12243d9412b827e 0x2ba436144178d9a 0x59c12784978176)) (q (w 0x1b345fe86d3082e 0x17e220bc2510d96 0x99c12786d3092e 0x24ac128841702ee) (w 0x7844b4844f0d96 0x4fc09986970d9a 0x4ac2448141041a 0x197430c412b850e)))) (q (q (q (w 0x93c05380b50bf2 0x1b434b81e10912 0x39443780ac882f 0x128e4d18618892f) (w 0x260c0db84970515 0x105c0bd820d0f9a 0x1a5c366848904a2 0x4ac0f084830436)) (q (w 0x4ae0f08813050e 0x91424b854d0419 0x62c5e2815902be 0x204c12881f5082e) (w 0x1a5c095891f0862 0xa1c0f084890d9a 0x57e47180868257 0x9162188b8f08a2))) (q (q (w 0x2e6424d847b056d 0x1d1412282350106 0x60400e8025064a 0x24ac10c84310316) (w 0x1a942d38626848b 0x120e5da8bb6882f 0x105c24185a71705 0x20c4318307056e)) (q (w 0x40c073826f068a 0x37430a426f864e 0x8341378289092f 0x6c1928745035a) (w 0x93c05380b50046 0x10c410c8221048a 0x784224892b04a2 0x120c15b424580da))))) (q (q (q (w 0x2e3420b85a71282 0xc9c08180e7068a 0xa2c2a6845884df 0x78413780dd0c4e) (w 0x84053892b04a2 0x6c0118745016a 0x40c1a285b084df 0x18542fa849701d2)) (q (w 0x8c00d832504de 0x78422480a7016a 0x856122821500da 0x1dfc22883ab1285) (w 0x1194098426f864a 0x4fc23b84fd0e7e 0x74012832504de 0x85449189770316))) (w 0x85649581e1048a 0x62c3dd8b991015 0x7d40a981e11246 0x48b))))))
set_option maxRecDepth 65536 in
private def delta1 : List (Nat × Nat) := [(0,1805979736741134342),(3,1753174),(6,1094496220117393614),(7,16241320050),(21,53199119393185895722131598),(26,126456119107681),(30,355820107844632593),(53,65289816399338940839149704),(58,117659959230487),(59,648553532928286745),(73,68917073685209472639901841),(77,85771571175457),(82,37887237359087562859652910133361606792),(86,113259361976353),(95,72543149586752627638919200),(98,698092029250625550),(100,1035951071812313184),(107,15772434607),(108,113811266068650),(109,524351),(110,279240771163602966),(111,279240771163602958),(112,279240771163570190),(113,247715023680618510),(115,10470228001),(121,123155504037921),(123,117661569572942),(125,85772108693537),(126,123153355907105),(127,1008906376451637281),(128,123155772473377),(129,15033663521),(131,436897547735474193),(141,85769960300575),(142,4612221996816663003168),(143,11289920813158069854226),(144,1523830),(145,122105197422654854925770786),(149,1094487971699548238),(154,70730646787499302584705038),(155,1040455772025577647),(156,12470512451469814947858),(162,126456119378017),(163,1035927981665935533),(165,544988886527975456),(166,13282196230454150496295),(167,297137347494756763937762803746),(175,8523328118237554729102),(178,72846303851798961763590289),(180,133605428519125),(182,914292853273387022),(183,8265069139324829949967),(184,1080966727188471920),(185,85218258731082),(186,8892357580805170086086),(194,3357586677029708939278),(195,355810211166109718),(198,1067478468093370536),(202,72544293924472767756083348),(203,7674777867757506666632),(205,309520977762821076142776508458),(208,2914864812664348262431),(209,100067437764751),(210,516126),(221,11745468561),(222,6973675500414187045006),(229,966721),(231,8120885310),(232,6715299425711926149152),(236,562985691509096480),(242,1089973926376063130),(243,8929260061856581927062),(248,8855419042361449373723),(249,1103507265045233832),(256,129204428857489),(258,294653608033182348305372545055),(260,32341680553021391126257695),(261,517946396499173414),(262,11677450286),(263,601708682971479263127449272524),(264,5756068732227681468438),(265,481935193411280922),(266,73451098911092042433224766),(268,103916131229862),(273,4169256924873861890073),(274,436892599530545169),(275,1089992070801309908),(277,129208053096635),(278,299617459219596615550576746528),(280,36269877760486248263516184),(286,941311152100073542),(287,16242098295),(288,121504424427580),(289,3948013091778883608607),(290,73449217253123432000053402),(293,1085494516071653521),(301,102816284008621),(309,15436562490),(310,8929305122594753274063),(312,453131391495040714955578146842),(313,544971292731113504),(314,7919378479),(315,133056342523966),(316,123157785034785),(317,4612167936026263920666),(318,409860003831472142),(319,85770228736031),(320,7896138809287613046926),(322,132505849684113),(323,1094507213153034318),(331,14794739153262386675778),(335,50583642456138),(338,4612194960923368349713),(339,102816082665617),(340,194621209362531),(348,1035907085978050593),(349,67706708650214640843178016),(352,8412710711340798935190),(355,8855446081008154804368),(357,8855491059822776418351),(358,1094502817254269082),(359,55616786528941771532173456),(360,133606435250206),(364,103915862720668),(365,8523287566047081267248),(367,1094498968896454834),(376,103915862761628),(377,37783396511001936975593504),(378,8412701700842472407194),(380,15033630753),(385,16241836151),(386,131956831346800),(387,131951059410991),(390,1035930730847658126),(391,481935193277063238),(392,43985767317518),(393,508950193299922958),(394,355825057190371342),(395,8302012232500166361208),(397,8412701699742960402574),(410,1982578),(415,1094498968359354550),(416,1035927981598662798),(420,8929264587446643253417),(422,73148535509391543813988509),(423,972895731106586825),(425,1085492868750647441),(427,531473140380483654),(429,16241188926),(431,70730425237371955458736175),(432,65893320060388338852683790),(438,481918149437284378),(441,8523422700980246069390),(442,4612194984015260246045),(445,562982392370028573),(448,1103511116020621519),(450,53332220182560),(451,544988887064903712),(454,7718002743),(456,73752592532275843088703636),(458,29319661219454988008554510),(460,1040449725517127703),(461,113813212414094),(462,531473140380385302),(463,531473140380483606),(464,531472590289027094),(465,50033282596890),(476,123159664853081),(478,123314123386405014953541657),(479,584374197137547163711541747852),(480,535964093543481376),(487,1026944424662892697),(492,292751570045681678),(493,1884342),(494,132502896590993),(495,508960090112655377),(499,990912328639266973),(507,436899197002973213),(508,132506923425937),(517,1026942225773822109),(521,5718846481307531468817),(522,8121114686),(525,8855419053355559501905),(526,67707741924591246141472800),(527,8523219982912391200817),(528,436881601528569878),(529,265729972281516054),(530,481935743771074586),(531,1094503916833038551),(532,12215058489),(533,1080993116742566029),(534,128655075237994),(536,1094477526137757862),(537,986402681496395916),(538,53332488618016),(539,563003285104230429),(540,8120680503),(547,360331405865246737),(549,436879402505281550),(550,409860003831472150),(552,15705358563),(553,16242229475),(554,16242262243),(555,16443482301),(558,3210089279036695240729),(564,133054732361806),(565,517946946456313882),(566,72543814313632103021019278),(567,966718),(568,2287607951916737445905),(569,966715),(570,1080992017096958119),(575,539798078599153370196915511318),(578,1094498968963571890),(579,118),(580,63),(581,1080990919330029743),(582,4612194960923368480800),(584,562985691509096496),(586,36558171682005433899783182154179158156),(588,128108541313192),(589,131957033337000),(590,65893320060388338852683798),(592,563012083009732682),(593,927825091357057057),(594,4612231019410489835577),(596,7718363198),(597,563003285842837578),(606,8966135553749580988598),(607,7718232126),(608,122408351372412926619615298),(610,36558171682014199202284711022618157201),(611,131957033337013),(612,8855504637145870639246),(613,131957302050988),(614,7969961796231957798986),(615,131957301805228),(616,98410317701162),(617,127005875372207),(618,67707446438912794321739793),(622,1085494515534741673),(625,132503433502889),(631,851243555451494426),(634,8560329705974331482318),(635,12483674158),(643,1067482319471370445),(645,8929264583050610270409),(646,14362787902),(647,1058466322915647630),(648,133605830852786),(659,122105935535646271603392566),(660,1058471271926030543),(661,355825057190502431),(662,966703),(665,119303521927200),(666,309521583406471128460841713695),(667,68009641239055374371422353),(668,4612231017210392879163),(669,3948040130970779901969),(670,4464643552723061112888),(671,240188176272914178472988114975),(675,4390617853758443618327),(677,1080977169930641450),(678,508942496047685664),(681,1751936541212688390),(682,563016481593065532),(683,14315123789751604543522),(684,1823994135250616326),(685,1842008533760098310),(686,15089887040847405711394),(688,3318039),(689,3318043),(690,129206173704365),(691,1089973926376104090),(692,14499591248083033849922),(693,120897009716031642428686390),(694,113811198918822),(695,72845455256526777952116878),(696,8523183985458433097807),(697,8117414155484147163281),(699,123159664582752),(700,391843406298734618),(701,544997684231667760),(702,995357646566055968),(703,7600842219892030832662),(704,3579078213603831308302),(705,2287535890473804767246),(706,3357663238224448061471),(707,4612194960923368357905),(708,8121016382),(710,7637861882498644672544),(711,414381198463688735),(713,292759816382890001),(715,3579078210304491118609),(716,3579024168757156331537),(717,102266997989527),(718,1089991520709894331),(719,133605831188693),(720,133605831123122),(721,2914864804417272725521),(725,1080993118353596618),(730,7919378463),(731,1035947773277429850),(737,69823103944628982751395872),(742,8966104026902922125513),(748,963853886832238615),(755,69823878784447326914224270),(759,1080990919330308294),(765,15436013632),(766,539798077491979422358560825366),(770,65894058065251029718654998),(775,7674777888649905578151),(791,544997684231815238),(794,463901001410535438),(795,539769061058762446553242501160),(796,1040432681274695830),(797,1080992561818869790),(798,6715177856011791204406),(801,4464404833902378016800),(804,972895731106570441),(806,8634058124470038036506),(807,1094503917571219669),(808,27505977261037230997348369),(809,4612194957623021518865),(810,8560329705972183711912),(811,1089973376687325334),(812,563009333223759931),(813,102816284008602),(826,4624946527939928314841410839978129),(832,792727002435534894),(839,119857237147681),(851,116004584243226),(861,68917073743773313178796185),(871,8670987639217533354032),(874,2287661995112265916430),(875,119854821285981),(876,1008926171352203296),(877,1080990366620901488),(878,6124958605745427300401),(879,4464404825654161514513),(880,3947895998188437757966),(881,13893165238),(883,6973711533059362496566),(885,62871558931740610635374734),(886,680077630741143566),(890,1058448728514699406),(893,12214337598),(894,111605799575566),(898,8265127745504016564378),(901,819734305005428752),(904,508942496047554577),(905,211686776753012750),(906,596756014607177867081553363110),(909,131949717233711),(911,6419876808651683659807),(912,16242229367),(916,123159932805150),(919,72543149586750978639912992),(922,1008927275360616481),(925,1094495120471548102),(926,8929264581400738447502),(928,508960089509019718),(929,125359158403281),(930,113813011112078),(931,1058460275534569670),(932,1040455772025569454),(933,1089997568694026302),(934,8043618151645263175702),(935,129207784571087),(936,932357836364963985),(937,2287607951916737413137),(938,1080993118353318058),(939,8523382168583667310797),(940,8264979067335235330075),(941,1094503917638443206),(942,1026940026482163865),(943,2398324445156013711374),(944,1085496717980852429),(945,309514329630169992153807454239),(946,1080943081916342302),(947,294663884419202946561789394975),(948,7969961757748177854478),(949,562982392235819038),(950,123159127375905),(951,309521583406471128460774604831),(952,1094495670428688586),(953,1026940026280878283),(954,8412692695292820635790),(955,1026937277166215368),(956,114363102486726),(957,1026937277300465809),(958,584376615431939793531317059724),(959,1035945575932575886),(960,7986667584),(961,1094477526137757846),(962,2914864812663677116438),(963,1491007),(964,121502545084448),(965,15436791927),(966,391843406298734606),(967,562985691509030944),(969,12214788183),(970,14362787959),(971,15436529783),(972,8855198355534348337206),(973,120960977551503),(974,292766414593564689),(975,120960977592518),(976,8966158060200966676649),(977,67707557569739948162424879),(978,8117288054694580748433),(979,123154966519841),(980,1026919682966675601),(982,103366643802269),(984,133605830893746),(986,4169256927072885227558),(987,118211527385238),(988,539798076791232854780308357137),(990,436897547668422673),(992,4611978786491987329056),(993,1044962122311065775),(995,292766965087731744),(996,360331405596942367),(997,86322065391674),(999,8412728729038447321295),(1000,1040449725382910154),(1001,1026944424327389391),(1002,2914878323462559227926),(1003,128657893703713),(1004,481935193277063182),(1005,702630265642000443),(1006,8412557571358597644445),(1007,292759817121046542),(1008,14362312823),(1009,113261912449102),(1010,516155),(1011,117659958960158),(1014,1040432131183337622),(1015,69822218100018308717183008),(1016,963869287847886967),(1017,14315123807345938333762),(1018,98967590600828),(1019,117660227395642),(1020,14362271774),(1021,1013429225385042039),(1022,7986405406),(1023,12214788126),(1026,120960977592474),(1027,1040432681274720431),(1028,111607611670570),(1030,16309330098),(1031,4169446081556575019022),(1035,644048833722179606),(1037,16241320000),(1038,12214788160),(1039,123157517099104),(1040,133055269232704),(1041,1094504467595583658),(1042,1094503917571162290),(1043,680079280008585230),(1044,14832607381),(1046,13960339654),(1047,644050482989621270),(1049,68917073739273562312286415),(1050,120960977617103),(1051,1044962120432017583),(1052,1040432130981970062),(1053,7896143326083057901743),(1054,85766269542459),(1055,123702105399360),(1056,68916852234211894783967389),(1058,571983612963129057768875982880),(1060,100066027618332),(1061,114905475383328),(1062,8855495622802609111210),(1063,1040455773166624934),(1065,113812004274351),(1067,8892375592454766067885),(1068,133056343752823),(1069,1035930179346415643),(1070,72543814295617704243101838),(1071,1085492868750647503),(1072,123159933321309),(1074,131957301846188),(1075,1080987070167130256),(1076,4611978786491785805853),(1078,113811198918825),(1079,792727553399988360),(1080,53332488683552),(1081,12416630957),(1082,8117414163180929892500),(1084,5755924618690752282641),(1087,113812742193233),(1089,8523422700980582056135),(1092,7852679198),(1093,8523413693780991590574),(1094,563012083009683516),(1095,37783396506510982872784951),(1097,797172872333721632),(1099,1053944579064004651),(1103,1085485721589465289),(1104,8966158070098450620623),(1106,15772434587),(1107,1058466322848465038),(1109,8670879535235095822396),(1110,15772434575),(1111,8966171564952333508777),(1113,125908511481958),(1114,66524279136286),(1118,73753441105024531137265723),(1119,3947959051882494025745),(1120,8412692696942356586638),(1121,797205857883873312),(1122,103915594293390),(1123,96218677321870),(1124,1058466323049865370),(1126,1080959577744744497),(1127,6862751781111260905502),(1128,544757696257672149703024877708),(1130,3357573164031870754841),(1131,120960977600719),(1134,1094495120404332698),(1135,1013428127551529110),(1136,563012083009585200),(1137,1040449725315760270),(1138,8412710711340798976150),(1139,13960339611),(1140,968388282987135177),(1141,8412728729038447386839),(1142,111612242813070),(1144,118211594494102),(1145,1026944424662982860),(1146,4612231018861204095058),(1149,32989308665882),(1150,1026942225236975816),(1151,1026944424931451080),(1152,1058472919918108847),(1153,563012083009536042),(1154,120960977617099),(1155,14765744338),(1156,133605428519127),(1157,8486475169637500305608),(1158,544997684567400496),(1159,124801818386506),(1160,563012083009781840),(1162,123159932780577),(1163,126456253759655),(1164,1035928531555958934),(1165,4612167953620597465117),(1166,9003105598132460150810),(1167,1094477526070509718),(1168,1013423729169260689),(1169,1094477526070542490),(1172,8375384821547146109007),(1173,133603280773303),(1174,1040450275608510671),(1175,119311374598343),(1176,113812742299790),(1177,1094495120471548054),(1179,1094498968963555482),(1180,292766414593589277),(1181,1058466322915647686),(1183,6715398548333900587023),(1184,8855202846491604951089),(1188,64877696344126),(1189,127007620407462),(1192,109412682498185),(1193,67706560945655459191447566),(1194,65288746528717261354746001),(1196,481939042305957930),(1197,126458199982199),(1200,1008923976758140986),(1201,1040449725517127830),(1203,8892357563210970554536),(1204,1099011914909311159),(1205,824256049930616982),(1206,120410617757883),(1209,508960090113040416),(1210,7453250304037310570638),(1211,1094503914618151066),(1212,1085494518957400233),(1220,8855495625550381531290),(1221,1085496717980950733),(1222,133605831114962),(1223,43525941701110664744402992),(1225,896278454763905098),(1226,563013731270271005),(1228,6912720951),(1229,5571353593511147724826),(1230,1094498966547349654),(1231,67707778953249512037597367),(1234,8966176092744169717970),(1237,927841582420713487),(1242,1040450275608436886),(1244,15839617250),(1245,4464548950739855573017),(1246,8966198612941531087050),(1249,563003285842886688),(1250,3578947591070816616470),(1251,563003285842837530),(1252,8855495625552529318092),(1254,981863890114289680),(1258,1094478076094898330),(1260,355810211233259542),(1262,47151464560656416111845390),(1263,698105774689484831),(1266,119853277749278),(1267,1094504467595583690),(1270,563016481593196636),(1272,8929206035155875692742),(1273,1085494518957662409),(1274,968374535332282392),(1275,8966203116541158547657),(1276,972895730301067417),(1277,120960977551517),(1278,129207382007965),(1279,129207382007995),(1282,1094495120404332701),(1283,129207784521915),(1284,129207784669403),(1285,127008761258150),(1286,64877696245822),(1288,16443408573),(1291,819690870336127006),(1297,1044962122311327951),(1298,113813011087505),(1299,114363102478481),(1300,1040449725382910150),(1301,127008023118031),(1302,103916131229846),(1303,8412701696994047139994),(1304,1058472920455176334),(1307,100066028085276),(1308,1026942225639629000),(1309,13893156945),(1310,1094503916765667511),(1311,8855495615104014434446),(1312,129206576603281),(1314,118211460325577),(1315,132505581248713),(1316,133605830336563),(1318,120410416423054),(1321,131957033476273),(1322,73451099037217024275710150),(1323,1103513866007642316),(1325,6863008519275973943350),(1326,113812809629815),(1327,103366643802266),(1329,1013428126947156118),(1330,64987511112390551941013536),(1331,1058448728716075162),(1332,4612231007314720849945),(1333,1094503917571096746),(1336,1026924631440031901),(1338,4612230989720588820512),(1339,56523849801464234482458638),(1340,1026944424931295389),(1342,102816485294234),(1343,819754099772031030),(1344,1085463728873414798),(1346,113813011087535),(1347,119861331804371),(1348,1035927981598785678),(1349,1085463728604979342),(1355,1040428282691272873),(1358,539798077934701286174904016910),(1360,121509928083611),(1361,508942495175229454),(1362,486447590205251631),(1364,752135225852944398),(1365,8412701705241055846598),(1366,118211393167510),(1369,133055739773139),(1374,126458401571015),(1376,129207784317098),(1377,129207784546474),(1378,113259361722383),(1379,508963937799503889),(1380,15033565217),(1381,1085496717980573866),(1382,113253993013263),(1385,96768768688283),(1388,1080943078694838302),(1389,4612231017210728382493),(1391,6899915550115629490349),(1392,133055739805907),(1397,4612194984015260295197),(1398,98967590600768),(1400,16174022720),(1402,1040455773099507878),(1403,1094503917571063974),(1404,1094503917638443174),(1405,102816753819818),(1406,101716571013289),(1407,121510666354899),(1408,842269349196808334),(1410,119857237205085),(1412,981868288160776281),(1413,6863008500583537827867),(1415,1094495120404119727),(1416,8633639238577267539998),(1417,100066027626524),(1422,972895731106365592),(1423,102816149790865),(1424,1026944424327389329),(1425,13960339627),(1428,12416573609),(1431,544998782937980990),(1434,990912328639144093),(1435,584374197137547170308611612812),(1436,1094503917571219657),(1437,8523233530552564129959),(1438,6863017556719449718934),(1439,8892398125847945208020),(1441,66498779112442267255906444),(1442,72544072590563283458965672),(1443,16174022686),(1444,1040455772025569327),(1445,1080981022584717456),(1446,11812593830),(1447,129208119345182),(1448,129204831051806),(1449,129200737411102),(1450,117657408823312),(1451,1008921775722152029),(1452,8855364996965891448886),(1453,66196547657538609962229900),(1454,65288783476248604570755208),(1455,55617266144289887205113992),(1458,292760367212609550),(1459,508942495779250208),(1462,73450914556265487358607560),(1464,67706708519610247891116054),(1465,11812593819),(1466,1080990919329906854),(1467,563013181514416158),(1469,8265069165717538734161),(1470,8855504637700055998634),(1471,98967590600824),(1472,508965587134185520),(1474,1058472370632253582),(1477,539796867865386212505317269533),(1478,968375087236792473),(1479,1094498966815842487),(1480,67707889516557680544833558),(1481,8412728729038313152669),(1482,981868291314892833),(1484,124806650757288),(1487,1094492919233421465),(1488,1099011914909573335),(1489,123615100178952994213257234),(1490,990912328102273181),(1492,129207314825403),(1495,842273747780321437),(1496,1094478076094898346),(1501,127001244287006),(1502,8375664084311025746090),(1503,133605361377451),(1505,8154447287659701821638),(1508,981870484633411611),(1509,119857236893723),(1510,481917598943272974),(1511,486447588594638895),(1513,3948017612972643278879),(1514,85768014356507),(1519,8966144560948835467414),(1520,1094495120404390089),(1521,516143),(1522,7674566196924947480712),(1523,1035911484024561697),(1524,1099011913835569335),(1525,4464648029931456340016),(1527,8929233057849191170108),(1528,6936696433977169379421),(1529,702640713217089569),(1530,644064778452729887),(1532,1080993118353318063),(1535,6715425585332478287929),(1536,65289853400915678606860424),(1537,292766964349526048),(1538,15436013598),(1540,7969817691493806317718),(1543,3948040130970779901981),(1545,1026919682966642856),(1546,126456051982451),(1548,119858982215770),(1549,123315045737123898500644930),(1550,927843781712404495),(1551,8855477611151536537768),(1552,12214829175),(1554,1089999768120123498),(1556,8855477611151603654824),(1558,102266796171322),(1559,8855473062466562695215),(1560,119861129699418),(1564,131949382205495),(1565,131953610121328),(1566,1035927980054863896),(1569,837753100084912186),(1570,1094503917571096749),(1572,85769960824925),(1573,117658214129692),(1574,131955757604976),(1578,72543592795024993336680470),(1581,8154384211972057055372),(1582,8523418197380820164758),(1583,981886981669904411),(1588,79172824096784),(1590,102265051349042),(1591,114363102445713),(1592,129206509420689),(1593,131949382230128),(1594,1080990362393010288),(1596,1040450275608486038),(1597,126452159668339),(1598,119310837670039),(1599,806213056735731741),(1602,1040455771018895529),(1603,117655731068958),(1604,1080990368768385136),(1605,1035945572509343772),(1608,4612231018861204095026),(1609,680086977596620831),(1612,797195961876471822),(1614,37783396511001936975585312),(1621,1026941125121343645),(1625,945838393240854617),(1626,56825306493165181198278796),(1627,126450683093025),(1630,62871558931738411075223692),(1631,70729023419943536560660506),(1632,8486344547653435736183)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready1 : fits4 (runProg 6 (evenMask 217) (bank0,get4 bank0 0) prog1).1 delta1 = true := by rfl
set_option maxRecDepth 65536 in
private def bank1 : Store4 := carry4 6 s2563730 delta1
set_option maxRecDepth 65536 in
private def prog2 : Prog := (q (q (q (q (q (q (q (q (q (w 0x11dc5cc825b122d 0x8c00d8325171e 0x86c0a981f5048a 0x7844958215043e) (w 0x4ae14384890256 0x86c10f824513a9 0x1d4c2d8415383c2 0x636231818c842b)) (q (w 0x12141b48c5d08a1 0x185407485b0848b 0xc5a04dc09b0bea 0x7340b2425b878a) (w 0x9be088853682cb 0x24a143c7e50da9 0x3c43af40938226 0xae092802a862f))) (q (q (w 0x17f220bc2830339 0x36c13b44498506 0x1166290846e84ef 0x14fa140c01b0501) (w 0x43426244838fca 0x131606d857e892f 0x9c2274c0db13b9 0x1f9442242718fca)) (q (w 0x14fe06d86fa8a6f 0x19da2bfcbe30e5d 0x2ec32d45798af2 0x17f645a86108b4f) (w 0x1bda325c2870d21 0x1ce4305872b1236 0x197603687128cb7 0x182c2e286510ded)))) (q (q (q (w 0xa7c0538bf08ca3 0x2aa410646678746 0xb0e16184748d83 0x186a23ac481158d) (w 0xbba30dc6230a42 0x6c01542ef85ee 0x6c00f82f48d8f 0x13a6274869a8dab)) (q (w 0x2f605e801501a9 0x1bee2e8822f0d21 0x1cbe309876b0c59 0x25ca109c0b10425) (w 0x2b1420b47379886 0x1c2c2de4417860e 0x1cfe0a8896a8e17 0x1842169c2d30ef9))) (q (q (w 0x27623afc6231332 0x6dc104476b80e6 0x39406881028413 0x3f607e86a88efb) (w 0x111a2fec5fd0c55 0x1b1438185bb16f6 0x1b1438082d70c3e 0x148c34444478dd2)) (q (w 0x18d431147918cbe 0x173c21c85e88f57 0x1ece3c787088f5f 0x1eee3418c431385) (w 0x1efe31381bf0b51 0x1cbe39787c58c2a 0x185424485fd0519 0x181603686048f9b))))) (q (q (q (q (w 0x1b4a0b7c16f0c3d 0x10436647e587ea 0xed44e147e98c4e 0x17cc13186928fd7) (w 0x6c0694801907a 0x2f406748038026 0x33e3f286c2817b 0x3423f2c1c712cd)) (q (w 0xfb2405c10d0066 0x12d2408c3eb1566 0x32aa0c6c4af031a 0x4344a844af85d2) (w 0x1a5a25ac05b00b2 0x2812409c6a5065a 0x113c452481585da 0xe141958c1a9033))) (q (q (w 0x8bc315482b90e2 0x1de444f422f8b96 0x11ba3bcc2ab10be 0x189a418c7f9034a) (w 0x230c316483d8a9e 0x16a40b587de9087 0x6940248045041a 0x30123efc615006e)) (q (w 0x1f7c30942d185a2 0x1ffc312830b0256 0x23f449642d185a2 0x238c191833d0e86) (w 0xb443108c050562 0x1f7e4ca861485a3 0x100c1e4820f1809 0xb4400688ff080a)))) (q (q (q (w 0x11bc168c7f90c42 0xfbc44487de908b 0x188453c85ed0c5a 0x69442286290fbf) (w 0x18a6612846e834b 0x211605181f7013d 0x1a0c0558bd50be5 0x95c34b48479792)) (q (w 0x3d42d645f98bf2 0x3d42dc48518cc2 0x2c2c33448558d36 0x189c075860690c7) (w 0x18ac1dd85ca90d7 0x128e25186968777 0x32138c06d04e1 0xe4143487791ba))) (q (q (w 0x536297814c90f7 0x1e2a15ec2bd09b5 0x11c2297c23f1032 0xeba40cc54901ea) (w 0x11ba43ec365078e 0x11ba0cdc16b0336 0x189a440c0db0bf6 0x221635285c101ea)) (q (w 0x2a12428c8510c21 0x2ce4150488785d6 0x40421b464f8c9e 0x22261c386a88203) (w 0x2342448c1fb01a1 0xcbc08348958052 0x226605883a2820f 0xd5a44dc2331825)))))) (q (q (q (q (q (w 0x215430e4357876e 0x17a4078862a876f 0x22761fa89ec90ab 0x1c923d9c7b30d09) (w 0x1484451c689091a 0x136a454c0071912 0x8cc5af48b1836e 0xc36024830c916b)) (q (w 0x18542f6826316ed 0xfee31685ed07f6 0x1a7c31080eb0c01 0xfec20a811a8c03) (w 0xd8c43e868f066a 0x12241a8834b0542 0xf2c04183af0136 0xfee30080e70206))) (q (q (w 0x20c47f8ae1075d 0xf2c1fd86010886 0x188608180e501ce 0x23f43108a270019) (w 0x110c300809b11fe 0xf2c1fd8083075e 0x188608180e501ce 0xdfc31082c500d5)) (q (w 0x298c1e58443075e 0x40c07283fb0106 0x2c8c013462181ce 0x11447382e1005a) (w 0x16c00c8320805b 0x3941a280450126 0x180404d80e70206 0x1884625846e8c03)))) (q (q (q (w 0x230c5a6468f8912 0x2c141b48b56916f 0x6bc0db86809173 0x180c34787ee8d03) (w 0x2124305846f0a2a 0x1054304468f8912 0x22ee11682749093 0x230e51b8b1308dd)) (q (w 0x200449584891091 0x182c34782511186 0x24ac400468f8bea 0x8c3b8484984a2) (w 0xbcc1f78b051172 0x312c30481031092 0x17fc3058513146e 0x181c2fa860d0a9e))) (q (q (w 0xa22304c4870d1e 0x139423d42898912 0x11ec0b08b7489cb 0x12c65be84b082c3) (w 0x1a3e31689110c4d 0x932329c6530c4d 0xfa419f8ba108ae 0x1094395445786d2)) (q (w 0x213c273860e884b 0x762273c2b11446 0x3064354844d040e 0x80c61085190c56) (w 0x183e2a780fc840f 0x81e10388498a32 0x18ac1018581103d 0xa8245cc5190d52))))) (q (q (q (q (w 0x12f4103439b8736 0x3c1018525000e 0x2712103c23b0a3e 0x1a079c81f01e6) (w 0x147c00785251212 0xd1c3ae80f29187 0x1c2a483390686 0x1c6431582030a4a)) (q (w 0xdc45c40f38a32 0x2c407983230a9e 0x146431588c31832 0x80c29280070562) (w 0x1c4b1892d00da 0x1b5c21240f38a4a 0x3c227854f103e 0x230c60c80b10a3e))) (q (q (w 0x14643158203040e 0x146407986d1040f 0x10965fa832281e7 0x81c36882b110be) (w 0x306407983651092 0x80c29280071186 0x1c64315851f001e 0x28ac00640f38a32)) (q (w 0x217c3a188a0840f 0x207a424c00d040e 0xfbc1da854f10e2 0x207a450c20301e6) (w 0x102c47f8a370842 0x24cc39d806d055e 0x3cc424862b1142 0x149400385190e32)))) (q (q (q (w 0x183c28f800f0406 0x3e10187970a32 0x1bfa079c34f1215 0x80c3cb434f996e) (w 0xac4459839a8843 0x183e49683650737 0x2dfa16fc1dd05bd 0x2e7c1e581bb12aa)) (q (w 0x3f442a85c50106 0x18ac35480e501ea 0x42608486de9143 0xfb224ac10d0929) (w 0x41a062c0c50dfa 0x7b43f641078786 0x1b7e01283248787 0x5460ae815108f9))) (q (q (w 0x1fba37ec3370e8d 0x63c5de48b38912 0x201c57d8aec9173 0x1a7c38a84dd0386) (w 0x922461c141034e 0x5040d388071172 0x13c428286a89173 0x2fe422288b903aa)) (q (w 0x206c355817d1186 0x2292278c1e1066a 0x5f42788a671172 0x159427081d289e3) (w 0x2bf40a081a70966 0x20e400f8043100e 0x230e0c2869a89c3 0x3242270c17f09c1))))))) (q (q (q (q (q (q (w 0x2bd435486ab088a 0x13840ea81411202 0x232e3228821066a 0x304c57681911045) (w 0x2be40ee84d302ba 0x138627081410d3e 0x10c2e985830b61 0x195c30a806d0106)) (q (w 0x13c4270814101b6 0x232c0bf8839006e 0x11ba270c64509c2 0x1912278c0db1036) (w 0x200c27445838092 0x21c077887711ba 0x7dc11987ed0ba6 0x70c09881dd0432))) (q (q (w 0x138c5a6801f0036 0x50427886150d3e 0x7de2d885830c8a 0x201c26981dd0fc9) (w 0x191434f81f71007 0x134c32241f789e2 0x16c423a86a49197 0xc4e151831288eb)) (q (w 0x19140d78475106e 0x160c34b81f70d4a 0x2e020fbc8cb0b62 0xc4c34b8b23064e) (w 0x1a940e9815d106e 0x6242d884e10d46 0x7dc0d581af1072 0x57a189c6450282)))) (q (q (q (w 0x41c578415f804a 0x1aa42d8815f0d2e 0x1a7c40182330ba6 0x71c57681dd0fda) (w 0x6ac41c81890626 0x1914278814103ee 0x71e01d8696820f 0x20e40bd84730cf5)) (q (w 0x145c3228107006e 0x71a0fbc6a90d32 0x57441b86150562 0x71e0a080370356) (w 0x57c34b803b0c29 0x2bb40ee8b9f0fda 0x6ac0c481f7038e 0x16c408380371072))) (q (q (w 0x41e27886450282 0x238c34d89590d2d 0x20e40b38025177e 0x111427086a30086) (w 0x774403814102c2 0x7040e28aed09e2 0x41e08386450392 0x1aa408381cf0d31)) (q (w 0x41e32284d301b6 0x230a0afc5170a59 0x121a06dc67b01b6 0x17a42f081c18a2a) (w 0x7de20a8334838f 0xe944d243138bd2 0xf242ef831314aa 0x12242a781c7078a))))) (q (q (q (q (w 0x11d61b488bc8627 0x124221cc4390b9d 0x14642e784a5083e 0x174412c85e30972) (w 0x1e8220fc5e908de 0x25a427f8b99074a 0x24ac508826704ca 0x146419a85cf03c2)) (q (w 0x17242f4846f0a26 0x12241e2841f15d6 0x17ac2a785e50ba6 0x26321d2c3130bc6) (w 0x1dc41b482d5121e 0xe942ed8415066a 0x10ec2f585e50972 0x17a41e284890a9e))) (q (q (w 0x17a2189c3130bc6 0x122418985e10b12 0xe9614d87788627 0x11ca20fc3431455) (w 0x174419a85e90a26 0x2c41b2891c8923 0x11d422185db1642 0x22342a0850307de)) (q (w 0x12442a785e50972 0x17ac12c85df01ca 0xc4c2e580f50b4a 0x23ea23ac5d30ba2) (w 0x12dc05885411492 0x113c40a89b90bb6 0x17ac12c84750bc6 0x17a428a85e10ba2)))) (q (q (q (w 0x124407385d30b96 0x1fbc3d74475890e 0x17442e985eb04b2 0x153c2f2848908ea) (w 0x1b410841c7838e 0x12241898933080e 0x4ac3d742118b96 0x1224108800d0616)) (q (w 0x15542f44211838e 0x178223ac33507de 0x11d42f5449186b6 0x11ba108c21108eb) (w 0x34185812b187a 0x12960e38489080e 0x83458e81e10b4d 0xaac03685d70f0a))) (q (q (w 0x1cec1b4893311fe 0x172407380ab0bb6 0x12240e385cb0bbe 0xcf410340ab8626) (w 0x101c53c84a5001a 0x84423a80ab040f 0x81c2e440ab8bbe 0x17ac2e980ab04c6)) (q (w 0xd3424842078bbe 0x2ac13185c9040e 0x174c24485df0bd6 0x6dc58f820c8157) (w 0x12244708207835e 0x153c2f281c70ba6 0x81c14542118bd6 0x39408885c904c6)))))) (q (q (q (q (q (w 0x80410642078886 0x98c14581af036e 0x174c07281110b92 0x17ac2a785e50912) (w 0x3ca100c2110bc6 0xcd40f08365104a 0x2c842f48439082a 0x178c1008443068a)) (q (w 0x122418985df0422 0x81a100c0ab038e 0x71c2e98201064e 0x17ac2a785e50912) (w 0x2752055c3130156 0x173c0fb812b0826 0x17a42f281bf04e6 0x3d4145825101ea))) (q (q (w 0x2ac2d285e5037e 0x153c2e985cb038e 0x1da42d140ab8912 0xf5c27941c78076) (w 0x14140eb855508d6 0x2bdc19a41d78a32 0xfc41f987f283ef 0x81e24283348403)) (q (w 0x8462d6803b0cc9 0xc4e2e2803b0da1 0x1d419ec0730155 0x7ce23281f287af) (w 0x3a601c80e9050d 0x17621f9c5010669 0x8c542433d867a 0x46c2bc44138562)))) (q (q (q (w 0x18ac05a82810dca 0xd6a209c0a70826 0x1224186835b8256 0x104e20987230616) (w 0x9345bf818f01b1 0x104e209886d14fa 0x10e649188390e41 0x20e41818a6b0cb5)) (q (w 0x2ec00d84130da2 0x11d63158023016a 0x1aa4128889316e5 0x1c843c58bb11142) (w 0x11d62a484750f2e 0x1cfc31c8adf16fd 0x3d401b81db0dda 0x41c31580430b8a))) (q (q (w 0x5040d3824f0332 0x76e23a85490872 0xa9c587811b0ca1 0xa9e5bf818f04ce) (w 0x1cc42e283310ae1 0xa9c54b84dd038a 0x1e543fe8a7d049a 0x1b440ed86770606)) (q (w 0x76e23a85490826 0x11d40ed8cc10f2d 0x18ac07a86a883b7 0x5ec0ed42a78b8a) (w 0x46a0edc48908de 0x185431080070a2e 0x1224237811b903a 0xf2c1fd84428827))))) (q (q (q (q (w 0x3943fc87ff05a2 0x10e6075860885a3 0x46c08180e705a2 0x8c5a1411b890e) (w 0x18b2168c0191642 0x194a23ac615119e 0x18b42d48613020a 0x1bca242c5cb0c2a)) (q (w 0x1be45ca85b90f72 0x3c42d244918d36 0x3d42e544a58b52 0x25d2082c4a5020a) (w 0x3b421b44a58086 0xba420583e681db 0x180c076862287cf 0x1dec1b1872507ce))) (q (q (w 0x1dfc1908745064e 0x11438689210dfe 0x31fc31140ed85d2 0x27241c0845309fe) (w 0x1a2414e827b0e3a 0xba41b1872512da 0xba4022877f050a 0xc82076c0ed041a)) (q (w 0x1c3430180ed0ef6 0xe06364804505d2 0xba446b883307c9 0x23fc3e78a4487cb) (w 0x208c19a43e587ca 0xda61b4833489a7 0xcd20eec1dd0669 0x13f419a41df83be)))) (q (q (q (w 0x13ce27d833489c3 0xcd227dc4ff0669 0x13b422a444f889e 0x13e627c833488ab) (w 0xcd21b7c4ed06dd 0xd9c19a436586ca 0xdc6276837086cf 0x20820f0c1e10669)) (q (w 0x13b440d44fd89da 0x140646e833489ff 0xcd2229c4ed08a5 0x263419a4549926e) (w 0x15e64bb83348ae3 0xcd22c1c91f0669 0x13b44f845a5934a 0x17264fb83348b73))) (q (q (w 0xcd22e8c75b0669 0x168419a459f8b3e 0x175e4f383348b43 0xcd2285c4ed0a15) (w 0x13b411345d98e76 0x176e52a8334844f 0xcd22e6c5cd0669 0x13b40f344bd897a)) (q (w 0x177e276865683cf 0x159a2f0c9bd0669 0x1ec419a456789da 0x19165c783348bc7) (w 0xcd2288c5110669 0x2e8419a465196da 0x195e4b483348ca7 0xcd232dcbb10669)))))))) (q (q (q (q (q (q (q (w 0x22bc19a44318862 0x1a7e5f483348d33 0xcd219fc33f0669 0x1e0c19a46c9977e) (w 0x1bb649983348dcb 0xcd2166c2cd0669 0x2f7c19a471d97c2 0x1cee53583348e47)) (q (w 0xcd239fc99d0669 0x13b411f475b973e 0x1da62768858847f 0x1c823bccc450669) (w 0x13b4136472189da 0x11a6276846884db 0x9da3bfc4ed17dd 0x2c3c19a427789da))) (q (q (w 0xd2627683488f07 0xc0a2cec4ed0b39 0x3419a430389da 0x5a60b48334801b) (w 0xcd23b8c7710669 0x83c19a47979256 0x1e864918334841f 0xcd23d7caf90669)) (q (w 0x13b43a547b193aa 0x4ae09583348e97 0x7920a9c1530669 0x91419a41e589da) (w 0x1cf6276873c848b 0x20423dcc80d0669 0x109c19a47ef89da 0x1fce43b8334884f)))) (q (q (q (w 0xcd2314c4ed0c51 0x212419a480d902a 0xb7e16f83349023 0xcd2327c64f0669) (w 0x28f419a460f8c1e 0x206e43e8334902b 0xd3222bc4570669 0x13b4278434d89da)) (q (w 0x13c6401833489db 0x21d208dc11b0669 0x12a430143358042 0x208625486889007) (w 0x53e26c814f09ad 0x19aa411c03710fd 0x122420a482590e2 0x15a41bc6771067))) (q (q (w 0x3ac3084849812e 0x2f9242cc5f10cc2 0x216243ac85901ca 0x110460048778052) (w 0x3fc330487d9642 0x21d443ec87d10ff 0x21d642c80e50cda 0x19b4072887d10b1)) (q (w 0x33441b87f290fb 0x11400f801b0112 0x2164072809d0052 0x296c2aa489390ea) (w 0xfbc06387f3049a 0x198407f84430cee 0x22400e801f0036 0x21f433c80e50122))))) (q (q (q (q (w 0x21d442c8893008a 0x12dc486866e8123 0x294c18482b308fa 0xf2c21d86770ce6) (w 0x3fc2a783cf07a2 0x17c0d781a30cc2 0x21f43368029003e 0x28c43a8859008a)) (q (w 0x29fa048c0e50122 0x17c06a815903ea 0x19b4590840f10e6 0x3fc14e885901ca) (w 0x26633080910132 0x264063c3cf01fd 0x31a04cc6610cda 0x19b433080990066))) (q (q (w 0x2c84221409990b2 0x7d405a8268818f 0x103443980cd01aa 0x9a20d1c85901ca) (w 0x68c07f43d1831e 0x68e048808f10ee 0x1fcc12883ef0c79 0x6c0448cb5019a)) (q (w 0x19e40728045003e 0x24443b808f10b2 0x15c59080fe811f 0x19b433081a3011e) (w 0x17a047c87701ca 0x3fc590823702b2 0x211443b80910cda 0x394047809f00ce)))) (q (q (q (w 0x23e33088590132 0x29e4221801b0929 0x13c026804b10fe 0x2c42c80e50cda) (w 0x7d411b404b811e 0x12cc4708670809b 0x65401080230d02 0x1e1c02d83270696)) (q (w 0x19cc42c867901ca 0x2dc543404f8cc2 0xf2c0fe81ef09f6 0x63c2218a7f106e) (w 0x24060804f00a6 0x29e42a780e50096 0x19b442c808f0016 0x19c04b80c68097))) (q (q (w 0x1aea027c00b14f2 0x2c53c803300a2 0x35402580cc80a3 0x19b453c804f00a2) (w 0x23c005885901ca 0x1982025c85110fe 0x12c2e7861101e2 0x198421487c0809f)) (q (w 0xd943e9408f809e 0x32048c3ad1452 0x121a04cc7950606 0xf6433040c1982a) (w 0x101c00640ff80ea 0x11c019805a8347 0x12342d681af0c82 0x11041e782a50f1e)))))) (q (q (q (q (q (w 0x19e4308804f0cda 0x19d20f7c10f0cc2 0x16b211bc10f068a 0x19b40f78237054a) (w 0x153c339865f0c22 0x122404786610cf2 0x23a0f7c6790cbe 0x42af80810116)) (q (w 0x31a000c6630c62 0x1bc2e787fb1036 0x2643ca87930002 0xfc036811108e6) (w 0xf5413e844d0422 0x1224308804f0cda 0x7bc332865f106e 0xda405b83e88003))) (q (q (w 0xfe41b8407000e 0x19a401f879308dd 0x633c84890002 0x74201fcbf90ca9) (w 0x19840df8489009e 0x71a047c54f0ce6 0x1224308804f0796 0x23c2a786730662)) (q (w 0x2e92047c4890a1a 0x113c5fc40c785c6 0xb542508670837f 0x17bc3e88747088a) (w 0x2974048844111e6 0x1624337846f0f2a 0x1224336808f0cca 0x153c33b86730cf2)))) (q (q (q (w 0x14c41e0408f906e 0x24602781b709ae 0x12e4338844f1371 0x19820e3c673096e) (w 0x71c33b86730122 0x20dc2a786790cde 0xa2c09e86dc8123 0x122402782510dce)) (q (w 0x42a786730cc2 0x190402180010f5a 0x19bc04785ad0122 0x12242c4848908de) (w 0x3c61640018cee 0x23e6218870801f 0x1d22048cbcb08d5 0x2ec25e41c79106))) (q (q (w 0x744364845683a3 0xda4482877083a3 0x19b4475882483df 0x7bc1f783b5009e) (w 0x29c4e286108423 0x23fc228866b1192 0x13c2e6892d0912 0x7bc0e883690cda)) (q (w 0x8de10886ed00da 0x197c30884230be1 0x1b40278ba9101a 0xa961b482110dda) (w 0x102c2f8825d0481 0x74422882af0cf2 0x7bc33682110bb2 0x7541bd861084bb))))) (q (q (q (q (w 0x197c12e850309f6 0x19e420585f106d2 0x17640e88451055e 0xa940f7866d0422) (w 0x1e140d6864084bb 0x12244b686c9003e 0x114423b825d0c22 0x7441b4804f054a)) (q (w 0x844376806d0bb2 0x30520e8c2370cca 0x1b5c38342119116 0x97616b86f6846f) (w 0xa9640087db0d55 0x121a1bdc525090d 0x19b438c83cf8a32 0x11064198718881f))) (q (q (w 0xa2a22bc4071669 0x147c243447d8912 0x110432b840e892b 0x1c62207c46508be) (w 0x13443dc44418382 0x1c3c0b584730a26 0x1224231820d1372 0x2bb4207868704b2)) (q (w 0x4bc09681290fea 0x1ee2231c45f0e32 0x2ffc105812f03c6 0x4cc23187c30cda) (w 0x117c220870d08f6 0x2bb4207868708c2 0x4a6097812d0252 0x4b6244861b08dd)))) (q (q (q (w 0x1cba097c0451591 0x12a4095836502ea 0xc2c244801f0756 0x188c30a85a90216) (w 0x184a085c12d0252 0x321c0958bbb0dc2 0x18542d481b5090e 0x82e244820d006e)) (q (w 0x16a44fa81090c55 0x82c244820d0c2a 0x426024810b0616 0xc2c095859d06e1) (w 0x1f14117828c8217 0x153c4168345020a 0x20c1d586150912 0xbac588420b9062))) (q (q (w 0x31ba146c3250c5a 0x114313828d064e 0x4243b2828c881f 0x187c1d58627081e) (w 0x17b2146c8310416 0x8c19380cd07ee 0x46419283230032 0xbe430f83ab0212)) (q (w 0xdfc1c180830416 0xfde41883630c3a 0xeac1fb834718dd 0x23b454243f79062) (w 0x6dc022820d081f 0x189c14681af0f8a 0xeac30a848907ee 0x1ddc0ba428d9062))))))) (q (q (q (q (q (q (w 0x31ba1d2c129074a 0x12141fbc1290ef6 0x94011836f0f42 0xa341d2808305d2) (w 0xc92220c8310756 0x1104105861f0212 0xc7a084c8310756 0x424105c0450ef6)) (q (w 0x20c41d5828d0882 0x122440b41098252 0x1f4c17c8712851b 0x4a401b808300da) (w 0x124244820d063a 0x33404d431f8212 0x4c070844181ca 0x289403684890036))) (q (q (w 0xdfc1c180370212 0x112218fc325063e 0x12242de82e906b6 0x1c84095435b8616) (w 0x8542c9835a88bf 0x1dc05542158912 0x183a03bcac9020a 0xd6e233873d1296)) (q (w 0xd6c10b824f0891 0x85417480250046 0x20c18f832300ee 0x8560368109074e) (w 0x34c08c83830fa5 0xa7c42383ef0cce 0x466094835d0746 0x1a6c34182590df1)))) (q (q (q (w 0x46612882470232 0x4ac1b2885f0921 0x1224377846f0a36 0xa7e09480830616) (w 0x1de03b844d04d5 0x5145d7854f0efd 0x91c462813103a6 0x46414f80770256)) (q (w 0x85c191886d0032 0x8c41c81a9035a 0x85410682e9004a 0xc7c16a80830912) (w 0x4a4185806d0212 0x1a2203bc31f003e 0x146c22f86ef089a 0xc2c244835b08de))) (q (q (w 0x4661b283a700da 0x31520a2c1450e95 0x834240824f0596 0x85c0a288391446) (w 0xc9c03684890232 0xd1c17c836508aa 0x42419183450ef6 0xba403b80450106)) (q (w 0xc7c011802505d6 0x101c3cf40778252 0x46409783248233 0x3320a2c2e90c02) (w 0x4bc56480291262 0x11020d4c11b01ca 0x332009c01b0026 0xc920e9c0190046))))) (q (q (q (q (w 0x6a422183450026 0xe0c072811b03a6 0x2a1c57f836b06e2 0x1e2c2374145828a) (w 0x9403b84891072 0x43c0e941a9803e 0x74c0868448842b 0x12240d4820d093a)) (q (w 0x424043814500da 0x42c1b5838315fe 0x289422441a980ee 0x91e2448a85041a) (w 0x91a14fc8170649 0x514036810b0352 0x82a0d4c10900ee 0x122414f420b8252))) (q (q (w 0x1dc084814500da 0xc6a03bc1a905d2 0x4a41f182e9051a 0xb140cb8ac8828b) (w 0x18042578407057e 0x516094814501ca 0x29c05b811b01b9 0xba4244814507d6)) (q (w 0x51428e83a0828b 0x4241ae806d000e 0x51603b83ab0546 0x12720cbc10d0f49) (w 0x37405381970256 0x4aa0d4c30b0912 0x44c22142478616 0x3f40d4428d868a)))) (q (q (q (w 0xdac00383830a2e 0x2a1c57f828d06e2 0x1c1ae82a30742 0xb2e5aa846e8353) (w 0x41c33d80390309 0x12241db82cb01ea 0x33400b8838830b 0x29c01b820d021e)) (q (w 0x3740708449093a 0x2bfc244810b030a 0x11fa085c36b0706 0xa6c43384891076) (w 0x122423f410f9592 0x138c44d84f0830b 0x12441c81410356 0x4a4564810f030a))) (q (q (w 0x616466828a821f 0x6a40858247021d 0xdac1b8829b056e 0x21c084806d028a) (w 0x1a7203bc0770756 0x200433d41099112 0x1d34354410b854a 0x51603b8088821f)) (q (w 0x27120d4ca5709c1 0x2dc2123cb91108e 0xbac14f428b886a 0xbac2c6429f8912) (w 0x2b2414f861f13ca 0x31c40a283ab00da 0x219214fc1450756 0x12cc4a58143024a)))))) (q (q (q (q (q (w 0x221c00e86d508a6 0x24ec45382e70a52 0xd8c17381750252 0xeac03b829f06d2) (w 0x11ba0a1c129028a 0x1dc2448a850422 0x5141b484550756 0x1d7a108c2e90286)) (q (w 0x1cba14fc48900ee 0x288c27c8ac9049e 0xe6c01280230592 0x1dec42f846711c6) (w 0xb6a152c12906ca 0x1241068ad90d82 0x1dec31382a5006e 0xc9c244836510be))) (q (q (w 0x51414f83ab1452 0x1a3c31242a58252 0x139c06c42cb864e 0x222c02486df0596) (w 0xa9422a84790902 0xeac03b829f1452 0x103a06cc143028a 0x115444584e70092)) (q (w 0x12436f8a88853f 0x52214fc29f0292 0x91a0a4c5671116 0x8c0cb81490206) (w 0xa7c4338045064a 0x1b42448085105a 0x50c22a80d900ee 0xeac2dc837f0706)))) (q (q (q (w 0x5261088145074e 0x91e07281d30205 0x5140a4884f0181 0x50e03b814308aa) (w 0x83423787530e15 0x93a0a4c489061a 0xb24511829f89f2 0x119c192860f004a)) (q (w 0xa7c44542a59452 0xa7e1528049003a 0x52414f801b1261 0x3641d3806d07ee) (w 0x5141d5814306ca 0x11342db414980ee 0x10d4374429f8f22 0xa7c51483270516))) (q (q (w 0x27342c3869a8517 0x1bcc514877b0df2 0xe9437486830b6e 0x50c0a4828b06ca) (w 0x5141d5821101b2 0xa7e094806d00ee 0x113434283f50d25 0x3640a4828b053e)) (q (w 0x1dc0a283ab0422 0xa8206cc48700da 0x82c1708019197a 0x526094877b008a) (w 0x21406c80e51592 0x50c1b283ab00ee 0xc0c24340d9828a 0x20b43e983650287))))) (q (q (q (q (w 0x1dc06c81450756 0xf8457f40778252 0x51650b861481b3 0x4a41d483c70ee9) (w 0xa2e03b86488423 0x3214fc0170855 0x71c09a42a586de 0x4d6094820d08aa)) (q (w 0x71e0178c5b01a1 0x1dca150c1290541 0x4a43ae42cb8252 0xb8609488e485b7) (w 0x23ca173c1290fa5 0x4a43ba430d8252 0xd6e09485a4863f 0x1d0a098c1290261))) (q (q (w 0x4a420543718252 0xe8e09485da8743 0xdca1d3c1291555 0x4a417a43738252) (w 0xc6e094831a85eb 0x2c821d4c1291181 0x4a43e743e18252 0xfde094885e87c7)) (q (w 0xb02205c1291471 0x4a439142c18252 0x10ae0948a2e881f 0x83a0bac12902e9) (w 0x4a447f420f8252 0x11260948b928883 0xd4a22fc12914f1 0x4a405243538252)))) (q (q (q (w 0x11860948840814b 0x24a231c12914e1 0x4a460940938252 0x11ee094877a88cb) (w 0x1f7223fc1290a51 0x4a438a44818252 0xb4e09482d2890b 0x1f92248c129095d)) (q (w 0x4a42f3449d8252 0x12be09488108953 0xd32268c1290c9d 0x4a4168434d8252) (w 0x135e09484f085a3 0xf921f3c12907cd 0x4a43d443e58252 0x146094805089c7))) (q (q (w 0x32a094c12911d5 0x53423744e780ca 0x12ec2b48595033e 0xddc26c84db08b6) (w 0xf7c21a81b9057a 0xa4425086be829b 0x536141814d052a 0x67e149829511e9)) (q (w 0x6e6496807718f1 0x2262141c037062d 0x109a15ec2930522 0x262c32982a10716) (w 0x1afa18bc44f0b92 0xa442a786b30956 0xd5a1bbc6b10526 0xb821abc293051e))))))))) (q (q (q (q (q (q (q (q (w 0xaf430b42e19336 0x116e31786bc857b 0x1ae414a82910941 0xa4414787408977) (w 0x13c63a086b289b7 0x12f228fc44f08fd 0x1af2294c44f037e 0x2822298c4870a32)) (q (w 0x12dc32c455f889e 0x2054176867d0bae 0x1a542af83ef0d7e 0x1ae22afc5310cc6) (w 0xa442a786bf0942 0x17da250c6b7052a 0x2dc08d867d1272 0x12822b4c6950176))) (q (q (w 0x116c35c44a18abe 0x1ad414a828f0a9e 0x136c09542958942 0xa5435985310cc6) (w 0x116c239867c88b7 0x1adc25d86be88b7 0x148435a86ad0a3e 0x116e35786b908b6)) (q (w 0xa3c148829509e1 0x116e35c845b0943 0x15a2250c4a10d71 0xb842198647036e) (w 0x5405b86170206 0xba44838501014e 0xda425084890d5a 0x1acc34a86b908b6)))) (q (q (q (w 0xb8430b445b852a 0x14045f980a711ce 0xba441a84890922 0x1acc34a8a47050a) (w 0xb861b4845b052a 0x104250ca810c8d 0x6c2cc85b3062a 0x1224148828f014e)) (q (w 0xa54359861708b6 0x16cc3c284a0851f 0x1404036801f0b46 0x122407c828f081e) (w 0xa5435986950c2e 0xb8435686c908b6 0xb8628b86bc851f 0x1acc17083570d79))) (q (q (w 0xa3e14786af052a 0x5cc0a9429586ee 0x12240e786bc82e7 0xa4c148817285c3) (w 0xa3c35885310cc6 0x1ad40bd883882e7 0x16cc28a86470086 0x3c4388846f0f0a)) (q (w 0x1e5c2ea861704a2 0x4ac0b9806d0106 0x1a5424482e10d5e 0xa5435c85310cc6) (w 0xaf433e41738d7a 0x5ce14786b102e6 0xa3e0dc83710fa1 0xac40dc83c5063d))))) (q (q (q (q (w 0x1afc289819e8523 0x1d220b9c1730d7a 0xd6a0cfc44f01ae 0x7cc56583a30536) (w 0x55c22784f307e6 0xe8a0f9c1f70ba2 0xd9416f81311596 0x17440ab844f0536)) (q (w 0xa4e0cf81f303ee 0x2cfc1d882170351 0x13440f9829306d6 0x7dc22784d31586) (w 0x17820d4c19f0ba2 0x168459f849b0532 0x942eb818d03ba 0x17440ab844f0352))) (q (q (w 0xd6a0abc19f03ee 0x2b0c15082af06d6 0x19420cfc157089e 0x133c092849b05d6) (w 0x134c1b2854f0353 0x67c14d8ac30e76 0xfc19f41f3889e 0xebc5ba849b042e)) (q (w 0x153c26781a9024a 0x2b0c268873b09a6 0x113c0cf85a10536 0x942eb403f83e6) (w 0x153c2f0419f807e 0x67c256829d0353 0x77432a41f3807e 0x6320fbc44f024e)))) (q (q (q (w 0x113c3d781f71676 0x5840938b3c83ef 0x113c0fb82c30936 0x1cfc0938b448527) (w 0x35c0c082930a22 0x130c1ad82b30756 0x12b40ab844f0542 0x35e0f9803f033e)) (q (w 0x67c25682990351 0x141c150403f807e 0x67c01f80d7089e 0x1bc5d1403f83e6) (w 0x84c30a406f82e6 0x55e203844281af 0x1daa0cfc3e10885 0xd8c15041a981e2))) (q (q (w 0xa4e659897283e7 0x1bd45808a7d0261 0x1054315417d82fa 0x10441bf82c0852b) (w 0xb0e0f982c0857b 0x174c2d880ef0c29 0x225413740ef820a 0x18b407886aa820b)) (q (w 0xa8426889b485c3 0x78c26381f6862b 0x14440938c1e83c7 0x2b0c17d817f03c6) (w 0xcfc1b283150532 0xd941d741e3889e 0x78a18ac4d1062a 0x113c26182fb140e)))))) (q (q (q (q (q (w 0x16420b41e3862a 0x4c40fb8c8502c6 0x13dc22788ad0a22 0x6842bf4163969e) (w 0x7fc3be83350216 0x2dd427081331422 0x2d3c0b1812703ba 0x13dc24484c303c6)) (q (w 0xbfc3a780170fe6 0x5fc0bc81810bae 0x59c14e8021004a 0xfc22783151586) (w 0x113c18a8ac30d92 0x1a744e3869a824f 0x5e6244845882c7 0x29020d0c4890729))) (q (q (w 0xc3416341e388f6 0xc9418e83ad008a 0x122461d846e83ef 0xb1e15885ee83ff) (w 0x1cec22780231311 0x6043aa42fb8302 0xc7643586a4862b 0x1c0a18fc489097d)) (q (w 0x189c18e80f908ae 0xc9663a8486863b 0x190a19ac3cb075d 0x14402d43578912) (w 0x1461a2809300ba 0x17624480f90ec5 0x38206ec48901b9 0x122406f40e18912)))) (q (q (q (w 0xdae244894881bf 0x16621bbc48910d1 0x12244e2437f8912 0xfce2448a0c872b) (w 0x156a208c1730ab1 0x5cc14b441582e6 0x105e0b98552852f 0x83222cc4891375)) (q (w 0x122453a420d8912 0x11be2448b2e88b7 0x67224dc1730981 0x12242d1419d8912) (w 0x73e24481ce8943 0x2a721dec1730779 0x122423844ad8912 0x12ee244876288e3))) (q (q (w 0x20aa25fc4890c51 0x12241b044c182e6 0x130e244868086c3 0x1b720cdc4890335) (w 0x122406244c78912 0xe062448380818b 0x3b20b9c1730401 0x122440140ed8912)) (q (w 0x4d624481348403 0x2082267c4890a19 0x12240c244db8912 0xa562448294830b) (w 0x189a244c9c30e65 0x832278c6a501f2 0x1b6c24344f393b2 0x141e05a87a089ef))))) (q (q (q (q (w 0x8340788c931231 0x13dc0b881e10d4a 0x86a286c6270d9a 0x3c414482211926) (w 0x8343cb862704a2 0x1b340b881e10d4a 0x14c605d840e8a3f 0x83453e84e30f05)) (q (w 0xc7411285c113b2 0xb5417486cd0c4e 0x14c41f6806d0d92 0xda435287030176) (w 0x169c0de8a5e844b 0x2764364801f041a 0x4a422085cd0d9a 0x181c07583ed07d2))) (q (q (w 0x1a941b4822508ae 0xc7605380dc837b 0x181c35280eb037a 0x1b41b4822508ae) (w 0x121a0dec5310c4e 0x28b411c4225860a 0x87c3cb821b0f32 0x1cc461d851903c2)) (q (w 0xf2c1128467090e 0x13de09584f6860b 0x7fa286c50d0616 0x179428681b90a3e) (w 0x11dc288450d860a 0x7fc0f0875b043e 0x89428683050762 0xc2c0dc84f6843f)))) (q (q (q (w 0x13c62788702860b 0xb5c38184ab0e65 0x1b3415a81270e4e 0xec41d7835d060a) (w 0xc160de86f3043e 0xec418282af0449 0x6f424486f2844b 0xed410f84f10e06)) (q (w 0x4ac0ff41bd844a 0x3c4070421f8616 0x8342f286270fd2 0x87c0ff81710106) (w 0x5c635281bd00da 0x2bfa007c203001d 0x145c1cf41bd854a 0x87e3ff848683ff))) (q (q (w 0x11c42e0847b11cd 0xa0410680a70c4e 0x30bc3ce85bc844b 0x1a2435086030702) (w 0x83405b80a70616 0x153410642a58502 0xe40a643059002 0x16c435186150d3a)) (q (w 0x12a419382e7060a 0x1484152873b0642 0x6c010800705d2 0xd9c05b811b044a) (w 0xa04106830b0256 0xc8201cc48706d2 0xba400d803907ee 0x21ec3fb403986ce))))))) (q (q (q (q (q (q (w 0x121c62587f916aa 0x3a42fa414d841a 0x124408d814c81d3 0x1404185812b055a) (w 0xfb41b38175050a 0x536174831b0092 0x19ec0bac2870be9 0xa066458486844b)) (q (w 0xa0414381790d11 0x4b608d812d000e 0x534106878b0a59 0xba4280831b0092) (w 0xa063c08486829b 0xa1e1748501000e 0xbe4097847b0dd5 0x46c24884070f4e))) (q (q (w 0x6240c142a581ca 0xb14013843300b2 0x11ec0f1820b0052 0xc6a02cc2e9008a) (w 0x170c454418385d2 0x1ecc185812b090e 0x2334106830b0256 0x4ac02c81830092)) (q (w 0x5341f785010616 0xfb41b38287054a 0xa6420c82e907d6 0xba41f583ed06ce) (w 0xc6c022818480b3 0xbd4248883b0216 0x1404185812b00b2 0xd9c14382a5029a)))) (q (q (q (w 0x16617483eb07da 0x4b40a6c2ad1059 0xb9c2208183006e 0x14041b38059080e) (w 0x4ac17483ed07d6 0x6c52640598616 0x2a84483412d80b2 0x1b1a0c2c0590072)) (q (w 0x137c51f846d0aca 0x12cc1608083022a 0x167c2288b850a1e 0x6c01081850542) (w 0x241c096844105d2 0x45602c8039016e 0x145c23983870d09 0xe2c27d81d518da))) (q (q (w 0x1c19382fd0542 0x110408a88e30642 0xe4483811b025a 0x4ac02c80b70036) (w 0xe9a01cc2e90616 0xac40dc83a506fa 0x45611f848680b3 0xe202cc03900b2)) (q (w 0x153c564412d863e 0x79c0178432830b 0x1dc1b182a107ee 0xba444f803907ce) (w 0x12440c820c805f 0xba4190862310b6 0xd0c08086fe8313 0xbc3018189064e))))) (q (q (q (q (w 0x146c35085bd0e4a 0xe40968007090e 0x215a017c059050a 0xb6417881250932) (w 0x74161824d049e 0x227c18d80770742 0x167405d896d07d6 0xe41748059005e)) (q (w 0x18543e38612805f 0x11c43e385ae80b3 0x4061838059014e 0x40433d80e90b61) (w 0x42c017830700b2 0x16f42c3872480b3 0x136c2438c750a36 0x164106883904ee))) (q (q (w 0x6c010802f0072 0x121c28d80ec80b3 0x20e43a282a10402 0x29c01c82e90ea2) (w 0x31d2074c01b0042 0x146c00388e31146 0x121c00d82e90a3a 0x3a4106802f0072)) (q (w 0x238c350405980b2 0x19ec239851b09fa 0x6c01c82e900b2 0xd14049805a80b3) (w 0x394081809b01ce 0x5600d801500b2 0x185413a85130c55 0x31a443c869080b3)))) (q (q (q (w 0xe411282750a26 0x124106830700b2 0xbc01c8037008a 0x5600a81830c02) (w 0xc6a02cc07703cd 0x5405b82e90092 0xa6415581f680ef 0xe402c82e907ce)) (q (w 0x1643b4848680b3 0xba43f740598072 0x24e00a80b70072 0xa3c4fe845504d9) (w 0x5403b80590126 0x56017803905d2 0xc94243888d18f5 0x741268251097e))) (q (q (w 0x8ac01783ef0636 0xfac01c859d051e 0x5600a80bb05d2 0xd02017c721090d) (w 0x5402482e911c6 0xe602482e90636 0xe601c8015099d 0x3ea02cc12f0305)) (q (w 0x16203bc0e500d6 0xa6c162807702ae 0x11418c82b7157a 0x60c00a808901ca) (w 0x11404d80590232 0xf8c0a640778306 0xba41f580938882 0x1de0c18077025e)))))) (q (q (q (q (q (w 0x16603b83e500b1 0x1de3088ad90f55 0xb143c6806b01fd 0x10ec21f882d00ee) (w 0x5400380890a9e 0x11401b8039041a 0xf8c220840700b2 0x60c40280930806)) (q (w 0x201422083e311d2 0xa3c060406b85d2 0x54174850107d6 0xdc3c6841c80ef) (w 0x1c03580590306 0xba41f583ef00ee 0x60c01b8953002a 0x1dc003806b00b2))) (q (q (w 0x1f9c2434059802a 0x16603b801500b2 0x114c0e88421090d 0x6c00a847f170a) (w 0x12f44ad406b80b2 0x1ac2288487182a 0x1ae00a80590176 0x83402785250a59)) (q (w 0x1ac47180070072 0x5402c801b05d2 0x1f9c239861280ef 0x1ac47180bb002a) (w 0x24e17480590036 0x1c049807713bd 0x16400d82e911c6 0x24fc06f406b80d6)))) (q (q (q (w 0x10dc33c40c1868a 0x1ac2f880c10cd6 0xc8419380770126 0x16405380b70036) (w 0x5617480150072 0x37a01cc36907d1 0x1ae53b8059814e 0x1be203bc4670069)) (q (w 0x18343f08c0f048a 0x160c0a980b50a5a 0x1c94227872d1926 0x784322873900ee) (w 0x1b9203bc6930256 0x1a4c09580771926 0x153c38d806a80ef 0x1aac0f080770e12))) (q (q (w 0x1ae349812b0082 0x99c13286990fe9 0x1de28387970302 0x8d43fa818b0f2d) (w 0x17ac28380770466 0x1de35580f10236 0x832049c2510511 0x24c3cb406b80d6)) (q (w 0x24e34982210d56 0x1aa060c2210511 0xc743d0406b8476 0x78410d806d02f6) (w 0x18b411d809300d6 0x1ac03b862c80d7 0x1de238820c80d7 0x121a049c03701bd))))) (q (q (q (q (w 0x1f1423a40e98f16 0x3ee104820c81db 0x1aaa07fc44f067d 0x13a080c62d01f2) (w 0x2e640c64119871a 0x4b604480a2824b 0x2d7404e83cb0111 0xf0c31c409d80ca)) (q (w 0x60e2348486829b 0x62634d80b10cf5 0x62e0fc81ed09f5 0x121a0c6c0ab0bb9) (w 0x20cc34840c98192 0x7b63fe848683cf 0x38e1c68c1d01c5 0x7de1b982110371))) (q (q (w 0x16ea0fcc2e50855 0x11442b84201939a 0xcc448826e8413 0x6b40ac84648417) (w 0x27ec08141ad8356 0x89623982788423 0x1fcc112851301f9 0x8440818015016e)) (q (w 0x40608087088423 0x65c068806507a1 0xafc5e182258052 0xa84005805700aa) (w 0x7c1728b5b05b6 0x40c17c80e50052 0x40c10880b71592 0x83456281348423)))) (q (q (q (w 0x20c27681471282 0x1edc1e8826908f2 0xd6406882c9057e 0x6400f83e100ca) (w 0xd8c10a82f7004a 0xf2c221890707d6 0x153c05b803908aa 0x5420389fd01ca)) (q (w 0xe0c48341358422 0x3bc01480cd112a 0x39420380b7026a 0x3ac14a41358422) (w 0x104c0a3c11b0c12 0x56c0084135826a 0x75a008c05700b6 0x3c4309421184b2))) (q (q (w 0x94405384ed08d6 0xd941c180bd019a 0x4d4072804f163a 0x20cc42a421581ce) (w 0x18ea115c36509da 0x6dc26c848716a6 0x9be07888550c4e 0x83413781870c29)) (q (w 0xebc485806d1072 0x128c05380210456 0xf44015418785c2 0x34406681fb04d2) (w 0x39c01480e5030e 0x1b406d86148057 0x8341c183af04de 0xdc00d8043019a)))))))) (q (q (q (q (q (q (q (w 0xa417082150056 0x39407380ab081a 0xd441aa8327026a 0xae1a5830d07c2) (w 0x5ac23987b518e5 0x61e3e486ca81b7 0x1f2c33f846f0d21 0x61c31240db81b6)) (q (w 0x20e4099820d01b6 0xa8c15a84ed0bbe 0x36e04183b11036 0x28404f80090099) (w 0x11ac0718612813f 0x184c3ff847281c7 0x11cc2618c388267 0xc3c33f419b8336))) (q (q (w 0x4cc0c3819b0f96 0x38c1b283ad0546 0x272071c04f014e 0x2dcc134805303ea) (w 0x103403381970376 0x3084239405387c2 0x38c29f409d8d26 0x1b4029820d013a)) (q (w 0x8425980db013e 0x65c0ca82510036 0x103403382d1017a 0xd54193813501ca) (w 0xd2c18683e106a2 0x9fc316402b8056 0x17cc075861280a7 0x42c1fd804f0122)))) (q (q (q (w 0x4d4015811b0826 0x171428c84728057 0x24601580f50b5e 0x153c04885fd01d9) (w 0x80c29f82030056 0x19ec06b86a28123 0x2eec07a85be813b 0xdbc01f809d061e)) (q (w 0xebc15182b506ba 0x13c04187b70762 0xf2c2a78b4b0122 0xac07783b7015a) (w 0xdba015c327026a 0x19c0cb4091853a 0x40c04882a1057a 0x24617c80831592))) (q (q (w 0x3f42aa87c90e51 0x6c0108839041a 0xc3c3eb81270122 0x245413c832704b2) (w 0xad4151876d026a 0xac17c8083057e 0x27618787d68123 0x24601580910201)) (q (w 0x1db409a823d1229 0x177a04fc02b0546 0x1f5c09389b908ee 0xebc16d82ff013e) (w 0xac17c80830122 0x49a048c2bf056a 0x3f418787d703ae 0xa8c3b6832718fa))))) (q (q (q (q (w 0x27e08082bf056a 0xebc093835d111d 0x84407f40ad8a32 0x245413c80ad0756) (w 0x3f4080804f026a 0x96404f82bf056a 0x2454048804f0202 0x2740158279026a)) (q (w 0x1db409a8915064e 0x1542048c2a30056 0xbe41e38ac906a6 0xd941d6409f8056) (w 0x121c28c80fc815b 0x27c17c89f9009e 0x246048809f8056 0xfca06bc7c9020d))) (q (q (w 0x38e34e80db89fe 0xd3a076c3a30c99 0xfca07fc0fd0382 0x3b41ae899f103a) (w 0x62434e80e301fe 0x2441a98615026a 0xbe41e68ac90eda 0x175c04e40e38056)) (q (w 0x36c3b68915013b 0xbfc07182a3056a 0xc9c1e682cb05b6 0x1a743b6813505f2) (w 0x46206dc02b0122 0x4d41b783af0106 0xa8417b82ff013a 0xc9c15182bf056a)))) (q (q (q (w 0x1db448a827905f2 0x27c06d802b026a 0x27e41980fc813b 0x206c041881d06d5) (w 0x24434e809d013e 0x4d401582f9122a 0x24660284868057 0x146c02580831035)) (q (w 0xd3c243804b8a46 0xcec23d82db0372 0x27601582f91592 0x16bc2de804b08e5) (w 0xb9c1e581b901ea 0x274015834501de 0x188c2bd862a8097 0x2214193804b0f7e))) (q (q (w 0x3bc1a183cb0372 0x12e04e802b068a 0x12c33d85fb08e5 0xd1407783cb0372) (w 0x237a015c02b013a 0x110c22f804b8516 0x2b2404d83cb013b 0x104a06dc0e501de)) (q (w 0x69422f80e38872 0xac07284430096 0xb415040ed81fe 0xac06d83cd078e) (w 0xc3404e40ed81da 0x3b417c80e7005a 0xb601580e501b6 0x1a204ec8550d51)))))) (q (q (q (q (q (w 0x4400d80cd0416 0xf141e4830d0066 0x4d4017800d0886 0x3bc07380e50056) (w 0x332034c02d05f2 0x4400d80ed912a 0x96434e40118066 0x466282889d0a82)) (q (w 0x3407f83cb0885 0x3940168069005e 0x16a016c02b026a 0x2f40cb83d10036) (w 0x6c11240698052 0x3fe014805f00ae 0x142c1a680e30349 0x4d40728443001a))) (q (q (w 0x38e01681b90056 0x32099c3dd0419 0x6e40718135013e 0x7d40344187805a) (w 0xdbc03380a1017a 0x4d40728083075e 0x38c56481030056 0x29c2774069830e)) (q (w 0x3fa0cac0cd017a 0x19c1b783af011a 0x2b24081802b01ca 0x65409a818701c6) (w 0x4d40728069009e 0x2b24081802904f2 0x2b2034c18701c6 0x72410640ad8722)))) (q (q (q (w 0x13240cacbcf01ff 0x2b41508309096e 0xb5c0fe81f50142 0x2c0c787d70262) (w 0x15c02d873b0012 0x91c05e801b0042 0x9e401580e5019a 0x6e43b68135122a)) (q (w 0x2b240818029005a 0x2b6034818701c6 0x83439d8bcd0fad 0x138c01b801f003a) (w 0x23402f8057035e 0xb413c802b01ca 0x1940348ac90052 0x1a60718103015a))) (q (q (w 0x2402f81590145 0xf440c983be811b 0xabc150808d0262 0xac07280690762) (w 0x61c5648029005a 0x40c056806700ca 0x64459b406981c6 0x2400581310542)) (q (w 0x1df400d805700b6 0x2b4032806700d2 0x40c5648029030e 0x1a601580e501c6) (w 0x1df406a801b1091 0x236564810301ca 0xa3c00683cb013d 0xb4015808d0816))))) (q (q (q (q (w 0x40c0148135079a 0x23603483cb1592 0x28e1f785550201 0x3940518225092d) (w 0x1f5a051cac90206 0x3439d84971932 0x10c00d820d0146 0xdc097801f003a)) (q (w 0x4d413c802d0056 0x3f41e383cd0542 0x1a41e58ac90206 0x132a00dc08d04a2) (w 0xc2416b84b7032a 0x3409382470fae 0x2b240818029122a 0x12dc08c40ad8eda))) (q (q (w 0xa41238308817b 0x28a06acac90206 0x2b405e80d50186 0x25404b818f0202) (w 0x6c1cd805700b6 0x3f4014808d04a2 0x2b2413c89150542 0xf2c1e383cd0206)) (q (w 0xac09a80e500d2 0x4200dc02d08ce 0xc341e283c90892 0xbe407380ef01c6) (w 0x46072802b0036 0x2c38e801f17c9 0x2e401c85010742 0x2b2408182f901ca)))) (q (q (q (w 0x34068401b8022 0x39405a81e30052 0x148c296402b8022 0x129439d820d069e) (w 0xdaa016cac90206 0xbec064834f0a46 0xb400f805706a6 0x99c13281310012)) (q (w 0x245417c80e50056 0x60456480290036 0x40c05a8579009e 0xfe4426402b8022) (w 0x32c006826705d6 0x60401580670e6a 0x2d400d82f901ca 0x2b2408180290022))) (q (q (w 0xb4c157834e8057 0x57416d82a10c6a 0x39402f8309035e 0x12941068507009e) (w 0x2439a8067006e 0x1df413382650262 0x6c013812f001a 0x440818029016a)) (q (w 0x1f62016cac905f2 0x2454265802d064e 0x1db401b802b0fae 0x4bc006877d04ce) (w 0xa405a801b004e 0xb608180111592 0xb41a981cd00bd 0x99403381310012))))))) (q (q (w 0x343be873504ce 0xbe40728027025e 0xa400880b50036 0x32a013cac90206) (w 0x402016c06504ca 0x1041288729111a 0x1db4006819d0efa 0x13c4052806708f6)) (q (w 0x15c0d781cd02b2 0x834098800910de 0x59c0bb817b003a 0xb401587d70036) (w 0x40c05a8ac90052 0x16e072801105f2 0x0 0x0))))))
set_option maxRecDepth 65536 in
private def delta2 : List (Nat × Nat) := [(0,123707273224246),(3,1753174),(6,995415378846400626),(7,132503634370615),(8,14429929505),(9,990873291546812449),(10,1794255),(13,1008926727483572257),(19,8265109730003847626785),(21,1058469072163717153),(22,56523960509000859153277068),(23,1884275),(26,126456119107681),(28,990912328974418034),(30,355820107844632593),(31,1058472921126355058),(37,1013428677844263113),(38,103916265455784),(39,12214255649),(40,68009715026031669142495374),(41,10469998625),(44,85214298890254),(45,1008924525507526689),(46,37782510941182860571664415),(53,102816619135090),(55,1841990941372784663),(58,117659959230487),(59,783643929429098513),(71,6862873395895801954336),(72,1884190),(73,78617229123610),(76,995415378242224247),(77,10470162465),(78,10201530401),(79,15033327649),(82,4239479217460481894408915371786376),(85,123709487775768),(95,72543149586752627638919200),(96,101709188136992),(98,66196436616743308373516302),(99,8670960626971792859293),(103,981897974974750798),(107,69822217951407218132254751),(108,121510397894859),(109,968388282986659873),(110,17594266632214),(111,17594266632206),(112,17594266599438),(115,10470228001),(116,1884374),(118,544757696257672149703024844940),(119,10201727009),(121,8486475169637500330190),(123,117661569572942),(125,52592442599325622658883615),(126,15033368609),(127,132503030603822),(129,15033663521),(130,4564086918519543738016916707672209),(131,127005874454574),(132,1008854150656032800),(133,12483526717),(135,981886981402009622),(138,1753203),(141,10469916705),(142,4612221996816663003168),(143,11289920813158069854226),(144,1523830),(145,122105197422654854925770786),(146,1058456975187476648),(147,1058472920454709362),(148,1013431426891849943),(149,102816619053134),(150,65289890294415920855195784),(152,12081004712),(153,132502560841774),(155,1040455772025577647),(156,12470512451469814947858),(161,1491059),(162,100059584921630),(163,10469515297),(164,7822351841238105399441),(165,544988886527975456),(166,1040432131384664214),(167,2434168959531839468935591106019362),(168,127006882013353),(169,842273745968218226),(171,8302021240248908120221),(175,8120885295),(176,1080990919330046118),(177,8265123198465626079258),(178,8892371075658583056529),(180,120960977641586),(182,914292853273387022),(183,1008919572671488015),(184,1080982120619196528),(185,14315123814493904920648),(186,5755672413811272572942),(188,843863),(190,1058448728514576526),(193,13825368142),(194,16174415905),(196,981886977643372571),(197,115461137539186),(198,118207701319704),(203,8117274542246364086417),(207,8302025743848803926161),(208,3579060207453001220110),(209,8302030246898272804978),(212,2914878327861612371993),(214,833264898855452814),(220,127008090284239),(222,995415378645115086),(223,8855495628299160641650),(224,991335),(227,61964384996721368115658894),(229,966721),(231,991319),(232,986406528108871734),(233,990903529190432916),(236,562985691509096480),(237,12550791288),(238,100617462112370),(239,102816485367922),(240,102816619585650),(242,842273197286178931),(243,12483190842),(246,450590),(247,120960977657970),(248,8855419042361449373723),(249,986406530055766216),(251,1040449725315358862),(252,986401031759044762),(255,544983939262595094),(256,1008926172962856976),(258,294653608033182348305372545055),(259,1017933926738837618),(260,1053968770870689906),(262,1425454),(263,69823546729544850863652978),(265,3948013104425213583391),(268,103916131229862),(271,1490974),(273,4169256924873861890073),(275,990912328907784307),(278,299617459219596615550576746528),(279,83567246254110),(280,36269877760486248263516184),(283,123159933026397),(287,14362271859),(288,121504424427580),(289,3948013091778883608607),(290,70730241089731879131857010),(293,1085494516071653521),(301,1013429227600052344),(302,981850696645730379),(309,15436562490),(310,8855477611153751400563),(312,55310754594347282367463447),(313,544971292731113504),(314,7919378479),(316,123157785034785),(317,4612167936026263920666),(318,409860003831472142),(320,712768),(321,644050484533125145),(326,8302025743848468324497),(328,1040455223410811022),(329,63474140097987828366565408),(330,942110),(331,1805998431794724936),(335,131957167571085),(336,14228750536),(339,9664659489),(340,194621209362531),(348,1035907085978050593),(349,67706708650214640843178016),(355,8855477611153885683919),(358,1049459124130234482),(359,55616786528941771532173456),(364,103915862720668),(365,119311441690777),(367,8338910223695510675570),(368,8321769497),(371,123709286916303),(375,1053962173599563979),(377,37783396511001936975593504),(380,15033630753),(385,12214788211),(387,131951059410991),(390,123709622509772),(392,43985767317518),(393,927820696128839695),(394,131957167767739),(395,8892389116448727556210),(410,1013428127752462486),(414,1013393482733314071),(420,8523413677836462268531),(422,8523409193480435769459),(425,132505379938449),(427,544971293066715168),(429,1058472920253874290),(431,70730425237371955458736175),(432,8043618171432110120974),(434,118211795902578),(436,120410953375858),(438,481918149437284378),(440,14832836817),(441,1040449725315334286),(442,4612194984015260246045),(443,562985691307573277),(445,712759),(447,436892596644823057),(450,53332220182560),(458,436866758121570326),(460,1040449725517127703),(462,531473140380385302),(464,121510733349021),(468,977399330801049742),(476,123159664853081),(477,83568857112606),(478,15052993577442018426905),(480,535964093543481376),(487,991287),(491,8301854571868054609943),(492,292751570045681678),(493,1884342),(495,508960090112655377),(496,123709286916241),(507,132505379938511),(519,986406526230118514),(520,222653386473478),(522,224852409729030),(523,213857293451270),(525,8855419053355559501905),(527,1085494518890553551),(529,265729972281516054),(530,62871780463769990797197343),(531,1058466873409724530),(532,12215058489),(533,986399382491603098),(534,128655075237994),(536,842274297670320242),(538,53332488618016),(539,563003285104230429),(547,72544183262030423676551264),(548,1013431426757615773),(549,436879402505281550),(550,409860003831472150),(551,129208120270962),(552,15705358563),(553,15436898419),(554,15705333875),(555,1013430326775996573),(556,544988885588344857),(557,563016478237302816),(558,3210089279036695240729),(559,123709890822301),(560,8080516178031825715357),(561,103916399558813),(564,113257684557902),(569,966715),(573,116562259992721),(574,35738154827808),(576,842273747042107549),(577,29319845736439718850330655),(578,72844680538322124993282214),(579,118),(581,1080990919330029743),(582,4612194960923368480800),(586,942135),(587,4462667441652123926058495919726737),(589,14942425704640249831496),(590,132503232192687),(592,355801964828868625),(593,113259898847265),(598,65893320060386139829428238),(599,8892371096552592826482),(600,1080993118353334442),(602,515043206896254627164032450700),(605,37782510941182860168790047),(606,8338914727845095194738),(608,123315045737123898165157920),(610,927837185045168150),(611,747675611052908593),(614,7969961796231957798986),(615,1753270),(616,1058472920589369458),(617,1062978720179241074),(618,67707446438912794321739793),(619,8892371076209278574706),(622,1085494515534741673),(624,134155586650226),(625,98967926202513),(626,1085494518957351078),(627,56826191963904516446953612),(628,8043483012865754128398),(630,942144),(633,783669768019501078),(634,8560329705974331482318),(636,124808731189362),(637,134154512908402),(639,7986896960),(640,986406529451376754),(643,842273747042017394),(659,122105935535646271603392566),(660,594282251772267059997515833458),(661,355825057190502431),(662,966703),(663,129206978830455),(665,119303521927200),(666,309521583406471128460841713695),(667,571983612963129057768741756960),(668,4612231017210392879163),(669,3948040130970779901969),(670,4464643552723061112888),(671,1491008),(675,4390617853758443618327),(676,1017933926604423282),(677,1080977169930641450),(683,14315123789751604543522),(686,15089887040847405711394),(688,3318039),(689,3318043),(691,842273197621723251),(693,120897009716031642428686390),(694,113811198918822),(695,72845455256526777952116878),(697,8117414155484147163281),(699,123159664582752),(701,544997684231667760),(702,995357646566055968),(704,3579078213603831308302),(705,842273746773524594),(706,3357663238224448061471),(711,414381198463688735),(713,292759816382890001),(715,3579078210304491118609),(717,102266997989527),(720,124259109585010),(723,120409074057391),(725,1080993118353596618),(730,7919378463),(744,1058473471284658290),(753,124257230536818),(759,1080990919330308294),(764,927827290380279867),(770,65894058065308205329940511),(772,1277980),(784,118209782186017),(795,539769061058762446553242501160),(796,1040432681274695830),(797,1080992561818869790),(802,1017916332539568242),(805,6862729244969504317454),(811,1099002566443196530),(813,846779546565165170),(814,680069384403935246),(844,8633918500793740501106),(847,1098993770350174322),(851,116004584243226),(871,8670987639217533354032),(876,1008926171352203296),(879,113812742430862),(881,13893165238),(886,986407080079573106),(893,837753097937174585),(894,1058469621383405766),(898,8265127745504016564378),(911,6419876808651683659807),(916,123159932805150),(923,56220658931238753836417056),(939,8523382168583667310797),(940,8264979067335235330075),(944,1085496717980852429),(947,294663884419202946561789394975),(949,2914833287466285522969),(951,309521583406471128460774604831),(952,990912328974811250),(956,1058472919582482546),(961,986406527706718322),(964,121502545084448),(965,15436791927),(969,12214788183),(970,14362787959),(971,103366643867762),(973,120960977551503),(976,842273747041992818),(977,67707557569739948162424879),(983,1058473471284396146),(984,846779546565034098),(989,65893320042408579321774112),(990,436897547668422673),(995,292766965087731744),(997,86322065391674),(998,100058779615262),(1000,1040449725382910154),(1002,2914878323462559227926),(1007,1013431425615945758),(1008,14362312823),(1009,113261912449102),(1013,977349845126438944),(1014,1040432131183337622),(1016,963869287847886967),(1019,117660227395642),(1020,14362271774),(1021,1013429225385042039),(1023,12214788126),(1027,1040432681274720431),(1028,111607611670570),(1029,66498484090637877469454481),(1031,4169446081556575019022),(1033,1080977166776803392),(1037,968391028141899890),(1038,12214788160),(1039,123157517099104),(1041,113812741693455),(1043,680079280008585230),(1044,14832607381),(1046,13960339654),(1047,644050482989621270),(1048,1753118),(1049,991347),(1052,1040432130981970062),(1054,15100411934),(1055,123702105399360),(1057,797172872132165662),(1059,981886983817388059),(1061,114905475383328),(1065,113812004274351),(1066,83570937307169),(1069,1035930179346415643),(1070,72543814295617704243101838),(1072,123159933321309),(1073,8043618185727237677083),(1080,53332488683552),(1088,1884224),(1090,131951059927073),(1099,1053944579064004651),(1106,15772434587),(1109,8670879535235095822396),(1110,15772434575),(1112,508963937866752047),(1113,8523219982912391184416),(1114,55315034689386229911437448),(1115,6457108092060325863456),(1116,69823841746828046554751146),(1117,36574175444396339576037408),(1119,3947959051882494025745),(1123,96218677321870),(1130,3357573164031870754841),(1136,563012083009585200),(1137,1040449725315760270),(1139,13960339611),(1144,118211594494102),(1149,32989308665882),(1153,563012083009536042),(1155,14765744338),(1160,563012083009781840),(1162,123159932780577),(1165,4612167953620597465117),(1172,8375384821547146109007),(1175,119311374598343),(1184,8855202846491604951089),(1200,1008923976758140986),(1201,1040449725517127830),(1209,508960090113040416),(1212,1085494518957400233),(1221,1085496717980950733),(1223,43525941701110664744402992),(1225,896278454763905098),(1237,927841582420713487),(1249,563003285842886688),(1260,355810211233259542),(1266,119853277749278),(1270,563016481593196636),(1273,1085494518957662409),(1276,972895730301067417),(1278,129207382007965),(1279,129207382007995),(1283,129207784521915),(1284,129207784669403),(1285,127008761258150),(1288,16443408573),(1301,127008023118031),(1304,1058472920455176334),(1307,100066028085276),(1309,13893156945),(1326,113812809629815),(1330,64987511112390551941013536),(1332,4612231007314720849945),(1342,102816485294234),(1346,113813011087535),(1349,1085463728604979342),(1355,1040428282691272873),(1361,508942495175229454),(1362,486447590205251631),(1366,118211393167510),(1376,129207784317098),(1378,113259361722383),(1380,15033565217),(1381,1085496717980573866),(1382,113253993013263),(1385,96768768688283),(1389,4612231017210728382493),(1397,4612194984015260295197),(1406,101716571013289),(1408,842269349196808334),(1412,981868288160776281),(1422,972895731106365592),(1428,12416573609),(1443,16174022686),(1444,1040455772025569327),(1445,1080981022584717456),(1446,11812593830),(1447,129208119345182),(1448,129204831051806),(1450,117657408823312),(1452,8855364996965891448886),(1453,66196547657538609962229900),(1458,292760367212609550),(1459,508942495779250208),(1465,11812593819),(1471,98967590600824),(1477,539796867865386212505317269533),(1478,968375087236792473),(1501,127001244287006),(1502,8375664084311025746090),(1511,486447588594638895),(1513,3948017612972643278879),(1523,1035911484024561697),(1525,4464648029931456340016),(1530,644064778452729887),(1537,292766964349526048),(1538,15436013598),(1540,7969817691493806317718),(1543,3948040130970779901981),(1548,119858982215770),(1550,927843781712404495),(1552,12214829175),(1556,8855477611151603654824),(1558,102266796171322),(1560,119861129699418),(1565,131953610121328),(1572,85769960824925),(1574,131955757604976),(1583,981886981669904411),(1588,79172824096784),(1593,131949382230128),(1609,680086977596620831),(1614,37783396511001936975585312),(1631,70729023419943536560660506)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready2 : fits4 (runProg 6 (evenMask 217) (bank1,get4 bank1 0) prog2).1 delta2 = true := by rfl
set_option maxRecDepth 65536 in
private def bank2 : Store4 := carry4 6 s2563730 delta2
set_option maxRecDepth 65536 in
private def prog3 : Prog := (q (q (q (q (q (q (q (q (w 0x56423d80670149 0x2402b805505de 0x52415582a08013 0x32c0e3800d00ce) (w 0x24098826701a2 0xb402d8027003e 0x6c05a80290056 0x40c17c801101ca)) (q (w 0x3b2004c09f1592 0x6e01483c50892 0x110c066838307c1 0x103402581bc804f) (w 0x9e013845f080e 0x12c157802f0019 0x9c22b83ad08be 0x39405a80290036))) (q (q (w 0x22c07380ef0022 0x35c251402b8012 0x110c193834501e6 0x2c741d682a30056) (w 0x2d4014801b004e 0x39404580e701de 0xae30a80090022 0x65c221806707c1)) (q (w 0x3400e81e480ab 0x117c005804b00ae 0xebc0418055087a 0x2d4014802708ae) (w 0x241e5801101ca 0x188424a804e80ab 0xac05580550236 0x152c10640578012)))) (q (q (q (w 0x14fa02dc16702f6 0x16c35488330a0e 0x15c04d80090a9e 0xa7c351405b8022) (w 0x20fc0e980cd1222 0xc9c21e86a100ce 0x16c06d81b905ce 0x153c05a88850d56)) (q (w 0x2ac1e580570136 0x2400880e50056 0xa9c2bd82b88057 0x4c06680171282) (w 0xb9c077888500ce 0x117c2218327068a 0x3ac3ef401381ca 0x39c04d8609051a))) (q (q (w 0x6e402580130236 0x3ba009c0090056 0x10ec18680e7020a 0x39400983cb078a) (w 0xd1404d40138012 0x4400980b511ce 0x1542e340138012 0x18b417080f50156)) (q (w 0x153c009401780a6 0x5c00440138012 0x3d42e240178056 0x13c24385190ffe) (w 0xac15f89f9009f 0x14e00480ef0796 0x3022027c04f0055 0x99c098804f0106))))) (q (q (q (q (w 0xa84180802d01a2 0x39421e8b4b00a6 0x4405a854f0026 0xb600480ef0796) (w 0x110c006834d005d 0x3bc1e5802d02ae 0xb6004801301ca 0xd3422983150c75)) (q (w 0x13e1f781a313da 0xf841c788330d3d 0x2c740278443019a 0x2ac42a802701e2) (w 0xb402a801b0052 0xac00880e5016a 0x242a780170026 0xeca004c02b028e))) (q (q (w 0x832008c3b10752 0x2c0410640138386 0x6e1288458802f 0x1a82013c17d0419) (w 0x6fc106402b82f2 0x13e25d811c805b 0x17c2029c2591165 0x1d6437440559236)) (q (w 0x16e1a48c2880af 0x18e202fc4a10b89 0x45c1674067835a 0x22e1bd800680d3) (w 0x1ef202fc05f0da1 0xe5c1c2408d872e 0x5040a68066812b 0x14dc01b84ac80cf)))) (q (q (q (w 0x41c06e806d00ce 0x19da04bc199108e 0x207c40e86790a6a 0x40c430810b012e) (w 0x1041b04097801e 0x4840818097041a 0xdc5458312812f 0xc2c0a0827d0137)) (q (w 0x1bdc07e86910e3e 0x27e24385130606 0x113c093859b0bc5 0x16bc0e48b4c8147) (w 0x135c051868b0a76 0x2c443187f70282 0x2a2a052c00f00ae 0xdfc2d780df006e))) (q (q (w 0x2b63428c2d0282 0x4dc50580a30565 0x28e227814109ae 0x96440f83f505e5) (w 0x2f640e86771842 0x2a2c2df820117a5 0x28c06f80370076 0x29405680bd0282)) (q (w 0xee007809f0616 0x13342d7880b05b5 0x49c34582d70a76 0x1eec00682510106) (w 0x1a443fb83f505e6 0x624058886318be 0x37c18580a700ae 0x3c01d820d0082)))))) (q (q (q (q (q (w 0xee090809f012e 0x2400381cf01f9 0x30426b403b8076 0x15e37c868304b2) (w 0x6c40a5845b0c6d 0x1bc40b58b650366 0x8340208605024e 0xbcc1fe83ff00ae)) (q (w 0x30c460c86f904b2 0x48437b86830616 0xec37489150d36 0x26c413403b813e) (w 0x45202bc1410a6e 0x1b429b40978012 0xee2a7803a8137 0x27e12c809b0899))) (q (q (w 0x1b403f8127000d 0x2b601d8182814b 0x1ce405ec7eb0371 0x121c289823f0e0e) (w 0x17a2056c54f015a 0x1c1c1ca82db00e6 0x30e03683948183 0x6e420f83b50575)) (q (w 0x1a144b089c28193 0x33c17940cb8a9e 0x153c36240cd8da6 0x96436885b5019a) (w 0xec33f86970da6 0xb7c3bc8124819b 0x13440dc844f05d6 0x33e22789790ec2)))) (q (q (q (w 0x12602486df1071 0xed44e1854f0d09 0x334064869281a3 0x32406586928193) (w 0x32e15884248193 0x1b41ca87a306bd 0xd1c1fb836512c6 0x1a7206ac0b10196)) (q (w 0x3541a385b10b2e 0x124106854f0196 0x2b406680cf0562 0x1f8423940cf8192) (w 0x1742a7857681ab 0x11ca02ec0d50b6a 0x17435480d58a2e 0x17606480cf000e))) (q (q (w 0x1c22064c0d10d25 0x258c036839503b2 0xfdc16d83650852 0x2c40dc80cb0672) (w 0x3460498290819f 0xe52067c0b1019e 0x1a740b1835d0732 0x63206bc6ab0162)) (q (w 0x35c21783cb11aa 0x6e406480cf0cc2 0x2b602e80cd015a 0x176056805d099d) (w 0x20b2024c2b10091 0x153c1da86e91096 0x121a056c1b90562 0x1b0c05680c99862))))) (q (q (q (q (w 0x9e201dc05d0076 0x15dc239405d8a9e 0x1742a780ad8012 0x1c140803b01f2) (w 0x2b201dc03b0012 0x1ce202ec27901f2 0x1614106809f1066 0x3361818472815b)) (q (w 0x16d2067c31304f9 0x2b60f380ad08d2 0x2b605680cd03cd 0x2b605688330ded) (w 0x28c2049c09310b9 0x1bdc136845517ea 0x2b401d8513047e 0x11cc0f340ad83ce))) (q (q (w 0x31cc24340ad815a 0x96c37e8454819b 0x8fc0dc82b104da 0x25c05640d78a26) (w 0x17940228050815b 0x7da06dc0e5110a 0x2b427640e3806e 0x8340218066815b)) (q (w 0x27c39940e78b0a 0x121c61d8585041a 0xec366868d0de6 0x58427c829281db) (w 0x50434886390fda 0x3cc041873681e7 0x1fdc19688bb041a 0x3ce33f86910d0a)))) (q (q (q (w 0xc44106803700cd 0x1a080c2d70b0a 0x4043958127012a 0x1c1c196844d00da) (w 0x113407940958da2 0x83404f872c8207 0x49c19688bb0202 0x111a04fc517000e)) (q (w 0x1b4093809f01ce 0x25428b80070206 0x10442ba409f81e6 0x90c5f58063023e) (w 0x1b2c033820d036e 0xdc001806d024e 0x27c319827d089a 0x3cc04a8517000e))) (q (q (w 0x113461640638406 0x162c09c8212812b 0xb5c2c783f1082a 0x29403e80790e56) (w 0x1e4c31f8677012a 0x1e661687e3103e 0x1b41da89930761 0x19c416b8973089a)) (q (w 0x1464226806d024e 0x1f8c3ca8c2d00f2 0x122a031c063103e 0x2c244b94079889e) (w 0x20c417806680fb 0x13e4532407d80fa 0x1b431c87ed02c2 0x22ec106814100fa))))))) (q (q (q (q (q (q (w 0x1ba46188c190836 0x121c03186c30dee 0x18e01d80ad01da 0xf2c1e281050619) (w 0x29c42381110886 0xcc42d780dd00fb 0xdc2634095864e 0x1a4c04a831111c2)) (q (w 0xb5c00680ed0282 0x2b4031803f0d16 0xcd411c409589e6 0x1fb40b08b2909f2) (w 0x27e0a08639029a 0x16bc1d9807d0d4d 0x14ac19383310546 0x27c1068c1d0622))) (q (q (w 0x3416b809500da 0xec07687f70d16 0x1f60568063007e 0x83401b806d00cd) (w 0x1f42c2827d089a 0x22cc12c86d280fb 0x121c076807d0cfe 0x50445b86f880fb)) (q (w 0x1a0c37880fb0d06 0xfc076807d0d86 0x67a03ec0ad00c6 0x1b43fd81131036) (w 0x33c46a844d0bd2 0x19e204ac7950cee 0x146400085f106ea 0x306404c8c2d012a)))) (q (q (q (w 0xfc03e8487085a 0x18e05680ed00c6 0xe5401b806d0021 0x313438182b104fa) (w 0x22ea008c68d03e2 0x256106807d9476 0x1a143fb82b10092 0x13c39c40998d22)) (q (w 0x43c0368127000e 0x6e2027c0ad0e0e 0x13c28b8007058e 0x18c056803b089e) (w 0xccc24788b0809f 0x95412981730aae 0x1ec0db87c7082e 0x19c003820d0906))) (q (q (w 0x1b401b800306e6 0x18fc383810f0b02 0x18c00880990e2e 0x34c2ff40038076) (w 0x94412b80230032 0xe2401b87c711c6 0xdc41af847b04fa 0x83419381b7045a)) (q (w 0x1c0dc80490196 0x26402780030a2e 0xe031803b0022 0x3134008cbf50521) (w 0x1bec5b340198d1a 0x6e402483cb041a 0x96439c404f8fee 0x344003407b9166))))) (q (q (q (q (w 0x13c058807b0a2e 0x18c01d80030032 0xb9c40487d08007 0x5ac04a86e9078a) (w 0x113c3788049041a 0x6e415885ef088a 0x1a0c37b86f31862 0x18c056803b0006)) (q (w 0x7dc04240038b6a 0x24a00cc04706e6 0x30433b404f94ba 0x32c193833b045a) (w 0x207c0278019041a 0x2c43ca81b91876 0x1e5461680111832 0xc031803b1832))) (q (q (w 0x73c0034003890e 0x1a6c2c281068023 0xc34b853f0cf6 0xdcc061869c8033) (w 0x13e13e80370522 0x1a6c02780d5000d 0xc354867b0312 0x207423940038032)) (q (w 0x13e3fb84868033 0x121a031c0030012 0x2401f80938aee 0x122a04cc0f9012b) (w 0x12e45e7820d1252 0x313439582d70e72 0x2400380f70a2e 0x21c10c84e6813f)))) (q (q (q (w 0x19c27180210052 0x860a081ab1072 0x18c04c809f090d 0x32400180ad0076) (w 0x133a031c0030012 0x18c26740678012 0x252031c0030012 0x21e00180f9015a)) (q (w 0x24a023c0470041 0x24e00180f90012 0x11c01b880f0419 0x1fdc04e872b00a2) (w 0x1c072851716aa 0x36c04380f50012 0x3c4056811b0126 0x121c01d800300c6))) (q (q (w 0xa040018009099e 0xe0018009000e 0x2a412b805700ed 0x182c3c489fc8077) (w 0x1a44383832f0076 0x121c289846918d2 0xfbc455403b8006 0x7600e89fd05da)) (q (w 0x11e19483ff0869 0xd4a028c3bd0981 0x434018856f16b6 0x8a40918c028063) (w 0x964038841103b2 0x10ac17182da80c7 0x8cc032800b0142 0x740188b7f116a)))))) (q (q (q (q (q (w 0x18c2f48165021a 0x384036873904b2 0x29c05480af0c16 0x92c106863f0e2e) (w 0x10406f8513047e 0x11a4348824b041a 0x2e01d80030a26 0x1a4c2f9810b15b5)) (q (w 0x50c0058486803b 0xc5c027400b8aa2 0x1b3a018c00b0006 0xcb460e81b702da) (w 0x14a44b083848077 0xcb401d820d00f2 0xc34280310d1a 0x12d2018c00b089e))) (q (q (w 0x22b42e287050052 0x300c0d781b505da 0xa8424985d109ea 0x113c4bc898b0a92) (w 0x14bc2434029862e 0x1ce410682590052 0x832014c3170146 0xc401480a302be)) (q (w 0x2c0018317000e 0xa43ca84728053 0xc40058003062e 0x229416640298aa2) (w 0x49c10382170f5e 0x3dc2434031889e 0x2c01480030062 0xec25e80108077)))) (q (q (q (w 0x2c22780290da2 0x2e00180150006 0xc5c008402989da 0x2c35480030052) (w 0x18e08480068077 0x1a7440980030062 0x196014800b0076 0x113c03284bd00c5)) (q (w 0xc01d88130052 0xc00a800b0d3a 0x153c03d87308017 0xa6419800b0d22) (w 0x50a01dc54f0015 0x3641ad40298052 0x282422784030b56 0xc00580310076))) (q (q (w 0xc6014800b889e 0xc422784bd099d 0x11ca014c0030052 0x2c014867b09fe) (w 0x2e014867b0032 0x101c4fe401980ba 0xc00580eb0c12 0x2400840198032)) (q (w 0x2e00580190d52 0x66348801d0d09 0x182c0548057197d 0x7608584870a26) (w 0x1ce200cc00b0032 0x1c1c305832d086e 0x11cc289846918e6 0x660a1801903ce))))) (q (q (q (q (w 0x2c22a89f30229 0x123409b820c8053 0x8fc6398739055e 0x79c24384550a26) (w 0x641d080290286 0x1c2200cc00b0006 0x9e407e80f90a72 0x79a00cc3ef0032)) (q (w 0x89a00ec00b003a 0x7ca014c29b13e6 0x8fc05b83e903f2 0xc00c801d090e) (w 0x2c22a80030052 0x2a8a00cc1430032 0x1cc400ec8970082 0x16c419820d0da2))) (q (q (w 0x50c00c800b08aa 0x45200cc4ed012e 0x5400c402984da 0xcbc06240198006) (w 0xc636885c50626 0x150c14b837910e1 0x121c2b585270936 0x104062832b0652)) (q (w 0x964018824b041a 0x119c00383690e72 0x80c38386910e2e 0x23402f40318da2) (w 0xee368824b0b8a 0x5a415080330611 0xb5427584930742 0x2a942538327096e)))) (q (q (q (w 0x2d5430581af0342 0x10401e864b16ca 0x1a4401d820d112e 0xe4c368872b0e0e) (w 0x3f424384450062 0xce001800b0032 0x1e6a02bc39701c1 0x1fc4253856f05aa)) (q (w 0x4342c881e90552 0x17a41f7849b0aba 0x15c22e88710982 0x6cc0d083270656) (w 0x192c5b2860b0362 0x225c01e804116aa 0x119c39c803b041a 0x1b44395863f0e2e))) (q (q (w 0xcc24389790726 0x3f400180190062 0x82018c00b0e0e 0xc42a840218086) (w 0x121a018c003002a 0x3e0188677001e 0x1c1c3ca857d03dd 0x3c39884870da2)) (q (w 0xc407e80190006 0x3c00a8002801f 0x42c2008534801f 0x1a1400785f30d26) (w 0x20c1f7808e8063 0xf543e5840f0072 0xc00c8031009e 0x108c30440318d0a)))))))) (q (q (q (q (q (q (q (w 0x37a01dc0310067 0x42c29b820d0082 0x1b420780a70062 0xf600c80030076) (w 0x17e429b836d0419 0x103c053803d0d96 0xc4005803b00da 0x103a01dc0190006)) (q (w 0x62c11c8083016e 0xf61b484d71652 0x241c1d08c9311e1 0x1dbc369404386d2) (w 0x10c05b803907de 0x3c01d803d041a 0xee00c80030062 0x832019c09b0065))) (q (q (w 0x17fc054803304f6 0x1974478403384b2 0x241c10683a102de 0x1c043848033007a) (w 0xc00583690076 0x832018c0310032 0xc400840338496 0xc602e8551001e)) (q (w 0x133a01dc3cf03a1 0x64001803b0062 0x1a007c031001e 0x540074031881e) (w 0x14640e8400f8006 0x10c0ba403b8f2a 0x1a5c33d80030032 0x440078107159a)))) (q (q (q (w 0x1a00cc00f0d52 0x1aa400c800902be 0xc00a800f020e 0x832007c00f0a7e) (w 0x153c398805b003a 0x121c22a851308d2 0x66276800b001e 0x83a00ec54f001d)) (q (w 0xf620184050252 0x1f82021c369120e 0x10c3fb8c4d00a6 0xc00c800f003a) (w 0x10c008401d890e 0xc00c801d0d52 0x8407d4011801e 0x1fdc6268b550e56))) (q (q (w 0x3d4243851701ee 0x153c0728009000e 0x4400780190236 0x2400382810016) (w 0x2e00180150022 0x1fec37640118286 0x29c06e806d067a 0x1e540e8803d0072)) (q (w 0xc008800b001e 0x7442674003890e 0x2c0338002801f 0x12a005c02f0007) (w 0x9aa008c45f0892 0x70437740198006 0x121c28a8724803b 0xc2010c0030e72))))) (q (q (q (q (w 0x1132018c06d00fe 0x84021c25904e2 0xf6c34886f70162 0x2c400e404b8006) (w 0x10c377401d84d6 0x7413584870a2a 0xf6c00180210096 0xbb4104401d8006)) (q (w 0x68a021c60b0812 0x145442d86ff0022 0xe40218035090e 0x3a405383690a02) (w 0x7400580030152 0x90421340118032 0x81c27d84510a06 0x9641b488fb03aa))) (q (q (w 0xc00c801101d2 0x2e00e80210016 0x2e005800307b5 0x8740ee813b0261) (w 0xc44040118436 0x24074400b8016 0xe12001c00b0006 0x22a005c0e11046)) (q (w 0xbf43b840198012 0x121a00ec75705ba 0x5fc106402196a2 0x12e0d3820c8087) (w 0x832027c17b0419 0x4f410640538282 0x16e0e2820c80af 0x83202ec8530419)))) (q (q (q (w 0x159c106405f918e 0x19654b820c80c7 0x832038cad30419 0x2d34106407795fa) (w 0x1ee5de820c80f3 0x131203fc48b0419 0x2a1410640878332 0x2363c1820c8117)) (q (w 0x832047cb730419 0x169c106409389ba 0x266403820c812b 0x83204dc4850419) (w 0x1274106409f8ada 0x28e45c820c8143 0x832052c1db0419 0x12410640118022))) (q (q (w 0x2a600480068093 0x2b6313848d0c59 0x2be1ce82a31691 0x2c625c8261029d) (w 0x24205bc00303d9 0x12441840c18006 0x2dc00180c10c22 0xac403e86268093)) (q (w 0xc3419b882c80fb 0xac40dc807d0c3e 0x1f631584870ff2 0x5431689e51939) (w 0x184c30a862b090e 0x12403e8b470006 0x1f600186150182 0x243fc852d0091)))))) (q (q (q (q (q (w 0x20c2024c00300fa 0x2b430a407d8012 0x7ac05840ad8c26 0x2b600180ac8163) (w 0x1854029884300f1 0xc05b86110c26 0x2b605680798182 0x1f6056800300f9)) (q (w 0x2dc00180330c21 0x18ac289852d00fa 0x1ca2056c0030182 0x1fe417983ef03de) (w 0x18ac316848704b2 0x2b400186150c26 0x2eea056c07d0a9e 0x18ac2438513117e))) (q (q (w 0x12430c80c10c26 0x2b42d4861500f2 0xcc03e40498006 0x184403e80c1030a) (w 0xce02480b70006 0x12400487f90a59 0x142001c0030066 0x8ec0014033808e)) (q (w 0x1260318002808f 0xa028c1df0005 0x2ec00140638302 0x1f605c800280f3) (w 0xa056c0b50005 0x93400140b58492 0x2e61278002816f 0xa023c0470165)))) (q (q (q (w 0x13c00140b383c2 0x2ee1338002809f 0xa02ec05d0005 0x27fc00140c18b06) (w 0x5e00b80028187 0xa062c6450005 0x196c00140c98cae 0x33e21880028197)) (q (w 0xa068c6990005 0x1e5c001407b80f6 0x356503800281a7 0xa06cc7a10005) (w 0x118c00140db88c2 0x3a63d8800281cf 0xa075c4810005 0x25400140ed8256))) (q (q (w 0x26e04d8002812b 0xa079c1530005 0x29f400140a38146 0x296052800281eb) (w 0xa063c0c70005 0x141c001402d805a 0x9e013800281ef 0xa07cc3150005)) (q (w 0x5c4001406b80d6 0x5c02f81308007 0x240c39c401781ea 0x974395405f8e56) (w 0x138202fc05f0da2 0x2b0403840fb9422 0x56c0aa804a81fb 0x3ee07d80b48203))))) (q (q (q (q (w 0x22b2081c0ad0235 0xf6c01380d908a6 0x37460240278086 0x1ec008806d090e) (w 0x32c08d808f031e 0xf6c4528453015a 0x4601380a70086 0xbc05985a101f5)) (q (w 0x13c008845107b6 0x9e02780b88023 0x1f8c28c803b1715 0x121c3ff8c21085a) (w 0x63c05d860900ba 0x12405280b7005a 0x1aaa01dc011009e 0x1a8c3528697131e))) (q (q (w 0x154416c800104e6 0x19404f81af00b6 0xb401d813100ae 0x29405b802700a2) (w 0xee008804f0092 0x544077892f0259 0x1dc080809f00b6 0x2ec098805700ca)) (q (w 0xec07280090236 0x13c0248051016e 0x1a6a013c011004e 0xee35185b109aa) (w 0x1a403a83b903fd 0x1c044835d1052 0x13404683ed07d6 0x19a4607866a8087)))) (q (q (q (w 0x13a41ab86710cca 0x17400f8043028a 0x134c08d86090266 0xdc05281930176) (w 0x5c12881310142 0x13c04980b701ea 0x4401380490a9e 0x7e0278071002f)) (q (w 0x5c01186e30115 0x3064575881c8047 0x121c61d8c21085a 0x5c05680790c12) (w 0x9e0a18011005a 0xb6008844f01f9 0x94404a847d0075 0x4c402887cd016a))) (q (q (w 0x7c0d780ff0026 0x9c016854f0126 0x5c02781430022 0x5c0a181030046) (w 0x7e41980a4802f 0x7c059804f0145 0x7e008801700fe 0x4c04c807b09c9)) (q (w 0x14c027804b0136 0x460088017003e 0x6dc1e0401393b2 0x3ac1318608802f) (w 0x88410e813f1806 0x1ce43ea806d002e 0x18c0db84870a26 0x11a413a4017819a))))))) (q (q (q (q (q (q (w 0x50c00884ed002e 0x114c07c4017852a 0x9406d4017802e 0x300c0588b66803f) (w 0x1cac31f8739036e 0x119c27684870a26 0x33401780170022 0x27640378032802f)) (q (w 0xfbc06182368047 0xb5412888aa804b 0xa8c031852b016e 0x9443883b50762) (w 0x276406f806d014e 0x1c1c11f80110082 0x11a012c5130e72 0x14aa013c3d506ee))) (q (q (w 0x9c37b402d85ae 0x158c0408005005a 0x6c409182310ac2 0x18fc39c80230366) (w 0x44101872b0e2e 0x7c1f5400580c2 0x1c1c1f78c49046e 0x142412f8543003f)) (q (w 0x1ce438380a7000a 0x16008804101be 0x98c5b2849f0a89 0x1bdc16a842b0c16) (w 0xec4151802d0a56 0x1c1c00f8871076a 0x1402c80410e72 0x25e44f9801300da)))) (q (q (q (w 0x13fc01284550e56 0x121c289851d047e 0x440208143002e 0xbc0c180170a9e) (w 0x1146344005852a 0x28c40dc83b507be 0x31cc06b823f0e0e 0x5e00284870a26)) (q (w 0x1400b84550051 0x7e17580d4802f 0x1b6200bc017005d 0x144c11f81b9076a) (w 0x5c24380150a9e 0x1604b802f000a 0x2ba00ac085024d 0x1c0028011089e))) (q (q (w 0x1dac34b40178f2a 0x174c30a80238cc2 0x9e5b38010804b 0x37c03680a701e5) (w 0x14076801113b2 0x1407680110082 0xb604380108053 0x5403a83b9002d)) (q (w 0x4c05f4017800a 0x145a78011005a 0x1524268819e805b 0x3bc03e8407018e) (w 0xfc22780e50236 0x153c016402f800a 0x1d400b8429005e 0x561ed8005002a))))) (q (q (q (q (w 0x17c200bc0250021 0xf5c33c800106ee 0x12c45658130804b 0x34c031813f03fa) (w 0x113c06480c5019e 0xa430a402d800a 0xd4315402f802a 0xbe4014861f005a)) (q (w 0x9c3134033802a 0xbc014822f0a9e 0xaa013c0150066 0x9c00a80a9005a) (w 0x3c455185e48057 0x59c00880ed0082 0x14f2017c00501ee 0xbc313822f0776))) (q (q (w 0x1e2c04e802b17ce 0x9c00480a90236 0x5401680330a9e 0xbe400b4015800a) (w 0x14944d580e0802f 0x146422585e8804f 0x29a4334402b8082 0xac2e781d10cee)) (q (w 0x44002881f1842 0xbe424387e3090e 0x1d401381ca8057 0xbe4008802b000e) (w 0x4a00bc21f002e 0x5c330869707ae 0xae0d480108027 0x19a2011c0230021)))) (q (q (q (w 0x19e40e8800100aa 0x1f8c002802b0ce2 0x5405584870046 0x72c0094015802e) (w 0x540038075004e 0x20f2003c0670022 0x18442e580110446 0x1c30a86110032)) (q (w 0xbe40148007802e 0x18ac00d80d28027 0x185430f85cb000a 0xa2009c0070026) (w 0x5630a80070012 0x11f400bc25101a5 0x153c0018015036e 0x1c00280110012))) (q (q (w 0x57c04e40138026 0x1c00880290152 0xe2003c0131062 0x2a009c005007a) (w 0x174c330869d00e6 0xac418580ed0c2a 0xc5b381b9076a 0xc2c07684290022)) (q (w 0x14fa005c005000e 0x14003830b01da 0x2c4178290802b 0xc8a005c007002a) (w 0x17a42e283470506 0x20bc19140198a32 0x2c00c85ad068e 0x4452e80150b26)))))) (q (q (q (q (q (w 0x1418580ed0f2a 0x941e9400b800e 0x1b44b18aad06ca 0x10a43ca81b90016) (w 0x1400a830b01da 0x3b410f8487000e 0xf6c00280070616 0x14003830b01da)) (q (w 0xc2c07680668017 0x1e0058005000e 0x2e01680290121 0x1e543f18c93024d) (w 0x7c0028011090e 0x841ed8005089e 0x56033800b8016 0x54002806301ed))) (q (q (w 0x2e002800b0236 0x38c00ac54707b1 0x30ec3b381b70fc6 0x1c29f81cb0f2a) (w 0x28ac26740198022 0x19cc45d832716b2 0x64330866b0cee 0x16401840198022)) (q (w 0x121c3f1804113b2 0xb6a00dc0050022 0x1400d81b9003a 0x1400784cf000e) (w 0xd4c24b82da801f 0x2764036881b099a 0x6bc30585c5014e 0xb5c607853b01be)))) (q (q (q (w 0x140088041040a 0x6e1fa8519000e 0x6c3f185330371 0x10b460c8c2107ea) (w 0x12bc243881d103e 0x2c0078019000a 0x29c2b9401b899e 0x199429d80df0b5a)) (q (w 0x2f400380111356 0x133c3348005095e 0x14d412882630be2 0x19dc33c866907ea) (w 0x6c330866b0ce2 0xf6c0058019001e 0x914060400f843e 0x1405980070106))) (q (q (w 0x6e014800e8033 0xbca00cc0191061 0x1ac4f28487002e 0x185430f862b0032) (w 0x2c002800f0036 0x34200bc067001f 0x660038005046a 0x34a00dc00b002e)) (q (w 0x5c007811b01ce 0x52007c01b000a 0x1e40094015860e 0x3082009c00f099e) (w 0x6dc243842d11c2 0x153c2218003064e 0x14fc00580110226 0x1c1e581b9001a))))) (q (q (q (w 0xe0028013001e 0x28dc000854f0029 0x306461087e31236 0xc5628487085a) (w 0x1c00883cb0372 0x14fc009800f0016 0x19c10f83db099e 0x3a2001c0290003)) (q (w 0x17a006c07d01ce 0x342438c4d0a2e 0x46c07b801902ce 0x153c00180090152) (w 0x3b4005800f0616 0x312001c0050002 0x2e344fc80c108ee 0x2cc00383cb0106))) (q (w 0x3c0008831000a 0x180910006 0x0 0x0) (w 0x0 0x0 0x0 0x0)))))))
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
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H1_R1_H4_R1_H4_R1_H3_R1_H1_R1_H1_R1_H3_R1_H3_R1_H1_R1_H1_R1.H1 := by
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
  have Z28 := (m.upC 0 1 [4, 8] (by decide))
  have Z29 := (m.upC 0 1 [4, 16] (by decide))
  have Z30 := (m.upC 0 1 [4, 32] (by decide))
  have Z99 := (m.upC 2 0 [0, 6, 10] (by decide))
  have Z103 := (m.upC 2 0 [0, 10, 34] (by decide))
  have Z104 := (m.upC 2 0 [0, 18, 34] (by decide))
  have Z184 := (m.upC 3 1 [7, 11, 19] (by decide))
  have Z185 := (m.upC 3 1 [7, 11, 35] (by decide))
  have Z187 := (m.upC 3 1 [11, 19, 35] (by decide))
  have Z190 := (m.lowC 3 1 [2, 1, 7, 19, 35] (by decide))
  have Z191 := (m.lowC 3 1 [2, 1, 11, 19, 35] (by decide))
  have Z194 := (m.sepC 4 (by decide))
  have Z221 := (m.upC 4 1 [5, 6, 0] (by decide))
  have Z225 := (m.upC 4 1 [5, 0, 12] (by decide))
  have Z226 := (m.upC 4 1 [5, 0, 20] (by decide))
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
  have Z282 := (m.upC 5 1 [4, 13, 37] (by decide))
  have Z287 := (m.upC 5 1 [7, 13, 21] (by decide))
  have Z288 := (m.upC 5 1 [7, 13, 37] (by decide))
  have Z299 := (m.lowC 5 1 [7, 1, 13, 21, 37] (by decide))
  have Z300 := (m.sepC 6 (by decide))
  have Z308 := (m.upC 6 0 [7, 14, 22] (by decide))
  have Z309 := (m.upC 6 0 [7, 14, 38] (by decide))
  have Z310 := (m.upC 6 0 [7, 22, 38] (by decide))
  have Z318 := (m.upC 6 0 [2, 14, 38] (by decide))
  have Z320 := (m.upC 6 0 [14, 22, 38] (by decide))
  have Z329 := (m.upC 6 1 [7, 4, 22] (by decide))
  have Z330 := (m.upC 6 1 [7, 4, 38] (by decide))
  have Z336 := (m.upC 6 1 [7, 22, 38] (by decide))
  have Z342 := (m.upC 6 1 [4, 22, 38] (by decide))
  have Z380 := (m.upC 7 1 [6, 5, 3] (by decide))
  have Z385 := (m.upC 7 1 [6, 3, 23] (by decide))
  have Z386 := (m.upC 7 1 [6, 3, 39] (by decide))
  have Z392 := (m.upC 7 1 [5, 3, 39] (by decide))
  have Z398 := (m.upC 7 1 [3, 23, 39] (by decide))
  have Z400 := (m.lowC 7 1 [6, 5, 3, 15, 23] (by decide))
  have Z401 := (m.lowC 7 1 [6, 5, 3, 15, 39] (by decide))
  have Z402 := (m.lowC 7 1 [6, 5, 3, 23, 39] (by decide))
  have Z403 := (m.lowC 7 1 [6, 5, 15, 23, 39] (by decide))
  have Z404 := (m.lowC 7 1 [6, 3, 15, 23, 39] (by decide))
  have Z405 := (m.lowC 7 1 [5, 3, 15, 23, 39] (by decide))
  have Z417 := (m.upC 8 0 [10, 12, 0] (by decide))
  have Z420 := (m.upC 8 0 [10, 0, 24] (by decide))
  have Z497 := (m.upC 9 1 [11, 13, 25] (by decide))
  have Z498 := (m.upC 9 1 [11, 13, 41] (by decide))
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
  have Z531 := (m.upC 10 0 [14, 26, 42] (by decide))
  have Z536 := (m.lowC 10 0 [11, 8, 2, 26, 42] (by decide))
  have Z548 := (m.upC 10 1 [11, 26, 42] (by decide))
  have Z559 := (m.lowC 10 1 [11, 8, 14, 2, 26] (by decide))
  have Z560 := (m.lowC 10 1 [11, 8, 14, 2, 42] (by decide))
  have Z564 := (m.lowC 10 1 [8, 14, 2, 26, 42] (by decide))
  have Z565 := (m.sepC 11 (by decide))
  have Z593 := (m.upC 11 1 [10, 9, 3] (by decide))
  have Z594 := (m.upC 11 1 [10, 9, 27] (by decide))
  have Z595 := (m.upC 11 1 [10, 9, 43] (by decide))
  have Z599 := (m.upC 11 1 [10, 3, 27] (by decide))
  have Z600 := (m.upC 11 1 [10, 3, 43] (by decide))
  have Z606 := (m.upC 11 1 [9, 3, 43] (by decide))
  have Z607 := (m.upC 11 1 [9, 27, 43] (by decide))
  have Z611 := (m.upC 11 1 [3, 27, 43] (by decide))
  have Z612 := (m.lowC 11 1 [10, 9, 15, 3, 27] (by decide))
  have Z613 := (m.lowC 11 1 [10, 9, 15, 3, 43] (by decide))
  have Z614 := (m.lowC 11 1 [10, 9, 15, 27, 43] (by decide))
  have Z616 := (m.lowC 11 1 [10, 15, 3, 27, 43] (by decide))
  have Z617 := (m.lowC 11 1 [9, 15, 3, 27, 43] (by decide))
  have Z618 := (m.sepC 12 (by decide))
  have Z621 := (m.upC 12 0 [13, 14, 28] (by decide))
  have Z622 := (m.upC 12 0 [13, 14, 44] (by decide))
  have Z628 := (m.upC 12 0 [13, 28, 44] (by decide))
  have Z630 := (m.upC 12 0 [14, 8, 28] (by decide))
  have Z634 := (m.upC 12 0 [14, 28, 44] (by decide))
  have Z643 := (m.lowC 12 0 [13, 8, 4, 28, 44] (by decide))
  have Z652 := (m.upC 12 1 [13, 4, 28] (by decide))
  have Z653 := (m.upC 12 1 [13, 4, 44] (by decide))
  have Z654 := (m.upC 12 1 [13, 28, 44] (by decide))
  have Z664 := (m.upC 12 1 [4, 28, 44] (by decide))
  have Z667 := (m.lowC 12 1 [13, 14, 8, 28, 44] (by decide))
  have Z701 := (m.upC 13 1 [12, 15, 45] (by decide))
  have Z703 := (m.upC 13 1 [12, 9, 29] (by decide))
  have Z707 := (m.upC 13 1 [12, 29, 45] (by decide))
  have Z713 := (m.upC 13 1 [15, 29, 45] (by decide))
  have Z716 := (m.upC 13 1 [9, 29, 45] (by decide))
  have Z717 := (m.upC 13 1 [5, 29, 45] (by decide))
  have Z718 := (m.lowC 13 1 [12, 15, 9, 5, 29] (by decide))
  have Z719 := (m.lowC 13 1 [12, 15, 9, 5, 45] (by decide))
  have Z720 := (m.lowC 13 1 [12, 15, 9, 29, 45] (by decide))
  have Z721 := (m.lowC 13 1 [12, 15, 5, 29, 45] (by decide))
  have Z722 := (m.lowC 13 1 [12, 9, 5, 29, 45] (by decide))
  have Z723 := (m.lowC 13 1 [15, 9, 5, 29, 45] (by decide))
  have Z728 := (m.upC 14 0 [15, 12, 46] (by decide))
  have Z733 := (m.upC 14 0 [15, 6, 46] (by decide))
  have Z736 := (m.upC 14 0 [12, 10, 30] (by decide))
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
  have Z788 := (m.upC 15 0 [13, 11, 7] (by decide))
  have Z789 := (m.upC 15 0 [13, 11, 31] (by decide))
  have Z791 := (m.upC 15 0 [13, 7, 31] (by decide))
  have Z792 := (m.upC 15 0 [13, 7, 47] (by decide))
  have Z793 := (m.upC 15 0 [13, 31, 47] (by decide))
  have Z794 := (m.upC 15 0 [11, 7, 31] (by decide))
  have Z795 := (m.upC 15 0 [11, 7, 47] (by decide))
  have Z796 := (m.upC 15 0 [11, 31, 47] (by decide))
  have Z797 := (m.upC 15 0 [7, 31, 47] (by decide))
  have Z814 := (m.upC 15 1 [13, 11, 7] (by decide))
  have Z816 := (m.upC 15 1 [13, 11, 47] (by decide))
  have Z818 := (m.upC 15 1 [13, 7, 47] (by decide))
  have Z821 := (m.upC 15 1 [11, 7, 47] (by decide))
  have Z826 := (m.lowC 15 1 [14, 13, 11, 31, 47] (by decide))
  have Z827 := (m.lowC 15 1 [14, 13, 7, 31, 47] (by decide))
  have Z828 := (m.lowC 15 1 [14, 11, 7, 31, 47] (by decide))
  have Z833 := (m.upC 16 0 [17, 18, 0] (by decide))
  have Z836 := (m.upC 16 0 [17, 20, 0] (by decide))
  have Z838 := (m.upC 16 0 [17, 24, 0] (by decide))
  have Z840 := (m.upC 16 0 [17, 0, 48] (by decide))
  have Z883 := (m.pinC 17 0 (by decide))
  have Z884 := (m.pinC 17 1 (by decide))
  have Z900 := (m.lowC 17 0 [16, 19, 21, 25, 1, 49] (by decide))
  have Z906 := (m.upC 17 1 [19, 21] (by decide))
  have Z907 := (m.upC 17 1 [19, 25] (by decide))
  have Z909 := (m.upC 17 1 [19, 49] (by decide))
  have Z910 := (m.upC 17 1 [21, 25] (by decide))
  have Z912 := (m.upC 17 1 [21, 49] (by decide))
  have Z914 := (m.upC 17 1 [25, 49] (by decide))
  have Z916 := (m.lowC 17 1 [16, 19, 21, 25, 1, 49] (by decide))
  have Z917 := (m.sepC 18 (by decide))
  have Z935 := (m.upC 18 0 [22, 26, 50] (by decide))
  have Z937 := (m.upC 18 0 [26, 2, 50] (by decide))
  have Z938 := (m.lowC 18 0 [19, 16, 22, 26, 2] (by decide))
  have Z948 := (m.upC 18 1 [19, 22, 26] (by decide))
  have Z950 := (m.upC 18 1 [19, 22, 50] (by decide))
  have Z952 := (m.upC 18 1 [19, 26, 50] (by decide))
  have Z961 := (m.upC 18 1 [22, 26, 50] (by decide))
  have Z964 := (m.lowC 18 1 [19, 16, 22, 26, 2] (by decide))
  have Z966 := (m.lowC 18 1 [19, 16, 22, 2, 50] (by decide))
  have Z967 := (m.lowC 18 1 [19, 16, 26, 2, 50] (by decide))
  have Z969 := (m.lowC 18 1 [16, 22, 26, 2, 50] (by decide))
  have Z970 := (m.sepC 19 (by decide))
  have Z974 := (m.upC 19 0 [18, 17, 51] (by decide))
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
  have Z1021 := (m.lowC 19 1 [18, 23, 27, 3, 51] (by decide))
  have Z1023 := (m.sepC 20 (by decide))
  have Z1032 := (m.upC 20 0 [21, 28, 52] (by decide))
  have Z1038 := (m.upC 20 0 [22, 28, 52] (by decide))
  have Z1046 := (m.lowC 20 0 [21, 22, 16, 4, 52] (by decide))
  have Z1048 := (m.lowC 20 0 [21, 16, 28, 4, 52] (by decide))
  have Z1051 := (m.upC 20 1 [21, 22, 28] (by decide))
  have Z1052 := (m.upC 20 1 [21, 22, 4] (by decide))
  have Z1053 := (m.upC 20 1 [21, 22, 52] (by decide))
  have Z1057 := (m.upC 20 1 [21, 28, 4] (by decide))
  have Z1059 := (m.upC 20 1 [21, 4, 52] (by decide))
  have Z1063 := (m.upC 20 1 [22, 28, 4] (by decide))
  have Z1064 := (m.upC 20 1 [22, 28, 52] (by decide))
  have Z1065 := (m.upC 20 1 [22, 4, 52] (by decide))
  have Z1069 := (m.upC 20 1 [28, 4, 52] (by decide))
  have Z1071 := (m.lowC 20 1 [21, 22, 16, 28, 52] (by decide))
  have Z1076 := (m.sepC 21 (by decide))
  have Z1081 := (m.upC 21 0 [20, 17, 29] (by decide))
  have Z1103 := (m.upC 21 1 [20, 23, 17] (by decide))
  have Z1107 := (m.upC 21 1 [20, 17, 29] (by decide))
  have Z1109 := (m.upC 21 1 [20, 17, 53] (by decide))
  have Z1113 := (m.upC 21 1 [23, 17, 29] (by decide))
  have Z1115 := (m.upC 21 1 [23, 17, 53] (by decide))
  have Z1120 := (m.upC 21 1 [17, 29, 53] (by decide))
  have Z1121 := (m.upC 21 1 [17, 5, 53] (by decide))
  have Z1126 := (m.lowC 21 1 [20, 23, 29, 5, 53] (by decide))
  have Z1129 := (m.sepC 22 (by decide))
  have Z1151 := (m.lowC 22 0 [23, 20, 18, 30, 54] (by decide))
  have Z1153 := (m.lowC 22 0 [23, 20, 30, 6, 54] (by decide))
  have Z1154 := (m.lowC 22 0 [23, 18, 30, 6, 54] (by decide))
  have Z1155 := (m.lowC 22 0 [20, 18, 30, 6, 54] (by decide))
  have Z1161 := (m.upC 22 1 [23, 18, 6] (by decide))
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
  have Z1197 := (m.upC 23 0 [21, 31, 55] (by decide))
  have Z1200 := (m.upC 23 0 [19, 31, 55] (by decide))
  have Z1202 := (m.upC 23 0 [31, 7, 55] (by decide))
  have Z1211 := (m.upC 23 1 [22, 21, 7] (by decide))
  have Z1212 := (m.upC 23 1 [22, 21, 55] (by decide))
  have Z1214 := (m.upC 23 1 [22, 19, 7] (by decide))
  have Z1215 := (m.upC 23 1 [22, 19, 55] (by decide))
  have Z1218 := (m.upC 23 1 [22, 7, 55] (by decide))
  have Z1224 := (m.upC 23 1 [21, 7, 55] (by decide))
  have Z1227 := (m.upC 23 1 [19, 7, 55] (by decide))
  have Z1230 := (m.lowC 23 1 [22, 21, 19, 31, 55] (by decide))
  have Z1233 := (m.lowC 23 1 [22, 19, 31, 7, 55] (by decide))
  have Z1234 := (m.lowC 23 1 [21, 19, 31, 7, 55] (by decide))
  have Z1235 := (m.sepC 24 (by decide))
  have Z1248 := (m.upC 24 0 [26, 28, 56] (by decide))
  have Z1259 := (m.lowC 24 0 [25, 26, 16, 8, 56] (by decide))
  have Z1262 := (m.upC 24 1 [25, 26, 28] (by decide))
  have Z1265 := (m.upC 24 1 [25, 26, 56] (by decide))
  have Z1268 := (m.upC 24 1 [25, 28, 56] (by decide))
  have Z1274 := (m.upC 24 1 [26, 28, 56] (by decide))
  have Z1282 := (m.lowC 24 1 [25, 26, 28, 16, 8] (by decide))
  have Z1285 := (m.lowC 24 1 [25, 26, 16, 8, 56] (by decide))
  have Z1286 := (m.lowC 24 1 [25, 28, 16, 8, 56] (by decide))
  have Z1288 := (m.sepC 25 (by decide))
  have Z1299 := (m.upC 25 0 [27, 29, 17] (by decide))
  have Z1316 := (m.upC 25 1 [24, 27, 17] (by decide))
  have Z1319 := (m.upC 25 1 [24, 29, 17] (by decide))
  have Z1322 := (m.upC 25 1 [24, 17, 9] (by decide))
  have Z1323 := (m.upC 25 1 [24, 17, 57] (by decide))
  have Z1325 := (m.upC 25 1 [27, 29, 17] (by decide))
  have Z1328 := (m.upC 25 1 [27, 17, 9] (by decide))
  have Z1329 := (m.upC 25 1 [27, 17, 57] (by decide))
  have Z1331 := (m.upC 25 1 [29, 17, 9] (by decide))
  have Z1332 := (m.upC 25 1 [29, 17, 57] (by decide))
  have Z1334 := (m.upC 25 1 [17, 9, 57] (by decide))
  have Z1337 := (m.lowC 25 1 [24, 27, 29, 9, 57] (by decide))
  have Z1341 := (m.sepC 26 (by decide))
  have Z1350 := (m.upC 26 0 [27, 18, 58] (by decide))
  have Z1351 := (m.upC 26 0 [27, 10, 58] (by decide))
  have Z1356 := (m.upC 26 0 [24, 18, 58] (by decide))
  have Z1363 := (m.lowC 26 0 [27, 24, 30, 18, 58] (by decide))
  have Z1364 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1366 := (m.lowC 26 0 [27, 30, 18, 10, 58] (by decide))
  have Z1369 := (m.upC 26 1 [27, 24, 18] (by decide))
  have Z1370 := (m.upC 26 1 [27, 24, 10] (by decide))
  have Z1375 := (m.upC 26 1 [27, 18, 10] (by decide))
  have Z1381 := (m.upC 26 1 [24, 18, 10] (by decide))
  have Z1389 := (m.lowC 26 1 [27, 24, 30, 18, 58] (by decide))
  have Z1390 := (m.lowC 26 1 [27, 24, 30, 10, 58] (by decide))
  have Z1392 := (m.lowC 26 1 [27, 30, 18, 10, 58] (by decide))
  have Z1393 := (m.lowC 26 1 [24, 30, 18, 10, 58] (by decide))
  have Z1394 := (m.sepC 27 (by decide))
  have Z1400 := (m.upC 27 0 [26, 31, 11] (by decide))
  have Z1401 := (m.upC 27 0 [26, 31, 59] (by decide))
  have Z1404 := (m.upC 27 0 [26, 11, 59] (by decide))
  have Z1406 := (m.upC 27 0 [25, 31, 11] (by decide))
  have Z1407 := (m.upC 27 0 [25, 31, 59] (by decide))
  have Z1412 := (m.upC 27 0 [31, 19, 59] (by decide))
  have Z1413 := (m.upC 27 0 [31, 11, 59] (by decide))
  have Z1418 := (m.lowC 27 0 [26, 25, 19, 11, 59] (by decide))
  have Z1423 := (m.upC 27 1 [26, 25, 11] (by decide))
  have Z1428 := (m.upC 27 1 [26, 19, 11] (by decide))
  have Z1442 := (m.lowC 27 1 [26, 25, 31, 19, 59] (by decide))
  have Z1446 := (m.lowC 27 1 [25, 31, 19, 11, 59] (by decide))
  have Z1447 := (m.sepC 28 (by decide))
  have Z1469 := (m.lowC 28 0 [29, 30, 24, 20, 60] (by decide))
  have Z1470 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
  have Z1471 := (m.lowC 28 0 [29, 30, 20, 12, 60] (by decide))
  have Z1473 := (m.lowC 28 0 [30, 24, 20, 12, 60] (by decide))
  have Z1479 := (m.upC 28 1 [29, 24, 12] (by decide))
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
  have Z1507 := (m.upC 29 0 [28, 25, 61] (by decide))
  have Z1510 := (m.upC 29 0 [28, 13, 61] (by decide))
  have Z1513 := (m.upC 29 0 [31, 25, 61] (by decide))
  have Z1515 := (m.upC 29 0 [31, 21, 61] (by decide))
  have Z1516 := (m.upC 29 0 [31, 13, 61] (by decide))
  have Z1532 := (m.upC 29 1 [28, 25, 13] (by decide))
  have Z1534 := (m.upC 29 1 [28, 21, 13] (by decide))
  have Z1548 := (m.lowC 29 1 [28, 31, 25, 21, 61] (by decide))
  have Z1549 := (m.lowC 29 1 [28, 31, 25, 13, 61] (by decide))
  have Z1550 := (m.lowC 29 1 [28, 31, 21, 13, 61] (by decide))
  have Z1552 := (m.lowC 29 1 [31, 25, 21, 13, 61] (by decide))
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
  have Z1607 := (m.upC 31 0 [30, 29, 27] (by decide))
  have Z1628 := (m.lowC 31 0 [30, 29, 27, 23, 63] (by decide))
  have Z1629 := (m.lowC 31 0 [30, 29, 27, 15, 63] (by decide))
  have Z1630 := (m.lowC 31 0 [30, 29, 23, 15, 63] (by decide))
  have Z1631 := (m.lowC 31 0 [30, 27, 23, 15, 63] (by decide))
  have Z1663 := (m.upC 32 0 [33, 34, 0] (by decide))
  have Z1666 := (m.upC 32 0 [33, 36, 0] (by decide))
  have Z1668 := (m.upC 32 0 [33, 40, 0] (by decide))
  have Z1669 := (m.upC 32 0 [33, 48, 0] (by decide))
  have Z1712 := (m.pinC 33 0 (by decide))
  have Z1713 := (m.pinC 33 1 (by decide))
  have Z1729 := (m.lowC 33 0 [32, 35, 37, 41, 49, 1] (by decide))
  have Z1735 := (m.upC 33 1 [35, 37] (by decide))
  have Z1736 := (m.upC 33 1 [35, 41] (by decide))
  have Z1739 := (m.upC 33 1 [37, 41] (by decide))
  have Z1742 := (m.upC 33 1 [41, 49] (by decide))
  have Z1745 := (m.lowC 33 1 [32, 35, 37, 41, 49, 1] (by decide))
  have Z1746 := (m.sepC 34 (by decide))
  have Z1752 := (m.upC 34 0 [35, 38, 50] (by decide))
  have Z1763 := (m.upC 34 0 [38, 42, 50] (by decide))
  have Z1768 := (m.lowC 34 0 [35, 32, 38, 42, 2] (by decide))
  have Z1777 := (m.upC 34 1 [35, 38, 42] (by decide))
  have Z1778 := (m.upC 34 1 [35, 38, 50] (by decide))
  have Z1780 := (m.upC 34 1 [35, 42, 50] (by decide))
  have Z1789 := (m.upC 34 1 [38, 42, 50] (by decide))
  have Z1794 := (m.lowC 34 1 [35, 32, 38, 42, 2] (by decide))
  have Z1795 := (m.lowC 34 1 [35, 32, 38, 50, 2] (by decide))
  have Z1796 := (m.lowC 34 1 [35, 32, 42, 50, 2] (by decide))
  have Z1799 := (m.sepC 35 (by decide))
  have Z1811 := (m.upC 35 0 [33, 39, 51] (by decide))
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
  have Z1850 := (m.lowC 35 1 [34, 39, 43, 51, 3] (by decide))
  have Z1852 := (m.sepC 36 (by decide))
  have Z1866 := (m.upC 36 0 [38, 44, 52] (by decide))
  have Z1874 := (m.lowC 36 0 [37, 38, 32, 44, 4] (by decide))
  have Z1875 := (m.lowC 36 0 [37, 38, 32, 52, 4] (by decide))
  have Z1880 := (m.upC 36 1 [37, 38, 44] (by decide))
  have Z1881 := (m.upC 36 1 [37, 38, 52] (by decide))
  have Z1882 := (m.upC 36 1 [37, 38, 4] (by decide))
  have Z1886 := (m.upC 36 1 [37, 44, 52] (by decide))
  have Z1887 := (m.upC 36 1 [37, 44, 4] (by decide))
  have Z1892 := (m.upC 36 1 [38, 44, 52] (by decide))
  have Z1893 := (m.upC 36 1 [38, 44, 4] (by decide))
  have Z1894 := (m.upC 36 1 [38, 52, 4] (by decide))
  have Z1898 := (m.upC 36 1 [44, 52, 4] (by decide))
  have Z1899 := (m.lowC 36 1 [37, 38, 32, 44, 52] (by decide))
  have Z1905 := (m.sepC 37 (by decide))
  have Z1916 := (m.upC 37 0 [39, 33, 45] (by decide))
  have Z1922 := (m.upC 37 0 [33, 45, 53] (by decide))
  have Z1932 := (m.upC 37 1 [36, 39, 33] (by decide))
  have Z1936 := (m.upC 37 1 [36, 33, 45] (by decide))
  have Z1937 := (m.upC 37 1 [36, 33, 53] (by decide))
  have Z1942 := (m.upC 37 1 [39, 33, 45] (by decide))
  have Z1943 := (m.upC 37 1 [39, 33, 53] (by decide))
  have Z1944 := (m.upC 37 1 [39, 33, 5] (by decide))
  have Z1948 := (m.upC 37 1 [33, 45, 53] (by decide))
  have Z1949 := (m.upC 37 1 [33, 45, 5] (by decide))
  have Z1950 := (m.upC 37 1 [33, 53, 5] (by decide))
  have Z1955 := (m.lowC 37 1 [36, 39, 45, 53, 5] (by decide))
  have Z1958 := (m.sepC 38 (by decide))
  have Z1963 := (m.upC 38 0 [39, 34, 46] (by decide))
  have Z1979 := (m.lowC 38 0 [39, 36, 34, 46, 54] (by decide))
  have Z1982 := (m.lowC 38 0 [39, 36, 46, 54, 6] (by decide))
  have Z1983 := (m.lowC 38 0 [39, 34, 46, 54, 6] (by decide))
  have Z1984 := (m.lowC 38 0 [36, 34, 46, 54, 6] (by decide))
  have Z1985 := (m.upC 38 1 [39, 36, 34] (by decide))
  have Z1991 := (m.upC 38 1 [39, 34, 6] (by decide))
  have Z1997 := (m.upC 38 1 [36, 34, 6] (by decide))
  have Z2005 := (m.lowC 38 1 [39, 36, 34, 46, 54] (by decide))
  have Z2006 := (m.lowC 38 1 [39, 36, 34, 46, 6] (by decide))
  have Z2008 := (m.lowC 38 1 [39, 36, 46, 54, 6] (by decide))
  have Z2009 := (m.lowC 38 1 [39, 34, 46, 54, 6] (by decide))
  have Z2010 := (m.lowC 38 1 [36, 34, 46, 54, 6] (by decide))
  have Z2011 := (m.sepC 39 (by decide))
  have Z2013 := (m.upC 39 0 [38, 37, 47] (by decide))
  have Z2016 := (m.upC 39 0 [38, 35, 47] (by decide))
  have Z2019 := (m.upC 39 0 [38, 47, 55] (by decide))
  have Z2020 := (m.upC 39 0 [38, 47, 7] (by decide))
  have Z2021 := (m.upC 39 0 [38, 55, 7] (by decide))
  have Z2028 := (m.upC 39 0 [35, 47, 55] (by decide))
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
  have Z2059 := (m.lowC 39 1 [38, 37, 35, 47, 7] (by decide))
  have Z2060 := (m.lowC 39 1 [38, 37, 35, 55, 7] (by decide))
  have Z2063 := (m.lowC 39 1 [37, 35, 47, 55, 7] (by decide))
  have Z2064 := (m.sepC 40 (by decide))
  have Z2076 := (m.upC 40 0 [42, 44, 56] (by decide))
  have Z2088 := (m.lowC 40 0 [41, 42, 32, 56, 8] (by decide))
  have Z2091 := (m.upC 40 1 [41, 42, 44] (by decide))
  have Z2093 := (m.upC 40 1 [41, 42, 56] (by decide))
  have Z2096 := (m.upC 40 1 [41, 44, 56] (by decide))
  have Z2102 := (m.upC 40 1 [42, 44, 56] (by decide))
  have Z2112 := (m.lowC 40 1 [41, 42, 44, 32, 8] (by decide))
  have Z2114 := (m.lowC 40 1 [41, 42, 32, 56, 8] (by decide))
  have Z2115 := (m.lowC 40 1 [41, 44, 32, 56, 8] (by decide))
  have Z2116 := (m.lowC 40 1 [42, 44, 32, 56, 8] (by decide))
  have Z2117 := (m.sepC 41 (by decide))
  have Z2122 := (m.upC 41 0 [40, 45, 33] (by decide))
  have Z2128 := (m.upC 41 0 [43, 45, 33] (by decide))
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
  have Z2178 := (m.upC 42 0 [43, 34, 58] (by decide))
  have Z2180 := (m.upC 42 0 [43, 58, 10] (by decide))
  have Z2183 := (m.upC 42 0 [40, 46, 10] (by decide))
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
  have Z2219 := (m.lowC 42 1 [43, 40, 46, 58, 10] (by decide))
  have Z2221 := (m.lowC 42 1 [43, 46, 34, 58, 10] (by decide))
  have Z2222 := (m.lowC 42 1 [40, 46, 34, 58, 10] (by decide))
  have Z2223 := (m.sepC 43 (by decide))
  have Z2229 := (m.upC 43 0 [42, 47, 59] (by decide))
  have Z2230 := (m.upC 43 0 [42, 47, 11] (by decide))
  have Z2233 := (m.upC 43 0 [42, 59, 11] (by decide))
  have Z2236 := (m.upC 43 0 [41, 47, 11] (by decide))
  have Z2240 := (m.upC 43 0 [47, 35, 59] (by decide))
  have Z2241 := (m.upC 43 0 [47, 35, 11] (by decide))
  have Z2242 := (m.upC 43 0 [47, 59, 11] (by decide))
  have Z2250 := (m.upC 43 1 [42, 41, 47] (by decide))
  have Z2253 := (m.upC 43 1 [42, 41, 11] (by decide))
  have Z2254 := (m.upC 43 1 [42, 47, 35] (by decide))
  have Z2256 := (m.upC 43 1 [42, 47, 11] (by decide))
  have Z2258 := (m.upC 43 1 [42, 35, 11] (by decide))
  have Z2262 := (m.upC 43 1 [41, 47, 11] (by decide))
  have Z2267 := (m.upC 43 1 [47, 35, 11] (by decide))
  have Z2275 := (m.lowC 43 1 [41, 47, 35, 59, 11] (by decide))
  have Z2276 := (m.sepC 44 (by decide))
  have Z2283 := (m.upC 44 0 [45, 40, 12] (by decide))
  have Z2297 := (m.lowC 44 0 [45, 46, 40, 36, 60] (by decide))
  have Z2299 := (m.lowC 44 0 [45, 46, 40, 60, 12] (by decide))
  have Z2300 := (m.lowC 44 0 [45, 46, 36, 60, 12] (by decide))
  have Z2302 := (m.lowC 44 0 [46, 40, 36, 60, 12] (by decide))
  have Z2307 := (m.upC 44 1 [45, 40, 36] (by decide))
  have Z2309 := (m.upC 44 1 [45, 40, 12] (by decide))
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
  have Z2335 := (m.upC 45 0 [44, 41, 61] (by decide))
  have Z2339 := (m.upC 45 0 [44, 61, 13] (by decide))
  have Z2341 := (m.upC 45 0 [47, 41, 61] (by decide))
  have Z2343 := (m.upC 45 0 [47, 37, 61] (by decide))
  have Z2345 := (m.upC 45 0 [47, 61, 13] (by decide))
  have Z2356 := (m.upC 45 1 [44, 47, 41] (by decide))
  have Z2357 := (m.upC 45 1 [44, 47, 37] (by decide))
  have Z2359 := (m.upC 45 1 [44, 47, 13] (by decide))
  have Z2362 := (m.upC 45 1 [44, 41, 13] (by decide))
  have Z2364 := (m.upC 45 1 [44, 37, 13] (by decide))
  have Z2368 := (m.upC 45 1 [47, 41, 13] (by decide))
  have Z2370 := (m.upC 45 1 [47, 37, 13] (by decide))
  have Z2376 := (m.lowC 45 1 [44, 47, 41, 37, 61] (by decide))
  have Z2378 := (m.lowC 45 1 [44, 47, 41, 61, 13] (by decide))
  have Z2379 := (m.lowC 45 1 [44, 47, 37, 61, 13] (by decide))
  have Z2380 := (m.lowC 45 1 [44, 41, 37, 61, 13] (by decide))
  have Z2381 := (m.lowC 45 1 [47, 41, 37, 61, 13] (by decide))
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
  have Z2435 := (m.sepC 47 (by decide))
  have Z2456 := (m.lowC 47 0 [46, 45, 43, 39, 63] (by decide))
  have Z2458 := (m.lowC 47 0 [46, 45, 43, 63, 15] (by decide))
  have Z2459 := (m.lowC 47 0 [46, 45, 39, 63, 15] (by decide))
  have Z2460 := (m.lowC 47 0 [46, 43, 39, 63, 15] (by decide))
  have Z2472 := (m.upC 47 1 [45, 43, 39] (by decide))
  have Z2473 := (m.upC 47 1 [45, 43, 63] (by decide))
  have Z2475 := (m.upC 47 1 [45, 39, 63] (by decide))
  have Z2477 := (m.upC 47 1 [45, 63, 15] (by decide))
  have Z2478 := (m.upC 47 1 [43, 39, 63] (by decide))
  have Z2483 := (m.lowC 47 1 [46, 45, 43, 39, 15] (by decide))
  have Z2488 := (m.sepC 48 (by decide))
  have Z2499 := (m.upC 48 0 [50, 52, 56] (by decide))
  have Z2511 := (m.lowC 48 0 [49, 50, 52, 32, 16] (by decide))
  have Z2512 := (m.lowC 48 0 [49, 50, 56, 32, 16] (by decide))
  have Z2513 := (m.lowC 48 0 [49, 52, 56, 32, 16] (by decide))
  have Z2525 := (m.upC 48 1 [50, 52, 56] (by decide))
  have Z2537 := (m.lowC 48 1 [49, 50, 52, 32, 16] (by decide))
  have Z2538 := (m.lowC 48 1 [49, 50, 56, 32, 16] (by decide))
  have Z2539 := (m.lowC 48 1 [49, 52, 56, 32, 16] (by decide))
  have Z2551 := (m.upC 49 0 [48, 33, 17] (by decide))
  have Z2557 := (m.upC 49 0 [51, 33, 17] (by decide))
  have Z2560 := (m.upC 49 0 [53, 33, 17] (by decide))
  have Z2561 := (m.upC 49 0 [57, 33, 17] (by decide))
  have Z2577 := (m.upC 49 1 [48, 33, 17] (by decide))
  have Z2583 := (m.upC 49 1 [51, 33, 17] (by decide))
  have Z2586 := (m.upC 49 1 [53, 33, 17] (by decide))
  have Z2587 := (m.upC 49 1 [57, 33, 17] (by decide))
  have Z2594 := (m.sepC 50 (by decide))
  have Z2603 := (m.upC 50 0 [51, 58, 18] (by decide))
  have Z2615 := (m.lowC 50 0 [51, 48, 54, 58, 34] (by decide))
  have Z2616 := (m.lowC 50 0 [51, 48, 54, 58, 18] (by decide))
  have Z2619 := (m.lowC 50 0 [51, 54, 58, 34, 18] (by decide))
  have Z2620 := (m.lowC 50 0 [48, 54, 58, 34, 18] (by decide))
  have Z2623 := (m.upC 50 1 [51, 48, 34] (by decide))
  have Z2630 := (m.upC 50 1 [51, 34, 18] (by decide))
  have Z2636 := (m.upC 50 1 [48, 34, 18] (by decide))
  have Z2641 := (m.lowC 50 1 [51, 48, 54, 58, 34] (by decide))
  have Z2642 := (m.lowC 50 1 [51, 48, 54, 58, 18] (by decide))
  have Z2645 := (m.lowC 50 1 [51, 54, 58, 34, 18] (by decide))
  have Z2646 := (m.lowC 50 1 [48, 54, 58, 34, 18] (by decide))
  have Z2647 := (m.sepC 51 (by decide))
  have Z2652 := (m.upC 51 0 [50, 55, 59] (by decide))
  have Z2653 := (m.upC 51 0 [50, 55, 35] (by decide))
  have Z2654 := (m.upC 51 0 [50, 55, 19] (by decide))
  have Z2655 := (m.upC 51 0 [50, 59, 35] (by decide))
  have Z2664 := (m.upC 51 0 [55, 59, 35] (by decide))
  have Z2665 := (m.upC 51 0 [55, 59, 19] (by decide))
  have Z2666 := (m.upC 51 0 [55, 35, 19] (by decide))
  have Z2671 := (m.lowC 51 0 [50, 49, 59, 35, 19] (by decide))
  have Z2679 := (m.upC 51 1 [50, 55, 35] (by decide))
  have Z2680 := (m.upC 51 1 [50, 55, 19] (by decide))
  have Z2696 := (m.lowC 51 1 [50, 49, 55, 35, 19] (by decide))
  have Z2697 := (m.lowC 51 1 [50, 49, 59, 35, 19] (by decide))
  have Z2699 := (m.lowC 51 1 [49, 55, 59, 35, 19] (by decide))
  have Z2700 := (m.sepC 52 (by decide))
  have Z2710 := (m.upC 52 0 [53, 36, 20] (by decide))
  have Z2721 := (m.lowC 52 0 [53, 54, 48, 60, 36] (by decide))
  have Z2722 := (m.lowC 52 0 [53, 54, 48, 60, 20] (by decide))
  have Z2724 := (m.lowC 52 0 [53, 54, 60, 36, 20] (by decide))
  have Z2726 := (m.lowC 52 0 [54, 48, 60, 36, 20] (by decide))
  have Z2732 := (m.upC 52 1 [53, 48, 36] (by decide))
  have Z2733 := (m.upC 52 1 [53, 48, 20] (by decide))
  have Z2736 := (m.upC 52 1 [53, 36, 20] (by decide))
  have Z2747 := (m.lowC 52 1 [53, 54, 48, 60, 36] (by decide))
  have Z2748 := (m.lowC 52 1 [53, 54, 48, 60, 20] (by decide))
  have Z2750 := (m.lowC 52 1 [53, 54, 60, 36, 20] (by decide))
  have Z2752 := (m.lowC 52 1 [54, 48, 60, 36, 20] (by decide))
  have Z2753 := (m.sepC 53 (by decide))
  have Z2755 := (m.upC 53 0 [52, 55, 61] (by decide))
  have Z2756 := (m.upC 53 0 [52, 55, 37] (by decide))
  have Z2762 := (m.upC 53 0 [52, 61, 21] (by decide))
  have Z2767 := (m.upC 53 0 [55, 61, 37] (by decide))
  have Z2768 := (m.upC 53 0 [55, 61, 21] (by decide))
  have Z2782 := (m.upC 53 1 [52, 55, 37] (by decide))
  have Z2783 := (m.upC 53 1 [52, 55, 21] (by decide))
  have Z2795 := (m.upC 53 1 [55, 37, 21] (by decide))
  have Z2800 := (m.lowC 53 1 [52, 55, 49, 61, 37] (by decide))
  have Z2801 := (m.lowC 53 1 [52, 55, 49, 61, 21] (by decide))
  have Z2804 := (m.lowC 53 1 [52, 49, 61, 37, 21] (by decide))
  have Z2805 := (m.lowC 53 1 [55, 49, 61, 37, 21] (by decide))
  have Z2859 := (m.sepC 55 (by decide))
  have Z2872 := (m.upC 55 0 [53, 51, 23] (by decide))
  have Z2880 := (m.lowC 55 0 [54, 53, 51, 63, 39] (by decide))
  have Z2881 := (m.lowC 55 0 [54, 53, 51, 63, 23] (by decide))
  have Z2883 := (m.lowC 55 0 [54, 53, 63, 39, 23] (by decide))
  have Z2884 := (m.lowC 55 0 [54, 51, 63, 39, 23] (by decide))
  have Z2896 := (m.upC 55 1 [53, 51, 63] (by decide))
  have Z2899 := (m.upC 55 1 [53, 63, 39] (by decide))
  have Z2900 := (m.upC 55 1 [53, 63, 23] (by decide))
  have Z2901 := (m.upC 55 1 [53, 39, 23] (by decide))
  have Z2903 := (m.upC 55 1 [51, 63, 23] (by decide))
  have Z2904 := (m.upC 55 1 [51, 39, 23] (by decide))
  have Z2905 := (m.upC 55 1 [63, 39, 23] (by decide))
  have Z2908 := (m.lowC 55 1 [54, 53, 51, 39, 23] (by decide))
  have Z2912 := (m.sepC 56 (by decide))
  have Z2933 := (m.lowC 56 0 [57, 58, 60, 48, 40] (by decide))
  have Z2934 := (m.lowC 56 0 [57, 58, 60, 48, 24] (by decide))
  have Z2935 := (m.lowC 56 0 [57, 58, 60, 40, 24] (by decide))
  have Z2938 := (m.lowC 56 0 [58, 60, 48, 40, 24] (by decide))
  have Z2947 := (m.upC 56 1 [57, 48, 24] (by decide))
  have Z2958 := (m.upC 56 1 [48, 40, 24] (by decide))
  have Z2959 := (m.lowC 56 1 [57, 58, 60, 48, 40] (by decide))
  have Z2960 := (m.lowC 56 1 [57, 58, 60, 48, 24] (by decide))
  have Z2961 := (m.lowC 56 1 [57, 58, 60, 40, 24] (by decide))
  have Z2964 := (m.lowC 56 1 [58, 60, 48, 40, 24] (by decide))
  have Z2965 := (m.sepC 57 (by decide))
  have Z2966 := (m.upC 57 0 [56, 59, 61] (by decide))
  have Z2971 := (m.upC 57 0 [56, 61, 41] (by decide))
  have Z2972 := (m.upC 57 0 [56, 61, 25] (by decide))
  have Z2977 := (m.upC 57 0 [59, 61, 41] (by decide))
  have Z2978 := (m.upC 57 0 [59, 61, 25] (by decide))
  have Z3001 := (m.upC 57 1 [56, 41, 25] (by decide))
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
  have Z3073 := (m.upC 59 0 [58, 57, 51] (by decide))
  have Z3074 := (m.upC 59 0 [58, 57, 43] (by decide))
  have Z3075 := (m.upC 59 0 [58, 57, 27] (by decide))
  have Z3079 := (m.upC 59 0 [58, 51, 43] (by decide))
  have Z3080 := (m.upC 59 0 [58, 51, 27] (by decide))
  have Z3081 := (m.upC 59 0 [58, 43, 27] (by decide))
  have Z3087 := (m.upC 59 0 [57, 43, 27] (by decide))
  have Z3092 := (m.lowC 59 0 [58, 57, 63, 51, 43] (by decide))
  have Z3093 := (m.lowC 59 0 [58, 57, 63, 51, 27] (by decide))
  have Z3094 := (m.lowC 59 0 [58, 57, 63, 43, 27] (by decide))
  have Z3096 := (m.lowC 59 0 [58, 63, 51, 43, 27] (by decide))
  have Z3198 := (m.lowC 61 0 [60, 63, 57, 53, 45] (by decide))
  have Z3199 := (m.lowC 61 0 [60, 63, 57, 53, 29] (by decide))
  have Z3200 := (m.lowC 61 0 [60, 63, 57, 45, 29] (by decide))
  have Z3201 := (m.lowC 61 0 [60, 63, 53, 45, 29] (by decide))
  have Z3230 := (m.pinC 62 0 (by decide))
  have Z3231 := (m.pinC 62 1 (by decide))
  have Z3242 := (m.upC 62 0 [58, 46] (by decide))
  have Z3243 := (m.upC 62 0 [58, 30] (by decide))
  have Z3246 := (m.upC 62 0 [46, 30] (by decide))
  have Z3247 := (m.lowC 62 0 [63, 60, 58, 54, 46, 30] (by decide))
  have Z3248 := (m.upC 62 1 [63, 60] (by decide))
  have Z3249 := (m.upC 62 1 [63, 58] (by decide))
  have Z3250 := (m.upC 62 1 [63, 54] (by decide))
  have Z3251 := (m.upC 62 1 [63, 46] (by decide))
  have Z3264 := (m.sepC 63 (by decide))
  have Z3298 := (m.upC 63 1 [62, 55, 47] (by decide))
  have Z3316 := (m.lowC 63 1 [61, 59, 55, 47, 31] (by decide))
  have Z3317 := (m.bitC 0 0 (by decide))
  have Z3318 := (m.conC 0 (by decide))
  have Z3323 := (m.bitC 0 3 (by decide))
  have Z3325 := (m.bitC 0 4 (by decide))
  have Z3327 := (m.bitC 0 5 (by decide))
  have Z3328 := (m.conC 5 (by decide))
  have Z3392 := (m.bitC 7 0 (by decide))
  have Z3395 := (m.bitC 7 3 (by decide))
  have Z3397 := (m.bitC 7 4 (by decide))
  have Z3399 := (m.bitC 7 5 (by decide))
  have Z3427 := (m.bitC 10 3 (by decide))
  have Z3428 := (m.bitC 10 4 (by decide))
  have Z3447 := (m.bitC 12 4 (by decide))
  have Z3460 := (m.bitC 14 0 (by decide))
  have Z3488 := (m.bitC 17 0 (by decide))
  have Z3489 := (m.bitC 17 1 (by decide))
  have Z3491 := (m.bitC 17 2 (by decide))
  have Z3495 := (m.bitC 17 4 (by decide))
  have Z3496 := (m.bitC 17 5 (by decide))
  have Z3498 := (m.bitC 18 0 (by decide))
  have Z3521 := (m.bitC 20 2 (by decide))
  have Z3525 := (m.bitC 20 5 (by decide))
  have Z3536 := (m.bitC 22 0 (by decide))
  have Z3560 := (m.bitC 24 4 (by decide))
  have Z3572 := (m.bitC 26 0 (by decide))
  have Z3582 := (m.bitC 27 1 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3617 := (m.bitC 31 3 (by decide))
  have Z3620 := (m.conC 11 (by decide))
  have Z3632 := (m.bitC 33 0 (by decide))
  have Z3633 := (m.bitC 33 1 (by decide))
  have Z3637 := (m.bitC 33 3 (by decide))
  have Z3639 := (m.bitC 33 4 (by decide))
  have Z3641 := (m.bitC 33 5 (by decide))
  have Z3651 := (m.bitC 34 5 (by decide))
  have Z3661 := (m.bitC 36 0 (by decide))
  have Z3670 := (m.bitC 36 5 (by decide))
  have Z3688 := (m.bitC 38 5 (by decide))
  have Z3706 := (m.bitC 40 5 (by decide))
  have Z3724 := (m.bitC 42 5 (by decide))
  have Z3741 := (m.bitC 44 5 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3763 := (m.conC 10 (by decide))
  have Z3764 := (m.bitC 47 5 (by decide))
  have Z3765 := (m.bitC 48 0 (by decide))
  have Z3773 := (m.bitC 48 4 (by decide))
  have Z3774 := (m.bitC 48 5 (by decide))
  have Z3791 := (m.bitC 50 4 (by decide))
  have Z3794 := (m.bitC 51 1 (by decide))
  have Z3800 := (m.bitC 51 5 (by decide))
  have Z3808 := (m.bitC 52 4 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3831 := (m.bitC 55 4 (by decide))
  have Z3839 := (m.bitC 56 3 (by decide))
  have Z3854 := (m.conC 2 (by decide))
  have Z3855 := (m.bitC 58 3 (by decide))
  have Z3856 := (m.bitC 58 4 (by decide))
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
  have Z3897 := (m.pairC 7 0 14 0 (by decide))
  have Z3900 := (m.pairC 7 0 22 0 (by decide))
  have Z3901 := (m.pairC 7 0 26 0 (by decide))
  have Z3902 := (m.pairC 7 0 28 0 (by decide))
  have Z3903 := (m.pairC 7 0 31 0 (by decide))
  have Z3904 := (m.pairC 7 0 32 0 (by decide))
  have Z3906 := (m.pairC 7 0 38 0 (by decide))
  have Z3907 := (m.pairC 7 0 42 0 (by decide))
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
  have Z3922 := (m.pairC 11 0 22 0 (by decide))
  have Z3923 := (m.pairC 11 0 26 0 (by decide))
  have Z3924 := (m.pairC 11 0 28 0 (by decide))
  have Z3925 := (m.pairC 11 0 31 0 (by decide))
  have Z3926 := (m.pairC 11 0 32 0 (by decide))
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
  have Z3940 := (m.pairC 13 0 14 0 (by decide))
  have Z3943 := (m.pairC 13 0 22 0 (by decide))
  have Z3944 := (m.pairC 13 0 26 0 (by decide))
  have Z3945 := (m.pairC 13 0 28 0 (by decide))
  have Z3946 := (m.pairC 13 0 31 0 (by decide))
  have Z3947 := (m.pairC 13 0 32 0 (by decide))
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
  have Z3963 := (m.pairC 14 0 22 0 (by decide))
  have Z3964 := (m.pairC 14 0 26 0 (by decide))
  have Z3965 := (m.pairC 14 0 28 0 (by decide))
  have Z3966 := (m.pairC 14 0 31 0 (by decide))
  have Z3967 := (m.pairC 14 0 32 0 (by decide))
  have Z3969 := (m.pairC 14 0 38 0 (by decide))
  have Z3970 := (m.pairC 14 0 42 0 (by decide))
  have Z3971 := (m.pairC 14 0 44 0 (by decide))
  have Z3972 := (m.pairC 14 0 47 0 (by decide))
  have Z3974 := (m.pairC 14 0 49 1 (by decide))
  have Z3975 := (m.pairC 14 0 50 0 (by decide))
  have Z3976 := (m.pairC 14 0 52 0 (by decide))
  have Z3977 := (m.pairC 14 0 55 0 (by decide))
  have Z3978 := (m.pairC 14 0 56 0 (by decide))
  have Z3979 := (m.pairC 14 0 59 0 (by decide))
  have Z3980 := (m.pairC 14 0 61 0 (by decide))
  have Z3981 := (m.pairC 16 0 22 0 (by decide))
  have Z3983 := (m.pairC 16 0 26 0 (by decide))
  have Z3993 := (m.pairC 16 0 38 0 (by decide))
  have Z3995 := (m.pairC 16 0 42 0 (by decide))
  have Z3997 := (m.pairC 16 0 44 0 (by decide))
  have Z3999 := (m.pairC 16 0 47 0 (by decide))
  have Z4005 := (m.pairC 16 0 50 0 (by decide))
  have Z4011 := (m.pairC 16 0 56 0 (by decide))
  have Z4013 := (m.pairC 16 0 59 0 (by decide))
  have Z4017 := (m.pairC 22 0 26 0 (by decide))
  have Z4018 := (m.pairC 22 0 28 0 (by decide))
  have Z4019 := (m.pairC 22 0 31 0 (by decide))
  have Z4020 := (m.pairC 22 0 32 0 (by decide))
  have Z4022 := (m.pairC 22 0 38 0 (by decide))
  have Z4023 := (m.pairC 22 0 42 0 (by decide))
  have Z4024 := (m.pairC 22 0 44 0 (by decide))
  have Z4025 := (m.pairC 22 0 47 0 (by decide))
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
  have Z4038 := (m.pairC 26 0 38 0 (by decide))
  have Z4039 := (m.pairC 26 0 42 0 (by decide))
  have Z4040 := (m.pairC 26 0 44 0 (by decide))
  have Z4041 := (m.pairC 26 0 47 0 (by decide))
  have Z4043 := (m.pairC 26 0 49 1 (by decide))
  have Z4044 := (m.pairC 26 0 50 0 (by decide))
  have Z4045 := (m.pairC 26 0 52 0 (by decide))
  have Z4046 := (m.pairC 26 0 55 0 (by decide))
  have Z4047 := (m.pairC 26 0 56 0 (by decide))
  have Z4048 := (m.pairC 26 0 59 0 (by decide))
  have Z4049 := (m.pairC 26 0 61 0 (by decide))
  have Z4050 := (m.pairC 28 0 31 0 (by decide))
  have Z4051 := (m.pairC 28 0 32 0 (by decide))
  have Z4053 := (m.pairC 28 0 38 0 (by decide))
  have Z4054 := (m.pairC 28 0 42 0 (by decide))
  have Z4055 := (m.pairC 28 0 44 0 (by decide))
  have Z4056 := (m.pairC 28 0 47 0 (by decide))
  have Z4058 := (m.pairC 28 0 49 1 (by decide))
  have Z4059 := (m.pairC 28 0 50 0 (by decide))
  have Z4060 := (m.pairC 28 0 52 0 (by decide))
  have Z4061 := (m.pairC 28 0 55 0 (by decide))
  have Z4062 := (m.pairC 28 0 56 0 (by decide))
  have Z4063 := (m.pairC 28 0 59 0 (by decide))
  have Z4064 := (m.pairC 28 0 61 0 (by decide))
  have Z4065 := (m.pairC 31 0 32 0 (by decide))
  have Z4067 := (m.pairC 31 0 38 0 (by decide))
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
  have Z4079 := (m.pairC 32 0 38 0 (by decide))
  have Z4081 := (m.pairC 32 0 42 0 (by decide))
  have Z4083 := (m.pairC 32 0 44 0 (by decide))
  have Z4085 := (m.pairC 32 0 47 0 (by decide))
  have Z4091 := (m.pairC 32 0 50 0 (by decide))
  have Z4093 := (m.pairC 32 0 52 0 (by decide))
  have Z4095 := (m.pairC 32 0 55 0 (by decide))
  have Z4097 := (m.pairC 32 0 56 0 (by decide))
  have Z4099 := (m.pairC 32 0 59 0 (by decide))
  have Z4101 := (m.pairC 32 0 61 0 (by decide))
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
  have Z4144 := (m.pairC 49 1 52 0 (by decide))
  have Z4146 := (m.pairC 49 1 55 0 (by decide))
  have Z4147 := (m.pairC 49 0 56 0 (by decide))
  have Z4148 := (m.pairC 49 1 56 0 (by decide))
  have Z4149 := (m.pairC 49 0 59 0 (by decide))
  have Z4150 := (m.pairC 49 1 59 0 (by decide))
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
  intro h55 h61 h67 h69 h79 h95 h96 h124 h126 h128 h136
  have u55 := negOk (f:=f) (i:=55) (fun eq => h55 ((cell (p:=z) (x:=54) (s:=0) (by decide) (by decide)).mp eq))
  have u61 := negOk (f:=f) (i:=61) (fun eq => h61 ((cell (p:=z) (x:=60) (s:=0) (by decide) (by decide)).mp eq))
  have u67 := negOk (f:=f) (i:=67) (fun eq => h67 ((cell (p:=z) (x:=2) (s:=1) (by decide) (by decide)).mp eq))
  have u69 := posOk (f:=f) (i:=69) ((cell (p:=z) (x:=4) (s:=1) (by decide) (by decide)).mpr h69)
  have u79 := negOk (f:=f) (i:=79) (fun eq => h79 ((cell (p:=z) (x:=14) (s:=1) (by decide) (by decide)).mp eq))
  have u95 := negOk (f:=f) (i:=95) (fun eq => h95 ((cell (p:=z) (x:=30) (s:=1) (by decide) (by decide)).mp eq))
  have u96 := negOk (f:=f) (i:=96) (fun eq => h96 ((cell (p:=z) (x:=31) (s:=1) (by decide) (by decide)).mp eq))
  have u124 := negOk (f:=f) (i:=124) (fun eq => h124 ((cell (p:=z) (x:=59) (s:=1) (by decide) (by decide)).mp eq))
  have u126 := negOk (f:=f) (i:=126) (fun eq => h126 ((cell (p:=z) (x:=61) (s:=1) (by decide) (by decide)).mp eq))
  have u128 := posOk (f:=f) (i:=128) ((cell (p:=z) (x:=63) (s:=1) (by decide) (by decide)).mpr h128)
  have u136 := posOk (f:=f) (i:=136) ((endpointIff z 7 (by decide)).mpr h136)
  have u1 := Z1
  have u65 := Z2
  have u73 := (R u69 (R u65 Z28 65) 69)
  have u81 := (R u69 (R u65 Z29 65) 69)
  have u97 := (R u69 (R u65 Z30 65) 69)
  have u5 := (R u69 Z194 69)
  have u18 := Z883
  have u82 := Z884
  have u34 := Z1712
  have u98 := Z1713
  have u63 := Z3230
  have u127 := Z3231
  have u125 := (R u128 (R u127 Z3248 127) 128)
  have u123 := (R u128 (R u127 Z3249 127) 128)
  have u119 := (R u128 (R u127 Z3250 127) 128)
  have u111 := (R u128 (R u127 Z3251 127) 128)
  have u64 := (R u128 Z3264 128)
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
  have u143 := (R Z3460 u205 205)
  have u151 := (R Z3536 u205 205)
  have u155 := (R Z3572 u205 205)
  have u157 := (R Z3589 u205 205)
  have u160 := (R Z3617 u212 212)
  have good : Claims4 f s2563730 := ⟨⟨⟨⟨⟨(R (R (R u1 Z18 1) u2 2) u5 5),Z1337,Z2345,Z3954⟩,⟨Z536,(R u63 Z1572 63),Z2647,Z4054⟩,⟨Z792,(R u98 Z1944 98),(R (R Z2964 u123 123) u125 125),Z4136⟩,⟨(R u69 Z1069 69),(R u98 Z2151 98),Z3639,(R u69 Z1069 69)⟩⟩,⟨⟨(R u69 (R u65 Z237 65) 69),Z1394,(R u63 Z2392 63),(R Z3974 u79 79)⟩,⟨Z614,(R u98 (R (R Z1745 u66 66) u97 97) 98),(R (R (R Z2721 u55 55) u61 61) u181 181),(R Z4073 u96 96)⟩,⟨(R u18 (R u1 Z840 1) 18),(R (R Z2008 u111 111) u119 119),(R u63 Z3035 63),Z4155⟩,⟨(R (R Z1155 u55 55) u151 151),(R Z2195 u171 171),Z3866,(R (R Z1155 u55 55) u151 151)⟩⟩,⟨⟨Z320,(R (R Z1471 u61 61) u157 157),(R u128 Z2478 128),Z4017⟩,⟨Z703,(R u98 Z1827 98),Z2768,Z4103⟩,⟨Z961,Z2044,(R (R (R Z3199 u61 61) u64 64) u190 190),Z961⟩,⟨Z1211,Z2241,Z3914,Z1211⟩⟩,⟨⟨(R u1 Z417 1),Z1515,(R u98 (R u82 Z2583 82) 98),(R Z4035 u96 96)⟩,⟨(R Z749 u143 143),(R u69 Z1882 69),(R u128 Z2900 128),Z4120⟩,⟨(R u82 Z1011 82),Z2088,Z3428,(R u82 Z1011 82)⟩,⟨Z1274,Z2307,Z3934,Z1274⟩⟩⟩,⟨⟨⟨Z184,Z1356,Z2362,Z3958⟩,⟨(R (R (R Z564 u67 67) u73 73) u79 79),(R (R Z1629 u64 64) u160 160),Z2655,Z4059⟩,⟨Z796,Z1955,Z2972,(R Z4140 u126 126)⟩,⟨(R u82 Z1103 82),(R u98 Z2158 98),Z3670,(R u82 Z1103 82)⟩⟩,⟨⟨(R u69 Z275 69),Z1406,(R u63 Z2399 63),(R Z3978 u79 79)⟩,⟨Z621,Z1768,Z2732,(R (R Z4077 u96 96) u124 124)⟩,⟨(R u82 Z909 82),Z2013,Z3073,Z4159⟩,⟨(R (R Z1179 u95 95) u119 119),Z2205,(R Z3897 u79 79),(R (R Z1179 u95 95) u119 119)⟩⟩,⟨⟨(R u69 Z342 69),(R (R Z1495 u95 95) u125 125),Z2511,Z4022⟩,⟨Z717,(R u98 Z1837 98),(R Z2800 u126 126),Z4108⟩,⟨(R (R Z969 u67 67) u81 81),Z2051,(R u63 Z3243 63),(R (R Z969 u67 67) u81 81)⟩,⟨Z1218,Z2254,Z3918,Z1218⟩⟩,⟨⟨(R (R Z509 u66 66) u73 73),(R (R Z1548 u96 96) u126 126),Z2603,Z4040⟩,⟨Z779,(R u69 Z1893 69),(R u128 Z2905 128),Z4124⟩,⟨Z1032,Z2102,Z3491,Z1032⟩,⟨Z1288,(R (R Z2325 u111 111) u125 125),(R Z3938 u124 124),Z1288⟩⟩⟩,⟨⟨⟨(R (R Z191 u66 66) u67 67),Z1369,(R Z2376 u126 126),(R Z3964 u79 79)⟩,⟨Z595,(R u34 (R u1 Z1666 1) 34),Z2671,(R Z4063 u124 124)⟩,⟨Z818,(R (R Z1982 u55 55) u167 167),(R (R Z3017 u124 124) u126 126),Z4146⟩,⟨(R u82 Z1115 82),Z2166,Z3773,(R u82 Z1115 82)⟩⟩,⟨⟨Z287,Z1418,(R (R Z2456 u64 64) u176 176),Z3983⟩,⟨Z634,Z1789,(R (R Z2748 u119 119) u125 125),Z4083⟩,⟨(R u82 (R (R Z916 u66 66) u81 81) 82),Z2021,Z3080,(R Z4163 u124 124)⟩,⟨Z1184,(R (R Z2221 u111 111) u123 123),(R Z3903 u96 96),Z1184⟩⟩,⟨⟨Z392,Z1500,(R (R Z2537 u81 81) u97 97),Z4027⟩,⟨Z721,(R u98 Z1841 98),Z2859,(R Z4112 u124 124)⟩,⟨(R u82 Z997 82),Z2055,(R u128 (R (R (R Z3316 u96 96) u124 124) u126 126) 128),(R u82 Z997 82)⟩,⟨(R Z1233 u96 96),Z2267,Z3924,(R Z1233 u96 96)⟩⟩,⟨⟨Z517,(R u63 Z1557 63),(R (R Z2620 u55 55) u179 179),Z4045⟩,⟨Z783,Z1905,(R (R Z2934 u61 61) u185 185),Z4128⟩,⟨Z1051,(R (R Z2116 u73 73) u97 97),Z3521,Z1051⟩,⟨(R u82 Z1322 82),Z2330,Z3944,(R u82 Z1322 82)⟩⟩⟩,⟨⟨⟨(R u69 (R u65 Z227 65) 69),(R (R Z1389 u95 95) u123 123),(R Z2381 u126 126),(R Z3969 u79 79)⟩,⟨Z607,(R u98 Z1735 98),(R Z2697 u124 124),(R Z4068 u96 96)⟩,⟨(R (R Z828 u79 79) u96 96),Z1991,(R u63 Z3025 63),(R Z4150 u124 124)⟩,⟨Z1129,Z2183,Z3823,Z1129⟩⟩,⟨⟨Z308,(R (R Z1446 u96 96) u124 124),Z2472,Z3999⟩,⟨Z654,Z1799,Z2755,Z4095⟩,⟨Z938,Z2040,(R (R Z3093 u64 64) u188 188),(R (R Z4167 u124 124) u126 126)⟩,⟨Z1192,Z2230,Z3908,Z1192⟩⟩,⟨⟨Z402,Z1504,(R u34 (R u18 Z2557 18) 34),Z4031⟩,⟨Z733,(R Z1874 u5 5),(R (R (R Z2883 u55 55) u64 64) u184 184),Z4116⟩,⟨(R u82 Z1007 82),Z2060,Z3325,(R u82 Z1007 82)⟩,⟨Z1259,(R (R Z2297 u61 61) u173 173),Z3929,Z1259⟩⟩,⟨⟨Z524,(R u63 Z1566 63),(R (R Z2641 u119 119) u123 123),(R Z4049 u126 126)⟩,⟨Z787,(R u98 Z1936 98),Z2958,(R Z4132 u126 126)⟩,⟨(R u69 Z1059 69),(R u34 Z2131 34),Z3613,(R u69 Z1059 69)⟩,⟨(R u82 Z1329 82),Z2335,Z3949,(R u82 Z1329 82)⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z99 1),Z1341,Z2356,Z3955⟩,⟨Z548,(R u63 Z1573 63),Z2652,Z4055⟩,⟨Z793,(R u98 Z1948 98),Z2965,Z4137⟩,⟨(R Z1071 u81 81),(R u98 Z2152 98),Z3641,(R Z1071 u81 81)⟩⟩,⟨⟨(R u69 (R u65 Z238 65) 69),Z1400,(R u63 Z2394 63),(R Z3975 u79 79)⟩,⟨Z616,Z1746,(R (R (R Z2722 u55 55) u61 61) u181 181),(R Z4074 u96 96)⟩,⟨(R u18 (R Z900 u2 2) 18),(R (R Z2009 u111 111) u119 119),(R u63 Z3036 63),(R Z4156 u124 124)⟩,⟨Z1161,(R Z2196 u171 171),Z3868,Z1161⟩⟩,⟨⟨(R u69 Z329 69),(R (R Z1473 u61 61) u157 157),(R Z2483 u111 111),Z4018⟩,⟨Z707,(R u98 Z1828 98),Z2782,Z4104⟩,⟨(R (R Z964 u67 67) u81 81),Z2045,(R (R (R Z3200 u61 61) u64 64) u190 190),(R (R Z964 u67 67) u81 81)⟩,⟨Z1212,Z2242,Z3915,Z1212⟩⟩,⟨⟨(R u1 Z420 1),Z1516,(R u98 (R u82 Z2586 82) 98),Z4036⟩,⟨(R Z750 u143 143),Z1886,Z2901,Z4121⟩,⟨(R u82 Z1012 82),Z2091,Z3447,(R u82 Z1012 82)⟩,⟨(R (R Z1282 u73 73) u81 81),Z2309,Z3935,(R (R Z1282 u73 73) u81 81)⟩⟩⟩,⟨⟨⟨Z185,(R Z1363 u155 155),Z2364,(R Z3959 u124 124)⟩,⟨Z565,(R (R Z1630 u64 64) u160 160),Z2664,Z4060⟩,⟨Z797,Z1958,Z2977,Z4141⟩,⟨(R u82 Z1107 82),(R u98 Z2160 98),Z3706,(R u82 Z1107 82)⟩⟩,⟨⟨(R u69 Z276 69),Z1407,(R u63 Z2401 63),(R (R Z3979 u79 79) u124 124)⟩,⟨Z622,Z1777,Z2733,(R (R Z4078 u96 96) u126 126)⟩,⟨(R u82 Z910 82),Z2016,Z3074,(R Z4160 u124 124)⟩,⟨(R (R Z1180 u95 95) u119 119),Z2211,Z3900,(R (R Z1180 u95 95) u119 119)⟩⟩,⟨⟨Z380,(R (R Z1496 u95 95) u125 125),Z2512,Z4023⟩,⟨Z718,(R u98 Z1838 98),(R Z2801 u126 126),Z4109⟩,⟨Z970,Z2052,(R u63 Z3246 63),Z970⟩,⟨Z1224,Z2256,(R Z3919 u79 79),Z1224⟩⟩,⟨⟨(R (R Z510 u66 66) u73 73),(R (R Z1549 u96 96) u126 126),(R (R Z2615 u55 55) u179 179),Z4041⟩,⟨Z780,(R u69 Z1894 69),(R Z2908 u119 119),Z4125⟩,⟨Z1038,(R (R Z2112 u73 73) u97 97),Z3495,Z1038⟩,⟨(R u18 Z1299 18),(R (R Z2326 u111 111) u125 125),(R Z3939 u126 126),(R u18 Z1299 18)⟩⟩⟩,⟨⟨⟨(R u69 (R u65 Z221 65) 69),Z1370,(R Z2378 u126 126),(R Z3965 u79 79)⟩,⟨Z599,(R u34 (R u1 Z1668 1) 34),Z2679,(R Z4064 u126 126)⟩,⟨Z821,(R (R Z1983 u55 55) u167 167),(R u63 Z3019 63),Z4147⟩,⟨(R u82 Z1120 82),Z2170,Z3774,(R u82 Z1120 82)⟩⟩,⟨⟨Z288,Z1423,(R (R Z2458 u64 64) u176 176),Z3993⟩,⟨(R Z643 u5 5),(R (R Z1794 u67 67) u97 97),(R (R Z2750 u119 119) u125 125),Z4085⟩,⟨Z917,Z2028,Z3081,(R Z4164 u126 126)⟩,⟨Z1187,(R (R Z2222 u111 111) u123 123),Z3904,Z1187⟩⟩,⟨⟨Z398,Z1501,(R (R Z2538 u81 81) u97 97),Z4028⟩,⟨Z722,Z1850,Z2872,(R Z4113 u126 126)⟩,⟨(R u82 Z998 82),Z2056,Z3317,(R u82 Z998 82)⟩,⟨(R Z1234 u96 96),(R Z2275 u124 124),(R Z3925 u96 96),(R Z1234 u96 96)⟩⟩,⟨⟨Z518,(R u63 Z1560 63),Z2623,Z4046⟩,⟨Z784,(R u34 Z1916 34),(R (R Z2935 u61 61) u185 185),Z4129⟩,⟨(R u69 Z1052 69),Z2117,Z3525,(R u69 Z1052 69)⟩,⟨(R u82 Z1323 82),Z2331,Z3945,(R u82 Z1323 82)⟩⟩⟩,⟨⟨⟨(R u69 (R u65 Z231 65) 69),(R (R Z1390 u95 95) u123 123),(R u63 Z2385 63),(R Z3970 u79 79)⟩,⟨Z611,(R u98 Z1736 98),(R Z2699 u124 124),(R Z4069 u96 96)⟩,⟨(R u18 (R u1 Z833 1) 18),Z1997,(R u63 Z3029 63),(R Z4152 u126 126)⟩,⟨(R (R Z1151 u55 55) u151 151),Z2186,Z3854,(R (R Z1151 u55 55) u151 151)⟩⟩,⟨⟨Z309,Z1447,(R u128 Z2473 128),Z4005⟩,⟨(R u69 Z664 69),(R u34 Z1811 34),Z2756,Z4097⟩,⟨Z948,Z2041,(R (R Z3094 u64 64) u188 188),Z948⟩,⟨Z1197,Z2233,Z3909,Z1197⟩⟩,⟨⟨Z403,Z1507,(R u34 (R u18 Z2560 18) 34),(R Z4032 u124 124)⟩,⟨Z736,(R Z1875 u5 5),(R (R (R Z2884 u55 55) u64 64) u184 184),Z4117⟩,⟨(R u82 Z1008 82),Z2063,Z3327,(R u82 Z1008 82)⟩,⟨Z1262,(R (R Z2299 u61 61) u173 173),Z3930,Z1262⟩⟩,⟨⟨Z525,(R u63 Z1568 63),(R (R Z2642 u119 119) u123 123),(R Z4050 u96 96)⟩,⟨Z788,(R u98 Z1937 98),(R (R Z2959 u123 123) u125 125),Z4133⟩,⟨(R u69 Z1063 69),(R u34 Z2134 34),Z3632,(R u69 Z1063 69)⟩,⟨(R u82 Z1331 82),Z2339,Z3950,(R u82 Z1331 82)⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z103 1),Z1350,Z2357,Z3956⟩,⟨(R (R (R Z559 u67 67) u73 73) u79 79),Z1607,Z2653,Z4056⟩,⟨Z794,(R u98 Z1949 98),Z2966,Z4138⟩,⟨Z1076,(R u98 Z2154 98),Z3651,Z1076⟩⟩,⟨⟨(R u69 (R u65 Z239 65) 69),Z1401,(R u63 Z2396 63),(R Z3976 u79 79)⟩,⟨Z617,Z1752,(R (R (R Z2724 u55 55) u61 61) u181 181),(R Z4075 u96 96)⟩,⟨(R u82 Z906 82),(R (R Z2010 u111 111) u119 119),(R u63 Z3037 63),(R Z4157 u126 126)⟩,⟨(R Z1176 u95 95),Z2198,Z3895,(R Z1176 u95 95)⟩⟩,⟨⟨(R u69 Z330 69),Z1479,Z2488,(R Z4019 u96 96)⟩,⟨Z713,(R u98 Z1829 98),Z2783,Z4105⟩,⟨(R (R Z966 u67 67) u81 81),Z2046,(R (R (R Z3201 u61 61) u64 64) u190 190),(R (R Z966 u67 67) u81 81)⟩,⟨Z1214,Z2250,(R Z3916 u124 124),Z1214⟩⟩,⟨⟨Z497,Z1532,(R u98 (R u82 Z2587 82) 98),Z4038⟩,⟨Z777,(R u69 Z1887 69),(R u128 Z2903 128),(R Z4122 u124 124)⟩,⟨Z1021,Z2093,Z3488,Z1021⟩,⟨(R (R Z1285 u73 73) u81 81),(R (R Z2323 u111 111) u125 125),Z3936,(R (R Z1285 u73 73) u81 81)⟩⟩⟩,⟨⟨⟨Z187,(R Z1364 u155 155),Z2368,(R Z3960 u126 126)⟩,⟨Z593,(R (R Z1631 u64 64) u160 160),Z2665,Z4061⟩,⟨Z814,Z1963,Z2978,Z4142⟩,⟨(R u82 Z1109 82),(R u98 Z2161 98),Z3756,(R u82 Z1109 82)⟩⟩,⟨⟨(R u69 Z277 69),Z1412,(R u63 Z2402 63),(R (R Z3980 u79 79) u126 126)⟩,⟨Z628,Z1778,Z2736,Z4079⟩,⟨(R u82 Z912 82),Z2019,Z3075,(R Z4161 u126 126)⟩,⟨(R (R Z1181 u95 95) u119 119),(R (R Z2217 u111 111) u123 123),Z3901,(R (R Z1181 u95 95) u119 119)⟩⟩,⟨⟨Z385,(R (R Z1497 u95 95) u125 125),Z2513,Z4024⟩,⟨Z719,(R u98 Z1839 98),(R Z2804 u126 126),Z4110⟩,⟨(R u18 Z974 18),Z2053,(R (R (R u63 (R (R Z3247 u55 55) u61 61) 63) u64 64) u191 191),(R u18 Z974 18)⟩,⟨Z1227,Z2258,Z3922,Z1227⟩⟩,⟨⟨Z512,(R (R Z1550 u96 96) u126 126),(R (R Z2616 u55 55) u179 179),Z4043⟩,⟨Z781,(R u69 Z1898 69),Z2912,Z4126⟩,⟨(R Z1046 u5 5),(R (R Z2114 u73 73) u97 97),Z3496,(R Z1046 u5 5)⟩,⟨(R u82 Z1316 82),(R (R Z2328 u111 111) u125 125),(R Z3940 u79 79),(R u82 Z1316 82)⟩⟩⟩,⟨⟨⟨(R u69 (R u65 Z225 65) 69),Z1375,(R Z2379 u126 126),(R (R Z3966 u79 79) u96 96)⟩,⟨Z600,(R u34 (R u1 Z1669 1) 34),Z2680,(R Z4065 u96 96)⟩,⟨(R (R Z826 u79 79) u96 96),(R (R Z1984 u55 55) u167 167),(R u63 Z3023 63),Z4148⟩,⟨(R u82 Z1121 82),Z2178,Z3794,(R u82 Z1121 82)⟩⟩,⟨⟨(R Z299 u66 66),Z1428,(R (R Z2459 u64 64) u176 176),Z3995⟩,⟨(R u69 Z652 69),(R (R Z1795 u67 67) u97 97),(R (R Z2752 u119 119) u125 125),Z4091⟩,⟨Z935,Z2031,Z3087,(R Z4165 u124 124)⟩,⟨Z1190,Z2223,Z3906,Z1190⟩⟩,⟨⟨Z400,Z1502,(R (R Z2539 u81 81) u97 97),Z4029⟩,⟨Z723,Z1852,(R (R (R Z2880 u55 55) u64 64) u184 184),Z4114⟩,⟨(R u82 Z999 82),Z2057,Z3318,(R u82 Z999 82)⟩,⟨Z1235,Z2276,Z3926,Z1235⟩⟩,⟨⟨Z519,(R u63 Z1562 63),Z2630,Z4047⟩,⟨Z785,(R u34 Z1922 34),(R (R Z2938 u61 61) u185 185),Z4130⟩,⟨Z1053,(R u34 Z2122 34),Z3560,Z1053⟩,⟨(R u82 Z1325 82),Z2332,(R Z3946 u96 96),(R u82 Z1325 82)⟩⟩⟩,⟨⟨⟨(R u69 (R u65 Z232 65) 69),(R (R Z1392 u95 95) u123 123),(R u63 Z2388 63),(R Z3971 u79 79)⟩,⟨Z612,(R u98 Z1739 98),Z2700,(R Z4070 u96 96)⟩,⟨(R u18 (R u1 Z836 1) 18),(R (R Z2005 u111 111) u119 119),(R u63 Z3030 63),Z4153⟩,⟨(R (R Z1153 u55 55) u151 151),(R Z2191 u171 171),Z3855,(R (R Z1153 u55 55) u151 151)⟩⟩,⟨⟨Z310,(R (R Z1469 u61 61) u157 157),(R u128 Z2475 128),Z4011⟩,⟨(R (R Z667 u73 73) u79 79),(R u34 Z1813 34),Z2762,(R Z4099 u124 124)⟩,⟨Z950,Z2042,(R (R Z3096 u64 64) u188 188),Z950⟩,⟨Z1200,Z2236,Z3912,Z1200⟩⟩,⟨⟨Z404,Z1510,(R u34 (R u18 Z2561 18) 34),(R Z4033 u126 126)⟩,⟨(R Z747 u143 143),Z1880,(R u128 Z2896 128),Z4118⟩,⟨(R u82 Z1009 82),Z2064,Z3328,(R u82 Z1009 82)⟩,⟨Z1265,(R (R Z2300 u61 61) u173 173),Z3931,Z1265⟩⟩,⟨⟨Z529,(R u63 Z1569 63),(R (R Z2645 u119 119) u123 123),Z4051⟩,⟨Z789,(R u98 Z1942 98),(R (R Z2960 u123 123) u125 125),Z4134⟩,⟨Z1064,(R u98 Z2145 98),Z3633,Z1064⟩,⟨(R u82 Z1332 82),Z2341,Z3951,(R u82 Z1332 82)⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z104 1),Z1351,Z2359,Z3957⟩,⟨(R (R (R Z560 u67 67) u73 73) u79 79),(R (R Z1628 u64 64) u160 160),Z2654,Z4058⟩,⟨Z795,(R u98 Z1950 98),Z2971,(R Z4139 u124 124)⟩,⟨(R u18 Z1081 18),(R u98 Z2157 98),Z3661,(R u18 Z1081 18)⟩⟩,⟨⟨(R u69 Z244 69),Z1404,(R u63 Z2398 63),(R Z3977 u79 79)⟩,⟨Z618,Z1763,(R (R (R Z2726 u55 55) u61 61) u181 181),(R Z4076 u96 96)⟩,⟨(R u82 Z907 82),Z2011,Z3042,Z4158⟩,⟨(R (R Z1177 u95 95) u119 119),Z2200,Z3896,(R (R Z1177 u95 95) u119 119)⟩⟩,⟨⟨Z336,(R Z1494 u95 95),Z2499,Z4020⟩,⟨Z716,(R u98 Z1836 98),Z2795,Z4107⟩,⟨(R (R Z967 u67 67) u81 81),Z2047,(R u63 Z3242 63),(R (R Z967 u67 67) u81 81)⟩,⟨Z1215,Z2253,(R Z3917 u126 126),Z1215⟩⟩,⟨⟨Z498,Z1534,Z2594,Z4039⟩,⟨Z778,Z1892,Z2904,(R Z4123 u126 126)⟩,⟨Z1023,Z2096,Z3489,Z1023⟩,⟨(R (R Z1286 u73 73) u81 81),(R Z2324 u111 111),Z3937,(R (R Z1286 u73 73) u81 81)⟩⟩⟩,⟨⟨⟨(R (R Z190 u66 66) u67 67),(R Z1366 u155 155),Z2370,(R Z3963 u79 79)⟩,⟨Z594,(R u34 (R u1 Z1663 1) 34),Z2666,Z4062⟩,⟨Z816,(R (R Z1979 u55 55) u167 167),Z3001,Z4144⟩,⟨(R u82 Z1113 82),(R u98 Z2163 98),Z3765,(R u82 Z1113 82)⟩⟩,⟨⟨(R u69 Z282 69),Z1413,Z2435,Z3981⟩,⟨Z630,Z1780,(R (R Z2747 u119 119) u125 125),Z4081⟩,⟨(R u82 Z914 82),Z2020,Z3079,Z4162⟩,⟨Z1182,(R (R Z2219 u111 111) u123 123),Z3902,Z1182⟩⟩,⟨⟨Z386,(R (R Z1499 u95 95) u125 125),Z2525,Z4025⟩,⟨Z720,(R u98 Z1840 98),(R Z2805 u126 126),Z4111⟩,⟨(R u18 Z985 18),Z2054,(R u128 (R u127 Z3298 127) 128),(R u18 Z985 18)⟩,⟨(R Z1230 u96 96),Z2262,Z3923,(R Z1230 u96 96)⟩⟩,⟨⟨Z513,(R (R Z1552 u96 96) u126 126),(R (R Z2619 u55 55) u179 179),Z4044⟩,⟨Z782,(R Z1899 u97 97),(R (R Z2933 u61 61) u185 185),Z4127⟩,⟨(R Z1048 u5 5),(R (R Z2115 u73 73) u97 97),Z3498,(R Z1048 u5 5)⟩,⟨(R u82 Z1319 82),Z2329,Z3943,(R u82 Z1319 82)⟩⟩⟩,⟨⟨⟨(R u69 (R u65 Z226 65) 69),Z1381,(R Z2380 u126 126),(R Z3967 u79 79)⟩,⟨Z606,(R u34 (R Z1729 u2 2) 34),Z2696,(R Z4067 u96 96)⟩,⟨(R (R Z827 u79 79) u96 96),Z1985,(R u63 Z3024 63),(R Z4149 u124 124)⟩,⟨Z1126,Z2180,Z3800,Z1126⟩⟩,⟨⟨Z300,(R (R Z1442 u96 96) u124 124),(R (R Z2460 u64 64) u176 176),Z3997⟩,⟨(R u69 Z653 69),(R (R Z1796 u67 67) u97 97),Z2753,Z4093⟩,⟨Z937,Z2039,(R (R Z3092 u64 64) u188 188),(R Z4166 u126 126)⟩,⟨Z1191,Z2229,Z3907,Z1191⟩⟩,⟨⟨Z401,Z1503,(R u34 (R u18 Z2551 18) 34),Z4030⟩,⟨Z728,Z1866,(R (R (R Z2881 u55 55) u64 64) u184 184),Z4115⟩,⟨(R u82 Z1000 82),Z2059,Z3323,(R u82 Z1000 82)⟩,⟨Z1248,Z2283,Z3928,Z1248⟩⟩,⟨⟨Z522,(R u63 Z1563 63),Z2636,(R Z4048 u124 124)⟩,⟨Z786,(R u98 Z1932 98),Z2947,(R Z4131 u124 124)⟩,⟨(R u69 Z1057 69),(R u34 Z2128 34),Z3582,(R u69 Z1057 69)⟩,⟨(R u82 Z1328 82),Z2333,Z3947,(R u82 Z1328 82)⟩⟩⟩,⟨⟨⟨(R u69 (R u65 Z233 65) 69),(R (R Z1393 u95 95) u123 123),(R u63 Z2390 63),(R Z3972 u79 79)⟩,⟨Z613,(R u98 Z1742 98),Z2710,(R Z4072 u96 96)⟩,⟨(R u18 (R u1 Z838 1) 18),(R Z2006 u111 111),(R u63 Z3031 63),Z4154⟩,⟨(R (R Z1154 u55 55) u151 151),(R Z2193 u171 171),Z3856,(R (R Z1154 u55 55) u151 151)⟩⟩,⟨⟨Z318,(R (R Z1470 u61 61) u157 157),(R u128 Z2477 128),(R Z4013 u124 124)⟩,⟨Z701,(R u98 Z1826 98),Z2767,(R Z4101 u126 126)⟩,⟨Z952,Z2043,(R (R (R Z3198 u61 61) u64 64) u190 190),Z952⟩,⟨Z1202,Z2240,Z3913,Z1202⟩⟩,⟨⟨Z405,Z1513,(R u98 (R u82 Z2577 82) 98),Z4034⟩,⟨(R Z748 u143 143),Z1881,(R u128 Z2899 128),Z4119⟩,⟨(R u82 Z1010 82),Z2076,Z3427,(R u82 Z1010 82)⟩,⟨Z1268,(R (R Z2302 u61 61) u173 173),Z3933,Z1268⟩⟩,⟨⟨Z531,(R u63 Z1571 63),(R (R Z2646 u119 119) u123 123),Z4053⟩,⟨Z791,(R u98 Z1943 98),(R (R Z2961 u123 123) u125 125),Z4135⟩,⟨(R u69 Z1065 69),(R u98 Z2148 98),Z3637,(R u69 Z1065 69)⟩,⟨(R u82 Z1334 82),Z2343,Z3952,(R u82 Z1334 82)⟩⟩⟩⟩⟩
  have baseGood := init4 good
  have checked0 : Good4 f bank0 := spliceBase (depth:=6) (n:=217) (p:=prog0) (a:=delta0) baseGood baseGood ready0
  have checked1 : Good4 f bank1 := spliceBase (depth:=6) (n:=217) (p:=prog1) (a:=delta1) baseGood checked0 ready1
  have checked2 : Good4 f bank2 := spliceBase (depth:=6) (n:=217) (p:=prog2) (a:=delta2) baseGood checked1 ready2
  exact refute (finish_target 6 217 checked2 prog3 ready3)
