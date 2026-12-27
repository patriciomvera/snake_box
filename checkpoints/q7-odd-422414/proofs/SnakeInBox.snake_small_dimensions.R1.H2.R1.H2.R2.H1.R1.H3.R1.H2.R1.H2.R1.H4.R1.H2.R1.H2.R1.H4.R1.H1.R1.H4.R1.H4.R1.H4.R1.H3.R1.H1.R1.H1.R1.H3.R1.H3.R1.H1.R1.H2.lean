import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H1_R1_H4_R1_H4_R1_H4_R1_H3_R1_H1_R1_H1_R1_H3_R1_H3_R1_H1_R1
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
private def s2400370 : Store4 := (node (node (node (node (node (node (lf 155655) (lf 868453) (lf 155655) (lf 155655)) (lf 1417261) (lf 132506252353737) (lf 3490073)) (node (lf 87420906365067) (lf 7852171315) (lf 136903761928345) (lf 3318163)) (node (lf 100615985488007) (lf 35738222026797) (lf 131407277777123) (lf 123155503644696)) (node (lf 12953264273) (lf 7047028745) (lf 7852679219) (lf 12214681654))) (node (node (lf 1543626759) (lf 1360113478899384334) (lf 8929188018558074372242) (lf 3211559)) (node (lf 44533509398537) (lf 1396146674501730326) (lf 122059885199514) (lf 3285391)) (node (lf 14564139161) (lf 175926222979120) (lf 66528037642313) (lf 133051376877596)) (node (lf 434211) (lf 927853687049044106) (lf 16443662517) (lf 16643981370))) (node (node (lf 110511187370119) (lf 62126769446953) (lf 1540279456911474758) (lf 3391803)) (node (lf 14161207443) (lf 66524279136297) (lf 1827023) (lf 3219847)) (node (lf 33537051025429) (lf 11953940565911115726914) (lf 7315742795) (lf 1335354)) (node (lf 88859811084653856798556166) (lf 1504245711217672206) (lf 942187) (lf 14362894422))) (node (node (lf 13624500363) (lf 132503030800529) (lf 53332287348761) (lf 3211591)) (node (lf 47832446984211) (lf 136902151184565) (lf 106994141370980030466244642) (lf 126453501706256)) (node (lf 10671595673) (lf 127008023060679) (lf 1080995317645164718) (lf 16241680498)) (node (lf 7046832169) (lf 62128917192781) (lf 3195139) (lf 133054732320846)))) (node (node (node (node (lf 1335431) (lf 16242221170) (lf 1335431) (lf 1335431)) (lf 7315365933) (lf 8855446076609906966672) (lf 3408159)) (node (lf 113809185431687) (lf 7852171285) (lf 9150562459341049888920) (lf 3490145)) (node (lf 6715326495144419672198) (lf 11658617006051033448476) (lf 131407143526599) (lf 10201415704)) (node (lf 1008893188419813520) (lf 13490512009) (lf 134706483585203) (lf 12885426234))) (node (node (lf 11208302727) (lf 1071953480082866318) (lf 7852466261) (lf 3457327)) (node (lf 7674638247921714299016) (lf 100617327796375) (lf 1567303803253391388) (lf 3506545)) (node (lf 17044376608779) (lf 12953526449) (lf 132506789404841) (lf 10603675678)) (node (lf 1482915) (lf 14027432139) (lf 2039929) (lf 117660629778496))) (node (node (lf 1812062219) (lf 132503030849709) (lf 119311441748119) (lf 3440961)) (node (lf 29139004497941) (lf 66524816023593) (lf 14966972575) (lf 85771570872336)) (node (lf 14832345229) (lf 1679561) (lf 13429720636300764741676) (lf 13825064995)) (node (lf 127005338443943) (lf 8781650092566125297862) (lf 16443613373) (lf 868419))) (node (node (lf 918820095555379338) (lf 8855301943827497320592) (lf 136903762043093) (lf 3457359)) (node (lf 47832446984199) (lf 136901614182553) (lf 860261) (lf 136349106503696)) (node (lf 10671562897) (lf 127008023044231) (lf 1657386792527724592) (lf 105564793733166)) (node (lf 12416524455) (lf 62128917192721) (lf 3293443) (lf 126458199326806)))) (node (node (node (node (lf 1597579) (lf 133056342933606) (lf 1597579) (lf 1597579)) (lf 15906250925) (lf 12470512450370236071954) (lf 3522847)) (node (lf 113810124955787) (lf 16443154611) (lf 14832787659) (lf 3359079)) (node (lf 7896026205551489900678) (lf 12953559197) (lf 1071984270166999238) (lf 100066027552796)) (node (lf 319523) (lf 14564270217) (lf 134156727763122) (lf 14362001466))) (node (node (lf 11208417415) (lf 35737416622125) (lf 14564368595) (lf 3309875)) (node (lf 1812127763) (lf 101167352037526) (lf 1810589) (lf 3342709)) (node (lf 10404224881745549475850) (lf 680003) (lf 136905372803241) (lf 123155906297886)) (node (lf 1482925) (lf 14832771277) (lf 1693419988130136120) (lf 126456722931776))) (node (node (lf 9597722763) (lf 106114751783057) (lf 999917878962176198) (lf 3547567)) (node (lf 1237015) (lf 101717107974297) (lf 193520556802136) (lf 95667175669776)) (node (lf 17044242358287) (lf 1876181) (lf 15906480301) (lf 15033720928)) (node (lf 127005875364007) (lf 8781650092566125265038) (lf 16376496316) (lf 16241942642))) (node (node (lf 17043571204107) (lf 92487031319405306755432466) (lf 136903762043081) (lf 3277139)) (node (lf 100615985504407) (lf 4094124083) (lf 1941733) (lf 10939990040)) (node (lf 15100797073) (lf 8486466157489704943750) (lf 1085498367919587536) (lf 12214288438)) (node (lf 15637815465) (lf 123709085573321) (lf 3482023) (lf 136353804124246)))) (node (node (node (node (lf 1105927) (lf 16643981418) (lf 1105927) (lf 1105927)) (lf 26941189349415) (lf 16309215443) (lf 3260709)) (node (lf 113811198697607) (lf 1499191) (lf 999920077649821850) (lf 3539303)) (node (lf 10330573028832560988168) (lf 1581121) (lf 1071984270166769830) (lf 123155772080156)) (node (lf 1368227) (lf 12175328511995280900106) (lf 13724904574675183108148) (lf 15435874362))) (node (node (lf 1122313) (lf 62125695688721) (lf 16443449557) (lf 3473719)) (node (lf 5570453523) (lf 66524279136309) (lf 1843423) (lf 3449251)) (node (lf 10671579283) (lf 1728707) (lf 8855486620552901755048) (lf 133051511095326)) (node (lf 1368103) (lf 1695823) (lf 136905574121688) (lf 136352327729216))) (node (node (lf 11476787339) (lf 132504104607917) (lf 1777753) (lf 3260741)) (node (lf 47830836387863) (lf 136902151184567) (lf 15101305049) (lf 13087408144)) (node (lf 10671579287) (lf 56630687948871) (lf 16175194287) (lf 1335402)) (node (lf 8486322021408760414342) (lf 53331750412361) (lf 1958111) (lf 13825253454))) (node (node (lf 43433863553039) (lf 1089970077883973778) (lf 136903762026649) (lf 3473751)) (node (lf 118209782161559) (lf 3959775259) (lf 1612345848116297798) (lf 10201096216)) (node (lf 15100780697) (lf 4899528713) (lf 1085497268139327664) (lf 117659958689846)) (node (lf 96218878664843) (lf 132505178595473) (lf 3293449) (lf 131956428636256))))) (node (node (node (node (node (lf 9518817198302440800262) (lf 1876074) (lf 9518817198302440800262) (lf 9518817198302440800262)) (lf 4094009387) (lf 123709085524113) (lf 3522841)) (node (lf 96216999387275) (lf 4094107701) (lf 9150593986187843240136) (lf 3375457)) (node (lf 118208171532423) (lf 35738222026781) (lf 128108608643239) (lf 10201374744)) (node (lf 15100747921) (lf 14027399367) (lf 7718199347) (lf 131953610063926))) (node (node (lf 2617368583) (lf 1360112928808026126) (lf 1744981) (lf 3309863)) (node (lf 10035389090457605750796) (lf 1396146124410372118) (lf 1810525) (lf 3375473)) (node (lf 7969822186296669536392) (lf 106115557171377) (lf 108807456308923179341512744) (lf 136349911810076)) (node (lf 10773348927599370633250) (lf 6241787981) (lf 16712114389) (lf 12885450816))) (node (node (lf 110512261177481) (lf 62126769446929) (lf 1540279456911474710) (lf 3277117)) (node (lf 12013756563) (lf 66524279136281) (lf 1826975) (lf 3416479)) (node (lf 51131384569883) (lf 1646787) (lf 7181459531) (lf 12885426211)) (node (lf 88859811120682653817520134) (lf 131405666967755) (lf 942139) (lf 15033983072))) (node (node (lf 7453250302387237781643) (lf 132504104607889) (lf 66526426882073) (lf 3342667)) (node (lf 30238650327047) (lf 136901614280857) (lf 1035953273856082082) (lf 9664544784)) (node (lf 10671595665) (lf 127008023109831) (lf 1974385) (lf 16643981347)) (node (lf 3825541129) (lf 53331750395921) (lf 3227907) (lf 136353267253326)))) (node (node (node (node (lf 1597575) (lf 16644874360) (lf 1597575) (lf 1597575)) (lf 11879686315) (lf 8855446076609906933904) (lf 3440927)) (node (lf 96217938927759) (lf 12416622771) (lf 9150593986187843141784) (lf 3514795)) (node (lf 7895918115861830975622) (lf 12953559221) (lf 131407143526567) (lf 131951596797976)) (node (lf 1008911880251736216) (lf 14564335817) (lf 133605898215603) (lf 548922))) (node (node (lf 10134610055) (lf 1071953480082833550) (lf 7852499029) (lf 3506479)) (node (lf 1204243) (lf 101167352135846) (lf 1843421) (lf 3539313)) (node (lf 32437673631771) (lf 106115490054320) (lf 136904835915977) (lf 105563719991326)) (node (lf 1417385) (lf 14832738507) (lf 66527500640313) (lf 123158187999296))) (node (node (lf 2885804043) (lf 106114751783081) (lf 122610110881943) (lf 3473729)) (node (lf 46731190542357) (lf 66524816023577) (lf 1843297) (lf 86871082516496)) (node (lf 14832607389) (lf 1745097) (lf 16175177933) (lf 13825761358)) (node (lf 100616656707719) (lf 8191291231262545068174) (lf 16443482301) (lf 1597546))) (node (node (lf 918828891648401546) (lf 8855301943827497287824) (lf 119311441764505) (lf 3490127)) (node (lf 100615582834835) (lf 7084382990303170461848) (lf 958565) (lf 85772107743256)) (node (lf 12953313433) (lf 7896134315035445444742) (lf 1657386792259289136) (lf 123156980039726)) (node (lf 11342766217) (lf 123709085573325) (lf 3326211) (lf 14362165334)))) (node (node (node (node (lf 1335443) (lf 136354877866086) (lf 1335443) (lf 1335443)) (lf 15906349229) (lf 14430150867) (lf 3178789)) (node (lf 113811198697611) (lf 12685090997) (lf 14832787611) (lf 3424615)) (node (lf 7896026205551422750854) (lf 12685058205) (lf 1071984270166999206) (lf 10469457948)) (node (lf 352291) (lf 8560262142083443769480) (lf 133605831098546) (lf 15033172026))) (node (node (lf 13355901063) (lf 35737416622121) (lf 14832804051) (lf 3326259)) (node (lf 5570224147) (lf 100617260679318) (lf 15101305045) (lf 3252619)) (node (lf 10671595675) (lf 811075) (lf 132506789159081) (lf 126454441230366)) (node (lf 1876141) (lf 15906513101) (lf 1693419987324829752) (lf 12885770304))) (node (node (lf 10403029131) (lf 132504104607919) (lf 999917878962176150) (lf 3178821)) (node (lf 17044108140563) (lf 136901614297269) (lf 193520556802128) (lf 100065222246416)) (node (lf 157232243359766) (lf 1026937276964864194) (lf 1080994217999302828) (lf 1876131)) (node (lf 127005338427527) (lf 8781650092016033906830) (lf 16376365244) (lf 16644595832))) (node (node (lf 17043571204103) (lf 133602945179827) (lf 119311441666201) (lf 3342675)) (node (lf 118208171548823) (lf 4094124075) (lf 2007269) (lf 100065759117336)) (node (lf 15101075615) (lf 1646665) (lf 1085498367919587504) (lf 105565330604086)) (node (lf 15637881001) (lf 132505178595529) (lf 3514795) (lf 15369764960)))) (node (node (node (node (lf 1006706695) (lf 133057014022256) (lf 1006706695) (lf 1006706695)) (lf 26941189316623) (lf 14430134419) (lf 3309861)) (node (lf 113811198828687) (lf 31339772698647) (lf 122060556353690) (lf 3211625)) (node (lf 10330573028832560971784) (lf 35738222010417) (lf 1071983720075411622) (lf 126454307012636)) (node (lf 1400995) (lf 13893214411) (lf 16712114419) (lf 868410))) (node (node (lf 9740205152083120300038) (lf 35737416605713) (lf 16443482325) (lf 3506487)) (node (lf 12013707411) (lf 35737953558569) (lf 15101321431) (lf 3506553)) (node (lf 10671579275) (lf 1859779) (lf 9150634525732254580904) (lf 136350046027806)) (node (lf 30239724216359) (lf 1504246261309063238) (lf 136905574121656) (lf 13825065027))) (node (node (lf 13624270987) (lf 132503030833297) (lf 53332287348821) (lf 3293509)) (node (lf 47832447000599) (lf 101717107875993) (lf 15101305041) (lf 113259361976336)) (node (lf 10671546511) (lf 98531217785703672605851654) (lf 16040911055) (lf 16107044899)) (node (lf 3288670247) (lf 62128917192783) (lf 1949918) (lf 126457662455886))) (node (node (lf 25840603750411) (lf 1482805) (lf 136904298930377) (lf 3490135)) (node (lf 100615985488019) (lf 11584825526706189451290) (lf 1612345848116297766) (lf 13087473688)) (node (lf 12953297041) (lf 7047094345) (lf 1990771) (lf 123157516910646)) (node (lf 95669055742114) (lf 132506252353741) (lf 3457297) (lf 133055940280416))))) (node (node (node (node (node (lf 1138823) (lf 16108003440) (lf 1138823) (lf 1138823)) (lf 4094042157) (lf 132505178546321) (lf 3244315)) (node (lf 113809185431691) (lf 7852204085) (lf 8265118743802991411352) (lf 3440993)) (node (lf 118209782210711) (lf 35738221977629) (lf 131407277777095) (lf 15369175064)) (node (lf 15101075609) (lf 14564270279) (lf 134706483716307) (lf 133053121708086))) (node (node (lf 4764852231) (lf 792729753094504590) (lf 6241820755) (lf 3326247)) (node (lf 10035389090457605750792) (lf 101717107957927) (lf 53332555767837) (lf 3457393)) (node (lf 1269787) (lf 12953559225) (lf 136905372803303) (lf 10603487262)) (node (lf 1384611) (lf 7315529805) (lf 16712114357) (lf 13087801408))) (node (node (lf 756688309946753158) (lf 106114751783085) (lf 1540279456911376406) (lf 3350935)) (node (lf 14161240211) (lf 35737953542169) (lf 14967038159) (lf 3383707)) (node (lf 51131384569877) (lf 1679555) (lf 7181262891) (lf 12886237248)) (node (lf 100617059377319) (lf 114912858300559) (lf 876603) (lf 1876163))) (node (node (lf 95117487743115) (lf 7084346957107568115856) (lf 66526963769417) (lf 3359055)) (node (lf 47830836371463) (lf 136902151184553) (lf 1089996469384528034) (lf 131951059927056)) (node (lf 12953313437) (lf 118211393151111) (lf 1657386792527921232) (lf 16644333688)) (node (lf 7046897705) (lf 62128917192777) (lf 3260675) (lf 123159664394326)))) (node (node (node (node (lf 1204363) (lf 15435907174) (lf 1204363) (lf 1204363)) (lf 15906218155) (lf 1728595) (lf 3473695)) (node (lf 113811198713999) (lf 12685058227) (lf 9150593986187708924056) (lf 3539297)) (node (lf 7896026205551489900690) (lf 106115557073053) (lf 127008828350631) (lf 136349643374616)) (node (lf 1008911880251736208) (lf 15638077641) (lf 134156727894226) (lf 1597498))) (node (node (lf 11208351879) (lf 1071952929991475342) (lf 6241820693) (lf 3522863)) (node (lf 1812111379) (lf 101167352135830) (lf 1810645) (lf 3277173)) (node (lf 32437673615379) (lf 581699) (lf 136904835915945) (lf 113260301500446)) (node (lf 1482921) (lf 15906480331) (lf 1693419988130267224) (lf 12885729344))) (node (node (lf 5033287691) (lf 97318524493969) (lf 119311441649815) (lf 3506497)) (node (lf 954862087250813074) (lf 94300641405253634983526424) (lf 53332555800657) (lf 9663963152)) (node (lf 8117414155484147122316) (lf 1876169) (lf 16175177901) (lf 14362001443)) (node (lf 127005875314855) (lf 8781587041621250719886) (lf 15906611389) (lf 16107724912))) (node (node (lf 918828892453732493) (lf 8855301943827363070096) (lf 136904298930391) (lf 3539279)) (node (lf 118207768879251) (lf 9150449853405433594024) (lf 1876195) (lf 86871619387416)) (node (lf 15100797081) (lf 8486430125394151096454) (lf 132507057856689) (lf 11677810734)) (node (lf 15637749927) (lf 132505178595533) (lf 3350935) (lf 131955757547606)))) (node (node (node (node (lf 1597587) (lf 16107044970) (lf 1597587) (lf 1597587)) (lf 8707709976289488486540) (lf 133605092925651) (lf 3195173)) (node (lf 96217938911367) (lf 16443187381) (lf 14161633435) (lf 3457383)) (node (lf 1253401) (lf 12684992669) (lf 8781695141208057757862) (lf 113260167282716)) (node (lf 417827) (lf 1663051) (lf 2007157) (lf 827450))) (node (node (lf 13356032135) (lf 35737416622097) (lf 16443416787) (lf 3359031)) (node (lf 3422773267) (lf 1515577) (lf 15101305037) (lf 3375481)) (node (lf 10537361555) (lf 1630403) (lf 136904835670185) (lf 10604068894)) (node (lf 1876149) (lf 15906611405) (lf 136905641238745) (lf 131954281152576))) (node (node (lf 13624254603) (lf 132503030849681) (lf 999917878962077846) (lf 3195205)) (node (lf 17044108140551) (lf 106115288719529) (lf 193520556769360) (lf 9664151568)) (node (lf 157232243359758) (lf 1630279) (lf 16175194343) (lf 15436374118)) (node (lf 127005875298439) (lf 1712209) (lf 15839494332) (lf 117661569302606))) (node (node (lf 25840603766799) (lf 133602945163411) (lf 136904298930389) (lf 3359063)) (node (lf 100615582834823) (lf 4094124059) (lf 1892455) (lf 10201022488)) (node (lf 10537345169) (lf 5436416071) (lf 1085498367919390896) (lf 12214362166)) (node (lf 8560118009301034123400) (lf 114912858284177) (lf 3547567) (lf 126458870415456)))) (node (node (node (node (lf 2617319431) (lf 136355548954736) (lf 2617319431) (lf 2617319431)) (lf 1360113478899417126) (lf 133605092909203) (lf 3326245)) (node (lf 7600770206283894702214) (lf 1396146674501828646) (lf 122060556288154) (lf 3309929)) (node (lf 10268893321) (lf 175926223011896) (lf 1908841) (lf 10469851164)) (node (lf 1466531) (lf 13758980235) (lf 136905641320661) (lf 16107044922))) (node (node (lf 84122371432583) (lf 62126769446957) (lf 1761367) (lf 3522871)) (node (lf 10403111059) (lf 35737953558553) (lf 15101321423) (lf 3539321)) (node (lf 711654513434574986) (lf 696393) (lf 9150666052578913616040) (lf 12214255651)) (node (lf 56628540203047) (lf 1504246261309063182) (lf 136905573990584) (lf 13826023502))) (node (node (lf 11476885643) (lf 106114751733905) (lf 53332287348809) (lf 3342661)) (node (lf 30238650327059) (lf 136901614297257) (lf 1013431976714764496) (lf 123154966773776)) (node (lf 14966579343) (lf 127007486189767) (lf 16040911023) (lf 16107462768)) (node (lf 3825541159) (lf 53331750412305) (lf 3162371) (lf 13825294414))) (node (node (lf 25840603750407) (lf 3825639475) (lf 123709622395033) (lf 3539287)) (node (lf 118208171532435) (lf 1548349) (lf 1612345848116068390) (lf 113259898847256)) (node (lf 15100780689) (lf 5436416009) (lf 7852679267) (lf 12214640694)) (node (lf 94569476931722) (lf 123709085556881) (lf 3522833) (lf 136354475212896))))) (node (node (node (node (node (lf 1204359) (lf 16241279077) (lf 1204359) (lf 1204359)) (lf 4094009357) (lf 8265082710607389065360) (lf 3359007)) (node (lf 96216999387271) (lf 7852236853) (lf 9150593986187843240088) (lf 3473761)) (node (lf 118209782145159) (lf 35738221912093) (lf 131407277777063) (lf 126454038577176)) (node (lf 15101075601) (lf 15638012103) (lf 134706483716275) (lf 136351656640566))) (node (node (lf 2617434119) (lf 1071953480082866342) (lf 7852433491) (lf 3359023)) (node (lf 14026940557) (lf 101717107957911) (lf 53332555702301) (lf 3482023)) (node (lf 17044376608787) (lf 12953559217) (lf 132506789404873) (lf 100066161770526)) (node (lf 1417379) (lf 6241755149) (lf 9150688575524852891828) (lf 113262583201856))) (node (node (lf 1138699) (lf 97318524526737) (lf 1540278906820018198) (lf 3375425)) (node (lf 14161436819) (lf 66524816023605) (lf 14967038111) (lf 83572547584016)) (node (lf 12684861595) (lf 1745091) (lf 1941613) (lf 1597603)) (node (lf 96218610196615) (lf 131405532684431) (lf 16443613405) (lf 15436636262))) (node (node (lf 95118293049483) (lf 8855234388183685070992) (lf 66526963769369) (lf 3440975)) (node (lf 47832447049751) (lf 136902151184537) (lf 827491) (lf 133050571571216)) (node (lf 15100797085) (lf 127007486173319) (lf 1657386792527921200) (lf 11677417518)) (node (lf 11879653543) (lf 53331750363153) (lf 3285391) (lf 15369683030)))) (node (node (node (node (lf 1335435) (lf 131956831289446) (lf 1335435) (lf 1335435)) (lf 12685025453) (lf 47834460741651) (lf 3490079)) (node (lf 96217938911371) (lf 12148170901) (lf 14967087315) (lf 3342691)) (node (lf 7896026202252887867526) (lf 12953559213) (lf 131407143297191) (lf 86871887822876)) (node (lf 1008911880117485712) (lf 15638143177) (lf 134156727894194) (lf 13825065018))) (node (node (lf 13355835527) (lf 1450033) (lf 7852433429) (lf 3277107)) (node (lf 3422724115) (lf 828762948696850582) (lf 1810637) (lf 3309941)) (node (lf 32437673615371) (lf 614467) (lf 136905372803273) (lf 117658348077086)) (node (lf 1876137) (lf 13758980237) (lf 1693419988130267192) (lf 15369502784))) (node (node (lf 2885902347) (lf 132503030849705) (lf 118211661586583) (lf 3522881)) (node (lf 954862087519248530) (lf 106115288719541) (lf 1585320401323098192) (lf 10939924496)) (node (lf 1302559) (lf 1745101) (lf 132507057627309) (lf 14362632278)) (node (lf 100617059360903) (lf 8781650092566125297806) (lf 16376496348) (lf 16241279043))) (node (node (lf 1171471) (lf 1466419) (lf 123709622509721) (lf 3162451)) (node (lf 87421443301511) (lf 9150449853405299277976) (lf 1908965) (lf 10200834072)) (node (lf 12953313425) (lf 8486466154191170060422) (lf 132507057660081) (lf 131953073193006)) (node (lf 12416589993) (lf 114912858316945) (lf 3449251) (lf 133055269191766)))) (node (node (node (node (lf 873787397950750854) (lf 16241279082) (lf 873787397950750854) (lf 873787397950750854)) (lf 1433647) (lf 16309199059) (lf 3227941)) (node (lf 113810124955783) (lf 16443220149) (lf 122060556353738) (lf 3506535)) (node (lf 10330573028832560988180) (lf 864795044384964764) (lf 1044962122311188646) (lf 117658213859356)) (node (lf 811043) (lf 58829174300683) (lf 66528305913909) (lf 1876026))) (node (node (lf 7305658333200028598407) (lf 62126769446959) (lf 14832836821) (lf 3424567)) (node (lf 5570256915) (lf 35737953558581) (lf 14832738461) (lf 3424633)) (node (lf 10537361547) (lf 1663171) (lf 9150666052579048063144) (lf 131951999451166)) (node (lf 1026919682631073954) (lf 14832738445) (lf 136905641238713) (lf 133053792796736))) (node (node (lf 10403045515) (lf 106114751766673) (lf 999917328870719638) (lf 3227973)) (node (lf 30238650343447) (lf 106115288719513) (lf 15101321433) (lf 105562780467216)) (node (lf 157232243326990) (lf 47834058006599) (lf 16175194319) (lf 868387)) (node (lf 8486285992611741450374) (lf 53331750412365) (lf 134156258083004) (lf 123159127523406))) (node (node (lf 43432789811215) (lf 819754100241744018) (lf 123709622493337) (lf 3424599)) (node (lf 118207768879239) (lf 3959840795) (lf 57731273252903) (lf 105563317338136)) (node (lf 12953297049) (lf 7047028807) (lf 1085498367650955440) (lf 113261912113206)) (node (lf 58827831894059) (lf 132506252353743) (lf 3383707) (lf 15033253984)))) (node (node (node (node (lf 4764803079) (lf 136355683172466) (lf 4764803079) (lf 4764803079)) (lf 1360113478899417102) (lf 16309182611) (lf 3162407)) (node (lf 7600842263877932630150) (lf 1396146674501828630) (lf 120960373571738) (lf 3244397)) (node (lf 14563877015) (lf 175926223011888) (lf 66528037642343) (lf 131951865233436)) (node (lf 1859747) (lf 13893197963) (lf 16443662549) (lf 16241279034))) (node (node (lf 92919001325703) (lf 35737416572945) (lf 48934106488855) (lf 3211577)) (node (lf 12013723795) (lf 66524816023607) (lf 1827031) (lf 3187075)) (node (lf 1286173) (lf 696397) (lf 7315742819) (lf 475171)) (node (lf 88858040197222780681601030) (lf 1504246261309030414) (lf 136904768684216) (lf 14362001475))) (node (node (lf 13624369291) (lf 132504104607913) (lf 66526963769431) (lf 3162439)) (node (lf 47830836371475) (lf 136901614297241) (lf 1859683) (lf 15369109520)) (node (lf 999886538786652302) (lf 113812943986823) (lf 16040714415) (lf 16241279011)) (node (lf 3288670217) (lf 62127843434513) (lf 3187075) (lf 131955220676686))) (node (node (lf 43433863667727) (lf 4094074931) (lf 136904298930329) (lf 3244381)) (node (lf 118209782145171) (lf 35738222026805) (lf 1612345298024710182) (lf 117657945423896)) (node (lf 15101075613) (lf 5973286921) (lf 7852679251) (lf 126456051843126)) (node (lf 95668988559498) (lf 132505178579089) (lf 3424537) (lf 15436914790))))))
set_option maxRecDepth 65536 in
private def prog0 : Prog := (q (q (q (q (q (q (q (q (q (q (w 0x1daa410c41908a1 0x1da23b5c6dd0472 0x1b5a3b4c2390486 0x1b463b486d1046e) (w 0x1da6196833309f1 0x208e0c8819709f5 0xf3a412c38b06a5 0x15aa413c3d30706)) (q (w 0x1b1434848298da2 0x181e36286068d23 0x1b14323482b8c8e 0x1fe4233870a905b) (w 0x17d4327482f903a 0xc842f9864c9063 0x1ae435b48338c1e 0xd4a41bc649106b))) (q (q (w 0x1b14313483988e6 0x1adc35c86849077 0x16c441fc4d5107b 0x210e28f85ac9083) (w 0x55c422c6070d05 0x1ad2424c4d5108f 0x1adc2d8484b8d8a 0x211426a46b78bde)) (q (w 0x213e34886b4909b 0x68c32d86810c35 0x17c434a48518682 0x214e42681528d2b) (w 0x18d2313c82d0c4d 0x7b429e482d9096 0x215620c84969097 0xfbe1f783f506a5)))) (q (q (q (w 0x135242bc2750559 0x17d430848598d06 0x185c359869e8c23 0xc822a4c1a30a92) (w 0x1a9c3064617846e 0x344156469f8c52 0x21760dc82b290b7 0x20a242fc3e909a9)) (q (w 0x16ac2b548298a3e 0x1a0c351832109aa 0x4140af46a38c8e 0x218e15f829c90c3) (w 0x21961c1838b08a9 0x9da34fc69f02a9 0x18a411048678516 0x55c30688698be2))) (q (q (w 0x21b60e8851290d7 0x55a437c59b0b21 0x16e2438c31f1056 0x1d3c00b48738a5e) (w 0x1a2c34447c18f82 0x19a243bc64d10eb 0x1a2c33548798d4e 0x17be2f786368cd7)) (q (w 0x190231bc84509a5 0x1d1400b46418d86 0x1f0c00b46c38f4a 0x1d0400b47458ea2) (w 0x12cc1a947418f1a 0xe6c24e44b5896a 0x11ac41c4751895e 0x20e60e8822688d7))))) (q (q (q (q (w 0x18a243dc877063d 0x21a432546298be2 0x13cc18b85d090d3 0x21f60d981b509e2) (w 0x4f243fc3eb06a5 0x5a440c011002a 0xce424b47538ea6 0x1b1431a4883866e)) (q (w 0x221e41b85b0910b 0x173a444c8850c8d 0x19da445c4f109e6 0x223630586778d72) (w 0x1b1433a488f888a 0x182a448c6b50ceb 0x17d435548938bde 0x18b2327c64f0ad6))) (q (q (w 0x19dc33345f58bea 0x199e0e882b28c5b 0x1e1a44ac4af06a5 0x225e3bd877908be) (w 0x183a44cc6750d05 0xafc3fe45f38be6 0x1852307c77b0f56 0x18fe0d1863f0d82)) (q (w 0x18ba44dc09b0451 0x179e30c82710bce 0x1d3e3f3874f036d 0x17423f3c6530681) (w 0x187244ec4f109e6 0xefa2f6c1a30bda 0x166c2de461d8cca 0x13b4279858e913f)))) (q (q (q (w 0x228e20d84529143 0x22960cc819d0565 0x229e19a833908ad 0x187634185f70c39) (w 0xcaa454c55f0bb5 0x16ac27e48ab84a6 0x22b62cd858e8b57 0x1992457c4bd0bb5)) (q (w 0x1b1634186658d8a 0x16e2458c55d0bb5 0x21e430648b38b36 0x22de2a58574916b) (w 0xdba457c55f115d 0x223c0ab436f866a 0x22ee1cf84969173 0x22f60e8855d0a31))) (q (q (w 0x1c6a45fc1d10459 0x1e7a460c7990606 0x146a390c7210606 0x13f2461c3350676) (w 0x20cc0ab48c58a3e 0xb3631f82cc9067 0x18fe45388a5002d 0x1d2e3de874b002d)) (q (w 0x1632452c28f019d 0x75a463c4ed09e6 0xe3429d41d78332 0x1c6a464c5750ae6) (w 0x1c6e3cc87330256 0x232e27784f30b75 0x23361c5838f0aed 0xf42467c5f10d49)))))) (q (q (q (q (q (w 0x8d419048d186ce 0x6ac0d882ec91a7 0x235e1ea83d091ab 0x177246cc6470639) (w 0xc30988db8d7e 0x189c18f48dd8346 0x17740014627843e 0xe0c1b745dd8bbe)) (q (w 0x17dc31a829e8bbf 0x18d601983d08bef 0x20b6150882d0b65 0x177e1e985df079d) (w 0xc7246fc20b03f9 0xafc38648e185fa 0x18425048e3857a 0x239e1f9835291cb))) (q (q (w 0x13fa474c2c30b61 0xe3420348eb837a 0xc82476c5730aea 0x8e42b548ef857e) (w 0x17c432548f187d2 0x23ce19085f18d4a 0x23d62ca82fd0ba5 0x225247bc2bf0e55)) (q (w 0x23e624b8895895a 0x222618e8889053d 0x173a47dc2910ba5 0x8a247ec5d5052e) (w 0xfcc1e848ff83ce 0x15be2b785529203 0x15c2481c5470ba9 0xce425049058a4e)))) (q (q (q (w 0x1afc3374907866e 0x1372484c6530cdf 0x14742d9490b87ee 0x243e2bb87b4921b) (w 0x1dbe3b782350dc9 0x1dba488c217046e 0x1064250476f8da2 0x1a4e35c86929227)) (q (w 0x24562ad836307a5 0xf2a48bc43706a5 0x126a48cc02d006a 0xe441a943ab8756) (w 0xd9422b43918872 0xd4c21b849a9237 0x247e23d8352923b 0x16c2490c1ab05dd))) (q (q (w 0x6ac134492388c6 0x7bc175426984d6 0x16f40f9853884d7 0xfc443f49258b72) (w 0x21fe314821e87e3 0xacc15681e903ad 0x1bec3788016924f 0x1bee2f7829e8de3)) (q (w 0xd0400188db0ca5 0x236e2c887e08ca7 0x5a494c55d09c5 0x10041a941a5834a) (w 0x24ae26f858e8803 0xd4a271c4ed09c5 0xdaa021c1af0086 0x21ec268492d870a))))) (q (q (q (q (w 0x1aa634586a890f7 0x1632497c41908a5 0x10ee20b849b0876 0x174a498c46109a1) (w 0x7cc2de49338956 0xe1422949358b72 0x179c0d1493788ae 0x24e614085810bcf)) (q (w 0x24ee0a9888d0885 0x54c49ec84509a1 0x24fe24b81250946 0x4f21d5c3ab0941) (w 0x3640a949418186 0xe341c185189287 0x125c02f83a0928b 0x224c0ab49478936))) (q (q (w 0x16242d34949853e 0x221c18e45a78522 0x17642928576910f 0x253644c84d49297) (w 0x11dc1a9494f888a 0x14742bb447788fa 0xb2c19085b3045e 0x11d623a891e92a3)) (q (w 0x5521fdc3fb0801 0x1dc1ee8401909a 0x254e0958152923f 0x147c233883f0b65) (w 0x13141b18456907f 0x157c47f822c92ab 0x17c02b83ce91ff 0x1a26354868892af)))) (q (q (q (w 0x1aa626a86c50775 0xa7a45ac8b502ad 0x224c14f495984de 0x55a4adc1531127) (w 0x54a4aec443111a 0x257e073888f911e 0x25860e685290a25 0x75a4b1c3d909a9)) (q (w 0xb6c158496583ce 0x19741a049678396 0x13424b4c3d70cbb 0x39c0ab496b8946) (w 0x19ee345867a92db 0x1aa24b7c16d021d 0x194431e497187b6 0x114401984528c7b))) (q (q (w 0x25d625a85d292e7 0x5524bbc3db09a5 0x11642684979908a 0x25f61ed856892f7) (w 0xaac156803103ad 0x1a9c34384d492ff 0x54a352c5650d4a 0x105c1a9498181ce)) (q (w 0x196c34086ae9307 0x13e24c2c3410b32 0x19dc22149878a3e 0xb5415549898d0a) (w 0x195e32b83409317 0x146a4c6c3670a35 0x16e2425c5111096 0x166c2e7498f8a4a))))))) (q (q (q (q (q (q (w 0x14e24c9c8951323 0x3e4246499583da 0xd024cbc45108ae 0x5b4244465b8cb6) (w 0x266641e85ac8913 0x266e1de86c509a5 0x5524cec4d70b79 0x19a633486a70c1a)) (q (w 0xd024cfc077077e 0x1352484c4111212 0x128c26949a18c3a 0x269606c894e9347) (w 0x173a4d3c0e7053d 0xb2c41f49a9895a 0x16cc41b831c9357 0x26be25985ce935b))) (q (q (w 0x242a25ac4b50b9d 0xb2c44344bd897a 0x26c603b81549217 0x26ce15680310555) (w 0x138a05dc0bb1149 0x67413c44e3833e 0x13960cf84e484f3 0xdaa1b8c33506e1)) (q (w 0x66c0fd436b866a 0x7f60cd81fc83f7 0x762210c3390841 0xcd41b641d98332) (w 0x9de0ce827686db 0x154a0ffc19b03fd 0xcdc1d0455389e2 0x14de27785368743)))) (q (q (q (w 0x14f229cc4ef0a71 0x13bc29d453d89de 0x1d4626087508a77 0x244a433c19d10cd) (w 0xc643b748a5897e 0xe4627983908edf 0x24a246fc19b11bd 0xcd44964913833e)) (q (w 0x169e27985a69253 0x1662291c4e90a45 0xcbc1cc459989d6 0x9c60ca8270865f) (w 0x10420dfc191037d 0x6440e143998662 0x7060c881c08387 0x13821adc32d06b5))) (q (q (w 0x130445d4197832e 0x1386262891a8823 0x259a2b7c4f10add 0x13ac49c48bb81ea) (w 0x17a62f480029237 0xa2f5c5eb0005 0x178c00145e18bc2 0xe2f280028bc7)) (q (w 0x68a2f2c6130345 0x18640d146138c2a 0x68e30d81a28c2b 0xd0230cc6550681) (w 0x1ae42ff43418cb2 0x17ee35385fa8bff 0x17f2300c68b0c01 0x194430145fd8ca2))))) (q (q (q (q (w 0x186e35f865e8c07 0x178230fc6bf0c3d 0x1b0430945e18d82 0x186636086188c27) (w 0x195a2f1c6b30bc5 0x1a8400146518d66 0x185635086148007 0x17e21a0c6a10681)) (q (w 0x1a042f445f98d02 0x1956340865a8bd3 0x18ca312c6450c49 0x19142f546338c8a) (w 0x6660cc80168bd7 0x5a0d4c1a9002d 0x66c00b419f833e 0x6760ce80168337))) (q (q (w 0x5a0d3c1a7002d 0x1d8400b46458eaa 0x19663ae80168caf 0x5a32dc765002d) (w 0x1b3c00b465f8eb2 0x2600481b6802f 0x6da007c00f036d 0x1d1c0db40138026)) (q (w 0x139c1998196836f 0xcce3e28752832f 0x1392271c33b09c5 0x13b448944e589da) (w 0x169e21a85a68d03 0x6da0cfc33b033d 0xecc2b741b78f8a 0x19163e386448adf)))) (q (q (q (w 0x196232bc7d10cad 0x1f4c32d46598f9a 0x197e3e5865e8cb7 0x246a00bc6d9002d) (w 0xa9c433468b832a 0x1a9e2cf858c8d43 0x1ace00780090339 0x249a35cc3030639)) (q (w 0x18c235fc0070182 0xe7424e46318bd2 0x16c444884428d83 0x1db42e287668d9f) (w 0x1d1e31e829e8db3 0x10d62c784350b25 0x176a3a9c6690781 0x156c2ed47558aaa))) (q (q (w 0x174c10985528eb3 0x17aa3b0c9af0ebb 0x1d960ab80e501be 0x15a22cec59d131d) (w 0x20dc2d94767919e 0x19a41de476d8642 0x1f16137892a8cd3 0x1f1e13a80fb0559)) (q (w 0xaaa3e6c5030555 0x103424d47d183ce 0x20de4a18443024a 0x115a489c0d91275) (w 0x36c367491b86d2 0x249e06d84428d9f 0x6622b2c5470ac9 0xb0c367492b805a)))))) (q (q (q (q (q (w 0x118c06c895c8d9f 0xc7447a85b0925b 0x20c44b3c6b51273 0x148a4d7c67d0cea) (w 0x1ada4dac6130d36 0x191c4a846b788c6 0x25463058607106a 0x168c3aec75d0b9d)) (q (w 0x26e6092849c936f 0x168c2e749bb872a 0x193e3278320937b 0x135235fc0c70d7d) (w 0x11024dfc64d10ea 0x3cc22948999132 0x83c2ea49c1898e 0xe342b949c38aea))) (q (q (w 0x98c2bb49c58aea 0x16cc1428598938f 0x167c20a858c850b 0xa1614285ac9393) (w 0xac24e5c5a10b1d 0x842f549cd839a 0x861df83bb009a 0x110422280b30731)) (q (w 0xe640108672939f 0x2ce22084450166 0x12a6328867f0951 0xefc1dd804d065d) (w 0xcbe1ed84d4809b 0x1342328c1071235 0x177233fc31d10ee 0x84331491b808e)))) (q (q (q (w 0x2ec0914021809a 0x198e4a68442809b 0x253628d83870a25 0x21ea4c4c98909a1) (w 0x14744e349d18606 0x274e31b8152938f 0x25624eac4bf0bb5 0xd6422049598c7a)) (q (w 0x2766206844093af 0xc724edc3a10939 0xb6419548f591ea 0x277e2a585ce93bb) (w 0xacc158828b04f1 0x278e297835293c3 0x11a6238846906a5 0x2796240847906a5))) (q (q (w 0x209621b83b11049 0x16ea4f3c1350935 0x252a4f4c5a505a6 0xc542ea49eb87aa) (w 0x27be16e85be93db 0x174a4f8c41f0b25 0xeb424b49f38426 0x12bc4c849f5876a)) (q (w 0x12fc4fa846893ef 0xec41a949f98832 0x26e625189b893f7 0x11a623489f913ed) (w 0x130c4fbc50b0bb5 0x27f62a685d093f3 0x22541a9854b1321 0x7c429c49ff882e))))) (q (q (q (q (w 0x156c1b185109403 0x14c429281d69407 0x249e2308926940b 0xd4a4dbc9b706a5) (w 0x1d924dec895137a 0x15a23b2c1550252 0x20f42684a078d12 0x8f412085ec907b)) (q (w 0x282620c858c8483 0x126a505c4b10ba5 0x3fc2294a0d8186 0xfb4473441d883a) (w 0xd241a7848287db 0x283e146827691cf 0x1aba508c5570bb5 0x117c26a4a138caa))) (q (q (w 0x235e1aa88d6942b 0x7544c64a1780de 0x279e20f89e6931b 0x28660ea83670a31) (w 0x212e288838f1095 0x16fa4ccc99909a9 0x176a50dc52d05d2 0x287e2ad8a1d8982)) (q (w 0x217c510c6890ad5 0x16942de4a2387d2 0x173c41285b8944b 0x28a606b8948944f) (w 0x173a515c5a10ba5 0x28b62a585710b6a 0x1742517c13d0935 0x281c42f4a318422)))) (q (q (q (w 0x288426a4a0787d2 0x28ce26f84fa9443 0x15aa035c3af00d5 0xd9422a43af8a3a) (w 0x15f429f8196946b 0x15f616587868a7f 0xc7a51bc3851129 0xe7c1e74a398606)) (q (w 0x119c165867e9477 0x4b409785ea8cff 0x8c411985e4947b 0xbfc162831c947f) (w 0x22de1ff88b6858b 0x290611882330345 0x10e621c84310b19 0x253a521c0870455))) (q (q (w 0x24c1e94a4582a2 0x8ac46f822c948f 0x292618985d291bf 0xf4245cc0d91171) (w 0x1b141de4a4b8136 0x121c1a5848a949b 0xa165098284890f 0x122e11b851f0ed9)) (q (w 0x1db62d9884f09f9 0x7b40ec484f8a3e 0x284e0e4822683b3 0xd4a527c20f0ae9) (w 0x1662528c75106ba 0x126a357c2810d5e 0x6e41104a53912a 0xfce1f983c894ab)))))))) (q (q (q (q (q (q (q (w 0x15a252bc5f514a9 0x9244644a598a8e 0xea42034a5b8356 0x24761d5891c94bb) (w 0x27ea52fc0bf0339 0x10ce250849d0866 0xa4413b49fb8706 0xdb2530c5930b1a)) (q (w 0x298e22b8453070a 0x10642c9441b8836 0x1634148859294cb 0x80c46e4a678832) (w 0x299c13b859294d3 0x7441584a678832 0x23462ad88d094d7 0x27ee1e989fb079d))) (q (q (w 0xab2536c36106a5 0x75c0d681e904f2 0x8e436a4a6f93c2 0x29ce465880a94e3) (w 0x13b42778a030ffd 0xe3c1c384549407 0x29de02c81fe94eb 0x29e6016802f0a35)) (q (w 0x29ee09984b10939 0x29f608080fb0f81 0xac4155810114bd 0x2a060de87f494ff) (w 0x24062ab835f1201 0x2a0e1a9841714a5 0x1752468c09711a1 0xe1c1b74a858aa2)))) (q (q (q (w 0x2a261c2836e950f 0x1b5439483df133d 0x1fc365499f8f1e 0x1d436d4a8b80f2) (w 0xefa545ca8b0e5a 0xf7c2b54a8d86b2 0x1a961ed86a4951f 0x1352540ca810ef5)) (q (w 0x22e2526c3db149a 0x39c2214a9186b2 0x1cb409587149527 0x4ac38f4a958f1e) (w 0x252254bc79d0e6e 0x1fc3954a9981ce 0x2432b4a9b8f4e 0x1aca54ec809001e))) (q (q (w 0x1d0254fc24b048a 0x2a863cb800f0012 0x240cd8199044d 0x24aa551c1b7001e) (w 0x24ae114822700ae 0x2a8a550c0131541 0x4c3614aa38026 0x1b0e3d78009001e)) (q (w 0x2a960e780f50565 0x66a553c559044d 0x156411581f9012a 0x2702554c249154e) (w 0x20f42d849c18242 0xb404d81d69557 0xd9e1b380368137 0x89a556c94d06d5))))) (q (q (q (q (w 0x1352557c1ef03d2 0x27cc2e746c58d8a 0x15342ac8a5a93e7 0xf741f487de94b7) (w 0x2ace340858e9563 0x15da29dca750a75 0xfa441f4a7587f6 0x2ade2aa88cc956b)) (q (w 0x1b5255cc55d14c5 0x23c00b4abb82de 0xe82045c0950116 0x2255ec4a10756) (w 0x57a55fc2e105ca 0x138a04fca5f013e 0x166c2e84ac18aaa 0x17441da85529587))) (q (q (w 0x119c5034ac58ba6 0xff42018352958f 0xac018822a87fb 0xaac52f85d90807) (w 0x22542ea4ac98562 0x16f41c789949597 0xd2420549958b76 0x84411344098812)) (q (w 0x7f2205c5d9041a 0x2abc566c22b00b2 0x2abe0f781e90356 0x2412567c51f0acd) (w 0x12e44a349058aaa 0x2b4e02f813c95a3 0x137256ac5c10e69 0x2b5439c4ad787f6)))) (q (q (q (w 0x2b5c2ec8a7495b3 0x2b6e2e2873494eb 0xb942dd4add8e52 0x2b86202835295bf) (w 0x1752367c4630d9d 0x17641e64ae38946 0x155c2bb43cb8796 0x155c2ad8538879b)) (q (w 0x1e8423186f495cb 0x2ba616c85be95cf 0x2bae22f84630e01 0x2bac38684610ff9) (w 0x1f9423386fe95db 0x1624063827895df 0x4ec0cc4af18522 0x2bbc3f84af38272))) (q (q (w 0x11843844af595da 0x138c2c94af78fee 0x914187832a95f3 0x16602c822695f7) (w 0xac415580bf04f1 0x16602c822a95fb 0x2bfe0f881ed0455 0x2afc00780130cbd)) (q (w 0x2afe17282e11006 0x13b427181c91545 0x13bc24285b89603 0x2c0e1a684f306a2) (w 0x15a2582c4a30935 0xf6c3bb49039206 0xf6c2004b078f06 0xcec2724b0980fe)))))) (q (q (q (q (q (w 0x1a0619d868089cb 0x1aa2b7c2110add 0x12fc410406b80aa 0x29f60828a7c9043) (w 0x2452430c4c710c1 0x130c53d4915898a 0x234626488d094f7 0x26a2575caeb15dd)) (q (w 0x4c35949a98b3e 0x16062c086ae8d67 0x296a357c55d1425 0x176455c4a138366) (w 0x251e441894694b7 0x27fa4d2c4611349 0x241c21949ff8672 0x294619a8a508867))) (q (q (w 0x27ea4cac8cb1329 0x241c48e49fb8982 0x4340038110923b 0x4460db86b2821b) (w 0x154a359c55f14b5 0x1e41df4a5b841a 0x2a8255cc35907ba 0x1c09e4aa18f2e)) (q (w 0x157445f4aef800a 0x2c2e03081fc917f 0x2c3636483dd0e29 0x13f2587c2cf0655) (w 0x1c0eb4b1186b2 0x13c42b94b1384f2 0xac1584b1589de 0x2c660e88994962f)))) (q (q (q (w 0xac258dc0610bbd 0x1744954b199632 0x144c4a6853c963b 0x2c7e26185da929b) (w 0x4454188950d81 0x2c86285858e8d83 0x662480c0971201 0x1f5a591ca7f039e)) (q (w 0x18d2592c6dd07be 0x2062593c55f0132 0x196a594c80d0a3e 0x202c004800f0026) (w 0x2ab6556851a8cb7 0x18c24c83b700d9 0x29f426388a680c7 0x1272036c00b0f82))) (q (q (w 0x3e415643b78972 0x2cae0c382668933 0x67a596c0690429 0x13b4004800f0026) (w 0x2cc60098198965f 0x1f82599c1b7001e 0x190a59ac6e707be 0x92c19546438c2a)) (q (w 0x2ce628f85ae966f 0x25ca59dc4c10941 0xe1448b4b3d8832 0x245e2298457114e) (w 0x154a59fc55b128d 0xb458b4b4193ea 0x11b423f810a962f 0x2d160e882aa9687))))) (q (q (q (q (w 0x2ab2582c40d1609 0xf541df4b47839a 0x2ce1ac80b29693 0x20b24bdc97b0b7d) (w 0x20b6161846301b6 0x16ec56f82e1165d 0xb4c16e8b2e95bf 0x12fc260836a9697)) (q (w 0x17403088a4969b 0x3c00986f0969f 0x2d4638280090e0a 0xe9c10381e310a1) (w 0x29418f832109a6 0x17ec32386830146 0x1834303845d08b6 0x1dc1ee89b1123e))) (q (q (w 0xdfc22d88509363 0x134c1d3820703c6 0x29418f832109aa 0x17ec32386830146) (w 0x197a051c60d0c0e 0x200c009800f0012 0xb6c0e282b083c7 0x4c004819a840f)) (q (w 0x15dc2a584068337 0x17143ee437f8ae6 0x1e3a203c78f074f 0x97c19545fb8b8a) (w 0x524053806890a3 0x7fc2ba85d5042a 0x441a281b70a9a 0xd4c2a58aca80d3)))) (q (q (q (w 0x1a62d285a300d2 0x5262e8856d0b75 0x2a841a2c5c503c5 0x2d4e2e0879e8adb) (w 0x78a0a4c1490655 0x2d5e54e8b558b82 0x166c2d28b598026 0x964428814909e6)) (q (w 0x22b45ab41498656 0x29cc0098b2f0222 0x524185830f0b52 0x21462cd85ba8293) (w 0x2d5e2e285c3102d 0x2d5c5a9cb530f35 0x524298885116af 0x195c2e187408293))) (q (q (w 0x2d6e19281488caf 0x15e25aec5b70ba1 0x2d742ea832909b6 0x29d226dc14916b6) (w 0x16e42d185c70652 0x6dc278854b08ea 0xb8417284db0a9a 0xc944ba43298292)) (q (w 0x6dc19485b70a5e 0xb8426d84f10a9a 0x2d62194c14905ca 0x2cbc2788111115a) (w 0x52417082e50a9a 0x2a742e08abe89b7 0x2cbc16c8867115a 0x25d60a482e105ca))))))) (q (q (q (q (q (q (w 0x78c2e08a091011 0x16e41a88485165e 0xb9c194834d09de 0xb944ba801309e6) (w 0x27f2170c14905c2 0x9640a485730b6e 0xd4626d82e1061e 0xd461a885590db1)) (q (w 0x1f824bac1ff1659 0x1b9c0fb822300f2 0x1e6a3cfc8170f3e 0x1e7c53ac5c30b82) (w 0x6f415086390c52 0x2afe2e188108f3f 0x1e123cfc79f0f32 0x3443cf87710b86))) (q (q (w 0x146028878582be 0x14410a8a770f09 0x155c2aa85d9042e 0x5944ba813b0ae6) (w 0x15e41d8821702de 0x35c37f405184b2 0x12c40c443b181ce 0x225400881fe8dff)) (q (w 0x1bfc0538405042a 0x17442db857900a2 0x52417382d9056a 0x2b0c12c81b30652) (w 0x85c26d82e1061e 0xb8418785d506a2 0x243a2405189b6 0x1e42053c00f0026)))) (q (q (q (w 0x7fe37a872901b2 0xec437980d90ef1 0xb860078016842b 0x2a72053c7f3014d) (w 0x245c24d43298026 0xd4625f84190756 0xec61c3838f1041 0x136e1c1838b1041)) (q (w 0x16de4bb807f108d 0xd6437fc07f0781 0x1de607382a08e8b 0x88410e804b14d1) (w 0x1e162e287f68097 0x1e7e3fd85c10fed 0x218c27d85950f89 0x20d42f786930b5e))) (q (q (w 0x1fce4798a8e8f8b 0xc7a3fdc2cb0915 0xaf418e48f3846e 0x2a7616c82aa94ef) (w 0x1f5a596c07f10d5 0x1fc0ab4b598982 0x8d403a883296b7 0x18ce31986b096bb)) (q (w 0x13be27984ef0b71 0x244648886d10f69 0x102a490c1b11241 0x9043584b5f83a2) (w 0x119623289628483 0x1ac60ea80f50561 0x87410f80230385 0x1e442e287ea92c7))))) (q (q (q (q (w 0x179430f896296c3 0x258e03783d08c3f 0x2ab25b1c5c30fdd 0x1fc0aa4a7994f2) (w 0x2640e7822a96cb 0x28ee0428a3a96cf 0x16f25b4c5250b75 0x4ac38b447f88fe)) (q (w 0x2a3e1218a8e96d7 0x1aba5b6c06f0455 0x16741a946af959a 0x252c1ff840513ca) (w 0xa3414588aa8b3b 0x134c2a38ae29297 0x193446788750ad2 0x123c2c84ae38c96))) (q (q (w 0xb601681d896df 0x54a0ecc60702a9 0x1bea5b8c60705ee 0xbd40a9860b05e2) (w 0x2dce5b187908df7 0x126a47dc28d11f5 0x15642ed4b758972 0x2de62cd85d296ef)) (q (w 0x159241fc3db107d 0x165426e85cf07aa 0x2714565456588b2 0x2df6187874e96f7) (w 0x15d446683b506a5 0xb040dd829c876b 0x2e06261815e96ff 0x16625bec30b16f9)))) (q (q (q (w 0x31c13b46ad8d5a 0x2e1610a872e9707 0x13721dac4370769 0x107c13b4b8788b2) (w 0x153c4f14b898b1a 0x2b822a7c5750aee 0x153e2a783ff87fe 0x34441d8a550561)) (q (w 0x20ee18f88710c8e 0xaac02c840314bd 0x1742201c1d114d6 0x2dba4f1c2950526) (w 0x2b2252ac2730b42 0x3ac3e04ac980b2 0x21441c78a008f83 0xe3c2de4a01913e))) (q (q (w 0x2b864f485a50a72 0x24125c5c2731395 0x10a42cc4905880a 0x15da214c5af0b66) (w 0x2642293c527080a 0x21ec2b384a30a8e 0x227c42884590a3a 0x2e3e2d28ac4971b)) (q (w 0xaaa5c8c459113d 0x13725c9c28d0526 0x9d44f84b9588ee 0x2e5e0e28afc93e3) (w 0x6e45ccc0d10561 0x1e410f4b9b82ae 0xafc18e4b9d846a 0x2e8615f8710973f)))))) (q (q (q (q (q (w 0x9c25d1c4c30319 0xf7442c46318c62 0x2e9611a88ee90b3 0x260426881430639) (w 0x22142f988750c8e 0x13043bb4ba78c76 0x37c09485e89753 0x2eae0ab815501ca)) (q (w 0x4c62f186050261 0xd5c23283d90c39 0x181603a886a8bc7 0x2ea230ec82b02a9) (w 0x111a369c6d307ba 0x1b62415c32d0662 0x1bc0dc821b0456 0x2d43184ba9845e))) (q (q (w 0x8fc19040b5832a 0x276424f46318576 0x1aa434183950cea 0x224c4c046a989aa) (w 0x190c184489381ce 0x190e03a88708613 0x21fa475c35911d5 0x2a4a5d6c60d0636)) (q (w 0x2eb44b64baf8cea 0x2526073807f1292 0xd5c22e83d9129d 0x190e11a864286af) (w 0x2c363918b0d1429 0x2ac436d83db0dc9 0xfa422f881c9563 0x25b25d6c4d309a2)))) (q (q (q (w 0x36c4444ba99752 0xe3c2424bb1857a 0x2ece2de85bb086e 0x2ed63ee8a4d1029) (w 0x15f6471857d0de5 0x10f410a80db0dd9 0x238e06c8b5a8de7 0x66e0db800f0335)) (q (w 0x16f25dbc76f0c09 0x48a171c5a505c6 0x8dc43d4bb9819e 0xb1c18381a29777) (w 0x8dc30b831f0592 0x2efe14080b4977b 0x20c43088ba90641 0x128c5554ba98bb2))) (q (q (w 0x27925e0c5d50b2a 0x6da5e1c58d0676 0x16f42dd89e50a62 0xca64048328978b) (w 0x17063db85c10f65 0x1ede11a80790c4d 0x10342c1859511b5 0x19f435e8a930b62)) (q (w 0xa8414f8ba904de 0x39c15f845f174e 0x1cb43bb87e30e2a 0x1d9e3b3860c8b07) (w 0x8dc1ed8ae30c2d 0x163419c89829013 0x236e299852909c6 0xaaa4bec23712f9))))) (q (q (q (q (w 0x2400789838332 0xd2c4668bb8974f 0x25da5d4c5d906fe 0xc22344c97d0d12) (w 0x87c16482c70406 0x20c42fa88d3063e 0xa6c2fa804a8407 0x16dc34680dd01c6)) (q (w 0x1d9a025c3db09a6 0x50c2ea81550a8e 0xaec18f804b0946 0x1fc4048ae3056e) (w 0x2dea025c23707b6 0x129432e429b8bb2 0x295c15842bb894e 0x1a0c23243098d1a))) (q (q (w 0x29040aa86550c0e 0x129c03f83050286 0x8d41014143894a 0x28e15b80a28407) (w 0x16de30682f310fd 0x2d723b3c4c30e51 0x25b41ee82350146 0x1e2c3ca86d501ce)) (q (w 0x1dc43c9878f0e7e 0x87a051c14f1516 0x1b8c11a864305e6 0x25b430685c50c52) (w 0x190e0a78a8b01ce 0x190c43fc5c50f01 0x2b6a051cb610146 0x28c3b386438986)))) (q (q (q (w 0x25ea051c6d90982 0x17b43cc82bb0a4a 0x20cc0dd81bd056a 0x1e543c5873f10d6) (w 0x134c4f587988377 0x17b43bc82bb037a 0x6ec11782330636 0xc14183804b0f3a)) (q (w 0x1e543c5873f05fa 0x182c2f780e706ae 0x1fc4b686070d06 0x134c22d89688097) (w 0xadc2f682bb09a2 0x21c418e82310466 0x181c32386830096 0x1fc073896d06ae))) (q (q (w 0x1cfc3c587950e26 0x12e3b8878f0e52 0x6ee17982f11291 0xd644af8b91102d) (w 0x205c2ce880c856f 0x4ac15b87cb102a 0x8dc15a88cb0e3a 0x6ec438831d045e)) (q (w 0x17142e186070c8e 0x39c1d3807f12da 0x12c43f82b795b6 0x12e0b481750db2) (w 0x12c3bd82b70f25 0x28c0b481750db2 0x1a2a025cb610982 0x19dc2d88a930172))))))))) (q (q (q (q (q (q (q (q (w 0x182c1188233106a 0xafc4b688331532 0x1e3c3d0807f08be 0xafc40c42b781ce) (w 0x17143038647063a 0x160c03f896d0376 0x2dc446c41bb856e 0x1e4c03f8a990df6)) (q (w 0x39c0dd87d70c1e 0x8c42f682ba8377 0xc7c26882c9058e 0x181c3238683063a) (w 0xc0c09585e302aa 0x1e1c44b871100fe 0x1dd43bd87770ee2 0x2d840dd877d0e7a))) (q (q (w 0x5d40b484c115ba 0x12e36c804b0146 0x28e3c485c50f65 0xc2426a404b8096) (w 0x2d4a0ddc459023e 0xb7c0dd85bd0b36 0x1e3c03c83dd046a 0x1b6436a804b0982)) (q (w 0xefc3b289688377 0x18ac21f85f30cd6 0x117403f8221165a 0x2c2a742b788b6) (w 0x8bc11b879d140a 0x6e40f68aa1056e 0x227c17185a315fa 0x176422c85bf0b7a)))) (q (q (q (w 0x1cfc16f88cb0db2 0xaea15bc7950f16 0x1d9426a84d107b2 0xb32184c5f310ea) (w 0x884182830703ba 0x18ac326831f0642 0x1e640dc8b10859b 0xb8c28e852515fa)) (q (w 0xd5e16f85bf113e 0x14742c68a330f31 0x166c42889ff16d2 0xac40dc8b531196) (w 0x1e741ab811f0902 0xc2434b82cd046e 0x16a414c8115056e 0x1e543c5873f05be))) (q (q (w 0x1ca403f81750e26 0x13043c786d902d2 0x6ee0258b610376 0x25fc03483150221) (w 0xb8c29785310a4a 0x232c2ec85bf0b7a 0xbd44d8406985be 0x1b9c3af87cf100e)) (q (w 0xbf417f8b790fc2 0x53c545883b0b86 0x27cc1898110856f 0xdfc29885b50ba6) (w 0x1a408f8481055a 0x12c415b822f0ede 0xb7c46585d9031a 0x6ec26086d9029e))))) (q (q (q (q (w 0x264a034cb610096 0x12044f287df0a96 0x170c3f0889f171a 0xc0c18f864b119e) (w 0xb7c46587bd0e2a 0x123c2578bc2856f 0x1c845bc889f0b36 0x1fc41d85c305fa)) (q (w 0xade16f88cb056e 0x442166c07f074d 0x7b413984a313e6 0x1a0c15882ad09a2) (w 0x21443038459023e 0x206c0aa889f0b36 0x53c16f88cb152e 0x28b44f98bc485ff))) (q (q (w 0xab41ea84a304e6 0x116408f84d509a2 0x232c2ec889f0b36 0x181c341881705be) (w 0x554095871c86af 0x171417f835706ff 0xadc11b82cd0b86 0x1b64260806902ea)) (q (w 0x6ec32181bb0096 0x6ee3c2879280d3 0x73457e406980d2 0x191c17c81d8856f) (w 0x273a0ecc31f0c4e 0x17ac33982bb06ea 0xd5e3088baa85ff 0x4fc26a82030d19)))) (q (q (q (w 0x53c36a818d07ba 0x80e03f87950e7e 0xaec068884709a1 0xb240dc85ed0562) (w 0x8841828307056a 0x2d221d3c31f0642 0x1a0c2bb83590cca 0x134434d851d0a46)) (q (w 0xc6c0a186130b66 0x1aec2f185d9060a 0x8bc22f807f0612 0x50e1198231046e) (w 0xaec26883570d19 0xc741638a410bda 0x8c4119879d0286 0x193431583a7046e))) (q (q (w 0x80c0ba87130612 0x1e3c22f807f0bc6 0x1e8439f878b0f2a 0xbd40aa414396c2) (w 0x53c54582038b6e 0x8c60a78a8b03b2 0x8d4184c5c50dc5 0x1a426081430462)) (q (w 0x80a118c6d90096 0x80e181871500fe 0x129406f85c305fd 0x117c4e8895309aa) (w 0x1eec3a487d90e2a 0x1f403f807b0fc6 0x181c33a887503b2 0x80c18f86470c9a)))))) (q (q (q (q (q (w 0x7662e2871c80f7 0x171440c42038606 0x195419689ce85ff 0xd5e51f8a410cde) (w 0xe9e27584e90b59 0x64c0ca812b05f5 0x1c7425283a706ae 0xb1c1d187dd0bc6)) (q (w 0x1a0c18e84d109aa 0x190441a86770c8e 0x117c304860b0c0e 0xbfc2e185c506fe) (w 0x5d403d8203059a 0x2d8436c81430462 0x6ec26080690096 0x1a6261872c8097))) (q (q (w 0x1d9c5d1816115b5 0x5a456d407b8096 0x28c025876700f6 0x6e415a82b08097) (w 0x12a03dc2210642 0xebc2df404b897e 0xd9a0a1c459099a 0xf407a808903aa)) (q (w 0x2400982e0832b 0xc5425b8a848407 0x227c0f68afc8463 0x4445d342cd8b7e) (w 0xd5e0ce898285c3 0x27321b3c5d9116d 0x1304034437f85b6 0xebe2ec8a7880d3)))) (q (q (q (w 0x67a22dc5450779 0x2ca22ec4e303aa 0x16ca059c6650cea 0x1c8a25bc2bf08be) (w 0x14b42dd44cd9742 0x160e25885d48a9f 0x3c00480130cb1 0x16345c1858e8b3b)) (q (w 0x15d412d86d68b47 0x96e2ec83d507ba 0xe6429180b916fd 0x186414286710d36) (w 0x9bc15145b78682 0x16ee2c385ba8bc7 0xf6c3da854d04b5 0x82e105819a84b7))) (q (q (w 0x18663968a8d0e65 0x552321c16b0095 0x1c7403f866b8256 0x1a2e3cd87dd0e6a) (w 0x17143b8896d0e51 0x2ae437146978d16 0x2ae436a469b901a 0x1a6c2e286fb8f32)) (q (w 0x183443c84070d37 0x2a2c25f8b610d2e 0x1b6432181770302 0xc2c59746438096) (w 0xc2c2b64721861e 0xbfc3d04723861e 0xbfc173889e85ff 0x1a5a396c45908be))))) (q (q (q (q (w 0x1d7e5458ab1109a 0x20ac22283750b6d 0xe8c25280e71526 0x13542688b0d0da6) (w 0x17bc33b8683074e 0x182c30382ff106a 0x1d7c34b856300a2 0x1cb456e81811516)) (q (w 0x5dc25f84c316c2 0x2d5c2bd86d90096 0x196a2dbc64309ea 0x2b12321c30f0616) (w 0x87a34bc1b10616 0x1a0c2fa866508b6 0x1864397445b8d1a 0x1a0c308866502aa))) (q (q (w 0xa5c2c746198d1a 0x14942714297851a 0x1b4e43f87708a4b 0x1cbe3ce81f71029) (w 0x247a2dbc5b70375 0x1fac38e845f0256 0x1f7440c87350dc6 0x1d9625f875f8f36)) (q (w 0x4e0db801305c1 0x13607c804d0931 0xdfc294811d03e9 0x7ac5d4411d839a) (w 0x1264158827503da 0x1b1434d42e181f2 0x1b543c883dd0e5a 0x2d5c2e282e10f1e)))) (q (q (q (w 0xc3c1858013023a 0x1d942ec8b150656 0x1b640c0816b00a2 0x12c2db82d702ee) (w 0x168452a85d2823b 0x97c5ab856d05c3 0x16dc08e832704b2 0x50c4bb411d8096)) (q (w 0x181c48f88cf0d06 0x1d9411c812b0c1a 0x1cd4371871d0d16 0x50e3cd87dd102a) (w 0x8e4396845b09a9 0x1e3c3ce86d50f22 0x2ac40a18b570b8a 0x5ac0c08a8b023a))) (q (q (w 0x12c16b81770db2 0x99a025c4bf0b6e 0x175208ec1ad0362 0x1fc39441439346) (w 0x29c43ce437f8f1e 0x12e02581ba8b6f 0xaac4d980eb0331 0x4ac364472d855a)) (q (w 0x2dac3c847658daa 0x6c42d08ac48ecf 0xc3c18580128eeb 0x1e1e08f82b08efb) (w 0xcaa025c4c10095 0x2ecc2e947bb84b2 0x153a3e7c5a50f7b 0xc4c361454f85ba))))))) (q (q (q (q (q (q (w 0x166c4c885d30426 0x14b44288afc900f 0x1f3c0094817839a 0x27740c4825d04ae) (w 0x86610c85668f9f 0x159e19582630311 0x4a415c68312d5 0x20142ce483b913a)) (q (w 0x20161ed884c8b3b 0x21fe2fd884791c6 0x1e7245bc5c50de9 0x2bd445b887f0b8a) (w 0x21fe26582170096 0x205446cc8470fb9 0xf6c09584009293 0x1c2c37e86f500fe))) (q (q (w 0x21fc4a449698dd6 0x85c0258af512d2 0x1d9c584487f8996 0x2bd443f87d50fda) (w 0x21fe26582170096 0xf543cc85290aed 0x1a0c22284d506b2 0x182c30385c50cee)) (q (w 0x22dc06c85fb11c6 0x85c0258af50bb2 0x2bf245bc25f0996 0x15dc2e481ed11b6) (w 0x6bc18585d90aea 0x1d9c5b248db84be 0x184434588b70faa 0x236c1ea84d50d1a)))) (q (q (q (w 0x21fc12f818906ce 0x132c10b804b15ea 0x21fe187830b0ada 0x6e40688b2d0bf5) (w 0x4c14882ab055a 0xcac1178ac509e6 0x1e742e1881a916f 0xb845b9896911b2)) (q (w 0x95c12e88b71076 0x21fc2b3832b0312 0x132c10b804b15ea 0x13ec2a382188acf) (w 0x147426f82fb1322 0x166c2c6826f0946 0x1f8443784d110a2 0x190434988cf0d06))) (q (q (w 0x183430385c3081a 0x254c48986090c16 0x1f7c38a8a950fb6 0x12c4b480d90f1e) (w 0x203a10cc4cb042e 0x211c45c82fb86b2 0x12c4b4821900fe 0x135210cc4cb042e)) (q (w 0x1d9c03f83db0c32 0x116410c87d50fda 0xc2c3be82cd102e 0x159c581814905fa) (w 0x1f3c26582170096 0x85c02585671606 0xc3c2b642198996 0x1f7c2fd88d8859b))))) (q (q (q (q (w 0x1e742e2881489bf 0x137e26f88470acf 0x132c10b804b12d2 0x15343c6829a8bf7) (w 0x15b42e281b304b2 0x15343e5829a8c13 0x18240f181b304b2 0x85c0258af50bf6)) (q (w 0xb6416a82cd0996 0x1fb20f1c219059e 0x128c1ed85d50a9a 0x181c34184d109aa) (w 0x1d3c03f876702aa 0x2bd416681e30faa 0x86416782d905aa 0x78e26582170096))) (q (q (w 0x86637e84670fc5 0x78e56e84bf03c5 0x210214dc2390ad1 0x174c2ca817b1562) (w 0x211c40e42cd8622 0x132c57a870d0fe2 0x85c0258af5059a 0x15b2166c4070996)) (q (w 0x12c42ea82cd0a9a 0x96447642cd8622 0x1764118817b0a9a 0x17ee23387a08463) (w 0xb6416a84bf0599 0xb360f182b5059e 0x17d43088b9b0441 0x84455881428c13)))) (q (q (q (w 0x50e18884cb0462 0x1b1a118c3111075 0x8641ee86e908ce 0x2d5a30cc4d109a6) (w 0x128c2e986418b42 0x14411886190e1b 0x132c10b804b04ce 0xcac0bd868d0286)) (q (w 0x296441741438622 0x116425185bf0baa 0x7c455884d509a6 0x1a34355814304be) (w 0x5ec1178a8b0c12 0x85c02582cd0656 0x2b740f183110996 0x78e28f8a228287))) (q (q (w 0x238c118c4bf0f51 0x1a34304c611059b 0x128c40385c08c33 0xbbc12d861909a6) (w 0x85c02586f70d86 0xf6c487477d8996 0x13523d4c5d907aa 0x1ee423387a90c32)) (q (w 0x1bdc16e81ef03e6 0x7ce26582170096 0x1df414982951415 0x50c39587a703e6) (w 0x166c2e041f38982 0x128c23385d30f72 0xc5430c84d309aa 0x1cac37b87a704b6)))))) (q (q (q (q (q (w 0x85c02584c10286 0x1c34268425b8996 0x119c51287b88b83 0x181c34185c108b2) (w 0x1bdc3d38313059a 0x12c26081430e56 0x7ce0f984cb042e 0x14cc1a984230951)) (q (w 0x1b5c13087a906ce 0xf6c1ee83d90f6a 0x1e9c26a84d107ae 0x1e943d687a30f5e) (w 0x984230823084c3 0x7cc36186090d1a 0x1bdc3d3813f04b6 0x12c26081430e56))) (q (q (w 0x28920f9c4cb042e 0x7cc0c5423185a6 0x85c02584c10286 0x2ac426a41438996) (w 0x80e36f820283e7 0x1bd20a1c4c30285 0x238c37a425b8bf6 0x1d40ab42618e52)) (q (w 0x60008398859b 0x20ba1b3c0d90599 0x1344269821907b6 0x2e4c57e44238996) (w 0x70e0ed81c28b83 0x21222fdca730221 0x22b2304ca8b1562 0xc2c39086198222)))) (q (q (q (w 0x1b0e2cd8b7913e6 0x11843f088471035 0x227c1c78ae48dbf 0x1212386c5db10a2) (w 0x214444f84390a6a 0x121439084388a6b 0x227c5d9838f16f2 0x1e72390c59b10a2)) (q (w 0x1b7c2e1878f108e 0x45426581490e42 0x1b7e16c8461087a 0xb6418c81430e19) (w 0x137a36fcb570dbe 0xc640a184610eaa 0x1c8c3dd856c89bf 0x25fc13985610e1b))) (q (q (w 0x50c2ed821709be 0x128c41e477d8632 0x16542ea89230f47 0x1c8c2b689fd0a9a) (w 0x137c2b0846105fe 0x85c3be82b5059e 0xc640a185db0dbe 0x8442c181888efb)) (q (w 0x20da2c1c32b04ae 0x1af435a86110cea 0x3642e985951246 0x2a5c28f871a8f4b) (w 0x184441a89430b66 0x12c4268868d0d0a 0x160c15a87a50946 0x132c17f87230ada))))) (q (q (q (q (w 0x138c5c58461022a 0x176c3be8a110ab6 0x2d5c36f83190286 0x1df603f8a908dbf) (w 0x164c0e5841f0215 0x1ea616a898b055a 0x1eb63cc85c51019 0x101c03f88b906b2)) (q (w 0x137c2b047cf8aaa 0x176c23082170f9e 0x175226fc3190286 0x2bc40c484b11682) (w 0x6ac1958ac504ba 0x134425185ce84bb 0x1d4434185530f9f 0x24ec22181250cea))) (q (q (w 0x28ba403c40d0b4e 0x201c2c685cb0822 0x9d429a825d0622 0x156c2ab84e30f52) (w 0x10f408a84cb09be 0xb540d580d908c2 0xc640a185db0dbe 0xd453144df96ae)) (q (w 0x108a36fc2b108ae 0x4942518153108a 0x142c2c947a9892e 0x16ea40bca9d100f) (w 0x141441045bb8a02 0x143c22b450595d2 0x113428b450f8562 0x282428285b50552)))) (q (q (q (w 0x141620c88170b76 0x12822dac8070555 0x1fc54a45bb8f52 0x297a3d4c15702a6) (w 0x143422b48078822 0x162c42584548a1b 0x13d44aa83631406 0xc34033814c902f)) (q (w 0xc361a7848c80cf 0x67a40ec50b09c5 0x24fa417c0ff020e 0x293241bc3ab073a) (w 0xd4537483b80fe 0xada01ac6bf13c2 0xf6c42442b7835a 0x1f54422c07f107b))) (q (q (w 0x15842ed48478fda 0x1eee18787ba9093 0xa9c425ca6516c1 0x176c5608b8b0e1a) (w 0x2b2a43fc3190286 0x153412c857910ca 0x1fc43e9865b0a76 0x14ee02886431016)) (q (w 0xad42a68bc113f9 0x14ec386856d0e46 0x2b045c5855510fe 0x14ee18c81430bb6) (w 0x29940ce8837128d 0x2d8408380ff0832 0x1a0c26884a31106 0x190e06887a90c0e)))))))) (q (q (q (q (q (q (q (w 0x2d8432dc4190dbd 0x97c19583110c86 0x155c2aa853b05aa 0xc640a185db1582) (w 0x6dc0048b3084bf 0x97c5ab400f801e 0x14417f41b789be 0x6de0db846704bf)) (q (w 0x141c39085050561 0x297a282c8510a5a 0x16d42dd849b00be 0x41c06888830832) (w 0x181c34184d10946 0x211c304817b0f52 0x176c282875901a2 0x14ee26583190286))) (q (q (w 0x16d65be85830e9d 0x16d4287c4190a1d 0x73415682730bb6 0x50c265853b0562) (w 0x136c054453b8632 0x17c02d8a830722 0x11442c8825700ca 0x20bc59785bb106e)) (q (w 0x106419d84ed0a12 0x3443ac85db14ca 0xe461ed840680cb 0xa9c42380650c11) (w 0xc640a1875901a2 0x14ec16a82d9059e 0x88c0e1821e80cb 0x1a342f485f50c46)))) (q (q (q (w 0xf6c41d84d5072e 0x34c06a81f700fe 0x211c3c887eb0faa 0x3563a687bf0fda) (w 0xe1428489c90919 0x70e20c845308ae 0x14ec16c806501aa 0x132c14c84f50eb2)) (q (w 0x176c0db84df022a 0x2122032c3190286 0x35618c8143042e 0x201a0fbc30f0b05) (w 0x44412e85cb1106 0x299450488c703ee 0x28c456241f78832 0x2d8408381f684bb))) (q (q (w 0x132c06a84e31716 0x212a06ac3190286 0x45406a82a709c6 0x35603281b709be) (w 0x114c22b83850919 0x10644e4859b036f 0x7de2718b611412 0x7da1cbc59b1329)) (q (w 0x50c26f81150996 0x19606a80650632 0x1e643ce8ab50da9 0x10640db40d58f42) (w 0xbfa246c9c903ef 0x227c17f44df85b2 0x19423384df08b2 0x2d54194406596ae))))) (q (q (q (q (w 0x137e2e1881e8653 0x14ee20888830331 0x160e16c85050bb5 0x217a032c06515b9) (w 0x1b8c095807512f2 0x24a22dac79b0e3a 0x1b8a226c033089a 0x84413346098302)) (q (w 0x190e28f88f084cf 0x1321b2c36503ad 0x114c158841503d6 0x2c4c57e404d81f2) (w 0x1714384470d92fe 0x1d3e032874d8dea 0x19603281770e99 0xb5c44f83970f0d))) (q (q (w 0x196e07c865a8f0f 0x1b0a3dfc4590099 0x14042c68339112a 0x166c3c3852d0a56) (w 0xbfc3c3c2d710a2 0x1d3c16b8a7304be 0x97e18c81430bb6 0x16a42e2865b0ebd)) (q (w 0x1a6c22f86c48cb7 0x1d9c07c83508d8b 0x1efc48f475f824a 0xf74362875f0f22) (w 0x1e5c36a878f1542 0x2b042ab8b8b0cb6 0x1940c087bb0aaa 0x50c2ed874f05ae)))) (q (q (q (w 0x143a32dc25f0632 0x143e2ed82d701f2 0x1a2c3ee845f1009 0x1a2e2e28b61102a) (w 0x8e43afc1810da9 0xf6c22f84d508b6 0x1e6c3c7837f0f22 0x1d64287868b0f3a)) (q (w 0xc640a1874f00ca 0x16d2287c65b04be 0x117c2e288150302 0x196c12f874f00ca) (w 0x8e451145b596c2 0x147c22f875f0d17 0x16d43ce87990f22 0x143c32d825f0e9e))) (q (q (w 0x114c51b853a84bf 0x200c20c84e108ae 0x11522dac8a70b8a 0x3e4158804d06ca) (w 0x2254270853a809b 0x11cc2da87970832 0x12641588275009a 0x158412f80f9114e)) (q (w 0xb5c03282170a1e 0xc640a185db0e9e 0x137c3d0404d8cb6 0x1360268b5680cb) (w 0xb5c0a487870bb5 0x1360268adc8293 0x87a12fc6430e75 0xe7c1ab43658d3e)))))) (q (q (q (q (q (w 0x2bdc3f54499866e 0x1e4437d878e89bf 0x143e5908b1e89c3 0x14ee1ab81d514fd) (w 0xd4206ac0d50de9 0x16d620c813b118e 0x190e37480790fc5 0x2cf232dc09102bd)) (q (w 0x1324480469f897e 0x1d3e10b89108df7 0x1bca3afc55512c1 0x4403646f38532) (w 0x1d9e2648a4a80db 0x149a3c3c55d10d9 0x157420145278aaa 0x1efe2ec8ac88807))) (q (q (w 0x1d823e9cb151191 0x1a0458044b38966 0xa161d382848ec3 0x1d9a036c01500d9) (w 0x167c25947678abe 0xed658a83b48967 0xef23eac4c5102d 0x8340cd47f187ba)) (q (w 0x1e7450386d48337 0x78e11c81e29007 0x1e743cc87a10daa 0x1e3c3328858900b) (w 0x47458744e189c2 0x78c40648078616 0x171417f86e3102a 0x5ac57a816f100a)))) (q (q (q (w 0x1fc20f1c4cb009a 0x1fc636a878f00f2 0x1b8c3ee80791769 0x18c1ca87f10b8a) (w 0x241c2218357081a 0x1a0c332867516c2 0x56c0ac810109aa 0x1d641588ab101a2)) (q (w 0x6ac0fd81e3039a 0x50c0b78165042e 0x132c0b58af50632 0x18e5ab804d0f8e) (w 0x1140e6c3550725 0x4ec360851d077e 0x14ec3458079000a 0x1e3436a879d0f1e))) (q (q (w 0x132c20487c70f2e 0x2ac426a86830cca 0x4ec0e686c0808b 0x14ec28e83bf0072) (w 0x8bc3458079014a 0x1b8c40a87cb0fba 0x15b42e2832b0366 0x17f433280450e46)) (q (w 0x102426a868d0d06 0x18c0f187591562 0xc640a1816f0f8e 0x5ac57a848716ae) (w 0x203201cc4cb009a 0x1b8c40a8709156a 0x2014022c2ff0b8a 0x200a031c4cb15ea))))) (q (q (q (q (w 0x29636a879d0472 0x1714371829b1029 0x16542e88547014a 0x1a1c46782ff1082) (w 0x18c3ac8ab109aa 0x5bc01c82b5064a 0x5ac57a83190286 0x1b5201cc4cb009a)) (q (w 0xf74362406389c2 0xbfc5b086e30fba 0x1d5450880630b8a 0x2bd418c814302de) (w 0x18e265804d02d6 0x85c03188070071 0x14d201cc04d02de 0x296390806389c6))) (q (q (w 0x5ac01c82d90a0a 0x2d5c2ed804d0996 0x123201cc3190286 0x1340b5810509c6) (w 0xc640a18b570996 0x5ac08281c30072 0x2d5c2ed84cb009a 0x70e01c83190286)) (q (w 0x27c22b83c70bb5 0x3406180c710c2 0x10f40368279000e 0x201c08282d9055a) (w 0xe5a036c16f00a2 0xac403685db0a0a 0x5ac0e182d900a2 0xc640a184cb042e)))) (q (q (q (w 0xe60268039020a 0xe4026c1730375 0x27e2ca89fc80db 0x1e7a0a1c06d15b9) (w 0x170c36a41c38072 0x6ea0f1c6e7039b 0x9d456942798072 0xa6e2c9849b092e)) (q (w 0x244c49680750ec9 0x2f415943c788c6 0x138c285819f0186 0x125c14d8aef00be) (w 0x1d341e3840d0936 0x176c5b082ff0956 0x9e40bf8187030a 0x50e036814316ae))) (q (q (w 0x70c0a485830149 0x2960a182d91196 0x244a0a4c8791519 0x27d424e840d024a) (w 0xeb456e874d16c2 0xce42c641c38aa6 0x2de410981c2878f 0x166c22c84d90b9e)) (q (w 0xb645ab8051113e 0x2940b98143030a 0x50e5738790814b 0x70e3f584630e11) (w 0x10260e8855d1299 0x12363c8845f0f25 0x7442ae88c30805 0xcd41a389968807))))))) (q (q (q (q (q (q (w 0x119c1f486c6868f 0x14160d68b9689c3 0x141215bc2d5056d 0x12ac14d453585aa) (w 0x2d5c0dd84e30b07 0x25fa2fec6d90072 0x16242fe46c58fa2 0x6ec0bf81730d8a)) (q (w 0x1b6401c832b04ba 0x5cc0fb458996ae 0x7de27189c9020a 0x138c2c1c4190b05) (w 0xb5c0fb81bb02fe 0x1b6405280390b12 0x160c0dd41f796ae 0x29401c84e300da))) (q (q (w 0x2d5c0fb83110db2 0x7de1858b0e80db 0x8941ab840d11c9 0x56c0808443120e) (w 0x19d415880d102b2 0x15b4341824b038a 0x5bc55884d516c2 0x5cc0b58af50376)) (q (w 0x176c2af87c715f6 0x2d5c03684e31716 0x6ec02280d482b3 0xb5c15a817302de) (w 0x2b34113404582b2 0x117c5b1848c81ab 0x1e92032c79f00ca 0x253a0acc2b5064a)))) (q (q (q (w 0x1e3c113c35907b6 0x89c3fb45898f26 0x89e2c485c50fba 0x2bec15881c50ad9) (w 0x34406c874d05ae 0x2d8456e87ad044e 0x16262b384e31716 0x1fda2fec48d0f41)) (q (w 0xbfc5b085c508be 0x8922c4c5890bfa 0x49403783b71616 0x24ec496824b038a) (w 0xa6c57d840d0ada 0x1d34255815901b2 0x2e2c17f8b6115ba 0x1624271818502fe))) (q (q (w 0x1145ab85db0abe 0x17140e1415980da 0x5640a1c14305fe 0x176c2af8589030a) (w 0x116022806d16ae 0x128c0bd816f0535 0x6ec26a84d11562 0x16542d686bb10ea)) (q (w 0x1eb420c8a090a3e 0x157c02284e305fe 0x159c0368b570bb6 0x2a7c0fa811082b3) (w 0xcd457d83b10712 0x114c15382a906da 0x299434f8821118e 0x157c20e8b8b0832))))) (q (q (q (q (w 0x1142718b570bb6 0x1b60ac845900da 0x138c0acc58316ad 0x1b40bf8173008a) (w 0x1b613c86d8808b 0x138c0b9817f02b1 0x2ddc03686d9014a 0x20bc22b4045808a)) (q (w 0x126c24b850900be 0x176c20c84ab0b06 0x5fc36c80a516ae 0x22c4036804502e6) (w 0xce41a34045808a 0x71402c40a58686 0xa6e07f88a282b3 0xf2a0ebc1eb03ad))) (q (q (w 0x1274227889507ea 0x7ae042839f1676 0x122c34582cb0d8d 0xb2c5ae43478a3e) (w 0xd1c38386e10e66 0x7ae00881ea868f 0x1a8c1b6c60702ad 0xede11b83db00fe)) (q (w 0x1bb41db81eb0df9 0x34424582cb0e0a 0xedc0f587da87eb 0xd1c1fa87ff0e66) (w 0xfd62a385d6868f 0x1b1c351807506d9 0xdb6233823709c2 0xedc10c870503d5)))) (q (q (q (w 0x19521b6c6ed06da 0x210c5de84d10856 0xf9441a86470d06 0x214c305860707c2) (w 0x3e43e043b782a6 0x1386165874c87cb 0x2bd405187ad0916 0x1b642658045020a)) (q (w 0x1e9c54d883c8b07 0x119c34586d703d6 0x1ec437b872b0a3e 0xdb20f5c0d10f5e) (w 0x7ac1a380d108ce 0x1b6402285830216 0x1b220f5c0d1001a 0x127425184b113a2))) (q (q (w 0xd1e36a86db073e 0x127420684a31311 0x132c113436d8942 0xdb41cf87ad08be) (w 0x7ac07c8b6108be 0x20c430b41eb81a2 0x1ec4460831e8b07 0x1a1c41888cf1052)) (q (w 0x127425184d30d1a 0x16c3688ab114f6 0x1140af80810122 0x134444c8b608b13) (w 0x10342518355114a 0x2cec24e83cb16ae 0xd1c203839f010a 0x1a2c51083d507b6)))))) (q (q (q (q (q (w 0xd21a3c51f046e 0xd622984550832 0xd1c22c845f16c2 0x230443d43478db2) (w 0x1f6a22ac4a30962 0x12741ca839f1076 0x2afa362c23708aa 0x117c5b084530832)) (q (w 0x1e6439986c508b2 0x7ac2c480a3068e 0x28a0f5c6d9008a 0x1f1c0f14347808a) (w 0x6a41a24017802e 0x3ac3a081a5034e 0x66415741e3920e 0x215c5ab4345833a))) (q (q (w 0x241c3a681e3068a 0x1b6424582b50596 0xf941a8832883c7 0xccc0d281a70352) (w 0x2d84052829b0de2 0x78c22c845f08ce 0x10745b041e38996 0x126c22a845908be)) (q (w 0x19142e18811083e 0x8dc0f581e30f32 0x2d820f1c6d9068e 0x7ae22c845f08a6) (w 0x1be437683b70dd5 0x122c16587030dde 0x181c41584968537 0x2b7449d8153081a)))) (q (q (q (w 0x34414d80f916c2 0xcce18488048537 0x2a64b281d70151 0xf5414d83330562) (w 0x122c3458a21056a 0x17c11b81250a3e 0x15c09b813b00a6 0x78c02286d90146)) (q (w 0x3e43a640538f5a 0x117c2338b61006a 0x197a01ac05308b2 0x2f4029c7410b8a) (w 0x5c0b486f083af 0x2be45ab40178272 0xa6e09e80c3018a 0x4d425888830689))) (q (q (w 0xb2c0eb80170536 0x147c245868b056a 0x18fa00bc6d90f5a 0x1bc209ac13914fa) (w 0x195a0ebc0bd07ca 0x75c0f580c50832 0x5c22f846716c2 0x1140f180a3006a)) (q (w 0xad415640178ace 0xe7c11387ac806b 0x3c457a8b6106da 0x23c0af886101a2) (w 0x10a2047c0170996 0xc7419082870482 0xac42bd82b50b5e 0x261c0dc84e713c2))))) (q (q (q (q (w 0x75e28f8823118a 0x132c1b6839f044d 0x13ec29f8ace83c7 0x188434781bf047a) (w 0x17ac16482c70bca 0x210c2d985dd0bc2 0x20d43b48823074e 0x1a1c3428691119e)) (q (w 0x101a14dc51f0d06 0xf6c251849d073e 0xa6a199c4d509a2 0x11c0f180e501be) (w 0x10645ab41e38666 0x75c1aa8457068b 0x78c5b0874d01f2 0xa6428f85b30596))) (q (q (w 0x1a34418800d042e 0x1a1441a86830d22 0x28c56e87ad0666 0x3e41a281ea83af) (w 0x117c2338b610e9a 0x5c022808f03ae 0x75e20a8590811f 0x13520f1c55f044d)) (q (w 0x37c14d83338722 0x157c0f18add01ca 0x7ca0f1c2170996 0x37c2b6829b048e) (w 0x2d5c1138b8b01ca 0x132c14c84e315ba 0x8b42ef81c5042e 0xa645b081e31256)))) (q (q (q (w 0x34407c85ba81cb 0x2b745ab84190d66 0x1a4435141e38abe 0x255c1aa83d5118a) (w 0x7ce02b805f07a6 0x106453282a914c5 0x6e40f984e316ae 0x78c495822d045e)) (q (w 0x15c02f800d0022 0x5c051813b00ba 0x3920f1c08f008a 0x4ec0f18b6108be) (w 0x3400880450146 0x17402b805f008e 0x5e3d68017011e 0x17627189f116ad))) (q (q (w 0x14a047c5c30f1d 0x126a00bc01700ba 0x5c2b340e58962 0x536147814c802f) (w 0x56200bc01705fd 0x1afc5374159849e 0xe141c4812283c7 0x2a45cc844483e7)) (q (w 0xad434d8359080a 0x199433a88350b62 0x117c26886830d0a 0x24f2054c7ad0db2) (w 0x2b743a687a908ce 0xd4443080d101f2 0xe7c20380a916c2 0x6742ca805b00aa)))))))))) (w 0x163425184b11506 0xeac46384a10b26 0x1b6427189070936 0x5580ba))
set_option maxRecDepth 65536 in
private def delta0 : List (Nat × Nat) := [(0,1522279351851835399),(1,14794586003383372562438),(4,1026919682631073927),(7,1026919682631073959),(9,8412544060560386654376),(11,74962256289212361784475745),(16,55497418957532510145617503549334413330),(22,1049465169229701263),(26,100617260548153),(28,106115153797167),(33,7822338328240803946633),(34,136354341593271),(37,123160269013145),(38,12953313376),(40,16712081601),(41,9799024774),(42,330794508306029124769756073771308573204577),(44,1071953480082833547),(46,15436538003),(49,616567590294172163505145585816),(50,1117025763528982617),(51,66498041301226114029617291),(52,14965915678),(53,111611974123661),(54,123158255820974),(61,792372905794208187097280798734),(69,788217355763310608),(71,13825368142),(77,8486434611399444652175),(79,132503769030773),(81,1572928),(82,9150593988936689279159),(83,1008905284121591904),(89,68623707732133345900019043124610875426),(90,282270278373146871828672757766),(93,116560246309013),(106,1071953480082882726),(114,122059884830874),(134,963870386419859607),(136,1026919683100868776),(142,1080963428250927248),(152,163425615864559321056148537350),(154,549710363957737616913212686422),(161,136353804386393),(164,15680196381248863199246),(166,66497856869826268782346380),(172,8892402600856377434251),(202,8523328107792261324935),(203,194621209395299),(204,873790146729820294),(205,1067478468093370536),(206,873796743799586950),(207,124804368777350),(209,14905419600110310195234),(210,873791246241448070),(211,873793445264703622),(212,873797843311214726),(219,614085967522769794793001386134),(221,1835104),(223,10846928735012546469894),(224,10847144907794660253702),(225,963853891262038105),(230,9664618512),(235,1099011914171326642),(236,10469466140),(241,73148498539319109830754438),(245,8191300207120281772121),(249,7416487435122425118868),(251,106115154485424),(253,11678351531),(254,11544125578),(255,963857191876902935),(257,810742502202146832),(259,824254950418882710),(261,1026919682966642856),(266,963870386016215063),(268,9150512885652569923662),(280,136903694672053),(288,112736502093620529255030818),(301,1116976276981882938),(302,134156526256305),(303,7464540800160039567491540285898769),(304,86444025958168255628001327),(307,8855504605810728960144),(308,1080969475564880016),(309,7084382990303170535576),(312,11289920815357093109778),(315,100067639189650),(316,123158255820847),(322,7626485626920758319577906935300162),(331,133605830926517),(347,1089998116370178217),(349,123314123386407213708361757),(354,1441187618846318617),(358,1288055334031769617),(368,1094497317615493301),(369,136903694655641),(381,8855473044873370263623),(383,2031736),(388,9664159760),(390,9150593986187239162008),(404,133052987965608),(407,1585329197751664719),(409,1585380326116171864),(416,14794739153262386675778),(418,1761491),(424,1094500068206264470),(427,7158165463545855164550),(429,12027736546106405347334),(434,1771099123350428139534),(435,10551929449170048589841),(437,963883583378350214),(438,67102836166825372690341910),(439,1035945575462789254),(440,1035945575865442438),(447,927828388549615631),(459,9187573055373639614631),(460,1522279351851835410),(464,113263389532298),(467,206716307021912),(469,122059885224090),(471,69823805015486530030190735),(472,133606300901577),(474,72846562277375322143342768),(483,134156727894211),(485,936862535504150670),(486,1085495067505451184),(502,8892357580805304344770),(503,8412670175645416308881),(504,8412728724089973891266),(505,72846562281873423809978566),(506,134155184078957),(509,8892357587952331268290),(510,8412728724089973784721),(511,8892357580805304238225),(512,3579064711049407315982),(513,1040432681274704047),(515,1687630),(516,74962256293718160435437736),(517,1067475718978773158),(520,120960373612683),(525,69521425950597084236374150),(526,8966117537701804040339),(528,1089988771796639890),(529,106394622792125097779667036),(537,8412715211641354518682),(538,133605831123122),(540,133605831155925),(541,1094498969164882074),(550,119310837670039),(557,106691651544554202632413198),(558,1022417731935420554),(562,1585333595798102089),(564,9187573048775697686722),(565,8412692696941886718105),(570,9187505493132019597506),(571,8412728726838417309849),(575,1121530462734844057),(579,1117015867454570648),(580,74961702828338959242297503),(581,36574175471422335386845231),(582,1008923972396064826),(588,7637866378407462453382),(596,30226576963107594317611036),(601,1094506665947603148),(602,9003074082841747325122),(603,113643491624268673533354039),(606,1085491220020134095),(614,9150404801458388541468),(621,133605092892873),(623,1008923974476578905),(624,83571004416057),(625,1884387),(626,1982691),(631,16711983320),(642,1089972277175771305),(646,69823841904471627846181014),(647,9003105609685251973279),(657,13282160193960348811304),(658,136905372803299),(659,1085494517279621265),(666,1089977224978096297),(667,1117024664621465768),(668,1080992019110232232),(669,69822624248208381566926986),(670,1117024664621220008),(676,269902968788123804504984715298),(679,1121530463137489065),(681,131957301805228),(690,911191879182738430190909456473),(691,1966192),(694,12081004712),(695,15906513073),(702,1116992773347090489),(704,222109201236019),(705,1950120765420929071),(716,1675403390463148084),(718,1080962878159519856),(721,1099011914909270196),(723,136355885244595),(725,108203325431494843432378406),(730,1094492917622554763),(731,1080943079298834479),(736,1089975026022015142),(750,14351864145614343323654),(751,589328980125787104889837568134),(752,14499438098204019736582),(753,1396214294466838550),(754,14315123789751604543522),(755,2312442300355490579888528234397714),(756,14942159955973048975366),(757,15089733908562725388294),(758,15089887040847405711394),(759,3449143),(760,3023169),(761,3514655),(762,3547439),(763,1860017436120989718),(764,3318025),(765,6789212565475876470904),(766,1117015867252219962),(767,3449113),(768,3514649),(769,3547417),(770,1771099121151404851217),(771,3383583),(772,106113140604944),(775,9150593972441799458873),(776,3547423),(777,14499591230488700059682),(778,14794739135668052885538),(779,1441214007528063023),(780,75264598415575460902961320),(781,3187015),(782,176473696845838),(783,411078048925814595148352666896638757109794),(786,3350823),(787,2398346971951317467150),(788,3481903),(790,2810191),(792,1441187618577784849),(793,3055923),(794,71939277558301695017074823),(795,157786428899408),(798,3547447),(799,67103315912804819283296390),(800,2007221),(801,9150512881256066572303),(802,1035908187906162790),(807,4169432579004432842800),(808,8523395679382683443335),(809,2028448957264014187361744988487686),(810,14942313105852063088706),(812,1080944184179867760),(813,8191286701271417012363),(814,15052993570294320398402),(815,80273610948714),(817,3579064714901121007638),(818,3383631),(819,1040432131183337622),(820,2951834876848101343246),(821,1288061931101593614),(823,3187027),(826,3383639),(827,3449175),(829,3514711),(831,4464548965583463874585),(832,16040878255),(836,34156139337732942140547119),(837,4169432588351825109009),(840,3383655),(841,3449191),(842,3481959),(843,134156526297269),(845,100953792088667120976125999),(847,133605160050823),(848,101716839293074),(850,4169450606599229603919),(851,133605831123154),(852,544740164508687199079827628102),(854,1801504180029521972),(855,71939609455562242936610982),(856,1040432681274515591),(859,15532703509395867631641),(860,1441187618846343197),(864,8966144562597096276107),(865,9187573048775898833064),(871,4464634531228745654297),(873,1490998),(876,1425454),(879,569519521387309359251695526038),(888,684627416971264024),(889,711652309847171095),(893,1085481323139948679),(895,12322780866295170981919),(902,73148498417721920294600872),(909,1035914786183626779),(918,7158165463548002771082),(919,131948911910955),(928,80273610948666),(930,100949106358957323512569887),(931,1950089428668399638),(933,927821796849270862),(934,1245208),(935,1080969473349263407),(936,13893214362),(937,2914918868503522131982),(938,16175128798),(940,15503966415),(942,134156526518476),(943,1085494518957400233),(944,8375632554165831827623),(947,936862535235526815),(949,8264925050529462878257),(950,36573843430029008950460454),(951,1080959577744744497),(954,133606770442421),(956,11437373169657520111647),(958,31133086873890275574669337),(962,15033172027),(963,1044962122311065775),(975,16242180192),(977,207272773689432),(982,1884262),(987,2914878330610391531537),(989,132504104665261),(990,75264635291042613279785112),(991,67404772608979124358602918),(994,8539496118570289373311757392994342),(998,8597223194669492920498),(999,1585401225091489880),(1001,74962293218737005958398120),(1002,5030639293109037827459080837816470),(1011,14315123807345938333762),(1017,34155991682700714220847121),(1021,36574175471422335386771481),(1028,56823682922940828496625711),(1038,16040878247),(1040,133605160050886),(1042,1026942225639678146),(1043,8781650092016033931406),(1046,4464580488031405129753),(1047,1022435325195247754),(1048,3547457),(1049,2398328957551734079502),(1050,3449209),(1052,8781690611216795689130),(1053,34155733468823776722804767),(1055,36574175471427284128694297),(1056,4464634536726706651192),(1057,13872496542763753201752),(1058,34155733468823774910734358),(1060,1080990369305968814),(1062,157786428866640),(1063,36574175471422335722389542),(1064,136905507012792),(1065,3579064711049407315990),(1066,1094496770007425226),(1069,101167352135703),(1070,100617260548135),(1071,1585329197751664657),(1073,11437526296992653131814),(1075,101717040849042),(1076,1445681871819423758),(1077,1771099121151404851214),(1079,136905506832562),(1080,2398346971950243561486),(1081,1121530463808848073),(1082,3514721),(1083,2892097),(1084,3481935),(1085,3579082729848245289008),(1086,15369502876),(1088,107212988186779),(1089,14899970243),(1090,3383607),(1091,4464634531777360658488),(1092,2398346976349900914710),(1093,1876188),(1094,2810143),(1095,3247018808625449877526),(1096,3088727),(1097,3209985700644520189978),(1098,125359158264002),(1099,9150593984536427307062),(1101,8781582520977380950175),(1102,1876156),(1103,136905506881720),(1104,16309330098),(1106,133605092835482),(1107,122060220686486),(1108,14899863727),(1109,1085473625686343855),(1110,136905506963634),(1111,15101190319),(1112,15503966383),(1113,136905507012824),(1114,184170278207502),(1117,100616656593031),(1118,1044962120432017583),(1119,1040432130981970062),(1120,1035913683047817277),(1121,130857387450534),(1122,13208413754460270542886),(1123,16309330130),(1125,16711983288),(1126,1085498366644265136),(1127,3481969),(1128,1040445877024710791),(1129,1441187618644942865),(1130,1116998273120780461),(1131,8781650092012006416455),(1134,2028404384168011861222355525255174),(1135,1071952929722843274),(1136,175934544551992),(1137,10551929466763308425241),(1139,1117015867454570701),(1140,13872496542762075086873),(1141,108202661326189092844003375),(1143,1441218405574565936),(1145,1441214007528095791),(1146,1441272834889883704),(1147,7084261359569871495198),(1148,8412715212191110332610),(1149,14765433011),(1150,15839494325),(1151,932341341543014542),(1153,13577794533529928466480),(1154,1085497268072161425),(1155,14899765402),(1156,282280555201983913344918634514),(1157,4464634531777360658457),(1158,1693481561116835896),(1161,3247018815222519644185),(1162,1040449725315760270),(1163,68916963067816319242567830),(1164,8191291231262544814215),(1165,14352192925980401221638),(1166,8412715216039937900698),(1167,3579064710499651502097),(1168,1116998273120706712),(1169,13872496542762007986201),(1170,75264635363109006095352008),(1171,12618009843415447429145),(1173,71938244396500788295458962),(1175,1094496769738989718),(1176,1585320401323089945),(1177,16376406204),(1178,136905573990569),(1179,999917328870744214),(1180,113650833950840760916516920),(1181,3247018815222519644182),(1184,806231205188165770),(1185,1288077324264357913),(1186,1071983718934585510),(1187,999920077649854668),(1189,1085473625216540847),(1190,74962256325246109491724454),(1191,3579064714900986707990),(1192,710650429112027053534472577049),(1193,1288061931101593622),(1196,1950157048700657686),(1197,2066283061724846440470),(1198,3247018815222519611406),(1199,3247018808627060531226),(1201,8781650092566125264911),(1203,124531166327372423488872504),(1205,193528878342232),(1206,1288077325875011598),(1207,68009973379528992255787142),(1208,4169401058206027432006),(1209,999917878962176135),(1210,4787153802823830214726680507973770),(1211,1585329197751697487),(1214,111225344855148633803726895),(1215,8486331036855090659496),(1216,1288077325875011610),(1218,289712427268365160154757873716),(1222,8781690634858376126599),(1223,1121530463808970968),(1224,136905507045596),(1225,9187573053174482272450),(1228,4464634540575601393744),(1229,3579082725451138416654),(1230,1121530462735163576),(1231,62265509529861168162095130),(1232,3579064711052628901902),(1233,193528878342224),(1234,3579060207452397232153),(1235,11437373169657520209951),(1236,16309387477),(1237,36574175471427284195876889),(1238,4464580488581832212536),(1239,12655457293009133510712),(1242,2271889873848535090615370251567138),(1243,75264487735107721721610434),(1244,122059347435547),(1245,122060555247643),(1246,9187541523577433555138),(1247,176478126538832),(1248,968389381022015641),(1249,8892402629996455788717),(1250,1085498367919333552),(1251,8892402614601480544361),(1252,133605831139541),(1253,133605830860978),(1255,103375628089503363965288518),(1257,3579082725447916797974),(1258,1949911),(1259,12618036865563303231567),(1260,1540347076943732806),(1261,8191345273908451557514),(1262,1121502422705299632),(1263,134156593627341),(1265,15839207605),(1266,9187505488733100589209),(1267,1094496770006950035),(1268,136904768413877),(1270,129757137445021),(1271,1121523865061089449),(1273,16376365229),(1274,130307027779789),(1275,127008828539047),(1276,127008828088479),(1277,71939498914724234011033742),(1279,9187573055923261432008),(1280,9187573055373639614641),(1284,134156727894231),(1286,999920077649633427),(1287,103916064104594),(1289,1117025214175502509),(1290,1585333595798167632),(1291,8781650092007912693775),(1292,8781695141206782566535),(1293,1121523315305160857),(1294,1949903),(1295,1892559),(1296,4169432588351825379376),(1297,4169432588351825117201),(1298,136903694680245),(1299,75264635345095707097440450),(1300,2066283061724846432270),(1301,133605428265141),(1306,8191327264457945694343),(1308,1441187618846277661),(1309,8781650092566124830859),(1310,123615100291544634567647238),(1312,122105197422654854925770786),(1313,8781442908838572466311),(1314,240186967199489090452912824335),(1315,71939277553795349765021835),(1316,134155184021661),(1318,4169401058206027431950),(1319,8892402629995650326701),(1320,8523422699330979029146),(1321,8412715212190976065690),(1325,131957301805227),(1326,8265082710607321956496),(1327,873796744135131270),(1328,1094498968359321746),(1329,69521425950599287017750662),(1330,133605831139506),(1331,1094498968694866066),(1332,16616688737389691836617105506075492358),(1333,1040432681274695830),(1334,69823878766432928203858114),(1335,73148498413213370851410054),(1337,15369437304),(1338,115),(1339,1441187618913443865),(1340,71939609680763667063554191),(1341,13557293213),(1344,8486511180284925698087),(1345,73450656256797614804582554),(1347,1049465171377447046),(1348,1035947225669755014),(1349,927828394320977935),(1350,12322888959833724805134),(1351,13577312602188029632529),(1353,12617969311018801094687),(1354,927828395126538267),(1355,1080950782457413659),(1358,1121502422369714342),(1360,98967590600762),(1361,71939498793112749145948328),(1362,824256600088977543),(1363,1085464278964977830),(1364,72844938756707060769087634),(1365,4464634536726975152184),(1366,71939609680763667063554182),(1367,130854300278953),(1368,1080977169931051089),(1369,9003105614084372316335),(1370,36574175471427282584936465),(1371,1085494518353567920),(1373,106113542864912),(1374,999914579822854282),(1376,16175194339),(1377,136905507045564),(1378,134156526256300),(1379,36574175493945280184918033),(1383,13577348635934797389872),(1384,8302025740549866750146),(1385,914317596245057682),(1386,10604142622),(1387,596756016009306079611686912194),(1388,16241639454),(1390,1294366),(1391,9187577554575019221164),(1392,75264487744095128357609640),(1393,11843656434180394975280),(1395,1116976276444995642),(1396,1121523865061171383),(1397,1008923974476701785),(1398,1117015863091470423),(1399,86871888846983),(1400,16443400371),(1401,873790147602374790),(1402,1117015867252736089),(1405,106115221545133),(1406,1089972277175812262),(1407,1071984816164249742),(1409,1121522216330772632),(1410,122056126210131),(1411,8855364996965891448886),(1418,132507124932784),(1419,101167351849095),(1420,75264635363083714307678358),(1421,4827783005190447963240506927964294),(1422,71938244396500787288752267),(1423,1949855),(1425,58639691477383589835980938),(1426,8265069165717538734161),(1427,8191291231260732743815),(1428,1117019159009247337),(1429,72543851081002966320513192),(1430,2914801762269296582678),(1431,124806650757288),(1433,8412526040113757872262),(1434,8929151952371149840465),(1435,869298094524981417),(1436,13872496542763753201720),(1439,8818584120807644610764),(1441,75263934283211826116313222),(1442,1040432681274720431),(1443,589329282504815960585776996486),(1444,1504317179809021966),(1445,1121521114201645228),(1446,122608969900166),(1447,133605092581515),(1448,810742502202212376),(1451,242),(1452,123160268374094),(1453,1288072927291629590),(1454,2398328957001978265617),(1455,8744797145060078903469),(1456,1753174),(1459,8781582524825738797191),(1460,1121530463808970936),(1462,1071953480082833423),(1463,1099011914708263090),(1466,123709823795354),(1467,16175055023),(1468,136905506914492),(1472,87421510402190),(1474,7896026205551489368087),(1475,1013431976714698841),(1476,9003105606936741445811),(1477,133605830877365),(1479,1121528261228535980),(1482,564568668182832003253041381529),(1486,11142189240628413808657),(1487,1441218405574606903),(1490,11806461178466844139537),(1494,106394622792065170369339409),(1495,15237406969485557424159),(1496,3210026235790281293849),(1497,75264635291046463315312792),(1499,4868209151533800008629313022902289),(1501,34155733486843122430738479),(1503,289712426013869455805281026054)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready0 : fits4 (runProg 6 (evenMask 217) (s2400370,get4 s2400370 0) prog0).1 delta0 = true := by rfl
set_option maxRecDepth 65536 in
private def bank0 : Store4 := carry4 6 s2400370 delta0
set_option maxRecDepth 65536 in
private def prog1 : Prog := (q (q (q (q (q (q (q (q (q (w 0x6bc0d982651629 0xfcc1e48a8307f2 0xd541ac84070aae 0x134434186750882) (w 0x241c24e84a3095e 0x14cc02183928153 0x15342d385ce8087 0x10c2b682ef12fe)) (q (w 0x2b740af80f1090e 0x19e443c869b0e8a 0xd64354844107aa 0xe74360840706e2) (w 0x241c265805b073e 0x222c1ca86d91716 0x10645b080a90922 0x5c02287ad081a))) (q (q (w 0x15b2021c4e30876 0x10c054c1a7034a 0x15420c8b6108be 0x2e2c483801700ba) (w 0x5c5bb84e316ae 0x1561f683c88087 0x89e02f80570bbd 0x4d2132c1f306dd)) (q (w 0x164a09ac43d0276 0x125a062c0c3018a 0x1104268840d0946 0x182c30386770d06) (w 0x4ec56e807f02aa 0x14c147c12500be 0x155c3d6840706b2 0xa6e22f8043002e)))) (q (q (q (w 0x89c2038359051d 0x117c14d80530f5a 0x89e02186d916c2 0x1a34308815315b9) (w 0x119c3a6428f89a2 0x245c06880f9051e 0x17c24b84a3095e 0x299409a88c7033a)) (q (w 0x132c11380a50832 0x2d5c27180c5024a 0x10e00b8b770086 0x2962ab83f91475) (w 0x237a07cc39b08e9 0x4d60e780990abe 0x75a113c13b0cb5 0xe7424b41d78b3e))) (q (q (w 0xce419a8450851f 0xacc07882ee8537 0x6940cc819d06ae 0x3fc20d41a58352) (w 0x185c11b88688353 0x3e619b80f8866b 0x193a147c28f128d 0x1bcc5c243378486)) (q (w 0xfac25983f0868f 0x251a1b7c3f706af 0x67a1b8c34f082e 0x13721c2c4e311a2) (w 0xa6c53643898922 0xbac46543919042 0x2982175c1b5035e 0x5619d8339002a))))) (q (q (q (q (w 0x297a1dbc17b0dc5 0x2fc35043e58206 0xfde277892487d7 0x149a1fcc2550455) (w 0xb1c2f2440584aa 0x4260bb8108882b 0x2b7a20dc57d0641 0x74c52144298a5a)) (q (w 0x1146341832e8877 0x1fca22ac2bf0f89 0x20ca23ac51f0486 0x1922243c0770486) (w 0x7bc50044e78bfe 0x14ce597861889f7 0xf1a29fc51d0d49 0x152c1a983c78676))) (q (q (w 0x162644589910b36 0x85610a83470e4d 0xd1e2cd88730b11 0x241a2ddc88d088d) (w 0xb411445df9102 0x22d4546402d954e 0x1f844088b3500ee 0x1ce437387ef1036)) (q (w 0x195e03b81568c33 0x196e03b824310e1 0x20ca272c4e50a35 0x41c51a451b80de) (w 0x1fc1df469b898a 0x1a8e57183208d43 0x8720d4c4bf0351 0x2b432946a983ba)))) (q (q (q (w 0x139c08b442d885a 0x77453444e78c2e 0x87c058804f004e 0x17d40ab81550442) (w 0x293a013c2830c22 0x1aa430f404f8a9a 0xc84013831e8163 0x2b40a940279062)) (q (w 0x1ea056c0d3022e 0x11203dc8310bea 0x3458e40d395d2 0x187e1ed89be83bb) (w 0x20d432388f51245 0x194e165860b0c0e 0x181c41a86471271 0x191c4b346a98c16))) (q (q (w 0xa241f089848d67 0x135426885210856 0x20d443a85b30b62 0x185c27386490c9a) (w 0xf6c4d042898596 0x25f417e83f487c3 0x1a1c41888cf063e 0xf6c11b84d50d1a)) (q (w 0x1664319827087eb 0x148633a844289cf 0x227a319c6b5081a 0xb44156446988d2) (w 0x1b1609588928d7f 0x7f400280931635 0x51c18b409383f6 0x1b1e3c386d883f7)))))) (q (q (q (q (q (w 0x1d4a2a5c54b128d 0x125c5298395024a 0x22542e946d19106 0x1e4c35c87188daf) (w 0x152c2e746e78f56 0x1bb6230836c8a97 0x15a2379c52b0dad 0x2bfc28946f98486)) (q (w 0xebe2ec894d075e 0x15da289c2d5166d 0xdaa382c5290aaa 0x279444f402f805e) (w 0x12ac4bb87e48e43 0x147454747238946 0x1d960d88b8e8e73 0xba0f0c1e11369))) (q (q (w 0x1c1411585150706 0xbe2ac85290392 0x273a1c1c06f02a9 0x19cc22084270afe) (w 0x145623084d4884f 0x82294c5c30ee1 0x2cc220833f081e 0x1a0c2e286650cea)) (q (w 0x1052010c35909aa 0xc7c18e823b047e 0xf8c1f387e68167 0x125c569849a8477) (w 0x1e8415f8788867f 0x6ac2a687d287c7 0x87611b821c87cf 0x14e201dc1df0075)))) (q (q (q (w 0x17c44be41df871e 0xd9417a8626881f 0x14e630e831e882b 0x1fc20a82f305f2) (w 0x23ca30ec2370aff 0x1654555440f881e 0x1c1633a89268ce7 0x8d403a886911a5)) (q (w 0x1e1e1ca89b88ed3 0x16ee07385bb12d9 0x42a1dac8250769 0x442085c46d08fe) (w 0x42c2de47918492 0x2ac459287f88217 0x232c16f8b028b7b 0x1ea632085d08f4b))) (q (q (w 0x27523d5cafb0025 0xad433947af8bb2 0xb5c3d78af50f56 0x175425187a90f56) (w 0x19ce44e85130ba2 0x1efa3d4c48f0b19 0x2cbc12581c505aa 0xc3c2e583c70f52)) (q (w 0x71406a47ab8616 0x1f062ec824b0f5f 0x176455183230025 0x222c3d583288647) (w 0x1f04187830b0646 0x1efa194c673061e 0x71416a8505078e 0x172418583230496))))) (q (q (q (q (w 0x2d42125c4f1061e 0xb5c2ce8203158e 0x4c117825304a2 0x2d5a101c5d91546) (w 0xb3c45582518eea 0x13c42a385130406 0x19a101c3290496 0x163c21a85c7019a)) (q (w 0x4400681dd16ae 0x5740c484e30362 0x1764122820d0452 0x19c260809c80cf) (w 0x914106822902ba 0x20fc3a540678bb2 0x17432286f10cb2 0x8a4033808d0106))) (q (q (w 0xad416b82a5039e 0x102c2a68b5f041a 0xca41018afb048a 0x1afa033c2ff0bb2) (w 0x180c08d408384e6 0x19c16c8afa811b 0xb8405340cd8376 0x46e3cf80cd0a26)) (q (w 0x46c18587c1014d 0x2c6403340a7819a 0x29c156894b0522 0x19c053411b859e) (w 0x112c08f87bc80cf 0xc9c03382310b4a 0x29e0fb811b059e 0x33416c87a50025)))) (q (q (q (w 0x12fc03387c1014e 0x13ec57e4013819a 0x4c036406783ce 0x29e1ef83be80db) (w 0x33623080db0889 0x157c45780130bb5 0x5763d78aa28237 0x2d0a08dc11b080d)) (q (w 0x34c0dd817300ba 0xb642ad897f03da 0xc436c8039008a 0x21ac39840318552) (w 0x176a069c7f90ed6 0x61c0dd40318062 0x166c12e41dd8072 0x277408e8afd0407))) (q (q (w 0xc40ee804505b2 0x2bbc24e411d8db2 0x227c08584d901f2 0x232c0bf81730b36) (w 0x9e405f804505b2 0x2a7416c811d0b82 0xc636c8031008a 0x1b5439481ff0c09)) (q (w 0x1bac1b38716823b 0xe5a0eec70f0d92 0xac416c8b570eb2 0xc602282d90062) (w 0x101a08ec5b70239 0x2772018c11b0062 0x77208dc30f04ae 0x88431585f30cd6))))))) (q (q (q (q (q (q (w 0xc4028804483bb 0x83625c806c8063 0x4c36c803916b1 0x176a009c0310972) (w 0xeb42ea4031903a 0x92e22f8842848b 0x134212bc8a91579 0x1fc013427988be)) (q (w 0xb3e1ac89d88523 0xc7216ac6b70c15 0x1520a2c117028a 0x13c40cd40558aae) (w 0x110c39187ec8337 0x191c326867510ea 0x7b428381de85c3 0x2a7444f885100a2))) (q (q (w 0x130c58f804505b2 0x2d5c01888ac83bf 0x18cc49143238986 0x142c194c5950b26) (w 0x1e4a1b3cb1f0a1e 0x1e2c3ca879d0512 0x2d8406883668817 0x28c16581050286)) (q (w 0xab4078874d03be 0x2d5c155832305fe 0xca6194858e86cf 0x50c165836709c6) (w 0x2d843a6832305fe 0xab4068810501e2 0x2d5c0ef80a30556 0xbbc01889ca86cf)))) (q (q (q (w 0x2d5c0ef84c303d2 0x10d608a85a906ce 0x10bc2cc824103c1 0x45c16283010483) (w 0x1e6c3ab831d0642 0xdcc0518b570af6 0x8141438240858b 0x1cfc18e8321022e)) (q (w 0xe9c2d982c50b8a 0x20c430186b50b62 0x2d5c2bd867d0cea 0x1e12120c3730146) (w 0x22c436c840b1556 0x165425184ab0eaa 0x110c20685910936 0x67c09d86c10482))) (q (q (w 0x28c261857b09da 0x3ec0808367056a 0x10d4159810516c2 0x138c27a8b5703be) (w 0xacc0828b610652 0xd9c15a8b57086a 0x20453d818e81f7 0x1174579815f00b6)) (q (w 0x138c499841f03aa 0x272c14983c70b22 0xacc0f482ef0b42 0xd9c5ab81df0986) (w 0x4140a180fa8103 0x16a408a808101a2 0x117c3c285fc8103 0x18fa07dc5a916c2))))) (q (q (q (q (w 0x16d420c841d12e6 0x2d5c22c816d01f6 0x138a08ac0f10986 0x63e53284190a1a) (w 0x2d5c2c989f909c5 0x1654018858e8483 0x130c33a86b50b62 0xacc08a8367056a)) (q (w 0x2d5c040874d01e2 0x2aac3aa87f88063 0x128c4fb858f0b2a 0x16c0b6849d066a) (w 0x2bcc0d2815f00de 0x130c0e881d50db2 0x6e42d482b503be 0x1dba02dc0f10566))) (q (q (w 0x73c24a832100aa 0x6640af81691062 0x16c4113809b0d7a 0x163c1ac8595080e) (w 0xd5402d84e30f5a 0x107c20b80310882 0x2d841208339081a 0x15b40d98115031e)) (q (w 0xb6c07882d10566 0x28c26180810e9a 0xd9c15a8b5703be 0x1a0c49886e68063) (w 0x116417084430cea 0x34420388b316c2 0x106425184ab0962 0x156c2aa8501081a)))) (q (q (q (w 0x138c2c889f30566 0xc8c2b6874d0bb6 0xb4c16f88ad0b36 0xad401882ff05ba) (w 0x2d5c26181df06ce 0x16e3c581308063 0x20600d81410e7e 0x46408b82f50092)) (q (w 0x180c18e8157015a 0x110c33e88310c22 0x4c204dc0d91276 0x12400d81410e7e) (w 0x2b408c811705ea 0x1844301815302ae 0xbfc2d888870d7a 0xcc42c885950b36))) (q (q (w 0x2d5c06c809b081a 0x20200dc03115ba 0x46408b804705ea 0x344417815302ae) (w 0x184430180ad0566 0x7a42d888870d7a 0xa542cd82ef05fe 0x299420c85910b2a)) (q (w 0x2d5c051801b16c2 0xad43a6803115ba 0x45610680448103 0x2254147414185b2) (w 0x138c0cf836306c2 0x1a7c410829b09da 0x299420c84bf083a 0x14ac44a415f96ae)))))) (q (q (q (q (q (w 0xcec271819993e6 0x166c5a588b309de 0x11640af8143115a 0x2065ab81410102) (w 0x214445687cd09c5 0x6960408b570283 0x50c00dc2cb0035 0x28c17f874d16c2)) (q (w 0x159a0eac1a5022a 0x8bc20186d90c2e 0x16c435e88310642 0x138c2c884590b2a) (w 0x754532841902be 0xbfc08a80a30596 0x2043a68b57034a 0x12fc3aa84e2834b))) (q (q (w 0x2d5c00d8b6114ca 0x50a00dc74d034a 0x28a0eac45902be 0xbfc0ea801b022a) (w 0x214429288ac8037 0x2d5c04081a50036 0x2d5c16f81408037 0x105c2c840818036)) (q (w 0x2d1402541418b3e 0x8dc39741a58972 0xaaa0eac2230442 0x138c00d81a513ee) (w 0x7a618486d483bf 0x13742c283f115a1 0x2d5c1a4847d0eba 0x12e425584ed0676)))) (q (q (q (w 0x221c1d48b86841b 0xbf42ca858511f2 0xd4c2a885d5096a 0x12e425584ed0676) (w 0x11f456b820c8443 0x2d5c25584b90442 0x7aa106c4ed0676 0x294c19f8887017a)) (q (w 0x16542c282fd062a 0xd4c2a885cf0baa 0x7ae276833b112a 0x83422c815f01f5) (w 0x28c16d82d10ada 0x5040ef82b505ae 0x6c04082ff16ae 0xa1c3ad81e082bf))) (q (q (w 0xc8418e85b30c2e 0x199c41888350db2 0x1344068868d0d0a 0x12442518b6106da) (w 0x16443ae84190926 0x80427a84eb0b2a 0xd24271875502be 0x8340dd81eb06e6)) (q (w 0x28c16d82d10ada 0x77c15a801b05ae 0xc404082ff0282 0xe0c1e8420196ae) (w 0x251c092855b06ba 0x1d7435485850936 0x2aac42084a307aa 0x6ec0f583490402))))) (q (q (q (q (w 0xad416b80a3041a 0xc456e808105fe 0xb442b6875502be 0x138c0ef801b05b6) (w 0x8b20afcb570282 0x1640fc822f0a36 0x2a9406880eb034e 0x176402581d10cce)) (q (w 0x28c2b6820d02be 0xad416b82db05a2 0x2b7419d84e303be 0x20417f801b0062) (w 0x15da0afcb570282 0x14740ac8b330492 0x1cb415583d50ace 0xad426a832f0b5a))) (q (q (w 0x19d44d786830d6a 0xce42c784f30b2a 0x6ec2c9848f0bb2 0x299404082ff01f6) (w 0x101c00d804b154a 0x12e403680a30982 0x77e5ab815f1716 0x3441ac86670f59)) (q (w 0x101c0ef84430882 0x12e402584c101f6 0x103404082ff0036 0x57c5328b610b26) (w 0xd6446241df96ae 0x22bc35a84070d22 0x6e428f81bb0b5e 0x159c3d68043056a)))) (q (q (q (w 0x2a9433382ad0566 0x20417f801b16ee 0x29945b0858f0b2a 0x1da20f5cb5702be) (w 0xc456e82b510ba 0x1b6404080450146 0x11020fcc1df03d6 0x19f434c87690b56)) (q (w 0x1cfc15782910372 0x15fc3c5879503f2 0x2b740c181e9046a 0x103417f801b0062) (w 0x20402280a30b26 0xd640ef81eb0db2 0x57c5328b610f5a 0x1e1c26841f996ae))) (q (q (w 0x21e434181550782 0x19f433c86750c22 0x7e40dd80fb0882 0x103417f87ad06b2) (w 0x57c5328b610b26 0x2b7403f808116ae 0x77c0f586d90062 0x5544dd83c083f3)) (q (w 0x19f433c861110f2 0x155428842018882 0xcbc2d685670a3a 0x270a110c6830d6a) (w 0x15543af856d0a9a 0x20ec1de856707aa 0x554092849d072a 0xd5411086070cca)))))))) (q (q (q (q (q (q (q (w 0x1fc5ab8b8b0402 0x63448281d48403 0x1a3415785f50372 0x171c55584d1056a) (w 0x80425188950962 0x165417f81bb01f6 0x103419c858f09e6 0x57c5328b610b26)) (q (w 0x20402280a316ae 0x1b640188add00fe 0x7560fc81df03d6 0x13720fcc0350b61) (w 0x7e422c843f1692 0x1e54148866d0d7a 0x8d42bf873f0f16 0x754255818303d2))) (q (q (w 0x6c0188add00fe 0x2d842c7859505fe 0x28c5ab815f14ca 0x7ac36c8081008a) (w 0xab2100c1df01a2 0x12ac1f884dd0242 0x9062a685668447 0xbf441885d50c2e)) (q (w 0x16c4443856d0d7a 0x2e2c42d82b505b6 0x7ac36c80a30b2a 0x804203822301f6) (w 0x13cc2c9833901a2 0xbfc00d81410b1e 0x1145ab815f14ca 0x2aaa124c08103be)))) (q (q (q (w 0x3ec12484a3006a 0x80420382230376 0x50417f801b01a2 0x163c279859514ca) (w 0x2d5c0af85930672 0x7a201ac08103be 0x1b641f783ed176e 0x60c1fd876e8403)) (q (w 0x80420381d5165a 0xc456e82af0372 0x163c27981410036 0x2d5c0af85930672) (w 0xd404080450146 0x8060ef81eb0db2 0xff41f781d5080d 0x80415a8b5d03d2))) (q (q (w 0x13cc0a0803115ba 0x57c2c983390b1e 0x20402280a316ae 0x77c0f586d9006a) (w 0x20d422c81f88403 0x75430584ab09ba 0xbfc0188add16b6 0x57c2c785950102)) (q (w 0x7ac36c803516ae 0x7e20eac20103be 0x3ec22186750d6a 0x6c0ea84070446) (w 0x13cc2ca814105fe 0x164c20683390b1e 0x2d5c0af8a6516c2 0x75601a808103be))))) (q (q (q (q (w 0x1844528896302ad 0x24ec2ad867d024a 0x6ec07d80430886 0x13720f5cb6105fe) (w 0x7ac0fcc4ab023e 0xe1c36341eb81ea 0x18441108b5b06d6 0x10c221867d0cea)) (q (w 0x101c0fc81bb01f6 0x3d45b082ff03d6 0x6ec07d866283d7 0x233c48141f996c2) (w 0x195c32d860d05fa 0x101c0f485670486 0x12ac1f883fd07f6 0x7540f583d503f2))) (q (q (w 0x77c02280a3006a 0xbfc00d803115ba 0x165453281410102 0x103419c858f09e6) (w 0x6e5ab815f0b26 0xd4c56088cd068d 0x27cc1d9856f0aa6 0x166c4c881411116)) (q (w 0x2d5a018cb57115a 0x10345d740358282 0x2060ec8712808b 0x2920a0c55902b1) (w 0x12fc42a40a58982 0x57e2cd858c82b3 0x12ca0eac55f1135 0x155c1f941d9869e)))) (q (q (q (w 0x7ae2af8a4683bf 0x6a2100c4c1044d 0x157421d41a9800e 0x88e208828e8443) (w 0x1f52113cb150769 0x156401642498ab6 0x78627481e0805b 0xa22017c24f005d)) (q (w 0x16a4021428788ce 0xa261698ae08087 0x14e2147c4bf0721 0x138a14ac075046a) (w 0x1064532845706d2 0x54c5b080d1097e 0xd6a159cb571302 0x13dc0e08523108a))) (q (q (w 0x186c1cc80b90546 0x1f9c312869d0ce2 0x109415d86550682 0xb161bb84d1094e) (w 0x269c2d88023177d 0x25b2011c0490ef2 0x2872098c1310092 0x2bc27342d38abe)) (q (w 0x45c14f8281085e 0x118c06d82c311d2 0x1ad433e863d0c06 0x117c1b642d78cea) (w 0xc2643a832e85c3 0x24cc2e9896b0375 0xca62d885950647 0x1c067812308b2)))))) (q (q (q (q (q (w 0xc5a198c16101de 0x21d4198833582c2 0xc84324864d106a 0xbfc18c822f03de) (w 0xc6419a43318356 0x71c11243358356 0x21d419441c7812a 0x2e94324864d106a)) (q (w 0x3ec0f481c70db2 0xcc419a816d02d2 0xd400281ab03fa 0x6c36982ff057e) (w 0x25d442f8240838f 0x48c32688e710ea 0x3ec0f480cf174a 0x5b40b481610376))) (q (q (w 0xbfc0778007000a 0x16543e74217842e 0x5b422c85b10376 0x1934091883510ea) (w 0x84c18e80cf0c92 0x159a120c2fd062a 0x1eb45098359109e 0x1d9c0dc81d3080e)) (q (w 0x120c0f9838b006e 0x5b406780fb0246 0x1c21e809502c2 0x16c204ac2ff01de) (w 0x5a422c8269013e 0x584067409f8246 0xc843248835013e 0x25436c8217045e)))) (q (q (q (w 0x71c176856d0482 0x3bc0038319087a 0x1b4c17f82bf006a 0x217c2b340958036) (w 0x165425a89df0376 0x192441a88950b62 0x3ea04fc64d10ea 0x2aa42b340cf82da)) (q (w 0x2e9419086d90486 0x6cc1a98551013e 0xf401f81e90ada 0x1c04a80290082) (w 0x1b4c15f800b006a 0x10f417f80cf0036 0x7a404f831c8053 0x16842eb816905fa))) (q (q (w 0x6d4005889516ae 0x1eb44688406807b 0x24aa04ac48b07ea 0x1b640b48ab304da) (w 0x12740b681bb012a 0x159c01e83b3075a 0x130c44a835313be 0xafc00580070632)) (q (w 0x6d40d6801b0da6 0x6c40fe8b570b42 0x1d543d6403d800a 0x130c4d7844106b2) (w 0x78204ac43d019e 0x16cc183873f06b2 0xc7419086b90882 0x1a144188675106a))))) (q (q (q (q (w 0xc8c04fc68d0d06 0x29ec04080950b9a 0x158c37d84070742 0x10f406780050aa6) (w 0x2d5c2d0827b0362 0x134204ac3730692 0x12ac04081bb013e 0x173c20383130946)) (q (w 0x9ec2b186fb0ba2 0x27e1b98b570b42 0x90c091c1690da9 0x1a3441883210d72) (w 0xe8453d8081065e 0x75436c41c7880e 0x74e1908617045e 0xe8c0eac6550b01))) (q (q (w 0x134426a832d0856 0x218c22083a70b62 0x221433a883510ea 0x74c32386490c9a) (w 0x25c1af80370372 0x159c0b681bb038e 0xdcc0208095013e 0x1644206803d0692)) (q (w 0xa40d885a103fa 0xbfc01a82bf019e 0x6c369843d16ae 0xe12014c0ef000a) (w 0xcbc26a840707aa 0x1430b864d10ea 0x12044c74035800e 0x101a01bc59b13fe)))) (q (q (q (w 0x12bc1fa8031070a 0x1401a82b50e42 0x22c436c800b000e 0x138c01b85670986) (w 0x22842cd8591115a 0x664597403796ae 0x116417188b31436 0x138c0b681bb006e)) (q (w 0xa4456859b1142 0x9aa014c00b16ae 0x263c55b83230526 0x159c34189ff16d2) (w 0x118449380350cea 0x166c369874d057a 0x1b64206831905d6 0x130c5ab84e31162))) (q (q (w 0x191c22c8520806b 0xbf4018831d09ba 0xd40dd89330956 0x22b42cd8591081a) (w 0x36c00584c316ae 0x1b4c014874d057a 0x18c430a40318036 0x1e5413888310c5e)) (q (w 0xc1418383030d7a 0x16540408923110e 0x16440c880b90266 0x1034150829f0936) (w 0x5c4221888503d2 0x15ec25589af0d66 0xaf406d84c316ae 0xbfc00d86d30e9a))))))) (q (q (q (q (q (q (w 0x10f401480310286 0x5140998080806b 0x128c41886030936 0x1b3c55586bd081a) (w 0xaf406d84c31246 0xc74178829e806f 0x19f416b88310c7a 0x16542c8840d0886)) (q (w 0x50c01a81bb006e 0x36c15e803105fe 0x2d5c2bd80290e9a 0xa600d86d3087a) (w 0xdec0d1878b0ca9 0xbc413f83a30856 0x16c42d9819103b6 0xa8414f84d1074e))) (q (q (w 0x19d431e86830d6a 0x10f40fc84430cfa 0xc6102845f0996 0x1d0401ac91b0bc9) (w 0xd432f40378e7e 0xd601b85c50eae 0x8fc01bc16903d1 0xc140b08080807b)) (q (w 0x20042e28794812b 0xc740188320813f 0xafc221867d1062 0x17143c5403188be) (w 0x10ac4c240b98f92 0x134426a83750746 0x20d443a84410b62 0x191c324864d0cea)))) (q (q (q (w 0xf401a40cf88be 0x33c18e8321040a 0x2e404f8b570af6 0x17ac023819e806b) (w 0xe8c3d6865d0a2e 0x13dc1aa83750a3a 0x16cc26884d50372 0x20d443a829d0882)) (q (w 0x165c14088850cea 0x221c32386490c9a 0xd40d08095063a 0x36c07080e90e9a) (w 0x2d5c206841f0062 0x117c15f80b9013e 0x2041818740806b 0x88c24d81330272))) (q (q (w 0x16544438aab0946 0x2d5c22f80350b22 0xbfc15f80290986 0x2a201ac01b0da6) (w 0x2dd411185a10272 0x12ac4418b570b22 0x26bc221403d8986 0x1d340a180db008f)) (q (w 0x12ac01e840d02da 0xbfc15f80350376 0xa400d86d3087a 0x20c44708b78806b) (w 0x249c1b6867d0922 0xad40dd874d01b6 0x214422c847b13ca 0x1b041a4852b1166))))) (q (q (q (q (w 0x103420f819f0276 0x54450859109c6 0xa401a88ad0b36 0x130c00d86d316ae) (w 0x138c4f984288053 0x2d5c456859b0d86 0xdec0ea40359116 0x1b3c2d9829f0856)) (q (w 0xe8c01a82ff0586 0x1ad426884d50946 0x19f433a863d0d06 0x28c05c809f124e) (w 0x6c36980db0052 0x2bc484403d88c2 0x45c14f80cd06f2 0x180c31e86750232))) (q (q (w 0xe8c21286bd0d6a 0x16544208aab0b62 0x15ec17f85910586 0x36c05c809f16ae) (w 0x1034230801b0da6 0xf4206886f012b 0x12bc390403d96ae 0xb9c01a80151142)) (q (w 0x1d32054c01b16ae 0xa4051803d02d6 0xa601480a3009a 0xb5c17b863d134d) (w 0x25454989130cfa 0x6c3698b570af6 0xf62d4802915ba 0x174c249849106d9)))) (q (q (q (w 0x13622f8b570b22 0x166c01a80a91765 0xb0c01e40a996ae 0x33622f8aaa807b) (w 0x3342ca8b6f0099 0x2b740738b5705fe 0x128c00d86d30052 0xc9415a84ab0376)) (q (w 0x124424786ec809b 0xb9c2c8874d0926 0x39c5ab804d0b36 0x6c369802915ba) (w 0x702026c4ab0376 0x16b40f484f700ea 0x16540c086230546 0x16443a685e9016a))) (q (q (w 0x25401282b90582 0x49c011873f081a 0x254c54984450252 0x19d441a898112da) (w 0x1a0c34286110c7a 0xbfc22f84d10d1a 0x6ec040804d0152 0x15ec25184ab0962)) (q (w 0x39c05c843d16ae 0x6c369802915ba 0x101c260849a8047 0x39c4c08657024a) (w 0x79400082c4809b 0x129411d866f0b62 0x2a4c22284d109aa 0x17bc33b86830b5a)))))) (q (q (q (q (q (w 0x1343058607106a 0x6040bb81e90102 0x2e404f8b570af6 0x1b4a000c45f01ce) (w 0xbfc22f801b007a 0x8ea01ec023006a 0x135403984a50bba 0x1844341896d09a2)) (q (w 0x49c33e86750e7e 0x24ec221812b0252 0x1654000409581ce 0x20404a840d0b22) (w 0x1d340c0817703d2 0x1b4c5ab845f007a 0x2b7405c809f0036 0x8c01a82ff0052))) (q (q (w 0x1342ca82d48003 0xa456e8b570b22 0x1d34161818703d2 0xbfc00081bb030a) (w 0x6c3698023006a 0x110c09582d6807b 0x20401e840d1276 0x6140bf874d0286)) (q (w 0xd417f80010376 0x1b4c56e80e70046 0x10f45ab857b0036 0x118c04d40018052) (w 0xfc424384068047 0x116456b84dd0ace 0x1d340c181e9008e 0x12e4255888b0046)))) (q (q (q (w 0x103420b80310376 0x2b740738b570672 0x6c36982bf0052 0x251a018c0010146) (w 0x125c26e83a907e2 0x12e425581790bbe 0xa422c80fb0286 0xc42c8859f09e6)) (q (w 0xd65ab85a9087a 0x940c8827f11b9 0x8140ed80b70092 0xa8414f8a93088a) (w 0x19d4190898112da 0x1ad441886110c7a 0xd444385b10d7a 0xafc01885910b2a))) (q (q (w 0x28c05c809f16ae 0xa456e80e70002 0xcca018c01b0da6 0x1c840dd85670ea2) (w 0xad43a6847f16d2 0xc8c17e831d14ee 0x19f433a88310d06 0x39c49d8443024a)) (q (w 0x15b201acb570b36 0x1b5c4c982930426 0x227c45989350a56 0x138c206803508b2) (w 0x166c00a88a10b22 0x28c01882ff115a 0x6c5ab86d315ba 0x2cfa000c0010052))))) (q (q (q (q (w 0xfc0fa40298bb2 0xd647b87268063 0x1cc418e887704f1 0x12e456b403d8e56) (w 0x12f41ab84dc807f 0x165420c8590808f 0x1ad404ac5b1009b 0x26e5ab800116c2)) (q (w 0x13d4054c4e314c9 0x188414e821b0382 0x2d842bd86130bce 0x2d5a067cb570002) (w 0x2a60008b610152 0x157425f818f0455 0x33c11986d90152 0x34406e80e300de))) (q (q (w 0x181c442815302aa 0xc14183822f0136 0x45b0831d0642 0x20d404a409b96ae) (w 0x45b0809b0c92 0x221a04ac79516ae 0x45b08303009a 0xda40cf404d96ae)) (q (w 0x13404a87708137 0x2f40cf40958036 0xa3c52988f9073a 0xa6c22984e306c2) (w 0x1064532869f1042 0x2d8445081d7097e 0x2db2054cb570002 0x116405440cf845e)))) (q (q (q (w 0x171439f4095812a 0x1b4a04ac0950eae 0x26a06ec01b057e 0x16d41a884570272) (w 0x179a04dc419097e 0x1d340ed8117015e 0x34407982a1053e 0x27c56e873f0136)) (q (w 0x180c31e83210da6 0x1af418283071062 0x165402685b1110e 0x2a42c884e308b2) (w 0x22842bd841914ca 0x2d5c00d800116c2 0x202026c0dd012a 0x3f40cf813b01ca))) (q (q (w 0x2994271809b0206 0x2d8445084c70832 0x67a04acb570002 0xacc25889e70446) (w 0x12fc3698add0102 0x45b08a650832 0x1af43088b570036 0x164422c85950b62)) (q (w 0x45b084190152 0x13404a80dd16ae 0x4f4081819e809b 0x172c111849b017a) (w 0xa204ac4bf0622 0xa620c8159048a 0x6ec3a682c31555 0x128c25784ab08d6))))))))) (q (q (q (q (q (q (q (q (w 0x142422b80950052 0x165436980a30bb6 0x164419d84e308b2 0x12fc20c8a650152) (w 0x45b088a1009a 0xbfa014cb570036 0x45b0841910de 0xa6014804d96ae)) (q (w 0x11640268aab0375 0x12fc24d84ab0946 0x16540548029024a 0x45b084190b22) (w 0xb0c3a6409596ae 0x241c23580950da6 0x1064054804d0756 0x22840148125097e))) (q (q (w 0x2d5c00d800116c2 0xa61858a2a8037 0x6b408a82d900cd 0x14b442882b6809b) (w 0xaaa033c11505b2 0x16a453985fb001e 0x13204ac11505b2 0x141c2ed404d80ce)) (q (w 0x2bf404a8afb0e1a 0x16fc118889f03e2 0x45416c84bb08da 0x7f411285608153) (w 0x26740028b170bb6 0x2bf405f859b0216 0x4c1dc8a9d0562 0x254033817305b2)))) (q (q (q (w 0x4544ee830f03ee 0xe3c2348484815f 0x214421c82b1023e 0x14d40e284e3113e) (w 0x29cc57d809500ce 0x2f608a82d90b52 0x19c00983b91091 0xcac1338ac281bb)) (q (w 0xc3c57d811b15fa 0x45416c81b10356 0x38406e809481c3 0x11342ae84e481bb) (w 0x6b4512828904e6 0xac454e80130772 0xf1a071c11505b2 0x186205ec0bd0b36))) (q (q (w 0x61408e80d10b86 0x6e436c8173030e 0x7b44f7839708da 0x27741878095038a) (w 0x45416c80af03ee 0x2472074c0130772 0xab453781e30186 0x72c23d84d701d2)) (q (w 0xe5c0f681c513de 0x7dc18780af012a 0xb642d48a7313ba 0x2bec38640af822a) (w 0x28040268289012a 0x2bc074c11505b2 0x99c5618ad8815f 0xc9c08e8a8b03ba))))) (q (q (q (q (w 0x6141dc8173030e 0x134117811502fe 0x6e400986d90152 0x4c0708b2a8027) (w 0x38c04a4013809a 0x4c054cafb03a2 0x2bc08a82d9009a 0xc3c03380948027)) (q (w 0x2bc00989dd03ee 0xe5c3cf4013822a 0x1b436c80dd0072 0xc3c04a80670026) (w 0x45416c81f713ba 0x19c05e850480cf 0x27740fb830f012a 0x19e009811505b2))) (q (q (w 0x13408a82d90151 0x1bca036c06701d2 0x29cc2d289e90616 0x3a408a82d90b52) (w 0x1b6401c87c300ce 0x2d5a009c01300da 0x4c04a830f0406 0x1440338115009a)) (q (w 0x23ec0884013822a 0x1bd416587a08073 0x1c006809c809b 0xd601a873a80cf) (w 0x2ad2036c3e30ee1 0x84c4c840958586 0x90c351409d96f2 0x1f8c10c87fa8153)))) (q (q (q (w 0x2be3ed87df0dfa 0x176427187610d5d 0x168452440bd8356 0x386127879081bb) (w 0x218c15f88850d65 0x3a617d87de81c7 0x2a2085c67508a1 0xb3c2c640a987d2)) (q (w 0x2adc560878f0f32 0x1ae41178227079a 0x1a0c41886750642 0x12c449880810d1a) (w 0x28c0dd874d16c2 0x1164412848108e2 0x14425588b3056a 0x128c5ab88510b36))) (q (q (w 0x456297834d0686 0x46e44a84ed1411 0xf1c258887d1129 0x2d5c08a859b00a2) (w 0x29cc1738316823b 0x6d40d98b03113a 0x12ac25888950236 0x46e2cd83c70b52)) (q (w 0x22c112411f96ae 0x28c30b80a90db2 0x2b740098275054a 0x110c49380d90da6) (w 0x1a3434188310cea 0xad400d84611262 0x2d8420c89168117 0xd3425183eb0116)))))) (q (q (q (q (q (w 0x166c12e85670036 0x47408f834914b6 0x2d5c56184ab0376 0x21441d88bb28117) (w 0x7a2054c4ab0b36 0x2b74051823902de 0xf6c47188090ad2 0x287c45884070db2)) (q (w 0x233c5ab8ac30a8e 0x24c434686870c22 0x57c48b84e316c2 0xad41f5808b081a) (w 0xd34251874d0152 0x47c1a4811d0ace 0x2d5c25581bb0036 0x107c271815e8117))) (q (q (w 0xb7c45982770a56 0x1d9404584810e42 0x166c1e3811d0036 0x2d5c08f834d0692) (w 0xb940a583168117 0x17344f18b570a66 0x21d426881ba8153 0x47623d84590c9a)) (q (w 0xad408e831d0145 0xd3425180a9061e 0x2a604582fd023e 0x193443a89310375) (w 0x128c3a680a3063a 0x14cc18782b505fa 0x17344f1859b126a 0x2d84255808b069a)))) (q (q (q (w 0x2a4459811f0762 0x138c5c4411d96ae 0xb7c093cb570036 0x2a4459852b023a) (w 0x47c2e689e30b36 0x227a045c08b16ae 0x47c0458851071e 0xf6c3d3408b96ae)) (q (w 0x1d1c3b840a98f6a 0x1204152868d03fe 0x22cc28c8977056a 0x14ac203879d10a2) (w 0x130c1378793022a 0x6c255811b0982 0x22c25f85d90946 0x13043c7411d96ae))) (q (q (w 0xd5408e879906b2 0x47604584bf16c2 0x49a08fc3db0f39 0x22cc17182df0a56) (w 0x269437a84810e42 0x1e3c394879d07b6 0x13042618793022a 0x47425584af0236)) (q (w 0x1e3404584bf16c2 0x4765ab859b0f2e 0x274c4f280d90e99 0x14ac1ed812b1166) (w 0x2b743fb88150102 0x130c08a84e3080e 0x12c4257811b0982 0xf1c3d484ed0956))))) (q (q (q (q (w 0x12fc5b084a30b36 0x4742e28b570116 0x42e08589d68117 0x28a08ac8fb0035) (w 0x168c2968bb115be 0xbf42cd81270da6 0x14cc25f8b6116f2 0x22c445809d022a)) (q (w 0x46e00d826f16ae 0x46c16e854f00c5 0x14cc25f859b0e9a 0x22c445809d022a) (w 0x159a031c4b916ae 0xba42c488510a7e 0x6ec031848108f2 0x116426084b9080e))) (q (q (w 0x27408a8533126a 0x26442a3888b0b36 0x1272031c08b16ae 0x49c1d6801303f6) (w 0xe3c298852d136e 0x18c5bc899110a2 0x6c47d8111126a 0xf1c045888b013a)) (q (w 0xc5a08acb570b36 0xb9416e886713ce 0x6c47d8111022a 0x222c5ab8b79013a) (w 0x2d82031c0630116 0x22e22c845f0d3e 0x1ecc3c088ef1031 0x4562cd89348223)))) (q (q (q (w 0x1e9a08dc26f0035 0x1be208ec7150606 0xa4c299412787be 0x2de444f811509de) (w 0x1dc0a4860c822b 0x11a094c65707ba 0xdf421640478972 0x5164ef89da827b)) (q (w 0x286208ac09d0229 0x156c4c641498ab6 0x8d403a80268297 0x61648c82b082ff) (w 0xe20c3c3cb0066 0xac0c240399116 0x28543fa4185830e 0x18d20c3c7e91026))) (q (q (w 0x1e2c01341998056 0x87c17a81930f2a 0x18440aa85f510f6 0xa52013c4d10d1a) (w 0x2d9a0d0c2f905e6 0x26413441c18abe 0x122c3d640898112 0x2662b382ff01f6)) (q (w 0x9e43d084150e75 0x71610f862b10ea 0x1ba43d081a10e75 0x9c17987288343) (w 0x7140d0845f10f6 0x6bc0d9856c804f 0x6be2ab8a1c8343 0x2a0c1a984950d4d))))))) (q (q (q (q (q (q (w 0x9cc45d856c838b 0x50a0e3cb570036 0x16cc0a1c4590d36 0xb2c30b8649106a) (w 0x28c28e81c70e9a 0x159c03182ff0026 0x18c0a141c7835e 0x1d34165848b0287)) (q (w 0x18c17f80130146 0xc20e9c1af0ace 0x5243d681d305b6 0x72c0e086d9038e) (w 0x2d5c00d82730ada 0x74c47f86d88063 0x2240a487ad1176 0x7f42b6803103e2))) (q (q (w 0x9cc0d780050026 0x4d2018cb570036 0x160c35e4089800a 0x1eb40a4851d0b66) (w 0x1d340a182cb03a6 0x18c17f80130146 0x22436c81af0ace 0x193c1f481ba826b)) (q (w 0xd2c35882b5041a 0x65428e853d03d2 0x18c17f81490296 0x1b6411b80310356) (w 0x159c00980a30112 0x193a0a1c135035e 0x1041c9414987aa 0x11c04c404186be)))) (q (q (q (w 0x2c34d8041112a 0x1b640d980130146 0x14dc09a8b570112 0x6bc01881ab0286) (w 0xad4090814900c6 0x28c04486d9046e 0x1eb428f81350026 0x159c03182ff0286)) (q (w 0x3ec5104047835e 0x2d5c1ea83570376 0x2662b380a3046e 0x1040c2839b0389) (w 0x2c009869b0132 0x138c04486d90982 0x1eb428f81ab0a6e 0x159c03182ff0286))) (q (q (w 0x6cc09a8047035e 0x27ca020cb570062 0x126a04cc58d0922 0x16542d3824b0f46) (w 0x5a40ba8aef0132 0x6ec5b0868b03d2 0x6141cd847708d6 0x22436c84c10016)) (q (w 0x18c17f87ad0a3e 0x4d402381af0ace 0x116400d80310366 0x50c2718b570082) (w 0xd5c51081ba808f 0x10422c804707aa 0x8dc0a187ad0a3e 0xc40d980890db2))))) (q (q (q (q (w 0x2d5c05182ff0ace 0x6bc031800b0026 0x10611b8a208063 0x11e2e989f3062d) (w 0x6a044caeb1215 0x266018805304ea 0x2d5a090c87504f1 0x169c02340998132)) (q (w 0x127409b801b04e6 0x13040318013092e 0x9c5b04135873e 0x24412486d90ede) (w 0x1540f5806f010a 0x10c2ad835d104e 0x12b444a84ab0376 0x4c00d80a305fe))) (q (q (w 0x130400880630062 0x2d5c09a84a3073e 0x6d40d040278132 0xf22013c02700ab) (w 0x10c2ad835d128a 0x4d444a84ab0376 0xaa403182ff0982 0xc401382a70932)) (q (w 0x445ab801b04ea 0x9d413981a100a6 0x9e0188b570036 0x299a018c61f0c2d) (w 0x2661a8809b0272 0x4d637182430f65 0x40c07e813b033d 0x12fc20c80990756)))) (q (q (q (w 0x283c0a6409989da 0x20b43fe40fd84ee 0x1112081c77b0e02 0x266a09cc35908be) (w 0x128424d83950946 0x1a0c4d184968287 0x5543348607072a 0x15220a1c143024a)) (q (w 0x15641fc4149874a 0x53614586668297 0x6160e781d10085 0x1a0c22288d709a9) (w 0x65630586070cee 0x7f40d380eb1241 0x4c05141a18026 0x100c13980e0835f))) (q (q (w 0x4c40a940e1968a 0x6d65a78b568263 0x2d5a0e0c5a70035 0x1dc3f141c594ca) (w 0x124c0af41c78dd2 0x19b41df415f96f2 0x1ba45d687fc8397 0x1fe428f8102839f)) (q (w 0x40e3fe8a810fea 0x74e1ac83dd129d 0x1b74073807501a5 0x217a069c77b1502) (w 0x18440dd845f0d1a 0xbfc0f4807512da 0x2dd203ac56700c6 0x23ec13b80c3018e)))))) (q (q (q (q (q (w 0x2dd2063c01b0956 0x164c5ab41d58956 0x76e0b9872683af 0x20e20eec5a10d2d) (w 0x2ca440a41e18bb2 0xf7431b865683c7 0xdfc03c8aba83cb 0x9cc5ab41eb8f1e)) (q (w 0x7ce2c68b5683db 0x2d5a0fac59116ad 0x162c5ab41f78b0e 0x7ee2c28b5683f3) (w 0x2d5a0fec59b16ad 0x15ec21041ff882e 0x81620f8b568407 0x2d5a106c27516ad))) (q (q (w 0x26445ab4213914a 0x7660ec8b56842f 0x2d5a10cc9c916ad 0x20845ab421b9352) (w 0x8964f38b56843f 0x2d5a113ca6716ad 0x2b0c5ab42319412 0x8ee5308b568473)) (q (w 0x2d5a11fc4db16ad 0xec45ab424186a2 0x9265bc8b56848b 0x2d5a125c89f16ad) (w 0xa5c5ab425d9716 0x1962bd806484cf 0x2d5a062c0c516ad 0x5645ab426986e2)))) (q (q (q (w 0x9ae22a8b5682b3 0x2d5a00ac01516ad 0x22cc5ab426d878e 0x9ce3d48b5684e3) (w 0x2d5a0c7c18f16ad 0x2745ab409b8136 0xa60148b56813b 0x2d5a06ec0dd16ad)) (q (w 0x4545ab408b8116 0x9d64978b56822b 0x2d5a13dc36f16ad 0x3845ab40998132) (w 0x57e0af8b5681c3 0x2d5a0eec1dd16ad 0xd2418640838106 0x238c230884c84ff))) (q (q (w 0xd141d489468503 0x10340f9428982b2 0x91411f85708517 0x8fc0008b60847f) (w 0x271410785d103ee 0x6cc44a854d1582 0x33415f80a2847f 0x17442ca82ff0376)) (q (w 0x128c2a68259041e 0x3340dd42458956 0x1eec2e882b50b2a 0x9665b0854d061e) (w 0x14741dd83d50af1 0x1a5447584fd0a86 0x9bc14e863910f2 0x2a043fa83590002))))) (q (q (q (q (w 0xa6430787f70fae 0x15e41ea84ce851f 0x1db431d851d10ea 0x9bc05182bf10c6) (w 0x6f422f84a30002 0x15344e285590db2 0x1eb41ac81b3112a 0x96436c828f080e)) (q (w 0x155c2ac855505fe 0x15345b08245138a 0x6cc44a84ab0946 0x71405f823a848b) (w 0x91425f8345122e 0x12bc0d98299047e 0x1f2c2e2878c847f 0x126a11fc23f048b))) (q (q (w 0x2b040e0823b018a 0xa644f983e70bb2 0x153411f85d5041e 0x6ec07d899884b3) (w 0x14740ac828f85fe 0xfb41ff83fb14ba 0x2714027857307aa 0x165400a82590aaa)) (q (w 0x8fc2ea89f3041e 0x153410d81b30532 0x14bc5138578809f 0x12bc136820f137a) (w 0x13c04e81fd0472 0x2dda027c54d0366 0x2fc120409d8986 0x2fe11381c5018a)))) (q (q (q (w 0xf2a0acc4a312ed 0x6ce02a808507de 0x15419c81ff07e1 0x12441cd8b9483fb) (w 0x43419c81fd0796 0x44c01580330982 0x43602a80270182 0x83e39a82cd0dc5)) (q (w 0x1d72113c1ff07dd 0xe6c11fc01b15e2 0x155c12cc3cb0922 0xac0198339044e) (w 0x9c50e80c10226 0x7042e9422780aa 0x124c577814702be 0x9dc00d414789c6))) (q (q (w 0x1274258818d03ba 0x155c26083c3028e 0xac01982590ab6 0x155c08680c10226) (w 0xd141138027143a 0x155c1f681988057 0x297c00d410d80aa 0x51e1c483ca8227)) (q (w 0x131419c841307e2 0x3044b7415f80aa 0x113c0ad815e831b 0x1ee20adc02b0892) (w 0x171437b877305ae 0x20c43a781110836 0x5c4101867d02e6 0x116421880f90886)))))))) (q (q (q (q (q (w 0xf2c36c8557028e 0xcc0778b270332 0x56c5b0818d012e 0x1324060840d01a2) (w 0x9c02a81fd0056 0x173c1d6875c8067 0x3e608d829e812f 0xe6c0ff810d047d)) (q (w 0x30419c810f0922 0xd1401580270992 0x3bc1cf8112821b 0x3be015810d0672) (w 0x6ec03182e105fd 0xcc068834516c2 0xae01584c901de 0xce00d88fb04ed))) (q (q (w 0xac24980270182 0x4c00281088057 0x3be02a88948183 0x2092004c0550011) (w 0x154219410980aa 0x43e02a89fa821b 0xff2088c05511f1 0x154551411380aa)) (q (w 0x56e02a8240828f 0x1b420afc05507fd 0x154105417380aa 0x57602a815c831b) (w 0x26a007c055001d 0x15401f409b80aa 0x66602a827a807f 0x2fa070c05501c1)))) (q (q (q (w 0x4f408c405580aa 0x55a05fc3a3022e 0x20c43088321019e 0x4f63298942819f) (w 0x13720e0c15f0ae9 0x10dc0db41138226 0x17bc07c41b788a6 0x67402f811081f3)) (q (w 0x24dc22b80c306d2 0x229c00d834502b6 0x12e40dd405f897e 0x1c6c22f840083fb) (w 0x285417f42039026 0x80a105c6650d06 0x844474203951a 0x1b2422f83590256))) (q (q (w 0x71c37086d50d9a 0x71e05c820300ee 0x90c3bb80130f4d 0x147c4298a2301ce) (w 0x1b6c3f187df08be 0x82c0e387db152a 0x16f426184bf16c2 0x74a0e3c4c10972)) (q (w 0x1c94365845f0042 0x1ccc03487290e76 0x130c25f8b61038e 0x2e425c84c10b7a) (w 0x80c03b81cc80d3 0x1b92047cad5011e 0x6ba0e3ca97123e 0x14a40e9c8bd0e72))))) (q (q (q (q (w 0x1dc053896d06aa 0x184446781c7039a 0x19426a868d0d0e 0x2d842de808f15aa) (w 0x6bc08e80b280cb 0x20c42ee87770026 0x1cc03880e701be 0x217c20088530d1a)) (q (w 0x1b6c3f187df08be 0x1f643a4878f152a 0x2d8456a820b00ca 0x7f402584c3097e) (w 0x2e425c84c10b7a 0xd540e986d280cb 0x184446780a712da 0x1a3434380770416))) (q (q (w 0x13540f48add0ace 0x101c034804b08be 0x130c0fe85bd00ca 0x130425f8b610972) (w 0xad4486406585fe 0xd5436980e1117a 0x18444b68203077e 0x20d434186650d1a)) (q (w 0x1a622f84d50d0a 0x2b74034807703d1 0x19425c804b0986 0x12fc5b082ff03fa) (w 0x1941ee81e880cb 0x18c260840703fa 0x130c25c818900cb 0x2e400140698302)))) (q (q (q (w 0x1c605c85e88007 0xd02039c0b90951 0x2e432a408f8172 0x2ce05c85e0814f) (w 0xa1206fc0b91479 0x2e415d411d8172 0x2d605c80b48313 0x820d7c0b9050d)) (q (w 0x2e414840218172 0x5fe05c817e838f 0x2fa098c0b90261 0x25640fa40b98172) (w 0x9d205fc5950d1a 0x3406041cd897e 0x2f60d680bc8183 0x1df20c7c4bf031d))) (w 0xf439d41ad88c2 0x12ac24e4035806a 0xdb201ec39f0982 0x40e10a810315da))))))
set_option maxRecDepth 65536 in
private def delta1 : List (Nat × Nat) := [(0,1458263),(1,1805962143481282566),(4,98967590600839),(7,98967590600871),(9,1581239),(10,1597622),(11,74962256289212361784475745),(13,178),(16,18943588268311194510422012578471624727),(17,36573216146142265327476761),(19,1695927),(20,14765531317),(21,14161666199),(22,72846377850447738093035690),(23,72846304045474638944657577),(24,34155733468823776118898735),(25,14765441170),(26,5030592236878368783466428287647774),(27,10671562768),(28,120958292951208),(29,9740205157030922625030),(30,123708950921355),(31,8892344074404938547394),(32,34155991763778153507987503),(33,8486502173637977514081),(34,15237960912789815353375),(35,1098999268243832988),(37,123160269013145),(38,1116976274834145337),(39,16174653495),(40,16712081601),(41,9799024774),(42,15168364726),(44,1071953480082833547),(45,17530678889124769464139782),(46,15436538003),(47,15503909014),(49,249),(50,122606016733328),(51,927828394523099279),(52,122608499785881),(53,111611974123661),(54,1116998272918437945),(56,1823976541990764550),(57,3689767695691845009436),(58,72543813966788951150026783),(61,130872972157190267312922638),(64,1277980),(65,100617461899414),(68,554661820739554943554306932761),(69,74225155842137),(70,15975276715387683766280),(71,1805998431794724936),(73,71939572769261121202127019),(74,36574175471427282517827601),(75,134156526518475),(76,8523418197380484743327),(77,1040456322922045590),(78,16174669983),(79,101),(81,1572928),(82,132505043869835),(83,1824012830304206920),(84,8855365002463449587776),(86,86448526675474818955157523),(87,5030631862445306618670890688716847),(88,411078048925822023393198867443441444667426),(89,1769933346462318598),(90,34456525915544701768908806),(92,3122240456195116118808366857724225041658363910),(93,116560246309013),(94,1022439722772193449),(95,13024347136285880016918),(96,869281600038428811),(98,15167873171),(99,1843382),(102,4464634536726975143992),(103,1072128011564514447572909416470),(105,326709292092690155242562633906518168559647),(106,1071953480082882726),(110,14765432989),(111,15089702383366206349318),(112,1085494516138827951),(113,66495384587222947348234278),(114,122059884830874),(116,8855473096552094556231),(119,14832697538),(124,231450956193814),(125,123159664599129),(126,66497635499878090183688332),(129,22655951781149819361304294628995243951926207504431),(132,121510599205058),(133,34155954870290006558785615),(134,999914029798981786),(135,8781582535272307048590),(136,999914579554795714),(137,68010268698602297624117393),(138,16711909592),(141,51),(142,930967483754975380807849967688),(143,1080917242319331386),(144,1932110767105736791),(145,87421442539536),(147,13577312604387052888081),(148,31133418915283601272782865),(152,47521665562563928693280022850672148486),(154,864770300876505137),(156,103367622153040725921095702),(158,66495384582719346110054425),(160,1085468127255666827),(161,67103131058016026829774862),(162,73753367327055985041948810),(163,8781460923787441963176),(164,269902968788146322503121567778),(165,1085463728604979342),(166,8523229028602338467990),(172,1585388572453380175),(173,14429667478),(174,8781474436785414463660),(175,1085484072456175761),(185,549711876111320920978712944654),(191,130869909614858166656557073),(194,8191178623677325320289),(195,106394622747099001271402576),(196,15052993577442286829597),(198,98967926169768),(199,118209446731926),(202,5821640882809749832906627359629334),(203,194621209395299),(204,123709085573314),(205,130304208887976),(206,873796743799586950),(207,124804368777350),(208,614076899213919485887660507270),(209,14905419600110310195234),(210,8523400165938068603033),(211,873793445264703622),(212,1035946125621125267),(214,31133418915283602346598425),(215,2454453846526653377813211638865942),(217,64080706301457851414093963),(218,14429806731),(219,614085967522796818040033050774),(221,1835104),(223,10846928735012546469894),(224,72846562344926566835159185),(225,963853891262038105),(226,15168364722),(227,1072086300081508007805330931743),(229,1945599024791339022),(230,14497276054),(231,871584749913169861407822020695),(234,15101214874),(235,15168323762),(236,16107970773),(237,1013416031244697630),(238,16107708597),(239,8892330556458291241158),(240,8523400165387843002538),(241,1117024664419123305),(242,3579082724898160951313),(244,1179664),(245,927847630003101711),(246,12282405043),(249,16376414418),(250,16376283314),(251,16443531443),(252,15235440819),(253,16443531475),(255,1745107),(256,113810125013131),(258,1728659),(259,824254950418882710),(262,12282388627),(263,10552249258074939187222),(265,14430060698),(266,963870386419859479),(267,16712040668),(268,15168364757),(269,1933525),(270,11142342363015744405542),(271,14497276102),(272,1040428282691068039),(273,122060556353675),(274,122060555919507),(280,16376414423),(284,16712040636),(285,124258908291218),(290,195),(292,16711909564),(293,16711876792),(296,16107667637),(299,999914577742479498),(301,1116976276981882938),(302,15168102581),(303,7464540800160039567491540285898769),(304,86444025958168255628001327),(306,569517102945257196904988704902),(307,15168151733),(308,122060556378318),(309,127243907094936548807204902),(312,16712007896),(313,134155587018973),(315,100067639189650),(316,1585333595798208599),(319,1117015867454496920),(320,29319661219454987001913369),(324,999920077985423566),(325,16376414291),(327,9150593984531998244944),(361,1695919),(383,2031736),(388,1932106369059192911),(407,1585329197751664719),(411,4169432579004432842769),(415,8191345276104387821714),(418,1761491),(429,12027736546106405347334),(434,1771099123350428139534),(438,67102836166825372690341910),(447,927828388549615631),(460,1522279351851835410),(471,5030631862748276263157399928823974),(475,106113409040400),(485,936862535504150670),(486,1085495067505451184),(496,4169401058206027399182),(498,7932973748439779303562),(507,9187577558973267247304),(513,1040432681274704047),(514,1085494517279613073),(515,1687630),(516,74962256293718160435437736),(519,34156139337725794375401519),(522,19647221500737045271928846),(529,106394622792125097779667036),(531,15054083459546891345990),(557,106691651544554202632413198),(562,1585333595798102089),(570,36574175471417387584520209),(580,74961702828338959242297503),(582,1008923972396064826),(603,113643491624268673533354039),(614,9150404801458388541468),(623,1008923974476578905),(624,83571004416057),(625,1884387),(650,1585320400987488281),(659,1085494517279621265),(669,69822624248208381566926986),(677,9003096597541013831886),(681,131957301805228),(690,911191879182738430190909456473),(691,1966192),(694,12081004712),(702,1116992773347090489),(703,2914878330060702867487),(731,1080943079298834479),(733,3210102802481504575502),(734,1080987069696835665),(751,122058878206108),(753,1396214294466838550),(758,15089887040847405711394),(759,3449143),(760,3023169),(761,3514655),(762,3547439),(763,1860017436120989718),(764,3318025),(766,1117015867252219962),(767,3449113),(768,3514649),(771,3383583),(772,106113140604944),(776,3547423),(779,1441214007528063023),(782,4169319980767008645151),(787,2398346971951317467150),(788,3481903),(790,2810191),(798,3547447),(800,2007221),(801,9150512881256066572303),(808,8523395679382683443335),(811,1288072926217814033),(817,3579064714901121007638),(819,1040432131183337622),(826,3383639),(827,3449175),(829,3514711),(831,4464548965583463874585),(832,16040878255),(836,34156139337732942140547119),(841,3449191),(842,3481959),(848,12322785372643577421855),(850,4169450606599229603919),(852,10589421956753663729720),(854,1801504180029521972),(857,15201107975181051633720),(860,1441187618846343197),(866,26296313544650701335158813),(873,1490998),(876,1425454),(879,569519521387309359251695526038),(895,12322780866295170981919),(898,15237447501882203758617),(909,1035914786183626779),(930,100949106358957323512569887),(934,1245208),(937,2914918868503522131982),(938,16175128798),(940,15503966415),(942,134156526518476),(958,31133086873890275574669337),(982,1884262),(987,2914878330610391531537),(991,67404772608979124358602918),(1048,3547457),(1050,3449209),(1056,4464634536726706651192),(1057,13872496542763753201752),(1058,34155733468823774910734358),(1062,157786428866640),(1065,3579064711049407315990),(1071,1585329197751664657),(1073,11437526296992653131814),(1082,3514721),(1084,3481935),(1089,14899970243),(1090,3383607),(1092,2398346976349900914710),(1095,3247018808625449877526),(1096,3088727),(1097,3209985700644520189978),(1099,9150593984536427307062),(1108,14899863727),(1112,15503966383),(1117,100616656593031),(1119,1040432130981970062),(1120,1035913683047817277),(1121,130857387450534),(1127,3481969),(1129,1441187618644942865),(1130,1116998273120780461),(1135,1071952929722843274),(1137,10551929466763308425241),(1140,13872496542762075086873),(1145,1441214007528095791),(1150,15839494325),(1162,1040449725315760270),(1168,1116998273120706712),(1176,1585320401323089945),(1179,999917328870744214),(1184,806231205188165770),(1187,999920077649854668),(1189,1085473625216540847),(1191,3579064714900986707990),(1192,710650429112027053534472577049),(1193,1288061931101593622),(1197,2066283061724846440470),(1198,3247018815222519611406),(1199,3247018808627060531226),(1206,1288077325875011598),(1208,4169401058206027432006),(1216,1288077325875011610),(1228,4464634540575601393744),(1231,62265509529861168162095130),(1235,11437373169657520209951),(1237,36574175471427284195876889),(1238,4464580488581832212536),(1239,12655457293009133510712),(1248,968389381022015641),(1251,8892402614601480544361),(1259,12618036865563303231567),(1270,129757137445021),(1274,130307027779789),(1286,999920077649633427),(1289,1117025214175502509),(1290,1585333595798167632),(1291,8781650092007912693775),(1295,1892559),(1300,2066283061724846432270),(1308,1441187618846277661),(1312,122105197422654854925770786),(1314,240186967199489090452912824335),(1318,4169401058206027431950),(1327,873796744135131270),(1329,69521425950599287017750662),(1333,1040432681274695830),(1338,115),(1340,71939609680763667063554191),(1341,13557293213),(1347,1049465171377447046),(1348,1035947225669755014),(1351,13577312602188029632529),(1353,12617969311018801094687),(1354,927828395126538267),(1360,98967590600762),(1366,71939609680763667063554182),(1367,130854300278953),(1374,999914579822854282),(1376,16175194339),(1378,134156526256300),(1383,13577348635934797389872),(1384,8302025740549866750146),(1390,1294366),(1395,1116976276444995642),(1398,1117015863091470423),(1399,86871888846983),(1400,16443400371),(1402,1117015867252736089),(1410,122056126210131),(1411,8855364996965891448886),(1423,1949855),(1425,58639691477383589835980938),(1428,1117019159009247337),(1431,124806650757288),(1436,13872496542763753201720),(1443,589329282504815960585776996486),(1446,122608969900166),(1453,1288072927291629590),(1455,8744797145060078903469),(1456,1753174),(1467,16175055023),(1472,87421510402190),(1486,11142189240628413808657),(1487,1441218405574606903),(1496,3210026235790281293849),(1501,34155733486843122430738479)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready1 : fits4 (runProg 6 (evenMask 217) (bank0,get4 bank0 0) prog1).1 delta1 = true := by rfl
set_option maxRecDepth 65536 in
private def bank1 : Store4 := carry4 6 s2400370 delta1
set_option maxRecDepth 65536 in
private def prog2 : Prog := (q (q (q (q (q (q (q (q (w 0x42654481090795 0x34e36c80d30e61 0xf2c1fb83870b71 0x134c13c83d5039e) (w 0x117c073873a839f 0x110422385b9112e 0x74e5b08355150e 0x1cdc365825f0e65)) (q (w 0x1b4c1c685b900ea 0x233c0e983cb021a 0x73c34186870cea 0x424069800115e2) (w 0x1b64002834516c2 0x128c206855705a6 0x44087855b093a 0x12840158201004e))) (q (q (w 0x1274255839f0982 0x1dca069c39f0982 0x20c431e831d053e 0x1e0a086c4470cfa) (w 0x1dcc3bd88971776 0xbf401a810d01ce 0x99415a88d5158a 0x10341378af10176)) (q (w 0x62c000835516c2 0x604081403596c2 0x128c25081ff006a 0x12c4255821316c2) (w 0x6cc5438271093a 0xac0ff81090402 0x43c250849d0ab6 0x130406980a50426)))) (q (q (q (w 0x9c1cf8011000a 0x84a015c2d30db2 0xd540ef4035873e 0x2b7407780750b76) (w 0xb4c36c80110da6 0xac048808500de 0x9c01a8b61007a 0x1304250840d093a)) (q (w 0x124c019402b873e 0xac013800d0476 0x4ec56e403589c6 0x117c0dd403d8056) (w 0x18c17f819912be 0xf3c09280110da6 0xd54013891516c2 0x130401a855b07a6))) (q (q (w 0xf40158057073e 0xae0e880ce8023 0x126a01ac0f90d09 0x8dc0e3403d868a) (w 0x9843c740578db2 0x216043814a80eb 0x21e07d81830385 0x275c048c5950515)) (q (w 0x2c1426840a59086 0x193433a88750886 0x7c09840bb8c8e 0x19ec08c80ad088a) (w 0x269c31d86010be6 0x28401d401f81ae 0xf6c0a1403b86fa 0x2b644885b08143))))) (q (q (q (q (w 0x177a069c45f1099 0x29aa081c8830962 0xf544a84109829a 0x3b4077833e821b) (w 0xd1410f81cd06c2 0x11642d8410f897e 0x7bc0c64131906a 0x14620a5c22b045a)) (q (w 0x1520a6c1e703e2 0x636009818b89c6 0x3040778473021d 0x3dc0768a5f0066) (w 0x4c3e5801b00be 0x1f72060c18d02d6 0x2034094818d9152 0x60437180651162))) (q (q (w 0x3043f580e702ee 0x5ac39a80130f02 0x6c50680328303 0x19dc2518443081a) (w 0x5dc38e89530c16 0x3043f580e70f36 0x5ac39a80130f02 0x60626581810096)) (q (w 0x116422f81151031 0x3043f584a30302 0x1f740f28608822b 0x3043f580e70982) (w 0x5ac39a80130f02 0xd640c64181822a 0x634458880c831b 0x1a0c33a84450302)))) (q (q (q (w 0x1e04073811509a2 0x1fac0b587350026 0x178c00d41818182 0x1b645ad835b037a) (w 0x19c41cc833d0302 0x2dc05980030cc2 0x110c2228049004a 0x18f433a896d1302)) (q (w 0x134434686830c22 0x3043f580e70eae 0x5ac39a80130f02 0x92a001c11514ea) (w 0x1fac22f881905ce 0xe00184590182 0x4c2ed868100a9 0x9600184cb09be))) (q (q (w 0x2ce26880bf0199 0x14740f182530799 0x14542d987dd07aa 0x19ec43a86b50272) (w 0x36c14f863b110a 0xb0c01280550fd6 0xc38480631032 0x6c13780130f02)) (q (w 0x96458880d09c6 0x1b1438e8077076d 0xb0c00d826f1452 0x1f743cd80631032) (w 0x130c26087eb0e6a 0x4c3c08025097e 0x256a012c0030e12 0x2de06b82c30236)))))) (q (q (q (q (q (w 0x2e205fc17b041d 0xa8426a84d1003a 0x17fc2f786830232 0x119c161860b0c0e) (w 0x1d5c05b812f017e 0x206401286d91002 0x1cd406b871d00c6 0xc38480130f02)) (q (w 0x7638e81650f36 0x8ea012c4b10051 0x56c1a284e3018a 0x34406d87eb00be) (w 0xc38480130f02 0xe8c04786ac8053 0x16cc06580c90702 0x46426a84d111d2))) (q (q (w 0x180443a86b5022e 0x9bc14f863b110a 0x119c161801b14ea 0x206400e8029011f) (w 0x1e04001870900c6 0x2bd2001c8010026 0x7625c84bf00c6 0x253a014c3a300e5)) (q (w 0x12fc5b040738042 0x38455782ee816f 0x2e60f680130bb2 0x1b64471810d0501) (w 0x2e600e85d90172 0x6bc346802b0db1 0x176405c8567065e 0x6c04f82cb003a)))) (q (q (q (w 0x1654056402b81b2 0x138c3d681f30272 0x364011840d0056 0x741658add080e) (w 0x2dc05184c30982 0x8e0098a7505fe 0x6ea015c4b10e31 0x103438240238046)) (q (w 0x2b626880b30d06 0x128c13785f70d65 0x8c36940b78036 0x15f405b80ac8173) (w 0x130c05c82ff042a 0x7425f802316c2 0x171439f801e815b 0x27c047800304de))) (q (q (w 0xb0c0518add0036 0x7405c82ff015a 0x12fc261821516c2 0x1d3425c81bb0046) (w 0x6e4150401d80c6 0x7fc0fa401f819e 0x240078aac8047 0x3e0bb801c8013)) (q (w 0x2625f85d90011 0x74416881ed0555 0x3ac02940ad803a 0x7410388bb0282) (w 0x2de5af89ec80a7 0x1a0a05cc14b14d5 0x7a022c0b3008a 0xba00fc5d90c7a))))) (q (q (q (q (w 0xbe25f824f017a 0x99c32082730ba5 0x176412a81c08167 0x57c01c8022817b) (w 0x17642bb80ef0c82 0x140c05940238362 0x101412a80d50046 0x2b400a81b10bb2)) (q (w 0x8e00e80650096 0x8c128828d0035 0x68410686668047 0x1640f08039834e) (w 0x38412a808502ba 0x2162ec81d11186 0x1efc0f082210071 0x1024597824700b2))) (q (q (w 0x17640e888c3010a 0x153410d80bc8073 0x9540a3801d0096 0x16600e804b0bb2) (w 0xcba004cb2f0011 0x1b4c07382bf006a 0xbfc203856701f6 0xe400a805915ba)) (q (w 0x12fc5b084c10096 0x130c051801d00ca 0x352011c0630046 0x17640d581c9049a) (w 0x6ea01cc01d0096 0x7403280390046 0x8c25880dc8047 0x12c25880b680b3)))) (q (q (q (w 0x1642608009003a 0x19c01940658046 0x72033c4c10986 0x844114806702ea) (w 0x12c418a85d50336 0x19400e804b0bb2 0x8c02c84c10012 0x154c25885ce8013)) (q (w 0x7dc0a68b4d0692 0x14c5a381a50806 0x13042ec82db1176 0x7402581ab097e) (w 0xd240fd875c80b3 0x4dc0308b4d093e 0x19c46f822d000a 0x8c01c80590962))) (q (q (w 0x130425f802f075e 0x7240d580d5029a 0x242ec801d0096 0x4a40f4400980c6) (w 0x15b2011c4070f5a 0xf6c2b380531426 0x117c1ac825d129e 0x12c17f84070f5a)) (q (w 0x13042718b61003a 0x244147402f897e 0x159c1ed851f0216 0x1eb42b6845f1426) (w 0x81c04182ff080e 0x74025802f01a2 0x12fc2718b610982 0x4e2017c1bb0012))))))) (q (q (q (q (q (q (w 0xafc073801f0cfa 0xbfc20387ad0da6 0x130400e804b0146 0xbc00484bf16c2) (w 0x18c0dd84c315ba 0xf7406986568013 0x1a40078008803f 0x2625c8009003a)) (q (w 0x15740e881090171 0x7601a8a14801f 0x182c5cf82f51301 0xbe15f80f90c92) (w 0xd65cf80f90c91 0xe63d082790f25 0x12e45f806111bd 0xe2029c0090bb5))) (q (q (w 0x1034341833f0946 0x53c0ab895d0c0e 0x243aa40598012 0x22fc0da88de80c3) (w 0xdfc36c855d03a2 0x53c1a2814300de 0x1282032c0090f1e 0x10342ae81d10096)) (q (w 0x198c36c806f024a 0xf6c422815710a6 0x7e40a1404b8012 0x744007806f14f2) (w 0x34402b80090aba 0x6c34686110096 0x1945b085fd142a 0x1e4c030879d07b6)))) (q (q (q (w 0xbfc3ca873f0f1e 0x12e00488b0801f 0x88c0ce819f0389 0x241a284b1044a) (w 0x101c30e856680af 0x184007804b0db2 0x1b4c073802e801f 0x56c5b0402f96c2)) (q (w 0x96c02b810e80cb 0x3e2033c4590116 0xcbc02f868501a2 0x1b43b8801500ce) (w 0x2d84073801c80cf 0x1b43ce83db00ce 0xbfc0a7878f0ee2 0xd200ec061001e))) (q (q (w 0x9bc068895b05ea 0x1b4c15f801b00be 0x3c17f801d005e 0x8743ad400f8376) (w 0x24081401d8322 0x243ac800e805f 0x117c0228278801f 0x3c051403581ce)) (q (w 0x63c49082ae801f 0xcfc4a0831701fe 0x15c47e85d508de 0x194411189f509ba) (w 0xd14144803d15a2 0x11600484ab005e 0x1d4573804d0d51 0x49c2a083bc80cf))))) (q (q (q (q (w 0x19c0c181e907be 0x1e6c0e3866d0d56 0x1fc30e82370e7e 0xbfc203809f0ace) (w 0x12c5b086d900c2 0x53c00784ab008a 0x44a022c0270146 0x31c007406988b2)) (q (w 0x8240a4400f808a 0xb2418d8acf0ad6 0x1bbc383851f058e 0x116165870b0e06) (w 0x233c59c85650b65 0xc74324864b106a 0x2dda03ac0090a3e 0x12ac01540838012))) (q (q (w 0x240c282b08057 0x240838042810b 0x7543c9818b0123 0x2b6092834502b6) (w 0x19d4251868304f1 0x103457889d7008e 0x138c00d8abd04ba 0x9c3c78799024a)) (q (w 0x140568b6108be 0x1bfa059c0090086 0x10341ca89d70c5a 0x2cc25880e5093a) (w 0x1e3c1ac812508be 0x1e640568b61004e 0x2ce00480830db2 0x1b5437f817f0cd9)))) (q (q (q (w 0x12740338183072a 0x1b6405987930956 0x1e54092814f0106 0x9c3c783590e7e) (w 0x1e643d080ad16c2 0xf82059c009001e 0x2de22f83db148a 0x127400d8af1012d)) (q (w 0x2dc3c981d50956 0x1e3c1ac80b30f3a 0x2d843cc8125004e 0x2400787a1015a) (w 0x174c578849a812f 0x6c01a82fd0946 0x39c22f80bb173e 0x31c3c940358012))) (q (q (w 0x1dc45b087a1006a 0x1e84056809700da 0x56a01ac125001e 0x54405d40978122) (w 0x24092831f0c4e 0x12c45788144815b 0x1438e801b157a 0x4ac2e281250086)) (q (w 0x7a2059c009004e 0x1c743ee817d0f6e 0x1b6417f80b30376 0xbd409585c50106) (w 0x2da059c02705f2 0x1c6c54a871f06b2 0x54433140b7829e 0x6fa05cca4d07b6)))))) (q (q (q (q (q (w 0xc743a284ff0592 0x65c41888790d2a 0x1a3c311867d0cf2 0x3a406f807113ae) (w 0x4bc05c875b101e 0x3d437e40b9825a 0x21615a82cb010a 0x68c36c823d0159)) (q (w 0x26b416382c9010a 0x1f643a4851f00e2 0xe5405c87df0fb6 0x12c4072849d081a) (w 0x22c00c8b61016e 0x4ac0928043012e 0x2414c812d025e 0x1d40bc84e080e3))) (q (q (w 0x2043d685670376 0x171417f80710056 0x9c17c82f50256 0xd453a800f0166) (w 0x34407380648057 0x19626687111112 0x19425882250065 0x4ac17b82f50056)) (q (w 0xae0048125006a 0x1922019c3e9066d 0x67201ac61704d6 0x19600481d70446) (w 0x24403284ab0f25 0x1962718345020e 0x3bc038c35502e5 0x1fc032893708ae)))) (q (q (q (w 0x53c01780830db2 0x1d600483450f42 0xcfa042c0090141 0x1e4c04bc4ab02fa) (w 0x233c54786d5010a 0x240a781550c1a 0x5f44b887928143 0x4445778355072a)) (q (w 0x24dc531845708b2 0x1b54032815b039a 0x1e7428f80a100ee 0xbc1a281a900ea) (w 0x1e3c3cc87a1029e 0x1bd2032c009004e 0x1e6402181ad1176 0x1d600480270f1e))) (q (q (w 0x1e4c255818300cd 0x15e42a68aa100ea 0x13e411786d50a3a 0x15142a18365173a) (w 0xf54271879b04ba 0x1a4c31488790d42 0x5543a9860b0c1a 0x53c04186d900fe)) (q (w 0x1945b083590f42 0x19e3cc80270f1e 0x22c352854112e1 0x1d3203ac0090086) (w 0x1e4c2558183027a 0x147c4cf879b00ea 0x2d841ac80670f3a 0x1e843cc878f00ca))))) (q (q (q (q (w 0x1c2032c027029e 0x134449b84570946 0xd14021808b0122 0x25c0dd40678012) (w 0x8d4371806700e3 0x1a0c17f84070afe 0x17140a781550c0e 0x6a41a280830db2)) (q (w 0x101a03ac009004e 0x9c03a809180fe 0xc7a03ac0830db2 0x6ea04bc41505e6) (w 0x125c0c184a304f2 0x275c1ca874d081a 0x101c04387450efa 0x8d437182ff0f5a))) (q (q (w 0x21e43238683012e 0x182c30686070cee 0x1714013800f02aa 0x245b080830db2) (w 0x20c36c80750122 0x3c0158065004e 0x210c255806880eb 0x86403385950376)) (q (w 0x101c3d684e30462 0x292033c009004e 0x1b8c0338b61010e 0x19dc4678683151e) (w 0x182c3068607106a 0x101c3d684e302aa 0xf6c4cc4067804e 0x1c400480170116)))) (q (q (q (w 0x138c1a282310b2a 0x101c2b3805d05fe 0x8202ec009004e 0x1d340c181bb07b6) (w 0x21c1ac888f01b2 0x1dc371805d16c2 0x101c0f1875700ce 0x1d417f87ad0ace)) (q (w 0xac00780650b8a 0x53c53a802f004e 0xafc4498b608043 0x6c369805504de) (w 0xac01084e305fe 0x117c4eb400f801e 0x39401e840d16c2 0x28a010c0090962))) (q (q (w 0x47c3c7400f801e 0x17604186d88057 0x31a032c063001d 0x17c5b040678026) (w 0x6ea034c0d101ce 0x1c62e280038006 0xcfc131852701dd 0x1e741ee81e900ae)) (q (w 0x2140a180f701da 0x240a7834500be 0x15544e3811c80af 0x1b541ea802b084a) (w 0x7c50a84430746 0x15c5b085fd0072 0x3e423282c30dea 0x1a0c03887a10f26)))))))) (q (q (q (q (q (q (w 0x182c30388350cee 0x12c36c8b5b00fe 0x53c53a802f00ce 0x1b4c031840700d2) (w 0x2ac13b401f8026 0x1f402d801b004a 0x4c4b689810092 0xa2012c13f0e7e)) (q (w 0xe450a842506ea 0x19dc3418a93088a 0x4fc012860b0c0e 0x1e542658b6101ce) (w 0x283400d40258f42 0xe402c840d0946 0x19dc341806f1526 0x39c3058607032a))) (q (q (w 0x7a014c0090996 0x2d200fc0090eb2 0x1f415182a104fa 0x95a017c049037a) (w 0x9dc00682050186 0x24009801b03ba 0x54c0178156801b 0xe2017c6110c7a)) (q (w 0x126c01784a30d1a 0x2d8410280c301ce 0x6c0ee805504ee 0x3436c84e314ea) (w 0x1c43b8801f0f32 0x3600480630026 0x15dc06183c506d9 0x252c016822904ee)))) (q (q (q (w 0x242ab801304a6 0x285450b8156805b 0x19f43468029088a 0xb436c802f004a) (w 0x1e4c3cc85570126 0x34027801b0f42 0x2d8407380630bfa 0x7c2718a7500aa)) (q (w 0x2400980710ee2 0x6e42ac822a804b 0x55c15186d900de 0x19f4308863d005e) (w 0x1e3c011813904c6 0x1e843c98799004a 0x6c137800d00c6 0x29d402a8b6101ce))) (q (q (w 0x1c43b8801f09c6 0x108a006c0670026 0x26407989470946 0x1541a284e30136) (w 0x96c42f401f8012 0x1e62011c79d0daa 0x1bd436a87a1012a 0xa61ac8072804b)) (q (w 0x92016c00d15b9 0xb40b7816b00e2 0x7ac22d40258ace 0x171420380230b6e) (w 0x5ac0b78a1f0b7a 0xc45886d9005a 0x6ec0318009004a 0x8e00484dc8007))))) (q (q (q (q (w 0x251a012c009092d 0x24112402f8012 0x12600486de8073 0x5a021c0090085) (w 0x2413440178012 0x15e004854a809f 0xf202cc009036d 0x36c5b040098012)) (q (w 0x2043a6808f00aa 0x4c028809f05fe 0x5940b584e30006 0x2c7c56e402d805a) (w 0xc0168555001a 0xb603380038376 0x1b6201ecb230db1 0x12c36c4051813a))) (q (q (w 0x16e16986d88097 0x4c00180710ee1 0xc01681da8007 0x1aea001c013001a) (w 0x3628f85b30612 0xa6403680350f11 0x6f43d0851f0006 0xb622f80288027)) (q (w 0x1e743c784750da9 0xc43c740358f32 0x64c00e40678f3a 0x285402d802a803b) (w 0x2d8425b86bb10ea 0x1eb4271851f00aa 0xa6417f879d0f12 0x7a015c00300c6)))) (q (q (q (w 0xf9407c80110d0a 0x6c14c805f01a2 0x12c015401180c6 0xa64063401f8f26) (w 0x1d3200fc01f0057 0x17f406d885f0246 0x4407c887516c2 0x185c3cc86490c9a)) (q (w 0x3c03680130e52 0x1e7400f878d0532 0x4e3c980030f12 0x151c43a8159042d) (w 0x7e479840f0c9a 0x8e425185470d11 0x7e00f82fd0492 0x4e01580630025))) (q (q (w 0x26b418181630101 0x15401980fb0dc6 0x171456e82bf03c6 0x28c17f81bb0ace) (w 0x3c009829909c6 0x6c4035405b8006 0xe40b180fd04ee 0xe6258813314f6)) (q (w 0x21d43a6885f006d 0x1ae4181864d1762 0x17142b380390e3a 0x2d8400d826f0026) (w 0xc05182bf0022 0x4407d8299002a 0xbfc0dd8add057e 0x3c02d80150146)))))) (q (q (q (q (q (w 0x192008c2990006 0x18c00840138006 0x5600180a28023 0x2b72008c02b0021) (w 0x144007c003001e 0x128c090402b8022 0x3ec43180e30c76 0x1eb402a81bd16c2)) (q (w 0xac00a829909c6 0xae00d826f0376 0xbfc01580610021 0x460318299018e) (w 0x9e013802b8da6 0x2b7201cc16d0099 0x1ec0e540138026 0x1d34019803680a3))) (q (q (w 0xbfc1ed89ab0a3e 0xad401384070f5a 0x14003800b007a 0xac00a8013002e) (w 0x122002c0630096 0x22c1a2800d056a 0xc3d880270f4e 0x5c08280030f72)) (q (w 0xad401880ae800f 0x73402489c108b2 0xac0038105068a 0x18c01380050026) (w 0xa400f8896800f 0x1cf43bb8b070efe 0x4400187730ee2 0x2d840028a75004e)))) (q (q (q (w 0xb43dc400b800e 0x1d0c3d380a90f62 0x3601380030f12 0x147c0b485bd0081) (w 0x1f8c05787db08be 0x1e6428f8040803f 0x190a016c7a1091a 0xce22f8af502d2)) (q (w 0xa4020851f0ec5 0x4041ac80510066 0x112014c3db046e 0x233c47988c102c2) (w 0x1a3434380311062 0x204c0c3845f0b8a 0x7c1ed802d0052 0x1453a8017001a))) (q (q (w 0x2c0038b61004e 0x17a003c0630026 0x4c015800b820a 0x9c203400d800e) (w 0x1ec03c8122802f 0x19c0268a150d1a 0x2d8401387a1091a 0x5c1ed8013046e)) (q (w 0x1400680150056 0x1bc09d8b80803f 0x1a3415a807b0a76 0x28543e58031041a) (w 0xbfc2e280fb0002 0xf6c009823716c2 0x3400a802b002e 0x600f8005000e))))) (q (q (q (q (w 0xa0c18082f30161 0x20c42fa88f3003a 0x104026868d09d2 0x3c45768031065e) (w 0xac00b83db0002 0x1c27a80130022 0x5411b800d16c2 0x6ec2b38063000a)) (q (w 0x1e8401c80348003 0x4c0b88015004e 0x17c451c40058002 0x2045948135151e) (w 0xc2e281e9080e 0x5c400a8005004e 0x159c000801302ce 0x1224011400580c6))) (q (q (w 0xbc01283490752 0x7b40b3804715e2 0x6c0ec84ab0016 0x9c0008003001e) (w 0x603180050056 0x1e411a83dd00a1 0xb2c4d78020800b 0x101c17f81bb0f5a)) (q (w 0x2457a80a30e9a 0x58401380030962 0xba003c0130266 0x1244e0805904fe) (w 0xac08281cd068a 0x11a004c0270026 0x19fc04484a30b2a 0x19d4213400b8006)))) (q (q (q (w 0x3650a88410d06 0x334217808d0d19 0xec0c480a71262 0x17e400683d707b2) (w 0xb2c1198a410bda 0x16542518056801b 0x275c2d88931081a 0x193433a883510ea)) (q (w 0x401386470c92 0xc8439f800c801f 0xc1c182800f0606 0x5a43a682cb0016) (w 0x64080800503d2 0x3ec12e804306b2 0xbfc04f81bb0f5a 0x2b0404080a3080e))) (q (q (w 0x4001805d00a6 0x1c01380130056 0x4c2002c00916c2 0x11c324803f0b2a) (w 0x12ac12e88d3009e 0x1d3405182ff0596 0x2c7c02e8ac103d2 0xc0b3817102da)) (q (w 0x14009802b004e 0x18400040038002 0x12280630006 0x0) (w 0x0 0x0 0x0 0x0))))))))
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
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H1_R1_H4_R1_H4_R1_H4_R1_H3_R1_H1_R1_H1_R1_H3_R1_H3_R1_H1_R1.H2 := by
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
  have Z27 := (m.upC 0 1 [2, 32] (by decide))
  have Z28 := (m.upC 0 1 [4, 8] (by decide))
  have Z29 := (m.upC 0 1 [4, 16] (by decide))
  have Z30 := (m.upC 0 1 [4, 32] (by decide))
  have Z31 := (m.upC 0 1 [8, 16] (by decide))
  have Z32 := (m.upC 0 1 [8, 32] (by decide))
  have Z34 := (m.lowC 0 1 [1, 2, 4, 8, 16, 32] (by decide))
  have Z88 := (m.sepC 2 (by decide))
  have Z89 := (m.upC 2 0 [3, 0, 6] (by decide))
  have Z91 := (m.upC 2 0 [3, 0, 18] (by decide))
  have Z92 := (m.upC 2 0 [3, 0, 34] (by decide))
  have Z99 := (m.upC 2 0 [0, 6, 10] (by decide))
  have Z100 := (m.upC 2 0 [0, 6, 18] (by decide))
  have Z101 := (m.upC 2 0 [0, 6, 34] (by decide))
  have Z102 := (m.upC 2 0 [0, 10, 18] (by decide))
  have Z117 := (m.upC 2 1 [3, 0, 18] (by decide))
  have Z125 := (m.upC 2 1 [0, 6, 10] (by decide))
  have Z126 := (m.upC 2 1 [0, 6, 18] (by decide))
  have Z127 := (m.upC 2 1 [0, 6, 34] (by decide))
  have Z128 := (m.upC 2 1 [0, 10, 18] (by decide))
  have Z129 := (m.upC 2 1 [0, 10, 34] (by decide))
  have Z130 := (m.upC 2 1 [0, 18, 34] (by decide))
  have Z139 := (m.lowC 2 1 [3, 6, 10, 18, 34] (by decide))
  have Z141 := (m.sepC 3 (by decide))
  have Z164 := (m.lowC 3 0 [2, 1, 7, 19, 35] (by decide))
  have Z172 := (m.upC 3 1 [2, 7, 11] (by decide))
  have Z175 := (m.upC 3 1 [2, 11, 19] (by decide))
  have Z176 := (m.upC 3 1 [2, 11, 35] (by decide))
  have Z186 := (m.upC 3 1 [7, 19, 35] (by decide))
  have Z188 := (m.lowC 3 1 [2, 1, 7, 11, 19] (by decide))
  have Z194 := (m.sepC 4 (by decide))
  have Z205 := (m.upC 4 0 [6, 0, 12] (by decide))
  have Z206 := (m.upC 4 0 [6, 0, 20] (by decide))
  have Z207 := (m.upC 4 0 [6, 0, 36] (by decide))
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
  have Z276 := (m.upC 5 1 [4, 7, 21] (by decide))
  have Z281 := (m.upC 5 1 [4, 13, 21] (by decide))
  have Z295 := (m.lowC 5 1 [4, 7, 1, 13, 37] (by decide))
  have Z296 := (m.lowC 5 1 [4, 7, 1, 21, 37] (by decide))
  have Z299 := (m.lowC 5 1 [7, 1, 13, 21, 37] (by decide))
  have Z300 := (m.sepC 6 (by decide))
  have Z302 := (m.upC 6 0 [7, 4, 14] (by decide))
  have Z305 := (m.upC 6 0 [7, 2, 14] (by decide))
  have Z308 := (m.upC 6 0 [7, 14, 22] (by decide))
  have Z309 := (m.upC 6 0 [7, 14, 38] (by decide))
  have Z310 := (m.upC 6 0 [7, 22, 38] (by decide))
  have Z314 := (m.upC 6 0 [4, 14, 22] (by decide))
  have Z317 := (m.upC 6 0 [2, 14, 22] (by decide))
  have Z320 := (m.upC 6 0 [14, 22, 38] (by decide))
  have Z328 := (m.upC 6 1 [7, 4, 14] (by decide))
  have Z329 := (m.upC 6 1 [7, 4, 22] (by decide))
  have Z330 := (m.upC 6 1 [7, 4, 38] (by decide))
  have Z332 := (m.upC 6 1 [7, 2, 22] (by decide))
  have Z333 := (m.upC 6 1 [7, 2, 38] (by decide))
  have Z334 := (m.upC 6 1 [7, 14, 22] (by decide))
  have Z336 := (m.upC 6 1 [7, 22, 38] (by decide))
  have Z340 := (m.upC 6 1 [4, 14, 22] (by decide))
  have Z341 := (m.upC 6 1 [4, 14, 38] (by decide))
  have Z342 := (m.upC 6 1 [4, 22, 38] (by decide))
  have Z343 := (m.upC 6 1 [2, 14, 22] (by decide))
  have Z344 := (m.upC 6 1 [2, 14, 38] (by decide))
  have Z345 := (m.upC 6 1 [2, 22, 38] (by decide))
  have Z346 := (m.upC 6 1 [14, 22, 38] (by decide))
  have Z348 := (m.lowC 6 1 [7, 4, 2, 14, 38] (by decide))
  have Z349 := (m.lowC 6 1 [7, 4, 2, 22, 38] (by decide))
  have Z372 := (m.upC 7 0 [3, 23, 39] (by decide))
  have Z377 := (m.lowC 7 0 [6, 5, 15, 23, 39] (by decide))
  have Z378 := (m.lowC 7 0 [6, 3, 15, 23, 39] (by decide))
  have Z394 := (m.upC 7 1 [5, 15, 39] (by decide))
  have Z402 := (m.lowC 7 1 [6, 5, 3, 23, 39] (by decide))
  have Z406 := (m.sepC 8 (by decide))
  have Z411 := (m.upC 8 0 [9, 12, 0] (by decide))
  have Z414 := (m.upC 8 0 [9, 0, 24] (by decide))
  have Z417 := (m.upC 8 0 [10, 12, 0] (by decide))
  have Z421 := (m.upC 8 0 [10, 0, 40] (by decide))
  have Z423 := (m.upC 8 0 [12, 0, 24] (by decide))
  have Z424 := (m.upC 8 0 [12, 0, 40] (by decide))
  have Z426 := (m.upC 8 0 [0, 24, 40] (by decide))
  have Z440 := (m.upC 8 1 [9, 0, 24] (by decide))
  have Z443 := (m.upC 8 1 [10, 12, 0] (by decide))
  have Z446 := (m.upC 8 1 [10, 0, 24] (by decide))
  have Z447 := (m.upC 8 1 [10, 0, 40] (by decide))
  have Z449 := (m.upC 8 1 [12, 0, 24] (by decide))
  have Z450 := (m.upC 8 1 [12, 0, 40] (by decide))
  have Z452 := (m.upC 8 1 [0, 24, 40] (by decide))
  have Z471 := (m.upC 9 0 [11, 13, 25] (by decide))
  have Z472 := (m.upC 9 0 [11, 13, 41] (by decide))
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
  have Z528 := (m.upC 10 0 [8, 26, 42] (by decide))
  have Z529 := (m.upC 10 0 [14, 2, 26] (by decide))
  have Z530 := (m.upC 10 0 [14, 2, 42] (by decide))
  have Z531 := (m.upC 10 0 [14, 26, 42] (by decide))
  have Z532 := (m.upC 10 0 [2, 26, 42] (by decide))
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
  have Z588 := (m.lowC 11 0 [10, 9, 15, 27, 43] (by decide))
  have Z590 := (m.lowC 11 0 [10, 15, 3, 27, 43] (by decide))
  have Z591 := (m.lowC 11 0 [9, 15, 3, 27, 43] (by decide))
  have Z596 := (m.upC 11 1 [10, 15, 3] (by decide))
  have Z598 := (m.upC 11 1 [10, 15, 43] (by decide))
  have Z610 := (m.upC 11 1 [15, 27, 43] (by decide))
  have Z615 := (m.lowC 11 1 [10, 9, 3, 27, 43] (by decide))
  have Z618 := (m.sepC 12 (by decide))
  have Z619 := (m.upC 12 0 [13, 14, 8] (by decide))
  have Z620 := (m.upC 12 0 [13, 14, 4] (by decide))
  have Z621 := (m.upC 12 0 [13, 14, 28] (by decide))
  have Z630 := (m.upC 12 0 [14, 8, 28] (by decide))
  have Z632 := (m.upC 12 0 [14, 4, 28] (by decide))
  have Z643 := (m.lowC 12 0 [13, 8, 4, 28, 44] (by decide))
  have Z648 := (m.upC 12 1 [13, 14, 44] (by decide))
  have Z651 := (m.upC 12 1 [13, 8, 44] (by decide))
  have Z653 := (m.upC 12 1 [13, 4, 44] (by decide))
  have Z657 := (m.upC 12 1 [14, 8, 44] (by decide))
  have Z659 := (m.upC 12 1 [14, 4, 44] (by decide))
  have Z665 := (m.lowC 12 1 [13, 14, 8, 4, 28] (by decide))
  have Z671 := (m.sepC 13 (by decide))
  have Z677 := (m.upC 13 0 [12, 9, 29] (by decide))
  have Z681 := (m.upC 13 0 [12, 29, 45] (by decide))
  have Z690 := (m.upC 13 0 [9, 29, 45] (by decide))
  have Z700 := (m.upC 13 1 [12, 15, 29] (by decide))
  have Z712 := (m.upC 13 1 [15, 5, 45] (by decide))
  have Z713 := (m.upC 13 1 [15, 29, 45] (by decide))
  have Z722 := (m.lowC 13 1 [12, 9, 5, 29, 45] (by decide))
  have Z724 := (m.sepC 14 (by decide))
  have Z735 := (m.upC 14 0 [12, 10, 6] (by decide))
  have Z747 := (m.lowC 14 0 [15, 12, 10, 30, 46] (by decide))
  have Z748 := (m.lowC 14 0 [15, 12, 6, 30, 46] (by decide))
  have Z749 := (m.lowC 14 0 [15, 10, 6, 30, 46] (by decide))
  have Z751 := (m.upC 14 1 [15, 12, 10] (by decide))
  have Z755 := (m.upC 14 1 [15, 10, 6] (by decide))
  have Z759 := (m.upC 14 1 [15, 6, 46] (by decide))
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
  have Z825 := (m.lowC 15 1 [14, 13, 11, 7, 47] (by decide))
  have Z826 := (m.lowC 15 1 [14, 13, 11, 31, 47] (by decide))
  have Z827 := (m.lowC 15 1 [14, 13, 7, 31, 47] (by decide))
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
  have Z887 := (m.upC 17 0 [16, 25] (by decide))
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
  have Z935 := (m.upC 18 0 [22, 26, 50] (by decide))
  have Z938 := (m.lowC 18 0 [19, 16, 22, 26, 2] (by decide))
  have Z940 := (m.lowC 18 0 [19, 16, 22, 2, 50] (by decide))
  have Z941 := (m.lowC 18 0 [19, 16, 26, 2, 50] (by decide))
  have Z948 := (m.upC 18 1 [19, 22, 26] (by decide))
  have Z949 := (m.upC 18 1 [19, 22, 2] (by decide))
  have Z950 := (m.upC 18 1 [19, 22, 50] (by decide))
  have Z951 := (m.upC 18 1 [19, 26, 2] (by decide))
  have Z952 := (m.upC 18 1 [19, 26, 50] (by decide))
  have Z960 := (m.upC 18 1 [22, 26, 2] (by decide))
  have Z961 := (m.upC 18 1 [22, 26, 50] (by decide))
  have Z962 := (m.upC 18 1 [22, 2, 50] (by decide))
  have Z963 := (m.upC 18 1 [26, 2, 50] (by decide))
  have Z966 := (m.lowC 18 1 [19, 16, 22, 2, 50] (by decide))
  have Z967 := (m.lowC 18 1 [19, 16, 26, 2, 50] (by decide))
  have Z971 := (m.upC 19 0 [18, 17, 23] (by decide))
  have Z972 := (m.upC 19 0 [18, 17, 27] (by decide))
  have Z982 := (m.upC 19 0 [17, 23, 3] (by decide))
  have Z983 := (m.upC 19 0 [17, 23, 51] (by decide))
  have Z984 := (m.upC 19 0 [17, 27, 3] (by decide))
  have Z985 := (m.upC 19 0 [17, 27, 51] (by decide))
  have Z997 := (m.upC 19 1 [18, 17, 23] (by decide))
  have Z998 := (m.upC 19 1 [18, 17, 27] (by decide))
  have Z999 := (m.upC 19 1 [18, 17, 3] (by decide))
  have Z1000 := (m.upC 19 1 [18, 17, 51] (by decide))
  have Z1007 := (m.upC 19 1 [17, 23, 27] (by decide))
  have Z1009 := (m.upC 19 1 [17, 23, 51] (by decide))
  have Z1011 := (m.upC 19 1 [17, 27, 51] (by decide))
  have Z1021 := (m.lowC 19 1 [18, 23, 27, 3, 51] (by decide))
  have Z1038 := (m.upC 20 0 [22, 28, 52] (by decide))
  have Z1052 := (m.upC 20 1 [21, 22, 4] (by decide))
  have Z1071 := (m.lowC 20 1 [21, 22, 16, 28, 52] (by decide))
  have Z1074 := (m.lowC 20 1 [21, 16, 28, 4, 52] (by decide))
  have Z1075 := (m.lowC 20 1 [22, 16, 28, 4, 52] (by decide))
  have Z1076 := (m.sepC 21 (by decide))
  have Z1081 := (m.upC 21 0 [20, 17, 29] (by decide))
  have Z1087 := (m.upC 21 0 [23, 17, 29] (by decide))
  have Z1093 := (m.upC 21 0 [17, 29, 5] (by decide))
  have Z1094 := (m.upC 21 0 [17, 29, 53] (by decide))
  have Z1103 := (m.upC 21 1 [20, 23, 17] (by decide))
  have Z1109 := (m.upC 21 1 [20, 17, 53] (by decide))
  have Z1113 := (m.upC 21 1 [23, 17, 29] (by decide))
  have Z1115 := (m.upC 21 1 [23, 17, 53] (by decide))
  have Z1120 := (m.upC 21 1 [17, 29, 53] (by decide))
  have Z1126 := (m.lowC 21 1 [20, 23, 29, 5, 53] (by decide))
  have Z1129 := (m.sepC 22 (by decide))
  have Z1130 := (m.upC 22 0 [23, 20, 18] (by decide))
  have Z1135 := (m.upC 22 0 [23, 18, 6] (by decide))
  have Z1151 := (m.lowC 22 0 [23, 20, 18, 30, 54] (by decide))
  have Z1153 := (m.lowC 22 0 [23, 20, 30, 6, 54] (by decide))
  have Z1154 := (m.lowC 22 0 [23, 18, 30, 6, 54] (by decide))
  have Z1155 := (m.lowC 22 0 [20, 18, 30, 6, 54] (by decide))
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
  have Z1197 := (m.upC 23 0 [21, 31, 55] (by decide))
  have Z1199 := (m.upC 23 0 [19, 31, 7] (by decide))
  have Z1200 := (m.upC 23 0 [19, 31, 55] (by decide))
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
  have Z1232 := (m.lowC 23 1 [22, 21, 31, 7, 55] (by decide))
  have Z1233 := (m.lowC 23 1 [22, 19, 31, 7, 55] (by decide))
  have Z1234 := (m.lowC 23 1 [21, 19, 31, 7, 55] (by decide))
  have Z1235 := (m.sepC 24 (by decide))
  have Z1260 := (m.lowC 24 0 [25, 28, 16, 8, 56] (by decide))
  have Z1265 := (m.upC 24 1 [25, 26, 56] (by decide))
  have Z1277 := (m.upC 24 1 [26, 8, 56] (by decide))
  have Z1282 := (m.lowC 24 1 [25, 26, 28, 16, 8] (by decide))
  have Z1286 := (m.lowC 24 1 [25, 28, 16, 8, 56] (by decide))
  have Z1288 := (m.sepC 25 (by decide))
  have Z1290 := (m.upC 25 0 [24, 27, 17] (by decide))
  have Z1293 := (m.upC 25 0 [24, 29, 17] (by decide))
  have Z1297 := (m.upC 25 0 [24, 17, 57] (by decide))
  have Z1299 := (m.upC 25 0 [27, 29, 17] (by decide))
  have Z1303 := (m.upC 25 0 [27, 17, 57] (by decide))
  have Z1306 := (m.upC 25 0 [29, 17, 57] (by decide))
  have Z1308 := (m.upC 25 0 [17, 9, 57] (by decide))
  have Z1316 := (m.upC 25 1 [24, 27, 17] (by decide))
  have Z1319 := (m.upC 25 1 [24, 29, 17] (by decide))
  have Z1322 := (m.upC 25 1 [24, 17, 9] (by decide))
  have Z1323 := (m.upC 25 1 [24, 17, 57] (by decide))
  have Z1325 := (m.upC 25 1 [27, 29, 17] (by decide))
  have Z1329 := (m.upC 25 1 [27, 17, 57] (by decide))
  have Z1332 := (m.upC 25 1 [29, 17, 57] (by decide))
  have Z1341 := (m.sepC 26 (by decide))
  have Z1349 := (m.upC 26 0 [27, 18, 10] (by decide))
  have Z1363 := (m.lowC 26 0 [27, 24, 30, 18, 58] (by decide))
  have Z1364 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1366 := (m.lowC 26 0 [27, 30, 18, 10, 58] (by decide))
  have Z1367 := (m.lowC 26 0 [24, 30, 18, 10, 58] (by decide))
  have Z1369 := (m.upC 26 1 [27, 24, 18] (by decide))
  have Z1370 := (m.upC 26 1 [27, 24, 10] (by decide))
  have Z1381 := (m.upC 26 1 [24, 18, 10] (by decide))
  have Z1389 := (m.lowC 26 1 [27, 24, 30, 18, 58] (by decide))
  have Z1390 := (m.lowC 26 1 [27, 24, 30, 10, 58] (by decide))
  have Z1391 := (m.lowC 26 1 [27, 24, 18, 10, 58] (by decide))
  have Z1392 := (m.lowC 26 1 [27, 30, 18, 10, 58] (by decide))
  have Z1393 := (m.lowC 26 1 [24, 30, 18, 10, 58] (by decide))
  have Z1394 := (m.sepC 27 (by decide))
  have Z1395 := (m.upC 27 0 [26, 25, 31] (by decide))
  have Z1398 := (m.upC 27 0 [26, 25, 59] (by decide))
  have Z1399 := (m.upC 27 0 [26, 31, 19] (by decide))
  have Z1400 := (m.upC 27 0 [26, 31, 11] (by decide))
  have Z1401 := (m.upC 27 0 [26, 31, 59] (by decide))
  have Z1403 := (m.upC 27 0 [26, 19, 59] (by decide))
  have Z1404 := (m.upC 27 0 [26, 11, 59] (by decide))
  have Z1406 := (m.upC 27 0 [25, 31, 11] (by decide))
  have Z1407 := (m.upC 27 0 [25, 31, 59] (by decide))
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
  have Z1433 := (m.upC 27 1 [25, 31, 59] (by decide))
  have Z1436 := (m.upC 27 1 [25, 11, 59] (by decide))
  have Z1438 := (m.upC 27 1 [31, 19, 59] (by decide))
  have Z1439 := (m.upC 27 1 [31, 11, 59] (by decide))
  have Z1440 := (m.upC 27 1 [19, 11, 59] (by decide))
  have Z1441 := (m.lowC 27 1 [26, 25, 31, 19, 11] (by decide))
  have Z1442 := (m.lowC 27 1 [26, 25, 31, 19, 59] (by decide))
  have Z1446 := (m.lowC 27 1 [25, 31, 19, 11, 59] (by decide))
  have Z1454 := (m.upC 28 0 [29, 24, 60] (by decide))
  have Z1456 := (m.upC 28 0 [29, 20, 60] (by decide))
  have Z1457 := (m.upC 28 0 [29, 12, 60] (by decide))
  have Z1466 := (m.upC 28 0 [24, 12, 60] (by decide))
  have Z1467 := (m.upC 28 0 [20, 12, 60] (by decide))
  have Z1468 := (m.lowC 28 0 [29, 30, 24, 20, 12] (by decide))
  have Z1500 := (m.sepC 29 (by decide))
  have Z1501 := (m.upC 29 0 [28, 31, 25] (by decide))
  have Z1502 := (m.upC 29 0 [28, 31, 21] (by decide))
  have Z1503 := (m.upC 29 0 [28, 31, 13] (by decide))
  have Z1512 := (m.upC 29 0 [31, 25, 13] (by decide))
  have Z1514 := (m.upC 29 0 [31, 21, 13] (by decide))
  have Z1525 := (m.lowC 29 0 [28, 25, 21, 13, 61] (by decide))
  have Z1539 := (m.upC 29 1 [31, 25, 61] (by decide))
  have Z1540 := (m.upC 29 1 [31, 21, 13] (by decide))
  have Z1541 := (m.upC 29 1 [31, 21, 61] (by decide))
  have Z1542 := (m.upC 29 1 [31, 13, 61] (by decide))
  have Z1545 := (m.upC 29 1 [25, 13, 61] (by decide))
  have Z1546 := (m.upC 29 1 [21, 13, 61] (by decide))
  have Z1547 := (m.lowC 29 1 [28, 31, 25, 21, 13] (by decide))
  have Z1606 := (m.sepC 31 (by decide))
  have Z1617 := (m.upC 31 0 [29, 27, 23] (by decide))
  have Z1629 := (m.lowC 31 0 [30, 29, 27, 15, 63] (by decide))
  have Z1630 := (m.lowC 31 0 [30, 29, 23, 15, 63] (by decide))
  have Z1631 := (m.lowC 31 0 [30, 27, 23, 15, 63] (by decide))
  have Z1643 := (m.upC 31 1 [29, 27, 23] (by decide))
  have Z1644 := (m.upC 31 1 [29, 27, 15] (by decide))
  have Z1646 := (m.upC 31 1 [29, 23, 15] (by decide))
  have Z1649 := (m.upC 31 1 [27, 23, 15] (by decide))
  have Z1654 := (m.lowC 31 1 [30, 29, 27, 23, 63] (by decide))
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
  have Z1720 := (m.upC 33 0 [35, 41] (by decide))
  have Z1723 := (m.upC 33 0 [37, 41] (by decide))
  have Z1729 := (m.lowC 33 0 [32, 35, 37, 41, 49, 1] (by decide))
  have Z1730 := (m.upC 33 1 [32, 35] (by decide))
  have Z1731 := (m.upC 33 1 [32, 37] (by decide))
  have Z1732 := (m.upC 33 1 [32, 41] (by decide))
  have Z1735 := (m.upC 33 1 [35, 37] (by decide))
  have Z1736 := (m.upC 33 1 [35, 41] (by decide))
  have Z1737 := (m.upC 33 1 [35, 49] (by decide))
  have Z1739 := (m.upC 33 1 [37, 41] (by decide))
  have Z1742 := (m.upC 33 1 [41, 49] (by decide))
  have Z1745 := (m.lowC 33 1 [32, 35, 37, 41, 49, 1] (by decide))
  have Z1746 := (m.sepC 34 (by decide))
  have Z1751 := (m.upC 34 0 [35, 38, 42] (by decide))
  have Z1763 := (m.upC 34 0 [38, 42, 50] (by decide))
  have Z1769 := (m.lowC 34 0 [35, 32, 38, 50, 2] (by decide))
  have Z1778 := (m.upC 34 1 [35, 38, 50] (by decide))
  have Z1779 := (m.upC 34 1 [35, 38, 2] (by decide))
  have Z1780 := (m.upC 34 1 [35, 42, 50] (by decide))
  have Z1789 := (m.upC 34 1 [38, 42, 50] (by decide))
  have Z1790 := (m.upC 34 1 [38, 42, 2] (by decide))
  have Z1791 := (m.upC 34 1 [38, 50, 2] (by decide))
  have Z1792 := (m.upC 34 1 [42, 50, 2] (by decide))
  have Z1794 := (m.lowC 34 1 [35, 32, 38, 42, 2] (by decide))
  have Z1795 := (m.lowC 34 1 [35, 32, 38, 50, 2] (by decide))
  have Z1796 := (m.lowC 34 1 [35, 32, 42, 50, 2] (by decide))
  have Z1798 := (m.lowC 34 1 [32, 38, 42, 50, 2] (by decide))
  have Z1799 := (m.sepC 35 (by decide))
  have Z1800 := (m.upC 35 0 [34, 33, 39] (by decide))
  have Z1802 := (m.upC 35 0 [34, 33, 51] (by decide))
  have Z1803 := (m.upC 35 0 [34, 33, 3] (by decide))
  have Z1811 := (m.upC 35 0 [33, 39, 51] (by decide))
  have Z1812 := (m.upC 35 0 [33, 39, 3] (by decide))
  have Z1814 := (m.upC 35 0 [33, 43, 3] (by decide))
  have Z1815 := (m.upC 35 0 [33, 51, 3] (by decide))
  have Z1826 := (m.upC 35 1 [34, 33, 39] (by decide))
  have Z1827 := (m.upC 35 1 [34, 33, 43] (by decide))
  have Z1828 := (m.upC 35 1 [34, 33, 51] (by decide))
  have Z1829 := (m.upC 35 1 [34, 33, 3] (by decide))
  have Z1836 := (m.upC 35 1 [33, 39, 43] (by decide))
  have Z1837 := (m.upC 35 1 [33, 39, 51] (by decide))
  have Z1839 := (m.upC 35 1 [33, 43, 51] (by decide))
  have Z1840 := (m.upC 35 1 [33, 43, 3] (by decide))
  have Z1850 := (m.lowC 35 1 [34, 39, 43, 51, 3] (by decide))
  have Z1852 := (m.sepC 36 (by decide))
  have Z1868 := (m.upC 36 0 [38, 52, 4] (by decide))
  have Z1877 := (m.lowC 36 0 [37, 32, 44, 52, 4] (by decide))
  have Z1880 := (m.upC 36 1 [37, 38, 44] (by decide))
  have Z1887 := (m.upC 36 1 [37, 44, 4] (by decide))
  have Z1893 := (m.upC 36 1 [38, 44, 4] (by decide))
  have Z1901 := (m.lowC 36 1 [37, 38, 32, 52, 4] (by decide))
  have Z1916 := (m.upC 37 0 [39, 33, 45] (by decide))
  have Z1917 := (m.upC 37 0 [39, 33, 53] (by decide))
  have Z1923 := (m.upC 37 0 [33, 45, 5] (by decide))
  have Z1932 := (m.upC 37 1 [36, 39, 33] (by decide))
  have Z1936 := (m.upC 37 1 [36, 33, 45] (by decide))
  have Z1937 := (m.upC 37 1 [36, 33, 53] (by decide))
  have Z1938 := (m.upC 37 1 [36, 33, 5] (by decide))
  have Z1942 := (m.upC 37 1 [39, 33, 45] (by decide))
  have Z1943 := (m.upC 37 1 [39, 33, 53] (by decide))
  have Z1948 := (m.upC 37 1 [33, 45, 53] (by decide))
  have Z1949 := (m.upC 37 1 [33, 45, 5] (by decide))
  have Z1958 := (m.sepC 38 (by decide))
  have Z1979 := (m.lowC 38 0 [39, 36, 34, 46, 54] (by decide))
  have Z1982 := (m.lowC 38 0 [39, 36, 46, 54, 6] (by decide))
  have Z1983 := (m.lowC 38 0 [39, 34, 46, 54, 6] (by decide))
  have Z1984 := (m.lowC 38 0 [36, 34, 46, 54, 6] (by decide))
  have Z1987 := (m.upC 38 1 [39, 36, 54] (by decide))
  have Z1988 := (m.upC 38 1 [39, 36, 6] (by decide))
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
  have Z2029 := (m.upC 39 0 [35, 47, 7] (by decide))
  have Z2031 := (m.upC 39 0 [47, 55, 7] (by decide))
  have Z2039 := (m.upC 39 1 [38, 37, 47] (by decide))
  have Z2040 := (m.upC 39 1 [38, 37, 55] (by decide))
  have Z2041 := (m.upC 39 1 [38, 37, 7] (by decide))
  have Z2042 := (m.upC 39 1 [38, 35, 47] (by decide))
  have Z2043 := (m.upC 39 1 [38, 35, 55] (by decide))
  have Z2044 := (m.upC 39 1 [38, 35, 7] (by decide))
  have Z2045 := (m.upC 39 1 [38, 47, 55] (by decide))
  have Z2047 := (m.upC 39 1 [38, 55, 7] (by decide))
  have Z2051 := (m.upC 39 1 [37, 47, 55] (by decide))
  have Z2052 := (m.upC 39 1 [37, 47, 7] (by decide))
  have Z2053 := (m.upC 39 1 [37, 55, 7] (by decide))
  have Z2054 := (m.upC 39 1 [35, 47, 55] (by decide))
  have Z2055 := (m.upC 39 1 [35, 47, 7] (by decide))
  have Z2056 := (m.upC 39 1 [35, 55, 7] (by decide))
  have Z2059 := (m.lowC 39 1 [38, 37, 35, 47, 7] (by decide))
  have Z2061 := (m.lowC 39 1 [38, 37, 47, 55, 7] (by decide))
  have Z2062 := (m.lowC 39 1 [38, 35, 47, 55, 7] (by decide))
  have Z2064 := (m.sepC 40 (by decide))
  have Z2068 := (m.upC 40 0 [41, 42, 8] (by decide))
  have Z2089 := (m.lowC 40 0 [41, 44, 32, 56, 8] (by decide))
  have Z2091 := (m.upC 40 1 [41, 42, 44] (by decide))
  have Z2093 := (m.upC 40 1 [41, 42, 56] (by decide))
  have Z2096 := (m.upC 40 1 [41, 44, 56] (by decide))
  have Z2102 := (m.upC 40 1 [42, 44, 56] (by decide))
  have Z2103 := (m.upC 40 1 [42, 44, 8] (by decide))
  have Z2106 := (m.upC 40 1 [42, 56, 8] (by decide))
  have Z2109 := (m.upC 40 1 [44, 56, 8] (by decide))
  have Z2114 := (m.lowC 40 1 [41, 42, 32, 56, 8] (by decide))
  have Z2117 := (m.sepC 41 (by decide))
  have Z2122 := (m.upC 41 0 [40, 45, 33] (by decide))
  have Z2125 := (m.upC 41 0 [40, 33, 57] (by decide))
  have Z2131 := (m.upC 41 0 [43, 33, 57] (by decide))
  have Z2134 := (m.upC 41 0 [45, 33, 57] (by decide))
  have Z2135 := (m.upC 41 0 [45, 33, 9] (by decide))
  have Z2137 := (m.upC 41 0 [33, 57, 9] (by decide))
  have Z2145 := (m.upC 41 1 [40, 43, 33] (by decide))
  have Z2148 := (m.upC 41 1 [40, 45, 33] (by decide))
  have Z2151 := (m.upC 41 1 [40, 33, 57] (by decide))
  have Z2154 := (m.upC 41 1 [43, 45, 33] (by decide))
  have Z2157 := (m.upC 41 1 [43, 33, 57] (by decide))
  have Z2160 := (m.upC 41 1 [45, 33, 57] (by decide))
  have Z2170 := (m.sepC 42 (by decide))
  have Z2179 := (m.upC 42 0 [43, 34, 10] (by decide))
  have Z2191 := (m.lowC 42 0 [43, 40, 46, 34, 58] (by decide))
  have Z2193 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
  have Z2195 := (m.lowC 42 0 [43, 46, 34, 58, 10] (by decide))
  have Z2196 := (m.lowC 42 0 [40, 46, 34, 58, 10] (by decide))
  have Z2200 := (m.upC 42 1 [43, 40, 10] (by decide))
  have Z2203 := (m.upC 42 1 [43, 46, 10] (by decide))
  have Z2205 := (m.upC 42 1 [43, 34, 10] (by decide))
  have Z2211 := (m.upC 42 1 [40, 34, 10] (by decide))
  have Z2217 := (m.lowC 42 1 [43, 40, 46, 34, 58] (by decide))
  have Z2219 := (m.lowC 42 1 [43, 40, 46, 58, 10] (by decide))
  have Z2221 := (m.lowC 42 1 [43, 46, 34, 58, 10] (by decide))
  have Z2222 := (m.lowC 42 1 [40, 46, 34, 58, 10] (by decide))
  have Z2223 := (m.sepC 43 (by decide))
  have Z2224 := (m.upC 43 0 [42, 41, 47] (by decide))
  have Z2228 := (m.upC 43 0 [42, 47, 35] (by decide))
  have Z2229 := (m.upC 43 0 [42, 47, 59] (by decide))
  have Z2230 := (m.upC 43 0 [42, 47, 11] (by decide))
  have Z2233 := (m.upC 43 0 [42, 59, 11] (by decide))
  have Z2240 := (m.upC 43 0 [47, 35, 59] (by decide))
  have Z2242 := (m.upC 43 0 [47, 59, 11] (by decide))
  have Z2252 := (m.upC 43 1 [42, 41, 59] (by decide))
  have Z2253 := (m.upC 43 1 [42, 41, 11] (by decide))
  have Z2255 := (m.upC 43 1 [42, 47, 59] (by decide))
  have Z2256 := (m.upC 43 1 [42, 47, 11] (by decide))
  have Z2257 := (m.upC 43 1 [42, 35, 59] (by decide))
  have Z2258 := (m.upC 43 1 [42, 35, 11] (by decide))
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
  have Z2303 := (m.upC 44 1 [45, 46, 40] (by decide))
  have Z2307 := (m.upC 44 1 [45, 40, 36] (by decide))
  have Z2309 := (m.upC 44 1 [45, 40, 12] (by decide))
  have Z2320 := (m.upC 44 1 [40, 36, 12] (by decide))
  have Z2323 := (m.lowC 44 1 [45, 46, 40, 36, 60] (by decide))
  have Z2324 := (m.lowC 44 1 [45, 46, 40, 36, 12] (by decide))
  have Z2325 := (m.lowC 44 1 [45, 46, 40, 60, 12] (by decide))
  have Z2326 := (m.lowC 44 1 [45, 46, 36, 60, 12] (by decide))
  have Z2327 := (m.lowC 44 1 [45, 40, 36, 60, 12] (by decide))
  have Z2328 := (m.lowC 44 1 [46, 40, 36, 60, 12] (by decide))
  have Z2329 := (m.sepC 45 (by decide))
  have Z2342 := (m.upC 45 0 [47, 41, 13] (by decide))
  have Z2344 := (m.upC 45 0 [47, 37, 13] (by decide))
  have Z2354 := (m.lowC 45 0 [44, 41, 37, 61, 13] (by decide))
  have Z2358 := (m.upC 45 1 [44, 47, 61] (by decide))
  have Z2361 := (m.upC 45 1 [44, 41, 61] (by decide))
  have Z2363 := (m.upC 45 1 [44, 37, 61] (by decide))
  have Z2365 := (m.upC 45 1 [44, 61, 13] (by decide))
  have Z2367 := (m.upC 45 1 [47, 41, 61] (by decide))
  have Z2369 := (m.upC 45 1 [47, 37, 61] (by decide))
  have Z2375 := (m.upC 45 1 [37, 61, 13] (by decide))
  have Z2411 := (m.upC 46 1 [47, 44, 62] (by decide))
  have Z2414 := (m.upC 46 1 [47, 42, 62] (by decide))
  have Z2416 := (m.upC 46 1 [47, 38, 62] (by decide))
  have Z2420 := (m.upC 46 1 [44, 42, 62] (by decide))
  have Z2422 := (m.upC 46 1 [44, 38, 62] (by decide))
  have Z2424 := (m.upC 46 1 [44, 62, 14] (by decide))
  have Z2425 := (m.upC 46 1 [42, 38, 62] (by decide))
  have Z2427 := (m.upC 46 1 [42, 62, 14] (by decide))
  have Z2428 := (m.upC 46 1 [38, 62, 14] (by decide))
  have Z2435 := (m.sepC 47 (by decide))
  have Z2446 := (m.upC 47 0 [45, 43, 39] (by decide))
  have Z2457 := (m.lowC 47 0 [46, 45, 43, 39, 15] (by decide))
  have Z2458 := (m.lowC 47 0 [46, 45, 43, 63, 15] (by decide))
  have Z2459 := (m.lowC 47 0 [46, 45, 39, 63, 15] (by decide))
  have Z2460 := (m.lowC 47 0 [46, 43, 39, 63, 15] (by decide))
  have Z2468 := (m.upC 47 1 [46, 43, 15] (by decide))
  have Z2474 := (m.upC 47 1 [45, 43, 15] (by decide))
  have Z2476 := (m.upC 47 1 [45, 39, 15] (by decide))
  have Z2482 := (m.lowC 47 1 [46, 45, 43, 39, 63] (by decide))
  have Z2488 := (m.sepC 48 (by decide))
  have Z2513 := (m.lowC 48 0 [49, 52, 56, 32, 16] (by decide))
  have Z2537 := (m.lowC 48 1 [49, 50, 52, 32, 16] (by decide))
  have Z2539 := (m.lowC 48 1 [49, 52, 56, 32, 16] (by decide))
  have Z2551 := (m.upC 49 0 [48, 33, 17] (by decide))
  have Z2557 := (m.upC 49 0 [51, 33, 17] (by decide))
  have Z2561 := (m.upC 49 0 [57, 33, 17] (by decide))
  have Z2577 := (m.upC 49 1 [48, 33, 17] (by decide))
  have Z2583 := (m.upC 49 1 [51, 33, 17] (by decide))
  have Z2586 := (m.upC 49 1 [53, 33, 17] (by decide))
  have Z2587 := (m.upC 49 1 [57, 33, 17] (by decide))
  have Z2594 := (m.sepC 50 (by decide))
  have Z2604 := (m.upC 50 0 [51, 34, 18] (by decide))
  have Z2615 := (m.lowC 50 0 [51, 48, 54, 58, 34] (by decide))
  have Z2616 := (m.lowC 50 0 [51, 48, 54, 58, 18] (by decide))
  have Z2619 := (m.lowC 50 0 [51, 54, 58, 34, 18] (by decide))
  have Z2620 := (m.lowC 50 0 [48, 54, 58, 34, 18] (by decide))
  have Z2621 := (m.upC 50 1 [51, 48, 54] (by decide))
  have Z2624 := (m.upC 50 1 [51, 48, 18] (by decide))
  have Z2626 := (m.upC 50 1 [51, 54, 34] (by decide))
  have Z2627 := (m.upC 50 1 [51, 54, 18] (by decide))
  have Z2632 := (m.upC 50 1 [48, 54, 34] (by decide))
  have Z2633 := (m.upC 50 1 [48, 54, 18] (by decide))
  have Z2636 := (m.upC 50 1 [48, 34, 18] (by decide))
  have Z2639 := (m.upC 50 1 [54, 34, 18] (by decide))
  have Z2641 := (m.lowC 50 1 [51, 48, 54, 58, 34] (by decide))
  have Z2642 := (m.lowC 50 1 [51, 48, 54, 58, 18] (by decide))
  have Z2643 := (m.lowC 50 1 [51, 48, 54, 34, 18] (by decide))
  have Z2644 := (m.lowC 50 1 [51, 48, 58, 34, 18] (by decide))
  have Z2645 := (m.lowC 50 1 [51, 54, 58, 34, 18] (by decide))
  have Z2646 := (m.lowC 50 1 [48, 54, 58, 34, 18] (by decide))
  have Z2647 := (m.sepC 51 (by decide))
  have Z2652 := (m.upC 51 0 [50, 55, 59] (by decide))
  have Z2664 := (m.upC 51 0 [55, 59, 35] (by decide))
  have Z2670 := (m.lowC 51 0 [50, 49, 55, 35, 19] (by decide))
  have Z2678 := (m.upC 51 1 [50, 55, 59] (by decide))
  have Z2679 := (m.upC 51 1 [50, 55, 35] (by decide))
  have Z2680 := (m.upC 51 1 [50, 55, 19] (by decide))
  have Z2681 := (m.upC 51 1 [50, 59, 35] (by decide))
  have Z2682 := (m.upC 51 1 [50, 59, 19] (by decide))
  have Z2690 := (m.upC 51 1 [55, 59, 35] (by decide))
  have Z2691 := (m.upC 51 1 [55, 59, 19] (by decide))
  have Z2692 := (m.upC 51 1 [55, 35, 19] (by decide))
  have Z2693 := (m.upC 51 1 [59, 35, 19] (by decide))
  have Z2695 := (m.lowC 51 1 [50, 49, 55, 59, 19] (by decide))
  have Z2696 := (m.lowC 51 1 [50, 49, 55, 35, 19] (by decide))
  have Z2697 := (m.lowC 51 1 [50, 49, 59, 35, 19] (by decide))
  have Z2699 := (m.lowC 51 1 [49, 55, 59, 35, 19] (by decide))
  have Z2705 := (m.upC 52 0 [53, 48, 60] (by decide))
  have Z2708 := (m.upC 52 0 [53, 60, 36] (by decide))
  have Z2717 := (m.upC 52 0 [48, 60, 36] (by decide))
  have Z2720 := (m.upC 52 0 [60, 36, 20] (by decide))
  have Z2753 := (m.sepC 53 (by decide))
  have Z2778 := (m.lowC 53 0 [52, 49, 61, 37, 21] (by decide))
  have Z2793 := (m.upC 53 1 [55, 61, 37] (by decide))
  have Z2794 := (m.upC 53 1 [55, 61, 21] (by decide))
  have Z2795 := (m.upC 53 1 [55, 37, 21] (by decide))
  have Z2799 := (m.upC 53 1 [61, 37, 21] (by decide))
  have Z2802 := (m.lowC 53 1 [52, 55, 49, 37, 21] (by decide))
  have Z2837 := (m.upC 54 1 [55, 50, 62] (by decide))
  have Z2840 := (m.upC 54 1 [55, 62, 38] (by decide))
  have Z2841 := (m.upC 54 1 [55, 62, 22] (by decide))
  have Z2849 := (m.upC 54 1 [50, 62, 38] (by decide))
  have Z2850 := (m.upC 54 1 [50, 62, 22] (by decide))
  have Z2852 := (m.upC 54 1 [62, 38, 22] (by decide))
  have Z2855 := (m.lowC 54 1 [55, 52, 50, 38, 22] (by decide))
  have Z2859 := (m.sepC 55 (by decide))
  have Z2880 := (m.lowC 55 0 [54, 53, 51, 63, 39] (by decide))
  have Z2881 := (m.lowC 55 0 [54, 53, 51, 63, 23] (by decide))
  have Z2883 := (m.lowC 55 0 [54, 53, 63, 39, 23] (by decide))
  have Z2884 := (m.lowC 55 0 [54, 51, 63, 39, 23] (by decide))
  have Z2898 := (m.upC 55 1 [53, 51, 23] (by decide))
  have Z2901 := (m.upC 55 1 [53, 39, 23] (by decide))
  have Z2906 := (m.lowC 55 1 [54, 53, 51, 63, 39] (by decide))
  have Z2907 := (m.lowC 55 1 [54, 53, 51, 63, 23] (by decide))
  have Z2909 := (m.lowC 55 1 [54, 53, 63, 39, 23] (by decide))
  have Z2910 := (m.lowC 55 1 [54, 51, 63, 39, 23] (by decide))
  have Z2911 := (m.lowC 55 1 [53, 51, 63, 39, 23] (by decide))
  have Z2912 := (m.sepC 56 (by decide))
  have Z2917 := (m.upC 56 0 [57, 60, 48] (by decide))
  have Z2918 := (m.upC 56 0 [57, 60, 40] (by decide))
  have Z2919 := (m.upC 56 0 [57, 60, 24] (by decide))
  have Z2931 := (m.upC 56 0 [60, 40, 24] (by decide))
  have Z2946 := (m.upC 56 1 [57, 48, 40] (by decide))
  have Z2947 := (m.upC 56 1 [57, 48, 24] (by decide))
  have Z2948 := (m.upC 56 1 [57, 40, 24] (by decide))
  have Z2958 := (m.upC 56 1 [48, 40, 24] (by decide))
  have Z2959 := (m.lowC 56 1 [57, 58, 60, 48, 40] (by decide))
  have Z2960 := (m.lowC 56 1 [57, 58, 60, 48, 24] (by decide))
  have Z2961 := (m.lowC 56 1 [57, 58, 60, 40, 24] (by decide))
  have Z2964 := (m.lowC 56 1 [58, 60, 48, 40, 24] (by decide))
  have Z2965 := (m.sepC 57 (by decide))
  have Z2981 := (m.upC 57 0 [59, 41, 25] (by decide))
  have Z2990 := (m.lowC 57 0 [56, 61, 49, 41, 25] (by decide))
  have Z2992 := (m.upC 57 1 [56, 59, 61] (by decide))
  have Z2994 := (m.upC 57 1 [56, 59, 41] (by decide))
  have Z2997 := (m.upC 57 1 [56, 61, 41] (by decide))
  have Z2998 := (m.upC 57 1 [56, 61, 25] (by decide))
  have Z3003 := (m.upC 57 1 [59, 61, 41] (by decide))
  have Z3004 := (m.upC 57 1 [59, 61, 25] (by decide))
  have Z3015 := (m.lowC 57 1 [56, 59, 49, 41, 25] (by decide))
  have Z3071 := (m.sepC 59 (by decide))
  have Z3091 := (m.upC 59 0 [51, 43, 27] (by decide))
  have Z3092 := (m.lowC 59 0 [58, 57, 63, 51, 43] (by decide))
  have Z3093 := (m.lowC 59 0 [58, 57, 63, 51, 27] (by decide))
  have Z3094 := (m.lowC 59 0 [58, 57, 63, 43, 27] (by decide))
  have Z3096 := (m.lowC 59 0 [58, 63, 51, 43, 27] (by decide))
  have Z3111 := (m.upC 59 1 [57, 51, 43] (by decide))
  have Z3112 := (m.upC 59 1 [57, 51, 27] (by decide))
  have Z3118 := (m.lowC 59 1 [58, 57, 63, 51, 43] (by decide))
  have Z3119 := (m.lowC 59 1 [58, 57, 63, 51, 27] (by decide))
  have Z3120 := (m.lowC 59 1 [58, 57, 63, 43, 27] (by decide))
  have Z3122 := (m.lowC 59 1 [58, 63, 51, 43, 27] (by decide))
  have Z3135 := (m.upC 60 0 [62, 56, 52] (by decide))
  have Z3137 := (m.upC 60 0 [62, 56, 28] (by decide))
  have Z3139 := (m.upC 60 0 [62, 52, 28] (by decide))
  have Z3177 := (m.sepC 61 (by decide))
  have Z3220 := (m.upC 61 1 [57, 53, 45] (by decide))
  have Z3221 := (m.upC 61 1 [57, 53, 29] (by decide))
  have Z3222 := (m.upC 61 1 [57, 45, 29] (by decide))
  have Z3223 := (m.upC 61 1 [53, 45, 29] (by decide))
  have Z3224 := (m.lowC 61 1 [60, 63, 57, 53, 45] (by decide))
  have Z3225 := (m.lowC 61 1 [60, 63, 57, 53, 29] (by decide))
  have Z3226 := (m.lowC 61 1 [60, 63, 57, 45, 29] (by decide))
  have Z3227 := (m.lowC 61 1 [60, 63, 53, 45, 29] (by decide))
  have Z3228 := (m.lowC 61 1 [60, 57, 53, 45, 29] (by decide))
  have Z3230 := (m.pinC 62 0 (by decide))
  have Z3231 := (m.pinC 62 1 (by decide))
  have Z3232 := (m.upC 62 0 [63, 60] (by decide))
  have Z3239 := (m.upC 62 0 [60, 46] (by decide))
  have Z3240 := (m.upC 62 0 [60, 30] (by decide))
  have Z3260 := (m.upC 62 1 [54, 46] (by decide))
  have Z3263 := (m.lowC 62 1 [63, 60, 58, 54, 46, 30] (by decide))
  have Z3317 := (m.bitC 0 0 (by decide))
  have Z3318 := (m.conC 0 (by decide))
  have Z3319 := (m.bitC 0 1 (by decide))
  have Z3321 := (m.bitC 0 2 (by decide))
  have Z3323 := (m.bitC 0 3 (by decide))
  have Z3324 := (m.conC 3 (by decide))
  have Z3325 := (m.bitC 0 4 (by decide))
  have Z3327 := (m.bitC 0 5 (by decide))
  have Z3328 := (m.conC 5 (by decide))
  have Z3333 := (m.conC 8 (by decide))
  have Z3335 := (m.conC 9 (by decide))
  have Z3337 := (m.conC 10 (by decide))
  have Z3339 := (m.conC 11 (by decide))
  have Z3341 := (m.conC 6 (by decide))
  have Z3357 := (m.bitC 3 4 (by decide))
  have Z3395 := (m.bitC 7 3 (by decide))
  have Z3399 := (m.bitC 7 5 (by decide))
  have Z3434 := (m.bitC 11 2 (by decide))
  have Z3437 := (m.bitC 11 4 (by decide))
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
  have Z3498 := (m.bitC 18 0 (by decide))
  have Z3500 := (m.bitC 18 1 (by decide))
  have Z3505 := (m.bitC 18 4 (by decide))
  have Z3506 := (m.bitC 18 5 (by decide))
  have Z3536 := (m.bitC 22 0 (by decide))
  have Z3540 := (m.bitC 22 3 (by decide))
  have Z3542 := (m.bitC 22 4 (by decide))
  have Z3543 := (m.bitC 22 5 (by decide))
  have Z3559 := (m.bitC 24 3 (by decide))
  have Z3560 := (m.bitC 24 4 (by decide))
  have Z3561 := (m.bitC 24 5 (by decide))
  have Z3572 := (m.bitC 26 0 (by decide))
  have Z3575 := (m.bitC 26 2 (by decide))
  have Z3577 := (m.bitC 26 3 (by decide))
  have Z3578 := (m.bitC 26 4 (by decide))
  have Z3579 := (m.bitC 26 5 (by decide))
  have Z3582 := (m.bitC 27 1 (by decide))
  have Z3591 := (m.bitC 28 1 (by decide))
  have Z3602 := (m.bitC 29 3 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3614 := (m.bitC 31 0 (by decide))
  have Z3616 := (m.bitC 31 2 (by decide))
  have Z3617 := (m.bitC 31 3 (by decide))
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
  have Z3670 := (m.bitC 36 5 (by decide))
  have Z3680 := (m.bitC 38 0 (by decide))
  have Z3683 := (m.bitC 38 2 (by decide))
  have Z3684 := (m.bitC 38 3 (by decide))
  have Z3686 := (m.bitC 38 4 (by decide))
  have Z3688 := (m.bitC 38 5 (by decide))
  have Z3697 := (m.bitC 40 0 (by decide))
  have Z3703 := (m.bitC 40 3 (by decide))
  have Z3706 := (m.bitC 40 5 (by decide))
  have Z3716 := (m.bitC 42 0 (by decide))
  have Z3719 := (m.bitC 42 2 (by decide))
  have Z3721 := (m.bitC 42 3 (by decide))
  have Z3722 := (m.bitC 42 4 (by decide))
  have Z3724 := (m.bitC 42 5 (by decide))
  have Z3745 := (m.bitC 45 2 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3758 := (m.bitC 47 0 (by decide))
  have Z3760 := (m.bitC 47 2 (by decide))
  have Z3761 := (m.bitC 47 3 (by decide))
  have Z3762 := (m.bitC 47 4 (by decide))
  have Z3763 := (m.conC 10 (by decide))
  have Z3764 := (m.bitC 47 5 (by decide))
  have Z3774 := (m.bitC 48 5 (by decide))
  have Z3784 := (m.bitC 50 0 (by decide))
  have Z3787 := (m.bitC 50 2 (by decide))
  have Z3789 := (m.bitC 50 3 (by decide))
  have Z3791 := (m.bitC 50 4 (by decide))
  have Z3792 := (m.bitC 50 5 (by decide))
  have Z3794 := (m.bitC 51 1 (by decide))
  have Z3799 := (m.bitC 51 4 (by decide))
  have Z3813 := (m.bitC 53 2 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3826 := (m.bitC 55 0 (by decide))
  have Z3829 := (m.bitC 55 3 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3831 := (m.bitC 55 4 (by decide))
  have Z3832 := (m.bitC 55 5 (by decide))
  have Z3847 := (m.bitC 57 3 (by decide))
  have Z3848 := (m.bitC 57 4 (by decide))
  have Z3849 := (m.bitC 57 5 (by decide))
  have Z3854 := (m.conC 2 (by decide))
  have Z3858 := (m.bitC 59 0 (by decide))
  have Z3860 := (m.bitC 59 2 (by decide))
  have Z3861 := (m.conC 8 (by decide))
  have Z3863 := (m.bitC 59 4 (by decide))
  have Z3864 := (m.bitC 59 5 (by decide))
  have Z3866 := (m.conC 0 (by decide))
  have Z3868 := (m.conC 1 (by decide))
  have Z3875 := (m.conC 7 (by decide))
  have Z3881 := (m.conC 6 (by decide))
  have Z3893 := (m.unitC 1 0 (by decide))
  have Z3894 := (m.unitC 1 1 (by decide))
  have Z3895 := (m.pairC 7 0 11 0 (by decide))
  have Z3896 := (m.pairC 7 0 13 0 (by decide))
  have Z3897 := (m.pairC 7 0 14 0 (by decide))
  have Z3898 := (m.pairC 7 0 16 0 (by decide))
  have Z3899 := (m.pairC 7 0 16 1 (by decide))
  have Z3900 := (m.pairC 7 0 22 0 (by decide))
  have Z3901 := (m.pairC 7 0 26 0 (by decide))
  have Z3902 := (m.pairC 7 0 28 0 (by decide))
  have Z3903 := (m.pairC 7 0 31 0 (by decide))
  have Z3905 := (m.pairC 7 0 32 1 (by decide))
  have Z3906 := (m.pairC 7 0 38 0 (by decide))
  have Z3909 := (m.pairC 7 0 47 0 (by decide))
  have Z3911 := (m.pairC 7 0 49 1 (by decide))
  have Z3912 := (m.pairC 7 0 50 0 (by decide))
  have Z3913 := (m.pairC 7 0 52 0 (by decide))
  have Z3914 := (m.pairC 7 0 55 0 (by decide))
  have Z3915 := (m.pairC 7 0 56 0 (by decide))
  have Z3916 := (m.pairC 7 0 59 0 (by decide))
  have Z3918 := (m.pairC 11 0 13 0 (by decide))
  have Z3919 := (m.pairC 11 0 14 0 (by decide))
  have Z3920 := (m.pairC 11 0 16 0 (by decide))
  have Z3921 := (m.pairC 11 0 16 1 (by decide))
  have Z3923 := (m.pairC 11 0 26 0 (by decide))
  have Z3924 := (m.pairC 11 0 28 0 (by decide))
  have Z3925 := (m.pairC 11 0 31 0 (by decide))
  have Z3926 := (m.pairC 11 0 32 0 (by decide))
  have Z3927 := (m.pairC 11 0 32 1 (by decide))
  have Z3928 := (m.pairC 11 0 38 0 (by decide))
  have Z3929 := (m.pairC 11 0 42 0 (by decide))
  have Z3931 := (m.pairC 11 0 47 0 (by decide))
  have Z3932 := (m.pairC 11 0 49 0 (by decide))
  have Z3933 := (m.pairC 11 0 49 1 (by decide))
  have Z3934 := (m.pairC 11 0 50 0 (by decide))
  have Z3935 := (m.pairC 11 0 52 0 (by decide))
  have Z3936 := (m.pairC 11 0 55 0 (by decide))
  have Z3938 := (m.pairC 11 0 59 0 (by decide))
  have Z3940 := (m.pairC 13 0 14 0 (by decide))
  have Z3944 := (m.pairC 13 0 26 0 (by decide))
  have Z3945 := (m.pairC 13 0 28 0 (by decide))
  have Z3949 := (m.pairC 13 0 38 0 (by decide))
  have Z3950 := (m.pairC 13 0 42 0 (by decide))
  have Z3952 := (m.pairC 13 0 47 0 (by decide))
  have Z3955 := (m.pairC 13 0 50 0 (by decide))
  have Z3956 := (m.pairC 13 0 52 0 (by decide))
  have Z3957 := (m.pairC 13 0 55 0 (by decide))
  have Z3958 := (m.pairC 13 0 56 0 (by decide))
  have Z3959 := (m.pairC 13 0 59 0 (by decide))
  have Z3961 := (m.pairC 14 0 16 0 (by decide))
  have Z3964 := (m.pairC 14 0 26 0 (by decide))
  have Z3965 := (m.pairC 14 0 28 0 (by decide))
  have Z3966 := (m.pairC 14 0 31 0 (by decide))
  have Z3969 := (m.pairC 14 0 38 0 (by decide))
  have Z3970 := (m.pairC 14 0 42 0 (by decide))
  have Z3972 := (m.pairC 14 0 47 0 (by decide))
  have Z3975 := (m.pairC 14 0 50 0 (by decide))
  have Z3976 := (m.pairC 14 0 52 0 (by decide))
  have Z3977 := (m.pairC 14 0 55 0 (by decide))
  have Z3978 := (m.pairC 14 0 56 0 (by decide))
  have Z3979 := (m.pairC 14 0 59 0 (by decide))
  have Z3983 := (m.pairC 16 0 26 0 (by decide))
  have Z3985 := (m.pairC 16 0 28 0 (by decide))
  have Z3986 := (m.pairC 16 1 28 0 (by decide))
  have Z3987 := (m.pairC 16 0 31 0 (by decide))
  have Z3988 := (m.pairC 16 1 31 0 (by decide))
  have Z3992 := (m.pairC 16 1 32 1 (by decide))
  have Z3993 := (m.pairC 16 0 38 0 (by decide))
  have Z3994 := (m.pairC 16 1 38 0 (by decide))
  have Z3995 := (m.pairC 16 0 42 0 (by decide))
  have Z3996 := (m.pairC 16 1 42 0 (by decide))
  have Z4000 := (m.pairC 16 1 47 0 (by decide))
  have Z4004 := (m.pairC 16 1 49 1 (by decide))
  have Z4006 := (m.pairC 16 1 50 0 (by decide))
  have Z4007 := (m.pairC 16 0 52 0 (by decide))
  have Z4008 := (m.pairC 16 1 52 0 (by decide))
  have Z4009 := (m.pairC 16 0 55 0 (by decide))
  have Z4010 := (m.pairC 16 1 55 0 (by decide))
  have Z4011 := (m.pairC 16 0 56 0 (by decide))
  have Z4012 := (m.pairC 16 1 56 0 (by decide))
  have Z4013 := (m.pairC 16 0 59 0 (by decide))
  have Z4014 := (m.pairC 16 1 59 0 (by decide))
  have Z4018 := (m.pairC 22 0 28 0 (by decide))
  have Z4019 := (m.pairC 22 0 31 0 (by decide))
  have Z4025 := (m.pairC 22 0 47 0 (by decide))
  have Z4029 := (m.pairC 22 0 52 0 (by decide))
  have Z4030 := (m.pairC 22 0 55 0 (by decide))
  have Z4034 := (m.pairC 26 0 28 0 (by decide))
  have Z4035 := (m.pairC 26 0 31 0 (by decide))
  have Z4036 := (m.pairC 26 0 32 0 (by decide))
  have Z4038 := (m.pairC 26 0 38 0 (by decide))
  have Z4039 := (m.pairC 26 0 42 0 (by decide))
  have Z4041 := (m.pairC 26 0 47 0 (by decide))
  have Z4042 := (m.pairC 26 0 49 0 (by decide))
  have Z4044 := (m.pairC 26 0 50 0 (by decide))
  have Z4045 := (m.pairC 26 0 52 0 (by decide))
  have Z4046 := (m.pairC 26 0 55 0 (by decide))
  have Z4047 := (m.pairC 26 0 56 0 (by decide))
  have Z4048 := (m.pairC 26 0 59 0 (by decide))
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
  have Z4065 := (m.pairC 31 0 32 0 (by decide))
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
  have Z4079 := (m.pairC 32 0 38 0 (by decide))
  have Z4080 := (m.pairC 32 1 38 0 (by decide))
  have Z4081 := (m.pairC 32 0 42 0 (by decide))
  have Z4082 := (m.pairC 32 1 42 0 (by decide))
  have Z4086 := (m.pairC 32 1 47 0 (by decide))
  have Z4090 := (m.pairC 32 1 49 1 (by decide))
  have Z4092 := (m.pairC 32 1 50 0 (by decide))
  have Z4093 := (m.pairC 32 0 52 0 (by decide))
  have Z4094 := (m.pairC 32 1 52 0 (by decide))
  have Z4096 := (m.pairC 32 1 55 0 (by decide))
  have Z4097 := (m.pairC 32 0 56 0 (by decide))
  have Z4098 := (m.pairC 32 1 56 0 (by decide))
  have Z4100 := (m.pairC 32 1 59 0 (by decide))
  have Z4103 := (m.pairC 38 0 42 0 (by decide))
  have Z4105 := (m.pairC 38 0 47 0 (by decide))
  have Z4106 := (m.pairC 38 0 49 0 (by decide))
  have Z4108 := (m.pairC 38 0 50 0 (by decide))
  have Z4109 := (m.pairC 38 0 52 0 (by decide))
  have Z4110 := (m.pairC 38 0 55 0 (by decide))
  have Z4111 := (m.pairC 38 0 56 0 (by decide))
  have Z4112 := (m.pairC 38 0 59 0 (by decide))
  have Z4115 := (m.pairC 42 0 47 0 (by decide))
  have Z4117 := (m.pairC 42 0 49 1 (by decide))
  have Z4118 := (m.pairC 42 0 50 0 (by decide))
  have Z4119 := (m.pairC 42 0 52 0 (by decide))
  have Z4120 := (m.pairC 42 0 55 0 (by decide))
  have Z4121 := (m.pairC 42 0 56 0 (by decide))
  have Z4122 := (m.pairC 42 0 59 0 (by decide))
  have Z4134 := (m.pairC 47 0 49 1 (by decide))
  have Z4135 := (m.pairC 47 0 50 0 (by decide))
  have Z4136 := (m.pairC 47 0 52 0 (by decide))
  have Z4137 := (m.pairC 47 0 55 0 (by decide))
  have Z4138 := (m.pairC 47 0 56 0 (by decide))
  have Z4139 := (m.pairC 47 0 59 0 (by decide))
  have Z4142 := (m.pairC 49 1 50 0 (by decide))
  have Z4143 := (m.pairC 49 0 52 0 (by decide))
  have Z4144 := (m.pairC 49 1 52 0 (by decide))
  have Z4146 := (m.pairC 49 1 55 0 (by decide))
  have Z4147 := (m.pairC 49 0 56 0 (by decide))
  have Z4148 := (m.pairC 49 1 56 0 (by decide))
  have Z4150 := (m.pairC 49 1 59 0 (by decide))
  have Z4153 := (m.pairC 50 0 52 0 (by decide))
  have Z4154 := (m.pairC 50 0 55 0 (by decide))
  have Z4155 := (m.pairC 50 0 56 0 (by decide))
  have Z4156 := (m.pairC 50 0 59 0 (by decide))
  have Z4158 := (m.pairC 52 0 55 0 (by decide))
  have Z4159 := (m.pairC 52 0 56 0 (by decide))
  have Z4160 := (m.pairC 52 0 59 0 (by decide))
  have Z4162 := (m.pairC 55 0 56 0 (by decide))
  have Z4163 := (m.pairC 55 0 59 0 (by decide))
  have Z4165 := (m.pairC 56 0 59 0 (by decide))
  intro h55 h59 h61 h80 h93 h95 h109 h117 h123 h125 h126 h128
  have u55 := negOk (f:=f) (i:=55) (fun eq => h55 ((cell (p:=z) (x:=54) (s:=0) (by decide) (by decide)).mp eq))
  have u59 := negOk (f:=f) (i:=59) (fun eq => h59 ((cell (p:=z) (x:=58) (s:=0) (by decide) (by decide)).mp eq))
  have u61 := posOk (f:=f) (i:=61) ((cell (p:=z) (x:=60) (s:=0) (by decide) (by decide)).mpr h61)
  have u80 := posOk (f:=f) (i:=80) ((cell (p:=z) (x:=15) (s:=1) (by decide) (by decide)).mpr h80)
  have u93 := negOk (f:=f) (i:=93) (fun eq => h93 ((cell (p:=z) (x:=28) (s:=1) (by decide) (by decide)).mp eq))
  have u95 := negOk (f:=f) (i:=95) (fun eq => h95 ((cell (p:=z) (x:=30) (s:=1) (by decide) (by decide)).mp eq))
  have u109 := posOk (f:=f) (i:=109) ((cell (p:=z) (x:=44) (s:=1) (by decide) (by decide)).mpr h109)
  have u117 := negOk (f:=f) (i:=117) (fun eq => h117 ((cell (p:=z) (x:=52) (s:=1) (by decide) (by decide)).mp eq))
  have u123 := negOk (f:=f) (i:=123) (fun eq => h123 ((cell (p:=z) (x:=58) (s:=1) (by decide) (by decide)).mp eq))
  have u125 := negOk (f:=f) (i:=125) (fun eq => h125 ((cell (p:=z) (x:=60) (s:=1) (by decide) (by decide)).mp eq))
  have u126 := posOk (f:=f) (i:=126) ((cell (p:=z) (x:=61) (s:=1) (by decide) (by decide)).mpr h126)
  have u128 := negOk (f:=f) (i:=128) (fun eq => h128 ((cell (p:=z) (x:=63) (s:=1) (by decide) (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u16 := (R u80 Z777 80)
  have u18 := Z883
  have u82 := Z884
  have u34 := Z1712
  have u98 := Z1713
  have u45 := (R u109 Z2276 109)
  have u62 := (R u126 Z3177 126)
  have u63 := Z3230
  have u127 := Z3231
  have u64 := (R u63 (R u61 Z3232 61) 63)
  have u47 := (R u63 (R u61 Z3239 61) 63)
  have u31 := (R u63 (R u61 Z3240 61) 63)
  have u2 := Z3893
  have u66 := Z3894
  have good : Claims4 f s2400370 := ⟨⟨⟨⟨⟨⟨(R u1 Z9 1),(R Z4143 u117 117),(R u1 Z9 1),(R u1 Z9 1)⟩,Z1076,Z2054,Z3437⟩,⟨Z328,(R u18 Z1297 18),Z2269,Z3756⟩,⟨Z555,Z1502,Z2621,Z3931⟩,⟨(R u80 Z820 80),(R u34 Z1815 34),(R u61 Z2919 61),(R Z4045 u117 117)⟩⟩,⟨⟨(R u1 Z99 1),(R (R Z1154 u31 31) u55 55),Z2114,Z3500⟩,⟨Z372,(R (R Z1366 u31 31) u59 59),(R (R u109 Z2328 109) u125 125),Z3823⟩,⟨(R u80 Z610 80),(R (R (R Z1631 u16 16) u31 31) u64 64),Z2664,Z3958⟩,⟨(R u18 Z887 18),(R Z1901 u117 117),(R u126 Z2998 126),(R Z4063 u93 93)⟩⟩,⟨⟨Z176,Z1200,(R (R Z2191 u47 47) u59 59),Z3591⟩,⟨(R u65 Z447 65),Z1403,(R u127 (R u109 Z2422 109) 127),Z3868⟩,⟨Z677,(R u34 (R Z1729 u2 2) 34),(R u61 Z2708 61),(R Z3986 u93 93)⟩,⟨Z940,(R (R Z1984 u47 47) u55 55),(R u63 (R u61 Z3135 61) 63),Z4082⟩⟩,⟨⟨(R u65 Z239 65),Z1227,Z2230,Z3644⟩,⟨Z528,Z1433,Z2513,Z3912⟩,⟨(R u80 Z804 80),Z1780,(R Z2855 u117 117),Z4012⟩,⟨(R u18 Z983 18),Z2025,Z3319,Z4111⟩⟩⟩,⟨⟨⟨⟨(R u65 Z26 65),Z4148,(R u65 Z26 65),(R u65 Z26 65)⟩,(R u18 Z1094 18),Z2061,Z3462⟩,⟨Z333,(R u18 Z1308 18),Z2273,Z3762⟩,⟨Z559,(R Z1525 u62 62),Z2632,(R Z3935 u117 117)⟩,⟨(R u80 Z825 80),(R u98 Z1829 98),Z2948,(R Z4050 u93 93)⟩⟩,⟨⟨(R u65 Z117 65),(R Z1179 u95 95),(R u34 Z2131 34),Z3540⟩,⟨Z402,Z1381,(R (R Z2354 u45 45) u62 62),Z3831⟩,⟨Z620,(R u80 Z1649 80),Z2680,(R Z3965 u93 93)⟩,⟨(R u82 Z903 82),(R u98 Z1932 98),Z3071,Z4068⟩⟩,⟨⟨(R u1 Z205 1),Z1212,Z2200,Z3616⟩,⟨Z471,Z1412,(R u127 Z2428 127),Z3896⟩,⟨(R u80 Z712 80),(R u98 Z1735 98),(R Z2778 u62 62),Z3993⟩,⟨Z950,Z2005,(R u126 Z3221 126),(R Z4093 u117 117)⟩⟩,⟨⟨(R Z295 u66 66),Z1232,Z2252,Z3684⟩,⟨Z532,Z1440,(R u34 (R u18 Z2557 18) 34),Z3916⟩,⟨(R u80 Z808 80),Z1792,(R (R Z2883 u55 55) u64 64),Z4019⟩,⟨(R u82 Z998 82),Z2031,Z3325,Z4118⟩⟩⟩,⟨⟨⟨⟨(R u65 Z30 65),Z4155,(R u65 Z30 65),(R u65 Z30 65)⟩,(R u82 Z1115 82),(R Z2089 u45 45),Z3467⟩,⟨Z341,(R u82 Z1323 82),(R u109 Z2307 109),Z3784⟩,⟨Z563,(R u126 Z1542 126),(R Z2641 u123 123),Z3944⟩,⟨(R u18 (R u1 Z833 1) 18),(R u98 Z1840 98),(R (R Z2961 u123 123) u125 125),(R Z4054 u93 93)⟩⟩,⟨⟨(R u65 Z128 65),Z1184,(R u98 Z2145 98),Z3560⟩,⟨(R u1 Z417 1),(R (R Z1392 u95 95) u123 123),(R u126 (R u109 Z2365 109) 126),Z3849⟩,⟨(R Z643 u45 45),(R u34 (R u1 Z1668 1) 34),Z2691,Z3972⟩,⟨(R u82 Z910 82),(R u98 Z1942 98),(R (R Z3094 u59 59) u64 64),Z4073⟩⟩,⟨⟨(R u65 Z221 65),Z1216,(R Z2217 u123 123),Z3620⟩,⟨Z512,Z1423,(R (R (R Z2458 u16 16) u47 47) u64 64),Z3900⟩,⟨Z735,(R u98 Z1742 98),(R u126 Z2799 126),Z4000⟩,⟨Z961,Z2009,(R (R u126 (R Z3225 u125 125) 126) u128 128),Z4098⟩⟩,⟨⟨Z302,Z1260,Z2257,Z3703⟩,⟨Z544,(R u61 Z1454 61),(R u98 (R u82 Z2586 82) 98),Z3921⟩,⟨(R u80 Z812 80),Z1798,(R Z2906 u128 128),(R Z4034 u93 93)⟩,⟨(R u82 Z1009 82),Z2042,Z3335,Z4122⟩⟩⟩,⟨⟨⟨⟨Z88,(R Z4160 u117 117),Z88,Z88⟩,Z1130,(R u109 Z2102 109),Z3493⟩,⟨Z345,Z1341,(R u109 Z2324 109),Z3792⟩,⟨(R Z590 u16 16),Z1606,(R Z2645 u123 123),Z3952⟩,⟨(R u82 (R u65 Z859 65) 82),(R Z1877 u45 45),(R Z2990 u62 62),(R Z4059 u93 93)⟩⟩,⟨⟨Z141,Z1192,(R u98 Z2157 98),Z3577⟩,⟨(R u1 Z426 1),Z1398,(R u127 (R u109 Z2411 109) 127),Z3861⟩,⟨(R u109 Z657 109),(R u98 (R u65 Z1694 65) 98),Z2696,Z3978⟩,⟨Z917,Z1958,(R (R Z3118 u123 123) u128 128),Z4077⟩⟩,⟨⟨(R u65 Z232 65),Z1223,Z2223,Z3637⟩,⟨Z519,Z1427,(R u80 Z2474 80),Z3905⟩,⟨(R u80 Z751 80),Z1763,(R u127 Z2841 127),(R Z4008 u117 117)⟩,⟨Z967,Z2016,(R u127 Z3260 127),Z4106⟩⟩,⟨⟨Z310,(R Z1286 u93 93),Z2265,Z3721⟩,⟨Z548,(R u61 Z1467 61),(R (R Z2615 u55 55) u59 59),Z3926⟩,⟨(R u80 Z816 80),(R u34 Z1803 34),(R Z2911 u128 128),Z4039⟩,⟨Z1052,Z2047,Z3357,Z4137⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R (R u1 Z18 1) u2 2),(R Z4144 u117 117),(R (R u1 Z18 1) u2 2),(R (R u1 Z18 1) u2 2)⟩,(R u18 Z1081 18),Z2055,Z3439⟩,⟨Z329,(R u18 Z1299 18),Z2270,Z3758⟩,⟨Z556,Z1503,Z2624,Z3932⟩,⟨(R u80 Z821 80),(R u98 Z1826 98),(R u61 Z2931 61),Z4046⟩⟩,⟨⟨(R u1 Z100 1),(R (R Z1155 u31 31) u55 55),Z2117,Z3505⟩,⟨(R Z377 u16 16),(R (R Z1367 u31 31) u59 59),Z2329,Z3826⟩,⟨Z615,Z1643,Z2670,Z3959⟩,⟨(R u18 (R Z900 u2 2) 18),(R u34 Z1916 34),(R u126 Z3003 126),Z4065⟩⟩,⟨⟨Z186,Z1202,(R (R Z2193 u47 47) u59 59),Z3602⟩,⟨(R u65 Z449 65),Z1404,(R u127 (R u109 Z2424 109) 127),Z3875⟩,⟨Z681,(R u98 Z1730 98),(R u61 Z2717 61),Z3987⟩,⟨Z941,Z1987,(R u63 (R u61 Z3137 61) 63),Z4086⟩⟩,⟨⟨Z244,Z1228,Z2233,Z3670⟩,⟨Z529,Z1436,(R Z2537 u117 117),(R Z3913 u117 117)⟩,⟨(R u80 Z805 80),Z1789,Z2859,Z4013⟩,⟨(R u18 Z984 18),Z2026,Z3321,Z4112⟩⟩⟩,⟨⟨⟨⟨(R u65 Z27 65),Z4150,(R u65 Z27 65),(R u65 Z27 65)⟩,(R u82 Z1103 82),Z2062,Z3463⟩,⟨Z334,(R u82 Z1316 82),Z2274,Z3763⟩,⟨Z560,(R u126 Z1539 126),Z2633,Z3936⟩,⟨(R u80 Z826 80),(R u98 Z1836 98),Z2958,(R Z4051 u93 93)⟩⟩,⟨⟨(R u65 Z125 65),(R Z1180 u95 95),(R u34 Z2134 34),Z3542⟩,⟨Z406,(R (R Z1389 u95 95) u123 123),(R u126 (R u109 Z2358 109) 126),Z3832⟩,⟨Z621,(R (R Z1654 u95 95) u128 128),Z2681,Z3966⟩,⟨(R u82 Z906 82),(R u98 Z1936 98),Z3091,Z4070⟩⟩,⟨⟨(R u1 Z206 1),Z1213,Z2203,Z3617⟩,⟨Z472,Z1413,Z2435,Z3897⟩,⟨(R u80 Z713 80),(R u98 Z1736 98),(R u126 Z2793 126),Z3994⟩,⟨Z951,Z2006,(R u126 Z3222 126),(R Z4094 u117 117)⟩⟩,⟨⟨(R Z296 u66 66),Z1233,Z2253,Z3686⟩,⟨Z541,Z1441,(R u34 (R u18 Z2561 18) 34),Z3918⟩,⟨(R u80 Z809 80),Z1794,(R (R Z2884 u55 55) u64 64),Z4025⟩,⟨(R u82 Z999 82),Z2039,Z3327,(R Z4119 u117 117)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z31 65),Z4156,(R u65 Z31 65),(R u65 Z31 65)⟩,(R u82 Z1120 82),(R u109 Z2091 109),Z3488⟩,⟨Z342,(R u82 Z1325 82),(R u109 Z2309 109),Z3787⟩,⟨Z564,(R u126 Z1545 126),(R Z2642 u123 123),(R Z3945 u93 93)⟩,⟨(R u18 (R u1 Z836 1) 18),Z1850,(R (R Z2964 u123 123) u125 125),(R Z4056 u93 93)⟩⟩,⟨⟨(R u65 Z129 65),Z1187,(R u98 Z2148 98),Z3561⟩,⟨(R u1 Z421 1),(R (R Z1393 u95 95) u123 123),(R u126 Z2367 126),Z3854⟩,⟨(R u109 Z648 109),(R u34 (R u1 Z1669 1) 34),Z2692,Z3975⟩,⟨(R u82 Z912 82),(R u98 Z1943 98),(R (R Z3096 u59 59) u64 64),(R Z4074 u117 117)⟩⟩,⟨⟨(R u65 Z225 65),Z1217,(R Z2219 u123 123),Z3632⟩,⟨Z513,Z1424,(R (R (R Z2459 u16 16) u47 47) u64 64),Z3901⟩,⟨(R (R (R Z747 u16 16) u31 31) u47 47),(R u98 (R Z1745 u66 66) 98),(R Z2802 u117 117),Z4004⟩,⟨Z962,Z2010,(R (R u126 (R Z3226 u125 125) 126) u128 128),Z4100⟩⟩,⟨⟨Z305,Z1265,Z2258,Z3706⟩,⟨Z545,(R u61 Z1456 61),(R u98 (R u82 Z2587 82) 98),Z3923⟩,⟨(R u80 Z813 80),Z1799,(R Z2907 u128 128),Z4035⟩,⟨(R u82 Z1011 82),Z2043,Z3337,Z4134⟩⟩⟩,⟨⟨⟨⟨(R u1 Z89 1),Z4162,(R u1 Z89 1),(R u1 Z89 1)⟩,Z1135,(R u109 Z2103 109),Z3495⟩,⟨Z346,Z1349,(R (R u109 Z2325 109) u125 125),Z3794⟩,⟨(R Z591 u16 16),Z1617,(R Z2646 u123 123),Z3955⟩,⟨(R u82 (R u65 Z862 65) 82),(R u109 Z1880 109),(R u126 Z2992 126),(R (R Z4060 u93 93) u117 117)⟩⟩,⟨⟨(R Z164 u2 2),Z1196,(R u98 Z2160 98),Z3578⟩,⟨(R u65 Z440 65),Z1399,(R u127 Z2414 127),Z3863⟩,⟨(R u109 Z659 109),(R u98 (R u65 Z1695 65) 98),Z2697,Z3979⟩,⟨Z922,(R (R Z1979 u47 47) u55 55),(R (R Z3119 u123 123) u128 128),Z4079⟩⟩,⟨⟨(R u65 Z233 65),Z1224,Z2224,Z3639⟩,⟨Z522,Z1428,(R u80 Z2476 80),Z3906⟩,⟨(R u80 Z755 80),Z1769,(R u127 Z2849 127),Z4009⟩,⟨(R u18 Z971 18),Z2019,(R (R u127 (R (R (R Z3263 u95 95) u123 123) u125 125) 127) u128 128),Z4108⟩⟩,⟨⟨Z314,Z1288,Z2266,Z3722⟩,⟨Z550,(R Z1468 u31 31),(R (R Z2616 u55 55) u59 59),Z3927⟩,⟨(R u80 Z817 80),(R u34 Z1811 34),Z2912,Z4041⟩,⟨(R (R Z1071 u93 93) u117 117),Z2051,Z3395,Z4138⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u65 Z24 65),Z4146,(R u65 Z24 65),(R u65 Z24 65)⟩,(R u18 Z1087 18),Z2056,Z3445⟩,⟨Z330,(R u18 Z1303 18),Z2271,Z3760⟩,⟨Z557,Z1512,Z2626,Z3933⟩,⟨(R u80 Z822 80),(R u98 Z1827 98),Z2946,Z4047⟩⟩,⟨⟨(R u1 Z101 1),(R Z1176 u95 95),(R u34 Z2122 34),Z3506⟩,⟨(R Z378 u16 16),Z1369,Z2342,Z3829⟩,⟨Z618,(R u80 Z1644 80),Z2678,Z3961⟩,⟨(R u82 Z901 82),(R u34 Z1917 34),(R u126 Z3004 126),Z4066⟩⟩,⟨⟨(R Z188 u66 66),Z1210,(R (R Z2195 u47 47) u59 59),Z3613⟩,⟨(R u65 Z450 65),Z1406,(R u127 Z2425 127),Z3881⟩,⟨Z690,(R u98 Z1731 98),(R u61 Z2720 61),Z3988⟩,⟨Z948,Z1988,(R u63 (R u61 Z3139 61) 63),Z4090⟩⟩,⟨⟨Z276,Z1229,Z2240,Z3680⟩,⟨Z530,Z1438,(R Z2539 u117 117),Z3914⟩,⟨(R u80 Z806 80),Z1790,(R (R Z2880 u55 55) u64 64),Z4014⟩,⟨(R u18 Z985 18),Z2028,Z3323,Z4115⟩⟩⟩,⟨⟨⟨⟨(R u65 Z28 65),(R Z4153 u117 117),(R u65 Z28 65),(R u65 Z28 65)⟩,(R u82 Z1109 82),Z2064,Z3464⟩,⟨Z336,(R u82 Z1319 82),Z2275,Z3764⟩,⟨Z561,Z1540,Z2636,Z3938⟩,⟨(R u80 Z827 80),(R u98 Z1837 98),(R (R Z2959 u123 123) u125 125),(R Z4052 u93 93)⟩⟩,⟨⟨(R u65 Z126 65),(R Z1181 u95 95),(R u34 Z2135 34),Z3543⟩,⟨(R u1 Z411 1),(R (R Z1390 u95 95) u123 123),(R u126 (R u109 Z2361 109) 126),Z3847⟩,⟨Z630,(R u34 (R u1 Z1663 1) 34),Z2682,Z3969⟩,⟨(R u82 Z907 82),(R u98 Z1937 98),(R (R Z3092 u59 59) u64 64),Z4071⟩⟩,⟨⟨(R u1 Z207 1),Z1214,Z2205,Z3618⟩,⟨(R Z509 u66 66),Z1418,Z2446,Z3898⟩,⟨Z722,(R u98 Z1737 98),(R u126 Z2794 126),Z3995⟩,⟨Z952,Z2007,(R u126 Z3223 126),Z4096⟩⟩,⟨⟨(R Z299 u66 66),Z1234,Z2255,Z3688⟩,⟨Z542,Z1442,(R u98 (R u82 Z2577 82) 98),Z3919⟩,⟨(R u80 Z810 80),Z1795,Z2898,(R Z4029 u117 117)⟩,⟨(R u82 Z1000 82),Z2040,Z3328,Z4120⟩⟩⟩,⟨⟨⟨⟨(R u65 Z32 65),(R Z4158 u117 117),(R u65 Z32 65),(R u65 Z32 65)⟩,Z1126,Z2093,Z3489⟩,⟨Z343,(R u82 Z1329 82),(R u109 Z2320 109),Z3789⟩,⟨Z565,(R u126 Z1546 126),Z2643,Z3949⟩,⟨(R u18 (R u1 Z838 1) 18),Z1852,Z2965,(R Z4057 u93 93)⟩⟩,⟨⟨(R u65 Z130 65),Z1190,(R u98 Z2151 98),Z3572⟩,⟨(R u1 Z423 1),Z1394,(R u126 Z2369 126),Z3858⟩,⟨(R u109 Z651 109),(R u98 (R u65 Z1689 65) 98),Z2693,(R Z3976 u117 117)⟩,⟨(R u82 Z914 82),(R u98 Z1948 98),Z3111,Z4075⟩⟩,⟨⟨(R u65 Z227 65),Z1218,(R Z2221 u123 123),Z3633⟩,⟨Z517,Z1425,(R (R (R Z2460 u16 16) u47 47) u64 64),(R Z3902 u93 93)⟩,⟨(R (R (R Z748 u16 16) u31 31) u47 47),Z1746,(R u127 Z2837 127),Z4006⟩,⟨Z963,Z2011,(R (R u126 (R Z3227 u125 125) 126) u128 128),Z4103⟩⟩,⟨⟨Z308,Z1277,Z2261,Z3716⟩,⟨Z546,(R u61 Z1457 61),Z2594,(R Z3924 u93 93)⟩,⟨(R u80 Z814 80),(R u34 Z1800 34),(R Z2909 u128 128),Z4036⟩,⟨Z1021,Z2044,Z3339,Z4135⟩⟩⟩,⟨⟨⟨⟨(R u1 Z91 1),Z4163,(R u1 Z91 1),(R u1 Z91 1)⟩,(R (R Z1151 u31 31) u55 55),Z2106,Z3496⟩,⟨Z348,(R (R Z1363 u31 31) u59 59),(R (R u109 Z2326 109) u125 125),Z3799⟩,⟨(R u80 Z596 80),(R (R (R Z1629 u16 16) u31 31) u64 64),Z2647,(R Z3956 u117 117)⟩,⟨(R u82 (R u65 Z864 65) 82),(R u109 Z1887 109),Z2994,(R Z4061 u93 93)⟩⟩,⟨⟨Z172,Z1197,Z2170,Z3579⟩,⟨(R u65 Z443 65),Z1400,(R u127 Z2416 127),Z3864⟩,⟨(R Z665 u93 93),(R u34 Z1720 34),Z2699,Z3983⟩,⟨Z935,(R (R Z1982 u47 47) u55 55),(R (R Z3120 u123 123) u128 128),Z4080⟩⟩,⟨⟨(R u65 Z237 65),Z1225,Z2228,Z3641⟩,⟨Z524,Z1429,(R Z2482 u128 128),Z3909⟩,⟨(R u80 Z759 80),Z1778,(R u127 Z2850 127),Z4010⟩,⟨(R u18 Z972 18),Z2020,Z3317,(R Z4109 u117 117)⟩⟩,⟨⟨Z317,(R u18 Z1290 18),Z2267,Z3724⟩,⟨Z551,Z1500,(R (R Z2619 u55 55) u59 59),Z3928⟩,⟨(R u80 Z818 80),(R u34 Z1812 34),(R u61 Z2917 61),Z4042⟩,⟨(R (R Z1074 u93 93) u117 117),Z2052,Z3399,Z4139⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u65 Z25 65),Z4147,(R u65 Z25 65),(R u65 Z25 65)⟩,(R u18 Z1093 18),Z2059,Z3460⟩,⟨Z332,(R u18 Z1306 18),Z2272,Z3761⟩,⟨Z558,Z1514,Z2627,Z3934⟩,⟨(R u80 Z823 80),(R u98 Z1828 98),Z2947,Z4048⟩⟩,⟨⟨(R u1 Z102 1),(R Z1177 u95 95),(R u34 Z2125 34),Z3536⟩,⟨(R u80 Z394 80),Z1370,Z2344,Z3830⟩,⟨Z619,(R u80 Z1646 80),Z2679,Z3964⟩,⟨(R u82 Z902 82),(R u34 Z1923 34),Z3015,Z4067⟩⟩,⟨⟨Z194,Z1211,(R (R Z2196 u47 47) u59 59),Z3614⟩,⟨(R u65 Z452 65),Z1407,(R u127 Z2427 127),Z3895⟩,⟨(R u80 Z700 80),(R u98 Z1732 98),Z2753,Z3992⟩,⟨Z949,Z2003,(R u126 Z3220 126),Z4092⟩⟩,⟨⟨Z281,Z1231,Z2242,Z3683⟩,⟨Z531,Z1439,(R u34 (R u18 Z2551 18) 34),Z3915⟩,⟨(R u80 Z807 80),Z1791,(R (R Z2881 u55 55) u64 64),(R Z4018 u93 93)⟩,⟨(R u82 Z997 82),Z2029,Z3324,Z4117⟩⟩⟩,⟨⟨⟨⟨(R u65 Z29 65),Z4154,(R u65 Z29 65),(R u65 Z29 65)⟩,(R u82 Z1113 82),Z2068,Z3465⟩,⟨Z340,(R u82 Z1322 82),(R u109 Z2303 109),Z3774⟩,⟨Z562,(R u126 Z1541 126),Z2639,Z3940⟩,⟨(R u80 Z829 80),(R u98 Z1839 98),(R (R Z2960 u123 123) u125 125),(R Z4053 u93 93)⟩⟩,⟨⟨(R u65 Z127 65),Z1182,(R u34 Z2137 34),Z3559⟩,⟨(R u1 Z414 1),(R Z1391 u123 123),(R u126 (R u109 Z2363 109) 126),Z3848⟩,⟨Z632,(R u34 (R u1 Z1666 1) 34),Z2690,Z3970⟩,⟨(R u82 Z909 82),(R u98 Z1938 98),(R (R Z3093 u59 59) u64 64),Z4072⟩⟩,⟨⟨(R u1 Z211 1),Z1215,Z2211,Z3619⟩,⟨(R Z510 u66 66),Z1421,(R (R Z2457 u16 16) u47 47),Z3899⟩,⟨Z724,(R u98 Z1739 98),Z2795,Z3996⟩,⟨Z960,Z2008,(R (R u126 (R Z3224 u125 125) 126) u128 128),Z4097⟩⟩,⟨⟨Z300,Z1235,Z2256,Z3697⟩,⟨Z543,Z1446,(R u98 (R u82 Z2583 82) 98),Z3920⟩,⟨(R u80 Z811 80),Z1796,Z2901,Z4030⟩,⟨(R u82 Z1007 82),Z2041,Z3333,Z4121⟩⟩⟩,⟨⟨⟨⟨(R (R u65 Z34 65) u66 66),(R Z4159 u117 117),(R (R u65 Z34 65) u66 66),(R (R u65 Z34 65) u66 66)⟩,Z1129,(R u109 Z2096 109),Z3491⟩,⟨Z344,(R u82 Z1332 82),(R (R u109 Z2323 109) u125 125),Z3791⟩,⟨(R Z588 u16 16),(R Z1547 u93 93),(R Z2644 u123 123),Z3950⟩,⟨(R u18 (R u1 Z840 1) 18),Z1868,Z2981,(R Z4058 u93 93)⟩⟩,⟨⟨Z139,Z1191,(R u98 Z2154 98),Z3575⟩,⟨(R u1 Z424 1),Z1395,(R u126 Z2375 126),Z3860⟩,⟨(R u109 Z653 109),(R u98 (R u65 Z1692 65) 98),Z2695,Z3977⟩,⟨(R u82 (R Z916 u66 66) 82),(R u98 Z1949 98),Z3112,Z4076⟩⟩,⟨⟨(R u65 Z231 65),Z1222,(R Z2222 u123 123),Z3635⟩,⟨Z518,Z1426,(R u80 Z2468 80),Z3903⟩,⟨(R (R (R Z749 u16 16) u31 31) u47 47),Z1751,(R u127 Z2840 127),(R Z4007 u117 117)⟩,⟨Z966,Z2013,(R u126 (R Z3228 u125 125) 126),Z4105⟩⟩,⟨⟨Z309,(R Z1282 u93 93),Z2262,Z3719⟩,⟨Z547,(R u61 Z1466 61),Z2604,Z3925⟩,⟨(R u80 Z815 80),(R u34 Z1802 34),(R Z2910 u128 128),Z4038⟩,⟨Z1038,Z2045,Z3341,(R Z4136 u117 117)⟩⟩⟩,⟨⟨⟨⟨(R u1 Z92 1),Z4165,(R u1 Z92 1),(R u1 Z92 1)⟩,(R (R Z1153 u31 31) u55 55),(R u109 Z2109 109),Z3498⟩,⟨Z349,(R (R Z1364 u31 31) u59 59),(R (R u109 Z2327 109) u125 125),Z3813⟩,⟨(R u80 Z598 80),(R (R (R Z1630 u16 16) u31 31) u64 64),Z2652,Z3957⟩,⟨(R u82 (R u65 Z866 65) 82),(R u109 Z1893 109),(R u126 Z2997 126),(R Z4062 u93 93)⟩⟩,⟨⟨Z175,Z1199,Z2179,Z3582⟩,⟨(R u65 Z446 65),Z1401,(R u127 (R u109 Z2420 109) 127),Z3866⟩,⟨Z671,(R u34 Z1723 34),(R u61 Z2705 61),(R Z3985 u93 93)⟩,⟨Z938,(R (R Z1983 u47 47) u55 55),(R (R Z3122 u123 123) u128 128),Z4081⟩⟩,⟨⟨(R u65 Z238 65),Z1226,Z2229,Z3642⟩,⟨Z525,Z1430,Z2488,Z3911⟩,⟨(R Z776 u95 95),Z1779,(R u127 Z2852 127),Z4011⟩,⟨(R u18 Z982 18),Z2021,Z3318,Z4110⟩⟩,⟨⟨Z320,(R u18 Z1293 18),Z2268,Z3745⟩,⟨Z554,Z1501,(R (R Z2620 u55 55) u59 59),Z3929⟩,⟨(R u80 Z819 80),(R u34 Z1814 34),(R u61 Z2918 61),Z4044⟩,⟨(R (R Z1075 u93 93) u117 117),Z2053,Z3434,Z4142⟩⟩⟩⟩⟩
  have baseGood := init4 good
  have checked0 : Good4 f bank0 := spliceBase (depth:=6) (n:=217) (p:=prog0) (a:=delta0) baseGood baseGood ready0
  have checked1 : Good4 f bank1 := spliceBase (depth:=6) (n:=217) (p:=prog1) (a:=delta1) baseGood checked0 ready1
  exact refute (finish_target 6 217 checked1 prog2 ready2)
