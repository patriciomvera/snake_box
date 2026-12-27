import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H1_R1_H4_R1_H3_R1_H3_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1_H2_R1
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
private def s2242575 : Store4 := (node (node (node (node (node (node (lf 9518817198302440800262) (lf 113259898847256) (lf 9518817198302440800262) (lf 9518817198302440800262)) (lf 35737416622121) (lf 13893197967) (lf 139104933028083)) (node (node (lf 13892968591) (lf 128654538260526) (lf 13892968591) (lf 13892968591)) (lf 93696104730989123407855654) (lf 136903762026649) (lf 1056863)) (node (node (lf 14698111115) (lf 1753184) (lf 14698111115) (lf 14698111115)) (lf 68723839311931) (lf 1892455) (lf 3350935)) (node (lf 7046897705) (lf 118211393167559) (lf 139104396091627) (lf 3309933))) (node (node (node (lf 1368199) (lf 10469531676) (lf 1368199) (lf 1368199)) (lf 132503030833297) (lf 132505178546321) (lf 7986798647)) (node (node (lf 1269907) (lf 136351656640566) (lf 1269907) (lf 1269907)) (lf 66524816023593) (lf 120960977617098) (lf 8657969249)) (node (node (lf 6509797401) (lf 827488) (lf 6509797401) (lf 6509797401)) (lf 139100906021021) (lf 15504007335) (lf 3244363)) (node (lf 58827831861259) (lf 15638077641) (lf 1925327) (lf 3342709))) (node (node (node (lf 10403045515) (lf 12483584058) (lf 10403045515) (lf 10403045515)) (lf 102816485367955) (lf 133605361344659) (lf 136905573990584)) (node (node (lf 1499283) (lf 113262583201856) (lf 1499283) (lf 1499283)) (lf 106115288604825) (lf 139103053766869) (lf 3490055)) (node (node (lf 335907) (lf 138554169589866) (lf 335907) (lf 335907)) (lf 4228309039) (lf 136905372803241) (lf 3539291)) (node (lf 4094042157) (lf 129206375243915) (lf 16175177905) (lf 3408255))) (node (node (node (lf 1171471) (lf 15704809578) (lf 1171471) (lf 1171471)) (lf 7852236853) (lf 14832803989) (lf 68727329366077)) (node (node (lf 32437539397643) (lf 15435874371) (lf 32437539397643) (lf 32437539397643)) (lf 94905178124558541550665770) (lf 6510321745) (lf 3326257)) (node (lf 56628003266567) (lf 680003) (lf 15906726091) (lf 3408231)) (node (lf 25841409253391) (lf 14832771277) (lf 133605898215603) (lf 9664462864)))) (node (node (node (node (lf 1204363) (lf 10201374744) (lf 1204363) (lf 1204363)) (lf 62125695688721) (lf 62127843434573) (lf 139104664576181)) (node (node (lf 97316511015053) (lf 138550143057966) (lf 97316511015053) (lf 97316511015053)) (lf 12416639155) (lf 1117012018828214424) (lf 1007679)) (node (node (lf 103914386186381) (lf 16107880560) (lf 103914386186381) (lf 103914386186381)) (lf 68723570860061) (lf 65427989127239) (lf 3522881)) (node (lf 12416589993) (lf 127008023044231) (lf 130307900154029) (lf 3408241))) (node (node (node (lf 110511187435657) (lf 10469769244) (lf 110511187435657) (lf 110511187435657)) (lf 132504104607889) (lf 1728595) (lf 66528306077785)) (node (node (lf 14161240211) (lf 113262180548666) (lf 14161240211) (lf 14161240211)) (lf 106115288719541) (lf 120410617757850) (lf 3187075)) (node (node (lf 4362280977) (lf 16241279072) (lf 4362280977) (lf 4362280977)) (lf 139101174472877) (lf 62129454243913) (lf 3440975)) (node (lf 102815948431499) (lf 1663051) (lf 1695919) (lf 3449251))) (node (node (node (lf 13624369291) (lf 1335363) (lf 13624369291) (lf 13624369291)) (lf 133602945163411) (lf 1089990970819895442) (lf 8389615731)) (node (node (lf 1761415) (lf 12885729344) (lf 1761415) (lf 1761415)) (lf 7084382990303170461848) (lf 139103053766813) (lf 3227941)) (node (node (lf 1417379) (lf 136355683172466) (lf 1417379) (lf 1417379)) (lf 4362575921) (lf 1117020816129196200) (lf 3408225)) (node (lf 12684992683) (lf 1053962173398221003) (lf 1085497268139327664) (lf 3539327))) (node (node (node (lf 43433863536651) (lf 16644333688) (lf 43433863536651) (lf 43433863536651)) (lf 12148170901) (lf 118761685926086) (lf 114852675792889672121417788)) (node (node (lf 10537361555) (lf 16912449603) (lf 10537361555) (lf 10537361555)) (lf 103916399648939) (lf 63229100089443) (lf 3473719)) (node (lf 127005875314855) (lf 696397) (lf 15772442795) (lf 3539303)) (node (lf 11142112669538808283150) (lf 15906480269) (lf 133605831098546) (lf 131951059927056)))) (node (node (node (node (lf 2617368583) (lf 133051108442136) (lf 2617368583) (lf 2617368583)) (lf 91880723694654925561987088) (lf 62127843434513) (lf 1117027414004367540)) (node (node (lf 936845489248256140) (lf 113261912113206) (lf 936845489248256140) (lf 936845489248256140)) (lf 1515577) (lf 104576584825608357357961290) (lf 14093889000144529768510)) (node (node (lf 990878240020267148) (lf 14630518874) (lf 990878240020267148) (lf 990878240020267148)) (lf 106115557187765) (lf 13208400238713586335782) (lf 3227973)) (node (lf 15637881001) (lf 5973286983) (lf 139104127393965) (lf 3506545))) (node (node (node (lf 1812062219) (lf 131951865233436) (lf 1812062219) (lf 1812062219)) (lf 32439284441139) (lf 12470404363979179180050) (lf 113643749955258445950812216)) (node (node (lf 954862087519248530) (lf 12483076154) (lf 954862087519248530) (lf 954862087519248530)) (lf 106115288719513) (lf 68725987057755) (lf 3326211)) (node (node (lf 319523) (lf 128658296356966) (lf 319523) (lf 319523)) (lf 7084401006900703232156) (lf 66528037642281) (lf 3162451)) (node (lf 129205167055019) (lf 50033081278475) (lf 62129722695761) (lf 3219847))) (node (node (node (lf 95117487743115) (lf 1753251) (lf 95117487743115) (lf 95117487743115)) (lf 8929043885775664726162) (lf 7852466261) (lf 8255332459)) (node (node (lf 1253401) (lf 133053792796736) (lf 1253401) (lf 1253401)) (lf 33539064487979) (lf 995415378645057692) (lf 3162407)) (node (lf 1482925) (lf 106115490054320) (lf 59930565173291) (lf 3514795)) (node (lf 15906250925) (lf 1679437) (lf 64329148555347) (lf 95667175669776))) (node (node (node (lf 9731956871) (lf 105564793733166) (lf 9731956871) (lf 9731956871)) (lf 16443187381) (lf 66526963769417) (lf 139104127525053)) (node (node (lf 102814874558611) (lf 13825253454) (lf 102814874558611) (lf 102814874558611)) (lf 103366643826858) (lf 133606435250403) (lf 3359035)) (node (lf 127005875298439) (lf 1745101) (lf 68727060930667) (lf 3342697)) (node (lf 11879702695) (lf 43435743043599) (lf 66528306159669) (lf 85772107743256)))) (node (node (node (node (lf 9597689991) (lf 95667980976156) (lf 9597689991) (lf 9597689991)) (lf 106114751783057) (lf 132505178595533) (lf 8121147495)) (node (node (lf 5570453523) (lf 126456051843126) (lf 5570453523) (lf 5570453523)) (lf 35737953558553) (lf 121510733439179) (lf 8658067521)) (node (node (lf 1269903) (lf 131956025983066) (lf 1269903) (lf 1269903)) (lf 103916399665309) (lf 128108608643271) (lf 3211591)) (node (lf 58827026571307) (lf 14027399367) (lf 1974503) (lf 3473779))) (node (node (node (lf 5033517067) (lf 11677319203) (lf 5033517067) (lf 5033517067)) (lf 63225878470707) (lf 133605361361107) (lf 136905641107641)) (node (node (lf 1499289) (lf 133053390143546) (lf 1499289) (lf 1499289)) (lf 136901614297241) (lf 53332555767837) (lf 3482023)) (node (node (lf 1368227) (lf 138553901154406) (lf 1368227) (lf 1368227)) (lf 4362592311) (lf 136905372803303) (lf 3359067)) (node (lf 8633913990596238000266) (lf 99740291233316286277107722) (lf 13577380161132188991536) (lf 3473789))) (node (node (node (lf 112710479126669) (lf 1335397) (lf 112710479126669) (lf 112710479126669)) (lf 4094074931) (lf 14295916693) (lf 8255266875)) (node (node (lf 119309428007061) (lf 1753155) (lf 119309428007061) (lf 119309428007061)) (lf 67624059232283) (lf 6510338139) (lf 3440943)) (node (lf 56628003282983) (lf 12953518256) (lf 13355992207901063921706) (lf 3260771)) (node (lf 8707709976289488486540) (lf 14027432139) (lf 111830139851395168316571698) (lf 9664225296))) (node (node (node (lf 11745222795) (lf 119858445107246) (lf 11745222795) (lf 11745222795)) (lf 31339772796967) (lf 119311441764505) (lf 139104060407996)) (node (node (lf 120409073885339) (lf 133054732320846) (lf 120409073885339) (lf 120409073885339)) (lf 1548349) (lf 827491) (lf 3506491)) (node (lf 3288670247) (lf 56629748359175) (lf 68727060930637) (lf 3457387)) (node (lf 792729753094504590) (lf 12322848423038629232654) (lf 68727597867061) (lf 100065759117336))))) (node (node (node (node (node (lf 1138823) (lf 14362542104) (lf 1138823) (lf 1138823)) (lf 62125695688745) (lf 936862535504150670) (lf 136905641320661)) (node (node (lf 7600842263877932630150) (lf 131953073193006) (lf 7600842263877932630150) (lf 7600842263877932630150)) (lf 11437512784544570728498) (lf 136903761928345) (lf 1056831)) (node (node (lf 14698373275) (lf 1753189) (lf 14698373275) (lf 14698373275)) (lf 68723570860085) (lf 65427989127267) (lf 3375425)) (node (lf 11879653543) (lf 127008023060679) (lf 132507057873101) (lf 3342701))) (node (node (node (lf 1630343) (lf 113260167282716) (lf 1630343) (lf 1630343)) (lf 106114751733905) (lf 1080978823360118984) (lf 2039929)) (node (node (lf 1466515) (lf 138550679928886) (lf 1466515) (lf 1466515)) (lf 66524816023577) (lf 990912328639266970) (lf 8657969217)) (node (node (lf 4362313745) (lf 15435874400) (lf 4362313745) (lf 4362313745)) (lf 106115557138589) (lf 1044962122311188646) (lf 3342667)) (node (lf 90067113590792198824411146) (lf 14027399305) (lf 1925295) (lf 3252619))) (node (node (node (lf 11476787339) (lf 12885426211) (lf 11476787339) (lf 11476787339)) (lf 133603213615283) (lf 1089990970954121427) (lf 1121530463204868280)) (node (node (lf 1761427) (lf 14362869824) (lf 1761427) (lf 1761427)) (lf 136902151184553) (lf 121510733455517) (lf 3391763)) (node (node (lf 434221) (lf 133057014022256) (lf 434221) (lf 434221)) (lf 1581121) (lf 132506789159081) (lf 3244381)) (node (lf 7315267629) (lf 129207314800843) (lf 16175145169) (lf 3441023))) (node (node (node (lf 25839664226315) (lf 16107462768) (lf 25839664226315) (lf 25839664226315)) (lf 7852171285) (lf 14564384979) (lf 114852675792889672658419804)) (node (node (lf 50031738724379) (lf 15704342595) (lf 50031738724379) (lf 50031738724379)) (lf 94905178124558541550665754) (lf 6510288977) (lf 3359031)) (node (lf 56628540137479) (lf 811075) (lf 15906726059) (lf 3424615)) (node (lf 11142112670088899674150) (lf 15906513101) (lf 134156727894226) (lf 9664503824)))) (node (node (node (node (lf 1335435) (lf 126454038577176) (lf 1335435) (lf 1335435)) (lf 62126769446957) (lf 53331750412361) (lf 139104933028053)) (node (node (lf 792713258540826760) (lf 102266795671606) (lf 792713258540826760) (lf 792713258540826760)) (lf 12416639143) (lf 1794139) (lf 974943)) (node (node (lf 121508719730843) (lf 16242098290) (lf 121508719730843) (lf 121508719730843)) (lf 68723839311917) (lf 65427989127207) (lf 3547567)) (node (lf 11879653513) (lf 1035941177416278150) (lf 139104396091597) (lf 3441009))) (node (node (node (lf 900812294115631238) (lf 10469810204) (lf 900812294115631238) (lf 900812294115631238)) (lf 8855301943827497320616) (lf 63228026200147) (lf 66528306077753)) (node (node (lf 14161436819) (lf 14362820666) (lf 14161436819) (lf 14161436819)) (lf 101717107974297) (lf 1810525) (lf 3195139)) (node (node (lf 6509764625) (lf 16643981408) (lf 6509764625) (lf 6509764625)) (lf 139101174472861) (lf 62129454243881) (lf 3457359)) (node (lf 129205167038635) (lf 50033081294923) (lf 1080992568866095278) (lf 3473785))) (node (node (node (lf 13624500363) (lf 13825064995) (lf 13624500363) (lf 13624500363)) (lf 133603213598867) (lf 1744981) (lf 8389615723)) (node (node (lf 1761463) (lf 126456722931776) (lf 1761463) (lf 1761463)) (lf 9150418326558640242840) (lf 139103053717661) (lf 3260709)) (node (node (lf 1482915) (lf 138554706460786) (lf 1482915) (lf 1482915)) (lf 4362543153) (lf 1117024664621220008) (lf 3440993)) (node (lf 15906218155) (lf 981897982156300426) (lf 1990771) (lf 83572547584016))) (node (node (node (lf 43433863536647) (lf 16912769148) (lf 43433863536647) (lf 43433863536647)) (lf 16443154611) (lf 1777753) (lf 139104664527069)) (node (node (lf 10537361547) (lf 14362984526) (lf 10537361547) (lf 10537361547)) (lf 103916399648923) (lf 106993846205060452603936802) (lf 3506487)) (node (lf 127004935774343) (lf 11953940565911115726914) (lf 15772246187) (lf 3211625)) (node (lf 97318524510375) (lf 1695823) (lf 2007157) (lf 133050571571216)))) (node (node (node (node (lf 4764852231) (lf 136349643374616) (lf 4764852231) (lf 4764852231)) (lf 106114751783085) (lf 62128917192781) (lf 1135041812513849524)) (node (node (lf 936845489248239752) (lf 14362787894) (lf 936845489248239752) (lf 936845489248239752)) (lf 35737953558581) (lf 104576584825608357357961242) (lf 8658067577)) (node (node (lf 990895282651873428) (lf 14630559834) (lf 990895282651873428) (lf 990895282651873428)) (lf 106115557187757) (lf 13208400238713586106406) (lf 3260741)) (node (lf 15637749897) (lf 7047028807) (lf 1080994218401956012) (lf 3539313))) (node (node (node (lf 5033287691) (lf 133051376877596) (lf 5033287691) (lf 5033287691)) (lf 63225610018867) (lf 12470512450370236071954) (lf 113643749955258445145505848)) (node (node (lf 1253523) (lf 126456320278586) (lf 1253523) (lf 1253523)) (lf 136902151184567) (lf 53332555816989) (lf 3350935)) (node (node (lf 352291) (lf 131956831289446) (lf 352291) (lf 352291)) (lf 9298010295745849426076) (lf 108807456308923179341512744) (lf 3277139)) (node (lf 129205167022219) (lf 58829174300683) (lf 62129722695729) (lf 3375485))) (node (node (node (lf 95118293049483) (lf 14630469667) (lf 95118293049483) (lf 95118293049483)) (lf 8929061900174174208146) (lf 14564368595) (lf 8255332443)) (node (node (lf 12416393365) (lf 136352327729216) (lf 12416393365) (lf 12416393365)) (lf 33539064487963) (lf 1135028616763703452) (lf 3326251)) (node (lf 98967590600866) (lf 106115490054320) (lf 67627280851019) (lf 3539297)) (node (lf 12684992653) (lf 6241755211) (lf 111830139851395719213367378) (lf 100065222246416))) (node (node (node (lf 113809185431687) (lf 11677491246) (lf 113809185431687) (lf 113809185431687)) (lf 12685058197) (lf 53332287234073) (lf 139104597410012)) (node (node (lf 120407060603027) (lf 126457662455886) (lf 120407060603027) (lf 120407060603027)) (lf 103366643826842) (lf 128658297348258) (lf 3391803)) (node (lf 8486285992611741450374) (lf 14228750536) (lf 62129722712109) (lf 3359083)) (node (lf 11879702671) (lf 12322848423588720623686) (lf 68727329415253) (lf 10200834072)))) (node (node (node (node (lf 1122439) (lf 100066027552796) (lf 1122439) (lf 1122439)) (lf 132504104607919) (lf 114912858316945) (lf 8121147447)) (node (node (lf 10109185075051814354963) (lf 128655075131446) (lf 10109185075051814354963) (lf 10109185075051814354963)) (lf 66524816023607) (lf 121510733439131) (lf 8658034801)) (node (node (lf 1261710) (lf 133055537627226) (lf 1261710) (lf 1261710)) (lf 139100906021045) (lf 15638257863) (lf 3293511)) (node (lf 32438747488267) (lf 15638012103) (lf 1974479) (lf 3539315))) (node (node (node (lf 9597722763) (lf 11678277678) (lf 9597722763) (lf 9597722763)) (lf 63225610002451) (lf 133605361377491) (lf 136904835801273)) (node (node (lf 1761433) (lf 136351925076026) (lf 1761433) (lf 1761433)) (lf 106115288703129) (lf 68725987057741) (lf 3514795)) (node (node (lf 1400995) (lf 131957099724906) (lf 1400995) (lf 1400995)) (lf 4362592303) (lf 136904835915977) (lf 3391835)) (node (lf 1417261) (lf 120410416455883) (lf 13577380161132188794928) (lf 3506557))) (node (node (node (lf 112711552966797) (lf 15435874339) (lf 112711552966797) (lf 112711552966797)) (lf 7852171315) (lf 14832836821) (lf 8255135803)) (node (node (lf 972878684850651272) (lf 14630469699) (lf 972878684850651272) (lf 972878684850651272)) (lf 32439015923739) (lf 6510338127) (lf 3457327)) (node (lf 56628540153895) (lf 106115490054320) (lf 13355992207901063725098) (lf 3309923)) (node (lf 1433647) (lf 14832738507) (lf 134706483716307) (lf 113259361976336))) (node (node (node (lf 13892706443) (lf 11677728814) (lf 13892706443) (lf 13892706443)) (lf 65424767508531) (lf 136903762043081) (lf 1139544861982818492)) (node (node (lf 12550627475) (lf 136353267253326) (lf 12550627475) (lf 12550627475)) (lf 35738222026805) (lf 860261) (lf 3522875)) (node (lf 7046766631) (lf 56630151012359) (lf 68727060930605) (lf 3506539)) (node (lf 1450033) (lf 14027448523) (lf 112434528969722038816768052) (lf 102264782405656))))) (node (node (node (node (node (lf 1204359) (lf 119856968712216) (lf 1204359) (lf 1204359)) (lf 35737416622097) (lf 1712209) (lf 136905641320629)) (node (node (lf 1187857) (lf 133052584837166) (lf 1187857) (lf 1187857)) (lf 11437512784544570728486) (lf 1117012018962530504) (lf 1007735)) (node (node (lf 120409073868939) (lf 15436791910) (lf 120409073868939) (lf 120409073868939)) (lf 33539064438813) (lf 57731273482311) (lf 3408193)) (node (lf 12416524455) (lf 118210990497927) (lf 139104127639757) (lf 3285391))) (node (node (node (lf 40134926082057) (lf 14362574876) (lf 40134926082057) (lf 40134926082057)) (lf 132504104607913) (lf 941365585509941392) (lf 66528440295513)) (node (node (lf 1728659) (lf 105565599039546) (lf 1728659) (lf 1728659)) (lf 66524279021593) (lf 120960977617050) (lf 8657838145)) (node (node (lf 6509797393) (lf 15704342624) (lf 6509797393) (lf 6509797393)) (lf 139101174472885) (lf 1908841) (lf 3359055)) (node (lf 102816082665643) (lf 15638143177) (lf 1892559) (lf 3375481))) (node (node (node (lf 13624270987) (lf 12886237248) (lf 13624270987) (lf 13624270987)) (lf 102816619585683) (lf 981902380739747986) (lf 136904768684216)) (node (node (lf 14429905043) (lf 119859653066816) (lf 14429905043) (lf 14429905043)) (lf 136902151184537) (lf 139103053766861) (lf 3178789)) (node (node (lf 10773348927599370633250) (lf 136355548954736) (lf 10773348927599370633250) (lf 10773348927599370633250)) (lf 35738222010417) (lf 136904835670185) (lf 3318163)) (node (lf 7315365933) (lf 120410416439435) (lf 16175145137) (lf 3473791))) (node (node (node (lf 25839664226311) (lf 16241680498) (lf 25839664226311) (lf 25839664226311)) (lf 12416622771) (lf 14564384967) (lf 114852675792889672658419772)) (node (node (lf 50031738707987) (lf 16107044931) (lf 50031738707987) (lf 50031738707987)) (lf 94905178124558541550600218) (lf 106390194929471084095537232) (lf 3408183)) (node (lf 88858040197222780681601030) (lf 696387) (lf 130307900334251) (lf 3457383)) (node (lf 11142112670088899674126) (lf 15906611405) (lf 134156727894194) (lf 126453501706256)))) (node (node (node (node (lf 1335443) (lf 128653061865496) (lf 1335443) (lf 1335443)) (lf 62126769446953) (lf 62128917192783) (lf 139104933028021)) (node (node (lf 936828446616682632) (lf 105565330604086) (lf 936828446616682632) (lf 936828446616682632)) (lf 12282388647) (lf 51133398278219) (lf 974911)) (node (node (lf 121508719730837) (lf 16644751480) (lf 121508719730837) (lf 121508719730837)) (lf 95507501207548606221221916) (lf 65427854876743) (lf 3178821)) (node (lf 15637815465) (lf 1035945575462789254) (lf 139104396091565) (lf 3457393))) (node (node (node (lf 900812294652502150) (lf 126454307012636) (lf 900812294652502150) (lf 900812294652502150)) (lf 8855234388183685070992) (lf 63228026183699) (lf 113643749955258445950943320)) (node (node (lf 99516339658901) (lf 119859250413626) (lf 99516339658901) (lf 99516339658901)) (lf 136901614297269) (lf 53332555817045) (lf 3260675)) (node (node (lf 6510092313) (lf 16912449632) (lf 6510092313) (lf 6510092313)) (lf 139100905971869) (lf 66527500755017) (lf 3490127)) (node (lf 129204227498123) (lf 58829174317131) (lf 1974385) (lf 3506553))) (node (node (node (lf 7453250302387237781643) (lf 13825761358) (lf 7453250302387237781643) (lf 7453250302387237781643)) (lf 6863008549520194945170) (lf 5973385299) (lf 8389615707)) (node (node (lf 14429905031) (lf 128655746220096) (lf 14429905031) (lf 14429905031)) (lf 9150449853405299277976) (lf 139103053652125) (lf 3309861)) (node (node (lf 1417385) (lf 138555109113976) (lf 1417385) (lf 1417385)) (lf 96718788228421268288241712) (lf 1925227) (lf 3473761)) (node (lf 12685025453) (lf 1053955576194228362) (lf 65428794531939) (lf 85771570872336))) (node (node (node (lf 9731956875) (lf 100067235512366) (lf 9731956875) (lf 9731956875)) (lf 12685090997) (lf 66526963769429) (lf 139104664527037)) (node (node (lf 12550643867) (lf 119860592590926) (lf 12550643867) (lf 12550643867)) (lf 103916399583387) (lf 106994141352965631956762658) (lf 3522871)) (node (lf 100617059360903) (lf 1679561) (lf 1062978719843958954) (lf 3260777)) (node (lf 97318524510351) (lf 44535523139599) (lf 68727597867123) (lf 136349106503696)))) (node (node (node (node (lf 4765048839) (lf 138548666662936) (lf 4765048839) (lf 4765048839)) (lf 106114751783081) (lf 62128917192777) (lf 1135043461982617780)) (node (node (lf 3422773267) (lf 119858981978166) (lf 3422773267) (lf 3422773267)) (lf 66524279136309) (lf 104576584825608357357895706) (lf 8658067569)) (node (node (lf 990895282651873420) (lf 126458467762266) (lf 990895282651873420) (lf 990895282651873420)) (lf 106115557187741) (lf 13208400238163494748198) (lf 3293509)) (node (lf 1400875) (lf 7047094345) (lf 1135037413930401964) (lf 3391859))) (node (node (node (lf 2885902347) (lf 136349911810076) (lf 2885902347) (lf 2885902347)) (lf 63225878454323) (lf 120410953392339) (lf 136905641238745)) (node (node (lf 14429659283) (lf 128655343566906) (lf 14429659283) (lf 14429659283)) (lf 101717107875993) (lf 68725718605853) (lf 3416479)) (node (node (lf 417827) (lf 133056342933606) (lf 417827) (lf 417827)) (lf 9298023808193998979228) (lf 108807751456828358694338600) (lf 3293523)) (node (lf 6862972516324592599178) (lf 99739700883462732043010058) (lf 62129454063665) (lf 3391869))) (node (node (node (lf 112710479093899) (lf 14631067738) (lf 112710479093899) (lf 112710479093899)) (lf 1482805) (lf 14832804051) (lf 8255332411)) (node (node (lf 14564139161) (lf 138551351017536) (lf 14564139161) (lf 14564139161)) (lf 67624059232307) (lf 1135028616763637916) (lf 3359023)) (node (lf 1368103) (lf 12953551032) (lf 67627280850987) (lf 3162467)) (node (lf 15906349229) (lf 7315497035) (lf 111830139851395719213367346) (lf 102264245534736))) (node (node (node (lf 11745239183) (lf 113261375242286) (lf 11745239183) (lf 11745239183)) (lf 16443220149) (lf 66526963769369) (lf 139104597409980)) (node (node (lf 102814874558603) (lf 128656685744206) (lf 102814874558603) (lf 102814874558603)) (lf 103366643761306) (lf 133056343859362) (lf 3440955)) (node (lf 8486322021408760414342) (lf 1630279) (lf 68726792478797) (lf 3391851)) (node (lf 11745452199) (lf 12322848423588720623630) (lf 68727329415221) (lf 10939990040)))) (node (node (node (node (lf 13355786375) (lf 102265050841116) (lf 13355786375) (lf 13355786375)) (lf 106114751766673) (lf 114912858284177) (lf 7986896999)) (node (node (lf 1220755) (lf 131953610063926) (lf 1220755) (lf 1220755)) (lf 66524279136297) (lf 121510733373595) (lf 8658034785)) (node (node (lf 1946361873) (lf 136354072559706) (lf 1946361873) (lf 1946361873)) (lf 103916399599773) (lf 15638257831) (lf 3342663)) (node (lf 58827831894059) (lf 13490512009) (lf 1974447) (lf 3277173))) (node (node (node (lf 10403029131) (lf 12215148598) (lf 10403029131) (lf 10403029131)) (lf 102816619602099) (lf 120410953375891) (lf 136905574121688)) (node (node (lf 14429659271) (lf 138550948364346) (lf 14429659271) (lf 14429659271)) (lf 136902151184565) (lf 68725987057693) (lf 3547567)) (node (node (lf 1466531) (lf 133056611369066) (lf 1466531) (lf 1466531)) (lf 4228341815) (lf 136904835915945) (lf 3473755)) (node (lf 3288703019) (lf 129207314784459) (lf 13577380161131920359472) (lf 3359103))) (node (node (node (lf 918828891648401546) (lf 15436374118) (lf 918828891648401546) (lf 918828891648401546)) (lf 4094107701) (lf 16443449557) (lf 2072701)) (node (node (lf 1269787) (lf 786499) (lf 1269787) (lf 1269787)) (lf 67623924949035) (lf 6376087631) (lf 3506479)) (node (lf 30239724199943) (lf 581699) (lf 13355992207350703931434) (lf 3342691)) (node (lf 26941189349415) (lf 15906480331) (lf 134706483716275) (lf 14362476560))) (node (node (node (lf 11745222791) (lf 11677769774) (lf 11745222791) (lf 11745222791)) (lf 65424767508519) (lf 119311441666201) (lf 1056891)) (node (node (lf 14698111123) (lf 138552290541646) (lf 14698111123) (lf 14698111123)) (lf 35738222026797) (lf 893029) (lf 3244349)) (node (lf 3825606697) (lf 12027628456416746422278) (lf 110016824868412175078228012) (lf 3539307)) (node (lf 35737416622125) (lf 14027448519) (lf 112434676543674628493180980) (lf 105563317338136))))) (node (node (node (node (node (lf 1335431) (lf 10201333784) (lf 1335431) (lf 1335431)) (lf 62126769446959) (lf 53331750412365) (lf 139104664576213)) (node (node (lf 5435957263) (lf 136351119769646) (lf 5435957263) (lf 5435957263)) (lf 11437512784544503578662) (lf 977398781112287384) (lf 1007711)) (node (node (lf 8043618171440365453450) (lf 15705227370) (lf 8043618171440365453450) (lf 8043618171440365453450)) (lf 68723570860077) (lf 57731273482279) (lf 3473729)) (node (lf 15637749927) (lf 127008023109831) (lf 139104127639725) (lf 3375473))) (node (node (node (lf 92919001391241) (lf 119857237147676) (lf 92919001391241) (lf 92919001391241)) (lf 132503030800529) (lf 1080978823225868432) (lf 66528440295481)) (node (node (lf 12013756563) (lf 12482797626) (lf 12013756563) (lf 12013756563)) (lf 94298575369917379513745432) (lf 120960977551514) (lf 3162371)) (node (node (lf 6510092317) (lf 16107044960) (lf 6510092317) (lf 6510092317)) (lf 106115557073053) (lf 66528037642343) (lf 3408207)) (node (lf 96218878664843) (lf 15638012041) (lf 1892527) (lf 3424633))) (node (node (node (lf 11476885643) (lf 548899) (lf 11476885643) (lf 11476885643)) (lf 133603213631667) (lf 1089988771796639890) (lf 1121530463204868280)) (node (node (lf 1499271) (lf 12885688384) (lf 1499271) (lf 1499271)) (lf 136901614182553) (lf 121510733389981) (lf 3195173)) (node (node (lf 1384611) (lf 138554572243056) (lf 1384611) (lf 1384611)) (lf 4362575929) (lf 1080992019110232232) (lf 3375457)) (node (lf 11879686315) (lf 129207314768011) (lf 132507057856721) (lf 3506559))) (node (node (node (lf 43433863553039) (lf 16643981347) (lf 43433863553039) (lf 43433863553039)) (lf 12685058227) (lf 14430134471) (lf 114852675792889672658288700)) (node (node (lf 50031738707979) (lf 16643981379) (lf 50031738707979) (lf 50031738707979)) (lf 94905178124557991190806554) (lf 1859683) (lf 3424567)) (node (lf 100617059377319) (lf 696393) (lf 15772442827) (lf 3506535)) (node (lf 11142112670088899641358) (lf 14832738445) (lf 134156727763122) (lf 128652524994576)))) (node (node (node (node (lf 89070240874630) (lf 131951596797976) (lf 89070240874630) (lf 89070240874630)) (lf 62126769446929) (lf 53331750412305) (lf 1135043461982863540)) (node (node (lf 7674638247921714299016) (lf 12214362166) (lf 7674638247921714299016) (lf 7674638247921714299016)) (lf 101167352135846) (lf 51133398212635) (lf 778303)) (node (node (lf 846763051944411276) (lf 16913186940) (lf 846763051944411276) (lf 846763051944411276)) (lf 95509714830349899516968988) (lf 13208400238713586335814) (lf 3195205)) (node (lf 12416524425) (lf 1646665) (lf 132507057627309) (lf 3482023))) (node (node (node (lf 1138699) (lf 128653330300956) (lf 1138699) (lf 1138699)) (lf 1466419) (lf 12470512453668838203458) (lf 113643749955258445950943288)) (node (node (lf 954862087250813074) (lf 12483035194) (lf 954862087250813074) (lf 954862087250813074)) (lf 106115288719529) (lf 53332555817037) (lf 3293443)) (node (node (lf 6510092305) (lf 16643981413) (lf 6510092305) (lf 6510092305)) (lf 139100905906333) (lf 66528037642313) (lf 3539279)) (node (lf 102816082649227) (lf 58829979639883) (lf 70926084186217) (lf 3187075))) (node (node (node (lf 86321394720907) (lf 1753123) (lf 86321394720907) (lf 86321394720907)) (lf 8929061901273753084066) (lf 7852433491) (lf 8389615675)) (node (node (lf 963870386017157254) (lf 131954281152576) (lf 963870386017157254) (lf 963870386017157254)) (lf 1531963) (lf 1135028616763703500) (lf 3326245)) (node (lf 1482921) (lf 106115557171377) (lf 67627280851043) (lf 3490145)) (node (lf 11879686285) (lf 1053962173263995018) (lf 67627817787491) (lf 10939924496))) (node (node (node (lf 113809185431691) (lf 102266258800686) (lf 113809185431691) (lf 113809185431691)) (lf 12416622741) (lf 53332287332377) (lf 139104664395965)) (node (node (lf 14698127515) (lf 13825212494) (lf 14698127515) (lf 14698127515)) (lf 846779546229620890) (lf 106994141370980030466244642) (lf 3309881)) (node (lf 127005875364007) (lf 1745097) (lf 1941613) (lf 3309929)) (node (lf 11879702699) (lf 44535523106831) (lf 66528306159701) (lf 138548129792016)))) (node (node (node (node (lf 9666409167489381498887) (lf 10940022812) (lf 9666409167489381498887) (lf 9666409167489381498887)) (lf 97318524493969) (lf 62128917192721) (lf 8121147507)) (node (node (lf 5570256915) (lf 12214599734) (lf 5570256915) (lf 5570256915)) (lf 35737953558569) (lf 104576584825607806998102042) (lf 8658067553)) (node (node (lf 990895282651824268) (lf 128657491050586) (lf 990895282651824268) (lf 990895282651824268)) (lf 139101174472891) (lf 15638257891) (lf 3342661)) (node (lf 32438747504683) (lf 7047159881) (lf 1974507) (lf 3424627))) (node (node (node (lf 5033385995) (lf 138548935098396) (lf 5033385995) (lf 5033385995)) (lf 32439284424723) (lf 133605092925651) (lf 136905641238713)) (node (node (lf 1253511) (lf 131953878499386) (lf 1253511) (lf 1253511)) (lf 136901614297257) (lf 68725987057749) (lf 3449251)) (node (node (lf 811043) (lf 136354877866086) (lf 811043) (lf 811043)) (lf 4362592315) (lf 108807751488355205353373736) (lf 3342675)) (node (lf 8633859947400709554314) (lf 99740291179273090748661770) (lf 13577380161132188991568) (lf 3416479))) (node (node (node (lf 95118293082253) (lf 1335392) (lf 95118293082253) (lf 95118293082253)) (lf 3825639475) (lf 16443416787) (lf 8255266907)) (node (node (lf 101715094446217) (lf 13825065027) (lf 101715094446217) (lf 101715094446217)) (lf 33539064422427) (lf 1135028616360984732) (lf 3408175)) (node (lf 30239724216359) (lf 12953551024) (lf 13355992207901063921738) (lf 3195235)) (node (lf 15906218125) (lf 7315628109) (lf 111830139851395719213236274) (lf 105562780467216))) (node (node (node (lf 13892722831) (lf 14362722350) (lf 13892722831) (lf 13892722831)) (lf 1499191) (lf 136903762043093) (lf 139104597278908)) (node (node (lf 120407060603019) (lf 131955220676686) (lf 120407060603019) (lf 120407060603019)) (lf 102816283967642) (lf 133056612294818) (lf 3473723)) (node (lf 1384489) (lf 56630151028807) (lf 68726792478765) (lf 3441003)) (node (lf 11745452175) (lf 12322848423588720590862) (lf 68727597867093) (lf 95667712540696)))) (node (node (node (node (lf 1171591) (lf 105563585773596) (lf 1171591) (lf 1171591)) (lf 132504104607917) (lf 132505178579089) (lf 7986896951)) (node (node (lf 12013707411) (lf 133053121708086) (lf 12013707411) (lf 12013707411)) (lf 66524279136281) (lf 120410684874907) (lf 8658034753)) (node (node (lf 4362313753) (lf 138553095848026) (lf 4362313753) (lf 4362313753)) (lf 139100906021037) (lf 15504007367) (lf 3162443)) (node (lf 58827026554891) (lf 14564335817) (lf 1925351) (lf 3309941))) (node (node (node (lf 13624254603) (lf 12482723875) (lf 13624254603) (lf 13624254603)) (lf 133602945179827) (lf 133605092909203) (lf 136905574121656)) (node (node (lf 14429905049) (lf 12885450816) (lf 14429905049) (lf 14429905049)) (lf 136901614280857) (lf 105181121517887267174711324) (lf 3383707)) (node (node (lf 1859747) (lf 136355146301546) (lf 1859747) (lf 1859747)) (lf 4228341807) (lf 136905372803273) (lf 3490139)) (node (lf 7315234859) (lf 120410282221707) (lf 16175177961) (lf 3383707))) (node (node (node (lf 918828892453707914) (lf 15704342563) (lf 918828892453707914) (lf 918828892453707914)) (lf 7852204085) (lf 16443482325) (lf 68727329366109)) (node (node (lf 32437539397651) (lf 827459) (lf 32437539397651) (lf 32437539397651)) (lf 67623924883483) (lf 6510321753) (lf 3522863)) (node (lf 56628540203047) (lf 614467) (lf 15906726115) (lf 3359079)) (node (lf 26941189349391) (lf 13758980237) (lf 134706483585203) (lf 119856431841296))) (node (node (node (lf 13892706439) (lf 126455514972206) (lf 13892706439) (lf 13892706439)) (lf 65424633258023) (lf 136903762043033) (lf 1056887)) (node (node (lf 12550627467) (lf 14631485530) (lf 12550627467) (lf 12550627467)) (lf 35738222026781) (lf 958565) (lf 3277117)) (node (lf 7046832169) (lf 12027736542807803314182) (lf 110016824881924623227781164) (lf 3244397)) (node (lf 62125695688749) (lf 14027448463) (lf 112434676557187076642734132) (lf 10201096216))))))
set_option maxRecDepth 65536 in
private def prog0 : Prog := (q (q (q (q (q (q (q (q (q (w 0x21ea4a7c43b08d1 0x15f24a8c7e10412 0x83c438495389fa 0x81c3eb49558412) (w 0xfca4aac9550fa2 0x143a4abc40d09b6 0x14424acc35d06c6 0xdca4adc131026e)) (q (w 0x1864287495d873e 0x1d7e3df875e92bf 0x1d8c4b0c7a90db1 0x248c293892a92c7) (w 0x259e23a880a92cb 0x25144938475101d 0x1c2635e870892d3 0x259e49b89671245))) (q (q (w 0x1e2a4b5c7a90f4d 0xdca4b6c7a70f52 0x1efc36a496f88fa 0xcec19c886c92e3) (w 0x1e9c3d4874a92e7 0x149c30c862c8f4f 0x1afc3de869092eb 0x25e63df874692ef)) (q (w 0x1bc24bdc7bf0f79 0x1ae43b2497d8f7e 0x25ee4bd87a492ff 0x18644c0c9750d22) (w 0x26161e184a09307 0x20324c3c12d1005 0x1efc3c34989825a 0x1f9a4c6c7bd1317)))) (q (q (q (w 0x10741b9498f825e 0x1e8c3bf49918836 0x26562be86c91327 0xdac2be89930e21) (w 0x264e0af81e28afb 0x1a424cbc9710f0d 0x196445649998f8e 0xce4445499b8cae)) (q (w 0x1864482499d866e 0x268626c88fe933f 0x24024cfc99f1219 0x186c44949a19342) (w 0x186c44c49a3921a 0x188449b49a58c32 0x7924d2c9a51142 0xcdc43749a7833a))) (q (q (w 0x92c00749a98676 0xa6c14049ab827a 0x26be180834c935b 0x19924d8c2710c29) (w 0x26ce34985f90606 0x149c319896d0b71 0x26d630c86930ae2 0x19d24dbc2650499)) (q (w 0x4524dcc1c90396 0x18042f349bb8656 0x26fe15d8152937b 0x21da4e0c53f0c79) (w 0x2ec44949c38176 0x20408d49c58172 0x2726428800e938f 0x21b441e8079001d))))) (q (q (q (q (w 0x273635f87b29397 0x1caa4e7c7510e9d 0x27463e2872b8f1e 0x1cb24e9c22506b1) (w 0x275636e872d8ea2 0xa144ebc6b70dcd 0x1ed43db870493b3 0x27763df873893b7)) (q (w 0x277e456864d1179 0x1bca35dc6bb0df1 0x1aec39f46f98f6e 0x229435288ae8d77) (w 0x278e34c892c93c3 0x279648886a51189 0x1eca42ac855001d 0x21ac00749e793ba))) (q (q (w 0x27ae422800e93d3 0x3a4f6c857001d 0x3a407589ef9082 0xd640e6833293e3) (w 0x1acc38b49f386aa 0x1a424fac6cf06d6 0x7441ab47c38f86 0x27e6194867913ef)) (q (w 0x25ba4dfc2c1137d 0x1ec476447988f2 0x1ae436d496f90aa 0x27f638381e713f7) (w 0x27fe4f6807b11dd 0x2144475807b001d 0x280e26d89009403 0x20443b4a019402)))) (q (q (q (w 0x4040074a0591d6 0x137442888ff01fa 0x28263df86e2940f 0x2242505c0bb1391) (w 0x3a506c8fb0c36 0x1e3c3e24a0f907a 0x1b6e34886db1423 0x1af436f4a1383ce)) (q (w 0x285610983568dbf 0xa6c4864a178652 0xdca50cc8c31126 0x1edc3da4a1b898a) (w 0x287e23f8640943b 0x24aa510c18702a5 0x288e44b88c70536 0x2896188821502a5))) (q (q (w 0x734445883d10da 0x21445128876944f 0x46a512c1cd1156 0x21ac4df4a2980f6) (w 0x54a515c313062e 0x21ac4448a2d8426 0x20f418989be945f 0x84c4374a319116)) (q (w 0x210444589bf0682 0x28ce32486669083 0x28be51782151111 0xdaa428c85102a5) (w 0x4f41784a358e1a 0x54a4dfc9bf0276 0xca41ab486b90d6 0x28e607f89aa946f)))))) (q (q (q (q (q (w 0x1ace0a286b30d9d 0x21c4367c0790235 0x22344f5834101fe 0x190251dc0b3114a) (w 0x8545164a3d8c02 0x19143028a20945b 0xd52510c1390c82 0x3ec42a4a3f862e)) (q (w 0x21c2520c10301fe 0xce45074a438682 0x291607f80fb13d6 0x291e446861b11a5) (w 0x292644b861b1255 0x1b924cac9950289 0xa1c1718a4b8df2 0x293e30085e4949b))) (q (q (w 0x1c924e6c9cd0e49 0x294e3a38a518f7e 0x234a39dc7b70e75 0x18f252ac6990d26) (w 0x1a8c4694a578c02 0x1a4c4954a598d36 0x1a844954a5b8d2e 0x1a744694a5d8d36)) (q (w 0x1a7c4954a5f918e 0x228252fca5f0d4a 0x28da530c8970d3a 0x24b443d8153145a) (w 0x2584373485790ae 0xd5a51bc1e712c3 0x29961948a63843e 0x299e09c813d051d)))) (q (q (q (w 0x9cc230810d0161 0x436133828e8163 0x29a65338a2d03e2 0x266c45a865b122d) (w 0x3c1e0804c9337 0x2740584a6b86e6 0x29b63d487288163 0x299c0b7810d1459)) (q (w 0x22cc17f882c821b 0x299e2938512945b 0x3a537c83b001d 0x13a4492484d909a) (w 0x248c34e893694e3 0x5ce09c817294e7 0x251253ac61d1215 0x297652e89270d3a))) (q (q (w 0x29de188823d05e1 0x24423c6c6b90f19 0x29e6414892d096a 0x109e1b78371084d) (w 0x18ca3b9c7bf0ee5 0x67417247bf92da 0x5441654a7b8612 0x1ea43cb4a7d829a)) (q (w 0x2a06021811a94ff 0x2452541c07f001d 0x1eca542c89502be 0x8bc1784a878ee6) (w 0x9b41994a89832a 0x2a363d286329517 0x2a3e06480c3001d 0x2a46132826d05e5))))) (q (q (q (q (w 0x2a4e0f489610501 0x2a4a54ac96103d1 0x2a4e3478239033a 0x2a5e47784dd1221) (w 0x1b1454cc7af0d4d 0x18c254dc1450002 0x1c43ef4a9d8bde 0x27fa54fc1031482)) (q (w 0x1edc3ca4aa180fe 0x2a960ce81e89547 0x2a9e3ca87b70ec1 0x2554c12b1005) (w 0x46a353c6a90d4e 0x28743c446a981de 0x2ab62f685d69557 0x27b2557ca4b050d))) (q (q (w 0x1edc36b4ab181fa 0x204a55ac6f31567 0xd4a55bc2990536 0x6744434ab98666) (w 0xa6c4384abb9176 0x208a55fc86d157b 0x23e2560c8c1024e 0x2242561c92909b6)) (q (w 0x1292562c89709b6 0x136c4764ac78206 0xb9a54bca9709b2 0x2b2634786870472) (w 0x1bea565c15f03d1 0x57c28a46bd8d7a 0x13d609f84f48df7 0x1eca566c3011181)))) (q (q (q (w 0x1ae43744acf92fa 0x8e417b88ae95a3 0x2942544ad3845e 0x105c10485bc95ab) (w 0x2b6617c82e095af 0x19ca392c98b0e49 0x1efc2de498b8bd6 0x2b6e2c086728f7f)) (q (w 0x176256ec3a70c8d 0x11c5404adf8472 0x286e2608a1a95c3 0x280c4754ae38942) (w 0x2b9e3478aca95cb 0x2a4a56ac0fd15a9 0x2acc3ca4ae982be 0x174c2b7898a8f2b))) (q (q (w 0x2bae24d82f49317 0x1de2576c3811435 0x2bbe37b878f8f1e 0x6745648af18aba) (w 0x2bce3438929115e 0x2bd633c82750ce5 0x1842568cad10ec9 0x2bde33c867304ea)) (q (w 0x156a57cc23905c5 0x2bbc1724afb833a 0x1edc3ba4aef8ab6 0x213257fc6e515fb) (w 0xd4a580c9ed09b6 0x13a45794b03855e 0x2c162b7867895e7 0x1e5e3cb87a90eed))))))) (q (q (q (q (q (q (w 0xb82583c5d30aae 0x265c0f24b098d7a 0x2c3609587dc9617 0x2a0a3bacab30ee9) (w 0x20f641e8ac500f6 0x1fc4ff84d912dd 0xa024b7ca9707d6 0x13644574a8382be)) (q (w 0x2ace07e80fb115a 0x2c3e49184d91229 0x23ca588c45f0cf1 0x1cc2589c92309b6) (w 0x2c5638687318f5e 0x1c3438fc7af0e3d 0x23f21dac36b076a 0x2045374b178bda))) (q (q (w 0xc5c33b4b1980fe 0x2c760fd85ba9637 0x81644182050fd1 0x81258fc1db040e) (w 0x15c4334420592aa 0x2c8e30a85e49643 0x12a2592c29f11a5 0x15c42dd4b278876)) (q (w 0x1ea63d487629653 0x78c28885510b71 0x2cb60a682cc9657 0x2cbe2b6859f09e9) (w 0x2cc646284d9118d 0x184a599c45506e5 0x2cd631e864504e2 0x16e40f185070ab1)))) (q (q (q (w 0x1ae43c386d70ef2 0x1bcc37b86bf0d6a 0xc242b882e50de2 0x67434786870d02) (w 0x1bc60808a288d6b 0x136c4608845151e 0x40408d46f3918e 0x211652582828ef3)) (q (w 0x2c9c525c0450235 0x262e4c58556966f 0xa1259cca090f0d 0x17ac31e4b3b95a2) (w 0x2caa59fc525167b 0x1ae43c386d90eca 0x1b9c37486bf0d6e 0xa7c29382850dc6))) (q (q (w 0x57c347868b0d02 0x1b8e13282c88d73 0x151a379c6f31661 0x2cae31e86410322) (w 0x1ae2598c18d0c89 0x1e3c2ad46b98412 0x1bce37988c29683 0xd623fac7f5001d)) (q (w 0x11542344b4383f6 0x2b2411c8844968b 0xd5a422c68f0d16 0x8b45a3c35904da) (w 0x19a25a4c14f02a2 0x2325a5c6bf0f66 0x2441118b4d805a 0x2a643864b4f80da))))) (q (q (q (q (w 0xd52386c36b0002 0x26dc1268a9984ce 0x169c2d184f296a3 0x8c411b8a9a96a7) (w 0x5ec2b9815d16ab 0x16f42dd82850506 0x1afc35b87870dce 0x6740f286d50db2)) (q (w 0x1ade347868b0d02 0x1afe33782750c29 0x2d241338b530bc9 0x51e0a3800e8dab) (w 0xd5c1aa81890595 0x2d5e036811a8dcf 0x2d6614885250c7d 0xbda5adc0a10235))) (q (q (w 0x167c4794b5d848e 0x2d8618982f496bf 0xd524fac9f50289 0x24125b1c359039a) (w 0x2d9e4838b658b3e 0x19ca5b4c45d0ce5 0x38c4124b6b8c02 0x136c4924b6d91fe)) (q (w 0x136c43d4b6f91ea 0x1a9446a4b7190ea 0xdc426a4b738d2e 0x4bc3e844d389a6) (w 0x21e226ac87110f6 0x3fc080886f0cb6 0x2dde3a8879096eb 0x2de626283bd094d)))) (q (q (q (w 0x18f25bdc45f0bc5 0x19025bec54508f6 0x22225bfc63d0322 0xf6c2524b818cee) (w 0x91c2f44b838952 0x1a444bd8630970b 0x2e1e30b85ed12f7 0x12445c4c73b0f81)) (q (w 0x1a5c2588b8b8d22 0xec43864b8d89b2 0x75433943ab8756 0x128402483cc8763) (w 0xf942ca4b8f894a 0x2e4608182f28b2b 0x2e4e4b986a30d21 0x2e562ae82db0bb1))) (q (q (w 0x1ce62488b4b0e71 0x10341fa8a5309c9 0x192c2b8855694a7 0x741ce802c9697) (w 0x17a4302824c803b 0x64016439d8bc6 0x125200cc0930122 0x1c8a5cbc64d0962)) (q (w 0x41db86b10e02 0x2dde5bb874e9733 0x17925cdc20d0b71 0xd243344b9d848e) (w 0x14a420a85b6973f 0x2e8e076811a9743 0x179a5cdc5311735 0x54a5d2c5eb045e)))))) (q (q (q (q (q (w 0x16da5d3c8710586 0x3ac40c4ba9881a 0x6cc5ae4bab8242 0x2ebe2068882975b) (w 0x1a425d8c32b06a9 0xc8440c4bb38f82 0x2ed625884b31112 0x2e0625584b11702)) (q (w 0x1f025dbc31506a9 0x1a445dcc7b50f6e 0xdaa5dec6631777 0x1ecc33247178e2e) (w 0x1a445088764977f 0x1d96441852712be 0x19a2508c0bf0fed 0x4b443849db93b6))) (q (q (w 0x11742af85e29783 0x16ea5e2c4691787 0x25e42724b9f973e 0x2ee433447bd8f7a) (w 0x6cc4d549798d22 0x2f1e35e87c89773 0x21da5e4c69105ce 0x2f162d0838b178a)) (q (w 0x149c4ba896d0b6d 0x21ba4b6c87f1106 0x1a44438833d062e 0x1bb25e5c86d1726) (w 0xa0c3e486ed8e16 0x2f3614f870b8d22 0x2f0c5e7c02308d1 0xb8a5e1cbc510ee)))) (q (q (q (w 0x10344b64bc58612 0x2ddc272496d9106 0xa441ac4b778b6e 0x2f4e0c8835897a3) (w 0xbe418482f110dd 0x2f0e2cf8bc297ab 0x19125ebc6ed050d 0x16dc272852508d6)) (q (w 0xb0c2d08875081a 0x21b43108b9310e2 0x2f3c1c5846897b3 0x1034272846b17b7) (w 0x1d2443b85a110ea 0x17ac33187b50f6e 0x2f7644486950bc6 0x2f725efc2b70c89))) (q (q (w 0x160c441856f0abe 0x222425884d90c9a 0x2f765e183730b0a 0x2e9a5f0c40d0b75) (w 0x18fc3e382651726 0x2ddc3a785250ea2 0x20ec595846b09ca 0x21fc43686211106)) (q (w 0x11ac2928b76974f 0x2f8e59582b70c7e 0x5ca5eecbdd10f5 0x21e25f2c28f0042) (w 0xf941ee8bdd0942 0x2f0e2cf8bc306e6 0x220c35085df174d 0x1d243c48bd8974f))))) (q (q (q (q (w 0x54c3da87b70f82 0x20ec2f586050cc6 0x2e9c2f247c18d42 0x21d420687c10abe) (w 0x21fc5e1856f0b42 0x2f8c0a947c19106 0x2e9e35085df047e 0x28843a4846b09c9)) (q (w 0x1ed415b87b7051e 0x17ac302866302a6 0x21d42068ba70bca 0x15bc41d855f0b42) (w 0x1f0444186a11786 0x1624444864d0962 0x21da2c4c4d90b0a 0x16243dac373086e))) (q (q (w 0x270c3fb45899786 0x2ddc510c4750f83 0x13642d08875081a 0x222425888870d42) (w 0x221c293856f0b0a 0x21fc441887b0b12 0x1ed22c4cbc30f6a 0x160e5e185890b06)) (q (w 0x160c43c843b10ed 0x263434845839786 0x1c543a2879e8b13 0x104c12f836b0bfa) (w 0x2e842db862d0c66 0x149c35087870f4a 0x2636293895e8f6b 0x160a5d3c2af051d)))) (q (q (q (w 0x8fc2f245838b3e 0x1c441b54bc38c0a 0x16dc55586628e23 0x2ee41e0856c97b3) (w 0x32c1ce80c9001e 0x28c2f485831076 0x32c436439d8bd2 0x2f7643f86210783)) (q (w 0xd625f1c2b31781 0xb0c31f8be7831a 0x90c51c8b6102a6 0x2e4c19e887110de) (w 0x1774065883b10da 0x1d3c3a887c70d22 0x193426c84b109ca 0x3ac02a810e9473))) (q (q (w 0x2bc17c8bd51032 0x179c2f586050cce 0x1d3c3a887bb1472 0x1364258864d09ca) (w 0x135202ac83b001e 0x2dd418b8a6b00da 0x3c441824d1796 0x1f1c06582671076)) (q (w 0xf9c272874f0ea2 0x19cc2f386750956 0x160c02a88890c02 0xdcc1ce856909b2) (w 0x2f745ed847f08d6 0x16844418875081a 0xe7641d8a8e80ab 0x15606180550006)))))))) (q (q (q (q (q (q (q (w 0x11fc26ac1210fed 0x131c40c85a117b6 0x15443c83bd0942 0x21ea02ac87b06e6) (w 0x15443b47c78d42 0x122202ac8830f8e 0x1c541b547c7817e 0x257c3a283770e2b)) (q (w 0x178c0a284e70d9a 0x17ac2fb85f902fa 0x1e444ba86330b7a 0x1d3c3a887ad0ece) (w 0x1a6c5bb84e50af6 0x1d3e20685270c32 0x185241dc4e70bc5 0x18562f185e904d6))) (q (q (w 0x12224afc11d1031 0x16845ed8a398176 0x15f202ac87700aa 0x1e9c316457d8386) (w 0x19d425585eb09ca 0x165c02a47a78cf2 0x11d405a87f680ab 0x1ef63de8690816b)) (q (w 0x21c2535cb1506d5 0x16845ed4a8f824e 0x1d4439f4b1588ee 0x15458a88768e7f) (w 0x2dd65e38690962b 0x2a3e1948a8f1031 0x1d924c0c9811105 0x26023b2c87f0c32)))) (q (q (q (w 0x21da4c0c87f0c32 0x11745c9c5a117b6 0x15e45bb4bc780aa 0x149c43c84b10e9e) (w 0x159c44184a1081a 0x21f441c88730b2e 0x221c43d85a110ea 0x11ac2f1887f162a)) (q (w 0x15422d86731112 0x21ba02ac583178e 0x1545c94567867a 0x1d3e260867280ab) (w 0x15602a85a116e1 0x220a5b8cb7505c5 0x28425bac87f131a 0x2afe4388abf0546))) (q (q (w 0x11e45c9c12d0fed 0x255c5368762978f 0x21ea3b1c88316ea 0x19cc4444a6d8d3a) (w 0x2f5625584b11797 0x2c544438a6d00a9 0x1a445c4849280ab 0x2e2618a82f2962b)) (q (w 0x6441a94bdd81da 0xe1e1c3846897d3 0x1a4202ac59f00a9 0x37417b49d193a2) (w 0x2fb602483ca97d7 0x13ca5f7c2b30c81 0x4f412944f3827e 0x13de09f84f684a7))))) (q (q (q (q (w 0x6d2128c13d04a1 0x4ec0dc41b58276 0x6de09d81b68373 0x93a0bac13902e9) (w 0x4f4126424f827a 0x26de09e89b6849b 0x2c62102c3430409 0x4fc5a94b1980f6)) (q (w 0x1afe22f86be96a7 0x14ca4bac69b12e9 0x13fc2fe453389f6 0x26ce32789b28bfb) (w 0xee21bfc35d06fd 0xd7c1db43b986be 0x14d627d8534876f 0x17fa29bc4fb0a6d))) (q (q (w 0x13fc2fd45ff89fe 0x59609881648bf7 0x10ba2bfc4fd0afd 0xd84218442f86c2) (w 0x10ce1b084328863 0xdf20d1c1330345 0x4dc276437d86ba 0x13ae09b84ea89db)) (q (w 0x28c2277c13709dd 0x13645cb4a318562 0x26be19b89ae972f 0x26fa4d6c3391359) (w 0xac44204bf19456 0x2a7630b8a9c9083 0x4325a8c13d16a1 0x193c53d410d869e)))) (q (q (q (w 0x294e3508a5294f7 0x2e625c6c64d1719 0xcf45264b9986be 0x2a4e30f8a92949b) (w 0xeaa574c62115d1 0x193439c43ab86be 0x2dde3508b768e73 0x1e9a36ac14b0da9)) (q (w 0x1abc00047a78d3a 0x1ac635880008d5f 0x2355c6ab0001 0x1b0400b40018d5a) (w 0x26e361809a802f 0x512356c6c50289 0x1b240a246c18d8e 0x1b1636581448d87))) (q (q (w 0xdaa0a2c6cd0289 0x1c4c1b546c78e1e 0x1b263e4869086d7 0x26a348c7c50d21) (w 0x1d4400b409b8f6e 0x1b2e3d78754802f 0x1d5a366c7af0da1 0x1ec435546d18f62)) (q (w 0x1b063d886c08d57 0x1b0a363c7b10d8d 0x1e8c38846c38f46 0x1c463c287588e1f) (w 0x2389c7850ed9 0x1e1436240018f0a 0xdae3c2836a8d8b 0x1cd238dc7450e35)))))) (q (q (q (q (q (w 0x1d1435747358e8a 0x1c563a287148d5f 0x1b82369c7010da5 0x1c0435846e18e02) (w 0x4e609c800e8d63 0x3a0a5c14b001d 0x4ec007413f827e 0x4f609e800e8277)) (q (w 0x3a0a4c149001d 0x216400747019092 0x1d4642e800e8e8b 0x3a3aac865001d) (w 0x205c007475790c6 0x1db6434800e8eb3 0x3a3c2c861001d 0x1c0a9400f8f9e))) (q (q (w 0x2e0058152800f 0x13b2006c00d02a5 0xd8c275415386c6 0x13b61b184ee89d7) (w 0x13aa0a9c4f902a5 0x13e427644eb89f2 0x13be5018a0489db 0x26b23d1c699135d)) (q (w 0xc5c4df47af8c36 0x1ede1a78a688f63 0x294a3e2c33f14f5 0x9d436a47c989b6) (w 0x21c4159886c8dab 0x38c5e247cf867a 0x212619e83c0902f 0x178a42cc289136d)))) (q (q (q (w 0x2ac2f2485d89e6 0x2c003813c90c3 0x178c430844490c7 0x219631b835290c3) (w 0x6da434c047036d 0xbdc17989ad8392 0x26fe00480a9135f 0x16ea501c9770e05)) (q (w 0xb5c2ad4a058b12 0x29a622a8b7a94a7 0x29ee2f284570bd1 0x1845bdc0dd0235) (w 0x2fd628f846897e7 0x220c5a5878f0d21 0x7542c94bf79102 0xbca5fdc67717f3))) (q (q (w 0x279c24a4bfd81da 0x12d4071866917ff 0xec0884c018612 0xd5a601c0eb0236) (w 0x1cec5d94c05864e 0x3026214883a980f 0x1dcc605c4e70aad 0x303e0528444981b)) (q (w 0x2ba608c4e70bd1 0x44408a809d04e6 0x54c358875c813b 0x305602181b69827) (w 0x46c17982f70626 0x30665558664982f 0x1cda60dc5a510e9 0x1c5374c1d8d62))))) (q (q (q (q (w 0x87c60fc00b001a 0xd541ab82c10576 0x308e21485e69843 0x10a46084c25845e) (w 0x15c44bc4c11845e 0x155a4bcc8811106 0xc5c33c4c2795fa 0x28162b88a049853)) (q (w 0x30ae06280cd14dd 0x220a616c183051d 0xbe41ab4c2f8b32 0xfca619c1fb1863) (w 0x1ecc3334c3586ea 0x198c4e683f2986f 0x22024e6c571075e 0xa441aa4c398b3e))) (q (q (w 0x309e61387269877 0x1ce62b883af0e71 0x30f615e82c3183d 0x1f3a5e8c1fb17a1) (w 0xfca3e7c86f1352 0xd524d4c5b70e4a 0x3b44374c3f97e2 0x310e19086769883)) (q (w 0xd4a61acc3508d1 0x7044fa4c458522 0x19944d9852f0a62 0x1e1c3d985b70b76) (w 0x1dbe38a876e988f 0x14ca3c0c7150f01 0x29ba624c6c10ed6 0x29ba625cbcf0142)))) (q (q (q (w 0x128425280a10092 0x313e21a8c4d979e 0x2f4a628c0bd14dd 0x15e44fa4c53831a) (w 0x7ec2de49f58af6 0x3156148862b06b2 0xd641aa81cd0459 0x1e9462a863298af)) (q (w 0x31563d2862d0f0e 0x199462cc2f906a9 0x40407e8a6e98b7 0x87c189835698bb) (w 0x31862c485b698bf 0x19ca631c5710b6d 0x319e3058c6597f6 0x2f62634c60b0ce5))) (q (q (w 0x2cfc2de4c6b8bd6 0x17ac2f68bca98db 0x31be15883549797 0x2f5433b858317f1) (w 0x2fe61b986070956 0x25c21980131839 0x124424a83f50342 0xebc2ae83f310de)) (q (w 0x179c44084e7048e 0x21b421b80550bc6 0x1dcc4bb861b10ee 0x13943a38a5113ba) (w 0xdcc225860717f2 0x2214443883910e6 0xdfa60ec883081a 0x14bc00986c70e32))))))) (q (q (q (q (q (q (w 0x1cb4316895707ea 0x10343e1899912d6 0x31ce30d83c098e3 0x21cc43e84ad18e2) (w 0x260428083d11106 0x31d643c83af110e 0x1cdc1bf83670865 0xc404b86b10e3a)) (q (w 0x255c24884950026 0x1d1c52889dd0e6f 0xebc63a84e50f92 0x220c206883910e6) (w 0x26042808879183a 0x260443b8c39110e 0xfd263ac875110e 0x8141d7809100c2))) (q (q (w 0x16ec440887103f6 0xfa42c283e30656 0x2f5433b88190ade 0x1e1c27284ab0966) (w 0x26644bb872d139e 0x11a2102c883081a 0x12441ba8c778852 0x29444ee8c7992ae)) (q (w 0xf061e0887698f7 0x31d42f582050c36 0x21e443a8887183a 0x155c0df857e98eb) (w 0xcac55f41bf8aba 0x12ac2c5867918fb 0x302a63fc4b31032 0x10dc5ea85e30ade)))) (q (q (q (w 0x302e63f83730c0e 0x31fe2e48229157d 0xdcc27386070bc5 0x31fc2b7858b0aae) (w 0x10a4202840f0fa2 0x1494605849109ca 0x1cec57e89cf0c5a 0x2ecc4cc897b12d6)) (q (w 0x21c2605c3af0f86 0x29ac2194b939726 0x31fe2cc887e94d7 0x22146058c818c32) (w 0x320e2cb88809817 0x2172605c8871816 0xdcc21b885d8b32 0x12ac5ea8adb0b16))) (q (q (w 0x10a41d78490990b 0x165c39d8bdb1102 0x21fc30c8c879766 0x221c43a8c850b32) (w 0x31d443b8c0b0bd6 0x2214444887910ea 0x12ac5da86789817 0x18cc18b8abe976b)) (q (w 0x167c43f85270f4e 0x13943a5896b10ee 0x160c4438883081a 0x22042c18bb50b2e) (w 0x1a1432d865710de 0x222443c88751816 0xebc5c54c0b910a 0xdfe009837e9717))))) (q (q (q (q (w 0x31d620683f512ae 0x21bc17c81bd05c9 0x17c45c08677028a 0x194c41c887d0bd6) (w 0x12342e94b818956 0xebc24784eb1702 0x1c5438c875b18ea 0x149c298852f0d8e)) (q (w 0x21cc43e85b70b76 0x1af420684ad095e 0x1cb43e18a7f0d92 0x185c4bb87871332) (w 0x31f44bd448d8ca6 0x15bc247cbcb0cf2 0x194c4438617091a 0x2e0625988190956))) (q (q (w 0x15bc2ab84e918fd 0x123a63ec3af0ca6 0x12ac32988870c2e 0x2202247c4b31032) (w 0x2bf4247858118fa 0x194c44386171766 0x21d443d8b811106 0x273c272448f90ee)) (q (w 0x1ef620687bc9703 0x25ec31681810a65 0x25ac27485d10a67 0x1dfc0df86170f86) (w 0x10ac363870f0ed6 0x2ecc57e83af1716 0x320c0dfc6170ca6 0x273c272840b080e)))) (q (q (q (w 0x21cc43e89990eff 0x185c32987bd1106 0x21d443d848f110e 0x21e443d8c0b1112) (w 0x4c358871c891f 0xfd463a842d0062 0x194c248849512ae 0x2ec3fb4c0b881a)) (q (w 0xdca644c475190b 0x307a645c4cb099a 0x323619283590582 0x123c647ca21110d) (w 0x194c4cc448f90f6 0xdc43e34c918c2e 0x186c43b8c1d10da 0x13944e78c910f7a))) (q (q (w 0x220c43d846b081a 0x1acc3c147c7910e 0x97c0be8994983b 0x2ddc31985bd0386) (w 0x167c43f89750a4e 0x154229837307a2 0x1f1c34286571102 0x1e344b58c91110a)) (q (w 0x13943a6874b139e 0x2224443883910fa 0x21ec441840d08d6 0x221c246887a8f8f) (w 0x2bda4cac8751106 0x26542b78bd508ba 0x2656255887b0b96 0x8143da85eb18e1)))))) (q (q (q (q (q (w 0x2224439887d12ee 0x54c61347b59106 0x1c5438c875b18ea 0x2fc4364c278d8e) (w 0xebc3da8c758c36 0x15bc2c188810cae 0x30e23dac885110e 0x21f46388c93875e)) (q (w 0x196c25684af10e6 0x196c4c08c750a02 0x2ed45ea886f0bd6 0xdc424484850f6a) (w 0x12b44ca888517f2 0x21ec44187c7095e 0x11ac4448875110e 0x2ecc57e8c7c8f6b))) (q (q (w 0x32423e3c5811102 0x16b4439887d0efe 0x265622d8b688eff 0x11ac443877f10f5) (w 0x2bf441d85568eff 0x32041d786571766 0x22041b9860708a6 0x221c2b785830b16)) (q (w 0x2da61108c1e9077 0x265424480bb0909 0x21d43bf88851076 0x21e424787b51112) (w 0x194c30b87c68eff 0x1f1c4ca8af68f8f 0x21da3e3c8870b96 0x19dc1958871178e)))) (q (q (q (w 0x22142c583730c0e 0x2afc4bd483b9112 0x196c2cc887f0c32 0x21bc2f584850656) (w 0x2ed45ea89950cf2 0x12cc40c87c71076 0x11ac3da877f0956 0x21d4443887b091e)) (q (w 0x125a242c88910f2 0x101c0df448f972a 0x2f020dfc4e50816 0x5f4317477f8656) (w 0x13aa3dac5310b7a 0x9742ea862f0a4e 0x1d6c3da814504b2 0x28cc2bd85790e2a))) (q (q (w 0x1e34238846d0cc6 0x1ef453f896b143a 0x17b43e18bb30d22 0x21fa12cc40d0c2e) (w 0x15c433147c78b3e 0x287425885ed04b2 0x121212cc6171766 0x221c12c848b07d6)) (q (w 0x20ee43e88731072 0x221c30b8a210f79 0x2bdc2b7848c972b 0x12ac41d836f0b96) (w 0x221c12c8889172a 0x96643e88731072 0x123623480a50891 0x165c441483b8706))))) (q (q (q (q (w 0x6042bb8144972b 0x18b43318a3304ba 0x10ac2f68b870e2a 0x165c4408b8b037e) (w 0x323c272840b080e 0x2ecc4e7896b143a 0x21cc43e8c910f86 0x220c44386171072)) (q (w 0x8a41ab41bf84b2 0x1f4440c832b0aef 0x4b4095812110e2 0x1f025e3c7f71783) (w 0x2fe643887c1825a 0x12c444489c3178d 0x6fe12c8883037e 0x307a12cc5270f8d))) (q (q (w 0x31d61608c718576 0x54c21987350eb5 0x2e5c2488557012e 0x198c3d989dd0ee6) (w 0xfd41bf83f298fb 0xebc39b87c886ff 0x29444ee859f1102 0x139430c874710fe)) (q (w 0x20e4439840d0f7a 0x1cde64781bf110e 0x32464448bc11909 0x101c535844f0cc6) (w 0x125427280970816 0x266439d8a1d139e 0x22041d78b8b1766 0x21cc43e856f0b2e)))) (q (q (q (w 0x325e39b8b94992b 0x14942e4822917f1 0x29ac3e8844f0c5a 0x10142058407081e) (w 0x273c24a84e5012e 0x2ecc4cc896b0e76 0x22041d78b8b0f86 0x21cc43e8c95192e)) (q (w 0x220c64781bf110e 0x198a203c8770e6e 0xd9c1bf4c958bee 0x1aac39987190866) (w 0xc400980970002 0xfcc1fa84950922 0x13943a38a5113ba 0x220c64084068003))) (q (q (w 0x137c018c8870e6e 0x21fc649837e880f 0x1b1c38c8883081a 0x17f239bc87310fa) (w 0x25d464bc63304be 0xdac3ce87370a4e 0x25ac3968485071e 0x21f444187c31332)) (q (w 0x122c44383eb10e6 0xc425884ad095e 0x178a39bc407037e 0x166439b4c99886e) (w 0x32663038c989937 0xd6a64bcc970c59 0x13841f94c9d8656 0xdac3ce8c970a0a))))))))) (q (q (q (q (q (q (q (q (w 0x155c64c8373071e 0x162c44084f3075e 0x21cc43e856f0b02 0x222425684af110a) (w 0x2bf43e1896b0962 0x21fc4cc872d1766 0x25ec55f888686d7 0x19e45ea832b0bd6)) (q (w 0x221c39b8c9b06d6 0x222425988190956 0x101c0df80310962 0x221c640836b90ee) (w 0x21fc6138c38880f 0x179239bc87310fa 0x309e11f8abf8c12 0x21fc1c78c930e6d))) (q (q (w 0x122c1f584850ade 0x12c425684af037e 0x221c1b586190062 0x2fe20dfc4071106) (w 0x20640df86790656 0x12ac25884b31112 0x165c5c740318062 0x30820dfcaf706e2)) (q (w 0x21c43e88229191a 0x2f043fb8127024a 0x1f0c4b5853286d7 0x19cc22b8af6880f) (w 0x1dac20341bf837e 0x29453744078d8e 0x1294253804500e2 0x70433244858236)))) (q (q (q (w 0x95c0a2857b0b76 0x1c543ad84eb0baa 0x2e1c3da862d0a5e 0x1f0c4b58a7f0bda) (w 0x1a443c68bb3143a 0x9740e0830c84af 0x2e1c3328c470696 0x88c60f430d8bda)) (q (w 0xd541ac8533864a 0x49443887d113f2 0xcb460f4737824e 0x1c3c3a184be9843) (w 0x1d0e21485e2897f 0x17542e980990861 0x2bdc22e8c4e8863 0x2a56dc58115b6))) (q (q (w 0xcc1dc4c478646 0x13a41dcc3f707e6 0x1cc427084310a0a 0x14b43878a350e42) (w 0x21cc43e85ed0c5a 0x1cb43e1896b14fe 0x10c625b84bb1332 0x10ec270c0ef0949)) (q (w 0x12f440c84ab0a0b 0x103421884068a5b 0x12ec439887d0816 0x21fa203c5ed096e) (w 0x221444385990862 0xc443c88770a5a 0x1bf418685ba8863 0x14bc12b870f0ae2))))) (q (q (q (q (w 0x101c218888312ea 0x14b444285ed0c5a 0x21f425e84bb096e 0x21e4443883910e6) (w 0x25ac4bb88770062 0x1e345d98a1d0f86 0xdac25f42578d22 0x174c2ab85ef075a)) (q (w 0xe3c2cc887f09d2 0x2e3c214843506e6 0x16042c6858b1102 0x21cc43e81bf0ade) (w 0x21dc255888707d6 0x2ecc57e87c314fe 0xc443c82571112 0x327443841bf8b96))) (q (q (w 0xc362dd81fb0696 0x1cdc40c84bf07ae 0x25ec31682910a5e 0x25ac255887310fa) (w 0x2224348878d0f86 0x21c463a87f686d7 0x101e09381210e6e 0x514293871b06fd)) (q (w 0xcac1e988710416 0x14bc2038819097e 0x7542db85bb0a62 0x17c45e586770ade) (w 0x21cc43e836b0bd6 0x1e3439684ab1072 0x266420688890d22 0xa442b7830c8417)))) (q (q (q (w 0x12e454e8af71032 0x220c206820b0896 0x12ac44385cb037e 0x1a443c687c312d6) (w 0x6fe01882571112 0x128425280490739 0x6fc442820b8876 0xc443c88770956)) (q (w 0x95e0668c5c837f 0x21b4442843b094a 0x221c0df861b0c2e 0xc443c88770956) (w 0x16f41eb857c837f 0x6fa186c5270b6e 0x10ec62641bf89be 0xf4e114835a86d7))) (q (q (w 0x21c21ebc6b30ee1 0xa441a382f907a6 0x2ecc50e897b0cce 0x2c9c07b84d687a7) (w 0x16642cb84f28863 0x10ec25fc5e30973 0xf4c2f585ed110a 0x1bf61c1846887a7)) (q (w 0x103c3e883d31921 0x220c4cc89cf09ca 0x21dc0df88870f7a 0x21dc639803110f2) (w 0xdbc2184031910e 0x10ec02a83c706da 0xf4e5348614837f 0xc2218c1c90369)))))) (q (q (q (q (q (w 0x2062018c8871442 0x3dc593470f880e 0x4141e384a68e37 0x1cde00f8a6e8e63) (w 0x2a7603083a907e9 0x320a5e5c5eb0bc9 0x194461c4c4d8cb2 0x19dc190870e989f)) (q (w 0x15bc2c3896d0bd6 0x10d4627888715ee 0x19544378adb158e 0x192444486511102) (w 0x1c3e0188877110a 0xbd44b6c26704a1 0x314257bc2f715b7 0x11d43fb8ac7087a))) (q (q (w 0x21bc44087310e1e 0x221c44286550ca2 0x21dc10588770062 0x254c1b48c968417) (w 0x97c35987830f42 0x25d431981c302fa 0x1d2c3c6896b0b7a 0x149c2728b770e9a)) (q (w 0x220c2068c8904bf 0x22042cf887f189a 0x21f432a864f0cb2 0xda625586851072) (w 0xc444286511905 0xc5c55e81648e1f 0xdec35687a70d9a 0x14440e1856f02fa)))) (q (q (q (w 0x16f42db863316ea 0x25d429385cf0be2 0x20e443e8c4f10fe 0x103432488890d0a) (w 0x1d7c3c6896b1106 0x13943a3874d0e96 0x220c20688850956 0xda4437870f1442)) (q (w 0x221c01888770416 0x173e0df839c82cb 0x1b36444864b1102 0x1c3e234847d178d) (w 0x414593804b05e9 0x17a42f189ab0cde 0x165c1c2838309e6 0x1b3450d870f0876))) (q (q (w 0x11f426a470f8876 0x153c3b1447d88d2 0x21f412f8b770aa6 0x149c20686851072) (w 0x22022a9c88310fe 0xf1c3b189a90a9e 0x29bc0828b270752 0x21fc2938553016a)) (q (w 0x11f41ba83850706 0x197450d84c91032 0x1c3c441840d0d9a 0x21bc0b285cb0876) (w 0x221c10584ab06d2 0x325a05ac8770062 0x1c543c5879f12d6 0x97c25784ad061a))))) (q (q (q (q (w 0x97a0b2cc890a4e 0x1a1441c887d176a 0x196c43786570ca6 0x3224206864d1112) (w 0x220c2cf858310fe 0x220444388770b2e 0x21e432988850cae 0x21fa105c031016a)) (q (w 0x82c1c7859f02ca 0x21f42cb8883081a 0x1a14443883910e6 0x2204326865310ee) (w 0xc405a88790cae 0x2d607a82f48063 0x59625380a9088d 0x1e8a105cb1d06ad))) (q (q (w 0x18ba12fc20d0542 0x2ac4df430d8b66 0x21a223ec44706d3 0x82a2a7c2f3038e) (w 0x22044bc857105f2 0x82e348878d1106 0x27d4150820d0699 0x19a433385f90bee)) (q (w 0xd5405880da841b 0xc4c0d582f48163 0x154e2bc85b68543 0xe6424644098812) (w 0xdbc41d46cd86de 0x2a41e684a68e1f 0x1cc65c784470012 0x21ea3b1c247051d)))) (q (q (q (w 0x139c5e540318062 0x1e9e18f8c1e8f17 0x130e26384c306e5 0xb1441dc22906b1) (w 0x48443887d10fee 0xe724d4c127024a 0x31724dfc4a7078e 0x1f424dfc9bf0192)) (q (w 0x1fdc0368abd8256 0x21dc4e1811b073a 0x126c5e78c5c963b 0x18743de846b163a) (w 0x165c441859f10fe 0x221443b89bf0956 0xb1405849bf90f6 0x21c43e887f70052))) (q (q (w 0x49c092812108d6 0x26fc43c40b189ca 0x2dd63b78534937f 0x12125e5c65f0aad) (w 0x2f2c2e9448581de 0x129425384290752 0x2f2e25e881901de 0x1b453780c310ed)) (q (w 0x272626c11b003e 0x270c251809d88b2 0x20c1d4803b1806 0x3134030801f07ea) (w 0x20e07783eb0236 0x1f444d484851031 0xc4206840f1106 0x2940228736890b))))))) (q (q (q (q (q (q (w 0x3bc25284a70236 0x25e461888708947 0x128c40c84bd024e 0x1a443c685bb03f6) (w 0x1cde44088830ae2 0x1cdc4e1c61f0781 0x1cde24288890b32 0x49c4d4820b10e1)) (q (w 0x1cac5e580831032 0x2ecc3488a7f15fa 0x21fc30e84e90f86 0x220401884850e6e) (w 0x3bc58e40839112 0x220c4d484859032 0x18408d4737881a 0x21e404188849353))) (q (q (w 0x19ca041c9bf10f6 0xea44c54bcb8b16 0x262e25284a70852 0x30c611c80c710d9) (w 0x2a762538a9d0235 0x101c09389f910e1 0x313e0778819080f 0x1664441840d153a)) (q (w 0x22144e186910e56 0x2bf4627898a953b 0x13a43e18bb314fe 0x20c54e887f0c3a) (w 0x220443c887b110a 0x10346174083937e 0x15c45cf88709317 0x1e342cc88830416)))) (q (q (q (w 0x22045d98691143a 0x21b412b8b1c8417 0x82c12bc61f10ee 0x82e44484ab1316) (w 0x21bc40c8c311789 0x3740818c5d01de 0x18745d986f9163a 0x82e444820b10fe)) (q (w 0x191443882c50fed 0x11ac0938121153b 0x270c5cfc0310f7a 0xc429d85991106) (w 0x273c39b80b0978b 0x2f1443f861d1332 0x82c50d84c91032 0xc44df80830956))) (q (q (w 0x20e43c887b110a 0x182c22380cb04a1 0xbdc33982670156 0x129c2b5856105ea) (w 0x2c60188103094a 0x20640928c4d0fa1 0x220408180b10992 0x1954328888910de)) (q (w 0x21e444280830c92 0x11dc1b9408390f6 0x11c0da40b188f6 0x120c24083728417) (w 0x1cde16283588ad7 0x257622d83e112b9 0x26fe1d484991869 0xdca0b2c1650941))))) (q (q (q (q (w 0x19125e2c6790b0a 0x5fc5ba4c31858a 0x3ce07984a496eb 0x68c2fa82350ba9) (w 0x20e443e86d30d66 0x12dc2f986628347 0x6f429581a30e2e 0x2e842ac85b70b76)) (q (w 0x10342b883b3075a 0x21cc43e888317ee 0x25dc3d9878709d2 0x2ecc57e87c314fe) (w 0x19e20d1c8810c3a 0xc7c33c41bd8656 0xc6c33b43ad8b0e 0xbb42b643b38c1a))) (q (q (w 0xef45bc85850cf2 0xbd405382508beb 0x11ec43b46d385e2 0x1f1a626ca1b186b) (w 0x29fc2e94c4f8c3a 0x2eac3fb4c518f86 0x124c21480bb1896 0x266439f8b1d01ba)) (q (w 0x20c25888850ca6 0x222443d8885189e 0x2cfc2db4c4b90ee 0x28743a6878d0cc6) (w 0xab43204b3f8e92 0x31ce13a8612989f 0x32062c3832f0cf1 0x308633b8b7f1841)))) (q (q (q (w 0x30f4641c2c71725 0x14f45ef4c898c8a 0xb1c1618b92991b 0x15bc2db85250c8a) (w 0x3212648c5971106 0x19e41958871025a 0x165c441840d1922 0x21dc610860d183e)) (q (w 0x12ac25988191902 0x1e1c625803110f6 0x20c329861d12ee 0x30862cf887f110a) (w 0x320e61e8c83183d 0x149431e86450c1a 0x32162b785870b6e 0x254c23784730f01))) (q (q (w 0xdcc0e187f707a2 0x15142de85b70176 0x1974439887d0a4a 0x10343de80310f0e) (w 0x2214041865312ee 0x18343058c1f1912 0xe6c24647818062 0x71c2b649538a8e)) (q (w 0x21c44ab83570752 0xcbc24687c106ea 0x5344a98b9f1032 0x1cb42a6860b0f02) (w 0x220c2068c851332 0x21dc24584f50b2e 0x18744bb87871842 0x21fc44280830ca6)))))) (q (q (q (q (q (w 0xc443d8c4b0b3e 0x2cac1b789528f03 0x165c3c0863d16fe 0x122c018859f10ee) (w 0x17445ec47818106 0x220c5fb840d0ae2 0x194c2588b8b075e 0x174644088850106)) (q (w 0xddc01a85750e19 0x143c2ae855706f6 0x174429c887f09d2 0x1cfc3d48afd172e) (w 0x1f0c5d9842b085a 0x21cc43e8b8b1332 0x221432980311072 0x20c2588881075e))) (q (q (w 0x1dcc5a540358a4a 0x2f643c385cd0ba3 0x220c20685710b6e 0xd430e887f0a72) (w 0x221432980310a4a 0x20c2588881075e 0x17362cc8bda806b 0x17ac33185711106)) (q (w 0x21dc59a863d06de 0x2e2c4bb84290f66 0x2214329803107d6 0xd404184b11102) (w 0x254e3c0887b1112 0xae459ac2b31725 0x1914610c86d17b3 0x221401889530c3e)))) (q (q (q (w 0x1e0443d8889006a 0xcb41978c1e92a7 0x19ec305848c9897 0x12cc40c88771896) (w 0x19ee1ba848b0956 0x19ec3de83911815 0x10344ab85b70ade 0x140429c853d1106)) (q (w 0xebc018883910e6 0x1e1c292895310f6 0x266439f872d12ee 0x20c32987811102) (w 0x10b43584c0b910a 0x1c5c437848f0342 0x21f425784ad176a 0x15bc2ae883910e6))) (q (q (w 0x2e2a0d0c6530aae 0xddc43b81a118ee 0x13a4287837506f6 0x29fc57e8c0b10fe) (w 0x1f0c5d9873f0f52 0xebc44286531332 0x21ec04187811102 0x22144e1852512a6)) (q (w 0x16dc1c98b74885b 0x220c20689570b76 0x21cc43e856f0b32 0x148a247c5010c46) (w 0x255c1ba867b030a 0x191424785991106 0x3082247c4ad095e 0x19142f585d50472))))) (q (q (q (q (w 0x15bc5da886f0c7a 0x123c43f84e90aae 0x1e1c3968a7f15fa 0x25dc4cc87c31766) (w 0xebc27b88850ca6 0x21ec04187811102 0x123e216803112a6 0x1c3c1b985910cf1)) (q (w 0x18346468c4b183e 0x21dc43f886d0c16 0x123c30e861f0c7a 0x221425584b31032) (w 0x254c43d80830916 0x30ba247c42d0062 0x1cb439f887718f2 0xebc44286531332))) (q (q (w 0x21ec04187811102 0x187c61044ad891e 0x21ec4428645095a 0x21ba256c42d0062) (w 0x175411782db05ee 0x3740ca863d0bd6 0x29fc57e84950aba 0x26643e18bb30e7e)) (q (w 0x12b443f861d09d2 0x194c018842d091e 0x1e0444083af110a 0x1ef4617442d8106) (w 0x11ac4428653091f 0x12b604184b1085a 0x2212257c0cb10ed 0x12b625685919386)))) (q (q (q (w 0x2e5233dc4650a45 0x18e45d84781881a 0x4b440c820510e2 0x166444187bd0966) (w 0x21dc058847f0fee 0x11ac44280830ca6 0xc42568889085a 0x2e52256c87b0b22)) (q (w 0x10b423584b10f7a 0x1874041865310f6 0x164644284ad10fe 0x254e3de8bc11105) (w 0x11fc2c287f717aa 0x194c43d846b0162 0x12b443f861d0106 0x16444448635110a))) (q (q (w 0x254a4e1c031085a 0x143c1bd83770342 0xd41d784e91112 0x21ec29289c31102) (w 0x1f0c53f87a90e7e 0x11fc3fb8bb315fa 0x194c30e899910ee 0x20c23584ad10fe)) (q (w 0xd62168031110a 0x12ac43881bd1031 0x1e04272812d0242 0x21ec2c888890b0a) (w 0x1fdc05889770e8e 0x194c30e887708fe 0x20c23584ad10fe 0x6f62168031110a)))))))) (q (q (q (q (q (q (q (w 0x21c43e882290b91 0x4b42c8c12b080a 0x21ec25881a309ca 0x11fc3fb89770e8e) (w 0x10b4018846b10ee 0x13a42ab856f006a 0x18743298bb315fa 0xebc256887f110a)) (q (w 0xd604181bd1102 0x11fc3fb895310f5 0x21fc329861d10ee 0x2214041846b095a) (w 0xc401a8889085a 0xdec1bb81a08347 0x10b627483af0c3a 0x145420580110341))) (q (q (w 0x68c21683f307f2 0xebc27480351112 0x29fc57e81bd1102 0x2ecc396873f0f52) (w 0x21fc30e89990f86 0x20c329887b095a 0x118c43b4011910a 0x15201ac3a500aa)) (q (w 0xc443b847b08c6 0xe6c23440838022 0x313a0d1c0550343 0xacc1ac41bd8c0a) (w 0x16f40fd87c110e2 0x2c72216c73d0f1a 0x1e0624984ad81ba 0x10340d18429085a)))) (q (q (q (w 0x20c34285971106 0x21b429288890962 0x442cf887f0c42 0x1f1a216c8770062) (w 0x19145ec886d0c42 0x10b60418031085a 0x21dc3e3c43b0345 0x30ac310886c92a7)) (q (w 0xdac0df859f10fe 0x20c216887910ee 0x2cd20dfc01110f6 0x188443b886d08fe) (w 0xd42cf863f10fe 0xdb426840358c02 0xcbc0d18b2b086e 0x2dac33a859f0b2e))) (q (q (w 0x122c0de8c1f0b0e 0x21ec01a8b7f0c7a 0x188443b886d0c02 0x2daa01ac59f10fe) (w 0x6f62c181a39436 0x6f461a89530c79 0x6fc300803510f2 0x2eba01ac0310022)) (q (w 0x21cc43f80010a72 0x2dda0dec6851072 0x1f420dfc40d0ae2 0x2064207805b0032) (w 0x1af43a4881709ca 0x21bc60f87410e76 0x8bc123823f0922 0x170c2f185e50852))))) (q (q (q (q (w 0x1884279886d0b8a 0x2c423f81bd0a02 0xebc34280110b96 0x220c2a08635074a) (w 0x11ac2588525037e 0x16e43b80311102 0x21cc43f898b0001 0x1a1400885cb1072)) (q (w 0x140c2e887468003 0x6f620681bf09ca 0x199c28682d70ab9 0x1dcc50e83f3092a) (w 0x1d1c3a48a5113ba 0x12c41d7868509ca 0xc45f1863e885b 0x163c11085c88a07))) (q (q (w 0x277425684948a1b 0x17242b786630f66 0x1f442868c1f044e 0x1a142168405081e) (w 0xebc25881bd1106 0x21bc2318b84837b 0x140c2f58605037a 0x188443680b10022)) (q (w 0xc423f87f70002 0x13cc1d7846b0962 0x22041d780010a02 0x21dc02d84b108d6) (w 0x16e01a887b1112 0xfac2808bc10b55 0x19dc3bf8818837b 0x6f400084ab0966)))) (q (q (q (w 0x22041d7847f0fee 0x44018860108d6 0xd443d805b10ee 0xc45ec86408003) (w 0x16dc63d878680b7 0x12c41d7840d0ae2 0xa3c0668172837b 0x16c31b8bdb0bbe)) (q (w 0x14fc43f862110da 0x6f444185390a82 0x1a14018801107d6 0x124202dc5251102) (w 0x1ecc63e89dd089a 0x2cfc331850909ca 0x10342b881bd139a 0x6f625883af0d0a))) (q (q (w 0x17ac0de8c7f1105 0x2204444805b0c7a 0x6f601880110b96 0x19140de86211841) (w 0x21dc444805b0062 0x6f62b7867480b7 0x9b46258a8f183d 0x1e1c6068a68885b)) (q (w 0x15bc1f285b706e6 0x14ec21686770cea 0x2f64436862110fe 0x19041d78685081a) (w 0x180431e852516fe 0x2f1a281c0310022 0x21fc310886d0572 0x220428188830a72)))))) (q (q (q (q (q (w 0x16c30086410c7a 0x21ec00080310022 0x14e42794001806a 0x18d40df85e31106) (w 0x16e23588810a4a 0x14042fd83670a69 0x1b04279879d0ed6 0x9840e085e30d8a)) (q (w 0x198c334817f0bd6 0x1d243c68a1d0b76 0x15c40df84e50e9a 0x30aa1b3c5cb081a) (w 0xb8c184881901ee 0x37427287530d7a 0xf941ee84a08a07 0x89c2868c1e8a13))) (q (q (w 0x101420785c90fa2 0x8bc123886f0a06 0x13cc31085e910da 0x2174302859910fe) (w 0x21f402d83671106 0x220434286231072 0x2c42848b8308d6 0xd9e008843b0062)) (q (w 0x2224281c4c516d5 0x10ec058850906ce 0x21ec43b80110062 0xd9e0008879006a) (w 0x12f440c850510ed 0x21e443d80111112 0x14161b384ab0002 0x142621d85090161)))) (q (q (q (w 0x12ac2828b6b10ee 0x443c803106ce 0x15c463543678022 0x14e428c88830bc6) (w 0x14941cd8bdb1316 0x12ac444888107d6 0x3174593450588d2 0x198c3d98a51137e)) (q (w 0xdac255863d0bd6 0x15c4206843b179e 0xf841b945839112 0x170e144886c8b1f) (w 0x21fc27986210bd2 0x160c44186450b32 0x1a141b5843b0a0a 0x91c17945839102))) (q (q (w 0x442c188768ba3 0x68450d45838062 0x68643b836b0876 0xd9c2c186010c7a) (w 0x4401a800110f2 0x2e5a000c87b0062 0xebc4cc873f095a 0x1ef444185971102)) (q (w 0x443d864d0962 0x1644441403588d6 0x1ef402d84e5025a 0x192c4bb87470a5a) (w 0x142402a87f71102 0xc421d847b08fe 0x21e4235800110f6 0x318a01ac011006a))))) (q (q (q (q (w 0x90c2f3405b881a 0xd443b43678c0a 0x166410240359112 0xc4300846b10f6) (w 0x220432b8011006a 0x16aa102c0010106 0x10a45c58bd50b16 0x2c410284f30bc6)) (q (w 0x1804000887b07d6 0x195c00880350062 0x20e43b80831102 0x81605885090a05) (w 0xd4041887910ee 0x123a01ac0310022 0x21ec258864d0002 0x1e1c02d8c388107))) (q (q (w 0x149429c89771106 0x21ec32680010062 0x102c1c883f2891f 0x2e5c226809714d6) (w 0x22041d78b8b0aea 0x18f42f586630b3e 0x26643d9872d0e7e 0x172c439887d12ee)) (q (w 0xd400080310022 0x20c43d84b10c9a 0x1c2c4364083891e 0x179c247c22f0512) (w 0x12b600882910002 0x307c61e82bf1725 0x142621487808a07 0x1cfc43d84b1095a)))) (q (q (q (w 0x222432680011332 0x12b601880350c82 0x21c2296c53f190d 0x16f40fd834906b6) (w 0x220a1adc2f9081a 0x18dc333835b0a5a 0xc41f584ad0bd6 0x21dc43d84b1006a)) (q (w 0x20c4bb87b30f0e 0x2224292864d0002 0x266439f85088107 0x21ec25880010c9a) (w 0x29ac04c870a86b7 0x14c1ce4099889a 0x124c06e81151906 0xdb41c784cf0132))) (q (q (w 0x2f64436835b00aa 0x15c42bc88191102 0x21cc43e87bd173e 0x266439f848b0b96) (w 0x191414886050c06 0x17ac33382f90cc6 0x4401a80830c7a 0x21ec258803110ee)) (q (w 0x222432689770f66 0xe4453540538002 0x15627283f3089a 0x17243e8818916d1) (w 0x25c02a8405081e 0xebc5c58575172e 0x14c44185971102 0x17ac30286630ade))))))) (q (q (q (q (q (w 0x1cfc041863d0c8a 0x26643a387b30e5a 0x172c439887d12ee 0xd400080310022) (w 0x21ec44484b10c9a 0xdac3e3850480a7 0x173c1b540558876 0xd402988790107)) (q (w 0x123c2f440998022 0x15c4441859909e6 0xa4433180991102 0x15431e86450bd6) (w 0xd443d80310876 0x4402988791112 0x21dc00089770f66 0x12ac1b5887680ab))) (q (q (w 0xd4029887900aa 0x15c04540558022 0x21e404188768133 0x154444864b1102) (w 0x14e008803500a6 0x1e1c2db842d0379 0x19d419084d080ab 0x140a041c60116d6)) (q (w 0xdb41b780830b0e 0x2204437859f1656 0x21ec43c86570cb6 0x16b4300864116fe) (w 0x103402a89770342 0x19045bf800110f6 0xd4300863d0a4a 0x601880530022)))) (q (q (q (w 0x10b40d0c58d0ce9 0x9b43d341bd8a06 0xdcc2c58b6a86b7 0x123e21c8a1b06d7) (w 0x21ec00081bd1105 0x14c300864116fe 0x60188011006a 0x2f92008c31306a5)) (q (w 0x1b2c3564031848e 0x2af43fb403589da 0x6f603b811a80a7 0x1212256c18d0a8d) (w 0x2eac1ce44858242 0x11fc3fb8505963a 0xe41da450990ee 0x198c2ac85f30073))) (q (q (w 0x14b609587f6876b 0x2612284c50910f5 0x169443f457588a6 0x28ca2c1c8850c3a) (w 0xd5432082f90bd6 0x1ecc3fb8871058a 0x194c4bb85050f82 0x2caa2c8c889110a)) (q (w 0x2a722e7c36f0c16 0x143c29285050f82 0x13a42e7848d06ea 0x16942cd888110fe) (w 0x21d43e187a90b42 0x2214329848b0002 0x30c45fc45918b22 0x14242c185908be7))))) (q (q (w 0x160e000887510f6 0x29ba2c8c5250be5 0xeda039c07300de 0x17fa2f9ca350e3e) (w 0x96e2e985d904b6 0x19d231bc60b06e5 0x140c21686c18b0e 0x140e2c18876885b)) (q (w 0xdca2c1c0011835 0x8ec358471f98ce 0x1c742ec886d005e 0xdf421480bf073a) (w 0xdd41c8801508d2 0x20e4439850f0a22 0x1fdc2c8839190ee 0x242c4e5090a)))))))
set_option maxRecDepth 65536 in
private def delta0 : List (Nat × Nat) := [(0,6420043450085575999534),(3,98967590600839),(5,98967590600843),(6,98967590600851),(7,657604719695413264),(8,869297544769175725),(11,15827621688108371738631),(12,62871522110316104501043340),(14,109412682498185),(24,73450729886136926427529384),(26,282282369181081190045405478946),(28,2028463814962558657141726528421931),(41,783709907710648366),(42,4594297917197838904951905860474425898586210350),(45,911162559152462534475478999119),(57,7637735753124997619758),(65,626472924476854018960980017339),(76,6494033123002691993736),(77,15384953880132746117139),(78,66498705311953524133896332),(88,136903762043084),(90,846779545692643467),(121,990912328638898323),(134,8523265060698026549423),(156,91819019944070),(157,94018043199622),(158,98416089710726),(159,124804368777350),(162,14905419600110310195234),(163,92918531571846),(164,95117554827398),(165,99515601338502),(169,194621209362531),(178,8929215044004330766538),(185,1035923583082487942),(186,1035927981128999046),(208,1139544862318100653),(209,9335174031210750632136),(218,837765199746654346),(219,1053937981860438154),(220,1053944578930204810),(222,13892796561),(223,2535581007247940333295042699133007),(258,9335174031209609765079),(261,837765199746654363),(262,2329632686237818421138839405581404890183520599456237453346),(294,837769598330101906),(295,1089973376620331187),(296,1089971177462849682),(297,1089973376486105234),(299,8080457596048606240814),(300,8670753407506689368110),(301,61816606602597945616106508825641254994),(303,96718677800186443045756969),(336,1058452027854921882),(390,7626502960197445134178155145658417),(429,76471531802160004332847150),(435,1121529911972421813),(436,1053958323832209555),(437,76473745663681218024734920),(446,1468216364308684806),(447,827042477460491789297842208840),(451,1040450275608510671),(456,276899573683818871169945300161104063376369248486670382),(462,118209178058798),(469,2028466290842674116885172300431366),(470,1139539913106481325),(472,1139544860908822701),(473,1139547609687875765),(474,156341112216871518005570838572169846011952124504457121622523445314),(475,12175328513094859710474),(476,6775141880085588885621298107613254),(480,11677384750),(489,9298276039463033086162),(491,13318999609771288756258),(515,9335043388879076179997),(516,111225898334040836526432333),(531,131955691233424),(534,5132066197616582536104177335803950),(535,1522279352254496851),(536,851282595832750218),(537,1522279351851835410),(572,119311441690777),(574,73148646126798443791212718),(578,10215791195680295770085012085666049636798836781775528189511028455936475182),(582,8929206035155875692742),(583,76473745663681217957617864),(593,990912326222979118),(598,1080992019110232241),(599,12282347566),(604,1974499),(607,134156728017106),(609,121510733349021),(617,138553297944732),(618,783709904556113949),(624,120960977617053),(629,194620672491619),(630,194621209395299),(631,117657341517870),(633,15705358563),(634,16242229475),(635,16242262243),(641,5050919206881276002724104106393646),(642,968369583906209817),(644,136903761707054),(646,8892375593004521857169),(662,783709904556113937),(665,626455997522865317621947047982),(666,13282196222757367775272),(667,13282196226605859799080),(679,70729097265498520244568235),(681,111225898334040836526440525),(691,837765192430837806),(693,136903761952921),(698,8670960626972598378703),(699,132504104698001),(702,2515288693821595292415957181939761),(703,13429788193594314162220),(705,8523179458764028231726),(708,13614273654228081426494),(711,121510263660744),(714,1135037413930541228),(737,833264349031612462),(742,8892303539259110441160),(743,9335174029561080512725),(744,1094478076094898330),(761,2150183031385254387290908018622474),(762,76473229078274415552733371),(765,13724918087124272185396),(766,13724936101522781667380),(767,13724936103172250435636),(778,9298276039463033012434),(795,1139547611365736648),(829,8560329705974532858022),(840,15643415502336132104254),(851,14351864145614343323654),(852,14698127502),(853,14499438098204019736582),(854,14315123789751604543522),(855,14942159955973048975366),(857,15089887040847405711394),(858,20771479611374824904953459660200058906),(859,84566413636782950168437733493705422304724828375072778),(860,2454451368833296749082463522988049),(861,2842939),(862,3547451),(863,136355885326525),(864,1139544861915447469),(865,14647165183078376472610),(866,14794739135668052885538),(867,14499591248083033849922),(868,15938563407515484930110),(869,3187043),(870,8929206035155875668169),(871,11745312907),(872,3219811),(873,8929070911221921120426),(874,8966198589848968142992),(877,11179303436498420613182),(879,3547439),(880,3350833),(881,7084382990303103352984),(883,9150454358654328406168),(886,3547447),(888,14698537099),(889,12885680192),(892,3416379),(893,108203214751035348977377327),(894,1040450275608510665),(896,80273610948675),(900,3547457),(901,316949526648410570413050355762),(902,2028448957264014187361744988487686),(903,8929264583050610270409),(904,3285347),(905,3285353),(906,14942313105852063088706),(907,15052993570294320398402),(909,8966104026352293486731),(911,76473745650166570851860680),(914,3023183),(917,3481935),(918,3514703),(920,599233709292125307270466224332),(922,3318099),(923,136902151110809),(924,21270183513565901537836806884918157372),(925,3416411),(927,3514715),(929,134156727894099),(930,80273610948709),(935,1139544861982810325),(936,1035908187906162790),(938,1089951383434608754),(939,1080944184179867760),(940,702641815480746012),(943,3383655),(945,1094477526137757862),(946,326709291078435961818335370421149209444398),(950,1116972981198831736),(951,13318999627365622546498),(953,3383659),(954,2973999),(956,14698004619),(962,1053922586415644778),(965,133602609111139),(966,3481969),(967,3481963),(970,3039535),(971,3039595),(977,11806479192865622130736),(980,3449191),(983,11437526296992653131814),(984,9334921798841869369497),(986,7627097173532032990508998829146153),(987,869298644213702831),(990,21270122678718304475098231927588118590),(991,2596448046424401987506737892491312),(992,95664021708846),(993,15495841549746455691326),(994,94905289007684416478355482),(996,34155733486843123370377230),(999,9187316319954550644782),(1018,684627416971264024),(1035,777464128104497185438401183773),(1053,132504104665233),(1054,819735406127603766),(1056,58337533818464525743546426),(1058,34760122461037761619378202),(1060,968369581624614958),(1062,927821796849270862),(1064,117659825176744),(1066,981864992377716826),(1067,7121253952752112631854),(1068,102266997989522),(1072,9003105606939157643476),(1073,810746350761476242),(1074,9187582058722120663216),(1076,1053937981860438171),(1077,1135006073687965820),(1191,1094495120471548102),(1192,783705507583754289),(1194,864786795631353905),(1195,12322934001327489499206),(1196,1612353544764842051),(1197,1612353544764842019),(1198,14832836817),(1199,783712100156645393),(1200,2548015),(1201,2941231),(1202,1117019159009239136),(1203,1117019161626460249),(1204,1117024659184681049),(1205,3449209),(1206,1089975025887764626),(1207,119856566493279),(1208,3383599),(1209,100067235602495),(1210,13872496542763753201752),(1211,15237587132714521968702),(1212,2676407957032418141659161973520733581758398510),(1213,2596450523211359444465491267534904),(1214,3383611),(1215,3481959),(1216,326709291078435961818335451485943710072878),(1217,2596450523211285643983345752408126),(1219,117657945514049),(1220,1053925882802741313),(1222,13208413754460270772294),(1223,1053921484756230209),(1224,116562259992721),(1225,91277699689437103546294314),(1226,139104060383445),(1227,3023151),(1228,15790989454925808517182),(1229,128657491705979),(1230,102266795728959),(1231,136354878636151),(1232,14631485535),(1233,136353804632183),(1234,136354878374007),(1235,91277847263391892245962766),(1236,1261583),(1237,1094477525801844870),(1238,1053946228331864202),(1239,8633918497494601515146),(1240,1135043461982617785),(1241,14020088512500382261301),(1242,309521583996834513706558095408),(1243,837771247731761298),(1244,139104596893867),(1245,9335043399328464060556),(1246,1139547611231568050),(1248,1121530463808848073),(1250,1253430),(1251,13892968602),(1252,117657543196806),(1253,6715272446999947296814),(1255,3514721),(1256,12359895057215831916606),(1257,132504104665257),(1258,2744623),(1259,3449143),(1260,15532689968908091187238),(1261,97021019953573891794501692),(1262,3383643),(1263,1135026965348048954),(1264,105565599572026),(1265,138547122929729),(1266,119859653386330),(1267,3121499),(1268,1134987379708313724),(1269,864771402066083904),(1270,80273610948704),(1271,837749804301860922),(1272,837755852756664378),(1273,9298028310144627409052),(1274,20771479616325677961960456857401491490),(1275,130305081442477),(1276,139102986444973),(1277,3481903),(1278,11843088944889862602766),(1279,657604169670852686),(1280,963850594203779167),(1281,11843386223151964471358),(1282,21270183535852147492021422507839438896),(1283,963855541401804879),(1284,3383607),(1285,84122438549638),(1286,1117005969500332110),(1287,819735405792378934),(1288,968374536875917336),(1289,2596450522303779392819309930921998),(1290,106115489980589),(1291,139101174358189),(1292,1117010368218447929),(1293,139103053766856),(1294,3416445),(1295,1121530462063755417),(1296,783692862126235694),(1297,1116998272918749241),(1298,7896075762191498166318),(1299,58337644485418162743328814),(1300,13892796555),(1301,7121294495598213537916),(1302,8486340029205837258813),(1303,9298028306845622304814),(1304,7121294494496553648182),(1305,114852675792886374056296508),(1306,14315123807345938333762),(1307,11474154063415671570446),(1308,1117012019029639368),(1309,58035154645469445224915002),(1310,1139547611231617208),(1311,139101174456504),(1312,102814740168794),(1313,864786790262235191),(1314,7084391997500747202623),(1315,1116998272918937664),(1316,136351656632416),(1317,13624361099),(1318,302093035111186450099126714394),(1319,1139547611231699122),(1320,3383631),(1321,896305464665092210984210620443),(1322,136352327803005),(1323,1139547611231748312),(1324,136352327802993),(1325,16644055165),(1326,16644964481),(1327,16644571265),(1328,136351656714294),(1329,132504104698029),(1330,139104395731117),(1331,108203325499062034197168166),(1332,133605831188693),(1334,95666169651246),(1335,783706608773414958),(1336,1053905541636317280),(1337,136354877939814),(1338,133055269232743),(1339,869297544702107818),(1340,1135026963334561885),(1341,133605831123122),(1342,1116994424628682904),(1343,3449203),(1344,11476877451),(1345,767558491468922935149192429615),(1346,8486484158686758821927),(1347,3121515),(1348,103366642786347),(1349,9298010295746184970396),(1350,124524082331790107717861432),(1352,102816753819802),(1353,2332742052302514354012721793777678),(1354,11474154062865580212238),(1355,14631419999),(1356,106115221594291),(1357,2028404384168011861222355525255174),(1359,842258352066740240),(1360,932325396811874382),(1361,3416435),(1362,91277847263391892178780174),(1363,3039591),(1364,117657945514001),(1365,3121521),(1366,916113412504594915006008148018),(1367,11621980225281599094822),(1368,986373539807412320),(1369,85222016933946),(1370,2580783),(1371,1116976274834137143),(1372,623980117333645621126086623388),(1373,9150422825756194070571),(1374,783705506509602841),(1375,1139544311555596466),(1376,927847086824366158),(1377,133054732320863),(1378,113261912252470),(1379,120960977617083),(1380,94904920018759747295854618),(1381,91277699689437103479144462),(1382,7600923318221502128187),(1383,3121467),(1384,2941239),(1385,6272586602632224104499),(1386,14698496147),(1387,111225898279992692725637137),(1388,94907650258481495784439850),(1389,73146911988722182323912850),(1390,9187577545777181294729),(1391,916112505662629218849355423799),(1392,1400971),(1393,1139531116342493384),(1394,14362984543),(1395,91277699838055891182370830),(1396,2332742054721694172326636405776398),(1397,8154447284909110681770),(1398,9335047917225635340487),(1399,2474721399035485505931348510326810),(1400,11621998264422006079530),(1401,329424238063112486648322861462369161568282),(1402,139104060407989),(1403,8929066404872709161106),(1404,777463221151747451945881100314),(1405,109412288167125514036142127),(1406,3416427),(1407,2974007),(1408,927821796849270879),(1409,869298094457880745),(1410,139102986403949),(1411,2474746160557867147875230319001674),(1412,130870721258093759498174506),(1413,13613976375965979590670),(1414,117657408643097),(1415,126458467762271),(1416,1139545411738575036),(1417,126457662455903),(1418,2596450522303779527950940601040922),(1419,9298086821201158496334),(1420,113809252540462),(1421,1139544860908855483),(1423,1080943079768596527),(1424,940873120095352196768440483900),(1425,76171477315281166437613746),(1426,9150449786876590481433),(1427,1094495120404332698),(1428,111225898334040836727767088),(1429,9187577558973267247304),(1430,9150449853405299318936),(1431,1090000867967975594),(1432,1121515066820534441),(1433,121510196510920),(1435,1094495120403939467),(1436,3023159),(1437,13245293703768106786854),(1438,136904768684149),(1440,15680281961188467228714),(1441,12953518129),(1442,995414279334830278),(1443,12953493680),(1444,1080970025589129360),(1445,13356005721448725102666),(1446,515043508832489561450664263814),(1447,515043509754826765136007618694),(1448,869296994879168658),(1449,1859759),(1450,16616688732438838669006218255830958086),(1451,10335953035),(1452,136905573081145),(1453,1204366),(1454,1094477526070542490),(1455,129206441525326),(1456,869297544030929050),(1457,12953518253),(1458,15772336230),(1459,14362165350),(1461,1139547611231781084),(1462,981902376980406299),(1463,128656685744223),(1464,2596450522303779392825907806093338),(1465,138551351058529),(1468,1139539913039519898),(1469,1163291),(1470,1121530462063894697),(1471,136905573990569),(1472,129662016957052695708631120),(1473,120410617782426),(1474,1094498968359362743),(1475,2596457951153937287611640585895992),(1476,869297544366366874),(1477,21270122678716490975679337792155541566),(1478,37783285731457754301284414),(1479,8634067138824709456076),(1480,120409141239986),(1483,12765709902292852490266),(1484,262466865186225991416331452422),(1485,111225898316026438285271081),(1486,1099011914909311159),(1488,111225898279994892151955529),(1489,12550643854),(1490,133604756594739),(1491,869295345343209638),(1492,111225898279994892219064399),(1494,8966176068551893532811),(1496,139101174431901),(1497,15348267597156779278398),(1499,106115422945437),(1500,8966176068551625236614),(1501,14056995511997110665278),(1502,2596457951153826611658494940250174),(1503,124524082349806706056069180),(1505,1121529913046130869),(1506,9335110968169972957372),(1507,9335137964474942365742),(1508,2596450522303779392825357446234138),(1509,1139544862318362829),(1510,2596450523211359345368705064648729),(1511,118761685926023),(1512,12952477745),(1513,128106058088617),(1515,15975411826677053276198),(1517,8486475169637500305608),(1518,106115422896285),(1519,1121523865061089449),(1520,111225898279994891749154864),(1522,8486331036855090659496),(1523,128106058154153),(1524,1049444828667314345),(1525,102816283967515),(1526,981897982156300443),(1527,1121530462130938039),(1528,7121285487298574753916),(1529,221199),(1530,1040456322989613266),(1531,2676407957032418141659161973538749080584831022),(1533,76473561182727483963441356),(1534,103366643826845),(1535,115154685747236362636574746),(1536,2596457951153457577688481755783197),(1537,120956816359563),(1538,106114684657821),(1539,12802616914984861155390),(1540,134156726853715),(1543,119861130461395),(1544,133597307232307),(1545,282281160218219458583758716934),(1546,1053937981860438159),(1547,8633945524040436662426),(1548,111528129788949442427977788),(1549,127005270589486),(1550,13466573562360965169186),(1551,810743601982406702),(1553,134156727500883),(1554,134156726722611),(1555,1139544311555612853),(1556,1139540462862344379),(1558,828762948696940713),(1560,1121523865061171353),(1561,12952510513),(1563,124524082349806706055938108),(1565,12953550905),(1566,9187347845151943131182),(1567,7121289991997713752188),(1568,783712657227595822),(1569,1139544860908806301),(1570,106115489988665),(1571,7121294487350735511691),(1572,2271889873848535090615370251567138),(1574,76473745564589931393040430),(1576,2596450522304591288276824347000894),(1577,15637946537),(1578,8356830640249743242673235310608464),(1579,8855306451275415355536),(1580,12953518141),(1581,940892767316663763386097369196),(1583,132504104689837),(1584,2596450522304480576290483232964670),(1586,9335151511563212128460),(1588,1139547610761887957),(1590,911199132515880857915724791856),(1591,106115490046105),(1592,58337496875434034651668526),(1593,1135041812513849533),(1594,7121276474052006060078),(1597,562182363670296690680491524056165521154122),(1600,1139539913106366621),(1605,139103053611165),(1607,1116988371609788462),(1610,940873120095352201166554103893),(1612,1139544311555875029)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready0 : fits4 (runProg 6 (evenMask 217) (s2242575,get4 s2242575 0) prog0).1 delta0 = true := by rfl
set_option maxRecDepth 65536 in
private def bank0 : Store4 := carry4 6 s2242575 delta0
set_option maxRecDepth 65536 in
private def prog1 : Prog := (q (q (q (q (q (q (q (q (q (w 0x21f45fb85710769 0x25dc3d9800110e6 0x22043288bb315fa 0xf141ce43b59106) (w 0x11a421e80730806 0x443a850f06ea 0x95c3e187a910ee 0x11a457684a0873b)) (q (w 0x17ac1d485d30852 0x14942d8863d0aae 0x1f441da8889073a 0x220c2098415082e) (w 0x2bf424284050b36 0x2ecc3a387a914fe 0x194427489770f86 0x21d443b85a11102))) (q (q (w 0x221443c82570002 0x286c634837284af 0x160c12b887e873b 0x95e284887b0a06) (w 0x129a1dac27505e5 0x168443a43c58986 0x116c2ba44858002 0x14262f68a328a07)) (q (w 0x1b1c00a871906f9 0x105420985ef0a22 0x220c3b289810a4e 0x21fc000887310fa) (w 0x166c30b87c30f52 0x13a4000887509ca 0x185c43f89770e8e 0xe4200ac651110e)))) (q (q (q (w 0x13a400088830a4e 0x21fc3e18a7f0f52 0x11ac44286510c2e 0x542cd84750fee) (w 0x2214443800110ea 0x21ec24285831102 0xc9460f401584ae 0xd5410e853284af)) (q (w 0xa443e8837d86b2 0x13943198871082e 0x95e19482568723 0x2062299c36f09a1) (w 0x31d41be4575824a 0x1c543cf85fa86fb 0x6343028c1e8b23 0x30c43208355039a))) (q (q (w 0x21c423f82c506b2 0x21dc28287c10fee 0x141450845ef910e 0x542f7887a8d63) (w 0x19045bf842c8bdf 0x12645fd8b6a885b 0x842363c6010776 0xd1c2dc81c102fa)) (q (w 0x1b8444089790ae2 0x104c20a87170b42 0x1e942728633082e 0x25dc2fb87470f0e) (w 0x21cc43e864d1302 0x149c30c800110ea 0x2602108c88310fe 0x13cc32585e30bd6))))) (q (q (q (q (w 0x21e421d85a11102 0x222400088750422 0x160c43d80150bde 0x1e941c8421190ee) (w 0x195c4bb87c10e8e 0x443a85a11102 0x220c43f85270c32 0xd5c10e8bf08723)) (q (w 0x21c43e8831706aa 0x14143e084170fee 0x1eb443789cf09ca 0x17ac4c089750cb2) (w 0x168444084f30bc6 0x21d41c888790876 0x21fc32e88830002 0x17bc108858310ee))) (q (q (w 0xa02108c01510f6 0x11442c843918522 0x180c2f1459184c2 0x164433145ef886e) (w 0x1ac443b45918cd2 0x180e43f862110da 0x1e7429581c10d89 0x104c2fd85b70b76)) (q (w 0x198c2c8845104c2 0x25e43c387b31742 0x2204325857112ee 0x160c43f8603090a) (w 0x20e4439887d1112 0x220c00a85cb10f6 0x10b443d44518422 0x11ac00a84510c02)))) (q (q (q (w 0x1792216c8870422 0x21fc27986210b86 0x114430086410b06 0x221c108846b002a) (w 0x124443c4485885a 0x1cc20183a90d8e 0x15439f84170fa2 0x443a89771332)) (q (w 0x15621486011106 0x21bc1ad8aeb0ced 0x15432b865910f2 0x2ac1328c1f1372) (w 0xe6c1d085e30bca 0x12142c18b2b09e6 0x2dfc292842d1102 0x114430086410c7a))) (q (q (w 0x11ac00a887b110e 0x21ec1088a210422 0x156133824c802b 0xbda039c27506a9) (w 0x166c00a42118496 0x2cca00ac00110ea 0x874638435b87b6 0x114629d863c885b)) (q (w 0x1e342ac8ba10071 0x2ecc3488bf715fa 0x21cc43e861d09d2 0x220c2b886490002) (w 0x110407940399102 0x11062f585d681e7 0x18ba242c3710b25 0xe443f426184c2)))))) (q (q (q (q (q (w 0x22142d085a50b36 0x12dc258800110ea 0x21ec00a88890976 0x3cc58c86a88073) (w 0x12f443c88190072 0x443a88890962 0xe643d80150956 0x8b2216c42d0fed)) (q (w 0xcac1aa83570582 0x4bc3fb887113f2 0xdf22c1c7d10256 0x141443887f713f2) (w 0x20642c188770f82 0x12ac01c859b080e 0x443a887b002a 0x5621f84688003))) (q (q (w 0xb9201cc9ab05e5 0x1834320437d8d76 0x19dc2c58636880f 0x14fc2a082570cf2) (w 0x19d422f83728a0b 0x1504282825707c2 0xd4a1d0c3a10b8e 0x219433a45838cda)) (q (w 0x15042df85c504ae 0x307c306863e8b87 0x171e10f8225187a 0x163461e85830c7d) (w 0x257431e45838b8e 0x18e41ac45fb8ce6 0x1a7444386a510e2 0xdcc36688768c07)))) (q (q (q (w 0xb0c12b867907c2 0x180430586030c8a 0x171c2c185c90bf6 0x221c44188890b86) (w 0x1a74350869710e2 0x19da301c87b0d4a 0x182433a46378c12 0x1b1e396877a8d63)) (q (w 0x2366c6bd05c9 0x160c2e446038c06 0x171e28285838b8e 0x1a744438483178d) (w 0x1a8444186971112 0x1a9443885c71436 0x1a84441869d110e 0x2e3a370c6971112))) (q (q (w 0x162c2c0837308a6 0x59423184a08e3b 0xe744ca8b6b07b2 0x1b841cf895d0e3a) (w 0x1a5c44388831112 0x180c000869d0d42 0x1a5c43d46e190f6 0x220c62685c68e3b)) (q (w 0x222435286a110e2 0x180c000871d10f6 0x117461e863e8b8f 0x14141ce83730b1a) (w 0x21c444188890832 0x21ec35286a10d2e 0x42e3839f12ba 0x221a20cc6e10c06))))) (q (q (q (q (w 0x420c850594da 0x22242e185828833 0x1a5c43888871106 0x21ec352869d0d42) (w 0x1c7444445838002 0xb0c32245c38002 0x95e33c82570b8f 0x95c2c68c3d0c89)) (q (w 0x13242ba42578742 0x95c50d84210fa2 0x170c20c86a510e2 0x1a8444185830c06) (w 0x4282887b0002 0x95e13883548003 0xa3a1d0c1d10ce9 0x21bc19e886d0a3a))) (q (q (w 0x151c60f831104ce 0xd641aa818d039a 0x1416000863b074a 0x14141d28c530a95) (w 0x152e22e86128a0b 0x9d431f45758c7e 0xa3c06082528b07 0x180e42488768b87)) (q (w 0x206418a861390de 0x307c11187d1024a 0xd542c18359039a 0x1416282887b0002) (w 0x1fdc1ab821d1579 0x1f3c61e82c50626 0x21ec00085050dc3 0x1c7605c886c8a0b)))) (q (q (q (w 0x12f443c84a31031 0x1394251c4ab0962 0x149c2de8791139e 0x167c43a887f081a) (w 0x7ec23586830b42 0x14b23b2c00106b2 0x88c43687d10172 0xc8c4378c1f067a)) (q (w 0x14b60e68001062a 0x149c2068c1b10fd 0x1ee43c685b90b76 0x14b440c84bd0cd2) (w 0x7ec3b288810ae2 0x4344868306b2 0x221c43d835505f2 0x2f74437452d9106))) (q (q (w 0xaa4132886d067a 0x12ac06c81168ecb 0x105c09584e50fee 0x307c10e81cf0fa2) (w 0x11ac34180d98eca 0x1d9600083570312 0x1d2c4b582590c65 0x434686830eca)) (q (w 0x306a12cc29108d6 0x1d343c685bb081a 0x26d443f85710d06 0x96444080d90ecb) (w 0x7ec148846b0d06 0x36600083570312 0x35609080d50fed 0x494090842d0fa1))))))) (q (q (q (q (q (q (w 0xd5c0c480d91032 0xcf4157886c81b3 0xc54193886f183e 0x35440c425984da) (w 0x35600080d904b2 0x36633485b30c65 0x141444380d50a59 0x35643d88891106)) (q (w 0x10b62fc85f713e9 0xa74282c71d0fed 0x18cc20a89f5054a 0x21cc43e85bd0b72) (w 0x5f434686831072 0x1a3434185310c66 0x105429785bc82fb 0x5f421642a58d06))) (q (q (w 0x221c2fc85f7054a 0x199c33485eb0c82 0x1d2c3c68a1d12d6 0x21cc43e874d0e92) (w 0x7ec34486831072 0x41aa82f906b2 0xcf4090850482fb 0xc44191886f1032)) (q (w 0x105c3e88223183e 0x734341817d09ca 0x5f6000835506b2 0x190413a8b31183d) (w 0x323c1aa8359039a 0x5f644184a302fa 0x2222152c0e30925 0x35606a887b02fa)))) (q (q (q (w 0x30f4162821d00a5 0x167c3b2888080a7 0x25ac319852710fe 0x434686830e96) (w 0xcf4620881882fb 0xaa43fb886d0242 0x87408d8c1f0576 0x105c43a87d100ee)) (q (w 0x221c0be84e5081a 0xd5c0fd818900a6 0x14e14880010d06 0x14163e783131879) (w 0x5f450e896b01b1 0x1a2434187490e96 0x24206cc0010d1a 0xb0403b8c1f03a6))) (q (q (w 0x10343e887f710ea 0x13940928121080a 0x2064282888701b2 0xbe41a7826d04b2) (w 0xa44000868300a6 0x323a029c8830946 0x35400080530dc2 0x4e2029c87b1112)) (q (w 0x226a06ac021014a 0x3a450740d98cae 0x96605d87f882fb 0x962251c1251035) (w 0x966450889308ea 0x27d2282ca030f45 0x5f2296c52f0a62 0x6cc17b417d81d6))))) (q (q (q (q (w 0x1b86327888a8b67 0x1ab23b2c64b1641 0x283a100c1fd0402 0x1c3b5c00d0016) (w 0x178a3c0c2c10eff 0x1fe222ec45d08a6 0x99c33b47a78256 0x1f062298c0e8f5b)) (q (w 0x1f1e07f80fb141d 0x1daa3e7c2c106b1 0xd523b5c3270646 0x301241cc3230576) (w 0x92c1794849843a 0x2196191835490bb 0x234048818b0039 0xc9c191877e803b))) (q (q (w 0x64c1d380188317 0x18142f248718126 0x18a4331487d8486 0xbc407f81b690ff) (w 0x220e08e87d29103 0x1dfa442cc091695 0xbc2443c3130622 0x1724a9c2f5014e)) (q (w 0x25e6088811303a6 0x201a3c0c2bb0f01 0x260614c8a2308fe 0x1d924c2c2f905c9) (w 0x262e18487c5159e 0x174a4dcc2390ba9 0x9ac12849bf954e 0x1b0e36187209387)))) (q (q (q (w 0x11a2390c56f0b75 0x7c09e49cd81aa 0x2b4428a4a038146 0x6745854a11850a) (w 0xf642124a219652 0x28ce0618b009447 0x1e403e808109de 0x32458044ef83b6)) (q (w 0x2a5c57280c30202 0x13be2778a6b8236 0x2684536c0c913d9 0x46c0818ab301fe) (w 0x28c09e4a8f915e 0x129c22a858e953b 0x30c480458f8952 0x178c135824c954f))) (q (q (w 0x10ec2f44ab38bd2 0x178c13585e8957b 0x9342f44acf8876 0x13ba568c43b159e) (w 0x30c42a44ef8b52 0x169454b4aed8192 0x2c7609688049617 0x2c8648889a10176)) (q (w 0x2bb2599c0cb1341 0x2cd64d08a9700f6 0x2b9c0ce85a1122d 0xa1437489fb115a) (w 0x57c347868b0522 0x77c4c28356967f 0x2616343868f03f6 0x245c5b4c19d03c5)))))) (q (q (q (q (q (w 0x2cfc34785a1130a 0x1ba437289fb0df2 0x1a2c3478291050a 0x46c06e887902be) (w 0x2ad41724b3f915a 0x245c5bac19d03c6 0xd540fd82f90b42 0x29044568b3f06b2)) (q (w 0x2cd408d80c901ba 0x22540af8b210de6 0x21e45858b0f1666 0x2a5c27786870d1e) (w 0x2dd44924b219342 0xd540fd82f90b42 0x2a5c343868f06b2 0x136454784ef10f6))) (q (q (w 0x2cd608d80dd1642 0x6740f1898515cd 0x27ec37c85a1124a 0xa4414286e90dca) (w 0x46c54780dd166a 0x1a3c06480c313fe 0x2a5c1f589a10d16 0x2c8426c887b02be)) (q (w 0x674492498589de 0x2ccc4c28896952f 0x2c8426c8b0b161e 0x3ac08f8828930b) (w 0x32405d89ed100e 0x13644d0896f0236 0x30c4c286f31642 0x260444b496f9342)))) (q (q (q (w 0x261608f88069303 0x2ac24d0c1290fc1 0x2a8408d4ab18202 0x2ac2550c3eb0182) (w 0x2a864b78aa1018e 0x201a54bca97115d 0x1fc4ff80b30252 0x2c2e03b87e107d6)) (q (w 0x46a587c4e70ab9 0x2dc4c24b0b9616 0x25bc0778ab11052 0x1b44d049859616) (w 0x2ec06188071602 0x26145728a6b0192 0xbdc1888250930b 0x167c4914b0b85ea))) (q (q (w 0x1a3c4b881e702be 0x1c82590c4ef10f6 0x13d4493856d0822 0x1e1c340859f0b2e) (w 0x2c9c47786819642 0x2ad41704b2195ca 0x2dbc0ce81e5156b 0x21ec343868f1642)) (q (w 0x2c9c5618ad309de 0x2c4a590c2f915ca 0x16641488b6f15d2 0x254449383590b2e) (w 0x184277887b03f6 0x22bc561806d158a 0x10c0228b271616 0x30c53580c91602))))) (q (q (q (q (w 0x26144638ae50196 0x30ec1414ae992de 0x79436c89d71667 0x1a2c3478b6f033a) (w 0x2b0c56984ef10f6 0x2c2c4578ae91642 0x10c03687e1164e 0x3240618b01008a)) (q (w 0x18457280cb158a 0x25bc4c288c714d6 0x1844778ae90d02 0x2c9c562806d0fc2) (w 0x3245808043008a 0x2b9406580c314d6 0x1a06535811912de 0x293c4964a6b8b42))) (q (q (w 0x1ae435a81651256 0x21ec3f08951084e 0x24aa213c92709de 0x24a45958845053e) (w 0xdcc53d845308ae 0x126c213841d0836 0x13bc43d819d01ba 0x2abc56444279246)) (q (w 0x109c2f489290472 0x2d4449184f302be 0x1a3c201859b0b4a 0x1a0455088970d16) (w 0x20a407e810301ba 0x21ec547819d0d52 0x8c535892509de 0x2ac405b88070192)))) (q (q (q (w 0x2614463896f0236 0x17a45798928884f 0x16945a8892309e6 0x2a8444b84ef10f6) (w 0x37453589250d02 0x127c1d480fd0206 0x2614463811b084e 0x2a9c4f6442792de)) (q (w 0x109c03f807b0d6b 0x2a4c4f744278d02 0x315c60b815f0522 0x4f43aa87850ea2) (w 0x16842cd85a5028e 0x18403d8b1900ee 0x25841434681803e 0x1a3c0af8ae70d73))) (q (q (w 0x2b641aa48458d16 0x1adc36b82910df2 0x23dc104841703ca 0x6744228b130b32) (w 0x235c47886870d1e 0x136c27788751096 0x28dc1434687884e 0x23dc589820902be)) (q (w 0x1a1c5b785970b3e 0x1f6c58588a90472 0x2b0c017806d0086 0x20f43408875109a) (w 0x2945008b270196 0x13bc345868f0952 0x25bc030842709b6 0x28cc47544ef803e)))))))) (q (q (q (q (q (q (q (w 0x7c2778401008a 0x13be08c842709b6 0x1ec213812f001d 0x100456a807f00ee) (w 0x1a0627786f312de 0x2ec343c12d1001 0x23ac27786f30d17 0x13be21384db0d02)) (q (w 0x3a340c12b0fb5 0x30c3fa46b78256 0x48421346f39006 0x20f43548824907b) (w 0x13bc4b780b71006 0x13bc4b787791392 0x21160908758907b 0x1de405d86f30d52))) (q (q (w 0x132408a49618192 0x28061c18372930b 0x109c4b789611079 0x3f408d442789de) (w 0x109e4b784ef084e 0x5660b081591535 0x19dc33a83e509a1 0x13be25e898a82c3)) (q (w 0x16e241ec2090fa9 0x190429285eb1832 0x1b7c0f149618c8a 0x28ce11c828092df) (w 0x28de1b184f91535 0xa02535c4e915e1 0x31ca547c7031412 0x10c4d64a938cde)))) (q (q (q (w 0xf942b649ad85e6 0x129a54dc3bd094e 0x2722550c0ef0992 0x25d2553c0c70182) (w 0x31c54e49758bd6 0x57c4914aaf851e 0x5340c18ab89587 0xa3c0638173029e)) (q (w 0x8c418182e09573 0x2dc42a4ac5867a 0x15c43324ac98166 0x2b563008b9c95a7) (w 0x99c2b682e90499 0x1614339867507b6 0x1264174856c95b3 0x2baa174c6730cea))) (q (q (w 0xbac2534ae58ce2 0x158c572867715cf 0x18fc4db82e90ac2 0xdcc05883a510c2) (w 0x17942f180ab15b2 0x19d2174c45d0c02 0x9944318587063e 0xba43208b7f136e)) (q (w 0x18042f285e30156 0x1586090881e85d3 0x121a2b1c4110b79 0x11741d280c9016e) (w 0x25cc521888c95b3 0x93456c8bb892e7 0x2ac1d28547029e 0xcd2521c5e50bc6))))) (q (q (q (q (w 0xfa4088c11106b2 0x2b0c44b4ad987ca 0xf6c1ef81109587 0x11fc0578ad90ada) (w 0xba454d82f510c2 0x9340c6814d0c76 0x17940558547029e 0x178c22e83a506e6)) (q (w 0x18ee23188608223 0x40c54dc5e308ba 0x2ac0a7824d0222 0xe9452185470bca) (w 0x26a41fa41118bc6 0x103414086e90e56 0x2404310834102be 0xa4444988771212))) (q (q (w 0xf0c2d1890511d6 0xf0e11783a9093e 0x14a20cca830831 0x10644b98a438682) (w 0x2b6608184a69507 0x1bac4e784e50956 0x18845418695081a 0x224c48789091202)) (q (w 0x168c2d0890511d6 0x8bc174843b0786 0x26dc213829108d6 0x178c05581110c7e) (w 0xb0c43141118bca 0x18ea150c2650542 0x167c22e85e30222 0xf0e0c4863e8223)))) (q (q (q (w 0x251a088c5970221 0x2bc08b463b8d46 0x3fc064813c9507 0x2b964db81d505ea) (w 0xc4c574c0bb0591 0x26dc0d58ae503b2 0x2dfc320826510c6 0x4442f285e30156)) (q (w 0x15b45f682f483b3 0x2b960d581d1039a 0x75c2b6803f0795 0x168421d8ae503b2) (w 0x165c2cf8b2b06da 0x99443189b70356 0x178c0558b7f0c82 0xfd201fc1110bca))) (q (q (w 0x2dc16441d9881a 0x127c1e382a1027a 0xa8605589b704ca 0xbd2572c6a11751) (w 0x15b40ea8aeb8206 0xdbc01f88610542 0x6ac2cb859f1656 0x2dfc4db826510c6)) (q (w 0x178c05581110c82 0x2c24364403f8bca 0xa8632783010223 0x2bc600580070ea9) (w 0x2bce10a8213000d 0x1d6425a8beb0929 0x2c43180070276 0x2fc418a868f0d12)))))) (q (q (q (q (q (w 0x2c0616082bb06ae 0x2c26005800713dd 0x19a43c285710ead 0x1d6425a85a30b3a) (w 0x1a24341800b000e 0xbe458089dd0f66 0xc545f88341183e 0x1dfc19e800d1612)) (q (w 0xd5c15d82c10562 0x215408182f69603 0x2c43180070276 0xcf40068b091602) (w 0xb0415d82b10efe 0x283c19e89ee9603 0x22b419e88949627 0x159e1a085669643))) (q (q (w 0x159c518833f10d9 0x169c0ba4a318562 0x2cc589417583f2 0x28c405b817500f2) (w 0xb0415883130392 0x2c3c24a3186ae 0xebc5204b35816e 0x4ec09e884d05ee)) (q (w 0x16a459a80070016 0x307c0068b090b46 0x1dfc5808341067a 0xb0415d82b11462) (w 0x3c09287589463 0x2cd62d48b8e9603 0x221c1898341183d 0x2cfe0068b08910f)))) (q (q (q (w 0xcfc3c0821310d9 0xbba5b7c2b1067a 0x46c0f68079027a 0xbc25bac0b3016e) (w 0x2dc07f813b027a 0x21041a780b316ea 0x21ea5baca3116de 0xbd40768819024a)) (q (w 0x307c0e3821d0fa2 0x2e4e05b87c696ef 0xd043c081c705ea 0x2dbc4208b7516ee) (w 0xaec1588a31069e 0x3fc17a434f8582 0x1f54092881c9083 0x126c22a84489463))) (q (q (w 0x2ca439283f496df 0x18425bac411075e 0x1d925bbc67508be 0x1a2434183af17fe) (w 0x344f54b958d1e 0x2dd25cfc0070016 0x26c25bac68f0d06 0x27aa4d8c5e514f6)) (q (w 0x2dc51d4ba180fa 0xd3c05c888d067a 0x1e403e814a869f 0x2e8603c8ba09477) (w 0x2ea607d80ff13d5 0xeb25d5c26d05e1 0x2dde18f858716ee 0x11125d7c31f0da5))))) (q (q (q (q (w 0x2c443084bb588aa 0x2cc4e5811a9623 0xce419d80b9016e 0x9945d54bc1869e) (w 0x6240c281f89757 0xcdc5c9888a830b 0xd3e5e0834f0672 0x23da307cb110c1d)) (q (w 0x20da588c40f082e 0x27b25c9c4b10966 0x2f1e45780ff01f6 0x20625eac0b9069d) (w 0x48440e44d589aa 0x2d4c2f248198ff6 0x20d423a87f097b3 0x247423a880497bb))) (q (q (w 0x2fae09588ae97c7 0x16aa5f6c7fb0faa 0xcf44464bf18ada 0x1dfa5fbc99d114a) (w 0x206a584cb09067a 0x840ba4bf9823a 0x864441881a97f7 0x2c4c023818502ea)) (q (w 0x46c06180c902fa 0x21b45ea87f917ee 0x220e19e80cb067e 0x220c03e80c31395) (w 0xcf4065833f10da 0x1acc3ae81529107 0x2ffe1d783f29627 0x6e2604c3af07e9)))) (q (q (q (w 0x6e608d8185008e 0x220c5ea8beb0ff5 0x5d60c2817497d7 0x30c06489ef008e) (w 0x1f5410c80750236 0x220c445856717d6 0xd5a441c0cb17ee 0x8645f5c17505da)) (q (w 0x1f1c00783391752 0x46c06180c901fe 0x1e40074c0b9106 0x302a606c07d00ea) (w 0x302e0618c0d0196 0x303e2548b830799 0x305e15e82c3000d 0x1f45d083391395))) (q (q (w 0x32452249cb83b6 0x291606189cb0236 0x3b45d0c11d0eb1 0x32460dc6f31833) (w 0x6bc06181f70236 0x3086605888317aa 0x46c06480ff1835 0x220c0618c0b17aa)) (q (w 0x1fd460c8c0a9837 0x306c03c807d17aa 0xbda605c8830186 0x1f403c8c0b153a) (w 0x302e4418c211836 0x306660580cb12e5 0x306e548825105e5 0x308643c83411129))))))) (q (q (q (q (q (q (w 0x29be5378341141d 0x2e4c41384bd123d 0x1fbc2f687ea9727 0x29be0658a6e9857) (w 0x3fc08d804305e9 0x1f4c5fc87f8985f 0x94417b4bf98682 0x1fdc4af87d0986b)) (q (w 0x30bc18a806d17f2 0x29bc07f80cb0236 0x32460c8bd50186 0x21da3e8c8831816) (w 0xbca4afc8930682 0x19d2501c11b1406 0x1f444af4a6f8c02 0x280e6178a0292bf))) (q (q (w 0x221e4b98311110d 0x206c4e2811d0ff1 0x88c18a87d317f3 0x25cc4af8359110e) (w 0x1a3c1ac82251486 0x221c4b9831712be 0x221e4af897306aa 0x200a4afc0670fa5)) (q (w 0x1f2a521c0b70192 0xbb40fc4c0b824a 0xc441aa4c1986ae 0x30f61f285929873) (w 0x2eac33b86750362 0x289c1ac4c4184e2 0x48c3e94a2786aa 0x2f04513888d00ea)))) (q (q (q (w 0xb3c44381db0f8e 0x289c3e3811a944f 0x289e521881b0ff2 0x21325e0c0ff0235) (w 0x168c2d48785172a 0xc5c1888a2f096a 0x86c3ab81db05f2 0x46c52080dd06aa)) (q (w 0x221c5e089eb06b2 0x2cc5e08759172b 0x4f417b4c4b869e 0x282a626c07903da) (w 0x312c059888700f2 0xc4412082ee9417 0x7b41098215001a 0x221c03c86f283db))) (q (q (w 0x290c51383391416 0x312e07d811a8483 0xce45058bc10fe9 0x312c1208a43144e) (w 0x7b41ab42418482 0x46c03e80790fea 0xce43fe80ed062a 0x7b612088870ff2)) (q (w 0xc541a84a0b8166 0x1f450589cb189a 0xd3c120888701da 0x7b61208ba303da) (w 0x90644389cb1745 0xd3e03e8c4d06a1 0x1f41a787d1019d 0x3b412083150236))))) (q (q (q (q (w 0x3460f680d1110e 0x1f403c8ba11819 0x46c06881ed110e 0x221c52288928483) (w 0xd3c19c88c2869f 0xd521a7c887148a 0x7e457983111756 0x7bc60c49cb80fa)) (q (w 0x289e2f58c229417 0x1f40108a0b1395 0x272e1a78241110e 0x221c10c811d001d) (w 0x3443ac834f03da 0x282e12080ff1396 0x2e52521c11d1819 0x1d645058a4317d6))) (q (q (w 0x3fc1a783431396 0x7b444380d10482 0x225419c88c481a3 0x90662580d083db) (w 0xce600480a5181d 0x9021a7cb9314f1 0xbda0fbc88703ee 0x34407d81f70146)) (q (w 0x7de161835881a3 0x90633a8c3d0ced 0x221e1888c4106a9 0x13424e5ca8f0699) (w 0x117c64583e11436 0xf1c07b84a69417 0x290e1b8842481ef 0x291610385270b71)))) (q (q (q (w 0x282e33a8a0b0cf1 0x1522152c65b0549 0x19d22a4c5c90b32 0x176253cc60d0636) (w 0x160433a4a8f94fe 0x2e561d784949727 0xdca5d0c21b06ad 0x26fc28744218842)) (q (w 0x141c549bf8c3a 0x31821c5c449091a 0x19da246c6950ae2 0x6742ac4bc1865a) (w 0x3066327869097d7 0x296c496869d1299 0x2dcc4f188c694b7 0x6340e6877e93c7))) (q (q (w 0x19141aa835904ea 0x11ac44988830c82 0xcf41678337111a 0x228423a88969107) (w 0x220e19e87f91106 0x69c1ac828b03f1 0x2dce3db8354834f 0xacc3224c238552)) (q (w 0x2c10981a6987b 0x4e455741a780f2 0x2bcc005800d1883 0xd541ac8275039a) (w 0x2432625c2b30c82 0x11d44014c4d8196 0x31340658c4f9202 0x220c2358c4b189b)))))) (q (q (q (q (q (w 0x315e157835898a7 0x220c6298c5d842a 0x318606588c298a7 0x314e441833718a6) (w 0x7e2631cc4f1219 0x16da633c167042a 0xe6c5ed4c698f0e 0xca41a94c6b88d2)) (q (w 0x1b0c1db4c718426 0x220c62984ae876f 0x2e45fb44af867e 0x96456e802a8d87) (w 0x1dfc139827501b6 0x2e45ea846b112e 0x8541098219016e 0x1c74361835506b2))) (q (q (w 0x2f5419e833f059e 0xc9c1a8402b895e 0xfa402e40db843a 0x44c08b8679007a) (w 0x2c006878480bb 0x9ce16182bd182e 0x12be234839b0c89 0x16ea361c0fb1391)) (q (w 0x1ef43c384ab160a 0x1dfa38ec40d12ee 0x2612441c21d0446 0x2dc507498581de) (w 0x118c3e04add8166 0x1f0622f8a9288c7 0x2a9a549c0a916dd 0xac43c04aa78196)))) (q (q (q (w 0x2b7605c8adc8f03 0x14323a7c6070e9d 0x1a54594450d883e 0x218e00688629653) (w 0x1422562c64f1589 0x1a543b245098d26 0x2c260068b088ecb 0x14a40bc64d102d)) (q (w 0xd0c4c04053884e 0x28de09b8a369303 0x2faa5b7c15116ed 0x1a6c5224b778cb2) (w 0x12be23d84ae948b 0x16a5f5c64f1801 0xd7c2f9405b8d42 0x262e34a898a8be7))) (q (q (w 0x221a277c6a109dd 0x3f419c488782a2 0x2cd62d18b348673 0x2d3a4c1c69b1305) (w 0x1a4c5c34b4f8006 0x1ef635087bc970f 0x1ed25c5c6571715 0x136c0df47b58d36)) (q (w 0x27d627e89f4837f 0x10b2296c4fb0a59 0xcdc150442d89fa 0x56609881588543) (w 0x2582600c69b18a9 0x136c38e49618d2a 0x102634a84088e3b 0x17d20ecc4db03b1))))) (q (q (q (q (w 0x19245c345f5898a 0x1ef626d87bc970f 0xa825c5c4dd1715 0x192c24642a18d32) (w 0x288634a8a20891b 0x4238ec6a10e39 0x29ec591401194fa 0xd5410a876a9647)) (q (w 0x1fe440d8bd506b2 0x1f45fb812b024a 0xcfc43680750fa6 0x128a3b5c33d059e) (w 0x1f4c5ea83550316 0xcfc43682150432 0x1e9c1678bf7067a 0x21b45fb82190fa6))) (q (q (w 0x128e19e82cf067e 0x2c240e48bfb03f1 0x5342d181b88f4f 0xd641ab826d0f4e) (w 0xcfc4368bf70946 0x225c3b5833d059e 0x13a4288433d867a 0x23f420787ee8947)) (q (w 0xabc1548c1e8ed7 0x94c00281728f4f 0x94e3e8887682e7 0xcf2436c5710ab1) (w 0xd645eac33718c2 0x46c02381f897ef 0x2a9c19e4bfb80f2 0x149c4a64bfb97f6)))) (q (q (q (w 0x3ac08d4c179272 0x2fda62ac07918a7 0xa2e19e8bfb0516 0xd625fbc1211815) (w 0xcfc1458bd504a6 0xa2e1eb853484a7 0x180a1ebc7a706a9 0x14842f2433f867e)) (q (w 0x1e9e0638c408c07 0x2fee557816d0271 0xcfc19b85a91181 0x8642d487da9817) (w 0x94c20b840d1816 0x31c0074c0b867e 0x3046064c6196b6 0x3044264c6198c2))) (q (q (w 0x213263ac07d0102 0x31d42d48b5b018e 0xcfc19e8c610822 0x30406389ea96b7) (w 0xcf419b8b5b0432 0x231a5adc33f04a6 0x69a605cc0b066e 0x302c10a833d1846)) (q (w 0x69e129833f16b6 0x2d6e3f0841111dd 0xd52086c10d06a9 0x149c4a44c0b864a) (w 0x8544284c23926a 0x343a84c618426 0x8541098af30016 0x1a3434187be98eb))))))))) (q (q (q (q (q (q (q (q (w 0x69c12981fb0056 0x232c1548c748057 0x2c006876c834f 0xaa415987bf800e) (w 0x230c63bc1890426 0x94c19e83370fa2 0x3045fd4c79867e 0x2fee19f8c79067a)) (q (w 0x151a039c0730c7d 0x84c0058073021a 0x31e4129821517f6 0xcf419f85ad17aa) (w 0xd541d2858280e7 0xcf400580731896 0x2f5410a821318f2 0x24345fd8253067e))) (q (q (w 0xcfa039c33d0196 0x243a086c25303e2 0x2f520f8c90b0bda 0xac148828f1532) (w 0x2144086833d00e6 0x2f5410a82130196 0xae19e8253067e 0xcdc2d381a716e5)) (q (w 0x94c19f8bd5067a 0xae039802b0a4e 0xd52039c3af0ab9 0x1d5c005810d8552) (w 0x7bc63380c1018e 0x84c19e87b703e6 0xac1298337119e 0xb2015c33f0b3a)))) (q (q (q (w 0xfa402f41ef874e 0x94e05082f280bf 0x54453b886905e5 0xc4408643378622) (w 0xcf61128b02821b 0x13ca19fc2471361 0x6821d3cb2302d2 0x1d8a0d0c58d0c1e)) (q (w 0x2bc2018c0310306 0x343b689e90bda 0x4fa1f4c0070016 0x1ede003800b001a) (w 0x250a54cc23d10c5 0xd4a581c9470bda 0x7ae1888a7703d6 0x178a53bc5a709e5))) (q (q (w 0x10ec5e74bd58876 0x1d945558b2897f7 0x312e12382f09557 0x1d8a633c1c706ad) (w 0xacc1aa40218042 0x31f613885e498f3 0x2dba63fc60f0ce9 0x2dbe18981ab1896)) (q (w 0x1842641c2f905e1 0x12161208c7f090a 0x1846305845b0c81 0x321624281d118fd) (w 0x1a4c3248bbb0a11 0x124c51386668a13 0x26644bb873f0f66 0x15d461e4a278c9a))))) (q (q (q (q (w 0x321e30b85088aeb 0x30de3268977186d 0x14f431f854b0c89 0xb0c31f454b8586) (w 0x323611c82829913 0x18fc64482bd0f6d 0xab415b87b69913 0x324618d82f2991f)) (q (w 0x1fea1dac3b51739 0x1902649c02b01a2 0x3243794c978592 0x30406387f48de7) (w 0x27f64fe834c9937 0x1c005800d0fe9 0x327e1b485e6993b 0x1e121d8c3b10ced))) (q (q (w 0x3286006800b000e 0x328e00680070275 0xacc15787b71645 0x2c003884c994b) (w 0x57c4484ca7801a 0x184c0004ca991e6 0x2ddc3cb85d48c27 0x8e43cbc65509d2)) (q (w 0x17543ca81e29957 0x32b636f89a68f2b 0x7a428a83f10ab9 0x1bdc4fd897f0f1e) (w 0x13a40af819d05c2 0x307c3a88ca1194e 0x16742cc85970b36 0x8e430f86550056)))) (q (q (q (w 0x2bc418b8b3f05f2 0x1c3db8863149e 0xc94194800d0016 0xa3c3bf4caf86aa) (w 0x340038139195e 0xc94194800b10c6 0x180431f4caf86aa 0x19640ce8aee9963)) (q (w 0xebc4884aef8056 0x19641724cb391de 0xac1a0888a996b 0x32e611281f6996f) (w 0x2bfc1404caf995e 0x187c274815f16ee 0xbc257fc2390682 0x113c3b74cbb862e))) (q (q (w 0xe4c0bf853707aa 0x14542ae85d90baa 0x67457f81e30a22 0x25fc4fd865109d2) (w 0x1b9455186e90f1e 0x18840af82390502 0x165c13945378682 0x2bc465d8b3f0a6e)) (q (w 0x1d143808751149e 0x188c2d6813d0276 0x1edc159877f0522 0x1c0665782bd0586) (w 0x1c023b7c3170ce9 0x32bc16182bd000e 0x32bc15e82c30016 0x32bc16182bd001a)))))) (q (q (q (q (q (w 0x167460f47018b32 0x32bc16182bd0e02 0x194445a470194ca 0x188449a4aff8caa) (w 0x3400389ec926b 0x1c5804caf8016 0x28ca65ec00b001a 0x30244484a338056)) (q (w 0x2c0074c099136 0x11d434e84e4997f 0x3400387509983 0x345784cc38016) (w 0x7944ea83f495e3 0x25be4b786c893ab 0x253a656ccad0d91 0x253a1cdc39b074a))) (q (q (w 0x30621ccc399073e 0x2dc260cc02b0d2a 0x90c55f4b718056 0x331e0c48cae998b) (w 0x14d2664c1ab1895 0xa3a0bdc50b02f6 0x14f42e3450b8566 0x278c3068a5e8b8f)) (q (w 0x43c02c84ce9997 0x141c5194ccd8226 0x1b243d286ed0c5e 0x19da667c02b12ee) (w 0x243c47f88250992 0x334e30f890a99a3 0x2c7e58f8955119d 0x18ee3d1863b0699)))) (q (q (q (w 0x276e3d1869913b5 0x8aa282c6990a09 0x1a7c4a24cd58312 0x168c1054cd78d46) (w 0x22a2105c56d0bea 0x179a2fac02b01a2 0x15a40db4cd9848e 0x8741ab4cdb96a6)) (q (w 0x2cb60a88b2c99bb 0x281634a84111409 0xdf632d837d0929 0x101404380910fb9) (w 0x12de25b8714810f 0x2dc66fc0eb1391 0x338e66f811a99c3 0x154a672c0ed1405))) (q (q (w 0x12ec25b44138826 0x12ee55a81e2896f 0x154e2f685f91625 0x12dc43fc87f09c9) (w 0xa7414a86b2956b 0x339e07681bc852b 0x1992043c061010d 0x1442315c5b90c56)) (q (w 0x26e2674c52702be 0x243c327890b03e2 0x334c27889049373 0x1d408d4ceb8c42) (w 0x33be3c7855899db 0x325238bc2950e2d 0x104c20a8715096e 0x104e3d987870b6e))))) (q (q (q (q (w 0x104c2da852f1569 0x3ac5ab44138f66 0x16d62cc8904882b 0x306238ac31519c9) (w 0x2ad6327857119de 0x2402366c6cd0d91 0x33be4018c95825a 0x272409480b31005)) (q (w 0x1d403e80790fba 0x2b4e2f58ad299e3 0x47c679c0b71005 0x1aa408088251392) (w 0x2842f48a7b088a 0x168c2798cf10236 0x29ec2224cf59186 0x169c67a4cf78bd2))) (q (q (w 0x200c14c8c8c99eb 0x281c37a80b713ae 0x46c06e8b7105c6 0xac2d48cf111d6) (w 0x230c18086990c9e 0x224c485823919a6 0x2092503ccf51156 0x4a4091880319c2)) (q (w 0x3386678811b0142 0x241a678c32710a1 0x168c5ec890915a6 0xb044284ad38b3a) (w 0x20e41ab8359064e 0x2d1c0fb8cf099eb 0x20e46304cf986ae 0xc8c6784c6199ea)))) (q (q (q (w 0x2b4e5dd8ad299e3 0x2eee30282bd0c81 0x167448486950e15 0x1b5412b4cf5884e) (w 0x214410c821b17b2 0x95e50382150426 0x1f74401812b1201 0xc245bd8b708dab)) (q (w 0x20e4412842703e6 0x242c66982390daa 0x2424428869504ae 0x86c10a82190426) (w 0x281c455864f1126 0x1a543108ad283e7 0x16742d38909120a 0x193c449802b084e))) (q (q (w 0x7cc1ab82f91156 0x8e467a4257940e 0xa4412b890b19a6 0x224c01581f306b2) (w 0x7ce50388ab0c9e 0x2dc08d80791539 0x2dc0758a9c84af 0x4b4412880304ae)) (q (w 0x240446181f3024e 0x84c132885084af 0x1b561ab8355042a 0x20e613380a30499) (w 0x7ce0f982570daa 0x268c48386590d91 0x19dc33c86010b02 0x73c08742578056))))))) (q (q (q (q (q (q (w 0xb4c16c870a8dab 0x12cc15242d98056 0x113e22785fe940f 0x1d405980b719c5) (w 0x33bc4618ce10fba 0x195457c4ad39186 0x49c4804af98056 0x2b4e56988251186)) (q (w 0x19da670c659120d 0x19ac31e4cef8c02 0x33ee092882499eb 0x33ec3ee8c611551) (w 0x2b4c10c87dd1202 0x1f3c09088029553 0xca41958851104a 0x2b4c5548b471202))) (q (q (w 0x2b4c1ab81f3121e 0x195448541f39552 0x2b4e15e83549553 0x214267dc32910a1) (w 0x161c5374cfd95a6 0x196432a89071216 0x340613f82e099ff 0x16644844d0383c6)) (q (w 0x340a683c9051a0b 0x3a466f4d038056 0x200c3ee81bd016e 0x49c096812f104a) (w 0xac0af828481d3 0x1b2437685b519bf 0x141410389090d32 0x109c487802b0c9e)))) (q (q (q (w 0x21dc46189a31432 0x16d6455889303e6 0x23fc11b80e516e1 0x1ac35686a90d4e) (w 0xa4c0cd819700c2 0x14140f181e7052e 0xc04427890311b2 0x188436486df02be)) (q (w 0x1a9e01586990c9e 0x2094353834b19bd 0x188436486ed024e 0x23ac01586990c9e) (w 0xee21a5c90501d2 0x1c8c1c984e50962 0x1914359828b08d6 0x16ec292857b0af2))) (q (q (w 0xa4c682840d0b7a 0x240c2828291052e 0x1cb42808623109e 0x25dc3c38999139e) (w 0x153434c864f0056 0xee61038d068727 0x140407488eb0726 0x78a074c90f0696)) (q (w 0x1b2436f850504f2 0xa8401586990c9e 0xe4e1038d048543 0x3a4483819d0542) (w 0xd2a074c90f0696 0x224c43b890f0b3e 0x25c44be8d028543 0x9ec13e84ba8a0b))))) (q (q (q (q (w 0xac28287030f46 0x6741dc83010c9e 0x140407482a1120e 0x109c48085b50696) (w 0x7cc43b88931156 0x2422074c8c3121e 0xd2e10382a18b2e 0xee614e81570501)) (q (w 0x2d9225dc5a111d5 0x1e2c33245b58c42 0x28ca332c64f16ee 0x57c68346a79876) (w 0x55c5aa472383d2 0x1e2e0cb819b02ba 0x5122dac5b51125 0x24240ff85710826))) (q (q (w 0x23642cf89070b32 0x109c327884f1206 0x55c48289010d2e 0xac0f281e902be) (w 0x11c42724413958a 0x2e5c0198b548f47 0x78c47f815d02ae 0xd5c41281fb0d52)) (q (w 0xb9417c8309060e 0x104c0308bf305ce 0x25dc427890311b2 0x1be44cc89cf0e7e) (w 0x193c36486df1766 0xac4808697084e 0x340e0af82868827 0xb6c683c59f120a)))) (q (q (q (w 0x109c32786c90dda 0x241c01589010d2e 0x12c45134d09833a 0xa441424d0b8d2e) (w 0x1e2c0f381fb06b2 0x213c48188d916e2 0x193c36486ed0dbe 0xac4808697084e)) (q (w 0x79c0af8b649a1b 0x343417c835703f6 0x3a436486df1126 0x240434b84270c9e) (w 0x674483802b121e 0x34360f988771156 0xa144e4829f19e5 0x33ce08d80a10202))) (q (q (w 0xac5b8822f1a15 0xd52685c6970c9e 0xbe416883918722 0x33cc47f8d0b1a1f) (w 0x3424686806103c2 0xac36486ed0826 0x193c0f988771126 0x1a5c21380e91156)) (q (w 0x268c486890f1202 0xd54148870a8827 0x1be417082f91a13 0x342e015864f1766) (w 0x12ac25884a511fd 0x37468582d7190e 0x8e44808697084e 0x13aa685c4290056)))))) (q (q (q (q (q (w 0x1ab414886cb199e 0x65c17c830306aa 0x342c5e48af9033a 0x1bb44dc85d70772) (w 0x2ecc36486f91546 0x104c48581f10472 0x213c481890d1346 0x7cc43b88930056)) (q (w 0x109c07488ab0c9e 0x104e48789010d2e 0x167c0308acb1209 0x1b2436f88930236) (w 0x37401586970c9e 0x87c6788cfc8baf 0x1d944848cf9044a 0x26e647f8b6d0962))) (q (q (w 0x199403085710e45 0x8bc2eb89070236 0x2bf437c889305c2 0x1b2436f8bb3143a) (w 0x37401586970c9e 0xbe41698d088baf 0x1a5c32788930bae 0x341c48342d38056)) (q (w 0x224c169819d05b6 0x109c32786c90dda 0xb4e01589010d2e 0x8745aa80630fb9) (w 0x794428815d02ae 0x7ec15e82c303c6 0xc1c4128cf906aa 0x2f2417282f90612)))) (q (q (q (w 0x1be4427890311b2 0x193c36486df1766 0x6042de45d78056 0x1ac206828516aa) (w 0x16842cb88eb1212 0x213c48188d916e2 0x25dc3c386c90dda 0x343c34b864f0056)) (q (w 0x241c68681df03c2 0x175c0ce819b032e 0xac36486ed05a6 0x109c455864f1126) (w 0x104c48789010d2e 0x6060f9887701d2 0x33e43d981fb0a09 0x77e3278b6d1372))) (q (q (w 0x288406781fb0e6d 0x7c4758339081a 0x16642d280611212 0xac48381df0236) (w 0x224c310890501ba 0x214410e8b0c819f 0xaf416282c31006 0x77e17c835706aa)) (q (w 0x16d4483819d019e 0x3a40f988771156 0x604209890f1202 0x24143b28d04819f) (w 0x1840fd81e485a7 0x23fc41286a919f2 0x241c16984b1097a 0x25f44fd87b30b6a))))) (q (q (q (q (w 0x193c01582e50dee 0xb4e449862110ee 0x6742dac59f120d 0x1884482887705a6) (w 0x60406781df1126 0x3a448781f31156 0x442067c4131202 0x1b22088c02b033a)) (q (w 0x24140af818197ae 0x444483802b0b3e 0x1a5c669890b0472 0x77c32784271202) (w 0x22ac4808413019e 0x243c0f988771126 0x1840f340cf81d2 0x77e101842c81d3))) (q (q (w 0x337a074c1fb01d1 0x1a9401586c90dda 0x337a209c62105a7 0x175e31087031412) (w 0x1996352834b0699 0x104c32c89070bae 0x2404213802b1432 0x337a209c8931186)) (q (w 0x8bc08845d78c42 0x1c8e1748a4f120e 0x18fc292851109ce 0x1f0c3d4815f0c02) (w 0x26e601588930c42 0x242c565c239050d 0x175c14889b916db 0x109c01586c90dda)))) (q (q (q (w 0x57c31089010d4a 0xa446584ccf9126 0x1c0c28886650a4a 0x78c36c89710f52) (w 0x240401582dd0696 0x139c449815f0c42 0x242c32c890705d2 0x230c2098ccf0caa)) (q (w 0x22ac0f98877019e 0x15ac2c281a299bf 0xa6451e88030906 0x337c1a589cb0522) (w 0x195448388ff1216 0x104c66786590cb6 0x22ac015862102be 0x33c0f988771126))) (q (q (w 0xd2e48088c30d4a 0xac36486ed0509 0x1a9421388931156 0x157448344139202) (w 0xdc36581530cca 0xb941188b550402 0xd340fe81dd05c2 0x1b2437c8afd0e12)) (q (w 0x240c46c85cb1766 0x109c455802b109e 0x55c0ae89010d4a 0x7f60f988771126) (w 0xb840eec1dd0699 0x2ecc36486f90e12 0x104c0fe890b0472 0x21dc44988ab0056)))))))) (q (q (q (q (q (q (w 0x2404352842703e6 0x80432c85b48403 0x230c45589a31432 0x78a100c34b120a) (w 0x241c0ce84138726 0x1b7c391802b09e2 0xd32241c02b0d92 0xe4c01585050e06)) (q (w 0x33ac1c9c907033a 0x9ee117827b149e 0x14164498ceb05d1 0xb8437b89fb0825) (w 0x9ec2828907033a 0x2414449802b0906 0x104e08885b484f7 0x9ec44981fd04f2))) (q (q (w 0x109c48086a5120a 0x22ac0f98877019e 0x141413e839283fb 0x224c455827b03fa) (w 0x109c06781f310ee 0x7f648289010d4a 0x9ee2ea844f0bb1 0x1b2c1c9c7a109d6)) (q (w 0xa4c227c6ad0d66 0x7741404293852e 0x1bb417081970526 0x1b2437c8aa30e12) (w 0x334c11c81111766 0x213c48181fd1216 0x21dc44988ab0056 0x109c067865d03e6)))) (q (q (q (w 0x77631189010d4a 0x242c0fec4f105d1 0x77432c8655120e 0x22ac1a589050402) (w 0x78a0eec8c3019e 0xac3d782d10692 0x15fc10389a68403 0x15742ac83d50066)) (q (w 0xb445aa859f120e 0x1acc3c1802b11b2 0xbec42782fd1206 0x1ab436581530e16) (w 0x1bb4100815d02ae 0x2ecc3648afd0dbe 0xbf4352802b0b96 0x2864169890505f6))) (q (q (w 0x230c0ee890d1346 0x33c32e84271202 0x22ac44981f310ee 0x1c2a100c903109e) (w 0x80448582d38472 0x1a9421388930056 0x268c46188ab1202 0x2ce43d742019432)) (q (w 0x24245b2815f148a 0x132433c856f0b02 0x196c16a890711fe 0x224c48682010cb2) (w 0xbe406781f310ee 0x22ac0ee82ff104a 0x15ac4c342019186 0x1444292834b8c7a))))) (q (q (q (q (w 0x1334264886109ce 0x24043008cef0996 0x28ca241c15f0c42 0x1ea4241890b068e) (w 0x57c36487c30dda 0x1a94213802b0c42 0xbfc41282f91202 0x133429d834a868f)) (q (w 0x24043008cef1916 0x2da4149434b920a 0xbf40158281068a 0x132458242938472) (w 0x39c01b88ff0ab6 0x25c2208cd0868b 0x2f241a286af01ca 0x1e8413d84eb033a))) (q (q (w 0x51435686b30d96 0x1bb4149815d02ae 0x1b2457e8aa30dbe 0x242c66982391766) (w 0x240c46c83470696 0x109c32e802b109e 0xbf417c89010d4a 0x188c17f882505f6)) (q (w 0x3344300890a8527 0x804149865b0caa 0x230c0ee82f905fe 0x7cc43b88931156) (w 0x21420eec0cf0cba 0x80619283290f9e 0xa4414f880306a2 0xa4e0f181fb050a)))) (q (q (q (w 0xa8217dc15f0056 0x13b428882fd8a4e 0xa1414a875d068f 0x240c48382fb032e) (w 0xbee0af802b109e 0xa4e015819d0525 0xd2e0af802b050d 0xa4c1a5823905f5)) (q (w 0x1f0c36f86ed0f52 0xbee015815f0d92 0x16d21a5c32519f5 0x1b2437686df0526) (w 0x1a7417d89050056 0x24242b98b768527 0x2d543ad859902a6 0x209407084418d5e))) (q (q (w 0x2414427890311b2 0x1102241c2370b96 0x241c241832b068a 0x8dc3c5859f05ca) (w 0xac427890311b2 0x55c0ae89050b96 0x120e2dc89088883 0x241414984410825)) (q (w 0x2ecc57e86f905f6 0x2b2a149c69d0056 0x17c42ea44418056 0x13ae3ad814509d6) (w 0x209438582911761 0x57427586af01be 0xee40cd81970882 0x8e457c811105c2)))))) (q (q (q (q (q (w 0x2a8c37682931216 0xbec5d986c90df2 0xac427890311b2 0x7cc43b88931156) (w 0x268c0ee8427019e 0x446480890d0d3a 0x33ca149c1ff0541 0x243401581e900c2)) (q (w 0x17f217dc15f0543 0x13b423687110f3a 0x1a74288862f0c66 0x11064b587a90773) (w 0x28244bf87a50771 0x110436c82fb0dd2 0x8c40af890d0cba 0x241c1bd84ba85f7))) (q (q (w 0x2722220c8ab0cb2 0x1abc01780b3016e 0x144c276875b0882 0xa8436c87a90a22) (w 0x8dc0af884f11b2 0xb7417d829f1006 0x196c47f890705fa 0x24044d186590caa)) (q (w 0x22ac0f98877019e 0xd2017c893121a 0x25fc0f185110526 0xa7401786e913f6) (w 0x240c11882dd05f6 0x268c480802b109e 0x224c0af865b11fe 0x195417e81f310ee)))) (q (q (q (w 0x24344558659120e 0x8041ab402f819e 0xd601581e303f6 0xb7c220809b0d5d) (w 0x1cd421780350336 0x318c23682630eb6 0x18bc31983b909da 0x25fc3d285110a26)) (q (w 0x1ba43728a0913f6 0xac42788d90502 0x240434e89a30cba 0x21dc449815f0cb6) (w 0x241c32a82fd03e6 0x77448688ab0cb2 0xd6088802f019e 0x144404dcbd70ed1))) (q (q (w 0xa4c14a875d09da 0xac427890303c6 0xac35c815f120e 0x3a41ac419b82be) (w 0x1da436f86ed19e6 0xa543ae84ed0a22 0xd4148819b032e 0x240c0af82fd005e)) (q (w 0x21dc449802b109e 0x268c48681dd03e6 0x196c47f8659120e 0xbe45581110caa) (w 0xbc455865916cd 0x161c279402f8222 0x21441178a6f149e 0xaf416182810696))))) (q (q (q (w 0x57c28089b90522 0x224c31086c90dda 0x1b243768b6d0056 0x224c015862102be) (w 0xd638089090d42 0xd2c074c53d1911 0x21c27241118652 0x1b7c4e7846b03d2)) (q (w 0x14ec3be877b0c7a 0xdcc5bb81d103ae 0xf9422a856f0b26 0x44433b8a6f0956) (w 0xac52785e709ce 0x241438089090d42 0x21e483819d0c02 0x4445bb856f14dd))) (q (q (w 0x1c7a088c60109ce 0x66e1b7837114d2 0x14ec100ca1b0ced 0x26dc1268cb1064a) (w 0x178c0cd80ab10c2 0xb8437b878f0222 0x1804380802b045e 0x33c0fe8907033a)) (w 0x66e0f988771156 0x0 0x0 0x0)))))))
set_option maxRecDepth 65536 in
private def delta1 : List (Nat × Nat) := [(0,95663820357678),(3,98967590600839),(5,98967590600843),(6,98967590600851),(7,657604719695413264),(8,74960522101592658407694488),(10,1094493471136858259),(11,15827621688108371738631),(12,62871522110316104501043340),(14,7674741834561635860620),(16,1094477526137757831),(21,516155),(23,1117010367815794748),(24,73450729886136926427553966),(26,2821383224412340925060932593010526735848398895),(28,8965964399367460831366),(31,9187577560622870315190),(41,1135039060446134318),(42,851282596369686674),(45,111225787599529900205940815),(46,76472675504789025985822864),(47,1067447680156934282),(57,109412288162616967747461162),(65,626472924476854018960980017339),(67,23112771413865464363619336727517897803211550875686),(76,6494033123002691993736),(77,13245293703768039637030),(78,66498705311953524133896332),(88,136903762043084),(90,846779545692643467),(103,138552827920566),(104,12550848575),(106,14161338506),(108,1053942376617959478),(109,869295894763380881),(116,75264635322574957832405161),(121,1094495670428213395),(123,1058466873409249419),(134,106115422937269),(136,492770909187807293051647513266677566890031),(156,91819019944070),(157,94018043199622),(158,98416089710726),(159,124804368777350),(162,14905419600110310195234),(163,92918531571846),(164,95117554827398),(165,99515601338502),(169,194621209362531),(172,2089335797133173826439968242941962),(176,9335151499467107565724),(178,8929215044004330766538),(185,599232499111751435999570624679),(186,55919534564749182701256838),(189,13282196230454150496295),(190,819741454247182390),(192,316949526648410570412983205926),(194,833262149740863630),(197,7121294492848293650486),(205,41377150566332176702520065647679848508),(208,76473708765689468830515373),(209,9335174031210750632136),(211,69520060747404500412448832),(218,837765199746654346),(219,1053937981860438154),(220,70729023469513376548593806),(222,13892796561),(223,309519165923820841466545766479),(236,12322934001327489499150),(238,117660630597814),(239,20771641895413477735140884063891873826),(245,58337570707452373950128295),(246,981890284097585215),(247,1049431082355728518),(248,1135040161366614133),(249,117660227911855),(251,136902151110825),(254,9335174031210683621558),(256,1139544860841803964),(258,9335174031209609765079),(261,5132034008455146133830219586699419),(262,2329632686237818421138839405581404890183520599456237453346),(264,1094477525197996179),(288,9335151511563211866284),(294,837769598330101906),(295,1089973376620331187),(296,1089971177462849682),(297,103366643826835),(299,588049971803970650114299502897006667087931),(300,1116992769656299574),(301,61816606602597945616106508825641254994),(303,96718677800186443045756969),(304,930969599633477182630171967541),(313,9187532497135450030186),(317,61816606602597945616106508825640992818),(325,2434149150677748454006948261855266),(330,123617129618052973334986786),(338,104575551798932480008347677),(361,2596450522304554300193291194794039),(364,316948316836998619808846503963),(372,9335174031210683580598),(382,1058463568297271399),(390,7626502960197445134178155145658417),(411,70729281732942006387622062),(412,128657558978707),(414,1085473625686335657),(415,76171477315281164759933111),(418,492770908477786761150515695513334360268811),(419,59490133366271178463897108410954211366),(421,1139528366422466728),(423,138553096110173),(429,121510196502728),(435,1121529911972421813),(436,1053958323832209555),(437,76473745663681218024734920),(446,1906774311216278323433512003518490),(447,827042477460491789297842208840),(451,1040450275608510671),(453,4908912642396202648349303235002568),(456,767581161964239406854509576230),(457,4549855697224144244166234219336096224928759858),(460,1094495120404390089),(461,1094502817254269129),(462,9335174027361318961352),(464,1139544858761240749),(467,5111781311830583937523975525310631),(469,2028466290842674116885172300431366),(470,1139539913106481325),(472,139104597278893),(473,1139547609687875765),(474,73450582312183786861117594),(475,17614299378252118969355661541422415882),(476,34349280479466916519157268793040713594116818501670),(480,11677384750),(481,1121530463204548777),(482,986399382491603098),(489,9298276039463033086162),(491,7121289989798824869934),(500,76171477310752275358351477),(515,1139547609419415733),(516,13577366650333038239821),(521,38385799130894153935978722891110170671),(522,10537279627),(524,51511986550388283270948139002700947506),(528,1085484072456257681),(531,95),(534,2535600817311215543840439949131810),(536,851282595832750218),(537,1522279351851835410),(551,276878198174164375577057872769416134793868303904604194),(552,1121530463137759433),(558,133605831155925),(561,14631510227),(572,119311441690777),(574,73148646126798443791212718),(577,111230030805541960907817008),(578,626472622208523650349258932396),(582,309520677302469803284835729470),(583,76473745663681217957617864),(593,108203214805083494590242854),(598,1080992019110232241),(599,1121514518809747640),(603,122408351372412926619615298),(604,1974499),(607,134156728017106),(609,121510733349021),(617,138553297944732),(618,783712107270774830),(624,120960977617053),(629,36907042146544928874387534636901618156846339915810),(630,194621209395299),(631,309519165923789295375412863002),(633,15705358563),(634,16242229475),(635,16242262243),(641,1058466323519676623),(642,76473745663677919086952567),(644,309521584181337978293138735164),(645,1121502422369714342),(646,1085495067303846033),(662,2535600816102142132265419658395682),(665,995415378108162204),(666,13282196222757367775272),(667,163354646046384696539016463816118745096239),(676,74962293209714411527602344),(677,76171514204268461733347497),(679,70729097265498520244568235),(681,2535600817310809674953263623241762),(688,864776896872185881),(689,111225898279992691517685777),(691,102266258841655),(693,136903761952921),(698,623997044361371742119478616244),(699,132504104698001),(702,2515288693821595292415957181939761),(703,13429788193594314162220),(705,1121523863249158325),(708,13614273654228081426494),(711,986403230916870298),(712,34712091304463106888794960173574668351694030045250),(714,1135037413930541228),(729,1058448728715903115),(737,8929061902373466046630),(739,1121523315305357481),(742,8892303539259110441160),(743,9335174029561080512725),(744,1094478076094898330),(747,11437445228900892729391),(759,1121529913046393045),(761,262473514573395310948597170186),(762,113261912113215),(765,9335174031760506552529),(767,13724936103172250435636),(769,1099011915244781735),(775,9150688575525389566132),(776,1139547609755197624),(777,102266259095598),(778,9298276039463033012434),(789,517290344804090521748420257033196610723888),(795,1139544311153000629),(797,6490995067486281900185168499900464),(829,8560329705974532858022),(832,927820694585720857),(835,927825092632232001),(837,968387176092516417),(840,15643415502336132104254),(851,767581161964239435991836188710),(852,14698127502),(853,14499438098204019736582),(854,14315123789751604543522),(855,14942159955973048975366),(856,1139544312226742453),(857,15089887040847405711394),(858,9262121056),(859,5387097863744826122265),(861,2842939),(862,3547451),(863,136355885326525),(864,1139544861915447469),(865,963873134997487750),(866,14794739135668052885538),(867,2974031),(868,15938563407515484930110),(869,3187043),(870,2596450522303779392825907806027802),(871,11745312907),(872,3219811),(873,8929070911221921120426),(874,6936773003967129141396),(877,11179303436498420613182),(879,3547439),(880,837769594638655542),(881,7084382990303103352984),(883,9150454358654328406168),(886,3547447),(888,14698537099),(889,118207701663768),(892,3416379),(893,108203214751035348977377327),(894,1040450275608510665),(896,139104932995265),(900,3547457),(901,316949526648410570413050355762),(902,2028448957264014187361744988487686),(903,8929264583050610270409),(904,3285347),(905,3285353),(906,12953542813),(907,20106601885204116591857456178595725346),(909,8966104026352293486731),(910,42040648761796488061335077206675144752),(912,13577871061738244931632),(914,3023183),(917,3481935),(918,3514703),(920,599233709292125307270466224332),(923,136902151110809),(924,21270183513565901537836806884918157372),(925,3416411),(927,3514715),(929,134156727894099),(930,80273610948709),(935,1139544312226996437),(936,1035908187906162790),(938,1089951383434608754),(939,1080944184179867760),(940,702641815480746012),(943,3383655),(945,1094477526137757862),(946,14020088508102268911676),(949,9298086833846011830353),(950,1116972981198831736),(951,1139544861982597307),(953,3383659),(954,2973999),(956,14698004619),(959,819754099772031030),(960,869296444452053046),(962,1053922586415644778),(965,2028404386284037923464322595741730),(966,3481969),(967,3481963),(970,166077403523400067532851748251877536776230),(971,2393611570080613610831851221827631),(977,871548477747684348347361656905),(979,101167351873674),(980,3449191),(982,1139544860908757171),(983,11437526296992653131814),(984,9334921798841869369497),(986,931042135182654066981213962281),(987,124806650757288),(990,302093037066712479041694851134),(991,1116991675178483832),(992,134706416558269),(993,15495841549746455691326),(994,94905289007684416478355482),(995,842273196279382070),(996,34155733486843123370377230),(1000,14429921343),(1018,684627416971264024),(1035,94905288935628472513347613),(1036,837755302799220794),(1052,103916332564659),(1053,132504104665233),(1054,6862837375892594237487),(1056,103366643761291),(1058,5756041752418271895577),(1060,106114483200145),(1062,927821796849270862),(1064,117659825176744),(1066,981864992377716826),(1067,7121253952752112631854),(1068,102266997989522),(1070,1094478076094660755),(1072,9003105606939157643476),(1073,98968060395688),(1074,106115221594269),(1076,1053937981860438171),(1077,1135006073687965820),(1078,109412398910643651826434090),(1080,8597119583838369095820),(1086,1121529913046163637),(1087,4237620726563626614101396905160139809355432016),(1088,70729097265498520043225243),(1089,7121262966551994310710),(1090,896342341883292443312474710090),(1091,9335133471323024957615),(1178,1089997561647743031),(1191,1094495120471548102),(1192,783705507583754289),(1193,103366643761299),(1194,864786795631353905),(1195,12322934001327489499206),(1196,1612353544764842051),(1197,1612353544764842019),(1198,14832836817),(1199,6715263404610951700495),(1200,5050854837021437157634275610689584),(1201,2941231),(1202,1117019159009239136),(1203,1117019161626460249),(1204,1117024659184681049),(1205,3449209),(1206,1089975025887764626),(1207,2596450522303779392819309930954790),(1208,3383599),(1209,105565331505215),(1210,13873054991866326212696),(1211,15237587132714521968702),(1212,66498447057536491931697290),(1213,2596450523211359444465491267534904),(1214,3383611),(1215,3481959),(1216,8006855301971831169081),(1217,302093943871829718097587798078),(1218,1139531114865729676),(1220,1053925882802741313),(1221,309519165923766777377276010522),(1222,13208413754460270772294),(1223,1053921484756230209),(1224,116562259992721),(1225,91277699689437103546294314),(1226,139104060383445),(1227,3023151),(1228,15790989454925808517182),(1229,128657491705979),(1230,102266795728959),(1231,136354878636151),(1232,79171280183321),(1233,136353804632183),(1234,136354878374007),(1235,91277847263391892245962766),(1236,1261583),(1237,1094477525801844870),(1238,70729060331475776753057935),(1239,8633918497494601515146),(1240,9298276039463032791218),(1241,14020088512500382261301),(1242,309521583996834513706558095408),(1243,837771247731761298),(1245,9335043399328464060556),(1246,1139547611231568050),(1247,302092432677621179267322363974),(1248,1121530463808848073),(1249,1103514961828012178),(1250,1253430),(1251,13892968602),(1252,117657543196806),(1254,972895730300936330),(1255,3514721),(1256,12359895057215831916606),(1257,132504104665257),(1258,1906744597028558015456429025345550),(1259,3449143),(1260,15532689968908091187238),(1261,2535603290470436059051997159424048),(1262,3383643),(1263,1135026965348048954),(1264,105565599572026),(1265,16913006721),(1266,119859653386330),(1267,3121499),(1268,1134987379708313724),(1269,864771402066083904),(1270,80273610948704),(1271,837749804301860922),(1272,837755852756664378),(1273,9298028310144627409052),(1274,2535581007851665260734022372622370),(1275,130305081442477),(1276,139102986444973),(1277,3481903),(1278,2596309380213084979244552971141134),(1279,657604169670852686),(1280,1040449725651321031),(1281,12617998490),(1282,20771662180298961391694178605603356689),(1283,104575662488404121520398365),(1284,3383607),(1285,1139540462124204220),(1286,1117005969500332110),(1287,819735405792378934),(1288,292184982727081946087049060390),(1289,2596450522303779392819309930921998),(1290,106115489980589),(1291,139101174358189),(1293,139103053766856),(1294,3416445),(1295,1121530462063755417),(1296,2535581007247054731934273276076046),(1297,941365585442832528),(1298,7896075762191498166318),(1299,330784038566516350808587468363358592794650),(1300,13892796555),(1301,7121294495598213537916),(1302,8486340029205837258813),(1303,9298028306845622304814),(1304,837755302262349882),(1305,93696104969681552993083430),(1306,14315123807345938333762),(1307,29922832695026112912244742),(1308,1117012019029639368),(1309,99517547561103),(1310,1139547611231617208),(1311,139101174456504),(1312,102814740168794),(1313,959381633421082768),(1315,1116998272918937664),(1316,136351656632416),(1317,13624361099),(1318,302093035111186450099126714394),(1319,1139547611231699122),(1320,3383631),(1321,896305464665092210984210620443),(1322,136352327803005),(1323,1139547611231748312),(1324,136352327802993),(1325,16913465473),(1326,16644964481),(1327,16644571265),(1328,136351656714294),(1329,132504104698029),(1330,139104395731117),(1331,108203325499062034197168166),(1332,133605831188693),(1333,95207409818178820571217962),(1334,118207299010656),(1335,1139547611231781052),(1336,1053905541636317280),(1337,136354877939814),(1338,133055269232743),(1339,15705333935),(1340,1139547610761617589),(1341,133605831123122),(1342,1116994424628682904),(1343,3449203),(1344,11476877451),(1345,544757697290793402271456706700),(1346,8486484158686758821927),(1347,3121515),(1348,103366642786347),(1349,9298010295746184970396),(1350,124524082331790107717861432),(1351,127243944051481690294075442),(1352,102816753819802),(1353,133055739748507),(1354,11474154062865580212238),(1355,1053944573828915243),(1356,842273747646120104),(1357,1099011914909565145),(1358,12013617286),(1359,842258352066740240),(1360,139102919409821),(1361,3416435),(1362,91277847263391892178780174),(1363,1499274),(1364,133055269265467),(1365,37783101309053563100954672),(1366,916113412504594915006008148018),(1367,101167352037514),(1368,120406926213216),(1369,8966135548799832473746),(1370,309520677302469799986300674090),(1371,1116976274834137143),(1372,5111736730875826035725387250909340),(1373,9150422825756194070571),(1374,1094498968963571890),(1375,1139544311555596466),(1376,927847086824366158),(1377,1035927976296177703),(1378,11585118260682304167978),(1379,120960977617083),(1380,119857036214362),(1382,7600923318221502128187),(1383,1094498968963571893),(1384,73450582456316567458594962),(1385,136902151209141),(1386,9335174031210079281335),(1387,111225898279992692725637137),(1388,120960977551547),(1389,73146911988722182323912850),(1390,10268786742),(1391,916112505662629218849355423799),(1392,1400971),(1393,1139531116342493384),(1394,13577312604388730871887),(1395,8117553791813956362419),(1396,7932964744540603187368),(1397,120409141239978),(1398,119861196963930),(1399,32644945066126123295170586),(1400,1089970077414260850),(1401,869293696008708231),(1402,139104060407989),(1403,8929066404872709161106),(1405,109412288167125514036142127),(1406,3416427),(1407,128655343706227),(1408,5756041755717075517537),(1409,9298249016208954138736),(1411,2474746160557867147875230319001674),(1412,6863008549519725232191),(1413,73147133372170714242826386),(1414,117657408643097),(1415,13356465093558519021610),(1416,1080977166776803345),(1417,282281160255261575416230772770),(1418,2596450522303779527950940601040922),(1419,9298086821201158496334),(1420,113809252540462),(1421,1139544860908855483),(1422,981868288160776257),(1423,8855301942176215605295),(1424,981886985562701887),(1425,9298276039463032750258),(1426,9150449786876590481433),(1427,1094495120404332698),(1428,13577366650333239574576),(1429,9187577558973267247304),(1430,1116998273120706712),(1431,1090000867967975594),(1432,1121515066820534441),(1433,93698872310087818219544626),(1434,990912328639283375),(1435,1094495120403939467),(1437,13245293703768106786854),(1438,136904768684149),(1439,837768498281513018),(1440,15680281961188467228714),(1441,12953518129),(1442,995414279334830278),(1443,12953493680),(1444,1080970025589129360),(1445,13356005721448725102666),(1446,515043508832489561450664263814),(1447,62871522186868501603516555),(1448,869296994879168658),(1449,1859759),(1450,16616688732438838669006218255830958086),(1451,10335953035),(1452,136905573081145),(1453,927820695659610193),(1454,1094477526070542490),(1455,129206441525326),(1456,869297544030929050),(1457,12953518253),(1458,15772336230),(1461,1139547611231781084),(1463,76473708734137883092770989),(1464,316949526648410569313740013594),(1465,869295895434633391),(1466,2535581007247460636867287574519822),(1467,13355929156955920621615),(1468,1139539913039519898),(1469,1163291),(1470,1121530462063894697),(1471,136905573990569),(1472,129662016957052695708631120),(1473,120410617782426),(1474,1094498968359362743),(1475,37783396492988639521259576),(1476,869297544366366874),(1477,316948317316753594907674402878),(1478,37783285731457754301284414),(1479,8634067138824709456076),(1480,120409141239986),(1481,1139544862318485692),(1482,856691383371008017142481805338),(1483,12765709902292852490266),(1484,262466865186225991416331452422),(1485,111225898316026438285271081),(1486,1099011914909311159),(1487,864790096045736000),(1488,132504104698031),(1489,12550643854),(1490,133604756594739),(1491,869295345343209638),(1492,864793943195304000),(1493,102816753819818),(1494,8966176068551893532811),(1495,76473487157030168680571050),(1496,139101174431901),(1497,15348267597156779278398),(1498,995415378779332754),(1499,106115422945437),(1500,8966176068551625236614),(1501,1121529912375124149),(1502,2596457951153826611658494940250174),(1503,124524082349806706056069180),(1504,1139544860908757149),(1505,1121529913046130869),(1506,9335110968169972957372),(1507,85221144526906),(1508,2596450522303779392825357446234138),(1509,1139544862318362829),(1510,2596450523211359345368705064648729),(1511,118761685926023),(1512,12952477745),(1513,128106058088617),(1514,1099011914909573335),(1515,15975411826677053276198),(1516,134156727500975),(1517,8486475169637500305608),(1518,9150287705671201398812),(1519,1121523865061089449),(1520,111225898279994891749154864),(1521,9150566928848098377817),(1522,8486331036855090659496),(1523,128106058154153),(1524,1049444828667314345),(1525,316950432973840415854866948125),(1526,102264783110202),(1527,1121530462130938039),(1528,594282553966859995758321844394),(1529,221199),(1530,1040456322989613266),(1531,83572548182045),(1532,100066027552785),(1533,1094495120471548039),(1534,103366643826845),(1535,100949253964441708053258310),(1536,1020120927506593305097686155344),(1537,120956816359563),(1538,106114684657821),(1539,12802616914984861155390),(1540,6774904225824438227951665614864398),(1541,139101174431925),(1542,96217066496016),(1543,8634062630277010899082),(1544,133597307232307),(1545,282281160218219458583758716934),(1546,1053937981860438159),(1547,9298276032309361516649),(1548,15643401989337891192891),(1549,73146948904731627220058258),(1550,13466573562360965169186),(1551,810743601982406702),(1552,981884786002575423),(1553,9150675058121249792105),(1554,134156726722611),(1555,1139544311555612853),(1556,1139540462862344379),(1557,9298248963432396005392),(1558,828762948696940713),(1559,12617998475),(1560,1121523865061171353),(1561,12952510513),(1562,73146911988722732079726738),(1563,2596457949944826905979582830592060),(1564,106115422945461),(1565,12953550905),(1566,1121523865061171383),(1567,7121289991997713752188),(1568,828762946549137542),(1569,1139544860908806301),(1570,106115489988665),(1571,7121294487350735511691),(1572,2271889873848535090615370251567138),(1573,1094478076094898346),(1574,136351724011609),(1575,117657945710681),(1576,2596450522304591288276824347000894),(1577,10537255051),(1578,11745337483),(1579,106115154444457),(1580,12953518141),(1581,940892767316663763386097369196),(1582,106115154436265),(1583,132504104689837),(1584,963876434874704025),(1585,136353804386393),(1586,9335151511563212128460),(1587,106115489964203),(1588,15200693639618629533776),(1589,8597218685024632193230),(1590,911199132515880857915724791856),(1591,106115490046105),(1592,1139516820946280621),(1593,1135041812513849533),(1594,8486371567602402451558),(1595,7121276479000144109688),(1596,136902151209143),(1597,562182363670296690680491524056165521154122),(1598,1094498966681591986),(1599,9335169527061367193780),(1600,1139539913106366621),(1601,102816283967549),(1602,626472622208523650349258932401),(1603,37783396492988639789695036),(1605,139103053611165),(1606,93696104969683202461859895),(1607,1121521114201645228),(1608,1139513522210095258),(1609,100065759191064),(1610,14361829401),(1611,616567892008974100318041473176),(1612,1139544311555875029),(1613,100615515619352),(1614,810742502202212376),(1615,73753441168057331587858579),(1616,1053941280395296874),(1617,810742502403670154),(1618,623995229164649726271867469996),(1619,927840490828922958),(1620,8486430115490425069607),(1621,2393611570080613610831851221868591),(1622,21270122678716490975544212208866418702),(1623,98967590600800),(1624,1139547611231748280),(1625,981897975645864011),(1626,94904624722236330264051738),(1627,102266795712559),(1628,136905372475561),(1629,1139516821147631786),(1630,6641602578040793202785),(1631,54408008319304680359378960),(1632,106389936675054052161749017),(1633,1035926881885814886),(1634,1139544311555645621),(1635,833264898989719648),(1636,8966176069101918019757),(1637,134703060787329),(1638,623987674079266906143974391953),(1641,133055269232695),(1642,8855301948225745174700),(1643,136355549028417),(1644,1099011913835569335),(1645,124806113878154),(1646,106115489964177),(1648,128657222754363),(1649,963856641719124102),(1650,12617998493),(1651,113812004118673),(1652,886401642488316184145080803375),(1654,11745312913),(1655,1139547611231649980),(1656,963876435814318237),(1658,9335174027911947329752),(1659,8966135553199758000274),(1663,76473745533047688618008635),(1664,6368978708884040945955287148609575),(1665,93696104915640006664929327)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready1 : fits4 (runProg 6 (evenMask 217) (bank0,get4 bank0 0) prog1).1 delta1 = true := by rfl
set_option maxRecDepth 65536 in
private def bank1 : Store4 := carry4 6 s2242575 delta1
set_option maxRecDepth 65536 in
private def prog2 : Prog := (q (q (q (q (q (q (q (q (q (w 0x2bf435e8d011765 0x293c04381110efa 0x7f4483819d0336 0x242435088930056) (w 0x77401a89050e02 0x21dc06784271202 0x21e01788ab03e6 0x242c66982390825)) (q (w 0x22ac01a8905010e 0x7cc43b84271126 0xbc38089090d42 0xd648081dd019e) (w 0xb0c1a58cff10a1 0x140c4754087857a 0x16143c38ae506e6 0x14440d1875f0ade))) (q (q (w 0x28f46588525074a 0x139c482815f010e 0x23fc48582e903fa 0x196432d8655120e) (w 0x1c0448480350d0a 0x21dc44988ab005e 0x77448080cf03e6 0x7040cb81e2805f)) (q (w 0x31142eb40358056 0xac16881e303f6 0xd1a0cdc15f05f2 0xa1a131c5cb0a9a) (w 0x1b2436f86ed0336 0x109c015890d0d3a 0x66e0af86211202 0x32c415e82c310a1)))) (q (q (q (w 0x161c27385110a4a 0xa4e449862105d2 0x178c0a880ab0499 0x13cc150c593149e) (w 0x1a843e187a90526 0x29bc677890907ca 0xac0cd87010c02 0x240421380cf1156)) (q (w 0x140401782f903ba 0x21dc449815f0c42 0x1bb4353419b83e6 0xac486869d0d92) (w 0x1a840c0429385f2 0x8e414987011212 0x18840af819b1216 0x21dc44988ab0056))) (q (q (w 0x240421380cf03e6 0xa120cdc02f03ba 0xb440f181fb188a 0x1b2436f86ed05f2) (w 0x268c015890d0d3a 0x109c48081dd005e 0x22ac44981f310ee 0xbe40ee88930722)) (q (w 0x268c36486ed005e 0x109c480890d0d3a 0x304a149c8ab0056 0x269c2ad8b770066) (w 0xb7601581c1038a 0x15fc4d385eb0619 0x15bc1ea80330cea 0x1e0c0a98b770aba))))) (q (q (q (q (w 0x2d5435686b30d96 0x9e42cf890705ba 0x2364118823705a2 0x1974015884f1206) (w 0x55c0ae890505f2 0x181c33b42798b96 0x3841a2882485bb 0xa0e015828281c3)) (q (w 0x37e37f80df061d 0xa0c16fc29118b1 0x9e401586c90dda 0x1b2436f8bb315fa) (w 0x9e601587c312d6 0xb7c015869d05a5 0x1a7414982791216 0x224c455890d1346))) (q (q (w 0x109c06781f310ee 0x66c01781dd1202 0x293c088890684f3 0x8bc11c890b03fa) (w 0x44415042839126 0x29bc677890707ca 0x21dc45581fd0c02 0x1c0401782f903e6)) (q (w 0x241413c81dd019e 0x1d741c941118336 0x1a8401581808527 0xc145d888248303) (w 0xa8642789030d66 0x16ec2dc83950a69 0x28da169c1c1038a 0x38416986c501be)))) (q (q (q (w 0x1dc43d0829304f6 0xb64148825d0542 0x224c42789031792 0x188c17c83430cba) (w 0x1e1c55187011212 0x2ecc57e828312ee 0x323206fc9050056 0x6740cb844f04ba)) (q (w 0x6040ae815701be 0x1bb414181111216 0x2ecc3648afd1546 0x22ac015884f1206) (w 0xbc213865d1126 0x21dc0cd8623120a 0x1c0448486a103e6 0x24040ee80cf04f2))) (q (q (w 0xf944fb859281bf 0x1414070ca6f19de 0x9e438080df19a6 0xbe40ee80cf1126) (w 0x95c24140df805e 0x25c436f84c90f0e 0x7141828035104a 0xee201ac2f90382)) (q (w 0x28244bf87a504c2 0x98a088c2810dd2 0x44414a875d0136 0x240c0af82fd006a) (w 0x1974449802b109e 0x21dc5b2890b120e 0x240421380cf03e6 0xbc16a86850cfa)))))) (q (q (q (q (q (w 0x196c47f8659120e 0xd645580df0caa 0x28f465883a51435 0xd4486808719de) (w 0x196c32a88ff1216 0x77401782f901be 0x148a017c0cf1156 0x93201ac59f09ee)) (q (w 0x107c2104087864a 0x33e0ce82e08137 0x37e138826d0ce9 0x12b2088c6171215) (w 0x60651e8cb1074a 0x32c467783a51915 0x19c1fa4197947a 0x7062788c268337))) (q (q (w 0x7763c6840d0b79 0x200a0f9cc1d0afd 0x2404017812d0172 0x9b414742579186) (w 0xebc57d426184ce 0x337442842638cb6 0x95c15482af19e2 0x88c6784279805e)) (q (w 0x95c13c835506b2 0x21441a58cdc84f3 0xbc12b82a9055e 0xd64111834a84f7) (w 0x9ee12b827b06aa 0xa0e325864d122d 0x2472149c6491235 0x2d214ac94d0962)))) (q (q (q (w 0x193433340b5835e 0x193414942a18962 0x192c324893c8527 0xdcc2a2864485a7) (w 0x1f6c20687e885ab 0x194c4a542d99622 0x2492149c293123e 0x1a5449342fb8c96)) (q (w 0x116c1d2848685fb 0x30da182c6410c7e 0x2c943fe430d8962 0x2c651430f956e) (w 0x183415f8640868b 0xd2e3008860868f 0xe4e32986571279 0x284a1cac5890b79))) (q (q (w 0x218a1dcc62102be 0x2492110c221044e 0x81c5f043d58cae 0x230403387d68827) (w 0x1fbc25887de883f 0x236c5c588e28843 0x1a94461442f86c2 0x8bc5b844419202)) (q (w 0x23b40718822889f 0x12b6327891e8907 0x12ee40d861b1069 0xe4c48b86511235) (w 0x13de02b81148727 0x140e0058a991921 0x1416003800d197d 0x144e4a3864f116d))))) (q (q (q (q (w 0x13da29ac65511f1 0xcb408944f7865e 0x196c25640ad815a 0x12b655d893e8227) (w 0x15ce2c3832f14dd 0x15fe30f823916e1 0x20ba2c4c127104d 0x4444864593875e)) (q (w 0x102e20587a28223 0x25022daca890f5d 0xa0e141891f0cae 0x175e49d86571231) (w 0x17c647a857111ed 0x17f648286211125 0x2c003800d0eb1 0x199653a89048c67))) (q (q (w 0x2c003800d0ead 0x1ab60ab8c488d4f 0x1ae607280e70d5d 0x218a16ac5cf05a9) (w 0x181431f46e5863e 0x1c7e2ee863e8dff 0xd12391c9e70cc5 0x187c3aa4735838e)) (q (w 0x1dfc003800b001a 0x187c30e88988ee3 0x1e0c49a889e8f07 0x128e0af84a28f07) (w 0x1e8659f86591941 0x2bfc45c86591279 0x121411288628f47 0x19444a04485862e)))) (q (q (q (w 0x1f3e1118b3e8f5f 0x250449d8701127d 0x22a432c88f4909f 0xca419287b690ef) (w 0x247430d88949127 0xca419287a091ff 0x54419282409207 0x24fc32b891c926b)) (q (w 0x24c432b8914927b 0x261e13a85e492e3 0x22f24dcc64f1169 0x251a4e5c6590c96) (w 0x24ea4fbc6a10d2e 0x2532509c8b7033a 0x288250cc8a30c36 0x23bc3f08b5b00ce))) (q (q (w 0x53c0a8822c946f 0x29d61588358948b 0x1f6a41ec83d116d 0x184a544c8f70412) (w 0x15fa55bc0d1196e 0x44c4ef457f8caa 0x2cfc327886a8227 0x1954327894a93bf)) (q (w 0x2be632488b89597 0x1f7a57dcacb117a 0x19c3ee4aff8c9a 0x2bfe57f87ee960b) (w 0x2142588c7b30ec9 0x3372592c3110626 0x87c1a94b398626 0x203c09688ce96cb))))))) (q (q (q (q (q (q (w 0x194c32d88b896cf 0x22b432a891a9173 0x196c3fd48b99172 0x186c4a2491b900a) (w 0x18844054b69913a 0x194c4084b6d8ff2 0x196c4454b77900a 0x1c42a4be1912a)) (q (w 0x2e52609c00d0016 0xd1465d4b958cae 0x200a61bca99183b 0x4ac3e64b0d961a) (w 0x18ca3e6cbf70fe2 0x33725fbcc9d0242 0x4ac3ea4c458652 0x27e04f80ae9893))) (q (q (w 0x316610e82290d4d 0x15d2644c22303ed 0x53c0c1818d0ec6 0xabc4e94575855e) (w 0x23b403387de93a7 0x324410481e69923 0x23f2651c9190fbe 0x4844114cbf8be2)) (q (w 0x12c440a4ccf9002 0x3346210812b100a 0x20c266fcb8715e1 0xbd2675c80f0242) (w 0x1a044004cf181da 0x33ce01588aa8d03 0x33e647e85f10cd1 0x43c08a8461015d)))) (q (q (q (w 0x87410f82d8822b 0x26e64e589b888c3 0x18b2565cacb15f1 0x1f0c4b58bbd0b62) (w 0xc9c1918c1295f3 0x33f64318a4e99f7 0x33bc1d883251126 0x15142434cff8c02)) (q (w 0x34066588a3d08ba 0x33bc243889308b9 0x32c451e8305074a 0xc4c66443058c02) (w 0xb4c3d7894a88bb 0x272c4dc894085a7 0x142c29085e8890f 0x1c7e28b871e8f5f))) (q (q (w 0x252e61e851b129d 0x252c31a828d0cf5 0x10ec3d7871f17aa 0x19ee19386d4851b) (w 0x1b5615488631949 0x1c7e45986191175 0xe9e0a783a7174d 0x4fa3d7c2a91949)) (q (w 0x1efa4a5c0c5019a 0x311a4dcc86b19be 0x7c44c149cb864e 0x318c48489051596) (w 0x250a0f8c90f121a 0x2502482c947170e 0xcda565c8bd033a 0x24144a24337847a))))) (q (q (q (q (w 0x2d961948b64920b 0x2a325eacce11155 0xa342314a8d92ee 0x14f428b83050bc6) (w 0xa363008cb1147a 0x28f2182c3a10481 0x1b021d0c6011536 0x149c54646c18652)) (q (w 0x161c30786c09537 0x8409d460f8652 0x2e141a280a5055e 0x16ac22e8569184e) (w 0x312c12382f3008e 0x197c634445d862e 0x149c4c187bd12ee 0x139232fc40d0c32))) (q (q (w 0x2be64cc89cf15f2 0x309e18b8c671895 0x1c00681390a15 0x13aa09cc00b10c6) (w 0x50c4d982350ae2 0x14c425b86ef054e 0x1ecc551862d0a5e 0x25dc5d98af90f4a)) (q (w 0x204c30b85ed170e 0x1fec40a880f1022 0x2bec40487f30ffe 0xa9e2938ad68287) (w 0xe5630c85270729 0x5ce5f281730b85 0x1cda25bc32714c5 0x33fa275c2b10302)))) (q (q (q (w 0x120423f88611436 0x13ac29e853b0a2e 0xac46588a3d0c02 0x13ae55488aa8903) (w 0x2c8a297c5711779 0x91c3b183370a42 0x31243fd45218b3e 0x1bbe3b289188a63)) (q (w 0x28a2430c0cb1619 0x2b840da49b381d6 0x105406087a69553 0x206601588188f4f) (w 0x98413a86031571 0xd6410e8333047e 0x21843d381db06aa 0x180e0368778847f))) (q (q (w 0x5c66208171155d 0x260a3bcc0cb04f1 0x1de44304aaf8bda 0x2ae428e863e8ef3) (w 0xccc133826104ea 0x98663c8359043a 0x1db401584bd0a11 0x1d544f789e90eb2)) (q (w 0x20cc284883484eb 0x4440a18121106e 0x180c679834f18c6 0x32c280811104ea) (w 0x8a419982671572 0xd541ac82f9043a 0x98406080c704ee 0xd0c430823f0ef2)))))) (q (q (q (q (q (w 0xc2413a414383b6 0x8fe4f789e90eb2 0x98667587bd199d 0x1fd20a1c0b90285) (w 0xac443042758d6e 0x52436a45098286 0x50c06380c1055e 0x2441d1802c8dab)) (q (w 0x1ebc10e802d8116 0x1b408d8289007a 0x50c15782b10daa 0x2a321d1c509018e) (w 0x27bc3ab85270056 0x2e1a36ac7510eda 0x1db44f789e90056 0xac4dc47798eaa))) (q (q (w 0xec08a8327167e 0x3043bc80eb0236 0x26e23bcc0c7189a 0x46c01e802d043a) (w 0x444060823f00da 0x1de440c80c718c6 0xe8c15482af0a12 0x50c14882b10566)) (q (w 0x19c47d41438196 0x64c0f7423f8fda 0x17e0eb805e83df 0x1bca1d1c1db163d) (w 0x2e464d45098176 0x21861118c588ef3 0xb92171c02b05c5 0xac17342e58056)))) (q (q (q (w 0xb8601582e085cf 0x269a40bc02b102d 0x187c51949a78056 0x28ce0158cb49373) (w 0x281a55cc4dd17fd 0xc5c4814a0789b2 0x183e0a8860e9207 0x152a129c0a304a5)) (q (w 0x187c646454b829e 0x8f611e83b495af 0x33a1dac69d0815 0x1a6c15340cf8cb2) (w 0xa2e27d828a854f 0x28820d0c1510341 0x4dc2a9440b8056 0x154e30e8caa89f7))) (q (q (w 0x276a30ec61d0f2d 0xac1be47978c9e 0x18ee015863a86fb 0x1e2a4edc24b193d) (w 0xd041dc478b826a 0x7ce27e81f28773 0x27f2510c02b1791 0x4d45aa49fd8676)) (q (w 0xc3634b830c95c3 0x1062366c02b0d99 0x5340dc44198c42 0x28de0158a368373) (w 0x83243fc69d10fd 0x13c42f1420d8d46 0x1a3e3478ab695f3 0xed255bc02b15ad))))) (q (q (q (q (w 0x1a5c15043b589b6 0x136e26e8b948543 0x13ea067c02b019d 0xc043cb44dd89fe) (w 0x104e351841289f7 0xc320f5c2a903d5 0x1614105430d89b2 0x13663258a048417)) (q (w 0xfd227fc2a910a1 0xdbc5214797881e 0xc441128850940b 0x290e62f835506b2) (w 0xa2401d813b05dd 0x30408d8115003e 0x1e045fb80ed062a 0x9dc52182af0552))) (q (q (w 0xbbe065814318be 0x290e06380c10275 0x16e420b85710fcd 0x21143bc44178b7a) (w 0x31c08d80c100da 0x1de407f86c28ef3 0x5c600581708d87 0x2edc422c0b90f99)) (q (w 0x31c3614ad78286 0x1b0e0a18bb715ae 0x4541ab81cf0459 0xabc07683150182) (w 0x76c3e682b10552 0x50c36182b105de 0x1d6409087f485df 0x31c3bc80ff01f6)))) (q (q (q (w 0x45404483568ef3 0xc54060811b0113 0x50c177877901da 0x32c36182b10552) (w 0x6dc24282f08287 0xc5c19b8c7f03a2 0x72e0e5834485df 0x2dbc19bc8631839)) (q (w 0x31e417782af0552 0xc5c617835506ae 0x3212177c14303b6 0x2e46314485948a) (w 0x2ec411188448d87 0x2e45fb477986b2 0xc9419487798ef2 0x2b5e0a18bb106aa))) (q (q (w 0x1f34195848506ad 0x76c56b82b104f6 0x1de2242c2ef0286 0x183c5d88355064a) (w 0x1b523bcc143090a 0x31c20a8ca70b4a 0xd5c0fd822d0e3a 0x19545fb832b0182)) (q (w 0x2cfc5788c630056 0xabc15482b10d4e 0x121430787790522 0x444177814303b6) (w 0x3744d489a6890b 0x67436486cd0dbe 0x89459f8ca10056 0xd6417c832503f6)))))))) (q (q (q (q (q (q (q (w 0x2142307c35516ca 0x183c15782a914ca 0x44424285970f46 0x5c2088c2ef0286) (w 0x170c0c181730182 0x31e41ac83250652 0x76c17781110566 0x2c1447541118286)) (q (w 0x22a4033879682e3 0x8244d342ef8faa 0x5c43ee89071212 0x71c0db41719156) (w 0x312c1ab8c2f090b 0x88c62b460f862e 0x1de61548c0a8dab 0x33da3cbcbb11089))) (q (q (w 0xa2627980c10512 0x13943a986df02e1 0x12ac14485a505b2 0x8b40e789f9130a) (w 0xac43e6832b06ae 0x183c3618797055e 0x5c60ed81430222 0x2142144c5c106ad)) (q (w 0x1de40b88a6513a6 0x76c307827b0286 0x24320b8c1430222 0x13943a5896b0c62) (w 0x320436084ab0bd6 0x1f341958357045a 0x1e5c14882af0562 0x167c2d0899f05b2)))) (q (q (q (w 0x50c0b885970d86 0x165c22e827b03b6 0x76c0b8859f0b42 0x6020b8c1430222) (w 0x1c041ac8481051a 0x50c08881710566 0x247415389188223 0x4420b8c9150fbe)) (q (w 0x15c449241118196 0x1fac32a87d4851b 0x6de61381b68903 0x183e40686590ff5) (w 0x18c63ea865b0fbd 0x2402361c41513d9 0x12d440e474b8222 0x74c0164797915a))) (q (q (w 0x254c07a813c908b 0x305a4a9cb6105e2 0x21424b5ca8d170e 0x8743df4985855e) (w 0x1b541aa83570552 0x212419187be94cb 0xc442ba813895af 0x2a6465d4139839a)) (q (w 0x31fc64285870396 0x312c0e387ae8397 0x13e45894575848e 0x2c16208840a9533) (w 0x1eba018c5210061 0x2a32290c2470626 0x1ebe4cf8c4f12ca 0x312c1ab81c7186d))))) (q (q (q (q (w 0x248a589c779062e 0x24b44948927155e 0x2a344b58c22955f 0xac51888ae92d7) (w 0xc441898c1e963f 0x20644574b558c26 0x2fdc65748198056 0x8541aa82a916c3)) (q (w 0x2c9610a8b250426 0xd6418982af16c1 0x2c965928b4706ae 0xac41ac8a2506a9) (w 0x28961678053164a 0x168c35389b51941 0x84c0d38c63145e 0xaa40c48c7703f6))) (q (q (w 0xd541ab8c6f0522 0xd0c2d38a25062a 0x13fa4dac74b00a6 0x2aba27fc213042a) (w 0x289657d8b1f0f9a 0x86451287cd1255 0x28962d380b918c6 0xac42d3881903e1)) (q (w 0x260a0f8ca2506b2 0x1efc1f48c750056 0xd541918b3f0d4e 0x7c457d8c6309fe) (w 0x31842d38213042a 0xc9c4c243e983e2 0xfa45a3835706b2 0x1d2c02989b503e2)))) (q (q (q (w 0xfa64b5890483e3 0x274c2ce8b5507ad 0x13fe2ce861287af 0x1d2c0f883d718be) (w 0xd542ba835683e3 0x148401883588aeb 0x7ac3b140318aea 0xc45a9833f1646)) (q (w 0x168c2434031848e 0x7c40188cf283d7 0x31d429384168a43 0x8641098323195e) (w 0xd641aa81fb042a 0x2d1c4228bf6882f 0x1b541ab8075018e 0x1eba2bac7cd0432))) (q (q (w 0x7ec1ac892b0522 0x24944b285710b72 0x1ebe4cf89770f0e 0x2a6c0d38c0510a1) (w 0x105c14882a9055e 0x267c4bb87870686 0x1b5456b41a798c6 0x204c09587ed14ca)) (q (w 0x184c3d78575034e 0x1e9c41b41a78e96 0x4ac09082910fde 0x24b449c88151536) (w 0x267c2d181a7129a 0x1d2c018861303d6 0x69e631852103e2 0x1b544248b470d4d)))))) (q (q (q (q (q (w 0x4ac67587e90432 0x184c0d3880f124e 0x69e3a581f10062 0xd620f5c3271429) (w 0x169c0d382b116e6 0x7c43a580310c26 0x16741d38be48063 0x165c2798247067e)) (q (w 0x7c4018874b09fe 0xc606580310b32 0x5ce2e1818302e5 0x16da0c1c3271985) (w 0x256c31785bd03be 0x184a0d3c52712b2 0x309415241df8b46 0x7c64be89dd05c6))) (q (q (w 0xd4a158c43717b5 0x2c121a9c3270426 0x10ec25044178412 0x14864248cae89ff) (w 0x15d64578a371249 0x24b22e1c6fd06e5 0x72a36ac8890222 0xd5c0868355055e)) (q (w 0x6da0e5c031062e 0x117417980470b42 0xc5c0e582471896 0x1de461b41b78062) (w 0x2c4c18b833d0342 0xc418b81b7067a 0xd5c0868c848343 0xc40d085a3062e)))) (q (q (q (w 0x6945d38c36821b 0x312c2798abf03ea 0x167408685a3048e 0x43601883170342) (w 0x68630980cb0e95 0x30b45f241a5821a 0x1edc43185e4836f 0x195457841cb8d82)) (q (w 0x195449441f5967e 0x195445b433d915e 0x3174428445d9286 0x6940188779142e) (w 0x22bc32c89248dfb 0x10342d48ca68e97 0x186429389771802 0x330c3df86a70056))) (q (q (w 0x317459f88570f42 0x43432e8779142e 0xc40d285a303b6 0x11d405f8c9c821b) (w 0x285c62e88570f7e 0x76c32e810d0ef2 0x43601881a50dfa 0x69237ec0e309b5)) (q (w 0x2c4a086c10d0b3a 0xd5c1aa8c85055e 0x167c0d08779062e 0x4342d38031021a) (w 0x1f5a086c10d0b32 0x4b43fd41a18256 0x8f459141a5914a 0x8f61238bad09e6))))) (q (q (q (q (w 0x3102157c25d13e9 0x140a19fc13f067e 0x140a3bcc2f5063e 0x33920d4c7790352) (w 0x194c47645038642 0x3b43ac477991f2 0x22a23d3c0ff01f6 0x2d5c3e545358a6a)) (q (w 0x1ebe097812d0172 0x2d5c40cc1a10ff9 0x1ebe08687af0172 0x1ebc08680c113d5) (w 0x27bc32d8854908b 0x30405c87f49113 0x1ebe3d78845025a 0xe4a422c4370bcd))) (q (q (w 0x4ec17b48f98b46 0x233432888d0920b 0x229432d88c49287 0x25ae26484a492cb) (w 0x261607d80ff0ed9 0x1eb24cfc4150ed9 0x8f419f426b84d6 0x1e1432c89ee847b)) (q (w 0x29c05485e8867f 0x2a632788fc814f 0x1eb6097812d0f95 0x233446084e900e5) (w 0x5624dac8d1118a 0x181c4224159846a 0x92421f85e8846b 0x21162d084f28493)))) (q (q (q (w 0x129a4e9c19d1465 0x105a1dfc3bf020a 0x40c501441780ce 0x289608f8508942b) (w 0x253a107c20f1555 0x1b8c2f2494f9402 0x1d5a371c64116fe 0x2ca2500c0fb01fe)) (q (w 0x29f45454a339866 0x2d5a51bc35906ae 0x6cc09d4a6581fe 0x2abe2d3861294fb) (w 0x2b5e3fd811f1039 0x2232578c61b1135 0x1a4c4a3430f861e 0x136c48f4b058d36))) (q (q (w 0xf22589c94111fa 0x1bbc48b43c987b6 0x1a4c34a89448ddf 0x23ec30c88f2963f) (w 0x26264c488cc964b 0x18844654b55924a 0x11d45464b61911a 0xc3c46987fd118e)) (q (w 0x23ba187c427148e 0x186c3e946818d02 0x1b7c4d38067047e 0xebc5c584910e82) (w 0x20324d3c4270056 0x2494546c7e70256 0x23fc6488cac96cb 0xac3408b65134e))))))) (q (q (q (q (q (q (w 0x18845c549a7884e 0x24b409788d496cb 0x2c7658e88c496df 0x2d6c1074b739222) (w 0x249c49287e10602 0x2a24205420f918e 0x314c16c861300c2 0x213407584150d9e)) (q (w 0x109c47788f511ee 0x2e561918ad29513 0x2a2606180c91511 0x16ec5d3cc330ec9) (w 0x2eb62b887870f66 0x2f2631085991165 0xdf25f2c11f105d 0xebc21380e30612))) (q (q (w 0x136c16b876497ff 0x1e3c39f87b30ab6 0xac60c899912ee 0xb5e21385710d2a) (w 0x30065b6812d16c1 0x301646283010ddd 0x30142068b810f75 0x329a3ddc4271232)) (q (w 0x1f6c4248b951912 0x1bba5c0c8010256 0x2bc449f46ef9466 0x21246448ca09467) (w 0x2e54406812b0fce 0xebc52984da95e3 0x2ca2529c77313ba 0x32454e4ba7974e)))) (q (q (q (w 0x305e05d81a49817 0x109c015844f144d 0x2bf45878ab2889f 0x2ffa60ccbb30852) (w 0xdbc2674bff833a 0x1a2c4604c1d86da 0x3044248468b91de 0xebc0ce80cf0aba)) (q (w 0x109c3b989dd12fa 0x263e4c7892492fb 0x17ac05d86e31349 0x2e2c3d986670196) (w 0x1e12608c02b12fa 0x4b420a880d016e 0x10a46088925131e 0x12ac25c859917b6))) (q (q (w 0x30c60e84d30226 0x1674309868b13c6 0x263e2138301059e 0x2444608c0bb1639) (w 0x2d924c7c98f183f 0x2ec3fe4b658852 0xac60c8b8c9847 0x232a60cc427059e)) (q (w 0x223460c86210b32 0x231c1d7819d0196 0x184c4c788c5119a 0x30c16781130b3a) (w 0x263e213868b13c6 0x201a612c0c90275 0x2ec3d6c7ad1342 0x309e1d7837c9343))))) (q (q (q (q (w 0x308a4c7c597131d 0x2d1a616c4271982 0x2d444d38b2303f6 0x184c0898a5b021a) (w 0x269e21384f3059e 0x2c64e86b7195d 0x269c5ca8cb9000e 0x167425b80c30176)) (q (w 0x21c24d3c5970b32 0x269c11485c90176 0x10a426783e107ce 0x16542798bdb14d2) (w 0x263c25b85990b2e 0x165660e84d30956 0x23f45ed8b651271 0x250406588a30b32))) (q (q (w 0x247c60e802b0956 0x263e2cb859513c6 0x1fba4d3cb6f0fdd 0x109c47e876b0336) (w 0x24c0c7886a8337 0x66c114883b168e 0xf841f3873d0e56 0x10a41d784cf0922)) (q (w 0x13cc5ed894114d2 0x12dc2cc85970c26 0x23f448f898f0b3a 0x44c2558595125a) (w 0x109c60e84d3059e 0x188436d81e88337 0x301a2cac42702be 0x139c1e946db8c32)))) (q (q (q (w 0x62c2bb87d28ed7 0x109c0a183d68317 0x330c1148b4687af 0xf5c0c586210fca) (w 0x32ba0c5ccb9096e 0x263e65c84b7172a 0x8a42e4873710e1 0x1cde1f383e507c2)) (q (w 0x26da438c54117bd 0x179c5f786410146 0x33e25b7c45508be 0x23325efc8c10602) (w 0x1cec22784db0602 0x301e213802b1766 0x233416bc3af05ad 0x32c4484c33919e))) (q (q (w 0x109c39c4c378c36 0x113c6038acc8e73 0x234c30c88ca959b 0x249c05d8b66980f) (w 0x832620c571187b 0x217c49d893f076a 0x2c7c33484fd124a 0x30cc18086691882)) (q (w 0x28744e78bdf085e 0x1b245d989990e12 0x2c7c16781130056 0x30dc47d420d884e) (w 0x29441ba8ab8885f 0x1d9421487b308d2 0x28cc42fc40d0e72 0x30de58f8a4916d2)))))) (q (q (q (q (q (w 0x10bc18084ab0196 0x291a217c4ab041a 0x12ac106842f0196 0x1e34312805a841b) (w 0x1eec3d987b912ee 0x2464602891d122e 0x12ac106891111da 0x2c7c16781130056)) (q (w 0x113a106c4270336 0x2a22217c30901c6 0x2f344074625859e 0x227460c80bb05b6) (w 0xb5c26d8927128a 0x2c7c5d9873b075e 0xb5e21380c30056 0x3304544c0bb1019))) (q (q (w 0x249449d893f081a 0x26644e7810d05ae 0x1894213802b163e 0x2aba16bc2cf0226) (w 0x23bc5928a0d0286 0xa2a5e6c427163e 0xe5c0bf887f10ce 0x1ecc27285b71652)) (q (w 0x15c452987470f0e 0xc0c183840d0a02 0x29244d28b691466 0x109c58f810d186e) (w 0x12ac26982d7179a 0x8340cd82cf0226 0x14bc314848c85af 0x18a6213840d0f7a)))) (q (q (q (w 0x18640a18aaf1229 0x245c488862911fe 0xb5c4768919123a 0x44c01584ab041a) (w 0x109c0cd8b1f059e 0xb5e42583b6841b 0x248c42d83b50859 0x225c0b18a66876f)) (q (w 0x5141da83770d72 0xedc293895b085a 0x10a4248835f05ae 0x13f407380cb17b6) (w 0x109c2bc857b0bf2 0x231c2068c2c828b 0x30f40a2825f1182 0x1c2422786690cce))) (q (q (w 0x2ecc50e873b0d92 0x1f0c3d48999139e 0x1ed212fc4270056 0x2b9423689f50cc2) (w 0x149c20687bd076a 0x22fc46788cb118e 0xc0418188431182 0x273c3c387a504be)) (q (w 0x109c015899912ee 0xb5e06589a484bf 0x2c7c167811304be 0x4b405d881284bf) (w 0x167c12f892b11a6 0x15340cd84ab183a 0x10fc126425f841a 0x105416c84e4876f))))) (q (q (q (q (w 0x109c493875712d2 0xde40b18016889f 0x2e644488801004a 0x5e0a088f30be6) (w 0x9649189670f79 0x50614e815b0509 0x50444b82590cbd 0x5142fb8017004a)) (q (w 0x1bb4334866709fa 0x2ecc50e873b0d92 0x1f0c3d48999139e 0x2ec07280e70056) (w 0x10545a44017884e 0x45451d814b004b 0x2ec227801705f2 0x153408d8061003e))) (q (q (w 0x3740868999139e 0x2f6c21484910926 0xac58f8bb30e76 0x133c1e883e7084e) (w 0x12ac5ed843f08aa 0x167c60e84d304be 0xb3c089819b041a 0x11cc1bd83aa802f)) (q (w 0x18440983f708de 0x374072811b0176 0x2f6c21484930922 0x24dc47d892f10ce) (w 0x251420687bd084e 0x1cb400b892b11f6 0x12ac5d989990e76 0x2c7c16781130056)))) (q (q (q (w 0x66c106859f183a 0x4344d24017884e 0x2c7c12f859f002e 0x5e213820d0336) (w 0x27d4333825d0c5d 0x13b42888179085a 0x16f42368a350d96 0x103432f8ae5076a)) (q (w 0x1e943d484091222 0x1f0c50e89cf0f0e 0x12ac5d9899912ee 0xb3c089802b0b96) (w 0x214c48988db0a9a 0x167c48a852711da 0x66c48c8b1f041a 0x18642138017123a))) (q (q (w 0x5c48e859f122a 0x310449d4017841a 0x109c5d98a1d0cd2 0x24940968a888283) (w 0xc0433481410ae2 0xac5d98a1d1866 0x2ecc50e8bdf084e 0xb3c089802b0956)) (q (w 0x5062cf84270336 0x287433385eb1655 0x516213802b1766 0x56e30280bb0229) (w 0xf9c0a282f91656 0x115424984cf01ba 0x12ac0618bdb0852 0xb3c0898bb30e76))))))))) (q (q (q (q (q (q (q (q (w 0x50460e84d30056 0x506213819b002e 0x5163b2897d0f65 0xb3c49d8a13184d) (w 0x7743dc4163884e 0x14942b88667124a 0x190432289610bd6 0x5e6103863b0522)) (q (w 0x81c27d829112c1 0x7762f888f71182 0x2494333840d18d9 0x1c1c4be8a1d0f1a) (w 0x81c0bc87030e0a 0xb3c2d38613187a 0x5144664179884e 0x184c0ee8179119e))) (q (q (w 0x5e621382cf0b4e 0x80c0eec3970515 0x1e1c59484e50b6e 0x15c4529840d0e8e) (w 0x230446788cd118e 0xc0418183071086 0xb3c2d3861302f2 0x5e621385010c46)) (q (w 0x139402d817f03b9 0x10343a387871652 0x2334463857114a6 0xc1c42188c1119e) (w 0x5fe21383010606 0x167c167811302f1 0x5e600b819b0956 0x77647986211121)))) (q (q (q (w 0x80e49886211135 0x2162106c30116c1 0x1c8c26d425d8146 0x724554425f8ae2) (w 0x80c2b685a302b6 0x12440adc0dd075e 0x199c3d989dd0926 0xb3c25585eb0bb6)) (q (w 0x44c59584270852 0x30c00b819b059e 0x133c1ed83e707ca 0x32c0ee8bdb08aa) (w 0x5040bc84d3183a 0x5e40a080cb041a 0x1d944f384da8283 0x1a5434c88ce82f3))) (q (q (w 0x18f20a0c19b0282 0x83622f8a690a2e 0x7ac13985710d4d 0x1792139c2c30b56) (w 0x2fbc31e8b510a2e 0x21241628a8c8517 0x25f44928ca116c6 0x1d5a183c6670f66)) (q (w 0x3ac064878504be 0xd54162811501ba 0xa2c2f5830705f2 0x184c31284cf07ce) (w 0x171c2d3859f041a 0x30c16781130956 0x83621384d3172a 0x124c248815b03b9))))) (q (q (q (q (w 0xac25589dd12ee 0x109c2ed8429059e 0x9cc39a856c82b7 0xbe41aa83570586) (w 0x56c3d986670cc6 0x176c1ad83e507ce 0x32c5ed85eb099e 0x2e541068b2b16de)) (q (w 0x12ac06184d3183a 0x5040cd82cf0226 0x146c00a4141802e 0x178a00ac63d0516) (w 0xeda0adc63d0a32 0x19042f185e5057a 0x188444e420d97de 0x2cc40fb42739266))) (q (q (w 0x18843e9428b8586 0x50434b82fc860f 0x56c23441418336 0xd6e0a08c1e82b7) (w 0x73c16280eb0229 0xd5c1aa88551826 0x33ec06180c9172a 0x134c00b835b0b8e)) (q (w 0x71c5f843798282 0x33ec609835703d6 0x134c5ed85db0516 0x66c59586050282) (w 0x2dbc26783db07ca 0x5c1ad8c1d06f2 0x109c63d4017859e 0x66e09588148283)))) (q (q (q (w 0x27a420a87ef0176 0x134c49680c30192 0x2c144a64017802e 0xde622d8a3886b7) (w 0x23021d5c017183a 0x10b647784098d0e 0x203a146c28d124d 0x19a4146812d0f7a)) (q (w 0x113e2138bb3143a 0x51649381451249 0x26244be8b1116cd 0x24420bfc17f028a) (w 0x1d45bd446f8f76 0x249c107892502f2 0x11bc0bf8aae80eb 0x188c23f8599085a))) (q (q (w 0x12ac280859f0756 0x5c23582cf0226 0x24ca0bfc42713c6 0x1aec067420f8c32) (w 0x1794214822f0922 0x1ecc33385eb0bc6 0x249418083af12fa 0x2e2a067c427118e)) (q (w 0xc3440685eb0e86 0x32c600430d825a 0xac180830d08df 0x2e32186c4f3019e) (w 0x17ac2f1842908de 0xac4be87b30cce 0x9a404f4473875e 0x10a43eb8ccd0bd2)))))) (q (q (q (q (q (w 0x2b345c5812b01ba 0x44c4f180cf0056 0x27e46687fd059e 0x27c31080cb1119) (w 0x2334465847305f2 0x167430980cf061a 0x44c279842d13c6 0x184a04fc427059e)) (q (w 0x231c067830100ea 0x113a03ac427059e 0xac255830108de 0x30ca067c47f08d6) (w 0x27c03a80cf08de 0x10b44f1845b09a6 0xeac23f817f09e6 0x12ac1678113002e))) (q (q (w 0x5c1d5847f16e6 0x27e065898080eb 0x25dc31080cb112d 0x81c04f863b0e06) (w 0x165c49385a30c26 0xac46389230602 0x27e21389e3059e 0x165c5b3846f0f79)) (q (w 0x11fc216802b013e 0x1d4255811308d6 0xb3c00b817f0756 0xb0c290857480eb) (w 0xbe41ab835503f6 0x249c47782cf028a 0x8540fb409f931e 0x27c30981eb195e)))) (q (q (q (w 0x109c1678a39172a 0x109c0868a48813f 0x116c255809e819f 0x134c16781131222) (w 0x16644d2409f983a 0x5fe033800e828b 0x1c0ce877f0b2a 0x184c1eb8cc31942)) (q (w 0x167425b800d0016 0xac2cc87371972 0x62006c427059e 0x7ae43080199912) (w 0x1ef44e784e505b2 0x1fa2134c4271332 0x2e54407812b03d6 0x98e2b8826283d7))) (q (q (w 0x13943a3877315e2 0xc062138697081a 0x80c2b88a530ec9 0x287418086130b4e) (w 0x103427287470e92 0x109c34b82cf03d6 0x2e0400682690196 0xf8401584ab172a)) (q (w 0x11ac089869707ce 0x116c2678c1d09a6 0x7ae23f82cf013e 0x1d243c68a1d0ddd) (w 0x246420684e50e9a 0x44c2558b95001a 0x109c48b8697059e 0x27c1d581eb11da))))) (q (q (q (q (w 0x116c26784d308d6 0x179a04fc075002e 0x17ac23180c316a2 0x2ecc50e82cf0cce) (w 0x10620f5c4270056 0x7ec14881e305a2 0x7ac17c835706aa 0x57c36486df0dda)) (q (w 0x184c01588970c42 0x1a540658427059e 0x248c4c785a3124e 0x167c51c82cf0226) (w 0x116c2698c1d013e 0x80e03a84ab002e 0xd5c1618461194d 0x273c17c84e506aa))) (q (q (w 0xac0ee899903d6 0x7ae213869708d6 0x2e5464488491985 0x62180c7e505a3) (w 0xc0431087d31106 0x7ac1348b6d0256 0x2e5423f846b0056 0x184c21386970222)) (q (w 0x109c16785a30b2e 0x28e4101811307ce 0x307426783e10b3e 0x12ac00b845b09a6) (w 0x661678075013e 0x2e2a03ac3af1695 0x13cc30c86150852 0x27e4a0894d1272)))) (q (q (q (w 0x251c0658a190f79 0xb3c089802b0b32 0xac04f892d11fa 0x27e4f1891f11fa) (w 0x18643de8597128d 0x253404f859f1272 0xb3c089802b0956 0x116c49688fd08d6)) (q (w 0x205204fc019002e 0x235404f847f025a 0x27e00b8019125a 0x46c4ee80dd1625) (w 0x1f2427280610e8e 0x2e540068947081a 0xebc16781130956 0x109c47e891f1282))) (q (q (w 0x1cdc09587ee801b 0x11ac00681eb93ee 0x228a006c47f102a 0x165c13486d50c42) (w 0x23f44968b950b46 0x11ac01584ab084e 0x24b40f583e712ba 0x342cf8939102a)) (q (w 0x133c04f83ab08fe 0x642698c1d125a 0xb3c089801708b6 0x2e2c152882e801b) (w 0x2aca00bc4270056 0x5a00cc0c30196 0x109c0158bb30e76 0xbfc30c8834802f))))))) (q (q (q (q (q (q (w 0x335c467409f945a 0x49c25d41eb94b2 0x9a65248a470407 0x231441381271221) (w 0x2d5416b8b8a861b 0x2ec52f84ab16e6 0xf5e21483ab8d16 0xac2cc84f30032)) (q (w 0x2b044774419859e 0x118637e8828889f 0x67407182ff06f9 0x109c49288291966) (w 0x20c44ab882888e7 0x136c23480e306ea 0x5c39d872d0852 0xebc0158bb31332))) (q (q (w 0x2ec5aa4017884e 0x9a4186801709db 0xb3c4cd844f0196 0x281c411444f94be) (w 0x113a27dc8ef11da 0x13b2227c4190956 0x204a276c4ab1716 0x139405d82590c36)) (q (w 0xebc09681410e8e 0x291c5198a49081a 0x12ac27680cb16d2 0x132c2e1842914be) (w 0x109c015868b099a 0x1064167899b183e 0xeaa12cc00d089e 0x13cc00c84290056)))) (q (q (q (w 0x17a212cc2cf04b2 0x248a1d5cab30146 0x251220cc6190b32 0xb3c04f420f841e) (w 0x113e1b68532813f 0x20a449186db0549 0x109c32d802b1256 0xe541f78a6689db)) (q (w 0x225c10383b902be 0xb3c2d180cb0c26 0xac30c87c30f52 0x248c2cb8927084e) (w 0x23bc49588c70b3e 0x7aa1f7c65b04b2 0xfbc48844fd8b2e 0x16f21f7c25909fa))) (q (q (w 0x149c2368ae50afa 0x20b41da840d0f7a 0x20d441588211062 0x1e1c39f82a509f6) (w 0x196c4bb89990e8e 0x231228dc4270056 0xf4428d85218b12 0x2694214845509a2)) (q (w 0x167c22780cb17b6 0x153432e84ab0b2e 0xfbc006825909fa 0x15d6103834c8a67) (w 0x26842bcc4150a11 0x14ce1f78533025a 0x233c29380bb061d 0x32c29988cb11a6))))) (q (q (q (q (w 0x165c2cf84fd0cb6 0xfbc608802b04b2 0x5841368ae884b3 0x28f406589b7046a) (w 0xb3c061860116fe 0x2162187c00d04b2 0x13cc63585e5087e 0xb3c1878c8b0a76)) (q (w 0x964300863d147a 0x165c595430f801a 0xfbe2cf8601089e 0x13f635086a5119d) (w 0x14ce3d68819118d 0x9bc075810f009e 0xba4164813f065a 0x10fc05d80cb0192))) (q (q (w 0x15ee3108896865b 0x167c635832d07dd 0x18f45bf8a3d061e 0x96600682590c02) (w 0xc94187c0cb0499 0x10fc2f28c9902c2 0xb3c2cc84f30bc6 0x5a196c00d04b2)) (q (w 0x297449288ef1492 0x11a428f8018802f 0x5e3e680168033 0x2d3c00b87cd1221) (w 0x9342f2813f0176 0x5841f083e7064a 0x32400c845509a2 0x434167899b0956)))) (q (q (q (w 0x5e21380c314ba 0x32642f2808702c1 0xb3c061801709e6 0xcb42138a5d021a) (w 0x178a00bc00d04b2 0x169c2798bd9076e 0x21e2e184f28033 0xa2200bc44f002d)) (q (w 0xcac33a82898656 0xcb600b800d04b2 0xcac1dbc30506ad 0x3412c832d002e) (w 0x23bc34e88fa802f 0x15245f485c8865b 0x32bc34e87be87df 0x162605d86e68afb))) (q (q (w 0x182435f82590196 0xeaa00bc00d002e 0x1a744924087810e 0xb3c309819d095a) (w 0x1a7448845b7884e 0x146c27645c3923a 0x265c651451b94ba 0x2d3c576417182e2)) (q (w 0x24540af81710176 0xf9c28d8911112a 0x115426883d107c2 0x167c4d28bdb0852) (w 0xac2558597089e 0x168c309854d0cba 0xb3c0068259002e 0x9409f4171884e)))))) (q (q (q (q (q (w 0xeac19580c30b12 0x5c42cb82cf179e 0x5c00682590b46 0x37c2af8abe804b) (w 0xcac5d8858916a2 0x5c0b88025087e 0x96167800d04b2 0x94086859714b9)) (q (w 0x5e2138259002e 0x14ec28c8b4506e5 0x1b0453784f307ca 0x83415e87b71126) (w 0x180451e863d16fe 0x341678259002e 0x9623988c6802f 0x5c22d844f1471))) (q (q (w 0x2fe05f826882e3 0x184c2f1819d161d 0x2bf42ce84290bd6 0xac5d98b8b12f6) (w 0x32cc477865b059e 0xa8c20c8427124a 0x24ac4638479100e 0x133400b846b0956)) (q (w 0x836006817114be 0x157421484e70755 0x67420483af1716 0x12ac167847916aa) (w 0xac32d8bb315fa 0x167430980cb084e 0x13342138a5f059e 0x166423c846e84b3)))) (q (q (q (w 0x341068259099a 0x2c72106c171002e 0x83412cc91108f2 0x340b884cd0b2e) (w 0x1184477420d802e 0x12ac5d9873b124a 0x9a6213865b0056 0x184c20cc5a71245)) (q (w 0x12ac49580250c32 0x9a61348427059e 0x1ef446781271061 0x2fe05f84619582) (w 0x11be4668127105d 0xac25580bf04d1 0x122410681eb08d6 0x196c00b845b089e))) (q (q (w 0x260c5d28b70817f 0x38c17f84290c32 0x20a449384ed1246 0x7ac015892b118e) (w 0x20d2134c4270cb6 0x49c1a685bd0c4e 0x1e342d18613040e 0x13943a9874d0e12)) (q (w 0x83c592809f081a 0x167c1348461180e 0xac255865b017e 0xb3c10681eb08d6) (w 0x27e1868427002e 0x32c117870b112d 0x25ec21485eb0bce 0x196c01584ab1716))))) (q (q (q (q (w 0x2fe213892511de 0xa8c05f80cb1491 0x2a6a05fc92b100e 0x2fc2cf89230c32) (w 0x249c23c88070546 0x11ac015892b118e 0x133410681eb002e 0x109c32d800d013e)) (q (w 0x2d9c3de8408817f 0x1572107c46b08f2 0x1b4435581530266 0x4c38c80e701ca) (w 0x255c1bf84db06ba 0x1d1c52889dd0ee6 0xebc20687c909ca 0x28cc5068b690a02))) (q (q (w 0x32c213865b134a 0x172c2558489071e 0x11e40f5845b08d6 0x5c01584ab041e) (w 0x3404f84cd041a 0xb5a009c0bf0cb6 0x2fc009820f0b3e 0x5c01584ab0cb6)) (q (w 0x3404f84cd041a 0x3404f84cd04b2 0x37c3734013802e 0x27e1958bb10512) (w 0x4c00681710196 0x5c400684cd08f2 0x182418240bf802e 0x43419583570dce)))) (q (q (q (w 0x133423c80bf14ba 0x34009801702e2 0x157c2f240bf884e 0x1b9c30480df04ca) (w 0x434072c32b1762 0x165c23c842714ba 0x3405f8171099a 0x293a009c013002e)) (q (w 0x184c171822f14ee 0xdf43a0819d0d7a 0x20a465980e309b6 0xb3c4cd88ef124a) (w 0x10fc18740bf884e 0x13cc52785e304ce 0x18040b082cf0b32 0x5c009845b001a))) (q (q (w 0x25f424182e482e3 0x6743a987470d7a 0x2b042068b6683d7 0x83621384fd09ca) (w 0xb3c4cd81eb08dd 0x12442c984fa841f 0x13cc2f18429054a 0x277410786130b4e)) (q (w 0x11ac0b8820d0e8e 0x2fc167899b08fe 0x180422d816105f2 0x12ac00680170026) (w 0x38c0f84171884e 0x1d1c0f5882f03e3 0x7ae21382cf1336 0x333c272840d19d5)))))))) (q (q (q (q (q (q (w 0x38c0b1420f884e 0x83c35088f71062 0x13cc1d0416383d6 0x24d400c85a70566) (w 0x184c00cc6010e02 0x2fc0b8870102c6 0x11fc23582cf0956 0x180422d816105f2)) (q (w 0x109c00b8013001a 0x20140908826817f 0x2fc488847f02c7 0x3464580170026) (w 0x2fe00b801308f6 0x5c6414811f118d 0x7c20f5c47f100e 0x207a0f8c4270cb6))) (q (q (w 0x1d1c0f887f1025a 0x11ac0f58597041a 0x7ae17c847f0c02 0x32bc161818106b1) (w 0x7c630086c10e02 0x7c43e68c8917ed 0x18040f586c1064a 0x58c48841eb88fe)) (q (w 0x12ac2cf816103d6 0x11fc006860108b6 0x322c05f80170026 0x3400b801308f6) (w 0x253434f88d4801b 0x17ac442401394aa 0x2ecc2978b8b15fa 0x172200bc427075e)))) (q (q (q (w 0xf4a05fc54917a6 0xd6a0b1c4690a3e 0x57c3e941eb963e 0x1e402641f18fca) (w 0xe605a8038809b 0x4ea106c9ab135d 0x312c2e8804701e2 0x96660b88ae841f)) (q (w 0x10542994269801a 0x32460a82f7153a 0x2ec08d8a03063a 0x134c134859d01da) (w 0x2e2c0658cb68513 0x1c7c53486150852 0x22ec349859909e6 0x22a445a88bd0c26))) (q (q (w 0x109c2ce800d0956 0xa8e26982890e2a 0x32dc1778bc913a1 0x1a5c0a187371116) (w 0x184c1d788af099e 0xa0c45488b5117a 0x15ec49142a5884e 0x23bc34b88fc85af)) (q (w 0x29a438a82a485ff 0x342ce859909e6 0xa8e14484d30546 0xa8c152c7151159) (w 0xa26269800d0512 0x1d43318b9b09b9 0x27743c6878f0f66 0x1ce4248830b0e7a))))) (q (q (q (q (w 0xa8e2138571075e 0x1e1c3d9887f00b5 0x15c43bd8773139e 0x1d2185c427081a) (w 0x10a4457830b0ed6 0x229445b88bb0546 0x12ac45488b5117a 0x83a151c0130a02)) (q (w 0xc2e0668b9d0d7e 0xc7417b8c150235 0x58c2f08bfd0216 0xa0c14482a30b4e) (w 0x5a0b1c00d09a6 0x24b449289271492 0x233c5238016861b 0xc3e00988d5119a))) (q (q (w 0x58e60e837902c5 0x1eb409684150fe9 0x324216830d061e 0x24ea009c0130176) (w 0x25cc009430d881a 0x29a430a843f0616 0x12ac15185a702c6 0xa2414184d3001a)) (q (w 0x1e1c1a48b288027 0x1d920b1c40d0ee6 0x24944938075150e 0x3b402642a3925a) (w 0x23d42f88558809b 0x4ec178430b91fa 0xe4187c9ab01e2 0x58c5554039816a)))) (q (q (q (w 0x184c03a8207081a 0x22f445288b7115e 0x2d621388a9116a 0xbc417a80f51355) (w 0x4fc07a811482c7 0xd24078885c8693 0xfdc1d7830c81e3 0x3c2186c42707f2)) (q (w 0x2c41f3847f06ce 0x139c05a8bf50192 0xa2426980130b4e 0x24b2078c4ab001a) (w 0x17845fe428d851a 0x169c27380b501e2 0x12ac006828909a6 0xb64096857881e3))) (q (q (w 0x23dc43a82071556 0x23bc47e88c111ea 0x233442f88ce8693 0x1cbc384834d134e) (w 0x190c1ba8291061a 0xe8c2f085dd08d2 0x18460a841505ee 0x278c061811b027e)) (q (w 0x109c00084e70546 0x2d41a4853d12e6 0xc3625584e7001a 0x91c6478169051d) (w 0x139c05a830d051f 0x2332186c4ab001a 0x30241d7827d069a 0x29444bb81e707ea)))))) (q (q (q (q (q (w 0x1d4c3a387090dbe 0x10541d182d909ca 0x30c08d813f00c2 0x10b415182f9084e) (w 0xa0c186846b08fe 0x408582f913c6 0xc643db828f12e6 0x139c05a80f1063a)) (q (w 0x12ac006828909a6 0x2d621385a70026 0x42c05a801f0235 0x50205ac4d301e2) (w 0x2ca43c381a508fe 0x184c1d78207081a 0x22f445288b7115e 0x3c621388a9116a))) (q (q (w 0x12ac67282f90691 0x9f607a830e8283 0xa3e2558ce501e1 0x2352151c9a1118d) (w 0x1eb45b38b5510be 0xbdc4d584150546 0x278c05d811b182a 0x148a151c31d05f2)) (q (w 0xe2400389cd0a7a 0x42c18e82a30006 0x3c443e8141051e 0x9f410641418956) (w 0x9f40048114851f 0x9f623f887d051e 0x9f400280ed0229 0x1623f887d07ce)))) (q (q (q (w 0x1b5c50e8667134d 0x17ac291815503ce 0x2c2f183a30a7a 0x1842328463082a) (w 0x278c141811b041a 0x25cc213800110fa 0xa3e2318b8484fb 0x1c29e816b0a45)) (q (w 0xc74147827d0712 0x50400282f90216 0x29a426780f110fa 0x12ac00985a7016a) (w 0xa2414184d3001a 0x1e47f8628800b 0x5a002c005183d 0x184c4458cb70c36))) (q (q (w 0x22d445e88b71176 0x50c21381eb1152 0x109c0f588af0c26 0x1426985a70e2a) (w 0x12ac00682830512 0x50c61080068027 0x247448885a710f2 0x23b448f89171232)) (q (w 0xa0c25581eb0026 0x1e21380050512 0x1e1c4248a5105dd 0x7ec0c48b29167e) (w 0x10345ca835706aa 0x20f2009c4271152 0xc9c5558b3f1912 0x14c5ca801305f2))))) (q (q (w 0x22bc1d7840d0b4e 0x22a445a88bd116e 0x1c15284ab0e2a 0xa24269800d000a) (w 0x1e3402d88ae800b 0xebc29384910e7a 0x22f445b88bb1166 0x109c25588a9116a)) (w 0xf 0x0 0x0 0x0))))))
set_option maxRecDepth 65536 in
private def delta2 : List (Nat × Nat) := [(0,95663820357678),(2,623995230677489926792181113038),(3,2810231495004430613703205671662611019873271866),(5,98967590600843),(6,8966113035201688485947),(7,657604719695413264),(8,74960522101592658407694488),(10,616567893005273939377871397050),(11,330775730830688038633892139845087767683134),(12,5132066197314314336353701993070767),(14,7674741834561635860620),(16,1094477526137757831),(18,38884340952091715727323499618055446575),(21,516155),(22,53198934853679317580349574),(23,14362820790),(24,9298276011972355948638),(26,1089998668676251814),(28,8965964399368870273158),(31,9187577560622870315190),(38,61057653761045744510402699),(42,851282596369686674),(46,76472675504789025985822864),(47,130302598029450),(57,109412288162616967747461162),(58,109412398870107956041179215),(65,626472924476854018960980017339),(67,4929204954915668785008088809160886),(68,3914970573366998548740554527744143),(76,6494033123002691993736),(77,132505379938449),(78,66498705311953524133896332),(79,76473708761159480521236632),(83,133605830647955),(84,1135020364050055227),(86,9335043392731394293913),(88,136903762043084),(95,74962293209714411527741616),(103,1116998819050872928),(104,12550848575),(106,14161338506),(108,1053942376617959478),(109,869295894763380881),(111,139104060121269),(112,76473745663680669208289468),(114,626472622245394597958149972120),(116,75264635322574957832405161),(121,1094495670428213395),(123,1058466873409249419),(134,1116998822741934174),(136,7121267441558950232111),(137,138553096355963),(138,56826155056903920744022156),(156,76171513983568989845381297),(157,94018043199622),(158,98416089710726),(159,124804368777350),(161,76169447903163196956721199),(162,136355616571511),(163,92918531571846),(164,95117554827398),(165,99515601338502),(169,194621209362531),(172,156547004622481810268906287430199360503818),(173,75264635376620353927962834),(176,9335151499467107565724),(177,8965964399368534728838),(178,8929215044004330766538),(184,105563586035737),(185,599232499111769452597506089134),(186,55919534564749182701256838),(188,309519165923766794971609792538),(189,13282196230454150496295),(190,819741454247182390),(191,44131105699797614385815567),(192,76473745663680668939780273),(193,69520355922332926327627878),(194,833262149740863630),(197,41875732783972778553736966913439571984),(203,9335174031207529119901),(205,1134990677303369745),(208,864770299802419225),(209,9335174031210750632136),(210,864793393237860410),(211,34349392301698367826761892087960688742586007355439),(212,9334894775043940892811),(218,837765199746654346),(219,8486331036855090684078),(220,8633913997743332073614),(222,13892796561),(223,309519165923820841466545766479),(224,9335147005214604058805),(229,76473561196237180582133928),(236,12322934001327489499150),(238,1035941176207663182),(239,129205099282478),(246,981890284097585215),(247,128103306305670),(248,8486322008206566809616),(249,307042983687456028022492430370),(250,8929061900173704495227),(251,136902151110825),(254,9335174031210683621558),(256,1139544860841803964),(257,9150404801462012747841),(258,9335174031209609765079),(261,626468692609219500911581560987),(262,73450877460084016599351430),(263,8965964399369407144070),(264,1094477525197996179),(272,1085466478256726161),(282,1139544310817661106),(286,5111781311830436381587432015020166),(287,9150512881256066572303),(288,9335151511563211866284),(292,1094498968694874259),(294,837769598330101906),(295,1089973376620331187),(296,1089971177462849682),(297,12617998483),(299,14362869946),(300,118210386411578),(301,61816606602597945616106508825641254994),(302,12483764403),(303,21270183535851543029111614094478794778),(304,39881018436209064370942578692989845566),(305,896306371543924372040243961903),(308,73450397984372232077967546),(309,139102986346675),(313,1080990366620901488),(314,5608467803127399104609),(316,117660227707025),(317,139102583734417),(321,138554170359931),(324,623995230935757854622996947150),(325,136903694753961),(326,1135039063197065312),(327,8966135553199959400631),(329,138554707230843),(330,9298276025712023183453),(336,14020088509750865256508),(339,111225640025575111036100625),(343,20771479616320841815933116225465679906),(344,73450730016758360065032392),(360,9187514482735061278822),(361,138554707361915),(362,626472924366146531820909822121),(363,126456051982432),(364,1080977169931051089),(366,1139544311153205436),(367,12952510521),(368,11585104750433446281258),(369,11585104750433446281242),(370,11585104750433446215706),(371,11585104749883086422042),(372,9335174031210683580598),(381,128651250065504),(382,131950053400672),(383,138552290582606),(384,9187514482735060926480),(386,9335151511563211866289),(387,819734305005428752),(389,7342856270845887706040300701597738),(406,136353267327054),(411,9334921798841533825192),(412,128657558978707),(414,133053390217312),(415,8633913976300372017275),(418,98967590625448),(419,1139547609419391129),(421,76473745663672971553325268),(423,138553096110173),(425,869295894897729693),(435,1121529911972421813),(436,1053958323832209555),(437,76473745663681218024734920),(451,1040450275608510671),(453,4908912642396202648349303235002568),(456,767581161964239406854509576230),(457,133056612221051),(458,2596450523211174918477958479331376),(460,1094495120404390089),(461,1094502817254269129),(462,9335174027361318961352),(467,623996742166819333808791634089),(469,1094498968359354550),(470,1139539913106481325),(472,139104597278893),(473,1139547609687875765),(474,12987052816778924777545),(475,9335151511563211907260),(476,316949526095008244352936173582),(479,990912328303599755),(480,11677384750),(481,1121530463204548777),(482,986399382491603098),(484,1053963823470985419),(490,128651115626587),(491,41210814522698865817454663310543159358),(500,23021416409799551443590725019724396808876212076600),(503,614091105973980459235259416752),(515,1139547609419415733),(517,309519165923712734181814820878),(521,111225344855148633803726895),(522,10537279627),(523,37783101309046414865981457),(524,11744886880),(527,7600923328665922953231),(528,9298140877039728304144),(531,95),(534,113262583808078),(535,4928942484120846370356042750451741),(536,851282595832750218),(537,1522279351851835410),(544,14362869889),(551,121510666248348),(552,1121530463137759433),(558,1090003063702249584),(561,14631510227),(567,1053947876390813793),(572,119311441690777),(574,73148646126798443791212718),(576,1089973374069727248),(578,1053939631262097546),(579,138554170097787),(582,309520677302469803284835729470),(583,76473745663681217957617864),(593,886400735683243987683269599279),(598,9150639005139001606187),(599,1121514518809747640),(603,132504104575133),(604,1974499),(605,1116992773615968284),(607,134156728017106),(609,121510733349021),(617,138553297944732),(618,783712107270774830),(620,2535593388461832583465130476830737),(621,12765628834750780792858),(624,120960977617053),(629,133055269781627),(631,309519165923789295375412863002),(633,15705358563),(634,16242229475),(635,9335043388333347782801),(638,131954281291873),(639,1094495670428688586),(641,16980074653),(642,810742502202146832),(644,14429536280),(645,1121502422369714342),(646,1085495067303846033),(649,1135039059975954544),(656,981890282352812122),(662,2535600816102142132265419658395682),(664,837753103239094330),(665,12886147216),(666,1089984372004577358),(667,163354646046384696539016463816118745096239),(677,9298280542513239957673),(679,70729097265498520244568235),(681,287236849716500806075570118703),(688,864776896872185881),(689,111225898279992691517685777),(691,102266258841655),(693,136903761952921),(697,9335174031210683146397),(698,792320314938127972792055300143),(699,132504104698001),(702,1116991675178483841),(703,38689869402176441069002778),(705,1121523863249158325),(708,9150553440595312296116),(711,986403230916870298),(712,34712091304463106888794960173574668351694030045250),(714,316949526094864129164793167886),(729,1058448728715903115),(730,767579650770084912868771586086),(731,9150638998538911440939),(737,136354072633434),(739,1121523315305357481),(742,8892303539259110441160),(743,9335174029561080512725),(744,1094478076094898330),(747,1080992568060108912),(759,1121529913046393045),(762,113261912113215),(765,9335174031760506552529),(766,126458199982199),(767,13724936103172250435636),(769,14698029195),(775,1053944577587634200),(776,1139547609755197624),(777,102266259095598),(778,9298276039463033012434),(782,287236849716500806075570077743),(789,517290344804090521748420257033196610723888),(792,981886983012835344),(793,810742502202245148),(795,1139544311153000629),(818,133056343752823),(829,7121240444704224657556),(832,113259899387982),(839,12215238719),(840,15643415502336132104254),(851,1080962878159519856),(852,14698127502),(854,152463948567078497995445275019153089290274),(855,14942159955973048975366),(856,1139544312226742453),(857,15089887040847405711394),(858,9262121056),(859,5387097863744826122265),(860,122407096840672632358789126),(862,3547451),(864,1139544861915488429),(865,707145415577878624),(866,14794739135668052885538),(867,2974031),(868,15938563407515484930110),(870,316949526648410569313739948058),(871,11745312907),(873,8929070911221921120426),(879,3547439),(880,837769594638655542),(881,616567893005251421378190950552),(882,9334903784443024400552),(883,9150454358654328406168),(886,3547447),(888,14698537099),(889,118207701663768),(892,3416379),(893,108203214751035348977377327),(895,1121529913448792245),(896,139104932995265),(900,3547457),(901,316949526648410570413050355762),(902,2028448957264014187361744988487686),(903,8929264583050610270409),(904,3285347),(905,3285353),(906,12953542813),(907,20106601885204116591857456178595725346),(909,8966104026352293486731),(910,42040648761796488061335077206675144752),(911,1117019163908300858),(912,13577871061738244931632),(914,3023183),(917,3481935),(918,3514703),(920,599233709292125307270466224332),(922,98967926169768),(925,3416411),(927,3514715),(930,80273610948709),(933,128655343706208),(935,1139544312226996437),(936,1035908187906162790),(938,1089951383434608754),(939,1080944184179867760),(940,702641815480746012),(943,3383655),(945,1094477526137757862),(946,14020088508102268911676),(950,1116972981198831736),(951,1139544861982597307),(952,8929043885775195013239),(953,3383659),(954,2973999),(956,1089990970416521294),(960,869296444452053046),(961,133056343490679),(962,1053922586415644778),(965,247607957310063223079140941863),(966,3481969),(967,3481963),(970,166077403523400067532851748251877536776230),(971,8043618171438351753274),(976,8633913994994351669371),(977,133056611958907),(979,102814740168732),(980,3449191),(982,10201727041),(983,74960153018066005012521054),(984,9334921798841869369497),(987,124806650757288),(990,302093037066712479041694851134),(992,134706416558269),(993,15495841549746455691326),(994,94905289007684416478355482),(995,842273196279382070),(996,34155733486843123370377230),(998,85772108693601),(999,58337533795946528882434106),(1000,14429921343),(1018,684627416971264024),(1035,11585118278274758623261),(1052,103916332564659),(1053,132504104665233),(1056,103366643761291),(1058,15436898511),(1060,106114483200145),(1062,927821796849270862),(1063,8633945489401927565418),(1064,117659825176744),(1066,981864992377716826),(1067,7121253952752112631854),(1072,869293696008462448),(1073,98968060395688),(1074,106115221594269),(1076,1053937981860438171),(1077,1135006073687965820),(1078,109412398910643651826434090),(1080,1121528812863414441),(1083,1053955574985613390),(1086,1121529913046163637),(1087,517287686287244295162772619581169108484176),(1088,70729097265498520043225243),(1089,7121262966551994310710),(1091,9335133471323024957615),(1092,8043618165941666365563),(1116,133055538217083),(1148,133055538126971),(1151,1117012566570098778),(1153,9335106449725394845819),(1154,6899884008973238616198),(1165,981886983549706264),(1178,9335151511563211907253),(1182,1117021365079072888),(1185,1089999765570019392),(1189,124808999657610),(1191,73450766923757856256327884),(1192,783705507583754289),(1193,58337607614445821954859142),(1194,864786795631353905),(1195,12322934001327489499206),(1196,1612353544764842051),(1197,1612353544764842019),(1198,14832836817),(1199,6715263404610951700495),(1201,2941231),(1202,981890284366291008),(1205,1139531116342124698),(1206,1089975025887764626),(1207,2596450522303779392819309930954790),(1208,1053968771272630374),(1209,105565331505215),(1210,13873054991866326212696),(1211,15237587132714521968702),(1212,66498447057536491931697290),(1213,2596450523211359444465491267534904),(1215,3481959),(1218,1116995522328051832),(1219,1094498966950027442),(1221,309519165923766777377276010522),(1222,13208413754460270772294),(1224,116562259992721),(1225,91277699689437103546294314),(1226,139104060383445),(1228,15790989454925808517182),(1229,128657491705979),(1230,102266795728959),(1231,9150292205975515480184),(1233,136353804632183),(1234,136354878374007),(1236,1261583),(1237,1094477525801844870),(1238,70729060331475776753057935),(1239,8633918497494601515146),(1240,9298276039463032791218),(1241,13892821131),(1242,60152475731813359396790147229220864042),(1243,837771247731761298),(1244,11437499272096421175334),(1245,9335043399328464060556),(1246,1139547611231568050),(1247,302092432677621179267322363974),(1248,1121530463808848073),(1249,1103514961828012178),(1250,1253430),(1251,13892968602),(1252,117657543196806),(1253,869298643206905995),(1255,3514721),(1257,11585037196439035699226),(1258,1906744597028558015456429025345550),(1259,3449143),(1260,15532689968908091187238),(1261,9003105611335123452051),(1262,3383643),(1263,9297996781647895527547),(1264,105565599572026),(1265,16913006721),(1266,119859653386330),(1268,1134987379708313724),(1269,864771402066083904),(1270,80273610948704),(1271,837749804301860922),(1272,837755852756664378),(1273,9298028310144627409052),(1275,138554572284001),(1276,139102986444973),(1277,3481903),(1278,316932297315487604913977212942),(1279,657604169670852686),(1280,1080966725309087856),(1282,117112015798416),(1283,12765583798204147130397),(1284,3383607),(1285,1139540462124204220),(1286,1117005969500332110),(1287,819735405792378934),(1288,292184982727081946087049060390),(1289,8855491099955487432747),(1290,14698381499),(1291,139101174358189),(1292,1135043457754038391),(1293,139103053766856),(1294,3416445),(1295,1121530462063755417),(1296,316949526648410568763380154394),(1297,941365585442832528),(1298,118206761541661),(1299,330784038566516350808587468363358592794650),(1300,13892796555),(1301,7121294495598213537916),(1303,9298028306845622304814),(1304,837755302262349882),(1305,1117021362663121002),(1307,623996740321928747607938793624),(1310,1139547611231617208),(1311,139101174456504),(1312,102814740168794),(1313,12282323082),(1314,1080963428250927248),(1316,136351656632416),(1317,13624361099),(1318,302093035111186450099126714394),(1319,1139547611231699122),(1320,3383631),(1323,1139547611231748312),(1325,16913465473),(1326,16644964481),(1327,16644571265),(1328,136351656714294),(1329,132504104698029),(1330,12550545547),(1331,108203325499062034197168166),(1332,133605831188693),(1333,95207409818178820571217962),(1334,118207299010656),(1335,1139547611231781052),(1336,1053905541636317280),(1337,136354877939814),(1338,106115154444441),(1340,1139547610761617589),(1341,133605831123122),(1342,1058448728246075526),(1343,3449203),(1344,11476877451),(1345,544757697290793402271456706700),(1346,8486484158686758821927),(1347,3121515),(1349,9298010295746184970396),(1351,127243944051481690294075442),(1352,102816753819802),(1353,133055739748507),(1354,11474154062865580212238),(1355,1053944573828915243),(1356,34458149440692921592774690),(1357,21270122686147456458421375718314721336),(1358,12013617286),(1359,842258352066740240),(1360,139102919409821),(1361,3416435),(1362,91277847263391892178780174),(1363,1499274),(1366,916113412504594915006008148018),(1368,120406926213216),(1369,8966135548799832473746),(1370,309520677302469799986300674090),(1371,1396179110363332663),(1372,12322906976431257542726),(1373,9150422825756194070571),(1374,1094498968963571890),(1375,1139544311555596466),(1377,1035927976296177703),(1378,11585118260682304167978),(1379,120960977617083),(1380,119857036214362),(1381,9298212957725321977899),(1383,1094498968963571893),(1384,73450582456316567458594962),(1385,136902151209141),(1386,9335174031210079281335),(1387,837755302798958650),(1388,120960977551547),(1389,73146911988722182323912850),(1390,10268786742),(1391,916112505662629218849355423799),(1392,2028404386284037923462673126735878),(1393,1139531116342493384),(1394,13577312604388730871887),(1395,8117553791813956362419),(1397,120409141239978),(1399,32644945066126123295170586),(1401,869293696008708231),(1402,139104060407989),(1403,8929066404872709161106),(1404,1099011915513651410),(1405,138554706968699),(1406,3416427),(1407,1135026962529476624),(1408,5756041755717075517537),(1409,9298249016208954138736),(1410,138554572284025),(1411,2474746160557867147875230319001674),(1412,6863008549519725232191),(1413,73147133372170714242826386),(1414,117657945899105),(1418,2596450522303779527950940601040922),(1419,9298086821201158496334),(1420,113809252540462),(1421,1139544860908855483),(1424,981886985562701887),(1425,9298276039463032750258),(1427,1094495120404332698),(1428,13577366650333239574576),(1429,9187577558973267247304),(1430,1116998273120706712),(1431,1090000867967975594),(1433,93698872310087818219544626),(1434,990912328639283375),(1435,1094495120403939467),(1436,106115422855313),(1437,13245293703768106786854),(1438,136904768684149),(1439,837768498281513018),(1440,15680281961188467228714),(1441,12953518129),(1443,12953493680),(1445,13356005721448725102666),(1446,515043508832489561450664263814),(1448,869296994879168658),(1449,1859759),(1451,10335953035),(1452,136905573081145),(1453,927820695659610193),(1454,1094477526070542490),(1455,129206441525326),(1456,1035933479626268736),(1458,4279905371363125635154957587431479),(1460,1117024661198004336),(1461,1139547611231781084),(1462,1035927980054863896),(1464,316949526648410569313740013594),(1466,2535581007247460636867287574519822),(1467,1089990966792642584),(1468,1139539913039519898),(1469,1163291),(1470,1121530462063894697),(1471,136905573990569),(1473,120410617782426),(1474,1094498968359362743),(1475,37783396492988639521259576),(1476,869297544366366874),(1477,316948317316753594907674402878),(1479,8634067138824709456076),(1480,120409141239986),(1481,1139544862318485692),(1482,136902151151773),(1483,12765709902292852490266),(1487,864790096045736000),(1488,132504104698031),(1489,12550643854),(1491,940945658153299779342303985744),(1492,864793943195304000),(1493,102816753819818),(1494,1020120927764879247327212830800),(1495,76473487157030168680571050),(1496,139101174431901),(1497,15348267597156779278398),(1498,995415378779332754),(1499,106115422945437),(1500,8966176068551625236614),(1501,1121529912375124149),(1502,2596457951153826611658494940250174),(1503,124524082349806706056069180),(1504,1139544860908757149),(1505,1121529913046130869),(1506,9335110968169972957372),(1507,85221144526906),(1509,1139544862318362829),(1511,118761685926023),(1512,12952477745),(1514,128657223270523),(1515,15975411826677053276198),(1516,134156727500975),(1517,8486475169637500305608),(1518,9150287705671201398812),(1520,981886985562972214),(1521,9150566928848098377817),(1522,1053928081825734681),(1523,128106058154153),(1525,316950432973840415854866948125),(1526,102264783110202),(1529,221199),(1531,6641602578040793268321),(1532,100066027552785),(1533,1094495120471548039),(1534,103366643826845),(1535,309517351981630540618521763869),(1536,8486367065100608528481),(1537,120956816359563),(1541,14429872266),(1542,96217066496016),(1543,8634062630277010899082),(1545,981883686357368922),(1546,1053937981860438159),(1549,73146948904731627220058258),(1550,138553297944777),(1551,119861197406298),(1553,118210385412120),(1554,118208976797834),(1556,1139540462862344379),(1557,9298248963432396005392),(1559,12617998475),(1560,1121523865061171353),(1562,73146911988722732079726738),(1564,106115422945461),(1565,12953550905),(1567,7121289991997713752188),(1569,1139544860908806301),(1570,139101174341777),(1573,1094478076094898346),(1576,2596450522304591288276824347000894),(1577,10537255051),(1578,11745337483),(1581,940892767316663763386097369196),(1582,106115154436265),(1583,132504104689837),(1586,9335151511563212128460),(1589,8597218685024632193230),(1592,1139516820946280621),(1593,1135041812513849533),(1596,136902151209143),(1598,1094498966681591986),(1601,102816283967549),(1603,37783396492988639789695036),(1604,136902151053457),(1605,139103053611165),(1608,8043708236831480209423),(1609,100065759191064),(1610,14361829401),(1611,616567892008974100318041473176),(1612,1139544311555875029),(1614,810742502202212376),(1616,1053941280395296874),(1619,927840490828922958),(1620,8486430115490425069607),(1623,98967590600800),(1624,1139547611231748280),(1627,102266795712559),(1628,136905372475561),(1629,1139516821147631786),(1630,6641602578040793202785),(1631,9298240005716868702286),(1632,106389936675054052161749017),(1633,1035926881885814886),(1634,1139544311555645621),(1635,833264898989719648),(1637,134703060787329),(1639,927827295346630734),(1640,9298140881440928964701),(1641,133055269232695),(1642,8855301948225745174700),(1644,1099011913835569335),(1645,124806113878154),(1646,106115489964177),(1649,963856641719124102),(1650,12617998493),(1651,113812004118673),(1652,886401642488316184145080803375),(1653,1080949682677350497),(1654,11745312913),(1655,1139547611231649980),(1656,103366643761309),(1658,9335174027911947329752),(1659,8966135553199758000274),(1662,76473745663672969002844328),(1664,626472924476808980763803721880),(1665,93696104915640006664929327)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready2 : fits4 (runProg 6 (evenMask 217) (bank1,get4 bank1 0) prog2).1 delta2 = true := by rfl
set_option maxRecDepth 65536 in
private def bank2 : Store4 := carry4 6 s2242575 delta2
set_option maxRecDepth 65536 in
private def prog3 : Prog := (q (q (q (q (q (q (q (q (q (w 0x42c11e80d107ad 0x1c21f80c90072 0xa0c14486150852 0x13cc534800d09a6) (w 0xa2400285ab000a 0x134c00680070e2a 0x185421482890506 0x1e00284f314d2)) (q (w 0x24440df80bb17c5 0x246448e89150a4e 0x1c476891f122e 0x1e00282890956) (w 0xd4c1ac8215167d 0x5c3e88567172a 0x4e34a888b0c42 0x184c1a98c5d167d))) (q (q (w 0x4c1598bc30286 0x22cc34a88af04b2 0x22a445a88bd116e 0x4e21384f30956) (w 0x13200bc1af0275 0x30c482404d835e 0x3b4064804d1356 0x29a426783e70792)) (q (w 0x1c006801309e6 0x134c1418289000a 0x4e14480050b56 0x83c085801705ed) (w 0xd5a026c247019a 0xe618a803915e6 0x123450e85290b21 0x22543108bb30f7a)))) (q (q (q (w 0x1a5448988db03da 0x14e213840d0ae2 0xf4402982490099 0x12ac01c84cf1222) (w 0x29a414184d30b96 0x245c48f88ed0c46 0x21f448a82891232 0x1c0068013115a)) (q (w 0x142d5800509e6 0x1e2d180058512 0x2f6a009c1a5115d 0x1c5a01cc45508b6) (w 0xe540d3846d03fe 0x165c45b840d0f7a 0xed401c84cf07a2 0x273c3c387a50f52))) (q (q (w 0x32dc4cc89770f86 0x22cc38f81431116 0x9a460e859f115e 0x22ec34980070c26) (w 0x22c445388bd0226 0x34255883f1152 0x2c8a003c427000a 0xbcc17b83190ad2)) (q (w 0x15b40648bb8809b 0x12245ed804d0bc2 0xf941ed80ed0176 0x1c2698039099e) (w 0x1e002859f183a 0x13622a845f19b1 0x176c2b681b31849 0x14e5ed8b2b087e))))) (q (q (q (q (w 0x32409f84150f59 0x16e07682110ada 0x2d6499815f1139 0x1840f481e5040e) (w 0x402d81951746 0x3c621386c90dbe 0x3c446787bd118d 0x3092078c9730956)) (q (w 0x2d8402d81b30186 0x11fc216846b01e2 0x2caa029c9e300a6 0x27a202dcbdb0bb6) (w 0x10fc2b681b30192 0x205423f8bdb00b6 0x193446a892d025a 0x1c269859700a6))) (q (q (w 0x9a42d183db07ca 0x30742cf8039099e 0xb1408a4053800a 0x199c06e82f906aa) (w 0x10fc2f586050926 0x28745ed8b2b0852 0x1ef45d9846b0e76 0x1a5c2cb88b70ace)) (q (w 0x22cc44588af0c42 0x12ac45488bd0226 0x133c1f384d3001a 0x168c60e859f0072) (w 0x109c0028053000e 0x27dc17e892c81e3 0x14c38a80f08283 0x2dfc64b405389a6)))) (q (q (q (w 0x3c622a845f06ce 0x3140668a7d0ad9 0x42c5ae405b80b6 0x16c14785691896) (w 0xf6c1f28c1d09a6 0x14c02684cf0b2e 0x1e00280070b3e 0x50c0ef404d84d2)) (q (w 0x109c45e88af0d2e 0x34029804d000e 0x8941ab4005800a 0x1c540028c1e800f) (w 0x3400288ad09a6 0x22cc5b285e2800b 0x2072026c8b509e6 0x22944578053824e))) (q (q (w 0x48405d87fa80b7 0x42e006881d115e 0x11e43de809f116d 0x2e2c214808708d6) (w 0x1a74445861b116a 0x1f445d840879176 0x13342658087013f 0x266c45784ab0216)) (q (w 0x9a400688a9115a 0x1f3c0484087800a 0x28c41f38061188a 0x11ac058895d0f92) (w 0x642b3804d002a 0x22b445a83af0956 0x1a8430089351152 0x340028701116e)))))) (q (q (q (q (q (w 0x2c4228804c802b 0x542668c8b013e 0x180438088b70d42 0x142558269010e) (w 0x22bc44588a9115a 0xaec2c44015801a 0x541958bb101ca 0x6600282690216)) (q (w 0x1edc51e82bf0349 0x322c2b980b116fa 0x1804457805b099a 0x4843fd404d85d2) (w 0x113c40e8b2b08fe 0x16e45787010c02 0x2df40cb82bd0395 0x13402d8c8b0656))) (q (q (w 0x5400c860103fa 0x203200ac005001a 0x49c4924019823e 0x47c05d8806809b) (w 0x2ec3f8405b9052 0x16e02d8127025a 0x207c46381211845 0x140c00a405b80b6)) (q (w 0x1622043c00500b6 0x21c5a98cc5062e 0x42048c005002a 0x4618b8241060a) (w 0x1b9a04fc0d91129 0x166418b80110c12 0x5404380bb0023 0x87c19b40d9800a)))) (q (q (q (w 0xf841f283ef044a 0xe42d58cc509a2 0x364002831709e6 0x113c00a80870122) (w 0x32ec2ee876e8123 0x2c5206cc5690abe 0xc5c37340e5884e 0xc5c32e8c3f0217)) (q (w 0xf941ed856d0356 0x3646628c9909a2 0x1404380150122 0x1ec40e381628123) (w 0x445db80bd06ae 0x33140854011862e 0x21c048801109e6 0x254a008c015000a))) (q (q (w 0x2f41ab87b1038e 0x1b9a085c317176e 0x42c00880d9198a 0x5404383170122) (w 0x6240c04011800a 0x178c2318b2a810f 0x18042ce85a709e6 0x2460028011089e)) (q (w 0x3662f184630dc5 0x1400886010972 0x3c622d80f08217 0x23c0368071028d) (w 0x1edc6588cd5031e 0x1eb4463408f8a2e 0x16ac04781438f9a 0x2444ed810b01b2))))) (q (q (q (q (w 0x18040b0831f0636 0x3c426883e707c2 0x23e0028011002a 0xe452786e502c1) (w 0x44300801509e6 0x33f2048c44f000a 0x58418f80d98f6e 0xafc048815b08aa)) (q (w 0x23c23f8a3d16fe 0x140088601002a 0x2460498142811f 0x3c61f383e10326) (w 0x3c4658818f0121 0xf9c1f08597010e 0x1edc5bf847f09a2 0xe40b0831b063e))) (q (q (w 0xba400a859f089e 0x440028601011e 0xaf40e583b68073 0x2c451e8b7f011f) (w 0x1c0418b876f07ca 0x4430080150072 0x3d40874039800a 0x92c05e80d3027a)) (q (w 0x13cc0eb8a4f0dc6 0x14ec29f81970482 0x180419080b10c7a 0x15945d587b68123) (w 0x2df404882e90b0e 0x322c30084cd032e 0x18f429f808f0642 0x322c058819716fa)))) (q (q (q (w 0x133426583210106 0x5400886010072 0x11c6254005800a 0x32c00240118ba2) (w 0x5634e88ae800b 0x252201cc0531149 0x2282029c61b0c3e 0x20e029889f0c2e)) (q (w 0x23e06680c50275 0x1242048c4270929 0x109c27240f1884e 0x50e21384968217) (w 0xfda0adc42707e9 0x109c1f94163884e 0x69e21383f882d7 0x1c2a0dfc427170d))) (q (q (w 0x109c4bb41cb884e 0x7ae213897a83bf 0x1f0a0f6c4270d91 0x109c5d941ff884e) (w 0x8462138998841f 0x288211ec4270d21 0x109c5f54249884e 0x6213800084b3)) (q (w 0x2752134c42718a1 0x109c5de427d884e 0xa3e21386128513 0x2dc2151c427190d) (w 0x109c51342a5884e 0xbf62138cc085df 0x2ad2186c42709b1 0x109c43f430f884e))))))) (q (q (q (q (q (q (w 0xd4e213896e8693 0x1b321adc4270771 0x109c2bf4367884e 0x446213811086f3) (w 0x2a6a1bec42707d1 0x109c086437f884e 0xc62138030821b 0xdaa1c4c4270f5d)) (q (w 0x22ca1c7c6011382 0x334a1cac82d0612 0x9c416443a18176 0x32406187548747) (w 0x67413e43b598a6 0x4b449443b7875e 0x322442487708773 0x4843f58833172a))) (q (q (w 0xee446889290256 0xe84408827700a6 0x4442d3800080a7 0x234434689290cfe) (w 0x19921d0c053113e 0x14c44f83a10196 0x4b405c88108743 0xe844948053113e)) (q (w 0x1c4036875480a7 0x204405d890a8743 0x10543f5812b0773 0x2dc05987548793) (w 0xe841da890a87a7 0xf4c408812b0fd6 0x30c48543a18792 0x4841dc43a18742)))) (q (q (q (w 0x16ca1d0c3a11066 0xf8c59743b581fe 0xe861d089288773 0xa4c19081b305e9) (w 0x3d607b88b901ea 0xbda07bc19d0491 0x56a1e4c2450142 0x32c06843d38e4a)) (q (w 0x32406189ea87af 0x22941eb88c287c3 0x9b433b43e98056 0x19fc33e8b0687df) (w 0xf2e1ed83ca87e7 0xfd65cf86a5195d 0x13f449386a3118d 0x234429b888c87ef))) (q (q (w 0x232445f88cb119a 0x24a429b889687f3 0x248446e8923124a 0x102435283f88813) (w 0x10262cd83f687f3 0x29e433a831f07e9 0x10b62a0842793c6 0x114649186a51195)) (q (w 0x117e49286a51199 0x2232230cbab0da5 0x2342232c8970d4a 0xfd2239c9290d4a) (w 0x11e61fc82b7055a 0x162c241c0b10881 0x123639f84da8913 0x23044da80e30ef6))))) (q (q (q (q (w 0x133401286a5103e 0x278c33e80b1001a 0x12ac4f28a5f0812 0x23ba006c45f033a) (w 0x9620488c10d4a 0x124649086a51191 0x124e52f847b0881 0x2ac1fa82b7136d)) (q (w 0x278c52785e304ca 0xa4423c849594be 0x16b452f86230c7e 0x425c85970b32) (w 0x278434183f70b3a 0x297c1e1842688f3 0x109e0e684788787 0x19cc1d885bf08f1))) (q (q (w 0xec61fb89e31436 0x1104058800d1795 0x114452f89e30762 0x167400085970b32) (w 0xec64f0868307ee 0x172411781b708c9 0x11cc2c585530c3a 0x180431a863906e6)) (q (w 0x27841d885eb0c16 0x16642288a5f13c6 0x1674000859708be 0xec6249868307ee) (w 0x67c03583770e19 0x1ea40f181e70a2a 0x1df43bb842b0dbe 0x19f41d7855707e6)))) (q (q (q (w 0x67e27486830cfe 0x286c1df8103135d 0x22fc0cf88c506ef 0x16642288491004a) (w 0x1674000859708be 0x278c1fb83d10d06 0xddc4f243bf83f6 0xefc35288dd033e)) (q (w 0x124401281350476 0x278c1e8859708be 0x1664228815f03f6 0x1a0c1fb859d0002) (w 0x14541f88556826b 0x1b7c4bf878f03ce 0x4d42ea879b0f32 0x19f40db846502be))) (q (q (w 0x167400080250cfe 0x166422884e90d06 0x7ec1fb859708be 0x286c5738678826b) (w 0x155c1d483af13ca 0x8bc2ea87990f1e 0x162c27485c9026a 0x18d431c837308e6)) (q (w 0x19f42f5860b0c02 0x9452f89e30cfe 0x165c22f859908a2 0x4d61d8849307ee) (w 0xfdc2e285c10785 0x297c21685c8833f 0x67c244823b87ee 0x297c4f183b1026a)))))) (q (q (q (q (q (w 0x34220413587ee 0x8ec1b984c513c2 0x172431a83a50ce6 0x165c2cc845114be) (w 0x1a0c1fb859d0002 0x278c09a856f132a 0x67c2138674801b 0x67e1fb85c513c6)) (q (w 0x19f40af82390f29 0x119211dc6830cfe 0x27840ce823b02e6 0x13a40fd86830002) (w 0x1f820b9c45108e6 0xdde033841f0d4a 0x17543cd86df03ca 0x19fc33e822f0442))) (q (q (w 0x941fb84090d06 0x11ec571422183f6 0xea44f284290882 0x2a8c2ae80730ba6) (w 0x57c0f186d715fa 0x19f411081b708ca 0x167400080250cfe 0x18342f581fb0d06)) (q (w 0x180423984e90c72 0x4d42b7800d033e 0x16642288a5f13c6 0x6de1fb859708be) (w 0x8cc0f983d10905 0x197433f867d0baa 0x114423984e90b5a 0x1a0c00081990266)))) (q (q (q (w 0x2ebc1fa817708ca 0x18e40b981b7032a 0x165c22f85eb0c02 0x18341fb85990b3a) (w 0x4d42b7800d033e 0x79a110c9e314be 0x8843cd86df06ee 0x2ebc0af83f5044e)) (q (w 0x1144012840908ca 0x5cc0fd86830002 0x297c30686010c72 0x15bc0cf85eb13c6) (w 0x165c22f800d026a 0x6541fb85990b3a 0x10241bb400d836e 0x32c2204135804a))) (q (q (w 0x11dc220400d801a 0x341fb8a5f0136 0x2b644e989e082e7 0x13a42e9879b0d7a) (w 0x10a406e82f90bd6 0x163c505867308be 0x19fc33e85970942 0x11cc21283e31446)) (q (w 0xfdc2048a0506d6 0x117a0cfca5f13c6 0xbe42cb82e5033a 0x6de4f083f70cfa) (w 0x6740ad86c70ab9 0x165c22f84e9075e 0x941fb867d13c2 0x8cc06584648443))))) (q (q (q (q (w 0x1754099819903e6 0x2bf4551855d0aae 0x13a41d7815b0e4e 0x17ac0bb859708be) (w 0xc6c18f867307ea 0x279422086790442 0x11cc2cc8451033e 0x10941b583d107c6)) (q (w 0x19fc33e8173140a 0x297c20489e30cba 0x101401283f70b5a 0x36006839f12ba) (w 0x3600681730269 0xfdc006859d0001 0x145c279400d8d06 0x13a40af8a108267))) (q (q (w 0x119422f84510532 0x1a94341867f100e 0x14541488b3a826b 0x2f6c0af84e9095e) (w 0x19fc46685991196 0xdd434180010812 0x1c3c09a800d08d2 0x167400085cd0b2e)) (q (w 0x11a41ba85cb0d06 0x32c05d840908ca 0x297c09ac441001a 0x5ce245842907ee) (w 0x278c2398601097d 0xfdc0b98a5f02ef 0x29ac0db41738852 0x6741c7867908e6)))) (q (q (q (w 0x117c22883710b16 0x19f42cb8599171e 0x12841d4800d0812 0x27844f184a501ba) (w 0x1a0c563859d0002 0x127452583cc83e7 0x40406381488443 0xfd411084a901fa)) (q (w 0x183414883f910e2 0x167431e86450002 0x102434185990b2e 0x295c26286230b5a) (w 0x340f98a1b0a7e 0x191a07ec9e113c6 0x344f18ccb01be 0x297c07e89e48443))) (q (q (w 0xc6e1fb842902e6 0x2bac02581ab181d 0xdae08184a9063e 0xdde004804b1869) (w 0x21c41bb8597181d 0x40c254836b07ea 0x295c20482210636 0x27940f98a1b0a7e)) (q (w 0x10a40b98a5f001a 0x14fc67a89e307ee 0x297c4f281f31436 0x344f1842902e6) (w 0x3f41fb417387ee 0xc6e254810314be 0xfd21c7c59707ed 0x10241b5837710e2)))))))) (q (q (q (q (q (q (q (w 0x3450d853f14ae 0x297c0f9849d13c6 0x286c29f822101fa 0x7cc262838f079a) (w 0x10244f183f714be 0x286c29f8cf50636 0xfdc00689e303e6 0x13a41f940fd94be)) (q (w 0x166431e84510bd6 0x295c239845f0ade 0x16041d48a5f001a 0x3431e41f393c6) (w 0x154c000431b94be 0x27842ce845108ca 0xfd456c859910e2 0xc6c2f5860d0cd6))) (q (q (w 0x1a0c52b847303e6 0x16342b78a5f001a 0x7ce4f1858108be 0x14fc1b984350881) (w 0x5cc1fb858b03e6 0x7ce07e89e314be 0x157404a803702b1 0x1e3c0db82e10a22)) (q (w 0x1e6c3cc86bd12fe 0x26fc2e9819d06ba 0x13a40dd89e10002 0xfd417c831f0b3a) (w 0x19e423985eb08be 0x11445e5859715ea 0x14e41ce8a1b091e 0x19f4292853f0a82)))) (q (q (q (w 0x124452f86830cfe 0x67c000403793c6 0x73422885c90b3a 0x131428686790b32) (w 0x2564f1868306da 0x191405d80cb0591 0x295c20485970e62 0xdbc0a68221001a)) (q (w 0x297c4f18095073a 0x2940658446812b 0x1914000829107f2 0x1a0c2cc85970b3a) (w 0x3452b86230b5a 0x13040acc9e314be 0x5620cfc9e313c2 0x27840cf86730c16))) (q (q (w 0x5cc07e81f3006e 0x67e4f18a5f07ee 0x16741b489c3135d 0xfd443883770b2e) (w 0x295c339809515b2 0x3f401b8221001a 0x278c0f983f702e6 0x2560cf810314be)) (q (w 0x21c40d480cd0279 0x11f43378c1b05e6 0x167431e864506d2 0x2542608a570b2e) (w 0x7cc01b819f0206 0xfdc00689e301fa 0x278201bca5f02e6 0x16742cb8159135e))))) (q (q (q (q (w 0x2a4c22480090156 0x297c0068a5708aa 0x5644f0409593c6 0x19cc305844906d2) (w 0x3452b85970b3a 0xfdc04a89e314be 0xe2c2214095806e 0x2dac339860b01fb)) (q (w 0xdc006840913c6 0xfdc04a85390a7e 0x12e41a5415994be 0x56422a80fd000a) (w 0x278c04a853f0a72 0x297c1fb800d0812 0x125451e4095806e 0x3f652f800d13c6))) (q (q (w 0x25640a1837b0d71 0x1cfc3cf850f12b6 0x1ddc3bd85ff0f52 0x11cc274855707e6) (w 0x9541d989e101fa 0x13cc225860b08aa 0x14e41b983f508a2 0x19f4292853f0a82)) (q (w 0xfdc4f1865d0cfe 0x117c1d78a5f0c46 0x13a459e83f281fb 0x3452b8473075e) (w 0x1142006c9e314be 0x117c07e800d0b32 0x15bc2c6858b0b02 0x5cc1fb89e3012a)))) (q (q (q (w 0x5da006c03713ca 0xdc52f800d026a 0x8f2006c02507ee 0x12d421740258f1a) (w 0x95c53a802e806f 0x24343498030812b 0x8a448783590566 0xc612b802f04f6)) (q (w 0xb0440181211201 0xc5442880fd904a 0x2ce42bb8b4706b2 0x230a09ac0310452) (w 0x272209ac135192a 0x56605b84150166 0x2cc05b8a651391 0x4d4401803102e7))) (q (q (w 0x4b40ac88028063 0x86404a41359202 0x44409080011006 0x2094455802b005e) (w 0x9ec487869504f2 0xc648080311212 0x48441280ed1521 0xd5415d88031202)) (q (w 0x3f204ac0310622 0x88c1ab8359062a 0xc459c809510a2 0x47c0b988028063) (w 0x25601888c304ae 0x209207ecb410479 0xc44618095026a 0x20940598ce28063)))))) (q (q (q (q (q (w 0x240458687dd024a 0xc5417a40958062 0x10c05c802f026b 0x2cc04a89c90082) (w 0x4bc4618125104a 0xc44808b0d0fba 0xc44808b0d016e 0xc61368582805f)) (q (w 0x191204ac2bd0dfd 0x8f20acc63d0746 0x77c5df41738f1e 0x5de32585710d2a) (w 0x71c0e88a6f08c1 0x5443068240833f 0x6de39682108353 0x2eac548858110d1))) (q (q (w 0xebc07e41f381be 0x220417940fd8cae 0x165c25c89870443 0x222a120c24302a2) (w 0x231213cc02b01a2 0x1cd213dc8d10ca6 0xaee1ab83550312 0x77a164c0c9005d)) (q (w 0xa2218dc02b0caa 0x432144c6490bda 0x13cc5c2434b8566 0x6c43b1816f01aa) (w 0x5cc2ae40d5835e 0x5240a3822a82df 0x6c621d878282e7 0x8ae1da81b315b5)))) (q (q (q (w 0x57c1b4cbd703d9 0x187c11c824886d7 0xdde342886c8493 0xdee3e5829f0fd9) (w 0xacc63c813906b1 0xd8c2ab88e28273 0xe942a3438b86be 0xe7e1e985ba871f)) (q (w 0x22e21d1c43509d5 0x13245e243b181de 0x132422b84e08767 0x1e8c1d986771172) (w 0x25aa1d9c8b90992 0xe8e45c83b10746 0xef459785a30369 0xcbc1d183730b0a))) (q (q (w 0x6d645c87a30766 0xdbc4f780c9088d 0xe8c21e84ea8747 0x19540da83b112d6) (w 0xaea0dac8b90742 0xc8417a8bb11522 0xc8467843a381da 0xece09188270763)) (q (w 0xefe05b8a4119d9 0xf0e1aa82650575 0xc5c33e834b08c1 0x22e21a5c2931172) (w 0xd2a1e8c293147e 0xc5c1e882650576 0x8b21e8c2931172 0xaec042818903e6))))) (q (q (q (q (w 0xe843298a9f06ae 0x6ac18b82f311f2 0xe4c45c82931976 0xa4c45c831706aa) (w 0x7c09d408587a2 0xf46122822d8366 0x215403683b30fbd 0xe8432982931172)) (q (w 0xf4400f808504f6 0x9161c988b9048a 0x25b417a83b3153d 0x9ec14988b90146) (w 0xe843298245010a 0x9141168392848b 0x2b22116c0a31172 0xed4122c3a10ca6))) (q (q (w 0x8b645c8393045a 0xece08f8503104d 0x2dda1e8c32117f9 0x9ec11683d38766) (w 0x194c14988b9010a 0xf4c13d40858742 0xe8432988b9062e 0x194c564822d8526)) (q (w 0x22e41c983b50742 0x2cc05c822a876b 0xed4175822d1592 0x22e41d086530726) (w 0x8b60d988408457 0x22e41c9822b048a 0x9ee1d9827a848b 0x8ac45c829306aa)))) (q (q (q (w 0xe84329824516ee 0xa4c13d88b88767 0x9145bb83a10ca6 0xe4c2d08778848b) (w 0x234227842284f7 0x6c2c2805f0cee 0x7cc06f8271148a 0x46c1ab82bb1482)) (q (w 0x8b404288f90356 0xe8c1d983930456 0x22e41d08653048a 0x6e13d83eb0526) (w 0x6c122834b0765 0x17e53889228037 0x21640a86491021 0xfa20d5c3d90771))) (q (q (w 0x32c01741f38676 0x146028802c8457 0x108a116c4570891 0x2d6c49341ab8356) (w 0xc028424585b2 0x9ee26a887a80a3 0xa4e459864f1271 0x20a219dc65b1221)) (q (w 0x249449688ef17fe 0xd2e1a788af1222 0x5625685b70029 0xbfe196870105fd) (w 0xcb613b85a90be9 0xd0419680d110dd 0xf04196c02b04ee 0xac0638bc68767))))))) (q (q (q (q (q (q (w 0x22a451489ee876b 0x31e418b81388773 0xac06380c10772 0x4441da8683021a) (w 0xecc13c81f30d06 0xcb413c4111865a 0x95e065825683e7 0x23aa088c5a90221)) (q (w 0x4460f981110196 0x24d20f9c6010609 0x1a743f6432d8c1a 0x86c1ac43b38fc2) (w 0x312c129813a876b 0x4ec5408b5c84a7 0xb3466d8c7c8773 0x2e440642cd965a))) (q (q (w 0xf7433c40b9823e 0xdbc30582008783 0xc5c02689428403 0x1e8c1698321105e) (w 0xe4a026c3a10ca2 0x13602687a3142a 0xaa415682ab0599 0x1346258011029e)) (q (w 0x134625822101aa 0x2e441740d582a2 0x3541888319119a 0xa0c35483348173) (w 0x3541908be481ab 0x5a43b182b5101a 0x233402681c91942 0x2b541c4892482d3)))) (q (q (q (w 0x26bc001867d0506 0x352001c04d09e6 0x179400184a70cde 0x2e4026816909e6) (w 0x26bc02581c9182a 0x4e41d3400385da 0x7246508003062e 0x2d72001c0b9009a)) (q (w 0x12e02680030206 0x1e1200cc2b50031 0x6401083c901fe 0xc844668ca1105e) (w 0x12c1418317063e 0x2e4026800316ba 0xc7c08282828007 0x59c1e48ca10f0a))) (q (q (w 0x2e402680210ec6 0x29a00cc2ed0006 0x3282010c04d16a6 0x5b40c281f9039a) (w 0x3fc0108785003e 0xc05c82ed0032 0x2d740d78a428033 0xe02680030032)) (q (w 0x312c008808f120d 0x94a001c04d0006 0x31c52040118022 0xc32b804d16ba) (w 0xbb406083b88007 0x13400180c70022 0x61c28e838e8007 0x142c51e8cb10e02))))) (q (q (q (q (w 0x2332008c10d0566 0x95a00cc8a50cb2 0x19f402684870022 0x10e42f340038006) (w 0x19643f340118c0e 0x13fc01740218faa 0x121c008804c8097 0xe6401740119336)) (q (w 0x23e4cd804d06e6 0x13404783d90095 0x180c19f404b9336 0x44025408f816e) (w 0x207432c882e8023 0x266c059808e8097 0x49401081210c1e 0x12c2648010811f))) (q (q (w 0x1d2c4cd8487011e 0x88c16083508023 0x24c06b8116814f 0x1e8410e81d701b6) (w 0x19e433b8609014e 0x121c264804d0656 0x6f41e640a79336 0x5ca027c059009e)) (q (w 0x85c113807100da 0x9c0278093011a 0x2a8427b80ad0f42 0x13407980a701de) (w 0x121c047804b0992 0x34c02e40279336 0x641958bb113f2 0x13240138021025e)))) (q (q (q (w 0x266c243808f0096 0x33bc13886e6804f 0x641958bb10cee 0x1324013860f025a) (w 0x121c026808f0096 0xc008874b1336 0x4ec4e383388007 0x46c021801f182a)) (q (w 0x285418f810305ee 0x195c23740118006 0xf5448840198a42 0xc1e880188097) (w 0x46008804b0022 0x121415d821b110d 0x32ec1ab82f3008e 0x460018011062e))) (q (q (w 0x28bc10a864b1941 0x40c676404f83b6 0x203408e87e700b3 0xa0c4178ca10582) (w 0x17618a83130622 0x205408e80590fdd 0x17432588371456 0xc44141804f06b2)) (q (w 0x26ba027c3150626 0x26b408d40598c06 0x44141810305ee 0xc008804f0006) (w 0xc00882831722 0x40c1df8058809f 0x47c09188150fde 0xce40a340598916)))))) (q (q (q (q (q (w 0x30540408043003e 0xbdc435805d8d52 0x20dc07c8319063a 0xa0c00188d500b2) (w 0x328202cc04f0022 0xc6418e82f700ba 0x44141800301f2 0x1e1202ec0590c96)) (q (w 0x1f9c05980b70c06 0x20bc08f8123101a 0x16432588cd00ba 0x13e02780110506) (w 0x90202cc6010bc5 0xbfc006405d8b3a 0x23e33f80ce80e3 0x2ab2053c3411325))) (q (q (w 0x195c03940ad8c2e 0x1460a6805080e7 0x82a05ccb750221 0x18641bf40c1877a) (w 0x33e01583b6818f 0x67a06ac6170511 0x195c12f40d7839a 0xde326803681b7)) (q (w 0x62a082c6951759 0x2c141be410d8cfe 0x48e30c8a66822f 0x31a056c6490159) (w 0xd042ca40c78d36 0x59e31084a28273 0x36a06ac69301a9 0x1c0408640db8d2a)))) (q (q (q (w 0x45e3118116821b 0x440278b910505 0xbec49640038006 0x290432b87848023) (w 0x1964453404f81f6 0x240c070416991c6 0x38602687010586 0x13fc1e085a5171d)) (q (w 0x1dd40f4416d8876 0x38c41441738ab6 0x61e1928636830b 0x1fa20c5c03b0229) (w 0x193c457419f80ce 0xa7c0f541af925a 0xc1c3f241bd8c36 0x7e619586e683af))) (q (q (w 0x75667781d516d5 0x82e2ab86c702b5 0x25c210bc6091781 0x62113c15f0b4a) (w 0xa0c2ef8b1b1886 0x12c4cd801b0006 0xc5c19080188483 0x12c617899b0506)) (q (w 0x9041258bcf027a 0x90600d899b0006 0x1a242d582270001 0x6c0018247013e) (w 0x48c4b8424b9336 0x89c14386e912fe 0x1a245ed85a90002 0x91c04f822f0d0a))))) (q (q (q (q (w 0x266c001846906ea 0x339400c41238036 0x17841c342279336 0xc84113425389e6) (w 0x66141899b0032 0x29bc2ef81231279 0xc1b683e50ede 0x142cd85d70b4a)) (q (w 0xa0c18b801b0482 0x177c23441239336 0xd5c1b983050702 0x166c00c83170246) (w 0x94c64c804b1336 0xa0c0018241000a 0xb0437341238036 0xc5c431860106aa))) (q (q (w 0xa0c00c89f91636 0x6c00182470486 0x6c113c0051336 0x166c12542418096) (w 0x90612085a50b52 0x38418289751279 0xa0450487a506ae 0xa0c34286890522)) (q (w 0xc123809f045e 0xd542eb899b0036 0xa0c4cd831712e2 0x6600c804a813f) (w 0x6404f85a5044d 0x48c235804b0036 0x166c11340198482 0x66025801b0032)))) (q (q (q (w 0x16f42dc840d197d 0x11c415782a08097 0xb0c198409f88da 0x13aa070c26d03ea) (w 0x3d40da41238162 0x2bec026801b0992 0x2cbc2c280b081eb 0x129c229804702ca)) (q (w 0x2cba0b2c3c70942 0xef42c286790862 0x48c2628165036b 0x2bec026801b0b46) (w 0x11c2d181b48247 0x161459784c516f2 0x13400d83bd15f6 0xe8418d81a482cb))) (q (q (w 0x14d422e8ae50f0e 0x2e4c2b7833d0b42 0x9b406f82bd0a4a 0x19f41a384070c7a) (w 0x1834091804d0d0a 0x2f9c19841a595f6 0x8042c380e103ea 0x13400d8373073a)) (q (w 0x69407a816515f6 0x10f4064814881c3 0xf1c01781b598d6 0x7d42c3801b165e) (w 0x6a100cafb009a 0x13ac02681ad036a 0x15142d081f50402 0x48c02680e10a76))))))))) (q (q (q (q (q (q (q (q (w 0x195401c40e1834a 0xd5c19e80f50742 0x6940fa81c90e6a 0x6b606181488073) (w 0x5941ce84eb070a 0x161c01c8b2f078e 0x7d457d804d0036 0x2f40ac4165834a)) (q (w 0x10f433c81490652 0x59427584690932 0x2cbc1e380e10246 0x6940fa85870072) (w 0x2f600d804d15f6 0x566452865511a1 0x13ac06280cd0291 0xe459783c7017a))) (q (q (w 0x2bec0d281f50b0e 0x2b5a01cc01b009a 0x56407a83a10caa 0x191401c82c70586) (w 0x2f5201cc12301c2 0xe452b859708f6 0x1b8445140bd8a7e 0x33632788d4818b)) (q (w 0x121a070c56b1861 0x2f605e81238b2e 0x48c50d85971335 0x24c31840bd817a) (w 0xdcc0c983e7024a 0x116c4ae8cb10127 0x1edc59580870586 0x8ac19281fd05d2)))) (q (q (q (w 0x209c488899b017a 0xe450d86011916 0x151c0e081fc810f 0xcc2091c14f0062) (w 0x266c0918c8b010e 0x21e01c80bd1436 0x566360812712c9 0x196c4888827010e)) (q (w 0x180450d8c8b1336 0x18040ac40878072 0x24a0acc99b0072 0x32c40c0861112ba) (w 0x8ac1618b7f03fa 0x22bc0ac8331167e 0x2f40918087103a 0x180450d8c8b1336))) (q (q (w 0x2be42e740878072 0x21c0b0845b08aa 0x2f450d899b1916 0xba2043c0390c02) (w 0xe44cd82ad0abe 0x21a049cb7f01b2 0xe6c0174159889e 0x60601c8a5702cb)) (q (w 0x6040c9c47b005d 0x5660ac8181810e 0x161c3008093032d 0x29bc0ac84c91336) (w 0x24e04381930072 0x113a0acc193010d 0x2dfc06c832f0302 0xe430080df02b2))))) (q (q (q (q (w 0x24e0498671010e 0x32c406fc3a51479 0x21e01c80870126 0x24e40a864f0ff5) (w 0x21c08981650071 0x4c09680cc82b3 0xf1c38d40cd8126 0x2a605488a882cb)) (q (w 0x5660c981590c89 0x60604385a1090d 0x27ca0c9c12711a9 0x1e342de8525012a) (w 0x65e01c867d0e9a 0x42c2358bbb13e5 0x64c1ac81fb032e 0x144c20680390cfa))) (q (q (w 0x12ac261864f106e 0x6bc05e81590226 0x2a604381810152 0x2cc05b86030295) (w 0x229404987d513e6 0x20740938121024a 0x44c0d780a90986 0x24a054c159010e)) (q (w 0x48446a8125858a 0x20dc0d780a9024e 0x21c32781130986 0xc9c66e87ee8303) (w 0xb0c049886b0256 0x262049c2bd058a 0xbe40e689fd00c2 0x81c0af80d3021e)))) (q (q (q (w 0xa402b8ced0002 0x1fbc43580c501de 0x4bc16382b9057e 0x19f404988d5019a) (w 0xa4428981130d12 0xa4a049c64f035e 0x121c26b80930b3e 0x5641b7836d017a)) (q (w 0x2292049c0870302 0x2f60938121024a 0xb0c298884913bd 0x2f440e82bd058a) (w 0x27bc0368098818b 0x43c05b80b3039a 0x277c01480d300ae 0x4bc16382bf0faa))) (q (q (w 0x3bc06288a5019a 0x44c05e881d0986 0x2a404381af0126 0x18145e1803e8053) (w 0x1f5432787ee807f 0x13fc1de80b080af 0x44c0148039005e 0x4fc2f44087890e)) (q (w 0xf1c2528a9d0142 0x24e27f843b179e 0x44c2438087005e 0x9a043c0390052) (w 0x2dac2b5874b07c6 0xc135886316fe 0x21c300802903aa 0x13cc68040278072)))))) (q (q (q (q (q (w 0x2dfc1028cb10a7a 0x754001826b10c6 0x21c30080291336 0xcc2013c0270072) (w 0xb0c15b89b701e6 0xc1358863004e 0xe467781d51336 0xba013c0870052)) (q (w 0x16143008b7f0162 0xe40438b6b004e 0x37c09140998052 0x26406c826d0062) (w 0x2dac67780270b02 0xe4014808703aa 0x2c44a589a4804f 0x2af42798093077a))) (q (q (w 0x12406e82e3045e 0xa621d84ff094a 0x4f44d280b117f5 0x2e0c1e380a31296) (w 0x8bc17180dd164e 0x17ac2f185e709e6 0x10ec01484ab0cce 0x287437c867f0c9e)) (q (w 0xe61d7815a8053 0xd9a043c60116fd 0x8ac0fc4099833a 0x2ce11580d08153) (w 0x2de14f822b1035 0xaea05ec27107dd 0x31617982f50486 0x1f843ee80bb0f99)))) (q (q (q (w 0x34e15e8c38819b 0x28f4043826d01b1 0x132c16e408799de 0x3ce096856081bf) (w 0x1fc440381270ff9 0x48c07981708247 0x4960ce80a681e7 0xd9a043c1d5010d)) (q (w 0x1aa20acc2a50f16 0x942de4171803e 0x60619d88ae804b 0x64e402864d1029) (w 0x27bc32c85a10f09 0x1a7434b884e832f 0x180c3ac41a5801a 0x42c2d880d4836b))) (q (q (w 0x185c32481df0e8e 0x4960fd81248383 0x72606480c30ed9 0x186c0e48101166d) (w 0x756017861f00a6 0x7d613b859f1349 0x9dc25d81211491 0x2ec0e4881318a6)) (q (w 0x5120fcc61b005e 0xec4101414584ee 0x30a403988d3032a 0x82c393856f15fa) (w 0x141d7840d03b2 0x14c017868511f6 0x24fc0ea88ff0c3e 0x7e4030861b03ea))))) (q (q (q (q (w 0x8320fec2771492 0x20403f807b130a 0x186c30f805303fa 0x722040c1f903ea) (w 0x1e40e441fd80f6 0x1c9c57e80731576 0x184524808103b2 0x7e40fe88fb075e)) (q (w 0x186c0fa893f005e 0x20613b81d511fe 0x766017861b0391 0x8241cf855104f9) (w 0x1e43f680010822 0x184346867f00da 0xebc04081d90403 0xbc0fc81fd11f6))) (q (q (w 0x23fc30d81f5127e 0x2da2040c27703aa 0x9dc4d280810b32 0x7e403681c88103) (w 0x7220ecc61b005e 0x1fb4208820b0402 0x5144a2857103b2 0x23ec1d780811432)) (q (w 0x24fc0fc806103fa 0x1a140ea88ff03ea 0x20613b802f0c36 0x5162b78951073d) (w 0xe7c60085a712a9 0x2dac677856f0656 0x11fc3e487cd19a2 0x16b4122867f08d6)))) (q (q (q (w 0xfac30f8053000a 0x79a0e4c277005e 0x19fc10485bd02f6 0x66c3f7417b8d1a) (w 0x122c00281c9010e 0xbc1f5861f00a6 0x72631084188337 0x14c33f814516d5)) (q (w 0xfac2d682450c3e 0x140cd81c9125a 0xfac30f80530916 0x167c4924145805e) (w 0x188449189511652 0x7241f585ad048a 0x9140ad8a510f0e 0x14220cdc3eb0b5a))) (q (q (w 0x72606180c90d6e 0x8240bd83970b79 0x167c3f3417b8cfe 0x1b3c000817b0fca) (w 0x1c4c0a980750392 0x25c21987330e22 0x1f2407880dd089a 0x5140cd84b1172e)) (q (w 0x1cec57e87870176 0x1cbc3938a510dbe 0x1a342d6824502b6 0x204310861b0d0a) (w 0x1d630f802f07d6 0xbc09080bb16d9 0xa43a4409784ee 0xc044164029872a))))))) (q (q (q (q (q (q (w 0x20b2078c12b1802 0x4ac6008121021a 0x9dc4d2862116da 0x1664491802f0176) (w 0x11dc158410d8c42 0xa4085414586de 0x24e427f84ab098e 0x11ac0588205077a)) (q (w 0x1884479840d0cfe 0xeac279810d04e6 0x14c16789a50876 0xa613b802f0c3e) (w 0x5ee3a38a5102d5 0x135c0b280c30ea1 0x2f6c635836d14ae 0x13cc0148bfb0126))) (q (q (w 0x10ec4d282cf0756 0x187c0298277005e 0xeaa014c6211246 0x20b2049c43b108a) (w 0x24c0144097812e 0x14c13b802f059e 0x21142f740298c3e 0xbc4d28029028a)) (q (w 0xa630f805304ee 0xbc049c0bb1801 0x73c541416584ee 0xa2c1aa8cc3058a) (w 0xa2c0c1419b86ae 0x51406181650336 0x248c0178029000a 0x187c02986050c42)))) (q (q (q (w 0x248c04b8277134a 0xb1450f40978c42 0x4840938b6d1196 0x26940178621105a) (w 0x10fc0cd416584ee 0x18f46618c6b064e 0x24c0a28bbb16fe 0x14491809702ca)) (q (w 0x187c029802f0052 0xa63108277134a 0x248c029c12101e1 0x269423f8b6d0c42) (w 0xa60148277005e 0x1642f2843f00a9 0x14c5b640938c02 0x2ec13b89a50c42))) (q (q (w 0x14e3108923005e 0x1ce0ce80730615 0x3240618101027d 0x33ba04bc43b1706) (w 0x30c56840938126 0x146036805081e3 0xddc56281371531 0x1af430f8621033a)) (q (w 0x4063c387730f26 0xfa4059822b1339 0x5162b38278826f 0x168c0b2c22b0d1d) (w 0x66e3e8802e8307 0x2420eac359026d 0x2774432879716f6 0x2e459480610f0e))))) (q (q (q (q (w 0x86459f87d50822 0x7540fd82150426 0x59409b864d0916 0xac0c188b5075e) (w 0xed445b40b98222 0xac09b81650172 0x8ac06880b98336 0x43e137810e8307)) (q (w 0x72a07cc0f91711 0x79c3c5815905be 0x7560f686df03ca 0xbe414881590509) (w 0x7ec0acc35706b2 0x7560f686ed03aa 0x5660f686ed02b1 0x5da0fac1c50ab5))) (q (q (w 0x62c08d41778bd6 0x6de0db8ab88317 0x20520fec59f1019 0x5ec0854087810e) (w 0x80620a86f282f7 0x1eb41a181231006 0x80e26489ba8247 0x203a104cabd0741)) (q (w 0x1a7435088130e02 0x11b429683488417 0x6fc31784e309be 0x1ecc3d287470bda) (w 0x204a106c69703be 0xf14214853b015a 0xdd440580350952 0xa1c0b1815502be)))) (q (q (q (w 0x8e4376872d14fe 0x1fec0f6821103fe 0x21458586970c3e 0x2c9c20788150742) (w 0x11440087f70406 0x1ec02186cf0076 0x1aa407787f500c2 0x8043e581710186)) (q (w 0x8ac64987f9100e 0x1bca042c1230ffa 0x201c04287cd0c06 0x203c3508024810b) (w 0x22c20281fb0452 0x324c29281ef011a 0x165c0d5408d8456 0x166410589f6815b))) (q (q (w 0x1014056880d036e 0xd41ba8383003a 0xe8430f8c93100e 0x76400822b0ff2) (w 0x1bac39f84db03f9 0x200400e8155050e 0x201c2598c930b4a 0x1fe41d082390c3e)) (q (w 0x1a841b5401d8456 0x165c2d1880f0fee 0x205201ac22b0ff2 0x83c40b80ad8416) (w 0x136c3a0873b0d7a 0x187c2598035101a 0x55611587f90472 0x1a8401a80f71019)))))) (q (q (q (q (q (w 0x166c2d4880f0fee 0x7440581551002 0x8e402380dd1926 0x187c04680ff0ff6) (w 0xf411587f90742 0x201c064806d0236 0xd634b80ac803b 0x203c3fb8ce91025)) (q (w 0x139c25c8b53137a 0x20542148ab316a2 0x7fc01b80e50f52 0x202c3fd8c930ff2) (w 0x3fc06e822b16da 0x21a01bc7f50236 0x10340858ba708d6 0x83c0ec810d101e))) (q (q (w 0x1cec3c687470f66 0x203426d873d13ba 0x16942cf8801000a 0x324c3fc801d006e) (w 0x201425980350456 0x3fc48d80dd100e 0x3243fa806d0236 0x48c3fe87f10186)) (q (w 0x1a8444b401d810a 0x1a844884035913a 0x1a8454b40379232 0xa3c00a87011426) (w 0x249435081a4802b 0x22bc34b8aca810f 0x6740ed800d002a 0x1a5c4354015810e)))) (q (q (q (w 0x32e4069808d995e 0x2b60068c5f0e02 0xd5c5d58189066d 0x2b452d831706aa) (w 0x1b4a0aac00d18be 0xc5c0d4835703e6 0x540aa814114ba 0x560ca800d0456)) (q (w 0x55649186971271 0x3418983110119 0x29c4b18166834b 0x225c34b88a282cf) (w 0x99443141ab8456 0x34112821f06aa 0x93a0ecc141036f 0x2424241ef95a6))) (q (q (w 0xc140d486d31386 0x7cc0f781f30456 0x76c006822b14ba 0x320d4c1d9036e) (w 0x6a60d481b786ae 0x22ea038c59b00e1 0x5520ecc8af0d3a 0x1a5c45e41558b32)) (q (w 0x3a43db41ef915e 0x2ac300805909e6 0xc5c1948055049e 0x341158a5d0282) (w 0x340c539405984ce 0xb8437a89d70b32 0xc5c3808a6103b2 0x8ac341867f0cfa))))) (q (q (q (q (w 0x2ae00682f9045e 0x296c056822b1071 0x540d480590156 0x3465c8a5a80b3) (w 0x29c5e889b88157 0x1bdc37a89fb13ae 0x3433e823905c2 0x276437a40ad82be)) (q (w 0xa12074c6830cfe 0x37408d8061152a 0xd6414880e905ca 0x57c341867f0cfa) (w 0xbe405581a503de 0x3a600a81ab001a 0x3a40e689870119 0x16400a80ad0742))) (q (q (w 0x140427982f90356 0x55405581a503de 0x345698a5a81d3 0x298c046415581d2) (w 0x554074800d0156 0x2ae4d883a0811b 0x15f2074c5e90741 0x5560068329064a)) (q (w 0x170a003c0070019 0x37401783a9164e 0x1cb4172815b0072 0x7a436b86dd0df2) (w 0x101404d83b300ce 0x29840af86830cfa 0x150c05f40398456 0x16453d80390b92)))) (q (q (q (w 0x166453984f3044a 0x1c18b81d905f2 0x1c0400a8071010e 0x298201cc00d011a) (w 0xe8204dc22b015a 0x1664539809b0072 0x1c18b81d905f2 0x340468701002a)) (q (w 0x179433683568073 0x23401c822500b2 0x26e28084f3001a 0xebc2e18abd005d) (w 0x2fe2cc8a72815b 0x23400687010136 0x156427480be8137 0x8e417086f70f1e))) (q (q (w 0x19f417c831703b2 0x34115870114c2 0x7a43ba8558817f 0x1a0c33e815f09d2) (w 0xe8405f800682b7 0x5401c856f0136 0xe82003c08d010e 0x57c0ad8173015a)) (q (w 0x1a0c33e84f314e6 0x21c0388059002a 0x34380822b14c2 0xeca01cc599011a) (w 0x3403381b70452 0x88411d81d88137 0x29cc27486750bd6 0x21c02c81db0b32)))))))) (q (q (q (q (q (q (w 0x540fd822b14c2 0x87c2be86b10742 0x1c404d80390ade 0x34380800702aa) (w 0x5541ab4039811a 0x1c01c800d0e02 0x153c65d4007811a 0x22dc35088ae8073)) (q (w 0x20c4350882880e3 0x275c33f8b32811b 0x8ac00380350db2 0x5434181e5001a) (w 0x7cc1d080710472 0x1c1158a5d006a 0x1640db803903f6 0xe8204dc00d03b6))) (q (q (w 0x26c0a040ad83e6 0x1c0a0409b800e 0x27ec5a181e4817f 0x4cc65841558dee) (w 0x1a846574133949e 0x554170415b8d4e 0xb0c09983a10472 0x19f401a807102b6)) (q (w 0x16400a822b0d06 0xca418b82f9000e 0x3404d80bf064a 0x297204dc00714ba) (w 0x88c0ad40bf800e 0x56a099c00d043a 0x4cc0db83291912 0x56a099c141001a)))) (q (q (q (w 0x340fb83570652 0x16bc2ac41558282 0x1b5c02f816715fa 0x248c52780a70742) (w 0x19c47785a509e6 0x19f435089510fc2 0x26c02c801503b6 0x4cc1158035010e)) (q (w 0x2fc0068141065a 0xcb40aa405f800e 0x1c05f800d0282 0x22dc18b803882e7) (w 0x100c2fd85eb0476 0x14541d4856f06ea 0x2bf43d4855d0ab2 0x59c36b86d90a4a))) (q (q (w 0x13a40b981fb03c6 0x2d44998a4f0742 0x19c47b85a509e6 0xcb4099805f0fd2) (w 0x2fc04380350282 0x19fc33e809b00c2 0x76c006822b0d06 0x1e0038059002a)) (q (w 0x5649186a11265 0x1a01cc6091269 0xaf40ad40598b2e 0x21e4de83a080bf) (w 0x26e02c815102a9 0x17e00682c300bd 0x3402c809b06b2 0x2d60028b6a8137))))) (q (q (q (q (w 0x101c322818d02b5 0x161402f80b1017f 0x1640a080070b0e 0x17c05f81408267) (w 0x38c11c8a4c817f 0xcac18b808d00e2 0x50433f867d05f2 0x8ac02c803502be)) (q (w 0x16402f8355001a 0x2bc33d4035801a 0x13441168c6b01c2 0xf6c00480490162) (w 0x19e43058b2f0796 0x54419486c1038e 0x4cc05a83a1006a 0x16842cf80150136))) (q (q (w 0xdc0038141001a 0x3045bc401580b2 0xde05882d4806b 0x161401a81a309e9) (w 0x17c0ad803706da 0x5040068329064a 0x54003859f00b2 0xf1c5e781ac806b)) (q (w 0x2fc0e38b2f0932 0x19e45378a1b08f6 0x5401a81b70266 0xbc00380590282) (w 0x1c02c8a5c800f 0x45d08a5c800f 0x560068683000e 0x1a0c0038a170001)))) (q (q (q (w 0x17c1aa4035801a 0x3400a8701006a 0x86c10a815a802b 0xca434180070002) (w 0xd60068015064a 0x1c000859d14b9 0xd40aa40378d06 0x5419280370e02)) (q (w 0x42ce8141001a 0x257a003c683000e 0x3611588911106 0x22f200ac1230ff9) (w 0xd60158b210172 0x9201bc0070ae9 0x98c49c4059800e 0x1e3c0af8ca9150a))) (q (q (w 0x1964014823d06a6 0x7d202fc007033a 0x1abc35980990066 0x54c3ad875d0d72) (w 0x1534039836309f2 0x1c0ce86590b5a 0x304c10e8c908067 0x8c411b803280e3)) (q (w 0x54c3ad86b901ee 0x55c0ae807306c6 0x8f41a9878f0262 0x67432b85ad0a9a) (w 0x9fc1734033800e 0x1df436f86bd03c6 0x27a442680dd04c6 0x30c064811b18a6)))))) (w 0x17c2808033005e 0x1aa40ed822b0d1e 0xce0ce865700c2 0x0))))
set_option maxRecDepth 65536 in
private def delta3 : List (Nat × Nat) := [(0,11677450286),(1,15704932475),(2,1094496220117393614),(3,129),(5,98967590600843),(6,62266800964111097714302991),(7,657604719695413264),(8,138554169581664),(9,105565599760442),(10,12886147096),(11,842269349062525062),(12,128657491943547),(13,16242131067),(14,968359691993358360),(16,1053944577050763280),(18,316949526648496161897325248560),(19,16711630971),(20,1035941171979313207),(21,516155),(22,53198934853679317580349574),(23,214),(24,136904768463029),(25,2810174313773613260907975620939558361978232847),(26,1135026965348532287),(27,96718234826099057001693231),(28,9335147007963584536757),(31,1121529913650462901),(37,61149599567608198992587028488545640496),(38,16242262139),(39,8633918484847801712763),(40,792728652374745227),(41,15436013623),(42,851282596369686674),(43,1135009370343432208),(44,36876591438811523149447216),(45,14429978780),(46,133606837543093),(56,4422075383229562150595651399180303),(58,356562701026697086049020469262),(64,16643973175),(65,136355683680375),(66,120410952892440),(67,1139547609016713330),(68,3914970573366998548740554527744143),(71,136352394829920),(72,12765696388745191309338),(73,626472924476808984064419119286),(74,1121529913448865973),(75,1094499518719385805),(76,316949526648469116108895805466),(78,66498705311953524133896332),(79,34712057847899794159139143816845982177566975655970),(83,11142297321521979711530),(84,9335169500119573962904),(85,9298276030114432434290),(86,76473745650166568704155762),(89,1531967),(90,76473745663678469111472334),(91,702628066148712473),(94,139102986379445),(98,1094480824941109402),(99,36876702119275416187813944),(102,10470162448),(103,264946674421302480245042307086),(104,12550848575),(105,136902151200949),(106,4612231017211466842174),(107,76473745411448850015985837),(108,9335174031206992150696),(109,309520072839559989372977274906),(111,1139544310683238557),(114,316949526648401579158459105306),(116,124258908258418),(120,8966135553749580988598),(121,12886179992),(122,133053390495867),(123,316949526648469115558536011802),(124,986394433817034909),(126,316948317353714637049302597674),(128,61313176901443586548684687153601806376),(130,124526480426531339891343440),(133,12987084341976316444752),(134,16174211127),(135,6936809037162194616460),(136,639039),(137,138553096355963),(138,56826155056903920744022156),(139,41875590804629670293873445179901853752),(145,10201079832),(146,91280430010248384808935471),(154,869297543829495962),(155,1572927),(156,38690127697123120064577550),(157,94018043199622),(158,98416089710726),(159,124804368777350),(161,12765696388194831515674),(162,102266796621887),(163,92918531571846),(164,95117554827398),(165,99515601338502),(172,2152261491714640152550849351376417330693529626),(176,9335151499467107565724),(177,1504246261309030414),(178,1425471),(180,128655343706179),(181,1504246261309063238),(182,626471110756060686792290656444),(183,316949526648469137000623489066),(184,14698127495),(186,55919534564749182701256838),(187,74051318668901349956501564),(188,309519165923766794971609792538),(189,316941969902780275447195844678),(190,819741454247182390),(191,44131105699797614385815567),(192,119859250684000),(193,8389353535),(194,702614324535320603),(195,1139544311153041589),(197,56826155056903920744022155),(201,1135026963066347544),(203,7637789796320056230011),(205,1515583),(207,8855085735304879267855),(208,864770299802419225),(211,1504245711217672206),(215,138550948356192),(216,8486488680436449329271),(218,8080376546100734115868),(220,8633913997743332073614),(222,316949526759190128341163630617),(223,4612231017210124419128),(224,21270183533375360719076945436978380862),(228,118207164792929),(229,38690127764680963369918514),(234,2152196156503189161312645440764359514509230094),(235,1035927979517992976),(238,1035941176207663182),(239,1860057023036440638),(245,316949526759199150935326048312),(246,1945625415956480062),(248,8486322008206566809616),(249,76473745663680669208248497),(251,136902151110825),(252,136348972277815),(255,1891582220428034110),(256,968360241749172248),(257,9335038895728836690060),(258,9335174031209609765079),(260,1017933926738837618),(262,1393962652810188409656600762636255324065398818),(264,1927611017446998078),(267,1139544311152943261),(272,8633923006042299809964),(277,183),(282,1139544310817661106),(286,1909596618937516094),(287,9150512881256066572303),(290,131955220938833),(292,38690127751168515153149978),(294,837769598330101906),(296,1089971177462849682),(300,38690238400125353480118301),(301,61816606602597945616106508825641254994),(302,12483764403),(304,39881018436209064370942578692989845566),(305,896306371543924372040243961903),(308,316949526648509678744729436222),(309,139102986346675),(314,5608467803127399104609),(316,12214329398),(317,95667981844526),(325,136903694753961),(326,1135039063197065312),(327,12483674158),(330,9298276025712023183453),(337,4612231017210392854588),(339,111225640025575111036100625),(349,106115490021547),(356,135),(360,9187514482735061278822),(363,126456051982432),(364,1080977169931051089),(367,12952510521),(375,40378910957826702979554892195742318618),(382,12987052816778924785689),(390,309520677302469789538792636433),(391,37783285803524145505853482),(411,9334921798841533825192),(418,98967590625448),(421,623992510003987374281532899375),(423,138553096110173),(425,316949526648266447527789019174),(429,38690127697123120131727374),(436,38690127764680963302768678),(444,4722884429816101527578),(445,9150269686871960772624),(453,1630431716156735555),(456,767581161964239406854509576230),(464,1982578),(465,139101174456477),(470,1139539913106481325),(481,106115490013355),(491,14429937727),(496,118210386018368),(517,309519165923712734181814820878),(521,111225344855148633803726895),(522,10537279627),(523,37783101309046414865981457),(528,9298140877039728304144),(551,121510666248348),(561,14631510227),(576,1089973374069727248),(579,138554170097787),(582,15827788350986566361114),(603,132504104575133),(604,1974499),(621,12765628834750780792858),(631,309519165923789295375412863002),(633,15705358563),(641,16980074653),(642,810742502202146832),(644,14429536280),(665,12886147216),(677,9298280542513239957673),(689,111225898279992691517685777),(699,132504104698001),(705,1121523863249158325),(730,767579650770084912868771586086),(739,1121523315305357481),(766,126458199982199),(769,14698029195),(789,517290344804090521748420257033196610723888),(793,810742502202245148),(832,113259899387982),(839,12215238719),(851,1080962878159519856),(852,14698127502),(854,152463948567078497995445275019153089290274),(858,9262121056),(865,707145415577878624),(866,14794739135668052885538),(871,11745312907),(873,8929070911221921120426),(879,3547439),(883,9150454358654328406168),(886,3547447),(888,14698537099),(893,108203214751035348977377327),(896,139104932995265),(900,3547457),(906,12953542813),(910,42040648761796488061335077206675144752),(912,13577871061738244931632),(917,3481935),(918,3514703),(922,98967926169768),(927,3514715),(930,80273610948709),(933,128655343706208),(935,1139544312226996437),(936,1035908187906162790),(939,1080944184179867760),(940,702641815480746012),(943,3383655),(946,14020088508102268911676),(960,869296444452053046),(962,1053922586415644778),(966,3481969),(967,3481963),(979,102814740168732),(980,3449191),(987,124806650757288),(990,302093037066712479041694851134),(992,134706416558269),(994,94905289007684416478355482),(995,842273196279382070),(998,85772108693601),(999,58337533795946528882434106),(1000,14429921343),(1053,132504104665233),(1060,106114483200145),(1062,927821796849270862),(1066,981864992377716826),(1067,7121253952752112631854),(1072,869293696008462448),(1073,98968060395688),(1074,106115221594269),(1077,1135006073687965820),(1083,1053955574985613390),(1089,7121262966551994310710),(1091,9335133471323024957615),(1092,8043618165941666365563),(1191,73450766923757856256327884),(1192,783705507583754289),(1195,12322934001327489499206),(1212,66498447057536491931697290),(1215,3481959),(1221,309519165923766777377276010522),(1222,13208413754460270772294),(1224,116562259992721),(1231,9150292205975515480184),(1233,136353804632183),(1234,136354878374007),(1236,1261583),(1241,13892821131),(1250,1253430),(1253,869298643206905995),(1255,3514721),(1259,3449143),(1260,15532689968908091187238),(1262,3383643),(1263,9297996781647895527547),(1268,1134987379708313724),(1269,864771402066083904),(1270,80273610948704),(1271,837749804301860922),(1272,837755852756664378),(1276,139102986444973),(1279,657604169670852686),(1280,1080966725309087856),(1283,12765583798204147130397),(1286,1117005969500332110),(1287,819735405792378934),(1292,1135043457754038391),(1293,139103053766856),(1294,3416445),(1295,1121530462063755417),(1298,118206761541661),(1305,1117021362663121002),(1307,623996740321928747607938793624),(1312,102814740168794),(1320,3383631),(1334,118207299010656),(1335,1139547611231781052),(1341,133605831123122),(1343,3449203),(1347,3121515),(1349,9298010295746184970396),(1351,127243944051481690294075442),(1358,12013617286),(1362,91277847263391892178780174),(1363,1499274),(1368,120406926213216),(1371,1396179110363332663),(1375,1139544311555596466),(1377,1035927976296177703),(1383,1094498968963571893),(1384,73450582456316567458594962),(1390,10268786742),(1391,916112505662629218849355423799),(1392,2028404386284037923462673126735878),(1397,120409141239978),(1399,32644945066126123295170586),(1403,8929066404872709161106),(1405,138554706968699),(1406,3416427),(1407,1135026962529476624),(1408,5756041755717075517537),(1409,9298249016208954138736),(1412,6863008549519725232191),(1419,9298086821201158496334),(1420,113809252540462),(1421,1139544860908855483),(1425,9298276039463032750258),(1428,13577366650333239574576),(1429,9187577558973267247304),(1434,990912328639283375),(1436,106115422855313),(1439,837768498281513018),(1443,12953493680),(1445,13356005721448725102666),(1446,515043508832489561450664263814),(1448,869296994879168658),(1449,1859759),(1451,10335953035),(1452,136905573081145),(1455,129206441525326),(1460,1117024661198004336),(1469,1163291),(1479,8634067138824709456076),(1482,136902151151773),(1487,864790096045736000),(1488,132504104698031),(1489,12550643854),(1492,864793943195304000),(1496,139101174431901),(1498,995415378779332754),(1501,1121529912375124149),(1507,85221144526906),(1516,134156727500975),(1518,9150287705671201398812),(1520,981886985562972214),(1523,128106058154153),(1526,102264783110202),(1529,221199),(1531,6641602578040793268321),(1532,100066027552785),(1537,120956816359563),(1541,14429872266),(1542,96217066496016),(1557,9298248963432396005392),(1565,12953550905),(1570,139101174341777),(1577,10537255051),(1578,11745337483),(1581,940892767316663763386097369196),(1586,9335151511563212128460),(1592,1139516820946280621),(1593,1135041812513849533),(1601,102816283967549),(1604,136902151053457),(1614,810742502202212376),(1616,1053941280395296874),(1619,927840490828922958),(1620,8486430115490425069607),(1623,98967590600800),(1624,1139547611231748280),(1628,136905372475561),(1629,1139516821147631786),(1630,6641602578040793202785),(1633,1035926881885814886),(1635,833264898989719648),(1639,927827295346630734),(1640,9298140881440928964701),(1646,106115489964177),(1651,113812004118673),(1653,1080949682677350497),(1654,11745312913),(1659,8966135553199758000274)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready3 : fits4 (runProg 6 (evenMask 217) (bank2,get4 bank2 0) prog3).1 delta3 = true := by rfl
set_option maxRecDepth 65536 in
private def bank3 : Store4 := carry4 6 s2242575 delta3
set_option maxRecDepth 65536 in
private def prog4 : Prog := (q (q (q (q (q (q (q (q (w 0x2cfc03382230fa9 0x17e18b83291152 0x1b9c039c0bb005d 0xeb2046c05f0456) (w 0xcdc57586d3000a 0x26e017822b0e6a 0x19c3ea8cdd0f9d 0x232058c05f1152)) (q (w 0xd540c4833701ae 0x17e115805f0162 0x3fc164817f1099 0x8ac36980c501f6) (w 0x33744318220811b 0x2360ed8735011a 0x18cc25a8b7b02f1 0x18404682f9062a))) (q (q (w 0x21ac6508ca710c2 0x2c61118071043a 0x3f4319861f0065 0x2c459f819d04b2) (w 0xd040fd8071075e 0x32842b88ca7001a 0x874111886b10c2 0xfb45944033800e)) (q (w 0xc2437b8aef0f1a 0x3740818b3f0f8a 0xcc35486330236 0x1840fd8ca10ae2) (w 0x88c4358ca710c2 0x57c4ec4033843a 0xa440148cc303fe 0x2cfc19983550b3e)))) (q (q (q (w 0x1aa408d810313be 0x874006834100c2 0xa600380330446 0x187c11c81e106d1) (w 0x2c600383410492 0x17a42b682eb0785 0xea41f685bb0ade 0x1e1c39f84290122)) (q (w 0x3740ef821101ca 0x167c66140b9800e 0x46c3db80b90c42 0x1c842b640b980c2) (w 0x24409d83a907da 0xbc3c3873f0192 0xe8430f81df0422 0x3ec07f84b50172))) (q (q (w 0x193408d863301ba 0xcc01480710e2a 0x21ac033850510c2 0x1840fd8ca70f6e) (w 0xb3c02f800d0682 0xc4c0464029800e 0x19c654405f8052 0x167c1c8808d83e2)) (q (w 0xbc4117821d0456 0x7fc4eb81c70626 0x23da048c0070682 0x53402f40b9833e) (w 0x2dec07b40bf82a2 0x6741a9815715c2 0x2fc01087d50183 0x1ac3f187d90fce))))) (q (q (q (q (w 0x1840fd806700d2 0x341a0821d0376 0x302010c00702a2 0xd0403088a910ee) (w 0x19447a88f111ae 0x17c00387db00c6 0x6ec0a681fb0042 0x860a8800d043a)) (q (w 0x40436f815703c5 0x17e0ce83410f26 0x22a402f82451651 0x7ec47a88fd017e) (w 0xe840f980b90376 0x3401081f90c3e 0x73410e806102a2 0x1c540664063843e))) (q (q (w 0x914594805f0faa 0x18c03387e70fde 0x7e430f83a103e6 0x6ec03081fb0042) (w 0x2e40a8800d039a 0x75a010c21d043e 0x2bac02b405f8b3e 0x244006405795fe)) (q (w 0xe42031c02102a2 0x14ac03187d515c2 0x15c0ff802513ae 0x7340dd81fb0cba) (w 0x1a41a0821f0172 0x17c3ec87e300d6 0x8ac0468151001a 0x840e3859f0fca)))) (q (q (q (w 0x96003821d00ce 0xbf401780bb0f95 0x16f43c887e1139e 0x19e411f84ab0a4e) (w 0x7ec01287ef14de 0x1f9410f80b9039a 0x19c0e880210b3e 0x87c1228007043a)) (q (w 0x3740584025843a 0x1f5424080610236 0x19c01283a10da6 0x340e681c70456) (w 0xa12012c21d02a2 0x8ac2cf808d1876 0xa9c47740578682 0x17e3ed8027047e))) (q (q (w 0x26c038864d11f9 0x71c0a6815115d6 0x18e0128021039a 0x7b4031805f16bd) (w 0x2e437486ed0f1a 0x341a0821d043e 0x1c012802102a2 0x54400681cd00ae)) (q (w 0x77202bc21d0042 0x8401280570b3e 0x11fc34040218456 0x333a012c5c70446) (w 0x13c401f4057972a 0x287c02b88ee807f 0x9465382bd0c0a 0x8ac0ee8a0d005e)))))) (q (q (q (q (q (w 0x2e5441340258042 0x2b3c04b8b8e80af 0x12f425880570876 0x20da02bc4ab007e) (w 0x15c40a8121172a 0xbc30282bd143e 0x12c3c889cf0216 0xfc2358525081a)) (q (w 0x2eec1d2814f0a8e 0x33aa025c007012a 0x12c5ca802f143e 0x181415e802503f6) (w 0x8a429c81d68097 0xfc01c40578456 0xe9402b85470096 0x9403380951776))) (q (q (w 0x13bc445404b829e 0x5f43e38a191036 0x37401c8a3316d2 0x46c2cf82290192) (w 0x268c4d280810fa6 0x19c030822b0096 0x2ac41a5404b804a 0x46c1aa80c90622)) (q (w 0xfc01c82bd172a 0x2eec1d2814f0a8e 0x25402b802f012a 0x19c030804b011e) (w 0x88c6574039804a 0x9403387e10042 0x287462d403f8072 0x1fbc59485710f12)))) (q (q (q (w 0xb6405c87e70bd6 0x8942cf863f1962 0x14140eb818d0312 0x19c342802103f6) (w 0xe400680250102 0x96003803f0456 0x142cf80930065 0x1edc0148cc301e2)) (q (w 0x20401780250446 0x8ac01c800d0c42 0x48444b40218042 0x2ec012c81b0ff2) (w 0xbc00682bd10ca 0x841d080830c3e 0x10ec1d0400d8456 0xa630283a08043))) (q (q (w 0xe82019c6090741 0x179c1d040398bca 0x12e27883a0807f 0x94202bc0070699) (w 0x172c224405f8b96 0x19630083a080c7 0x18ba034c0070c59 0x10dc1d0406b800e)) (q (w 0x20e2e5844680e3 0x16e2046c0070cd1 0x1c085408f800e 0x24e00381ca8123) (w 0x7aa04ac00703bd 0x1c0f64097800e 0x2e600381fe8137 0x8f205fc0070421))))) (q (q (q (q (w 0x29ec1d040c1800e 0x3363a783a0818b 0xe8206bc2050741 0x172c63940e195a2) (w 0x3c62e587c081c7 0x158a07bc00704d1 0x2f641d040fd800e 0x42e2e58c2a8203)) (q (w 0x2c0a098cb230741 0x29bc1d041338b96 0x53655f83a08283 0xe820a8c5cb0a95) (w 0xe820a9c00705de 0x1c1a9415599ee 0x59e003835a82b7 0x45a0b9c00706f1))) (q (q (w 0x172c57d41178b96 0x5f611a83a082f3 0x4e2002c0050741 0x253c1d04139800e) (w 0x39600380e482ff 0x5ba0c6c5cb0da5 0x1741d0416f800e 0x5b60b683a080bb)) (q (w 0x6a0cfc5cb15ed 0x172c026401b8b96 0x36606c83a0809b 0xe820c3c1870741) (w 0x1c0de41a3842e 0x3d62e580f4834b 0x56206fc0df0741 0x1c04c4159800e)))) (q (q (q (w 0x6a600381c08133 0x18aa0d5c00703a9 0x1c0bd41ad800e 0x2d605a83a0800f) (w 0x14220bdc12d0341 0x3e00789ed0256 0x32436780c319da 0x12d424680be8343)) (q (w 0xaec0c641838306 0x221a0c6c3170456 0x27a40c683171742 0x1e9c06e861f0306) (w 0x13c520822b0f8e 0x16a442685a30f0a 0x68407d80c901fe 0x17ac25a80da809f))) (q (q (w 0x4f465d803913d2 0x13c2ce8a01002e 0x4fc3c285a9109a 0x3ec07f87a71482) (w 0x3242d181a101ba 0x1e9c5128ba8802f 0x68406480ff002e 0x13e3c780c08073)) (q (w 0x36e4958a071069 0x32bc07dc12d0245 0x3243614123973e 0x60e11c8092827b) (w 0x30c20a80c9141d 0xbc09587d3031b 0x6de20a8adc8343 0x2242034c1a900d1))))))) (q (q (q (q (q (q (w 0x6344d187bd0b4a 0x228423a80c71132 0x2f84441889d172a 0xe8c1ab85770522) (w 0x206c5d8832b0992 0x4ac090888d0fa6 0x225c2558279025a 0xc9444140c78ff2)) (q (w 0x31143c0835906aa 0x49e0938896831b 0x2232063c9c5018d 0x6dc40d8127031a) (w 0x19da012c025024f 0x2ec41ab888304e2 0x4b444b418d8656 0x1fe4063818d111a))) (q (q (w 0x1e02012c025024e 0x225a093c7f913f2 0x1f4c06381270256 0x225a063cbb1004a) (w 0x1f4c063888d025e 0x943e98bf9004a 0x48403987f8804b 0xfa063c81b112e)) (q (w 0x63c1ac4127845e 0x4be2b785c8825b 0x1cc3fc81a1018d 0x36c48e4073912e) (w 0x36e0c28910818f 0x27aa00bc017005d 0x5ec06184150192 0x5ee0178015118e)))) (q (q (q (w 0x3241d1818313dd 0x30c30f801b082a 0x2ec43e882910992 0x3e064800e830b) (w 0x8ac01281850186 0x43c0c54185805e 0x6140758c530076 0xcac01780c31762)) (q (w 0x6360618a6c830b 0x6c30f82990305 0x32c039418f8056 0x5ec2818013031e) (w 0x13240178185002a 0x24a0bdc0f30027 0x9419283550522 0x30c3ac41858456))) (q (q (w 0x180c01780c9031f 0x6860908013089e 0x88c045c12d0115 0xac11c818517ee) (w 0x46c07f803d103a 0x324061875900da 0x311411580250c3e 0x286c00d802f0242)) (q (w 0x3fe0bd80130342 0x32430180c313d9 0x9ec05881aa825b 0x248411580250c3e) (w 0xd62012c02b11ba 0x2f1c012821902ea 0x1b408d80dd008e 0x324096801b031a))))) (q (q (q (q (w 0x4c11580ff005e 0x74017404782f6 0x20a2023c013008e 0x1f343f08807023a) (w 0x32ba009c013008e 0x28c1044047864a 0x17ac09340b181c2 0x1494206805881c3)) (q (w 0x7ec114803119d6 0xc615e8b4706aa 0x15a02cca7f0171 0x1a02bc09b0e12) (w 0x2a9c5074007881a 0x1ec00f80610272 0x169466140ff9632 0x16843c2819d01fe))) (q (q (w 0x51c17b8b3f032e 0x2a7409d81490296 0x29400f807b1632 0x1bc4c8840281ff) (w 0x49e233802e80df 0x4e61b8845512f1 0x13a405c8239151d 0x4ee3c2875113de)) (q (w 0x2caa0bac5a500a5 0xeec222417b88ae 0x31c45d418586e2 0x283c3108750818f) (w 0x6c42fe41978b4a 0x121c135824c8343 0x116409c41a98006 0x4640e48cbd0106)))) (q (q (q (w 0x51c0a489ed00ee 0x2d32041c0a50296 0x3240c681c9028e 0xdb41ef81850176) (w 0x100408d8049079e 0x1112024c5a1014a 0x119c011838d06de 0x7240aa4023814a)) (q (w 0x16942798083153a 0x7c4ff80770b42 0x100c03d83eb014a 0x8e2d280490046) (w 0x100a024c11901fd 0x46a024c049024e 0x8c0248401093e 0x3144c88b008047))) (q (q (w 0x44454e89ed0276 0x13cc039842907d6 0x1aa437885a50342 0x126c2d081030352) (w 0x8ac01183ff0236 0x5ec4c84049814a 0xb24024407b883a 0x2f1c09281588093)) (q (w 0x237449089251246 0x20e04d86df01ba 0x2dc08b845518c9 0x115c03880c708ea) (w 0x1cfc214810700de 0x641f58111017e 0x1ec00e81210f4e 0x44404187cd0836)))))) (q (q (q (q (q (w 0x1be079801907d6 0x20416b807b0f99 0x29405d80c900de 0x16842d2822b00e6) (w 0x4442d480010b36 0x46c1fe83fb07d6 0x124231802307fe 0x48c054813080df)) (q (w 0x51c0a5813b00f6 0x6340e481970292 0x1bc07580ed1816 0xbc05d80c90032) (w 0xffc08d804908c6 0x16842cd84f30046 0x29411580730b4a 0x8e1f581110852))) (q (q (w 0x60a024c0630009 0x994055406381ea 0x2b0a037c3550972 0xac000822b0b32) (w 0xbe406e809880e3 0x19c3f085770236 0x225c086859b11de 0x1c455280610456)) (q (w 0x26c36f8001124a 0x8ac44b810d0056 0x1c63a588af0b3a 0x1e603c807d0d69) (w 0x2adc080817710ad 0xd5c12e81b905f2 0x225c0ed8b4706b2 0xac05c89d70456)))) (q (q (q (w 0x1ee492874b115e 0x2adc5a8814d1259 0x2d4c47780a1061a 0xac11588970b52) (w 0x275c3f08caf115e 0x7ec10a82190426 0xac493807b0172 0x24943a588af00e2)) (q (w 0x46a00bc01700f2 0xb5a00bc01700f2 0x5c03cc22b0b4e 0xd5410a8046802f) (w 0x5c1488c7106b2 0x7ec17c81ac808f 0x1ecc148835906aa 0x249c14680950f0e))) (q (q (w 0x11c008892d00f2 0x22ba03dc0171256 0x1ea03ec02b01a2 0x1ee115807d0b3a) (w 0x23c65785250b05 0xd540fd82150426 0x2543c3807b06b2 0x1674493828d00fa)) (q (w 0x5c14880470022 0x5ba008c22b00f2 0xd8c1af828f033a 0x229c015854d02d2) (w 0xd8c32a8ade802f 0x20ec45f404786c2 0x1ee05d88d880f3 0x1ec3ff829900f1))))) (q (q (q (q (w 0xd7c0d380670fb2 0x14543b3872d0522 0xd741b1887302be 0x19e2cc88e10c42) (w 0xa04033859b11ad 0x1bb40608003045e 0x57c28a876912fe 0x165c2ce88730682)) (q (w 0xd742cc88e10c42 0xd7437d406786c6 0xa5c02b407986c6 0x19d43ce82f90d8a) (w 0x211c46f862304b6 0x3dc2f5820706ca 0x2e453f85d90466 0xd8c1a0806711ca))) (q (q (w 0x1f647483610c3e 0x239c14d8c8300ad 0xbe42da405780fa 0x1b7c3768037014e) (w 0x57c4c687690e12 0x81c1a0836306ba 0xde14d806711ca 0x2e8c3ff811f1041)) (q (w 0x1b7c0f3806100f6 0x23840af80790ed2 0x22fc10383410b3e 0x1ee03388e510e6) (w 0x23c0328b590501 0xc2aa88e9045e 0x1e1c06080a71696 0x239c36f86ed15fa)))) (q (q (q (w 0x1da43b0875f12fe 0xd7c0af8079006e 0x2394103834106c6 0x237201bc8e300ce) (w 0x1e1c0f285550826 0x69c3978a510dbe 0xd7c1ae81031352 0x19c47282070682)) (q (w 0x1f6471865711b6 0x1cac041c95711b9 0x235c03e80998182 0xd7401b88e10b4a) (w 0x19c472834106be 0x8bc2b78056806f 0x1e3c2ec85571696 0x3040ca819914fe))) (q (q (w 0xdc026816f0172 0xd8c1af807b11c6 0x22fc103834106c2 0xde03388e510e6) (w 0x15e1af835d0105 0x33426280d702fd 0x155c2b78673016a 0x19402b872715fa)) (q (w 0x19646b836306be 0x1dec03dc72d0105 0x238c03288e91696 0x23642d2859f11ae) (w 0x187c30d88e111ce 0xd7401b86850c42 0x19c472836306be 0x23843108078806f)))))))) (q (q (q (q (q (q (q (w 0x1ea45a588e30b3e 0xd7c393872915fa 0x1f603388e506c6 0x18845a5864b009d) (w 0x16942d088e111c6 0x23941a0836306be 0x20c46b404f80ce 0xd7c1ae807d009e)) (q (w 0x262027c06711ca 0x237204cc35f06ba 0x5fc255846b000e 0x640b684c1098a) (w 0x1e4470859f009a 0xd041af835d0132 0x239402b87290f52 0x194471400780ce))) (q (q (w 0x186c47088e70b3e 0x1c34286210c3e 0x1e03388e507d6 0x304001822f050d) (w 0x1e43b4897f0dda 0x1684470862102be 0xc5c00388d70b4a 0xd0402788e9005e)) (q (w 0x69c5f981428007 0x30405f872b0e7e 0x21cc0018036800f 0x23a403e80828007) (w 0xd742cf88e300ca 0x186c47383eb06be 0x239434280530c3e 0x1a00cc87300ce)))) (q (q (q (w 0xd7c1ae88db0cb6 0x1ec3b3400786c2 0x12c4708079006f 0xd7c1ae80070162) (w 0x2394439834104ee 0x5c47188a700ce 0x162003c0030032 0x6400380470caa)) (q (w 0xc45388730682 0x168446b400791b2 0xc00b88e3000e 0xe00388d702ea) (w 0x168c1c540078b52 0x1e3c287816b0b62 0x2e406087a90e56 0xc1b1835f06ba))) (q (q (w 0x2384015800711ae 0x263200bc06711ca 0x5c01388e7006e 0xd8c1af835d114e) (w 0x235c03388e511c2 0xe40014007800e 0xc2d388d9000e 0x18842d388e0800f)) (q (w 0x223a001c003000e 0xe46c80030196 0x5e417b80a3033d 0x6c0bc81030196) (w 0x32406189e8800f 0x5e400381b3002f 0x2c5a003c649009a 0x4cc08b87bd0b4a))))) (q (q (q (q (w 0x185c00d81a5053e 0x8ac039401988ea 0x27c03440198032 0xc0c039820d053a) (w 0x17b415180d50456 0x201440a87f3101e 0x1e943d980190ff6 0xc00d8617012a)) (q (w 0x30c064899e8033 0x4ac3f6802f006f 0x24b200cc0191026 0x2bfa023c8370242) (w 0x46c094801700da 0x44c38a80ed11aa 0x1f441ac4017808e 0x8ac347821b005e))) (q (q (w 0xc9410a8b08808f 0x31c4115835506b2 0xf5c3e881650097 0xdc421a8b34809b) (w 0x2f9c2a3404f81c6 0x11c320847b0c7e 0x1f5202bc5a70fa2 0x4440fd821901fa)) (q (w 0xd64023802b116e 0xa7c03587ab0f1a 0x1a3445d85ed0a4e 0x8ac4458047116e) (w 0x11e01588b30ff6 0x11c02b80f1009d 0x13445e87d10b4e 0x5941eb80bb0056)))) (q (q (q (w 0xd2015c7d106aa 0x8ac0a287d10096 0xbc11580d10056 0x2cc2d381448057) (w 0x2c401740478456 0xd4023802b09e6 0x5142d180b30456 0x12a015c0b30456)) (q (w 0x8ac01581450336 0x79c015c1370166 0x11e01581e4806b 0xa02025c02b0509) (w 0xac143404d8056 0x15e01581be809f 0x25202cc02b0125 0xac04b40658056))) (q (q (w 0x1a601587bc80cf 0x2fa03cc02b0135 0xac000407b8056 0x1f6015871c8003) (w 0x54a041c02b0545 0xc57040938056 0x25e015815a812b 0x39204cc02b04c1)) (q (w 0xac06a409b8056 0x28601581a4813f 0x28e001802b02b1 0xe001802b0355) (w 0x18a018c02b0061 0xac00c40638056 0x19c07080588033 0x1260248bb48057)))))) (q (q (q (q (q (w 0x2d42052c22b0dcd 0x8ac51b40a78456 0x2ce004818a8157 0x25c3c38507011d) (w 0x161c06c408f80ca 0x2e543808141015a 0x25e5d881890656 0x193441d80691289)) (q (w 0xdec14a891d129a 0x2b6148812b053e 0xb2c0468191025d 0xd641ab8b4705f2) (w 0x101420787cb0452 0x1944e787b30122 0x186c034880f00f6 0x64c00a80731026))) (q (q (w 0x5640a88050962 0x2d619383230a09 0x2a204fc4b1013d 0x12e409840b78346) (w 0x8ac061832300aa 0x1f3411480aa8173 0x2e403780a48157 0x57c026406f8156)) (q (w 0x2f74416822f015a 0x1c5402e8131199e 0x166401c84f30002 0x1bb4090859700de) (w 0x8ac039808100f2 0x2f741a780988073 0x21340348756809b 0x24416c84150192)))) (q (q (q (w 0x12c442a405d8186 0x108420a80c913d2 0xdc3f6406f8186 0x134037805d08ea) (w 0x1d1c090812b0072 0x8ac039808100ca 0x2c4022813e8073 0x1aa40b887150952)) (q (w 0x30c010822b01de 0x1f3406481b48043 0x209a022c0c30042 0x5c089864d0e2a) (w 0x5e09080450072 0x196c05283171039 0xe60028827030e 0x11606480c30369))) (q (q (w 0x46c00080dd0145 0x1d64053806d0202 0xc5c061881d1056 0x2fdc05285eb0446) (w 0x1401c81870142 0x20d40648c45008a 0x20409087cd17ba 0xe600b822b00e6)) (q (w 0x2f401f80210091 0x2a405380df0066 0x30c5d883a30656 0x2a200bc0170072) (w 0xe60098bb1017a 0x1fb408584750141 0x11d42f680a08093 0x32420a803713d2))))) (q (q (q (q (w 0x30c01c80070092 0x5c095822b00e6 0x2c6c55b881c800f 0x20dc37685eb0026) (w 0x6c02b807900ce 0x2f7441a8045053e 0x48400b80070f9a 0x1e11580730102)) (q (w 0x20b4376815f0095 0x196c00085a500f2 0x209c3d3881d0b52 0x324022829f0236) (w 0x4843e6883500ee 0x1c11580730102 0xa7c031802a8027 0x27bc444802308ea))) (q (q (w 0x339c06480370d52 0x7244d980c300ee 0x8ac03980811366 0x13a003c0070026) (w 0xc3a009c2390c3e 0x15c40298751011e 0x328443585a5033a 0x8740fd88610016)) (q (w 0xfa005c2190002 0x1684043800b0052 0x162005c2cf004e 0x187c11c817305be) (w 0x74c0848a8a802f 0x2c1ac8357005a 0x29c6448017010e 0x46c01180c301ba)))) (q (q (q (w 0xb3c01380770192 0x1f344d981c88017 0x1e9c4f8881c8047 0x1dc064800b0236) (w 0x48411580730046 0x34c5fb400b800e 0x8e644881d1672 0xd1459f80ed0269)) (q (w 0x4840118b951092 0x1e12011c0071912 0x1034168840b0b3e 0x9c0fd886102ce) (w 0x45ca8415059e 0xb3c30f80628053 0x55c0e180948057 0x234025804702ba))) (q (q (w 0x1b7c37680e705b6 0x1e402c80030f66 0x2a1c131400380ca 0x167c35387850eca) (w 0x1bc0018053021a 0xa44015802110aa 0xcac4f4802906b2 0x184000808905f2)) (q (w 0xb3c013811b19da 0x1d145ca8c891092 0xe06480c3082a 0x103426d89dd0209) (w 0x1a9c4f4806f0f0a 0x14c08680d90b3e 0x30c42a8b950c3e 0x10a400b80e88053))))))) (q (q (q (q (q (q (w 0x5e11580730136 0x1a9c1ab81fb00f9 0x137c03787010656 0x3bc42a8029002e) (w 0x329c3db800301ba 0x30c424841510c6 0x4ac1158073172a 0x9c64480c90016)) (q (w 0xe0038023059e 0x18cc10e8051031d 0x9c64480c90062 0x333c0038023059e) (w 0x5e00181210016 0x864000800d019d 0x46c01e802d03f6 0x1034061875900da))) (q (q (w 0x4342cf8831105e 0x114413801700a6 0x32240118003199e 0x48411580730192) (w 0x722001c00b000e 0x16643f4400d98a6 0x1f7c3f383af00ea 0x187c0eb80210b3e)) (q (w 0x32e428240178456 0x46408a4023896e 0x2d42828357039e 0x1a2014c0c3172a) (w 0x11ac04b842115fe 0x1f6c014828b03ee 0x8e5ca80230fd2 0x2fb40a881f10025)))) (q (q (q (w 0x2cc18a832b016a 0x1e413a86ed0082 0x2e54011801b003e 0x5c0618c0d0002) (w 0x2c3ed800d00c2 0x4ac00380030f9a 0x13a009c22b00e6 0x1e411c81f10dda)) (q (w 0x2d40138bed02a2 0xec05980f90406 0x5c4010827500be 0x400b801301de) (w 0x30c0068061181a 0xc3e687db172a 0x1c095822b00e6 0x743e640038016))) (q (q (w 0x16b438a8018800f 0xd40b386ac8017 0x15c035800108e2 0xa440fd821b04aa) (w 0x203c1aa8357014a 0x27c17c81c50016 0x205466885ed0106 0x1fcc40488130072)) (q (w 0x1b7c03287a5100a 0x8ac039861f00f2 0x11ac048400b8036 0xcac4e58cd10516) (w 0x10440080b3081e 0x2e5400f82751366 0x6c03287470016 0x21411580730c3e))))) (q (q (q (q (w 0x3403087cb0186 0x2e00180070402 0x9d419380410165 0x30c145801f193a) (w 0x1c5ca8201001a 0x1fc13a40138006 0x300c0e440179366 0x2e540098477015e)) (q (w 0x5c042800b000a 0x1c10080c3001a 0x27423440138006 0xdd401d80411806) (w 0x1cb400f816304ea 0x64c00a807b08d6 0x103c0098081016e 0x2c00b8801000a))) (q (q (w 0x8043e5800d00c2 0xc04280070186 0x4f2001c22b00e6 0x26cc0c640058186) (w 0xec08780b2800f 0xcac5d8811b031a 0x1c420b89268017 0x249a006c8af124a)) (q (w 0x248c0b389510b2e 0x30c075800e8027 0x1ca007c003000a 0x167c000822b0026) (w 0x143f081af001a 0x46c005892d00c2 0x3c0c68c550002 0x4d4001800711de)))) (q (q (q (w 0x3c08d818d0086 0x2d5c4f640078006 0x32416780c3178e 0x167c16b80928017) (w 0x12d40b9898b124a 0x36c48888290612 0xcc0b0400d915e 0x34496802502fa)) (q (w 0x36c0c0822b00e6 0x1f842bb8927115e 0xc4038829023a 0xb410c80a70002) (w 0x20a408e87e1029e 0x42007c003100e 0x331c1aa40118b46 0x344968c4506ae))) (q (q (w 0x15dc493800f049a 0x4b4064822b00e6 0x46c01e80090016 0x1f84008800100da) (w 0x201c0038829023a 0xc94496400f8006 0x8744938caf001a 0x3611582290446)) (q (w 0x154006808b0059 0xf40088001001e 0x1cc004806d0236 0x2c09680c90456) (w 0x1c414811d0fc2 0xc0c68003100e 0xe02d80018176 0x3ec1f04005800a)))))) (w 0x105400280010176 0x2ec29940038006 0x1780030002 0x0))))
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
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H1_R1_H4_R1_H3_R1_H3_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1_H2_R1.H2 := by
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
  have Z28 := (m.upC 0 1 [4, 8] (by decide))
  have Z29 := (m.upC 0 1 [4, 16] (by decide))
  have Z31 := (m.upC 0 1 [8, 16] (by decide))
  have Z34 := (m.lowC 0 1 [1, 2, 4, 8, 16, 32] (by decide))
  have Z100 := (m.upC 2 0 [0, 6, 18] (by decide))
  have Z101 := (m.upC 2 0 [0, 6, 34] (by decide))
  have Z104 := (m.upC 2 0 [0, 18, 34] (by decide))
  have Z113 := (m.lowC 2 0 [3, 6, 10, 18, 34] (by decide))
  have Z115 := (m.upC 2 1 [3, 0, 6] (by decide))
  have Z116 := (m.upC 2 1 [3, 0, 10] (by decide))
  have Z118 := (m.upC 2 1 [3, 0, 34] (by decide))
  have Z125 := (m.upC 2 1 [0, 6, 10] (by decide))
  have Z128 := (m.upC 2 1 [0, 10, 18] (by decide))
  have Z129 := (m.upC 2 1 [0, 10, 34] (by decide))
  have Z161 := (m.upC 3 0 [11, 19, 35] (by decide))
  have Z184 := (m.upC 3 1 [7, 11, 19] (by decide))
  have Z185 := (m.upC 3 1 [7, 11, 35] (by decide))
  have Z190 := (m.lowC 3 1 [2, 1, 7, 19, 35] (by decide))
  have Z191 := (m.lowC 3 1 [2, 1, 11, 19, 35] (by decide))
  have Z194 := (m.sepC 4 (by decide))
  have Z205 := (m.upC 4 0 [6, 0, 12] (by decide))
  have Z207 := (m.upC 4 0 [6, 0, 36] (by decide))
  have Z211 := (m.upC 4 0 [0, 12, 20] (by decide))
  have Z212 := (m.upC 4 0 [0, 12, 36] (by decide))
  have Z213 := (m.upC 4 0 [0, 20, 36] (by decide))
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
  have Z281 := (m.upC 5 1 [4, 13, 21] (by decide))
  have Z282 := (m.upC 5 1 [4, 13, 37] (by decide))
  have Z287 := (m.upC 5 1 [7, 13, 21] (by decide))
  have Z288 := (m.upC 5 1 [7, 13, 37] (by decide))
  have Z293 := (m.upC 5 1 [13, 21, 37] (by decide))
  have Z296 := (m.lowC 5 1 [4, 7, 1, 21, 37] (by decide))
  have Z298 := (m.lowC 5 1 [4, 1, 13, 21, 37] (by decide))
  have Z300 := (m.sepC 6 (by decide))
  have Z303 := (m.upC 6 0 [7, 4, 22] (by decide))
  have Z306 := (m.upC 6 0 [7, 2, 22] (by decide))
  have Z310 := (m.upC 6 0 [7, 22, 38] (by decide))
  have Z316 := (m.upC 6 0 [4, 22, 38] (by decide))
  have Z319 := (m.upC 6 0 [2, 22, 38] (by decide))
  have Z328 := (m.upC 6 1 [7, 4, 14] (by decide))
  have Z330 := (m.upC 6 1 [7, 4, 38] (by decide))
  have Z331 := (m.upC 6 1 [7, 2, 14] (by decide))
  have Z333 := (m.upC 6 1 [7, 2, 38] (by decide))
  have Z334 := (m.upC 6 1 [7, 14, 22] (by decide))
  have Z335 := (m.upC 6 1 [7, 14, 38] (by decide))
  have Z340 := (m.upC 6 1 [4, 14, 22] (by decide))
  have Z341 := (m.upC 6 1 [4, 14, 38] (by decide))
  have Z343 := (m.upC 6 1 [2, 14, 22] (by decide))
  have Z344 := (m.upC 6 1 [2, 14, 38] (by decide))
  have Z346 := (m.upC 6 1 [14, 22, 38] (by decide))
  have Z349 := (m.lowC 6 1 [7, 4, 2, 22, 38] (by decide))
  have Z353 := (m.sepC 7 (by decide))
  have Z362 := (m.upC 7 0 [6, 15, 39] (by decide))
  have Z382 := (m.upC 7 1 [6, 5, 23] (by decide))
  have Z400 := (m.lowC 7 1 [6, 5, 3, 15, 23] (by decide))
  have Z401 := (m.lowC 7 1 [6, 5, 3, 15, 39] (by decide))
  have Z402 := (m.lowC 7 1 [6, 5, 3, 23, 39] (by decide))
  have Z403 := (m.lowC 7 1 [6, 5, 15, 23, 39] (by decide))
  have Z405 := (m.lowC 7 1 [5, 3, 15, 23, 39] (by decide))
  have Z423 := (m.upC 8 0 [12, 0, 24] (by decide))
  have Z424 := (m.upC 8 0 [12, 0, 40] (by decide))
  have Z426 := (m.upC 8 0 [0, 24, 40] (by decide))
  have Z429 := (m.lowC 8 0 [9, 10, 12, 24, 40] (by decide))
  have Z434 := (m.upC 8 1 [9, 10, 0] (by decide))
  have Z440 := (m.upC 8 1 [9, 0, 24] (by decide))
  have Z443 := (m.upC 8 1 [10, 12, 0] (by decide))
  have Z446 := (m.upC 8 1 [10, 0, 24] (by decide))
  have Z447 := (m.upC 8 1 [10, 0, 40] (by decide))
  have Z449 := (m.upC 8 1 [12, 0, 24] (by decide))
  have Z450 := (m.upC 8 1 [12, 0, 40] (by decide))
  have Z452 := (m.upC 8 1 [0, 24, 40] (by decide))
  have Z497 := (m.upC 9 1 [11, 13, 25] (by decide))
  have Z509 := (m.lowC 9 1 [8, 11, 1, 25, 41] (by decide))
  have Z510 := (m.lowC 9 1 [8, 13, 1, 25, 41] (by decide))
  have Z512 := (m.sepC 10 (by decide))
  have Z539 := (m.upC 10 1 [11, 8, 14] (by decide))
  have Z542 := (m.upC 10 1 [11, 8, 42] (by decide))
  have Z543 := (m.upC 10 1 [11, 14, 2] (by decide))
  have Z544 := (m.upC 10 1 [11, 14, 26] (by decide))
  have Z545 := (m.upC 10 1 [11, 14, 42] (by decide))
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
  have Z594 := (m.upC 11 1 [10, 9, 27] (by decide))
  have Z601 := (m.upC 11 1 [10, 27, 43] (by decide))
  have Z605 := (m.upC 11 1 [9, 3, 27] (by decide))
  have Z607 := (m.upC 11 1 [9, 27, 43] (by decide))
  have Z617 := (m.lowC 11 1 [9, 15, 3, 27, 43] (by decide))
  have Z618 := (m.sepC 12 (by decide))
  have Z624 := (m.upC 12 0 [13, 8, 28] (by decide))
  have Z626 := (m.upC 12 0 [13, 4, 28] (by decide))
  have Z628 := (m.upC 12 0 [13, 28, 44] (by decide))
  have Z637 := (m.upC 12 0 [8, 28, 44] (by decide))
  have Z638 := (m.upC 12 0 [4, 28, 44] (by decide))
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
  have Z664 := (m.upC 12 1 [4, 28, 44] (by decide))
  have Z669 := (m.lowC 12 1 [13, 8, 4, 28, 44] (by decide))
  have Z705 := (m.upC 13 1 [12, 5, 29] (by decide))
  have Z707 := (m.upC 13 1 [12, 29, 45] (by decide))
  have Z716 := (m.upC 13 1 [9, 29, 45] (by decide))
  have Z718 := (m.lowC 13 1 [12, 15, 9, 5, 29] (by decide))
  have Z719 := (m.lowC 13 1 [12, 15, 9, 5, 45] (by decide))
  have Z720 := (m.lowC 13 1 [12, 15, 9, 29, 45] (by decide))
  have Z721 := (m.lowC 13 1 [12, 15, 5, 29, 45] (by decide))
  have Z723 := (m.lowC 13 1 [15, 9, 5, 29, 45] (by decide))
  have Z761 := (m.upC 14 1 [12, 10, 6] (by decide))
  have Z774 := (m.lowC 14 1 [15, 12, 6, 30, 46] (by decide))
  have Z777 := (m.sepC 15 (by decide))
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
  have Z885 := (m.upC 17 0 [16, 19] (by decide))
  have Z894 := (m.upC 17 0 [21, 25] (by decide))
  have Z900 := (m.lowC 17 0 [16, 19, 21, 25, 1, 49] (by decide))
  have Z901 := (m.upC 17 1 [16, 19] (by decide))
  have Z902 := (m.upC 17 1 [16, 21] (by decide))
  have Z903 := (m.upC 17 1 [16, 25] (by decide))
  have Z906 := (m.upC 17 1 [19, 21] (by decide))
  have Z907 := (m.upC 17 1 [19, 25] (by decide))
  have Z910 := (m.upC 17 1 [21, 25] (by decide))
  have Z916 := (m.lowC 17 1 [16, 19, 21, 25, 1, 49] (by decide))
  have Z917 := (m.sepC 18 (by decide))
  have Z922 := (m.upC 18 0 [19, 22, 26] (by decide))
  have Z924 := (m.upC 18 0 [19, 22, 50] (by decide))
  have Z926 := (m.upC 18 0 [19, 26, 50] (by decide))
  have Z934 := (m.upC 18 0 [22, 26, 2] (by decide))
  have Z935 := (m.upC 18 0 [22, 26, 50] (by decide))
  have Z936 := (m.upC 18 0 [22, 2, 50] (by decide))
  have Z937 := (m.upC 18 0 [26, 2, 50] (by decide))
  have Z938 := (m.lowC 18 0 [19, 16, 22, 26, 2] (by decide))
  have Z948 := (m.upC 18 1 [19, 22, 26] (by decide))
  have Z952 := (m.upC 18 1 [19, 26, 50] (by decide))
  have Z953 := (m.upC 18 1 [19, 2, 50] (by decide))
  have Z960 := (m.upC 18 1 [22, 26, 2] (by decide))
  have Z961 := (m.upC 18 1 [22, 26, 50] (by decide))
  have Z963 := (m.upC 18 1 [26, 2, 50] (by decide))
  have Z966 := (m.lowC 18 1 [19, 16, 22, 2, 50] (by decide))
  have Z967 := (m.lowC 18 1 [19, 16, 26, 2, 50] (by decide))
  have Z970 := (m.sepC 19 (by decide))
  have Z971 := (m.upC 19 0 [18, 17, 23] (by decide))
  have Z974 := (m.upC 19 0 [18, 17, 51] (by decide))
  have Z981 := (m.upC 19 0 [17, 23, 27] (by decide))
  have Z983 := (m.upC 19 0 [17, 23, 51] (by decide))
  have Z985 := (m.upC 19 0 [17, 27, 51] (by decide))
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
  have Z1025 := (m.upC 20 0 [21, 22, 28] (by decide))
  have Z1027 := (m.upC 20 0 [21, 22, 52] (by decide))
  have Z1037 := (m.upC 20 0 [22, 28, 4] (by decide))
  have Z1038 := (m.upC 20 0 [22, 28, 52] (by decide))
  have Z1039 := (m.upC 20 0 [22, 4, 52] (by decide))
  have Z1043 := (m.upC 20 0 [28, 4, 52] (by decide))
  have Z1044 := (m.lowC 20 0 [21, 22, 16, 28, 4] (by decide))
  have Z1051 := (m.upC 20 1 [21, 22, 28] (by decide))
  have Z1052 := (m.upC 20 1 [21, 22, 4] (by decide))
  have Z1057 := (m.upC 20 1 [21, 28, 4] (by decide))
  have Z1058 := (m.upC 20 1 [21, 28, 52] (by decide))
  have Z1059 := (m.upC 20 1 [21, 4, 52] (by decide))
  have Z1063 := (m.upC 20 1 [22, 28, 4] (by decide))
  have Z1064 := (m.upC 20 1 [22, 28, 52] (by decide))
  have Z1069 := (m.upC 20 1 [28, 4, 52] (by decide))
  have Z1070 := (m.lowC 20 1 [21, 22, 16, 28, 4] (by decide))
  have Z1072 := (m.lowC 20 1 [21, 22, 16, 4, 52] (by decide))
  have Z1074 := (m.lowC 20 1 [21, 16, 28, 4, 52] (by decide))
  have Z1076 := (m.sepC 21 (by decide))
  have Z1077 := (m.upC 21 0 [20, 23, 17] (by decide))
  have Z1083 := (m.upC 21 0 [20, 17, 53] (by decide))
  have Z1087 := (m.upC 21 0 [23, 17, 29] (by decide))
  have Z1089 := (m.upC 21 0 [23, 17, 53] (by decide))
  have Z1094 := (m.upC 21 0 [17, 29, 53] (by decide))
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
  have Z1132 := (m.upC 22 0 [23, 20, 6] (by decide))
  have Z1141 := (m.upC 22 0 [20, 18, 6] (by decide))
  have Z1151 := (m.lowC 22 0 [23, 20, 18, 30, 54] (by decide))
  have Z1153 := (m.lowC 22 0 [23, 20, 30, 6, 54] (by decide))
  have Z1154 := (m.lowC 22 0 [23, 18, 30, 6, 54] (by decide))
  have Z1155 := (m.lowC 22 0 [20, 18, 30, 6, 54] (by decide))
  have Z1156 := (m.upC 22 1 [23, 20, 18] (by decide))
  have Z1158 := (m.upC 22 1 [23, 20, 6] (by decide))
  have Z1159 := (m.upC 22 1 [23, 20, 54] (by decide))
  have Z1162 := (m.upC 22 1 [23, 18, 54] (by decide))
  have Z1165 := (m.upC 22 1 [23, 6, 54] (by decide))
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
  have Z1200 := (m.upC 23 0 [19, 31, 55] (by decide))
  have Z1202 := (m.upC 23 0 [31, 7, 55] (by decide))
  have Z1203 := (m.lowC 23 0 [22, 21, 19, 31, 7] (by decide))
  have Z1210 := (m.upC 23 1 [22, 21, 31] (by decide))
  have Z1213 := (m.upC 23 1 [22, 19, 31] (by decide))
  have Z1214 := (m.upC 23 1 [22, 19, 7] (by decide))
  have Z1216 := (m.upC 23 1 [22, 31, 7] (by decide))
  have Z1217 := (m.upC 23 1 [22, 31, 55] (by decide))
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
  have Z1239 := (m.upC 24 0 [25, 26, 56] (by decide))
  have Z1242 := (m.upC 24 0 [25, 28, 56] (by decide))
  have Z1247 := (m.upC 24 0 [26, 28, 8] (by decide))
  have Z1248 := (m.upC 24 0 [26, 28, 56] (by decide))
  have Z1251 := (m.upC 24 0 [26, 8, 56] (by decide))
  have Z1262 := (m.upC 24 1 [25, 26, 28] (by decide))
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
  have Z1328 := (m.upC 25 1 [27, 17, 9] (by decide))
  have Z1329 := (m.upC 25 1 [27, 17, 57] (by decide))
  have Z1331 := (m.upC 25 1 [29, 17, 9] (by decide))
  have Z1332 := (m.upC 25 1 [29, 17, 57] (by decide))
  have Z1341 := (m.sepC 26 (by decide))
  have Z1343 := (m.upC 26 0 [27, 24, 18] (by decide))
  have Z1345 := (m.upC 26 0 [27, 24, 58] (by decide))
  have Z1350 := (m.upC 26 0 [27, 18, 58] (by decide))
  have Z1356 := (m.upC 26 0 [24, 18, 58] (by decide))
  have Z1363 := (m.lowC 26 0 [27, 24, 30, 18, 58] (by decide))
  have Z1364 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1366 := (m.lowC 26 0 [27, 30, 18, 10, 58] (by decide))
  have Z1367 := (m.lowC 26 0 [24, 30, 18, 10, 58] (by decide))
  have Z1370 := (m.upC 26 1 [27, 24, 10] (by decide))
  have Z1375 := (m.upC 26 1 [27, 18, 10] (by decide))
  have Z1381 := (m.upC 26 1 [24, 18, 10] (by decide))
  have Z1389 := (m.lowC 26 1 [27, 24, 30, 18, 58] (by decide))
  have Z1394 := (m.sepC 27 (by decide))
  have Z1395 := (m.upC 27 0 [26, 25, 31] (by decide))
  have Z1398 := (m.upC 27 0 [26, 25, 59] (by decide))
  have Z1399 := (m.upC 27 0 [26, 31, 19] (by decide))
  have Z1400 := (m.upC 27 0 [26, 31, 11] (by decide))
  have Z1401 := (m.upC 27 0 [26, 31, 59] (by decide))
  have Z1403 := (m.upC 27 0 [26, 19, 59] (by decide))
  have Z1404 := (m.upC 27 0 [26, 11, 59] (by decide))
  have Z1412 := (m.upC 27 0 [31, 19, 59] (by decide))
  have Z1413 := (m.upC 27 0 [31, 11, 59] (by decide))
  have Z1414 := (m.upC 27 0 [19, 11, 59] (by decide))
  have Z1415 := (m.lowC 27 0 [26, 25, 31, 19, 11] (by decide))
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
  have Z1452 := (m.upC 28 0 [29, 24, 20] (by decide))
  have Z1453 := (m.upC 28 0 [29, 24, 12] (by decide))
  have Z1454 := (m.upC 28 0 [29, 24, 60] (by decide))
  have Z1455 := (m.upC 28 0 [29, 20, 12] (by decide))
  have Z1457 := (m.upC 28 0 [29, 12, 60] (by decide))
  have Z1464 := (m.upC 28 0 [24, 20, 12] (by decide))
  have Z1465 := (m.upC 28 0 [24, 20, 60] (by decide))
  have Z1467 := (m.upC 28 0 [20, 12, 60] (by decide))
  have Z1469 := (m.lowC 28 0 [29, 30, 24, 20, 60] (by decide))
  have Z1470 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
  have Z1471 := (m.lowC 28 0 [29, 30, 20, 12, 60] (by decide))
  have Z1473 := (m.lowC 28 0 [30, 24, 20, 12, 60] (by decide))
  have Z1478 := (m.upC 28 1 [29, 24, 20] (by decide))
  have Z1479 := (m.upC 28 1 [29, 24, 12] (by decide))
  have Z1481 := (m.upC 28 1 [29, 20, 12] (by decide))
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
  have Z1508 := (m.upC 29 0 [28, 21, 13] (by decide))
  have Z1509 := (m.upC 29 0 [28, 21, 61] (by decide))
  have Z1510 := (m.upC 29 0 [28, 13, 61] (by decide))
  have Z1515 := (m.upC 29 0 [31, 21, 61] (by decide))
  have Z1521 := (m.lowC 29 0 [28, 31, 25, 21, 13] (by decide))
  have Z1526 := (m.lowC 29 0 [31, 25, 21, 13, 61] (by decide))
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
  have Z1540 := (m.upC 29 1 [31, 21, 13] (by decide))
  have Z1541 := (m.upC 29 1 [31, 21, 61] (by decide))
  have Z1542 := (m.upC 29 1 [31, 13, 61] (by decide))
  have Z1545 := (m.upC 29 1 [25, 13, 61] (by decide))
  have Z1546 := (m.upC 29 1 [21, 13, 61] (by decide))
  have Z1547 := (m.lowC 29 1 [28, 31, 25, 21, 13] (by decide))
  have Z1551 := (m.lowC 29 1 [28, 25, 21, 13, 61] (by decide))
  have Z1552 := (m.lowC 29 1 [31, 25, 21, 13, 61] (by decide))
  have Z1557 := (m.upC 30 0 [31, 28, 62] (by decide))
  have Z1560 := (m.upC 30 0 [31, 26, 62] (by decide))
  have Z1562 := (m.upC 30 0 [31, 22, 62] (by decide))
  have Z1566 := (m.upC 30 0 [28, 26, 62] (by decide))
  have Z1568 := (m.upC 30 0 [28, 22, 62] (by decide))
  have Z1571 := (m.upC 30 0 [26, 22, 62] (by decide))
  have Z1606 := (m.sepC 31 (by decide))
  have Z1617 := (m.upC 31 0 [29, 27, 23] (by decide))
  have Z1618 := (m.upC 31 0 [29, 27, 15] (by decide))
  have Z1620 := (m.upC 31 0 [29, 23, 15] (by decide))
  have Z1623 := (m.upC 31 0 [27, 23, 15] (by decide))
  have Z1628 := (m.lowC 31 0 [30, 29, 27, 23, 63] (by decide))
  have Z1643 := (m.upC 31 1 [29, 27, 23] (by decide))
  have Z1653 := (m.lowC 31 1 [30, 29, 27, 23, 15] (by decide))
  have Z1654 := (m.lowC 31 1 [30, 29, 27, 23, 63] (by decide))
  have Z1655 := (m.lowC 31 1 [30, 29, 27, 15, 63] (by decide))
  have Z1656 := (m.lowC 31 1 [30, 29, 23, 15, 63] (by decide))
  have Z1657 := (m.lowC 31 1 [30, 27, 23, 15, 63] (by decide))
  have Z1658 := (m.lowC 31 1 [29, 27, 23, 15, 63] (by decide))
  have Z1663 := (m.upC 32 0 [33, 34, 0] (by decide))
  have Z1666 := (m.upC 32 0 [33, 36, 0] (by decide))
  have Z1668 := (m.upC 32 0 [33, 40, 0] (by decide))
  have Z1669 := (m.upC 32 0 [33, 48, 0] (by decide))
  have Z1712 := (m.pinC 33 0 (by decide))
  have Z1713 := (m.pinC 33 1 (by decide))
  have Z1716 := (m.upC 33 0 [32, 41] (by decide))
  have Z1720 := (m.upC 33 0 [35, 41] (by decide))
  have Z1723 := (m.upC 33 0 [37, 41] (by decide))
  have Z1729 := (m.lowC 33 0 [32, 35, 37, 41, 49, 1] (by decide))
  have Z1735 := (m.upC 33 1 [35, 37] (by decide))
  have Z1736 := (m.upC 33 1 [35, 41] (by decide))
  have Z1739 := (m.upC 33 1 [37, 41] (by decide))
  have Z1745 := (m.lowC 33 1 [32, 35, 37, 41, 49, 1] (by decide))
  have Z1746 := (m.sepC 34 (by decide))
  have Z1752 := (m.upC 34 0 [35, 38, 50] (by decide))
  have Z1756 := (m.upC 34 0 [35, 50, 2] (by decide))
  have Z1765 := (m.upC 34 0 [38, 50, 2] (by decide))
  have Z1768 := (m.lowC 34 0 [35, 32, 38, 42, 2] (by decide))
  have Z1770 := (m.lowC 34 0 [35, 32, 42, 50, 2] (by decide))
  have Z1777 := (m.upC 34 1 [35, 38, 42] (by decide))
  have Z1780 := (m.upC 34 1 [35, 42, 50] (by decide))
  have Z1781 := (m.upC 34 1 [35, 42, 2] (by decide))
  have Z1789 := (m.upC 34 1 [38, 42, 50] (by decide))
  have Z1792 := (m.upC 34 1 [42, 50, 2] (by decide))
  have Z1795 := (m.lowC 34 1 [35, 32, 38, 50, 2] (by decide))
  have Z1796 := (m.lowC 34 1 [35, 32, 42, 50, 2] (by decide))
  have Z1799 := (m.sepC 35 (by decide))
  have Z1801 := (m.upC 35 0 [34, 33, 43] (by decide))
  have Z1802 := (m.upC 35 0 [34, 33, 51] (by decide))
  have Z1811 := (m.upC 35 0 [33, 39, 51] (by decide))
  have Z1813 := (m.upC 35 0 [33, 43, 51] (by decide))
  have Z1826 := (m.upC 35 1 [34, 33, 39] (by decide))
  have Z1828 := (m.upC 35 1 [34, 33, 51] (by decide))
  have Z1829 := (m.upC 35 1 [34, 33, 3] (by decide))
  have Z1836 := (m.upC 35 1 [33, 39, 43] (by decide))
  have Z1837 := (m.upC 35 1 [33, 39, 51] (by decide))
  have Z1838 := (m.upC 35 1 [33, 39, 3] (by decide))
  have Z1839 := (m.upC 35 1 [33, 43, 51] (by decide))
  have Z1841 := (m.upC 35 1 [33, 51, 3] (by decide))
  have Z1852 := (m.sepC 36 (by decide))
  have Z1854 := (m.upC 36 0 [37, 38, 44] (by decide))
  have Z1855 := (m.upC 36 0 [37, 38, 52] (by decide))
  have Z1866 := (m.upC 36 0 [38, 44, 52] (by decide))
  have Z1867 := (m.upC 36 0 [38, 44, 4] (by decide))
  have Z1868 := (m.upC 36 0 [38, 52, 4] (by decide))
  have Z1874 := (m.lowC 36 0 [37, 38, 32, 44, 4] (by decide))
  have Z1875 := (m.lowC 36 0 [37, 38, 32, 52, 4] (by decide))
  have Z1877 := (m.lowC 36 0 [37, 32, 44, 52, 4] (by decide))
  have Z1880 := (m.upC 36 1 [37, 38, 44] (by decide))
  have Z1886 := (m.upC 36 1 [37, 44, 52] (by decide))
  have Z1887 := (m.upC 36 1 [37, 44, 4] (by decide))
  have Z1888 := (m.upC 36 1 [37, 52, 4] (by decide))
  have Z1892 := (m.upC 36 1 [38, 44, 52] (by decide))
  have Z1893 := (m.upC 36 1 [38, 44, 4] (by decide))
  have Z1898 := (m.upC 36 1 [44, 52, 4] (by decide))
  have Z1899 := (m.lowC 36 1 [37, 38, 32, 44, 52] (by decide))
  have Z1900 := (m.lowC 36 1 [37, 38, 32, 44, 4] (by decide))
  have Z1901 := (m.lowC 36 1 [37, 38, 32, 52, 4] (by decide))
  have Z1903 := (m.lowC 36 1 [37, 32, 44, 52, 4] (by decide))
  have Z1905 := (m.sepC 37 (by decide))
  have Z1910 := (m.upC 37 0 [36, 33, 45] (by decide))
  have Z1911 := (m.upC 37 0 [36, 33, 53] (by decide))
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
  have Z1958 := (m.sepC 38 (by decide))
  have Z1962 := (m.upC 38 0 [39, 36, 6] (by decide))
  have Z1965 := (m.upC 38 0 [39, 34, 6] (by decide))
  have Z1971 := (m.upC 38 0 [36, 34, 6] (by decide))
  have Z1979 := (m.lowC 38 0 [39, 36, 34, 46, 54] (by decide))
  have Z1982 := (m.lowC 38 0 [39, 36, 46, 54, 6] (by decide))
  have Z1983 := (m.lowC 38 0 [39, 34, 46, 54, 6] (by decide))
  have Z1984 := (m.lowC 38 0 [36, 34, 46, 54, 6] (by decide))
  have Z1987 := (m.upC 38 1 [39, 36, 54] (by decide))
  have Z1990 := (m.upC 38 1 [39, 34, 54] (by decide))
  have Z1994 := (m.upC 38 1 [39, 54, 6] (by decide))
  have Z2000 := (m.upC 38 1 [36, 54, 6] (by decide))
  have Z2006 := (m.lowC 38 1 [39, 36, 34, 46, 6] (by decide))
  have Z2011 := (m.sepC 39 (by decide))
  have Z2013 := (m.upC 39 0 [38, 37, 47] (by decide))
  have Z2014 := (m.upC 39 0 [38, 37, 55] (by decide))
  have Z2016 := (m.upC 39 0 [38, 35, 47] (by decide))
  have Z2019 := (m.upC 39 0 [38, 47, 55] (by decide))
  have Z2020 := (m.upC 39 0 [38, 47, 7] (by decide))
  have Z2021 := (m.upC 39 0 [38, 55, 7] (by decide))
  have Z2025 := (m.upC 39 0 [37, 47, 55] (by decide))
  have Z2028 := (m.upC 39 0 [35, 47, 55] (by decide))
  have Z2031 := (m.upC 39 0 [47, 55, 7] (by decide))
  have Z2040 := (m.upC 39 1 [38, 37, 55] (by decide))
  have Z2041 := (m.upC 39 1 [38, 37, 7] (by decide))
  have Z2044 := (m.upC 39 1 [38, 35, 7] (by decide))
  have Z2053 := (m.upC 39 1 [37, 55, 7] (by decide))
  have Z2056 := (m.upC 39 1 [35, 55, 7] (by decide))
  have Z2058 := (m.lowC 39 1 [38, 37, 35, 47, 55] (by decide))
  have Z2059 := (m.lowC 39 1 [38, 37, 35, 47, 7] (by decide))
  have Z2063 := (m.lowC 39 1 [37, 35, 47, 55, 7] (by decide))
  have Z2064 := (m.sepC 40 (by decide))
  have Z2070 := (m.upC 40 0 [41, 44, 56] (by decide))
  have Z2083 := (m.upC 40 0 [44, 56, 8] (by decide))
  have Z2085 := (m.lowC 40 0 [41, 42, 44, 32, 56] (by decide))
  have Z2086 := (m.lowC 40 0 [41, 42, 44, 32, 8] (by decide))
  have Z2088 := (m.lowC 40 0 [41, 42, 32, 56, 8] (by decide))
  have Z2091 := (m.upC 40 1 [41, 42, 44] (by decide))
  have Z2093 := (m.upC 40 1 [41, 42, 56] (by decide))
  have Z2096 := (m.upC 40 1 [41, 44, 56] (by decide))
  have Z2102 := (m.upC 40 1 [42, 44, 56] (by decide))
  have Z2103 := (m.upC 40 1 [42, 44, 8] (by decide))
  have Z2106 := (m.upC 40 1 [42, 56, 8] (by decide))
  have Z2109 := (m.upC 40 1 [44, 56, 8] (by decide))
  have Z2111 := (m.lowC 40 1 [41, 42, 44, 32, 56] (by decide))
  have Z2112 := (m.lowC 40 1 [41, 42, 44, 32, 8] (by decide))
  have Z2114 := (m.lowC 40 1 [41, 42, 32, 56, 8] (by decide))
  have Z2115 := (m.lowC 40 1 [41, 44, 32, 56, 8] (by decide))
  have Z2117 := (m.sepC 41 (by decide))
  have Z2119 := (m.upC 41 0 [40, 43, 33] (by decide))
  have Z2125 := (m.upC 41 0 [40, 33, 57] (by decide))
  have Z2131 := (m.upC 41 0 [43, 33, 57] (by decide))
  have Z2145 := (m.upC 41 1 [40, 43, 33] (by decide))
  have Z2148 := (m.upC 41 1 [40, 45, 33] (by decide))
  have Z2151 := (m.upC 41 1 [40, 33, 57] (by decide))
  have Z2152 := (m.upC 41 1 [40, 33, 9] (by decide))
  have Z2154 := (m.upC 41 1 [43, 45, 33] (by decide))
  have Z2157 := (m.upC 41 1 [43, 33, 57] (by decide))
  have Z2160 := (m.upC 41 1 [45, 33, 57] (by decide))
  have Z2161 := (m.upC 41 1 [45, 33, 9] (by decide))
  have Z2200 := (m.upC 42 1 [43, 40, 10] (by decide))
  have Z2205 := (m.upC 42 1 [43, 34, 10] (by decide))
  have Z2211 := (m.upC 42 1 [40, 34, 10] (by decide))
  have Z2217 := (m.lowC 42 1 [43, 40, 46, 34, 58] (by decide))
  have Z2223 := (m.sepC 43 (by decide))
  have Z2235 := (m.upC 43 0 [41, 47, 59] (by decide))
  have Z2236 := (m.upC 43 0 [41, 47, 11] (by decide))
  have Z2240 := (m.upC 43 0 [47, 35, 59] (by decide))
  have Z2241 := (m.upC 43 0 [47, 35, 11] (by decide))
  have Z2242 := (m.upC 43 0 [47, 59, 11] (by decide))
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
  have Z2281 := (m.upC 44 0 [45, 40, 36] (by decide))
  have Z2285 := (m.upC 44 0 [45, 36, 12] (by decide))
  have Z2297 := (m.lowC 44 0 [45, 46, 40, 36, 60] (by decide))
  have Z2299 := (m.lowC 44 0 [45, 46, 40, 60, 12] (by decide))
  have Z2300 := (m.lowC 44 0 [45, 46, 36, 60, 12] (by decide))
  have Z2302 := (m.lowC 44 0 [46, 40, 36, 60, 12] (by decide))
  have Z2307 := (m.upC 44 1 [45, 40, 36] (by decide))
  have Z2309 := (m.upC 44 1 [45, 40, 12] (by decide))
  have Z2311 := (m.upC 44 1 [45, 36, 12] (by decide))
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
  have Z2339 := (m.upC 45 0 [44, 61, 13] (by decide))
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
  have Z2376 := (m.lowC 45 1 [44, 47, 41, 37, 61] (by decide))
  have Z2377 := (m.lowC 45 1 [44, 47, 41, 37, 13] (by decide))
  have Z2378 := (m.lowC 45 1 [44, 47, 41, 61, 13] (by decide))
  have Z2379 := (m.lowC 45 1 [44, 47, 37, 61, 13] (by decide))
  have Z2381 := (m.lowC 45 1 [47, 41, 37, 61, 13] (by decide))
  have Z2385 := (m.upC 46 0 [47, 44, 62] (by decide))
  have Z2390 := (m.upC 46 0 [47, 38, 62] (by decide))
  have Z2396 := (m.upC 46 0 [44, 38, 62] (by decide))
  have Z2448 := (m.upC 47 0 [45, 43, 15] (by decide))
  have Z2450 := (m.upC 47 0 [45, 39, 15] (by decide))
  have Z2453 := (m.upC 47 0 [43, 39, 15] (by decide))
  have Z2456 := (m.lowC 47 0 [46, 45, 43, 39, 63] (by decide))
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
  have Z2594 := (m.sepC 50 (by decide))
  have Z2596 := (m.upC 50 0 [51, 48, 58] (by decide))
  have Z2597 := (m.upC 50 0 [51, 48, 34] (by decide))
  have Z2598 := (m.upC 50 0 [51, 48, 18] (by decide))
  have Z2602 := (m.upC 50 0 [51, 58, 34] (by decide))
  have Z2603 := (m.upC 50 0 [51, 58, 18] (by decide))
  have Z2608 := (m.upC 50 0 [48, 58, 34] (by decide))
  have Z2615 := (m.lowC 50 0 [51, 48, 54, 58, 34] (by decide))
  have Z2616 := (m.lowC 50 0 [51, 48, 54, 58, 18] (by decide))
  have Z2619 := (m.lowC 50 0 [51, 54, 58, 34, 18] (by decide))
  have Z2620 := (m.lowC 50 0 [48, 54, 58, 34, 18] (by decide))
  have Z2621 := (m.upC 50 1 [51, 48, 54] (by decide))
  have Z2623 := (m.upC 50 1 [51, 48, 34] (by decide))
  have Z2626 := (m.upC 50 1 [51, 54, 34] (by decide))
  have Z2627 := (m.upC 50 1 [51, 54, 18] (by decide))
  have Z2632 := (m.upC 50 1 [48, 54, 34] (by decide))
  have Z2633 := (m.upC 50 1 [48, 54, 18] (by decide))
  have Z2644 := (m.lowC 50 1 [51, 48, 58, 34, 18] (by decide))
  have Z2647 := (m.sepC 51 (by decide))
  have Z2652 := (m.upC 51 0 [50, 55, 59] (by decide))
  have Z2653 := (m.upC 51 0 [50, 55, 35] (by decide))
  have Z2654 := (m.upC 51 0 [50, 55, 19] (by decide))
  have Z2655 := (m.upC 51 0 [50, 59, 35] (by decide))
  have Z2664 := (m.upC 51 0 [55, 59, 35] (by decide))
  have Z2665 := (m.upC 51 0 [55, 59, 19] (by decide))
  have Z2670 := (m.lowC 51 0 [50, 49, 55, 35, 19] (by decide))
  have Z2671 := (m.lowC 51 0 [50, 49, 59, 35, 19] (by decide))
  have Z2673 := (m.lowC 51 0 [49, 55, 59, 35, 19] (by decide))
  have Z2678 := (m.upC 51 1 [50, 55, 59] (by decide))
  have Z2681 := (m.upC 51 1 [50, 59, 35] (by decide))
  have Z2682 := (m.upC 51 1 [50, 59, 19] (by decide))
  have Z2690 := (m.upC 51 1 [55, 59, 35] (by decide))
  have Z2691 := (m.upC 51 1 [55, 59, 19] (by decide))
  have Z2692 := (m.upC 51 1 [55, 35, 19] (by decide))
  have Z2693 := (m.upC 51 1 [59, 35, 19] (by decide))
  have Z2696 := (m.lowC 51 1 [50, 49, 55, 35, 19] (by decide))
  have Z2697 := (m.lowC 51 1 [50, 49, 59, 35, 19] (by decide))
  have Z2699 := (m.lowC 51 1 [49, 55, 59, 35, 19] (by decide))
  have Z2700 := (m.sepC 52 (by decide))
  have Z2705 := (m.upC 52 0 [53, 48, 60] (by decide))
  have Z2707 := (m.upC 52 0 [53, 48, 20] (by decide))
  have Z2708 := (m.upC 52 0 [53, 60, 36] (by decide))
  have Z2709 := (m.upC 52 0 [53, 60, 20] (by decide))
  have Z2721 := (m.lowC 52 0 [53, 54, 48, 60, 36] (by decide))
  have Z2722 := (m.lowC 52 0 [53, 54, 48, 60, 20] (by decide))
  have Z2724 := (m.lowC 52 0 [53, 54, 60, 36, 20] (by decide))
  have Z2726 := (m.lowC 52 0 [54, 48, 60, 36, 20] (by decide))
  have Z2727 := (m.upC 52 1 [53, 54, 48] (by decide))
  have Z2729 := (m.upC 52 1 [53, 54, 36] (by decide))
  have Z2730 := (m.upC 52 1 [53, 54, 20] (by decide))
  have Z2733 := (m.upC 52 1 [53, 48, 20] (by decide))
  have Z2738 := (m.upC 52 1 [54, 48, 36] (by decide))
  have Z2739 := (m.upC 52 1 [54, 48, 20] (by decide))
  have Z2742 := (m.upC 52 1 [54, 36, 20] (by decide))
  have Z2751 := (m.lowC 52 1 [53, 48, 60, 36, 20] (by decide))
  have Z2753 := (m.sepC 53 (by decide))
  have Z2755 := (m.upC 53 0 [52, 55, 61] (by decide))
  have Z2757 := (m.upC 53 0 [52, 55, 21] (by decide))
  have Z2761 := (m.upC 53 0 [52, 61, 37] (by decide))
  have Z2762 := (m.upC 53 0 [52, 61, 21] (by decide))
  have Z2767 := (m.upC 53 0 [55, 61, 37] (by decide))
  have Z2768 := (m.upC 53 0 [55, 61, 21] (by decide))
  have Z2778 := (m.lowC 53 0 [52, 49, 61, 37, 21] (by decide))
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
  have Z2802 := (m.lowC 53 1 [52, 55, 49, 37, 21] (by decide))
  have Z2804 := (m.lowC 53 1 [52, 49, 61, 37, 21] (by decide))
  have Z2806 := (m.sepC 54 (by decide))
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
  have Z2855 := (m.lowC 54 1 [55, 52, 50, 38, 22] (by decide))
  have Z2859 := (m.sepC 55 (by decide))
  have Z2870 := (m.upC 55 0 [53, 51, 63] (by decide))
  have Z2871 := (m.upC 55 0 [53, 51, 39] (by decide))
  have Z2872 := (m.upC 55 0 [53, 51, 23] (by decide))
  have Z2878 := (m.upC 55 0 [51, 39, 23] (by decide))
  have Z2880 := (m.lowC 55 0 [54, 53, 51, 63, 39] (by decide))
  have Z2881 := (m.lowC 55 0 [54, 53, 51, 63, 23] (by decide))
  have Z2883 := (m.lowC 55 0 [54, 53, 63, 39, 23] (by decide))
  have Z2884 := (m.lowC 55 0 [54, 51, 63, 39, 23] (by decide))
  have Z2886 := (m.upC 55 1 [54, 53, 51] (by decide))
  have Z2889 := (m.upC 55 1 [54, 53, 23] (by decide))
  have Z2891 := (m.upC 55 1 [54, 51, 39] (by decide))
  have Z2892 := (m.upC 55 1 [54, 51, 23] (by decide))
  have Z2897 := (m.upC 55 1 [53, 51, 39] (by decide))
  have Z2911 := (m.lowC 55 1 [53, 51, 63, 39, 23] (by decide))
  have Z2912 := (m.sepC 56 (by decide))
  have Z2914 := (m.upC 56 0 [57, 58, 48] (by decide))
  have Z2917 := (m.upC 56 0 [57, 60, 48] (by decide))
  have Z2920 := (m.upC 56 0 [57, 48, 40] (by decide))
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
  have Z2964 := (m.lowC 56 1 [58, 60, 48, 40, 24] (by decide))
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
  have Z3025 := (m.upC 58 0 [59, 62, 26] (by decide))
  have Z3029 := (m.upC 58 0 [56, 62, 50] (by decide))
  have Z3031 := (m.upC 58 0 [56, 62, 26] (by decide))
  have Z3036 := (m.upC 58 0 [62, 50, 26] (by decide))
  have Z3071 := (m.sepC 59 (by decide))
  have Z3079 := (m.upC 59 0 [58, 51, 43] (by decide))
  have Z3080 := (m.upC 59 0 [58, 51, 27] (by decide))
  have Z3085 := (m.upC 59 0 [57, 51, 43] (by decide))
  have Z3086 := (m.upC 59 0 [57, 51, 27] (by decide))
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
  have Z3194 := (m.upC 61 0 [57, 53, 45] (by decide))
  have Z3195 := (m.upC 61 0 [57, 53, 29] (by decide))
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
  have Z3347 := (m.bitC 2 4 (by decide))
  have Z3403 := (m.bitC 8 1 (by decide))
  have Z3488 := (m.bitC 17 0 (by decide))
  have Z3489 := (m.bitC 17 1 (by decide))
  have Z3491 := (m.bitC 17 2 (by decide))
  have Z3493 := (m.bitC 17 3 (by decide))
  have Z3495 := (m.bitC 17 4 (by decide))
  have Z3496 := (m.bitC 17 5 (by decide))
  have Z3498 := (m.bitC 18 0 (by decide))
  have Z3525 := (m.bitC 20 5 (by decide))
  have Z3536 := (m.bitC 22 0 (by decide))
  have Z3538 := (m.bitC 22 1 (by decide))
  have Z3539 := (m.bitC 22 2 (by decide))
  have Z3540 := (m.bitC 22 3 (by decide))
  have Z3542 := (m.bitC 22 4 (by decide))
  have Z3543 := (m.bitC 22 5 (by decide))
  have Z3551 := (m.bitC 23 5 (by decide))
  have Z3572 := (m.bitC 26 0 (by decide))
  have Z3574 := (m.bitC 26 1 (by decide))
  have Z3575 := (m.bitC 26 2 (by decide))
  have Z3577 := (m.bitC 26 3 (by decide))
  have Z3578 := (m.bitC 26 4 (by decide))
  have Z3579 := (m.bitC 26 5 (by decide))
  have Z3586 := (m.bitC 27 4 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3591 := (m.bitC 28 1 (by decide))
  have Z3593 := (m.bitC 28 2 (by decide))
  have Z3594 := (m.bitC 28 3 (by decide))
  have Z3595 := (m.bitC 28 4 (by decide))
  have Z3596 := (m.bitC 28 5 (by decide))
  have Z3601 := (m.bitC 29 2 (by decide))
  have Z3602 := (m.bitC 29 3 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3614 := (m.bitC 31 0 (by decide))
  have Z3615 := (m.bitC 31 1 (by decide))
  have Z3617 := (m.bitC 31 3 (by decide))
  have Z3619 := (m.bitC 31 5 (by decide))
  have Z3620 := (m.conC 11 (by decide))
  have Z3632 := (m.bitC 33 0 (by decide))
  have Z3633 := (m.bitC 33 1 (by decide))
  have Z3635 := (m.bitC 33 2 (by decide))
  have Z3637 := (m.bitC 33 3 (by decide))
  have Z3639 := (m.bitC 33 4 (by decide))
  have Z3641 := (m.bitC 33 5 (by decide))
  have Z3644 := (m.bitC 34 1 (by decide))
  have Z3649 := (m.bitC 34 4 (by decide))
  have Z3651 := (m.bitC 34 5 (by decide))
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
  have Z3703 := (m.bitC 40 3 (by decide))
  have Z3704 := (m.bitC 40 4 (by decide))
  have Z3706 := (m.bitC 40 5 (by decide))
  have Z3733 := (m.bitC 44 0 (by decide))
  have Z3735 := (m.bitC 44 1 (by decide))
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
  have Z3764 := (m.bitC 47 5 (by decide))
  have Z3765 := (m.bitC 48 0 (by decide))
  have Z3767 := (m.bitC 48 1 (by decide))
  have Z3771 := (m.bitC 48 3 (by decide))
  have Z3773 := (m.bitC 48 4 (by decide))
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
  have Z3817 := (m.bitC 53 5 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3826 := (m.bitC 55 0 (by decide))
  have Z3827 := (m.bitC 55 1 (by decide))
  have Z3828 := (m.bitC 55 2 (by decide))
  have Z3829 := (m.bitC 55 3 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3831 := (m.bitC 55 4 (by decide))
  have Z3832 := (m.bitC 55 5 (by decide))
  have Z3835 := (m.bitC 56 1 (by decide))
  have Z3837 := (m.bitC 56 2 (by decide))
  have Z3839 := (m.bitC 56 3 (by decide))
  have Z3841 := (m.bitC 56 5 (by decide))
  have Z3847 := (m.bitC 57 3 (by decide))
  have Z3848 := (m.bitC 57 4 (by decide))
  have Z3849 := (m.bitC 57 5 (by decide))
  have Z3854 := (m.conC 2 (by decide))
  have Z3858 := (m.bitC 59 0 (by decide))
  have Z3860 := (m.bitC 59 2 (by decide))
  have Z3861 := (m.conC 8 (by decide))
  have Z3862 := (m.bitC 59 3 (by decide))
  have Z3863 := (m.bitC 59 4 (by decide))
  have Z3866 := (m.conC 0 (by decide))
  have Z3868 := (m.conC 1 (by decide))
  have Z3873 := (m.bitC 61 0 (by decide))
  have Z3874 := (m.bitC 61 1 (by decide))
  have Z3875 := (m.conC 7 (by decide))
  have Z3877 := (m.bitC 61 3 (by decide))
  have Z3878 := (m.bitC 61 4 (by decide))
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
  have Z3899 := (m.pairC 7 0 16 1 (by decide))
  have Z3900 := (m.pairC 7 0 22 0 (by decide))
  have Z3901 := (m.pairC 7 0 26 0 (by decide))
  have Z3902 := (m.pairC 7 0 28 0 (by decide))
  have Z3903 := (m.pairC 7 0 31 0 (by decide))
  have Z3904 := (m.pairC 7 0 32 0 (by decide))
  have Z3906 := (m.pairC 7 0 38 0 (by decide))
  have Z3907 := (m.pairC 7 0 42 0 (by decide))
  have Z3908 := (m.pairC 7 0 44 0 (by decide))
  have Z3909 := (m.pairC 7 0 47 0 (by decide))
  have Z3910 := (m.pairC 7 0 49 0 (by decide))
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
  have Z3928 := (m.pairC 11 0 38 0 (by decide))
  have Z3929 := (m.pairC 11 0 42 0 (by decide))
  have Z3930 := (m.pairC 11 0 44 0 (by decide))
  have Z3931 := (m.pairC 11 0 47 0 (by decide))
  have Z3932 := (m.pairC 11 0 49 0 (by decide))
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
  have Z3947 := (m.pairC 13 0 32 0 (by decide))
  have Z3949 := (m.pairC 13 0 38 0 (by decide))
  have Z3950 := (m.pairC 13 0 42 0 (by decide))
  have Z3951 := (m.pairC 13 0 44 0 (by decide))
  have Z3952 := (m.pairC 13 0 47 0 (by decide))
  have Z3953 := (m.pairC 13 0 49 0 (by decide))
  have Z3955 := (m.pairC 13 0 50 0 (by decide))
  have Z3956 := (m.pairC 13 0 52 0 (by decide))
  have Z3957 := (m.pairC 13 0 55 0 (by decide))
  have Z3958 := (m.pairC 13 0 56 0 (by decide))
  have Z3959 := (m.pairC 13 0 59 0 (by decide))
  have Z3960 := (m.pairC 13 0 61 0 (by decide))
  have Z3981 := (m.pairC 16 0 22 0 (by decide))
  have Z3982 := (m.pairC 16 1 22 0 (by decide))
  have Z3984 := (m.pairC 16 1 26 0 (by decide))
  have Z3985 := (m.pairC 16 0 28 0 (by decide))
  have Z3986 := (m.pairC 16 1 28 0 (by decide))
  have Z3987 := (m.pairC 16 0 31 0 (by decide))
  have Z3988 := (m.pairC 16 1 31 0 (by decide))
  have Z3989 := (m.pairC 16 0 32 0 (by decide))
  have Z3991 := (m.pairC 16 1 32 0 (by decide))
  have Z3993 := (m.pairC 16 0 38 0 (by decide))
  have Z3994 := (m.pairC 16 1 38 0 (by decide))
  have Z3995 := (m.pairC 16 0 42 0 (by decide))
  have Z3996 := (m.pairC 16 1 42 0 (by decide))
  have Z3997 := (m.pairC 16 0 44 0 (by decide))
  have Z3998 := (m.pairC 16 1 44 0 (by decide))
  have Z4000 := (m.pairC 16 1 47 0 (by decide))
  have Z4003 := (m.pairC 16 1 49 0 (by decide))
  have Z4005 := (m.pairC 16 0 50 0 (by decide))
  have Z4006 := (m.pairC 16 1 50 0 (by decide))
  have Z4007 := (m.pairC 16 0 52 0 (by decide))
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
  have Z4022 := (m.pairC 22 0 38 0 (by decide))
  have Z4023 := (m.pairC 22 0 42 0 (by decide))
  have Z4024 := (m.pairC 22 0 44 0 (by decide))
  have Z4025 := (m.pairC 22 0 47 0 (by decide))
  have Z4026 := (m.pairC 22 0 49 0 (by decide))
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
  have Z4057 := (m.pairC 28 0 49 0 (by decide))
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
  have Z4071 := (m.pairC 31 0 49 0 (by decide))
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
  have Z4087 := (m.pairC 32 0 49 0 (by decide))
  have Z4091 := (m.pairC 32 0 50 0 (by decide))
  have Z4093 := (m.pairC 32 0 52 0 (by decide))
  have Z4095 := (m.pairC 32 0 55 0 (by decide))
  have Z4099 := (m.pairC 32 0 59 0 (by decide))
  have Z4101 := (m.pairC 32 0 61 0 (by decide))
  have Z4103 := (m.pairC 38 0 42 0 (by decide))
  have Z4104 := (m.pairC 38 0 44 0 (by decide))
  have Z4105 := (m.pairC 38 0 47 0 (by decide))
  have Z4106 := (m.pairC 38 0 49 0 (by decide))
  have Z4108 := (m.pairC 38 0 50 0 (by decide))
  have Z4109 := (m.pairC 38 0 52 0 (by decide))
  have Z4110 := (m.pairC 38 0 55 0 (by decide))
  have Z4111 := (m.pairC 38 0 56 0 (by decide))
  have Z4112 := (m.pairC 38 0 59 0 (by decide))
  have Z4113 := (m.pairC 38 0 61 0 (by decide))
  have Z4114 := (m.pairC 42 0 44 0 (by decide))
  have Z4115 := (m.pairC 42 0 47 0 (by decide))
  have Z4116 := (m.pairC 42 0 49 0 (by decide))
  have Z4118 := (m.pairC 42 0 50 0 (by decide))
  have Z4119 := (m.pairC 42 0 52 0 (by decide))
  have Z4120 := (m.pairC 42 0 55 0 (by decide))
  have Z4121 := (m.pairC 42 0 56 0 (by decide))
  have Z4122 := (m.pairC 42 0 59 0 (by decide))
  have Z4123 := (m.pairC 42 0 61 0 (by decide))
  have Z4124 := (m.pairC 44 0 47 0 (by decide))
  have Z4125 := (m.pairC 44 0 49 0 (by decide))
  have Z4127 := (m.pairC 44 0 50 0 (by decide))
  have Z4128 := (m.pairC 44 0 52 0 (by decide))
  have Z4129 := (m.pairC 44 0 55 0 (by decide))
  have Z4130 := (m.pairC 44 0 56 0 (by decide))
  have Z4131 := (m.pairC 44 0 59 0 (by decide))
  have Z4132 := (m.pairC 44 0 61 0 (by decide))
  have Z4133 := (m.pairC 47 0 49 0 (by decide))
  have Z4135 := (m.pairC 47 0 50 0 (by decide))
  have Z4136 := (m.pairC 47 0 52 0 (by decide))
  have Z4137 := (m.pairC 47 0 55 0 (by decide))
  have Z4138 := (m.pairC 47 0 56 0 (by decide))
  have Z4139 := (m.pairC 47 0 59 0 (by decide))
  have Z4140 := (m.pairC 47 0 61 0 (by decide))
  have Z4149 := (m.pairC 49 0 59 0 (by decide))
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
  intro h16 h43 h75 h79 h95 h97 h111 h112 h114 h123 h125 h128
  have u16 := posOk (f:=f) (i:=16) ((cell (p:=z) (x:=15) (s:=0) (by decide) (by decide)).mpr h16)
  have u43 := negOk (f:=f) (i:=43) (fun eq => h43 ((cell (p:=z) (x:=42) (s:=0) (by decide) (by decide)).mp eq))
  have u75 := posOk (f:=f) (i:=75) ((cell (p:=z) (x:=10) (s:=1) (by decide) (by decide)).mpr h75)
  have u79 := posOk (f:=f) (i:=79) ((cell (p:=z) (x:=14) (s:=1) (by decide) (by decide)).mpr h79)
  have u95 := negOk (f:=f) (i:=95) (fun eq => h95 ((cell (p:=z) (x:=30) (s:=1) (by decide) (by decide)).mp eq))
  have u97 := negOk (f:=f) (i:=97) (fun eq => h97 ((cell (p:=z) (x:=32) (s:=1) (by decide) (by decide)).mp eq))
  have u111 := negOk (f:=f) (i:=111) (fun eq => h111 ((cell (p:=z) (x:=46) (s:=1) (by decide) (by decide)).mp eq))
  have u112 := negOk (f:=f) (i:=112) (fun eq => h112 ((cell (p:=z) (x:=47) (s:=1) (by decide) (by decide)).mp eq))
  have u114 := negOk (f:=f) (i:=114) (fun eq => h114 ((cell (p:=z) (x:=49) (s:=1) (by decide) (by decide)).mp eq))
  have u123 := negOk (f:=f) (i:=123) (fun eq => h123 ((cell (p:=z) (x:=58) (s:=1) (by decide) (by decide)).mp eq))
  have u125 := negOk (f:=f) (i:=125) (fun eq => h125 ((cell (p:=z) (x:=60) (s:=1) (by decide) (by decide)).mp eq))
  have u128 := negOk (f:=f) (i:=128) (fun eq => h128 ((cell (p:=z) (x:=63) (s:=1) (by decide) (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u11 := (R u75 Z512 75)
  have u80 := (R u16 Z777 16)
  have u18 := Z883
  have u82 := Z884
  have u34 := Z1712
  have u98 := Z1713
  have u63 := Z3230
  have u127 := Z3231
  have u119 := (R (R u127 (R (R (R (R Z3263 u95 95) u111 111) u123 123) u125 125) 127) u128 128)
  have u2 := Z3893
  have u66 := Z3894
  have u55 := (R u119 Z2806 119)
  have good : Claims4 f s2242575 := ⟨⟨⟨⟨⟨⟨(R (R u1 Z18 1) u2 2),Z3928,(R (R u1 Z18 1) u2 2),(R (R u1 Z18 1) u2 2)⟩,Z1187,(R u119 Z2000 119),Z2992⟩,⟨⟨(R u79 Z346 79),Z4029,(R u79 Z346 79),(R u79 Z346 79)⟩,Z1363,Z2265,(R u63 Z3235 63)⟩,⟨⟨(R u79 Z659 79),(R (R Z4115 u43 43) u112 112),(R u79 Z659 79),(R u79 Z659 79)⟩,Z1504,Z2594,Z3613⟩,⟨(R u18 Z985 18),Z1777,Z2781,Z3816⟩⟩,⟨⟨⟨(R u75 (R u65 Z128 65) 75),Z3947,(R u75 (R u65 Z128 65) 75),(R u75 (R u65 Z128 65) 75)⟩,Z1224,Z2056,(R u63 Z3036 63)⟩,⟨⟨(R u75 (R u65 Z443 65) 75),Z4048,(R u75 (R u65 Z443 65) 75),(R u75 (R u65 Z443 65) 75)⟩,Z1412,(R (R Z2323 u111 111) u125 125),(R u63 Z3272 63)⟩,⟨⟨(R u16 Z790 16),(R Z4133 u112 112),(R u16 Z790 16),(R u16 Z790 16)⟩,Z1536,(R u119 Z2633 119),Z3665⟩,⟨Z1043,(R u98 Z1837 98),(R u127 (R u119 Z2846 119) 127),Z3849⟩⟩,⟨⟨⟨(R u65 Z231 65),Z3986,(R u65 Z231 65),(R u65 Z231 65)⟩,Z1267,Z2109,(R (R Z3120 u123 123) u128 128)⟩,⟨⟨(R u79 (R u75 Z550 75) 79),Z4067,(R u79 (R u75 Z550 75) 79),(R u79 (R u75 Z550 75) 79)⟩,Z1437,Z2361,Z3347⟩,⟨⟨(R u18 Z885 18),Z4161,(R u18 Z885 18),(R u18 Z885 18)⟩,(R u63 Z1571 63),Z2691,Z3741⟩,⟨(R u18 Z1087 18),Z1888,(R u119 Z2889 119),Z3882⟩⟩,⟨⟨⟨Z300,Z4008,Z300,Z300⟩,(R u18 Z1306 18),(R u98 Z2161 98),Z3195⟩,⟨⟨Z626,Z4091,Z626,Z626⟩,Z1469,(R u16 Z2450 16),Z3551⟩,⟨Z936,(R u34 (R u1 Z1668 1) 34),(R u119 Z2729 119),Z3786⟩,⟨Z1141,(R u98 Z1942 98),Z2958,(R Z3909 u112 112)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z28 65),Z3932,(R u65 Z28 65),(R u65 Z28 65)⟩,Z1192,Z2014,Z2998⟩,⟨⟨Z382,Z4033,Z382,Z382⟩,(R u75 Z1370 75),(R Z2275 u112 112),(R u63 Z3240 63)⟩,⟨⟨Z705,(R Z4120 u43 43),Z705,Z705⟩,Z1510,Z2602,Z3619⟩,⟨(R u82 Z1007 82),Z1792,Z2789,Z3827⟩⟩,⟨⟨⟨Z185,(R Z3952 u112 112),Z185,Z185⟩,Z1228,Z2064,Z3085⟩,⟨⟨(R u65 Z450 65),Z4053,(R u65 Z450 65),(R u65 Z450 65)⟩,Z1421,(R (R Z2328 u111 111) u125 125),Z3318⟩,⟨⟨(R u16 Z794 16),(R Z4138 u112 112),(R u16 Z794 16),(R u16 Z794 16)⟩,Z1541,Z2653,Z3683⟩,⟨Z1057,Z1852,(R u127 (R u119 Z2852 119) 127),Z3861⟩⟩,⟨⟨⟨(R u65 Z238 65),Z3991,(R u65 Z238 65),(R u65 Z238 65)⟩,Z1277,(R Z2115 u97 97),(R u63 Z3125 63)⟩,⟨⟨(R u79 (R u75 Z556 75) 79),Z4071,(R u79 (R u75 Z556 75) 79),(R u79 (R u75 Z556 75) 79)⟩,Z1441,Z2365,Z3491⟩,⟨⟨(R u82 Z902 82),Z4165,(R u82 Z902 82),(R u82 Z902 82)⟩,(R u16 Z1620 16),(R Z2697 u114 114),Z3759⟩,⟨(R u82 Z1107 82),(R Z1899 u97 97),(R Z2911 u128 128),Z3886⟩⟩,⟨⟨⟨Z316,Z4014,Z316,Z316⟩,(R u82 Z1322 82),(R (R Z2217 u111 111) u123 123),Z3201⟩,⟨⟨(R u79 Z645 79),Z4101,(R u79 Z645 79),(R u79 Z645 79)⟩,Z1478,Z2499,Z3577⟩,⟨Z952,(R u34 Z1723 34),(R u119 Z2739 119),Z3792⟩,⟨(R Z1155 u55 55),(R u98 Z1950 98),(R (R Z2964 u123 123) u125 125),Z3914⟩⟩⟩,⟨⟨⟨⟨(R u1 Z100 1),Z3937,(R u1 Z100 1),(R u1 Z100 1)⟩,Z1203,Z2021,(R Z3015 u114 114)⟩,⟨⟨(R Z403 u80 80),Z4038,(R Z403 u80 80),(R Z403 u80 80)⟩,Z1394,Z2297,(R u63 (R Z3247 u55 55) 63)⟩,⟨⟨(R Z719 u80 80),(R Z4124 u112 112),(R Z719 u80 80),(R Z719 u80 80)⟩,Z1527,(R Z2616 u55 55),Z3635⟩,⟨(R u82 Z1011 82),(R u34 Z1801 34),Z2799,Z3831⟩⟩,⟨⟨⟨(R u1 Z205 1),Z3957,(R u1 Z205 1),(R u1 Z205 1)⟩,Z1236,(R Z2086 u43 43),Z3094⟩,⟨⟨(R Z510 u66 66),Z4057,(R Z510 u66 66),(R Z510 u66 66)⟩,Z1426,Z2332,Z3327⟩,⟨⟨(R u18 (R u1 Z833 1) 18),Z4153,(R u18 (R u1 Z833 1) 18),(R u18 (R u1 Z833 1) 18)⟩,Z1547,Z2665,Z3697⟩,⟨Z1064,Z1867,Z2871,Z3868⟩⟩,⟨⟨⟨Z276,(R Z3996 u43 43),Z276,Z276⟩,Z1285,(R u34 Z2131 34),(R u63 Z3135 63)⟩,⟨⟨Z565,Z4076,Z565,Z565⟩,Z1452,(R Z2377 u112 112),Z3498⟩,⟨(R u82 Z910 82),(R (R Z1653 u80 80) u95 95),Z2707,Z3763⟩,⟨(R u82 Z1115 82),Z1905,Z2920,Z3900⟩⟩,⟨⟨⟨(R u79 Z331 79),Z4019,(R u79 Z331 79),(R u79 Z331 79)⟩,(R u82 Z1329 82),Z2240,Z3223⟩,⟨⟨Z650,Z4106,Z650,Z650⟩,(R (R Z1495 u95 95) u125 125),Z2525,Z3589⟩,⟨Z963,(R u98 Z1739 98),Z2755,Z3800⟩,⟨(R u119 Z1162 119),Z1971,Z2969,Z3918⟩⟩⟩,⟨⟨⟨⟨(R u65 Z115 65),Z3943,(R u65 Z115 65),(R u65 Z115 65)⟩,Z1216,Z2040,(R u63 Z3023 63)⟩,⟨⟨(R u1 Z426 1),Z4044,(R u1 Z426 1),(R u1 Z426 1)⟩,Z1400,Z2307,(R u63 Z3268 63)⟩,⟨⟨(R u79 (R u75 Z761 75) 79),Z4129,(R u79 (R u75 Z761 75) 79),(R u79 (R u75 Z761 75) 79)⟩,Z1532,Z2623,Z3644⟩,⟨Z1027,(R u98 Z1826 98),(R u127 (R u119 Z2837 119) 127),Z3839⟩⟩,⟨⟨⟨(R u1 Z213 1),Z3981,(R u1 Z213 1),(R u1 Z213 1)⟩,Z1248,Z2096,Z3113⟩,⟨⟨(R u79 (R u75 Z544 75) 79),Z4062,(R u79 (R u75 Z544 75) 79),(R u79 (R u75 Z544 75) 79)⟩,Z1430,Z2342,Z3335⟩,⟨⟨(R u82 (R u65 Z859 65) 82),Z4157,(R u82 (R u65 Z859 65) 82),(R u82 (R u65 Z859 65) 82)⟩,(R u63 Z1560 63),Z2678,Z3733⟩,⟨Z1074,Z1877,(R Z2881 u55 55),Z3877⟩⟩,⟨⟨⟨Z288,Z4003,Z288,Z288⟩,(R u18 Z1293 18),(R u98 Z2152 98),(R u63 Z3139 63)⟩,⟨⟨Z607,(R Z4081 u43 43),Z607,Z607⟩,Z1457,(R u63 Z2385 63),Z3539⟩,⟨Z924,(R (R (R Z1657 u80 80) u95 95) u128 128),(R Z2722 u55 55),Z3771⟩,⟨Z1126,(R u98 Z1932 98),Z2938,Z3904⟩⟩,⟨⟨⟨(R u79 Z340 79),Z4024,(R u79 Z340 79),(R u79 Z340 79)⟩,Z1343,Z2253,(R (R Z3227 u125 125) u128 128)⟩,⟨⟨Z654,Z4111,Z654,Z654⟩,Z1500,(R u34 (R u18 Z2551 18) 34),Z3595⟩,⟨(R u18 Z971 18),Z1756,Z2767,Z3806⟩,⟨(R Z1176 u95 95),(R Z1984 u55 55),Z2978,Z3923⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u65 Z24 65),(R Z3929 u43 43),(R u65 Z24 65),(R u65 Z24 65)⟩,Z1189,(R Z2006 u111 111),Z2994⟩,⟨⟨Z349,Z4030,Z349,Z349⟩,(R Z1364 u11 11),Z2269,(R u63 Z3236 63)⟩,⟨⟨(R u79 Z660 79),(R Z4116 u43 43),(R u79 Z660 79),(R u79 Z660 79)⟩,Z1507,Z2596,Z3614⟩,⟨(R u82 Z997 82),Z1780,Z2782,Z3817⟩⟩,⟨⟨⟨(R u75 (R u65 Z129 65) 75),Z3949,(R u75 (R u65 Z129 65) 75),(R u75 (R u65 Z129 65) 75)⟩,Z1225,(R Z2058 u112 112),Z3071⟩,⟨⟨(R u75 (R u65 Z446 65) 75),Z4049,(R u75 (R u65 Z446 65) 75),(R u75 (R u65 Z446 65) 75)⟩,Z1413,(R Z2324 u111 111),(R u63 Z3273 63)⟩,⟨⟨(R u16 Z791 16),(R Z4135 u112 112),(R u16 Z791 16),(R u16 Z791 16)⟩,Z1538,(R Z2644 u123 123),Z3670⟩,⟨Z1044,(R u98 Z1838 98),(R u127 (R u119 Z2847 119) 127),Z3854⟩⟩,⟨⟨⟨(R u65 Z232 65),Z3987,(R u65 Z232 65),(R u65 Z232 65)⟩,Z1268,(R Z2111 u97 97),(R Z3121 u123 123)⟩,⟨⟨(R u79 (R u75 Z551 75) 79),(R Z4068 u43 43),(R u79 (R u75 Z551 75) 79),(R u79 (R u75 Z551 75) 79)⟩,Z1438,Z2362,Z3403⟩,⟨⟨(R u18 Z894 18),Z4162,(R u18 Z894 18),(R u18 Z894 18)⟩,Z1606,Z2692,Z3745⟩,⟨(R u18 Z1089 18),Z1892,(R u119 Z2891 119),Z3883⟩⟩,⟨⟨⟨Z303,Z4010,Z303,Z303⟩,(R u18 Z1308 18),(R u75 Z2200 75),Z3198⟩,⟨⟨Z628,Z4093,Z628,Z628⟩,Z1470,(R u16 Z2453 16),Z3572⟩,⟨Z937,(R u34 (R u1 Z1669 1) 34),(R u119 Z2730 119),Z3787⟩,⟨(R Z1151 u55 55),(R u98 Z1943 98),(R (R Z2959 u123 123) u125 125),Z3910⟩⟩⟩,⟨⟨⟨⟨(R u65 Z29 65),Z3934,(R u65 Z29 65),(R u65 Z29 65)⟩,Z1197,Z2016,Z3003⟩,⟨⟨(R Z400 u80 80),Z4034,(R Z400 u80 80),(R Z400 u80 80)⟩,(R u75 Z1375 75),Z2276,(R u63 Z3242 63)⟩,⟨⟨Z707,(R Z4121 u43 43),Z707,Z707⟩,Z1515,Z2603,Z3620⟩,⟨(R u82 Z1008 82),(R Z1795 u97 97),Z2793,Z3828⟩⟩,⟨⟨⟨(R Z190 u66 66),Z3953,(R Z190 u66 66),(R Z190 u66 66)⟩,Z1230,Z2070,Z3086⟩,⟨⟨(R u65 Z452 65),(R Z4054 u43 43),(R u65 Z452 65),(R u65 Z452 65)⟩,Z1423,Z2329,Z3319⟩,⟨⟨(R u16 Z795 16),(R Z4139 u112 112),(R u16 Z795 16),(R u16 Z795 16)⟩,Z1542,Z2654,Z3684⟩,⟨Z1058,Z1854,(R u119 Z2855 119),Z3862⟩⟩,⟨⟨⟨(R u65 Z239 65),Z3993,(R u65 Z239 65),(R u65 Z239 65)⟩,Z1280,Z2117,(R u63 Z3126 63)⟩,⟨⟨(R u79 (R u75 Z557 75) 79),Z4073,(R u79 (R u75 Z557 75) 79),(R u79 (R u75 Z557 75) 79)⟩,Z1444,Z2374,Z3493⟩,⟨⟨(R u82 Z903 82),Z4166,(R u82 Z903 82),(R u82 Z903 82)⟩,(R u16 Z1623 16),(R Z2699 u114 114),Z3760⟩,⟨(R u82 Z1109 82),(R Z1900 u97 97),Z2912,Z3895⟩⟩,⟨⟨⟨Z319,Z4016,Z319,Z319⟩,(R u82 Z1323 82),Z2223,Z3220⟩,⟨⟨(R u79 Z646 79),(R Z4103 u43 43),(R u79 Z646 79),(R u79 Z646 79)⟩,Z1479,Z2511,Z3578⟩,⟨Z953,(R u34 (R Z1729 u2 2) 34),(R u119 Z2742 119),Z3794⟩,⟨Z1156,Z1958,Z2965,Z3915⟩⟩⟩,⟨⟨⟨⟨(R u1 Z101 1),Z3938,(R u1 Z101 1),(R u1 Z101 1)⟩,Z1210,Z2025,(R Z3016 u114 114)⟩,⟨⟨(R Z405 u80 80),(R Z4039 u43 43),(R Z405 u80 80),(R Z405 u80 80)⟩,Z1395,Z2299,(R u63 Z3265 63)⟩,⟨⟨(R Z720 u80 80),Z4125,(R Z720 u80 80),(R Z720 u80 80)⟩,Z1528,(R Z2619 u55 55),Z3637⟩,⟨(R u82 Z1012 82),(R u34 Z1802 34),(R Z2802 u114 114),Z3832⟩⟩,⟨⟨⟨(R u1 Z207 1),Z3958,(R u1 Z207 1),(R u1 Z207 1)⟩,Z1239,(R Z2088 u43 43),Z3096⟩,⟨⟨(R u79 (R u75 Z539 75) 79),Z4059,(R u79 (R u75 Z539 75) 79),(R u79 (R u75 Z539 75) 79)⟩,Z1427,Z2333,Z3328⟩,⟨⟨(R u18 (R u1 Z836 1) 18),Z4154,(R u18 (R u1 Z836 1) 18),(R u18 (R u1 Z836 1) 18)⟩,Z1551,Z2670,Z3703⟩,⟨Z1069,Z1868,Z2872,Z3873⟩⟩,⟨⟨⟨Z281,Z3997,Z281,Z281⟩,Z1286,(R u98 Z2145 98),(R u63 Z3136 63)⟩,⟨⟨(R u75 Z594 75),Z4077,(R u75 Z594 75),(R u75 Z594 75)⟩,Z1453,(R Z2378 u112 112),Z3525⟩,⟨(R (R u82 (R Z916 u66 66) 82) u114 114),(R (R Z1654 u95 95) u128 128),Z2708,Z3764⟩,⟨(R u82 Z1119 82),(R u34 Z1910 34),Z2933,Z3901⟩⟩,⟨⟨⟨Z333,Z4020,Z333,Z333⟩,(R u82 Z1331 82),Z2241,(R (R Z3224 u125 125) u128 128)⟩,⟨⟨Z651,Z4108,Z651,Z651⟩,(R (R Z1496 u95 95) u125 125),(R (R Z2537 u97 97) u114 114),Z3591⟩,⟨Z966,(R (R u98 (R (R Z1745 u66 66) u97 97) 98) u114 114),Z2757,Z3801⟩,⟨(R u119 Z1165 119),(R Z1979 u55 55),Z2971,Z3920⟩⟩⟩,⟨⟨⟨⟨(R u75 (R u65 Z116 65) 75),Z3944,(R u75 (R u65 Z116 65) 75),(R u75 (R u65 Z116 65) 75)⟩,Z1217,Z2041,(R u63 Z3025 63)⟩,⟨⟨(R Z429 u11 11),Z4045,(R Z429 u11 11),(R Z429 u11 11)⟩,Z1401,Z2309,(R u63 Z3269 63)⟩,⟨⟨(R (R (R (R u79 Z774 79) u80 80) u95 95) u111 111),Z4130,(R (R (R (R u79 Z774 79) u80 80) u95 95) u111 111),(R (R (R (R u79 Z774 79) u80 80) u95 95) u111 111)⟩,Z1533,(R u119 Z2626 119),Z3649⟩,⟨Z1037,(R u98 Z1828 98),(R u127 (R u119 Z2840 119) 127),Z3841⟩⟩,⟨⟨⟨(R u65 Z221 65),Z3982,(R u65 Z221 65),(R u65 Z221 65)⟩,Z1251,Z2102,Z3117⟩,⟨⟨(R u79 (R u75 Z545 75) 79),Z4063,(R u79 (R u75 Z545 75) 79),(R u79 (R u75 Z545 75) 79)⟩,Z1432,Z2343,Z3337⟩,⟨⟨(R u82 (R u65 Z862 65) 82),Z4158,(R u82 (R u65 Z862 65) 82),(R u82 (R u65 Z862 65) 82)⟩,(R u63 Z1562 63),Z2681,Z3735⟩,⟨Z1076,Z1880,(R Z2883 u55 55),Z3878⟩⟩,⟨⟨⟨Z293,Z4005,Z293,Z293⟩,(R u18 Z1297 18),(R u98 Z2154 98),(R u63 Z3140 63)⟩,⟨⟨(R Z617 u80 80),Z4083,(R Z617 u80 80),(R Z617 u80 80)⟩,Z1464,(R u63 Z2390 63),Z3540⟩,⟨Z926,(R (R Z1658 u80 80) u128 128),(R Z2724 u55 55),Z3773⟩,⟨Z1129,(R u98 Z1936 98),Z2946,Z3906⟩⟩,⟨⟨⟨(R u79 Z341 79),(R Z4025 u112 112),(R u79 Z341 79),(R u79 Z341 79)⟩,Z1345,Z2257,(R Z3229 u128 128)⟩,⟨⟨(R u79 Z656 79),Z4112,(R u79 Z656 79),(R u79 Z656 79)⟩,Z1501,(R u34 (R u18 Z2557 18) 34),Z3596⟩,⟨(R u18 Z974 18),Z1765,Z2768,Z3808⟩,⟨Z1182,(R u119 Z1987 119),Z2989,Z3924⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u65 Z25 65),Z3930,(R u65 Z25 65),(R u65 Z25 65)⟩,Z1190,Z2011,Z2995⟩,⟨⟨Z353,Z4031,Z353,Z353⟩,(R Z1366 u11 11),(R Z2270 u112 112),(R u63 Z3237 63)⟩,⟨⟨Z664,(R Z4118 u43 43),Z664,Z664⟩,Z1508,Z2597,Z3615⟩,⟨(R u82 Z998 82),Z1781,Z2787,Z3823⟩⟩,⟨⟨⟨Z161,(R Z3950 u43 43),Z161,Z161⟩,Z1226,(R Z2059 u112 112),Z3079⟩,⟨⟨(R u75 (R u65 Z447 65) 75),Z4050,(R u75 (R u65 Z447 65) 75),(R u75 (R u65 Z447 65) 75)⟩,Z1414,(R (R Z2325 u111 111) u125 125),(R u63 Z3274 63)⟩,⟨⟨(R u16 Z792 16),(R Z4136 u112 112),(R u16 Z792 16),(R u16 Z792 16)⟩,Z1539,Z2647,Z3680⟩,⟨Z1051,(R u98 Z1839 98),(R u127 (R u119 Z2849 119) 127),Z3858⟩⟩,⟨⟨⟨(R u65 Z233 65),Z3988,(R u65 Z233 65),(R u65 Z233 65)⟩,Z1273,(R Z2112 u97 97),(R (R Z3122 u123 123) u128 128)⟩,⟨⟨(R u75 Z554 75),Z4069,(R u75 Z554 75),(R u75 Z554 75)⟩,Z1439,Z2363,Z3488⟩,⟨⟨(R u18 (R Z900 u2 2) 18),Z4163,(R u18 (R Z900 u2 2) 18),(R u18 (R Z900 u2 2) 18)⟩,Z1617,Z2693,Z3756⟩,⟨(R u18 Z1094 18),Z1893,(R u119 Z2892 119),Z3884⟩⟩,⟨⟨⟨Z306,Z4012,Z306,Z306⟩,(R u82 Z1316 82),(R u75 Z2205 75),Z3199⟩,⟨⟨Z637,Z4095,Z637,Z637⟩,Z1471,Z2456,Z3574⟩,⟨Z938,(R u34 Z1716 34),Z2733,Z3789⟩,⟨(R Z1153 u55 55),(R u98 Z1948 98),(R (R Z2960 u123 123) u125 125),Z3912⟩⟩⟩,⟨⟨⟨⟨(R u65 Z31 65),Z3935,(R u65 Z31 65),(R u65 Z31 65)⟩,Z1200,Z2019,Z3004⟩,⟨⟨(R Z401 u80 80),Z4035,(R Z401 u80 80),(R Z401 u80 80)⟩,(R u75 Z1381 75),Z2281,(R u63 Z3243 63)⟩,⟨⟨Z716,(R Z4122 u43 43),Z716,Z716⟩,Z1521,Z2608,Z3632⟩,⟨(R u82 Z1009 82),(R Z1796 u97 97),Z2794,Z3829⟩⟩,⟨⟨⟨(R Z191 u66 66),Z3955,(R Z191 u66 66),(R Z191 u66 66)⟩,Z1231,Z2083,Z3092⟩,⟨⟨Z497,Z4055,Z497,Z497⟩,Z1424,Z2330,Z3323⟩,⟨⟨(R u16 Z796 16),(R Z4140 u112 112),(R u16 Z796 16),(R u16 Z796 16)⟩,Z1545,Z2655,Z3686⟩,⟨Z1059,Z1855,Z2859,Z3863⟩⟩,⟨⟨⟨Z244,Z3994,Z244,Z244⟩,Z1282,(R u34 Z2119 34),(R u63 Z3127 63)⟩,⟨⟨(R u75 Z558 75),Z4074,(R u75 Z558 75),(R u75 Z558 75)⟩,Z1446,Z2375,Z3495⟩,⟨⟨(R u82 Z906 82),Z4167,(R u82 Z906 82),(R u82 Z906 82)⟩,Z1628,Z2700,Z3761⟩,⟨(R u82 Z1113 82),(R Z1901 u97 97),Z2914,Z3896⟩⟩,⟨⟨⟨(R u79 Z328 79),Z4017,(R u79 Z328 79),(R u79 Z328 79)⟩,(R u82 Z1325 82),Z2235,Z3221⟩,⟨⟨(R u79 Z647 79),Z4104,(R u79 Z647 79),(R u79 Z647 79)⟩,Z1481,Z2512,Z3579⟩,⟨Z960,(R u98 Z1735 98),(R Z2751 u125 125),Z3797⟩,⟨Z1158,Z1962,Z2966,Z3916⟩⟩⟩,⟨⟨⟨⟨(R u1 Z104 1),Z3939,(R u1 Z104 1),(R u1 Z104 1)⟩,Z1213,Z2028,(R Z3017 u114 114)⟩,⟨⟨(R u1 Z423 1),Z4040,(R u1 Z423 1),(R u1 Z423 1)⟩,Z1398,Z2300,(R u63 Z3266 63)⟩,⟨⟨(R Z721 u80 80),Z4127,(R Z721 u80 80),(R Z721 u80 80)⟩,Z1529,(R Z2620 u55 55),Z3639⟩,⟨Z1023,(R u34 Z1811 34),(R Z2804 u114 114),Z3835⟩⟩,⟨⟨⟨(R u1 Z211 1),Z3959,(R u1 Z211 1),(R u1 Z211 1)⟩,Z1242,Z2091,Z3111⟩,⟨⟨(R u75 Z542 75),Z4060,(R u75 Z542 75),(R u75 Z542 75)⟩,Z1428,Z2339,Z3331⟩,⟨⟨(R u18 (R u1 Z838 1) 18),Z4155,(R u18 (R u1 Z838 1) 18),(R u18 (R u1 Z838 1) 18)⟩,Z1552,Z2671,Z3704⟩,⟨Z1070,Z1874,Z2878,Z3874⟩⟩,⟨⟨⟨Z282,Z3998,Z282,Z282⟩,Z1288,(R u98 Z2148 98),(R u63 Z3137 63)⟩,⟨⟨(R u75 Z601 75),Z4078,(R u75 Z601 75),(R u75 Z601 75)⟩,Z1454,(R Z2379 u112 112),Z3536⟩,⟨Z917,(R (R (R Z1655 u80 80) u95 95) u128 128),Z2709,Z3765⟩,⟨(R u82 Z1120 82),(R u34 Z1911 34),Z2934,Z3902⟩⟩,⟨⟨⟨(R u79 Z334 79),Z4022,(R u79 Z334 79),(R u79 Z334 79)⟩,(R u82 Z1332 82),Z2242,(R (R Z3225 u125 125) u128 128)⟩,⟨⟨Z652,Z4109,Z652,Z652⟩,(R (R Z1497 u95 95) u125 125),(R (R Z2538 u97 97) u114 114),Z3593⟩,⟨Z967,Z1746,Z2761,Z3803⟩,⟨(R u119 Z1168 119),(R Z1982 u55 55),Z2972,Z3921⟩⟩⟩,⟨⟨⟨⟨(R u65 Z118 65),Z3945,(R u65 Z118 65),(R u65 Z118 65)⟩,Z1222,Z2044,(R u63 Z3029 63)⟩,⟨⟨(R u75 (R u65 Z434 65) 75),Z4046,(R u75 (R u65 Z434 65) 75),(R u75 (R u65 Z434 65) 75)⟩,Z1403,Z2311,(R u63 Z3270 63)⟩,⟨⟨(R u16 Z788 16),Z4131,(R u16 Z788 16),(R u16 Z788 16)⟩,Z1534,(R u119 Z2627 119),Z3651⟩,⟨Z1038,(R u98 Z1829 98),(R u127 (R u119 Z2841 119) 127),Z3847⟩⟩,⟨⟨⟨(R u65 Z225 65),Z3984,(R u65 Z225 65),(R u65 Z225 65)⟩,Z1262,Z2103,(R (R Z3118 u123 123) u128 128)⟩,⟨⟨(R u75 Z547 75),Z4064,(R u75 Z547 75),(R u75 Z547 75)⟩,Z1433,Z2345,Z3339⟩,⟨⟨(R u82 (R u65 Z864 65) 82),Z4159,(R u82 (R u65 Z864 65) 82),(R u82 (R u65 Z864 65) 82)⟩,(R u63 Z1566 63),Z2682,Z3738⟩,⟨(R u18 Z1077 18),Z1886,(R Z2884 u55 55),Z3880⟩⟩,⟨⟨⟨(R Z296 u66 66),Z4006,(R Z296 u66 66),(R Z296 u66 66)⟩,(R u18 Z1299 18),(R u98 Z2157 98),Z3177⟩,⟨⟨Z618,(R Z4085 u112 112),Z618,Z618⟩,Z1465,(R u63 Z2396 63),Z3542⟩,⟨Z934,(R u34 (R u1 Z1663 1) 34),(R Z2726 u55 55),Z3774⟩,⟨Z1130,(R u98 Z1937 98),Z2947,(R Z3907 u43 43)⟩⟩,⟨⟨⟨(R u79 Z343 79),Z4026,(R u79 Z343 79),(R u79 Z343 79)⟩,Z1350,Z2258,(R u63 Z3232 63)⟩,⟨⟨(R u79 Z657 79),Z4113,(R u79 Z657 79),(R u79 Z657 79)⟩,Z1502,(R u34 (R u18 Z2560 18) 34),Z3601⟩,⟨(R u18 Z981 18),(R Z1768 u43 43),Z2778,Z3809⟩,⟨Z1184,(R u119 Z1990 119),Z2990,Z3925⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u65 Z26 65),(R Z3931 u112 112),(R u65 Z26 65),(R u65 Z26 65)⟩,Z1191,Z2013,Z2997⟩,⟨⟨(R u16 Z362 16),Z4032,(R u16 Z362 16),(R u16 Z362 16)⟩,(R Z1367 u11 11),(R Z2271 u112 112),(R u63 Z3239 63)⟩,⟨⟨Z669,(R Z4119 u43 43),Z669,Z669⟩,Z1509,Z2598,Z3617⟩,⟨(R u82 Z1000 82),Z1789,Z2788,Z3826⟩⟩,⟨⟨⟨Z184,Z3951,Z184,Z184⟩,Z1227,(R Z2063 u112 112),Z3080⟩,⟨⟨(R u65 Z449 65),Z4051,(R u65 Z449 65),(R u65 Z449 65)⟩,Z1415,(R (R Z2326 u111 111) u125 125),Z3317⟩,⟨⟨(R u16 Z793 16),(R Z4137 u112 112),(R u16 Z793 16),(R u16 Z793 16)⟩,Z1540,Z2652,Z3682⟩,⟨Z1052,(R u98 Z1841 98),(R u127 (R u119 Z2850 119) 127),Z3860⟩⟩,⟨⟨⟨(R u65 Z237 65),Z3989,(R u65 Z237 65),(R u65 Z237 65)⟩,Z1274,(R Z2114 u97 97),(R Z3123 u128 128)⟩,⟨⟨(R u79 (R u75 Z555 75) 79),(R Z4070 u112 112),(R u79 (R u75 Z555 75) 79),(R u79 (R u75 Z555 75) 79)⟩,Z1440,Z2364,Z3489⟩,⟨⟨(R u82 Z901 82),Z4164,(R u82 Z901 82),(R u82 Z901 82)⟩,(R u16 Z1618 16),(R Z2696 u114 114),Z3758⟩,⟨(R u82 Z1103 82),Z1898,Z2897,Z3885⟩⟩,⟨⟨⟨Z310,Z4013,Z310,Z310⟩,(R u82 Z1319 82),(R u75 Z2211 75),Z3200⟩,⟨⟨Z638,Z4099,Z638,Z638⟩,Z1473,Z2488,Z3575⟩,⟨Z948,(R u34 Z1720 34),(R u119 Z2738 119),Z3791⟩,⟨(R Z1154 u55 55),(R u98 Z1949 98),(R (R Z2961 u123 123) u125 125),Z3913⟩⟩⟩,⟨⟨⟨⟨(R (R (R u65 Z34 65) u66 66) u97 97),Z3936,(R (R (R u65 Z34 65) u66 66) u97 97),(R (R (R u65 Z34 65) u66 66) u97 97)⟩,Z1202,Z2020,(R Z3013 u114 114)⟩,⟨⟨Z402,Z4036,Z402,Z402⟩,(R (R Z1389 u95 95) u123 123),Z2285,(R u63 Z3246 63)⟩,⟨⟨(R Z718 u80 80),(R Z4123 u43 43),(R Z718 u80 80),(R Z718 u80 80)⟩,Z1526,(R Z2615 u55 55),Z3633⟩,⟨(R u82 Z1010 82),Z1799,Z2795,Z3830⟩⟩,⟨⟨⟨Z194,Z3956,Z194,Z194⟩,Z1235,(R Z2085 u43 43),Z3093⟩,⟨⟨(R Z509 u66 66),(R Z4056 u112 112),(R Z509 u66 66),(R Z509 u66 66)⟩,Z1425,Z2331,Z3325⟩,⟨⟨(R u16 Z797 16),Z4149,(R u16 Z797 16),(R u16 Z797 16)⟩,Z1546,Z2664,Z3688⟩,⟨Z1063,Z1866,Z2870,Z3866⟩⟩,⟨⟨⟨Z275,(R Z3995 u43 43),Z275,Z275⟩,Z1283,(R u34 Z2125 34),(R u63 Z3128 63)⟩,⟨⟨(R u75 Z562 75),Z4075,(R u75 Z562 75),(R u75 Z562 75)⟩,Z1447,(R Z2376 u112 112),Z3496⟩,⟨(R u82 Z907 82),Z1643,Z2705,Z3762⟩,⟨(R u82 Z1114 82),(R Z1903 u97 97),Z2917,Z3899⟩⟩,⟨⟨⟨Z330,Z4018,Z330,Z330⟩,(R u82 Z1328 82),Z2236,Z3222⟩,⟨⟨(R u79 Z648 79),(R Z4105 u112 112),(R u79 Z648 79),(R u79 Z648 79)⟩,(R Z1494 u95 95),Z2513,Z3586⟩,⟨Z961,(R u98 Z1736 98),Z2753,Z3799⟩,⟨(R u119 Z1159 119),Z1965,Z2968,Z3917⟩⟩⟩,⟨⟨⟨⟨(R Z113 u11 11),Z3942,(R Z113 u11 11),(R Z113 u11 11)⟩,Z1214,Z2031,(R u63 Z3019 63)⟩,⟨⟨(R u1 Z424 1),(R Z4041 u112 112),(R u1 Z424 1),(R u1 Z424 1)⟩,Z1399,Z2302,(R u63 Z3267 63)⟩,⟨⟨(R Z723 u80 80),Z4128,(R Z723 u80 80),(R Z723 u80 80)⟩,Z1530,(R u119 Z2621 119),Z3641⟩,⟨Z1025,(R u34 Z1813 34),(R u127 (R u119 Z2834 119) 127),Z3837⟩⟩,⟨⟨⟨(R u1 Z212 1),Z3960,(R u1 Z212 1),(R u1 Z212 1)⟩,Z1247,Z2093,Z3112⟩,⟨⟨(R u79 (R u75 Z543 75) 79),Z4061,(R u79 (R u75 Z543 75) 79),(R u79 (R u75 Z543 75) 79)⟩,Z1429,Z2341,Z3333⟩,⟨⟨(R u18 (R u1 Z840 1) 18),Z4156,(R u18 (R u1 Z840 1) 18),(R u18 (R u1 Z840 1) 18)⟩,(R u63 Z1557 63),Z2673,Z3706⟩,⟨Z1072,Z1875,(R Z2880 u55 55),Z3875⟩⟩,⟨⟨⟨Z287,(R Z4000 u112 112),Z287,Z287⟩,(R u18 Z1290 18),(R u98 Z2151 98),(R u63 Z3138 63)⟩,⟨⟨Z605,Z4079,Z605,Z605⟩,Z1455,(R Z2381 u112 112),Z3538⟩,⟨Z922,(R (R (R Z1656 u80 80) u95 95) u128 128),(R Z2721 u55 55),Z3767⟩,⟨(R u82 Z1121 82),(R u34 Z1922 34),Z2935,Z3903⟩⟩,⟨⟨⟨(R u79 Z335 79),(R Z4023 u43 43),(R u79 Z335 79),(R u79 Z335 79)⟩,Z1341,Z2252,(R (R Z3226 u125 125) u128 128)⟩,⟨⟨Z653,Z4110,Z653,Z653⟩,(R (R Z1499 u95 95) u125 125),(R (R Z2539 u97 97) u114 114),Z3594⟩,⟨Z970,Z1752,Z2762,Z3805⟩,⟨(R u119 Z1171 119),(R Z1983 u55 55),Z2977,Z3922⟩⟩⟩,⟨⟨⟨⟨(R u75 (R u65 Z125 65) 75),Z3946,(R u75 (R u65 Z125 65) 75),(R u75 (R u65 Z125 65) 75)⟩,Z1223,Z2053,(R u63 Z3031 63)⟩,⟨⟨(R u65 Z440 65),Z4047,(R u65 Z440 65),(R u65 Z440 65)⟩,Z1404,Z2320,(R u63 Z3271 63)⟩,⟨⟨(R u16 Z789 16),Z4132,(R u16 Z789 16),(R u16 Z789 16)⟩,Z1535,(R u119 Z2632 119),Z3661⟩,⟨Z1039,(R u98 Z1836 98),(R u127 (R u119 Z2843 119) 127),Z3848⟩⟩,⟨⟨⟨(R u65 Z227 65),Z3985,(R u65 Z227 65),(R u65 Z227 65)⟩,Z1265,Z2106,(R (R Z3119 u123 123) u128 128)⟩,⟨⟨(R u75 Z548 75),Z4065,(R u75 Z548 75),(R u75 Z548 75)⟩,Z1436,Z2354,Z3341⟩,⟨⟨(R u82 (R u65 Z866 65) 82),Z4160,(R u82 (R u65 Z866 65) 82),(R u82 (R u65 Z866 65) 82)⟩,(R u63 Z1568 63),Z2690,Z3739⟩,⟨(R u18 Z1083 18),Z1887,(R u119 Z2886 119),Z3881⟩⟩,⟨⟨⟨(R Z298 u66 66),Z4007,(R Z298 u66 66),(R Z298 u66 66)⟩,(R u18 Z1303 18),(R u98 Z2160 98),Z3194⟩,⟨⟨Z624,Z4087,Z624,Z624⟩,Z1467,(R u16 Z2448 16),Z3543⟩,⟨Z935,(R u34 (R u1 Z1666 1) 34),(R u119 Z2727 119),Z3784⟩,⟨Z1132,(R u98 Z1938 98),Z2948,Z3908⟩⟩,⟨⟨⟨(R u79 Z344 79),Z4028,(R u79 Z344 79),(R u79 Z344 79)⟩,Z1356,Z2259,(R u63 Z3233 63)⟩,⟨⟨(R u79 Z658 79),(R Z4114 u43 43),(R u79 Z658 79),(R u79 Z658 79)⟩,Z1503,(R u34 (R u18 Z2561 18) 34),Z3602⟩,⟨(R u18 Z983 18),(R Z1770 u43 43),Z2779,Z3813⟩,⟨Z1186,(R u119 Z1994 119),Z2991,Z3926⟩⟩⟩⟩⟩
  have baseGood := init4 good
  have checked0 : Good4 f bank0 := spliceBase (depth:=6) (n:=217) (p:=prog0) (a:=delta0) baseGood baseGood ready0
  have checked1 : Good4 f bank1 := spliceBase (depth:=6) (n:=217) (p:=prog1) (a:=delta1) baseGood checked0 ready1
  have checked2 : Good4 f bank2 := spliceBase (depth:=6) (n:=217) (p:=prog2) (a:=delta2) baseGood checked1 ready2
  have checked3 : Good4 f bank3 := spliceBase (depth:=6) (n:=217) (p:=prog3) (a:=delta3) baseGood checked2 ready3
  exact refute (finish_target 6 217 checked3 prog4 ready4)
