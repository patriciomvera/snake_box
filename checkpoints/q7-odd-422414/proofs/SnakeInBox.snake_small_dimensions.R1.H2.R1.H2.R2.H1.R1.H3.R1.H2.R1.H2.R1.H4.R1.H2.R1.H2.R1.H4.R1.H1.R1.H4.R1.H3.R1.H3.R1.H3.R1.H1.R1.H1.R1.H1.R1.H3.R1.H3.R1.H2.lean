import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H1_R1_H4_R1_H3_R1_H3_R1_H3_R1_H1_R1_H1_R1_H1_R1_H3_R1_H3_R1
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
private def s2394387 : Store4 := (node (node (node (node (node (lf 141838208024582) (lf 127005338427527) (lf 113263389532298) (lf 13872528070710125068344)) (node (lf 43432789794827) (lf 35737416622125) (lf 8855446076609906966672) (lf 3211577)) (node (lf 954862087519248530) (lf 101717107859607) (lf 123709622493337) (lf 3342709)) (node (lf 121506572230805) (lf 4228309039) (lf 66527500755017) (lf 1425454))) (node (node (lf 11208351879) (lf 11879653513) (lf 14832738445) (lf 8657969249)) (node (lf 96217938911367) (lf 97318524493969) (lf 7852466261) (lf 3195205)) (node (lf 118207768879251) (lf 35737953443865) (lf 1728667) (lf 85771570872336)) (node (lf 86441664369572064459407374) (lf 12953518256) (lf 1117020816129196200) (lf 117661569302606))) (node (node (lf 1812062219) (lf 3288703019) (lf 1712209) (lf 3457297)) (node (lf 114910844559501) (lf 434227) (lf 12617996333166656798742) (lf 3359063)) (node (lf 7896026202252887867526) (lf 136901614280857) (lf 6510338079) (lf 113259898847256)) (node (lf 18143888220177) (lf 127008023060679) (lf 62129722695729) (lf 136354877866086))) (node (node (lf 95117487743115) (lf 26941189349391) (lf 114912858316945) (lf 3309863)) (node (lf 10403111059) (lf 12685090997) (lf 53332287348761) (lf 3309929)) (node (lf 972878684850667656) (lf 4362575925) (lf 1892455) (lf 95668115193886)) (node (lf 30239724216359) (lf 15638012103) (lf 203417436569650) (lf 30239724216359)))) (node (node (node (lf 9799024774) (lf 1035927981128999046) (lf 7315497035) (lf 136905574121656)) (node (lf 87420906365067) (lf 62125695688721) (lf 5839167571) (lf 3440955)) (node (lf 30238650343447) (lf 101167352135830) (lf 136904298930329) (lf 3449251)) (node (lf 990878240020267148) (lf 35738222010417) (lf 13282196222757367775272) (lf 123157516910646))) (node (node (lf 13356032135) (lf 15637749897) (lf 12322848423588720623686) (lf 3187075)) (node (lf 6420178585566483398790) (lf 132503030849681) (lf 16443416787) (lf 3211591)) (node (lf 100615582834823) (lf 94300641436780481642561560) (lf 53332555767837) (lf 105562780467216)) (node (lf 10671538318) (lf 1745101) (lf 199018853187658) (lf 136353267253326))) (node (node (lf 5033385995) (lf 7315365933) (lf 62128917192783) (lf 3408159)) (node (lf 7674638247921714299016) (lf 100617462112403) (lf 119311441649815) (lf 3539287)) (node (lf 84628054144109948558278664) (lf 136901614182553) (lf 1843297) (lf 131951596797976)) (node (lf 53328528777233) (lf 127007486173319) (lf 13577380161132188794928) (lf 2031736))) (node (node (lf 95118293082253) (lf 11142112670088899674126) (lf 132506252353743) (lf 3457327)) (node (lf 14161240211) (lf 16443220149) (lf 53332287234073) (lf 3178861)) (node (lf 2080595987) (lf 11658630518499183001628) (lf 1612345848116068390) (lf 117658348077086)) (node (lf 56628540203047) (lf 14027399305) (lf 8121131093) (lf 56628540203047)))) (node (node (node (lf 2617368583) (lf 7046766631) (lf 14027432139) (lf 1121530463204868280)) (node (lf 96216999387271) (lf 62126769446953) (lf 118211795902611) (lf 3309885)) (node (lf 47830836371475) (lf 35737953558581) (lf 9150593986187708924056) (lf 3359103)) (node (lf 990895282651824268) (lf 96718788228421268288241696) (lf 132506789404841) (lf 1490998))) (node (node (lf 84122371432583) (lf 3154468875) (lf 114912858300615) (lf 3326211)) (node (lf 7600842271574581174406) (lf 132504104607913) (lf 14564368533) (lf 3440975)) (node (lf 118208171532435) (lf 106115288719529) (lf 15101305037) (lf 126453501706256)) (node (lf 35736342749213) (lf 56630687948871) (lf 1941613) (lf 131955757547606))) (node (node (lf 10403045515) (lf 12685025453) (lf 62127843418129) (lf 3522847)) (node (lf 1204243) (lf 3825639475) (lf 118761685926038) (lf 3375457)) (node (lf 101715094462613) (lf 4094058523) (lf 106390194929471083827036192) (lf 100066027552796)) (node (lf 53330676293657) (lf 1035945575462789254) (lf 132506789224625) (lf 53330676293657))) (node (node (lf 1171471) (lf 97318524510351) (lf 123709085556881) (lf 3211569)) (node (lf 86321931657363) (lf 31339772796967) (lf 119311441764505) (lf 3457393)) (node (lf 10671595675) (lf 103915929829532) (lf 15571148966) (lf 136350046027806)) (node (lf 10847144907794660253702) (lf 8560262142083443769480) (lf 16645005524) (lf 10847144907794660253702)))) (node (node (node (lf 9597689991) (lf 11879653543) (lf 14832771277) (lf 210015311609918)) (node (lf 113811198713999) (lf 106114751783085) (lf 6241820755) (lf 3506497)) (node (lf 47832447049751) (lf 66524279136297) (lf 1810635) (lf 3473791)) (node (lf 17044242358287) (lf 106115490054320) (lf 136905372803273) (lf 126456722931776))) (node (node (lf 110512261243017) (lf 95669055742090) (lf 936862535504150670) (lf 3482023)) (node (lf 114908697059469) (lf 8855234388183685070992) (lf 1761367) (lf 3342673)) (node (lf 118209782210711) (lf 136901614297257) (lf 123709890928797) (lf 85772107743256)) (node (lf 53328528793625) (lf 12027736550504451858438) (lf 132507057627309) (lf 131956428636256))) (node (node (lf 13624369291) (lf 15906349229) (lf 62128917192721) (lf 3309861)) (node (lf 5570256915) (lf 12416622771) (lf 53332287348821) (lf 3359079)) (node (lf 828746454143238280) (lf 1414164371881738266) (lf 15101296848) (lf 126454307012636)) (node (lf 1482921) (lf 7047094345) (lf 132506722107568) (lf 1482921))) (node (node (lf 25840603766799) (lf 96768768688270) (lf 132505178546321) (lf 3473719)) (node (lf 117108525703317) (lf 11437260579666835849238) (lf 136903762043081) (lf 3391859)) (node (lf 10671579275) (lf 4362592287) (lf 1908841) (lf 113261375242286)) (node (lf 100616656707719) (lf 1486230763086635018) (lf 66528306077753) (lf 100616656707719))))) (node (node (node (node (lf 1138823) (lf 127005875298439) (lf 1679437) (lf 13872528070709319761976)) (node (lf 25840603750407) (lf 35737416622121) (lf 8855446076609906933904) (lf 3309881)) (node (lf 1237015) (lf 100617327796375) (lf 136903762026649) (lf 3252619)) (node (lf 103914386137229) (lf 4228309023) (lf 66527500754985) (lf 105565330604086))) (node (node (lf 13355835527) (lf 15637815465) (lf 8707854109071898132620) (lf 8657969217)) (node (lf 113810124955783) (lf 132503030849705) (lf 7852499029) (lf 3227973)) (node (lf 87421443301511) (lf 66524816023593) (lf 1663131) (lf 86871082516496)) (node (lf 87421510402190) (lf 178126521466952) (lf 1117024664621220008) (lf 123159127523406))) (node (node (lf 2885804043) (lf 4094009387) (lf 53331750412365) (lf 3424537)) (node (lf 114910844559497) (lf 3691405331) (lf 12617996332616565440534) (lf 3424599)) (node (lf 7896026205551422750854) (lf 106115288604825) (lf 6376054863) (lf 117657945423896)) (node (lf 35736342732825) (lf 118210990497927) (lf 62129454063665) (lf 1884262))) (node (node (lf 95118293049483) (lf 26941189316623) (lf 123709085573321) (lf 3359023)) (node (lf 12013723795) (lf 12416622741) (lf 66526426882073) (lf 3342697)) (node (lf 972878684850651272) (lf 4362575917) (lf 57731273252903) (lf 100066161770526)) (node (lf 56628003282983) (lf 13490512009) (lf 203417436438578) (lf 56628003282983)))) (node (node (node (lf 1105927) (lf 1035927981531652230) (lf 6241787981) (lf 136905573990584)) (node (lf 96216999387275) (lf 35737416605713) (lf 5839151123) (lf 3473723)) (node (lf 47830836387863) (lf 101167352037526) (lf 136903761928345) (lf 3187075)) (node (lf 990895282651873428) (lf 35738222010401) (lf 13282196226605859799080) (lf 126456051843126))) (node (node (lf 7305658333200028598407) (lf 8560118009301034123400) (lf 12322848423588720623630) (lf 3195139)) (node (lf 7600770206283894702214) (lf 106114751766673) (lf 14295916693) (lf 3342663)) (node (lf 118207768879239) (lf 106115288719541) (lf 53332555702301) (lf 113259361976336)) (node (lf 87421510402190) (lf 14228750536) (lf 199018853187626) (lf 1687630))) (node (node (lf 9597722763) (lf 11879686315) (lf 53331750412305) (lf 3440927)) (node (lf 936845489248256140) (lf 12081062034) (lf 118211661586583) (lf 3244381)) (node (lf 84628054252200188107210772) (lf 9150418326558640242840) (lf 106390194929471084095537232) (lf 136349643374616)) (node (lf 53330676293661) (lf 127008023044231) (lf 13577380161131920359472) (lf 53330676293661))) (node (node (lf 112710479126669) (lf 11142112670088899641358) (lf 123709085573265) (lf 3506479)) (node (lf 14161436819) (lf 16443154581) (lf 66526963769369) (lf 3342701)) (node (lf 2080595979) (lf 106115557138589) (lf 1612345298024710182) (lf 123155906297886)) (node (lf 56628003266567) (lf 15638143177) (lf 8121131061) (lf 56628003266567)))) (node (node (node (lf 4764852231) (lf 3825606697) (lf 14832738507) (lf 1056863)) (node (lf 113809185431687) (lf 62126769446929) (lf 14430134419) (lf 3350935)) (node (lf 47832446984211) (lf 35737953558569) (lf 14832787659) (lf 3383707)) (node (lf 1302559) (lf 96718788228421268288176160) (lf 136904835915977) (lf 113262583201856))) (node (node (lf 92919001325703) (lf 385067) (lf 114912858267791) (lf 3350935)) (node (lf 1187857) (lf 132503030800529) (lf 16443482325) (lf 3457359)) (node (lf 118209782145171) (lf 106115288719513) (lf 15101304989) (lf 131951059927056)) (node (lf 53328528793629) (lf 47834057990151) (lf 7584194637) (lf 136353804124246))) (node (node (lf 11476787339) (lf 11879686285) (lf 62128917192777) (lf 3178789)) (node (lf 1812127763) (lf 4094107701) (lf 118761685827734) (lf 3490145)) (node (lf 119307280507029) (lf 4093992987) (lf 123709890961617) (lf 105563585773596)) (node (lf 53330676293649) (lf 5436416071) (lf 132506990739664) (lf 53330676293649))) (node (node (lf 17043571204107) (lf 97318524477583) (lf 132505178579089) (lf 3359031)) (node (lf 117108257235091) (lf 31339772796951) (lf 123709622509769) (lf 3482023)) (node (lf 10537361555) (lf 532543) (lf 127558852591782) (lf 1294366)) (node (lf 10847144912192706764806) (lf 1663051) (lf 16443408564) (lf 10847144912192706764806)))) (node (node (node (lf 11208302727) (lf 12416524455) (lf 15906513101) (lf 8658034801)) (node (lf 96217938911371) (lf 97318524526737) (lf 7852433491) (lf 3522881)) (node (lf 47832446984199) (lf 66524279136281) (lf 1810587) (lf 3506559)) (node (lf 86441664369572614550798358) (lf 106115490054320) (lf 136905372803241) (lf 131954281152576))) (node (node (lf 900812294115631238) (lf 11678351531) (lf 114363102478478) (lf 3514795)) (node (lf 97316511015049) (lf 8855301943827363070096) (lf 48934106488855) (lf 3162451)) (node (lf 118209782145159) (lf 136901614297241) (lf 123709890863261) (lf 86871619387416)) (node (lf 35736342749201) (lf 118211393167559) (lf 16108069036) (lf 136354475212896))) (node (node (lf 13624500363) (lf 15906218125) (lf 101553310987325458780586000) (lf 3326245)) (node (lf 10134659219) (lf 12685058227) (lf 48934106603545) (lf 3424615)) (node (lf 972861642219094152) (lf 1414164371881672730) (lf 15101264080) (lf 131951865233436)) (node (lf 1482925) (lf 7047159881) (lf 1085497268139327664) (lf 1482925))) (node (node (lf 43432789811215) (lf 96768768655502) (lf 132506252353681) (lf 3506487)) (node (lf 117110136316053) (lf 11437260579116744491030) (lf 119311441666201) (lf 3424627)) (node (lf 1286173) (lf 516151) (lf 66528037642343) (lf 117659421818926)) (node (lf 127005875314855) (lf 13893214411) (lf 66527500640313) (lf 127005875314855))))) (node (node (node (node (lf 1204359) (lf 819750800968704134) (lf 5436448843) (lf 136904835801273)) (node (lf 43432789794823) (lf 35737416622097) (lf 8855446076609772716176) (lf 3326265)) (node (lf 17044108140563) (lf 828762948696850582) (lf 136904298930377) (lf 3375481)) (node (lf 121508719730837) (lf 4228243487) (lf 66528037642313) (lf 113261912113206))) (node (node (lf 11208417415) (lf 12416524425) (lf 1695823) (lf 8657838145)) (node (lf 113811198697607) (lf 106114751783057) (lf 14564368595) (lf 3293509)) (node (lf 100615985504407) (lf 66524816023577) (lf 120960373571738) (lf 95667175669776)) (node (lf 10671571094) (lf 1679561) (lf 7315677259) (lf 126457662455886))) (node (node (lf 5033287691) (lf 7315234859) (lf 53331750412361) (lf 3490073)) (node (lf 792713258540826760) (lf 450611) (lf 119311441748167) (lf 3473751)) (node (lf 1253401) (lf 136902151184553) (lf 6376054815) (lf 123155503644696)) (node (lf 53328528777241) (lf 127008023109831) (lf 13577380161132188991568) (lf 136355548954736))) (node (node (lf 112710479093899) (lf 25841409253391) (lf 132505178595529) (lf 3408175)) (node (lf 14161207443) (lf 16443187381) (lf 53332287332377) (lf 3391851)) (node (lf 1269787) (lf 4362575901) (lf 1612345848116297798) (lf 105563719991326)) (node (lf 56628540153895) (lf 14564335817) (lf 203416228479026) (lf 56628540153895)))) (node (node (node (lf 2617319431) (lf 3288670247) (lf 7315529805) (lf 1121530463204868280)) (node (lf 113809185431691) (lf 62126769446957) (lf 1522263958689046546) (lf 3506491)) (node (lf 47832447000599) (lf 100617260679318) (lf 9150593986187843240136) (lf 3219847)) (node (lf 990895282651873420) (lf 35738221944865) (lf 136905372803303) (lf 131953610063926))) (node (node (lf 22541666230281) (lf 1400875) (lf 12322848423588720590862) (lf 3260675)) (node (lf 7600842263877932630150) (lf 132504104607917) (lf 14832836821) (lf 3342667)) (node (lf 118209782161559) (lf 101717107974297) (lf 1567303803253391388) (lf 117657408552976)) (node (lf 18144022470681) (lf 1630279) (lf 199018852991018) (lf 123159664394326))) (node (node (lf 10403029131) (lf 12684992683) (lf 62127843434513) (lf 3473695)) (node (lf 936845489248256136) (lf 12215279762) (lf 118761685926086) (lf 3342685)) (node (lf 84628054252200188107210760) (lf 9150449853405299277976) (lf 106390194929471084095537184) (lf 1245208)) (node (lf 35736342700049) (lf 963883583378350214) (lf 132507057856721) (lf 35736342700049))) (node (node (lf 918828891648401546) (lf 11142112669538808283150) (lf 132505178595473) (lf 3522863)) (node (lf 7748434236364146507923) (lf 9002857885867424759956) (lf 123709622509781) (lf 3285391)) (node (lf 87421711769747) (lf 106115557073053) (lf 128108608413863) (lf 126454441230366)) (node (lf 56628540137479) (lf 14564270217) (lf 1675405039931916340) (lf 56628540137479)))) (node (node (node (lf 2617434119) (lf 7046832169) (lf 15906480331) (lf 1056831)) (node (lf 96217938927759) (lf 91882494582086001678942224) (lf 117661972979858) (lf 3375425)) (node (lf 30238650327047) (lf 35737953558553) (lf 1810643) (lf 3408255)) (node (lf 18144022454295) (lf 96718788228421268019740704) (lf 136904835915945) (lf 117660629778496))) (node (node (lf 92919001391241) (lf 352267) (lf 113813078204559) (lf 3416479)) (node (lf 82208726765350394861289480) (lf 132504104607889) (lf 14832803989) (lf 3490127)) (node (lf 100615985488007) (lf 136902151184567) (lf 14832803997) (lf 136349106503696)) (node (lf 18144022437905) (lf 56630151012359) (lf 7584194605) (lf 1753174))) (node (node (lf 13624270987) (lf 15906250925) (lf 53331750363153) (lf 3195173)) (node (lf 5570224147) (lf 7852204085) (lf 118211594469526) (lf 3514795)) (node (lf 101715094462601) (lf 3422904347) (lf 123709823844560) (lf 113260167282716)) (node (lf 160532187676712) (lf 5973286983) (lf 132506990739632) (lf 160532187676712))) (node (node (lf 17043571204103) (lf 792729753094504590) (lf 132506252353737) (lf 3408183)) (node (lf 117108525670547) (lf 11437260579666835947558) (lf 136904298930391) (lf 3506545)) (node (lf 10537361547) (lf 4362592311) (lf 127558852591782) (lf 100067235512366)) (node (lf 100617059377319) (lf 5302231115) (lf 2039929) (lf 100617059377319)))) (node (node (node (lf 13355786375) (lf 15637749927) (lf 14027432077) (lf 8658034785)) (node (lf 113810124955787) (lf 132503030849709) (lf 5704933397) (lf 3547567)) (node (lf 87421443301523) (lf 35737953542169) (lf 1728715) (lf 3539327)) (node (lf 86441664369572614550798350) (lf 12953551032) (lf 1117024664621465768) (lf 136352327729216))) (node (node (lf 900812294652502150) (lf 11544125578) (lf 114363102445710) (lf 3547567)) (node (lf 114910844559503) (lf 1466419) (lf 12617996333166656897094) (lf 3277139)) (node (lf 6715326495144419672198) (lf 106115288703129) (lf 6510338135) (lf 100065759117336)) (node (lf 53328528793617) (lf 127007486189767) (lf 15906472108) (lf 1835104))) (node (node (lf 7453250302387237781643) (lf 1433647) (lf 123709085573325) (lf 3162407)) (node (lf 10403094675) (lf 12148170901) (lf 53332287348809) (lf 3457383)) (node (lf 972878684850667668) (lf 1414164371210584090) (lf 123709823844560) (lf 136349911810076)) (node (lf 12081004712) (lf 14027399367) (lf 7852417075) (lf 12081004712))) (node (node (lf 43433863553039) (lf 96218677297294) (lf 8265082710607389065360) (lf 3522871)) (node (lf 117110136348821) (lf 101717107957927) (lf 136903762043033) (lf 3178869)) (node (lf 33537050976269) (lf 516143) (lf 62129454243913) (lf 131953073193006)) (node (lf 100617059360903) (lf 13758980235) (lf 13872528070710125199448) (lf 100617059360903))))) (node (node (node (node (lf 1204363) (lf 1035923583082487942) (lf 6241755211) (lf 136905574121688)) (node (lf 43433863667727) (lf 62126769446959) (lf 1728595) (lf 3391803)) (node (lf 17044108140551) (lf 101167352135846) (lf 123709622395033) (lf 3424633)) (node (lf 846763051944411276) (lf 1581121) (lf 13282160193960348811304) (lf 117659958689846))) (node (node (lf 13355901063) (lf 15637881001) (lf 44535523106831) (lf 3162371)) (node (lf 113811198828687) (lf 132504104607919) (lf 14832804051) (lf 3342661)) (node (lf 118208171548823) (lf 94300641405253634983526424) (lf 1810525) (lf 100065222246416)) (node (lf 10671571086) (lf 1745097) (lf 6644391979) (lf 131955220676686))) (node (node (lf 2885902347) (lf 4094042157) (lf 44535523123217) (lf 3359007)) (node (lf 936828446616682632) (lf 417811) (lf 119311441748119) (lf 3490135)) (node (lf 31338296188951) (lf 136902151184537) (lf 6375989279) (lf 126454038577176)) (node (lf 35736342732817) (lf 118211393151111) (lf 13577380161132188991536) (lf 1966192))) (node (node (lf 112711552835723) (lf 11142112670088899674150) (lf 114912858284177) (lf 3440943)) (node (lf 12013756563) (lf 12685058197) (lf 66526963769417) (lf 3457387)) (node (lf 2080612379) (lf 4094009373) (lf 1612345848116297766) (lf 113260301500446)) (node (lf 30239724199943) (lf 15638077641) (lf 2007157) (lf 30239724199943)))) (node (node (node (lf 1543626759) (lf 3825541159) (lf 7315628109) (lf 136904768684216)) (node (lf 87420906365063) (lf 35737416572945) (lf 14430150867) (lf 3522875)) (node (lf 30238650327059) (lf 1515577) (lf 9150562459341049888920) (lf 3416479)) (node (lf 8117414155484147122316) (lf 35737953509409) (lf 132506789404873) (lf 136351656640566))) (node (node (lf 40133852274697) (lf 368683) (lf 12322848423038629232654) (lf 3293443)) (node (lf 7600842271574581174410) (lf 106114751733905) (lf 16443449557) (lf 3359055)) (node (lf 100615985488019) (lf 136901614297269) (lf 15101305045) (lf 123154966773776)) (node (lf 18144022470673) (lf 47834058006599) (lf 199018181902378) (lf 126458199326806))) (node (node (lf 11476770955) (lf 15906218155) (lf 62128917192781) (lf 3490079)) (node (lf 936845489248239752) (lf 1482805) (lf 972895731106496662) (lf 3318163)) (node (lf 84122774184073) (lf 4094058539) (lf 106390194929471084095471648) (lf 86871887822876)) (node (lf 53328528744465) (lf 1035941177416278150) (lf 132507057856689) (lf 53328528744465))) (node (node (lf 918828892453732493) (lf 97318524510375) (lf 132506252353741) (lf 3178801)) (node (lf 29139004497941) (lf 1499191) (lf 136903762043093) (lf 3375473)) (node (lf 87421711769739) (lf 105565801316524) (lf 15571148998) (lf 131951999451166)) (node (lf 10846928735012546469894) (lf 15638012041) (lf 136905641074869) (lf 10846928735012546469894)))) (node (node (node (lf 4765048839) (lf 7046897705) (lf 13758980237) (lf 778303)) (node (lf 113810124972175) (lf 91882494649641645356941328) (lf 1744981) (lf 3440961)) (node (lf 47830836371463) (lf 66524816023607) (lf 14832787611) (lf 3441023)) (node (lf 18144022454287) (lf 106115557171377) (lf 128108608430249) (lf 123158187999296))) (node (node (lf 110511187435657) (lf 96218878664843) (lf 114363102478534) (lf 3449251)) (node (lf 82209907429036952849072136) (lf 7084346957107568115856) (lf 16443416725) (lf 3539279)) (node (lf 118208171532423) (lf 101717107875993) (lf 14832738461) (lf 1179664)) (node (lf 35736342749209) (lf 12027664488512367419398) (lf 1639371844329504812) (lf 126458870415456))) (node (node (lf 11476885643) (lf 12684992653) (lf 62127843385361) (lf 3260709)) (node (lf 3422773267) (lf 7852236853) (lf 1777753) (lf 3539297)) (node (lf 101715094446217) (lf 1414164371881738282) (lf 15101296856) (lf 123155772080156)) (node (lf 1417385) (lf 7047028807) (lf 132506990543024) (lf 1417385))) (node (node (lf 43431850270727) (lf 96768768688294) (lf 123709085524113) (lf 3424567)) (node (lf 99516339658901) (lf 11437260579666835947542) (lf 123709622509721) (lf 3539313)) (node (lf 10671579283) (lf 4362592303) (lf 15503769766) (lf 105564793733166)) (node (lf 127005338443943) (lf 5302214667) (lf 66528306077785) (lf 127005338443943)))) (node (node (node (lf 10134610055) (lf 12416589993) (lf 15906611405) (lf 8658034753)) (node (lf 113811198697611) (lf 106114751783081) (lf 6241853525) (lf 3178821)) (node (lf 100615582834835) (lf 66524816023605) (lf 14161633435) (lf 83572547584016)) (node (lf 86441664369572614550765582) (lf 12953551024) (lf 1080992019110232232) (lf 1572928))) (node (node (lf 1138699) (lf 1417261) (lf 113813011087502) (lf 3383707)) (node (lf 97316510998665) (lf 3691421747) (lf 12617996333166656897046) (lf 3342675)) (node (lf 7895918115861830975622) (lf 136902151184565) (lf 6510338127) (lf 105563317338136)) (node (lf 53330676293663) (lf 113812943986823) (lf 1974385) (lf 131956831289446))) (node (node (lf 86321394720907) (lf 26941189349415) (lf 132505178595533) (lf 3211559)) (node (lf 12013707411) (lf 16443154611) (lf 66526963769431) (lf 3211625)) (node (lf 7969822186296669536392) (lf 1548349) (lf 843875) (lf 1277980)) (node (lf 1368103) (lf 14564270279) (lf 203417436569682) (lf 1368103))) (node (node (lf 25840603750411) (lf 1450033) (lf 8855378520966094717072) (lf 3178809)) (node (lf 954862087250813074) (lf 101717107957911) (lf 136904298930389) (lf 3277173)) (node (lf 103914386186389) (lf 516127) (lf 62129454243881) (lf 136351119769646)) (node (lf 127005875364007) (lf 13893197963) (lf 13872528070710125199416) (lf 127005875364007))))))
set_option maxRecDepth 65536 in
private def prog0 : Prog := (q (q (q (q (q (q (q (q (q (q (w 0x1f2e14482930eed 0x1f2c39282870e51 0x1f2e1f283aa8e4b 0x1f3621f83dd0875) (w 0x1b623e7c07904d1 0x1c4c32346d98e26 0x1c2433346478d2a 0x1eea3e9c6db0fa3)) (q (w 0x1d1a3eac7b70af6 0x1c4c34a47d789d6 0x264230843a8fb3 0x1a6e31e869a8fb7) (w 0x1f5e3e087d70f6d 0x193c1ca863b0d31 0x1c1e38487068fbb 0x13ec1d546978d2e))) (q (q (w 0x198e38986628fbf 0x1f860df85410aa1 0x18623f1c57b0bf9 0x1c1231fc63f0e22) (w 0x1c4c38847e58e26 0x1fa630c86d10fcf 0x1b6438247eb8aa2 0x1dbc22c87228fdb)) (q (w 0x1b7631c86dc8fdf 0x1f9c38247f18ad6 0x19ca3f9c6190fcf 0xc3c18447e58fca) (w 0x1fde10e85a28feb 0x10f43fcc4110f95 0x1ff638986ee8ff7 0x119c1d547ff8e22)))) (q (q (q (w 0x18f4328446188c2 0x20060f4826688cf 0x1862401c2870729 0x18f438e48058e36) (w 0x1932328c6510c32 0x1d6a403c6690de6 0xeb421e480986ca 0x203609181a89017)) (q (w 0x10fa407c12b09a5 0x8cc13447fb8ff6 0x1cba409c7611023 0x172a40ac1bf0376) (w 0xe542a885fb8bf6 0x205e34a86d10dde 0x6aa40cc46b0879 0xc5c17a481b8272))) (q (q (w 0xf842b685a0903b 0x176420d85d4903f 0xf741f284d29043 0x2096403819c9047) (w 0x1fe2413c58d0ba9 0x7fc2b84829894a 0x1e0c3cc858d1057 0x20b63ce879b0eee)) (q (w 0x156a417c4fd0c1d 0x49c0d2483188d2 0x20d609381a89067 0x2241bc0a7034d) (w 0x20ee3ba88398136 0x56241ec8390f01 0xdcc1c9483f866e 0x210e36a86d29083))))) (q (q (q (q (w 0x1bcc35946998d32 0x211615883a08d67 0x1ad2423c4750ab5 0x212633586b58daa) (w 0x1a1a31bc6370ced 0x2136324884b8e1e 0xe741d0825106e1 0xe8c31986a6909f)) (q (w 0x118c1d548518cb6 0x21561e2843690a7 0x186242bc53110a5 0x13c43ef47178e2e) (w 0x21660ff82768fbf 0x2242dc6390cd1 0xc3c17c485d813a 0x218622e83aa90bf))) (q (q (w 0x218e3b985450f69 0x21963b385450f41 0x21942a385430ed1 0x219e0bc800890cb) (w 0x1c4c339486982ee 0x21ae31d867a8ce7 0x1b0a436c64f05f2 0x21be32586c38e12)) (q (w 0x1c4c36048718982 0x21ce31b864a8d83 0x21d61b9837f0ec9 0x186433486f30e31) (w 0x56243bc26b0cd3 0x19b243cc333024a 0x1b0c358466d8c7a 0x21f611b827890f7)))) (q (q (q (w 0xc3243fc299073d 0xb1417d488183fe 0x1e1c26f878e9107 0x1b0436848858f12) (w 0x18ee31d864e8d83 0x1eea443c4fd0c15 0x22263c48797062e 0x1952441c37b1105)) (q (w 0x1a060ea86810e1a 0xeaa445c0a70355 0x2740d3488d8a5e 0x224614c81dc911f) (w 0xe8a449c0a704f1 0x18cc32d48958d3e 0x1be42f1463383aa 0x26c0d346358c6a))) (q (q (w 0x225e08e81a48cb7 0x1b42448c29f1121 0x134244cc26b0cc6 0x26c0d5489b8926) (w 0x227e153839a913b 0xbec1ac884b0ce9 0x228e16283589143 0x4bc452c1770349)) (q (w 0x22a60bb8008914f 0x1c4e36887130d5d 0x10f2455c58d0f8d 0x11a43e348ad878a) (w 0x1e0415387c6915f 0x22ce359864c9163 0x13042b486dd0d89 0x19de3e88676916b)))))) (q (q (q (q (q (w 0x7723e8c30f0c15 0x182c30782e90446 0xab41cf48b784a2 0xe8428488b69173) (w 0x40245bc333073a 0x22ee17384b5030a 0x10f421b80550151 0x10dc20983aa917b)) (q (w 0xb6c18348bf8ab2 0x21c6438819e9183 0x155c461c0db1175 0x1d82462c16302c2) (w 0x22423b0c37d06fe 0x402460c1ff1182 0x12c417380dd02fe 0x49443c88c5034a))) (q (q (w 0x9f243cc333073a 0xf4402d88c583fe 0x231e04f843d0876 0x1c42464c3650ebd) (w 0x1c4630c83930fb2 0x9da3ecc3650eb1 0x11a414e85d7049e 0x23362bd85689197)) (q (w 0x1f761bc87dd033d 0x402340c681064d 0x60606e84b50302 0x62216ec2dd0201) (w 0x201c0cf48cf8a6e 0x1342468c38504d6 0xf9c2d044918922 0xb2a469c5d70baa)))) (q (q (q (w 0x59c3ac48d585be 0x1b5438d48d78eda 0x67a327c64f0e37 0xfac2ec48d98ca2) (w 0x104424248db87ca 0x237621e843f07ca 0x172c31cc6390de1 0xe9c1d484848de3)) (q (w 0x75c0ed834a91bf 0x238e142839491c3 0x23961d68487099d 0x133a37dc7090df5) (w 0x14c06248e789ae 0x16c42ea48e9809e 0x175420d85bc91d7 0x23be11388ed8bb2))) (q (q (w 0x2215bc21f056d 0x123c1d548f18146 0x1be4387867491e7 0x23de11383f091eb) (w 0x180a47cc2e106e1 0x4c400448fb8e0a 0x10f247fc13711fb 0x1c2c31349018882)) (q (w 0x75400086531207 0x241e38786f8920b 0xea484c23304d9 0x189c000490b87da) (w 0xf741e846278c52 0x24360b881a68c53 0x10ea487c0270879 0xffc314c43f0c52))))) (q (q (q (q (w 0x244e2af85ae9223 0x199248ac24b0479 0x1a1e34386658e1e 0x1d2a48bc2c505ed) (w 0xe6a48cc315062e 0x76448dc2b106e2 0x8cc3bf491d83ae 0x1eac29f87bc8eff)) (q (w 0x24861fd843e923f 0x1a3a491c4650755 0x7a42b5463d8c7a 0x249605181a88d1f) (w 0x249e22c82890b95 0x1aba494c57b0c05 0xc5c3b246af8ffa 0x24ae1f786108ffb))) (q (q (w 0x24b602b8053034d 0x194a497c2a70edd 0x1aee0ea86bb0e16 0x1b9a332c6650df1) (w 0x94413c46e78de6 0x86413c46f9849a 0x1b9638786e49263 0x157c2b5470f8cea)) (q (w 0x24d625484949267 0xd5a49bc4650879 0x27447849398c7a 0x215e297885691e3) (w 0x155249dc5570ab6 0x28c406493d88d2 0x17642bc8602901b 0x25061f680ce927f)))) (q (q (q (w 0x1df63be82850e65 0x1df24a1c25d050e 0x184c494477d8e4a 0x251618d879c9253) (w 0xeaa4a3c12f0349 0x13b41d5494987f6 0x252e26a84d10776 0xf3a4a6c3ff0011)) (q (w 0x253e26a84d107be 0x4e44a8c8690349 0x255629081aa92a7 0x10fa36dc7090db5) (w 0xeec1d54957878a 0x256e29883aa92b3 0x13524aec5310ab1 0xeaa4afc0250052))) (q (q (w 0x29c21d4961895a 0x25962af87f092c7 0x6aa4b3c3bb086d 0x21a40d5496982ee) (w 0x25b60ed82ba92d7 0x1682414c82909a5 0x25be2e985d70446 0x25c627684f30755)) (q (w 0xeaa4b9c3c709a9 0xaf418649758a0a 0x25e6298897092ef 0x181c30782e50be5) (w 0x25f6297895a92f7 0x1e624bfc179034d 0x25c42ab49818abe 0x182c113859e9307))))))) (q (q (q (q (q (q (w 0x88c30749858c0e 0x21862318860930f 0x10da4c4c0a7087d 0x86c103498b88d2) (w 0xe824c6c30d0612 0xb841cf498f84fe 0xf406349918742 0x264e04480cb055e)) (q (w 0xe8c00089030d3d 0x240e16d839c8d3f 0xafe15f82c31209 0x18e031836d030d) (w 0xb0e26884a70aad 0x69a4cac4750755 0x10642ab49978112 0x3840d449998ab6))) (q (q (w 0x7524cec1a71337 0x9441ce485190a2 0xf942ab499f8742 0x129424a49a18ab2) (w 0x1cb42a1872a9347 0x1de42a1877a934b 0x1ec42a187a68ef3 0x269e312879e8ef7)) (q (w 0x15424d4c3df0799 0x1b5437a49ab88b2 0x203e3ef880e8deb 0x26b630382270c15) (w 0x26be2a2810b0335 0xc224d8c32b1121 0x11c42ac49b38592 0x18643f38600936b)))) (q (q (q (w 0x26de3f4854c8fcf 0x26e61f383dd0ae9 0x59c4d7884d06b5 0x26f627a84d09377) (w 0x21ce17b8873033d 0xf24dfc41f0b79 0x176200ec01d07c6 0x1b042a849c18b1a)) (q (w 0x14041d546c18982 0x15e42ec49c38a0e 0xe54301827f138b 0x13fc4ba49c7864a) (w 0x2656237899492eb 0x17642e98255137d 0x2411b81dc9393 0xeaa4e5c20103ee))) (q (q (w 0x273646d85d50b72 0xdfc4e7c1670335 0x1c7c0d7873893a3 0x32c00c803c93a7) (w 0xf1426a49d5819e 0x24c6498827c93af 0x276621e80211179 0x276e02c80510875)) (q (w 0x193e30c864f0339 0x1b4a112c2250075 0x21ac36346d38dea 0x21ae22485c48deb) (w 0xe824eec4450aa1 0x86410349df855e 0x186438d86c693c3 0x1c5430c471b8982))))) (q (q (q (q (w 0x1a9e35383a28e2b 0x1b1a4f1c03102b1 0xe0c38d46c78daa 0x18f438e471b8232) (w 0x279e30c835d13cb 0x1c7433ec69d0cf9 0xc6c34ec61905ee 0x9c26849e9821a)) (q (w 0x8c21b49eb899a 0xc3c1d049ed8876 0x27c633e82fa93df 0x27ae4f583cf0999) (w 0x27ce21b89ed07a1 0x1f8a4fac4f50aa9 0x9410347e38fe6 0x66a3f9c3070612))) (q (q (w 0x1ffc30c49f78232 0x27e62bd85648fff 0x15c24fdc0e50611 0x27fe2ca89fd83f6) (w 0xf32351c6a30745 0x28062b785710052 0x15da501c3c90aed 0x181a3fbc56f0fee)) (q (w 0x8421e4a058b1a 0x282610e859e940f 0x175a352c6a50745 0x8442c54a0b88e6) (w 0x1862108c5650ad6 0x46417b49e593ca 0x27964f28358941b 0x283e2ac84ad0ab5)))) (q (q (q (w 0x174a508c3c50999 0x1440d44a138b1a 0x1ec0ce4a15834a 0x28661d6842c942f) (w 0x182a50dc3150729 0x37c16e4a1d866a 0x1df61c3877c85bb 0x20723f0c6250fc1)) (q (w 0x18844d5481d86ea 0x27de1c189f69357 0x155a460c3971181 0x1d844094a1f8a72) (w 0x22861bd88a09027 0x1b02439c38310e5 0xdfc4dd46c18a7a 0x205e30f88169377))) (q (q (w 0x2317c62f0001 0x18ac00046318c62 0x631680008c57 0x752316c65303a9) (w 0x195c0ea46538caa 0x75632c81d48cab 0x18621d1c6a10745 0x1c6430c46578e3a)) (q (w 0x190e38486428c33 0x1912320c6f30c81 0x1c2c32e46458daa 0x18ae386862a8cb3) (w 0xe8a329c70d0ca5 0x1c0c35143a38e1a 0x637680008cbb 0x18ba32ac6ed0ca9)))))) (q (q (q (q (q (w 0x1b3c352462f8d9e 0x1a1634986848d43 0x207a318c6930c61 0x15144fb4693843a) (w 0x1a9600188c68d47 0x1c6a367c1ad1375 0x16842ec46d58a8a 0x1bb62de825503ae)) (q (w 0xd941c846f392de 0x16042c188508e07 0x14072898c8b03 0x1c2e31f86948e13) (w 0x672386c3fb13e5 0x9542de47199166 0x18c238dc5d30bb2 0x67c08b871d8222))) (q (q (w 0xecc1d7869e903f 0x69c02581889167 0xdb41cf48c782de 0x27de38583949377) (w 0x63406d82e701fd 0x26d206dc1a50312 0x1a544204a218a76 0xe5434b86029447)) (q (w 0x113438c842a944b 0x1fd238cc1b500f6 0x86418347f5857a 0x28a61fd843a944f) (w 0x28ae402863b0335 0x10b2516c35f073d 0xe7203bc077076a 0x1c2c1c843b5861e)))) (q (q (q (w 0x28be13f89ee8e17 0x28c609a812f0011 0x22519c10309a5 0x179c2ef4a358042) (w 0x1b8635086e0946f 0x1b7e32986df0b0d 0x27aa51cc08f0351 0x1c44054a3b891e)) (q (w 0x194450b480b8982 0x28fe09a81a8947b 0x17e41d0827f0b95 0x94415c45f9861e) (w 0x180a520c3a1073a 0x17f437787050bf2 0xd7c1ce45f98e0a 0x6a40bc80ac9487))) (q (q (w 0x2362522c301034a 0x16345004a478216 0x292e27f85569493 0x1c22526c3350c1d) (w 0x37407f470981d6 0xae2527c191031a 0xe741d082510442 0x1352528c8790666)) (q (w 0x163c2b74a538046 0xad41cf4a558782 0x29661e0856e94af 0x296e1f083dd0ba5) (w 0x29762eb83e70ba9 0x134a52fc2b50bb1 0x101c2144a61825a 0x3c3184a638816))))) (q (q (q (q (w 0x29962168429008a 0x14b2533c4150801 0x77232ec65d0d96 0xad41d046cb86d6) (w 0x105e20b80c694d3 0x1594535c3ad09a5 0x103c20385a894db 0x29c631986e294df)) (q (w 0x15c2539c0350455 0xe5253ac57707c2 0x39c1844a778d2a 0x29ee4ca855894f3) (w 0x176a53ec3eb0e35 0x230c0b14a7f8b62 0x155a461c39d02c2 0x29fa540ca7b09da))) (q (q (w 0x163c38d4a7f8af2 0x121c2f14a83874a 0x14dc29a83aa950b 0x2a1e1f0897a8a6f) (w 0x178a544c7e90a9d 0xcd41cd4a8b858e 0x2a3e03881a6951b 0x15c42b780290409)) (q (w 0xc2c16c82ca9523 0x4d41018a93861a 0xf0427c84d2952b 0x2a661878394952f) (w 0x6ac26980711431 0x122c08884c29433 0x2a6e2cc83aa8223 0x2a7627c84ef0755)))) (q (q (q (w 0x296254fc5930add 0xf7c5004a598b26 0x140c1d54aa18ade 0xd1c1d04aa38a16) (w 0x2a9e259897a954b 0x1f2a554c58d140a 0x25ea3e5c4ad0832 0x25ea555c3a70b32)) (q (w 0xd1c1ce4aad8b26 0x86c1808204955f 0x15ce2698573004a 0x183a558c62f0cc1) (w 0xf9c4bd45738ae6 0x2ad62ad8ab3874e 0x2ade38b86fb0bbd 0x17ca55cc5790add))) (q (q (w 0xce43074abb85d2 0xd601a8160957b 0x2afe2cf81d90be5 0x66a560c4410bad) (w 0xcec3054ac38212 0x2b1e03480c4958b 0xe72564c3c50add 0xf7c4f94acb9576)) (q (w 0x17bc3054acd886e 0xa543298670959f 0x166c2c68206852b 0x2b462f386108ce3) (w 0x1aa2569c0530875 0xa4431943a38746 0x7942b34ad5851a 0x4640cf41e58b06)))))))) (q (q (q (q (q (q (q (w 0x2b66010820495af 0x258256dc3350739 0x10542e944138826 0x248e22f892295bb) (w 0xeac23285990e35 0x259e232896695bf 0xe7a376c4150dd9 0x2b7438d4ae184b2)) (q (w 0x1bb6376896e95bb 0x1c6a571c4df0aa1 0xeb41fd85650af2 0x1492572c43d0876) (w 0xea573c4d5086a 0x8d42d74ae98176 0x2bb61018a0295d7 0x38607480e113ad))) (q (q (w 0x2bbe2b783eb0fed 0xd262ca83490c1d 0x1faa54fc3bd153d 0x8641024af18882) (w 0x180c2e1839495e7 0x210c38386950aa2 0x170e40287170c7e 0x11644d586d30b95)) (q (w 0x2bd62bd85ca8da7 0xf7c57bc519086d 0x2bee24a852495f3 0xc1a57bc3bd15ed) (w 0x12cc1d54afd857a 0x2c0631e835a95ff 0x2c0e1d5841f0ba5 0x15ba450c2c51141)))) (q (q (q (w 0x25744ba4b058b1a 0x2c1e22e897492bb 0x2aea584c3450c1d 0x2244bf4abb8966) (w 0x2c3625785f29617 0xba43044b0f8c12 0x2c4e09281a89623 0x2258ac0970351)) (q (w 0x134a58bc02501ca 0x5b40044b19878e 0x2c7627b84d29637 0x1cf258fc3250f1d) (w 0x15c0044b21824e 0x22142758b209647 0x9ea590c5490f1e 0x147c21f4b25854a))) (q (q (w 0x134c25287fa8a3f 0x2c6a593c973078e 0x5ac3184b2982de 0xa0c3164b2b82d2) (w 0x14e41d54b2d8502 0xc741c84b2f8a76 0xa0c0ea4b3186c2 0xd945114b338502)) (q (w 0x9cc5794a238c7e 0x24413d4af38042 0x2cde1548278966b 0x2ce60bb811d0355) (w 0x9f259dc09f087d 0x256a59ec9310412 0x245413e495b895a 0x42c4384b3f84f6))))) (q (q (q (q (w 0x2d06154827a90e3 0x10f25a1c1f70ae1 0x26842874b45814e 0x2d262358558968f) (w 0xabc5a5c3430741 0x1b2e1b686ca969b 0xdac5a7c33d0739 0x26ee15589ba96a3)) (q (w 0x28925a9c36b0739 0x15a2512c2870af6 0x8223f6c6030fda 0x7dc13b4b55843a) (w 0x62c12b806c96af 0xd0c0ee4b598312 0xeaa5aec33d16b7 0x13f43a24b5f877a))) (q (q (w 0x9f25b0c3151112 0x7243a74b6383be 0xf1c049843896cb 0x2a9e553860696cf) (w 0x261207ac0f516b1 0x2255fc97b157e 0xbe25b4c09f014a 0x179c18785df11ea)) (q (w 0x15da2efc6070c1e 0x15043de48f5878a 0xa744694b6b8ee6 0x174413c4b6d83ae) (w 0x2dc6336826896df 0x245b9c1311149 0x2dde098896896eb 0x2cfa5bcc0e30011)))) (q (q (q (w 0x148c4c44b7b804a 0x2cfa5becb3f0052 0x10f25bfc27d00ae 0x25cc4c488299052) (w 0x4dc4334b81878e 0x2ddc5c1c1a9034e 0x2e16249894e96ef 0x1492121c2431209)) (q (w 0x7f459f4b878802 0x2e2e0ff830a9713 0x2df60bb8b7d0011 0x2e0605381371701) (w 0x15bc2bb821d0409 0x2e3616282f4840b 0x6a2343c68706b5 0x71c4204b8f826e))) (q (q (w 0x2d843c44b9186ca 0x25cc25284d296c3 0x21a40d34973878e 0xf261e48b938866) (w 0x15da51fc0a3147d 0xcac16543cb8796 0x6925cac30d0616 0x14f43da4b978262)) (q (w 0xf141024b998f7a 0x2e645b988f09737 0x2dcc5c1891f16d6 0xc22478cb6b1732) (w 0x81c0ec821b0596 0x78c482491f9526 0xe8c1db41e383d6 0xe8e20c848483d7)))))) (q (q (q (q (q (w 0x286a5b5c66d04cd 0x20a44eb4a1b850e 0x134a414c3c512ae 0x2a4a5c1c3eb07c2) (w 0x29aa5ccc91f0042 0x8c2bb4a6b89ae 0x1c0a04b9d8042 0x77c57e4b9f8006)) (q (w 0x19b431e826706ae 0xc1c09a8b7895fb 0x7a43db4ba18616 0x24de1df89369747) (w 0x119438d83e10879 0x2e962c685708e37 0x27125d3c46507a1 0x14e443049c58882))) (q (q (w 0x156a5d4c5570ab6 0x2c1c2ac4bab90c2 0x2ebe4788557175b 0xf424bbc1df12ed) (w 0xb6c1654bb187c2 0x2ed61ef83d09767 0x174a5dbc16f034d 0x21c39145d38b32)) (q (w 0x1e43954bb980fa 0x10b25dccbb90ece 0x11342e54bbb8762 0x2efe04388d8977b) (w 0x12fa5d1cba30f11 0x6f43944bc18232 0x1d525e1c7970eca 0x1d6a5e2c76702ce)))) (q (q (q (w 0x1d5a5e3c76f02ce 0x188c3e34bc982ce 0x21ae310886a9797 0x1d9249cc9390cad) (w 0x20ea5e6c793010e 0x6940d3812306f6 0x2840d44bcf84ba 0x219c5e9c12317a3)) (q (w 0xdec3b14bd5979e 0x2f660bb889697af 0xccc1bd837d0ee9 0x9dc0288a3497b7) (w 0x225c5eb4a3584f2 0xdfc5eb8bcf06fe 0xdfc5ea8bd6979f 0x2f3c0bb833317b6))) (q (q (w 0xccc1bf8bd717b6 0x2f561bf8bd6979f 0x1dda5edc0a10011 0xdec3c14bdd86fa) (w 0x2f8624984ce97bf 0x3a45edc09b17b5 0xf32074c1a50352 0x39c4a34be394ea)) (q (w 0xec43ca4be5861a 0x5dc5ed4be78f32 0x87c10d827697d3 0x2f8e5f1857697d7) (w 0x6aa5e7cbcf0f3d 0x86c13a4bed8142 0xdcc5e74bef843e 0x112c22c87a6979f))))) (q (q (q (q (w 0x2fce0fe8a9297e3 0x2fd63ae84eb0e71 0x16825eec37317b9 0x26542ec4bf79706) (w 0x2fee44d800897f3 0x75c10f823d16ad 0x7fc18682d9069a 0x2ffe07582ca97fb)) (q (w 0x2a52600c49313ad 0xb641864a95800a 0x2f3c5ee834d03fa 0x2f74050827a869b) (w 0x300e198821f0436 0x300c1a680051729 0x257a5cac13912a6 0x4e45ca802112aa))) (q (q (w 0x2fcc5ee495592a6 0x254c0028955066a 0xdcc5ef49558272 0x2845b9883a972b) (w 0x25541be877516ee 0x86c104483b86f6 0x9e413b80a116ef 0x2e5e0b68b9697bf)) (q (w 0x14ec2ac841d0321 0x2f6c28b81a69807 0xf7441184cd0262 0x2fbc02b823c9047) (w 0x4dc5f64bef834e 0x2240478008980b 0x17ac2c087c2980f 0x30262af878a8b03)))) (q (q (q (w 0xe82605c271073d 0x24413a4c0d868a 0x11c423b83aa981f 0x7c012827a9823) (w 0x182c1f58a089827 0x28243074c158c12 0x30542f984af074e 0x12041d28482982f)) (q (w 0x120e1d4847c8903 0x8f260cc4490a9d 0x2fac60dc27b00a6 0x2fae10f821b03ae) (w 0x2a0a2e3c57b0b8d 0x155260ec3a7132a 0x11e41d54c1f932a 0x89c1f585a29843))) (q (q (w 0x8cc2d54c238c0a 0x2126424826a984b 0xb6017802d10a1 0xbe23580990875) (w 0x135c26f860f0ee1 0x1ef430e87c890a3 0x269e4d387bc984f 0x27da614c335060d)) (q (w 0x30ae0e88625062a 0x1fc62af87f10c31 0x1cf2616cbcf02b9 0x11fa617c78f09c6) (w 0x1be42c680a7012a 0xa641cf824d17be 0x181c305833f03ba 0x2ad41d584b3135a))))))) (q (q (q (q (q (q (w 0x2ad64cc855b0aae 0x88c618c25103b9 0x183c1ce83a105d2 0x13843c3883b0c16) (w 0x2f5426b8ab50f12 0x30ce1748370956b 0x1dd41b98ab50f05 0x168a55ac37b06fa)) (q (w 0x208c5ea4c3587ce 0x2cf40988b229047 0x29c4a58a11034e 0xeac23f84a71702) (w 0xe8415382a51046 0x20ec4cc855b0aae 0x30bc27587870f12 0x1cf45ea8ab50f1e))) (q (q (w 0xdcc26b87830eea 0xe82411c37b06fa 0x25540d4830b04e6 0xc0413a494b8272) (w 0x28c40d442758742 0x155c4cc888c92ab 0x8dc13a4ab589ae 0x2e0628a84cc84eb)) (q (w 0x2f563b884e30ed2 0x30be26b83a1066a 0x774195860f17a9 0x135c39d8c2f0532) (w 0x146c13981a697ab 0xcac1ce82db060e 0xe8412881dd185f 0x7f40154c37873a)))) (q (q (q (w 0x9d261cc0a1026a 0x26c0ee81a90532 0x30e4453800904eb 0xfa45ea8c370656) (w 0x155c55a83e707ba 0x208c1bf84d70ab6 0xe841748c30956b 0x2f5619a860b073a)) (q (w 0x30de26f84e30e89 0x30dc3a584e10f75 0x1dc44a587b2986f 0x1eb427587429873) (w 0x1dac275873a9877 0x30dc61c8c3b1296 0xdfc26b8ab517aa 0xcc41d0494b9046))) (q (q (w 0x252c5eac29f156b 0x2f6c4bf494b9046 0x4bc5f24c398012 0x6a409a8c3897cb) (w 0x69261ecbe517b6 0x2fa618081a917d2 0xf9c57f4c3d987a 0x2bfe2ad89990aae)) (q (w 0x3a609c80e909a1 0x2bfe3058aff0c1d 0x138c270879d0f2e 0x1cfc61e80e90f2a) (w 0xdcc26b894b10ea 0xb7c5ff40e99046 0xf9c5b7859e9047 0xe9c1d4847e9297))))) (q (q (q (q (w 0x30dc61d87b296df 0x1d0427087a097ff 0x30de16f83068f43 0x30ee18480e711a9) (w 0x1b6461ec55f0acd 0x14c41fe85248db3 0x13341f089ea987f 0x310e12c81dc9883)) (q (w 0xb2a622c05304ed 0x311e185830701c6 0x3a61be80e90f01 0x944173822103b9) (w 0x30b40b0839d0742 0x135c5ee8775024a 0x37c41c4775979e 0xc240fe8c2d0352))) (q (q (w 0x135c5ca81250616 0x24ac01d40df979e 0xba461681631642 0x135c3c481dd05ce) (w 0xe9c0804839979e 0xb9c01d80dd02fe 0x4946168161034a 0xa641528bd31072)) (q (w 0x37c1ce83a1053e 0xdec1be84d70eea 0xea06fc0e9179e 0xa7c152877587d2) (w 0x2f6a41cc3a11186 0x6a461681a501ba 0x155a06ecb95024a 0x2f4c06e855b1072)))) (q (q (q (w 0xfa42ad40dd979e 0x37c06e87809073 0x376074837d09ae 0x58c09488390075) (w 0xa940ee82e7185a 0xe741d0829f0532 0x29343b840df979e 0xec3b483ef09be)) (q (w 0x30b40b18129025a 0xa6415281dd05ce 0x2f3c1ce83a1053e 0x3a426b80df0ed6) (w 0xdcc1bf876517ae 0x1da206ec0dd0ec2 0x311413d40df825a 0xe944e1884681d3))) (q (q (w 0x11a423d8bb89073 0xd1419f81dc9257 0x88c10e827a972b 0x2ec44a5843c97af) (w 0x1c6e1d2871a9297 0x2b0a616c59b11d9 0x74c3b54ac3835a 0x77240ac8150e46)) (q (w 0x31261588c45855a 0x772625c1670ea1 0x2182626c2ab055e 0x156a627c55909da) (w 0x304415c4c5192e2 0x48c0044c53932a 0x20545e14c55823a 0x119623285d2902b)))))) (q (q (q (q (q (w 0x28e22e9c5451781 0x151c50b4bc18246 0x4462a28110942f 0x2b5a598c3731661) (w 0xe1c5b04ad78a8a 0x2f0e3108c1896c3 0x30b250dc3751435 0x186c3f14c1983ae)) (q (w 0x264e00189928fc7 0x21c2386c3a50e19 0xdd461548718a8a 0x16062f485809857) (w 0x289240fc545103d 0x186c2fc4a2586ee 0x2bf61be8afc8bf3 0x2c24e3c61f138d))) (q (q (w 0x2b5a057c0af0006 0x14fc5e140b18706 0x286e3118a1a95af 0x289238cc5470e31) (w 0x24c44a54a258c46 0x112c03e842c9297 0x1d7a5e1c53d0762 0x294a616c7bd0366)) (q (w 0x2fac0ee4a53803e 0x316630285d498af 0x9e21bdc37b0f21 0x15b45aa4c5b849a) (w 0x310c2eb4c5d8052 0xe841cf89910662 0x1cda621c44106f6 0x8f262fc7ab0896)))) (q (q (q (w 0x9e402d8c61849e 0x3182631c0a712c6 0x1c12630c27701d2 0xcac1cd46d98db2) (w 0x319e19581dc98cb 0x25d450e4c698662 0x31b61d285bc98d7 0x93c11e804f0195)) (q (w 0x69a637c09504f2 0x26c13c8c7180ae 0x1684197830898e7 0x16f40ee83a50592) (w 0x31de4ba855a98eb 0x2f740fa81ff0b42 0xfac2ad4c7986f6 0x4bc63a85b918f2))) (q (q (w 0x112c3cb8c730012 0x7d40fe8c6f0e52 0x318c630879303fe 0x11041bd85d90bae) (w 0x310c1b98bdd10ea 0x318e1d885689887 0x25a2637c12f1365 0x25a61bd8875025e)) (q (w 0x77c2bc8c610ba9 0x1b6c2af856b0aca 0x310c038842d0d62 0x25a405387930762) (w 0x185c1b98bdd10ea 0x2f8a621c3730f32 0x25a40538c4303fe 0x21d40028bdd0972))))) (q (q (q (q (w 0x29c4a7496986f6 0x3ac07381ff0356 0x1e5441d83091742 0x14003812f12d2) (w 0x2f7443a837b06e6 0x310e0d5887492d3 0x1b742b4857911d9 0x310c08184c10d8a)) (q (w 0x77c06e86170762 0x1e5411b81ff0f32 0x7f400480571036 0x2f6c1bd827904f6) (w 0xdcc43a8bdd12d2 0x258c5d389889887 0x2e9c6218792974f 0x2402b805b1036))) (q (q (w 0x9ec13c81ff03fa 0x21d45ee896917b6 0x253a4b4c37b06e6 0x20ec184800901d6) (w 0x180c2bc85d4974f 0xe7c1b68c689887 0xdf43c04c738742 0xb2c002820698eb)) (q (w 0x31ee16d8c79988e 0xe8263ec99112d1 0x7fc2d08c7f866a 0x96413b85d514ba) (w 0x31f40ee837b049a 0xec43e14a5d92d2 0x29741cf4c7d8f56 0x25a41bd8ab512d2)))) (q (q (q (w 0x9341cf496998ea 0x2db2640c27714bb 0x2db612c824d10b2 0x320e0ff81f511a5) (w 0x1400f8bb30609 0x306e60d8276990b 0x251a636cc6d0b41 0x7fc60a4c8782da)) (q (w 0x1ac436d89329913 0x1e643ca83b1085a 0xc240ef81ff1076 0x4bc0388617061a) (w 0x1ca4226837b17b6 0x21d40538793012a 0xdea358c37317ba 0x1e6c35880e7128e))) (q (q (w 0xdcc5ee8bdb12d2 0x30ec0d546b190ea 0x7f44b588749267 0x1b124b5cbdd06f6) (w 0x25ac08184c112ca 0x77c06e86170762 0x1ac413d81ff0f32 0x25961b98bdd06f6)) (q (w 0x4e440d8057174d 0xdcc21289650f2a 0x7f40ff827910ea 0x2f741bd86b104f6) (w 0x2402d862892cb 0x1e4c4b5812f0272 0x9e443a837312ca 0x1ac413d81fd03fe))))))))) (q (q (q (q (q (q (q (q (w 0x31fc358cbdd06f6 0x38c5d9496586f6 0x311a4b5c30b060e 0x7143a94ba783b2) (w 0x322e02b8a349877 0x168a45ac6171169 0x1ac22d1c57114ea 0xcac0ee827714ba)) (q (w 0x3236358837b0662 0xc1c62382db0731 0x3236358837b191a 0x15ec30181df0db1) (w 0x7fc3b689690ede 0x37430a837b191a 0x27bc1bf89650ee2 0x31bc0ee46d98d62))) (q (q (w 0x1f0c2bd87c892cb 0x4bc53c894692d3 0x323e04d8bb693df 0x32345f483a10d61) (w 0x1fb2358c6d906f6 0x11fc2aa46d98c2a 0x1fb61d383a9094e 0x6925c2c1331709)) (q (w 0x1ac43c04be9824a 0x7ec62346b186fa 0x32460ef8c3c991b 0x1622649c65f03dd) (w 0x8646234a7194e2 0x325e15c81d9192b 0x182264cc04d1325 0x2d4c0ee4c9b8b1a)))) (q (q (q (w 0x24da634cc69193b 0x7f400449378146 0x32861ff8c9f9742 0x21d43c9837b18de) (w 0x31d4150829b03ba 0x9f2651c3730d62 0x276c02d888b0602 0x4d41a64ca592c6)) (q (w 0x1b621a6c87506f6 0x2ff40ef87990af6 0xd34004812f061a 0x21d463a837b01ba) (w 0xdcc3ce8bcf061e 0xdec19782d9194a 0xa8414d81dd012a 0x31d45a283ad0d62))) (q (q (w 0x1e4c4b18ca310ea 0x31d41b988750e52 0xdec4b28ca0869b 0x1c8c395829f0532) (w 0xdfc63a86b1054a 0x1b6465289548db3 0x1c8c39580a712c6 0x1164224834d054a)) (q (w 0x31d4358837b06fe 0x9cc5f2434d8882 0x327a36cc95517b6 0x1b641bd495592ca) (w 0x156a36ccc750d62 0xa84063803d07da 0x258c3c9844d0e52 0x6a402c804d024a))))) (q (q (q (q (w 0x26c0018441034e 0x1ac41bd83730f2e 0x9d21f6cc75069a 0x11041bd8559185e) (w 0x31d436c83ed053e 0x29343ea42758d62 0x1edc0ef83df116a 0x40c3d686a51296)) (q (w 0x222c40d88c504fa 0x258c4ed83ad00b6 0x1cbc22687a3168a 0x26c1f682a504ea) (w 0xdec06e86d90006 0xd342208c750d62 0x1cbc22687a284eb 0xfb61958304869b))) (q (q (w 0x1dca3d6c0950351 0xc1a13ac37f04ea 0xb7c18448b58592 0x1b2c1ce494b8c12) (w 0x2f3e1bf877292c7 0x168a5fec01f167d 0x4d45494c2f83fe 0x328e1b9879e9943)) (q (w 0x31d4358837b1362 0x222c0978a78994b 0xaea53ccc9f1462 0x25fc53c4ca793fe) (w 0x245253cc793014e 0x31d45e7827118e2 0x16942b54c718d62 0x1acc36e85c90852)))) (q (q (q (w 0x40c26086c50c72 0x5e413e81ab03be 0x37430b86150136 0x9d463a86b104fe) (w 0x6aa06ec3b1179e 0x9cc4348275825e 0x327a2d2cba10012 0x1e622d2c5a5000a)) (q (w 0x29e463888c501ba 0x26c0bc881b0f2a 0x31d41bd86b10b4a 0x3766528373179e) (w 0x31d42d2c09b12fd 0x2f3c1bd8955179e 0x37414f8299194a 0x31d206ec6b118ea))) (q (q (w 0xb241f646178cb6 0x9cc004812f03ba 0xdec30b81a70142 0x31d4651829f0532) (w 0x5e436c437b8d62 0x24bc43a437b86f6 0x1ac463a80dd06f6 0x7c05540dd86fe)) (q (w 0x227a1bdc27b01d2 0x31842eb437f86be 0x185e5878a4c87db 0x1cea358c12d0611) (w 0x15ec5de40df81be 0x12a625485f28d8b 0x2afa36cc55f13f1 0x15ec2ff48758966)))))) (q (q (q (q (q (w 0x25560838630925f 0xc2a2f8c4af0be1 0xf7c4b04a79804e 0xc2a4b0c4d109aa) (w 0x183a587c021003e 0x1c8a5e7c3e707ca 0x194c6494c718512 0x31b663688ec98eb)) (q (w 0xc1a649c1330611 0x15ec2b34ca383fe 0x2c343074ca58abe 0xd142ca8b0d8c12) (w 0x155c11088c29953 0x4e45c548c38742 0x2bde57b83aa9957 0x1e12656c55b11e1))) (q (q (w 0x2a42657c7a503d2 0x19941334cb18b1a 0x19b440846658bc2 0x32d623983aa9967) (w 0x7a4612870f05e9 0x1c3e16283810abe 0x162c204849b0dc1 0x17942f083d7042a)) (q (w 0x99c2b3856b0b5e 0x216c2af82330e1e 0x241c33c86e70dba 0x7a416282f50cea) (w 0x8b413b46758702 0x4243a1467983be 0x1874544470f8232 0x7240e2871e8e87)))) (q (q (q (w 0x62c026806c996f 0x18743f5406d8322 0x2e3606e8b8c9973 0xc010823d04f1) (w 0x1cf408587869977 0x6e4397470f8e1e 0x19dc5c64787836a 0x1edc11981e904ce)) (q (w 0x16b233bc0dd0f12 0x195a65ec5b107e6 0x32cc32b4b6b96d6 0x32fe23685d89967) (w 0x90a660c11905f1 0x330e13582670086 0x2792561c1671585 0x7c0d249e581ba))) (q (q (w 0x331e1438392998b 0x332618a81b70721 0xb5610782d503a9 0x1e8a584c5951611) (w 0x142457f4ccb810e 0x250c392879a95ff 0x27de18b89f6999b 0x2e82667c2a5073d)) (q (w 0x25459b4cd181d2 0x3356155839e99a7 0x207266bc0790ed1 0x5bc0044cd98cfa) (w 0x277627389dc99b7 0x80c66ec1290615 0x280e1008a0299bf 0x99c134801103e5))))) (q (q (q (q (w 0x338e00a81f099c3 0x33962b88bd70b45 0x338244bc16d112d 0x69a670c62d0cb2) (w 0x22d46234ce7812a 0x33a637385aa916b 0x2f8a675c09f04f1 0x1aec2464ced973a)) (q (w 0x33be0fe827a8d77 0x2c5a678c16f132d 0xffc21d4b1787fe 0x5ac3134cf3811a) (w 0x33de284860a99eb 0x23b267cc5790ae1 0x195a67dc827049e 0x6fc3854b019602))) (q (q (w 0x11944f945418a82 0x1c2e2bc88ea88cb 0x3042475c46b0ab5 0x156c4f9c5570a72) (w 0x2ef267eca211386 0xdb40ee4cff8526 0xe841b68b5a9a03 0x1c325adcb51073e)) (q (w 0x77c13b4d0388ba 0x2d6c5a888909a0b 0x341e19f8b5296b7 0x189a684cc110ab5) (w 0x11744e14d0b822a 0x56400d890a9a1b 0x242e17082e702ba 0x1552687c0dd0c7d)))) (q (q (q (w 0x126c2f64d1190c2 0x344e32c862c8bdb 0x2fe2542c5e71509 0x292c53d4bf98b32) (w 0x228e06e88a29497 0x155c2ac85011821 0x345e16289e49a2b 0xe8e3e683a30875)) (q (w 0x2732497c61b125d 0x326c476860f095e 0x15ac1eb858a895f 0x107c1d5458b8ace) (w 0x265220fc5d711b6 0xad465f4d198a5e 0x9b40cc82fa9a37 0x33d60b48cf49a3b))) (q (q (w 0x43c6854d1f8c5a 0x348629889749a17 0x24e2691c33f0739 0x69249cc0dd0466) (w 0x218463b4d2582e2 0x25d2693c5390a76 0x34a62ac855b0a76 0x1792695c1030349)) (q (w 0x1aea2f6c5e10bda 0x1fc31746bb8936 0x11ec2ac4d2d8106 0x34c638787689a5f) (w 0x176220fc4ad083d 0x201c1344d3388d2 0x150631285409a6b 0x175c2ec85b91535))))))) (q (q (q (q (q (q (w 0x11ce2398c209537 0x2de2610c23306ad 0x2e2c18380e91826 0xb7c60b4c1383fe) (w 0x47c0044d37982a 0x27f611389fc9a73 0x16da69dc1df0ad1 0x11e42ec4d3d8812)) (q (w 0x1bac2db44798b1e 0x204403881a89a7f 0x183a6a0c66d01ba 0x142e19d85930a16) (w 0x157c38a86e50b5d 0x35160fa8c469a87 0x351e16d82e1060d 0x30fa6a4c5330ab1))) (q (q (w 0x34b45994d4b892a 0x35364ba85569667 0x34a26a7c55908e2 0x20426a8c539132a) (w 0xc12343c2330d0e 0x242e16d81d91216 0xcd42c682a70fe5 0x355618b87509aa7)) (q (w 0x201e0cf880704d9 0x98c6abc27b0f01 0x98e13f807103be 0x18b2347c3b10d1d) (w 0x9444134d598622 0x11143604d5b84b2 0x23626aec3af09ba 0x1e43904d5f80f6)))) (q (q (q (w 0x1f2462f8ae29ac3 0xfbe1f7803a95c7 0x2fc439584490e65 0x18fc34a88e297e3) (w 0x166c15985d891c7 0x2c7c39e4d6388da 0x251439f4b1f9232 0x43439d49459232)) (q (w 0x67a6b2c4b90e1e 0x9ea6b3c10b010e 0x1c426b4c2a103ea 0x7a443b4d6b850e) (w 0x35be10c8a909adb 0x1c9a6b8c4490fd5 0xa146b9c735062e 0x299a6bac3930722))) (q (q (w 0x1f43944a6780b6 0xa1c5e64d778f26 0x35ee20c847c9af3 0x14a629585290d4d) (w 0x2eea295c1671455 0x28aa424c1e91092 0xc2a6becbbf178a 0x9ac1ca81df061e)) (q (w 0x36062c6860e9aff 0x360e29a80f90311 0x311a6c2c0f702b1 0xcdc01a4d87843a) (w 0x19a6334826c806b 0x362630f828713ed 0x362e596865903e5 0x1c826b5c6231ad5))))) (q (q (q (q (w 0x56a6c6c1cb03a6 0x18ba6c7c4ad096a 0x1f2c0c44d918086 0x35566aa875c9b27) (w 0x36563c283170f51 0x288e31281cb1445 0x21aa49fc441127d 0x1a7a55cc3ad1572)) (q (w 0x6cc3a94d978912 0x175612c85d49b33 0x30f26cdc24b03b9 0x59c0ce4d9d83d2) (w 0x6cc0de87209b3f 0x31c6638876e9b43 0x1dca6d1c6210f8d 0x76c15c4c2d985a))) (q (q (w 0x2d9439142b983b2 0x6bc3ab4b659b42 0x36960b387209b43 0x1cfa6d3c2230c2d) (w 0x1cea6d4c1bf0372 0x319a6d5c1bf03a2 0xe7c1ce82ab055e 0x6e40d987389b5b)) (q (w 0x1cec0e2874e8367 0x13ac3d441b38366 0x73c3904daf8e82 0x1f2265bccb70e72) (w 0x36ce3a68db189d6 0x36d63a08bc5135d 0x36de3a684e10f69 0x30326dcc2ab03b9)))) (q (q (q (w 0x7646d34dbb855e 0x73c39d4da78662 0x6e438f4dbd837a 0x21126decdbd0e46) (w 0x12d407f48458662 0xe626dfc187031a 0x1b0c4054dc18556 0x1104085871711b2)) (q (w 0x2efc3d5480b8fd6 0x371608581b91b87 0x1dcc6e281b91015 0xdf46be480b86fa) (w 0x202e270880a9afb 0x7646e2c3710739 0xdb46e04dc783ae 0x372612e8a409b83))) (q (q (w 0x372e15685d50735 0xeac269856d1041 0x208652a82ad0a22 0x134a6e0cdc11939) (w 0x13245264dcd95de 0x201a526c58d160a 0xdf43d58233010e 0x201e0818c2903be)) (q (w 0x255a6e7c3351481 0x373c00483ff011a 0x201c3da8c93149a 0x97461487f3004a) (w 0x201e19a880b0372 0x293616582db15b5 0x2342403c80701c6 0x6e45348bb9131e)))))) (q (q (q (q (q (w 0x17441d048d18206 0x1ed41e28ac9117a 0x263e012880b04ba 0x9642de83fb086d) (w 0x346c2eb839b0ada 0x23444c7846d056a 0x37046be48d183be 0x263e08181b91b92)) (q (w 0x133461a851d10a9 0x1ed41e28ac915de 0xc1c3f988d1131e 0x2346403880b04ba) (w 0x263e0cf80790e6d 0x6e40ee89bb1af9 0xdf4328898e9b83 0x322328c1030372))) (q (q (w 0x1fac2208439003a 0x241ff808d00c2 0x36cc1be81dd0556 0x1ed4099813b1b82) (w 0x514468832b0ca2 0x201c081880b0372 0x1860ba8524803b 0xb2c064cd470739)) (q (w 0x7407182ff0606 0xcd44a58616803b 0x27645dc887685ff 0x2a3413f82b50ba2) (w 0x1401482cb05b6 0x77c1be825d0ce2 0x13540758a4c8c2f 0x15b43da83350612)))) (q (q (q (w 0xc2c17f86171a6e 0x21da17fc3350612 0xdf416d8c6504fe 0x2ee418581df0612) (w 0x15b46e581dc8c2f 0x14249820709aa 0x97430b82cb0f6a 0x7418583091016)) (q (w 0x19461198b6a8c2f 0x77c16d8c6504fe 0x124c4eb82068ce3 0x19c416587b5000a) (w 0x19c6184830b04ba 0xdf43388a690c2d 0x248a30bc80b003a 0xf144ec84d3094a))) (q (q (w 0x23d45c3467193ae 0x17642188524900f 0xab4403894f17ee 0x144425683a903ba) (w 0x3ac26a84d107be 0xc34002800701ce 0x15b42ec44319526 0xea4247847d09aa)) (q (w 0x19c40ee82ad1042 0x29540a2854904ba 0x135c5788a5e88fb 0x123c26a84d10ada) (w 0xdf42a481dd1042 0xcac218847d028a 0x273223ec549028a 0x257c15684d3094a))))) (q (q (q (q (w 0x81c5fb81dd0052 0xcac3da843108fa 0xbfc2a4825d0c2e 0x5140dc880b003a) (w 0x154422487aa8863 0xdf43f48db10f8e 0x6e4405801d05fe 0xf146e6447d8862)) (q (w 0x10c43da847d09ab 0x11f6405801d05fe 0x1f1c3f584590e6d 0x1c1c4b486028a23) (w 0x240c16546178e2e 0xc241858207000a 0x185c3e3467184ba 0x36cc3f4c7c90c2f))) (q (q (w 0x10c423e8671061e 0x5141be801d05fe 0x2c5c42a401d9016 0x2b245778c351422) (w 0x247a17fc5a3078a 0x134c3848a930052 0x764646443189a2 0x1cdc03c890888fb)) (q (w 0xdf44ef86570cda 0xcc40ec8c4703be 0xcc423e401d803a 0x201e1e284d28ce3) (w 0x15ec405c63f11f5 0x1fcc10c839a9043 0x743b94877860e 0x1fcc63d839c803b)))) (q (q (q (w 0xac42c888ec91a3 0x2d4468048fb83ae 0x1e414486869207 0x263e3af873702ce) (w 0x273601384c91351 0x1e44d582891131 0x275e1748ada9133 0x9fc4ecc1df0ca1)) (q (w 0x29365a883a1188e 0x1cdc0b380790c9d 0x2d945268a690ebe 0xdf43a68a69149a) (w 0x240c1ce464f803a 0x263e1be898e94bf 0x9fc1198afd0cad 0xe741d08af186be))) (q (q (w 0x226258bc37d15fb 0x1f1c623873703be 0x22661be825d0572 0xe6c1af898f0f8d) (w 0x743a68a4d1132 0x27646a3489986fa 0xe8413f82ab06e2 0x1d345268899073a)) (q (w 0x30b41be801d0c9e 0xdf42a4874d149a 0x47c4d9464f803a 0x263e26f87b49133) (w 0x94461949b38f92 0xb724eccaa515b6 0x1ac4268815d0956 0x297c4ec42dd825a)))))))) (q (q (q (q (q (q (q (w 0x74584860b0e9a 0x26ca4ecc64f09ae 0x27643a68a4d05ba 0x741be864f09ae) (w 0xa243ff8bbc8c9f 0x26ce60b8c468fff 0x249a4ecc2db0fe5 0xa410349278af6)) (q (w 0x2c2663c87f294bf 0x29325c3c01d0e99 0x2342526cb8706fa 0x2934327825d1b8e) (w 0xdb445c464f8ee6 0x193c199874c9173 0xa24369401d803a 0x1b4e41282688c9f))) (q (q (w 0x246a412c98f0a21 0x37457848d183ae 0x317c3f5491b8742 0x1d2427087b0949b) (w 0x2e1e0b7888e95e3 0x1f1a11cc92d0471 0x22327c7370c9e 0x25a4327492d961e)) (q (w 0x80c5d0464f8f8e 0x4d451c4ba18012 0x301c09c81a89867 0x1444f7892c980f) (w 0x22496c1a50352 0x193a632c05113de 0x193e65b854917fe 0x175615685d5073d)))) (q (q (q (w 0x14405680e10011 0x141038be481c3 0x32c1f4803c98f3 0x37440540c5818a) (w 0x1c1449f87c8991b 0x77249fc63f0fd6 0x36c6198832b1172 0x2ffc0ee82ad127d)) (q (w 0x374198832b0a92 0xc3c1998335196e 0x3840d4493f962e 0x24fa070c139034a) (w 0x38449fcb171b62 0x36c612e801d152a 0x69c0258d011b7d 0x3406643800902de))) (q (q (w 0x340465b80dd0a21 0x2a540708bff1b62 0xcac00e854904ba 0x2c5c19883350666) (w 0x36c65cc81a88a23 0x349263cc13918f2 0x24fc3278d01026a 0x7412e851118f2)) (q (w 0xcc419a83330656 0x229c00e4511962e 0x1346dc80c48c9f 0x193c0048089034e) (w 0xcac19885111866 0x7658b8333003a 0x13639a807d0f51 0x3332288c09d0355))))) (q (q (q (q (w 0xbbc6b2464f84ba 0xd6606e8358927f 0xd721adc0dd06b5 0x3741ab435d81ba) (w 0x204606e881086af 0x33fa58bc5431775 0xcbc4a54bbb8c46 0x32160108c849297)) (q (w 0x230a654c1d91951 0xe0c56148c38686 0x33261ba8cc89587 0x2772401c6231005) (w 0x166c6a9453f8a7e 0x171e30d85c693bb 0x249a343c0dd0d0d 0x12943f649278c36))) (q (q (w 0x242e170890a8fdb 0x359a5fcc3a717f1 0xe046b64ccd8a86 0x34061c08d8899ff) (w 0x27da4f3c0dd13cd 0x151c5df437586ea 0x2c0606e8b0093ef 0x28f25dfc1d717dd)) (q (w 0x14f45714a3d8a8e 0x2b8e1c28d1c8a7b 0x245a5f7c3831981 0xddc401491781ba) (w 0x14fe30e853e9007 0x3082506c3831419 0xf945594c2181ba 0x33061c28ccc9567)))) (q (q (q (w 0x15021bac61f06e9 0xe144fb454186f2 0x21261c0884893ef 0x120a666c44b162d) (w 0x93c0ee4483874e 0x2ad61578ab49a3b 0x2fdc0ec83311b0d 0x2e6419889ee97ef)) (q (w 0x31e609c81a918f2 0x1cba496c1391259 0x21c03c87a31a36 0x1e4523874c9aa7) (w 0x291e1be87730e6e 0x359639a84e30e3d 0x2c5a6b3c10b13a1 0x27bc5d04d6d8d66))) (q (q (w 0x2e8623e8a4093df 0x1ef26c3ccf10011 0x283c2874d89803a 0x231c0044db98ab6) (w 0x155c4d0850f0962 0xb2c18281350a66 0xae410c8371190e 0xe741d08a4104a2)) (q (w 0xb2e12e8d8914a2 0x1d344b484e31919 0xc163e387c90f6a 0xc3c12e8d8914a2) (w 0xc042d142cb8596 0x229c4338331034a 0xb2c12e8ba1152a 0x6a405d83a08597)))))) (q (q (q (q (q (w 0x2ee092833310f2 0x2c2c463c8a70011 0xb2c5d0cc3314a3 0x6405d803a8597) (w 0x49441c88790352 0x32140d440bb908a 0xfac4e44879826a 0x156c642c5591b72)) (q (w 0x36fe2528524991b 0x5e40d380550a49 0x143c2528dc18012 0x323423a8d190aae) (w 0x229c05d839d10f2 0x176c1f58db88a1f 0x138c6214c8d8ab6 0x155a621c74d0f6a))) (q (q (w 0x14bc1f98dc79b7e 0x244ca842b02f2 0x1acc621804d0f52 0x37431f86190e0a) (w 0x310e64684690882 0x36c609a8a951b61 0x32346d8847b1885 0x774156839f04b2)) (q (w 0x229c287830f0656 0x362416588450176 0x6d439040bb84ba 0x143e19881dc8597) (w 0x1d7a4e9c9d30e75 0x1d6a621c773035a 0x291a646c76f035a 0x1ed439b874d036a)))) (q (q (q (w 0xae464a4a478ee6 0x291a15cc3a11482 0x310c4e84a478176 0x774085836b0ebe) (w 0x9443b987b50e9a 0x32561be88050c76 0x1d343af8c431acd 0x143c4dd87730f6a)) (q (w 0x36b464a89910742 0x2ec1be88050c76 0x2742287ca47156a 0x94464b4a47835a) (w 0xccc15c4c958742 0x325e4e1855a8573 0x345429785311822 0x9746c482b91b5b))) (q (q (w 0xab463342b98a1e 0xb2a6d8c39d073e 0x2042165c9d3035a 0x9fc29985591256) (w 0x18ec0d789d09b93 0x242c40287570206 0x1dac39781dd06d6 0xe841288a69108a)) (q (w 0x29ea6e5c333073a 0x29ea6e6c5570a02 0xec0b1850112b6 0xdc4173890b0252) (w 0xe84128883914d2 0xe7400e8dcb108a 0xdf415c850f0666 0x186442d8dc90176))))) (q (q (q (q (w 0xccc1d0801d1b96 0x2ec1be82b90a1e 0x2b6c19a891a8177 0x277430440bb8176) (w 0xae619a82db05d2 0x2752287c44d162d 0x1ed248dc55b1282 0x26ba4a0c74d09c6)) (q (w 0x1ed43b9874d02ce 0x201431d875f01ba 0x20943de49dd81ba 0x31b44694dc981ba) (w 0x372465b87bc98db 0x30ba65bc2a50f92 0x18ec4e74dc9853e 0x2094402876b0eae))) (q (q (w 0x36843b5482581ba 0x1f224e7cb650e5e 0x40c09289cf104a 0xccc1ce83711216) (w 0x20961528299196e 0x21645ff80dd0fd1 0xdc41878333049a 0x20944c8839f0742)) (q (w 0x1fa44d88c9c8fd3 0x1fa46398299053e 0x2d123f4c0bb0f02 0x1eac6dc855b07be) (w 0x15ec2fc8bbd0882 0x20963e187c70dde 0x274c0da81c10e9d 0x1cdc4a0882513ba)))) (q (q (q (w 0x372415280dd0c7e 0x1fa413f80bb0f02 0x229c43c8c38904b 0x1d2c39a81c113ba) (w 0xe7415288250eba 0x1b2c05d87811362 0x1e0414f89b1073a 0x141c20948258176)) (q (w 0x1eac2ac855b159a 0x1bbc2fc8bbd0882 0x17e62bd863f0e6e 0x2f1c42cc1af1455) (w 0x17e43ad87330ede 0x1dd40b145f981ba 0x37442c47758ab6 0x1d64398876d11ae))) (q (q (w 0x4943ba84d70bf2 0xb9c48581030252 0xa9414f827f06e2 0x240c199839d0532) (w 0x1e046e4829f0fd2 0x2094199839d0176 0x1dc40d7852a8bf3 0x242c3ae8103024a)) (q (w 0x77439a80dd06d6 0x2094199839d0bf2 0x1e0414f82a50532 0xc3c182452b8176) (w 0x30bc29583a10666 0x1e0429583a10662 0x26440ee43058176 0x14ae4228781054e))))))) (q (q (q (q (q (q (w 0xab41cf8b6d0f01 0x2ee05d83050a56 0x1d1c3ac8d670ed9 0x115c35043058f5e) (w 0x17e64c787bc88af 0x306a3d7c36d10fd 0x23b463687e9843a 0x21666468748904b)) (q (w 0x155a43ccc430e99 0x6b43ab487f8a66 0x242e0da87349207 0x25063b78ca50ed9) (w 0x2c224c7c3ad1465 0x27624d8cc470432 0xe841ce89b103b2 0xf5c35583b693bb))) (q (q (w 0x357c03a8b2b0ace 0x1efc399855f0fe2 0x28ac46c87170db6 0x40c4a08ca510b2) (w 0x351c3e1830903be 0x24b41ce82db06d6 0x224406e87170db6 0x2ec4ee82a50972)) (q (w 0xb6c5a743b78f92 0xa641db86b103ba 0x2ec4ee83a1053e 0x1aae41d8760876f) (w 0x40c09c8a470ee5 0x21fc1d6875f09a6 0x36cc2af87bd13f2 0x119c19980bb0e9a)))) (q (q (q (w 0x135c38b86db0cae 0xedc18780dd0c2e 0xede3e487c30f8e 0x115a41dc92d0ec1) (w 0x2fd43ab445188a2 0x21660ec8d4488af 0xbfa496c4d710fd 0x2b2447a84d5043a)) (q (w 0x1cdc0b38a3c843b 0x8743af87ab0ee6 0x13560b3835885ff 0x25ac0ef86510f01) (w 0xe741d0827f1076 0x5dc60346518176 0x2a5409c81a501c2 0x1dcc16582fe81c3))) (q (q (w 0x30444b882c285ff 0x28b458042c388e2 0x8cc0ee81670556 0x38417f87730ebe) (w 0xcc4199832b076e 0x1e0405d86510d56 0x9dc12688f885ff 0x7fc6e483a1073e)) (q (w 0x69217fc3b705fe 0x4e4238cc8719b6 0x19b44084651952a 0x1cdc1448cb28d57) (w 0xdf410e8bb90f8e 0x1e0405d82ff0ca2 0x319c57e4651876e 0xedc1be86711077))))) (q (q (q (q (w 0xbfc32889bb0f02 0xcc414f8c1285ff 0xbfc1db8c2f0ca3 0xccc27b82dc85ff) (w 0xede6c487808667 0x6740818bf71aa5 0x25060b38a47035a 0x31a24eec32b16a5)) (q (w 0x25043ab8a2d9172 0x20146e5863b0e8a 0x211400e80bb0ed6 0x1eaa4a0c2ff01ba) (w 0x21c5fb87371a36 0x310c0ce810300f2 0x1d7c3a68167148e 0x374402863b0ee6))) (q (q (w 0x31e44a0833305fe 0x20ea4a0c0bb0f02 0x37417f88b9108a 0x2ee241dc9410f02) (w 0x22b6038892b115a 0x25063af8d9f0ee5 0x22b416588050c76 0x22b606e87730666)) (q (w 0x27542eb825b11f1 0xad423c847b0742 0xedc19988ad14ae 0x2ec41d80e10ce2) (w 0x20ec3388a2d05fe 0x30741d540bb85fe 0x1e02070c52f0a62 0xcc446840bb8176)))) (q (q (q (w 0x2b84295425b83b2 0xa9c12e8bd511a6 0x772199c2ff0176 0x304c19583b794ba) (w 0xccc0ff82770ca2 0x2ee17f80bb054e 0x108a17fca270fe5 0x704391406780ce)) (q (w 0xb2e16589d30e9e 0xcce1af822d06ad 0x1ee2211cdb50ecd 0x11e63e287b109be) (w 0x29b2328c29f0741 0x1cec4e8855f0206 0x15aa22bc4d708ae 0x121c1d685e512ee))) (q (q (w 0x2cfa338c4d109a6 0x6f44d5483b83be 0x19c62af8670915b 0x185a468c1f501d1) (w 0x4cc44d48d39b66 0x25de2248b169137 0x1d924e9c3251449 0x1ca24eacda91b56)) (q (w 0x35e41364a25839e 0xc943a6426d84ce 0x374469879f144f 0x2f6c0d448d38176) (w 0x4b43384a2d824a 0x1f8c2f486a08ce3 0x113c229836303aa 0x28ce65c8d6b0f86)))))) (q (q (q (q (q (w 0x6fc3b9812508e1 0xa1c511875f1466 0x185c191831f0f8e 0x2f743c088d30f3e) (w 0x4b421844718176 0x11c426b84df0f6a 0xd8c388443191a6 0x1a8435381d515aa)) (q (w 0x114c3e187e30946 0x26dc191831f089e 0x28b2238c6171972 0x6fc3af8773190e) (w 0x3743cf84710396 0x1f1c05d88d30862 0xc340758a928863 0x1b6c46687c2861b))) (q (q (w 0x77c26983ad0e2e 0x4b426b84d1061a 0x234c06e84df0f6a 0x1fc43df44718862) (w 0xeb418681df08e2 0x1ed409684d109a6 0x37421884d709be 0x2240d5443191a6)) (q (w 0x1a86512873e88e3 0x5623f1cbe9132e 0x71439f40f181e2 0x5bc0d48753024a) (w 0x36643b248cd80a2 0x137c26887b491a7 0x49439c4a2389ae 0x28ac06f4a2582de)))) (q (q (q (w 0x6fc3a740df8206 0x1d9a469c8d30396 0x1db2516c793037e 0x3642519c799037e) (w 0x1f2251ec1d5001e 0x321c6c344318862 0x238e1bb88e2948f 0x2b4a037c45f00dd)) (q (w 0x22c59b4a5780b6 0x1e64338873e94bb 0x2b4e3f8879894db 0x2342570c2851021) (w 0x2b8438f48d18546 0x18cc191860295c3 0x1ed22c0c5eb0b02 0x19c46d94afd897e))) (q (q (w 0x370c3b946718f86 0x8cc4894b4f8206 0x10dc5a749138f86 0x40c57e84cb0272) (w 0x14942438709123e 0x149c40286c70f02 0x2bf63f58441136e 0x1b9457e83f31225)) (q (w 0x2ec5ee87810e2a 0x247c0968db29227 0x135c26f87b51136 0x123c49149139226) (w 0x27ea57ec6290876 0x124c3da49fb81d6 0x27c1d68009097a 0x2bf62438afd086e))))) (q (q (q (q (w 0x1a9c412823f0b01 0x1eac62f84450552 0x121c55b84a315fa 0x1c143e1855f0a4a) (w 0x149c40286c70c7e 0x34fa251c40b0882 0x15e412285fd0b02 0xfcc56e85a90b5e)) (q (w 0x1b94220840b0946 0x26dc3f5855f0e0a 0x3743e1863f0e2a 0x10c4489879f0b7e) (w 0x1bec33842458176 0x1ed406e87170db6 0x91612284d709be 0x2ada251c709123d))) (q (q (w 0x1f5c22b855f0bee 0x1b6c402863b0a92 0x1e4a22bc4eb0e2e 0x248c21b458197ce) (w 0x23241198b008bef 0x11044ed45fd8f3e 0x1e0452e87eb149a 0x15c0ba80dd0bfa)) (q (w 0x1c44a0467182ca 0x2c0413f822d04f2 0x18ec3cf88c90e22 0x5cc2fe8781100a) (w 0x19c406e88a90012 0x2a6416e467182ca 0x1e045368a3504fe 0x288c24384570bfa)))) (q (q (q (w 0x37c34a86db0df6 0x135c0b2863f0e2e 0x15c26f87b509d6 0x5e40ba80bb01ba) (w 0x135c26f87b51136 0x137c3da889b0012 0x10c405d867109ae 0x14431440df848a)) (q (w 0x74438f405980b2 0x4944cb81d383a6 0x251c0d280090fc6 0x72c0e88a24848b) (w 0x2402888cd0352 0x1e7a0e5c8a7048a 0x6fc3b942458176 0x2ec06f81cb048a))) (q (q (w 0x1d4c0e4872881bf 0xdc65a41cb9b1a 0x22c4748d830196 0xde1548a5d00be) (w 0x33ca065c48b1b2d 0x2ff4549424588da 0xb760fe80050006 0x25d222bc52109a1)) (q (w 0x840d445fd87f6 0x19c609a80051526 0x1dca3f1c7ed0929 0x15163da86710a8a) (w 0x19c61fd8b990871 0x19c23f6c97111e1 0x23c400287ed08ba 0x151409d83c709a6)))))))))) (q (q (q (q (q (q (w 0x7f40528b3e8ce3 0x1eaa338c0030ce2 0x1d022a3c7730a8e 0x19c42a347ed836e) (w 0x20960028bf28ce3 0x148440d48cd8276 0x2a4c5cc88e992be 0x1514466813b000a)) (q (w 0x80c1e546718ce2 0x15162a286710797 0x1442338c8c91841 0x21f40ee451182f2) (w 0x3fc0c7487d9122 0x63e0ef80e881ff 0x13cc4ad8c4f11e1 0x1332489c86311e2))) (q (q (w 0x14c4297851512b2 0x244c478855711e2 0x1ea2489c54710c6 0x244a3d9c7b30a86) (w 0x2744884941914e 0x244c2a289410012 0x244c2a289531223 0x1f8e3f188f0928f)) (q (w 0x2504004897f1225 0x1b143d549598a8a 0x1ecc3bd86130f86 0xa2440886630dde) (w 0x2564038809b0ef2 0x240bc8997134a 0x244c2a2877b1282 0x244c2a28953128e)))) (q (q (q (w 0x13d42888bfa8c27 0x151447889110272 0x11fa362c6131226 0x25d42ad87799566) (w 0x5e44cb87e3187e 0x151445388f10012 0x1dee36286131226 0x134c2478a87079d)) (q (w 0x1dec09c84f5129e 0x151447886130d8a 0x29f44ad46139226 0x11a438688310ab2) (w 0x4e42a289508d8b 0x27241f586f28ef7 0x1bce47885590a62 0x31bc4b2829d1361))) (q (q (w 0x166c30280090bae 0x151456e83fd082a 0x184c4a388650de6 0x181413985d8882b) (w 0x149405689fb061a 0x2409781770356 0xeac20a8d2f0a8a 0x2194379850509fe)) (q (w 0x10564788613128e 0x105400381791a95 0x1bcc27f85050756 0x23c4309894710ca) (w 0x184c379850512b6 0x1056478855b11e2 0x151425288a71b81 0x1bce478852f10ca))))) (q (q (q (q (w 0x10544ca852f0aae 0x10564a388f10c26 0x27223d9c55911e1 0x14c44b885151882) (w 0x251c47886130f66 0x25c451d47e3882a 0x11d420a8947132a 0x23c430987e308de)) (q (w 0x14bc2988af7082b 0x2bba309c7b311e2 0x184c20a855b1352 0x2ab2309c8f10a8a) (w 0x14bc1d586130a0a 0x105447887b30a62 0x1f8e07085588c27 0x184e20a88f10c26))) (q (q (w 0x25c41d583c11701 0x23c43d985310a5e 0x2192309c613082a 0x11d41d5852f1306) (w 0x184c478846908de 0x219624788608f67 0x23c410e84f51422 0x151c20a87b30c26)) (q (w 0x2cfc02b85248a8f 0x151e2a388628f67 0x151a431c85711e1 0x5e4292477b8ef6) (w 0x229c3fc84950012 0x151c30985450de6 0x155c47846f38ef6 0x15ba379c6f30ef7)))) (q (q (q (w 0xeac1f388a787ba 0x23c437985310a5e 0x1fda379c613082a 0x15141d584ff1726) (w 0x1174231841508d2 0x151c47886130de6 0x11f64fe847c882b 0x223447884150aad)) (q (w 0x184c379845d08c6 0xc3c48b441591e2 0x24fc69845458206 0xf742a98b808a8f) (w 0x154e29785310756 0x2612289c5130871 0x71c38f461390ea 0x1fde09b8a388de7))) (q (q (w 0x69243ac1270f59 0x150c3d545178a2e 0x22364be85588a87 0x1c82488c4e30e81) (w 0x1ce249fc1c3039a 0x256c2ac46f38de6 0x156a4a0ccad11e2 0x251e4a088f109e6)) (q (w 0x251c2a1c5430f69 0x250457c8cac928f 0x25064788559128e 0x52c0a680ef0059) (w 0x3be2c68aa0805b 0x16342b882191831 0x13dc2ab414d9962 0x26740a081a8928f)))))) (q (q (q (w 0x25460b8818c8283 0x23c24a9c3dd0999 0x6a22a9c9410aa6 0x6924acc13714a6) (w 0x224afc521098e 0x2dcc292817912b2 0x13b43fc895f1226 0x244c47885530ef6)) (q (w 0x238447c45539282 0x25023bdc3a1073e 0x154c2a147f990c6 0x23c429788530a87) (w 0x150a429c9410832 0x218e4788941115e 0x2bba457cbeb0695 0x1c1449487c30792))) (q (w 0xc6c08689170ce6 0x1f243c889c30e9a 0x10543da855709ae 0x117442985531226) (w 0x2504478854308d2 0x3c990c6 0x0 0x0)))))
set_option maxRecDepth 65536 in
private def delta0 : List (Nat × Nat) := [(0,220453289410566),(14,7121267441558950232111),(22,381130874163315303672878127829024814317585),(23,1013423729169260689),(26,7969817691493336531089),(27,72844237699357020280463499),(38,9150512881256066572303),(44,8486466158036507517062),(48,990907380299702411),(49,7121222421509420777611),(51,71334740861516989502693515),(54,66498447197157976588845200),(55,72845492303143909704466573),(59,100949106390483070995275783),(87,927837191354318991),(88,10551929453568162258958),(93,1116998822741934174),(98,53198934853679317580349574),(100,869295895434666150),(101,3210107309380807507974),(109,66498742214450520209424524),(110,63),(111,614087779472288341232139903070),(112,132506655138013),(116,96768768655499),(119,9187564043225710379214),(120,6789108968389319221384),(122,544758000112440531846423511178),(127,4462655056206179551408873255616652),(136,1540278906014392339),(160,7896026206101245640838),(166,1121528813870039214),(192,121508115734677),(199,96768768434215),(217,711654513232846881),(229,864776900026572833),(233,684626314707607585),(234,222104838832168),(241,31131758528153741401669642),(242,13208413748962376736809),(245,25995004526041467670028294),(258,1040440377788973190),(264,891425031574052344718489616454),(270,1117024664487125199),(274,900821639964467334),(284,95669055742111),(289,18438037404183536125165574),(290,132505043869835),(301,1085473625350676636),(305,3288653839),(310,6125797789633259066275666839552038),(314,824246153319178382),(330,33851841631294956146851856),(347,7084382987553988771984),(348,75264524470952838343073969),(351,2029371555880986820614),(353,1013428127685329041),(357,711654513233231905),(362,1819518574713471015),(366,12282355847),(383,8486331036855090684078),(386,5801338663745810239330432129417248),(390,116010759012502),(409,172636010537010),(420,1121523315305160857),(422,8265069165717538734161),(427,172627352502314),(428,172627352502298),(429,172627352436762),(430,172626681348122),(442,4464535439940503601184),(445,62266173752288553118916752),(447,1085473625417834557),(465,72543814313632103021019278),(474,12953550905),(475,869293695941566632),(484,2031711),(485,127008022913159),(502,1085481871218172070),(503,1049431081818857606),(521,121510599155912),(523,7674768884196946591880),(527,1085489020795486384),(529,5801279225698889261445999439101984),(536,614090803521052000414520320094),(552,1824019977129828369),(555,118761685475478),(560,116562259992721),(562,616566986052650306674447999178),(563,3547423),(568,716157013214765195),(569,132505379938449),(572,9150666047630171045977),(574,15503646889),(576,1080987069898670224),(577,1008923428546789520),(584,972895731307430035),(593,8486452634044761030790),(596,16443400372),(599,9187564043776405471408),(618,1414163271698866205),(645,1121523314298642585),(647,100949475365900790123339790),(648,113810125013131),(649,8154411254464099434638),(651,121510196142230),(655,950373334117474446),(660,1837521980522823709),(661,1085473625350701102),(667,14832697501),(670,871584748658430967627746304032),(671,12987052816778052313120),(672,436884902009831455),(673,1687647),(674,170436718682167),(675,7896026205551489114135),(697,75264192600711142965821614),(704,8486466157489234174016),(709,891425031574052344718489354278),(721,1117024664486740134),(722,11745353867),(737,21270102383924464616588045829473239072),(739,13577348635934797389872),(745,12617969311018801094687),(746,132506721984685),(751,5050894460773104542368099266248726),(758,13726043988679308247090),(760,16645005529),(763,1085484072322023622),(764,123159664599129),(765,911162559004888571988586995760),(766,1121520016837697739),(777,9187559539076595646664),(779,5030631862442428786982154953801784),(780,233105055793214),(787,213856219643910),(788,8486466158039661658246),(789,216055242899462),(790,213308745809960),(791,222652312666118),(792,224851335921670),(793,224853617901608),(794,229255959691314),(795,3449143),(796,3481969),(797,3514655),(798,3547451),(799,227057741840446),(800,3481873),(801,3449113),(802,3514649),(803,2629919),(807,1080969473349263407),(808,106115221545129),(809,216057524879400),(810,220455571390504),(811,237503102304318),(812,3186983),(813,96217939001483),(814,418880949934686236),(817,3383599),(818,287231710084410253704163573798),(820,38689094494803009225408526),(822,3547439),(824,1414216049263788079),(826,4427723037477165260847),(827,69521499588894111922782255),(828,96768767647783),(830,3547447),(832,36269877760486248263516184),(834,3350841),(835,270242369075625998),(839,108202661326189092844003375),(841,136355079839911),(843,3088705),(844,2892097),(845,3547457),(846,38689094494807957900247062),(847,3099395317538511470598),(848,7084234350619175419937),(849,10551929453568162258970),(850,64685206127272410331078795),(851,224306009833544),(853,238047489024014),(855,3023183),(856,968375087236792473),(857,3481935),(858,3514703),(861,35364253437535940730224658),(864,316941969755201819257287737366),(865,3449175),(866,1085493969134731471),(867,3514711),(869,106115557032093),(871,3210003707894929006617),(873,1906700021816972425492386522808334),(874,4722762847470307696671),(876,1612355194636263494),(877,3449191),(878,3481959),(879,33853797224871843798024232),(880,198467486580808),(882,3416427),(883,3481963),(886,9150670554527931392200),(888,15680308985534809243696),(889,5756068777309939965976),(890,2810167),(892,103915594293390),(893,3449203),(897,96718788228421268019609629),(899,3449209),(900,1035943925054292115),(901,132502963200105),(902,1035945575999725773),(903,963870386016215063),(904,38689094508322055652769824),(905,2892111),(906,228707009282110),(907,230906032537662),(908,279798327893830694183488397329),(909,132505044328590),(910,15089828482505968271366),(914,864786795631353905),(929,36573585135081780064796704),(944,11678236735),(954,557138306461838821665126088838),(956,9187559527530716823696),(957,9150454355355390673048),(958,1080959577744744497),(959,136351119769643),(963,1008885483583037465),(976,7896134288640320413774),(982,96217938968721),(983,106114617548957),(985,66498668621138906093764750),(997,14832836817),(998,113813011112078),(999,91276186993368266130579473),(1000,136905573990457),(1001,2941231),(1002,9150621011627119288416),(1003,9150621011629736509529),(1004,1035913683047817277),(1005,932357836364963985),(1006,2596381181641910286021285139103758),(1007,119311441690777),(1008,12986944725439260139551),(1009,132506655138000),(1010,3088695),(1011,38690090862203211029659704),(1012,1049435481946030249),(1013,38689205319405182097276960),(1014,7600743148397011410975),(1015,8855148803293056737310),(1016,4722830405313009008678),(1017,8486331036855090659496),(1018,100615380738099),(1019,118208171483271),(1020,14832754783),(1021,977397681265098894),(1022,7084261359569871495198),(1023,316946806048807612779791245329),(1024,91277699689437103546294314),(1025,11806425149669892284448),(1026,235304079048766),(1027,1040450275608486038),(1028,1080949679992610877),(1029,38690090808160015501213752),(1030,113810125037703),(1031,968386083359498375),(1032,166029477404686),(1033,11142617133720371707918),(1034,1008911880251637793),(1035,68457696234288978104637167672406442016),(1036,1013423728900579470),(1037,968374535870169230),(1038,11437526296992653131814),(1039,1012721393541556220450100592650),(1040,316949224232528776009641082936),(1041,16443400371),(1042,100617059221639),(1043,1121528814205984944),(1044,1040449725315334286),(1045,127558852468911),(1046,58032867064539128332206126),(1047,1121523864993988761),(1048,132506252411087),(1049,118208171557017),(1050,118208171548814),(1051,113811198828698),(1052,132506252288153),(1053,96216798019623),(1054,716152614698401838),(1055,6752269523437428572296),(1056,11806492703664571285536),(1057,3514721),(1058,132504104657065),(1059,132506252411081),(1060,2089320948200596116642836349575182),(1061,3416379),(1062,2580767),(1063,106115221586076),(1064,70124486651089690659840030),(1066,1040449725382910154),(1067,123709890896079),(1068,101167352111273),(1069,3481903),(1070,932332543839166598),(1071,11437814525719537303574),(1072,123709286916303),(1074,1013428127820030159),(1075,87421577478278),(1076,10671579270),(1077,13577312604388730871887),(1078,10588710352276196474902),(1079,2810143),(1080,217903743633626957657296543758),(1081,232749654376493142173167042574),(1082,968370137823649937),(1083,69520355917831526730317998),(1084,86871888822305),(1085,2810191),(1086,7121253956603356496011),(1087,15101264029),(1088,1040432131183337622),(1089,170427993604118),(1090,9150593984536427307062),(1091,1121530462063755417),(1092,9150593972441799458873),(1093,932341340804694166),(1094,15101198536),(1095,113810125045899),(1096,106114953126063),(1097,932341891634380959),(1098,213310893555784),(1099,87421711753363),(1100,828762948898070675),(1101,118761685704851),(1102,788217356300238987),(1103,1085473625686343855),(1104,270246216762343446),(1105,172627352543258),(1106,10671538323),(1107,127558852681929),(1108,87421577412742),(1109,136904835915888),(1110,106389641527148872540086289),(1111,9150418326558640300184),(1112,106114751266862),(1113,26297235985448724523532298),(1114,101167352037523),(1115,1121520015226888345),(1116,132504104575133),(1117,121508719665298),(1118,62871780463815627174445190),(1119,8301989710653403234502),(1120,8523265060698026549423),(1121,1013428676367556761),(1122,1040432130981970062),(1123,100615985381510),(1124,10469515325),(1125,8892344067255361183910),(1126,118209782341767),(1127,923324245609709708),(1128,1085468127255666827),(1129,864778000343506977),(1130,16443138194),(1131,1035914786183626779),(1132,38689094494794762149871630),(1133,132505715417264),(1134,72543814295617704243101838),(1135,1080987070167130256),(1137,38689094508318756245340177),(1138,972895727079022663),(1139,968389381894357081),(1140,7932924202246808387719),(1141,123709555335313),(1142,132506721845420),(1143,1085469226834428073),(1145,118211661627592),(1146,127008023109798),(1147,65289669010057027776749704),(1148,103916265373852),(1149,132506654875817),(1150,968361341193633926),(1151,118208171532426),(1152,113812742193233),(1153,8264843959342521901081),(1154,1918659564040838266886),(1155,3416435),(1156,1360121175480778766),(1157,9150233644879191466009),(1158,10671595662),(1159,936862532081139847),(1160,7600743172038122463310),(1162,11879669898),(1163,170428060852246),(1164,1116976274834137143),(1165,68009751991583457846370444),(1166,1085473625417785500),(1167,8486326528305781686406),(1168,113813212414094),(1169,132505379938511),(1170,113810125013127),(1171,111225640025575111036100625),(1173,8892344068353730928655),(1174,15100780633),(1175,13872496542763753201720),(1176,96218677321870),(1177,9039733359065101942926),(1178,134704537428114),(1179,1085481323139948679),(1180,576512433376870447),(1181,15101264079),(1182,1085491220020134095),(1183,702640711069343769),(1185,1080943079768596527),(1186,1116998270905163831),(1187,123709823836313),(1188,116562125742280),(1189,1121523862846480534),(1190,113813077770374),(1191,8486470663288824971398),(1192,990895282786115724),(1193,972895731106586825),(1194,15089576277628300705802),(1195,1040449725315760270),(1197,123709890961608),(1198,136904298930384),(1200,995413729243398294),(1201,106115221487773),(1203,1085485721589465289),(1204,136354877808745),(1205,103916198355110),(1206,8855301946026721869968),(1207,9150670557827942711496),(1208,123709622509772),(1209,968391031765778567),(1210,136904298930380),(1211,100949475365906288218857486),(1212,123709890961623),(1213,136904768684244),(1214,15101305032),(1216,126456722907200),(1218,9187577558973267247304),(1219,1121515066820534441),(1220,932356186829086879),(1221,1085491219147604166),(1222,8486326530506415587462),(1223,118761684787223),(1224,12953493680),(1225,515043509754858294182025461899),(1226,132506252378321),(1228,15101264077),(1229,87421577486478),(1231,12953518253),(1232,15101296841),(1233,119311374639250),(1235,15033958529),(1237,106389641527148872540094481),(1238,136905573990569),(1239,86441406115155582617075737),(1241,9187559539074112348340),(1242,123709823754385),(1243,38689205319407381657403424),(1244,127007620407462),(1245,106114483200145),(1246,1121520016703504534),(1247,15906611372),(1248,1121528813870252208),(1249,123709622419609),(1250,132502963167313),(1251,62480206769714182103696266515259326489),(1252,132506722214096),(1253,8523206506205483950226),(1254,119310837670039),(1255,1008893188419747873),(1256,10551960966121103007766),(1257,299615645461891771488432029721),(1258,864778000075071521),(1259,1121531010343166133),(1260,69520208325863988654358696),(1261,114363102093451),(1262,106115154485405),(1263,106115221495953),(1264,1035925232752582790),(1265,6789090952341408063623),(1266,576512433376870426),(1267,576512432705716250),(1268,316949223531480426020239458329),(1269,8486475169637500305608),(1270,114363102478471),(1271,1040432681274564746),(1272,15975159621249294188566),(1273,1013428677441200273),(1274,1121520017039089872),(1275,4722722293080878473238),(1276,13208413754460270772294),(1279,136904701305001),(1280,1044962121505947848),(1281,127007485976711),(1282,1121530463808970968),(1283,936862535235461255),(1284,1080992019110232231),(1285,1085497266327126161),(1286,11437373169657520209951),(1287,15101239504),(1288,1040450275608510671),(1289,1121528814205984976),(1290,10671538315),(1291,86441110967250403264249873),(1292,6774859662702258768415708425093199),(1293,96718234826095207838384153),(1294,1121530462130938039),(1295,123709555384477),(1296,123708816728209),(1299,83571004416057),(1300,114363102503054),(1301,38689094494794762149904406),(1302,7600923336364719194145),(1303,12952477745),(1304,100615985488010),(1305,8486367051903113371681),(1307,203426093613138),(1310,15717659162145441464860687),(1311,113811735699591),(1312,8855306451275415355536),(1313,12953518141),(1314,510087215757025898990520107142),(1315,824246153520488582),(1316,9187564043225508987080),(1317,136905372737756),(1319,66498742345067553988214924),(1320,100615985438854),(1321,118211594018951),(1322,132506655056073),(1323,114363102224523),(1324,136904701567177),(1325,132506990485703),(1327,1035937327380496551),(1328,972895730301067417),(1329,12322848430735546228806),(1330,1012735900909727103666564030482),(1331,130305953980587),(1332,132504104665233),(1333,118207567044679),(1335,199018182058061),(1336,36271648864101102147436584),(1337,70124486732194071539032209),(1338,15503794342),(1339,124524082079557739037982752),(1340,896317493198766215),(1341,132506252443860),(1343,1085481871217631337),(1344,132506252443863),(1345,132506654998729),(1346,203426094538802),(1348,38689205319407381120532512),(1349,203417436438547),(1350,1121502422705299632),(1351,10671570959),(1352,1044962119358202024),(1353,100616455241874),(1354,127005875232903),(1355,1121523315238314134),(1357,9187564032779745624237),(1358,136903762043084),(1359,136904701501641),(1361,136903761952921),(1362,136902151110809),(1363,136904768725208),(1364,1121528813870358744),(1365,136905372664009),(1367,136902151209113),(1368,162179173138438),(1369,16711819465),(1370,106115154387089),(1371,4722888954308798857278),(1372,111229698309274075916787783),(1373,16443482301),(1374,1121523865061089449),(1375,9187559539076260069576),(1376,132506990280785),(1377,10551960978765486727193),(1378,1121530462130856089),(1379,6494033123002691993736),(1380,127558852731087),(1381,134704403062968),(1382,8486479672687237652682),(1383,1121515068766748853),(1384,1121523865061097589),(1385,569510451233406288375803527206),(1386,1842034374364004401),(1387,12987016787981905813536),(1388,819750800968704143),(1389,136902151209143),(1391,1121528812595175628),(1392,91279507839656994017574926),(1393,6288294709540321106910483858055195),(1394,108207753123015370616922210),(1395,66498853124626031253307535),(1396,7379494858986439647366),(1397,199018181902347),(1398,127007486042247),(1400,8855401009271242760281),(1401,100067437764751),(1402,111225898316026437949849648),(1405,8117531279314249793682),(1407,136904298659993),(1408,576512433376804890),(1409,8892375600151817486536),(1410,136905372786886),(1411,1121520016837714127),(1412,8486331036855224877224),(1413,10671497355),(1414,136904768422068),(1415,101167351849095),(1416,1121523863249158325),(1417,100615985504398),(1418,113810125013137),(1419,12322888959833724805134),(1420,972895730904776839),(1421,716158662817693830),(1422,1013428126947156118),(1423,1116992773347090489),(1424,74960116147105199498666038),(1425,94018647244934),(1426,869290946491195534),(1427,968387729405624455),(1428,87421711769734),(1429,224852208476166),(1430,1747432393037717551),(1431,123709890822301),(1432,11806492703664101392409),(1433,19646963250823612227272719),(1434,792729752825897095),(1435,1085463728873414798),(1436,87421443268750),(1437,932356186829086859),(1438,8486322025257252274310),(1439,96218408665226),(1440,1085463728604979342),(1441,127558852403369),(1442,936862535235526815),(1443,74961702841851407526166680),(1444,123709823770769),(1445,106114684625049),(1446,106114214731921),(1448,106115020071065),(1450,1049465169229701254),(1451,1040428282691272873),(1452,66498447057536491931697290),(1453,106114617417881),(1454,106115288629401),(1455,1040448076048335047),(1456,67707852753721205614714937),(1457,96218677100583),(1459,7933036814230610911367),(1460,113811198722191),(1461,38689094494803559316799526),(1463,1080981022584717456),(1464,15975159617400802197518),(1465,14429708435),(1466,118208171425926),(1467,1035929631335964806),(1468,98416425255046),(1469,788212957448323207),(1470,7637740263872121651338),(1471,96218408771726),(1473,128107534688406),(1474,8486470661088258187398),(1475,113810125070475),(1476,824254948606820487),(1477,1040432681274695830),(1478,170428060852262),(1479,118208171458695),(1480,11806492703663765823505),(1482,136902151184556),(1483,118208171581587),(1484,8486326528305781686415),(1485,8523364149785366216838),(1486,15503319175),(1487,963870386017198219),(1488,12282224785),(1489,8486511180284925698087),(1490,136905372786854),(1491,101167352062118),(1492,123709555335325),(1493,123709555376335),(1494,1121520017039106255),(1495,136903963304031),(1496,1049465171377447046),(1497,12685041810),(1498,1035947225669755014),(1499,87421711663243),(1500,927828394320977935),(1501,13577312602188029632529),(1502,111225898279992691517685777),(1503,833262149673672846),(1504,87421443252359),(1505,100949106403997718168330257),(1506,927828395126538267),(1507,1080950782457413659),(1508,1008892084880662555),(1509,16107184193),(1510,7600923336362504347663),(1511,136903225057464),(1512,96217938968711),(1513,96217938993287),(1514,106115154436265),(1515,128104850071694),(1516,10671562899),(1517,96217938935951),(1519,69520060742900351029821599),(1520,972895730300797075),(1521,1040449175492542598),(1522,100616455315603),(1524,100615985512601),(1525,12416573609),(1526,788217356300238983),(1527,11437373169657520111647),(1528,1080977169931051089),(1532,1121528813467541680),(1535,1117015867252736089),(1536,1040449725315334291),(1537,1013422628717961364),(1538,968370137823658119),(1540,126456051818550),(1541,869298093920968847),(1542,136902151110825),(1543,6494042137350181625991),(1544,123709286916241),(1545,1040432681274704047),(1546,9187577558973266985127),(1547,9187559539074112323751),(1548,136905372336297),(1549,96768768704678),(1550,132506655137993),(1551,1085491220020134100),(1552,172627352502319),(1553,131957033476281),(1554,199018853187631),(1555,16644833409),(1556,1121502422369714342),(1557,3579091724402445123609),(1558,123155906789409),(1559,9150666051476381884584),(1560,103915929870504),(1561,100615985438855),(1562,1117024664621293736),(1563,1103483076057931942),(1564,96217938935942),(1565,7084252339176946802713),(1566,196819561537574),(1567,1013425378637856907),(1568,8597218685024632193230),(1569,86871887847449),(1570,1085473625149415592),(1571,101167352152230),(1572,132504104632497),(1573,819740897712529435),(1574,106114953126033),(1575,1013430877001801935),(1576,123709488234700),(1577,68009899714159784504950952),(1578,87421443301514),(1579,101716906598572),(1580,9187564045974489211056),(1581,851277098341736590),(1582,128106460790951),(1583,113259362132049),(1584,130303940485286),(1585,13208337187767973437478),(1586,6789226065278501249158),(1589,9187577550725185020087),(1590,9150670554525783654568),(1592,8855148803289835233310),(1594,16322417233370934451429382),(1595,136904298856652),(1597,69520208325863988520140968),(1598,126457662332999),(1599,136902151168176),(1600,869291496851218598),(1601,74962293209700666021634215),(1602,74962293160179764368638104),(1603,100615985537171),(1604,75264635363083714307678375),(1605,792729752087707787),(1607,96217939026059),(1608,196823789404263),(1609,968375087236792467),(1610,72542670471371699294421136),(1611,123709018439833),(1612,515043509754858295831762706571),(1613,1121530463808970936),(1614,869295894696362141),(1615,6789226074074862731402),(1616,824250001945411719),(1617,1040432681274720431),(1618,1612355194636263462),(1619,616566683636556808449707835536),(1620,136904701386921),(1621,8523364137141049614495),(1623,8486430115490425069607),(1628,36573585135079581041541152),(1629,792729753228730503),(1630,199027511091242),(1631,1085495067438088337),(1632,86441406191725022686732313),(1633,50179614501320403205255507223513284614),(1634,87421510344839),(1635,792320314938127972792055226400),(1636,96718788228420168440864793),(1637,8265069139324829949967),(1638,100949106403997718168084494),(1639,106115489980561),(1640,6789226074625692450975),(1641,1085463728873529489),(1642,106115489964177),(1643,7895918079570966880271),(1644,15975425339125202829350),(1646,828762947891437703),(1647,1040432681274515591),(1648,50180425800181033961131493015947657256),(1649,10847144907794660253719),(1650,9150666051475844939918),(1651,96217939001489),(1652,233653469462570),(1653,932341891634380939),(1654,1040449175492542607),(1655,824255500577259655),(1656,87421711687819),(1658,213857092198406),(1659,1121530462734844057),(1660,15503507561),(1661,9187564043776405405867),(1662,123705595469969),(1663,38689426680315922522431502),(1664,36574175430877293685628960),(1665,1035951623716331725),(1666,96768768688167),(1667,136902151151773),(1668,123709555376273),(1669,1751930493697449994),(1670,1013429227197423769),(1671,27717009502),(1672,1013430876934668495),(1673,162181455118376),(1674,123709823328401),(1675,576512433376911386),(1676,132506252452049),(1678,130304208887976),(1679,1918659564041710821382),(1680,136904298963161),(1681,136902151209141),(1682,10671595670),(1683,1121520017106133149),(1684,136904298856605),(1685,10671570967),(1686,1823983689688825871),(1687,132506252443793),(1689,1085495068646301872),(1690,10588710347877613125646),(1691,9187559539074112315559),(1692,824242854582894726),(1693,1612380482799722566),(1694,1639371844329496620),(1696,1950146059892555823),(1697,4722830405313277444138),(1699,103916131229862),(1700,15101198493),(1702,136904298954956),(1703,136904298954897),(1704,1121528813467705501),(1706,9150404801458388541468),(1707,96768164479022),(1708,14314966166514163875880),(1709,1121528813870096557),(1710,38689205287875036433350678),(1711,316941062728683098577054122001),(1712,5756032695184325312527),(1713,1121528812259319953),(1714,9150269686874108518416),(1715,86441664482162605235085337),(1716,824254950418817166),(1717,34155622684767196247613472),(1718,15680196381248863199246),(1719,8560329681782592356519),(1720,316946805790553200696800821280),(1721,9150404794861318774800),(1722,53174150319632040882461218977415028768),(1723,7600923328665922953231),(1725,8265136755452319170704),(1726,4178567614557488042317614990745622),(1727,435611611727694491975387501541289779003406),(1728,1121528813870317752),(1729,959353042628714636),(1730,6789217056979600720008),(1733,2068966728099994729561739118305286),(1735,995412625906122888),(1737,8006828266634064593036),(1738,9150512902143969075257),(1741,98967926169768),(1742,1612345848115945519),(1745,16107184225),(1746,702640708787593232),(1747,1121502422369706153),(1748,864774697848676383),(1750,15100747921),(1751,9150512885652569923662),(1752,1085473625686335656),(1753,136349643186265),(1755,117657945514073),(1757,136902151053457),(1758,711652313672720417),(1759,990911229328965786),(1762,869295895233265820),(1763,1013430876733259930),(1766,132506252443801),(1767,75264487577461391785001104)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready0 : fits4 (runProg 6 (evenMask 217) (s2394387,get4 s2394387 0) prog0).1 delta0 = true := by rfl
set_option maxRecDepth 65536 in
private def bank0 : Store4 := carry4 6 s2394387 delta0
set_option maxRecDepth 65536 in
private def prog1 : Prog := (q (q (q (q (q (q (q (q (q (w 0xf242a187f9175d 0x4dc05181aa8793 0x5841718100882b 0x24fc379454382b6) (w 0x18fe1e4863e8aa7 0x1f1a339c9450f05 0x94c15d46f38c36 0x8c00f84d28ff3)) (q (w 0x6ec0d8872090a7 0x238603d873690c7 0x36f43a287870ed5 0x23c651687a28f0f) (w 0x1d4c39f81ad0ec9 0x24a60db87389227 0x74c3a281cd0e5d 0x24fe1588c0c83a7))) (q (q (w 0x19a61e481e90cd1 0x24fc45c8d0703b9 0x25162cd8abc9283 0x1ac24acc24d0471) (w 0x261c60646b18676 0x1bcc3e44345868a 0x2d345a881dc92bf 0x24a60d8892892cb)) (q (w 0x19424bfc29f1819 0x11dc2ad46518686 0x261e1e1880e9307 0x1e5c3ab81b10ed5) (w 0x21b40cd48d391a6 0xc7c316486d8792 0x74c3508796932f 0x1a86404879a83a7)))) (q (q (q (w 0x187e3e4861f0f3d 0x24a439d81c30e9d 0x6c43cf48099226 0xddc66349138ebe) (w 0x1cc40f487269253 0x26961008b34933b 0x285a4d4cbcb0f3d 0x7a43c649b18376)) (q (w 0x368c3de49fb8f7e 0x288e259898493fb 0x28963a781c70e45 0x28b63dd81bf0ee1) (w 0x66a431c8631449 0xf240cf419b8792 0x12f61e484bc833f 0x15322a8c3c90aa1))) (q (q (w 0xf240ce454d8792 0x6861e481a0833b 0x152a2a7c3c90a9d 0xf24260454b8792) (w 0x130e1e484c28983 0x205a25fc3c9097d 0xf2421548178792 0x10b61e4842c8857)) (q (w 0x10ba214c3c90851 0xf2446c442f8792 0x1f761e487dc91b3 0x26da439c3c910e5) (w 0xf244d549b78792 0x27461e489d09357 0x27a234ec3c90d39 0xf243f349e98792))))) (q (q (q (q (w 0x195e1e486568fcf 0x1c5238bc3c90e2d 0xf2440247158792 0x18661e48618900b) (w 0x279a512c3c914c9 0xf2451549e78792 0x1de1e480769457 0x286251ac3c914c5)) (q (w 0xf246874a198792 0x1fae1e487ea9473 0x2ada3f8c3c90fe1 0xf246154a3b8792) (w 0x29761e48a88949b 0x2b0a4f2c3c913c9 0xf241ba4a638792 0x29961e48cb886eb))) (q (q (w 0x24e23a1c3c90e85 0xf2438849398792 0x29b61e48d428e23 0x33fa53ec3c916d5) (w 0xf244244a878792 0x2a261e48b009093 0x340254cc3c91abd 0xf246b54aa18792)) (q (w 0x2ade1e48d16955b 0x72369c3c90da5 0xf2430b401d8792 0x20861e488208c2f) (w 0xc123ffc3c90ffd 0xf246b343058792 0x202e1e4880a957b 0x2ea561c3c91af9)))) (q (q (q (w 0xf2406f40bb8792 0x238e1e488e281bf 0x10c2569c3c915a5 0xf246b844318792) (w 0x170e1e485c295bb 0x1e021e4c3c91159 0xcfc56748ad84f2 0x2bbe36384c0959f)) (q (w 0x151e38785470ec5 0x13d423485fd1599 0x29e60148a78959b 0x1ca2438c1b510e1) (w 0x31ec3f94af7836a 0x2bf64be855495f3 0x3532580c0210411 0x11d623a846f12fa))) (q (q (w 0x257459acaab15f9 0x335c396447588ea 0x2d3e03d819e92bb 0x172c2e4824914e1) (w 0x263e4c7842c96a7 0x28146c082e50951 0x2dae02f818896cb 0x139627284e90d4d)) (q (w 0xc3c13f8c130f01 0xe4c494839116db 0x92e1258ca69703 0x2e4e1978c370c15) (w 0x269614d89a517c5 0x7fc074824b1189 0x2e44323819c8497 0x23421e464782ce)))))) (q (q (q (q (q (w 0x2f2e20f855a975f 0x1242164c2c91925 0x103c2e444918266 0x113c36886ef0a9e) (w 0x2c6609d8b1897bb 0x19a5f3c0870859 0x30415d40678b72 0x2fce264860e8b73)) (q (w 0x6725c1cb830b3d 0x4143184bf582ce 0x2fee10f885897ef 0x2ff603c8d35033d) (w 0x301e0018007027d 0x36624c80d90d3d 0x90a34fc20f04cd 0x34c0238015041e))) (q (q (w 0x67c0ce826b04d2 0x11e16984670cda 0x7ec2c8833714e5 0x284c12a89c08487) (w 0x14384894e84ab 0x164610b8a70866f 0xe4a34fc69f19c1 0x11e34d8395008e)) (q (w 0x1c2634d866d1afd 0x137c40288430a95 0x3040c8454b8c3a 0x253e23386568183) (w 0x6040ad41a18342 0x1c64541818aae 0x29ce34d86569427 0x279a556c3771559)))) (q (q (q (w 0x1c4c2164c2b8466 0x1f3a389c4490aa2 0x1cfa1bec37d0512 0x37c3ce47cf836a) (w 0x10ec037805c986f 0x319e1d4849480df 0x187a634c1ff0aed 0x11bc2ac89a71a42)) (q (w 0x269c4d4861f12ea 0x11bc59a89a688df 0x269a30fc61f1352 0x1e024d4c9a91a32) (w 0x26a42ab4b3584d6 0x11be30f89a708de 0xb844d6824d03b9 0x27c02e461f8c16))) (q (q (w 0x269e1ff89db14ae 0x1992437c86f097d 0x199630a81e9058a 0x1cd2339cb1f0ce5) (w 0x30442ac49a9850a 0x276e6208606935b 0xd6a53bc63f14ed 0x1c0c3ab484d909a)) (q (w 0xe42637c46f0f2e 0x146504a7394e6 0x172c31f86ee98e7 0x229e4538a0098f3) (w 0x17ea63dcd950f25 0x17ee30c8a770c72 0x26ba645c1b511b1 0x1b1c2614c8d836e))))) (q (q (q (q (w 0x32860d887549927 0x1c52653c28714ed 0xeb42ba46358c6a 0x32c62378710995b) (w 0x25f2659c6b30c31 0x2cbc6e64cb588ee 0x4a441f4cb79072 0x2e46c940338066)) (q (w 0x40625a81008173 0x1862170c2e11621 0x2c0413b483f8dce 0xfec5af4b0184f2) (w 0x2c46230843b087a 0x329a5afc5071305 0x11242a84ca78c46 0x1b7e10a86de9973))) (q (q (w 0x1f9a178c2f10b15 0x8bc482458b8636 0x6741ad8043001e 0x212c402863b1456) (w 0x1a9a021c0dd0e2a 0x271a1adc4d909ba 0x366a4e3c6950e0a 0xe7c1ce821f843e)) (q (w 0x253e4a7819c998f 0xe1c0e383651961 0x335e20f85589963 0xec4577caef1009) (w 0x315662a81a499b7 0x104a5c7c0a1171d 0xf7e21d843d07be 0x156c4be850512bd)))) (q (q (q (w 0x33ce2208ce18ab2 0x1ee267fc99f08dd 0x136c0a44cf399e6 0x25f44fa41498216) (w 0x3406282855a89b7 0x343e06e81b10e05 0x1c5268bcb9d1189 0x322268dc46f01ba)) (q (w 0x23aa698c9b313ae 0x20fc2d74d3587be 0x11bc53b87648b5f 0x19b432b483f81ba) (w 0x2d7c4ad4d3f84d6 0x1e5a4adc8eb1a2a 0x9644df4d439b52 0x27c64f8865684b3))) (q (q (w 0x1cd26a2c2c513cd 0x245a6a5c71f0636 0x138c08684c10dea 0x12161f284848deb) (w 0x7646a9c3eb0b3d 0x191a6afc9b30c12 0x347c0ce464781ba 0x454188831306c6)) (q (w 0x236453b871108ce 0x359e1c3846f0cae 0x342c1ac83610c59 0x33d46ac43598332) (w 0xafc1ac8a2b0d3a 0xe1c23786570c7a 0xc4c0408085057f 0xe4c1ca8d6706c6))))))) (q (q (q (q (q (q (w 0xe1c237863f0d2a 0x105e208841686b3 0x34e2369c0790da5 0x165c1f84d0b8252) (w 0x34e63e5841e8b2f 0x350a6acc29d03b9 0x27543a2876b036e 0x350e2af87b693ab)) (q (w 0x1eaa6b3c4e10e3d 0x1f1c3a687370e32 0x2cbc5108d4c8e33 0x1cc466d872c9ad7) (w 0x11bc06e88048e5b 0x2bc657887b89ae3 0x35e63e382870f3d 0x1ee26becaad0edd))) (q (q (w 0x1daa1a6cbf1069a 0x2fd43b94bf19456 0xaf44f24d7f8ebe 0x10b26c3c1030612) (w 0x14243074d89889a 0x2e7459f4d8d8676 0x36460ff8be30006 0x6826c9c2a50741)) (q (w 0x266c41b41a181ba 0x92c2d1499b814e 0x183a125c1ff08fa 0xc02c4d9592ea) (w 0xcd40ff8d3080b3 0x25ac56d4d318176 0x2ec19a8d311b2f 0x7741288ada9a63)))) (q (q (q (w 0x2ea6ccc0bb0432 0x36641d04d9f98fe 0x2ea6ccc0bb066a 0x31e26d0c1d91b9e) (w 0x15e42b6843d0882 0x2b6c4c882e104fe 0x34d45a44da98176 0x36a43dc8d3588d6)) (q (w 0x36640ec82071b42 0x36660128781003a 0x29026d0c3351365 0x36826d4c33503f6) (w 0x36a443b8c1505d2 0x2362181c303066a 0x1d143b58757035a 0x24209811f0ab2))) (q (q (w 0x15b44c880bd086e 0xb841b58a1d07d6 0x740ec820705d2 0x1c401281030f02) (w 0xc0c56d808d012e 0xe8205ec0bb1b32 0x2f443bcab51862 0x2ec19a830315b6)) (q (w 0xc0e19a8d96817b 0x367a05ec0bd0176 0x34dc0fd81dd04a2 0xc241858adb05b6) (w 0x2f605e80bb066a 0x34de1d082191481 0x22fe2358a0f117d 0xe8455a82db1861))))) (q (q (q (q (w 0x2b6a507c33515b6 0x2ec6988335192a 0x31ac29889b49863 0x2ad412881dd05d2) (w 0x1e8c6188adb0742 0x34c43c0801d017a 0x2f606e80bb066a 0x1414170856d117d)) (q (w 0xe84475887705fe 0x30a419a8d9315b6 0x283c05e87ab13fa 0x34da17fc0bd12be) (w 0xbfc5d3833103ea 0x257c05e48778662 0xcd44eb8c14817b 0x2e4c16f8d5e917f))) (q (q (w 0xcd46d088bf1852 0x304c4608ada917f 0xcd45208335117e 0x2f617f8877017a) (w 0x774064c32b0191 0x20c42ac841f055a 0x2f41818c2708d2 0x32462283a085ff)) (q (w 0x2f417f80bb066a 0x107e6ad81dc85ff 0x2a340ee8d5b15f1 0xe8243bcc45066a) (w 0xcd443b8adb0572 0x8407089e090ef 0x11a4418855907be 0x22fe43b80bb184e)))) (q (q (q (w 0x10f401087e3040d 0x11a445f8d330d26 0xbfc43b80bb184e 0x297c50342ff817a) (w 0x35944ae4207840e 0x309c05d487780f2 0x2f442282fe917f 0x1b4e0b386d285ff)) (q (w 0x28aa17fc2ff0f55 0x236c49e48c19b0e 0x7fc4c585a10a32 0xcd469988cb0d26) (w 0xa9c195833103ba 0xe8419a80bb184e 0x2f417f82a70f56 0xbfe2b68a08817b))) (q (q (w 0x2492195c4870979 0xcc600188151462 0x2482349c7ed0ecd 0x15323f6c0a5078e) (w 0x2ebc45e454d89be 0xabc1a18398917b 0x1d940d78728855f 0x3402465c8630ea6)) (q (w 0x6b455e48db88c6 0x22661968898835b 0x24a2492c0051709 0xacc12149298c46) (w 0xace5ca846e8487 0x3232400c3811001 0x3745fa495d86f2 0x28263108cb8940f)))))) (q (q (q (q (q (w 0x261a06fc61d01bd 0x18845ee461d874a 0x1c0e06e8702930f 0x21b2507c0dd15a5) (w 0xe145fe43838706 0x21b62378c36870b 0x32c2075c0eb09a1 0x6c43234a8d81ba)) (q (w 0x2ad606e86568c8f 0x21da37ac31b0de9 0xc45e48778326 0x9b606e826c917b) (w 0x35d2311c6231701 0x18942e14abd86ee 0x185e37986168b87 0x1c22023c379008d))) (q (q (w 0x704016437786ee 0xde6159895e805b 0x208206fc5f501bd 0x11bc507461b8c36) (w 0x19a61c086688c4b 0x3aa379c6210e25 0x188456e40e381c6 0xcde099833681d7)) (q (w 0xda211c0dd0845 0x17d430b403782ea 0x18862c688ec8c2f 0x1d8a384c12317d9) (w 0x276442747138ffa 0x1ff41cb85da8ffb 0x307412c855b07d6 0x2ec4af825b117e)))) (q (q (q (w 0x176e6d8895e84b3 0x3464299825b04b2 0x257c298852f0756 0x211a12cc8bf0176) (w 0x964153897d1a72 0x96645f80bb12be 0x9741cb89dd0ff9 0x17542958c6d03ba)) (q (w 0x9644d085a10bb6 0x2a545228be284b7 0x1e0411986cf0ee6 0x77445c8d910ebe) (w 0x17443a683a11322 0x2804280847b06be 0x29ec2ac85db0f6a 0x96405e84251502))) (q (q (w 0x2ec4af88fb183a 0x22fc12c8557117e 0x2ec4af884504b6 0x1be41cf40bb917e) (w 0xf8417f42598532 0xbfe470877284b7 0x322427f8c5319c1 0x76406482e9143a)) (q (w 0xe8467f89fd109e 0x2ec19a817b15b6 0x7744ee875e872f 0xcd41d08cff0432) (w 0x1302280c3970176 0x1f463e850f10f6 0x109439b87b50f86 0x1d7c4ee8c468a57))))) (q (q (q (q (w 0x2ec19a8501072e 0x140606584be872f 0x2bbc30c84270de1 0x27bc6298c988bab) (w 0x21c2ea8769034e 0x9fc45b839700e2 0x40c1f580bd0af2 0x13d426b82db0612)) (q (w 0x3224520878109fe 0x287417080c9182a 0xe8412881dd05d2 0x34fc05d8adb066a) (w 0x77c1748c890f02 0x2b6c12881dd0192 0x2ec19a83a104fe 0x10844c945d5872e))) (q (q (w 0x26b44f78c5312ea 0xb841f588b70ec2 0x7741748a1d09fe 0x2b6c19a83a104a2) (w 0x8c428044218176 0x29f41d983af0d8e 0x1ec42018aef100a 0x290421085d50756)) (q (w 0x135c27a84ff0f02 0x305464483eb0206 0xb840ef8309143a 0x77406482db05d2) (w 0x94413f8397017a 0x2ec56d83350742 0x2ec19a83a11b4e 0x3265878b3e817b)))) (q (q (q (w 0x763c0801d0f79 0x2de216dc0bd072e 0x7fc6518b8b0192 0x1822064c0bb066a) (w 0x2f5416f8b931aa6 0xb6c06483351366 0x305a1d7c0bb1852 0x32419a8c1513ae)) (q (w 0x32616d83af0176 0x143a16dcdb70fd5 0xc0c05d43af9966 0x864174887c8767) (w 0xc60a89e104e6 0xcd456d83a10606 0x72064c0c90176 0xe5c06483b303fe))) (q (q (w 0x356c310401d817a 0x32663f80ba817b 0xac40ee82b915b5 0x32405d801d055a) (w 0x2ee142872e803b 0x1d12064cc5f0fd5 0x1a7210cc1b31206 0x1d143dd831b0212)) (q (w 0xd7c0c542738ed6 0x2d0c1118b568317 0x9ce13987888573 0xc0e00280070155) (w 0x1dc219aca2d0f39 0xc5c3e243978e26 0x1c8a1d9c78d0f36 0x3c2210c76f0526)))))))) (q (q (q (q (q (q (q (w 0x332c3b540f18242 0x1ea46d789d289ff 0x14063d287a70e82 0x35622eac4eb0e7d) (w 0xec425e45db8546 0x1e1c5a889ce8c43 0x21a40bc8b7a8de3 0x1be605381a70352)) (q (w 0x1c4e25687cb1605 0x1d5c3cb81c70e5d 0x11243c941cb8396 0x1c421747618f36) (w 0x1ec62568a228ed3 0x1ff609180190351 0x1efa410c5791a75 0x1c42422c7a71092))) (q (q (w 0xc943b848478efa 0xa840ee48498e76 0x11dc6b542a18536 0x2d7c20944779a52) (w 0x213e01788eb1a2a 0x27ca43dcb5f1119 0x21f65108c5112e2 0x1c4245bcacd15f9)) (q (w 0x1c4c55448bf8842 0x142447548e18b1a 0x33da481c8631012 0x17442cf49938676) (w 0x2bd43ce43e787ce 0x26b6237879b0f32 0x56a36cc3b10db1 0x1e4a4d9c16105c6)))) (q (q (q (w 0x2a324e9c75506ca 0x138c4e349d7850a 0x27761198a8893b3 0x193c39981bb008d) (w 0x1d924f0c79b08de 0x22fe06e846f117e 0x27ce3c98cc10e7d 0x6c63b781b10eb5)) (q (w 0x337a349c6930f25 0x13742944a0f8676 0x27aa2a7c54f0fc2 0x10342d44a1d9556) (w 0x83c2b34405880a 0x106c4e0440d842e 0x70c3ab441b904e 0x209e26f87ea8acf))) (q (q (w 0x112c03d8d6d0c99 0x8cc4004a21969e 0x28b659785589447 0x334c5e9811d1645) (w 0x10ba522c7ad19ce 0x243440a442f8d6a 0x2c6c0d24ad38396 0x8a611483ee95b7)) (q (w 0x1e6c39981bb0edd 0x1ca465b87ce87df 0x6ec65b871e8f9f 0x9ea3e7c7cf036e) (w 0x73c3f54add9906 0x33144864af58896 0x743cf4af982e2 0x7451f89d495fb))))) (q (q (q (q (w 0x2c6e03c80469607 0x2c6a38ec07f0e39 0x12940ad4b1b850a 0x16841f588309647) (w 0x7419843eb8b3a 0x1ccc03c876e8663 0x2d0e3be8a768b43 0x2d5e05280031711)) (q (w 0x33725bccb1b0cad 0x12dc1d54b7b8676 0x2a8c0af8bcf0c16 0xcec09482071242) (w 0x7e4101802116ae 0x6e5bd801b0052 0x2cb43b78cf512b9 0xa1c3a48b311866))) (q (q (w 0x2d0c53b863b0d36 0x742378d710cae 0xc3c010c7810016 0x81e53c843c8407) (w 0x30524aeccf5135d 0x28c09a8c731266 0xd8c316895d0ed6 0x1ee45988321155a)) (q (w 0x7423780dd0e8a 0x110416d43218016 0x6c0518a79087a 0x24ce06e801d08de) (w 0x1a9c515871d008d 0x2bc427089870e76 0x18fc32b84d909ba 0x1fac22082068e3b)))) (q (q (q (w 0x81e00e846f01ba 0x261c39d8b2b06b5 0x18fc57884e10e3a 0x1c7458782068e3b) (w 0x2c00e846f0712 0x2d5c3c087b515fa 0x81e499801b01ba 0xa045988d1f135d)) (q (w 0x1c443a4876f0506 0x81c32b869b155a 0x2c01083211266 0x18ec00d87b515fa) (w 0x1a6c5ab87811ae2 0x37400e846f0cae 0x6c3da8afd0406 0x2c62010c0dd16ae))) (q (q (w 0x33bc3be420389ea 0x21ec404420784fe 0x374464846f0726 0xc862358d4908d6) (w 0x1c762aa85fd13d9 0x21ee42b845d1a99 0x14cc46488630725 0x1a6c190887b0e3a)) (q (w 0x11bc57e8a3f0cae 0x27b2190c0dd003a 0x1df21c9c5590a32 0xe4c2358207014a) (w 0x2b7a103cafd0642 0x2b3449e8d030a5e 0x80e5768203040e 0x81e3e1823314d9)))))) (q (q (q (q (q (w 0x81a190c01f121d 0x27b41f9801d08de 0x3745ab878115da 0x117c54e8b18840f) (w 0x36dc3de4393840e 0x1c743f587bc8e3b 0x11041c9801b1606 0x7423780dd040e)) (q (w 0x25244f642078406 0x13e409d89730882 0x81c10180211632 0x11bc06e87eb15da) (w 0x8458c84d7003a 0xe4e57682070406 0x2d9a38ec13b164d 0x4ec4b9846107f6))) (q (q (w 0x237209dcb19153a 0x80c58c83c7040e 0x11bc55a477d8276 0x28c3b58b1b003a) (w 0x11bc09d872f0efa 0x1e041018393003a 0x81c101802116ae 0x2c0a010cafd15da)) (q (w 0x6e10180210036 0x203c230841716cd 0x25cc0188093078e 0xcb46c240218252) (w 0x56c25680c08277 0x944063846101f2 0x1432060cac700d2 0xd401580f9077e)))) (q (q (q (w 0x3040ee81f90066 0x8451f88d30276 0x7419880930062 0x2c8a010c1290036) (w 0x8458140338956 0xc5aa80e88043 0x2c04126823d11da 0xd644f82a71832)) (q (w 0x156a060ca5f09a5 0x202427b88cb0586 0x74404812d11a6 0x20244ad88d28277) (w 0x80e00e81f99196 0x2992103c1d912d9 0xcc614380dd0bf6 0x89e2b882270b45))) (q (q (w 0x155a1c9c1291049 0xeaa1dfc5591a1a 0x13d42ad44179242 0x14364a989ea895b) (w 0x105a3bec2930e6d 0x2a545f14417878a 0x1abc5de480f83fe 0x66c03a8cf48d5f)) (q (w 0x52a03ac0dd033e 0x347a016c02d093a 0x4241c2414b9662 0x12766918cc6870b) (w 0xed2412c5091185 0x25f46e643b586be 0x5c441948399072 0x182c07188d490c7))))) (q (q (q (q (w 0x20c2071cd810fe6 0x2f2c2ac487b99ae 0x28ac1a882f691bb 0x243e32b867d0212) (w 0x156a490c26f11d9 0x75c3f443df87be 0x9542c688a68fd3 0x24f616c88809267)) (q (w 0x13924a4c1251715 0x163467d495397ee 0x7f40ff80de92bb 0x9ec62e843c92db) (w 0xd4434e49738bb2 0xe1c2378a2b14e6 0x297e0da819e935f 0x89c63484330bad))) (q (q (w 0x10b255acc1303fe 0x1e4c30c86b31582 0x3742378227156a 0x1c463483ad03fe) (w 0x2ad600e87771826 0x1ddc0ff889b17c5 0x42c52f4ac1803a 0x23d439487650f2a)) (q (w 0x119c5608099014e 0xcec302873f0cae 0x7fc06e846f156a 0x304c5ce80711056) (w 0x3184004801d0eee 0x7fc1388053173a 0x2e4a138c01d0eee 0x273663481ff139a)))) (q (q (q (w 0x1e5457784d71725 0x37423789cd11ea 0x1ddc0ff8c69075a 0x2d3a4e6c103003a) (w 0x1d9439f8a5f836a 0x195c40d812d08ce 0x1ca44d3879317c6 0x27342d182a90ba2)) (q (w 0x15c0278a930206 0x2cfc6cd8003000e 0x11bc23e827104f6 0x1ddc41581ff01ba) (w 0x26457b4271803a 0x1f3c3c349a791b2 0x1d9454c812d0276 0x27c04d879317c6))) (q (q (w 0x345c46280dd08de 0x168c15487290206 0x7fc13882770572 0x21c209dc01d0eee) (w 0x1e5439f876509c6 0x24099811f025e 0x168c15487290276 0x31a41d680dd0f3a)) (q (w 0x345c15c81ff04ee 0x1ddc13888c500e2 0x269c3b2413b803a 0x47c0978be30e7e) (w 0x7406e846f0266 0x21c6081807103fe 0x1ca4357c6af1b11 0x2404f808b0f26))))))) (q (q (q (q (q (q (w 0x4ec2fa882d10e2 0x15e42b0846f05de 0x345c63483ad1056 0x9dc13f88c500e2) (w 0x743bb81ff04e2 0x1e540858c8a8277 0x1e4c05388f50eca 0x1ca419d873f0d5e)) (q (w 0x176c14d879b044e 0x2e2c44082d903ba 0xae4038827f0276 0xeb413888c504ee) (w 0x11bc4158c690af2 0x743bb81ff01ba 0x89e32788108277 0x1c7a138c48f0a19))) (q (q (w 0x2aac45b42b9850a 0x1ec4c78b4e85b3 0x176e20c87788a1b 0xd5a357c98312f9) (w 0x32fa33ccb8d0cf2 0xe3453e47958552 0x2e5c004482d9512 0x291a438ccf10fee)) (q (w 0x97c1ab48819866 0xe341c782c5171a 0x2c2c3fb8b74871b 0x1c9c03d8784916f) (w 0x1cd40de87ba9307 0x112c360498f8ee2 0xc5f146c18762 0x35840b38a2a934f)))) (q (q (q (w 0x7c05649cd91b2 0x740d281a7173e 0x2b065d687aa956b 0x1e34399807d1089) (w 0x4343a64845884a 0x743da852b0f22 0x33cc422452b88de 0x11bc00e87b50a56)) (q (w 0x18441f3855a8a57 0x11bc1ce83a11576 0x2aee00e8790908b 0x740a64ac788de) (w 0x2bde1f9843e95e3 0x1f4e40087d31b39 0x1b4a581c1090e99 0x208c26846d3835e))) (q (q (w 0x11bc47d841e9047 0x28bc5c6441f984e 0x1a2442d86371002 0x11bc16283570d16) (w 0x2b1c119868983d2 0xb8420f468b86be 0x309c34587c30b1a 0x18242f38664883f)) (q (w 0x97457887c30abe 0x309c19f839b04fe 0x8cc563846f083e 0x19942bc87d28ccb) (w 0xe6c13f8af10f86 0x309c119825d067e 0x199620f846f158e 0xab41cd830f0ce9))))) (q (q (q (q (w 0x24fc0a681dd0f86 0x2b1c2df825d003a 0x107c2378c270bea 0x213453142ad8cca) (w 0x11d4156441f82ce 0x19d641c877a8ccb 0x19d23e9c46910f5 0x23ec365846f003a)) (q (w 0x11bc34586650f86 0xe7c2374675855a 0x10ea33ac6750d17 0x27242ac484d88d2) (w 0x1ed243dc46907d6 0x15645408441162e 0x1ed42af868e91f7 0x23ec68c853118a2))) (q (q (w 0x1ad443d87ab00fa 0x2004333866b0db6 0xab413f82b10f86 0xad439b8ac70466) (w 0x1996332846f0cea 0x25f42ac85d11521 0x19d4158825d003a 0xab43328c1d08de)) (q (w 0x156c2ed8556855b 0x19966b785708bb7 0xdb43af841f0e99 0x2a941cf81dd06be) (w 0x8cc2378991181a 0x107e1568ac712be 0x1c40438d350f55 0xde41ce835f0d0e)))) (q (q (q (w 0x59c36987370556 0x27f4119846f0c2a 0x199e20f827f055a 0x29021c2c1b50709) (w 0x19ae28483471186 0x327233ac4770e6d 0x36ec155868786f2 0x1d32347c95f08de)) (q (w 0x1a3c39b83850cd6 0x107c13f86670ebe 0x257c119825d08de 0xe1615689fd158e) (w 0x155c30885390be5 0x107e23783a10446 0x13d458381711569 0x29046948825083e))) (q (q (w 0x341c05989fd04ba 0xab44af83850ee6 0x14cc4a8441f88de 0xde41b6839f04a6) (w 0xe143b9846f083e 0x14aa1c2c2ad13fa 0x11bc00e827f0cca 0x107e1568da304ba)) (q (w 0xd7c50086890f85 0x2c1c560841f0d16 0x156426b84f50c0a 0x2b1c11989a10aae) (w 0x257c1a380b313fa 0x1de220fc2ad08de 0x257c4cc855b10ae 0x348415680b313fa)))))) (q (q (q (q (q (w 0x107c156895f13fa 0x33fc1c28dc4883f 0x97420f8a4103b2 0xe16156846f0166) (w 0x257c20fcd211a9d 0xab41c2873713fa 0x7741ce82e90c16 0xab44af846f06f2)) (q (w 0x95c65a891a8a57 0x33fc66a82ab068e 0x1cdc2378d4f0a56 0xab44fe895f070a) (w 0x11bc1c287371b76 0x33fa12bc2ad12be 0x11bc00e81dd0696 0xab608c87b48557))) (q (q (w 0x143a1c2c1671141 0x2fac1d0450f80f6 0x95c3c0895f054e 0x2644155452b88de) (w 0x95c3c0895f054e 0x309c41c852b08de 0x11bc55282ab92be 0xb9c5e987748a57)) (q (w 0x1dcc0ee8509155e 0xa7c14c82a513fa 0x1e041a3852b054e 0x14ae155846f04ae) (w 0xe74174860b0555 0x39429242e988de 0x5dc2ac81a50822 0x14144ba8bdb12fa)))) (q (q (q (w 0xa640ee837905d2 0x1e0415389fd053e 0x14e6155846f04ae 0x6a40a0802504f9) (w 0xde417484f50a72 0xa644fe877303ba 0x1e0400e82a7053e 0x14ac155846f04ae)) (q (w 0x14e612b88ac8283 0x25d425f84030059 0x7044fe82ab09ae 0x19ec2ed86c70c8a) (w 0x2b1c15581df05f2 0x25439b875f13fa 0x9dc30a82570f02 0x224c08181310f6a))) (q (q (w 0x243d7823f061e 0xde429c80a10136 0x11bc12b87810742 0x28404d8009114a) (w 0x1e043a687730a72 0xb60a0852b04ae 0x2e5404dcd5b1601 0x741d0839f127e)) (q (w 0xb40a082ab08de 0xaca016c2570f02 0xe841cf893f0136 0x11bc15382ab003a) (w 0xe0a04dc2570f02 0x1d7c43c81671a0a 0xc3c1bc8b030f5e 0x95c3c083a1154a))))) (q (q (q (q (w 0xb40c982ab08de 0x1d7a098c09b158e 0xe741af836b070a 0xa640ee8379158e) (w 0x95c3c08131053e 0x27f428484f50e1e 0x7401682ab0136 0x2b2a0a0c1df08de)) (q (w 0xde40a0860b159e 0xa7c04d829903ba 0x95c3c0846f0262 0x5243da41418556) (w 0x1c64228817d11ea 0x342d380b7016a 0x196438081f10bda 0xd9c31681d50c66))) (q (q (w 0x59c451835d1162 0xb3c13f82ab0bea 0x158414f829903ba 0xb140a0827d00e2) (w 0x1cdc3a681b5158e 0x1e042378131054a 0xb404d861504ae 0x26c14c8686801b)) (q (w 0x1e042378131053e 0x83c00640b584ae 0x241c162887305f6 0x190432586370c86) (w 0x228c1af8aaf0c9a 0x1c450386491096 0x1cdc0d7814104fa 0x59c5638131054a)))) (q (q (q (w 0xaac01680b50ebe 0x11bc30a82570f02 0x228c1af8aaf1606 0x281c0b386491096) (w 0x1d7c0d78ac70556 0x4c41528737016a 0x50413e8071005a 0x3612b878108de)) (q (w 0x167c14c82e103b9 0xa7c15589fd0a0a 0x95c3c0846f0262 0xde41ce809b001a) (w 0x1e0423781310532 0xaaa016c09b04ae 0x4c414c83790c1e 0x26c12b878108de))) (q (q (w 0x21142ae40b5805a 0x3401680b507ce 0x4c414f829906f2 0x95c3c0809b13fa) (w 0x366a006c2ab08de 0xde41d0829f05d2 0x11bc12b8781049a 0x1274006402d801a)) (q (w 0xb623782ab005a 0xe841cf824d1729 0x11bc153800d0556 0xb601682570f02) (w 0x9341278c59113d 0xaac12b878108de 0x11ba04dc02d001a 0x2f401a40b58742))))))))) (q (q (q (q (q (q (q (q (w 0x26c159839b003a 0xaac23782570f02 0xcfc1268cc6806b 0x11bc01a80b506f2) (w 0x1dca01ac00d0556 0x1d7c36789150b4a 0x8b41ce835f06d6 0xde4006829f03ba)) (q (w 0x1d3427a87b50532 0xaac01689fd0a12 0x95c3c08035054e 0xa9439a400d88de) (w 0x1d94210883e805b 0x26e2f882ec806b 0x1e6c35081b10e21 0x32843c940b5801a))) (q (q (w 0x34043894e816f 0x4c60068804817b 0x1c7a0a0c00d18f1 0x1cea0a4c723036e) (w 0x5260a481cd0376 0x1861ff853700c1 0x3514162826513e1 0x32ba0bec00d0702)) (q (w 0x1e4211fc99d00fa 0x6a40b2810302fa 0x95e00e8071034e 0x95c3d580870ee5) (w 0x996006839484af 0x1802155c00d0aa1 0x3430142b3801a 0xba600685fe859f)))) (q (q (q (w 0x1712176c00d0b91 0x341c8433f801a 0xdae00685ca86cf 0x23621bcc00d1081) (w 0x343ee4381801a 0xe1600689b68707 0x27a21c8c00d0d39 0x3436a4395801a)) (q (w 0x1086006863e87cf 0x195a228c00d0fcd 0x3438b446f801a 0x14ae0068714893b) (w 0x279a29cc00d0c31 0x345154551801a 0x17160068a388b4f 0x1faa2e4c00d1661))) (q (q (w 0x345c845cb801a 0x17fe00687f08be3 0x2ef2300c00d1475 0x3452e4603801a) (w 0x185600689e48c23 0x24e230cc00d1991 0x34388463f801a 0x190e0068a6c8c83)) (q (w 0x2a1a322c00d14f9 0x344fb4649801a 0x19360068a888c97 0x2a6232bc00d1ab9) (w 0x3429e4665801a 0x199e0068ab68a7b 0x202a335c00d0ffd 0x345614687801a))))) (q (q (q (q (w 0x1a2e00688e28d13 0x19a2218c00d0861 0x340234669801a 0x1a3e0068b52808f) (w 0xdda34ec00d14ed 0x346874377801a 0x191e00686468d9f 0x10a369c00d1a89)) (q (w 0x343814043801a 0x1c0e0068abc8dab 0x336a2fdc00d0bf5 0x342d7470f801a) (w 0x1536006854c8b5f 0x2fc20d0c00d0341 0x345774711801a 0x1c5e006872c8e2b))) (q (q (w 0xb6a38cc00d1181 0x3406442db801a 0x18d600686348193 0x211a1d7c00d075d) (w 0x34539472d801a 0x1de60068c2a8eeb 0x9ca2c5c00d0b15 0x342a74273801a)) (q (w 0x1f760068b788a9f 0xcc23f3c00d13b9 0x340a54331801a 0x1fae0068af48297) (w 0x209a3f8c00d121d 0x3441647ff801a 0x1b0600686c09003 0x2cd2006c00d1399)))) (q (q (q (w 0x35cc39447258e4a 0x202e5dc8908900b 0x1ac409684fd1045 0x72a358c33b110e) (w 0x6a40d2809702da 0x208e0eb88ee82db 0x176a412cdb30f79 0x18443de45db89ea)) (q (w 0x183626b860c904f 0x20b6602889d0011 0x33a241fc2c50721 0x23b2420c5390abe) (w 0x7415380e916aa 0x157c3e148458006 0x14e437385ab108f 0x21ce11685b101ba))) (q (q (w 0x26fc2de8c670a49 0x16f602b8007049e 0x34742e78b93185d 0x11f413d8a930992) (w 0x1c0ff882b18d2 0x14e127823b00a6 0xdfa264c66d08dd 0x18f45c68357061e)) (q (w 0x9bc4ae437f8cfa 0x24842b84879974a 0xb1466c846e90f7 0xdce1b987910f92) (w 0x374162837f08dd 0x77c1b987910f3e 0x21e443d85cf01d2 0x8b42dd85bd00a6)))))) (q (q (q (q (q (w 0x93c11d887314ce 0x31842e7857080a7 0xdfe18b8b8c86e7 0x14e12780530479) (w 0x3092127c5ff0eb1 0x193a2ddc76d0abe 0x1fa22dec27f073e 0x1c448045cf8446)) (q (w 0x1e646ce87828fd3 0x21e6162877890e7 0x36e1d5841d01b5 0x12c45cf80b916b1) (w 0x69406d83a909da 0x14cc4d08559034e 0x1b2c1cf40b982e2 0x224e13f8810873f))) (q (q (w 0xdba44ec01f0011 0x31245a5425184a2 0xdbe5a888b903ba 0x223e594888f0011) (w 0x314244fcc4f0aad 0x227c597853b08c6 0x34a45838ba88a77 0x192603c8648913f)) (q (w 0x17b2450c23719d5 0x18cc37f86e305e2 0xbc618883130caa 0xc5c174869706cd) (w 0x5741128d8e85d3 0x338c17a44b5896a 0x1bc440a465585ee 0x5f60be81a08d2f)))) (q (q (q (w 0x159a378c165030d 0x30ec3cb41d183a2 0x1daa0e8c74d03a2 0x91c13441b38366) (w 0x18fc1a982d306d2 0x5a40f3862f0d22 0xe4417d816b032e 0x19f433682c502fa)) (q (w 0x6543bc417d88de 0x1e620bec2c502fa 0x1c946c485630aea 0x50433686b50af2) (w 0x193c06e846f0262 0x1ca422687770b7e 0xda6437819e832b 0x6aa2b3c3ad1b11))) (q (q (w 0x2f5c0ee46919652 0x8b45b182f48dff 0x18dc45186d30716 0xb14295884b093a) (w 0x1d3437a87c88eef 0xb1433c46f58f22 0x284100827c8cf3 0x1e863d087a28403)) (q (w 0x772425cd670e5d 0xa746c08a0505ca 0xc5c1b3486f8546 0x22c66498130914b) (w 0x22e652480ef1555 0x37a460c8c90f3d 0xc3c62348c396ae 0x236646684309193))))) (q (q (q (q (w 0x19e2144c2890c91 0xb2a324c30f06be 0x2340044679992e 0x1a72477c81511c7) (w 0x118421c48fb81ba 0x238c21f4439811a 0x238e2638b1901ca 0x2052480c0dd0701)) (q (w 0x7408189011756 0x1c43b988e3098e 0x24560818900921f 0x232a48dc0710ee6) (w 0x144025891b0312 0x129c25588e3003a 0x2c640728009121e 0x1e41c048e3898e))) (q (q (w 0x2534471843e921f 0x238e07284c71632 0x12fc43b846b17fd 0x1e041c0849d0d86) (w 0x6c19087b516ae 0x121c08180dd027e 0x342c471877301ca 0xc862898554827f)) (q (w 0x524289c46b1a91 0x2243bc9d51012 0x2bf409f88770252 0xefa09fc01d01ca) (w 0x23bc21f48778a66 0x741ff820310ee 0x1c421f491b8006 0x246c08180dd0702)))) (q (q (q (w 0x4fc1ff8773180e 0x1ed209fc8e301ca 0x40c471c0dd1162 0x4fc26583ad090e) (w 0x22c606e88b0827f 0x7c013851d087d 0x9e09f80e50286 0x246e3938d9d0e61)) (q (w 0x22722fcc5f90f91 0x15e42ef489d81ca 0x132c44e843e8bbf 0x177c3b8489d804e) (w 0x249c0a0855f03d2 0x1dbc3f78c710eda 0x177e3b187230ed6 0x15e43008ad10e69))) (q (q (w 0xa2448d855f194a 0xa260f4849d0db6 0x1ee42d081bd033d 0x217c14445a18e66) (w 0xa26237867d03d2 0x1cc43db81bd121d 0x180414487908c03 0x1bbc31d85df0b42)) (q (w 0x1e045cd84210262 0x227400184391676 0x121c08180dd0bee 0x123c26584c7027e) (w 0xdf209fc51d004e 0x2da2144c7c70466 0x219421e443981ca 0x4fc01384cb0872))))))) (q (q (q (q (q (q (w 0x123c43083208873 0x7c47580a88643 0x132c26384390642 0x218221cc13f004e) (w 0x129e1df855b094e 0x9c21c84cb1179 0x168609f802710ca 0x10e42d0809f0641)) (q (w 0x9c26384cb027e 0x4fe5fd82ba804f 0x1ed2190c1031161 0x40c1d684cb0986) (w 0x7c42e4439890e 0x4c43638439087e 0x147401380e501ba 0xeec27d84cc803f))) (q (q (w 0x4f40a1801f00c2 0x233a013c01d0006 0x54c0ba87df00ca 0x74001813d0286) (w 0x39611083a080cb 0x554072415382c6 0x258c00e8003027a 0x74001813d02aa)) (q (w 0x58c0318b5c81cb 0x74001813d01ca 0x1324408406380ca 0x8ec02e40e58f02) (w 0x37413f80e482ab 0xe6407b81dd053e 0x32bc13540e582a2 0x11bc35a866d085a)))) (q (q (q (w 0x2ee407242218262 0x774157829f0f02 0x5440138399133e 0xc09e806301ee) (w 0xeb411040e5803a 0x7413f822307e2 0x27ec12f837c8443 0x20443b9891b0447)) (q (w 0x127436d8bb91016 0x15e406e846f0cda 0x7410582210456 0x1e045dc86cb0006) (w 0x155c1a6848101ba 0x82c1e085968417 0x82e2ab84810d96 0x82c1d583fd02a9))) (q (q (w 0x50c328836d015e 0x53c0a88065004e 0x74001813d01f2 0x3940c181850d96) (w 0x39436589df00c6 0xc09e806302a2 0x2d740a94027803a 0x18e1b686cb02fe)) (q (w 0x374081830f107d 0x9c031839d015f 0x74001813d00ca 0x20ba013c01d0f22) (w 0xdbc01340638b36 0x9e00e8003027a 0x2dc2032c5f9059d 0x396322846f047e))))) (q (q (q (q (w 0xe8209ec0f7030d 0x20fa0a7c99118ae 0x141c4be415181ba 0x5562628bb482a7) (w 0x201a0bfc7af029d 0x1a720c1ca11003e 0x296c4b741858376 0x886151827a8417)) (q (w 0x2152115c36509a9 0x1fea11dc1830f96 0x8fe1e2818309da 0x2552151c10b0705) (w 0x7dc11042af820a 0x3744c085ae8443 0xe0e23985d686df 0x303a196c32d03b9))) (q (q (w 0xa4c0c244398536 0x159447285e4830b 0x1316299855c8903 0x1d92263c8f312c1) (w 0x52439f8729036a 0xf141f387b48993 0x26ec4b243e7875a 0x13b60998c0089ab)) (q (w 0x6d43de887d0e6d 0x141e3b98c430372 0x1dd20e1c1c30da9 0x108434a89290766) (w 0x31ec653442181ba 0x11d4457455d8f4e 0xa9c00e89910742 0x166e18685248b2f)))) (q (q (q (w 0xb3a19cc33910b1 0x112c42545a18af6 0x177e06e82db0192 0x180606e87ff0f51) (w 0x18ec328c0dd0261 0x11be06e846e8d3b 0x31ba3f7c4e10555 0x1fee06e8797064a)) (q (w 0x1542403c0dd0b95 0x25c42424551845a 0x10fc21b84cd011a 0x6fc67e87b8890b) (w 0xfbe3cd876f07de 0x202e0c184fd0439 0x3743cd86a10ee9 0x18ec1308a06907f))) (q (q (w 0x1dbc09880b50c9a 0x1e6c0d886a10eb6 0x28f4503426181ba 0x18ec16082410426) (w 0x1854326883f016a 0x1d6c3b781310b4e 0x3743cd81b10d42 0xe4606e8390816b)) (q (w 0x37438a84270b95 0x2d65e380b48b97 0x2cfa350c1b70e91 0x10d663481ff086a) (w 0x216c4848b330c89 0x14aa41fc0dd0a72 0xfbc350452b81ba 0xec451a861087df)))))) (q (q (q (q (q (w 0x19841ad81f10886 0x2142e5862f0c62 0x192c2d3838102d6 0x4c606e81310d6a) (w 0xcce13b83330731 0x68a1c0cd930f01 0x3741c24399812e 0x1a8609084d0870b)) (q (w 0x9a2135c0dd04d5 0x374133426981ba 0x99606e826484cf 0x67a0cdc0dd0335) (w 0x3740ce419f81ba 0xbde06e82f6833b 0xd9a17cc0dd05f1 0x37440b436781ba))) (q (q (w 0xbd606e82f4902f 0xe5217dc0dd05f5 0x374228439581ba 0x127606e849c88a3) (w 0x207a29cc0dd0a71 0x3742d3481f81ba 0x216606e8a168b4f 0x18422ffc0dd0bfd)) (q (w 0x374661461181ba 0x217e06e8a6490bb 0x19023a1c0dd0e85 0x374321464181ba) (w 0x191606e86448c87 0x185a332c0dd0cc9 0x37430d461781ba 0x19ae06e866a8c37)))) (q (q (q (w 0x3aa343c0dd0d0d 0x3742e140eb81ba 0x1a7e06e869e8b87 0x188a44ec0dd169d) (w 0x3742a5462381ba 0x22be06e89088a97 0x271a15fc0dd057d 0x3742fd48e581ba)) (q (w 0x1c3e06e870e8bf7 0x16ba1acc0dd06b1 0x37438845af81ba 0x1c5606e87148e23) (w 0x35fa38bc0dd0e2d 0x37438c48eb81ba 0xb6e06e82da8e33 0x18d2064c0dd0191))) (q (q (w 0x3741d7463581ba 0x1cb606e872c875f 0x162a3bac0dd0ee9 0x374139458b81ba) (w 0x1f7606e87dc84e7 0x502479c0dd194d 0x3743f5414181ba 0x242606e8a208fd7)) (q (w 0x323f8c0dd0fe1 0x374400400d81ba 0x2f606e80bc9003 0x1c92487c0dd135d) (w 0x3743ff472581ba 0x143606e850c8fff 0x26c248dc0dd14bd 0x3744ec492181ba))))) (q (q (q (q (w 0x93e06e824e924f 0xba2072c0dd01c9 0x37445242e981ba 0x1dde06e8776914b) (w 0x1952420c0dd1081 0x374413465581ba 0x5f606e817c904f 0x6121b4c0dd06d1)) (q (w 0x3742ae418581ba 0x8660c9821881bb 0x6ca013c007004d 0x64c10141b38432) (w 0x8666a88a4a8407 0x1a222aeccbb1835 0x743bd46898326 0x1d4c34e8a068ef7))) (q (q (w 0x1c8249cc7651253 0xd4c134493f8fba 0x6744a8c379129f 0x11bc31d869b0cda) (w 0xef445e49559ae2 0x3a42e8843a92bb 0x257e0ff809f1056 0x17e41d6832b00c1)) (q (w 0x29d45d2884d0f6a 0x77c03888f50aee 0x2a3432288110ebe 0x1b1c336879f050a) (w 0x74119865108de 0x257e1ff895f0f02 0x1cda4b1c4871161 0x1daa4afc24512be)))) (q (q (q (w 0x23bc2208611033e 0x1c400e898b086e 0x27224b2c6510c76 0x259421983d107c2) (w 0x40c00f85250a4e 0x18a404e809f123e 0x1c00184b900b2 0xa1440943e187fe)) (q (w 0x25963c087650e46 0x1f3e40a87cf1195 0x1f3c0cf81031731 0x11bc31d866d12ca) (w 0x1c404e809f0ca2 0x257c122801d000e 0x1eec3fd87449317 0x135c54e84f10556))) (q (q (w 0x1dac5e487108557 0xc3c50980e289e3 0x19041b3894504fe 0x149c3cf87c90a4a) (w 0x7400180df0c22 0x13c2071c46f0d36 0x134408180e30272 0x11bc421869b0556)) (q (w 0x74460848f0ca2 0x117c24780610396 0x213421d84411246 0x1ed44b38245003a) (w 0x262c1ff895f07c2 0xaae6be876481c7 0x9fc0ef86410c49 0x2314509827d075a)))))))) (q (q (q (q (q (q (q (w 0x15c00e83ff1676 0x1f9c3c043e180a2 0x59400e88c107c2 0x7e600e817903f2) (w 0xf8610181a70ee5 0xf84046809d1195 0x230415543e1803a 0x7455689288557)) (q (w 0x1d6c32387328e23 0x193c15587110f36 0x23404e809f0f02 0x7e41f080e300e2) (w 0x1e7a155c01d1182 0x744608711955a 0x92e00e824a8e8b 0x2fca09fc01d027d))) (q (q (w 0x19323fdc94b065e 0x93c45f864d82ce 0x8dc09f80e903be 0x93e1d6801d045a) (w 0x17449887f919d5 0x92c314881b049e 0x741ff80031676 0x1d14396879a8497)) (q (w 0xf84071824b0f02 0x7e4155801d1182 0xf8438887c68497 0x38c3c0801d1182) (w 0xc314424f83f2 0x10c4278471187fe 0x14944b081030f62 0xc388881b091e)))) (q (q (q (w 0x19023a2c3ab07fe 0x4ec0ff80e904fe 0x1f6c01787cd0e8a 0xaac125824f04ba) (w 0xffc46081f907c2 0x1ef20fcc0e3003a 0x123c6888abf0862 0xc340ff871102aa)) (q (w 0x1f340308537003e 0xffc001809f1676 0x1212125c1f901c6 0xffc03083a50776) (w 0x93c00f84a2849f 0x23bc0cf42ab8006 0x301c081881310ee 0x2e6431d866d0c9e))) (q (q (w 0x11bc038808d013a 0xc15587110ca2 0xaae3c0801d000e 0x2a7c21b8c350add) (w 0x1c445743a5877a 0x5242fd877e8777 0x237c3cf864510ee 0x2dac22087810c9e)) (q (w 0xeb42b684bd0c0e 0x77c1dd843f0876 0xc3428884ab094a 0x121c00f8495126a) (w 0x19b41d280610a6e 0x1f1c328846f0d8e 0xffc00387b508fa 0xaac3c08175003a))))) (q (q (q (q (w 0xe9607181f90496 0x308c1848bb30319 0x93c025801f1592 0xe944ab81830476) (w 0x7e40ba824b0556 0x38e07183ff000e 0x1e0a0ebc1d70411 0x213c40441f98cce)) (q (w 0x7e2125c8d31196 0x15c59e41f98c82 0xc1ff895701c6 0x149c413424f813e) (w 0x2114569848f0a4a 0x10ec22082451246 0x38c1278b3d046e 0x27c00183ff12ae))) (q (q (w 0x92c46086408557 0x184c15289ad034e 0x1f3429b87cb0746 0x9fc1ff843b0882) (w 0xc2604f85c50dde 0x1bbc3e3896906d5 0x123c0aa8abf0b8a 0xc15583090a4a)) (q (w 0x10ec22087cd1676 0x27c1ff824f12ae 0x123c292415584fe 0x10ec3e6897d10c2) (w 0x1f22155c3ff013e 0x19f4312879106fe 0x23b460b83a108de 0x82462e821b03b2)))) (q (q (q (w 0xaac0aa80e903be 0xc1278b3d046e 0xffc4ab8b3b075a 0x5720aac0e3013e) (w 0x12942558033044a 0x92c46081f88067 0x38c0bc817502ca 0x1dca0fcca1304fe)) (q (w 0x1a8c3c842098b4e 0x1944403863b10a2 0x151c5ae83bf0f7a 0xb2a104c7b50412) (w 0x22441048697077e 0x31740fc82a50532 0x5e428d8a1304fa 0x38c0b2805702ea))) (q (q (w 0x27c21d84411676 0x21820bac15507fe 0x10ec3e6897d1b8e 0x7e604f83ff02ea) (w 0x333c4c8817f06e1 0xe8c57d417f854a 0x27c21d800711be 0x8260ba815507fe)) (q (w 0x82415288a102fd 0x14942a3896282ff 0x5fc4be83bf034e 0x5d459d83ad0f9a) (w 0x5543da809f07fe 0x3174476417f81c6 0xa9c07488a1044b 0xffc59d80e302fe)))))) (q (q (q (q (q (w 0x89611280e882ff 0x9943b98bef0f05 0x12f2127c69b0cfa 0xaae3da86c90bf2) (w 0x93c187815f0ce5 0x12944458b650556 0x18407e8487003e 0x21ec2b8806f03be)) (q (w 0x774112827f0ba2 0x38c3da8b3b075a 0x88401d843b1246 0xc3e681550c52) (w 0x9140bf884d15a6 0xee04f83ff02ea 0xee01d829d1141 0x1be11b825300b9))) (q (q (w 0x1bc02e89310b71 0x1f2c6df4221813e 0x2304320879e844b 0x26cc17181871012) (w 0x50c112861f0c16 0x118406185ef034e 0x33942ca86ff0576 0x884027826f0ae2)) (q (w 0x10ec003827f00de 0x38c0aa80030c52 0x5fc04f817507fe 0x360c469406f8076) (w 0x2daa110c1a7018a 0x57207ec53701fa 0x196c0a180c501f6 0x23043cf8775061e)))) (q (q (q (w 0x1184112822101fa 0x5fc21d87cd005e 0x3a44e581f701c6 0xc0aa8629000e) (w 0x5d40378279009e 0x822027c09f07fe 0xee01d804f03f2 0x13e081861109e1)) (q (w 0x1cdc3b9837d0f8d 0x3160de877280df 0x123c243854711c5 0x25f44308525077e) (w 0xeb421d87cd01c6 0x1ba07ec3ff087e 0x1074336805d045a 0x123c49183ab08de))) (q (q (w 0x1f3421d803b0f02 0xcc2a3405d87fe 0x12543da84871162 0x1c001801f00ba) (w 0xffc3e6843f075a 0x1e4058403381c6 0x18ec3c4872f0ed6 0x131c3da86510c22)) (q (w 0x149c20c89cf009e 0x3f4019852500c2 0x10ec220803b0f02 0x69c07183ff0f9a) (w 0x1842027cb0b0067 0x10ec22087bd185a 0x1494030852712fa 0x1dca02ec04f07fe))))) (q (q (q (q (w 0x123c3da84c30232 0x10fc21d83ad08c2 0xffc3c886510d8e 0x121c027803301c6) (w 0xce1ff87cd00ba 0xf441d380070929 0x150c165404f8006 0x1be355846e80bb)) (q (w 0x149445d89c90b7a 0x13143c3804f02b6 0x2ed41d383e300ba 0xffc21983d11762) (w 0x234038803b0f02 0x38c00180070286 0x19da027c033013a 0xfc422085bd0a96))) (q (q (w 0x16740c685270a6e 0x2d741a1898f06da 0x1e040b0830f068e 0x23bc07187b50286) (w 0x360c2fb80070006 0x2740468787139e 0x13c1ff80330096 0x55c1ce405d8076)) (q (w 0xe601c86cb030e 0x186003849500c1 0xe402e83e51179 0x1e1c4e78d8300c2) (w 0xec003800311de 0xcc04e804b011a 0x12ac5a3404f809e 0x14940c48557113e)))) (q (q (q (w 0x12c1ff88770a66 0x325a02ec04f0066 0xb2c1df88570a62 0x274046804f00ba) (w 0x215c4ae404f8066 0x155a02ec03b12fa 0x1c02e85251346 0x176019809d07fe)) (q (w 0x5841a18ad91371 0xef421b803907ca 0x1e1c4e78d8300c2 0x50c027805d11de) (w 0x38c1ff80070006 0x274025808d0076 0xc5cd40078066 0x2e8a01cc03b01c6))) (q (q (w 0x19b439b83bb018a 0xec3c0803908de 0x1c019809d011a 0x14c433c403981c6) (w 0x1562027c53310ae 0xe4027852510ca 0x27404683ff000e 0xfe42d640078066)) (q (w 0x97c00a86310d5a 0x24040ce80d3115e 0x1b94328863b0b76 0x11bc33688110a56) (w 0x31c4111899c8073 0x17604e808d0776 0xeac2d884030071 0x17449189670bae))))))) (q (q (q (q (q (q (w 0x11bc336881104fe 0xc212848f1736 0xec3c080e3007e 0x1c019809d00e2) (w 0x16c42dd403987fe 0x10cc08185d7033e 0x17469c84cd09a2 0x19b4372881104fe)) (q (w 0x1944237852b0c76 0xffc01c85250476 0x1c401d878101c6 0xe60038033013a) (w 0x1e4201fc8231239 0x1dcc328863b0162 0x1c019809d00e2 0x1e07180390f6a))) (q (q (w 0x59443c80e30f21 0x1e003803b0f02 0x183c45a85791921 0x137426c865c8067) (w 0x1acc30887e1146a 0xe62e286d10a72 0x1b7a01dc103033d 0x23ec22282d7048e)) (q (w 0x1ffc22886870a82 0x1ad4328405d837e 0x6fc26a879e80c3 0x6f439b81b90e9a) (w 0x34e535842c811b 0x1dcc3de808d1859 0x1d3427b8998811b 0x30b2071c08d0a0e)))) (q (q (q (w 0xbac25440fd89aa 0x3f41618c968287 0x21fc3de40fd81c6 0x1e7c48981bf02ab) (w 0x1d343ef877301fa 0x1d7a07ec0e30a0e 0x1cdc0d781bd02aa 0x141c3a687df01fa)) (q (w 0x1d7a071c77301c6 0x1d7a07ec1af10fe 0x36b439b81af143e 0x1cda0aac9c30ee6) (w 0x2d7c4e1877301fa 0x174a07ec1550756 0xe5424e86c30bba 0x1f243da84e30b16))) (q (q (w 0x1e7c00e879108ee 0x6d462181b70e6e 0x1dcc07e874d0a0e 0x2960528b2681fb) (w 0x556142807d04d1 0x55e61e86dd0a71 0x5d63da8db70d81 0x4363da874d021a)) (q (w 0x6a40d3811d10cd 0x1c45e1878117a6 0x1ed42258061162e 0x18458b410d821a) (w 0x1dcc08c890882ff 0x5fa086c7b5021a 0x1ed422580b305fe 0x2ce40bc8c9e8167))))) (q (q (q (q (w 0x1f246db81ab0676 0x1c43da87ff100e 0x1845e18b170f02 0x1ed4225810300c3) (w 0x5fe059810d0f22 0x5fc0ba812500c1 0x1ed408687910166 0x28d41ad40618896)) (q (w 0x2ce08984bb144a 0x1bbc10b83610d1d 0x17140a088fb0c82 0x16cc3708588821b) (w 0x44e1b582ed042e 0xc5c15985dd05ed 0x66c0428cf482eb 0x195c44a869d033e))) (q (q (w 0x2a8c3de8403037e 0x22ca0bfc4890a12 0x100c48087150102 0x1eac245848909ae) (w 0x66e2e589008313 0x6e60db87ab09ae 0x62425f86c70ca1 0x6dc0dc87bd12ea)) (q (w 0xda20c4c4d70e9a 0x5fc3de81bf0b96 0x135c3d581890a12 0x1e04050883c82ff) (w 0x6e61af86668313 0x1e6c3b2850f0e51 0x9fc13541bd8f32 0x2460488b4083ef)))) (q (q (q (w 0x2baa0fccbc704c1 0xfbc0d8420987ee 0x169a0d8c79b0ede 0x9f2110c61505e6) (w 0x73c3a3422380e2 0xc6c3a0423b8e62 0x266c00442458f52 0x2b6a127cb87101a)) (q (w 0x6fc3cf425397a6 0xe2c1ab425f8ee6 0x11bc31b863d122e 0x2cfa130c2c5093a) (w 0x9ea0ebc23d03ae 0x741528d9316ee 0x9be2d88840847b 0xaae1d8842f0ca1))) (q (q (w 0xd5c0d3835f1815 0x8b436982c502ca 0xaee162878c8567 0x282416983db0b21) (w 0x1a54368837904ca 0x106c54e8a048587 0xb8e2c684ae85af 0xbce20d8a9d1b01)) (q (w 0xb9617982e505ad 0xbd2179c93d1715 0xe6c13b830f03be 0x228c1ae835f045a) (w 0x9de162867b0d1a 0x110c21584070c21 0xb0a17ac6510d6a 0x9261b582ed0492)))))) (q (q (q (w 0xd841b1820d0529 0xbb64528375103a 0x192a184c04708dd 0xa6440a43438212) (w 0xc44d9429b8536 0x21c439b435d8256 0x7143af8507039e 0x2e340a382fa838b)) (q (w 0x51e237867d058a 0xb1433383b50721 0x7160e2874c839f 0x743c88ba3028d) (w 0x32a452041478f02 0xc3c18d87bb1282 0x743c8814702a2 0x323c08188710e9a))) (q (w 0x7140b881a511fe 0x70445b872e828f 0x7143a681470eae 0x59443c8790828f) (w 0x23f40d24369803a 0xda658587f706d2 0xe7427a83450d95 0x1a2c30f1a96)))))))
set_option maxRecDepth 65536 in
private def delta1 : List (Nat × Nat) := [(0,220453289410566),(3,1695883),(6,5756032695184392445974),(13,136903090692231),(14,1581239),(15,14161666199),(16,1008920128266493985),(19,869281600038428811),(22,9150454352606544199696),(23,1013423729169260689),(25,108208048306936705356816487),(26,72542633438249964670287902),(27,8892118859784725340299),(28,1967609157302478980434655617212444),(29,1288112508703596558),(31,1085473624880914588),(33,18135805935764682775412754),(35,130868618266211813188427790),(38,9150512881256066572303),(39,8302030242497004961825),(41,15906488491),(44,1035945575932190859),(46,20106845318691549277119608291326361631),(48,7895670387640923062289),(49,9187564034427402395801),(50,113648177637759674756169784),(51,72845898136035275971076235),(54,66498447197157976588845200),(55,3221610510),(58,14352854936433725718545),(59,12322888955985366491143),(70,15033679905),(72,1085463728604979335),(77,74961407549812895940755604),(82,968387731083411591),(87,12416376887),(88,10551929453568162258958),(89,6774564996098088503714114320130071),(90,8855301933380928405522),(91,7600923335263932129311),(92,8302012214354667348120),(93,8264789916149141086255),(94,355810211233259546),(96,69521204589650608743833750),(98,86867928424465),(100,927820694585802784),(101,3210107309380807507974),(105,100953238713362108937527310),(108,28110587807869520008265734),(109,544757698065646726459652522136),(110,5030631855191235327246594361122848),(111,1035928528602734689),(112,132506655138013),(113,118208104415265),(114,69520835506133846121111594),(116,96768768655499),(117,508960090113040416),(119,9187564043225710379214),(120,7932928700348475007112),(122,544758000112440531846423511178),(126,123708749627425),(127,4462655056206179551408873255616652),(128,995394484165582994),(134,297139765346391497843694501920),(136,1540278906014392339),(137,7464223873909161125529229193584688),(152,1967609156998808539863518520983570),(157,127005874454574),(158,6936791009569344266380),(159,8855261411430918094992),(160,62129386946608),(161,16443400341),(163,8265109725055307415585),(164,711652313672458273),(165,6490532018673301534517907301801990),(166,1121528813870039214),(167,106114684674220),(168,3758546966),(169,123709890961561),(170,11142189240628413808657),(171,6980165670),(182,67707483715244299234992161),(186,931024605758134528724196319254),(190,2361430965255066083356),(191,75263639085728012427321366),(192,68010047157495888950247560),(193,127008090284239),(194,508942495779119121),(196,87420973473838),(197,990878240020267069),(199,96768768434215),(202,4016392523092514450816431739633678),(205,29319698144468330805977110),(206,1288047087694594062),(207,1288047087694561294),(208,17044175241230),(214,1288077324264382489),(216,1080969474289303585),(217,1008893188419813409),(220,12684025882),(222,6774919088358833793343727323439168),(225,1441187618644795417),(226,118207701327905),(229,1008911880117420065),(231,106106563280918),(232,1008911880117485601),(233,1008911879848984609),(234,222104838832168),(235,69519950030907960386994310),(241,31131758528153741401669642),(242,13208413748962376736809),(245,25995004526041467670028294),(251,1360184397399375886),(252,8855301933380928405551),(256,1040427732599824519),(257,932345738648887327),(258,1040440377788973190),(259,1080969475833340048),(260,199018181943307),(261,9150670557827942711495),(264,891425031574052344718489616454),(268,136905372737693),(270,1117024664487125199),(271,101716906614955),(272,2213866024262623813658),(273,96218677297167),(274,977398231155163290),(275,11142914389993918423054),(276,128102769434758),(277,1414166020477935645),(284,95669055742111),(285,8486186900221437157409),(286,8486371564851475628166),(287,1040455223410811022),(289,8892371075658583056529),(290,9150512885651294593079),(292,4594454426482128090202614201080816715860148256),(293,7637816833862081413153),(295,932341340804718745),(296,105565801316529),(297,6457076584461026640010),(298,1121528813870252205),(299,113262650056719),(300,106114617548942),(301,131957033328807),(303,105563720261665),(304,292764215167688726),(305,3288653839),(306,1441187618644951072),(307,1360113478899417126),(308,1360113478899417102),(309,1360113478899384334),(310,747778050492341194612722188326),(311,15905644586),(312,8486475169637701656782),(313,74961665777194034512265266),(314,824246153319178382),(315,15791282218592226435098),(324,1360219032015593489),(330,33851841631294956146851856),(333,8264938578374802260001),(336,98967926202513),(337,215421213946476432188386779150),(341,463918595677175822),(342,117651435413527),(343,1841989291702673418),(345,11585424569236425269303),(347,7084382987553988771984),(348,5608458752491461664792),(349,131953610063923),(351,1318492810941339868805859435954182),(353,560805281397815644977811022260677948833824),(356,968375087236817043),(357,711654513233231905),(359,1693419987324829752),(362,1819518574713471015),(363,9187577559523090161840),(364,75264524637605817979896015),(365,963853889651212320),(366,12282355847),(368,136904768463029),(369,1121528813870055600),(370,9187564043225575891120),(372,36574286156377732552253472),(374,53175407677989108762319397254217334800),(376,61484056204829929571723992932211417132),(377,1040432131384664214),(378,436892599731879950),(379,1396146674501828630),(380,1396146674501730326),(381,1396146124410372118),(383,86871082917903),(385,927828394523099279),(386,708171223601783476480765640736),(388,2398292928205026484238),(390,116010759012502),(400,83018967040070),(405,1540347076943732806),(406,833266547921584281),(408,36574175444396339576037408),(409,94907798111719942306185266),(410,9150593972440189042721),(411,8486470661088258408595),(412,136901480013993),(415,1657386792527921232),(417,2914833287466285522969),(418,4564074533374982317577652664721424),(420,1121523315305160857),(422,1080987069696835665),(427,172627352502314),(428,2914878327861679489055),(429,1837521980254511180),(430,7969961813278482112647),(435,1441187618913452064),(436,968380033428234287),(437,1657386792259289136),(439,1035933472378060842),(441,1085497817827762342),(442,544971292731113504),(443,1072111387911702669827462397966),(444,1441187618913386528),(445,62266173752288553118916752),(448,106115221299246),(449,1085497266796888209),(450,53332488683552),(454,94912114113838305774002209),(456,30790016974870),(457,100617059246215),(459,9150449851754554531870),(460,932332544376094865),(463,106114684616861),(471,4169428079254035374094),(473,9150666030035837517881),(475,869293695941566632),(477,166035852746790),(484,12987016787981636984849),(485,127008022913159),(495,1013431426153570446),(499,8523328116583991533599),(501,9150634525732053311656),(502,1085481871218172070),(514,199018181959757),(518,1612345298024603689),(521,121510599155912),(522,968387730009702535),(523,8523364152535823220878),(525,1121528813870227632),(527,136904298930321),(528,614090802119094909275252056096),(529,708163967980821443047607353376),(532,1504246261309063238),(533,1504246261309063182),(534,1504246261309030414),(536,9150666050926625734753),(538,8523328118789391114378),(540,6457139642003507781767),(555,118761685475478),(560,116562259992721),(562,616566986052650306674447999178),(563,3547423),(567,432),(568,716157013214765195),(569,132505379938449),(570,16712081633),(571,136904298438801),(572,9150666047630171045977),(574,15503646889),(576,7505377983709173423876106913333298),(577,1008923428546789520),(584,972895731307700371),(590,420),(595,1013428677575827609),(596,16443400372),(598,136904298914000),(602,547234787217611050929297162374),(606,1540279456911474758),(607,1540279456911474710),(608,1540279456911376406),(612,864778000075456545),(621,1121520016703488200),(626,1837521980254421017),(630,1040449725315604627),(639,8265069173412978876431),(640,41210936217151951820151936521968410656),(645,1121523314298642585),(646,6775032974612055878588697816588305),(647,100949475365900790123454481),(649,123708950945937),(651,121510196142230),(655,950373334117474446),(660,1837521980522823709),(661,416),(667,14832697501),(668,424),(669,123709488226461),(670,106394622638968621897539616),(671,12987052816778052313120),(672,436884902009831455),(673,65289816381322892860866696),(674,170436718682167),(678,12987052816778924843040),(679,8276094657397199660131296922034205),(680,11476025370),(681,702645114417717281),(686,96768768704647),(691,12323321319691535917070),(697,75264192600711142965821614),(704,8486466157489234174016),(715,1085491218207858840),(717,8117477220173386825878),(720,13872496541113814548536),(721,1117024664486740134),(722,11745353867),(723,17594266632214),(727,6577274922),(737,36574175444400737622622240),(738,413),(739,13577348635934797389872),(740,1441187618443493401),(743,15637799081),(745,12617969311018801094687),(746,7084234337974791905344),(749,9187559536327413842064),(751,4543789651820076486645329808711712),(758,13726043988679308247090),(760,1441187618107924497),(764,136354475982937),(766,1121520016837697739),(767,6912786470),(768,74961001311562375147143200),(769,13577312602188029493265),(774,1121530463204606041),(776,53332488618016),(778,4026941466),(779,1080990362527006776),(780,11806208974138932191257),(781,544997684231733304),(782,118210990121095),(784,12618036865563303231567),(785,96722588789153246367678496),(786,1035933472109625382),(787,213856219643910),(788,8486466158039661658246),(789,216055242899462),(790,213308745809960),(791,222652312666118),(792,224851335921670),(793,224853617901608),(794,7785300018),(795,3449143),(796,3481969),(797,3514655),(798,3547451),(799,4026941487),(800,35738154827808),(801,6912819242),(802,26391433527334),(803,2398292919408732020750),(804,94912114672356136347623479),(805,355810211233259542),(806,32988167659549),(807,1080969473349263407),(808,428),(809,216057524879400),(810,767611684168065468537604784168),(812,3186983),(813,96217939001483),(814,418880949934686236),(817,3383599),(818,355801964828868625),(819,4026982426),(820,463901001343385614),(821,508963937799495697),(822,3547439),(824,1414216049263788079),(825,1116998272919207993),(826,136904298438672),(830,3547447),(832,36269877760486248263516184),(834,3350841),(835,66527433523256),(836,7600761145750876053526),(837,292764765259038737),(840,716158662482182278),(841,7600923336368410181665),(843,1008905832937685025),(844,2892097),(845,3547457),(847,6125540257300004097690147737665578),(848,972895731106128019),(849,10551929453568162258970),(850,64685206127272410331078795),(851,224306009833544),(855,123709890953361),(856,136903627563161),(857,3481935),(858,3514703),(861,35364253437535940730224658),(865,3449175),(866,1085493969134731471),(867,3514711),(869,106115557032093),(871,1441187618644811805),(873,3691331610),(874,1441187618644819997),(876,13208413754460270682191),(877,3449191),(878,3481959),(879,33853797224871843798065196),(882,3416427),(883,3481963),(886,9150670554527931392200),(888,846763051541692443),(889,34155733468823776454246414),(890,1116992773347270726),(892,13892968607),(893,3449203),(897,792356585258722879859044245536),(899,3449209),(900,788217356300263559),(901,132502963200105),(902,1035945575999725773),(903,463919145969901590),(905,1085495068377948360),(906,48384350666774),(907,69521130482871455388450832),(908,6789226010844420366362),(909,132505044328590),(910,968387731620216967),(914,91280983714334314741415950),(918,8855220860884947009568),(929,544988887400448032),(944,8855365002463449587776),(948,1504280895925338182),(954,35738154893344),(955,6456999972683248836634),(956,3355828250),(957,1116998822272401560),(958,79172421034033),(959,136351119769643),(963,1008893188151312417),(970,1085495067438080145),(976,8265105228602035347534),(982,96217938968721),(983,106114617548957),(985,66498668621138906093764750),(999,8892195421527541555231),(1000,136905573990457),(1001,132506252337328),(1002,9150621011627119288416),(1003,9150621011629736509529),(1004,1035913683047817277),(1006,292759816450072593),(1007,119311441690777),(1009,132506655138000),(1010,3088695),(1011,4026916890),(1012,113812741693455),(1013,436897547668365329),(1014,968387733096882311),(1015,12986944724889504055321),(1016,2250755008810415546393),(1017,8486331036855090659496),(1018,100615380738099),(1019,118208171483271),(1021,9187523502031762809013),(1022,87421443186823),(1023,544988887064903712),(1024,2398288421857022713882),(1025,11806425149669892284448),(1026,9150449851753615007760),(1027,53332220182560),(1028,864778000343957537),(1029,1080990918592028825),(1031,8523359645636050149535),(1032,166029477404686),(1034,1008911880251637793),(1035,1020099166546597742856454406176),(1036,1013423728900579470),(1037,968374535870169230),(1039,123623216985036756824997898),(1040,1612416770911297606),(1042,136354475475033),(1044,1040449725315334286),(1045,127558852468911),(1046,7932888169051407433874),(1047,1121523864993988761),(1048,132506252411087),(1049,118208171557017),(1050,118208171548814),(1051,113811198828698),(1052,16175079577),(1053,96216798019623),(1055,19646963241813664663330834),(1056,7248601130),(1057,3514721),(1059,1884259),(1060,9150296712868308394014),(1061,8264825971336050040848),(1062,1085491219147604110),(1065,118761685377159),(1066,1040449725382910154),(1068,10551893412126692425745),(1069,3481903),(1070,6125438744705404038538038238920710),(1071,544988887132012576),(1072,123709286916303),(1073,118208171581593),(1075,87421577478278),(1076,10671579270),(1077,13577312604388730871887),(1078,74961887183172657987985472),(1079,9187564043225642967215),(1080,118208171581585),(1081,108207347222574408523055151),(1082,968370137823649937),(1083,123708950945945),(1084,3691372570),(1086,123709487816849),(1087,15101264029),(1088,100615985537169),(1089,170427993604118),(1090,9150593984536427307062),(1091,1121530462063755417),(1092,9150593972441799458873),(1093,932341340804694166),(1094,15101198536),(1095,932332544577388678),(1097,166038134448142),(1098,213310893555784),(1099,87421711753363),(1100,100617461899411),(1101,118761685704851),(1102,10551893412126692392977),(1103,136904298848413),(1105,172627352543258),(1106,11806461178467179749408),(1107,1044962121505972430),(1108,87421577412742),(1109,136904835915888),(1110,96768432914478),(1111,166029410222094),(1114,101167352037523),(1116,1121528813870301390),(1119,72542633438249964938723358),(1120,12886179901),(1121,8486434619646318420065),(1122,1040432130981970062),(1123,100615985381510),(1124,100617394896953),(1125,864778000343892001),(1126,118209782341767),(1127,923324245609709708),(1128,1085468127255666827),(1129,1008911880251736097),(1130,16443138194),(1131,1035914786183626779),(1132,74962256289208513494114401),(1133,136904298848457),(1134,132506252345520),(1136,1121528813870358728),(1138,1020135437826175646525613670425),(1139,968389381894357081),(1140,7932924202246808387719),(1141,1288116365315801102),(1144,8265069192108837552161),(1145,508942495779250208),(1146,127008023109798),(1147,65289669010057027776749704),(1148,103916265373852),(1149,35737886392352),(1151,118208171532426),(1152,17594266599438),(1153,616562149279289524306938699809),(1154,1918659564040838266886),(1155,3416435),(1157,9150233644879191466009),(1158,10671595662),(1159,2398328961400091959318),(1160,7600743172038122463310),(1161,105563585519647),(1162,83015275634702),(1163,170428060852246),(1164,1116976274834137143),(1165,10551893411576533925905),(1167,8486326528305781686406),(1168,10551893430268634284049),(1169,132505379938511),(1170,1035946125621125267),(1171,1020135437826175645975857856537),(1173,8892344068353730928655),(1174,15100780633),(1175,13872496542763753201720),(1177,9187564043225508987053),(1179,1085481323139948679),(1180,7084261378811794554894),(1181,15101264079),(1183,47153419920023582614478876),(1185,1080943079768596527),(1186,1121528812863414441),(1187,123709823836313),(1188,8523224525002308313241),(1189,1121523862846480534),(1190,113813077770374),(1191,11142108166489272180750),(1192,792372901440317208643156271118),(1193,240187269024894923367306575878),(1194,58030837634430405412380686),(1196,103915527168159),(1197,123708950913169),(1202,91280983714342013403119630),(1204,136354877808745),(1205,103916198355110),(1206,824254950284402785),(1207,9150670557827942711496),(1208,123709622509772),(1209,72845455409661261185933454),(1210,136904298930380),(1211,100949475365906288218857486),(1212,123709890961623),(1213,136904768684244),(1214,15101305032),(1215,136902151102633),(1216,126456722907200),(1217,7600878292668978028559),(1218,9187577558973267247304),(1219,15200626076826045120544),(1220,932356186829086879),(1222,8486326530506415587462),(1224,12953493680),(1225,1121530462734835865),(1226,132506252378321),(1227,14315218372491477352488),(1228,15101264077),(1232,15101296841),(1234,69823362217046124644319377),(1235,1040449175492542603),(1236,9150233644881339097135),(1237,12987016787981636993041),(1241,972877035583225992),(1242,123709823754385),(1246,1121520016703504534),(1248,1121528813870252208),(1249,123709622419609),(1250,132502963167313),(1256,1288047087694618646),(1257,927847086824210493),(1258,1008911880251703329),(1259,35737282256913),(1261,75264635318065312367788238),(1264,1072128616654514500039738646542),(1265,6789090952341408063623),(1269,8486475169637500305608),(1270,114363102478471),(1271,1040432681274564746),(1273,5801279235974610861471135504269343),(1274,1121520017039089872),(1276,13208413754460270772294),(1279,136904701305001),(1280,1044962121505947848),(1281,127007485976711),(1283,1288047087694618638),(1284,12987016787981637378080),(1285,1085497266327126161),(1286,11437373169657520209951),(1287,1121523313090437255),(1290,10671538315),(1292,827009236169709322316370542671),(1293,96718234826095207838384153),(1294,75264524637600870110478542),(1297,1360143716006101039),(1299,83571004416057),(1300,114363102503054),(1302,123709018407069),(1304,100615985488010),(1305,8486367051903113371681),(1306,1504253408134668358),(1307,203426093613138),(1311,113811735699591),(1313,12953518141),(1314,1085463728135282833),(1315,824246153520488582),(1317,136905372737756),(1318,436884901674221593),(1319,66498742345067553988214924),(1320,100615985438854),(1321,118211594018951),(1322,132506655056073),(1323,114363102224523),(1324,136904701567177),(1328,972895730301067417),(1332,132504104665233),(1335,199018182058061),(1336,36271648864101102147436584),(1338,15503794342),(1340,109413756493959),(1341,132506252443860),(1343,1085481871217631337),(1344,132506252443863),(1345,132506654998729),(1346,203426094538802),(1349,203417436438547),(1350,35737349365777),(1351,10671570959),(1353,100616455241874),(1354,127005875232903),(1355,1121523315238314134),(1357,9187564032779745624237),(1358,136903762043084),(1359,136904701501641),(1360,4464621008333423632416),(1361,136903761952921),(1363,136904768725208),(1364,1121528813870358744),(1365,136905372664009),(1366,508942496047685664),(1368,162179173138438),(1369,16711819465),(1372,111229698309274075916787783),(1373,1581110),(1378,1121530462130856089),(1380,127558852731087),(1382,9187564042676491460815),(1386,1842034374364004401),(1387,12987016787981905813536),(1390,74962293209700666021634190),(1391,1121528812595175628),(1392,91279507839656994017574926),(1393,6288294709540321106910483858055195),(1394,108207753123015370616922210),(1395,66498853124626031253307535),(1396,7379494858986439647366),(1398,127007486042247),(1401,100067437764751),(1403,113812742193227),(1404,10671595655),(1406,1499200),(1407,136904298659993),(1408,8486322025807343861928),(1409,83566574952471),(1410,136905372786886),(1412,8486331036855224877224),(1413,10671497355),(1414,136904768422068),(1416,1040448076047851662),(1417,100615985504398),(1418,113810125013137),(1419,12322888959833724805134),(1422,1013428126947156118),(1423,1116992773347090489),(1424,74960116147105199498666038),(1426,869290946491195534),(1428,87421711769734),(1429,224852208476166),(1430,1747432393037717551),(1431,123709890822301),(1435,1085463728873414798),(1436,87421443268750),(1439,96218408665226),(1440,1085463728604979342),(1442,936862535235526815),(1444,123709823770769),(1446,106114214731921),(1451,113811735830663),(1452,66498447057536491931697290),(1453,106114617417881),(1456,67707852753721205614714937),(1460,113811198722191),(1462,1040432123062132782),(1463,1080981022584717456),(1465,14429708435),(1470,7637740263872121651338),(1471,96218408771726),(1473,8855486620552029077654),(1477,1040432681274695830),(1478,170428060852262),(1479,118209245339783),(1481,1121515066753458342),(1483,118208171581587),(1484,8486326528305781686415),(1486,15503319175),(1488,12282224785),(1489,8486511180284925698087),(1490,136905372786854),(1494,1121520017039106255),(1499,87421711663243),(1500,927828394320977935),(1501,13577312602188029632529),(1503,833262149673672846),(1504,87421443252359),(1506,927828395126538267),(1507,1080950782457413659),(1510,7600923336362504347663),(1511,136903225057464),(1512,96217938968711),(1513,96217938993287),(1516,10671562899),(1519,69520060742900351029821599),(1520,972895730300797075),(1521,1040449175492542598),(1522,100616455315603),(1523,12322785372643577421855),(1524,100615985512601),(1525,12416573609),(1532,1121528813467541680),(1536,1040449725315334291),(1537,1013422628717961364),(1539,963857191877664907),(1540,126456051818550),(1544,123709286916241),(1545,1040432681274704047),(1549,96768768704678),(1550,132506655137993),(1551,1085491220020134100),(1552,172627352502319),(1554,199018853187631),(1558,123155906789409),(1559,9150666051476381884584),(1561,100615985438855),(1564,96217938935942),(1566,196819561537574),(1567,1013425378637856907),(1568,8597218685024632193230),(1571,101167352152230),(1573,819740897712529435),(1574,106114953126033),(1578,87421510426762),(1581,851277098341736590),(1583,113259362132049),(1585,13208337187767973437478),(1586,6789226065278501249158),(1588,127006882062511),(1592,8855148803289835233310),(1593,100616455315591),(1594,16322417233370934451429382),(1595,136904298856652),(1597,9150512907648506642489),(1598,126457662332999),(1600,869291496851218598),(1602,74962293160179764368638104),(1603,100615985537171),(1607,96217939026059),(1613,1121530463808970936),(1615,6789226074074862731402),(1618,1612355194636263462),(1621,8523364137141049614495),(1622,127558852329543),(1627,132506251927705),(1630,199027511091242),(1631,1085495067438088337),(1632,86441406191725022686732313),(1635,106115490021547),(1638,100949106403997718168084494),(1639,106115489980561),(1640,6789226074625692450975),(1641,1085463728873529489),(1651,96217939001489),(1654,1040449175492542607),(1656,87421711687819),(1658,213857092198406),(1659,1121530462734844057),(1660,15503507561),(1662,123705595469969),(1665,1035951623716331725),(1668,123709555376273),(1672,1013430876934668495),(1673,162181455118376),(1674,123709823328401),(1677,3408064),(1679,1918659564041710821382),(1682,10671595670),(1683,1121520017106133149),(1684,136904298856605),(1685,10671570967),(1686,1823983689688825871),(1687,132506252443793),(1690,123708950847630),(1694,1639371844329496620),(1696,1950146059892555823),(1697,126458870390880),(1699,103916131229862),(1701,9150269686871960772624),(1703,136904298954897),(1706,9150404801458388541468),(1707,96768164479022),(1709,1121528813870096557),(1713,1121528812259319953),(1716,824254950418817166),(1717,1121520015696437393),(1720,3506368),(1723,7600923328665922953231),(1724,131954280636463),(1725,8265136755452319170704),(1728,1121528813870317752),(1732,12322933991431280402446),(1733,2068966728099994729561739118305286),(1734,1121523865665069209),(1737,106115221545105),(1738,1121523865665241272),(1741,98967926169768),(1746,702640708787593232),(1750,15100747921),(1753,136349643186265)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready1 : fits4 (runProg 6 (evenMask 217) (bank0,get4 bank0 0) prog1).1 delta1 = true := by rfl
set_option maxRecDepth 65536 in
private def bank1 : Store4 := carry4 6 s2394387 delta1
set_option maxRecDepth 65536 in
private def prog2 : Prog := (q (q (q (q (q (q (q (q (q (w 0x104c158885507d5 0x237427984f50e26 0xac623488311502 0xdb63af81c10e6d) (w 0x2e21b4c74d06d2 0xda41b8c87f003a 0xdc41b64369828e 0x23e21bec1470e9a)) (q (w 0xa9404a887d18b6 0x1e041be8d93199e 0x353a0a3c14706d2 0xa943bd84f50d5e) (w 0x1ebc60d436990fa 0x1b2c14f83a10436 0x4241a281508437 0x1d3400e8791036a))) (q (q (w 0x1dcc0a383690596 0xd160e287bd028e 0x743c8838702f9 0xd143c081470ed6) (w 0x5f60bd887d038a 0x13cc4b8897d1369 0xda63578556838b 0x51c0be81b3038a)) (q (w 0x1e1c29982ca82fb 0x1dc20d9c14702fa 0x18ac35441c59216 0x16140f383b90092) (w 0x35c216842b0c36 0x1cac39982f705f2 0x1a1c0da81090342 0x19f432886b50636)))) (q (q (q (w 0x77c2ba40d788de 0x186c13583ad0eda 0x1dbc63887671b12 0x1ad433680d70e46) (w 0x1a1c328846f0af2 0x71418d8bb90972 0x2a0426b84f50882 0x14ec0d985570ab2)) (q (w 0x1e040be82cb0f0e 0x1e443a68147068a 0x13dc43f40d7803a 0x1dcc0d78736828f) (w 0x36b406b81470ebe 0x2d3406b417d81ae 0x278a0d9c39f035f 0x39c04d41b58256))) (q (q (w 0x57405f84fd030e 0x2fe07b812101e2 0x57427e82cd0135 0x6d405f8009004e) (w 0x313400e833d01ee 0x6bc36581b301ae 0x26e0ef82fa804f 0x9e013817d1859)) (q (w 0x9c3de80c50e6d 0x1ff4574402782fa 0xb9c0ae815909f6 0x49c41a8991073a) (w 0x35c19e81d9004e 0x245b98026817f 0x9c419883500a2 0x13dc0c040c581ae))))) (q (q (q (q (w 0x724692875e81e3 0x3c43fb87370f7a 0x20d406280f18032 0x9c4198127017e) (w 0x2564663402781ae 0x72c09b8d24817f 0x692062c027011e 0x31206bc13701e2)) (q (w 0x4dc06b89b309ee 0x6609b81a90032 0x4dc26785170aad 0x35e0388810818b) (w 0x2a0432780a10f02 0x11bc33684f312fa 0x8c06280a10f02 0x9c00c808f03a6))) (q (q (w 0x1ca40e087528033 0x640d440238aa6 0x2cfc3c04019826e 0x234c30e8536811f) (w 0x31600c802713aa 0x31606289790ab5 0x148452940f18ab2 0x234c3ef806b018e)) (q (w 0x3c440a89d50062 0x942090c0270032 0x484467818d01ee 0x3143ef806b019e) (w 0x275440a803111a6 0x316013801901e2 0xeac0ee83c311ed 0x31a034c06b00d2)))) (q (q (q (w 0x58407c806910a6 0xc4062835d02b6 0x275446988150256 0x1a600c802701e2) (w 0x1322062ca330f6d 0x33e40480c790fa 0x232c27b8b2f0aad 0x6401384c9102a)) (q (w 0x2022034c06907d2 0x1a401889d510fa 0x33a034c019004e 0x9f2067c019004e) (w 0x33a078c27b043e 0x4042ab4121828e 0x13dc4d9815b0242 0x1a400280cf0256))) (q (q (w 0x275409580e280d3 0x66013801900d2 0x9c034c25f0f79 0x9c0638147019f) (w 0x36b446540c7819e 0x31c01380e39012 0x2e42ab40c7819e 0x30441b640b98a66)) (q (w 0x1d342ab855b0a5e 0x25c461f8008819f 0x2e45b98019019e 0x21a40d281270272) (w 0x6443440b98032 0x2dcc00c8008819f 0x20cc58585528203 0x2c2c39441218202)))))) (q (q (q (q (q (w 0x24419874d0382 0x6401381210ea6 0x36c516412196e6 0x48441985331342) (w 0x2e605c848f019e 0x74a067c101018d 0x9c06788631616 0x22067c0c70172)) (q (w 0x72c09381a30112 0x6401380cf03a2 0x21a406380b916e6 0x199a00cc019018e) (w 0x5940dc40279182 0x9fc2eb864e8113 0x31e66987808173 0x542067c9130ee5))) (q (q (w 0x1e02080c6670716 0x96c54941218132 0x4b4530833b0c1e 0x4b615487808257) (w 0x1d84069c0d301d5 0x1ad400c87970f26 0xa1c18441378ca2 0x56e0428b2a82b3)) (q (w 0x19f4038883b05f5 0x1a1a0b0c46f1202 0x17fa0bec807138a 0x99a009c0110026) (w 0x1e020c0c213041e 0xd8c34f4187853a 0x6be1b18378831b 0x12fa0d9c6990c45)))) (q (q (q (w 0x1c1c31b86c302ea 0x6d6293838482eb 0xaaa0dcc441100d 0x32c040819d0092) (w 0x1acc51a84450c42 0x201c08b84670d86 0x11bc24e8539070a 0x7c2024c3b10e1e)) (q (w 0x77c4d341c19562 0x5ac0d041c582c2 0x7c432f862b0102 0xb1448b82fb0632) (w 0x30ba0d0c46f0cfa 0x1f945c641c988fa 0x1e520ecc579059e 0x46444141e78b1a))) (q (q (w 0xe5c2e1876e843f 0x1efa128c7650ee2 0x201a12dc7a501d6 0x1c2c0ab425f88a6) (w 0x99e11681df1082 0x65214ec57d0d4d 0x278402387290ace 0x9ac0ef86510d6a)) (q (w 0x11bc33687810c9e 0x3c60788b8a832b 0x2012166c33b1291 0xb9e1bc83670526) (w 0x3c217bcd130ca9 0x70a078c1ff05e6 0x1c407841c3864a 0x18ec2d3819d0206))))) (q (q (q (q (w 0xb1417642f38ca2 0xd8417481f285db 0x2cb432f85870bd2 0x189c31586e30d4e) (w 0xba614180150c62 0x237217cc87d0f69 0xc0c549430988f6 0x304c4d2832c8607)) (q (w 0x90e15481ff0486 0x15dc21e81df0775 0x135c0ef81d88633 0x7660c188f51592) (w 0x1a4c4788cb7016d 0xbcc3c040b78326 0x205a196c0bd0637 0xdaa19ec29308b2))) (q (q (w 0x1a7a161c4490586 0x22142e143458466 0x351c09e435d8f12 0xa8402b805f180e) (w 0x9ec59f88c501e2 0x3c202bc09903fe 0x1eaa09ec1ff0606 0xdd43c842a1810e)) (q (w 0x1ad426b850c8607 0x11bc328880708ce 0xdb637782c286cf 0x169c06a85e91515) (w 0x18cc67a86270d4e 0x1fc1b189070c5a 0xc8c22784530106 0x5645568d1b063e)))) (q (q (q (w 0x1e021bec8f30662 0xa4417b437f8392 0x265a1c5c36306c2 0xa0c140805d19ea) (w 0x66c05e8955022e 0x137c07584df010e 0x20404282be80bb 0xd64480828d0522)) (q (w 0x1a540d7836c8337 0x5d608c8174835f 0x32dc3a083250545 0x1cac14286470eaa) (w 0xa0e0c9892b08f6 0x542151c8c10ee9 0xdb63c888890232 0xe560c98d2f0f9d))) (q (q (w 0x1e043d5808711d5 0x18ec13f830f1826 0x64c32886410eea 0x228c3c8439b9182) (w 0x1dd431e8d5502ce 0xe6c1cfc8c108de 0x1f242a687bc8747 0x29543da85c50da2)) (q (w 0xed66348780874b 0x1eac3e38ad70f79 0x14dc1d285c50da2 0x1ef21d1c5270746) (w 0xc321d1c3a3037e 0x16c59f430d8996 0xaa4505405b918a 0x16c02a80ab0802))))))) (q (q (q (q (q (q (w 0x594186852506e6 0x64c1798c6912da 0x2ac40f940ab8796 0x5a4408820d002a) (w 0x5632588af02d6 0xbbc2b0832d010e 0xdce3d5846f0cda 0x14941f9876900b5)) (q (w 0x5941d6830d0f46 0xbcc63481ff0156 0xe8c3e483730f02 0xf32055c6510d6a) (w 0x1e041878c6914f2 0x15e43e4837300ca 0x171438280ab1402 0x163c4538a828157))) (q (q (w 0x8aa055c0ab14aa 0xdce3c7875d058a 0xd9a1d1c8a50f21 0xbb43c843678896) (w 0x5ac0b482e885db 0x192c45780bd05ea 0x14fc1b382ed010e 0x18dc2e286d10d2a)) (q (w 0xc0c237866d093a 0x15843d587c90f7a 0xbb2181c0ab0b7e 0x1a5402e87ff0896) (w 0x1ef424e86370b8a 0xc0c3da87ab0f92 0x1762b085bf0156 0xa1c0d7866304d1)))) (q (q (q (w 0x1eec3e2877f010e 0x22ba055c7810f52 0x5ac0b4828705d2 0x192c29f895505ea) (w 0x19b42b08087065a 0xba62e286d108de 0xba6174837d0f4d 0xba43dc84ff02b1)) (q (w 0x64c0e487810156 0x1952055c05d0ac2 0x18b432c8cf5017a 0xd8c1b08115041a) (w 0xdd4452890f171a 0x1e9c3c683b30576 0x127431b85c50d2a 0x103c55c8a348577))) (q (q (w 0xe7c0bd865c85d3 0x2b5c075849f05d2 0x171437786d10a7e 0x158415d86510d6a) (w 0x994162838a85d3 0x31ec3c280dd0a82 0x18dc2e2869505d2 0x3762b082bb093a)) (q (w 0xb14174c38b1149 0x1e244448aa106ea 0x18dc3e482bb01ba 0x2ac2e2849d0d2a) (w 0x19202ec56100ba 0x22bc1c781df19f2 0x90c3c0808700de 0x11bc33685c50e0a))))) (q (q (q (q (w 0xdb43da40ab8032 0xa1c03740dd8032 0x1ee40e48781010e 0x23c40df80dd0156) (w 0x1744ea8335102a 0x2f3400a405d8326 0x64c177813b065a 0x11bc33687930ac2)) (q (w 0x17602e879e802b 0xd5a055c19300d1 0x19840f940dd845e 0x6fe0418d2d10ba) (w 0x2bb400384ed0011 0x25540df864083e7 0x5941958524837f 0x31a41798435075a))) (q (q (w 0x90e32886c7000e 0xc7c0df8d8b107d 0x19720dfc2330646 0x102c36a806507b2) (w 0x12f408b8489037e 0xc641d681110e2a 0x110429382430f02 0x158426f87ff0a9a)) (q (w 0x1b44237866d0d36 0x194436385c50e0a 0x7cc3da87c905de 0x7620dfc7bd00ba) (w 0x1e420ecc791062e 0x1ed424e84df02ea 0x7643da836d03b2 0x17602e87c9037e)))) (q (q (q (w 0x7fc0bac8b50011 0x1e7c055805c837f 0xd9411086ce80bb 0x7662e2869502ce) (w 0x67a0f9c6df0d0d 0x56c2d34221822a 0xd5417d415b9202 0x174299839a8487)) (q (w 0x24ac56e87808577 0xa0c3c042f380e2 0x40c25d813d085a 0x17342e882f31202) (w 0x135c2aa844108f6 0xa0e32886b50326 0xcb465b81670ebd 0x1a1c19287ab0e9a))) (q (q (w 0x1ed450085790506 0x1f2460e82bb1502 0x21c0ac428380ba 0x1a2443e8bb88577) (w 0x194431d8193033e 0xc0e43f868885e7 0x6744a88cf51659 0x6746bc89508633)) (q (w 0xa0c0e487810542 0x11bc34a863b0cda 0xa0e00a85c50ca2 0x2002070c0e10729) (w 0x19b445781970466 0x11f42d142a188de 0x1e04150832b83be 0xcac45742a18392)))))) (q (q (q (q (q (w 0x1e0433682a1179a 0x64c07081c908de 0x1f8a070c28300ba 0x38402e828388d2) (w 0x19b414487368543 0x2ab4460851308de 0x7243c087c700ba 0x7263cf82a101c2)) (q (w 0x6ec2ac846b0e6d 0x72457e82030a66 0xdca070c0e100ba 0x1ed20e4c8c10746) (w 0x54408c8b03128e 0x14cc3c887c9062e 0x11bc34a863d0392 0x1e7c070805d0b8a))) (q (q (w 0x72618b87c880bb 0x1ed408c879102a2 0x17407087910032 0x2d24264405d8f3e) (w 0xd9432640e190ee 0xcae38e80de8543 0xba219ac8cd01bd 0xb141ba83171542)) (q (w 0x171434a87bf0f16 0x7aa174c49d0c6e 0x1d0c24b84e714de 0x110423088070ffe) (w 0x18439b436d884a 0x37c4b683350122 0x2463e188c30f56 0x255437482810b6d)))) (q (q (q (w 0xcd605e808719ea 0xcd43d5846d13d9 0x16bc39b840907e6 0x1e0411987dd184a) (w 0x16fc06f800b0122 0x346c37287c30abe 0xd8c08786ba8017 0x28342f285e106c2)) (q (w 0xc5c45281e50722 0x1bec0058791058a 0x127434d867d0db6 0x1f0c3e4846f0abe) (w 0x230c3c0400b80ba 0x17e453088248123 0x4a4015433589ae 0x1eac3a680930062))) (q (q (w 0xcd416780eb064a 0xae4b487c901be 0x194081848711cd 0xc5c1c885e50b86) (w 0xeb40158791058a 0x32944fc873703be 0x1f1c2af8969067a 0x171438287c30f92)) (q (w 0xae24e86fb0db6 0x2e3de805d0016 0xd3c2d58d3d0b5d 0x18cc37587010bda) (w 0x127437d836106c6 0x85410681568063 0x157c3ba88fb0062 0x3c022862e80cb))))) (q (q (q (q (w 0xd3c2d3819d0b5e 0x1c042f682c706a2 0xd841b1863303aa 0x127437d86510c76) (w 0x18bc039819c808b 0x1d408381050296 0x1ce0ea862d052a 0x1d62c1892d0d0d)) (q (w 0x1cc3ee83090e6d 0xc9447d827f00ea 0xd841b18cb70e9a 0x171434a85bf1182) (w 0x245a039c6510c76 0xb1c02140759606 0x32dc3af81670456 0xc7c19283230e9a))) (q (q (w 0x11bc31e80730eea 0x1f24005805d0f86 0x2f4144845a8087 0x33d42d983d303de) (w 0x171c1b586b90cbe 0xe2431986530c5a 0x171437783170646 0x5c3e3846f0cda)) (q (w 0xcfa039c36306c2 0x1a9a082c4050b66 0x24bc56a84a107aa 0xd8403988fb0c2e) (w 0x27e465285c50e0a 0x127436d87c30abe 0xa3463a40738f8e 0x2294556831f0646)))) (q (q (q (w 0x41403987750c82 0x157c65289f9002e 0x1b943e187c712d2 0x346c34a86ef0db6) (w 0x152402e85c5093a 0x1e7c02187c90016 0xa4414682be8017 0x1c62021c3590102)) (q (w 0x2943c04073861e 0x4165ab8780814b 0x2132039c0730ee9 0x41e234871b0dda) (w 0x1a9c2d9840b067d 0x2ae055800a8297 0x1cdc3a68cfd1225 0x2ac00581b70376))) (q (q (w 0x21bc15b400b8f3e 0x24cc07789c11b02 0x14b2055c58d114e 0x992077c6cd05ea) (w 0x2140cf41b78522 0x67e0b58b2b055e 0x8820dbc313036d 0xcbc16441d5810a)) (q (w 0x238427c8aa883df 0x2a7425484d0842b 0x11a110c41b05ae 0x2f9c35b822104fe) (w 0x77418082550882 0x27fc5d287fb161a 0x15bc1d6882b0f02 0x20ac3c080870b1a)))))))) (q (q (q (q (q (q (q (w 0x1eac00588b90b1a 0x2b5c46081b28457 0x1bda0d9c5270a6e 0x21c143836b008e) (w 0x1344233803a84cb 0x1bcc21684d70d6e 0x16c3d9403b8892 0x6cc01d8071118a)) (q (w 0x31a41d6830d1156 0xee005859303fe 0x2a0d9c30d0aed 0x112413242899156) (w 0x15e401d87810512 0xeb426b85728077 0x1adc36b8be71412 0x1f1c2248287008e))) (q (q (w 0xec4158781010e 0x16b201dc22b0016 0xd4c32e83f5081e 0x188c56b84d909ba) (w 0x1b4434a87c701d6 0x1ed419681670b8a 0x8ac01d8d1b0dca 0x135c50e403b8f56)) (q (w 0x11e2938515070a 0x8ae24784ef13d5 0x55a132c4f91555 0x19c0ee894b0af2) (w 0xff426b88070882 0x2426981df03ea 0x233448081031526 0x11cc15480cc80cf)))) (q (q (q (w 0x234401e8737019b 0xd9c03380710012 0x1ac402383cf0f86 0x8ac1d58925119a) (w 0x11e005803b04ca 0x40c54981df115d 0x21c237864b0cda 0xec49280470f02)) (q (w 0x19e1ad8384808f 0x17fc1f981df0b35 0x149c3e183b10556 0x45c0b28b2b00ce) (w 0xbd4480819d0206 0x18c20abc6510c76 0x110c21380670222 0x21432886c70c22))) (q (q (w 0xd6c02440678102 0x28d4088863103eb 0x20403387c30762 0x1b1c35a8157010a) (w 0xec02387b50ca2 0x2b54538814a808f 0x4ac3a385c909d2 0x135c24f8291051a)) (q (w 0x1efc12d81af15ae 0x1b4434a89250bea 0x34a033c5c50dde 0x240408187c70892) (w 0x1f1a069c6510d6a 0x52e2e286d115ae 0x1d344a9815b09c9 0x135c095855f14de))))) (q (q (q (q (w 0x2040a587c701d6 0x1b9449280d3010a 0xec02380671a36 0x2cac0fa40678016) (w 0xbd4480819d022e 0xe2069c6510c76 0x2d40fa817b0886 0x1b1c1d881110326)) (q (w 0x153c01c40b58ca2 0x171436880b50892 0x21404086310762 0x1b1c1d8811101a6) (w 0x19c3da87c30ca2 0x308201cc03b008e 0x45c18c82c106c2 0x19b4328863b1202))) (q (q (w 0x1eaa01dc46f0c7a 0x88201cc7bd0072 0xaa417182e5015e 0x1e443d583670e6e) (w 0x2c45c800b029a 0x5a41078130808f 0x464351821f141a 0x18dc328863b058a)) (q (w 0x8bc1784067893a 0x1f0c420855f00ca 0x16c424e86fb0db6 0x1e4439b82a90706) (w 0x1f0a057c5bf0bea 0x21c3c882330cd2 0x8ac1b380af0f02 0x1e42057c7ab04ca)))) (q (q (q (w 0x2bc3da87ab00ce 0x2c0238d1b0dca 0x92432040478072 0x672033c5c50dde) (w 0x18ec0ea80431656 0xd8c15f40af8ca2 0x564556816b0106 0x171434a81b710f2)) (q (w 0x26142438a36816b 0x127c07740d393d6 0x3ac56b8043015e 0x7540ec85c50da2) (w 0x1e42021c6510c76 0x10c3e340af8072 0x1eac02380af0087 0x1eac0218790808f))) (q (q (w 0x155c1e0897c8087 0x2be0818b03163a 0x5a4077c20f0381 0x169c48b82fb0102) (w 0x158405782f31202 0x75424e8637058a 0x352a088c6510c76 0x246c18787811b26)) (q (w 0x1d3458180750686 0x194431d811109ee 0x2f1208bc49d0c6e 0x64c05785a710fe) (w 0x13dc1228074815f 0x127431b8117015e 0x2ee46d6824480eb 0x18ac32f81f10c96)))))) (q (q (q (q (q (w 0x5a410f8011041e 0x24042d386370082 0x64c1628391093a 0x158403a87b50232) (w 0x2ba03ac01d0f22 0x2be03a84f50222 0x1a245dc85051ad5 0x87a088c1930606)) (q (w 0x127431b82c5038a 0x4443c087b50232 0x2bc3da81190162 0x1e4403a86510c76) (w 0xbfa03ac7bd003a 0x8b40388279054a 0x18ec0c986d3033a 0x1f22057c7810ca2))) (q (q (w 0x111444a81118bd2 0xeb42f1842d19ea 0x1ad426884d3090e 0x45e24e86fb0ca2) (w 0x36435381110bc5 0x201c1c284451656 0x66417a811709ae 0x45408180af02d6)) (q (w 0x2be24e86fb058a 0x3ac56b849f0a59 0x20440f08247052e 0x1b34337863f115e) (w 0xbd45038b2b19ea 0x19b40578087017a 0x11bc1b386d10c76 0xe1c16285c50ca2)))) (q (q (q (w 0x1d408c87b5022a 0x9ec0d0802c80eb 0x5a43c082fb03be 0x18dc038807b010a) (w 0x127448085a70c96 0x1eac03a8561058a 0x221c54284d0805b 0x57203ac34709fa)) (q (w 0x13f444384d10286 0x4243da874d068e 0x21601681030232 0x245c0b480ef05f5) (w 0x192c04080af858a 0x75404289010b4e 0x18dc328863b0ac2 0x1d43a04081893a))) (q (q (w 0x40c08c81090f6a 0x95c0574075858a 0x169c17d80410022 0x20416280751202) (w 0x158424e86370df6 0x333a016cabb005a 0x2e7400440758d96 0x1ed441480071802)) (q (w 0x20601681030232 0x10f4042c1b90f79 0xf144808071047e 0x201a06cc18309ae) (w 0xb2077c9010fd2 0xb140b040d981b2 0x3ba08bc0070223 0x45c01640ef87ce))))) (q (q (q (q (w 0x3e40c541178102 0x18fc13987570a6a 0x1cbc16281671622 0x3e60b28193003a) (w 0x1cda095c4d71275 0x3e409583e71032 0x24042d3807100f2 0x45c3c08081005a)) (q (w 0xb4c341832881f3 0x8cc31f81811a5a 0x1384162891702d2 0x19b407787b509be) (w 0x11bc48085a70c6e 0x3640168387093a 0x3e408b87810102 0x3e64c3835a81b3))) (q (q (w 0x4ae0c184ef082d 0x2d2400681110f01 0x2a7c003889f12fa 0x3601680d90102) (w 0xb4c313867f0651 0x5a410f863f041e 0x1e0404182c5122e 0x1ef407784e1022e)) (q (w 0x2a7c09587b5001a 0x24042d380710082 0x17d424e86370102 0x2aec016838701b2) (w 0xb648887a8801b 0x73c13f81971021 0x46448b830f0742 0x11bc336849d0c6e)))) (q (q (q (w 0x1e4400c87b50083 0xf9a040c01d001a 0x77c2bb893b09ae 0x20e24e8637043e) (w 0x2eb206cc0810f01 0x3be46d893b12fa 0xa9414c869703b9 0x45e18783a1053e)) (q (w 0x4640c982c50722 0x643da801d0f22 0x1e4206cc0d9001a 0x643da801d0106) (w 0x245a041c00d01b2 0x26469a4117822e 0x7402087908133 0x32b2020c0190f6a))) (q (q (w 0x180c6c481df0af2 0x107c1b4413184d6 0x10b436587548287 0x1c5426b855b0882) (w 0xe841ce8017053e 0x5ac187821f015e 0x1ad431b819702ce 0x194424e81cf0722)) (q (w 0x1e0400c87b50232 0x52e00e8791058a 0x55e2ac89a108fd 0x20c00685610295) (w 0x253a006c08101b2 0x77c1994081832e 0x18dc1c882fb061e 0x20e237863d093a))))))) (q (q (q (q (q (q (w 0x21e457181e90f85 0x8cc3c880d9858a 0x11bc336849d0c6e 0x52e3c0801d001a) (w 0x64c46b8b5b0e8d 0x126c2464159801a 0x157c0adc5e50bc2 0x42459586bf02b2)) (q (w 0x1bec0acc119022a 0x5761628169093a 0xb542da822f1081 0x18bc057855f0bc2) (w 0x240448b82fb0022 0x1bec31b825d02ba 0xb140b4816b093a 0x57655d814b0f8e))) (q (q (w 0x435e884702b5 0x1bec16286d3046a 0x169c0878115093a 0x194431d815d0d46) (w 0x190a000c00d1576 0x64c08b410f87e6 0x1e4400c87b50232 0x127431b814b003a)) (q (w 0x10241fc41158002 0x57608c81ce822f 0x5720c0c4e704bd 0x1043c0415d82ca) (w 0x7a412186688317 0x5a41628158832f 0x5840c782fa82b3 0x127431b86fb02b2)))) (q (q (q (w 0x4540acc2c5054e 0x1c42a88278831f 0x63c13b863b033a 0x63e08a82a7058a) (w 0xbd43f5819f09c9 0x18ec39387851306 0x45c2d741998ca2 0x1afc0ad83551082)) (q (w 0x1bec08582af0d5a 0x45e0b4816b093a 0x8b40148af70b5d 0x1c413c827b03ae) (w 0x109400381171202 0x1d445ad873d0332 0x30243c582a702ce 0x7aa014c00d003a))) (q (q (w 0x125c20483d70976 0x16bc2ff8c3d100e 0x77c22089231082 0x9e413d8973045a) (w 0x2164038800f1306 0x1b6c01485a7033a 0x1c9c328849d0c76 0x740c7878b1812)) (q (w 0x3e08a82a7001a 0x6740388551166d 0xb140ac82770c76 0x2fac03a4029854e) (w 0x99c59b407594d2 0x1d4450380711682 0x1e2c328863b00ea 0xa9c006801d0052))))) (q (q (q (q (w 0x362007c115001e 0x19b424e86370466 0xa63c0800d08de 0xe12007c00f0295) (w 0x3c3de40758932 0x20e1538082801f 0x643da8119022a 0xa400e800f0f22)) (q (w 0x3e00e8791058a 0x643da81190105 0xb140c5801d0f22 0x12d2014c01d0f22) (w 0x118c43084cf078e 0x13dc2ad8557094e 0x46458187b50132 0x150a041c103001e))) (q (q (w 0x11fc1f483dd17c2 0x51c2ad899916de 0x2c0c3da8dad09ee 0x366081800f0232) (w 0x9f41168a4306ad 0x245c17d830f03be 0x18f424e8637058a 0x456480807108de)) (q (w 0x1ea4122802d0b41 0x2d62016c7a70f4a 0x117425885a702ca 0x218400380990106) (w 0x3c29985590aae 0x8f412c855c822f 0x36408a4147854a 0x743c8811701b3)))) (q (q (q (w 0x1c0418110822b 0x364041c01d0f22 0x1c40a3898281b3 0x20c06c8751140e) (w 0x34328863b022a 0x86c0364083803a 0xb2c43087af0962 0x340c02789c30ab2)) (q (w 0x640c980991276 0x333c1528648809f 0x1b631e867d1b26 0x55c208815d0a49) (w 0x135c2e9848700da 0x1b1c23785570ab2 0x14c407e406d8ca2 0x1ed43c8804f00da))) (q (q (w 0x3c0c980830032 0x2006c00d003a 0x600687810082 0xac449d84751909) (w 0x4006c4691072 0x19941224041801e 0x34bc01481511a96 0x1e4429982191606)) (q (w 0x3c0008839003a 0xad43bd40298082 0x1b6153877a809f 0x2ee45818c4b0339) (w 0x13c03687810d12 0x441c819308ea 0x7402086510c76 0x3692020c029001e)))))) (q (q (q (q (q (w 0x64c2d38bc5113a 0x13a036c6510c76 0xa402082cb08ea 0x3c0c980011072) (w 0x6d2007c7730003 0x29c5be402989ae 0x15141ce4041906e 0x30840b2835f034a)) (q (w 0x19f4041c2c510f2 0x1e0404cc46f0c7a 0x36600780070082 0x40c1ce80890349) (w 0xb145c682fb061e 0x3f606c8aba8113 0x44647f8bd10011 0x2fe05f81db0471))) (q (q (w 0x1a8208ac0951649 0x16d431941178926 0x127c43586a70bd6 0x6040f28a6f0bc2) (w 0x157c0758ad70af6 0x1db43b78771058a 0x1bbc32888430ece 0x127437d86db0b8a)) (q (w 0x1e020a3c52b0dca 0x18f433e81110106 0x65c43c414b88de 0x40c3c080710fae) (w 0x28542d281a71066 0x1eac075814b02f2 0x11bc33e8b730f8e 0x1f220a3c001028e)))) (q (q (q (w 0x1f1c3d580eb09be 0x51e07e81470f6a 0x25dc26e80130195 0x179c24389db0f6a) (w 0x82453785e10bca 0x3ac56b855f09ae 0x1d9c3b6876f058a 0x1bec32888430d6a)) (q (w 0x4e29586e5093a 0x4c5c78b731871 0x19f404187810002 0x51c009846f0c7a) (w 0x44a0a5c00101fa 0x69c13f8071162e 0x73c18781650742 0x127c26e80b3122e))) (q (q (w 0x1ad4075844915ae 0x11bc33e86511086 0x1eac3e385c50dde 0x17d4009814b0f6a) (w 0x1ef407e8001028e 0x15c42e785a28027 0x20c044878103be 0x1dcc237863d0cfa)) (q (w 0x2dfc0d340b38002 0xd343d5842d00e2 0x77c2bb8115075a 0x1ad404180890f02) (w 0x11bc31e867d0ca2 0x4e00980fd001e 0x741538bdf0741 0x3f44c883b681fb))))) (q (q (q (q (w 0xa9c0a740fd854e 0x1e040ef82a71902 0x19f431e80830112 0x4c089c00f08de) (w 0x22009c01d0f22 0x36cc06441159406 0x7401f8b00828f 0x8b41198781054e)) (q (w 0x245c0818480807f 0x11bc33e855f058a 0x52e24e86fb0db6 0x1e042d28bd30011) (w 0x1dcc0a7cbd90132 0x169408841518002 0x1dcc5b980990f02 0x7437a40018002))) (q (q (w 0xa943c041118762 0x1ed4088802c82b3 0x3642e287050002 0x2c5a000c7c302a2) (w 0xb62ac84410446 0x25f42988ab318ed 0x1ed415987ab005a 0x2242ed878103be)) (q (w 0x19f432886b50132 0x50c077846f0c7a 0x392016c7c3001e 0x1dec027827f007e) (w 0x20e42cb83710f02 0x3600e800f001a 0xfe2348acd05b1 0x1e02027c2b3017d)))) (q (q (q (w 0x2843c040bf83fa 0x2b612e80ac8143 0x1e02054c25d0151 0x7fc3c040e584fa) (w 0x25604a878081df 0x1e0204fc09f0f01 0x22c3c040a7814e 0x54611b87808117)) (q (w 0x1e020adc6a50f01 0x97448f415d9312 0x60612e898c82d3 0x2e620c5c25d0409) (w 0x2f4c3c0418f84ba 0x6665df8780832f 0x1e02017c02f0f01 0x2da43c040e981d2))) (q (q (w 0x6864458780833f 0x1e020dacc9f0f01 0x23143c041b9968a 0x7163d687808383) (w 0x1e020e7c82b0f01 0x33443c041d59956 0x76e12e87f283af 0x2c220f0cd690f01)) (q (w 0x196c3c041e584ba 0x7c616e878083d7 0x53201bc0370f01 0xfb43c0414d84ba) (w 0x7f6667878083eb 0xcda0ffcce70f01 0x20dc3c0420584ba 0x86e43a8780841f))))))))) (q (q (q (q (q (q (q (q (w 0x1e02111c7ed0f01 0x1be43c0422f8e12 0x8de12e872c846b 0x1e0211cc80f0f01) (w 0xe4c3c0423d948a 0x30612e80c0847f 0x1c92121cc8f0f01 0x20b43c0424584ba)) (q (w 0x9263bb8780848f 0x1e02100c2010f01 0x10e43c0425796fe 0x4fe09f878084b3) (w 0x2592125c24b0f01 0xb343c0425b84ba 0x79e0f3878084bf 0x652129c2530f01))) (q (q (w 0x5843c0419584ba 0x97614d878082c3 0x1e02127c24f0f01 0x3343c0426791b2) (w 0x4f609e8780819b 0x1e02139c3390f01 0xdec3c0405b80b6 0x3c6078878084ef)) (q (w 0x1e020dfc1bf0f01 0x4543c040418082 0x9e64668780822b 0x1e0207ec0fd0f01) (w 0x15c3c0427b8b4a 0x9f64bf878080af 0xd2a144c0190f69 0xe044c88199029e)))) (q (q (q (w 0x56600e8159012a 0x1eac0a781110475 0x3c0ac82350f7a 0x962088c0130512) (w 0x23e4004824d004a 0xe040bb81710352 0x9ec0ff809503fa 0xfd4318829c804b)) (q (w 0x10a424d848b0f8e 0x8242f085e50aca 0x1b6c2af83b103da 0x14ac372849d0df6) (w 0x22416286510d6a 0x8d4237867d0f56 0x3f4012834d0f86 0x8d4144811104fa))) (q (q (w 0x3a012c013001e 0x9601280998132 0x2240ef8ced011d 0x19f400c827b0082) (w 0x94009800f08de 0x4e00e87910132 0x2cc009800d0001 0x8045f140018226)) (q (w 0x224041804f03be 0x176c237867d0c7a 0x50c009800101b2 0x4c0078001005a) (w 0x3e4708a4a801b 0x400984750019 0x9fc6ab40019576 0x19f45c688fb03be))))) (q (q (q (q (w 0x93c48c400d88de 0x182009c0a7001a 0x341768189172e 0x171434a831705de) (w 0x72a006c46f0cfa 0x474004401d912e 0x1562012c19704a6 0x2a14620402d87be)) (q (w 0x347a027c60f0c16 0x2c410f86a30022 0x13e27a804e8107 0x922044c1650731) (w 0x266053820f02ca 0x382059c11d0311 0x8ac1d540d99a4e 0x1d32070ca9d1556))) (q (q (w 0x1fc430c40fd949a 0x1a543b9874d062a 0x8d43b241118b8a 0x1dac26f82508227) (w 0x9443b5411d8ee2 0x961218024829f 0xd8c1b0820d05ed 0x19f43ba88fb171a)) (q (w 0x1cda0acc2c508de 0x62a0cbc75f038e 0x40c09184c1075a 0xa041b081f28247) (w 0x23cc1ba877508f2 0xf64343418b862e 0x62c3dc84790ffe 0x62e18b87b511e6)))) (q (q (q (w 0x7720ccc1770341 0x2a8c6c083490682 0x7ce000879e838f 0x1d320fec0d90495) (w 0x594080420195fe 0x135c2bd814a8203 0x4740a7876f0f6a 0x2c3b8876d072e)) (q (w 0x133208ec2ef0002 0xf1c111801f153a 0x13f408b401f814a 0x44c0848160814b) (w 0x2405281110e7e 0x474000801f058a 0x157c2f6401f800e 0x5ac05783110dfa))) (q (q (w 0x4643518a0d19ea 0xb14237867d08ce 0x1dcc052c49d0df6 0x5843b641098f3e) (w 0x42408d82fb03da 0x1c00f87b5058a 0x17d4237867d0002 0x10c3de401f823a)) (q (w 0x43cf877305de 0x7e0008069003e 0x2412021c2e90f81 0x7b406a828d06c2) (w 0x2e3448b88fb0eea 0x1a540db846f0cfa 0x5c401340d58b8a 0x26a013c00102ca)))))) (q (q (q (q (q (w 0x684047809b8206 0x352084c0a7000e 0x282410484d70fa2 0x14ac37285c50da2) (w 0x157c2f085e70bca 0x1eac162849d0df6 0x1e7c01587c70f86 0x9c237867d0212)) (q (w 0x1ef400082c5003e 0x69c08181008057 0x2cc0e941018352 0x9c0ff81a7034a) (w 0x400f802b0167 0xae2af87be803f 0x7643a388770eb1 0x45e0ac876d062a))) (q (q (w 0x221c14680830f69 0x190445f830f0622 0x36b4460877505ce 0x119c177800110ee) (w 0x1a540db846f0cfa 0x2c3b940838b8a 0x44208ec0010237 0x157c2f085e70106)) (q (w 0x1f1c162849d0df6 0x20e0f9801f022e 0x20c084c0270211 0x20e162846f0cfa) (w 0xc3c0cd804f0559 0x5643b687a50086 0xb14177802b0abe 0x292015c49d0df6)))) (q (q (q (w 0x1dcc058821f0022 0x44428489db0f6a 0x121c237867d08ce 0xac2f085e70bca) (w 0xb1424e86fb0f3e 0x7c000811d0bea 0x2f64004402b8106 0x13e117827b0087)) (q (w 0x1d34104831501a9 0x179429586e50f56 0xb1424e86fb0abe 0x9c3cf87c3009e) (w 0x1f1c00080830056 0x1a5445287c88057 0x7f408d404f8b8a 0x29611a80010107))) (q (q (w 0x245c06ac0271a55 0x19f400581c90ee6 0x446000879f08de 0x464071817f10fd) (w 0x38e3cf87730512 0x1f0c3d583af0e6d 0x4040ff80710f8e 0x1e7c08880e3004e)) (q (w 0xac144801f014a 0x1704612401f8002 0x1e6c4c088731446 0x2e32015c2ef0f32) (w 0x18fc0f48a230712 0x401540a5858a 0x127436d846f0cda 0xae00f852b0dca))))) (q (q (q (q (w 0xac052c0a50f85 0x11bc336867d003e 0x5ac00880ae803f 0x46405886a30023) (w 0x943ae402b843e 0x13c48c839706ca 0xc5c177800100ba 0x1c7a057c56102b2)) (q (w 0x2d843a481211356 0x60c405812b09ae 0x1743b940b194b2 0x62400e81d280bb) (w 0x11c3de401d812a 0x38e3b980958002 0xae3da802b0ee5 0x1b4417780e30162))) (q (q (w 0x11bc33e84670b8a 0x2bc2b08159062a 0x169a071c01f03e6 0xb1417d89010022) (w 0x40c3b9846f0cfa 0x179c31a8487137a 0xc3c162874d19ee 0x38c0158159062a)) (q (w 0x7c2b081f3015e 0x46237867d08ce 0x1d340d7821b0ef9 0xc5c2e287bd0f56) (w 0x2c43e38159062a 0xc542e286d105de 0x422015c56102b2 0x2c6162846f0cfa)))) (q (q (q (w 0x137456a85290ebd 0x282456b81af004a 0x1b443de87ab0e9a 0xc4418b85c50162) (w 0x1ed43e38159062a 0x43cf80af0056 0x46008801f0ac2 0x2bc18783150401)) (q (w 0x158400881f302b2 0xae0468011803e 0x17600f800100b9 0x1dcc06781bb0ce9) (w 0x401581f300ba 0x4059402b8022 0x69404d8cec80bb 0xb140138113034e))) (q (q (w 0x19f400c801f0002 0x44015819308de 0x77c06a82fa8137 0xb1404c810119da) (w 0x11bc33e802b0136 0x460088019003e 0x7cc3b980b50f8d 0xd6c091402b8022)) (q (w 0xa1c54788108133 0x250a04dc46f0cda 0x1f141ba818b10e2 0x21e40b2809b0eb6) (w 0x1584177842106ca 0x68c04c87b48137 0x261c07e87ab1016 0x1ef404d85f50586))))))) (q (q (q (q (q (q (w 0x1bbc00f856105de 0x59401586510d8e 0x1f1c0db863310f2 0xd8c1b085c50d2a) (w 0x35e440880710c7e 0x19b40f98001058a 0x155a00fc01108de 0x7243a685330a12)) (q (w 0x1f1c4018a1b003e 0x1a5416281f30ce2 0x44237863d0b8a 0x2046958772803f) (w 0x21e431f826102ca 0x19b40f9801f0466 0xe3400882c508de 0x19f431e801f03e6))) (q (q (w 0x1d32008c01108de 0x65a00fc737039a 0x2ce408a4025804a 0x562015c0a7000e) (w 0x19629586e500ca 0x157c01880dd05e1 0x1b9436d846f0c7a 0x127437d82c50a56)) (q (w 0x4c3d540318626 0x1ef43e187c9001a 0x16fc3cf804f1182 0x400587730022) (w 0x4e052879e801b 0x19f43368001001a 0xc43e1400d88de 0x17d42df879f00ca)))) (q (q (q (w 0x4c0008011001a 0x4237866d0cfa 0x402e8068801b 0x19b433e8013001a) (w 0x472006c00108de 0x4e006801108ea 0x69408181c9122d 0x7cc237867d004e)) (q (w 0x9400f40138026 0x3423a8010804b 0x61c54d400d8026 0x248c3868ade8027) (w 0x11ec09688dc804f 0x22e42208a288063 0x2bcc4178aa3100e 0x3604171874d09ae))) (q (q (w 0x5643de830f062a 0x7cc2c6856105de 0x4440068011174a 0x22e40f38814809f) (w 0x4027801900ba 0x5340088111001a 0x444177800d0022 0x30740078110809f)) (q (w 0x36008800d009e 0x1d8c3b880910ed5 0x3e000800b001a 0x5c1d6836d0371) (w 0x32942bd85650e4e 0x1e3c3c58c09067a 0x43c1878d0f12 0x127436d85c5001a))))) (q (q (q (q (w 0x46007852b0dca 0xeb404783ff02b9 0x1f54652856503be 0x1ee43db87bb1a86) (w 0x29c00881050862 0x4624e86db001e 0x1d8c1ae802b163d 0x8743c1878d0f1e)) (q (w 0x4005800d06fe 0x11432040118022 0x5e2d4857f0b82 0x10ea015c00d0f21) (w 0x135c54e83fb010a 0x6c00380091136 0x112027c02b0022 0xa4573405d881a))) (q (q (w 0x59400484931136 0x24040ce87bd0206 0x6c0278071013e 0x44015846f08ce) (w 0x30f42af80168053 0x23c0ef879f0f86 0x17d400080070f8e 0x14ac372849d0db6)) (q (w 0xac00d862907e6 0xf2200bc0290022 0x1b4439b829301f2 0x5ac2e2881f0f3e) (w 0x1f1c2378467033a 0x5c03881210f7a 0x1dcc00080290f6a 0x28c40cc8008802f)))) (q (q (q (w 0x6c00b8029800e 0x58a00bc02b0022 0xcec07d80c30a06 0x301c6cd813f08c2) (w 0x23c6ab815114ae 0x23d413980f10382 0x61439b404f81de 0x1dcc0df830f0f8e)) (q (w 0x4ec0278121013e 0x4400b802b0036 0x19612b820e8023 0x44053802b01de) (w 0x1640f54011802e 0x226412e81dc802f 0x190c116894d115a 0x314090862907e6))) (q (q (w 0x8400c881513aa 0x6400b804080d3 0x4840f08068802f 0x1e440008017102a) (w 0x234a040c00d0022 0x1e4400c881500ae 0x19202bc001001a 0x2040778057003a)) (q (w 0x3400080110f22 0x76003808e8023 0xd9442488770e9d 0x7409088bf006a) (w 0x15ec36d8c3d03be 0x1d943b6876f093a 0x44000800b0ee2 0x4cc24989bc803b)))))) (q (q (q (q (q (w 0xbf418080ec806b 0x167c4c28d95096e 0x14642aa8d111566 0x340c2fe85230a3a) (w 0x23c00480350c52 0x441398105000e 0xcec085874c80cb 0x1f0c3b980331202)) (q (w 0x340c24e89750db6 0x1c40cf80350f6a 0xac008801d00ca 0x7601581050052) (w 0x400e80170105 0xdfc015401d8022 0x18142ad4029803a 0x73c04f8433037e))) (q (q (w 0xac082804f076a 0xa600e80110052 0x16c0a8802f027d 0x29c072808f1aae) (w 0x4401580ef0052 0x12441d54011803a 0x57a00ec265153a 0x2c342f9822901e6)) (q (w 0x2a8c5628899023e 0x16c410540298676 0x213421e83f30b52 0x59c039402f88d2) (w 0x1dcc16d87570f2e 0x11b401480f51182 0x1464291843d0882 0x2b7c00e862907a2)))) (q (q (q (w 0x1c004871b0002 0xac0828011023a 0xcc22f8a288067 0x14dc07a40338022) (w 0x1ce201ac3a702e6 0x18ec085804f940e 0xd43b986511202 0x2b7c014801d0f6a)) (q (w 0x7bc0ee4029800e 0xea422f80270026 0x1c4090819f0052 0x47413981050066) (w 0x47401f802b0022 0x56a009c2350022 0x472013c0e90ba2 0x29d4013808f014e))) (q (q (w 0x3bc00881cf11ea 0x445d2802b0026 0x4e015801301de 0x1daa014c4690059) (w 0x522010c02101be 0xc4418855902a6 0x5c007876508d2 0x400580130022)) (q (w 0x10cc4468056801f 0x29d4013808f0082 0x3c07783b5039e 0x4c3c880190022) (w 0x7f4034400f801a 0x3c1398001002e 0x4e00680130f22 0x3c00980ef1749))))) (q (q (q (q (w 0x3e00687910022 0x206c0c080e702d1 0x1c00440118272 0x47401581a9025e) (w 0x1c404b82268027 0x19b408e80010026 0xaa009c00f08de 0x4e08e8013147e)) (q (w 0x1a2c49382f90e45 0x1dc465b88490e76 0x1714000800b0eca 0xa144ad8722802f) (w 0xd940e183790e76 0x3c23480170e9e 0x171434a87650ee2 0x27b200bc0010016))) (q (q (w 0x1ed43ff8441021e 0x5c3b580df0656 0x1d8c3b880130eda 0x2c0078233001a) (w 0x24c12d40278002 0x1dac06f802700e2 0x1dc4237866d002e 0x2c007800d0ec6)) (q (w 0x1c0a00bc0130002 0x1d441b287e70112 0x3400087830d22 0x9e00785c50d2a) (w 0x1cf426081270f69 0x110421e88e5075a 0x17143c78b2110be 0xb608186510d8e)))) (q (q (q (w 0x9c01680290f11 0x43c180170026 0x8c40f14027801a 0xd8c068826904d6) (w 0x1c0c004828506c2 0x1c404b809d0e4e 0x11bc34a866d004e 0x43c180170b8a)) (q (w 0x9e007800d0f16 0xce4f68cbd12dd 0x10541e3851f099d 0x1ffc40387b509ae) (w 0xb6051878f005a 0x191401684691745 0x11042368727050a 0x1b9449b82330066))) (q (q (w 0x43c1852b004e 0x5c009800f001a 0x1b944c0802e804f 0x9bc05c402d8a56) (w 0xb403880971022 0x11bc234866d0466 0x43cc886d0f2e 0x5c0138013001e)) (q (w 0xbe6438008805b 0x25c019c9a91021 0x22a4004827500e2 0x11bc33680df000e) (w 0x440878628806b 0x4c08387b70466 0x5c013802d006a 0x2ec0374011801e)))))))) (q (q (q (q (q (q (w 0x70c3458720807f 0x1062e28695064a 0xbc020883915c1 0x25c04e803f0066) (w 0x19b401a801100e2 0x9c00b801308de 0x5a008c00f005a 0x460088027147e)) (q (w 0x28fc004812f02d9 0x1f4c0388892802f 0x2c3b880210052 0x11bc33680130002) (w 0x340088791001e 0x27402c81a68043 0x9c3628016804f 0x4400c87910042))) (q (q (w 0x4600680010026 0x23cc33683610319 0x5e143846f155a 0x25c1bb82850e6d) (w 0x4bc0bb827500e2 0x3c0f9846f0012 0xac08e8011152a 0x49458a4021800e)) (q (w 0x223a013c1cb03a2 0x9e51f8027190e 0x1e4401382830025 0x4008811d0042) (w 0x3644814011801a 0x1912010c1f30027 0x34403f823303c6 0x244aa8363068a)))) (q (q (q (w 0x2ab4479866d05a6 0xa1c006800108de 0x1f1c0f98773001e 0x1c01580110036) (w 0x5e1198016804f 0x364014c08d004d 0x4401580010406 0x4c014402d804e)) (q (w 0x4013802d0eca 0x7431440138022 0x6c236845f0152 0x1c413f8268803b) (w 0x16c400e8ae50bae 0xdbc004884107e6 0x1c00d87991302 0x127436d846f0cda))) (q (q (w 0xfcc32187c2804f 0x8cc00d8009003a 0x175c13f8954803b 0x210457285b100e2) (w 0x8cc24e86db0abe 0x8cc013801d0f86 0x44009802b0002 0x1ca200ec007001e)) (q (w 0x191403c827f197e 0x3c0008233115e 0x32fa013c46f0cda 0x1f74322873704fe) (w 0x77c00780270466 0x74008858d174a 0x119200ec7730026 0x210432185b107e6))))) (q (q (q (q (w 0x11b400c80c50466 0xb840c84027902a 0x71c0ee82eb00d6 0x142c6c08c9b0e26) (w 0x358c013858d04aa 0x234c40a833b08da 0x3c015800113aa 0x8400e80110026)) (q (w 0x3e0088001003a 0x44007801b118d 0x2bfa003c02b000e 0x11c3c4400f8676) (w 0x3400087830ec6 0x127c32e4011800e 0x7cc01c87728027 0x460088001000e))) (q (q (w 0x23a00dc37f04cd 0xe00180bf0142 0x6c00382390862 0x1cda00dc0110056) (w 0x1d340308125038a 0x21a4123401d8f86 0x1c010c139124a 0xac008802784f2)) (q (w 0x6cc30284d08053 0xa407781d5039e 0x6c01580110272 0xa600387aa8037) (w 0xa422487ef0039 0x1ed411c85c50da2 0xac00880070036 0x2a4c07780208037)))) (q (q (q (w 0x8600382790272 0x6e3de801b0f8d 0x1c426b84571035 0x4e43c9813701d6) (w 0x1c000802b0022 0x40b888c0805b 0x2ab41bb80711036 0x6c237802d050e)) (q (w 0xb6008802b0272 0x18042808bc10699 0x1ed400880070036 0xac21881f3005a) (w 0x13841b186808023 0xcc40a0821705a6 0x11244798aad01d6 0xb43da800d0022))) (q (q (w 0x4600d81f3050e 0xbe2b0800d002d 0x460f9801b0022 0xd6c2bf8685064d) (w 0x3ac0a087ef00ce 0x2ab416989870892 0xa414385c511e6 0x442fa8d711086)) (q (w 0x401687b503e6 0x1ef43e3801b001a 0x6e0c480f08023 0x1b62016c17908e1) (w 0x1e643ce85390dba 0x1ed400380010f26 0xe6546875c806b 0x14e436e86d90f55)))))) (q (w 0x1ed400387c30f92 0x106015811d004e 0x7fc09a812f10cd 0x1043e34047838a) (w 0x83 0x0 0x0 0x0)))))
set_option maxRecDepth 65536 in
private def delta2 : List (Nat × Nat) := [(0,193),(1,100615985356846),(3,207),(5,16644571167),(6,55),(7,136904298651801),(8,16107962400),(9,418883698713755676),(10,69823067006094941238853663),(11,4169423563558102622240),(12,1761313),(13,8523220008206863581230),(14,4665484102490921089142846652678168),(15,83572547919905),(16,968374535870103598),(17,7084252369418885275673),(18,716151509951561761),(19,1035946124077424686),(20,78),(21,182),(22,87421241925771),(23,1040393640692015136),(24,132506251829294),(25,91283049614549384029397006),(26,1117019165787299904),(27,8892037792791872495662),(28,9150287688076867534865),(29,96717275595398975888547854),(31,8264789916149141069838),(32,136355549855790),(33,87421443195014),(34,36271390443044835881648159),(35,100615985438766),(36,31133418919791602167971871),(38,9150512881256066572303),(39,86443952171161720998526990),(41,15906488491),(46,7261399774850182212721754780205087),(49,9187564034427402395801),(54,7600761199077190000662),(58,436897548071493664),(59,12322888955985366491143),(69,79724190720046),(74,1008919570590990367),(85,75264524642103369622093968),(86,7600707155339020124207),(91,8892258490609593229343),(94,355810211233259546),(95,100616522227758),(96,69521204589647310141702191),(98,8486511185786645037089),(99,1085460979356147758),(100,927820694585802784),(101,3210107309380807507974),(102,8892285486373130010670),(105,7505108120034717828284770453880930),(107,166035852754991),(109,544757698065646726459652522136),(111,1035928528602734689),(112,9187564042675820282060),(119,127005875298350),(127,4462655056206179551408873255616652),(134,297139765346391497843694501920),(142,2031774),(150,132503030603822),(152,61151262878699353175269125449089949710),(157,127005874454574),(158,69823066965548806469451822),(160,62129386946608),(161,16711950481),(163,9150512885655724105760),(170,11142189240628413808657),(171,8855450586256848289936),(180,8486326515111373619247),(186,828762947891314822),(190,72844274430684240670031904),(194,508942495779119121),(199,8486326515111373692975),(202,594269252609342137591549648910),(214,1288077324264382489),(216,1080969474289303585),(218,6789226065277897228334),(222,6774919088358833793343727323439168),(229,1008911880117420065),(231,127558852468782),(232,1008911880117485601),(233,1008911879848984609),(235,6789226074625088413742),(237,8486331036855090610223),(242,8486331036855224827951),(248,12282028078),(249,64),(250,1085481871218098222),(251,1360184397399375886),(252,8855301933380928405551),(255,87421510361134),(258,8486470661088258187311),(259,1080969475833340048),(260,199018181943307),(264,891425031574052344718489616454),(266,1121528813870358743),(268,136905372737693),(272,75264524642103917632946326),(274,977398231155163290),(283,8855085709465080946720),(284,8523359645636050018350),(286,1085454931639541806),(287,100615582703662),(289,87421711638574),(290,91280983579209279060885518),(298,1121528813870252205),(303,9187518980837264793646),(305,3288653839),(306,136905372655817),(310,747778050492341194612722188326),(312,8486475169637701656782),(313,136901479964718),(315,62266173711751757956251694),(324,704545),(330,33851841631294956146851856),(336,35736946728989),(337,864776894724636704),(348,5608458752491461664792),(349,4169319980766203215903),(365,963853889651212320),(377,68010010381041950093729814),(378,436892599731879950),(386,708171223601783476480765640736),(397,8523219946076536823834),(400,83018967040070),(427,172627352502314),(429,1837521980254511180),(435,7932536844291819167761),(447,1117024664486862894),(450,53332488683552),(471,4169428079254035374094),(529,708163967980821443047607353376),(532,1504246261309063238),(563,3547423),(567,432),(570,16712081633),(571,136904298438801),(577,1008923428546789520),(590,420),(598,136904298914000),(607,1540279456911474710),(612,864778000075456545),(621,1121520016703488200),(646,6775032974612055878588697816588305),(647,100949475365900790123454481),(668,424),(670,106394622638968621897539616),(671,12987052816778052313120),(681,702645114417717281),(704,8486466157489234174016),(723,17594266632214),(738,413),(746,7084234337974791905344),(751,4543789651820076486645329808711712),(760,1441187618107924497),(767,6912786470),(774,1121530463204606041),(776,53332488618016),(778,4026941466),(784,12618036865563303231567),(785,96722588789153246367678496),(786,1035933472109625382),(793,224853617901608),(796,3481969),(797,3514655),(798,3547451),(800,35738154827808),(805,355810211233259542),(807,1080969473349263407),(808,428),(814,418880949934686236),(818,355801964828868625),(821,508963937799495697),(822,3547439),(825,1116998272919207993),(845,3547457),(851,224306009833544),(856,136903627563161),(857,3481935),(858,3514703),(867,3514711),(874,1441187618644819997),(878,3481959),(882,3416427),(883,3481963),(888,846763051541692443),(893,3449203),(903,463919145969901590),(907,69521130482871455388450832),(908,6789226010844420366362),(929,544988887400448032),(954,35738154893344),(956,3355828250),(958,79172421034033),(976,8265105228602035347534),(999,8892195421527541555231),(1004,1035913683047817277),(1015,12986944724889504055321),(1018,100615380738099),(1021,9187523502031762809013),(1027,53332220182560),(1028,864778000343957537),(1032,166029477404686),(1034,1008911880251637793),(1037,968374535870169230),(1039,123623216985036756824997898),(1040,1612416770911297606),(1052,16175079577),(1061,8264825971336050040848),(1068,10551893412126692425745),(1069,3481903),(1071,544988887132012576),(1076,10671579270),(1080,118208171581585),(1086,123709487816849),(1088,100615985537169),(1102,10551893412126692392977),(1114,101167352037523),(1116,1121528813870301390),(1120,12886179901),(1124,100617394896953),(1125,864778000343892001),(1129,1008911880251736097),(1130,16443138194),(1131,1035914786183626779),(1140,7932924202246808387719),(1144,8265069192108837552161),(1145,508942495779250208),(1149,35737886392352),(1158,10671595662),(1162,83015275634702),(1168,10551893430268634284049),(1170,1035946125621125267),(1174,15100780633),(1180,7084261378811794554894),(1183,47153419920023582614478876),(1186,1121528812863414441),(1189,1121523862846480534),(1194,58030837634430405412380686),(1205,103916198355110),(1213,136904768684244),(1216,126456722907200),(1225,1121530462734835865),(1226,132506252378321),(1228,15101264077),(1232,15101296841),(1246,1121520016703504534),(1256,1288047087694618646),(1257,927847086824210493),(1258,1008911880251703329),(1259,35737282256913),(1271,1040432681274564746),(1273,5801279235974610861471135504269343),(1274,1121520017039089872),(1283,1288047087694618638),(1287,1121523313090437255),(1292,827009236169709322316370542671),(1299,83571004416057),(1315,824246153520488582),(1317,136905372737756),(1319,66498742345067553988214924),(1320,100615985438854),(1335,199018182058061),(1341,132506252443860),(1343,1085481871217631337),(1350,35737349365777),(1353,100616455241874),(1354,127005875232903),(1355,1121523315238314134),(1363,136904768725208),(1366,508942496047685664),(1369,16711819465),(1404,10671595655),(1407,136904298659993),(1410,136905372786886),(1417,100615985504398),(1419,12322888959833724805134),(1428,87421711769734),(1431,123709890822301),(1462,1040432123062132782),(1463,1080981022584717456),(1473,8855486620552029077654),(1481,1121515066753458342),(1488,12282224785),(1490,136905372786854),(1499,87421711663243),(1500,927828394320977935),(1501,13577312602188029632529),(1504,87421443252359),(1506,927828395126538267),(1507,1080950782457413659),(1510,7600923336362504347663),(1511,136903225057464),(1521,1040449175492542598),(1522,100616455315603),(1524,100615985512601),(1532,1121528813467541680),(1537,1013422628717961364),(1540,126456051818550),(1551,1085491220020134100),(1554,199018853187631),(1561,100615985438855),(1571,101167352152230),(1578,87421510426762),(1583,113259362132049),(1585,13208337187767973437478),(1586,6789226065278501249158),(1593,100616455315591),(1598,126457662332999),(1603,100615985537171),(1627,132506251927705),(1632,86441406191725022686732313),(1638,100949106403997718168084494),(1656,87421711687819),(1668,123709555376273),(1674,123709823328401),(1677,3408064),(1682,10671595670),(1684,136904298856605),(1696,1950146059892555823),(1697,126458870390880),(1709,1121528813870096557),(1720,3506368),(1723,7600923328665922953231),(1725,8265136755452319170704),(1732,12322933991431280402446),(1734,1121523865665069209),(1750,15100747921)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready2 : fits4 (runProg 6 (evenMask 217) (bank1,get4 bank1 0) prog2).1 delta2 = true := by rfl
set_option maxRecDepth 65536 in
private def bank2 : Store4 := carry4 6 s2394387 delta2
set_option maxRecDepth 65536 in
private def prog3 : Prog := (q (q (q (q (q (q (q (w 0x26f45c1848f12f5 0x27443af405789ea 0x11bc233887d0ee6 0x34c559855480b3) (w 0x16e24e86fb09ea 0x16c299806d0ee5 0x15c08180590abe 0x44003802b04e6)) (q (w 0x21f439840598082 0x1db42d3866511ae 0x16400880070f4a 0xac13980570206) (w 0x1d4a02bc0110082 0x42c0d6870f125a 0x1e4c0de8dad0e7e 0x16600380010eca))) (q (q (w 0x16e0038dad0845 0x4185830f0545 0x1b54022874e80c3 0x135c307830f0eea) (w 0x15fc03081030e1e 0x17fc2b281df0af2 0x11dc2af805b0762 0x1a6c29c86dd0bea)) (q (w 0x116015846f08ce 0x6142af805d0c81 0x14e436e872b0526 0x16c287873680b7) (w 0x17d429c86b3000e 0x1ed402c80450ee6 0x11bc23385390d66 0x116008804100ae)))) (q (q (q (w 0x16623b8dad0609 0x2eec6c483d70219 0x1cc4149807b089a 0x1db43cc87a500b2) (w 0x17d40088001008a 0x119c29c86b30c72 0x1c020805708de 0x9c3c840418f8e)) (q (w 0xc82022c041001a 0x1c41fa81ab0196 0x11341d780770852 0x15f443481ff0e52) (w 0x77c104856518e6 0x1e4c2c086251302 0x1acc3da80070002 0x15e29c86e70dba))) (q (q (w 0x15645f483a901b5 0x14cc0b881571342 0x23043be864080b7 0xac02b804700b6) (w 0x11402080110002 0x1f643204045800e 0x11c398805b0526 0x4022878b0f32)) (q (w 0x1040088007001a 0xc00440418f8e 0x1e4a001cc870486 0x1045dc8765032a) (w 0x1dca022c0070002 0x193c5dc804512aa 0x104008800108ee 0x1d4a022c007023a))))) (q (q (q (q (w 0x43b28bcd140e 0xaec3a74057800e 0x15c55689d306ca 0x194431d804503f2) (w 0x11602080070002 0x17612285631b11 0x15ec5d0866b0e51 0x1e6c3c987990f3a)) (q (w 0x19aa030c0070002 0x2e843948d7700ba 0x43cd87930f32 0x16c460405d800e) (w 0x1acc02e8ba1046e 0x44000853910b6 0xac0228041000e 0x44608aac8083))) (q (q (w 0xbac304404588ee 0x15e4601841d149e 0x2f3c0a083ab165e 0x34a457f844116de) (w 0xac1bf804080bb 0x423b88c080cb 0x232447d40678022 0x4f413b827f040e)) (q (w 0x4ec07780070002 0x19c034c0410056 0x4ec2e286950c46 0x19e02080650056) (w 0xc6c5e3847700d1 0x19401580110082 0x22032c0670ede 0x3bc6398c870486)))) (q (q (q (w 0x1a5431180011182 0xac032813b0b8a 0x5a032c7c70082 0x2c00687650ac2) (w 0x35dc098400b8002 0x2e8432780678e52 0x10400580698056 0x46b886b50f26)) (q (w 0x19429c885b0c72 0xbc020400b800e 0x2e3e380650016 0x2f3402b84770329) (w 0x18ec00887650f26 0x19400580011ae2 0x15840068017000e 0x10200bc0650082))) (q (q (w 0x18e46b886b500d2 0x5c032853910b6 0x5e00080070f26 0xc3c022805d1181) (w 0xa1c55688f306be 0x2c0008011002e 0x2e3e3800700ca 0x466608087009d)) (q (w 0x4740068ba10f21 0x340308790802f 0x640128034805f 0x9600b811d0016) (w 0x11bc00f81251a81 0x193c005800d0f22 0x5c012802f0002 0x49400d401f823a)))))) (q (q (q (q (q (w 0x4ec0018be50aa6 0x2a54056401b81de 0x1c5f48b1300a2 0x1e4408e801f0036) (w 0x9600b800b001a 0x1c00080670f25 0x2406b8bb6805f 0x1acc0178553190e)) (q (w 0x2a5429c863910b6 0x47400f801b0c9e 0x5c005800d0f22 0x5e3e380250002) (w 0x40c46a860d0e1d 0xc2c18388b50af2 0x17fc2af81df0aca 0x23c41d889d50676))) (q (q (w 0x406285390dba 0x1e4400b80070512 0xc2a00dc00d0016 0x342200fc129017e) (w 0x14244c98d150966 0x6c012c4771012 0x2c3c880170002 0x26641d5401b801a)) (q (w 0x142419d8b6f179e 0x205446584c91a52 0x1e4400b80070002 0x2f8a017c00d0016) (w 0x6400380ef003e 0x275419d802f0036 0x3400587910002 0x1bc43bc401f802e)))) (q (q (q (w 0x3dc00482bd00be 0x25ac6238307116a 0x283c119826d03be 0xcec469802f0036) (w 0x7c006879113aa 0x6c4003853910b6 0x9400b80010016 0x1e4400b8001005e)) (q (w 0x2c4a00dc00d0016 0x7e19d8be918ca 0x30cc00f888103a1 0x6d44f7818e804b) (w 0x5bc19d81251626 0x72c0e98c8717d2 0x343c88001004a 0x5c00d8143004b))) (q (q (w 0x1e4402d802f8016 0x2c00d8025001a 0x1cfa01ac017000e 0xd4011c5530046) (w 0x6c012802f001e 0x2c3c88001002e 0x2db4320400b801a 0xc4264400f8eea)) (q (w 0x5e005800113aa 0x15a40ef8b93188d 0x12426b860f0af2 0x1ed42c085390dba) (w 0x1e5c3cc833b0d62 0x3400087930f06 0x1c04a401b800e 0x1c6200dc01b005f))))) (q (q (q (q (w 0x1d4c19d81671182 0x32dc00680010f06 0x216414a40358016 0x119c120821305a2) (w 0xa843ba86410c2a 0x1d440b3836508de 0x16fc003800d0f0a 0x245418540418016)) (q (w 0x235a022c1df04c6 0x11438c8bc518c6 0x1c29c86410dba 0x1ac42bc88c10f6a) (w 0x4020833b1b1a 0x6c01a800b196e 0x304185401b823a 0xd619d84fd00c6))) (q (q (w 0xd6c35380750c41 0x1ed458b881f088a 0x1acc363816b006a 0x2f417a810308ce) (w 0x192c23785390ca2 0x1e5c5e687990016 0x401787930f06 0x24e201ac007001a)) (q (w 0x1060038001179a 0x1160038dad0e55 0x21c5038dad127d 0x19042338285008a) (w 0x32dc02088c108de 0x2c08e801b006a 0x22c066401b8002 0x1ca400483a9007a)))) (q (q (q (w 0xd9c49280e104ca 0x6c13981f10f2e 0x1e0c00580070f26 0xd608e800d0002) (w 0xd43da84e10091 0x6c39f87970f26 0xbc0008799000e 0x143422089f4806b)) (q (w 0x1e4c23b87290a66 0x14e4359846f08ce 0x47427a8001000e 0x11ec5fc84da807b) (w 0x59c42c8729025a 0xd4005803d0ea6 0x1c23784670f26 0x1ca201ec11d0002))) (q (q (w 0x6b444e875308ee 0x119c01e87b50216 0x1e4c01a811d08de 0x4003801b0e7e) (w 0x136c2cc8aa6807b 0x12b413889948083 0xd427a800b000e 0x111c1084045823a)) (q (w 0x2c5c1d886e30abe 0x5ac0858747103e 0x1cdc03d8921113a 0x11bc233800b0b7e) (w 0x1ed429c86dd0d66 0xec441081f48093 0x4b402c847b0bb2 0xa429c86dd0092))))))) (q (q (q (q (q (q (w 0x2c3da846f08ce 0xd400d811d0bea 0x7ca01ac045007a 0x10460f403d805e) (w 0x13d4005848f132a 0x4741798103137a 0x10601e8007006a 0x116003800113e5)) (q (w 0x108c01d84771771 0x1142e28695000e 0x4740008d710c76 0x255423b82b88077) (w 0x18ec04380111982 0x18ec022803b1ae2 0x4608e80011ae2 0x1ed401e80350036))) (q (q (w 0x1e0a00dc7730082 0x4003800d002a 0xaa00ac02f0036 0xbe005858d039e) (w 0x2c00a82151495 0x1ed201ac11d0036 0x363401780350022 0x6c2c680150056)) (q (w 0x463b9811d0016 0x17fc01b81df02e9 0x8fc46980c50762 0x1e4400b80310676) (w 0x1f3c144811d001a 0x40088007016e 0x29fc2b240158016 0x20442af8c2504fe)))) (q (q (q (w 0xec458b84410016 0x1b946b886b5018a 0x19b429c86dd1a36 0x2dc043828908de) (w 0x5400580010022 0x4740058475000e 0x1c45c40158ee6 0x5408e80110032)) (q (w 0x13ac0be40118016 0x1e243c786730e7a 0x56005800d0002 0x4b400a80470021) (w 0x560058011047a 0x1c2e286d10a79 0x1ef401580270f6a 0x10a00ac011002a))) (q (q (w 0x5e0928bc1005a 0x663e48c3301bd 0x6e39589d70ea9 0xd9436a87f506ad) (w 0x8cc00d81550e42 0x18f433685c50d2a 0xca018c00708de 0x1c000879d009a)) (q (w 0x5c40c781aa8067 0x4d40f98031006b 0x6401980df000a 0xac237866d0f7a) (w 0x82002c011002a 0xac077823917ca 0x560028011000e 0x1d34092802d13dd))))) (q (q (q (q (w 0x1f243ba830f064a 0x2a5452388c103e6 0x1400880010056 0x1d0c29f80128033) (w 0x1b4417a85f110be 0x1f4142844b0d2a 0x1e143c787270b8a 0x3400087830f12)) (q (w 0x175442f4013800e 0x1ca4434844b17d2 0x1c00087930f3a 0x317c50c40218026) (w 0x6c3da84d710d2 0x494692853d0192 0x1acc2e286d1000e 0x4c00381470a72))) (q (q (w 0x440098a950042 0x1ef400280150032 0x1e445d08010800b 0x1541124013801a) (w 0x29ec2ab8af90012 0x5c4643890d0ab2 0x63c4748a92802b 0x1dd200cc13902d2)) (q (w 0x7cc00088c1144e 0x2c41c802b0006 0x5200dc011000a 0x56008800b0a66) (w 0x1dd432083250571 0x7cc00980011182 0x20e4015801b002a 0x2c5a00dc0050016)))) (q (q (q (w 0x17fc1088263088e 0x1ed41d886e30abe 0xc7401387c10c66 0x1acc36e828f0516) (w 0x14e45468775001e 0x1cd400387a90b7e 0x1d741b2874b0026 0x2c41c802b0006)) (q (w 0x6c0f98011000a 0x541428038801f 0x7cc00d8735001e 0x1600280130056) (w 0x21a400a8be903a5 0x1e44440800115f2 0x3e0028011001a 0x440e880170395))) (q (q (w 0x4002800d0f22 0x20e40054013801e 0x29443c840158026 0x400a8023001a) (w 0x5600780050022 0x461988390045 0x4400687910016 0x140078013002a)) (q (w 0x3e1218c54800b 0x13a46048a6f0cb9 0x184424f800f0e7a 0x7fc393844b100e) (w 0x1c3c2817b1652 0x2be429c86e7001a 0xc017800d0f12 0x140058219004a)))))) (q (q (q (q (w 0x33343a340038022 0x3fa006c7410e3e 0x9546ad84831af6 0x6ac4a5804b03ba) (w 0x5bc2c68a9703f6 0x4e400481691526 0x1c643800b10e2 0x102c244865c801f)) (q (w 0xe1440384bf08aa 0x194436387a10e56 0x1c5a009c7b5000e 0x1fbc00640159096) (w 0x4c00a807d0896 0x1b440bd800919e2 0x1c29c86b30b8a 0x1f401f400d8f6a))) (q (q (w 0x243878cf11096 0x343cb87a30f6e 0x321c00081690206 0x3600787b5000e) (w 0x340048cf10155 0x94000801f001e 0x321c002800b0432 0xc00880070056)) (q (w 0x2a5409a80348013 0xc0158c870012 0x51400e40038022 0xcec57f80250052) (w 0x44015825f0d62 0xcec57f87bd000a 0x175a004c0050056 0x1104063812d00a6)))) (q (q (q (w 0x2c00382db0bbe 0x9c01487b50a92 0x440158549004a 0x15aa004c009000a) (w 0xc3c0eb81df1a86 0x19043ba86dd04fe 0x1ed41b283b10a72 0x1e5c3d187570f6e)) (q (w 0x1c0008025004e 0x4400280030056 0x11d400540098012 0x140178009000a) (w 0x76c16f81e48013 0x3600589450c16 0x4401582050031 0x1f0a007c0070012))) (q (q (w 0xc3c18581030e1e 0x1f0c63e85fe8027 0x135c3d5801303be 0x23043ba830f001a) (w 0x1c000800f0f6a 0xc004802b03e6 0x11d40124001800a 0x2c00280110002)) (q (w 0x88403881f68003 0x1fec09c866d1036 0x22e423781df10d2 0x240038ba5160a) (w 0x40028a950b1a 0x15800b0022 0x0 0x0)))))))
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
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H1_R1_H4_R1_H3_R1_H3_R1_H3_R1_H1_R1_H1_R1_H1_R1_H3_R1_H3_R1.H2 := by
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
  have Z99 := (m.upC 2 0 [0, 6, 10] (by decide))
  have Z100 := (m.upC 2 0 [0, 6, 18] (by decide))
  have Z101 := (m.upC 2 0 [0, 6, 34] (by decide))
  have Z102 := (m.upC 2 0 [0, 10, 18] (by decide))
  have Z104 := (m.upC 2 0 [0, 18, 34] (by decide))
  have Z115 := (m.upC 2 1 [3, 0, 6] (by decide))
  have Z117 := (m.upC 2 1 [3, 0, 18] (by decide))
  have Z118 := (m.upC 2 1 [3, 0, 34] (by decide))
  have Z125 := (m.upC 2 1 [0, 6, 10] (by decide))
  have Z126 := (m.upC 2 1 [0, 6, 18] (by decide))
  have Z127 := (m.upC 2 1 [0, 6, 34] (by decide))
  have Z128 := (m.upC 2 1 [0, 10, 18] (by decide))
  have Z129 := (m.upC 2 1 [0, 10, 34] (by decide))
  have Z130 := (m.upC 2 1 [0, 18, 34] (by decide))
  have Z139 := (m.lowC 2 1 [3, 6, 10, 18, 34] (by decide))
  have Z158 := (m.upC 3 0 [7, 11, 19] (by decide))
  have Z159 := (m.upC 3 0 [7, 11, 35] (by decide))
  have Z172 := (m.upC 3 1 [2, 7, 11] (by decide))
  have Z175 := (m.upC 3 1 [2, 11, 19] (by decide))
  have Z184 := (m.upC 3 1 [7, 11, 19] (by decide))
  have Z185 := (m.upC 3 1 [7, 11, 35] (by decide))
  have Z187 := (m.upC 3 1 [11, 19, 35] (by decide))
  have Z190 := (m.lowC 3 1 [2, 1, 7, 19, 35] (by decide))
  have Z191 := (m.lowC 3 1 [2, 1, 11, 19, 35] (by decide))
  have Z194 := (m.sepC 4 (by decide))
  have Z205 := (m.upC 4 0 [6, 0, 12] (by decide))
  have Z206 := (m.upC 4 0 [6, 0, 20] (by decide))
  have Z207 := (m.upC 4 0 [6, 0, 36] (by decide))
  have Z211 := (m.upC 4 0 [0, 12, 20] (by decide))
  have Z212 := (m.upC 4 0 [0, 12, 36] (by decide))
  have Z221 := (m.upC 4 1 [5, 6, 0] (by decide))
  have Z225 := (m.upC 4 1 [5, 0, 12] (by decide))
  have Z226 := (m.upC 4 1 [5, 0, 20] (by decide))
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
  have Z283 := (m.upC 5 1 [4, 21, 37] (by decide))
  have Z287 := (m.upC 5 1 [7, 13, 21] (by decide))
  have Z288 := (m.upC 5 1 [7, 13, 37] (by decide))
  have Z296 := (m.lowC 5 1 [4, 7, 1, 21, 37] (by decide))
  have Z299 := (m.lowC 5 1 [7, 1, 13, 21, 37] (by decide))
  have Z300 := (m.sepC 6 (by decide))
  have Z302 := (m.upC 6 0 [7, 4, 14] (by decide))
  have Z305 := (m.upC 6 0 [7, 2, 14] (by decide))
  have Z307 := (m.upC 6 0 [7, 2, 38] (by decide))
  have Z308 := (m.upC 6 0 [7, 14, 22] (by decide))
  have Z309 := (m.upC 6 0 [7, 14, 38] (by decide))
  have Z310 := (m.upC 6 0 [7, 22, 38] (by decide))
  have Z314 := (m.upC 6 0 [4, 14, 22] (by decide))
  have Z315 := (m.upC 6 0 [4, 14, 38] (by decide))
  have Z317 := (m.upC 6 0 [2, 14, 22] (by decide))
  have Z318 := (m.upC 6 0 [2, 14, 38] (by decide))
  have Z320 := (m.upC 6 0 [14, 22, 38] (by decide))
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
  have Z350 := (m.lowC 6 1 [7, 4, 14, 22, 38] (by decide))
  have Z351 := (m.lowC 6 1 [7, 2, 14, 22, 38] (by decide))
  have Z353 := (m.sepC 7 (by decide))
  have Z374 := (m.lowC 7 0 [6, 5, 3, 15, 23] (by decide))
  have Z378 := (m.lowC 7 0 [6, 3, 15, 23, 39] (by decide))
  have Z383 := (m.upC 7 1 [6, 5, 39] (by decide))
  have Z385 := (m.upC 7 1 [6, 3, 23] (by decide))
  have Z389 := (m.upC 7 1 [6, 23, 39] (by decide))
  have Z391 := (m.upC 7 1 [5, 3, 23] (by decide))
  have Z395 := (m.upC 7 1 [5, 23, 39] (by decide))
  have Z398 := (m.upC 7 1 [3, 23, 39] (by decide))
  have Z400 := (m.lowC 7 1 [6, 5, 3, 15, 23] (by decide))
  have Z401 := (m.lowC 7 1 [6, 5, 3, 15, 39] (by decide))
  have Z402 := (m.lowC 7 1 [6, 5, 3, 23, 39] (by decide))
  have Z403 := (m.lowC 7 1 [6, 5, 15, 23, 39] (by decide))
  have Z404 := (m.lowC 7 1 [6, 3, 15, 23, 39] (by decide))
  have Z405 := (m.lowC 7 1 [5, 3, 15, 23, 39] (by decide))
  have Z406 := (m.sepC 8 (by decide))
  have Z417 := (m.upC 8 0 [10, 12, 0] (by decide))
  have Z421 := (m.upC 8 0 [10, 0, 40] (by decide))
  have Z423 := (m.upC 8 0 [12, 0, 24] (by decide))
  have Z424 := (m.upC 8 0 [12, 0, 40] (by decide))
  have Z434 := (m.upC 8 1 [9, 10, 0] (by decide))
  have Z437 := (m.upC 8 1 [9, 12, 0] (by decide))
  have Z440 := (m.upC 8 1 [9, 0, 24] (by decide))
  have Z443 := (m.upC 8 1 [10, 12, 0] (by decide))
  have Z446 := (m.upC 8 1 [10, 0, 24] (by decide))
  have Z447 := (m.upC 8 1 [10, 0, 40] (by decide))
  have Z449 := (m.upC 8 1 [12, 0, 24] (by decide))
  have Z450 := (m.upC 8 1 [12, 0, 40] (by decide))
  have Z452 := (m.upC 8 1 [0, 24, 40] (by decide))
  have Z455 := (m.lowC 8 1 [9, 10, 12, 24, 40] (by decide))
  have Z471 := (m.upC 9 0 [11, 13, 25] (by decide))
  have Z486 := (m.upC 9 1 [8, 11, 13] (by decide))
  have Z489 := (m.upC 9 1 [8, 11, 41] (by decide))
  have Z492 := (m.upC 9 1 [8, 13, 41] (by decide))
  have Z497 := (m.upC 9 1 [11, 13, 25] (by decide))
  have Z498 := (m.upC 9 1 [11, 13, 41] (by decide))
  have Z501 := (m.upC 9 1 [11, 25, 41] (by decide))
  have Z504 := (m.upC 9 1 [13, 25, 41] (by decide))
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
  have Z562 := (m.lowC 10 1 [11, 8, 2, 26, 42] (by decide))
  have Z564 := (m.lowC 10 1 [8, 14, 2, 26, 42] (by decide))
  have Z565 := (m.sepC 11 (by decide))
  have Z571 := (m.upC 11 0 [10, 15, 27] (by decide))
  have Z587 := (m.lowC 11 0 [10, 9, 15, 3, 43] (by decide))
  have Z588 := (m.lowC 11 0 [10, 9, 15, 27, 43] (by decide))
  have Z590 := (m.lowC 11 0 [10, 15, 3, 27, 43] (by decide))
  have Z593 := (m.upC 11 1 [10, 9, 3] (by decide))
  have Z594 := (m.upC 11 1 [10, 9, 27] (by decide))
  have Z595 := (m.upC 11 1 [10, 9, 43] (by decide))
  have Z599 := (m.upC 11 1 [10, 3, 27] (by decide))
  have Z605 := (m.upC 11 1 [9, 3, 27] (by decide))
  have Z612 := (m.lowC 11 1 [10, 9, 15, 3, 27] (by decide))
  have Z613 := (m.lowC 11 1 [10, 9, 15, 3, 43] (by decide))
  have Z614 := (m.lowC 11 1 [10, 9, 15, 27, 43] (by decide))
  have Z615 := (m.lowC 11 1 [10, 9, 3, 27, 43] (by decide))
  have Z616 := (m.lowC 11 1 [10, 15, 3, 27, 43] (by decide))
  have Z617 := (m.lowC 11 1 [9, 15, 3, 27, 43] (by decide))
  have Z618 := (m.sepC 12 (by decide))
  have Z621 := (m.upC 12 0 [13, 14, 28] (by decide))
  have Z630 := (m.upC 12 0 [14, 8, 28] (by decide))
  have Z632 := (m.upC 12 0 [14, 4, 28] (by decide))
  have Z645 := (m.upC 12 1 [13, 14, 8] (by decide))
  have Z646 := (m.upC 12 1 [13, 14, 4] (by decide))
  have Z648 := (m.upC 12 1 [13, 14, 44] (by decide))
  have Z651 := (m.upC 12 1 [13, 8, 44] (by decide))
  have Z653 := (m.upC 12 1 [13, 4, 44] (by decide))
  have Z657 := (m.upC 12 1 [14, 8, 44] (by decide))
  have Z659 := (m.upC 12 1 [14, 4, 44] (by decide))
  have Z671 := (m.sepC 13 (by decide))
  have Z688 := (m.upC 13 0 [9, 5, 29] (by decide))
  have Z703 := (m.upC 13 1 [12, 9, 29] (by decide))
  have Z704 := (m.upC 13 1 [12, 9, 45] (by decide))
  have Z714 := (m.upC 13 1 [9, 5, 29] (by decide))
  have Z716 := (m.upC 13 1 [9, 29, 45] (by decide))
  have Z718 := (m.lowC 13 1 [12, 15, 9, 5, 29] (by decide))
  have Z719 := (m.lowC 13 1 [12, 15, 9, 5, 45] (by decide))
  have Z720 := (m.lowC 13 1 [12, 15, 9, 29, 45] (by decide))
  have Z721 := (m.lowC 13 1 [12, 15, 5, 29, 45] (by decide))
  have Z722 := (m.lowC 13 1 [12, 9, 5, 29, 45] (by decide))
  have Z723 := (m.lowC 13 1 [15, 9, 5, 29, 45] (by decide))
  have Z724 := (m.sepC 14 (by decide))
  have Z725 := (m.upC 14 0 [15, 12, 10] (by decide))
  have Z726 := (m.upC 14 0 [15, 12, 6] (by decide))
  have Z735 := (m.upC 14 0 [12, 10, 6] (by decide))
  have Z747 := (m.lowC 14 0 [15, 12, 10, 30, 46] (by decide))
  have Z748 := (m.lowC 14 0 [15, 12, 6, 30, 46] (by decide))
  have Z749 := (m.lowC 14 0 [15, 10, 6, 30, 46] (by decide))
  have Z750 := (m.lowC 14 0 [12, 10, 6, 30, 46] (by decide))
  have Z772 := (m.lowC 14 1 [15, 12, 10, 6, 46] (by decide))
  have Z773 := (m.lowC 14 1 [15, 12, 10, 30, 46] (by decide))
  have Z774 := (m.lowC 14 1 [15, 12, 6, 30, 46] (by decide))
  have Z775 := (m.lowC 14 1 [15, 10, 6, 30, 46] (by decide))
  have Z776 := (m.lowC 14 1 [12, 10, 6, 30, 46] (by decide))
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
  have Z883 := (m.pinC 17 0 (by decide))
  have Z884 := (m.pinC 17 1 (by decide))
  have Z900 := (m.lowC 17 0 [16, 19, 21, 25, 1, 49] (by decide))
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
  have Z940 := (m.lowC 18 0 [19, 16, 22, 2, 50] (by decide))
  have Z941 := (m.lowC 18 0 [19, 16, 26, 2, 50] (by decide))
  have Z948 := (m.upC 18 1 [19, 22, 26] (by decide))
  have Z950 := (m.upC 18 1 [19, 22, 50] (by decide))
  have Z951 := (m.upC 18 1 [19, 26, 2] (by decide))
  have Z952 := (m.upC 18 1 [19, 26, 50] (by decide))
  have Z960 := (m.upC 18 1 [22, 26, 2] (by decide))
  have Z961 := (m.upC 18 1 [22, 26, 50] (by decide))
  have Z962 := (m.upC 18 1 [22, 2, 50] (by decide))
  have Z963 := (m.upC 18 1 [26, 2, 50] (by decide))
  have Z964 := (m.lowC 18 1 [19, 16, 22, 26, 2] (by decide))
  have Z966 := (m.lowC 18 1 [19, 16, 22, 2, 50] (by decide))
  have Z967 := (m.lowC 18 1 [19, 16, 26, 2, 50] (by decide))
  have Z969 := (m.lowC 18 1 [16, 22, 26, 2, 50] (by decide))
  have Z971 := (m.upC 19 0 [18, 17, 23] (by decide))
  have Z972 := (m.upC 19 0 [18, 17, 27] (by decide))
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
  have Z1021 := (m.lowC 19 1 [18, 23, 27, 3, 51] (by decide))
  have Z1023 := (m.sepC 20 (by decide))
  have Z1032 := (m.upC 20 0 [21, 28, 52] (by decide))
  have Z1037 := (m.upC 20 0 [22, 28, 4] (by decide))
  have Z1038 := (m.upC 20 0 [22, 28, 52] (by decide))
  have Z1043 := (m.upC 20 0 [28, 4, 52] (by decide))
  have Z1052 := (m.upC 20 1 [21, 22, 4] (by decide))
  have Z1070 := (m.lowC 20 1 [21, 22, 16, 28, 4] (by decide))
  have Z1071 := (m.lowC 20 1 [21, 22, 16, 28, 52] (by decide))
  have Z1074 := (m.lowC 20 1 [21, 16, 28, 4, 52] (by decide))
  have Z1076 := (m.sepC 21 (by decide))
  have Z1077 := (m.upC 21 0 [20, 23, 17] (by decide))
  have Z1081 := (m.upC 21 0 [20, 17, 29] (by decide))
  have Z1083 := (m.upC 21 0 [20, 17, 53] (by decide))
  have Z1087 := (m.upC 21 0 [23, 17, 29] (by decide))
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
  have Z1129 := (m.sepC 22 (by decide))
  have Z1130 := (m.upC 22 0 [23, 20, 18] (by decide))
  have Z1132 := (m.upC 22 0 [23, 20, 6] (by decide))
  have Z1135 := (m.upC 22 0 [23, 18, 6] (by decide))
  have Z1141 := (m.upC 22 0 [20, 18, 6] (by decide))
  have Z1151 := (m.lowC 22 0 [23, 20, 18, 30, 54] (by decide))
  have Z1153 := (m.lowC 22 0 [23, 20, 30, 6, 54] (by decide))
  have Z1154 := (m.lowC 22 0 [23, 18, 30, 6, 54] (by decide))
  have Z1155 := (m.lowC 22 0 [20, 18, 30, 6, 54] (by decide))
  have Z1156 := (m.upC 22 1 [23, 20, 18] (by decide))
  have Z1158 := (m.upC 22 1 [23, 20, 6] (by decide))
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
  have Z1196 := (m.upC 23 0 [21, 31, 7] (by decide))
  have Z1197 := (m.upC 23 0 [21, 31, 55] (by decide))
  have Z1199 := (m.upC 23 0 [19, 31, 7] (by decide))
  have Z1200 := (m.upC 23 0 [19, 31, 55] (by decide))
  have Z1202 := (m.upC 23 0 [31, 7, 55] (by decide))
  have Z1205 := (m.lowC 23 0 [22, 21, 19, 7, 55] (by decide))
  have Z1208 := (m.lowC 23 0 [21, 19, 31, 7, 55] (by decide))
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
  have Z1225 := (m.upC 23 1 [19, 31, 7] (by decide))
  have Z1226 := (m.upC 23 1 [19, 31, 55] (by decide))
  have Z1227 := (m.upC 23 1 [19, 7, 55] (by decide))
  have Z1228 := (m.upC 23 1 [31, 7, 55] (by decide))
  have Z1229 := (m.lowC 23 1 [22, 21, 19, 31, 7] (by decide))
  have Z1231 := (m.lowC 23 1 [22, 21, 19, 7, 55] (by decide))
  have Z1234 := (m.lowC 23 1 [21, 19, 31, 7, 55] (by decide))
  have Z1235 := (m.sepC 24 (by decide))
  have Z1236 := (m.upC 24 0 [25, 26, 28] (by decide))
  have Z1242 := (m.upC 24 0 [25, 28, 56] (by decide))
  have Z1247 := (m.upC 24 0 [26, 28, 8] (by decide))
  have Z1248 := (m.upC 24 0 [26, 28, 56] (by decide))
  have Z1254 := (m.upC 24 0 [28, 8, 56] (by decide))
  have Z1264 := (m.upC 24 1 [25, 26, 8] (by decide))
  have Z1286 := (m.lowC 24 1 [25, 28, 16, 8, 56] (by decide))
  have Z1287 := (m.lowC 24 1 [26, 28, 16, 8, 56] (by decide))
  have Z1288 := (m.sepC 25 (by decide))
  have Z1290 := (m.upC 25 0 [24, 27, 17] (by decide))
  have Z1299 := (m.upC 25 0 [27, 29, 17] (by decide))
  have Z1303 := (m.upC 25 0 [27, 17, 57] (by decide))
  have Z1306 := (m.upC 25 0 [29, 17, 57] (by decide))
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
  have Z1343 := (m.upC 26 0 [27, 24, 18] (by decide))
  have Z1344 := (m.upC 26 0 [27, 24, 10] (by decide))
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
  have Z1392 := (m.lowC 26 1 [27, 30, 18, 10, 58] (by decide))
  have Z1393 := (m.lowC 26 1 [24, 30, 18, 10, 58] (by decide))
  have Z1394 := (m.sepC 27 (by decide))
  have Z1395 := (m.upC 27 0 [26, 25, 31] (by decide))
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
  have Z1420 := (m.lowC 27 0 [25, 31, 19, 11, 59] (by decide))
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
  have Z1444 := (m.lowC 27 1 [26, 25, 19, 11, 59] (by decide))
  have Z1446 := (m.lowC 27 1 [25, 31, 19, 11, 59] (by decide))
  have Z1447 := (m.sepC 28 (by decide))
  have Z1452 := (m.upC 28 0 [29, 24, 20] (by decide))
  have Z1453 := (m.upC 28 0 [29, 24, 12] (by decide))
  have Z1455 := (m.upC 28 0 [29, 20, 12] (by decide))
  have Z1464 := (m.upC 28 0 [24, 20, 12] (by decide))
  have Z1469 := (m.lowC 28 0 [29, 30, 24, 20, 60] (by decide))
  have Z1470 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
  have Z1471 := (m.lowC 28 0 [29, 30, 20, 12, 60] (by decide))
  have Z1473 := (m.lowC 28 0 [30, 24, 20, 12, 60] (by decide))
  have Z1500 := (m.sepC 29 (by decide))
  have Z1501 := (m.upC 29 0 [28, 31, 25] (by decide))
  have Z1502 := (m.upC 29 0 [28, 31, 21] (by decide))
  have Z1503 := (m.upC 29 0 [28, 31, 13] (by decide))
  have Z1508 := (m.upC 29 0 [28, 21, 13] (by decide))
  have Z1526 := (m.lowC 29 0 [31, 25, 21, 13, 61] (by decide))
  have Z1538 := (m.upC 29 1 [31, 25, 13] (by decide))
  have Z1540 := (m.upC 29 1 [31, 21, 13] (by decide))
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
  have Z1617 := (m.upC 31 0 [29, 27, 23] (by decide))
  have Z1618 := (m.upC 31 0 [29, 27, 15] (by decide))
  have Z1620 := (m.upC 31 0 [29, 23, 15] (by decide))
  have Z1623 := (m.upC 31 0 [27, 23, 15] (by decide))
  have Z1629 := (m.lowC 31 0 [30, 29, 27, 15, 63] (by decide))
  have Z1630 := (m.lowC 31 0 [30, 29, 23, 15, 63] (by decide))
  have Z1631 := (m.lowC 31 0 [30, 27, 23, 15, 63] (by decide))
  have Z1643 := (m.upC 31 1 [29, 27, 23] (by decide))
  have Z1653 := (m.lowC 31 1 [30, 29, 27, 23, 15] (by decide))
  have Z1654 := (m.lowC 31 1 [30, 29, 27, 23, 63] (by decide))
  have Z1655 := (m.lowC 31 1 [30, 29, 27, 15, 63] (by decide))
  have Z1656 := (m.lowC 31 1 [30, 29, 23, 15, 63] (by decide))
  have Z1657 := (m.lowC 31 1 [30, 27, 23, 15, 63] (by decide))
  have Z1712 := (m.pinC 33 0 (by decide))
  have Z1713 := (m.pinC 33 1 (by decide))
  have Z1729 := (m.lowC 33 0 [32, 35, 37, 41, 49, 1] (by decide))
  have Z1735 := (m.upC 33 1 [35, 37] (by decide))
  have Z1736 := (m.upC 33 1 [35, 41] (by decide))
  have Z1739 := (m.upC 33 1 [37, 41] (by decide))
  have Z1745 := (m.lowC 33 1 [32, 35, 37, 41, 49, 1] (by decide))
  have Z1746 := (m.sepC 34 (by decide))
  have Z1751 := (m.upC 34 0 [35, 38, 42] (by decide))
  have Z1763 := (m.upC 34 0 [38, 42, 50] (by decide))
  have Z1764 := (m.upC 34 0 [38, 42, 2] (by decide))
  have Z1765 := (m.upC 34 0 [38, 50, 2] (by decide))
  have Z1768 := (m.lowC 34 0 [35, 32, 38, 42, 2] (by decide))
  have Z1770 := (m.lowC 34 0 [35, 32, 42, 50, 2] (by decide))
  have Z1777 := (m.upC 34 1 [35, 38, 42] (by decide))
  have Z1778 := (m.upC 34 1 [35, 38, 50] (by decide))
  have Z1779 := (m.upC 34 1 [35, 38, 2] (by decide))
  have Z1780 := (m.upC 34 1 [35, 42, 50] (by decide))
  have Z1781 := (m.upC 34 1 [35, 42, 2] (by decide))
  have Z1789 := (m.upC 34 1 [38, 42, 50] (by decide))
  have Z1790 := (m.upC 34 1 [38, 42, 2] (by decide))
  have Z1791 := (m.upC 34 1 [38, 50, 2] (by decide))
  have Z1792 := (m.upC 34 1 [42, 50, 2] (by decide))
  have Z1794 := (m.lowC 34 1 [35, 32, 38, 42, 2] (by decide))
  have Z1795 := (m.lowC 34 1 [35, 32, 38, 50, 2] (by decide))
  have Z1796 := (m.lowC 34 1 [35, 32, 42, 50, 2] (by decide))
  have Z1800 := (m.upC 35 0 [34, 33, 39] (by decide))
  have Z1801 := (m.upC 35 0 [34, 33, 43] (by decide))
  have Z1802 := (m.upC 35 0 [34, 33, 51] (by decide))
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
  have Z1855 := (m.upC 36 0 [37, 38, 52] (by decide))
  have Z1868 := (m.upC 36 0 [38, 52, 4] (by decide))
  have Z1874 := (m.lowC 36 0 [37, 38, 32, 44, 4] (by decide))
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
  have Z1922 := (m.upC 37 0 [33, 45, 53] (by decide))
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
  have Z1958 := (m.sepC 38 (by decide))
  have Z1965 := (m.upC 38 0 [39, 34, 6] (by decide))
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
  have Z2018 := (m.upC 39 0 [38, 35, 7] (by decide))
  have Z2019 := (m.upC 39 0 [38, 47, 55] (by decide))
  have Z2020 := (m.upC 39 0 [38, 47, 7] (by decide))
  have Z2021 := (m.upC 39 0 [38, 55, 7] (by decide))
  have Z2025 := (m.upC 39 0 [37, 47, 55] (by decide))
  have Z2027 := (m.upC 39 0 [37, 55, 7] (by decide))
  have Z2028 := (m.upC 39 0 [35, 47, 55] (by decide))
  have Z2029 := (m.upC 39 0 [35, 47, 7] (by decide))
  have Z2030 := (m.upC 39 0 [35, 55, 7] (by decide))
  have Z2031 := (m.upC 39 0 [47, 55, 7] (by decide))
  have Z2033 := (m.lowC 39 0 [38, 37, 35, 47, 7] (by decide))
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
  have Z2061 := (m.lowC 39 1 [38, 37, 47, 55, 7] (by decide))
  have Z2062 := (m.lowC 39 1 [38, 35, 47, 55, 7] (by decide))
  have Z2063 := (m.lowC 39 1 [37, 35, 47, 55, 7] (by decide))
  have Z2064 := (m.sepC 40 (by decide))
  have Z2067 := (m.upC 40 0 [41, 42, 56] (by decide))
  have Z2080 := (m.upC 40 0 [42, 56, 8] (by decide))
  have Z2086 := (m.lowC 40 0 [41, 42, 44, 32, 8] (by decide))
  have Z2091 := (m.upC 40 1 [41, 42, 44] (by decide))
  have Z2094 := (m.upC 40 1 [41, 42, 8] (by decide))
  have Z2103 := (m.upC 40 1 [42, 44, 8] (by decide))
  have Z2114 := (m.lowC 40 1 [41, 42, 32, 56, 8] (by decide))
  have Z2117 := (m.sepC 41 (by decide))
  have Z2122 := (m.upC 41 0 [40, 45, 33] (by decide))
  have Z2125 := (m.upC 41 0 [40, 33, 57] (by decide))
  have Z2126 := (m.upC 41 0 [40, 33, 9] (by decide))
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
  have Z2170 := (m.sepC 42 (by decide))
  have Z2179 := (m.upC 42 0 [43, 34, 10] (by decide))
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
  have Z2227 := (m.upC 43 0 [42, 41, 11] (by decide))
  have Z2228 := (m.upC 43 0 [42, 47, 35] (by decide))
  have Z2229 := (m.upC 43 0 [42, 47, 59] (by decide))
  have Z2230 := (m.upC 43 0 [42, 47, 11] (by decide))
  have Z2233 := (m.upC 43 0 [42, 59, 11] (by decide))
  have Z2236 := (m.upC 43 0 [41, 47, 11] (by decide))
  have Z2240 := (m.upC 43 0 [47, 35, 59] (by decide))
  have Z2241 := (m.upC 43 0 [47, 35, 11] (by decide))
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
  have Z2273 := (m.lowC 43 1 [42, 41, 35, 59, 11] (by decide))
  have Z2275 := (m.lowC 43 1 [41, 47, 35, 59, 11] (by decide))
  have Z2276 := (m.sepC 44 (by decide))
  have Z2307 := (m.upC 44 1 [45, 40, 36] (by decide))
  have Z2308 := (m.upC 44 1 [45, 40, 60] (by decide))
  have Z2309 := (m.upC 44 1 [45, 40, 12] (by decide))
  have Z2310 := (m.upC 44 1 [45, 36, 60] (by decide))
  have Z2312 := (m.upC 44 1 [45, 60, 12] (by decide))
  have Z2319 := (m.upC 44 1 [40, 36, 60] (by decide))
  have Z2320 := (m.upC 44 1 [40, 36, 12] (by decide))
  have Z2321 := (m.upC 44 1 [40, 60, 12] (by decide))
  have Z2322 := (m.upC 44 1 [36, 60, 12] (by decide))
  have Z2324 := (m.lowC 44 1 [45, 46, 40, 36, 12] (by decide))
  have Z2329 := (m.sepC 45 (by decide))
  have Z2342 := (m.upC 45 0 [47, 41, 13] (by decide))
  have Z2344 := (m.upC 45 0 [47, 37, 13] (by decide))
  have Z2354 := (m.lowC 45 0 [44, 41, 37, 61, 13] (by decide))
  have Z2356 := (m.upC 45 1 [44, 47, 41] (by decide))
  have Z2357 := (m.upC 45 1 [44, 47, 37] (by decide))
  have Z2359 := (m.upC 45 1 [44, 47, 13] (by decide))
  have Z2362 := (m.upC 45 1 [44, 41, 13] (by decide))
  have Z2364 := (m.upC 45 1 [44, 37, 13] (by decide))
  have Z2368 := (m.upC 45 1 [47, 41, 13] (by decide))
  have Z2370 := (m.upC 45 1 [47, 37, 13] (by decide))
  have Z2388 := (m.upC 46 0 [47, 42, 62] (by decide))
  have Z2390 := (m.upC 46 0 [47, 38, 62] (by decide))
  have Z2392 := (m.upC 46 0 [47, 62, 14] (by decide))
  have Z2399 := (m.upC 46 0 [42, 38, 62] (by decide))
  have Z2401 := (m.upC 46 0 [42, 62, 14] (by decide))
  have Z2402 := (m.upC 46 0 [38, 62, 14] (by decide))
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
  have Z2499 := (m.upC 48 0 [50, 52, 56] (by decide))
  have Z2539 := (m.lowC 48 1 [49, 52, 56, 32, 16] (by decide))
  have Z2594 := (m.sepC 50 (by decide))
  have Z2604 := (m.upC 50 0 [51, 34, 18] (by decide))
  have Z2615 := (m.lowC 50 0 [51, 48, 54, 58, 34] (by decide))
  have Z2616 := (m.lowC 50 0 [51, 48, 54, 58, 18] (by decide))
  have Z2619 := (m.lowC 50 0 [51, 54, 58, 34, 18] (by decide))
  have Z2620 := (m.lowC 50 0 [48, 54, 58, 34, 18] (by decide))
  have Z2630 := (m.upC 50 1 [51, 34, 18] (by decide))
  have Z2641 := (m.lowC 50 1 [51, 48, 54, 58, 34] (by decide))
  have Z2642 := (m.lowC 50 1 [51, 48, 54, 58, 18] (by decide))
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
  have Z2670 := (m.lowC 51 0 [50, 49, 55, 35, 19] (by decide))
  have Z2671 := (m.lowC 51 0 [50, 49, 59, 35, 19] (by decide))
  have Z2673 := (m.lowC 51 0 [49, 55, 59, 35, 19] (by decide))
  have Z2678 := (m.upC 51 1 [50, 55, 59] (by decide))
  have Z2679 := (m.upC 51 1 [50, 55, 35] (by decide))
  have Z2680 := (m.upC 51 1 [50, 55, 19] (by decide))
  have Z2681 := (m.upC 51 1 [50, 59, 35] (by decide))
  have Z2682 := (m.upC 51 1 [50, 59, 19] (by decide))
  have Z2683 := (m.upC 51 1 [50, 35, 19] (by decide))
  have Z2690 := (m.upC 51 1 [55, 59, 35] (by decide))
  have Z2691 := (m.upC 51 1 [55, 59, 19] (by decide))
  have Z2695 := (m.lowC 51 1 [50, 49, 55, 59, 19] (by decide))
  have Z2696 := (m.lowC 51 1 [50, 49, 55, 35, 19] (by decide))
  have Z2697 := (m.lowC 51 1 [50, 49, 59, 35, 19] (by decide))
  have Z2699 := (m.lowC 51 1 [49, 55, 59, 35, 19] (by decide))
  have Z2706 := (m.upC 52 0 [53, 48, 36] (by decide))
  have Z2719 := (m.upC 52 0 [48, 36, 20] (by decide))
  have Z2721 := (m.lowC 52 0 [53, 54, 48, 60, 36] (by decide))
  have Z2722 := (m.lowC 52 0 [53, 54, 48, 60, 20] (by decide))
  have Z2724 := (m.lowC 52 0 [53, 54, 60, 36, 20] (by decide))
  have Z2726 := (m.lowC 52 0 [54, 48, 60, 36, 20] (by decide))
  have Z2753 := (m.sepC 53 (by decide))
  have Z2756 := (m.upC 53 0 [52, 55, 37] (by decide))
  have Z2757 := (m.upC 53 0 [52, 55, 21] (by decide))
  have Z2779 := (m.lowC 53 0 [55, 49, 61, 37, 21] (by decide))
  have Z2795 := (m.upC 53 1 [55, 37, 21] (by decide))
  have Z2801 := (m.lowC 53 1 [52, 55, 49, 61, 21] (by decide))
  have Z2804 := (m.lowC 53 1 [52, 49, 61, 37, 21] (by decide))
  have Z2859 := (m.sepC 55 (by decide))
  have Z2872 := (m.upC 55 0 [53, 51, 23] (by decide))
  have Z2878 := (m.upC 55 0 [51, 39, 23] (by decide))
  have Z2880 := (m.lowC 55 0 [54, 53, 51, 63, 39] (by decide))
  have Z2881 := (m.lowC 55 0 [54, 53, 51, 63, 23] (by decide))
  have Z2883 := (m.lowC 55 0 [54, 53, 63, 39, 23] (by decide))
  have Z2884 := (m.lowC 55 0 [54, 51, 63, 39, 23] (by decide))
  have Z2897 := (m.upC 55 1 [53, 51, 39] (by decide))
  have Z2898 := (m.upC 55 1 [53, 51, 23] (by decide))
  have Z2904 := (m.upC 55 1 [51, 39, 23] (by decide))
  have Z2906 := (m.lowC 55 1 [54, 53, 51, 63, 39] (by decide))
  have Z2907 := (m.lowC 55 1 [54, 53, 51, 63, 23] (by decide))
  have Z2909 := (m.lowC 55 1 [54, 53, 63, 39, 23] (by decide))
  have Z2910 := (m.lowC 55 1 [54, 51, 63, 39, 23] (by decide))
  have Z2911 := (m.lowC 55 1 [53, 51, 63, 39, 23] (by decide))
  have Z2912 := (m.sepC 56 (by decide))
  have Z2922 := (m.upC 56 0 [57, 40, 24] (by decide))
  have Z2933 := (m.lowC 56 0 [57, 58, 60, 48, 40] (by decide))
  have Z2934 := (m.lowC 56 0 [57, 58, 60, 48, 24] (by decide))
  have Z2935 := (m.lowC 56 0 [57, 58, 60, 40, 24] (by decide))
  have Z2938 := (m.lowC 56 0 [58, 60, 48, 40, 24] (by decide))
  have Z2965 := (m.sepC 57 (by decide))
  have Z2968 := (m.upC 57 0 [56, 59, 41] (by decide))
  have Z2969 := (m.upC 57 0 [56, 59, 25] (by decide))
  have Z2991 := (m.lowC 57 0 [59, 61, 49, 41, 25] (by decide))
  have Z3007 := (m.upC 57 1 [59, 41, 25] (by decide))
  have Z3012 := (m.lowC 57 1 [56, 59, 61, 49, 41] (by decide))
  have Z3016 := (m.lowC 57 1 [56, 61, 49, 41, 25] (by decide))
  have Z3071 := (m.sepC 59 (by decide))
  have Z3085 := (m.upC 59 0 [57, 51, 43] (by decide))
  have Z3086 := (m.upC 59 0 [57, 51, 27] (by decide))
  have Z3091 := (m.upC 59 0 [51, 43, 27] (by decide))
  have Z3092 := (m.lowC 59 0 [58, 57, 63, 51, 43] (by decide))
  have Z3093 := (m.lowC 59 0 [58, 57, 63, 51, 27] (by decide))
  have Z3094 := (m.lowC 59 0 [58, 57, 63, 43, 27] (by decide))
  have Z3096 := (m.lowC 59 0 [58, 63, 51, 43, 27] (by decide))
  have Z3117 := (m.upC 59 1 [51, 43, 27] (by decide))
  have Z3118 := (m.lowC 59 1 [58, 57, 63, 51, 43] (by decide))
  have Z3119 := (m.lowC 59 1 [58, 57, 63, 51, 27] (by decide))
  have Z3120 := (m.lowC 59 1 [58, 57, 63, 43, 27] (by decide))
  have Z3121 := (m.lowC 59 1 [58, 57, 51, 43, 27] (by decide))
  have Z3122 := (m.lowC 59 1 [58, 63, 51, 43, 27] (by decide))
  have Z3123 := (m.lowC 59 1 [57, 63, 51, 43, 27] (by decide))
  have Z3153 := (m.upC 60 1 [61, 62, 44] (by decide))
  have Z3164 := (m.upC 60 1 [62, 52, 44] (by decide))
  have Z3230 := (m.pinC 62 0 (by decide))
  have Z3231 := (m.pinC 62 1 (by decide))
  have Z3235 := (m.upC 62 0 [63, 46] (by decide))
  have Z3236 := (m.upC 62 0 [63, 30] (by decide))
  have Z3246 := (m.upC 62 0 [46, 30] (by decide))
  have Z3247 := (m.lowC 62 0 [63, 60, 58, 54, 46, 30] (by decide))
  have Z3253 := (m.upC 62 1 [60, 58] (by decide))
  have Z3254 := (m.upC 62 1 [60, 54] (by decide))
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
  have Z3395 := (m.bitC 7 3 (by decide))
  have Z3434 := (m.bitC 11 2 (by decide))
  have Z3437 := (m.bitC 11 4 (by decide))
  have Z3460 := (m.bitC 14 0 (by decide))
  have Z3462 := (m.bitC 14 1 (by decide))
  have Z3463 := (m.bitC 14 2 (by decide))
  have Z3464 := (m.bitC 14 3 (by decide))
  have Z3465 := (m.bitC 14 4 (by decide))
  have Z3467 := (m.bitC 14 5 (by decide))
  have Z3488 := (m.bitC 17 0 (by decide))
  have Z3489 := (m.bitC 17 1 (by decide))
  have Z3493 := (m.bitC 17 3 (by decide))
  have Z3495 := (m.bitC 17 4 (by decide))
  have Z3496 := (m.bitC 17 5 (by decide))
  have Z3498 := (m.bitC 18 0 (by decide))
  have Z3500 := (m.bitC 18 1 (by decide))
  have Z3505 := (m.bitC 18 4 (by decide))
  have Z3536 := (m.bitC 22 0 (by decide))
  have Z3538 := (m.bitC 22 1 (by decide))
  have Z3539 := (m.bitC 22 2 (by decide))
  have Z3540 := (m.bitC 22 3 (by decide))
  have Z3542 := (m.bitC 22 4 (by decide))
  have Z3543 := (m.bitC 22 5 (by decide))
  have Z3545 := (m.bitC 23 0 (by decide))
  have Z3546 := (m.bitC 23 1 (by decide))
  have Z3572 := (m.bitC 26 0 (by decide))
  have Z3574 := (m.bitC 26 1 (by decide))
  have Z3575 := (m.bitC 26 2 (by decide))
  have Z3577 := (m.bitC 26 3 (by decide))
  have Z3578 := (m.bitC 26 4 (by decide))
  have Z3579 := (m.bitC 26 5 (by decide))
  have Z3581 := (m.bitC 27 0 (by decide))
  have Z3582 := (m.bitC 27 1 (by decide))
  have Z3586 := (m.bitC 27 4 (by decide))
  have Z3587 := (m.bitC 27 5 (by decide))
  have Z3591 := (m.bitC 28 1 (by decide))
  have Z3593 := (m.bitC 28 2 (by decide))
  have Z3594 := (m.bitC 28 3 (by decide))
  have Z3595 := (m.bitC 28 4 (by decide))
  have Z3596 := (m.bitC 28 5 (by decide))
  have Z3603 := (m.bitC 29 4 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3614 := (m.bitC 31 0 (by decide))
  have Z3616 := (m.bitC 31 2 (by decide))
  have Z3618 := (m.bitC 31 4 (by decide))
  have Z3619 := (m.bitC 31 5 (by decide))
  have Z3620 := (m.conC 11 (by decide))
  have Z3632 := (m.bitC 33 0 (by decide))
  have Z3633 := (m.bitC 33 1 (by decide))
  have Z3635 := (m.bitC 33 2 (by decide))
  have Z3639 := (m.bitC 33 4 (by decide))
  have Z3641 := (m.bitC 33 5 (by decide))
  have Z3644 := (m.bitC 34 1 (by decide))
  have Z3651 := (m.bitC 34 5 (by decide))
  have Z3670 := (m.bitC 36 5 (by decide))
  have Z3680 := (m.bitC 38 0 (by decide))
  have Z3683 := (m.bitC 38 2 (by decide))
  have Z3684 := (m.bitC 38 3 (by decide))
  have Z3686 := (m.bitC 38 4 (by decide))
  have Z3688 := (m.bitC 38 5 (by decide))
  have Z3696 := (m.bitC 39 5 (by decide))
  have Z3697 := (m.bitC 40 0 (by decide))
  have Z3703 := (m.bitC 40 3 (by decide))
  have Z3706 := (m.bitC 40 5 (by decide))
  have Z3716 := (m.bitC 42 0 (by decide))
  have Z3719 := (m.bitC 42 2 (by decide))
  have Z3721 := (m.bitC 42 3 (by decide))
  have Z3722 := (m.bitC 42 4 (by decide))
  have Z3724 := (m.bitC 42 5 (by decide))
  have Z3745 := (m.bitC 45 2 (by decide))
  have Z3749 := (m.bitC 45 5 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3758 := (m.bitC 47 0 (by decide))
  have Z3762 := (m.bitC 47 4 (by decide))
  have Z3763 := (m.conC 10 (by decide))
  have Z3764 := (m.bitC 47 5 (by decide))
  have Z3784 := (m.bitC 50 0 (by decide))
  have Z3787 := (m.bitC 50 2 (by decide))
  have Z3789 := (m.bitC 50 3 (by decide))
  have Z3794 := (m.bitC 51 1 (by decide))
  have Z3799 := (m.bitC 51 4 (by decide))
  have Z3800 := (m.bitC 51 5 (by decide))
  have Z3803 := (m.bitC 52 1 (by decide))
  have Z3806 := (m.bitC 52 3 (by decide))
  have Z3810 := (m.bitC 53 0 (by decide))
  have Z3817 := (m.bitC 53 5 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3826 := (m.bitC 55 0 (by decide))
  have Z3829 := (m.bitC 55 3 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3831 := (m.bitC 55 4 (by decide))
  have Z3832 := (m.bitC 55 5 (by decide))
  have Z3835 := (m.bitC 56 1 (by decide))
  have Z3837 := (m.bitC 56 2 (by decide))
  have Z3842 := (m.bitC 57 0 (by decide))
  have Z3847 := (m.bitC 57 3 (by decide))
  have Z3849 := (m.bitC 57 5 (by decide))
  have Z3854 := (m.conC 2 (by decide))
  have Z3858 := (m.bitC 59 0 (by decide))
  have Z3860 := (m.bitC 59 2 (by decide))
  have Z3861 := (m.conC 8 (by decide))
  have Z3866 := (m.conC 0 (by decide))
  have Z3868 := (m.conC 1 (by decide))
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
  have Z3896 := (m.pairC 7 0 13 0 (by decide))
  have Z3897 := (m.pairC 7 0 14 0 (by decide))
  have Z3900 := (m.pairC 7 0 22 0 (by decide))
  have Z3901 := (m.pairC 7 0 26 0 (by decide))
  have Z3903 := (m.pairC 7 0 31 0 (by decide))
  have Z3906 := (m.pairC 7 0 38 0 (by decide))
  have Z3907 := (m.pairC 7 0 42 0 (by decide))
  have Z3909 := (m.pairC 7 0 47 0 (by decide))
  have Z3912 := (m.pairC 7 0 50 0 (by decide))
  have Z3914 := (m.pairC 7 0 55 0 (by decide))
  have Z3916 := (m.pairC 7 0 59 0 (by decide))
  have Z3917 := (m.pairC 7 0 61 0 (by decide))
  have Z3918 := (m.pairC 11 0 13 0 (by decide))
  have Z3919 := (m.pairC 11 0 14 0 (by decide))
  have Z3923 := (m.pairC 11 0 26 0 (by decide))
  have Z3925 := (m.pairC 11 0 31 0 (by decide))
  have Z3928 := (m.pairC 11 0 38 0 (by decide))
  have Z3929 := (m.pairC 11 0 42 0 (by decide))
  have Z3931 := (m.pairC 11 0 47 0 (by decide))
  have Z3934 := (m.pairC 11 0 50 0 (by decide))
  have Z3936 := (m.pairC 11 0 55 0 (by decide))
  have Z3938 := (m.pairC 11 0 59 0 (by decide))
  have Z3939 := (m.pairC 11 0 61 0 (by decide))
  have Z3940 := (m.pairC 13 0 14 0 (by decide))
  have Z3944 := (m.pairC 13 0 26 0 (by decide))
  have Z3946 := (m.pairC 13 0 31 0 (by decide))
  have Z3949 := (m.pairC 13 0 38 0 (by decide))
  have Z3952 := (m.pairC 13 0 47 0 (by decide))
  have Z3955 := (m.pairC 13 0 50 0 (by decide))
  have Z3957 := (m.pairC 13 0 55 0 (by decide))
  have Z3959 := (m.pairC 13 0 59 0 (by decide))
  have Z3960 := (m.pairC 13 0 61 0 (by decide))
  have Z3963 := (m.pairC 14 0 22 0 (by decide))
  have Z3964 := (m.pairC 14 0 26 0 (by decide))
  have Z3966 := (m.pairC 14 0 31 0 (by decide))
  have Z3969 := (m.pairC 14 0 38 0 (by decide))
  have Z3970 := (m.pairC 14 0 42 0 (by decide))
  have Z3972 := (m.pairC 14 0 47 0 (by decide))
  have Z3975 := (m.pairC 14 0 50 0 (by decide))
  have Z3977 := (m.pairC 14 0 55 0 (by decide))
  have Z3979 := (m.pairC 14 0 59 0 (by decide))
  have Z3980 := (m.pairC 14 0 61 0 (by decide))
  have Z4015 := (m.pairC 16 0 61 0 (by decide))
  have Z4016 := (m.pairC 16 1 61 0 (by decide))
  have Z4017 := (m.pairC 22 0 26 0 (by decide))
  have Z4019 := (m.pairC 22 0 31 0 (by decide))
  have Z4022 := (m.pairC 22 0 38 0 (by decide))
  have Z4023 := (m.pairC 22 0 42 0 (by decide))
  have Z4030 := (m.pairC 22 0 55 0 (by decide))
  have Z4032 := (m.pairC 22 0 59 0 (by decide))
  have Z4033 := (m.pairC 22 0 61 0 (by decide))
  have Z4035 := (m.pairC 26 0 31 0 (by decide))
  have Z4038 := (m.pairC 26 0 38 0 (by decide))
  have Z4039 := (m.pairC 26 0 42 0 (by decide))
  have Z4041 := (m.pairC 26 0 47 0 (by decide))
  have Z4044 := (m.pairC 26 0 50 0 (by decide))
  have Z4046 := (m.pairC 26 0 55 0 (by decide))
  have Z4048 := (m.pairC 26 0 59 0 (by decide))
  have Z4049 := (m.pairC 26 0 61 0 (by decide))
  have Z4067 := (m.pairC 31 0 38 0 (by decide))
  have Z4068 := (m.pairC 31 0 42 0 (by decide))
  have Z4070 := (m.pairC 31 0 47 0 (by decide))
  have Z4073 := (m.pairC 31 0 50 0 (by decide))
  have Z4075 := (m.pairC 31 0 55 0 (by decide))
  have Z4077 := (m.pairC 31 0 59 0 (by decide))
  have Z4078 := (m.pairC 31 0 61 0 (by decide))
  have Z4101 := (m.pairC 32 0 61 0 (by decide))
  have Z4103 := (m.pairC 38 0 42 0 (by decide))
  have Z4105 := (m.pairC 38 0 47 0 (by decide))
  have Z4108 := (m.pairC 38 0 50 0 (by decide))
  have Z4110 := (m.pairC 38 0 55 0 (by decide))
  have Z4112 := (m.pairC 38 0 59 0 (by decide))
  have Z4113 := (m.pairC 38 0 61 0 (by decide))
  have Z4115 := (m.pairC 42 0 47 0 (by decide))
  have Z4118 := (m.pairC 42 0 50 0 (by decide))
  have Z4120 := (m.pairC 42 0 55 0 (by decide))
  have Z4122 := (m.pairC 42 0 59 0 (by decide))
  have Z4123 := (m.pairC 42 0 61 0 (by decide))
  have Z4135 := (m.pairC 47 0 50 0 (by decide))
  have Z4137 := (m.pairC 47 0 55 0 (by decide))
  have Z4139 := (m.pairC 47 0 59 0 (by decide))
  have Z4140 := (m.pairC 47 0 61 0 (by decide))
  have Z4151 := (m.pairC 49 0 61 0 (by decide))
  have Z4152 := (m.pairC 49 1 61 0 (by decide))
  have Z4154 := (m.pairC 50 0 55 0 (by decide))
  have Z4156 := (m.pairC 50 0 59 0 (by decide))
  have Z4157 := (m.pairC 50 0 61 0 (by decide))
  have Z4161 := (m.pairC 52 0 61 0 (by decide))
  have Z4163 := (m.pairC 55 0 59 0 (by decide))
  have Z4164 := (m.pairC 55 0 61 0 (by decide))
  have Z4167 := (m.pairC 59 0 61 0 (by decide))
  intro h29 h55 h57 h59 h61 h62 h80 h95 h97 h109 h111 h125 h128
  have u29 := posOk (f:=f) (i:=29) ((cell (p:=z) (x:=28) (s:=0) (by decide) (by decide)).mpr h29)
  have u55 := negOk (f:=f) (i:=55) (fun eq => h55 ((cell (p:=z) (x:=54) (s:=0) (by decide) (by decide)).mp eq))
  have u57 := posOk (f:=f) (i:=57) ((cell (p:=z) (x:=56) (s:=0) (by decide) (by decide)).mpr h57)
  have u59 := negOk (f:=f) (i:=59) (fun eq => h59 ((cell (p:=z) (x:=58) (s:=0) (by decide) (by decide)).mp eq))
  have u61 := negOk (f:=f) (i:=61) (fun eq => h61 ((cell (p:=z) (x:=60) (s:=0) (by decide) (by decide)).mp eq))
  have u62 := negOk (f:=f) (i:=62) (fun eq => h62 ((cell (p:=z) (x:=61) (s:=0) (by decide) (by decide)).mp eq))
  have u80 := negOk (f:=f) (i:=80) (fun eq => h80 ((cell (p:=z) (x:=15) (s:=1) (by decide) (by decide)).mp eq))
  have u95 := negOk (f:=f) (i:=95) (fun eq => h95 ((cell (p:=z) (x:=30) (s:=1) (by decide) (by decide)).mp eq))
  have u97 := negOk (f:=f) (i:=97) (fun eq => h97 ((cell (p:=z) (x:=32) (s:=1) (by decide) (by decide)).mp eq))
  have u109 := posOk (f:=f) (i:=109) ((cell (p:=z) (x:=44) (s:=1) (by decide) (by decide)).mpr h109)
  have u111 := negOk (f:=f) (i:=111) (fun eq => h111 ((cell (p:=z) (x:=46) (s:=1) (by decide) (by decide)).mp eq))
  have u125 := posOk (f:=f) (i:=125) ((cell (p:=z) (x:=60) (s:=1) (by decide) (by decide)).mpr h125)
  have u128 := negOk (f:=f) (i:=128) (fun eq => h128 ((cell (p:=z) (x:=63) (s:=1) (by decide) (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u18 := Z883
  have u82 := Z884
  have u93 := (R u29 Z1447 29)
  have u34 := Z1712
  have u98 := Z1713
  have u45 := (R u109 Z2276 109)
  have u121 := (R u57 Z2912 57)
  have u63 := Z3230
  have u127 := Z3231
  have u123 := (R u127 (R u125 Z3253 125) 127)
  have u119 := (R u127 (R u125 Z3254 125) 127)
  have u2 := Z3893
  have u66 := Z3894
  have u126 := (R u127 (R u125 (R u109 Z3153 109) 125) 127)
  have u117 := (R u127 (R u125 (R u109 Z3164 109) 125) 127)
  have u17 := (R (R Z4015 u62 62) u126 126)
  have u81 := (R (R Z4016 u62 62) u126 126)
  have u33 := (R (R Z4101 u62 62) u126 126)
  have u50 := (R (R Z4151 u62 62) u126 126)
  have u114 := (R (R Z4152 u62 62) u126 126)
  have u53 := (R (R (R Z4161 u62 62) u117 117) u126 126)
  have u113 := (R (R (R (R (R Z2539 u81 81) u97 97) u114 114) u117 117) u121 121)
  have good : Claims4 f s2394387 := ⟨⟨⟨⟨⟨(R (R (R (R u1 Z18 1) u2 2) u17 17) u33 33),Z962,(R (R Z1901 u97 97) u117 117),(R Z3094 u59 59)⟩,⟨Z315,Z1184,Z2061,Z3582⟩,⟨(R Z510 u66 66),Z1375,Z2262,Z3849⟩,⟨Z704,(R u63 Z1571 63),Z2655,(R (R Z4033 u62 62) u126 126)⟩⟩,⟨⟨(R u65 Z126 65),(R u82 Z1008 82),(R u98 Z1949 98),(R u63 Z3272 63)⟩,⟨Z343,Z1214,(R u34 Z2131 34),Z3633⟩,⟨Z542,Z1411,(R u125 (R u109 Z2321 109) 125),Z3896⟩,⟨Z750,(R (R (R Z1657 u80 80) u95 95) u128 128),(R Z2697 u114 114),Z4103⟩⟩,⟨⟨(R u1 Z205 1),(R u18 Z1077 18),Z2011,Z3395⟩,⟨Z395,(R u57 (R u29 Z1242 29) 57),(R Z2195 u59 59),Z3716⟩,⟨Z562,Z1436,(R u63 Z2392 63),Z3928⟩,⟨Z788,Z1780,Z2872,Z4156⟩⟩,⟨⟨Z276,Z1132,Z2041,Z3505⟩,⟨(R u65 Z443 65),(R u82 Z1325 82),Z2230,Z3799⟩,⟨(R Z616 u80 80),(R u29 Z1501 29),Z2594,Z3963⟩,⟨Z922,(R u98 Z1828 98),(R (R (R u57 Z2934 57) u59 59) u61 61),Z922⟩⟩⟩,⟨⟨⟨(R (R (R (R u65 Z34 65) u66 66) u81 81) u97 97),(R Z967 u81 81),(R u34 Z1911 34),(R (R Z3119 u123 123) u128 128)⟩,⟨Z328,Z1192,(R u57 Z2067 57),Z3593⟩,⟨Z518,(R (R Z1390 u95 95) u123 123),Z2268,Z3861⟩,⟨(R Z719 u80 80),Z1617,(R Z2671 u50 50),Z4041⟩⟩,⟨⟨(R u65 Z130 65),(R u82 Z1012 82),(R Z1979 u55 55),Z3318⟩,⟨Z347,Z1218,(R u98 Z2151 98),Z3644⟩,⟨Z546,Z1420,Z2342,Z3903⟩,⟨(R (R (R Z775 u80 80) u95 95) u111 111),(R u98 Z1739 98),(R (R (R u53 Z2721 53) u55 55) u61 61),Z4112⟩⟩,⟨⟨(R u1 Z212 1),(R u18 Z1094 18),Z2019,Z3462⟩,⟨Z402,Z1264,Z2205,Z3724⟩,⟨Z587,Z1440,Z2435,Z3936⟩,⟨Z792,Z1791,(R Z2883 u55 55),(R (R Z4167 u62 62) u126 126)⟩⟩,⟨⟨Z287,(R Z1153 u55 55),Z2045,Z3540⟩,⟨(R u65 Z450 65),(R u82 Z1332 82),Z2241,Z3810⟩,⟨(R u29 Z630 29),(R Z1526 u62 62),(R (R Z2619 u55 55) u59 59),Z3970⟩,⟨Z935,(R u98 Z1838 98),(R u57 Z2968 57),Z935⟩⟩⟩,⟨⟨⟨(R u1 Z100 1),(R u18 Z974 18),(R u98 Z1932 98),(R Z3123 u128 128)⟩,⟨Z332,Z1200,Z2094,Z3603⟩,⟨Z525,Z1395,Z2275,Z3880⟩,⟨(R Z723 u80 80),Z1629,Z2680,(R (R Z4049 u62 62) u126 126)⟩⟩,⟨⟨Z172,(R u29 Z1037 29),Z1985,Z3327⟩,⟨Z351,Z1226,(R u98 Z2158 98),Z3683⟩,⟨Z551,Z1425,(R u109 Z2357 109),Z3912⟩,⟨Z780,Z1763,Z2753,Z4120⟩⟩,⟨⟨(R u65 Z231 65),(R u82 Z1113 82),Z2027,Z3467⟩,⟨Z406,(R u18 Z1290 18),(R (R Z2219 u111 111) u123 123),Z3758⟩,⟨Z594,(R u29 Z1453 29),Z2460,Z3944⟩,⟨Z796,(R Z1796 u97 97),Z2904,Z796⟩⟩,⟨⟨Z300,Z1158,Z2052,Z3546⟩,⟨Z486,Z1343,Z2253,Z3829⟩,⟨(R u109 Z648 109),(R (R Z1551 u93 93) u126 126),(R (R (R Z2642 u113 113) u119 119) u123 123),Z3979⟩,⟨(R Z940 u17 17),Z1850,(R (R (R Z3012 u114 114) u121 121) u126 126),(R Z940 u17 17)⟩⟩⟩,⟨⟨⟨(R u65 Z115 65),(R u82 Z997 82),(R u98 Z1942 98),(R u63 (R (R (R Z3247 u55 55) u59 59) u61 61) 63)⟩,⟨Z336,Z1210,(R u34 Z2122 34),Z3618⟩,⟨Z531,Z1403,(R u125 (R u109 Z2310 109) 125),Z3884⟩,⟨Z735,(R (R Z1653 u80 80) u95 95),Z2690,Z4073⟩⟩,⟨⟨Z187,(R (R Z1070 u81 81) u93 93),(R Z2006 u111 111),Z3335⟩,⟨Z383,Z1231,Z2170,Z3696⟩,⟨Z557,Z1429,Z2368,Z3918⟩,⟨Z784,(R Z1770 u33 33),Z2795,Z4137⟩⟩,⟨⟨(R u65 Z238 65),(R u82 Z1120 82),Z2031,Z3495⟩,⟨(R u1 Z424 1),(R u82 Z1316 82),Z2224,Z3784⟩,⟨(R Z612 u80 80),(R (R u29 Z1470 29) u61 61),(R (R (R Z2485 u80 80) u111 111) u128 128),Z3955⟩,⟨(R u82 Z907 82),(R u34 Z1811 34),(R (R Z2910 u119 119) u128 128),(R u82 Z907 82)⟩⟩,⟨⟨Z308,(R (R Z1179 u95 95) u119 119),Z2056,Z3577⟩,⟨Z498,(R Z1366 u59 59),Z2257,Z3835⟩,⟨(R u109 Z659 109),(R u63 Z1563 63),Z2647,Z4022⟩,⟨Z951,(R (R Z1874 u33 33) u45 45),Z3086,Z951⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z24 65),Z963,Z1905,(R Z3096 u59 59)⟩,⟨Z317,Z1187,Z2062,Z3586⟩,⟨Z512,Z1381,Z2265,Z3854⟩,⟨Z714,(R u63 Z1572 63),Z2656,Z4035⟩⟩,⟨⟨(R u65 Z127 65),(R u82 Z1009 82),Z1955,(R u63 Z3273 63)⟩,⟨Z344,Z1215,(R u34 Z2134 34),Z3635⟩,⟨Z543,Z1412,(R u125 (R u109 Z2322 109) 125),Z3897⟩,⟨(R (R Z772 u80 80) u111 111),(R (R u34 (R (R Z1729 u2 2) u33 33) 34) u50 50),(R Z2699 u114 114),Z4105⟩⟩,⟨⟨(R u1 Z206 1),(R u18 Z1081 18),Z2013,Z3434⟩,⟨Z398,(R u29 Z1247 29),(R Z2196 u59 59),Z3719⟩,⟨Z564,Z1437,(R u63 Z2399 63),Z3929⟩,⟨Z789,Z1781,Z2878,(R (R Z4157 u62 62) u126 126)⟩⟩,⟨⟨Z281,Z1135,Z2042,Z3536⟩,⟨(R u65 Z446 65),(R u82 Z1328 82),Z2233,Z3800⟩,⟨(R Z617 u80 80),(R u29 Z1502 29),Z2604,Z3964⟩,⟨Z924,(R u98 Z1829 98),(R (R (R u57 Z2935 57) u59 59) u61 61),Z924⟩⟩⟩,⟨⟨⟨Z88,(R Z969 u81 81),(R u34 Z1916 34),(R (R Z3120 u123 123) u128 128)⟩,⟨Z329,Z1196,(R u57 Z2080 57),Z3594⟩,⟨Z519,(R (R Z1392 u95 95) u123 123),Z2269,Z3866⟩,⟨(R Z720 u80 80),Z1618,(R Z2673 u50 50),Z4044⟩⟩,⟨⟨Z139,Z1021,(R Z1982 u55 55),Z3319⟩,⟨Z348,Z1222,(R u98 Z2152 98),Z3651⟩,⟨Z547,Z1421,Z2344,Z3906⟩,⟨(R (R Z776 u95 95) u111 111),(R (R u98 (R (R Z1745 u66 66) u97 97) 98) u114 114),(R (R (R u53 Z2722 53) u55 55) u61 61),(R (R Z4113 u62 62) u126 126)⟩⟩,⟨⟨(R u65 Z221 65),(R u82 Z1103 82),Z2020,Z3463⟩,⟨(R Z403 u80 80),(R (R (R Z1286 u81 81) u93 93) u121 121),Z2211,Z3745⟩,⟨Z588,Z1444,Z2456,Z3938⟩,⟨Z793,Z1792,(R Z2884 u55 55),Z793⟩⟩,⟨⟨Z288,(R Z1154 u55 55),Z2046,Z3542⟩,⟨(R u65 Z452 65),(R u82 Z1334 82),Z2242,Z3817⟩,⟨(R u29 Z632 29),Z1538,(R (R Z2620 u55 55) u59 59),Z3972⟩,⟨Z936,(R u98 Z1839 98),(R u57 Z2969 57),Z936⟩⟩⟩,⟨⟨⟨(R u1 Z101 1),(R u18 Z981 18),(R u98 Z1936 98),(R u63 Z3235 63)⟩,⟨Z333,Z1202,(R u109 Z2103 109),Z3613⟩,⟨Z528,Z1399,(R u109 Z2307 109),Z3881⟩,⟨Z724,Z1630,Z2681,Z4067⟩⟩,⟨⟨Z175,(R u53 (R u29 Z1038 29) 53),Z1991,Z3328⟩,⟨Z353,Z1227,(R u98 Z2160 98),Z3684⟩,⟨Z554,Z1426,(R u109 Z2359 109),Z3914⟩,⟨Z781,Z1764,(R u53 Z2756 53),Z4122⟩⟩,⟨⟨(R u65 Z232 65),(R u82 Z1114 82),Z2028,Z3488⟩,⟨(R u1 Z417 1),(R u18 Z1299 18),(R (R Z2221 u111 111) u123 123),Z3762⟩,⟨Z595,(R u29 Z1455 29),Z2472,Z3946⟩,⟨Z797,(R u34 Z1800 34),(R (R Z2906 u119 119) u128 128),Z797⟩⟩,⟨⟨Z302,Z1161,Z2053,Z3572⟩,⟨Z489,Z1344,Z2254,Z3830⟩,⟨(R u109 Z651 109),(R u63 (R u29 Z1557 29) 63),(R (R Z2644 u113 113) u123 123),(R (R Z3980 u62 62) u126 126)⟩,⟨(R Z941 u17 17),Z1852,(R (R (R Z3016 u114 114) u121 121) u126 126),(R Z941 u17 17)⟩⟩⟩,⟨⟨⟨(R u65 Z117 65),(R u82 Z998 82),(R u98 Z1943 98),(R u63 Z3269 63)⟩,⟨Z340,Z1211,(R u34 Z2125 34),Z3619⟩,⟨Z532,Z1404,(R u125 (R u109 Z2312 109) 125),Z3885⟩,⟨Z747,(R (R Z1654 u95 95) u128 128),Z2691,Z4075⟩⟩,⟨⟨(R Z190 u66 66),(R (R (R Z1071 u81 81) u93 93) u117 117),(R (R Z2008 u111 111) u119 119),Z3337⟩,⟨Z385,Z1234,Z2179,Z3697⟩,⟨Z558,Z1430,Z2370,Z3919⟩,⟨Z785,Z1777,(R (R (R Z2801 u114 114) u117 117) u126 126),Z4139⟩⟩,⟨⟨(R u65 Z239 65),(R u82 Z1121 82),Z2033,Z3496⟩,⟨(R u65 Z434 65),(R u82 Z1319 82),Z2227,Z3787⟩,⟨(R Z613 u80 80),(R (R u29 Z1471 29) u61 61),(R (R (R Z2486 u80 80) u111 111) u128 128),Z3957⟩,⟨(R u82 Z910 82),(R u34 Z1813 34),(R Z2911 u128 128),(R u82 Z910 82)⟩⟩,⟨⟨Z309,(R (R Z1180 u95 95) u119 119),Z2057,Z3578⟩,⟨Z501,(R Z1367 u59 59),Z2258,Z3837⟩,⟨Z671,(R u63 (R u29 Z1566 29) 63),Z2652,Z4023⟩,⟨Z952,(R u109 Z1880 109),Z3091,Z952⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),(R Z964 u81 81),(R u34 Z1906 34),Z3117⟩,⟨Z318,Z1190,Z2063,Z3587⟩,⟨Z513,(R Z1388 u95 95),Z2266,Z3858⟩,⟨Z716,(R u63 Z1573 63),Z2664,Z4038⟩⟩,⟨⟨(R u65 Z128 65),(R u82 Z1010 82),Z1958,(R u63 Z3274 63)⟩,⟨Z345,Z1216,(R u98 Z2145 98),Z3639⟩,⟨Z544,Z1413,(R (R u109 Z2324 109) u111 111),Z3900⟩,⟨(R (R (R Z773 u80 80) u95 95) u111 111),(R u98 Z1735 98),(R u53 Z2706 53),Z4108⟩⟩,⟨⟨(R u1 Z207 1),(R u18 Z1083 18),Z2016,Z3437⟩,⟨(R Z400 u80 80),(R u57 (R u29 Z1248 29) 57),Z2198,Z3721⟩,⟨Z565,Z1438,(R u63 Z2401 63),Z3931⟩,⟨Z790,Z1789,(R Z2880 u55 55),Z4163⟩⟩,⟨⟨Z282,Z1141,Z2043,Z3538⟩,⟨(R u65 Z447 65),(R u82 Z1329 82),Z2236,Z3803⟩,⟨Z618,(R u29 Z1503 29),(R (R Z2615 u55 55) u59 59),Z3966⟩,⟨Z926,(R u98 Z1836 98),(R (R (R u57 Z2938 57) u59 59) u61 61),Z926⟩⟩⟩,⟨⟨⟨(R u1 Z91 1),(R u18 Z971 18),(R u34 Z1917 34),(R Z3121 u123 123)⟩,⟨Z330,Z1197,(R (R Z2086 u33 33) u45 45),Z3595⟩,⟨Z522,(R (R Z1393 u95 95) u123 123),Z2270,Z3868⟩,⟨(R Z721 u80 80),Z1620,Z2678,Z4046⟩⟩,⟨⟨Z158,Z1023,(R Z1983 u55 55),Z3323⟩,⟨Z349,Z1223,(R u98 Z2154 98),Z3670⟩,⟨Z548,Z1423,(R (R Z2354 u45 45) u62 62),Z3907⟩,⟨Z778,Z1746,(R (R (R u53 Z2724 53) u55 55) u61 61),Z4115⟩⟩,⟨⟨(R u65 Z225 65),(R u82 Z1107 82),Z2021,Z3464⟩,⟨(R Z404 u80 80),(R (R (R Z1287 u81 81) u93 93) u121 121),(R (R Z2217 u111 111) u123 123),Z3749⟩,⟨Z590,Z1446,Z2458,(R (R Z3939 u62 62) u126 126)⟩,⟨Z794,(R Z1794 u97 97),Z2897,Z794⟩⟩,⟨⟨(R Z296 u66 66),(R Z1155 u55 55),Z2047,Z3543⟩,⟨Z455,Z1337,Z2250,Z3823⟩,⟨Z645,Z1540,Z2630,Z3975⟩,⟨Z937,(R u98 Z1840 98),(R (R Z2991 u50 50) u62 62),Z937⟩⟩⟩,⟨⟨⟨(R u1 Z102 1),(R u18 Z983 18),(R u98 Z1937 98),(R u63 Z3236 63)⟩,⟨Z334,Z1205,(R (R Z2114 u97 97) u121 121),Z3614⟩,⟨Z529,Z1400,(R u125 (R u109 Z2308 109) 125),Z3882⟩,⟨Z725,Z1631,Z2682,Z4068⟩⟩,⟨⟨Z184,(R u53 (R u29 Z1043 29) 53),Z1997,Z3331⟩,⟨Z374,Z1228,(R u98 Z2161 98),Z3686⟩,⟨Z555,Z1427,(R u109 Z2362 109),Z3916⟩,⟨Z782,Z1765,(R u53 Z2757 53),(R (R Z4123 u62 62) u126 126)⟩⟩,⟨⟨(R u65 Z233 65),(R u82 Z1115 82),Z2029,Z3489⟩,⟨(R u1 Z421 1),(R u18 Z1303 18),(R (R Z2222 u111 111) u123 123),Z3763⟩,⟨Z599,(R u29 Z1464 29),(R (R Z2482 u111 111) u128 128),Z3949⟩,⟨(R (R u18 (R (R Z900 u2 2) u17 17) 18) u50 50),(R u34 Z1801 34),(R (R Z2907 u119 119) u128 128),(R (R u18 (R (R Z900 u2 2) u17 17) 18) u50 50)⟩⟩,⟨⟨Z305,(R Z1176 u95 95),Z2054,Z3574⟩,⟨Z492,(R Z1363 u59 59),Z2255,Z3831⟩,⟨(R u109 Z653 109),(R u63 Z1560 63),(R (R Z2645 u119 119) u123 123),Z4017⟩,⟨Z948,(R u53 Z1855 53),Z3071,Z948⟩⟩⟩,⟨⟨⟨(R u65 Z118 65),(R u82 Z1000 82),(R u98 Z1944 98),(R u63 Z3270 63)⟩,⟨Z341,Z1212,(R u34 Z2126 34),Z3620⟩,⟨Z539,Z1406,(R u125 (R u109 Z2319 109) 125),Z3886⟩,⟨Z748,(R (R (R Z1655 u80 80) u95 95) u128 128),(R Z2695 u114 114),Z4077⟩⟩,⟨⟨(R Z191 u66 66),(R (R (R Z1074 u81 81) u93 93) u117 117),(R (R Z2009 u111 111) u119 119),Z3339⟩,⟨Z389,Z1235,(R Z2191 u59 59),Z3703⟩,⟨Z559,Z1432,(R u63 Z2388 63),Z3923⟩,⟨Z786,Z1778,(R (R (R Z2804 u114 114) u117 117) u126 126),(R (R Z4140 u62 62) u126 126)⟩⟩,⟨⟨Z244,Z1129,Z2039,Z3498⟩,⟨(R u65 Z437 65),(R u82 Z1322 82),Z2228,Z3789⟩,⟨(R Z614 u80 80),(R (R u29 Z1473 29) u61 61),(R (R Z2487 u80 80) u128 128),Z3959⟩,⟨(R (R u82 (R (R Z916 u66 66) u81 81) 82) u114 114),(R u98 Z1826 98),(R u57 Z2922 57),(R (R u82 (R (R Z916 u66 66) u81 81) 82) u114 114)⟩⟩,⟨⟨Z310,(R (R Z1181 u95 95) u119 119),Z2059,Z3579⟩,⟨Z504,Z1369,Z2259,Z3842⟩,⟨Z688,(R u63 (R u29 Z1568 29) 63),Z2653,Z4030⟩,⟨Z960,(R u109 Z1887 109),(R Z3092 u59 59),Z960⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z28 65),(R Z966 u81 81),(R u34 Z1910 34),(R (R Z3118 u123 123) u128 128)⟩,⟨Z320,Z1191,Z2064,Z3591⟩,⟨Z517,(R (R Z1389 u95 95) u123 123),Z2267,Z3860⟩,⟨(R Z718 u80 80),Z1606,(R Z2670 u50 50),Z4039⟩⟩,⟨⟨(R u65 Z129 65),(R u82 Z1011 82),Z1965,Z3317⟩,⟨Z346,Z1217,(R u98 Z2148 98),Z3641⟩,⟨Z545,Z1418,Z2329,Z3901⟩,⟨(R (R (R Z774 u80 80) u95 95) u111 111),(R u98 Z1736 98),(R u53 Z2719 53),Z4110⟩⟩,⟨⟨(R u1 Z211 1),(R u18 Z1087 18),Z2018,Z3460⟩,⟨(R Z401 u80 80),(R u57 (R u29 Z1254 29) 57),Z2200,Z3722⟩,⟨Z571,Z1439,(R u63 Z2402 63),Z3934⟩,⟨Z791,Z1790,(R Z2881 u55 55),(R (R Z4164 u62 62) u126 126)⟩⟩,⟨⟨Z283,(R Z1151 u55 55),Z2044,Z3539⟩,⟨(R u65 Z449 65),(R u82 Z1331 82),Z2240,Z3806⟩,⟨(R u29 Z621 29),(R u29 Z1508 29),(R (R Z2616 u55 55) u59 59),Z3969⟩,⟨Z934,(R u98 Z1837 98),Z2965,Z934⟩⟩⟩,⟨⟨⟨(R u1 Z99 1),(R u18 Z972 18),(R u34 Z1922 34),(R (R Z3122 u123 123) u128 128)⟩,⟨Z331,Z1199,(R u109 Z2091 109),Z3596⟩,⟨Z524,Z1394,Z2273,Z3875⟩,⟨Z722,Z1623,Z2679,Z4048⟩⟩,⟨⟨Z159,(R u53 (R u29 Z1032 29) 53),(R Z1984 u55 55),Z3325⟩,⟨Z350,Z1225,(R u98 Z2157 98),Z3680⟩,⟨Z550,Z1424,(R u109 Z2356 109),Z3909⟩,⟨Z779,Z1751,(R (R (R u53 Z2726 53) u55 55) u61 61),Z4118⟩⟩,⟨⟨(R u65 Z226 65),(R u82 Z1109 82),Z2025,Z3465⟩,⟨(R Z405 u80 80),Z1288,(R Z2218 u111 111),Z3756⟩,⟨Z593,(R u29 Z1452 29),Z2459,Z3940⟩,⟨Z795,(R Z1795 u97 97),Z2898,Z795⟩⟩,⟨⟨(R Z299 u66 66),Z1156,Z2051,Z3545⟩,⟨Z471,Z1341,Z2252,Z3826⟩,⟨Z646,(R (R Z1548 u93 93) u126 126),(R (R (R Z2641 u113 113) u119 119) u123 123),Z3977⟩,⟨(R Z938 u17 17),(R u98 Z1841 98),Z3007,(R Z938 u17 17)⟩⟩⟩,⟨⟨⟨(R u1 Z104 1),(R u18 Z985 18),(R u98 Z1938 98),(R u63 Z3246 63)⟩,⟨Z335,Z1208,Z2117,Z3616⟩,⟨Z530,Z1401,(R u109 Z2309 109),Z3883⟩,⟨Z726,Z1643,Z2683,Z4070⟩⟩,⟨⟨Z185,Z1052,(R (R Z2005 u111 111) u119 119),Z3333⟩,⟨Z378,Z1229,(R u98 Z2163 98),Z3688⟩,⟨Z556,Z1428,(R u109 Z2364 109),(R (R Z3917 u62 62) u126 126)⟩,⟨Z783,(R Z1768 u33 33),(R (R Z2779 u50 50) u62 62),Z4135⟩⟩,⟨⟨(R u65 Z237 65),(R u82 Z1119 82),Z2030,Z3493⟩,⟨(R u1 Z423 1),(R u18 Z1306 18),Z2223,Z3764⟩,⟨Z605,(R (R u29 Z1469 29) u61 61),(R (R (R Z2484 u80 80) u111 111) u128 128),Z3952⟩,⟨(R u82 Z906 82),(R u34 Z1802 34),(R (R Z2909 u119 119) u128 128),(R u82 Z906 82)⟩⟩,⟨⟨Z307,(R (R Z1177 u95 95) u119 119),Z2055,Z3575⟩,⟨Z497,(R Z1364 u59 59),Z2256,Z3832⟩,⟨(R u109 Z657 109),(R u63 Z1562 63),(R (R (R Z2646 u113 113) u119 119) u123 123),Z4019⟩,⟨Z950,(R u53 Z1868 53),Z3085,Z950⟩⟩⟩,⟨⟨⟨(R u65 Z125 65),(R u82 Z1007 82),(R u98 Z1948 98),(R u63 Z3271 63)⟩,⟨Z342,Z1213,(R u34 Z2128 34),Z3632⟩,⟨Z541,Z1407,(R u109 Z2320 109),Z3895⟩,⟨Z749,(R (R (R Z1656 u80 80) u95 95) u128 128),(R Z2696 u114 114),(R (R Z4078 u62 62) u126 126)⟩⟩,⟨⟨Z194,Z1076,(R (R Z2010 u111 111) u119 119),Z3341⟩,⟨Z391,(R u29 Z1236 29),(R Z2193 u59 59),Z3706⟩,⟨Z560,Z1433,(R u63 Z2390 63),Z3925⟩,⟨Z787,Z1779,Z2859,Z4154⟩⟩,⟨⟨Z275,Z1130,Z2040,Z3500⟩,⟨(R u65 Z440 65),(R u82 Z1323 82),Z2229,Z3794⟩,⟨Z615,Z1500,(R u57 (R u53 Z2499 53) 57),(R (R Z3960 u62 62) u126 126)⟩,⟨Z917,(R u98 Z1827 98),(R (R (R u57 Z2933 57) u59 59) u61 61),Z917⟩⟩,⟨⟨Z314,Z1182,Z2060,Z3581⟩,⟨(R Z509 u66 66),Z1370,Z2261,Z3847⟩,⟨Z703,(R u63 (R u29 Z1569 29) 63),Z2654,Z4032⟩,⟨Z961,(R u109 Z1893 109),(R Z3093 u59 59),Z961⟩⟩⟩⟩⟩
  have baseGood := init4 good
  have checked0 : Good4 f bank0 := spliceBase (depth:=6) (n:=217) (p:=prog0) (a:=delta0) baseGood baseGood ready0
  have checked1 : Good4 f bank1 := spliceBase (depth:=6) (n:=217) (p:=prog1) (a:=delta1) baseGood checked0 ready1
  have checked2 : Good4 f bank2 := spliceBase (depth:=6) (n:=217) (p:=prog2) (a:=delta2) baseGood checked1 ready2
  exact refute (finish_target 6 217 checked2 prog3 ready3)
