import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H2_R1_H1_R1_H3_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1
import Mathlib
namespace Q7.Orbit013446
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

def mult (z : Nat) := (adjacent 0 z).toNat + (adjacent 6 z).toNat + (adjacent 36 z).toNat
def bad (w : List Nat) (z : Nat) : Bool :=
  if w.contains z then decide (2 ≤ mult z) else decide (mult z = 0)
def costly (w : List Nat) (z : Nat) : Bool := w.contains z && decide (3 ≤ mult z)
def allowance : Nat := 1

set_option maxHeartbeats 4000000 in
set_option maxRecDepth 4096 in
theorem charge (w l : List Nat) :
    l.countP (fun z => decide (0 < mult z)) + l.countP (bad w) + l.countP (costly w) ≤
      missing w l + (l.filter w.contains).countP (adjacent 0) +
      (l.filter w.contains).countP (adjacent 6) +
      (l.filter w.contains).countP (adjacent 36) := by
  unfold missing
  induction l with
  | nil => simp
  | cons z l ih =>
    cases hz : w.contains z <;>
      simp only [List.filter_cons,hz,Bool.not_true,Bool.not_false,if_true,
        Bool.false_eq_true,if_false,List.length_cons,List.countP_cons,bad,costly,mult,
        Bool.true_and,Bool.false_and] at * <;>
      rcases Bool.eq_false_or_eq_true (adjacent 0 z) with a|a <;>
      rcases Bool.eq_false_or_eq_true (adjacent 6 z) with b|b <;>
      rcases Bool.eq_false_or_eq_true (adjacent 36 z) with c|c <;>
      simp only [a,b,c,decide_eq_true_eq,Bool.toNat_true,Bool.toNat_false,ite_true,
        Bool.false_eq_true,ite_false] <;> (repeat' split) <;> omega

def PoolCut (w : List Nat) (_ : Bool) :=
  (columns true).countP (bad w) + (columns true).countP (costly w) ≤ allowance

set_option maxHeartbeats 4000000 in
set_option maxRecDepth 4096 in
theorem geometry (w : List Nat) (bounds : ∀ x ∈ w, x < 64) (nd : w.Nodup)
    (size : w.length = 48) (pairs : paired w)
    (degree : ∀ p ∈ [0, 6, 36, 56], w.countP (adjacent p) ≤ 2) (b : Bool) : PoolCut w b := by
  have eight := balanceBoth w bounds nd size pairs true
  have paid := charge w (columns true)
  have total : (columns true).countP (fun z => decide (0 < mult z)) + allowance = 14 := by decide +kernel
  have bound (p : Nat) (hp : p ∈ [0, 6, 36, 56]) :
      ((columns true).filter w.contains).countP (adjacent p) ≤ 2 :=
    Nat.le_trans (subsetCount _ _ _ (by decide)) (degree p hp)
  have h0 := bound 0 (by decide)
  have h1 := bound 6 (by decide)
  have h2 := bound 36 (by decide)
  unfold PoolCut
  omega
end Q7.Orbit013446
namespace Q7.Orbit013446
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
    (ports : Ports p a b c d e len = [0, 6, 36, 56]) :
    let w := walk (cutsOf a b c d e len hb hc hd) p
    (∀ x, x ∈ w ↔ ∃ i, col p i = x) ∧ ∀ color : Bool, PoolCut w color := by
  have h : Trace (cutsOf a b c d e len hb hc hd) p := ⟨ord,sides p a b c d e len sh⟩
  refine ⟨h.mem,geometry _ ?_ h.nd List.length_ofFn h.pairs ?_⟩
  · intro x hx
    obtain ⟨i,rfl⟩ := (h.mem x).mp hx
    exact pack_lt (p i).2
  · intro x hx
    exact h.degree x (port_double h x (ports.symm ▸ hx))

end Q7.Orbit013446
namespace Cert013446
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
end Cert013446
namespace Cert013446
open Q7.Orbit013446
abbrev Assignment := Nat → Bool
def slot (x s : Nat) := 1+x+64*s
def endpoint (x : Nat) := 129+x
def digit (x i : Nat) := 193+12*(odd6 x).toNat + 2*i + (x.testBit i).toNat
def ports : List Nat := [0, 6, 36, 56]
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
end Cert013446
namespace Q7.Orbit013446
open Cert013446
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
end Q7.Orbit013446
namespace Q7.Orbit013446
open Cert013446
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
end Q7.Orbit013446
namespace Q7.Orbit013446
open Cert013446

variable {p : Path} {t : Cuts}

-- Three nonzero words supply bits 1, 2 and 4 of each column mask.
def encode (v x y : Nat) : List Nat :=
  (List.range 6).map fun i => (v.testBit i).toNat + 2*(x.testBit i).toNat + 4*(y.testBit i).toNat

set_option maxHeartbeats 4000000 in
set_option maxRecDepth 4096 in
theorem tuple_digits : encode 6 36 56 = [0, 1, 3, 4, 4, 6] := by decide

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
end Q7.Orbit013446

namespace Q7.Orbit013446
open Cert013446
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
    (ports : ∀ x, x ∈ Ports p a b c d e len ↔ x ∈ [0, 6, 36, 56]) :
    let w := walk (cutsOf a b c d e len hb hc hd) p
    (∀ x, x ∈ w ↔ ∃ i, col p i = x) ∧ ∀ color : Bool, PoolCut w color := by
  have h : Trace (cutsOf a b c d e len hb hc hd) p := ⟨ord,sides p a b c d e len sh⟩
  refine ⟨h.mem,geometry _ ?_ h.nd List.length_ofFn h.pairs ?_⟩
  · intro x hx
    obtain ⟨i,rfl⟩ := (h.mem x).mp hx
    exact pack_lt (p i).2
  · intro x hx
    exact h.degree x (port_double h x ((ports x).mpr hx))


end Q7.Orbit013446


open Q7.Orbit013446 Cert013446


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
private def s2481618 : Store4 := (node (node (node (node (node (lf 9518817198302440767492) (lf 11363464594523139899412) (lf 9445746397715736690848) (lf 3342673)) (node (lf 3422724115) (lf 97926090784102505085681668) (lf 139104396091565) (lf 10200743943)) (node (lf 8117414155484147122316) (lf 1695823) (lf 1711436585126035516) (lf 1966120)) (node (lf 125906229502117) (lf 1794203) (lf 3293455) (lf 16107765832))) (node (node (lf 73735) (lf 12953559221) (lf 127558718357668) (lf 3244383)) (node (lf 86321931657349) (lf 98531217821735768159698950) (lf 140203907735783) (lf 17046683655)) (node (lf 35736342749209) (lf 114912724066449) (lf 17181958382) (lf 2031788)) (node (lf 11745468587) (lf 105181121517887267174711324) (lf 3178785) (lf 2031695))) (node (node (lf 1207006482650996740) (lf 103915996946589) (lf 132506789404901) (lf 3359079)) (node (lf 1261025489527668744) (lf 8560262142083443753096) (lf 9445818464107210014928) (lf 16644243480)) (node (lf 123705863954585) (lf 186922681532436) (lf 141304224751809) (lf 139650057355316)) (node (lf 6936768500368374268044) (lf 9298167940976811344076) (lf 3424565) (lf 15435874390))) (node (node (lf 1695903) (lf 106115489988768) (lf 16040943787) (lf 3449251)) (node (lf 1286173) (lf 5436448837) (lf 141303956185305) (lf 16107405340)) (node (lf 10699552943005631807523) (lf 136903762026649) (lf 3326211) (lf 14227767363)) (node (lf 1369121227842846736) (lf 140202833862815) (lf 3227975) (lf 16108011622)))) (node (node (node (lf 4630585349) (lf 12148048020) (lf 6778806307) (lf 3473749)) (node (lf 46730922074131) (lf 125907840344261) (lf 130307497500845) (lf 12080021511)) (node (lf 6375612447) (lf 909391) (lf 140754468700348) (lf 12081004596)) (node (lf 1026915284114751620) (lf 53332555816989) (lf 3178773) (lf 14227767375))) (node (node (lf 40133852209157) (lf 12685058221) (lf 108203214782563847118798918) (lf 3408225)) (node (lf 117108257235077) (lf 1646665) (lf 140203773452463) (lf 98966247473176)) (node (lf 35736342732817) (lf 132506252353737) (lf 141304359002361) (lf 12080144436)) (node (lf 15771984035) (lf 121510733455517) (lf 3408169) (lf 17046683727))) (node (node (lf 95118293049477) (lf 69823350956079) (lf 132506789404873) (lf 3506535)) (node (lf 1261025489527668744) (lf 745551) (lf 9445818464106941382832) (lf 11544002588)) (node (lf 123705863938201) (lf 14832804037) (lf 141303956250817) (lf 13893107776)) (node (lf 1433647) (lf 1826911) (lf 3244351) (lf 17046683734))) (node (node (lf 2214731785) (lf 1153027620096835744) (lf 68726792429645) (lf 3391869)) (node (lf 85837127663781805736280084) (lf 6241755205) (lf 16712007896) (lf 1409064)) (node (lf 1351717) (lf 136903761928345) (lf 3514795) (lf 15435874371)) (node (lf 106114751766673) (lf 1843297) (lf 3424585) (lf 2031856)))) (node (node (node (lf 10000343173) (lf 12617859226) (lf 13134568226422340206660) (lf 3408215)) (node (lf 46731190542357) (lf 117111747289221) (lf 9298226494919463764140) (lf 14227767303)) (node (lf 1319071) (lf 1958095) (lf 69826975096895) (lf 1409103)) (node (lf 1892527) (lf 68725987057749) (lf 3473689) (lf 15033172047))) (node (node (lf 40134926016521) (lf 16980091053) (lf 13208400242012121219142) (lf 3514795)) (node (lf 117110136348821) (lf 12101424440460528091144) (lf 132507192107241) (lf 10201194520)) (node (lf 53328528744465) (lf 8855446076609906966728) (lf 141304358969585) (lf 116560312827956)) (node (lf 97318390292621) (lf 123709890928797) (lf 3522857) (lf 125358553464916))) (node (node (lf 253969) (lf 1581121) (lf 136904835899593) (lf 3244399)) (node (lf 88520954912905) (lf 12175328519692063703106) (lf 974899) (lf 109961632350236)) (node (lf 106113677861009) (lf 188024407965783) (lf 9482770506746634698944) (lf 125357211287616)) (node (lf 1450159) (lf 53332690001951) (lf 3408193) (lf 16644833376))) (node (node (lf 5436219409) (lf 1613893) (lf 132507057873069) (lf 3506557)) (node (lf 88521223397517) (lf 14027432133) (lf 8389615707) (lf 13422362664)) (node (lf 29139809902597) (lf 1794139) (lf 3178765) (lf 17046683715)) (node (lf 864788446912544912) (lf 1585320401457250336) (lf 3195211) (lf 17047683198)))) (node (node (node (lf 11074183301) (lf 35738221977629) (lf 13134568226422339960868) (lf 3539287)) (node (lf 29139004465157) (lf 954875284611965060) (lf 13503516619794991923246) (lf 15435874311)) (node (lf 1826975) (lf 12396576851988690042896) (lf 14093884496544902398014) (lf 15033794656)) (node (lf 1333122667058069512) (lf 68725718556749) (lf 3391773) (lf 15435874383))) (node (node (lf 110510650499205) (lf 139101174472885) (lf 57731273498697) (lf 3424613)) (node (lf 954862087250813060) (lf 119310502125765) (lf 132507192074417) (lf 123155503644696)) (node (lf 88521357631641) (lf 1744981) (lf 141304358904001) (lf 126455917625396)) (node (lf 130304812884139) (lf 139103053717709) (lf 3211569) (lf 138552693194836))) (node (node (lf 9961593105864873607174) (lf 1441187619047702576) (lf 7449976939) (lf 3359091)) (node (lf 1270064574955216914) (lf 1794255) (lf 1666398940256026674) (lf 10469687324)) (node (lf 8265006124671624773776) (lf 136904298930389) (lf 3195139) (lf 138551351017536)) (node (lf 1958063) (lf 69825364418591) (lf 3522881) (lf 16107995236))) (node (node (lf 11879587985) (lf 46734143692805) (lf 139104396091621) (lf 3408255)) (node (lf 6936696433977169445004) (lf 15906480325) (lf 1711436586065690716) (lf 704552)) (node (lf 99517413499043) (lf 1810651) (lf 3162383) (lf 13422477384)) (node (lf 33538661720085) (lf 9445746397716005191888) (lf 3342667) (lf 33538661720085))))) (node (node (node (node (lf 1335429) (lf 1387141674136010772) (lf 9445746396616225063072) (lf 3375445)) (node (lf 1234013787435204627) (lf 97926681079912863791333380) (lf 132507057627309) (lf 10469212167)) (node (lf 8117414157133615890572) (lf 663631) (lf 141304224653501) (lf 2031656)) (node (lf 125905692565637) (lf 1810525) (lf 3326223) (lf 16644636744))) (node (node (lf 581639) (lf 12953559213) (lf 129757741613220) (lf 3318163)) (node (lf 99516339658901) (lf 13826064583) (lf 132507192058031) (lf 85772107743256)) (node (lf 53330676293663) (lf 132506252353741) (lf 17181958366) (lf 16912842876)) (node (lf 11611234467) (lf 139103322218715) (lf 3522851) (lf 2031823))) (node (node (lf 1207006483456303108) (lf 139100905971885) (lf 136904835916005) (lf 3408231)) (node (lf 153933775577108) (lf 647245) (lf 9445818464107210014896) (lf 138548666662936)) (node (lf 123708011454623) (lf 1531274456545656852) (lf 141304224686305) (lf 12885450816)) (node (lf 8707709976289488486564) (lf 8265136760400524181660) (lf 3473717) (lf 1966166))) (node (node (lf 1695919) (lf 140750441906352) (lf 130857723322538) (lf 3187075)) (node (lf 33537319477269) (lf 6241787981) (lf 140754200363224) (lf 16644276252)) (node (lf 1351843) (lf 136904298930377) (lf 3350935) (lf 704579)) (node (lf 106114751783085) (lf 140202699612319) (lf 3342663) (lf 16644882534)))) (node (node (node (lf 4630618117) (lf 103366241058964) (lf 7181492323) (lf 3490133)) (node (lf 29139004465171) (lf 125908377215173) (lf 139104127393965) (lf 12885426183)) (node (lf 4228112411) (lf 1712335) (lf 1153060608667254972) (lf 12886310976)) (node (lf 1026919682161262724) (lf 68725718605909) (lf 3375385) (lf 14228774996))) (node (node (lf 40134925950981) (lf 12685058205) (lf 13208400242012188368994) (lf 3440993)) (node (lf 117110136316053) (lf 44535120453701) (lf 8855513644349823500462) (lf 105563317338136)) (node (lf 53328528777233) (lf 123709085524113) (lf 141304359002353) (lf 109963242962996)) (node (lf 1053937981860438178) (lf 139103053766813) (lf 3424553) (lf 17047347326))) (node (node (lf 112710479093893) (lf 69823350956063) (lf 136904835915977) (lf 3539303)) (node (lf 14563877013) (lf 876623) (lf 9445818463007429755056) (lf 98966515908636)) (node (lf 106113677893777) (lf 121510599237829) (lf 141303956119745) (lf 116561118134336)) (node (lf 4228259887) (lf 53332690034775) (lf 3277119) (lf 125359358771296))) (node (node (lf 5435957257) (lf 565315) (lf 1639370194860933196) (lf 3416479)) (node (lf 85837127663781805736280076) (lf 7315497029) (lf 140754200363224) (lf 12080021544)) (node (lf 29139809902627) (lf 1117015867454554312) (lf 3547567) (lf 1966147)) (node (lf 132504104607917) (lf 53332690051153) (lf 3457353) (lf 16913399932)))) (node (node (node (lf 11074084997) (lf 12617859226) (lf 13134568226422340206628) (lf 3424599)) (node (lf 29138736029701) (lf 125907840311429) (lf 1957999) (lf 704519)) (node (lf 14966595743) (lf 1712209) (lf 69826438225983) (lf 1695916)) (node (lf 15436464290) (lf 53332555767837) (lf 3490073) (lf 15034081376))) (node (node (lf 40134926082057) (lf 16980091037) (lf 16040927463) (lf 3539297)) (node (lf 117110136283269) (lf 12101532526851584983048) (lf 141303419363565) (lf 13892780056)) (node (lf 53330676293657) (lf 8265082710607389065360) (lf 141304358969569) (lf 12080300084)) (node (lf 130304007577771) (lf 139103322218701) (lf 3195179) (lf 126458065109076))) (node (node (lf 647185) (lf 35738356260913) (lf 136905372803273) (lf 3285391)) (node (lf 972865490711117960) (lf 1695949) (lf 1007715) (lf 10469629980)) (node (lf 123705863905425) (lf 188024407908422) (lf 9482770504547611443392) (lf 126456722931776)) (node (lf 16040468655) (lf 69825498701855) (lf 3440961) (lf 138553498501216))) (node (node (lf 82209907429036952849055752) (lf 46734412161093) (lf 139104127639781) (lf 3539325)) (node (lf 121506840682651) (lf 14832771277) (lf 8523833451) (lf 647208)) (node (lf 55528894308389) (lf 6376104027) (lf 3195149) (lf 13422420040)) (node (lf 3557187619) (lf 1585320401323032608) (lf 3244363) (lf 139654889193596)))) (node (node (node (lf 13221666949) (lf 68723839311925) (lf 130307766132901) (lf 3359067)) (node (lf 46732801187861) (lf 1630279) (lf 132507192090855) (lf 1966087)) (node (lf 1318945) (lf 12396644407632502292496) (lf 14093884496544365527102) (lf 15302230116)) (node (lf 1333122667527872520) (lf 68725718556701) (lf 3440925) (lf 15436734566))) (node (node (lf 110511187370117) (lf 106115557073053) (lf 57731273498665) (lf 3457381)) (node (lf 1302681) (lf 8560262142083443769540) (lf 141303419347177) (lf 125354526933016)) (node (lf 106113677910173) (lf 186923151433796) (lf 141304358772929) (lf 16107601972)) (node (lf 130303739125901) (lf 121510330736797) (lf 3244337) (lf 139652204838996))) (node (node (lf 1302673) (lf 1441187619047702560) (lf 7315742819) (lf 3391859)) (node (lf 10671595675) (lf 1925327) (lf 8523800679) (lf 123155772080156)) (node (lf 8265006124671624741008) (lf 123709622493337) (lf 3227907) (lf 139650862661696)) (node (lf 1450033) (lf 105785658228184424664121374) (lf 3547567) (lf 16644866148))) (node (node (lf 14027071633) (lf 55530236715013) (lf 132507057823949) (lf 3441023)) (node (lf 8117288054694580748428) (lf 15906611405) (lf 1711436586065690684) (lf 15033172008)) (node (lf 125905692565667) (lf 14832853147) (lf 3211535) (lf 123158724870216)) (node (lf 1387141674136125476) (lf 8302034753247350751392) (lf 3178833) (lf 1387141674136125476))))) (node (node (node (node (lf 1327236) (lf 12617949348) (lf 6913040483) (lf 3391829)) (node (lf 1220629) (lf 97926681115943859833552900) (lf 139104127590605) (lf 327687)) (node (lf 1302559) (lf 647239) (lf 140754468831452) (lf 16912449576)) (node (lf 125906229436549) (lf 53332555817045) (lf 3457297) (lf 138551887888456))) (node (node (lf 1122313) (lf 12953559197) (lf 1062977070777794724) (lf 3342687)) (node (lf 117108525703317) (lf 126457663258823) (lf 140203907735727) (lf 10200875032)) (node (lf 35736342732825) (lf 123709085556881) (lf 140754603065566) (lf 17047060606)) (node (lf 129204227498147) (lf 123709890977949) (lf 3178789) (lf 16912449615))) (node (node (lf 95117487743109) (lf 139100905971869) (lf 128108608659657) (lf 3424615)) (node (lf 153933305774088) (lf 630851) (lf 8892402629997261095088) (lf 139648178307096)) (node (lf 88521223381137) (lf 14832836821) (lf 141304224686273) (lf 109964048269376)) (node (lf 8707709976289488486540) (lf 9298167940976811278492) (lf 3506485) (lf 2031702))) (node (node (lf 113261375897744) (lf 140750441906336) (lf 1941613) (lf 3219847)) (node (lf 51131384602653) (lf 7315529805) (lf 17181909224) (lf 138548935098396)) (node (lf 11476967587) (lf 123709622395033) (lf 3449251) (lf 15033172035)) (node (lf 132503030849709) (lf 1008928926708908190) (lf 3375433) (lf 138553901154406)))) (node (node (node (lf 4630683653) (lf 1540266) (lf 1876069) (lf 3539285)) (node (lf 46732801122323) (lf 117111478853765) (lf 9298240007368016167116) (lf 13422362631)) (node (lf 6375858207) (lf 1695943) (lf 139104060407996) (lf 1409091)) (node (lf 1433763) (lf 68725718605853) (lf 3408153) (lf 704591))) (node (node (lf 22541666230281) (lf 16980091061) (lf 13208400238713586335814) (lf 3473761)) (node (lf 99516339626117) (lf 57729796874309) (lf 9372026984762365821102) (lf 10201096216)) (node (lf 53330676293661) (lf 132505178546321) (lf 141304359002337) (lf 12080242740)) (node (lf 97318390292645) (lf 123709890928845) (lf 3457321) (lf 14227783764))) (node (node (lf 112711552966797) (lf 1432179870104141854) (lf 136905372803301) (lf 3309933)) (node (lf 14563942553) (lf 876611) (lf 1007735) (lf 105563585773596)) (node (lf 123705863938193) (lf 990910679573102740) (lf 141303419248833) (lf 12885606464)) (node (lf 7449485359) (lf 69825498701915) (lf 3350935) (lf 126458870415456))) (node (node (lf 3288604689) (lf 581699) (lf 132507057873125) (lf 3441021)) (node (lf 85837127663781805736230924) (lf 5167947789) (lf 8523849851) (lf 12885426216)) (node (lf 55528088969251) (lf 1008925627771322520) (lf 3383707) (lf 2031683)) (node (lf 132503030833297) (lf 1585320401457348688) (lf 3490121) (lf 17047617662)))) (node (node (node (lf 13221568645) (lf 1392794) (lf 13134550210374361710628) (lf 3473751)) (node (lf 46730922074117) (lf 125908377182341) (lf 69826438324327) (lf 15033171975)) (node (lf 1302683) (lf 53331750395977) (lf 14093884496544902529118) (lf 14228488276)) (node (lf 26940786647049) (lf 68725987057741) (lf 3522841) (lf 15301640271))) (node (node (lf 79791760533807327459983364) (lf 106115557138605) (lf 130857454854342) (lf 3375461)) (node (lf 810733705035423876) (lf 12101532530700077023240) (lf 141303419363561) (lf 116558433779736)) (node (lf 53330676293649) (lf 1794261) (lf 141304358969537) (lf 123157382692916)) (node (lf 103915460059301) (lf 123709890863261) (lf 3309867) (lf 16107864148))) (node (node (lf 647199) (lf 35738356260897) (lf 1080992019110461640) (lf 3309935)) (node (lf 1269787) (lf 1794253) (lf 1007667) (lf 13892812828)) (node (lf 123708011454617) (lf 1540295950055694406) (lf 9482761497348356702400) (lf 16107700288)) (node (lf 1433771) (lf 69825364451415) (lf 3473729) (lf 139653010145376))) (node (node (lf 10805715081) (lf 55530505183301) (lf 130307900350637) (lf 3359103)) (node (lf 86322065875085) (lf 15906513101) (lf 8523833435) (lf 1695784)) (node (lf 55528894275589) (lf 12765696389844770185242) (lf 3244301) (lf 13893173320)) (node (lf 3557187603) (lf 123710025179297) (lf 3260747) (lf 3557187603)))) (node (node (node (lf 13221798021) (lf 68723839311901) (lf 129757943210180) (lf 3244381)) (node (lf 46732801122309) (lf 56630687899719) (lf 140203907735787) (lf 2031623)) (node (lf 35736342749213) (lf 123709085556937) (lf 14093884494345342271550) (lf 15436447846)) (node (lf 10920940892388331913224) (lf 68725718491165) (lf 3490077) (lf 1966159))) (node (node (lf 110511187435657) (lf 139101174472877) (lf 57731273269289) (lf 3506533)) (node (lf 1294488) (lf 7969930299079227113608) (lf 141303419314385) (lf 126454038577176)) (node (lf 123705863954589) (lf 1531274456545656852) (lf 141304224751857) (lf 16644472884)) (node (lf 103915728511141) (lf 139103053717661) (lf 3375413) (lf 15033172054))) (node (node (lf 1433745) (lf 1441187619047604256) (lf 16040960235) (lf 3539315)) (node (lf 14698127515) (lf 1925339) (lf 8523800663) (lf 125354795368476)) (node (lf 1335331) (lf 136903762026697) (lf 3252619) (lf 13422362691)) (node (lf 35737416622121) (lf 105785658223678075989245982) (lf 3178821) (lf 138553766936676))) (node (node (lf 14027202705) (lf 55531042086981) (lf 132507057823917) (lf 3506559)) (node (lf 8117414157133615939732) (lf 14832738445) (lf 1711436586065559612) (lf 15301640232)) (node (lf 125906229436579) (lf 1827035) (lf 3244303) (lf 125357748158536)) (node (lf 1387141674136125460) (lf 9445746397716005191840) (lf 3211601) (lf 1387141674136125460))))) (node (node (node (node (lf 1089541) (lf 12617949332) (lf 7181475939) (lf 3424597)) (node (lf 29138736029715) (lf 117111747322053) (lf 139104127590573) (lf 1409031)) (node (lf 4228128799) (lf 778319) (lf 140754468831420) (lf 17046683688)) (node (lf 810742502000967812) (lf 68725987057755) (lf 3490067) (lf 139651399532616))) (node (node (lf 22541666164741) (lf 16980123837) (lf 1892455) (lf 3375457)) (node (lf 99516071190661) (lf 15436726471) (lf 140203773485287) (lf 11543969816)) (node (lf 53328528777241) (lf 132505178579089) (lf 17114710238) (lf 105565196386356)) (node (lf 15772000427) (lf 139103053766869) (lf 3375401) (lf 16913129596))) (node (node (lf 95118293082253) (lf 139100905906333) (lf 136905372803303) (lf 3457383)) (node (lf 153933775577096) (lf 876621) (lf 9445818464107209818288) (lf 10469310492)) (node (lf 106113677893785) (lf 14564368581) (lf 141303956250849) (lf 12885549120)) (node (lf 8707709976289488437388) (lf 9298154428528259072156) (lf 3522869) (lf 16912449622))) (node (node (lf 1187857) (lf 140750441808032) (lf 68726792478821) (lf 3375485)) (node (lf 51131384569877) (lf 5436448781) (lf 17181909208) (lf 139648446742556)) (node (lf 1400995) (lf 136904298930329) (lf 3482023) (lf 15301640259)) (node (lf 132504104607919) (lf 1144036915530023070) (lf 3408201) (lf 139653412798566)))) (node (node (node (lf 4630814725) (lf 1540250) (lf 59930162520133) (lf 3359063)) (node (lf 29139004497941) (lf 125908377247941) (lf 8855504637150434525356) (lf 1695751)) (node (lf 10805829787) (lf 1827023) (lf 2089087) (lf 13423181896)) (node (lf 1892515) (lf 53332555767885) (lf 3424537) (lf 1695830))) (node (node (lf 40133852274697) (lf 12684992669) (lf 13208400242012188368966) (lf 3490145)) (node (lf 117108525670533) (lf 12101532530700077023300) (lf 9372022478413690945710) (lf 109961363914776)) (node (lf 35736342700049) (lf 132506252353681) (lf 141304359002305) (lf 13893009460)) (node (lf 103915728511147) (lf 139103322218709) (lf 3506473) (lf 123159530176596))) (node (node (lf 918820095555379332) (lf 1432213954964602910) (lf 132506789388489) (lf 3211631)) (node (lf 14563877001) (lf 876635) (lf 974947) (lf 10469531676)) (node (lf 123708011454621) (lf 1540295950055694406) (lf 9482770506747171700960) (lf 123158187999296)) (node (lf 7449600047) (lf 69825498701911) (lf 3375425) (lf 16107962464))) (node (node (lf 5436088337) (lf 811075) (lf 139104396091627) (lf 3473789)) (node (lf 88521223397525) (lf 7315628109) (lf 8389615723) (lf 548904)) (node (lf 55528894275619) (lf 1117015867454455960) (lf 3227913) (lf 16912449603)) (node (lf 132504104607889) (lf 1585320401457348640) (lf 3539273) (lf 16913465468)))) (node (node (node (lf 13221601413) (lf 1548349) (lf 13134568224772871192612) (lf 3490135)) (node (lf 46732801155093) (lf 1026937276964864197) (lf 69826438291503) (lf 15301640199)) (node (lf 14966579355) (lf 53331750363153) (lf 14093884496544902529086) (lf 1409110)) (node (lf 1333122667527872548) (lf 68725987057693) (lf 3277083) (lf 15302516836))) (node (node (lf 84122371432581) (lf 106115557138589) (lf 1908841) (lf 3391845)) (node (lf 954848893111279748) (lf 12101532530700077006856) (lf 132507192074449) (lf 10201251864)) (node (lf 87045020344130017658339344) (lf 1786068) (lf 141304358904033) (lf 125356405981236)) (node (lf 130303739125925) (lf 139103322218653) (lf 3178801) (lf 16644735060))) (node (node (lf 647215) (lf 35738356162593) (lf 1925227) (lf 3482023)) (node (lf 50029859659795) (lf 1925325) (lf 811059) (lf 116558702215196)) (node (lf 123708011454609) (lf 123709622493385) (lf 3162371) (lf 16644571200)) (node (lf 16040452267) (lf 52232909938719) (lf 3506497) (lf 126459138850916))) (node (node (lf 11879456905) (lf 55531042054213) (lf 139104127639725) (lf 3383707)) (node (lf 121508719730843) (lf 14832738501) (lf 2072701) (lf 14227767336)) (node (lf 10773348921001831055364) (lf 14967087323) (lf 3326221) (lf 116561655005256)) (node (lf 1482805) (lf 141302345375905) (lf 3293515) (lf 1482805)))) (node (node (node (lf 7231862348606289805445) (lf 68723570810909) (lf 129757943210148) (lf 3277149)) (node (lf 83418980732527781374738436) (lf 98530627489893313900199942) (lf 132507192090799) (lf 16912449543)) (node (lf 53328528793629) (lf 132505178579145) (lf 140754603065566) (lf 1966252)) (node (lf 163834346455083) (lf 105180088500219139439820828) (lf 3522845) (lf 1966287))) (node (node (lf 83572548509828) (lf 139101174472861) (lf 57731139051561) (lf 3539301)) (node (lf 1253401) (lf 8560262142083443769480) (lf 141303419314353) (lf 16107372568)) (node (lf 106113677910169) (lf 186923151433748) (lf 141304224751841) (lf 138550545711156)) (node (lf 130304812916909) (lf 139103053652125) (lf 3391797) (lf 15301640278))) (node (node (lf 1695889) (lf 1441187618913386528) (lf 15906726059) (lf 3252619)) (node (lf 119857371906203) (lf 128657491869900) (lf 7986798679) (lf 126454307012636)) (node (lf 3422855203) (lf 119311307448473) (lf 3285391) (lf 1695811)) (node (lf 35737416572945) (lf 140202833862875) (lf 3227973) (lf 139653278580836))) (node (node (lf 7674638256168252833928) (lf 55531042021381) (lf 139104396091597) (lf 3539327)) (node (lf 8117414157133615939724) (lf 8707854109071898083468) (lf 14020088513050138345532) (lf 15435874344)) (node (lf 99517413499013) (lf 14967070875) (lf 3260687) (lf 126457259802696)) (node (lf 1387137825643986964) (lf 9445746397716005126304) (lf 3244369) (lf 1387137825643986964))))))
set_option maxRecDepth 65536 in
private def prog0 : Prog := (q (q (q (q (q (q (q (q (q (w 0x1fd60a6813d00c9 0x16de2bc86630b6d 0x17023fbc66b0b7d 0xebc28247f98aca) (w 0x156c32f85f28ff7 0x18123fec00105a2 0xee416f47ff8cd6 0x15ac2ec4801874e)) (q (w 0x200e32b863a8bb3 0x201e20988058b86 0x156e000855d0ab5 0x19022aec6610ba5) (w 0x202631a86418cee 0x139a405c32f07fd 0x19ac334480d86c2 0x13f4408c5d1101f))) (q (q (w 0x204412d481384b6 0x204e0998812902b 0x19b240bc5690c15 0x5cc0fd48198ff2) (w 0x207623e841e9037 0x207e23e8181083d 0x1fa40ec44d1039 0xfba410c145008e)) (q (w 0x158c2c14823872e 0x160e2f1856380b2 0x82a2f1c047038d 0x5a420f48258162) (w 0x196632c84d8904f 0x13f2414c15300c9 0x205c2e2482b8736 0x20be335858c905b)))) (q (q (q (w 0x15ac2e345bf8b7e 0x20c633b85ce8b8f 0x184a419c48505bd 0x20de33d88358cc2) (w 0x1241cc3bd0a19 0x5f60be883b830a 0xd4241ec3cf07dd 0x122b6c56d0c1e)) (q (w 0x198433d483f8032 0x45410746458c8a 0x2fc420c0bd045a 0x211633b86749087) (w 0x2ac423c22d040d 0x212e0be82049093 0x822426c43709d1 0x2146055884f82fa))) (q (q (w 0x214e1c9812d07dd 0x81242ac239040d 0x21660be8857845a 0x19d628b88310ce9) (w 0x18a2418c1810409 0x19a6334885b8cd6 0xd84274485d87de 0x18be318862e90bf)) (q (w 0x204412f48618bae 0x218e22184e49023 0x2002432c3bd0a11 0x2006283850908ee) (w 0xf12433c44d09c5 0x19942f843c585ba 0x21a602c82d10af6 0x21ae1038163107d))))) (q (q (q (q (w 0x45c06f486d840a 0x21c6422862690df 0x20ca439c44309c5 0x19d412c483388e6) (w 0x21d61b487c48ceb 0x1ebc3dd85330f6d 0x18e6330863890ef 0x19243cc3290805)) (q (w 0xd7c3db487b8f16 0x19942d9435f86d2 0x21f63fb85d08b67 0x181243fc4870a0d) (w 0x1594315485b90b6 0x220624085068acb 0x18da441c2390409 0xa2c21046378cd6))) (q (q (w 0x167e2b5859e910b 0x19c2443c5670b85 0x195c30448898c62 0x195c337488b8c76) (w 0x223e31483f0911b 0x14820acc3f702b1 0x90c10248918942 0xbe417b85049127)) (q (w 0x11941c18504912b 0x226643e8202912f 0x19ac2cc489b84be 0x224e0bc88928b33) (w 0x82a44ec487083d 0x13aa44fc24302f2 0x86c39148a186d2 0x229641683409147)))) (q (q (q (w 0x1b9c364852d1001 0x138a400c6db0dca 0x8cc28448a788a6 0x22ae087820e9153) (w 0x1d52456c3cf0a31 0x1422457c75108f2 0x15a42ce48b18a52 0x22ce114820e8b3b)) (q (w 0x107245ac5f105a1 0x68410648b78516 0x22ee06d820e9173 0x13f245ec8b900ca) (w 0x4440ac48bf89aa 0x15a4305834282b3 0x1984303460b8b8a 0xd0c461c66d1183))) (q (q (w 0x80426a84fd118b 0x1f6a100c3910c16 0x7ea463c73d02e6 0x232e20a88c9900a) (w 0x146a466c4d309aa 0xd0228dc51d099a 0x1984336451d812e 0x234627684fa919f)) (q (w 0x11bc469c47f05bd 0x7bc0f3806491ab 0x235e236841c83df 0x19246cc16903f5) (w 0x126c21a48db8176 0x237e23c850491bb 0x2212470c49d0a41 0x5ec00248e3888a)))))) (q (q (q (q (q (w 0x198c2c448e58306 0x27e000809f0aae 0x16262bf86530b95 0x8122e5c059049e) (w 0xdec06f48e78442 0x183e33b860e91d3 0x13ea475c0970405 0x1392408c1331022)) (q (w 0x23be22688ed8a92 0x85419a811501bd 0x1354268867491e3 0x104c26984fa8ceb) (w 0x20a60a0882891e7 0x164a47ac55d0b1d 0x1340e348f78c62 0xb442af85f491f3))) (q (q (w 0xa3c211455f8c3e 0x8f42a0850a8beb 0x23f61b384e691f7 0x138a47fc0330191) (w 0x49c47f490188a2 0x241613b833c9207 0x2412483c2770681 0x30a484c09b0726)) (q (w 0xda4274490b8266 0x243e2028410921b 0xb42488c82f0c09 0x222c1a045f38be6) (w 0x15742f44913882a 0x15762ae85aa922b 0x16ba2d5c53f0fa9 0x15a62c9819b0ad2)))) (q (q (q (w 0x107a2d7c0911205 0x15740ce49178882 0x246e2a084e49233 0x139a2b3c5670b59) (w 0x112c271491d86d2 0x24860588206923f 0x322491c0ab040d 0x15ec02c49258b7e)) (q (w 0x15ae2b585948af7 0x163a2cac1c70e49 0x113420f458f8cc2 0x164e4448592924f) (w 0x16231dc88d0c75 0x78c03245b78b6e 0xa74216488983d2 0x24a6461833e911b))) (q (q (w 0xcfa2d6c8870b59 0x9dc48748878c0a 0xacc33585e6921f 0xd8c275492b8c0a) (w 0xe4419f492d88a6 0x24c631d8412925f 0x13f22cac4650b29 0xad2461c92f1186)) (q (w 0xd5c1a64933862e 0x16fc0fe49358762 0x23d412f49378192 0x20bc4434939818e) (w 0x20be04b83910192 0x24ee27384530aa1 0x8a4105493d89d2 0x250604b8936927f))))) (q (q (q (q (w 0x24da2fcc5f905a1 0x86c3ad4943811e 0x251e1cb84fc928b 0x13a4a4c09b067d) (w 0x20b419f404f85fa 0x169a4a6c1fd1297 0x34401f45a78c82 0x1412068c0750022)) (q (w 0x1594309494f88fe 0x1792309c3ef0acb 0xabc4a8c34f0c1e 0x2556250843492a7) (w 0xcea2b7c65f0add 0x19ac13886058c0a 0x177e32f85de92af 0x155e33185570001))) (q (q (w 0x256602381450205 0xd3a4adc4ed0a31 0x11840d5495d8796 0x170446784fc92bf) (w 0x233e268894c8b83 0xf024b0c44f0839 0x19ac302496385ba 0x2596112820e8c0b)) (q (w 0x19b433086070675 0xc4418584c88c0f 0x25a605080d292cf 0x132c17d845d05bd) (w 0x13b42e0496b8992 0x112425084c88b83 0x25be24184c692db 0xf021bdc37b041d)))) (q (q (q (w 0x5cc38d497185f6 0x25d60d0821092e7 0x1622bfc6530afd 0xb641e345898b12) (w 0x13b427e43c785a6 0xc3c18584008ca7 0x129e253852092ef 0x4dc2bc86630b41)) (q (w 0xaac1a7413780b2 0x9dc19d42ab87da 0xf641ea88688b43 0x25ee23e842492f3) (w 0x68c002497d84e2 0x26064a581fe92ff 0x131a4c1c1730fb1 0x1aea4c2c2f305f6))) (q (q (w 0x221a4c3c6a502e6 0x69c10648878cd6 0x13f24c5c22f1313 0x2064101498d9252) (w 0x7124c8c4fd131f 0x148a17ec2fb05fa 0x19b427e499386ee 0x17c4332864e932b)) (q (w 0xb7a2f8c2d10932 0x25fa4cbc48908ea 0x70e0e381c30092 0x144bfc1a30419) (w 0x266e11780a11333 0x7960f681e500c9 0x1232cc6770cb1 0xf7c291499d8092))))))) (q (q (q (q (q (q (w 0x2e600c80b8933f 0x22f24d0c4d70825 0x156400048bd845e 0x9362c4824c8ab3) (w 0x7d40f981710ab5 0x15fe2bf80588b13 0x257a4d1c32b00c9 0xc44257495f83ae)) (q (w 0xf9618783e4895f 0x12b21f3c30f07cd 0xc4425544ad8622 0xcc618583308957) (w 0x24b2199c30b0665 0xc0c18d492d8a8e 0xa7e011829e8637 0xd2150c0230541))) (q (q (w 0x9ac14040358042 0xa1613582848503 0xf721edc30707b5 0xc2424c43dd860e) (w 0xa0e13582828933 0x56218cc3030631 0xc242f8415980f6 0x25ae4b3896a8be3)) (q (w 0x162000c5610001 0x15e402c45618afa 0x1662c080588af3 0x20a039c58500e5) (w 0x168c0b040838b0e 0xb462fb82d082c3 0x13621bac61b06e9 0x197426c457d8cb6)))) (q (q (q (w 0xdd633b837489b3 0x191a2c0c6570bd5 0x195c03945858cae 0x161e31885ec80e7) (w 0x20a2d1c6310c2d 0x19ac2be40838c62 0x17a633085e88afb 0x5822d8c5db0b61)) (q (w 0x198c2bc41618bb6 0x15ce33285728af3 0x22d22acc6650ab1 0x197c2f045db8cca) (w 0x16631180588bc3 0x15da168c62305a1 0x173400045778b9a 0xa7e136829e8003))) (q (q (w 0xa7a150c26d0541 0xc14150429f860a 0xa9618682a48543 0xa9a151c30d0545) (w 0x1b5440042a7861a 0x17ae117837a8b9b 0x1d242f6c1a705bd 0x71423882de8bef)) (q (w 0x17cc23481768c2f 0x186e2ab855b0b4a 0x1b722f6c78b0bd9 0x842311c6c702e6) (w 0x78c0f4806501b6 0x7d42ad41e98446 0x3744b2463183e6 0x6ec0db801e8c8f))))) (q (q (q (q (w 0xf4196807e8caf 0x98405d88888cb7 0x8bc2f1465d8446 0xcbc29b84ca8bc7) (w 0xe5c09680e88cbf 0x198e22384e28cc3 0x23d406446658a7a 0x107c17c82988cd7)) (q (w 0xa8233bc4430842 0x1d3a2c1c3050b06 0x1392400c5410a7e 0x259629e88b5888e) (w 0x8124d2c5810565 0x25c0fe49a782f2 0x26ae05680049353 0x26b638988d30e3d))) (q (q (w 0x26be01681310191 0x26c61e683d310d1 0x26c2456c4dd1159 0xffa4d9c317062a) (w 0x9dc20a43ff8626 0x20de41b834e936b 0x2743fe49b78a2a 0x76425649b9811a)) (q (w 0x110c20f44ad886a 0x2441c9833e9377 0x26fe307858a937b 0x1b6a4e0c90b06a2) (w 0xb7a4e1c133024a 0x16c40cd49c58e5e 0x16343ff89048337 0x16be04883930b5e)))) (q (q (q (w 0x271e202843b0825 0x2726124824b0ac1 0x7fc21485850b85 0xa7e2f08631053e) (w 0xa6c4e5c4930869 0x23ac2d6819c8537 0x273e01080c4939b 0x23fa4e8c8170a39)) (q (w 0xb7a4e9c8eb0b7e 0x274431e49d58e92 0x91428449d1882a 0x276643e81fa93af) (w 0xbfa4edc4dd0f89 0xa244b049dd84e2 0x25861c2833e8513 0x24024efc44b09d1))) (q (q (w 0x8d439149e186c6 0x277a4f1c169040a 0xc641f849e586c6 0x27a637a82de93cf) (w 0x14524f5c271003d 0x14624f6c309060e 0xa0a4f7c1070212 0x177419f834105d2)) (q (w 0x121c28642e98af2 0x27ce135834093e3 0xfc2072c0e5067d 0x1f624fac303060e) (w 0x91436449f7890e 0x8406349f98486 0x27ee1c283ee8043 0x3224fec12d04b5)))))) (q (q (q (q (q (w 0x27224ffc02d025e 0x7cc0fa81710ab6 0x280e31885f29403 0x281638f84790e35) (w 0x234a4fbc48113ed 0xb7a469c7d90f2e 0x11e42428a078f3e 0x12042458a069413)) (q (w 0x275423f87549417 0x234e50488d2941b 0x96a507c78b05bd 0x1e9c16f4a118266) (w 0x285602682fe9427 0xd4a50bc12f0ac1 0x1a5c4344a198c1e 0x21a250dc7950ece))) (q (q (w 0x107a4f9c9cf13e6 0x9ac19d4a1d888a 0xc0c18383ec943f 0x288e4d586da9443) (w 0x1c622afc55f073d 0x97a512c6db0482 0x21a2513c1df025e 0x21a2514c6950eca)) (q (w 0x1932515c69b0ed6 0x21a2168c46b05a2 0x9fc1a0446b83be 0x92412c464d8ffe) (w 0x92c12d4a2d83ba 0x28be51688690242 0x28c634186cf10d1 0x28ce2f984090ab5)))) (q (q (q (w 0x28ba51ac1cd032d 0x1e445144a2f944e 0x28de24984c09453 0x12409c3911025) (w 0x28ee0bf8a3982f2 0x14d41324a3d840a 0x81c00c8a38947f 0x290e29a84e49483)) (q (w 0x1374522c3cf06a1 0x29261208a3c948f 0x1472525c5810c11 0x9b413587291256) (w 0xe4446284f89257 0x293629989e0918b 0x293e38c823b0db5 0x2946228836309d1))) (q (q (w 0x294e1c5860709f9 0x2956048812511fd 0x151c19483630805 0xd0448880c494af) (w 0x8de11b820694b3 0x13f433688c10b41 0xa6c28a4a5b8722 0x13743078845069e)) (q (w 0x297640c81fa8537 0xf3c28a4a5f89f6 0x19bc27d4a6189ba 0x124c214466f9006) (w 0x2996138841c94c7 0x299e21e829d0566 0x25ba534c58f0c55 0x15824b7c1ed064e))))) (q (q (q (q (w 0x236a1ebc5f307ae 0xf844d148db8322 0xb021fec3fd0806 0x15ac06149a38652) (w 0x244a535c33f0c1a 0x2742489c73f13c6 0x24441a049d182e6 0x244c3ac891194aa)) (q (w 0x101413b809113a2 0x1f9438287850fba 0x10dc2238453089a 0x1042b9857a9227) (w 0x15ce07480ed0216 0x274426b88a503fd 0xcc06249d182e6 0x29b608c80bc93c7))) (q (q (w 0x1752537ca190b15 0x6405b4a718b0a 0x244e48987ea94e7 0xa9253ac7ff0a39) (w 0x151c271844708a6 0x29de0b381aa854b 0x29da53cc17503fd 0xc7c17f4a7783aa)) (q (w 0x29f6099894094f7 0x96a53fc82d03f9 0x246412f4a818246 0x2a0e019843d1233) (w 0x147a542c1830009 0x16043164a6394c6 0x2a1e29484e68c5b 0x141a544c5a30c91)))) (q (q (q (w 0x49c0614a8b88f2 0xd444df80c2951b 0x2a461ac84e6951f 0x29aa549c6590b79) (w 0x44c1f34a6b824a 0x274604b89d0952b 0x1842445c88b0675 0x2a5e19f834f0ffe)) (q (w 0x10a432485a3069d 0x18542c2842c9533 0x2a761d385089537 0x240243ec87d03f9) (w 0xa74214490186d2 0x10e42028a9a953f 0x2a8600e82989537 0xe161c2838f1371))) (q (q (w 0x240a4dcc173138d 0x74c2574903811e 0xbc44e3c4cb0982 0x274a178c44d083a) (w 0x190421449d3812e 0x2a9605182069547 0x18c2553c4f510d1 0x19042f24aa984f6)) (q (w 0x2a9a555c2af0852 0x216c19d44f389e6 0x2a86550841c954f 0x216c1f74aad9376) (w 0x218643083f0955f 0x98a43ec87d1421 0x14d4558c13b1112 0xe0c27e4ab3947e)))))))) (q (q (q (q (q (q (q (w 0x6060c08208956b 0xfb22b2c565069d 0xcea334c4f90cd2 0xad255bc62f0556) (w 0x19142174ab9853a 0x2aee44386288c8b 0x208a15bca4b056d 0x23d40634a4b824e)) (q (w 0x171c0fd4abd84b6 0x2b06422895a957f 0x230a42ec85d09f9 0x16240fe48c38722) (w 0xd742744ac38406 0x9241258868958b 0x2b264528202958f 0x5c40b581f50ab1))) (q (q (w 0x23343374acb8af6 0x2742566c1730832 0x18c432c4acf84ee 0x2b4e23385f295a3) (w 0x25c45f894b1351 0x139256ac0971252 0x12e42904ad7889a 0x26864d081fa8973)) (q (w 0x1564318808703f9 0x229a56cc57b0ac2 0x24c3184adb86ba 0x2b7e10181fb15bb) (w 0x494492c9250405 0xf245314ae1811e 0x2b8e2c2860894c7 0x1842572c56507d9)))) (q (q (q (w 0x14d44064ae7901e 0x2bae13b895295d3 0x97a576c54710cd 0x13a2577c1df026a) (w 0x46c1304af18886 0x9dc4668a5a95e7 0x190a57ac43f02e6 0xe1c2f94af78c0a)) (q (w 0x2be627e84fb05de 0xe1c57dc4f109f9 0x2bfe29988fc95fb 0x13c44ae8ae709f9) (w 0x2c0629884e495cf 0x2092581c0a50699 0xe2c43448258482 0x119c0b687fc960b))) (q (q (w 0x31c2b5867e82db 0x2c2609988ad160f 0x295c200837712d5 0x5401f807500ee) (w 0x151c19482bb057e 0xe441f7401586c6 0x146203bc133007f 0xaee41a84ed0cf6)) (q (w 0x8124b5c1690841 0x183c1aa4b0b842e 0x2c3e14e8354961b 0x21a255cc4391571) (w 0x1ffc4974b11892a 0x2c5629984e29627 0xfc258bc13304bd 0x2552034c06b00d2))))) (q (q (q (q (w 0x14e42904b198882 0x52c09d80649637 0x2c7e220881e963b 0x1072590c1730831) (w 0x5bc2ad4b238882 0x7ec26b8414964b 0x2ca604581fc964f 0x10aa595c52b1121)) (q (w 0x17741404b2d839a 0xf2c15542818aae 0xe341ce8ad28557 0x7cc45f855b09f6) (w 0x7ec045809909aa 0x2bea045c21f0406 0x128458d45dd871a 0x28ce2038a3295a7))) (q (q (w 0xe261c483cd07dd 0x2bee277846709f5 0x235243cc35710f1 0x1e8c41948d58f46) (w 0x2a6426989b69067 0x2c6e14e84dd079e 0x19242d184dd069d 0x2cc600e8004965f)) (q (w 0x63c22e89bb083a 0x2cce22184ad086a 0xb7a59acaa707d9 0x13b44a346d58daa) (w 0x87c10c8758966f 0x2cee1cb885c9673 0x2cf604d808f0d69 0x13f2567c43f159d)))) (q (q (q (w 0xa40644b3f8722 0x45405e4b418126 0x2d0e09988fe822b 0x2d16188830f0a3d) (w 0x1d3c5a3c5490f9d 0x85c04288c29693 0x14d42a487ec9697 0x2aee55d83ee969b)) (q (w 0xd425a7c3d30a31 0x12942904b518792 0x2d5629484e496a7 0x1f4a5abc56d0c4d) (w 0x15043dc4b599002 0x15243e14b5b8e96 0x152c3aa4b5d8e9a 0x14c43aa4b5f8a8e))) (q (q (w 0x1d625b0cb4d0eb6 0x1faa5b1c7550a7a 0x2d8e5b185490a82 0x2d9639185290e49) (w 0x2d9e3dc853d0f69 0x1fb25b4cb5707dd 0x8125b5c7eb0a52 0x1f3a5a5c2091696)) (q (w 0x83a5b6c7d30a7a 0xe6c4c64b6f845a 0x81a5b9c09116e3 0xe4c55d4b758456) (w 0x125c28b4abb825a 0x10725bbc4db0492 0x118410a4b7988ca 0x2c561b18b1496f7)))))) (q (q (q (q (q (w 0x2a262168a8906a5 0x2df604281690411 0x230431c8905082a 0x241621c840504ee) (w 0x1c2a5bfc1150429 0x90c2834b81848e 0x2e164d586dc9707 0x14525c3c8090851)) (q (w 0xaec1a74b8989da 0x10e42028a888577 0xd3a5c5c29d1513 0x9ec3fe4b8d879e) (w 0x2bec57c4b8f84ea 0x10e4202888c9723 0x2e4e18b83f0911b 0x2e5618b813507e5))) (q (q (w 0x89c5cbc115041d 0xade15b833a9733 0x2ab25cdc3470839 0x10d425682d708ba) (w 0x2e761138264955b 0x28625cfc0af0009 0x3cc06f4ba1853a 0x6dc107807f05fe)) (q (w 0x7400981b5035a 0x10e420941b5808a 0x86c56a4ba3880a 0x1c0024ba58722) (w 0x2ea63d582de974f 0x2eae14e8a6f0185 0x2eb613d81750829 0x141a47ac8f50185)))) (q (q (q (w 0x11343f64baf88ee 0x105450c86349763 0xa74202843904ee 0x10b457183409767) (w 0x2b8e202829d04ee 0x22022d6c5ad03f5 0xe6c5354bb58a7a 0x2ede0b3819294d7)) (q (w 0xb7a5dcc99d0205 0x1c4c16f4bbb8f46 0x27de4fb8a04977b 0x282a502c4731411) (w 0x11e45914a0988ee 0x2c8e5af8b489417 0x160a4d6ca091359 0x11ec14445838046))) (q (q (w 0x243e21c890e8513 0x294a330c21d0cc1 0x114c00a4a5389e2 0x28c63698a30802b) (w 0x2662515c79d1455 0x8ec5594b49845e 0x2b8610c8ae09567 0x2862140c26b0501)) (q (w 0xc1c4d84bbf89be 0x26de26e89b69363 0x25e21fec97707f9 0xc1c1eb4977860e) (w 0x25e611d8ab087af 0x26ca558c4dd1719 0x9ac5c749b3860e 0x2ece26f8bb2971f))))) (q (q (q (q (w 0x2eaa25cc4bf0971 0x183c5234bab89be 0xe4427684fd0cce 0xbc623d82f0948f) (w 0x29aa566c21b1599 0x26c4a64a6b8122 0x126c2314bc18726 0x4025e1c1a708e2)) (q (w 0x11c45094bc581ba 0x8bc1074bc78906 0x2f2e0bf80049793 0x284a5e6c1630009) (w 0x156a5e7c47b08da 0x2a425e8c17102d6 0x114c5624bd38a96 0x2f5e0518b7497ab))) (q (q (w 0x2e425ecc18f0009 0x203c10181fb15ba 0x31a56ec21b0fee 0xe1c4344bdb8066) (w 0x2bec46884fd08d2 0xc9c0da4bdd89da 0x1424188f917bf 0x83406e81a30bda)) (q (w 0x414117820f117a 0x80c59e85cb0dae 0x2fc3c587890d22 0x2f7c0024be182e6) (w 0x3742f181a30bda 0x8bc10788bd041a 0xe1c36b8869020a 0x13f42328469072e)))) (q (q (q (w 0x1fe43368afb09f6 0x7743da871517c2 0x174458b8a2703b6 0x1e2c3c4869115ba) (w 0x17b60b9821b0ec2 0x21ec0d38bdf141d 0x2cf40744bdf8342 0x2f7c0024be1872e)) (q (w 0x120c47c4bdf8346 0x83c06e8a0f17be 0x1b5c117898b041a 0x86c082810b17c2) (w 0x11a41ca850097bf 0x1c545ef886917c3 0x289c0ed81dd0f6a 0x16742e9866d162e))) (q (q (w 0x13c40fd85c50ff2 0x1e2434884d509de 0x86c09980bf0ec2 0x171c56f4bdf82e6) (w 0x289c2b08bdd0ce6 0x17b42e882490496 0x1a440b98bdf15ba 0x17b610d87610f12)) (q (w 0x173a56fc21b15bd 0x186a5efca111582 0x2ae42f84be382e6 0x18ac42285e914c2) (w 0xbc18b83f10c4e 0x2ae61e7846710d2 0x8325f2c46f0a0d 0x3741074be788be))))))) (q (q (q (q (q (q (w 0x2fae1b384ea97d3 0x2fb628c81cf0a29 0x6625f7c3b70a11 0x22419f4bf18b62) (w 0x193604a864c97e7 0x27c25fac097067d 0x2643184bf7848e 0x7ec0ef89c917f3)) (q (w 0x86412f825b0406 0xf1616b83c497f7 0x1fdc40788bf03f9 0x258e16b896297fb) (w 0x1f625ffc0311265 0x1fa2600c7df0a62 0x300e3f887d10a6e 0x30163ad85330e9d))) (q (q (w 0x1422603c4cd09f5 0x14a4604c50705f6 0x30361b482a29817 0x303e04781251135) (w 0x1e02608c05b0179 0x1f82609c7d9087e 0x305638087d90876 0x209260bc21b0e99)) (q (w 0x120c30b4c1982f2 0x13b44564617838a 0x5ec24485f49837 0x3076117897e8beb) (w 0xb0415e844b054d 0x30861d883fa983f 0x1cea611c3bb05fd 0x1b024c1c7011306)))) (q (q (q (w 0x2342ac4c25812e 0x18e42094a1f943e 0x30a626e8732984f 0x13e2615c5bf0185) (w 0x24a604b83911252 0x23ca616c21b148d 0x170c3fc88030cda 0x79424181c491e7)) (q (w 0x1afc5d287ce985f 0xa8a618c7b50e76 0x2b141514c3386c6 0x30de1ac84e2986b) (w 0x26e261cc53f17dd 0x1b52464c1731192 0x86c10e872f104a 0x30ee16c82db05a6))) (q (q (w 0x30f6188830d0869 0x10d261fc2630e91 0xc443d18c41888e 0x310e3cf879b061a) (w 0x1cbc4dc821b0cdd 0x13b43cb86f5040a 0xc4429387ab187e 0x2cc0024c3f861e)) (q (w 0x119425d8c3e988b 0x6e40d981b71886 0x30fe3d3879f08fa 0x18e44dc82050e5d) (w 0xe4427684f90cda 0x151c29887930f56 0x1bd43d1878b0f2e 0x311e23e84650f4e))))) (q (q (q (q (w 0x81439789b90de9 0x1eac468866d0c72 0x30ec3d189670a62 0x6dc2328749188e) (w 0x11f43cb87a70372 0x1e8a61dc1b312ce 0x30fc4b38c3b0a92 0x29dc621879f0366)) (q (w 0x282453b4c3b85b6 0x30ee16c82db1876 0x1eaa61fc52b1689 0xc3c18884ed0a4e) (w 0x311e114872e9887 0x3126223879b1372 0x8bc36a812d17f5 0x1d24114872f02e6))) (q (q (w 0x18e462489670a92 0x19cc33685d90b8e 0xb6416d82d311a2 0x85c3af868f0602) (w 0x13b433789b892cf 0x1324223879b188e 0xc444b387930a8e 0x1492264c2170616)) (q (w 0x6fc26487ab0a62 0x2f1c232830f0622 0x14c45a241bf85b2 0x86c46844c98f56) (w 0x7ac2a482628a4b 0x18e433685250e92 0x1cba264c4c91372 0x132623284c9147a)))) (q (q (q (w 0x6fc2648c410f35 0xb641888a09178e 0x6fe37a879f061a 0x37a186c53d09c9) (w 0x18410682150466 0x10340df849105b2 0x18661d82db05a6 0x1c4a0dfca470f1d)) (q (w 0x1e7c030879708fa 0xb4e0f5871280c3 0xcc16cc56b018d 0x18603087a285b7) (w 0xfba248c14704c9 0x131a264c3cf15e6 0x29cc10342d385a6 0x259e11c866f840a))) (q (q (w 0x2f2a1eec29d07b9 0x27f2412c8251832 0x8cc28549fd8432 0x28ec1054a73876e) (w 0x16262c488ea95e7 0x13042a4881f03e1 0x1e8c22684c500c6 0x1843cf830b0622)) (q (w 0x86c0df4b4580be 0x30661c382d0837f 0x2c6c42e82ef08b2 0xf3c21e81331022) (w 0xd843c787750d66 0x13a40df878b158a 0xc045a2872f0436 0x30f43cd840d0ebe)))))) (q (q (q (q (q (w 0x1d242a3879303b6 0x1e9c29887ab09da 0x13042a486f50a7a 0xc443d1844d098a) (w 0x2d16030879f0616 0x1c4c51ec2291479 0x131c5c181f08e27 0x17c18583110a7a)) (q (w 0x1e8c030879f00c6 0x18e1e7885c80bf 0x272455c88f315bd 0x92c0ef8387072a) (w 0x2f7c48c885d0492 0x1a3c18080330266 0x10fc0b9821b0ebe 0xaea55cc3cf09ba))) (q (q (w 0xe1c1ca88690496 0x13743af868f0602 0x95c56042bb879e 0xaec329885d0cce) (w 0xf3c26e821b03be 0x2f7458686669583 0x1a3c18081350246 0xc061e784dd0ebe)) (q (w 0x246442e80310575 0x125424b8ac10602 0x111c3cd829d1636 0x2ae4359836109d2) (w 0x2bd43c5878f079e 0x1e5c0b9821b087e 0x1eac2a38793168a 0xaee3d1879f0a62)))) (q (q (q (w 0x114c56281bf0f15 0x1e4c3d582bb0eea 0x1e8c3cf85470a62 0xfe40a483c6837f) (w 0x2b3c35983670802 0x1e5c1878a910f16 0x13042298775168a 0x1e8c188830b00c2)) (q (w 0x4cc48c42bb8f3e 0x1e2c40686b30066 0x1dd415d879314b6 0x131c21b845303b6) (w 0x86c0b981bf0982 0xc4462187130e5e 0x1e8c030879f0616 0x13dc37a8b450f2e))) (q (q (w 0x1e2c56786b2837f 0x2d143cb8a9106ce 0x18426084530eea 0x1e7c3d183110616) (w 0xa7454d834e8577 0x1e3c187c3cf0603 0x139c39782bb0f26 0x1e6c3ba84db00be)) (q (w 0x13043d5844708a6 0x6fc3d3853d187e 0x1e7c18583110dea 0x2d143cb87a300c2) (w 0x49c4a1405f84a2 0x1e8c2a482d2837f 0x1d2418580610622 0x2a9202fc79f00be))))) (q (q (q (q (w 0x2b45e64061848a 0x58c0c440ad840a 0xb4e1e78aba8577 0x392185c3830ca5) (w 0x2fe410140e581c6 0xf1e05f8b968623 0x38e07380e307dd 0x6451d817d0575)) (q (w 0x90455240e7840a 0x131e1c88ad48577 0x141a347c2310a19 0x9dc28e46b3844e) (w 0x1c4e138896a8deb 0x92c0b8816b15b1 0x28440fd8a27145a 0x1cbe2e385d909a2))) (q (q (w 0x15640b0c19f02c1 0x133c26882c5058e 0xfc41e683a0833f 0xcc0cf831907e6) (w 0x187c2fd85b5018e 0x15fc2bc80590af6 0xb164fa856b0042 0x14321d0c9f70a19)) (q (w 0x1fbc39087e90902 0x142429e87c28c3f 0x1b523a4c61f0f8e 0x1d7e1de83a70772) (w 0x2d9c38a88810f69 0xea450947758ebe 0x1e2e3dc86e50776 0x1e2c3af87750f6d)))) (q (q (q (w 0x1a7c1de86908ebf 0xf341e989b11462 0x156c2d981608eeb 0x8424c86510c9e) (w 0x18cc422856b0a36 0x1d8c3ba83ef0c4e 0x1d241c1875f08ae 0x133c2688097010e)) (q (w 0x7fa0b0c4dd09b6 0x94c0b086519856 0x134410b821b0432 0x5860ef81dd0266) (w 0xfc42fd8bdb0631 0x284412585110af2 0x18bc2e9802113ea 0x7ec2e287f911ee))) (q (q (w 0x77409984d102c2 0xb8c1f8416183be 0x284428882e387de 0x17143fc862f0ba6) (w 0x1dd609984d103f6 0x21c32785b3033d 0x146c0ff80210932 0x18cc42285c70ad6)) (q (w 0x136c26882e30c4e 0x16d40cf42c7858e 0x15ac01080590af6 0x1d241c183f30c66) (w 0x194416184dd010e 0x94c16383d309a2 0x5843ba82170436 0x67e09981dd03be))))))))) (q (q (q (q (q (q (q (q (w 0x2d9c29e83bd0dc1 0x146e3e389f70a0e 0x1fba2d9c4d10ca1 0x16d63db86e3077a) (w 0x18fc31e862f0589 0x1d242da851b082e 0xb842d98097010e 0xb1c1e9819f05ca)) (q (w 0x85c10d821904a6 0x137426781610eea 0x5860ef81dd0266 0x24c06485bf03fd) (w 0x16ca0cfc4d1004e 0x276412f42c58266 0x144412e42c789a2 0x174c28dc3ef05c3))) (q (q (w 0x16ce2e287f90c5e 0x1eb42dfc3bd0db1 0x14f4370463d8f8e 0x1c8c5e187ea8c9f) (w 0x282428346518fca 0x19442df8b670e2a 0x1d242da875f05ba 0x23c163821b042e)) (q (w 0x67c0b082c5012e 0x58609984dd09b6 0x24dc0fe81950b65 0x13f42888814833f) (w 0xb16266821b10ba 0xe0c16284dd0c79 0x8640cf42c58266 0x58409984d1011e)))) (q (q (q (w 0xfbc0ca82e0833f 0x17642b5862b0192 0x25c5fa860d1182 0x4cc1c1819f058a) (w 0x18ac28d419f82c2 0x2fd430688c10bb2 0x17ec18c42c58266 0x845a189af0af2)) (q (w 0x111c4bd42e18266 0x1f9439187eb0fba 0x282c3f743a18742 0xe843f187e90fb6) (w 0x136c28dc51d04e2 0x18342b582e08b67 0x5a44fa83f10b66 0x25c0cf816102e6))) (q (q (w 0x85c162838f174a 0x1444125824904be 0x1e82162c13304ba 0x147417482710742) (w 0x1ffc0108b43135e 0xb1431986290ad6 0x97410b82490496 0x5cc0b484db04be)) (q (w 0x25c0cf816102e2 0x25c47a8133174a 0x1ffc28d42c58266 0x29f406482170b1a) (w 0x25c5d282c5032a 0x5a409984db09a2 0xb160cf816102e6 0x1d22170c47d122d))))) (q (q (q (q (w 0x134449b82170436 0x19ca174c13309ba 0x1c4438686870e5e 0x245c232847d0a4a) (w 0x1efc3e087c302d2 0xba40fc84dd09b6 0x5840b9819f032a 0x1fa417087da833f)) (q (w 0x1f1a0fcc7e30e42 0x1f040cf89bb13ee 0x137426d81f90f7e 0x67e0b0817302d2) (w 0x27dc391847d0fd5 0x1c5419a8bbc85c3 0xbe43e3848708e6 0x5a422189bb0842))) (q (q (w 0x5840b984dd0f7e 0x137426d87c1058a 0x5a426d81f8858b 0x1f020fcc16102e6) (w 0x204423287bf1376 0x67c0fc82c50436 0x13340b0816902e6 0x1efa0b0c4dd09b6)) (q (w 0x13743de419f82e6 0x672162c16103f3 0x1ed2174c4d10b5a 0x27c4390438f959e) (w 0x19943e143a1842e 0x85c545451b89ba 0x171c22189a9155a 0x1474567860d0f7e)))) (q (q (q (w 0xd8c29f87ad0ef2 0x13443de8c3306b2 0x9c428d84dd0a1e 0x282c55645ad82c2) (w 0x1de456787bf0886 0x30cc1ac83630f5a 0x13743e145b38f7a 0x16b42d9851a8b7f)) (q (w 0x1f040b084dd0a1e 0x1f1c26e84db13b6 0x24b43e1451b89ba 0x58426e87bd0ef2) (w 0x137426d87c08b5b 0x18f61388b788b67 0x205c33683410a4a 0x25c4d485c50ff2))) (q (q (w 0x283a328c21b09a2 0x132c1b8849b0646 0x76c2e98a2f0986 0x119c2348547088e) (w 0x1ed417487f908ca 0x23cc3c486910ec2 0x5cc567843f03f6 0xcc28d821b09a2)) (q (w 0x1942174c5b30b5a 0x1efc3d686518886 0x16cc28d84dd05d2 0x2b3c32887ca85d3) (w 0x5842d982e90f5e 0x13a20b0c5ad0a36 0x5860b082c506b2 0x5860b084470b7d)))))) (q (q (q (q (q (w 0x1f02162c1251285 0x1f1426e84db02c2 0x17c444416189ba 0x146e45a87c285d3) (w 0xe3e3ec838f0f01 0x1efa2d6c82d03fd 0x19463bc87ad159e 0x1dec2e28817125d)) (q (w 0x25c56781ff0f0a 0x26ea397c17309a2 0x13743a6474982d2 0x1cbe39787dc8ebf) (w 0x170c3bac5670331 0x17062e081fa8f1f 0x146c3e0479389a2 0x137426d851b96ba))) (q (q (w 0x58626e87c502c2 0x5860b084dd0df1 0x134404b85ad17e9 0xe9c1dc8bba8b5b) (w 0x1e6e11988648f2f 0x1bd23cfc2310e41 0x25c48547a3905a 0x1e8e3d189a88f4f)) (q (w 0xe8c36a84770d91 0x142460485071872 0x17c1bd82de8f57 0x22264a287f2905b) (w 0x2ce4372821b0d99 0x60c14984249287 0x2bc148834c928b 0x2516244894492d7)))) (q (q (q (w 0x40a4bdc8a30e15 0x1340e082fd0032 0xbf623b8ba88383 0x86c3a949d98756) (w 0x201c0fd49f18fca 0x27de29e87ec900f 0x17c3fa4a0982c2 0x19602f80648feb)) (q (w 0x20a245ec05f1179 0x17c0f7482980be 0x79602f81e483df 0xb7a32ec05f0cb9) (w 0x17c0f442df80be 0x236e02f88da83d3 0x2aca517c05f1639 0x17c4bc4a3180be))) (q (q (w 0x185e02f861692f3 0x30ba4cbc05f132d 0x13344a3405f80be 0x301c2c980c6928f) (w 0x7ea53ec9bb08ca 0x2a960fb84d11306 0xd32559cafb10d1 0x30c43f54ab98776)) (q (w 0x1ba2560c0bf03ee 0x137c3f2497392e6 0x1c5c26f871c963b 0x2c7658e87c6968b) (w 0x2de63df84df0fad 0x1f345c1c4df0f79 0x1bfc26f86f8977b 0x1f8426f87c297f3))))) (q (q (q (q (w 0x30ae1a5841c980f 0x30be21f843b0efd 0x30bc37884390dfd 0x1dfc26f8778985f) (w 0x1b6426f86de9867 0x171447b80c69877 0x134461fc1fb187b 0x31040b48a7c9883)) (q (w 0xe0c1a64a7d8266 0x1d3426f87529883 0xb1626882c49887 0x104c23285051639) (w 0x311e2678b7902e6 0x1eb2624c3631779 0x1ee2625c7b309be 0x1f22626c7bb0a52))) (q (q (w 0x584627c7e709be 0x31442948b1c98a3 0x5846268ac50896 0x14c4560874a989b) (w 0x58456287bb1486 0x301a560c4f707d2 0x3134560844b08a6 0x58450487f29583)) (q (w 0x313610b8b969413 0x584504853116d5 0x304660888bc9413 0x2634629c21b16c1) (w 0x2b0404b8a090722 0x1f4a560c161099a 0x2ef262ac5290a66 0x2b142258c510a66)))) (q (q (q (w 0x1fca43bc16110ee 0x1fb22d5cc550b56 0x301262ac7d50a8e 0x14d429885331862) (w 0x21dc19c85ab18aa 0x58405f81f71582 0x2b060b08c5290ef 0x2b74602c58d018d)) (q (w 0x29f43ef817318a7 0x1dc435084cd0266 0x58426f87e70f52 0xcc3e48ac116c2) (w 0x12560c1610f0e 0x1c1a62bc3bb12d6 0x282443b81611582 0x2a944c1878e9583))) (q (q (w 0x1e040198a7d1826 0x21dc38081f7180e 0x28245608c4d0a62 0x1e3e0b08b61017e) (w 0x21de3c7816118a9 0x282629885330f9d 0x31023c7c78f10ee 0x5843f6487784e2)) (q (w 0x10ce219852094fb 0x1e3c272844714fa 0x2a9656b8c0694fb 0x311a560ca7d0f1e) (w 0x205c401833f0706 0x5cc0ff85c50b86 0x2fe45bc8097174a 0x10dc268835d1896))))))) (q (q (q (q (q (q (w 0x2b043c784e709ca 0x137c4f84c4194fa 0x85c10d88650f8e 0x2b8461d8c3f04a2) (w 0x30cc5bc803302e6 0x4cc3c784d117f2 0x30fe6208a7d1582 0x311e3c288810e1d)) (q (w 0x11bc4d683770a3d 0xdde28385090962 0xddc3dc872f0e09 0x2322258c2170436) (w 0x1e1404b894d112e 0x1bc43bb877d0efe 0x91c1bb472f89a2 0xb143dc87150dae))) (q (q (w 0x4cc26880331282 0x1bf43d186f6912f 0x1154268872f112e 0x96c56e85d08e5f) (w 0x1a443d885ed02e6 0x2e9437b87890ec2 0x115461f84b10e5e 0x13345608c511882)) (q (w 0x4cc1f4878f09ca 0x21943e944b194fa 0x1b5a2e6ca910b9a 0xb7a397c7af076e) (w 0x188c23b88978756 0x21fc5a248c992e6 0x1cbc2d688c910c6 0x141c60485090706)))) (q (q (q (w 0x85c10d82190b9a 0x16b60b0878f0962 0x16b43f984331639 0x1e3c27281610436) (w 0x17366248c328b5b 0xe3a397ca911779 0x218c22587cf1522 0x1e3c27284b1088e)) (q (w 0x1e3c27284470e02 0x25063c78aa51193 0x250462587a316f1 0x16b4464872f0b9a) (w 0x1e3c27384d10962 0x16b605f8c4c8963 0x1c1c3ef8acf0f75 0x2fc5cc8c428f47))) (q (q (w 0x992464ca7d0962 0x87c373894192f2 0x85c3ad87f30e4a 0x12ac16e83e492f3) (w 0x9940e981eb0276 0x2d14291852104c6 0x310c58e821f1876 0x5844648979042e)) (q (w 0x29f41f484b10f1e 0x25e61ae8c3283a7 0x233a0dfc4d1037d 0x312c58e80970722) (w 0x28c45a2497992f2 0x25e401981bf1876 0x310c3c784e703a6 0x58462788c90962))))) (q (q (q (q (w 0x6fe53e8bf914fa 0x74e51f83f50a45 0xfd63ee8acf0f71 0x171447b89e317f1) (w 0x25c2e684d11352 0x74c10b872f1896 0x313c5de84b11886 0x139c0b081bf14fa)) (q (w 0x1e8c3c341bf8f1e 0x12c6252806483a7 0x17360b081bf0fe1 0x1fa2397c3351775) (w 0x2fa45dd478f9656 0x137c3c787e28f47 0x1e3e2e681bf0f8a 0x6fc1518b190fd1))) (q (q (w 0x25e629588de9193 0x26b63aa846f1419 0x297a506cbf70e41 0x238c45b816908ca) (w 0x28c626684d1088a 0x28fe3f184df0f89 0x17f44f34a319462 0xe1c43485db021a)) (q (w 0x19b427e8afb072a 0x1fe40ef81dd04b6 0x7ec16385d10c52 0x28c43ed88c715ba) (w 0x7dc26684d10552 0x6fc34e876d0f42 0x2324163c21b0266 0x6fc3ab85cd147e)))) (q (q (q (w 0x1f6c4638c528bfb 0xb1c3c180330bfa 0x1d5c3e887ef0266 0x13343d0876d0d3a) (w 0x1c0c3c781bf03ee 0x26245dd42c7837e 0x1c842fec3bf0756 0x85c10c83a10dc6)) (q (w 0x171447b87a68f1f 0x13443c789a91193 0x279e0df8ba50fde 0x279c46388c903fd) (w 0x1d5c3e887b7012e 0x6fc0fb84d10e06 0x267c41942c7858e 0x232629687fb1067))) (q (q (w 0x233c1c188330a09 0x23243db80970a5a 0x6fc3ab81bf0f1e 0x2352419c2c70b9a) (w 0x1fec464c7e9066a 0x13041ef88d493cf 0x10ec3f184a10a3e 0x130252fc52d086e)) (q (w 0x28fc53ec4a10892 0x297c209c41308ca 0x1e0c26787e90652 0x7fc2e18803159e) (w 0x1f6c4f387b7012e 0x231c16385cd0a5a 0x7dc0df87031066 0xe8c5dd41ff89a2)))))) (q (q (q (q (q (w 0x11d439748338766 0x23dc062472f8912 0x34443c49e78b8a 0xb1437183b1126a) (w 0xd5c14589a3004a 0xa8c58c42c5837e 0x297e0df8a3f1347 0x300c52f844f0589)) (q (w 0x17340b087b70fd2 0x1fbc10d82c707d2 0xb160df875703fe 0x7c43fa83df1015) (w 0x11b423e81d11776 0xca453e896d08f6 0x278c3c141f1947e 0x1b8c3f48c0303e2))) (q (q (w 0x17141c1839b11ee 0xb1404b89a9119e 0xfa42e6816109a2 0x1fbc10d8703058e) (w 0x7c60df875703fe 0x21e41a680d10581 0x13fc20b838304e2 0x10ec3f18a7d08ca)) (q (w 0x1c0c26784cd086e 0xca4209832906ae 0x662068c7b7099e 0x3443c18033087e) (w 0x1f6c60187e90b9a 0x159c16383e902c2 0x1fe433685c31006 0x1c0c0f888c703f6)))) (q (q (q (w 0x1fbc10d84d103ee 0x3460df875703fe 0x1c0c21d88910fc5 0x2b3c3c183290826) (w 0x300c2e1880301a2 0x1f6c46381fb0fd2 0x7dc26784d103e2 0xb1c1f485cd02c2)) (q (w 0x7fc3f7821b0e06 0x7ea068c1bf0eae 0x11fc16f41f191e6 0x1c840db820c83ff) (w 0x238c2228217116e 0x2b4c3f441b79462 0xb163e284df0fc6 0x342163c3bb12d5))) (q (q (w 0x6fc0b087f1058a 0xee4242850481a3 0x6fe14782de82c3 0x1c72162c31907d9) (w 0x267c16f44139692 0xeac284441788e6 0x11fe119820e88e7 0xb7a27fc3351409)) (q (w 0xea45dd45cd8772 0xeac1df8bba90f3 0x1d2c10d87b8919f 0x28c608685ca92d7) (w 0x2b6252fc4771775 0xefc2864a7d8242 0x37416f83bf8916 0x2b0623f8989154b))))) (q (q (q (q (w 0x2b4e36284dd0d6d 0x16cc6274b1981a2 0x2fde4ac88bc8b67 0x1f0c61dc4dd0fd9) (w 0x86c5ae4c3f8a7a 0x2d7644484dd0f8e 0xe4448b81690f25 0x303421a87ad0966)) (q (w 0x13742238af106c2 0x31040cf87929883 0x1be43de87ad0722 0x1374223885f0f8e) (w 0x9dc21f88ca833f 0x1ee43ee878502e6 0x2c62620c4cf09a2 0x30fc2a88b5d033e))) (q (q (w 0x300423e89ba833f 0x7ec392816902e6 0xe4427e86730b8e 0x1eec38387d50fe6) (w 0x2d7458c885f033e 0x154426684d1088e 0xb7a0cfc5b3187e 0x9dc4654b5d88ee)) (q (w 0x1b9c4ec87249803 0x8642848c090a0e 0x85c3e184dd0eb6 0x67c27285b3088e) (w 0x1e1c0b98c0093b3 0x16fc38387df0f76 0x203421b84cf09a2 0x16cc223886306d2)))) (q (q (q (w 0x67c27284e71632 0x1d7c3ad49d993b2 0x137460b87c68ebf 0x5cc3c94c019112) (w 0x1ef43df87ad0722 0x1e4e26e87c70df2 0xe440b98a5d09f9 0x1f543f987df0f76)) (q (w 0x134443187930e0e 0x30042d9880d099a 0x67e0cf89d91632 0x1f1a331c5470cc5) (w 0x151c2df479389ba 0x67c2a387ed033e 0x67c58c836709ce 0x2564050818a833f))) (q (q (w 0x7140d388cf0742 0x22f40f680470bc6 0x1b8c3908c1d0902 0xe860fb82170432) (w 0x233e267843f1369 0x67c4ecc9db0fe1 0x7ec389833a833f 0x19cc33685c71182)) (q (w 0x1afa389c39109fa 0x2c664868a5d81a2 0x32c19b85eb12b1 0x85c4a1897b117a) (w 0x1f3c38987b48bd7 0x17ac26684d116d6 0x2974578885f09ca 0x1c12389cb550a1e)))))))) (q (q (q (q (q (q (q (w 0x2bd43c04c019882 0x300438087d90f6a 0x217c2f58c018f9e 0x2c643898a5d09d2) (w 0x34a2f5c19f16aa 0xf40324713828a 0x305e01b80d29633 0x14c456b4c3f8142)) (q (w 0x67c58085ea9883 0x312606e83368bd7 0x232e26784d11195 0x17ac0cf85290865) (w 0x313e01b8712989b 0x25ec5a488db0142 0xe0c581497b9286 0x19b44a384fd0dc2))) (q (q (w 0x232c0fd82710ff2 0x13445b587d91306 0x10dc3e781f7099a 0x300427084470886) (w 0x67c28784e112f6 0x111c6268a5d0896 0x67c21985eb0886 0x137c35e45eb8bd6)) (q (w 0x1134603497b8d6e 0x232c10b83769803 0x11545bc817304ee 0x312c21b8c331802) (w 0x2a1c40684e506d2 0x3444bd8bf90a52 0x30045808c0686ef 0x1fe41c889949197)))) (q (q (q (w 0x5cc40681fb1896 0x232c6038b790a62 0x25ec1bb8b1d0436 0x13445fc8c43177a) (w 0x67c2f580d1099a 0x17ae2238b1486ef 0x111c2f582a312a9 0x67c1bb8aff14ba)) (q (w 0x17ac47e897a8bd7 0x67c1bb853301a2 0x17ae243872086ef 0x1072465c3831419) (w 0x232c19d82710bd6 0x17ae37185c5102e 0x7ec0b4889d0e41 0x25f4390489d89a2))) (q (q (w 0x23040fd833b02d2 0x13f4339866d0b8e 0x13441f483910aaa 0x1d5c3f7821b099a) (w 0x255605080049197 0x2fda4bec52b0fd1 0x1edc0528995845e 0x1b8c1c183910e42)) (q (w 0x1fe4336894709fa 0x1fbc10d81fb1806 0x133426888c712fa 0x344360850f03ee) (w 0x1cbe3978422928f 0x268a506c3831329 0x67c3f78555036e 0x251c4be8377147e))))) (q (q (q (q (w 0xfa41bb819f0eae 0x22745e085ea836f 0x6dc3db88cb0f1e 0x1d5c381894709a2) (w 0x1fa20dbc377033e 0x1c0c4a381b70882 0xddc51f819f0eae 0x134603388da836f)) (q (w 0x67c28781b71805 0x22443f441b786ee 0xddc0cf8a3f036e 0x1f603e84c2833f) (w 0x2cfa0dbc3bd1605 0x2d7438c4377899a 0x155611885068987 0x2eea2f5c14500c9))) (q (q (w 0x2eea3c7c48908ea 0x2276390848308e2 0x1c5a3c9c7930fe5 0x54432e872509ba) (w 0x14d40688ad311b6 0x7e60fc87d49197 0x14d42d988cb033d 0x111c61d48cb833e)) (q (w 0x109c12884e50a36 0x146c2198a430a37 0x146e068897b0867 0x54425584b904cd) (w 0x7641f2806505ba 0x139429085230176 0x232c219851b0b66 0x232c28d88fd033e)))) (q (q (q (w 0x4fc03242dd833e 0x60c211443382a2 0xbdc081451b852a 0x1c82465c299009a) (w 0xb74360819f0cba 0x54446d494781a2 0xb7406886c1128e 0x24c427d40d1833e)) (q (w 0xb740688a3e833f 0xb761c183ee81a3 0x21fa498c4a705bd 0x26c55d487f847a) (w 0x3446148740928f 0x1e1c26e877892f7 0x1eec26e87ac92fb 0x204c288885c9347))) (q (q (w 0x204e09984cd0722 0x13a427384470aa1 0x290e10c8202947f 0x15ec4e483d312b5) (w 0x7cc04e85590ab6 0x21140fd82030102 0x13f433985c70cce 0x206276821b0722)) (q (w 0x2632149c293003d 0x263604d855989da 0x1c8402483450205 0x1edc0c78005019a) (w 0x29763e2821b148e 0x1c8445e85fd12b1 0x1d5c3f88a5d0fde 0x17f6065873d0fa2)))))) (q (q (q (q (q (w 0x297639e89470f6d 0x187a57fc4ed1675 0x1fbc58ac9890f2e 0x297457f8b1d8e42) (w 0x17f43718219025a 0x1f141e7873d0eae 0x1c822fec7d10fe2 0x1e7c3f74b3b845e)) (q (w 0x2cec371812d15fe 0x1f141e785fd042e 0x17f63e887570fe2 0x2e5425987490101) (w 0x17643178435145a 0x19c42218863155a 0x2bd427e87bf0ce6 0x1d8c3bc87ad0722))) (q (q (w 0x1d2627686930f1a 0x46c4078ab50205 0x13b460d825b0cf2 0x171c46c801e956b) (w 0xf04318867305ee 0xe0c1bd89c909fa 0x64443d810300ce 0x2ad405d80cd019e)) (q (w 0x13dc00280070092 0x1a443b0878909da 0x21ee60e8361148e 0x13f41c180cd0205) (w 0x142e88049101e 0x1c5460e895510f6 0xda42768749148e 0x11fa43dc361181a)))) (q (q (q (w 0xeac19b48d99892 0x307445e895512b2 0x2cee46c87c6956b 0x22f259fc56d0b9d) (w 0x185c17981c7036a 0x36c06e83c112e2 0x14024810301f2 0x76c3f5811b183a)) (q (w 0x30744aa825904b6 0x5ac156819692e3 0xcec50f83ed04ae 0x189c1f7857b067e) (w 0xe0c03385b10ffe 0x19430c86110c1e 0x3340c883510206 0x28b44b8824b0176))) (q (q (w 0x1ee43d2869f079e 0x25540028049000e 0x1e143918b3f183a 0x21ec59d88d9079e) (w 0x1faa156c36106d2 0x22f401b807f03ca 0x36c06e83c105e6 0x14024810301f2)) (q (w 0xd843918c1d12aa 0x86c1b088d9019a 0x30b438242ad855a 0xab437c86f711b2) (w 0x110c55642ad86c2 0x25c64b2875490f7 0x19f43ff85a3156d 0x272c5c44aad8cf2))))) (q (q (q (q (w 0xe443aa8447155a 0x1d141e789710eb2 0xda4156874d0e96 0x1cea156c361181a) (w 0x2da24b8c73f12ca 0xe445568c1b04aa 0x1cc41e78971148e 0xab439387330e56)) (q (w 0x26ea156c36106d2 0x2c9a4b8c47d150a 0x19fc33c85c70c6e 0x2fb42f885149397) (w 0x28b42ae8a34950b 0x13444bb455d8be2 0x2a142ae85170492 0x294c23384691396))) (q (q (w 0x5cc21f8277159a 0x1d9421389710f96 0x1ebc1b4877b0d2a 0x63c276821b06c2) (w 0x23643e987cf0e32 0x1cd43de86fb0e9e 0x1c92156c361055a 0x33446544d1956a)) (q (w 0x741008187010a 0x26ec20e816904e2 0x21ec0c784350966 0x2bd43ef844310c6) (w 0x1eec26887f31112 0x1d043ea87070f0e 0xd846068369055a 0x8cc1178722855b)))) (q (q (q (w 0x1be452386f689a3 0x291c11787148be3 0x85c26885f10e92 0x232c11787189197) (w 0x25c612387249197 0x107400e822f030d 0x10d40c784b31376 0x1f7c221886310f6)) (q (w 0x1eec4b887f315ea 0x232c3ea87070f0e 0x2e043ac48cb842e 0x1d343a7874b148e) (w 0x1c224b8c2170eb6 0x291c39f8a53848e 0x1cd43a087330e62 0xab410b89711196))) (q (q (w 0xab61b08c0d06d2 0x1b1c465c3cf128d 0x1b724b8c6f90dee 0x195a55bc7bf1196) (w 0x1416a850d052e 0x32c06780df11d2 0x25fc106820f0176 0xa5e38f836106d2)) (q (w 0x23a63bc88cb0da1 0x1f1c59dc8cb0dc9 0xda443d87b5052e 0x1ee214bc361181a) (w 0x1c7a59dc7c71676 0x259414b8b3f8462 0x2bfa14bc3611676 0x291c36b8b79825a))))))) (q (q (q (q (q (q (w 0xa5c10d8749079e 0xd84606836912e2 0x5cc13b8ac8852f 0x1f4c2768b709593) (w 0x1f2c431887b0a7a 0x1b6c10c809b1592 0xa5c37d877b0f5e 0xa5e1b08c0d06d2)) (q (w 0x19b429e84fd0fe5 0x1f7c460886310f6 0x2f04564833f09aa 0x1b9c10c809b0726) (w 0x1f5438387870f76 0xd846068369052e 0x250c5238758852f 0x1d3c3a5875512ca))) (q (q (w 0xd8414b875b0e9a 0xe4c5b44297855a 0xf3c5c0c12d16d3 0x1d0439987310d96) (w 0xab414b87350e4e 0x1c8a14bc5fd06c2 0xab610b8229148e 0x1efc2fec4ed14b5)) (q (w 0x211c1568bbd8f8e 0x21ec0658207042e 0x1ed41b48c0d06c2 0x194c3c242ad86c2) (w 0x81c4078217045a 0x2aec1f780850c52 0x1b441e7812d0726 0xda415687790eee)))) (q (q (q (w 0x2f5c3e787ed06c2 0x20ec4dd42ad8eaa 0x13940c784350966 0x29c002483b888e) (w 0x9dc55383ee97ef 0x1e143ee812d0726 0x2a9e1e78a470dca 0x85c5538bbd0ef1)) (q (w 0x2a9e1b48bf7040e 0x2ef61cb821d10b9 0xf3c5fcc12d09da 0x1eb436b87b91803) (w 0x25941b0883b154e 0x812553cc0d031e 0x5a43928c078452 0x134c3048803082a))) (q (q (w 0x10fc13b8a5b0676 0xe4c10e883b0fbe 0x1e1c3dd86e70fe6 0x30341b48aa70e0e) (w 0x10d241dc96506c2 0x9dc3e5841d0966 0x19b4460833b04e2 0x13b41cd821d09fa)) (q (w 0x1dec3d786db0fa6 0x30341b4883b0faa 0x111c272896506c2 0x2a9e06582069077) (w 0x1d645238c29842e 0x1d6c3a6874f0e96 0x2f5c15689651076 0xce41b542ad86c2))))) (q (q (q (q (w 0x20ee10b820686d7 0x2f5c14b4c338146 0x13b410e8a5a9877 0x1fbc5ab88229893) (w 0x81c3e283cf045a 0x1fc41b587b70156 0x1d5c61d86e3025a 0x2d5e14b82ad0fa2)) (q (w 0x21d41af83cf16d1 0x30ec371812d16ae 0xab43e887570fe2 0x7448b4297852e) (w 0xab650584790532 0xe125abc2770c09 0x2d5c48384070812 0x86c3824385882a))) (q (q (w 0x228c38444098dd6 0x1ffc0b983849147 0x7fa1c2c2770c6e 0x12042a941ff88de) (w 0x25545dc49078a1a 0x14225b4cc1d16af 0xbdc1564907920e 0xc4618881fa855b)) (q (w 0x1a4a61dc2310e11 0x1d8a625c02306a6 0x3136307826d1562 0xc42540c24b1501) (w 0x4a42b0431197a2 0x77c4e4411d823a 0x314e1c9894898a3 0x1f1a5c9c12b1725)))) (q (q (q (w 0x17c43824c55879e 0x8b45fb820698b3 0x3176065884698b7 0xf3c5dec12d1779) (w 0x3f61d580fc98bf 0x1b5c36883850db9 0x1b2c36786830da6 0x11e4227841e98c3)) (q (w 0x3196011835498c7 0x319e36f829d0da1 0xf3c36f8b0f0da1 0x31ae4c582de98d3) (w 0x143428484790aa5 0x31b609c80f88aa7 0x1d8a637c22f16d1 0x2ac2638c26d171a))) (q (q (w 0x31ce3e38785053a 0x5cc0ef80690339 0x2e2424a82d110d2 0x256c12a83ee80d3) (w 0x27bc03781369713 0x31d65f683ef07da 0x31de60e88b90325 0x8340eac1d5176d)) (q (w 0xd4263cc233176f 0xa5c63c4c7b8c22 0x1f141b087ac98fb 0x32065da86e098ff) (w 0xfbc1b583cf10e9 0xe4c04d88870c52 0x2eda1b5c6e3025a 0x321638b8c838462)))))) (q (q (q (q (q (w 0x14f43088ad718c1 0x10f414e86e1171a 0xce41e789470dbe 0xdac1b488e9190a) (w 0x1b8c1b086d686d7 0x1c841188b1c91d3 0x31863db8b1d89ee 0x1c54643c4810aa9)) (q (w 0x31841b087b516ce 0x13dc14b8c7d06d6 0x11942aa897286d7 0x101413b890f082a) (w 0x184437e84370c6e 0x14f41a78ad709ca 0x1bc437b83cf053a 0xda41b086f90e02))) (q (q (w 0xa5c1b587030dfe 0x243e50c85ce86d7 0x221c26b86430859 0x8641c9809b1782) (w 0x10f414e8c790dce 0x1e1c3dd87070fce 0x1fc41b483610f92 0x24ba1b5c29706d6)) (q (w 0x15ec0b58171143e 0x2ddc5408b950102 0x21142ec88c10c5e 0x199c339866d0ce2) (w 0x21d432987830103 0x86c2768a470722 0x1a743f187030fde 0x194a43ac7a10eda)))) (q (q (q (w 0x86c27683910102 0x1d8c3bc87c70f82 0x228a040c6930f1a 0x287e10b894318ee) (w 0x2cec39184d118ed 0x20419c8a1f148e 0x27c452344d186d2 0x134443a4a1f8fca)) (q (w 0x21d62048c5889a3 0x2eea268c33909a2 0xeec0f28617034e 0x3e408180db01ba) (w 0x307411780050092 0x1fa40668b3b8e42 0x86c5bc4c59814a 0x318462c86e298c3))) (q (q (w 0x1edc3f787c5079e 0x21a418a83ec98b3 0x19c409181350c5e 0xf3c329885d15ce) (w 0x334637412389da 0x125c38a81230706 0x318458d86d7092a 0x1ddc1e7829d087a)) (q (w 0x1e24348876112d6 0x31fc37b87b30f72 0x13441af8c5906c2 0x60c4f58604826b) (w 0xd4c00286110092 0x33e60e80cb019e 0x26c5e084d51185 0x1b9c067872489a3))))) (q (q (q (q (w 0x2bd41c887df09a2 0x1f243c387bb053a 0x1fcc3f3836906c2 0x4d43f887071112) (w 0x1cda067c29706d6 0xe445c441359536 0x14f439f836b948e 0x189c33d813515ae)) (q (w 0x1cec1a7860f106a 0x1cac39883cf053a 0x1ce41b483610e66 0xa5c067873d0e82) (w 0x230e6418718819f 0x124407830b0205 0x32c1a980050c22 0xc2e60e822f019a))) (q (q (w 0x1c624c6c39b1319 0x86c4c686db0616 0x1ebc14e88c30fa6 0xda41b087bd0ef6) (w 0x1cd43e887d50f9a 0x31d2067c297019e 0x13b452383911672 0x1d4456b853d16c6)) (q (w 0x20d41c286270cf6 0x10f41a786110c1e 0x1d2c1e78755053a 0xda41b0874d0e8a) (w 0x1d6c376874f0ea6 0x1d5c3a387430d16 0xa5c05f80cf0e4e 0x1b8a185cc5d019f)))) (q (q (w 0x1fbc523821d1866 0x33c18587438f8a 0x4b42b2882293d7 0x81c11588e91713) (w 0x1edc3c180ab053a 0xf3c3f187ef06be 0xa5c4f58c5d0f8a 0x28c427435f819e)) (q (w 0x102c24a842a909f 0x4b441183f31366 0x18bc5bb884f0db2 0x19c43df8641108a) (w 0x85c3298a5b0cce 0x2a9c2768391087a 0x1a4c3b187c10ef2 0x10ae62e83690f8e)))))))))
set_option maxRecDepth 65536 in
private def delta0 : List (Nat × Nat) := [(0,15089733908562725355524),(10,9187564039926101622936),(16,153933775577095),(26,9740205143287027277828),(31,12987070831177568526368),(39,995381289220677764),(44,14942214005766452543494),(47,72845344643623477803466892),(48,139100368904345),(49,314474553411792000718446493728),(50,11678236816),(52,707800864651922956494531774726566355730830365632065333493043736361342882518646790),(57,128451320029296518781566984),(59,106390084249006641368277017),(62,77380144857966264442298513),(64,343042845217981180669630894461641919209513),(65,1932071729677631507),(69,63144577091456966753701091441725644806),(79,1703885825068828578298268649308164),(86,103366241001621),(92,954862088123252885),(103,76775054664260658809479286),(104,974901),(113,12986944728736519659541),(114,1531270606644060189),(115,12617949333),(126,76472638611294281497002132),(138,1269912),(142,119686534126683053747314694),(145,778601281644417364688582722438754527373252168504091983878),(154,849295782362848250364974121012),(155,1582186419313723367543556622385158),(172,1157540016085541020),(176,1153060608197435597),(182,1393944954803470532306562123364968728857985028),(190,15369412773),(192,125906229502100),(205,1950115816477630472),(207,309521886043808464729033637924),(218,4422080338616238469520364118614149),(219,9335025395927688126617),(223,1053968221517553861),(224,507612242114560930430376452229),(225,8707709976289488437405),(233,76775202215699644770852889),(234,1884331),(242,132503030833310),(244,869292046472790173),(247,132504104607902),(248,309517654655852327595355291684),(252,139653010088032),(255,139104396091610),(256,309514329408723493776458547220),(283,106115020071060),(294,23576414949478771034554374),(320,207996898847158477818741964804),(321,11953940561512800755716),(322,11953940565911115702276),(324,132506520756425),(329,69218567076679453313663109),(331,76775312950216632835448950),(333,124830151204862004619362391),(335,297081448611686526674397264017548687512426575315386372),(336,179227241136199),(337,1638599),(338,1121528813467664583),(339,1884359),(341,7140254967139149950700523096711237),(342,626470506182461408385477181637),(347,31435465893739874790965256),(349,99517413433497),(354,871611341004847081626920353808),(355,972894631258988677),(360,32947139744651717431099458),(361,38386973832974677137661972),(364,238046415101960),(365,1950098773577564185),(366,1585388571379613728),(367,15705260236),(368,130307496837220),(369,1585320401457225760),(372,106114751766686),(376,633902076091224274576795803853),(382,76776124665503221772820606),(384,4353895527688719491145),(389,76776124606955876055720054),(390,139104932995304),(391,38387748668292165217738825),(392,8052879203663402824199945335226374),(396,1513254010118275088),(397,1513262256791060496),(408,1080987069898653896),(409,1008921229187940496),(431,42208019458415513488764314744118845505),(437,63477776521384771583364065789121044545),(442,15237560095721850101786),(443,14020088511400132649020),(445,14832853180),(450,567608270036834116992248358965404722601990),(452,12987079838376621506589),(455,72543961847048437760335897),(464,76473708761137482436157493),(479,1139523418284466333),(482,1135036313747824796),(483,1540121),(491,8032096675049588280127517135863814),(493,12913288357932669026334),(494,866596112463541223880080810014),(498,123160269373598),(499,139652943790238),(506,623990696393527666154492207129),(510,633902377437140877206304964768),(511,9445746397716004733009),(516,1135006066506440744),(521,126454374367334),(523,77380661434354872274919628),(533,2776755873053610725159727004413685636279050281),(537,106114550341785),(565,144294678971646624732516993322805027389446),(569,1153060607526142109),(575,16979828890),(584,1153027620096680089),(588,1648378493627318318),(595,140754603040999),(597,1080995317913796782),(598,9372026982013452738758),(599,1144045712696983726),(600,1148550412170936464),(604,140203907686577),(609,9335119977568653639776),(611,4612122914324513988633),(612,871568125264472594461370318935),(616,4612122914324513988637),(620,1945622117152997426),(633,2576170576490284032236265043787782),(639,139104127590613),(653,1062975420436422789),(654,1531270607113986073),(658,14020097521898660306997),(681,628950013665680312978728550588),(682,140754468831405),(683,14351864145614343290884),(684,4686035995258887045140),(685,14647012050793696116740),(686,1416248423091988033481182587699682476829253668),(687,2150173130585465956269840052797468),(688,14610172612439680614406),(689,15089787958356128956422),(690,1589835545956769862),(691,3481897),(692,1265568673117315080),(693,3547417),(694,227057070751831),(695,3252489),(697,25942680003083386630013045463717159255309453148164),(699,3350797),(700,14351918195407746891782),(701,14462598659850004201478),(702,1878068122742439986),(703,14794640053176776130566),(704,3481929),(705,3763523139640452431888),(706,3481959),(707,3514697),(708,65969186483454131075728296899736969222),(711,3449113),(713,3121433),(714,76773726314024371152207981),(716,3416349),(718,3514653),(719,3547421),(720,1531279404817883209),(721,3514711),(723,2941225),(725,1157562001888608352),(726,499737),(727,30528955996465789566951449),(728,3547433),(729,17047535735),(730,1117014211944939548),(731,11252865191024542220294),(735,16107167863),(736,38388006873147058308923428),(739,3547445),(741,38084041293688384998473734),(742,1139539363418030293),(748,3547457),(749,14499618272979467206722),(750,1711436583984922653),(751,3252549),(752,3252551),(753,8707655931444088512657),(756,3449161),(757,783714856452989081),(758,35227077439593934576872123788106735641),(760,7821991513131512725544),(761,14610298737421724516418),(762,1031441426414936227),(763,8043699256026075586624),(764,15053020595190753755202),(766,38388006913699798068043836),(770,229254349103172),(771,209463139803204),(773,1391662868097171476),(775,3383639),(777,1544788004811014176),(779,72845824258971043720675468),(781,1393944955634238029669111270132103687922827268),(783,136354207334524),(785,1026906480504512540),(790,2892105),(791,3514721),(792,14647012061241271173124),(795,3416421),(796,3449189),(797,3121509),(798,127558717644869),(800,3383655),(802,14130737445697665949766),(803,14698422429),(806,1878056575655157765),(807,1157564209166516252),(808,68916594038288323839336473),(809,1711437685778513980),(811,71636086715060426458071173),(812,1860053724232958002),(813,72845197015620544632070284),(814,106114483224729),(815,77077913394053208400593041),(816,85838345315541998721253396),(817,1121528813870391512),(818,1139547611097522392),(820,37783433354953239219109968),(821,1445673074249859080),(823,954866487243538584),(826,38387453349228757064769584),(827,75264155698213596261810308),(839,139104060407981),(857,140754468831425),(874,1053962173263609884),(890,12544240880419003080729),(905,7969700589106596290696),(919,9150616501985748557988),(929,623996739879058240809334382657),(932,1557201814543277162458066164397357801552764073617356398633),(943,139650862604352),(954,1914087018988863496),(965,9298212976966775767068),(967,1117023015085490349),(969,139654889177207),(971,1139547060871864533),(973,140754468642973),(975,16980574397),(977,1117021364140081309),(979,10330613577174810533913),(981,9445872513349313855516),(1018,123706736386205),(1019,3416373),(1020,3449141),(1021,1153060608667295957),(1022,2150158270771006118228631549427716),(1023,3416405),(1024,1157564209166024768),(1025,3481957),(1026,2924853),(1027,267426484283635808378470940708),(1028,2941285),(1029,77380144799411771899379857),(1030,140754200207513),(1031,3416445),(1032,309521886043776919737882509337),(1033,314474553301111532426422091801),(1034,1715907196317302816),(1035,3514709),(1036,3121461),(1037,11363649245956354228265),(1038,1121528813735747748),(1039,1085495068914524333),(1040,62870636653083720313610376),(1041,12987070831177568092189),(1042,117110136479901),(1043,129757943210021),(1044,123706736386201),(1045,14020088513048594579485),(1046,128657693180092),(1047,37782510914142568894898184),(1048,125906699329709),(1049,1139547060871897309),(1050,3449175),(1051,1724943534777884742),(1052,1139540462392541341),(1053,12147916861),(1054,12987079838376689066016),(1055,11074289813),(1056,16980025496),(1057,16980025369),(1058,3383679),(1059,16980025492),(1060,139102516584601),(1061,15369470133),(1062,16711876713),(1064,125908377051289),(1065,12986944728738130567197),(1066,139101174407316),(1067,16980025508),(1068,16980418741),(1069,2892117),(1070,37783433305411993916112928),(1071,136904768659609),(1072,1445708813008764960),(1073,140754200355045),(1074,1153060607123488925),(1075,1153058409979617496),(1076,2150158270771006118235229424582662),(1077,12617949349),(1078,1540277),(1079,122610177507483),(1080,3137889),(1081,1153058409308528856),(1082,76170148865926649281519656),(1083,972894627433259077),(1084,9150639024383073026205),(1085,628948804444721803117698023622),(1086,240180014953599021312559489044),(1087,1153060608197271725),(1088,1153060609002537133),(1089,139101174407332),(1090,1044961021927170212),(1091,229254349103124),(1092,9372081002112122069045),(1093,196269000269892),(1094,13208400238163696214089),(1095,1873550777608962080),(1096,140754603090151),(1097,139100369035427),(1098,140754468577477),(1099,1139539363417915549),(1100,1445688469291827220),(1101,19647258416743740181053460),(1102,136355617022170),(1103,1139510223138218132),(1104,1153058409375408281),(1105,1135006073687121981),(1106,169880251301908),(1107,1153058409979510985),(1108,140754468700317),(1109,12617785503),(1110,14093884496543493054526),(1111,1139541010738348096),(1112,1148557009912299708),(1113,12148121754),(1114,140754200436967),(1115,1062977070777934025),(1116,12617900205),(1117,12617769117),(1118,11611119760),(1119,1711436584052031539),(1120,3449173),(1121,139103657787488),(1122,37783433354953238614933524),(1123,1117018063993380901),(1124,139104865853653),(1125,38386973832974677137858589),(1126,37178306330818128495681572),(1127,107598788725701835930017828),(1128,1711437685778645052),(1129,1139541013557887076),(1130,1139547061341757658),(1131,1085496718383685828),(1132,16980279453),(1133,15503401104),(1134,1085496718383702214),(1135,1153060609002873052),(1136,140754603090155),(1137,1040457422299799716),(1138,15369347237),(1139,12953493668),(1141,11363577188362316185625),(1142,136905372795073),(1143,136905372770497),(1144,14295580828),(1145,93394131737694472273100836),(1146,176473763946516),(1147,3514649),(1148,71334187369106840803901597),(1149,9335174027361385980077),(1150,140754200305817),(1151,10330505466592283009044),(1152,1153058409174081689),(1153,84628386370166254490329113),(1154,127246120699720696626585673),(1155,628950013665657792779689361581),(1156,102762421346442267177951261),(1157,1261061226339966996),(1158,136904768561305),(1159,176479535816774),(1160,210471872083772564257502339092),(1161,76171514163677233965932569),(1162,2695489),(1163,1085497268072390820),(1164,257511175429753319072771342344),(1165,139104932921537),(1166,140754200109209),(1167,1153058409308422345),(1168,117110606307485),(1169,117110606307481),(1170,18135842811238431282331656),(1171,1121528814205968548),(1172,37783433354953238614810649),(1173,54405499188271749445918728),(1174,136905372737737),(1175,1531292599292960788),(1176,1153061707843322060),(1177,99135754568056224639754248),(1178,8301994210404001357972),(1179,18135842874288826065518600),(1180,2398346971950310694920),(1181,628949711471136911867095097536),(1182,76776087826061569222582464),(1183,99517413490836),(1184,1153027620096811165),(1185,1135012669683114037),(1186,1044961021390069893),(1187,3579091735398232530973),(1188,1531274456545533981),(1189,169880721203220),(1190,3394583748519790002196),(1191,1153060609002799309),(1192,1481749154899877958),(1193,292185284811039468245077246020),(1194,89070979195029),(1195,229261395591253),(1196,66497856833785376866992273),(1197,14093884498194169839678),(1198,12618104424505784590406),(1199,131403183644834),(1200,1531277205727518740),(1201,1135036313747824852),(1202,139104932995303),(1203,9335007370533055725720),(1204,7969714102104837128325),(1205,9298113881829370470453),(1206,77380661380308376802107568),(1207,9445818464105129156753),(1208,64078824395736826992042024),(1209,125355868725285),(1210,103365838479514),(1211,2576128491667288936085706539925510),(1212,1148557009375502556),(1213,17047126135),(1214,139651399475272),(1215,12617883811),(1216,3394583744671297863700),(1217,131956697628709),(1218,9445818464106203160752),(1219,1026904281481256984),(1220,15772123309),(1221,15772000413),(1222,4686035991408918568989),(1223,1715904446934056980),(1224,37783433282875301464145940),(1225,140754602926299),(1226,990887036314656916),(1227,130307497607341),(1228,12617883780),(1229,95118293147797),(1230,95118628724877),(1231,140754602959067),(1232,881506399244266231986502672420),(1233,139652204781652),(1234,15680200877151237996552),(1235,103366241132707),(1236,11363577188362316300313),(1237,99516675235989),(1238,1139541012483932224),(1239,10330613552982870097937),(1240,2576128492272046993798200480104454),(1241,2576128492272047016320048250077190),(1242,107598235323386772274618404),(1243,4686022494356213784646),(1244,13134568225872584024105),(1245,1121526065091354788),(1246,1531277205324406809),(1247,2810137),(1248,35666890770368058397761556),(1249,1008892082800304153),(1250,1053962173263806516),(1251,633902075796053851399440351440),(1252,119688341966159519812812806),(1253,115758484605769024851583012),(1254,2109581066722295104023822336204808),(1255,153933305774087),(1256,31435797935126603150729241),(1257,210471871788570615883090886681),(1258,1053962173263904832),(1259,1153060607593193629),(1260,17047683191),(1261,16644038775),(1262,8707854109071897624645),(1263,136904701575369),(1264,1153058409174278345),(1265,1261048030589820948),(1266,136904701649097),(1267,169876224376840),(1268,128657491853352),(1270,1720444884832141391),(1271,14093884496544901898271),(1272,9298194946623871098933),(1273,3791507817615253956627998588333557120564887568),(1274,193520556695584),(1275,1157564759191527550),(1276,139100905971740),(1277,12986944728738533384224),(1278,11806353092076257058845),(1279,10330469437794794242065),(1280,172876403707595627457809703618777637322758),(1281,2150158270771006118239079124484100),(1282,139104127590618),(1283,131957100593356),(1284,141304358969440),(1285,1139543212379906244),(1286,779209057466744925),(1287,1053962173800874068),(1288,11806353092076257116185),(1289,1135035763589218428),(1290,71334740861516989100040349),(1291,980472087565787576298069237766),(1292,227057070694470),(1293,564532698138107373520033136656),(1294,1062976521022021796),(1295,5111736730571417495678577678131253),(1296,193520556802127),(1297,8264956585624875040796),(1298,1008910232527306780),(1299,11806208974137992618001),(1300,554629177676250378731163729936),(1301,72539460291987127899766800),(1302,11806488200064943906857),(1303,106114550341789),(1304,38084668550550232456364038),(1305,2048768509300306193827614299308036),(1306,10920972448372451778596),(1307,9445818463007429754991),(1308,99517413499012),(1309,12148121765),(1310,1482925),(1311,76776087826065418050273472),(1312,103366241132709),(1313,11363487112520337170452),(1314,1540300899468714071),(1315,4686035998007800537148),(1316,12148121757),(1317,12987070831177568067609),(1318,1148554809546907849),(1319,1008912432087433244),(1320,136904567431369),(1321,1139514621654442036),(1322,84627943648315082530856985),(1323,9187564039927376715936),(1324,382843353399721992),(1325,37783433323428041223381052),(1326,74961223046295527231070237),(1327,9335169524311380295853),(1328,14093884496544365551703),(1329,7261736540480787026938862326505542),(1330,129757943210053),(1331,6653214727822437208897297190297608),(1332,2892057),(1333,562996687027806233),(1334,1826968),(1335,154489303261254),(1336,2941249),(1337,1153060608667295901),(1338,1878047778421514265),(1339,15704883371),(1340,11363649242107861958661),(1341,72846488485888830138253452),(1342,28134776337527969931392771485765249752581835636740),(1343,1535760461839351828),(1344,11806488217657465602079),(1345,2089268948069116113408595908100121),(1346,63473212966842433501781209536843579458),(1347,140204713124056),(1348,4353895527688249614406),(1349,1153060609002873020),(1350,1261061223924047892),(1351,4353854987591330504724),(1352,140754200305877),(1353,1391679362986426418),(1354,139652943790241),(1355,35666780080896418228256788),(1356,292187098568775839154082340934),(1357,12654997915952409550918),(1358,1153060607526346940),(1359,886400735498763035597200875593),(1360,71335183677954199131848869),(1361,124825944802264998271008838),(1362,9335106446975541944475),(1363,119309629563033),(1364,982954919263072627079889969158),(1365,2393596711475411674342545016012868),(1366,948297736983371661381382873161),(1367,1535780805556273184),(1368,1540300898059345990),(1369,4237311745687607922914027859188083795563773958),(1370,9335007367783739793561),(1371,564547810707021783908796080181),(1372,7969952819276252684436),(1373,3579091735398232334356),(1374,2398355985746635202568),(1375,1950091627557437476),(1376,139100838797469),(1377,983017480915942727563469815814),(1378,136904768659657),(1379,21103644591356310488466182758950109190),(1380,30528513220557678989090836),(1381,12961311729173830436795617726582358022),(1382,309517654655852331994207133737),(1383,3726625148993387438105),(1384,8377618127575923848265120891322372),(1385,139648178249752),(1386,4612100396326377136153),(1387,140754200436965),(1388,3434420939639543337634424304236807586849013764),(1389,1153058409979486409),(1390,4649875535349871093515808937756015044008812550),(1391,8052879221495280078494403244793862),(1392,2398315440155648008200),(1393,292185285143143915815728390164),(1394,35666890770370808653676614),(1395,309520676712106431784424095804),(1396,1148554808472903833),(1397,2393581855287913794138100921344070),(1398,1121528813736173784),(1399,11806353092076122742801),(1400,136904701681880),(1401,103366241132692),(1402,309515538777341534515623272489),(1403,197368511897668),(1404,8032775075259351722838073734086716),(1405,1711436585059000380),(1406,1711436584387829820),(1407,38388006895683748613062685),(1408,140204444623080),(1409,8117540287062857719961),(1410,170158797617887948390144828080598986915846),(1411,210558624407560),(1412,314473645795045035219729195016),(1413,12148047933),(1414,1860051523598999622),(1415,12618104427804520800329),(1416,172881887523589297107181947861687311925254),(1417,1878069770600488980),(1418,9335169511115227242620),(1419,11806353092076122800153),(1420,905319193217540233),(1421,38387453524891685003911241),(1422,16980574421),(1423,1085494519158710445),(1424,107598382910851808959569961),(1425,141303955062848),(1426,982954919004746136508650536964),(1427,881506399096678750456002289700),(1428,11363464594523139842067),(1429,140204713058535),(1430,108203214755541699262816303),(1431,1616862091523317830),(1432,13221798050),(1433,9372067517708566831302),(1434,3579091739247865626692),(1435,14020097521897922068509),(1436,1135012663307706397),(1437,9150670545178860953748),(1438,954846687443263509),(1439,16980508861),(1440,10330505473189352775685),(1441,84628386370172851560062996),(1442,15436447863),(1443,1157562008465842272),(1444,11611119748),(1445,6678460013749411258453),(1446,141303955857534),(1447,115457101795695840645857311),(1448,188031454593111),(1449,140754603090095),(1450,140204713124072),(1451,66497856833788126115897497),(1452,9482747973347549380672),(1453,9482747966750479515712),(1454,1139541012484030637),(1455,141303956119616),(1456,141303955308608),(1457,141303955292224),(1458,1157562004975632508),(1459,1157562007659970644),(1460,8117414164280642871449),(1461,1157562009539035260),(1462,1157562008465277024),(1463,16980025498),(1464,4612235504315198054420),(1465,4612235504315198054425),(1466,12147990676),(1467,14093884496543895527471),(1468,38388006895683748948836381),(1469,16040943770),(1470,12147007509),(1471,1392792),(1472,35666890770368059740266525),(1473,123153289109600),(1474,8412530538214551486492),(1475,107900983327660189825122374),(1476,309520676712115436783514689565),(1477,531481387657257033),(1478,12618144968447705669702),(1479,2150185509078721673959301611405318),(1480,8032775075259351700320075597234236),(1481,12986944728737324965905),(1482,12986944727637813633041),(1483,1540248),(1484,16980123800),(1485,1062977070777966805),(1486,140754468479136),(1487,117108861280405),(1488,1860051524202979401),(1489,13134568225872584187940),(1490,4612122914324849532953),(1491,1327109),(1492,1144042962843959422),(1493,3800421132486070968340),(1494,107598235323386771469148165),(1495,1153060608599883949),(1496,1144051210188005502),(1497,3800484190580992712740),(1498,1139547611097170093),(1499,1884348),(1500,66497856833788126115897492),(1501,136355147104460),(1502,4612235510914549817373),(1503,227056064061510),(1504,3579051189256885518365),(1505,132506923622573),(1506,8117553784115227164812),(1507,9298244510966569345148),(1508,11611119770),(1509,99517413499042),(1510,1351812),(1511,9298244510967307911292),(1512,119988322805682997972582406),(1513,136904298897601),(1514,136905372639433),(1515,12147990681),(1516,1892484),(1517,1261048030589878297),(1518,4237314471934450431324449309025285611068719110),(1519,2576175540340474259265989263196185),(1520,14020088501504527933500),(1521,11419197076557505870962197447618467185180402565124),(1522,1153060609002922172),(1523,15906726076),(1524,14698381469),(1525,1153058409375604889),(1526,14093884496544902397999),(1527,1153060607928795293),(1528,1950115816007827464),(1529,1531274456545304595),(1530,1531274456545533977),(1531,99516675203221),(1532,4686035998008270135325),(1533,3568538480744022923295058299559571949009215494),(1534,15385147558008749203476),(1535,99135754568056224639950865),(1536,4686035998007800373277),(1537,141303888199776),(1538,228700566265864),(1539,12148121764),(1540,140754468577468),(1541,1148557009912176828),(1542,136903761911961),(1543,19647258416743740181028889),(1544,11611119768),(1545,1080989268317118505),(1546,131956832239721),(1547,7969714099905478402181),(1548,2535571103425247021396045840613442),(1549,14093884498192760496190),(1550,11611168925),(1551,9187451440589568508040),(1552,68010268680586249578479773),(1553,71334482607099957166186636),(1554,1116976276176281621),(1555,15532644956004581916708),(1556,119309159571517),(1557,8707908163813372534997),(1558,38388006895679902000357429),(1559,126457259827301),(1560,72543814273084859612110913),(1561,99516339658813),(1562,136904768659655),(1563,1153058409375604949),(1564,1139547610023428253),(1565,139100905963572),(1566,169876694179848),(1567,7969714102104837202053),(1568,140204444623077),(1569,126456723071040),(1570,117110136389781),(1571,9445818443213266976840),(1572,314474552637028745773415145501),(1573,22952198151),(1574,227057674756163),(1575,7969700589106596290693),(1576,980486897386778786308777385990),(1577,1531277205324603421),(1578,1134976933408022623),(1579,972894631259029661),(1581,139100368945305),(1582,139102785020057),(1583,38388007008275390376976413),(1585,1139543212245459108),(1586,1540295950055694343),(1587,8486403079599613861916),(1588,6937153597318989496820900024737820),(1589,119860459053213),(1590,56825380293652825009979532),(1591,990887036516016281),(1592,1540300899468714051),(1593,103372455636853696836198497),(1594,34897276695313964078122867085643113807329399865350),(1596,16980426909),(1597,228706338193495),(1599,119307279974484),(1600,9335174000969952493596),(1602,16980426838),(1603,140754468872365)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready0 : fits4 (runProg 6 (evenMask 217) (s2481618,get4 s2481618 0) prog0).1 delta0 = true := by rfl
set_option maxRecDepth 65536 in
private def bank0 : Store4 := carry4 6 s2481618 delta0
set_option maxRecDepth 65536 in
private def prog1 : Prog := (q (q (q (q (q (q (q (q (q (w 0x4b41c986131719 0x1f943c286e5053a 0xf3c5eb8c29148e 0x10ae1b48c5d0856) (w 0x1ee45eb8b890dad 0x1ecc1e7829d045a 0x10ac63f8aa70eee 0xa5c1af836906c2)) (q (w 0x214423435f819e 0x1b1c37c83cf1576 0x10ae1af80cf00c2 0x17c410e8bd70d8d) (w 0x33c19c842b0e0a 0x2de4363442b86be 0x85c116822b0e0a 0x2ac37c8207079e))) (q (q (w 0xd7c067842b0dee 0x8745eb86da86bf 0x17c61af87d08857 0x9dc427c88b0829) (w 0x2864333488b880a 0x1f3414e84fd11d3 0x27ac1cd8a2493d7 0xda43bd83610f5e)) (q (w 0x2a9c10b82970f7a 0x1f4c27680cf0be2 0x31d2185c35f0616 0xe4452383ef01ca) (w 0x1d4456b8b6309da 0x1ffc313867b1536 0xd3c308860f106a 0x1d2c1e78755053a)))) (q (q (q (w 0xda41b0874d0e8a 0x1a2c3a787530eae 0xa5c05f830b0e8e 0x1f7a185c7f101cb) (w 0x8240b4888b02fa 0x32c38387e7087a 0x1eec62e87f30722 0xc2c1b483610f0e)) (q (w 0xa5c06780e50faa 0x33e09c85ea8197 0x2982072c29d106d 0x92443484f3092a) (w 0x2a041c48b9305c6 0x183c2ec862704b6 0xd5409683cf0c32 0xa7441b83cf053a))) (q (q (w 0x256c6394297879e 0x1fba185c8450c1e 0xd560308c33148e 0xd7e39b8ab70f61) (w 0x1b821b5c3cf06d5 0x27ea1c4c3cf128e 0x77c2b044f3879a 0x17c601b80048bd7)) (q (w 0xfc241bc44f1109 0xbac140488580e2 0x13ec1ca8c188503 0x1fa2445c4ed0ca6) (w 0x27ae37187b71676 0x27ee390823112fd 0x80c0fe81df1595 0x22f460e85f0956f))))) (q (q (q (q (w 0x22f46278b489597 0x32c37187211677 0x1f141e78a5c96f3 0x2de60fb8b791713) (w 0x2de65bc88470e79 0x2e363f78c2d0f89 0x1d0c3db4b938f6e 0x1d0e5bc8b930e7a)) (q (w 0x1c82522ca450e65 0x2845bcc005183a 0x29761e78a5d0dc6 0x18455dcabb0dc5) (w 0x1f143db83cf14ba 0x2aea030c743010a 0x1f1439e83cf0146 0x21403087b71726))) (q (q (w 0x28e58e80618e86 0x1c823a1c33913d5 0x3843a18145117a 0x5a441b88c68e87) (w 0x17642e38bfb0fd2 0xa5c59b87830ce6 0x86c3a186e3025a 0x1a743b687a10e7a)) (q (w 0x18a3a1c7c50e06 0x1b8c096839709da 0x1d0c1038bd7042e 0x1843e280a30fde) (w 0x28b45408ab680c7 0x19cc2e885c704be 0x1fbc1cb8b3717fa 0x14096821913f6)))) (q (q (q (w 0x1a74381873d0dc6 0x29405487a10eda 0x18403180850156 0xe5c5fe40618eae) (w 0x96c628825e80c7 0x2ca2051ca2d023a 0x28c08ec31103ea 0x8a410343118432)) (q (w 0x18603087d08e87 0xc424f5c0db18d9 0x176434c87690f32 0x1d8418849fb8b8e) (w 0x171c2ec87890d22 0x1a4c3b1831094bb 0x19cc59b4ab78f1a 0x8643dc8a5d1577))) (q (q (w 0x1f944fd8aba94bb 0x8cc55a872093f7 0x1edc5c68b890dc6 0x21e44ac4ab58e7a) (w 0xb1c11788bd1312 0x1c840528c1d000a 0x171c18848798196 0x2aee33983118bb2)) (q (w 0x1fba594c219166e 0x21e43718b29163a 0x1db43d0873d156a 0xcda43cc7030d3a) (w 0x59410983818702 0x84e62d822d040a 0x1b8a1aac3550f89 0xf3c3db83551702)))))) (q (q (q (q (q (w 0x6ac47843558f8a 0x1400e834d078a 0x2f5c1148191031e 0x2ac103822d0412) (w 0x32c3f1887906aa 0xf3c3a6406180c2 0xd561dc882c8357 0xb7a030c0610ead)) (q (w 0x289457943c5866a 0x1843e8482d8e32 0x176455b86d880c3 0xe245b348798b8e) (w 0x14f427b8c850713 0x139c29e8c790e76 0x1b643068908956b 0xe243d6877910f2))) (q (q (w 0x14f427b88d906be 0x13a42258af109ce 0x2ad4273853d0e76 0x25c21afc0cb00c2) (w 0xd7e1af86eb11b2 0x1e141c4c1731765 0x20450f8c2d0fba 0x68425d81c48103)) (q (w 0x79403284e70092 0x255405d8959000a 0x1b5a484cc1d045e 0x1c541c1890914ba) (w 0xa7424a84970246 0x1ddc3dc896b1636 0x1d843d987890f5a 0x113421b80810d22)))) (q (q (q (w 0x1cac18787328103 0x113404087390e6e 0x24262a884e68103 0x32c030835f0102) (w 0x1f7461687be8103 0xd7c49d808092b3 0x18427480cb00c2 0x2061af88750196)) (q (w 0xa8c616821b0e91 0x10fc1c28c7a8e93 0x1a7c3e38785079e 0x25643a487a50ede) (w 0x216c1b5474995e2 0xe441e78aad0676 0x1cac39f873304ee 0x277c57887490e6e))) (q (q (w 0x32c030808106be 0x1ed422384e886d7 0x32c030808106d6 0xb7a040c35f10ea) (w 0x143419a82f917ce 0x37a0dbc3bd036e 0x37e10780bb066a 0x37a0dbc233036d)) (q (w 0x6dc38f80df8462 0x204065880d0a7a 0x1c4c032435f80c2 0x7140e381a10026) (w 0x8bc00280490176 0x1b6438b80a5183a 0x1e3434987631652 0x283438d436b8f8e))))) (q (q (q (q (w 0xa7424a84970246 0x1d9c3be821b1636 0x1f743eb87950d2e 0x17c445e4713814a) (w 0x1c74180870e8be3 0x17c44104749879e 0x1d242f8cc1d117a 0x1c4e42f84370e26)) (q (w 0x1a5c3b38b290db9 0x26e23a4c7dd0f2a 0x189c33d8a8100d2 0x20d42ec85b10c6e) (w 0xd3c30c86110c1e 0x125c0918387072a 0x1b446338b1b092a 0x1b7c34186d30d9e))) (q (q (w 0x2ca2034c3cf0dca 0x1e1434687730eba 0x1d2403489fb0602 0xdac1e787131286) (w 0x1b2a034c85f086e 0xf3c3848bbd0be2 0x1a439f873309da 0x15f45d6863080d3)) (q (w 0x17cc1a786110c6e 0x125c0918387072a 0x101458d829d092a 0x1bf437884ed079e) (w 0x1c1420486f90dfe 0x1bcc37786850dd6 0x12fc25e84bb00d2 0x1544223844d17aa)))) (q (q (q (w 0x203442f843706be 0x1a603080cb0102 0x32c27b8b6309cd 0x2752040c06900c2) (w 0x1c2c1d383b91312 0x189c33d8c7486bf 0x2ce41a8860f106a 0x2fc3a683cf148e)) (q (w 0x13b4393868b0e8e 0x2043ac874b0722 0x29459d436b80d2 0x2114126895a8977) (w 0x2bfc333812b023e 0x12ec3668943166e 0xf3c393868b0e8e 0x1d143a68b1b092e))) (q (q (w 0x1d4c21b875917aa 0x1544385885f088e 0x1a4040836b101a 0x84a034c0610196) (w 0x47e03480819092 0x1eb43df8c490db1 0x31a2095c7c70ef2 0x1b743688c671536)) (q (w 0x2414315436b8dbe 0x1f743c2839310a6 0xdac5fc87b90fca 0xdae5eb812b079e) (w 0x13b45a581691765 0x1d4c3a887450e9a 0x139c1b58b630e96 0x1f74180878486d7))))))) (q (q (q (q (q (q (w 0x1b2225ec3cf0fca 0x2f5c25e84ed177a 0x8a43858717079e 0x114c1b580ab040e) (w 0x47c51f8551089a 0x32c03484e909ce 0x236436d406980c2 0x47a1b5c219023f)) (q (w 0x1ebc1b58ac90136 0x47e3bd86fb0e6a 0xdae26a84d3100d 0x47c0db80df0e31) (w 0x32c4618af10f96 0x37e034874f00c2 0x13a406f844b1185 0x20403480610196))) (q (q (w 0x37e25d87ae8103 0x1b6c188864b1119 0x5cc5d9871901be 0x13a42a8844d0f96) (w 0x1e4403080cb09ce 0x1cd43a786950eca 0x1ef403486fb0102 0x24f403487cd0ef6)) (q (w 0x28fc04080610196 0x37e04080610196 0x47e5d98b7d16e1 0x1ebc0dbc0ab0e85) (w 0x10ac15d86db023e 0x11343e587bd0e32 0x24f448487cd0ef6 0x13b406f84e9147e)))) (q (q (q (w 0x1a43a780810fa6 0x1cfa030c0cb00c2 0x1792034c6cb17f2 0x10e413b82b31432) (w 0x2d243924081853a 0x1c9208fc03b01bf 0x1843f842bb917a 0x1f7c5d884e88857)) (q (w 0xa741a98a9b097b 0x37e05080de897f 0x34a15dc1450575 0x28c206fc2bb01be) (w 0x96c42981df03ba 0x221c2e8862904be 0xe4c04d8219025a 0x32c06f82bb8dce))) (q (q (w 0x1d6c3ea87a90d42 0x1843dd87410e0e 0x213a2becbd701bf 0x307c3ef8271080a) (w 0x1f2425f878708a2 0x824069816902b2 0x139c27487e7109a 0x1b9c1c9842b0196)) (q (w 0x1f9a0acc0610faa 0x32c21587c9097e 0x224c39245b180c2 0x142d88787127a) (w 0x37c2be8159014e 0x1843dd80cb0856 0x56622387ec81bf 0x10ac06f857d89d2))))) (q (q (q (q (w 0x12f206fc0cb00c2 0x47c3f387870102 0x184065842b004a 0x1a843a087c90576) (w 0x1f543ad87bb0f52 0x20606f80610e0e 0x1f243f384bf0f0d 0x37e03080cb0856)) (q (w 0x20406f82131279 0x32c2be80cb0856 0x1c92040c0610856 0x20406580610976) (w 0x37e474808a8197 0x5cc06f8bbf0b79 0x113429e87df0fe6 0x1e1c3e4829d0fda))) (q (q (w 0x20343d487710d42 0x1b9c3f3808110be 0x2f543f640df80c2 0x1c1c06580df023f) (w 0x1843a0842b0102 0x204215885f02b2 0x8a439240cb80c2 0x18406580ab040e)) (q (w 0x9dc38740618102 0x1b444240818e36 0x32e243855480db 0x105206fc41b0a0d) (w 0x37407e415982d2 0x84e21e878281fb 0xdcc51942bb8fc6 0x2054329441b85de)))) (q (q (q (w 0x4a412e442b843a 0xe9c2e6425d83be 0x1ae03583f2890f 0x2a2a25dcc1d1795) (w 0xeac0ff44bd8a7a 0x14f428484bf8a0e 0x914529457d8e3e 0x1c245da873a8b63)) (q (w 0x11bc50745cd8b62 0x142460485070756 0x8140538a388be3 0x14f44334713840e) (w 0x141c1d589ac8e93 0x20861d381be900f 0x2136096821d04b5 0xb7a427c451116d))) (q (q (w 0x1410682c7034e 0xb1e60e822f066a 0x288c105cbcb0415 0x90c44f820a90a7) (w 0x3f611980fc90b7 0x29e243ac08d0681 0x2344a64885813a 0x9fc4528884913f)) (q (w 0xb9c020409d813a 0x36407480eb0132 0x15fc2bc85970ae2 0x712038c3f300e2) (w 0x2db45f24099834e 0x225a06cc4f70f9e 0x8cc28480d91812 0x97c08e85ea81b3)))))) (q (q (q (q (q (w 0x21d2173c5d90b8e 0x1e9a2b8c08d14fe 0x183419f457f8ad6 0x15fe3db80970afe) (w 0x165e4e484590a2d 0x9ac3b0851d0d59 0x13d41e685188bd7 0x1b042bf87d089eb)) (q (w 0x231c381451980c2 0x1e9e0fa889e8aff 0x221c43ac58d1215 0x8cc4838720910b) (w 0x14641c183930dc6 0x1fba28cc7b70fa2 0x1843e886c1174a 0x143228cc7b70a32))) (q (q (w 0x232c35b450d8916 0x2624552889f8d46 0x227a452c20f0d4e 0x227e03088a50466) (w 0x22962e9858f1215 0x96a2dbc5b703c1 0x22960998097114a 0x15f245bc37b0785)) (q (w 0x3204364457d9582 0xe4c32785089187 0x25c2be88850706 0x1b222bec519113e) (w 0x21d404b88870726 0x25c2be82310466 0x2db406c457d913e 0x302445b40d989ee)))) (q (q (q (w 0x13dc5b680d90a12 0x282a06cc57d0a32 0x1c62156c8df055a 0x3662be80d90462) (w 0x17c22bec2310e29 0x2ed438a45f18466 0x146406c87b50afa 0x1b0c61686b68afb)) (q (w 0x2702327c0610d72 0x2e9404b87c7079e 0x22162c2859090eb 0x21d62be88750c9d) (w 0x2ff40fe838b1405 0x9c064489f8fee 0x11641c585da916f 0x194c090857b05de))) (q (q (w 0x96c5168a270a4a 0x21142e9866d0a2e 0x86c27685bd0ff2 0x22f40f685e28af7) (w 0x10ae1cd842a8bc7 0x1f2a465c6db1386 0x23ac0b48173103a 0x1d943c8857b0e32)) (q (w 0x227a46cc21b0d2a 0xe6424a82d102ea 0x2ff428b85250716 0x173c2e88845101e) (w 0x1bea44fc21b09da 0xd0246cc7cf11b2 0x1f2c226890594ca 0x92c04b8a2915f6))))) (q (q (q (q (w 0x11942e288170492 0x194c1c5852505de 0x241e10d87f90cda 0x174c4838a270df5) (w 0x241e10d88eb0ff2 0x5cc3e5881d0e31 0x2fa416f490982d2 0x24f65fe858c9277)) (q (w 0x236448389090df5 0x193c43a87d30f9e 0xb42327c57d0a32 0x21c43e487582e6) (w 0x5d443ec61b0c62 0x21d42f982d102de 0x116417785f315be 0x203c28b85250ca6))) (q (q (w 0x17441e688450fee 0x1a445088bdf0b9e 0x21d627687890ec2 0x10c28a83eb00e5) (w 0x194c57c839508b2 0x17544088845101e 0x77c01685cf0ba2 0x15d44e48093144e)) (q (w 0x13b40998adf0406 0x30c0498ad08087 0x149444589c908b6 0x23dc2e9866d15de) (w 0x10c2de85c50ff2 0x1d843488a5d0bda 0x1ee427681330f12 0x25ac3dc88750dee)))) (q (q (q (w 0x1c52039c6b50f5e 0x1ee42f687b1103a 0x1ed403986f702d2 0x1ebc4b587b910ea) (w 0x14642be864f0d6a 0x22b43a6407380c2 0x1d545da870a88b7 0x1cc3ab4519842e)) (q (w 0x1d4445789268aeb 0x1bb43aa816902e6 0x252c475457d8aea 0x2d8c40388a88bab) (w 0x13dc03982330aea 0x1d5c28c85d48aeb 0x1b3228cc0970726 0x1d2c35585190aea))) (q (q (w 0x15f403980610e9e 0x13b422d451980e6 0x25c1c888870cf2 0x15d6530874c88b7) (w 0x26bc34587470499 0x1aac04b88870b1a 0x73e0e785748afb 0x15d61e98107007d)) (q (w 0x221c33c81cf0af9 0xb120e7c6ab012e 0xb162b189b10c02 0x13b422d8575039d) (w 0x1d641c888870c52 0x18435580970e9e 0x4c4035882e839f 0x25c1c888870c52)))))))) (q (q (q (q (q (q (q (w 0x14640e786ec80d7 0x211a039c0730e96 0x1aa4073c22d01ce 0x1cca098c06100e6) (w 0x1845cb41cf879e 0x2c176857288b7 0xcf412d8a2d144e 0x16643ff85d301da)) (q (w 0x2e048858d0b1e 0x1b2c04882d30e65 0x1cc39a845b0466 0x75c25740ed8262) (w 0xb4e40f87208263 0x26aa176c0910185 0x1b1c374833d983a 0x8b443680ec88b7))) (q (q (w 0x224c42940ed81da 0x14664df80c4895f 0x15d627284530f9d 0x1da2beca470d6d) (w 0x29120e7c73f039e 0x1aa40e786270c1e 0xcf435341cf80c2 0x166610e86a31076)) (q (w 0x2b611580ad040d 0x18436185990af9 0x15f603980ed039e 0x242a04ac095116d) (w 0x203c329883b010a 0xe4431986290ad6 0xf3c51e87168b33 0x3b40e7859900ee)))) (q (q (q (w 0x143c128833900e6 0x143c12883390afa 0x87422d883a8afb 0x175611488308b33) (w 0x29a40998c5507dd 0x1b9404883931216 0x15f403086c3015a 0xce403980ed039e)) (q (w 0x1b92076c50f04a2 0xcf437140ad815a 0x26ac37141cf8e42 0x17b631789f48afb) (w 0x1c62300c55109c9 0x1cd4436864f8452 0xce403980ed0d17 0x1f4a376c50f04a2))) (q (q (w 0x90612182411196 0x1ba23acca3b0e41 0x39c36148079476 0x115400e8c1e905f) (w 0xfdc41481910312 0x29c0c2801301a6 0x13a40b18547000a 0x8321fbc36711fa)) (q (w 0x2eda418cbf702ca 0x21d60028853831e 0x1aea457c43915c5 0x1abc35b88b79716) (w 0x232e2a3892d15ae 0x1afa46cc5471169 0x211a483c6ed1196 0x20fe0c78857107e))))) (q (q (q (q (w 0x211e48386bd0d86 0x20aa483c38b09f9 0xe8c46a482b843a 0x8b4484c5090a0e) (w 0x9f419d490b8a86 0xe6c303882a924f 0x1f6437082770c0f 0x253629f88fc9297)) (q (w 0x11524acc36715e1 0x25c627484e70a8e 0x181a4d6c92d0e75 0x232c35e49af89da) (w 0x62400980d29197 0x4e0c8818f1052 0x1c7a0c4c5d50d91 0x2f3410249b18452))) (q (q (w 0x26c635f80a71362 0x26c41048a3b0e3d 0xc44339882a9363 0xec4b449c189da) (w 0x1b844cd86be92d3 0x1e0401d8b489337 0x266c06987c31766 0x2704370871f0292)) (q (w 0x1cec3ec898306ce 0x1afc34d879d0ed6 0x1fac3f089b10dda 0x266c38f49df8e02) (w 0x1a6c3b5879d1382 0x11641e489b69337 0xe2c18982d107f6 0x13f415a83830732)))) (q (q (q (w 0x1854407858111a2 0x1f0c14e83530c22 0x1e044cd80d3004a 0x1b8421b84510292) (w 0xd9c4e0821b09d2 0x1a6c3ce876b0e76 0x10344d886ed0d7e 0x104a1fdc4ed13be)) (q (w 0xed4081499b8142 0x34c565871c93bf 0x270436f81491336 0x1e643b4873906ce) (w 0x1bb41fd86bd0d32 0xfee38087eb1362 0x8ac60e8b85040d 0x212a4cdc6dd0e36))) (q (q (w 0x175436489b18456 0x15a406349fb9336 0x8a4337456984aa 0x26c4370466f9492) (w 0xce4337871e9407 0x494215466f817e 0x13f41c58a2a8857 0x11a4124824b144e)) (q (w 0x15ec2e9866d08ce 0x260c10187f911e6 0x1e7434d8c150fb2 0x86c04b84ed0ed6) (w 0x18c42cb4a0d8e76 0x149413c8a2705a2 0x203c53a85d303fa 0x16342c788450fee)))))) (q (q (q (q (q (w 0x25c27680c50b16 0xcc3ce869b0ed6 0x86c56a838b0732 0x28342068a510f02) (w 0x1bb43f5866f0e76 0x164c06143fb87f6 0xfee1fd87008b27 0x8122cbc2290e25)) (q (w 0x2804475466f900e 0x1c4e2e38a271352 0x13f45fe86730ba2 0x280604b821b09da) (w 0x1fdc2c789ff15b1 0x17442e9817102d6 0x25c10d825f1136 0x312506c24b0492))) (q (q (w 0x23dc26c8631004e 0x13b410185c50b8e 0x2b62013c0970436 0x5c40b586311526) (w 0x2b1c205802709b3 0x13b4506812f1392 0xe6412582490436 0xa0a013ca010716)) (q (w 0x23dc40b8341012a 0x25c10189d30b8a 0x2b1c2ef840b09b2 0x9c0ef82571392) (w 0x92c50083990716 0x9e10d84ed0492 0x96c5168a2714f9 0x7cc0b8889f04af)))) (q (q (q (w 0x9c2bd89a911d6 0x136600786308507 0x4bc513802d0cd5 0x16262c489a8805b) (w 0x4a44fcbe91425 0x30745dc49d38452 0x286652486dc941b 0x201c374845b127d)) (q (w 0x201e2cb871e88b7 0x2ec0328c3f0009 0x283249fc191031e 0x52449f4a0d845e) (w 0x201c39d89c10dc2 0x1c0437686bf06ce 0x24fe3b5879d0d36 0x4941cd800b14a9))) (q (q (w 0x1c7c52486e10017 0x1e7434d89e50f02 0x292437049e58dda 0x27964f2821d0e3e) (w 0x174c3368a271565 0x1f644c188eb0ff2 0x1dac3ce869b0e02 0x1c4a50fc73b0436)) (q (w 0x119448247138bb2 0x2416306867311a2 0xe2c50f84430e26 0x9241258a010732) (w 0x1dac3ce869b0e02 0x288e39d80970436 0x149433985d904ad 0x260c0b889bb08ca))))) (q (q (q (q (w 0x26a447581f302d2 0x1cec10d8a230af6 0x1e743b5893f13ca 0x95e1fd87010d36) (w 0x285a1fbca3d07ed 0x95c3f543fb8242 0x151c47e88ca84af 0x1bb446c82570dda)) (q (w 0x151c27248cb84ae 0x2796226893f8dda 0x49404885931055 0x1b446338a888b27) (w 0x1b7436c882b8dbe 0x13b42c98bb70456 0x17942898aa28b27 0xa7409a82b3161e))) (q (q (w 0x1cdc13b843b080a 0x1ce439580330e66 0x292436c45138b26 0x20ac36e45938e2e) (w 0x81c0428a589057 0x285e01982770456 0x20ac50b8a490e1d 0x164e215899b0b26)) (q (w 0x1ccc14e813506a5 0x144c2c9872b0e72 0x119446841359196 0xd4e2f7867314ce) (w 0x1c5a289c54715ad 0x279409a4593903e 0xa9c00a413584ae 0x2fc3768257026a)))) (q (q (q (w 0x111c49f41359196 0x23f209ac257026a 0x181c22d481f8a8e 0x139422686fd04ee) (w 0x1bb437884ed0a8e 0xd8c152801488b7 0x1bac40f845b054b 0x4d612b86ed026a)) (q (w 0x2fa44e3832305bd 0x1a9c117847d1312 0x113437685470a1e 0x270435186bd116e) (w 0x22d435886810d5a 0x1bb42a388fd0d6e 0xc2418389b688b7 0x23f4357482b860a))) (q (q (w 0x116e376854708b6 0x135c33686390829 0x22de27685c109fa 0x116e09a845b04ad) (w 0x86c3eb86970505 0x15ac1a948cb812e 0xa0c0198693139e 0x113456780970436)) (q (w 0x147431e88d08507 0x1134389860d0ce6 0x20721a9c21b0d32 0x23ac38e893f82d2) (w 0xa0c34c83530af6 0xa0e10d8acf1196 0x24aa1a9c82b0f19 0x232e0198769087a))))))) (q (q (q (q (q (q (w 0x232c27683530505 0x16241fd428383ee 0x171c389825b145a 0x27fc4f948cb8bb2) (w 0x205c124824b08ce 0x17142bd88f311ee 0x25c0b98c2f11d6 0x86c56a838b0732)) (q (w 0x23ac49f870e938f 0x1dcc3be80270af6 0x271c3ae821b0d1a 0x1dcc3ae868d0efe) (w 0x279c47540278506 0x2852141c033012e 0x262c5f482df0646 0x11941418973045e))) (q (q (w 0x19cc28e88d104e2 0x2b541c187130c1a 0x86c4c686dd0d2e 0xf642b04283959e) (w 0x17644ad8a27145a 0xf663338673108a 0x7742ec83fb04b5 0x116428b86750cfe)) (q (w 0x16242f983d911a2 0x1944141857b1352 0x13b437683390d2e 0x2b541c58399159e) (w 0x1bb42a388630436 0x46c1ff4283804e 0xa6c47f82b10792 0x180c2c685e70ec6)))) (q (q (q (w 0x9b413585eb14ea 0x25c05f85470672 0xd4c1418033088e 0x13b43768ad50706) (w 0x2c12141c0270436 0x28045138afb0732 0x174c33682490496 0x5cc47587f90af6)) (q (w 0x232c48243ff8436 0x1d7434683ff0efa 0x9c22382830ee6 0x86c12b845b012e) (w 0x1bb412b892d026a 0x1bb440f86a4804f 0x186a141c02704ae 0x2bec0f981f502ea))) (q (q (w 0x19b44d488eb11a2 0x86c30688c10b8e 0x1a1437e82770a3a 0x2b541c586f30dde) (w 0x23a222dc21b0de2 0xb5c178451d853a 0x107c20e801d0532 0xce428e88d108ca)) (q (w 0x113410d86f10a1e 0x1bb422d86f90a8e 0x209c475451d8dfe 0x37407d4589889a) (w 0x10844f4801b002e 0x1fd40b4847b0cee 0x128c24d88eb0b12 0x147448284350b8e))))) (q (q (q (q (w 0xce422d844d0546 0x263436380970dda 0x24b410d8ad50706 0x95c09a80270506) (w 0x207c12b40178dda 0x244c056401b8dda 0x1b0c39f854709ca 0x1bb412b80170036)) (q (w 0x17142c38a66804f 0x1e144f283f4826b 0x6c36187050672 0x24b40138257002e) (w 0x1aa200bc6ed04ae 0x14fc27b88fd108e 0x22a200dc6ed002e 0x8b406f4027876e))) (q (q (w 0x9c35140df90ae 0x11dc1d186d484af 0x85c10c87aa8507 0x91c285445b8a7e) (w 0x23f435f451d876e 0x162637680170a7e 0x302423783a305bd 0x8b42f5c5070a12)) (q (w 0x80c59e82568ceb 0xa6a12bc45b0a7e 0xcec04e86b70836 0x101435e84470ae2) (w 0x200c590841509ae 0x16f42e285c3102e 0x10fc13b88cd04ae 0x116c19c86bb130e)))) (q (q (q (w 0x1ab434086ed002e 0x63c0c342578d62 0xc8c17884cb037a 0x107400e829905ae) (w 0x12f42268479083e 0x95c35741878a7e 0x162400d81f7030e 0xce428786ed002e)) (q (w 0x1bb400b853f11fa 0x139441f84548037 0x142a0dec73b0a7e 0x141a12bc3b30916) (w 0x1bb2141c5090506 0x19d20dec017037a 0x24448842998a7e 0x1cdc13b80270d96))) (q (q (w 0x1bb400b853f0532 0xa6433a872a8533 0x1bb400b853f037a 0x37c27241bd8036) (w 0x61c39d40df8a7e 0x143c19c81bd01be 0xe3a06fc6ed002e 0x32c38f41bd8672)) (q (w 0x2b820dec53f037a 0x17ac36e823112e6 0xcc0de8187004e 0x14fc2878339159e) (w 0x5c06f801b03ee 0x8c4387401b8dda 0x1e0429f84f7188e 0x6e00d86ed002e)))))) (q (q (q (q (q (w 0x123a06fc22d1875 0x30241d18b5d17ce 0x14fc06f85090a0e 0x14fc47e86ba830f) (w 0x155423289b8837b 0x170c401871f0fc2 0x1b840b9809b0406 0x9c0c3845b037a)) (q (w 0x6c1b1891f0a7e 0x24b400b86ed0a7e 0x6c4f086ed0036 0x9e00b86ed0a7e) (w 0x9c05f82a5030d 0x61e00b86ed0036 0x26e423285550e3d 0x260c47585c31006))) (q (q (w 0x2fc15287d90fc2 0x14fc00d8363123e 0x61c22d802703ee 0x6c4f086ed002e) (w 0x6e37680170a7e 0x11dc28483a313d1 0x1ba4118855504ae 0x6c37680170a7e)) (q (w 0x18d40ac8208802f 0x10144578ba1010a 0x265c20f401b84ee 0x1c840e78180804f) (w 0x1c7a0c3c73d02b3 0x8740c341bd9492 0x2eec02489de8533 0x6840d380050fea)))) (q (q (q (w 0xa6e60e8be9041a 0x812176c12505d9 0x97a178c2071062 0x354107445b8252) (w 0x12f60fa81fc891f 0xe0c1a1408d811a 0x17ae2a58bea8b13 0x2f1a33bc479179d)) (q (w 0x103417046d58902 0x1eae26f888c85c3 0xefa418c4df161d 0x1e6c2f843bf848e) (w 0x12be12184ae8be3 0x24222b8c1f50ae1 0x864607483f8a86 0x215e26f8300908f))) (q (q (w 0x392268c21f09a1 0x9bc20d40e589be 0x106e1c38ae684df 0xe1214dc22f0535) (w 0x16c0da4385887e 0xb9e10c82e6836b 0x222a14fc0d1053d 0x2884162488b8436)) (q (w 0x48e26e8122858b 0x9ba038c1cb00e1 0xe6c4a4426f860e 0x6d616a81b4915f) (w 0x232e11982310d91 0x1542468cb190579 0x1c82474c86312b2 0xe045b748fd9312))))) (q (q (q (q (w 0x25ec00b49058672 0x8a43ac82049213 0x5c39e80170e42 0xed41d28bba8eb3) (w 0x12cc532491196ae 0x19b446084350676 0x296c1c883770f7e 0x25f410b87bd0f8e)) (q (w 0x2b4c4868c0d154e 0x111c46c84e909ca 0x133428787c30b66 0x143c4bd875909ba) (w 0x25942d943778eb2 0x137428783770f86 0x143c3ac89d90eb2 0x8a411586c886ef))) (q (q (w 0x8e011842c8eb3 0x61605381850411 0xfba489c5471521 0x1adc14e83cf0aca) (w 0x1ae4096839709b6 0x1afc5ea86af1226 0x8ae11589208acb 0x1b042b289498d46)) (q (w 0x15960fb83770d6a 0x15924acc5d50e29 0x6dc3904807900e 0x105431d84fc92fb) (w 0x1eda4c6c43b080a 0x184403881f12fa 0x143c12884db0aca 0x2f622b2c1f706ee)))) (q (q (q (w 0x2ef44a448078166 0x1ae435b83cf09da 0x1b0435e86bf11b2 0x15940fb83770d6a) (w 0x81c4e987e09293 0x1ed41b380ab0412 0xd6c009820892fb 0x1edc3f181b70156)) (q (w 0x15940fb837712fa 0x21443d9497d9292 0x21443db48e991d2 0x143c128897d11d2) (w 0x159427b81f706ee 0x31fc27348e99292 0x1842a884dd13b2 0xddc287825111d2))) (q (q (w 0x23a64a484f703ee 0x13742d98c7f147d 0x25f6287881f00c2 0xd6c0be80130fc5) (w 0x4e0558209036e 0x1edc00989d900c1 0x15944a488e912fa 0xddc287825109ee)) (q (w 0x5f6417801383ee 0x1ee405583f70411 0x94426d8061129a 0x274c2a841b78a1e) (w 0xd8442882070412 0x25f43f280ab101a 0x6dc28782510f72 0x7dc1bb801302fa))))))))) (q (q (q (q (q (q (q (q (w 0x18442489a2836f 0x143c12881b7129a 0x6de0be81f706ee 0x6dc3db88490fdd) (w 0x7dc1bb801302fa 0x150c46a87fa8027 0x44405e417d866a 0xeec02680ff036f)) (q (w 0x2fa44c5811505be 0x2ca435186a7045e 0x1ae435886ad0d02 0x5c35a835907ef) (w 0x86414b456581a2 0x25942f886bd0d46 0x1afc2b286c30a7a 0x1ae435886ad0d02))) (q (q (w 0xd7435786b706b2 0x1aa406880170d6a 0x2ffc48a8aee8acb 0x2c6c20d8495158e) (w 0x262c49d45f1853a 0xe54091482f845e 0xa7458d85f1092a 0x1afa091c249087a)) (q (w 0x34400b86b51226 0x5c35a83f70d52 0x213a1fbc6a901a2 0x8c435345f188ca) (w 0x14fc1d788498a12 0x213e06880170d6a 0x212635f853d1091 0x2b6c35782970d6d)))) (q (q (q (w 0x1a8c10c86bf0a7a 0x1a0435e8849077a 0x5c35a86b10d5a 0xa5e42786b901a2) (w 0x1b0c14b86650d7d 0x1a94354856507ee 0x25ec03042978026 0xddc39843f786ce)) (q (w 0x207c3da43778026 0x5c287825100c2 0xdde14b837701a2 0x25ea2b2c81f0e75) (w 0x159403046658a1e 0x159628782510cca 0x109c0ea82c711e1 0x25dc2e9825c8ccb))) (q (q (w 0x256c5bb84690ff2 0x19fc4dc8afb0116 0x344188863f0ce6 0x1b8212ec4ed0436) (w 0x199438f481f858e 0x1996287825107ee 0x1994424c5471019 0x344287825100c2)) (q (w 0x4c14b83770aca 0x213e0548c168ccb 0x644002882900ca 0x1572428c0bb031e) (w 0x177428b846915f6 0xc44339867f0a4a 0x5cc276821b01a2 0xfdc42887e091d3))))) (q (q (q (q (w 0x344287825100c2 0x18433288490aca 0x1594068850f04a2 0xa5e009829706ee) (w 0x1eaa1bbc6450a2d 0x105431a85658c82 0xd943c187c504ee 0x31aa31ac43b080a)) (q (w 0x8bc5ab83a5076a 0x1c841d2c149183a 0x1a743b689c10dc6 0x94436080610f42) (w 0x1cf406887b70a1e 0x2352332c013052e 0x1b8c0a48a7301fa 0x150c10180850136))) (q (q (w 0x13c04c8bba81fb 0x8c428582570746 0x6740ed872114e6 0xaf4012803b007a) (w 0x1fa41948543054e 0x143c12886c100c2 0x4c14b873d01a2 0x119413882770f06)) (q (w 0x159c40189b9082a 0x1fbc1d080fd0b86 0x101421387e90cca 0x1c0c0b986350876) (w 0x143c12880610f6e 0x1b04009873d01a2 0x201407e403d852e 0x120428e404f882a)))) (q (q (q (w 0x150c10c87210dc6 0xa5c01e87da8133 0x8bc60e8910807b 0x1b8c0a487211786) (w 0x1e8434e876d1382 0x143c12886c100c2 0x1f8c3db87e901a2 0x4c14b873d007a)) (q (w 0x274137835084af 0x1a743e285710676 0x135c13b841901a2 0x171440b85bd0c1e) (w 0x13c07e85c31006 0x1fbc0b9809904ee 0x1edc3f4843f04ae 0x344287825100c2))) (q (q (w 0x1f6c009873d0d82 0x1204390404f852e 0x20a44198402813b 0x3f62a1849b0946) (w 0x112407e809d0981 0x13c3c183650652 0x18412b87ef0a86 0x34428782510d82)) (q (w 0x1f8c3f480130e7a 0xa5c3818297007a 0x13e23e85e2807b 0x27614b86650e05) (w 0x1c8207ec323146d 0x2743f785430196 0x1b0403087e9007a 0x1cf4068850f04a2)))))) (q (q (q (q (q (w 0x246201ec013052e 0x177443480310252 0x1b8c052829a8063 0xc4404f8202813b) (w 0x9ec0f981f50b8e 0x194c45b85c10ce6 0xc204fc43f0436 0xe743398afb08d6)) (q (w 0x92c10d8311071a 0x274018c43f0492 0x1db43ed8721013e 0xf419c87a10d3a) (w 0x344287825100c2 0x1e0c3f7873d0d82 0x27614b80130e06 0x214094c29b0e41))) (q (q (w 0x171c18882030dc6 0x1a743b686530ce6 0x143c12880610f42 0x1fbc10d86c101a2) (w 0xa5c00987030e7a 0x10a424a82d084af 0x3443f182bb053a 0xe3404e840d0f06)) (q (w 0x14943258257073a 0x1e843b683110ce6 0x1cf43f787030d3a 0x2cc2137c013052e) (w 0x110448b841d031e 0x9bc20582d08537 0x1fa43e2829b0fc6 0xe741c6809d081a)))) (q (q (q (w 0x19cc292846504ae 0x1a743d0876d0622 0xa5c39e87ef0e06 0xcbc610426f8026) (w 0x36c24f83e700ca 0x11b40d4821508c6 0xa5400283351776 0x524052834d051e)) (q (w 0x95c1c1826f0dc6 0xf41ad87e9013a 0x344287825100c2 0xa5c36080130e7a) (w 0x23a412e87c4813b 0x1a74009873d0eda 0xa5c3c1843f0f42 0x1b8c0a48c6e8353))) (q (q (w 0x27c39083830352 0x1843d0869d0eda 0x34428782510d82 0x1fbc39e803d0672) (w 0x4c14b87030f06 0x1164168409f813a 0x177428b82ef0293 0x19cc33f852509fa)) (q (w 0x13b410d80d10622 0x1b8c16387208353 0x1c0c04e809f0352 0xd6c3d0869d0eda) (w 0x143c1288061007a 0x4c39e86c101a2 0xd3204ec2970fde 0x77c22d409f8152))))) (q (q (q (q (w 0x256c084825a84af 0x28b412b8ac710d2 0x2bec04587f90ba6 0x108a084c21b01a2) (w 0xa2c1a680a9179a 0xbbc1c181090fb6 0x149427e85dd08ca 0x1db418886730cfe)) (q (w 0xf41ad87a10d3a 0x344287825100c2 0x13b439e821b0d82 0xa5c381809d0fde) (w 0xa345bc41098026 0x42437180a5126a 0x143c12886c100c2 0xa5c39e803d01a2))) (q (q (w 0x1fa204ec09d0026 0x944360806102fa 0x1cf401e80d10a1e 0x27604e8013052e) (w 0x237a04fc295013d 0x4c2bf41098a86 0x1b8a12bc09d052e 0xe0c1d886531576)) (q (w 0x1843d0869d0eda 0x34428782510d82 0x1cf43f7821b007a 0x1212ec013052e) (w 0xe74168409f813e 0x149427e85dd0816 0xc443258673085a 0x86c34e8c1d0dc6)))) (q (q (q (w 0x1f8c04f817309da 0x5a4390847d122e 0x231c3d0876d0fd2 0xd6c3f7825d013a) (w 0x344287825100c2 0x1b0401e80130e7a 0xaec3e2829d052e 0x1c8423e89170fc6)) (q (w 0x2740b48703118e 0xa5c3c180130fd2 0x27c41b8256813f 0x1fa404e8169007a) (w 0xf43f4817d052e 0x1cf436080d100c2 0x143c1288013052e 0xf600b87b48027))) (q (q (w 0x1fac3c081bd1295 0xf426687b50e76 0x5c51e8714813b 0x16ca04fc0170e62) (w 0x143c04f817d91b2 0xf3c095409d813a 0x13b452486d7177a 0x27e3d787150f72)) (q (w 0x4ae04e80170e62 0x18240b48803119d 0xe4452d85a11616 0x6f638784cd0e32) (w 0xcec04283911059 0x2be412042578682 0x178412582051616 0xa842c1816908ce))))))) (q (q (q (q (q (q (w 0x233c208826d060a 0x19b40ee81df0566 0x23040cd85811006 0x26bc12b860d0c12) (w 0x13340198277087e 0x66e26e84db099e 0x87458584bb0da1 0x6f40cd877b1026)) (q (w 0x204c10e899a8337 0x17f20cdc19b0f96 0x1bf437886fb0b32 0x2b20cdc0130336) (w 0x1c143c287d30b5e 0x27c009819b0fba 0x13cc044816c813f 0x2d0c04a88cf0822))) (q (q (w 0xc542b588030c56 0xadc30686091182 0x10fc1c881330b42 0x1bac39a803304ee) (w 0x1cb439b873f0e56 0x27c39886890e52 0x274009812b099e 0x9d42348acc8113)) (q (w 0x18ec4dc4095887e 0xf541a7409d8a4a 0x7d43338b8f0c1e 0x3442e0865303e6) (w 0x27e21f8173116e 0x289c56f89c912b5 0x20d42ec85c70cf6 0x157c1b9834f0c32)))) (q (q (q (w 0x119c068829d013e 0x2540198ae1013a 0x18c4549409f82e6 0x1942056c0d115be) (w 0x94403983e9013e 0x1d843bb87b10a1e 0x34400b86910f12 0x194c5f886728257)) (q (w 0x28520b6c43f02e6 0x18720cdc3230906 0x157c1cf8407015a 0x6f41b88a0e837b) (w 0xfa4138827b0336 0xe0c3b087890d22 0x3f428a42418dae 0x157c1b88373141e))) (q (q (w 0x2b344e5846508ce 0x1ed427687150482 0x1d840b9843f012a 0x94403983e90f12) (w 0x4c5e180d10a1e 0x23a207ec7b50e2a 0x111c0b680fd0062 0x1e24348812b0f66)) (q (w 0x10fc00980330ec2 0x5cc3da85470eee 0x94403980170f62 0x25ac37b80d10a1e) (w 0x22406880170f72 0x162c063403184a2 0x3f61b9834e8113 0x2bec2ee8469158d))))) (q (q (q (q (w 0x18dc4078ba30257 0x31c55e81df0b1a 0xcc21d81251232 0x95e1ac89708483) (w 0x2214010425d884e 0x101426d82410046 0x1e42011c1250876 0x906184878d1636)) (q (w 0x9ac3b283971319 0x10ec12084ed0046 0x1c5c41286d88047 0xf3c5ef426f8e66) (w 0x48e26d8123051b 0x1cd436d8a251241 0xa6e54d8c70851f 0xa3c150c3cf10ad))) (q (q (w 0x1b42011c02304de 0x1de41e78bbd104a 0x8c395870f0ef6 0x1c5a011c4ed04ba) (w 0x136c5c58733180e 0x4c018802302d2 0x203c09584fa856f 0x24e406381df0b1a)) (q (w 0x4ae09284ed157a 0xadc3958c070e1d 0x4c018802302d2 0x1e34019812a8047) (w 0xd6433142b78d26 0x1cd41e780688577 0x1a639d87390576 0xbbe06387750b21)))) (q (q (q (w 0xcbe092843f0066 0x301c10488070e39 0x1a4197833b82d2 0x1a600980e1056e) (w 0x1d8c4898c5f0ec9 0x1a627680690ed6 0xec41048b310699 0x25c4370818f0162)) (q (w 0x2f7215bc3591226 0x31c125858d101e 0xf3c0ee81df17be 0xcc4e186db1232) (w 0x1a0c36984dd087e 0xade00982b70456 0x2c4002818f0dbd 0x5a410480b18166))) (q (q (w 0x101c6134209856e 0x2f74563866d08ce 0x77c1258395070e 0x24645ef885d03ba) (w 0xaec39a8133079e 0x10fc01984ed0e76 0xade396868909ba 0x2714197c4830bc5)) (q (w 0x111c46e822f17d2 0xadc0b487090e76 0xa8c10486cb0e72 0x1c32104c01304de) (w 0x82439486cf104a 0x1a6011803100d2 0x8263b18c010ec9 0x1b4215bc2bb0f01)))))) (q (q (q (q (q (w 0xadc3bd8c010456 0x1dfc39580310ef2 0x1be2011c02300d2 0x1be2034c6fb1802) (w 0x1a426d828f061e 0x1d0a034c42704ae 0x63c3748257988a 0xc403486ff0dd6)) (q (w 0x8e01186f10046 0x22f41f387f51015 0x20ea034c8bb1172 0x2832058c21d0162) (w 0x1445c80af0fea 0x1b2c60e83b1056f 0x85c12e80b11146 0x2cc5e640b1843a))) (q (q (w 0x85c41d825d840a 0x13745868088861f 0xfc431682b486e3 0x25741c3861286e7) (w 0x2c241298568871b 0x1cac019843f09da 0x9bc058828f061e 0x8c009821d0062)) (q (w 0x2c42cc86ea8163 0x244c3ec40238046 0x1c6c4118a188163 0xf3c063858f0c56) (w 0x1efc05887cb0266 0x1bf43be80130066 0x8e01187370062 0xd644b882bb0fd5)))) (q (q (q (w 0xbba058c0230062 0x10fc01983010676 0x1e4c1e780130266 0x94e3c287c70a1e) (w 0x1f4a12ec25d040d 0x1cfc01880b104a6 0x8c38280230fba 0xcc0b98ae08047)) (q (w 0x1c5c16386d88163 0x1b4c04f86de84a7 0xa3e10d86830d9e 0x1c34343809f0e39) (w 0x94c14782c71056 0xfa410d83390162 0x2b8440f40b189da 0x5cc05882bb0e3e))) (q (q (w 0x2c6009803306b2 0x494047889904b5 0x8bc60e82b684a7 0xc40588022851f) (w 0x19cc2ee8ac68163 0x86c423831103be 0xadc16386d0856f 0x1d743b981730026)) (q (w 0x119c234870f0d1a 0x1a204ec77f013a 0x1b441d88335045e 0x151c387809d04a6) (w 0xd6405887810576 0x86c00980310a1e 0x1f32034c02302e6 0x1d943c887bd013e))))) (q (q (q (q (w 0x2f7204ec21b0d2a 0x1a4c04fc0431032 0x86c068878d0ec6 0x2c6124824b02e6) (w 0xbbe021846711e5 0x344150869910d2 0x77c124824b012a 0x86c01981331232)) (q (w 0x1da2180c43f02e6 0x1e6214dc26d0536 0xe1c14d83010482 0x77c05883cf10ba) (w 0x34404e81331232 0x2b8421f84ed0436 0x22f204ec03302e6 0x62c00e82ff064e))) (q (q (w 0x1342418241865e 0x30741c18be905be 0x1f3c0b6898b045e 0x86c0fb87190db6) (w 0x3441778ac68537 0xdca177c1730436 0x3192180c303060a 0x26da187c021137e)) (q (w 0x9b416686550932 0xc0418782ef00b2 0x2c41e7885d070e 0xa6c099891903be) (w 0x92c124809d084e 0x13b410d80d10672 0x5cc570843f012a 0xa6a04ec0130066)))) (q (q (q (w 0x4c019817315c2 0x2c40998abc8163 0x86c0098033013a 0x28b4540809e813b) (w 0x2ca42e88bdf144e 0x1de43bd8add079e 0x2743b9875d0d1a 0x344018817300d2)) (q (w 0x8c276821b0026 0x16a43fb8ade80d3 0x86c48c819d07f6 0x1b74163871a813b) (w 0x27e1ac803315c2 0x163c31885d30145 0x23c06489370147 0x25cc16386dd024a))) (q (q (w 0x1a5c10d809f02e2 0x4c01987950ece 0xcc55e409f86b2 0x1df20cec21b0163) (w 0x1164292409f813e 0x19b414dca61150a 0x3442de87f9108a 0x2182166c3cf09da)) (q (w 0x5ac56c8aef062e 0xe1c166804302e2 0x21741258249072a 0x2ca409183cf17be) (w 0x1efc04f87cb0266 0x1a5c3b387950efa 0x4c068803100d2 0x1a601184ed0436)))))))) (q (q (q (q (q (q (w 0x27e10d80d10519 0xa401780ad1391 0xa3a014c40509da 0x2b638f86e10762) (w 0x5ae37482c70d8d 0xa61ac802915c2 0x11a424c89770a29 0x2114336852515f6)) (q (w 0x2b7c32a85bd0ff2 0x86c06889c900b2 0x166124824b09da 0xa3638082bb0dfd) (w 0xc241838b2f0851 0x101414e84390052 0x34437c8685051a 0x5aa014c0130dde))) (q (q (w 0x4c014825306b2 0x23c5d540298436 0x1ba41638623024a 0x5ae0098359051a) (w 0x2bec2ee81f50c35 0x1fdc40781fd0a4a 0x494047825b0ba2 0xa360b781750436)) (q (w 0x1bc437c816b0051 0xa603480230062 0xfc424a8317158d 0x2c6c20d862905c6) (w 0x3440998add079e 0x10e414e84ed0436 0x1a520b5c6f90df6 0x5ae37c816b0542)))) (q (q (q (w 0x2b741e78317111d 0xc3c02c812f09da 0x5ac37d8133079e 0xd4c37780d10df2) (w 0x28420b5c01309da 0x1a4c3de8add0ba2 0x1bea147c4ed0436 0xd4c14782a1813e)) (q (w 0x27c3b2428f89da 0x4c0b5828f0ec6 0xbc043893682d7 0x86c56386310ab6) (w 0x1b456c428f8be6 0x19c440885c70c5e 0xa3c57d84670ce6 0xc3c42e8395070e))) (q (q (w 0x34437d8133079e 0x92412584ed0436 0x19f409985ec851f 0xaee27689ed0f22) (w 0xaec37c86ef051d 0x21f2147c01301a2 0x203c2928b9115f6 0x28445ef85d1079a)) (q (w 0x3443b186930f7a 0x5bc0ba84ed0436 0x5bc15d828f0542 0x4c068816b02ea) (w 0x1a401180290de2 0x2c5c03685b68053 0x1a401486fc82d7 0x4cc0198c3c8053))))) (q (q (q (q (w 0xa3e057810280d3 0x227c36a804d0481 0x8bc4c58be90f16 0x1b9419c8723183a) (w 0xf3c14e83708483 0x7dc12087ea8543 0xc40b9803315c2 0xa43ee87850026)) (q (w 0x8e01487050046 0x1cea014c9090e61 0x16fc01e40319406 0x10ac018403d8a26) (w 0x3240b880a28483 0x4940478ae1126e 0x2f440438ac28147 0x289c4e4817195be))) (q (q (w 0xb3610d85d90b8e 0xc201ec03d0045 0x21b2018c7cf177a 0x1cd437d800b144a) (w 0x204c34a87910ef6 0x164c39942e3802e 0x18a44ab841c85df 0x228c1c8803f08fa)) (q (w 0x85c12a884b0e6a 0x1444018844d05c6 0x1cc2018c4ed002e 0xc6018803f92b2) (w 0x95639a89b10db5 0x1374120844d05dd 0x4c018803f002e 0x1ca018c03d0046)))) (q (q (q (w 0xf4018803f81a2 0x1c7a018c50f04a2 0xf61ac8aed0baa 0xf41ac8aed0e75) (w 0x2b201ec0310046 0x1dac34d80330146 0x4c38087810f3a 0x8c1ac8aed0436)) (q (w 0x1c6201ec03d0062 0x19ca120c7350baa 0x2cdc37c877905b6 0x162a16dc21d1802) (w 0xb6c12042e3961a 0x27ec36542db9386 0x1dea177c40d05b6 0x2ddc4d9430197b6))) (q (q (w 0xfcc3e0877908b2 0xe5c6268c1b0a02 0x211428b895b043a 0xc46276850f0b66) (w 0x8418883010df5 0x175c407858f0c5e 0x96c2e785d10ba6 0xcc1504021843a)) (q (w 0x1bac39987390266 0x38411582550e56 0x21c452542a185de 0xbbe27683cf14c2) (w 0xbbc39985d50e2d 0x62436542418482 0xcc5838a608313 0x8ac39586eb0e66)))))) (q (q (w 0x90412a81330312 0x110c21a849309da 0x28a0c4c2a30542 0x1a543bd86fb0066) (w 0x1be443c86728483 0x8241208c01166e 0x34415d821b01c2 0x116420584288413)) (q (w 0x194c17580fd0abe 0x192c33982b30a4a 0x10f414e85ef0c32 0x1ef43e682cd0066) (w 0x86c34a87650ef6 0x7ec0d10576 0x0 0x0))))))
set_option maxRecDepth 65536 in
private def delta1 : List (Nat × Nat) := [(0,15089733908562725355524),(5,172884213307468835771723482854140011552774),(9,8523358232),(10,9187564039926101622936),(11,1121466134123159617),(13,448169961370372984698519068745),(16,38219848633781953041063078093469753369),(17,9298280534814577647681),(19,1044961022262485156),(20,76775976978939745522950196),(22,2398346968101550194705),(24,76171514069143426052366401),(26,9740205143287027277828),(30,76171514127690221208182849),(31,9371954912322101698613),(33,15467557277274425719076854547795096889281889906485424864567302),(39,1085493415888847005),(44,95044101584821772690559353745637521167034828273614854),(47,72845344643623477803466892),(48,1144037463540572278),(49,126035128817725671611801620),(50,11678236816),(52,11400524726852894662681),(53,4612122914324043997201),(54,1585320401456996369),(56,2157966244430632157612427468343264512619702525848899960838),(57,76775054641742657115570229),(59,106390084249006641368277017),(62,77380144857966264442298513),(64,1026930677746671685),(65,1932071729677631507),(68,226501543010312),(69,63144577091456966753701091441725644806),(70,1387155418501259283),(74,37782658452077358883446825),(76,76473708761177064854757429),(78,11419141286577068569655534159800421096238904049670),(79,314474552489409746191610454041),(81,172876403707595626551115293865211607449606),(86,131956496572444),(88,22065294563952729677627417),(92,954862088123252885),(101,140754468774061),(103,95668317429913),(104,974901),(108,42208120870462020589724817653578080309),(111,16980090932),(113,12986944728736519659541),(114,1724935288440676425),(115,2072757),(118,8264713367052251471937),(126,21011583992340962445692588114767307305437507059737),(132,1139543212245655772),(138,1269912),(142,983017480915942727563469889542),(143,1144051208845598846),(145,11602063183101403902826409623102151071578594680838),(148,136354542624916),(149,1416267478073240676880629967353405246613291014),(152,1144045712696983723),(154,6267848945353055470842299415863304),(155,1582186419313723367543556622385158),(164,33551713334923474275762242),(172,136354811256860),(176,1153060608197435597),(181,3925366732489844662676661138366672964486897670),(182,2576175535202354963884736617193480),(184,65969186582489334403057685925665644550),(190,1144051210724843639),(192,125906229502100),(194,125906229338245),(195,136354810200092),(196,41376866595266263055672576190466916377),(205,72846082657519208192385181),(206,309507075115909017606167986201),(207,309521886043808464729033637924),(212,172884213611704977710878363901544854953990),(213,864760953953837120),(218,62871706564247692854304901),(219,1319064),(222,51428144486781468952047392870045890569826653277968516112095166468),(223,1053968221517553861),(224,507612242114560930430376452229),(225,8707709976289488437405),(231,136351589769244),(233,76775202215699644770852889),(234,1884331),(242,132503030833310),(244,869292046472790173),(247,132504104607902),(248,309517654655852327595355291684),(252,139653010088032),(255,139104396091610),(256,309514329408723493776458547220),(260,554657588576867075026875293721),(261,846776247359127700),(265,1117002665797935145),(277,14295670941),(283,106115020071060),(294,23576414949478771034554374),(297,19647332235247981189898265),(298,1031447466413031452),(299,117110136479906),(302,14295728309),(311,117103760146460),(320,269896318663066720822047588356),(321,633901772974158996902637699100),(322,11953940565911115702276),(324,132506520756425),(326,11602063180375987625006121297464776991534076862470),(327,66498779238544706290942085),(329,69218567076679453313663109),(331,136897721016344),(332,9150616453598444757044),(333,2341937547803700485009673282996586087092727956844055109685),(335,36264736058833528279646934576625990238353223630852),(337,1638599),(338,1121528813467541656),(339,1884359),(341,7140254967139149950700523096711237),(342,77380587593332083373277384),(347,95044101629391955281931988094082271491133219872645126),(349,67704531934428785919139865),(354,3925104035998024075335354814004311411514277894),(355,118761551405213),(358,589390163536992843310308874452075125350406),(360,32947139744651717431099458),(361,1117025214310162613),(364,238046415101960),(365,38053695134317603343199502195541385241),(366,1585388571379613728),(367,15705260236),(368,15906676860),(369,1265576372786094150),(371,589382020818824303714407374620712511971334),(372,106114751766686),(374,1261054629270233113),(376,12617949337),(382,76776124665503221772820606),(389,8377259148538916701956332290031678),(390,139104932995304),(391,4353854987591330504711),(396,1513254010118275088),(397,1513262256791060496),(408,1080987069898653896),(409,1008921229187940496),(414,99517413433493),(425,8523825231),(426,1139539363417989308),(431,9335047913925556797504),(437,37178453918299658996064292),(441,257520848090832965900962103304),(442,15237560095721850101786),(443,314473646569911890550188458046),(445,14832853180),(448,1736859),(450,69288058043844768866875220448814374918),(452,31133566489239492302905385),(454,309520676712115438983678836768),(455,72543961847048437760335897),(466,123706669244569),(479,139101979648157),(482,15705219276),(483,1540121),(491,8032096675049588280127517135863814),(492,36176413988784381286060299288151971474630596829190),(493,12913288357932669026334),(494,866596112463541223880080810014),(498,123160269373598),(506,623990696393527666154492207129),(507,9372067505061565464729),(509,119686534126683053747281926),(510,633902377437140877206304964768),(511,1416267480898316710390110908920972498258042886),(516,1135006066506440744),(521,126454374367334),(523,77380661434354872274919628),(525,37783285731457754636795964),(533,38388006841624610300207129),(537,106114550341785),(569,1153060607526142109),(575,16979828890),(579,139103926198485),(583,1540123),(584,1153027620096680089),(595,140754603040999),(597,1080995317913796782),(598,9372026982013452738758),(599,9335061407130977042460),(600,1148550412170936464),(604,140203907686577),(606,1387141674135879699),(607,9445872508950998909085),(609,9335119977568653639776),(611,4612122914324513988633),(612,871568125264472594461370318935),(616,563003285439946781),(620,119988433544700833395154950),(634,14093884494344469831742),(639,139104127590613),(646,1139531665762648237),(652,188567922049032),(653,1062975420436422789),(658,14020097521898660306997),(681,628950013665680312978728550588),(682,140754468831405),(683,14351864145614343290884),(684,4686035995258887045140),(685,14647012050793696116740),(686,1416248423091988033481182587699682476829253668),(688,14610172612439680614406),(689,15089787958356128956422),(690,1860043277731553353),(691,3481897),(693,3547417),(694,227057070751831),(695,3252489),(697,25942680003083386630013045463717159255309453148164),(698,1153058408838537312),(699,3350797),(700,14351918195407746891782),(701,28226666638433960599983164996951048839765021630470),(702,1116992224263053340),(703,136354744139813),(704,3481929),(706,3481959),(707,3514697),(708,1531345375045648404),(711,3449113),(714,76773726314024371152207981),(715,12148121753),(718,3514653),(719,3547421),(720,1531279404817883209),(721,3514711),(723,2941225),(725,1157562001888608352),(726,499737),(728,139100905775156),(729,17047535735),(730,1117014211944939548),(731,23575861470592067547824134),(739,3547445),(741,38084041293688384998473734),(742,1139547607003275316),(748,3547457),(749,14499618272979467206722),(750,1711436583984922653),(751,3252549),(756,3449161),(757,1121523865665151129),(760,1121522215592468589),(761,14610298737421724516418),(762,1031441426414936227),(763,8043699256026075586624),(764,15053020595190753755202),(768,76776087826070366389534912),(770,229254349103172),(771,4612235504315735220253),(773,1391662868097171476),(775,3383639),(779,72845824258971043720675468),(783,136354207334524),(785,1026906480504512540),(790,2892105),(791,3514721),(792,14647012061241271173124),(795,3416421),(796,3449189),(798,127558717644869),(800,3383655),(802,14130737445697665949766),(803,14698422429),(806,1878056575655157765),(807,123157987369056),(808,68916594038288323839336473),(809,1711437685778513980),(811,71636086715060426458071173),(812,1860053724232958002),(813,72845197015620544632070284),(814,106114483224729),(815,77077913394053208400593041),(816,85838345315541998721253396),(820,37783433354953239219109968),(821,1445673074249859080),(823,12617949224),(826,1153060609002840245),(827,1085497817693896828),(837,15033172020),(839,139104060407981),(857,140754468831425),(886,1008876143438897217),(890,12544240880419003080729),(905,4828284213048905393473470935023895921004060678),(919,9150616501985748557988),(932,1139547611097506008),(940,12685058076),(943,139650862604352),(965,9298212976966775767068),(967,1117023015085490349),(969,139654889177207),(971,1139547060871864533),(973,140754468642973),(975,16980574397),(977,1117021364140081309),(979,414377898989232147),(981,1612345298226176073),(1019,3416373),(1020,3449141),(1021,1153060608667295957),(1022,2150158270771006118228631549427716),(1023,3416405),(1024,1157564209166024768),(1025,3481957),(1026,2924853),(1028,2941285),(1030,140754200207513),(1031,3416445),(1033,314474553301111532426422091801),(1034,1715907196317302816),(1035,3514709),(1037,11363649245956354228265),(1038,1121528813735747748),(1040,9335106469518751998149),(1042,117110136479901),(1043,129757943210021),(1047,13691625629),(1048,1540287703718486089),(1050,3449175),(1052,1139540462392541341),(1053,12147916861),(1054,12987079838376689066016),(1055,1139547061341659324),(1056,16980025496),(1057,16980025369),(1058,3383679),(1062,11806479210458210877469),(1063,7969952794534355280005),(1065,1540259),(1066,139101174407316),(1067,463926293265309769),(1068,16980418741),(1069,139100369035412),(1070,37783433305411993916112928),(1071,136904768659609),(1073,140754200355045),(1074,1153060607123488925),(1075,1153058409979617496),(1076,2150158270771006118235229424582662),(1077,12617949349),(1078,1540277),(1079,122610177507483),(1081,1153058409308528856),(1082,1540228),(1083,972894627433259077),(1085,628948804444721803117698023622),(1087,1153060608197271725),(1088,1153060609002537133),(1089,139101174407332),(1091,229254349103124),(1092,9372081002112122069045),(1093,63140905975320217770425239853288923189),(1094,13208400238163696214089),(1096,140754603090151),(1097,139100369035427),(1098,140754468577477),(1099,1139539363417915549),(1101,19647258416743740181053460),(1102,136355617022170),(1103,9298212967625222496380),(1104,1153058409375408281),(1106,29319587364915352776908825),(1107,1153058409979510985),(1108,140754468700317),(1109,12617785503),(1110,14093884496543493054526),(1111,1531292598487392285),(1112,1148557009912299708),(1113,12148121754),(1114,140754200436967),(1116,12617900205),(1117,12617769117),(1118,11611119760),(1119,1711436584052031539),(1120,3449173),(1121,1139547607540138012),(1122,37783433354953238614933524),(1123,1117018063993380901),(1124,139104865853653),(1125,16980090908),(1126,37178306330818128495681572),(1128,534852968530387177594783252633),(1129,1139541013557887076),(1130,1139547061341757658),(1131,1085496718383685828),(1132,136905372786913),(1133,15503401104),(1134,1085496718383702214),(1135,1153060609002873052),(1136,140754603090155),(1137,1040457422299799716),(1138,15369347237),(1139,12953493668),(1141,11363577188362316185625),(1142,136905372795073),(1143,136905372770497),(1144,14295580828),(1146,176473763946516),(1147,3514649),(1148,71334187369106840803901597),(1149,9335174027361385980077),(1150,16644923580),(1151,10330505466592283009044),(1152,1153058409174081689),(1153,84628386370166254490329113),(1154,16980025429),(1155,14020088513048997437500),(1157,1139547061341659317),(1158,136904768561305),(1159,176479535816774),(1164,257511175429753319072771342344),(1165,139104932921537),(1166,140754200109209),(1167,1153058409308422345),(1169,117110606307481),(1170,18135842811238431282331656),(1171,1531279404817883213),(1172,37783433354953238614810649),(1173,54405499188271749445918728),(1174,136905372737737),(1175,1531292599292960788),(1176,1153061707843322060),(1177,99135754568056224639754248),(1181,128656552198301),(1182,10367633169959751163924),(1183,1121528813735747621),(1184,1153027620096811165),(1185,1135012669683114037),(1186,1044961021390069893),(1187,3579091735398232530973),(1190,139104932864153),(1191,1153060609002799309),(1192,1481749154899877958),(1193,292185284811039468245077246020),(1194,89070979195029),(1197,14093884498194169839678),(1198,12618104424505784590406),(1199,131403183644834),(1200,1531277205727518740),(1201,1135036313747824852),(1202,139104932995303),(1203,9335007370533055725720),(1204,7969898751339095335045),(1206,77380661380308376802107568),(1207,9445818464105129156753),(1209,125355868725285),(1210,103365838479514),(1212,1148557009375502556),(1213,17047126135),(1215,12617883811),(1216,3394583744671297863700),(1217,131956697628709),(1218,9445818464106203160752),(1219,1026904281481256984),(1220,15772123309),(1221,15772000413),(1222,2535603288959610947528625515470884),(1223,1715904446934056980),(1224,37783433282875301464145940),(1225,140754602926299),(1226,990887036314656916),(1227,130307497607341),(1228,12617883780),(1230,95118628724877),(1231,140754602959067),(1232,881506399244266231986502672420),(1234,15680200877151237996552),(1235,103366241132707),(1236,11363577188362316300313),(1237,99516675235989),(1238,1121520015763734580),(1242,107598235323386772274618404),(1244,13134568225872584024105),(1245,1121526065091354788),(1246,1531277205324406809),(1247,2810137),(1248,21104029944759379108411043335368843270),(1249,1008892082800304153),(1250,1053962173263806516),(1252,119688341966159519812812806),(1254,2109581066722295104023822336204808),(1255,153933305774087),(1256,31435797935126603150729241),(1258,1053962173263904832),(1259,1153060607593193629),(1260,17047683191),(1261,16644038775),(1262,8707854109071897624645),(1264,1153058409174278345),(1265,1261048030589820948),(1268,128657491853352),(1269,6936691930377474965644),(1270,1720444884832141391),(1271,14093884496544901898271),(1272,9298194946623871098933),(1274,193520556695584),(1275,1157564759191527550),(1276,139100905971740),(1278,11806353092076257058845),(1280,1416267476578001188200688530900153313540644870),(1282,139104127590618),(1283,131957100593356),(1284,141304358969440),(1285,1139543212379906244),(1286,990887036516016276),(1288,11806353092076257116185),(1289,1135035763589218428),(1293,564532698138107373520033136656),(1294,1062976521022021796),(1295,326708958893124035898306633145941435334681),(1296,193520556802127),(1299,11806208974137992618001),(1301,72539460291987127899766800),(1302,11806488200064943906857),(1303,106114550341789),(1306,10920972448372451778596),(1312,103366241132709),(1313,11363487112520337170452),(1315,4686035998007800537148),(1316,12148121757),(1318,1148554809546907849),(1319,1008912432087433244),(1323,9187564039927376715936),(1327,9335169524311380295853),(1328,14093884496544365551703),(1329,7261736540480787026938862326505542),(1331,6653214727822437208897297190297608),(1333,562996687027806233),(1334,1826968),(1335,154489303261254),(1336,2941249),(1337,1153060608667295901),(1338,1878047778421514265),(1339,15704883371),(1340,11363649242107861958661),(1341,72846488485888830138253452),(1345,2089268948069116113408595908100121),(1347,140204713124056),(1350,1261061223924047892),(1351,4353854987591330504724),(1352,140754200305877),(1354,139652943790241),(1355,35666780080896418228256788),(1356,292187098568775839154082340934),(1357,12654997915952409550918),(1358,1153060607526346940),(1359,886400735498763035597200875593),(1360,71335183677954199131848869),(1364,982954919263072627079889969158),(1365,2393596711475411674342545016012868),(1366,948297736983371661381382873161),(1367,1535780805556273184),(1368,1540300898059345990),(1372,7969952819276252684436),(1374,2398355985746635202568),(1375,1950091627557437476),(1378,136904768659657),(1379,21103644591356310488466182758950109190),(1380,30528513220557678989090836),(1382,309517654655852331994207133737),(1383,3726625148993387438105),(1386,4612100396326377136153),(1387,140754200436965),(1388,3434420939639543337634424304236807586849013764),(1389,1153058409979486409),(1391,8052879221495280078494403244793862),(1392,2398315440155648008200),(1394,35666890770370808653676614),(1396,1148554808472903833),(1397,2393581855287913794138100921344070),(1398,1121528813736173784),(1399,11806353092076122742801),(1400,136904701681880),(1401,103366241132692),(1402,309515538777341534515623272489),(1403,197368511897668),(1404,8032775075259351722838073734086716),(1405,1711436585059000380),(1406,1711436584387829820),(1408,140204444623080),(1409,8117540287062857719961),(1416,172881887523589297107181947861687311925254),(1417,1878069770600488980),(1418,9335169511115227242620),(1419,11806353092076122800153),(1420,905319193217540233),(1421,38387453524891685003911241),(1423,1085494519158710445),(1425,141303955062848),(1426,982954919004746136508650536964),(1427,881506399096678750456002289700),(1429,140204713058535),(1430,108203214755541699262816303),(1432,13221798050),(1433,9372067517708566831302),(1434,3579091739247865626692),(1435,14020097521897922068509),(1438,954846687443263509),(1439,16980508861),(1440,10330505473189352775685),(1442,15436447863),(1443,1157562008465842272),(1444,11611119748),(1446,141303955857534),(1447,115457101795695840645857311),(1448,188031454593111),(1449,140754603090095),(1450,140204713124072),(1452,9482747973347549380672),(1453,9482747966750479515712),(1455,141303956119616),(1456,141303955308608),(1457,141303955292224),(1458,1157562004975632508),(1460,8117414164280642871449),(1461,1157562009539035260),(1465,4612235504315198054425),(1466,12147990676),(1469,16040943770),(1471,1392792),(1473,123153289109600),(1475,107900983327660189825122374),(1477,531481387657257033),(1479,2150185509078721673959301611405318),(1480,8032775075259351700320075597234236),(1482,12986944727637813633041),(1483,1540248),(1484,16980123800),(1485,1062977070777966805),(1486,140754468479136),(1487,117108861280405),(1489,13134568225872584187940),(1490,4612122914324849532953),(1491,1327109),(1492,1144042962843959422),(1495,1153060608599883949),(1498,1139547611097170093),(1499,1884348),(1501,136355147104460),(1504,3579051189256885518365),(1505,132506923622573),(1506,8117553784115227164812),(1508,11611119770),(1513,136904298897601),(1514,136905372639433),(1516,1892484),(1518,4237314471934450431324449309025285611068719110),(1520,14020088501504527933500),(1521,11419197076557505870962197447618467185180402565124),(1523,15906726076),(1524,14698381469),(1525,1153058409375604889),(1526,14093884496544902397999),(1527,1153060607928795293),(1529,1531274456545304595),(1530,1531274456545533977),(1531,99516675203221),(1534,15385147558008749203476),(1536,4686035998007800373277),(1537,141303888199776),(1538,228700566265864),(1540,140754468577468),(1541,1148557009912176828),(1542,136903761911961),(1544,11611119768),(1545,1080989268317118505),(1550,11611168925),(1553,71334482607099957166186636),(1554,1116976276176281621),(1557,8707908163813372534997),(1559,126457259827301),(1560,72543814273084859612110913),(1562,136904768659655),(1563,1153058409375604949),(1564,1139547610023428253),(1568,140204444623077),(1569,126456723071040),(1570,117110136389781),(1573,22952198151),(1577,1531277205324603421),(1579,972894631259029661),(1585,1139543212245459108),(1592,1540300899468714051),(1603,140754468872365)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready1 : fits4 (runProg 6 (evenMask 217) (bank0,get4 bank0 0) prog1).1 delta1 = true := by rfl
set_option maxRecDepth 65536 in
private def bank1 : Store4 := carry4 6 s2481618 delta1
set_option maxRecDepth 65536 in
private def prog2 : Prog := (q (q (q (q (q (q (q (q (q (w 0x5a438b881d0f85 0x1d8c34980690086 0x90610d80d10ef2 0x48c339867f0535) (w 0x86c06884ed059a 0x10f44d24123879e 0x9ac63887690c2a 0xc3c019812304da)) (q (w 0x21741c3839501a2 0x86c2768133079e 0x298424a888a8247 0x1dfc16686730cfe) (w 0xf3c18781230eba 0x103407e81330482 0x34410482bb09da 0x2d0414282b081fb))) (q (q (w 0x18cc315856b0bd2 0x177c017831707e2 0x5aa091c5f310d2 0x19fc33e85d90c5e) (w 0x48c24a851502d7 0xa7442e841b072a 0x1be437f8133079e 0x1a1437786f10df6)) (q (w 0x86c276840d01fa 0x92412580d10576 0x14942328b9a81fb 0x1a543b282cd0ce6) (w 0x1c5a091c0d10576 0x1a40218169103a 0x3443bc87630d26 0x168c63840438436)))) (q (q (q (w 0x298433f867d059a 0x4cc02183cf061e 0x34415d84ed0246 0x143c59984350926) (w 0x2982021c2a30886 0x1bec37c83cf02d6 0x10d424980430d0a 0x92c12480fd0886)) (q (w 0x86c151833909da 0x10e10480d10576 0xc6a034c21b02e1 0xacc15a852505d6) (w 0x17143fc85870cda 0xfec2bc85fb00d2 0x48e09781210066 0x674091849706ed))) (q (q (w 0x1ef43e6829d087a 0x13b434a87650ef6 0x2be2091c0d10576 0x203c28b8069092a) (w 0x173c2e888450fee 0x28443e087630d26 0x86c2768123013e 0x1be2091c0d10576)) (q (w 0xfea0b5c6fb013e 0x1a543b2817180d2 0x171c5088a2d04b6 0x124c28b867f0bb2) (w 0x5ac0918443086a 0x34410d82bb0086 0x10e15184ed0312 0x2c6c18a83171621))))) (q (q (q (q (w 0xa7421e838d06e6 0x10c009416b879e 0x10e01e80310046 0x1cd412a822b05b5) (w 0x67607082da8313 0x13a4115844d0dc1 0x1ce4019816a8413 0xc3c10487290e56)) (q (w 0xaec0ce826f079e 0x624099850f0b66 0x1ce20b5c2490496 0xf3c456872b01ca) (w 0x5ac010826f0412 0x8627681890266 0xce401080fd0245 0x107419a81be8043))) (q (q (w 0x10d42a884b30936 0x13a2072c44310e6 0x3940108701089a 0x10c28782510546) (w 0xf401880230026 0xc623d841c8043 0x143c01ec793002d 0xd6457687ea8087)) (q (w 0x8401180430f72 0x257416c86188087 0x22207ec133158e 0xc5c24a80fd0616) (w 0x10f41b98b1b062a 0x1a7c3b787a5053a 0x1e4c3c280330266 0x2263e383cf0a1e)))) (q (q (q (w 0xd1c20e83350ced 0x110c12880e51666 0x1f4c15180890fca 0x143c3c980170f72) (w 0x4c01080430046 0x4a2010c0210e0a 0x181c011c6e3039e 0x4c56782770e7a)) (q (w 0xc6a021c7ef09da 0x1b8a044c5790bf6 0x3963908125104a 0x1f143c185650fb5) (w 0x86c51640fd8042 0x4bc07280890e7a 0xad413a80c70242 0x162c2e785e50566))) (q (q (w 0x1e8434e829d01fa 0xcc21f83e90fde 0x10c3db80130f8a 0x3f601087830fb6) (w 0x8a091c21d0045 0x1e8434e876d0256 0x4c01981230026 0x1640ef809c8253)) (q (w 0x924094873d118e 0x10fc3d0869d0eda 0x1f1400980330fb6 0x48c058801280b3) (w 0x2b3204ec01301ca 0x15740de846704f6 0x13b44ad851707aa 0x86c0518095087e)))))) (q (q (q (q (q (w 0x28b40b840b18066 0x19fc2ec85c704b6 0x231c10d816d0162 0x3f402c809d0e7a) (w 0x1a743b680430f6e 0xfa43f787db0f42 0x1f143c180130066 0x1c0c287802113b2)) (q (w 0xa3412940438042 0x262c3d140598436 0x307462b409d845e 0x1b8c3db80b1813a) (w 0x27641b78c010dda 0x1c8405f850f0f8a 0x4c3f780430fa2 0x2c0c340438042))) (q (q (w 0x1e8434e81f70246 0x1edc3f787030086 0x2e01087830026 0x9c4390819b0139) (w 0x183404b87e90682 0x1e843b6869d0e26 0xe0c37180130436 0x86c56a80a301cb)) (q (w 0x1a743b6800b0e7a 0x1fbc38180330f42 0x843db87830026 0x1f8c58f87208017) (w 0x3b45d284db0e7a 0x1edc3f4800b0fa2 0x4c01080430fde 0x8a405989988017)))) (q (q (q (w 0x8439080b38302 0x45408040fd8086 0x2745cf804d0253 0x1b8c3908c1d045e) (w 0x2fc3c180330146 0xb3433986530706 0x4c34e87a10eda 0x2c07e873d0436)) (q (w 0x2e01087ef0e06 0x3f6009842b02b1 0x80c3908169009d 0x86c04b804f8af6) (w 0x143c4ec80fd0e7a 0x10c3d0869d0eda 0x1edc21586e30fd2 0x4c38187ef0016))) (q (q (w 0x19ac12d40fd8042 0x61c0c08125010a 0x7dc01980430e42 0xa6401087830026) (w 0x10c01087ef03ee 0x283408d8abc8257 0xec43908c1d173e 0x4c019809f0fa2)) (q (w 0x6a437187c50436 0x2c07e812b0e7a 0x1e0c3d0869d0eda 0x1c0c021840d0fde) (w 0x86c14c400b8042 0x10e08a847e8043 0x37e05f80df172d 0x1a5c3b387950145))))) (q (q (q (q (w 0x28e0198ae102e6 0x28e05188cb1185 0x1ba41188bb50e01 0x2fc06f80430146) (w 0x8c45da87808147 0x28e2d680a30e1e 0x1cc29f80cb0e29 0x5c28782510e62)) (q (w 0x1d241a288de81bf 0x4ae39d80fd8a7a 0x56629f84ff0ff5 0xa7404782e30191) (w 0x1b843e78033079e 0x1c043c087c30fc2 0x270c151850f1666 0x2fc021815901fa))) (q (q (w 0x143c4bd80df0256 0x4c00580a301ce 0x28e2e382028087 0x249206fc21904a5) (w 0x13dc17040e7811e 0x1ebc567873481fb 0x19d439e412b8f96 0x1bb456787e90a86)) (q (w 0x1e0c00580130f6e 0x56602187030fb6 0x4a0b5c83f0fd1 0x1c820b6c00b1086) (w 0x8cc30f4171962a 0x231c57086e30b6a 0x56419c816d0e7a 0x2c27b87030066)))) (q (q (q (w 0x1e0c009850f13b2 0x1e7c00541598086 0x2c0b5816d8086 0x23f43cb416b8086) (w 0x3b43db816d0aa6 0x2c128816b0fa2 0x564021850f13b2 0xa628780288017)) (q (w 0x8a4005892d0e3d 0x10c4d6800a8087 0x3b623482b68087 0x5c005892d0f69) (w 0x3b20acc04301a2 0x2b4076c52515f6 0x1a6c3ce82cd0ce6 0x94c056416b8ed6))) (q (q (w 0x1c043ec898302d6 0x10c0fb82170fd6 0x4c05f8159054a 0x17c429240ad8016) (w 0x1f0c03483d882d7 0x5ac33985c7059a 0x1dac34d879d0e02 0x2fc15280ad0fd6)) (q (w 0x10c06882170016 0x28a056c1590026 0x26e4370863f011e 0x1f843fd84650466) (w 0x260c38087b50fb2 0x7dc10b80bf054a 0x10c06880170026 0xd8c056853f123e))))))) (q (q (q (q (q (q (w 0x2b429f89e10016 0x204c0fc40438016 0x1d62051c50f002e 0x28c3d787ad1802) (w 0x2b602182170026 0xf6287803d0f71 0xf405180ad0e61 0xfc02182170026)) (q (w 0xf6021850f04a2 0x9442a88453158a 0x28e005850f0086 0xf4005835d09cd) (w 0x23c4c7403d8146 0x29dc10a40a3966e 0x5661e482dc815b 0x9444bd80730051))) (q (q (w 0xf4021822d0a1e 0xf42298b3e8053 0x14f459f40438016 0xd7401e804309c6) (w 0x4a014c00b0052 0x2f2014c029078e 0x2dcc011403d9176 0xa400984ed0246)) (q (w 0xa43db80290fde 0x10e014809c8047 0x1cf406883ff0e05 0x1a743b680130046) (w 0x1f6c3db87ef0f42 0x276c37640238052 0xa43db80230052 0x1ce22782d28047)))) (q (q (q (w 0x1db44e080e51401 0x1cc39e87a10d3a 0x4c014800b0fd2 0x1fa204ec0290e06) (w 0x1ce014800b00e6 0x1e8434e876d009d 0x10ac37180210fd2 0x4c04b80d10052)) (q (w 0x274039873d0e06 0xe64168404f8052 0x8c02787b680e7 0x1bb2027c0290fde) (w 0x8402787d11026 0x1fbc00987b70046 0x25fc12b40238052 0xa43908229009f))) (q (q (w 0x19cc076409d8046 0x1db400988c7059a 0x86c3ed87a10d3a 0x1c0a072c0290e7a) (w 0x2c437180e50052 0x1c84005802306ae 0x39601487ef013a 0x94c058c0b10dc5)) (q (w 0x2c0118357118e 0x27439e87210436 0x39401480130fde 0x3b402c80b081db) (w 0x2c011835701ca 0x1fbc04e873d0e42 0x1db434e87a10fb6 0x1cba02cc0290026))))) (q (q (q (q (w 0x164145872111ca 0x16600580290046 0x19cc3188169157d 0xe45ee89c9003e) (w 0x1c06d815b00ce 0x13400281010206 0x8bc0218b9f050e 0x9243718383183a)) (q (w 0x27c600885d0496 0x2fc12887c5079e 0x86c09984ed0016 0x1c8401180590fa2) (w 0x1e843f7809d0e7a 0xa4009876d0d3a 0x2982003c0290fb6 0x19cc33f85250292))) (q (q (w 0xe541c38703059a 0x1f141e7809f10ba 0x13b43d0869d0eda 0x4c02c87d10266) (w 0x1fbc0038021081a 0x1e04e80290e7a 0x8e04888f504b5 0x8cc5398be911a9)) (q (w 0x1fa448580068087 0x2764ec86ec80b3 0x1c287822d107e 0x27e01487b70fd2) (w 0x1eda021c5430085 0x1b8c2e288f705da 0x94428780d90086 0x1fa404f873d01a2)))) (q (q (q (w 0x4c01480070f6e 0x10c04c88ea8087 0x1cf406880d90afe 0x4c2878251013e) (w 0xa43db87e9000e 0x16601480588087 0x3a45dd80d516f5 0x4242ce83830746)) (q (w 0x16439e88eb0b8a 0x85c631828902d2 0x150c194883f0982 0x10c227800708f2) (w 0x244092800b0fd2 0x27401487b70026 0x2e01487b70a1e 0x1b8c04e83b70211))) (q (q (w 0x10c003850f0016 0x2e01487b70fd2 0x5c4014879f000d 0xa4005800709ee) (w 0x4e04d8a428017 0x22f2014caa1083d 0x13b43d2404383da 0x1364475405993da)) (q (w 0x27627889068133 0x21b204fc0bf0179 0x148a058ca6b0eb2 0x1a4c43440bd96a2) (w 0x1d641e340d98ec6 0x3b610b886c81cb 0x21ba084c9ab15e5 0x526291812386fe)))))) (q (q (q (q (q (w 0xad20b5c381041d 0x1854044816d8b02 0x6e00d87c882e3 0x148c29083e10961) (w 0xd3c3c641818a6e 0x1c820c4c305030f 0x10dc00d419b8f1e 0x1e1c3f384e50fbe)) (q (w 0x5f446c854715ae 0x194437c401b925a 0x1e3406c417d8e66 0x6760838a8e81b3) (w 0x23044d480990681 0x25c339866d0b8e 0x1cf45d287d08353 0x14cc4cf8336837b))) (q (q (w 0x73e058873d0672 0x27320f6c0b10e65 0x11ec26581db104e 0x1de4019843d089a) (w 0x2fc00a86f902fa 0x12843e082a70672 0x12744cf82df0646 0x27a00ac5370a42)) (q (w 0x14dc04fc52307c2 0x10f40e4817082fb 0x1f84255829d1062 0x218c0b8c79d0d36) (w 0xce41548033071e 0xf24380853307d2 0x226a0fcc2d70f86 0x287c4c1811b0396)))) (q (q (q (w 0xd8c526831d0806 0x148405881f90f02 0xe2c1c180d1033a 0x1c040168ad50732) (w 0x1f0c29985230792 0x7e60e780970436 0x18642f985c700d1 0x1f840b8883108ae)) (q (w 0xcc3ce876b0d36 0xff20b8c7c31262 0x7240e5889b0236 0xd8c5268a1f1306) (w 0xb40fc81710f02 0xe0c1c583990e02 0x1f0c1e4819d15aa 0x14cc4cf85230a42))) (q (q (w 0xfa4058817d0fd2 0x73c10d809701a2 0x5c608380c2805b 0x11840e4c3810429) (w 0x676086819c839f 0x7e662589bf139d 0x2772104c3070311 0x135427d834108ca)) (q (w 0x1fdc3ff880f1352 0x90656a8383012e 0x1134229812b0ef5 0x7b45d287bc8257) (w 0x137c2b641ed805a 0x128403b87390c4e 0x14c429185210792 0xb439a81ed0e7a))))) (q (q (q (q (w 0x7b6058873b0162 0x8bc02d8be907c9 0xe6c36d8719117a 0x2e94291821b15aa) (w 0x6f4504802d03da 0xb40f68ba50162 0x16e5f48ba8805b 0x1c920f6c00b0f91)) (q (w 0x2b541cd86e71822 0x94427b8889017e 0x2c01680b10e82 0x2fc42087c6805b) (w 0x148a058c733005a 0x2fba124c52914da 0x22cc391424b8a5a 0x1cfc05f8115005a))) (q (q (w 0xf245474253805a 0x9145f742558a46 0x9ae1be833684af 0xb7a136c3bf05bd) (w 0x141c1d5826f88ba 0x91429089d71812 0x30241378506848b 0x9be29085091326)) (q (w 0x1c2213ac5b11871 0xe0c4e285050916 0x1ffc39c833f094e 0xbb4547858d09be) (w 0x9d436581250122 0x14a429183c9133e 0x9d60588253120a 0x9ee12989050b99)))) (q (q (q (w 0x2cac39c84df151d 0x9ec36580910e76 0xf2413a87350266 0x94c48285290a46) (w 0x16c412540b18162 0x2414058873c8497 0xb43e340b184a6 0x5660ac852284a7)) (q (w 0x95213ac02d0fdd 0x9d43f580d10a62 0x2c404b8253005a 0x20c4019851884ab) (w 0xed452b87850e0a 0x12742508a130fca 0x148c29083c90fd6 0x1b943e985ab133e))) (q (q (w 0x95408d81250266 0x94c01682750016 0x30a129c0b1012e 0x93a061c0b1012e) (w 0x97c04c81cb0b92 0x1ffc2e989a90682 0x30c2c6858f0fee 0x3440ce81f90016)) (q (w 0x1db405887c5012e 0x30e32f81808133 0x86405f803d0dc5 0x2660588099042e) (w 0x94c3e8852d013d 0x107204cc0990266 0xfba04fc895090a 0x2fc12440b18c52)))))))) (q (q (q (q (q (q (q (w 0x2ea204cc09904a6 0x2640f6418197ce 0x49404880e883db 0xb442187f2849f) (w 0x1fc2129c0990016 0x141a12ac00b0132 0x14f45b542758466 0xb404c87f304ea)) (q (w 0x60213ac2550016 0x8cc2848c090756 0x1b9c13a802d0fe6 0xf20c0c0990016) (w 0x2fc13a81810a06 0x2c373802d0fe6 0x1c412f403d8132 0x174431483cb0b3e))) (q (q (w 0x221c4a3819d0c1a 0x1d044bd8bf50f4e 0x2c04c87a90d42 0xe4c048812503da) (w 0x2c01685ab04a6 0x93a038c03d04aa 0x2fd4306859f091e 0xb43f985090706)) (q (w 0x94c3a08071007a 0x1c9201ec0990016 0x26401687f30462 0xb62d6803d0016) (w 0xdb201ec81509f5 0x2c02038c4e708a6 0x1cc27d409988a6 0x134c202840b09fa)))) (q (q (q (w 0x5f43f44073813a 0xad4139808882fb 0x2741ed40898566 0x179c307880f1062) (w 0x1ccc14e80890bca 0x4840ee85630c4a 0x2c12d8259144e 0x1a2439683e9005a)) (q (w 0x24b4395843d0066 0xa7426f890e8113 0x226496872b0112 0x1ce204ec4471601) (w 0x22637587330112 0x560be809d002a 0x10c431081a900e5 0xa7441881cd07b6))) (q (q (w 0x25c0fc86ff0b6e 0x190c56a838b01a2 0x25c00589e30c22 0x96c097812104b2) (w 0x24aa039c58d005a 0x1da4377843d0066 0x16940ee81768303 0x9e40af855715b2)) (q (w 0x23447589a90dea 0x1cc3fb87ff14ea 0x964068809703f2 0xb412d812f0242) (w 0x1854019816c80e7 0x1e6410486f3087a 0x6040398303060a 0x1134061407381a2))))) (q (q (q (q (w 0x2bec27d877d08ca 0xfec43481a909de 0x1d743b986f103ba 0x48409781db00e6) (w 0xfa4016825b04b2 0xe2c068809703f2 0x2f2039cad50732 0x5403985cf0c1e)) (q (w 0x274496808901a2 0x31200ac17d0a66 0x77450f40738b1a 0x75c5bf40898e02) (w 0x2fc29081cf0956 0x5f400a85330672 0x218c044408d81ca 0x2b541c583990a66))) (q (q (w 0xb412d812104b2 0x2260be80150e76 0x25cc311804d0481 0x203c27d84651376) (w 0x26a426a88eb02d2 0x12a403283250fee 0x129c29083e105be 0x2242e88523133e)) (q (w 0x14cc00a873b011a 0x30c200ac0e502fa 0x1dc1e485230a62 0x4cc12d85d70c5e) (w 0xb419c80bf0e6a 0x4ac5804077837a 0xce403b8ba50df6 0x2fc00a8c31037a)))) (q (q (q (w 0x23aa00ac0e50672 0x1c8c1708135127e 0x1c141fa844d0066 0x2743c287e50672) (w 0x1fac3f787c7125a 0x22943e940778e7e 0x39400a873f00ee 0x302c1414015805a)) (q (w 0x1b8c29689f90d92 0x1de00a852d04ae 0x14a4390833d10b5 0x1f62044c015048a) (w 0x23650288d308de 0x142460489930785 0x14a400a8339045a 0x5403b80890dc6))) (q (q (w 0x1b2c125801480ef 0x22a400a408980ee 0x18bc0ac80770d96 0x1cd4099825b0bae) (w 0x22603b802d0112 0x1dc04485290e79 0x2b3c37d4077802a 0x9ba044c7cb0ef6)) (q (w 0xeac26140bd8466 0x31605e80148187 0x2fc06282490dc5 0x22943e840c5802a) (w 0x1dc06285290a5a 0x8a00ac02d002a 0x5600a8125005a 0x74a011cb5300c9)))))) (q (q (q (q (q (w 0x151c19c892d15ae 0x54005801b0e82 0x1c603884e48037 0x26f40428b750dcd) (w 0x1fcc2e887ff1626 0x2fc038853d04b6 0x1f54099802d0672 0xb600a800b0036)) (q (w 0x1fcc392853d190d 0xb43a08ba500e3 0x2c3f8801b0faa 0x5400587ed002a) (w 0x14ac44040158b5a 0xb64cb84228037 0x2be203bc1751649 0x2f2062c5f309e2))) (q (q (w 0x30ac4bc40bd8a52 0x6fc01840e588f2 0x48600a86f68063 0x23c1cb8bfd0161) (w 0x4ae2458a5e8163 0x219a097c3a91789 0x2c437d41598a62 0x11342918c370792)) (q (w 0x1b1c38081250a62 0x2cc20486eb1822 0x48438186e9017e 0x8a433740b18e0a) (w 0xa742028a988167 0x124c25086ff185e 0x148c29086f10792 0x344380853115b6)))) (q (q (q (w 0x2c437e80b30dd6 0x48438186e90df2 0x11dc1d389e88163 0x14a460585070a12) (w 0x1c0c05886f70462 0x31a058c0150dd2 0x190421740b3820e 0x3ee08a80fa820f)) (q (w 0x1b1205ac0190169 0x45600587bb002a 0x2e7a090c4511219 0x2c43604125983a) (w 0x5b6087810282bf 0x5de1178975145d 0x5f60d381e90389 0x1a9a0c0cc1d1339))) (q (q (w 0x109c5db419d983a 0x13bc23384f88353 0x7362cb870a837b 0x7120e7c75f00c1) (w 0x27542fb84710086 0x10c1dd81288087 0x10e0028049025e 0xfc4a18125183a)) (q (w 0x14f410b80ed0e4e 0x10a076c531039e 0x73c60e822f024a 0x2924393803f0a62) (w 0x2d7c5b0870b0a62 0x6ac42e40438eaa 0x1b34093839709da 0x2d8438580ed0086))))) (q (q (q (q (w 0x73c3558b631646 0x10e5af87550a62 0x139201fc03f0eb5 0x1d5422980ed8086) (w 0x4a6315883c824b 0x101421d8b871371 0x45c10741ab81a2 0x8520e7c0230a46)) (q (w 0x219a0d7c20f035e 0x1d52072c44d01ca 0xfac15a41d3916a 0x75e30885e7069e) (w 0x10f43d585a70331 0x2e2a0fcc03303db 0x74c3a9874d1886 0x1d54076844d0ea2))) (q (q (w 0xfa076c1250e8a 0x3b201fc53f0a52 0x135c0cf40438086 0x852076c1f106d6) (w 0xa1c16f41258246 0x1eac4048ba2833f 0x7c622988a083a7 0x12f2104c0430ead)) (q (w 0x1dc56f422d810e 0x90608580ea80ef 0x150429f88b100c1 0x8bc0bb80fe848b) (w 0x93e024828e8497 0x94e096821904bd 0x1d4a12ac2290e39 0x21b212bc7e70016)))) (q (q (q (w 0x105c282425584aa 0x4a6460812884b3 0x104a0f3c1e704c5 0x1f9a12dc71d0092) (w 0x20e43d986ed0036 0x86436f871d0902 0x1ce4068821713e2 0x12fa00dc25104aa)) (q (w 0xfa41f2425f8466 0x9ce56b87d684df 0x14c412f89630159 0xfa400587e70fc6) (w 0x2b65db822f01ee 0x3de3f3853103e1 0x95439c8af504e5 0x14c405688a90fca))) (q (q (w 0x1af407b877f0fce 0x1f8c00587b3002a 0x2b637f83e90036 0x40c17f807b039d) (w 0x8bc1dd84830522 0x96c002882f015e 0x2b438e8531183a 0x2b63f1800b0fce)) (q (w 0x1f8c0058c410fcd 0x1bfc564877e81ef 0x1af407b87d703e2 0x95439c809b002a) (w 0x1f8c00587e70a62 0x2b436f83e90036 0x73e01980e681ef 0x5cc0e7880d0d79))))))) (q (q (q (q (q (q (w 0x1b7c09682550e72 0x1bfc56d877f015a 0x1f9c29880f70f66 0xfa400d87e30016) (w 0x23c49e80c884b7 0x1f9435e83970066 0x1f5c0ac80e506c2 0x2b6c3bf86ff04b6)) (q (w 0x1b7c09680f70f66 0x2c3f38531015a 0x95439c801b0fc6 0x15243f1401b87d2) (w 0x1c740f58262815b 0x712064c01b0ea6 0x28bc0bb81a101e2 0x28e10f80a281cb))) (q (q (w 0x1d4c06482230e39 0x89424840c98036 0x9940f38a2e81ef 0x51c1344159844a) (w 0x1d4c05680c883cf 0x914284401b8036 0x6c3f040ad8462 0x89c2a085088037)) (q (w 0x3be07781768193 0x2eda112c54109cd 0x8ec4a042458446 0x97e11e8bae84b7) (w 0x1c72134c07f00c9 0x22e421942738cba 0x1eca13ac23d0cba 0x2a443d9427997a6)))) (q (q (q (w 0x95a13dc753002a 0x6c3e6854b0a66 0x95c13d86bc84af 0x1f5a13dc01b0f9a) (w 0x95439c8acf11de 0x1dfc35e827b0fc2 0x9ec00d87cd04f2 0x95449687e084ab)) (q (w 0x95637f801b0f9a 0x92a0b6c16d0201 0x6060c082e901b6 0x492125c2550fc5) (w 0x95c3f3852303aa 0x92c1d287e30016 0x49638e801b0f9a 0x4943a9815504e5))) (q (q (w 0x6e00d87cd0496 0x6a049c09314f1 0x111c00d412590c6 0x92e220801a82ab) (w 0x6a12ac427054d 0x10d400d42578942 0x64e213819284e7 0x6a13cc4450035)) (q (w 0x110c00d427b8896 0xa1621384548507 0x6a143c49b0035 0x64400d418f831e) (w 0xa26471801a8323 0x6a146c96d0035 0x287400d428f9376 0xa6e46d801a8533))))) (q (q (q (q (w 0x6a150caf10035 0x282c00d42a59122 0xaa6256801a854f 0x752158cbc30035) (w 0x259400d41d5884e 0xade5ec801a8567 0x6a15dc4271689 0xab400d42cd90f6)) (q (w 0xb4e48f801a855b 0x6a16cc8dd0035 0x22d400d409d813a 0x4c621381308037) (w 0x2f8a122c4270489 0x7ec04984f102de 0x8b445f84fd0a02 0x23c546409395f6))) (q (q (w 0x152427082a885b7 0xf4c4f783ee8553 0xb861488c2285bb 0x71c0d081b500c9) (w 0x36c07982e90382 0x8bc17982fb0092 0xb8e141842081e7 0xbb617d837b140d)) (q (w 0x29dc0db81b304c1 0x2a605481b388be 0xd343f483610365 0xbe424640a98152) (w 0xbb405441b3852a 0x2a63aa845f0366 0x6ce22f848b14ed 0x2a40d98335140d)))) (q (q (q (w 0x1c7a054c20d08be 0x6ce10f86e1183a 0x139a054c0a910e9 0x4fc17442959646) (w 0x12177c26504c6 0xf3c3e142f9909e 0x31e53780c68603 0x121a185c02f1265)) (q (w 0x8c42aa88b108ee 0x1f4c2d587d50e32 0x1d3c12f8718861f 0x121c06443118016) (w 0x2d64005874f0622 0xc3e3e9830f0016 0x2e6438c823d05dd 0x322188c7d30e9e))) (q (q (w 0xda416943178706 0x22c4061850685a7 0x30e38c8247077e 0x1dec123c369150d) (w 0x101421d841504ee 0x141218dc1730d72 0x10fc20c84650b12 0xc6c169877b04ee)) (q (w 0x17142e188171006 0x5c3ea81730026 0x26c00a86b901a2 0xb4c06587ca85a7) (w 0x1c6406186db0df6 0x34418880170faa 0x30e18787af0fa6 0x30c40080170b55)))))) (q (q (q (q (q (w 0x3443e9830f0f5e 0x8cc41c40c38fa2 0x14245f384868197 0x1cd2113c2270d66) (w 0x269c119c0c317ee 0x1cd43e98243040e 0x1ebc00a86b90186 0x216c38c42438e32)) (q (w 0xb4e06187350fa6 0x1c6416988931889 0xb4e06187350fa6 0x8cc10542438486) (w 0x1d3c11c87191126 0x1f4c06187350486 0x12bc07089668417 0x30c39a82430e9e))) (q (q (w 0x1c6410582d30fa6 0x8ac4e180c68187 0x5543e740e18e9e 0x1f5429887ce8417) (w 0x8ae5a3874f0016 0x139a105c20b09ca 0x8d402742339412 0x1f54005874f0e32)) (q (w 0x88412e404f8466 0x2e0c01980e10473 0x82c1ae877b053a 0x13e37d804f0f7a) (w 0x14840b281ad12bd 0x386102820d04c6 0x1c620b2c2350e31 0x543a781651482)))) (q (q (q (w 0x1d3c473804f0f5e 0x13e02787af002a 0x81a0b2c22b0035 0x13c35c864f014e) (w 0x144d38718809f 0xa6a027c64f009e 0x88413140a782a2 0xb3460682a082a3)) (q (w 0x8d611182628417 0x2b5c3bd8ac90f95 0x1f4437d822b03e2 0x30e04d80c3043e) (w 0x1f4400a88ed0e9d 0x90e3d780c30d72 0x90c229844d0111 0x1ebc06186b90fa2))) (q (q (w 0xd601a81988113 0x2502044c0890d15 0x293c36d87d10456 0x1ebc35c80150e9e) (w 0x79a061c7190112 0x1b6c38c81eb149e 0x6a415241e78456 0x3440f38061045e)) (q (w 0x1c64027822b0e6a 0x1f4406180890db6 0x30e0d681e88113 0x30e06180e504c1) (w 0x1f42044c0890f9d 0x7b43de41ad8aea 0x1f2c027873502e6 0x1dec37d80330fa2))))) (q (q (q (q (w 0x2240d6880d0d72 0x2b5c3e8404f8fa2 0x1f42027c7cf009e 0x1f42027c04f0456) (w 0x13e02787cf02ca 0x2260b9821f01cd 0x5b2073c22305dd 0x2834002815b0092)) (q (w 0x2d3a0b2c22f183a 0x2b6c3f6416d82e2 0x5920b8c00b0fe2 0x4c416f896f130a) (w 0x1240978617034e 0x1c9460e822f000a 0x24643f6808503b6 0x1b9c3cd8889124a))) (q (q (w 0x4cc0b9803315c2 0x1b140b887870872 0x13c0688061022a 0x2c38382090016) (w 0x2c38341318412 0x222443286e6835b 0x2ea20f3c2170432 0xee41d3834b11ae)) (q (w 0x1fb43a488df089a 0x8220f4c00b0fe2 0x17a4533422b835a 0x4341b942438ba6) (w 0x72c26585610626 0x2bbc58b8a1103b6 0x4cc09a80690486 0x4d6019843d053a)))) (q (q (q (w 0x1ea409a847d0e49 0x1f2438387710d42 0x7a43f987ed089a 0x1e1c09887df03ce) (w 0x45402786c502e2 0x2c3f880d100c2 0xe541f941318412 0x1a43834135862a)) (q (w 0x1a843d4804f018a 0x82400586c50ee2 0x1c1a0b8c0d100c2 0x1f7c40e81691506) (w 0x18bc09a817115f6 0x17442eb87f7101e 0x1c940278133162e 0x1fc409884f70aa2))) (q (q (w 0x2c06880610d8a 0x239440e41e98412 0x90e104800b0fe2 0x9761cb808f1321) (w 0x1f7c21c846701d9 0x13dc2a887250486 0xb4e104800b0262 0x14403683dd0615)) (q (w 0x1dc2dd862103c2 0x17a431781cb045a 0x19b4338803d0b8e 0x2bec0b984670ce6) (w 0x13bc16781330872 0xf440e87de807b 0x1dc435082d302d2 0x13dc2a88725009e))))))))) (q (q (q (q (q (q (q (q (w 0x18436287f10262 0x7a4104800b01a2 0xa743fb81d6807b 0xe1c3fe87c9045a) (w 0x1ea4068802f172a 0x4cc09a87710d42 0x2cb45388a10805f 0x20c2e240518396)) (q (w 0x176c116808701ae 0x16ec2dc86310ab6 0x4d401781e10b6e 0x4cc3b886a10f52) (w 0x24c1ca8170805f 0x18cc31485c7101e 0x5bc0ba8051005e 0x1f7c21c840502e6))) (q (q (w 0x1ea40278169103a 0x154439287710d42 0x1b143f8813109ee 0x82400580d100c2) (w 0x592017c03d03d2 0xb7c1dd82ff064e 0x165430b801d034e 0x8bc0028049025e)) (q (w 0x24943738085183a 0x11941158033039e 0x13c099843901da 0x4c427b85510e4a) (w 0x34403081150d8a 0x7a40ed82090016 0x1c9412187df005e 0x82400584f70aa2)))) (q (q (q (w 0x27dc3f9401d8262 0x82400e800b0fe2 0x10ec076401d8262 0x47c08a402f82e6) (w 0x743c380d100c2 0x76104800b0fe2 0x32c1df847700b5 0x222401ecb650dce)) (q (w 0x7410b821b0432 0x45400587f10262 0x7606880610412 0x864444803d03cd) (w 0x2c3f882170436 0x3440308209022a 0x1fcc15987ec807b 0x74104800b0fe2))) (q (q (w 0x82419a811480a3 0x1c92036c0d100c2 0xa0c0df841d0912 0x2c3f640839752) (w 0x21455c40938412 0x9404489250dce 0xd740cf831f0582 0x62a012c1731752)) (q (w 0x13447c832705c2 0x76c0b28c1d045e 0xeec04284650e4a 0x1b9c49280ed1232) (w 0x1e1c0e78033087e 0x4cc3838173004a 0x20c3ef8ba9007a 0x1b140fb805100da))))) (q (q (q (q (w 0x13c0688061022a 0x1fc400e809302aa 0x1fb2012c2090016 0x13dc300403d82aa) (w 0x1fc400e8051007a 0xb62036c2090016 0x9401e806d186a 0x2c08a87f1003a)) (q (w 0x7606880610412 0x9618283090851 0x1c54387853115b5 0x7201ec7210e3e) (w 0x1d1a036c5410a52 0x22a406486d3025a 0xc0c1f689f50706 0x1e941f4806d060e))) (q (q (w 0x3440c340838f42 0x189c3078307060a 0x3243a340838106 0x2261d787a10016) (w 0xebc29f816104b1 0x1e540d586f28127 0x1ea428284650126 0x13c29f83af0112)) (q (w 0x1e9418483050106 0x139c3d040838f42 0x10f44a882b48113 0xc1c18283030066) (w 0x1dcc3c686f30127 0x1ea412386b08197 0x247200bc017002a 0xc5c5fa40d78a82)))) (q (q (q (w 0x5c3a380d70d62 0x62430887ff0f42 0x10ba00bc0d1060e 0x161400b8773087a) (w 0xc1406881890c2a 0x9200bc3070612 0x1bca06bc4050872 0x1e940418789002e)) (q (w 0x1ea40058746802f 0x20e3d085330a96 0x1e8406883630195 0x22635880830112) (w 0xe4404b8a970f19 0x32e183830501a2 0x1e8408fc4530f39 0x2b140658788825f))) (q (q (w 0x22402787a1025e 0x1792044c0170d62 0x10f401982b5020e 0x34437980890ee6) (w 0x1ac418483050606 0x4bc29884ea8113 0x1e7404487a106d2 0x41e29a88a08197)) (q (w 0x18445085490f39 0x1e8406883e90196 0x2faa030c12f0112 0x4bc030804f0106) (w 0x2b92030c0890f42 0x32e3c6804f0722 0xc0c1b083670f12 0x3442748307060a)))))) (q (q (q (q (q (w 0x4be3d08089002e 0xc1418183670195 0x1e22065c4e7060e 0x190c4068637136a) (w 0x101406b81730a62 0x2240688795050a 0x1e840308773087a 0x11343ce4089825e)) (q (w 0x2263d0812f0112 0x34432284f700b1 0x1dcc21e8309060a 0x2243d4801700c2) (w 0x211402c40178de6 0x288429a86270f52 0x13dc00a83910e8e 0x1d1a030c083009e))) (q (q (w 0x4cc044c7a90a6a 0x189c33d89f500b2 0x20c027860f106a 0x139429f805081af) (w 0x1c42028cb551236 0x4be10f86d304b6 0x4bc0278a470f19 0x2c3a385490bd6)) (q (w 0x217c3c4809d0f52 0x4be00b879d02aa 0x20343c48aeb0f19 0xa0c03687730f2a) (w 0x1444a6843704f6 0xc0c068812f0f4a 0x14600b8307060a 0x5c097c1550f39)))) (q (q (q (w 0x4c61b1804e802f 0xd3a00bc01709c9 0xc143c680d781ae 0x5c041806d060e) (w 0x5e06880510d62 0x150c00e40518f42 0xd5c027401d8a56 0x20e29f804e80db)) (q (w 0x13a0a7c14f009d 0x14ec027416186b2 0x5be2a5804e82cb 0x13a0b8c543009d) (w 0xebc027417586ce 0x62e1ad804e8313 0x13a0cfc547009d 0x53402741a78a9a))) (q (q (w 0x6ae1d8804e829b 0x13a0dfc537009d 0xed402741cb8766 0x75e1d6804e839f) (w 0x13a0edc323009d 0xf8402741e187be 0x7a6194804e83cf 0x13a115c32b009d)) (q (w 0xe8c027422d86ca 0x50e0a1804e8487 0x13a0a0c141009d 0x55c027413d827a) (w 0x54e0a9804e82af 0x13a123c403009d 0x1004027425987f2 0x96e1f48330809f))))) (q (q (q (q (w 0xdb2142c3e90665 0xfa41e042b587d2 0x56e1f4815a859f 0x1542169c3e90a9d) (w 0x151400e42d987d2 0xb862948124803b 0xc2070c53501c1 0x1441c2403185aa)) (q (w 0xaa629a82a885ab 0x1cb2063c4df018d 0x1e72028c05110b2 0x49450d42ef8036) (w 0x1e84159879c8613 0xc141818aea8617 0x183c418430f860e 0xc4e0ba84e68623))) (q (q (w 0x1e8421b830d0f39 0xc1c182834e861b 0x101401286490b46 0x137c18680510f2a) (w 0x139a012c78d0616 0xc2e3d0805182c2 0x28243a380070f51 0x1e01287a102de)) (q (w 0x183c0c3430b8616 0xc1c1828a210c4e 0x1e845ea879c830f 0x137404e87a8861b) (w 0x15402980d90f42 0xb2c16482c300ae 0x137c06c43158f3a 0x15c02a8053062a)))) (q (q (q (w 0xc5616582c90586 0x10dc4a9887715c9 0xc0c1b080ab10be 0x5c3968307060a) (w 0x1dcc3c683150f42 0x4ba185c30b061a 0xc543d086f30126 0x1ac418687730f1a)) (q (w 0x35c272412f8616 0x9418586b1025e 0xc1418a878d0f42 0x32c35840d7860e) (w 0x1e2401287a50126 0x137c177409381ae 0x32e06b8789061e 0x47c272412f81b2))) (q (q (w 0x541a9808885df 0x1e24266890d0d62 0x22608f82ef01ae 0x224030890d0d61) (w 0x943d282ef023e 0x61a030c0d70f12 0x1c01287a50722 0x22606b878909ca)) (q (w 0x19a459a863d1435 0x1ffc04484cd0b42 0x1c1c88a210c52 0x14c183830309ca) (w 0xb24161805700aa 0x1e9406b87890596 0x2260308773004a 0x24bc27e80851075))))))) (q (q (q (q (q (q (w 0x288431487ff101e 0x1e9406b87890722 0x133400b872d004a 0x137c0658308802f) (w 0x14c00b80070f1a 0xb24161805700aa 0x10dc03087730596 0x14c09740178112)) (q (w 0xb24161805700aa 0x10dc03087730596 0x24c06c40898112 0xb0c02b805500a6) (w 0x1843b982cb0592 0x14c0448309002e 0xb24161805700aa 0x1e72029c6f30596))) (q (q (w 0x211402c87a90a62 0x1c1c88a210c4e 0x943d2801700a6 0x1e3d080d70f12) (w 0x5e35380150e15 0x91a012c541007d 0x30943db403f83b6 0x15600385ca80a7)) (q (w 0x17ca02bc0070ac1 0x1c2fc4059800e 0x22600382d080c3 0x15ca049c00710d1) (w 0x1c04540cb800e 0x35e0038b8e8117 0x4da06cc0071721 0x1c126411f800e)))) (q (q (q (w 0x4de00382e6825f 0x3120c3c0070ff9 0xde45d44007800e 0x9361108922818b) (w 0x72e12181cb05bd 0x2da151c1310545 0x640a881ef027e 0x8140ac8265040e)) (q (w 0x2de39885490442 0x23bc3d8817303d9 0x1ad43d68033016e 0x114c27240b78eee) (w 0x2de37b8549016e 0x4fe13380cd09cd 0x7ba0a8c0b70a92 0x6c05b81510176))) (q (q (w 0x4240a440b78a92 0x8a44bf8229041e 0x50c0ab80648213 0x42400587ba8287) (w 0x98c08882e88213 0x4243a5822904ca 0x45e08b826e8213 0x1eaa070c22101c1)) (q (w 0x7ba0a4c1970b4e 0x88413282630222 0x5460a680648223 0x80a084c1090e29) (w 0x2602007c00f001a 0xe4404b892909aa 0x30e11180c282af 0x88c0e181eb0fd9))))) (q (q (q (q (w 0xbec06240c38186 0x17c3f640c38186 0x3c406e81a11752 0x28340bb810f145e) (w 0x9a202fc0c30446 0x440e381a105ea 0x36c00280190382 0x16c60e804d01fe)) (q (w 0x30c0c0805f01de 0x1b9c11189890446 0x6a008c21f0e4a 0xcd454a405b8a92) (w 0x5840c4824704b2 0x2c9c554800680bf 0x1fdc31b880f03f6 0xbf2061c0ed08ce))) (q (q (w 0x141417a8725066a 0x1fcc0c4808300be 0x31613d810680bf 0x1be1f7806f07d9) (w 0x1bc1f780e3023d 0xe443018627125e 0x1a8c0ce8b9e81c7 0x1bc08f83ee81df)) (q (w 0x1b40f4824680df 0x43e0f08522820f 0x47e0a9814100c9 0x50617582e5055d) (w 0x8ca0a9c1a70fd1 0x165c392415982ea 0x1c94005870a82ef 0x1c7c39085310a92)))) (q (q (q (w 0x1a9c390880d0303 0x67627287208313 0x70639083130d4d 0x2ac456b8a9b0e35) (w 0x1c5c14e82bb0e3e 0xfac57b41c38e1e 0x147c2498aab0852 0x78654d88310792)) (q (w 0x2b5c38d8081080a 0xa740e187250e3e 0x1c3c27284370576 0x20638b84e706d2) (w 0x139404081550e3d 0x1c840c487150d4e 0x8ca040c1810382 0x1c54392818982c2))) (q (q (w 0x1c8438580170016 0x23b400bc081017e 0x14438a41c18e42 0x704229870f159e) (w 0x1c8400b816f0102 0x44438441c18e3e 0x5c0b781c10223 0x1c6a0e0c71f0e42)) (q (w 0x1c8400b81c111de 0x31a00bc6e90e3e 0x7e404040c7853a 0x1c8438f801b02e6) (w 0x1c7a0e0c70f0e2e 0x1c7a0e1c72115b6 0x70438d872115ae 0x1c7c08886e90386)))))) (q (q (q (q (q (w 0x70601980c68223 0x4cc392803d0036 0x1c7c088870b0016 0x5c04087170e42) (w 0x139a00dc6e90e2a 0x1c840ce8453056a 0x6c19c871f002e 0x5e0c08081017e)) (q (w 0xa0200dc1bf0549 0x26840f981f5001e 0xa3201ec1fb164e 0x4641374081837e) (w 0x98c0e881428223 0x13c402c414384ca 0xdfc08b418189de 0x1f603e8284822f))) (q (q (w 0x5a09ec13d02a1 0x5740004151847a 0x14c4453400180c2 0x6762aa801682bb) (w 0x70e020857700c1 0x1d020e8c2c7002d 0x152429887270016 0x8ce273873b040b)) (q (w 0x5a11ec223002d 0x5d4119426784be 0x9be245801684d3 0x101414e84df03c1) (w 0x1ccc04e8277087e 0xda41b0872b0e62 0x1cda0f0c23304d2 0x5a0f0c1e115ae)))) (q (q (q (w 0x54354423383d6 0x14c40f042698e62 0x58409981c083c3 0x78435480150e62) (w 0x7c413441c18e66 0x70437541e186ba 0x27429881e10e56 0x78611e82628383)) (q (w 0x9a629884e50972 0x139a0e0c1c10e4e 0x70639d81c10a62 0x183c3208a631061) (w 0x5a13dc4df053a 0x11741394281983a 0xabe0b78312850b 0x5c0f582050469))) (q (q (w 0x7043a0800b0e4e 0x8d639e82058e76 0x1aaa027c11f009d 0x2abc62942b5839a) (w 0xb0e00a86ba8577 0x5a163c6050c21 0x3cc07c417b82f6 0x14598801914f6)) (q (w 0x88c47c804d183a 0x2c3a8401983d6 0x2c02141eb8fbe 0x208415642238fda) (w 0xd42153c2a711be 0x13a156c0d1058e 0x2c04362404f83d2 0xb1e35f844d0016))))) (q (q (q (q (w 0xb261f783110c4d 0xb22165c47d002d 0x5a164c397025a 0x1ffc49342318462) (w 0x2c12486c485a3 0x11dc00b42498d56 0x7640b3819285cb 0x1b02173c52116fe)) (q (w 0x5a124cb990492 0x424398402d805a 0x6ce0d980048213 0x4627b80111111) (w 0xaee1c983cf0575 0x5a0d0c1a1002d 0xbae3f4854110fe 0x23c0fb89830405))) (q (q (w 0x1d54175860d0b8e 0x97c17642ef802a 0x85c28480170aaa 0xce43f4802505de) (w 0x56212fc0150eaa 0x88c00a86bf18a6 0x1faa176c7e904a2 0xbb43aa88af05d6)) (q (w 0xabe15787e885d7 0x1f0a073c0e7002d 0x2d8c5a6821f148e 0x1d5415787e901ce) (w 0x5417886be855f 0x8a6114801685db 0x3843da875505da 0x21ac47340e18fd2)))) (q (q (q (w 0x1fa407082230442 0x886117801681c3 0x5a111c23b002d 0x5fc00b41838306) (w 0x5e60bc801682ff 0x5a117c481002d 0x71c00b423b88e2 0xbb62448016838f)) (q (w 0x5a026c04d002d 0x68c00b41c5838a 0x12602480168347 0x5a177c475002d) (w 0x69400b41b98372 0x78e0f18016834b 0x5a0d8c1b1002d 0x11400b41bb8376))) (q (q (w 0x11e0238016808b 0x5a178c8bd002d 0x23ec00b42f59172 0xbf64c5801685f7) (w 0x5a181c989002d 0x197400b41e583ca 0xba61748016860b 0x5a183c657002d)) (q (w 0x17d400b43099692 0x6d60da80168617 0x5a186c945002d 0x1a3c00b430f932a) (w 0x9e01380168623 0x5a18acc11002d 0x4ac00b426d84da 0x5f60be80168257)))))))) (q (q (q (q (q (q (w 0x5a18bcbc9002d 0x93c00b40f381e6 0x9161228016849f 0x5a158c2b1002d) (w 0x9d400b40e581ca 0x2b6056801684eb 0x5a0d7c1af002d 0x146c00b431b990e)) (q (w 0xc8e2868016863b 0x5a192cb69002d 0x8a443640178032 0x139c0ba81148033) (w 0xb0c3a8432780a2 0x8a611482068587 0x5da161c2c30f61 0x4a419f41778016))) (q (q (w 0x6960d284628253 0x1a920aec13102b9 0x1abc35b86b50712 0x5d416180190382) (w 0x14c40288ad704d2 0x5cc0fc4329813a 0x5405887ad0eee 0x5d4161809d0652)) (q (w 0x2b5c0e082690086 0x14600c853100a2 0x7ec31883d7069d 0x119c01585c70b46) (w 0x19240ef81dd08d2 0x5240e981ed0c96 0xa740b980d10f56 0x14c402884e68057)))) (q (q (q (w 0x1abc00a877680a3 0x74e21e8a9e8293 0x1e415f82550519 0x57402841ed80ea) (w 0x1b0c00a87b880a3 0x18e047806282bb 0xc6a0fcc0150491 0x74c35b428d8a62)) (q (w 0x261c04a80c30c86 0x640e080d10436 0x1a9421e86ad0d02 0x148424986bb080a) (w 0x10c3578ad70d86 0xa3404c805104d2 0x4420e9c531054a 0x1442988523066a))) (q (q (w 0xafe40284148223 0x9a4021801503a5 0x86c00c81c083a7 0x5cc56b82c28383) (w 0x14c40e981090dee 0x301218dc2690222 0x310416180950186 0x4cc019843d0636)) (q (w 0x42434887610dee 0x2740e081d30d6a 0xa34088814902ba 0x14413480430a62) (w 0xf2442b40518132 0x14c415287ad0a46 0x2b5c3d880990eee 0x144298880d0a62))))) (q (q (q (q (w 0x14419c826a80a3 0x1f7a028c5310a46 0x1443e440998712 0x2de40680b6813b) (w 0x10c005880d0f75 0x196205bc051016e 0x30e0fd85bd01a2 0x2f543c3888d0f91)) (q (w 0x32c4fe410980a2 0x9dc13f80348197 0x1c2b781090f76 0x159c2e9866d15de) (w 0x16f42e187f90c82 0x3443b880bf03f6 0x11a4233843b02e6 0x15244448b61005e))) (q (q (w 0x1e028853d0fe6 0x1f2418c83cb07d9 0x61c3dd85ff04ee 0x2bbc00781090c62) (w 0x19042ec85c70c5e 0x13f433386730ce2 0x119c06887710d42 0x22245b0802f08d2)) (q (w 0x14429e87f30a92 0x3e0fa81f309aa 0xe5c3dd8b030dcd 0x1c00783830722) (w 0x7dc2a483f704e2 0x1e028853d0fe6 0x1b9c0c38281174d 0xe5c1c381f303ea)))) (q (q (q (w 0x1c466898d0186 0x1fcc017846708d2 0x1a842a4853d1112 0x10ec20280510ee2) (w 0x2643c3400782e6 0x1c0f8809d016e 0x812003c0510fbe 0x1e003800f8032)) (q (w 0x152405d81ef027d 0x1c0058043005f 0xbc0d68042800f 0x16c003c00700a2) (w 0x5dc1fb84e8806b 0x55401a805b8086 0xc4a003c051000e 0xfda003c007033e))) (q (q (w 0xbc02d40358032 0x1e0288007089a 0x113427482cb1735 0xbe0288007022a) (w 0x64102806900e1 0x1a842e887f70e0e 0x2c00386c50ee2 0x31c3e4405b80a2)) (q (w 0x1fcc02f82b30266 0x2f543c386c50066 0x1440058007022a 0x1440cf832680bf) (w 0x2cc57e809280e3 0x119c47b866d03ba 0x1fe458b8a11144e 0x4404a80ed0b8a)))))) (q (q (q (q (q (w 0x64102817300d2 0x1a84019843f00be 0x94401781eb0ee2 0x2f543c386c500e2) (w 0x1440058007022a 0x144005870700b6 0x3645f081808023 0x1a602881ac80b7)) (q (w 0x289c05981dd00ad 0x17642b58b171422 0x3a04ac05b0ce6 0x94427b80951112) (w 0x17c00587710d42 0x1c400880690066 0x2f543c3802f03d6 0x94400581150d8a))) (q (q (w 0x141a003c00700a2 0x3e11f8473011a 0x10c2a4823303c1 0x87c2634007800e) (w 0x203c03b805a8023 0x226c2e880870fee 0x24ea017c133162e 0x80a028c2fd0442)) (q (w 0x19840ca859b0ff2 0xb202dc10b0182 0x2fb4097402d82f6 0x29a02fc4f5079a) (w 0xc12034c305048a 0x8ec0be4071814e 0x3e406e80f305be 0xc944aa80050092)))) (q (q (q (w 0x1c36081470502 0xa141474077842e 0x21e15081250552 0x4c40b082a30599) (w 0x1b82046c0071412 0x78c1314095800e 0x2660a88b9d0866 0x1b8a04ec0691285)) (q (w 0x29e11b8095812a 0x1fb2059c14f0129 0x25205bc7f1000e 0x8fc13240c18612) (w 0x20e04183128187 0x252063c2230129 0x1a416c40a5814a 0xc12034c4f7000e))) (q (q (w 0x1d2a06cc095028e 0x1a405b800b01ce 0x2032034c069101a 0x2c00387b51646) (w 0x1ed2034c0b700d2 0x93415a40f3800e 0x42600580bf040a 0x2c3a58b5b01cd)) (q (w 0xd7a088c069016e 0x34400580ad0462 0x4441b080b7044a 0x45600387ea815b) (w 0x4440848069015a 0x942734069816e 0x2dc00581cd0e4e 0x89408a80690672))))) (q (q (q (q (w 0xb740714025822a 0x2ab424b860f0c4e 0xf3c14e8b1b069e 0x1a6c3e1843d148e) (w 0x2c05f87810e02 0x136c1c8800709da 0x960348025016e 0xce4012820b0fb1)) (q (w 0x2c14a8069000e 0x4843ec4025816e 0x252012c025000e 0x150400740ad912e) (w 0x2fb416e806e801f 0x3c3f584ed0722 0x183c41a86270cf6 0xa741e780951562))) (q (q (w 0x1f643e182af0416 0x8144bd869b0f02 0x2dc0058007017e 0x5d41b480690672) (w 0x3e00c8025006a 0x382012cbed00dd 0xd600380690672 0x1be0a385410185)) (q (w 0x81415780f70129 0x2c0038755006a 0x1e02061c0b700d2 0xab40d9827712d2) (w 0x51c3e18a47079e 0x1bc3f58b230722 0x2c3aa82af012a 0x19e401240e1800e)))) (q (q (w 0x1f0c16a83cf0c52 0x41407083690f02 0x1a6c3b58701017e 0x2c8c1c884ed01a2) (w 0xabc04a806f0fd6 0x96003800b0eaa 0x88c01282e904c1 0x1d541578095028e)) (w 0x814061800b000e 0x2dc034800f006a 0x1f 0x0)))))))
set_option maxRecDepth 65536 in
private def delta2 : List (Nat × Nat) := [(0,403600492662010000414735384580),(3,2040049),(5,1040449),(7,17047691417),(8,4612122914324044029977),(9,11363577191111095255069),(10,5704785945),(11,72846488418332636167274653),(12,181),(13,140203906613344),(14,141304224686133),(16,1117018610058403901),(17,1153061708513919120),(19,127558718537892),(20,8707908163812768448712),(21,1393938149488662241271176005353668292420902918),(22,125908712718499),(23,170157966931473175581238832342930385215494),(24,8892384613399527071949),(30,59156893052108737706391653046831841286),(31,77380144776890474221011040),(33,16711680064),(34,9731940485),(35,10537279629),(36,10537246853),(38,13758603405),(39,633898146086073738915277381728),(40,1671325),(41,1117009266021408789),(42,4648863258642112184326),(43,1783450743219552262),(44,1783483732595408962),(45,209532293790974516045750932889831360940995402226933780),(47,63473212966842433169690260117469134854),(48,1837526928123854914),(49,126035128817725671611801625),(50,11678236816),(53,4612122914324043997201),(54,119311307448416),(56,12953264230),(57,228700096462856),(59,1085473623604961304),(62,5192893617573557357046250717380705),(64,77077913267935373115048032),(65,139104932274272),(67,75264192591694046629757030),(68,4021867644610805334082),(69,7708078258234492957876059268947974),(70,9482747976102569623648),(73,262470491963644309505084358662),(74,1277980),(76,140754468479129),(78,1134992878272487477),(79,1153060608398893261),(81,38388006895661207014055961),(82,117108257234972),(83,106115019997212),(84,1080994216992538688),(86,1139539363417915420),(88,140192094945305),(89,106113677393948),(90,810738653106208917),(91,2080894),(92,954862088123252885),(94,140204713123997),(96,1081372),(98,9408960984412958433382),(99,12953559068),(100,139104932823233),(101,1961806815199798364684586444937758407121663479462588628996),(103,95668317429913),(104,974901),(107,262473817026188621641226010630),(108,12953264156),(111,2398355981898612973593),(114,8707732500884896358557),(115,17181450393),(118,37782916828106973583417380),(119,959350293513076760),(121,16711843924),(125,8117288054694446530700),(126,16980484325),(131,77380144776888824685133920),(135,140754602909792),(138,16913473660),(139,14966546529),(142,983017480915942727563469889542),(143,95668317397088),(144,136904567234713),(145,14966554779),(148,38386973855493776128344084),(149,139104865853658),(154,12987070831176427577376),(155,71945804071840637702660987189910020102),(158,95668317429856),(160,12101555061892621869126),(161,140750441906272),(166,88521223315552),(168,16980123837),(169,141303888748640),(171,37782916796572979628900377),(172,140204443902048),(173,7084274890716094791777),(174,1135023664531472449),(175,1148554254622400552),(178,141304358510688),(181,1736892),(182,7748573753404834224698339352584212),(183,141303955857504),(184,141304224686176),(188,12148056227),(189,15369281699),(191,12148056197),(193,15369281669),(194,125906229338245),(196,140204444393568),(197,119311307055200),(199,1335398),(200,1433702),(201,11678269543),(205,136355348521178),(206,17181941996),(208,1433771),(209,1400995),(210,130857723322531),(211,141303418986592),(212,1540199),(213,121510330343520),(215,1450138),(216,11879669901),(218,7674768866606102749317),(219,1319064),(220,15906349227),(221,15906201741),(222,1711436585059000412),(223,141304358903904),(225,32039854976030797486727172),(226,1062952877965000844),(227,1062952877964951692),(228,1736874),(229,139103926198368),(231,121509793472608),(232,14497259677),(234,1400935),(235,121510330736736),(237,132505178579040),(242,16174686366),(243,140202699120736),(244,132505178546272),(246,5192928280801204066394186102087825),(252,139098422157377),(255,139104396091610),(256,309514329408723493776458547220),(258,16711581748),(260,1572928),(265,1117002665797935145),(272,1548445),(275,140754468643009),(276,1482900),(277,114912455172192),(278,119310501748832),(279,16980517101),(280,2072765),(281,16174817457),(282,1474612),(284,14295769269),(285,16175177963),(286,1581245),(288,703177749932507119473033191436),(289,139103053766752),(290,1581159),(291,9445723876418527690848),(292,16979787800),(293,132506789388390),(295,8117526762517664342149),(297,11806353092075653038109),(298,1630311),(299,140203907735654),(300,9445732885817342951520),(301,1080978823225868385),(302,309521885637781910331379130393),(303,103070261255559077546926105),(307,140754468823233),(310,139103926173853),(311,16980484301),(313,130857454583910),(314,16980123801),(316,128108474212454),(317,1022615853110487351918401871945),(320,1335453),(321,136904835899494),(323,132507192090726),(324,1031441426146426982),(329,69218567076679453313663109),(331,136897721016344),(332,1062975419631042662),(333,10268835942),(335,36264736058833528279646934576625990238353223630852),(336,136904567357542),(338,140754603090022),(339,77380587593333732640620646),(340,77682671442750254937022566),(341,7140254967139149950700523096711237),(343,8855126252857112043549),(344,16175161446),(347,1081446),(349,38386973832974676332380189),(351,11400556267445663858724),(354,3925104035998024075335354814004311411514277894),(355,1121522211497713688),(356,309516143240291881924310867997),(357,16175177957),(359,9298154428528259072097),(360,1878056576125411405),(361,9482770506747171700833),(365,1261061225534693401),(367,15705260236),(368,1148557009912373350),(369,1121522214451314790),(370,16980484331),(371,140754602360935),(372,12953460894),(373,12544866959932850085917),(374,15906676941),(375,15906726117),(376,1286288),(378,1540271),(380,7969952795634336735377),(381,1139547610761887937),(382,1925277),(384,131949918953567),(385,1925308),(387,8744639490483469484165),(388,1286276),(389,125908377247907),(390,127558718431365),(391,120956816400532),(392,16980476124),(394,1286296),(395,1286298),(398,129757741752453),(401,139102986543292),(426,1139539363417989308),(442,15237560095721850101786),(448,1736859),(482,15705219276),(483,1540121),(575,16979828890),(611,4612122914324513988633),(612,871568125264472594461370318935),(616,563003285439946781),(684,4686035995258887045140),(691,3481897),(699,3350797),(702,1116992224263053340),(711,3449113),(718,3514653),(739,3547445),(748,3547457),(750,1711436583984922653),(773,1391662868097171476),(775,3383639),(790,2892105),(791,3514721),(796,3449189),(803,14698422429),(806,1878056575655157765),(813,72845197015620544632070284),(816,85838345315541998721253396),(965,9298212976966775767068),(971,1139547060871864533),(1020,3449141),(1023,3416405),(1030,140754200207513),(1031,3416445),(1035,3514709),(1037,11363649245956354228265),(1062,11806479210458210877469),(1065,1540259),(1066,139101174407316),(1071,136904768659609),(1089,139101174407332),(1091,229254349103124),(1101,19647258416743740181053460),(1102,136355617022170),(1103,9298212967625222496380),(1109,12617785503),(1119,1711436584052031539),(1120,3449173),(1122,37783433354953238614933524),(1123,1117018063993380901),(1124,139104865853653),(1125,16980090908),(1126,37178306330818128495681572),(1128,534852968530387177594783252633),(1131,1085496718383685828),(1136,140754603090155),(1139,12953493668),(1144,14295580828),(1151,10330505466592283009044),(1152,1153058409174081689),(1153,84628386370166254490329113),(1191,1153060609002799309),(1194,89070979195029),(1200,1531277205727518740),(1256,31435797935126603150729241),(1269,6936691930377474965644),(1283,131957100593356),(1284,141304358969440),(1288,11806353092076257116185),(1299,11806208974137992618001),(1301,72539460291987127899766800),(1306,10920972448372451778596),(1315,4686035998007800537148),(1358,1153060607526346940),(1383,3726625148993387438105),(1392,2398315440155648008200),(1396,1148554808472903833),(1399,11806353092076122742801),(1402,309515538777341534515623272489),(1405,1711436585059000380),(1406,1711436584387829820),(1419,11806353092076122800153),(1420,905319193217540233),(1427,881506399096678750456002289700),(1432,13221798050),(1438,954846687443263509),(1446,141303955857534),(1457,141303955292224),(1487,117108861280405),(1501,136355147104460),(1504,3579051189256885518365),(1520,14020088501504527933500),(1524,14698381469),(1526,14093884496544902397999),(1529,1531274456545304595),(1534,15385147558008749203476),(1537,141303888199776),(1540,140754468577468),(1542,136903761911961),(1545,1080989268317118505),(1577,1531277205324603421)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready2 : fits4 (runProg 6 (evenMask 217) (bank1,get4 bank1 0) prog2).1 delta2 = true := by rfl
set_option maxRecDepth 65536 in
private def bank2 : Store4 := carry4 6 s2481618 delta2
set_option maxRecDepth 65536 in
private def prog3 : Prog := (q (q (q (q (q (q (q (q (w 0x202012ca470f89 0x6c05b403583d2 0x1c0c003870080d3 0x206005875680df) (w 0x253a025c04b0525 0x30e0b882df0396 0x30c23781710339 0x38611785048187)) (q (w 0x382071c1b701f5 0x30e0b880c30486 0x300a070c6470129 0x3de00381a70102) (w 0x3dc040810f016d 0x8c05b40fb800e 0xafa011c0070102 0x23c15e820304e2))) (q (q (w 0x10dc04a840504aa 0x7b40a68075006a 0x964089802300f2 0x3dc0f4806d020e) (w 0x1fbc10d8081016e 0x543db81730186 0x8e00387570d82 0x2b8401ac3150129)) (q (w 0x1e0c360803302e6 0x20405b815f0046 0x2eea011c0070eae 0x1edc01181d711c2) (w 0x2dc07b86c1002a 0x3ec00387570102 0x1b607b85208047 0x1c04080b7093a)))) (q (q (q (w 0x20403680b680f3 0xbdc468406d800e 0x47c027803f03ce 0x3dc116806d094a) (w 0x76c0118081016e 0x3ec00380791776 0xac3c1403f84aa 0x1a743b6843b007e)) (q (w 0x30c3f787570436 0xa9400387030f8a 0x1c04080b701ee 0xfe1d480948057) (w 0x2ff2027cbe90129 0x1b604d839b043e 0x1f6a03cc43d0f01 0x304c0038783087e))) (q (q (w 0x231c05180e081ef 0x1dc04e40fb846a 0x2cc203bc0bf09ee 0xb2c20f841d031e) (w 0x2eea04ec213086e 0x119407280170c8e 0x55c1198095042e 0x1f6c0b98011098e)) (q (w 0x4a43e240118562 0x39603886c0802f 0x1302082c1030129 0xc416f407d80fa) (w 0xcd4145844f11ae 0x41e17e82de8063 0x70a084c0f30f6d 0x43e2ee8afb17c2))))) (q (q (q (q (w 0x2da088c159016d 0xe0418b41138a42 0x88404a4125812a 0x4be11081a88253) (w 0x2763f480310139 0x2e7c002804901c5 0x86404a828102ba 0xbd403240e38436)) (q (w 0x38c181878a8263 0x8640ae82170672 0xbf404a40e38436 0xbdc00f413f8432) (w 0xdc44f82f3036a 0x124178830f041a 0x2541408955000a 0x86c10b80e3027e))) (q (q (w 0x25423f801f8432 0x37413640e38432 0x86404a801f01c6 0x7e10c809505fa) (w 0xb7a071c3b90645 0x38e11880e30606 0x4fe3b680070ed5 0x52636080070d7d)) (q (w 0x38e084833501c5 0xbd409e414d802a 0x8841408005049e 0x25400a81090356) (w 0x45608a87ee827b 0x2540a7c0af0611 0x540a7810882ab 0x2f840858092829f)))) (q (q (q (w 0x13c42ce866d0cc2 0x37c0ef81dd09de 0xbc12e85c50ff2 0x1f6c46380230406) (w 0x2fc00f81f704a2 0x1a7400580b70162 0x113c05a84248047 0xb2c2c689030f06)) (q (w 0x2fc00f81f700c6 0x8c00580b70162 0x4fc3f4814f012a 0xb9c00d4023810a) (w 0x8c00dc1bf017e 0x8e00580b70fd2 0x424017c189016d 0x2d60058023002a))) (q (q (w 0x2c05b805b0161 0x284458b858d0266 0x16e00f80630ba2 0x284451381dd00aa) (w 0x7c03185d1162e 0x18e00580b70162 0x21400a810902aa 0x8c05a80070d36)) (q (w 0x1a6c03180348047 0x4bc04a40b5817e 0x37e003869d00c6 0x1e0c0b48289118d) (w 0x163c3fc88ff0406 0x54084801f03ee 0x4cc00580b70162 0x15402d8034825f)))))) (q (q (q (q (q (w 0x4640c8806500ce 0x284405f869d0a4e 0x4bc2e98b1703ba 0x2c05b80b1003e) (w 0x2d400380df04ae 0x1fa201ac00b016e 0x42401a802f0036 0xbe00580b7002a)) (q (w 0xd6017808f0279 0x83202ac2ff020d 0x1d403d8055060e 0x12412788ab02b6) (w 0x2fc1288335000a 0x23c04a82210502 0xd400a81090046 0xeec0834023805e))) (q (q (w 0x8c00a81090752 0x8e017808f012a 0xbe34e80070d35 0x1fa4005801b016d) (w 0x2dc00a81090312 0xa44002401b8016 0x54084828100a2 0x1e02011c1150046)) (q (w 0xbc0314035800e 0x6c0118095011e 0xd43c1401b822a 0x6e0a6801a8047) (w 0x2dc294880d0492 0x2da01ac01b052e 0x14600d8297017a 0x180c5e084d704f5)))) (q (q (q (w 0x25417587810f86 0x1e4084801f00a2 0x2404003803505c2 0x6c14b80b70a52) (w 0x92400387010106 0x6c16340358036 0x6c14b811080a3 0x12c167405580a2)) (q (w 0x40c03280dd006e 0x12405089eb01f2 0xbd400280cf0306 0x742025c2210502) (w 0x14402a804b06c2 0x6bc03f4035806a 0xc34066825b0702 0x64c14182a110be))) (q (q (w 0x1c02e8037008a 0x149a001c0030242 0x7540ec82150246 0xc05d829b00ca) (w 0x59c47881c88007 0xa5c05b8003000a 0x15401a80510036 0xd6574800e8007)) (q (w 0x3a01bc0c5001d 0x1c44e404582b2 0x14611e82648097 0x9a007c2e1001d) (w 0xa0c043402782f6 0x16e00f889a80ab 0x2da02ec39905a1 0x14bc05b40638a52))))) (q (q (q (q (w 0x1d629580b680cf 0x2da03cc539016d 0x127405b407b84ae 0x21e1f180b68107) (w 0x2da058ca09016d 0x149c05b40b582ca 0x2f628782d2816f 0x25205fc0f10129)) (q (w 0x3d404a40c581b6 0x33e06e8094819b 0x25206dc3bb0129 0xef404a404d809a) (w 0x37e0a3809481bb 0x252078c1450129 0x2bc04a40f58296 0x2860508094815f))) (q (q (w 0x252024c0490129 0x4ec04a4047808e 0x40e09c809481f3 0x252083c1cf0129) (w 0x3fc04a41018202 0xec05080d2812b 0x28610b816a8077 0x214a069c0190469)) (q (w 0x2bc00240ff8252 0x3fc02480048223 0xaac06b4049820a 0x2540d8821081af) (w 0x3240214095818a 0x27c143807c8193 0x30c15384790496 0xe4190807e80fb)))) (q (q (q (w 0x1fe04181128073 0x20e09480c5041d 0x142460482e50159 0x2ac114409f8a0e) (w 0x2b60b18b308157 0x99407c82e904c5 0x83c06280648187 0x36c02681048227)) (q (w 0x4660dd821081b7 0x4863ed80070fb1 0x4c204ac09505d1 0x30a091c0f501f2) (w 0x4a417a412f818e 0x3c6078810300ca 0x50a058c0b11019 0x2d605a8103847a))) (q (q (w 0x1fa203cc07901cd 0x34c090802b008a 0xbd40418064808b 0x82400a81488263) (w 0x4e600d81488267 0x5cc009413b846a 0x5402281488027 0x1fa2022c2090212)) (q (w 0x6411a802b0162 0x4ea015c0450242 0xae01582090032 0x522022c1290261) (w 0x2d401540b1855e 0x134401d80c08057 0x11c32d403b86d2 0x20e041804503ca))))))) (q (q (q (q (q (q (w 0x7740ef859d0195 0x17142e8827d04fe 0x4c036820100b6 0x20c096805b8136) (w 0xe4409c803b0fd2 0x7c57a802302e6 0xac0908115005e 0x1bc06982090212)) (q (w 0xbc02d80f08047 0x8d409d801f02e6 0x42400c811b0722 0x8c0158121022a) (w 0x112011c06f0412 0xee07f80f105f2 0x2402082411455 0x664577884d03ba))) (q (q (w 0x16742b385d3032e 0x170c3fc88cd0aee 0x22c27e80610b8a 0x3b4234846715fa) (w 0x4b41cb801f02e6 0x7cc0fa80d68013 0x18bc40d8b27007a 0x19c430785c70c72)) (q (w 0x2433386730cda 0x3b4233803b072e 0xd8427487c3086e 0x7c0688339000e) (w 0x33c5dd400982e6 0xc0c01dc20f01b6 0xf6052812901e2 0x1984075800d021d)))) (q (q (q (w 0x94c0ee80930216 0x16742e98aef109a 0x13f42e287f9119a 0x4b41cb8afd0116) (w 0x5cc076846908ce 0x4341ba400d803e 0x135402b80590216 0x94c40d811d03ba)) (q (w 0x17642e38aef109a 0x11a400686670ce6 0x5cc00f80ed08ce 0x21c032400d872e) (w 0x131418f8bbb065a 0x6bc10a81b90342 0x1ec05b8117041e 0x10dc07b843b0562))) (q (q (w 0x243f4803d001a 0x484017813f0056 0x824011813b046a 0x2603781150032) (w 0x1fa2006c8cb013d 0x3400fc06300ea 0x205c62940238012 0x8d401180130b8a)) (q (w 0x64104802b0242 0x7fa004c00901c6 0x1fc3cb4013866a 0x1ba009c0130a0a) (w 0x87428040098012 0xabc0844023872e 0x19c3f74041800e 0x15f41034045969a))))) (q (q (q (q (w 0x1140974057831e 0x19c04c405b8012 0x36400440618012 0x221c2c682da80c7) (w 0xac1c9824900eb 0x16c11a8109167a 0x114073406180c2 0xe4c04d8074808b)) (q (w 0x1143dc802b0d86 0x2402d80610e7e 0x240338226808b 0x11600c8045022a) (w 0x16e3f480790011 0x16c020c0350081 0x8d4031800904a2 0xfc503405b8292))) (q (q (w 0x18605f8210807f 0x16c00480c7078d 0x35411e820e80c7 0x80c2e2859d01d2) (w 0x484004806f02e6 0x87c0158397024e 0x16c031808f008a 0x94004c019046a)) (q (w 0xae0208208804b 0xada000c9610001 0x5b41624041815e 0x221c2c686290cf2) (w 0x1161c884ed00d6 0x82202dc0db0789 0x5bc0a940638016 0x19e00480630206)))) (q (q (q (w 0x71203ac26705bd 0x31c04a406180c2 0x96012806680f3 0x1dc06f80bd00a1) (w 0x6411a8025043e 0x824033800909ee 0x42012c0090016 0x28d402c83cf053e)) (q (w 0x1140b6805f17da 0x119c2c685a90cf2 0x1e0c13e827f081e 0x27440358157110e) (w 0x3440b98053159e 0x13b419c800b0242 0x1db403783910012 0x19c01286c10d3a))) (q (q (w 0x11a413e88c480a3 0x19c00484ed0242 0x18a426487c480b3 0x2f411980c70722) (w 0x17e27b80670012 0x29c04280010af9 0x1743268bf3037a 0x48402f87ff101e)) (q (w 0x1b0434e876d0722 0x2f40288235004a 0x627b80670012 0x94360801100cd) (w 0x484037843b01ee 0x4402b82348023 0x31c03781210876 0x2427b80bd0002)))))) (q (q (q (q (q (w 0x606380c300ce 0x2441c88127002d 0x1b0403380090002 0x60128133004a) (w 0x2c00080d90085 0x2c05881490012 0x6410280070012 0xc045f640118002)) (q (w 0x1642338679008a 0x55c443813f005e 0x5cc0088097159e 0x1c00c820501a2) (w 0x13b41c8806f0002 0x600480670242 0x82400082750fdd 0x4636080090016))) (q (q (w 0x11c07a80391775 0x44c181800505d2 0x3fc107804f018a 0x15f2012c15105ea) (w 0xbe441885502f2 0x8d456780250f05 0x1fbc0378121005e 0x2400582090002)) (q (w 0x5c00440258022 0x9409380910726 0x314a008c01100ce 0x34015814904be) (w 0x6410287eb16c6 0x2c0338011000e 0x424000c0010012 0xc0c091805a8017)))) (q (q (q (w 0x36435a80ef018e 0x36c01f400d8002 0x182008c0070092 0x3d417480650342) (w 0x71200bc0c701f2 0x4440d18211019a 0x31c3f4803b0466 0x1040084025802e)) (q (w 0x31c1818017004a 0x1c07d804a8023 0x19c00480110152 0x3411c80c704a2) (w 0x1e000810900de 0x45400380c70351 0x33c08c8100800f 0xc4407f812b0222))) (q (q (w 0x37406382510192 0x2403180070016 0x9bc1dc82fa800f 0x1d2005c00900c6) (w 0x15040a8800b153a 0xc4418183548017 0x2324004806302a2 0x1c03380a30fde)) (q (w 0x8e411a806f02e6 0x394090800900c6 0x452006c00900c6 0x5cc00380670146) (w 0x18c11c823500de 0xd40a481210012 0x2c0048063001a 0x9140048063001a))))) (q (q (q (q (w 0x4084800900c6 0x2003c40d0003 0xbb40004009883a 0x3617780008017) (w 0x2003c0070111 0x8400040118616 0x860148000802f 0x2012c2e30001)) (q (w 0xb400040298506 0xb613c80008057 0x2017c2990001 0x3c0004035830a) (w 0xc60188000801f 0x2013c0270001 0x66c0004039863a 0xfe07e80008077))) (q (q (w 0x2020c0550001 0xc0004045811a 0x11e04e80008007 0x1d5a000c07d0001) (w 0x81200dc6c10036 0x12602180038006 0xe415b404f8032 0x2c00683c480a3)) (q (w 0x74000400b80a2 0x41405c81c68003 0x36083804d00f2 0xba00ec035056d) (w 0xb401f8009015a 0x8f4005816a8013 0xd611a801b005f 0x134401fc00b0249)))) (q (q (q (w 0x1fbc11a800b0f6e 0x230433688be809b 0xe6c305834303fa 0xb04138803f0136) (w 0x2ec58c80650456 0x1fbc11a81910142 0xd4026822d005a 0x2eea016c00b0f6e)) (q (w 0x384181803b001a 0x2c02680b3018e 0x340368072801b 0x1edc11a80530fde) (w 0x1e0c36080330016 0x360388703005a 0x3404080690fd1 0x26004800d809a))) (q (q (w 0x8d400480010fd1 0x5fc15b4001801a 0x1b02004c00111ce 0x243ab8015003a) (w 0x6000800b0f6e 0x9402082b909d1 0x82004c0010052 0x9cc15482d708ba)) (q (w 0x28c35a400d981a 0x5601f800b0f72 0xaea00ec21f0ab1 0x7436187c7024e) (w 0x2cf40b480150726 0xfc00580370012 0x13945a68045040a 0x26000802909d2)))))))) (q (q (q (q (w 0x56000800b01e5 0x5408a83930039 0x81401f800b167a 0x13a42728b4d008a) (w 0x2400680010052 0xa400584e509d2 0x402780190002 0x10c0fc81088013)) (q (w 0x4004800f005e 0x2612280018016 0x6c11a400b8412 0x64004800b0006) (w 0x4d2005c03d0007 0x13bc00381410c5a 0xe5c096802309fa 0x4dc0ee8252800f))) (q (q (w 0xf4400386730bb2 0x1f14164829d0796 0xc43c1800b025a 0x5c3f4876d0d3a) (w 0x240008757008e 0xc055806f046a 0xc0558048800f 0x7c009400b8012)) (q (w 0x1c3f780630fd2 0x91a003c0090016 0x69408f84b5096e 0x1c0c5818d004e) (w 0xb7c1a480030476 0xe400280110056 0xcd400587e90096 0x60ea80008007)))) (w 0x410a80030701 0x0 0x0 0x0)))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready3 : (runProg 6 (evenMask 217) (bank2,get4 bank2 0) prog3).2 = 0 := by rfl

theorem endpointIff (z : Q7.Orbit013446.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H2_R1_H1_R1_H3_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1.H1 := by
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
  have Z22 := (m.upC 0 1 [1, 16] (by decide))
  have Z34 := (m.lowC 0 1 [1, 2, 4, 8, 16, 32] (by decide))
  have Z35 := (m.sepC 1 (by decide))
  have Z39 := (m.upC 1 0 [0, 3, 33] (by decide))
  have Z42 := (m.upC 1 0 [0, 5, 33] (by decide))
  have Z44 := (m.upC 1 0 [0, 9, 33] (by decide))
  have Z45 := (m.upC 1 0 [0, 17, 33] (by decide))
  have Z63 := (m.upC 1 1 [0, 3, 9] (by decide))
  have Z64 := (m.upC 1 1 [0, 3, 17] (by decide))
  have Z65 := (m.upC 1 1 [0, 3, 33] (by decide))
  have Z68 := (m.upC 1 1 [0, 5, 33] (by decide))
  have Z69 := (m.upC 1 1 [0, 9, 17] (by decide))
  have Z70 := (m.upC 1 1 [0, 9, 33] (by decide))
  have Z71 := (m.upC 1 1 [0, 17, 33] (by decide))
  have Z87 := (m.lowC 1 1 [3, 5, 9, 17, 33] (by decide))
  have Z89 := (m.upC 2 0 [3, 0, 6] (by decide))
  have Z101 := (m.upC 2 0 [0, 6, 34] (by decide))
  have Z125 := (m.upC 2 1 [0, 6, 10] (by decide))
  have Z141 := (m.sepC 3 (by decide))
  have Z155 := (m.upC 3 0 [1, 11, 19] (by decide))
  have Z156 := (m.upC 3 0 [1, 11, 35] (by decide))
  have Z157 := (m.upC 3 0 [1, 19, 35] (by decide))
  have Z158 := (m.upC 3 0 [7, 11, 19] (by decide))
  have Z159 := (m.upC 3 0 [7, 11, 35] (by decide))
  have Z160 := (m.upC 3 0 [7, 19, 35] (by decide))
  have Z161 := (m.upC 3 0 [11, 19, 35] (by decide))
  have Z163 := (m.lowC 3 0 [2, 1, 7, 11, 35] (by decide))
  have Z178 := (m.upC 3 1 [1, 7, 11] (by decide))
  have Z180 := (m.upC 3 1 [1, 7, 35] (by decide))
  have Z182 := (m.upC 3 1 [1, 11, 35] (by decide))
  have Z185 := (m.upC 3 1 [7, 11, 35] (by decide))
  have Z188 := (m.lowC 3 1 [2, 1, 7, 11, 19] (by decide))
  have Z270 := (m.lowC 5 0 [4, 7, 1, 21, 37] (by decide))
  have Z272 := (m.lowC 5 0 [4, 1, 13, 21, 37] (by decide))
  have Z285 := (m.upC 5 1 [7, 1, 21] (by decide))
  have Z287 := (m.upC 5 1 [7, 13, 21] (by decide))
  have Z290 := (m.upC 5 1 [1, 13, 21] (by decide))
  have Z291 := (m.upC 5 1 [1, 13, 37] (by decide))
  have Z293 := (m.upC 5 1 [13, 21, 37] (by decide))
  have Z295 := (m.lowC 5 1 [4, 7, 1, 13, 37] (by decide))
  have Z300 := (m.pinC 6 0 (by decide))
  have Z301 := (m.pinC 6 1 (by decide))
  have Z304 := (m.upC 6 0 [7, 14] (by decide))
  have Z306 := (m.upC 6 0 [7, 38] (by decide))
  have Z315 := (m.upC 6 0 [14, 38] (by decide))
  have Z316 := (m.upC 6 0 [22, 38] (by decide))
  have Z317 := (m.lowC 6 0 [7, 4, 2, 14, 22, 38] (by decide))
  have Z320 := (m.upC 6 1 [7, 14] (by decide))
  have Z321 := (m.upC 6 1 [7, 22] (by decide))
  have Z322 := (m.upC 6 1 [7, 38] (by decide))
  have Z331 := (m.upC 6 1 [14, 38] (by decide))
  have Z332 := (m.upC 6 1 [22, 38] (by decide))
  have Z333 := (m.lowC 6 1 [7, 4, 2, 14, 22, 38] (by decide))
  have Z334 := (m.sepC 7 (by decide))
  have Z339 := (m.upC 7 0 [6, 3, 15] (by decide))
  have Z341 := (m.upC 7 0 [6, 3, 39] (by decide))
  have Z342 := (m.upC 7 0 [6, 15, 23] (by decide))
  have Z343 := (m.upC 7 0 [6, 15, 39] (by decide))
  have Z344 := (m.upC 7 0 [6, 23, 39] (by decide))
  have Z360 := (m.lowC 7 0 [5, 3, 15, 23, 39] (by decide))
  have Z365 := (m.upC 7 1 [6, 3, 15] (by decide))
  have Z366 := (m.upC 7 1 [6, 3, 23] (by decide))
  have Z368 := (m.upC 7 1 [6, 15, 23] (by decide))
  have Z369 := (m.upC 7 1 [6, 15, 39] (by decide))
  have Z370 := (m.upC 7 1 [6, 23, 39] (by decide))
  have Z386 := (m.lowC 7 1 [5, 3, 15, 23, 39] (by decide))
  have Z395 := (m.upC 8 0 [9, 0, 24] (by decide))
  have Z410 := (m.lowC 8 0 [9, 10, 12, 24, 40] (by decide))
  have Z428 := (m.upC 8 1 [10, 0, 40] (by decide))
  have Z440 := (m.sepC 9 (by decide))
  have Z443 := (m.upC 9 0 [8, 11, 25] (by decide))
  have Z444 := (m.upC 9 0 [8, 11, 41] (by decide))
  have Z446 := (m.upC 9 0 [8, 13, 25] (by decide))
  have Z450 := (m.upC 9 0 [8, 25, 41] (by decide))
  have Z452 := (m.upC 9 0 [11, 13, 25] (by decide))
  have Z453 := (m.upC 9 0 [11, 13, 41] (by decide))
  have Z454 := (m.upC 9 0 [11, 1, 25] (by decide))
  have Z455 := (m.upC 9 0 [11, 1, 41] (by decide))
  have Z456 := (m.upC 9 0 [11, 25, 41] (by decide))
  have Z457 := (m.upC 9 0 [13, 1, 25] (by decide))
  have Z459 := (m.upC 9 0 [13, 25, 41] (by decide))
  have Z460 := (m.upC 9 0 [1, 25, 41] (by decide))
  have Z462 := (m.lowC 9 0 [8, 11, 13, 1, 41] (by decide))
  have Z477 := (m.upC 9 1 [11, 13, 1] (by decide))
  have Z478 := (m.upC 9 1 [11, 13, 25] (by decide))
  have Z479 := (m.upC 9 1 [11, 13, 41] (by decide))
  have Z480 := (m.upC 9 1 [11, 1, 25] (by decide))
  have Z481 := (m.upC 9 1 [11, 1, 41] (by decide))
  have Z482 := (m.upC 9 1 [11, 25, 41] (by decide))
  have Z483 := (m.upC 9 1 [13, 1, 25] (by decide))
  have Z484 := (m.upC 9 1 [13, 1, 41] (by decide))
  have Z485 := (m.upC 9 1 [13, 25, 41] (by decide))
  have Z486 := (m.upC 9 1 [1, 25, 41] (by decide))
  have Z487 := (m.lowC 9 1 [8, 11, 13, 1, 25] (by decide))
  have Z488 := (m.lowC 9 1 [8, 11, 13, 1, 41] (by decide))
  have Z490 := (m.lowC 9 1 [8, 11, 1, 25, 41] (by decide))
  have Z493 := (m.sepC 10 (by decide))
  have Z525 := (m.upC 10 1 [11, 14, 26] (by decide))
  have Z541 := (m.lowC 10 1 [11, 8, 14, 2, 42] (by decide))
  have Z546 := (m.sepC 11 (by decide))
  have Z567 := (m.lowC 11 0 [10, 9, 15, 3, 27] (by decide))
  have Z569 := (m.lowC 11 0 [10, 9, 15, 27, 43] (by decide))
  have Z570 := (m.lowC 11 0 [10, 9, 3, 27, 43] (by decide))
  have Z571 := (m.lowC 11 0 [10, 15, 3, 27, 43] (by decide))
  have Z572 := (m.lowC 11 0 [9, 15, 3, 27, 43] (by decide))
  have Z576 := (m.upC 11 1 [10, 9, 43] (by decide))
  have Z579 := (m.upC 11 1 [10, 15, 43] (by decide))
  have Z581 := (m.upC 11 1 [10, 3, 43] (by decide))
  have Z583 := (m.upC 11 1 [9, 15, 3] (by decide))
  have Z598 := (m.lowC 11 1 [9, 15, 3, 27, 43] (by decide))
  have Z599 := (m.sepC 12 (by decide))
  have Z612 := (m.upC 12 0 [14, 8, 44] (by decide))
  have Z625 := (m.lowC 12 0 [14, 8, 4, 28, 44] (by decide))
  have Z628 := (m.upC 12 1 [13, 14, 28] (by decide))
  have Z635 := (m.upC 12 1 [13, 28, 44] (by decide))
  have Z647 := (m.lowC 12 1 [13, 14, 8, 4, 44] (by decide))
  have Z652 := (m.sepC 13 (by decide))
  have Z664 := (m.upC 13 0 [15, 9, 29] (by decide))
  have Z668 := (m.upC 13 0 [15, 29, 45] (by decide))
  have Z671 := (m.upC 13 0 [9, 29, 45] (by decide))
  have Z675 := (m.lowC 13 0 [12, 15, 9, 29, 45] (by decide))
  have Z676 := (m.lowC 13 0 [12, 15, 5, 29, 45] (by decide))
  have Z678 := (m.lowC 13 0 [15, 9, 5, 29, 45] (by decide))
  have Z679 := (m.upC 13 1 [12, 15, 9] (by decide))
  have Z680 := (m.upC 13 1 [12, 15, 5] (by decide))
  have Z682 := (m.upC 13 1 [12, 15, 45] (by decide))
  have Z683 := (m.upC 13 1 [12, 9, 5] (by decide))
  have Z688 := (m.upC 13 1 [12, 29, 45] (by decide))
  have Z699 := (m.lowC 13 1 [12, 15, 9, 5, 29] (by decide))
  have Z700 := (m.lowC 13 1 [12, 15, 9, 5, 45] (by decide))
  have Z701 := (m.lowC 13 1 [12, 15, 9, 29, 45] (by decide))
  have Z702 := (m.lowC 13 1 [12, 15, 5, 29, 45] (by decide))
  have Z703 := (m.lowC 13 1 [12, 9, 5, 29, 45] (by decide))
  have Z704 := (m.lowC 13 1 [15, 9, 5, 29, 45] (by decide))
  have Z705 := (m.sepC 14 (by decide))
  have Z713 := (m.upC 14 0 [15, 6, 30] (by decide))
  have Z714 := (m.upC 14 0 [15, 6, 46] (by decide))
  have Z719 := (m.upC 14 0 [12, 6, 30] (by decide))
  have Z725 := (m.upC 14 0 [6, 30, 46] (by decide))
  have Z733 := (m.upC 14 1 [15, 12, 6] (by decide))
  have Z736 := (m.upC 14 1 [15, 10, 6] (by decide))
  have Z740 := (m.upC 14 1 [15, 6, 46] (by decide))
  have Z742 := (m.upC 14 1 [12, 10, 6] (by decide))
  have Z746 := (m.upC 14 1 [12, 6, 46] (by decide))
  have Z749 := (m.upC 14 1 [10, 6, 46] (by decide))
  have Z758 := (m.sepC 15 (by decide))
  have Z761 := (m.upC 15 0 [14, 13, 31] (by decide))
  have Z762 := (m.upC 15 0 [14, 13, 47] (by decide))
  have Z764 := (m.upC 15 0 [14, 11, 31] (by decide))
  have Z768 := (m.upC 15 0 [14, 31, 47] (by decide))
  have Z770 := (m.upC 15 0 [13, 11, 31] (by decide))
  have Z771 := (m.upC 15 0 [13, 11, 47] (by decide))
  have Z772 := (m.upC 15 0 [13, 7, 31] (by decide))
  have Z773 := (m.upC 15 0 [13, 7, 47] (by decide))
  have Z774 := (m.upC 15 0 [13, 31, 47] (by decide))
  have Z775 := (m.upC 15 0 [11, 7, 31] (by decide))
  have Z776 := (m.upC 15 0 [11, 7, 47] (by decide))
  have Z777 := (m.upC 15 0 [11, 31, 47] (by decide))
  have Z778 := (m.upC 15 0 [7, 31, 47] (by decide))
  have Z779 := (m.lowC 15 0 [14, 13, 11, 7, 31] (by decide))
  have Z785 := (m.upC 15 1 [14, 13, 11] (by decide))
  have Z787 := (m.upC 15 1 [14, 13, 31] (by decide))
  have Z788 := (m.upC 15 1 [14, 13, 47] (by decide))
  have Z790 := (m.upC 15 1 [14, 11, 31] (by decide))
  have Z791 := (m.upC 15 1 [14, 11, 47] (by decide))
  have Z794 := (m.upC 15 1 [14, 31, 47] (by decide))
  have Z795 := (m.upC 15 1 [13, 11, 7] (by decide))
  have Z796 := (m.upC 15 1 [13, 11, 31] (by decide))
  have Z797 := (m.upC 15 1 [13, 11, 47] (by decide))
  have Z798 := (m.upC 15 1 [13, 7, 31] (by decide))
  have Z799 := (m.upC 15 1 [13, 7, 47] (by decide))
  have Z800 := (m.upC 15 1 [13, 31, 47] (by decide))
  have Z801 := (m.upC 15 1 [11, 7, 31] (by decide))
  have Z802 := (m.upC 15 1 [11, 7, 47] (by decide))
  have Z803 := (m.upC 15 1 [11, 31, 47] (by decide))
  have Z804 := (m.upC 15 1 [7, 31, 47] (by decide))
  have Z808 := (m.lowC 15 1 [14, 13, 7, 31, 47] (by decide))
  have Z809 := (m.lowC 15 1 [14, 11, 7, 31, 47] (by decide))
  have Z811 := (m.sepC 16 (by decide))
  have Z819 := (m.upC 16 0 [17, 24, 0] (by decide))
  have Z833 := (m.lowC 16 0 [17, 18, 20, 24, 48] (by decide))
  have Z840 := (m.upC 16 1 [17, 18, 0] (by decide))
  have Z843 := (m.upC 16 1 [17, 20, 0] (by decide))
  have Z849 := (m.upC 16 1 [18, 20, 0] (by decide))
  have Z864 := (m.sepC 17 (by decide))
  have Z866 := (m.upC 17 0 [16, 19, 25] (by decide))
  have Z868 := (m.upC 17 0 [16, 19, 49] (by decide))
  have Z873 := (m.upC 17 0 [16, 25, 49] (by decide))
  have Z878 := (m.upC 17 0 [19, 25, 1] (by decide))
  have Z879 := (m.upC 17 0 [19, 25, 49] (by decide))
  have Z884 := (m.upC 17 0 [25, 1, 49] (by decide))
  have Z887 := (m.lowC 17 0 [16, 19, 21, 1, 49] (by decide))
  have Z895 := (m.upC 17 1 [16, 21, 25] (by decide))
  have Z897 := (m.upC 17 1 [16, 21, 49] (by decide))
  have Z899 := (m.upC 17 1 [16, 25, 49] (by decide))
  have Z907 := (m.upC 17 1 [21, 25, 1] (by decide))
  have Z908 := (m.upC 17 1 [21, 25, 49] (by decide))
  have Z909 := (m.upC 17 1 [21, 1, 49] (by decide))
  have Z910 := (m.upC 17 1 [25, 1, 49] (by decide))
  have Z911 := (m.lowC 17 1 [16, 19, 21, 25, 1] (by decide))
  have Z913 := (m.lowC 17 1 [16, 19, 21, 1, 49] (by decide))
  have Z914 := (m.lowC 17 1 [16, 19, 25, 1, 49] (by decide))
  have Z917 := (m.sepC 18 (by decide))
  have Z954 := (m.upC 18 1 [16, 22, 26] (by decide))
  have Z958 := (m.upC 18 1 [16, 26, 50] (by decide))
  have Z961 := (m.upC 18 1 [22, 26, 50] (by decide))
  have Z966 := (m.lowC 18 1 [19, 16, 22, 2, 50] (by decide))
  have Z982 := (m.upC 19 0 [17, 23, 3] (by decide))
  have Z992 := (m.lowC 19 0 [18, 17, 23, 27, 51] (by decide))
  have Z994 := (m.lowC 19 0 [18, 17, 27, 3, 51] (by decide))
  have Z995 := (m.lowC 19 0 [18, 23, 27, 3, 51] (by decide))
  have Z996 := (m.lowC 19 0 [17, 23, 27, 3, 51] (by decide))
  have Z1047 := (m.lowC 20 0 [21, 22, 28, 4, 52] (by decide))
  have Z1051 := (m.upC 20 1 [21, 22, 28] (by decide))
  have Z1054 := (m.upC 20 1 [21, 16, 28] (by decide))
  have Z1056 := (m.upC 20 1 [21, 16, 52] (by decide))
  have Z1058 := (m.upC 20 1 [21, 28, 52] (by decide))
  have Z1067 := (m.upC 20 1 [16, 28, 52] (by decide))
  have Z1072 := (m.lowC 20 1 [21, 22, 16, 4, 52] (by decide))
  have Z1103 := (m.upC 21 1 [20, 23, 17] (by decide))
  have Z1104 := (m.upC 21 1 [20, 23, 29] (by decide))
  have Z1105 := (m.upC 21 1 [20, 23, 5] (by decide))
  have Z1106 := (m.upC 21 1 [20, 23, 53] (by decide))
  have Z1107 := (m.upC 21 1 [20, 17, 29] (by decide))
  have Z1109 := (m.upC 21 1 [20, 17, 53] (by decide))
  have Z1111 := (m.upC 21 1 [20, 29, 53] (by decide))
  have Z1112 := (m.upC 21 1 [20, 5, 53] (by decide))
  have Z1113 := (m.upC 21 1 [23, 17, 29] (by decide))
  have Z1117 := (m.upC 21 1 [23, 29, 53] (by decide))
  have Z1123 := (m.lowC 21 1 [20, 23, 17, 29, 5] (by decide))
  have Z1124 := (m.lowC 21 1 [20, 23, 17, 29, 53] (by decide))
  have Z1126 := (m.lowC 21 1 [20, 23, 29, 5, 53] (by decide))
  have Z1128 := (m.lowC 21 1 [23, 17, 29, 5, 53] (by decide))
  have Z1129 := (m.sepC 22 (by decide))
  have Z1137 := (m.upC 22 0 [23, 30, 6] (by decide))
  have Z1139 := (m.upC 22 0 [23, 6, 54] (by decide))
  have Z1149 := (m.upC 22 0 [30, 6, 54] (by decide))
  have Z1161 := (m.upC 22 1 [23, 18, 6] (by decide))
  have Z1165 := (m.upC 22 1 [23, 6, 54] (by decide))
  have Z1167 := (m.upC 22 1 [20, 18, 6] (by decide))
  have Z1171 := (m.upC 22 1 [20, 6, 54] (by decide))
  have Z1174 := (m.upC 22 1 [18, 6, 54] (by decide))
  have Z1182 := (m.sepC 23 (by decide))
  have Z1187 := (m.upC 23 0 [22, 19, 31] (by decide))
  have Z1199 := (m.upC 23 0 [19, 31, 7] (by decide))
  have Z1205 := (m.lowC 23 0 [22, 21, 19, 7, 55] (by decide))
  have Z1210 := (m.upC 23 1 [22, 21, 31] (by decide))
  have Z1212 := (m.upC 23 1 [22, 21, 55] (by decide))
  have Z1217 := (m.upC 23 1 [22, 31, 55] (by decide))
  have Z1222 := (m.upC 23 1 [21, 31, 7] (by decide))
  have Z1223 := (m.upC 23 1 [21, 31, 55] (by decide))
  have Z1224 := (m.upC 23 1 [21, 7, 55] (by decide))
  have Z1228 := (m.upC 23 1 [31, 7, 55] (by decide))
  have Z1229 := (m.lowC 23 1 [22, 21, 19, 31, 7] (by decide))
  have Z1244 := (m.upC 24 0 [25, 16, 56] (by decide))
  have Z1245 := (m.upC 24 0 [25, 8, 56] (by decide))
  have Z1288 := (m.sepC 25 (by decide))
  have Z1305 := (m.upC 25 0 [29, 17, 9] (by decide))
  have Z1310 := (m.lowC 25 0 [24, 27, 29, 17, 57] (by decide))
  have Z1311 := (m.lowC 25 0 [24, 27, 29, 9, 57] (by decide))
  have Z1312 := (m.lowC 25 0 [24, 27, 17, 9, 57] (by decide))
  have Z1313 := (m.lowC 25 0 [24, 29, 17, 9, 57] (by decide))
  have Z1314 := (m.lowC 25 0 [27, 29, 17, 9, 57] (by decide))
  have Z1336 := (m.lowC 25 1 [24, 27, 29, 17, 57] (by decide))
  have Z1337 := (m.lowC 25 1 [24, 27, 29, 9, 57] (by decide))
  have Z1338 := (m.lowC 25 1 [24, 27, 17, 9, 57] (by decide))
  have Z1339 := (m.lowC 25 1 [24, 29, 17, 9, 57] (by decide))
  have Z1341 := (m.sepC 26 (by decide))
  have Z1389 := (m.lowC 26 1 [27, 24, 30, 18, 58] (by decide))
  have Z1390 := (m.lowC 26 1 [27, 24, 30, 10, 58] (by decide))
  have Z1447 := (m.sepC 28 (by decide))
  have Z1495 := (m.lowC 28 1 [29, 30, 24, 20, 60] (by decide))
  have Z1496 := (m.lowC 28 1 [29, 30, 24, 12, 60] (by decide))
  have Z1497 := (m.lowC 28 1 [29, 30, 20, 12, 60] (by decide))
  have Z1498 := (m.lowC 28 1 [29, 24, 20, 12, 60] (by decide))
  have Z1499 := (m.lowC 28 1 [30, 24, 20, 12, 60] (by decide))
  have Z1500 := (m.sepC 29 (by decide))
  have Z1512 := (m.upC 29 0 [31, 25, 13] (by decide))
  have Z1513 := (m.upC 29 0 [31, 25, 61] (by decide))
  have Z1516 := (m.upC 29 0 [31, 13, 61] (by decide))
  have Z1519 := (m.upC 29 0 [25, 13, 61] (by decide))
  have Z1527 := (m.upC 29 1 [28, 31, 25] (by decide))
  have Z1528 := (m.upC 29 1 [28, 31, 21] (by decide))
  have Z1529 := (m.upC 29 1 [28, 31, 13] (by decide))
  have Z1530 := (m.upC 29 1 [28, 31, 61] (by decide))
  have Z1531 := (m.upC 29 1 [28, 25, 21] (by decide))
  have Z1532 := (m.upC 29 1 [28, 25, 13] (by decide))
  have Z1533 := (m.upC 29 1 [28, 25, 61] (by decide))
  have Z1534 := (m.upC 29 1 [28, 21, 13] (by decide))
  have Z1535 := (m.upC 29 1 [28, 21, 61] (by decide))
  have Z1536 := (m.upC 29 1 [28, 13, 61] (by decide))
  have Z1537 := (m.upC 29 1 [31, 25, 21] (by decide))
  have Z1538 := (m.upC 29 1 [31, 25, 13] (by decide))
  have Z1539 := (m.upC 29 1 [31, 25, 61] (by decide))
  have Z1540 := (m.upC 29 1 [31, 21, 13] (by decide))
  have Z1541 := (m.upC 29 1 [31, 21, 61] (by decide))
  have Z1542 := (m.upC 29 1 [31, 13, 61] (by decide))
  have Z1543 := (m.upC 29 1 [25, 21, 13] (by decide))
  have Z1544 := (m.upC 29 1 [25, 21, 61] (by decide))
  have Z1545 := (m.upC 29 1 [25, 13, 61] (by decide))
  have Z1546 := (m.upC 29 1 [21, 13, 61] (by decide))
  have Z1562 := (m.upC 30 0 [31, 22, 62] (by decide))
  have Z1563 := (m.upC 30 0 [31, 14, 62] (by decide))
  have Z1574 := (m.lowC 30 0 [31, 28, 26, 22, 14] (by decide))
  have Z1579 := (m.lowC 30 0 [28, 26, 22, 14, 62] (by decide))
  have Z1606 := (m.sepC 31 (by decide))
  have Z1608 := (m.upC 31 0 [30, 29, 23] (by decide))
  have Z1609 := (m.upC 31 0 [30, 29, 15] (by decide))
  have Z1614 := (m.upC 31 0 [30, 23, 15] (by decide))
  have Z1628 := (m.lowC 31 0 [30, 29, 27, 23, 63] (by decide))
  have Z1629 := (m.lowC 31 0 [30, 29, 27, 15, 63] (by decide))
  have Z1631 := (m.lowC 31 0 [30, 27, 23, 15, 63] (by decide))
  have Z1632 := (m.lowC 31 0 [29, 27, 23, 15, 63] (by decide))
  have Z1653 := (m.lowC 31 1 [30, 29, 27, 23, 15] (by decide))
  have Z1654 := (m.lowC 31 1 [30, 29, 27, 23, 63] (by decide))
  have Z1655 := (m.lowC 31 1 [30, 29, 27, 15, 63] (by decide))
  have Z1657 := (m.lowC 31 1 [30, 27, 23, 15, 63] (by decide))
  have Z1658 := (m.lowC 31 1 [29, 27, 23, 15, 63] (by decide))
  have Z1666 := (m.upC 32 0 [33, 36, 0] (by decide))
  have Z1672 := (m.upC 32 0 [34, 36, 0] (by decide))
  have Z1678 := (m.upC 32 0 [36, 48, 0] (by decide))
  have Z1703 := (m.upC 32 1 [36, 40, 0] (by decide))
  have Z1712 := (m.sepC 33 (by decide))
  have Z1723 := (m.upC 33 0 [35, 37, 41] (by decide))
  have Z1724 := (m.upC 33 0 [35, 37, 49] (by decide))
  have Z1726 := (m.upC 33 0 [35, 41, 49] (by decide))
  have Z1727 := (m.upC 33 0 [35, 41, 1] (by decide))
  have Z1728 := (m.upC 33 0 [35, 49, 1] (by decide))
  have Z1729 := (m.upC 33 0 [37, 41, 49] (by decide))
  have Z1732 := (m.upC 33 0 [41, 49, 1] (by decide))
  have Z1734 := (m.lowC 33 0 [32, 35, 37, 41, 1] (by decide))
  have Z1735 := (m.lowC 33 0 [32, 35, 37, 49, 1] (by decide))
  have Z1737 := (m.lowC 33 0 [32, 37, 41, 49, 1] (by decide))
  have Z1749 := (m.upC 33 1 [35, 37, 41] (by decide))
  have Z1750 := (m.upC 33 1 [35, 37, 49] (by decide))
  have Z1752 := (m.upC 33 1 [35, 41, 49] (by decide))
  have Z1753 := (m.upC 33 1 [35, 41, 1] (by decide))
  have Z1755 := (m.upC 33 1 [37, 41, 49] (by decide))
  have Z1756 := (m.upC 33 1 [37, 41, 1] (by decide))
  have Z1757 := (m.upC 33 1 [37, 49, 1] (by decide))
  have Z1758 := (m.upC 33 1 [41, 49, 1] (by decide))
  have Z1759 := (m.lowC 33 1 [32, 35, 37, 41, 49] (by decide))
  have Z1760 := (m.lowC 33 1 [32, 35, 37, 41, 1] (by decide))
  have Z1765 := (m.sepC 34 (by decide))
  have Z1773 := (m.upC 34 0 [35, 42, 50] (by decide))
  have Z1787 := (m.lowC 34 0 [35, 32, 38, 42, 2] (by decide))
  have Z1791 := (m.lowC 34 0 [32, 38, 42, 50, 2] (by decide))
  have Z1813 := (m.lowC 34 1 [35, 32, 38, 42, 2] (by decide))
  have Z1814 := (m.lowC 34 1 [35, 32, 38, 50, 2] (by decide))
  have Z1817 := (m.lowC 34 1 [32, 38, 42, 50, 2] (by decide))
  have Z1818 := (m.sepC 35 (by decide))
  have Z1819 := (m.upC 35 0 [34, 33, 39] (by decide))
  have Z1830 := (m.upC 35 0 [33, 39, 51] (by decide))
  have Z1839 := (m.lowC 35 0 [34, 33, 39, 43, 51] (by decide))
  have Z1840 := (m.lowC 35 0 [34, 33, 39, 43, 3] (by decide))
  have Z1842 := (m.lowC 35 0 [34, 33, 43, 51, 3] (by decide))
  have Z1843 := (m.lowC 35 0 [34, 39, 43, 51, 3] (by decide))
  have Z1844 := (m.lowC 35 0 [33, 39, 43, 51, 3] (by decide))
  have Z1846 := (m.upC 35 1 [34, 33, 43] (by decide))
  have Z1865 := (m.lowC 35 1 [34, 33, 39, 43, 51] (by decide))
  have Z1866 := (m.lowC 35 1 [34, 33, 39, 43, 3] (by decide))
  have Z1869 := (m.lowC 35 1 [34, 39, 43, 51, 3] (by decide))
  have Z1870 := (m.lowC 35 1 [33, 39, 43, 51, 3] (by decide))
  have Z1871 := (m.pinC 36 0 (by decide))
  have Z1872 := (m.pinC 36 1 (by decide))
  have Z1873 := (m.upC 36 0 [37, 38] (by decide))
  have Z1874 := (m.upC 36 0 [37, 32] (by decide))
  have Z1876 := (m.upC 36 0 [37, 52] (by decide))
  have Z1879 := (m.upC 36 0 [38, 44] (by decide))
  have Z1880 := (m.upC 36 0 [38, 52] (by decide))
  have Z1883 := (m.upC 36 0 [32, 52] (by decide))
  have Z1885 := (m.upC 36 0 [44, 52] (by decide))
  have Z1888 := (m.lowC 36 0 [37, 38, 32, 44, 52, 4] (by decide))
  have Z1889 := (m.upC 36 1 [37, 38] (by decide))
  have Z1891 := (m.upC 36 1 [37, 44] (by decide))
  have Z1892 := (m.upC 36 1 [37, 52] (by decide))
  have Z1895 := (m.upC 36 1 [38, 44] (by decide))
  have Z1896 := (m.upC 36 1 [38, 52] (by decide))
  have Z1901 := (m.upC 36 1 [44, 52] (by decide))
  have Z1904 := (m.lowC 36 1 [37, 38, 32, 44, 52, 4] (by decide))
  have Z1906 := (m.upC 37 0 [36, 39, 33] (by decide))
  have Z1907 := (m.upC 37 0 [36, 39, 45] (by decide))
  have Z1908 := (m.upC 37 0 [36, 39, 53] (by decide))
  have Z1909 := (m.upC 37 0 [36, 39, 5] (by decide))
  have Z1910 := (m.upC 37 0 [36, 33, 45] (by decide))
  have Z1911 := (m.upC 37 0 [36, 33, 53] (by decide))
  have Z1912 := (m.upC 37 0 [36, 33, 5] (by decide))
  have Z1913 := (m.upC 37 0 [36, 45, 53] (by decide))
  have Z1932 := (m.upC 37 1 [36, 39, 33] (by decide))
  have Z1933 := (m.upC 37 1 [36, 39, 45] (by decide))
  have Z1934 := (m.upC 37 1 [36, 39, 53] (by decide))
  have Z1936 := (m.upC 37 1 [36, 33, 45] (by decide))
  have Z1937 := (m.upC 37 1 [36, 33, 53] (by decide))
  have Z1939 := (m.upC 37 1 [36, 45, 53] (by decide))
  have Z1940 := (m.upC 37 1 [36, 45, 5] (by decide))
  have Z1957 := (m.lowC 37 1 [39, 33, 45, 53, 5] (by decide))
  have Z1958 := (m.sepC 38 (by decide))
  have Z1962 := (m.upC 38 0 [39, 36, 6] (by decide))
  have Z1971 := (m.upC 38 0 [36, 34, 6] (by decide))
  have Z1973 := (m.upC 38 0 [36, 46, 6] (by decide))
  have Z1974 := (m.upC 38 0 [36, 54, 6] (by decide))
  have Z1988 := (m.upC 38 1 [39, 36, 6] (by decide))
  have Z1997 := (m.upC 38 1 [36, 34, 6] (by decide))
  have Z1999 := (m.upC 38 1 [36, 46, 6] (by decide))
  have Z2000 := (m.upC 38 1 [36, 54, 6] (by decide))
  have Z2011 := (m.sepC 39 (by decide))
  have Z2022 := (m.upC 39 0 [37, 35, 47] (by decide))
  have Z2029 := (m.upC 39 0 [35, 47, 7] (by decide))
  have Z2034 := (m.lowC 39 0 [38, 37, 35, 55, 7] (by decide))
  have Z2035 := (m.lowC 39 0 [38, 37, 47, 55, 7] (by decide))
  have Z2048 := (m.upC 39 1 [37, 35, 47] (by decide))
  have Z2049 := (m.upC 39 1 [37, 35, 55] (by decide))
  have Z2050 := (m.upC 39 1 [37, 35, 7] (by decide))
  have Z2051 := (m.upC 39 1 [37, 47, 55] (by decide))
  have Z2052 := (m.upC 39 1 [37, 47, 7] (by decide))
  have Z2053 := (m.upC 39 1 [37, 55, 7] (by decide))
  have Z2054 := (m.upC 39 1 [35, 47, 55] (by decide))
  have Z2055 := (m.upC 39 1 [35, 47, 7] (by decide))
  have Z2056 := (m.upC 39 1 [35, 55, 7] (by decide))
  have Z2057 := (m.upC 39 1 [47, 55, 7] (by decide))
  have Z2058 := (m.lowC 39 1 [38, 37, 35, 47, 55] (by decide))
  have Z2059 := (m.lowC 39 1 [38, 37, 35, 47, 7] (by decide))
  have Z2064 := (m.sepC 40 (by decide))
  have Z2096 := (m.upC 40 1 [41, 44, 56] (by decide))
  have Z2112 := (m.lowC 40 1 [41, 42, 44, 32, 8] (by decide))
  have Z2117 := (m.sepC 41 (by decide))
  have Z2138 := (m.lowC 41 0 [40, 43, 45, 33, 57] (by decide))
  have Z2139 := (m.lowC 41 0 [40, 43, 45, 33, 9] (by decide))
  have Z2140 := (m.lowC 41 0 [40, 43, 45, 57, 9] (by decide))
  have Z2141 := (m.lowC 41 0 [40, 43, 33, 57, 9] (by decide))
  have Z2142 := (m.lowC 41 0 [40, 45, 33, 57, 9] (by decide))
  have Z2144 := (m.upC 41 1 [40, 43, 45] (by decide))
  have Z2145 := (m.upC 41 1 [40, 43, 33] (by decide))
  have Z2148 := (m.upC 41 1 [40, 45, 33] (by decide))
  have Z2154 := (m.upC 41 1 [43, 45, 33] (by decide))
  have Z2169 := (m.lowC 41 1 [43, 45, 33, 57, 9] (by decide))
  have Z2191 := (m.lowC 42 0 [43, 40, 46, 34, 58] (by decide))
  have Z2193 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
  have Z2194 := (m.lowC 42 0 [43, 40, 34, 58, 10] (by decide))
  have Z2195 := (m.lowC 42 0 [43, 46, 34, 58, 10] (by decide))
  have Z2260 := (m.upC 43 1 [41, 47, 35] (by decide))
  have Z2261 := (m.upC 43 1 [41, 47, 59] (by decide))
  have Z2262 := (m.upC 43 1 [41, 47, 11] (by decide))
  have Z2263 := (m.upC 43 1 [41, 35, 59] (by decide))
  have Z2264 := (m.upC 43 1 [41, 35, 11] (by decide))
  have Z2265 := (m.upC 43 1 [41, 59, 11] (by decide))
  have Z2266 := (m.upC 43 1 [47, 35, 59] (by decide))
  have Z2267 := (m.upC 43 1 [47, 35, 11] (by decide))
  have Z2268 := (m.upC 43 1 [47, 59, 11] (by decide))
  have Z2269 := (m.upC 43 1 [35, 59, 11] (by decide))
  have Z2270 := (m.lowC 43 1 [42, 41, 47, 35, 59] (by decide))
  have Z2271 := (m.lowC 43 1 [42, 41, 47, 35, 11] (by decide))
  have Z2274 := (m.lowC 43 1 [42, 47, 35, 59, 11] (by decide))
  have Z2276 := (m.sepC 44 (by decide))
  have Z2278 := (m.upC 44 0 [45, 46, 36] (by decide))
  have Z2299 := (m.lowC 44 0 [45, 46, 40, 60, 12] (by decide))
  have Z2304 := (m.upC 44 1 [45, 46, 36] (by decide))
  have Z2307 := (m.upC 44 1 [45, 40, 36] (by decide))
  have Z2311 := (m.upC 44 1 [45, 36, 12] (by decide))
  have Z2313 := (m.upC 44 1 [46, 40, 36] (by decide))
  have Z2317 := (m.upC 44 1 [46, 36, 12] (by decide))
  have Z2320 := (m.upC 44 1 [40, 36, 12] (by decide))
  have Z2329 := (m.sepC 45 (by decide))
  have Z2330 := (m.upC 45 0 [44, 47, 41] (by decide))
  have Z2332 := (m.upC 45 0 [44, 47, 61] (by decide))
  have Z2333 := (m.upC 45 0 [44, 47, 13] (by decide))
  have Z2335 := (m.upC 45 0 [44, 41, 61] (by decide))
  have Z2339 := (m.upC 45 0 [44, 61, 13] (by decide))
  have Z2340 := (m.upC 45 0 [47, 41, 37] (by decide))
  have Z2341 := (m.upC 45 0 [47, 41, 61] (by decide))
  have Z2342 := (m.upC 45 0 [47, 41, 13] (by decide))
  have Z2343 := (m.upC 45 0 [47, 37, 61] (by decide))
  have Z2345 := (m.upC 45 0 [47, 61, 13] (by decide))
  have Z2346 := (m.upC 45 0 [41, 37, 61] (by decide))
  have Z2348 := (m.upC 45 0 [41, 61, 13] (by decide))
  have Z2349 := (m.upC 45 0 [37, 61, 13] (by decide))
  have Z2351 := (m.lowC 45 0 [44, 47, 41, 37, 13] (by decide))
  have Z2354 := (m.lowC 45 0 [44, 41, 37, 61, 13] (by decide))
  have Z2358 := (m.upC 45 1 [44, 47, 61] (by decide))
  have Z2359 := (m.upC 45 1 [44, 47, 13] (by decide))
  have Z2361 := (m.upC 45 1 [44, 41, 61] (by decide))
  have Z2362 := (m.upC 45 1 [44, 41, 13] (by decide))
  have Z2365 := (m.upC 45 1 [44, 61, 13] (by decide))
  have Z2366 := (m.upC 45 1 [47, 41, 37] (by decide))
  have Z2367 := (m.upC 45 1 [47, 41, 61] (by decide))
  have Z2368 := (m.upC 45 1 [47, 41, 13] (by decide))
  have Z2369 := (m.upC 45 1 [47, 37, 61] (by decide))
  have Z2370 := (m.upC 45 1 [47, 37, 13] (by decide))
  have Z2371 := (m.upC 45 1 [47, 61, 13] (by decide))
  have Z2372 := (m.upC 45 1 [41, 37, 61] (by decide))
  have Z2373 := (m.upC 45 1 [41, 37, 13] (by decide))
  have Z2374 := (m.upC 45 1 [41, 61, 13] (by decide))
  have Z2375 := (m.upC 45 1 [37, 61, 13] (by decide))
  have Z2376 := (m.lowC 45 1 [44, 47, 41, 37, 61] (by decide))
  have Z2377 := (m.lowC 45 1 [44, 47, 41, 37, 13] (by decide))
  have Z2379 := (m.lowC 45 1 [44, 47, 37, 61, 13] (by decide))
  have Z2380 := (m.lowC 45 1 [44, 41, 37, 61, 13] (by decide))
  have Z2382 := (m.sepC 46 (by decide))
  have Z2383 := (m.upC 46 0 [47, 44, 42] (by decide))
  have Z2385 := (m.upC 46 0 [47, 44, 62] (by decide))
  have Z2388 := (m.upC 46 0 [47, 42, 62] (by decide))
  have Z2389 := (m.upC 46 0 [47, 42, 14] (by decide))
  have Z2392 := (m.upC 46 0 [47, 62, 14] (by decide))
  have Z2394 := (m.upC 46 0 [44, 42, 62] (by decide))
  have Z2395 := (m.upC 46 0 [44, 42, 14] (by decide))
  have Z2401 := (m.upC 46 0 [42, 62, 14] (by decide))
  have Z2406 := (m.lowC 46 0 [47, 44, 38, 62, 14] (by decide))
  have Z2408 := (m.lowC 46 0 [44, 42, 38, 62, 14] (by decide))
  have Z2411 := (m.upC 46 1 [47, 44, 62] (by decide))
  have Z2418 := (m.upC 46 1 [47, 62, 14] (by decide))
  have Z2424 := (m.upC 46 1 [44, 62, 14] (by decide))
  have Z2430 := (m.lowC 46 1 [47, 44, 42, 38, 14] (by decide))
  have Z2434 := (m.lowC 46 1 [44, 42, 38, 62, 14] (by decide))
  have Z2435 := (m.sepC 47 (by decide))
  have Z2437 := (m.upC 47 0 [46, 45, 39] (by decide))
  have Z2456 := (m.lowC 47 0 [46, 45, 43, 39, 63] (by decide))
  have Z2458 := (m.lowC 47 0 [46, 45, 43, 63, 15] (by decide))
  have Z2460 := (m.lowC 47 0 [46, 43, 39, 63, 15] (by decide))
  have Z2461 := (m.lowC 47 0 [45, 43, 39, 63, 15] (by decide))
  have Z2468 := (m.upC 47 1 [46, 43, 15] (by decide))
  have Z2481 := (m.upC 47 1 [39, 63, 15] (by decide))
  have Z2482 := (m.lowC 47 1 [46, 45, 43, 39, 63] (by decide))
  have Z2483 := (m.lowC 47 1 [46, 45, 43, 39, 15] (by decide))
  have Z2484 := (m.lowC 47 1 [46, 45, 43, 63, 15] (by decide))
  have Z2485 := (m.lowC 47 1 [46, 45, 39, 63, 15] (by decide))
  have Z2486 := (m.lowC 47 1 [46, 43, 39, 63, 15] (by decide))
  have Z2487 := (m.lowC 47 1 [45, 43, 39, 63, 15] (by decide))
  have Z2490 := (m.upC 48 0 [49, 50, 56] (by decide))
  have Z2493 := (m.upC 48 0 [49, 52, 56] (by decide))
  have Z2497 := (m.upC 48 0 [49, 56, 16] (by decide))
  have Z2499 := (m.upC 48 0 [50, 52, 56] (by decide))
  have Z2541 := (m.sepC 49 (by decide))
  have Z2547 := (m.upC 49 0 [48, 53, 33] (by decide))
  have Z2562 := (m.lowC 49 0 [48, 51, 53, 57, 33] (by decide))
  have Z2563 := (m.lowC 49 0 [48, 51, 53, 57, 17] (by decide))
  have Z2565 := (m.lowC 49 0 [48, 51, 57, 33, 17] (by decide))
  have Z2566 := (m.lowC 49 0 [48, 53, 57, 33, 17] (by decide))
  have Z2567 := (m.lowC 49 0 [51, 53, 57, 33, 17] (by decide))
  have Z2580 := (m.upC 49 1 [51, 53, 17] (by decide))
  have Z2588 := (m.lowC 49 1 [48, 51, 53, 57, 33] (by decide))
  have Z2589 := (m.lowC 49 1 [48, 51, 53, 57, 17] (by decide))
  have Z2591 := (m.lowC 49 1 [48, 51, 57, 33, 17] (by decide))
  have Z2592 := (m.lowC 49 1 [48, 53, 57, 33, 17] (by decide))
  have Z2593 := (m.lowC 49 1 [51, 53, 57, 33, 17] (by decide))
  have Z2594 := (m.sepC 50 (by decide))
  have Z2615 := (m.lowC 50 0 [51, 48, 54, 58, 34] (by decide))
  have Z2616 := (m.lowC 50 0 [51, 48, 54, 58, 18] (by decide))
  have Z2618 := (m.lowC 50 0 [51, 48, 58, 34, 18] (by decide))
  have Z2619 := (m.lowC 50 0 [51, 54, 58, 34, 18] (by decide))
  have Z2620 := (m.lowC 50 0 [48, 54, 58, 34, 18] (by decide))
  have Z2627 := (m.upC 50 1 [51, 54, 18] (by decide))
  have Z2641 := (m.lowC 50 1 [51, 48, 54, 58, 34] (by decide))
  have Z2647 := (m.sepC 51 (by decide))
  have Z2650 := (m.upC 51 0 [50, 49, 35] (by decide))
  have Z2651 := (m.upC 51 0 [50, 49, 19] (by decide))
  have Z2657 := (m.upC 51 0 [50, 35, 19] (by decide))
  have Z2663 := (m.upC 51 0 [49, 35, 19] (by decide))
  have Z2674 := (m.upC 51 1 [50, 49, 55] (by decide))
  have Z2675 := (m.upC 51 1 [50, 49, 59] (by decide))
  have Z2676 := (m.upC 51 1 [50, 49, 35] (by decide))
  have Z2678 := (m.upC 51 1 [50, 55, 59] (by decide))
  have Z2679 := (m.upC 51 1 [50, 55, 35] (by decide))
  have Z2681 := (m.upC 51 1 [50, 59, 35] (by decide))
  have Z2684 := (m.upC 51 1 [49, 55, 59] (by decide))
  have Z2685 := (m.upC 51 1 [49, 55, 35] (by decide))
  have Z2687 := (m.upC 51 1 [49, 59, 35] (by decide))
  have Z2690 := (m.upC 51 1 [55, 59, 35] (by decide))
  have Z2696 := (m.lowC 51 1 [50, 49, 55, 35, 19] (by decide))
  have Z2700 := (m.sepC 52 (by decide))
  have Z2703 := (m.upC 52 0 [53, 54, 36] (by decide))
  have Z2706 := (m.upC 52 0 [53, 48, 36] (by decide))
  have Z2729 := (m.upC 52 1 [53, 54, 36] (by decide))
  have Z2736 := (m.upC 52 1 [53, 36, 20] (by decide))
  have Z2742 := (m.upC 52 1 [54, 36, 20] (by decide))
  have Z2748 := (m.lowC 52 1 [53, 54, 48, 60, 20] (by decide))
  have Z2753 := (m.sepC 53 (by decide))
  have Z2758 := (m.upC 53 0 [52, 49, 61] (by decide))
  have Z2770 := (m.upC 53 0 [49, 61, 37] (by decide))
  have Z2776 := (m.lowC 53 0 [52, 55, 49, 37, 21] (by decide))
  have Z2780 := (m.upC 53 1 [52, 55, 49] (by decide))
  have Z2781 := (m.upC 53 1 [52, 55, 61] (by decide))
  have Z2783 := (m.upC 53 1 [52, 55, 21] (by decide))
  have Z2784 := (m.upC 53 1 [52, 49, 61] (by decide))
  have Z2786 := (m.upC 53 1 [52, 49, 21] (by decide))
  have Z2788 := (m.upC 53 1 [52, 61, 21] (by decide))
  have Z2790 := (m.upC 53 1 [55, 49, 61] (by decide))
  have Z2791 := (m.upC 53 1 [55, 49, 37] (by decide))
  have Z2792 := (m.upC 53 1 [55, 49, 21] (by decide))
  have Z2793 := (m.upC 53 1 [55, 61, 37] (by decide))
  have Z2794 := (m.upC 53 1 [55, 61, 21] (by decide))
  have Z2795 := (m.upC 53 1 [55, 37, 21] (by decide))
  have Z2796 := (m.upC 53 1 [49, 61, 37] (by decide))
  have Z2797 := (m.upC 53 1 [49, 61, 21] (by decide))
  have Z2798 := (m.upC 53 1 [49, 37, 21] (by decide))
  have Z2799 := (m.upC 53 1 [61, 37, 21] (by decide))
  have Z2800 := (m.lowC 53 1 [52, 55, 49, 61, 37] (by decide))
  have Z2802 := (m.lowC 53 1 [52, 55, 49, 37, 21] (by decide))
  have Z2804 := (m.lowC 53 1 [52, 49, 61, 37, 21] (by decide))
  have Z2806 := (m.sepC 54 (by decide))
  have Z2817 := (m.upC 54 0 [52, 50, 62] (by decide))
  have Z2824 := (m.upC 54 0 [50, 62, 22] (by decide))
  have Z2829 := (m.lowC 54 0 [55, 52, 50, 38, 22] (by decide))
  have Z2833 := (m.upC 54 1 [55, 52, 50] (by decide))
  have Z2834 := (m.upC 54 1 [55, 52, 62] (by decide))
  have Z2836 := (m.upC 54 1 [55, 52, 22] (by decide))
  have Z2837 := (m.upC 54 1 [55, 50, 62] (by decide))
  have Z2839 := (m.upC 54 1 [55, 50, 22] (by decide))
  have Z2841 := (m.upC 54 1 [55, 62, 22] (by decide))
  have Z2843 := (m.upC 54 1 [52, 50, 62] (by decide))
  have Z2850 := (m.upC 54 1 [50, 62, 22] (by decide))
  have Z2855 := (m.lowC 54 1 [55, 52, 50, 38, 22] (by decide))
  have Z2856 := (m.lowC 54 1 [55, 52, 62, 38, 22] (by decide))
  have Z2858 := (m.lowC 54 1 [52, 50, 62, 38, 22] (by decide))
  have Z2886 := (m.upC 55 1 [54, 53, 51] (by decide))
  have Z2887 := (m.upC 55 1 [54, 53, 63] (by decide))
  have Z2890 := (m.upC 55 1 [54, 51, 63] (by decide))
  have Z2891 := (m.upC 55 1 [54, 51, 39] (by decide))
  have Z2892 := (m.upC 55 1 [54, 51, 23] (by decide))
  have Z2896 := (m.upC 55 1 [53, 51, 63] (by decide))
  have Z2902 := (m.upC 55 1 [51, 63, 39] (by decide))
  have Z2903 := (m.upC 55 1 [51, 63, 23] (by decide))
  have Z2906 := (m.lowC 55 1 [54, 53, 51, 63, 39] (by decide))
  have Z2907 := (m.lowC 55 1 [54, 53, 51, 63, 23] (by decide))
  have Z2908 := (m.lowC 55 1 [54, 53, 51, 39, 23] (by decide))
  have Z2909 := (m.lowC 55 1 [54, 53, 63, 39, 23] (by decide))
  have Z2910 := (m.lowC 55 1 [54, 51, 63, 39, 23] (by decide))
  have Z2911 := (m.lowC 55 1 [53, 51, 63, 39, 23] (by decide))
  have Z2912 := (m.pinC 56 0 (by decide))
  have Z2913 := (m.pinC 56 1 (by decide))
  have Z2919 := (m.upC 56 0 [58, 60] (by decide))
  have Z2920 := (m.upC 56 0 [58, 48] (by decide))
  have Z2922 := (m.upC 56 0 [58, 24] (by decide))
  have Z2923 := (m.upC 56 0 [60, 48] (by decide))
  have Z2925 := (m.upC 56 0 [60, 24] (by decide))
  have Z2927 := (m.upC 56 0 [48, 24] (by decide))
  have Z2929 := (m.lowC 56 0 [57, 58, 60, 48, 40, 24] (by decide))
  have Z2933 := (m.upC 56 1 [57, 40] (by decide))
  have Z2942 := (m.upC 56 1 [48, 40] (by decide))
  have Z3010 := (m.upC 58 0 [56, 62, 50] (by decide))
  have Z3011 := (m.upC 58 0 [56, 62, 42] (by decide))
  have Z3013 := (m.upC 58 0 [56, 50, 42] (by decide))
  have Z3095 := (m.upC 59 1 [63, 51, 43] (by decide))
  have Z3099 := (m.lowC 59 1 [58, 57, 63, 51, 43] (by decide))
  have Z3100 := (m.lowC 59 1 [58, 57, 63, 51, 27] (by decide))
  have Z3101 := (m.lowC 59 1 [58, 57, 63, 43, 27] (by decide))
  have Z3102 := (m.lowC 59 1 [58, 57, 51, 43, 27] (by decide))
  have Z3103 := (m.lowC 59 1 [58, 63, 51, 43, 27] (by decide))
  have Z3106 := (m.upC 60 0 [61, 62, 56] (by decide))
  have Z3110 := (m.upC 60 0 [61, 56, 52] (by decide))
  have Z3111 := (m.upC 60 0 [61, 56, 44] (by decide))
  have Z3116 := (m.upC 60 0 [62, 56, 52] (by decide))
  have Z3117 := (m.upC 60 0 [62, 56, 44] (by decide))
  have Z3158 := (m.sepC 61 (by decide))
  have Z3179 := (m.lowC 61 0 [60, 63, 57, 53, 45] (by decide))
  have Z3180 := (m.lowC 61 0 [60, 63, 57, 53, 29] (by decide))
  have Z3181 := (m.lowC 61 0 [60, 63, 57, 45, 29] (by decide))
  have Z3183 := (m.lowC 61 0 [60, 57, 53, 45, 29] (by decide))
  have Z3184 := (m.lowC 61 0 [63, 57, 53, 45, 29] (by decide))
  have Z3199 := (m.upC 61 1 [63, 53, 29] (by decide))
  have Z3205 := (m.lowC 61 1 [60, 63, 57, 53, 45] (by decide))
  have Z3206 := (m.lowC 61 1 [60, 63, 57, 53, 29] (by decide))
  have Z3207 := (m.lowC 61 1 [60, 63, 57, 45, 29] (by decide))
  have Z3208 := (m.lowC 61 1 [60, 63, 53, 45, 29] (by decide))
  have Z3209 := (m.lowC 61 1 [60, 57, 53, 45, 29] (by decide))
  have Z3211 := (m.sepC 62 (by decide))
  have Z3230 := (m.upC 62 0 [58, 46, 30] (by decide))
  have Z3231 := (m.upC 62 0 [54, 46, 30] (by decide))
  have Z3232 := (m.lowC 62 0 [63, 60, 58, 54, 46] (by decide))
  have Z3233 := (m.lowC 62 0 [63, 60, 58, 54, 30] (by decide))
  have Z3234 := (m.lowC 62 0 [63, 60, 58, 46, 30] (by decide))
  have Z3235 := (m.lowC 62 0 [63, 60, 54, 46, 30] (by decide))
  have Z3236 := (m.lowC 62 0 [63, 58, 54, 46, 30] (by decide))
  have Z3258 := (m.lowC 62 1 [63, 60, 58, 54, 46] (by decide))
  have Z3259 := (m.lowC 62 1 [63, 60, 58, 54, 30] (by decide))
  have Z3260 := (m.lowC 62 1 [63, 60, 58, 46, 30] (by decide))
  have Z3262 := (m.lowC 62 1 [63, 58, 54, 46, 30] (by decide))
  have Z3263 := (m.lowC 62 1 [60, 58, 54, 46, 30] (by decide))
  have Z3291 := (m.upC 63 1 [62, 61, 59] (by decide))
  have Z3292 := (m.upC 63 1 [62, 61, 55] (by decide))
  have Z3293 := (m.upC 63 1 [62, 61, 47] (by decide))
  have Z3294 := (m.upC 63 1 [62, 61, 31] (by decide))
  have Z3295 := (m.upC 63 1 [62, 59, 55] (by decide))
  have Z3296 := (m.upC 63 1 [62, 59, 47] (by decide))
  have Z3297 := (m.upC 63 1 [62, 59, 31] (by decide))
  have Z3298 := (m.upC 63 1 [62, 55, 47] (by decide))
  have Z3299 := (m.upC 63 1 [62, 55, 31] (by decide))
  have Z3300 := (m.upC 63 1 [62, 47, 31] (by decide))
  have Z3301 := (m.upC 63 1 [61, 59, 55] (by decide))
  have Z3302 := (m.upC 63 1 [61, 59, 47] (by decide))
  have Z3303 := (m.upC 63 1 [61, 59, 31] (by decide))
  have Z3304 := (m.upC 63 1 [61, 55, 47] (by decide))
  have Z3305 := (m.upC 63 1 [61, 55, 31] (by decide))
  have Z3307 := (m.upC 63 1 [59, 55, 47] (by decide))
  have Z3308 := (m.upC 63 1 [59, 55, 31] (by decide))
  have Z3309 := (m.upC 63 1 [59, 47, 31] (by decide))
  have Z3310 := (m.upC 63 1 [55, 47, 31] (by decide))
  have Z3311 := (m.lowC 63 1 [62, 61, 59, 55, 47] (by decide))
  have Z3314 := (m.lowC 63 1 [62, 61, 55, 47, 31] (by decide))
  have Z3315 := (m.lowC 63 1 [62, 59, 55, 47, 31] (by decide))
  have Z3316 := (m.lowC 63 1 [61, 59, 55, 47, 31] (by decide))
  have Z3317 := (m.bitC 0 0 (by decide))
  have Z3319 := (m.bitC 0 1 (by decide))
  have Z3321 := (m.bitC 0 2 (by decide))
  have Z3322 := (m.conC 2 (by decide))
  have Z3324 := (m.conC 3 (by decide))
  have Z3327 := (m.bitC 0 5 (by decide))
  have Z3328 := (m.conC 5 (by decide))
  have Z3333 := (m.conC 8 (by decide))
  have Z3335 := (m.conC 9 (by decide))
  have Z3337 := (m.conC 10 (by decide))
  have Z3339 := (m.conC 11 (by decide))
  have Z3341 := (m.conC 6 (by decide))
  have Z3353 := (m.bitC 3 2 (by decide))
  have Z3372 := (m.bitC 5 0 (by decide))
  have Z3373 := (m.bitC 5 1 (by decide))
  have Z3375 := (m.bitC 5 2 (by decide))
  have Z3380 := (m.bitC 5 5 (by decide))
  have Z3382 := (m.bitC 6 0 (by decide))
  have Z3384 := (m.bitC 6 1 (by decide))
  have Z3385 := (m.bitC 6 2 (by decide))
  have Z3386 := (m.bitC 6 3 (by decide))
  have Z3388 := (m.bitC 6 4 (by decide))
  have Z3390 := (m.bitC 6 5 (by decide))
  have Z3395 := (m.bitC 7 3 (by decide))
  have Z3408 := (m.bitC 8 4 (by decide))
  have Z3412 := (m.bitC 9 0 (by decide))
  have Z3432 := (m.bitC 11 0 (by decide))
  have Z3433 := (m.bitC 11 1 (by decide))
  have Z3434 := (m.bitC 11 2 (by decide))
  have Z3436 := (m.bitC 11 3 (by decide))
  have Z3437 := (m.bitC 11 4 (by decide))
  have Z3439 := (m.bitC 11 5 (by decide))
  have Z3446 := (m.bitC 12 3 (by decide))
  have Z3452 := (m.bitC 13 1 (by decide))
  have Z3454 := (m.bitC 13 2 (by decide))
  have Z3456 := (m.bitC 13 4 (by decide))
  have Z3458 := (m.bitC 13 5 (by decide))
  have Z3469 := (m.bitC 15 0 (by decide))
  have Z3486 := (m.bitC 16 5 (by decide))
  have Z3488 := (m.bitC 17 0 (by decide))
  have Z3508 := (m.bitC 19 0 (by decide))
  have Z3509 := (m.bitC 19 1 (by decide))
  have Z3510 := (m.bitC 19 2 (by decide))
  have Z3512 := (m.bitC 19 3 (by decide))
  have Z3514 := (m.bitC 19 4 (by decide))
  have Z3515 := (m.bitC 19 5 (by decide))
  have Z3519 := (m.bitC 20 1 (by decide))
  have Z3524 := (m.bitC 20 4 (by decide))
  have Z3545 := (m.bitC 23 0 (by decide))
  have Z3546 := (m.bitC 23 1 (by decide))
  have Z3547 := (m.bitC 23 2 (by decide))
  have Z3563 := (m.bitC 25 0 (by decide))
  have Z3564 := (m.bitC 25 1 (by decide))
  have Z3566 := (m.bitC 25 2 (by decide))
  have Z3568 := (m.bitC 25 3 (by decide))
  have Z3569 := (m.bitC 25 4 (by decide))
  have Z3570 := (m.bitC 25 5 (by decide))
  have Z3609 := (m.bitC 30 2 (by decide))
  have Z3610 := (m.bitC 30 3 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3614 := (m.bitC 31 0 (by decide))
  have Z3615 := (m.bitC 31 1 (by decide))
  have Z3616 := (m.bitC 31 2 (by decide))
  have Z3617 := (m.bitC 31 3 (by decide))
  have Z3618 := (m.bitC 31 4 (by decide))
  have Z3619 := (m.bitC 31 5 (by decide))
  have Z3620 := (m.conC 11 (by decide))
  have Z3632 := (m.bitC 33 0 (by decide))
  have Z3635 := (m.bitC 33 2 (by decide))
  have Z3645 := (m.bitC 34 2 (by decide))
  have Z3651 := (m.bitC 34 5 (by decide))
  have Z3652 := (m.bitC 35 0 (by decide))
  have Z3653 := (m.bitC 35 1 (by decide))
  have Z3654 := (m.bitC 35 2 (by decide))
  have Z3656 := (m.bitC 35 3 (by decide))
  have Z3658 := (m.bitC 35 4 (by decide))
  have Z3660 := (m.bitC 35 5 (by decide))
  have Z3663 := (m.bitC 36 1 (by decide))
  have Z3665 := (m.bitC 36 2 (by decide))
  have Z3666 := (m.bitC 36 3 (by decide))
  have Z3668 := (m.bitC 36 4 (by decide))
  have Z3670 := (m.bitC 36 5 (by decide))
  have Z3689 := (m.bitC 39 0 (by decide))
  have Z3690 := (m.bitC 39 1 (by decide))
  have Z3691 := (m.bitC 39 2 (by decide))
  have Z3696 := (m.bitC 39 5 (by decide))
  have Z3707 := (m.bitC 41 0 (by decide))
  have Z3708 := (m.bitC 41 1 (by decide))
  have Z3710 := (m.bitC 41 2 (by decide))
  have Z3712 := (m.bitC 41 3 (by decide))
  have Z3713 := (m.bitC 41 4 (by decide))
  have Z3715 := (m.bitC 41 5 (by decide))
  have Z3716 := (m.bitC 42 0 (by decide))
  have Z3718 := (m.bitC 42 1 (by decide))
  have Z3719 := (m.bitC 42 2 (by decide))
  have Z3721 := (m.bitC 42 3 (by decide))
  have Z3722 := (m.bitC 42 4 (by decide))
  have Z3724 := (m.bitC 42 5 (by decide))
  have Z3733 := (m.bitC 44 0 (by decide))
  have Z3745 := (m.bitC 45 2 (by decide))
  have Z3746 := (m.bitC 45 3 (by decide))
  have Z3753 := (m.bitC 46 2 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3757 := (m.bitC 46 5 (by decide))
  have Z3758 := (m.bitC 47 0 (by decide))
  have Z3759 := (m.bitC 47 1 (by decide))
  have Z3760 := (m.bitC 47 2 (by decide))
  have Z3761 := (m.bitC 47 3 (by decide))
  have Z3762 := (m.bitC 47 4 (by decide))
  have Z3763 := (m.conC 10 (by decide))
  have Z3764 := (m.bitC 47 5 (by decide))
  have Z3775 := (m.bitC 49 0 (by decide))
  have Z3776 := (m.bitC 49 1 (by decide))
  have Z3778 := (m.bitC 49 2 (by decide))
  have Z3780 := (m.bitC 49 3 (by decide))
  have Z3782 := (m.bitC 49 4 (by decide))
  have Z3783 := (m.bitC 49 5 (by decide))
  have Z3784 := (m.bitC 50 0 (by decide))
  have Z3786 := (m.bitC 50 1 (by decide))
  have Z3787 := (m.bitC 50 2 (by decide))
  have Z3789 := (m.bitC 50 3 (by decide))
  have Z3791 := (m.bitC 50 4 (by decide))
  have Z3792 := (m.bitC 50 5 (by decide))
  have Z3816 := (m.bitC 53 4 (by decide))
  have Z3820 := (m.bitC 54 1 (by decide))
  have Z3821 := (m.bitC 54 2 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3824 := (m.bitC 54 4 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3833 := (m.bitC 56 0 (by decide))
  have Z3835 := (m.bitC 56 1 (by decide))
  have Z3841 := (m.bitC 56 5 (by decide))
  have Z3854 := (m.conC 2 (by decide))
  have Z3861 := (m.conC 8 (by decide))
  have Z3866 := (m.conC 0 (by decide))
  have Z3868 := (m.conC 1 (by decide))
  have Z3873 := (m.bitC 61 0 (by decide))
  have Z3874 := (m.bitC 61 1 (by decide))
  have Z3875 := (m.conC 7 (by decide))
  have Z3876 := (m.bitC 61 2 (by decide))
  have Z3877 := (m.bitC 61 3 (by decide))
  have Z3878 := (m.bitC 61 4 (by decide))
  have Z3879 := (m.bitC 61 5 (by decide))
  have Z3880 := (m.bitC 62 0 (by decide))
  have Z3881 := (m.conC 6 (by decide))
  have Z3882 := (m.bitC 62 1 (by decide))
  have Z3883 := (m.bitC 62 2 (by decide))
  have Z3885 := (m.bitC 62 4 (by decide))
  have Z3886 := (m.bitC 62 5 (by decide))
  have Z3893 := (m.unitC 4 0 (by decide))
  have Z3894 := (m.unitC 4 1 (by decide))
  have Z3895 := (m.pairC 2 0 11 0 (by decide))
  have Z3897 := (m.pairC 2 0 13 0 (by decide))
  have Z3899 := (m.pairC 2 0 19 0 (by decide))
  have Z3901 := (m.pairC 2 0 21 0 (by decide))
  have Z3903 := (m.pairC 2 0 25 0 (by decide))
  have Z3909 := (m.pairC 2 0 31 0 (by decide))
  have Z3915 := (m.pairC 2 0 35 0 (by decide))
  have Z3918 := (m.pairC 2 0 38 1 (by decide))
  have Z3921 := (m.pairC 2 0 41 0 (by decide))
  have Z3923 := (m.pairC 2 0 42 0 (by decide))
  have Z3925 := (m.pairC 2 0 47 0 (by decide))
  have Z3927 := (m.pairC 2 0 49 0 (by decide))
  have Z3929 := (m.pairC 2 0 50 0 (by decide))
  have Z3931 := (m.pairC 2 0 55 0 (by decide))
  have Z3933 := (m.pairC 2 0 59 0 (by decide))
  have Z3935 := (m.pairC 2 0 61 0 (by decide))
  have Z3937 := (m.pairC 2 0 62 0 (by decide))
  have Z3939 := (m.pairC 11 0 13 0 (by decide))
  have Z3940 := (m.pairC 11 0 19 0 (by decide))
  have Z3941 := (m.pairC 11 0 21 0 (by decide))
  have Z3942 := (m.pairC 11 0 25 0 (by decide))
  have Z3945 := (m.pairC 11 0 31 0 (by decide))
  have Z3946 := (m.pairC 11 0 32 0 (by decide))
  have Z3948 := (m.pairC 11 0 35 0 (by decide))
  have Z3949 := (m.pairC 11 0 38 0 (by decide))
  have Z3950 := (m.pairC 11 0 38 1 (by decide))
  have Z3951 := (m.pairC 11 0 41 0 (by decide))
  have Z3952 := (m.pairC 11 0 42 0 (by decide))
  have Z3953 := (m.pairC 11 0 47 0 (by decide))
  have Z3954 := (m.pairC 11 0 49 0 (by decide))
  have Z3955 := (m.pairC 11 0 50 0 (by decide))
  have Z3956 := (m.pairC 11 0 55 0 (by decide))
  have Z3957 := (m.pairC 11 0 59 0 (by decide))
  have Z3958 := (m.pairC 11 0 61 0 (by decide))
  have Z3959 := (m.pairC 11 0 62 0 (by decide))
  have Z3960 := (m.pairC 13 0 19 0 (by decide))
  have Z3961 := (m.pairC 13 0 21 0 (by decide))
  have Z3962 := (m.pairC 13 0 25 0 (by decide))
  have Z3965 := (m.pairC 13 0 31 0 (by decide))
  have Z3966 := (m.pairC 13 0 32 0 (by decide))
  have Z3968 := (m.pairC 13 0 35 0 (by decide))
  have Z3969 := (m.pairC 13 0 38 0 (by decide))
  have Z3970 := (m.pairC 13 0 38 1 (by decide))
  have Z3971 := (m.pairC 13 0 41 0 (by decide))
  have Z3972 := (m.pairC 13 0 42 0 (by decide))
  have Z3973 := (m.pairC 13 0 47 0 (by decide))
  have Z3974 := (m.pairC 13 0 49 0 (by decide))
  have Z3975 := (m.pairC 13 0 50 0 (by decide))
  have Z3976 := (m.pairC 13 0 55 0 (by decide))
  have Z3977 := (m.pairC 13 0 59 0 (by decide))
  have Z3978 := (m.pairC 13 0 61 0 (by decide))
  have Z3979 := (m.pairC 13 0 62 0 (by decide))
  have Z3980 := (m.pairC 19 0 21 0 (by decide))
  have Z3981 := (m.pairC 19 0 25 0 (by decide))
  have Z3984 := (m.pairC 19 0 31 0 (by decide))
  have Z3985 := (m.pairC 19 0 32 0 (by decide))
  have Z3987 := (m.pairC 19 0 35 0 (by decide))
  have Z3988 := (m.pairC 19 0 38 0 (by decide))
  have Z3989 := (m.pairC 19 0 38 1 (by decide))
  have Z3990 := (m.pairC 19 0 41 0 (by decide))
  have Z3991 := (m.pairC 19 0 42 0 (by decide))
  have Z3992 := (m.pairC 19 0 47 0 (by decide))
  have Z3993 := (m.pairC 19 0 49 0 (by decide))
  have Z3994 := (m.pairC 19 0 50 0 (by decide))
  have Z3995 := (m.pairC 19 0 55 0 (by decide))
  have Z3996 := (m.pairC 19 0 59 0 (by decide))
  have Z3997 := (m.pairC 19 0 61 0 (by decide))
  have Z3998 := (m.pairC 19 0 62 0 (by decide))
  have Z3999 := (m.pairC 21 0 25 0 (by decide))
  have Z4002 := (m.pairC 21 0 31 0 (by decide))
  have Z4003 := (m.pairC 21 0 32 0 (by decide))
  have Z4005 := (m.pairC 21 0 35 0 (by decide))
  have Z4006 := (m.pairC 21 0 38 0 (by decide))
  have Z4007 := (m.pairC 21 0 38 1 (by decide))
  have Z4008 := (m.pairC 21 0 41 0 (by decide))
  have Z4009 := (m.pairC 21 0 42 0 (by decide))
  have Z4010 := (m.pairC 21 0 47 0 (by decide))
  have Z4011 := (m.pairC 21 0 49 0 (by decide))
  have Z4012 := (m.pairC 21 0 50 0 (by decide))
  have Z4013 := (m.pairC 21 0 55 0 (by decide))
  have Z4014 := (m.pairC 21 0 59 0 (by decide))
  have Z4015 := (m.pairC 21 0 61 0 (by decide))
  have Z4016 := (m.pairC 21 0 62 0 (by decide))
  have Z4019 := (m.pairC 25 0 31 0 (by decide))
  have Z4020 := (m.pairC 25 0 32 0 (by decide))
  have Z4022 := (m.pairC 25 0 35 0 (by decide))
  have Z4023 := (m.pairC 25 0 38 0 (by decide))
  have Z4024 := (m.pairC 25 0 38 1 (by decide))
  have Z4025 := (m.pairC 25 0 41 0 (by decide))
  have Z4026 := (m.pairC 25 0 42 0 (by decide))
  have Z4027 := (m.pairC 25 0 47 0 (by decide))
  have Z4028 := (m.pairC 25 0 49 0 (by decide))
  have Z4029 := (m.pairC 25 0 50 0 (by decide))
  have Z4030 := (m.pairC 25 0 55 0 (by decide))
  have Z4031 := (m.pairC 25 0 59 0 (by decide))
  have Z4032 := (m.pairC 25 0 61 0 (by decide))
  have Z4033 := (m.pairC 25 0 62 0 (by decide))
  have Z4065 := (m.pairC 31 0 32 0 (by decide))
  have Z4067 := (m.pairC 31 0 35 0 (by decide))
  have Z4068 := (m.pairC 31 0 38 0 (by decide))
  have Z4069 := (m.pairC 31 0 38 1 (by decide))
  have Z4070 := (m.pairC 31 0 41 0 (by decide))
  have Z4071 := (m.pairC 31 0 42 0 (by decide))
  have Z4072 := (m.pairC 31 0 47 0 (by decide))
  have Z4073 := (m.pairC 31 0 49 0 (by decide))
  have Z4074 := (m.pairC 31 0 50 0 (by decide))
  have Z4075 := (m.pairC 31 0 55 0 (by decide))
  have Z4076 := (m.pairC 31 0 59 0 (by decide))
  have Z4077 := (m.pairC 31 0 61 0 (by decide))
  have Z4078 := (m.pairC 31 0 62 0 (by decide))
  have Z4079 := (m.pairC 32 0 35 0 (by decide))
  have Z4082 := (m.pairC 32 0 38 1 (by decide))
  have Z4085 := (m.pairC 32 0 41 0 (by decide))
  have Z4087 := (m.pairC 32 0 42 0 (by decide))
  have Z4089 := (m.pairC 32 0 47 0 (by decide))
  have Z4091 := (m.pairC 32 0 49 0 (by decide))
  have Z4093 := (m.pairC 32 0 50 0 (by decide))
  have Z4095 := (m.pairC 32 0 55 0 (by decide))
  have Z4097 := (m.pairC 32 0 59 0 (by decide))
  have Z4099 := (m.pairC 32 0 61 0 (by decide))
  have Z4101 := (m.pairC 32 0 62 0 (by decide))
  have Z4103 := (m.pairC 35 0 38 0 (by decide))
  have Z4104 := (m.pairC 35 0 38 1 (by decide))
  have Z4105 := (m.pairC 35 0 41 0 (by decide))
  have Z4106 := (m.pairC 35 0 42 0 (by decide))
  have Z4107 := (m.pairC 35 0 47 0 (by decide))
  have Z4108 := (m.pairC 35 0 49 0 (by decide))
  have Z4109 := (m.pairC 35 0 50 0 (by decide))
  have Z4110 := (m.pairC 35 0 55 0 (by decide))
  have Z4111 := (m.pairC 35 0 59 0 (by decide))
  have Z4112 := (m.pairC 35 0 61 0 (by decide))
  have Z4113 := (m.pairC 35 0 62 0 (by decide))
  have Z4114 := (m.pairC 38 0 41 0 (by decide))
  have Z4115 := (m.pairC 38 1 41 0 (by decide))
  have Z4116 := (m.pairC 38 0 42 0 (by decide))
  have Z4117 := (m.pairC 38 1 42 0 (by decide))
  have Z4118 := (m.pairC 38 0 47 0 (by decide))
  have Z4119 := (m.pairC 38 1 47 0 (by decide))
  have Z4120 := (m.pairC 38 0 49 0 (by decide))
  have Z4121 := (m.pairC 38 1 49 0 (by decide))
  have Z4122 := (m.pairC 38 0 50 0 (by decide))
  have Z4123 := (m.pairC 38 1 50 0 (by decide))
  have Z4124 := (m.pairC 38 0 55 0 (by decide))
  have Z4125 := (m.pairC 38 1 55 0 (by decide))
  have Z4126 := (m.pairC 38 0 59 0 (by decide))
  have Z4127 := (m.pairC 38 1 59 0 (by decide))
  have Z4128 := (m.pairC 38 0 61 0 (by decide))
  have Z4129 := (m.pairC 38 1 61 0 (by decide))
  have Z4130 := (m.pairC 38 0 62 0 (by decide))
  have Z4131 := (m.pairC 38 1 62 0 (by decide))
  have Z4132 := (m.pairC 41 0 42 0 (by decide))
  have Z4133 := (m.pairC 41 0 47 0 (by decide))
  have Z4134 := (m.pairC 41 0 49 0 (by decide))
  have Z4135 := (m.pairC 41 0 50 0 (by decide))
  have Z4136 := (m.pairC 41 0 55 0 (by decide))
  have Z4137 := (m.pairC 41 0 59 0 (by decide))
  have Z4138 := (m.pairC 41 0 61 0 (by decide))
  have Z4139 := (m.pairC 41 0 62 0 (by decide))
  have Z4140 := (m.pairC 42 0 47 0 (by decide))
  have Z4141 := (m.pairC 42 0 49 0 (by decide))
  have Z4142 := (m.pairC 42 0 50 0 (by decide))
  have Z4143 := (m.pairC 42 0 55 0 (by decide))
  have Z4144 := (m.pairC 42 0 59 0 (by decide))
  have Z4145 := (m.pairC 42 0 61 0 (by decide))
  have Z4146 := (m.pairC 42 0 62 0 (by decide))
  have Z4147 := (m.pairC 47 0 49 0 (by decide))
  have Z4148 := (m.pairC 47 0 50 0 (by decide))
  have Z4149 := (m.pairC 47 0 55 0 (by decide))
  have Z4150 := (m.pairC 47 0 59 0 (by decide))
  have Z4151 := (m.pairC 47 0 61 0 (by decide))
  have Z4152 := (m.pairC 47 0 62 0 (by decide))
  have Z4153 := (m.pairC 49 0 50 0 (by decide))
  have Z4154 := (m.pairC 49 0 55 0 (by decide))
  have Z4155 := (m.pairC 49 0 59 0 (by decide))
  have Z4156 := (m.pairC 49 0 61 0 (by decide))
  have Z4157 := (m.pairC 49 0 62 0 (by decide))
  have Z4158 := (m.pairC 50 0 55 0 (by decide))
  have Z4159 := (m.pairC 50 0 59 0 (by decide))
  have Z4160 := (m.pairC 50 0 61 0 (by decide))
  have Z4161 := (m.pairC 50 0 62 0 (by decide))
  have Z4162 := (m.pairC 55 0 59 0 (by decide))
  have Z4163 := (m.pairC 55 0 61 0 (by decide))
  have Z4164 := (m.pairC 55 0 62 0 (by decide))
  have Z4165 := (m.pairC 59 0 61 0 (by decide))
  have Z4166 := (m.pairC 59 0 62 0 (by decide))
  have Z4167 := (m.pairC 61 0 62 0 (by decide))
  intro h22 h28 h44 h56 h58 h60 h64 h84 h89 h91 h92 h93 h95 h105 h107 h123 h125
  have u22 := negOk (f:=f) (i:=22) (fun eq => h22 ((cell (p:=z) (x:=21) (s:=0) (by decide) (by decide)).mp eq))
  have u28 := negOk (f:=f) (i:=28) (fun eq => h28 ((cell (p:=z) (x:=27) (s:=0) (by decide) (by decide)).mp eq))
  have u44 := negOk (f:=f) (i:=44) (fun eq => h44 ((cell (p:=z) (x:=43) (s:=0) (by decide) (by decide)).mp eq))
  have u56 := negOk (f:=f) (i:=56) (fun eq => h56 ((cell (p:=z) (x:=55) (s:=0) (by decide) (by decide)).mp eq))
  have u58 := negOk (f:=f) (i:=58) (fun eq => h58 ((cell (p:=z) (x:=57) (s:=0) (by decide) (by decide)).mp eq))
  have u60 := negOk (f:=f) (i:=60) (fun eq => h60 ((cell (p:=z) (x:=59) (s:=0) (by decide) (by decide)).mp eq))
  have u64 := negOk (f:=f) (i:=64) (fun eq => h64 ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mp eq))
  have u84 := negOk (f:=f) (i:=84) (fun eq => h84 ((cell (p:=z) (x:=19) (s:=1) (by decide) (by decide)).mp eq))
  have u89 := negOk (f:=f) (i:=89) (fun eq => h89 ((cell (p:=z) (x:=24) (s:=1) (by decide) (by decide)).mp eq))
  have u91 := posOk (f:=f) (i:=91) ((cell (p:=z) (x:=26) (s:=1) (by decide) (by decide)).mpr h91)
  have u92 := negOk (f:=f) (i:=92) (fun eq => h92 ((cell (p:=z) (x:=27) (s:=1) (by decide) (by decide)).mp eq))
  have u93 := posOk (f:=f) (i:=93) ((cell (p:=z) (x:=28) (s:=1) (by decide) (by decide)).mpr h93)
  have u95 := negOk (f:=f) (i:=95) (fun eq => h95 ((cell (p:=z) (x:=30) (s:=1) (by decide) (by decide)).mp eq))
  have u105 := posOk (f:=f) (i:=105) ((cell (p:=z) (x:=40) (s:=1) (by decide) (by decide)).mpr h105)
  have u107 := negOk (f:=f) (i:=107) (fun eq => h107 ((cell (p:=z) (x:=42) (s:=1) (by decide) (by decide)).mp eq))
  have u123 := negOk (f:=f) (i:=123) (fun eq => h123 ((cell (p:=z) (x:=58) (s:=1) (by decide) (by decide)).mp eq))
  have u125 := negOk (f:=f) (i:=125) (fun eq => h125 ((cell (p:=z) (x:=60) (s:=1) (by decide) (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u7 := Z300
  have u71 := Z301
  have u27 := (R u91 Z1341 91)
  have u83 := (R (R (R (R u91 (R Z1389 u89 89) 91) u92 92) u95 95) u123 123)
  have u75 := (R (R (R (R u91 (R Z1390 u89 89) 91) u92 92) u95 95) u123 123)
  have u29 := (R u93 Z1447 93)
  have u37 := Z1871
  have u101 := Z1872
  have u41 := (R u105 Z2064 105)
  have u57 := Z2912
  have u121 := Z2913
  have u122 := (R u121 (R u105 Z2933 105) 121)
  have u113 := (R u121 (R u105 Z2942 105) 121)
  have u5 := Z3893
  have u69 := Z3894
  have u67 := (R u75 (R u71 (R u65 Z125 65) 71) 75)
  have u73 := (R u105 (R u75 (R u65 Z428 65) 75) 105)
  have u11 := (R u75 Z493 75)
  have u19 := (R u83 Z917 83)
  have u97 := (R u105 (R u101 (R u65 Z1703 65) 101) 105)
  have good : Claims4 f s2481618 := ⟨⟨⟨⟨⟨(R (R u1 Z18 1) u5 5),(R Z1313 u58 58),Z2486,Z3696⟩,⟨(R u1 Z395 1),Z1734,Z2794,Z3895⟩,⟨Z703,Z1958,(R (R Z3184 u58 58) u64 64),(R (R Z3995 u56 56) u84 84)⟩,⟨Z908,(R u105 (R u101 Z2320 101) 105),Z3388,(R Z4110 u56 56)⟩⟩,⟨⟨(R u7 (R u1 Z89 1) 7),(R u93 Z1527 93),(R (R Z2591 u113 113) u122 122),Z3753⟩,⟨Z477,Z1791,Z2837,Z3937⟩,⟨Z764,Z2050,(R (R (R Z3259 u95 95) u123 123) u125 125),(R (R Z4014 u22 22) u60 60)⟩,⟨(R u93 Z1051 93),Z2354,Z3469,(R Z4126 u60 60)⟩⟩,⟨⟨(R (R Z270 u5 5) u22 22),Z1543,Z2674,Z3784⟩,⟨(R (R Z567 u11 11) u28 28),Z1870,Z2906,(R Z3957 u60 60)⟩,⟨Z791,(R (R (R Z2141 u41 41) u44 44) u58 58),Z3303,Z4033⟩,⟨Z1123,Z2376,Z3566,(R Z4142 u107 107)⟩⟩,⟨⟨(R u71 Z331 71),(R (R Z1653 u92 92) u95 95),(R u101 Z2742 101),Z3861⟩,⟨Z652,(R u37 Z1906 37),Z3095,(R Z3976 u56 56)⟩,⟨(R Z833 u19 19),Z2265,Z3327,Z4085⟩,⟨(R (R Z1205 u22 22) u56 56),Z2418,Z3645,(R Z4158 u56 56)⟩⟩⟩,⟨⟨⟨(R u1 Z39 1),(R (R (R Z1338 u89 89) u92 92) u122 122),(R u57 Z2497 57),Z3712⟩,⟨Z444,Z1750,Z2798,Z3903⟩,⟨(R u7 Z714 7),(R u37 (R u7 Z1974 7) 37),(R (R Z3207 u122 122) u125 125),(R Z3999 u22 22)⟩,⟨(R Z913 u84 84),Z2333,Z3412,Z4114⟩⟩,⟨⟨Z156,(R u93 Z1531 93),Z2615,Z3759⟩,⟨Z481,Z1818,Z2850,Z3942⟩,⟨Z772,Z2054,Z3291,Z4020⟩,⟨(R u93 Z1067 93),Z2362,Z3509,Z4130⟩⟩,⟨⟨Z290,Z1562,Z2679,Z3791⟩,⟨(R (R Z572 u28 28) u44 44),(R u37 Z1879 37),Z2910,(R Z3961 u22 22)⟩,⟨Z797,(R u105 Z2148 105),Z3308,Z4069⟩,⟨Z1129,Z2382,Z3609,(R Z4146 u107 107)⟩⟩,⟨⟨(R u7 Z339 7),(R Z1658 u92 92),Z2770,Z3874⟩,⟨Z675,(R u37 Z1910 37),(R (R (R Z3102 u92 92) u122 122) u123 123),(R (R Z3980 u22 22) u84 84)⟩,⟨Z864,Z2269,Z3337,Z4093⟩,⟨Z1222,Z2435,Z3654,(R (R Z4162 u56 56) u60 60)⟩⟩⟩,⟨⟨⟨(R u65 Z63 65),(R (R (R u93 Z1497 93) u95 95) u125 125),(R Z2562 u58 58),Z3718⟩,⟨Z453,Z1756,Z2804,Z3921⟩,⟨(R u75 (R u71 Z736 71) 75),(R u101 (R u71 Z2000 71) 101),Z3230,(R Z4006 u22 22)⟩,⟨(R u91 (R u83 Z961 83) 91),Z2341,Z3436,Z4118⟩⟩,⟨⟨Z160,(R u93 Z1535 93),(R Z2620 u19 19),Z3763⟩,⟨Z485,(R Z1840 u44 44),Z2886,Z3949⟩,⟨Z776,Z2058,Z3295,Z4025⟩,⟨Z1105,Z2368,Z3515,Z4134⟩⟩,⟨⟨(R u7 Z304 7),Z1606,Z2687,Z3821⟩,⟨Z583,(R u37 (R Z1888 u5 5) 37),(R u57 Z2922 57),Z3968⟩,⟨Z801,(R (R (R Z2193 u11 11) u41 41) u44 44),Z3314,Z4073⟩,⟨(R u83 (R u71 Z1161 71) 83),Z2389,Z3615,(R Z4150 u60 60)⟩⟩,⟨⟨(R u7 Z344 7),Z1712,Z2783,Z3878⟩,⟨Z680,(R u101 Z1932 101),(R u57 Z3111 57),(R Z3987 u84 84)⟩,⟨Z878,Z2276,Z3372,Z4101⟩,⟨(R Z1229 u84 84),(R (R Z2460 u44 44) u64 64),Z3663,(R Z4166 u60 60)⟩⟩⟩,⟨⟨⟨(R u65 Z69 65),Z1512,(R Z2567 u58 58),Z3724⟩,⟨Z457,(R Z1760 u97 97),(R Z2829 u56 56),Z3929⟩,⟨(R u75 (R u71 Z749 71) 75),(R Z2034 u56 56),(R Z3234 u64 64),(R Z4010 u22 22)⟩,⟨(R (R Z994 u19 19) u28 28),Z2346,Z3452,Z4122⟩⟩,⟨⟨Z180,Z1539,Z2650,Z3778⟩,⟨(R Z490 u73 73),Z1846,Z2892,Z3953⟩,⟨Z785,Z2117,Z3299,Z4029⟩,⟨Z1111,Z2372,Z3546,Z4138⟩⟩,⟨⟨(R u7 (R Z317 u5 5) 7),(R (R Z1628 u28 28) u64 64),(R u37 Z2703 37),Z3833⟩,⟨(R (R Z625 u5 5) u29 29),(R u101 Z1895 101),(R (R u57 (R Z2929 u41 41) 57) u58 58),(R Z3972 u107 107)⟩,⟨Z808,Z2261,Z3319,Z4077⟩,⟨(R u83 (R u71 Z1174 71) 83),Z2401,Z3619,(R Z4154 u56 56)⟩⟩,⟨⟨(R u71 Z368 71),Z1727,Z2790,Z3882⟩,⟨Z699,(R u101 Z1937 101),(R (R Z3179 u58 58) u64 64),(R (R Z3991 u84 84) u107 107)⟩,⟨Z895,(R u105 (R u101 Z2307 101) 105),Z3382,(R Z4106 u107 107)⟩,⟨Z1305,Z2482,Z3670,Z1305⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),(R (R Z1314 u28 28) u58 58),Z2487,Z3707⟩,⟨(R (R Z410 u11 11) u41 41),Z1735,Z2795,Z3897⟩,⟨Z704,(R u37 (R u7 Z1962 7) 37),Z3199,(R (R Z3996 u60 60) u84 84)⟩,⟨Z909,Z2329,Z3390,(R Z4111 u60 60)⟩⟩,⟨⟨(R u7 (R u1 Z101 1) 7),(R u93 Z1528 93),(R (R Z2592 u113 113) u122 122),Z3756⟩,⟨Z478,(R (R (R Z1813 u67 67) u97 97) u107 107),Z2839,Z3939⟩,⟨Z768,Z2051,(R (R (R Z3260 u95 95) u123 123) u125 125),(R Z4015 u22 22)⟩,⟨(R u93 Z1054 93),Z2358,Z3486,(R Z4127 u60 60)⟩⟩,⟨⟨(R (R Z272 u5 5) u22 22),Z1544,Z2675,Z3786⟩,⟨(R (R (R Z569 u11 11) u28 28) u44 44),(R u37 Z1873 37),Z2907,Z3958⟩,⟨Z794,(R (R Z2142 u41 41) u58 58),Z3304,Z4065⟩,⟨Z1124,Z2377,Z3568,(R (R Z4143 u56 56) u107 107)⟩⟩,⟨⟨(R u71 Z332 71),(R (R Z1654 u92 92) u95 95),(R (R Z2748 u113 113) u125 125),Z3866⟩,⟨Z664,(R u37 Z1907 37),(R (R Z3099 u122 122) u123 123),(R Z3977 u60 60)⟩,⟨(R u83 (R u65 Z840 65) 83),Z2266,Z3328,(R Z4087 u107 107)⟩,⟨Z1210,Z2424,Z3651,(R Z4159 u60 60)⟩⟩⟩,⟨⟨⟨(R u1 Z42 1),(R (R Z1339 u89 89) u122 122),(R u57 Z2499 57),Z3713⟩,⟨Z446,Z1752,Z2799,Z3909⟩,⟨(R u7 Z719 7),(R u101 (R u71 Z1988 71) 101),(R Z3208 u125 125),(R Z4002 u22 22)⟩,⟨(R Z914 u84 84),Z2335,Z3432,Z4115⟩⟩,⟨⟨Z157,(R u93 Z1532 93),(R Z2616 u19 19),Z3760⟩,⟨Z482,Z1819,Z2855,Z3945⟩,⟨Z773,Z2055,Z3292,Z4022⟩,⟨(R Z1072 u69 69),Z2365,Z3510,Z4131⟩⟩,⟨⟨Z291,Z1563,Z2681,Z3792⟩,⟨(R u75 Z576 75),(R u37 Z1880 37),Z2911,Z3962⟩,⟨Z798,Z2154,Z3309,Z4070⟩,⟨(R u7 Z1137 7),Z2383,Z3610,Z4147⟩⟩,⟨⟨(R u7 Z341 7),(R u37 (R u1 Z1666 1) 37),(R (R Z2776 u22 22) u56 56),Z3875⟩,⟨Z676,(R u37 Z1911 37),(R (R Z3103 u92 92) u123 123),(R Z3981 u84 84)⟩,⟨Z866,(R Z2270 u107 107),Z3339,(R Z4095 u56 56)⟩,⟨Z1223,Z2437,Z3656,(R Z4163 u56 56)⟩⟩⟩,⟨⟨⟨(R u65 Z64 65),(R (R u93 (R Z1498 u89 89) 93) u125 125),(R Z2563 u58 58),Z3719⟩,⟨Z454,Z1757,Z2806,(R Z3923 u107 107)⟩,⟨(R u71 Z740 71),Z2011,Z3231,(R Z4007 u22 22)⟩,⟨(R (R u83 (R Z966 u67 67) 83) u84 84),Z2342,Z3437,Z4119⟩⟩,⟨⟨Z161,(R u93 Z1536 93),(R u83 Z2627 83),Z3764⟩,⟨Z486,(R Z1842 u44 44),Z2887,Z3950⟩,⟨Z777,Z2059,Z3296,(R Z4026 u107 107)⟩,⟨Z1106,Z2369,Z3519,Z4135⟩⟩,⟨⟨(R u7 Z306 7),Z1608,Z2690,Z3823⟩,⟨(R Z598 u92 92),(R u101 Z1889 101),(R u57 Z2923 57),Z3969⟩,⟨Z802,(R (R (R Z2194 u11 11) u41 41) u44 44),Z3315,Z4074⟩,⟨(R u71 Z1165 71),Z2392,Z3616,Z4151⟩⟩,⟨⟨Z360,Z1723,Z2784,Z3879⟩,⟨Z682,(R u101 Z1933 101),(R u57 Z3116 57),(R Z3988 u84 84)⟩,⟨Z879,(R u37 Z2278 37),Z3373,Z4103⟩,⟨(R u57 Z1244 57),(R (R Z2461 u44 44) u64 64),Z3665,Z4167⟩⟩⟩,⟨⟨⟨(R u65 Z70 65),Z1513,Z2580,Z3733⟩,⟨Z459,Z1765,Z2833,(R Z3931 u56 56)⟩,⟨Z758,(R Z2035 u56 56),(R Z3235 u64 64),(R Z4011 u22 22)⟩,⟨(R (R Z995 u19 19) u28 28),Z2348,Z3454,Z4123⟩⟩,⟨⟨Z182,Z1540,Z2651,Z3780⟩,⟨(R u91 (R u75 Z525 75) 91),Z1865,Z2896,Z3954⟩,⟨Z787,(R (R (R Z2138 u41 41) u44 44) u58 58),Z3300,(R Z4030 u56 56)⟩,⟨Z1112,Z2373,Z3547,Z4139⟩⟩,⟨⟨(R u71 Z320 71),(R (R Z1629 u28 28) u64 64),(R u37 Z2706 37),Z3835⟩,⟨(R u93 Z628 93),(R u101 Z1896 101),(R u57 Z3010 57),Z3973⟩,⟨Z809,Z2262,Z3321,Z4078⟩,⟨Z1182,Z2406,Z3620,(R Z4155 u60 60)⟩⟩,⟨⟨(R u71 Z369 71),Z1728,Z2791,Z3883⟩,⟨Z700,(R u101 Z1939 101),(R (R Z3180 u58 58) u64 64),(R Z3992 u84 84)⟩,⟨Z897,(R u101 Z2311 101),Z3384,Z4107⟩,⟨(R (R Z1310 u28 28) u58 58),Z2483,Z3689,(R (R Z1310 u28 28) u58 58)⟩⟩⟩⟩,⟨⟨⟨⟨(R (R (R (R (R u65 Z34 65) u67 67) u69 69) u73 73) u97 97),(R (R (R Z1336 u89 89) u92 92) u122 122),(R u57 Z2490 57),Z3708⟩,⟨Z440,Z1737,Z2796,(R Z3899 u84 84)⟩,⟨Z705,(R u37 (R u7 Z1971 7) 37),(R (R Z3205 u122 122) u125 125),(R Z3997 u84 84)⟩,⟨Z910,Z2330,Z3395,Z4112⟩⟩,⟨⟨Z141,(R u93 Z1529 93),(R Z2593 u122 122),Z3757⟩,⟨Z479,(R (R Z1814 u67 67) u97 97),Z2841,(R Z3940 u84 84)⟩,⟨Z770,Z2052,(R (R Z3262 u95 95) u123 123),(R Z4016 u22 22)⟩,⟨Z1056,Z2359,Z3488,Z4128⟩⟩,⟨⟨Z285,Z1545,Z2676,Z3787⟩,⟨(R (R (R Z570 u11 11) u28 28) u44 44),(R u37 Z1874 37),Z2908,Z3959⟩,⟨Z795,(R u105 Z2144 105),Z3305,Z4067⟩,⟨Z1126,Z2379,Z3569,(R (R Z4144 u60 60) u107 107)⟩⟩,⟨⟨(R u71 (R (R Z333 u67 67) u69 69) 71),(R (R Z1655 u92 92) u95 95),Z2753,Z3868⟩,⟨Z668,(R u37 Z1908 37),(R (R (R Z3100 u92 92) u122 122) u123 123),Z3978⟩,⟨(R u65 Z843 65),Z2267,Z3333,Z4089⟩,⟨Z1212,(R Z2430 u107 107),Z3652,Z4160⟩⟩⟩,⟨⟨⟨(R u1 Z44 1),(R (R (R u93 (R Z1495 u89 89) 93) u95 95) u125 125),Z2541,Z3715⟩,⟨Z450,Z1753,Z2800,Z3915⟩,⟨(R u7 Z725 7),(R u101 (R u71 Z1997 71) 101),(R (R Z3209 u122 122) u125 125),(R Z4003 u22 22)⟩,⟨(R u91 (R u83 Z954 83) 91),Z2339,Z3433,(R Z4116 u107 107)⟩⟩,⟨⟨Z158,(R u93 Z1533 93),(R Z2618 u19 19),Z3761⟩,⟨Z483,Z1830,Z2856,Z3946⟩,⟨Z774,Z2056,Z3293,Z4023⟩,⟨Z1103,Z2366,Z3512,(R Z4132 u107 107)⟩⟩,⟨⟨Z293,(R (R Z1574 u27 27) u29 29),Z2684,Z3816⟩,⟨(R u75 Z579 75),(R u37 Z1883 37),(R u57 Z2919 57),Z3965⟩,⟨Z799,(R Z2169 u122 122),Z3310,(R Z4071 u107 107)⟩,⟨(R u7 Z1139 7),Z2385,Z3613,Z4148⟩⟩,⟨⟨(R u7 Z342 7),(R u37 (R u1 Z1672 1) 37),Z2780,Z3876⟩,⟨Z678,(R u37 Z1912 37),(R u57 Z3106 57),(R Z3984 u84 84)⟩,⟨Z868,(R Z2271 u107 107),Z3341,(R Z4097 u60 60)⟩,⟨Z1224,(R (R Z2456 u44 44) u64 64),Z3658,(R Z4164 u56 56)⟩⟩⟩,⟨⟨⟨(R u65 Z65 65),(R (R (R u93 (R Z1499 u89 89) 93) u95 95) u125 125),(R Z2565 u58 58),Z3721⟩,⟨Z455,Z1758,Z2817,Z3925⟩,⟨(R u75 (R u71 Z742 71) 75),Z2022,(R Z3232 u64 64),(R Z4008 u22 22)⟩,⟨Z982,Z2343,Z3439,Z4120⟩⟩,⟨⟨Z163,Z1537,(R (R Z2641 u113 113) u123 123),Z3775⟩,⟨(R Z487 u73 73),(R Z1843 u44 44),Z2890,Z3951⟩,⟨Z778,(R u121 (R u105 Z2096 105) 121),Z3297,Z4027⟩,⟨Z1107,Z2370,Z3524,(R Z4136 u56 56)⟩⟩,⟨⟨(R u7 Z315 7),Z1609,(R Z2696 u84 84),Z3824⟩,⟨Z599,(R u101 Z1891 101),(R u57 Z2925 57),Z3970⟩,⟨Z803,(R (R Z2195 u11 11) u44 44),Z3316,(R Z4075 u56 56)⟩,⟨(R u83 (R u71 Z1167 71) 83),Z2394,Z3617,Z4152⟩⟩,⟨⟨(R u71 Z365 71),Z1724,Z2786,Z3880⟩,⟨Z683,(R u101 Z1934 101),(R u57 Z3117 57),(R Z3989 u84 84)⟩,⟨Z884,(R Z2299 u41 41),Z3375,Z4104⟩,⟨(R u57 Z1245 57),Z2468,Z3666,(R u57 Z1245 57)⟩⟩⟩,⟨⟨⟨(R u65 Z71 65),Z1516,(R (R Z2588 u113 113) u122 122),Z3745⟩,⟨Z460,Z1773,Z2834,(R Z3933 u60 60)⟩,⟨Z761,Z2048,(R Z3236 u64 64),(R Z4012 u22 22)⟩,⟨(R Z996 u28 28),Z2349,Z3456,(R Z4124 u56 56)⟩⟩,⟨⟨Z185,Z1541,Z2657,Z3782⟩,⟨(R (R u75 (R (R Z541 u67 67) u73 73) 75) u107 107),Z1866,Z2902,Z3955⟩,⟨Z788,(R (R Z2139 u41 41) u44 44),Z3301,(R Z4031 u60 60)⟩,⟨Z1113,Z2374,Z3563,(R Z4140 u107 107)⟩⟩,⟨⟨(R u71 Z321 71),(R (R Z1631 u28 28) u64 64),(R u101 Z2729 101),Z3841⟩,⟨(R u93 Z635 93),(R u101 Z1901 101),(R u57 Z3011 57),Z3974⟩,⟨Z811,Z2263,Z3322,Z4079⟩,⟨Z1187,Z2408,Z3632,Z4156⟩⟩,⟨⟨(R u71 Z370 71),Z1729,Z2792,Z3885⟩,⟨Z701,(R u101 Z1940 101),(R (R Z3181 u58 58) u64 64),(R Z3993 u84 84)⟩,⟨Z899,(R u105 (R u101 Z2313 101) 105),Z3385,Z4108⟩,⟨(R (R Z1311 u28 28) u58 58),Z2484,Z3690,(R (R Z1311 u28 28) u58 58)⟩⟩⟩⟩,⟨⟨⟨⟨Z35,(R (R (R Z1337 u89 89) u92 92) u122 122),(R u57 Z2493 57),Z3710⟩,⟨Z443,Z1749,Z2797,(R Z3901 u22 22)⟩,⟨(R u7 Z713 7),(R u37 (R u7 Z1973 7) 37),(R (R Z3206 u122 122) u125 125),(R Z3998 u84 84)⟩,⟨(R Z911 u84 84),Z2332,Z3408,Z4113⟩⟩,⟨⟨Z155,(R u93 Z1530 93),Z2594,Z3758⟩,⟨Z480,(R (R (R Z1817 u67 67) u97 97) u107 107),Z2843,(R Z3941 u22 22)⟩,⟨Z771,Z2053,(R (R (R Z3263 u95 95) u123 123) u125 125),Z4019⟩,⟨(R u93 Z1058 93),Z2361,Z3508,Z4129⟩⟩,⟨⟨Z287,Z1546,Z2678,Z3789⟩,⟨(R (R (R Z571 u11 11) u28 28) u44 44),(R u37 Z1876 37),Z2909,(R Z3960 u84 84)⟩,⟨Z796,(R u105 Z2145 105),Z3307,Z4068⟩,⟨Z1128,Z2380,Z3570,(R Z4145 u107 107)⟩⟩,⟨⟨Z334,(R (R Z1657 u92 92) u95 95),Z2758,Z3873⟩,⟨Z671,(R u37 Z1909 37),(R (R (R Z3101 u92 92) u122 122) u123 123),Z3979⟩,⟨(R u83 (R u65 Z849 65) 83),Z2268,Z3335,Z4091⟩,⟨Z1217,(R Z2434 u107 107),Z3653,Z4161⟩⟩⟩,⟨⟨⟨(R u1 Z45 1),(R (R (R u93 (R Z1496 u89 89) 93) u95 95) u125 125),Z2547,Z3716⟩,⟨Z452,Z1755,Z2802,Z3918⟩,⟨(R u71 Z733 71),(R u101 (R u71 Z1999 71) 101),Z3211,(R Z4005 u22 22)⟩,⟨(R u91 (R u83 Z958 83) 91),Z2340,Z3434,(R Z4117 u107 107)⟩⟩,⟨⟨Z159,(R u93 Z1534 93),(R Z2619 u19 19),Z3762⟩,⟨Z484,(R Z1839 u44 44),Z2858,Z3948⟩,⟨Z775,Z2057,Z3294,Z4024⟩,⟨Z1104,Z2367,Z3514,Z4133⟩⟩,⟨⟨(R Z295 u69 69),(R (R Z1579 u27 27) u29 29),Z2685,Z3820⟩,⟨(R u75 Z581 75),(R u37 Z1885 37),(R u57 Z2920 57),Z3966⟩,⟨Z800,(R (R Z2191 u41 41) u44 44),Z3311,Z4072⟩,⟨(R u7 Z1149 7),Z2388,Z3614,(R Z4149 u56 56)⟩⟩,⟨⟨(R u7 Z343 7),(R u37 (R u1 Z1678 1) 37),Z2781,Z3877⟩,⟨Z679,(R u37 Z1913 37),(R u57 Z3110 57),(R Z3985 u84 84)⟩,⟨Z873,(R Z2274 u107 107),Z3353,Z4099⟩,⟨Z1228,(R (R Z2458 u44 44) u64 64),Z3660,(R Z4165 u60 60)⟩⟩⟩,⟨⟨⟨(R u65 Z68 65),Z1500,(R Z2566 u58 58),Z3722⟩,⟨Z456,(R Z1759 u97 97),Z2824,Z3927⟩,⟨(R u71 Z746 71),Z2029,(R Z3233 u64 64),(R (R Z4009 u22 22) u107 107)⟩,⟨(R (R Z992 u19 19) u28 28),Z2345,Z3446,Z4121⟩⟩,⟨⟨Z178,Z1538,Z2647,Z3776⟩,⟨(R Z488 u73 73),(R Z1844 u44 44),Z2891,(R Z3952 u107 107)⟩,⟨Z779,(R (R u105 (R (R Z2112 u73 73) u97 97) 105) u107 107),Z3298,Z4028⟩,⟨Z1109,Z2371,Z3545,(R Z4137 u60 60)⟩⟩,⟨⟨(R u7 Z316 7),Z1614,Z2700,Z3830⟩,⟨Z612,(R u101 Z1892 101),(R u57 Z2927 57),Z3971⟩,⟨Z804,Z2260,Z3317,(R Z4076 u60 60)⟩,⟨(R u71 Z1171 71),Z2395,Z3618,Z4153⟩⟩,⟨⟨(R u71 Z366 71),Z1726,Z2788,Z3881⟩,⟨Z688,(R u101 Z1936 101),Z3158,(R Z3990 u84 84)⟩,⟨(R Z887 u22 22),(R u101 Z2304 101),Z3380,Z4105⟩,⟨Z1288,Z2481,Z3668,Z1288⟩⟩⟩,⟨⟨⟨Z87,Z1519,(R (R Z2589 u113 113) u122 122),Z3746⟩,⟨Z462,Z1787,Z2836,Z3935⟩,⟨Z762,Z2049,(R (R Z3258 u123 123) u125 125),(R (R Z4013 u22 22) u56 56)⟩,⟨(R (R (R Z1047 u5 5) u22 22) u29 29),Z2351,Z3458,(R Z4125 u56 56)⟩⟩,⟨⟨(R (R Z188 u67 67) u84 84),Z1542,Z2663,Z3783⟩,⟨Z546,Z1869,Z2903,(R Z3956 u56 56)⟩,⟨Z790,(R (R (R Z2140 u41 41) u44 44) u58 58),Z3302,Z4032⟩,⟨Z1117,Z2375,Z3564,(R Z4141 u107 107)⟩⟩,⟨⟨(R u71 Z322 71),(R (R Z1632 u28 28) u64 64),(R u101 Z2736 101),Z3854⟩,⟨(R (R Z647 u69 69) u73 73),(R u101 (R (R Z1904 u69 69) u97 97) 101),(R u57 Z3013 57),Z3975⟩,⟨(R u1 Z819 1),Z2264,Z3324,Z4082⟩,⟨Z1199,Z2411,Z3635,Z4157⟩⟩,⟨⟨Z386,Z1732,Z2793,Z3886⟩,⟨Z702,Z1957,(R Z3183 u58 58),(R Z3994 u84 84)⟩,⟨Z907,(R u101 Z2317 101),Z3386,Z4109⟩,⟨(R (R Z1312 u28 28) u58 58),Z2485,Z3691,(R (R Z1312 u28 28) u58 58)⟩⟩⟩⟩⟩
  have baseGood := init4 good
  have checked0 : Good4 f bank0 := spliceBase (depth:=6) (n:=217) (p:=prog0) (a:=delta0) baseGood baseGood ready0
  have checked1 : Good4 f bank1 := spliceBase (depth:=6) (n:=217) (p:=prog1) (a:=delta1) baseGood checked0 ready1
  have checked2 : Good4 f bank2 := spliceBase (depth:=6) (n:=217) (p:=prog2) (a:=delta2) baseGood checked1 ready2
  exact refute (finish_target 6 217 checked2 prog3 ready3)
