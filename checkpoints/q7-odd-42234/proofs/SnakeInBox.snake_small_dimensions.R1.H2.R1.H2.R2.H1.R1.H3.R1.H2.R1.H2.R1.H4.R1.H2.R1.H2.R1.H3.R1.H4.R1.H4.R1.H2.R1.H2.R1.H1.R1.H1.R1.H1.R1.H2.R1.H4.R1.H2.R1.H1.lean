import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H3_R1_H4_R1_H4_R1_H2_R1_H2_R1_H1_R1_H1_R1_H1_R1_H2_R1_H4_R1_H2_R1
import Mathlib
namespace Q7.Orbit123444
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

def mult (z : Nat) := (adjacent 0 z).toNat + (adjacent 5 z).toNat + (adjacent 6 z).toNat
def bad (w : List Nat) (z : Nat) : Bool :=
  if w.contains z then decide (2 ≤ mult z) else decide (mult z = 0)
def costly (w : List Nat) (z : Nat) : Bool := w.contains z && decide (3 ≤ mult z)
def allowance : Nat := 1

set_option maxHeartbeats 4000000 in
set_option maxRecDepth 4096 in
theorem charge (w l : List Nat) :
    l.countP (fun z => decide (0 < mult z)) + l.countP (bad w) + l.countP (costly w) ≤
      missing w l + (l.filter w.contains).countP (adjacent 0) +
      (l.filter w.contains).countP (adjacent 5) +
      (l.filter w.contains).countP (adjacent 6) := by
  unfold missing
  induction l with
  | nil => simp
  | cons z l ih =>
    cases hz : w.contains z <;>
      simp only [List.filter_cons,hz,Bool.not_true,Bool.not_false,if_true,
        Bool.false_eq_true,if_false,List.length_cons,List.countP_cons,bad,costly,mult,
        Bool.true_and,Bool.false_and] at * <;>
      rcases Bool.eq_false_or_eq_true (adjacent 0 z) with a|a <;>
      rcases Bool.eq_false_or_eq_true (adjacent 5 z) with b|b <;>
      rcases Bool.eq_false_or_eq_true (adjacent 6 z) with c|c <;>
      simp only [a,b,c,decide_eq_true_eq,Bool.toNat_true,Bool.toNat_false,ite_true,
        Bool.false_eq_true,ite_false] <;> (repeat' split) <;> omega

def PoolCut (w : List Nat) (_ : Bool) :=
  (columns true).countP (bad w) + (columns true).countP (costly w) ≤ allowance

set_option maxHeartbeats 4000000 in
set_option maxRecDepth 4096 in
theorem geometry (w : List Nat) (bounds : ∀ x ∈ w, x < 64) (nd : w.Nodup)
    (size : w.length = 48) (pairs : paired w)
    (degree : ∀ p ∈ [0, 5, 6, 56], w.countP (adjacent p) ≤ 2) (b : Bool) : PoolCut w b := by
  have eight := balanceBoth w bounds nd size pairs true
  have paid := charge w (columns true)
  have total : (columns true).countP (fun z => decide (0 < mult z)) + allowance = 14 := by decide +kernel
  have bound (p : Nat) (hp : p ∈ [0, 5, 6, 56]) :
      ((columns true).filter w.contains).countP (adjacent p) ≤ 2 :=
    Nat.le_trans (subsetCount _ _ _ (by decide)) (degree p hp)
  have h0 := bound 0 (by decide)
  have h1 := bound 5 (by decide)
  have h2 := bound 6 (by decide)
  unfold PoolCut
  omega
end Q7.Orbit123444
namespace Q7.Orbit123444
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
    (ports : Ports p a b c d e len = [0, 5, 6, 56]) :
    let w := walk (cutsOf a b c d e len hb hc hd) p
    (∀ x, x ∈ w ↔ ∃ i, col p i = x) ∧ ∀ color : Bool, PoolCut w color := by
  have h : Trace (cutsOf a b c d e len hb hc hd) p := ⟨ord,sides p a b c d e len sh⟩
  refine ⟨h.mem,geometry _ ?_ h.nd List.length_ofFn h.pairs ?_⟩
  · intro x hx
    obtain ⟨i,rfl⟩ := (h.mem x).mp hx
    exact pack_lt (p i).2
  · intro x hx
    exact h.degree x (port_double h x (ports.symm ▸ hx))

end Q7.Orbit123444
namespace Cert123444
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
end Cert123444
namespace Cert123444
open Q7.Orbit123444
abbrev Assignment := Nat → Bool
def slot (x s : Nat) := 1+x+64*s
def endpoint (x : Nat) := 129+x
def digit (x i : Nat) := 193+12*(odd6 x).toNat + 2*i + (x.testBit i).toNat
def ports : List Nat := [0, 5, 6, 56]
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
end Cert123444
namespace Q7.Orbit123444
open Cert123444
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
end Q7.Orbit123444
namespace Q7.Orbit123444
open Cert123444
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
end Q7.Orbit123444
namespace Q7.Orbit123444
open Cert123444

variable {p : Path} {t : Cuts}

-- Three nonzero words supply bits 1, 2 and 4 of each column mask.
def encode (v x y : Nat) : List Nat :=
  (List.range 6).map fun i => (v.testBit i).toNat + 2*(x.testBit i).toNat + 4*(y.testBit i).toNat

set_option maxHeartbeats 4000000 in
set_option maxRecDepth 4096 in
theorem tuple_digits : encode 5 6 56 = [1, 2, 3, 4, 4, 4] := by decide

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
end Q7.Orbit123444

namespace Q7.Orbit123444
open Cert123444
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
    (ports : ∀ x, x ∈ Ports p a b c d e len ↔ x ∈ [0, 5, 6, 56]) :
    let w := walk (cutsOf a b c d e len hb hc hd) p
    (∀ x, x ∈ w ↔ ∃ i, col p i = x) ∧ ∀ color : Bool, PoolCut w color := by
  have h : Trace (cutsOf a b c d e len hb hc hd) p := ⟨ord,sides p a b c d e len sh⟩
  refine ⟨h.mem,geometry _ ?_ h.nd List.length_ofFn h.pairs ?_⟩
  · intro x hx
    obtain ⟨i,rfl⟩ := (h.mem x).mp hx
    exact pack_lt (p i).2
  · intro x hx
    exact h.degree x (port_double h x ((ports x).mpr hx))


end Q7.Orbit123444


open Q7.Orbit123444 Cert123444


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


-- A source-format decoder only: returns the existing certified Prog, preserving each w4.
def packedGroup : Nat → Nat → Prog
  | 0, x =>
    let mask : Nat := 1152921504606846975
    .w4 (x &&& mask) ((x >>> 60) &&& mask)
      ((x >>> 120) &&& mask) (x >>> 180)
  | d + 1, x =>
    let n := 240 * 2 ^ d
    .seq (packedGroup d (x &&& ((1 <<< n) - 1))) (packedGroup d (x >>> n))

end ReplayFast

open ReplayFast ReplayFast.Store4
private abbrev w := ReplayFast.Prog.w4
private abbrev q := ReplayFast.Prog.seq
set_option maxRecDepth 524288 in
private def s2471401 : Store4 := (node (node (node (node (node (node (lf 155653) (lf 3162371) (lf 155653) (lf 155653)) (node (lf 99517413499043) (lf 15301640199) (lf 99517413499043) (lf 99517413499043)) (lf 5570617411) (lf 52232909938767)) (node (node (lf 1302673) (lf 3457327) (lf 1302673) (lf 1302673)) (node (lf 4094009381) (lf 126455917625396) (lf 4094009381) (lf 4094009381)) (lf 12101532530700077023300) (lf 1892455)) (node (node (lf 84023517438318590189256710) (lf 3473751) (lf 84023517438318590189256710) (lf 84023517438318590189256710)) (node (lf 11363446580124630417428) (lf 15705309280) (lf 11363446580124630417428) (lf 11363446580124630417428)) (lf 16040714439) (lf 13429734148748914294828)) (node (node (lf 12684894365) (lf 3441023) (lf 12684894365) (lf 12684894365)) (lf 4094124061) (lf 122060287959190) (lf 141303419117745))) (node (node (node (lf 873787397950718084) (lf 3178761) (lf 873787397950718084) (lf 873787397950718084)) (node (lf 15503515811) (lf 12214255633) (lf 15503515811) (lf 15503515811)) (lf 55531042054213) (lf 1008928926440472734)) (node (node (lf 1319057) (lf 3522871) (lf 1319057) (lf 1319057)) (node (lf 3288719399) (lf 138550679928886) (lf 3288719399) (lf 3288719399)) (lf 8560262142083443769540) (lf 1071984270166769830)) (node (node (lf 18143619768341) (lf 3391845) (lf 18143619768341) (lf 18143619768341)) (node (lf 30239992635415) (lf 136355548954736) (lf 30239992635415) (lf 30239992635415)) (lf 132506252353743) (lf 139104396091565)) (node (node (lf 6375858207) (lf 12214255621) (lf 6375858207) (lf 6375858207)) (lf 139100906021045) (lf 123709622493337) (lf 206716307046456))) (node (node (node (lf 1368199) (lf 3195157) (lf 1368199) (lf 1368199)) (node (lf 15637733513) (lf 15435874321) (lf 15637733513) (lf 15637733513)) (lf 8412670172896167501956) (lf 8302034753247350751392)) (node (node (lf 1220629) (lf 3178821) (lf 1220629) (lf 1220629)) (node (lf 16040452267) (lf 125357748158536) (lf 16040452267) (lf 16040452267)) (lf 5167996997) (lf 136904835916005)) (node (node (lf 7969714099905612644488) (lf 3375473) (lf 7969714099905612644488) (lf 7969714099905612644488)) (lf 3825655861) (lf 6107586627) (lf 132507192090831)) (node (node (lf 2214830105) (lf 15435874309) (lf 2214830105) (lf 2214830105)) (lf 516127) (lf 1558297154224275530) (lf 1794235))) (node (node (node (lf 1417361) (lf 3195163) (lf 1417361) (lf 1417361)) (node (lf 102815948431523) (lf 119856968712216) (lf 102815948431523) (lf 102815948431523)) (lf 118211393167559) (lf 59930430971941)) (node (node (lf 117108525703317) (lf 3260747) (lf 117108525703317) (lf 117108525703317)) (node (lf 3557187603) (lf 123159664394326) (lf 3557187603) (lf 3557187603)) (lf 6376005711) (lf 16712081641)) (node (node (lf 120407194820755) (lf 3449251) (lf 120407194820755) (lf 120407194820755)) (lf 12416622745) (lf 120960776315028) (lf 62129454063665)) (node (node (lf 3422871587) (lf 12080021511) (lf 3422871587) (lf 3422871587)) (lf 4228325425) (lf 139103053717709) (lf 1153060608667254972)))) (node (node (node (node (lf 286739) (lf 3227907) (lf 286739) (lf 286739)) (node (lf 15369347237) (lf 1916935) (lf 15369347237) (lf 15369347237)) (lf 13356277955) (lf 6376087583)) (node (node (lf 1433735) (lf 3309873) (lf 1433735) (lf 1433735)) (node (lf 11611234469) (lf 138550545711156) (lf 11611234469) (lf 11611234469)) (lf 12101532530700077023240) (lf 61029808365639)) (node (node (lf 118207768879251) (lf 3391835) (lf 118207768879251) (lf 118207768879251)) (node (lf 101716973625493) (lf 126459138850916) (lf 101716973625493) (lf 101716973625493)) (lf 53331750412361) (lf 139104396091627)) (node (node (lf 14832607389) (lf 57349) (lf 14832607389) (lf 14832607389)) (lf 68723570860077) (lf 123709622509781) (lf 9445818464107209818288))) (node (node (node (lf 303109) (lf 3195149) (lf 303109) (lf 303109)) (node (lf 100617059360931) (lf 13422362641) (lf 100617059360931) (lf 100617059360931)) (lf 117111478853827) (lf 193520556818512)) (node (node (lf 1543675923) (lf 3522875) (lf 1543675923) (lf 1543675923)) (node (lf 4228243499) (lf 119859250413626) (lf 4228243499) (lf 4228243499)) (lf 8560262142083443769480) (lf 1908841)) (node (node (lf 10330320810210796666888) (lf 3408231) (lf 10330320810210796666888) (lf 10330320810210796666888)) (lf 11437233557518980268054) (lf 132506252353737) (lf 9298240007368016167084)) (node (node (lf 14966595743) (lf 13422362629) (lf 14966595743) (lf 14966595743)) (lf 1135011022429913260) (lf 136904298930377) (lf 136904835801273))) (node (node (node (lf 9740205138888510980100) (lf 3162391) (lf 9740205138888510980100) (lf 9740205138888510980100)) (node (lf 12416589961) (lf 16107044881) (lf 12416589961) (lf 12416589961)) (lf 47834058006599) (lf 9445746396616225063072)) (node (node (lf 29139004497941) (lf 3211591) (lf 29139004497941) (lf 29139004497941)) (node (lf 8781505959783715651750) (lf 136352864600136) (lf 8781505959783715651750) (lf 8781505959783715651750)) (lf 7315497029) (lf 132506789404873)) (node (node (lf 1269787) (lf 3482023) (lf 1269787) (lf 1269787)) (lf 8120639543) (lf 46734814781461) (lf 131407411994831)) (node (node (lf 87046200935750735069642768) (lf 16107044869) (lf 87046200935750735069642768) (lf 87046200935750735069642768)) (lf 4228309039) (lf 14967070875) (lf 208915598770236))) (node (node (node (lf 1417373) (lf 3211553) (lf 1417373) (lf 1417373)) (node (lf 129205167022243) (lf 15704719384) (lf 129205167022243) (lf 129205167022243)) (lf 127007486173379) (lf 13134568226422340206628)) (node (node (lf 7822122132367603810436) (lf 3260753) (lf 7822122132367603810436) (lf 7822122132367603810436)) (node (lf 3959840803) (lf 131955757547606) (lf 3959840803) (lf 3959840803)) (lf 7449731147) (lf 16040960235)) (node (node (lf 1286173) (lf 3187075) (lf 1286173) (lf 1286173)) (lf 1116994424628740248) (lf 1761367) (lf 13577312605488242360368)) (node (node (lf 11208532131) (lf 12482723847) (lf 11208532131) (lf 11208532131)) (lf 4094042145) (lf 9298154428528259072156) (lf 25636356158)))) (node (node (node (node (lf 1335429) (lf 3326211) (lf 1335429) (lf 1335429)) (node (lf 1368103) (lf 16643981319) (lf 1368103) (lf 1368103)) (lf 1613893) (lf 123710025195735)) (node (node (lf 1695919) (lf 3473717) (lf 1695919) (lf 1695919)) (node (lf 12685025453) (lf 117659958689846) (lf 12685025453) (lf 12685025453)) (lf 110514274869385) (lf 13208337187768711561254)) (node (node (lf 100615985488019) (lf 3342687) (lf 100615985488019) (lf 100615985488019)) (node (lf 103366442524820) (lf 138553766936676) (lf 103366442524820) (lf 103366442524820)) (lf 62128917192781) (lf 130307900350669)) (node (node (lf 2214846487) (lf 139269) (lf 2214846487) (lf 2214846487)) (lf 8389107765) (lf 123709622509769) (lf 811059))) (node (node (node (lf 1351813) (lf 3326221) (lf 1351813) (lf 1351813)) (node (lf 8486322024707295297670) (lf 14362001425) (lf 8486322024707295297670) (lf 8486322024707295297670)) (lf 117111747322053) (lf 193520556703776)) (node (node (lf 3422740499) (lf 3408193) (lf 3422740499) (lf 3422740499)) (node (lf 7449600047) (lf 15704997946) (lf 7449600047) (lf 7449600047)) (lf 1486237360290627659) (lf 66528037642343)) (node (node (lf 10330428900450345582600) (lf 3539303) (lf 10330428900450345582600) (lf 10330428900450345582600)) (lf 101717107859607) (lf 8855446076609772716176) (lf 7584211047)) (node (node (lf 12819095703) (lf 14362001413) (lf 12819095703) (lf 12819095703)) (lf 1564735) (lf 9150593986187843240136) (lf 136904768684216))) (node (node (node (lf 368657) (lf 3326231) (lf 368657) (lf 368657)) (node (lf 1044936279761125512) (lf 16912449553) (lf 1044936279761125512) (lf 1044936279761125512)) (lf 56630687883331) (lf 6913024067)) (node (node (lf 83417800140907063963435012) (lf 3408201) (lf 83417800140907063963435012) (lf 83417800140907063963435012)) (node (lf 11216124826914795126800) (lf 123159530176596) (lf 11216124826914795126800) (lf 11216124826914795126800)) (lf 14832771277) (lf 15638257865)) (node (node (lf 10404224882845128286226) (lf 3424627) (lf 10404224882845128286226) (lf 10404224882845128286226)) (lf 66524279119897) (lf 1531270608053633044) (lf 1080995317913600174)) (node (node (lf 725166411895472272) (lf 16912449541) (lf 725166411895472272) (lf 725166411895472272)) (lf 105015844192430) (lf 139103322218715) (lf 208915598770236))) (node (node (node (lf 253969) (lf 3227941) (lf 253969) (lf 253969)) (node (lf 1417261) (lf 100067638165556) (lf 1417261) (lf 1417261)) (lf 8486430125394151096454) (lf 130307766132933)) (node (node (lf 30238247673875) (lf 3391829) (lf 30238247673875) (lf 30238247673875)) (node (lf 33538661834789) (lf 125358956118106) (lf 33538661834789) (lf 33538661834789)) (lf 14027448523) (lf 1941613)) (node (node (lf 2214830101) (lf 3416479) (lf 2214830101) (lf 2214830101)) (lf 11584834534455804051482) (lf 1540282755446358038) (lf 132507192107185)) (node (node (lf 1351717) (lf 14227767303) (lf 1351717) (lf 1351717)) (lf 1441185969645944864) (lf 53332690034767) (lf 141304224751857)))) (node (node (node (node (lf 1597575) (lf 3482023) (lf 1597575) (lf 1597575)) (node (lf 10846928735012479320070) (lf 10200743953) (lf 10846928735012479320070) (lf 10846928735012479320070)) (lf 55530505150531) (lf 123710025162911)) (node (node (lf 270353) (lf 3408183) (lf 270353) (lf 270353)) (node (lf 15906349229) (lf 126456051843126) (lf 15906349229) (lf 15906349229)) (lf 114912455598217) (lf 128108608413863)) (node (node (lf 6715326495144419672198) (lf 3473761) (lf 6715326495144419672198) (lf 6715326495144419672198)) (node (lf 1499191) (lf 138553901154406) (lf 1499191) (lf 1499191)) (lf 101553901350691461298487312) (lf 139104396091621)) (node (node (lf 4228112411) (lf 10200743941) (lf 4228112411) (lf 4228112411)) (lf 68723570810909) (lf 119311441666201) (lf 25233924200))) (node (node (node (lf 319495) (lf 3260687) (lf 319495) (lf 319495)) (node (lf 15637733541) (lf 15033171985) (lf 15637733541) (lf 15637733541)) (lf 7822338331541218279556) (lf 141302345490593)) (node (node (lf 10134659219) (lf 3522881) (lf 10134659219) (lf 10134659219)) (node (lf 12819243183) (lf 116561655005256) (lf 12819243183) (lf 12819243183)) (lf 981897982156300482) (lf 62129454227529)) (node (node (lf 119307817394327) (lf 3162479) (lf 119307817394327) (lf 119307817394327)) (lf 101167352037526) (lf 5704933395) (lf 7449927759)) (node (node (lf 1318945) (lf 15033171973) (lf 1318945) (lf 1318945)) (lf 4228309039) (lf 9150593986187843141784) (lf 2072795))) (node (node (node (lf 630813) (lf 3473689) (lf 630813) (lf 630813)) (node (lf 32438747504683) (lf 102264782405656) (lf 32438747504683) (lf 32438747504683)) (lf 98531217821735768159698950) (lf 57731139264549)) (node (node (lf 99516339626131) (lf 3539273) (lf 99516339626131) (lf 99516339626131)) (node (lf 1080961229026328720) (lf 131955623329876) (lf 1080961229026328720) (lf 1080961229026328720)) (lf 15906611405) (lf 136904835899593)) (node (node (lf 120407194837147) (lf 3252619) (lf 120407194837147) (lf 120407194837147)) (lf 136901614297269) (lf 119311307415701) (lf 62129856946225)) (node (node (lf 2617548835) (lf 1105937) (lf 2617548835) (lf 2617548835)) (lf 860289795624386718) (lf 121510733455517) (lf 16980484317))) (node (node (node (lf 647175) (lf 3309863) (lf 647175) (lf 647175)) (node (lf 7315234859) (lf 117659824472116) (lf 7315234859) (lf 7315234859)) (lf 44535120453701) (lf 129757943210148)) (node (node (lf 47832447000599) (lf 3539285) (lf 47832447000599) (lf 47832447000599)) (node (lf 31339638464533) (lf 136354072559706) (lf 31339638464533) (lf 31339638464533)) (lf 13893198023) (lf 68727060930637)) (node (node (lf 10537361557) (lf 3539325) (lf 10537361557) (lf 10537361557)) (lf 855787295844155546) (lf 122610110881943) (lf 132507191877809)) (node (node (lf 10773348923200854310916) (lf 14630469639) (lf 10773348923200854310916) (lf 10773348923200854310916)) (lf 5033730115) (lf 6510338135) (lf 141304157634800))))) (node (node (node (node (node (lf 155655) (lf 3187075) (lf 155655) (lf 155655)) (node (lf 125905692565667) (lf 15301927012) (lf 125905692565667) (lf 125905692565667)) (lf 6644359235) (lf 6376087639)) (node (node (lf 1433745) (lf 3178801) (lf 1433745) (lf 1433745)) (node (lf 7315234853) (lf 15704948788) (lf 7315234853) (lf 7315234853)) (lf 12101424440460528091144) (lf 61029942616163)) (node (node (lf 84023517546408279781031942) (lf 3490135) (lf 84023517546408279781031942) (lf 84023517546408279781031942)) (node (lf 11363464594523139899412) (lf 131956428636256) (lf 11363464594523139899412) (lf 11363464594523139899412)) (lf 16040845519) (lf 13429788193594314162220)) (node (node (lf 14832378013) (lf 3473791) (lf 14832378013) (lf 14832378013)) (lf 8389107771) (lf 118761685827734) (lf 9445818464107210014928))) (node (node (node (lf 1089541) (lf 3211529) (lf 1089541) (lf 1089541)) (node (lf 12282355879) (lf 12215001142) (lf 12282355879) (lf 12282355879)) (lf 55531042086981) (lf 1004422578034032798)) (node (node (lf 1450129) (lf 3359035) (lf 1450129) (lf 1450129)) (node (lf 4228259887) (lf 109963645616186) (lf 4228259887) (lf 4228259887)) (lf 7969930299079227113608) (lf 127558852591782)) (node (node (lf 31337759301653) (lf 3424613) (lf 31337759301653) (lf 31337759301653)) (node (lf 34638307581975) (lf 138554572243056) (lf 34638307581975) (lf 34638307581975)) (lf 123709085556937) (lf 139104127590605)) (node (node (lf 10805829787) (lf 12214902838) (lf 10805829787) (lf 10805829787)) (lf 139100905971885) (lf 136903762026697) (lf 141303956185305))) (node (node (node (lf 1630343) (lf 3227925) (lf 1630343) (lf 1630343)) (node (lf 12416589989) (lf 15436226662) (lf 12416589989) (lf 12416589989)) (lf 1630279) (lf 9445746397716005191840)) (node (node (lf 29138736029715) (lf 3195205) (lf 29138736029715) (lf 29138736029715)) (node (lf 12819226791) (lf 126457259802696) (lf 12819226791) (lf 12819226791)) (lf 7315497035) (lf 128108608659657)) (node (node (lf 7969822186296669536392) (lf 3408241) (lf 7969822186296669536392) (lf 7969822186296669536392)) (lf 31339772813337) (lf 6107586579) (lf 132507192090799)) (node (node (lf 53328528777241) (lf 15436128358) (lf 53328528777241) (lf 53328528777241)) (lf 4228341815) (lf 1558297154224275482) (lf 138554170359994))) (node (node (node (lf 1679505) (lf 3244315) (lf 1679505) (lf 1679505)) (node (lf 129204227498147) (lf 123155503644696) (lf 129204227498147) (lf 129204227498147)) (lf 127007486189767) (lf 57731139018789)) (node (node (lf 117110136316053) (lf 3342667) (lf 117110136316053) (lf 117110136316053)) (node (lf 3959873587) (lf 125358687682646) (lf 3959873587) (lf 3959873587)) (lf 7449747535) (lf 16175145161)) (node (node (lf 837756402579759250) (lf 3473785) (lf 837756402579759250) (lf 837756402579759250)) (lf 16711622837) (lf 118761551593620) (lf 13577312605488510992464)) (node (node (lf 6644097059) (lf 12080701492) (lf 6644097059) (lf 6644097059)) (lf 4228325409) (lf 139103053717661) (lf 7449862207)))) (node (node (node (node (lf 548883) (lf 3252619) (lf 548883) (lf 548883)) (node (lf 15369412773) (lf 1917063) (lf 15369412773) (lf 15369412773)) (lf 13624713411) (lf 6376054863)) (node (node (lf 1695879) (lf 3375413) (lf 1695879) (lf 1695879)) (node (lf 12684992683) (lf 102266795671606) (lf 12684992683) (lf 12684992683)) (lf 12101532530700077006856) (lf 61029808365607)) (node (node (lf 100615985504407) (lf 3490139) (lf 100615985504407) (lf 100615985504407)) (node (lf 103915996881045) (lf 15705342052) (lf 103915996881045) (lf 103915996881045)) (lf 62128917192783) (lf 132507057873101)) (node (node (lf 8117414157133615939732) (lf 1105925) (lf 8117414157133615939732) (lf 8117414157133615939732)) (lf 68723570860061) (lf 119311441764553) (lf 9445818464106941382832))) (node (node (node (lf 565253) (lf 3244301) (lf 565253) (lf 565253)) (node (lf 127005338427555) (lf 13422960712) (lf 127005338427555) (lf 127005338427555)) (lf 125907571876035) (lf 193520556818464)) (node (node (lf 1812111379) (lf 3277117) (lf 1812111379) (lf 1812111379)) (node (lf 7449468971) (lf 123157785346106) (lf 7449468971) (lf 7449468971)) (lf 8560262142083443753096) (lf 62129454243941)) (node (node (lf 10330428900450345598996) (lf 3424615) (lf 10330428900450345598996) (lf 10330428900450345598996)) (lf 11437260579666835849238) (lf 8265082710607389065360) (lf 9298240007368015970476)) (node (node (lf 10671579287) (lf 13422862408) (lf 10671579287) (lf 10671579287)) (lf 1135011022429913244) (lf 123709622395033) (lf 140754200363224))) (node (node (node (lf 13490135177) (lf 3211543) (lf 13490135177) (lf 13490135177)) (node (lf 828759099600830600) (lf 16107315312) (lf 828759099600830600) (lf 828759099600830600)) (lf 56630151028807) (lf 6913040483)) (node (node (lf 46731190542357) (lf 3227975) (lf 46731190542357) (lf 46731190542357)) (node (lf 1450033) (lf 138551887888456) (lf 1450033) (lf 1450033)) (lf 13758980293) (lf 16175145191)) (node (node (lf 50031738724379) (lf 3506545) (lf 50031738724379) (lf 50031738724379)) (lf 66524279136281) (lf 186922681647172) (lf 131407411994799)) (node (node (lf 123705863954589) (lf 16107217008) (lf 123705863954589) (lf 123705863954589)) (lf 4228309023) (lf 999920078253801626) (lf 25502392380))) (node (node (node (lf 1679517) (lf 3277089) (lf 1679517) (lf 1679517)) (node (lf 837765199746654370) (lf 131951596797976) (lf 837765199746654370) (lf 837765199746654370)) (lf 127008023044291) (lf 13134550210374361710628)) (node (node (lf 7822230220957683957892) (lf 3342673) (lf 7822230220957683957892) (lf 7822230220957683957892)) (node (lf 3959840787) (lf 136353804124246) (lf 3959840787) (lf 3959840787)) (lf 6375989319) (lf 131407546245323)) (node (node (lf 2214830107) (lf 3219847) (lf 2214830107) (lf 2214830107)) (lf 1531963) (lf 52232641372183) (lf 13577312604388730732592)) (node (node (lf 11476967587) (lf 12483354682) (lf 11476967587) (lf 11476967587)) (lf 11806195463340117327904) (lf 9298167940976408625308) (lf 210014103650366)))) (node (node (node (node (lf 1597573) (lf 3350935) (lf 1597573) (lf 1597573)) (node (lf 56628003266595) (lf 16644104312) (lf 56628003266595) (lf 56628003266595)) (lf 46734143692867) (lf 123710025195727)) (node (node (lf 927837191354318982) (lf 3506485) (lf 927837191354318982) (lf 927837191354318982)) (node (lf 15906250925) (lf 119858981978166) (lf 15906250925) (lf 15906250925)) (lf 114912455614601) (lf 13208364209916567142438)) (node (node (lf 118208171532435) (lf 3375457) (lf 118208171532435) (lf 118208171532435)) (node (lf 101167217803412) (lf 15705358438) (lf 101167217803412) (lf 101167217803412)) (lf 62128917192777) (lf 130307900350637)) (node (node (lf 4228128799) (lf 1187845) (lf 4228128799) (lf 4228128799)) (lf 8389107757) (lf 136904298930391) (lf 679987))) (node (node (node (lf 1613957) (lf 3162383) (lf 1613957) (lf 1613957)) (node (lf 11879637157) (lf 14362484822) (lf 11879637157) (lf 11879637157)) (lf 125907840344261) (lf 141302345490653)) (node (node (lf 5570224147) (lf 3440961) (lf 5570224147) (lf 5570224147)) (node (lf 91277957943850287122169894) (lf 131953878499386) (lf 91277957943850287122169894) (lf 91277957943850287122169894)) (lf 113813212455107) (lf 62129454243913)) (node (node (lf 88520954929301) (lf 3178861) (lf 88520954929301) (lf 88520954929301)) (lf 105015642742935) (lf 5839167571) (lf 62129856897103)) (node (node (lf 14966579351) (lf 14362386518) (lf 14966579351) (lf 14966579351)) (lf 4228341815) (lf 8265118743802991411352) (lf 1153058409375531192))) (node (node (node (lf 630801) (lf 3375385) (lf 630801) (lf 630801)) (node (lf 1044936280432230536) (lf 16912621692) (lf 1044936280432230536) (lf 1044936280432230536)) (lf 56630687948871) (lf 6913024035)) (node (node (lf 83418980732527781374738436) (lf 3424585) (lf 83418980732527781374738436) (lf 83418980732527781374738436)) (node (lf 132503030849709) (lf 125358553464916) (lf 132503030849709) (lf 132503030849709)) (lf 15906513101) (lf 136905372803301)) (node (node (lf 10404368998033204142098) (lf 3473779) (lf 10404368998033204142098) (lf 10404368998033204142098)) (lf 8120639513) (lf 186922681532436) (lf 1080995317645164718)) (node (node (lf 1008894837821505680) (lf 16912523388) (lf 1008894837821505680) (lf 1008894837821505680)) (lf 105015844192414) (lf 123709890977949) (lf 17249050861))) (node (node (node (lf 385041) (lf 3162407) (lf 385041) (lf 385041)) (node (lf 3288703019) (lf 102266661453876) (lf 3288703019) (lf 3288703019)) (lf 8486466157489772093574) (lf 128108474179749)) (node (node (lf 47830433718291) (lf 3424597) (lf 47830433718291) (lf 47830433718291)) (node (lf 33538661834773) (lf 126458467762266) (lf 33538661834773) (lf 33538661834773)) (lf 14027448519) (lf 68727060930661)) (node (node (lf 4093911069) (lf 3441021) (lf 4093911069) (lf 4093911069)) (lf 11584834534455803985946) (lf 1540278906820018198) (lf 141303419363561)) (node (node (lf 55528894275619) (lf 14228185172) (lf 55528894275619) (lf 55528894275619)) (lf 1441185969377509408) (lf 6510338139) (lf 141304224751841)))) (node (node (node (node (lf 1335443) (lf 3514795) (lf 1335443) (lf 1335443)) (node (lf 10847144907794593103878) (lf 10201735192) (lf 10847144907794593103878) (lf 10847144907794593103878)) (lf 55531042021443) (lf 122610245099727)) (node (node (lf 401425) (lf 3424567) (lf 401425) (lf 401425)) (node (lf 8707709976289488486564) (lf 15704965174) (lf 8707709976289488486564) (lf 8707709976289488486564)) (lf 128107668906181) (lf 131407143297191)) (node (node (lf 7895918115861830975622) (lf 3490145) (lf 7895918115861830975622) (lf 7895918115861830975622)) (node (lf 31339772796951) (lf 16108044400) (lf 31339772796951) (lf 31339772796951)) (lf 114912858317001) (lf 132507057823949)) (node (node (lf 6375596059) (lf 10201636888) (lf 6375596059) (lf 6375596059)) (lf 95509714816837451367415836) (lf 136903762043033) (lf 206716307046456))) (node (node (node (lf 581639) (lf 3293455) (lf 581639) (lf 581639)) (node (lf 12416589991) (lf 15033573472) (lf 12416589991) (lf 12416589991)) (lf 8412634141899923931268) (lf 123709890961617)) (node (node (lf 10403094675) (lf 3547567) (lf 10403094675) (lf 10403094675)) (node (lf 16040468655) (lf 117661166649416) (lf 16040468655) (lf 16040468655)) (lf 1053955576194228418) (lf 66527500738633)) (node (node (lf 119307280490633) (lf 3285391) (lf 119307280490633) (lf 119307280490633)) (lf 855785096552431766) (lf 6107619411) (lf 7449927727)) (node (node (lf 2214846489) (lf 15033475168) (lf 2214846489) (lf 2214846489)) (lf 4228309023) (lf 9150593986187708924056) (lf 2072763))) (node (node (node (lf 630829) (lf 3490073) (lf 630829) (lf 630829)) (node (lf 1342097980676988962) (lf 109961363914776) (lf 1342097980676988962) (lf 1342097980676988962)) (lf 113812943986883) (lf 59930162520133)) (node (node (lf 117108525670547) (lf 3162443) (lf 117108525670547) (lf 117108525670547)) (node (lf 3691421747) (lf 136353669906516) (lf 3691421747) (lf 3691421747)) (lf 1695823) (lf 16712016101)) (node (node (lf 102814874558611) (lf 3375481) (lf 102814874558611) (lf 102814874558611)) (lf 12416639129) (lf 121510330671253) (lf 62129856913457)) (node (node (lf 2885984291) (lf 1187975) (lf 2885984291) (lf 2885984291)) (lf 4228358201) (lf 123709890928845) (lf 141304224653533))) (node (node (node (lf 385055) (lf 3195179) (lf 385055) (lf 385055)) (node (lf 3288703013) (lf 119858847760436) (lf 3288703013) (lf 3288703013)) (lf 57729259987013) (lf 127558718357668)) (node (node (lf 47832446984211) (lf 3359063) (lf 47832446984211) (lf 47832446984211)) (node (lf 33538661720085) (lf 138553095848026) (lf 33538661720085) (lf 33538661720085)) (lf 14966972619) (lf 68727060930605)) (node (node (lf 12684861595) (lf 3359103) (lf 12684861595) (lf 12684861595)) (lf 1548349) (lf 119311441649815) (lf 132507057856721)) (node (node (lf 11611185315) (lf 14630838362) (lf 11611185315) (lf 11611185315)) (lf 5570601027) (lf 53332690001951) (lf 141304157634784))))) (node (node (node (node (node (lf 286727) (lf 3195139) (lf 286727) (lf 286727)) (node (lf 125906229436579) (lf 15435874311) (lf 125906229436579) (lf 125906229436579)) (lf 6644392003) (lf 52232909938719)) (node (node (lf 1695889) (lf 3211569) (lf 1695889) (lf 1695889)) (node (lf 7315365933) (lf 131953475846196) (lf 7315365933) (lf 7315365933)) (lf 99135754491495030974873608) (lf 61029942616135)) (node (node (lf 87421443301523) (lf 3539287) (lf 87421443301523) (lf 87421443301523)) (node (lf 11363464596172608667668) (lf 136354475212896) (lf 11363464596172608667668) (lf 11363464596172608667668)) (lf 8781650092566125297862) (lf 13429788191944442740780)) (node (node (lf 12684861589) (lf 3506559) (lf 12684861589) (lf 12684861589)) (lf 33539064504349) (lf 999917878962077846) (lf 9445818464107210014896))) (node (node (node (lf 73733) (lf 3227913) (lf 73733) (lf 73733)) (node (lf 15503581351) (lf 12482723857) (lf 15503581351) (lf 15503581351)) (lf 97926681079912863791333380) (lf 1843297)) (node (node (lf 1712273) (lf 3391803) (lf 1712273) (lf 1712273)) (node (lf 7449485359) (lf 116560715481146) (lf 7449485359) (lf 7449485359)) (lf 8560226109437932765320) (lf 1071984270166769830)) (node (node (lf 18143619768329) (lf 3457381) (lf 18143619768329) (lf 18143619768329)) (node (lf 11437260579666835947558) (lf 138555109113976) (lf 11437260579666835947558) (lf 11437260579666835947558)) (lf 132505178579145) (lf 139104127590573)) (node (node (lf 10805829783) (lf 12482723845) (lf 10805829783) (lf 10805829783)) (lf 139100905971869) (lf 119311307448473) (lf 141303956185273))) (node (node (node (lf 1122313) (lf 3277077) (lf 1122313) (lf 1122313)) (node (lf 11879620745) (lf 1916945) (lf 11879620745) (lf 11879620745)) (lf 47833655337027) (lf 9445746397716005126304)) (node (node (lf 46730922074131) (lf 3342661) (lf 46730922074131) (lf 46730922074131)) (node (lf 16040452263) (lf 15705112648) (lf 16040452263) (lf 16040452263)) (lf 5436448837) (lf 15638257893)) (node (node (lf 7969822190145161576584) (lf 3441009) (lf 7969822190145161576584) (lf 7969822190145161576584)) (lf 66524279136309) (lf 102157552558725185994768402) (lf 132507192058063)) (node (node (lf 6509830173) (lf 1916933) (lf 6509830173) (lf 6509830173)) (lf 4228341807) (lf 1558295504352788506) (lf 2072701))) (node (node (node (lf 1286277) (lf 3277083) (lf 1286277) (lf 1286277)) (node (lf 102816082649251) (lf 125354526933016) (lf 102816082649251) (lf 102816082649251)) (lf 127008023060679) (lf 59930162274341)) (node (node (lf 117110136348821) (lf 3178833) (lf 117110136348821) (lf 117110136348821)) (node (lf 3691405347) (lf 126458199326806) (lf 3691405347) (lf 3691405347)) (lf 5302214727) (lf 16712016073)) (node (node (lf 981871590655615122) (lf 3506553) (lf 981871590655615122) (lf 981871590655615122)) (lf 136901614280857) (lf 120960574849172) (lf 13577312605488510992432)) (node (node (lf 3422904355) (lf 12214255623) (lf 3422904355) (lf 3422904355)) (lf 4228259873) (lf 8265136760400524181660) (lf 25636487262)))) (node (node (node (node (lf 9518817198302440767492) (lf 3260675) (lf 9518817198302440767492) (lf 9518817198302440767492)) (node (lf 125906229502117) (lf 16107044871) (lf 125906229502117) (lf 125906229502117)) (lf 13624729795) (lf 6376054815)) (node (node (lf 1433759) (lf 3391797) (lf 1433759) (lf 1433759)) (node (lf 15906218155) (lf 109963377180726) (lf 15906218155) (lf 15906218155)) (lf 114912455614661) (lf 13208364209916567371846)) (node (node (lf 118208171548823) (lf 3162463) (lf 118208171548823) (lf 118208171548823)) (node (lf 846777897163456660) (lf 131956697071716) (lf 846777897163456660) (lf 846777897163456660)) (lf 53331750395977) (lf 132507057873069)) (node (node (lf 1302559) (lf 1089543) (lf 1302559) (lf 1302559)) (lf 4094074925) (lf 136903762043093) (lf 9445818463007429755056))) (node (node (node (lf 1122437) (lf 3260685) (lf 1122437) (lf 1122437)) (node (lf 127005875298467) (lf 14227767313) (lf 127005875298467) (lf 127005875298467)) (lf 117111747289283) (lf 1585320401457250336)) (node (node (lf 3422724115) (lf 3350935) (lf 3422724115) (lf 3422724115)) (node (lf 4228243495) (lf 125356808634426) (lf 4228243495) (lf 4228243495)) (lf 1663051) (lf 66527500755045)) (node (node (lf 10330428896601853558792) (lf 3457383) (lf 10330428896601853558792) (lf 10330428896601853558792)) (lf 11437260579116744491030) (lf 8855378520966094717072) (lf 9298226494919463764140)) (node (node (lf 12819095707) (lf 14227767301) (lf 12819095707) (lf 12819095707)) (lf 1135011022429847708) (lf 136904298930329) (lf 140754200363192))) (node (node (node (lf 7379382255801213173892) (lf 3227927) (lf 7379382255801213173892) (lf 7379382255801213173892)) (node (lf 1044936280432230564) (lf 16643981329) (lf 1044936280432230564) (lf 1044936280432230564)) (lf 56630687899719) (lf 6778806339)) (node (node (lf 46732801155093) (lf 3342663) (lf 46732801155093) (lf 46732801155093)) (node (lf 7583703087) (lf 117661971955796) (lf 7583703087) (lf 7583703087)) (lf 15906480331) (lf 136904835915977)) (node (node (lf 50031738740763) (lf 3359091) (lf 50031738740763) (lf 50031738740763)) (lf 3825639449) (lf 186922681647124) (lf 1080995317913796814)) (node (node (lf 123705863954585) (lf 16643981317) (lf 123705863954585) (lf 123705863954585)) (lf 105015911309487) (lf 123709890978005) (lf 208915598770236))) (node (node (node (lf 1679533) (lf 3178789) (lf 1679533) (lf 1679533)) (node (lf 1053937981860438178) (lf 136349643374616) (lf 1053937981860438178) (lf 1053937981860438178)) (lf 127008023109831) (lf 13134568224772871192612)) (node (node (lf 7822230220957885309060) (lf 3342675) (lf 7822230220957885309060) (lf 7822230220957885309060)) (node (lf 1482805) (lf 138552827412566) (lf 1482805) (lf 1482805)) (lf 7449731143) (lf 15906726059)) (node (node (lf 1946378261) (lf 3375485) (lf 1946378261) (lf 1946378261)) (lf 34638710399003) (lf 1540282755446358086) (lf 141303419363565)) (node (node (lf 11476983971) (lf 13422362631) (lf 11476983971) (lf 11476983971)) (lf 1441185969646010416) (lf 1826911) (lf 210014103650366)))) (node (node (node (node (lf 1204359) (lf 3416479) (lf 1204359) (lf 1204359)) (node (lf 56628540137507) (lf 16912449543) (lf 56628540137507) (lf 56628540137507)) (lf 55530236715075) (lf 123710025195679)) (node (node (lf 1187857) (lf 3522869) (lf 1187857) (lf 1187857)) (node (lf 12684992677) (lf 123157516910646) (lf 12684992677) (lf 12684992677)) (lf 119310502125705) (lf 131407277777095)) (node (node (lf 118209782145171) (lf 3408225) (lf 118209782145171) (lf 118209782145171)) (node (lf 103366241058964) (lf 131956831289446) (lf 103366241058964) (lf 103366241058964)) (lf 101553310987325458780586000) (lf 139104127639757)) (node (node (lf 6375612447) (lf 1089553) (lf 6375612447) (lf 6375612447)) (lf 8389107741) (lf 123709622509721) (lf 203416228479026))) (node (node (node (lf 73735) (lf 3211535) (lf 73735) (lf 73735)) (node (lf 12416508069) (lf 14630469649) (lf 12416508069) (lf 12416508069)) (lf 125908377215173) (lf 141302345490649)) (node (node (lf 3422773267) (lf 3473729) (lf 3422773267) (lf 3422773267)) (node (lf 11879702699) (lf 136351925076026) (lf 11879702699) (lf 11879702699)) (lf 120410282221763) (lf 66527500755017)) (node (node (lf 101715094462613) (lf 3309933) (lf 101715094462613) (lf 101715094462613)) (lf 104465954168998) (lf 6107603027) (lf 7584211023)) (node (node (lf 14966841503) (lf 14630469637) (lf 14966841503) (lf 14966841503)) (lf 4228341791) (lf 9150593986187843240088) (lf 1153058409375531192))) (node (node (node (lf 237573) (lf 3408153) (lf 237573) (lf 237573)) (node (lf 1044936280432214152) (lf 98966247473176) (lf 1044936280432214152) (lf 1044936280432214152)) (lf 98530627489893313900199942) (lf 1876069)) (node (node (lf 99516071190675) (lf 3457353) (lf 99516071190675) (lf 99516071190675)) (node (lf 16174686383) (lf 126458065109076) (lf 16174686383) (lf 16174686383)) (lf 14832738501) (lf 132506789388489)) (node (node (lf 87421711769747) (lf 3506547) (lf 87421711769747) (lf 87421711769747)) (lf 12416639157) (lf 121510599237829) (lf 1076488969238724782)) (node (node (lf 1008894837821472912) (lf 139271) (lf 1008894837821472912) (lf 1008894837821472912)) (lf 105015844126878) (lf 121510733455565) (lf 17249050845))) (node (node (node (lf 647185) (lf 3211559) (lf 647185) (lf 647185)) (node (lf 3020251173) (lf 109963242962996) (lf 3020251173) (lf 3020251173)) (lf 8486466157489704943750) (lf 130307497435301)) (node (node (lf 30238650343447) (lf 3473749) (lf 30238650343447) (lf 30238650343447)) (node (lf 29140480991253) (lf 15705260122) (lf 29140480991253) (lf 29140480991253)) (lf 14966989007) (lf 62129722662989)) (node (node (lf 4093878293) (lf 3473789) (lf 4093878293) (lf 4093878293)) (lf 11584825526706189451290) (lf 1540282755446259734) (lf 141303419363537)) (node (node (lf 55528894341157) (lf 14362001415) (lf 55528894341157) (lf 55528894341157)) (lf 1441184869865881632) (lf 53332690034719) (lf 141304224686305)))) (node (node (node (node (lf 1597587) (lf 3547567) (lf 1597587) (lf 1597587)) (node (lf 11745419427) (lf 12080021521) (lf 11745419427) (lf 11745419427)) (lf 46734412161093) (lf 122610245099679)) (node (node (lf 663569) (lf 3473719) (lf 663569) (lf 663569)) (node (lf 1433647) (lf 131953610063926) (lf 1433647) (lf 1433647)) (lf 119310502109321) (lf 130857454854342)) (node (node (lf 7896026205551422750854) (lf 3514795) (lf 7896026205551422750854) (lf 7896026205551422750854)) (node (lf 31339772698647) (lf 16644915320) (lf 31339772698647) (lf 31339772698647)) (lf 123709085573321) (lf 132507057823917)) (node (node (lf 4228112407) (lf 12080021509) (lf 4228112407) (lf 4228112407)) (lf 103916399665325) (lf 123709622493385) (lf 25233924152))) (node (node (node (lf 1122439) (lf 3326223) (lf 1122439) (lf 1122439)) (node (lf 12416508041) (lf 15301640209) (lf 12416508041) (lf 12416508041)) (lf 8412670170696942895236) (lf 141302345474265)) (node (node (lf 10403111059) (lf 3391811) (lf 10403111059) (lf 10403111059)) (node (lf 11745452199) (lf 119860189937736) (lf 11745452199) (lf 11745452199)) (lf 1053962173398221003) (lf 66528037642313)) (node (node (lf 101715631349897) (lf 3309935) (lf 101715631349897) (lf 101715631349897)) (lf 104465886920854) (lf 5839151171) (lf 13503521126143398363182)) (node (node (lf 53328528793625) (lf 15301640197) (lf 53328528793625) (lf 53328528793625)) (lf 516151) (lf 1794139) (lf 1925339))) (node (node (node (lf 9887797121271134814212) (lf 3522841) (lf 9887797121271134814212) (lf 9887797121271134814212)) (node (lf 96218878664867) (lf 116558433779736) (lf 96218878664867) (lf 96218878664867)) (lf 118210990497987) (lf 59930162520101)) (node (node (lf 117110136283283) (lf 3195211) (lf 117110136283283) (lf 117110136283283)) (node (lf 3959857203) (lf 138552693194836) (lf 3959857203) (lf 3959857203)) (lf 5436465227) (lf 15638241481)) (node (node (lf 120407060603027) (lf 3408249) (lf 120407060603027) (lf 120407060603027)) (lf 16711622839) (lf 120960776315076) (lf 62129856716849)) (node (node (lf 3422855203) (lf 10200743943) (lf 3422855203) (lf 3422855203)) (lf 4228358193) (lf 139103322218709) (lf 141304224653501))) (node (node (node (lf 647199) (lf 3260715) (lf 647199) (lf 647199)) (node (lf 4094042157) (lf 123157382692916) (lf 4094042157) (lf 4094042157)) (lf 40136939708425) (lf 129757741613220)) (node (node (lf 47832447049751) (lf 3408215) (lf 47832447049751) (lf 47832447049751)) (node (lf 11363464596172608782372) (lf 125359358771296) (lf 11363464596172608782372) (lf 11363464596172608782372)) (lf 16040714443) (lf 68726792429645)) (node (node (lf 14832345243) (lf 3383707) (lf 14832345243) (lf 14832345243)) (lf 4094124085) (lf 122609976533143) (lf 132507057660081)) (node (node (lf 12148056227) (lf 15033171975) (lf 12148056227) (lf 12148056227)) (lf 6644342851) (lf 6510338127) (lf 141304157569248))))) (node (node (node (node (node (lf 548871) (lf 3219847) (lf 548871) (lf 548871)) (node (lf 12148121765) (lf 15436144742) (lf 12148121765) (lf 12148121765)) (lf 97322144410151951708749891) (lf 6376087631)) (node (node (lf 1302663) (lf 3244337) (lf 1302663) (lf 1302663)) (node (lf 11879686315) (lf 136351522422836) (lf 11879686315) (lf 11879686315)) (lf 12101532526851584983048) (lf 61029942616103)) (node (node (lf 100615582834835) (lf 3359067) (lf 100615582834835) (lf 100615582834835)) (node (lf 103916265447589) (lf 138553498501216) (lf 103916265447589) (lf 103916265447589)) (lf 1712209) (lf 132507057873125)) (node (node (lf 14832345237) (lf 3539327) (lf 14832345237) (lf 14832345237)) (lf 68723570860085) (lf 122060220711062) (lf 8892402629997261095088))) (node (node (node (lf 172037) (lf 3178765) (lf 172037) (lf 172037)) (node (lf 15503646887) (lf 12483436602) (lf 15503646887) (lf 15503646887)) (lf 112713432342723) (lf 53332689952801)) (node (node (lf 1204243) (lf 3440955) (lf 1204243) (lf 1204243)) (node (lf 3154468903) (lf 117660227125306) (lf 3154468903) (lf 3154468903)) (lf 8560262138234951729288) (lf 130857387475110)) (node (node (lf 31338296188951) (lf 3359079) (lf 31338296188951) (lf 31338296188951)) (lf 11437260579666835947542) (lf 132506252353741) (lf 9298240007368016167116)) (node (node (lf 12819112095) (lf 12483338298) (lf 12819112095) (lf 12819112095)) (lf 851282596235411612) (lf 136903762026649) (lf 141303956054201))) (node (node (node (lf 9739988966106397196292) (lf 3326229) (lf 9739988966106397196292) (lf 9739988966106397196292)) (node (lf 15637717129) (lf 1917073) (lf 15637717129) (lf 15637717129)) (lf 56629748359235) (lf 9445746397715736690848)) (node (node (lf 46732801122323) (lf 3162439) (lf 46732801122323) (lf 46732801122323)) (node (lf 16040583343) (lf 131954818023496) (lf 16040583343) (lf 16040583343)) (lf 7315529805) (lf 136905372803303)) (node (node (lf 7969822190145161560200) (lf 3457393) (lf 7969822190145161560200) (lf 7969822190145161560200)) (lf 3825655833) (lf 1744981) (lf 132507192058031)) (node (node (lf 6509830169) (lf 1917061) (lf 6509830169) (lf 6509830169)) (lf 4228341791) (lf 14967087323) (lf 25502392428))) (node (node (node (lf 1417349) (lf 3178785) (lf 1417349) (lf 1417349)) (node (lf 129204361715875) (lf 126454038577176) (lf 129204361715875) (lf 129204361715875)) (lf 118211393151171) (lf 13134568226422340206660)) (node (node (lf 6641530511650192507012) (lf 3211601) (lf 6641530511650192507012) (lf 6641530511650192507012)) (node (lf 3691405331) (lf 15705227350) (lf 3691405331) (lf 3691405331)) (lf 6375989323) (lf 9150666052579048063176)) (node (node (lf 981886983952629915) (lf 3539321) (lf 981886983952629915) (lf 981886983952629915)) (lf 16711622809) (lf 990910679573102740) (lf 13577312605488510795824)) (node (node (lf 6644129827) (lf 12214919222) (lf 6644129827) (lf 6644129827)) (lf 4094107681) (lf 9298167940976811278492) (lf 25636487230)))) (node (node (node (node (lf 1204357) (lf 3285391) (lf 1204357) (lf 1204357)) (node (lf 8412526040113556504708) (lf 16107233392) (lf 8412526040113556504708) (lf 8412526040113556504708)) (lf 111063963566275) (lf 105784551419033653416149022)) (node (node (lf 1695903) (lf 3424565) (lf 1695903) (lf 1695903)) (node (lf 11879686309) (lf 116560447045686) (lf 11879686309) (lf 11879686309)) (lf 128106595147973) (lf 13208364209916567371814)) (node (node (lf 118209782161559) (lf 3318163) (lf 118209782161559) (lf 118209782161559)) (node (lf 103366442524836) (lf 136354743648356) (lf 103366442524836) (lf 103366442524836)) (lf 62127843418185) (lf 139104127639781)) (node (node (lf 2214846491) (lf 1106053) (lf 2214846491) (lf 2214846491)) (lf 4094074909) (lf 119311441764505) (lf 811091))) (node (node (node (lf 1220741) (lf 3293453) (lf 1220741) (lf 1220741)) (node (lf 127005875364007) (lf 14228267092) (lf 127005875364007) (lf 127005875364007)) (lf 125908377182403) (lf 1585320401457250336)) (node (node (lf 1812127763) (lf 3375425) (lf 1812127763) (lf 1812127763)) (node (lf 7449468967) (lf 126456320278586) (lf 7449468967) (lf 7449468967)) (lf 1486230763086635074) (lf 57731273498697)) (node (node (lf 10330428900450345598984) (lf 3506535) (lf 10330428900450345598984) (lf 10330428900450345598984)) (lf 105015777091735) (lf 8855446076609906966672) (lf 1957999)) (node (node (lf 14966579355) (lf 14228168788) (lf 14966579355) (lf 14966579355)) (lf 1135011022027194524) (lf 136903761928345) (lf 140754200232120))) (node (node (node (lf 237585) (lf 3277079) (lf 237585) (lf 237585)) (node (lf 1044931881714614408) (lf 16644186232) (lf 1044931881714614408) (lf 1044931881714614408)) (lf 47834057990211) (lf 6778806307)) (node (node (lf 46732801187861) (lf 3375433) (lf 46732801187861) (lf 46732801187861)) (node (lf 7583703085) (lf 119860995244116) (lf 7583703085) (lf 7583703085)) (lf 14027432133) (lf 16712016103)) (node (node (lf 50031738707987) (lf 3391859) (lf 50031738707987) (lf 50031738707987)) (lf 8120639541) (lf 1531270608053633044) (lf 1080995317913796782)) (node (node (lf 123705863938201) (lf 16644087928) (lf 123705863938201) (lf 123705863938201)) (lf 105015911309471) (lf 123709890977997) (lf 208915598770236))) (node (node (node (lf 918828892453732484) (lf 3195173) (lf 918828892453732484) (lf 918828892453732484)) (node (lf 1053944579064422562) (lf 138548666662936) (lf 1053944579064422562) (lf 1053944579064422562)) (lf 7896134315035445444742) (lf 13134568226422339960868)) (node (node (lf 1237015) (lf 3375445) (lf 1237015) (lf 1237015)) (node (lf 31339638579237) (lf 123159932829786) (lf 31339638579237) (lf 31339638579237)) (lf 7449862223) (lf 1071986469458493610)) (node (node (lf 4093878299) (lf 3391869) (lf 4093878299) (lf 4093878299)) (lf 11584834534455804051498) (lf 12617996332616565440534) (lf 132507192107217)) (node (node (lf 93469629776035) (lf 13422878792) (lf 93469629776035) (lf 93469629776035)) (lf 1441185969646010400) (lf 53332690034775) (lf 210014103650366)))) (node (node (node (node (lf 1335431) (lf 3449251) (lf 1335431) (lf 1335431)) (node (lf 56628540203047) (lf 16912539772) (lf 56628540203047) (lf 56628540203047)) (lf 46734412128323) (lf 123710025162959)) (node (node (lf 139273) (lf 3359031) (lf 139273) (lf 139273)) (node (lf 15906218149) (lf 125356540198966) (lf 15906218149) (lf 15906218149)) (lf 128107132035269) (lf 131407277777063)) (node (node (lf 118209782210711) (lf 3440993) (lf 118209782210711) (lf 118209782210711)) (node (lf 846777897163456660) (lf 136354877866086) (lf 846777897163456660) (lf 846777897163456660)) (lf 101553901283135817486237712) (lf 139104127639725)) (node (node (lf 2080595991) (lf 1187973) (lf 2080595991) (lf 2080595991)) (lf 68723570810925) (lf 136903762043081) (lf 2039929))) (node (node (node (lf 188423) (lf 3244303) (lf 188423) (lf 188423)) (node (lf 11208532105) (lf 14630920282) (lf 11208532105) (lf 11208532105)) (lf 125908377247941) (lf 141302345490641)) (node (node (lf 5570256915) (lf 3506497) (lf 5570256915) (lf 5570256915)) (node (lf 11879702695) (lf 138550948364346) (lf 11879702695) (lf 11879702695)) (lf 129207314768067) (lf 66528037642341)) (node (node (lf 119307280507029) (lf 3342701) (lf 119307280507029) (lf 119307280507029)) (lf 104465954168982) (lf 5704933443) (lf 7584210991)) (node (node (lf 8191210140627843104918) (lf 14630821978) (lf 8191210140627843104918) (lf 8191210140627843104918)) (lf 516155) (lf 9150562459341049888920) (lf 2072811))) (node (node (node (lf 368669) (lf 3424537) (lf 368669) (lf 368669)) (node (lf 1400875) (lf 100065759117336) (lf 1400875) (lf 1400875)) (lf 98531217785703672605851654) (lf 59930430972003)) (node (node (lf 117108257235091) (lf 3490121) (lf 117108257235091) (lf 117108257235091)) (node (lf 16174686381) (lf 15705210964) (lf 16174686381) (lf 16174686381)) (lf 15906480325) (lf 16175145189)) (node (node (lf 102815008792731) (lf 3539315) (lf 102815008792731) (lf 102815008792731)) (lf 101717107974297) (lf 121510599237781) (lf 1974385)) (node (node (lf 1008894837687255184) (lf 1187847) (lf 1008894837687255184) (lf 1008894837687255184)) (lf 105015575691422) (lf 139103053766869) (lf 17249050813))) (node (node (node (lf 385031) (lf 3227943) (lf 385031) (lf 385031)) (node (lf 4094009387) (lf 116560312827956) (lf 4094009387) (lf 4094009387)) (lf 1646665) (lf 129757943210180)) (node (node (lf 47830836387863) (lf 3490133) (lf 47830836387863) (lf 47830836387863)) (node (lf 33538930286613) (lf 131956025983066) (lf 33538930286613) (lf 33538930286613)) (lf 16040730831) (lf 62129722662957)) (node (node (lf 10805813403) (lf 3506557) (lf 10805813403) (lf 10805813403)) (lf 11584834533905444192282) (lf 12617996332616565440534) (lf 141303419363505)) (node (node (lf 10773132750418740527108) (lf 14362402902) (lf 10773132750418740527108) (lf 10773132750418740527108)) (lf 4765294659) (lf 53332690001999) (lf 141303956250849)))) (node (node (node (node (lf 1597603) (lf 3383707) (lf 1597603) (lf 1597603)) (node (lf 12282290339) (lf 12080783412) (lf 12282290339) (lf 12282290339)) (lf 55530505183301) (lf 1008928926708908190)) (node (node (lf 1187977) (lf 3506487) (lf 1187977) (lf 1187977)) (node (lf 3288719403) (lf 136351656640566) (lf 3288719403) (lf 3288719403)) (lf 128106595131529) (lf 130857454854310)) (node (node (lf 1253401) (lf 3375461) (lf 1253401) (lf 1253401)) (node (lf 34638307680279) (lf 16913350780) (lf 34638307680279) (lf 34638307680279)) (lf 132505178595529) (lf 139104396091597)) (node (node (lf 6375596055) (lf 12080685108) (lf 6375596055) (lf 6375596055)) (lf 103916399665309) (lf 136904298930389) (lf 206716307046456))) (node (node (node (lf 1237127) (lf 3178773) (lf 1237127) (lf 1237127)) (node (lf 15637880999) (lf 15302008932) (lf 15637880999) (lf 15637880999)) (lf 8412670172895966150788) (lf 9445746397716005191888)) (node (node (lf 84672462880915) (lf 3457347) (lf 84672462880915) (lf 84672462880915)) (node (lf 12819226795) (lf 123158724870216) (lf 12819226795) (lf 12819226795)) (lf 1679437) (lf 132506789404901)) (node (node (lf 6789122479188201341064) (lf 3342703) (lf 6789122479188201341064) (lf 6789122479188201341064)) (lf 1515577) (lf 5839151123) (lf 132507192090855)) (node (node (lf 6509830175) (lf 15301910628) (lf 6509830175) (lf 6509830175)) (lf 516143) (lf 52232909905947) (lf 1925307))) (node (node (node (lf 1286289) (lf 3162395) (lf 1286289) (lf 1286289)) (node (lf 102816082665643) (lf 117657945423896) (lf 102816082665643) (lf 102816082665643)) (lf 127007083520195) (lf 55531981545509)) (node (node (lf 99516339658901) (lf 3244363) (lf 99516339658901) (lf 99516339658901)) (node (lf 3557187619) (lf 119861129461846) (lf 3557187619) (lf 3557187619)) (lf 5436465223) (lf 136905372803273)) (node (node (lf 102815008776339) (lf 3424633) (lf 102815008776339) (lf 102815008776339)) (lf 136901614297241) (lf 990910679573102740) (lf 62129722499121)) (node (node (lf 2886000675) (lf 10201653272) (lf 2886000675) (lf 2886000675)) (lf 4228358177) (lf 123709890928797) (lf 141304224522429))) (node (node (node (lf 9961593105864873607174) (lf 3309867) (lf 9961593105864873607174) (lf 9961593105864873607174)) (node (lf 7315267629) (lf 125356405981236) (lf 7315267629) (lf 7315267629)) (lf 57729796874311) (lf 1062977070777794724)) (node (node (lf 84022336846697872777953286) (lf 3424599) (lf 84022336846697872777953286) (lf 84022336846697872777953286)) (node (lf 11363464596172608782356) (lf 126458870415456) (lf 11363464596172608782356) (lf 11363464596172608782356)) (lf 14966972615) (lf 68726792429613)) (node (node (lf 10805813397) (lf 3408255) (lf 10805813397) (lf 10805813397)) (lf 4094124077) (lf 122060287959238) (lf 132506789224625)) (node (node (lf 15369281699) (lf 15033491552) (lf 15369281699) (lf 15369281699)) (lf 5033746499) (lf 6510338079) (lf 141303889133792))))))
set_option maxRecDepth 524288 in
private def p2471401 : Prog := (q (q (q (q (q (ReplayFast.packedGroup 6 0x8945f34cf198de214a677c359133933b62f6802b0052009c012846513821fa44bd881f10a6247c09881c713721fcc3fb863313a227242ae8435137a192c379866c99d71c6c0374ce98e0e1e1a673c6e50f61339639c87e49873264c4c5822f1871338e5ed891e987330e40494ce193821a642c14cdf860a337666a87ca97f32fe45d04cdb8bfa1fb25e8c02b00522f4266cc4350ced335e3f48603138a1ef44da4c998e3e326266acb49111d2f365e689a4999b0cfc0158025069a26745d782270f5a270435486e513522ef6666844d177a24ba658ccb118cd334e5a488f299a31cc4667c64b0d1933363548211044e1b9436d89c1135226f42268ccb8c961a42664cc671359331e32587310d561a3a662c2270d3d317e0158025175e0d643d686a90dca317c4d44cc38bf21fa2660c4650d3932fe1138c02997b1f9465dcbdb122532e60148027004a04c41828ca910a932de1618092996b23cc3188cb3902e245a658c8f70f96206c4bb4b7196e225ea657c3590f5d32b665488b09957216c40d89650f39138e27187e4995325c44464c8399061f92653c6e10916144c4e44ca58d6a1e7a651cbb1136a32863088580993f165c6434c9d91a2326e4b8892099331c840374c978f3a04c44b28c95923a216a649c7e913522ef44c24c9196861cc45ef4c8f8dbe1eaa646c4650b09322e218855c9913225c4be88ae990f1b943d54c85902e257a641cbdd16853206441885f92d2217a63fc95f12c222ca63ec6e517d131ee3f484ef0fcd31e603f8153106a21864b5886098ef00a4113820b138226f437986ab173d31d6637888a896712cc2074c7397ba1fa2638c7350fc931be40f897b0fd131b61ae833698d70d743d74c638052009c1c8830511162234631888e98cb1fdc4e48c6518ce26b42cf87b118d31aa411386db0dca27044de89a9187611343258983125a1a42633c02b004e316a632c8ef11e223cc631c81f102a205c4bd88b112e61f9c1f687590f9131860158027004a2ebc1ac87af0f5a167c2d486a9135a26a4299854f11e220544688c5f890e113411389c098bb10dc0374c5b8a66153a62cc359066d315e1c187ca98ab10b42ae4c538e4a01ba628c79f189f1f2c626c95d189725c44b74c49902a25bc3e54c4786aa0cda622cbdb1115310e2c687b098830d7461e4c3f8b1a1eba61ec22706712ec60158027176130ee3fb87e70e62272261cc6190b0130de2c687aa986b1b043d84c338b2e1eaa618c9210d1e20544944bff8c962ffa617c5f30fd130960e38c25137130b62f6858098571cbc3f34c298c3a161a60ac99113121e744ad881f12f61fa43f384ef1829309e015802712b6257440f881512f623c42a789ad184b1624611c5810bda1fa260fcc1f112d308660682fc983f207c60ec95b0f39306e1be836e98330d7419c4c17906a305639d807e912b207444a4c138b262eaa608cc0b11e1303e1808c0d911a302e40a8c0992ba1e72603cbdd0f3930165ef879c98070d5419c4c01903623da5ffc02b00520094335892117fb2054468848717f7110c2c14bf98a9e2fde492894911e92fd61808bf391ee2fc648e889297df23445f6c97111e12fae398848b0fce2f6c4674be986c61ec25f3c1c71372164c3d887ab0d3e0d8c3f9872f133a27443f3839117312f965c0889097c71c6433c4be18886161a5efc7e717bb256c5edc97d12f52f66105830e97af2e8c4ad4bd592be25844a2480f901e054a5e9c44b0d192f46325866a979f23544a48962979b1eec4e8487792b221da451c81f11452f2e4c9898b079e0f340494bc9903e256c3cf4bc78ada13b43f24bc585ba00a40138300978711945c64bc1886a12aa5dfc6c10f552ef624388d79036235a5ddc5a30f552ee6229856d09de1a325dbc7ef176b23fc4b089809767119435148cb92b2232a300c53b0c02114c2b64bb18a6a153a5c6c58b0b0521f65c6888c901f2194407887d04b52ebe1ac8338975b1b1c5d5c7f70f552ea623286cd0d452e9e432893b10f92e9616e838705f92e8e4be8926974310843354b9f8c9619a25cec6f90df601725cdc58d0b012e6616d897b1302207c40b888b115e226c17f83ef02420c9a5cbc67b0cf2135c38e806e972b19ec33c84d708712e462808b909727088436786a297230b1c0494b8f92422e364b8895c971703f407d8b509713298c0668a7c970f2274496c94912592e16060854c970703041804b81903224925bfc0f9064d2df6210854a96f7298c5bcc0f9019a15c42a68b7796e223ea5bac815111a0bfa5b9c0c70a992dc640f88ee96df207c47d856c96c700340fa8b6296db16642c14b6b906a201e02e880710512da6400800c96cf033c5b2c00d16c701744008969104d2d864ad8b5f92fa225a5aec6b70cd11c5e419896911c91c5638b871500dd2d6e1e187e696b31bcc5abc3910f912d56232857e96a7108455f4b51842a085c5a7c00d00fe20144b58834969b20d403f4b4b8f8e2d2640b8972968f0d6c0a24b45821e160a5a1c6b10f352d062328b3f844e1a8a59ec6b70f352cee06e8562967307f41894b3781c6158a59ac3490f392cce35887989663082c33d4b2f95021ac45424b2d95aa1ac456c4b2b81ca038c0378a1b068e288a594c349069e29c2593cb27161e2c5c3558b20964f2c9c58486b116192c9e35686b71629) (q (ReplayFast.packedGroup 6 0x33e46314bc58646267400089990052009c61285a70b5e26b44d48c6717962f1447b881513a2206c48a87f1112627241828513184e17e41ef862e984b328c4d08c23064626743d88c250fe22724077833707622062612c6251849328e191899d0052009c16d83011116324e40f897b17cd308e000836713312f9e2fc8cb8911b2734191899d000226640778029004e26c42cd8ccd111a26b45f389b90fe6324c6514be797ce2f144e84be7911a26b45e5881511a200ac01287f10f62272435486e518452f2e0158029004e2f9a5e2c39119ad22360158029004e00945cd85830f62110c27f86a90dca26a424388d1102a22341808bc505b626825e2cbc5134a2f2c19b4c258052009c4e887fd072230945f2830499af00a40138cde999b00044cc859b064626740778029004e0d7c4d082db0602222c40f897b0b0217b465cc3bd0fd131862fc8cc318bf2ed42b64c4792c223fa61dcb770ad92fae4be88fa96e32dc43f246278a2623cc659862886470c8c3138001133203bc5f58365184e1eba313c323186203bc5f58c3b0fe6189a61dc9b9198625ec40f891f184a20644e44c31800226641b280ef17d61ec4613c5a70b5a26b44dc8c6716e2330a5f5c3b1077a31644d04323936200044cc83650b361ebc3d880ef0646268462c8baf07621b944d486270fe21fcc4e489b917d63382191cc270fe2272435486db0d9e20644de89c10646192c3988c3117a130e65d1891e984b1aa436386d3124b30944e048198d521b6c36789bd13822f4439889250fce20644c14c27877a189e35486db0d9e1b844de89c10ffa2f446718c3a8003189c4e68353000130965e889bc982b08443494bcd84161b5c33c485b889a1a32000c627139a00a4013879d12ba20544468bcd0c4e2734000879d12b6207c4bd80f9134203bc4ce8c470762335a000c0ef0c4e27344d8800106a200a401380250f3a25744b288151036223442d8305060204c41ef8793038e309c4dc4c0f8052009c488c2db181d202e10586d703231c1c33c40018c4e27341a9899d122226844d880ef0056009c012800113121e744ad895d12ca207c40a881b12f623c442d81310322040c426880b106e30544e08c250aa626b2271c4e109c530960e389b9184a16241d88581067a185c61c4c15982a0ec4623490d92d224324c8c02b004e154a488c62701ea03bc4e6834b136200ac01380250f3a256c4ae8965103e205440d889712f623c442d8131038e26e462f8589135a153c5d88793132226241de87e70fd20c94277860f055e20f6488881380fe204c41e4c5f804a009c4e6834b0f3a259440d885b0262257440a88f112b6207c4bd89b1077a071c4dc8ca3184a26b242cc7ed07e61d7431746278c4e03e44d080ef10b2049c6668c5f18c131de289862e98bf317c62c8baf0762089c4e08c771372167c4d68c3b16e2319a63bc3b10bf231b66618c6992f6319640f89130c55317e62f8c61869a267262fc33f0f622ebc5dec6a90056009463e86cf13522ef44e048598c4e03e44d080ef18ca31a4014802710b2071c4dc859f135a31844ce8c6711ee206c4498bcd860a0e445e64859804e009409888591032235462f899d197233cc5e6c37d179931a663589a098cb268463689b90fe61fdc4e889c919ee267462c8baf06b231a41d882110b3e26b46328c6706f623d41878819124a31da67bc89118c531a662c8baf06b21ec41d8821118d133ce1c88cb898db071c6364c9d87620cda636c025004e04c4429881f12f626842fc87e911230ec46364627936203bc313812711223272653c8f1102a23446534c9d97fa165c4d4859313720cfc0158025068e268462087ad13821aa437086db139226f42898bd1193a122a5fec33f0f5d22461a3834d112226844ce83b118b122464488593137216344d6859713521e8c19f8347069a26844ce8baf18822ff44e04cb5996a154a677c8f112e224525fec02b004e2fac4e487f113a2154c47788f111e6207c40a881712f624544b987e70c621f2c3e3872f0a0e0dec378878704660c3a5f5c02b004a144c3598bea9123264c4c58347069a26844ce8c59175e088c2c1858109fe06d40494627936203bc44885930b1a26e44d68627076200ac0148027004a071c1de81311342215462c8815133a2f9e44688f106022f863c9854e8c4f164c4dc858d135a165c4d4802b004e00945f3855311de23c440f881512f623443f485ed0c4e2f842414be78056009c0128cf2912303bc4d88be7112226b464389a919ee26e43d586a9194600ac0128bfd11e1324e4e888f70722206c4498304912300a401380251736160c2f687af19fa206442c88910262324c1ef83bd060a33ba67ec7ab0d52160c221802b004a235424386e51351324e2218c9299f710242384c938f561aa40158025190e324a677ccef134133e61d883bd066e268267ac6db0f612f9e5f383b101de0ef463689a097cf26c40158027004a2f9c2c9858d137233d44d64c239352144c2454be7936203bc5f389ad19ee26e46518c2311dd33de0158027004a33d60e38cf382622154678c81511e2154a676c3590f61308e40f897b18452f9e4d880ef1326262c01380251736160c2f6844309fe33b44d48cf10262071c4dc86330c321574049840908e22f9c62089a097cf00ac01287e912f6207c46784870d52) (ReplayFast.packedGroup 6 0x11ec3cc4e3b9c6a017c03185e90b4238e61a98a1a9c6f03bc09f4e3580be018c6d885e699671af46598dbe88ff11fc3144da78e5e369a719cbc912f5369e6d387889c631cfc5234e2f87fe12ba716c3510f3938ae6dc83269c53071c3158cb399661e82713c6b51485246e48e891a9c4b02044ed80e301ba0462711c8b107dd38862518a2a9c3f10bc34ac6770d2a103a70ec0a1013e0d942d38e049c37337417e4e19870e1f2a6c5c34906a636545118a1b020e038c6c54e1797d6244a6ffc6a90f31302e605896e903f1cc43f24815814a028c6ff86a90f36256c4ae881f102a25ec4b787e50f8e1cbc37887889bff02940518dfe9c2b2cf43798d309c270e447014e118102276c09a80b90231383e4bc889505f938363b18e0b92f625064be89409c13290c6e28a2a9c0f028404f833f068a0d2c50f8a1b0b1e381607181469c072f2c3e54e018f3a293a6ffc78d0f161bc43978dfd8f8e37ee5e587e49bef34c43cd4d979b2e294c2f68df69bf31f2c6f28387144d37de6f5897b103e25b46fac7cb148e1efc1c18a269be71cc43588df199be1f926f7c96d1bdb207c4bd8deb8fd237a61db8de7944e37963df8a469bc70e446f0c62b1bbf1f2c6eecc4b1229376e050809f021e37661af81449b2f365c04280810bae177430f4bfb81de2fea6ebc2db05f93756050809f067e0d241a98a231436043c2c781449a0b043c6824dd387be18aa6e8c81f12b61e626e7c0a501461fc4363878a9b9b37243c44dcb8e5e1f926e4c6f10ccd371e35e8dbf19661e626e2c0a5013e119436685970951370e2cb87b09b8303341804dbf8a2618a26dec3bd197236ee1928db9930236de4b0889a9b6b26046d9c9611255365e52387b71b2d36c63db8a469b5f03346d6cc110a993696050809f067e0d446d24dab876e36a63dd8a269b4f1c245234da59436368e08781449b430d4c3ce4d979b2e018c02f85eb0c2217a26cfc44d0a2615b447d881f122618a26cec903123a227a6cdc8fd12e2253a679ccf311e13666299844d16ef10842b68b770a95365e04280810b8e188a6cac0a1013e0cfc1a981451435364e1a981c70f3a18ac659ccb312bd36461bd87ca987730ec6bb4d8f81f2071c2b88c6598ca23ea6c6c1c70c55362e050809f0102276c08d811d06ae051a6c4cbeb12b5361e07c85709037206c4814d8591de03e440f88fb0ae135f66be82fe9b0714cc2a54d818146027c6bfc35d1a2d35f65f5888a9af7110c2524d7986c61eb26bbc5330a9933e667c86689a5f028c04f833f069634ba6bac22d0d4535ce0e38c769ae31eec3dc8a27146e35be1db8c2e91731aa412a481d903a22e26b6c5f90fc92d265a489229ad70d641874d698a261d8a6b3c5130ed53596051809f06ba09526b1c6ad0f31358620f86669abf03e46aec3b3064d1a5e34b833c9ab714dc29c8b649ab31b1c3f887ac912f225c4be88529aaf03041894d558e5e1a726a9c33f1aa30ef4195447d8ae611f40964d4f83820324095480592d620126a6c1c707e9352e0e28b6b96d601fa6a4c4430ae5351e07c85729a8b0a0413d83f49a870b6c1934d4186c6095262dc0cd18b534fe1be83ee9a7b0d3c16e837d05f934ee368869c9a73089c19e4d37904e017269ac345144534ce331854e9a632d2c4af4d2f84a6089c5114d2d8a6634ae066854c9a531aec5b4c4210ccd200e4018b689a4f11342b64d258f3203344b28c010a99348e1c887ca9a430b7468fc0cd05fd3476210866717ee152a49ec07f0e7a20ec487893c96db043c5b64d1b876e1faa46dc96911b50eae20584cb087d0ea61d58069075134663e5896d103e25ec5ad4d17844e094a68ac4d3099e19da689c74704561a7a658c46d196105660ac85ca9a23135421c4d0f8b2e16a45704d0d89aa10fa685c67b137d34262d586469a0f118c34e4d058b1e160a681c1a7066d3406232858299ff082c1894cfd869e1e7267ccb8f0f3133de3c682bb0f0533ce40a89150c55338e4ae879899c3087c19c4cdf9302335e642879891ab252446a4ccd97be1e62664c61708c21612658c7450d39329e3788676994710242ae4c638bde18aa618c0ef1879309e1088324984b0f0c6614c23854a0fca5fecbed12b92ef647b881b8f36206c4b249218096050a40bc3bd0fcd0f8621a856286470d943d7431d939a0c8c18e800113320f8440b8bfc9033084419c48178d5200ac01285a70b5e16b42cd89ad135226e44d88ca718cd0f8619f87ac863b0c8c4e6831d177a1aa436d86cf0dca1b844de89c1135227245e889211246205440b894312e62d644e887f313721cc4289876907c220625e2cbcb0f8d2ef619f800113322ef44d887b10b4e16bc2d68bc5135a26a44dc88f1102a245461189d10fe227242898c270bf20f8c3174c23872232c25e5cbdb12d92ef60008999111b166c3d8431d933a0c8c4e68bcb067e22343d180ef063a26845d787a317790c76354831d0db61b3c63e89bd138226a4325844d17a22ffe61c8690979726c44e68323067e267444687a30d5203bc36d86cf18fa26f44e08bff1351223600089990f62166c61889b0864727341918001133222344d88367005600943d686a90f5e16bc2d68bc51352329c4dc4bc58b4e3322446c0011332166c61187ae86472734191899d01de22346118bc513721fcc3fb89d11392))) (q (q (ReplayFast.packedGroup 6 0x3c3606082fe9e171e4c6c34f0991ce230e4b588c29e0f1b943d64f058dca1ece2d787b29e0702ec0bc80ea9e0307ac1074eff8e5e110c34e4efd809616bc0a24efb81f2297277ccbb51b0d3bde02584aa9deb2f2c3e44ef38f7e09b24b7c97112de1f22778c5af0f613bbe10a86530d1d3bb637285970f651c5e28b871700fd3bae2f98df09dd317b42bf4ee39dc61a324a0c6db0f59249e4a089269dcf1b946e14ee58a762b3a771c78f0ae53b863df8ad69dbf1d9476ec7c91db7312c4a14ed9886619da675c9810fc91ca638e8cea8e4f1c9c0368728918f25a44634ed7844e0cd276ac2e307860dc2769c22d06790f4e0d881b517350f461e9808d07a13b4635a844d0f3236242ba4e8192e6245c74087ca9d9f18343f44ecd8f223b2e73c87e69d9311bc27985010f0d3b1e1e78b909d8b0b041364ec38bc617840374ec18be6364a75fc06b00da0e9a75ec1b507a93aee356879b17ae1a4275cc313061e06140744eb787062ac25cacb951d6b00cc33d4eb389a614aa68ec64b1a393ac617183b306493abe3708d78929f253c3ca4ead88f218a2755c1ff0cf132de0208cb69d5300bc01985629d4f14d45be4ea58b2e323a751c291074d3a8616e82db15153a7e2c685609d3b06c42c34e9b8c962c4a419c96910653a6620584ba9ba32be42d18abc98731a3461c86669b371e546cd856c927300bc0198564904f017439e882712d224e2427c07f01fe20e449d884e91f7374447d4e9785ba0bf274ac54b17ee19aa5f7c6ab084212045f7854a9697199c491cb4b12453886052809f088611347104e938e0e291a674c0a501461cfc6744e598b463962748c6f308421f1c747ccd30a9523ce4b088f29d1b2584491485792c2215a73cce7913053a2e1de8e8985b6348c1a08e7c9d0f0e44066834d1a4625cc4b088f3111e0bfc3c9854c9d0b1f041ea48d392c2234a741c58b16a939ee05280a30de239ea740c1730c5539fe3e08a269cfb25cc6db8326914322ec4504e7b948e1cfc3c44e79925a1a3273bc6ad0d6a28fc515858b1b4939d650d810f144539ce3ae83f29ce3007423581190b0d2da632586f316d139be21085529cdb0cc42f2c7bd148d11ee28981c70c610cc66cb80a50142017c031847b066217942f487d50c8d39ae2268e658ada1a34704c92d120137be052809f13b6021425484ab085211d25e4cbc9124d369e5ee87e4866336c41984d8b814a028c6d3497b8d5633446da87e8925736d43f24331866228fc23d8a371b2e0294050805f00c6294c2f3864712f60cfc6c58a4b0de61f1c4b98961125639945278def1c1228cc2bf87b1088633443678a429cd31bcc3e3897312c2257c733c6b70f3139961988a3f08f6017c03185e71b2e0294050864712f6362c52586b714a61bcc4144d8b8fee293c1a78dd51b1525ee6cb80a508f6028402f80630bce191c1988a3712f638247328a4e9c1328fc3fb8def149628cc35c86ab1c1139964bd86a9014a11ec51b8a53066228fc04f86bb1c2a1ab45158a4b148612a422184651466180c29d8e5f11ff1f1c47f89729cc7050450d4e5f814a028c3788e310f0d25ee6cb80a508f6028402f80630bce191c51b8a53066225ec5198def1bf2293a6f7ca53147e1fdc52586f30c0637bc3e34e07990a1e824bdcd97014a11ec050805f00c6179c3238a53066228fc4cb89db1c0e293c3fb8b9b149615fc37984430f8e25cc4b6896112fa24ac4bd8cd1148637142358de50876289c2b183b701721f9c010872f0d9e395e110869e9c0f294c6fcc79b1beb25744b8896f1be9354e62b8c4d0f350cc623d8db100be018c2f385e914a6397c6cb83311b2e354a6d2c6a90d6a395a6a9cd531486293c05280a10c8e294c4ed80850afe1fe46ea8da508e21b545e04da58812117451586b50f3625744b8896f0f8e1bc436b86769aa7293c52985811b4a287c3628d529b4b37e44b9896112be1e747038da51445354e0778a530146027c105867904aa093c378835504221f1c51189731b6e354a198c0a50142191c3fb8331173539861d883348663292c1988de691371b0434f433181de0edc62b897312da25844be889b12f61f9c397873114861b0434f87b104220cfc198832b1445397e51b8a330c0637bc72d4e5d8f7e289a72dcdb11bea294a47fc96111fe15b272cc6d91781395e5e08a2a9cab082c50f4bc1814a027c5e04e53888615b2728c9830ed2251e4a489469c9f144c2404e4d828e286a725c6bd1c931e645fe854a9b17362c50f4e478daa3362720c719014a028c3f886d30f1938d61b08a1e88f7017c0318e3508f628cc2c48e4097e3082c362867a91ef23dc5f882fe9c8b10442a54e43876e1f9a23dce3500be018c23d8a4f0b3e39066d885e89c7f1c3c5234e3d8e62113462f87e49c7703e41a38d87077a36741934b9d9b961a72478c5ab145520de1938b8b064920d641b807e88f728dc301847a905334c43cc4815989a1e6223dce35146e14ec31e89d7012a264c23d879d12ba257c4ad897112c225f4478896f1212260447d85c10b861f943f4856d0ae20ac4276819d07fe01fc41a896b1052237471d8a2f0bba294c40a87c70f96292c0b78b9c9c77152c26084ae9b571afc33b447b9c6a28dc71d85dd145e0d4c50d85ab145614ec23d8961130236ac3f4447b91e623fc4af854b0ada) (ReplayFast.packedGroup 6 0x1edc5414f9d829e2d927cdc805109603fa7ccc7b714d13e5e28984889f2b1edc54d4f938d9a1eaa7c8c09d013218ba7c5c9030b863e2c2e048e190ca23842574a37946e006400a8017121d3e3e48d856d09be18a27c3c425001a231226fc40309be15342a580c708f213147c34f8d85ba241a7bccc670a6617042728f789f1715b42b88f7b032e241c0a882df1012218a7bdc64b0c9e3dea7c4cadd0f6e2b5a7c3c4251182231c401865308ad3e1642688349f07283c7c0c90712fd3dfe5838f7d8f6e2c027bcc64f0c9a192c01d854b1aee10840638f789ef700ec2728f7988ae00344664f7795f63dd63db8af49ee7108c2a54f71895e202446f4f6f8c96241a7b6cad1159e17bc5664f6b969a21040684f69969a23742574f679eca2bbc3018ae09ecb17cc2fc8ade9ec70b8c1924f618ac610242c14f5f89ea13fc2544f5d87660e0c1f64f5b8a22142c5b54f5981f215d27abc0850102187a7aac2c1058a07ba115c22b0d4d3d4e27f84fb081d3d46021803f0b053c0e52c8a0f14ad33466688ab09e03071c3164a17942e3ad61db87e899a3283c54d4a1799722a2a4ffc9ff1635284e0188eb4941f0f0c3f44a0b955e2a6417183c306dd281e0468620940700c4017831293ff1bcc58549fb94c203e454949f793e6179c2ae49f38ac6061c2ae49ef822a0cda4f5ce1913cf1f1c3798a7e93c701ac0b149df8086010435349db94aa0d7c53849d9952e0d7c53249d38b4626de36687b0896f10bc25b840e932f168c4c7c6d90f61262e16d8f5092fb1aac6684021939600824b5c9b312d525a64d7896892c3268c4b0495993a625624abc9bb12ad25564e7895492a7271c4a94951935625424a7c99f129d25364cd894c9293270c4a4493b937e24ea48ec9a71239243e4db890e8127265c049490b932e242a484c995121100f6016803c915b008c456497180623c0215ac2b51e050136016804c808f025c0234049812e0122023c035008d012601a80488127263c04940198032024a00bc0170125005600a80928043283c010496b93ee00824b4c9f3004125864f3802092b3285c010495793fe00824aaca130041254e505802092a327bc010494f93c600824a6c9df0041252650380209277280c010491d93d60082487c9fb0041242e4ed802092132764010408981120082043c0870041010e021802080830104010403d807a0082456c98b0041022e0458020807f00fc010405d915a0172006c8ad001921464568850908f22b4423407f921e01fa416c93b1059204649d8810901b24ec40648e9927623a2470c93b11c120264ac880890e32564438484d92b22132421c959108520964ac882491bb25ac46e487b92d621ea437c96b10dd21064b5884090e725a4439484992d22122440c9611101241e4b8894e906325c4418490392e22422452c971114920ee4be883a917725f448348a9917622a242ec8bb10b923b648e890a917f247448144079292101a159c94905651e564ab8794917b25543ca488192a21e5241dc94d0f2920e64a987948a8b23b42a24407917e101a418c8bd080d0ace44082b280ff20ec03f482d907201fa02ec83100b920ae415805c902320b402e400d90220032406c80d00192026404800c9e9f10d433d4b9986862e6261cc64b187134763578d1c971700dc5c54b5180722d42764c0431d912da63598b689ce300647384b2b805e2caa400c02910013aee3258eba9a9f0d346a74f0586ce3c12763c0431d8d3bf61b38efc981f0d146074101806e0402168c09b05a1072604c81c881a7009c06941f7805207da0fcc02903f1040e01b810281ff00dc07f421b8072086a10cc0390431115601d845488b300ec22c44578076115a212c02b0849145604e8514808f00940234519813a146228bc09d0a2d0126012804881a3009c0684f0185123c02781c0a31e9d3ace0528eb29bb7166c6ed4ce98d7e33a267dc04319f534460198d109b031b3c6c04d0d8066343223ac04308e911be021846e88e7010c2394471808611c221ec033087914c605285308a570294295452f814a14ba296c0a50a59039e01780e681d300bc07440eb805e03aa0e8c0a103a1075605081d483af02840eb404d807a01325c8c0431721046601f8118823700fc08d411d807e047221cc033087103b601780ec85b3028c16c41d38142074a118c041046110fe019843e887700cc21d444180661102107c031041d3a660178f029a93132c74c43ab80660eaa352c32b064e08443c98d490d49200632586510ca600340fc880112d221b27a8c79105ca07dc3344f4f850e0b627a6c7110cf13d2e0e3834d07dd3d2603683ae9e8f11b435344f78f0a13dc3c64f4587621f9a7a1c04b09513d061a18b7e9e7f10243514f3d997618ba4b7c96f0f393cee11b84a49e730f243f34f378096051a79ac2fd111f2584447495f92c2257c3ce4f338c062b3a798c2090cf13cbe219867e92df25bc4ae4f2d8a762b32385c70b0e1a01ba419c83300fd3b8e2268ee29e570e643e54f2985620abc1924f2787963c962ff87e8905f0174487882e9e47180c29d856c9e431e3c3334f1f830e190278ec6f10cf938362898e0d1ad93c6e16d80f906860ca46ce85749e33312c47e4f178b261eba76ecedd0ec53c563258ad29e27119469d4805900a0032788c2a305420c92787c7311ad9)) (q (ReplayFast.packedGroup 6 0xd344478e8d060a0bf406480c30f220b7c334866b0dfa1bfc20a8b6498bb15842b1818918b945ce21890dea2e3177431f516f802e006401f516d8c0e33928b5c73f0d3d45a601780330acd459e3de91659a92172a8b1c58322c313fc67d515f882215728aec4371b55456e04e8097091628a28acc60315c5455e29a85c2a2ab02e407351538a061d528a8c5dd0b9a2bea8a7d07306dd45360668e2d10fb21f417f514b8d7a1e628a4c5330ae236243ce5147819a04b28a2c0c12265450e82d8af8a2831bcc3b14935905e24d289fc96d11761702454c8a912f144f62a7913b980222f268fc34d1a3d44e674f85630bb644de2479135881210ea898d131169944ce2e68560907b20f43075131a08220ea897cdb3188e441a896c7e50e622c4a895c6190c2e4032894c09d01361da2893c3c50e6e1f9a629c72318a544960bf8648a247110c287911f883a12026cbcd97223d44860178033135e17742b34d97814202946cb8648a03b00c4019901d0cf9447e05080a50c8d44762ce911b8bba158288cc03b006e15ca88bc7b913f144362ce910ca22b017447551139f7e2c8a888c7b915ed443e2ca8fe4a21b177482f510b8f7a2bea884c59d0b9a417a5aac59116a9441e22691058d1a1e3c2b651038d8e1ec2880c6f90f8d43fe1c587caa1fb245c740850d1a6d43ee1c490f98df61f2287bcc4711e640540908d76a1eb26044c28fab91e6311c48d8d771f564052879cddd0f8d43c614187c8a1df0e243e4493fa11229ea39ec93f0e7930562218c14a1db16647f250eb8816132c21d4f4f8db23d3a412c825105543a629a854aa1cf111486550e5838a18aa871c43521bd43860608564a1bf162c2ae50dd815204025c1c1f11705436e2c78560a1b3175c2b050d7a14e072286ac5af131d434e37c8762a1a3415c7b350bba1761a72867cc4b1131335666a8e18a19b335417f4e798e72112c73c8ce4a19714f42b650c9995240ca863cc4b206543163de8ae6a15f2e6c74f80b9215d430e70c8ddd0c51430604e8f5a926b24d438050bf8f7a2c4a85ec7bd163540c61a69030a177110c85cc5330ad942de28990b58e621d8a859c6cd198126de2d789b69bb3043c2cd8dd8a163165c5aa50af8b1a3a7c2ae90a301ce10242e5806b0f7a13e425d50ad8e0e19da5f1c6bf17c542ae1db90a986fa3d2a853c82d10d5429611786a6a14705e405d80e6a143402457d509f8f723dd27cbc03b006a3e5c4f6509d8d86330263cc2dd05fe0dc41b780c7033631e284dc443091140c616e9030a133215c48b509792c624b4349427987121f2413c836ea12b41fc76a509385c63572848c3b72119423e1b7837305d6054a846c383038e0fba845ca1f002a006400b894ea1131ef454150878306051a842c5f31c32420e5e587e8a1032b543988ad893ab12bc471805d13aa003283fc197015e054a83ecc0b1c3141ee0ce8193025d0aa6154825a914f223c4535079802e2552837ca9f20de29b2607cc0f134141de3ce8a10a0eb25dc48d862aa0e7076c13a825a816715d42b680b301fd2d265a487c8a0e302a429f85708a131424317506f8bda17e47f38aeaa0db16342d38a5ea0d7009c0128001025941a63de8ad6a0cf2a3c52e90551599419621a867ea0c7043c0a1506189c618b282fc4350ab94176217855ca0b71ef458e5059832618aa82bc7bd160141562cd8fe496e714e45b95053925a20e2828c60b0ae12f1e3058bc6a09f13b42b6504d8c16317c67250258bfa4092825ca850e622a02824c421090d411e3648cc0a08b108481d8e48a087119435350418c9e1934402503f8bf2405281ecd2b207714dc29c8804a07303bc2cb8580a06f3eec2358b94a06b07b41355033913225fc19387e9185b03bc616503186fa4062680c5991a0140be116846d201940b6210854ea0531e744ae8bed205140ae1fe8906a05320cc41a8d37082e2024813c539018e36b220bc537082e152a7c2c3271e523e14080502589c618a2811c9151b7d40865118a1b1bb628ca80fc4210cdd3e4e2cb8f92a03b1c3c4e3501b8b5e3e4a80cc0cd1e96405e65682fea02b14cc2b8501386fa06fc1f750118a6622021c2c2dd070a403e06782fea01b006400a8040a0171afc33c50098f7a2c7a803c6f50a221d8a802cb230e622c62801c16d18f30aac63c4b6d88ca2db2800c73f0d393ffe45489869ffb13143184ffb860215263c785490cd53fe642e893097cb2f941804bf5819a2fd46954ff78a6e14e44014ff58f6e28227f9cdbf14d53fc62f68fef81de2e6a7f6c54310113fae381805d126d3fa65208a0516d53f9e2c78fe5821e16027f1c541120d3f861be82fe9fbf163c2ae4fdd83e234f27edcda70f35143628686289fb33a0c5e18cc10a0606cc30f4fd7821e0cda460c8c711813f5658d851315893e3e2998981130a23cc6238f8f11013f4e677854a96df2dbc4ad4fd1923618a265ec731197a36fa423c42501a2211c4624fcf882207c433d4fcd9c2e36fa7e5cbb50fc93f266618f4b1f8f20744c34fc59c7a2b2a7e1c34105fd3f06280846e9f7f1edc58d4fbd8f6e2c4a7ddc6c10d393ee636986789f6f10bc2074fb596221edc5854fb3878e0f145b54fb18f6e2c727d7caed1f5b1edc5734fab824218aa7d4c6c70f593e9e2d38fa586be1eba7d1cf9f15113e8607783369f3f) (ReplayFast.packedGroup 6 0xc9c90680fd089249141f783ed03923c44853524593460d043ce800f0022004c4ae8c4b1a464912224c60b089215b292cc0130022003c4aa89a308fa266c1a0802f005a1e744ad896716be207492d925d24b2050292ec9a30026004400781b9247634fe1a083b31a7d496e4d183410f3a259c40e895b16be11f44cd802f005a004c008800f12b20e4492c814103720ef41f7525993460b6c1a080ef2499495e23e899b0b423aa292ac02f005a003c0a18147034a0472929c6cf0f61157e019802f0b12157a927c41b101140663f48c7b107911f60098011001e11f44aa89a3068240644d780cd249e243c928c5351b59493e00780110026268c1a082db08fa255480c89af234a1ee44ac51a58722453280cd0191376004c008800f006600bc8d2890f249717342b251a5a34a004c008800f08fa25544d18341180e32e28d2d0191376004c008800f0c0625ac2c48ea8a033004c008800f08fa25544d182ed023e0da416d8341005a00c40e38e2d12b6259c5af881d20320c941f982110596092a80cc00f0022004c80c8959234a268a90ec5ef1b0d40660098011001e11f44aa89a31c5a259c40e8391077a3d2a23ec9a3077a11f247bc391248111f60078011002623dc4ac839108fa26ec0e389a305b60d0480c83ef12d222cc9128db716fe26ca47bc00f0026004447b896b243a11f44dd9225135e491e818923aa43b268c0098011001e46961d9923a91ef11f44dd89a305b6004c008800f11ee25a4914890f0a7617bc71d48f7934603e40e38341019a04ac42a8bed1a5911f64d182db0682492c4d9847d243e491c47b447d9346492c4d980f905b60d040098011001e25641c8921d0b3e16a44d789ab019a14cc8d282ff1116224c5f58c9508f948760078011002625641c889a3249626cc16d8341006600bc90e88f7819a23dc696524d877a0c9a925c5931d5226bc06689a305b60d0492382ff19520ef481952498db61eaa923c0130022003c1c8924586fa48ec4ac52438a6a46f2920c0cd247f0bfc447923d92e6348a91dc7bb1239361629a8d2d0c0636128e7c0130022003c36f86cd239d48e62c98580912f04b444b8328a46f43343e4523587960c9c0cf87e8a46702ac0a850f9872e43e2918c3cb01ea0c9a917c79d245b36242b9522b806600b42948591095547be8f7803300621b5c33f4c018026004400787bb12b11e5645e8795120e300444a895d0a9e0c04331879ea45300cc01791f8915720444555121801e004c00889690b42448249cc5dd1271489e301889f117e361a912c58d1d51488e3db89c6a443004c008800f0b2616b42d489b3129a26ac21091a4a43f004c008800f12d2167c890521d8ac625a28e8d1d1113d460629a9180a0b317ec82c4d0b8d5200cc01886b71a1546060669180a43720ec4ad521986f625ba809c3b52025485e1e38f24a42b0d448a64cdb8e6a336a909c7350c161fb2908c3f302e60fb2907c4c51b05483690583ef02e235da905c1751aed48264b2891b12c6251c3b483e50c61481e39a85fd0fc948160f9903aa4070b347948764a40317bc6df51ff902a1f228e0c033006247028fec1f5071a0bf28fdc3c91e521f9a8fcc5d70ac947de1de8324a3e7312c8f987c6a3eb1cfc82351f397da241c32d854aa3e31e744aa51ef8e0e271a8f6c0ef23d706e409f51e9990a36828f3c8d7116d4796326864f1005478e033802d006247861288255056e0b628efc8f70aa547762cd91db86ce1eba8ecc0130022003c3fb802108f21b3c4e14edf8e623b7a831c02f005a418a8e7d1cf0041475e3c7854ea3ab251c6b351d38c8a1e8c32051d1917e351a8e7c479129135f629980cd1afa361a8e6c6031971472e0a38143034a074a6cfc5331b3d472665d8dbea38f071c6798d2ca04714cc0098011001e366421089c30a961b1c5f69023004147165f9854aa387033c5b2c42308362d928e0c6f10de619f44df51bf907625b25bcc53316f13de62fc8533131a008c5f38f8f130225fc4798c471102240c7bc856ca37b1ee448751bb8352074a8dcc5f9142d1f4637f83930fa146de2c485608e231c4c388806ea36b038c18851b386f60c528d8c5731c13382434851af8dbe12aa8d6c45108a62d3a8d5c3a3074a01ba8d4c5351a55469e3838782a34b14cc06688f70a9d468e29484a888eb102423a51a18e5e1e125bacb751131467e3b18bd50f35467610586789cfb0ef416d8e7d16ad466e64d8942a3330c9c8bd83bb1065465e746888f0cd246563c882fca32706a40e8519186b22ebc19a80b9079e046a8c7c20b0e261c441878313030a01ba4abca3b002e00544ab518d8c9e0b7c4404b6383e62d8a730c2111cc1462e1cb86ff0f91461632782df120d11e6379864b0d561cc48c487e708f21a344948db3189625143e483dd0ec911e6379918508f145f61ac8334924f00ec8be44798e6246243f284eb08f200ec3f3892703421aac32586f322521d8c419881311ca23345a584eb07ee131422a85f90a2946263798bc4a30f16342bf447988f21bcc8c2c9432307312c3e3517d900e45f223cc7310d56192c379876308f22d2a493c7310d561bcc15682a3198e249c3b25181870e0bfc5f9854ca2ff06ac08c517d89d606845a6517b864e0ab419444458a7a11142b95179844e0d74128517781860b8417f51758722)))) (q (q (ReplayFast.packedGroup 6 0x308e71b85728a93004400780131846253c1a78548984711f40178031110f0d5418945498026003c008802f0062221c1bd8315129e0e442a44887806600c478e888685430ab415049a383c2076417e42a185420fb2443c013001e00444b78549a03a256223ecd0b139611f48f789be88fb004c008800f1ef2255468589cb214e268c788847d133e00b4018879d12b6259c5af881d23660fb41f782cb0a92254461189b30dc6221c12a821106c249aa611cc230026004400785990b2225340e389baa3830b9c29c8906910f00b401886e3049d152678890a7002600440078f7912aa1e744b3881d23660fb44ae8c9b1a161aec8e092190542490c2a4841f0cde199c0ec864b04360b4443b8886a487004c008800f1ef225548d991c12432084435d8f11214e1e744b3881d07da0b2c4ae8c9b1a16272c016803104f62e7c4e186cb049d48664d180130022003c7bc89551e221e744ad8b5f214e11f44cf8f63123a25bc90c51c19e22429c4d180130022003c7bc89550f3a259c40e91b307da09fc35d83ef12b62d7c4b188d508fa267c01780310a92107c26386fd091625649378313134e0d84171894d024a0c9a2a4c0130022003c7bc89552366490c78890a70f3a259c40e83ef07da15248e08968a487268c0098011001e3de44aa8f110f3a256c5af895d1896429c23e899f1ec624743e59219a4de25628e0c9950046470440388851a160a8416851c1984607140e089bb0b42266a2a4c0130022003c7bc89550d763c4485389a30f3a259c40e91b307de256c5af895d17da326c4ca898d004610842a9854b02e21e4c29c85370a9220ac19281d9101146ce23e899f005e00c48d94d0b802600440078f7912aa342c4ac8f1108fa267c0178031062a470490c4d0b98463c440098011001e3de44aa8d0b0f4249c44dd89a308fa267c93789a705c6429c4ad8b5f064e00bc0188313062a0dec4b3881d06c2253407c896b0b1226bc1f781212486004c008800f1ef225547888daca4f310848eb8d28a4e3004c008800f1ef2255485389a31e2211f44cf802f005a00c459a895b12ce2d7c40e927106f60fb41f782cb0372071c4cd8361027e092c0778211065549d62268516a4e703e480a46a59b6e311c3524c2388fa267c0178031062a0dec18989a3001e00440098c2305c6247493789591e221f2c4b98c850f3a0d8c4e7527188fa267c0178031062949be017803107420c52935c94d24c303e419552458836152a611cc23214f0ef44d14c2398463c4623e899f067e280a611c47d133e00bc0188f111142259c3ce8c23139d3c460098011001e3c444598c851ef2255423e899f005e00c41898da106c2266a788cf111ef2273a788c9a3064e0c94077847d133e00bc01680130022003c018831506f60fbc1f681b91e2249140a087a1129a03e40e3896b13763aa44d780130022003c650890f0a6a4982813c5350a993de623e899f005e00c4611c363062511f64d1802f005a004c008800f06820b6c23e899b204e26cc1de8c231ef20c9c0778141037249d44c3881d1a7e49ac48e4f79a04e26cc85389bb24de268a611d0271366429c4dd85f913460ef423e899b05b60d044ca898d005e00b4011927124e633f44e785a70b5e26bc4d585331ef2226444f8db717da32a445f891b1166260490690150892143493387ed01de03f4403813f169a06e46114f79801e004c00889a305b6409c4d990a7137611f44cd927124e633f44e785a7135e3de448783bd068200bc016832701de04fc0dc9275130e207469f92778f82247293ad0a71346409c4d98be7137549ce4d190a71376409c93989b2a4e3409c4d990a71376268c1a080130022003c93889550f3a49ce649895aa4e311f41b3899aa4df36dc936c98117cd49ae0098011001e1eec3e0895924b6243a933c38d05fa411613d83eca04f11f44cd904524ce409c4d7504588fa266c8539045021a0194017802d028246ec2c051bd8b1e158a822c47d1336004c008800f208a499c4b4502793460ef485389bb08fa0d04813504593460ef485389bb08fa0d04813800f0022004c822895913460ef485389bb00ca074c23e899b05b60d04017802d028203bc1938db713021fa42f991bca04f15a44cd82db132a26340098011001e166c4aa879d204e256c5ed8b5f1e4e1f9c63d8f84a08b268c1de90a700ca074c1c887cb1d1225e440e9044a4d3348c4ac4825904a011a933c58f1d51488e275868ca08b429c4dd89a306820fbc0df83ed0ad211f44cd82db131a00bc01680130022008c00780ef0282166c2cc858f12aa26ac4d7879d204e25744ad810119522d7c42582fd064a21bc13d81d9248a41140fc50a7801e0044009922312b20e4423e899b214e25ac2ca89a305b60d044ca898d005e00b41de9265064e03bc0a081b907de22cc457888f17b60bfc3f38c7b246a02a47c252659132498e6258d22a4c326544c6895d12b6241c5ed8b5f0fce31ec19292350d1620d492fc1e324bb21dc10d525b8c06420c69152558f6e254a853c47d1336429c2b485ad06ce495292cc39107d9495e16d8341077603f4193500f871e403a922c2cb042200b401886a9049d31fe3ce8c7f07dd429e23e899b24b216ac4d59257135e004c008800f12aa14cc4d1862505b60d044ca898d077a1e744ae895b12ce2fb45af8beb103a) (q (ReplayFast.packedGroup 6 0xb4299879d12b62fac09c89ab04a2089c4a4844d20c504e649c89af002600440078b6912aa273c3ce895b17d614cc20b847d0272110c2b9906301de270c19b8339045e118c1e78092827315a44d78033005e00b425284a70a5216d409c89bb027e03bc81f5063939e15244df847d0ae63aec40cc0ef1031408e108825080cb1eec0324ff98c0615c2509c47d0026004400780ef021e284c4a64067838e04aa032c02f0062019c0328313075d3c762718518882f00bc01884171e393aa60858092882f273c0098011001e2da44aa86a90f42258c46a895d17da326c2a489bf127226bc4c680231d52272c37186cb13562524210864b0cce2e8414181f319e2031c06680cf1ff2131c20b848b1006407641080469ff326544c68023100e34dc4118803008e111c2434ea98eae273c0098011001e2da44aa86a90f42258c496847d203a25247fc83350a923aa44df4ff98026003c0088757203a25244b1892d0a9226fc033802d00623c441258ea98422331a5b4c549137e24e44d780130022003c501894f16d226ec75489590fe61ebc3d685ad0b52164c4a689ab1366033421085330a9e23bc5d186e1004247bc4a4844d12f93aa65b489bb0a9226fc75487f723b2478a754cb69137615244df80130022003c75489510b52473c3da4ea9939e24e44d78b691376004400780131406253c1c88549137e10843d792210b5a1e4c4a680cd1c53153c6c9c8f324792da6008800f0026280c4a7847d127226bc5b489591b26253471483370762003c0098011248d38a60e380cd139e004c008800f01de04ac42b88b3215648ea6c9cd930f5a1ebc2a489bf127226bc83185af136626ac2fc90229b27003c008801316d2256431287f11b26266c71487a323c538a6032802f005a472a6c9cd93136617e449c89af002600440078a03238e253a6c9c0130022003c5b489590fe20084501894f08fa24e44d789cf0a9226fc831894d019a071c714891710ae36cc09580ef067208446638d929c53004c007801120c625340e38939135e280c4a780cd16d225643f88021139e15244df8033005a004c008800f0c5618c42f685070a2625442cb84ab09461604366844301de25240958ff912f92da6008800f0026280c4a78939135e273c691897312ee23cc623891b16d225ac831894d1bff23dc64ec7931a552da6017802d0bf234b481f862b23da266a49cc0130022003c501894f127248945b489b3129a37fc71489bb038e17e464e87f11bc62562714c011001e004c2a38549137e487c2cf895923b21ec264ec0130022003c49c8dff16d2253491289b30c4a071c2fc87fd2452243c315853b08fa245c4898c4717b615c467e80ef193937fe009800f00222da44a692251366280c4a78549137e1ebc3d6859f0b4626ec4d581c70bf21b8401085130c5e245c48a8dff189614ec5ac890f245225626ffcc471a4e364e8f789c29273004c0078011127225640098011001e25544e7879d12ba312c008800f0026280c8904c7f87822daa49cc93918fd33f630187e898ff004c007801112aa33f44a68a03129e26ec0e38dff1c5226cc63f89592452243c2f78d9298ff273c23e8391193a31fa714c011001e004c501894f0a9226fc23e833706720ec4714895907223d2c4598c851ac6089c4e14dff9376004c007801119fa2534501894f139e11f401680311bfe25ac90c83b1066638a44ac83911e9622cc64287a10d520942714c9cf0a9226fc0098011001e48a4754890f0b1626ac35d85f31c51486600780130022280c67e89bb129a071c7bc8965123648644ac9229121e490e2f9862aa43325746258011001e004c890cd23129d3de62a489bf08fa358c76b89c29bff03bc008800f0026273c3ce895b17d63de267ec011001e004c501894f005e00b46ff85a10b1e26ec4d98cfd12b62fac09c813f01de3de690c8d038a7617bc2b8413988fa019409c8d0303a537fe008800f0026280c4a78547139e0194017802d028e050c0d281d30f3a44844ae926312b1273e0098011001e0cfc4e789691bfe2554501834f129d37fe19f80130022003c501894f1ef22da62d38ea8939f2da44b98c471b6632146ff89cf24864952831d06308f94956008800f00260cfc5018f79129d2da619f80130022003c501894f16d23de61a6894c96d32da449488fd1ef2273c921d2552485418e2cd9062a4ab0cfc23e8065005e00b492a926ea48700440078013067e11f42a489bf066e0cd4077810f042226cc8f789492486331c37089caa4df019c0168031049609443708f10a4d715244df86af0c9611f419b833501de043c10889b30a6611348d85255866604fc0a181a70b5a074a90cc9530f7a243a5b4cf79139e0cfc5b491e3067e4862921c533006600b40098011001e40fc2b989bb088611344a885a9094d48660098011001e280c3d6894f0fe249a25b4c549137e004c007801123de252464d86e10dca00844d58b6924aa25628f7c47d005a00c48bcc6cf22f137fe19f8549137e11f401680311ac6270c1138dff04a13de619f802f00623de28f5c7bd138d46ce23e802f005a0ec419991eb07e1429e2998572a03b11f4033802d0062089c76b8f1104953de61a78f1d8626267a0c9c193032a1fa2788c2b905b138de08785951941284e0e380cd025515262a489cf0db6284a685cc4b1161) (ReplayFast.packedGroup 6 0x37c615687e69b9b28fc6fa8a3b0bf228fc6fa8a3b1ac6256c5f58963125a25746548bed193615a404280810d5a192c34080a1013e025404189930f2e4a1c50d928522be158406080e3211637340778145067e11f49458451089a114c5158def06b649c45c58a229b9b358c4ad8beb12ba326c356864b014a028c2ba8df11c421cbc39884111b9a292a8afc64b22be19ac9408a3b0c961a042b481f3251611345158def0dc61ffa945cbeb17b6275c04a89930ada15d434891050a7e14f4157873919862024944c19d106937d66fa8d96a50f28fc6b1895b17d625745f68a3b250a457c6b189651236256c5ed895d19363214356864b13ae0254041808113260214333866b05064a1c51b87b914a635b423c8e810dfa0bec661873b00ba201c4758b4d033a064c76885170c5d4a1e6b1895b17d62f6c4ae86ad0c96275c04a89930a7633f40498eeb120e15b415880f701e607748d65285945e14cc2b68e451c414a0e3dc8a36a503287c93fc0e30ac149ee3358791060137d635687990d5a49ec6fa8a52a4fb12a423a84aaa4f7256c5ed8963125a257464d864b014a028473687f50c82292c2f68731198e25f43f68e21077a104433581d912b62f6c4b1892d13ae029405080951cda1fd43208a4b0bda1cc4663897d0fda267c22983bf00fe21e410c52718d5a1e6c75d8963089a24b45158cc70dc6292a937c383151549ae370926986ba1eb292ac1871a22491e00e80e8a4430c4c1878185244148ae1879229873a0e7c037522586260c3c33c867b030a135c910c29900dd487e2fc87e50ada13b422b52198d9e2fa28f8c7c70f961be41c58d36a20b2e8c5f59104a3df2f543b251ed8b1a15728f5c4d9031201ba7f6c5411fd905de2e587c1034605dc0b151e3920617048ab87e909d20664055816d056220b441a8b4d10ca2024820815105d2241a38bc5f30f3225744ad89651dd639244818bdb1236108c21091570fd24094314819905621c5a8ecc7e10aca19d418a51d58a52167431f51cf8d9646ce112869e9ac31bf46b051ab9446005c00a801912c146967418bc3036604628c7cc0b0f9545be3f38c7b03260a945a65169805600a4337512b8d3e1a7422f822d0085448606e80e502c9432e06790e519de35da4a6ca1b002e006400a894ca0c70b6c81ec341064940be2888994a01b06c408d4ff9859e2daa7bcc3f72195003e00791aa9ea3003c8954ec3801e45ba629c00f18a51c4600787109d83003c8c74c5d801e317275cc00f205d3aa6007900c8113003c0444087801e021a01fc00f007d022e007808a8083003c0204cf1801e3d42021c00f0085277e00789de99ab003c7614729801e1ca2385c00f0e1532660078eb89803003c64c4b97801e2e5a037c00f00dd1c5600787149773275c4c98823819a071c23e8131207a208c0244b6989ae10ea5b1c6030fc9284e14882d89407257c45949cf9302272e1a4895e851326046428b3284d70a2413549bf801e26fa4e3c4211c91270e6038a0e937f1cbc39889df129126ee1b18310916b475445a49af8a6638ea4cfc60d07821fb24cac5f90c512556211841b16c511f60f982df060100c607c812a805f1b7c018402d97fa153a011c35d0dc21ed2009c6e11755004666a8ba4801f00b423e800f06aa267a007c9c7001e004c0088023005d15263b786448047008c4e1854912aa25cc5ab49558046270c4e780130022003c64291ef23e115262a489bf08fa004c008800f0de6272c4a9894f8e7e157e3658cc4806316a43d54023801e004c008847d005a0d544a7835d12aa0d6c4a6855f135e15244df89cf1ac625745f68965192a32a406689b3004645341be891d234a3002011c0cd0a9226fc4ca80230f26153c2118421083600c44108d370092070409849b3871a07d418249ab889a266e29d85ef0ad9157e0078013002247ac487802d08fa0d6c4a6855f13760d747608954931b18742c0455f8a9226fc0098011001e11f4016835d12aa358c4ad8beb12c624b44ae8ca918961ab41aa894f06b6253432589cf063226544c680231336157c8b489b30b3a26ac2268ebb0d1a0abc4d3890f245225641c891771346086443a8879100a14f42228bb91a4e067c03f49a78a76180c693499b8026004400785dd24d124e6077833c8b6b0bac1b74417872a1f2a186c6090fd103261cc80c906090bee3058ce4827311e401040938a763fe2019c2cb0f0d00c64c6802305c20b7c401402f8f6e2562016c41723c600bc4d38011001e004c501894f06fa0b745b48955127226bc4e7847d05f62544019802d1ef20cdc19a895d19520bfc06682231d52266a016c9a70022003c0098a03129e0df420b8b6912aa273c016803107621e744b3881d04aa019616583ec8067105c0098011001e2da44aa8939135e273c019802d0a3e1294221846108c626cc4a485330f3a3624831402f882e00cc017802d00260044007803100ca0c344a7813912d60bec4a8922b137616d4049851f08c212922dac0130022003c5b48955127226bc4e7847d1ef20cdc4b28c951425024e23e83cf079a024a17dc417002600440078b6912aa24e44d789cf0a9226fc23e802d00621aec21087a112ba259c64d881d04a2089c12a89490596192c5d08cf1019a0bec4cd91b324d504e6008800f002600c420b8b6912aa24e44d789cf08fa))) (q (q (ReplayFast.packedGroup 6 0x18343048a331cda28dc2ca91e8a59b0d2419552cb9b62294c31280951326219c69b81c907260fc2964c9d7012a264c7fcc2cd1ff14b1e37d82cf0ec94b1610890629d273a4c51f52c38d821eb271cd1f3084916de71c85b7014a028473686450ad2021404092c18bca188a95fc7c10c454af61a380cd07220b6c5ba92a29e731cdc79c52bb87261bec4b752b9819a0c1295bc0f70c1a15c2956c6fb0f9209f43b2504f89de413a5e3cbeb17b62f1a85dc9d7012a0efc1e08b4c85f7275c04a82fb169a38fe1df8deb8e761f9a2dbc0810106021489580a10b7a0cc40528e390ad2021404086230c82180c6d88a530a66286c2db8a3f1bd6293c2d487f714563a445254deb93ae02544c98da106a64ab22dbcdb1143638e405085bd066202942b480850102188c32086030a66151c6f58a4f0b6e1fe46d086d512ba2fb4523854b0e0e38fa6f5ce390a6636c452987a3256a37aa71cca1b1b62294c05280a1010602040428a331cda38e452785930c8217b43088a370a6a42ec51f85352562287c36d87b106b2288c65c92b5930225fc4798c4b2567329c2a552b1819a4abe69192a999a6409a85dcdb114a642ec3fb8a4b24e2290c6e28e91145538e650d8e39147e0d4c51989d7012a020c0408993010a4aa42f68611146e14d43ce92ad9b5a25744ad8bed17b6152c3f2841b23c54aa67368a33014a02840418081010a19042c88a2b0d7610843d0895d17da17948748a369c73286c71c92a90102020c04292ad225614d43ce8dad12ba03345f68a1f0a961044105867c9c730dec6d88a531c72463a956d2ad06f638e43788db112de294a45cc799041622e2956c6f11b62294c9548d319a621e72955c3830f914aa650d833f06a22f6450f52a78f7a28da952c4e109de1d8a951c3bd16fd4a8639b8b4ca53f1b1459f529d8ca608628f4c0a5014219043088ca3146539d68f489809b2b0d246ca83531ce94a6e35d84212529453618980b919312f861a8914d019a2f820dec1bd0c554a6613f83eca52f0cf411f8336a52b1e645c7866a97fb2ff43cc52938142027c19f813f020e0d245115115a22a145a5a5c6f316954a3e49689831ad94a1e68583eea503071c63452718fe611e45294d698d6635a28cdc51308421d8c8cd8666a2bf10845a550bb8b26365a726c53b1f0233f2710c0c11b5937d6050809f01024a426e6ca47088640026e3c0a3013e089c1ad825297831b0c5e04d2f97b631c2651cca30d5239b48af879912b62f6c65c8d2f1445369e11386a69a5f17445218ca30d521e644ad8bdb1cda457c69787e9076203bc69c4ca39c4228ac2e88a431a5e03bc6d3879d12b62f6c5f5895d17da15a40428dc7147e39b48af8dcd145e1f94397869d194611ba6e6c0ef0142027c29984210ada153c22180c10282286c07c8b3f1445371e71085d1148634bc0778da70f3a256c5ed8beb1b8e457c3f2872f1b9a41742b4808508de1a726e6d0bb145d371e6e68a531c4228ac2e88a431a5e03bc6d3879d12b62f6c4ae8c4b17da275c05280a3012a264c3e387cb0de20a146fa87e90fca067439782b10f0e292c39a8dc70df22d34517920b100d37d66e68a530ba2290c69780ef1b4e1e744ad895d18961f1c378833117d617e42b58a3b0b9a28bc6fa8e3f882219da6e6ce3f0ba2290c69780ef1b4e1e744ae8ca917da020c04080850cee19e420881f1233a422c7268a2f1b9a03041808e6385ba36a2726c0a1013e14cc2a780c1019a398a6e6c56121b20cc26d3c0a1013e3732697c5d1148615a405180a1013e02049388e4d1a5e4a1c6d34d2fa50228bc93885d1148615a4050809f01021cbc947879d067e34bc50d8cc52523051c0a280b902394a3e299895b17d615c4943ce6d22bd329e2088ca70f8d4a069388e21145602940519281066217342eb8dc71476294c52585f9250e25746d38c4b0e5e4a363e3928b8de21e1a940d2710ba2290c8af92810aea110c9438d551b4d4a1e2e88a430ad2028c050809f010239363ce833f1a5e39341298a1b003a089c08e8144a503388451585d1148622fc4b287990d761af451f8a4b19d2291a6e3c3310b9a28ec2fc8dc6a4e31aa40418081010a1e644ad8beb012644ae2f28a369c43174452186d10ba23884736915f148615a4052809f00c612a42558443081210fc726879d12b62f6c5f5857501de1f943f4872f076244ac50d8f591a72288a895c0a1013e050406b912b077a288a8afc0a5014217b42fc86411475393605180a1013e020419f8d2f143605140a380b9023a242c11682529c43174452180a50142027c3618bc1095212ac5178443082214cc6fa88fd117e2fb44b2854f0f3a030419f8d2f1c9937d629985d11486028404f857301de152c5f6895d0f3a373619f81451a5e286a2e8c569014a027c6fa85d122be256c5ed8beb1b9a49c45158e21145e14cc2b6844309521b5440f8a4aa4e30294051844d220a1cbc3988a4b148e1c1c36b87869b9b39b46e64e218d0215a46f786d5086a292c71087312209457e2b48df50f3117462b48df50f3217444ad4df58d02029404f80850d521ad493e8a2a8ba32e8c5ed85f91476020404180850c0628dc05085ed014a19042e68a2f0a661744529860b0c1a275c04a89930f3239244ae841117da312c710854d0f8e1f2c0ba84c9050a201c5a6873b0d26) (ReplayFast.packedGroup 6 0x2dfc1088a1b06ce094a42cce1d14360d1c7858b7e8ec3311c37085331b9a15b23afc6e11446195417d8a3b1b8a2cac51785e5143e2fa42cd8d8d143517966db888f0146027c1a082db20c60844127825303e20d9c6e08a1a88b3288c1de82fb1476275c04a89930bca293c1a48b3d0d6e25744ad896512ce326c5ed8b5f1236207466d8459038e1d7c1f783f304fa0b344198835169a21b443b85b10e621d644c5832723ee03c410d904103b233e22d8c817144511665278349167a256c5ed896311aa1adc1de8459145e1f9c50d82fb14760ef466d89d7012a1cdc2d88a330b1e1d845158f271972144c41985ed104215fc023909a8b630bec5f38a3a88b3293c59e895b17d62f6c17d8a3b0a8e116451985f90a66328c2b687ed0b62110c39787311a76290a22ccb3d12b62f6c2b4845914561f9c3b0c72f0e623c4c521475f877a17fc0df885888b30bec51d8b3d12b62f6c66d896311aa25745f686b70a2610842458481008e2084463875f192211623afc4210802152a2f2c75705f619542f28d9d0ebe286c1b3859b11e20c8c6d887fc8ebf367432a85e5145e288c1de82fb1476275c04a80830102264c04281c7068e1d7c2f685ff0be628dc70288b3122e0fbc1f9827d059a18c42898f5b14560e3c3b04e0594460d1c17d8a3b1b6e234c70285130d72108424084430b0e03bc19382e31cfd3816447885711e60bec51d8a2b17721d86372859717d2287a3afc34705f628ec0e383bd012a264c65c8981130a261c7468db712362074872862f07de0fcc288850b04fa1d7c9648761105648c4438898a9b3b19542f28a2f14460bec51d8a330bf214cc6ce8d8f143537d6623926c9b3b19542f28a2f146614cc51183bd06ce37d42d78a2b08423674477854a9b3b0bec51d85f917b62fac3f68d270ada1cbc52184430d9e1a722f2c75714460bec51d85e51456144c5958a331b3a286c2d383671be936762fc83bd19d3071c63789130c5d2cae73680a3013e020c030806323da163474f843b003e10242c18e111c4a1ec410786cf0462092a2f2ce6d14460ef417d8a3b014a027c0418081010a168c63e86e521161eac25487b106820b6c3fe844306ce286c2f28a331d3e38445cd87b90c3d17962fc8b7f1b3a3d6217dc2fb145e028467480a5165628ac2ce86410bca38145278085010236c45298e59147e1fdc5258479148637149604e278dc612a2595cb2b149e38167028db114a637947798a26965736c45298de5144e0e0c2f28ce905f628bc05280a10b3e1fdc3208a4b0bda0edc7e18a3323da3a7c2088e351446283c1718981130e223c6db88d3103a2cac7ae8e27064e0fbc07781250b06110c243876109052cae511808301020184042806316560d048454fc39f8638d62f287f714960bec517859f1b020d745218cf51c693f0e6f28a27076e028467480a505f628bc2cf86410bda36c452987e9130236dc4478085010215a4311913301820e0c0418a2305c642ec7e1908aa177288c03080631c3a2cac9518a1a9de71e744ae8c4b18ad381617d8a2f0142027c19f8353069e286c50f85a11c0938d69388a3e9c4f0214041808105f628bc50d8e1d211633a451990211d3e0b6c7864ddb980e1f926cbc7c1146d17962f282fb145e365c2c480a5014233a43228081010a188a674c2fb145e173419847738fd206742b845d186f60cfc4b745b78a66392217dcdb114a616dc6ed85950b5628cc51585331c4e2574625841717da396c7138967103a16dc6ed8595146614cc6d88a530ee6293c4ad8bc717b6174408f862513ae02544c98e3519d22044403883310d642ec17d81c90fce290c39b82a514960fcc1a48a230d96371a713c5b71bb616ac5158773149e4b44713879899d30e4c4eb809512ba256c6258bdb178e1f2441986ff0df60efc51f8a4714961f9c674873b148538d671a85b71bb616ac515859514661dcc52785d11b62294c08f8625012a264c410886711ca34dc0e483931de60d240238a2323d2290c9688ed71b8e32141d886cb14960b3c45992caa3d31ad4226879912ba258c4ad8c4b11aa2f6c3e484890df63c72779c3930f3a25bc4b3827f103a0fd271ac5b70ee6293c6d88a53067e1e7471a895c9cb710742a54ddb8ee6293c6d885b70a8e0294050809f01060204030805f010a328c5198e6d23d2190451b85ed0a6a376c72d8cb90fd2288c1d883b7021e0d5c5138141075e3a64075837900363bca72dcdb114a616dc3b98a4f1cda0204041808523d228dc29a8ddb12fe38d66258d231c69376e6518a331b2a028404f8e21028d1dce2db80a5014202040428e6d0b5a190472d83bd076e288c5138ddb257d17461e08db114a616dc05280a30ee6396c52792cf0fd226044bf8c47190a312c9688a430ba228cc2ca8d951b2e1e6c3fc86a92519396e05085b70b5a39b405286410bda1fa44bf8c4b1cb54b4e1b388f18142027c02f8147028a02e40754773878216dc05280a1010602143978773149e39b42d68d970c821fdc2f687510fd625fc62588f09cbb0d7c3d848f19b62294c62b8e5c8ee71cbc1e08db114a616dc04180850fce26044bf8c47190a312c96792d114861d4c2e88a330b2a36546cb879b0eda1dcc3568a3f1a46467450f45d18b6e14cc2e88d2711e14b462db8799166a1aa46e38a22a59f16dc0418081010a)) (q (ReplayFast.packedGroup 6 0x39fc51b4f418c96457a455c5331d210e6e455839a9e430dec8ff4e5f92e61f2270ecbed1936387271ac21f066938c61b085a501c63cda151c3ef07ea0a8c1684e258de61f1a70ecf210a95381616d83289bdb10845a54de98c9e07643344de7818237961bd83109b3b1cec156c7e7055a33326b2c2fb147617e45f58bdb13ae02544c9879305c20b7c66187e5178e15c440482b125112ffe2f98d9697070b6c7a04b41803a039a42ccdb50fd917966d88a5288b3380c3f34063814a028c0318b830e5e179442c8a331682360452187310c9611645258a530dc21e1c6b286f103e2248c334485990b228ac2f28b830e5e018c05280a3013e36041ae8a430e62192c357844d14961b846b2878704a607c4378821117fe19a242cc2fb1476216450d81c70bf2018c5c18d9d0bc9373e3dd8a529b3b1cbc17d8a3b014a028c6c086e514861cc422c8a4b14a61e1c37890f30c5521660318b830bca1cbc17d8a3b06be36745218dcf1496291c6f28a2f0a6636c4529885911fe3a442218a2b0d9a1a726f2c2fb1f4e1edc3fe4dcf85f628ec05280a30d8e373c3c3869d14a61bc422188ff145e37362d3910291ff17e429988fe9b3b018c2f2835f05f628ec2fc85691706029404f80850d021cc45258d3b145e366451585af0dbe36568d78475095134ee2d387098dc21ec22f2c2fb1476293c2f28a430d5a1e644b2891b12b62fac5ed8b830e5e291c3988a4b0e121cec39c80630632275c04a8d3b146617e46518d951b3a18bc6e6811f0b7211dc28b88e51bca20ca6e6c2fb147634ec51985f9149e179452186ad0f32259448d806306322e0c39c873b0e62292c3978a470e12256c5f58ca31b2a36743178bdb1b9a37961e08cc29b9b275c04a88351026213447592750165367617d8a3b13ae02540e381bf106a2134059844d0dc628aa6cac6ad0f32259448d895b17d60bec51d89d7012a18ac0e381bf143620d442680b3089a28ac2d28a2f0a6635162118e489a770bec51d8a4f0bca290c356879912ca246c4ae8c9b0c9634ec50d81c71b3a199c7fe82fb1476293c2f28a430d5a1e644b3881d1a76286c1a981c712ba326c6ce8b9f1a8a2e0c39d87390e62275c04a8d950bfe1f8c03f83f31b8b22241684d9585f628ec52785e514861ab43cc8967103a34ec50d8353038e257464d8d9d173e35144ad8bdb17061cec39c89d7012a264c6e28d951a6d37162f28a4305f628ec52786ad0f32259448d90e49b3b0bec51d8a4f0bca290c356879912ca246c69d8a1b038e0d4c4b3881d12b62f6c5c1873114961cec39c872f13ae029405180950de235c43c487fb0f8a362c38189331b2b37144194d8b84fe0a141fa4d71898e18c269dc063021e34ec031810f149e179452186ad0b32163c6f28a2a9a77028404f8b468bcb2e0c39785e51ae228cc5278d8b1b2a0bec51d806317061cbc69d879912ce20744b2891b12b62f6c4eb80951bd21fa463d85ed0bfe01fc4448fe50afe286c23281c714560fcc1f78d9d04fb09f41684d8b9ae228cc527806317061cbc69d8d8b1456373450d810f0b1e379651784210f3225745f6855300c6028404f80c106b604fa2f2c7370bc937365278d711466362c515806317061cbc69d879912ca246c6ce85e58bca292a284c5fd0a11371617d8a3b242e379a6cec2fb08f628ea6c5cb830e5e3c4a6b8ca4f05f628ec2fc806317061cbc69d87991bda256a69dc6a919892e0e0318b830d5234ec52786ad0d6e290c5258e31198934ee0318d8100c60bec51d8b83168228cc2fc86a90caa018452186af14560d746b2898b041e31f42d78a1b038e31a46b64b418d5219540308d3b1682293c1ae8d651316083a5a0c6a90d5a1aec5218b41145534ee35480a3013e34ec52786ad14860d5468b4d3b8d520d643d8859714561abc6c08a42970737a45c14ccd8c961a3a5dcc34d1bfd2e0e17d8a3b1706290c3258ccd149e34ec51985f90fda26044798857111e311c6d991070d1e08445158a3314862ee451785a30dca37ba5dcca2b05f628ec2fc8063010602040428547207e03bc9428baf0b5e422c50d834d177134ee6668a4f1706290c3258063063215a481087e71302261c6d9881d0d1e08446f282fb1476020c0408a2707aa42ac8be8a1e9707018c6c08ccd149d21663798a4b0d8e397a2d8c6f71a6d11663988a4b0fe2362a031ca230caa0bec51d80a50146020c0408061010a018c22c8a4b0b621cbc42c8a4f0dc21e2c3c387f10de21cb452992a716572f143af498b8146027c12a81e904a5216617d8a3b1446116452585b10e5e0d243ce895b17b6257464d879713ae02544c985e51486192c35687390e76291c38486e314561d845298d611e4e20cc8c78393072a34da3b0c2fb1ae228ea3afc5f319711c2617d80a501461e2c3c387090ff5179617d80a501461b2c3c587870fa61fea2d8ca230bca293c1a48c070b61179651183bd0fce116452586e114460ef4051809f010626044bf89851b6e311c625891b1656179450f836304aa094c0fe82310ebe28cc42c8761145d17966db888f1cda028c04f834105b6418c2f2898b042228bc519824f17063a7a595cdb70dc20ef417d8a3b0106020404285ed0bf217cc5198a371656422c1a082db0bca0c9c7f78a2e96573abc3f887c114a6315c513498b8146027c1a082db20c6) (ReplayFast.packedGroup 6 0x17e02f809512fd017e0f48a4f00be262c05180a500c628fc36987870e5e0bec51d80830102021472187e517fe289a04ac1e9149e02545298c4b1a4611cc50f41e9812a017c4c582fb014a028c3cb81e90d521fec3c641e985f628ec04a8a530f2e028402f898b014a028c0418081010a1fec3c48e7b0e5e1d5477592a6812b0bec51d8063147e017c7208a4f1316020c04080850f721eec51b8a270be63ad44c0888f190a1e64354867903e2467469e908a80bf0254527805f1486292c39882fb1476020c0408085148e1ef43df8a37144e17cc8e48d1a812b0bec51d809514950186642914a80bf018c51f85e51c2210bc45c847705f6020c04080851cda1b0433c805f0ffa1edc3dc87510c3e3eec34f846f03d247a4485405f80be22e40318a3f1c221b0473687e10f561eb452985a71946286a02fc8b900c628fc70886c10cf21794217847705f6020c030805f010a39dc72a87ad0ea20c1c3db83ae9cef1f5c3fe4e5580c628fc04286c11f7630dc2374e1185f628ec52585130bca28bc20882fb1476020c0408085148e1ef451b85f30a6a3f4c3144d4b837e352a700c5f30fca37be4c2891b1b61375645c86789b6317cc3144095810602040428513229632146d88a53012a02826d2cbed1b05030e06183008bcb17940318a3f1b2f19dc45cca4700c628fc378870f117136061d880ef1acb17e42ba8c23976a330a2f2c063147e179436b8a4a93af043c1ab83389327006c073498b80c63a4a478c2db23ed17960318a3f0bca1b6c52745e58d52335c2f248b98142294a2f2c5e505f628ec2898083010202146d88a53012b1be437d8a470f7a28dc2f982fb14762604903891713ae02544c98e810c5e1f9440381932541179605085e4823b25cc7d58976814304743e38973190a380423980a0823b02843e3833f00c628fc051809f12e6321423988b9149d028608e8a2f0142027c0418081010a422c4c5833f1aca0d045ab834d144625cc50d90211b0223cc62388f10b5e14cc6bb8a43145603042268c229acb0214041808121160d3c527498b931634d64798d349317262c69ac9730f8d262e4c58a27010a020c040908b188e34d408e8a2f05f628ec5198d830a66018c4eb89930f823d943e388ff1ef225b44bb8d651076246c26f89949a6b262c513808501060204845811d145e34d406690271b2d34d62b4888f1a62293c04280830102422c050809f143640842cd82db07220bfc060814101de39f24c5cd31149e021404180812116047451780a1013e0e1c16e87cf12e623cc44782ff0182033450d898b0a6628cc2cd8367028d262e5d281f100c628fc2a584110db619ea2e8c387246d0cc6066834305fd047617d8a3b00c628fc1988a4f1cb228ac6d28a1b0db639b408e8a431a6a3a7c519844d0aca10bc2fc8ca31316242c2e880ef0aea371e8c188fc9a6b0cc45278d351b4b018c51f8d418db6457a69ac331149e11cc02f8a1b01ce02e42e88ca3810a020c04084732116018c51f86db06ba288c7fe839117830ef45cc8cb88ba3006c17d8a3b01060cc45278063147e1b6c08e80a3013e33d4129858d046228cc19b83b1178a330a239c063147e1b6c051809f17810cc60418081010a11cc84583312136286a25bc5fd19c90cc60318a3f066212dc0ff890b01ae4a4c2e844b7896e0cfc2e8cc0b010a020c04084731eb512de051809f04aa1aa441444ad81c611fe1b0831288e7018c51f8473023a290c6d2882888e7018c51f820b08e6156418985d1062911ce17d8a3b00c628fc105811d148619ec35486d70dba1e645258a2b12c6144c4a390b48663047452182fb1476018c51f805f003a10bc1988e771cda15742b290df0b1e28ac3cc80e712c6082c4a3867b0dae42dc525433180c628fc217879705f60cc42ae856508e6082c071867b0dba16e2239c063147e10bc19885650aba0bec51d8a33003a047452180830102017c04280e70b4a28ac23986b51f6e1e64256895d1206291c25b8a370a7617bc2e0433180c628fc217811d06621b7433d8def0b4a286c84d8e5486630cc408e8063147e021423984b7148d04760318a3f0d8a028c04f811d144e11fc5278d8114463ff4507897f1896244450f8bc184163502488c3870f9111fe0318a3f0d8a028c04f80830102021423f833f04aa094c10582271a6a422a23fc38312dd047617d8bc100c628fc36280a30142027c0418081010a11fc6ea8a331c22293c65185b91b8e288c08e8f5704aa04fc0f8820b0182422c1a289109eaf020c0408085067e0d847e1896e9c23018c51f80851cda38442b2842f121611bc5c94e1180c628fc02f8e110b4e15645f880e69c23018c51f86c500be30d45f4836701cd37560318a3f0d8a0bec73687c11eae37545278d811c2111fe17d847f1cda1f047ab91e9149e37563e38973190a37543ce51e99d3e02e45cd447f803a0bec51d8bc100c628fc362808301020214519846f0bf21f0451b853b08fe293c6c08fbb14461cbc3f28981188e361c50d915f8b4e42ee1b387b088ff0bec51d8a330bf228ac3e3897312ee311c642891b0f3211fc2b64bc180c628fc0418081010a39645e08435149e16945f88a1b2116426e716895d18962d5a7fece6d05f628ec2f685f91466384674f858d0f6238445cd4fef877a418a7e1c39121153d6e5ab908a9cff))))) (q (q (q (ReplayFast.packedGroup 6 0x1a2c96a52e39b6e22043288836a5c30fb465682fca5bf1b942d192dd86ba1ec296dc35524414b661a9834914ad4b5e1a98a68a32719248c9863e9fa710847e98dcea5ab384c3f352d3845e0cd2968c1ff0cf54b3e0fe830e9f831a7c7e086a2a597312c70c52c992ba256c6258bdb224e4b2c96487350c0e1f92964c3c721f64b22965c95b17b6449c4ae8c4b21f61fa463d8609259320cc8f8426784ce005a960ccdf185d027e361809ea53310442b34e6b8c0639aa49ec7e718f624f2718ca8115aa299c7188ac2a3d70a1494c50458502411202fc05f23d5488602f9220a457017c915522580be4892007c05f001d3d4602f8f5098a7017c629471180be1c42760c05f1d81317602f8c5c9d73017c75c401780be005a00ac05f0029006602f801899ab017c66a472980be1ca2763c05f1d8d1c2e02f870a9803017c6004b9780be2e5a026c05f00992e4602f8b9080df017c037471580be1c5295fc53324361e72953c6c90e8a118c35052a399fa2bea950c64b0d5a199a6d1c35b1b45175602f85d90baa01ba949c34f16854a461ad8fd6a51b0d348bb5289852e0c5283cc05f003241e2942c05f19aa1caa941c05f0416489293ac3491aa549c6321864709a214b2752c7f71d4949b66038cfca453017c91451cf852a06241d651c985320a5c18b51ad8c52439488a45498eda15225f9c05f06721a8c5f9869e9db73b6c3b1519b8b02460605c8118a2ff017c2ed85df00dd45763f6912b9b6a333242cc73110b2331a85bc3bd0fd942d602f8017002a006448e509b9082212a81cc05f086a417c33b867b13e6136414b806e9e1f24b44c18f0ea06f17e471e503589f2103425c50218d9e1a7a5d9c6d117653ff608a833c9fd307fc7aa4fc3811a02442378eeb803a046a38bc6ad1dd614d439887169afb06ac6be4fb782fe07427d5c6bf0d3d3e2e35d842109013dee3568a809eb711842bf4f5780964a427a0c34b14e13b0e439886c8a1f0e4c16783ec883f143c20f84809d530b2c1294e938226021a73fc6f10a0e1e0a73ec5f91b3214cc4c0897f130a23cc6238c4b1236360c6bb856d0f8e1f2c4ca842302ea114c37f91149b2b09246ca432d87860b8c1964105820a021a73dc7c7179632e273bc479150939b67218bcb2555398e11082509cb3164c2bf4c39884230e272ac22f0d3d393e483897f0fdd39069558e1197963ad26ffcbdb11761fa43f285c1056213a449e4df9889a30e63578c389baf1b7c2d484a09bab29cc1718a709b9f17bc3144d5d868235726d4c533237e1f1a6cbcab30de62ab26bec0bd02c5341e5388a5514e633761a383b3211932de35c84211c9d328e35786ab158d327602f80151d852d9e29b81f316cd308608685809823071c6798d2a9243088c19a4067819a0d3403341d583a607540bf892096eb2dd45bf4bff80be005c00c801512b12fd68188a6e97e706c45c84a538822129a527c04b04a5292e1628080948f045c2c04a3f91ee297a040c05f0101137e3c784de94771abc7a049df868e4a8a4c5c2db13bd1d3e360898a8e9b1d34048874e946714ec7c54a2f8d72466a515c6b91bd925560148954944f00ec8d64a2385ba460250dc3411cf9277e1a18d7c9317427481b494993823fa247bc34d11ed242e38d915c880b10147bd48b98e8e473a42ac589223509ae15e903483d707ac1354761817a45fa239c4a709e612aa0f4c05f002e005400c894881433a44546409f9a0e017c00a8019002e277a042c227162d020e02f8cb68103005c754406395ba40fc576405f80c628fc02f8a2b01021b642394081810a020c040809f211607a4050834f069a293c4c58a1a814302840318a3f00be28ac4858a4f1cb228bc04280830102027c84581e91316286c0668855111622e418240a181421d84529490b810a020c040809f211602845298e63010a020c040809f2116215461088b9810a020c040809f21160df451380a11b9d21560318855147d07a60f48a230142294c04280830102027c8458341149e1e744ad876197b61d820f4ca2300c628fc0f4885583e2375217dc85d11f107a60508a5303d202140418081013e422c447809506fa36a20f4c2fb1476018c51f80850106020404f908b00be28ac72c8a2f05b60d0448b81e9143603340e388b917ea18ac42a85330bda04ac81c8a3283d3027c0318a3f00be28ac72c85af25a5028604280830102027c8458063147e02841c886f10cf207c40f48a2319ba02520f4c0a10de207a45178063147e19e40f8890b143602140418081013e422c4c58a4f14870d3c50fcc0b1a45262e02f8a2b00c628fc49cc35f21a9242e04280830102027c8458391069a03341828bf31bfd22e66548bed010a020c040809f211632746e041e980be28ac0318cd9147d028e21a8564813f07a419f805f1456018c51f80a3013e082c36e82548bcb110c34e872f1ad911ce36186d50d52293c0408083010a0bec51d8a4314961cc4775912a875f30442a541e983d2018c51f805f145610d445c86dd0ced07a60f48a5301421bc45178473149e018c51f83af0cee10446048083010202145f68c4b0a96315c29a8e7e875f1aa46fc41e980c628fc02f8a2b0dba07a2183c9390ae507a62398a4f145e018c51f81e90f3a25745f6854b0822365a0f4c0830102021429a9282814b0e4404ac3411bad) (q (ReplayFast.packedGroup 6 0x2aca9b3c10f022a00fc2dd84090afd4d8e57493550aed4d468a68338a0d741ac4cc534585ba0df41b8534386fa48520b1c7c102c5459e3fd87890dcd058e3dc8162875716241d54d7da7262c7224fd3510b95126e39793430fcd119e00c801519e10eae2c0857f193a0454233804282c70eac8b381630762104435483d507a2024416382c31afa17b49a2849f0c224d8c24d859f0d4e4d4c9bc8561175e49fc06e811a893702449b184110d522c7c35393530dce4d9c24d84290ac203740445363891e4dfa24fc0910ffa188424f93630dce16346355363891e10a45c681150111127e36786a9093d4d469b18560893f17b4353857d06720cfc24f53458dc2459c1ea93451af9459e04791669afb0eac0b18091011a0b1c1618d490b964d8c2b08d7d09364d8c1d883d126f64d429bfc40908dd4dee74f85a70f520ce405e811aa6a3052420886a90dce1a9c2048043017a0ce465f833f163e27fc558935117024dec333879126362a0a9bdcb0f26d3287c53f4d7d875602349b1856105720b0c163809102c61aa41e8937b0b3e35f458e93690f3135f604693630ac216842c48d7d003a046c6014d7d811205746be537b892e1e243d187fa93c70d841884497892e133c29543ab8f820eaa2e4c34f06822a7a24fc7e9130232143cd8b1c87571ee424f938f26fe0eac9bd81ad0b924e444f185050dc61b443a649e3803200544f1843ea6f70eac2e593450bda0ec4370939892a700544a953458bda0ec43549344a6c702ec9bd535192ea4aaa24fc49f26c64d429ccc7e912fe4e5e6258b1f13fe1f1a9a8c6e526a14e364ff87c8a6a31aa420887b926fe0b0c16386a726a602341d583b127224d442e553638dc2127e9bf82c3058e1a9c9c78411271a1b9c24d849f26c54e5623c8b20a6c70b0c16386a726a61ee415c83b10d520f449b193950bda4de29cacb1d0ff215fc31f939399be4e0a9b1c35526c6092a9c6c08d07621aa458e83ab0dc64e449c685caa72310f4220801d13c54e3e24b84cf088135f66be8c02a71b17b49a3538180d601b41d6537f891e102421e41638f82058a9bccb1f26cf27fc3f4898112fe3a3462586670f924d261c88a7e82c74de48b38017057e020c0b1867303dd459e0da81ad22cd058e3de816284571ff43d74163a692023416182bf02c6126c0f7801b26f235249bf822b08224d9a9bfd37f0b95058e11593791a92023400f801b082210ec03581630b964d9c9c0422b858e4e34247822aa71b4de46a4808d003e006c208843b00d64e040b185cb0bda1ee40f883b10d521b2c0fe87e9130225fc7468c4b163e27fc33787c9155a0e1c53f53498f824d229c5c26503dd4e264ff8b1ea70f4b643cd538588f22c6a9a4d379269219cc9c087bd1a914e0e3f487e726b21cc49ad5349a6f24e14247801f082210fc1d5938300d64e0400d81630b961ef42f68017058e07c4354822b26a64e1c36f8b1b161619ac9a4891ea70f005c1159363a6a607c43549362a6cf07c41d886a90bda4d9a9c2c01f087a10e433984cb27034e049c1c1b5035a172a9c0c01701060afc0f7537fa6f615829becaad155e11e4559537b82f2058a857d0af230d4de63e093778122023c1ea5375805a1e62075c143028a05fc075537395fe2abc54090a914cd4dc65598a85160640c4535536f95ae153c2998ae6a6db2a9c2998aa4a6d7126c247857ea6a317b458f89ff26a14d9e9b593531d1a4d9a9b5c9810fd14da66428b1f247a2a0a9b3c66b16154d969a9936396164a5458e52cf86c64b3a9a7d35313fe44b658d934f22594d861b1830ea6bf2bb42fc8b06a6bb4d6c23c9341a6822b8a9adcaff0bf22b929accae90bf22c0a9abc44d15894d5658a844d158d4d4e74d8b0aa6a31fa49a7c981269b3a3499f534b95d617e4582534997b644b29a3ccdf0fd14d163f49343930232143cc8b1ca68317e457e533f8cce2c2a09cc1391275333622685330902235c45e4bc98d5a2f24666533d86a232925b3cba116e6154c5b3854aa677360c2a5853515bd4ce60fe8e629a1314a468453378dae4a0a99ac59d263d4cce175883aa6631b1434e532f819a29c2996c6c5265707fc5ca532988222fc2993c20b1729163e2c791bd01c6158426a8cd5001e4c961038316904b07140e38824a647163c93f51bd81c646f2990c6c50d3d3e760a58f9c9d1f1084747531f8d8640e298ec3330d4d4c6e1c38911263322a41b853178b1640e298ac76d0cf13d6e2c58f5aa627158c4f980e6a623088c19d41378aca04dc2ae530f8c6a18cc2ae530d8d761e82985c22717654c262358042a60f0e441f753058d8a1a8a981c46b0d4d4c0608a8580a5ff0ae43c452fd8e961d2464e52fb8e8a1d1c64e487190e220aa97cc3551dad4bde235846d002a010a4b5c019002a005c4b552f587064234979cc4911614bc61298251051e0b62977c35512414bb603784370ab94bae035817f0a5a1902974cc4b1bca1f2a973c5a122fe1582916c2050625488610692210cf93b0e3a182a785aa1e1a0ecc1d9054e09d4761511f8d5a0d143cf4d9b8a66366a6e9d20f223d31b6299922d0f310f6e2fc92e70f960f6c3ce895b12ca2f6c48d8dd319850f6e2fc83db07ce31b2973c5f912e625b44bb8c8517b6246c3ce8cc307c618aa972c39105420bf49338ec384363b0c0fc52d5877a) (ReplayFast.packedGroup 6 0x4ff461486cf252e50bc9cc417782ee474c36d938e893f1b8420587c1003a05dc20484110d5210bc2149187085a4d3c2cf849f0c8144b6a2587bd225a4e6a9ccd39d273144b62f686db27121044354912ca89b140c3a853578c26185400c4e65a6ae3992896c6cf22594d3e367934ea25b4d4c896544b8dc24e6aa24c3550621511e40e8b1f160229a45418eb719323d2a9cdc7bd0f721f049cd544592ba312c9d7544395b614cc575544198963adc3e4543f877a2a7aa1eccb9152d50ee2998d26a87313d4281878896f32a145748ad9153a2de45354e519ca21f92a1bcb13158a2b9c5808b1b27463c3c42d543592fe312c9c68b1ea8672a6c573898b14d150c69d187e4a85b4e8c6fd5037958a2c6c81b8b00a8530ef454e5403877a2a6221ec7c108794eee1de8a9aa7172f6c9bcccb915354b3e9c58016887b1ee49dd86cf27761b8421e4a078122281a21ed2cf277610f4a128411285243ac21d84d5285a4de29aec7bd269f2c7c58d935d269d4de635487fd280616343de9379285f2c7c9ad9359285e11e457154038d5215843d783672146500c9bc542d88760d8ca16542fa6b617e423c8afca85b4e043fe83110ab21ebaa15c0890116021c09c536788f22ab2967d3bb0d9e4eec37093bb087a167c8999425189e1044354942921d610ec26793670bda184c30a8139259e4de63de935319324de2967c0dd01124e0496754298dca4eeaa13c981142d10f69dd94250dca10f2a12c6db2775508e3988692893f14b404784f5093d50866df8ac4a83f0ecc54c4e119c22315aa0ec7bd1561506e62b8bcb1c85506635483d8a82f2adc58c8b230e62390aa0ac7cb0706348c539541387060e44539541182163272a07c335026a0cf2a06c3b71545502e2d0927ea81313fc23854079f6e190aa02d3a31fb5500e2f685ca817b02f401f494b91ae252aa00c3b7155d4ff60d993fca7ff2a542fc8a90a7fb06ac2e553dba7b61f922e9ce430ba62aaa9fdc0e125cd4fe61db93f795564fd62fc8aa6a7e70d54187437595ca361c533427f8ed209fc3b142a986ea0aa41b853f1951a349c54c53ef81f2298a9f6c0cd26e921c67c88a3883ef21c40fb53eb87662a7290dd21b0f314fa61718a9ea7cf085c07d8a2690fb21f43cd53e58a664f8e1718e3aa7c302e401f53df868a0d4452b53dd955a2d6c54b53dba7b21cc454e8a0f15654f665578a0f153104e600a8bff03d2005c09c53d7843a07ba9eacaed15ba2a2462d8a6ea7a707ec0f753d19c862ada9e7c207061d4f36308857ea79709740f753c9952e11e454e53c7922229f26a4c4fd1a914eee3de93baa78b0ef454553c38b0602e467853c19b6a390a6eacea11ba94efe5ed93bd95ce2c0464c8cc2a7771ee49cd53b987862a3a9d9c3c315354ec664c87e8a75b256c5ed8cd0a7572adc1e18aa0a73b2a6c1e18ab0a7371aa458e879912ba4e5e62593af163d4d9e2e586410346127a8b3c3b7155938de1db8ab699330edc5584c4f8b9a34325efcab7160e2a248548a6e902b341c53e41638f82058a15fc2bf05720a6a3a6c5f9160118ee5768a8915422e0c53745eb836232720b1c7bd02c5174e6b68aa68aab2ad470c8a8687b3313c3cc416382c6171c1ec45058ba601ba24bcadd0a662bb21ecc49702c60f6400e801f08161024215842f272e1b6c3dc867309aa104435485550d8a17ac28283d08bd72c7440a916727263442282c74d0f720ec42bf858703624d9c1978333021e18ec0268bdf0a0a092c15c90788aab15542f583d127364e7471b8587065e32629ced3ab1b2225cc4798c8527654e6e18a830f06ae03a29c9ce191505344656e85b715d915560c3818906290f6624b81631a224e5c36d85d70b9a15542ad84350ce60ec435486c527362c741ec84710afe4e4a1ecc08f07b14e6e4438b1d27363f949c9539b97be2c729cbc6d7092d4d965418e1915614bfe55380f914b1344624b81630dba34428b3caa526da39225efd39b0f3225745ef8c4b150638649bd4bbd977a360a6bec3570625125e3de84968eff17e46fe41ad836206b405f80868dcf315c556449782c6171c24b449b858e4bfa24bc49702c64ec42eb84110d521b8436793ac892f058c26a9137276215542bf85cd07621aa424b849b0da235f224dc6e3092f058c26a913727621aa420885d70b9a125c2ea843b003e09bc24d85310efe1b2c58e93650f3207c44ae829b18960dec9ce449b87621aa41ea83d10ff6023c24d86e70ea2369a24dc49b05ae1e2224bc16309aa44dc9d885550bae173404882c705860ae424b939708521a9c8b383d10dc21ff4635539782c64ec42e68091092e135489b85d7082210ec37286a9272d4ede58085f915cd4e5e15c82c3058e1fec3c493b5272d0f6604883d892a7006400b8952a76b1a9c9a95397a76a4e5c67153b5961e2c945a58b20a7631ee49d853b38f322b6c6c18aeaa76310440b184d508822c7c35486e327121b449a653af9d6e1f2a9d6cb1f27124d369a9934ca7572b7457685b716494d363e3934d12e54ea6371844082c71ef40b153a7a4520c529d2c3490f354e565878b25272a2c5a9cfc9a325c9058e0b186db02c64e7c1d886a90d8a2c743cc8bdf27472c4c9d0c73116354e7e36b8162a73b1f2c58f531b85ba4c6a9cdcb19164a2c8c5448a6f06a232429bdcaaf0e62))) (q (q (ReplayFast.packedGroup 6 0x28fea0a8973110214cc51f5167aa6654fc58891672a6954fea99953f15da4d7c6cc8acaaa7f0edca9a5073955e2c645d3caff2802299ca368d0b21192e961db8ba514de40c45444ba5876e3754a0a838312e625b44bc888f11022f6c451881d0a72485c3f3836f06e2341c5d2873b20e60e145d3553d95ba297453b94151a1642aaa9cd53915422bb49af953ba7ca29baa9cd50d076e54e47088c570bf225e452f881d068e4232a9cc9a114422a4473e91b8aa6f192c210913aaa6b542ca86864b08421abc89d83830a6626c451889f5266554ce56e8acd2a6317e4708552d934a2894a968aa6aa5f2abc58c935b1c2154b655b8aad151639f45f35505aa0a2ab2268c4d909a154ae9c287ac89a313443c64bef8a6611342898beeaa5303345345371a6e22b629c2c7b92709549e1be8b98aa4b2b64a149370aa472ab453f8ad315fa29941db9030aa433f1c855513ba276152aa8fc4211d2954762998c60a70b4e1485f53fd8f7a1c9a5c3cb8717053b2e1d993fc98734d4c9b38c39152e54541e18eca987311e456c8ac7274630e2a8dd38927462c2ca4d8479293a2b1c9aa8c38aa332c445658aed2a2e512aa87d389163e543c58555178e622c8aa8ac7311619544e55b8add160e29bc54495119c6e40c2a1bc5cd0b3e15729c2d39b0db64e1281bd43715ce1e3c81b550f88f2527451d8ac6a70b4e14804544b8842127c6d28928a70b1ef458587bd28964e1276dcedb0f8d535e00a94d69aaf07c46ab5367a6ce2aca7d2c5ad1f4922f645f88bc97f31084188830f018207c45fc550da6823842a85d4871c2154261c183b718c226c451889f526662b32630c44d18c154165538aa5154654145555507a75e4efe9df896caa0b17e46cc5503803a0462a80d3b9154953fe5c58ccaa9fb0ecc81854bf819e52fa98cc2e307064aac1d99318a023404457554fb89fa12eaa7ccae716fe29a2a7bcb01038e29a2a7ac20b110d53ce1a48a9aa9e30d4c52a417b852a05ec037480f87da0fbc14f818f101d2e9e5d38152a9df2a3c5388d2b14ad53b653f864b150153ae10393f2a9d30df454254e7839e1902a72c37d10f949d65569275152d538e0d381b1028953863e387cb0706365aa6fcb151c4a2c22a6ec3011505536e845838721694cce32587cb12e63a34a29896d114623cc2108ba11476152c2a986ff0f2614dc1b8836f02da076c99954d9948251f451454d7802e006449d54d5a9aa2b02a66d4cd15cd53565848ad328762b8aa69c2cb291553465578aa715464db469354cf95aa2b3424f8ab8a99b2c045348a9b038e00c2640c15319020b42a65cb1928762b725d2cba5102951aea358acaa99318aca6054c795da531662b8aa6a987042401f54c198ae2aaaa5fc0c712a952f64c094bb9b6e277aa5cc793201d52de6da897ca96b0a54148824aa96717e485b4cf98c9633e2a58c34f150152be2d5836101be073c79b51c9a3921752a56c7bd13fd52ae9e7806ea95311e458154a78f7a4e8aa52c3451a8509a613481eea94751cc3cd54a182fe060418853d196461cc49e8549f94b2315c537549d95b211e456e549b95d211e457654998b4a49fa999cd371fee4ccc40154978886332aa4ac533151d255e00c89569ff7326c6548ffb120d524e00d80e8a92328b4210915aa91f337c75a548d85ea4dd2902cc9b120e4814335548b86fa0d3c1f6548995560b7453e5487957617e455f5485813a0264318548385021f22a40c3b1067551fe75a8a72a8fb027404b8a31089a1222a3dcd610f1e396aa3cc2f50a9d51de1aa8a9e9a331cbc68c42ad8842192c2fe85ff124628ec15686ff12e62d9e74688f316cd0ab6325918b1e5634dc419873b28ee24a44bf82aca8ef108464d8bed16cd356e2a9854b019e356aa3ac39d279d43be37f90eea8e7498c4ae54719556386453e546f81aa11faa36cc57155d51ae62b8aa2a8d3061c0374c7f877e31faa33c73908a61a32491c6fd1246514aa32c09901360fcaa31c8e50a2d5186077812aa8bf17f42ff8b4d082e201aa2ec95d1896105aa2dcc4b1b91516601d80390d21515e26487c69b931bf43e344418b3a11020b1c6a9082237240b154558f762ac263fc41718fd482e90587caa8a7108c37e8666a8a30714318544f8fea1f82910c06d244150be96d938127e550967218aa48ec72c6c5808fd50ec5500e7218a72a7fb0b8c9a28d5d032e02bc5a84ec184163b0433e4107820e00fa2a2c6510d19003600685448a33204c4758518832b067c0ca53a9870e0b741b74195832a04ba28cc4870912131428c53998b9a502a9b5c67102c54d763f487e528521cc4a01534da7461f9a78ccf191a4541e6565844d15d931be9db8c6e9a232f143f345cf802a41e2282c5cf0a0911062e6855c887b08349d3440ba47a2c7a0bbc1630d9e1ee40b186a90f7a1b14365840a82c71ee421e816309aa4d7422086e5087a4d740b184d5088205dc20886a90f7a4dac688843d02c613549ae93a89a234e549c4934d1a214e461c88a86a71f17e4566535d8f8250929a7d41b156944b65688513157130a66918a82887b4e6c0b185cd0bae05dc26a84110d52512c21e9137230e4d7224fc64b10b510f6217843c88174e2458f8829163905de2e3816382c610f400e840b08124e6c3de87b9225a172c3e086e1093e05dc36d86e52722) (ReplayFast.packedGroup 6 0x1ec44c085ad111e546668f8a689cff1ef473f54a794ae48f46db888125aa418a73fc83715ce4e14a538e7ea78320dc3fb926b278154365668aa714f246bc52f53c1a70a1fdc9e092419baa2b345538a790706490452f95098b5a52b61b387b4a93b0d041a38a54a7831fdc3d585ad0f7a39fe6ea8e7f20a72a945398a8b257a296273fc3831cfe414c538924114ad414e5348d5f113232a468f8a829cff29dc5478a5d01f2541241bc13d1cfe2adc58c8add160e2bb4299935f1c6e3ad46308981159636dc623856d08a2114c82988371541414e9e0813d270a414a41bc53314a228544e882e31c7620dc537833f21a94f0673f8add15da2c1c50a89d1156e04f432a8a8905ba4d7c7c78eb4a6fb1ff46bc4f9b889a14cc4478c4711020c0ca1d85730ca2194c063819f1f3547461b387aca0e72a9c2fc936d256a285a829c3592505365652e83b7187342ac7e38cc290730d9c86a417ba7722a3c52e834715a22b345478a5d211a32246af413d82f620e409e8e590886164c5888b19156e4e145d5870d9646545c9e0897c827b20e456e8aed0a662c64588864b156e05ec9c2813d16464f44355897f2a323e342d48be9151104f65768b1116321fdc09e8acb0e1a0b8c16e8aa129522a22386c5330c96414a09ec7f70b521ed409e870c907320e49be8c3916125454a568e6c987336540bd8e590886164c41c938520e61ef43d88b132712328c1ae8c38a0e720e48e88d9502f6164c2c080ef10724e14a4e92dd08f22a748398a6b2a0a2a141b287b0aa0b0b8ca825073a35e31f45424d959b2a2c2455688392a2a506a6cac83926fa365441c90732a122c5457288ab1585542683988390f7a546aa54c3590f59529e2d690baa0e741cc0bd85a9270a42ea839c83920e6474658a86f307061f244b68bdb294e390a8d7c38305ba49026afc2e3068e357a839c17b0b524e1496e88392936192c0bd85a91b2a20e49c28be90a663754440897325561bcc5358a9d257a2a126cac839055b0ab456a4d098886141c250483982f61fdc9c288390b261eaa627c1a503a120e6839835d02f641cc8348839155a4db45458367154e2abc9c28a59189e2a8c2d4870c989f10842268d4711fa0d8c5f68c5b14e520e68399069067e20e45848a9915ca0ecc1718533189e2dfc1b38a66989f226448387bd1d3520e60bd907320d24e1441c8a9707660b8c1b3833f15c614cc6278a6501f22dfc44f88bf0ae611343868ac0989f16a42d68ac114ca11348e88b7e907305ec83990692a1220e41b38a9105c60e0ca868a5e907341a41b38838827b1fdc2948d090c7e04f48d784a90812313a41cc33f0fee4e14386883929511c363fb85290c8e18fc0c1850503a2023c0468d950f1a1e2c3868754aa1305ec83990690fee4e142d485ad29525424548838305c65436920836314f154263fb85a90b5a52a419f8839876e20e41b18dd4907314cc3258907113224a45bf8839151952a652b82e30c96296c52f853320a7414c41c50239b6645d466581f1204541ce0bd93850fee1eb25d2c8f714b105ee0bd907329522e94a9754a9a0aa52a455b8add1c6e0d8c4ed8a88a9530d8c1ae83672a4a11e4a91507382f61ff4a955055960e2bf4a548afe945728ac3c78e90855b5274569417b82f654245d282ad20ad2e9619f8b19280251b48398c4b20aa166c1b28dd520662a62156c2ad2011276e818836714dd0ab6a84817b06c641a4a0a8979103a25cc6db833f055a16040778ba514e6424484989daaa1305ec3ab952f2a122c1c57e8ad115562b8432585332a1a29f4a44952d910248f2a86c35906ca2a541b98a62aa130d741b3950c82f705ec82b5505a47a4cce6db8d5ca4830d349204ccd97964eba1b9c2e3120e22644ef417b82f60dcc6668aaf16322b54a00946d15020b7447b8c4b14ce41542cd8a9922cf0d048194ccd86e605ec9c28ccd156e2b7471b8a89206222345374ccd86e605ec9c290690f620ab6a0a897311e6165c2cd89912a460ab44f08a1d14e629d41db933286e754bc0bd8373156e2b745888aed26be2a243258a3f8a66203675a8f8d12fd0dce0bd8757270a1ec4a998ccd0b5e548c3258a3f2a5a29ca0bdd0bf270a0dcc3d885970f7a2c7c9d7897311e62c2c56b899115620e0c1db953081d303a41888313270205ea1b9c5bd1cfe2adc4e88a1514a22b745888aed26be38dc32585331d6a26044bf898511e6311c44088a512363dcc031856d05c60ba417590e501de11442298aa118b22ebc40688090586219441583d520fe0dfc0c6837304b220d273fc7bd2a0d3336a8291670f26542241cc5330c9620e45c084210d5e127c66686670e5e39fa074c0bb02f203a2a9ec3711102066c299883caa73166c85d533387064ccaa98cac514122914999c6af26652e163c98b85062154b6a9989a5144a2a9c55b936d155a17e473e94150fca330c4b9873b078223cc623918d16e6289c2b6550daa6654b4a9c9532947f542c16e8a3f2a7d542e53c953115115426a85950d0d5e54225d2c5bd2a7a2e9455b941512e623cc5dc836714b12e96a9e833f06ce0d74a91864b174954f655283672a7954cea998aa4855b0ab45528ab714b22fd6a0a8cd317710ab6a9e82ad1c6e2fd2156c2dd282a25cc479899111ee277452d8a190d5e0ab4708553f95da4d7ca9ad1c714dd)) (q (ReplayFast.packedGroup 6 0x4e32309d069027a184c30a85ed0fee49ac1db85330fd2281c4c091ab1542311c720943b0de233dc54646218c42416a503c2e31f0527665f68c4b194e360a4c5c6dd250520c610592250f67095412882b7046118e63de93528c4318843dc952e8c435074310863913b220c43dc813d0c9617b43fe90692aca262c3d994a90d521b6481b47b38c96262c3fe9057076e1e443c78a0713a2294450a8aa127a23f1441289af13021b649718a6f067e1eca503c6530ca2192c3c783830f9625cc4bb88f3188e246c6c18c671aee50ec88c90150c5202a49078f8693b304f42f688310f72192c4c586d325aa46724c5ce11162120c63dc88308c4318e43108ad515fe2abc09e85ed15ca3d5cab34621827a18e44c58a730c420d645538aa515564db43dc8ab7140e3af462c80ef207e2e1447e4621954e4db409e85ed151627645598731077a1fb44c08c471b0e53443108a5893b32a9c5528aab144a269409e85ed0eae1ee455b8a171cfa2ab43699072931704f42f6863920d2308c5038ebd1316276453c8ae922fa3ad43988211130236cc34786a9295249063dc87fc93b304f45038ebd13b2316407785330bda15c462389811d6927665038ebd06ba17b453e947f1302311c7d0903e931741a43dc813d0bda262c31089d89e0f0d8c783507594ca4f8c54b4b8597da312c5c289069eaf14cc62b897312ee23cc62388811236319c6c18d7722323de417582e921ca18ac40181c7107e0342778cddd1b7d39fe0e39074984704f43dc8a071d7a17b44188e7f18b203bc7088aed160e38dc61180629cff17b44c589d906ca27ae36f8ef093b30edc7088aed160e5474565498b9c222bb4a9d8aa0917b0b8c45e8d869063542c53e463982ba416a181c35b26210576aa993bf106250743dc85ed02ba384458c415d8bda55840ae87bd19322b9c56287e903172ed4a1d415d8c9617b4ab082ed07521e443c786130c2a16a44ec8eb5130225fc372888f1896262c31c86330c6e27ac0ae837d1a3e29bc49c83671ead05761c392ab0de219dc33c843308ea10ac0f8820903fe12a4181806f007a03040ae818a93d7192c1768b1113d62c324c5c88f0dca16a417687b51e0a0cfc1ae83b71cfe262c9208aec9317262c1c3952b294d39fe58883872ac527662d487f70dbe1ed44ec8e7f25ab1bc43838e41163d39fe2d487f70dbe1ed4294878d048619e24ecc33f0c961e4458891af1cfe27646db8a3fa5aa47da418d5530bda20c456a8ae5147e2abaab3c7b9163142d637094ac9063554c9df86130c2a17b4ab38aa726da42d455285bd0f7220c26cdc7312ad520c614e8a25134a27a4ab68aa3089a50ec6cd882511fa311c16f82e117da260472d87e90782204c5a688e3100a12c42098830aadb2adc1c882ed0b5255b455993670e621b643f289811102375472e898f14b20cfca95556d8b522adc17687f719ee1b7c37887b516ae25cc440835d1ba9559e3dc9566aad71acc42d5567aaa617b4ab355698f7a2b12ab3d561147e55967088aec99ef1fdc36f852919ed558e68f8a64aac3384456e4fc58f1e3f1459153bfa83a1ee43de93bf1c322c7a759c78b1d661e124c5ca6f15420df44c5555f92fe3ad25e5cbcb141d18862d7804b0dca3d7c31081b303523bf24a8c0150032005c4a8555da4ce0092aadc34d14ad55661b38940aaaf1b9493451d18fe21b848e844d389a614baaaac97f1c853d0e2d585291e850ed61da9344aaa704f482d5551819e15328f8c6f703ea2e7a8f1c53523c546b601391aca1f743ec8f84b7585b62dd2012c0990049127e357849e8b1f0d842c7544b8a6a17129d0c7572741208e1a68822a3c7009c8f14c7989de31e28d6cf91235945be35c944a9fa714cc7e9504d813645ba26fc03b09bd34be3058d2e904b114c8264139803204e2012c02510494bae0c392eaaa9f1ab46ce532d803e4cb220fc6b9083d174616e85d09abb0b6c6ae51b986d646e23cfc6ad0f3d4a1626c92849baf14a46eb4eb9845e3ae292ac5d70ab90a662ad925480bf0a6402f554d85ba46fc70c554b8132026c1fa55498e1e19e2aa3c5fb2a8b06fc315413d8f7204f2622cc451a3d550ea068abf14ea40c452d536586fa02527ffd3651565282e1db8e431ffe4d120ecc1d9141555063ee8f2f001d54fe5c18a9a86eb0dd454c5533959a29746af8a8ea6cb0edc9b853338f1a13dc2954efb90be054a41bcefb159904f69c28837027a164c3d88363106e4e1409e85930f620d7441b813d0b26160407793850f561fdc3de8dd515624e8c7218a8313024ccc54d509198ae342c848413da70a04f48d093650f7a54caa23d4472a2554cea9989db956e2b745838a891c6e276aa99d36506ce511a9b2d385027a4a0c3de8b1f106e04f49c287bd0f62166c8348ab115064d941c382dd12e623cc4478a69019a0c0c7e78552a88f5054a238978aa63347c53150378f7a40da5c2cd9117094f0610593f2a44b08149124b75819a0d0c5ba4837a01204f49e08836aa1b4e8c73686f123394f069c291a184160d8c9124e7f876e0e0c459897313020fb495587e705961bc48d04837906e04f49c28e7f1cba54349e08a59154a29cc1a68391247a54ae06688f3111e316c7e78304aa370e4491f53c1a70a20dc73f93c10f7a546a72ec5ad1cb9546e1c18ad715060b749d1835d1c86) (ReplayFast.packedGroup 6 0x2a82ae5c4ff0a061a72ae4c7cb0de64d22ae3c5ad2ae1571615d82b70d3d0b0615e82c10d3d570e2368e58ab833a3433682f5110156fe4558ac4ab7b12343204f4980d63d22addca9520c629f2a94d529150556e6ad2808317221a7aadbc2c70ea156d65668ad117ce2a3aad9d35f160e2bb45508df50ad9010602080430d4523fe22188fe8eff2c04573877f163d23fe56b8b0115ce23fc58f403f8032005c01f551d95a6547457e55b194fe0b6c54b505ba0b629daad7c6a30d3a0b143a855ad8d9e089435154b38bf252caad5c7b1092a094aad4c35d1dad52ce62f94b2ab4f2b4c5719341217156963518a4b0d395686367846f1726568227cc4fd09f21a72ad1c69f0a021a8aad0c46f00821a8aaadd49d2ab5293e3728367149d567e0ae958f993a563aacec7f72b371b84a84415d86ba248209ec00d02ba18443e0813cab335634537559782661902309c2db1f01057600687970f8205743094ef59dea1fa2148c2910f19565614b820eab272ab45578ab308f22adaac8c5ad23b5563e1ae8c1901060cda266d5890cee13340375495a92a2a4281bd03715c90cc616d8330ab1b299c535847914c9561e54d95871851562e0c983eeab1319ec14b8676ab0f25b45ed93a3102d56166cd8a98aaff0b6c1a0923eaae30d9c67a4e7795022a2473b8a7ea85b50b43e35569938a28245228b6aaa4b26f45008a3d16d500fe021803f0b0d53265448aa105b62a245508a6f293f0d0c6e05397821e0d7cab48fd685ab0b5411182528c43527c0e394c8801b00343dc87c1027a17b450b87bd0c374e5c4bf457996322c443259524801b0034ab886210f8204f430e861b0dc22fa42bc9584aaf71b84a9c55718f82003431087bd0f721b84a9c9446aabb045c64e554394e23a1c52b55258d5e2e82a87c2db07220ef41a08c49989240caa80c0cd0261537e1c88b98a7b30b6c47b452f8952129c267852ea40b0d94446400daaf61f0409e85ed0c4200342cb86e518fa37544ed952527b626044c38857111e36dc6d9881d27d64814a9193d9067e1ec2902c7c12af61884006859718fa276c09e85ed249248143fe53d99baa4f64abf897d0886160c077924d2ae148166ea93db1302223c90293eb95562b445318a7d06fa347a902d3db130a246c3db9204a7b3540452e8a7721522a92902cd8d14d1276e3729538801b1ee42de86210f8204f42f6957b001a01344ed950e96cf537c58c49db8ffa10044a089db26ba203e4bf8c4b282900363fe85690b360d9caac83230f6a4154354800c901b29741a38a8e88031b6c1b1883084ff550c55140b79a8629da006c27f15aa26b44f8950115a62b645478a77154a192c42c8731101a0854505897b080202dc006427f9baa09fc58493d928022c5454c8ac3150226044c2898706821084289888f11a6246c40e862f09161434aae427f9baa09fc5598b0d27d653a45248a0d13922a745638a851d6a192c1a084211cf226044bf8987240a36dc40e906320260a845a6427f9baa1cc4ac38eb5130225fc4c18985130e223c6db88d31b6622944a3891b103a44a44078a7514fe1084289850d091609fc012862e901f0edc398837d14160dbc5b38d3f1aba02547778341038a02bc822880e96cf1cc454b89e513422d9c54655878e6226944f48a25154629cc5568b678c962d9aabdc7b90ffa1884abe957b2a1f1ef4a8755859806020c62c558381024bc2ac0c35d19cd55fea008a67150240c4557557d86ba2502abdc35d1dd9543ea878b12aaf31a345894921879a24826a1c3411a8555de104867eaaeb033444b557385b62a0aab8ca71152a019c52b553ba77654eaab7ce0326b955b615d825299c3043c670556981060ce2ab3c03f00820ce25b3c4210a2628bc37a86f716ce4f22310c7970f8218826ddcdbb0fcd2fe632586af17f15596a8a8d6caac723cc696556184164d82927c8f31102152c17382e5249d547654b93412a3a2992aa9c2e7101154ee9d187ec987714cc61d552f80d601a4395551d8a66363aa86c069041a2e5aa85c2df1f0d3e462fc85331a46471c4b9896d12ee23cc6238bdb12362dcc88c903f1972551c7c8884e859b0ee416683f2a9a31efc58d54a78a263fe43b4549ba83a2c7a2a2c4510a8951462088486a83b1b4c85653d18da64f429f3cd8d14a928fe16d8341147e41ca9e8c411215a2c7a6eec5110c5237745ab53c9922e25143b483e50bfe17f4a288ff887cb26044a289170c5e1fb41f28768a77f23cc42b888f10454b8e2d792d58dca42ea862c3411b6e311c92b9063064e4f9c2b6507385b654b282dcacd15a22b745478e1317cd40dea4d8ae29b374f245504613a83a422430987b9217e04f42f68d9b1eae3ad44c08c47206e0d644c7907306b2263c3c78acd15b238f455c50379eae04f42f68eb512fe312c4c08db7206e416c62b8aeca0b717b475a8981188e50ec3de8ac5163e1b64a864d9b827a17b47ab8eb51302311c6d9905b06b2263c6cd9073aad250ec8624d9b959a2b646cd8ab8a0b704f42f68eb5130236dc81b905b15da3904834c6f10db6467282dc7bd0a66281c54d5037aa6616b47c1c6db17d13d5e36991a0931f16a44c74c2386c618e636d92828c2742fc84487b9218a18e4834813d0bda184c75a8981188e50ec6118acb194f16a463e4c239d6a25fc62583830f7a)))) (q (q (q (ReplayFast.packedGroup 6 0xedca0f96b314fe25ec54256b595662ab44be8aaead6752ac9ed8981111e3754b5d489d913a2a528ddcdd5237555e6077833b2a7216345f487b106ba0cfcb5b87f32d561edc3dd953b9baa4e8ca9d95679c864f143f3553b9302261c6db881d23775af4926889d94e2295c8558a8a8fd71634b5a433bad6e1fccb55858d0db61b943d286cf0fd6163c44e810f1fce34148b184ff13e649548dd861f1bb20f4c120833a913b1aa4ab38cd523da458c07787b726a65acc9d1889d1b6e24b44c0953b0bda461c2219578aacf1634ab385830afe03bc2f687b72a7626046db96b2ad7b29f454a83bd1a855ace5418a9b2776350aab3c06d226e559a3f5d6b70fd6559e3ea91eca957299c5328a6b14b20edc4bd47eb8d9e5adc3d286e50db6458cb5987eb295633543ef93cea9571634b5b86e50f4a1b3c8b18115022e5af42bf87f31d3e0394ab3800f2955559e26b842d02ee1eecab3861f1c6a024475e56bd881233ec02180911c6a1eec1ea47eb8dca1b3c8b186db2d6604543f59187226e01ac2f080e71d3d1fae2c686db0dca1ee436791632d66045cb5b87a50d521fccb5585ed0c3e02443f587d50ac15aee1a68fe08fd7045402680e700d601a421d82d9003e1eec107824b04221edc58593a32d761fac53356bb993245723f5d40115fe2a0455787eb2d733f1c85451638b1a458ab5bc58d190e30dc3d795e90db61b3c1b1835d2d6b4694b599163a2c62e6ab59c58d2d5a5ac604781b32d5f33ec8c356ada30204642b0801d0bc210eab55c6e10fe230da8d2c563262602e400e8b9b2812160a86cd1a517863a0c05c811321b2187c7af8503047a410aaf6c5a72bd916c637a85b0877736cc6238db707755aa62cf95dead4f090c3d656a58cee1e8c3f04b9f8e32391a22ac44708962d3a1fbc3f708a909ee5cf87651bd209ec0fb56a3a3ca1c02b50c6cf0f59538e9718ac694a7110c52942478d9e5a220a3c35f01c6169c25687b10472091c19a94e3028d5a7e36795e2a9c7538caea4d579aae153ab4eca9126322a9a25dc4f90975233640988cd0a6640542b6884f0016115a252c45f0856129276cc06f18a63b62b4dcaed18c62beab4ccf670c552f5e3568d6317ae332ab4bc6dd2c215a56b48854cad271e6459256918a6a14cc56f568f92e623cc99d568d97d640fab45c1fd043e0942b44ced7044e2fca061c35105c2030ab43c6c30ced5a1621a89f2804b23d45f688d5122a122c0128630ad070d9c929403f8b02043401f43bb8d660eea227c21b10ea21e4402807f0a7a17dc227856c901f203c50b568185da5052b3fd26513bd59f6545891114e1487629d921ca3ab1fd48ea434b86961e72b25d64b15b559ee3dc8b1eacf30d1c5365677841a19e2601cc9d0102300ab3ac6c5233905ae0c7816b21ad59ce52c833114e559c60fc8304acdf0e0c5394ba5974a29cab36c6cf1af159ae56e8ad91cd22b4ab34c6bf0d3902de05b8a8eaccf4ee4b32541fa83e4dca01fc015007d59965688a7721522972b31c2e3156159869c48b271051596e1a2965aacaf20ac69b88092cae03ec8bd565f8f3a0d3c541565d84160d84187565b85b64afab2cc2272641429e01d8037214e27d2b2bc833100603ec8285655807600dc63689f4aca7071c52d56518442568ab27c42126e95936b038b212c132c3435d8ac6ac0f5824b038ac8ac972b242108b0e96a72b445a98afcac932aac1d98a94ac131adcb044831809620c2b23cb132c8b1ab45855643972e08240375641a8ca3fe4403837f07d958fe1bf8806ac7b1b04ad24c039806422ab1dc037109d58e636791b2a6230cfc9885637ac262b0cb1ac6bb161105ee552817b15b915be077856eabff1b44aff5633a25a2b62b18c44515861af458a562f95fe2b4455f943b15c10fd616583f4ac5b358c7168a64ac57012c12742d385a61b8c10e81fb049958a61ad804b05a9589e1a685d0ac4b012c93e4d4d8eb22aac6a68a58a513017c94456239622333c58c53df8b922ca454352d18dba4b427a0d3df1e822952b10c6c32b11587e58d961d8d6e2c2ab0dc4c50c513b8e22f840e8e672a8c556849f154d111635886b5158d0eee22680f91a8e1114771878f0f2614fc399869116fe0eec5a8561985ae081c12a5617893e2c2ab0ad6031511080e1018678ac271ab435a8ac0971f358c5c792a0852f0b5c12a82970f0d58461b09282ac1f2c1c55b90a91511583697b869cac174b643ce56098d7a2b02b03c6b9161d581659186b7162119c63388176a78f4f1c5555603a68a2adab00c225264157fe11286a0abfb2a54afb8a7cabf707141f755f9881a1a72afbc2db246f0e4491b55f5844e4bc2af9cdbf14e911d623a852eabe30b74558557f872255fa866c39116ae0b6c1a090ccabdf144c48a8630aadb560c525956cabdb035c2b151c98b4e49fc07183652392169c1b28b3702ee1ec2af5c5a318f9579e6ea897312f2223c40e95e7102957a62d391daa8eb0d8ca3a4c89864e322498355e787220bf2643c5a3190d2eee36c8bbaa3671d2c8d955e588de5692980c5932601578e113835d2bc32fcc76b55df8fe61eaaadfd5bf15cd577627c840d2b49576e367822706ba40843518b911dad576637886772711575e1b289b6ab570d8cad555d5a942074aae9cdb71a8557466898016ab9f380c3f255cd877a) (ReplayFast.packedGroup 6 0x377e5688f6715de165c29a96c08c4305743e087bf0c4243625bbc5f315f518862f98af482bb356465d86c72d2205743108ad115ba2b349028a5d038e18ac48a8c4b18ae21c656b87bf154918860ae8c231ab21b1c881969110e25aec3638c232d22440c6ac815d10e22ddc5f688f3122a25cc3158ddf298e48143104ddf8d8e5a440ae8dcd240a5b8a6e6c7bf15cd2dde3638c232d22440c6ac815d10e22ddc5718dcd0f824cecb4a842101822aec18895d706f6377cabc4dcd9c222a9a5bbc6c718465a448818d5902ba21c490285971b9a154c5bb80c125d225fa6e6cdcd0f823ab42108a651cfe2bc2756ca5b157a39fe0e390270c56030497489149b9b37342108a5b1cfe51aa6e6ca651cfe1b9a5bbc54b0a6a1fa41d88b771dae285a5bbc3b10f823b5cae94871960e2bb4902859714de58f40e3862b122e244c4798bdb0a963ad429a8ab70f822bea0aecc231ab232ec363815d2bae21c456e963d1b0623bc5f596c3217121c6611969119760574aeb8dcd023e15a43408b7712e625b44bb88f3188e2f6c48d90251ada330c43882b107622e7476b95b4973b41642b490b91b06429c75683bd11992dde3638c2319760574aeb8b9d275e40042218e1116ed36966d288fc96ef15a45568aa3154a4db45bb4b9d8d8e32ec3e5837b062203043df8ad71aee30ec477844317b62e726e6c569137227f451c8afd15a25adc5a98e111b062aac47788f30f822f6c45d8bc712e62bbc3f485c10f8e1f442618c7e82bb308c6ac8cbb2d223734785815d2d77384455590d9ad225afa0aecc232d22356465d8dcd0ad20574a4a96bb14ad057661196911ab2440c65d8dcd1e1615a42d990d90c56071c7088a5925f2089c61e815d079e54769538c9ca1b3244c5ed8cc320db0ec476b4f0b8ad229bc5838aa1038e18ac48b8c4700c63be60778cbe9b9b15a418c951d1b9a3c2c5374dcd9b9a0c64b7096d31cf62f9c4798a5d12fe360c299865b170937362b48a632d6e3be465c4cbb8d8e440cb488dcd0b1a5b6465d8a9514c62b841de80f9068e434465c898116021cfc3524cbbadb2440c2c68d592d2232ec7b3935f0bf22a44836834721221f045534cbbadb2440c2c68dcd1ab25a4465d90d92db75b6c53750d9ad22440c6e6858d2db232ec86c862b2dbe25fc6258c57038e2964b71c7bf29ed5b7e50b8cc32dbe1f04ae956df8ebe5b7a86cc91317b6285c86c8cc299772a44abc8cbb19715b8648b89810c562f9cb6fc1c714ad5b7654a8a631abe2aaab6dcf0b15415b6636395e29e174d7c7858cb8adaf2a9cb6ac5f92da73c2c5f356d197b61d7a785c9811b6e311c78556cf8f822bd2785cf0b13bd5b3600f8fc0ad970ef477a56c98f7e2a6ab63ca6f15422bec0e385f318d21d7ab62ca5d101a424455256c38886400458f56c195a22d4c2a556bf8f7e2c02b5dc1c70c56244c5ed96bb19722a42b5dc1c7023e18ac4898bdb122a312c48b88f32a3a363c4f289a114422a3c5508bc71ee61f4463f8cc2ad6f2b842998ad09d1f2b8c5668abb1d1e531ab59c5f919862ed485c56918d8e1fdc6bc54f9930236dca7c526fa4de2a82772cee52d222b32b56c72f2acd4f161db93c4ad5736dc4c0956686573d8c97f832aad3b27ec56f563d9596108458855d3877a2a4a772d6911dc955e652f8d8d15c155deb4e8aecaa7759a43a2963ca473186491c5099838e490a7b0c6e117d13cfe53a85d1154525ee8b18cfb011e46020e9c2db12f5068ea8b87e4830306040d181d297bf32e41de8849aba62602095c80f0bda2e6c077812b28290a8e54a85f3152504ae4b9901712f1039e5838a6f15422a2455b87db215502e62c680b90ac2158c26a843b003a10247b08119036615fa05cc58d025617b48c38b9b01724c4c073840900d610ea095c58d0f620cfc19d8bdf0256222c5ed82a3160e29bc5508a89038e0ef479f83ee854704ac44789731a4654ea095c33b0b1a1ec419f8c3701822f7ca9d87fd0eae01342b4812b07222c1c5378aa1038e0b6c1de830107e607c4165824f042247dc6db89811e7d04aeaa582ff060a0b6cad882e103ea27945468a57152a071c7a582a307820efc44188491066040c2849099025554ee52a8a7d14e249360e38c6919712f7e06088af17b62f7c8f4c7e921b31efc9dd4f3f872232e45504bdf9baa2f7c45987db111e29c47f08a8a97bf285c4c0888f1e7e38dc5ef4f3f9baa20541c882fe86775adc3ea833a8fd717cc6df47db915e2f6c4598db7142e3fc4926433b8fb60ceca9c96b70b1a1ec41ae87f30fd64364026833f17d25aac8f68e9f0f723cfca55840908da10ec035806d01ce47a42f6861f011a0b6412782110f761edc6ea93791302261c6db881d23ee2272a55c5830afe06ccb564f3f846a2e3479f843a971b01ac03680e70036083a3edc33b2d6e16345c68437085e1f6c74f94ab041207fc03780db19e152ae3e986788fb733543ed8f308fd7163419d87b106ba54e4b5b87eb171a10d48b187d51d3e46eeb589180a02f36dc40e91ba971b0cecb5b91ed19aa1f6cabb497b86fa405c69f47eb867654e42c68be90f620d743f596b7067e1fccb559579171a2e6c22185ed0f6e4d4c3dd953b142e52ac4bd93a3130226144c381211b66246c40e96b5283e18ac3468b030d562bf24bdd3db1302261c6d9881d2d6a)) (q (ReplayFast.packedGroup 6 0xf404087e50d521aac4c0852f29ae3a344798c470b5e28dc09c894d1b0e46aa020c6cd00810206233896b0bf21ea44a886250d021f944c08e8d027236cc040413988ce25ac3c0801700320054021803d0f1e14cc29d8969121e168c29786d9127604e40b192548103119c4b585450bf21ea400b8015003224244568c9d01021f94412898111e6311c2b889590d1e2e2c60c8960946f32740408baf211618943c0801700320054021803d0db224e4297894d0b4625a409e91a9146d25664a8862508ce25ac3c0801700320054021803d193a020432594d70db214bc2d785a3129a25a46c38d2d12c22ebc84547a988ce25ac00b801500321e0401087a91c7a07a23d4c015003211dcad084678f521b3c00c84670b26005c00a8cf10f02165c010895712a2144c09e8a37137e38023d4c017003200543d48781007a560a3d4c4670b26255c00b801500321e04010859712a2144c2cd894d19e225a43d487a7038e5aec09e8a371af218c4845891711e646a2233c01708cd1e064ac89510dbe005c00c8015008600f40408ce9175225ac6fa894d0b5e3c14527878109512ea64ac8951002e006400a8043007a468c64e80811752165c09e861f0b0937d600b8019002a33a44b48043007a25644a891a312ae563c8d58d1981f237d481f4ce9802e006400a8043007a25644a891a312ae1b7cac791ab0b4633c4254896b0a0e0ef42fc92e319d225324acc015002e006468c8cf112d644ec4a6958f2356006400b80152a7625643dc8a370a76180c9f1923aaa771b8468c958f23565b544ab87f70b3e1ed41b1908b29b70b6cb3f513b9a323d5e2d386e1217534663708017003200544b48f5712761084ac791ab0086020489d87f10fee2ffc4ab91c5121e04f43e086a119762474a6d8d18a38b14d48e2513ba2763abc845513baa7628dc00c8017002a3d5c49d896908425aec0f4864b2b1e46ac29a82db22755aee00b8019002a010c04086a2aa77005c00c801500860204351813ca38b152cb6888ee9eaf11dc8e28f572115471600b8019002a58fc00b8019002a25a4021953b027a28dc29a958f23561b4c1c88b9512a607c4a0e809508224712b51c7f724d533c62c68cf0a34716a436f91a29807006400b80150f3a2cd41a78c0312c1394630187311ca158fe4ac95d58f6e254a9c7d38f0f5d039e07395b5027a1f0490c9512ab6b5b1c58340e781ce08ae1b18f61045555762268f0f12f9039e073953d86ce476c9c7c7b10dc21ff2073caa115120d04583938f01ce53363df8b1ea90f158c26a8e9ea8d7167c97d40e795422a2416d80e6a897169c96a538f8c4a4beeb6d8aec991b164464652e98b4241724b8c971056a092a947cc0101ca2152945d63d21d22bea8f1c57d036656928ccd5cb2b4a06cc2c1519794ea189452d827f0f822af4881c5350be6304286cc41b1bb3478c3f24cdb86ca37647eb81a72ba922d656783f194562bea1bfc3b70d72336c90b91271ff220cc69b837f0dee22d41f850918f7e2bd2836cd01208e043497d50598f260d4417f4fe9a53e11ac11386c52b4659647fe80411da63fa4aae4e39954e0cac6db89811985211693e808f1ebe060e31f864703060742408c50109511c0669b919905b60b940fb42f386ba33d2005cc4b17da14d43e587c70a960a140ba84c91a6e204402e8845118a24dc380800b01a20bccb5189068017002c0568e388e032fb429a854b0992108438044e7801602aca25915709ce12ba801ce9f0ac610dc2f34fd19fa2261271ec7310d663c2c2fc878f1c793dae301853b1c7919c633894369e174a3c42d4ead89aa179a72fd1971cbd1d3e11a874e9d53167c8994e8f94ae29c454791af019a414c81387c1152539fe56b8c3715cd379603485e69bbf53dc3154d5990ae533265dc36302b918862f98e108bfb25b45ed8a1682bb5a4461186c72206356465d815d0c42377c2fe8f6716ee48142f98a611d522aa22fec7bd1ab217f458f4381870258fa2fecc231ab232ec36386211cfe1ef49d7896d17b625cc4799691220605746ef92050b2e013474785fd14b22a8c55681c71cde03046f2956720da1f9a6f2c7e31bca1f2c4bc881d07e20fbc16583471a2e2a2a2fecd590c421b1c6119691220632ec0ae8ddf0bfa17fc73f92050b2e013474785bd18ae0edc1c1897312da25dc4798bdb1146246ca428ea913ba299452d84210a96154c72187930a720dc4801836e9d53308c6ac8cbb0d8e315c4bc881d12ee246c4b68bdb12e623cc7468383076e1884b48910302ba377c9028597009a3a3c0e38cdd0c620fc428382cb1a2e2a5c5468255084207c42a58e430f1e1cbc945866c9d1f2b7455296c514ba315c1db8383038e25e440e83f1044e3aa273fc6c718465a448818d59197605743108ddf271e18846ac969102ba4d7c3638c23220632ec6ef82ed1cfe047caeb93410bfe17f42fc9487146227d4a638aa71d1e10844b9896d076e0e0c3c9853911e62f6c4518e4306e20dbc2a9816d05563daa73fcd592d2205743638c23220632ec3108ddf0bf25a448818cbb1ab205749af86c7184618846ef8aa714be42441a395e31521377e5838ad129822aac4b9896d070623cc6db8bdb1146377c2de8e7f15c2360c5a995d72d125b7273fc8f3076e2b4451c89fd0b2e5b043c787931c8631ec1b782ab2a79) (ReplayFast.packedGroup 6 0xc0423e830505c20e3c5b252b98fe63e928f8c6d106ba1eb43d8916f8b521ff2828c64b0c9e086a0f4c8b312e6143c20b81e88e030d1c379898112fe3a346db8c4718962dfc828841722021f443c882e505ce2d94380866ca05b29ac54e8ae901f228da456c08f11593d1e53d8a7114f2180c73d49fb93f6286c5494419900a106440347498e923d1a309c61319713f361c892b89ee303840c48560976f11b4ae59186917b3f344d548598f823d9a1b9c15d2bae1b9465f92f9044e45340d8820707aa3c4416395ab0d4102d6325841b084600ac6d98535198e1cc44be888128b21f940f0897f1206455c2e080b509ca3dc213dc6ab23e21bdc13d42398d9e1b8436d82390f6e2c2c9a9859f027a16b435487bb10b24d4c56b837315262a649d1895086e70dcc57b8af3274245ba1b9d3530ad23b949d1895115620dcc53348598ad23b9455e88bd151908e6367859f027a16b436d8363063240b48a68239176e2164560502d8d9e15a436d859f063204f477286e10d520d8c62c8339076208e418980c10f6e4e8cb7187ef130223cc6238db329aa533c8168858adc7180c9d18acf15ee5b8c55e4bb78ad21b3c09e8ee50dc21b6c8be8baf076203bc3db8bb70c064e8c5678af72dc72bcc8b78af0976f15c49d18bb690b31b3c37087bb158e2b0c55e8a8d0c061cc4a068859008608440778bae917b296c3dd8aa30c0622f26f3c8f31d4d366e92985350d721d5c32a87f3206e29bc58c87310c96366c4c084210caa5b646f38e769b371f943f385ed077a3f946cd4de79d1a23cc335855103e2030423f4cf3922e24544798c4b204e379c3e548b58f8233cc2f98a7b15ee1eec1b187fd1dce250455e88b5224933ce3e096e30f760d8c3fe8ee723ba2504b508cf32dcf2b1c5658ac108f22b0a679d6e72da632f45359547038e33cab73caf72dcb22d457856e3950a5b7c4898bdb197229c43f287e920965b861d895a8adbf36fc53a93e7a5c64f9ab6dcee700995b6674688f3110251e6a3c8ba0ada72c5456184eb1611551e5638ea71619432e3988b6291c3551c314815109ba2382519c2db0ebe47148658bdf130225fc7c7841b01f6311c2108a32a5034a043af56c78a6a3042b62c0cd038e33cc2a94b7b94fa2dec57056c394f62bbc6088a60ad772ae45678ad1159a3b949008e171a4d58fe1de8bdb16be1f9c831872f0e6208448108afeac6729d4a1d8a78ac1317cc6fe549f8b3e4bb42b0905d01b7036c04342a985b6527a13ad12718f60dc41b7819b04ea0aa45a6560788f24d5466555d58fee1efca1841a383462c62ae8cad1159e58cc6d855a5a5521f1aad0c73b078a1f9a89fd13f0f8d563e3de90350ddd3f8e3288fe2a5a34bc4046956c83f710d496840eb83f603ac9e9558388be54ee21484a0a69f4d3c59254d788d652862bf861728652cee21d8b3b010d0986036826124520de2a19c58323c615fa976d17f25d950ae30c8581034a190293bc6790cee083421b806ea47703942ef8560a357572cad251a38d8a4a0a5e5c5f3179544ee2f98ad0a24b2bf42f98af0a19f1d24845c74b00293a7634f95a30ea116ee2c3858108ca16ea345c1b51d39022629d868a810f021c044408b8f32581cb0440898116022400a507594da2be454f8ab515d63f2e3018f998a764f8a76dc7c70c062f2a750c95d12b6312c5ed87c725462bb2735ceb1219e4aaa717c59b0f69389e2d68bac8e8f1d1c3a280149c033d442c34df58c062bea030c061130126be6f18ea11f3226bc7d64de39d422a3c52b8a8b11ee0df455087b72865368e57b8ae9150a29ac5818b230bde33c60e38de299d32b4c35b8ad899b70d5c7eb4c9d842236ea084ccb10afe1604084810d2ba24c2262fcc2d212501062d5804b008130662388cfb180700749894bffa24a464a5d4d4a103a12e4638c8bcc9717038c527c5a1223528de67e8bb501251a2e3018c5f19f907561718b5f065a1a2c10a8fed107506a60258fe5021e368c0d481d4937f59647f48227253e2e440d8833892d71aec3cc496986ba1b6cb444961806e00e470289e492b31f9415887e8855321ec402814f0551255e2898eda92a73e54ac249518a6a39aa4a6cb63152124ee1ae8a9a923b164caef490f95c641d4556490989ae1572456c09107ad20de2108a5a8f530d641884781959e2b6454788370e62010a2e7ca6715ca2b5454c8d1915fd14be5338b1515fe35cc56144eb9b7e119e6778ea6850f0bcc2004241a40a336c12089d683d344044034139ac36152a01ecce50e7213ac349401985260b6200bc53b0c061704717856c802b57545ff803d12ba312c00c8017002a04e462b891c82731efc4a940eb850e093a040c3771daa09dc12d402da67a033401640418a52389a01ec0211806173a010c017002a0064b1f87c50042422c3c08019002e005401e83632b061b6c367942a8043119c4b5804112ae006400b8015007a327401087f317fe563c8d582db2afe59fc060894d06ce16b40a14021ab1e46ac176804112ae005c00a80190f02008401e8c9d137e02044a683672bd216b40754081877a119c4b58019002e005407c8b83113e36dc45f898101262d6c93b890e8087024c3018fca80831ea44a88017002a00643c08021008207a439884670c4a005400b80190f021ea44a8804103d225ac2fc80210086))) (q (q (ReplayFast.packedGroup 6 0xb265418dd5163e0b245668a5d2cfe2a3a164ca6915364af4573417b8f7203a4089813d0f8205ec154c5a9175905eea839512822703a409e87c10f72044c8f8938914d22c7c56b8dd5150603341a692368227044c3dc938901d204f43e08b1f15062c2c56b8a69019a0aa4210817a85530d3479f417b819a05ecb138aa682f7316c4778b5f2d3e4e74a9f411382f61ee49c480e9027a1b3c3e082a90b2618445aa8ca12b864c040898dd5278a0f4400a82250582571416492530e5e0cfc25a8b1115ba2c8c5508acb2c7a40cc35c8e1c896b4f1468842a98f721f04a23417b8f722c7c07487b927121c9c09e86cf02f612d415484bb003e18d431e90210f821a7422f822526ae09bc282804d15061dfc12a82cb278a2d5caad8d0b24b11dfe5418dd503e21d465ab83912ab6383a282c7c10f7208d411d83a9278a0a6c28285cb029255dc829931b150518f609e817b055218d43e080e90f724e2439793c52ace26044bf8db7189618ec9c68b572cdd18d609e86cf2bb63314047808d0ea10aa600f86cf261253ecad686a3044e0aa225dc7b9027a4e2436788ff27121a74397877e82f704f43dc938901d21b3c3e080872ca208845c9869f0ea20aecadb808d097618d4232811b1da64edc6ea817b2a260e0c5d246358f7204f4367965104421a7c3a882bb01d21f040268253049e578c19f81f12ccd12ee09e808704421b3c25d859317663284026811906ba094a25dc13d0d9e021c110869f0e5e1f0408d8ed3278a1f9c4c0897f1b6e312c31d92ab20a62a9a074d7170f7204f465d86cf1af21ff41b1813d24321b3c6bc8cbb0f821ee431a85a90c7a013499c8087096a03a42e544b5896a12eab8bc363027a48643678d7919761f043dc801d2e2e18d42d4863d0b2603a42e584f908de56bab8bc7b9027a5c5665d94358d9e4df29dbd3b7286a3342afcc5a90099577654e8bdf15092ce61ae925289fb0d8c59c44bb89fa57e425d54fb88d61a7227ec4fd0ea253ec04695dcae27061414a830b074d5c4607c8bdea25f44bc1f24e1786ce5a826c3c62f1c2e361a908c7f116064ae454e50d7877a25b44bc8bdb103a32e463d87e707e64844304873721ad4cae36d932aae1b03349545085878642120d3c1a724e13b7e37d83931dbd5c0637087aaadb729bc6958adca9fb29bc5508a89160e2b74a7e8ab6ad4b0e44691897311e6223c04a94eeaccf2c7caf3d5e7275d5086a108984a2071edc19d8ad706761b6c48e953904fe04f4611910299df299c58a8ad515fe5c045618cef1bdd4dc606094f49ffb3ff40434cef99de11ea9b2c6db2a7210041b196daa2072c045348af522062a0a6f7ca671a562a02449c221176509fe3dd827e855351343a8808f1ce109fe36d9539123a0cec3f882a90d463eecad6929f04225bd402687b723c251346ea8893172a07c43dc93c52e1a4dc45f68ca927d609fc4068dee912739c404795ae85531b6c48e87b716021fc419d86db123a54e4232846b172a07c410582a908da226c02692d1067e0d746f787b71126599c52b8a5526ca2962b33cdd51b822a0a449c4651126246c3f8966715662a8c23d8a58accf1cbc65488b111162f6c5ad889c9bdf29dc552837d2cce32b474b42a988ca0cec36d846b172a082c0f8932d010e54e448e87f10422089c112823525ee5a8467a81130f721eec3eb87d50fa64f146ea93712d4a5c3421c8bed1952229403593eb01da5c3c05f827f02924d1453b427fae1e09fc2898def14c229ec1548a92ae1f2aa45528a59235229cab86c89911622274a4e91f6ae171edc5584e09889a382469347f18dc21fc289dd13b159d5c06579853515a95ae655e8535157153e6578853515a552ae52e853514c147462bf8583295606cc8c08562935f2a4429d8a928fe31fc43dc87bb0f6e1eb43d5833f135e16342cf85a724d63abc54d93c52df63754a7c4de3a78a2a9c5708a5f14f22a44b5c8cb8935f47443f88eaf0fe21eac4d785930f6e1eec3dc8de2adef14d456b4de3a4d6378a71dca7b0a6a29da6f1ca831baa2ac41be970111162f6cb7d49afae161ee477287f10f6e1eec9358dd52dee26bc5738ee515ea180c71d8de2935f1eec3dc8a5d14be298430189aeae171fc47575709811e02343aa5707876e2aa2b82ccfd14f15c0e05f8086ae032a0c5348d1f15ad5bfe545967315495bf62f98b00adf72a6c580875f15e95be6572860315e545668ac8af086570cac44e56f794aa29ec5398a7914e2180c9f156f58b2e1b3423290b10a0650ca7d0cfa11a055bce41d891f11de2e8417c854eade3194c48381e10d2120de41b8a5ca01b45f48068baeaddf180c75a4ebd9d7a0f54320808f0a59513e2ee944e9fa33f4475a4def9bde35bab76c5f914f154263f99508862f110c18b5677809a47826cfc5ef1b3d47861b1820b2cea095414991e0a10f1ec43d685930ff9037e06f9086a3c3082c8f05421923650823eec5f319790c5e3978fba85b31b6c6bc42c588864814574836526aa30d47dd86a30e4a0b1416c9675041609543ee831681b3036404347258e4a59dab75c3650b5a30d2b74c0ef00855b8e2d4859315723dac566431782760c5aa5ed4bd0fcd3ee63838fb8ab571b3ca9c5165a2ca1572a6ac2270d965782a67c59f1755408e35790228e87168c81c47418e821d0c00a53a19366) (ReplayFast.packedGroup 6 0x32762d387b098071ef457b4ba58f7e4d9a5c9d26520c51e8e3df93a2896b4e1457b42c5896a385c3fe95ab096a4d6416288ef17b61eec75a8ab2896b0b144798e170b5a1fcc591921912e6348c54242c5974a2a141b284b5174a385c5818c030f462e4c58687fd02262b6454295d71c2e56ac57487bb15660edc16296b298072e94542836524a52e9670b95ab15d22e4c58686c102262e9457b8c030b5a577c72e8b232852496a601cae915b22c3436087fd1b0610443e98676974b385c1b38cf50b5a49025c9cb9302262b625c9cb930842538a5c9d5ab1b062ba25b4cad915ee2c8c5248a0d13922fb40059694969348f41c88f34936f11aca19498d8d9a119466088ff8d461cbc64e48f186be166c7f28b4511fe27bc47848ff8b362d142368fe5036a4e5a478d3090afa3b4a44ec1b52b7120561af89b68eff1b340bd47758b3655c4393c7bd048519be19d82468c7b04f433885048c2b038c8e545c78d022c2c09e86150b1a168c2e38ae68c2b1ee430a836706c60d740738a83067e53dc9dd9307116218d66258c288c2b1c2412145c7958a1abc088450581d2167c0098242897707143174111817e2b143dc8b0b163e090c370935301d21ce439d81111506171c8af8a68822302fc562844d0e761ce43dc8b0b163e090c370935301d20d8c8e4804d14d212ecb6a87d115360b542828691042240345d7917d02223a12282c5f9125a36cc4c18e810a09171e22685f909763cac8c5850513023a346238d610aea03dcab44505938a291450485f91986141487e83c1106514167468c471ac215d40ce9568897717e44b9896d188e36cc5ed85751eb21a4466180ef153624ec1089480891b2c045898ac51e162b9a234c58d1ec1090e05f80e90f721c9c12186a90dca05dc3dc9437271259ec3e38975128e4e249d1876284871ee40749389017e090c19f836306ba39dcac282db08d23aa40609237163d11a63dc80bf01d2091c24642438f7203a405f846920aa091c81b87b10b46090cb7389811b6612ec5868e3d161112ee9d1849f162512363dc903720aa4e2458f85f9285911a6074859f0f610cae1de83911de9091e3fe8c36848717e4a1840bf81d21ee436780bf0b3e056465d937c82c32d24337415981d2044c05f85a3009a167c2c686cf0f720564b66824702c21e9c19582430656013412782d72776175411e869f1f821a8c39784090fce15944c080c11ab1090e1219595041e01b4999432ba5f61a7c397938905934eec68841618d9e5a840b087fc848f1b3c1ae82c882b302fc07481130422089c2cf858d1536056411e8a9b0f7223c46db840a847b527452b834d14e1058612982512d9a0b5c107415994aa29e4b6a8a7c817f091c39780e90d9e1eac929835d067e486408987b906561ff43a280bf08d2056435185051f81056610887c1278a37546dd8a9a817f091c36787ab0f72494c19587fd0eea02fc11e869b095102fe36780e9048e1eac3dc925306561ff43ba95832dea1ddc3a3835d0226039c397833f24321a8c25d87c102b2021c31e8161091a156ca0a80bf12e625e4077901682b3006c9898d490862124407585d502b201ba25dc6cf01d2091c3d587b924a61ff43bb835d0226039c397833f2432171c246c55d0ac2124406087c1049e07c42e98dd51302261c447881d06022052195c24701d21b3c3d5925306ba0cfc90c81131d5250dc2e687f70182428c6a485cb0f8217b4ae5944d0c2a18448d58dd5044a0aec9bf8491049e07c49bc8981111e5372123c0e924a60d7419f87b924321b3c3d58113048e12ec31a801502f61a7c34e8211044208ec22f808702c20cac2e6861522c90cae3d587b901ce1ff431e848d0f0e1bc43e093c506564f1c9558e392cf90cae9e2897312f236dc40e832a8c7b021c0b0855d0ac627cc9f081d70f82171c1e881b68c6b118c350823d0952147428f87fc848f03a423484bb048d11a6929835d2432044c36780b90c221734857424781d21b3c3d5925306ba1ee490c8113048e039c3fe833f0d3e1a7411d8469011e11bc282d37f180511a600a84691d921f043788b691baa158c06092371505091e75494370b9a428c87585cb26ae572c30a95e48227169cb4140e9827a03a41b389b7027a1b3c12384bb198a044a25dc2252041044e09e86cf01d20d9c3e08505002a186c0898cbb0f724f141238cb10976568a30dc367096914160748367027a12d409e80e90a0a091c1b386cf0f821ee40898cbb278a1a7c25dc69d0422110c82d93bd130225fc6db8c4b2b765acca63424781d204f43e087b90e5e091c25d45058b3604344c644bb8c36559a123c367048d12d62d6925282271ee43fe8e2f022505eeb7a8cc082272c7c5858b1b2b7e2b5a074c113027a05ec25d80e92162410c30e874681d31f0409e80e902f65a7c9e281130d9e1ee40268505059612d419f8c132a264ebc4bc881d24b22052282c04d09761f04074813d02f65a7c08986cf0f72094c127833f03e2304caf3951289771f0409e80e902f65a7c9e28dd502261b3c3dc84ba896b1f0409e80e902f65a7c9e28dd502261b3c3dc84b504a212ee1088c132a264ebc4b989791b6e207444e903d102912d6089813d046640843bb8fa8859345e425a8d1682f703a409e86cf0f821ee40bd804d05920d7411391791a2e5b3425ac28f041d)) (q (ReplayFast.packedGroup 6 0x152c18c8977123625b445d8c470caa18a4b0d8dbf0a1603fc49c8abb14ea2b0c55e856d20e23de426f8e610b86553447040ff92e623cc2a589771236586c315854d12da22ec62396c32af244fc2e18d0320e23de487b84af032e03fc42888e296f307546d149a992e6311c7728bb9135207545bc4bb9ac5e2a5441c8b7a935325dc48d89730caa36fc4d4883917725b7a4d4cc4711e62a3455d8ec914ea26a456189ed1bba0b6c6d48b731ef2194c7c34d6999921b6c61187bd0e1e1c1c37895391c7a391476982f30b2e1f1c4b9897512ee23cc4a3891b1ad139165448afb15ba2c1c53791a911de2f6c0d1cb7703452ee636d87c712e623cc5dc94ab2d4a07c4722867a9da71bc4383870f0f7a308c6648e3d0db654e47694d69aba235246b49027019a412cb048a7c9ad32bdc5798aef157a1cc46b44ed38f8e25dc48d87fd047a3c3c64f95d11da6465c23d8d489c7b1b6c2c982f30e1e1c1ca9c8c230f7e4f1471e8ab7282e2a24550952714dd38f6611859305e61b6ca9c87bf1baa33243878707210e0cfc3788e3d278a504c77a87c90bda25cc6258581111e36dc81980ef2dfe02dc8d78a569edf2a245508add2b9a532416d90c89c7b3cd47b74dc7a9922b72664c6db18461c443838e39199254e42c691a505e6458c33785df236e25ec8c08619230d33266a08e3918461ef4388870f0e0e1bc46e385df0b3e158417980c10f7e08f46858dd5246e38f4664853b14f1371e71c87bd0e1e1c1c3788d0b20362c5457b8ac715d2371c4d3501b9ece406c3e3896d12ee2f6c48d86290a26207c561501b95de2bfc55f8f6b15c1405e3599106999327ec53c8a9115d20ef466449fba02e180c4fd8a7aa02f4d744c08c4706e940363f28eb526f53fce0ea8a6a9a93296c5318d491fe53f167728afb154218ec537922715d93dbe8258d109e7f1efc9e24cc996ae286c1c8896d01de3bd45ed85ed0fce2e6c6644f35877a29c2787cb2303aa2a145358a9d27b22b62769ca7d14c60334afe4ec99d922c645408ad52d1e2d5a764d6bb1d0a4cec47788f317d625cc5ab96329d0b2c6457d8b0715da367c5654e7b960e071c5374e61a27e349e6938abc9c7b29ec2e88aa89c731b643a1437586ea4fc42b88d2701f2296a717c5df293d383e1d992f49bf308140f74d6195ba2a9452e92f515a11e9e32087a70c89356658c8a992df239ea6a4ca630be62982685cb2315da2c6457d8f6b1595332639896f8994340b457b4c039be62c62144cb232a2e0a225fec7fd20352e96ad192d085130a243f34b6f9c5a299a4f7c9ef1c6a021a5b4cb0726be2c64a8b8aed15963f14787956a96772a8c5558e3d154d213e4d68bfd18cd1c560ff93d68c0b14cc5b7879c8c0314cc5e344b58a660eba162c5911991075608f82c5162a4b8c56384b5027a2bdc0ea859b0b5a2ba4581844d133623f47df8b6883ab3efc0ea43218f22113429a88fd125250ec300857310b61a4430280b106420abc42741d596462c6c0ea8e110f7e2aca0eac2c525c62b1c25a8ad9027a2bdc5918ba50e2a2a7458d8b1503162ba45248a0d139217b430386090b0203bc3df8ab32836075439d883483ab315ca0d81d512d91c561628b1525c62b1c25a8ad9027a2bdc5d2818b15d22cec5428b23195e1ff438a82c5162a4b8c56384b515b204f457b818b15d2336c7088ab3079e4e5c30b8fe48317180c0c58cfc974b2cec54284b515b20b1409e8af70a6a4b8c5638b1507620edca148c59156632bc077810f0ffa2ba422686030aee2ed4aea4b3b858a12d409e8af715b22c8c29a92e3162a348c4b98db7188e28fc54e835f16760ec419b8fd701de2ba4301936296772c8c25a8ad9058a04f457b8535162a348c4b98db7147e2a744b68bdb24b61fa457487158bda3f9225ac2c5162a169c27e8a851676300c57b8ba5096a05dc9b58b0d0486192c0b187151d1a48f459144b58b4e12d454e84fd150a300c57b8ca11a161ff4a564d0b98064442650d133018255fc3dc8b22980713f454284b5153a2cec1628b150b4e4b8c6508d0b1606300c574853b0c064d744c08db72a1228fc5914d0b994212d454e92e3158e0b1458a8d0b135654e45744d0b988e26043af4ca1967613f425a85a725c60b1454e83bd150a0b6c58a8c0315d214ec67e897f0db63dbc5864c03953a0ef4542834105b6458c81980ef1896577469185ed0be62c8c2bf8b0319f613cc3f99170974b03842ec8560967713f454285a71a822c341628b150c96158c06084b5153a0b6c5d28b23067649545748b3b15ed2e9627e8a85096a55fc54e4b3ba852393227ec5a701c6158c9718b3b01c60d942d384ad236a13f41038087085a3dc40374b3b8b4e006c00e95ed28de49fc10584d5167512d625a85a706be1ec47d38c0325722c6c36d8ba498073efc3fe44b58b4e0d7c3d886db096920660718d7c896b0b14971881915d2169c1af87b10d523e9c18c8ac7162a2c3425a864b0fe648449ac9111162a14ec6308e611c1112d658682c525c620645748411158e2c5425a9389274637e225ad2e3058a169c1af87b116462c3440c8ae90f7e12d240cc10f22c512d640c8603096920665638b15089a1abc55983b7180614ec67e8981188e36cc2bb88192c0d2e9616295911646169c58a943715ee328457486031c222e92650d30f1fc9) (ReplayFast.packedGroup 6 0x7cc45491849baf2a8c52c86bb08424fb26d4c46d0afd368e27782a5106534065588c898f6e2ada46dc9d7221e088c7a845178b2e31f203ec547197604f403e8aa889bb14d42a5841100fa2a8c2108aad283a2ac203ec6250a6a1fc455b847715561d5c4d28a2519762abc03e88ef17da23cc45d891512e63a042e086290f961f1c26184dd050a445203ec7f10a6a2aac2a586df08ee1d5c03e88db12da25dc45d891b0b8218a4b0d83f909ba1094784851691b72ab455b8535256501f63f88ab70a6a2aac2a590270a8e11dc3ab89a5144a3dcc20d88e9082e1f4469b885f11b601f4481891512fe45b48d6407d8a6a170c2e084e702a201f425748e9954a14d43ab897312da25dc4798c471176246c813854b082210842118aa318f2170c2e080ab02da322455595450c52054426e851711d22192644cea51bae394c5534c798be62aac7528603154d31160658dac98431e744ae8c4b28ae12d25b5d45b2a9e2daa5aec6f7071a07d48ca8b5c96f30f047674b618e6e0efc3f34b29869e2cf46268b58936f17fc0c9862a837b17fc0de400b97da002c813491186b606a62cc81a891531e3c3c98ffa8eb74104334866703e6106234aca970d6e2a722fbcb61294910363889276840703846298677086e10bc101806e865b2444093c8a9275102163548c79010a2b6c2068b0f2c9a2c9c0938aeb065a2a7c66296890e5e0d6c1aa8a6d150e390c1be82dd18890cb617183c32286393467e865712fe2c7462587b70f8e2c92093c46519824c2c5d985550e5e2a7c1088b0505c60f0c5ad8dbb130226146db891b065a03bc680858714da17b4093862a8aab11942c894a0881b31e41b58b21081a2c5c3988b1d0f6e4d3a206c6a918f20dac20686a30d3a4a7c108872f153e2d6c17183c312fe36ec625833f25062ca2206c08515b61aa463c836b16422c743db87bd23661bb45928af9081a2a7c1e185f725062a1c2aa8387210a25cc4b68b05111e2f6c1988cfd141e29b457585ed0b2a308497b45f786d61aa42068a9f0f6e2c943de8af91422293419f85f714da58445438555269e42143ad90d68bef0dac20687bd15f21edc5928adb023e41d4511846508d64c9c543440d8f6e2c943de8adb2d120d6c1aa941314da2a1c06685f6810b1aa45908c89159259343598b17136e368c662808516f25a242808fc106b64dfc20686950dd23a74adb8fc30679368e63c8a9f0786368c2218da88407080c06b4da995d62c743de808915f1368e63c83c305c60dac351869d04221cbc6dd8b5b067e25fc9418c4b16532c743db8555164926de5908c891592593463c8b1d0d521edc3de8b2515f226dc2c48b050be6144c6df90c312262a1c5ed9283141e51da4dbc6a90d662c5c37687bd15f21edc59291b3136e160c2c0846b25ee18640d781b5160a5c0c5948087153e421454349b7936e4bf4b0649b7811e26dc74946ed83fe088433c86ed03dd32263548b1d19122bac2c59039164e2f0c7418cc103664bf2644cb1d0f7a2be43db8b250d5231e41b58b210ad2322481c84350b4a19ec83a8d59162e432c4bf8c4b041615526acccd90dd259620aac1552e05322658e87bd15f2180c3db8b2518f22c8458786f31c8131e655a87bf16392ee62d0856120ba035a5bccb170d52021435144f38a5a13cc30b857e968f110c7744b298d663fa458b49fb960e144c5914385870a31e213dc05b04f522d631288b48fb70c643ed475185da1d421b9d2df06e50eee1a383ba9353507c557494d85b63222470c4791cf90dd62b4837481171e5c04541d38682074a428d48927d51e0600f932a8bf70d347e64165a6222ca206ec5dd23a9021e06e808682b7056c043415582aa021a0afc15f010d045608a808681af035c04340d581aa021a05dc0bb010d029e0538086803b00740b2401b8036059208cc01b0231046e00d811a8bef2be456d8b2525521f2a2fac347019a57da2f8c1b90c81142ea8b95cd0fcd131629a841d1c910c8629a84c51c9103fe0258b46814b1ef438881690e1e1c1c3788c23199235a405280ff15122c6457d8add15da545c3018b631302311ca1d8acb0b520bccae68aa117be3f1407781cf1df903fe36d80ff03aa39747a38d590e622d5c4b68bdb032f1f9c1de894d2ba503fe07f85a905e63c3c7a38d590e622d5c4b9896d11e62f6c3f383bd1d1e2a4207fc6db01fe0bcc0cb8ad915aa5b8c5674197832e0c847f98a5b14ce3dac5304321832e3b941908a7b07222d5c1a6952b12e50c8630195a5256a033482587e481ff03fc19044df97321f9a190cad50f022b3207fc0ff032f2b7c52f95a5019a29e207fcee513f502965bc80a515ba2b545678ad1159a1f1c2f789772d76246c41c8d8d14b902965bc8ee50db603fc0cb87c712e625d44bb8c4b11e6223c4a3891b09be047c41c854d0a96009c208867b03e217c42858aef13fa29f451c8aff157e02941c88f9b0d660c82285d4850bf617bc2fb8af313f2142c55e45f195be2b9451889f515c22aec2fa85f10a171acc72d8ff91acd137e772854d17125bb46958a5f2dda34ac2f78a60832f2bec58385ef15d903fe5bc80ff0f8e2a247428b0715da20e4a9a40ff96f23b944b988f301fe2a2474288392db503fe4b98c4711e62de477289a90a9a03fc53e962f019a20e453140ff9dca25cc479854d004e)))))) (q (q (q (q (ReplayFast.packedGroup 6 0x245462587cd1b2e2ac4360840c98f3486403e4263a86e45fc3e1820104c531c619a8baf023706c408d4c699d720cf260bc59f24311f76555807d0d9e044c3378c168e670d74b5046a58d72144c7fc94a70ed61cdc41985b083d32a2c03e89a5144a27a45bc8b612ace484c5a6872f0d4a07a2253c733156d0bee2a782fb025911d63058c70877711949e6407d80fa1d5c1dd813d1552129c52c84751556071c26ec5f318d238f223ac47509ba1b642d48be91cc1129e03e8757094d01f623a84dd077604f45548aa5134a28944f48ab30fe231e455b807d023e24e450b800b12fd01f61dd813d15522a9426e8c790a6a29643ee8aab182201f453947dd89ba00be3fb802e89bb137455987dd15460eec09e84751d922aac2538aa5155214d452c847b122e23ccb878ecfa6e21532764c4dd15661f7455183bb027a2aa45578e6106b23b24767837b0f962adc3f987af1ed6164c5534ecf9cc2558423a4ec992da2f6c3ee84dd15660eec09e8aa908ea2abc8658aa71d1f164c1794e6187762a9409e8aa90a6a29ccb858ab71a4625cc4798d2b1cc2296226ec7dd07762a9423a87f10da62adc26e8aab0fee304c72e94a9154e296453989059b2634b226ec3bb027a2aa455287f1156e24142f984dd11de2fb44798bdb1ca724544b987e91ca618aa482caa307762a9409e8aa90fe22adc23a86d30fba2abc5399415255e25cc0668c4714b226ac1af888d154d1f7623a8a8b0fba29cc6ea8341120a2acc3f88ab728263b2470d4905920a2aac7478aa29ca70f7c3e547dd920a2aac55183bb154a2a2c09e8aa9155e17cc3ee875f1566260447984dc920b398423a804d120a164c20084751d0a2acc52c8aaf14e649243f98e5328262ada482ca8b14b20d1c55183bb154a0134557813d155214d423a8aa725fe11342b988fd120a1004654885d114229ccb398b83019a0f7c0184ec983e23ee45584e8f955e0eec09e87dd1551098e13181ee9d0b1b4c5d54b3b95164f145c943bb9d0a2cec553833b156e0eec0958ab287770eec1b18a7316762a9c19d8ab728263a141b38a59155e394e54593c50e62137a59dce8507760d8c6ea8a7306ce29645578a8b16762acc9e2873129792cee52c87f129b62ada1ddce85151611d436d8aaf132e2a8c7478c43154e0eec3fb93c515565b546308a590a76394c55443bb88ea1b6c6218aa7132e2a8c5578e85151626945128ab316762aac7308a590e62559c1dd8980967711d44cb856915662cec5574e8f928211d2742c47505e64b7c6a08a590b3e2aac2c68aa7155e2a8c55887bd1552071c6324de7a2c6158a632c5ef18ca26aa23ace851516379c55388e90fe22adc23a8e8f1556167c3fb86e12b3a1ed452c836329b629ca747ce851bce11d47478aa315162a9ca2596d514b13a3e6f38aa70bf23a145458aaf155a192c4d28a250d5e113473c8e8f188e36cc2ba90e729fd3a3e6f38aa70bf2509c742cde7154e23a43f88ab7155e11d4556864b134a28944f48e850b3e169c2d18aab14b22a8c02685f90d5e11347858e790e763a3c6238db30aea332c0778211175e29cc370835d20453a3e4b987d10bf2260487e8b7910653a1647487f124d61fdc73e4de791d21fc423a8de72d46163473ec35d271d379e47487f1156e11d4095c58d2af63d84370823d182604aa60bd6d714b123a660b8aae88eb2a9409e8aa90a6a11d452c88e9155617cc0e38c110c5629cc48b891311e62f6c26e900c816b17cc29a86ab2196260447980b50a9523a64748a8b08ea04f45578aa9154a2ab43258e7d15461abc6f38aa70b263a149b38ab70fe631aa742c4210a6a1fc43fb8ab7195e505453996d912e539f652c85a9182e1fc43fb8ab7195e5054b868a72982f4d9c68048e9955e04f45548475155a2a9418c85350c96269451289e91cfa1fc455b88e90f8e105c3e886fd1056201c927898122da285cab38609182d39f618c8a59154a14d4556864b134a28944f48ab30d561cc4ab3898112fe260c74688f31b6647044a38cc71dde15342a580cb04f62d9223ace7d155e11d455b957b26cd39f6557813d154a2aa45568aa71bce2a8c2d78e7d2b022a2a73ecaaf155a2a9409e8aa91bce2a8c2d786030a6a192c65c861314e60d9473e8475156d39f655689a5144a4d9c47086df15561fdc3da4de78c06366259dc62516751cce3dc8aa8894f11d455b873312e6129a399ce53155239845558aaf188e564c36d88392a722a8c4d58aa6894f50543e3906929c111d67308aab1ca62aa455787f11c7a2604623847522062a9c4d592e3154511d65578e531552398455587f11c7a26046d98ab30e622ab4b5a8cc70886084423a89db06762a8c6f38aa488eb39841b38aaf0e66012c2d786e5094e11d404892f09cc32abcace8ab30e62398455b92b90fe65424ab391dd1e0a1b6c4c08db30e653986ace85ad06ce33d49b34e5386ce2abc09e8e450b4e29cc3dc8ab7271e5674754936701820bccabf8a8a9c8b472409e44f58a5a023c27a94069c7b17cc8064ddd954629cc55b8b5712e632144b58ab51b6e0e4436781591566144c35c8edd0e5e40846628e3c82b32a8c4b98c8512d62ad46db865502b2377455441598d9e29cc0ac894f22d638f65458dd504220d048fb4ddd92e632144b58ab512ee246c4798ea7154a044c84c8a589153) (q (ReplayFast.packedGroup 6 0x1f44ff8733153608b4b488ad70f822a0c57a82db0a6a183c5348343019a409c47788f9107622546e0865d1615183e03d8b1d1c4e27fa173c9ff00f62c743998a9b07860b9c580860f1c4e29a2307c07b163a27fcb488a83070e08b456b86c70e662a6c5ba8c1315cd0b9e4ff807b163a33940cfccbb150501ee3998a9b00f6517459a407b8e662a6c4e7807a824b0b441f9407b8e664eec7308c7b00f601c40398bac80f71ccc9dd8a9b06922cd403d8967103a47aa03dce6113fe1d5c6cb89c5100e239c78e88691a6e243442f8733153632e42f693bb18f61f9c5808349166a25744b1895b12ce240c46a8b5f103a067c03d807723f60abc152879305c60b9c1728b0b259a0fcc401815101de072409280f915ce183c64685c5158a0fe435d848a833f1ccc54d8b3512b62d7c65c93bb18f60d2434089c51cc22eb40cf9235259a0b9469b88730435365e6cb873315362cd44ad8bdb0c4a0d2475c4d978e662a6c59a8d972d9d3b4e7958a829b2f17cc4ad8965190a2f6c48d8e81204a365a764c7470d3a11b445c80149d731ccc54d8ab105c60f0c58086810f3a256c5af91fb1d71365e7308f271b2d3ae663d87e91cc227fc3ab85ff175a013c504893c9cc31bf4585473393fe1b2c11387330d3d38f630b8619002937c636582270d41365e4ac8bac8e6727fc3a3873315ce045c6cb8cbf1505365e6cb8a431639365e4ff87470e662b9c08b88f118f229a454192391602339403e83cf067a1a6c2c18e870b1a2b5a399c73313fe365c63c872f160235b431a897e8e6727fc6cb87f70e65365e3978d97163a2c2c35d879912b62f6c3f38b6315ea1f0464c4d979b2e2b126eec79d17ba2d8a6d4c53b1e3215b26cbc9ff0de2365c1ae8b1d06aa290c5414d97844e4a9c3648ed7187a06c400a874705720b54aff84930f0d352eb09963489ef1e1427b875499cb27fc1b586e11b2e2b9c6a58af519ca03a26a5cc891a960d345344d978c4a1d347084d4b93fe1b841b58c8914d2288c56b8ce58b1a1ec41ae812a991355ec4ff4c7986b20572638cdb9184931362ed8e9e97a70d6c5e94bf58b0615fc08691aa97a7043c61e4bad96161bfcab4477396161bfc5228b6b162506ae3068772803b00740d5801a803b02f40d5801c974b16246d44b9d8c5218ac2638d4a9677135421d4b3799ca1ce4911404788421aec3c792951a5207d40f98ff7104234dc2638553091603340234a338f32313479548f78b2a2d1244dc34505b648d23e6c73917a51d3e30483c10fd11c0639d8df1179117d66bb854b16e6470a253c5511f9e17ea0f4c35d137d05661d88fe880fb0564545969f00f905660f485f502b22a9403e86cd15461b0455684210d521794559878f0a6a2d2c25345f582b22a9403e81e90d9a2a8c3608aad0bca2acc5588e91191107a6b8587cd156e17940f485f5210e01f418c8a5902b22a9438092b52ace1cbc3a7889a8e030564552879311ee0d8c53945f594b217945598159154a2ab46cb85f514e6145c5158aa283d3056455287cd14b22a9c97f831926da1794b858ab7068e2acc4d28a2513d24f140f48701256a2ab23e6c5e5156601f43e68a73240a0d94aeb8aa70f622a8c2d68aab0a262654649891293b3276448a47cd8f9a56ac03e47cd8f9a2adca848aab0bca2acc0ac8aa5154e42ec2d78aa31466144c55684211b062fb459b4a3382b22a9455387cd156e26944f495590f721fcc5548f6714662aaa3e6c2db05da0c642f28ab302b22a9403e8681134a28944f487cd155a365ca09834116b2433470d897312ea312c06394bf03e636dc4a38b9d26da570432c9041240621d410d8b3a973b0d0416d83190b364f148194b37922a26523e6c2db05da0564552941306821f2c70d897303e223cc33d84112ae2166c6c18aa68bcb01f42f28a592d062cdc2d787cc966f1fc455b807d0d8e05645528681144a2a8c3e6811f0b5a166c5558aa726da2e945568b3712e625b44bb92b511e6311c48d8cc3178e17e41df8b9c974b056455284211b0623cc4b98b378fe22adc03e8cbb28291f3652c85e58fe22adc0ac8aa500fa32ec5fa8a72845b167c5d6415980fa056436085e514b208b43f891032d522a9c55596d515164b7c113965906ba01345d2422d80fa179452c822d14e62adca0987cd1556071cb40897712f2246c40e8f4b166e16349fa862a966f2ce49e247cd845a29cc55b807d0bca2cdc52c41598bca29641168a7300fa1f3455b8159166f167c59c8a8b29b6203c7458ff1154d056611687cd156e504c53985e514b201f4555968112f220747a5815925be4f123eec5ed1d05056655b8aad1bba05646cb47cd80fa1b3c2f28a5906762a9cb548aab2daa2a2c1ae87f100fa1b3cb5087f30fba5a2454545e5822601f22eac1f11e9d08b603e81130459155e33c9277041a0814717422d86c601f44e98aa302ba2acc2ab8aab0a2629641168a8b0d9e48642c68aa7132a17e448b8913188e2f6c2f28f588aaf305c03e422d80fa08b42ab85592431155e03e835913a6044c026815d06220c4c14a86cf25f23c4468b422d845a169c59b422d80fa31e42c68557045a1594043822706b20cd45d781b11dd508b61ac822d18e1155e03e835913a62a8c0ae8ab30b3e2aac289858d154e155c188831306f6062414a85d519aa2aa455b85ef0c52) (ReplayFast.packedGroup 6 0x2c22386c40b0d9e4812205c40b0fe64772205c8112a721b3c73b870d12fa561416d859306820ef481988112a721b3c386897d2b0a0ef473b8593121a16040778d431b6e1efc205490d989607542c985ed26ba2604691890c92fb164c0a3910f0c2e567a486cdb31b6e2c4458c897d0886160c47b80ef2b0a57346a1470d902254e43678e7703aa01f44868b1113a229445658b19282e1c344c0897f0886112c2238db71b66229447b8cc71d965612486c8112a721b3c73b859328262434ac28147221e185c9cb490d83aa0c649e28341108a1bcc584951508b1211616d83bd218e2d5a408c5932ae1069e04781a68bd70b1c2f547738de64aaa3aacd150a591c2654d87b71541197653080cd159d17963df8a8285cf1b3c6624127824e3862124ce0b16c504963fb859f0f69044654d85a706be1c2203dc125163a01ec534811125c62b1203dc111158a049458e807b15ae4b7c0928b1d13fe0444562807b15ae09243fb8b01038e197417385f315ea168c36f87b1067e2a6c3e085e505c61f6c66e42e782222b140928b1d0b462c0431582e702222b144ff8125163a1b7c73089151226312c5ed895926f2312425b8bad19da3b4a32ec125163a27fc03d8ad704921fdc5808111158a2b9cb6a92df153509260928b1d13fe044456285a3191d01ee0888ac513fe049458e86df00f61bc432e85970ee61fdc2948cf70f6a1e343c1824910221d523b9c111158a049458e865d0b2e01ec2a3813d15ea27fc36f8b01256217cc0e38a830c5633b49c589128cbb049458e807b0a8e04f457a853526a627fc57386030cba1fdc58092b1038e3464541862b153624541ac8b848cbb2b9c0928b1d00f6151c09e8af5023e044456289ff0dbe1bc432e8b012562346454194a91535197636f85290b521e343da8249108918561b08614824b1e5c173807b26a61dcc4ae896312b6312c4968bdb024a1aa49cd8b3715ea1d3c20b865c824b2434580812506a6291c534490d85ce1dcc4ad8bdb1c7e25746258e61096e2434624c3c11e490496173964505ce1dcc4ad8bdb12c624b403d9353166e3124173877312b62f6c71f8967103a271473089ff0eae5194a2e91eb100e2eb44428193024931263b9895b17b6258c496807b26a60b9c59b8e3f1cc20f045d68be7872a3142523c111158a27fc19f8349069e2a6c54189cf80965a2c29485ab1e8612ac20480d5020e050a3b9c7730f3117fe22e953a8b8f185c7ad41478c32291a088c5c708ee01ec0888b1d1a961e644ae895b190a2fb45ed89cf078248f43f48b0b150618242ff8af51602051c534939916fa2b5a0a3cb0b0dfe51740a349cf85ce044458e895b17b638fc23b807b1a964d4c4b1892d0f9a25746258e61121b105c5d647018d220abc34645c780f64d4c1738111163a11dc6a587010f32258c496945912b62f6c4ae8c4b138a39843e685c71c7e1f2c1428395175a01c41e087e9028e17b4a2f8a69221e2c023a6c3c12b151c0623b807b02222c746a582e726a62714573879912ba258c4ad8c4b11aa24b45ed947d28b22c2c3e68b790dfe105c5b545c782222c7423b807b1a962a6c9d28967103a256c5af8bdb12c624b41a4879305ce4d4c73093bb0f9a48d48fd945d23d655a2246c3572369051e173847700f6044458e8d4b26a60d4c3d08963125a1f34a2c8967103a256c5ed895d138a39844ff8757148a2c2c4038b6b0e0222141e081bb024904460888ae7028e2bd42e38a9b0e9a29a41a3848d15060e4416d89cf0a6a2b5c2c6890c939f2a6c54182db00f64d4ca96448d8b8e2a6c0a38af502222b9c03d9353091a16342c98ad7160214d41b18b8512fe1d7a486ca9b27763122473d2870f9521a67b08a828e9b04446448ae68b8f0444573847700f61d342e388691fca45845a2486993fe29a443496a3160121ce035852709aa464a434c74d091a2a0c0a38af5038e348c4bb891b24851d360a38af502222b9c2c6859b0b262b5c5348b01038e4ac4541835919e6490a2e3c11115ce27fcabd848d1506051c57a811115ce11dc03d8a69234a4ac456b448d9ec227fa0a3c11115ce051c03d813d0b1a1bc44ff848d182605de0bb9436891b1f1473e414780f604f40888ae708ee27fc28280b98dc211a4abd80b882230b9c0888a9b028e2bd49dd848d130236cc2828b010b8e585a246c07b027a1bc45f387e9160221a4a1b859f02ee1eaa0a3c147160214ec0888a9b05ce11344ff959d14d2351c6238981277633f20a3c11115360b9c22685f91336311c4c08cb882230b9c226807b26a60444541835910e62c042468af50a76266c63288fd038e2e14534814715ad12364398b0105ce01ec9a98b0b0d5e171c785411185ce04443578b0a82230b9c226856908ee01ec9a98873160212343a681111b522bd2439d6a313fd21a64ff87f70e99217e06b81428ee75914173465d80f64d4c1739459138a1dca173c07b1625067e3e0807c80f71ccc54d819f0e5e0ef43f3897f189630a44ff807b19762c720cfc07b163a1ccc54d89ff05ce1fdc580865d15ea1d7c4bf8c4b1a46067a32ec07b017e2c72307d6d112d90b9e4ff807b163a1b1c37887830a0e0b9c03e860f0cba01ec70b8b1c8cbb27fc03d8b1d033e29a458096cf13fe01ec58e86c70e662a6c6d8891711e6311c8d4921d1cfd183e03d8b1d05ce))) (q (q (ReplayFast.packedGroup 6 0x1eb2717c6770cf210dc0ff82091c5e01ba48fc91f12da19a43e481f106f64d82811c1ff0412527a80fc7bd0a09406e7b38d089d5b0d9c07191b524fe47242b18f711d590eee2c883ba9fe31ca438e93fa972f177c5cb4fcd8b421654a214f9b95b21bcc5694f878c962b8a5a7ca11139a2d3a7b4c6e1299d3d6e2cf8e849e1b42fc5794bd5aafa2a4a5e7c7b10ac20cfc78648c188f233d451e44e58de62f52260cbcf29b110164b188d522b50fee1fd902a87fb0ff42e090b90982101427284251182115a7acc44318d93d3e3de80be9e933a0c5e181b302312f563cc8bd50ed53d0e3f091d901ca314a799c64f05d220ea792d2d328220cda0b9c17302ea04c278ec295030a01ba785c5af1a1117f62fe94e09e131ef44ec4ca1a17a328277ed15914ca2a5c9398ae2833f29bcae68aa115da1f9c07c8981008636dc57d8d5f033d3bc610891909dd340dc8ac96f90c0611e457d4edda0aa449476e85f316ee11e45794edd95ee17cc5814ed394d62a746af8ae89d73180c5734ca1a8523282744c30901b21c4433c44338a4610cc2554e7f9e662b32730d4a922de33b2684cd83082218a468490b89c17261448d8981188e23cc6c18c67205e3de45b9950b1f1d30ce36c8c3282ab3a4c0aa4ded8f7a3d9a4c9c0e3132504d609a9162981b1f2c60690269b6303043d442318b1a461c2c181b3046136a629385db232536963df807c91d723ac28a424984921da26cdd5151611365e2d48e8497771ff45dd4d7381ee03cc5a74d1785ce345c15d95f49aaf152c2088c4c9187230c2124d479b4a42e268cc5a3263d345655d8aed159a3a445714ce5957635cc52f4c8f86be3272644cac5160211ec5344c6baa4235ba4eccb1b2746323c4ec811315ad27666478c6b06ce2234647836727462b9c9298c8f19122c7c63585af0b5a2b145808513145626544ec8b0a991f322458f93a318d6323c5808ce515ae345490c85a90b2659dcadf8b0a976b2de45da92b69a2b2a0c6728ad714d232247438b1e99cb323c5808a6919122c7c635859f0f620cfc6728a83185225e440e893b077a55fc7448cf782424c1a672cc6b191e2c042cf8be8995b0f040dd9306991f29a464486250ffa2c7c9d18c6b2cda2a0c7438ad7186e1eb457396d5127532269d18c6b0e5e3224b548b01191e29a41738a9b2daa19bc5734c8fa746044c644c7b915ea1cd439b93a318d61cbc56b8c892a122c046478ae7195a20545628fd524023f4c48b8b0b188e3eec2218f22995b17cc29a8a4514125bec54d93bb130225fc4c291c5146e311c481891b2c363de407e8f690b81323e3dc8af518d64e8c6449509160217cc39788f121665084b7d4c898f722bd49d18c890fe62c04a7b85f30c56244c5ed969f26f1322653487b915ea2b5c9d18c6b0f5a322457386032cda24ecb888a8299134e8c63587ab0f722bd42c98f9316022b142f984eb22062c2a335cc9b17da355c3354c6b8d9e4e8a62ec7c70be63bc20bbc59f02ee1ec2627c5931cb2160c30c9502989b1b0433b4c0d81820dec3d44bad883619aa5c6c39721e24652523c6d11a2d27fe30b801493270c4c1068c5d062125ee8658db5198d24863688cc4921b1cd43038fda8ab733541d18cd5041a156c18a4753885e19f22adccd5041a178c629855b0cf91c3660683048d3326046429386856b2bdc7f991a91509098e0268119011e33ec360822101d50986104824e803309d42c9801904c2098c31985db0bbe2e6c8c39155226a158a131c01904c21fcc13a804d0b2647b48db80c12146098c204843b00d601b45c68f4913264f845cd9163247217b497b86cf167258e4112823d2712093c78882b506f201f46ea9379130225fc4478c4b25563f84544440b8bca01f2131c275003246dc8f682610fe6164c72c85830646185c30c806b00d200548c0843b003e083c96e80c1009a1e9436789210446092c73b959900fa0b2c16e837d076e0d3417f8cad07d9098613a859304c639642c18619081609848c08c4c8817164c63543239682264c9e142638b261ebc61b832306ba098a191c5932271098e61b827504c61b3c4bd42638b2630dc00c82750d9e469200cc59300320d8c3d742618b2639642c1861904634604a81843b0ac500662c9923b04ea013400c8e590b06185c30c8633261e00548db918106b2088c97782b90496081c0fe806f085a045200cc59317d2164c13a804d0f4a0c8c98785630aba45fc00c8147279e52d4111821f07550066a1b85db206a164c91d8b9b003a03bc8bf87f30f4a01348cd808f011a0f4c130959908e251d4103801f00fa08c412582630ea6006415a86ee84c756149d183472d56424a130d17f0fe611ac34c808704c2098a191c275226e10242ed84cf0646185c36784708647164c91d8b9b189e474a13ac59308160c8c1b2920504ea49fc8de86330bb633d489b918684eb164cab8870d04e91e8e6ab901e84eb09d43e0840b0b260c8c3f9836503aa047c156897d2b0a5b9c48687a310231efc58547a3877a075437987a31a2109d603e870d0b26102c19187f306ca48144be958505c60ab409e86a903aa047cb7383b7121a0e0c40884590e622c2450289c114822bcc62b84210de6193c326896d2ade05845ed88a304e925f667088da921b1fcc2c985691622366c57d4811876e0e0c22c87311bda) (ReplayFast.packedGroup 6 0x14403a804f00a60aec4a4848514420d7417987b52a4a1fdc173448581360094518824981f20ef451b409b928a2944038807300a201d40278053057625240d48a4d14320d9c04d8a390b5a56744608a488137009451881a9149a0aec50c809b027a28d43018a2d00e201cc0288075009e014c4a48099013a373c6328917145223cc62386e50b5e012c6c18a532171026e12481a9149a0d9c04d8d3b1491026e4a28a5100e201cc0288075009e014c15d89490352293423c809b147a1acc242491981362922124c1a9149a169c1b3894514a201c4039805100ea013c02982bb129209243da90b50db61daa242c9971451092615d81a9149a28d47228a1d0b4e25140128a31090a288473e8e5d25be1fdc3548a2904922922242c94513bd026e0128a3100e201cc0288075009e014c15d894901360274728402580e201cc0288075009e014c24281a9149a00941b18a1d067e0e4497990bc804b06a45268919004a252e19d858d271d009648c8a39057606a45268a2d027a28d44a58a29004a521451e8917122a440c4798c4b14a2409c3e58d2301820dec4dd8a1c929706a47738a4c923324640d48a4d00e201cc0288075009e014c15d89490fe61fdc2c98a51149233d423c9524923306a4526807100e6014403a804f00a60aec7768941187e28a4a928a2d027a28d40128f1714710096210807100e6014403a804f00a60aec4a486af013a0094753476baa4a0b9e23c8a488577246451882bb143a0b9c51c897d07624be41de8a2085cf06a452682bb143a32ec52486cf17d20b9c528809b00ea01cc0388053009e027402885ad0b5259dc51495250de61ae4857894b0ed50aee0d48a4d0d9e2894510835d1672089cb508a410b5a16a43fb804d1afe0aec9784a41835229345128a21123228c451c96e112f9289617389df94a202644ef4a03a4c622c248cc2e714a206a452686cf123228e42c98b3917d2288450e82db140628b4089823d217a1f6c3df8a44929b0d044a64a038352293436789191472164c5f48a1d167228841738a512b564f6450c491985ce29440d48a4d0d9e026448c8b3917d2288450e89df877a0d041c888e69233189452881a9149a166c2c68a19145a5c547438a1c85cf06a452686cf013601d4039807100a6026402780510fe2292448c902b14720b9c51687bb144a0edc4be8a3122063b9cb4f95ab2a4a28a45108a1908421ae41a3915b23ce0fca4bec099013a17e479e8cc285cf28e40d48a4d0d9e044c33789d3143228c402696d51a2e288215dc2bb05cd24660d48a4d0136025c04c833f06c60d9c1ae8a1d143228841de82db07e622cc42b8db713be28c419d95011459148e2c5968489474b2c81944058ab6159421b800f062906a62028a2103520ef45019464880b101450e81a90f3a259c40e954b217a0df48438a50880b0d542518405147206a4291809b013202744b289671236207431783f30762336c2fc8a308a4706a43ce44a3943206a404b8099094628f4a7a80c1192d128e50c81a9012e026425180ef09cb32ac09744a394320d540d4809700ea01cc03880530132013c0288cbf12921e7c4b28c950262030418881a90f3e259c40e837b2a95109e1aa898a8353109c52483491442128c51c807500e601c40298099009e027402881a9146217e43178917190a148c4a487990d521392291c07500e601c4029804f00a2253cab444e5894628e404c809d035228c42fc862f122e32141a78a1d067e358c9418a3c83530d3c50e834914420d4c50c84a3067e01d4039807100a6013c02889d7044e252427286b5035228a2272c34914420d4c50c834f143a336c1d884a3147229143cc895b17b630bc83a4427869e28741a48a2106a6286403a807300e2014c027805109ca109c2918a30884f0d3c50e83491442128c51c833f013202742fc862f1232109c35e86b71452262c51e452393ae089c599894889cb128c51c8099013a259448d862f12c60d2451083531432109c2fc86b114622f4c52044c186f62f62251c4a306922882251c4a306a62862251c33f080a0d3c50e4427928e2354894872f012e02743988a41044e1a9c66284430da21224514440592fa430c2138405147a4a0c35486c509821e62213d0c3084e03044be8a31145a14cc03a807300e2014c02780510b56012c25193750822148ca928d7d0dc613926bec05100a601c40398075009e16ac02585232a4a273c272ca4909ca42c2291c6dd0866082c96d867e89471aa44e78a490d625a245204427945a25f4518807500e601c4029804f00a253d4a928405084e35f2202ca2d14521aec3cc84210809109e10381fd0b56012ca57814300de03bc0838523084e12ac25186a91eb1430e07184ad040e4b9a242c48514a142fe3db89d8a16329444a2c7b7216112163db9568849301c4039805100ea013c0298949089a026c04b809d0e6244a41248945146a234c09e94370822121285ec3912a9542ee3df89d8a16710a42ae4c4f88d6313a858c05100ea014c039804f00e255a2272c09b013a139281ac7bf04d5132e38390ad0e7e1ef437784cb206a4002857ca290b3e524284cc7bf1449421e3dd8a24a10b045c97e50758f7a28d2834c6a725fa0ce282dc9f916c627d2829cafb1e462bb281ec6b50f3140b63e587c7072a1bf44174c8b80de45fc645502b8fe6)) (q (ReplayFast.packedGroup 6 0x1b0462180ff13f21f044f4888d13ba27c406682dd05ee00e401a80370686225a07fc003140a1b0444689dd188627c401a803701fe23e442e8c2313c20334096834305ef07a44f240ff8a6a000c50291a90a964ca44f04007800607a4502400381fe001c00189f505ee139450086af193e27b2272c00313ea03fc00382f70d5230dc4f88039006a00dc3d687ab067e166c4ee957d05b227944f0849385b655d217bc00313ea03fc0038681007200ec249864b141228046b482f70d261cbc3988a0d0da63ee4b53878489271394a2c82f7140224c4450892f11ae03fc003800313ea191c776849313d9191e19f835d12c1124e00189f501fe001c01a803b09251396a2c82f7140224bc46b800313ea03fc00380350076278464f836313da124e61f904913e10bde07f800705ee0b644f042f79262228407f800705ee258419f894085ef03fc003957c82cb00d401b81c709c903fe50880ff13ca0d2401c80ff13ca00dc60f8d5081ff059400189f505ee0c0c4fe80ff090b0ec494843038c2e443a07fc0ff13da1ad43cc895b14122f6c61787bd13f1059607f89ed0d6a001c01c8035007605944fe879912c6235449684891f2e332c3498507141a2824500872f0e0e1b5c3c1416581fe27b435a800313ea0bdc0878595221e051c2f6801502ca0c0c3cd83b118e503fe00189f505ee043c2cc88c1058a121440f8a0101fe073400a910f0c8e17b424948d186b63382460c2f7000624444fa46478d521ac4b148a0c8927001c7ed8a090e5e1cc450685290daa469a242c33f000627d40878007058a05940e68619028a191c249858482cb000c4fa810f002a121466d8164890b020c4eb8484903f00ec01c8eba85ef277440f89e106a200e401a803700763aec7168a0112c6259446a892d192a0bdc0968a0d1412033436b870713e2391c4f690ad0d6a514240fcda112ca32541a98039006a00dc01d8ebb025a4dc450041638e363cba003c0071fea2852003c007142200e401d8bd702c6278450080070f8a1fe44058a088f6b27943b5c3bd25990f862c583e0863f278401a8037041653d425680c1025a277217bc03900761ac4a114163800e28441a7816313fa0c7c50687f505ee282218fc007142200e401d86b10e62425c5a142f7800e28441a78a1505ee257496587bf13d10bde003907682c7001c3128ff50ff5001e00189f5007200ec0038a0102c60bdc5068479198e285449789310fe6235c45089fd1fde279419d835d13e23b9c65b89ec85ef058c0038a010fe21fdc4fe8a15007200ec17b8ccb24c624a217bc00313ea00dc35486af13da370c971835d13ba27940e383bd1299058e0038a01000627d401c803b13c2058c5068a0905ee332c357851713d90bde3f88a151252312c3df8c5713d1058e0038a01007211e43988cc7142a24b43dd89831c8627a2003c6db000e46844f04007800627d400389f12206285436d95391d0e2772003d103142a00dc2c682f31d162792002d06504123352001c76b063e27e429d8163006e00ec301857711fa2fb46258a090006284435886b50d5a28344f68a010e0e467472389e113e200143db8a14800b14ec01b803b245e409c17b87ca800700ec18f89f90a7600dc3018577188e260447e8903189601e400380050006262440f8a0d0fe228542e085c30f6a1f1c3e586ff0dfa05bc4ea47b5863e27e429d80370076180c2bb8c471302207c50687f1142a23f44818c4b131218b23b5c31f13f214ec01c8037131200ec7fa8a150c0615dc47e89011896240c4968ccb0d261cc4316c0250f8e1f2c2e085c3050a130c0b78934890b0d3c4f0431f8f7a28220b1c681007200dc01d86a9063e28443168a010c96332c494892f193622fc1b689f1090a27e40b1943713fa19c62fc8574890b00ec01c86a90c5a2804665892f117e00dc242462d863e2844354803900761b4c36c8a0d0c5a27f47cb88cf17462fac348878f223118b618f8a110da628343548039006e00ec3988693125e22fc1b689f10ce227e4242c53b0c0615da1b6c569214d0c7e3cb939b13f214ec35488fb22310b96172955285cf170c1b687e8857700945f5901501f62f6c30087e912b20c7c89841a9844e4be41aa8bf282635bb453e412995ee1fc457c40a19bea2bb204ecb5b27fe1f92029c0531541026e04b897f18960266ae487c6812f065c3e0956680eb125cad940738cf610245ca40719c4a2b02029c0a1152d01463798afc809f39dcaf596e6804b0144027805300e201cc03a81a9149a0aec4a4894514a20b9c51a813d0c5a167c0128a290dca4424242876a804b0b9c51a81a9149a0aec09e862d286e104475480c10b3e026c0128a3100e201cc0288075009e014c4a4809701320274226848311a2236464d885d025204c407c833f14420bcc3d895250c96058a316c025146228e44be8a45076e4262173c09b128a29440128a3100e201cc0288075009e014c15d89490352293404c809d0b7a14ec1738a390bf2361c3168a21122e245463288f3189628a496f8a2d0f9646a4b4a837b1b622872173c09b023e01c4039805100ea013c02982bb1292009451881a9149a180c173859f0b5228b4514804d089a3dac6cc8c3b149228f406687f72afa100450e448583522eac52642e785ce06a452686a90dc22462173c1a9149a2514528807100e6) (ReplayFast.packedGroup 6 0x281401a96590e5e1b1401b89dd17a60d6c94189e1000e28441a7879d0076256a01bc035000e28441a9803700ce001c508895b10a638b418f4037806a00dc2b48003140a5964397803b97b6390c82d87c113d100de0038a1106a6000c50282270d8a568c03389f5137e3fa4197889d0b0216240b289fc806b001c5088003140a019c500807913da1aec099803513ea34144ee83530f4204bc4ad89e117b632fc97c83b118564c7201ac0071422280403c89ed0d76000c502803513ba0d6c07f8c3c806b00ec500807913da001c50886bb0f32256c5f58f2313f2019c0ae89fd0b9a00dc01a896311aa121c2088965192a0d4c870812c826728040018a05026632fc4f0812f13ba0d6c61e412f800e2844500807913da1aec1a7879b12ca32544ad8beb12c623544ae8c4b00ce000c5028035006e00ec0b289fd090e1224096812f0822141c06081b904fe27d42ba8f230bda27e42e691f90c8a28543fc8b57129e1cca13fc06710aa348c50a4133800e284403c89ed0d76000c5028067006a00dc01d80ff13ba0d4c0b287a113fa258c4ad896511aa2fac64a8487091204b42088507018204cc23681170afa15ec42a8183002a22e43fc413380ce00ec4fa8f23249627e207fc067000e284401a80370076043c4fa879912c6256c46a8beb090e12240ae85751e46104428389fd0bda27e42d085cd0c8204cc2b340798006281411386d100f203fc231827f13ba0d6c5f98f2484ff27d40038a1100ce00d401b803b06a605944fe879d0b3a256c4b28beb192a3c8c096914513f103fe0018a050da22cfa03cc00326162812033c0071422000c5028035006e27c407f89dd06a605943ce89fd12c6256c4b288d517d63254853812d00f203044f0827f13ca089ca7a8355197e4be4500811700ce27b42328b55208641a430b87472b6d09fe0038a1101fe27741a9879d12b62d7c01cc039006e1daa0bbc33f250503fe07f89f1000e28440018a05007200dc4ad8b5f17d6429c5e987b480cf001c50880350076019a07fc9f1000e28440018a0501fe28348a589ed00ee59543ce86b714020cfc0038a11069e262c4f040ff800e28440018a050d9603fc4f6879d0f320cfc35d8a01069e4a0c4f040ff800e28443ce8003140a1b2c0038a11069e0d244f089e5044e32fcb1492a7282101e601a8037228d01de36884650b322fd2033c6bb2091001e03b89fd00ce2fac003815d13e901de0018a0500ee27b436685a92bbe285403c822d141a03fc13f8a0081ff000c502807713da346403cc00700ce2fac85389f080cf214c03b89ed000e27d40018a05007200dc03389e500f227f407f89dd2bae278416d83410652227c45f815d806e00ec33840ff806a00dc0e38347025d01e60018a0500ee27b436685a92bbe285403c8c7d13c101e64b68d2280cf000c502807713da019c2d48b3880cf000c502807713da27f403389e106b25c543dd837280cf01e44f8885300ee27b40018a05006e019c40a89dc80f301dc96f89ec80ef05740018a0500ee044c4ee407780ee1d5c0ae800713ea000c5028035006e00ec03c86030bf227e44fe94371d52167c20880c101fe121c46c885d025a0cfc0bb8c350f724ff207fc15d0b3e01dc35486b92d52280450a8e2f0de203fa03cc00713ea01dc23b8037007615d448088d500f2278417d89fd1f2e1ae46118a0085f705740018c17140901e601d800713ea05740018a0500723c6c4f2807913fa0bde2cf8b3880f300ec00389f5006e15d462389811202235403b8477000628147cb86b91402372cb2c4077804a001c4fa815d00062814506822d13fa1fc450a807900ee00dc4c4803b0bf215d447e8c471896245c4c0850d1ada0bdc5008cbb1d0227848c5882685ef312c3f88a151846348c4f0415d800e27d401a803b13e205744ee82f71402108417d89fd06da240446a84870d72567450642fb93e20bdc5008421000e27d401b8d832d1a23ba17bc2f713c205744ee89f1000e27d403c80772ab20bec50687f10fee28547c889fc85f705744ee82fb2b8e27f217dc757000628140ae89dd000e55644fa89f1006a00ec312851305f6120c2088c4d0ffa1c3c50442fb806e5a3446742f7800628140ae89dd0d8258420aec477000e000c502811f009a0bdc19f815d0d8230d496185b30fee0d348f089e082bb0bdc500815d069a27820aec9f108420bdc19f800713ea14cc0018a05006a00ec0ae8a0d0d72121c24988ce85ef001c4fa89f105f6280417b8533006a00dc066812d10a6124e5f5911885f7001c4fa89f10a66000c5028035006e00ec21082fb019a278465d8a0d0d72121c4678beb06d9001e27289dd000628140038039006a00dcb3686cf2d3e278461b89e5047a124c4f844e580062814003859b0d9e52b2003c647222e000c502888d0c8e13944fe85f30fe228340038a0109d60cec4f84647800e2804323858d0b36165c4ee89ed142a27c40018a051456283465d8e8713c1191e0038003140a191c5068cbb13c2207c7a789f8911b1dfc4f6481f89ca27f40018a05006e17cc5ef8b3913c9191e27287570ff913960038a010fee1fcc2c98a0d142a09fe37980ff8006281401b8b392432279450d89e0800f001c0018a0501fe09fc50a40ff81fe0cfc272836301fd13964f0926512c103fe07f82f79846278207fc003140a)))) (q (q (q (ReplayFast.packedGroup 6 0x2f565df8acf0db60f9457d8bd52ae254e42d68adf1dca2bbc7b38d2312da2f6c5e389591f212f565df8acf07ca2bec7438a60977f1b6c1f28afb1a8229845df835d05e628c4621859f14f62b7c57783911f924244b834bbf8baa350402683e515f62efc53d8a3d08012efe5308a93068e574c16d94db15be163432ed0c71a4517561f28afb25c629845df8a7b069a2f5454982db2afe2d242ea865c97ab2efc53d92e314c20f9457d92df1d0e2b3a5dfd2e314c21b6c1f28afb06c6263c6e18bd915de3d9c1bd81c71bc10f961f286db0416552457a43e5a2060f92424c7f1217d0f963f890bf07ca2bcc15987f31ece2b7c53d8aef1092044c77289691526574c16d8341216e52cc4c084431b6e309c98248498d820acc3f98aef14c25b54af18a9287cb29ec3cb81290e622b7c15987f31ece2bbc4248a9305e60f946758a6113da37448e38ace93db36cc623901687cb2124549879702521cc456f82b30fe63d9c57789391a822af456786b30a2650ec62383e490931e5c09487310d020acc3f98f6715be2bbcb6a90b714c2260441c8d41188e3b944f642b38f2e2f5418c83bd2ab22efc57982b302521cc488182d90fce5a744248a7a856755645ea8afb18162bdc36987ad05662984a6d957f15be30dc32e4c0b95f62efc5798bd52ab229841de87310fce0b64a6f8a7a977f55645308bd525862efc6058adf2daa2bbc2cf8acf1eea2bec1b1898a98173dd43608c37159e4b0caac8a6115f63a1c159c36314f507960f081e505652fd62758877043104160e681050281132e35f84ca93ff27fc8cd4745a08e3a0c5e186c90e8a478a5efd28f289d1c86390944e97af1b6481c45cb8bda172c7b3463d8f7a18f25dbd1bb22c5232e46584ea844b2edc11082251ea200547498b9a84cb00541e690a317ae036c0c2826506f12f5e191915518d211c25d5c359041a48aa5d2d6b122c508c626a913704612e7674f91ed018251848b149938b4e0d944c94b43968612ba5a8c61f2d5d001636e85e318a600123efc0e319aa1f7c5a84b6b80da37925b2c1fd110d2d461b09324969f021c2b0415d94e2057453c4b4d94c62b8454a80f92d792d0e46e8566967f038c1b08cfe8cff10dc33f4a538e5e5962528c07f1b8929362c092eb22a929263af8db923ed29163d587f701cd0a4e51a840084c30a4c1304a4184425b3251ec20b24320d8c5f88559062528e6a618140946b1b5c518c355250528b610f94b494535c4c33e4a2799621d1c72a8014944b1b548324a21837e227250ecaed0b122c1a50cc9d91639285639796592745058e105835502c648aa33fc71b0cfd28466058a0d80f61f1a4eec339066e08444ee4a09a9861602502cefb063d28063e88417063d27f648d8d0893f35b5457e49f5adaa2bba4f8c57d09d527b66938af293d30e3cafd49e594f214ec53d49e19e2a2b524efcf8715c927761d8915c93ab22ac58449bfa47a36dc51f49bb8aea0c7a4cbd5731101262e1de80f9257a28dc53d498989ca0c7a092c6e106c604924becaed2afe29e24b0c64b1c9924ae81b86031dd22bda172cb190142401483c892b2c45000e00182e48577000c15d4025804a40b24aac025169d24d60128934808f000c0128046929b000c705400b800600940054945800600946b9493d8006009480c4931800600945ce45f5804a000c2fa46a580060094352475b804a000c3ad492f804a000c6d14927804a000c5b5427b804a09ea1c0c025070116c601285b088330094001841888ab000c01284549233009400193a09203000c0128dd886ff0094001837e919b000c01288cc91f7000c0128b64889f000c012844e82d7000c012816a83ef00940fb48ed80060094b2b48e18006590246cc02521f5235e012963a919f009486248c180060094a5348bf804a000c9e448a1804a3faa44fc003277d227600180251ff1208e0018822912f0094765483d804a000c41e488d8006009463f4873804a000ca2f4519804a000c28c4853804a000c6ad4835804a000c49e4833800600947ce482f80064792416c02500064b22415c02511c1209e00180251bfd0e6e012839a8e2f00940018716903f000c7f6481580064132409c003004a2552404c003004a45d2403c02521f920160128a26900700944934801800640ea3dac0031fed1dae0019040870b009400183848e93000c01290288e6700940018fb28ce3000c8604647800600947c24599800620122bec003101115d600188028acf000c0128b4c89d7000c012883489cb009400188328927000c01288128913000c012882c80ff000c012807e890f0094417405d804a0172241c02510550db60128806863f009469b42fb80063e3a13fc003100105960128b5082bb5b5452a41339b6a127a097c6d30e5249da096c025000620943018b630fd225643a7881311c604b461d90b91a8e436447e412d804a000c32586030d0a114449184af227e170437f88ed12ee31fa08dc44d187503fe19c811b066901e603c855c815f2bec5888add0a6a58f474a4081a2fe46da03cc8730875019e9f48ab480772ad458b8b0f153e192c50340398e92422a01bc025000622941718b5b141e0f0c84991fb246a13bc7c2807f015e21fc040403586de0ddc0b7907e800f185c5d24003800e284400189e50692307c0038a11000600e44f240038006) (ReplayFast.packedGroup 6 0x2b2c58c90050d663b3471587e685671b6442b85972072215c61988890ffa0acc1ddc3bb02790ace36c88571b8622241ae836315122b7441c8a6f019a0acc29a898d11de222c2a88fcf29912636ae68bdb0a161f9c58c872f1981222642b86d91b86304c583888912720d645378a89131a2b74a4d841102f62ddcb62417b8db205ec006498d90ae165c5eb488990ae1b642cb92e31489217e4c68b1890af215c6cb885f10724bea42bc88910be215c41c8a6f15ba2a8457695cd093a2a247e28b750f8222fe1be807c9113346442b485f86ba215c49c8a6f15da274c4c78add160e4d7c61191c7151121763e0951100f9215e42b885d06ba263a42ec857127229bc57686d9160e4d7c73d885d0b4604f456e8ee52d36304448b8a8911e639849e88d8290bb4d7c5838857127229bc57686d919da2a2481c91c715b9215e97192fb0b523a14802819e8fdb21ec2b3449d84161b3c5f491e10cf628f424e813a8f67031c06789ba8f5b4aac98c89730b7e22023d4d0d10bf237b45734627842203bc8d8461d86922a7230ac5131585178e7a0870c8bab3a0c232861d235514962f18c008a3f1b8c29284aa8a370d6c083833881bf012c1b080df0c29121e243888888e72134275443188c6147c254428f80960d6c218806f08e610a4129821f020e217a129c251051e094a218c4310a3612aa24fc38308f7424455443f18726362c4b7437f8dc6273a166c7350acd084e4798c4713f904a65ed8beb0fda3bfc85c4125a3da2edc74f403185662bc40188acf024a29ec0948c872bd22af4530821315ee0b343678af306fe2bbc2cf80190f5e2b7c398835d093e2a4cae98b8686ff00c456781292bd229846438abd059a1b3c579821315ee049453d82b315e20d3423d81c7122e215c1bf955d15bd0dfe36795e9190e163461f91a5173a0d7411842cd80622b3c09495e914c230dc3d587ad15be167c1ae8aef2daa2a4a109c031159e04a4af48a610dc249ac61b87ab15262b7c2cf89f48253049453d8031159e04a43f886e10fee2bec57783911a4625dc4bc891b103a457c53081c71e96574c1ae8c432d3104a60188acf05662bc457b821315f61fcc19d8aef15be0b345308367022604a4aae8af2859b00c456782b315e25b54549835d02525574b4f8af284272bdc159812514f600c45678af10de6084c579811314c217544bc881d059a2bbc2cf8b39069a2a4cae9957f19ee286a166c6250f8a1ff2109caf7056611e457841298f2e2af46e88ce6824b00c456782b315e20d8c092833b08d2163457d821315ed04960188acf2bd62af41b182b315e22b7c09487f10dc2049465d8afb193a2bbc7b38af314c2071cb6a86af089a38443158de1152601f448b837b1b661ea47788cca825304a41b18031159e0acc5788af706fe167c3f982cc86ff2bdc56f8031159e57ac55e8aef0a260dfc57d87bb00fa3d9c7e8437f95ee00c456795eb157a2bbc28982b315e21bcc8798994825300c456795eb157a0d8c61f96a10f5e3abc56f8af30b3e0acc5788aef2aba2bda018c12915f60dfc577803114c20fc457b86e10f662bcc65d8a7b1a4625cc4bb88f3188e246c3138abd0b5e01dc80d8ade8c4f04a457d83f115ee1ecc5798cbb14f6348c4b988f3006229841598af108424cec2cd88f10c4d1ece1f88af70dc204a457d837f006229841598af1136a192c3d98abd14761abc37f86fd10ba29ec9028adf1ece366242ec4211a4625cc74688f3174207cc42947b387e22bdc0188a6106ce27aa313d50f15250fc60188a6107e24b8c55e43f18252151c15996e482530dfc577803114c20acc578879702524b8c55e842107e22bccad5933b1ece189a1f8c2b315e2144c35c89b50c962fbc3988adf145e166c37a88bf11a632dc5a38cbc86ff00c453085ad06fe1fcc8ed437f80622984ace8af70b5a0d9c1598af1059b2bec109c47924a62bca062c1c708421ae4289847b196a245448980cb1c3a2f6c37a837e80633ddc0188a7b018a2af463e859715be16a457782b315e23d9c1098af319762bdc08ec6f3023a1f1a109c03114f6031455e8c7d0b2e16a47b385471dca2bbc1b182b315e2192c5c289151b1903160188a7b05662bc44da82cd15ee3abc65d87f715e62bbc3258a3b0d5e248c37f80c5122e24544898db318962f6c59b8a01111a31243f3873b09c9031651d86ff0d5e192c49181c7084206f46c6850907e2154c2a580c5019614dc18f857509ca0efc39d82130c6344ac3f343f191de23cc5ed897310e622346f542cd85662bc43e283f080630acc57880cd00622af47378f751b262bea018c7b315f60334176811f0a8e0acc578834d142623bc47c8bed16be217444a881d122a26cc1668adf1dca00c454995570fe63d9cb614031869a03340188b8307be0cc2166c34d0f2e04a437289b5123a3b9c57781bd06ba071c54995d3059a18c44f4867094270d343cb87b315f604a4372847705662bc44da8d2d15be24747738aef06ba227c0e395d31166245c4c086311ce61f9a3d9c0cd1b2634b42a68adf0f263b9c19f951a8bab0acc5788e2515ed04ee3c0820b1f060adc026813b08fd0f962cd82f2856717545df878117aa29ec10582b3009a2bd415bc20b0db60d8c1288255056e47845098d6b0f650ace5ea8a7b1f06082c1f282b30b5a1ff457acfb915e9)) (q (ReplayFast.packedGroup 6 0x2bb40c58add0236094458840e782362c440c58add15da00c44c088f30246125c05080f3188e414c4c189471d1a01d423b88c901ce079422b82518836360a0f2cb2313a2545c13d897a8247108c6c140f392fe240c4c088f30a9a05b42e140e795da00c44c08c47012603bc4c3881d130602840c5849716462b7408d8b1113a20c7c0798a6f01ce2a84ae680fb01fa20bc44e8a071102184c1cd831b07d903ce18f88f3176a03cc44e8567105e1cdc1df888103ca23ec2a7812302420fca073c07502362c441af85af01ce2ce458c40e79646545c35589dc815f1d3c4ac856680eb01d4057900900622b2c0c58add02362c44b4f8b190c961abc0739005050e254413a8aec81cf02bc8048acb03162b7408d8b112b3a2c1c5bb8d992af62bb2057c18b15ba4024018853500ea046cb1e8acb16222744537804d015e2a24066854f11de23d447c8ba317022074b4f8b1904a215e432586af05be0b840f881f505e20bbc0738211198e332c34784470e76166422a888503760f0416883ea81cf0d7419a824b07620192057c0752d3e01d41ac8acb03162b7480480310a6a046cb1e8b111632192c3578bf90cd623f448a8929134e2bb4057888726a245340c294930422088c66584431c02161c58385ed1cf618aa057d0091596062c58c811b16221abc32581f1015d01d603a80e708ce56d2143c2871645119e0c581298236074a073c07501ce046c0c5859302522bec0e9c7bd01d104a65378aa115da03e4ae68a3680eb039c565818b15ba046c58885ad0b362bb49af80751b322c6203ac0e70b5a166c9af818b15da2c1c08d8add15962c443678075164627ec7e98afb0f824eac09489131b7d01d6367818b163e4004221807481cf039cb4181d2850f0a1c56e42e58c7a0722143c467050d074e55081d303162b7409e80310a6a046c5888b1915960b6ca9b40e78236062c56e963d154229bc07382e503a72a247b081d285cb062c56e80cd05b609420e9c18b15ba04f408d8b190a162604479928a81cf039c90c8a8881cf2a8453780e70c4a57340c58add019a1b3c17285bd0f8201f4522837d16462dd45cc8b6103a606ec49e42e58236062c56e8aa114de0b6c06682ed068e5734b1e80311f8a14d42a78bed206509460c58add02362c4458c813d0c9600c429a913c83170944172818b0aae16343708a448aaf0944172818b0dc251ac522425185ca0944b518b0684a30944576858d0e2909462ab8b1902361c542d1856920f2062c02682e50dc20944108875484a30d742b480ff04a609441078baf1b0245f23aac5571632046c58887150b462b2c35785f90c962c7c704853b22151c563128e7c8aaf5a7c2ab46c789c61394a31455785ca08b4363818b148a163497d42e582360b942ab86cf048e1dfc00c463d891221aa2abc5570b3e2bb4172818b14de046c367921916722a2455095cd05b62e0c44c8db71952260467e92a322a2090c5e787bf117d155e17286cf03161ff493492fa893b31c484942e5a01200c408d8b1116462c64355864b200a0b9423b85a325be013c55095cd0a160b6c726898115da36dc6d98d4317f6333a172d0090316046c685858d003239f407342b38b46339a0f4cfe5168a17b422194b70fc9062e8af86e12bd21ff4089915f0dc21aa4971811b04ea18f41724083836a020a08dc2b31a8207a45768a6f0316046c159859f186a0d7455095cd01f228dc85042b3a0120acc0f48aed15ba062c360811b01424a8c4c08db7188e42e422186a31f760844397849d1542067c83196eb151112760f48aed15ba028415992a31302311c85c8443253e062a159c18b076256a4ae6418b856607a408d8b1f03163d6c3de8d0a8317533471b82b303d22c645768acb15ba04f40c58030823753340f4811b25f629bc24e935f00fa38dc75a8987103a28c4b07411b893a155c5508c8f2bc607a424b8add15da0acc5658b0726be2c6409e94cb18c2209401888fd188e0edc1e083bf0236240c48b85670b86218487292328aaf12740f4935f160e2bb41598acb06320ef46118a8922be125c65c807518c226042218b191b6e4b143514317922e244c6238bdb1e460c5c5b1449d83d20acc36986c116d22c8a131c85d15b907a613186d318262c1cabd8a6f03d209fc1ae8c4315ba04f40188b770a6a36346088917151223cc767427f982629142c6813d2b6907a613186d3182655ec61181e9148a1634a7e87c12b69098e1598acb1646098c13f85570d8207a4a9c87150f821274a7e471585662b2c591826304fe155c360953903d256d22abcb07163204f45bb8cbc850f2c1c5bb8dbe84ff098c15982750b2609fc36094d7172a07c461a833f05e63e0c7b7427f856609d4537804d0b26098c56e8b19027a00c429a82f3050e2a84ae6850b047a2a2416d9033173226044408ca9071a36dc6e08d4301e209fa131c58d04c61ff492442638db6310c1ae8557056609d462186331736461c08c808f034a1d543d3917f04c65622319cc370c66185c30c8125002a0b0438a4557856609d461b804d0b1a155c31986170c323a7c82e949f002a4f0c23895c504120894127455798860d748c38443173603bc621833f0b1a2a84ae6885729ae3a4c9f092f7236e020416085db0bbe22244c08db71a862a24944855691131f9c58f872f0e22563a42bcb230566) (ReplayFast.packedGroup 6 0x39c2f9853502f60aa408e854b08224d74a0e9378823b039c08e817b055214d40cc86f11aad06662f989590fca1fa429a87c7227e25b44bb84e91176246c2e181990ace21841738a0f0a9a0bbe055816d02a10b9e34085f30a6a2a346df8826855317cc29a88ef11e622ec4b987c705521f2a16ccdbf0c590aa614285c302de170426187e90fca2564173819909d201f43df956880e326044bf898511e6312c48d95471b7e01c2143c9d91bf628320bdc11d01ce1f142a3817b055200c409e87c1050e01f49e289791896330c40e82ef05b22a5c57182e319ba29942cd903306825c5453f42ef8f824f1403e813d0f8a2a3455d82e319ba296c2cd903306825c5453a42d981ce04741548031050e25dc48d896d114625cc47987c1278a01f40bd8421204a559c90b854b0aa61e4c29c838306e20dbc0b682ab02a7054c4308566855305ec2f9943d05523a9c5f688f31ca50aa63af8a8c82f725fc625828702f600c2143c5470f9604f43e09413197653820bdc5f31c2205ec03e4263819a002a128c62b038e002a0d1cd2314e105ee4bf812d98961efc506411d823a04b497181a2825b0474709817b01ce04b43e080310be604749ae957b04a105ee09687c100620474073807704a104b608e80e70a8e01f4931897f025a285c2f98287006104b6073811d1c3225cc479854724c625fc48a88fd05da1b943d48a0f292a53bc7858a90823b05ec2a380e725c604b409e87c100fa1dfc3d4811d1976057208ec2630a66047452b8f0314ca0b8c8f9897e84c72ba45488ae32312283a08ed3e5153a047454b412d80624b8c37280e70f8a098c6bc812d0ff9098e2f98a55250229c2096c0e700624b8c0bd86e519762fa41b185970a6a151c2e7812d0ebe26044bf8c47170a192c77e412d8a6a268454b8a91105604b20bdc0e70a8e20e4131817b006217cc1548a5714e2071c1b184c11bc105ee0bd8c2302b90aa641c85f30ebe25fc4c28c4b12361f2c6c6837b2ac22952131c0e70a8e068c0bd803104a30bb4691860f2a85068e17680e71a463a1caa1896d1926297a073c0e70346098c53e883904a1098e0d182630f8a1ff416c41a384c61f1482a826316062bf437980e70346343c2d78a63055229f469a8d2c85531f14b8a41a3855200c429a826301ce1f140d187a924322ce454a8bfd16f5068e13180e70f8a068a154c54703a50a1e3bf813c84c7039c13185970f8a39f407386df04c60a1c53e83631b850a1e0738a9505da55fc9718b8884c72c043d48e111b49067e3de803081cf039c53e819f04a30944531419f823e1f140cf859b04c639f454a426381ce543c53e419f81ce067c53e854715c21ea4b5b82630f8209fe03e827ba4c6557a131c391137200c4957925b0016573c06383c1077a0efc47e904f11ae024a128c2510f824ac4018425194fa298c8d7807c81cf308c0734239809a1002073c2ed0a8e039c09e8aff00622bf455f86af0c96248c29a854716a626e4b608d1d1d2a54dc47986ff03ba25cc20b81f681cf32ec58180e720ae00c20cfc757157e151c3e28a7d0722067c57e8b530d722d6437989731d1a223c33387fd20aa1e4470b9530833f29f43ab87c5033e1ff4961836706ba2e24abf8a94833f151c09e803101cf067c53e80e72562298a073c535157e039c3e287570ffa55620cfc7570a6a2afc2a38e9102762bf2073ce9115f9028603a80a10316067c073421397fe133c27a40e79f3e039c3f98caf0b261edc57387f3295208e465740e78fe61edc3f889d900fa039c1b187af0b26025c4c08a9b05c629a4a5d8ae6833f062c03a819f00fa0df416e80e70fe61fc410991030f6e276472189812afa223c6db95192a65084e36d96a8833f062c03e837d05ba0edc03a80a10fe61fc40cf87b9003217742cf80310f6e1ebc2b0833f01820bfc4458bdb03cb33f4573419f80fa1fc43db89d90f7200c40cf935305ba390c4c096f71101067e3dc803105ba0edc07387f3033e33f44c096a114d252ec49d419f95ce1b3c48e418b8f7601d208dc5931cb2160c2f680ef1c561fba073c7f32b21028603a85a90dca577a03ac0750142039c15480750236067a091d1f5163d046e58380a10316039c65d8a8915ba098c0188b772d8d039e03a80a1005e062c56e812315da04f45838b77006214d408d8b1100ea028436f80f301ce018c66180ef11225732091c18b027a2c1c5bb8add006214d403a81231822067e9718a6e824701d42cb80a10dbe2a24676920504fd028603a80a10246067c0d1c7fd1f25067e03a80a10b2e31f4544819f15420b6c0918b0703162b7408d8b11163204f40d1864b0062260429a8880833f01d405081298b2e5602091c0750142165cac080750142165c63e8a8903162b741dd80310a6a046c5888aa12b9a0b6c1a0885f0c963e0428540a1831604a405040e7930a246c4c0807503162b74073862b0b5e43dc53740f391fa311c5f689811b06153420d890081cf260410989848143028457680e700623ad45b190bb156d039e5768b231302311c82980e70e6a114c58c80752d3e4b8c0cf40e782362c440c58add15da00c44c088f30246125c05080f3188e414c22189851236260c4a38e8d164601d423b89d101ce0db437b82cf03ca2c64366825108ae231c4728d550ece1454312862b0ffa3c1473d425191e6))) (q (q (ReplayFast.packedGroup 6 0x4f43e0807d1baa4f14931889912fe05ec192819f16b505ee54b8a570de6033491b40e982d61f140388031013214d40bd8c4b0b2606f402940a5807205ac3e2854714fe29d453880a51e1e39dc37980e9047a070c03e87c11c763a420e1ce6d1cd6067e3978211204103a601c8a7f0f8a01c42a380a51e1e05ac53a8275115629e2052c0710fee566c03887f7012e026eb80859302f6067a04bc097007205ac3e2854700e2029413a8f0f13b2026a052c0712b3a025e01c8547012e05ec0524097807201c42c98013012d02960748030812f276403d82c8807301c40e182d90b263a1401c95870072070c0b582d900e2164c7428275047a1b6c05287bf0cf201f4a0a8dd5278a07c40088c4b04a100e603882d90b263a140e1854719ea05ac3c086db04ea025c01894d7294208d4397869b05ce00e4749923885cf30a41738a712562295a173c96d17b6205a16cc1c3012e00c403895c702f5070e36d80711d1e01c472e8319012e00c40b582d900e255f43fb81c302d629d453c8f6b2bc62a0216cc5351a4625cc4b688f3188e2f6c3a78d2b0a6a297c52d925b0892024c5b983bf11ad066667e8a5e812f01c42a387c100fa04f4360816b03321fdc7138c1324d63ea411a872f012d08d636093211f7608d403941998a8e1f043de813d13b218d44bf89692acd05ae2a380710b5205ac742958125c631f40cc80310f820eec03e8f09012f025c4c0897f1b6e498c53c8a551abe29c20ccc0710b5231f40cc9415056b1efc614419980e21f142a3816b0b523a14ac08c7d25c605ec0cc8f0f056a0ef403885a902d63a14971958118fa05ec36c819912e6223c479853514ae033425342b592da2f6c4b9888f0fd21f9c2f6873116aa2a6453383910661066679a819912da2f6c3f487e70bda2d5482541998bca50520bdc5bd02f629e452a898b14e105ee0bd8a5f14ae0ef492d417b819a348cabf89732ac62a420b5c071005e05ec15a807102d61f142d48c7d28261f2c4b68bdb12e6223c0cc807d05ba16a45aa8077167217b468f8f02856b01c40b587c50b5231f40bd94130f96312c03e8e772b562ce41db823d1baa09468198a7082d7151c03885a918fa05ec03e816b14fe2a1453c86f31c82180c0e9803082d701c42d48c7d02f601f496a825124c625fc45880710c4a46bcac68a6516721bcc1db823d14ae449c98c8c7b02d64c1a128c1d5235e29aa0bdc0710b5205ec0178c7d0f82070c04c897312da23cc4478bdb056a4b541288030856b070c3e28e7714fe2ce43798f4684a31f141c88251206e297c59c8331152109463018d2d19725634b4f8a5683872ba454281d5120a29aa0bdc0711d4a1f140388ca70b5205ec73b8d23072225cc4478198837b0b6c1de9166833356044ed9585066256620bdc6e50aa905be01580270aa1047631495790a0e35ec85c40e79b1a3fca038c0710eae039c08e80310be6384403e816f03320bb42f981bd0fd225643a7812d122a18ac81283df09d61f2c421817a837b26044bf898511e6246c4c88250833314d436992b505da17cc4ac874f2ac20dec3e5897702f6246c41f902509c905ee29a897312da25dc47988bb123615342e18d8d21ca02ac068416f81ce047401885f31c2214d40b78d23072225b4ae78bdb117625643a785c10b8613a4244886505de4aba0b7c5f31c22102a08ec11d0a8e04f43e0807d2836294c0e94071823a039c0b787a902f6066403881bd01ce04740b787a902f606640388547027a3b94a1887e520960aa42a3813d12e625dc479891b056a36fc3988ac3127237ba038c547027a3b9401883190f8a39dc81b8071050e11dc0e18959055225cc4b688f3188e2f1c15a91a90356432c46642a99c3236920e1c547027a26044bf88f318960ad4712894c837b151c0b78199027a3b9436d92b4833304743e2835d0ffa5a820bdc11d02f61b3c0d4417b823a0d6431c8547027a00c40b787a901ce1f1481b807125c6566487a80e70f8a40dc2a3813d1dca00c43d4811d270635b41d88c5901de40fc0798d9a80e31f14b7380712da63664ab2416f823a039c3e2854702de0bb41ac817b027a00c42f988b51dce01f409d96e700e25b4c25b87e919e60f141e38cbd0c56143427289c91fe62c340e1831f0dfe28ea0bdd69f023905be08e80e70f8a151c1ae8ee702de1f1c3e5828502f65a7c09e80310be606645618ac714ea296c3988b71235106660738547027a00c42f985350332272458a8ff3056a23bc5f688f317b6245440384b712b206f427241999b7e245c4798cbd1bdd05ee08e80e711e207542cd87751c4a55c45609125197a2c220b7c977123605bc47881d50b361dd4ab896e71dba36fa0b7c977123625cc47985472d3e04f401882b51a9217cc8d495f2823b151c073811d00621f0403e813d02de32ec407941528260edc3d4897312da25e422c957b111e228c40e823d070a341a0b7c54702f6047401887bd0f8201f409e86c10f8a27640b795d9276634420b7c16f0f52151c0bd811d00621ef44ec813d0d821f0403e841103324e4ca9c897312da23cc5ed855316b64cbc52b4199984605ea0b7c11d00621ef43e08ccd19a10476073811d12fe312c3e385f30a6a240c2e084c30f960a142e1816f130a246c0bd8655033200ac1fc805d118a0b642124199823a260447990e8823b) (ReplayFast.packedGroup 6 0x2d644b9888f251a25b45ed8e8d0de600e454789a1151a006435c8a9110122d840f98d2f0ace16643b584150ccd025e0d180a100722a3c2cf92190d9e08b4159931f009a38bc1158c4f012e0894130917f0102527c3198a4c8457068c36780a100722a3c2cf921914e20acc52b9253067e38bc3788b5712f22074656896d17b625cc447931f072208b454e8a9114822d84697856710de08ac2e6917f032e1c4c4ec422b8caa167c5e7949f0ac20b7c13880c12ce1068e1c281a3152a02842cf80130f8a56147c1802314e1068e1c282b31f2a2a840d1858d07763e540d1822b15420e149b28469152e0d2c54e422b870a16341dc8aa083470acc52b81c704563e545508625070a4ffc548862b122e24546238c4b06ea57ac0d1422b9f2a2a84312838505660e6c3d4858d027608aa1dcc2b307890e6e1cd83b915210f16af583bb827629c21dcc3850b1a0acc52b81c71f2a2a843128de1072208ae1158a7087370acc52b81c71f2a2a842b489af1bc21f049374385951e04f4549803901422a541598a57038e2a843f887bb09b90ace1c282b314e10e161c28993152e038c1cd83b90f4a1aa42d386e124a62a7454c864b24fe158c3ef841116962a82159c39b07721e941c285a70db61b841599253152e2a745468a9905ce2a541a58aa10676557454843b9a2be0e121cdd5e9070b2a3c01c87088407080c2b0434b8caa1f143ab9585151a1bcc3ab86250f8a1ff41a58a57038e59b45388b57189657ba1a5c03902262a3a1a1cb2515420d2c5374335899224d2198c21707720c92195c59108ca1b246ba94d7022a160a18dca9f14da2ad456d8af9150e0d0c51142f19f7a2c62173c02301410b6616d917a85934b2c0528aae85530824128427595e61f0455742518b3a45fc82f424792ca246c4ad8bdb136d08d65f6878f15ae152c2a683fb083a1ecc3298b12833f1ab48f5904519f105460118b011d6a067c0a88030833f008ca188cb9033e044409e419f96020e44a7b8de082a30e4401c89c5033e05440e9c1c51bc1054605788411a4625dc48d8973111e0e440a8800905be0bfc6c680d2833f12dc58941519a4625b445d87e9078225641c880af09d6218440f85c305de48fc17081508277008c3e2839105da00e473e823503a6067c2f687a90afe16048d28125081203bc26a8e8b08760a8c36d813b048d067e7098023033e47a403e4235827a2974547913b1781074e3e280231cfa0e440e987a9033e01f471c87bf00f65b2c54d41d38f8a008c37287ab0ffa39f49c7833f02561efc98b807b108a2a6a0e1c20920c9067e3e2836b24c639f44bf8a1682771f0409540238046167c09d81c31612067c54c80132afe2c5406086f32266286c19580ef0bda2e6cb7c419f8046167cac081c30276067c01187bd0062074ca00926312fe33f457296a30031074e3df819e838704ec011859f05da1f1400981c32b024b8cac2958d047a0b6c1de94db0cba40da0e1c0230b3e004c0cf813b0f8a5b9c00c9037089a070cac2835d0f621aa43de80310a76074c67e90cb07622c3494b83350c96189a0e9c0311302311c4d341c380321ef43e29037006214ec4df419f8276008c2cf87c500f62d5c4b68bdb002605ae282934d28620ef4495958525be006209dc3910046167c7ad8d4105e633d409d81458db63324717413b92764eec5348b99269902963df8b1280e30ef45c9402f8e9e45b4272402380722b5409e8acf0f8a348c4b98c4700e2195415687f7005e2ae405280231a4625e440e89731b6e00e45478a3f1d1655fc1de83412b3a33dca5540719a4625b45ed803915aa2b4c09d8ab90b523a1456c873105e601c43f3413b80722b4c6918973188e2b5409e8acf014a3a1456c87312836369456b40a58b26269c5664071877a2a3a029c2cf1dbd00e601c854700e2014c2c980a50062486409e40a5807205ac052807100a609d42c9813b0a6a05144b9897512da23cc4a38bdb033e2b045868a65204e396c065921917d22c24354951522da1d3c5b092c72a49067e0b580a5007214d490c87c516fa5b9a0a2c0a5027628343df94e080a704ec052803902d6151c0298359028a2ba45718abb033e1bcc35c84211dca1f1c4b98e8d11e61e8a0a2c03900a60d640e183b1066e03bc0a2819f00610516049814511f9070e029819f006233f40a2897e82f72f1467e4053827600e42a3807100a616b41b2817b24a604f20bdc0710b5a00e41b280a50f8a05ec9299036815302a4193417b8062029430182870f7e17f2029c17b027605ac3e28547033e00c47728d1500a6180c1de87e9146e260407c88f314ca20dc99d419f827602943e0807d0f7a01ec4ec8e6c82f702940ea8ca08277029401c816b0a8e04ea0a2c03917da312c60640e99d724de2052c03900e21fdc757409b802a185c0c14099839a042c0a240978c2e570a01cc071012e5a8c04c80970072151c3e281d32d3e00c4ac68e77019a5694813807b11e625cc1544099812e00e40b587c50a8e01c42d68fa50fee075413a81d3167200c4b7390371ed6275204bc071012e02643fb809b00e2567404cc0a5007205ac3e2854700e23c3c07485ad04ea05ec3e0809912da0d9c5ed925312564d720bdc16b00e200e405280e904ea16b43e2854724c60d9c4bf9253142e04f449540e98f8a151c787823d01d2)) (q (ReplayFast.packedGroup 6 0x5445dd8031160217cc3e287fd1f4e50c44c2891b19122c6a0a8c2f7160200c42f986d305ee5a7c2ab8a3506ba310c2f28d23072225b46f08bdb18de0f8c0a8457993022614623891b1a0655e217bc57905ee155a2bcc0230af217942ab859f06b2165c8bf949f245a0394976459780da2eaa2bcc8110aae167c3e286550f7e01ecb4f802326a60d7400987b11cee1aa40b58bdb123d047608e95788aeb245c4898c4717b63c8c77f87e48aaf1eec28c453da2da02ba28cc0750a2b00e4770450b8be60d7497186e51b8618acabc90f7016a299208ecb63130226144798c471236360c208811c8a0b26f43558bd089f3009c014830489eb01f455a44f1869e47f21f4c2d70535040e1c78d4f251a040a056c8731ae21f1a054c0ad015109ce1db881507d221841b68273211d00de63d82e3006e002432344e99186159a26ec78f0cbe4dd2269c8fb1c91133607189e289870b842be44c18a22434a252d0ef124d07e61a7879b12ba32a402b838f201e033c386879305be0b849ba8421082615d443681f8893f10840238e4a863713ac175857c857b256c5ed8963125a1292018c31b1eee127c018918f15f107ae383873f1f56132c15e87bf03d6402a253c07b255512963988475089a216c349865317e911ee226846789ca407428c41c38dba070a231d0b3169d115e249873c88a71e1431b878686370c6c7bb44478692270a220c39117260b6c9cf4425966e20f220ad093246203c40b2440b85b647ea202c5290daa1e0a200c1e304350fee37e836c87d73a0c5e191b70c3246021ddcc55169d0ee689384e511b10e1621086bb0b6d0c6e0188af907720e1418d8af1041600c457c93f306f60d4c53094192c210c6e1c2833f00622be418d86a90d5a2bcc1dd8a93078b4be41598cbe877700c41a48af8863700c457c879912ba312c18d43b986922a4a1cdc64b166e249a06fc5a501be52621c2ca7b00620d3c57c429fa4ba13aa0b6c3610dba20c20a9c6dd207102ae1be82dd116622c444788a505fe0dbc9a282ab033602ac0b68152831f0df416e834f130225fc4c3888f114a207417f836f268a0fbc93383ed02e20a7c0c780ab19010d2e44182d08667194c2be431b98ae11ea184c79d12b62f1c610898885830b6c3ce895b16be2f6c8fd895d1952312c4838b8d1e560c9c6d78a5f184248bc401914883f72a3c5388a5726862a2a04fc23d1ac253f401c809e82b72b745218ada813f08f4a09918f0635017e0fd815b0d86336402f87110e1e40e42d285a3266a4c5c378809e83f71b0c66c805f0e0e10d477186eb0665027e0fd80db01463cfc04f415b80be1b0c6ac405f83f610d45f886c3207216942d19335262e19ec0f8962119b21bc402f928501460304851815b0612036c9f084cd1db2172c1a58d3905820dec1c28b250bc62a221c2c7c912da2f6c3f28a191e8225ba160c2c106f10d2e3619039086a2fc4b108cd900be4a1405181fb0612036c76c84cd266a4c5c2d290a30b961bc41d887e9130225fc6db8c4b069656dcb2c87c70c750d2e231929f11590c26361843500be19ec22f8309046e4c12199c6c3086a19ec22f8309046e1a820adc6c319b210d4b10805f250a028c0fd815b00d654bc06d87b9062e3b8a0adc6c32072169421a8bf119b2588402f92850146428c99a93170de2133476c87c30b962ac4720967a813f17647b38ea10686420c3e3405f8d863364394805f086a1c6448581fb2c420b0445c809f02b60ccc22f80db014617643e143338d8610d433d8cd92cd24c143b78f3a82b71f0418b8ee301b6056cb8181b106f1027e3a3809e862f13e425e405f830a017c05142c1858209b2184d335086a1b0c66c84a51dc613c426942b386662fca151c1ff0d8a398a115c4050ab219f20d1c64b19961c045fa40c9988616348d28563061219ea04bc2b314ae068c00b8a95012e4ffc0648a9d0fe232ec5508cf114e103263848757012e2a4400b8a9501922a5c379822b151a1ae462e8e0d1e1200c2115c039151e1f1400b87fd190d032601c8a8f03461b3c0648743151903260d18757002e2a5404b8a9127fe36fc18b803112262f6c7848d6c812f005c54a81a30566295c04b8a9d0fe232ec5508a7100720e440e38a8f02561f041518de0812f005c0d186cf0eae19bc54780391542440c54b8a950566295c4d0809714e21eec28b8a8b018a2a3204bc017152a0acc52b81c703461b3c3ab866f151e00e45509103152e033404b8a8d0a26108465a4097951e00e45509103152e005c54a81a30566295c4d084770b2e119444f857f122e17b46c6401783460acc52b80a100722a3c2cf822d24a6486454e833f14e2025c54b8b5912f22074656822b0efe068c0508039151e167c90c8a710566295c929833f045a2a7404b8a9716b225e440e8cad12da2f6c5488b6108ea159c05081a300722a3c1168a9d0b3e48645388097152e2d644b68bdb152211d405081a300722a3c2cf921914e20e441598a57045a2a7404b8a9716b225cc447928d13421dac46e896d1522494c19f8979103a32b411588bb188e3a34379834b0ea2032433682df08221064220805b002e2a4a1a5c0a1034600e4547859f243229c41c882b314ae08b454e8097152e2d644b9888f251a26843b58a9103e6166429e88812d923752115c0a107220acc52b8a9d152e) (ReplayFast.packedGroup 6 0x5c08f801b00fa008403a87a91d6a26044bf8db725965b7453e8c79286900860098ae1003601f41db8017023e1edc3dc93bd006226046db96dd06ba30c451b401999fa427a00bc0170026298c03a803915a2169ca9e40179efa004e0508039003601f43cb8019076e0e0c00b8a77002632ec611921915b22b4c2c986f31cda3bd450c87bd1cfd004e0508039027a2b5401880130b2616a456680211571004e05080390f8a004c7c182ac802f028401c801905ce005c30d8a5c802f028400d807d24c622c444c86cf07060edc08f834d07da0fbc165804f002e2ce4afc8d7e809f0d3484981212afd00667b480188043113404440198b3e006c03e80a1009e02e400c82f30db6350404b93c51baa08f405e87db1eba0b2c0a9804d0042313c717822504c2093c8bf90228043013c05c80a10036167c00c82f31baa4f1404b8d41047a02f48199263028a2a0a00cc04f0172167c00d80212d3e494c08986cf012e4f146ea833f017a00642328cc10e5e046a05ec0a10036504c3e2807d14f2297c4be92632a0a048471140b98b3e02843e292192bd63e0c00c9036809f167c0278f83203e006c03e80a10b3e013c7c192192bd600c41db8cfd12fe312c4c08c470f8a5b9c04489a726aa1dcc584404f8b3e028400d804f00425a7c9298113012e4f146ea833f203e02e2027c59f0142006c1798d41012e4f146ea823d009e02e60188cfd130225fc6db926316fe2952027c59f05e6025c6a086db01421f14a1b9109086e01343de89d91b7608440cb8e2e80471ef4018402181421f140118e76803b163461f8c3723ba0d8c00e86db0462469200ec58d0ac247b409a81248037155c00d87f100ea00843df801d0caa01ec088809716022cac12440219ed2006e010801d0caa02e400d87bf13b202f405087bb004605ac81b8133009d02f63df801b15ce007401086550f7e090c06486ab017a00c405c8e9b0222006c04b853b0f7601d43d481192bd6247c5f583750b4e3ab208cc53b0f8e265c4b940c98036044404b8ae916065b547f940bd803a195405dc7bf0f764e22010c0b9014900760c58111012e0ef4010897f18960ad400e85150f7e01ec71c8111003a14543df807b132602e411c401d80721efc56b87bf1616044404b83bd004225fc3df8c4b16ae0074541859f1f0500760888097077a00844bf8c4b16ae0074088801b14fa35040ae401d8222006c3df809715ce2c04b6a801c804300e405c811100361efc9a68ad726f22c2c7ad87a8803b2c2c4c98a688037155c19d807500361efc010807b0f8e2a0c4ba89470036155c19d80b9003a02ec3df807513b201ec2c68c7d17d21aa43b140bb8042155c3df858d10d100862ab833b00ea163405c80211eae04ea010c557067601d405c801b003a1efc03d89d904860bdc018401d867601d42c68013003211dc011804e80371eec28c8d410b1a006c82e842f0ac627cc3df811116821eec09780750f82276400e9121233617b47a9861f004245fc12f839d041a0de415f86f11bf9007600d842f017216344f98563168238e406487c10f76417400f87bf011a0f4c00e8b9b247206bc05d401d811a023c3e08e3913e604bc3dd85630f7e04443b081a50366007405dc5e716d61364136867d06160de200ed17f24e21e94910401b817204449b2801b1c72163405c81111a8246948b18ba50231006e00d858d01721efc088801d27c23a4c1f085630ac202ec03485d90312177c5a8809104da0f5c1bc40bb803a4f840be806f087a00749f087c10b1a02e43df833b00ea400c0118a82803b163405c8b9b0b0613fc71c84708037163405c801b017602f41f08de6803705443e0801d003606bc5cd40bfa04a115a05cc7bf0aae02e451e87bb00ea48642cf858d0f5232ec14340b98f7602fc3bf85570b1a1b3c08987bf0222013405c822d0032313c1128e2f09b2065e130872a8173155c3678c370b1a04443fe80b9121632c43e088b913ee0084217964301b608840ff93152641036e06d815481a718a431585132ca502fe36785570f7e065c3d5859f062e02fc06943178aae1b3c0cb87ab0b3e1ea408987bf0222025c573823d26f226046db8c47169a057416d91f704224c142218f2304931f0401841978f76155c0898111047a1b3c3df80970492167c11689d90f82065c4c08db7062e017c717804d2a5e4bb4130821123ee0b6c53c8a55077a498218bc11104921efc2ab822d13b21f040cb897f18961eec506807484931f0412480d38222025c2ab81130f7601d43df803100f61f1c18b821112ee246c4b98c470f521b3c6e6853b0d46110c0698576862f1efc088809700ea01ec3e38977123625cc3d4823d062e279453e8a791b1e295218bcdb71c0a034e06993ef15c1034e0189579188e034a124c0310aae044c08880970d9e1efc2d1890b062e16b410885af15c2092453145af847a057416d8a488b5b017c7d58fc10eda387a2d1c7bb0ff9034e90e8a68816f29dc1a080b713d202a47a580d3213604022cbcae324022b0226cc4d912110bdeb04905482fb1634a4341118f8204440c5417980ea1fc45858b1b15ce25ec589415182f205f474f41118aae0bdcb4f81510f8a044476e90550ffa3e9c3df85968223054417b80310aae0c643df8111160217cc2cbc07b230624546ef41518f7e1f1417b969f0aae))))) (q (q (q (ReplayFast.packedGroup 6 0x2760108013013a5a7c09e80c903aa02d45668f6d01724b8c55c40b995aa04f401888bd002d02d6b4f8017004203240ea8013003601f405a935b1fa24b8c30a40b5816a00e47d68074816b0274b4f813d0062005c01080c903aa006c03e80b90bf2367c75a80b51299032604e8013003601f4b4f813d00623b9405c82dd002e1e5c7b381111d6a03244c089850af2220448d831d0c960becabc41119b2a2b3205cc013001a04c453c809d14ee005c00d807d1d6a26044c28c47123640fc0778c4115024f9cb19409d8042003400b801325be5a7c05c809d14f22a140988a750d66144c825912e813b00840068017003601f404e8ff329d22ba407bc3b71f91027600d807d05ba02e4b4f92df0042005c009809d2bd2457c6a086a90ffa1ee40188f651d6a26044c18e8d188e36cc4a3850501ee26aca068961158103de3988abb13be2b8c50587cd200e05340a586a4813b02e4b4f92df013a427c00d807d0042005c2f9811118d6296a05cd69f0042003458a8a8125be02e4b4f80c9803601f400b8ae514ce500461c40b9802e004c00d807d02264d6c56185131fa1008600987f100ea00e400d807d001a005c0108a7725960edc458897f2cca42ac75a8cc30bda1ea4833859b03790086010969f0042044c00d87f100ea04ac05c402180361fc403a800d002e00847ab809d012e375411e80b90b1a1f6c09d8d068173003400b8013003601f43d4827b02b90276009800d003601d4a09807d002e39f496f858d0f5202744ce8a8114aa29d453c947f076e071c630844d12fe261463287930a7e359462588a5123603dc87f827906e21434502409d803609fa010c7f100ea005c00d807d027a1884018400d802e006c03e8021001a0d9405c87f113d601d404e8039027a2b5455c8c57006225cc62389ab2af62b3205cc0c92bd6003401080c906ca435405c9353002e004c00d807d027a00c408e80390a6a17cc5038097048205e4a18821113022ebc62380ef207e2b9a064c021013a04f405c800d002e004c00d807d019248147b38fd51fa1032635486db001a075400b80b9013a008409e80310232276400d807d0be6346c4c2891b019104664ec8075271200e44ab8ab8813b13f4006c021001a0d8c04e81190236048602780d2823302740108013003601f43f8846900ea04f401c913b1c210276006804d0172008400d807d01ce02743f88075052601ec720409d8172008400d80e72762261448d8981188e003400b801313b20464018811b02422b0c5608abb19460272090cae7134e14ba08dc363001a013436d9225056d04661b186390485039e00987a8813b4d4c2fc853b1cc9003600686d906c657ac7838bd90416550408c400d804202e4589800d023602741ac803900ea1fc401880170042004c00d8ee71ece40344c089851236142c073409d81720034018811b007201d43f889d90a6a00849a98013003601f404b82e3110226041b18ee70139003601080132bd6003208ec0b915ad046e05c95eb15ad022603a808900722032069c017027a00c42f98013003601f408d900d13022614479891b01a6551a08dcad9225a3f4208cc0751dce004c01c801b00fa315c4bb891b002e29740e387a90c550446398900d130226144f6891b19c903ce0e28a208173005c00d807d0f7a00c42f987b7017102f64f08dbf2da6192c56040b99c2201d2010c0b9109202e43f88fbf004256ac05e40c98f722b143f58030817b02e43dc80310042145c00b801b00fa5a7c04b8b5b0be6261448d80d2804300847d680b8811301d401c8013003601f49dc8d60804302e42b480210026022405e86c10e4a2fa42d98ed9074a558205ec5690042022405e8ee5002e17e400d807d019203cc52e93e3012e0d641b940f3804203243668be908ee15a400d807d017a00c477280170bf21a043cb811902220d8c24a8d5506e603cc04987e5012e0c7407d897f140e471448183fc823302f40188017011217e453285751b19044605e80310ad200840448ee5002e1b342fc8569002603cc2ba811d1dfe15b2064c5690042004c04485b32431022601085690fe2075405e8ee50062005c2fc801b00fa1e5c0648097278a3ad45038089146e26044bf89850806110c18e80fb01fa36dc452891b0c561b3c35182111d621edcad784db07ce40bc1718ed506de079c2be883304b213aa064c7f10f6e02f401889d91df2010a05ec7b90173004cb8a40a18f7201d2010ccbb147a1c9c65d8a3d00421edc00b80752d3e006c2fc85fc8043044cb4f801b002e17e404b803100fa3e6453440178026008400b804f15a200e47be8074809f004c4a54017802e047c1b1801b0026008402780750676214444587f1160629f41ae963f012d013e009835d0042006c01c8ad10256004c00d807d06c629f496588b111320d7404b833f01422bf400b8b030de634fc02785d081430084009801b00fa440c36d807500722b442c68c4305e62fa419f80972c9252242518a7c809f04846ae4021802600843f880750f52006c708807c8043013c1ae80210026028482a87fd1281028684f8021003601f400983b7270626046d9888f009e0d745818aff15c2005c08f8f6b157e1b9496f955710a228dc0778baf0422331c57e8bd904165502027c02100262b8400b811f00365924b6e8db713024e0a010c01315c2) (q (ReplayFast.packedGroup 6 0x1540fc43fd8baa3f62147c5a5051d0f9e0358da887cb13cc29843e1869e2d721ebd66b025d0f4e93a8120822304440b543ab8b3a322a1bfc6d72c850dd63568cf886e7009c3d941638daa058a000c0011289069e0da81a686df0d5c1bf436996de04921b3c02b11f507de01481f686cb38f41d543638d9210c21afc58b0bfd0d7646888da86b31b1437643438dc658a21a0cc0f02d50cee30e8144863b17848b9431788ee352a185c69502950bee427816a85ef33a409742f3a9620492173d60502750b56a79804e857f4b5c02742b7965a04ba12ccb2f0255026602585ab01320962150c7470abd0966113804b0541094e02586d104a5020e948808304b10a863688c3d04a60b54a8e42938e8e5962143c34f06a60a1c52a40b38d6a40f4226895b17d6441405987390e7611ca143cf9f050e09042f28a73211251fc1db80310bda33f46b78a79221e29f2129c227148e094c7888ed6850f25fc6258a8304be1efca0a427f9c862d8c1248a7284f31b8c36e8e7684db443c71e822304b1097e544834f02750966087835b0671025e9d180971615090e5918c0302750036006834282b700340ad4241801a4f7a11ec00d2695019e0068066847300342dd4231801a2552116c00d1f9900ee006803a810b00340424225801a4d3a0f4c00d2c99079e006964a83ab0034b3041d3801a40420dec00d287d06be0069390834b00342e44197801a4e520c5c00d20dd06260068fb082fb00343fc4179801a2c120b5c00d1399057600687fe82a300341b4414b801a2a7a0a2c00d164104f600687fa827700345924135801a2b22099c00d0b7104c60068aea825f003456d412b801a2a1a094c00d14d904960068b1682430034587411d801a2c9a08cc00d160a2c9408c85f30045046e29987cb1bc225cc4b681c7037e23cc6238bdb178e15342b890711972256446b41199c22044e3df84f4822300ac4de89c1135a26c435685b681f71e746b1834f14fd03de25785c481cf0e540e940d3810e2d3c59d8562819751b458c40c992d62a32062c659232902f65338d6314c902e659a8a971ac62a6205bc6bb138d00e601c9322816b193432788ec81431b8cb12409f8dc6012c2d5927c813b003496c9679153d025e5e48b12811301ec4b7407d801a5a4a03ad2f7266101962a5854d019623ea027c00d163900e68de84d5099a12b42c79229239d00862d29038803b1e7400dc34f29e1005e5398ab7148613d2009c55b1e850036044801b00fa0df400b800d12e626046b787cb014200c2006c01d00261ea400e802100ca2ba4027809701120d04006801b1baa36dc8fb821100fa424c077803906fa223c74b81f303ea07c41d982ff0152030427c88d3002e004c5078de3130e2e641b3881d202627a469f83ed0542437433881b905964b8c425813f049a2aec20c80450d52122a032c04f012e02241a0801b00fa0ecc00b802106fa30944c3881d111e13e401c8e9703ea36dc92b800d1baa47dc15080f71fe627a433885f91fa100e601c804f012e005c01080890682006c03e837d076600740068dd500262b8c5869341137a27e4612849d1b7a29944c0897f130e03f407d8c47114a20741b782a103be4b8c560844f0e6227b201cc04f012e006c03e8065141e00e44c04065803a039a01cc04f012e02241a0800d003637546db91f70422223c01c807d06fa0ecc00e8013141e378c4c3809d103a019201cc04f012e005c0448341003601f41be83b3001a37543cb85f9184a12744c0897f130e0c7407e80fb1b7a2294965881d05420dbc03a81df0f7200c429d8c470071027636d801b00fa0d9c12681f11d2d0226027800d003a004c0988021150a006c00b815d28fe4b8c4c28a75123636fa01cc8cf089d007601c801d009e1b6c8819539011100e600d807d003a00e4340813d0062013c04b809d001a3754010801701a617cc0ea8a170e6226044bf89852a723a346db8db3114a3f8c48d86a9017a1a3c440868d2d7253e471d844b17a2225a01cc01d013a00840068017002600e409e8ad519de00c42cd95710be65b4a01cc01b00fa004c00b800d009e025c04e801d278a00e403a95ab00423ffc11e809f2206548c05a899d14ea031452a40b5803601f40098017001a013c04b809d003a4f1401c80752b56008411e809f2206548c8188837238a1c9c018409f94ee2ae4b328a5d06fa22dc0e3924d18d62e6448d85090156390a01cc04f012e006c03e93c5003a15a40068dd5002e00e4a098a7706824b2ca8d8899116225fc91a80b6803b027402780210026027c340833b0ffa007204fc021001a004c04f8a810d9e19ba04fc04f012e0d0400d807d076616340068dd50676128c03a409d813a008400986e50cdd0276027801b278a004c00689db0efe04f404e809f2206548a04ec0210036004c0068fff009e01f49e28dd5002e04f401885f327b6261c40e89a92cca1cc432585351c9d013e04e8129013a013c00b85472d3e04f4018803900ea008488180b50b3607547f285ed2da61cc465e81e9158102d6027803900ea0274881835d2d3e0084090404f816a013cb4f8ad4809f02d404e801b2d3e500405c835f009d02e60068a810026006c03e937311624b2c19d8074816b0d7404e800d0d02008400b801b00fa013c56c8a77027a1cc40188c6b14ba0f942cd81e915a5) (ReplayFast.packedGroup 6 0x454c2bf409782ba1f841468097042207ba114c0e501fe04fc18e806f0b16177423182010f7608fc0a385c7002a08a49e5423f97be062407f910d0bba0fac9e2811d0d324d32009c013173e057209fc13f0f760624071909f0f3a256c5ed93b127f2083209fc0ff0bba1674231910d027e03fc07283ab0e4206243dd909f062226046db8c8515ce08fc29d86031cce243a07fc7b7085a03fca758cd4881f103c225808f09f639c2216c0e3031203fc2ee80310f76059a07fc7b70312038c3ce909f0f7603fc19cc95b17b60c5eb7e93b083af32642cd40ff86721eec0eb848d0312038c07f88550b120c5c07281470aba07441d983e58c8217b41ddcab11c663ad21d9c4cf07c90ce63dd818901c60ce460393bc8673075c84f87bb0312038c07f8317066f1e844ad8bdb06210c5e3548a3103d10c4657382b9993233f20ebc1d70f764f1484f818901c6167a159c1e90f42092e4ad8bdb01d108fe7698ab28457256c5ed820d985e33f457041d783124c8c0d688550b122f7c2ae81d703d21eec8e884090876133ca15919b0bda2a6c9d693a483af16242ae885501ca2f7c82e92ed18a649dc21b820d061e0f9411f942b0a1227fa0d6c18901c61eec84f81678f3a256c5ed93c5185e2c020a4c00f07421c8c21b8a290ac904fe0fe93f2820f0eec03740ffa89e3004072944881c7062407182b90bc20c440a4833f0f7603fc18e804d213e041c09f81d7076208dc1dd81670e46082c1154167867e06b40b3423783fa092a0ebc33725de045c00a8e350776021c2ac857b096506b63549689062d059e1a992c114c504fe1a98a5a820f01ac5b28565085a04544f79703035a059a07fc33f029206240718311057203fc0c0842708ee01ac0eb82ed0a8e04fc1d8833701de041c84f41819dae30f436882b2827f0d4c5318a5f14ca38c4099c5f90d5a4d1a083c35314b2297c1db8a3681ff178409980ff0775038e15c85e10622052419f881901c612340fe8565085a041cb818181027e08dc28d431197161edc15f42b9867e003c188830f01ca081c03740ff843e03fa125c21f1c6a0ce412581b105720f520a4c33f013a163c2d485a7029604c427a8149076628dc84f45a7813a2e2c2c7833f0b5212542d380c8829303bc04e858f17160cfc2d484950b4e032419f809d0b522e2c2c78179026213d48dc8bdd02910326064834912b62a4454a8a8b17b646e22d6c23d06924ffa0a4c33f013a16a45c5858f092a038c2d380c9029608f465c897f114a13d4188837b001e3b542f081490aca10b418981fd2e0516a61d091b481930d240648a968b4f2cfc04e45a5838222722d1c5f31fb5167e9368ae68b3730bc84f426181ca59d43628bf1086e10bc0378087044209822c9d1990afd0936125824d0dc601321e4c023009d085e1e4873b042e18c2236c46d0d3916362d2855c88ab3bbc22a86510af91156777868f0d1a085c22a403f8b2a00fa2bcd2cb0ae915de0ff822104d10da62ca8e3d06d228222bac4f50ae31efc0274563804628622adc24909e90b3639b82cc8aaf3ce479382cd0fc914fe0cd8567127a053c2df876b110100fe71e803e8a6314d4011452f8f7e29ca28ec04b0dba14742d58f371ebe3c7a28cccfd0045145637c836c86d31654a6b40a38d621cc48f78b32804314ec5b189590356487c82788ca800b013c0108369000a028c21a86dd0cf607c459880c100be144c8868a830f3a25744ad8ca917b60c0416e943110b24fda010c05f0a2600841b486dd086a2cc4886804f1506145c1a88a6714d6298c2fc8df286d31b7481c851900be144c010859d009e14541b4879c8a2b25744ad8c4b17b62b9ca18935f0bf22164a3843698f32096428a83688a331b7421a8b308a2f04c41a88a5e8a2b0d445998a6a80431b7401045138dba4c5a286c13b16322c8c12f8c828a175964adb8fe88a13021c91d8df904ba4bb2270d29f0d8a4dfc33b4265a21e09442c491b7028e41742bf8fb708e2148432042058862185c71e861904a216248db855d20ba33ec27093c3045211cc967820504c9141630b8290891f14a4371878285231fd43f0858910aa15740c284f919f60eac294848f052113e642a81850b121fd42c188f709f24552117c5890e8a15740a380150e8e13f4513822f214a4c0c03c913705863afa27fc603287501b60368069089d103e235840e89fb1afc51344a98952140493e44f987ce003a279c20b0629138668294091fcd136e1138e9c89b310bc33b44d58d8a3cc225ec8731b1905b60b68240847317b411c447d819a0d348078dc108fa0c7c33287b50a9d12ee095855f03490aa653581c7160506fe576813b0c0a2b72079c51318ee03cc25d81bf09ca16c46b342518552094438e8a2481e7144c317850d01e512e68388846895f14d48df87ca895b1b24af043218f3225745f684e1241e0c8441e44a38eca131c3b4449d8d76593a161c9d70586336a004c6910e022fd400488d6865f38f488740b58f1e02d202ac6bd00a90ace19782b2892b430c06f448b8b7a188a239c5bd0f8511a62de861e889f16f42f4444b8b7a12f221ec5bd0971059e2de81668063175c01844318c2200c2205c5cd00610d163ab811c816b1e4405a4289851204ea0eac7c503a90a661a2840a84270a641094419a2d21d6a1a3c02b123107e61a38e0e80ab))) (q (q (ReplayFast.packedGroup 6 0x1f9c397822717a60afc0ee819307e61d743ac8f8b1a52110c9da41dd96c21af449e85351c9107160278c7b0fce271416a8a9b21260b8c91a8037127a159c07885350ed6486a0ddc4210d7a16da0d1c6c52cb23fa416384da8033104c0a4400f8f6e013c3dd909f001e0a1c60e801917b61edc18b414985be130a070c14d076903761c785b08123071463140798886068a034d1f51501007e1ff85c0803b2bf435d8abe803302442ee80190fea007442a8589028e01e4034801f1f6e1c6427e85050c8501e642a85dd065605242e3829101c2300200fc01d0122006400f80698b1217742ae88550f761fd45a2830301c210242388c01045e513a00fc00f0bba00742c4855d003202440a388550fea01e47db804d003e10245a0864906ca13e4034944f041e1dec3be8223049d007600c87bb001e00742d080dd03761c64a278ebf1ee20dfa06ed09f0b421fd42ee80dd0a5219240e781cd1802122c281848e83771edc027909f0f76003c0da834f035906d653f8a7514f229cc35d8603291d05263fa85dd0b3a052200ec7b7003a013a0d6d09f0f3a256c5ed87bb035900660488019036a162418180831fc906d600c88550bba16242ae8091028e003c7db81b5221a41741d982130c821edc2f686170a1611c49e187d3009e06ec00d940483771aa475541b5803221540488589028e3edc00785dd0aba03043dd81b5085207b42f681bb0036079408a8893023a07720f6d5bd0afd07965e18581023a17b40eec79b17ba40320dac00f0122006442a8589028e3edc3dd85dd0aba03041d986410bda06d40ddc12b025213d41a682dd06fa0edc63a82fe836b07a4007801b0f6e0eea04bc35b04a500662ee8091012e1674007910d2236157421487bb036a13d4095813105ba0df41db801901c2035c025835b0756087c4b893d2803304ac0608129069a0bfc4458bdb003106d63dd800f213e1edc071c0e30621025e0c48097012217743dd801d0b424ba452782030aba035c0708673086e087c97681ef04ba503c1ea81cd1d7900763dd909f001e00744ad8bdb035b1edc18840e393023214b2f40978f76427c3db809713020c4204bc1e919ad02462ee800f0122168404b80e30fea1eec06e85290c92073c0e68c01289e16341d38ea305160a542148a4f28721e2406b8a4b03dd038e3db80910bba06b486d80970182038a0d6c7b7009e1edc00782410f76427c0cccc070621025e3db804f012e024400787b70b42177454185610f76003c6ea87f5048203040708c01289e0dec751887d05fe1aa4445878517b65ab204bc1890f6e02442d085dd0f764f1400780971fbe436c06082410332080c21b86a91c66168450b934d0bda001c29695970b0106666ea824103d22a0ca728ab0812f1edc04b40e99e6a5c1204bc0910b421774074800f0482080c354809681d3003c12081e9012f1e6c4ad8bdb01d2427a048c5dd0122167404b87f5029314a48c9864902fe158204bc1890122025c42a80c10f6e038e007824115061eec6ea93c51562038c4c0888f1fc1038e9bc87dd2699025e3db909f0496582a048c0910f6e1eec07180970026427a071c7f50bba003c42a858907ce038c38c87e1030a3c748c9832317c6148460c40e38b1217742ae87f500f210248e84097a78a003c120879d12b62f6c0f2909e812306243db85dd213e024404b85890aba003c42a804d02a21eec9e283b328563edc8c086410b0638f430b8c1902924e1c4ad8bdb01c50526354956d2c01038e2c4934d26f2001c2f68a4c812f003c120824b0f39024684f800f03d2024442a80c1001e2a0c12087bb15623754a72409184820aca009c14b025213d47e58130801f038c0c48013001e178404b9323029202443ce895b17d62f6c1ab83a1213e08ac1d8815d0be63e8475a8aa682bb0edc555409180260e849e2800f0bc2025c0c493230292038c048909e82932e2c04b40ff83ba07da04bc013213e1edc071809703121e744ad8bdb07420c5a04bc013074a0e8c1d580970026003c2f083a106f6062407180ff0f6e1fd484f871f0a4e0f9c2c4879d12b6259c40e814917b60edc15c8aa682930fb41f782cb03721e343c486450a06122cb8481b503661a5a07fc14902ba03fa0b3ca5f2dde29620aec01307421edc64c41498026003c2f0814903d2025c1d283a10312038c2c487b70aba051c26781d107c903fe009800f0bc205240f484bf06f6062407187a112b625944b38bdb192a2074835909f01fe0664486813f87da0fbc0dd85a481ff33f457440978f6e06b400983a1278a003c1bd818901c603fc04b87f50e3e149cb05895b12ce2f6c40e83ed059630ac3c440ff874a0e8c1d540978026003c2f0809710aa16242ae87d70425025e009800f0bc205241d0818901c6427c0f4833680271edc26680128123301c106401381fe004c88e818901c6427c3dd944902cd00c65b187e50be62b82009c0ff01ca04fc18e806f29d6025c01880ff0452039409f831d00de004c29287bb0faa1d1410386e305ae0fa427b87851eaa162c043826f08ba0244046918108d21612009c0ff00260624071815d023a4e8c2d18b0082bb162c23286d10b25025e07f80e5027e0c7403794eb01ca08a407f813f21be0c74037858b08c60804009818901c63d2404b8c010dc60b5c1f481ed04ba093c24c84910f0e) (ReplayFast.packedGroup 6 0x5c4562419992061534177915683132c2c4ad8bdb213e01943a7818901161d5c0078ad7160214d438b88268163312448386c7016218bc0e388d683130194b7e909e8307275c0878211292e161a0b8c2270959022e3db808a82db52e4aa8413f8a224822014c02b004e00a493d899c82170d044ce40e398ce26c2045c04f0116038c085816d02e258c43588b350f3a04fc54c417181c61e620b6cda1162a1e64535879d088a05b409fc427050d042e04580e3023a1e62071c95b17b6022c9d18e4328a9022e04580e300ca256c5ed8b010f76075a071c7990f3a1aa40bb828681171eec03280e31636042c4c08c850f32022c6d086b700ee2992085c00f00ca1eec58d8ad701c62c0408582d517a60afa085d20718922d842b389c5161632645588171213d038e9de8981190a1e643ce808b1b420d24185809714ca1adc53540bd8d6e326c65483e117da2d8462492071152159c3a488012aa101963db8065009d026e3568a6480cb1edc032408385ba0df48a78d3c80cb04fc3fa80650e32427c115809b0f76003c0c480bd01c6042c0c1879d069e0bcc04186b514e9060e354895b12ce2f6c40e93b10bda060c1db8e430e5e2a0ca69878483072abc35a8aa30a5210142c8910f2e12060a085c5350f3225744ad896717da32a45ed881d17622ac41db8e4315060c8c1a782dd1f1a499c11a40bd827e2e44032409b8d7e1fd438c8dab213e003c3dd8b9117c607c4085809b0a6a10441d7409b954a29dc1db82dd06fa34f4970888b05962f6c3c2872f284901963dd909f0332003c0328ad7013602f416340fb86860cba05ec53526a603ec4ae8f8d1561026e29a9353243657c454140658f76427c0cc822b027e1fd40078ad7017a0194b1b835506ba14a42c881471752026c32492ef0fb2126a032c53526a61e6490d895d12b6259c64d8bed17b6207449293b10bda443c5858c9915622c4c53482bf033e0ba41758064817b0c444c08c851b421e64b1b836f01790a8657186ad15c906d629a955081f71e7407d82f2833308ac09f800f0f76427c0cc82a106562b5c5e9801b0f3a257465481b5155a29fc532837d1a4106d629a81b5076e1e744ad8bdb0fce1cbc2af41b59bae29ca0ccc22b0542427c3dd8199067e006c1a7809903690a8609f822b0d9606a2085c33f003630f408582a085ff157c113872f2dd20cf2115c7b7009e1edc11542c597b62d7c3a782c4845704fc17f822b0e321eec181831d0f390c8e397840515890c764ae8ca90dae19e45588fdd15050c0e09f8b9105ff2a6c1a4830326a61eec007909f0f3a0bfc4ae43038f764f14181813e862f48d41624303a13e003c54d875706921e741a4868112ba256c5ed8b5f0e9e0bfc3c882c485ff2b5c29a9663120d0b1e7bd8a7e858b47ec41a422b972209020ecc33f250609020b4c349151a1aec54b413f8f6e013c0ec87bb02d208ac09f84270f6e068c04182ff058d020e00d810f221e0b1404142ff9636326464842c7a8020bcc15942b9809628e20ecc7b70f764f140b4822b0caa04fc13e82b9048237549d187e7130225fc4478c85114a1e6c12c8b1b19222a645578dbb1a7a0df40ec42b9827e08ac0b4827d0f764f14b4b809d05674e8c602427d8b221b0c13e41ada5220f341974169827e08ac0b487bb035a1edc02782b3084e0d3c9d1825919be500a159c33f0d865a220d6c7b7035a013a11fc6b1047d0a566ee8ae88313003c56b4169845604fc0b482412d2e02720b4c1890f6e08ac09f87bb180e0c44ab3800f278a2b5c58d8c9127461cd439b82950d8627145738a9b15621c94299879d01fa0b8c76c895d12b6259c166883b02d222945af881d10c221ec47090931d6200d402d81e304b50a5656b87350e6e2a0c5738a9b2cb61e7407e895b09d62d7c43b84011fdd0a461a6826d02510a36136801a8497092c146874b1c790a3612590851919092e23290a504950a2e2c886a9023a09f623294a084df0794381425d87e609f41f741a5869a069404b8128847f1e744b1892d0a8a256c5ed899f12ba2fb4299860116c2159c27581492436194c5b985988433078410c40dd967a25746548c9b09ca2fd46f480dd134508ae3db813f0f7608fc115804e84a71194aff824b9c7a2d52115cb0b0b22092c354811d0d6e535c2328b55112608ac55985830bda04544e18a9c84972ac464c879912b62f6c75a934d0bda2d5211fc04f0f762c6cb0e879912b62f6c188909e845f106c4f8422b867e0cec1a9809914d508a637a86f708fa1e4c69242138a6623cc447888105b6052c04b8129019a0d3462d8663068d083e35b879912ba326c65483e112b62f6c5f68b79059a35dc06780c7083104fe3db813e84072f6c5af8c7b16c21d3c14f8fee8403326c5f69479120d07de1a48eb083df10842db41ed8c4a24f20b8c535167a259c40e895d17da07941c088e107de05c46d641e58a6a3dca07ec60d01fa45220eec32520a2241a0e2c76b059904fe312800f0f76013c5628b1b15622b5c64c914b12b62f6c3f3934d038a2854027914b12b62f6c63d8b610fce259c40e8b5f12c623544ae8bed0d7a4d1c4e282d51536424c17192350ace07940ee8037083a0e0409f41e5a41a15ac6e988e0838b013c8a5895b17b62d844b3881d16be258c46a895d19361af458581bb038a2b9c5858421009e)) (q (ReplayFast.packedGroup 6 0x256c4548907125a2f6c5f59467035601e616d8079008105ce23b8045012606240f2824102e608643568a6727b22a6210cc477043205ce00789d114de2c6455080cd0d5a192c88f82db12ba25941998ffb17da32a445491c1192a41643da8821009205cc409855283cb079419b86ad14ce0334716895d17da4b2c8138274866f006c10cc79b12ba326c492837483cb003c537800f16320d443cf895b17b6258c496864b0d5a0c642b48477166e0d0c298800f06a21e7c4b1892d0d5a25744548bed0c9603344e883330a9e0b8420d859910ea23241fb8ccb0e0208620c4c1e507021ab45338ae506a21e74299895d17da312c0c48c5b23160cda1c0ca330f3225744b1895b1936312c4968bdb17d624948c5837506a2145c5338533104a06ac49343758f32257445482790f1e1e448f942798f322574625918b193628cca29831f0f6a486c1708367291a4a520f2c00f13a229bc24b8b1915da0d44356864b0f3e0ccc4ae896312b62fb44968bdb17d64f54a3392b70836052471f84ea808b003c04987571512267416380450f322a0c4ae81e5023e0e3a0f2ca8114ea0b1ca76879912c624b43e68a7f2536006c0078a8914ea1e644ad8bdb12c624b4aa78967103a25746258421171e1bf4141899d0eae223420b836d124e22140c9825c808b003c53f8093058e2a040f28a89133a01141208a710f36085c4ae895b1896516c5ed8a8300461f2c3e38285082e00bc18f404584da01120cac3a50f3101165418531001e295418c85910a522a0416394ed14fe2a2413c801b24361e644b1892d12b62f6c59b954f12ca32544ae945b1936311407f841109561284022844319965bc45fa819520f64d1a07fd29525420a0c07f41e5801e2a244ce8a7906061e64412895d12c6256c5f68c4b125a2f6c5f5920b0356249c37f948306e9024e0f2809307020cac0274381801e079409781310a6604ac090813b0702253c120814b05b6546c91e9073169223cc8c6864d03ea3dcc1b9438183ca013a1a0d2cb1561079600781e514ee2b741a780fc83cb0e0404981e506571cfc36591b31cae0da2184c79d12b62fac5ed81ab061107960f2832b069e0e04049811f0eae253c085802283cb003c195834f15da2c4424b81e5159658f435d8bbc83cb003c1c0832b069e2c44049834103ca008a195c00f151226741c08093023e1d5c1d0832a87032a0c1a7838082171e7408583a5801625721d1c4310b010e061a18a8300f60e444b74341801e596c550835b01310cae53f87990f3a1aec19f8a7501320902160c6bb1571024e0078093027604ac0978129019a0b044a7957f02950b060278093801e0b04120832b01262b7407ec2ef0f39024e007832b05820d040498b1114ca56c490a83870f7e2ab2049c093068247d419582c104821d5c1c080fd1332296c98683a192ba0e3e00580228703003c8fa8a6f159603341d0930c86830b041c0432b85820904538879d12b62d7c54186cb22d608443df8eb114e50c762188b548583003c04980b50582297456e8e2d05df257496588708583253c195834314d201ec18e8e2c816b253c5414093801e0d04049813b025604bc0948131257a052a049c34104820e0405a8a5d159a2a3c07c879d12b62fac0498022816b003c1778341048202d44de82c1162102d61778341070209041c7810b0f3a25744ad8c4b16be2fac795918b016a03f606683a2816b297c52b8c2101fa02d4b2d43a384821e741d0c95d17da409c011438f801e2bb45508a6f01f257342fb960a85df0d041c08241133a29fc53b8a79060629c43ce80fd12b60bbc011438186860904508434792ba312c50642c194ca2b8c54b853301f20b021a0c00f068204ec095812f025246bc2ba4341929e2a0c00d879d12ba312c1a08343801e2c7a1a0c07b16ad0ce60078a892b4a29da18ec95d19362fb418e4337988a0b7c1708366866703343ca432f89d6207c41e432383ae1e720ccc95b17b625742f98f270aae21840cc42bb8a662f6c79382ba863b2c2c562952924f10c4636883fc85170a2c0f4429595d2180c56c829524da18148a482b109da067422b430394ee14cc53c43018a6a3cb2177ca7714f2180c15d42d98d6a2ae211ac84b0ace040416c422b9fc60ccc48341e58f221e744ae8ca917da079427891850c9a04e61b983010cb2137204ac1f5071a025207bc3552345000e29a8bed0a96106c2a68bb103ca240c48382e30006218c46f82ef01ed024629a854b069249442cb8ae308ee17bc90e80911ef204e425c41d78be614d44ae895b12ca091c5f6890317b6209c48d81390a9617044ac916d07f22d0a045c73f1f5501960b6864b0d5a1e744ad8bdb12c624b44ae8c9b166e22a403284eb0e9205240fa8bac80cb192c356879d12b62f6c4ae84b71152486c400856680071e4c9228002801f1edc02787bb0116427c007806506721e643ce82870d5228c20e3c5f3185e14f43a78861033224544ae862b07c61e720ccc53517da06620cfcad1151e2a942f9844681170194580808b0eae4eec54d82d5166a25744ad896717b62d7c40e8cc30f762ac4ab38c7b18920b8c794803709ca071c441825c801f003c027418999522fb46e080cd1a6505c64b28c9512ba32a45f680cd093a208a007cb0b0312427c0458065001e2b5c58087170f3a25ac589833f05aa) (ReplayFast.packedGroup 6 0xa402aca7715ba0bdc0b94029805229fc1a78054807b22341b68b37007a21d494e40558f3a003ca398b1080530004014800f023a39dc1a7879b190a48f4007811d1cee0d3c3cd895d193624944ad8bdb12c624b48028b2316322f243f3864b1c7e2cdc1de83c101b900a60008063069e015401481e90d6e0e440328097153a272c91e40658d6e29ac066896f0cc21c32014c34f005101560078063069e1a0400082e716461e6c4ae895b11522f6c5af8b6100aa2a84ae68fef113631ec14f4055801e00041a782e716461e6c58f895d1936258c46a8bed13a21894032806904962b2c02a849e80d3003c3cd895b17b62d84576820f0c022de40f78fdb233e124c19088ea80cb003c000834f05ce1e6c4ae8c9b164632a41f08bed13a208a45378bd3001e1e6c4ae88a917da274457684970be9018e031833f0482006c04c8bd314ea0c0c05b4063801e2a240008e1515090116011807a8003003c00080450232013a023c00f02f204ec11e811b02610006007804714ee2b74569800115720bbc4b54047850e003c0238059a6d22c42023c045000201643ce895d1896348c007879d12c623544ae8ca917da326c4e88acb2c7a1aec0b688a9008e12747b982010f221934278837280531e744ae8bed1952312c8c58063193600a404940638f2201a202cc00f1512267453e8a750f3a34c435d8421016e25744b1895b12ca091c03d86ff0dfa31443c98bed125a2f6c5af891b0aa640940ba892706da2a042b391fb129e29c2000c2870002003c56e80fd14ed0006007804500b20004588907d0f3a2ab4096895c800301143ce895d189601640008d23001e1e744ad8bdb12ba32a45f689d116322c1c71f8c4900c90006022879d12ba312c02c8d23001e1a04022879d12ca32544ae8ca917da016423b89d1160e018c0008077104629ba031c00f160e27443ce8965123625745f6895b08ee1d5c3c8879305b63dcc550806316da05c45374063801e2c1c5f58bdb26be2bb403189590c0202c2049c1e50f3901a63c7864f00d100060078b070f3a256c5f58bdb12ba4d7c24b8aed00c606fc4ac9185120e0aec30081ab0806000446640698c9a3dcc09c4059801e2a244ce8a7d14fe34c43ce824700f61bfc4ae896312b62594625892d17b6246c3e59025072a0f6c493806914f10116022812101260494325812f0256016409a81e70d5e050c08096f30a6a0f22080c00f024a1abc325813b02d654dc080819d03e608640fa837484330e648ef419d97ca2e82080c00f02d604eca9b85350a6604c421885370a721abc0668129045a3f940a58a3b019a033c37f86fd06da0dcc42588a9042a22647028325033a04020a1c00f025e1e4c09d8e290f261abc325812f05ea547a02cc093008a0494097812b024201641208275028614cc29a81310b2210c47f281d3869a04a20a1c64b107625b4095800f1a4604ea02cc059008a024c090812f04f2003c092864b025e04ac09d814303a6546c00785350ad204ec31280cd0252348c07d897312da052c0de8db717b648d4198893c83a7003c095813b107625b444581af0f92198417e4143801e04ec092864b03a648f202cc00f008a024c0928121025e09e435485290c9604ac09d80590dfe0e5c0fa918b12e63a34447866d060a104406681290b563bda02cc00f008a04ac16d814b05c20b7c3c98093024204bc13c813b02d601641b381af028603ec09480cd0a9e23e4479889512e60c1433087c88287003c0b5813b024204bc0a1805985be1e4c02c8f2b019e086411a4143801e0b8416f8793024204bc09d83671c52003c09882db02961e4c097813b0182033409485ab009601041ad8143088603bc78c857284f304940908279066d0dd629c87b506ce0c7c2a98bf728a50cde007812b02760cdc007813b0c96248c095835102d606bc1ba85390a6e120c2be81f31c350dd6325952c86a30e64067923e84330e6410c854c866f1bfc199c39703ea397a13cc12b04eb0b742ba423599a6214a10cc8f911e622544b983050cca1f3a0c4c60d268e06747684045808a29dc0498ad315aa003c56e86ad02e70bbc3cc407982220652022c00f0126011403c8b11161226f43ab8173023e0d3c3ce895d2596002c0c44173801e2c4453281732c5906261248aac82e725749658aad17da0334813824880f3024c02280792c6e08640c487990c9605ccb1b895d12c6326c46a892504f2312c7958bed193622a48c2824106a2011c1368a5a8313270456184210f3206244ae878f0c9e193464d8bed18961274a3d918b06e50866007963713a22b2cb1e8b190c9606263cc929b12ba258c0f981f519362fb410088d5008e01644294173ac6e05cc0c4864b2c6e1e64519895d12c6326c5f688d5124a09e48c28533008e2aea0c4cae5070a2b0a0b9c00f092e2b2cb1e8b190c9608044ae807c80f301140498173069e062450f800f1632003c32586ad13a215a41a7811f0f3625744b1895b115224b45ed8b5f166e01e448385350a72200421890ed1542226c11a4079801e192c59b85ab05b601e4550810f0e9e0e8a0c4c04502e60d3c2d5852901260624a5186a90096010405084ab09523d7c22d843f1a1a1e7426b864112ce1e1c1c881b9103a0fd20f2c95d115209e20c4c00f04be003c0498b190c961ab4576849702e601143cf895d12c6)))) (q (q (q (ReplayFast.packedGroup 6 0x3c81b41a5801e0f5a0cec00f2c05065e00796148327003c73b418f801e54ba0c0c00f055905f60078b6682e7003ca174171801e4d7a0b0c00f2755050e0078e36827b003c9c0413b801e274209cc00f02f904b6007813c8247003c09d411b801e29ba08bc00f1595040600783a881fb003c1d640cf801e1cb205bc6ff07f502960b284550fc60c9202cc00f00b2003c00380b7019e39dc00780a5023a1e6c4ae92cb2b2611e4a6840a5801e04743cd895d25960294ac940cf816e001c06786ad0f36257464d892501e71d5c062c6ad0f36256c5ed8963125a36744ae945b0c96326c62580c512ce207406e819307825174243825c81bb1ab45f3839a819f02dc604800705922a02063c05512b5031637f87c9050219a2061c6ad0f36256c5ed8963125a2574061838b18a1030e62590ef0d5a192c59b945b124e1ccc18640b7801e001c58c83430d5a1e6c4ad8bdb12c624b44ae8023001e192c3568b371b3a22946548a890e9e01fc43f87bf003d02d63cd895b17b600bc5f3831e81071e4c17581ab100a124c2b38f2311c61664258840680430b7460d4007800e008c012802101062ca45854083800e025200fc00f156e38dc0414007804200943408001000e02d45948afd0be632cc560831115c61e74603895d12b6240c5f5801e816b003c00380210eae274458882e7160e2cf42d1890d0be625744b1895b12ca1cbc39b8903128e2f6c5f5891b016a03cc56540b5801e1a0423b8f1315da007e2f9853b003e266a003c0210eae009400381e90f36257405b92cb016a008405b8b29004902f637c8df6816f003c0108757000e07a43cd8965192a256c5af8bdb12c623544ae8ca919362434312802500022c44565834307c22d843a784eb0ace213405b8aed143a02f41de8cb9185a529205ec00f15da2744550822717a6051c53790cf0d4e040c221841f06d902de0078beb17b614ec3018b6319fa15b439795cd0886369a057cb5f17b60f0c62f87e8800f008401280010b3a1b4405b8b29000e4d244de8021004a2b8c3ce860312ba256c6258bdb1e5643e43e484750a2a02ba05bc00f0da200042ce802116222cf44ad8bdb016e2bb4003c00708ca50ca05bc00f16c633f439789212b9902d64088aac8043008450f80248127162404940b18492016a055c00f2b9a18ea02dc00f13a22adc71b82dd06fa063c7218eb518f602aca45874d07de0a94497888305a2015c02d9267114e09ca053c3bd088100860108095801e4282010c00f004a00845218b1080431e7401094730049024e36594d70e7e40048d98e5725ee38f4749858080ab2fac5ed853b0c062d8c5e381ab12b2115a010c025000201543ce800f164625744ad896517b62d7c64a802115da024c35d81231595024e00786cb01262c1c3af8c2f0b462a841d8872f044e53ec72b8ffc8127003c3a78ca919361b2c2c4800729ae02dc2f686070212160453780ef1a9e024c04a85670832030c8bb80a703e20df41108b1f04d22ada04ac00f053a0a6400a81171541024e6548c9b071a024a010c00f17d62f6c29d860316c633f439783b12b9a089c6f8833d088615ba00fc01f0041015601280010f3a003c02a813d160e025435d8acb0be61a044ad8bdb0e9e1f9439780b51e262bb204ac00f0be61bc459186cb0f36168c4ad89650e5e2f6c48d8783185e141c1d895cd1e023b5c1ad8a6e80ab003c59180550d76195c565807d15da14ec301861301610156007862516461b2c340879b12ba258c4ad8965195223545ed8c950e9e025405a8aed143a01f456580b70bda15fc0848581088629bc0778d4f00aa13242638480816f003c3cd895b17b63f6c65c872f0abe2a8203ec6cb0b3a14a4ac1889300fa094a05ac95b0a76180c4134095801e0254058cb1f129e2a82049c27103ea26cc8bf919501824a643364065801e533202ac00f13a22282012c00f151229fc70a893f150a019453f80011e6a009435d8a75150647d49368a78804b003c79a8a71133a2a24340879b00aa25744ad8c4b17b62d7c3e880e919721f9c01285890bda21e42c080ef259a0c9c15781e1043501f65e18e930e8d01a61e1831680cb003c53f8a891c2a02d45424055801e1e6c4ad8bdb14fa31244b2891b151217cc2d18c2f18a2256422b83df20c100a65f58bdb0a7633f45b181ab08920ac422b4001801e00040148197001e00a4097813b024200040a28055145604d409581af1d0e04a403b804680ab0154120833f000201940c081e880cb01540078029024204ec00081450de604bc09581af034a2d640f3897302c23a3447982f923ae199a02ac00f000200a40a2805503d204bc0958121027601944b9896d111e06bc034831d026203141094069801e223c4798681028a04ec29a918d00d204a404b814b037a080a034c535019a34cc2fd4065801e2d6409d4055801e00a4090813b00020514379812f025605ac02a88b1128625fc0d78b591cbe25cc0f981f51d1a23cc032806396c21d3403140659002019406783510aa20b8420d859880cb0db420c8423018e1542031c567059a138c8a04055801e00a4090813b000205146258e248053003c0008055001e00a45888a4314fd00a614380290002287c0314029850e003c000802905ce01f44ad8bdb12ba2c1c59189d1017a018e0078a891cd22a12014c00f0002) (ReplayFast.packedGroup 6 0x1b54294806d028e528c07885351b5e26fc52b40f1872229745478071077a1a1c26f406d8b2218640e6810d0c8201b4025843328d20502007c017001e1792010ce3f0169003e04080210ad2005c02d801103ea040409d81170d6a1e6c4ae896312b625944b38ca9125a2f6c5af8c95103a45b471f874f005e13ac4338883109a049c08d80a50632003c0818f890a6a1314016831f08260e340a49214814b1d3c8b6813b04061c246a187e905b603c47f180a4824f18943ab811f035a00cc10187091f12097416d900f039104063ab80fb02021e744ae8965192a41ac00f815a820307d4007839102022a341de8391247a3214038879b0d0e1162080c6b518a1003e0c3800e81f707d43ab811f035a00cc085809f957248f435a8e068067061c05f40218042179400b4021802207d400b805b004200ca040ca4305e100ce3df80330a6a36bc53440338f7e094456b4021802207d436a85290082118400a8021143e0d0a010c7071d85007e5f68263204d005e02d8757002e048c095812509ea0b749658387116225fc72183b716921cec1f69045005e0d2a00bc01f031a016c00b803302763e8c178814305ba020408b86b50f3625744ad8ca9114a3f8c5ed8d3d00420674ad0916d03b6053c4f8408180663e8c00b837d05ba007c047801103ea09447c492150102046c30c8591039a0434887804b07a2050474c81b68067005c008941303e62a040cb83b703ea14a436a87cb283625e43978a83103a1c1c01983ec810314a416e9215013e046a00fc05b002218940fa801f024604ac09284f505ba4b2c1c388b112fe04040e383b7025e33f4a8d8b4907da013c09880c103e20b2c38380810536095c09340e1825e048c5118128803f016c07d80e11f460bc408b86b51a021e6c4ae895b195222945ed95a122da007c3a787ec81c303ec11580fb01c2016c008907d03ea1d5c0c881878bb6177c1bf40fb80b603ec0c382468373209422884e8830f03ec00881f504a2070a07dc0110b2207d412886d501c2016c07d8fa305e234047c482dd0a6a050c1be824507de0fb490a81b90596046c020804b08c2117421980150486061c15c821d03fe58aa07dc01103ea094402d81f3150229cc53b853528265054628941b12e61a0c64288811b42375407d8a5483e741f400b40e180b607cc0708265150229d412f8a7884cb099413ac2f11f5e045c133c6b51036269a132d07d155e2a9c551825f934e362481e40e183e603847d1822b950229cc0cbca750d6a354a070c1f300b6097c09d82f11a02050c08b82dd0d6a1e6c4ae895b114a2f6c0cb80e122da568475a85bf029e08ac275425f83e6016c3ab82672826016c00881f5236e03040078dd5247d003e2c4855d086e41748db82650c2e003c67d843d04bd099e83e8191955e26945528aa3194a1ad40c8895c84bf1c1c3a086ef04ce4f0a0f9c1f3002207d4128805b0386091e7d7814324d907ce00885290b22091c7d18a7328260edc70881f311cd091e008859100b607d400b907d05ba094436a852905e2050c7c4837d0a6a0914a4583ef059606e432083430e0e1d042294245916622bc642888117b61e6c3418e4283e717b42f841d78a52027a0e3c123259625fc458838705ba0d448d783b71c861d341f78c7b0e760b920e1c79d12ce20744ad8bdb12ba312c5f6941312de071c4ce8a77150229cc53c8303241638fc1db81c2838f4b2c00b41c3a3d60c2205fcff1177202c636b8eaa80b70f240e180948023016c0084047808e04ba02dc05b1efe287c53e405b80b602c43408757017d02c60e18fa30eae02c205fc79d12ca246c4ad8bdb0be61f944ac8247017d070e01182490f3a07cc54141918a6a3494005405b80b6004208cc119009d00462b88123025607d436b84f5002207c40c8804e80b7016c7bf8a4314f9016e3ab81c300b6075c12282f10f3a256c5ed836b038e0922122c79d12ba312c15a41d782b629da02dc2450f3a2574625825f04ea075ca0a805a84eb3e249658aa484e72fb4696800a848b29f47bf907d1555070e0e180a9825605e42ba812325960edc4bf8cc30151070e3ce895d189609a40e1879d12b62fac3ab8245143e3dfc178822d1f5e0d0c4cd87bf00b509163ce895d03ea1b5c21a90ad0686312c5ab86f11c8d070e09681f50386091453a8a81207a257462582698bca097ea0a8fa2848b07d409681c3143e3dfc1788117207a25744ad8ca9114a2f6c25b8e3f189201fc43f8065003d070e36b84350b16438c291872903864194037851f048a13420f9c34112b9018e0fa8059024604ac0a281210de60ccc0d78e5f03e62d644b68bdb12f220744ba894700c621ec2ba8b61076e096c19640a18a521b8c02580a1051e3d7ca7341f580b2048c090812b035e1d5c2ba82dd25960edc458897f0fd249643f38b490e9a24bc15281f5069508162bc81228153312409182dd2596390c1db8eb5113222c427790a92a36062c0548646801f003c1024253801e1432036c00f00d9092e00784728487003c22741bf801e06fa11ec00f04bd08d600782428233003c08c40cb801e032a00bc00f002d0036007800c82b7003c0ad422d801e41e2114c00f239d089600790048437003cacc4219801e0a22109c00f1b8d083e0078e7a8407003cae64201801e08920f7c00f092d0796007926e83c3)) (q (ReplayFast.packedGroup 6 0x256c5ed8019001e02c200cc00f00920a1c3ce895b17b64e0c00c80a5011e2bfc0ae80811605023e0528287001e1e744ad8bdb1ada17e49d187bf2019012604780a1050e003c3ce8965192a41ac4ad8bdb12c6251c4ae8ca917da02cc7d18f7f05e2083c88982251f12046c6248b61096e0864a8086b102da139409f882111820122059c287001e1e744ae895b17b6259464a906b1236258c4a38c4b0166096453e8a852096295495684c116c212f2059c287143d0286143800f014202b61789113192201940a140a1850e1e744ae8c4b04d2003c143808f00b2144c3ce895b17b658c483e80b30fce3f6c05096bf02b902860d082870f3a259464a906b12b62f6c4ae8c4b015a2d8405040ad850e003c3ce8965192a41ac4b3881d1236256c5ed895d18962c541548e3f07e202b2059c967103a25746258287001e4e8c3df839116ae35345594019801e0062047c00f011e0064143800f0f3a256c5ed8a430161029600780a515d102c653e904b1ada29e2055c95b17b606245b082bc814b0a1c3ce895d189643e44ad8bdb15c226c47958b611892027a047c287001e2444b18879b12ba256c6258bdb25220ec43f382251a46412a006c3c70619001e006895b16be2f6c12080071f461c2416d808e814343e4795809fa40e159c880836c811f017c5d9909d04221cbc19487e501de08e2046c90d017a2622040d0cb049101b62ce815280b718341e387e880670bc400fcc91222500660b88234801f003c00c801f09761cfc0274019801e01b409581d300b601b40988125025600cc0078241011a0064047804f025e020409a408f809e1b5c38384d9016219e406b820925cd0236036804f00da049402d813102560484089864b076e0b7472680228103020447e84ff004502060b581230eae4b2c139855a80db003c00d808100b629e454080330c4a003c12083190eae047c046801914ea113435a903d031201b44b1895b0c1623545ed8e3f08cd0236007811f0102016c53c8a810066189412083190eae000453f82c7011a29d43cc844d031201b44b1895b0c1623544968bdb2a9e119a046c5a103ae1b8c14785df014102061a7800e80e309ec2ba406f82e23ebc178811700db0624059405b801e0904019805b052204aa02dc033001e00fe14682408067046400fc287001d005e62590ff242e0e6a008c7291e5e01ba007c01f002e016c0078123025604c40de925a801f007c0088017001e1a0402d875700d600fc019406b9f5e080c936403f823e1a040fa86550eae042c1808a77159a2a3c91e82db0c0601c483983bd111e32e40f18fc725c900ce019812b025204bc0988d85029500ce3ce80c7007d007e0088017001e016c0fa801f006600fc35f8cc5253e3b1c17f403f860204c453c8a5f1b5e2b32019c01f001e07d435f8cc5253e0d6c7638ed6805b050c67e8fae804304ac0948a23025d004601081f5001e242c00b805b00220dfc2ef80bf005a048c09581290262536c0a5402dac16256c6428bdb16be03a491e80aa804307d400b800f0022007c01083cf011e017c48586bf06fe331411384e10bbe072c19e81b30a9100860fa8293001d007e007805b129e092a00bc02d03ea00440078021002e007c01f80330296048c095812927b204ba019c1f50022003c02d8021002e007c35f861916aa0134016803f02a20a8c3ce895d12b6312c6548bdb00661bc438387290e36072c036872f0ee201ac12a8675081d01b60ab879d12b62d7c64294fb0d3e3a4cb818211036e03041d8833920c648f43844033809a00fc0a882a300661cbc39f806b08d61a2c2c3876109aa402c76281f106f23644109406b9d26057cb8180ed02fe3d140db403f879e3fa2019c6bf29f6395c0af8e932e0603b403584391b5500b60fa8011001e016c0108017003e1afc016812b01c213d2016c79d12b62f6c5af802d0e5e559c0ac87e6805b1a7c6628211278a375419281fa803f023435f906d003d005e00b81f480431afc658805f0b12535c00b808d0c32051c01f8581009a05441518e92803f4cb41b440178d7e3b22007c0170ae2016c007801f04ea290c5408a7504ce29e200fc00f00b600440fa865508ee0944180801f1f462a0453b8a790c06308493684b50c0a0efc1e081b8803f09441808a4302760bc47d78f890c0649b441281bf1bb60efc1e084510d1213ac0a492be80331b5429485ab03ae0104025835b0a0210cc14b806f039e1472007c05b00da00cc007899d1f462a0453a8a770d6a1e742628c5112b60e4c5ed8020801f0204019806d001e063400b805b002207d400f813b022e3e2435a8535098a1e744ae895b12ce2fb46548bdb103a06d48b68e3f005e13ac4338883063e0e3400c81270235006601680191a3d007e3ab80fb0f3a25744b28c9520d6007c04f4033802e1794008800f0b12051c0fa803305e22a6491e82db2afe32145a480c10f3607c42b086a9172d00ce008800f0b12051c036818d00b607d40198a43022e080c08d86b5267a25744b1895b268e24b45ed8b5f0c0e38fc05284ea80db01b40408a8080db00440fa82510daa14a4007805b01e23e8c7c4853500da36bc08d40f1802207d412886d50a52003c02d875701e229dc29a899d0caa01b452a8da1188a25745f68c4b0a961f2c3e384c9072624d2078c01103ea003c02d859104a2) (ReplayFast.packedGroup 6 0x11e01b801b1de6269455986b1192202f402983bf016900de77980368087202c0004037806e2ac200dc01b00463264159403fa102509200dc01b162600de000880b0019006e00d8023006e30745ed8b5f2ace1a1c55881f71535006e786800d004600dc35a801b158900f65e68000806f354c558402f81c626b200dc42700010036006801b05e23ed4356879b12b62f6c0168094801f3ccc356864b125a519c17581ab1a8a56841178082801b006c7da82f10d5a192c0078f891a0204ec3cd895d12c6256c64d892d17b6568459b8143068600bc950841b004614d40068f330636241a017cfb505e21ab43cd895b17b60d0c64895a112ce20744ae8bed1f1247ac011802f126609ba019c7c7155621cc498401b8f3a2574625946d0dce1ab462587c70dce1bcca368c9b124a0312007c01b001e0bc47da864b0d5a340409d86250ad21e6c4ae896312b624b45ed8b5f2b422cdc019870905c6283c7589235120e0854197403380023ed4356879b12c624b4325895b17b62cdc68095a112ce20742c4923b004a4fcc1bd814301fa1d3464883ed04e22942012c001040e07f48bf8106801f00cc0078025006e4f141a2803d16122a5c62b897312da36dc5ed8eb10d0e559a01ec6ad15320b8c3ce82c512b500de3cd895d193624944ad8b5f17b600cc00d800f004a15a401e800d018645b454b93dd05c60f0c75880371fc6105201ec589015e2a62019c00100361624007923b028e0d546a986a9023a58dc1d585290b8e081c1af8015110e0b4c04340258002006c2c4923b081610c4a058025023a58dc294864128560742012c79b12ba326c2c4840b0aba1044011807b26a64cfa00dc01b05e23ed47bf86ad1a021e6c4ad8bdb068635bc0114021993624946258aaf15562ab452c8d9d28b61f4425e401b803658dc6a9800e8037000406f800f0706006c62880210d5a2e9a010c62115f9006e1c180230111003e4748aaf134a03cc556400785da00060078001000e048c09581af028a006c19f8241069a04a45e981311dae0ec401281210de62d6477a896d0c062f6c2b187e68037006c0108655000e04ac09180010d02052c0de923d111e280c220401b80360084012c00700021b14662872f004a13d4113929f1d8e0cf4077813100860922012c0070256048c96595548043001c007808500c5006e003800f010a001c095812300021a0400d814b00c648f432a888f1406029a00dc0630002003c09c80070256048c5e996591fd2068c019930b0252433c1d884f5259622c48468179034e16240108022800f000400780071f462a1401282410036025c5e98a7514f2452c4ae895b18962f6c01f89e6804b001c0078a851f4626740008025007a1af453a805f14ee011c53c83030f3a25744ad92bb18962f6c20b8b610611011e0038001001e0094542803d0d7a29d4985909d00ee3cd43978a551cea1f9a01ec0070f36256c5ed8001004a00f453c803f01d224fa01fc00700025964397827e807b0004003800f004a1b14542879b12b62f6c5b08967103a25746258fa3133a15a401e8f350fce51742878c7b0fd21cbcb0093311cae4bdc0c6809f011a20f201ec00700025964019872f2805001e521803f1f120d3c00780071f5e1e744ad8b5f17b6444c01e87092cb6495c000868108ea2d847f7925f09d500f6521803f069e001c7d7879d12b62fac5ed81ef00b2000401e9659044e4a7c7638443060d001e023800f1486444c1a780590002012435e811700ee09f400340499486011c38483bd05b6000401f8f89001e444c09d834f00b21e6c4ae896312b6259c65488d517b62d7c40e900f24ce226c3f38fef0e5e0b34108909d06da1a9c8918116808f290c00791130002011c35e930b022d011e521834f00b200043cd895b17b600cc01e403f8002290c01f8709069e003c889805900be045c35e879b12b62d7c5ed83bd1fde1f9c108872f264100fe521834f00b2003c889800100be045c35e879b12b62f6c032803d800234045298e428067596494f8ec71fd100665b0808c800300040078145024a1cc400c897f1c8615d200cc2050255000600082410065000600c800f008e000432a803d027608f47d182f1222608947c48253007e08fc7d7403f847a003c8898c911f464a4c4b1892d0bda0ec435886250ad200fc08d810f0b2a0cf460a8584807f3e8c00791132526256c5ed8963125a251c4ae8ca917da08f464883bf03421ac4066804900da00fc167838d01460a0c182406d83420c84251919f07ba13245f04049a01e06d43c88424807f068409d805d06da24dc2b38705254900f60238019001e00f401f82f3069e29e44ce8259150a412c181879900a620944ae895b18962f6c880888d0fcd00f618c8a43001e267412c8a81150a1e6c0298c91077e25744b1895b189624b45ed9101082e00f2023c00f008e08f40564047863200640078047032609645408a85009200fc53c806d0f3202ac53a4049801e011c5428a81150632441db852e808f00641a78059001e01b40404019801e006409181af028a04943988047037a1162023c00f003205140928731024606bc0958049025e011c7438129090a1162024c31902f2048c09580a9069a062c0384019850e0064019c0491486003c1018032810358c4a514049801e2a0479a8c911509006602482870f3a))) (q (q (ReplayFast.packedGroup 6 0x1e644ae8023002900ce36583c48053000402c92f9197e01ac9bb85ea801b002434087570f3225744ad8bed005e002c01440098012003200dd0c300010036001802d00360032016c3490e11006e000800310160b52006c0030692079454c8069152d0026000800d0632000c19f801b05e20d4c08d90c306de0d7400f8f8903de045c7d7822d1f6a58dc3cc8825031231b43258963125a002200dc003067e00cc00d802d006a01b4356801f00ad01b600080030f3225744b1895b125a2f6c036880b057d01b6001835317da00bc6258a5914be299452e90ef00d900b6000801b006600343ab8003067e047c1b7801f2c6e01fc02a802c80ff1e644ae8bed005e256c5ed88a51896326c5578b0915862b5457294010706390c877947b0a6618049058b7912923ccc26982ab0b6900b63cc895d12b62f6c4b1892d11aa38fc0168ad315c62b043008088805b001c71f88a51896326c001833f0c96516c59b802d076e0e0c75a807f01122b340f684170842066c07f8370811318945bc847a80ff312c3e88bed005e2ae455d806da4162de41cd402d80022a949b68aa3084219aa00dc003067e007c0008003001a0d7401a806d0002000c006835d00661d5c016879912ba326c4928353003500b6000800306ba00b2019c001001a000c8618a35006a00cc036c6ad00af0d4c53240338002000c00690c3067e0084019879912b62f6c1a98166806700048618032806b0d4c5334033800600b601182be804300048618589028e48ec012830f01fa0b5c126821f04460d92006c001000600341788f7f02860d4c08d80211f1200b47d781712d664d1c11686ad2d2e3ed2016c001001a000c1a9811b05e20cfc48882c313ae336c08b821107aa1ad481e868b12c6110c4968ccb003e3ed2010c00102360c6451a803901be58dc037400d80060cfc00680570002000c51a80172c6e037c1a9809b14cd005e000879912ba258c4ad8965189624b45ed891b00423644246400d805a000c19f8035003e000c00b963712220d4c0068a62802f1e644ae896312b6259464d8c4b125a2f6c48d892501961f1c37394c10dfe1bf48b68d9d002e00ca01ac02d000600e41a98a590c42298a016c003067e00d4016805780ae007c036897312da311c5ed85d300e22bfc1ed8ae480e31ab434295a680db51b435686e680af00043cc895d12b6312c5ed946d00ae1b9c40593bc80af1e644ae8c4b0f8e2fb401789651236256c5f58bdb12c624b432586ff0dfa367459b8033002e2b8456896b7001f003c90d402d8006015c016835314ce2964532838300d31ab41ec402d8002000c36b81768043000c1a98021005a298a02bc003067e244400f80232c6e005467140358002000c51a8057006a0d4c5338a5914ca298c52f83b7026500d600080df091a58dc1bd879912ba312c01a40578006008c15f80398072000202ac79912ba256c5f68beb005e065456a8acd134e2ae2022d0ef073500d602287c8805b485c62590ff14ce266453284b7094900365338a650e2e2972001c0031a02003402a911300d200d4016870902c2045c35e8e33022e1af43cd87e70e5e256c5af8eb104224c8201ac00300aa444c03481170d7a340409d8fb50f3625744ad88a517b62d7c893802d0e1205841718a0f1d62424c91a8c7b091201fc275886510f221fc01a81dd0b7e207c0ef8376806b0b8c01a81df04b609dc02b9094805b000c6808055222601a408b86bd0f36256c5ed800d00da00b4721872f00d700041aa8227197e2f4c981804d046e0452034c0031a02003403486c300da0224384816105c601ac23288ff213901a60018055222634040068fb5167a256c5ed8b5f00da0224384816116b63ac467e872f0422410c7d74055800600340348055068501a63ab80031a0200343408fb500e2045c35d879b12b62f6c5af8e430e5e01a42af870880e3000c0a1800d00da49b47d791f5068501b604a800380020034001879d12ba312c3e386f12ce9015635f8081099609ac045401580f65102001c071011e008c0018757001a253c9e28c1d001a1a045ed8b5f19fa028c553400380aa00343ab8023129e1b2c45c93c5196200540c6879d12ba256c6258bdb16be027c63d85350f961f1c03686e703ca196c0014055801a0154000873f0d96024c658916b1cae53ec0968eb3010e08ec119831280532ae40148acc814701a454840a180021c2c39f86cb117232c472b94fb002a03640aa409f801a1a045528a8f00d30b8c03440558f3a5114006805500be008c04f83010f3a257462587c70de25a1c208806c813f003402a8001213a1ba4b3a405580aa023e3ce808d92ba312ca704089801a018e3688062810b1b442aa4081aa1a0002036c79d12ba2fb4625854b0f960e0c552405581021bc402a806c8107000429485ab2d2e0d8402596190956135c067408180020034b3a805500e1010600085290d9216ac1b0804b00824ce41b1845f010203540824055801a1d5c34091f50f3a25744ad8c4b00460154a6240818e8e0a9c00a407180f601b675b896e80c706a4000405980021b240d440538a6a0cd42a540519392065456c404980a22c0a01bc2e31ec60c9c07a8164803f4cdc000401b832a2972006c01b05e2050c00f8001003600dc0064047800200de4058342803700dc00d804713822abc58a882d0f39) (ReplayFast.packedGroup 6 0x1c3cd8965192a41ac4ad8bdb17ce4aec00c401d804a1d5c00182490f3625746258bed003a195429a87cb0f8e05bc142841700a5009600b8ad70006007400fc0330dae00f433f872900aa01a200ec03900550036365858929ae01ec04d80250442395c68980eb049e38f48bf87770ef218fa004c60907961fa2003c02b003a1aa40378007003e007400a80910d020034004802d0f3a0a5470a895b17b6009a003c01d0122001c0048001005e02640f4401d803a20a2013cae30c0650f200ec0270de20034001808d006601b433e80c108221e644ae87bf17da4dba006c03f001a1aa4037400d801a00fc7908094801b003400e803e80331d3c00c400d8012003401fc03f0092002403b81e9105100fe01f8015003e001c004828b008901260248009023a20a2024c01f002a00fc004811d008b00247cd8535023e014437986f90df626f454b93a506920f644ae8903008900fe1368006803f006c003c007007e007c41487c70d5225cc0ec895e803f0244003801d8de201e2003c03f0012001c414802d1a61001e004801f002a00740d2803f01221a04001836b0092001c185802d0f3a066414a40078012007c00a801d034a00fc08f879900a225744ad89651cd22fb45f5891b000e2a5a00ec03f0122009c03b801c804f000c00480ba803f00fc04880090006009c04780bb003d00fe048802f0012023c0308bd3012e00fc1d8934726b239a49a04045823e36b40ba805d0906238c42184e7008902460488009001b0254006837b2c620f62048c00900061efc0ea4007800e0242000c0f70001028e9e0800081430984000409f89e6000204dc0d300010256b2e8000812705dc000408fa3460002046cb3f000102260b18000810f037c00040839d12000203fc40d000101ee91d800080f359d40004071a9ea0002037d611000101b623f800080d34e9c0004065997e0002030d2f90001016e5f8800080ab0394000404b862a0002022c00701a101061ce8000806b0e7c000403384160002018c355000100be1ab8000804f0d84000401f8002037c266837b00890076698816910510026004800106c2007a006d697000100260018065002a0074006800121861d5c08f8009007e016c0b485350f3a36b44ae80270015002600090c30eae047c018879912b62f6c017800900021b2c8618a8f077a32e467e85ed159a165408440318002430c3ab811f06ba00cc02a400d803a005401880010dc614a42d5804b09561044020836f218600348748bed12ba02e2018c001218601041b78757005f047c3cc895d12c6256c64d8c4b125a2f6c492800b15a62a3c56a874f0fa20d2406e401d806200bc00a8757006a00e40b4801d0646016a01cc0030f7e00e201ac00106c246d41bd83d902d2463a018c02f002a1d5c08f8033007e00c400480348063000401f848d06f60f62017c02f002e01ec16a8d30801314d4004402f8002005406f84770eae047c18c8033122200bc088807900160a8447e897f0602083401886030356413c15880711199016e1608ad2806700041b08032808b47fc0b4896e807f00041b086a92d1258da01cc3470f3100d6b1b879912ba326c492895b17b6258c4968c4b15a62ae456889e115aa1f446e487cd18923674493887301cd00be4d68ad315a200345668ad50f3217e4062895d12b625949a3945b17b6246c1f183c1077e1b1c317402b8686005e3df8002802b0924001400d95aa1ab456940099c9200ac0ca40038002000c19f800d013a005400494f5278204f40c29247002e10e476082be802f0004001800d013a109c00440158002000c006809d067e002410594f5084e4f040b9875301ca01340438a2d01f900260008003001a02740048015044e4be465f806326ee17ac0d8806b1dd611bc353401586a6086a006c00100060cfc00a91a3000600340048017005b0d241854017800600b4004833b07a61bcc8ff834903c900560008003001a002419d834912a62a64b4b8731151a0184ab3400d80020024001833f001a2f4c8d18097044e4be465f93770bd61a9c9bf800f002a3ed47c481171f5e06ec889401580020024001833f234607a40468798801f000440c848d045204da006c0010012003c006820b29ea5a5c0b980c12c6219f420880090f3225744ad8bed17b6154c01f400d8002003c00488e9023a060400a835d001a078200ac009023a23a43cc83b712ba258c4ad9347189624b45ed85ed002a4e0a007c0010632047c0048039167e430c24a81e9002e01ba006c2fb0f32256c5f58bdb12c624b44ae8533001e312c87f800c802b00040048003067e3f5c1d887e702fa060ca8a400f85e23ed4325800e801b047464d892517b6312c300805b07722c540228b0c80130004001833f0012468c0018035001200bc00a809d005a006c020835302d2003200ac00100060274365802d067e165419591a3002a25fc50b85ed0211010600086cb295e01043858082805f00040018035005a4f14004812d005e01a42d680c9142e59d44bf86f1230501a6000802f000600b404e833f2346015c397873f00f6344202bc0010d9653ec72b80d500ae04f44f140578d96015c3c5878305ae0284067405788da14aa017c001000600b404e83530eae01dc06f85ad142e26044bf88f3189600bc9d780230016067a01ac00900060cfca6a400d801a)) (q (ReplayFast.packedGroup 5 0x1940308227006206c483490cf26ee0f54035937f001e3f0a008c00b000a003400186f10de601e4090400d8016000c09287310006013c3df82008017002c00181448017000c00b800b0d7e020402784cb206a022a005c003000a001c00d814b002200340978757037a006409891cd146e25fc07c800a803300140018017001a04bc008804f23ea079c87488f312e6315c089400d8006013c00b81eb000615c40018005003a13d400c812900360edc0a5800d0262357c44c8db71896260428c84a6801b005c00c807d009a003200ec005000605e427a80190252006c0fc814a8037005c01894d48033006c00185710006001404384f50706380c00184f5076e04b40bc8017198604c401496ad00ad005e001804f0086005c0018125024200640088005000604bc27a83830c9612bc29a87cb05d60ba41008e1112e61ce439d860911e649141184019800a000c27a8011003204c43018e108033000c0038005002213d400a8019003604a41db8383024a0484325858900f61c2c00e814b00ce027400f81350d5e085c01087ad0c12181c2b380b70382239a010c003000e049409086af029613d41db864b142e00ec73c89810a8615046db8036803f000c29486e307560b5c3c3872f0401007601880208033001400184f502f2188400840178f7e0056001804e8023000c1e44007800605aa002c123000700ac008800500321aa40038003002a00cc03c805b09ae01a400f801d172a491c00b818e803b005400f80030066001403c805b09ae01a406080070002582c4ae8bed0856009400e8248804b000c019800500f2016c26b8069011e006435485770105007e0018033000a01e402d84d700d2001c02f804d014100560088019002e587a008c0030022001403c86f100661c6c03480c10086007c56b95a5002900460088017004a0d4c50840258032001c53286bb14b50046002800700b2027400b8a10800b009c00c800505e21ac40239112800b009c00c800500220adc01980150a6a0094016897313021f2c1bd80a327764d32016c00711e63214813960b018201c2012c0190d52000c7a680931c4201a2008c005004e001c00a8011004a14d4016809d2c1636b44ae80c11896364404f402d802a001400880250a6a009c003804300e2030415f8dac804b006416c8ad4802300540138033000e000c0448011013a012c0609251004e010c0028ad6802300643548003008200d40084005804e00640168025000a58c2012c025004d00b601380190d52000c03f803500aa027a013c0172c8e006200ed02715ad00660158019000e005c15f4019802e005400e80191635009600f80028033) (ReplayFast.packedGroup 3 0x2a1efc0028003001a001c00081bd029600cc362801109ea008c0048b2b1cda05ec0bc872f02621a7404280728013000c0068023000e01e4388805b00021b14046842f002646cc1ac80db0dd201d2003c7bf0006002c00380050046048400884f5001e04bc29a87c712e625b45ed88a3002e052c03383c300323b6c79c8b5b141e3ccc0048c7b059a14fc43d8ed506ee0e2412d401780160014001800d025e018c7488134801f000c27a802302420044007814b00ce005a00cc00b000a2f2c7124017800a002c0038e6d263239040a6814f038a1eb2007c00d00c6)))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok2471401 : (runProg 6 (evenMask 217) (s2471401,get4 s2471401 0) p2471401).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit123444.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H3_R1_H4_R1_H4_R1_H2_R1_H2_R1_H1_R1_H1_R1_H1_R1_H2_R1_H4_R1_H2_R1.H1 := by
  intro z inj adj a b c d e len hb hc hd sh he
  have ord : Good z := ⟨inj,adj⟩
  have witness := physicalSet len ord sh hb hc hd he
  have cut := (bridgeSet z a b c d e len ord sh hb hc hd he).2
  have m := witness.model cut
  let f := assign z
  dsimp only
  have Z1 := (m.pinC 0 0 (by decide))
  have Z2 := (m.pinC 0 1 (by decide))
  have Z5 := (m.upC 0 0 [1, 8] (by decide))
  have Z9 := (m.upC 0 0 [2, 8] (by decide))
  have Z10 := (m.upC 0 0 [2, 16] (by decide))
  have Z11 := (m.upC 0 0 [2, 32] (by decide))
  have Z15 := (m.upC 0 0 [8, 16] (by decide))
  have Z16 := (m.upC 0 0 [8, 32] (by decide))
  have Z18 := (m.lowC 0 0 [1, 2, 4, 8, 16, 32] (by decide))
  have Z21 := (m.upC 0 1 [1, 8] (by decide))
  have Z22 := (m.upC 0 1 [1, 16] (by decide))
  have Z23 := (m.upC 0 1 [1, 32] (by decide))
  have Z25 := (m.upC 0 1 [2, 8] (by decide))
  have Z26 := (m.upC 0 1 [2, 16] (by decide))
  have Z27 := (m.upC 0 1 [2, 32] (by decide))
  have Z31 := (m.upC 0 1 [8, 16] (by decide))
  have Z32 := (m.upC 0 1 [8, 32] (by decide))
  have Z33 := (m.upC 0 1 [16, 32] (by decide))
  have Z34 := (m.lowC 0 1 [1, 2, 4, 8, 16, 32] (by decide))
  have Z35 := (m.sepC 1 (by decide))
  have Z36 := (m.upC 1 0 [0, 3, 5] (by decide))
  have Z40 := (m.upC 1 0 [0, 5, 9] (by decide))
  have Z41 := (m.upC 1 0 [0, 5, 17] (by decide))
  have Z42 := (m.upC 1 0 [0, 5, 33] (by decide))
  have Z62 := (m.upC 1 1 [0, 3, 5] (by decide))
  have Z66 := (m.upC 1 1 [0, 5, 9] (by decide))
  have Z67 := (m.upC 1 1 [0, 5, 17] (by decide))
  have Z68 := (m.upC 1 1 [0, 5, 33] (by decide))
  have Z89 := (m.upC 2 0 [3, 0, 6] (by decide))
  have Z99 := (m.upC 2 0 [0, 6, 10] (by decide))
  have Z100 := (m.upC 2 0 [0, 6, 18] (by decide))
  have Z101 := (m.upC 2 0 [0, 6, 34] (by decide))
  have Z115 := (m.upC 2 1 [3, 0, 6] (by decide))
  have Z125 := (m.upC 2 1 [0, 6, 10] (by decide))
  have Z126 := (m.upC 2 1 [0, 6, 18] (by decide))
  have Z127 := (m.upC 2 1 [0, 6, 34] (by decide))
  have Z141 := (m.sepC 3 (by decide))
  have Z162 := (m.lowC 3 0 [2, 1, 7, 11, 19] (by decide))
  have Z164 := (m.lowC 3 0 [2, 1, 7, 19, 35] (by decide))
  have Z187 := (m.upC 3 1 [11, 19, 35] (by decide))
  have Z189 := (m.lowC 3 1 [2, 1, 7, 11, 35] (by decide))
  have Z247 := (m.pinC 5 0 (by decide))
  have Z248 := (m.pinC 5 1 (by decide))
  have Z255 := (m.upC 5 0 [7, 13] (by decide))
  have Z256 := (m.upC 5 0 [7, 21] (by decide))
  have Z257 := (m.upC 5 0 [7, 37] (by decide))
  have Z258 := (m.upC 5 0 [1, 13] (by decide))
  have Z261 := (m.upC 5 0 [13, 21] (by decide))
  have Z262 := (m.upC 5 0 [13, 37] (by decide))
  have Z263 := (m.upC 5 0 [21, 37] (by decide))
  have Z264 := (m.lowC 5 0 [4, 7, 1, 13, 21, 37] (by decide))
  have Z271 := (m.upC 5 1 [7, 13] (by decide))
  have Z272 := (m.upC 5 1 [7, 21] (by decide))
  have Z273 := (m.upC 5 1 [7, 37] (by decide))
  have Z274 := (m.upC 5 1 [1, 13] (by decide))
  have Z275 := (m.upC 5 1 [1, 21] (by decide))
  have Z277 := (m.upC 5 1 [13, 21] (by decide))
  have Z278 := (m.upC 5 1 [13, 37] (by decide))
  have Z279 := (m.upC 5 1 [21, 37] (by decide))
  have Z280 := (m.lowC 5 1 [4, 7, 1, 13, 21, 37] (by decide))
  have Z281 := (m.pinC 6 0 (by decide))
  have Z282 := (m.pinC 6 1 (by decide))
  have Z285 := (m.upC 6 0 [7, 14] (by decide))
  have Z286 := (m.upC 6 0 [7, 22] (by decide))
  have Z287 := (m.upC 6 0 [7, 38] (by decide))
  have Z293 := (m.upC 6 0 [2, 22] (by decide))
  have Z294 := (m.upC 6 0 [2, 38] (by decide))
  have Z295 := (m.upC 6 0 [14, 22] (by decide))
  have Z296 := (m.upC 6 0 [14, 38] (by decide))
  have Z298 := (m.lowC 6 0 [7, 4, 2, 14, 22, 38] (by decide))
  have Z301 := (m.upC 6 1 [7, 14] (by decide))
  have Z302 := (m.upC 6 1 [7, 22] (by decide))
  have Z303 := (m.upC 6 1 [7, 38] (by decide))
  have Z308 := (m.upC 6 1 [2, 14] (by decide))
  have Z309 := (m.upC 6 1 [2, 22] (by decide))
  have Z310 := (m.upC 6 1 [2, 38] (by decide))
  have Z311 := (m.upC 6 1 [14, 22] (by decide))
  have Z312 := (m.upC 6 1 [14, 38] (by decide))
  have Z313 := (m.upC 6 1 [22, 38] (by decide))
  have Z314 := (m.lowC 6 1 [7, 4, 2, 14, 22, 38] (by decide))
  have Z315 := (m.sepC 7 (by decide))
  have Z316 := (m.upC 7 0 [6, 5, 3] (by decide))
  have Z317 := (m.upC 7 0 [6, 5, 15] (by decide))
  have Z318 := (m.upC 7 0 [6, 5, 23] (by decide))
  have Z319 := (m.upC 7 0 [6, 5, 39] (by decide))
  have Z342 := (m.upC 7 1 [6, 5, 3] (by decide))
  have Z343 := (m.upC 7 1 [6, 5, 15] (by decide))
  have Z344 := (m.upC 7 1 [6, 5, 23] (by decide))
  have Z345 := (m.upC 7 1 [6, 5, 39] (by decide))
  have Z368 := (m.sepC 8 (by decide))
  have Z370 := (m.upC 8 0 [9, 10, 0] (by decide))
  have Z373 := (m.upC 8 0 [9, 12, 0] (by decide))
  have Z376 := (m.upC 8 0 [9, 0, 24] (by decide))
  have Z379 := (m.upC 8 0 [10, 12, 0] (by decide))
  have Z382 := (m.upC 8 0 [10, 0, 24] (by decide))
  have Z383 := (m.upC 8 0 [10, 0, 40] (by decide))
  have Z385 := (m.upC 8 0 [12, 0, 24] (by decide))
  have Z386 := (m.upC 8 0 [12, 0, 40] (by decide))
  have Z396 := (m.upC 8 1 [9, 10, 0] (by decide))
  have Z399 := (m.upC 8 1 [9, 12, 0] (by decide))
  have Z405 := (m.upC 8 1 [10, 12, 0] (by decide))
  have Z417 := (m.lowC 8 1 [9, 10, 12, 24, 40] (by decide))
  have Z421 := (m.sepC 9 (by decide))
  have Z424 := (m.upC 9 0 [8, 11, 25] (by decide))
  have Z425 := (m.upC 9 0 [8, 11, 41] (by decide))
  have Z431 := (m.upC 9 0 [8, 25, 41] (by decide))
  have Z433 := (m.upC 9 0 [11, 13, 25] (by decide))
  have Z434 := (m.upC 9 0 [11, 13, 41] (by decide))
  have Z437 := (m.upC 9 0 [11, 25, 41] (by decide))
  have Z440 := (m.upC 9 0 [13, 25, 41] (by decide))
  have Z442 := (m.lowC 9 0 [8, 11, 13, 1, 25] (by decide))
  have Z443 := (m.lowC 9 0 [8, 11, 13, 1, 41] (by decide))
  have Z450 := (m.upC 9 1 [8, 11, 25] (by decide))
  have Z451 := (m.upC 9 1 [8, 11, 41] (by decide))
  have Z453 := (m.upC 9 1 [8, 13, 25] (by decide))
  have Z454 := (m.upC 9 1 [8, 13, 41] (by decide))
  have Z457 := (m.upC 9 1 [8, 25, 41] (by decide))
  have Z459 := (m.upC 9 1 [11, 13, 25] (by decide))
  have Z460 := (m.upC 9 1 [11, 13, 41] (by decide))
  have Z463 := (m.upC 9 1 [11, 25, 41] (by decide))
  have Z466 := (m.upC 9 1 [13, 25, 41] (by decide))
  have Z468 := (m.lowC 9 1 [8, 11, 13, 1, 25] (by decide))
  have Z469 := (m.lowC 9 1 [8, 11, 13, 1, 41] (by decide))
  have Z472 := (m.lowC 9 1 [8, 13, 1, 25, 41] (by decide))
  have Z473 := (m.lowC 9 1 [11, 13, 1, 25, 41] (by decide))
  have Z474 := (m.sepC 10 (by decide))
  have Z477 := (m.upC 10 0 [11, 8, 26] (by decide))
  have Z478 := (m.upC 10 0 [11, 8, 42] (by decide))
  have Z480 := (m.upC 10 0 [11, 14, 26] (by decide))
  have Z481 := (m.upC 10 0 [11, 14, 42] (by decide))
  have Z484 := (m.upC 10 0 [11, 26, 42] (by decide))
  have Z490 := (m.upC 10 0 [8, 26, 42] (by decide))
  have Z493 := (m.upC 10 0 [14, 26, 42] (by decide))
  have Z495 := (m.lowC 10 0 [11, 8, 14, 2, 26] (by decide))
  have Z496 := (m.lowC 10 0 [11, 8, 14, 2, 42] (by decide))
  have Z500 := (m.lowC 10 0 [8, 14, 2, 26, 42] (by decide))
  have Z501 := (m.upC 10 1 [11, 8, 14] (by decide))
  have Z503 := (m.upC 10 1 [11, 8, 26] (by decide))
  have Z504 := (m.upC 10 1 [11, 8, 42] (by decide))
  have Z506 := (m.upC 10 1 [11, 14, 26] (by decide))
  have Z507 := (m.upC 10 1 [11, 14, 42] (by decide))
  have Z510 := (m.upC 10 1 [11, 26, 42] (by decide))
  have Z512 := (m.upC 10 1 [8, 14, 26] (by decide))
  have Z513 := (m.upC 10 1 [8, 14, 42] (by decide))
  have Z516 := (m.upC 10 1 [8, 26, 42] (by decide))
  have Z519 := (m.upC 10 1 [14, 26, 42] (by decide))
  have Z521 := (m.lowC 10 1 [11, 8, 14, 2, 26] (by decide))
  have Z522 := (m.lowC 10 1 [11, 8, 14, 2, 42] (by decide))
  have Z526 := (m.lowC 10 1 [8, 14, 2, 26, 42] (by decide))
  have Z527 := (m.sepC 11 (by decide))
  have Z528 := (m.upC 11 0 [10, 9, 15] (by decide))
  have Z530 := (m.upC 11 0 [10, 9, 27] (by decide))
  have Z532 := (m.upC 11 0 [10, 15, 3] (by decide))
  have Z533 := (m.upC 11 0 [10, 15, 27] (by decide))
  have Z549 := (m.lowC 11 0 [10, 9, 15, 3, 43] (by decide))
  have Z550 := (m.lowC 11 0 [10, 9, 15, 27, 43] (by decide))
  have Z551 := (m.lowC 11 0 [10, 9, 3, 27, 43] (by decide))
  have Z552 := (m.lowC 11 0 [10, 15, 3, 27, 43] (by decide))
  have Z553 := (m.lowC 11 0 [9, 15, 3, 27, 43] (by decide))
  have Z554 := (m.upC 11 1 [10, 9, 15] (by decide))
  have Z556 := (m.upC 11 1 [10, 9, 27] (by decide))
  have Z557 := (m.upC 11 1 [10, 9, 43] (by decide))
  have Z560 := (m.upC 11 1 [10, 15, 43] (by decide))
  have Z568 := (m.upC 11 1 [9, 3, 43] (by decide))
  have Z570 := (m.upC 11 1 [15, 3, 27] (by decide))
  have Z574 := (m.lowC 11 1 [10, 9, 15, 3, 27] (by decide))
  have Z575 := (m.lowC 11 1 [10, 9, 15, 3, 43] (by decide))
  have Z577 := (m.lowC 11 1 [10, 9, 3, 27, 43] (by decide))
  have Z578 := (m.lowC 11 1 [10, 15, 3, 27, 43] (by decide))
  have Z579 := (m.lowC 11 1 [9, 15, 3, 27, 43] (by decide))
  have Z580 := (m.sepC 12 (by decide))
  have Z590 := (m.upC 12 0 [13, 28, 44] (by decide))
  have Z596 := (m.upC 12 0 [14, 28, 44] (by decide))
  have Z599 := (m.upC 12 0 [8, 28, 44] (by decide))
  have Z601 := (m.lowC 12 0 [13, 14, 8, 4, 28] (by decide))
  have Z602 := (m.lowC 12 0 [13, 14, 8, 4, 44] (by decide))
  have Z607 := (m.upC 12 1 [13, 14, 8] (by decide))
  have Z609 := (m.upC 12 1 [13, 14, 28] (by decide))
  have Z610 := (m.upC 12 1 [13, 14, 44] (by decide))
  have Z612 := (m.upC 12 1 [13, 8, 28] (by decide))
  have Z613 := (m.upC 12 1 [13, 8, 44] (by decide))
  have Z618 := (m.upC 12 1 [14, 8, 28] (by decide))
  have Z619 := (m.upC 12 1 [14, 8, 44] (by decide))
  have Z627 := (m.lowC 12 1 [13, 14, 8, 4, 28] (by decide))
  have Z628 := (m.lowC 12 1 [13, 14, 8, 4, 44] (by decide))
  have Z630 := (m.lowC 12 1 [13, 14, 4, 28, 44] (by decide))
  have Z633 := (m.sepC 13 (by decide))
  have Z635 := (m.upC 13 0 [12, 15, 5] (by decide))
  have Z638 := (m.upC 13 0 [12, 9, 5] (by decide))
  have Z641 := (m.upC 13 0 [12, 5, 29] (by decide))
  have Z644 := (m.upC 13 0 [15, 9, 5] (by decide))
  have Z647 := (m.upC 13 0 [15, 5, 29] (by decide))
  have Z650 := (m.upC 13 0 [9, 5, 29] (by decide))
  have Z661 := (m.upC 13 1 [12, 15, 5] (by decide))
  have Z664 := (m.upC 13 1 [12, 9, 5] (by decide))
  have Z667 := (m.upC 13 1 [12, 5, 29] (by decide))
  have Z668 := (m.upC 13 1 [12, 5, 45] (by decide))
  have Z670 := (m.upC 13 1 [15, 9, 5] (by decide))
  have Z673 := (m.upC 13 1 [15, 5, 29] (by decide))
  have Z674 := (m.upC 13 1 [15, 5, 45] (by decide))
  have Z676 := (m.upC 13 1 [9, 5, 29] (by decide))
  have Z677 := (m.upC 13 1 [9, 5, 45] (by decide))
  have Z679 := (m.upC 13 1 [5, 29, 45] (by decide))
  have Z682 := (m.lowC 13 1 [12, 15, 9, 29, 45] (by decide))
  have Z686 := (m.sepC 14 (by decide))
  have Z688 := (m.upC 14 0 [15, 12, 6] (by decide))
  have Z691 := (m.upC 14 0 [15, 10, 6] (by decide))
  have Z694 := (m.upC 14 0 [15, 6, 30] (by decide))
  have Z695 := (m.upC 14 0 [15, 6, 46] (by decide))
  have Z697 := (m.upC 14 0 [12, 10, 6] (by decide))
  have Z700 := (m.upC 14 0 [12, 6, 30] (by decide))
  have Z701 := (m.upC 14 0 [12, 6, 46] (by decide))
  have Z703 := (m.upC 14 0 [10, 6, 30] (by decide))
  have Z704 := (m.upC 14 0 [10, 6, 46] (by decide))
  have Z706 := (m.upC 14 0 [6, 30, 46] (by decide))
  have Z714 := (m.upC 14 1 [15, 12, 6] (by decide))
  have Z717 := (m.upC 14 1 [15, 10, 6] (by decide))
  have Z720 := (m.upC 14 1 [15, 6, 30] (by decide))
  have Z721 := (m.upC 14 1 [15, 6, 46] (by decide))
  have Z723 := (m.upC 14 1 [12, 10, 6] (by decide))
  have Z726 := (m.upC 14 1 [12, 6, 30] (by decide))
  have Z727 := (m.upC 14 1 [12, 6, 46] (by decide))
  have Z729 := (m.upC 14 1 [10, 6, 30] (by decide))
  have Z730 := (m.upC 14 1 [10, 6, 46] (by decide))
  have Z732 := (m.upC 14 1 [6, 30, 46] (by decide))
  have Z735 := (m.lowC 14 1 [15, 12, 10, 30, 46] (by decide))
  have Z739 := (m.sepC 15 (by decide))
  have Z745 := (m.upC 15 0 [14, 11, 31] (by decide))
  have Z746 := (m.upC 15 0 [14, 11, 47] (by decide))
  have Z749 := (m.upC 15 0 [14, 31, 47] (by decide))
  have Z751 := (m.upC 15 0 [13, 11, 31] (by decide))
  have Z752 := (m.upC 15 0 [13, 11, 47] (by decide))
  have Z755 := (m.upC 15 0 [13, 31, 47] (by decide))
  have Z758 := (m.upC 15 0 [11, 31, 47] (by decide))
  have Z761 := (m.lowC 15 0 [14, 13, 11, 7, 47] (by decide))
  have Z769 := (m.upC 15 1 [14, 13, 47] (by decide))
  have Z772 := (m.upC 15 1 [14, 11, 47] (by decide))
  have Z778 := (m.upC 15 1 [13, 11, 47] (by decide))
  have Z786 := (m.lowC 15 1 [14, 13, 11, 7, 31] (by decide))
  have Z789 := (m.lowC 15 1 [14, 13, 7, 31, 47] (by decide))
  have Z790 := (m.lowC 15 1 [14, 11, 7, 31, 47] (by decide))
  have Z791 := (m.lowC 15 1 [13, 11, 7, 31, 47] (by decide))
  have Z795 := (m.upC 16 0 [17, 18, 0] (by decide))
  have Z798 := (m.upC 16 0 [17, 20, 0] (by decide))
  have Z800 := (m.upC 16 0 [17, 24, 0] (by decide))
  have Z804 := (m.upC 16 0 [18, 20, 0] (by decide))
  have Z806 := (m.upC 16 0 [18, 24, 0] (by decide))
  have Z808 := (m.upC 16 0 [18, 0, 48] (by decide))
  have Z809 := (m.upC 16 0 [20, 24, 0] (by decide))
  have Z811 := (m.upC 16 0 [20, 0, 48] (by decide))
  have Z821 := (m.upC 16 1 [17, 18, 0] (by decide))
  have Z824 := (m.upC 16 1 [17, 20, 0] (by decide))
  have Z830 := (m.upC 16 1 [18, 20, 0] (by decide))
  have Z840 := (m.lowC 16 1 [17, 18, 20, 24, 48] (by decide))
  have Z845 := (m.sepC 17 (by decide))
  have Z854 := (m.upC 17 0 [16, 25, 49] (by decide))
  have Z863 := (m.upC 17 0 [21, 25, 49] (by decide))
  have Z866 := (m.lowC 17 0 [16, 19, 21, 25, 1] (by decide))
  have Z868 := (m.lowC 17 0 [16, 19, 21, 1, 49] (by decide))
  have Z872 := (m.upC 17 1 [16, 19, 21] (by decide))
  have Z873 := (m.upC 17 1 [16, 19, 25] (by decide))
  have Z875 := (m.upC 17 1 [16, 19, 49] (by decide))
  have Z876 := (m.upC 17 1 [16, 21, 25] (by decide))
  have Z878 := (m.upC 17 1 [16, 21, 49] (by decide))
  have Z880 := (m.upC 17 1 [16, 25, 49] (by decide))
  have Z882 := (m.upC 17 1 [19, 21, 25] (by decide))
  have Z884 := (m.upC 17 1 [19, 21, 49] (by decide))
  have Z886 := (m.upC 17 1 [19, 25, 49] (by decide))
  have Z889 := (m.upC 17 1 [21, 25, 49] (by decide))
  have Z896 := (m.lowC 17 1 [16, 21, 25, 1, 49] (by decide))
  have Z898 := (m.sepC 18 (by decide))
  have Z911 := (m.upC 18 0 [16, 22, 50] (by decide))
  have Z913 := (m.upC 18 0 [16, 26, 50] (by decide))
  have Z916 := (m.upC 18 0 [22, 26, 50] (by decide))
  have Z919 := (m.lowC 18 0 [19, 16, 22, 26, 2] (by decide))
  have Z921 := (m.lowC 18 0 [19, 16, 22, 2, 50] (by decide))
  have Z925 := (m.upC 18 1 [19, 16, 22] (by decide))
  have Z926 := (m.upC 18 1 [19, 16, 26] (by decide))
  have Z928 := (m.upC 18 1 [19, 16, 50] (by decide))
  have Z929 := (m.upC 18 1 [19, 22, 26] (by decide))
  have Z931 := (m.upC 18 1 [19, 22, 50] (by decide))
  have Z933 := (m.upC 18 1 [19, 26, 50] (by decide))
  have Z935 := (m.upC 18 1 [16, 22, 26] (by decide))
  have Z937 := (m.upC 18 1 [16, 22, 50] (by decide))
  have Z939 := (m.upC 18 1 [16, 26, 50] (by decide))
  have Z942 := (m.upC 18 1 [22, 26, 50] (by decide))
  have Z950 := (m.lowC 18 1 [16, 22, 26, 2, 50] (by decide))
  have Z951 := (m.sepC 19 (by decide))
  have Z978 := (m.upC 19 1 [18, 17, 23] (by decide))
  have Z979 := (m.upC 19 1 [18, 17, 27] (by decide))
  have Z980 := (m.upC 19 1 [18, 17, 3] (by decide))
  have Z981 := (m.upC 19 1 [18, 17, 51] (by decide))
  have Z982 := (m.upC 19 1 [18, 23, 27] (by decide))
  have Z985 := (m.upC 19 1 [18, 27, 3] (by decide))
  have Z986 := (m.upC 19 1 [18, 27, 51] (by decide))
  have Z987 := (m.upC 19 1 [18, 3, 51] (by decide))
  have Z988 := (m.upC 19 1 [17, 23, 27] (by decide))
  have Z989 := (m.upC 19 1 [17, 23, 3] (by decide))
  have Z993 := (m.upC 19 1 [17, 3, 51] (by decide))
  have Z994 := (m.upC 19 1 [23, 27, 3] (by decide))
  have Z998 := (m.lowC 19 1 [18, 17, 23, 27, 3] (by decide))
  have Z999 := (m.lowC 19 1 [18, 17, 23, 27, 51] (by decide))
  have Z1000 := (m.lowC 19 1 [18, 17, 23, 3, 51] (by decide))
  have Z1001 := (m.lowC 19 1 [18, 17, 27, 3, 51] (by decide))
  have Z1002 := (m.lowC 19 1 [18, 23, 27, 3, 51] (by decide))
  have Z1003 := (m.lowC 19 1 [17, 23, 27, 3, 51] (by decide))
  have Z1004 := (m.sepC 20 (by decide))
  have Z1006 := (m.upC 20 0 [21, 22, 28] (by decide))
  have Z1027 := (m.lowC 20 0 [21, 22, 16, 4, 52] (by decide))
  have Z1031 := (m.upC 20 1 [21, 22, 16] (by decide))
  have Z1032 := (m.upC 20 1 [21, 22, 28] (by decide))
  have Z1035 := (m.upC 20 1 [21, 16, 28] (by decide))
  have Z1037 := (m.upC 20 1 [21, 16, 52] (by decide))
  have Z1041 := (m.upC 20 1 [22, 16, 28] (by decide))
  have Z1043 := (m.upC 20 1 [22, 16, 52] (by decide))
  have Z1048 := (m.upC 20 1 [16, 28, 52] (by decide))
  have Z1051 := (m.lowC 20 1 [21, 22, 16, 28, 4] (by decide))
  have Z1053 := (m.lowC 20 1 [21, 22, 16, 4, 52] (by decide))
  have Z1056 := (m.lowC 20 1 [22, 16, 28, 4, 52] (by decide))
  have Z1057 := (m.sepC 21 (by decide))
  have Z1060 := (m.upC 21 0 [20, 23, 5] (by decide))
  have Z1063 := (m.upC 21 0 [20, 17, 5] (by decide))
  have Z1065 := (m.upC 21 0 [20, 29, 5] (by decide))
  have Z1067 := (m.upC 21 0 [20, 5, 53] (by decide))
  have Z1069 := (m.upC 21 0 [23, 17, 5] (by decide))
  have Z1071 := (m.upC 21 0 [23, 29, 5] (by decide))
  have Z1073 := (m.upC 21 0 [23, 5, 53] (by decide))
  have Z1074 := (m.upC 21 0 [17, 29, 5] (by decide))
  have Z1076 := (m.upC 21 0 [17, 5, 53] (by decide))
  have Z1077 := (m.upC 21 0 [29, 5, 53] (by decide))
  have Z1086 := (m.upC 21 1 [20, 23, 5] (by decide))
  have Z1089 := (m.upC 21 1 [20, 17, 5] (by decide))
  have Z1091 := (m.upC 21 1 [20, 29, 5] (by decide))
  have Z1093 := (m.upC 21 1 [20, 5, 53] (by decide))
  have Z1095 := (m.upC 21 1 [23, 17, 5] (by decide))
  have Z1097 := (m.upC 21 1 [23, 29, 5] (by decide))
  have Z1099 := (m.upC 21 1 [23, 5, 53] (by decide))
  have Z1100 := (m.upC 21 1 [17, 29, 5] (by decide))
  have Z1102 := (m.upC 21 1 [17, 5, 53] (by decide))
  have Z1103 := (m.upC 21 1 [29, 5, 53] (by decide))
  have Z1105 := (m.lowC 21 1 [20, 23, 17, 29, 53] (by decide))
  have Z1110 := (m.sepC 22 (by decide))
  have Z1113 := (m.upC 22 0 [23, 20, 6] (by decide))
  have Z1116 := (m.upC 22 0 [23, 18, 6] (by decide))
  have Z1118 := (m.upC 22 0 [23, 30, 6] (by decide))
  have Z1120 := (m.upC 22 0 [23, 6, 54] (by decide))
  have Z1122 := (m.upC 22 0 [20, 18, 6] (by decide))
  have Z1124 := (m.upC 22 0 [20, 30, 6] (by decide))
  have Z1126 := (m.upC 22 0 [20, 6, 54] (by decide))
  have Z1127 := (m.upC 22 0 [18, 30, 6] (by decide))
  have Z1129 := (m.upC 22 0 [18, 6, 54] (by decide))
  have Z1130 := (m.upC 22 0 [30, 6, 54] (by decide))
  have Z1132 := (m.lowC 22 0 [23, 20, 18, 30, 54] (by decide))
  have Z1139 := (m.upC 22 1 [23, 20, 6] (by decide))
  have Z1142 := (m.upC 22 1 [23, 18, 6] (by decide))
  have Z1144 := (m.upC 22 1 [23, 30, 6] (by decide))
  have Z1146 := (m.upC 22 1 [23, 6, 54] (by decide))
  have Z1148 := (m.upC 22 1 [20, 18, 6] (by decide))
  have Z1150 := (m.upC 22 1 [20, 30, 6] (by decide))
  have Z1152 := (m.upC 22 1 [20, 6, 54] (by decide))
  have Z1153 := (m.upC 22 1 [18, 30, 6] (by decide))
  have Z1155 := (m.upC 22 1 [18, 6, 54] (by decide))
  have Z1156 := (m.upC 22 1 [30, 6, 54] (by decide))
  have Z1158 := (m.lowC 22 1 [23, 20, 18, 30, 54] (by decide))
  have Z1163 := (m.sepC 23 (by decide))
  have Z1172 := (m.upC 23 0 [22, 31, 55] (by decide))
  have Z1178 := (m.upC 23 0 [21, 31, 55] (by decide))
  have Z1186 := (m.lowC 23 0 [22, 21, 19, 7, 55] (by decide))
  have Z1193 := (m.upC 23 1 [22, 21, 55] (by decide))
  have Z1196 := (m.upC 23 1 [22, 19, 55] (by decide))
  have Z1202 := (m.upC 23 1 [21, 19, 55] (by decide))
  have Z1213 := (m.lowC 23 1 [22, 21, 31, 7, 55] (by decide))
  have Z1220 := (m.upC 24 0 [25, 26, 56] (by decide))
  have Z1223 := (m.upC 24 0 [25, 28, 56] (by decide))
  have Z1225 := (m.upC 24 0 [25, 16, 56] (by decide))
  have Z1226 := (m.upC 24 0 [25, 8, 56] (by decide))
  have Z1229 := (m.upC 24 0 [26, 28, 56] (by decide))
  have Z1231 := (m.upC 24 0 [26, 16, 56] (by decide))
  have Z1232 := (m.upC 24 0 [26, 8, 56] (by decide))
  have Z1234 := (m.upC 24 0 [28, 16, 56] (by decide))
  have Z1235 := (m.upC 24 0 [28, 8, 56] (by decide))
  have Z1269 := (m.sepC 25 (by decide))
  have Z1271 := (m.upC 25 0 [24, 27, 17] (by decide))
  have Z1274 := (m.upC 25 0 [24, 29, 17] (by decide))
  have Z1275 := (m.upC 25 0 [24, 29, 9] (by decide))
  have Z1277 := (m.upC 25 0 [24, 17, 9] (by decide))
  have Z1281 := (m.upC 25 0 [27, 29, 9] (by decide))
  have Z1283 := (m.upC 25 0 [27, 17, 9] (by decide))
  have Z1286 := (m.upC 25 0 [29, 17, 9] (by decide))
  have Z1291 := (m.lowC 25 0 [24, 27, 29, 17, 57] (by decide))
  have Z1292 := (m.lowC 25 0 [24, 27, 29, 9, 57] (by decide))
  have Z1293 := (m.lowC 25 0 [24, 27, 17, 9, 57] (by decide))
  have Z1294 := (m.lowC 25 0 [24, 29, 17, 9, 57] (by decide))
  have Z1295 := (m.lowC 25 0 [27, 29, 17, 9, 57] (by decide))
  have Z1306 := (m.upC 25 1 [27, 29, 17] (by decide))
  have Z1309 := (m.upC 25 1 [27, 17, 9] (by decide))
  have Z1312 := (m.upC 25 1 [29, 17, 9] (by decide))
  have Z1316 := (m.lowC 25 1 [24, 27, 29, 17, 9] (by decide))
  have Z1317 := (m.lowC 25 1 [24, 27, 29, 17, 57] (by decide))
  have Z1318 := (m.lowC 25 1 [24, 27, 29, 9, 57] (by decide))
  have Z1319 := (m.lowC 25 1 [24, 27, 17, 9, 57] (by decide))
  have Z1320 := (m.lowC 25 1 [24, 29, 17, 9, 57] (by decide))
  have Z1321 := (m.lowC 25 1 [27, 29, 17, 9, 57] (by decide))
  have Z1322 := (m.sepC 26 (by decide))
  have Z1325 := (m.upC 26 0 [27, 24, 10] (by decide))
  have Z1330 := (m.upC 26 0 [27, 18, 10] (by decide))
  have Z1334 := (m.upC 26 0 [24, 30, 10] (by decide))
  have Z1336 := (m.upC 26 0 [24, 18, 10] (by decide))
  have Z1339 := (m.upC 26 0 [30, 18, 10] (by decide))
  have Z1344 := (m.lowC 26 0 [27, 24, 30, 18, 58] (by decide))
  have Z1345 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1346 := (m.lowC 26 0 [27, 24, 18, 10, 58] (by decide))
  have Z1347 := (m.lowC 26 0 [27, 30, 18, 10, 58] (by decide))
  have Z1348 := (m.lowC 26 0 [24, 30, 18, 10, 58] (by decide))
  have Z1354 := (m.upC 26 1 [27, 30, 10] (by decide))
  have Z1356 := (m.upC 26 1 [27, 18, 10] (by decide))
  have Z1365 := (m.upC 26 1 [30, 18, 10] (by decide))
  have Z1370 := (m.lowC 26 1 [27, 24, 30, 18, 58] (by decide))
  have Z1371 := (m.lowC 26 1 [27, 24, 30, 10, 58] (by decide))
  have Z1372 := (m.lowC 26 1 [27, 24, 18, 10, 58] (by decide))
  have Z1373 := (m.lowC 26 1 [27, 30, 18, 10, 58] (by decide))
  have Z1374 := (m.lowC 26 1 [24, 30, 18, 10, 58] (by decide))
  have Z1375 := (m.sepC 27 (by decide))
  have Z1376 := (m.upC 27 0 [26, 25, 31] (by decide))
  have Z1378 := (m.upC 27 0 [26, 25, 11] (by decide))
  have Z1379 := (m.upC 27 0 [26, 25, 59] (by decide))
  have Z1381 := (m.upC 27 0 [26, 31, 11] (by decide))
  have Z1382 := (m.upC 27 0 [26, 31, 59] (by decide))
  have Z1385 := (m.upC 27 0 [26, 11, 59] (by decide))
  have Z1387 := (m.upC 27 0 [25, 31, 11] (by decide))
  have Z1388 := (m.upC 27 0 [25, 31, 59] (by decide))
  have Z1391 := (m.upC 27 0 [25, 11, 59] (by decide))
  have Z1394 := (m.upC 27 0 [31, 11, 59] (by decide))
  have Z1403 := (m.upC 27 1 [26, 25, 19] (by decide))
  have Z1404 := (m.upC 27 1 [26, 25, 11] (by decide))
  have Z1405 := (m.upC 27 1 [26, 25, 59] (by decide))
  have Z1409 := (m.upC 27 1 [26, 19, 11] (by decide))
  have Z1410 := (m.upC 27 1 [26, 19, 59] (by decide))
  have Z1411 := (m.upC 27 1 [26, 11, 59] (by decide))
  have Z1415 := (m.upC 27 1 [25, 19, 11] (by decide))
  have Z1416 := (m.upC 27 1 [25, 19, 59] (by decide))
  have Z1417 := (m.upC 27 1 [25, 11, 59] (by decide))
  have Z1421 := (m.upC 27 1 [19, 11, 59] (by decide))
  have Z1424 := (m.lowC 27 1 [26, 25, 31, 11, 59] (by decide))
  have Z1428 := (m.sepC 28 (by decide))
  have Z1431 := (m.upC 28 0 [29, 30, 12] (by decide))
  have Z1450 := (m.lowC 28 0 [29, 30, 24, 20, 60] (by decide))
  have Z1451 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
  have Z1452 := (m.lowC 28 0 [29, 30, 20, 12, 60] (by decide))
  have Z1453 := (m.lowC 28 0 [29, 24, 20, 12, 60] (by decide))
  have Z1454 := (m.lowC 28 0 [30, 24, 20, 12, 60] (by decide))
  have Z1475 := (m.lowC 28 1 [29, 30, 24, 20, 12] (by decide))
  have Z1481 := (m.sepC 29 (by decide))
  have Z1482 := (m.upC 29 0 [28, 31, 25] (by decide))
  have Z1483 := (m.upC 29 0 [28, 31, 21] (by decide))
  have Z1484 := (m.upC 29 0 [28, 31, 13] (by decide))
  have Z1485 := (m.upC 29 0 [28, 31, 61] (by decide))
  have Z1487 := (m.upC 29 0 [28, 25, 13] (by decide))
  have Z1488 := (m.upC 29 0 [28, 25, 61] (by decide))
  have Z1490 := (m.upC 29 0 [28, 21, 61] (by decide))
  have Z1491 := (m.upC 29 0 [28, 13, 61] (by decide))
  have Z1492 := (m.upC 29 0 [31, 25, 21] (by decide))
  have Z1493 := (m.upC 29 0 [31, 25, 13] (by decide))
  have Z1494 := (m.upC 29 0 [31, 25, 61] (by decide))
  have Z1496 := (m.upC 29 0 [31, 21, 61] (by decide))
  have Z1497 := (m.upC 29 0 [31, 13, 61] (by decide))
  have Z1499 := (m.upC 29 0 [25, 21, 61] (by decide))
  have Z1500 := (m.upC 29 0 [25, 13, 61] (by decide))
  have Z1506 := (m.lowC 29 0 [28, 25, 21, 13, 61] (by decide))
  have Z1512 := (m.upC 29 1 [28, 25, 21] (by decide))
  have Z1513 := (m.upC 29 1 [28, 25, 13] (by decide))
  have Z1514 := (m.upC 29 1 [28, 25, 61] (by decide))
  have Z1525 := (m.upC 29 1 [25, 21, 61] (by decide))
  have Z1526 := (m.upC 29 1 [25, 13, 61] (by decide))
  have Z1528 := (m.lowC 29 1 [28, 31, 25, 21, 13] (by decide))
  have Z1529 := (m.lowC 29 1 [28, 31, 25, 21, 61] (by decide))
  have Z1530 := (m.lowC 29 1 [28, 31, 25, 13, 61] (by decide))
  have Z1531 := (m.lowC 29 1 [28, 31, 21, 13, 61] (by decide))
  have Z1533 := (m.lowC 29 1 [31, 25, 21, 13, 61] (by decide))
  have Z1534 := (m.sepC 30 (by decide))
  have Z1535 := (m.upC 30 0 [31, 28, 26] (by decide))
  have Z1537 := (m.upC 30 0 [31, 28, 14] (by decide))
  have Z1538 := (m.upC 30 0 [31, 28, 62] (by decide))
  have Z1539 := (m.upC 30 0 [31, 26, 22] (by decide))
  have Z1540 := (m.upC 30 0 [31, 26, 14] (by decide))
  have Z1541 := (m.upC 30 0 [31, 26, 62] (by decide))
  have Z1543 := (m.upC 30 0 [31, 22, 62] (by decide))
  have Z1544 := (m.upC 30 0 [31, 14, 62] (by decide))
  have Z1547 := (m.upC 30 0 [28, 26, 62] (by decide))
  have Z1549 := (m.upC 30 0 [28, 22, 62] (by decide))
  have Z1550 := (m.upC 30 0 [28, 14, 62] (by decide))
  have Z1552 := (m.upC 30 0 [26, 22, 62] (by decide))
  have Z1553 := (m.upC 30 0 [26, 14, 62] (by decide))
  have Z1571 := (m.upC 30 1 [28, 26, 22] (by decide))
  have Z1572 := (m.upC 30 1 [28, 26, 14] (by decide))
  have Z1582 := (m.lowC 30 1 [31, 28, 26, 22, 62] (by decide))
  have Z1583 := (m.lowC 30 1 [31, 28, 26, 14, 62] (by decide))
  have Z1584 := (m.lowC 30 1 [31, 28, 22, 14, 62] (by decide))
  have Z1585 := (m.lowC 30 1 [31, 26, 22, 14, 62] (by decide))
  have Z1586 := (m.lowC 30 1 [28, 26, 22, 14, 62] (by decide))
  have Z1588 := (m.upC 31 0 [30, 29, 27] (by decide))
  have Z1589 := (m.upC 31 0 [30, 29, 23] (by decide))
  have Z1590 := (m.upC 31 0 [30, 29, 15] (by decide))
  have Z1592 := (m.upC 31 0 [30, 27, 23] (by decide))
  have Z1593 := (m.upC 31 0 [30, 27, 15] (by decide))
  have Z1595 := (m.upC 31 0 [30, 23, 15] (by decide))
  have Z1599 := (m.upC 31 0 [29, 27, 15] (by decide))
  have Z1601 := (m.upC 31 0 [29, 23, 15] (by decide))
  have Z1608 := (m.lowC 31 0 [30, 29, 27, 23, 15] (by decide))
  have Z1609 := (m.lowC 31 0 [30, 29, 27, 23, 63] (by decide))
  have Z1610 := (m.lowC 31 0 [30, 29, 27, 15, 63] (by decide))
  have Z1611 := (m.lowC 31 0 [30, 29, 23, 15, 63] (by decide))
  have Z1612 := (m.lowC 31 0 [30, 27, 23, 15, 63] (by decide))
  have Z1613 := (m.lowC 31 0 [29, 27, 23, 15, 63] (by decide))
  have Z1644 := (m.upC 32 0 [33, 34, 0] (by decide))
  have Z1647 := (m.upC 32 0 [33, 36, 0] (by decide))
  have Z1649 := (m.upC 32 0 [33, 40, 0] (by decide))
  have Z1650 := (m.upC 32 0 [33, 48, 0] (by decide))
  have Z1653 := (m.upC 32 0 [34, 36, 0] (by decide))
  have Z1655 := (m.upC 32 0 [34, 40, 0] (by decide))
  have Z1656 := (m.upC 32 0 [34, 48, 0] (by decide))
  have Z1659 := (m.upC 32 0 [36, 48, 0] (by decide))
  have Z1661 := (m.lowC 32 0 [33, 34, 36, 40, 48] (by decide))
  have Z1670 := (m.upC 32 1 [33, 34, 0] (by decide))
  have Z1673 := (m.upC 32 1 [33, 36, 0] (by decide))
  have Z1679 := (m.upC 32 1 [34, 36, 0] (by decide))
  have Z1687 := (m.lowC 32 1 [33, 34, 36, 40, 48] (by decide))
  have Z1693 := (m.sepC 33 (by decide))
  have Z1695 := (m.upC 33 0 [32, 35, 41] (by decide))
  have Z1696 := (m.upC 33 0 [32, 35, 49] (by decide))
  have Z1698 := (m.upC 33 0 [32, 37, 41] (by decide))
  have Z1699 := (m.upC 33 0 [32, 37, 49] (by decide))
  have Z1701 := (m.upC 33 0 [32, 41, 49] (by decide))
  have Z1704 := (m.upC 33 0 [35, 37, 41] (by decide))
  have Z1705 := (m.upC 33 0 [35, 37, 49] (by decide))
  have Z1707 := (m.upC 33 0 [35, 41, 49] (by decide))
  have Z1710 := (m.upC 33 0 [37, 41, 49] (by decide))
  have Z1716 := (m.lowC 33 0 [32, 35, 37, 49, 1] (by decide))
  have Z1720 := (m.upC 33 1 [32, 35, 37] (by decide))
  have Z1721 := (m.upC 33 1 [32, 35, 41] (by decide))
  have Z1722 := (m.upC 33 1 [32, 35, 49] (by decide))
  have Z1724 := (m.upC 33 1 [32, 37, 41] (by decide))
  have Z1727 := (m.upC 33 1 [32, 41, 49] (by decide))
  have Z1730 := (m.upC 33 1 [35, 37, 41] (by decide))
  have Z1731 := (m.upC 33 1 [35, 37, 49] (by decide))
  have Z1733 := (m.upC 33 1 [35, 41, 49] (by decide))
  have Z1736 := (m.upC 33 1 [37, 41, 49] (by decide))
  have Z1741 := (m.lowC 33 1 [32, 35, 37, 41, 1] (by decide))
  have Z1742 := (m.lowC 33 1 [32, 35, 37, 49, 1] (by decide))
  have Z1743 := (m.lowC 33 1 [32, 35, 41, 49, 1] (by decide))
  have Z1744 := (m.lowC 33 1 [32, 37, 41, 49, 1] (by decide))
  have Z1745 := (m.lowC 33 1 [35, 37, 41, 49, 1] (by decide))
  have Z1746 := (m.sepC 34 (by decide))
  have Z1748 := (m.upC 34 0 [35, 32, 42] (by decide))
  have Z1749 := (m.upC 34 0 [35, 32, 50] (by decide))
  have Z1751 := (m.upC 34 0 [35, 38, 42] (by decide))
  have Z1752 := (m.upC 34 0 [35, 38, 50] (by decide))
  have Z1754 := (m.upC 34 0 [35, 42, 50] (by decide))
  have Z1757 := (m.upC 34 0 [32, 38, 42] (by decide))
  have Z1760 := (m.upC 34 0 [32, 42, 50] (by decide))
  have Z1763 := (m.upC 34 0 [38, 42, 50] (by decide))
  have Z1768 := (m.lowC 34 0 [35, 32, 38, 42, 2] (by decide))
  have Z1769 := (m.lowC 34 0 [35, 32, 38, 50, 2] (by decide))
  have Z1772 := (m.lowC 34 0 [32, 38, 42, 50, 2] (by decide))
  have Z1773 := (m.upC 34 1 [35, 32, 38] (by decide))
  have Z1774 := (m.upC 34 1 [35, 32, 42] (by decide))
  have Z1775 := (m.upC 34 1 [35, 32, 50] (by decide))
  have Z1777 := (m.upC 34 1 [35, 38, 42] (by decide))
  have Z1778 := (m.upC 34 1 [35, 38, 50] (by decide))
  have Z1780 := (m.upC 34 1 [35, 42, 50] (by decide))
  have Z1783 := (m.upC 34 1 [32, 38, 42] (by decide))
  have Z1784 := (m.upC 34 1 [32, 38, 50] (by decide))
  have Z1786 := (m.upC 34 1 [32, 42, 50] (by decide))
  have Z1789 := (m.upC 34 1 [38, 42, 50] (by decide))
  have Z1794 := (m.lowC 34 1 [35, 32, 38, 42, 2] (by decide))
  have Z1795 := (m.lowC 34 1 [35, 32, 38, 50, 2] (by decide))
  have Z1797 := (m.lowC 34 1 [35, 38, 42, 50, 2] (by decide))
  have Z1798 := (m.lowC 34 1 [32, 38, 42, 50, 2] (by decide))
  have Z1799 := (m.sepC 35 (by decide))
  have Z1800 := (m.upC 35 0 [34, 33, 39] (by decide))
  have Z1802 := (m.upC 35 0 [34, 33, 51] (by decide))
  have Z1803 := (m.upC 35 0 [34, 33, 3] (by decide))
  have Z1805 := (m.upC 35 0 [34, 39, 51] (by decide))
  have Z1820 := (m.lowC 35 0 [34, 33, 39, 43, 51] (by decide))
  have Z1821 := (m.lowC 35 0 [34, 33, 39, 43, 3] (by decide))
  have Z1822 := (m.lowC 35 0 [34, 33, 39, 51, 3] (by decide))
  have Z1823 := (m.lowC 35 0 [34, 33, 43, 51, 3] (by decide))
  have Z1824 := (m.lowC 35 0 [34, 39, 43, 51, 3] (by decide))
  have Z1825 := (m.lowC 35 0 [33, 39, 43, 51, 3] (by decide))
  have Z1826 := (m.upC 35 1 [34, 33, 39] (by decide))
  have Z1828 := (m.upC 35 1 [34, 33, 51] (by decide))
  have Z1829 := (m.upC 35 1 [34, 33, 3] (by decide))
  have Z1832 := (m.upC 35 1 [34, 39, 3] (by decide))
  have Z1834 := (m.upC 35 1 [34, 43, 3] (by decide))
  have Z1837 := (m.upC 35 1 [33, 39, 51] (by decide))
  have Z1838 := (m.upC 35 1 [33, 39, 3] (by decide))
  have Z1839 := (m.upC 35 1 [33, 43, 51] (by decide))
  have Z1840 := (m.upC 35 1 [33, 43, 3] (by decide))
  have Z1841 := (m.upC 35 1 [33, 51, 3] (by decide))
  have Z1846 := (m.lowC 35 1 [34, 33, 39, 43, 51] (by decide))
  have Z1847 := (m.lowC 35 1 [34, 33, 39, 43, 3] (by decide))
  have Z1848 := (m.lowC 35 1 [34, 33, 39, 51, 3] (by decide))
  have Z1849 := (m.lowC 35 1 [34, 33, 43, 51, 3] (by decide))
  have Z1850 := (m.lowC 35 1 [34, 39, 43, 51, 3] (by decide))
  have Z1851 := (m.lowC 35 1 [33, 39, 43, 51, 3] (by decide))
  have Z1852 := (m.sepC 36 (by decide))
  have Z1875 := (m.lowC 36 0 [37, 38, 32, 52, 4] (by decide))
  have Z1876 := (m.lowC 36 0 [37, 38, 44, 52, 4] (by decide))
  have Z1879 := (m.upC 36 1 [37, 38, 32] (by decide))
  have Z1883 := (m.upC 36 1 [37, 32, 44] (by decide))
  have Z1895 := (m.upC 36 1 [32, 44, 52] (by decide))
  have Z1900 := (m.lowC 36 1 [37, 38, 32, 44, 4] (by decide))
  have Z1901 := (m.lowC 36 1 [37, 38, 32, 52, 4] (by decide))
  have Z1902 := (m.lowC 36 1 [37, 38, 44, 52, 4] (by decide))
  have Z1905 := (m.sepC 37 (by decide))
  have Z1912 := (m.upC 37 0 [36, 33, 5] (by decide))
  have Z1915 := (m.upC 37 0 [36, 53, 5] (by decide))
  have Z1918 := (m.upC 37 0 [39, 33, 5] (by decide))
  have Z1921 := (m.upC 37 0 [39, 53, 5] (by decide))
  have Z1924 := (m.upC 37 0 [33, 53, 5] (by decide))
  have Z1938 := (m.upC 37 1 [36, 33, 5] (by decide))
  have Z1941 := (m.upC 37 1 [36, 53, 5] (by decide))
  have Z1944 := (m.upC 37 1 [39, 33, 5] (by decide))
  have Z1946 := (m.upC 37 1 [39, 45, 5] (by decide))
  have Z1947 := (m.upC 37 1 [39, 53, 5] (by decide))
  have Z1949 := (m.upC 37 1 [33, 45, 5] (by decide))
  have Z1950 := (m.upC 37 1 [33, 53, 5] (by decide))
  have Z1951 := (m.upC 37 1 [45, 53, 5] (by decide))
  have Z1958 := (m.sepC 38 (by decide))
  have Z1962 := (m.upC 38 0 [39, 36, 6] (by decide))
  have Z1965 := (m.upC 38 0 [39, 34, 6] (by decide))
  have Z1967 := (m.upC 38 0 [39, 46, 6] (by decide))
  have Z1968 := (m.upC 38 0 [39, 54, 6] (by decide))
  have Z1971 := (m.upC 38 0 [36, 34, 6] (by decide))
  have Z1973 := (m.upC 38 0 [36, 46, 6] (by decide))
  have Z1974 := (m.upC 38 0 [36, 54, 6] (by decide))
  have Z1976 := (m.upC 38 0 [34, 46, 6] (by decide))
  have Z1977 := (m.upC 38 0 [34, 54, 6] (by decide))
  have Z1978 := (m.upC 38 0 [46, 54, 6] (by decide))
  have Z1988 := (m.upC 38 1 [39, 36, 6] (by decide))
  have Z1991 := (m.upC 38 1 [39, 34, 6] (by decide))
  have Z1993 := (m.upC 38 1 [39, 46, 6] (by decide))
  have Z1994 := (m.upC 38 1 [39, 54, 6] (by decide))
  have Z1997 := (m.upC 38 1 [36, 34, 6] (by decide))
  have Z1999 := (m.upC 38 1 [36, 46, 6] (by decide))
  have Z2000 := (m.upC 38 1 [36, 54, 6] (by decide))
  have Z2002 := (m.upC 38 1 [34, 46, 6] (by decide))
  have Z2003 := (m.upC 38 1 [34, 54, 6] (by decide))
  have Z2004 := (m.upC 38 1 [46, 54, 6] (by decide))
  have Z2005 := (m.lowC 38 1 [39, 36, 34, 46, 54] (by decide))
  have Z2011 := (m.sepC 39 (by decide))
  have Z2016 := (m.upC 39 0 [38, 35, 47] (by decide))
  have Z2019 := (m.upC 39 0 [38, 47, 55] (by decide))
  have Z2022 := (m.upC 39 0 [37, 35, 47] (by decide))
  have Z2023 := (m.upC 39 0 [37, 35, 55] (by decide))
  have Z2025 := (m.upC 39 0 [37, 47, 55] (by decide))
  have Z2028 := (m.upC 39 0 [35, 47, 55] (by decide))
  have Z2033 := (m.lowC 39 0 [38, 37, 35, 47, 7] (by decide))
  have Z2034 := (m.lowC 39 0 [38, 37, 35, 55, 7] (by decide))
  have Z2035 := (m.lowC 39 0 [38, 37, 47, 55, 7] (by decide))
  have Z2038 := (m.upC 39 1 [38, 37, 35] (by decide))
  have Z2042 := (m.upC 39 1 [38, 35, 47] (by decide))
  have Z2043 := (m.upC 39 1 [38, 35, 55] (by decide))
  have Z2045 := (m.upC 39 1 [38, 47, 55] (by decide))
  have Z2048 := (m.upC 39 1 [37, 35, 47] (by decide))
  have Z2049 := (m.upC 39 1 [37, 35, 55] (by decide))
  have Z2051 := (m.upC 39 1 [37, 47, 55] (by decide))
  have Z2054 := (m.upC 39 1 [35, 47, 55] (by decide))
  have Z2059 := (m.lowC 39 1 [38, 37, 35, 47, 7] (by decide))
  have Z2060 := (m.lowC 39 1 [38, 37, 35, 55, 7] (by decide))
  have Z2061 := (m.lowC 39 1 [38, 37, 47, 55, 7] (by decide))
  have Z2063 := (m.lowC 39 1 [37, 35, 47, 55, 7] (by decide))
  have Z2067 := (m.upC 40 0 [41, 42, 56] (by decide))
  have Z2070 := (m.upC 40 0 [41, 44, 56] (by decide))
  have Z2072 := (m.upC 40 0 [41, 32, 56] (by decide))
  have Z2074 := (m.upC 40 0 [41, 56, 8] (by decide))
  have Z2076 := (m.upC 40 0 [42, 44, 56] (by decide))
  have Z2078 := (m.upC 40 0 [42, 32, 56] (by decide))
  have Z2080 := (m.upC 40 0 [42, 56, 8] (by decide))
  have Z2081 := (m.upC 40 0 [44, 32, 56] (by decide))
  have Z2083 := (m.upC 40 0 [44, 56, 8] (by decide))
  have Z2086 := (m.lowC 40 0 [41, 42, 44, 32, 8] (by decide))
  have Z2117 := (m.sepC 41 (by decide))
  have Z2126 := (m.upC 41 0 [40, 33, 9] (by decide))
  have Z2138 := (m.lowC 41 0 [40, 43, 45, 33, 57] (by decide))
  have Z2140 := (m.lowC 41 0 [40, 43, 45, 57, 9] (by decide))
  have Z2141 := (m.lowC 41 0 [40, 43, 33, 57, 9] (by decide))
  have Z2142 := (m.lowC 41 0 [40, 45, 33, 57, 9] (by decide))
  have Z2143 := (m.lowC 41 0 [43, 45, 33, 57, 9] (by decide))
  have Z2154 := (m.upC 41 1 [43, 45, 33] (by decide))
  have Z2156 := (m.upC 41 1 [43, 45, 9] (by decide))
  have Z2158 := (m.upC 41 1 [43, 33, 9] (by decide))
  have Z2161 := (m.upC 41 1 [45, 33, 9] (by decide))
  have Z2164 := (m.lowC 41 1 [40, 43, 45, 33, 57] (by decide))
  have Z2165 := (m.lowC 41 1 [40, 43, 45, 33, 9] (by decide))
  have Z2166 := (m.lowC 41 1 [40, 43, 45, 57, 9] (by decide))
  have Z2167 := (m.lowC 41 1 [40, 43, 33, 57, 9] (by decide))
  have Z2168 := (m.lowC 41 1 [40, 45, 33, 57, 9] (by decide))
  have Z2169 := (m.lowC 41 1 [43, 45, 33, 57, 9] (by decide))
  have Z2170 := (m.sepC 42 (by decide))
  have Z2188 := (m.upC 42 0 [46, 34, 10] (by decide))
  have Z2191 := (m.lowC 42 0 [43, 40, 46, 34, 58] (by decide))
  have Z2192 := (m.lowC 42 0 [43, 40, 46, 34, 10] (by decide))
  have Z2193 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
  have Z2194 := (m.lowC 42 0 [43, 40, 34, 58, 10] (by decide))
  have Z2195 := (m.lowC 42 0 [43, 46, 34, 58, 10] (by decide))
  have Z2196 := (m.lowC 42 0 [40, 46, 34, 58, 10] (by decide))
  have Z2203 := (m.upC 42 1 [43, 46, 10] (by decide))
  have Z2205 := (m.upC 42 1 [43, 34, 10] (by decide))
  have Z2214 := (m.upC 42 1 [46, 34, 10] (by decide))
  have Z2217 := (m.lowC 42 1 [43, 40, 46, 34, 58] (by decide))
  have Z2219 := (m.lowC 42 1 [43, 40, 46, 58, 10] (by decide))
  have Z2220 := (m.lowC 42 1 [43, 40, 34, 58, 10] (by decide))
  have Z2221 := (m.lowC 42 1 [43, 46, 34, 58, 10] (by decide))
  have Z2222 := (m.lowC 42 1 [40, 46, 34, 58, 10] (by decide))
  have Z2250 := (m.upC 43 1 [42, 41, 47] (by decide))
  have Z2251 := (m.upC 43 1 [42, 41, 35] (by decide))
  have Z2252 := (m.upC 43 1 [42, 41, 59] (by decide))
  have Z2253 := (m.upC 43 1 [42, 41, 11] (by decide))
  have Z2254 := (m.upC 43 1 [42, 47, 35] (by decide))
  have Z2255 := (m.upC 43 1 [42, 47, 59] (by decide))
  have Z2256 := (m.upC 43 1 [42, 47, 11] (by decide))
  have Z2257 := (m.upC 43 1 [42, 35, 59] (by decide))
  have Z2258 := (m.upC 43 1 [42, 35, 11] (by decide))
  have Z2259 := (m.upC 43 1 [42, 59, 11] (by decide))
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
  have Z2272 := (m.lowC 43 1 [42, 41, 47, 59, 11] (by decide))
  have Z2273 := (m.lowC 43 1 [42, 41, 35, 59, 11] (by decide))
  have Z2274 := (m.lowC 43 1 [42, 47, 35, 59, 11] (by decide))
  have Z2275 := (m.lowC 43 1 [41, 47, 35, 59, 11] (by decide))
  have Z2276 := (m.sepC 44 (by decide))
  have Z2289 := (m.upC 44 0 [46, 40, 12] (by decide))
  have Z2297 := (m.lowC 44 0 [45, 46, 40, 36, 60] (by decide))
  have Z2299 := (m.lowC 44 0 [45, 46, 40, 60, 12] (by decide))
  have Z2301 := (m.lowC 44 0 [45, 40, 36, 60, 12] (by decide))
  have Z2305 := (m.upC 44 1 [45, 46, 60] (by decide))
  have Z2318 := (m.upC 44 1 [46, 60, 12] (by decide))
  have Z2324 := (m.lowC 44 1 [45, 46, 40, 36, 12] (by decide))
  have Z2356 := (m.upC 45 1 [44, 47, 41] (by decide))
  have Z2357 := (m.upC 45 1 [44, 47, 37] (by decide))
  have Z2358 := (m.upC 45 1 [44, 47, 61] (by decide))
  have Z2359 := (m.upC 45 1 [44, 47, 13] (by decide))
  have Z2360 := (m.upC 45 1 [44, 41, 37] (by decide))
  have Z2361 := (m.upC 45 1 [44, 41, 61] (by decide))
  have Z2362 := (m.upC 45 1 [44, 41, 13] (by decide))
  have Z2366 := (m.upC 45 1 [47, 41, 37] (by decide))
  have Z2367 := (m.upC 45 1 [47, 41, 61] (by decide))
  have Z2368 := (m.upC 45 1 [47, 41, 13] (by decide))
  have Z2372 := (m.upC 45 1 [41, 37, 61] (by decide))
  have Z2374 := (m.upC 45 1 [41, 61, 13] (by decide))
  have Z2377 := (m.lowC 45 1 [44, 47, 41, 37, 13] (by decide))
  have Z2379 := (m.lowC 45 1 [44, 47, 37, 61, 13] (by decide))
  have Z2380 := (m.lowC 45 1 [44, 41, 37, 61, 13] (by decide))
  have Z2381 := (m.lowC 45 1 [47, 41, 37, 61, 13] (by decide))
  have Z2382 := (m.sepC 46 (by decide))
  have Z2383 := (m.upC 46 0 [47, 44, 42] (by decide))
  have Z2384 := (m.upC 46 0 [47, 44, 38] (by decide))
  have Z2385 := (m.upC 46 0 [47, 44, 62] (by decide))
  have Z2386 := (m.upC 46 0 [47, 44, 14] (by decide))
  have Z2387 := (m.upC 46 0 [47, 42, 38] (by decide))
  have Z2388 := (m.upC 46 0 [47, 42, 62] (by decide))
  have Z2389 := (m.upC 46 0 [47, 42, 14] (by decide))
  have Z2390 := (m.upC 46 0 [47, 38, 62] (by decide))
  have Z2392 := (m.upC 46 0 [47, 62, 14] (by decide))
  have Z2393 := (m.upC 46 0 [44, 42, 38] (by decide))
  have Z2394 := (m.upC 46 0 [44, 42, 62] (by decide))
  have Z2395 := (m.upC 46 0 [44, 42, 14] (by decide))
  have Z2396 := (m.upC 46 0 [44, 38, 62] (by decide))
  have Z2398 := (m.upC 46 0 [44, 62, 14] (by decide))
  have Z2399 := (m.upC 46 0 [42, 38, 62] (by decide))
  have Z2401 := (m.upC 46 0 [42, 62, 14] (by decide))
  have Z2404 := (m.lowC 46 0 [47, 44, 42, 38, 14] (by decide))
  have Z2409 := (m.upC 46 1 [47, 44, 42] (by decide))
  have Z2410 := (m.upC 46 1 [47, 44, 38] (by decide))
  have Z2412 := (m.upC 46 1 [47, 44, 14] (by decide))
  have Z2413 := (m.upC 46 1 [47, 42, 38] (by decide))
  have Z2415 := (m.upC 46 1 [47, 42, 14] (by decide))
  have Z2419 := (m.upC 46 1 [44, 42, 38] (by decide))
  have Z2421 := (m.upC 46 1 [44, 42, 14] (by decide))
  have Z2432 := (m.lowC 46 1 [47, 44, 38, 62, 14] (by decide))
  have Z2433 := (m.lowC 46 1 [47, 42, 38, 62, 14] (by decide))
  have Z2434 := (m.lowC 46 1 [44, 42, 38, 62, 14] (by decide))
  have Z2435 := (m.sepC 47 (by decide))
  have Z2444 := (m.upC 47 0 [46, 39, 15] (by decide))
  have Z2456 := (m.lowC 47 0 [46, 45, 43, 39, 63] (by decide))
  have Z2458 := (m.lowC 47 0 [46, 45, 43, 63, 15] (by decide))
  have Z2459 := (m.lowC 47 0 [46, 45, 39, 63, 15] (by decide))
  have Z2460 := (m.lowC 47 0 [46, 43, 39, 63, 15] (by decide))
  have Z2461 := (m.lowC 47 0 [45, 43, 39, 63, 15] (by decide))
  have Z2464 := (m.upC 47 1 [46, 45, 63] (by decide))
  have Z2467 := (m.upC 47 1 [46, 43, 63] (by decide))
  have Z2469 := (m.upC 47 1 [46, 39, 63] (by decide))
  have Z2471 := (m.upC 47 1 [46, 63, 15] (by decide))
  have Z2472 := (m.upC 47 1 [45, 43, 39] (by decide))
  have Z2473 := (m.upC 47 1 [45, 43, 63] (by decide))
  have Z2482 := (m.lowC 47 1 [46, 45, 43, 39, 63] (by decide))
  have Z2483 := (m.lowC 47 1 [46, 45, 43, 39, 15] (by decide))
  have Z2484 := (m.lowC 47 1 [46, 45, 43, 63, 15] (by decide))
  have Z2485 := (m.lowC 47 1 [46, 45, 39, 63, 15] (by decide))
  have Z2486 := (m.lowC 47 1 [46, 43, 39, 63, 15] (by decide))
  have Z2487 := (m.lowC 47 1 [45, 43, 39, 63, 15] (by decide))
  have Z2490 := (m.upC 48 0 [49, 50, 56] (by decide))
  have Z2496 := (m.upC 48 0 [49, 56, 32] (by decide))
  have Z2497 := (m.upC 48 0 [49, 56, 16] (by decide))
  have Z2502 := (m.upC 48 0 [50, 56, 32] (by decide))
  have Z2503 := (m.upC 48 0 [50, 56, 16] (by decide))
  have Z2541 := (m.sepC 49 (by decide))
  have Z2542 := (m.upC 49 0 [48, 51, 53] (by decide))
  have Z2545 := (m.upC 49 0 [48, 51, 17] (by decide))
  have Z2547 := (m.upC 49 0 [48, 53, 33] (by decide))
  have Z2548 := (m.upC 49 0 [48, 53, 17] (by decide))
  have Z2551 := (m.upC 49 0 [48, 33, 17] (by decide))
  have Z2554 := (m.upC 49 0 [51, 53, 17] (by decide))
  have Z2557 := (m.upC 49 0 [51, 33, 17] (by decide))
  have Z2560 := (m.upC 49 0 [53, 33, 17] (by decide))
  have Z2562 := (m.lowC 49 0 [48, 51, 53, 57, 33] (by decide))
  have Z2563 := (m.lowC 49 0 [48, 51, 53, 57, 17] (by decide))
  have Z2565 := (m.lowC 49 0 [48, 51, 57, 33, 17] (by decide))
  have Z2566 := (m.lowC 49 0 [48, 53, 57, 33, 17] (by decide))
  have Z2567 := (m.lowC 49 0 [51, 53, 57, 33, 17] (by decide))
  have Z2579 := (m.upC 49 1 [51, 53, 33] (by decide))
  have Z2583 := (m.upC 49 1 [51, 33, 17] (by decide))
  have Z2586 := (m.upC 49 1 [53, 33, 17] (by decide))
  have Z2588 := (m.lowC 49 1 [48, 51, 53, 57, 33] (by decide))
  have Z2589 := (m.lowC 49 1 [48, 51, 53, 57, 17] (by decide))
  have Z2591 := (m.lowC 49 1 [48, 51, 57, 33, 17] (by decide))
  have Z2592 := (m.lowC 49 1 [48, 53, 57, 33, 17] (by decide))
  have Z2593 := (m.lowC 49 1 [51, 53, 57, 33, 17] (by decide))
  have Z2594 := (m.sepC 50 (by decide))
  have Z2595 := (m.upC 50 0 [51, 48, 54] (by decide))
  have Z2600 := (m.upC 50 0 [51, 54, 34] (by decide))
  have Z2601 := (m.upC 50 0 [51, 54, 18] (by decide))
  have Z2606 := (m.upC 50 0 [48, 54, 34] (by decide))
  have Z2607 := (m.upC 50 0 [48, 54, 18] (by decide))
  have Z2615 := (m.lowC 50 0 [51, 48, 54, 58, 34] (by decide))
  have Z2616 := (m.lowC 50 0 [51, 48, 54, 58, 18] (by decide))
  have Z2618 := (m.lowC 50 0 [51, 48, 58, 34, 18] (by decide))
  have Z2619 := (m.lowC 50 0 [51, 54, 58, 34, 18] (by decide))
  have Z2626 := (m.upC 50 1 [51, 54, 34] (by decide))
  have Z2627 := (m.upC 50 1 [51, 54, 18] (by decide))
  have Z2630 := (m.upC 50 1 [51, 34, 18] (by decide))
  have Z2639 := (m.upC 50 1 [54, 34, 18] (by decide))
  have Z2641 := (m.lowC 50 1 [51, 48, 54, 58, 34] (by decide))
  have Z2642 := (m.lowC 50 1 [51, 48, 54, 58, 18] (by decide))
  have Z2643 := (m.lowC 50 1 [51, 48, 54, 34, 18] (by decide))
  have Z2644 := (m.lowC 50 1 [51, 48, 58, 34, 18] (by decide))
  have Z2645 := (m.lowC 50 1 [51, 54, 58, 34, 18] (by decide))
  have Z2646 := (m.lowC 50 1 [48, 54, 58, 34, 18] (by decide))
  have Z2647 := (m.sepC 51 (by decide))
  have Z2648 := (m.upC 51 0 [50, 49, 55] (by decide))
  have Z2649 := (m.upC 51 0 [50, 49, 59] (by decide))
  have Z2650 := (m.upC 51 0 [50, 49, 35] (by decide))
  have Z2652 := (m.upC 51 0 [50, 55, 59] (by decide))
  have Z2653 := (m.upC 51 0 [50, 55, 35] (by decide))
  have Z2655 := (m.upC 51 0 [50, 59, 35] (by decide))
  have Z2658 := (m.upC 51 0 [49, 55, 59] (by decide))
  have Z2659 := (m.upC 51 0 [49, 55, 35] (by decide))
  have Z2661 := (m.upC 51 0 [49, 59, 35] (by decide))
  have Z2664 := (m.upC 51 0 [55, 59, 35] (by decide))
  have Z2674 := (m.upC 51 1 [50, 49, 55] (by decide))
  have Z2675 := (m.upC 51 1 [50, 49, 59] (by decide))
  have Z2676 := (m.upC 51 1 [50, 49, 35] (by decide))
  have Z2677 := (m.upC 51 1 [50, 49, 19] (by decide))
  have Z2678 := (m.upC 51 1 [50, 55, 59] (by decide))
  have Z2679 := (m.upC 51 1 [50, 55, 35] (by decide))
  have Z2680 := (m.upC 51 1 [50, 55, 19] (by decide))
  have Z2681 := (m.upC 51 1 [50, 59, 35] (by decide))
  have Z2682 := (m.upC 51 1 [50, 59, 19] (by decide))
  have Z2683 := (m.upC 51 1 [50, 35, 19] (by decide))
  have Z2684 := (m.upC 51 1 [49, 55, 59] (by decide))
  have Z2685 := (m.upC 51 1 [49, 55, 35] (by decide))
  have Z2686 := (m.upC 51 1 [49, 55, 19] (by decide))
  have Z2687 := (m.upC 51 1 [49, 59, 35] (by decide))
  have Z2688 := (m.upC 51 1 [49, 59, 19] (by decide))
  have Z2689 := (m.upC 51 1 [49, 35, 19] (by decide))
  have Z2690 := (m.upC 51 1 [55, 59, 35] (by decide))
  have Z2691 := (m.upC 51 1 [55, 59, 19] (by decide))
  have Z2692 := (m.upC 51 1 [55, 35, 19] (by decide))
  have Z2693 := (m.upC 51 1 [59, 35, 19] (by decide))
  have Z2694 := (m.lowC 51 1 [50, 49, 55, 59, 35] (by decide))
  have Z2728 := (m.upC 52 1 [53, 54, 60] (by decide))
  have Z2729 := (m.upC 52 1 [53, 54, 36] (by decide))
  have Z2735 := (m.upC 52 1 [53, 60, 20] (by decide))
  have Z2749 := (m.lowC 52 1 [53, 54, 48, 36, 20] (by decide))
  have Z2753 := (m.sepC 53 (by decide))
  have Z2764 := (m.upC 53 0 [55, 49, 61] (by decide))
  have Z2765 := (m.upC 53 0 [55, 49, 37] (by decide))
  have Z2766 := (m.upC 53 0 [55, 49, 21] (by decide))
  have Z2767 := (m.upC 53 0 [55, 61, 37] (by decide))
  have Z2768 := (m.upC 53 0 [55, 61, 21] (by decide))
  have Z2770 := (m.upC 53 0 [49, 61, 37] (by decide))
  have Z2771 := (m.upC 53 0 [49, 61, 21] (by decide))
  have Z2776 := (m.lowC 53 0 [52, 55, 49, 37, 21] (by decide))
  have Z2777 := (m.lowC 53 0 [52, 55, 61, 37, 21] (by decide))
  have Z2778 := (m.lowC 53 0 [52, 49, 61, 37, 21] (by decide))
  have Z2780 := (m.upC 53 1 [52, 55, 49] (by decide))
  have Z2781 := (m.upC 53 1 [52, 55, 61] (by decide))
  have Z2782 := (m.upC 53 1 [52, 55, 37] (by decide))
  have Z2783 := (m.upC 53 1 [52, 55, 21] (by decide))
  have Z2784 := (m.upC 53 1 [52, 49, 61] (by decide))
  have Z2785 := (m.upC 53 1 [52, 49, 37] (by decide))
  have Z2786 := (m.upC 53 1 [52, 49, 21] (by decide))
  have Z2787 := (m.upC 53 1 [52, 61, 37] (by decide))
  have Z2788 := (m.upC 53 1 [52, 61, 21] (by decide))
  have Z2790 := (m.upC 53 1 [55, 49, 61] (by decide))
  have Z2791 := (m.upC 53 1 [55, 49, 37] (by decide))
  have Z2792 := (m.upC 53 1 [55, 49, 21] (by decide))
  have Z2793 := (m.upC 53 1 [55, 61, 37] (by decide))
  have Z2794 := (m.upC 53 1 [55, 61, 21] (by decide))
  have Z2796 := (m.upC 53 1 [49, 61, 37] (by decide))
  have Z2797 := (m.upC 53 1 [49, 61, 21] (by decide))
  have Z2800 := (m.lowC 53 1 [52, 55, 49, 61, 37] (by decide))
  have Z2801 := (m.lowC 53 1 [52, 55, 49, 61, 21] (by decide))
  have Z2803 := (m.lowC 53 1 [52, 55, 61, 37, 21] (by decide))
  have Z2804 := (m.lowC 53 1 [52, 49, 61, 37, 21] (by decide))
  have Z2806 := (m.sepC 54 (by decide))
  have Z2811 := (m.upC 54 0 [55, 50, 62] (by decide))
  have Z2812 := (m.upC 54 0 [55, 50, 38] (by decide))
  have Z2814 := (m.upC 54 0 [55, 62, 38] (by decide))
  have Z2815 := (m.upC 54 0 [55, 62, 22] (by decide))
  have Z2823 := (m.upC 54 0 [50, 62, 38] (by decide))
  have Z2824 := (m.upC 54 0 [50, 62, 22] (by decide))
  have Z2829 := (m.lowC 54 0 [55, 52, 50, 38, 22] (by decide))
  have Z2833 := (m.upC 54 1 [55, 52, 50] (by decide))
  have Z2835 := (m.upC 54 1 [55, 52, 38] (by decide))
  have Z2836 := (m.upC 54 1 [55, 52, 22] (by decide))
  have Z2838 := (m.upC 54 1 [55, 50, 38] (by decide))
  have Z2839 := (m.upC 54 1 [55, 50, 22] (by decide))
  have Z2844 := (m.upC 54 1 [52, 50, 38] (by decide))
  have Z2845 := (m.upC 54 1 [52, 50, 22] (by decide))
  have Z2853 := (m.lowC 54 1 [55, 52, 50, 62, 38] (by decide))
  have Z2854 := (m.lowC 54 1 [55, 52, 50, 62, 22] (by decide))
  have Z2856 := (m.lowC 54 1 [55, 52, 62, 38, 22] (by decide))
  have Z2857 := (m.lowC 54 1 [55, 50, 62, 38, 22] (by decide))
  have Z2858 := (m.lowC 54 1 [52, 50, 62, 38, 22] (by decide))
  have Z2859 := (m.sepC 55 (by decide))
  have Z2863 := (m.upC 55 0 [54, 53, 23] (by decide))
  have Z2866 := (m.upC 55 0 [54, 51, 23] (by decide))
  have Z2869 := (m.upC 55 0 [54, 39, 23] (by decide))
  have Z2875 := (m.upC 55 0 [53, 39, 23] (by decide))
  have Z2878 := (m.upC 55 0 [51, 39, 23] (by decide))
  have Z2880 := (m.lowC 55 0 [54, 53, 51, 63, 39] (by decide))
  have Z2881 := (m.lowC 55 0 [54, 53, 51, 63, 23] (by decide))
  have Z2883 := (m.lowC 55 0 [54, 53, 63, 39, 23] (by decide))
  have Z2884 := (m.lowC 55 0 [54, 51, 63, 39, 23] (by decide))
  have Z2885 := (m.lowC 55 0 [53, 51, 63, 39, 23] (by decide))
  have Z2887 := (m.upC 55 1 [54, 53, 63] (by decide))
  have Z2888 := (m.upC 55 1 [54, 53, 39] (by decide))
  have Z2889 := (m.upC 55 1 [54, 53, 23] (by decide))
  have Z2890 := (m.upC 55 1 [54, 51, 63] (by decide))
  have Z2893 := (m.upC 55 1 [54, 63, 39] (by decide))
  have Z2894 := (m.upC 55 1 [54, 63, 23] (by decide))
  have Z2895 := (m.upC 55 1 [54, 39, 23] (by decide))
  have Z2897 := (m.upC 55 1 [53, 51, 39] (by decide))
  have Z2901 := (m.upC 55 1 [53, 39, 23] (by decide))
  have Z2904 := (m.upC 55 1 [51, 39, 23] (by decide))
  have Z2905 := (m.upC 55 1 [63, 39, 23] (by decide))
  have Z2906 := (m.lowC 55 1 [54, 53, 51, 63, 39] (by decide))
  have Z2907 := (m.lowC 55 1 [54, 53, 51, 63, 23] (by decide))
  have Z2908 := (m.lowC 55 1 [54, 53, 51, 39, 23] (by decide))
  have Z2909 := (m.lowC 55 1 [54, 53, 63, 39, 23] (by decide))
  have Z2910 := (m.lowC 55 1 [54, 51, 63, 39, 23] (by decide))
  have Z2911 := (m.lowC 55 1 [53, 51, 63, 39, 23] (by decide))
  have Z2912 := (m.pinC 56 0 (by decide))
  have Z2913 := (m.pinC 56 1 (by decide))
  have Z2926 := (m.upC 56 0 [48, 40] (by decide))
  have Z2927 := (m.upC 56 0 [48, 24] (by decide))
  have Z2928 := (m.upC 56 0 [40, 24] (by decide))
  have Z2929 := (m.lowC 56 0 [57, 58, 60, 48, 40, 24] (by decide))
  have Z2935 := (m.upC 56 1 [58, 60] (by decide))
  have Z2939 := (m.upC 56 1 [60, 48] (by decide))
  have Z2940 := (m.upC 56 1 [60, 40] (by decide))
  have Z2941 := (m.upC 56 1 [60, 24] (by decide))
  have Z3052 := (m.sepC 59 (by decide))
  have Z3073 := (m.lowC 59 0 [58, 57, 63, 51, 43] (by decide))
  have Z3074 := (m.lowC 59 0 [58, 57, 63, 51, 27] (by decide))
  have Z3075 := (m.lowC 59 0 [58, 57, 63, 43, 27] (by decide))
  have Z3076 := (m.lowC 59 0 [58, 57, 51, 43, 27] (by decide))
  have Z3078 := (m.lowC 59 0 [57, 63, 51, 43, 27] (by decide))
  have Z3095 := (m.upC 59 1 [63, 51, 43] (by decide))
  have Z3096 := (m.upC 59 1 [63, 51, 27] (by decide))
  have Z3097 := (m.upC 59 1 [63, 43, 27] (by decide))
  have Z3098 := (m.upC 59 1 [51, 43, 27] (by decide))
  have Z3099 := (m.lowC 59 1 [58, 57, 63, 51, 43] (by decide))
  have Z3100 := (m.lowC 59 1 [58, 57, 63, 51, 27] (by decide))
  have Z3101 := (m.lowC 59 1 [58, 57, 63, 43, 27] (by decide))
  have Z3102 := (m.lowC 59 1 [58, 57, 51, 43, 27] (by decide))
  have Z3103 := (m.lowC 59 1 [58, 63, 51, 43, 27] (by decide))
  have Z3104 := (m.lowC 59 1 [57, 63, 51, 43, 27] (by decide))
  have Z3105 := (m.sepC 60 (by decide))
  have Z3136 := (m.upC 60 1 [61, 56, 52] (by decide))
  have Z3137 := (m.upC 60 1 [61, 56, 44] (by decide))
  have Z3138 := (m.upC 60 1 [61, 56, 28] (by decide))
  have Z3148 := (m.upC 60 1 [56, 52, 44] (by decide))
  have Z3149 := (m.upC 60 1 [56, 52, 28] (by decide))
  have Z3150 := (m.upC 60 1 [56, 44, 28] (by decide))
  have Z3155 := (m.lowC 60 1 [61, 62, 52, 44, 28] (by decide))
  have Z3158 := (m.sepC 61 (by decide))
  have Z3179 := (m.lowC 61 0 [60, 63, 57, 53, 45] (by decide))
  have Z3180 := (m.lowC 61 0 [60, 63, 57, 53, 29] (by decide))
  have Z3181 := (m.lowC 61 0 [60, 63, 57, 45, 29] (by decide))
  have Z3182 := (m.lowC 61 0 [60, 63, 53, 45, 29] (by decide))
  have Z3183 := (m.lowC 61 0 [60, 57, 53, 45, 29] (by decide))
  have Z3184 := (m.lowC 61 0 [63, 57, 53, 45, 29] (by decide))
  have Z3186 := (m.upC 61 1 [60, 63, 53] (by decide))
  have Z3187 := (m.upC 61 1 [60, 63, 45] (by decide))
  have Z3188 := (m.upC 61 1 [60, 63, 29] (by decide))
  have Z3192 := (m.upC 61 1 [60, 53, 45] (by decide))
  have Z3198 := (m.upC 61 1 [63, 53, 45] (by decide))
  have Z3199 := (m.upC 61 1 [63, 53, 29] (by decide))
  have Z3200 := (m.upC 61 1 [63, 45, 29] (by decide))
  have Z3210 := (m.lowC 61 1 [63, 57, 53, 45, 29] (by decide))
  have Z3211 := (m.sepC 62 (by decide))
  have Z3231 := (m.upC 62 0 [54, 46, 30] (by decide))
  have Z3232 := (m.lowC 62 0 [63, 60, 58, 54, 46] (by decide))
  have Z3233 := (m.lowC 62 0 [63, 60, 58, 54, 30] (by decide))
  have Z3234 := (m.lowC 62 0 [63, 60, 58, 46, 30] (by decide))
  have Z3235 := (m.lowC 62 0 [63, 60, 54, 46, 30] (by decide))
  have Z3236 := (m.lowC 62 0 [63, 58, 54, 46, 30] (by decide))
  have Z3237 := (m.lowC 62 0 [60, 58, 54, 46, 30] (by decide))
  have Z3301 := (m.upC 63 1 [61, 59, 55] (by decide))
  have Z3302 := (m.upC 63 1 [61, 59, 47] (by decide))
  have Z3304 := (m.upC 63 1 [61, 55, 47] (by decide))
  have Z3307 := (m.upC 63 1 [59, 55, 47] (by decide))
  have Z3312 := (m.lowC 63 1 [62, 61, 59, 55, 31] (by decide))
  have Z3313 := (m.lowC 63 1 [62, 61, 59, 47, 31] (by decide))
  have Z3314 := (m.lowC 63 1 [62, 61, 55, 47, 31] (by decide))
  have Z3315 := (m.lowC 63 1 [62, 59, 55, 47, 31] (by decide))
  have Z3317 := (m.bitC 0 0 (by decide))
  have Z3318 := (m.conC 0 (by decide))
  have Z3319 := (m.bitC 0 1 (by decide))
  have Z3320 := (m.conC 1 (by decide))
  have Z3321 := (m.bitC 0 2 (by decide))
  have Z3322 := (m.conC 2 (by decide))
  have Z3323 := (m.bitC 0 3 (by decide))
  have Z3324 := (m.conC 3 (by decide))
  have Z3327 := (m.bitC 0 5 (by decide))
  have Z3328 := (m.conC 5 (by decide))
  have Z3331 := (m.conC 7 (by decide))
  have Z3333 := (m.conC 8 (by decide))
  have Z3335 := (m.conC 9 (by decide))
  have Z3337 := (m.conC 10 (by decide))
  have Z3339 := (m.conC 11 (by decide))
  have Z3341 := (m.conC 6 (by decide))
  have Z3351 := (m.bitC 3 0 (by decide))
  have Z3352 := (m.bitC 3 1 (by decide))
  have Z3353 := (m.bitC 3 2 (by decide))
  have Z3372 := (m.bitC 5 0 (by decide))
  have Z3373 := (m.bitC 5 1 (by decide))
  have Z3375 := (m.bitC 5 2 (by decide))
  have Z3376 := (m.bitC 5 3 (by decide))
  have Z3378 := (m.bitC 5 4 (by decide))
  have Z3380 := (m.bitC 5 5 (by decide))
  have Z3382 := (m.bitC 6 0 (by decide))
  have Z3384 := (m.bitC 6 1 (by decide))
  have Z3385 := (m.bitC 6 2 (by decide))
  have Z3386 := (m.bitC 6 3 (by decide))
  have Z3388 := (m.bitC 6 4 (by decide))
  have Z3390 := (m.bitC 6 5 (by decide))
  have Z3412 := (m.bitC 9 0 (by decide))
  have Z3413 := (m.bitC 9 1 (by decide))
  have Z3415 := (m.bitC 9 2 (by decide))
  have Z3417 := (m.bitC 9 3 (by decide))
  have Z3420 := (m.bitC 9 5 (by decide))
  have Z3422 := (m.bitC 10 0 (by decide))
  have Z3424 := (m.bitC 10 1 (by decide))
  have Z3425 := (m.bitC 10 2 (by decide))
  have Z3427 := (m.bitC 10 3 (by decide))
  have Z3430 := (m.bitC 10 5 (by decide))
  have Z3432 := (m.bitC 11 0 (by decide))
  have Z3433 := (m.bitC 11 1 (by decide))
  have Z3434 := (m.bitC 11 2 (by decide))
  have Z3436 := (m.bitC 11 3 (by decide))
  have Z3437 := (m.bitC 11 4 (by decide))
  have Z3439 := (m.bitC 11 5 (by decide))
  have Z3441 := (m.bitC 12 0 (by decide))
  have Z3443 := (m.bitC 12 1 (by decide))
  have Z3445 := (m.bitC 12 2 (by decide))
  have Z3446 := (m.bitC 12 3 (by decide))
  have Z3469 := (m.bitC 15 0 (by decide))
  have Z3470 := (m.bitC 15 1 (by decide))
  have Z3472 := (m.bitC 15 3 (by decide))
  have Z3488 := (m.bitC 17 0 (by decide))
  have Z3489 := (m.bitC 17 1 (by decide))
  have Z3491 := (m.bitC 17 2 (by decide))
  have Z3498 := (m.bitC 18 0 (by decide))
  have Z3500 := (m.bitC 18 1 (by decide))
  have Z3501 := (m.bitC 18 2 (by decide))
  have Z3505 := (m.bitC 18 4 (by decide))
  have Z3519 := (m.bitC 20 1 (by decide))
  have Z3522 := (m.bitC 20 3 (by decide))
  have Z3524 := (m.bitC 20 4 (by decide))
  have Z3540 := (m.bitC 22 3 (by decide))
  have Z3545 := (m.bitC 23 0 (by decide))
  have Z3546 := (m.bitC 23 1 (by decide))
  have Z3547 := (m.bitC 23 2 (by decide))
  have Z3550 := (m.bitC 23 4 (by decide))
  have Z3563 := (m.bitC 25 0 (by decide))
  have Z3564 := (m.bitC 25 1 (by decide))
  have Z3566 := (m.bitC 25 2 (by decide))
  have Z3568 := (m.bitC 25 3 (by decide))
  have Z3569 := (m.bitC 25 4 (by decide))
  have Z3570 := (m.bitC 25 5 (by decide))
  have Z3572 := (m.bitC 26 0 (by decide))
  have Z3574 := (m.bitC 26 1 (by decide))
  have Z3575 := (m.bitC 26 2 (by decide))
  have Z3577 := (m.bitC 26 3 (by decide))
  have Z3578 := (m.bitC 26 4 (by decide))
  have Z3579 := (m.bitC 26 5 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3591 := (m.bitC 28 1 (by decide))
  have Z3593 := (m.bitC 28 2 (by decide))
  have Z3596 := (m.bitC 28 5 (by decide))
  have Z3602 := (m.bitC 29 3 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3614 := (m.bitC 31 0 (by decide))
  have Z3615 := (m.bitC 31 1 (by decide))
  have Z3616 := (m.bitC 31 2 (by decide))
  have Z3617 := (m.bitC 31 3 (by decide))
  have Z3618 := (m.bitC 31 4 (by decide))
  have Z3619 := (m.bitC 31 5 (by decide))
  have Z3620 := (m.conC 11 (by decide))
  have Z3623 := (m.bitC 32 1 (by decide))
  have Z3627 := (m.bitC 32 3 (by decide))
  have Z3632 := (m.bitC 33 0 (by decide))
  have Z3633 := (m.bitC 33 1 (by decide))
  have Z3641 := (m.bitC 33 5 (by decide))
  have Z3642 := (m.bitC 34 0 (by decide))
  have Z3644 := (m.bitC 34 1 (by decide))
  have Z3645 := (m.bitC 34 2 (by decide))
  have Z3651 := (m.bitC 34 5 (by decide))
  have Z3652 := (m.bitC 35 0 (by decide))
  have Z3653 := (m.bitC 35 1 (by decide))
  have Z3654 := (m.bitC 35 2 (by decide))
  have Z3656 := (m.bitC 35 3 (by decide))
  have Z3658 := (m.bitC 35 4 (by decide))
  have Z3660 := (m.bitC 35 5 (by decide))
  have Z3661 := (m.bitC 36 0 (by decide))
  have Z3663 := (m.bitC 36 1 (by decide))
  have Z3665 := (m.bitC 36 2 (by decide))
  have Z3666 := (m.bitC 36 3 (by decide))
  have Z3670 := (m.bitC 36 5 (by decide))
  have Z3689 := (m.bitC 39 0 (by decide))
  have Z3690 := (m.bitC 39 1 (by decide))
  have Z3692 := (m.bitC 39 3 (by decide))
  have Z3696 := (m.bitC 39 5 (by decide))
  have Z3706 := (m.bitC 40 5 (by decide))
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
  have Z3735 := (m.bitC 44 1 (by decide))
  have Z3739 := (m.bitC 44 4 (by decide))
  have Z3750 := (m.bitC 46 0 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3757 := (m.bitC 46 5 (by decide))
  have Z3758 := (m.bitC 47 0 (by decide))
  have Z3759 := (m.bitC 47 1 (by decide))
  have Z3760 := (m.bitC 47 2 (by decide))
  have Z3761 := (m.bitC 47 3 (by decide))
  have Z3762 := (m.bitC 47 4 (by decide))
  have Z3763 := (m.conC 10 (by decide))
  have Z3775 := (m.bitC 49 0 (by decide))
  have Z3776 := (m.bitC 49 1 (by decide))
  have Z3778 := (m.bitC 49 2 (by decide))
  have Z3780 := (m.bitC 49 3 (by decide))
  have Z3784 := (m.bitC 50 0 (by decide))
  have Z3786 := (m.bitC 50 1 (by decide))
  have Z3787 := (m.bitC 50 2 (by decide))
  have Z3789 := (m.bitC 50 3 (by decide))
  have Z3791 := (m.bitC 50 4 (by decide))
  have Z3792 := (m.bitC 50 5 (by decide))
  have Z3810 := (m.bitC 53 0 (by decide))
  have Z3816 := (m.bitC 53 4 (by decide))
  have Z3817 := (m.bitC 53 5 (by decide))
  have Z3818 := (m.bitC 54 0 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3824 := (m.bitC 54 4 (by decide))
  have Z3825 := (m.bitC 54 5 (by decide))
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
  have Z3880 := (m.bitC 62 0 (by decide))
  have Z3881 := (m.conC 6 (by decide))
  have Z3882 := (m.bitC 62 1 (by decide))
  have Z3883 := (m.bitC 62 2 (by decide))
  have Z3884 := (m.bitC 62 3 (by decide))
  have Z3885 := (m.bitC 62 4 (by decide))
  have Z3886 := (m.bitC 62 5 (by decide))
  have Z3893 := (m.unitC 4 0 (by decide))
  have Z3894 := (m.unitC 4 1 (by decide))
  have Z3895 := (m.pairC 1 0 2 0 (by decide))
  have Z3896 := (m.pairC 1 0 2 1 (by decide))
  have Z3897 := (m.pairC 1 1 2 0 (by decide))
  have Z3898 := (m.pairC 1 1 2 1 (by decide))
  have Z3899 := (m.pairC 1 0 7 0 (by decide))
  have Z3900 := (m.pairC 1 0 7 1 (by decide))
  have Z3901 := (m.pairC 1 1 7 0 (by decide))
  have Z3902 := (m.pairC 1 1 7 1 (by decide))
  have Z3903 := (m.pairC 1 0 11 0 (by decide))
  have Z3904 := (m.pairC 1 1 11 0 (by decide))
  have Z3907 := (m.pairC 1 0 25 0 (by decide))
  have Z3908 := (m.pairC 1 1 25 0 (by decide))
  have Z3909 := (m.pairC 1 0 26 0 (by decide))
  have Z3910 := (m.pairC 1 1 26 0 (by decide))
  have Z3911 := (m.pairC 1 0 28 0 (by decide))
  have Z3912 := (m.pairC 1 1 28 0 (by decide))
  have Z3915 := (m.pairC 1 0 35 0 (by decide))
  have Z3916 := (m.pairC 1 1 35 0 (by decide))
  have Z3917 := (m.pairC 1 0 41 0 (by decide))
  have Z3918 := (m.pairC 1 1 41 0 (by decide))
  have Z3919 := (m.pairC 1 0 42 0 (by decide))
  have Z3920 := (m.pairC 1 1 42 0 (by decide))
  have Z3921 := (m.pairC 1 0 44 0 (by decide))
  have Z3922 := (m.pairC 1 1 44 0 (by decide))
  have Z3923 := (m.pairC 1 0 47 0 (by decide))
  have Z3924 := (m.pairC 1 1 47 0 (by decide))
  have Z3925 := (m.pairC 1 0 49 0 (by decide))
  have Z3926 := (m.pairC 1 1 49 0 (by decide))
  have Z3927 := (m.pairC 1 0 50 0 (by decide))
  have Z3928 := (m.pairC 1 1 50 0 (by decide))
  have Z3929 := (m.pairC 1 0 52 0 (by decide))
  have Z3930 := (m.pairC 1 1 52 0 (by decide))
  have Z3931 := (m.pairC 1 0 55 0 (by decide))
  have Z3932 := (m.pairC 1 1 55 0 (by decide))
  have Z3933 := (m.pairC 1 0 59 0 (by decide))
  have Z3934 := (m.pairC 1 1 59 0 (by decide))
  have Z3935 := (m.pairC 1 0 61 0 (by decide))
  have Z3936 := (m.pairC 1 1 61 0 (by decide))
  have Z3939 := (m.pairC 2 0 7 0 (by decide))
  have Z3940 := (m.pairC 2 0 7 1 (by decide))
  have Z3941 := (m.pairC 2 1 7 0 (by decide))
  have Z3942 := (m.pairC 2 1 7 1 (by decide))
  have Z3943 := (m.pairC 2 0 11 0 (by decide))
  have Z3944 := (m.pairC 2 1 11 0 (by decide))
  have Z3947 := (m.pairC 2 0 25 0 (by decide))
  have Z3948 := (m.pairC 2 1 25 0 (by decide))
  have Z3949 := (m.pairC 2 0 26 0 (by decide))
  have Z3950 := (m.pairC 2 1 26 0 (by decide))
  have Z3951 := (m.pairC 2 0 28 0 (by decide))
  have Z3952 := (m.pairC 2 1 28 0 (by decide))
  have Z3955 := (m.pairC 2 0 35 0 (by decide))
  have Z3956 := (m.pairC 2 1 35 0 (by decide))
  have Z3957 := (m.pairC 2 0 41 0 (by decide))
  have Z3958 := (m.pairC 2 1 41 0 (by decide))
  have Z3959 := (m.pairC 2 0 42 0 (by decide))
  have Z3960 := (m.pairC 2 1 42 0 (by decide))
  have Z3961 := (m.pairC 2 0 44 0 (by decide))
  have Z3962 := (m.pairC 2 1 44 0 (by decide))
  have Z3963 := (m.pairC 2 0 47 0 (by decide))
  have Z3964 := (m.pairC 2 1 47 0 (by decide))
  have Z3965 := (m.pairC 2 0 49 0 (by decide))
  have Z3966 := (m.pairC 2 1 49 0 (by decide))
  have Z3967 := (m.pairC 2 0 50 0 (by decide))
  have Z3968 := (m.pairC 2 1 50 0 (by decide))
  have Z3969 := (m.pairC 2 0 52 0 (by decide))
  have Z3970 := (m.pairC 2 1 52 0 (by decide))
  have Z3971 := (m.pairC 2 0 55 0 (by decide))
  have Z3972 := (m.pairC 2 1 55 0 (by decide))
  have Z3973 := (m.pairC 2 0 59 0 (by decide))
  have Z3974 := (m.pairC 2 1 59 0 (by decide))
  have Z3975 := (m.pairC 2 0 61 0 (by decide))
  have Z3976 := (m.pairC 2 1 61 0 (by decide))
  have Z3979 := (m.pairC 7 0 11 0 (by decide))
  have Z3980 := (m.pairC 7 1 11 0 (by decide))
  have Z3983 := (m.pairC 7 0 25 0 (by decide))
  have Z3984 := (m.pairC 7 1 25 0 (by decide))
  have Z3985 := (m.pairC 7 0 26 0 (by decide))
  have Z3986 := (m.pairC 7 1 26 0 (by decide))
  have Z3987 := (m.pairC 7 0 28 0 (by decide))
  have Z3988 := (m.pairC 7 1 28 0 (by decide))
  have Z3991 := (m.pairC 7 0 35 0 (by decide))
  have Z3992 := (m.pairC 7 1 35 0 (by decide))
  have Z3993 := (m.pairC 7 0 41 0 (by decide))
  have Z3994 := (m.pairC 7 1 41 0 (by decide))
  have Z3995 := (m.pairC 7 0 42 0 (by decide))
  have Z3996 := (m.pairC 7 1 42 0 (by decide))
  have Z3997 := (m.pairC 7 0 44 0 (by decide))
  have Z3998 := (m.pairC 7 1 44 0 (by decide))
  have Z3999 := (m.pairC 7 0 47 0 (by decide))
  have Z4000 := (m.pairC 7 1 47 0 (by decide))
  have Z4001 := (m.pairC 7 0 49 0 (by decide))
  have Z4002 := (m.pairC 7 1 49 0 (by decide))
  have Z4003 := (m.pairC 7 0 50 0 (by decide))
  have Z4004 := (m.pairC 7 1 50 0 (by decide))
  have Z4005 := (m.pairC 7 0 52 0 (by decide))
  have Z4006 := (m.pairC 7 1 52 0 (by decide))
  have Z4007 := (m.pairC 7 0 55 0 (by decide))
  have Z4008 := (m.pairC 7 1 55 0 (by decide))
  have Z4009 := (m.pairC 7 0 59 0 (by decide))
  have Z4010 := (m.pairC 7 1 59 0 (by decide))
  have Z4011 := (m.pairC 7 0 61 0 (by decide))
  have Z4012 := (m.pairC 7 1 61 0 (by decide))
  have Z4016 := (m.pairC 11 0 25 0 (by decide))
  have Z4017 := (m.pairC 11 0 26 0 (by decide))
  have Z4018 := (m.pairC 11 0 28 0 (by decide))
  have Z4020 := (m.pairC 11 0 35 0 (by decide))
  have Z4021 := (m.pairC 11 0 41 0 (by decide))
  have Z4022 := (m.pairC 11 0 42 0 (by decide))
  have Z4023 := (m.pairC 11 0 44 0 (by decide))
  have Z4024 := (m.pairC 11 0 47 0 (by decide))
  have Z4025 := (m.pairC 11 0 49 0 (by decide))
  have Z4026 := (m.pairC 11 0 50 0 (by decide))
  have Z4027 := (m.pairC 11 0 52 0 (by decide))
  have Z4028 := (m.pairC 11 0 55 0 (by decide))
  have Z4029 := (m.pairC 11 0 59 0 (by decide))
  have Z4030 := (m.pairC 11 0 61 0 (by decide))
  have Z4048 := (m.pairC 25 0 26 0 (by decide))
  have Z4049 := (m.pairC 25 0 28 0 (by decide))
  have Z4051 := (m.pairC 25 0 35 0 (by decide))
  have Z4052 := (m.pairC 25 0 41 0 (by decide))
  have Z4053 := (m.pairC 25 0 42 0 (by decide))
  have Z4054 := (m.pairC 25 0 44 0 (by decide))
  have Z4055 := (m.pairC 25 0 47 0 (by decide))
  have Z4056 := (m.pairC 25 0 49 0 (by decide))
  have Z4057 := (m.pairC 25 0 50 0 (by decide))
  have Z4058 := (m.pairC 25 0 52 0 (by decide))
  have Z4059 := (m.pairC 25 0 55 0 (by decide))
  have Z4060 := (m.pairC 25 0 59 0 (by decide))
  have Z4061 := (m.pairC 25 0 61 0 (by decide))
  have Z4063 := (m.pairC 26 0 28 0 (by decide))
  have Z4065 := (m.pairC 26 0 35 0 (by decide))
  have Z4066 := (m.pairC 26 0 41 0 (by decide))
  have Z4067 := (m.pairC 26 0 42 0 (by decide))
  have Z4068 := (m.pairC 26 0 44 0 (by decide))
  have Z4069 := (m.pairC 26 0 47 0 (by decide))
  have Z4070 := (m.pairC 26 0 49 0 (by decide))
  have Z4071 := (m.pairC 26 0 50 0 (by decide))
  have Z4072 := (m.pairC 26 0 52 0 (by decide))
  have Z4073 := (m.pairC 26 0 55 0 (by decide))
  have Z4074 := (m.pairC 26 0 59 0 (by decide))
  have Z4075 := (m.pairC 26 0 61 0 (by decide))
  have Z4078 := (m.pairC 28 0 35 0 (by decide))
  have Z4079 := (m.pairC 28 0 41 0 (by decide))
  have Z4080 := (m.pairC 28 0 42 0 (by decide))
  have Z4081 := (m.pairC 28 0 44 0 (by decide))
  have Z4082 := (m.pairC 28 0 47 0 (by decide))
  have Z4083 := (m.pairC 28 0 49 0 (by decide))
  have Z4084 := (m.pairC 28 0 50 0 (by decide))
  have Z4085 := (m.pairC 28 0 52 0 (by decide))
  have Z4086 := (m.pairC 28 0 55 0 (by decide))
  have Z4087 := (m.pairC 28 0 59 0 (by decide))
  have Z4088 := (m.pairC 28 0 61 0 (by decide))
  have Z4102 := (m.pairC 35 0 41 0 (by decide))
  have Z4103 := (m.pairC 35 0 42 0 (by decide))
  have Z4104 := (m.pairC 35 0 44 0 (by decide))
  have Z4105 := (m.pairC 35 0 47 0 (by decide))
  have Z4106 := (m.pairC 35 0 49 0 (by decide))
  have Z4107 := (m.pairC 35 0 50 0 (by decide))
  have Z4108 := (m.pairC 35 0 52 0 (by decide))
  have Z4109 := (m.pairC 35 0 55 0 (by decide))
  have Z4110 := (m.pairC 35 0 59 0 (by decide))
  have Z4111 := (m.pairC 35 0 61 0 (by decide))
  have Z4113 := (m.pairC 41 0 42 0 (by decide))
  have Z4114 := (m.pairC 41 0 44 0 (by decide))
  have Z4115 := (m.pairC 41 0 47 0 (by decide))
  have Z4116 := (m.pairC 41 0 49 0 (by decide))
  have Z4117 := (m.pairC 41 0 50 0 (by decide))
  have Z4118 := (m.pairC 41 0 52 0 (by decide))
  have Z4119 := (m.pairC 41 0 55 0 (by decide))
  have Z4120 := (m.pairC 41 0 59 0 (by decide))
  have Z4121 := (m.pairC 41 0 61 0 (by decide))
  have Z4123 := (m.pairC 42 0 44 0 (by decide))
  have Z4124 := (m.pairC 42 0 47 0 (by decide))
  have Z4125 := (m.pairC 42 0 49 0 (by decide))
  have Z4126 := (m.pairC 42 0 50 0 (by decide))
  have Z4127 := (m.pairC 42 0 52 0 (by decide))
  have Z4128 := (m.pairC 42 0 55 0 (by decide))
  have Z4129 := (m.pairC 42 0 59 0 (by decide))
  have Z4130 := (m.pairC 42 0 61 0 (by decide))
  have Z4132 := (m.pairC 44 0 47 0 (by decide))
  have Z4133 := (m.pairC 44 0 49 0 (by decide))
  have Z4134 := (m.pairC 44 0 50 0 (by decide))
  have Z4135 := (m.pairC 44 0 52 0 (by decide))
  have Z4136 := (m.pairC 44 0 55 0 (by decide))
  have Z4137 := (m.pairC 44 0 59 0 (by decide))
  have Z4138 := (m.pairC 44 0 61 0 (by decide))
  have Z4140 := (m.pairC 47 0 49 0 (by decide))
  have Z4141 := (m.pairC 47 0 50 0 (by decide))
  have Z4142 := (m.pairC 47 0 52 0 (by decide))
  have Z4143 := (m.pairC 47 0 55 0 (by decide))
  have Z4144 := (m.pairC 47 0 59 0 (by decide))
  have Z4145 := (m.pairC 47 0 61 0 (by decide))
  have Z4147 := (m.pairC 49 0 50 0 (by decide))
  have Z4148 := (m.pairC 49 0 52 0 (by decide))
  have Z4149 := (m.pairC 49 0 55 0 (by decide))
  have Z4150 := (m.pairC 49 0 59 0 (by decide))
  have Z4151 := (m.pairC 49 0 61 0 (by decide))
  have Z4153 := (m.pairC 50 0 52 0 (by decide))
  have Z4154 := (m.pairC 50 0 55 0 (by decide))
  have Z4155 := (m.pairC 50 0 59 0 (by decide))
  have Z4156 := (m.pairC 50 0 61 0 (by decide))
  have Z4158 := (m.pairC 52 0 55 0 (by decide))
  have Z4159 := (m.pairC 52 0 59 0 (by decide))
  have Z4160 := (m.pairC 52 0 61 0 (by decide))
  have Z4162 := (m.pairC 55 0 59 0 (by decide))
  have Z4163 := (m.pairC 55 0 61 0 (by decide))
  have Z4165 := (m.pairC 59 0 61 0 (by decide))
  intro h32 h44 h46 h53 h58 h59 h63 h64 h84 h96 h122 h125
  have u32 := posOk (f:=f) (i:=32) ((cell (p:=z) (x:=31) (s:=0) (by decide) (by decide)).mpr h32)
  have u44 := negOk (f:=f) (i:=44) (fun eq => h44 ((cell (p:=z) (x:=43) (s:=0) (by decide) (by decide)).mp eq))
  have u46 := negOk (f:=f) (i:=46) (fun eq => h46 ((cell (p:=z) (x:=45) (s:=0) (by decide) (by decide)).mp eq))
  have u53 := negOk (f:=f) (i:=53) (fun eq => h53 ((cell (p:=z) (x:=52) (s:=0) (by decide) (by decide)).mp eq))
  have u58 := negOk (f:=f) (i:=58) (fun eq => h58 ((cell (p:=z) (x:=57) (s:=0) (by decide) (by decide)).mp eq))
  have u59 := negOk (f:=f) (i:=59) (fun eq => h59 ((cell (p:=z) (x:=58) (s:=0) (by decide) (by decide)).mp eq))
  have u63 := posOk (f:=f) (i:=63) ((cell (p:=z) (x:=62) (s:=0) (by decide) (by decide)).mpr h63)
  have u64 := negOk (f:=f) (i:=64) (fun eq => h64 ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mp eq))
  have u84 := posOk (f:=f) (i:=84) ((cell (p:=z) (x:=19) (s:=1) (by decide) (by decide)).mpr h84)
  have u96 := negOk (f:=f) (i:=96) (fun eq => h96 ((cell (p:=z) (x:=31) (s:=1) (by decide) (by decide)).mp eq))
  have u122 := negOk (f:=f) (i:=122) (fun eq => h122 ((cell (p:=z) (x:=57) (s:=1) (by decide) (by decide)).mp eq))
  have u125 := posOk (f:=f) (i:=125) ((cell (p:=z) (x:=60) (s:=1) (by decide) (by decide)).mpr h125)
  have u1 := Z1
  have u65 := Z2
  have u6 := Z247
  have u70 := Z248
  have u7 := Z281
  have u71 := Z282
  have u20 := (R u84 Z951 84)
  have u57 := Z2912
  have u121 := Z2913
  have u123 := (R u125 (R u121 Z2935 121) 125)
  have u113 := (R u125 (R u121 Z2939 121) 125)
  have u105 := (R u125 (R u121 Z2940 121) 125)
  have u89 := (R u125 (R u121 Z2941 121) 125)
  have u61 := (R u125 Z3105 125)
  have u127 := (R u63 Z3211 63)
  have u5 := Z3893
  have u69 := Z3894
  have good : Claims4 f s2471401 := ⟨⟨⟨⟨⟨⟨(R u1 Z5 1),Z3317,(R u1 Z5 1),(R u1 Z5 1)⟩,⟨Z876,Z3965,Z876,Z876⟩,(R u1 Z1655 1),Z2393⟩,⟨⟨(R u71 Z301 71),Z3540,(R u71 Z301 71),(R u71 Z301 71)⟩,⟨(R u6 Z1074 6),Z4057,(R u6 Z1074 6),(R u6 Z1074 6)⟩,(R Z1820 u44 44),Z2594⟩,⟨⟨Z496,Z3721,Z496,Z496⟩,⟨(R Z1293 u58 58),(R Z4142 u53 53),(R Z1293 u58 58),(R Z1293 u58 58)⟩,(R u71 Z2003 71),(R Z2776 u53 53)⟩,⟨⟨(R u70 Z673 70),Z3883,(R u70 Z673 70),(R u70 Z673 70)⟩,(R u32 Z1484 32),(R (R Z2219 u105 105) u123 123),Z2905⟩⟩,⟨⟨⟨(R (R u65 Z34 65) u69 69),Z3351,(R (R u65 Z34 65) u69 69),(R (R u65 Z34 65) u69 69)⟩,⟨(R u84 Z928 84),Z3985,(R u84 Z928 84),(R u84 Z928 84)⟩,Z1707,(R Z2433 u127 127)⟩,⟨⟨(R u71 (R u70 Z343 70) 71),Z3579,(R u71 (R u70 Z343 70) 71),(R u71 (R u70 Z343 70) 71)⟩,⟨(R u7 Z1116 7),Z4075,(R u7 Z1116 7),(R u7 Z1116 7)⟩,Z1846,(R Z2643 u113 113)⟩,⟨⟨Z528,Z3776,Z528,Z528⟩,⟨Z1336,Z4162,Z1336,Z1336⟩,Z2045,Z2794⟩,⟨⟨(R u7 Z706 7),Z3909,(R u7 Z706 7),(R u7 Z706 7)⟩,Z1514,Z2262,(R (R (R Z3078 u44 44) u58 58) u64 64)⟩⟩,⟨⟨⟨(R u71 (R u65 Z126 65) 71),Z3413,(R u71 (R u65 Z126 65) 71),(R u71 (R u65 Z126 65) 71)⟩,⟨(R u84 Z987 84),Z4003,(R u84 Z987 84),(R u84 Z987 84)⟩,Z1745,Z2483⟩,⟨⟨Z421,Z3632,Z421,Z421⟩,⟨(R u71 Z1152 71),Z4106,(R u71 Z1152 71),(R u71 Z1152 71)⟩,(R u6 Z1912 6),Z2675⟩,⟨⟨Z575,Z3826,Z575,Z575⟩,(R u32 Z1376 32),(R u57 Z2081 57),Z2835⟩,⟨⟨(R u32 Z751 32),Z3927,(R u32 Z751 32),(R u32 Z751 32)⟩,(R u63 (R u32 Z1544 32) 63),(R (R Z2297 u46 46) u61 61),(R u125 (R u121 Z3150 121) 125)⟩⟩,⟨⟨⟨(R u70 Z272 70),Z3443,(R u70 Z272 70),(R u70 Z272 70)⟩,⟨Z1035,Z4023,Z1035,Z1035⟩,Z1777,Z2554⟩,⟨⟨Z460,Z3666,Z460,Z460⟩,⟨(R u57 Z1226 57),Z4124,(R u57 Z1226 57),(R u57 Z1226 57)⟩,(R u7 Z1967 7),(R u84 Z2691 84)⟩,⟨⟨Z619,Z3861,Z619,Z619⟩,(R u84 Z1415 84),(R (R Z2166 u105 105) u122 122),Z2878⟩,⟨⟨(R u1 Z806 1),Z3947,(R u1 Z806 1),(R u1 Z806 1)⟩,(R u32 Z1592 32),Z2372,(R Z3210 u122 122)⟩⟩⟩,⟨⟨⟨⟨(R u1 Z15 1),Z3321,(R u1 Z15 1),(R u1 Z15 1)⟩,⟨(R u84 Z884 84),(R Z3969 u53 53),(R u84 Z884 84),(R u84 Z884 84)⟩,(R u65 Z1670 65),(R u63 Z2398 63)⟩,⟨⟨(R u71 Z309 71),Z3550,(R u71 Z309 71),(R u71 Z309 71)⟩,⟨(R u70 Z1089 70),Z4061,(R u70 Z1089 70),(R u70 Z1089 70)⟩,(R Z1824 u44 44),Z2606⟩,⟨⟨Z504,Z3735,Z504,Z504⟩,⟨Z1309,Z4147,Z1309,Z1309⟩,Z2016,Z2781⟩,⟨⟨(R u70 Z679 70),Z3895,(R u70 Z679 70),(R u70 Z679 70)⟩,Z1490,Z2250,Z2909⟩⟩,⟨⟨⟨(R u6 (R u1 Z41 1) 6),Z3373,(R u6 (R u1 Z41 1) 6),(R u6 (R u1 Z41 1) 6)⟩,⟨Z935,Z3991,Z935,Z935⟩,Z1721,(R (R (R Z2456 u44 44) u46 46) u64 64)⟩,⟨⟨(R u1 Z370 1),Z3596,(R u1 Z370 1),(R u1 Z370 1)⟩,⟨(R u7 Z1124 7),Z4081,(R u7 Z1124 7),(R u7 Z1124 7)⟩,Z1850,Z2647⟩,⟨⟨(R Z549 u44 44),Z3786,(R Z549 u44 44),(R Z549 u44 44)⟩,(R Z1346 u59 59),Z2054,Z2801⟩,⟨⟨(R u71 Z721 71),Z3915,(R u71 Z721 71),(R u71 Z721 71)⟩,(R Z1529 u96 96),Z2266,Z3098⟩⟩,⟨⟨⟨(R Z164 u20 20),Z3422,(R Z164 u20 20),(R Z164 u20 20)⟩,⟨(R u84 Z994 84),Z4007,(R u84 Z994 84),(R u84 Z994 84)⟩,Z1751,Z2487⟩,⟨⟨Z433,Z3644,Z433,Z433⟩,⟨Z1158,Z4110,Z1158,Z1158⟩,(R u6 Z1924 6),Z2679⟩,⟨⟨Z580,Z3830,Z580,Z580⟩,(R u32 Z1382 32),Z2126,Z2844⟩,⟨⟨Z761,Z3931,Z761,Z761⟩,(R u63 Z1552 63),(R u125 Z2318 125),(R (R (R Z3180 u58 58) u61 61) u64 64)⟩⟩,⟨⟨⟨(R u70 Z277 70),Z3470,(R u70 Z277 70),(R u70 Z277 70)⟩,⟨Z1048,(R Z4027 u53 53),Z1048,Z1048⟩,Z1784,(R Z2563 u58 58)⟩,⟨⟨Z469,Z3692,Z469,Z469⟩,⟨(R u57 Z1234 57),Z4128,(R u57 Z1234 57),(R u57 Z1234 57)⟩,(R u7 Z1974 7),(R u125 Z2728 125)⟩,⟨⟨Z633,Z3866,Z633,Z633⟩,(R Z1424 u96 96),Z2170,(R Z2884 u64 64)⟩,⟨⟨(R u65 Z821 65),Z3951,(R u65 Z821 65),(R u65 Z821 65)⟩,(R u32 Z1601 32),Z2380,(R (R u63 (R (R Z3234 u59 59) u61 61) 63) u64 64)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),Z3327,(R u65 Z22 65),(R u65 Z22 65)⟩,⟨Z898,Z3973,Z898,Z898⟩,Z1693,Z2409⟩,⟨⟨(R u71 Z313 71),Z3568,(R u71 Z313 71),(R u71 Z313 71)⟩,⟨(R u70 Z1097 70),Z4067,(R u70 Z1097 70),(R u70 Z1097 70)⟩,Z1829,(R Z2618 u59 59)⟩,⟨⟨Z512,Z3757,Z512,Z512⟩,⟨(R (R Z1318 u89 89) u122 122),Z4151,(R (R Z1318 u89 89) u122 122),(R (R Z1318 u89 89) u122 122)⟩,Z2025,Z2785⟩,⟨⟨(R u7 Z691 7),Z3899,(R u7 Z691 7),(R u7 Z691 7)⟩,(R u32 Z1494 32),Z2254,(R u57 Z2927 57)⟩⟩,⟨⟨⟨(R u70 (R u65 Z67 65) 70),Z3380,(R u70 (R u65 Z67 65) 70),(R u70 (R u65 Z67 65) 70)⟩,⟨Z950,Z3995,Z950,Z950⟩,Z1730,(R (R (R Z2461 u44 44) u46 46) u64 64)⟩,⟨⟨(R u1 Z382 1),Z3615,(R u1 Z382 1),(R u1 Z382 1)⟩,⟨(R u7 Z1130 7),(R Z4085 u53 53),(R u7 Z1130 7),(R u7 Z1130 7)⟩,(R (R Z1876 u5 5) u53 53),Z2652⟩,⟨⟨(R Z553 u44 44),Z3792,(R Z553 u44 44),(R Z553 u44 44)⟩,Z1356,Z2063,(R u63 Z2811 63)⟩,⟨⟨(R u71 Z729 71),Z3919,(R u71 Z729 71),(R u71 Z729 71)⟩,Z1534,Z2270,(R (R Z3102 u122 122) u123 123)⟩⟩,⟨⟨⟨(R u6 Z256 6),Z3430,(R u6 Z256 6),(R u6 Z256 6)⟩,⟨(R u84 Z1001 84),Z4011,(R u84 Z1001 84),(R u84 Z1001 84)⟩,Z1760,(R u57 Z2502 57)⟩,⟨⟨Z442,Z3653,Z442,Z442⟩,⟨(R Z1186 u20 20),Z4115,(R Z1186 u20 20),(R Z1186 u20 20)⟩,(R u70 Z1946 70),(R u84 Z2683 84)⟩,⟨⟨(R Z601 u5 5),Z3837,(R Z601 u5 5),(R Z601 u5 5)⟩,Z1391,(R (R Z2142 u46 46) u58 58),(R Z2856 u127 127)⟩,⟨⟨(R Z786 u96 96),Z3935,(R Z786 u96 96),(R Z786 u96 96)⟩,(R (R Z1582 u96 96) u127 127),Z2358,(R (R (R Z3184 u46 46) u58 58) u64 64)⟩⟩,⟨⟨⟨(R u7 Z285 7),Z3491,(R u7 Z285 7),(R u7 Z285 7)⟩,⟨Z1057,Z4048,Z1057,Z1057⟩,Z1795,Z2579⟩,⟨⟨Z477,Z3708,Z477,Z477⟩,⟨Z1274,Z4133,Z1274,Z1274⟩,(R u71 Z1988 71),Z2753⟩,⟨⟨(R u6 Z644 6),Z3875,(R u6 Z644 6),(R u6 Z644 6)⟩,(R Z1451 u61 61),(R (R Z2193 u44 44) u59 59),Z2889⟩,⟨⟨Z845,Z3957,Z845,Z845⟩,(R (R u32 Z1611 32) u64 64),Z2384,Z3301⟩⟩⟩,⟨⟨⟨⟨(R u65 Z27 65),Z3335,(R u65 Z27 65),(R u65 Z27 65)⟩,⟨(R Z919 u20 20),Z3979,(R Z919 u20 20),(R Z919 u20 20)⟩,Z1699,Z2415⟩,⟨⟨(R u7 (R u6 Z317 6) 7),Z3574,(R u7 (R u6 Z317 6) 7),(R u7 (R u6 Z317 6) 7)⟩,⟨(R u70 Z1103 70),Z4071,(R u70 Z1103 70),(R u70 Z1103 70)⟩,Z1838,Z2630⟩,⟨⟨Z521,Z3761,Z521,Z521⟩,⟨Z1322,Z4156,Z1322,Z1322⟩,Z2035,Z2790⟩,⟨⟨(R u7 Z700 7),Z3903,(R u7 Z700 7),(R u7 Z700 7)⟩,Z1500,Z2258,(R (R (R (R Z3073 u44 44) u58 58) u59 59) u64 64)⟩⟩,⟨⟨⟨(R u7 (R u1 Z100 1) 7),Z3386,(R u7 (R u1 Z100 1) 7),(R u7 (R u1 Z100 1) 7)⟩,⟨(R u84 Z981 84),Z3999,(R u84 Z981 84),(R u84 Z981 84)⟩,Z1741,Z2471⟩,⟨⟨(R u65 Z396 65),Z3619,(R u65 Z396 65),(R u65 Z396 65)⟩,⟨(R u71 Z1144 71),Z4102,(R u71 Z1144 71),(R u71 Z1144 71)⟩,(R Z1900 u69 69),Z2659⟩,⟨⟨Z560,Z3818,Z560,Z560⟩,(R (R Z1372 u89 89) u123 123),(R u57 Z2074 57),(R u63 Z2823 63)⟩,⟨⟨Z739,Z3923,Z739,Z739⟩,(R u32 Z1539 32),Z2274,(R u125 (R u121 Z3137 121) 125)⟩⟩,⟨⟨⟨(R u6 Z262 6),Z3436,(R u6 Z262 6),(R u6 Z262 6)⟩,⟨Z1006,Z4018,Z1006,Z1006⟩,Z1772,Z2545⟩,⟨⟨Z453,Z3660,Z453,Z453⟩,⟨(R Z1213 u96 96),Z4119,(R Z1213 u96 96),(R Z1213 u96 96)⟩,(R u70 Z1951 70),Z2687⟩,⟨⟨Z610,Z3854,Z610,Z610⟩,Z1405,Z2158,Z2863⟩,⟨⟨(R u1 Z795 1),Z3941,(R u1 Z795 1),(R u1 Z795 1)⟩,(R Z1586 u127 127),Z2362,(R u125 Z3192 125)⟩⟩,⟨⟨⟨(R u7 Z294 7),Z3505,(R u7 Z294 7),(R u7 Z294 7)⟩,⟨(R u6 Z1067 6),Z4053,(R u6 Z1067 6),(R u6 Z1067 6)⟩,Z1800,(R (R Z2589 u113 113) u122 122)⟩,⟨⟨Z484,Z3715,Z484,Z484⟩,⟨Z1283,Z4137,Z1283,Z1283⟩,(R u71 Z1997 71),Z2767⟩,⟨⟨(R u70 Z664 70),Z3879,(R u70 Z664 70),(R u70 Z664 70)⟩,(R Z1475 u89 89),Z2203,Z2895⟩,⟨⟨(R Z868 u20 20),Z3961,(R Z868 u20 20),(R Z868 u20 20)⟩,(R u1 Z1647 1),(R u63 Z2388 63),(R (R Z3312 u96 96) u127 127)⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z9 1),Z3318,(R u1 Z9 1),(R u1 Z9 1)⟩,⟨Z878,Z3966,Z878,Z878⟩,(R u1 Z1656 1),(R u63 Z2394 63)⟩,⟨⟨(R u71 Z302 71),Z3545,(R u71 Z302 71),(R u71 Z302 71)⟩,⟨(R u6 Z1076 6),(R Z4058 u53 53),(R u6 Z1076 6),(R u6 Z1076 6)⟩,(R Z1821 u44 44),Z2595⟩,⟨⟨Z500,Z3722,Z500,Z500⟩,⟨(R Z1294 u58 58),Z4143,(R Z1294 u58 58),(R Z1294 u58 58)⟩,(R u71 Z2004 71),(R Z2777 u53 53)⟩,⟨⟨(R u70 Z674 70),Z3884,(R u70 Z674 70),(R u70 Z674 70)⟩,(R u32 Z1485 32),(R (R Z2220 u105 105) u123 123),Z2906⟩⟩,⟨⟨⟨Z35,Z3352,Z35,Z35⟩,⟨(R u84 Z929 84),Z3986,(R u84 Z929 84),(R u84 Z929 84)⟩,Z1710,(R Z2434 u127 127)⟩,⟨⟨(R u71 (R u70 Z344 70) 71),Z3589,(R u71 (R u70 Z344 70) 71),(R u71 (R u70 Z344 70) 71)⟩,⟨(R u7 Z1118 7),Z4078,(R u7 Z1118 7),(R u7 Z1118 7)⟩,Z1847,(R (R Z2644 u113 113) u123 123)⟩,⟨⟨Z530,Z3778,Z530,Z530⟩,⟨Z1339,Z4163,Z1339,Z1339⟩,Z2048,Z2796⟩,⟨⟨(R u71 Z714 71),Z3910,(R u71 Z714 71),(R u71 Z714 71)⟩,Z1525,Z2263,Z3095⟩⟩,⟨⟨⟨(R u71 (R u65 Z127 65) 71),Z3415,(R u71 (R u65 Z127 65) 71),(R u71 (R u65 Z127 65) 71)⟩,⟨(R u84 Z988 84),Z4004,(R u84 Z988 84),(R u84 Z988 84)⟩,Z1746,Z2484⟩,⟨⟨Z424,Z3633,Z424,Z424⟩,⟨(R u71 Z1153 71),Z4107,(R u71 Z1153 71),(R u71 Z1153 71)⟩,(R u6 Z1915 6),Z2676⟩,⟨⟨Z577,Z3827,Z577,Z577⟩,Z1378,(R u57 Z2083 57),Z2836⟩,⟨⟨Z752,Z3928,Z752,Z752⟩,(R u63 Z1547 63),(R (R Z2299 u46 46) u61 61),(R (R u125 Z3155 125) u127 127)⟩⟩,⟨⟨⟨(R u70 Z273 70),Z3445,(R u70 Z273 70),(R u70 Z273 70)⟩,⟨Z1037,Z4024,Z1037,Z1037⟩,Z1778,Z2557⟩,⟨⟨Z463,Z3670,Z463,Z463⟩,⟨(R u57 Z1229 57),Z4125,(R u57 Z1229 57),(R u57 Z1229 57)⟩,(R u7 Z1968 7),(R u84 Z2692 84)⟩,⟨⟨(R Z627 u69 69),Z3862,(R Z627 u69 69),(R Z627 u69 69)⟩,(R u84 Z1416 84),(R (R Z2167 u105 105) u122 122),(R Z2880 u64 64)⟩,⟨⟨(R u1 Z808 1),Z3948,(R u1 Z808 1),(R u1 Z808 1)⟩,(R u32 Z1593 32),Z2374,(R u63 Z3231 63)⟩⟩⟩,⟨⟨⟨⟨(R u1 Z16 1),Z3322,(R u1 Z16 1),(R u1 Z16 1)⟩,⟨(R u84 Z886 84),(R Z3970 u53 53),(R u84 Z886 84),(R u84 Z886 84)⟩,(R u65 Z1673 65),(R u63 Z2399 63)⟩,⟨⟨(R u71 Z310 71),Z3563,(R u71 Z310 71),(R u71 Z310 71)⟩,⟨(R u70 Z1091 70),Z4063,(R u70 Z1091 70),(R u70 Z1091 70)⟩,(R Z1825 u44 44),Z2607⟩,⟨⟨Z506,Z3739,Z506,Z506⟩,⟨Z1312,(R Z4148 u53 53),Z1312,Z1312⟩,Z2019,Z2782⟩,⟨⟨Z682,Z3896,Z682,Z682⟩,Z1491,Z2251,Z2910⟩⟩,⟨⟨⟨(R u6 (R u1 Z42 1) 6),Z3375,(R u6 (R u1 Z42 1) 6),(R u6 (R u1 Z42 1) 6)⟩,⟨Z937,Z3992,Z937,Z937⟩,Z1722,(R (R (R Z2458 u44 44) u46 46) u64 64)⟩,⟨⟨(R u1 Z373 1),Z3602,(R u1 Z373 1),(R u1 Z373 1)⟩,⟨(R u7 Z1126 7),Z4082,(R u7 Z1126 7),(R u7 Z1126 7)⟩,Z1851,Z2648⟩,⟨⟨(R Z550 u44 44),Z3787,(R Z550 u44 44),(R Z550 u44 44)⟩,(R Z1347 u59 59),Z2059,Z2803⟩,⟨⟨(R u71 Z723 71),Z3916,(R u71 Z723 71),(R u71 Z723 71)⟩,(R Z1530 u96 96),Z2267,(R (R Z3099 u122 122) u123 123)⟩⟩,⟨⟨⟨(R u84 Z187 84),Z3424,(R u84 Z187 84),(R u84 Z187 84)⟩,⟨(R u84 Z998 84),Z4008,(R u84 Z998 84),(R u84 Z998 84)⟩,Z1752,(R u57 Z2490 57)⟩,⟨⟨Z434,Z3645,Z434,Z434⟩,⟨Z1163,Z4111,Z1163,Z1163⟩,(R u70 Z1938 70),(R u84 Z2680 84)⟩,⟨⟨Z590,Z3831,Z590,Z590⟩,Z1385,(R (R (R Z2138 u44 44) u46 46) u58 58),Z2845⟩,⟨⟨Z769,Z3932,Z769,Z769⟩,(R u63 Z1553 63),(R Z2324 u105 105),(R (R (R (R Z3181 u46 46) u58 58) u61 61) u64 64)⟩⟩,⟨⟨⟨(R u70 Z278 70),Z3472,(R u70 Z278 70),(R u70 Z278 70)⟩,⟨(R Z1051 u69 69),Z4028,(R Z1051 u69 69),(R Z1051 u69 69)⟩,Z1786,(R Z2565 u58 58)⟩,⟨⟨Z472,Z3696,Z472,Z472⟩,⟨(R u57 Z1235 57),Z4129,(R u57 Z1235 57),(R u57 Z1235 57)⟩,(R u7 Z1976 7),Z2729⟩,⟨⟨(R u6 Z635 6),Z3868,(R u6 Z635 6),(R u6 Z635 6)⟩,Z1428,Z2188,(R Z2885 u64 64)⟩,⟨⟨(R u65 Z824 65),Z3952,(R u65 Z824 65),(R u65 Z824 65)⟩,(R u32 Z1608 32),Z2381,(R (R u63 (R Z3235 u61 61) 63) u64 64)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z23 65),Z3328,(R u65 Z23 65),(R u65 Z23 65)⟩,⟨Z911,Z3974,Z911,Z911⟩,Z1695,Z2410⟩,⟨⟨(R u71 (R Z314 u69 69) 71),Z3569,(R u71 (R Z314 u69 69) 71),(R u71 (R Z314 u69 69) 71)⟩,⟨(R u70 Z1099 70),Z4068,(R u70 Z1099 70),(R u70 Z1099 70)⟩,Z1832,(R Z2619 u59 59)⟩,⟨⟨Z513,Z3758,Z513,Z513⟩,⟨(R (R Z1319 u89 89) u122 122),(R Z4153 u53 53),(R (R Z1319 u89 89) u122 122),(R (R Z1319 u89 89) u122 122)⟩,Z2028,Z2786⟩,⟨⟨(R u7 Z694 7),Z3900,(R u7 Z694 7),(R u7 Z694 7)⟩,(R u32 Z1496 32),Z2255,(R u57 Z2928 57)⟩⟩,⟨⟨⟨(R u70 (R u65 Z68 65) 70),Z3382,(R u70 (R u65 Z68 65) 70),(R u70 (R u65 Z68 65) 70)⟩,⟨(R u84 Z978 84),Z3996,(R u84 Z978 84),(R u84 Z978 84)⟩,Z1731,Z2464⟩,⟨⟨(R u1 Z383 1),Z3616,(R u1 Z383 1),(R u1 Z383 1)⟩,⟨Z1132,Z4086,Z1132,Z1132⟩,Z1879,Z2653⟩,⟨⟨Z554,Z3810,Z554,Z554⟩,Z1365,(R u57 Z2067 57),Z2812⟩,⟨⟨(R u71 Z730 71),Z3920,(R u71 Z730 71),(R u71 Z730 71)⟩,(R u32 Z1535 32),Z2271,(R Z3103 u123 123)⟩⟩,⟨⟨⟨(R u6 Z257 6),Z3432,(R u6 Z257 6),(R u6 Z257 6)⟩,⟨(R u84 Z1002 84),Z4012,(R u84 Z1002 84),(R u84 Z1002 84)⟩,Z1763,(R u57 Z2503 57)⟩,⟨⟨Z443,Z3654,Z443,Z443⟩,⟨Z1193,Z4116,Z1193,Z1193⟩,(R u70 Z1947 70),Z2684⟩,⟨⟨(R Z602 u5 5),Z3839,(R Z602 u5 5),(R Z602 u5 5)⟩,(R u32 Z1394 32),(R (R (R Z2143 u44 44) u46 46) u58 58),(R Z2857 u127 127)⟩,⟨⟨(R Z789 u96 96),Z3936,(R Z789 u96 96),(R Z789 u96 96)⟩,(R (R Z1583 u96 96) u127 127),Z2359,(R u125 Z3186 125)⟩⟩,⟨⟨⟨(R u7 Z286 7),Z3498,(R u7 Z286 7),(R u7 Z286 7)⟩,⟨(R u6 Z1060 6),Z4049,(R u6 Z1060 6),(R u6 Z1060 6)⟩,Z1797,Z2583⟩,⟨⟨Z478,Z3710,Z478,Z478⟩,⟨Z1275,Z4134,Z1275,Z1275⟩,(R u71 Z1991 71),Z2764⟩,⟨⟨(R u6 Z647 6),Z3876,(R u6 Z647 6),(R u6 Z647 6)⟩,(R Z1452 u61 61),(R (R Z2194 u44 44) u59 59),Z2890⟩,⟨⟨Z854,Z3958,Z854,Z854⟩,(R (R u32 Z1612 32) u64 64),(R u63 Z2385 63),Z3302⟩⟩⟩,⟨⟨⟨⟨(R u65 Z31 65),Z3337,(R u65 Z31 65),(R u65 Z31 65)⟩,⟨(R Z921 u20 20),Z3980,(R Z921 u20 20),(R Z921 u20 20)⟩,Z1701,Z2419⟩,⟨⟨(R u7 (R u6 Z318 6) 7),Z3575,(R u7 (R u6 Z318 6) 7),(R u7 (R u6 Z318 6) 7)⟩,⟨Z1105,(R Z4072 u53 53),Z1105,Z1105⟩,Z1839,Z2639⟩,⟨⟨Z522,Z3762,Z522,Z522⟩,⟨Z1325,(R Z4158 u53 53),Z1325,Z1325⟩,Z2038,Z2791⟩,⟨⟨(R u7 Z701 7),Z3904,(R u7 Z701 7),(R u7 Z701 7)⟩,Z1506,Z2259,(R (R (R Z3074 u58 58) u59 59) u64 64)⟩⟩,⟨⟨⟨(R u7 (R u1 Z101 1) 7),Z3388,(R u7 (R u1 Z101 1) 7),(R u7 (R u1 Z101 1) 7)⟩,⟨(R u84 Z982 84),Z4000,(R u84 Z982 84),(R u84 Z982 84)⟩,Z1742,Z2472⟩,⟨⟨(R u65 Z399 65),Z3620,(R u65 Z399 65),(R u65 Z399 65)⟩,⟨(R u71 Z1146 71),Z4103,(R u71 Z1146 71),(R u71 Z1146 71)⟩,(R Z1901 u69 69),Z2661⟩,⟨⟨Z568,Z3823,Z568,Z568⟩,(R Z1373 u123 123),(R u57 Z2076 57),(R u63 Z2824 63)⟩,⟨⟨(R u32 Z745 32),Z3924,(R u32 Z745 32),(R u32 Z745 32)⟩,(R u32 Z1540 32),Z2275,(R u125 (R u121 Z3138 121) 125)⟩⟩,⟨⟨⟨(R u6 Z263 6),Z3437,(R u6 Z263 6),(R u6 Z263 6)⟩,⟨(R (R Z1027 u5 5) u53 53),Z4020,(R (R Z1027 u5 5) u53 53),(R (R Z1027 u5 5) u53 53)⟩,Z1773,Z2547⟩,⟨⟨Z454,Z3661,Z454,Z454⟩,⟨(R u57 Z1220 57),Z4120,(R u57 Z1220 57),(R u57 Z1220 57)⟩,Z1958,(R u84 Z2688 84)⟩,⟨⟨Z612,Z3858,Z612,Z612⟩,(R u84 Z1409 84),Z2161,Z2866⟩,⟨⟨(R u1 Z798 1),Z3942,(R u1 Z798 1),(R u1 Z798 1)⟩,(R u32 Z1588 32),Z2366,Z3198⟩⟩,⟨⟨⟨(R u7 Z295 7),Z3519,(R u7 Z295 7),(R u7 Z295 7)⟩,⟨(R u6 Z1069 6),Z4054,(R u6 Z1069 6),(R u6 Z1069 6)⟩,Z1802,(R (R Z2591 u113 113) u122 122)⟩,⟨⟨Z490,Z3716,Z490,Z490⟩,⟨Z1286,Z4138,Z1286,Z1286⟩,(R u71 Z1999 71),Z2768⟩,⟨⟨(R u70 Z667 70),Z3880,(R u70 Z667 70),(R u70 Z667 70)⟩,Z1481,Z2205,Z2897⟩,⟨⟨(R u84 Z872 84),Z3962,(R u84 Z872 84),(R u84 Z872 84)⟩,(R u1 Z1649 1),Z2389,(R (R Z3313 u96 96) u127 127)⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z10 1),Z3319,(R u1 Z10 1),(R u1 Z10 1)⟩,⟨Z880,Z3967,Z880,Z880⟩,(R u1 Z1659 1),Z2395⟩,⟨⟨(R u71 Z303 71),Z3546,(R u71 Z303 71),(R u71 Z303 71)⟩,⟨(R u6 Z1077 6),Z4059,(R u6 Z1077 6),(R u6 Z1077 6)⟩,Z1822,Z2600⟩,⟨⟨Z501,Z3724,Z501,Z501⟩,⟨(R Z1295 u58 58),Z4144,(R Z1295 u58 58),(R Z1295 u58 58)⟩,Z2005,(R Z2778 u53 53)⟩,⟨⟨(R u70 Z676 70),Z3885,(R u70 Z676 70),(R u70 Z676 70)⟩,Z1487,(R Z2221 u123 123),Z2907⟩⟩,⟨⟨⟨(R u6 (R u1 Z36 1) 6),Z3353,(R u6 (R u1 Z36 1) 6),(R u6 (R u1 Z36 1) 6)⟩,⟨(R u84 Z931 84),Z3987,(R u84 Z931 84),(R u84 Z931 84)⟩,Z1716,Z2435⟩,⟨⟨(R u71 (R u70 Z345 70) 71),Z3591,(R u71 (R u70 Z345 70) 71),(R u71 (R u70 Z345 70) 71)⟩,⟨(R u7 Z1120 7),Z4079,(R u7 Z1120 7),(R u7 Z1120 7)⟩,Z1848,(R Z2645 u123 123)⟩,⟨⟨Z532,Z3780,Z532,Z532⟩,⟨(R Z1344 u59 59),Z4165,(R Z1344 u59 59),(R Z1344 u59 59)⟩,Z2049,Z2797⟩,⟨⟨(R u71 Z717 71),Z3911,(R u71 Z717 71),(R u71 Z717 71)⟩,Z1526,Z2264,Z3096⟩⟩,⟨⟨⟨Z141,Z3417,Z141,Z141⟩,⟨(R u84 Z989 84),(R Z4005 u53 53),(R u84 Z989 84),(R u84 Z989 84)⟩,Z1748,Z2485⟩,⟨⟨Z425,Z3641,Z425,Z425⟩,⟨(R u71 Z1155 71),(R Z4108 u53 53),(R u71 Z1155 71),(R u71 Z1155 71)⟩,(R u6 Z1918 6),(R u84 Z2677 84)⟩,⟨⟨Z578,Z3828,Z578,Z578⟩,Z1379,Z2086,Z2838⟩,⟨⟨(R u32 Z755 32),(R Z3929 u53 53),(R u32 Z755 32),(R u32 Z755 32)⟩,(R u63 Z1549 63),(R (R Z2301 u46 46) u61 61),Z3158⟩⟩,⟨⟨⟨(R u70 Z274 70),Z3446,(R u70 Z274 70),(R u70 Z274 70)⟩,⟨Z1041,Z4025,Z1041,Z1041⟩,Z1780,Z2560⟩,⟨⟨Z466,Z3689,Z466,Z466⟩,⟨(R u57 Z1231 57),Z4126,(R u57 Z1231 57),(R u57 Z1231 57)⟩,(R u7 Z1971 7),(R u84 Z2693 84)⟩,⟨⟨(R Z628 u69 69),Z3863,(R Z628 u69 69),(R Z628 u69 69)⟩,Z1417,(R (R Z2168 u105 105) u122 122),(R Z2881 u64 64)⟩,⟨⟨(R u1 Z809 1),Z3949,(R u1 Z809 1),(R u1 Z809 1)⟩,(R u32 Z1595 32),Z2377,(R (R u63 (R (R Z3232 u59 59) u61 61) 63) u64 64)⟩⟩⟩,⟨⟨⟨⟨(R (R u1 Z18 1) u5 5),Z3323,(R (R u1 Z18 1) u5 5),(R (R u1 Z18 1) u5 5)⟩,⟨Z889,Z3971,Z889,Z889⟩,(R u65 Z1679 65),(R u63 Z2401 63)⟩,⟨⟨(R u71 Z311 71),Z3564,(R u71 Z311 71),(R u71 Z311 71)⟩,⟨(R u70 Z1093 70),Z4065,(R u70 Z1093 70),(R u70 Z1093 70)⟩,Z1826,(R Z2615 u59 59)⟩,⟨⟨Z507,Z3750,Z507,Z507⟩,⟨(R Z1316 u89 89),Z4149,(R Z1316 u89 89),(R Z1316 u89 89)⟩,Z2022,Z2783⟩,⟨⟨Z686,Z3897,Z686,Z686⟩,(R u32 Z1492 32),Z2252,Z2911⟩⟩,⟨⟨⟨(R u70 (R u65 Z62 65) 70),Z3376,(R u70 (R u65 Z62 65) 70),(R u70 (R u65 Z62 65) 70)⟩,⟨Z939,Z3993,Z939,Z939⟩,Z1724,(R (R Z2459 u46 46) u64 64)⟩,⟨⟨(R u1 Z376 1),Z3613,(R u1 Z376 1),(R u1 Z376 1)⟩,⟨(R u7 Z1127 7),Z4083,(R u7 Z1127 7),(R u7 Z1127 7)⟩,Z1852,Z2649⟩,⟨⟨(R Z551 u44 44),Z3789,(R Z551 u44 44),(R Z551 u44 44)⟩,(R Z1348 u59 59),Z2060,Z2804⟩,⟨⟨(R u71 Z726 71),Z3917,(R u71 Z726 71),(R u71 Z726 71)⟩,(R Z1531 u96 96),Z2268,(R (R Z3100 u122 122) u123 123)⟩⟩,⟨⟨⟨Z189,Z3425,Z189,Z189⟩,⟨(R u84 Z999 84),Z4009,(R u84 Z999 84),(R u84 Z999 84)⟩,Z1754,(R u57 Z2496 57)⟩,⟨⟨Z437,Z3651,Z437,Z437⟩,⟨(R u32 Z1172 32),Z4113,(R u32 Z1172 32),(R u32 Z1172 32)⟩,(R u70 Z1941 70),Z2681⟩,⟨⟨Z596,Z3833,Z596,Z596⟩,(R u32 Z1387 32),(R (R (R Z2140 u44 44) u46 46) u58 58),(R Z2853 u127 127)⟩,⟨⟨Z772,Z3933,Z772,Z772⟩,Z1571,Z2356,(R (R (R Z3182 u46 46) u61 61) u64 64)⟩⟩,⟨⟨⟨(R u70 Z279 70),Z3488,(R u70 Z279 70),(R u70 Z279 70)⟩,⟨(R Z1053 u69 69),Z4029,(R Z1053 u69 69),(R Z1053 u69 69)⟩,Z1789,(R Z2566 u58 58)⟩,⟨⟨Z473,Z3706,Z473,Z473⟩,⟨Z1269,Z4130,Z1269,Z1269⟩,(R u7 Z1977 7),(R u125 Z2735 125)⟩,⟨⟨(R u6 Z638 6),Z3873,(R u6 Z638 6),(R u6 Z638 6)⟩,Z1431,(R (R Z2191 u44 44) u59 59),Z2887⟩,⟨⟨(R u65 Z830 65),Z3955,(R u65 Z830 65),(R u65 Z830 65)⟩,(R (R u32 Z1609 32) u64 64),Z2382,(R (R u63 (R Z3236 u59 59) 63) u64 64)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),Z3331,(R u65 Z25 65),(R u65 Z25 65)⟩,⟨Z913,Z3975,Z913,Z913⟩,Z1696,Z2412⟩,⟨⟨Z315,Z3570,Z315,Z315⟩,⟨(R u70 Z1100 70),Z4069,(R u70 Z1100 70),(R u70 Z1100 70)⟩,Z1834,Z2626⟩,⟨⟨Z516,Z3759,Z516,Z516⟩,⟨(R (R Z1320 u89 89) u122 122),Z4154,(R (R Z1320 u89 89) u122 122),(R (R Z1320 u89 89) u122 122)⟩,Z2033,Z2787⟩,⟨⟨(R u7 Z695 7),Z3901,(R u7 Z695 7),(R u7 Z695 7)⟩,(R u32 Z1497 32),Z2256,(R (R (R (R u57 Z2929 57) u58 58) u59 59) u61 61)⟩⟩,⟨⟨⟨(R u7 (R u1 Z89 1) 7),Z3384,(R u7 (R u1 Z89 1) 7),(R u7 (R u1 Z89 1) 7)⟩,⟨(R u84 Z979 84),Z3997,(R u84 Z979 84),(R u84 Z979 84)⟩,Z1733,Z2467⟩,⟨⟨(R u1 Z385 1),Z3617,(R u1 Z385 1),(R u1 Z385 1)⟩,⟨(R u71 Z1139 71),Z4087,(R u71 Z1139 71),(R u71 Z1139 71)⟩,Z1883,Z2655⟩,⟨⟨Z556,Z3816,Z556,Z556⟩,(R (R Z1370 u89 89) u123 123),(R u57 Z2070 57),(R u63 Z2814 63)⟩,⟨⟨(R u71 Z732 71),Z3921,(R u71 Z732 71),(R u71 Z732 71)⟩,(R u32 Z1537 32),Z2272,(R Z3104 u122 122)⟩⟩,⟨⟨⟨(R u6 Z258 6),Z3433,(R u6 Z258 6),(R u6 Z258 6)⟩,⟨(R u84 Z1003 84),Z4016,(R u84 Z1003 84),(R u84 Z1003 84)⟩,Z1768,Z2541⟩,⟨⟨Z450,Z3656,Z450,Z450⟩,⟨(R u84 Z1196 84),Z4117,(R u84 Z1196 84),(R u84 Z1196 84)⟩,(R u70 Z1949 70),Z2685⟩,⟨⟨Z607,Z3840,Z607,Z607⟩,(R u84 Z1403 84),Z2154,(R Z2858 u127 127)⟩,⟨⟨(R Z790 u96 96),Z3939,(R Z790 u96 96),(R Z790 u96 96)⟩,(R (R Z1584 u96 96) u127 127),Z2360,(R u125 Z3187 125)⟩⟩,⟨⟨⟨(R u7 Z287 7),Z3500,(R u7 Z287 7),(R u7 Z287 7)⟩,⟨(R u6 Z1063 6),Z4051,(R u6 Z1063 6),(R u6 Z1063 6)⟩,Z1798,Z2586⟩,⟨⟨Z480,Z3712,Z480,Z480⟩,⟨Z1277,(R Z4135 u53 53),Z1277,Z1277⟩,(R u71 Z1993 71),Z2765⟩,⟨⟨(R u6 Z650 6),Z3877,(R u6 Z650 6),(R u6 Z650 6)⟩,(R Z1453 u61 61),(R (R Z2195 u44 44) u59 59),Z2893⟩,⟨⟨Z863,Z3959,Z863,Z863⟩,(R (R u32 Z1613 32) u64 64),Z2386,Z3304⟩⟩⟩,⟨⟨⟨⟨(R u65 Z32 65),Z3339,(R u65 Z32 65),(R u65 Z32 65)⟩,⟨(R u84 Z925 84),Z3983,(R u84 Z925 84),(R u84 Z925 84)⟩,Z1704,Z2421⟩,⟨⟨(R u7 (R u6 Z319 6) 7),Z3577,(R u7 (R u6 Z319 6) 7),(R u7 (R u6 Z319 6) 7)⟩,⟨Z1110,Z4073,Z1110,Z1110⟩,Z1840,(R (R Z2641 u113 113) u123 123)⟩,⟨⟨Z526,Z3763,Z526,Z526⟩,⟨Z1330,(R Z4159 u53 53),Z1330,Z1330⟩,Z2042,Z2792⟩,⟨⟨(R u7 Z703 7),Z3907,(R u7 Z703 7),(R u7 Z703 7)⟩,Z1512,Z2260,(R (R (R (R Z3075 u44 44) u58 58) u59 59) u64 64)⟩⟩,⟨⟨⟨(R u71 (R u65 Z115 65) 71),Z3390,(R u71 (R u65 Z115 65) 71),(R u71 (R u65 Z115 65) 71)⟩,⟨(R u84 Z985 84),Z4001,(R u84 Z985 84),(R u84 Z985 84)⟩,Z1743,Z2473⟩,⟨⟨(R u65 Z405 65),Z3623,(R u65 Z405 65),(R u65 Z405 65)⟩,⟨(R u71 Z1148 71),Z4104,(R u71 Z1148 71),(R u71 Z1148 71)⟩,(R Z1902 u69 69),Z2664⟩,⟨⟨Z570,Z3824,Z570,Z570⟩,(R (R Z1374 u89 89) u123 123),(R u57 Z2078 57),(R Z2829 u53 53)⟩,⟨⟨Z746,Z3925,Z746,Z746⟩,(R u63 (R u32 Z1541 32) 63),Z2276,(R u125 (R u121 Z3148 121) 125)⟩⟩,⟨⟨⟨(R u6 (R Z264 u5 5) 6),Z3439,(R u6 (R Z264 u5 5) 6),(R u6 (R Z264 u5 5) 6)⟩,⟨Z1031,Z4021,Z1031,Z1031⟩,Z1774,Z2548⟩,⟨⟨Z457,Z3663,Z457,Z457⟩,⟨(R u57 Z1223 57),Z4121,(R u57 Z1223 57),(R u57 Z1223 57)⟩,(R u7 Z1962 7),(R u84 Z2689 84)⟩,⟨⟨Z613,Z3859,Z613,Z613⟩,(R u84 Z1410 84),(R (R Z2164 u105 105) u122 122),Z2869⟩,⟨⟨(R u1 Z800 1),Z3943,(R u1 Z800 1),(R u1 Z800 1)⟩,(R u32 Z1589 32),Z2367,Z3199⟩⟩,⟨⟨⟨(R u7 Z296 7),Z3522,(R u7 Z296 7),(R u7 Z296 7)⟩,⟨(R u6 Z1071 6),Z4055,(R u6 Z1071 6),(R u6 Z1071 6)⟩,Z1803,(R (R Z2592 u113 113) u122 122)⟩,⟨⟨Z493,Z3718,Z493,Z493⟩,⟨(R Z1291 u58 58),Z4140,(R Z1291 u58 58),(R Z1291 u58 58)⟩,(R u71 Z2000 71),Z2770⟩,⟨⟨(R u70 Z668 70),Z3881,(R u70 Z668 70),(R u70 Z668 70)⟩,(R u32 Z1482 32),Z2214,Z2901⟩,⟨⟨(R u84 Z873 84),Z3963,(R u84 Z873 84),(R u84 Z873 84)⟩,(R u1 Z1650 1),(R u63 Z2390 63),(R (R Z3314 u96 96) u127 127)⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z11 1),Z3320,(R u1 Z11 1),(R u1 Z11 1)⟩,⟨(R u84 Z882 84),Z3968,(R u84 Z882 84),(R u84 Z882 84)⟩,Z1661,(R u63 Z2396 63)⟩,⟨⟨(R u71 Z308 71),Z3547,(R u71 Z308 71),(R u71 Z308 71)⟩,⟨(R u70 Z1086 70),Z4060,(R u70 Z1086 70),(R u70 Z1086 70)⟩,(R Z1823 u44 44),Z2601⟩,⟨⟨Z503,Z3733,Z503,Z503⟩,⟨Z1306,Z4145,Z1306,Z1306⟩,Z2011,Z2780⟩,⟨⟨(R u70 Z677 70),Z3886,(R u70 Z677 70),(R u70 Z677 70)⟩,Z1488,(R (R Z2222 u105 105) u123 123),Z2908⟩⟩,⟨⟨⟨(R u6 (R u1 Z40 1) 6),Z3372,(R u6 (R u1 Z40 1) 6),(R u6 (R u1 Z40 1) 6)⟩,⟨(R u84 Z933 84),Z3988,(R u84 Z933 84),(R u84 Z933 84)⟩,Z1720,Z2444⟩,⟨⟨Z368,Z3593,Z368,Z368⟩,⟨(R u7 Z1122 7),Z4080,(R u7 Z1122 7),(R u7 Z1122 7)⟩,Z1849,(R (R Z2646 u113 113) u123 123)⟩,⟨⟨Z533,Z3784,Z533,Z533⟩,(R Z1345 u59 59),Z2051,Z2800⟩,⟨⟨(R u71 Z720 71),Z3912,(R u71 Z720 71),(R u71 Z720 71)⟩,(R Z1528 u96 96),Z2265,Z3097⟩⟩,⟨⟨⟨(R Z162 u20 20),Z3420,(R Z162 u20 20),(R Z162 u20 20)⟩,⟨(R u84 Z993 84),(R Z4006 u53 53),(R u84 Z993 84),(R u84 Z993 84)⟩,Z1749,Z2486⟩,⟨⟨Z431,Z3642,Z431,Z431⟩,⟨(R u71 Z1156 71),Z4109,(R u71 Z1156 71),(R u71 Z1156 71)⟩,(R u6 Z1921 6),Z2678⟩,⟨⟨Z579,Z3829,Z579,Z579⟩,(R u32 Z1381 32),Z2117,Z2839⟩,⟨⟨(R u32 Z758 32),(R Z3930 u53 53),(R u32 Z758 32),(R u32 Z758 32)⟩,(R u63 Z1550 63),(R u125 Z2305 125),(R (R (R (R Z3179 u46 46) u58 58) u61 61) u64 64)⟩⟩,⟨⟨⟨(R u70 Z275 70),Z3469,(R u70 Z275 70),(R u70 Z275 70)⟩,⟨Z1043,Z4026,Z1043,Z1043⟩,Z1783,(R Z2562 u58 58)⟩,⟨⟨Z468,Z3690,Z468,Z468⟩,⟨(R u57 Z1232 57),(R Z4127 u53 53),(R u57 Z1232 57),(R u57 Z1232 57)⟩,(R u7 Z1973 7),Z2694⟩,⟨⟨(R Z630 u69 69),Z3864,(R Z630 u69 69),(R Z630 u69 69)⟩,(R u84 Z1421 84),(R Z2169 u122 122),(R Z2883 u64 64)⟩,⟨⟨(R u1 Z811 1),Z3950,(R u1 Z811 1),(R u1 Z811 1)⟩,(R u32 Z1599 32),Z2379,(R (R u63 (R (R Z3233 u59 59) u61 61) 63) u64 64)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),Z3324,(R u65 Z21 65),(R u65 Z21 65)⟩,⟨Z896,Z3972,Z896,Z896⟩,(R (R Z1687 u105 105) u113 113),Z2404⟩,⟨⟨(R u71 Z312 71),Z3566,(R u71 Z312 71),(R u71 Z312 71)⟩,⟨(R u70 Z1095 70),Z4066,(R u70 Z1095 70),(R u70 Z1095 70)⟩,Z1828,(R Z2616 u59 59)⟩,⟨⟨Z510,Z3756,Z510,Z510⟩,⟨(R (R Z1317 u89 89) u122 122),Z4150,(R (R Z1317 u89 89) u122 122),(R (R Z1317 u89 89) u122 122)⟩,Z2023,Z2784⟩,⟨⟨(R u7 Z688 7),Z3898,(R u7 Z688 7),(R u7 Z688 7)⟩,(R u32 Z1493 32),Z2253,(R u57 Z2926 57)⟩⟩,⟨⟨⟨(R u70 (R u65 Z66 65) 70),Z3378,(R u70 (R u65 Z66 65) 70),(R u70 (R u65 Z66 65) 70)⟩,⟨Z942,Z3994,Z942,Z942⟩,Z1727,(R (R Z2460 u44 44) u64 64)⟩,⟨⟨(R u1 Z379 1),Z3614,(R u1 Z379 1),(R u1 Z379 1)⟩,⟨(R u7 Z1129 7),Z4084,(R u7 Z1129 7),(R u7 Z1129 7)⟩,(R (R Z1875 u5 5) u53 53),Z2650⟩,⟨⟨(R Z552 u44 44),Z3791,(R Z552 u44 44),(R Z552 u44 44)⟩,Z1354,Z2061,Z2806⟩,⟨⟨(R u71 Z727 71),Z3918,(R u71 Z727 71),(R u71 Z727 71)⟩,(R Z1533 u96 96),Z2269,(R (R Z3101 u122 122) u123 123)⟩⟩,⟨⟨⟨(R u6 Z255 6),Z3427,(R u6 Z255 6),(R u6 Z255 6)⟩,⟨(R u84 Z1000 84),Z4010,(R u84 Z1000 84),(R u84 Z1000 84)⟩,Z1757,(R u57 Z2497 57)⟩,⟨⟨Z440,Z3652,Z440,Z440⟩,⟨(R u32 Z1178 32),Z4114,(R u32 Z1178 32),(R u32 Z1178 32)⟩,(R u70 Z1944 70),(R u84 Z2682 84)⟩,⟨⟨Z599,Z3835,Z599,Z599⟩,(R u32 Z1388 32),(R (R Z2141 u44 44) u58 58),(R Z2854 u127 127)⟩,⟨⟨Z778,Z3934,Z778,Z778⟩,Z1572,Z2357,(R (R (R Z3183 u46 46) u58 58) u61 61)⟩⟩,⟨⟨⟨(R u70 (R Z280 u69 69) 70),Z3489,(R u70 (R Z280 u69 69) 70),(R u70 (R Z280 u69 69) 70)⟩,⟨(R Z1056 u69 69),Z4030,(R Z1056 u69 69),(R Z1056 u69 69)⟩,Z1794,(R Z2567 u58 58)⟩,⟨⟨Z474,Z3707,Z474,Z474⟩,⟨Z1271,Z4132,Z1271,Z1271⟩,(R u7 Z1978 7),(R Z2749 u113 113)⟩,⟨⟨(R u6 Z641 6),Z3874,(R u6 Z641 6),(R u6 Z641 6)⟩,(R Z1450 u61 61),(R Z2192 u44 44),Z2888⟩,⟨⟨(R (R Z840 u89 89) u113 113),Z3956,(R (R Z840 u89 89) u113 113),(R (R Z840 u89 89) u113 113)⟩,(R (R u32 Z1610 32) u64 64),Z2383,(R u63 (R (R Z3237 u59 59) u61 61) 63)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z26 65),Z3333,(R u65 Z26 65),(R u65 Z26 65)⟩,⟨Z916,Z3976,Z916,Z916⟩,Z1698,Z2413⟩,⟨⟨(R u7 (R u6 Z316 6) 7),Z3572,(R u7 (R u6 Z316 6) 7),(R u7 (R u6 Z316 6) 7)⟩,⟨(R u70 Z1102 70),Z4070,(R u70 Z1102 70),(R u70 Z1102 70)⟩,Z1837,Z2627⟩,⟨⟨Z519,Z3760,Z519,Z519⟩,⟨(R Z1321 u122 122),Z4155,(R Z1321 u122 122),(R Z1321 u122 122)⟩,Z2034,Z2788⟩,⟨⟨(R u7 Z697 7),Z3902,(R u7 Z697 7),(R u7 Z697 7)⟩,Z1499,Z2257,Z3052⟩⟩,⟨⟨⟨(R u7 (R u1 Z99 1) 7),Z3385,(R u7 (R u1 Z99 1) 7),(R u7 (R u1 Z99 1) 7)⟩,⟨(R u84 Z980 84),Z3998,(R u84 Z980 84),(R u84 Z980 84)⟩,Z1736,Z2469⟩,⟨⟨(R u1 Z386 1),Z3618,(R u1 Z386 1),(R u1 Z386 1)⟩,⟨(R u71 Z1142 71),Z4088,(R u71 Z1142 71),(R u71 Z1142 71)⟩,Z1895,Z2658⟩,⟨⟨Z557,Z3817,Z557,Z557⟩,(R (R Z1371 u89 89) u123 123),(R u57 Z2072 57),(R u63 Z2815 63)⟩,⟨⟨Z735,Z3922,Z735,Z735⟩,(R u63 (R u32 Z1538 32) 63),Z2273,(R u125 (R u121 Z3136 121) 125)⟩⟩,⟨⟨⟨(R u6 Z261 6),Z3434,(R u6 Z261 6),(R u6 Z261 6)⟩,⟨Z1004,Z4017,Z1004,Z1004⟩,Z1769,Z2542⟩,⟨⟨Z451,Z3658,Z451,Z451⟩,⟨(R u84 Z1202 84),(R Z4118 u53 53),(R u84 Z1202 84),(R u84 Z1202 84)⟩,(R u70 Z1950 70),(R u84 Z2686 84)⟩,⟨⟨Z609,Z3841,Z609,Z609⟩,Z1404,Z2156,Z2859⟩,⟨⟨(R Z791 u96 96),Z3940,(R Z791 u96 96),(R Z791 u96 96)⟩,(R (R Z1585 u96 96) u127 127),Z2361,(R u125 Z3188 125)⟩⟩,⟨⟨⟨(R u7 Z293 7),Z3501,(R u7 Z293 7),(R u7 Z293 7)⟩,⟨(R u6 Z1065 6),Z4052,(R u6 Z1065 6),(R u6 Z1065 6)⟩,Z1799,(R (R Z2588 u113 113) u122 122)⟩,⟨⟨Z481,Z3713,Z481,Z481⟩,⟨Z1281,Z4136,Z1281,Z1281⟩,(R u71 Z1994 71),Z2766⟩,⟨⟨(R u70 Z661 70),Z3878,(R u70 Z661 70),(R u70 Z661 70)⟩,(R Z1454 u61 61),(R Z2196 u59 59),Z2894⟩,⟨⟨(R Z866 u20 20),Z3960,(R Z866 u20 20),(R Z866 u20 20)⟩,(R u1 Z1644 1),Z2387,Z3307⟩⟩⟩,⟨⟨⟨⟨(R u65 Z33 65),Z3341,(R u65 Z33 65),(R u65 Z33 65)⟩,⟨(R u84 Z926 84),Z3984,(R u84 Z926 84),(R u84 Z926 84)⟩,Z1705,(R Z2432 u127 127)⟩,⟨⟨(R u71 (R u70 Z342 70) 71),Z3578,(R u71 (R u70 Z342 70) 71),(R u71 (R u70 Z342 70) 71)⟩,⟨(R u7 Z1113 7),Z4074,(R u7 Z1113 7),(R u7 Z1113 7)⟩,Z1841,(R (R Z2642 u113 113) u123 123)⟩,⟨⟨Z527,Z3775,Z527,Z527⟩,⟨Z1334,(R Z4160 u53 53),Z1334,Z1334⟩,Z2043,Z2793⟩,⟨⟨(R u7 Z704 7),Z3908,(R u7 Z704 7),(R u7 Z704 7)⟩,Z1513,Z2261,(R (R (R Z3076 u44 44) u58 58) u59 59)⟩⟩,⟨⟨⟨(R u71 (R u65 Z125 65) 71),Z3412,(R u71 (R u65 Z125 65) 71),(R u71 (R u65 Z125 65) 71)⟩,⟨(R u84 Z986 84),Z4002,(R u84 Z986 84),(R u84 Z986 84)⟩,Z1744,Z2482⟩,⟨⟨(R (R Z417 u89 89) u105 105),Z3627,(R (R Z417 u89 89) u105 105),(R (R Z417 u89 89) u105 105)⟩,⟨(R u71 Z1150 71),Z4105,(R u71 Z1150 71),(R u71 Z1150 71)⟩,Z1905,Z2674⟩,⟨⟨Z574,Z3825,Z574,Z574⟩,Z1375,(R u57 Z2080 57),Z2833⟩,⟨⟨(R u32 Z749 32),Z3926,(R u32 Z749 32),(R u32 Z749 32)⟩,(R u63 (R u32 Z1543 32) 63),Z2289,(R u125 (R u121 Z3149 121) 125)⟩⟩,⟨⟨⟨(R u70 Z271 70),Z3441,(R u70 Z271 70),(R u70 Z271 70)⟩,⟨Z1032,Z4022,Z1032,Z1032⟩,Z1775,Z2551⟩,⟨⟨Z459,Z3665,Z459,Z459⟩,⟨(R u57 Z1225 57),Z4123,(R u57 Z1225 57),(R u57 Z1225 57)⟩,(R u7 Z1965 7),Z2690⟩,⟨⟨Z618,Z3860,Z618,Z618⟩,Z1411,(R Z2165 u105 105),Z2875⟩,⟨⟨(R u1 Z804 1),Z3944,(R u1 Z804 1),(R u1 Z804 1)⟩,(R u32 Z1590 32),Z2368,Z3200⟩⟩,⟨⟨⟨(R u7 (R Z298 u5 5) 7),Z3524,(R u7 (R Z298 u5 5) 7),(R u7 (R Z298 u5 5) 7)⟩,⟨(R u6 Z1073 6),Z4056,(R u6 Z1073 6),(R u6 Z1073 6)⟩,Z1805,(R Z2593 u122 122)⟩,⟨⟨Z495,Z3719,Z495,Z495⟩,⟨(R Z1292 u58 58),Z4141,(R Z1292 u58 58),(R Z1292 u58 58)⟩,(R u71 Z2002 71),Z2771⟩,⟨⟨(R u70 Z670 70),Z3882,(R u70 Z670 70),(R u70 Z670 70)⟩,(R u32 Z1483 32),(R (R Z2217 u105 105) u123 123),Z2904⟩,⟨⟨(R u84 Z875 84),Z3964,(R u84 Z875 84),(R u84 Z875 84)⟩,(R u1 Z1653 1),(R u63 Z2392 63),(R (R Z3315 u96 96) u127 127)⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p2471401 ok2471401)
