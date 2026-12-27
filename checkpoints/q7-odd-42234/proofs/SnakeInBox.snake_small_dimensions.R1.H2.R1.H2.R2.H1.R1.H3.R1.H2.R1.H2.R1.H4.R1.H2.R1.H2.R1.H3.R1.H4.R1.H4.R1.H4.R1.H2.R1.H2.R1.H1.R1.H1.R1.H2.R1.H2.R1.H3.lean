import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H3_R1_H4_R1_H4_R1_H4_R1_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H2_R1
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
private def s1846902 : Store4 := (node (node (node (node (node (node (lf 548869) (lf 3326223) (lf 548869) (lf 548869)) (node (lf 11745468587) (lf 17046683772) (lf 11745468587) (lf 11745468587)) (lf 116561924391109) (lf 17248821409)) (node (node (lf 83418980732527781374738436) (lf 12214255621) (lf 83418980732527781374738436) (lf 83418980732527781374738436)) (lf 106114751766697) (lf 7315529805) (lf 132506789404901)) (node (node (lf 4093911069) (lf 116558433779736) (lf 4093911069) (lf 4093911069)) (lf 101717107875993) (lf 14295802005) (lf 69826572574799)) (node (node (lf 1351717) (lf 116561118134336) (lf 1351717) (lf 1351717)) (lf 69823216672799) (lf 14698586317) (lf 1024091))) (node (node (node (lf 110512261243017) (lf 3162407) (lf 110512261243017) (lf 110512261243017)) (lf 4094009381) (lf 98531217785703672605851654) (lf 128108474425509)) (node (node (lf 47832446984211) (lf 14227767303) (lf 47832446984211) (lf 47832446984211)) (lf 32989107363876) (lf 6375989319) (lf 7449976939)) (node (node (lf 2080595991) (lf 119858042454056) (lf 2080595991) (lf 2080595991)) (lf 105015911276699) (lf 1777753) (lf 140203907735727)) (node (node (lf 125906229502117) (lf 128656283091016) (lf 125906229502117) (lf 125906229502117)) (lf 140200551866527) (lf 69825498701855) (lf 69826371108926))) (node (node (node (lf 9961593105864873607174) (lf 3342661) (lf 9961593105864873607174) (lf 9961593105864873607174)) (lf 4228259887) (lf 3837319128084159971396) (lf 135805726957799)) (node (node (lf 3246879172297385738248) (lf 12482723857) (lf 3246879172297385738248) (lf 3246879172297385738248)) (lf 105015777091735) (lf 62127843434569) (lf 62129722712109)) (node (node (lf 35736342749209) (lf 125356405981236) (lf 35736342749209) (lf 35736342749209)) (lf 68723839311925) (lf 5973385241) (lf 508967238012370992)) (node (node (lf 15503581351) (lf 126458199326806) (lf 15503581351) (lf 15503581351)) (lf 141300197744801) (lf 123710025162911) (lf 1148553160883421374))) (node (node (node (lf 1712273) (lf 3342701) (lf 1712273) (lf 1712273)) (lf 1450033) (lf 7969930299079227113608) (lf 57731273498697)) (node (node (lf 7969822190145161576584) (lf 15435874321) (lf 7969822190145161576584) (lf 7969822190145161576584)) (lf 3825655849) (lf 8265082710607389065360) (lf 130307900350669)) (node (node (lf 123708011454621) (lf 131953610063926) (lf 123708011454621) (lf 123708011454621)) (lf 864795044787683484) (lf 1008925627905638552) (lf 2023651)) (node (node (lf 128104447402121) (lf 15033401440) (lf 128104447402121) (lf 128104447402121)) (lf 1613893) (lf 53332689952801) (lf 3326211)))) (node (node (node (node (lf 172037) (lf 3162391) (lf 172037) (lf 172037)) (lf 15772000427) (lf 1026937276964864197) (lf 1876195)) (node (node (lf 117110136348821) (lf 14227767301) (lf 117110136348821) (lf 117110136348821)) (lf 7084346957107568115856) (lf 1679563) (lf 132506789404841)) (node (node (lf 12684861595) (lf 125354526933016) (lf 12684861595) (lf 12684861595)) (lf 106115288604825) (lf 51682952798278) (lf 69826438291535)) (node (node (lf 55528894341157) (lf 125357211287616) (lf 55528894341157) (lf 55528894341157)) (lf 106115691405487) (lf 123159933714588) (lf 1040443))) (node (node (node (lf 368645) (lf 3178801) (lf 368645) (lf 368645)) (lf 11611234469) (lf 127008023060679) (lf 1062977070778040516)) (node (node (lf 118208171548823) (lf 15435874311) (lf 118208171548823) (lf 118208171548823)) (lf 846777897163571364) (lf 14027448519) (lf 130307900137643)) (node (node (lf 10805829787) (lf 128654135607336) (lf 10805829787) (lf 10805829787)) (lf 855787295844155546) (lf 48934106603545) (lf 140203773485263)) (node (node (lf 56628540153895) (lf 117661971955796) (lf 56628540153895) (lf 56628540153895)) (lf 9371810785588483047582) (lf 69825364418639) (lf 141304358887647))) (node (node (node (lf 1433759) (lf 3342663) (lf 1433759) (lf 1433759)) (lf 7449600047) (lf 119310502125765) (lf 135805726941383)) (node (node (lf 84122774184073) (lf 13422362641) (lf 84122774184073) (lf 84122774184073)) (lf 9076653869361651925158) (lf 62128917192781) (lf 68727060930661)) (node (node (lf 53328528777241) (lf 12080611380) (lf 53328528777241) (lf 53328528777241)) (lf 68723570810909) (lf 5973286937) (lf 132507192074417)) (node (node (lf 1384489) (lf 139652339056726) (lf 1384489) (lf 1384489)) (lf 141300197728417) (lf 140202699612375) (lf 141303419248833))) (node (node (node (lf 14295127719955) (lf 3309935) (lf 14295127719955) (lf 14295127719955)) (lf 62125695672361) (lf 8560262142083443753096) (lf 62129454243881)) (node (node (lf 32437673615379) (lf 16107044881) (lf 32437673615379) (lf 32437673615379)) (lf 4362543157) (lf 14698586323) (lf 1080994218402152652)) (node (node (lf 8265006124671624773776) (lf 109963645616186) (lf 8265006124671624773776) (lf 8265006124671624773776)) (lf 1564735) (lf 14967070931) (lf 1859763)) (node (node (lf 128104447385737) (lf 131956697071716) (lf 128104447385737) (lf 128104447385737)) (lf 55530505150531) (lf 436900846807679008) (lf 3227913)))) (node (node (node (node (lf 188423) (lf 3178785) (lf 188423) (lf 188423)) (lf 129205167055019) (lf 47834058006599) (lf 1876069)) (node (node (lf 1237015) (lf 15301640197) (lf 1237015) (lf 1237015)) (lf 12550840499) (lf 15906513101) (lf 128108474212521)) (node (node (lf 1319069) (lf 10201563160) (lf 1319069) (lf 1319069)) (lf 864792845495894168) (lf 122609976631495) (lf 132507192090855)) (node (node (lf 12148088997) (lf 12885917760) (lf 12148088997) (lf 12148088997)) (lf 106115691372703) (lf 53332690034775) (lf 13946306041454304903226))) (node (node (node (lf 1286289) (lf 3277117) (lf 1286289) (lf 1286289)) (lf 12685025453) (lf 126458200129735) (lf 1062977070777794724)) (node (node (lf 117658348617879) (lf 17046683655) (lf 117658348617879) (lf 117658348617879)) (lf 846777897163456660) (lf 14966972619) (lf 1071986469458690218)) (node (node (lf 10671579287) (lf 100067638165556) (lf 10671579287) (lf 10671579287)) (lf 35738222026805) (lf 5973401673) (lf 8855513644349823500462)) (node (node (lf 10847144912193109417990) (lf 126458065109076) (lf 10847144912193109417990) (lf 10847144912193109417990)) (lf 292768064666533936) (lf 105785658228184424395685918) (lf 140204310388927))) (node (node (node (lf 1187857) (lf 3178833) (lf 1187857) (lf 1187857)) (lf 16040468655) (lf 128107668906183) (lf 9076870068535266394278)) (node (node (lf 119307280507017) (lf 14362001425) (lf 119307280507017) (lf 119307280507017)) (lf 9076653868811560468630) (lf 114912858317001) (lf 68727060930605)) (node (node (lf 87046200935750735069642768) (lf 109963377180726) (lf 87046200935750735069642768) (lf 87046200935750735069642768)) (lf 106115557187765) (lf 123709622509769) (lf 132507057856689)) (node (node (lf 26940786647049) (lf 128657491050586) (lf 26940786647049) (lf 26940786647049)) (lf 7121298999747529801888) (lf 140202699579599) (lf 141303352131776))) (node (node (node (lf 29139004465171) (lf 3219847) (lf 29139004465171) (lf 29139004465171)) (lf 91882494582086001678942224) (lf 129207314784459) (lf 7584161893)) (node (node (lf 120407194837147) (lf 17046683665) (lf 120407194837147) (lf 120407194837147)) (lf 4362543145) (lf 5906276420) (lf 1080994217999302828)) (node (node (lf 1466533) (lf 123157785346106) (lf 1466533) (lf 1466533)) (lf 69823350956091) (lf 14698569883) (lf 17114783959)) (node (node (lf 128105521160329) (lf 131956831289446) (lf 128105521160329) (lf 128105521160329)) (lf 55531042054213) (lf 15101321377) (lf 3260685)))) (node (node (node (node (lf 40134926082057) (lf 3195173) (lf 40134926082057) (lf 40134926082057)) (lf 3288703019) (lf 56630151012419) (lf 57181383196708)) (node (node (lf 47830836387863) (lf 1015813) (lf 47830836387863) (lf 47830836387863)) (lf 1532083) (lf 1695823) (lf 1049465172316979368)) (node (node (lf 1302559) (lf 102265856147496) (lf 1302559) (lf 1302559)) (lf 105016045559987) (lf 9076798002144061571222) (lf 140203907735783)) (node (node (lf 15369412773) (lf 119860189937736) (lf 15369412773) (lf 15369412773)) (lf 105015911309487) (lf 53332690001999) (lf 8523735135))) (node (node (node (lf 1679517) (lf 3350935) (lf 1679517) (lf 1679517)) (lf 15906349229) (lf 48933166964805) (lf 60480119693382)) (node (node (lf 1253401) (lf 12080021521) (lf 1253401) (lf 1253401)) (lf 34088619008022) (lf 16040845519) (lf 1941613)) (node (node (lf 14966579351) (lf 116560312827956) (lf 14966579351) (lf 14966579351)) (lf 33539064504349) (lf 6510288981) (lf 62129856946225)) (node (node (lf 100617059377319) (lf 139652204838996) (lf 100617059377319) (lf 100617059377319)) (lf 141300197744829) (lf 140202833862875) (lf 1153061708850118846))) (node (node (node (lf 663569) (lf 3211615) (lf 663569) (lf 663569)) (lf 12819226791) (lf 128107668906181) (lf 9076870067985174806694)) (node (node (lf 6789122479188201341064) (lf 15033171985) (lf 6789122479188201341064) (lf 6789122479188201341064)) (lf 3825655861) (lf 132506252353743) (lf 110016824881924623630434348)) (node (node (lf 123705863954585) (lf 123157516910646) (lf 123705863954585) (lf 123705863954585)) (lf 103916399665309) (lf 123709622493337) (lf 8892402629997261095088)) (node (node (lf 3837174995301750308872) (lf 125359358771296) (lf 3837174995301750308872) (lf 3837174995301750308872)) (lf 9445602264933327044768) (lf 9371954918371161194654) (lf 3219847))) (node (node (node (lf 46731190542357) (lf 1187845) (lf 46731190542357) (lf 46731190542357)) (lf 132503030849709) (lf 1679437) (lf 7047258153)) (node (node (lf 119857371906203) (lf 100065759117336) (lf 119857371906203) (lf 119857371906203)) (lf 101717107974313) (lf 48384216432660) (lf 62129856929871)) (node (node (lf 1859751) (lf 131953878499386) (lf 1859751) (lf 1859751)) (lf 69823350956079) (lf 999919527894007962) (lf 16577650871)) (node (node (lf 8560118005452542083208) (lf 15704490090) (lf 8560118005452542083208) (lf 8560118005452542083208)) (lf 117111747322053) (lf 123710025113761) (lf 3211535))))) (node (node (node (node (node (lf 548883) (lf 3195157) (lf 548883) (lf 548883)) (lf 102816082665643) (lf 125358017413317) (lf 9445746397715736690848)) (node (node (lf 99516339658901) (lf 12482723845) (lf 99516339658901) (lf 99516339658901)) (lf 132503030833321) (lf 7315497029) (lf 128108608659657)) (node (node (lf 4093878293) (lf 117657945423896) (lf 4093878293) (lf 4093878293)) (lf 106115288703145) (lf 972894631594852500) (lf 69826438324327)) (node (node (lf 29140078370853) (lf 117660629778496) (lf 29140078370853) (lf 29140078370853)) (lf 96114251527134608856825886) (lf 14698586269) (lf 1024059))) (node (node (node (lf 92369178460297) (lf 3211559) (lf 92369178460297) (lf 92369178460297)) (lf 7315234853) (lf 98531217821735768159698950) (lf 130307766132933)) (node (node (lf 47832447049751) (lf 14362001415) (lf 47832447049751) (lf 47832447049751)) (lf 32989107363860) (lf 7449731143) (lf 495455339819909162)) (node (node (lf 4228112407) (lf 123156577386536) (lf 4228112407) (lf 4228112407)) (lf 105015911211163) (lf 53332287348821) (lf 140203773485287)) (node (node (lf 1368103) (lf 131954818023496) (lf 1368103) (lf 1368103)) (lf 140200551833775) (lf 52232909938767) (lf 141304358953199))) (node (node (node (lf 1302673) (lf 3162439) (lf 1302673) (lf 1302673)) (lf 7449485359) (lf 3837319124235667931144) (lf 131407277777095)) (node (node (lf 3246879176145877778440) (lf 12483436602) (lf 3246879176145877778440) (lf 3246879176145877778440)) (lf 101717107859607) (lf 62128917192783) (lf 68726792478821)) (node (node (lf 53328528793625) (lf 126455917625396) (lf 53328528793625) (lf 53328528793625)) (lf 68723839311917) (lf 6510288969) (lf 508966138500743216)) (node (node (lf 15503646887) (lf 128657222615126) (lf 15503646887) (lf 15503646887)) (lf 141300197728441) (lf 140202833862863) (lf 141304358904033))) (node (node (node (lf 1543675923) (lf 3162479) (lf 1543675923) (lf 1543675923)) (lf 35737416622121) (lf 8560226109437932765320) (lf 57731273498665)) (node (node (lf 7969822190145161560200) (lf 15436226662) (lf 7969822190145161560200) (lf 7969822190145161560200)) (lf 3825655833) (lf 8855446076609906966672) (lf 130307900350637)) (node (node (lf 123708011454617) (lf 12214829110) (lf 123708011454617) (lf 123708011454617)) (lf 864795044787617948) (lf 1008925627771322520) (lf 2023635)) (node (node (lf 97318121808009) (lf 139653010145376) (lf 97318121808009) (lf 97318121808009)) (lf 46734143692867) (lf 53332622901328) (lf 3350935)))) (node (node (node (node (lf 303109) (lf 3277079) (lf 303109) (lf 303109)) (lf 129205167038635) (lf 1630279) (lf 15772475619)) (node (node (lf 98966516727957) (lf 14362001413) (lf 98966516727957) (lf 98966516727957)) (lf 8855234388183685070992) (lf 15906480331) (lf 128108608430249)) (node (node (lf 1286299) (lf 126454038577176) (lf 1286299) (lf 1286299)) (lf 864792845495992488) (lf 51682952798230) (lf 69826438291503)) (node (node (lf 10773132750418941878276) (lf 126456722931776) (lf 10773132750418941878276) (lf 10773132750418941878276)) (lf 106115691405471) (lf 119860996178076) (lf 876635))) (node (node (node (lf 368669) (lf 3211569) (lf 368669) (lf 368669)) (lf 12684992683) (lf 127008023109831) (lf 1062977070778040484)) (node (node (lf 118209782161559) (lf 15704342535) (lf 118209782161559) (lf 118209782161559)) (lf 846777897163571348) (lf 14966989007) (lf 131407411962059)) (node (node (lf 10805829783) (lf 131952670539816) (lf 10805829783) (lf 10805829783)) (lf 846779546229620890) (lf 53332287348809) (lf 140203773485231)) (node (node (lf 56628540203047) (lf 119860995244116) (lf 56628540203047) (lf 56628540203047)) (lf 9371806279240076607646) (lf 69825364418591) (lf 141304358887615))) (node (node (node (lf 1695903) (lf 3162443) (lf 1695903) (lf 1695903)) (lf 11879702699) (lf 128106595147973) (lf 131407143297191)) (node (node (lf 119307280507029) (lf 13422960712) (lf 119307280507029) (lf 119307280507029)) (lf 9076653869361651925142) (lf 62128917192777) (lf 62129722662989)) (node (node (lf 53330676293661) (lf 139650057355316) (lf 53330676293661) (lf 53330676293661)) (lf 95507501207548606221221916) (lf 123709622509781) (lf 141303419363537)) (node (node (lf 26940786663461) (lf 123159932829786) (lf 26940786663461) (lf 26940786663461)) (lf 141300197695665) (lf 122610245099679) (lf 141304291786976))) (node (node (node (lf 1220629) (lf 3342703) (lf 1220629) (lf 1220629)) (lf 62126769446957) (lf 1663051) (lf 7047274569)) (node (node (lf 10404224882845128286226) (lf 16107315312) (lf 10404224882845128286226) (lf 10404224882845128286226)) (lf 3825639465) (lf 14698602707) (lf 1080994218402152620)) (node (node (lf 8265006124671490523280) (lf 116560715481146) (lf 8265006124671490523280) (lf 8265006124671490523280)) (lf 35738356244535) (lf 14967070923) (lf 1728691)) (node (node (lf 101716705222793) (lf 15301836900) (lf 101716705222793) (lf 101716705222793)) (lf 55531042021443) (lf 53332220182560) (lf 3178765)))) (node (node (node (node (lf 319495) (lf 3211553) (lf 319495) (lf 319495)) (lf 15772115115) (lf 56630151028807) (lf 59930162274341)) (node (node (lf 30238247673875) (lf 15435874309) (lf 30238247673875) (lf 30238247673875)) (lf 1482931) (lf 1679557) (lf 132506789159081)) (node (node (lf 12684861589) (lf 139648178307096) (lf 12684861589) (lf 12684861589)) (lf 1531963) (lf 122609976533143) (lf 140203907735787)) (node (node (lf 15369314469) (lf 139650862661696) (lf 15369314469) (lf 15369314469)) (lf 140200686117047) (lf 53332690034767) (lf 8389500989))) (node (node (node (lf 1417361) (lf 3211583) (lf 1417361) (lf 1417361)) (lf 15906250925) (lf 126458200178887) (lf 1892455)) (node (node (lf 117659959230615) (lf 10200743953) (lf 117659959230615) (lf 117659959230615)) (lf 1499191) (lf 16040714443) (lf 1071986469458493610)) (node (node (lf 12819095707) (lf 102266661453876) (lf 12819095707) (lf 12819095707)) (lf 35738222026797) (lf 48934106505241) (lf 9372026984762097385646)) (node (node (lf 11745435815) (lf 128657088397396) (lf 11745435815) (lf 11745435815)) (lf 292768064666533920) (lf 105785658223678075989245982) (lf 140204310257855))) (node (node (node (lf 139273) (lf 3211601) (lf 139273) (lf 139273)) (lf 11745452199) (lf 119310502125705) (lf 8781695141208057757862)) (node (node (lf 119309428007063) (lf 14362484822) (lf 119309428007063) (lf 119309428007063)) (lf 1515577) (lf 132505178595533) (lf 68726792429645)) (node (node (lf 87046201075363972919820304) (lf 116560447045686) (lf 87046201075363972919820304) (lf 87046201075363972919820304)) (lf 106115557187757) (lf 123709622509721) (lf 141303419314353)) (node (node (lf 3837174995301750325284) (lf 131956025983066) (lf 3837174995301750325284) (lf 3837174995301750325284)) (lf 9445602264933595545776) (lf 140202699579551) (lf 3162371))) (node (node (node (lf 46731190509587) (lf 3342715) (lf 46731190509587) (lf 46731190509587)) (lf 91882494649641645491191824) (lf 129207314800843) (lf 62129454227529)) (node (node (lf 120409073885339) (lf 17046839422) (lf 120409073885339) (lf 120409073885339)) (lf 4362543129) (lf 5906276372) (lf 1957999)) (node (node (lf 1859749) (lf 125356808634426) (lf 1859749) (lf 1859749)) (lf 35738356211759) (lf 14698504347) (lf 17114783927)) (node (node (lf 6789194545579406164104) (lf 15436054630) (lf 6789194545579406164104) (lf 6789194545579406164104)) (lf 55531042086981) (lf 141302345490649) (lf 3293453)))) (node (node (node (node (lf 79790579942186610048679940) (lf 3227941) (lf 79790579942186610048679940) (lf 79790579942186610048679940)) (lf 3288703013) (lf 56630687883331) (lf 486445941139210276)) (node (node (lf 47832447000599) (lf 17046683653) (lf 47832447000599) (lf 47832447000599)) (lf 1482805) (lf 5436465223) (lf 1080992019110232232)) (node (node (lf 2214846487) (lf 105564391079976) (lf 2214846487) (lf 2214846487)) (lf 105016045559963) (lf 9076770979996205891734) (lf 132507192058063)) (node (node (lf 99517413531813) (lf 123158724870216) (lf 99517413531813) (lf 99517413531813)) (lf 105015911309471) (lf 69825498701911) (lf 8523735103))) (node (node (node (lf 1679533) (lf 3178821) (lf 1679533) (lf 1679533)) (lf 8707709976289488486564) (lf 48933703852103) (lf 60480119693350)) (node (node (lf 18143619768341) (lf 12080783412) (lf 18143619768341) (lf 18143619768341)) (lf 30790016876566) (lf 8781650092566125297862) (lf 62129722712165)) (node (node (lf 14966841503) (lf 117659824472116) (lf 14966841503) (lf 14966841503)) (lf 68723570860085) (lf 53332287332377) (lf 62129856716849)) (node (node (lf 127005338443943) (lf 119861129461846) (lf 127005338443943) (lf 127005338443943)) (lf 106115691389089) (lf 123710025195679) (lf 1153061708849987774))) (node (node (node (lf 1187977) (lf 3318163) (lf 1187977) (lf 1187977)) (lf 16040452263) (lf 128106595131529) (lf 1908841)) (node (node (lf 7969714099905612644488) (lf 15033573472) (lf 7969714099905612644488) (lf 7969714099905612644488)) (lf 35737953558553) (lf 123709085556937) (lf 132507057873125)) (node (node (lf 123708011454623) (lf 125356540198966) (lf 123708011454623) (lf 123708011454623)) (lf 106115557138605) (lf 119311307448473) (lf 9445818464107209818288)) (node (node (lf 128104447402149) (lf 126458870415456) (lf 128104447402149) (lf 128104447402149)) (lf 9445602263833815416992) (lf 9371954918371161129118) (lf 3227907))) (node (node (node (lf 46732801155093) (lf 10200743941) (lf 46732801155093) (lf 46732801155093)) (lf 106114751783081) (lf 5436448843) (lf 7584161865)) (node (node (lf 119859250954395) (lf 102264782405656) (lf 119859250954395) (lf 119859250954395)) (lf 101717107974297) (lf 14564368581) (lf 69826572574823)) (node (node (lf 1466539) (lf 12483264570) (lf 1466539) (lf 1466539)) (lf 69823350956063) (lf 15101288661) (lf 1144050110474928310)) (node (node (lf 8560118009301034123400) (lf 139653681234026) (lf 8560118009301034123400) (lf 8560118009301034123400)) (lf 125907840344261) (lf 141302345490593) (lf 3244303))))) (node (node (node (node (node (lf 1161964988953313284) (lf 3227925) (lf 1161964988953313284) (lf 1161964988953313284)) (lf 129204361732267) (lf 125358554284229) (lf 15504023779)) (node (node (lf 117108525703317) (lf 12885426181) (lf 117108525703317) (lf 117108525703317)) (lf 132504104607917) (lf 14027432139) (lf 128108608659625)) (node (node (lf 10805813403) (lf 119856968712216) (lf 10805813403) (lf 10805813403)) (lf 106115288703129) (lf 1761367) (lf 61030076833871)) (node (node (lf 55528357437477) (lf 119859653066816) (lf 55528357437477) (lf 55528357437477)) (lf 96114251522628260181950494) (lf 15101239501) (lf 1040491))) (node (node (node (lf 109961364504713) (lf 3309863) (lf 109961364504713) (lf 109961364504713)) (lf 7315365933) (lf 118211393167559) (lf 130307766132901)) (node (node (lf 84022336846697872777953286) (lf 14630469639) (lf 84022336846697872777953286) (lf 84022336846697872777953286)) (lf 30789882642452) (lf 7449862223) (lf 131407546245323)) (node (node (lf 6375596055) (lf 125355600674856) (lf 6375596055) (lf 6375596055)) (lf 855787295844221098) (lf 48934106603593) (lf 131407411994831)) (node (node (lf 30239724216359) (lf 13422788680) (lf 30239724216359) (lf 30239724216359)) (lf 140200551833759) (lf 69825364451415) (lf 141304358953183))) (node (node (node (lf 1433745) (lf 3211591) (lf 1433745) (lf 1433745)) (lf 4228243495) (lf 3837319128084159971336) (lf 131407277777063)) (node (node (lf 3246879176145877762056) (lf 12885426193) (lf 3246879176145877762056) (lf 3246879176145877762056)) (lf 105015642742935) (lf 53331750395977) (lf 59930565189709)) (node (node (lf 53330676293663) (lf 128654940913716) (lf 53330676293663) (lf 53330676293663)) (lf 68723839311901) (lf 53332287234073) (lf 132507192107241)) (node (node (lf 127005875364007) (lf 131955757547606) (lf 127005875364007) (lf 127005875364007)) (lf 106115557105825) (lf 140202833862815) (lf 141304358904001))) (node (node (node (lf 1812111379) (lf 3211631) (lf 1812111379) (lf 1812111379)) (lf 62125695688745) (lf 8560262138234951729288) (lf 7584161895)) (node (node (lf 1269787) (lf 15704342545) (lf 1269787) (lf 1269787)) (lf 35737953542185) (lf 8855446076609772716176) (lf 132507057823949)) (node (node (lf 7084274890716363292816) (lf 139650191573046) (lf 7084274890716363292816) (lf 7084274890716363292816)) (lf 851282596235411612) (lf 1794139) (lf 2023603)) (node (node (lf 128104984289445) (lf 126459138850916) (lf 128104984289445) (lf 128104984289445)) (lf 55530236715075) (lf 53332622901280) (lf 3178761)))) (node (node (node (node (lf 565253) (lf 3195163) (lf 565253) (lf 565253)) (lf 12550791339) (lf 47833655337027) (lf 1892579)) (node (node (lf 116558702772373) (lf 14630469637) (lf 116558702772373) (lf 116558702772373)) (lf 8855301943827497287824) (lf 14027432133) (lf 132506789388489)) (node (node (lf 10805813397) (lf 128653061865496) (lf 10805813397) (lf 10805813397)) (lf 864792845495992472) (lf 48384350666774) (lf 110621361578709332567638062)) (node (node (lf 10773348923201055662084) (lf 128655746220096) (lf 10773348923201055662084) (lf 10773348923201055662084)) (lf 140200686117051) (lf 123159531061404) (lf 876603))) (node (node (node (lf 630829) (lf 3309873) (lf 630829) (lf 630829)) (lf 15906218155) (lf 117661570236615) (lf 1044961022799544484)) (node (node (lf 118209782210711) (lf 16107044871) (lf 118209782210711) (lf 118209782210711)) (lf 828761849185206420) (lf 16040730831) (lf 131407411765419)) (node (node (lf 12819112095) (lf 11275305000) (lf 12819112095) (lf 12819112095)) (lf 855786745484361882) (lf 6510288983) (lf 140203773452495)) (node (node (lf 10846928735012546469894) (lf 123159530176596) (lf 10846928735012546469894) (lf 10846928735012546469894)) (lf 1581121) (lf 105784551419033653416149022) (lf 141304358756543))) (node (node (node (lf 1695919) (lf 3195211) (lf 1695919) (lf 1695919)) (lf 11879702695) (lf 110514274869385) (lf 135805189808295)) (node (node (lf 88520954929289) (lf 14227767313) (lf 88520954929289) (lf 88520954929289)) (lf 9076626847213796245654) (lf 101553310987325458780586000) (lf 62129722662957)) (node (node (lf 53330676293657) (lf 102266795671606) (lf 53330676293657) (lf 53330676293657)) (lf 95509714830349899919622172) (lf 119311441764553) (lf 141303419363505)) (node (node (lf 22542605918217) (lf 125358956118106) (lf 22542605918217) (lf 22542605918217)) (lf 141300197695649) (lf 140202699612367) (lf 141304291786944))) (node (node (node (lf 29138736029715) (lf 3252619) (lf 29138736029715) (lf 29138736029715)) (lf 62126769446953) (lf 58829040083011) (lf 7047274537)) (node (node (lf 10404368998033204142098) (lf 1015825) (lf 10404368998033204142098) (lf 10404368998033204142098)) (lf 3825639449) (lf 119861130461395) (lf 1080994218401956012)) (node (node (lf 1368229) (lf 117660227125306) (lf 1368229) (lf 1368229)) (lf 35738356244527) (lf 14967070875) (lf 135255098540210)) (node (node (lf 128105521225897) (lf 139653278580836) (lf 128105521225897) (lf 128105521225897)) (lf 46734412161093) (lf 15101321433) (lf 3195149)))) (node (node (node (node (lf 581639) (lf 3277089) (lf 581639) (lf 581639)) (lf 1053944579064430763) (lf 56630687899719) (lf 59380608049220)) (node (node (lf 47830433718291) (lf 15704342533) (lf 47830433718291) (lf 47830433718291)) (lf 12550856883) (lf 15906480325) (lf 1080992019110461640)) (node (node (lf 1286293) (lf 98967321215016) (lf 1286293) (lf 1286293)) (lf 4228358203) (lf 9076798002144061571270) (lf 132507192090831)) (node (node (lf 12148121765) (lf 116561655005256) (lf 12148121765) (lf 12148121765)) (lf 140200686117039) (lf 69825498701915) (lf 8389492796))) (node (node (node (lf 1679505) (lf 3277119) (lf 1679505) (lf 1679505)) (lf 12684992677) (lf 1646665) (lf 57731273252903)) (node (node (lf 963870386419859607) (lf 10201735192) (lf 963870386419859607) (lf 963870386419859607)) (lf 34638307581975) (lf 14966972615) (lf 1062978719843958954)) (node (node (lf 14966579355) (lf 105565196386356) (lf 14966579355) (lf 14966579355)) (lf 68723839311931) (lf 5973401625) (lf 1974385)) (node (node (lf 12282306727) (lf 131955623329876) (lf 12282306727) (lf 12282306727)) (lf 292768064398032928) (lf 123710025195735) (lf 140203773386943))) (node (node (node (lf 270353) (lf 3342673) (lf 270353) (lf 270353)) (lf 12819226795) (lf 128106595147913) (lf 9076843046387410583718)) (node (node (lf 88520954912905) (lf 14630469649) (lf 88520954912905) (lf 88520954912905)) (lf 35737953558581) (lf 123709085573321) (lf 68726792429613)) (node (node (lf 106113677910173) (lf 117659958689846) (lf 106113677910173) (lf 106113677910173)) (lf 106115557187741) (lf 119311441666201) (lf 9445818464107210014928)) (node (node (lf 3837174991453258285064) (lf 14630748250) (lf 3837174991453258285064) (lf 3837174991453258285064)) (lf 9445602264933595545760) (lf 9371954918371161194702) (lf 3187075))) (node (node (node (lf 46732801122323) (lf 57349) (lf 46732801122323) (lf 46732801122323)) (lf 97318524526761) (lf 119860593524939) (lf 62129454227497)) (node (node (lf 120409073901723) (lf 92369177608216) (lf 120409073901723) (lf 120409073901723)) (lf 3825541145) (lf 48384216432660) (lf 62129856929895)) (node (node (lf 1400999) (lf 126456320278586) (lf 1400999) (lf 1400999)) (lf 35738356211743) (lf 122610245066907) (lf 16577781975)) (node (node (lf 8560118009301034123428) (lf 139653412798566) (lf 8560118009301034123428) (lf 8560118009301034123428)) (lf 97926090784102505085681668) (lf 123710025179297) (lf 3326221)))) (node (node (node (node (lf 79791760533807327459983364) (lf 3309861) (lf 79791760533807327459983364) (lf 79791760533807327459983364)) (lf 4094042157) (lf 56630687948871) (lf 130307766132963)) (node (node (lf 30238650327059) (lf 1187847) (lf 30238650327059) (lf 30238650327059)) (lf 33538930286629) (lf 6376005711) (lf 1080992018976014504)) (node (node (lf 4228128799) (lf 116559507521576) (lf 4228128799) (lf 4228128799)) (lf 103916399583387) (lf 9076798002144061472918) (lf 132507192058031)) (node (node (lf 125905692598437) (lf 125357748158536) (lf 125905692598437) (lf 125905692598437)) (lf 140200551866551) (lf 53332690001951) (lf 8523604031))) (node (node (node (lf 112161730035856) (lf 3195205) (lf 112161730035856) (lf 112161730035856)) (lf 1433647) (lf 44535120453641) (lf 57181517430822)) (node (node (lf 18143619751945) (lf 12214255633) (lf 18143619751945) (lf 18143619751945)) (lf 279253966913847318) (lf 1712209) (lf 68727060930667)) (node (node (lf 8191210140627843104918) (lf 119858847760436) (lf 8191210140627843104918) (lf 8191210140627843104918)) (lf 35738221977645) (lf 5973385289) (lf 508967238281003088)) (node (node (lf 127005875314855) (lf 123159664394326) (lf 127005875314855) (lf 127005875314855)) (lf 141300197744825) (lf 123710025162959) (lf 1153061708313116862))) (node (node (node (lf 1319057) (lf 3342687) (lf 1319057) (lf 1319057)) (lf 16040583343) (lf 119311039013001) (lf 62129454243941)) (node (node (lf 7969822190145161576596) (lf 15301640209) (lf 7969822190145161576596) (lf 7969822190145161576596)) (lf 4362543159) (lf 132505178579145) (lf 132507057873101)) (node (node (lf 106113677893785) (lf 126456051843126) (lf 106113677893785) (lf 106113677893785)) (lf 106115557138589) (lf 123709622395033) (lf 9445818464106941382832)) (node (node (lf 101716168335497) (lf 128657893703776) (lf 101716168335497) (lf 101716168335497)) (lf 4765294659) (lf 9371954918370892693662) (lf 3252619))) (node (node (node (lf 46732801187861) (lf 11274616837) (lf 46732801187861) (lf 46732801187861)) (lf 132503030849705) (lf 5167996997) (lf 7584161833)) (node (node (lf 1286173) (lf 105563317338136) (lf 1286173) (lf 1286173)) (lf 106115288719529) (lf 14564368533) (lf 62129856897103)) (node (node (lf 1859755) (lf 139650460008506) (lf 1859755) (lf 1859755)) (lf 34638576148527) (lf 15101288653) (lf 1040509)) (node (node (lf 8560118009301034107016) (lf 16107143280) (lf 8560118009301034107016) (lf 8560118009301034107016)) (lf 125908377215173) (lf 17248821465) (lf 3260687))))) (node (node (node (node (node (lf 73733) (lf 3277077) (lf 73733) (lf 73733)) (lf 12550774955) (lf 125358554316997) (lf 15772459235)) (node (node (lf 117110136316053) (lf 13422362629) (lf 117110136316053) (lf 117110136316053)) (lf 132504104607913) (lf 13758980293) (lf 132506789404873)) (node (node (lf 10537361557) (lf 123155503644696) (lf 10537361557) (lf 10537361557)) (lf 101716973658265) (lf 52232641372183) (lf 61030076833839)) (node (node (lf 55528894308389) (lf 123158187999296) (lf 55528894308389) (lf 55528894308389)) (lf 106115691405495) (lf 15101239453) (lf 1040475))) (node (node (node (lf 109962438246537) (lf 3326247) (lf 109962438246537) (lf 109962438246537)) (lf 11879686315) (lf 127007486189767) (lf 128108474179749)) (node (node (lf 100615985504407) (lf 15301640199) (lf 100615985504407) (lf 100615985504407)) (lf 32988905898004) (lf 14027448523) (lf 130307900334251)) (node (node (lf 6375858207) (lf 126455112319016) (lf 6375858207) (lf 6375858207)) (lf 855787295844221082) (lf 5973401685) (lf 131407411994799)) (node (node (lf 56628003282983) (lf 139651399532616) (lf 56628003282983) (lf 56628003282983)) (lf 7084410014100092207262) (lf 52232909938719) (lf 141304358953151))) (node (node (node (lf 1695889) (lf 3227975) (lf 1695889) (lf 1695889)) (lf 7449468967) (lf 3837319128084159954952) (lf 135805324288167)) (node (node (lf 88520954929301) (lf 12886089792) (lf 88520954929301) (lf 88520954929301)) (lf 7010591510958326464662) (lf 62127843418185) (lf 59930565189677)) (node (node (lf 35736342732825) (lf 131953475846196) (lf 35736342732825) (lf 35736342732825)) (lf 68723570810925) (lf 6510288921) (lf 141303419363561)) (node (node (lf 1035927981531660455) (lf 14362312790) (lf 1035927981531660455) (lf 1035927981531660455)) (lf 141300197728433) (lf 122610245099727) (lf 141304358772929))) (node (node (node (lf 1812127763) (lf 3285391) (lf 1812127763) (lf 1812127763)) (lf 62126769446959) (lf 8560262142083443769480) (lf 62129454243913)) (node (node (lf 32437539397651) (lf 15704662122) (lf 32437539397651) (lf 32437539397651)) (lf 35737953542169) (lf 14430150867) (lf 132507057823917)) (node (node (lf 8264866511433774596240) (lf 105565599039546) (lf 8264866511433774596240) (lf 8264866511433774596240)) (lf 864795044384964764) (lf 51683154018330) (lf 1859795)) (node (node (lf 128105521160357) (lf 128658162139236) (lf 128105521160357) (lf 128105521160357)) (lf 46734412128323) (lf 53332622835744) (lf 3211529)))) (node (node (node (node (lf 73735) (lf 3277083) (lf 73735) (lf 73735)) (lf 15772016811) (lf 56629748359235) (lf 1925347)) (node (node (lf 116560313417877) (lf 15033171973) (lf 116560313417877) (lf 116560313417877)) (lf 12282405043) (lf 1712333) (lf 132506789388457)) (node (node (lf 12684894365) (lf 131951596797976) (lf 12684894365) (lf 12684894365)) (lf 833265998702641304) (lf 423386749323493398) (lf 110621361574202983892762670)) (node (node (lf 11611218085) (lf 131954281152576) (lf 11611218085) (lf 11611218085)) (lf 106115691372719) (lf 1826911) (lf 745531))) (node (node (node (lf 9887797121271134814212) (lf 3326257) (lf 9887797121271134814212) (lf 9887797121271134814212)) (lf 11879686309) (lf 126457663258823) (lf 1062975421309026468)) (node (node (lf 100066162573463) (lf 1015815) (lf 100066162573463) (lf 100066162573463)) (lf 846776247694688404) (lf 13893198023) (lf 1071986469458690250)) (node (node (lf 14966595743) (lf 139649252048936) (lf 14966595743) (lf 14966595743)) (lf 1548349) (lf 53332287348761) (lf 140203773452463)) (node (node (lf 10847144907794660253702) (lf 125358553464916) (lf 10847144907794660253702) (lf 10847144907794660253702)) (lf 35738356260913) (lf 105785658228184424664121374) (lf 140204310388959))) (node (node (node (lf 113261375897744) (lf 3342667) (lf 113261375897744) (lf 113261375897744)) (lf 12819243183) (lf 119311039013063) (lf 9076870068535266394310)) (node (node (lf 119307817394327) (lf 14228267092) (lf 119307817394327) (lf 119307817394327)) (lf 9076653869361651826838) (lf 101553901283135817486237712) (lf 68727060930637)) (node (node (lf 87045020344130017658339344) (lf 105565330604086) (lf 87045020344130017658339344) (lf 87045020344130017658339344)) (lf 95509714816837451367415836) (lf 119311441764505) (lf 141303419347177)) (node (node (lf 26940786663433) (lf 126458467762266) (lf 26940786663433) (lf 26940786663433)) (lf 141300197630113) (lf 140202699612319) (lf 141304291655872))) (node (node (node (lf 46730922074131) (lf 3187075) (lf 46730922074131) (lf 46730922074131)) (lf 91880723694654925561987088) (lf 12175328519692063703115) (lf 57731273269289)) (node (node (lf 102815008792731) (lf 1187964) (lf 102815008792731) (lf 102815008792731)) (lf 35737953443865) (lf 1744981) (lf 1067481769849749676)) (node (node (lf 1400997) (lf 119859250413626) (lf 1400997) (lf 1400997)) (lf 35738356244511) (lf 14698569931) (lf 17114783975)) (node (node (lf 128104984289417) (lf 128658296356966) (lf 128104984289417) (lf 128104984289417)) (lf 55530505183301) (lf 17248821471) (lf 3244301)))) (node (node (node (node (lf 1122313) (lf 3178789) (lf 1122313) (lf 1122313)) (lf 1417261) (lf 47834057990211) (lf 59380608049188)) (node (node (lf 30238650343447) (lf 16107044869) (lf 30238650343447) (lf 30238650343447)) (lf 1499315) (lf 1941709) (lf 1080992019110461608)) (node (node (lf 1548445) (lf 100066832859176) (lf 1548445) (lf 1548445)) (lf 279256166205571098) (lf 8191327264458147414166) (lf 132507192090799)) (node (node (lf 15369347237) (lf 117661166649416) (lf 15369347237) (lf 15369347237)) (lf 140200686117023) (lf 53332690034719) (lf 2089087))) (node (node (node (lf 1417373) (lf 3309887) (lf 1417373) (lf 1417373)) (lf 15906218149) (lf 44535120453701) (lf 61029808136231)) (node (node (lf 117659959279767) (lf 11275477032) (lf 117659959279767) (lf 117659959279767)) (lf 34088619008038) (lf 16040714439) (lf 1071985919098699946)) (node (node (lf 12819095703) (lf 109963242962996) (lf 12819095703) (lf 12819095703)) (lf 33539064504365) (lf 53332287332425) (lf 62129856946257)) (node (node (lf 15503532199) (lf 14228095060) (lf 15503532199) (lf 15503532199)) (lf 292766964886405152) (lf 123710025195727) (lf 1153061708850118878))) (node (node (node (lf 401425) (lf 3162463) (lf 401425) (lf 401425)) (lf 16040452267) (lf 128107132035269) (lf 9076870068535266164902)) (node (node (lf 101715631349909) (lf 14630920282) (lf 101715631349909) (lf 101715631349909)) (lf 31339772813337) (lf 132505178595529) (lf 110016382146554406048989228)) (node (node (lf 106113677910169) (lf 119858981978166) (lf 106113677910169) (lf 106113677910169)) (lf 103916399665325) (lf 123709622493385) (lf 9445818464107210014896)) (node (node (lf 3837174995301750325256) (lf 139652607492186) (lf 3837174995301750325256) (lf 3837174995301750325256)) (lf 9445602264933595480224) (lf 8265145767599913156766) (lf 3195139))) (node (node (node (lf 29139004497941) (lf 139269) (lf 29139004497941) (lf 29139004497941)) (lf 106114751783085) (lf 128656686547147) (lf 7047258185)) (node (node (lf 102265185861787) (lf 98966247473176) (lf 102265185861787) (lf 102265185861787)) (lf 106115288719541) (lf 5704810516) (lf 69826572574827)) (node (node (lf 1466535) (lf 128655343566906) (lf 1466535) (lf 1466535)) (lf 69823350956087) (lf 122610245001371) (lf 16577781943)) (node (node (lf 8560081976655523119240) (lf 131957099724906) (lf 8560081976655523119240) (lf 8560081976655523119240)) (lf 97926681079912863791333380) (lf 141302345490641) (lf 3162383)))) (node (node (node (node (lf 79791760605864921497911300) (lf 3326245) (lf 79791760605864921497911300) (lf 79791760605864921497911300)) (lf 7315267629) (lf 98530627489893313900199942) (lf 128108474425541)) (node (node (lf 47830836371475) (lf 12482723847) (lf 47830836371475) (lf 47830836371475)) (lf 33538661720085) (lf 7449747535) (lf 1925227)) (node (node (lf 6375612447) (lf 117659019165736) (lf 6375612447) (lf 6375612447)) (lf 105015911276715) (lf 9076798001593970114710) (lf 140203907735759)) (node (node (lf 125906229469349) (lf 126457259802696) (lf 125906229469349) (lf 125906229469349)) (lf 140200551866543) (lf 69825498701903) (lf 69826438225983))) (node (node (node (lf 647215) (lf 3227973) (lf 647215) (lf 647215)) (lf 3288719399) (lf 44535120437257) (lf 495453140528185382)) (node (node (lf 3246879176145877778452) (lf 12215001142) (lf 3246879176145877778452) (lf 3246879176145877778452)) (lf 34088551759894) (lf 53331750412361) (lf 62129722712141)) (node (node (lf 1318945) (lf 123157382692916) (lf 1318945) (lf 1318945)) (lf 35738221977629) (lf 48933972287513) (lf 508967238281003056)) (node (node (lf 12282355879) (lf 125358687682646) (lf 12282355879) (lf 12282355879)) (lf 141300197744817) (lf 140202833862871) (lf 9445881518900173848766))) (node (node (node (lf 1450129) (lf 3309933) (lf 1450129) (lf 1450129)) (lf 8781505959783715651750) (lf 8560262142083443769540) (lf 7047274597)) (node (node (lf 7969822186296669536392) (lf 15302008932) (lf 7969822186296669536392) (lf 7969822186296669536392)) (lf 31339772715033) (lf 132506252353737) (lf 132507057873069)) (node (node (lf 123705863938201) (lf 128655075131446) (lf 123705863938201) (lf 123705863938201)) (lf 864795044787683500) (lf 1008925627905638600) (lf 9445818463007429755056)) (node (node (lf 128105521160359) (lf 131956428636256) (lf 128105521160359) (lf 128105521160359)) (lf 40686628405315) (lf 1843297) (lf 3260675))) (node (node (node (lf 83417800140907063963435012) (lf 12080021509) (lf 83417800140907063963435012) (lf 83417800140907063963435012)) (lf 132504104607919) (lf 5436448837) (lf 7047028777)) (node (node (lf 2214830101) (lf 109961363914776) (lf 2214830101) (lf 2214830101)) (lf 106115288719513) (lf 119311307415701) (lf 62129856897071)) (node (node (lf 1017911383730471076) (lf 109964048269376) (lf 1017911383730471076) (lf 1017911383730471076)) (lf 34638576148511) (lf 15101288605) (lf 1024107)) (node (node (lf 1400875) (lf 139654083887216) (lf 1400875) (lf 1400875)) (lf 125908377247941) (lf 17248821457) (lf 3293455))))))
set_option maxRecDepth 524288 in
private def p1846902 : Prog := (q (q (q (q (q (ReplayFast.packedGroup 6 0x146401085ef110e150c4474acf801a002c59688910cf2186255bc091001a002455b8847154d2ade0488acf03462ada597c6790cda22444498b2d8c0a0ff40cc862c95fb002c003867d08452bce000887b05f62204183887d0122002c00384e7108e146c28c85ef111e150c4438afd03a92b9e305864e95a704bc0b4442384da0762000c0910002026c440842305da0bcc43f8885162a2aba211c001013622045698091001600245618aad11361dcc05c8009000e2b9c4428add018a22240a6888f08462bcc44c4b298ffa219c41a4b23833e1a3c3154ae787262b545684ae595ba2222565c6651459108e147887905960b4417c81a310fa008c567867d0cfe19e432d8897110e22442ab84df08452aee303876c80030244445800105a60bb417182f310fe2204442877915e22b544418ae715790006445809115a62c8c4428abb11362b9c594800b0012001c15280c510fe046c56a800111012aee594800b00121e1c44684eb054a2cac43f400191162c8c44280b9001a002c0048007054a13d4062887f1112139c55d888f1656226c572889300022b2c3e2889695cb2b7c564887d11220c0c0cf8b2715c92cae3c4878511062254148860f0ed92c8e5918b298ee22aba591c00d0012001c27a80c51112053457acabb111d211e336867f108d192e1818af48003222c273813f10f2224c56588970fba221c000802510fa0c0c143868907b207ec1ca864a800319fc54c8acf034a0002565cb2116462b2a563c303158d215e4378856908f211c4494b21801a001c33d8b2096470034003840b08522c8c4434b2785220d441544adf83522b7a592c6050ca12c8e33d8442900321743f1c0410fc62002580c4eb16012c862658446963f163c2f44ad38a6a02444458ad3155d2c76372803c96371b6c3ac4b198b3e1e8258bc3fd0c512c563b9839315a92c4e37d86389623105431e4af1870e2bc2587c295073a0c9a586c5d116171cb43db4b098c0a2c1e214864e960b09640274b03881618e2580c5b50a312bfe148832695fb10a40d4889295a71dc42a0854711122b4c4474afb8ba2013a406c87110192be63c4888295ef0a543b982cb07860c9a57ac28707b12bce3c1877d11060e7444d4af1852a0b2a577c1bd11252bb638f84d90eb52bae332863a95d3171c239857895cf0e34572c8830f062262571c77115a52b8638c87b895bf19b45674add801a002427a4adb89ce146a56cc38d14552b5e147876c95ab0a3c17b82ca95a7139c2a585bf0a312b46560887e959f002c00381d4959b172c28f4acb9536221a564c65f15652b1e14383da8c9721e432585d10f7f174c027464b90f2147c215864b009e0e5c3df4ac58b82013a561c2a510fd2b06005800905492afe14782f905992af63c4889a9577139c2a585190b7e16d444d878711192ae6181819f03e92ade00680071556221c221840b0caa181455ac8911567003400586189563172428f4aaf91362ab63be8898908f221c3eec4291535108e1fe8468800321dc0068007000221d402087fb0fba211c211844295571dd40068009155310a454d8aa789ea2222552c41d0a12129431c4aa388521952550c7fb153f21b44234a9d882a110a2d1c5a3083a142254dc4e70a9a146a54cc00d000e110c24d8446952f0cec1504a958d9e1b440174a938c5a18ac24a86e700792a46316862b151f12542004a85896e2a12546c72f096e013a545c2130d6d2a2638d804e950f1c4435b4a8584ba013a541c20d06592a061d0839f009d29465288a7f93ba1dfc4f04a7d840e0c9253dc6090ed929e635d861494ef028c0508a2694eb1aec37a873c94e701ac2794a7183020a82537c1810c5d29b63b883a10ba61f02535c38b064d29461098a5094d319cc30a4a6781360ae2532c1a9056d298e24b86ae8d4f1a9c3b64a61864e1d943dc4a5f8b9e17340274a5d8ede182c3b64a5b8f721d843574a5980ea13ca51bc005031228da528ca4f14b6294452c8769065a1d9c46d83a1073e013c4f08781139617342bc4a5b94a229643b4832d11b629244f183a1073e013c2398a4c94b3236c52489e314b6291435b8a5113c21e044e58473009e0e7c52c4a5b9492278c52883a114b30a641964a5785320caa528c8db14a2042452680f50c1e294c5228a4e94a71ac435b8239091600f2528c8db0c1e293407a8299064a294435b847313c2013c3be8a5294ab09640bf4a53873e278a528c13311b609740278729149f29244f14a4d93961e044f04a4b834606040bf4a498efa2782523c60f0d6929163958729009d290e3fc8a41805e1f663ec87ec947f276c51ec6f50c751f4e3e98004947701f451cc005146f00bc3e98a3590de1faa519c6710c2d28c651887f6945f0e7c1068a2e946321bc4284a2f85320c92516c4150c7128ae1488351064d28a62148514944f06ac512c00500821f5c43887f894471fe40204a218372013c02d805d116a287e18080e0943b06dc32a4a1b8ed6021c50cc1910559285e0438502942b067c3164a0f941e2822509c2e9129d283e5058a0f033e253c1788916942326c433289b4941f282c17082dd033e246a506ca0d137a150c4cb4a0d8a5a14c44cd4a0b85a60aa4504ca07129e0ba44984a0785b20b7449a4a05940a279433289e8940b197c33889f09407280c4d4852d1359280e29c85271379) (ReplayFast.packedGroup 6 0x1c6c4458b3f11122aac0ea81d9035209b44498b3b912e1a1c5674b2f8e322aba555c65b165d211e2c3803c8e37000443d82fb1102286c43e82f101221c6c4238ac51556224a579c1a303a9211e50d887d0122211c572471b800221ec2aa82fb1102286c43e82f1012221e455a8ac511261f7421488890a36147429c876715fa2cf4447864f0e36225a562ca1b10fa2af600580070352075255ac00110f6155450d887d012221e432d88470cf219f433688891122225c44985390c0a10a4447864f0a3a1c6e38e871b1589286e0488af305a62af443f82e9110a0b644408af111062ad44438a1b111614c459d4b33810e156406e4af395a22af6000887b060e286c4458ab5110e2cfc4448087001a002c55688910cee1862556c19f05260ab250dc00110f6286c290854f15c9286e000809110f22ab450d887f16662d0c17482d9110a220455e851b0a3212d42e08af3009d2d0e50d8ad096672d0c50dcab5110e286c444853d15b9286e000887b060e2ab40488087143603742f88518955b2ad44438091111e150c5998b4510fe2d1c16c8881157a2ab428d4b4795a22d164478b4511122ad4443854315b92d16599800110f6024443c80871436037428185190222124c097803d02d2066c1ad82b09667000443d82d3060e2b4255ac091156a21fc5998b4505b2220414b8ab8968b2ad45684b4390fe2cce005800905a60a9255ac00110f62ad4290855b15c92cae35c861b11212ad655a888b000221ec18380210122037c0438aef967e2222569c53909e92ad6000887b01220084183855501be021c4448ab5111e14e456e4ab5800221ec0488021060e1554070815915a6196c55a4ad395a6119c2fc851c95a721e4212804f1587064455fc1b303f12af63b58ab9836a0b32556c40b155a224c0de829705992886510888915862b72556c66b15a5288655682d3000221ec0488b3315862ab4169800110f60244510888b1572156c4438abf10fe0ba416c8a9d110a22044498af1037a2af44414abf800221ec55c855b110e28844458ac301222cac4408abf153a2bba595caad05ba2214169800110f6286c55c855b110e15644478ac31642225c3e28b2b11352b4e006800708852ae6510888b15862ab41698091157221fc17482d9110a2204578888315a6221c59dca9d112606f455ec2cf07262af2569caad15722b4c43f4b2d852e0b2a55cc2d3000221ec0488879010e286c06e85030222124c01e819b05620ab41e4828f110a0b744404a21955a0b4c000887b0122153c2738519144221fc0438ab90bf60372510c091000221ec2a784e70a36146425a840b15862ab4169800d000e0ba416c888511022cb44438a2101ba021422188790cb619dc33d866b1122225c449860503262a4a510c12f07822882596caad15a70b6444082e9110a0b4c000887b01220084070829707820b2a55cc091000221ec2a784e70a36146425a8aad05a621e40438ad301be03742818021025e0444249804f02d210bc20183cf03762ae2561caad012221e42908ac3111214e4293853d111e222c4438b2d10fa0b8417582f1110221fc4428ad507220e3c02785bd084a1472596cac3111214f44438527111614e44478521155a0b4c000887b012221e401080e1156e17ec0ac81630a3a221421282dd009e22040df8abe9587148455682d3000221ec0488ac3111614b4298888f110e2cb40108b3390fa0b8417582f1110221fc442828f15aa021c1dc82aa965b0b4c000887b0122038406f8163010e2214174887e9587148455682d3158621f41758b3110fd2b0e048852109ce146c28c84b5155a0b4c000887b10f22b0c2fd85c101ba013c043887f05d20b64442888115e70e3c510ca21059d2b0e048852109ce146c28c84b5155a0b4c000887b10f2223c2a188870042038406f810d025e021c0b4804f10fe0f040d982d9059e2202556c00b00122ab45614adf8d7218a255bc0e101be04340474aad800221ec0068009156e148427a88890a9e156c4458887155a2a74596889a956f000443d809110f200340048af309ea22240438ab711162ab444d8adf01be037409f8b3b1666221c0138a9d1126124c3008111111e00f459085eb0336225c25e82b10e320a0c11c86890eb12cce000887b07fa0084448887d0cf22aca56fc00d001213d4444800110f60bec183888110fa2b7c596c89311321e043c1877f111a220c44a84e90522297255bc00d15e6002427a8889000221ec5698b3305f60c1c440887d15be2adc4494af3800221ec0488af31116149c29685311112223c4438087165a225c5a280df01ba00840b18b42968b000443d8305060e2d0e4428afd10f92cb63e18aae95e7024457988890a72223c580888d0f022262579caf3165a2cc25a0c65b0016001c17d8305060e2204442887d03b2075413681a9112e1a044494b3f8a4e2b7255ac69115692cf632d800110f60c14183888510fa2bf444b868d15692cee09f850309d21804446888f167316442f24b3788161962569c00110f6021c048887909ce146c28c8503089612d424985ef085e100c3428b31004e0c1406d811115a52cd60d182b6953b0034003866b15392cce000887b0122021c27380dd0a3204fc2f8858f0bca223a598c00110f6024443c808709ce037c281851b089a009a596c00110f6024404384e701be)) (q (ReplayFast.packedGroup 6 0x5bc1954bcd8d721b2446f86070f67084c35a46a791de2e1c5d38b83008e010c35385ef0f4a1eb43d487c50bae13a42b5856d0f661e0c4618291065a05f43b647b391de231c019803111760d9c1a087950efe1e0c35c88e711861abc3b483268d4f2e0c5c38bd1118e23bc030805f17b21d6c5e6832f06820cd43bf87811176230c47388d7052213a42b6832706561ecc3534bd9979223ba5ebc36905712f464778bd117ab0e345e9c78311852f46477805f00ba0f5c1978bcc979f06a415d4bcd80c2017c3ca877f0d722f2e47387130eb52f263898a9a97832f0446d4bc780ba016c16982d905c622ec45a854f010e038a5d3cba7170d2f163be88f297870cd44614bc1976e232a5dfc50108c12ef637a863897770da415b4bb98c1e2a2a5dbc4cb0a86178a5dac73f0de61ee25d9c2930ed92ec60cf869a975f0a4c53d4bad8a8e2dfa5d5c30b010e0c425d4c1870c2d2e9e2e48031006a16fc2c44ba5830e18625d1c60f0d5d2e863038b9f852e1db25cec6b90c292e6e21488e295432a840204b998c162e5e14c876c972b01ec1524b93835218ea5c8c537171f132c2f14b8d8a822a725c5c60b0d5d2e2605580e097072e0c5c3c8f3170b1df44774b83806a00c42c685b90b152e06461878311dd2dfe0a685e496fb09b40eb4b7b881611825bcc52915392dde021803101f12dd60488b738a4e142a5b8c0910a152dbe04d850a96db09b439f4b6b8de618e25b4c6bb0c2d2d9e1f084f496cb13cc4674b63945a238a5b0c1c30cb12d7e23b857895631dc45584b5d89961cf25adc4cb0e852d6602f805b037a07ca5abc2f707b52d56379863a96a718ec4714b5187de18525a7c1cd01812d3604d8b42969702341574b4987e213c25a3c1a90c792d1603584f496870dac15c4b418d8a0fcc30a4b3b811a0ac2599c6bb166319c430a47d790e21f5a597c14b1487290c0204b2b8de61f042c785e496430b8c15d4a35805e28d44104afd8442086c1db4af981360aea57ac37501460ae254cc05f00ba0ba416c8a99118d2bce03b82a295e301ec27a4ae989fa0aba572c6f315b7068c31d4ad585d20cc41504acf83021ae430b4ac58d762aa2560c59b0a112af63ea86148fd71fac0174ab58b92234a557c8e70efe23ba555c38d07ad2aa633b8a208fab0f8423147d38faa1f4a553c4150a112a6654c88be953b01ec2794a9b8efe239a54cc39307b12a2603d82a294430fc430a4a1b89d62ba2447c551085d212e437884a86c3121c203435f86c200dc1af471d8e3a221e0e08650910b0bf416448818926100243ec493080d21de38e875c90eb1c64471471b806600d403086ef0ebd17c6302862c89ef1c7c26b875c84e70e4c3dd41d58612058c0704029812217c44428a1b10fa00a4175887f05c2220458a889b05a62bc457c41b1884e193a014cad1000221ec27b888b0e36286c43e8a21110e19fc59f8889012221e401385f1110a0c1404380df0ab2223c01488770016001c43a81d503b22a7454c8b21047e09cc41487d50fee208402080a303612886000887b0be2221427b888b14422cfc444855b060a024404380dd02ae037c50d887d157a224c005800703aa068c5578a8915362b3c32c845b0ece140a54dc8790e5e1cb40274a8988aa2b3a510ca1b10fa1c6c5558ae48e3717c4442800110f60c1427b888b0122149c2968889111e058c59944f78e36221c50d887d0cfe13dc553471b800221ec2aa871b111213dc56e471b943621f438d887f05d62b0238dc5f1110a286c000887b060a2cc227bc09109ee221c29e854315ea222227bc5210be2221450d887d012221e427b82e105d6220443f8ad507220e3c02784251536147444485bd0a72223a27bc00d00121c6c27b88888e372ad4000887b01221f744498ac51582220443f82fb15e517c650d887d05e2001c005871b110e19fc0ea81a301222a2443f8a210be2220414782cc8be3000443d887914361c6c013809110fa221c33f85f1111614c41788b3f11122a2443f80871442036409f800b000e07641368897001a110c2058a9d112607540d182b5165e0ecc32c832f0ed20aaa510ca21143621f438d88870be2222c2988a8910fe002c178867f000e07641368897001a110c2058447097a2a74449826103aa068c000887b165e195c3ad8b41165517c62f88a1b10fa1c6c443867f154f000443d8091001a0024003844308162a9c2a78ada8be321e450d871b004e221c43e82f1000221ec04885210a7a150c444888f09ce1464560887f010e17c406d471b8e3621fc50d887d15130bc4560471b943621f4178800b000e1c6c554888b15122af44498add11122aac0ec826d16752af6000887b0cda2acc59f889111120ff42ad80870a061dac0cc82ac95132aa4445871b143621f41788a21000221ec04885270a5a2224447808716662aac0ac8abd05e221e4005800715fa225c34384df03b209843ae871d15112af650d887d0122224c55e8881051e0b340b682ac95531c6c50d887d05e20244006800916862bcc554889295e7286c43e866d15e52d0e38d800110f6155450d887d05e2024443c8ab515e6224c3ee84291112146c28e85390ece223c2de85c115fa013c44b871d03822cf6343865095e7286c43e80910016001c5628881051e2bcc166471b943621f4178800110f6002c00382fb1102) (q (ReplayFast.packedGroup 6 0x4c4654c299064d329619783c71949329e0cf8b26994b0a840c081f4994332844db4ca38f0a084c4d94ca193721bec3648c96993f1ee43dd85d30b9229144d5878b136532764db8a6d1935325e30b873f0c76060464b4c9b8ee2233c3bf8781136626ac5228c998b921f0264bc261192b068c0f94c938efe1e044d989ab0c1e3246275876c991f1e044d54c8d89be05846354c8b825204140b34c898042058c2ae80e0990f26a42908a030a6a240401081d4990b26cc3bf89b69907058c2ae83d518ea038a640c77f136531e663c877318ff31a44dc4c7d8c2a1cf463dc3e1097a118263cc2fd052a31de0da82c898eb0d441aa808e98e71ee43dd84b90272013a638cb550f8131be3e484df0eb931b62cd850a98d71bac3af4c698efa26da633c32d064a04245294c6585a60b6449c8c6386a20f4258ec6b90d611bae3738b1c8dd31ba401d86ea98c3084c1964c5f8d921cf439f86170986086c62ec26f18b70104619882898b326044db87c5136a1bcc4ca88cd1142196c62c891d0d161a444d889af0d92185c30a86390e7a1cfc1ee849b043609bc20f8829108721bc4214c598cb61bcc0d489b10d0626bc364873f0396185a62bc6fb0c7531560de82c898a719d45b642cf83860b42163c2cf0eca0b1a628c4150a1d313e04d850e8a67026c299850c989b126c2844c4b87860ee41644c4989961bd433386bd0e79311e29184f0988b197c31e4c43855a0aa4089808c98830e4405382ca987f0dac15b4c3d832618aa61dc721073e1ee261cc27d0e421d7261ac3a50f752a060278a81186930de1d28c358ba61eea619c86f0fed30064718b8511e623bc019803518021bc43c1877f1186239c5ee8723174d30c63e087b7071a1f42600c8e3170a23cc3b788ef0bda1c6460087b690c721bc4314c2f83060cf41504c198d5e15bc60c480b808202943fe8867101530b60c881f2985710cc2304c29834618f2613c26d0e852dde030805b081610545bb4c25852a0b4258dc06100be1c4458d4c238e461eda5d2c663174930865ea88d297c315345f04c1f91b615ec4674bd597aa2e1a60ecbd11185306e16c82b898331db40bd86b08fab1f542784c178c1e2e7a608c2dd05712f564778b9b11d62f242f688ef18022fca5cdcbe5182215ec46d8b9b0a9a232c26588ef0a9e22d429085eb029a231c5c3877117aa2f4c60ac5ed0b121eea608c8cf173600c401a88ef0b1a15442a988cb116a19ec5cd852117ca13ac3bf88e7181e237c3038a9d117630443b28bb298232f942758c0d0ed9303e3648a2097372f945cd84eb0ef223bc3bf878311ce230c3078bc7852a1db25cdc8ef17ca17b46078b9b11c613ac3ba88bf0efe239c3058bc705b22ecc45d4bc78efe239c3ba8091117e2f143918c14973722fc607809111de2e6c5f284eb0bda304428a877d11e62f1c58186f3182b2f5c3e04bc78bda018402e8031006a2f1c16e858d118e1f1c3014c1386120f42608cc0d11dd303e4778be509d617b428c8c0d8ee22f12605c3f111bd30260c88b26980f18345cb4c058dea239a5cdc67b1736232a5f0c77517c12e3e2958b8e980700642214c0195ee2f4a5cdc06100b6196c3328b9b08cd2ffe2c8852d0a112ff620a8bfb899611025fcc53d09e12fde3b8851497eb18140cf86850c592fce3b887b697e306643174bef857229dc15b47fb8ff601025b1c6f30e322d8a5f6c09b17d710542864be98de61c644718be78cd628b25f2cbdb11ad2f8e2c8850a97bf16445d64af791de2f7c57b4be189ce28a25efc8ef0b121eac3d38bdd11de2e5c2b78a8b15352f763078a9a96ef118446545898b1217b45bb88ef15361c4c3e0876517a3084c1924b77955e2f442c48765064e1d843d18b770ae62a2a5edc78111dd2f462c485ed008600c43e08299064e03e42b88bda979b0f842784bb181220ae22c4c2990bda00d4019803117620d9c3e287c70b1a16242748bdd11de0cbc3b087a317992ec6477832f00c2016c0238bd10bfa1f0c4758bdf0ec21dc43b788d30f2a1e0435c86c911ae237c2bd88cf0866149c27883e10c5e18a42308bb097bf17b43e08b7117b600d4018858b11de15c4196821315352dc65b888ee97bb1f045edc76d008e0114306860f0e612f461a888ef065e2f443e84bd98ee214625e8c5ed17921f043b08bcd8f2a1dfc35c8bc191ce2e9e10986b09707060430b4a998d7218aa2f6cb87174e010c5e688c7153217b45c188bf01622c525c1cb83174e234c5e688c715322f442f688b50d4f163c5b745ed95322f3446386a711d62e0c2c7805d00b6021c18280e30bda156c5e04bd180ba016c2908535116a021c18280e295332e9c4698bbf11b614b454c4bbf91de2e0c5b8c57b15ef1e0446b4a99979a231c5c38a99174e234c35388eb0b1e011c02188db0bae2edc2f2856d11962bdc45f8ba711a62e0c2c7806100ba016c285850916de024420588b50ab62efc06d4af791de22ec3c188c315ee0bfc45a8b0f065e142c05d82a295ef0e4c02f805d006600c41ec8af707a12a6645d8bcd118e2e9c4698b870b1e017c02e8047008600cc01882d305b22a6445f85ef0f5a236c2eb83d10a5a15b457bc36516e22bda5e6cb8711de1e0c46186a711d62e0c2c7877f0f02239c46b85b90ad615b446d8bad116a2f343ca832f068222ec0438291055e) (ReplayFast.packedGroup 6 0x2d4467802107921d8416c83cf05021fdc01e83fb1583064c3164abd865e0c923fbc35502ba0f521e4c0b5190626b40108c7912a6054c65389390d22324c28288cf0fee0b641e7827b05020f2455e815d02ae00f402783fb09a2118c20584b70f722b044dc4abd87aa33c4197806b05450f3e1e981e5995e07f20a9c0b5135e0f3c6498c7912a6054c480809b0a6a0b8c0f28287136a330413083ad06261cfc55e89b90a161e7c15c4abd8ede31cc4d8483d90a61936438883c83cb31e44a983d307b20cbc1a8813f18ea24e20a9c3cf0eca1d844d7802102a6098414389b5198207946438743097a185c0c081f90c9a2af2641c0211905321e4d888cf192e1bcc67741e59926141405a83cf0fee26bc0a98287136a33041308c7912a60eb4189868b03ca26c43bd8b2712720b6439f8c738f2e233445086f30f7a163c2858509014618dc66682b68fef00846418a02879f26bc05a8c9318e6321c130828704f626d41e789b10fee31fa1e7c9010a6a31e44a988cf079e31a44dc87b90f76171465c4c8798f2254c6498c731202026c05a83d307b20cbc1a8813f12720b5c29a8c7585420aec66f8181192931ce4d780b518f2254c649850502a60984143827b136a0f246448c87079e26c434587f71372338c1ea8c7519e11fde3dc86f30e461cfc35d89b2879f26b4466888911420f3c4dc8c571626107420d8a7719b50f3e466888911421ee43dd86f30b1e1d0431d86390986106c53b850a879302d40108c93119e024463989b91906336a0a9c021016a31e44a98c93075a0c4c46688a107a60cbc1a8893905b20a840c081fd03e61a2c34981a3136226d415d8c57056e028c66740b598f2254c6498505062602d41e48765190e32941e783c7064e054c653893905b20e04678890101360ae415d87f718fd32d6379879f19e91fde3488287136a09843b08505075a233445087970f8e1dbc2b089b119d633a40f18a990e7d0e06083808e82a70f243b28ca5078e0c9414389b5079e098463c89531926141405a8c87075a0c4c46688a1135e32d4155893905b233c4480809b05720aec12281a319e626e43bd83810d1605bc0fc801719be030403b8cdb0bbe054c4db88110d9221bc39f87f70e02010267ac50f0816194a679c3ad119a22843cb876f136e26c43648ce90e7d33c601080d8996b0f243b28ca5078e0c9c0838c09011d329663c89531926141405a8c87196a26bc3488ca712720b64678890101360aec0d181fb194a337c09f83d099e31a44010819303f932d663f8cf107921d9446787c50f8e26d44db8cb50d92334a678c3c9004231fc3b28761119e1f143b787a3136a26dc4d886c9192e33be37a8ce593662cae1098c66879331fc63c8953192602d41e48b2b135e0f1c2828c87194e24e416c8287136a0f3c13083ad0626233444488a10f2e1f1c4db89ad19ca240404d82bb057209146768cdf0292050c1c18833106e21c442d87ed0ffe2a54020873f093e1d0a676c1a30d2232b2675cce90e8218e425e840b08cd33a66668637024e143a672c9390d22008406c806b054a06040fc8c6582ee05d41924b2b87920a1c4da827b04c231fc46789b70d921cfc37987c114bf297c64743c998f2254c6498b2b0d22329c49c8ce5065e0f246324ce794e207f2672cc7912a62cac65389390d2202d46498505119a222446783d1027e321c16c8cdf03fa07ec0c0819d03460a8415282bb0206026c050890101020574402803d10da11e43f7802f068e26da661c65713612cae63c8953192626bc5958cc3065e0d441e4893918cb31941508ca50302068c0fe82bb0042026c4804cc3935e2cac05a8c7912a6324c28283d1027e321c66f81fd0302330c63f4ce3919e055c02784270f0a26cc30587250c9d330e3e28cc313693386364861696571a4c4da8b2b065e26dc650c6c90f292cae63c89531926141405a8c870d2626d434589b107a204fc66f8ca107a204fc3e389b7165626b266fc0170042240404d82e301852cae3648b2b192d32ae0108468816b31e44a980b5194e24e4348809119261414059802105b20aec0d18cac816b02d41e38c930a0a31e465580b6816b02d463f4b2184520c9205ac9af016a024463c89530f8a26d44db86c90c2e06040fa81fd03460084590890083df1c8c3e040b598f2324c282868b0d2626c44da80b5078e07bc67089b919be1d9405b8131064d338637d8cc1192d337e63c89b7016e1b2409c8c9719bb1bcc3e040b58d1626c434989b5012231e44a98c930a0a0eb418981c9119a228463489b90f8e26dc4d686c90c2e0604593893905b20aec15c81a3035607cc01080b50232333462f4cdb8a0a26b45018c6c9977233c15d80910a3e336c65d89b899b71ea465f4a1d8eea1d9c50e4cd983460aea66bc46708ca12342034cd587a2334e1978794997f1dc465f4cd18f0a26ca667c63b199b1bf437f8ccb80822ca41c14cc999160c9a663c7710f721eec25c85d30b7e2a0413d83d307b20d540b34c93992626a2662c4cf146328c40204cc38c2e330636489b6997f29b457d87c09927324c63f4cbb919e32ec3c3804f0b9626aa65ec76b17a132ee2e38787135532e625c804e996f1d8c28b4c93853226dc3b88c92996b0c9c64583d099670a1c4da4cb18fda206454a818d00ee0a92657c32f14e132b60c981f89957)))) (q (q (ReplayFast.packedGroup 6 0x26dc03b8a949067078c63c8953016a265462f893905b220cc4d68a5b135214c457d826104f60a046598a5b13520eb458f873f136e1ae446786c90d7a26bc4d98b2502b6013c52285c30f792c9630383d5065e0d54150803d0302124c3174b1f86261bcc63987b90ede26c257dc8cf07a60f641978163054224040128181013633640f94a5b8ee216fc3dd483383c602d44ca88cf0a8626dc52d86b9106626d414383d9027e2bec4d48b1f0de61c645844b1f8f7a1d6c2c784bd0bd12bee14383d9198e1dc40ab87bb18762bea419c0b5132a31e44a981e3163e26dc52d86b918be24e416c832f054206041a988cf06aa00f42ef88330d921af44d489af13662c9430386af090e18ba58fc3d307aa0984143813f18b226d252dc0b5132a150c0f188cf163e26d414383d306aa0d4c01e877f0f0226cc4d587130dba11c452d4b1f89962d6c39e82610de60f643de813f163d317e0f180b5132a233c1a88291194e28ac1e983d5135e04a4130828704f604fc4da804f18b226b40b185c3004a1eec3b0876f1982321a62cc54309961d042f486f30b1e1ef20f1c1e319292b9e1248247056d078e63481e280ef01dc1a482a283c702d44ca8ae7061224042a48c7912a60b4c1d68313119a22844dc87c7135a132c0f189a901360ae415d82450faf1f5c2ce859919951f5e2f4850f0286104466541e3816a26543e389ad09962b9c1848563136e240463c8953060624e416983ad03922334444877118b2078c3eb87410e7a1f0410f86bd13661c8c4d88c5f035631f2573c9b715ce2ca63be89b88fe700bc42d87f295cf02d44ca88cf0f8e26dc4d6883313522c9457387610eca1dbc4d88c4919c92c9626586f30e7a1af44d98723161328b44d84ae7816a26543eb87c0906731e44a980b5132a26b42a184cb0392233444488cf0ee21f5c3e086f30e7a1d0435e86c90da21b3c13089b3135e2914653893905b220cc19782a10546063440e885b0fe600bc07f85ea906732f41e881570256158c28c47d78b1e2eda353c75709221d721e7c09b05ae0aea0a9c091057502d60e483ad18f2254c21a80b505a60c2448083031272054c63f8313119a2224450879707960f3c29a809b05760ae412286a70ede26c431c841d08361f5c08e8cca8ff32ca402047d7818602fc00f806d0fce1e7e3eb80048e0733241eb46a78d4e1eea1e7c8cf13521dc464f43cb8de61ee43de87710ede163c4d489b10a6a026c15d86370a1d054e63f80b505a631e44a9830312720c2448083cb01360ae415d853502a626bc1d683130f8a1f1c4da89b7135a0f3c04d82b90576091429a81c916de1e5c46688890b3a0e0c573883310e22c221e7c7c5136a1e5c0d18691075a233445086f30f3e33a459289b0879702d41e189a907961d943b88325194626e21e5c0b50612240463c8953060624e41e583c305a6054c4d7869113520f3c0e487f913621c0c4dc89a9135e1e1c4d584eb19a2325e14c8aba98fb2c2413788711055317e15d863f0122102c28e4703875a1f143e389b5136e1c0c4d647f98d2210a43028a1d0caa068c0dd8cba8e07233444488a1119e18ec0d181ab0e062b9c36886bd1366291408c8b0910e21fe4415804104de130c3a04b098da232c2573c8cd1112325a381c8cf197e097c1088c80879f1c0c3ba8771136226e437d83cf13691c0e37981e313722b9c4da83cf161226c21e7c6f3119e1c0c4d986070db61ac410587590422137426b803d009e03bc65441e38de632720a9c0b505a631e44a9830912020c4c0a98c7d0a6a026c15d82b90f3e31fc122890101360eb40e488cd11421f143e3876f136a26dc4d689b118be078c08e83ce8f3f068c28287610f3e26e43bd868b19691e7e1d688cd11421e5c3e2876f136a33a44d84153816a0b4c63c8953060624e418489010392054c63e853501360aec15c82450f3e31fc1d688cd11121f143e389b5136e26b43648c978e7e1cf43ca84c906920d1c3ecc26f005e1f64415479f8346026c3798c9713721e7c287840b0c6e330a64bc6a70f8131f663e8c95936a324e3e28c7e991300bc1fa87ef107f21b441f4c7d935202d462c8c7e98eb04c42bc4ae78de61bec37b89b1136610a45734c5985a631e44a9830312720eb40e488cd11121f1c4db89ad0d92327437987950e7e1cf41a4834709922ed601787ed10e220ac13787f7848208fc15b4153816a0b4c63c895306122404189868b0d2607c44d889b502a614d404d82bb0572078c4dc879d0a15078e48085350a0a0eb446688a10f2e1f1c67489b70ac218e4364840b18f9054e349815303c61f2a1e4c2110649078e4d4868b136231e44a98435075a233c0f18cbf0de618ec0d58c5883c726dc4d480491935054e3e38c7e816b31e44a988cf02a61a4465389390792240416b87f70502078c3b080b5065e0d54150803d03020fec31640b598f2254c64983c91202026c0a98ca712720b5c05a86910576068c1ea813f079e32b20f1c7f7050e26d4140826118f2254c0a983c912021a4405a8c93119e31d40f183cf027e0f541aa803d07f631a431889b90d722ed2641c6f30e7d31d61e489011926054c63c8953194e24e416b809b19da0aea3fbcc7912a6054c65389390792240416b8c930d2202d41e983d9065e04fc67383cf8a6a337a1e4cc7912a6054c65389390d22) (ReplayFast.packedGroup 6 0x1e7a697c687106534b629c81e3144613cc03c806f0fd60f9c3cf4d2b9012288a694c7891401349e0f187fb0fb60f9c3f54d258c0e2f343174d2386620b9a0e6c1cd0c793486029805703b1347e121824703a5347629c81e30ff61fac1f38a590fb50f9e1f384f099fb1de467e4d1b8e7e1cf41328cca9a33183c10486b09a2f0cc468ac1450765344e19c8d1180fa0a8a687c6070dc618ba686c019088d342e3658d0989921cf2040c081100a1fea683c7110c9d34161758cf29a0702ac06e4a9d8a762a72680c6d9005e218267fc8e11152290a21cc439086e178a67ec0ab0a3133ee0d38a2499f301ac67bc3310545131626285e299eb09b41d84cf3866e060c1504cef93ee132c4d04ced84da0b941d84ceb8cfa33a61368b5a99cf0cbc1504ce58fbe201a671c65b0c2d337e02c80550bd1235e46b804e800b0fdc002884099b7053c3f0881499a30fcc2784917922e0bc41748914922f246c17589348b4b169417082eb1261169648a82d9122d16566688595139616944de45958b2a166c4dd4cd193c627242c889d6999f08143594ccd895612d42334ccb8992130c5214cc98efe270a663c08906ba0aaa47ac8f5122e0bd447c48f585c60b8447a4cc392be1b0c4ad4cc185ea00640ec4cbf825e059a65ec25704b605fa65dc1c10cb132e610983cb0d6132d61e586ae99671a1c3274cb18f061dfc4bb4caf8f0232b63bf89d0994b3294653c9fb0d8627b2652c61513d93236361861493d332344fb86c313d1328e26580190889327e49789f5168e25922ecc60f176517562ec804b0ba932763a3874f0d5d326e3c1877d12f9325609c80b091ff23fc2a18549120d23fe4cd854711fd324e14982aa804f016c0134c8d8d7a1b244f34c8b920a026c4ab487390e626f429a8906990f05ec23a86b698fb045428148678bda16044334c798f0231ce3c1896e9627089c35848738a5a151c48148718d5e2134378486f8d6221b60b7862e90cf15ac2c1884d0079216e3f5811b03c52136357822d0d6d20e60a682ef076d20be30383ff08ea1aba413c1850c2d14962928aa6859f1974589401f8eee0b3a007c053001d006e029801a803b014c00f400f801e007200dc00f0035007e007801e805f20e4017400590720012410c839105d207e41c881e903720e4413404190b601023f8c8670fe11f8643387e08fbf219c3ef47db90da1f6a40cc86d1035201643688048fd321b43f4480990e22132401c87110311ffe43888028ffb21bc41047f590de20223c8c8730f2101063ff80408fe31ff4020402f8fea00ba3f7c7ef005d1f863f8802e800b1f8400247df8fbe00123edc7db000931be37d8ccc98a314c46284a218cc2288253bc01114ed289e0098a26981f199c60747ed8c0e1fb238dc05f0e352b2e37a8aca98af197462b4ae18ede2b82167c297059d2c963bb8b2498ab1ddc62a4c4185fe3102635c66317511c76306871c950f182c543427180ae09c20a7c055029d054602a815081030024040426f80ae09ba0c5c00b03150636005818c814b004405241af802606ba0d6c0130359107e00a841e8843005421043f7801a0fda1fac00d07e9133602c84cc803b001c00e401b800e006a267c059099d007e003801e80ff002403f4c5f8606329a58dc68116351f763ba87dc89cb018427244e180c21382271c06109c50a2e02f828a8513017c144428d80be0a320b2c05d02c905ae02e816a82cf01740b3416980ba05a262cc05d191530ce2438476965314d45b74b25852a3152173c14d05ce0eca58fc1170b1a00ec1b34b0980420382583c4730d692bee21586589517182c39284731515297e23986ae8e0711cc30587250d5d1a9e010846681df11cc25d40b5936e02d41c68b28816b1c0c4ca86a7136203bc05a867b14be26d2381c70318fd297e38c871119a226e2381c70301de1c8c64247d78042038a381c0b50cb6233c4d887d70e060d541a9803d1422197c14384dd18d626ba381c7d7136202d432d88cf1422197c14389af07ae32341e9830905321c0a3ebc0b519262842077c7d701de265435389b1148a31fa353c66b016903be3eb89b701de0a1c52f40ef81de26dc1a988cf06aa00f43eb80b50cb61a9c52fca5f163d20ce3ba8b0681df02d432d88cf10660a1c13d8281136a2c7c14c83270ce226bc30281b70326194c2f8842707f6013c077803c90671f5c05a865b119e0f4c1eb830910660a643818c6f02c226d433889af0c0a2bec584803c9067196c4d88a110cbe20ca58fca1101692c261fd84970c512bee14c8325045a18140ce862a952b0a645e847d798fe1f144da87d7136d2a0608283d494bf2ca4522c76f0f7120ce4d787570db632123f6c6e10d5e121c31447d78e6a02d432d88cf142219c43b789af0f82181432881bb14bd10f609a832687971b7436f803c83c730cc02040b598d226e40f18c7912a602d44ca8833061224042a483cb135a296c4d4853316de10542c789b10ede1eea1e5c0b5132a26e4419830912021524181893918f2254c16981e30796233c01283ad0626072446688a10bbe1fb44da8287148a26a404d82b9057609140d187d7087a0cbc150818103ee1a24584443d8e060f5c3b2813f0f76030c2c7843d0a1d29163b887bb1876174454047ed92020eb4466888909961cf43a0821f0fee09bc41588710fda)) (q (ReplayFast.packedGroup 6 0x1c8c47186650c76068c05882d085df0da41ce8a67117d006600c82ef08453b7e1f0862895bf0f8456f4edd8db62a6a76dc3411bb13b661488bd29daf1274252873c9dab09b41db4ed380f622d2768c21f07613b3e16881df05952f765ee88ee9d9b0f847614ecb87c20ff462388ce983f2f94610852d0a4e307a764c34905413b1e5e4875a9d8b03fc6b9cd73099d3b0e29c84f09d83163c5534bcb80c2017c35c86c317953afe38988e69557017c02e8aaa9d7b0f641c683649d771bcc391873f0d7a239a60acc1511853ae62dc8eb78f02235a75aca73055d3ace279806b016e036a600c63318012cd61b48b349d630d041514eaf80ba016c0218ea69d5b149c2864eab80be016c0de830103f53aa60cc862a9d4f02dc07046578ec2195a060c2f500320302631c05f00ba318a752c3871d46041c5154ea385ee0aaa750c291064939063b78e409d3f0aec05082b7024618ec5738a249d3b1e742d74e9b8a7a2d2236bc77f09e2296403e86d70f293a4e15682a902263a4a74cc29105523a5e1ab835900793a561498609055a0aa4315862d02261254749c23900793a463f1886a94ab183c352823714aa319a747c765064e0cb408b822b00793a36304862e9d17125c08b803c9d13041407c4b518da62d42743c3970f753a161ca87b89d0720b41374e81932225ec61f89629cff021c1554e7d801a002c30d486185d20d047298a590efe0a842788d110daf088c51b8483005e218436b4e7b811203e273cc5231ab139de16a82b69ceb1dac3b182c9059a04dc0584e738dea2512738ca65138139be22c88809cdb09ac5214e3d831238f2735c3dd0a1139a6391864e9ccf045c08583289abf357c2794e659a161faa731c55b01b5398624384749cbf04440b34e5d821603e272dc2d905413966305876f0cb1395e3ba86589cab16ac1bd87a09ca70d043ca4a3787e60fac51b4e4f954a106c23783de9473392c51c8d1f1c9d394628684a10a1528e64138a389c9f33ec51181d3043e290268fc1a71a3e18ea726c0990a16047c05f4e4b830a28e2724c2fd070e2c92723c2fd058d391604d80be9c87182c3938dc29c831c8c3dc4e3f893e133271ec347054138ee09880b09c7304c407c4e378b22142271ac1871c670d0415047f98ff20e12718c0ad05a138be1ea83d10ea61f2a716c34105cd09ce3b982729c571c543574e298e5217343e04e278f821d1c3dd4e258156154c5804e23873a1f02710c2d105fe02c270fc1a305a138763e283930f71386e41181ac9c33091470c4a35946a06b270cc23f0761385e0a68bad1c2b17ac24e84ce9c271b245544e11882a133a707c7710ed9383616a8b349c1709b4704c4cb0e81381e19e82a11c0b086c1d84e0380ea01a2700c33f02960eca6ffc7130fa137f650286389bf7153c27385029bf31a243284df784220cb26fac25d075137ce108839f06592bd616a8af48307060c51c4d11867e34426f8c4110a112a261a08a889bdf025c15c434d869a37b63f088309bd729dc2854de98ec61eda6f3c41d0c7134d62ce8d349bcb028c2854d7d8fc220c41a546758cea35f21e3c3c703e5378e1a883249bc3153c0574ddf84a20a2a6eec58f0f81376e1b78d169bb30bb45444b198e022c626ebc52709e537561da81010761374e1338ae70e81374623f84f09b9f37341d980ff09e5373608184f29b97155428c4dc980fa13ca6e3c26715ce1cfa6e2c765071a1f1c2dc87ba9b8708443584dc1854a184c27c4dbf8352074a6dec04b085d36ee20a8bbc9b7314a45b74d5f94b2062403e83f31abd36de09983a6825f04bc0b44db58daa0d0c3ca4db38312185a6d8c6e30dc200f26d7c4150cdf19bc31e4c4f882a14ca512c41b083a2892297c52f0b32313a6d6c10b065536ae193822b065936a60cf862a9b4f09b433e8740828f0d140a383b69b4b0ae46c7837503c5368e1ce83249b43067c37186e105520ab4089803c9b3f1e0c52889709b3b236c0274d078c16341a6cdc305164d36663b885d10e5a1f026cbc7c714b5365603784f29b2704c40574d918942049c5114d8f8572091415d4d8d80da0a8a6c5c691004211926c4c1870cf2185a6c3c2850eb536162bd89d49b0701d43ed4d818a4e1422681c2ff1a0535fe22584028b5b20042d64d7d830e2da26bdc3e1168935e602c80570e8135de690818711b917b62f6805d00c2180a6bac015002214326b9c02f10a920ce30288329ae30fb42784a298aa228a258ecb1d0e8535be29185089adb090c12381d69ad70bbc6b4c14d076933f6275855519f935466a886b09acf121c2014d3b8d0634ea6b2c7831a51358e20a84409ac31fa43f74d5f87d628e26aec5e3023e17aa6adc4c909061cf26acc14b0bc9103620685089aaf1e344fd4af395e60542665c059199533b61988cec9aab1b6c3144d5382de1ad26a8c16f0c55353e26386bf0e792cde0d18b369a9b053c579c7f1102920ce341883286730ce45794d4b83c635263f2801b0889351e02c80550bd5351636a88269a8712142704d41866a05341d94d3f9176013a69ec52d139134ee3028b16824302ac3bc82ca80cf048403380ec9a73049c2cc8a228feb198c30c40a58fea0292003c0630a15000600480070002030269bc47109c134d608e85e49a67128c2844d318a72078c51184f309e20fcc1f587eb00e6) (q (ReplayFast.packedGroup 6 0x13ac5584ab58f06230c1488b8511e60d2c45b82f1113a0144022804310f2011c3bf878111ce235c5a988bf16b22d9447181a90c76311415b86f306d21ef474f8ab496cb2f743b787230cb21edc205858f0b9214244694b598346071c15b83691c812d4e5c288f30ee60e7416487b91c82068c3798b5286970d2c13888b5060e2d9416e88bf0f06230c5c18b5896cb1e0c4618271116a0c1c1a5805f00ba016c30b818103e6068c5ac88bf0576024407080d90a4201ac0438b6496b3016c02f81f303462e14479877316b20e744718b550f712f7e477834b008a010c0238d3f17be394c4634bdf970a23cc0238045008634fc4778271116a30041848bdf116d300602f805d006600c475e83da97bf0d2c5d44bcb96e6234a2c4c3070ab6021c3eb453b8a7623aa1a5cb8511e61b245e588ea84e330044718b8511e60b0c46d858911d60d2c477827119c61f14463865f0c2e0bcc36188e717be385c45d8e9d118635042ec836b0ee622fa74ecb8511e609c42c488eb15ee338a70bc8c705e638cc4774ce391de2e144798bcb19c614ea138c8ef0b1223ac5c288f3113a0144022804310f2011c13888c70f8a2f2c29d865b0c2a385c69f8187031222dc34988cb05da2d441f280770f061fac46187d315560cbc6c64e1791de2e144798271118e162447587c5155f2f4c418c351155509c60c085891802238c05c8b8511e60b0c46d889d00a20eb40a68aaf0eca1dc43b988d3117e21cc16d809b017e2bf4035883111760ab41578311065e07241d983b704e209041ba88290a5f078c20e852e906323bc4188e52955f0d2c4778bdf17ba01140218047155e1db476c8e531a7d2f7e16188db008a010c02384e709d2234c5ef88d6955f16244758b8511e62abc389834b17ba011c01a86b90d5e20c445d847517ba13a45d948318b1223bc16188db05e61b4c36a814d00a221e40c3834100ee20c2138c3b3076e0904138483187660edc5208241105609c238dc7130f8a0e343dc434b869623ba29dcb8511e61844030805f0eba1c4c38d434b919e0b0c46d853b0b1223ac5c288f300a221e41a586d50da62f2c3e288c700f229044298b491c2d01e603c84f286970b0c46d853b1802238c32f858900a221e451086170c2a1e541f982210f0613cc54e807914821f8442988311c2e0d2a2c4c2c30e6a3a743e88e9d11de2e14479878311860e342c44e9d91de3ba460088e30586236c47785470cba1b246708b8511e622740288879029a0bcc57e8bad194217ac2c78ed7068a3a7445f8dc7199613243f581251b493ba63648b8511e6231c3c1879511860cbc5554ee7835a18f2772c04708653b8e0bb8ee182da310a76ecafd0c2d3aee748870e9d731aec39e488587262212759c2c311b60da41ce8d23118530063088c0096d319c45b44b3d8ede1c6459e4eab80be017417e838707a117ce17b85f29c23227402887e310aa38442844e6d887e0312706c4810bd53526110861698db0a5427587790ed930762918c6c98171b343f54be98cc62e4a5e3c32f066a30725e1c54f0a312efe0228043008e13a475b4b718ef22f1a402c7330d610b0e1618b71119d17ce1c38c62858723bc1618bc48bdb017402d8031011e038a294c2671cd9108e368826b0e7d0bbe1b48bc28587108c1778c21177e1f1c46387c311d623bc5f283e10a520b0c2f688e2858717cc45f82c3116e3aac34586851816232a161c5f3117e017402d867d04da13cc03580db01c61dfc75d80910586239c286840b1cb117ce282805d00b6010c1598eb28a530bbc6108be507c2108c5df87c7118e1f0c47580b911de177c02888790be61574465877f07da0fc447388df09e61e0c29488c311c61dbc39187c106d20e7445f82dd1b9e2fa445b826d07620ed41a083430fde1f84402881500fe054408f800697d32f740228043008e1a145fa86511c1a34fa5f2c4f1177f149c610452985de0f842948c210bdb017402d852716ee13cc286806b0122036a294c4230f8623ac33282ef113a017402d805110f214842a9855d11a6232c20a83e30a1214342798091024a018c03580d9154a18f467d8a27116e0c0445f442385de02e4477889d00ba016c02888790bda3084290855d1196108c475867b0efe2fe447383e107e20f8c46f84f300d614a44718415154e14342c78091024a018c74e80d9117e2efc379863f0352289c3e984c11a912efe16988eb0b1e3a7445f88e3119619ec5ee889d00a221e43de836916d61ae476b8bee96d718a431781e70d3514a647780450086011c3b787231d721eda211c2ef0bda15744658521084614a447186811692237a294c2ef0bda157446588ef0a52017c030875b0d72288476e88de8a530bbc2f6855d1196308420a84230cb62daa211cc2105de17b42ae88cb00c2017c5f4875c85df23bc1778b8511e62efc2c78be51d3a22fc61088b50a5215942ef82e308453a763b98e9c977f2e1447982ef184222d429488ef16de22fc3b98bbf1d3b1eec1ce8bd29a671f8c42e85ae97870ec41ce8bc297b712946994a8983320aba211c89d00a23a72177cc21116a14a447785df113a01440228043008e2f6c46b877d0f061dfc47988c311ce1f0c2dc87c7118e0bcc54488bb05220bbc21188bf1d3b026c5b78d8f14ce3944093880190023a72211c8eb0a0a010c3b987c10de6) (ReplayFast.packedGroup 6 0x9c446f806100be0114021804705de1d643478681116e238c21782f1097e22fc0d482bb01222ac475b44bf839e234c4778bdd006a10d401988bb16e22f4a177cb8711de2f2429d41cf91de2f1429d8b6504e2237c030805f10ea2d8c3ac868111c6105431e82c311b6150c43a88ef088e231c13888df0a76017c5b2806116c61d6434788b70d02238c178803307c210542208a2d088612fc20c84810e6a091c0d481cf117e1dcc1778ddd18a238440a2812307692d8e5b1853a90eb14ec5b2806100be196c33588750eb12cbe0d48e769177139c200453b91de2f145b288bb11ce14ec47188eb0cf60b0c46d8543088e231c265803307c210d413888df17ba227402880450086011c01a8401165e0a4c14b817b053205c469f88bf0d62230c31582e90de60dac198869b0e7a396c0e48223031a374c2208d171006104c5114b2f96ca22ec473853b11c623ac33d82c311b6150c265803307c22f745ef8d6311a514ee019843517ba011c01a87230d5e1ac4200847509d214ea54bc145165d22ee475883191de20be35e8418888f00cc1f0827111be0b0c46d8bdd008e150c22388bb170e23bc20c86b9152e0a4c41888eb099619ec35e88e708822f7c469841511c61c8c52e84e9105d2f7e3b884e70ed920c622388bb11de106435c8b8700c2017c3e2875b10621c4c6584447888e23ba54bc8cf00660f845fc444780c2017c20c86b9178a111c47587c51d8d111e20c86b90586236c2a1803307c210d45ee8047006a132c35e867b11ce110422386f30d621abc200847509d214ec4718415184114ee0bd8a5c888f0b0c46d8bb708321af4473867b0da21b3c16188db0996150c1d6803307c21d04223834909e217ac46780ff05460b6445f87730a75111e33d82c311b6132c2a1803307c21104250840b088e22740288045008621e402387f30fd629044168a9703c6364413785970b3a04941758d0d039e235c46982bd116a13ac45f80ab15612a5e205867b04e2237c5ee8265047e22dc31d88e30d0a1dbc734452b85d238ca019c03304e2237c5ee81db96ca18a2019cbd50cb609c446f80330d0223ac0ed86250a56239c5c38bdd0e462f7a295c2c311b6132c21a8bdd008e05b4216878511e61dbc32c86f30e7a1af4477436584e2066446f41db84e2237c5ee81da806709c446f8bdd0066076e5b2862e80670b0c46d8bed086a1a6c4718bd511a614ac13888df033e076c0f38a97006630044794033808e01140218d3f05b222fc17488c700be01740198031072633541b24a9797aa234c4718bed008e0114021827111be10d434d819f1a7e079c0ed8181180a23cc64888bf19aa230c54b88ee99ab1dcc14a839d059132460238045008634fc02f805d1cb60cbc4778a970682230c463838d07a12fb65ea88d311c6105432d827111be1a3c5f688bf168e22da5f6cb6504e2237c3478bd511a6238c5ee80450086011c5f68c0511e6324469f862f030205c40b788ef152e230c6738da2992309c446f8c6396ca2f745f84c0d8a562a9a602c2c311b614ac600c59b154d2fb645b827111be2f741758bf111752d9635c8b6497bf05bc3584b65883223ba57bc6f304e2237c5ee86290c5e1a0c0b788e30d62301254dc7711921106657b8a9b0832233c3ca832f0586236c13888df0a7213cc0358a8895ef2f4c0238045008634fc54d877d0efe23cc4738e530f2a231c197838d17a12a6e3c18b6486cb0d941e84419808e0114021841915ee34fa20cca9b04e2237c0cf829308322efe04383070559106613888df1536067c20c88e30586236c5ee88b50a8e2efc5f6862d0d222f7a5f6c27111be0b0c46d841911c62efc45a854707fa2f7e4658bdd0efa2ecc47987730ee222fc5f688d295ef1df472987830f2a23cc46388c3065e2bdc5554b1b86060aa255ac3fd15812a6e13888df116e2ad433688e30cfa23ac58d8a9a97071dbc3b64ab5916e10644718ab5117e2e0c5a38ab5117e0b840d48bc7181a234a5e3c40b04e2237c030805b082a232c1fe84610ab62f0657c88b497072efc5ee87830eda2d9614c88c2956b14ec3b98bc48a7709c446f80450086011c3bf87810f06239c46b88c309d20a5455d441984e2237c0228043008e1df4479876f0efe1e043c188e711ae230c2748c96869f37b41a7434b883218e2138c34b04e222d416180450086011c477853b0e6a1b243e88ab51a7e2d941848d89116d2d961a582c30a761cd43e888ef0d922e14479805f00ba2e041c68cd496b3156c2304ab586960b0c29d87350fa223bc13888b5170a23cc1828bd3071a318a557c06b056114ee47588ef06961e0c461853b0e8e1d3c5ee877f178114ee29d8b8511e6018402f86b90d863afc3ac453b970a23cc1a587c5118e1e0c461853b117e0a541ce877f0f2a2f1c473453b8f2a2e14479834b0f8a231c16e853b0f06230c5ee832f068222ec55788b71802238c3b787190ca2068c5dd8c64955f14ec13888b500be016c1838b8303f914ee5c288f317ba197c33b86710cf2238c46588eb116e06dc59e434b8696196c338853a86972e1447988ef17be2abc60f88c7170a23cc1a588b705e209c445a80450086011c55a82fb117e3004471877f0f02239c46b8b5916c930060d48c45081606a45c288f3113a0144022804310f2011c3c08e9f0576235c469809116a7))))) (q (q (q (ReplayFast.packedGroup 6 0x2c360b18602960b1dfc4a24af78e3e1eda0f5c03103d6008a2fcc6ad0af1058601885f902c20f2c3ad4ab1836e07e252ac03108e203cc52a803c8cc31054330863888ef122423b483192f225cc48c883112e92aae4b98187123128de09b83a6944b15e408580f691ef00dc2c648f392f21b244b948ef80621eec45b87b691d724d449888f712660b6c1b58d408a6f19cc1f8853717f5239e4d8894313163b6c48548e3928e39cc4a148df890a15e4085848f0b191216253848509c5236e1b085790216124c2c648d381521462467c1b90591232e1d188c2918f174439487b691871cac3dc48bf84ba1cc245dc43319ad22de09b8a84916b0604413489d804207f2449c02103f521e612d8044907302b428c47bf80621efa36bc29f0dad20c63648c6a905f0b5c53348278cba3382402c6c71b65195e01881070079194e32b86528daf002436b47d58ce62d72005c00b1c951ece0058a368cff19b45c945f3802a28922f6c01319f514ee02a8d4c89f31da464344c5912633fa20cc2e5185d0d9629b84c485df198c41342c38cfe3302138c6631a8907963b88b0c83b7183465d41b18c1e1eca0a9c7231cb101de3bc8e2480c30a546d1405f895e10ba02ec465095211a202dc1b10089011e018872d151a010c32a40458062013a021c031160900ce4db8a01183a271a018c031075a0bbc01988cb04e2237c5ee81db0cb61a443468683116e245c47588e304da2d9402188bf0352074c0c0862f07c20ff422c805e80872e1447982c311b600c413888df0066232c0ed868d11d61a4445b826d008e011402182ef1a7e1dcc02d88b510723acc1988c1480b709c446f80331196076c341805b0be6233a02dc27111be00cc46581db17aa234c5c288f30ee600c4023804500860bbc69f8b6517ba016c22c862f030205c456a816d11860e7403b82d080b72f5446982c311b609c446f80331196076c296868311c6017402d806100d6036c048850d179a2dda030c8d30586236c13888df0066232c296868300c2016c27a83e11dca118203bc2c311b602440698c1d11e605b466a405f8062011c022804305de34fc16188db119e14e41d6830b09ea17b476940318066232c13888df006222dc348805f119e2d9403b405f806222dc46388ef0586236c29c827111be00cc4658691008e011402182ef1a7e017c02e805b08321ae41b281e5117e13e445a830903fa07ec0c081a3054a01ac0a98cf089f3011c022804305de34fc13888df00f62e5427c818107c218c20f2c047008a010c1778d3f0f06230c13888df0066232c348805f00b60bf40f28eaa86cb0b0c46d8047008a010c1778d3f09de14e413888df0066232c348806100be016c16982d905da07ec45f88b5037a17b42aa8ee50fa900c601881da811f2f3431440778066232c13888df17ba2c5a018cb87006223ba028c5990a1100c613888df0066232c34688eb008e011402182ef1a7e0bac34188e3118e00c403b88bf03520aec15b81230cb622740288783011d01de13888df0066232c34688eb008e011402182ef1a7e0bac028887907261dcc17f88b511de106441786d100ee1e0c36788e711861fbc14a836507862f421b2c27111be00cc4658047008a010c1778d3f05d61a0c471865b113a21e455587b9065e1bcc6c687db0c72106c610408f98de2e4a018c27111be00cc465868d11d6011c022804305de34fc175868311c6196c4638031011e233c1fe8bd511a602c41b2853b117e201441888e6900b0a5c13888df0066232c341868d17ba01140238b650c5e05bc0b682cd0ee620121b2c27111be00cc46583fd0d1a23ac5b28af6811f22d4023804500860bbc5c68d3e8063238c02182ef0066232c16188db00ba016c01885f3119e023c2f6836501b2155404880b711a6307414b88f307261dcc16481a316aa37722f9c033119609c446f806100b6011c1fe8bd50ab630aa1b2c2ef0066232c02e805b006213bc04785ed01b215540488bca85df0bbc2f988b706ca0bc446345f385de0b4c01988cb04e2237c02f805b033e1a440fe436585de00cc465827111be23bc20c86b906ca1a4445b82e10be622fa1b2c27111be2f7475442ef84e2237c01988cb03b61a344758b9b04e2237c01988cb17ba2d9417783fd17e10bbe46988bb0de60d9446381db04e2237c01988cb0d1a23ac34188e30dea239c5ee8b650d621a4445b85f3117e06a4177830517810bbe13888df0066232c5ee817b03320bbc31784591d5d22ee1b288c703b6196c13888df0066232c34188e30d2222dc2f98b93117d17ce2f98b8090eb0bdc1c982c88a7706a45e3863e83b709c446f8bdd03b609c446f803311960ff41f08be5119d12fe03582aa86cb0d946104447829a39121b2c8ef06ca22fc16188db04e2237c01988cb17ba106435c84470cb61a443468683116e23ac471826d0352074c0c08ecb0c5d111e20c86b90066232c13888df17ba18a422383fd119d0d9660f836504e2237c01988cb07fa318a1b2c8cf04e2237c01988cb17ba12fc348868d116e23ac1368b6506ca14ec6bd862e8a770a3c16188db055a0abc17d832f107222d225fc8cf04e2237c5ee84f107c2076a223c27111be0b0c46d8bdd08321ae476f8c4685df066462141cf868200d616a82a0806723bc0e788d3088e231c5c38035086a00cc45d853b16ca) (ReplayFast.packedGroup 6 0x3e863b7865902ee1db27cfc76d02fe1dcc0e34f9d89d61de428a4f9b996225ec3c689f89f331bd47844f9793fa27e4496896313e63e5637a867e9de31dcc1c98ef09f2713ac5fb4f919db23e3e17b82a89f1b326c7c5c78912f53e264d08aa713853e1e30c8c8d128a061c4944f718efa3dc273fc3051cfd3e0e7c18ca49ad326344ee8d69121932966528a009f0b13c44dc4f839eee3dc27c0c77d13e53df67be8a009eff18644f54f7d925e27b46538d8912952e964f589f3125a2e944a4459b9402271c2cd89e09ef710544e14f7993e210544d14f6d9eda27227bbc77d1eeb1dfc4fd4f6f9ede3dce5008f718f0a27e27b7ccc90efa3db64f18c4713713dae7b58f549a7b34f44f14f6b8efa32927b4c60d032a1db4323817e9ecf27f44fc8b6913d53d9615482af060e02327b1c9af13662ccc4da4f61937e271459989c29ebf27f44e389a513e62b2c4fc497f9306263c4bf898b159626327aec9431276251c4a28acb126d31264a8896112be257462489589eb72c144a44f599eaa27a47abc77f0c2a279a585c76f16153d564fe89f9166627aa7a9ca27056d32d601e847119692f1e6a28bc69ea304dc098832c9e9f04c405b4f4d8f922c327a5c65f0c7519e60d181c3036a27d433c863a9e9314e429389e30b6a27227a3c37d06fe288a7a2c19f06060ac27a1c6f51e83199431c4f3f85260a644a5833b12f9030e0a185e5024a030a74fc1a70e0e18ea550c5c10b7a0112251c1a90c76128c74f82bb056e2b9c20f812315413cf638a871700890b3601e8ed905992ac60c88ab09e77124c76c41c58aae071278bc605036e3c5a79cc19315212b7e39e8adf08813cde0cd82b09e6b2fdc28c842b01520112414c82904dd3cce41b83849e6303fc29d4f2f810e37ea796c6050d0a194267ac2f119e93c1e3c1894c9d33174c2e880449947181474c47bf874a17143e041c58c0a1a0c5fd404f925a24444fe8ca313c1007e00f85d1009e1eb43d487bf052e0714168851303b5013e783804e9e3f0e8c0224f07803e174439787be803f3c1c3e08f1f003d3c1e1d183a51e0d3cae1d18f29874a0112793c0f500892f062a68bc09e4b06e4168408b8a0631f40454f2186023c82719c68b1c653c8e13d81f29c671cb47194f21874a029c1634df98e3237e278fc0ad1de538c61d28e309e3b0d041d94f1b87323c661cd80449e2f1a1432a4f15953e1fba789c387064d3c46127875a9e1f183432c47278e4e1c940224f0d90321fba785c28f05f23152784c6bd16d93c1e0e1860d008a1cb457d41bd851e0be40de4f058d7a1cfa781c35d02cd3c063e887ba9dff1c847634efd8e521f0277dc28f05f2233a77cc9a50efe268277bc78312d93bd6117828a9de71cb439780449de31f443db4eef804e157c06f4eed83423a4c3174eeb884a1472774c71704fa1d62772c30902c60372126c24d05153b7e1cb87b8996f30ec76387b8859b020c15541bd837a1ddc166451d996e147276cc35d06b600f25c2c3411c320ec41508e07039606bc5c2818c929f0be41478e9291fb253c47e82dd11f1253e17982e3129d3b4e48682f313193b463c6878b12dd2ad63b38ab49ad709b46b54ecb83220aa2763c71f00893afe10780449d7b04ec2e18eb7872a0112759c6590ca21a0c2164eaf8ec63aae39787b89d5326ec3c089c69d3b0d541a9803c9d331a0c02d4a4b94960ada74bc78113752eae1548bab055d3a561128ed09c0b08847024e8b8cf2249433689e48cf3197c33c8926806300c47454e8f80623a3a749c0311d2539ce0188e989cd300c474a4db1806236c26d0c0311b4132e60188cb8965700c45954cb5806232d2375c0310dd5319e0188c66879700c41e54a8d80622a32549c0311525008e0188022804b00c40124a8580622a1201ec0310079294e0188a529cbb04cc72e4e5985420a9430c810309061fba725c65f0312185c11282a09c67109c3294e2593aa1e1c5004e178e321dbc59e864f084e010a708c65f0c292e261808b889bdb00c42c18581007937763b58a1897d714c45f54dd389ce0a543b88ae30b7e152c05687c10a2a12dc022884704ae0cb46d1c10901f1364611b82ae9b1b10645204d738f7221e41684d4d8062067c6d4862d092a3a4a6a2c0311d2d350629684f30bca001c07f80bb029e01fc3ff88129a7f178c6ac8d729a2f1e04490404f80621ee43db81e502760e8c0274cff8a2a147c2aa80ae916f00c43bb82cd0caa22dc3284cfb833e0ab2673c4b319cb13ac2bc8b5317a3042c5e84ce3815e1464273808c908f0e7c19282570f8110f609d843c8b0b00c42c2884699830ddc3d04cbb990e2804648c78113ad321e3be878713a9318e4fe877d13fd310e1488c2f84260caa610ca730559307e3b087b10d5d30761b58c1585ba2fba602c0310e26183c65a4c018f121df41c3897a97f700c41fe86290c5a31f424b8237007919be0d4866e97db12bc23a4be5806211c42bf803c97bb29043cf807301ce01a2551c68b15452f560c98cbc97a71cbc3e04bd1826203da5e6c6bd12892f2e340865097931a0c3284bc781e60caa5e2c20b0d612f06212851491271a4c4494b9b99ca01fa5c3c6ff0e7d2e163fe881697031e344994b778fde206415b8b718352062a5b2c34304d60ec25b1c3450f29131e26383ef08812d563f58dc703c5)) (q (ReplayFast.packedGroup 6 0xe6c7ce8a078b8e011247fc19502c907c606b8ded0a02160c2bd87b5074e124c1b4839f073a0e341d08169185e189c1fe816511fe1a1434787d11ad62c1c6b4802503e23d7c7ae80dd1892281c5d84d699ebe3d746248a0705720adc04881a301b60c340f982610efe35a26b5c5c9156e2a145f948ff81ae30bc1fe86270c3e0e9c1c6839f1bda13a447f8ea70d3523fe06b83a7185e187c6f68d6b074e0e743da80d7074230bc1fe80270af60e342c181690a02124c31381650616038c7c988ff0d020e9c1ce836907c2196c7ee877f1f913e4e27487710b9202bc28c4c2f81ae15ec1d3838d0b060e840b4839d073e37b428087b509260da41f0865b1afe100c22d8457156e3e4c11a8229185e3d647b78044985f1a4c617829105560cac1888f4f1cc53e4e1ce83a1071a0e7c1b4865b02ca30bc5838f589edf173439480ee985f196c3438693174a30bc1058713204a1aca7abcf571ea93a9e1468319170535ae10587130d6130be48b8f8712b627945328924956f17247c9416585223f8a06bc7b5074e124c43e88810c3e189c22586830d1a035c0b2857f007a29767b98a139f56082c35886b508e61cca191c9c9063f1df44e3416590fa124c1f08165063e13ac2b781b11edd0c7e7b98fab14ba284c18f84730d6a0c8c2bc431f9f561ccc358831f15761dec28e81370089284e14a83870b1a2c7c0798c2e8c07257c35e896082cb124c148901e81af21f4440868d0d221a0c22b844b08b6189c30f87b5074e124c1f0865b073e0e341468e2d01ae05942bf803d04160c6435886b50f6215bc55d4165871a0e74810830b14060e841c6839d06d216340888ea71ad5035e1ce839f071a0a341d08493142616e42bf803d0632035c2b780b71fd60c2c55b81650c061eac25d8fb49fd73514103823a81af0e741c6836901ae1db43d38603027e3e5c2d28b051e3a3f163bf898c86330c7c18c823a81af0e341ce82911a8a39cc3b682af06221e9c06b860294270e745094e6f8f4e1db2716c5c9203129762b586af09721cca3dac4fb1cdd0e9e8038f9b1fd6187c1d3856b0f6a1aba1d3cf9b1fd6189c30f849307c2406c52e857f0af600f44408e6f08b6115c3418691074e15bc1ddc2090d690e9e01e8fab06d20e9c7f783bb026e04b41cb830b01c2245c7ff8b3b9676240c676c78312d52cee3c1900e87773eac58343a7a03a33b41d38b0d1db20eec59d4ced825a17643d3860294bb3e6c80d8feb0c3e3eac67684e907fa140427d8ded205240b452e8fc5146e0e5c5834a3786d20e9c51b8e2d025a036c0f880dc9f8b3e6c7f5861f1f560da434d80270e261abc3588473044e3f043ad87c51c5a0c2c51b80de94bb187c3b7870314ba1c8c7e281770cb140b67d583a5160d40a67cd8ced1bda13a42ec87b11a3133b680d8f9b1fd6187c7d5862709262204348868d204240a42b786af0e5233b4815c397008940a67d5849319da0e5c2c69027821615e4812c473008933b61b483e1140613c44b5891d136a26046768938a04340842ec876b203d408e1708a64a0431d9480fd0130b1940763b98ad6a0373e6c7f5861f1f5613ac3b8901909f637b428c8137160d40664408e6f08963e4a80bc57f00794056501900f0f0626dc4f08c47138d404e08a8117055d3f3e17c8fcea0233b647a2500f89e225aa1ddc3bb077a180a7c8c28f1f21240e2a085271205284e50183e109e226cc4da89b1123a284c4a9500d85f60aa26b5c4f1136a26b448e89011ad62602586c7c71619402e17d8fce9fd73e6c7f5856b1fbe04ec43e8b071bd93fae7f59007993634a2583c209008a183c5834feb9f363fec43e850108ae116c22c84931afe40147f58397072a401c804c7290089401e07780449fd715ec2748feb1bda15ec27483691a3209743d883a7146e04b406d85d91c5b38b44bd89e11322252469189109c5b1e0c4b8896711f638b44994feb9de23fbc3558feaa00b3e6c2498713080e400e68c8deca0033ffc3c1894d12ea299448c4fff92c627cc532892c9ffb1e0c4b94ffb8926100a7fcced905553c4612e8f109fef278429689c69feb1f1438f8d869fe7012c0998ff1986615e27f7c773173d3fb627889ae9fd73f942bc4fe9936e271c7f3c52709e13f96085813301ed3f8e6a282ae9fc325cc3c189ea9fbf09745d1487b934e24bc4fa89c910f6244a7eec9a1125227bc4e1887b12193f6e7ba8a00890f14c429389948803121c2004d299a5225ea738c9551ce2247a601ced9055d21ee20a8c028003000443d404f809e26927ecc9fb0d7a27fa160c0db0582038a7ebcd6512f93f564a48fd3866237627e8c04d074d36be0d48dae9f9f0a3c1564fcd955624ca7e5c2d905453f264b18949138e20bc4884fc792ca0b644a54fc5889610b27e1c78312f13f0622b848d09c1284e0d48a3c940f281c5094fbf857225926abcd570f121e144bb4d579aae25f2787c7751e1d29e64f589f914f227f27dec9a10a7a26ca204c457091a1022202c44b08093eee30486271f713ece4c48341128127a64f48fb313d53ee614c82591f6f08340bf4fb5873e0e840224fb393f21aec4fe4fb18f0a279a7b9cf771ee53ebe4a98a6512393eb64b58dd911f53eae12e82550d613ea6497894b05d624bc4fa8a6512c93e9e3e4875a9e933d244dc4fa5832a00f27d1c61512e5) (q (ReplayFast.packedGroup 6 0x594103865683df20c449941cd8f1a26ca0bbd00701ae1ed40e6844302ee187c341888103de196c34084e90af61404342835e88871dbc55b864319310d7e5068cb10ede009c1f089c7125a27f44f089a5171e132c2c78d0d0bd61f045e98911027e1cb47f8804518ea036a0f7c76f03de1c8c43341cd839a401a19dc78312d63f9c4b641cd81ae1ed40bb835f16760ff43d78ded0a02160c27484930c4e187c1f0865b06761a3c0e68bfd0de6110c7168ea688870a143e283d707a6110c49b8eff02ae0c3a5fec7c51b0e1ef42558fc0926f0bfc65f82728887300c1828765197e389a0e6c1cd1fde284a0e6ca0d1c5a24dc3c18969123225d4499896712da105429581cd088524de80e82af207a0ac219dc0d70f6a05dc1af8b3b07fa1ebc28084930c3e0f8432d833b0d351ebe3b88ab7193212dc217433b89ca28343d7901120863f0c6b18ef7126e0cec5fe4d63a0821e5439b878312d225d46b1896c9c5b08ac82086f30d6232c23d7c7d1141a10c47cd8f6f208638b42e788670f5e40da716c7bd0de6410259dc3e11c5a40521afc7b502ee189c30f80d70af616e4440901908ae1a44346835e9207029c022435f892615fc01e857b0b720f841af8fe920421eec3b2877312062c3459d4903941e240a810c7c71f36403c1468e71841208ea481cced1fce39c21afc57b0b72124c1f0835f0f761ef43b986f320ca3b6458689030ade4082832ca130adf1e0c48c89750cfe25321afc4930afe00f411587c706be3e6c35a86b10ade1e8c5d950638246288a830c4f113652c6e76c8b1a979b0a5c1684947979a251a566c4eb1599417e3c4877d12f538be71781ed07ad417613b823aa0b7252c1748992a0b30a3c17c82a8a0af25ac3c189b6a0ab25e43c689f69ef727bc4d08cef1ef61102207c40f144d2ff64b4897117fa25d2829cd750c762a940d58040926f24dc49f8bfd12854146012830d03e5413e4e08b6f121541364e18b6f1219412e3c6896ca07740ec022504992e21e344ee50478e82087c39e4903920626a429a8900a08b271c51689a4a08727f44f089f3138e2ff44d250418f0625a44ba8955945a25b24a8c95112c225744af8acb12a940fe38987bc9b1b36345114a8182122a0206cc30b01b140f6149830a9ce325b44aa898306d639c2082c10501ed40ee3b58763037e0b4251fca3f13b932f63b58cbca073337c46c5037a0661ee281ac78312e140ce3958044a06330cc7f885cd0f793eb67d68932a05f186430a86cd1e1b3c340c54fe39fc6254a816c1db008940a605085f29fc70dac4c04fbb8e5e076a0bbcfe302ed359635782570d6905de52e81768d3b0b6417688f88c371e244b941779f7635947dd8f9b0c361a7434a844b08ae3dbc0bb85cf20513f2e4ad8fcb128140a6022872b1f6140963648e10a04326dc4a48af1122105de7dd81771acb0f8432d8d651a51407e0c7817ea037398c06f830902d105de7dd8f9b0c361a7434a88db08b6035c1f0865b1bda05dc3b087651a321bcc6b289eb13e618647a58181034608240bf4f699ed21e52807c72b040a1ac20bbc60f0f761f443b6828102f6063c0bb823b078607ca802c17f034618ec4f9863b1ff71e0c4ba4fa393d63d2c4f94d659aca3da63c188f29acb1e0c7d1469d8d163fea30dcf9b1f76035c1f0869d0d2e112c43e85011bda186c6b28ffe8c371a5c32d8f690c353ffe3b781ee9acb182c3818e410b9e1ea40a986b104a6011230dcd291aca23cc4b98fcd0c3506e60dc82c91fe70b4418080b09fd7066c1544f6985263da40ca8fea9fe312cc6194feb84560aba7f1c4e910f93eee80290069f63183c75f86b08777183c1dd4f9381e2346401e46798cf227b26b3cd670d321c445c54f83941a3d8c3c18d9f12d225b460689749ec7271c4f98aa713493a9e4d289f31c8728b44e34cc392b6330c30a4dbd92f60dc44c84d69830e2522624c27f0eb530be2e685cf008929762bd887c942725ec496896313220b841b58ffe91d705f402281790e421ee43a9825e90f723ac49f477b84aa093c11d4641971a24321d3cf631fce3d82160c7750a2907c610586b481af0e9c24980d71bda07c416083190c82187c3428a5c8c83035c0f8849305820c641d384030d1637b47b9860f14250c66347869308050b0606b81f1074e0b0418c8389071621ec1fe869b1ee61c0c0224319858207c406b8ded09d20e9c3bd887b0c3e189c1fe869b185e082c72186b1051a190418c8aba985f3eec1d4813b1fe52e963ba8b9690f70e9c06b8ded03e20b0427486971ee6082c30586b10c822e5a3bdc4e9052a1dec30f83fd0eda1ddc34d477b852a1a5c3bb876d0c163dca160c0d703e237b41d38ba50c4e0b041a982850476082c7b942c181ae0e9c2808ba50c4e1a041fe861f0af607c46f6858309d21ed41f0865b0f9e312461782c107521dec02580f5027635a47f842c1941a009c1cd8169058221ec6de820b204a1ad26deca0d0f0a3f72617cc6d185e36f41d44c49809a3f047884ba581ae07c46f68501074e124c1f0865b08061a1c6248389071623fc5d28b071efa3e1c7d84c498926100c34384571afe07c406b8ded0af613a43da83a707c2196c3e78f11185e31243bd83a902763fcc3078b969ad3082c3b686b10e920c62624c39b160e3e0a617cc2f075204dc09d851c985f) (ReplayFast.packedGroup 6 0x33bc39e506585a6419447a508189d616d42a88516a0ff181c35c81930c5d285e2ad8a169b43067c3038da10c5d41ee2908a03142e21ca83bc6250dc23a4a832c0830561285e2748a1688a3147c2288518a033042c2bc4fbf8d7229ba7d4c26f0e81187630e8fd70c3a3e32789c0911d5939be53782a48bdb049c2f64e6789d61de43048ad69c5f2464170894c8c8f188c18c461d8c8e1ae430e86251e263dcc3708db10dc603cc7338e2f052a31b473780f3022e3c04193836920ca1df47c089fd0b361bec3d04e6f9d3a3b1a733c291202538be3238f731b621b8c3708f131c5e1a4435c81171e021f2c7df90191f520da47378e6704960a2a80cc77d13e624b44b189fd0df619fa7dfd0650efa258c0f88377132138be35c865b20ee3a747174f7b8d520caa717c69b01fa196c08885831e023dec05a87cb1c5e0da41c58389203223c444d88b113ea28044d3894b12ca3f1c4ff89e3008a1e5452c8fbf056e2edc24c8347024a06ac69350778d7241da83ccc630efa27cc4b189910df6330283bcf0120324196500904193264086729894aa0331df44f989a513fa278437d8b5ca02f0d4c11683249e27191c36d8f729d8f0a547894e6f87a60f5c0ae830e95ef03cc1b348e79f7a239c737877f1d8d15c62e68af689a7191c06b862f09a606642b84ec7934a10544e34e6f8efe27cc49689a5189319bc4b145718f8a1f0c0b781971bda0a6458f832b064a15c473744d381ae18bc0cc868f0c8e05bc80b81971bda0a642698117163e00f41c6848f065a31242b680f51d8e1ef2269c29906560c94079839f071a3ed401e82890e3e134c3ad501782de16e4780822f046a405c1cf83a115da011280bc3250eca389a7fac47103611cce14c832d04be3c9a323c6470e663dca7eecd45064d1cce30382990362084c7ee847108e61ac40cb803d0e6603cc7d58c609fbb06c4109817f08e61ac412d87329ef737b478084589eb327e45de89fc98cb0d4c63248e791ce27ca323c0d70d1e3dcc3238f589ed730344e44f598c0e2fc430388f71b86011407a8c6106d20e6c7d442cd860a0b32323cf730c0e035c5f88f730d1a035c32d86470c0e18bc0b786b10de61df47534dc38e2e370a1e4cfab07913c062be90168c8f3e0434780d70c0e23dc323862f0b4a06040b7877d0d6224b44a489630e2e06a472d8045056e0cbc07a8369065138ae28f80a90ac52cbe02f851e91ef11cc715488185ea2442344c58102c9191e3048c6c8c4f36ac6f64569807623da22cd0650a7240820f8c9f3125a26444b18b2f129105de11a836681af035c18c856903e23ffc3b787c11fe21cb45e9845902ee21f4274861f9e4e15e20f8d00701ae187c6f690790c3e0c6422c8ded07c2189c306865b03e23daa313c31908b21a247b9461f90fa116622c831902ee13a430f8ded0c4e0a6480c86471ad1116618c868311010c6618c845910f932a61ea823107b1116622c817681b3009c06c433b86763fa22fcc76b0ae236aa22ccca90c3e0c642b4849301ae0f847ac845908962adc7808f7b0b1a03cc08b8e671d1e0c9c3e0876b0bf13dee2bf907f00793d6618c88809e033fa43bf845788ae270a77fca5b0bfa2ada632cc651ad132a624980d71dfe00f4079811719513bfe06b861f210135fe07a906a88b72344451888b1352265c49d89830a7a218222bcfe713650d7e0b282910452410218cc5690926035c1f0865b20f63dec18c81771eb2183c7804319a0f6035c2b48e270ee61d943b084fb09263dec6bf8ab70af637b4280858307c2196c0bb835f08060c64747845b08ae15cc07a8f4f03e23f740b480db122e081c192832f046a3b540bf81a31dfd3f766248ff500893dee83d857b09f615a424980d707c2196c30f83fd0f5e05dc5068fdd1e02410c3bf8f7b14a13c062bd8ded041607c42b98e8f20e63c027eec3fd0af6035c83d84fb0f5e28340bb86270c3e37b428085830ad2124c1f0865b1c4e1a3c3b287731d1e009c7a7857301ea07c483b816901b6081c0bf81a31fba1dfc4e389a5162227ca83bc20720ed42067b9907fa0f207c283ec9a10a86277283dc0d702ee3dcc6f6820b0c1e37b435a90798ae641aa83bc2851d3a08ea83ac4cb134941ce74e8328a0e3095c1298e56a0df036c188506d8f0625f22b4c0d702ee124c2b68e8f0ad241b42038299203141b62b68ded20d70a646d5506985221db2833c32504960f4a81bce9d206e00f2832c9950a8626b2755c76f1d55417613d83d103be097a7e0c939030e247277fceff1f8141066a28324a06f080c82e50218a7a266a7dec9a113de270c7de8aa6a033187c3b64c61853231827c4cf8913dd40560d9825e9fdf06d416481e702fd3f064ad89bf15f22422624c7210f8a31227dbc2990426359e02280f506591a2634386891acd3bfe30c86150d8632fa76ac9e7128a24a44af81871cb538b625a84b90cb135a6103817e9ac71df44fe4cbf9ad224b265ac9eb125a36244a44c759992271a5c7c76b0ece2e3a590c9f7131a3b54494435f82ee035c148835f092614046f68d4516420592601c29106a239fa5fecd4514f90d7e0bb80d710fa0d7c4404b8f808a06cc3da4b4b8efa27aa59dc16f0c8524de29384f490631dfc4f747b59f6e0112321c29106a2366c5a544438e2632d21afc62705220fec6a2832515fe)))) (q (q (ReplayFast.packedGroup 6 0x27b44fa87350cb6264c1788b9d04e215dc4f18ccf175a244c50b8e351295333e2c7889b11e226e47a4885f1ab2178c5208853099e127c0ec4577932628042bd85b70b76011439a89b91e923ddc2be8ccf1a8a15da667c8b1113623c4430894a8aef0a442be821106562f1c2bb80f3199d22e60b08a011936058450090931eee424445c8e9ca13b27b429c894b1692269c349892f1b12061c3c982a08777160c6f6877f13f60f2c10583bb0655426e3f58a4103c6214c0a2821ea12b1c1431c84a10699424e0b0861d13da27d4500909319360cbc84a8ded046a08c41ab894b20b628043bf89fb1bda1b7c01d84e90af61f3c1508187125e1a4c1dd857908e613843ad86f30d563d2c0d18d69853235a21ddc573077542564dc8a01065e1dfc4fd8117079642546a28489036142564a5905b1d360a844d381870d2624ba849c1611402326c84881611fb542461098299152a0cac099908d81e60f2c6de508984060c922fac3d70bea058c0118b9d08c1333e1e58717199d3a962e58dbc9d2b11c45dc4cb986620ba41d8416182c23dca63bc29718ed1c561b482c682c33e340b0879918c21d1407a8dbc82c31c540b083690f421bcc3078cb911a300dc6f640599bda1b7c68c405380b2014c4688415088939c674e8d8682c318740b086930efa27ac4d28e9b136d1c5638a8f729cb30d5c0cd8291055138360cd8f648b5b049c2d64dbd8c1e23dc6de4de7822a404c0f382aa955f06045574dbd808a1c5c7d84d838f922b1a38ac7151f1934060c78e7099fb1e0c4b447158c3a058434987150d721b7c6f6877d144327ac4f989a5144226da38ac61d1696058438a8f8119fa37b238acd010426163c6c187150b19360e079811714ad1c5623886b30d6a1c5438b8f270ece15e25e3c291178e00f2680cf8102c23c0467ec20b0c1e063c14c8d1902fe2fa637981a31e952cae3078dc300890d366ac85e31482126c429834c910303d431347998c1e0a64595470b83622a542388e9c8e131c246f345e78ef20b221a6ca23099e05142f341618c3a2d2c7b98161069a0dc636f8dec869b3e047b981610af6035c3cc861d0d32160439a8371075a3e343c4877d113223b4496870b129232fc1758d890fea392c15282a10906040c1a6470b942e220438543718d3e1df4524889911da24b44c88be9129232fc1b84be99322285c5d689108f333e0430e869902c215ec32d877d0f3224b45f48b030831331602a805707691b661da8d4505220da46c344198b1e166c844896282c305847c043719b120bc415084190fea0cfc2418d0083b3126c31c41618c3a2d2c67e81d902c216ac634837102c23dcc7c6877d1492264429c8cd10db20b84175896312920e1c462c35115291b6634f87350db21c2c45cc6dd1fe91e6e2518b468db322644a48cbf18d6392c36c470b91723a941b48a6512c50dc60b081d90c3a1a6432d85ab18d21c2c6bb8ab305e210d439a877d1492396429c8d5919a20dc41bd879b0c72178c24d8cc48b5740e4466853911b10dc63c487a11d2a1c2484741618c3a3dcc34c816105e20bac3be857d132223144a441619ee615f432d83710b7616dc45985ab02c122e676c8291117228aa0b0cf8d0efa264402287c91d3a1c5c13f838902c20f5a459c77d11d916ae63483ad1aee2acc7c6877d1cb201144a482111a8a0a442d5832514ca0e644b143718c3a3dcc34c81d906e222cc634865b1aee2acc2be877d132223146c189489b2b35141488d87864e22e619280f321310dc62be865b06e222e2459cc69075a196c6bb8ab30afa22cc1388d871d2922ce32d8789075a1c2c6bb8ab30afa1df472c89490b561e84532870912c622cc4e388bd16e6149c6e7834f14820ecc08d8a229b0f16ac72c89489a6305342a38e0d0bd6348623f8e1083b33e040ec8cfd8efa24b2459c5510ef22c040568f3d1a4216a636f8f0083b316a4849858f0c3a1a640ec82e105ea1df42cd896319fa244210fc4cf0bd5076632d870b1aee2acc21a877d11da26dc4f0859f0b4214e445981e3005600b41778185043e1f9430c81d907d6003c6ca8a389a433e742128fb091671c2c6bb8ab30b3e34c22d4c61d0d32424c2c78f730cb642542be88b30efa1c2c46289910b560bc42d448c58cb61f2476c8d870de61d2438a8717172601144b1815b16ad1c2e0d3870b0c7516ae1b48dbd1a8a2a522d4cd771566163c74a85a90aa2231484689628b53271c2d485aa918b163c2a88f9d08161e6431c45ab936e271c45e85ab0a4e373c52148bd936e0fcc7f448b389be0dc417882f5118a4244459437180ae014c32d8d2103ae06040d488bd06e23e44462437180ae01541b883b49b0f137c3e48f010dbe361a752ced9051e0e1c75283252133082c01e437180ae01541b48371076e230484bc32f1529425632d8d77156622e43be89491b0626da6bbc015002618f245cc8b905d635da849c61d169542462ae8f4c973b196c1f08b9d0631423e520834f1a2a288a74ace9505dd42360d4863d057a102c048851c9a631684698485f87e61b4c30a47f3829617aa36cc2eb0db2217c3f9807d0549360e0c382eb0c320fac6c48e4b1b0539660c382eb0c320fac6c484191b0739646c182a4a11700bc735884107e942262a68f9c9ddb00ec776508797262462842c0750be618e2841c9f713ba) (q (ReplayFast.packedGroup 6 0xb3a061c02b02c227fc30e89ed14021b244c99021005609f44f1816113fe18744f68a0113ea1a5421a86970392196c20c89130a8e05341798ce103022e743c1897d0186272424289b9154a166c03586888b3722c447881c9018a3914726801d12ca1f9482c81e3065e099c1db4485829a1b241798edd0a8e33840c088b1113623c403c885f09e62a946508bad00d60cbc2ce82b116aa0be44b240c3829a1b241798edd0a8e226c47884350aca141427580c313721534281806b018a3284698801d068a3582061c2f30a8e1b2403c885f175a1fac3f78ed710ae1fa42d9801d01851066015827d13c618744f68a0102c227fc34a86970cb60c1c2428d3d19c206045ce8a17083226e2242c9f5104e2e740c08f2f137214e420ccca1065e0c7e53982b084fb058401589ff0c3a27b450086c90d2e1a5418f827d1296410424289c90612058c2ae802101c6145c20c431f8c3a00ac4f68a0102c227fc36486950d2e09f44a5878312fa41047b9831f090b244c5c684198af626e218fc94b0aa20c240b1802100ee038c07089651f8e01ac04882b905463cfc109836915790b3e5938c9a84fb18740b0802b14021a5c3c1857b04fa25f2015c61d00562d2a163c041199620b47d4402b8c3a058434b82c7063e00ac631877d13e627842cd89c70df6315c296850b0b6e1e82015c161063e0b1c30e86950d2e12140158c63059e1e143be89f3122225244fc86fb18ae0bb43d081a31f1a0da43078a9504260a641978a7102fd0b3e7c0877d1222252417682cf081610645c68c68890b18740b086970d2a0c7c631865b0efa27cc37d80210aaa2e74167840b1ee23e3423084bd090a1cf435c81b0805700ac6318f810df61e847b88f8d06d223121bdc29306f500ae2d68d631f020c0c14d8505086a072432d86fb0efa226445788ed13c224442cf85a11a160b3c62b81a30b76258c3c4802b12f626dc72c8dec8b770a3c3bc8c01059100ae0d58d2d0ff600ac54f902f07d6107a2d6c02105260dec7c085550b1e13ac6b18b9d059e237c5bd437b9e5e3cec73f431f8c3a2d2c7c082c702c2187434a86970efa0dec4fe86fb059e315c3d0840b03463dc47c683690b5a0c7c2db8b730af626da2dbc3690346024415a8e4712c516b627585b50aa214543b0876504262a54385901f00610dee2bd837a877706cc791437b82c231a43be89fd058e187434a8697059e315c20584a106f625241dd831f0b5a2de448845ad8612058c2ae802101c6145e0358dd68777163c47688af0bbe1594282855121023e740488963183606ac2d6437b86061e24604897a86f3084c0bf42c782c2187434a8697077616ec5a58f810cb61df44fe8899115e23b44c889e10df60b1c4a482e91a160b3c7c5840b1ee2392c20c90790f420da41bd83790a2e0c7c296870903c635643f54517852a1de430782131fdd10662c7859b08321e742a68bb10a390b1e3be89fd0df626445ce82cf18ae3e2c50b840b03460a447b885170b1e41e43d082f906d216dc64a82c68a2f0a442748ded007639641ab820b1b2a0be41958133015e41e42cd854d0a2d16ee30e8b4b0c3a058434b86950776179c7c0865b18d21df47c589fd059e278437d8d0b1322252417488ed115e22647b88d111c961fac2dd859b063e1e843848e5506f2078a2ddc4350a0a16ec83c860f18d916ee37d8d0b0a72167c2dd45e79f022d2c32d8c690efa27f44c889e10df60b3c62b8f8b0346179c019859b012241e43d082f90e29179e14881a313fa1bec685853911da22bc44c84350a0a16dc3d08b190b7716842dd45c78c1e05fa2ddc4f309e20fac20f88451092210c3f182670e7e1e7c36680730fd516de1b4837712c60be42f343bb8af6058430e86970cb60eec2c785b50b6e16ec7c085c7169631a418f8ab31aee1c24631877d0df635e44c888bd1292011472a82e9047a392c6888a428b8f2d2c634831f20f22dcc17c809118c63e3462b804503460e6416343bb9f0218745a583bb18d2196c30e81610d2a3c0410b85c7063e149c7f3800d07e60fac6eb8d7718c61df437d8d791292296451d45c78aa2318c3be82cf1322252420582e91f3a420483c896301221e7415c43bb87763e322bbc8fb0f0624421ddc61d02c21a5c13ec2910afe15f47808d451c19058645c816114020eec349857704fa326c4fa89a713c6163c7b58a010b8e172c02283891eee1c5c3cc427d82c2280464d81610c3a27b445c858f07761a4c4d3857713c628044fa85f50f9e3dac3bf89fb0b8e172c022827d0e2e08441b8875b1a861aca2fac9e30a8626e41f88f848aef0eec0b088b90d26269c4fa85b5139214c476043bb82c2280464d861d0d3210d40b0892f140222e42c789ed113623c432d85770bea278c63584ef0776252c7be818705d6362435c86d30daa186475289c91a7a39ac644cec919110eee1488351077531ae45c858f0c3a05844fa89b91e921dfc2f289fb18d6252c175909c98d70a441a8843d211a0a441a8843d05360eb42c78ec715fe25941b4838905c206a402282bd0b8e046c6a089c88beb15dc0b0861d0d32280445c85b70b761f2426f804504fe327c49789ed13ea17d4635894a993f09fc35c8ca70e2e3e9a2fac5b70b7601141c489ed0cb60a441a890670bea0bdc2058c9e8aef187434c843502c224bc50088b90b1e) (ReplayFast.packedGroup 6 0x258c4968b930d42362260fc9f9128a2b1e4c683411da923463b98e2288db00ac3e1810d08da116456388d098331dfc4db89a507e23fa2563cac71631237646e8ac713f225144728c09915622544c688611365237644888dd114e27ac4d7898910c22502563c77f136e2d244d2446d8d321d3c06b87530e8e00ac3e188cb021a37b42c08217158e2834236819b1a8a39640b2905905a60c1c602c06b18032bb43bf8447932227844b189c7088e2442576c371138511b63e18a0d0cb611b43b98a0915da2c645afc77f113223b44f989a512c6271c597c4150c7a28b438286a117d618541f28a7695db27bc4e189a112be2bb420a863d056a2faa236c7c3141a1d1c32d8e231c4e28241b4839f07422bb42368b198efe27aa236c77f113222bc47689f3132227844d2804512c625244e384151c02126457a8e7703562fbc0f183e507be11b43f54aed93de270c5528a36958f16046f685830d3200ac53687711932388c1b4839f158e3cbc0cd816509fa338a563c0450932085c34c865b141228dc3bf802b0ee213a44c8896312920ae473b8091034614642a7818f20a128de4f389ef13f2251447288ab112a26344ee89a112be3c745a88e7703562a5a480c9011f7928864f28aa7137d24063c6897512da2a9c4b448ef81ee2d7a468c9e713663a6c4d0475189d61d42465c10d1f3522e61d187b8905b14845018ab709d617243b888ef0a311e763b98e268eb713a43a8c5c90ee22ec42b88e270e4215ae022833b8b9204dc099833b0af1110e4c689dd175a24321b8c98d13ba2434223895e86771dc42288b2e821b00ac389856b0e9e1d441e5810d00562b2419d85cd0222045c221433b959237a43de8395204d04362b586df1e0200ac2b5874f06760f2c079879d0e2604341b88c2f0eb51e766f9876518751d6e6f487b70af21d9458f8f7a86e30dc42b546dd873e1e6222dc77311950cee01587130ad61d3c5d886df07961ae4086865b0b063c0455e833b0ae21edc2c785cf08b610d434989171632232c022445b94422b1c424433b8e6a196c3b9845b086a1a4c19d445b9442212422d8ffd0f2a1b7474d829f12711b767fe86170f061e4c4998e5b129915ae36e802b0e2615ac349879d0f8a0a1c3ad882d117223442e684e0905b00e441648d18e261edc3de8761183e23dc69b48b98e261f1456485b915da3adc3de479d80561c4c4688bb1117215ac349810d1202116455e88490f3a163c600479d8e262ec4349855f0f6e1ef43b087731f561e7408a8a36920300ac38988d10b721edc3de8c1f1a322f9222dc45b1bae33b2468c8b90ad61a4c01587c308b2212446889010b1e172455e8c01958e2c3e55389f2958f40d46068ffa92031c4c71387610ee21abc55e84710ae616340888901012204f46de490192022fac4f9490197d63fea468c02b0f4e1c4c46848c59e0e258a45cc02b0e2623143cc456b805615ac38988b88ad704342b5865b0d3210d40158713067623463078c188677245c3b9877114262c6419d8ffd0c261e4c3c182a1126515ae08689010ad521161d08c608ad700ac3898f01163e21142b585711f6a1ee22b5cff5005621142b58e27118b0e846de456b8f5a15ac6c387691939211638987610eca23dc3578fb50912361a086c10d06e2043436ec8d100561604462803c88873adc1eb410d8056110c3a7875107961b74422835d161e0c0c563810d0f9d2d5e3b282aa961f2c3c1ae811107b60f5c5ab82d306d24002587c38d1b2921160158443161e0f2c3a78713108a2d2c3db85710b9e15ac75f86b69697045c3b28de683d30c1c07181e905612c3e32d802b08861d3c1e586b90d3210d45878b4a978f179481a4b4b8e26045408b860f169605bc35b856b0f6e1dcc64982d316312ec62e48bf296971c4c08a811705620b4c58c877311961ee42b88f289633284c7fd8ffd156638443c18d77118225ac48c894d0f370fac3cd4b0f8dba1b7c1e5829106b203cc5e38b0f02de3a4c157808306212b261cb85cf0f792af677b89c6920300ac462c7131a31110e0158713088622e63e2860f0d5e15ac3de83971b7916a61c687bd0ada28aa221c5a90056110c34c879d022e0a4c6f3484999fa2692422c1170ed2379a3e7c1910561110e2d4802b0e261a4c3e78443022a045c30788f70d621abc0b7856b05620c443b98f2b1c4d20b62388c04888715a4221802a8f9f1a4c2d487cf0055208e532894c8f9f1c4c3ce8115022e324c17d860f0d6205bc81e82ae8f3b15a4221c60f08851e4666f8ac904e21c5e5528d3e8b5300ac2d487131a323c02074c617031238442fa83f307d629040178823105621143c8871504de1cfc3a186fd199603a4701809f013a107c77347158dfe18ec11f873e8e170ce43f547099c9e1f4a36ac6ff0e6e357451146b38ffa078c57a81ac8d1301d43d9461d823605422fac6170f6618522f3c5470a8226b22ddc933153a23ea2dbc9010a72241a2d6c93305da23ea2d0c235046207ca13ec293055105861408d0081871574183808302be1f5a015c02b0cb618740b089ed13fe28044fa8697018609f4413859f8f0606044be84191ee5166e286841b144e0aea242c84d1bd910663078213053205fc0d181b50c7625947e386f3056e0da463342cf8d9214e467084f3053e1e5213ec9ff13da28041818ce10302))) (q (ReplayFast.packedGroup 6 0x98c32d87c5105a1d44086827106e20d3434c8435092a163c2e685cf0b561dfc44c88af13e624b402287210a120c6420d896305c2128a24ac7c50cb61dfc4f9846d125909c632d87c50e6a27bc47288951366270c4fc89dd20c21d6c42f84f307e21a4c552892904e2110c2c785e51d8a178a221c2730f7a110c4af43198ee63872131c57b028e00ac465838d0632098c3e2865b0efe27cc496846d0b9a173c0228c3b0eca189a236c2730f7a258c221c6f317250c66131802b028e1f143a8865b0d26283402988cb071a1dfc44c89f3134a271c51684150de61c1431e87b90f7a1dcc2c7896318a2103453b42638af6043401581470f8a27e43a889c313ce13bc39a87970cb6277429682630d3210d47cd838d06320d446018a2b18b20f5c3a485a8863327bc4948271112a23944a28f8705d6061c6c48ec91a3e1b4c520802f10ca21041fa83dd154a1c3431c42638056051c3e2810d0cb61d444e189dd0a5a27bc34989a1145a1bcc7cd838d0f7a163c7c4414786322c6418c802b1196098c2dc879d08da051c3a8865b08861a6421a84948d8b26dc29389c6892b1dfc44c88af11da27cc4c889b7125a258c3cd8fe888870c64015846d028e1d441a6c6931831014e470805311910c6601588cb04c616e43ce846d028e1d44086865b13ce27bc47288ab112a26344d989c312be0b7418c89a10d2624a40d484570c7a0fac25143198a4e2d22131c02b119611b40a387510cb620b4131869306320d342e784471632163c3bf903906e2226445789f31322278449688bd12c6142c6ac8e9f05de2a940518a42869b0c641318693028e11b41a6829b11962c64015879d0cb620b43a883130efe0dc444c88af11da27cc4c889b713c224b445e896305e23a7c1778b93154a1bcc3de83691b9e423a1b8c77f138d0c661318693086a051c32d802b08da20b43a8810d0e6a0c642c787908633098c3498435028e196c015846d0ea2232c086879d199d098e47581478af600ac23688cb069a0a443a881470886173c1b886930632098c223c39d0ee632da221c147005611b4465834d05221d441b886930f3a0c64131c26316310c66439907b010e0c6424a8ded046e0592131cb9d142e0c4447a8ca70efe098a1b8c699141a37b42c0877f03360d5c72c816520b20b4c183826380d6111a0a3c02b08da0d343a888cb021a1cd44f389ef11ca22ac44a898d13ba270c4fc852d173a0dc421a8693142e24a42218ed3121a16742cc814d04e234c42f584cf10a2214c0f18a4104c6051a1b8c9c30d3237b42c0819b06ae39640b2905905a60c1c0358370869b00ac23687511196043439a865b0d8a2d7c2c785b9105a16ac51084350d262ea41a689e5124a26244ec89bf12823a7c2858aa51ab2229c4488fed0bca178c08d847f1b190d3639a85b9105a163c5d485cf0b9a16ac6048aef0fea22a44a189b11316276c0228805168208f41a685088feb245c57785ab1aee1fd45a0850b1bae3f9c552800707d629442f285e301fe046c2678a3910a624544028a408feb26044d689391f8224742f285e3100a1fd40a5847f211530264e089a9137a222c4518983123e2d046ac8e9f05de425484d4ba98b562ea25afc6c5005611b43a888cb021a1cd432d8a210d2628dc635879d873a1e7251bc94511ca22ac44a898d1366270c4fc852710c1288636288eb805611b43a8810d0eb6306458c475b93ce26cc4d083f108ad1b1601588eb0b7200ac47585cf0b9a163c32d86c50d2610d4236875b09de232c086804519121dcc61d48eb8cb61b14349802b11960434636871f1f6a389c3b98c1e8d8b15ec015846d0eb6043450686c50b1e327a38bc773052a35ca362c65b005611b43ad8a0d11960434362877f13e627ac4d289c7145a1bcc4688b5e8d8b279c4f789f9128a26344ee89a1138628b417486f31c7a1ef446883691f12166451b446d91960c4c08687350056196c3e1846d0b1e1724362829b0e2e280c2d588eb086a1a4c3c8877f113222bc4f989eb132227844e388bd125a356428582f11d3e2a941778a4120c6423a177c6c705dd1e464f389ef13f226344ee89b31252270c42f879091d7280c7de8c1911bb28844ce4717852200ac3d287ad0b9e173427488eb0ed9189e2b686268d8b00ac23685c90b1e1f0c08687350cb61b1450185ab11ba10d45d4877f113227cc4f5899113c225244e388bd100a1c5a5d4c9f918122512362c02b08da17242c787c3021a196c2778ce3086a1a4c3628ba8991331ac5d446c5886a13bc58c85c90b1e1dfc44c88ed132227844a489c7125a32fc402852d1b123dfc3628e6b07ea21046ac802e9753245c4f389ef13f22514472889513ba24a44e18f8704e22ea40c3852d1cd61b4c6444ce3941a327e7c48c958efe3d8a602ca770c7911b601587471196043432d88d108da10d43498c95180a327c667802b0d2610d43a388d10cb61dfc44c88af11da27cc4c889c712c624b416e81a90c7a106c2514ccf93ce27bc47288ab112a26344d9892912be115c3cdc2dd0f35327e46884eb14da1dc464c839f008a109467f4c0585221a4c3a388d10e9e035c3e184e9142e0c4447a8c9f20f63014653c2ad032a37b264fc8d114da1dc40578450992b00ac08688cb0e8e11b4349865b18d9324e3bf81f098db234460fcc1f18d72c643bf89f31292) (q (ReplayFast.packedGroup 6 0x9bc2618c5a90df1bcc086865b10cb3ff47b48ffb0f061e4c6bb8ab31c2218e44bc88c112ce25b44a6841d07ba1cfc1d78c148feb00ac08680290ec21dcc3b883c700de1a543de85a106d23ff47b487830f262e744b3896d129a394c16e8a671266285c47d44d394ce15da1e3c5811f361ca40b0c47310e100a6015806f0f761edc073825d0de60da432d81e7008a0e5c1d2816100523fec31d87830c7223044b6894d083a0c5620d8a7683cf1ca47cd40e784ba13ac19d8a8519ce0112037c1e713e627ac015806f0f8e264407389b712f623b44578899021a134c34b86950cb60c544e386c5154a0f1c3b989630fea30721e3c9f30f8e26444bd88ed115e22641e386f30f5618e431d841b034630744b18f9b0e560114790829712220b2417c8fd4878f23b445788990f820da41e38963182a1fd61f58fe6862b27cc32d84eb0ee2154455b85190816024431c86f30f820da419d8045074630444b141e79ff63e6c015806f0f8e039c08686950d2e0c543d587a303cd0d8e02280a7051e3b3a0f3c6f30bbe10d432d83630f3a1bcc32d863b03460a5c16481e70c1e05fc1048f0086c7196c2a88b03156d0c56015806f0f8e177c073810d0d2a10d432d83150ee61dc43ce422b94a608ac1b1479d8f0635dc4b9888312f223044b5896711e625b44a6871510be38442938aa507d630541ba87e310aa13343a183af1ed10c56015806f0f8e039c269810d0cb61f0418a87c106d21e0c6bb8973110623044b5896711e625b47088527154a0fac60a894d078f1efc78f431586d2043434a802b09d60cec2288091008a0e8c0b0c78312ce30444a6406f9f3604343e880e709a61a5434b802b0cb60584379872b0f561e8c3ce89fd13e627ac022863b00de18e2074cbdd0d9a185c10d873e80df068c20589e1136e14e44bd80e9138e3fa420e841b1bae01ac0d1811911da22bc44c81e112c6289c18a806f1292244418181910f9e00841e340e993c226dc29c88ed115e226434f83ad086a07243cb856509d6339428f81e108e202a44b1858d122203f408a811705c61f3c4a480e900f637023cec10d01ce05843e883ad0cb63fec3c1897112d614e47b48dcd0f391f3e18187ce8f3b1bcc4b9888312f223044b8896b104e342c167879b844235f20b0c10d0fa2039c2698697005605844f989eb12f616840a387c10ee61d6c4b1479186063fe218ac3eb06291d6e32d89b7138e278429c8aa50ec223b445788990ad2077c7f4803d07d62d2c4a483159abe0b64150831517dd058608687d101ce134c015865b02c21dc45018749875a1e0c4b9888312f223044b8896b19c20b3c42f84f31ed208841e1c1031af90b1e32d8f69065e077c2c68de7206a3f0c3c1897312d60b3c49941df88e2298a0b0c1610055039e0738f9a82c31d243e040e78af6134c08686950d2e00ac3e881610b4227cc4f5865b07862e744bd89fd075a13bc21a81c91bda160410b84e303be1bcc39587a30c7601140d1811900d207844b14069938e27844f5863908361074685863b11da22bc44c81ab14ee289c16381e301ce205c41d806907ea01c40c58f7e83c30bf414b82c883bf37b414082170b0216844e389e10a5a25ec4f988af1132196c3e087610eca1dcc4b1843303c2046480186b9047208b411b87151636252416c81df07a204fc0ab85eb12220ce466541df83be407a0f0cded05021684022900f040a097c11c81e120b90586015810d0d2e1a5426987d10e9205847fd475185020f420b0c3c30ea21e8c3a8872b008a160427181610a4221cc184802102ae038c2808c2a82c337b4140821702321bcc1d681c90cb63da4197875b02c21ae43c1863b12f223044b6894d03561cfc8298e8282c33da419781611bd91d6e17e83d102562cb23a8c7c10eca1d4432d8ded0b02085c08c83ad03923da43ad86b9046e2c6c3c18d9f1f86220c44f88c112da24cc29683490e2a332c5528c5d0e851d6e7b4832f02c11d4621987510f062e744b947518b02138c6f682811ed20cbc7d8822d008a417412f81e19cbe07845ac47498fa216861ca902a878713a43b8854d08a22adc22a856b19321bcc3958045026215e46f68209031e1a94140823b065e0f0c2d081a31ed23e8a2b5c3950ad5134e2698f9a8e8b00845bd468d8ee22f02269c02b08e61ca408684d3092e183c43845a99ff627ca269c47300561ca45d14447936e271c5bc8948821f1c841ca87bc821b0434347868d004e00ac2d487510b1e17342e785c90b721d6c2af87910e92182426986e50dd61d140798447008a0e7c5308d451d3a043c08988e70616038a3c8c6db16551d4608685a900561d443a4860909a61d147da87bc8ea300ac086868f0b521e743ad87910e6a1c7c3a887490ae21ef43b0876506d20e3426986250dd6404c6498a368ea300ac3a887498e9e1d223c8c6070e261b6c5d3475b8dce1d2630484d28dcf1b9c6f647058c0e23da082c12902091a660d08dec8b530434323802b0b523e6a313c1251a6516a638986db090912561788d051bb6344c68e44858c0e21ba221c473203209c21a6c473090909c61e588f6828f1dc464c410d821a051c131cb1913cd051e131802b028e1f143a8810d04e216e4465838d069a30643498494869b1f143de86f30cb627bc4e18443145a24a434989a084e3051c01588cb071a) (ReplayFast.packedGroup 6 0x17ac2ce814e8beb356c1fb43b78436088c57e85e10e850dbe1b78d148697199472585f50d9634743f586fd06961f4a02bc07d1bad015602a8057076d2bbe2ce8ad7828a179255bc6ff1c3218ea54dc6fd144524561ef85090b3211ba384c77312291a2603a8cd11c961a2401787eb109e1c22383c707152306ac31d4a638dae14aa382c6db0e09240e3b987c105961c8438f890292bb413c4ae4a618d761f5252fc42f16a529763038ad6947306647344a378dfe14ea510c199152117fe2ff8a5d08d10b6e16d8b4c820f0a3c7708e74811b041c046496993063c244e149158f6e1ca43a448f993fa1bec5004447888e244247bc4970de123d61f889a691d727844e38523134a0fc482148e789d6146428a805f11c32f442bc42df81360b7c15d48cb80fa1a2240fc81f031523264a28ad5131922f64e18a67121922a60cf8fce90e3263416e895e90df270437a89c490cb13cc4b5482d80963f42411c77307461f0219dc97512f224644b3826d06751fd626184a10bc51ec64ac895312622a7447c47af8ee217623cec9f71252369c4c6469b85f602c234ac609173d00a60148f9a8c8f012c02487308c431f1c139456f8aa602ba2b5c81302a101be3e38e86805301bc014864708da181c31781971e0111b62bf8db088a3039c780437f8e52297a077c4b719cd01be7cd802901de1a44037802b0cb615ac4f9892d06fe1dcc3d187b108da284a1bfc06f0de615ac4f9802901de1a44496865b06fe00ac394872b008a04644bd88ed1132191c0868451138e18844b182e10352299415d863f06fa40a22b5c02901de1a44037802b0de615ac1bf802901de1a44037802b0e561ca43798647021a1144022856f0c430e943dd87d117421dac62084330ac2008c230848f09c5114630384eb08a21db402281310af205c4352862e86ff00a4077869100de00ac30386f30cb613a41bf89f3125a18843b98b9312c5188649689f30eda0a5c33f896286ff00ac014806f01de1a44379837f0ad71dcc2b7437f89d2181c379876d052e15ba19dc9191b7e2532077c02b0052191c086869b03ce196c037872b0e521bcc19d8ea70c8e043434d865b0de603ba19dc02b09d61dc4022833b085e38ac3d741e79bda067468740ef8f06367c4bc8969099641fc39e406f9f3600a432382c700de00ac086806912c6079c49682e113e606a434d897b11da226432d80ef14ca271c1bf837d057602842f9863c83cf01bc015810d00d2258c01486470cb61a442b581e7058e26944f989c7082a27842a188ed113226dc75680a30142410c58783e30b32289c31e42c78c0e0b1a037c06f1f3511663b48621055101be0158029021a01a403784590d2203bc501879d075a15bc3c18d9f0d2a227c4ba8979118225b469a8c6e8f3b043422c80290d2200ac03487d10f7a0da434ac78312ea2464717882281df13ac0f3842511be03ba22ccf9b0052191c015810d0ad6079c32d806f08b2168401580290c8e04342b581e70cb601bc22c86070d2a15a40ef803d0222042c09e80910f0625d44b48beb12d91a56086802b0ad61a543b180450d3609ec303864703be1634088810b022e41741e885790d522daa3adc3031b411a562d087c088b3116402980690fa2212455e87bd0f6e0da424287650d721e541978a0f19da40d45778fe71ff630346ba83e30f0616645f7894c83cf00ac2758bf303ce1f422b5c60708e61adc357817b0dc213947b78a9b08610f1e4608d7c858f160c6f68db11a1e08a435841e78ee215ac64c406f8052191c2c1806e81cf11cc426406f9f3636c424240698ee63bc43e04029821a00ac3cb865b0aca01bc01485df0af60b1c44c88af11da27cc4db80690de6039c36289c7154a18ec31c81e708361d244b181ab14ee3e6c5b9872b008a0464699406993d626dc4bd88ed115e22642b28bb10f7a1edc36289c706d21d843b98963154a3e6c3c688bd00d216844c882dd183a0adc15c83eb1c9e06ac0518d2a858f00ac086869500de00a434b82c703ce039c2bd84350cb61d241e3875b1f361cac022815b1e020a041eb832f1ed11d6e12e902a878f177c3ce8ffa858f00ac086869500de00a42bd85df086a196c3de87b70ee60b1c7fd8bb10f3a2b2475b42c7805601bc3db8761021a00a47cd80698afa0582014c06f021a1a5c015865b005227f444c88af11da27cc4f5897b13c201a44db82c70de6342c31d863903ce1d244b181ab01ce271c20e841b14ee2dcc2ce80e91445039e3b880e70f750b1e4bd8bb10f7a1edc77889630eb63e6a034c02912f604344fe806f0d2e072434a802b058e1bcc0f3874912c613bc4f989eb13c223b44578899086a196c5ce8d0b0c7618e420583c7138e107420d8c1d14ee06ac034837f17de306c1718949142e2442034c9eb11da22bc03481e30d9a20ec1fa8e108e931dcc3dd825d1e510f1e2a68ab6858f13a401489eb12f601bc086869500562ec43de87b7138e0da4778876112c62e742c082c70b42264416e8a671222156c50b850319f22522163c1611f3500a6037810d0056196c01487730ee20f1c41682c70de61d2443242c7821a0f1c0148f9b0eca1d841638696878f3e6c015810d00521d843b98771078e1fd4395804502321bcc34b886f075a072432d8f691ff61e0c4b9889f12f223044b888f30e2a209c39f873d0442)))))) (q (q (q (q (ReplayFast.packedGroup 6 0x29be50788310efe270c4d0866113cd283e4f989c7134a3a4c51642e7941a37b410b8581151a13bc3e8897f14de0da41cf83a1073a02041488d4505ce1a64507816500d6021c5068f5f0efe2bb2173ca0513d2254416e80531ebe2d8c3bf82b913de22ac4e189a113ee279c0518aa51abd02064bf8a091d2225440098a7f1ebe3d74662883106823c7416a804503560a8c17380ff028a018c24c808094df15b454687bb0ec21d945fe8f5f1eba394c29586b914de27a274fc609032e18aa749c65f0cd62672748c9511cee3d72744c29518960182741c77f210539f64cf89db176e27c273ac1450a5139a604382b08d2b1dcc34a4e598ee60b4272ac28303fa08dc3ac4e4f8efe36be4f789c3134236bc4944e47853201141068e459f6a0c922b6cf9b0ada37b42e68fb520d538f61838d4c9c6b1e0c4f94c078efe279a546ca8d180e1c8c02c4e2787963462691c9e112f6348c4c84c07951a301c2e4857b1a112a365468f9b1bc31dbc49a4dc1836e3cb2546cf9b151a301c38c85c90ede13a469a888114da01142158d7f8a3e378428a4a8d9f36301c2bd8dc11c4e18346f68a8d074235fa718c9631c571dfc4af4a8d8e5a1dbc54686549c4f17243b78c309b833e6c60385c91c1a27a42c0865b0ede13a461886f30e5a011462c83a101ea1f442bc907308d607fc3519082980f15ec60387230c161dbc2748dc10f6e34241c8842d0c9e1d3c35882091bd93426391876f0f6e3ffc3058ded01ce383481587d095ef1c8c305842d02a6010c1298e410e9e1ac2376c60515ee30cc31486ed1a11388e33d899c9c3b27f433889ea980f301c7cd4e1993fa24b45b689908c47271c4c882db12c5035e31180d69c2f2d744d24e0d8ede1cbc58c8e098f6e37e61ca87d09be71f1469f4de793fa27846e9cbb713492b1e5638b049b873b543bf896313d6252465f8e5a970718345c14dc18ede173469bc5cf1a6d34b61a9827707a1301e3b784e9180d2b1e3bf8ac6910334d4468839d052a1cb44408044926b13a45cb491b81ea11da361c76f18621cb43e88c591a590a9648d8a091b660a944c686c31321246e6e08989126a362448d4dc194120a946d9c9eb1f663f2a152cdb3129232fc1524db39d622c126c6c9dd176e26826b9c29102ca0d5c114832a9acf0e8407a80b29ac713a40454d618866337a6afcb5116a935763038bfa84eb081413a825e9a47348c4a44d558f06259a6a1c7831ca624ca6a0c5cd161534fe1ca8eaa9a6f01142168fba9a5b183414c80451f6a1cbc6964d35873e2c624a0c99106ee258a484c4b50972193a417c941137e256c41789088bf317e47804417882e1f4a0b5c65500862a1432840b3816605ac09e4d2d8ca207040ba8d668cab195443c864e95ef12cc257864e8e6712bc22f423185321ccc192832d04622bda695c66916d92e3e024804d03262e3a68fc7650ec2346e1088c669a2b1b6c3038dc29a1f181c1058db10d6934266828629091600f2682c62d046e18a2680c08d055d33e653683a1183e191a5cac8951156239452142d79292258c48882d717291f564f589fd0faa26925e3c577029a2f1a5cbc609172d339e056804499cb21542674cbd89d6145428c84251979338e27585150a32017c65b4cdf88ce119424684e2920f25c44d68987120e3f4c49f4ccf93b2277c4cd8ac513b932f66c9847788ee15e2467c2950732233a16ac2d5057132de6c9857886cf08e41b34ab981562ae2653c57901e6163264fcb6b18751bb601c80370dd93266303829103320de2649c03703422a4a644c62f01ae18aa333c6671c1131b65b58c6b9c523eda632ce910e1931761a086ff00aa394c39c87370da21b3c1d885e3148235d469c4c5b883618e262cc5cf07421eea628c6cf1a111fce3f98a408a6f105429b4c3b808a30ae1d08c1f81ea318260cc4730e522ee2359c65d0c7218ec604841d0d6620ea604c65d145a18e4685841b07e92f563038d5497a30e8c77d4b5f94ee28f21efc3e307bd230e1ca88c294c31c843dc4a3b8dea2982366c6070db63eaa248c49109c51a9e7c980f11b61121678084f314b2085c51d42e58aba137c35342a78fd61fbc3e9881900ea0a8c15382e50319100636d87c30e261d54357848509be1002331ccd10cc6372452046638d9a36ca251c663094500260048bd4801b149c006454980422f4200fc775003d0d8e77d8362820f13ac08340c18a92030255ac69115691dde3bb8b5e918f1dc446341e58e462ec43058e4103ca1dc43db85d3008a095435b8fab0916010c5f6865897df0ae405180a11ea52d5673e8b5497bb33148474bd599be34fa5e9cd791a3500360068d5e97a3156c80d4bc98a8201e22ffc5fd0bfd1c5632e8714878f220c1e34bc18712419a5d4c29918c906e602481b894ab18347d046a98eea3cd2221c6a914a90e462e6844283c30e440f04ba3a0ca16921afc03b06bd1ed614c87b48ce719c467044c78ce6131a5d0c5c919c9011e3b78046973f0e746e94b9d8d0e385a5bdc2e91c012dae39586dc80df171403747bf8ee61efa5b0c76f1bf128a63ba8a2896bf18345b04b5989ce2f025a6c60517912d2e3b88e30910b1dcc4424b49892e1bb2595c60917a92c663b78bd295471dd4551410f8f8a043a587c767197904a60948e88806308e40184b038612227257eca9d0bc6) (ReplayFast.packedGroup 6 0x25b42b888f312e6253420a859916b61c5430b863d0ff6086c40c8b7087df2a343098ffb047d0ce63038d04847f00941888a8d0862283420189f3008a226447688af13c226944e389fd010204642658415208a410c22286f30dfa1bfc1f080690ff6078c4b187e91bda0b1c2f5821713d6131c33787eb0292006a0f7cc19193d079e2018311004a2a34309802903de1dc4473854f03ce1bcc39480450b52020411f8cfd004a1bcc546831100521e0c4b8897909961cf435c83ef11e508fe04081191292226447688af13c226944fe897b1222132c17683390e7a1ae411f89eb07df181c315817117bd08fe26590470cce3d2c6858639047e1fac20981e283cf07bc30981e7080600940a38397008a3f9450d41ef8c2607bc37983ef0102411467e80810f061bcc4aa43ef951a184c2d441ef8c26079c5468311004a01a42d486a119fa1e0c506808100a60eb44b8888312da25e44998415099611041f08ded058e085c7b481ef11e625cc1a481c916b61c541f787d88d4328342d4808100a622644f089a5138e27f48218963082a0f841638bb713d616641f284e58c7a29dc5f54431804a2a342c0843109ca3dba0f3c311004a2a343e881e70e521a843af87710f7604dc2178acc8ebf184c4248a8d0c26079c2d480810de61d7c3c189548ebf2a3430981e70b5202043798e428d43100c012900903cf184c3e88311004a2a3403487bd17e628241b48a0d15a221242d4808103ce40d47e1878312da24cc4b38a2d16f631720f3c1e70b51184e0128ded0c260e341a98a948c27100c3e880250c261ca461d4613804a0c4461887bd0ec20e841a6804488070c440128a8d16d61cac3af8403072a1f043b08ded04ee403c10286e304be28140d188490b52184c3c186a088070094395831116d62a343af8069141a08f43e885a910921edc3de80810ec23eac35c805310b2100c7e18ed70f0625c444f896d12ce253426584150b3a33ac6278d4a90b31d7c546802506222dac3e885a90e561ef41b4884900d222640f3c1e71bcd1d7e012872b176237e40a346a1962225b2335d0350996110420a8ef68c27271c20a8ded04ee0814614825e8b671e0c6a1896683cf28340408053132222bc4f089c72086284c4b1859907c2079c60a83e513d515c64b88bb712f114ce35c85a909f738447f04311804a17342dc8a8d0b92173c2c783111f05100e81a8bb71f850cfe2e785cd06232dac02242e785f60b2a012c57b00490206332866b134500d64f2899d17ce26fa012cf9b006a16046f682911a8a00941c68a7c804b009401a82910b0235143b88ded0ada2a340408439126a100c7978ce309fa0594155819b062100d601287711bda085c2b68a8d006a0b9c47385210a9e32c44f9889911da22bc4f089a513f225244bd891105da0ce419f89fd0f8a1eec2b885a0867f19ac26586f5176e353c3338bbd147a17ac520823f0826047c51142e7806a00943b885811bda15b454684e9071a0b9c0a386f3067e1bcc5cb835e867f27cc4f089a513f227f433584cb1d722e5c4f540359f3600943b88ded0ada2a340408439006a24d419f877f20f90cfe546810d0ee215b427488311d261dfc4d089e7128a26344af8ac71ca614ac14186b90c2613ec0c0833e89f71bcc0a3875906d212f473b863708810cfe31c863b0816068c27d40358ada37b45468025010210e44f989e1134a27e44c889490cd60ba44b18533067e06044f58035033a07c449683af1b7d10e61ce8aec867f26444a482e9134a2a344f9866b115e23b444c8505042e1e5c2b289630a66060401a86190c2e0cfc1f78a410fd621643508639082610e46d281250b6514ce4b18a8d13e626943358949132204343b884e90a660da40f88e7718360a0c0d1809117864142299c963151a27cc3b884e9028e1eec379874d0c7218ec5c9840b034624b427dc51f0a2a414406981f481031dc427487d1186233e43dd839d117e2a146b584b30a3e153c65b40259f3616046f6856d151a00941c6835305ce02041488c0314560c9471d8229162a2c6c7af8e4f12a10206546856d1bda160401282e7071a0d4c04084e1840e01821afca0513d23a0a173c38d021a1f1414287bd0f761c7c3b284e1202e1d7a040c3ad12a202043048197175102065068a0513d23d7c7ae88310f2a35dc528877f0692270c4d089f713ce33bc5f58aa5082a14cc38a85eb014614ea012c5811bda160c01284fb0a0202041488d4506be35cc0b282ab07420e747a7819b02d2009c8374081941a37b4546879701021cd40868a6f073a0b9a537ca8d021a1cd42b6879715da0b9e57386e71d3d020654684ef05ce0da41cf83a1073a0202173ca8d12fe1f440128ded0ada1ef43dd86f30ec229bc06b8f5f1eba394c0cb8a98804b28342c08ded151a0b9c0868a7f073a2ff46a280250dce1a6431840258522357c418877f138626844f3895f082a36bc0128c449abf27cc4e389a512c627ac20a866f188a24b4012c1a305063fac0cd81f7060e00925feca8d021a1cd43cb8ae7165f18246824a7f951a04342b684e915da29fc1488bfc95db0a544688dab0e421c7c7934a7f8e6a1e5c53f87611a0a2b9e5378aed10623a4c0298fc5141235dc3bf89c3128a257c57a8aa515ce3192576c9f3113223b44e389a513f2258c4f58e93165d29fe3e086f3172e)) (q (ReplayFast.packedGroup 6 0x63e13c86930366063c0fa41bf8ee60e8c0df8bcc8827152419fc30b01b90c3e622805283df3b546d9877f197e1a82029c66b13dd004e2bd802503de0ff418785330026014c26386f3067e30ac6f6860f052608240ca817f034611ac7f0433f83de004c187833f00a6104c02244c783de004c187833f00a60094209853309d201146158ded010200a43078293006e08240ca8a5305520abc0bf8f9f09fe07746b0433f80a600941fc841307fa01243958fb105261bc411c82370a020aba009c053067e004c209c4e918321a72009c02503de0ff419f8533140a014c27485ad1856104c26380130a9a2fdc040840b0d31131e2748053004a07bc2d68c2b067e14cc2ad86a30c45004e6f6821702320ff450283e10b5213ec379863b0026131a311c02907fa28141f0855b1ac200847f086191f9a1e0c65f44fb9a321ae427d45ad804a07bc1fc8583007a0ff419f853307c2014c64f86228a673424029433f80a607bc1f0802507fa16b419f85cf0b9a30bc39585331f61188e30780450a66403a2d6c5cf0b9a1dbc391902d185e112c33344e18c4625ea102c0311b2107be102805309d21ebc0128205142e014c1878d090b0237b427481ef00521a7419c84e309c21bcc361845f09fa16b2361ca0508160b1a2d6c33908c6100c0cd860f0526082415681dd02fd13866f685830866183c14981950412117c5298ae8879f1bcc2d6420580a60c3c6848ded03de00a419c84e900a60c3c270808b004a15340f7869d1a1208146f68217140a011408c83cf0de616b400a84130b52131e36190351f863da43c18d79110624cc4b688fb129a25cc26383491cc91b0e4fe889911da27844f5897b138e24444a48963098e342c176870a8b5b281416343cf861e08140f784e900a61a740228d090b02138c0148ded004a01a421984030c1e082468c818f046616b40d183ce8b5b05fc0fa8765061a0e5c3e043cf879e1e0c4b688fb129a16b457c43cf938e24444a483cf12c5138618780531a12160427481ef0d3a138c27046a38ee2234a34ec04b08e6289234cc6f3058f18e42d441ef83de014a102c0531a1216046f6804d0e56138c03482c70409180e70487c0840b014c026804916d6138401482050e560094274808b0a9a3ec421982370466100c80a81b3072a0c340fa44e180520094274855b0a06117c23480c917b210ca235cf4b0b510d5e3799004861f014c617872b0c1e219a146c691158108ee1d18f2480a715ec02941ff8d06181468241ed895e11da029c0531f3507ae32381330f8101761848b0880a7014c02e8de1052237b41ab843109c2391a02ec053004a01741fc8ded0a0223fa02ec0530522009450b86e91bda1604218829106ae059c1038195008a0c9411d8e7302ca0e3414681eb09fa07b402e4167873e4222029c1ff00a613a43b9829514f5014e0ff8de11bda138401281ff07fa13a40b3850300d6014c18786b90c06251c16c86091cdd0c3e0ff80531bda0c3c2748b9703fd059e2b681ff1bc200941fe8ded0b06156c270846b02ce1ae43b087650c5e05bc11a8e4489c3013401283fd09d218246828197040e0a643488f9e88d700942ad856d03fe0ff40298de11bda160c0b3830f8eca10c43ca832f1c8d059e61886470e6222fc30481670f7634143e88691061e34b2029cde11bda00941fe84e913f227f44f986f5088224b433f805288831a445974431874203d46d541ff93d215b40ff83e1086228147ab443189d21dbc69a8c311fe21cb430f41ff8b0237b42b681ff0ee60e743dd87d11d3a13820ffc44103fe28144f48ded042e009421a84e909de10c404583130a42153423588e30d3a20c47298d770efe23944fb895f117a41340938c6e886327a44fc89fd113223b445789e113d6252448889f312c61bd434e85471e961cf459981ab098613247ac83dd07ea20ec421843103c6107c0368e4c83ff27a46f682170ada00943b7888117c230c443986f303fe11ac3bf89f70ce2279a235c795160a394c1a4869d14a21dfc00088e513ee279c4af873f1a1636245da41ff8ada1dbc618872d0de634d44f48581004a13a44fc8cb5008a1a2c1d080f50d8615e4839846b03fe1a8a220c56d0d321d7c012856d0ab61d144f48ded10b2212425b84ad088121664f48ded0ada1cc4424cc310ec22c14729877f13ee279c4c68673071a06045d44745940a27f44f989f90dea27a43a284bd0e791d7e2b68699004a160c2c0855b140a013427189e90dd21d145828e530efe27dc4f3898d0ce6060481b474593d232d44f987451eb11a66274876f18621cb448d86988d43252472d89628d3334d402241438286332a34ac3a305a119be31c89f28cd71dfc4f946678ede1834443461388fe178a2b8c68b03761834328452f8f1a25ea220c45f08c2008434b4431915e1f4a201c6970046118a1f7cd451c8d0c464fe89f314ea27aa11fc6f5147a1cfc10d8b7080b30e5439587bc804b15ec01240538d2a258a012c053004a1c4c02c41e78db63542029c02509d2079c3d780528103051c5f983970fa1014e546861300a602042d4405383ce00941888613151a00a42018431047e0114220811907de014c67e44c781360b8c6c7852e80a728340298607098e0f8434c862c898f19ac7e14441804a13a4209c773182d014e50680531f861e0c14d8971113e) (q (ReplayFast.packedGroup 6 0x280c2c78a050b5603dc4e0888b135226f44e189c510de260c4df8f61147635645de8eb91a161aec1f584c30e7e107c1358f1481ef004c2c78105140a172450185ab02d20a6c11e85cd01ee080456e850916e6102c048823b13de0a0c4af8773051e0e8c1658efb05f61a5c2b0802319bd0a0e0519028847707340828a0500261724501858f02d20a6c1008b730122142456e85ab04762794552841b147a29dc0d1895b04f31dcc14786948477041450280130b92280c2c78169053608045b980910a12102c56e823d01ee16ac59983e107d60a0c13c8773051e0e8c165823b05f61a5c2b0802308c909e63c6897504f22532141c105140a17240098a030b9e17341cf877f012227cc0f68279954a2d7a100c9ad136626044da89b1135e1aec5b48b330dea30245b6873f108209ac40f40f78b5600944bf88dd1cfa3ef455980f70a122dcc6ac8b41154a3de420d86bb0dea28f45b6873f14ee09ac51a41058e5e1dbc00985c91406163c0828201138504160b481050b92412c103c0130b92280c2c7876f0e5e0802102c4cb08222d6c73a85e8820b0e7c148810482d305a4101c9f7039b1dfc4fe41c195ea40a20b4c5c9038205a482589c282d305a40e081cd0cca08144f741cd838205a400985c9039a41242c78a0315ba14246ba85ab0406163c5b9823d040e26344f7897705d20cc420e841b1fa60dbc1518c1d00ea202a103c58f16e602441028a3d083a106c3c68a77037e2532102c78d12e907360e6896a838305a40e081ef8cca014a0e0c39f002617240b4858f0b56070449c887f11c6250c49d8c5b0c7218ec20e8b73034629dc048818f12610706009858f0b92280c0b4823d038226cc4e1898d13de015c17489dd115622544fc85e315de31742118cca838317241b881690026172450181c10b1e2dcc048850915ba16ac1cf85cf0b9a1dfc3358a3d083a106c53b81ed8fa21c5c4b141c18026163c2d5839f0b9222244d489b10dea28f45de841d18b6068c285809114ee063c4a941bb8d120a8a0c7c773184905a60f6872f0ede05a400985c9031e07045a6418fa0aa163c50185ab0e5e07bc0c781bb04072e044a241bb847a06ec44a88ab138626344f389771192015c28482e90662062466887eb1482376c1518a2300ea105a0ddc23d04061a2c0dd8653081614248254203922e080c44888a7137e25cc4c489251cf2376c679849519961be46d3420396d21e3455542018a12102c0ed418f937a063c34581bb0a12102c32941ef8e5e1dbc4d98939135e19d42b8891c83db0e7c14c8105820a2e0a0c7c9dd13b224fc33a892282d3004c2e48a030b1e05a4480816b8b9a17243b78d3682d317242c7801302d21cbc0b541698b92163c00981690ede05ae7af877f1f7905a61cf87d10f7104163b58575150503de4d489b5132a36ec4d8408b93b626b44cd85251379009666789ac802715ec6f68013004a1c4c2c18e2680b70124026876f1ffe182c0b540258026009427481b30ada016c04587c501ee0ff41fc818f1db208042bc8ded050a04147f283d681ef004c04587c500b6009450b8ded050a3e6c1ad8291071a10c472f83d68117016c6f685810116140447f8f9a8117022c012805b142e16046f685830ada004c0d984e902d21dcc07b87190e3e23bc1d287bb0e9607b40f7843283db080c22f40f78ee616042c18013004a13a43e083a511de160c27484d7142e37b451280f703da09e4101c19508c613f47e7802282d3022c012805b142e05a2045c02500b6285c2c08ded0ada004c0d98291087210c410183ef0e3e0a446a283ef09ae022c0b28205045e1d62045c87300d613f423480231fd60b4c600405b8ada022c02d818f1f3508063e28ff11866135c27b8755050a1bba0c7c0130f8a043c274838d0f7a40c40c741fd8042398a02dcf9b011615b400984e900b63fc4390818f8e3e187a02dc02501160fe41fe83e1002615b40d988d10b061404152836703fa080c0c78369073e0a0c012876f0c1a016a0c7c8d1061a00941fc82a51bda0ff400981b320d61f042b987650ede063c02284d70976081c2268e55061d063e186818f04020c3a1b3c8d1004a13a41a9839f008a1a3405b435391a2051c05b4283941220bc7e488310cbe330c64688bc83df153441c41698ada080c0f7416783da15e2045cf9b0ada004c0b3808b0f8a0e343de87bb0e3e1d946f683530862391a0b3c013004a06cc3738631032e37b2045c1670ada004c0b485831bda10e4101808b0e3e359c022408b804a004c2b68ded087205a42c08167054a0c346f68583036613a402284d706ce0a0c04543678046118c2138299040e0c3e6e1832f158e0c941b481f08507135c1418e550eb2114c1b3822d097615cc52b41698ada009400981b309d2156c2c0816901ea0e8415285791d1e1eec0f6874b08bd05a62b68013004a06cc0b38ded0872160c2748168854b03d41d08e8f0f8105a62ad8169008a135c2348021054a1a34185806b016e037213cc4d70e65059e0b38f9a840700943b8854d197907f60b4855b082507be2bb8cb109c1059e0098ded04f2160c2b6810f0e4200940d984e91a6a0e7c46882030f82097c3b08765034634140b3832f006205dc3ac81ef061a358c22e81fd1b8507be2ad850300d607bc01084651b66102c187446b804207da0d9c6870219) (ReplayFast.packedGroup 6 0x98a10fcb6b0116043c39a823d0026014c6bb8aa5044a23944ee906113f2279c4c683f107e62bbc6da87e3172a21540a5821e844b022c087822505df1dfc4c8422596d6014c3bf8aa51aee2b741cf808b0e4201241a988230e6a2dac11e88ed13c2258c4f584c50fc6288c0f18855039625240e6c9eb168223b456e84f109e60fc40358ef9099e17ac09f814b029a1fac48882ef125a0c1c67841cb9682201402b8a40831f2b746e687eb044a352205dc77f13ed015624a8b6b00aa014c332820280ab004c045849516d60e7c26380550c221414501823d00a6072c528818f13ee26345b589f9002623946ba861101160e7c11e8aa5039a1bcc62d8a2d07de02ea0e6cb6b047a208c4af84c5145e0cbc74e83510f2a11e44a286d100ae2e520c7c053039a2a9437a8acb177a316c0c741cb802612545b584c70a0a280c0298d7515ba022c1cf80550c2208f41d687d10f761ef43b986f318b629440e588e513ee257c5528a2d0c7618e41f783168397014c62d8a2d154a18e40e6818f9aea35e41f7818f0a1501561898505140608f44f48a0515ba014c5288055075a072c472906113f227dc4f383f30f2a185c1678dcd0f35072e0e68add0dea28f43bf81cb13d50156282839f00921f443dd87bd0eca1dcc3798257016e0c94197805503db3f144c840558a0a280c1cf823d0092013427081ed0c7218ec5528d7515ba0b742628b9300aa01045118317103a1dfc4fe83b713d513864fc89f71942279a263cb6b061d13162ce8de4892b14140458e0d1a6a3e6c58c825900920134305805b167a2bda226c59d0a0e028431e844d144d072e6bc8b690d762d0439f81cb043609bc3ec882b00ae200c0c5445d87c23f9a226c3eb12290dbe6ba8add13b623644b8836f0a123ab4552862688270a3c164869b05a10fbe2ce87e3108217d47f343b796d2198c1db818a8667316c60e4201936226cc4da86f514220eb44d688a1119a26bc10086bb0cea1acc7084317883610746f5421986660ec410c8316805b00b469342078c0a3aca045c5cf0b9a022c02241698a462dcc28480a1083a106c0518a270cca0a0c37f863a8117022c5b585c9157a163c20983ef01162dac2e48abd0826022c5b585c90026081c0b48a030b1e10e41d6823d06e21e0c44f8975129a13cc2848b7316de179420e80a31e610dc647689f31132258c1b88508840f022c2e48b6b040e2af20b4c5c901162dac55e80130b1e17240458b6b140605a40b5830d07de104a21ccd9f13c1108681a89e08827004c0458b6b20ad0c3682b8abd082e1cd411e830d0b52041400a841d08362b742d58412861b25c444f88c112ea041420e8415188e2bbc2f187e30c2633920b5ca03047a1f4422d85a9061a041400a8abd083a106c0b5841792ce1e0c4c8416b95ba16ac0b58413983a10463c1896282d72b744b8897912f635646238aef0bc6184c665816b0da21e52186c9a9061a25aa1f7cb73012206fa1b8c28316e50dbe00a89db12b2107420d8c1c86cf0dac16e8ddb1c0e347437e863886cb15840118cd6861b2604466888912a63f8c16e830d057105a600985c9140605a4045836508162dac2e4858f02090d96305876f0e56173c2e685c91a0e32cc57b43158026415a0b4c08b002617245018b6b0b1e1f44720825902d2054a152c2dd056d022e2e48c750b920a940098a030116163c18a87210f8a09fc086875d097a0d942f189dc86cb1dfc2f189e0862b172415280131406022c1ca823d0b1e0c3c10180bb875a0c5445589dd13de13cc5b985090bca02ec20e811b1e610c5618a86650cd50c565b985090b563e6c0c7c09115ba1dfc4f98a3d04f2068c0c7427993e609e44b1430f80263212152c5c9040e31d211dcd8d13ed05ae6ac8aef03c60d0c3f5408b81163e6a07bc7731171022e2e48c750026163c04587350b92280c64280f7086a08f42848b731aea16ac5288c470bc61794309849b099e046c51840f7802603dc2c785c9140632547de4169881604162848abc81ef1dbc045816b03661c72045c5c918ea03dc2e4810502d2004c501823d0b1e022c11d89f10cda24ac15289f1112e23a44b0850b061b0a0c284423b8cb6199433e892704760a963b98bd084772574102c3071471022e0b480f70c221724082829b0026280c11e85cf0b9a163c04589b3115623944ee898d13de142c2848c0d1ab2024420e841b040a257c1d1903b0c124072045c0f70c22172408281690536004c501823d0b1e022c4da88e9115a277c4c789f1154a142c2848c0d1ab2024420d820512c21dcc14783a305960bec5bf890e840b2dbc05180a114461ffc326807f09ea184c1fb408b8b9204140b480131406163c045850b01221dcc14783a305960b4417d81a3147a28fc4c58bad1215022e2e481050476004c501858f0a1602442d58add01ee05a411e85cf0b9a022c102878d129a0e7c0f6c77f03d90816284850b15ba09e421a829b13b6262c4ae8d59040a130c37c8da70e82249c130819f0d220c1c44e42058a1602840518b6f1aea142451187fb0ffe2a7c03f84211cd613d2045ca031aea1424285897f01162544051820504f32a9418a8a3c840b35644cf83650822081436084c48477172408281690026163c4d886f50c72107420d88cd1112280c51e81a30a16024453b827912a503de2e481050026)))) (q (q (ReplayFast.packedGroup 6 0xcb4193816f022e2a4a004c1ed1c62014c2b280110166002432f8c0680130b7456e8aa514a2311c279877f11ca279c4308cd11b6a0fc400480730397373c11d407385ba36d466888e509e613141b98d39172a202403984c681670b740088add00a60c4c101808b11da27844fc89eb00a2131432f8b410e0e288c0f181cb031e2524059871f039a0da46e783b117ba086c3638616839b012c42889eb0cbe27e41a981cc81670a444f5865f005a022c02280f507420c9c196847706b205bc0ba876301661f043dd86f30e9a2e4c507846b12590bbe1128c3c84033e6c63a801314060fb4187876f01161c643e083a106d207bc016821f15ba080447289f9131a257c4388dd710c2373c4a2823b13ce1a04651844e847733446da87e1100e0ae453380a100fd08061778013061e1dbc04587190f820e841b4802d04021a04651823b0efe103a227c60500262882207c1a30c0a258c73b8a21129108063b7808b0e321f041d0877f13d613c41f889a50c1a2e720f7c40f03de3e6c63a80131406103c39a87d104023214029821f15ba113c47289dd13f226344af887120c2014457783e108a60da46e78b65092a1bfc5ca83e71829125662d8c1488a727e4009808b0f761d842b48b490c5e06040cc852b1289113e11f8a508403280c39a89e914a20804029821f154a08fc4fc898d09c2279c57783450686217c38a8b94847f1dfc11f8962840308044d9440f8e6a3e6c1f6c7d101161dbc585802d18b201121afcb7301222f3219dc3070551070602884c515ba015c1b381c1056a381c68e41c195ba070431e4051883a014219cc1ab06e60ada11fc6f51af22a9462d8a3d15962b7426281ab14ee288c5b9880307de1aec5b48663047d0cde29483b0861b35e456e873f0e7a374429442018e6a28144d8898112a6080437a8a9085cf0a3c05382e680230054008850d114509460f187d30142394210fc01500223ab445141f78d763ae4402873f0482332a02dc3ed148501563968044805b004c02a830d066e087c128872b005a022c55e81470d9a2fcc02d81f70b510cde4b5853912e10c3610f82510e5600b402a8abd028e1b340458055043e1cac128802d157a051c5f9805b0b520c340fbc7830e56051c5f9805b0052093c12c83690ee213ac0878823009a258c4f589911426197c16e82b901222d4c28c842f08a6113c0fb8acf1dd10c36045872b1046043c0a38369062a2fcc02d85a90e6a220c44f88c112f6259c4a6897305ba197c42f8db510c20c3435c8b6316ee185a186c0491b79016e305805b0e9e3eaa128c08b043e1cac02a802d0c061dc455e423b8c0a2f2a10fc0551f3505ae4b8895906d6261a082c6711c4501560168b6b073e0154390814718e901561cf8b6b005a0124026808b18ea1dc40a387bb10f2095c3e88e8916d6080c528808b073e004c0168b6b00aa31d43b887bb0fa2051c128804d009221e437984eb1a6a199408285391af205ac304821f13f241a44af8b050cca022c16c8a59112a1dc427586390c76102c5a98cff012208ec4d082b90942049c207421f8cca1dc4275877f177a3e5c2058c5f16a6145405780d10612033c0f983d103020cbc350416b8cca27a431c840b19fe0d7c3ea410592a602d433f891c80ab022c69a8b6b00a500b628284950026280c045856500aa00a410f905702d61c8408788230b5200b46cf8783188e0f843bf8bd512ed00b6282823d11da226445789e112f6258c4c882dd06d60ae42628dcf014217cc082859903c61fc4016880f0fd6019e033821882d7004c04585051406125402a9057043e00a42d4830d0e56208c30187650fda05ac7e18607047a19946ba8d9f188e13cc3c183e100d62a94460894d0c5a0ce431484c5007a1ae40208795106e0cbc19b82d305b22d5c49943378f2a0cbc4a6823d0f2e09d44b38383072a299c81188fb1232057413d8c1284eb06041d68d43033e0cea0b5c6070e5618442828a03047a27f447688af13c225ec4b18665098a05ac4c88371072a166419b833304ea316c51683ee86670b8416c82e3125a252471e891084eb16644b188af113223b4303823d06ce141c04d863d168e24440d1892d04ea38f401e89490d4203f419943679d5a18dc15d4337830211743164333866e34720b5c505140627f44bd89630cca2784457889911da181c11e83ad05b60b741b5816b1426244415c8dcf1c7a141c1b38948861b01547cd421f892a022c02a85050026280c11e87970aca087c25187350e42043c4118f9b0d3e0c342d4833309f713ec32f8ffc89f7367c7fe8d55188e0fcc1f884f31aea16742cc8add0f0636d4460894d21361f8c16e8073109e131e226859a866723b444c88af13c225ec4f58963132216642ce865f18ca0cca251c21f092a022c02a80290a0a004c501823d0aca281456e85a91f361a7c39588230c061d8c46f88db076e367c7b48dcd1ffa35d442f8aa509463f0c1e3c85f104e0b3c1108783078d128e19a8db515de230452143b78a0a280c5028d750b522b744fe88ed13c227ac47589630a6e33442628aa50fc6213c1b8844d1d5a102c20d846308be1584010892d05c2128a10fc31500ab141424a8013140601340458b6b073e131c02a8721021a1f043b08763043e089431482639866124c65342258dd61b940798e8e843f2dac10f80530cbe) (ReplayFast.packedGroup 6 0x14265841515bd055652e82f705ce041a028c08b0006077c008c009157a00b4008902b0026280c001800900ce0044028808b005a078482b85a91b3e1e0c0c7860703c200a41d68013113e23044a6804512f204647f383e110ca01ac0e086f318de1f043b286290fda36c481180f102aa246409e87910122306c49941c18cca3f9c1f0889f1106184462d81c1126618b40cf908680a3022c016860703c200a400990570b5218444b180450b42063c10c87650666014437987ed044901464f089fd00a219944b1889911da316c0f38bee844b16a44b183670122026c48881570d4e04f210cc08b005216a44f089fd00a219944b1889911da181c30887c10de6316c0f38bef05b20ccc4a4876b0bb1079e4fe866518b62784028896312f622bc476837d17ce0fbc1b841e1a0563ffa008c00300ce004c0048a030116159455e905703c200a42d481e713c226444bd896305ba00420f3c7830b52181c4b88967129a0b7462383e10c522f5431686b912f2199413a41e18006019c303808b0ede1c8c3db87d10d02079a033c0090006004c016808b00ce1dcc0be82190726063c3e086f3157a16a482b83ad005205ac3c18a05008a27ac33788eb0c76102c0d181e1052e31041b2416b82d625c210cc08b0006019c0efc7731e5606ee3e08dff0f75019e009800900061a7c01687970aca06ec03385a100122af40dd80130116000c2b28797005a1a7c0048067031e16a418a83ad087205ac3c180131406002450285a9087205ac0288add043e022c01480030d3e159447689fd12c627ac2628cd103960dc43f18a23109e1134756841b01d21bcc3e0876311b6237c1db41cb8dfe2a420b5c97b02d6375a0c7c7c5207d05ae4b9865f1ed225e408183c680cf280c55e85a920ae05ac20b9057031e004416e841080232b74208801100a213141b58c3f198a373c15c81ab1446028440680671a4d05ae4ac89d90cbe05aa0c7c9711106227c460897b129a01144b981190cbe13cc7f383f31b6a01440ef81cb06e6288c0f18a41031e356465084fa83bf0b3c53141bb802600240018a03005a022c3b78fff0e46182c02287b706d20e5c3e89057157a06ec32884170346073414d81cb054a10420e5c883118225ec4a6897305ba072c27941cd94123a0415b8f068377182c39186870e9e10b4358817502a5015e02b81bb15a905f67948ffe82d7276c4c3816b06de0b740e640ed857202843ef8201101e03b410c40758ee60e7463540098006306400483a102f9002600180750ec21d94004872906fe00c40ef8d8680130024001417d805a011203acc6d000500260168fb680073e6c00180750012022c13987c507261dcc3e0864702fa014c04587c103461bcc0fb877f15d627da0fbcaeb13f907be502863b00a505f614a83930ee6388466a407580ea3e6a059c16d160501d663a80130116280c0018009190a0e34059807502fa02ec08687c50f761ef43b087630e3e07dc0f782250c5107be1c687c50f7a1bcc3dd8765002607bc1a88a2b064a03cc59d41f78026098a0f7cadd188e20c40288d470efe257c4f38945098a197c31d83eb14b2289a0bec38d005a022c4ef87c50f761ef43b1871f1236367203ac0131406000c0048c8501660e34528817d00ea28ac07981990c8501d63bf8add1bae014c582801100a2351c4af807d00ea19940b482d9098a166c28386390dfe349c0e1c6d1068e1e520bec73513d20e9c6eb877f10621e54028895f13ce040c2628715104e0fcc1108b9481670e34016808b115e27844fc89f3016627f43e287bb0f7a1d8c38f891b008902ce332823e80133e6c004830f0116000c039876f005a30c439680b306a20a440f740b39992022c1c68073005a004c059860514a2011407a8569169205f462340b394a21dfc4fb89e7128a01a633882ce8013022c0018073005a02cc13980690e5a01147cd876f052a00240e18c4a81670c3c4e380030026280c05981f71f3508063f787eb0fb609440508d8e83ef022c039876f005a30c41a882910e5a07be0048044816702cc7cd41c180ae296427887d310222bf46e884cb000902ce4f08963002625242628057011601cc3b7802d071a30c4379872d008a03d430680b30ad22d24278817d87c20a64436832c816725244b189fd13f222bc44c88ed13d638747aa8f670f6607dc0508c1a80e71dbc38c87c50f6d00d61d282e680073e6c00187730026280c016808b11a20e7414a86f30f761f443a387190e3e011407a8009065a2c7c1ac843302de05d40be82e7152633542b08c8505f2008c66b8ef909e20fc401a40039f36000c63a400981ea0e8419340039c62004c50181ef0402080c086830f03da002410187970022000c5288c47098a13cc1f0806b1a8e1dfc4f7805100e619b44948a63128a067c31886e502c901ce16e84f300d62b74430894506720b743088a230ff61f8c326886b0e1a316c3ed80a117ce0aec1fb81a908f224a40cf81648007022c4fc89f300e602cc336892d03820da400888ed13c20b742798003039b06ac15b400385ba373c262805115ba288c3ff8c1514ce000c03f8e071a4d070638f87c10c120bba059c9e111da004404580b306d2375c16e8dcf00a213143838a230ffe2b7460a8a670006316c0e0807e81671c7c3e08609044a023a039c02d008a03d41d082990c12)) (q (ReplayFast.packedGroup 6 0x15942ef87c30f8e004c01680530de61e8c64280670c12149c11e879711da226445789f3132227f47cb86650c722e3c20e9069129207dc57a8d33062d019e502821f1c6227a4027806719a6211a033c29114121dfc47289e7131a251430b86150682232c151404f8a4e2cfc47689f913e626444fe89eb062219bc5628aa505ba2d0413c804e80a731d40338053010238aa033c39f000216e43e0876500ce094c192816d0062022e3b08c8880cf0e7c00087c7009a019c106819904610206029801300021f0c3e3802d190a27a45028b3f180e08f430b818100ce068c3bf88e510e227bc62282830575019e1cf80010b721f043b08049009a1ed2029c0130002177c3e187c7005a321429388ed113227e44b189f3132227f47cb8f5f0cca2b2c37a8639083a09e40298f011fce0f84220405393e627e44fe82dd0cca22bc47689eb06222d04027c4cd1b4a2142016c0010b7234d47cd40258ee6173c61a40118e4203da001cb851ced0006045800100060044275869d1f360046009800100061dc4275802d0116004403a839d11a21eec6cc871f096612dc25687d10af22d4c28a80f3015616342b18493004a399c0168075002632140278b050efe1902027c911171a2522012c8d10de60a5420181ef03462212008c003002a000460c80010096000c3b884eb0116004c012804f071a051c379871f19fe0042027c003011613ac3b880250002012c0098cff009e1bcc38f8010809f000c04584eb0ee2009428a8b530002012c02780af0196034c068814718620da408682990eda05cc0bc81f9055a2b1c0f84025809e004c000849900061dc4275802d01161e5c2058425096e12bc2548147186215e41b4838d0e6a04342b480f306420c6c2c68479092e1d6413082890eda05cc5058f6500a607b474980251aee18f41da8cc51baa091c52881450082288c434870d0efe22644f589491c962902027c00309d60004215872d14a900563b884eb172d001614882aa8003000c3b884eb005a022c02280051856019c0148001074a02b43dd81bb16a6146400a804f0102112414b82cb05a20f3409e816d01e236c43184015815a2d4c20583a5028e1c4c1e7400180ce022c0168003008a004c02780150116000c002802d09d61dc40228c2b00ce000402780d9072e051c014831501d22e843528baf084216ec3c1891105ae25240c0807b16ce18c2074c003011600b42758771008a00146158067000203641cb818f028e1bcc02783150c0e102c5d980e901ce3d0471a40e98b7625c206cc0050002181c033808b005a000c2758771008a30ac00981bb06d204dc5a9842f1766015c18a8577120e348c54e887a8003019c045802d00060114009804f000200562f385b68003000c002801309d6022c46d802d0ee20114615806700020e5c0c7804f0102051c3798a0511be0eb408c85a920ae0b1c00a840b17422b3420184710122163407e8117022a1f3c06c80e70f0635e444c89e112c627ac4a482d91b1e29641a540e79f8627f206cc97112f225cc4bd83c71f5902063b880130ac6239a027c77109d602a402b8a5e8003019c002808b005a000c3b88045185606ec09b8b53081616a400086f30e2637f2000c013000613ac045802d0ee2011400281bb026615e4238858d01fa30ac033813716a610bc02b88fd0a3214842d484350816020439a80d912e6000432f804e81b3000c3b8808b09d600b40228005037604dc615806716a610bc02b857706d213ac2ec87831a450006000857712e2227c460896712e625ec5e38d31188a36d425282472135019e002808b005a000c2758771008a30ac0098fff0e46182c0be8369072e04dc0968133010234bc28c85790ac611c42c681150bb2073406c81a316c1015e0548dca809f18e44ba40259d2618e2002c0051f35004610189e9020a0094841873d0efe41d2004c4eb026e04cc0b38b52800b022c0168003008a03d4275847680070024001869f0026280c0458565000a1ca40288e290f6e00441c987d1052e1c14027869d0ece0dfc03386b9157a16cc4db88ed113222bc4c889f312f627ac02b894880cf11cc39486b704e205bc80940578cbe0ba41988056809f11cc3058a87193a05d4328401180122af4045800300120014008872900a21edc3e28e29077e0ef4027802906d211cc0098a0300ce039c30386b702de05d40fa8a390b4a16a431683e1206a311c7d740e78026280c0018009000a022c00883ad009e1ca40288e290f6e0ef41df87c500ce16a4039878302d501ce0098cec80cf022c014872900a238a41b4847309321a7c0098565136e27cc4b19023125a019c4f586070d6e05bc0ba81f480cf27844b189f313fa1314332897b115e22644768cd103960dc43f18a23109e113475682bf083618dc07440518ec61a72027c08b00060024002801108e61ca4025801314061dbc7ff860b0e063504039836901ce1adc24b83bd07720f040b7817502c200f43288659169a3cb40bd8ba30cb6102c2af8027016e41dc070804f0f62134c77b40118e5220b471487bd0ec21d8c1c887d0800b004c0048003005a022c03380110ee605f40288393031e1f043798abd1406415c01485a9000a1e0c022815511f62de44998a5d05ee041a0aac2ff014e2cb2002c9e1008a27f40aa86071292199462d88af113218447f38a591ab6) (q (ReplayFast.packedGroup 6 0x3ffc1b48025005a3552029c6851b5100b60398ef705ba00042dc8fff06d2182c391876f0bbe149c04582b714ce028c0d187831aea33140a9820711e62d8c328840b085a196c284868b1dae020448c40258c161c8c3b78963138e1b144c889b711da22bc4bd82dd05b63a045a18dcf0346028c0a98651081610b4284868b125a02045ed849d1b4d00260048f9a802b00940224009805a005400085b901a6013c00484eb14b62fcc0228a851ad612cc5a98553196d002600080d1001202ec4c6400981a200b400a80d3008a35044f789c3000216e4027895f00120b7402989f7015e1b4407440af93de27dc33280131366270c29382dd075a126405780ef0d9e1e4c05884f3156e0dd40788b948163373c15b81ab01c902be4f789f705ba27a407440538002043406c404f8ee60e743dd402d8012005402780d11f3600043e189f7002626cc016877109d616e407a8045015e02c44f7805312be12dc212814713420da42fe8519181e02444f38c1b175e2512058c0010b7202c2057c42b1b320e74029404f809e3e6a01ac045126623ec01a894c80cf3b5c626873c809f00043e387c3001216e4027806701a227dc4f78665015e0b4c4388cd515ca2342057c0131366270c29380010f8627dc33287c7131a239444a84990b72177c3cb856501de27a436486d10d9e13c43c984f3156e03c407287ef0fd6257c41f885711a202bc3798c5b07ed03c6035898d1792344407f890d128a2c84183829119f503be4e18665009600042dc80e912be1dcc1ce88d1052a1bcc31d8d2b034624a47f98cd481d3004c4d985270cca12646e388e5112a1e541a2834301ca37441f38743075e2fba072c8e5115622543f58b9501463692057c52517d604942d740678012004c033804f0e5a00042dc88d10f8e1f0c009800901a226cc44a88ab11ca27dc4af89c3131a21c439680010b721dbc3e083691b9e12642ef860d0116026c05080af0d9e0f9c2798e53173502be5b28a41102602ba068c77f001102be662808b0146026c29481510769022e2868b370579013e00087c3002a16e40278731008a0e8407a80d10f81019e3bf89b30a4e270a027c0091992004c00480010f861f1c00a8045074203d464085b90ede1f04379877f009e02bc34186850c0226843ce8457027a10dc789404f80021f1c4c687c313d23c04729843105222512004c015000216e4027806709d6296c5f98009008a2a142598d6b01de2d4c2bc8553073a364a033cf9b002a013c033800101160434069804501b3136438f875d0eaa08cc78040d380020e8407a8c5901a315f4747408b80ce000404580bb871a37142be8f011d3a29f2033c0010b721dbc6a087bb008a0e847cd404f802a00042dc87c30f8e013c0458771005a07ac0228f9b000216e43b881eb00ce02c61ce88d1096e3bfa033c0670816014a045c9f90a5e27f44fc89f30dea1994009863b034626444e389b70d8a18e420d88af113223b400085b90bbe159404589630ee60e74468829519aa191c1688413016225241808e190d7e1212045c63b083610743838317182a0dd4400404f9f360054045804f005a03d4022842b00a5022e00085b911a20a54396804508623c02027c015009e1eac396808a815f00042dc876f0f861bb42fc85788117000402280f520d63c02027c013000226dc4e387c71322258c16e86c50ede1f0c4fe89f9115e23b400a85b90bbe1f041b483a11b9e011424c82b9056e299c05181a3010224b47198f2d009d020613681a515e60ed2027c9a5158a27aa024ca5b04ba2fca00ac0491962005400085b9073e1ef412b87bb0eca0c94027857d1d39013e00a8049000216e41cf87bd04ae1eec3b2832d064a042419787210f2a1ae44f4808b033205da024cf9b002a00042dc839f1a6a1eec3de8a5b0eca1dcc3908f97039227e400085b91a6a27cc4b189c70e4227f44578013136e1bcc11e85df0cca2b2c31c841d165627a402789eb1ece0c4439f83ad1682086c266826f10422152016c77109d600042dc81670bfa145200acf9b002a0e8c01680010b72208c12b86f316321f0c030832f009202ec00087c3002600b400a85b907462c6441186f304ae01841978771009201dc3e3877f136626344f7890d171a251477d8e67125227a46954049800201dc3b884eb0b72004c4db89f913fa24444f986650c72102c28a8551134a2b144f58e671bb2252200acf9b005a00043e180490b720e7c69a81470de6014c205801513ee3d044f7401580021f0c2dc8d35009200b41cf80530816051c379808113e218e400a8a0481030124016805308163d0c00087c30b7234d4024802d00a6102c418806793f227cc7a189fc80a71dc427580010b722d4c2b78514805b3e6c00085b900a6208c12d82570de60e8c3b9802d0f8e1f0c024829500c23354168832d08260cbc169809101ca06e40098067010227144e0891f0cca25a2040c013010208f4293850d167e3d6c418850b1c061dfc4728b21023e17ca040c9b31362260450889b51f322472033c9b711da271c44c89f3132227f43628949125a199431c8e03083a106c0fb850b0bda33d2029cf9b18ea38c400980010bbe1f0c3e3802d190a014c3d185b90de6019c30480af14122cfc11e808110621dfc47289f7131a25143328af5210a3ac2057d06903322c3a040c0010b72) (ReplayFast.packedGroup 6 0xac01980d101f202ac18480210196034c13d82591859034e1d583511885032e1ca8045118e0a4c1dc8eca815f017c01980d1009202c4025869106f602a401586930cb60c240108293015e06441f08cbb071a3d9419780ca81a30c24041815d0fad017e02580a900660c24010805f015d032e7b48a78815f0a4c0c883bb008a109423084d11db20aa202fc30900be031c05740b7808a06441dd40af8526286202fc04b06f601243488361080a102405880ab015200ac32d8033061200843eb8083015e00ec14981910776011465d87710ba233fc77e84bb1b361d9c10a83568097012401983090096029c14780b701a201ac04180c700be036406583e101a631fc49b832281b3135426d8045071e02ba065c02100660124025828f016e017c04884610816032c069cb0d0ee60e4c2e1836280bf0344035804b051e02dc05880490056024402f40d180960a3c05b80b1009200ac0198091061200843eb813f02c602ee05d80cf991e26da05bc0330612021c6ee850309261e42025c04b0b12055c05b404b809602da05dca0308723aa4756840b188e31ec2f5402b800200aa025c049016200cc18480210096055c3eb8083086602ea065cc7f1d5a0c8a02fca0300bd02ee09b80af0d2221f4247846080bf10e427989a917c626aa024c0b100660c240108049009602a40ab8a390b1222ea024c0330612008405d805f019601142128048819709ec0c88b02817700cc1848021010e02ce0c88a39157e0114024842519ad02c61848021010102be76c8751007902063458ab08067032c3e7803300020c2403980cf0aaa15742908091065e0d440578081050e1f1427b88930c960e5c02140af80021a4c040cf69138e27845f189d480670c2406585550ab61574048819105620d4401940738d2228e2019ca4f193600ca02fc30900421f5c233846502ba123476c8f3700790166561804480a302cc0fd4049816e00d60c881b503f100b655a8d5c80532fdc2e885d3008a1cac27c40258e521c8c217401580023dca009c11d02360ae2004c9b911ea27b2000c009000216e401280130e52306402887b6802700240128015000216e4009805900521c4c5648044805300042dc802900b201146158fc2805327f42d0818e802700240128015002600042dc808b193e00a47e187130f6e1d8478086df16261d5a009c0010b720024012808b0026327c01480150092177c3cb856513fa23b4457870913e625ec4e386c51322258c509871305ba1edc3b08401086627ac16d8b431d02197c48880a303562a941728d331ec500560048025006a1e0c00085b90aca004c39a808b193e00a402480150102016402f8761006a25ac441889f118225b44ba894d0cca011408c839702b62b2478086f3042e316c039802d05a638bc14083d8805b149c016820080e7149c6e684f11ed20f84236862880bf159400980010b72022c64f8049002a0204461806f0089005622d8014806b00042dc808b009200d464f8013136e1c244f9897b138e1b144c889630b421ef4379872b0afa011408c815b1e02017c1698ca880bf085c3328c5b115e2264476802d0402344c4a48ed907ae0a045c9892c809300042dc84eb0ee2296c0248045026e04cc02f4035993e01cc1d680010b72022c009856501021e0c01a4073875a00042dc808b0bbe004c3cb85650e12258c03980af09d61dc452d8049012236dc02fcb0116a615e42a8805e81171dbc611407589aa32aa012c009004a01d400087290c0e114203ac0010b7230642be84730e52012c3e181610ece2892012c0010f860024012807501ce0024012808b000201d43e380bb082d022e00085b901a202c4673808a817700042dc8009004a01d400980350f06004c00085b900ea00d406880b113e6271c362804500021efc37983a5002626dc33288af11da1dcc31d80bb06da099c0d38cb9125a252417c8c76817700043df86f3074a04643b985df0f2e1594552863b1a66068c1af402d9ba200b439e403581a202c43b982b312d625ec4b68975008a02ec3df86f301a60ba4179803481a7199429380450232230444f88831b9e2a9418686cf0f260cda068c72b104502ee29386651182227c3cb83690f821bcc395804502322a9431d82450ff102c67ff83a302f901d65b58074804b00043e18009193e00940738c9f118a00043e38c9f082e159400980010f8e327c040808b01220b745a1801300021f1c64f85650102022c04880af19da25d416e84eb000216e4470809105720aec1b481a30352051c48c872b0d561ab40228be5015223ec76d901f052624ca057c2dd168625ea045c77100022c044478b528103177c3cb80731e0e35543c18ced05ba177c3cb8883113e23044b689750a4e19945528081056e0ae45f781ab0146106c6998508810325d4676866512da149c4608883113e2a942ef879706ea0dcc6998b7320521422039c96313e6271c3628991136e23b444c88af12f619941b582dd1b9e3a0415c81ab014602842f985091a662f6c76b8c5b01da00b62418fe6804b002400087c3193e039c0048c9f004a01cc78380010f8e327c0398d55000216e416e8fff06d21dbc01682b880e700043b787c712c626444bd82dd168600b604885fd1601009600480010f8e004c64f85b91ffe0da42ef80251e0e004c00085df00121f1c3e18c9f0b72))))) (q (q (q (ReplayFast.packedGroup 6 0x271c00b89110a6a27544fe89f30cca23b444c86b9197638dc5f18b29013202544b18027125a17cc1328b86804f0e4c3b982fd18ed005e4e386db13fa27cc08b89d51b62009c4f082bf1fee01fc04f815d010a271c4f988ed113238dc2d18be31ec6106c0488a77002d02164f088ed113205a44db40178cca02142ad81fd1cc60374496801705a619fc0eb873b0bc5027e03f82b3004e3fdc08b82bf13c227544e389f311da22646d8899105ba38dc18b8e810062042c0dc407f804e3fdc08b82bf13c21b6c05c89d5138e27f4308896300fe264404f89b709e22edc3098e6b07ee13cc5f1800715de029441d409f804e1b6c03f87d10d72045c15f8ff719761dcc4ea809f0de61ee4074c39d0569027e4fe89f30cca386439e8639097a3d8c205855b07fa1a4422f407f804e045c17f8ff713c2271c4ea8cbb17c61dcc1c980911659009e4e3811713aa27cc36d8db100fe046c04f80270ab2157407489630f0e280410cc7c7043103a64db89fd138e27cc4d288ed113203a41f184f0804f02441d6815f13fa23b4457802702c224b408a80dd05a60bfc4b180a3035219fc15b821d8f1e31ba013c15f004e04547724027934a1054496802701c20bfc624411b8b0e1b1204fc9c70236157404f421988b6086208dcdb102be271c08b89d5023608743c3850b1402163c3e38b0d09aa00c42d083d4843b0b4c17f830912c62f3c496411b938e027e5f589a480ff057c07e86b90b0e26442ef80b9138e27f44f9866511da22bc44c8611136e1b142d18787140208744b182cf16e614947b185090122157420d82e5125a386414486ff1ba2133416b88530246046c04f807e85cb008450f42db89e211f42b3407f8c9a1ffc52083f704d613d41da82e900fd0b5e5b9880b000e13ca167c9630b461994457858f0b4e0b1e18686f311a20ad63c7897a843b271c36289f30cca168c4db85df017223b4457889905ba0b1c18686ff0ff6078c3f4881102a20b3c1b385a30142141c31e82b507660ed410e8d26859f0b744f986650d8a26dc05c89c711da22645b985251ec61424048800f0aba102c18b8b7d125a00846c58d7b01b50b1e2d380a316e50afe4ea89e10b22271a152c77d13ad0a8e4a08a00851b27844c8814d12210a2e303819919321e647dc81c6851319a4613427b87b609ec1ea4117822e066a141c1811cb5045e6d880f3022e06e2025c551009509ee1278ef484f327f43c08c630002274a13ac087201509ce1c683d484e3264c4f1892f19d2269a131ccaf04c627e212cc259038d07ae109876b0ece05fc31281ea80b7099402d8d0c84df174438f8bf284c71e2c4ea41e19d7e078212ec7292065095e28885d30f5240b2129cf2b08561dda128c6091e7108fe0db8aa2847719844e74233872e0f5a118ced112ee1e3c4e8422782c61f241ed40118022086210fc001043d089614a83d1044a089c1924225852a0a2c1258324843f1df449742198ee609cc0378218828717940a185e28433170c0224215918e116c61b80448407182451041f98b8607e2024c4b9009107ee1ea83db049e0a2a0fcc5c5008907de32e86fd03b3076439e41ef8f3e0fa452041ed9b1224ba0f5c7670d6212cc35a41e78e4a2bea0f0c76709d6077e35886b7091611d20eac5090a1a164464541cd873237da080c1010a75072e705899283832ef44e840ed93c6264c4ff84cb01d906e61098a5681cf05fc19281a301cd06d61fe828c834f181434189090ca9066e0008d290002326a0bec765055105de1c5832482d70e2c0224167807200dc1ae80831e8a1bc2040c303198e3b64040416182c6157402e415589de3db20a3ca1b08e6042c392860b0e06213413888f6828b182c3e2876f011612c47168175150d04ce2138cb2825f1f1c69f41118b120444097412d844e0a2a090c2fb024104a639e873f09821fdc7a38def144504361838072820f000412a8fab0d6e1b845f6410591da2444513809706ea0ae207bc52d0bc903c63d087870df6274a077c199202503b60a685450bd503a62d18665082a1392073c3691ced03963b086e31789037e1bb82b90f4202442c786390816147206cc55108521472059c55500420c1c05480b281a70a3c6a640d18eea144c09c865481971d947ee40bb8002255c4c289d313a21c4c18c40b791aa000447840b5991626ea058c95706ee2612057c94900d626441748cf712f502ae4c9894b1d622802040cfeb0079017e3658c0a80a31cf431c84c309960f7420f404b8b7a3baa019c30900420204019830900a201ac678813f009615542ae852100be00ac09484390156271c59c89d4815717942ca878115b231ca02fc05100d60644019830919e20ac41e28b0280a3012c2ad852100a213cc4db405189e602d4676404b80660c24010805d02ae02dc02580331dd602ac01083090066037c043806b01a2075402f80010056280c0288281007a134423483e109ea31fa028c0ab00420c24015805081570344010868b084e119c268803d03360a04581405f8066017409f80210612037c043806b03aa280c05d84390bca13cc4d489ab0a0e2ffa025c03300ba04fc010830901be021c03581d50b1e012c25a84ab08c20f8402f85d11406179421c405f98fe2b4c527404b806601740ab8021061202da024c5d700021772019c05f015e012c05480b10092) (ReplayFast.packedGroup 6 0x2963498c3880eb25ec03a9006813f1bec06f406797b6019a04cc4a50486078a04ac2870f8a0e4c58a80950c9604ac781409587260bf41e9407f8b8202a406c4075800231e2032c1ef0c29017621b843b09e1016e29f805a80a300cc088402f852e2ae2014c001173d009e14a81cc804b0a3c090401b8e462e2a00cc4250aaa147200bc1170dc636c437086db0d7227f44f98665002e009c4c88025136e006400d85390a8214f44f08911134a00bc4968e1904da1bcc47c805d06d233d4028802903e100be0af8991018600844a48b8912c600bc65d825d0b7e1dc43e0836905aa024402581e10a3100be0af8021018602a406d81130cae06e4057401b9b62009c4c8802f13e6005c0128019022e27544db86db0a0a27f433288ed115e1ae400d83e71ba235c427884f305121d0c39e89a507c224b413386f311f21bf437d869100ba01fc5f987d10bbe019403a809502321f8c42e85b0812b181c02281e1020e2fda03ac4d5084a117a032c4f100fe0da41f08d71134a226416d878f00ca25ec53688d1073e258c02282b700ea041203fc58f0b7e184c4f0405d91f21dc4379807e80371b6c4fe89f30cca00944db8027002e006408b86b919761dc400d873f0de601741b4807f99ba1ee42df87d080bb1b6c4fe89f30cca1ae4013873f0dfa1bfc3798db1132200bc00b88ed115e226407e83b5076201444b1802912920cf442d82d480531bcc013811713aa0ad43cc80290515014636d8db113221dc410a87d10b7e23444bd8cb912920a3c077402f85e20bcc16e82e9125a24444b18949010622a200dc6db1b6203f408b899113fa199465d877113aa23b4457889904da09ac3f787e9005e1bf439d852900a2163c2cb8cdd00362782028c6db13fa1cec4c8826d0ee2199408b89d515ae27842df8cdd00370da42df81190de61e3c4bd88d1073e258c02282dd05720adc04880970c6e012c00d8445134900be44c88ed1b6203f44c886db13fa09ac017885504da24b435c81170cca32ec3b889d5115e181c39e80510a521e3c31c863b12f6102c0d1805d15ae27842df85150ed6064c1bc405d8b2e133421b84f080a319940ec4019822e32ec36d89fd0cca14844c8811713aa23b445788991b6203f435c80190aa215544f087d112220a345d685eb0b1e165c2c984c917e614a464140198db627f433289b70a42264447688af113236c407e86b9134a35c402880190b1e16fc5c889e080a31bcc39587290e7a1cfc02284c1023214a200cc6db13fa199429089a51ae21dc44c888ed115e22646d880fd0dc21ae45f987c10fa20da42a9891105e6006470c873d0e7e1304135852902820ecc028894900f639b45784051913223b452088af0d720a6c0cf894f069e04a44b140199322244417986db06d227f4332801902820ed41d9826d00a1006636d89fd0dfa1bfc4888369132223b445788991b6203f4511852914820ec4702801900a324b4014c32f1322045c4ea86e30dc2181c15a839d12c60a640c981b90426195c07382af1291009601386db002e27f44f98665022e1ae401285210a9e152c2a6828d13c21f444d284cb16ba32ec2f486f30b1e2fca012c01709ce045c6d886e10c0e31f41fe8cbb17be00a4012805c804f36c40138587002e009c36d89fd13e636c435c805113c2139c332807f18fa0ff470b407f93c219942a68e1680a3139c36d89fd1b62181c37988f90ee22f7c028858f19ba3bc41cb8d7f00bb045c370860717da05ec35b405193c2139c0288c7d07fa374a028c9e10a9a374a013c6db002e0eb428289fd13e6045c4ea88ed115e36c407e86e10d7226dc01389e10a7232ec3b8805d06d2014466e858f0bca047410e40518a72199427883ad11da22bc44c873d0e7e130c12080510bca047429d8ccb00fe09a449640518e7e090439e84c30b2e1fec54f805080bb1b6c4fe8665136e278429c811713aa22bc44c8db101fa1b8435c805d027e05742f289110b1e165c03f892d012a1cfc1348bd280bb045c4ea89e10a721b6c4fe8665115e22646d880fd0dc21ae402e8b8d00fe252449680990e7e09a41328bd30b2e050a04cc7710db6045c4ea86070de602542e985d103c21e3c834897a812b1bcc3b88cdd1de2408c4b1405d8a7213cc03583ad13fa199445780fd0d72244402e89a5176e132c5ae84a50b2e28dc2f5405d8aaa340c4b180951292306c048902300ba24b204ac167204624b2013c017022e009c042c7c7197501fe2a08b8d09e625240359010804f32ec6cb88c70b41005e01389c7002e244429a811713aa1b6c4fe89f30cca36c435c87871402168c03f896305c62ca404d858f0b4e143404289910f8e02642c3809481331bcc3de836914cd025633f892d006204547a28446810b244404d88af01fa161c15d89b70c6e0c3203fc6db13fa27cc08b89d5138e36c400b878714021dcc01389110a6a199445780fd0d72168c03f850b0b1e169c31089910b0e0b1c4db407f822e275403f80e91c4901fe4e380171222025404c80910a6a045c4ea89f30b46009c2ef86db13fa199447688af1b6203f435c87871402021439e873f013e28b431c850700fd027e11e826703f218844c8407f94461f8c406885500fd021666e81bf03f101fe266847b0ace1e3c0754027802e244408b89e1057e009c5d68990804f045c15f89e10db6)) (q (ReplayFast.packedGroup 6 0x543c1897d0132044200ac00105361cd403b8565016e264c1a0807d137202ac4f1857f000200544b2407d800225942c1801585062a4a004c00100ee159405b8605002a264c03e89e300121cd43408a0101a2252c05583411372160c5388a928157252c5008993116202ac29c8a6280fb000400a899300ee184444d88b10aca02dc780857b0186085c50089b912963b6c489807d134e157405781ff08ba272203ec3410a7a3ac403e8d7117f20f8c15340d18c0a03140cc8c88818718140008f010342030c644407b8002007200ac0010c0a005400e80011e0228043bf89fb022e01ea00ac0011fae026400a407780ee031600080c3822e3dca03bc001018a252c0688609018601dc31440d185d624ba062c19905a6000406282a90ed2053464440c580621824644407781ae0b4c000829b05da0bac82d8fc7122624bc03b89b91bda160c2bd819d050200740fa8179152501de1f0800101a201dc06240d187c200040898154818b3f9c4e440c181ea29aa04cc7051a2a0114049c38b183d023e3b58a8880b70a3c7c7401d80120eb44ff89e311e2226c500805b0ce21b2400e89b90a721e5430b878319a208842798069078500764ff800900b628043648671075a278c478889b003a269c265808f129602643398d8916a204a2047ca0113fe016c36480090ce200744d389e316b6023c4ff8a010d9219c4339861516a20f841f28f2f122641b40c0854311e222c41a88291164e0abc169830305ee01ac497896503a2030406280930292002a047ca0113fe016c36480090ce200744d3815b13c62d6c12184cb0a860eb445889c90ce62edc3ca85eb01be3b5c2ce8100803b28044ff805b00121e044eb801d011e0344364878113ae19c4339861507c2285c48980df8302272464d835105222c9c15782d306060bdc035892f12ca050c04d8b4e81a313a45008673030216046f68f9119363ddc148820b1b2a183c5d2817f16360962047c9e30a8e34f41bd8912803b27fc004805b14021b244f1894b003a34f404781ec803b28044ff86c9129602643388617030e24bc068801d139102661a48794803b23c433886c90c2e06240e4878113ae0eb445886150f2a0a7c14e801d08fe342c30987430b3a02641218828803b06040e4843509de0eb4478889b11621fbc09487e9107e00741fa8e6b0b3a17846f68ccb018a0a0438a891303262c0a068ca0113fe1b243388f730c2e28043c1897d0ce2060420c860f047e27d2047ca010f0625f43c089d7011e3dcc30880df13ea182c0a38be10d16034206fc671104e060420c408f8f0625f433887dd13ea209c0c084191eed016e50089ed01be3f6402d808f0c0e03b2047c0df14023f6402d89e3137214e44f686070d72023a05ec3891aca11c4738405b9402037c7ec89ff0012280436886cf0d72278c4d384cb0a8627b45db85eb0c0e280464d8cbb0532016c4dc8ded00f7065c644405b823e19ec1d688f1113622c4279806b01fe1f8440a814f00f602f44a5844506a23d1415784a1125e060402d82c281bf280464889ed029a037c50089ff13c623c445881cd134e3f6c33d854309961dfc5db86070e8618a401580c30c6624bc0ad8ed70bd6099408f8eba829b045c7ed40df87c2278c06f8ec31371037e50089ff00123ddc303878113ae045c3ca832f19360ffc1fe82991b0e269c1e4838b0cf6056c02286f3069900264ff8009134e037c0df814d13da075c0ec83fd1f0907664f681cd839a28020ebc9a713da28041f081cd8f02275c7bb81cb0c0e045c314414d93fe00244d380df037e28044c989e30ce21e0c3c0897d13ae2cc430b8e530f2a3ddc0c0894b065e0d14148814d1d6a26e20a6c29107c223c444d88b1142e0aa448982af05a605345d6806b0bd63b5c05f847f1bda049401d85290db106fe50089e30a8e14e469e8913137206fc4f681cd07c22cc20e6c9931e5e40820dfc99307fa37ec797806b1296416c75840df8012269c50089ff13c61ae43648fd913da181c0df853901be26e20dfca010d9227b430386b9134e06fc047c9b91976023c0e5c683005506fe50086c913da03b635c80df9a762c5c0158cba801328044c989ff001227b407686b91fb2181c0e6894b037e280436886bd0d9e278c2a1867b0996264c478889b116206040cf892f05e209b40e581d3048e2edc2f580df023e129475d41cd94020ba41a08a71037f322465d40ed801227b450089930f02275c076894b20b60d043bf82a113f606043038117191103b600489ed13fe19ec21a827114021e044eb80c3040a10d4076400993fe19ec21a8a0113261844364878304e225f40df80090ce607343648e52839b060421a894b05222efc076c0ed122506fe3648a6883271a2c4fa417b8f1225ba0b4cdb10c55009e0138f1882cf1ac435a84b308e9057e78d832482b727fc5ae89e28287272416f89648257274c37b89d081db03b44d341298e7a1d0c10d82430fb104863b88bf30f720e7c74c411d853203e4196411b8dfe2a6a059c7b90f6e0e7c0fc4059884a008429080b301c2056402c4035804200d208ac5bd16b1044e17e802f8ef200ba088c0011eed042e2e58a06820f03ac7b94105850a00f2077c1f90f7903ae000826281d3056c11940e78bc617942408a9681bf1bf439b87f30da9030e342802a815f10a427585b50581) (q (ReplayFast.packedGroup 6 0x6640b780830032055c0ce80f9084a0cac0229007072a1f043958230803305b40b7803b0072031c00c8397015205dc07d813c8033035407086970032168408583d08033155421280190192335a070c7c504de051a06ac4291de6395a063c16f00720332041c16f0ed6020c06380cd819a05dc80340cd81f20cac80340c78ba23a642e980ff04f61ea40f08262810714443b587630aaa055c06a80f919ae0cac80385d11d3203fc1ca869704ae3aba02bc30500ae1dac15481950599015e06080750aaa0c140708057018e020c08281570bb6333406680d516ae146a082c0c700ea1554182810501ba043c28d41058106031c03a80c101c2015c1bd8555060a02a42ed84ab027d020e06380750182038402b837b0aaa00cc1828293033a0b0428e80a905560aa41668083019206041148237034208bc71c84651d160f4419583e106c20eac7ef8ca50c32186a063c0750182038402b8555060a1094082814d02ba00f40638519032a05f2063c0c702b505361829007029a02a4022838907aa0f4413f87ca829b037428c810f81063e940be4105860a176c2898157027603741ea83d1010604143e540578aaa0dec18280570ba23a641ca814d02ba00f413b83d30f8a138c0ad80d5021e11a20adc1950561053674c83950ba215541bd830507aa0f443e2827709c600f404180dd0a2604fe22f810f9472101a02bc7710aaa0dec019830517ee015c28c8425008a28e40878395080e138c23480cd07a209dc085cddf0f81038603a855502b60534019830501c205740ab803d0312042c5fb8179084a051a085c77102ba00f401983051d3209dc1ca83d30f8a1ea4085842908961a5c149813e821709dc18285550216146c114809119b2097a0c4c0c1197505e6149819d0852112c34b813f88b23bb2085c2b102fa031c28d40e180ea1554182810b084a115407080e30152020c022803d04ee06541e883db0ef60e543a787ca8217030403a855502b605340198305027e0a4c28e809105520b34117810a827f0c1465d87711d320e541ea83d1027e1ea413b824d1e1e2ebc34b413f87aa1d4c1e840c180ea155427581931db2066c060802b03660624160410b97ae0f42060c0750aaa000409f81931db2066c1bd8305052628e4203845f200e13ac06081790216011426b88de8337000403a8293200e03040df4193827e000401983050076064c3e581fb06a2401a0c9c0750aaa06cc26e819b06a20a4406081bf0926117a09fc13f00ea064c0cd419d8aaa0a4c28e80c70555064e0ab81bf033a042c02284d7032506761a8819c837f0d442128045033b0e241068ea0827f055c03a84eb00020dec18287cb03120a4c46f8193084a066c09f8044832713ac2aa82c10a3a00ac0668466831301d408580010f960c140cd835105222f0209fc351178101d60c48193000200cc18281bf00ea035c06fc7c500020c1456c838d033a2a040ab80f880eb280c00081cb00ea037c1a88291071a0c9409683d1027e1794526412d849604b203aca0300020afc74b8001039a0016279806b00ea0d4400241cd935616444d641cb8626035a0dfc001060a058c3e380d7033b0d44139419380020c142ad808705260ab40aa8ed907f2140c3b380310912354c1314189997606246f6835b02a906260c48305032606741a8905e833b31a4501905f09e60a4425f4193801228020c4ccbb200e058c2ae857b0afa3b64182818900d631fc6eb832283130a4415880dd02de3d3c195417987123a8412583d082b7053c4b14155852639fa0a7c78112ae00040aa414d829a0b844b1814f02ab1df44b2414f829a0b844b180010f02255a006c00d03f5005626f8f4d002a2a820a6c033125a00cc10f8d1682930c140cc82a8828f043c0224113822622ba0a1c19104e904a6214868b143a28a2089c1130efa22c2089c0010f022292088ca53042608aa080c68710ee093c57040ff872a1d8c3e28a6081db26ec6b789aa81bf25ec3c0896e81af01d463c878f13a9034624389970a7a26a2062c7810c72273a061c65b0c52281205ece990d5102de45980b70f0223b2039c2f900e502ae0c88bbe81331dcc147887481270604339407d851e3a8a03dce150bc9002664d8f77197601ec004829900f9002664d8f7700f632ec04983cb00622a541c3838912ca01142398a8b177227d400486f30cfe24ba03ec1b108e2183c74e803d017a0304583407b99760d5407981b880ef0c0c59340598c0e045c0e58b16804f1f1c4618026806f1f1c3b787230039009e3e3801d00de402200ec7b91d7a1eda00ac27f0f92058c11383d900623c42006c03b006e162a004c001003a00044fa81c9001a27244ff800913da197c0158f010af628044dc86c9002a150429e8913134e009c2cf8a32804f0084290830700b2335a00ac001001227b436489b9042e197c44d88b10aca02dc33984f110be13cc3ca88cb02063c32006c00113fe00244f6865f113622c42b280b700f63c042bd8217140226e436485271fce185c1f9800d0f2a37347864009800228040048015003a326c7bb8d150e0a01141cd8c1e802b0004803800100123dcc14a857f1e02343c105857308e6009c1964009800200240158a01000200543038f74802b0054000801d1e02031474f4015800200544a58c931e0237b44f189b9018a3b3431440158002) (ReplayFast.packedGroup 6 0x86465d4185830a24f4729848309e106163c1896f197613cc03587710f2e11e46a2829119a206cc0478abb195d05c67f384831ca505860948998820b26640068904817302e414d8221111a1b243388e13133233440b08957001a04144c28345007200ec43187e7001e05c46298c2716fa1dfc3be849f1ada06a4387417199a208840ad4161865e060417d831e81c70cbc0c08541120a038c4ab828f2019038e3388541120a14f44cc82b3001a2614446878312de0a441a2853904421b2442f803b10a6038c6298e3f184d038e19781810676248203cc32f1c262664277898500f224f40eb8187120a2484184802102e2148429c8527139626ec0b181610152038c048838118360da40c94171853e13ca03cc9850442384c4cc82b3111a0a6c00689050a8201e46688783021d041615982d905c60b7449e8905130a00345548998801726ec44682e10a4e19c466886c909e213cc30b879507d6040c0c281710299001e364867113761e0c4b7852703de33440828c5309e613c430b86f319760fac00588d10b1e001a082c6c90ce226ec29389210f2a0cbc1a0893d05f213cc557861680cf19c429381ef0d9233440338db505ba19c40b8810483df373465041b5833e30820c4c2910f2e1dcc1ce82f9119e0b2462a81f9034631c40da412d856618cc0e38c9881d30e343e38c5f06a20624108812d01de03a480441c58002009c65741b593ea00044e741b3939a00044f6417181460ae4093c12716e505be1c1807f1069016614c8378808f1a0c302816f008e0e8402c8f9a82df1dbc6e040598ede1c8c6e04023836a1a0c30283fd0be22c5c01186eb0db605bc0b68171167a355c0188dac80471a0c30281b317f6156c01183fd03fe17c458b816d02de05c45a486830c0a06cc0e283fd162e01640f78653084e077a0f7c7250eda1244324846283671d8c2748cbb0d0606cc13141ed858a22da0dac609036907ae0208f3283cb182c83441e380761e04446411b8c66046c060873d093603120eec37500260eca0ecccbb195e1f0c38980ce83af2e344d541d1807615aa0e6c16305f60d441c383d50f9208920e5c72b1d31071e0e3825904b61e620dfc72304a63ffa041c08310a906ce000860b0e461944327842702ea077a0d0c39d0f3106760848e38832b0c147344111822214b40ca800114990656088852d149234f2088cea900020c8a06ac60720d100d63498034800b27544d589cb0a721e0c00240cf9976098c05980651a3e03ba063c60f0221027649083691976035c13189d5071a0e841cf839d130a011406a87ad0097248465d80d704c627544c28735008a03543e885df12ae0b7465d82630e52126434f89d501ae248415c82b716ca02440d18f2d139e19940ca8ae30096033c4cc853d1ae20274205851f03d6094204ec9cf16ca0ae444680c5033600ec01c811b1096027423783df018d066e5b187391ba906564ab82dd056e06ac15c89d5190e24844468611137602d40a380a3083603040a48d811006033c0c680dd0217073c49e40d58e52255c44681210f6e02cc4dd858f096a367c78b89cf05ba14b415b81570a11019665d826318f20e841cf80450e5212643c0839d12ae0e344c28369111a1dfc64387610ede1dc43d389cf13760b74811892100ca27340ca82790216033c29382b9056e2d946e780a1014606ac06a41958db61a3c35784a70ea9042e3c08c870efe22341b48cbb18f20e344c2839d12ae0e841cf804509321dbc4e78771137601944e6902312420b7415c82b716ca02d405181ab01ba030449e880306820634150406585ba197c15c82b70216028405181ab18b60304041886b0e1a1b245b28b6300c9064e3c0826318f232ec57f8327065224f43b2821100d2011452885c31df906261488de2830713b42ec40818eb60ffc04040dd810e0c1c55640db81ba036c0ee830a82fb068c10985c682f3273c5538998822718d45b88618816f02dc66d40e7822602dc073411b822602dc08d4065816e044c032405f816e017a0bbc0b70226060a0b9c0b702263aea0aec0b71809056e05b8f0c82af02dc18b414d822602dc1004149822602dc6994147816e2fba09fc113016e14a209ec113016e1b52087c0b71af9042e08980b71829041605b811316a903fe08980b70dad002e08980b7001503ee05b81131b4903e605b85f281d7044c29d40d5822602dc69340cd82261e7a064c1130fb5031e08987d28183044c05b8a22815f044c05b87fa810b02dc08981e28107044c05b87e280ff044c05b87f08083044c05b804080eb02dc3f04057816e1fba01dc0b7148100e605b87ea8057044c05b8c6e80331adc25881de802b005421480010ba23a64397801920e2077c13140198002182c1314015801a005400c8be108523ffc0a981e5077a3b8a00cc0eb002b1dd400a860d176500562758cba801b01d42aa8019001a01fc21480150b7e1f1c1608ef31bd1005603a80190aaa00340578cba801b0c1403a8019002a058c019800d005615f41498ed90072066c84082ab055203242ff827a801b0c1403a8019002a035c1a8800c802b155400a400d810a058c1bd8033060a003201cc29302910066060801906a2035a00cc30504fa05cc0b78293003201d4707829300ae00e406080cc8033015c01c80c100ea0dec01983050ece1d8c3b582a90556)))) (q (q (ReplayFast.packedGroup 6 0x26ec4e989570016266433d8531009a273c3b78020809b103420a86390a1e1bf40ae40218b1e021c04a89d7001626644dd85310a1207e404389bb00ea102c20a81db139d002e00e898512ae02544eb85c503f2274c04389bb009a01d42c789d50f0625bc00989cd00161d9c3b1876b165202cc48285f700ce26ac6c0840b0042069c49089cf1f2a346c4e840678b0e083408e400b803a26144e9895713aa004c4e6809513ae01d43c1896f009a002c2f785850efe1ee407289d0801702544ab89d513a600744eb80750f0625bc04389bb0b1e26ac2938db91b022dcc482840b0122157404c80b30bee17ec010892100161dfc27989cd13a201ac3039069067d00862ae801d130a019c01089cd0d22119a04cc9d5012a275c03a878312de1e94067402f805e24f204ac78513a21e244b78075009a1e62043c5bf012501f614a815f033a0cb2026c0750b1e00744c2836900fa013412a80950132275c0438957198203c409589cf0c16077a04cc07d073e01b204ac07d06d2024c3d683a312ae02544cc84df014a04044909023139d025603e80930b7e26ec1cf896f0746255c00e898505ba08f42c7888d0a622d0c05180a1081a03246f880ae8127321c4eb4087873205ea03ec1f9197501d664389d703f21cac1314027826a318200eccbb003a009c0fc872b00e32744019c77f13a90076019801d019a275200ec03713a600744e78665190e275c3e380270de60eb444689d50f0625bc038804f1376255c62d82630e521cac0228119018a18ec20e81ab02de051a00ecc87003901be84c8166804f275465d8caf00de1f1c07780271a3e31ca037c06f197501ce1c4816a80df0e34036cc7313a9007600e89d6806b26ec01a8956806700cc02ac9d3006f064c4ea403596522412019ccbb0e6a27540198035139900763b787c7025e01bc02a801c806b31e40748cae806727541d6877f13a200dc4e78027104e1d940c08c7906a22b646cd805b1a01009617b8025164e31e2012c16d013232ea008c075102900160668005004a26ac01789850022248417a82e1120a255c043827500fa08d42c240118022274c0668025135600bc0498984802303340028025135600bc4c28011054900be17882dd05e624844ab8143120900463e180110155009606b84ef000a03341698291004a00cc4e6819f18be0ab44c2806b05ba0bcc4ab8905005e01cc30489bb01a22664069868f0d0a13d44e989cf07c22b2c6d089d080670014019890505e60b8c05c89848067033400280250066255c16e806d130a26640b183511b06384c4e94033819a001401282d3005e00cc4c2800713a600d44cc867703120a92019c0cd000a0094019816306a239244cc8d83139e0fc481289d2804b248417a82f105c224144c281cd12ad001606682d3004a248417a82f1130a0254002405186a231e2012c0cd004a2734028895705ba261462f8c7880a3033401289cd139601444d5853914e622a2012c0cd05a6009432d86770cbe26644e7806d12ae0a3c78581bd0c1a07b2036c2dd05c626140198904804b272c02889ab019a0b4c03682dd05e61e0c4ab890512de0a3c06e86c913a632ec1ce877312060094165858f16ea26ea06ec5390f2a185c1978181063d01b64e58051135614e4066829b130a03743ca861709e2088403640dd819a0b4c36489d3050e31e465d8351071a1f141e94051819a0144055c95705ba0b8c04ac985120a300c06b405180a22664066828f012a274c33d80ab120a038c63940ab819a03745df89cd0302338204ac0cd051e02544c282f30156241204ac0cd01f2025465d40f9819a300c63940e3819a0b4c17982e3130a255c62f8b27070e2c944e68181104e273a028c0cd18f21dfc65d80e313a601444c280bb00660b8c482405185220b4c16e82f312ae24141ce80511205038e65d8c79019a1cd404989850fa20b741798957120a0144027409398f203341698c5f164e024c4e640cd85a624f417482eb05b22614490895718f232ec1c3877318ed02e60c38956816b0d141d7803b08fe1d0a009c6710d92004c30b81f70e2a0b7415980b9184e1d0c1358ca11ca60ebc49e818b016a0ae440b8905012e021205cc6710d92004c30b81f71c221c5416e888d08fe32846da8e53068a056c01d8a6506ea0302009c6c901c61cd433886c90f0625bc4e780130e7e099c21180b905ba0eb430b8caf19761c8c06640138ce21b24009849f0e8609ac3c1870113ae1be44e8803f0de602e44e7896f05ba0eb439a8617019a038e729893c819b1dbc305829b0522062c40b87fd035e0adc1b487c118ce390410881f90fa102e633886c918a6309c24f80138efe1df433882dd0d92371c387817310d6004c1ba881b076a0adc13681ae816b06043c1896f05220eb419780b5135602ac5d540b581c602e204fc665013d01c63b881c480b724144c2805b12ae0b8c148807715b20abc4908e7b0cfe1bcc5e78a6d016901b619789cb130a24f4036888d13560fcc3c184f30206043a036c5390a8e26ac0aa890480c72a544e8402d8d2200b202fc26d04ce19940c0888d019a018c038806d17d624144cc826d124200841308665111a18ec31c81a3083a11ac0f98691060227344ab81dd01f604fc02f8d210e79033662d863b0c7203e40668af51c3506ce3c189d48327076463c4187995e) (q (ReplayFast.packedGroup 6 0x6c64e88f680170da465d8723001600745dc806c803b12245f6400b9976002c4ab8153034606dc49082e1056d00463cc8262801706cc4b7839d006627443918798800f00944ea4003800e024c010801f13aa001c0108003120a024c00e8985002224f40d9896f001634d42a980bd0ece255c174877f039e27440c08fff166a0162010c01d130a0154008893d036625bc04980070ee20ba400589cf0042255c00189050aa62754009877f1d62073c4e689d100d6060401480230f820974054815901b60162011c011127a00844ab801d130a01540058007036625bc04989d5002627341a0877106d20e7c1d08cf50095000e008893d003a26140018edb13a900860d9896f052a008c4ea401180da0044010802d003a2614490805512ae273c7ca89d1038e27540098c991399004603889d50522001c016895700aa002c00e89850026273464c8213002203644198f510e4d004600e89850022008449082f100aa000c0d18b7d0c1609b4277899904062fe4322843f163900b6003800b051e27543bf89d1004606fc65d40238efe27443c1896f0022001c00589cf0efa275c46886f304ba2b6c5a540218042273c00e898500aa002c4ea8023139a004c3c1877d12ae25bc4eb82f911a22fa466a40238006275401089cf000e067c01189990aa21a44149878312de00a450a8e3d07c20fec48281650a822d12014c011000e015400587610ece181c03a85148047067c02a800313aa14f401186b90d7a34944e84023800614f4008805513aa00844e78783005a00bc37a89d10c0e00a4011402f800601544ea801100421cf402e80c4805325bc02a86f30dea27443708ba6804700744c2805500062754002878312de001c0c2819f039213bc44681651ce601ac17c830712ae24140468bc9004604fc0148065019500b626086fd0e7900a6008805513aa1e0c4b7873f0de6098c04e87988047050404b80be8043001c00184ef001604a44cc89d5004227343028bf5151e014a010c0551c26000a008c00700aa002c33e86650cf624840b089ce800f275401080031376149c00e898500aa13bc2ef888d000a373c5b2802312ae001c49e82d502e2075c78e80110c39001e014800300aa001400e89851376149c01189570f0625bc65d8797000e273401085df052200b4490826d19ea1dfc6eb832f13a201ac157818103a6068c0d481a5139e1dbc0a987230816081c2868d81093204940a4402d80060154002801d130a26ec293802312ae1e0c4b78291000e273401081b5060e299c48240299976000c02a801d130a001c4e6800b0cfa199433d8921139e26640238028804732ec65680550042001400e8985000626ec2938b651b9e13bc00585df111a1e0c4b788d104ba0464011893d02e2075c0e88f1c804732b43b9800309de060a010c055000600744c289d500422734003c0070026255a010c02100aa1cd400e87cd13aa0da400580230cca273c014cfff1959008e3088003137600744c28055004200a439a87cd13aa149c00585df0f06008c4b7803f06e6099c124824512ae1d0478288d11ba227443918fe7139e316c31f805d07ee20f426640298246049a011c02100aa1cd400e87cd13aa000c4c289bb06d2002c4468fe70efe27447ff89cf00461ae43ca811b068602d2011c9d5003a261400189bb1fce0f843bf89d10c0e008c5f8893c8047394c7df852a8043275400e898500420cbc19a896f06d21dfc0314021800600744c280551376149c39a800b0bbe22343bf89d11fce328463c879507c2273465d877d019e1ae4303804f01161bcc12e80c312ae273c31c811906e618ec552814902ad000e4ea8021003a26144ea81b312de1dfc4e8802912ae004c4e680030ed61d9464b400393aa00744c28037127a26ac017877f13a200a44ab8013139a181c01689d700162f7c4dd8023139e3ffc1b480028047008c4cc8531003a261401b893d13aa0d044d5802f0cf600a44ab81dd1d62396c01685df111a013419c814909821bf402f8740805327544d58023133219ec3bf89d1036625bc01689d7001600a446889bb0de61c8c51689ce80eb102c0e0403780ea27344ea8021004626644d5802d13ae002c00e898513aa035c00989570052234401b89bb0de608ea03ac9ab01ae098c14880751b620d640448a8880eb181c14889ab00c2066431782af07fe022403740619a8a0ffc5f8402f803a2614174802e805b1df46c289aa804726ac01189cf00c2015400e89570aae01d44eb807d00da00744c282dd0de61bd44e8808713761bfc37e85570bbe1e641b480950146026c042881113aa004c0cd89cd02a200b40968f1d1279025600e8c111309021e00e898505ba002c3b88ae3022a1f040488137168601141cf896e80fb19945c98921003a26142ab89d504c6004c01689cc80eb26144ab82dd0cca02c437d8cc10c720ae404f85071375018601189ab00c2098c4e789cd0b0a3614005877d13ae1dcc3c1896f052a23441ce820b0de61ca403e80679c3e3d2a030c9ab00ce01d43718239045a27544e8878513ae1e0c030896e80eb16144d540678b0a0ff40cb8e8c8047008c64380378016275c4ea878312de23443918262804700744c289571356008c4e689d5002600860c989d2801700dc005809513ae01d44ea878312de0684131400b812a275c446858f010e) (ReplayFast.packedGroup 6 0x3600090070532003423884730d561ab4352832d06563eac1b48073065e3514022839b001f282400080131292003c4b1401394121df40a7894b001f292c150400d8002401c1098a47006206e2005c5730002401c07a80f314020a64109860f1772291c79e84970062045c4fe803d1b0e27ac11b8d690346010c5458c5713e5001e12e8df4800b183c02c400393aa002c3b08019139e005449e8caf001e000c336865f00462482001c00f0e6a32ec005877312ae1dc44dd8003139604440028007130a131400c89cf06721d8400a893d0efe32bc3be8aa5010a010440b883b10d21c3433f86390c76316c5168921004227346da801f0316044c30b800d07e9003e00d8cbb00161dcc4ab87711376000c4e58111000a001c4c284c50032273c19c8065002a24f444689d30fa2199400987bd154a27342c78085175a2edc0bc850902ae1f94482800f021a2df4490401b9976002c3b989570ee226ec00189cb022200140038985098a1d8400c89cf002a24f4657888d0de61c4c33f89d312421994009842318a2316c51689cd029a26640cf869101fa05a2005c019139e31e400a893d052232ec65780050006272c0038985111a002c379871304ba274c3e883a10cca1eec2c781cb087a26ec088832f0f2a108c55b801c801700644e78c79002a24f41488cbb195e001400189cb000e2614005811914da0e844dd811103761ee42c7843d0fa22eb46a28735120a11e460685090bc60b9c20e8957099e0ce4041400b8016009400d8044804b31e465d86dd195d006e2778015127a32bc00d818280472734010c6db1645007e04288510182001c4c28003139614e474d8db519a201ec0a581e2803700644e78cbb195e174400d8efc803332ec6578c79000e000c3b78723003226ac00f8021004a04840f080230fa1009665d8019195e1dbc00a81831279008e00189cb0a7213c41f0860b0266266474d89cd0d022f52010ccbb000e000c4e58019135614e465787230c161dbc63c8a6d074206ec720858f0fa2178c076840b00ba32cc4cc401f997632bc3b78c79002a079449e4015803e001c4c28341000a000c4e580150542394c1118cbb195e1e0c3be888d0de61c8c389825d139e274c08c86c90cca1b3c55b80c50c761fd4042807f102e00e441a818d1c0206a41c2401f995e31e400389851ca61ae4008401d8bc6142424d80e6802b000c4e58539003226aa008c60f174d003636989d4800f275465789d5000e273c006878312de32ec1c68ffe801b275465789d5001a1e0c4b7813b004d003665d89d50f06001c4e7800d1d321cbc1ca85d10eea27544b78a4504ae2e64656400d800627542ea80490f0625bc1c68010800f275463980070017002c4d54007801a274c0018005000e24f41d689cb111a14e46e480151976098c3bf8b8d09e602ec00f838d031e03fc4dd858f0542131407b8347016d005600189cb0a7200344e98cbb04c613c41c6818f0b1e184a006c003000e24f41d689cb0cca002c4d585391b9200342648c510bc617ac37e86ff023e2e34075400d800e24f400589ab03861dfc4e8801512420034197877d13ae0e3454a400d911a000c4e58665038614e40028dc9007629643198ec30f2a0a84006817707ba031200ac007127a001400189cb001626ac3bf89d100d232ec1c685390392372444680571032063484b82a0801b1bf409e400b801632ba003c9d5000a001c00689cf002a035c00e8c030042248401187711975008e4ab81a9120a2be44dd4021803a00a44e980d7002a1d9400689cf13aa008c4e88081004a01da00ec02913a6035c1898015001a273c4ea8005000e00744ab83ad0006272c4d5802d139a317c49081a919761dc44dd80210cfe322c262802b057900a606b8007003a255c01189d11976007c1c689bb031e037c2c78b6f1209005600a89d301ae00344e789d5000e255c01189d1075a0d4401480d5139a1df4413802d13ae06044d5819500b500b6364882700f21e52014c351052200344e789d5000e007401189d1001626ac279806b055e023c012c181104e273200accbb0046274438d80d6801b008c4e8800d13a61c4465d876f1be61f140a28edf11ad003665d8003003226ac4ea8005000e255c01189d11396005401281a317763ffc2c78035172200344cc4025800e00744ea80191356000c4e5801509e601ac4dd876f0046274439180510c16054c328840b1b023ab40ea858f012200341828fff0116157c77783c103d100563b78003003226ac01189d10c162754002800712ae272c00a89991722163c7ff839717760e540d181e70089008e34f826280430d44148830518060aac28b89aa803f1dc43e2801f1d321c84742401f8f8a1dc474380e0803b000c4e585430a8e041200cc263001732ec00c800b139e006e4ea800506d2183c06b839d071a255c4c29023056e24840d18059030206440854019997600643b2801b139a002c4e7865f13aa035c3cc86f30e2618ec4e988b502f9006600d89cd0016273c32f89d50032183c65d87c10de61c4c31d89d30346209c0c0805918f1006e06b80930c1e0a643cc8213152a318412e832f02123d446d8806f07fe0184317893d030205b472d8e5912ad00660368a9518c204d46d1400b8c1e32ec3b7872300163ffc720801902ea083c10481530ca238b474c801d040e))) (q (ReplayFast.packedGroup 4 0x2a54005800101ae0a6400187811976001439189f304ba0e84004800712c6003616e82d913220d444a44009865e000406b82990012003418e80011976001400187810e4627cc379867f1e9624b40d1817f03020644007c2a11291003600080d719760014422825c8017000406b82991976001412e82131ea1002600080030f0232ec002872313e6035c12e83a112c6001c0008cbb00061e044b18773065e001439189f30e2609e4332825d02321ca4379878f190e04e405380ad0e9224444e385351e96068c6258aa513222adc02081eb104a33d40d640078de61dcc03340058002000c3c080d7197606845dc80110f32258c2458369071a264416e800703720cbc6a28949000a396a003c00101ae1e640008e5c800b0adc0c081a3000900060009007001a03d414c82130c1e001c35b8c670022110c23980731e360ea2003c001200e00341098573148e045c0009007001a03d479e86f3001600c447b877d152a08dc00480070cf20012006c001200e06e40068001200e004c3be801900360004803800d00261df400c832f0532318400a8369001d006600080088027000400c800d200e004c00dc359018d00660068001200e3a5474e4013801a00048038013002b2ee463084731e35004e1978001200e0a64151800f8002401c3078213001d) (q (ReplayFast.packedGroup 2 0x35c12e83a118c2000406b829900061e0465d80050e4609741d0860f000e27ac00b872902622a540d8832f1cc200243b9862f12c606040cc800d001d00260008cbb000a1ca406b80030f021c8c12e83a10c1e001c4f580170362398454a832f0c5e06040b6819905a21a82003c0011976035c002825d0742) (ReplayFast.packedGroup 0 0x41c0008cbb000a)))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok1846902 : (runProg 6 (evenMask 217) (s1846902,get4 s1846902 0) p1846902).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit123444.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H3_R1_H4_R1_H4_R1_H4_R1_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H2_R1.H3 := by
  intro z inj adj a b c d e len hb hc hd sh he
  have ord : Good z := ⟨inj,adj⟩
  have witness := physicalSet len ord sh hb hc hd he
  have cut := (bridgeSet z a b c d e len ord sh hb hc hd he).2
  have m := witness.model cut
  let f := assign z
  dsimp only
  have Z1 := (m.pinC 0 0 (by decide))
  have Z2 := (m.pinC 0 1 (by decide))
  have Z7 := (m.upC 0 0 [1, 32] (by decide))
  have Z16 := (m.upC 0 0 [8, 32] (by decide))
  have Z18 := (m.lowC 0 0 [1, 2, 4, 8, 16, 32] (by decide))
  have Z22 := (m.upC 0 1 [1, 16] (by decide))
  have Z26 := (m.upC 0 1 [2, 16] (by decide))
  have Z31 := (m.upC 0 1 [8, 16] (by decide))
  have Z33 := (m.upC 0 1 [16, 32] (by decide))
  have Z36 := (m.upC 1 0 [0, 3, 5] (by decide))
  have Z40 := (m.upC 1 0 [0, 5, 9] (by decide))
  have Z41 := (m.upC 1 0 [0, 5, 17] (by decide))
  have Z42 := (m.upC 1 0 [0, 5, 33] (by decide))
  have Z89 := (m.upC 2 0 [3, 0, 6] (by decide))
  have Z99 := (m.upC 2 0 [0, 6, 10] (by decide))
  have Z100 := (m.upC 2 0 [0, 6, 18] (by decide))
  have Z101 := (m.upC 2 0 [0, 6, 34] (by decide))
  have Z141 := (m.sepC 3 (by decide))
  have Z161 := (m.upC 3 0 [11, 19, 35] (by decide))
  have Z162 := (m.lowC 3 0 [2, 1, 7, 11, 19] (by decide))
  have Z163 := (m.lowC 3 0 [2, 1, 7, 11, 35] (by decide))
  have Z164 := (m.lowC 3 0 [2, 1, 7, 19, 35] (by decide))
  have Z187 := (m.upC 3 1 [11, 19, 35] (by decide))
  have Z188 := (m.lowC 3 1 [2, 1, 7, 11, 19] (by decide))
  have Z189 := (m.lowC 3 1 [2, 1, 7, 11, 35] (by decide))
  have Z190 := (m.lowC 3 1 [2, 1, 7, 19, 35] (by decide))
  have Z247 := (m.pinC 5 0 (by decide))
  have Z248 := (m.pinC 5 1 (by decide))
  have Z259 := (m.upC 5 0 [1, 21] (by decide))
  have Z261 := (m.upC 5 0 [13, 21] (by decide))
  have Z263 := (m.upC 5 0 [21, 37] (by decide))
  have Z264 := (m.lowC 5 0 [4, 7, 1, 13, 21, 37] (by decide))
  have Z271 := (m.upC 5 1 [7, 13] (by decide))
  have Z272 := (m.upC 5 1 [7, 21] (by decide))
  have Z273 := (m.upC 5 1 [7, 37] (by decide))
  have Z277 := (m.upC 5 1 [13, 21] (by decide))
  have Z278 := (m.upC 5 1 [13, 37] (by decide))
  have Z279 := (m.upC 5 1 [21, 37] (by decide))
  have Z280 := (m.lowC 5 1 [4, 7, 1, 13, 21, 37] (by decide))
  have Z281 := (m.pinC 6 0 (by decide))
  have Z282 := (m.pinC 6 1 (by decide))
  have Z297 := (m.upC 6 0 [22, 38] (by decide))
  have Z298 := (m.lowC 6 0 [7, 4, 2, 14, 22, 38] (by decide))
  have Z301 := (m.upC 6 1 [7, 14] (by decide))
  have Z302 := (m.upC 6 1 [7, 22] (by decide))
  have Z303 := (m.upC 6 1 [7, 38] (by decide))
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
  have Z370 := (m.upC 8 0 [9, 10, 0] (by decide))
  have Z373 := (m.upC 8 0 [9, 12, 0] (by decide))
  have Z379 := (m.upC 8 0 [10, 12, 0] (by decide))
  have Z391 := (m.lowC 8 0 [9, 10, 12, 24, 40] (by decide))
  have Z421 := (m.sepC 9 (by decide))
  have Z424 := (m.upC 9 0 [8, 11, 25] (by decide))
  have Z425 := (m.upC 9 0 [8, 11, 41] (by decide))
  have Z427 := (m.upC 9 0 [8, 13, 25] (by decide))
  have Z428 := (m.upC 9 0 [8, 13, 41] (by decide))
  have Z431 := (m.upC 9 0 [8, 25, 41] (by decide))
  have Z433 := (m.upC 9 0 [11, 13, 25] (by decide))
  have Z434 := (m.upC 9 0 [11, 13, 41] (by decide))
  have Z437 := (m.upC 9 0 [11, 25, 41] (by decide))
  have Z440 := (m.upC 9 0 [13, 25, 41] (by decide))
  have Z442 := (m.lowC 9 0 [8, 11, 13, 1, 25] (by decide))
  have Z443 := (m.lowC 9 0 [8, 11, 13, 1, 41] (by decide))
  have Z459 := (m.upC 9 1 [11, 13, 25] (by decide))
  have Z460 := (m.upC 9 1 [11, 13, 41] (by decide))
  have Z463 := (m.upC 9 1 [11, 25, 41] (by decide))
  have Z466 := (m.upC 9 1 [13, 25, 41] (by decide))
  have Z468 := (m.lowC 9 1 [8, 11, 13, 1, 25] (by decide))
  have Z469 := (m.lowC 9 1 [8, 11, 13, 1, 41] (by decide))
  have Z472 := (m.lowC 9 1 [8, 13, 1, 25, 41] (by decide))
  have Z474 := (m.sepC 10 (by decide))
  have Z477 := (m.upC 10 0 [11, 8, 26] (by decide))
  have Z478 := (m.upC 10 0 [11, 8, 42] (by decide))
  have Z480 := (m.upC 10 0 [11, 14, 26] (by decide))
  have Z481 := (m.upC 10 0 [11, 14, 42] (by decide))
  have Z484 := (m.upC 10 0 [11, 26, 42] (by decide))
  have Z486 := (m.upC 10 0 [8, 14, 26] (by decide))
  have Z487 := (m.upC 10 0 [8, 14, 42] (by decide))
  have Z490 := (m.upC 10 0 [8, 26, 42] (by decide))
  have Z493 := (m.upC 10 0 [14, 26, 42] (by decide))
  have Z495 := (m.lowC 10 0 [11, 8, 14, 2, 26] (by decide))
  have Z506 := (m.upC 10 1 [11, 14, 26] (by decide))
  have Z507 := (m.upC 10 1 [11, 14, 42] (by decide))
  have Z510 := (m.upC 10 1 [11, 26, 42] (by decide))
  have Z519 := (m.upC 10 1 [14, 26, 42] (by decide))
  have Z521 := (m.lowC 10 1 [11, 8, 14, 2, 26] (by decide))
  have Z522 := (m.lowC 10 1 [11, 8, 14, 2, 42] (by decide))
  have Z524 := (m.lowC 10 1 [11, 8, 2, 26, 42] (by decide))
  have Z525 := (m.lowC 10 1 [11, 14, 2, 26, 42] (by decide))
  have Z526 := (m.lowC 10 1 [8, 14, 2, 26, 42] (by decide))
  have Z527 := (m.sepC 11 (by decide))
  have Z528 := (m.upC 11 0 [10, 9, 15] (by decide))
  have Z538 := (m.upC 11 0 [9, 15, 3] (by decide))
  have Z550 := (m.lowC 11 0 [10, 9, 15, 27, 43] (by decide))
  have Z551 := (m.lowC 11 0 [10, 9, 3, 27, 43] (by decide))
  have Z552 := (m.lowC 11 0 [10, 15, 3, 27, 43] (by decide))
  have Z553 := (m.lowC 11 0 [9, 15, 3, 27, 43] (by decide))
  have Z554 := (m.upC 11 1 [10, 9, 15] (by decide))
  have Z555 := (m.upC 11 1 [10, 9, 3] (by decide))
  have Z557 := (m.upC 11 1 [10, 9, 43] (by decide))
  have Z558 := (m.upC 11 1 [10, 15, 3] (by decide))
  have Z560 := (m.upC 11 1 [10, 15, 43] (by decide))
  have Z562 := (m.upC 11 1 [10, 3, 43] (by decide))
  have Z563 := (m.upC 11 1 [10, 27, 43] (by decide))
  have Z564 := (m.upC 11 1 [9, 15, 3] (by decide))
  have Z565 := (m.upC 11 1 [9, 15, 27] (by decide))
  have Z574 := (m.lowC 11 1 [10, 9, 15, 3, 27] (by decide))
  have Z575 := (m.lowC 11 1 [10, 9, 15, 3, 43] (by decide))
  have Z576 := (m.lowC 11 1 [10, 9, 15, 27, 43] (by decide))
  have Z577 := (m.lowC 11 1 [10, 9, 3, 27, 43] (by decide))
  have Z578 := (m.lowC 11 1 [10, 15, 3, 27, 43] (by decide))
  have Z579 := (m.lowC 11 1 [9, 15, 3, 27, 43] (by decide))
  have Z580 := (m.sepC 12 (by decide))
  have Z586 := (m.upC 12 0 [13, 8, 28] (by decide))
  have Z592 := (m.upC 12 0 [14, 8, 28] (by decide))
  have Z601 := (m.lowC 12 0 [13, 14, 8, 4, 28] (by decide))
  have Z602 := (m.lowC 12 0 [13, 14, 8, 4, 44] (by decide))
  have Z609 := (m.upC 12 1 [13, 14, 28] (by decide))
  have Z610 := (m.upC 12 1 [13, 14, 44] (by decide))
  have Z616 := (m.upC 12 1 [13, 28, 44] (by decide))
  have Z622 := (m.upC 12 1 [14, 28, 44] (by decide))
  have Z627 := (m.lowC 12 1 [13, 14, 8, 4, 28] (by decide))
  have Z628 := (m.lowC 12 1 [13, 14, 8, 4, 44] (by decide))
  have Z631 := (m.lowC 12 1 [13, 8, 4, 28, 44] (by decide))
  have Z633 := (m.sepC 13 (by decide))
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
  have Z686 := (m.sepC 14 (by decide))
  have Z691 := (m.upC 14 0 [15, 10, 6] (by decide))
  have Z694 := (m.upC 14 0 [15, 6, 30] (by decide))
  have Z695 := (m.upC 14 0 [15, 6, 46] (by decide))
  have Z697 := (m.upC 14 0 [12, 10, 6] (by decide))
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
  have Z760 := (m.lowC 15 0 [14, 13, 11, 7, 31] (by decide))
  have Z761 := (m.lowC 15 0 [14, 13, 11, 7, 47] (by decide))
  have Z763 := (m.lowC 15 0 [14, 13, 7, 31, 47] (by decide))
  have Z768 := (m.upC 15 1 [14, 13, 31] (by decide))
  have Z771 := (m.upC 15 1 [14, 11, 31] (by decide))
  have Z772 := (m.upC 15 1 [14, 11, 47] (by decide))
  have Z775 := (m.upC 15 1 [14, 31, 47] (by decide))
  have Z777 := (m.upC 15 1 [13, 11, 31] (by decide))
  have Z778 := (m.upC 15 1 [13, 11, 47] (by decide))
  have Z781 := (m.upC 15 1 [13, 31, 47] (by decide))
  have Z784 := (m.upC 15 1 [11, 31, 47] (by decide))
  have Z786 := (m.lowC 15 1 [14, 13, 11, 7, 31] (by decide))
  have Z787 := (m.lowC 15 1 [14, 13, 11, 7, 47] (by decide))
  have Z789 := (m.lowC 15 1 [14, 13, 7, 31, 47] (by decide))
  have Z791 := (m.lowC 15 1 [13, 11, 7, 31, 47] (by decide))
  have Z792 := (m.sepC 16 (by decide))
  have Z821 := (m.upC 16 1 [17, 18, 0] (by decide))
  have Z824 := (m.upC 16 1 [17, 20, 0] (by decide))
  have Z826 := (m.upC 16 1 [17, 24, 0] (by decide))
  have Z828 := (m.upC 16 1 [17, 0, 48] (by decide))
  have Z830 := (m.upC 16 1 [18, 20, 0] (by decide))
  have Z832 := (m.upC 16 1 [18, 24, 0] (by decide))
  have Z834 := (m.upC 16 1 [18, 0, 48] (by decide))
  have Z835 := (m.upC 16 1 [20, 24, 0] (by decide))
  have Z837 := (m.upC 16 1 [20, 0, 48] (by decide))
  have Z840 := (m.lowC 16 1 [17, 18, 20, 24, 48] (by decide))
  have Z845 := (m.sepC 17 (by decide))
  have Z856 := (m.upC 17 0 [19, 21, 25] (by decide))
  have Z858 := (m.upC 17 0 [19, 21, 49] (by decide))
  have Z860 := (m.upC 17 0 [19, 25, 49] (by decide))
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
  have Z898 := (m.sepC 18 (by decide))
  have Z903 := (m.upC 18 0 [19, 22, 26] (by decide))
  have Z905 := (m.upC 18 0 [19, 22, 50] (by decide))
  have Z907 := (m.upC 18 0 [19, 26, 50] (by decide))
  have Z916 := (m.upC 18 0 [22, 26, 50] (by decide))
  have Z919 := (m.lowC 18 0 [19, 16, 22, 26, 2] (by decide))
  have Z921 := (m.lowC 18 0 [19, 16, 22, 2, 50] (by decide))
  have Z924 := (m.lowC 18 0 [16, 22, 26, 2, 50] (by decide))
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
  have Z949 := (m.lowC 18 1 [19, 22, 26, 2, 50] (by decide))
  have Z951 := (m.sepC 19 (by decide))
  have Z952 := (m.upC 19 0 [18, 17, 23] (by decide))
  have Z954 := (m.upC 19 0 [18, 17, 3] (by decide))
  have Z957 := (m.upC 19 0 [18, 23, 3] (by decide))
  have Z963 := (m.upC 19 0 [17, 23, 3] (by decide))
  have Z973 := (m.lowC 19 0 [18, 17, 23, 27, 51] (by decide))
  have Z975 := (m.lowC 19 0 [18, 17, 27, 3, 51] (by decide))
  have Z976 := (m.lowC 19 0 [18, 23, 27, 3, 51] (by decide))
  have Z977 := (m.lowC 19 0 [17, 23, 27, 3, 51] (by decide))
  have Z981 := (m.upC 19 1 [18, 17, 51] (by decide))
  have Z985 := (m.upC 19 1 [18, 27, 3] (by decide))
  have Z986 := (m.upC 19 1 [18, 27, 51] (by decide))
  have Z987 := (m.upC 19 1 [18, 3, 51] (by decide))
  have Z989 := (m.upC 19 1 [17, 23, 3] (by decide))
  have Z990 := (m.upC 19 1 [17, 23, 51] (by decide))
  have Z992 := (m.upC 19 1 [17, 27, 51] (by decide))
  have Z993 := (m.upC 19 1 [17, 3, 51] (by decide))
  have Z994 := (m.upC 19 1 [23, 27, 3] (by decide))
  have Z995 := (m.upC 19 1 [23, 27, 51] (by decide))
  have Z996 := (m.upC 19 1 [23, 3, 51] (by decide))
  have Z997 := (m.upC 19 1 [27, 3, 51] (by decide))
  have Z998 := (m.lowC 19 1 [18, 17, 23, 27, 3] (by decide))
  have Z999 := (m.lowC 19 1 [18, 17, 23, 27, 51] (by decide))
  have Z1000 := (m.lowC 19 1 [18, 17, 23, 3, 51] (by decide))
  have Z1001 := (m.lowC 19 1 [18, 17, 27, 3, 51] (by decide))
  have Z1002 := (m.lowC 19 1 [18, 23, 27, 3, 51] (by decide))
  have Z1003 := (m.lowC 19 1 [17, 23, 27, 3, 51] (by decide))
  have Z1004 := (m.sepC 20 (by decide))
  have Z1031 := (m.upC 20 1 [21, 22, 16] (by decide))
  have Z1032 := (m.upC 20 1 [21, 22, 28] (by decide))
  have Z1034 := (m.upC 20 1 [21, 22, 52] (by decide))
  have Z1035 := (m.upC 20 1 [21, 16, 28] (by decide))
  have Z1037 := (m.upC 20 1 [21, 16, 52] (by decide))
  have Z1039 := (m.upC 20 1 [21, 28, 52] (by decide))
  have Z1041 := (m.upC 20 1 [22, 16, 28] (by decide))
  have Z1043 := (m.upC 20 1 [22, 16, 52] (by decide))
  have Z1045 := (m.upC 20 1 [22, 28, 52] (by decide))
  have Z1048 := (m.upC 20 1 [16, 28, 52] (by decide))
  have Z1054 := (m.lowC 20 1 [21, 22, 28, 4, 52] (by decide))
  have Z1057 := (m.sepC 21 (by decide))
  have Z1060 := (m.upC 21 0 [20, 23, 5] (by decide))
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
  have Z1116 := (m.upC 22 0 [23, 18, 6] (by decide))
  have Z1118 := (m.upC 22 0 [23, 30, 6] (by decide))
  have Z1120 := (m.upC 22 0 [23, 6, 54] (by decide))
  have Z1127 := (m.upC 22 0 [18, 30, 6] (by decide))
  have Z1129 := (m.upC 22 0 [18, 6, 54] (by decide))
  have Z1130 := (m.upC 22 0 [30, 6, 54] (by decide))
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
  have Z1168 := (m.upC 23 0 [22, 19, 31] (by decide))
  have Z1170 := (m.upC 23 0 [22, 19, 55] (by decide))
  have Z1172 := (m.upC 23 0 [22, 31, 55] (by decide))
  have Z1176 := (m.upC 23 0 [21, 19, 55] (by decide))
  have Z1178 := (m.upC 23 0 [21, 31, 55] (by decide))
  have Z1181 := (m.upC 23 0 [19, 31, 55] (by decide))
  have Z1184 := (m.lowC 23 0 [22, 21, 19, 31, 7] (by decide))
  have Z1186 := (m.lowC 23 0 [22, 21, 19, 7, 55] (by decide))
  have Z1187 := (m.lowC 23 0 [22, 21, 31, 7, 55] (by decide))
  have Z1190 := (m.upC 23 1 [22, 21, 19] (by decide))
  have Z1191 := (m.upC 23 1 [22, 21, 31] (by decide))
  have Z1193 := (m.upC 23 1 [22, 21, 55] (by decide))
  have Z1194 := (m.upC 23 1 [22, 19, 31] (by decide))
  have Z1196 := (m.upC 23 1 [22, 19, 55] (by decide))
  have Z1198 := (m.upC 23 1 [22, 31, 55] (by decide))
  have Z1200 := (m.upC 23 1 [21, 19, 31] (by decide))
  have Z1202 := (m.upC 23 1 [21, 19, 55] (by decide))
  have Z1204 := (m.upC 23 1 [21, 31, 55] (by decide))
  have Z1207 := (m.upC 23 1 [19, 31, 55] (by decide))
  have Z1210 := (m.lowC 23 1 [22, 21, 19, 31, 7] (by decide))
  have Z1212 := (m.lowC 23 1 [22, 21, 19, 7, 55] (by decide))
  have Z1214 := (m.lowC 23 1 [22, 19, 31, 7, 55] (by decide))
  have Z1246 := (m.upC 24 1 [25, 26, 56] (by decide))
  have Z1249 := (m.upC 24 1 [25, 28, 56] (by decide))
  have Z1251 := (m.upC 24 1 [25, 16, 56] (by decide))
  have Z1255 := (m.upC 24 1 [26, 28, 56] (by decide))
  have Z1257 := (m.upC 24 1 [26, 16, 56] (by decide))
  have Z1260 := (m.upC 24 1 [28, 16, 56] (by decide))
  have Z1269 := (m.sepC 25 (by decide))
  have Z1280 := (m.upC 25 0 [27, 29, 17] (by decide))
  have Z1286 := (m.upC 25 0 [29, 17, 9] (by decide))
  have Z1291 := (m.lowC 25 0 [24, 27, 29, 17, 57] (by decide))
  have Z1292 := (m.lowC 25 0 [24, 27, 29, 9, 57] (by decide))
  have Z1293 := (m.lowC 25 0 [24, 27, 17, 9, 57] (by decide))
  have Z1294 := (m.lowC 25 0 [24, 29, 17, 9, 57] (by decide))
  have Z1317 := (m.lowC 25 1 [24, 27, 29, 17, 57] (by decide))
  have Z1318 := (m.lowC 25 1 [24, 27, 29, 9, 57] (by decide))
  have Z1319 := (m.lowC 25 1 [24, 27, 17, 9, 57] (by decide))
  have Z1320 := (m.lowC 25 1 [24, 29, 17, 9, 57] (by decide))
  have Z1321 := (m.lowC 25 1 [27, 29, 17, 9, 57] (by decide))
  have Z1322 := (m.sepC 26 (by decide))
  have Z1339 := (m.upC 26 0 [30, 18, 10] (by decide))
  have Z1344 := (m.lowC 26 0 [27, 24, 30, 18, 58] (by decide))
  have Z1345 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1346 := (m.lowC 26 0 [27, 24, 18, 10, 58] (by decide))
  have Z1347 := (m.lowC 26 0 [27, 30, 18, 10, 58] (by decide))
  have Z1348 := (m.lowC 26 0 [24, 30, 18, 10, 58] (by decide))
  have Z1354 := (m.upC 26 1 [27, 30, 10] (by decide))
  have Z1356 := (m.upC 26 1 [27, 18, 10] (by decide))
  have Z1365 := (m.upC 26 1 [30, 18, 10] (by decide))
  have Z1369 := (m.lowC 26 1 [27, 24, 30, 18, 10] (by decide))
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
  have Z1383 := (m.upC 27 0 [26, 19, 11] (by decide))
  have Z1384 := (m.upC 27 0 [26, 19, 59] (by decide))
  have Z1385 := (m.upC 27 0 [26, 11, 59] (by decide))
  have Z1386 := (m.upC 27 0 [25, 31, 19] (by decide))
  have Z1387 := (m.upC 27 0 [25, 31, 11] (by decide))
  have Z1388 := (m.upC 27 0 [25, 31, 59] (by decide))
  have Z1390 := (m.upC 27 0 [25, 19, 59] (by decide))
  have Z1391 := (m.upC 27 0 [25, 11, 59] (by decide))
  have Z1392 := (m.upC 27 0 [31, 19, 11] (by decide))
  have Z1393 := (m.upC 27 0 [31, 19, 59] (by decide))
  have Z1394 := (m.upC 27 0 [31, 11, 59] (by decide))
  have Z1395 := (m.upC 27 0 [19, 11, 59] (by decide))
  have Z1402 := (m.upC 27 1 [26, 25, 31] (by decide))
  have Z1403 := (m.upC 27 1 [26, 25, 19] (by decide))
  have Z1404 := (m.upC 27 1 [26, 25, 11] (by decide))
  have Z1406 := (m.upC 27 1 [26, 31, 19] (by decide))
  have Z1407 := (m.upC 27 1 [26, 31, 11] (by decide))
  have Z1409 := (m.upC 27 1 [26, 19, 11] (by decide))
  have Z1412 := (m.upC 27 1 [25, 31, 19] (by decide))
  have Z1413 := (m.upC 27 1 [25, 31, 11] (by decide))
  have Z1415 := (m.upC 27 1 [25, 19, 11] (by decide))
  have Z1418 := (m.upC 27 1 [31, 19, 11] (by decide))
  have Z1423 := (m.lowC 27 1 [26, 25, 31, 19, 59] (by decide))
  have Z1424 := (m.lowC 27 1 [26, 25, 31, 11, 59] (by decide))
  have Z1425 := (m.lowC 27 1 [26, 25, 19, 11, 59] (by decide))
  have Z1426 := (m.lowC 27 1 [26, 31, 19, 11, 59] (by decide))
  have Z1428 := (m.sepC 28 (by decide))
  have Z1432 := (m.upC 28 0 [29, 30, 60] (by decide))
  have Z1449 := (m.lowC 28 0 [29, 30, 24, 20, 12] (by decide))
  have Z1455 := (m.upC 28 1 [29, 30, 24] (by decide))
  have Z1457 := (m.upC 28 1 [29, 30, 12] (by decide))
  have Z1462 := (m.upC 28 1 [29, 20, 12] (by decide))
  have Z1465 := (m.upC 28 1 [30, 24, 20] (by decide))
  have Z1466 := (m.upC 28 1 [30, 24, 12] (by decide))
  have Z1468 := (m.upC 28 1 [30, 20, 12] (by decide))
  have Z1476 := (m.lowC 28 1 [29, 30, 24, 20, 60] (by decide))
  have Z1477 := (m.lowC 28 1 [29, 30, 24, 12, 60] (by decide))
  have Z1478 := (m.lowC 28 1 [29, 30, 20, 12, 60] (by decide))
  have Z1479 := (m.lowC 28 1 [29, 24, 20, 12, 60] (by decide))
  have Z1480 := (m.lowC 28 1 [30, 24, 20, 12, 60] (by decide))
  have Z1481 := (m.sepC 29 (by decide))
  have Z1482 := (m.upC 29 0 [28, 31, 25] (by decide))
  have Z1483 := (m.upC 29 0 [28, 31, 21] (by decide))
  have Z1485 := (m.upC 29 0 [28, 31, 61] (by decide))
  have Z1486 := (m.upC 29 0 [28, 25, 21] (by decide))
  have Z1487 := (m.upC 29 0 [28, 25, 13] (by decide))
  have Z1488 := (m.upC 29 0 [28, 25, 61] (by decide))
  have Z1492 := (m.upC 29 0 [31, 25, 21] (by decide))
  have Z1493 := (m.upC 29 0 [31, 25, 13] (by decide))
  have Z1494 := (m.upC 29 0 [31, 25, 61] (by decide))
  have Z1496 := (m.upC 29 0 [31, 21, 61] (by decide))
  have Z1497 := (m.upC 29 0 [31, 13, 61] (by decide))
  have Z1499 := (m.upC 29 0 [25, 21, 61] (by decide))
  have Z1500 := (m.upC 29 0 [25, 13, 61] (by decide))
  have Z1502 := (m.lowC 29 0 [28, 31, 25, 21, 13] (by decide))
  have Z1505 := (m.lowC 29 0 [28, 31, 21, 13, 61] (by decide))
  have Z1506 := (m.lowC 29 0 [28, 25, 21, 13, 61] (by decide))
  have Z1508 := (m.upC 29 1 [28, 31, 25] (by decide))
  have Z1509 := (m.upC 29 1 [28, 31, 21] (by decide))
  have Z1510 := (m.upC 29 1 [28, 31, 13] (by decide))
  have Z1512 := (m.upC 29 1 [28, 25, 21] (by decide))
  have Z1513 := (m.upC 29 1 [28, 25, 13] (by decide))
  have Z1518 := (m.upC 29 1 [31, 25, 21] (by decide))
  have Z1519 := (m.upC 29 1 [31, 25, 13] (by decide))
  have Z1529 := (m.lowC 29 1 [28, 31, 25, 21, 61] (by decide))
  have Z1530 := (m.lowC 29 1 [28, 31, 25, 13, 61] (by decide))
  have Z1531 := (m.lowC 29 1 [28, 31, 21, 13, 61] (by decide))
  have Z1532 := (m.lowC 29 1 [28, 25, 21, 13, 61] (by decide))
  have Z1533 := (m.lowC 29 1 [31, 25, 21, 13, 61] (by decide))
  have Z1534 := (m.sepC 30 (by decide))
  have Z1535 := (m.upC 30 0 [31, 28, 26] (by decide))
  have Z1536 := (m.upC 30 0 [31, 28, 22] (by decide))
  have Z1537 := (m.upC 30 0 [31, 28, 14] (by decide))
  have Z1538 := (m.upC 30 0 [31, 28, 62] (by decide))
  have Z1539 := (m.upC 30 0 [31, 26, 22] (by decide))
  have Z1540 := (m.upC 30 0 [31, 26, 14] (by decide))
  have Z1541 := (m.upC 30 0 [31, 26, 62] (by decide))
  have Z1543 := (m.upC 30 0 [31, 22, 62] (by decide))
  have Z1544 := (m.upC 30 0 [31, 14, 62] (by decide))
  have Z1545 := (m.upC 30 0 [28, 26, 22] (by decide))
  have Z1546 := (m.upC 30 0 [28, 26, 14] (by decide))
  have Z1553 := (m.upC 30 0 [26, 14, 62] (by decide))
  have Z1558 := (m.lowC 30 0 [31, 28, 22, 14, 62] (by decide))
  have Z1560 := (m.lowC 30 0 [28, 26, 22, 14, 62] (by decide))
  have Z1561 := (m.upC 30 1 [31, 28, 26] (by decide))
  have Z1562 := (m.upC 30 1 [31, 28, 22] (by decide))
  have Z1563 := (m.upC 30 1 [31, 28, 14] (by decide))
  have Z1564 := (m.upC 30 1 [31, 28, 62] (by decide))
  have Z1565 := (m.upC 30 1 [31, 26, 22] (by decide))
  have Z1566 := (m.upC 30 1 [31, 26, 14] (by decide))
  have Z1567 := (m.upC 30 1 [31, 26, 62] (by decide))
  have Z1569 := (m.upC 30 1 [31, 22, 62] (by decide))
  have Z1570 := (m.upC 30 1 [31, 14, 62] (by decide))
  have Z1571 := (m.upC 30 1 [28, 26, 22] (by decide))
  have Z1572 := (m.upC 30 1 [28, 26, 14] (by decide))
  have Z1573 := (m.upC 30 1 [28, 26, 62] (by decide))
  have Z1575 := (m.upC 30 1 [28, 22, 62] (by decide))
  have Z1576 := (m.upC 30 1 [28, 14, 62] (by decide))
  have Z1578 := (m.upC 30 1 [26, 22, 62] (by decide))
  have Z1579 := (m.upC 30 1 [26, 14, 62] (by decide))
  have Z1581 := (m.lowC 30 1 [31, 28, 26, 22, 14] (by decide))
  have Z1585 := (m.lowC 30 1 [31, 26, 22, 14, 62] (by decide))
  have Z1586 := (m.lowC 30 1 [28, 26, 22, 14, 62] (by decide))
  have Z1587 := (m.sepC 31 (by decide))
  have Z1589 := (m.upC 31 0 [30, 29, 23] (by decide))
  have Z1609 := (m.lowC 31 0 [30, 29, 27, 23, 63] (by decide))
  have Z1610 := (m.lowC 31 0 [30, 29, 27, 15, 63] (by decide))
  have Z1612 := (m.lowC 31 0 [30, 27, 23, 15, 63] (by decide))
  have Z1613 := (m.lowC 31 0 [29, 27, 23, 15, 63] (by decide))
  have Z1617 := (m.upC 31 1 [30, 29, 63] (by decide))
  have Z1619 := (m.upC 31 1 [30, 27, 15] (by decide))
  have Z1620 := (m.upC 31 1 [30, 27, 63] (by decide))
  have Z1622 := (m.upC 31 1 [30, 23, 63] (by decide))
  have Z1623 := (m.upC 31 1 [30, 15, 63] (by decide))
  have Z1626 := (m.upC 31 1 [29, 27, 63] (by decide))
  have Z1627 := (m.upC 31 1 [29, 23, 15] (by decide))
  have Z1628 := (m.upC 31 1 [29, 23, 63] (by decide))
  have Z1629 := (m.upC 31 1 [29, 15, 63] (by decide))
  have Z1631 := (m.upC 31 1 [27, 23, 63] (by decide))
  have Z1632 := (m.upC 31 1 [27, 15, 63] (by decide))
  have Z1633 := (m.upC 31 1 [23, 15, 63] (by decide))
  have Z1634 := (m.lowC 31 1 [30, 29, 27, 23, 15] (by decide))
  have Z1635 := (m.lowC 31 1 [30, 29, 27, 23, 63] (by decide))
  have Z1636 := (m.lowC 31 1 [30, 29, 27, 15, 63] (by decide))
  have Z1637 := (m.lowC 31 1 [30, 29, 23, 15, 63] (by decide))
  have Z1638 := (m.lowC 31 1 [30, 27, 23, 15, 63] (by decide))
  have Z1639 := (m.lowC 31 1 [29, 27, 23, 15, 63] (by decide))
  have Z1644 := (m.upC 32 0 [33, 34, 0] (by decide))
  have Z1661 := (m.lowC 32 0 [33, 34, 36, 40, 48] (by decide))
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
  have Z1715 := (m.lowC 33 0 [32, 35, 37, 41, 1] (by decide))
  have Z1716 := (m.lowC 33 0 [32, 35, 37, 49, 1] (by decide))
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
  have Z1758 := (m.upC 34 0 [32, 38, 50] (by decide))
  have Z1760 := (m.upC 34 0 [32, 42, 50] (by decide))
  have Z1763 := (m.upC 34 0 [38, 42, 50] (by decide))
  have Z1768 := (m.lowC 34 0 [35, 32, 38, 42, 2] (by decide))
  have Z1769 := (m.lowC 34 0 [35, 32, 38, 50, 2] (by decide))
  have Z1772 := (m.lowC 34 0 [32, 38, 42, 50, 2] (by decide))
  have Z1777 := (m.upC 34 1 [35, 38, 42] (by decide))
  have Z1778 := (m.upC 34 1 [35, 38, 50] (by decide))
  have Z1780 := (m.upC 34 1 [35, 42, 50] (by decide))
  have Z1789 := (m.upC 34 1 [38, 42, 50] (by decide))
  have Z1794 := (m.lowC 34 1 [35, 32, 38, 42, 2] (by decide))
  have Z1795 := (m.lowC 34 1 [35, 32, 38, 50, 2] (by decide))
  have Z1796 := (m.lowC 34 1 [35, 32, 42, 50, 2] (by decide))
  have Z1798 := (m.lowC 34 1 [32, 38, 42, 50, 2] (by decide))
  have Z1799 := (m.sepC 35 (by decide))
  have Z1800 := (m.upC 35 0 [34, 33, 39] (by decide))
  have Z1801 := (m.upC 35 0 [34, 33, 43] (by decide))
  have Z1804 := (m.upC 35 0 [34, 39, 43] (by decide))
  have Z1806 := (m.upC 35 0 [34, 39, 3] (by decide))
  have Z1812 := (m.upC 35 0 [33, 39, 3] (by decide))
  have Z1820 := (m.lowC 35 0 [34, 33, 39, 43, 51] (by decide))
  have Z1823 := (m.lowC 35 0 [34, 33, 43, 51, 3] (by decide))
  have Z1824 := (m.lowC 35 0 [34, 39, 43, 51, 3] (by decide))
  have Z1825 := (m.lowC 35 0 [33, 39, 43, 51, 3] (by decide))
  have Z1827 := (m.upC 35 1 [34, 33, 43] (by decide))
  have Z1828 := (m.upC 35 1 [34, 33, 51] (by decide))
  have Z1829 := (m.upC 35 1 [34, 33, 3] (by decide))
  have Z1830 := (m.upC 35 1 [34, 39, 43] (by decide))
  have Z1833 := (m.upC 35 1 [34, 43, 51] (by decide))
  have Z1834 := (m.upC 35 1 [34, 43, 3] (by decide))
  have Z1835 := (m.upC 35 1 [34, 51, 3] (by decide))
  have Z1837 := (m.upC 35 1 [33, 39, 51] (by decide))
  have Z1839 := (m.upC 35 1 [33, 43, 51] (by decide))
  have Z1841 := (m.upC 35 1 [33, 51, 3] (by decide))
  have Z1843 := (m.upC 35 1 [39, 43, 3] (by decide))
  have Z1846 := (m.lowC 35 1 [34, 33, 39, 43, 51] (by decide))
  have Z1847 := (m.lowC 35 1 [34, 33, 39, 43, 3] (by decide))
  have Z1848 := (m.lowC 35 1 [34, 33, 39, 51, 3] (by decide))
  have Z1849 := (m.lowC 35 1 [34, 33, 43, 51, 3] (by decide))
  have Z1850 := (m.lowC 35 1 [34, 39, 43, 51, 3] (by decide))
  have Z1851 := (m.lowC 35 1 [33, 39, 43, 51, 3] (by decide))
  have Z1852 := (m.sepC 36 (by decide))
  have Z1858 := (m.upC 36 0 [37, 32, 52] (by decide))
  have Z1876 := (m.lowC 36 0 [37, 38, 44, 52, 4] (by decide))
  have Z1886 := (m.upC 36 1 [37, 44, 52] (by decide))
  have Z1892 := (m.upC 36 1 [38, 44, 52] (by decide))
  have Z1900 := (m.lowC 36 1 [37, 38, 32, 44, 4] (by decide))
  have Z1901 := (m.lowC 36 1 [37, 38, 32, 52, 4] (by decide))
  have Z1905 := (m.sepC 37 (by decide))
  have Z1909 := (m.upC 37 0 [36, 39, 5] (by decide))
  have Z1912 := (m.upC 37 0 [36, 33, 5] (by decide))
  have Z1918 := (m.upC 37 0 [39, 33, 5] (by decide))
  have Z1921 := (m.upC 37 0 [39, 53, 5] (by decide))
  have Z1924 := (m.upC 37 0 [33, 53, 5] (by decide))
  have Z1935 := (m.upC 37 1 [36, 39, 5] (by decide))
  have Z1938 := (m.upC 37 1 [36, 33, 5] (by decide))
  have Z1940 := (m.upC 37 1 [36, 45, 5] (by decide))
  have Z1941 := (m.upC 37 1 [36, 53, 5] (by decide))
  have Z1944 := (m.upC 37 1 [39, 33, 5] (by decide))
  have Z1946 := (m.upC 37 1 [39, 45, 5] (by decide))
  have Z1947 := (m.upC 37 1 [39, 53, 5] (by decide))
  have Z1949 := (m.upC 37 1 [33, 45, 5] (by decide))
  have Z1950 := (m.upC 37 1 [33, 53, 5] (by decide))
  have Z1951 := (m.upC 37 1 [45, 53, 5] (by decide))
  have Z1958 := (m.sepC 38 (by decide))
  have Z1965 := (m.upC 38 0 [39, 34, 6] (by decide))
  have Z1967 := (m.upC 38 0 [39, 46, 6] (by decide))
  have Z1968 := (m.upC 38 0 [39, 54, 6] (by decide))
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
  have Z2017 := (m.upC 39 0 [38, 35, 55] (by decide))
  have Z2019 := (m.upC 39 0 [38, 47, 55] (by decide))
  have Z2022 := (m.upC 39 0 [37, 35, 47] (by decide))
  have Z2023 := (m.upC 39 0 [37, 35, 55] (by decide))
  have Z2025 := (m.upC 39 0 [37, 47, 55] (by decide))
  have Z2028 := (m.upC 39 0 [35, 47, 55] (by decide))
  have Z2033 := (m.lowC 39 0 [38, 37, 35, 47, 7] (by decide))
  have Z2034 := (m.lowC 39 0 [38, 37, 35, 55, 7] (by decide))
  have Z2038 := (m.upC 39 1 [38, 37, 35] (by decide))
  have Z2040 := (m.upC 39 1 [38, 37, 55] (by decide))
  have Z2042 := (m.upC 39 1 [38, 35, 47] (by decide))
  have Z2043 := (m.upC 39 1 [38, 35, 55] (by decide))
  have Z2045 := (m.upC 39 1 [38, 47, 55] (by decide))
  have Z2048 := (m.upC 39 1 [37, 35, 47] (by decide))
  have Z2049 := (m.upC 39 1 [37, 35, 55] (by decide))
  have Z2054 := (m.upC 39 1 [35, 47, 55] (by decide))
  have Z2059 := (m.lowC 39 1 [38, 37, 35, 47, 7] (by decide))
  have Z2061 := (m.lowC 39 1 [38, 37, 47, 55, 7] (by decide))
  have Z2063 := (m.lowC 39 1 [37, 35, 47, 55, 7] (by decide))
  have Z2093 := (m.upC 40 1 [41, 42, 56] (by decide))
  have Z2096 := (m.upC 40 1 [41, 44, 56] (by decide))
  have Z2102 := (m.upC 40 1 [42, 44, 56] (by decide))
  have Z2112 := (m.lowC 40 1 [41, 42, 44, 32, 8] (by decide))
  have Z2117 := (m.sepC 41 (by decide))
  have Z2138 := (m.lowC 41 0 [40, 43, 45, 33, 57] (by decide))
  have Z2140 := (m.lowC 41 0 [40, 43, 45, 57, 9] (by decide))
  have Z2141 := (m.lowC 41 0 [40, 43, 33, 57, 9] (by decide))
  have Z2142 := (m.lowC 41 0 [40, 45, 33, 57, 9] (by decide))
  have Z2143 := (m.lowC 41 0 [43, 45, 33, 57, 9] (by decide))
  have Z2154 := (m.upC 41 1 [43, 45, 33] (by decide))
  have Z2156 := (m.upC 41 1 [43, 45, 9] (by decide))
  have Z2158 := (m.upC 41 1 [43, 33, 9] (by decide))
  have Z2161 := (m.upC 41 1 [45, 33, 9] (by decide))
  have Z2167 := (m.lowC 41 1 [40, 43, 33, 57, 9] (by decide))
  have Z2170 := (m.sepC 42 (by decide))
  have Z2188 := (m.upC 42 0 [46, 34, 10] (by decide))
  have Z2191 := (m.lowC 42 0 [43, 40, 46, 34, 58] (by decide))
  have Z2193 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
  have Z2194 := (m.lowC 42 0 [43, 40, 34, 58, 10] (by decide))
  have Z2195 := (m.lowC 42 0 [43, 46, 34, 58, 10] (by decide))
  have Z2207 := (m.upC 42 1 [40, 46, 34] (by decide))
  have Z2214 := (m.upC 42 1 [46, 34, 10] (by decide))
  have Z2217 := (m.lowC 42 1 [43, 40, 46, 34, 58] (by decide))
  have Z2218 := (m.lowC 42 1 [43, 40, 46, 34, 10] (by decide))
  have Z2219 := (m.lowC 42 1 [43, 40, 46, 58, 10] (by decide))
  have Z2220 := (m.lowC 42 1 [43, 40, 34, 58, 10] (by decide))
  have Z2221 := (m.lowC 42 1 [43, 46, 34, 58, 10] (by decide))
  have Z2222 := (m.lowC 42 1 [40, 46, 34, 58, 10] (by decide))
  have Z2223 := (m.sepC 43 (by decide))
  have Z2224 := (m.upC 43 0 [42, 41, 47] (by decide))
  have Z2225 := (m.upC 43 0 [42, 41, 35] (by decide))
  have Z2226 := (m.upC 43 0 [42, 41, 59] (by decide))
  have Z2227 := (m.upC 43 0 [42, 41, 11] (by decide))
  have Z2228 := (m.upC 43 0 [42, 47, 35] (by decide))
  have Z2229 := (m.upC 43 0 [42, 47, 59] (by decide))
  have Z2230 := (m.upC 43 0 [42, 47, 11] (by decide))
  have Z2231 := (m.upC 43 0 [42, 35, 59] (by decide))
  have Z2232 := (m.upC 43 0 [42, 35, 11] (by decide))
  have Z2233 := (m.upC 43 0 [42, 59, 11] (by decide))
  have Z2234 := (m.upC 43 0 [41, 47, 35] (by decide))
  have Z2235 := (m.upC 43 0 [41, 47, 59] (by decide))
  have Z2236 := (m.upC 43 0 [41, 47, 11] (by decide))
  have Z2237 := (m.upC 43 0 [41, 35, 59] (by decide))
  have Z2238 := (m.upC 43 0 [41, 35, 11] (by decide))
  have Z2239 := (m.upC 43 0 [41, 59, 11] (by decide))
  have Z2240 := (m.upC 43 0 [47, 35, 59] (by decide))
  have Z2241 := (m.upC 43 0 [47, 35, 11] (by decide))
  have Z2242 := (m.upC 43 0 [47, 59, 11] (by decide))
  have Z2243 := (m.upC 43 0 [35, 59, 11] (by decide))
  have Z2250 := (m.upC 43 1 [42, 41, 47] (by decide))
  have Z2251 := (m.upC 43 1 [42, 41, 35] (by decide))
  have Z2253 := (m.upC 43 1 [42, 41, 11] (by decide))
  have Z2254 := (m.upC 43 1 [42, 47, 35] (by decide))
  have Z2256 := (m.upC 43 1 [42, 47, 11] (by decide))
  have Z2258 := (m.upC 43 1 [42, 35, 11] (by decide))
  have Z2260 := (m.upC 43 1 [41, 47, 35] (by decide))
  have Z2262 := (m.upC 43 1 [41, 47, 11] (by decide))
  have Z2264 := (m.upC 43 1 [41, 35, 11] (by decide))
  have Z2267 := (m.upC 43 1 [47, 35, 11] (by decide))
  have Z2270 := (m.lowC 43 1 [42, 41, 47, 35, 59] (by decide))
  have Z2272 := (m.lowC 43 1 [42, 41, 47, 59, 11] (by decide))
  have Z2275 := (m.lowC 43 1 [41, 47, 35, 59, 11] (by decide))
  have Z2276 := (m.sepC 44 (by decide))
  have Z2298 := (m.lowC 44 0 [45, 46, 40, 36, 12] (by decide))
  have Z2303 := (m.upC 44 1 [45, 46, 40] (by decide))
  have Z2304 := (m.upC 44 1 [45, 46, 36] (by decide))
  have Z2306 := (m.upC 44 1 [45, 46, 12] (by decide))
  have Z2307 := (m.upC 44 1 [45, 40, 36] (by decide))
  have Z2309 := (m.upC 44 1 [45, 40, 12] (by decide))
  have Z2311 := (m.upC 44 1 [45, 36, 12] (by decide))
  have Z2315 := (m.upC 44 1 [46, 40, 12] (by decide))
  have Z2317 := (m.upC 44 1 [46, 36, 12] (by decide))
  have Z2328 := (m.lowC 44 1 [46, 40, 36, 60, 12] (by decide))
  have Z2329 := (m.sepC 45 (by decide))
  have Z2356 := (m.upC 45 1 [44, 47, 41] (by decide))
  have Z2357 := (m.upC 45 1 [44, 47, 37] (by decide))
  have Z2359 := (m.upC 45 1 [44, 47, 13] (by decide))
  have Z2360 := (m.upC 45 1 [44, 41, 37] (by decide))
  have Z2362 := (m.upC 45 1 [44, 41, 13] (by decide))
  have Z2366 := (m.upC 45 1 [47, 41, 37] (by decide))
  have Z2368 := (m.upC 45 1 [47, 41, 13] (by decide))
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
  have Z2399 := (m.upC 46 0 [42, 38, 62] (by decide))
  have Z2401 := (m.upC 46 0 [42, 62, 14] (by decide))
  have Z2404 := (m.lowC 46 0 [47, 44, 42, 38, 14] (by decide))
  have Z2406 := (m.lowC 46 0 [47, 44, 38, 62, 14] (by decide))
  have Z2407 := (m.lowC 46 0 [47, 42, 38, 62, 14] (by decide))
  have Z2408 := (m.lowC 46 0 [44, 42, 38, 62, 14] (by decide))
  have Z2409 := (m.upC 46 1 [47, 44, 42] (by decide))
  have Z2410 := (m.upC 46 1 [47, 44, 38] (by decide))
  have Z2411 := (m.upC 46 1 [47, 44, 62] (by decide))
  have Z2412 := (m.upC 46 1 [47, 44, 14] (by decide))
  have Z2413 := (m.upC 46 1 [47, 42, 38] (by decide))
  have Z2414 := (m.upC 46 1 [47, 42, 62] (by decide))
  have Z2415 := (m.upC 46 1 [47, 42, 14] (by decide))
  have Z2416 := (m.upC 46 1 [47, 38, 62] (by decide))
  have Z2418 := (m.upC 46 1 [47, 62, 14] (by decide))
  have Z2419 := (m.upC 46 1 [44, 42, 38] (by decide))
  have Z2420 := (m.upC 46 1 [44, 42, 62] (by decide))
  have Z2421 := (m.upC 46 1 [44, 42, 14] (by decide))
  have Z2422 := (m.upC 46 1 [44, 38, 62] (by decide))
  have Z2424 := (m.upC 46 1 [44, 62, 14] (by decide))
  have Z2425 := (m.upC 46 1 [42, 38, 62] (by decide))
  have Z2427 := (m.upC 46 1 [42, 62, 14] (by decide))
  have Z2429 := (m.lowC 46 1 [47, 44, 42, 38, 62] (by decide))
  have Z2430 := (m.lowC 46 1 [47, 44, 42, 38, 14] (by decide))
  have Z2431 := (m.lowC 46 1 [47, 44, 42, 62, 14] (by decide))
  have Z2432 := (m.lowC 46 1 [47, 44, 38, 62, 14] (by decide))
  have Z2433 := (m.lowC 46 1 [47, 42, 38, 62, 14] (by decide))
  have Z2435 := (m.sepC 47 (by decide))
  have Z2444 := (m.upC 47 0 [46, 39, 15] (by decide))
  have Z2456 := (m.lowC 47 0 [46, 45, 43, 39, 63] (by decide))
  have Z2458 := (m.lowC 47 0 [46, 45, 43, 63, 15] (by decide))
  have Z2459 := (m.lowC 47 0 [46, 45, 39, 63, 15] (by decide))
  have Z2460 := (m.lowC 47 0 [46, 43, 39, 63, 15] (by decide))
  have Z2461 := (m.lowC 47 0 [45, 43, 39, 63, 15] (by decide))
  have Z2462 := (m.upC 47 1 [46, 45, 43] (by decide))
  have Z2464 := (m.upC 47 1 [46, 45, 63] (by decide))
  have Z2465 := (m.upC 47 1 [46, 45, 15] (by decide))
  have Z2467 := (m.upC 47 1 [46, 43, 63] (by decide))
  have Z2468 := (m.upC 47 1 [46, 43, 15] (by decide))
  have Z2469 := (m.upC 47 1 [46, 39, 63] (by decide))
  have Z2470 := (m.upC 47 1 [46, 39, 15] (by decide))
  have Z2471 := (m.upC 47 1 [46, 63, 15] (by decide))
  have Z2473 := (m.upC 47 1 [45, 43, 63] (by decide))
  have Z2475 := (m.upC 47 1 [45, 39, 63] (by decide))
  have Z2477 := (m.upC 47 1 [45, 63, 15] (by decide))
  have Z2486 := (m.lowC 47 1 [46, 43, 39, 63, 15] (by decide))
  have Z2516 := (m.upC 48 1 [49, 50, 56] (by decide))
  have Z2519 := (m.upC 48 1 [49, 52, 56] (by decide))
  have Z2523 := (m.upC 48 1 [49, 56, 16] (by decide))
  have Z2525 := (m.upC 48 1 [50, 52, 56] (by decide))
  have Z2529 := (m.upC 48 1 [50, 56, 16] (by decide))
  have Z2532 := (m.upC 48 1 [52, 56, 16] (by decide))
  have Z2541 := (m.sepC 49 (by decide))
  have Z2560 := (m.upC 49 0 [53, 33, 17] (by decide))
  have Z2562 := (m.lowC 49 0 [48, 51, 53, 57, 33] (by decide))
  have Z2563 := (m.lowC 49 0 [48, 51, 53, 57, 17] (by decide))
  have Z2565 := (m.lowC 49 0 [48, 51, 57, 33, 17] (by decide))
  have Z2567 := (m.lowC 49 0 [51, 53, 57, 33, 17] (by decide))
  have Z2568 := (m.upC 49 1 [48, 51, 53] (by decide))
  have Z2570 := (m.upC 49 1 [48, 51, 33] (by decide))
  have Z2571 := (m.upC 49 1 [48, 51, 17] (by decide))
  have Z2579 := (m.upC 49 1 [51, 53, 33] (by decide))
  have Z2580 := (m.upC 49 1 [51, 53, 17] (by decide))
  have Z2583 := (m.upC 49 1 [51, 33, 17] (by decide))
  have Z2588 := (m.lowC 49 1 [48, 51, 53, 57, 33] (by decide))
  have Z2589 := (m.lowC 49 1 [48, 51, 53, 57, 17] (by decide))
  have Z2591 := (m.lowC 49 1 [48, 51, 57, 33, 17] (by decide))
  have Z2592 := (m.lowC 49 1 [48, 53, 57, 33, 17] (by decide))
  have Z2593 := (m.lowC 49 1 [51, 53, 57, 33, 17] (by decide))
  have Z2594 := (m.sepC 50 (by decide))
  have Z2604 := (m.upC 50 0 [51, 34, 18] (by decide))
  have Z2613 := (m.upC 50 0 [54, 34, 18] (by decide))
  have Z2615 := (m.lowC 50 0 [51, 48, 54, 58, 34] (by decide))
  have Z2616 := (m.lowC 50 0 [51, 48, 54, 58, 18] (by decide))
  have Z2618 := (m.lowC 50 0 [51, 48, 58, 34, 18] (by decide))
  have Z2619 := (m.lowC 50 0 [51, 54, 58, 34, 18] (by decide))
  have Z2625 := (m.upC 50 1 [51, 54, 58] (by decide))
  have Z2626 := (m.upC 50 1 [51, 54, 34] (by decide))
  have Z2627 := (m.upC 50 1 [51, 54, 18] (by decide))
  have Z2629 := (m.upC 50 1 [51, 58, 18] (by decide))
  have Z2637 := (m.upC 50 1 [54, 58, 34] (by decide))
  have Z2639 := (m.upC 50 1 [54, 34, 18] (by decide))
  have Z2640 := (m.upC 50 1 [58, 34, 18] (by decide))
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
  have Z2651 := (m.upC 51 0 [50, 49, 19] (by decide))
  have Z2652 := (m.upC 51 0 [50, 55, 59] (by decide))
  have Z2653 := (m.upC 51 0 [50, 55, 35] (by decide))
  have Z2654 := (m.upC 51 0 [50, 55, 19] (by decide))
  have Z2655 := (m.upC 51 0 [50, 59, 35] (by decide))
  have Z2656 := (m.upC 51 0 [50, 59, 19] (by decide))
  have Z2657 := (m.upC 51 0 [50, 35, 19] (by decide))
  have Z2658 := (m.upC 51 0 [49, 55, 59] (by decide))
  have Z2659 := (m.upC 51 0 [49, 55, 35] (by decide))
  have Z2660 := (m.upC 51 0 [49, 55, 19] (by decide))
  have Z2661 := (m.upC 51 0 [49, 59, 35] (by decide))
  have Z2662 := (m.upC 51 0 [49, 59, 19] (by decide))
  have Z2664 := (m.upC 51 0 [55, 59, 35] (by decide))
  have Z2665 := (m.upC 51 0 [55, 59, 19] (by decide))
  have Z2667 := (m.upC 51 0 [59, 35, 19] (by decide))
  have Z2674 := (m.upC 51 1 [50, 49, 55] (by decide))
  have Z2676 := (m.upC 51 1 [50, 49, 35] (by decide))
  have Z2677 := (m.upC 51 1 [50, 49, 19] (by decide))
  have Z2679 := (m.upC 51 1 [50, 55, 35] (by decide))
  have Z2680 := (m.upC 51 1 [50, 55, 19] (by decide))
  have Z2683 := (m.upC 51 1 [50, 35, 19] (by decide))
  have Z2685 := (m.upC 51 1 [49, 55, 35] (by decide))
  have Z2686 := (m.upC 51 1 [49, 55, 19] (by decide))
  have Z2689 := (m.upC 51 1 [49, 35, 19] (by decide))
  have Z2692 := (m.upC 51 1 [55, 35, 19] (by decide))
  have Z2694 := (m.lowC 51 1 [50, 49, 55, 59, 35] (by decide))
  have Z2695 := (m.lowC 51 1 [50, 49, 55, 59, 19] (by decide))
  have Z2697 := (m.lowC 51 1 [50, 49, 59, 35, 19] (by decide))
  have Z2698 := (m.lowC 51 1 [50, 55, 59, 35, 19] (by decide))
  have Z2699 := (m.lowC 51 1 [49, 55, 59, 35, 19] (by decide))
  have Z2700 := (m.sepC 52 (by decide))
  have Z2702 := (m.upC 52 0 [53, 54, 60] (by decide))
  have Z2723 := (m.lowC 52 0 [53, 54, 48, 36, 20] (by decide))
  have Z2729 := (m.upC 52 1 [53, 54, 36] (by decide))
  have Z2733 := (m.upC 52 1 [53, 48, 20] (by decide))
  have Z2736 := (m.upC 52 1 [53, 36, 20] (by decide))
  have Z2738 := (m.upC 52 1 [54, 48, 36] (by decide))
  have Z2742 := (m.upC 52 1 [54, 36, 20] (by decide))
  have Z2747 := (m.lowC 52 1 [53, 54, 48, 60, 36] (by decide))
  have Z2748 := (m.lowC 52 1 [53, 54, 48, 60, 20] (by decide))
  have Z2750 := (m.lowC 52 1 [53, 54, 60, 36, 20] (by decide))
  have Z2751 := (m.lowC 52 1 [53, 48, 60, 36, 20] (by decide))
  have Z2752 := (m.lowC 52 1 [54, 48, 60, 36, 20] (by decide))
  have Z2753 := (m.sepC 53 (by decide))
  have Z2754 := (m.upC 53 0 [52, 55, 49] (by decide))
  have Z2755 := (m.upC 53 0 [52, 55, 61] (by decide))
  have Z2756 := (m.upC 53 0 [52, 55, 37] (by decide))
  have Z2757 := (m.upC 53 0 [52, 55, 21] (by decide))
  have Z2758 := (m.upC 53 0 [52, 49, 61] (by decide))
  have Z2759 := (m.upC 53 0 [52, 49, 37] (by decide))
  have Z2760 := (m.upC 53 0 [52, 49, 21] (by decide))
  have Z2764 := (m.upC 53 0 [55, 49, 61] (by decide))
  have Z2765 := (m.upC 53 0 [55, 49, 37] (by decide))
  have Z2766 := (m.upC 53 0 [55, 49, 21] (by decide))
  have Z2767 := (m.upC 53 0 [55, 61, 37] (by decide))
  have Z2768 := (m.upC 53 0 [55, 61, 21] (by decide))
  have Z2770 := (m.upC 53 0 [49, 61, 37] (by decide))
  have Z2771 := (m.upC 53 0 [49, 61, 21] (by decide))
  have Z2776 := (m.lowC 53 0 [52, 55, 49, 37, 21] (by decide))
  have Z2777 := (m.lowC 53 0 [52, 55, 61, 37, 21] (by decide))
  have Z2780 := (m.upC 53 1 [52, 55, 49] (by decide))
  have Z2782 := (m.upC 53 1 [52, 55, 37] (by decide))
  have Z2783 := (m.upC 53 1 [52, 55, 21] (by decide))
  have Z2785 := (m.upC 53 1 [52, 49, 37] (by decide))
  have Z2786 := (m.upC 53 1 [52, 49, 21] (by decide))
  have Z2791 := (m.upC 53 1 [55, 49, 37] (by decide))
  have Z2792 := (m.upC 53 1 [55, 49, 21] (by decide))
  have Z2800 := (m.lowC 53 1 [52, 55, 49, 61, 37] (by decide))
  have Z2801 := (m.lowC 53 1 [52, 55, 49, 61, 21] (by decide))
  have Z2803 := (m.lowC 53 1 [52, 55, 61, 37, 21] (by decide))
  have Z2804 := (m.lowC 53 1 [52, 49, 61, 37, 21] (by decide))
  have Z2805 := (m.lowC 53 1 [55, 49, 61, 37, 21] (by decide))
  have Z2806 := (m.sepC 54 (by decide))
  have Z2807 := (m.upC 54 0 [55, 52, 50] (by decide))
  have Z2808 := (m.upC 54 0 [55, 52, 62] (by decide))
  have Z2809 := (m.upC 54 0 [55, 52, 38] (by decide))
  have Z2811 := (m.upC 54 0 [55, 50, 62] (by decide))
  have Z2812 := (m.upC 54 0 [55, 50, 38] (by decide))
  have Z2813 := (m.upC 54 0 [55, 50, 22] (by decide))
  have Z2814 := (m.upC 54 0 [55, 62, 38] (by decide))
  have Z2817 := (m.upC 54 0 [52, 50, 62] (by decide))
  have Z2818 := (m.upC 54 0 [52, 50, 38] (by decide))
  have Z2819 := (m.upC 54 0 [52, 50, 22] (by decide))
  have Z2823 := (m.upC 54 0 [50, 62, 38] (by decide))
  have Z2824 := (m.upC 54 0 [50, 62, 22] (by decide))
  have Z2830 := (m.lowC 54 0 [55, 52, 62, 38, 22] (by decide))
  have Z2832 := (m.lowC 54 0 [52, 50, 62, 38, 22] (by decide))
  have Z2833 := (m.upC 54 1 [55, 52, 50] (by decide))
  have Z2834 := (m.upC 54 1 [55, 52, 62] (by decide))
  have Z2835 := (m.upC 54 1 [55, 52, 38] (by decide))
  have Z2836 := (m.upC 54 1 [55, 52, 22] (by decide))
  have Z2837 := (m.upC 54 1 [55, 50, 62] (by decide))
  have Z2838 := (m.upC 54 1 [55, 50, 38] (by decide))
  have Z2839 := (m.upC 54 1 [55, 50, 22] (by decide))
  have Z2840 := (m.upC 54 1 [55, 62, 38] (by decide))
  have Z2841 := (m.upC 54 1 [55, 62, 22] (by decide))
  have Z2843 := (m.upC 54 1 [52, 50, 62] (by decide))
  have Z2844 := (m.upC 54 1 [52, 50, 38] (by decide))
  have Z2845 := (m.upC 54 1 [52, 50, 22] (by decide))
  have Z2846 := (m.upC 54 1 [52, 62, 38] (by decide))
  have Z2847 := (m.upC 54 1 [52, 62, 22] (by decide))
  have Z2849 := (m.upC 54 1 [50, 62, 38] (by decide))
  have Z2850 := (m.upC 54 1 [50, 62, 22] (by decide))
  have Z2855 := (m.lowC 54 1 [55, 52, 50, 38, 22] (by decide))
  have Z2857 := (m.lowC 54 1 [55, 50, 62, 38, 22] (by decide))
  have Z2859 := (m.sepC 55 (by decide))
  have Z2862 := (m.upC 55 0 [54, 53, 39] (by decide))
  have Z2863 := (m.upC 55 0 [54, 53, 23] (by decide))
  have Z2869 := (m.upC 55 0 [54, 39, 23] (by decide))
  have Z2880 := (m.lowC 55 0 [54, 53, 51, 63, 39] (by decide))
  have Z2881 := (m.lowC 55 0 [54, 53, 51, 63, 23] (by decide))
  have Z2884 := (m.lowC 55 0 [54, 51, 63, 39, 23] (by decide))
  have Z2885 := (m.lowC 55 0 [53, 51, 63, 39, 23] (by decide))
  have Z2886 := (m.upC 55 1 [54, 53, 51] (by decide))
  have Z2890 := (m.upC 55 1 [54, 51, 63] (by decide))
  have Z2892 := (m.upC 55 1 [54, 51, 23] (by decide))
  have Z2893 := (m.upC 55 1 [54, 63, 39] (by decide))
  have Z2894 := (m.upC 55 1 [54, 63, 23] (by decide))
  have Z2896 := (m.upC 55 1 [53, 51, 63] (by decide))
  have Z2898 := (m.upC 55 1 [53, 51, 23] (by decide))
  have Z2903 := (m.upC 55 1 [51, 63, 23] (by decide))
  have Z2906 := (m.lowC 55 1 [54, 53, 51, 63, 39] (by decide))
  have Z2907 := (m.lowC 55 1 [54, 53, 51, 63, 23] (by decide))
  have Z2908 := (m.lowC 55 1 [54, 53, 51, 39, 23] (by decide))
  have Z2909 := (m.lowC 55 1 [54, 53, 63, 39, 23] (by decide))
  have Z2910 := (m.lowC 55 1 [54, 51, 63, 39, 23] (by decide))
  have Z2911 := (m.lowC 55 1 [53, 51, 63, 39, 23] (by decide))
  have Z2912 := (m.pinC 56 0 (by decide))
  have Z2913 := (m.pinC 56 1 (by decide))
  have Z2923 := (m.upC 56 0 [60, 48] (by decide))
  have Z2924 := (m.upC 56 0 [60, 40] (by decide))
  have Z2925 := (m.upC 56 0 [60, 24] (by decide))
  have Z2936 := (m.upC 56 1 [58, 48] (by decide))
  have Z2937 := (m.upC 56 1 [58, 40] (by decide))
  have Z2938 := (m.upC 56 1 [58, 24] (by decide))
  have Z2942 := (m.upC 56 1 [48, 40] (by decide))
  have Z2943 := (m.upC 56 1 [48, 24] (by decide))
  have Z2944 := (m.upC 56 1 [40, 24] (by decide))
  have Z2945 := (m.lowC 56 1 [57, 58, 60, 48, 40, 24] (by decide))
  have Z3036 := (m.upC 58 1 [56, 62, 50] (by decide))
  have Z3037 := (m.upC 58 1 [56, 62, 42] (by decide))
  have Z3038 := (m.upC 58 1 [56, 62, 26] (by decide))
  have Z3039 := (m.upC 58 1 [56, 50, 42] (by decide))
  have Z3040 := (m.upC 58 1 [56, 50, 26] (by decide))
  have Z3041 := (m.upC 58 1 [56, 42, 26] (by decide))
  have Z3050 := (m.lowC 58 1 [59, 62, 50, 42, 26] (by decide))
  have Z3052 := (m.sepC 59 (by decide))
  have Z3106 := (m.upC 60 0 [61, 62, 56] (by decide))
  have Z3110 := (m.upC 60 0 [61, 56, 52] (by decide))
  have Z3111 := (m.upC 60 0 [61, 56, 44] (by decide))
  have Z3112 := (m.upC 60 0 [61, 56, 28] (by decide))
  have Z3116 := (m.upC 60 0 [62, 56, 52] (by decide))
  have Z3117 := (m.upC 60 0 [62, 56, 44] (by decide))
  have Z3118 := (m.upC 60 0 [62, 56, 28] (by decide))
  have Z3122 := (m.upC 60 0 [56, 52, 44] (by decide))
  have Z3123 := (m.upC 60 0 [56, 52, 28] (by decide))
  have Z3124 := (m.upC 60 0 [56, 44, 28] (by decide))
  have Z3129 := (m.lowC 60 0 [61, 62, 52, 44, 28] (by decide))
  have Z3167 := (m.upC 61 0 [60, 53, 29] (by decide))
  have Z3184 := (m.lowC 61 0 [63, 57, 53, 45, 29] (by decide))
  have Z3211 := (m.sepC 62 (by decide))
  have Z3225 := (m.upC 62 0 [60, 54, 46] (by decide))
  have Z3226 := (m.upC 62 0 [60, 54, 30] (by decide))
  have Z3227 := (m.upC 62 0 [60, 46, 30] (by decide))
  have Z3231 := (m.upC 62 0 [54, 46, 30] (by decide))
  have Z3236 := (m.lowC 62 0 [63, 58, 54, 46, 30] (by decide))
  have Z3242 := (m.upC 62 1 [63, 58, 54] (by decide))
  have Z3243 := (m.upC 62 1 [63, 58, 46] (by decide))
  have Z3244 := (m.upC 62 1 [63, 58, 30] (by decide))
  have Z3245 := (m.upC 62 1 [63, 54, 46] (by decide))
  have Z3246 := (m.upC 62 1 [63, 54, 30] (by decide))
  have Z3247 := (m.upC 62 1 [63, 46, 30] (by decide))
  have Z3254 := (m.upC 62 1 [58, 54, 46] (by decide))
  have Z3255 := (m.upC 62 1 [58, 54, 30] (by decide))
  have Z3256 := (m.upC 62 1 [58, 46, 30] (by decide))
  have Z3257 := (m.upC 62 1 [54, 46, 30] (by decide))
  have Z3258 := (m.lowC 62 1 [63, 60, 58, 54, 46] (by decide))
  have Z3259 := (m.lowC 62 1 [63, 60, 58, 54, 30] (by decide))
  have Z3260 := (m.lowC 62 1 [63, 60, 58, 46, 30] (by decide))
  have Z3261 := (m.lowC 62 1 [63, 60, 54, 46, 30] (by decide))
  have Z3262 := (m.lowC 62 1 [63, 58, 54, 46, 30] (by decide))
  have Z3263 := (m.lowC 62 1 [60, 58, 54, 46, 30] (by decide))
  have Z3298 := (m.upC 63 1 [62, 55, 47] (by decide))
  have Z3299 := (m.upC 63 1 [62, 55, 31] (by decide))
  have Z3300 := (m.upC 63 1 [62, 47, 31] (by decide))
  have Z3310 := (m.upC 63 1 [55, 47, 31] (by decide))
  have Z3311 := (m.lowC 63 1 [62, 61, 59, 55, 47] (by decide))
  have Z3312 := (m.lowC 63 1 [62, 61, 59, 55, 31] (by decide))
  have Z3313 := (m.lowC 63 1 [62, 61, 59, 47, 31] (by decide))
  have Z3316 := (m.lowC 63 1 [61, 59, 55, 47, 31] (by decide))
  have Z3317 := (m.bitC 0 0 (by decide))
  have Z3318 := (m.conC 0 (by decide))
  have Z3319 := (m.bitC 0 1 (by decide))
  have Z3320 := (m.conC 1 (by decide))
  have Z3321 := (m.bitC 0 2 (by decide))
  have Z3322 := (m.conC 2 (by decide))
  have Z3323 := (m.bitC 0 3 (by decide))
  have Z3327 := (m.bitC 0 5 (by decide))
  have Z3328 := (m.conC 5 (by decide))
  have Z3335 := (m.conC 9 (by decide))
  have Z3337 := (m.conC 10 (by decide))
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
  have Z3401 := (m.bitC 8 0 (by decide))
  have Z3413 := (m.bitC 9 1 (by decide))
  have Z3415 := (m.bitC 9 2 (by decide))
  have Z3417 := (m.bitC 9 3 (by decide))
  have Z3422 := (m.bitC 10 0 (by decide))
  have Z3427 := (m.bitC 10 3 (by decide))
  have Z3437 := (m.bitC 11 4 (by decide))
  have Z3443 := (m.bitC 12 1 (by decide))
  have Z3446 := (m.bitC 12 3 (by decide))
  have Z3469 := (m.bitC 15 0 (by decide))
  have Z3470 := (m.bitC 15 1 (by decide))
  have Z3472 := (m.bitC 15 3 (by decide))
  have Z3488 := (m.bitC 17 0 (by decide))
  have Z3489 := (m.bitC 17 1 (by decide))
  have Z3491 := (m.bitC 17 2 (by decide))
  have Z3495 := (m.bitC 17 4 (by decide))
  have Z3496 := (m.bitC 17 5 (by decide))
  have Z3498 := (m.bitC 18 0 (by decide))
  have Z3500 := (m.bitC 18 1 (by decide))
  have Z3505 := (m.bitC 18 4 (by decide))
  have Z3506 := (m.bitC 18 5 (by decide))
  have Z3512 := (m.bitC 19 3 (by decide))
  have Z3545 := (m.bitC 23 0 (by decide))
  have Z3546 := (m.bitC 23 1 (by decide))
  have Z3550 := (m.bitC 23 4 (by decide))
  have Z3551 := (m.bitC 23 5 (by decide))
  have Z3564 := (m.bitC 25 1 (by decide))
  have Z3572 := (m.bitC 26 0 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3602 := (m.bitC 29 3 (by decide))
  have Z3608 := (m.bitC 30 1 (by decide))
  have Z3610 := (m.bitC 30 3 (by decide))
  have Z3611 := (m.bitC 30 4 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3616 := (m.bitC 31 2 (by decide))
  have Z3621 := (m.bitC 32 0 (by decide))
  have Z3632 := (m.bitC 33 0 (by decide))
  have Z3633 := (m.bitC 33 1 (by decide))
  have Z3635 := (m.bitC 33 2 (by decide))
  have Z3641 := (m.bitC 33 5 (by decide))
  have Z3642 := (m.bitC 34 0 (by decide))
  have Z3644 := (m.bitC 34 1 (by decide))
  have Z3645 := (m.bitC 34 2 (by decide))
  have Z3651 := (m.bitC 34 5 (by decide))
  have Z3656 := (m.bitC 35 3 (by decide))
  have Z3661 := (m.bitC 36 0 (by decide))
  have Z3663 := (m.bitC 36 1 (by decide))
  have Z3670 := (m.bitC 36 5 (by decide))
  have Z3689 := (m.bitC 39 0 (by decide))
  have Z3690 := (m.bitC 39 1 (by decide))
  have Z3696 := (m.bitC 39 5 (by decide))
  have Z3708 := (m.bitC 41 1 (by decide))
  have Z3716 := (m.bitC 42 0 (by decide))
  have Z3733 := (m.bitC 44 0 (by decide))
  have Z3750 := (m.bitC 46 0 (by decide))
  have Z3752 := (m.bitC 46 1 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3757 := (m.bitC 46 5 (by decide))
  have Z3760 := (m.bitC 47 2 (by decide))
  have Z3776 := (m.bitC 49 1 (by decide))
  have Z3784 := (m.bitC 50 0 (by decide))
  have Z3801 := (m.bitC 52 0 (by decide))
  have Z3816 := (m.bitC 53 4 (by decide))
  have Z3817 := (m.bitC 53 5 (by decide))
  have Z3818 := (m.bitC 54 0 (by decide))
  have Z3820 := (m.bitC 54 1 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3824 := (m.bitC 54 4 (by decide))
  have Z3825 := (m.bitC 54 5 (by decide))
  have Z3828 := (m.bitC 55 2 (by decide))
  have Z3854 := (m.conC 2 (by decide))
  have Z3858 := (m.bitC 59 0 (by decide))
  have Z3859 := (m.bitC 59 1 (by decide))
  have Z3860 := (m.bitC 59 2 (by decide))
  have Z3861 := (m.conC 8 (by decide))
  have Z3862 := (m.bitC 59 3 (by decide))
  have Z3863 := (m.bitC 59 4 (by decide))
  have Z3866 := (m.conC 0 (by decide))
  have Z3868 := (m.conC 1 (by decide))
  have Z3872 := (m.bitC 60 5 (by decide))
  have Z3875 := (m.conC 7 (by decide))
  have Z3876 := (m.bitC 61 2 (by decide))
  have Z3881 := (m.conC 6 (by decide))
  have Z3883 := (m.bitC 62 2 (by decide))
  have Z3893 := (m.unitC 4 0 (by decide))
  have Z3894 := (m.unitC 4 1 (by decide))
  have Z3895 := (m.pairC 1 0 2 0 (by decide))
  have Z3899 := (m.pairC 1 0 7 0 (by decide))
  have Z3900 := (m.pairC 1 0 7 1 (by decide))
  have Z3903 := (m.pairC 1 0 11 0 (by decide))
  have Z3905 := (m.pairC 1 0 19 0 (by decide))
  have Z3907 := (m.pairC 1 0 25 0 (by decide))
  have Z3909 := (m.pairC 1 0 26 0 (by decide))
  have Z3911 := (m.pairC 1 0 28 0 (by decide))
  have Z3913 := (m.pairC 1 0 31 0 (by decide))
  have Z3915 := (m.pairC 1 0 35 0 (by decide))
  have Z3917 := (m.pairC 1 0 41 0 (by decide))
  have Z3919 := (m.pairC 1 0 42 0 (by decide))
  have Z3921 := (m.pairC 1 0 44 0 (by decide))
  have Z3923 := (m.pairC 1 0 47 0 (by decide))
  have Z3925 := (m.pairC 1 0 49 0 (by decide))
  have Z3927 := (m.pairC 1 0 50 0 (by decide))
  have Z3929 := (m.pairC 1 0 52 0 (by decide))
  have Z3931 := (m.pairC 1 0 55 0 (by decide))
  have Z3935 := (m.pairC 1 0 61 0 (by decide))
  have Z3937 := (m.pairC 1 0 62 0 (by decide))
  have Z3940 := (m.pairC 2 0 7 1 (by decide))
  have Z3951 := (m.pairC 2 0 28 0 (by decide))
  have Z3957 := (m.pairC 2 0 41 0 (by decide))
  have Z3959 := (m.pairC 2 0 42 0 (by decide))
  have Z3961 := (m.pairC 2 0 44 0 (by decide))
  have Z3965 := (m.pairC 2 0 49 0 (by decide))
  have Z3967 := (m.pairC 2 0 50 0 (by decide))
  have Z3969 := (m.pairC 2 0 52 0 (by decide))
  have Z3971 := (m.pairC 2 0 55 0 (by decide))
  have Z3975 := (m.pairC 2 0 61 0 (by decide))
  have Z3977 := (m.pairC 2 0 62 0 (by decide))
  have Z3979 := (m.pairC 7 0 11 0 (by decide))
  have Z3980 := (m.pairC 7 1 11 0 (by decide))
  have Z3982 := (m.pairC 7 1 19 0 (by decide))
  have Z3983 := (m.pairC 7 0 25 0 (by decide))
  have Z3984 := (m.pairC 7 1 25 0 (by decide))
  have Z3985 := (m.pairC 7 0 26 0 (by decide))
  have Z3986 := (m.pairC 7 1 26 0 (by decide))
  have Z3987 := (m.pairC 7 0 28 0 (by decide))
  have Z3988 := (m.pairC 7 1 28 0 (by decide))
  have Z3989 := (m.pairC 7 0 31 0 (by decide))
  have Z3990 := (m.pairC 7 1 31 0 (by decide))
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
  have Z4011 := (m.pairC 7 0 61 0 (by decide))
  have Z4012 := (m.pairC 7 1 61 0 (by decide))
  have Z4013 := (m.pairC 7 0 62 0 (by decide))
  have Z4014 := (m.pairC 7 1 62 0 (by decide))
  have Z4015 := (m.pairC 11 0 19 0 (by decide))
  have Z4016 := (m.pairC 11 0 25 0 (by decide))
  have Z4017 := (m.pairC 11 0 26 0 (by decide))
  have Z4018 := (m.pairC 11 0 28 0 (by decide))
  have Z4019 := (m.pairC 11 0 31 0 (by decide))
  have Z4020 := (m.pairC 11 0 35 0 (by decide))
  have Z4021 := (m.pairC 11 0 41 0 (by decide))
  have Z4022 := (m.pairC 11 0 42 0 (by decide))
  have Z4023 := (m.pairC 11 0 44 0 (by decide))
  have Z4024 := (m.pairC 11 0 47 0 (by decide))
  have Z4025 := (m.pairC 11 0 49 0 (by decide))
  have Z4026 := (m.pairC 11 0 50 0 (by decide))
  have Z4027 := (m.pairC 11 0 52 0 (by decide))
  have Z4028 := (m.pairC 11 0 55 0 (by decide))
  have Z4030 := (m.pairC 11 0 61 0 (by decide))
  have Z4031 := (m.pairC 11 0 62 0 (by decide))
  have Z4032 := (m.pairC 19 0 25 0 (by decide))
  have Z4033 := (m.pairC 19 0 26 0 (by decide))
  have Z4034 := (m.pairC 19 0 28 0 (by decide))
  have Z4035 := (m.pairC 19 0 31 0 (by decide))
  have Z4037 := (m.pairC 19 0 41 0 (by decide))
  have Z4038 := (m.pairC 19 0 42 0 (by decide))
  have Z4039 := (m.pairC 19 0 44 0 (by decide))
  have Z4040 := (m.pairC 19 0 47 0 (by decide))
  have Z4041 := (m.pairC 19 0 49 0 (by decide))
  have Z4042 := (m.pairC 19 0 50 0 (by decide))
  have Z4043 := (m.pairC 19 0 52 0 (by decide))
  have Z4044 := (m.pairC 19 0 55 0 (by decide))
  have Z4046 := (m.pairC 19 0 61 0 (by decide))
  have Z4047 := (m.pairC 19 0 62 0 (by decide))
  have Z4048 := (m.pairC 25 0 26 0 (by decide))
  have Z4049 := (m.pairC 25 0 28 0 (by decide))
  have Z4050 := (m.pairC 25 0 31 0 (by decide))
  have Z4051 := (m.pairC 25 0 35 0 (by decide))
  have Z4052 := (m.pairC 25 0 41 0 (by decide))
  have Z4053 := (m.pairC 25 0 42 0 (by decide))
  have Z4054 := (m.pairC 25 0 44 0 (by decide))
  have Z4055 := (m.pairC 25 0 47 0 (by decide))
  have Z4056 := (m.pairC 25 0 49 0 (by decide))
  have Z4057 := (m.pairC 25 0 50 0 (by decide))
  have Z4058 := (m.pairC 25 0 52 0 (by decide))
  have Z4059 := (m.pairC 25 0 55 0 (by decide))
  have Z4061 := (m.pairC 25 0 61 0 (by decide))
  have Z4062 := (m.pairC 25 0 62 0 (by decide))
  have Z4063 := (m.pairC 26 0 28 0 (by decide))
  have Z4064 := (m.pairC 26 0 31 0 (by decide))
  have Z4065 := (m.pairC 26 0 35 0 (by decide))
  have Z4066 := (m.pairC 26 0 41 0 (by decide))
  have Z4067 := (m.pairC 26 0 42 0 (by decide))
  have Z4068 := (m.pairC 26 0 44 0 (by decide))
  have Z4069 := (m.pairC 26 0 47 0 (by decide))
  have Z4070 := (m.pairC 26 0 49 0 (by decide))
  have Z4071 := (m.pairC 26 0 50 0 (by decide))
  have Z4072 := (m.pairC 26 0 52 0 (by decide))
  have Z4073 := (m.pairC 26 0 55 0 (by decide))
  have Z4075 := (m.pairC 26 0 61 0 (by decide))
  have Z4076 := (m.pairC 26 0 62 0 (by decide))
  have Z4077 := (m.pairC 28 0 31 0 (by decide))
  have Z4078 := (m.pairC 28 0 35 0 (by decide))
  have Z4079 := (m.pairC 28 0 41 0 (by decide))
  have Z4080 := (m.pairC 28 0 42 0 (by decide))
  have Z4081 := (m.pairC 28 0 44 0 (by decide))
  have Z4082 := (m.pairC 28 0 47 0 (by decide))
  have Z4083 := (m.pairC 28 0 49 0 (by decide))
  have Z4084 := (m.pairC 28 0 50 0 (by decide))
  have Z4085 := (m.pairC 28 0 52 0 (by decide))
  have Z4086 := (m.pairC 28 0 55 0 (by decide))
  have Z4088 := (m.pairC 28 0 61 0 (by decide))
  have Z4089 := (m.pairC 28 0 62 0 (by decide))
  have Z4090 := (m.pairC 31 0 35 0 (by decide))
  have Z4091 := (m.pairC 31 0 41 0 (by decide))
  have Z4092 := (m.pairC 31 0 42 0 (by decide))
  have Z4093 := (m.pairC 31 0 44 0 (by decide))
  have Z4094 := (m.pairC 31 0 47 0 (by decide))
  have Z4095 := (m.pairC 31 0 49 0 (by decide))
  have Z4096 := (m.pairC 31 0 50 0 (by decide))
  have Z4097 := (m.pairC 31 0 52 0 (by decide))
  have Z4098 := (m.pairC 31 0 55 0 (by decide))
  have Z4100 := (m.pairC 31 0 61 0 (by decide))
  have Z4101 := (m.pairC 31 0 62 0 (by decide))
  have Z4102 := (m.pairC 35 0 41 0 (by decide))
  have Z4103 := (m.pairC 35 0 42 0 (by decide))
  have Z4104 := (m.pairC 35 0 44 0 (by decide))
  have Z4105 := (m.pairC 35 0 47 0 (by decide))
  have Z4106 := (m.pairC 35 0 49 0 (by decide))
  have Z4107 := (m.pairC 35 0 50 0 (by decide))
  have Z4108 := (m.pairC 35 0 52 0 (by decide))
  have Z4109 := (m.pairC 35 0 55 0 (by decide))
  have Z4111 := (m.pairC 35 0 61 0 (by decide))
  have Z4112 := (m.pairC 35 0 62 0 (by decide))
  have Z4113 := (m.pairC 41 0 42 0 (by decide))
  have Z4114 := (m.pairC 41 0 44 0 (by decide))
  have Z4115 := (m.pairC 41 0 47 0 (by decide))
  have Z4116 := (m.pairC 41 0 49 0 (by decide))
  have Z4117 := (m.pairC 41 0 50 0 (by decide))
  have Z4118 := (m.pairC 41 0 52 0 (by decide))
  have Z4119 := (m.pairC 41 0 55 0 (by decide))
  have Z4121 := (m.pairC 41 0 61 0 (by decide))
  have Z4122 := (m.pairC 41 0 62 0 (by decide))
  have Z4123 := (m.pairC 42 0 44 0 (by decide))
  have Z4124 := (m.pairC 42 0 47 0 (by decide))
  have Z4125 := (m.pairC 42 0 49 0 (by decide))
  have Z4126 := (m.pairC 42 0 50 0 (by decide))
  have Z4127 := (m.pairC 42 0 52 0 (by decide))
  have Z4128 := (m.pairC 42 0 55 0 (by decide))
  have Z4130 := (m.pairC 42 0 61 0 (by decide))
  have Z4131 := (m.pairC 42 0 62 0 (by decide))
  have Z4132 := (m.pairC 44 0 47 0 (by decide))
  have Z4133 := (m.pairC 44 0 49 0 (by decide))
  have Z4134 := (m.pairC 44 0 50 0 (by decide))
  have Z4135 := (m.pairC 44 0 52 0 (by decide))
  have Z4136 := (m.pairC 44 0 55 0 (by decide))
  have Z4138 := (m.pairC 44 0 61 0 (by decide))
  have Z4139 := (m.pairC 44 0 62 0 (by decide))
  have Z4140 := (m.pairC 47 0 49 0 (by decide))
  have Z4141 := (m.pairC 47 0 50 0 (by decide))
  have Z4142 := (m.pairC 47 0 52 0 (by decide))
  have Z4143 := (m.pairC 47 0 55 0 (by decide))
  have Z4145 := (m.pairC 47 0 61 0 (by decide))
  have Z4146 := (m.pairC 47 0 62 0 (by decide))
  have Z4147 := (m.pairC 49 0 50 0 (by decide))
  have Z4148 := (m.pairC 49 0 52 0 (by decide))
  have Z4149 := (m.pairC 49 0 55 0 (by decide))
  have Z4151 := (m.pairC 49 0 61 0 (by decide))
  have Z4152 := (m.pairC 49 0 62 0 (by decide))
  have Z4153 := (m.pairC 50 0 52 0 (by decide))
  have Z4154 := (m.pairC 50 0 55 0 (by decide))
  have Z4156 := (m.pairC 50 0 61 0 (by decide))
  have Z4157 := (m.pairC 50 0 62 0 (by decide))
  have Z4158 := (m.pairC 52 0 55 0 (by decide))
  have Z4160 := (m.pairC 52 0 61 0 (by decide))
  have Z4161 := (m.pairC 52 0 62 0 (by decide))
  have Z4163 := (m.pairC 55 0 61 0 (by decide))
  have Z4164 := (m.pairC 55 0 62 0 (by decide))
  have Z4167 := (m.pairC 61 0 62 0 (by decide))
  intro h58 h59 h60 h61 h64 h81 h110 h122 h125 h126 h188
  have u58 := negOk (f:=f) (i:=58) (fun eq => h58 ((cell (p:=z) (x:=57) (s:=0) (by decide) (by decide)).mp eq))
  have u59 := negOk (f:=f) (i:=59) (fun eq => h59 ((cell (p:=z) (x:=58) (s:=0) (by decide) (by decide)).mp eq))
  have u60 := posOk (f:=f) (i:=60) ((cell (p:=z) (x:=59) (s:=0) (by decide) (by decide)).mpr h60)
  have u61 := posOk (f:=f) (i:=61) ((cell (p:=z) (x:=60) (s:=0) (by decide) (by decide)).mpr h61)
  have u64 := negOk (f:=f) (i:=64) (fun eq => h64 ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mp eq))
  have u81 := posOk (f:=f) (i:=81) ((cell (p:=z) (x:=16) (s:=1) (by decide) (by decide)).mpr h81)
  have u110 := posOk (f:=f) (i:=110) ((cell (p:=z) (x:=45) (s:=1) (by decide) (by decide)).mpr h110)
  have u122 := negOk (f:=f) (i:=122) (fun eq => h122 ((cell (p:=z) (x:=57) (s:=1) (by decide) (by decide)).mp eq))
  have u125 := negOk (f:=f) (i:=125) (fun eq => h125 ((cell (p:=z) (x:=60) (s:=1) (by decide) (by decide)).mp eq))
  have u126 := negOk (f:=f) (i:=126) (fun eq => h126 ((cell (p:=z) (x:=61) (s:=1) (by decide) (by decide)).mp eq))
  have u188 := posOk (f:=f) (i:=188) ((endpointIff z 59 (by decide)).mpr h188)
  have u1 := Z1
  have u65 := Z2
  have u66 := (R u81 (R u65 Z22 65) 81)
  have u67 := (R u81 (R u65 Z26 65) 81)
  have u73 := (R u81 (R u65 Z31 65) 81)
  have u97 := (R u81 (R u65 Z33 65) 81)
  have u6 := Z247
  have u70 := Z248
  have u7 := Z281
  have u71 := Z282
  have u17 := (R u81 Z792 81)
  have u46 := (R u110 Z2329 110)
  have u57 := Z2912
  have u121 := Z2913
  have u49 := (R u61 (R u57 Z2923 57) 61)
  have u41 := (R u61 (R u57 Z2924 57) 61)
  have u25 := (R u61 (R u57 Z2925 57) 61)
  have u124 := (R u60 Z3052 60)
  have u206 := (R u188 Z3858 188)
  have u208 := (R u188 Z3859 188)
  have u209 := (R u188 Z3860 188)
  have u210 := (R u209 Z3861 209)
  have u212 := (R u188 Z3862 188)
  have u214 := (R u188 Z3863 188)
  have u207 := (R u208 Z3875 208)
  have u190 := (R Z3876 u210 210)
  have u205 := (R u206 Z3881 206)
  have u191 := (R Z3883 u210 210)
  have u5 := Z3893
  have u69 := Z3894
  have u211 := (R u212 Z3335 212)
  have u213 := (R u214 Z3337 214)
  have u137 := (R Z3401 u205 205)
  have u140 := (R Z3437 u213 213)
  have u148 := (R Z3512 u211 211)
  have u154 := (R Z3564 u207 207)
  have u155 := (R Z3572 u205 205)
  have u157 := (R Z3589 u205 205)
  have u160 := (R Z3616 u210 210)
  have u161 := (R Z3621 u205 205)
  have u164 := (R Z3656 u211 211)
  have u170 := (R Z3708 u207 207)
  have u171 := (R Z3716 u205 205)
  have u173 := (R Z3733 u205 205)
  have u176 := (R Z3760 u210 210)
  have u178 := (R Z3776 u207 207)
  have u179 := (R Z3784 u205 205)
  have u181 := (R Z3801 u205 205)
  have u184 := (R Z3828 u210 210)
  have good : Claims4 f s1846902 := ⟨⟨⟨⟨⟨⟨(R u1 Z7 1),Z3390,(R u1 Z7 1),(R u1 Z7 1)⟩,⟨(R u81 Z1031 81),(R Z4167 u126 126),(R u81 Z1031 81),(R u81 Z1031 81)⟩,(R (R Z1741 u66 66) u97 97),(R u110 Z2477 110)⟩,⟨⟨Z443,Z3909,Z443,Z443⟩,Z1200,(R u6 Z1921 6),Z2674⟩,⟨⟨(R u6 Z647 6),Z4021,(R u6 Z647 6),(R u6 Z647 6)⟩,Z1409,(R u110 Z2161 110),Z2814⟩,⟨⟨Z845,Z4091,Z845,Z845⟩,Z1553,(R u110 Z2360 110),(R u61 (R u57 Z3111 57) 61)⟩⟩,⟨⟨⟨Z187,Z3498,Z187,Z187⟩,(R u6 Z1074 6),Z1769,Z2571⟩,⟨⟨Z490,Z3957,Z490,Z490⟩,(R (R (R Z1291 u25 25) u58 58) u154 154),(R u7 Z1976 7),(R u61 Z2702 61)⟩,⟨⟨(R u7 Z697 7),Z4039,(R u7 Z697 7),(R u7 Z697 7)⟩,Z1466,Z2223,Z2841⟩,⟨⟨Z889,Z4108,Z889,Z889⟩,Z1576,Z2392,(R (R (R Z3236 u59 59) u64 64) u191 191)⟩⟩,⟨⟨⟨(R u7 (R Z298 u5 5) 7),Z3641,(R u7 (R Z298 u5 5) 7),(R u7 (R Z298 u5 5) 7)⟩,(R u7 Z1118 7),(R Z1820 u164 164),Z2625⟩,⟨⟨(R Z551 u140 140),Z3987,(R Z551 u140 140),(R Z551 u140 140)⟩,Z1354,Z2017,Z2757⟩,⟨⟨Z745,Z4056,Z745,Z745⟩,Z1494,(R u60 Z2239 60),(R (R Z2884 u64 64) u184 184)⟩,⟨⟨(R u81 Z937 81),Z4126,(R u81 Z937 81),(R u81 Z937 81)⟩,Z1623,Z2415,(R Z3263 u125 125)⟩⟩,⟨⟨⟨(R u71 (R u70 Z345 70) 71),Z3817,(R u71 (R u70 Z345 70) 71),(R u71 (R u70 Z345 70) 71)⟩,Z1163,Z1847,Z2650⟩,⟨⟨Z578,Z4003,Z578,Z578⟩,(R u60 Z1384 60),Z2059,Z2785⟩,⟨⟨Z781,Z4073,Z781,Z781⟩,(R Z1530 u126 126),(R Z2272 u124 124),(R u121 Z2936 121)⟩,⟨⟨Z987,(R Z4145 u126 126),Z987,Z987⟩,Z1693,Z2444,Z3327⟩⟩⟩,⟨⟨⟨⟨(R u6 (R u1 Z40 1) 6),Z3422,(R u6 (R u1 Z40 1) 6),(R u6 (R u1 Z40 1) 6)⟩,(R u81 Z1037 81),(R Z1745 u66 66),(R u121 (R u81 Z2523 81) 121)⟩,⟨⟨Z466,Z3917,Z466,Z466⟩,Z1210,(R u110 (R u70 Z1940 70) 110),Z2680⟩,⟨⟨(R u70 Z667 70),Z4025,(R u70 Z667 70),(R u70 Z667 70)⟩,Z1418,(R (R (R Z2191 u41 41) u59 59) u171 171),Z2823⟩,⟨⟨Z863,Z4095,Z863,Z863⟩,Z1562,(R (R u110 Z2379 110) u126 126),(R u61 (R u57 Z3118 57) 61)⟩⟩,⟨⟨⟨(R u6 Z259 6),Z3545,(R u6 Z259 6),(R u6 Z259 6)⟩,(R u70 Z1089 70),Z1780,(R Z2588 u122 122)⟩,⟨⟨Z507,Z3967,Z507,Z507⟩,(R Z1317 u122 122),(R u71 Z1991 71),Z2736⟩,⟨⟨(R u71 Z714 71),Z4043,(R u71 Z714 71),(R u71 Z714 71)⟩,(R Z1478 u125 125),Z2227,Z2846⟩,⟨⟨Z907,Z4113,Z907,Z907⟩,Z1585,Z2399,Z3245⟩⟩,⟨⟨⟨(R u71 Z311 71),Z3651,(R u71 Z311 71),(R u71 Z311 71)⟩,(R u7 Z1130 7),Z1827,Z2637⟩,⟨⟨Z555,Z3991,Z555,Z555⟩,Z1370,Z2025,Z2764⟩,⟨⟨Z752,(R Z4061 u126 126),Z752,Z752⟩,Z1500,(R u60 Z2243 60),Z2892⟩,⟨⟨Z951,Z4131,Z951,Z951⟩,Z1629,Z2420,Z3310⟩⟩,⟨⟨⟨(R (R (R Z391 u25 25) u41 41) u137 137),Z3824,(R (R (R Z391 u25 25) u41 41) u137 137),(R (R (R Z391 u25 25) u41 41) u137 137)⟩,Z1176,Z1851,Z2654⟩,⟨⟨Z592,Z4007,Z592,Z592⟩,(R u60 Z1388 60),(R u121 Z2096 121),(R Z2800 u126 126)⟩,⟨⟨Z789,Z4078,Z789,Z789⟩,Z1534,(R u110 Z2303 110),(R u121 Z2943 121)⟩,⟨⟨Z993,Z4149,Z993,Z993⟩,Z1699,(R (R Z2460 u64 64) u176 176),Z3353⟩⟩⟩,⟨⟨⟨⟨(R u7 (R u1 Z99 1) 7),Z3469,(R u7 (R u1 Z99 1) 7),(R u7 (R u1 Z99 1) 7)⟩,Z1045,Z1751,Z2541⟩,⟨⟨Z474,Z3925,Z474,Z474⟩,(R u121 Z1249 121),(R u70 Z1947 70),Z2689⟩,⟨⟨(R u110 (R u70 Z674 70) 110),(R Z4030 u126 126),(R u110 (R u70 Z674 70) 110),(R u110 (R u70 Z674 70) 110)⟩,(R Z1426 u124 124),Z2207,Z2833⟩,⟨⟨(R u81 Z873 81),(R Z4100 u126 126),(R u81 Z873 81),(R u81 Z873 81)⟩,Z1566,Z2383,(R u61 Z3129 61)⟩⟩,⟨⟨⟨(R u70 Z271 70),Z3602,(R u70 Z271 70),(R u70 Z271 70)⟩,(R u70 Z1097 70),(R (R Z1796 u67 67) u97 97),(R Z2593 u122 122)⟩,⟨⟨(R (R Z522 u67 67) u73 73),Z3977,(R (R Z522 u67 67) u73 73),(R (R Z522 u67 67) u73 73)⟩,(R Z1321 u122 122),(R u71 Z1999 71),(R Z2748 u125 125)⟩,⟨⟨(R u71 Z723 71),Z4048,(R u71 Z723 71),(R u71 Z723 71)⟩,Z1482,(R u60 Z2231 60),Z2855⟩,⟨⟨(R Z924 u17 17),Z4117,(R Z924 u17 17),(R Z924 u17 17)⟩,(R (R Z1609 u64 64) u160 160),Z2407,Z3255⟩⟩,⟨⟨⟨Z315,Z3689,Z315,Z315⟩,(R u71 Z1146 71),Z1833,Z2642⟩,⟨⟨Z562,Z3995,Z562,Z562⟩,Z1374,Z2038,Z2768⟩,⟨⟨Z761,Z4065,Z761,Z761⟩,Z1508,Z2254,Z2898⟩,⟨⟨Z963,Z4135,Z963,Z963⟩,Z1634,Z2425,(R (R Z3316 u124 124) u126 126)⟩⟩,⟨⟨⟨Z427,Z3868,Z427,Z427⟩,Z1186,Z1886,(R u60 Z2658 60)⟩,⟨⟨Z610,Z4013,Z610,Z610⟩,(R u60 Z1393 60),(R (R (R (R Z2138 u41 41) u46 46) u58 58) u170 170),(R Z2805 u126 126)⟩,⟨⟨(R u81 (R u65 Z826 65) 81),Z4082,(R u81 (R u65 Z826 65) 81),(R u81 (R u65 Z826 65) 81)⟩,Z1538,(R u110 Z2309 110),(R u121 Z3037 121)⟩,⟨⟨Z997,Z4154,Z997,Z997⟩,Z1707,(R u110 Z2465 110),Z3376⟩⟩⟩,⟨⟨⟨⟨Z161,Z3489,Z161,Z161⟩,(R u6 Z1060 6),Z1758,(R (R (R Z2565 u49 49) u58 58) u178 178)⟩,⟨⟨Z481,(R Z3935 u126 126),Z481,Z481⟩,(R u121 (R u81 Z1260 81) 121),Z1958,(R Z2697 u124 124)⟩,⟨⟨Z686,Z4034,Z686,Z686⟩,Z1455,Z2219,Z2837⟩,⟨⟨(R u81 Z880 81),Z4104,(R u81 Z880 81),(R u81 Z880 81)⟩,Z1571,Z2387,(R u61 Z3225 61)⟩⟩,⟨⟨⟨(R u70 Z278 70),Z3613,(R u70 Z278 70),(R u70 Z278 70)⟩,(R u70 Z1103 70),Z1801,(R (R (R Z2615 u49 49) u59 59) u179 179)⟩,⟨⟨Z527,Z3983,Z527,Z527⟩,(R (R (R Z1345 u25 25) u59 59) u155 155),(R u71 Z2004 71),Z2753⟩,⟨⟨(R u71 Z730 71),Z4052,(R u71 Z730 71),(R u71 Z730 71)⟩,Z1487,(R u60 Z2235 60),Z2863⟩,⟨⟨Z929,Z4122,Z929,Z929⟩,Z1617,Z2411,(R Z3259 u125 125)⟩⟩,⟨⟨⟨(R u7 (R u6 Z319 6) 7),Z3752,(R u7 (R u6 Z319 6) 7),(R u7 (R u6 Z319 6) 7)⟩,(R u71 Z1153 71),Z1839,Z2646⟩,⟨⟨Z574,Z3999,Z574,Z574⟩,(R u60 Z1379 60),Z2045,Z2777⟩,⟨⟨Z772,Z4069,Z772,Z772⟩,Z1513,Z2262,Z2908⟩,⟨⟨(R Z977 u148 148),Z4140,(R Z977 u148 148),(R Z977 u148 148)⟩,Z1638,Z2431,Z3320⟩⟩,⟨⟨⟨Z434,Z3900,Z434,Z434⟩,Z1193,Z1905,(R u60 Z2662 60)⟩,⟨⟨(R (R Z628 u69 69) u73 73),Z4017,(R (R Z628 u69 69) u73 73),(R (R Z628 u69 69) u73 73)⟩,Z1403,(R (R (R Z2143 u46 46) u58 58) u170 170),Z2809⟩,⟨⟨(R u81 (R u65 Z834 65) 81),Z4086,(R u81 (R u65 Z834 65) 81),(R u81 (R u65 Z834 65) 81)⟩,Z1543,(R Z2328 u125 125),(R u121 Z3041 121)⟩,⟨⟨Z1001,(R Z4160 u126 126),Z1001,Z1001⟩,Z1730,Z2470,Z3384⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z16 1),Z3413,(R u1 Z16 1),(R u1 Z16 1)⟩,Z1032,(R (R Z1742 u66 66) u97 97),Z2486⟩,⟨⟨Z459,Z3911,Z459,Z459⟩,Z1202,(R u6 Z1924 6),Z2676⟩,⟨⟨(R u6 Z650 6),Z4022,(R u6 Z650 6),(R u6 Z650 6)⟩,Z1412,(R Z2167 u122 122),Z2817⟩,⟨⟨Z856,Z4092,Z856,Z856⟩,Z1558,(R u110 Z2362 110),(R u61 (R u57 Z3112 57) 61)⟩⟩,⟨⟨⟨(R (R Z188 u66 66) u67 67),Z3500,(R (R Z188 u66 66) u67 67),(R (R Z188 u66 66) u67 67)⟩,(R u6 Z1076 6),Z1772,Z2579⟩,⟨⟨Z493,Z3959,Z493,Z493⟩,(R (R (R Z1292 u25 25) u58 58) u154 154),(R u7 Z1977 7),(R (R Z2723 u49 49) u181 181)⟩,⟨⟨(R u7 Z703 7),Z4040,(R u7 Z703 7),(R u7 Z703 7)⟩,Z1468,Z2224,Z2843⟩,⟨⟨Z898,Z4109,Z898,Z898⟩,Z1578,Z2393,Z3242⟩⟩,⟨⟨⟨(R u71 Z301 71),Z3642,(R u71 Z301 71),(R u71 Z301 71)⟩,(R u7 Z1120 7),(R Z1823 u164 164),Z2626⟩,⟨⟨(R Z552 u140 140),Z3988,(R Z552 u140 140),(R Z552 u140 140)⟩,Z1356,Z2019,Z2758⟩,⟨⟨Z746,Z4057,Z746,Z746⟩,Z1496,(R u60 Z2240 60),(R (R Z2885 u64 64) u184 184)⟩,⟨⟨(R u81 Z939 81),Z4127,(R u81 Z939 81),(R u81 Z939 81)⟩,Z1626,Z2416,Z3298⟩⟩,⟨⟨⟨(R u1 Z370 1),Z3818,(R u1 Z370 1),(R u1 Z370 1)⟩,Z1168,Z1848,Z2651⟩,⟨⟨Z579,Z4004,Z579,Z579⟩,(R u60 Z1385 60),Z2061,Z2786⟩,⟨⟨Z784,(R Z4075 u126 126),Z784,Z784⟩,(R Z1531 u126 126),(R Z2275 u124 124),(R u121 Z2937 121)⟩,⟨⟨Z989,Z4146,Z989,Z989⟩,Z1695,(R (R (R Z2456 u46 46) u64 64) u176 176),Z3328⟩⟩⟩,⟨⟨⟨⟨(R u6 (R u1 Z41 1) 6),Z3427,(R u6 (R u1 Z41 1) 6),(R u6 (R u1 Z41 1) 6)⟩,Z1039,Z1746,(R u121 Z2525 121)⟩,⟨⟨(R (R Z468 u66 66) u73 73),Z3919,(R (R Z468 u66 66) u73 73),(R (R Z468 u66 66) u73 73)⟩,Z1212,(R u70 Z1941 70),Z2683⟩,⟨⟨(R u110 (R u70 Z668 70) 110),Z4026,(R u110 (R u70 Z668 70) 110),(R u110 (R u70 Z668 70) 110)⟩,(R Z1423 u124 124),(R (R (R Z2193 u41 41) u59 59) u171 171),Z2824⟩,⟨⟨(R Z866 u17 17),Z4096,(R Z866 u17 17),(R Z866 u17 17)⟩,Z1563,(R (R u110 Z2380 110) u126 126),(R u61 (R u57 Z3122 57) 61)⟩⟩,⟨⟨⟨(R u6 Z261 6),Z3546,(R u6 Z261 6),(R u6 Z261 6)⟩,(R u70 Z1091 70),Z1789,(R Z2589 u122 122)⟩,⟨⟨Z510,Z3969,Z510,Z510⟩,(R Z1318 u122 122),(R u71 Z1993 71),Z2738⟩,⟨⟨(R u71 Z717 71),Z4044,(R u71 Z717 71),(R u71 Z717 71)⟩,(R Z1479 u125 125),Z2228,Z2847⟩,⟨⟨Z916,Z4114,Z916,Z916⟩,Z1586,Z2401,Z3246⟩⟩,⟨⟨⟨(R u71 Z312 71),Z3661,(R u71 Z312 71),(R u71 Z312 71)⟩,(R u71 Z1139 71),Z1828,Z2639⟩,⟨⟨Z557,Z3992,Z557,Z557⟩,Z1371,Z2028,Z2765⟩,⟨⟨Z755,Z4062,Z755,Z755⟩,Z1502,Z2250,Z2893⟩,⟨⟨Z952,Z4132,Z952,Z952⟩,Z1631,Z2421,(R (R Z3311 u124 124) u126 126)⟩⟩,⟨⟨⟨Z421,Z3825,Z421,Z421⟩,Z1178,Z1852,(R u60 Z2655 60)⟩,⟨⟨(R Z601 u5 5),Z4008,(R Z601 u5 5),(R Z601 u5 5)⟩,(R u60 Z1390 60),(R u121 Z2102 121),(R Z2801 u126 126)⟩,⟨⟨Z791,Z4079,Z791,Z791⟩,Z1535,(R u110 Z2304 110),(R u121 Z2944 121)⟩,⟨⟨Z994,(R Z4151 u126 126),Z994,Z994⟩,Z1701,(R (R (R Z2461 u46 46) u64 64) u176 176),Z3372⟩⟩⟩,⟨⟨⟨⟨(R u7 (R u1 Z100 1) 7),Z3470,(R u7 (R u1 Z100 1) 7),(R u7 (R u1 Z100 1) 7)⟩,(R u81 Z1048 81),Z1752,Z2560⟩,⟨⟨Z477,Z3927,Z477,Z477⟩,(R u121 (R u81 Z1251 81) 121),(R u110 (R u70 Z1949 70) 110),Z2692⟩,⟨⟨(R u70 Z676 70),Z4031,(R u70 Z676 70),(R u70 Z676 70)⟩,Z1428,Z2214,Z2834⟩,⟨⟨(R u81 Z875 81),Z4101,(R u81 Z875 81),(R u81 Z875 81)⟩,Z1567,Z2384,(R u61 Z3167 61)⟩⟩,⟨⟨⟨(R u70 Z272 70),Z3608,(R u70 Z272 70),(R u70 Z272 70)⟩,(R u70 Z1099 70),(R (R Z1798 u67 67) u97 97),Z2594⟩,⟨⟨(R (R Z524 u67 67) u73 73),Z3979,(R (R Z524 u67 67) u73 73),(R (R Z524 u67 67) u73 73)⟩,Z1322,(R u71 Z2000 71),(R Z2750 u125 125)⟩,⟨⟨(R u71 Z726 71),Z4049,(R u71 Z726 71),(R u71 Z726 71)⟩,Z1483,Z2232,Z2857⟩,⟨⟨(R u81 Z925 81),Z4118,(R u81 Z925 81),(R u81 Z925 81)⟩,(R (R Z1610 u64 64) u160 160),Z2408,Z3256⟩⟩,⟨⟨⟨(R u7 (R u6 Z316 6) 7),Z3690,(R u7 (R u6 Z316 6) 7),(R u7 (R u6 Z316 6) 7)⟩,(R u71 Z1148 71),Z1834,Z2643⟩,⟨⟨Z563,Z3996,Z563,Z563⟩,Z1375,Z2040,Z2770⟩,⟨⟨Z763,Z4066,Z763,Z763⟩,Z1509,Z2256,Z2903⟩,⟨⟨(R Z973 u148 148),Z4136,(R Z973 u148 148),(R Z973 u148 148)⟩,Z1635,Z2427,Z3317⟩⟩,⟨⟨⟨Z428,Z3872,Z428,Z428⟩,Z1187,Z1892,Z2659⟩,⟨⟨Z616,Z4014,Z616,Z616⟩,(R u60 Z1394 60),(R (R (R (R Z2140 u41 41) u46 46) u58 58) u170 170),Z2806⟩,⟨⟨(R u81 (R u65 Z828 65) 81),Z4083,(R u81 (R u65 Z828 65) 81),(R u81 (R u65 Z828 65) 81)⟩,Z1539,(R u110 Z2311 110),(R u121 Z3038 121)⟩,⟨⟨Z998,(R Z4156 u126 126),Z998,Z998⟩,Z1710,Z2467,Z3378⟩⟩⟩,⟨⟨⟨⟨Z162,Z3491,Z162,Z162⟩,(R u6 Z1069 6),Z1760,(R (R Z2567 u58 58) u178 178)⟩,⟨⟨Z484,Z3937,Z484,Z484⟩,Z1269,(R u7 Z1965 7),(R Z2698 u124 124)⟩,⟨⟨(R u7 Z691 7),Z4035,(R u7 Z691 7),(R u7 Z691 7)⟩,Z1457,Z2220,Z2838⟩,⟨⟨Z882,Z4105,Z882,Z882⟩,Z1572,Z2388,(R u61 Z3226 61)⟩⟩,⟨⟨⟨(R u70 Z279 70),Z3632,(R u70 Z279 70),(R u70 Z279 70)⟩,Z1105,Z1804,(R (R (R Z2616 u49 49) u59 59) u179 179)⟩,⟨⟨Z528,Z3984,Z528,Z528⟩,(R (R (R Z1346 u25 25) u59 59) u155 155),Z2005,Z2754⟩,⟨⟨(R u71 Z732 71),Z4053,(R u71 Z732 71),(R u71 Z732 71)⟩,Z1488,Z2236,Z2869⟩,⟨⟨Z931,Z4123,Z931,Z931⟩,Z1619,Z2412,(R Z3260 u125 125)⟩⟩,⟨⟨⟨(R u71 (R u70 Z342 70) 71),Z3756,(R u71 (R u70 Z342 70) 71),(R u71 (R u70 Z342 70) 71)⟩,(R u71 Z1155 71),Z1841,Z2647⟩,⟨⟨Z575,Z4000,Z575,Z575⟩,Z1381,Z2048,Z2780⟩,⟨⟨Z775,Z4070,Z775,Z775⟩,Z1518,Z2264,Z2909⟩,⟨⟨Z981,Z4141,Z981,Z981⟩,Z1639,Z2432,Z3321⟩⟩,⟨⟨⟨Z437,Z3903,Z437,Z437⟩,Z1194,(R u6 Z1909 6),(R u60 Z2664 60)⟩,⟨⟨(R (R Z631 u69 69) u73 73),Z4018,(R (R Z631 u69 69) u73 73),(R (R Z631 u69 69) u73 73)⟩,Z1404,(R u110 Z2154 110),Z2811⟩,⟨⟨(R u81 (R u65 Z835 65) 81),(R Z4088 u126 126),(R u81 (R u65 Z835 65) 81),(R u81 (R u65 Z835 65) 81)⟩,Z1544,(R u110 Z2356 110),(R Z3050 u124 124)⟩,⟨⟨Z1002,Z4161,Z1002,Z1002⟩,Z1731,Z2471,Z3385⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R (R (R u1 Z18 1) u5 5) u17 17),Z3415,(R (R (R u1 Z18 1) u5 5) u17 17),(R (R (R u1 Z18 1) u5 5) u17 17)⟩,Z1034,(R (R Z1743 u66 66) u97 97),(R u121 Z2516 121)⟩,⟨⟨Z460,Z3913,Z460,Z460⟩,Z1204,(R u70 Z1935 70),Z2677⟩,⟨⟨(R u70 Z661 70),Z4023,(R u70 Z661 70),(R u70 Z661 70)⟩,Z1413,Z2170,Z2818⟩,⟨⟨Z858,Z4093,Z858,Z858⟩,Z1560,(R u110 Z2366 110),(R u61 (R u57 Z3116 57) 61)⟩⟩,⟨⟨⟨(R (R Z189 u66 66) u67 67),Z3505,(R (R Z189 u66 66) u67 67),(R (R Z189 u66 66) u67 67)⟩,(R u6 Z1077 6),Z1777,Z2580⟩,⟨⟨Z495,Z3961,Z495,Z495⟩,(R (R (R Z1293 u25 25) u58 58) u154 154),(R u7 Z1978 7),Z2729⟩,⟨⟨(R u7 Z704 7),Z4041,(R u7 Z704 7),(R u7 Z704 7)⟩,(R Z1476 u125 125),Z2225,Z2844⟩,⟨⟨Z903,(R Z4111 u126 126),Z903,Z903⟩,Z1579,Z2394,Z3243⟩⟩,⟨⟨⟨(R u71 Z302 71),Z3644,(R u71 Z302 71),(R u71 Z302 71)⟩,(R u7 Z1127 7),(R Z1824 u164 164),Z2627⟩,⟨⟨(R Z553 u140 140),Z3989,(R Z553 u140 140),(R Z553 u140 140)⟩,Z1365,Z2022,Z2759⟩,⟨⟨Z749,Z4058,Z749,Z749⟩,Z1497,Z2241,Z2886⟩,⟨⟨Z942,Z4128,Z942,Z942⟩,Z1627,Z2418,Z3299⟩⟩,⟨⟨⟨(R u1 Z373 1),Z3820,(R u1 Z373 1),(R u1 Z373 1)⟩,Z1170,Z1849,(R u60 Z2652 60)⟩,⟨⟨Z580,Z4005,Z580,Z580⟩,Z1386,Z2063,Z2791⟩,⟨⟨Z786,Z4076,Z786,Z786⟩,(R Z1532 u126 126),Z2276,(R u121 Z2938 121)⟩,⟨⟨Z990,Z4147,Z990,Z990⟩,Z1696,(R (R (R Z2458 u46 46) u64 64) u176 176),Z3351⟩⟩⟩,⟨⟨⟨⟨(R u6 (R u1 Z42 1) 6),Z3443,(R u6 (R u1 Z42 1) 6),(R u6 (R u1 Z42 1) 6)⟩,(R u81 Z1041 81),Z1748,(R u121 (R u81 Z2529 81) 121)⟩,⟨⟨(R (R Z469 u66 66) u73 73),Z3921,(R (R Z469 u66 66) u73 73),(R (R Z469 u66 66) u73 73)⟩,Z1214,(R u70 Z1944 70),Z2685⟩,⟨⟨(R u70 Z670 70),Z4027,(R u70 Z670 70),(R u70 Z670 70)⟩,(R Z1424 u124 124),(R (R (R Z2194 u41 41) u59 59) u171 171),Z2830⟩,⟨⟨(R Z868 u17 17),Z4097,(R Z868 u17 17),(R Z868 u17 17)⟩,Z1564,(R (R u110 Z2381 110) u126 126),(R u61 (R u57 Z3123 57) 61)⟩⟩,⟨⟨⟨(R u6 Z263 6),Z3550,(R u6 Z263 6),(R u6 Z263 6)⟩,(R u70 Z1093 70),(R (R Z1794 u67 67) u97 97),(R Z2591 u122 122)⟩,⟨⟨Z519,Z3971,Z519,Z519⟩,(R Z1319 u122 122),(R u71 Z1994 71),Z2742⟩,⟨⟨(R u71 Z720 71),(R Z4046 u126 126),(R u71 Z720 71),(R u71 Z720 71)⟩,(R Z1480 u125 125),(R u60 Z2229 60),Z2849⟩,⟨⟨(R Z919 u17 17),Z4115,(R Z919 u17 17),(R Z919 u17 17)⟩,Z1587,Z2404,Z3247⟩⟩,⟨⟨⟨(R u71 Z313 71),Z3663,(R u71 Z313 71),(R u71 Z313 71)⟩,(R u71 Z1142 71),Z1829,Z2640⟩,⟨⟨Z558,Z3993,Z558,Z558⟩,Z1372,Z2033,Z2766⟩,⟨⟨Z758,Z4063,Z758,Z758⟩,Z1505,Z2251,Z2894⟩,⟨⟨Z954,Z4133,Z954,Z954⟩,Z1632,Z2422,(R (R Z3312 u124 124) u126 126)⟩⟩,⟨⟨⟨Z424,Z3854,Z424,Z424⟩,Z1181,Z1858,(R u60 Z2656 60)⟩,⟨⟨(R Z602 u5 5),(R Z4011 u126 126),(R Z602 u5 5),(R Z602 u5 5)⟩,(R u60 Z1391 60),(R (R Z2112 u73 73) u97 97),(R Z2803 u126 126)⟩,⟨⟨(R u81 (R u65 Z821 65) 81),Z4080,(R u81 (R u65 Z821 65) 81),(R u81 (R u65 Z821 65) 81)⟩,Z1536,(R u110 Z2306 110),(R (R (R u121 Z2945 121) u122 122) u125 125)⟩,⟨⟨Z995,Z4152,Z995,Z995⟩,Z1704,(R u110 Z2462 110),Z3373⟩⟩⟩,⟨⟨⟨⟨(R u7 (R u1 Z101 1) 7),Z3472,(R u7 (R u1 Z101 1) 7),(R u7 (R u1 Z101 1) 7)⟩,(R Z1054 u69 69),Z1754,(R (R (R Z2562 u49 49) u58 58) u178 178)⟩,⟨⟨Z478,Z3929,Z478,Z478⟩,(R u121 Z1255 121),(R u70 Z1950 70),(R Z2694 u124 124)⟩,⟨⟨(R u110 (R u70 Z677 70) 110),Z4032,(R u110 (R u70 Z677 70) 110),(R u110 (R u70 Z677 70) 110)⟩,(R u61 Z1432 61),Z2217,Z2835⟩,⟨⟨(R u81 Z876 81),Z4102,(R u81 Z876 81),(R u81 Z876 81)⟩,Z1569,Z2385,(R (R (R (R Z3184 u46 46) u58 58) u64 64) u190 190)⟩⟩,⟨⟨⟨(R u70 Z273 70),Z3610,(R u70 Z273 70),(R u70 Z273 70)⟩,(R u70 Z1100 70),Z1799,Z2604⟩,⟨⟨(R Z525 u67 67),Z3980,(R Z525 u67 67),(R Z525 u67 67)⟩,Z1339,(R u71 Z2002 71),(R Z2751 u125 125)⟩,⟨⟨(R u71 Z727 71),Z4050,(R u71 Z727 71),(R u71 Z727 71)⟩,Z1485,(R u60 Z2233 60),Z2859⟩,⟨⟨(R u81 Z926 81),Z4119,(R u81 Z926 81),(R u81 Z926 81)⟩,(R (R Z1612 u64 64) u160 160),Z2409,Z3257⟩⟩,⟨⟨⟨(R u7 (R u6 Z317 6) 7),Z3696,(R u7 (R u6 Z317 6) 7),(R u7 (R u6 Z317 6) 7)⟩,(R u71 Z1150 71),Z1835,Z2644⟩,⟨⟨Z564,Z3997,Z564,Z564⟩,Z1376,Z2042,Z2771⟩,⟨⟨Z768,Z4067,Z768,Z768⟩,Z1510,Z2258,Z2906⟩,⟨⟨(R Z975 u148 148),(R Z4138 u126 126),(R Z975 u148 148),(R Z975 u148 148)⟩,Z1636,Z2429,Z3318⟩⟩,⟨⟨⟨Z431,Z3895,Z431,Z431⟩,Z1190,(R (R Z1900 u69 69) u97 97),Z2660⟩,⟨⟨Z622,Z4015,Z622,Z622⟩,(R u60 Z1395 60),(R (R (R Z2141 u41 41) u58 58) u170 170),Z2807⟩,⟨⟨(R u81 (R u65 Z830 65) 81),Z4084,(R u81 (R u65 Z830 65) 81),(R u81 (R u65 Z830 65) 81)⟩,Z1540,Z2315,(R u121 Z3039 121)⟩,⟨⟨Z999,Z4157,Z999,Z999⟩,Z1715,Z2468,Z3380⟩⟩⟩,⟨⟨⟨⟨Z163,Z3495,Z163,Z163⟩,(R u6 Z1071 6),Z1763,Z2568⟩,⟨⟨Z486,Z3940,Z486,Z486⟩,Z1280,(R u7 Z1967 7),(R Z2699 u124 124)⟩,⟨⟨(R u7 Z694 7),Z4037,(R u7 Z694 7),(R u7 Z694 7)⟩,Z1462,Z2221,Z2839⟩,⟨⟨Z884,Z4106,Z884,Z884⟩,Z1573,Z2389,(R u61 Z3227 61)⟩⟩,⟨⟨⟨(R u70 (R (R Z280 u66 66) u69 69) 70),Z3633,(R u70 (R (R Z280 u66 66) u69 69) 70),(R u70 (R (R Z280 u66 66) u69 69) 70)⟩,Z1110,Z1806,(R (R (R Z2618 u49 49) u59 59) u179 179)⟩,⟨⟨Z538,Z3985,Z538,Z538⟩,(R (R Z1347 u59 59) u155 155),Z2011,Z2755⟩,⟨⟨Z735,Z4054,Z735,Z735⟩,Z1492,(R u60 Z2237 60),(R (R Z2880 u64 64) u184 184)⟩,⟨⟨Z933,Z4124,Z933,Z933⟩,Z1620,Z2413,(R Z3261 u125 125)⟩⟩,⟨⟨⟨(R u71 (R u70 Z343 70) 71),Z3757,(R u71 (R u70 Z343 70) 71),(R u71 (R u70 Z343 70) 71)⟩,(R u71 Z1156 71),Z1843,Z2648⟩,⟨⟨Z576,Z4001,Z576,Z576⟩,(R u60 Z1382 60),Z2049,Z2782⟩,⟨⟨Z777,Z4071,Z777,Z777⟩,Z1519,Z2267,Z2910⟩,⟨⟨Z985,Z4142,Z985,Z985⟩,(R u1 Z1644 1),Z2433,Z3322⟩⟩,⟨⟨⟨Z440,Z3905,Z440,Z440⟩,Z1196,(R u6 Z1912 6),(R u60 Z2665 60)⟩,⟨⟨Z633,Z4019,Z633,Z633⟩,Z1406,(R u110 Z2156 110),Z2812⟩,⟨⟨(R u81 (R u65 Z837 65) 81),Z4089,(R u81 (R u65 Z837 65) 81),(R u81 (R u65 Z837 65) 81)⟩,Z1545,(R u110 Z2357 110),(R u61 (R u57 Z3106 57) 61)⟩,⟨⟨Z1003,(R Z4163 u126 126),Z1003,Z1003⟩,Z1733,(R u110 Z2473 110),Z3386⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u6 (R u1 Z36 1) 6),Z3417,(R u6 (R u1 Z36 1) 6),(R u6 (R u1 Z36 1) 6)⟩,(R u81 Z1035 81),(R (R Z1744 u66 66) u97 97),(R u121 Z2519 121)⟩,⟨⟨Z463,Z3915,Z463,Z463⟩,Z1207,(R u70 Z1938 70),Z2679⟩,⟨⟨(R u70 Z664 70),Z4024,(R u70 Z664 70),(R u70 Z664 70)⟩,Z1415,Z2188,Z2819⟩,⟨⟨Z860,Z4094,Z860,Z860⟩,Z1561,(R u110 Z2368 110),(R u61 (R u57 Z3117 57) 61)⟩⟩,⟨⟨⟨(R (R Z190 u66 66) u67 67),Z3506,(R (R Z190 u66 66) u67 67),(R (R Z190 u66 66) u67 67)⟩,(R u70 Z1086 70),Z1778,Z2583⟩,⟨⟨Z506,Z3965,Z506,Z506⟩,(R (R (R Z1294 u25 25) u58 58) u154 154),(R u71 Z1988 71),Z2733⟩,⟨⟨(R u7 Z706 7),Z4042,(R u7 Z706 7),(R u7 Z706 7)⟩,(R Z1477 u125 125),(R u60 Z2226 60),Z2845⟩,⟨⟨Z905,Z4112,Z905,Z905⟩,Z1581,Z2395,Z3244⟩⟩,⟨⟨⟨(R u71 Z303 71),Z3645,(R u71 Z303 71),(R u71 Z303 71)⟩,(R u7 Z1129 7),(R Z1825 u164 164),Z2629⟩,⟨⟨Z554,Z3990,Z554,Z554⟩,Z1369,Z2023,Z2760⟩,⟨⟨Z751,Z4059,Z751,Z751⟩,Z1499,(R u60 Z2242 60),Z2890⟩,⟨⟨(R Z949 u67 67),(R Z4130 u126 126),(R Z949 u67 67),(R Z949 u67 67)⟩,Z1628,Z2419,Z3300⟩⟩,⟨⟨⟨(R u1 Z379 1),Z3823,(R u1 Z379 1),(R u1 Z379 1)⟩,Z1172,Z1850,Z2653⟩,⟨⟨Z586,Z4006,Z586,Z586⟩,Z1387,(R u121 Z2093 121),Z2792⟩,⟨⟨Z787,Z4077,Z787,Z787⟩,(R Z1533 u126 126),(R (R (R Z2298 u41 41) u46 46) u173 173),(R u121 Z2942 121)⟩,⟨⟨Z992,Z4148,Z992,Z992⟩,Z1698,(R (R (R Z2459 u46 46) u64 64) u176 176),Z3352⟩⟩⟩,⟨⟨⟨⟨(R u7 (R u1 Z89 1) 7),Z3446,(R u7 (R u1 Z89 1) 7),(R u7 (R u1 Z89 1) 7)⟩,(R u81 Z1043 81),Z1749,(R u121 (R u81 Z2532 81) 121)⟩,⟨⟨(R (R Z472 u66 66) u73 73),Z3923,(R (R Z472 u66 66) u73 73),(R (R Z472 u66 66) u73 73)⟩,(R u121 Z1246 121),(R u110 (R u70 Z1946 70) 110),Z2686⟩,⟨⟨(R u70 Z673 70),Z4028,(R u70 Z673 70),(R u70 Z673 70)⟩,(R Z1425 u124 124),(R (R Z2195 u59 59) u171 171),Z2832⟩,⟨⟨(R u81 Z872 81),Z4098,(R u81 Z872 81),(R u81 Z872 81)⟩,Z1565,Z2382,(R u61 (R u57 Z3124 57) 61)⟩⟩,⟨⟨⟨(R u6 (R Z264 u5 5) 6),Z3551,(R u6 (R Z264 u5 5) 6),(R u6 (R Z264 u5 5) 6)⟩,(R u70 Z1095 70),(R (R Z1795 u67 67) u97 97),(R Z2592 u122 122)⟩,⟨⟨(R (R Z521 u67 67) u73 73),(R Z3975 u126 126),(R (R Z521 u67 67) u73 73),(R (R Z521 u67 67) u73 73)⟩,(R Z1320 u122 122),(R u71 Z1997 71),(R Z2747 u125 125)⟩,⟨⟨(R u71 Z721 71),Z4047,(R u71 Z721 71),(R u71 Z721 71)⟩,Z1481,Z2230,Z2850⟩,⟨⟨(R Z921 u17 17),Z4116,(R Z921 u17 17),(R Z921 u17 17)⟩,Z1589,Z2406,Z3254⟩⟩,⟨⟨⟨(R u71 (R (R Z314 u67 67) u69 69) 71),Z3670,(R u71 (R (R Z314 u67 67) u69 69) 71),(R u71 (R (R Z314 u67 67) u69 69) 71)⟩,(R u71 Z1144 71),Z1830,Z2641⟩,⟨⟨Z560,Z3994,Z560,Z560⟩,Z1373,Z2034,Z2767⟩,⟨⟨Z760,Z4064,Z760,Z760⟩,Z1506,Z2253,Z2896⟩,⟨⟨Z957,Z4134,Z957,Z957⟩,Z1633,Z2424,(R (R Z3313 u124 124) u126 126)⟩⟩,⟨⟨⟨Z425,Z3866,Z425,Z425⟩,Z1184,(R Z1876 u5 5),Z2657⟩,⟨⟨Z609,(R Z4012 u126 126),Z609,Z609⟩,Z1392,Z2117,(R Z2804 u126 126)⟩,⟨⟨(R u81 (R u65 Z824 65) 81),Z4081,(R u81 (R u65 Z824 65) 81),(R u81 (R u65 Z824 65) 81)⟩,Z1537,(R u110 Z2307 110),(R u121 Z3036 121)⟩,⟨⟨Z996,Z4153,Z996,Z996⟩,Z1705,(R u110 Z2464 110),Z3375⟩⟩⟩,⟨⟨⟨⟨Z141,Z3488,Z141,Z141⟩,Z1057,Z1757,(R (R (R Z2563 u49 49) u58 58) u178 178)⟩,⟨⟨Z480,Z3931,Z480,Z480⟩,(R u121 (R u81 Z1257 81) 121),(R u110 (R u70 Z1951 70) 110),(R Z2695 u124 124)⟩,⟨⟨(R u110 (R u70 Z679 70) 110),Z4033,(R u110 (R u70 Z679 70) 110),(R u110 (R u70 Z679 70) 110)⟩,(R (R Z1449 u25 25) u157 157),Z2218,Z2836⟩,⟨⟨(R u81 Z878 81),Z4103,(R u81 Z878 81),(R u81 Z878 81)⟩,Z1570,Z2386,Z3211⟩⟩,⟨⟨⟨(R u70 Z277 70),Z3611,(R u70 Z277 70),(R u70 Z277 70)⟩,(R u70 Z1102 70),Z1800,Z2613⟩,⟨⟨(R (R Z526 u67 67) u73 73),Z3982,(R (R Z526 u67 67) u73 73),(R (R Z526 u67 67) u73 73)⟩,(R (R (R Z1344 u25 25) u59 59) u155 155),(R u71 Z2003 71),(R Z2752 u125 125)⟩,⟨⟨(R u71 Z729 71),Z4051,(R u71 Z729 71),(R u71 Z729 71)⟩,Z1486,Z2234,Z2862⟩,⟨⟨(R u81 Z928 81),(R Z4121 u126 126),(R u81 Z928 81),(R u81 Z928 81)⟩,(R (R Z1613 u64 64) u160 160),Z2410,(R Z3258 u125 125)⟩⟩,⟨⟨⟨(R u7 (R u6 Z318 6) 7),Z3750,(R u7 (R u6 Z318 6) 7),(R u7 (R u6 Z318 6) 7)⟩,(R u71 Z1152 71),Z1837,Z2645⟩,⟨⟨Z565,Z3998,Z565,Z565⟩,Z1378,Z2043,Z2776⟩,⟨⟨Z771,Z4068,Z771,Z771⟩,Z1512,Z2260,Z2907⟩,⟨⟨(R Z976 u148 148),Z4139,(R Z976 u148 148),(R Z976 u148 148)⟩,Z1637,Z2430,Z3319⟩⟩,⟨⟨⟨Z433,Z3899,Z433,Z433⟩,Z1191,(R (R Z1901 u69 69) u97 97),(R u60 Z2661 60)⟩,⟨⟨(R (R Z627 u69 69) u73 73),Z4016,(R (R Z627 u69 69) u73 73),(R (R Z627 u69 69) u73 73)⟩,Z1402,(R (R (R (R Z2142 u41 41) u46 46) u58 58) u170 170),Z2808⟩,⟨⟨(R u81 (R u65 Z832 65) 81),Z4085,(R u81 (R u65 Z832 65) 81),(R u81 (R u65 Z832 65) 81)⟩,Z1541,Z2317,(R u121 Z3040 121)⟩,⟨⟨Z1000,Z4158,Z1000,Z1000⟩,Z1716,Z2469,Z3382⟩⟩⟩,⟨⟨⟨⟨Z164,Z3496,Z164,Z164⟩,(R u6 Z1073 6),Z1768,Z2570⟩,⟨⟨Z487,Z3951,Z487,Z487⟩,Z1286,(R u7 Z1968 7),Z2700⟩,⟨⟨(R u7 Z695 7),Z4038,(R u7 Z695 7),(R u7 Z695 7)⟩,Z1465,Z2222,Z2840⟩,⟨⟨Z886,Z4107,Z886,Z886⟩,Z1575,Z2390,Z3231⟩⟩,⟨⟨⟨(R u7 Z297 7),Z3635,(R u7 Z297 7),(R u7 Z297 7)⟩,(R u7 Z1116 7),Z1812,(R (R Z2619 u59 59) u179 179)⟩,⟨⟨(R Z550 u140 140),Z3986,(R Z550 u140 140),(R Z550 u140 140)⟩,(R (R (R Z1348 u25 25) u59 59) u155 155),Z2016,Z2756⟩,⟨⟨Z739,Z4055,Z739,Z739⟩,Z1493,Z2238,(R (R Z2881 u64 64) u184 184)⟩,⟨⟨(R u81 Z935 81),Z4125,(R u81 Z935 81),(R u81 Z935 81)⟩,Z1622,Z2414,Z3262⟩⟩,⟨⟨⟨(R u71 (R u70 Z344 70) 71),Z3816,(R u71 (R u70 Z344 70) 71),(R u71 (R u70 Z344 70) 71)⟩,Z1158,Z1846,(R u60 Z2649 60)⟩,⟨⟨Z577,Z4002,Z577,Z577⟩,Z1383,Z2054,Z2783⟩,⟨⟨Z778,Z4072,Z778,Z778⟩,(R Z1529 u126 126),(R Z2270 u124 124),Z2911⟩,⟨⟨Z986,Z4143,Z986,Z986⟩,(R (R (R Z1661 u41 41) u49 49) u161 161),Z2435,Z3323⟩⟩,⟨⟨⟨Z442,Z3907,Z442,Z442⟩,Z1198,(R u6 Z1918 6),(R u60 Z2667 60)⟩,⟨⟨(R u6 Z644 6),Z4020,(R u6 Z644 6),(R u6 Z644 6)⟩,Z1407,Z2158,Z2813⟩,⟨⟨(R u81 Z840 81),Z4090,(R u81 Z840 81),(R u81 Z840 81)⟩,Z1546,(R u110 Z2359 110),(R u61 (R u57 Z3110 57) 61)⟩,⟨⟨Z1004,Z4164,Z1004,Z1004⟩,Z1736,(R u110 Z2475 110),Z3388⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p1846902 ok1846902)
