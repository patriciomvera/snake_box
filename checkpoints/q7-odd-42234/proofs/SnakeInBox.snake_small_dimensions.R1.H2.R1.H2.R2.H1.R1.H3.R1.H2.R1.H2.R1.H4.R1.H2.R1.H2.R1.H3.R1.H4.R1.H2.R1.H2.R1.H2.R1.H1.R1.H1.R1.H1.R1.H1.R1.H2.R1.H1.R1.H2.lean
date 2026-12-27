import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H3_R1_H4_R1_H2_R1_H2_R1_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1_H2_R1_H1_R1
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
private def s2474338 : Store4 := (node (node (node (node (node (node (lf 548899) (lf 3457381) (lf 548899) (lf 548899)) (lf 11363464596172608782372) (lf 6107603027) (lf 9298240007367613317292)) (node (node (lf 1946378261) (lf 126455112319016) (lf 1946378261) (lf 1946378261)) (lf 139100906021021) (lf 68725718605853) (lf 9445818464107209818288)) (node (node (lf 1026915284316102818) (lf 128657491050586) (lf 1026915284316102818) (lf 1026915284316102818)) (lf 6912811079) (lf 123710025212113) (lf 1157564759124345056)) (node (lf 3020251173) (lf 7315529805) (lf 136904835899593) (lf 3506485))) (node (node (node (lf 1679533) (lf 3162479) (lf 1679533) (lf 1679533)) (lf 12752191654) (lf 121510330671253) (lf 69826438291535)) (node (node (lf 14832345237) (lf 136351522422836) (lf 14832345237) (lf 14832345237)) (lf 17114325167) (lf 121510733455565) (lf 140754200363224)) (node (node (lf 1035923583082487970) (lf 138553766936676) (lf 1035923583082487970) (lf 1035923583082487970)) (lf 1477224663142137864) (lf 1925349) (lf 3547567)) (node (lf 12684992677) (lf 1695823) (lf 1630363545496281162) (lf 3227973))) (node (node (node (lf 117108525670547) (lf 3252619) (lf 117108525670547) (lf 117108525670547)) (lf 33539064487979) (lf 123159866671304) (lf 140203773452463)) (node (node (lf 1335331) (lf 1736788) (lf 1335331) (lf 1335331)) (lf 1613893) (lf 9298167940976408625308) (lf 140754468831420)) (node (node (lf 128104984289447) (lf 139654889193596) (lf 128104984289447) (lf 128104984289447)) (lf 8560226109437932765320) (lf 15638241477) (lf 3227925)) (node (lf 11879702695) (lf 13893198023) (lf 59930565189709) (lf 3178833))) (node (node (node (lf 155035032059931) (lf 3539325) (lf 155035032059931) (lf 155035032059931)) (lf 855787295844155546) (lf 121510733373595) (lf 141303419363565)) (node (node (lf 29140078370853) (lf 131954818023496) (lf 29140078370853) (lf 29140078370853)) (lf 125908377182403) (lf 140202833862815) (lf 140754603065534)) (node (lf 10994520702001000833058) (lf 120410282221763) (lf 15638257831) (lf 3375401)) (node (lf 132503030849709) (lf 12396716465226540220488) (lf 132507057873069) (lf 3490139)))) (node (node (node (node (lf 1597603) (lf 3424615) (lf 1597603) (lf 1597603)) (lf 11363464596172608667668) (lf 6107586627) (lf 62129856929871)) (node (node (lf 6241394717) (lf 138549740404776) (lf 6241394717) (lf 6241394717)) (lf 1135011022429913260) (lf 68725987057741) (lf 24830951474)) (node (node (lf 56627600613411) (lf 139652607492186) (lf 56627600613411) (lf 56627600613411)) (lf 113812943986883) (lf 123710025179297) (lf 3187075)) (node (lf 4094042157) (lf 100344827939109294114947140) (lf 136905372803241) (lf 3440955))) (node (node (node (lf 1433759) (lf 3342703) (lf 1433759) (lf 1433759)) (lf 66524279119913) (lf 118761551593620) (lf 140203907735787)) (node (node (lf 12819112095) (lf 109963645616186) (lf 12819112095) (lf 12819112095)) (lf 4765294659) (lf 139103053766813) (lf 1153058409375531192)) (node (node (lf 22542605918217) (lf 136354877866086) (lf 22542605918217) (lf 22542605918217)) (lf 119311039013063) (lf 1892547) (lf 3178765)) (node (lf 1433647) (lf 7449747535) (lf 131407546245291) (lf 3342663))) (node (node (node (lf 116558702747794) (lf 3449251) (lf 116558702747794) (lf 116558702747794)) (lf 32439015923739) (lf 1794139) (lf 9372026984762365821102)) (node (node (lf 3422871587) (lf 1884262) (lf 3422871587) (lf 3422871587)) (lf 46734412128323) (lf 69825498701915) (lf 2089087)) (node (lf 128105521160357) (lf 1663051) (lf 130307766132933) (lf 3195163)) (node (lf 12819226795) (lf 16040714439) (lf 68727060930661) (lf 3391829))) (node (node (node (lf 102814874558611) (lf 3441023) (lf 102814874558611) (lf 102814874558611)) (lf 33539064504365) (lf 999920078253801626) (lf 132507192074449)) (node (node (lf 10773132750418941878306) (lf 119860995244116) (lf 10773132750418941878306) (lf 10773132750418941878306)) (lf 125908377247941) (lf 1008928926708908190) (lf 141304359002361)) (node (lf 102815948431523) (lf 129207314800843) (lf 15503777959) (lf 3162411)) (node (lf 131953275027628) (lf 123709085573321) (lf 139104396091621) (lf 3342685)))) (node (node (node (node (lf 145140367032329) (lf 3391851) (lf 145140367032329) (lf 145140367032329)) (lf 103366442524820) (lf 46734814781461) (lf 62129856897071)) (node (node (lf 10805813403) (lf 109963242962996) (lf 10805813403) (lf 10805813403)) (lf 1564735) (lf 105180088500219139439820828) (lf 25233924152)) (node (node (lf 1324114368627269666) (lf 131956428636256) (lf 1324114368627269666) (lf 1324114368627269666)) (lf 126457260597442) (lf 141302345441489) (lf 3260675)) (node (lf 7315365933) (lf 15906480331) (lf 9150666052579048063144) (lf 3211583))) (node (node (node (lf 10403094675) (lf 3457393) (lf 10403094675) (lf 10403094675)) (lf 16711622837) (lf 778323) (lf 132507192058063)) (node (node (lf 14966841503) (lf 125356808634426) (lf 14966841503) (lf 14966841503)) (lf 5570617411) (lf 139103322218701) (lf 208915598770236)) (node (node (lf 10920724715757726105608) (lf 136355146301546) (lf 10920724715757726105608) (lf 10920724715757726105608)) (lf 128107132035269) (lf 1053968771944300706) (lf 3293453)) (node (lf 7449485359) (lf 6375989319) (lf 16040943819) (lf 3457353))) (node (node (node (lf 466965) (lf 3187075) (lf 466965) (lf 466965)) (lf 11584825526706189451290) (lf 51133398278171) (lf 62129856946257)) (node (node (lf 1351843) (lf 2064508) (lf 1351843) (lf 1351843)) (lf 55531042054213) (lf 8523604059) (lf 210015244501054)) (node (lf 8560118009301034123428) (lf 50033081278531) (lf 1062977070777794724) (lf 3277089)) (node (lf 16040583343) (lf 53331750412361) (lf 68727060930605) (lf 3359063))) (node (node (node (lf 120407194820755) (lf 98967321215016) (lf 120407194820755) (lf 120407194820755)) (lf 68723570860061) (lf 53332555817045) (lf 141303419347177)) (node (node (lf 125905424130211) (lf 128657088397396) (lf 125905424130211) (lf 125905424130211)) (lf 1026937276964839618) (lf 1843297) (lf 141304358969569)) (node (lf 129205167055019) (lf 1053962173398212802) (lf 132506789404873) (lf 3178801)) (node (lf 3557187619) (lf 132505178579145) (lf 139104396091565) (lf 3408225)))) (node (node (node (node (lf 630813) (lf 3195245) (lf 630813) (lf 630813)) (lf 12819308711) (lf 1531274456545656852) (lf 61030076833871)) (node (node (lf 10805813397) (lf 125356405981236) (lf 10805813397) (lf 10805813397)) (lf 12819325087) (lf 123709890978005) (lf 141303956185305)) (node (node (lf 15503532199) (lf 126459138850916) (lf 15503532199) (lf 15503532199)) (lf 1477224663142154308) (lf 9445746397716005126304) (lf 3416479)) (node (lf 15906218155) (lf 14832738501) (lf 1925227) (lf 3547567))) (node (node (node (lf 5704491029) (lf 3424627) (lf 5704491029) (lf 5704491029)) (lf 1531963) (lf 123709622493385) (lf 140203773485287)) (node (node (lf 158336117121052) (lf 136351925076026) (lf 158336117121052) (lf 158336117121052)) (lf 1614019) (lf 9298167940976811344076) (lf 141304224653533)) (node (node (lf 101716168335525) (lf 138554572243056) (lf 101716168335525) (lf 101716168335525)) (lf 128106595131529) (lf 195719848296484) (lf 3244303)) (node (lf 4228243495) (lf 14027448523) (lf 1941613) (lf 3244363))) (node (node (node (lf 2214764553) (lf 3416479) (lf 2214764553) (lf 2214764553)) (lf 103916399583387) (lf 12765561280206010400794) (lf 13577312605488510795824)) (node (node (lf 1351717) (lf 123158724870216) (lf 1351717) (lf 1351717)) (lf 11953940565910847266882) (lf 123710025195727) (lf 141304358887615)) (node (lf 1400875) (lf 12175328513094859710530) (lf 196819494158374) (lf 3211559)) (node (lf 1369121227842879528) (lf 62127843418185) (lf 110016382146554406048989228) (lf 3490135))) (node (node (node (lf 981871590655615122) (lf 116559507521576) (lf 981871590655615122) (lf 981871590655615122)) (lf 103916399665325) (lf 51133398294605) (lf 141303419314353)) (node (node (lf 125905692598437) (lf 139652204838996) (lf 125905692598437) (lf 125905692598437)) (lf 4899528771) (lf 1585320401457348640) (lf 141304224686305)) (node (lf 1053944578930204834) (lf 6241755211) (lf 128108608430249) (lf 3375413)) (node (lf 31339638579237) (lf 1080978823360118984) (lf 9298240007368016167084) (lf 3514795))))) (node (node (node (node (node (lf 17314627618) (lf 3506533) (lf 17314627618) (lf 17314627618)) (lf 11363464596172608782356) (lf 5704933443) (lf 1957999)) (node (node (lf 4093878299) (lf 128654135607336) (lf 4093878299) (lf 4093878299)) (lf 139100905971885) (lf 53332555767885) (lf 9445818464106941382832)) (node (node (lf 1026919682362613922) (lf 131956025983066) (lf 1026919682362613922) (lf 1026919682362613922)) (lf 6912794691) (lf 141302345490653) (lf 1157564758855909600)) (node (lf 4094009387) (lf 6241755205) (lf 136904835899561) (lf 3522869))) (node (node (node (lf 13691617436) (lf 3211631) (lf 13691617436) (lf 13691617436)) (lf 1556646) (lf 120960776315076) (lf 69826438291503)) (node (node (lf 14832607389) (lf 138550545711156) (lf 14832607389) (lf 14832607389)) (lf 17114325151) (lf 139103053766869) (lf 140754200363192)) (node (node (lf 1384489) (lf 139653278580836) (lf 1384489) (lf 1384489)) (lf 114912455614661) (lf 1876163) (lf 3383707)) (node (lf 15906218149) (lf 5436465227) (lf 1630363545496281130) (lf 3293509))) (node (node (node (lf 117110136283283) (lf 3375481) (lf 117110136283283) (lf 117110136283283)) (lf 33539064487963) (lf 136354476007636) (lf 9372026984762366017742)) (node (node (lf 2617548835) (lf 1785946) (lf 2617548835) (lf 2617548835)) (lf 42336097181763) (lf 1826911) (lf 140754468700348)) (node (lf 128105521160359) (lf 8560262138234951729288) (lf 15638241445) (lf 3408153)) (node (lf 12819243183) (lf 14966972619) (lf 59930565189677) (lf 3211601))) (node (node (node (lf 155037179543579) (lf 3359103) (lf 155037179543579) (lf 155037179543579)) (lf 103366643761306) (lf 122610245001371) (lf 132507192107217)) (node (node (lf 55528357437477) (lf 136352864600136) (lf 55528357437477) (lf 55528357437477)) (lf 117111747322053) (lf 140202699612367) (lf 140754602934462)) (node (lf 10994736874783114616866) (lf 129206375243971) (lf 131407277777063) (lf 3408169)) (node (lf 132503030849705) (lf 12396716473473078771788) (lf 139104127639781) (lf 3178845)))) (node (node (node (node (lf 13020446866) (lf 3457383) (lf 13020446866) (lf 13020446866)) (lf 103916265447573) (lf 1744981) (lf 62129856929839)) (node (node (lf 4093878293) (lf 139649252048936) (lf 4093878293) (lf 4093878293)) (lf 1135011022429913244) (lf 68725987057693) (lf 2039929)) (node (node (lf 56628003282983) (lf 125359358771296) (lf 56628003282983) (lf 56628003282983)) (lf 127007083520195) (lf 141302345490641) (lf 3195139)) (node (lf 7315267629) (lf 14027432139) (lf 132506789159081) (lf 3522875))) (node (node (node (lf 1695903) (lf 3375473) (lf 1695903) (lf 1695903)) (lf 8120639541) (lf 120960574849172) (lf 132507192090831)) (node (node (lf 14966595743) (lf 116560715481146) (lf 14966595743) (lf 14966595743)) (lf 5033730115) (lf 123709890928845) (lf 2072701)) (node (node (lf 31339370061863) (lf 138553901154406) (lf 31339370061863) (lf 31339370061863)) (lf 128107668906183) (lf 1892515) (lf 3195149)) (node (lf 3288719403) (lf 5302214727) (lf 15906726091) (lf 3375433))) (node (node (node (lf 116560313417877) (lf 3473785) (lf 116560313417877) (lf 116560313417877)) (lf 11584834534455804051498) (lf 52233044189259) (lf 9372026984762097385646)) (node (node (lf 3422904355) (lf 1917034) (lf 3422904355) (lf 3422904355)) (lf 55531042021443) (lf 8523620447) (lf 69826438225983)) (node (lf 101716705222793) (lf 50032947060803) (lf 130307766132901) (lf 3244315)) (node (lf 16040452267) (lf 16040845519) (lf 62129722662989) (lf 3424597))) (node (node (node (lf 120407060603027) (lf 3473791) (lf 120407060603027) (lf 120407060603027)) (lf 33539064504349) (lf 120960977551514) (lf 132507192074417)) (node (node (lf 10773348923201055662114) (lf 123159530176596) (lf 10773348923201055662114) (lf 10773348923201055662114)) (lf 954875284611965122) (lf 1144037465621479582) (lf 141304359002353)) (node (lf 129204227498147) (lf 129207314768067) (lf 1071984270166769830) (lf 3195179)) (node (lf 131953275027624) (lf 132505178595529) (lf 132507057823949) (lf 3162463)))) (node (node (node (node (lf 1376393) (lf 3441003) (lf 1376393) (lf 1376393)) (lf 101167217803412) (lf 1531274456545771588) (lf 69826572574799)) (node (node (lf 10537361557) (lf 116560312827956) (lf 10537361557) (lf 10537361557)) (lf 69823216705583) (lf 105181121531399715726983196) (lf 25233924152)) (node (node (lf 96218610196643) (lf 136354475212896) (lf 96218610196643) (lf 96218610196643)) (lf 126457663250626) (lf 9445746397716005191888) (lf 3293443)) (node (lf 11879686315) (lf 14027432133) (lf 8855486620552901755048) (lf 3277119))) (node (node (node (lf 10335977619) (lf 3482023) (lf 10335977619) (lf 10335977619)) (lf 16711622825) (lf 680007) (lf 132507192058031)) (node (node (lf 999903581619609754) (lf 126456320278586) (lf 999903581619609754) (lf 999903581619609754)) (lf 11880072519325024026691) (lf 139103322218653) (lf 208915598639164)) (node (node (lf 10920724719606218145800) (lf 138554169589866) (lf 10920724719606218145800) (lf 10920724719606218145800)) (lf 114912455598217) (lf 1876069) (lf 3326221)) (node (lf 3154468903) (lf 7449731143) (lf 16040943787) (lf 3490121))) (node (node (node (lf 270345) (lf 3219847) (lf 270345) (lf 270345)) (lf 11584834533905444192282) (lf 52232909905995) (lf 62129856946225)) (node (node (lf 11476983971) (lf 2080894) (lf 11476983971) (lf 11476983971)) (lf 55531042086981) (lf 69825364451407) (lf 1720444884026638398)) (node (lf 8560118005452542083208) (lf 58829979639883) (lf 1892455) (lf 3178789)) (node (lf 8781505959783715651750) (lf 62127843434569) (lf 68726792429645) (lf 3408215))) (node (node (node (lf 120409073901723) (lf 102265856147496) (lf 120409073901723) (lf 120409073901723)) (lf 68723570810925) (lf 53332555817037) (lf 132507057856721)) (node (node (lf 99517413499043) (lf 131955623329876) (lf 99517413499043) (lf 99517413499043)) (lf 1026937276964864197) (lf 53332690051153) (lf 141304358904033)) (node (lf 129205167022243) (lf 1679437) (lf 132506789404841) (lf 3211569)) (node (lf 3959840803) (lf 132506252353741) (lf 139104127590605) (lf 3440993)))) (node (node (node (node (lf 147339658756124) (lf 3244397) (lf 147339658756124) (lf 147339658756124)) (lf 12752191654) (lf 121510599237829) (lf 61030076833839)) (node (node (lf 12684894365) (lf 126455917625396) (lf 12684894365) (lf 12684894365)) (lf 17114325179) (lf 123709890977997) (lf 141303956185273)) (node (node (lf 11745419427) (lf 128658162139236) (lf 11745419427) (lf 11745419427)) (lf 12101424440460528091144) (lf 9445746397715736690848) (lf 3449251)) (node (lf 11879686309) (lf 15906480325) (lf 61030211084363) (lf 3457347))) (node (node (node (lf 5704687637) (lf 3473779) (lf 5704687637) (lf 5704687637)) (lf 34638710399027) (lf 136904298930389) (lf 140203773485263)) (node (node (lf 10805821596) (lf 138550948364346) (lf 10805821596) (lf 10805821596)) (lf 13624729795) (lf 8265136760400524181660) (lf 141304224653501)) (node (node (lf 92919941079177) (lf 139654083887216) (lf 92919941079177) (lf 92919941079177)) (lf 128107668971721) (lf 1603340847750348836) (lf 3260687)) (node (lf 7449468967) (lf 14027448519) (lf 62129722712165) (lf 3342667))) (node (node (node (lf 1261038684136964104) (lf 3441021) (lf 1261038684136964104) (lf 1261038684136964104)) (lf 105015911211163) (lf 12765570287405265141786) (lf 1657386792661942320)) (node (node (lf 29139809902627) (lf 125357748158536) (lf 29139809902627) (lf 29139809902627)) (lf 112713432342723) (lf 140202833862875) (lf 141304358756543)) (node (lf 58827831877675) (lf 12175328519692063703115) (lf 1612349146650951718) (lf 3227943)) (node (lf 1369155862660497452) (lf 62128917192781) (lf 110016824881924623630434348) (lf 3359067))) (node (node (node (lf 981886983818403986) (lf 119858042454056) (lf 981886983818403986) (lf 981886983818403986)) (lf 103916399665309) (lf 68725718605909) (lf 9445818464107210014928)) (node (node (lf 125906229469349) (lf 123159932829786) (lf 125906229469349) (lf 125906229469349)) (lf 56629748359235) (lf 1585320401457250336) (lf 141303956250849)) (node (lf 1053944579064422562) (lf 7315497035) (lf 136905372803301) (lf 3391797)) (node (lf 33538661834789) (lf 1080987069898670284) (lf 8855504637150434525356) (lf 3375461))))) (node (node (node (node (node (lf 1335443) (lf 3359079) (lf 1335443) (lf 1335443)) (lf 11363446580124630417428) (lf 745555) (lf 62129856929895)) (node (node (lf 6241361947) (lf 131952670539816) (lf 6241361947) (lf 6241361947)) (lf 139100905971869) (lf 68725987057749) (lf 9445818463007429755056)) (node (node (lf 1026919682631049378) (lf 136354072559706) (lf 1026919682631049378) (lf 1026919682631049378)) (lf 6912860231) (lf 123710025179345) (lf 1157563659344281824)) (node (lf 7315234859) (lf 7315497029) (lf 128108474212521) (lf 3359035))) (node (node (node (lf 647215) (lf 3285391) (lf 647215) (lf 647215)) (lf 1515577) (lf 990910679573102740) (lf 110620845065368920025317422)) (node (node (lf 8117414157133615939732) (lf 139650057355316) (lf 8117414157133615939732) (lf 8117414157133615939732)) (lf 1144019321196232862) (lf 121510733455517) (lf 140754200232120)) (node (node (lf 26940786663461) (lf 128658296356966) (lf 26940786663461) (lf 26940786663461)) (lf 119310502125765) (lf 1876131) (lf 3211529)) (node (lf 15906349229) (lf 5436465223) (lf 1630362445917274154) (lf 3342661))) (node (node (node (lf 117110136348821) (lf 3408249) (lf 117110136348821) (lf 117110136348821)) (lf 34638576115755) (lf 136354006204616) (lf 9372026984762366017710)) (node (node (lf 2885984291) (lf 1835104) (lf 2885984291) (lf 2885984291)) (lf 46734143692867) (lf 6510338139) (lf 1153060608667254972)) (node (lf 101716705222821) (lf 8560262142083443769480) (lf 15906676933) (lf 3490073)) (node (lf 16040468655) (lf 16040714443) (lf 68726792478797) (lf 3342673))) (node (node (node (lf 102815008792731) (lf 3383707) (lf 102815008792731) (lf 102815008792731)) (lf 104466155389082) (lf 122060556427466) (lf 132507192107185)) (node (node (lf 55528894308389) (lf 138551887888456) (lf 55528894308389) (lf 55528894308389)) (lf 125907840344261) (lf 140202699612319) (lf 1153061708313116862)) (node (lf 102816082665643) (lf 129207314784459) (lf 16040911047) (lf 3424553)) (node (lf 132503030833321) (lf 114912858317001) (lf 139104127639757) (lf 3195229)))) (node (node (node (node (lf 1122313) (lf 3506535) (lf 1122313) (lf 1122313)) (lf 103915996881045) (lf 51132995625029) (lf 69826572574823)) (node (node (lf 6241361941) (lf 102266661453876) (lf 6241361941) (lf 6241361941)) (lf 1135011022429847708) (lf 68725718556749) (lf 3080313)) (node (node (lf 56628003266595) (lf 126458870415456) (lf 56628003266595) (lf 56628003266595)) (lf 127007486189767) (lf 123709890961617) (lf 3219847)) (node (lf 4094009381) (lf 13758980293) (lf 136904835670185) (lf 3277117))) (node (node (node (lf 1695919) (lf 3408241) (lf 1695919) (lf 1695919)) (lf 8120639529) (lf 990910679573102740) (lf 132507192090799)) (node (node (lf 12819095707) (lf 119859250413626) (lf 12819095707) (lf 12819095707)) (lf 5570601027) (lf 139103322218709) (lf 68726792364093)) (node (node (lf 89462576903014139050622984) (lf 139653412798566) (lf 89462576903014139050622984) (lf 89462576903014139050622984)) (lf 119310502125705) (lf 1925315) (lf 3244301)) (node (lf 3288719399) (lf 6375989323) (lf 15906726059) (lf 3408201))) (node (node (node (lf 270357) (lf 3506553) (lf 270357) (lf 270357)) (lf 11584834534455804051482) (lf 52233044189211) (lf 9372022478413690945710)) (node (node (lf 11208532131) (lf 1966192) (lf 11208532131) (lf 11208532131)) (lf 46734412161093) (lf 69825498701903) (lf 210015244632158)) (node (lf 128105521225897) (lf 58829040083011) (lf 128108474179749) (lf 3277083)) (node (lf 12819226791) (lf 8781650092566125297862) (lf 62129722662957) (lf 3473749))) (node (node (node (lf 120409073885339) (lf 3506559) (lf 120409073885339) (lf 120409073885339)) (lf 68723570860085) (lf 122060489179290) (lf 141303419363537)) (node (node (lf 95119098552483) (lf 125358553464916) (lf 95119098552483) (lf 95119098552483)) (lf 1026932878649893058) (lf 1144037465621381278) (lf 141304359002337)) (node (lf 129205167038635) (lf 981897982156300482) (lf 136904835916005) (lf 3244331)) (node (lf 131953275011240) (lf 132506252353743) (lf 132507057823917) (lf 3318163)))) (node (node (node (node (lf 1638537) (lf 3457387) (lf 1638537) (lf 1638537)) (lf 103366241058964) (lf 1531274456545771540) (lf 69826572574767)) (node (node (lf 12684861595) (lf 119858847760436) (lf 12684861595) (lf 12684861595)) (lf 174826577149998) (lf 105181121531399715726917660) (lf 25233924152)) (node (node (lf 11342766243) (lf 138553498501216) (lf 11342766243) (lf 11342766243)) (lf 1646665) (lf 8302034753247350751392) (lf 3326211)) (node (lf 11611234469) (lf 14832771277) (lf 9150634525732254580904) (lf 3309887))) (node (node (node (lf 1220629) (lf 3359091) (lf 1220629) (lf 1220629)) (lf 136901614280873) (lf 778311) (lf 140203907735759)) (node (node (lf 1318945) (lf 128655343566906) (lf 1318945) (lf 1318945)) (lf 13356277955) (lf 139103053717709) (lf 1711436585126035516)) (node (node (lf 10920724719606218129416) (lf 139653681234026) (lf 10920724719606218129416) (lf 10920724719606218129416)) (lf 128107668906181) (lf 195720318328900) (lf 3162383)) (node (lf 4228243499) (lf 7449862223) (lf 15772246187) (lf 3162443))) (node (node (node (lf 466977) (lf 3375485) (lf 466977) (lf 466977)) (lf 105016045559979) (lf 12765570287955625001034) (lf 1657386792662171728)) (node (node (lf 1368227) (lf 116561655005256) (lf 1368227) (lf 1368227)) (lf 11953868503918762827842) (lf 8523604047) (lf 1720444884026638398)) (node (lf 8560118009301034123400) (lf 58829979607107) (lf 196819964190790) (lf 3227941)) (node (lf 1450033) (lf 62128917192783) (lf 68726792429613) (lf 3424599))) (node (node (node (lf 120409073868947) (lf 1376296) (lf 120409073868947) (lf 120409073868947)) (lf 68723570810909) (lf 68725987057755) (lf 141303419347121)) (node (node (lf 125906229436579) (lf 136353669906516) (lf 125906229436579) (lf 125906229436579)) (lf 1630279) (lf 53332555735073) (lf 141304224751857)) (node (lf 837765199746654370) (lf 5436448843) (lf 136904835915977) (lf 3309873)) (node (lf 1378133375302656034) (lf 132506252353737) (lf 139104127590573) (lf 3473761)))) (node (node (node (node (lf 1417373) (lf 3309933) (lf 1417373) (lf 1417373)) (lf 1556664) (lf 121510599237781) (lf 69826438324303)) (node (node (lf 14832378013) (lf 128654940913716) (lf 14832378013) (lf 14832378013)) (lf 140200551866543) (lf 139103322218715) (lf 141303956054201)) (node (node (lf 15503515811) (lf 131956697071716) (lf 15503515811) (lf 15503515811)) (lf 1477220814650114056) (lf 9445746396616225063072) (lf 3482023)) (node (lf 12685025453) (lf 15906611405) (lf 61030211084331) (lf 3490115))) (node (node (node (lf 46732801187861) (lf 3506547) (lf 46732801187861) (lf 46732801187861)) (lf 34638710399019) (lf 136903762026697) (lf 140203773485231)) (node (node (lf 15033704606) (lf 139650460008506) (lf 15033704606) (lf 15033704606)) (lf 1630403) (lf 9298167940976811344028) (lf 141304224522429)) (node (node (lf 128104447402149) (lf 138555109113976) (lf 128104447402149) (lf 128104447402149)) (lf 8560262142083443769540) (lf 1603340847750348836) (lf 3293455)) (node (lf 7449600047) (lf 14966989007) (lf 68727060930667) (lf 3457357))) (node (node (node (lf 1269787) (lf 3473789) (lf 1269787) (lf 1269787)) (lf 104466222637226) (lf 122610379350219) (lf 1657386792527724592)) (node (node (lf 55528088969251) (lf 126457259802696) (lf 55528088969251) (lf 55528088969251)) (lf 117111478853827) (lf 123710025195679) (lf 140203773386943)) (node (lf 58827831894059) (lf 120410416455883) (lf 1612349146650951718) (lf 3309863)) (node (lf 1369155862660481064) (lf 62128917192777) (lf 139104396091627) (lf 3391835))) (node (node (node (lf 1286173) (lf 123156577386536) (lf 1286173) (lf 1286173)) (lf 139100906021045) (lf 51133398294557) (lf 9445818464107210014896)) (node (node (lf 125906229502117) (lf 125358956118106) (lf 125906229502117) (lf 125906229502117)) (lf 5302198343) (lf 1585320401323032608) (lf 1157564759124410608)) (node (lf 1417261) (lf 5436448837) (lf 132506789388489) (lf 3424565)) (node (lf 29140480991253) (lf 1080987069898653896) (lf 9298240007368015970476) (lf 3391845))))) (node (node (node (node (node (lf 1597587) (lf 3408231) (lf 1597587) (lf 1597587)) (lf 11363464594523139899412) (lf 680003) (lf 69826572574827)) (node (node (lf 4093911069) (lf 136350717116456) (lf 4093911069) (lf 4093911069)) (lf 851282596235411612) (lf 53332555767837) (lf 679987)) (node (node (lf 1368103) (lf 138553095848026) (lf 1368103) (lf 1368103)) (lf 12027736546106405347394) (lf 141302345490649) (lf 3162371)) (node (lf 3288703013) (lf 7315628109) (lf 136905372803273) (lf 3391803))) (node (node (node (lf 18120032302) (lf 3309935) (lf 18120032302) (lf 18120032302)) (lf 3825639465) (lf 120960776315028) (lf 110621361578709332567638062)) (node (node (lf 10805829787) (lf 1523770) (lf 10805829787) (lf 10805829787)) (lf 1597507) (lf 139103053766861) (lf 136904768684216)) (node (node (lf 31338833174565) (lf 131956831289446) (lf 31338833174565) (lf 31338833174565)) (lf 128106595147973) (lf 1925351) (lf 3326217)) (node (lf 8707709976289488486564) (lf 6376005711) (lf 1630363545428901930) (lf 3227975))) (node (node (node (lf 98966516703378) (lf 3424633) (lf 98966516703378) (lf 98966516703378)) (lf 34638576115739) (lf 136354476007624) (lf 8855513644349823500462)) (node (node (lf 2886000675) (lf 1867876) (lf 2886000675) (lf 2886000675)) (lf 55530236715075) (lf 53332690034767) (lf 139104060407996)) (node (lf 128104984289445) (lf 8560262142083443753096) (lf 15369543845) (lf 3162395)) (node (lf 11745452199) (lf 14966972615) (lf 68726792478765) (lf 3375445))) (node (node (node (lf 120407194837147) (lf 3408255) (lf 120407194837147) (lf 120407194837147)) (lf 1548349) (lf 122060556427418) (lf 141303419363561)) (node (node (lf 55528894341157) (lf 139651399532616) (lf 55528894341157) (lf 55528894341157)) (lf 125908377215173) (lf 1144037465621479630) (lf 140203706269886)) (node (lf 129204361732267) (lf 120410416439491) (lf 16040911015) (lf 3457321)) (node (lf 97318457409704) (lf 132505178595533) (lf 139104127639725) (lf 3277149)))) (node (node (node (node (lf 4899282953) (lf 3359083) (lf 4899282953) (lf 4899282953)) (lf 103366442524836) (lf 51132995624981) (lf 62129856897103)) (node (node (lf 6241624093) (lf 1474612) (lf 6241624093) (lf 6241624093)) (lf 1135011022027194524) (lf 68725718556701) (lf 25233924152)) (node (node (lf 1324083581899038754) (lf 128657893703776) (lf 1324083581899038754) (lf 1324083581899038754)) (lf 113263121064130) (lf 141302345474265) (lf 3227907)) (node (lf 7315234853) (lf 14832738507) (lf 9150666052579048063176) (lf 3162431))) (node (node (node (lf 13825851550) (lf 3441009) (lf 13825851550) (lf 13825851550)) (lf 12416622761) (lf 6376022087) (lf 140203907735783)) (node (node (lf 14966579355) (lf 123157785346106) (lf 14966579355) (lf 14966579355)) (lf 5033746499) (lf 123709890928797) (lf 208915598770268)) (node (node (lf 10920724719606218145828) (lf 131957099724906) (lf 10920724719606218145828) (lf 10920724719606218145828)) (lf 119311039013061) (lf 1925283) (lf 3260685)) (node (lf 4228259887) (lf 7449731147) (lf 130307900137643) (lf 3424585))) (node (node (node (lf 172041) (lf 3539321) (lf 172041) (lf 172041)) (lf 11584834534455803985946) (lf 51133398278219) (lf 1974385)) (node (node (lf 11476967587) (lf 2031736) (lf 11476967587) (lf 11476967587)) (lf 55530505183301) (lf 6376087631) (lf 210015244632126)) (node (lf 6789194545579406164104) (lf 58829979623499) (lf 130307497435301) (lf 3211553)) (node (lf 16040452263) (lf 1712209) (lf 68727060930637) (lf 3490133))) (node (node (node (lf 102815008776339) (lf 3539327) (lf 102815008776339) (lf 102815008776339)) (lf 68723570860077) (lf 1810525) (lf 141303419363505)) (node (node (lf 99517145063587) (lf 126458065109076) (lf 99517145063587) (lf 99517145063587)) (lf 1026937276696404162) (lf 1144036915530023070) (lf 141304358969585)) (node (lf 102816082649251) (lf 1053955576194228418) (lf 136905372803303) (lf 3309867)) (node (lf 3959857203) (lf 123709085556937) (lf 139104396091597) (lf 3375457)))) (node (node (node (node (lf 368669) (lf 3178861) (lf 368669) (lf 368669)) (lf 846777897163456660) (lf 1531270608053633044) (lf 69826438324327)) (node (node (lf 14832345243) (lf 123157382692916) (lf 14832345243) (lf 14832345243)) (lf 12819325103) (lf 105181121517887267174711324) (lf 25233924152)) (node (node (lf 11745435815) (lf 139653010145376) (lf 11745435815) (lf 11745435815)) (lf 44535120453701) (lf 9445746397716005191840) (lf 3350935)) (node (lf 12684992683) (lf 15906513101) (lf 9150666052579047833768) (lf 3350935))) (node (node (node (lf 3557007381) (lf 3391859) (lf 3557007381) (lf 3557007381)) (lf 136351858458792) (lf 188022797254726) (lf 140203907735727)) (node (node (lf 6509830173) (lf 131953878499386) (lf 6509830173) (lf 6509830173)) (lf 13624713411) (lf 139103053717661) (lf 1711436585126035516)) (node (node (lf 97318121824421) (lf 136355548954736) (lf 97318121824421) (lf 97318121824421)) (lf 119310502109321) (lf 195720318328868) (lf 3211535)) (node (lf 7449468971) (lf 100949364644900102929465414) (lf 1071986469458493610) (lf 3195211))) (node (node (node (lf 466953) (lf 3391869) (lf 466953) (lf 466953)) (lf 105016045559963) (lf 12765570287955625000986) (lf 1657386792662171696)) (node (node (lf 1400995) (lf 119860189937736) (lf 1400995) (lf 1400995)) (lf 11953940561512800755778) (lf 12913288357932669026382) (lf 141304358887647)) (node (lf 8560118009301034107016) (lf 12175256455500821782594) (lf 196819964190758) (lf 3309861)) (node (lf 62125695688745) (lf 53331750395977) (lf 110016824881924623630630956) (lf 3473751))) (node (node (node (lf 837756402579759250) (lf 109962437656616) (lf 837756402579759250) (lf 837756402579759250)) (lf 11658617006051033448476) (lf 53332555816989) (lf 141303419314385)) (node (node (lf 99517413531813) (lf 138552693194836) (lf 99517413531813) (lf 99517413531813)) (lf 43435608825923) (lf 1585320401457348688) (lf 141304224751841)) (node (lf 1053937981860438178) (lf 5167996997) (lf 136904835915945) (lf 3277107)) (node (lf 1482805) (lf 1008921229322191048) (lf 9298240007368016167116) (lf 3490145)))) (node (node (node (node (lf 1679517) (lf 3342701) (lf 1679517) (lf 1679517)) (lf 1507494) (lf 119311307415701) (lf 69826438324271)) (node (node (lf 12684861589) (lf 131953475846196) (lf 12684861589) (lf 12684861589)) (lf 140200551866527) (lf 123709890977949) (lf 136904835801273)) (node (node (lf 15503581351) (lf 136354743648356) (lf 15503581351) (lf 15503581351)) (lf 1477224663142154248) (lf 1892581) (lf 3514795)) (node (lf 15906250925) (lf 8707854109071898132676) (lf 59930564976683) (lf 3178821))) (node (node (node (lf 1243039680132513813) (lf 3539315) (lf 1243039680132513813) (lf 1243039680132513813)) (lf 34638710399003) (lf 136904298930377) (lf 140203773452495)) (node (node (lf 15033704604) (lf 1638472) (lf 15033704604) (lf 15033704604)) (lf 1663171) (lf 9298167940976811278492) (lf 140754468831452)) (node (node (lf 101716705222823) (lf 139654620758136) (lf 101716705222823) (lf 101716705222823)) (lf 7969930299079227113608) (lf 15906709733) (lf 3326223)) (node (lf 11879702699) (lf 16040730831) (lf 68726792478821) (lf 3457359))) (node (node (node (lf 50031738724379) (lf 3506557) (lf 50031738724379) (lf 50031738724379)) (lf 104466222637210) (lf 122610379350171) (lf 132507192107241)) (node (node (lf 55528894275619) (lf 128656283091016) (lf 55528894275619) (lf 55528894275619)) (lf 117111747289283) (lf 140202833862863) (lf 140754603065566)) (node (lf 58827831861283) (lf 129206509478091) (lf 16040927463) (lf 3326247)) (node (lf 97318524526761) (lf 12396644407632502292552) (lf 132507057873101) (lf 3440987))) (node (node (node (lf 2214830107) (lf 125355600674856) (lf 2214830107) (lf 2214830107)) (lf 139100906021037) (lf 68725718605901) (lf 8892402629997261095088)) (node (node (lf 810742502202319010) (lf 126458467762266) (lf 810742502202319010) (lf 810742502202319010)) (lf 56630151028807) (lf 123710025212121) (lf 1157564759124410592)) (node (lf 3288703019) (lf 6241787981) (lf 132506789388457) (lf 3473717)) (node (lf 33538661720085) (lf 696403) (lf 9298226494919463764140) (lf 3424613))))))
set_option maxRecDepth 524288 in
private def p2474338 : Prog := (q (q (q (q (q (ReplayFast.packedGroup 6 0x28043f84b3b8c0a155259bc035166d2ce60218214966f0b042144b3581ca14da599ca8b0d992cc62dc8534938327040134847965a211c3464b2f80760812596c3dd09ed2cae434880990922022594c03b0fa32abc349472386020f7421b87d10e461fbc27b4b278b021102592c005000e14c251ec7d310b220da4c0c3ff06020b4421b89810825211e51e8846964703941044b2181ca14e24feca7310851f264fe87c8963f180c33f4b1d84ce080258dc4850d5d2c661ff8412962f0f7458ac4c509ed2c4e30386cc96230bd41a04b0f85221b42586c233043d2c2e11a86a28e131c2439a802696132a3c29b49478d12251c34947fd893a1b0a38cc691108a1c643fe8536960f0dbc2364b058dd61b02581c3ff08292c0637586be95ff26fc1044afd95760b444fa4afb8c2e155238dc85b0e361ffc29b4af987fe121420a8a4b0d6d2bde3038ac895eb049432b494992921ffa579c231041d2bc61ee865495df0f7432e4aed8c2e155a575c22d0d2d2ba6167853495cf0b1c17c831c95cb101c4b44ae389861192570c03504252b7e37c86be95bb16fc3584adb8806259256cc5c105a614d256bc56f0dea1a8a56ac5bb0a6925c64b8802695a7169c2d1837b06ad2ab6556869295a300dc1014a0f8076283a567c3010ab11c3608787590e171c343854acd820e155a565c29b04452b2626586cc958f100423884128e531ca400d4ac5844a25e2561c94b108d2b0638d87cb157f0ffc55ec03b08292aee1688534957308ac34847078e12037c3834ab7807627d429a4ab585820d02559c301086d2ac62df86ae955f213438f8414955b25644214aab8d5e2aa642b8719154f21143464aa585a214d440084129547009c312873d0fda209a550c15b02be115c22a805f153f0d541a789648f6b21443da428b856e0e341784289851600741444a9d8d861b0425b8a2a953704640aa4a99933a0db254bc39d004612cc2ff4a9587320bc2549c6330d052a46113800f00b529e6264890492eb12a44ba477b94f21dea547c9970d192a3634281c50cf52a2e4348a89944a1a323d8c8330f612a1e4f58844950b1fec306872310c61b52541c107043d2a0639187d1086d29fe4ef885494fb18a44d14a7b8e46218c5224a7990b21d8a53bc4cb148a29d64e184368fab21243ea4a7390ca1f42538c9b70ff529be01382950e7620943c94a6d86021552518c5dd093a1b123f5c3a714611cfe42887ea8e2f009c38b873e94d709b41264a6994aa1b32533c80510ca1eaa532c07508d9298e148876694c31f2442c87f094bf1a1c20b4a5d8c421b3252dc2310d4d296603a826494af17ac011476590921d9252ac9df0ff5294e0e682a494a327d44d94a4f8bd21b02515c5ef145529364a4877c949725243e54a498c1a1552523c60d0aad291626586d0948718fc36f4a418d9a277c3f74743945e1d0a51fc1cd005d28f638d87f292f725ec4314a3b8ade1a8251cc2f50aa928de11886a4946b041c4de4a33899a13ec518c3a90d9928be42c877a945b21643fe4a2b8be2008a3a2c7f90e89157630b855c94530b8c2114a278d1e289638d88468e8f21443a34a238b1a279a510c6d1076a1b3a50fc02700c61cdc3a4c8530e9128762e4853694371a444f086d0943310dc1d986cc942f184c3664a158e46218c3684a1384fa097a508c2330439283e1ff84168ecf08c410e471d8e3a1d9a506c6890ef2219441a4a0b85be108a504c5f50045281e31786e0940b1acc501c8451403216442b49ff8e32215c35949fd8e3227ee42286908f07126423347218e421e0a4fcc22f043d27de20b871f8e3e1f3a4fac4171003200441987cc93e7105c4f8c20513df1f3c4f6c7f90f0127ae42c87c893d3277c3d549e7846a1a9a4f2c9850efd278e30686970d9e278642189df90ca218a4eec55513b726dc42149d9932e1a4a4ebc847109220ba4eac4750d65274e17f8554939f273c431475b90821d6a4e8c24b0f0b1c8c3c249cf8e46210c34949cd8afa0b9c1a349cb8ada1a823d9c71f0f6527262f186c0938f10f435049c5860a10dc1da855493871f54424886893831ce43d3c8410f4d133e20284cf060a10da4dfc693132b26543bd49bd8462087a4ddc6fb0d4126e60f7826d040126de4328804936b0e6401149b385a214e24cec38f133926c60d58160935f1ed4428879e935b0f244d249ab8b76168a4d4c5bf0b41269e42a880f90ca203a4d2c1d1005d268e37786de93430e440cc8022933f1814486499d87221afa4cdc16504c1266631a86eb0dbd265e3fe899590b221124c9c03b112d2646419880a929f253c001498f806a10524c6c0a304bd262e03a846693130a6c12f498785ea0f324c2c71d1001260e1688412930325ec3e8496381be258a4bfc29b0dc925f614d86e68e171c2c001497b8e461f1a4bcc03b040525de083822292c7000c073896292eb129c0114973850225524b8c73712df006c4b6c70d0e5525ae302855692d31c24383c7070005259e01e89658006258e00d870710a21ca24b0c0030f822144383495b92b61cd24afc6e90dc125763e8872310861a324adc8510f8125663918301100a15524abc29b04b925562f385e50045254e1b4895189c611924a7c0270e16214c39b494d8e6e009a4a5c6af12931c6c42d4947906a21944214945808610a24a1c0930045) (ReplayFast.packedGroup 6 0xecc3848c8108ee11cc394826918fd320622b823f18ff089c5d54c7d8aea1a8263dc293129d31e60858109129d31de0f78c7587fe251a639c2d700061e92638c47118bd31be62d886698db07bc635c3ff0eee21a2634c799101e2a842d14c4d989a01823a5c7d900c207c4387874a98cf01fc0304c658b861e5a631c5b90d7d31860f78c5f8f361c7c55f4c5d93d62afa3d4c3ab060e000c3d44c5b83de1f6262cc48305a6104a62bc35918ab1c3c3dc4c5391d613144744c51880a1a34627c1ef0fb22112626c7491299312e43a8229111d312662484cb09a223ea624c917098a2422623c1670b6d311648984751209310e1de83c7068931061ed83d512e130fe19783350cfd30f6116800f026930ee48b8475121130e61e38312986f243c23a8900985b30b461ac9350b7e248a619c935127624b4618c6050b4130be0578076985b14d44914c2b8b7e14d2429c853125e16fc48e4b9d87ba2e72275c3cb0c9600a427644e789d600ac273499f85c60cfa432c99f121d2166068820e90a716f42e4891a9083221c45c88a1107a247a3f0c7e110821aba428c849097e108a424c4290142108a420c6b104da225c23a8894906b001441a483f96aa1abc2e48898907b09b42e48837107729343584839803e01da3f2c0cf0fc920de07289b8906b010c419c21304220684080482586d60d9422e82ed08451f863f086ae903310f42ba86a68ff310f43f6c5810d4d1f960ca80fe8fc322bc23a88ac8f2f038c29b401b8f2e006a001c79700051d7e3cb875e8e4f1e5c39340278fda009a389c7ed0e251cbe412872e8e2b209438a4711904a1c42387c8410e1d1d5642087548e8321043a047dd90a620623edc8530fc91ede42987b68ed7214c3b5478f90a21e3a3b4c8510ed11dde42487768fb3216441b47bf90b21f723c3c8590f0d1cf6432873c8f3321943ed478b8f321e2a399c7f90e651ef63fc87e08f3b1fe43ec43b790660eda1c4c83307110ace41982b28d1320fc344479b907a1a223bbc8390d111cf641a86888e7720ec34443b78f7e0eda1c4c7bd07110ace3cd82b28e671e7415941f58eee07d2013c73d004d1cbe39d802680371ccc00d472d8e5a006a38ac72f0035000e38a80028e271c4c00147118e22000a387c70f00051c6e2e4871a98531a444894c2784562ca24d8c60514d905fe0bf89b097630e345d84c258b061a9a611c0a309823086010828e983f0da42324445888a144a60ec3cb077a1a0a60dc67d077e1a1260cc36907992056419881490af215c3484c1793be1b32603c5af08d51df6424877c9023101453a473790b22042395cc0b0c3a009c39b88530e56301c2e385c500353056172855090af215c4224c13815e097a608c5df0bc2008a607c16d04b930360cc81769817122c604c2750d65301e35886af04ea09cc244801a980b00dc13a820298070234101473180361fb43984c0189a2101421b4bff8b7a1ac25a3c47511d120c61ee8b4715911fd641888330fe92f765ee865497fb2c4c5fdca7f16b91e8e3f687a297f307644b6c01b12da1dca3d0c8410f412fde2dd88f097eb034c12e4bf3968a195a5f8c4750d5d2fbe133885790b2215c3584bed832a097231cc6390dcd2fae30b86cc97d30f844adc95b004d2f9e083814e97cb276c3464be38b061a8a415c655100b20ac4024be1880a23a25efc65717bb1ac4500882c94af21a436645f98bda295a2fbc5f7004217e25edc1d90e6b009c39a877097b3046410d4bd7803e00742fd4bd589461b0c5e9c46708ca069404a899d00452f4642d87f309161acc04384f8979f0a644d64bcd896e12d40114bcb896212cc0114bc9874a10da5e3c01f00420a1a5e2c0b105492f0e1ee86050b7a19525e0c213041e027c0244bbf872e0fda5dec589161520de41b8688977718dc14e86e0930710044c14bb98af615425dbc2a30dc52ece0728bb316692ed604a846a8e6b214439a4bb393ca08025d8c2b706dd29c62aa8a710a692ebe04f8a2a947b1a2451e8436975b1c1436f482190a220825d5c1ef04012ea620988010a712b06560886890c7013427c47cb8d9a21a4431884910ca1f2c3f78ba789f22e960268b0297471ba436f494b8dde1a823ffc53512961ffa5d0c3dd173f0c042aa880510ca1eac5cec00f063d2e6e01d885f0e3e2c0a08ec11d04452e5e2e48b96973321243e54b9785a22e56209894b0f952dde32a8b77105910d621a831e8e371c6c3574b9390921ffa405c80b10d52e462da846c971f17245248b490d5d2e3642d87af90921eba5c5c5b504c92e262e48aba96ef21645bb4b878c1a2cca5c2c6eb0c5e1b7a5c1c9910fad2e064f086cc96ff2cac3664b7d8b922aaa5bdc26714092de630186ce96ef215c3574b75880a2aca5b9c86b0cb62dc6419883096df0c041ee831896db1a34543841293db132459947cf8f9e27b41014b6b8b7614da5b4c60d06022d9e53a86cc8e731ce40134b65860227764ee868c96c70c045b0c4370fae202e419880b0aa92d7e2f48b048fef1fe43fb4b5d8b7a1aba583c00700ea2c1a4d3c9a70b452d6e2e4853496b3036429b4b5784ce1aca5aac26d0d652d4e14d86e096a329cc3f74b4f940a1a4a5a6c60d0d992d2e34785c915852d264db8854968f19545a2c863105721944154b4394fe1aca5a0ca7f0d992cfe513885a967b)) (q (ReplayFast.packedGroup 6 0x1ac460581ef12de35860c28cf49ab3216c6ab4cbb9976216c3be885f0fee21544ef8785144a1ebc3b28d589abf0b9c2a84d5d8c3a058a6acc1ef180a09b45d580db03de080c65c84491aba11bc2448d589abb0a4c0f7826d1a2a009c4a6875d0eea33dc26584f90d9a2c4c02c81118c2e076c088813299772d54605846f091232ec3be87af144a35626adc42711e935660f78cb904da080c01a896f106e0a4c34888f5123e253421582c105ce238c1e8800f1aa60bdc18d4cbb90d209b43588b550912302c14984491aae1c84427869109962b24395893119761754290891e997721a4149896f129a29742938cba9aaf21a43c48b550912302c14981ef04da2eac65c8d4d01b625bc3988251129a1dbc26681630e561b326aac2e70845354e5d58cb91aa3036c4b24d4f85c2108a6a6ccb91a971c546a4c74d00c5351e4df8cd89a8307bc1368d43144221a4433877d14021e1c6728cb916aa09342468d411a8b1d1c3944d4383de09b439787090e9a350c5aa86b1091a123c39489d1997206144e887789a8707bc42d88550efa1e146a0824c94f729ec42a4d3f899a12145aa885b144a34fc55c88869a7f112469f4d4199ca018a69fc48516aa216c3be8b9903de09b44a6874900c600f4103841501b631c2698c48516aa216c5cc885f0fee21544ef877d04da2eac6728cb901b634c269ecbd51a7334e44624d3b93221cea50cc4d5143129d626a8a7514b934e62428b9b97362d5269bc22903de09b44228843140228bc5aa8203081e1cf269ac16304a134ce2428b5510b61df40f7826d12f134c61648d15899a3452164c709059225325eacbd5111d34be39482cb12d134b644f860d113534ae44e8607113d34a636186c10bea25d2693c709129a336c6938c710fa1349e01c82c98e520b243854d25876610da5eacbd51189348e30b890e9a432444303890e97ab2f544684c7188061c2a5a6c4cb169913d654884f5064131b6069817497ab2f546388c6d11a5347e3e78b029a3b181c4984d1b85a2105a68cc05d08cd345e0d881bb025d0b2620182c9082534563f584f69a271a444674c9f849a287c1254c6d90ea089c68284cb10ea31b464f8d0f09521b0c1338bab0ef234460f783ff0e79343e51589551a11327e30182390d821afc133846f09522eac14387790f0205f40ce89df0fee1b4414984f909ee02dc1e78c410d022332636cc6d01c2036c07284cb193d343630688c8993f07bc4638d0d0bc617a464f88ca9a1b1b0435f826708de3432651c8c719a615ec6514d0d8076080c3c0871f0fee2af420c84f909ee335c05b837d0e51342e48e8607123534264658d078c0e2332682c4cb1a01340e0838aec9a0331b43664cff8cae19540eb8c4099fb0ffc3bb4ce583de09ac01e820297ab31c45ea8ce511a133ee1018081049933e6007813286f7168c1bd85a699ef1d243b5816319eb018c1284cf38ed62532678c3d719df003c1904ce599ca2302676c5cb07b61952667c0e5166a188c6674c8d8c3e3232672c87519ca33ae11488ce99d3178c5d84ce590ea08e46724ce781ca26fc5d54ce589461b0c35f81a50b72233c1438bd3012a027c235842b07860b045d886910bc621144638a2d19c7039429e4bd598e22f54468449780361fa424b4bd597aa230250fc1b7143d2f4e3618bd30d7d33864aa86c097ab08e45dac4a30d861afc0d28bd5176a178c2f98023012a027c235842b19bf0f0c5d84bb589461b0c35f81a517aa2ed404f8023133a11ac0188c2e976b06942518427085610f41cd82ed00460adc5da4cdd921a18344884cdb890e120c4b74cd9845232e60f78cb88823104429c4adb81b6038456d49f1807627c455e4cd7880625a266ac4831979334e463856d119133460728b3514ba333e29c894d070a25ba666c8cb19971b0436184b712a933262ed801b103d331e1ee86070ca9331618b84f6966f28b45178539166e0812661c4090fb13306384879e997f185c5c0cb810d1d11ce2398cbd87ae13da65dc929190e220265cc26901c2080265bc1350266030c0884cb5979a1afa659c409129d320649783dd11bd31fe3da872898e3320463f8c70996329842094a819502210a64ec3ff192931c664e8909114a07bc47c83ff18e2245a657c73d0f8d29063068a411659327644788c303de14846248405193a329c4654cad814612ea655c4410d412d465a88b2c992300ec238841498ff320464888d118fe234a654c301147931fe44788c51892230c63f8874994f185c3ec8ca190ce1b3264fcb13119931fe20281ef147a1f6439e879b10ce1de43de86d10d9a31fc06c851f193e3284652c8c9194718344664ca18bd232745dc830105ce148446f4c9f8c2e327628f88c8992332444474c9b8c16253a64cc869144a2ae2648c1ef1922221c43d8c97880a32563ec8aa6992307bc64887d9192710144614c91908a321c4674c819902231a647c1d70cb5323629b894d0b8225ba645c29312e1322607281ef080a1f6443386d10f361ef439e877918fe28f2643c2290d1d32066248c81118525b64b681da990b15bc3514c81918a223c43a8c8103de10143ec886719071b444694c8181ca07bc202873d0f361f6451e87fb0fde1de43de886718fe320c6408940990703940f7840508ae13e411f804d040d3206072846f18c614da63fc2930d9a) (q (ReplayFast.packedGroup 6 0x22fc22383d708460b0467748279a7a128c1148ab9108a28bc5688a2d1a8e0a4c0f7882705ce10ac01a8d8e9b2328bc6c7c20501b636363858d8b880e1f62646c4cb1a4e014c6468c511185362608d821a9b0f07bc6bfc4050fb1323611481ef0472128c2328467157221145178d83191a333e3278702991b1b446c2842b071a0adc55c884d0fee08a44228a2f15a228b46a382930d9a07bc22382e7104e0e84519836f009a080c102826701ca1b1c2ee891c904f009c4138d7f123a03946678c8d0c4935fe1148d7f118e1b1c1338ce69b0b024c01880469b07128c211842708ce119401a8093006201dc15b838d040600ac133836f1b0325543634c0383de300a6bfc5e90bba231c4658d7b81ca3232693cd271189327e0f78c9e9af334f46bc837f12dd349e69388751af623026bec5e30d8d35ee2438483119e00ec11381ef15722114517820515b61f62601c26b180535e63658d3d0caa0e1c4b74d73929a35b63b581629a4f132c43a88c10da20a4c69388ce9ad7036c1024d279572349c42687f71a292b460f7826b15a1349e01d822703de2ae46a3884513d628bc10280db1a4d351e1148d46991f18546474d3d85262532661c7eb07660c7a5eac5d50f2d014e029888e968f1b4414986b30d5e13dc68a826f070225c2088c38b07ed014e02988d280ab0d2c22a405380a62f540888b4710fa21ec23a84c916aa217c3fb805509f12d1e1138110943f12145a3411180a607bc5ea826d022221f443d847509922d5442d885f0efa1fdc43182028223044446244f583de09b423d84f48fc3244c4df8913167e09b40f7891311f608e43f08b55070e12044fd8cc31aa504460298bd5022233ec53c8a1f0ef21c844ef88611ad61b4250fca7919f607bc1368239143e1b444338a010f0e1f845aa824d070e3532088c1110e4221845aa8cf188ea230a088c29303de09b45d58cb901b6044423a8b5510aa217c3cc89df0fee33c2088c1111ab134c665c80db19e335c4590c4c91a2a13dc4a6896f0e160dd42048454944f241459f89bf144e355a53cc47509922d54348ca7f0da1167e2428b5510b6215451289df0d2229e436844f596aa216c3be8978825b04b447488f5063711d4158412d852634c2029c0531116089c69e80531116245c22481ef17aa09b40968cfb06361de4390878510c209341258b551ae61ac218dc8f91ace24fc67d81ef04da080c41b89230636216c42a885f0f5e1e143fb824d0b3e353218dc26d03de080c01a8cfb16aa11bc2448427085610f416088e7001e354c20382f9063607bc6b642b1967e2d52096cd3d00a6222c48b81ef17aa09b4158893f09ea216c42f877d0f5e1fdc10188371246167c6b8812c8b3f12242cf412d83de1df4096888a8b3f00d447c859f087a239c1eb804d09f9167e21482c105ce33c447344f591f2222c158893f089209b45aa8c0b0d6212242cf877f0f02261438e87b10e8a13d42e385d5126a148449144f591f225bc27a843d11ce003c4e881b9035e04ca4e8c94d0fcf0f4417e831e89eb11bc21384230fce00d416088e7001e13d23f3c4230582355459089228b3f11bc0f78bab1972080c06d8731006a1dbc213842b087a0b04473800f1aa6101c17c859f1a9a094418dc7890f5e1f5418d84f3086d167e0da81630b3e1ccc3cd42b1967e2d54605846f091226fc13688f919ce248c0f78203006a10ac16082e70d22239c422884b0f62354c007831d05621f62029c05311891dee0f7826d16aa1ac41c389d109220214046824d04061df43c4474383de09b45aa86b1070e1dec2488089011a30143a1805a8923124438a87e68ef7038465c818b0ef604d26bbcb3f04da07bc5aa86b1144e1e246b0808d1aeb26fc1014d61870e07bc13684910fc61fa43a38d610035014e22481ef17aa09b402984cb0da2219c500878716aa302c358824d049635ce24481851a9535be6b78cfb83de09b467d4a7b94f611246b7c1ef04da2d5424484cb1ade1b4267dcc0b10b621543be878519f535c66058a4d1809287e26681ef04da35ac42a878513be09341258a1f0d9d35ae26681ef04da2d54358848913a225bc398894d103a35ac3678d6f90d2219c3be87871adb35341264d6b83de09b430f81b70c2a092c2ec87890efa20da4e8c1ef13a135a647a82291acf1a440f7826d108a2804517878716aa302c12684891a99014e02988749acb217c3fb84f8997b122465e4d5d852607bc1368691108a210c5008a2f0f0e277c5aa8c0b0d622eac244818f099625bc38a87290e621b344a6874d0ed22074395861300c6176412880df02c5014e5ea822700a50d3630b892880a71124029811184da07bc3be8203180a2eac06d8cb90eca0a4c6b2885d10aa217c40a878513be1fdc1a686cd0222353439482510ed2357438441118d9a0a4c0f7826d0912345427c84f7004e253402c8c410eba1dd40888cf6869b0a4c0f7826d099a1b2c39c894d0e1e25bc67b834d0b8a16826b2c26d03de1df46028b55091204b66a984070eed014e22487890fe6216c4348d590efe1de438e84cb0d9a29cc13686b116aa1224605829308921cac6b187eb0766184c27d829304da04b4070818b00a604d2096c1ef0e521cc439687470eea20740ed85d901ca10dc029840700c604b438780c704a1358e149872f129a1d345aa848904da) (ReplayFast.packedGroup 6 0x17cc5044d1385a22b523f0cd3111a2344c4678ceb119a1a3c42189df0fc136b625686c29b57181c3674da986fa322a6d3c3df1b4b006c3e24da385a6172c6714da190ce2c4a6cfca25190d35e66bc88cd19d6233c34788451096210c5178b710f62277c21a88be9af333ac46688cf0d1e21144258843117e1ec44ef8d789b071fac1d8831e886b2b440078cb909aa360c3678615129a289c1ec84349b071b2c64583d90caa0e146774d798da21b341498613129a28bc0f7800f144e0f6418f84330fb1344e46682271af2344c2618845108628bc4ef86cf0c0e1834268822703de08e46cf88c31b06230401d820501ca231a6cfc22703de08e46cf849d1b06368424b82671afa232a6d0c8f10a4e23ba6cfc9010a4e23fa6bcc227119e1a3c422884b13d628bc5b88cd915a2130c0f7823909aa13446bc88c3157e23046c1c4391b05367606381629b3710e424c8d549b33312c3474827904e1b326cbc56f0d4d2dce30a81d716e536562458d9384e21aca6c7c7f317a232f43944d7b84de35de2e886b09ae313e45d2cb9917492bd652385c915ea14da6b7cb991adb1fdc5d34d69967a1aba099c1b1037604ca0c5c1db031609bc358482985261c5c645882904de18946b3c5c70d612dce5b986ce9acb04242ab4d63856e0e341764d5d9b0a10aa698cd31111d35666b28b549987330c18c4d5787b60e1432a4d4d8c1625326a5c401082534fe02e82509a63014c4694c8985f234ca60bcd8508cd2c86251842694f311ec246848f1a95293613681ef092e1c844308b550d62123424785d109aa322a405c1ef076f09b424b412d8e621dbc13681ef0259014e02988c485ef0a4c0f78227144e30144dc8d3d09221cb406d83d30e1e0bdc1db4473929a181c6b6405390ea11cc029880a92f329345aa480b84da07bc460848516aa216c3be8497844e25e2096c9b91a9a3222029c4730d5604b402987010996125a17fc62105fe202c52e4497844e125c53c86d110ce28046b7449783de089c6b88293092e230c23a8b2116a927461738428892f089c2248c17092e1b3443488670efa280441b88c70ff2274445f449783de089c6b8826d1a621a9c21e88bf092e216c42f877d0faa1fdc65c8cbd1916354c1d98d33880e10da24bc00f044e27443bc877d13be125a4e8cb550912003c14982271ab2289c3d789d09a6309b40f7856f194623245d985d50c42174c6454c1784da07bc34e8c17040620dc01a88c7084e11bc5aa88550a3e148467fc9df19f723245f588ca982f1de460b844905261de4390878513be21843958d63119629742cf4ce996aa2cf427b4cd188ea2d52590c85b10aa217c3be879913be1fdc4dc8cb901b62c82661ca730f55322612880db02c5125e3c4885b1aae1dfc3d88cc31ac511ce43a812d00a611cc24b88d098530ffc21b44978dea125a56dc2670499125e0f78227119a125c434886d0efa1fdc56888c1099600ec113877d173208146688adb0eed2cde35c8464892f132c3f04473892e11cc4684a398f321fba513c22715a232e44b7447380a604b437a8a27002630a446184c9119a089c434877d19722b4443687f710d62dc43d78a39117e003c1ee8473063e196c4b781d705fa253251cc867044e07bc21e8a390b022cda51cc8691012219c11381ef1912232451c8b37918e039459b4a3985ce28e41a14c899186132428f8c89118d32361dd83fa944f1bd446188cd09921f8658987e10d99125e4688a27025a014c37a8c8d0d9e21a4435886d0efa2dc43fb88cd0892102c0f78239044e2b4465c8ce9087a22fc26583dd165a125c32a4ce9844e128c21384231b0600d46c28205040611ac07282670786231c67486c6997730bc2354c8d80a604b4614c6f518522332513c22700a604b4513886b16e221a43d7877d11a20a4c37a88cd094632e40f78ad1188230a467f85b90d8e099c1018035084e10ac21e82c119de22fa622c43d1aa930a630387e0944f132c5134a7b89462342513c6cd11a21bd4413c8cd16261f8630688cb0b3f149c464431b991a1192096c8270636221c1138913110e09b40f787e1025a23d42cf848516aa21543c289df049a092c3678a270da11f86489888703de29ec4828c4514f22d54149885b10aa217c3be879913be1fdc69889b88637209c18d887d04521f8465d88eb1a6e30a265dc40b045211246bb431b84560c6a513c1b71a7d0c6e4e78827144e32ec18d887a997711246ae8a44944f209c65d8a27025a29e46b44cbb890a0ac2096c12d1a6632ea513c8271af6132453d8a271acd29ee2058cbb19f6102c65d8a7a9af7102c3688cbb0636289a56dcadb081a0f6c27b4cd18832105c2418ada993311dc66843b792de1ca44a689690c260d441db408987ba2cb404484fa892f0e1c24b4827904e32644674827904e2312668c05f08ad209e41388ce999f003c18e4827904e22241148ab9108a28bc5688a2d1a8e132c36882930d9a333c495861719a224cc2908920999f149c4998ccf0a3e2482693c0af0065333e30e8d7a904f209c43a4c8d815e11aa413cd270996014c6468ccf104e139a519c00f1985209e2518ab9109a1fdc4228a2f04521b4436681ef104e1874519804d0406081413380e50d8e363c2ee88ca9b1f24bc6be891c904f128c55c8229108a28bc568884b0f62351c69e896f104e)))) (q (q (ReplayFast.packedGroup 6 0x23341e98227025a09b40f7843108e604b42268779086911365aa847b16e510d6405812c886300942698d40825b09b40f784f1086211cc096443189a6288453f877a87a7233402a84f107a610ec21f8227149a2354268800f0e86216c42e88550efa1ebc5b889df08690f4e02a88cd149a089c02a88cd04da07bc46083d310b61df410180351b46371a1e9c26d03de13c45aa86b11af6173c1a58c030ef210c439e434b8922134c64542c38f1221a41a5412d89a21dea02ac26d03de233402a86d110d2219c4358a010f0e2dc45aa86b11af6092c12685cf0b7a089c3be89b901b602143b284f10e6225bc3b787c302c6009430a81d7036633e432d4055919a089c149826d03de04b442d88550efa1e143cc89df1372080c65c86cd1626036c309894d0ed6058c128808112de33dc385847f19660152096c26d0d6216f42e78b551af60a4c0f782c319161cb430986cd10d2219c3be8787137204b406d870f08121dda161c29303de300c042877f0ef21c743c289df04a21b3430986531ae6036c063812e85631f8469882b107a6113426882270bb21e2c420885b10aa1df44ef8b73137236c451088f501b60b0c4a648418bb233bc3c5c4d1044e09b40f7878b10b61df44dc80db108213545c6478b8f161354627478b89e223d421c88e3001e1d0a226c22713d20f4c13681ef1a6a134c226847390b621543be878513be26e465c824b1b621b3c06d8472889b134c13681ef16aa35ec226847f090209344b7878b129a21bc6d84d3587a6176413681ef120a34d442d88550efa2dcc10188f5006a368a69ac3d319df09b40f784f10ef62dcc3bc849696e7277c6d88a211a8527a611389e894f3172432a49e987a617644f4872110c22d546bd8a79120a134c4df4a7988de130c5b984d514f12dce60b8d5a93d3176413684d113d10f661ec865493d307bc1018035120a368c420c49711e9176613681ef04521a3c4228843140228bc3c389df16aa1ac46bd82011b62173c2de80db180607bc1368729025a1da42268d3487a709b40f784f1126e08a46738c871a8e21144218a01145e1e1c4ef8b550d62300c1c38731103a176417b834b8496167436742f7908a28045aa826d0d620e1c517822918061e1c64584d31a6e3582158c7e104da07bc69884f10562373417b86d110d2219c3b2877d14021e1c5aa86b11af6092c12685cf0b7a089c5b942f7844e0bdc42089b901b60d2c21c88e3001e2e3430983d305fa1b344f4831e971b0a4c69e82c38e7209b421c88e3144e1c3c2e783d905861ac45c68cee85ef08a434788411086277c36882f70d99373613689370452339c6438d47108a210c5008a2f13be2d5435886d10d9a300c1c38c8b0e62187440e85d896e702144dc80db12de1ca43e1876902c600940eb8b73036633e667c83de85ef184c65c826d0d1e21145008b550d62300c2e78c8a856334c43f082b1044e0bda627cb551af629e6247848d191526fe23f848119150bde13681ef108232e417b834b0da221a44338a2514021e1c3478b55049a29e447a434b937e10141a5886910ce2894500868f16aa11ec47a434b8d9a184c4dc80db197234f4627868f11ea339423d8c8b0e162d541a58dcb90aa1e6422a49bf852632e413689bf10d2219c5128a010f0e1a3c5aa86b111ea123c24685bd02592a061ff8a80937f1b343098b13052626e406d8cb91a7a26fc422868f101623d26e4cb55180b1e2c43049bf83de09b4500878716aa300c67b484184721de439089df109e2c4c34789310a42210217bc26d03de13c410180351b460bdc368886714022d54237842685ef07bc1368203006a32e42058239137e21a4433886b144a28043478b5510822414237847f085a0b9c17b88e2937f1b343098b13052626e406d8cb903de09b460289bf080a372442a87990e72322c387847f00a937260f78c050c260a4c65c8b5508fe25c24dfc293120a1a3c69e88450f0e33da158c93704da07bc15888f3190e21145178496856308a44df82b1143526fe11489be856308a41368ce7123a07bc10180351b46240c41488e105ce10b423782b090531014114868f108a210c5008a7313be2d5421b86cd011a11fc18082fd10511f863f088749b8b12b42134ca387fe21e23f0c7e11a62328c46884c304721bdc6e2843f1b8e127435f86c3178e06941438095013611a428c83b907f1371637b84c3047237146e3c4d11185371624e85170d7e1b0c6e1c09b1b7f06941434db9864e0ad41764da38932109a68dc3ff0076346a651c7e11a6223444668ca3087610fc46088bf044e00ec1ff8dc310d21b443668dbf0c26231c69e82d11b72368a6e1c3ff03de1dda6dfcb131b7b14844654d0f85760f041874ca3919a328c46380e50dee07bc11c82271a1e21a45c9877d16d62eac1028267007633344604d0f844e039437b86cd162618344648c7d117e003c68788c100760b44102877f130a1c7467186530269343e2568ccd0d7e2f1c687809b0a2e14741de83f899471bdc6df85331b7a21a43508cd3117e328c6e0c80914d936fe2c086a09b7b1b3465186a093e70b444f94dbb87fe1f625b5c0e516d536e64f784169b6f1b34589860d12491f863f088749af32b5452a8b128fc31f846bc4da383de32e4672896f1b4636d64c2873a9b672dc432a4db1852636be30a86ce9413) (q (ReplayFast.packedGroup 6 0x2aca6e9c5770d4d374638581fe9a3f00ec68f444d807611326e7c0e51365373630e87089b8f1fac1ef4db58ba6338c6d6c3830d5d36a60e381769aef09cc6bb4d9f88de309a6cec4a30855364626486d11b1b115c1488d8380ba097a6b9c2d10f9d358624686ae9ab70ebc3c6c2ab06ad09de38a878d04ed351e27284649a8708940a74d4184560f4a69bc6ed0dbd34d61be837f163134be047808b160504b626a812c99f3136c3714cf78452039438c4cef816202bc1304ceb89be2662548ccd70ea603a205ac301001e00ec1ff877f0ef21e043d88a730e3e1d1418f8ab3082a2a441e784c308de02d4673c5190d32145241dc83b04051c8e1ff8722991b0d0c6468346996f0b440728ba8990f35a45964c6398f21562627c2a10dc130f6056846c976716343534b8f81ce037c01e8b8d85a634ba5c1c73d10a92dce1e1846a8a1302fc05d850901521b8a5b3c0e70a6d17fe00f801d0bfd2bd65c18558949f0c040078559149b299c18f4a338b0e0d1a518c303060a253a4f9c283050a008a4dac6c10d7e0a0c14289b493df09fc1408bcd00460e6c35f49e9976a128c36186bf04fe0a041cd8022939b01b423547cf87fe00ec3e78416932b0fd41a2486f856a0c4a430c3f50a39213e12f819704c9210632a89d70d1d20a60538514836706cc06381609037097c13181c91819175e2eb8534901728b441647e39b6a2daa3f0cda309323614233882508d51e2e25686bf0d8606943c58023072e02ae289851d015602ea3c5c09f1b891e161bb82d48ef7027c011477383e21dda3b4c2730ea31754358474383e21f62218c5c90c1a1d0c36784310ea215545388b8f100e20241c18a2d140220bc29b86b10caa023c0c687290fd61c223a8c60d0e861b3c21886cd0b921d44417882d1726280429b85350d5e1ac41c1808f031a11ca3b2c23104351d4630687430d9a0ec418086cf0862172432a87090f821d4429a898510ba1abc1bf84f307bd1d461d8837d09960f7a3a1c60d0b9221a4433886b172620245008b710a6e14d45238af50d5e1ac432b818d070606b40478bf888e725bc0ff44318c1a17240dc81af148e201432b434b84da11ec10189ef08290bde29482d98a56002a0ffc3b11299076e08c823302a5062e0c581db04da07bc11383d3119d062e0ed80550c9e34c40ff834b04da0a4c0f784f1044e0b6421c818b106e32e4101891f11b6321c007884505ee28044148742869713c446788c10872089c1368293190e351c422884b1086280451787b113be2d543588ad1070e147c1a5800f08621b346c1826d190e21145008b550d620e1c6a38c8a886328cc4b8434b91ba322c1a58a5c83ff076c02a8d3119d6233c1368ce7118e23042788013086222fc007868f108a212c4218d4703fd062e113826d03de1dfc3bc87210e3a1e14430884f16aa1ac41c3868f11c6247c00780e515ba1754098813503161dc43b9876912de02146ce825085b323d467388ec83ff0bdc50087b113be1b345aa8743146626fa0edc0551a62076c46881ef05b2099c0ff849707fe28320ffc2d903fe11cc13386fb03de1a84113857b118e318c5d945d78582108a16cc1ef0bae1d4421f88bf044e00ec1ff82d9118e03944f947518df607bc3508227007615ec2c388c7117e113607282d1040a279429c41ff887623020edc0550c9e07bc69881ff089a099c3a8893d0452076c1e988f683b7321c42189df10961ec438e8845145e351c1148ad103b51d46467826703de08a46438845145e080c01d82670452339c46384730df217a435f449389a61b32239c4ad1181113632781ef089a24f41148c871a8e2114425884313d628bc38e87b113be2b440ed88f7007611cc102892101b62afc249851f1256194e26a8a5c83b70a4c21c88e5001e194c18082fd0e72009c3ad877503b632da329c31f063a1fac6d4444d919e11342eb45d98b7214da2ebc6f9153a23020ffc0551a6207fc46781ef0452175c13383d28baf11344684493991634f41c18c71082d11362268473845207bc072868f108a10465168a2f040a10443ec444d85b2231a1c4c4d111f90b6637c8a4e847f100422b41ff919e0154698823f118208a40ff8ce7089a1a3c11481ef108a28bc16c820283ff08a4149826704d609a40ff80e50d1e21141c481ef145e081416cc0351b46134448341ff84ce08a432784f107122484009843111ca003c347884b1086213438e87b113be1d146c1872f004e1d443ba80b903b6016c0ff8c3c847f0154698823f118208a467380551a62113411481ef0d1e21144218a2f14e6277c10182010d9a00d406d8da305b2241a226c6f9095a1afc2f488c688630fd44e643898df236b216cc405086e36341d98d3c847f367c64388690d9a1f7c11f826904d6210c53982d9080a10dc22d845707660de464542d984d209ac133822903de0b6469e8431006a23041c48da3120e10d637c86c28863364442242d9908629cc42587b10d9a193c30e83a9075e0ecc5198437080e0b6447b88e911e21be451842d9908a28bc425822909e210c416c8205006a109c1c4c4ad0932241a16cc0db01ca1c3c4b4881b0e5a1e7c2eb82d9071110c64228a2f08de124c3f1896901b6081401a842680ab015443a43d3807635d2158c995040501460288206825b184c17e8b6680ab1f8469882b100aa) (ReplayFast.packedGroup 6 0x132c4c083ff10d2219c4368b990faa28043fb8b19160610dc35786b31c4e0b4c04583050baa36926b4c6830cfa0f3c2dc8d6909ed28ce519814b8296004a7aec3ff172d3d6e1fc85129eb30bd45b04f5780e204740054f558862227a7a9c85b17322c627a8c07100653d3e30b8ac89e9b0f1c2764f4b8fb2219c36a4b4196822ac20d5c4851562217440a89ab16e2216c5c985bf0ffe14dc32a8657059603141ea81ab129d1d4e4b487529e93032c0b14f4786023d1630b8a709e870b447434aa587fe2a927a0c38f06dd3cfe1ff8b830d5d3cf645880e510e53cee2368465012e01da79cc01d0981390644f8e411135287e50f88eb08f623ea4b3c40301be259a79bcf3508da119404b839509813cd61dc838b07f53cce145846d08ca025c1cc84c09e6334ec59d4f2f822e086a796c09f051d3cae119826501a60482793c2a11e4d3ca631d86de9e4f18f43704cc387fe0c0416883dd19862aca792c1d10c8d3c8e1a1834507260bc2790c1cf005d191650f86ae831707dc0c5444d844e11321a5c40106950156364805480a707dc02946438b862d9a25ec643005a191225cc4b9003e12f23c7c2750f1d062e091818a869707bc1a5405583ee0152029c6c900a51ea615787a88f0b0aac3c24c6d838e31b273ec5451cf938be0678e2e9e3f0d0c1dd83469e3b0a8c1114f1b8606155278cc2e708553c5e00280f51781333e1808cce9e2b1f744a64f1386020c6472f87aa9e2326445364e8f87ba18147474f0f90962baa786c48507fe309a785c29b04353c2600280469e0f2f040028e6e9e0b133450b4f03800e01da6b7c85b1ade217a780c03516053bfe2428abe907709b441d4efd899a297277dc22f041d2aae2378aaa9df309b43584ef7819e040277ac27d0d8d3bce51685349de308c43514eef908a280458d4eeb800a3baa776c443067d3bae0668bc09dd30b4424287fe9dcf030c29b4ee58b762c22771c79505293b8631186cf0372155a3a8c26f0ea12dee5bd868c8f471e8c3ba4edf800e011a76ecb2b0da52d0e5a186ce9db71a7410e4a33946621bc1a24ed9870e0e0427e4e898d1a3a244214ed784ca034c1114ed58b7e2b7429b8ed384ce03641074ed18b9a1ca2767c15702aa03340824ecd8bba1afa765c40509a22aca764c48108fe25ba763c00500ed3b161ff8b6c9d87123c35942cd891a0b342094ec185361d9a75fc3011cc21eaa5bcc29116f117462e886b10312195a692c3b51a49286653989df14313af65258dde9d77012410a4eb9874e0ed432a4eb786d6119275ac2270f9d3ace54586ce94bf0b4475643d384560f4c01d8a5e9d630af41894eaf8dda1b0a0a1c22302860872756c68d1d57265c29c4ea98bba2b7a5f2cbe513613a9e22384289d4b01d41314ea38b7e14da750c47f0d5d3a7e084870e93fb10144fe868c9d3b111c2114da59b4a0f823ffc5c90ffd3a6e2428b958b7a2e52747ce8f0ca93a667478bc29d2f11ec3574e95887a012a749c2b905e13a4603a846a9d1f20bc40489b09d1b2f0c242882d14022d72745c3dd05a2195440585349d13277c5644e87860229c2742c48505a21ffa741c2b905d93a062618e7f87fe2d8a73ec2b91c7935ae0f88d6a8e23277c50b41f58e2207d273dc34510de0d1a73cc0270eba043a73bc5891ceb08cc3514e7384fa0972738c5bb0b4139be10f8df1043939b600380489ccf084c107809f1ccd39ae1078e6984f209ec0114e67834a008a732c4cb0d9a10dc1d983069b5f06bc6d749e78aee279a731c6af0d66173c13887289cc326dc5398e5f086e18842038c629cbf26dc2aa4e5d846a004a72dc4411cb3004c1a04e57873a028c011440988121c3a68ac4c90d1a210c42689ed16da277c3fb82d305a21b4468a84f7037a2fa272ace4f09662f2c5158e5384fe1b02626c45b08aa02146264e518e9a0182727c6c30d7e0a045154e4d92aa0a143614e4b972614e2724c3f50872144a574c5d315d11e3e1368273052a1e3c39443d1997a13dc27c83d1010e25c2723c68f132e2b525b9cb7308cd39161ed84831c4d390e04f80469c83181444e4d33855234ca71fc04708552e3e5c78b029c7b0e6c1764db39b66212a71dc60516c538e626886cc9c6f06740f44e35812a01da719ca8b0da138c62568ade9c5f06540ba4e2d812e01e2715c225044138a61088215046a0402713c4cb09ed389637686be92c70b4c16589629ba306e46e84733938a0c0c1ad873281c7038c06e89649c47037c0f882049c43161c70a4e1f887e31f2543ca87082d38761ff89f5807627d270dcb3f0d5d25e64bc89b89c331bac3704e1789a22c4a4fac2d113ea373a70ac43f0d41384e1808e11880a131421b4e0f86020b446674e0d87ea28ca705c4810d65382651884369c0f09d401b82089c0b185c3674e0385220872700c4d10da137fe37586e29bfb121458c4dfb887e0d0a0edc57703b537de08c8bd91bee053a6fcc63b09c61b9a6fbc1c303d137d637386670dc537ce0e782229be307340904bef8aae09745f788069bdf073c0904ded823e088a6f5c30318f137a609082229bcf032406182009bcb0b144b24de384fa08526f0c47b0d65377e200847b0829377637d8a3a9bb70a7412e4dd982e209926ebc3b10aa937560b8829d04c935460bb826281c303846a842fd89aa0bf421b49fd93fa))) (q (ReplayFast.packedGroup 6 0x41de48d8617123141b683688a4a0eb1b3c4348b93144a14e4346891e9e1b3c34495433986722502836c93f1116248c0728eaca0c7079c37f86809e1b243449488ef1e1a226a19cc93f1116248c61a8cf7114907a629281e9067214ac5b982570d8e01b412d829b058241b426184d90a5e41d42c682e3004603448315075a0e24182839c2351fc141864729061127141c64298f45101636dc4348b93101214d448d89191362236a837c235041d202e48b88e7126a24b4616880b17853d16429893b124e24bc48e90431e8941b60f4833916e6095c036825b00120014232835d05da008c19a858d084e418c0798046a0d725042658914a0d3419c218904ea0cf132c48650659276132c4885063805a07ac0d343398a4a0ce2830c94112662454495905f969a26c282ec93b124e24bc821905b8c2e2d8282cc43720af232418088bea087249c18088e0867307a414d800905820bc414582ef003e0e4c193857520860ce2826c91b1fc62462823c939128224cc49089150b7614d452a8af6a0871364297846b04ae034426180050d8e012410a9043114624e4499892111ee16ec1ff8ab6a0870a44821904d10ce411c6db8ff8a09b413447941e98a4a07a274dce9b126d3fe648b8dfd11f13a6e49888f51d36244a19cc52f097a0f320f4c29b00122dcc19c835d08c60ee4176833503d23fe428941e9853607a45b98257067200241ae82ed066a0da43638291058214ac46788d110a6415c3468853108a14f45168c2d0bae413a82bc93b1222132c82c4d1d8996244a19cc1e916e6095c363806d04b60a6c160852f08ca130c82b82e30046412c14884c310a60ce482c453d908a210c51689df1b6e30b219cc85309860a4468e80d9067230b429e8e33123d34760d381d5067230b4368886910d628945b8868d1a3a195a82cc93b123a1b4452a8534a0af14ac2c743398ff626144ef884b0d1a24c46d5893e83d30a6c00482c105e20a2c1778021067207a282ac7030d7d414e4998ee51241413e265890a83d314bc232846b09b2095c29586c70986412c2c884c320920a4482681e901b223244638ead209d07a614884c320924134016811510a607a2828c485121507a60f4814f044a231c29a89851096232434b904f886224fa826c93b124e24744888da50da1412e49c8941126635e4490504991da23e44788d7911e5411e3e387cd13be26143688c2ca08b226c450889f113a2f94448504390a62804820c6af118240fe24288c4a07b02ec28a4ff986ba0014233825b04ae01b436386fd0b0216340688ff8a0770a04011503986fe12427b8ce691ee140de495847b11fd0c6618083ff06321ecc3cd49db8aae276c34750358e6e201a30dc10b0c36155a819c5c91611259e4d9841912ce104a818c2830be21b02817cb73176211aa816c4a31a521afc2f18a09012a027c815cb7308d62ec4215405f80be2592814c28b0681409e3758feca04b0a8c27086e6a04702bc1328c13032e05da810c74700c1407e0e382229c3318dc70c501d84da2ffa80dc117044521262148849008d406628385030845405e26f8d369f7318fc7dc434b8076229c1a588d0934b0f2c05889a4833f1a0c33d819f03cd40563aa872ca02708bc5ec5011813602ea807c22f1ff5403638286e2a01711bc68c500982aa054c0cd81e8a00f08bc79750059782012400e8100a007047c150821aa0030ffc51e4fff8b6e035c0ba4dcd8c3e37327fec61716c53fee08c821e9ff300b4015802300f20da47fb81eb0bee069a7fbc6790ce2069a7fac46708ca01b41b280229fe708cc0094c0f84fe303a757c4ad1d5d3fc62c6843d04661a9a7f7c22f1ccd3fb654e8ec919613fae21e8587129532c636086bf096a27ca58ac47105a232c458a4fe996d6279441b4fe7854234527f2c253049e07cc138826f12c93f8e30b8b7f15d93f86077820e9fbf1b0c35f8ec98bde27ca4dfc845108628044ef8db11d9226fc3098492937f35ec4df87091cc53b2642189df1b6221145008d7b14421c244a68ec91cc53f76009833e9fb719043704fd98cee145a7ebc263015a01e27eac6c71fa70a047e8c27f00453f3e1a789709f9b09fc5e64fcb8dd6393a72ac6f91ca93f2603c8023015a09fc7e3c16904b93f1637086e303960f2c0174f8584b63e127e1c62b0c5a00ba7e0c52d1f7f14bc0054fbd832209da716c26304ba02b47164fbb81ce14dc0c882009f730c342b54fb78bba16da7dac4a50942008a7d9c52900153ec62918faf8a4a002a7d6c9f30d823eae0d182149f53138c7d3c4e5005d3e963708fa39e42088a7d0c39b073a10aa7cfc5170a360e541fc4f9d939e38027cdc0a305193e662428ab09f2f15d472c4c138162304a7cac427085610e41764f93895612bc0114f918da62cac2ab4edd8c1a3b745234f8f894211aa7c6c63b1f170a8c0174f879f0e16da7c4c6290b6e1b847c3c52f1f0b07240ba4f83894e12a47c0c9f319c1393672686be9eff02841084f7d8346008a5a6c99110d62d327bdc3c105760db268ac6410dcd27b64f684710802183468a4f79813202ea7bbc5bd11393dd616883189ee72b742df8ab10c3e14dc574808f031a25c27b8c06d04c53dbe30b889c9edb02c47b5c0ad08cd3da61ea86549ecf0a8c7b2c2a1005d3d8e31a86de9ec302840194f5f8b720f3c33d4da5890a) (q (ReplayFast.packedGroup 6 0x7a44d2913985ba002a4d2cd63134a44ba89bc297056144d6158834d03d244ce75b91319316002a787c9851e1d43fe15881e905163a4487f464b8b0e15d4325512f8b6e096c235512d86d200ba158c541056144a67b58c1f983e00ba158c2b11eda0a941a68f6d056241f64a9802e943711942338d6321964252158c1e9069a41f47b6802d0392070c89382b91ac60d9400583350662109c86580430082119c26182a109da0ac42c6810301561bdc88c42b1884e010c01a81cd052244a43638267043e08944678a1b117a229434781ef056144ae48f893f218b24f48628928a253010c0e181c9039a087c88c8149046d41f6145907d224e00bc23283cb1d2600847c3512783a2311c7c35125a19a40ba891cb2b1c0944864c58e9b08c9447e005911d805e0f0c748501d917224c449e8937203a228288dc93511ce24ec5f2892c999f237c4418ccf12490b0e70288b303de09b41618ef89ffb0ffc7fe5115a22a22ea695cd2b11490d362a0834ca233010c0208289034e008a88bc8bb1282445602a88a2a22724d4473893b125a0c041ff860516c1444649f893111c624a47028301221f2cac57d510d916a16f445b510b926a16f449d5109917e23244d888cca20f34c445e51059196440e70288c8869b0d340f4902f00ea43fa880c6ff0d02163a87fc2b900153a6e15b800a869b0d347b68e9b205e1afc8658b21066a358c23286db0a0e43f686382a490172504405893aa1f73cf44464f6f9ede226a87cc91f126224f447190f792523d1e2df8f46986b248c4a088e7186a3a1c4964dc19b8221a287ac227106d43ce2df8856a10341d436888691726289484050ef9ac61192874d0cb2163111c2134e9ba1623db414882a521d2130c8778e9aa1e322dc41d889ea1df0d347b690b1054a07440e190e9005a13b487590eda05e432c6d150eb8a0a141c34050e9805a2ec423250e79096429a872c9330c2e24aa871d0dd0d021a6437f50b1a05e02b485884e31ec9438619a8446a1bf22d445888b91c8e22da86ec33107260fda858c34d205e02b48658465071a0adc85850db8cf2162c0818289034d42ee26c802e869b0d3414590ab2175436608181a6a1af11ac866c075001542ee85d834d03d2433415c82ef0aea14c286ac1e70d01433614d828b20fa0a441608465107200ba85dc2970699426649a893b218224b447387fb136e26c283fd09921821b444348a250d1e41fa1a6c34d051641f4152828b12a200ba774c92311f2239c4a0893b1dd2245a41cc4c309b241d4368886910ce2894500868d11ea247c498893d1f32244a1a6c28b08d60d340148839217615d45928e350d8d42ee014828b069a119485d84c30386074401690bd05220b0486690d10da221a45c98a250d1a247c869c93115aa24da868c93f151e433e491893515aa24ea866c6810df213b285dc6db0d7d0d3614581e908d611941a690baa19700c484f50bb8516119415084c305223a6e16088d30da221a45c990bb1785024604880ba94ab23d449e83ff1d350d3601488390386074485e82c10d0215c42c5858705221b6c52a84c30672234c1a686d101b221a4512868f044a20cc0188bc090a7214c35850c98052431e01684eca18b10c449b50c39516320a860cc2d12810ce652a8c4b06721a3c4228843145a277c3679077217f4214468483985de0bcc0038838a17b0cc41c982f29977007c010828c83d332ec0f48f6d214542ee42988d30da242e64348b93216f14d44634cbb83d23db40178525197542d6472893312562f9449c50ad90a642b449050b38d6222c41368898997714bc0148cbb001200148178077213e007c858d09505d932ee2928cbaa15f0a74852c29f005d32ee65d81e90516429405890a2a15b24cc2dd8938a1571b1c12b846aa15321a451290a78d1a233a852c46900e6428e14b802e99770024002854105e20a2c00f8cbb08c9320e36886cf20ca18348334a5594aa24fa1a6c4c3069a14e43fd89df19050d361a68922a1331fec4c289df10961b44347893ea0fb02c4056846883d307a483e9099066a00ac0028b73213e109a84dd09b214334c445e88b1116610c445b509f812601da84cc5252131417e2bd85831a6222a445e88b3116a22bc82f88b6a13b226c44b88a5113e2d34848509b9a6222ea84cc02b03d2002400282ed003e01dc5b95097925a2b3c4735095866a109a5e1c921178624e2849c1ef14d52f0e56a8932900b20145e15091913622744d88890a0fb149483e4a87950e1a32847c3ff11e542361ff88aaa0fb07a4016802b00120014178828b003e01dc83e82a4a0a34144476507d89c611a20f4c52503d2002483e858705da00841c6839308ca0f2c06a8589005a079c340908b8d36087a844c91b1232236c843c30115f5421629c8c2b210722740728882a0fb2dcc12b86c720fa14bc160829b20ea130c14886d110d22e4c51286c7058214bc840c68d20ff24c448f8c2b127941f60f48b7304ae0a6c036802b001211941ae8369078a0ee417683350ae2162c81e802305821b1c14886ff0d02066c83a8a5520fa29546cc8845108628b44ef907f12663814495507f8d9e41dc61588caa0fb39ac112907b0d2d2956498891f125224f47028a55185541ee421907993be232c70290670da141d649f89410d1a265c616434da0ea41dc756834d1261) (ReplayFast.packedGroup 6 0x428485482e3084e008c865846b218216d486d50c18086002a854c28b005e407c2db50a1803e0bc4213804520c708dc10e4d479ac60bbc8c2846b1a8e136c8744d8f92562acc4724a6992d2363a0bcc17922f64624534857122ea234c61a88ce9e1f40bc5908cff815e432a61ac4c30d1a33fc4214a6982f245ec8c481271ac60bb4235801f0d8e30bc5e38031042f463c2ca822f229a04f41104179a2ea461c8318179066a15c42c582c1186a130c10b891f126224f44948c2b0c2e29a210bd17909ba43b4160917909ba136461a8bb105e211ac010801f098630bc8658005020232ec8c68225042e312a61ac93f21823c3c4454179a2ea461c8319179024e0bb400f802109b22ec426e84c3058242842ca846b185e00bc00281e3022e05e40e98603186a42a436650a19bda00ba831d18722ea049c87c83310ae2162c26182c120c646448509193119d4286850883500160884066821308420114617902ea32708948c6c68f108a210c51689df0d9a41dc8c688caa3230b0483a5063952a0bc4145846b004202bc276802d0796418a87cc4c305820bb483a837321f216548c7c5610445463630b8c2b125543e62b990f90d1a21144218a25145a277c36886cd20ee3ab429a818f21ca30ac45a8925121e194c5e88c8aa3170cd41988512a30f461c8bc918988ca45dc14551879e66233c8bb846f230546166b182ed073211928c1c68d230321148bfca0121fe23428bec0e5114545ee2518a94a2f3126454a517788ca286c0158bb0a2eb049c8ba8df509ca138c29880d7005e035431b86e10cf2074a8bac5710c5e358c17682ef0dc21b9c00f80211f1e19e427284e300ee0014017915d82f215840e950ff918e2ac4465464b8c96183430389248c97249c30b892e86732cb445f41278572049a0f4c4d90799049e2a090ff03d20e6419c81271b720bc41768fb5066205b48ae852f0c9645ce1b491698532428a325c5b703a2192c1e58a6594ca002a8aec29d053e44d660c802ea1ff15040f48399067244f4093846f05820bc41768499094615d414d90ad052243fc4338c83226a250289ec57b0b0e0bb2882c1c90386069a869c84313be44126a8c8cb0b7a233241cc2971aa1200e401883911da23cc56a88f09073200c41c8ec521a5431614e913c86730ae419c50c3879a00ba19cc54103d245a48ae8399067245bc176857921852d6e491893b16b62502861c4a309320a4446990c3218a247a8b7c57f0b160bb219cc33903d245a4251846f22dd2a160588a84a2df150416085910a4e269219cc54103d20e64176857122ba45a42518421024e0b048b78338a2e314bc89f4339852208dc19c852f1be2087a8b7cfb522db39a4158819501e645ae86682629833138c31d8c18a2d307a48b3c5411529459601d8418a2c725d413f87031a5145860b9800aa2bf25d413f8d28a2bb0a6c093515b96ba2332093c541024d3c4e1ee8f12980b45046028b54940b28143465137800e0dac89b51599116125c4525155893e008a886d155221a1aba8abc3ff11ed4546478915111f145565aa889f16ba22728a9cec511ed454670288eea29f02840518214a29b08bc109514ba122227a8a4c93311ca24ac4d88938a1fb22ac8468b6ca1bb22ac47c805511251f263e48b18824f0ae409381e921ba43f4297842108be44fa8a1c0b1227b138c01750fd87323a4a86ec12703d20e646dc82b7066244f421082dd21fa452486e81d105494376297914321b945262979144a28f34c44535145815a44fa87ec1e9024e0adc19883991b7243f2602cc050495450e893800b08c200ca8a0c26d111d44fe019800aa1fb0a8c150904721bb306401750478c7600ba15bc39921b9049e0f4812709320adc82380b121f944ee3808a36a23f21a44049088a08f411c15b8a85054943766b1913b05d9428669888b5116222ec45c90fb0b7e2c22823c1e9005a2ec489d9046a0ff1a6c737504783d2049c24c802d21ba0e6420d82b71f6a128c23782c105da411c2c3858d0aea070c0e482910e02234c51b8c830512428443481a712422e4c06c8538a08f070c0e886ff0d02269215bd11f03d2411c00382b7226d411e09381e91f6a128c24c839905820bb4150904720fe161c2c6857503d614c406a80d701a2069c4de8288934b2694898caa721ff42b487f507f88de41fc5d6863f078a43465929136a0ff15c431a85310dbe035c0688679034e099c83f891f126224f48738985185541fe346884514021acc4685047805e2a1601580ad176211b24d2c91f127a1ffc49b412783d20a2c54a8007134a049c236911f01620a94058849d218d20e64768ec5123d200e40189850e3e212c3468b1911e9049e0f4839905e62a5485e828b08de0a441609131227e02c4093802f107213642c38575208e42b489a4127898611bc14881270b0e15d4469907f12722f0c542892aa0ff42b41489134824f130c14890d1124224cc4a0893d209615c42c5892b11123f8c83f81271d5943460e181d1005a02c4261846f052213b42818681215a1abc34890d0a27f07a489ec28b152a44ee0039137934a11b289ac6af10b621545c989df218214d483b86cea263001c4d2846d223f138c7b350ff945a28043578bc2934b025c056807683d315040f4434da23e44c2158ce69042907a687f8f6d056244d489b911d069a))))) (q (q (q (ReplayFast.packedGroup 6 0x36242ba8e88a3d7015444c51e9823e086a6c4c179217a10ec6d1854122f23624744cd6322e936260bc8331217a10ec6d1854122f2049c74480410132147428a869b09b213740178d8900153a262a08179217a10ec6d1917923c215040bc858d217a0cc48bc8127237246d4017843b1d12362473750bd8a82157c0bc82ef0b0e16342ba907f213605e42a082ef066a0bc400f90bd152a049c744821ca3cf049c3b35113a22623e28f0d175205e2ec48b3c02b219541fe093876702f10ede05a83b69d131a6c055455f82f2049c8b38e890ada15d46b182ed05de0e648ba84270abe41fa8b3c1790dd22ed48b386be9d13049c0bc91e10a823a246b182ed230a007c1cc8f8f09ca138c8ba8c2f005e109c592863d20ff1a643704e8991a205e42c6812723c215048f38767058241fc2378fb523d20a248ec885b17263a2484288c69d133a2429781eb0242040c0d3821b0b661a6c37051e988ba1b9c2d890c6a0ff163419a90e3084e45d42d8852f20fe1b828f3c6ef1bea1b8427284e323cb18dc01751e38462084c0688832a3c3049c0bc82c10a822a5417882ef0516161c2c691e123c6479447688f70ffe23ca8f2d1e51242222445180e507fe2ea28f2cf5323b1478e65d802122ea08540688e28a3c333e446088c5090a23428efc53d11dd477649c8485122114f629e892a99f31bc467c51db9d8a2302556c8d9121a21f4556889696df24ac49c891516de23928ecc6b323af450445351d5a292474e6a886aea3a322d445488b31e23212c30b8f10a39f01544474aad84522ab23c9c61715f62bb436681b907621cbc3c9829514da21dc0c58890a39b22e44439111031622828e5c5bd0cad472645b8055113d3dde7bb889ea12f24fc346884b1322425a8e3c8bb115e121445551c59a3a24fa88dd11b127d470e1ff88f8a3832b2445751bf91a646f665286cca377390c21351b989ba46de7558466a36b0da426c8464a36701ac01951b1918223446fe88c482f315040bc51af88ce11ac2718bb0a313243453688d88f9f07bc3e7515d91d6283c44b416384a209340da8162a2570c042ad50e1956622ca80ac3c51f45305e048851496b723bc55988d4905340540744327950e02345b64179864e45ec0bc8b5b0636358c19a83310d7e305c38184dd1052119a60bc32722f62d6c18d828b1ac60cd4590802b17620d9436389f309ca305a787c4d921652d6e0bc812716b6050c2c84b5b8a4e0c9c8bd8179024e46245ad84d91e1e0bc4017918f003e00842c886c7200e0a1a787cf0f0a0e1afa5adc32722f646240bc8b5b0b1e0cd478782f10516007c2358b2500ed2d6e5ad832722f605e482a4b5b864e45ec8c48179024e138c5d8917516b643845904b5b85e20bbc01780210af219040f6852b22b914f6242890c864f0c9c8bc853d09ba46142338335066220a229ec179064e049c5ad84d90a7a42cc2c8453d8a4e14f25adc32722f2119450d828a864f14f40bc82c10a4e0c9c895868d108a28b48968b5aa35b117c01951a98b6e00b40ba51a79f6a467622e802f1d1318f4623432782f214f48ce85270b1e0c9c1988c191d12049c8d341df83be059c08b81d2a34f139485950e991ee283c4514e8982f214f48ce85272352163c799833521d211bc2108fb5235644ac8d38939125624544a0860d1d1146ae07b914ca1d343a421351a982f2049c80651a78d1a211450091a5107e2df445851a5916e2d5444f51a3805e4686038800aa33f172477c519d8a7a05e42938590a1f342b487c50b3a03600ba7ffd0ad0d1a21145168a01178614d48594c6d8dce431c232453d82f2049c1608c6d1ffe14f48718335231e163a8bbc0f7041d44b646488c7209323446f4c4311199295677c88968a7b37a416082f105de42f4145801f066a15e4232853d0dfa02aa29ec4c32092412c52a89a50d1a121429e89109bd30b047ff912d22ee37a426d83351f52163c320919b8e0a1b82896d0ad05822a54145846509b643e652a89a50d1a21145168bc30a6a4142871d177205e33fc21350c7878a2ec2850c197042931b60bc812718d93ffe23789a49bd345dc817842709ca432a636d18f0b2105e60bc8c6d22f62c046f4916f0b1600841c682ef230a45d418d8b211d9a3f0c2838ffe9bd305e487c8571066a049c636917b16023b3433386f921422c848ba90e906d214bc27680291bd142868bd82f105160084232831b1fff431c7ff4d4784da0942636cd4702f231b41cc8a9508423ed48bc82ed066242847559170a1431bfc7e186810326078489685b698db351c0bc8c6d22de162c00f8021071a0bbc8c2846b22ea0c6c61780051f8616dc0ba8427005a078c87590e29d5701c47df4c6d9a8e05e487c8335024e31b42138eab214146666258b80a32f132c5c0519591a6464e56488c49d570b0487484dd230e34c445c88b121f6312c755868ea14305e487c83351a8e049c636842722ea0da41718331143613b48c382890a5e16d4850810300463fdc055519180464636020800aa30f010c7df517588ca33fc23550f98a4e1652636c2f105160084232846b015e3f0c2db8c6d0445351e0bc8d47073236e417683311832049c54a8fb521db18a46fa84e508ba311c01750e988ce00c47df50dba1960852854c0bd0149351e09381791bea139431486e11a8e0cd42c589530a5e) (q (ReplayFast.packedGroup 6 0x480c08941418226128c2378127058205042a0858f05ba05e490689a482830ae40a0504b8d1a47dc42241418226128c2a08fb50732049c1608179028245bc906884f00ea002c0b4904b04b948367da852f219a213a905c809144a3664494893f11c6421c4984cbf899632fa2afc8db0abe242a4bcc8851272247445b889f01ca089c4bc4caf96320ffc6574ba99752246a841c8a9115e22ac39188b29753420c5d45209918e481e35792058b922332901c399057244f2900ca8b23f940f60e3903c933709fc4cd51ff955247628fcc6cd10ce47de50090fe85e30ae41785153a2a624f2178c113024e05e41cc91f50a820bc28fac45f109e3ed2089c2b90225113622688a2a37710ec7ec50f7a15a43dc49c51af879619228d4c4d909ba00ba8bdc4852311113647288f7111211344905109a212232a87bc93311ca23dc49090f7122944968d4890ea17342b485c50f991be220c44e8e1d11e13f667ec8514a1ef181c74550bf9126039443c4fd18d8e0b7c7e84f0f9e1e237a81ec1c1034d3f1e13381a692bb237c4ae8f0f91e22494443c3ff15650a2e1de83cb0d01086e8cc86cd11c63704494411382f205047878113131611942a09185207a0a2a089c887022605e40938cdf1d223f1c35f869b0436002a840c91d124642245a6890aa0eb249449a88df121e24bc325906d969a29b27e3c1791e1e221c66f846b00da3a440a085411f8e30841784fc79f8e40f619a91ba9f8f30841764f158dde2eea10dc0d504353c3e4438179024e3c3c8908fc723f13c3e87c91f6910f05e417781790a5e435c0938a6902f1044e0898179024e221c5c5c52f21ae29a62318b8a942b139403a8dd52239221e089817905df262c7df41139e1e193c8fa917b224a15040bc8127058240f42618cdf08d60c6c53486ab110e162c8b782ef06e61b1c4f782590cce19e4089802f0742234c467868d108a212c4218a2d1322277c50a90891d5a14d40c786cd037a232430b8e4b9e2a176a089c11303a5221e81e91f522f615040a084c3058241b483a88a11262221c48f8e4b125141d66cc8845145a46644638f6f0a7203944408617110529a60bc903d19be0c6c2618f0f23ea45ec89280c10a82049c16090bf0b1646bc12e816f005e136483a908123de43dc34691ff14d143de49888e321ee247a8ffc68d108a212c421884d145a26444ef87f721121b3429a8c2b037a175435688df07a2243a8d7cf0f217e45bc010814102f240f466f846b00da0a3a534c8451096210c5128a01132229cc35890890b7e175446f890f191229a285fc541028205e48928127217e43e606b825ca17f0b04825c267118e412c4988949127940f6787917b02f244942a08127230a119423391f9066a0cc4863807300da05a412e827f033a1a0481e86fea09736644228a2d217e231a787c179024e05048fa8541224a45ec8d78cdf08d601b42c7831b209616447879054a097130c160904b23fe214c133825d02d205bc011802f05c6136487c51ff90b621545c989df185a47f632586cca35f1194233828b00da163c19a8005008e109a8bdd1fd02f244940a0812723fe2c048d7806d1f5218dc0b7825d051e07848bd51ff824e31b28fec179235e01cc2a091f5024e164463684e3216547ee498893d1292247a8fcc46508ce0e3403680229d3f3a7c3965125a24a05e28fbccdf21ad47d62938179205e01d416c51f39626181c5f94b6f84fe1b1a4d3c5bd134e2ffa533cb6f14ce45228f3c30312c9392e07286171c96295a8eec13d03a545f68be88889d7f47744794ccf8e6e168a5f6c617155b2b2455644eb82e609920a0c179024e13ac0a0839908423ed42a6ce6917da0ac210bc8df124a220c75f8cce8283479c2758141066a05e420f854d024e085a8f8c8c7231f16fc465454d8a9a0ba4158414189d6109c02182f709d6109c021800b02f213ac0938ef5084e0114021918f0a8247c41c6846505c600542ca831b072647cc07791fd12a20f2c0a0820f029a44020a0c595041644040a08220a3e747cc8fc518f824e05e4275918f084e47d402191fb23ee358c2ca8015230a0c6c26c800b23fb03bc017816f0226078c12e820b029d47de2138043008a47da8fdd1f5008601148fcc58f23ef0b8c8f851f5808601148f9c2e923e339a4011825d02d2002a275c179024e13ac1cc8a951cd2153412f8215229e01d402451ef927a25044958f1192662394788868ca3531214478517b8236074a275d17b02f2049c2758e9105b12526615894915b945ee2a08179024e13ac7488fc1217b14c484dc0d5044541fe7708970a0e328c457d506980e613742344b4996922ffa7a2c073005d3626036804889d70e341458e690a9a097412f82b100ea250c0b48e9a82f305e42a084eb22f61afc36386990d3641fc5e382f105da438c2c68575198f14bc73744eb8a8205e485e84eb0aea358c176839923da1a7c093821c8abf331c48d44eb9b1205e42a0855f09d6161c89e8d63003e00841cc846508d60c6c61784ed000a2c94016862b23dd13ae6c485410abe426c6b182ed003e00841cc84ea9017202c8308f4520d241c2275c46508d60c6c2758c2f09da00148d48b24a3df05d42db51eda2ea109a84dc1790b1a157c6c485412136157c6c4870102f20cd451b5179886222c26c4c179217a15048bc843b1b46) (ReplayFast.packedGroup 6 0x8f21f1c26d03de092a11ec31d063e0df41f1418b91a615f40c5892b1e2224f20c5c18b043615f4161893f125224c447188b90c2e444453688071322280439b886b0ca608f445c86b30d6211bc1c385c71916123c47a8c6388560dee0218fb0847b09bc138823d06f6322a49fc68d0afa15fc3c9c84b13221e4c4408883210e21da3c9c8c91086277c42589910f26232a162c2c518c51e4e30b8afb15da1b341d88dea858715240a0418b843615fc2be8449031624fc45e91071282222c45281ef04da13c41148d750d1e21145008a2f0fb22d5477c8cd9081e300c1c384908317062c495893d12662224451822905861a3a0c5d1cd0316227444d887115d60b0e42588431322277c3c9418b95721124422884b108628945008a2f0f0e26444ef91d116aa0b0c0c587931105062e136818b04521b3c5108c03193d0b0e440892503160b0a91ecaa90d6145868b08262843714fc10d523ba0d647f291cc64b0d9d48de39b85a0a46b47f4919c86924632024884522d9f6a119a6d4cdf509b615f491685430a4a148c9188e9d246643346d45233803a213c13c80751d7548c66fa90ab08be09e46d4522fa4222392916c29b1bea138c2918fb100ea213c12f828f003e028c915c36f1d21484646a848511b1447688e898aa2c72eec017515f89c63d8a855c25f08be37d210dc521043541ee8af86be8437234c83d821b21563ec4498892922c612744c584c309b213747f1802f020e0a5c11150aba0f6086c8b1921104361274363828104fe008c0a190ab1eda0d748515211a0f6086c08985972422458e8b19054a4231494325849d1dea1b1c140827f1b32008c42183ef13be0e7c90884c308c61b4c1488da8a4431b1c694849d0e0541ee469821b0afa41ec7d88931125248842618fe3020e088c1489110a44301d44c5897522220a44427507b8a86086c72a907b04fa083c112869710861494291800b00ea284c1489078a0f7150c2928523043639542bf8113244241ec91586bf0d8e19dc140827f00460e7c23191691b5309946d48222a45725d422f827f109e304c914d105005d41ee015802d0016447403a907aa4431494291800b00ea262c83dc975109e0a4483d8d98a42b09940e98f449c573bd407e89748437148410d4bfb8522050a10dc21b17f624fc4a085230a4a002c5538935221624ec500873716ba30cc23783491d212fee10d84490c9638ac5fd84c323fa21a4433886b10121cdc5b89221125224dc49e89310a823f8c2de85a10b4619541d18375055e0d5c0638c5497f7192c5fd85430a4a148c91482251cd6008490a800aa453192c347884313be1b3c1489227a4363ec2912c20d0065488e7da842aa42b01d490a898a9c57086c71585852446192c9128bfb926e24f44988fb12436262c148846f17f61b3a912c64b1f62486c1488eb2a447130c8fe886910122894346892911c624dc4d88930a443130c900521f8016119c232806d06c2008a90ec46f21a70d242324e2b8436192c86985251f6201d490d8265109e097c261815902ee099c0e38e2b126e24f44d389309c5738ac5c0521b80ea262c427825f08da3ed474980a324330e3c26050d3a1a6233a90bc76b03fd145e7da8e3e8677146419d8516a1a70a448695157a2ae363a10dc5210435455626588c4a12f3a4c7fa4ffd93be1b3a749c49b22a9086e749857d11ce15fc445893f126a24b410d84c3212e0c04346884314e6397c644861918f13a4e10d84c30afa15fc7fe84c31d262322905ca6f0da13ff649488e31262185c5bf8a6c9e1b12642114e938d1a212c421899113be29cc3668a5d0c2e237c4418c890602318a6b3c2731acd1cae36886cd037a11bc7da86b302fa0f4210dc8d31d26086c2be857f0e563c347d8472b8e5624a4471893112263ce630b8bed9b822b22395d1ef0d1a21144218a0113be2fb4492889b20ce2434366861f0e552fb6346884314e6277c425899117da237c441890f09960c043298c8918c53c3600280751316010c90a84a101fa0ac2749c21b093248425f6c68d1086277c5f64db986ce00ba4aec0211e71086e4698db90afa086c49488f511c624c48e28ffc843748442bf857d1b721a344228a01043647bc23786b304ce25742a18aada29e3aea4aec46f000a01d42369213071e482a10dc8d31d263c344ae8931238a185c10d495d9e1a366442189df155a1b2c30b895ca1a7434c6cc521588da0e3c73492139072097a3c9c7931c0936e66dc921193163ec2907ca1912e136e62be91ef0afe15f424d849f004611bc6dc920b9cd203f47358215044a00d4292903d04460a44888868f108a210c4f589df160645426dcc46f2416216c43486b31196099c90782911b71483e12e8195241b09740b4920ca20727847024e93a2223664465884313be36e688188d28a8324a457d893085e31abc0bcc5c9118d049e017807308d9044e0bc8113024e15047da8db902820bc4236807505720b620a0c1410a83044c1cc85411d254836111903da07a0482901c8eb07ba23528b7d1db119d36e6230884e90170fb40f4414182820bc440581270dc61a6c10e480b901605e615c817890170bc408983990a8236e424c916f09463ed409382c1240612f4405884f06620b7403a846100e6002c1e68169005e097408d819d03a5480e296920ca3ef0c44861516f8282))) (q (ReplayFast.packedGroup 6 0x87a0b5c4c31d6e079414480ed801603b40b581a6a4c7130c75b8fbf01ee119c018914ca47f11bc91f52619552497a8b2c8e511ee228c168868d108a27ac8b2525f88de476291fcaa9004e162c91f925d91ca23dc1688ec4a47f05f4464868d1182212c4c8884313be3b8442289eb0d5e174c91f414789860614013858b028e16e42f083e10d1a21145168a0124ba1bfc490525d8b721abc2378ff48dff239455d88f685df026c28c4147830a231c0c280270b16051c177852f09860f840f280210a5a002c03a921b08da0da437f83f70d020a647e14a65981641fa177c4c30a5a12643c1898b1fea01b424c9243022645840238f94828f130c0a382ef14ca3fd291bc29104c92996261852d246e05cc92e8a6509814976050806d227d48de261852d24ba48dc260525d80da028c1314a6586ca2992880c3f7220148de1b2852f14c93dc67b8802285df257475b82ee828f130c013858b028e425c26181e50a5a0bbc0b6852d08de497447288f711460b4491b8b6d04ce1a1c6a0525d96f648de0d38ea501da002a0a3c113028e45861f99236828f45840a3814d1cd5490e13c81e524854586734924300463a4c0368eb713164582921c16d01ee069a8ccd2511299150649489310c2e48743668b2b0a81425601780731ad7213c9164773886e1dcc5184d17a4861f0631083050aa9009e01388ce8a3b28b45ea897087c33ed47fa4027830a231c0c285951ad6009c27e83e10946177476681130d8e3eec21586f91b0a08dc721846716e6001427690c91eda048411043e1830a16546b5802709fa0f843e085e10ce219cc6088fb50a3a345c4644fd99f6a24fc02290948a3b10e428e80991b451f0646481850b2a35ac01384fd07c21f0468bc8751a2e36648cc88450c42188c5168a01118a223c4688c0b1b6a1da44b84d178d1a21144218a2d1402277c52e86d1052223445758dad17aa231429c88a695d739a451047c18226061477b859487c306142ca802709863f641f0906689fb177c1b283f105c612841cf43e1830a165401384c31fb2345c575884b132249444228a2d109a1fdc50081850b2a009c2618fd9062a193c46888c517aa36b4266894d0e1225bc3e0848b07c21acc04384fca13f119c75b821b08563aac84f525b9cd20a445104027804e232292ccd311161495e29a89630a6d49561d28554a4a717741b283f1094e0e7a927c36507e20e7a81dca21181e40ea7ddc9f30d8d009e01388748a7336546454229914645f459a8fbb0a720b2c11441af874a2fa2013c22d035e2304347884b132249444218a7313be297401386d09443097c12e806d249d06be6b58a21035d345e265887c94433aa48aa41af94422322097cd170d9e06bc0dc812ea497177c0899236944321d4575924b14422342928c10b0c46155a8a9c8f705a6454c926c3870a6948fe926923ea49f05b401152378bbe0d9424d839e9b5b280451685d31b5a14d2510c8c11086277c4228a2d17aa49345109223109626447708a0113d648da926c845145a488c42189df109626447708a0113d61b2c2aa83b1246d492e0c288c6a493413c754c49d1d51491e1b2839ea48b0e143574ec384ea3b0a6b5cd6b1195490e4b88f0d8912174c3574ef788723c32598c2c1166205023cac1951ded009e63a83ff086e009c518879503e60a52920cb1b090a2f445a38fbd0d6548fe5109237929a25bc697c48f1a5e1aca911c2d30ba614d26b5cd6b119148863948dcd0d9935ae6b58874a43b1b344338737140221a45c98b411d4630ac56e89a90706063404783ab18fe1e3276aca2d14023b526b5c22d0c2e1a3c4258991243908a611485db102e2074398803d1ad625a290ecafb1dc7186c6b28a3099cb2bec1d88aed0d1e21144218a2d145e277c3218ad91c0a06e4239802719ca3b8a724c4991c91485e0728ea2a0e31cdc5008ab1243a26a27ecc783087212647ec8fef814e0242733cfef19763bea2d3c8b30c2e22d20c2c18511a5086e021842a830b14840c2418b946215520c2c8cf0436062c9118185045e03ec1098efb13e6129c8ba835d028627e47b68a3e830b2a2c91190710c96062c67d84c3119606142dc8a090be6152c25482851cce0854112809308d21a5c1a49237108906168389239119633ec2cb92230c96062c161922113e6129c35f870307de0e7c1a488c90d1a21144258737132216842d38afb15da06140da80c7085e1f64122921702c13206497890f19021952911d22320e223242c288bf0c962d92911d071043647468e788a6a39b0d242d05111902a21aa838c521119e062c56f8dc78d1a210c4ef8d9ba2aa33ea56fc5e9093a2b7a0c5c18b11a52d26247848d0e510dfe5a489b08317233c0c5837f0a423c421bfd1110316165c1bf868c92b71494737437f8a42210c4ef884b1322192c91c829306fe24ac444907112650dfe42189df23fa0a4c3258315239a0dfc2de8d9b12490dfe4228a0110962dc442189df0d5e195475c837f09e6256c6e34d9b908a28046bd82931086277c2e785bd0996194c48787091916366c731848f11e14736325884b13222214493892f20e3359483851118436229a843ceb9076220bc4048afa9e231a342c28deb909626448844cd9a45a3ed46ae4c9f915222cc45b8be51169062e290818a927f011491147c580d6119a11ec7170f8a) (q (ReplayFast.packedGroup 6 0x2272076c8cf01da1894013454192ea117c2a046258d1a210c4ef8bfb0da1176e7e986c48a8309fc1ebc16d04c50ed644388be80b31f7402c40ed809e03b47548d1c81db061402780272492130c07685dd0226128c23384650d8e3adc215836512863aac13f90ca81db03b4754906681db3aa42c580ec864322bc0f788968283132c46c40ed8d1a212c4c880ed14da22fa076c68d117e211451685990d56193c1da8623118a230452f8abb031e1c5c4a68cdb103e0166346884b108a28b442687f70f6227ac1688abb0832176c1eb8ed900b20c82027c185089203b40278141123e150449e4141809e03b40c280270b1611248f7814120ee2dfc84441418c4a2374492868d108a210c5168a0113be2ba40a08ab115ba023c91046258bbe0c04346884b13222bec46545df91be185c366921d221d05062ea8b09031a1ac209eca2d14022ba429c404f919e04f40768185004e162c32785df1232236c490804f12161a344228843109a289450089df0fee2f443688a5d197a1cac0a088b1191609bc35885b9029105060c285df124203b4013858b11b6193c09e804f12161a3442189df108a280442687f70e560502027c8db123213c4180868d108a212c4218a2f0f6226444ef8a731cbe1b4452e8ab31912188c148823d0d0e1ce42ac870f020e030c02780570442081411788988bbf2a2c547813d01da009c2c585df0d1a211442687f70c4a21145168b311d39189650088d10e5623122efc5df01da04f4013868d119223444228a2d14ca1b3430185991662205c52e888f0c4a229a40bc499084610ac0228c110046427c0f290ea8bbf2a2c2ef813d01da009c3468845145a2cc429686d1052214bc0058075109e3ed440b41418282205e2c58e9c8bbf04f4076802715161b441488499236a14b48dc90b2828305046b189cd182105260898e9c827b233c2cc80ed030a009c2c5864f0bbe04f40a4462583de09b44228843140228bc3c38dad13be2d543a886d11a7a322c3b5808d010a081c06f81628293237448c88ef1256226c34688451096210c5168a010f62277c3b48ec30d9a1b440de8ae90e52208431283b307523dd209ec58b027a236c476868d108629cc443413d8b32162c3278b6511ca23dc09e88a305a2297c07380df22ca0e1c2ed8817103a335c0a44b658b161a34422884b108626444ef8ee114ba2d944608a2d1b5a28044f582d114be2aec0c7888f1d86037c3948cd70e7a07f420b4b6591aa22445008dad0ed23b0c4b845df91a2061446388c90bbe07dc0768a8f05fe33243468845108621345128a011b5a277c3fb86d116ca23ac45585398ea214e25b2c6d11b5a28045168abb0baa49045b288ae99932a3c2ef80ed14ca3324011807d15160bfc36888c10d1a21145168dad1576175464588a699932a2c0be82ff0da2229c460868d108a28046d68b6599162a462478d92951f009c2c588be94cb0fcc92545df830a009c2c585df11ca23dc346884d0fee210c4ef8921027a24ac52f818f0b3203b432782ff0d9a2a3c311891519aa392a2efc0ed030a29940fb88ed0d1a2114421884d144a28044ef87f70da20a4457583730bbe044c8b09241121529960768a6511812a3e3468845108628b44ef8b310da2458492d4a6583ee1a344228843109a28945168a011b5a277c3fb8b310da20a44575924122c223124b3ccfd10b5018e031816281db03b446742f385a228b44f58966828f178492140ed830a009c2c580ed028e03b4013858b02461124179892b12662394872868d0f8b211442588430e6e26444ef8aed15f638140dc83b103fe0bec39c87b70eb62b4c063810e85e703b401382f30d191cbe13c917685e7162c17946ff8456300a179c84505e6232a222c60314d90bce5008a2d098641c430b861d1ee62372125c0f71df5051e48c907716ca236a09eca8f0dfd03b626180270b16061407685b90ce219cc2f08c11027a0bcc49088ed04961a34777890a827b03b42ef8c110bc219cc33885b9028e130c0c280270b16048c09e82f39f6a48b42328253812605ae6b1842a827b01f426182f304961a344228a2d140204f437f86af1df2471a09ec68d108a28b442189df10962644500816b027a1ac4357826f245e094c55d88ea84a71334242848920fe23ba125ce93088905ae47b88e51256297c3468845145a1bfc0c7884b13221e1c4f582d111761664327844902d62454266808318b20c9c66440838d0e2a4406180c50aae1b2c311825304961cbc0418d4882d723dc4728a5f031e1664327916124ba008c1c3807d199105261938730827b211450088a9115622bc8e38e8502921aca076c0ed027a45520a4c5d3108a27ac45488ab05a210640458fbc827b044c26191611d26008c3e284c31d263adc7df40ed830a231c0a384c3030a04f40a4906b030a130c0a3813d0292044c013858b1d3a06142618147027a05240be802708de03b434688451096210c500899113be1acc35785d314ca13340b58b5504e241fc44d4a65915e2d5444b416b911a299445940ed88de03dc346884514022d5c59c846f03ca14b40764149804212643c18eb72372432c7ca413d898604f40c280270b16257475b81e5004214bc005846708ca01c41b48fc3220103b65ab80ec827b48fc0a3802724c60794261816b08ce46d4038802f02ce0a240d3813d0292) (ReplayFast.packedGroup 6 0x13ce8a7895d0c5213041f88bbb21a9106636d8f8508d9100e00883d38de618a41d8c4db0dbd0e9e4c88b710c22155c0d68656874b2a2440940118022234a135c4a30d861afc13e89f307360e440c2d175085500460c28011118d07fe2dd8fe317d647cc43481ad03b22e4c5cc87711dce335c55e403792aa12a4013c9730d85004646788c9030a009c2c8858f062a32f4725826b074e16e409184490806192c1d883d30d8a07fc205868d108a212c4268419074a28b44c88745003214d4524822b016e00dc154805b05aa004439387a483ff1a34325884b108610641d28b7113be19540ff848709e62fac47846c58c962b8c1d845af9b0a109a1e9c027030a163c65e8e4b0b220c5413583a70806192c1d885b909e2233455c83a5908a212c1e98a2d16e2264400c85370a6a195452480df074a0f7c154896088070614013858f062a32f4725826b0b72255403e888f08061a3420cc60d108a212c1e98a2d16e2264429b86570caa291c07381ad1881100e20c8027030a163c2c88cbd1c9609ac2dc8955111e0c541d38ab9108a212c4218b09145a26444ef8a7301be2cc429a84030856361404f906508ce2dcc2358d330f8213b42d78cef116e31ec64144038b722c244aa807d0805106601381850b1e32f4725826b0b72255403e888f062a13c420c8ab907a71834422884b145a2dc44c885370a6a195452480e706fa0f4a20cc22b0d1e21145168b310a6e14d477b840392c623ca1e9c3a51b4d0e9e2dc8123089211bc2518975093a179c0ff889b1572211442689eb145e1d1420c41ff9666192c44f8897113a224c34688451096210c51687371de62dc44c889df15b239c432b8a4923fa3c143c68daf0f6e07fa135ce4b197a0614013858f0892044c201864b04d60f4c493889b124a08ac2dd868f1c8e210438c8b81108a0df41d380df0e6e39c43c682ab18a90f4e325872507622b8c1e9842b1b0a119c34684c31086277c6db43d38e060f4c13386c495c7192c115906517011c963258ef707621b1c13383d395721c94422884b108627ac517899113be2924523822b1bce23041e982cb1b6e374491c47258c96309c47943b1913e2274571868c84d7009c20181851c9632f42c884a3094e1274777864b02461c94135868d108a212c421899113be29241d88a468e4b3f4c3924c27925e08ac55c884b170226446724b33919a1a3442588431322277c52488c1184e10bc6db47258e061b02201c40311911066115846f094625d424e88ef02fa243401d8c271c4610646388cd705a61c943948011016e016a201c185004e163c2c88123197a392c0898c5d08050ec61d88b328807100c6c990548807415477b868d108a212c421899113be1b1c1338fd3119a1834523888f080642343e08cf4880707bc6a0426b913e244447988b7157208ac01d81ef108a251c2088d7513d6100c06f80e704d61c3c4b1872d0906106262ece4b197a1a3442284a308de31744474d419a82230262ecc5d11810ec61d8842f19e93dce0b68ea49ee3129c7e986c09943316c6504eefa0ce4802571c84510861cdc4ef8e7116260d245714ed982b226aa754c73713553a1625386be9c97392c4674c0780da301c7b84e4b997a009c72587031a922334346884313be45546db4e4b997a1274013868d108a210c39b89df1c96192c4668cfb1196130c8698e709c97061401385910b1e32f43468845145a1274725801f1f7616e45ac82851df539e61ae83610625392e24e895502261b1c24e8e4d13e61aec6c9c3ef248d35267c18e4c997b32f44694d1d8e5e3ed267ec43112211fa600d87e9092933d636787d90372032473c4cd589863326346884313be46f265ec8c9030a231c0139048986b23cc21888f696cb07bc13689b901be018a088c681022216da399c7d903e628b4911848f0e521ed45b2896918561cca5bfc0d102012d96165840d0fb22a3e0f9896894cb1be43fe4027804e234a52fc10713b527360628cf485df19cc1778a2a903f072412f481d83de1cf23eec3ff17261f544048535138a2bb41658c788f8b07bc68f472b90022cd2312c16504b90bee2518a9d1d9a1afc5158baf012a40aa0d9c80f239903b6608862d188d020e0028048804f233c0768c35004d016688f8bea809f26448444027830a009c2c5804f01da01640418bd30d1a1be442189df20ce33ea041c0270246020c0d984490d1a185c42189df0f8a2faa0d9c0ed1195020e0768185004e162c027805911be06cc04142f3a2061a320d9c1410df22f4a041ca8b17d50166091844908de129c4ba849d094605f4346884b132206cc844884313be211435581230c9e1124179808317d61b4452e88df121e23c445a80591a790bce4f58a2d11ba24944778ad905a2297c179841901b2226c01a914c8107050440e884b132221141688a5f16da1cac3c3890f116a189426681f7010506ce346884313be212c4c888450e6e08e43ee891920ee236c48d890b0d9e155c2aa8beb099a06e417d81ff0ed61edc0d98ad28fbb21343fb884313be21144f589cd0fba2fac46f890f11e233541688a5f05e6106406c881f113927364f58a2d11ba24944778ad905a2297c179841901b2226c40fc03505611f760a087dd103b1cac47847dd908a27ac1688a5f0832036401a8de30c4a1cae30b87c48c4b27ac16884190076)))) (q (q (ReplayFast.packedGroup 6 0x99c7fb8ae38a4a05ea510c29d1c31286e4ba85f11ca5100e2018c1100da3752201c1710c6e0a7420185b68e4f28b450087370e4d07260e48fb708ba3b321e9c6eb07a50ade15b8a1a808301044674a1585460a84571493f80863a9a114c46f1d390106008893f09ca138c0209163045124fe0088c550451208e14d8fa48e9321145168a010e6e232c46888c70e4f2ac46158add0b7e3a8c1c18267011e063412e872902b21ed42d18d5b0b4916562a088da8083004439386db0dd619c40898677045201043468845145a28042ca858b1196231c4688add1d462ac413380d908de097c231806d073e4834011459582861652399c42b1066084c0798fb48e4f0044114866712f90d36892893284530044114834d09c61394392c02f0bb70a8470c45419232221c47644f391aa3444448434d80220d34195441991de29b446a4229869a004411484db0657457c20c4229808208a419588d088331b7c6fa83b18c6e3e2a195c68d008221145168a010e6e43fc463846f16620cac215834922e90d3602080110dd61bcc11480110dd61a344228a0111a20104338811321fe11bc21591750d1a0d244228a2d0e6e231c195c8a7119616fc6158ea315ba26a42d28383031a09c4464815d0c3225c2114c68d108a28044688185a1fe414489288c11f322312020c011008219c40c28c1100da37543148fa90dbd061602085dd0b72061434688d1108a28044538167a2821ac2088ca1b00fb0d34233404180fa010417d82290022061403e804102ce106427284db09c60444314832b0b1600bc2978103051214b400583b10bb613ca1d8c2890c524414370432b8b2a0fdc34081e3005d059e00883d3008301f40898185002218a437586f30cee08a4144832b0b2a0ec427184e50db614bc20c852d248e00bc005816700460104223842482cf19e42a0816723b90ec6114807d02260ec400886eb11a2061411492608e330af4188432b80221bac0c2822905121bcc03e858b0656138c272852f02061064296802f09fa002c2a080230bb701ac02090a88a83059c7fb441989ca138c8d3432b80fa08a4089832b07633adc2338eab069b432c215432b802237d403e8fb500221bac0c282290512162c29781031fee059c33b913700163e2c0898c1906d20cac2368031085108a603e801115d63ed47fa8a151f81044600f802109e501f60088629069a08a403e858b07620f4c27184e5005e078c340811107ee059c39243d38c521b7a1d8c0110c520ec41a6c22900fa162c0c2801108921bac379868d108a212c421884d1402264453988bf069a37d426183d323b2471c82891410d62175439988c087a724ac44388f6869b004436d82290dd61bcc1a682a1184d0d36314895d0a5e44dc0058f8706ca11847b080228453004431482290dd60d34372854116010d36375834c84530614008862904521b841a6c29d166508a6379893f04520f4c393806d069a09921e9cc2304ba0d360b88fa91be908a6379829d053e1b6c297852d069a308c005807517223a9203ec18500220f4c03e8975160101f6008862900fa457c36f86e109ca3d9203ec011030a165420c85db07a6044c92780230a5a18a432786f30cf23efc03e86c900d6254c235846709ca1b6c01785b51896366442281a9109626445178a2d0b3211240e981070e32471c46485570ab20ecc313830310461d243b5870b03e6288449088f71112454c1144a21a38e1e1c5178a0120a245043588c750baa2d9444947199b32211450091d911a1176e297852d0016176c04b8f608bb706141e984190b2a3a4c38c4419830a0f4c2ca811300221064375925312ea176a20cc18507a6004431484190e4e01b45a9801118ba139427186db04ca05c40174419802218a47498c2316a600443148a2106ca14bc2db8419215528860088c5d0db6288262ec01118ab0a6c6fa43d3802218a457583d30dd6457c36f86e109ca315422e8b0098ab449c01743d380222bac314852f02060a241e9915f0dbe1b84272922887a700441e9895d15d60a2429781031fee059c7d48c27a25237d2575c011127f18a40b685b70536100e5348df4830b00442018185182217842528045102e3f642138d6308ca136c22341858806044c5758185102f007449f41858b16044c008881700420d9425087270309205e3148023028e205c74e86290a5e092c0cb852d0b6e002c2308b7f808600ca575c4030b2a13f45758fd900452bae00884030b2a044c27e862915d631545bf86df22be309a62ac42b043645d41b58fbe96ff19dc008852f02262dfc6fc90ec984f13948ce4b7f8b2a004436d8df1226e002c02184291e3a0a84195913495d70a6c5754b33853e2b8e8af802e8807004420186710c523c9c3708963a2be3e2a279c7250045100e00884f30806254c4b18df509ca401c01744038b2a004c0088629080613cc089852d12a62b8c4b1c9631ec92b8e0088df50dc230e433b8eec92c713947b5473387fe414429e8733238d1c9e089862900460d94923912f0cee1b82279c01109e61bac6a444f3918211bc2798ec50d8b22fc16888c689e7100c4ae858b09e61b1438cc95d0022130438c872586ca3e22279c58b12ba00445bf84f30e32025c05189888e3319dc2c5801312ba044c0088629098214bc29683650b6e10646fa8c391dd91b162978101229d) (q (ReplayFast.packedGroup 6 0x33d6455908d08292a26020842507920044544846718f62c9471a807719df2f5c3634a89802233945444bfb919a231c4608bfb119533b65188b3a99cb0a843734a8980222a2465ec02f18f70a8c3734bfb971e3b92571c02b000e0d9c03b846c9513010421283c9005612a4592807708da0d2434688450e6e232c46488cd118e1814738442580821094290859094d7068404a8022884b14842124789893a1bb45e944258022109431e863b0f12261e7c586e28f1310944c380108cef0e0c926442580220f242128d490b3a1b9c4a982a3147e27e2074c89901d214da212c3c90d1a211421288a71182223c0f78dba8b3b25d435e824a884b128c23381111d6e3aaa1e4c8d100820f242128c7b0b3a2aac3468523108a28048e98a8908de0f1433b8cbb06dd16761e480410f1231ec5558d99108a2804886846f08ca0f147928fa28793004421283c918f601043c48a6b0dce0a4445390250d1a21144258a010f0e26448e9846f08ce19dc02e8267049a093c35881f3119616742de815d0316249a535c8a70dce0a448a08d99108a2804406889d17fe227a406c1ef14021e1c886900b14d51e26212804118f6161485a804118f620343c48aab805600a43234789884a010463d8543101a1e248a6822f2196087423683c51e491e26212804118f6161464f8bfb0f112036212858518f6010485a83c900221b9c81280111eca0a44016802b084a161463d80410a4a150c0bd8c9f0f123bec8a68cbb1c6e432c04f8467004611bc6764789a46241148a0878910b61acc80590928f6727ac78043c995c6010400883c90e0a2aaa1e4c0410f66165c63d8ae30c061094161802b077e0f244068cbc9513150c2368465219611bc3598267042a4432406c2c300fa1a34422884b140226444068939125622244998ee31675203623791d28f6731ec21280410b0a2a24571804118f6339432381c5039e072c01484250b0a0b0c03e846f1f6a03e4676893912562454472914907ba0c0440689910f66212c18f8697001a350a676c0f90d1a211450086b30a7e3f1a672c4250b0a31ec0208ce515131a34422884b140226448a48a8923a5339657183c5005610942c282c308da33168658ea6997b110c7ee4c7b8a42109262ac46f17212b8e0208bad00212a2675f922f23be26c41a647a387fa0c4460c475f8a422b8c0d34425808200442c8858f02461e8c62a8425151224ac49086df0d1a21144258a2d0e6e454c3af442589321e0c8c5833b014e109262ac7a3008216440918011151224e44958921122a1a34422884b145a1cdc5b88bad0c0633b43afcaab124226443018557127211241d0863b215a24cc5e183a71dce1684087875f0f192aae37181d11f152a2600880410f461b8c36f81d11f1618ec1e290ad155611924d2d0251ec91e8e00880410b221e8c4c3c6d902851e8e00887a31ece1b9a41fc9271232477c2e486ae8f4701042c8812308920e8441f90ad0f46261c301868d108a212c51687371322269449c892b124224cc5e1896b13560e9c8a98e710f1a031c087875f8ebe1eea4d2c041107e31524c3c0410b1e26941f4883f215a2a2449c892b124224cc3468605108a212c39b89911ce22cec1a4898698ab42b4544ca8908ca0d24346884511922d9639b88cb0b4218144664a8988de412a4d2c0410e091e8e020883f0bee044c2c78591005601f423787a3124e24645be892a8f47102c8568315024611bc7da89a502fa2a24409882f10b61abc49c8921117624cc30285a30cae39c40ae81d90f461e12212c4990f0610e48658424907f00440208c5516ca20fa62ec39d08c920fe015870506d2254c236846f1d26432c0d281a3107d31560208b6506d2004431d802d005616dc2978e2f02ea065c4a9846d08de432c41fc2150d1a21144f58a01107e30f647b8abf114520fe8d2883f114d2d96008863b12a6199e24c8bac8083010446744038dd60bea114c2a11be90106020801104522d9427184e50806199c4114403880600ba333c0110cce0b0c36d8da88ccf17a43334b6598ba08a2567c29f2436002a333c6eb20f508a6020857d0022199c27184e509b608a42f486eb16022c144ba84a7033a0fdc8f286808453004433384db008215f427284e309860b0c114868d109a1fdc42589911eca2b3a114c8d109b61a344228a0104523a745b2846f0d66309e291852504ce2b7e59c800a959f22fc111810715be2b3c8ef4adfa2de23144648cc50ab125164a2800a84531a344228a0104524762333c0410afa004433385e915be1bac1e98b01160a26644ba84a7033a0fdc34085230c6e37d4017836f1879199e00886671be92e466ae846696f7029c8654b6581fa3ed474e46678022199c50a4b53812a0a32575c38f08d9199e468866705222bac00880410de615f42908b530d1a2114500884b13221e1c5bd834d238e22fc1488b6504ce1ac4233805d049e1674536917b11dd2dee346884514021acc1338b65854619de2a190db08cd199e1488aeb00222d4c15080410afa00443798aeb0cce19dc15185230a860c44017914f24320f325a9c0110de61a3442291ff08de471c5a98893090a225a5a9c7871a32424a575c8d100820b0c5998fb508de19c457591ff01fa2dec8824aeb80820b0c599852115522baa599c467085602b48654aeb88de3ed48ec86b301fa) (ReplayFast.packedGroup 6 0x2ba6118852f027a14b42c691850016293610d80431f6a03dc10942c5858a232c45f8a4d1d1a2312526ce9911d50b16479908f110a238475f90431222474c42d8b990faa20246fe89c505890fe65268554876f030c1db83b98b062ba21c5c3b907160fe2574c2311e2e39ba528c9bd0ece041c148912312d525b6847906520b91d960cd819d04290ede1db88d0811b0ffc1688a6d1d0e201c2e685cb01190ede1db80590eca29444b688c695c310fc51b4a51818633e437886df14973c941e290d108c9289e47c88e705a242624b6c7650186016409a88d28ecb231c1db80c30eca33e437889618dbe18ec43fc2a31e4226f23b2c7650fcf10c4469476580b2030c29c88f30ece14bc2968765228a3dac01a846f1606292c9034765854a045c4de42ff85fe22f23b0c96107bd0ede1db88d08dab24e44a0906b0c1a1b344348809146a291a1dbc8c700b2030c36a90ad030a216c5c9853701b208c4109820f006a099c3b083b711811d864798af912211b5602c80c30a721634463823511820edc4708ebf05a23d4c903451d8a3a248a29cc13d01850ede4628485240e216c5c98b99143a0edc581451d927623e48e189170b921214357885b17262e641188a1d082a0ede06c8ae085ff45e445b4135846210c4339892e80b3030c2c4805914fa04d445982ff16f614e217fc13512562944459889b04da07bc061857b1232161c46e88ef05a2162475a8880826b01640618a7d0b1204d417f8b7b027a441a17fc0c30af6016453e8135124622f42c388e70b12222c47c91c3027a1f9c452413580b2030c53e85890af6161c09a88bb11ca248444482ff16f641ac180813d114645f40f78a3d080e0c0400782271cc21fec3b087790f562cd40988cb915a20c7c1c08e9e85ff04d447b80c30af624842c388e5117601642c483ff027a228c8be81ef0da904d6061805905fe2dec53e85890af604d429c88b0826b030c2c3805905fe2dec53e8589026a14e445441358186016417f8b7b0b1215ec32783b710e622bc3b28623027a223487d84cb0602003c1138e610ff621543b08ae917aa302c4b68134876f030c02c82ff16f629f42c4853885ff030c2c3805905fe15ec2c4851d11b623b4458887f144e22640f783b694ef02d424b451d8186161c45f88c10b120c041ff8a750a3a21d2528c0590186289e2c4813c8a3b0b4470787ad0f5628b44f589b715d22c64928848f0a391f9e0f780e50dab1cf43fd89b28bbf0b44108820f006a036452845c1819a002a17fc0c30af6016453e88c70b0e162417f8539827a34c2195c30114ed0bfe45588a9115e471c538413d8462331a02cc8c911a20164338811301861bec34c832b0af604f4211846f11a643fc42a89df1196185c8ca40599192170419580c30af616242c3805911762504472892111122454872906b060229b472f89910ef21eac435800f0daa0c743f382911a7a0b3c3b38a2711450166195805911a5085e5368ed5100d016606185870af6162419585c100b211242ef8b41116a243c26582ff09960c0444182171cc20b3c3fd885517aa14e46ca8a450e5221a440492510e112d0622480c30b0e17042bd832b00b2177c30b8dc12329177e0a085de8ecb29b44c8886b238119ce76a880710ce2bb4702810705221d9202cc9231236413c02c413d818615ec1958587027a19cc46f88e711b648446db8141168119ce33989231b52413c73f467385a219cc7a3890f069a29c626589808ce73fe44008c2c827b23ac45588d511da23e46c984cb15920bfc433813d1b75170606185c1093210ec28984230ce6044a2e0c8c9018615ec1958587089213c44608e4b128224cc472892107fe0c0487282d114e215542e085c3100e02364f5808c9c9722fc46388c111960b4461587fb136e0c0457d88d29bcf0b448424b7b89321e0c21d91bb16f6109a6e8c76711450236209808d082d36ee5368807132228b443586cf22a20b446164db791be185c4734da9a0ee248a6c9c8f10c2e23e2195c0c30dde0caa6bac4a317a5356e2f98e84811b02343f44d1986023cc22a1c543085133d60f78f308a7f07cc51844259d6e468423340c38186233a1e4c4851e7d093640e888e81870104212853f155600440618465078a3c841e48bd30db2088a061c3c9094e25d402084250a7e2aac061824d01fa0a0c29182151512150e865846c849b346400883c9008210943c480c3058614fc55580e9094e25d40be85f51b32212c4c88b71108a1e1c4f5846f0c06148c2a18a8908da017467a824d0ebf07446f9424d8a4a07ac090875f0446099c148824c99eb22cc45b8873115e22ac45a888d21fa33d459d8d651aae00f48f34d4391822cbc4474a89878a0dba29fcd1907922a24233805d0022030c2328c7b19ca1b9c14885250a7e1b1c0178e6f06ba08944f98697108a1e1c29f86c704ce229c126c24d1a8307bc4474d198082109478880c297f703ec8a64a8980820f24212801101863c444ba85f519ca1b7c0f586bd0a861d7a3a9cdeb0d1903a6251807c818701042128a890b22030c23283c51e4a406c32340c39512180c0208591024610941e4846f094625d40be88031a221a344258991108a28b442188a7119634645fd88991136224c2ab82cb1dca16ec061875301d12fee346884513d62fea68cd08f103a227a688c2830495))) (q (ReplayFast.packedGroup 6 0x3d7a3b9c031012601221dcc687131e0842189c8c1117a22ec84688b1099636948ec86cd10b6188c3ea877281870ee4189800d01861a9a189c00d0d3a229c220846f11820c4c3eec88f03de1f14468431392ba3e6c108820f014201242608005000e0e641ca8101137a1d9c09d81cd06820a9401583128f8b259c8ec43b9801a050635180c3846208cc8a3408d873a0e54342400d818600340468bb509461a6421384670846024c089895523c1023600680c3011a0ee424e814087731ba45e9414181860ee42c0857b011a00343748d2904ce05042c18ba30c0611bc2928e6f044a23343ee88c90fce20143e288ae900b1f144398ba111511f9e46a887924062e7a3eec89b10e222445d088968b4f224c44c8aa511210ee6046800d01862e8c37483b90dc6169c52547af83de231c3f188748eb322642dd889c8b4f1b8c15181d1208d150e5718a9487730034061808d0dd21b8c4cc8f668677110435242c3800e2a24236408d8186003404682c30dee12743fe86bf14120bbe04a84668587030c04685830772451a0a0cd291ab627ca046c0c3001a1d7446380c30676163417782c3119200343558449011a22f445288e711f2245c0f782d107ba0c62046c60d0a8602342d3814105a23c4a2d3c7591121023604688d8828322a40a08d008a8723ac5a6841886770bbc32782c3018600342c991470dee12743fe833b1b861afa177c2c301860034177858d0b1223cc44f875d116e07bc832904320010bbe46480c305de161c46642ef801a030c2c986f50a86299424e82ef0d7d150e061800d0b261bd41619259220e150c698846f211a22a44578ecd0602132c2d38b608bbf2294473888b238632da2a1d1071a6222ac4548a71115d0b0e16188c88a731bdc24e87fd0d7e27cc1c88c5c8587030c161858d001a0adc29c85430bbe1d7637b849d17a5177e4a2908120ea16ec52888e711f23a2c48b45438a720b0c463800d018635242ce82350b1a150c2ef47598996330a2efc8e7238623e42ef89f306ca11922a1cd490dee150a389c86910121c3651a85568a87183445f906d118914e616180c3046a163400682b7123a030c00682b711e6238484785df13e6129c2328365133a1bdc4b643318346083a161c5390186003415b8593085e0cc4161442f8dee2b82198c8d3118e230443a88cb1b3616ec3ee88688587030c00688cd056f1bd481889751fbd04d676486c2801b003446440a7925a298c6414059913e225c448914b100a2272006c8d10186003416182b700b2029c2c081350a42229c44780c306620a443718699084611bc8ec83b3a462216a198c80d058b201c88442b7818600342c080a70b0604d415b88d10de21b7c301888f114e23040f782c51946044443b42c584da07bc53b88be856f234402c80c3001a16042c182c50a4200320eac6e30dbe3c9c7c640b59a622232053c0c3001a16041618135014e085c290905e814f030c0068583026a016488b8059026a030c00685810b06029c86e888f036e229c2c18581016906de0f788a6816b09b402a915911ce02d444541119a7629b2053d1071a62392c45791c70996420a006c8d1118e030c02c8135138a003405388cd114e030c2e4858d087a0c54205816710b621745c98809074e28745988535084611bc44781ef166a037c3bb887d080e1c4c001875d0f4a043c16a855906fa10bc67440a789323bdc1988ce70f06029c088400d91a2231c0db80c3138a1f9c02c8593026a08cc2e48bdf001a22a445783dd03aa20ac53641d58c06181436f86e7116a1a6415082a3005e0adc1b48542801b1724091816710b621745c98809074e287400681ef01be1ddc203870f0e161d6408785590aae0ecc39c400d90b62e4c50e80d910ba2dc440487af0b92225c44883dd15de0c0418f81d50ab200345f341b78fce016448e8135113e410c47088b7018627142c98123036e29b44038a2d14022cc462a91a4836f09b40f786030dbe1b9c34c829105460adc211842908de00d48ec8c0510b606dc3be88090eee081c2ac840701be1c323f3c0c3138a01643f38939124223944a083011492201c5a68a2d122a2cc410b47e7938a01640618bdf0fce247446d8923185a41b448547e780b21f9c4664bdf8932085c0888d630635271609a805913892e2646088cd114e0ffc8a085c902ce2f7c42d8b9310121ddc50e855703de04944384b7b8c062dec15182a11712247447688b111b6226418081ef07fe3cc4823891a9713180c4608e610b922e247a188a89cc322dc84788e1113e29b40f78d3a938b234446388c1119a229c2e4816710b621745c9853505960e9c40487d507fe1ddc0f9870b138a25325c4c5c902ce216c42a8b93171213ca729c8cd0fce231a725d1c91275383e479891d154a2382513ca27124536ee49c892111ca32e40464cc791a6472488a82ff086247aa65cc9390c1a2502616c91d0c1a248a5bdc939124223dc04688e496830e743004ae9a07a449c11149458c96181449a4135818608c409a858312b50ede1188e6e826b030c1db8059026a25142fb8113102e258429880d5137925865718f670ecd2516297813d0a5a16348c289610d3225124b0c9610dc504d657485f70226085c09a843d227504d657485f70226085c09a9060842f126421d8422826b08c48409075026a24ec4738605042d) (q (ReplayFast.packedGroup 6 0x151c0ff84db09b2137426187ae94ef07bc1ff8a3d0602410c53b88e68f5f23041ff81ef03ee23443cd873d0f3a21544438167005e16e445f8a8d0f5e234a546c6fb0b0e0fd454646838d062efc33e41ff83fe2322392c2a107731bbc31b86e083ff229c39288c1077207fa3d7cc6f237907fe46988cd0c1a07fa1dcc547162a139427187251182234437487af1a52099c37481ef07fe2d9c1dc88748f5f1ba41ff88cd005e2d9c79387af11952d9e119833b16af163473a4725914e2c5439281f711a234c45a9c6f51ced1c962a38b1509ca138c39288d087730ee424b4b4d8dde39da598c39707f52c564538d3911812b8620383031479285650a86e2807b00f4243841494ef18346504a7598b229d44b78cdb007a105253ac5cd16cd29c66bd8e6294d71b24641407b800a01ea3c5c6f70f15263e058898e94cb14b48b849458c9e251237cc6f920622f2c7ef4a51a1c6108a525cc07004528d61ff8b1480b3154c02c4a33803a425a03dcfc900f51c4626a87108f1710ec3c549c5860a29d24d6c4a31ab9256e28f895a931f00a4811496d80423eb22a6c0210a99259e21091e0907707bc41d40ed803a03b24a2c5531289258e0f78d46907f44dc75b482b81624312406c40119211e2626d8788900b128c21147dd878e0c3a3c6c3770f191f160d28e56821b25bc394894d021a25a23aec1ef090a2e0c5aa459d9aae0b5a2a3c0a7119d0436308810d0aad1476307894c83ab24dc48f85bb24ad05063758a151bfd029e053875d03aa029c0a08d49046204f42ce846708ca1dcc1b289f3042107560ea851d11922334453860d1182223c0ffcd05118905063e281ff014e050437b851d001a151c3ee88a68a8f08c4353846708ca1dcc79a8213042203ec2a389f31cf2396a3eec141014e1bdc0ea88c107fe366c637888e83ab075446947cf81f639ba3e5c6bb182a27ca3e2c7c503fe08c423384650ee60afc29880d104251f160ea80a702821bdc0ff851d228e08cc2338465164a1cec00e8077015a08723bfc5bb11951cee32686c7012a0a1a326c3910bf507fe0ff8141014e1ae435e8975094e1bdc28e800d0c9a03f42a8852320de083c10a82eb00261a743b9846d1e6a2ec41e083448c9b07fc0a080a70d7a12a41188211164a01220ffc1ff0282029c35c897508de1bdc0ea800d114e223c46081ef1a6203e42a882c1195d07fe05381410dee07548a381d5014e050437b897502fa11bc28e812303fd14e646288cb0c9a22fa0ffc8c71182234c466888f118a232c26581ff119105060ea80a7001a0504177c49d0a721ff435f81a505de0a1a326c5bb1d1514760ea80a70dea0adc28e8ecd093a39dc8a3451d83aa029c37a800d0a3a12a44ba8a2b0d82067433e8c1b0ebe19322a1c68518360fda28ec6f517a50756053800d0dd21a8c11880a70dd2075405386e90dc62e8c15189ad001a1a8c7f986a10a3a1e247928441077e0d0416085431a52099c45386e90d46089446087cf111d150e5d183c508ca12a42a1451d814e2e8c37486e303a2258a1dcc81d0ef10c4e5ab83b8816b03ec77d40a78a3a003405382311de21a9c3f3850f08cd029e45380b5001a147405388c91182223c4698ca507fe07bc02a82330d4e10fc08888be816b029c28e800d19f21bc436f86a103a210fc15188c9114e233446088bf111e00bc1ff830103de18ec79888ca812314640488468814f1474053800d016a0c4c29088c9114e230445f888f11a6232c1ff81ef0c2e044205ac6fb016a33e228ec8d10a3a229c46088c5090a1f7228ec2310fce14722f0c81d10a9147628e84668763029405480bc863318d41d840a7814e2342189c6fb087e178435440a7918e23241898319014e1cec3788e528e770c64729800d1de2029c278844919f22dec36f43139192029c21f8319001a1cec37883130d4d1cee18c800d0d5228dc1198cc70dbe180c5c446d585ea0f3c19e44f38daa226a18cc0a709e6230437d800d046208cc18c88b1211a223443989f51c2a22a218cc4f31fe608cc11880a71182450418c8919113622041ff81ef13ea3ad446e82c1087e383218cc8c7014e1bec00686a109e6029c21f82311182089437d800d0632223a2f0c6fb07ea146c289809d1d2602ec015802914661a1434185e10c991b5646e8e1d110113ce053800d0df61a8a18cd14103de00ec101877f0ef2264418c84f2814f23440538231014e1cec3f3851d88da25741c78f9b1efe1302053c8c5014e230424291d910b62e645c9851d0d0e350445b88b1111a28740fe84148a3b12143e240a7814e1bbc37180b5a2be0ec44d140a7816a029c4648313846208cc66340a7816a029c17fc9151216243467e8916814f02d417f88b3124e24ac4778919107e172442a89df014e1b5444d42ff816a0c4c17f88bb11ee32e4451894120d6340217fc0b506260bfc28e88f91276248c45285c90dab07bc1e4451d8186121417f87cb0862132c44f91a51ab22e9442d4313816a1b5405a851d01861f2c21883128f971214616904f0f950c4e6d28e031905030e61a88ec816b030c32788c9118a234411888c1090a08cc69883130169030e46288c911a2030c32788c1090a1f74189888c8fcf1dcc1088213197629aa061c0c30e77119c3b982130422478c07b8b5286330ffc39d898505a229b418c85350c06) (ReplayFast.packedGroup 6 0x2e265c488c89a0b14b4297800b00ea486c8b9846c98673414148803719b614842928523001601d42368349246648e449688e7127624d44a0910b186640d44d84d05806e336c9134d018c9648cc3674cfd9b7624aa093c12700e6486c275800a824f00a4015812699d301cc01482991809336e37b849d0ffa2e3c1408fd3072e267428c90690175331e4198b252009330e49d85c9124532de44d88a511463d5444c45eb80ea00bc01985eb103d329e1ce85fc82ab078c08b8154903f207c13141c58d0a19ec0e281e6889b23dc22688a312422224472868713e9328e35986b1069a16fc8284c6b868a0d0c1c983fa985b242c48888d91a26243a5d9c2331765012e050804a97c708cc5f14bbf88da3d042334a7786860ae47914859852e3cba3e7d12315f51d66363839f1fa514e64668539118d19ce3ac889e8bd7027c02543c9853200ba189c1a5051d0b6e4918c2d15910ade1818c72826f00ec44840cb81f641ba01bc68b0f5e00dc2f5813710b20adc06588ef11d623b447888f7177e23e47a782311daa219a065c8590d161ebc5df803710b20adc09b83ff05b617ac34587af047208c418982310f9e032c48b890f0ce62452065c7cf03ee29dc065848507921abc42d8b991bfa2c0c1658035106603040fa42db85b623025e0c6ef17790b6e1ff8859006e08d415b8e770dde0b6c189c90d125a24ac8ef831310ce2d665318a4485b700dc2f5813710b20adc11a8e770dde16243e7868b0f5e29dc5ac8917121e185c7a188d9164a2f0407780f70016328c16d82bd07e20d0409d89bc96b31a2c3d78239006e17ac09b8859056e08d473b86ef14ee1f3c0fb80cb090a1abc42d8b9317322c0c01a8b590425032e1ff894120d624cc8728ca71e9e21a443387d50e6e10dc2d18303019607d253bc7cf231e23423e7c3ff1216248c4908da9090a1f3c5644859806e21643458ec10f5d216609b85eb10b20bfc06188d3215a192c26586cd10ce280458d88d090b329dc01b868b0f5e09f4118885894ef00dc53b83b70e0232da53bc037026e29dc1db4b418c961b4a53bc68b0f5e09f411a906f042203dc63541378a5e00dc09e8037168214b434587af001604dc14b8a76826f330c7e1802f223a0da409b906f0f8a16dc12a8766826f330c017807506d211b41de8fc30b12331c75285ad0cfe04dc4de4cc780ea4892661c2990ecd2d062f5868b0f5e00dc6618cc716812f9e5f3802e998f1ba46a44cc38d161ebc01b852d0a5e292c3808cb7027932e63ca810103423a9265bc23516f60cea525c27d14963dcc0054a4b92ea3bd42f28a4a8187030c4774caf8af61bbc7784acf89ca2b3a2f5c68b0f5e00dc76085ea964f3a3c45f45eb806e17ac5934ca39cd2008c036921298d71dcc90947cf8626219a2f5c57b0d161ebc11885250d4e11043e78e6b0bd60b945dc4b278d161ebc01b8c6b0e0228dc5938ef098d7148413e82310a4a083c7158a0900da206a01bc037119131566358a579a66315201bc68b0f5e00dc52b8ca3177e148446686051195328e4698acd8c2e36f252bc8c1006e1a2c3d78acd10b621a44628a5711a2121456488d30a42232c5df915a994300bc27286e294af231452b8ac911a5320e427817697a708cc6124acd918200dc34587af17321f5440488c5111e0ffc2998f1b1906234c2658ab3159a21d46b28abf17a6283a566cacd1619320e462888f14ae3bfc4684c5583e231ca5cec30117392f4e2418c7294eb139414f86e294af1ba469483059ab63f4a01bc88f118e23045e980371192234c46288cd194a132c62a887514ae132c1ff8b61060a2e4c5cc880914ea466262ac8c917a62334462803711a632942658c5498df121c62ec0b709f1315662a88691012291c0838b0c98ab1b4c0d5c291142100de463888f03561a2c3d786e9171e00dc2dc8bd31182232446688cb0c0a315443a8b6b0ff626dc2ab81071595315646488cd119618147a188bf0dd22d5a5c7cf710d7d06ae5e9868b0f5e2e3c44d8893112e2264451889f086222940d58b41982a2d04603cc07005d06ae44f889d1c8206aa5c7cb8f11a1301e14f8c06971f2e3c4634c35805e30567e080751ba9301e03984eb17cd2e3e5e988c1119a17245c7885b20812f9e01484e5024e2b3a5c7c5c917262e6450e8535118a12145c7412786d6049a5a0c4e31bf20da431d895108da25745a0825b0b6d2f4e34587af17a6286e37a8a1b1c9d2f4e4688bd311a62304463864f0d161ebc11c88c517ce2322602c21d1e56088a5f3c3ff138a36945228ac9037a29ba5efc21d044608cc0904bd38d161ebc5dfcf150dde457c7d386ef1e2a2e8685286e28187030c47c4b9f911e029c26c84dd17052e266f488c68f5f1ebc46741358dd640c44ba813516012c5653186d08f5f029c3d78b15111e029c27284e3170708c410e8a3f13792dee11a858d0d450c4e4f58a0106261f625b3c6db1e5e00ba58ad0c9178a1d9c4474a8da1922f143b34a77a00e04f2430ce7115b20d5a3d7c09b119d07260e48e188a8f127437b85e30d7d07fe03580a481372324453854703fe136c26187af0dee127435f809b118229dc37b88c10b720ffc21f81ef0e7a1fec5ab86a10b02231c1dacb3510e9026e37b849d0d8607dc35f81a5050e026c0f788c110c20ffc3cd879d0769218621f88608f5f)))))) (q (q (q (q (ReplayFast.packedGroup 6 0xf2c03a911d0ad6142c4ae811903ce20e43e2867e89ff02440e5856f0a52143c26c84ff23520c3c319811f0ad510665cf8c232455072e04881cb08320bdc28790c9223a024429385750a3e0bdc03a852b0a1e4324285829108de158438c897504fe3a94606908b171d106604881cb0ac2149c294850f09b20bdc03a802f103e01d401789bd0bbe0a5c5cf8a59109e10622efc6f7093a3f4c282c99d1d21072e28785051e9a1414048851f0a4e14ac294850f039600b41de83cb001615ac03a911d0a1611bc54a8119043232e435187010d7a177a282c0910a4e14ac294850f09b213fc18781cb839628fc324856a8397072c017856b0016071c52c41cba35e072c52c800a89ff0244287850509fe1364293852b0a5210fc35086a70dee002c01780751d22207c66f836f068e39745cf4cdb8052142a641c79504c51f361ee8b768a17320c13245058a0a142c35044ff89fe140c350450f81221f3428786fb0ade1a8c293852b0a52336c57582f699b71bec2b78cdb005a002c31883ed2436067c10c8b0c8a1f0244293852b0a52143c575800a8a1f1f3466d80910a4e147c2958529001601d490d898b08da0a441e283c10a1e15d4685450f8ad60864351850f0d4d331e663889e9a17234c4608d0911a61b3c46390b919d30b4445f4cc791e6423c442c91d110a27d4470487781ca21da610cabf11f12f66470860711bd1f3e68589228f9b02443e68a1b0a56149c17b807513162bac236895d005a0d743e74aeb80ea2bac4c54ba99846119a5cfc01f18411f360488b9f005a14a42958527001601d44c5846d071e1f34405c95d0f9f13040bb80a31d491f365cf80910a5614a4005807508da0f041e28f350a3e262c54a838f08de149c01687cf12ea3f4c7528c0d032a2e3c2ef85612115177e148856b04320464019820f1f2e230401a85df11820ffc46084150f8e1f344ef898510162f646958d0b13660b44072853517522fbe2dd888497b33ff43e34719a15a3ba487b86af10aa277c36787190da12c1e0b4826295d72bac5834b9fa2d21f3a324c1d10c912e262d091110d9d2d0e17b8090949f02fc0594a33861a3e5a405c8d911c22bdc46f47cf812214a4295800b00ea486c4c5884f12e91c6626587188ebf23e447388a5111627d449147199a42245a053c23317b10246048803709b6029c14d8cf88c5736dc46e41e98466216204dc3c10679024601b868b013600dc048843f03d21bec2c386a08b8302a428d4305862609720f4c62b060a00dc048843f085e08c467487ed0ece0a4414b9169027a12f485681e911a2234c118923910ce280442986af04ce11bc107911d0b8226f2182c0370122202c32f80370122202c21f8bb300260c1414b829905221604290871911a6004c91c886714021d7c357846f005e13641f483450a2a0f047f784688ebf21a45cc8f77005e0fa41a382c10ebe16f450788f28ebf283c478471992562504499802f07d20d1417a87ce8cbf23445c488d2861337a446441e987d20c246dc81e8860b0c1401b80910cbe202c38c88d30c961c648568223020e071c3af480b887e1bdc24e86c305023f4c1f780aa8ebf23445f788c88cbf10fc5d98d38860b00dc048843f0b020c1431580130d42197c0168e7b0a16489a32fc037060a33a47d890bb243518ae01b80910bd710fc5d944199d260dbc20c4305893a0c12048c0370d16024404d441984b211aa048c5eb173e18ac04843b39fde1462048c0910ebe024414b841901220ecc1e787190bd6130c5cf8223020e197c49688e7149e222a32fd04d21f23f8c27988ee876702441d980371caa1bec11181c703820974132865f0d011c660b8826500ea3f0220cc091052e0ecc01b8e5524363f041d980371caa17ac0488b9f089a088c08381c7023614c415f825d08ca099c237880b0e321acc42d8809146623bc6c9841894672e4c4048de721111c6646e8db711be236c2ab9071100d19ae296800a8cbf01b41894091973e17ac048862b827a08c478380d1198d024601b83b31caa17ac5cf91a90c561c6432f866b0cd2180c69d82910df633a4226802f078a0244237849f1d2602ec28d869f043e39bc06680d3034e099c5a1880b91f2177e2ef89228e3300dc1d985eb173e46a431580370df633a401783ed10161a040f3819d003a064c38c480b87da39546748a330bfe34a418987198176098c67384610e32202a69dcb9f1a73088c06a81209a5330344d08009005e0c444054a3394663042315c3b3006e1bec77883b3006e39542f58b9f089a1bec674802f07da067c301862b118e43e42df88c1119222fc7a188c69867079c0c9819d04b92e7e1d9803717171bec73b4165931605bc0b2921e8bd70ecc2bd80370df63bc45c584d909ba17ac7d84b8b806e0ecc37d8be30af633a45c5802d07da067c1e280910936127c74985f90d0a066c5dc82b905d52e2e01b83b31caa33a48519226876700dc34583b30137026c5cf43b3806e0ecc26c8b8b08be3a4c8b4884e97170ecc2618b8b1865341673f8d0189e6246267ec233161a28fc10e4b8b806e0ecc26c852d22d22e2a619d23522250c1637b83050d85289e81a85a08767341401b8cdb1866289c1d982911a010ece6828c33164a00dc66d844909e2030c67e83b32136002a1d9d0ad057e119423783b30d5d341601b8cdb1a09) (ReplayFast.packedGroup 6 0x25e2333c0591ab611bc2518499215a199c3018a4f0d1a365e422884b14022dc43578939122a2bc4472466780b229446ad84a30ccd35d682989389acb19045d64d5b80b229440a484650692358c68e8d211a7635663018d57108a429a6abc7371a8e232c4d488c69a8f24e44998e71124134ee59986e69a431bb46ba4d1d94a211946b18c8780b23a72575c0ad005d294628f8aeb080601646358aeb09ca138c3178a51005e016426d8529061e15ac0e08e9d05da38f41c9867e94a32bac201805914a231ae2378c45a302429a528c05909b605245284aeb80b2136c261851f15d6211e23784a3108d2bae02c84db02922ba60bd8a9592ce42c252aca55115d211e856884711c6244c49b8c871279211e346884514021abc49c8915108e239253ac5bb1b661a32528c44714a1261e0218986829329d427184e5029200bc3eec29d23e9052627284e309b61f7454a802f00b22eec3388148952b29d43ee8cb909ca138c017805909b60a747ed8e9d09461c123eec7dd14eb177c4be829b0c7e4252527d0ad0f9b238c48989370f9a24f2526c3f70cfd1f7627284e3005e190408f87dc82f7016426d8e9c80b30164293805902f620642ba8a4d149e18fc7dc82190dcd293e526817b00b210f42ba86a11fd61bc440c8a4f05ba2efc53a80711fce00ba53ac43d0aea14ac53a4a4d82f6016421e85750d421ba47f58a4d0de2138c21e85751032147c5278967084e11bc1608ff114b63482527c43d084612841fd8ff3068d29360bd843d00b215d435086f11fd614ac5268a4f152a18fc4be4a9595d629d689c84230942002c1fd830b0679293e52680590a5605ec21e85750d421b6c7d9807523ea40bc2114a4d8a4e01624c3c2b104f2065413149618dce02b42948bbe90771bbc64247dd8ad614a43ee466b8c5e268a0bdc0590a4e016428f866b00b205ec6b1883b1092138c2728e83094247b4017869d10dd212629491849077358c02c852b0a523a0c25090d682f708c41198059107605ec34e8a9510de3e9c02c882590de20920bdc0590a56040c4028423085221242508d8502f6138c272802f05870a846f6417b800e2efc161802d134605ec0f585f7223120ee1188059053620ec34e8a9514ea258241dc805084621248fa921a8cd7016428f80591a7219ac6b189671076106c4c384649077365c3538b21149d19ae02c8d39002a19ac41d898789c613944c386a30db647a4017498789ca138c34c8961805e21be1508fda907701642958fe710761a8c37486ef0bee21bc0f58987102e20d44b0800a930f0a2466c897982f643622d7c5af1e7521be08c90089077016434c8825952a261a335c0590d4e158410f45af9b720b6202cc0590dde1ba4378866b087a3fc4574883b17ce04f441282250d363fcc2d782c110de254c237897911a2293445388c7107b20f443a486f90de31aa2d7c8251fe6016434d86f10dde19ac5748ff1107604f42978103087a21242d78343000e30e2412c0590cd63fc421e86a7104a1b6c10e4ae9887a1fb42c082e71fe63c7c622483b8cd63fc421e80590dde1ba4574823110760b0416e8d1d12ce109c2378d2192f223443ff88c69a3b0a6c85e4ae980b21bbc37485f70cd610f4353811310772c94335843d1a3a2122412c00d12fa3c2c06a8dee8cd7016437488d10cd61484690466b9a4214bc02c86e917ce19ac11282330d3a08c408182891a76138c272882523da3ed42508e83085200bc01a8ae90b7220ea69dc059046214bc11981030d3a16bc15c9184949b1ffc44c45af8b5e01643748be705121bbc2148d8508da16c42d585b50dce069c15081ea8cd7348429780590cd62d9c737466b9a4214bc73780590dde1ba45f38d3b0d4e355c2978d47149a19aa6abd18508363ada6a3c0590dde1bc466c802107fa14b41888c191ece087269dc59316ce00325f3c29b182a14bc6fc8be69a43016437886ef1a4134e614d821c96cf138c2728b669a3b08c459289bd01aa002c15f8e6f022e0ae440b8fa912c234742324d2b972628722ebca2d1402175c2378ab09a53138c1b4846d0a5a43325eec60517b916be9168fb50b5d348646688cb0b7a2c9a622c43d188a0b9c2508eb107f60cf268ac43d144520ee453883b111d016602c8f271a2a1b8c6fc8fa69a2b3c9c1519143208e1b7a685cd631cfa16da67cc52d1753086c00540599752138c371829b00b12c9e4668b27119501665d484e31aea457c36f83c508ca1264236805d08de1b8c148800d1de21a8421e88a711a201646e4909297532ea4650cf8b194132e673e811297532ea46274c2393d22012130ce4304c12ea601481d11f452e3e251826b0d8627a4721842a80b3016444d4b2791922c9c4624a9589c6290a4e3c581138d293e2fb8112947f04645864a1b8dee1a82177c6f705dd13fe2368465012e2b8a13dc1cb09fe139414f807314ea33e4374825f175209ec527483980e6192614f8cda89ff072c04884ff05362d0c00380750c92296412f84e31f8a00bc3749003182a08c420c480b8536047238cc29d1fb5192604881cb0bbe001403a898b005e11b431f836906ba2e8c40545df853a3452287cb97117d13fe0e58cf90122136c3788a43215d072e048850f0a56149c0e580730162336a0e5c4ff0396286c048856f0a4e14ac294850f09da432400583c7077a)) (q (ReplayFast.packedGroup 6 0x524173842b1b0a11ac1a482610a3e0f82333c66711650f8646888c9119a232c2de868d16ca2112130c12502920b9c2158d8508d6138c13083e10a460dba1f0c5f31359098627284e3005e0524092902d0db60b9c80f8a5904c10f4e7dd882b0bf502de27b84f9016e3102092c125055b0164467426b8f0a26bc3c6416f88de44c2092c0590292049436b816f09ca1b743d1426188563614130416f894609ac35f86c307a606942fd412589ca138c01782ad02de117c5bf816f094606a48568fb502fa11bc26182f70d1a2114425884d145a28045b889910fee1abc61789331aea24e448a8bc30c0a25ac27c8a550cae02dc0928bf8855b05bc25184e308de13940a48059005e1f7418a840b149a09ce856868d108a280435788bb114607bc139416f89ca138c01784e509c6052402c82ad02de086c02182e3205e01ac01183e110573eec4f98faa82df1394271805902de0f8615083e082df05bc2728149184e0b74817800b0a5620aa613c2ad04d61b6c0b7842b22ea088c08d8ae9857e002a53ac2bb187129561c1837d09ed214e150901a8e0f22ec40e88a28a2f13dc48a4273926624e448a851707b609ca156c0590542087480d823684e742b43468fff108a28043ec82ad05aa1e7c3d08707221a214c52a848b0e5a09bc139888c8e0f35d4490870711452936382886e935b2f1c363499b8b22396241fc01f05c638fa0b7c4e509c605bc01747a389c60f8228bc939125624843028a7487c31c147d2416f82de0a7402c919a82df05bc14e81491dea1b1c7e9827f05020b8c28b817ba03e29620b7c29d0bee2f5c0b7901f1ce505be14e84e509c605240bd83d306de3f4c748816e87a70b8c1c889ad08d505ee00382dd0a2e26b44cd414980b2233c0a4852102f505260bd814909322ba475b87831d562ba40a4849907a629340bd43d3829205ec24c895318690526574817b029201641f0862900820f4c41f85210f4520fe0158b6f094a3ed42508c110a5e0fdc33f819d033614b456f47a387a60f843d1817b0c522ba452684a51f6a304441f84ff8a5e00b41b484ff001616dc0218e2f21410f4e0bd83e10c522ba41e986e696df3adc8db43d382f6148415183d302f60f843d1868d108a280441f925f12a520fe1f087a302920164020802f02f618a4574883f0dcd293675b918500f920fe41f81c3230a2ccc25284a1182229321e9c17b15d20f841e988d08f4705ec574862912f90f8602c817b15d20f845b78c270f4600bc574817b00b22eb4297852d0016301e2d8807108d92dbe25185211d6e461474e497f8a5e34a23d1cae902f605244a9836909fe12843d143e182f62ba41f08b6f184e25fc31d8c0692ff01640bd8ae907c22dbc382897e96df128c2f38b6e985f1abc4954c2780b22ba40bd8c150c7a00a45d684a301d23adc290918495d3016457488ce9363358c17685b7072626c258fc1070ab12ba6271814909ca232401788bf0d1a212c4c883010ab2289e1508976942b16dc0c9867e936306fc33f475389c613943828f27005d16be60a8fa882f705ec2d7849908ca0d24690814900b21d4c4718931125224f44d889370de628524d8c6050b7a289c4d8475382f616bc24c846502922ba43a986f3163e0fb45d88b330dc52c7e379878309320eca574c17b0b5e12643c1846500e625f414d90148b5f01642d788ce94f7211c7da4a5189461194233806d03da25f414d8e73218e26b2423c29b14a116be42385af14f62aa47da846f21fe1acc07e8c2694f729ec2d74a95879e2c7a423c5af0946211c2378a67a3fe2342423c5af1f6a211c14d817b14a325f442786370c6a3d12423c0590b5e128c382829b02f61b8a2d7c84700b216ba4cbc7872126229a423c17b08ca321c6b18525224116be54a8c8683db09644d086c682f7016446781ed0292016402084db09c605ec25083f71f6a129423784031f5218dc0f0867f0bf2460a0bdc17b00b2136c54a8e9c85c31a344cb853482f705ec66f8e910b5e0b847d745af82923ea415c853101aa0a74111416f801600bc0b790af04b907b602c84db029207b423784a30b5e1a34422884b140226448ea41ed80b2136c0f68ae88ccf226c136892a8b5f24c449b893d0b7a16ba0f6c1ed09b601642928e9d19be0b8486b41ed89b6130c02c884703da136c272814900b205ec160902f1056199a4b0cbd71b7d20ae5928e3519de30ba0f6c05909b6130c4238059029220ac26d8fa902f60b0415c853102de097413381ed14ce47ec346893f908a280442941ed829220ac7d4817b057214c40b7825d01aa3a0c01084e509c627bc36b9215216607b2424c9ef0d85199e85685af0d1a21144258a2d132214d448c891d11b626c448d45af91c624c448989371d1e24a2114c071177d0526293851f14a2052402c82290932348423283491ac62ccc37186e70de63562114ca5110923474251846f0452180c3178059215a199a114cd1d094611bc02c8a5102921b9c4b08229198a24fc15085ae998b233c3e6d17f189627ea114ca510452258452787cc92c300ac4b04a4f8dce0a8408c802f078215aa3e6ca510dce052402c846d015a331233ccaa9221908a628f82288ccf365c34687cc8a931524089422994a2052402c86670c5e100c6fa85730dbe1bcc33c867102262ccc7da8229054616bc49f80050512) (q (ReplayFast.packedGroup 6 0x3ed4049884700f9034608d809300b2052403e816508ca119c0b782e7176200ac092896705622c9474d8e3501a20852158c967029211945d882e70a56403c7dc8c6d043220ca092c09308ca04940b7c11b0126119c232807d043605bc31786370c6a3d145998fb104460afc06a853082df024c0b78d3a8237052408d82e700b201f42018c6b02360ac403e840302920b9c16080590126119c02e8c6d05222344467868d108a28b44cb889d18562262158c11b012601f40b790c714f611920b7c09312f9046e0b7809300b2052403e8165023612947da82b10bf214942a885230336002c114863507d619fa114c229005d0ac608d846f00b201f42018c44855b04647dc41ff84e611b20e9c17712ad026e1f5809a82df01f4049863719c9046e5c8809380b2052403e81650126138c272802f023618dc66f81df02de0b8c8178e9123da01ac01181e1056230fa0b7c07d1f6a07840a482e70c6e0a84592811f0ad6074c19181990cfd05962b880408237024c0ef821b008646b2049c4e509c600bc08d80931f51052e07e855081273ec40a4805909c6130c03e8403012611bc17b8041054208744298eb1044a004c1a083cf02961a4c489893d09ee2cf487f414b908a213450087f721fe145a049c0930856052c8ba80b715d1052e14e821d0446082c0e3825c81271394271802f0126046e0a482dd001602de150811b0445024e7d48fb100fa024c02c8403119e11bc42987cc8127138c0a48e3f107e10ac049846b057e0dba03ec07d09b605243c18439055a00c46d1407d80fa052405b82e705c6052c192816f008607fc5f3833502ca3d440178c1f0c7613fc7da4165829202dc171814b02de01f419281ff02c90cd6158860083ff0014251842503fd0c960a58149016e0b8c03e84e309ca05bc021802f0c7a00cc231806b0046311c158c1a503462ce20ffc04309463eec4f980bd03fe25520a5c32503be05bc03e805902960ac45d6414b80b20c940ef814b00f90c960ef816f000a01f42518425183e0aee31e8ce483bf138c272802f0542016483184e309ca214c017416f829201f405b82dd1f7d03a63e28faa816f077c03e80b701d20ab40b782b18c76301c01742ad9f8201f20efc05901d2128c05b8bac836700ac1b48f3a82df01f4251816580b2052e31e8bac81d302dc03e8eb701d2086c7df40e9972202de02c80b70ea601f205bc4e509c601f40a48059094636742d7917506ca149c05b881712aa3eea05bc52114ea3cd44cd85b10b561b1c35f809f050e1b6c0ef802e80fb052403e849909b610e43c18465016e2ec401583e9182d02de03e8ef7029101f60a48059016e052c0b2816f126224dc03e82c105ce0b8c156891f01d224a42dd893d0c0a1ffc615846f0ff606cc232416f829201f417380b70296059415682e301d20b040b790ad08ca0d243468845145a1cdc29a891b123a30c448c42ad82920b9c17182b101d3259c25183d280fb05940a580b700b203a403e8bad05620ab45928aab09423cec15f8a88856301645d68d650c7e14a42b38bbf15d6088a03ec51f001a149403e8fb501fa154429187c515bd01f6233814d00f90ab602c80e9029602dc03e8b3315561c1437240e982ca052c05b84a308ce03a40a684a304360bda0b2c059119e05240b282e7029602dc02c82ad05622eb45928aab218e3cea158c2ad0292059416e80b700b235945d6863f005e2efc5428f56855b05240b282e7029602dc251846708ca2ec439d802b003a01dc5928165016e128c23290c70292052c4b38b21066a0c94233805d05ce0b0402c856b18da0a4408c8c4b0d26437c4228a2d0f0e42dc2dc86730d8e07bc56d4165829602dc02c81651722128c28f82ad125224c449b88a1127a22e480e860504da216c4d3880902ba057c67642ad816e2e440a584a308de19e4468426181f205420b2c14b02920c5402c840b0892059423784a3215a09844988937123e228449e88b9203a09b442e8815055a24a43028c3117ba0e8c1f042ad80b2059425180b71aca2eb431f802f05464032139c3c105762efa130c26102ca128c237814b02920c54205827284c302dc130846d06920594251805908de2eb43018aa7215a280439b86af1a8d098602c8165094602dc6b282f700e200bc3828a4282cb02dc5c8414d955602b4373414b816e052c130814905ce205c22f84a314123bd20a5c261016e05240a582dd05c61e8c0a68fb5084245b20a6c14905c60b7402c882b08c9052e13081490f4617dc0b28fb509420ab40a586d700ea261a0a5c2790fba05a4079802f034e39ac15881eb029610740a68f1e8daf09840b28fb504f21f7415680590f4602dc36b8149005e002c15e8bad077e092c4cd47dd853a18920b2c7a300b202dc130846508ce01cc3ee802104f205946dc882b95122eb20b2c1651bb51f762338465085601644a1835d215e40323d1c0b714a11b5e02c85df0a5614a436b8bad159e1b7631f802e8daf128c5d4445f8536489a1f0cb5d0ffe217440a826b13510ab614f8073109d098613084a3016e016414d900c84c302dc233806d08ca262c71f8125a18e25f205bc2ad024a098422f80b716fe3ec205bc2611f6a05f4251846f09ca138c26183e1005e06a43468845109a28043fb910d127202dc48a43e184c20a6c8fa4261829204941738c63024a) (ReplayFast.packedGroup 6 0x1b8c15180590006024402086e9148607520a5c073177d049e2f6867e8007233c0938003008206140a5863b1bf21b7c38283690c7601640d9895308da25740358c111f0d07266bd8b4914e10616001812702960164460804102f606141ff888f1b3e254a0c2c63b06d21b7c01581c912a611b42db86bd219638bc10a414b82f63e2c001868d109626440a581850c0625dc2ab41d582f600ba0c2c04102f604d4464414b808205ec65e41359f1618e2093c00302f6010409a829b1bf2049c0174135800605ec020829b1bf2303c81d802f12ea0d94039846881c705b42db4003919e1a340ea83ff0452038c02082b1001a000c4228135064240fc02c8a01030a27ac0bd804123a62c0c58c86af0c6a00d416085b917f6052c7d8895d0066079c035867f07ce1302190c059140206140bd80410a4614948d18bbe82973ec4233846500d60d742fc814b00450ac6114851f00b20ac2114c00311a1050637382a3149e2542071c00302f601044be829b0dc61c1431a802f107201cc0048bbe807b03ec2a84003800601640bd80e30f5e01044be814105360c8445081cd078a23d4114829b126200f4489400382f6010400188cd1bfe04964cc8f8a8007038c020812500b205ec22488c906460e8446281d507fe1a34422884b108628b439b8b711322232c453860517ca3c6c39e81f30e1e000c4b487b90f4a2184569859d02b6476c19384830e510c8e32786471979049614d80e3024908a6114846c864309f47398a1300da01d41118ebb01a60b0e0ca8176845301d47d841cd8c8e00bc14f86e681c701045c288cd119e073402c88c51196147c46083ff118e3b943468845108628b44f581af15aa2b6480782cb10ea038c243803916050736020817b12fa0a6c31f802f00e6047428541c98b562cda0d4c8bf1a26231a0bdc04102350496465868d10962644092411b805200b467282a11f4500f6494893707fe046c4f5803d02f5052679a902880833ea4020814900b2149c048414980b2010460a84c303521ebc0e481d50d1a234446284850291072602081c90082305402c81a90f5e138c26181d50a423ac4346884314e6232444388bf10a61644221801314ed072631e86eb039106a629380408293211442689eb1ad901062718059029218dc020809107721bbc2b781cd038628ec2b5868306522a4a020c2c300b201043d784c3045223043468845109a2a043fb88c913d60ffc3ec88c5035212145d341a9835214fc45d4135908a210c5008707026a093624291d88453176c0a441af849a229a09ac897103a22ba020c8cf0292288409a82c3008211240d782290d1a0a743a4422986463ec20d7c4e509c606bc6cc8693044a2d9c41141af80b2130c0a4864f118204d418a81a9108a210c42689eb14e61fdc61488c5045212146fe84f714aa06ba114c149144223420b2c30312d104d602c84c3058604d43d788c107fe1a344218a7320b104d6467816504520a7411c8059029204d40fb82c309860ffc19083350d2608941d18a591f610e8e0e38f0a866b0ffc4228843109a28944f58a0114e61fdc03e8d8f090a37f45e886b30d5e29547de43218d1a21144218a0114e63c3c03e8d8f1f3216520b2c29d045201640a48135089223d447888f70d1a2114393816511d908a61618059098608a43d788c1066a2344533922f0a7a12141ff8301064228f219ac1490586010431b84e30dd61a0c0e18e188453138c0a4833504523ec219ac8cf00b2052451082c309860a7422483251b3221144218a731e1e16543939156864b045c56543238c6e0a7403a8a5904be06fc73483f10cfe1f141c88e9085631a34501818484e723d447888ed21e623da114c00700b20a7403a8e190832207a0f0c51f012105260a48059058602420efcb6b118d075602c88c082930b0c02c81e10f5e0a740a484e503aa077c7d841d59252016447a893712621ebc14e811b140228b4489891f0b763e6429b893d01b207520f0c8cb119a0b0c346884b13220a8409241df80ea296450987051f89075614e80591426378c5928d8882930524467411b900e046a0bdca2d03a90526466814905860164460868d1096210c4c8817b1c82226c513855682f70ffc0b7c81d114d05260a488ca82cb05ec7d8414985861a344258991053a0496464811b92ee25aa079c90f1216225c5b5887c81db238455d891c81a3480c479409b8d86258435f407d921a23ac44388d880ef30b44754059829201f402c84db0de6392202cc07d00ee18a404d8c7b00ee01640a4807d02ca034407686291f6a1294608802f07d60da450a40ed80ee026c5b7907d01a3026c03e80770c52339204dc4e509c600bc03b807d0136077c0a4807700fa13f4314852f01a20b740058043084e46cc608802303c230fa068c52f19f1026e7da845d01d9024e003822880ef046c0498059029201f40b280d11f6a01dc17382dd084203a43b2809b0c5e18d42988f672135026e03e814919ca1b9c33f8a8507d600ba03bc0d11f6a129408d8059029201f40b280770bf2052a03bc1250292046c0688fb50126016403e816500ee18bc31b8635005e0a8c371866d1d620cf41a0841d2356004a03bc07d0292339437382a3005e01dc59280431f720ab410c873280ef129457183eb1f6a3cec03b800b04e6026c0798341083a4534009412581a2)))) (q (q (ReplayFast.packedGroup 6 0x1b0c07a878300060e7625181ca81eb09f436086c3073a03d400287af19c2008c40d803112d91ebe00e80a11c511e0e13e86c10d860e7407a8e2d03322f340118aad0142033c71441358dea233437488d30dee231413e8783026a230c3d7846f1dea1f34118827d041e084441a8795008a3f5c73947cd84fa08d483991770422016402180450bca206c03c8029015a05dc739413584fa1bdc46286e911a61bd4466878309463bd42dc8135046a084402c80430bca0e6c17b8423087a2c9a09ac27d0dee231437488d30dea23343c184a31dea16e43e6869d026a10f441a895505ee2c9a3e6c4a31dea09f4402839b046201623d7c27d0dee231437488d30dea23343c184c9080a1ebc59688bf0fce10f45d987cc8fcf1ba446986f5104d1f3626488670f7e115c02e8231137a1d9c131881901a637c23d7c7f10fde1efc4ef8d908f57149c6524783918e09ec46088c308e213242008783117e1eac27b83cf0f5e1f1c4ef87991b211ebe2098415058200d41088e5d0d361a741a347ab880211c43f98b990f47105401a8789846208423c1c4710ea72cb4530898281eb09f436086c3139228242fa8097229e03d490947498b922fc239fc2830d811cee5fb88ec8e6712342e286ae8e4f003c11e47078872265236ec6ed1c4a01ac3604425884a0ee236bc40509a2313421b82af06b11a0e238840113e110964b984248cf308cc1ae466d880a13445b44647880a1f8a321ceaf095a0694712463987de267a300c5e91601176e4f08f4e8b97172c35244db846a136a2e5c6a70b121c022d8c6df0dc2137c4d245af91f212144a0446988d2352c48344ff8d0613fc0cf432397ae0c8a2d5c5130a36167604e80ba8a930d4c30c85a0883310645ce453f8c1a2fb229ec549042d145e21d8da28a1f08c426d44ff87ee00840f344e9803a12fa26dc83b090e136c46284cb11a5139613d8c4889b7121c462851f09b620ec56b84e511a207dc46388d3118213a427c8c6f174a216c43486af0d662d1c27ec5d31f7913a63f789df16b1139651f851f09c9136e118851f09b628fc272c83505ed138e61d894089b7121c1188ad707a609ec41d8a8d090e11bc1188ad707a609ec3f3846689af1bd4727827d0d8228ac8a78097190513061ff88ea890f15bc37d8ef08907470c23bc00308c511a647282d11241118e1ff8be088c3234423d88c088bf00b40f3445d909e3cb412f444d8b761952221c5cb1da1109636185e7179510663d58a731c25100e21d8a1a87c311dc62e43d3943e241c48a847111ed0f1637b83b98d821afc13f8bca87471f14658435d8aee1a8a190c3f1064218c41cd867e866b10c4481432989d2000c2764323873a12ea008c00300210c8618683e5068107565168ea301be190c5008ab115ba19dc0fd82750fb21cb4204849083670efc1e5851a826b205c022801f13d227cc34e821082371bdc36086bf00d712c44f94059842239ac0228f7c800701ac00184db0de20164412809080d7233c035800309b6046c794806b02363c9c650411b80061bcc466806b026a25fc00183a100b213c436484490236229c460852711921a344228843140229cc0e4873f03aa22fc1f48c1905ea135c614413580061bcc466806b0006136c15d86ed17ce04d402c88d1114e2304464802f204a1a343018845109628044c881c91e362a3c02c8185993a230209ac639054204d2035c8cf0006136c0d9806b030a1b7c8af832108de2aa48e94321878a000c26d846480d701ac0d98ca0861f0a6c37141b3919606140d980030de6016446688a7118216f41ff830f1192181434690e7108a205450087d90b4609045ff430f80b206cc46083ff1552061400186f3119a016446088a70392147c64a88c703e625a487382cb130a2b52158c22b111d0a2611688748453075c38441ff9d722f2432a41b38366232a0eac4d7110d07362e78d60836706140e681b30742000c37980590892230446688c90b7a181434689dd108a0c0c500873716ba2ffc61885a3091e12341ab818318fd07360d9863f0006136c4be41b380061bcc03584db039a01ac0c2802f0d56000c26d829f24360bda0c2c8d10f12000a08dc0030dda2342038caa917fd01ae00184db0235010631b8c4e8007016400180910a4e016400180910a3e01ac0208071176d05ee2bb8b0a80e305ec36c8071030a000c377806b00b202440208f331e6e00ac0d98f57177d06ce1858a3f1f2d01c60bd80030dde01ac02c8091008206cc237846700e20bda0d9c60300b20614856853911ee23cc0688b7682f701ac0208c7a80d701ac0018059012205ec0208141948600ba035c18500060164048817b00821bbc0358575005e0ab47998f37146501ae02c800302f606cc36c86ef030a02440208529028211bc295806a828301644608059000602440bd8185008214a43778f3703661b640ea852b00d600bc1e6800b06ba11847b084c080d717dc02c827b08ce1194865802f00160d7403580230282478c14481fe828301640488577028107fe0f5897883ab0164001827b030a1bbc0ea8091008214a418781ff0782432c79d8465000a25747cd8e29056208cc114844d17362262158c00300b202442b4821e845308cc663844d07fe143a0ead08d116e22c445d8b97115106ce0018059012205ec02086dd0dcd061602080030dd2) (q (ReplayFast.packedGroup 6 0x15bc2c4808d098622e42208a37025113ce18e82fb0066161c2b78589011a1bd426b830f0536130c37086031a0912c63608bc712f10c760198587117d0bee0198587117e102c17d86f5146e00cc2c386f908810bee2058209026a00cc2c38589011a0c7417d875e863b23f443d89f511290bee019856f026a161c2c4808d0dea0bec72a8e4f189211bc463898109e50bee019856f0412161c2c4808d09a204a668088c715661f5c4c887b10fa628b418082d11952156418e89b3025217ba104cc93026b00cc2b786f505f60242049c6f510c22a72019c08d0dea00cc7278fdf0d86099c5a986a3044a12c40498e21026a1b24698888d211a22ac79e88af099600ec10487790f02277c539873d14321c7c3f38c2903e20aa44a6413596a61bd40198fdf0d46024c71084b1044a393c046813500061a14462888f10ea230445388c303de03943414135914a04d445e42ef99d60b640208f8a812712c437a86a3044a1a845a980330d86099c7ef8e4f011a22fc46384410126118c28682ef0bdf21cc0f788708a1b0bbc43c8d7310e10bbe44789f51181024e37a84b1012628ac01986c3012a393c2f785dd05de024426c846b0a520dba258c6f50d4608945a980330d86099c7ef8e4f011a0bec46388c3080a223c43a88a701ca20743bc8baa85b3386445c8dfe8067024c2f886f50066199416c86e1038639dc0f342d98dea39dc16c40338dea1a8c1198032865f1b8405886de80670cbc37a86a3011a024c2ee85f1152e00cc16c84b10a1a18cc331c02f065218dc4d146338be22f3436485dd044a28ac04b8975152e1f1423785b913120a8c6ff86e10986180c33188c90d0a18cc33c88aa8d0b226409a88b08cf318cc4468873115e22b459a8801101918ce0098483026a227444a8c6916c21fec17a8ab50a6904d60f781348a1b1bd435080930be22f3404685dd152e1102258cc1d13310b6601980930bba023419785f1179a25d454b846f0b72223c16c88c708c6232443a8c49166a1fec4db8a730e7a49440f88e0885b3229444589230e563082050c87513ea22fa019c0931456025c050852900660b62197c6f51de10bde11a8210828b134447f40938dea1afc36080a30d42051401189f3033a1a1433e8c1b0a1a150c21e8e9512f200dc29386310c660bdc6938092828b1bd40518021096212d41ca81c501a22ef4143408d8dea15ec2f4808d0d461afc36080a3033a008c1cc8395177205140e2408d8bd215ec37a86850d421afc360850d011a028c2a18023065e06845dc43ad875a05866798160813b3e7c00f809d1eb50db61428678823739341b687c50235265637b811b0bea0a145044987930e13144814987800641924bfc583161525e635f8cad0d8125de29280fe92c325dc1418285141225824bbc6ed0be925865e58e248beb1b0436185f5179522e626f88b8821b0f84086495d8dc61b84555895387960ca22a5c2311de2046c2178f070a96164a4a8c4c316c5245637886a09173138401748b7967a2c5a02dc6a70d4a161c380403f807e016a454c57904661a8c35388a1887e1c02443c60f24aa195243fc2971bb121867e986f5096a393a3dccb511c250d6637b8e1481930b2c16988090802291c3068a490eee1b3406488670f7e1cdc22a83ab0e1e1db43dc83590b7647cc4d58aa102fd01ae726806b06d90cc608d8d370dc621fc31d83bf17ae142467387c509620cc2423c8e111ca236c21888dc8ea7249c46e8753123112e647089831239034613d84b901a21ba437a804308de234c44788c111862b0471c8e010522029c652472393863b2a272c60d1c71034613d84b916a60344272846f0e462d5c1198be311b20d74485898112191c8e5ab87230aee32aa391c0d109ca09ec237884711fe249c46e83dd146a1c8a423c0d109ca11bc45f89810e472f8c48e8723123120fe55e89eb0fe20ce233ccbd70d81034633c84e516ae034446a88eb08de23bc13d88e909ee1fcc3ea8e1290771fd427b44e589860c3c2724839894a024241ad0430ab120ce75e8e96859b10046ef8413059a00e46f2417382e6098a311c62305261b3a415c4751b962fc219ecc9f11710c2e18582dd0679068e02284af084d04060d1810086630cc42fd48278c0e24da033c06708d5209647a847b120918c63198631005d205e76d86a71fe6310a2cec4391aa9144e2ce8512902b234c408c00311850aa63858c710552105a156c2a105460ab401747ef89a220423f3c6cd037a1b423c1c3dd08ea2dda2f9c4050221178e01784df1e5112ce1dc8a0909660a0436143ed89a2416a1b6c6c30966338209ac87503ee231c46080e507fe03d65068d42809316dc34082bf07da0db2021c1350bc6012407a827d00862ce410880fd0d3a2f3421345e384fa012409a80050462083c10880fd0ee61484909421b8092001c00280f50dd2072c1ce898b1d22086c5258cde80b3101422b404981ea1bd413e87831dea01642f18231042201243b98bd70b5a098a2f1c5f30f063bd42fa85e304fa01643b98525242517ce13e878880b31e0c77a80f504fa04d450485f3008a01646f1869d0a9e10b209ac13501e91f3649d8935125a3a3c47347af8846109c1cd89428f0703d4374827d073a38b43c18bcd032a2bca3c1caad019e065400587830a461eba3c1c00b0092148c71440f584fa) (ReplayFast.packedGroup 6 0x1b92166c47b13d628043ec81f3059a09bc2e386b68177229c331843f08761bc40018033017624cc48088df11e211ec0aa857b0d46089427a8ef11139055648d91f1154902ee0aa80bb1191151e48c91f105a23d4c35b41558de2281a05dc0330876000c4e484f1087610fc3318155024600cc45386c90906000c2a3857b0ebe1d9c05d88951126224444c91f108f62a923afc12303ee07bc40e80bb0fb21fec90b88fd0f5a236a2a3c6f10d45055601988a7087e0054364843b09061bc400189c90ebe16240aa85468ebf00cc44488790ebe31843b388709393089411881be93771bc478a8546936f3f6c2a347198de20c3c38c88b893672e4c29a49b1a2d204723d6c00f100e1eb20ddc559037615524d7c01f07e60e6405549ad8226085a4d4c0af1809021e2628475108a213450087f70d6606443df8405010e1f6422b872904864082239c5c717d611cc57d49a789023022437c6f3177622e436f45d98ae6176233dc56f0dde21bc317866b140e19ec15183bd005d26968f888d0933f22e4372462194ba18846eb49978d1a280c761498b8c42274a4c3ca2d14021f6450e897983f61ac24bbc6f71c3d25d63808c7c92cf1f9c5374951887637724a1c52b0a5243020e5c1cb14b5239621e8c7c89ab135450b48bd8dd23bc2456c6fb1c411eb630d87ac911b15ec4dd486185ce2cc41fd8551004225da418cbeb10d22024541855c902f0dec5fd48058a4643021d1cccb074639323d6c3010f5a1f4c267823c900343245e2821c8b9708cc2e540c9899211c420084e510d22e6406484128fa3131423d8d6f0e91104606f84110e850bbe37682ee8f9b19dc1698b6c8f93046411147c587ba2bc432e8eb903621c223cdc48f00721f423c0c693108a280424692450f9118ce6d6907e88231a1c208462d8dda178e2f186328a8f22e4371419b8f8e215420a86b711ed053631689b080f302bc0a6401183360042037c06f19b501a62a38046801701a4005406f80de002a018c0310015001e0038078800b001403c475f90f611ec43c472b88c2230a38fc6ed036634da078c0f1029e05442c280148deb2d1457842bb805a00a419482ba8d0b10ec5e9468188ea2342092c12511dd19e657888be8ccb198c2f1cf270546178a331c6f10c671b8c370863d117117c681b88ee8b5f16bc48b41d79b62075c5f9456990fe00ba286c46f1c35105e1ff8a18881b1abc2068534840b13c44c340e1840a105c69980e08a0b087c06a8e6e810f021c04784f889b7332c13f89731969066e0cd859289af3ed42118427205e0b8c4a1405b887a016a226c90d03b7348c48b419b8336052402385f703b616340898003008e085c17f90ad0f9a192c4238bed1062249a0edc233008e000c0ed87010d45076e0a4843b0d4d066e0a48047000615dc289843b0336136c3808b0a83370524082c513087a00542bb823303b62a6c295819b0209052651f8090808f135c4ba844d0506011c07b906e808f011c22680910292072e2b089bc8293004c02384d70a0a113424e80330122000c0e591e314b62a344de8773088215a40a4846c8a0b011c0f0444d808e024451f84d7093a113226bc04709ae000c0e580030ece26f47b68a5289af143437b80470122000c0e585050636119426b8441228e144e1198dd289af000c2ba84d706522f1440b45058a1a1bdc00180470396141400380910a262a241b783c1228e15dc2ecc1190ad5144e1c889ac8a1b011c048851f0066011c04880030396026c0bd86bf0d860694326917523c514160238b4289e7007c5eb8fba89af000c8648464889b011c001821b8396451a106c09f034208341434047808e2ed437b80330006233446588d3118a342410d8967164210f445f8af707ba21a4435880916e2442428f844d118d086e0238bb50066000c4698d090dee231446588cd094620146ce843d22ea2bdc1a4886910ce202439b91091ce201d628f88c6808f128c019800304360e7437b88cd1196234c462807515ee21a440484d7100a367421e804709db147c88444d78946232c1ce86f7118a00cc466800311a6132c160902f00da135c6bc88c680eb128c0028074808f011c7218cee89af0ba45048fd480eb000c03a898b16e643242768f6d0a150e76001839d04f61b0c7e98505171d12c6374834b85360c3c37083cb06472aac7d2431d8dee12ca05dc8f7017623920d9c1b3077e144a04ec09d05b302a47cf424d911e089c43a40bb914622244fa8920813b3e7c04e80ba84132af446041bf9182223c1a588c2826b026c19184b0825313245f5412591fe2434648889a8127168c478408d91a2230412688c480830d4c7e74033824a082409a80330b0e15bc2c4808d0dea010472a84d71c9e024c475889311da2354474887911de131470980e506022d843e98603145a17644bc8021133a0e5434081e7037e1c942db8d928083229c09288c1026a230c019856f11920234019858904120c7409486f509e6010416c850d0cc60e844cc84c315661f5c3ce87b11322231c18085590bde21c40078ae718f117be0f7879a8a1b0cbc151860312a237fa16ccceb1f160b62279c0330b12082418e812906021bd44698d31095a3b341f688ca85f70c0457a8ab282531bd47f6412585f600cc37a8041025204946fa412985f61bd402084f3063a102c10480330b0e))) (q (ReplayFast.packedGroup 6 0x28da167c23518490ab638089c6814f152c044c2cf0b4e086435585471152151c16785a701120ab40534547843235444628d09119a169c167821910ea232c2a388d30d56000c27a8645036235bc46045478d56206421e851f046225d4463888f00062dac461898510ba2fc228ec02d00520ca42ef42198b4e0224301851d0432234225cc2ad20250b3e46286030112169c28e8219119a147400185a70a3e0b3a10ccba312be1ba415080b10d4600bc10c83c70ad51066860821085f7132c71384f90ca22e9442d8b1a81133424044413588e212e2044c8d30c0602243748ba30986011c09a8b570aee2c3408384190a8e232430282fb12011066470892705f6240a09ac089013a011c09a85ab0b8223342a38865119218144418419120117062a98cd28b5715d42c089191236181448e41358112180c09a85750b4f232c4668605119104d6299895f0536229c0238593026a134c4658875119a230c44781ef0c8d04d6374809d008e110451b81348113022400188d31a0e169a0e4c2d1039226cc42d41c98e1207222d3c0890006342449a40898112152e04e851d9a12234a044c089119913d634088c2811302242b6851d118a0b3e4688cf1118e230c45f88b70e91022632588cd059e000c04442cf928a24b2044c0890a3a23342a384f50c960b3c496892511fe02744328475116e2d72167c5830c0a24044a2809d10ca181444184190a8d022628e88cd0a8e13d432590ad0b26004409182cf0c0a251448d8901013a219461b8088859f151c496891911fe0274432847501131d243ff871b059e02222a3c8dd0c0a237a17dc40505f5147646688cb0b0242b42ba84f50c96163430286090c1624b448c88810006027447f886508ea1d243ff885b1726485c7518e4101b215d41188213006a2bcc133800311fe0c54262840515f220ac280ccc10f0913d649589390c0a24ca269c94323c5124e296852f2266433443f846b16e600bc7b68a68884b1bdc2124445806a099c3c4435d84661c041ae43f98c0e39c21dac7091b9a124a19fcd8508b906c626284cb102902261ee885d10be2dc43fb86550cba061c0d88bf903b202243e28770866313945958a4685b30b9c2c0843d068e0d0c1dd8860859b184c2698b808547074407ecbcd050603f20e8c1d114120114142842b0a9e08520e8c37b08560ba47dd40fd979a03f41bd821483671314431419b91722e820a0c903101a227a05dc4810e59027637886650282027405d89150b06160437889cb111a000c46688bf1186232c43a8605060210140078b6107f2130c1e785ab00522aac151899e82831bc405d809d13962322088c6110a39027608882cd01761bc404e862f0c8218fc22288b9005e00ac16c409d859a02ec378891502821b8c0e8809d0c6a19a42e0802e813b1bc405d8111059a027401581b28283044416688b90c6e1bc405d86a5122a08cc2c94111859a180c46380bb0de2000c19884c3117218f431b86410d4a17ac11283b50282229c088889511362274339819b080a026c237850118d21fec29a82c11fe63d6419f43b58282000c1da846303ee1bc405d86a5044a17ac1668331117218f431b88c7114e066c256809a876b0ed40fb86f101761a9411285eb059a0cc445c863d0c6e231c0018141114e07bc0cd809b095a039439e88c10ef22cba1dac5eb10e90cc6166833101761bc47108c7d076a199405d8f2515561c7a1dac0bb0de20cc41da90af053e0fa42d543b58de202ec35282250bd6388446380030cca229c51b819a86631bc4371419b9a8242b44478331080a066c43d43318e7a1fec1da432f8dc21b7c14e88b8859b1bc42d842c5a02e0cbc627802e8337241c4818fe912010506378829b061e13840cd41118de228dc05dc11101761bc415082a311720502113c2d113ee17ba088c227114e02ec364843b090610fc37880030cca0a8445c82c500661b7c30184f517c608cc351833101360b3423788bf022219cc2d3411183de04444928927123216ec19144f581760a8445c86f1058a1b7c3018033044e229c364843b090610fc2a588c9117e350408842cd91de2354474889303de17ca162c0bb05420a8c01788b90de21994113843b087e3d8c45386c90906000c46088d1058a22fc46182cd11950c8e1688ab6844f0a6c05dc6f10cc602ec38c86e113761b8c555819b89be3e920aac8df17fe238205dc6630d9210ec241843f0de2000c45380bb06461aac3b3844509ea055444d88dd11de17c433382270a8e2f8c44041558ebe055444e9091112621e444841558ebe1aac0f7826d02aa237c46a85bd08f600ec39e819a82ab1d7c1808f3111121b9423d8be302a91d7e44a87ad11ad13d63af88710602222427a88950f5b07bc3d6488991e233d444944f589ea22748488879859a201a438c89b11fe13d447747ad91fe3464480475f91ae224427a88d48dcb2404478889d1106089c27a43238176193c45386630d9210ec241843f088a0c8c8a488070fb207bc6e84323888a02ec33186f10dc6137c327832312bd111637889b68177229c37880bb088a26dc4934445887e23840018903087623cc33186f1088a1b9449c90ad08f6383a372c95f0dc6180c74044458cc624bc21f88e10006240c21d88f30d92120c37884450fb20b340f78939132a227a222c8e10fa6201c55984c3088a) (q (ReplayFast.packedGroup 6 0x1b6436d83cc85b33fcc16c41298dea04a2312c585096e282434044e9874e1c2222fc02109d10fde860842687e70f7441d8af08757441431243a5838a150c22f83f686f30fcc1cf41ad81f616146af412b8afa357a087c10f0c1a421c366886910ce202439b8555075630c2087c3a5035a1ce43ad894d0c1a30c42d1837910b621744048a2516e22bb43478657018e04ac08743798d621abc047818306f225ba0d6c60d035a21ac6d58daf036a1c6c8e541ad8c1a2dc44c88657035a2bb23b8c60d1096210c5b889df1b5e195a275c0a709d51dbe28f864a816302c4017431b9cd2207a110c08f0921019e110852d00cd0886033800900e6052e01480b18532142a033c07300ce48b414c884e80cf052c05891f500ce0c6a0a5c02b029602c48fa831b06de007c039826500de034c8178c1308563c24105822089d7209c498406780e6097c427836509d6019c011475f8a4a148403747578a4240ba3aac5230a4a45aa38cc21f043a041c38c474d8b8e1714394471f92264714262800312091c6e667882c8e330a447c846ff912a3b2c44846f183622312372c423135e0bb236fc8c71d46232a36ac90308f623ca354c0fb136a1542340cd5f01f22f322b5c09108761bdc2b541c38ae22a4c0e18a068cd300ac2a544518e92236a207c60510810b7607e842b05d227cc10a419b8de621bc5dd8635033509b607d820e845301444fd420785ba108a0ffc097227d07e637480e083b336bc0ec418f8cae07fc114418780463e4c514417b83f21a4a075c18717b502ee26190ef1721018e287870102f50146228805111a5014e160842c80a301443348a0104da1acc51781f71896081c02940518cd2280413686b3145e048c37f8a011df209b4359838700a2063c3c381ef0e2a1d3405d89cd00a2280477c818f04da1acc1c387310ede1cb43aa87150e9a1e1c0f780eb15ba018a103cc0303de0144500826d0d663be41c387d9031e13c45178203081e124405dc05114023be40c7826d0d660e1c10380ba80a328bc0f7826d00a22eaa103ca0104da1acc3c381ef040e1f62339c9031bc223ca334c08d119d18f647985c911d911ce37986290b61114662d800319250f8e24187d8840f114420480c512c5044e0018a0104da1aac08988fb09ea1aca0afc15f0b49044e500826d13aa2312046c08d0226280477c91f1040e02743c385b907c619a42e4890b19a223f21f1c09d0dde29f431486e1052202c41f1832902b20f0c2db41138226081e001808d811a234a089c113011a280413686ab040e24242398de1087623e2103ca0104da0274103809d140207bc334857b0dde2d3435182250c7a35fc47d463d945e14840f78a0104da1aac43a84f511961adc2e28ad11b16354a089c08d1402234c001809d0c7a15ec0898669922233444814113940209b404688d30d66027400181128c7b0234469809d00062804136894b119a081e359811397fe148461b408d840e0234089843b1402233477c85c9118e2f4c02a4207811a044c103814d118d081e0898a2f171643d443a414d88762232089c8c50cd21e1c500826d0d5607bc6058ef90d6616e41c3846f022614cc0a680d9031e2ee429087310eae014c09180eb09ea031469f902e829b044c136808d145e2eac0a682250ff222fc28f84cb119205d61808830829b36f4089c8c7140209b44ea88c314023be48f8826d0d6611bc2dc8669011a28bc0f782390a5a19cc10380350856109c089843d05da358c0a69185003e008431e8f8f06360f2c76381751a1519ce5008ef904da1acc3b48599070e302c4ea878703de037c39887150ede1d340314669940219a48cf88cc8cd3280413688cd118e2ffc6de408d8cd202445178a0113d609b435581ef03ee08e404688c10ce6467c466856f0df61a0456286a88d0310fc68d88be8ce701d4048466994021aac3958b548ccf09b40f78203137207dc01d90be8ccb12045a7466385ba3b7c214465181ee084c322c52d2181131e2dc8e1a87ab0f5426384f68c7b0c6c19484648c6f1a344eb865c8c17011450445df83e61cf2271c4290a5a0bb2013c0270d7d11ce27186b31281019e051809f00ce0dac89f44318b8a11ca19ac1a10ef5086e19a857504350cd6070865e828b0e240a284d1066a241a17ac4310b9240dc35740e18bbe004c070858111a61484304827b05ea182c44f8893112a3ddc44e8e1714fe3a5a17ac907127224cc70b886917321f5461e90e918020f4c16082f51bf5182e466872b118623044658abf12f6385a304d1d111a5177e070858104350d66480847b11e1086e77888a114b50386469858108ba086c2908d0906b214cc18a8463189209342ef860911f621f44758897132638e423c847d10d22e643be87d501c2295c5074609918211c446145f196320b0427b86d5185117ae43687f710d21f545cc8b191c8a31522efcc4908c6004c2ef88fb11d6225c5608e388bbf1b344bd86cd10d221b43ea87f709ee10dc1e782f506820b0420988c086b316041ac421b88ba01a410d445d8a3e0ede29283b6879310a41a38d8507d6117443f83c88b830bd41a145ab979a09fc0b6852d04c614bc01884288b4f1d24695885a888b37842228dde8397296c0e5859281eb38542c088a7044a118c4638875111e03940f780f48ad7308c048454ba2d209722a3c43b0dee) (ReplayFast.packedGroup 6 0x5244468bb301c1052603088ad0d56102c030809d087e05244478061013a10fc11382d700c2027446986ab0a2644b216bc8a700aa234a113c061013a234c35588ad225a01844568061013a234c205827b118611ec268852703510526511821a819713dc1e78b11185102063778a0680c32314242814900c2089c0408003118623343a4807481031abc2dc867a80c3231424286f11ade018404081490dde2314242920880c30bc4040869d0292000c461840b00c23c5c1138de104ce032c73742278de223142428d6e80c314cc17880810d3a05242058441062a1bc400188c3118a12140308d3923b102060a4840b00061aac18e82250462089c29081bf05361c944ae40618802121442d885517321e6420a841308aa115c1bb82ab05ae0204639879f0eee1d1c0f98060844f08cc11882250292102c00186ab044e1c940df431d82920c74150840b05e211045ab86a30b02161c1138f070cd6087a18ec40b05e211045ab86a30b02161c3b3822685e30c8c0a4831d0de2000c46188c5090a099c178839d23ae231c4c4805d047e1e6446688550e910e76133800311860e7457942f184ce05243788003118610044628485075e1fc446682f1165a1f1c3cc845700ba26241e291d6875f28041aec52123a50bc613381490006230c20088c5090a20341784323863a05243788003118623142428de110b6217c5cc87d50fee23345968323075e0d741e2c2310fda22fa1d7c1490006230c40688c486bb22442c085f086470c7446681490006230c462831d06460d7411883ae83eb017c0fa43af880212146f0885b1732105401a8213073b036417a435d8fa22262191c1490006230c20088c5063a07dc3ae88a7053608741198226863b052439281490dde28dc001840b0d562d3412681be85eb23342d388c6844f052400188c3118a2334463888f10ea03942d3417f8d9a14847b7414982fe102c11388c3012209ec28788a7029234c2113c8c511a6121420084c9044e08e417a89df0f321b4422b82470e790bd646284850f8e215435991d904ce1e8a113c8c511a613242008485035e1f1c42a86b304ce089c178c7a3111d089e46287c7101906be4ef87990da21b343f38455075e29ba0bfc8c508161214378831d035e0244461846302fe089c17a886705e228043df86b308ae099c6c142f58de206bc8df42278816024446188d30d5632dc1138315237a102c04888d30d5612144348867173228040a082f50bd505fe46981af0816024418e86f1118a1aac242829114d621a4433886d173228043fb814105ea2cb40bf85eb196d05fe462848511a61aac20586f1063a06bc1488a6b012221a45cc814110ce280417a82fb02fe038217dc86d0fee2cb42f5889085e3219c500831d118a1214290910c835f0d7446288d30aea15b4378840b090a0c7419191d104f6230c0d788cd05e21b3442f87f705f50d7620588c5090a1bc419186ab0e021a8422080e1119a35bc17843238d560d7218ec8c5090a0c7443488671732280435982671e021e2218ec8c516b2234a113c4850d56211c0d7875313020b6a0d7c48510d2219c4368b9914021fdc09a8b2d08a106a605391f882ff1c045f1411b8cda236207acedf1c79026604c80be80d338e4469403b91a203d437b803b00860f141ce831d0f1616e446188bf111e231c19188c08077234407a88a70dee22fc08d80690ad6011c5da87fd118e35244608267111e00ec0f78a3f049a21d410189e51b9d046e45f88a70dee230c0bf811b119606a446382a308c602744698ef107da334a0adc80f0e7a16842d181f306aa0d3c0ad41a98dee046c4658033014e027446188cd117e234c29985bb0a8e118c46081a915fa1fec01c880f07f201044d5415b82b625920bfc8c30066233445f888f02fe029c46581af044e231c37b85f4835f229c44781ef117e099c1ef81af1182100c2f98cd2835f231c453888f03de1bdc2008425035e1de2212c49717c621d21efc88f0066233445f82278b76089c191c4010645089e3c588c082ff223c453878b0a42118c46088c70076089a07ac8d1087e286c2c6887511a200cc46680f502fe232a07ac43f085e286c2c686f70d4a25dc2b584250f1603d20bfc43f085e286c2c0809d12ee15ac461831511a613c4447864703e207bc45383c50b72231c3038b6b0ff628b4407882d07f226ac1a98355069e1c2c38787c30eda0f7c0bf86588c8f10fc50d858112ee15ac4618647118d21be293821890cb0b4c23c8b1890c7219c3df8869173211f420a808108ad20ae608816d105521866e687288fd71fac5f4483b887a3fc400983428cd7033409044ff813a18bc33586f509fd08161028910906316f4409885b1862112c357482b8b6e43341b48568904f148c8668d6a90471a3442687f710960b841d38a5519820b5240ac61514dd1ffe0dc8a6e8a0334b471c407b896a2f342518fd300f62c1a0e1c5011861067e2b8862f0386067a392c6ef0e3708e438d872483af18540eb47c58462121c36d8f068f5b184c4a6477b8df603843adc581087a0d0a392c30f114d1c6e14d86e107961c944d488228deb00b4014832887c3326451c83e087db0c041f6404182ba056c02043f38b7a0fca36dc43b0df628da36cc58106850eee7f9834385ce0d0c1a383bb1d6113fe37789a309fe0ef40cf46819ece))))) (q (q (q (ReplayFast.packedGroup 6 0x23cc47888ef0e762fac0948d7910ce21ac1d38737038515ae46988c3099200cc35582190d9a153e434886d0fee234c23884c91ae101de030803b118601dc2ba8c49147e01844688033043200ec0098547918a12de2388e3910d221b45cc87d50fee2c6416080ca80ef147c03088d10066086402182390076102c4618401189238e4434886710c62e4c5cc87bf00ee04d423882fb1632260c22b82cb0e962242216c2b91dbe10aa1fec0470d5600ec2588c490066234c21691fd10ce1efc27384bd008611bc35e84b7096a01ec29882bd057e151c40f80b1079a0ff421e86628a8f230c02e8058885b011c2168bcd096e01ec13f86c10a6206641318669000d10b602386ab007612c4624803311a647f402186bf109216e45eb842d0a8e12ba258c033096112be01988cc80a700cc46684490066153c03486c7050209fc01980a70d5600ec021886910d615044048b7103d232046248e370466234c00a81051d9e12bc844869900a635e22a7c033014e234c355803b0892010c5eb8c4900d221a4435854110122dc46408105211235e4160854680d3029c034442d887a2394257842c8a8f029c2a08105095e10aa2a0c86b16e221a45c9867901e514fe374830e895f3c2476f853089571a4c6bf8844840f2f3410344978f2a255a174c21f1dd639ba16ec42b05ba0ba42a78fba890f183c7b4447981fa0ba463141bb8376189c2aa445194aa0b5216bc6eb05ad0fde12e816d17990a7631486eb053a1b8215dc2bb07ed111624485c51c3505760ae85a280f712dc03d443f812a0012217c0af0c911096072903288071bac50343f782422b2a195c2cb129d081e103832a829316140a4419f87ea1bcc0cf43df840e0fda1e3ca0b07ed0f162428a0487871884319434b91721c12045c08b04ed0cbe376862d065e0d2c37186411171089e14d8953015e089a1ccc84314e6212c5b88d251d722f2442043898d26210c50c878112e10cd66c2833504c50dde2618cd918910cae211842705c6464211ec37b05b9015e02b823c864734946a642d785ae2a7218ec84514020bc60438bf085b3173441141c38a92070a145c28b13310b5e7e68fca853b0a7c14e802f0c6a17744cc83c30b6e095436042279dae263a0f0cb850c5e281c2ec83c71ecd03fe29287e501fe1d5422f41c98afa0b9c21c83f5037e0d1c07c8012837f10e47c98d5483570d3c23c8454829b3bf430e892482270cfc21381130851052607c8d5e82270e6425f8097131903ae03088c10d56012404680eb1fd6016c11288c911a6161c21e88c50226172c7f988750686231c072814910d2219c5c9877d101228045ea8e0724a2345a0a4c1b1119229743f3920a82271aac0fb85cb1a61023602481f70de2044c4698149114e34c4046886703561b420a4c113009223140a688c311a622fc464806111820524075414d8226234c02486f1117e232446284051c260cac4e287d30faa023443489668227012445f80eb1192231400186ef1186384c3e981130e36229a0a4c1091e72232a084c0670a5e3f0c249852d107220ac7da40eb9192012446286ab119a04244698003118613d40a68149118e0bd43a485c901ca217443a8b71176622fc3c18aef0c22183c07541498092232435588cd0212234c00188c3118a13d40a68061118207dc5e9814905b21fe20a4c04911921aac466810911a6000c46188c509ea22fc0a488c4829b018446088c5087a22fc0a4c6f10f71042646686ab00c223044648049118a1b2489682ad0a7e22fa024c6ab013a234c050843b11920124466912d17a601544538137118614844658109221204c621d8bd3013a1fe44e38ff30ef504264c8880910d620c48fe4049813a234c46480a1029a1bec73b88ad118e21d445f80e5001e012446586df0c2e0522024c43b0df61a9411280e5115a053404e88d303ee1f8402488c3114e02340f788370ec6201c3bc81311316494439e8109196505264ac87fa809314b40a286fb08761b9425584af1f263a0c608816d085236141328263053206747e18048828b126410b851709263a2209bc43b0932085c3ab8d4f0a4a4332050c8c100c307844638061029202840a288c3081609ec453852703c20274469813723e206fc5c98ce90a6906fe43488bf119a36c41ff81c8828b018404e88d3026e028429381be8143078409b81490d56102c030809d11a6024442388c3080211ec05087d3028a150421b8f5d20850786205851f0122230c030809d11a604dc29081bf9a1238e443380a1814227ac500844482cf05c491b4137826e018405086fb177a121c3e2866b137904de014802d170602860df88c7111e059c09b80610df639dc4618401029202820b3c13700c21bec73b81bf0292102c048827b190a229c112852723e2059c42d8b930efa078444c8abb112107862058667118d04de030809d11a6102c0f0813704f6474209bc1bf0292230c11388e1026e236c2e48832844f230c23d840103c206fc0a48061013a234c16b8885172e47ac1c4822685af11ec2008899172e227a0f0c1bf00c2027446986ab147e44b20e4c12d039106fe03081e11186052404e88d3037e2f8c37d88cd0a3e22fc33688c8837f0784126888f118611ec2008061013a234c0df84d1044f2afc0d787c6837f102c3558239037d078620581e08293102c030809d087e) (q (ReplayFast.packedGroup 6 0x149c10c803b118a2f340be846f11a6230c11c84c9080a38e443687bd08aa115c3fb84f909ee01fc63383751a890166052807d00162344019803b1186234c0138c490206136c058846f0d7a2f340b68c0f04c60a4402e8a6b10ce1efc02c40b1804e002c468807d014a040c29680e101623604363918d1cfa10aa058c027017a002c468807d014a038408184db0d321a7400a8e6f008600cc0f480b08207009c02180330a620ff4216828119dd02f6052800b11a2009c03e8141004e02f400588d1007601f405280e111a6040c25a8e830b55040e013852d03d203840198427084646346c08bdf161a0a4412a810714d6342c43486031012155c46440bd8016234401d807d014a009c021803311a6040c126817f0a5a02f45e68427006a36148c6887f1b022f7c133829114d621a43be888f034f231c591887482ff009c0a0c53105720ff421140e1804e010c0198ff1087a040c103801d017a198c29840bd84fe179c0b681a7075607aa052c0270a3e02943fc843d0b020eea052c00b0a3e148401d8c49014901f6292807c814b2344019923511a501f629580d5161a002c01d88d311862314264800b11a2010c01988d300fa219c516852f118e21d4466888f16d6232a03ec52f23f9002e05e86ab11a6038489680e100fa02f411c800b014904a65008bf081c708c402d40a591861bc48f888d3011221544ef86cd014a1132005c0e1017a01f435580270a5a04a429780e3173e002c1718d630726139c188814104ba05c45ef414185320a5c0d7400b81c6009c09486ab0a5a02f403e817f0016108c0898395071e0a6414b84e7062206ba005c6ab00fa04a40bf80e3173e009c005852f0a5a038405e84e7062200540e1842b1b0a0cfc43f8263053200bc2da85b30281070e01380210a5a0e541c7841d227e070c119869f0d3a07120e1ce6f043a39dc2c48ecf04b619bc2db41af9f86430a071c02702521aac005852f0a5a01f405e80e302fe06bc00a81c3085607fc25f41c3804e14b48c680231cde05b40f28589066a055a0d7c02710a214b4119869f0d3a150c1d2819d08be05b41318031085505fe013805b087a161c7f983c881c7009c09486ab001614b4070807d05da44f402d8ff1087a3fcc0898299052e3f0c01783eb068a19fc7bd80e303cd002e03e88c30b723044044885513be14b446986f10a5e1b4400582910b5a0992094c0270a5a02f42979187027a04a417b414187ce0f32094c76704ae44fa070c5210d5601f405e802701c20ab4092c8d311862314264923481c301f446980bd1186009c09280e1121e236448686f10e462faa092c57b1075038646988c3099202f40138125102e0382092c0bd076e02f446988c309920386046889b02fe270c37f40bd8a3e02f2064c475118902f646188d300fa0204044885504721bc446280a588ea10140d7408997e22312034c0890a8201a203ec07d00ea0124052888f004e10ec5e9845c814b01f446340818a4e47c203ec8d31186020437d88cd0612009c21d807d11a50206013843b1186234c51b888f00922544466807d89a2172429388cb0bae3682013c027019501de14d80810e49009e355803b118a230401384af00661aac01d80890086029413d88c300ee12c44698c490d9a232423888d3148202f407080c90bd6226203bc0270d5600ec13d852b00ee1ba414d86e10a7e10bc4a9407780ee234a013c27b0d5600ec01980a5118614840138527025201f4092895f11a6312400988c51182329425b4125814a010c00986ab007609ec231803311860a4414d88d318921b444348b99024a05042a388c082833374306814111e501f6019827b1186070c148829b00fa234c0258d0d2085070e01980a5008609ec4af88d31186088c0838cc706622322094c52f0a4e1484052860303860484094822300fb1aac01d803304f6118c46182910536234c62486d310d2012c3ea90430b2a01f45ad80c9119104a609481c3852e37ca094c0a5004e004c355803b0c0609ec29785270086230c090822305220a6414d8bcf005e234c62483bf0da60d0443482c11732457456388c080971fbc70040278a4e0294013869b0a09009e296852f014a1aac01d804304f6009c0258027227e025c4aa8ce10976095c12c899d044616dc6f9812081a311c446240bd88021324520883f112102c613f8e371d9d029606581c30d5600ec0688a3f023609ec62480b1004e04a434c88c3118210044698043006607a41198b0d043a041c148829914d633f405e886910ce2e6440487bf024a148415b895512e60bec20a8457006a017405242fb918611c45238910856f1b1c13f8fd31c6e3b3c1f2835f066e1d620e1c0cb0d5600ec220812981961aac01d80d1147e046c460827b11a6010c0198233184a2ecc62488c304662c3410e8107052229ac4348b990faa01f423881411dba1d4a08dc6e9004e12c2065c0a111a102c646188d30d5600cc021803b097a04a42998bd30b06149462484e708c647f408d80b111e223bc58681071fc502c643687f710ce1efc43487d5173207a446184710282115c22a841309ee0bec02e834905820f3c05880cb065a0f3208dc03323fa219c3df88690faa2e64355803b1222225c486890f11d6046c3ec81ab062a30a40f882b722b904a6355803b118a00cc35582191186234c264856b11da) (ReplayFast.packedGroup 6 0x2bcc65d8850814b025c05380630096234c26487132379025e04b80a5015b00cc06540a5814a08c4031809700761484056833b0dd2032a056c091118600ec008804b0122230c46984c9118246f4434886d17321fdc19c8134814b002c03180970122230c025803b019600cc231813d16ae1ba44698c49237a21a45cc880913f21d9c0838117054a02b45328035014a1054477833111e50296461847111de291c4794097812e3454052409780c623240258097014a0e8c37488d3046a132c257860d0e3102763068dc12379025e04b8063017a027409e40cf80761bc445f804b08ea1ee4466409d91a2012c00188c308ea00ec378806312fe2f0404e40bd812e018c46980a512fe2ef48964097812e234c031803b0de2029458a80b190d2202446488bf06022c7c58640a580c604f204bc231012e036437780031186148446882f500950276904885b10be1f543fb8339124e2dd44704097842601f6296918680ef01dc3fa833880ef19e4034c77f118d01062d180410b41018e03480cb0a3e00cc4668069118201dc031900f0025018e03188c30aea01f445e88d280fb012c2ba80330d5606c443784b680ef01a403188c3009606c4460847106721fcc5cc86c51631018e001807700d2143c118803b00c6086c380833a80ef149c0234069a01e147c26940678ade13fa025c03b1189012600188c30076231443a88c9117e223c0468e1311a21f5c01987b1173a233201dc03b00c2230402586db009600ec4a88049111d012e01d86ab013a234c21d804b00ce0b3c4f3912c80cf012c033810500d1019e342804b919a012c03388c28097012c21d809d11a6002c453853d00aa296c447406780ce22fc025843b013a234c299800b114e473c3368cd314b5012e033809d11a600ec00588a700fa22fc43a88c70b92473c0eb809714c6002c453809d11a6101409684d100960be44a7807703e63d2a04bc43b0016230c6d184991d12085a03ec06708760274469800b0396472203bc00b114e0274469868b09d6184c0a288c3080a38044a7886903e61dda033c06700761aac04e88d300ee2064896407784620274005860880d300ec355809d009232da033c51f0261016e37888cb1192233445f84051c75016606782c2808721d40ef88ca804f22fc46583f31199004606888c08017009c005800311a6004424985270a42128c084912c8023002c0138047008608c402c833f0022213c7da902a8023002c02388d1004e016c021823100b20cfc28b86f100060044469806d044603548668529057210b4090842908de23140e081cf0d3a1a7c6b481a880b3010c118800b008e234402d80590022009c00188d300ce0a4414b802f00d201b46c285170de201dc213842d08561a7434f90cd05820bb473e852b00420e4c0e290b9168101a602388d10006234c5b9846f09321bc4034405b80b2010c118800b008e23440138003026e147c03e805b01d6427203ec5230a4a433428586f5104d016e0058003008e234401381370a3e004402182310a46149486688d300ce0a4414b9079005e44fc42a8b730842463423785f90d662ee413380fe80b3010c7f98027087a016428f86d880b3016c84d805880b7002c02388d10006010c0138231087a135c00e80591e12145c213846f21fe21544ef88d305221bc43684059808608c4013843d0016135c00e86631fe6019c29890cd0aea213c14b802f227e2dcc2108f1e8087002c02380270006010c3fc843d0d4e161c2fb89ad00b5010e013800b00b200444ad804280b310ec10b8cb90d4d010e005804711a21bc4013800311a6019c021852b0a52433402c8291052e00bc5b9807788de01a634890fe80b347a428540438a0a0046005804711a2000c46980271fe208cc508829100221a9c351801508761bc43808ffb20f22154021846f1f6a07944658157156203e402c88da8087284414880271fe208cc00580110d4e10ec00188d300ce33f47fd90790ff62c3406a804711a21bc41d0844908162dcc03690cd04ae148c21691f11df60364021853700b324640ba891a808718ac46d88df171209ac29d40118b0616242bb80108017002c14d8a110085014e00e809503a5010e005829b004e010c02980590dd2257c29f8bcd09b60f2c217827f0fba00ba02cc0530086002c14d809d08be01643b3806880b30a6c4ab8223038e0484293817680a7010c0058077013a009c03d845f0a5e014c02c8069131201e404b800480d3028c14740599d82002a021c0430a5e002c021809d0a4e0aea021c0590016009c021829b013a1d9c10e833f022610ac34e82b9061e1b84037895280b3002c03b829b00a6088c05b8bf5180a025403c800480a7202c00540438536027401386e912be14fc08d84db12a604744c7400b80162344021807d00b2149c29480b1017a3614029881b0d8d014e052800b11a2010c0138059020a02c403e80690846212429488c30066149c10c88d3017a00d41268e3910d21df4133827f1196231c103888f00a62c8c5f740698016234403e802700b214a40528043020a02c446180330a4e086446980bd006a38e4434877d007610f444780e10d3a1afc2dc8069119903860218027020a0934293821f0ac21a8c02985b90d8e099c0d340bd804e109c215913f087a212473e869d0d8e095c10e40b180162344019802700b2))) (q (ReplayFast.packedGroup 6 0x14e03184730a42231c029800309ea234411c88c30de228143468845144a04a45e884fc80cf174c043406388e62312029c64f0a4211cc2cf8003118a13d446888c71186101445388c50006230c364859900c623040298695169e386c422884b108609c413785d30f7e1f644c885df0e52090c410896908b20abc1a881ba80c71a345b683c5192a211416982cb0482090c11d87871fc9014e112822b045a2814447887504ce3bec10880ef0c89012e8f880888093016c14d8003009200a411180b7038e047c12e82650a620254003404980b60a6c00182230096046408a850b009201e42988053000d012614d805b043a08bc111811500c604fc0a1819b0092263c11380670651018e2ff8c0d060901260cd829b043a088c08c822500b6000c461897d009247c4044885b144a1a540304049809224aa025c29b0446016c00180630bee01bc069804b04ca02bc4be8661061d01be005805b00c617dc0cd85ff0b720a6c10e82250446000c46186c90a160484606805d0c5e281c12e897d0ce219d418982670986263c194820b1cd2004c7d0832109060f4c13984570fbe1ef45cc885f0d6211a2031c29b0446035409085610a52159c037897d005e0ef40238c330cfd016e14d822300c62fd44ab81c700ee002c14d822300c62fd44ab81c7181a05dc0c9808d00b2056410e822511a204640a18551008e233c301805b05ce02466f58692811b0a6c11180770286148c3af802f0c6a25f4033c3bd0cfd018e14d822300c6034c0e382590a15018e28f800b00060a6c033826500f2012c04a8007006202340d285fd0736329c133821d044a23442158062811b019c04680910536088c2b1811f008d02460058067053602340a1826504ce0874112822311a2000c03c85970096048401681cf1f4a25f438285030b3a0242046c0670536099404a8267043a0894111810711a202344298119045e04e414780470aa2180c16080930292002c04b8931126e24a41bf88e2812f1a4c422884b140226440aa809714da249a04bcbff0aae2492049c0030d92120c0498693108a2804359867317fe0d62049c00b126224dc4128b9511e9023600580670536099404a8267043a089411188d10006023428f80790096001c7908fa5006225f419485030a0e109c031c063119d02460318060811b0a6c001802b005a012c03b406785360994468806703360a6c111852500ee073c37a897c80ef147c0904067801602542fc819b00ba099c14d821d0446000c11781430272154414782c100ce0524223811280cf000c46186c9143e120c359885b10aa2e643cc841318a6115a031c695108a280439586b280c3002c467405b8d26211446587371402000c461915b08f61b542de80928097097421f82648093002c301893d043a088c1128a5e808f002c370834b0dcd00ee31785b0806f104c20a8039171900ce00188c30f7e115422b87d91196009e1aa834f03e9003655c888e8017002c4538027001a02444618463008e07bc01d88c10022317a006c02711820034013803b0882144c01d844100c2234401980370dd2149c4e580a70a71003602488c300060032024c0270076004401388c1004e028446880490dd20036469800b114e00cc0068a3f239d0126013804716ae002c45381ef001a0934025844908c606c443a820907c2347c34187c704d2036c3cc852708aa2a7c4654047801a223a013c00d111e00cc466800b114e01240138ff10096011c00188c3117e1014709879d0bdd011e024802700c63fc4019800d11a6016c03388c3008e128c29088bf01760272033c8d30066012c264809d117d012601380631191009e0138033001a002c4538013049a223c43a88cd03de03ac46880370006230c02486e9080a1d6c46387e301ca1a2466687211639009e01380378016229c01d800d1a61009e019800d0016229c01388e50a3e093437488d1119a231c41e888e804f00dc3748527004d00de0068003118600cc025800b0a4e029c01384c50a3e026c23780771199009e01980a70006230c025803b11a21bc423a8026806702b401b80331fd62d340334033801a00ec00588a71a6200cc4688061118200dc031c00d0a3e041201bc033015a00dc02dc00d11a23fc4046888e806f00ec01b800d0016451a01bc0ad1fd61bbc73b8049001b003401b809700c6016c46980a5016233ea052c4cb0095016e0068037012e018c01d800311862f0402d400d812e0294468800d017a32bc8f880630096000c4618475007602841188e6f137a033457982670d6e21543cc89ff0fe2002c1098045051a05f406086f1114e231c27b8405119625241be845508ae0aac02f40bd80c6025c469803b0de233ec43488091196232430b870c801b00ec05280bd0e02018c0058097006e08c40928ef11002003205ec0631192000c46180a511a200dc06740a580c6232404b8047118602f43748033014902f6118803700c600cc778895b0b2500de01b8581017a08c477887f9019600cc0fc40bd806e160411a8d1516f609b407d87cb019500de03188c900c600dc46180bd081608c4174806111a200cc461804b00c600ec5ab86e91892234c2a791bc806f025c031803b000600dc02380e2817b025c025803b00161124460843d146e296c2c380a50dd223448568475073a1ad442d8b93118e14dc29a80d90582) (q (ReplayFast.packedGroup 6 0x14dc06c894304290026030801f0df21a5c42189df001200ae4658e1711990026030801f0d8e034437c86971086277c27986c3001200c471e842b203206fc860814107223b1c015836e80630afc0a18145015e3c0a004c6c701a21be427986c3001238f421590192182050c4d08e730a5600c2004c6c701a21be427986c30012206c09e854b03da06640a185070f5d04f609e81e681a3182c068423f811a28ac0228226846f0b8449140d589c20352106c47913e5074639b8ed91ce500a61178d111df603bc1088219242600a4003823682a703ac0df40f78a5a461c10a401f8816089403080f7003e12d4144823f204e07440a9820d0476250c8608315054e14b4034821d1ece0e8446288cd118e23243788822847f0894030801f1c0608f63788e3311a5083625a807704760f1a0a9c23f044d007e124827d095a0184144801f01b2083407d842b0582019e75688c6803f03dc00f8021044a018414480d3002a092437c8df7047a0054033824102a6045c71b42498df212b407b801f00c208941078d8101b2232c14480fb0487233477288c681ef018411289f30422083c022802301ee0a22120c01500ce055a11fc21108560b8c4f9423b822a087a11bc045026209f439781c50d860864011839105be40640a1417b972628943bb817b0a6d08d61198d85028a05041c690188467109c2158507071a050a118c4c9170108b6487890b1c8e2442115c1311b0235f4129422780ee109a01ec57f0079086e2d285a30c3a0d5a0a8c14f02a2162c00a42199fc2430210bc52f0a5a1062109c52d0a5e04fa105c521001507fe30a87ac83f7148c29281d683f31b3454a84f683eb10043468471155d06261ee81eb0d1a18dc30a8b7d108a122c2448a0117f2062435841eb8d1a275c57841e981fe079e08d8142836f1cd40c341ad80da05120d2c4051c721f9c7328d251381052642189df10962dc44228737145a102c18a86070d9e2c4c82785bb0a6a0fe44d58eb90f0a06d4660410d898a043209dc1030b3903363b88a6e80f30234361400b801618940e8807901430ac40304079801618942928f190a46463450486c704ce1614173855101b2074401a806115fe223a005c51f035a02840058f1911a6361403c806111a6192c349884313be47f42618e39028101e611280610d1a210c10e89df00630a4491c400b835a028400581eb13a200d429285230062033409d8f93029206640d285b904c606dc03c81e7128106de0d68939113e06dc87841e78276040c28f81ad0142002c03c892b09a22e1a09dc51f035a028400582e703ce1a4c0a481e880f306b4050800b08de3e4c2638148801711bc044808700f2234c0058bfd09a2040a066c22503d61614066846f035a087c09d8d5f0b722a9c500822b0d5e228a0f5c46f035a028428f82e70872234c00581e702921a340f4c8d31086277c1bb91fc83cf11bc469800b0b72079c006400b8112021c03c800b17f9079e4698845108628044ef86af247506b617381ad06f610ac0748ca68143204420280a103ce223c02481b7128d028644788110092101405041e7911e204420282b10092028645385e10141078e4a381ef03c3012445d41df84ca149409f41dd8212050a0ecc57f03c619f20ebc13f0281074e37183190b61073e2dc8e3080bf10043df805f047e229c02e82628397177c4b441138fce0ed2082c1050226008a0e4c0070061071e08d8514838b042477a4161836a058202cc13f028900a601480590cd1070e13e8e7314261dcc1088215045e1e520dfc14319fe05120ddccdf1762459c0a041778a161bd40a040e188121cb202fc7bf00be0d5422a405f8f7e1f6411f81f300bd01d62dc888f037606fc7b382a101c2233429388cb0b7601d2070c1770dd6038439f81e683831bb44db41bf8376149c28f840300d301a446641bb8a4e147c4d2403b8de600ea0d8c7370f7e1a1c2d2824908b106be30c89d2835707240df85ed025506a60ad8842834f16142a841978d1a11ec561418f8646063a094c845063a171409441938cae0e0432d418783b207720bfc22f0ca105de37581e0821f16f408740cb8536032a0bac44909dd00162248004800f1124003416d88920dc20aac44909cd051623588c282871194461414188ce230a09fd0cd118504f61b388c2827312844614137894a230a09ac4a9118501b603688c280e701cc46141318946230a096c3611185049625388c2823f1374461411b89b2230a089c49f1185042624e88c2820b126c46141038932230a07fc369118503e61b588c281d70d9446140e38d56328a070c6eb0515036e20283ec81ab3d9c7d240d38872061a068c0fd05b9033e20081aa819b147c1a140cb9caa0cba05ec579097102ee21c8638816f1bb416240a981524042058c46d1185002e005871e815b002c19e40a78016266a052c00b1d39028e00588028143002c80e409d8016446a04bc00b046d024e00586fc811b002c3814089801624c2043c00b126d01e6005893c80ef002c223406f801623d2033c00b0b1d018e005891e80a7002c2c840038016000c02988ce8007177458286eb1d9a018c2ee829d0c52000c0518287033a065c145852d15323eda031c5dd0dd60a7431490310d8239344f986e1071e3e1a029c5210006230c03188c711a213d40298c970d1a28140fd80671611) (ReplayFast.packedGroup 6 0x8600384ad085612b421a8baf1c6100361588693108629cc4ef8845145e10142688a19117e231c64487e7111e388c4a7400780c2001c21c88d300120084006852709a23322006c02b10d2289400640219b8a00246c284ad01aa05042938cd4800f01840038521000e002428f82b10121001e4698021000e009c346884314e630042939056804f12b4004802d00662f1c4aa86bf1d0610ac80c80268067027c04a842b1ac60512016c4ad199600b46b1822b013900b60df81430a0e109a010c009000e00b411c868d1086277c42287bf145e12b4293804100421b1c1338fd306e6234c7008065006a0a442cc821d044a080c3438a7313be30042688e391432410c3f3803280cb0024003802d095a008436388d3050210ac7e8852f0d1a210c4ef913f04b2342c3018e3880a71b1c7e98d85083e21fc3ac835f005e0a640594021800e002401684db0d1a210c4ef84ad0b72179c4aa89730bca00846c2806508563e541608d63056a08dc02987af0b5205c428885072185014e6858b7904b90086346884313be008412f40418a022292016c4db095a01040538d80800f0024003803101a9001e003802d006300c4346402d895a002404d85070176019a003c0090d1a210c53989df108a12b400383b90d8e1444020805301fa0b04016842a81fb28b486784d11c72300420287e717b2349417c80f58e86253a016c6c7050200246c2841f1dbe3c243ac802d02d9014e452889d1c2e227a003cbd7095a002400380410d763f4c424839708563614784814b1ef214640ba802d805a142c010c29100a5001e0038021073610ac6c28f092425001e011819904c6152c3348d851f2a001c09e401d884e361400e809f04fe3c24103401d9b0205cc00e820681ab12b42118dc51b0a0342019c03303fd03065eb80f48177050c6c2816a814f06b40368d63013b40640a0407d813e025403dc0d10855019e0a080d1203101062568fd3046a26744f78d5d0289009e6c28140803f05844d540098012009c0339027102227cc106837304fa018400f840b118e231445386f1119a1a4c202884b108621341f0899114e61fdc70880410a4e23242678e1306060b64086404190221a4c4218a73108a1cdc51688c7080a177c466806911960e6456a80411a66326a033c9f3096a0a1437686dd072e02ac284851909be0352013c00904fa018400f802700ce234c46288a70de21a4c7ce8293080a211442185df14321efc5398e11129e0abc39e824708b5019e013800913e6019c17184b504fa018400f842b037e03ac09690c10a56234c46588c5197e2322033c027001227cc25a827d00c2007c03b83c70182019c349884313be29cc45f88d3114e1bc47008293080a2864644894e80cf12d40148153084d009e00482850506034c37c800904fa018400f86971096210c4c889df14e6009c45f88d3119a229c3888db1080a30042ef82f9129d00ce3db86d6804f00244f984b504fa009c01981bf025a4304295910880a73804469403393e612d413e80eb037e009a014c029084d009e25a842b04660e6c6584009804e0e8c0048033095a2f3425a80fd0d72092c293801300ce409c02980f7032a01f403d80a708360d1203dceb1078201ea03ec3fb1e6a01ee31d85b680cf007c0308033004e2f3434a884313be21143df83a30d7204c423788d3080a134471c84550c060d242db819501ed00ce04e8027804e0a8c813806100ce009c151800900662f3425a8421083a3abc813824b002601f2019c0270d8e0a8c01988c7004e409c75785b91286018400f869710962dc44628845145a21343fb884314e626444088535119a1bc44648875090e29546998797021900ce36386c3204e08bc68882190bf6193415e821d072e1a02013c033179a04c42378009004e01ec030801f01d21d9446986931086277c4b6808d0176366c2b88845108621343df89df0fee380471c86cb080a07e422b873d048e22ba019c0270546018436385b9006503460a28cdf028101ee2568439084d009e0048061003e009c151807b02622f3425a8421083a092c009807d11a61a4c42189df14e6366c2b885c1180102ee42288430f7e277c2028e0109a2363203fcd8308ad01f6646894300a501ee022802700f301e451586c6804f0024030801f095a10e401380290df21a5c018c84313be00ac4694029837e06ec2114027801212b421c83df008a3bd472a80d10052004c01385fb07360e5c05d834700a60c344d8402782d22c1c334854b1fde00141f481c68013002401380fd096a12b403b8e830851009e03e800901fa009c81380610062019e0348033842a036458488c68063018400f800901fa009c81384ad0d2e210c4258991108a2f340be813108de07dc034824b128600c403380ad080a13142ef803280cf2f3403d8acb0fba0482013c00901fa018401382c10842085406c8066804f0024256802700ee10a2013c009095a2f340be813108de007c0308697109a1fdc421884b132221143df81f71286040426284f9080a232c4a3845508ae0d3c013807f0e2a177c7284101889a4622057c8db1c262462004c009013b35f43638d81008a0854108822f0a5e0402004c0091d5e1b1c73e80a4806308b448788d91222243459d8317081d002636386c3047e1b1c06885b900c2007c37c8697108a28b40048923013a)))) (q (q (ReplayFast.packedGroup 6 0xffc34988451096210c39b899113be105c70b8dab1a7a1edc28f88c9128e3c6c1228ad2801b002400588cb119a1a4c42189df1c2e147c08484b323fa48e42618291003a007c7e983ef05ca0e7c09681d701ae077a004c8d300c20034004800700a6230446688a707fe1a3442588431322277c2ef8db10a4e062c46440538f560022006c00d00c100d60c98034801b08e4004868d1096210c4c889df0f5638e4293800d11920ac44ed87c100631ffc367402b870a0e1c58c400d84fa04240e28d810bce01b4018881f1826046c017400991a601840048007119a232c463860700560614453868d048a3aa442240098012001c034800c80831344089400d8472018446988cd1182232c463888f07fe325412181f101ce05ec409882f10d20032004c27d000e002477a81c508de2f2c0be80410112234c043806f09d6018c70b84d110ce1efc39b80cf1356056402f4041800e010449a88f91276248c772868d01b221143d98de28083001c020829114261dcc2a6404189a238ca004c061000e2f5c13e8041126a24ec4918ee501b200246f140419a12232c46688c700561a3414881d1108900ae6848eb280170184469800b117e148400388c1119a13c435588c70056010445380530d1a210c4ef8db105a2212c5b8884513d60ffc3888b191c72253419387090fb6125422183d880a7233400388c10d1a210c36581ff008729cc1ff8c890bbe1c2a020c8c700561a344258991008208e4466861310290106536859e8057001c46082d1119a1a3442189df108a28b41ff8711064e1b3c30a802a806b369c32d40318212077407580f91fa6008c0eb806d02e5002e00588ca80571c242218aba803f0424363400b80c2002c346884b132213b2005c007001601843468845145a22fc4638d131181002e27880070d56021c49d88e111e6247434682d1108a210c51689df00162b642e188f3010e00ac84780a3064e1fa200eca090d7600d2006cb131b56181c75c801e801703b4479400981061dcc40d400780c2003429080090082223c408801d00120ac40068041000e0174466851f11921a3c42588cb0016014a003c007118a00240208811056222fc349884314e600c4021405d8c022d7c2f48bcd034204aa029c99112d6041c04b8f0a8087384c4644041800e23144698009111e003401888c90a42232c2ed8ab880671a544218a731d9500c628f800d801a018200ecc51114d003600482b10d26210c00e800d111e2044202816e803b0074030402981be3ab200ec00d003a00241588693108a00c444780291022210c5398405086e1d0c14d8223020e232418189db0e16044200ec00700120ac4349884314e600344088405005210dc447801d108a1efc18a851d0a4e1d0c2a9881105360474285805d0f52116a018c00d05ae2332014c0070de100760308009000e0ac400682d70d2a2114516888f102222fc37888cd13fa2324293829b04460464021400d91a6018400482b1001a1a4c422801d111e361c453401d8012001c1588693108a28bc006884313be04c4378888f003a1b444638527119246f42ee86c704ce297445381ef1a7a2eac57080df0e15007600380090de21b4467d8291114e1f24698400d91a601840148009000e0ac4006831502aa1a4c422884313be380471c80410066136c018808d003a17743638fd305020b8c1f880bf00a610aa019c693108629cc4ef88450f7e08e401981bd0d9629cc4ef87bf080a300450c87390f4e01947328743146101961578c4c806706f4365889d1e9e18742028033034901064ef8e39037a1b2c53987bf112e1014600874314321ce43d380410a4e28c44864041837a08e448781db060e00ce1aa8c4c8053001c0068009056200a4349884313be2c3c0198131001201047e9828105c610ac6c28f0902ed01060988079006b01b412f40338262136c04685dd0d8e00b47e9402982620024261814100da01e413f8fd305c60dda013c9671c01003646980610052003401380090562223c349884313be29cc71c8e01117e1b2c255868703de149c8704029801a002403082b1111e1a4c422884313be29cc2688e391196187445f87e7080a322407a400d805204c4013800d000e00242ee86c7178e3a0c05240298262009c0038077005100c60988bcd04fe002415889cf1c020a441fb402791a601840138131179a09fc23780090562273c70082911c721b2c34988450f7e101403f4027801a001c00480270bba1b1c7e9828100c200b40aa82b10d26210c5398031122e239c7098527125900c615886931086277c0168e011c720a44301822700ee02646c28edf084602cc6b183931a16149c0b891f6805b03ac1098144804f01844698007044e00d4003800905621a4c42189df005a38041488e390d9606f4539884b132221143df8a2f145a08e403b8d8508460b0412f826705023c242858ded020202bc013814d0a6a232c101859b0d0e3132016c007044e001c00480771b0a00860688422801b001c469800900ee008409884b5005a138c01a800d00c100860038077011a0024213842300421afa016c03100c100860608955013e332a003c009095a001c1778eaf0196190c712862d178e008c2fd809f0a8a10aa003c007004217a47184027913a224406d889a8043018400482b100420b043498845145a001c46381cf0a69) (q (ReplayFast.packedGroup 6 0x66c45a401b800a002444788111272000c20281e28023210c40e81e08013234c010888f003a002401b806b003600444858695108a210c500805113be35dc0324011803a223c0108009006e00445a58695108a212c4218a0116e2277c2e486b104ea35dc091840b004e3c34398896f0eea061c0ff8656804f172402f401b8c9e102c00d890b0f9e465a00dcb4b0d2a009c24488451086122c50089df1aee3c1400d87bb00ba232a035c8c7001213c40088123006e0084447801d081617245a58695108a212c4218a0116e2277c6bb86b104ea017e81c8a790cba185430981b6804f1a5442281d51195004601b80090042193c44780550d2a21144218a0113be35dc013801100be242c032c8b118163c1448586951086277c294904f0fce1b442978291027e097c1338b4f091225c202fc027111e008401b8695108a28046bb8a2d0012007420585c9169601ac358822100be01bc212818880bf0074205831500c900460028027111e008401b8695108a28044258b71145a193c00e840b215a03cc87f84890022246c0a4855e80231a5442189df1e0a21145008c0b1aee212c38e801101ca04bc4b84027806e00740048021111e102c46384f10b9201ca004c0090042009c44740598b9e11fc70d40278d2a2114028884313be0b34013400980421a5429380051242210c4ef88450e6e24cc1fc8b1308a60022013c4d1004d008646988c7119a01dc02f888f006e0084293801d081647c403c4021803a01fc0108103001618c402c40218042007203fd1d70a4e47c442b40218a4e15cc21c83f50616040c295813f004101662ec852b0a52343c02c4077918e007402f888f081601dc01b808100f31a4c4228a010d5e2314244806880ef13c4447801d081600dc04080738d2a386c4228a2d14021da435888751b6a0882037c8770a6d01ae7868db510f901a6349884514021ac435787691086277c034822080cb1a4c4228a010d621abc3b4884d0fee210c53989df145a0194671887d1e1a01a65229197037a1e3a032c08f0706088439684cb0f4234cc228405f918e234c34a8037111e21144218a010ed2269c4ef80650d5e11fc02f88611c7101962df805f8aa6277c20284d11c7228643f38aa2803315c41fa80188083277c020805e80c7023c29b8677031a124201fc0b9007d017e53989df080a380471c82fd037a2a8a00ec061118200744634035800a197a00ec88f006e0ac400e4025804a36bc01a401f8d26212c5b8884513d6210c1ff8417003e323c1c4405395f62bb470281b9146101365008769134e18ca014c40700361ca43d2896905aa00a200ec68d108a1044346884514021da4516899724461ca466b8c95171a00747564043828603e40eb4037800a234200cc439068d004634a884313be211439b887d11062c4c30383f91c8e16ec78284c903d609aa004c6071dca0fe46d58b131356325406281b5030209141d64007923a276429a400580c2001c0048005003211dc158888f10221a4c42289eb002100760fe8a8680230044104401980c2001415886930012001444780cb114e07bc364800707c62112002c00500c1005e26f88b91ece401a002c009000a258440886c9000e120c00e868d108a21344f587f7118a11c400c4005800a005c0048811008600da00cc1b30829001600288c4802f010c00c80050012005c001859910221b2400388eb11e622ac3468845108621343df87f707aa29cc24185df098a384427b845507b6018a021c005001220440038010802f001400c80070012005c3758fdf08de007440888c5006f1a340fa884d0fee06ca00bc8c711962044460868d108a210c5398a2d080201a43ec8abb118a233400888a7002e18140d885df0f52384200cc009000e0a6c0e1400580121bb40358004802f10044228843035227ac2ef8016800b002436e85b90df21bb42788811000e0db400288a7016e180c01b891d11da246c200868d108a212c39b8b711322010c48c81a90fb2168432a8b3b00320c9c0f98355062e31ca021c0b7038218fc7b340378c06204446084010d1a21144258843145a27ac39b8b710bbe219401b86551196344c56a8e7105960d4c3b04037902227ac20085df125e056c00bc01708fa00da002c6dd0dda204413e86c3179606640748e7304c60a7c00281c8801301342908061118e014c02688d300122314003852711921a3442189df10962644310884d0fee2114460864f00be1bc4021405f801208f2026c06111a6013428f80091b8d013603088d30d1a231c4658009118a001c460805f00a6193c4228843109a277c3fb86d10d9a1874021c9df0fce29cc4f583ff18521f6462c894d14de07cc02182a90fd6013427d405f8996017a029c05300c1018e1578c5680a7014c290806500a6002404688d3000e230446288cd118e329446489ed00c60ac44478b810d1a212c4c88a471086277c26686cf193a06e40f78a6e80cb149c02940639c9a04d40928f8080bf0024462405380a6018202ec737145a017456a40538012014a02ec78d07f1014e545800d91a634248c9400980c2002400e86f91caa229c44782b118ed002e039811f02810026030800b0012003415882890b0a2fec07d80b5013e1f2c50486a8801b018400688d2803f34d46d3401d800e2302006c0090a420024003800d1182342446588cd114e) (ReplayFast.packedGroup 6 0x2324012800323e200cc0128053102101760cb88aa80a7022470d40338d2a014c0128003006613c48f8864f1022017442589910f621c744228737119621d445f85490125017600486f307ea10e40d1850d0155014e01280030066005e00480170de6074a019c025102200c68f880278192386a012c03711a6009c01288a7119a26fc347402791a623240128033004e229c46580890061009e0298033004a232c30b8231004e06ac46240338a42014a013c033004b234c4648027004a1a3c42288431402277c46088a7152223344f181cd1af61354645402580a6009c037868f1086277c8de84c3004a08143069192804f234c46480530a421a3c42189df109626444228737140227ac01388cb0ca6185c5768e0511823c6c0dc87170e6634bc3dd843106ae1682013c0090c9e014c02e84f102761a4c42588430e3a1ec44c88027125a239c18088171116003c18f80650752397a013c00900ba014c09d864f102e2324349884313be212c3d884f1114e188c43a8027117d017646988c900a61a4c42189df159a464a02ac00901f6069a029c03711a6231c464868f1086277c42589910c423b844228a2d1402017c6d68787114e017401480550b7e25341e1876b04e22d3c04280530d0e10cc0b18251018e1562029ca730f0e1f642ef8f491462093c2aa86cb086d006e2ef89910f821f3431180530656006a03ec26f0d6d019e004843907bd016e0108de10116377a02ac695108a28b4500805f1086386c358853504e208841658729081a072a028c8c9118e229c46988c50d1a21144258843140226444ef8751005100860fb800980c20ac4004851f00c2008444782b1001200dc347884500a2016c453402180420182012c1030276050c0a0838b0765008646980370562008434a888f00fa025427888c913c621140288a0113d623046978024804300dc4478021013601541588009012a2324466809900ce04ea04dc2b1001200841058695108a014404cc6951086277c42589910012232429080a6812b018446988c505620084349884313be3294564407d80422332033c68f1086277c27240259086277c4228a011aee212c4c88b71004a25bc2e78653019900963068791052a06e489580248017002c0f4802e80b7148400240218142008202bc30100ad012e02582711c15013608a80f0805328046ca83c28043018401480210de6223c408805b009a12aa02dc029111e000c002807c804300a4447800310220254349802100b6019a010c0211021024e180806480cf211402888af025222d2014c0950a3e0184014806711a600ce4648033117d019e0148099012a223c01b81ab01362302032c727001e042c099855a80631a3c70d8b4f1096210c138899113be188c2184029812a147c03088d3111e024c11c806701462324018802900ca1a4c425884318ea26444ef80ae8063230446583ff0f021a4c30b89c5108a212c4218c75140226444ef81f11d86359c018872902ca1572057c1f100a5029e45f88cb035e025a051c5210129024e051806080fb08a4453406780c2234c04c80950146024c0d580670f261a52036c84b13222bb446540678206002c349884313be024c03385f900da01f40a0811b103e00ba033c103001607ec29285230986046c09f86cd005e019c30181d881471a54447803701462112013c653004d026604a851f0131028e02888a68083010404ec74d1d421ca204dc47b08022ca204cc06111a61a4c42189df012a14846cd40979c0a1ffc576409580120182049c1030123002c10981e90ad1012670086531dc229ba002c0050091016e002805a808f0014023408d800a16ba044c00508c1021e0028d56810700140614081800a0bfa03fc005069901e60028e6680ef00148d84073800a32ea037c0050125019600289328053001447b401d800a0a32008c00512422fc44854009918e0014468801100520024447801d081601bc032891080df204434a8845140201bc1784029803a102c00880091022223c0018695108a008450091f117e207544874009800a0044004801d081601cc014892a80e70044469888f000a234434a884313be212c4c88845140228b402f83c30d2a21145008c0b118901be2e984891c3501ae09c802c80d303fc0584029913624b448690670d2621144218a251402277c5e88f0d0ed21f9c90786870d2621145178a2517a228043b48f0d0e522b9406f8201080a210c4ef87e7109a1fdc01480690d5a0f42008c01d081613c44478011006e0194466404d800a07bc45d85e3009100460268003002247c4447881113f628b4500853712f235fa008c04d111e000c408840500221a3a032c695108a28043b48a2d0b922d2c4c38a1d0d6219dc06f808f01c20882026c037003a019446986951086277c42284f108160134081888f00a2075445388cb0016084c0a084c302361b440b3802e809b1a5442189df109626443108845009a223a032c0091191017e2ea86b1031a14da02ec68f1086277c4258991108a012c1388664809728043a883c2804f0c04393401b8d0e28c438b894d18021eec385835b056500264638009111e006c34a8845006e172402888a719ee21d408c8aca80431014008c0050021006e010801b00121a544228a01119a2044001804a804313c400d8009111e00742058695108a01440ea88cd0006))) (q (ReplayFast.packedGroup 6 0x5c00e80111f2648f41338027005200fc608802305be0d8c1bc4011802248f406c8267006100463468845145a280429b80108087247448c8923021e246a00bc0170b922464346884b108626444ef80430c9e001c00e8f0b05360c9408380470c06155a021c5c91232193c8f8800719860b6c2728b870102130c081852f0085005e8f880451022000c48e85d30d1a212c18e89911222000c4938007003a3c2c00b810710690116022804b8d1a212c421899113be012a009cf930025012e003823911a601244644045a3e22334020c007003200e40358213005a008c12f8029026e0ec2004c0f7001100fe10c8008807b250c0044021804220a201dc02104ed00e60a3800880671cbc0044031841e0022017c0211f7900b673480088053011400440278422002200fc2790011007611780088037018c47640198012051c1098105028a002c075831a801f001c109887f001e001c109825f05220a64719802f098601a2007c0090d1a2114500800704ce39a450280e308de00b2006c9eb1402016a003c009000e08940078289006e00345fd80b5013e099c00e819d009a14844658019003601c4466401b80122fec05a809f1cda01cc07d80790afe00f401982ea80332014004400d806e231c00c801b119a1724006401b801200dc00c8007118e003c40882250d1a21145008ed500724824465846f0a5a085c8c380731f29003600788111552003200cc00f000647c400388c7044a0056004923d1da62c22007c00705120024003822511a6006407d8bfb016a147c04f88c9003a06740078015029e1a34290810700d9003e0048007003202d45fd809f003a067400d822501f601e4469800f00de161402a8521043a09840ab82c1066e1dbc14880a9022e0ccc3678bc510d2146c5cc80768037002440b80198012003c8078034801f003c00380250511003e0038289006e003c46488d3000e089434688451096210c4c889df003214844658d03043d00664f58a01114e231c46087511a5e0f0a007c009001e234c464881700321a34422884b108628044c889df114e012c4634019800e08940818013117e1a3442189df10961ec4278864f000e229c311865300ad004e004843907be068c08a80ef01a607940a8400f801e0a24003400f806e003c346884313be232446991930026185c6de88c680271a344228a012082210c53989df1096264451685d5114e00a447584c100363252007c009102e0142003c007006d003604486ae800f003c28f8021001a47c40098811003e019434a8e1b011e232c422884308fe001c39b8123114e09bc12188290032177a003c0070026204400691f10d2a386c422848108fe28b450086b11196229c13788bf118e21d43968ea30a6a0374163870e803f003c0098811001a00ec0184019889e057a009c00d23e2001c00980650d2a386c04788451096210c5008b7113be234c4658019119a22fc3038b130816021c2e88af10caa112c81c4013801a001c00989fb003347c451688bf118e2aec46040138026193c00691f1000e003c2a986951c362114421848114021ac446588a704de22fc02088d2802700348f880070d26215c4228a2d140243fc463846f081614d403182c109e20292003c00f0a3e0024009800d23e2001c34a8845140223344218a7310962dc44088e1b08fe003c032808f119602f4453826f10ea02744b78405031d0036293800e800f001c0078025003200344698695108a280470d86b1011e41042788315114e09bc43a801f118100660bc800d80262332003c013001e1a5442288431402277c904846f0a4e47c4465800d0872108c16080071c8e231a009c009001e009c00980bd033d004e007851f001e009c0098693108a280429391f121fe232c4698857011e1a4c4228737114e09bc46083ff0712187c0ae4013801200941fa857100260064383803f1f2610843b280e90aca19fa01fc52b00cd009e010800f007e204403a8026807f003c28f8693108a210c50089df0a4e43fc8f886b11196023c453826f11a62314378919309121f9c30e8970804b403c004400f801e00da00bc009087208bc11d817f0346034a007c017010a00944088693108a2804007847b06b9003e460801701161a544268745108a2804042805d09e20094408807d00b2024c04a800f002e1a544228a0106ba0212007cd7b08162044240896f0e5a1d3c3a08021117e21d4007803e812b205c00440938a4202b2045c085002e017434a884514021674237835c810b009440880170d2a21145009209090211fc03e88a71af61ca446488c7109626445b885c9110e13a203ec0171199019649f869480bb00dc4628025102211d402e80170d260ebc422405d802e00944088b3f007303249044017802e00da019c00917f602d41178073013e08740118f6703ca18d41f58126802f00940018085002e00cc0128003010a13c4327881111921a4c4218a73109626443d888cb10ea22fc30d8301099e1c9a019c0250006021401981ab002e0094408805d11921a4c42289eb108629cc425899114021014460847b082a232c43a87d90c36133c01c81f300c901763498845108629cc4258991140200944088405116622d402e88731156171c267861b0f3601f2042c02510221a544228a011196231422282f080fb1c2404e40658e120b243a6807c8067) (q (ReplayFast.packedGroup 4 0x3414486951c3621145168a010d62023c007847f001321d446380091195003e0038003001647c400682891c3611bc295803d0a5204fc03d400d804a000a005c52700050026632803a8007003c00380050006003c408800b00120a24029800d0c790026003800f00161a344228a0100221ac413384970011004646392050007003c0018005000d003e007800b0512231c3498845145a28048f880070472386c91e805f0cee023c01d400f8022003c00382390d1a0034425884311f223bc4c889df0091003e0038213001e02440098104801f003c4694013803e0f5a007c00f0023001c005804b00d6084c01682630f2a0022005c00b1022003400888c08017002c00880131181002e00880150106005c23d800a802f020c3468845140227ac697800704721abc502802b005d002e003801d08de12140408859001500560258011000e006400788d2802747c400382390d1a48f44228a2d14021cdc87f848f091a004a006c68d108a280423d800d0d5d004e01d805f0306248c48d90770b450036200847b000e08e43468a0516da21140c88385001900460088007003a34e2008c0170022007400980150085004e0088017000e0074019802300261a3400a884b009e248a011c68d002a210c48c89231236277c8278bea802300d402080070072) (ReplayFast.packedGroup 3 0x610002001c00180048003000428f800911a6232400082250a420874465829105e50026000851f0006234c34a80070472210c4ef884b132223244658653012d000e2908001806e001c00080030a4e0012000c00b001e1a344228a0121fe022400591f1001e48f43468845140243fc0478a2d000e08e4006800109e2006c24680088003002c8f8800f247a1a344228a0121fe023c51688430e6e01fc046905100023a8c29a8c6501ba19dc39487b515ca373450c878d0b41000604791f100fe02348288ea3031a19dc39480210f6a0004062821a801f002c8f880070472)))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok2474338 : (runProg 6 (evenMask 217) (s2474338,get4 s2474338 0) p2474338).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit123444.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H3_R1_H4_R1_H2_R1_H2_R1_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1_H2_R1_H1_R1.H2 := by
  intro z inj adj a b c d e len hb hc hd sh he
  have ord : Good z := ⟨inj,adj⟩
  have witness := physicalSet len ord sh hb hc hd he
  have cut := (bridgeSet z a b c d e len ord sh hb hc hd he).2
  have m := witness.model cut
  let f := assign z
  dsimp only
  have Z1 := (m.pinC 0 0 (by decide))
  have Z2 := (m.pinC 0 1 (by decide))
  have Z17 := (m.upC 0 0 [16, 32] (by decide))
  have Z18 := (m.lowC 0 0 [1, 2, 4, 8, 16, 32] (by decide))
  have Z31 := (m.upC 0 1 [8, 16] (by decide))
  have Z32 := (m.upC 0 1 [8, 32] (by decide))
  have Z33 := (m.upC 0 1 [16, 32] (by decide))
  have Z34 := (m.lowC 0 1 [1, 2, 4, 8, 16, 32] (by decide))
  have Z141 := (m.sepC 3 (by decide))
  have Z161 := (m.upC 3 0 [11, 19, 35] (by decide))
  have Z164 := (m.lowC 3 0 [2, 1, 7, 19, 35] (by decide))
  have Z188 := (m.lowC 3 1 [2, 1, 7, 11, 19] (by decide))
  have Z189 := (m.lowC 3 1 [2, 1, 7, 11, 35] (by decide))
  have Z247 := (m.pinC 5 0 (by decide))
  have Z248 := (m.pinC 5 1 (by decide))
  have Z261 := (m.upC 5 0 [13, 21] (by decide))
  have Z262 := (m.upC 5 0 [13, 37] (by decide))
  have Z264 := (m.lowC 5 0 [4, 7, 1, 13, 21, 37] (by decide))
  have Z277 := (m.upC 5 1 [13, 21] (by decide))
  have Z278 := (m.upC 5 1 [13, 37] (by decide))
  have Z279 := (m.upC 5 1 [21, 37] (by decide))
  have Z280 := (m.lowC 5 1 [4, 7, 1, 13, 21, 37] (by decide))
  have Z281 := (m.pinC 6 0 (by decide))
  have Z282 := (m.pinC 6 1 (by decide))
  have Z297 := (m.upC 6 0 [22, 38] (by decide))
  have Z298 := (m.lowC 6 0 [7, 4, 2, 14, 22, 38] (by decide))
  have Z311 := (m.upC 6 1 [14, 22] (by decide))
  have Z312 := (m.upC 6 1 [14, 38] (by decide))
  have Z313 := (m.upC 6 1 [22, 38] (by decide))
  have Z314 := (m.lowC 6 1 [7, 4, 2, 14, 22, 38] (by decide))
  have Z399 := (m.upC 8 1 [9, 12, 0] (by decide))
  have Z417 := (m.lowC 8 1 [9, 10, 12, 24, 40] (by decide))
  have Z421 := (m.sepC 9 (by decide))
  have Z433 := (m.upC 9 0 [11, 13, 25] (by decide))
  have Z434 := (m.upC 9 0 [11, 13, 41] (by decide))
  have Z437 := (m.upC 9 0 [11, 25, 41] (by decide))
  have Z440 := (m.upC 9 0 [13, 25, 41] (by decide))
  have Z446 := (m.lowC 9 0 [8, 13, 1, 25, 41] (by decide))
  have Z454 := (m.upC 9 1 [8, 13, 41] (by decide))
  have Z457 := (m.upC 9 1 [8, 25, 41] (by decide))
  have Z466 := (m.upC 9 1 [13, 25, 41] (by decide))
  have Z468 := (m.lowC 9 1 [8, 11, 13, 1, 25] (by decide))
  have Z469 := (m.lowC 9 1 [8, 11, 13, 1, 41] (by decide))
  have Z473 := (m.lowC 9 1 [11, 13, 1, 25, 41] (by decide))
  have Z474 := (m.sepC 10 (by decide))
  have Z478 := (m.upC 10 0 [11, 8, 42] (by decide))
  have Z481 := (m.upC 10 0 [11, 14, 42] (by decide))
  have Z484 := (m.upC 10 0 [11, 26, 42] (by decide))
  have Z527 := (m.sepC 11 (by decide))
  have Z528 := (m.upC 11 0 [10, 9, 15] (by decide))
  have Z529 := (m.upC 11 0 [10, 9, 3] (by decide))
  have Z530 := (m.upC 11 0 [10, 9, 27] (by decide))
  have Z532 := (m.upC 11 0 [10, 15, 3] (by decide))
  have Z533 := (m.upC 11 0 [10, 15, 27] (by decide))
  have Z535 := (m.upC 11 0 [10, 3, 27] (by decide))
  have Z538 := (m.upC 11 0 [9, 15, 3] (by decide))
  have Z553 := (m.lowC 11 0 [9, 15, 3, 27, 43] (by decide))
  have Z580 := (m.sepC 12 (by decide))
  have Z590 := (m.upC 12 0 [13, 28, 44] (by decide))
  have Z601 := (m.lowC 12 0 [13, 14, 8, 4, 28] (by decide))
  have Z602 := (m.lowC 12 0 [13, 14, 8, 4, 44] (by decide))
  have Z609 := (m.upC 12 1 [13, 14, 28] (by decide))
  have Z610 := (m.upC 12 1 [13, 14, 44] (by decide))
  have Z612 := (m.upC 12 1 [13, 8, 28] (by decide))
  have Z613 := (m.upC 12 1 [13, 8, 44] (by decide))
  have Z616 := (m.upC 12 1 [13, 28, 44] (by decide))
  have Z618 := (m.upC 12 1 [14, 8, 28] (by decide))
  have Z619 := (m.upC 12 1 [14, 8, 44] (by decide))
  have Z622 := (m.upC 12 1 [14, 28, 44] (by decide))
  have Z625 := (m.upC 12 1 [8, 28, 44] (by decide))
  have Z627 := (m.lowC 12 1 [13, 14, 8, 4, 28] (by decide))
  have Z628 := (m.lowC 12 1 [13, 14, 8, 4, 44] (by decide))
  have Z631 := (m.lowC 12 1 [13, 8, 4, 28, 44] (by decide))
  have Z633 := (m.sepC 13 (by decide))
  have Z635 := (m.upC 13 0 [12, 15, 5] (by decide))
  have Z638 := (m.upC 13 0 [12, 9, 5] (by decide))
  have Z641 := (m.upC 13 0 [12, 5, 29] (by decide))
  have Z642 := (m.upC 13 0 [12, 5, 45] (by decide))
  have Z647 := (m.upC 13 0 [15, 5, 29] (by decide))
  have Z648 := (m.upC 13 0 [15, 5, 45] (by decide))
  have Z650 := (m.upC 13 0 [9, 5, 29] (by decide))
  have Z651 := (m.upC 13 0 [9, 5, 45] (by decide))
  have Z653 := (m.upC 13 0 [5, 29, 45] (by decide))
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
  have Z714 := (m.upC 14 1 [15, 12, 6] (by decide))
  have Z720 := (m.upC 14 1 [15, 6, 30] (by decide))
  have Z721 := (m.upC 14 1 [15, 6, 46] (by decide))
  have Z726 := (m.upC 14 1 [12, 6, 30] (by decide))
  have Z727 := (m.upC 14 1 [12, 6, 46] (by decide))
  have Z732 := (m.upC 14 1 [6, 30, 46] (by decide))
  have Z735 := (m.lowC 14 1 [15, 12, 10, 30, 46] (by decide))
  have Z739 := (m.sepC 15 (by decide))
  have Z752 := (m.upC 15 0 [13, 11, 47] (by decide))
  have Z763 := (m.lowC 15 0 [14, 13, 7, 31, 47] (by decide))
  have Z786 := (m.lowC 15 1 [14, 13, 11, 7, 31] (by decide))
  have Z790 := (m.lowC 15 1 [14, 11, 7, 31, 47] (by decide))
  have Z791 := (m.lowC 15 1 [13, 11, 7, 31, 47] (by decide))
  have Z792 := (m.sepC 16 (by decide))
  have Z795 := (m.upC 16 0 [17, 18, 0] (by decide))
  have Z798 := (m.upC 16 0 [17, 20, 0] (by decide))
  have Z804 := (m.upC 16 0 [18, 20, 0] (by decide))
  have Z806 := (m.upC 16 0 [18, 24, 0] (by decide))
  have Z809 := (m.upC 16 0 [20, 24, 0] (by decide))
  have Z821 := (m.upC 16 1 [17, 18, 0] (by decide))
  have Z824 := (m.upC 16 1 [17, 20, 0] (by decide))
  have Z828 := (m.upC 16 1 [17, 0, 48] (by decide))
  have Z830 := (m.upC 16 1 [18, 20, 0] (by decide))
  have Z834 := (m.upC 16 1 [18, 0, 48] (by decide))
  have Z837 := (m.upC 16 1 [20, 0, 48] (by decide))
  have Z845 := (m.sepC 17 (by decide))
  have Z847 := (m.upC 17 0 [16, 19, 25] (by decide))
  have Z849 := (m.upC 17 0 [16, 19, 49] (by decide))
  have Z854 := (m.upC 17 0 [16, 25, 49] (by decide))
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
  have Z880 := (m.upC 17 1 [16, 25, 49] (by decide))
  have Z882 := (m.upC 17 1 [19, 21, 25] (by decide))
  have Z884 := (m.upC 17 1 [19, 21, 49] (by decide))
  have Z886 := (m.upC 17 1 [19, 25, 49] (by decide))
  have Z889 := (m.upC 17 1 [21, 25, 49] (by decide))
  have Z892 := (m.lowC 17 1 [16, 19, 21, 25, 1] (by decide))
  have Z894 := (m.lowC 17 1 [16, 19, 21, 1, 49] (by decide))
  have Z895 := (m.lowC 17 1 [16, 19, 25, 1, 49] (by decide))
  have Z896 := (m.lowC 17 1 [16, 21, 25, 1, 49] (by decide))
  have Z898 := (m.sepC 18 (by decide))
  have Z902 := (m.upC 18 0 [19, 16, 50] (by decide))
  have Z905 := (m.upC 18 0 [19, 22, 50] (by decide))
  have Z911 := (m.upC 18 0 [16, 22, 50] (by decide))
  have Z919 := (m.lowC 18 0 [19, 16, 22, 26, 2] (by decide))
  have Z924 := (m.lowC 18 0 [16, 22, 26, 2, 50] (by decide))
  have Z925 := (m.upC 18 1 [19, 16, 22] (by decide))
  have Z926 := (m.upC 18 1 [19, 16, 26] (by decide))
  have Z929 := (m.upC 18 1 [19, 22, 26] (by decide))
  have Z933 := (m.upC 18 1 [19, 26, 50] (by decide))
  have Z935 := (m.upC 18 1 [16, 22, 26] (by decide))
  have Z939 := (m.upC 18 1 [16, 26, 50] (by decide))
  have Z942 := (m.upC 18 1 [22, 26, 50] (by decide))
  have Z947 := (m.lowC 18 1 [19, 16, 22, 2, 50] (by decide))
  have Z951 := (m.sepC 19 (by decide))
  have Z952 := (m.upC 19 0 [18, 17, 23] (by decide))
  have Z953 := (m.upC 19 0 [18, 17, 27] (by decide))
  have Z954 := (m.upC 19 0 [18, 17, 3] (by decide))
  have Z956 := (m.upC 19 0 [18, 23, 27] (by decide))
  have Z972 := (m.lowC 19 0 [18, 17, 23, 27, 3] (by decide))
  have Z973 := (m.lowC 19 0 [18, 17, 23, 27, 51] (by decide))
  have Z975 := (m.lowC 19 0 [18, 17, 27, 3, 51] (by decide))
  have Z976 := (m.lowC 19 0 [18, 23, 27, 3, 51] (by decide))
  have Z977 := (m.lowC 19 0 [17, 23, 27, 3, 51] (by decide))
  have Z978 := (m.upC 19 1 [18, 17, 23] (by decide))
  have Z979 := (m.upC 19 1 [18, 17, 27] (by decide))
  have Z980 := (m.upC 19 1 [18, 17, 3] (by decide))
  have Z981 := (m.upC 19 1 [18, 17, 51] (by decide))
  have Z982 := (m.upC 19 1 [18, 23, 27] (by decide))
  have Z984 := (m.upC 19 1 [18, 23, 51] (by decide))
  have Z986 := (m.upC 19 1 [18, 27, 51] (by decide))
  have Z988 := (m.upC 19 1 [17, 23, 27] (by decide))
  have Z990 := (m.upC 19 1 [17, 23, 51] (by decide))
  have Z992 := (m.upC 19 1 [17, 27, 51] (by decide))
  have Z994 := (m.upC 19 1 [23, 27, 3] (by decide))
  have Z995 := (m.upC 19 1 [23, 27, 51] (by decide))
  have Z998 := (m.lowC 19 1 [18, 17, 23, 27, 3] (by decide))
  have Z999 := (m.lowC 19 1 [18, 17, 23, 27, 51] (by decide))
  have Z1001 := (m.lowC 19 1 [18, 17, 27, 3, 51] (by decide))
  have Z1002 := (m.lowC 19 1 [18, 23, 27, 3, 51] (by decide))
  have Z1003 := (m.lowC 19 1 [17, 23, 27, 3, 51] (by decide))
  have Z1004 := (m.sepC 20 (by decide))
  have Z1013 := (m.upC 20 0 [21, 28, 52] (by decide))
  have Z1019 := (m.upC 20 0 [22, 28, 52] (by decide))
  have Z1022 := (m.upC 20 0 [16, 28, 52] (by decide))
  have Z1025 := (m.lowC 20 0 [21, 22, 16, 28, 4] (by decide))
  have Z1027 := (m.lowC 20 0 [21, 22, 16, 4, 52] (by decide))
  have Z1032 := (m.upC 20 1 [21, 22, 28] (by decide))
  have Z1034 := (m.upC 20 1 [21, 22, 52] (by decide))
  have Z1035 := (m.upC 20 1 [21, 16, 28] (by decide))
  have Z1037 := (m.upC 20 1 [21, 16, 52] (by decide))
  have Z1039 := (m.upC 20 1 [21, 28, 52] (by decide))
  have Z1041 := (m.upC 20 1 [22, 16, 28] (by decide))
  have Z1045 := (m.upC 20 1 [22, 28, 52] (by decide))
  have Z1048 := (m.upC 20 1 [16, 28, 52] (by decide))
  have Z1051 := (m.lowC 20 1 [21, 22, 16, 28, 4] (by decide))
  have Z1053 := (m.lowC 20 1 [21, 22, 16, 4, 52] (by decide))
  have Z1055 := (m.lowC 20 1 [21, 16, 28, 4, 52] (by decide))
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
  have Z1170 := (m.upC 23 0 [22, 19, 55] (by decide))
  have Z1184 := (m.lowC 23 0 [22, 21, 19, 31, 7] (by decide))
  have Z1187 := (m.lowC 23 0 [22, 21, 31, 7, 55] (by decide))
  have Z1189 := (m.lowC 23 0 [21, 19, 31, 7, 55] (by decide))
  have Z1190 := (m.upC 23 1 [22, 21, 19] (by decide))
  have Z1193 := (m.upC 23 1 [22, 21, 55] (by decide))
  have Z1196 := (m.upC 23 1 [22, 19, 55] (by decide))
  have Z1202 := (m.upC 23 1 [21, 19, 55] (by decide))
  have Z1210 := (m.lowC 23 1 [22, 21, 19, 31, 7] (by decide))
  have Z1213 := (m.lowC 23 1 [22, 21, 31, 7, 55] (by decide))
  have Z1214 := (m.lowC 23 1 [22, 19, 31, 7, 55] (by decide))
  have Z1215 := (m.lowC 23 1 [21, 19, 31, 7, 55] (by decide))
  have Z1223 := (m.upC 24 0 [25, 28, 56] (by decide))
  have Z1225 := (m.upC 24 0 [25, 16, 56] (by decide))
  have Z1234 := (m.upC 24 0 [28, 16, 56] (by decide))
  have Z1237 := (m.lowC 24 0 [25, 26, 28, 16, 8] (by decide))
  have Z1269 := (m.sepC 25 (by decide))
  have Z1271 := (m.upC 25 0 [24, 27, 17] (by decide))
  have Z1274 := (m.upC 25 0 [24, 29, 17] (by decide))
  have Z1277 := (m.upC 25 0 [24, 17, 9] (by decide))
  have Z1286 := (m.upC 25 0 [29, 17, 9] (by decide))
  have Z1291 := (m.lowC 25 0 [24, 27, 29, 17, 57] (by decide))
  have Z1292 := (m.lowC 25 0 [24, 27, 29, 9, 57] (by decide))
  have Z1293 := (m.lowC 25 0 [24, 27, 17, 9, 57] (by decide))
  have Z1294 := (m.lowC 25 0 [24, 29, 17, 9, 57] (by decide))
  have Z1295 := (m.lowC 25 0 [27, 29, 17, 9, 57] (by decide))
  have Z1307 := (m.upC 25 1 [27, 29, 9] (by decide))
  have Z1312 := (m.upC 25 1 [29, 17, 9] (by decide))
  have Z1317 := (m.lowC 25 1 [24, 27, 29, 17, 57] (by decide))
  have Z1318 := (m.lowC 25 1 [24, 27, 29, 9, 57] (by decide))
  have Z1319 := (m.lowC 25 1 [24, 27, 17, 9, 57] (by decide))
  have Z1320 := (m.lowC 25 1 [24, 29, 17, 9, 57] (by decide))
  have Z1321 := (m.lowC 25 1 [27, 29, 17, 9, 57] (by decide))
  have Z1353 := (m.upC 26 1 [27, 30, 18] (by decide))
  have Z1370 := (m.lowC 26 1 [27, 24, 30, 18, 58] (by decide))
  have Z1371 := (m.lowC 26 1 [27, 24, 30, 10, 58] (by decide))
  have Z1372 := (m.lowC 26 1 [27, 24, 18, 10, 58] (by decide))
  have Z1373 := (m.lowC 26 1 [27, 30, 18, 10, 58] (by decide))
  have Z1374 := (m.lowC 26 1 [24, 30, 18, 10, 58] (by decide))
  have Z1375 := (m.sepC 27 (by decide))
  have Z1389 := (m.upC 27 0 [25, 19, 11] (by decide))
  have Z1390 := (m.upC 27 0 [25, 19, 59] (by decide))
  have Z1391 := (m.upC 27 0 [25, 11, 59] (by decide))
  have Z1395 := (m.upC 27 0 [19, 11, 59] (by decide))
  have Z1403 := (m.upC 27 1 [26, 25, 19] (by decide))
  have Z1405 := (m.upC 27 1 [26, 25, 59] (by decide))
  have Z1410 := (m.upC 27 1 [26, 19, 59] (by decide))
  have Z1416 := (m.upC 27 1 [25, 19, 59] (by decide))
  have Z1427 := (m.lowC 27 1 [25, 31, 19, 11, 59] (by decide))
  have Z1428 := (m.sepC 28 (by decide))
  have Z1429 := (m.upC 28 0 [29, 30, 24] (by decide))
  have Z1430 := (m.upC 28 0 [29, 30, 20] (by decide))
  have Z1431 := (m.upC 28 0 [29, 30, 12] (by decide))
  have Z1433 := (m.upC 28 0 [29, 24, 20] (by decide))
  have Z1434 := (m.upC 28 0 [29, 24, 12] (by decide))
  have Z1439 := (m.upC 28 0 [30, 24, 20] (by decide))
  have Z1440 := (m.upC 28 0 [30, 24, 12] (by decide))
  have Z1445 := (m.upC 28 0 [24, 20, 12] (by decide))
  have Z1450 := (m.lowC 28 0 [29, 30, 24, 20, 60] (by decide))
  have Z1451 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
  have Z1452 := (m.lowC 28 0 [29, 30, 20, 12, 60] (by decide))
  have Z1453 := (m.lowC 28 0 [29, 24, 20, 12, 60] (by decide))
  have Z1454 := (m.lowC 28 0 [30, 24, 20, 12, 60] (by decide))
  have Z1456 := (m.upC 28 1 [29, 30, 20] (by decide))
  have Z1457 := (m.upC 28 1 [29, 30, 12] (by decide))
  have Z1462 := (m.upC 28 1 [29, 20, 12] (by decide))
  have Z1468 := (m.upC 28 1 [30, 20, 12] (by decide))
  have Z1476 := (m.lowC 28 1 [29, 30, 24, 20, 60] (by decide))
  have Z1477 := (m.lowC 28 1 [29, 30, 24, 12, 60] (by decide))
  have Z1478 := (m.lowC 28 1 [29, 30, 20, 12, 60] (by decide))
  have Z1479 := (m.lowC 28 1 [29, 24, 20, 12, 60] (by decide))
  have Z1480 := (m.lowC 28 1 [30, 24, 20, 12, 60] (by decide))
  have Z1481 := (m.sepC 29 (by decide))
  have Z1486 := (m.upC 29 0 [28, 25, 21] (by decide))
  have Z1487 := (m.upC 29 0 [28, 25, 13] (by decide))
  have Z1488 := (m.upC 29 0 [28, 25, 61] (by decide))
  have Z1490 := (m.upC 29 0 [28, 21, 61] (by decide))
  have Z1491 := (m.upC 29 0 [28, 13, 61] (by decide))
  have Z1499 := (m.upC 29 0 [25, 21, 61] (by decide))
  have Z1500 := (m.upC 29 0 [25, 13, 61] (by decide))
  have Z1502 := (m.lowC 29 0 [28, 31, 25, 21, 13] (by decide))
  have Z1512 := (m.upC 29 1 [28, 25, 21] (by decide))
  have Z1513 := (m.upC 29 1 [28, 25, 13] (by decide))
  have Z1514 := (m.upC 29 1 [28, 25, 61] (by decide))
  have Z1516 := (m.upC 29 1 [28, 21, 61] (by decide))
  have Z1517 := (m.upC 29 1 [28, 13, 61] (by decide))
  have Z1525 := (m.upC 29 1 [25, 21, 61] (by decide))
  have Z1526 := (m.upC 29 1 [25, 13, 61] (by decide))
  have Z1528 := (m.lowC 29 1 [28, 31, 25, 21, 13] (by decide))
  have Z1529 := (m.lowC 29 1 [28, 31, 25, 21, 61] (by decide))
  have Z1530 := (m.lowC 29 1 [28, 31, 25, 13, 61] (by decide))
  have Z1531 := (m.lowC 29 1 [28, 31, 21, 13, 61] (by decide))
  have Z1533 := (m.lowC 29 1 [31, 25, 21, 13, 61] (by decide))
  have Z1534 := (m.sepC 30 (by decide))
  have Z1549 := (m.upC 30 0 [28, 22, 62] (by decide))
  have Z1555 := (m.lowC 30 0 [31, 28, 26, 22, 14] (by decide))
  have Z1571 := (m.upC 30 1 [28, 26, 22] (by decide))
  have Z1572 := (m.upC 30 1 [28, 26, 14] (by decide))
  have Z1573 := (m.upC 30 1 [28, 26, 62] (by decide))
  have Z1575 := (m.upC 30 1 [28, 22, 62] (by decide))
  have Z1576 := (m.upC 30 1 [28, 14, 62] (by decide))
  have Z1578 := (m.upC 30 1 [26, 22, 62] (by decide))
  have Z1579 := (m.upC 30 1 [26, 14, 62] (by decide))
  have Z1584 := (m.lowC 30 1 [31, 28, 22, 14, 62] (by decide))
  have Z1640 := (m.sepC 32 (by decide))
  have Z1644 := (m.upC 32 0 [33, 34, 0] (by decide))
  have Z1647 := (m.upC 32 0 [33, 36, 0] (by decide))
  have Z1649 := (m.upC 32 0 [33, 40, 0] (by decide))
  have Z1653 := (m.upC 32 0 [34, 36, 0] (by decide))
  have Z1655 := (m.upC 32 0 [34, 40, 0] (by decide))
  have Z1661 := (m.lowC 32 0 [33, 34, 36, 40, 48] (by decide))
  have Z1670 := (m.upC 32 1 [33, 34, 0] (by decide))
  have Z1673 := (m.upC 32 1 [33, 36, 0] (by decide))
  have Z1676 := (m.upC 32 1 [33, 48, 0] (by decide))
  have Z1679 := (m.upC 32 1 [34, 36, 0] (by decide))
  have Z1682 := (m.upC 32 1 [34, 48, 0] (by decide))
  have Z1685 := (m.upC 32 1 [36, 48, 0] (by decide))
  have Z1693 := (m.sepC 33 (by decide))
  have Z1694 := (m.upC 33 0 [32, 35, 37] (by decide))
  have Z1695 := (m.upC 33 0 [32, 35, 41] (by decide))
  have Z1696 := (m.upC 33 0 [32, 35, 49] (by decide))
  have Z1698 := (m.upC 33 0 [32, 37, 41] (by decide))
  have Z1701 := (m.upC 33 0 [32, 41, 49] (by decide))
  have Z1704 := (m.upC 33 0 [35, 37, 41] (by decide))
  have Z1705 := (m.upC 33 0 [35, 37, 49] (by decide))
  have Z1707 := (m.upC 33 0 [35, 41, 49] (by decide))
  have Z1710 := (m.upC 33 0 [37, 41, 49] (by decide))
  have Z1715 := (m.lowC 33 0 [32, 35, 37, 41, 1] (by decide))
  have Z1716 := (m.lowC 33 0 [32, 35, 37, 49, 1] (by decide))
  have Z1717 := (m.lowC 33 0 [32, 35, 41, 49, 1] (by decide))
  have Z1720 := (m.upC 33 1 [32, 35, 37] (by decide))
  have Z1721 := (m.upC 33 1 [32, 35, 41] (by decide))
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
  have Z1747 := (m.upC 34 0 [35, 32, 38] (by decide))
  have Z1748 := (m.upC 34 0 [35, 32, 42] (by decide))
  have Z1749 := (m.upC 34 0 [35, 32, 50] (by decide))
  have Z1751 := (m.upC 34 0 [35, 38, 42] (by decide))
  have Z1752 := (m.upC 34 0 [35, 38, 50] (by decide))
  have Z1754 := (m.upC 34 0 [35, 42, 50] (by decide))
  have Z1760 := (m.upC 34 0 [32, 42, 50] (by decide))
  have Z1763 := (m.upC 34 0 [38, 42, 50] (by decide))
  have Z1769 := (m.lowC 34 0 [35, 32, 38, 50, 2] (by decide))
  have Z1773 := (m.upC 34 1 [35, 32, 38] (by decide))
  have Z1775 := (m.upC 34 1 [35, 32, 50] (by decide))
  have Z1778 := (m.upC 34 1 [35, 38, 50] (by decide))
  have Z1794 := (m.lowC 34 1 [35, 32, 38, 42, 2] (by decide))
  have Z1796 := (m.lowC 34 1 [35, 32, 42, 50, 2] (by decide))
  have Z1798 := (m.lowC 34 1 [32, 38, 42, 50, 2] (by decide))
  have Z1799 := (m.sepC 35 (by decide))
  have Z1800 := (m.upC 35 0 [34, 33, 39] (by decide))
  have Z1820 := (m.lowC 35 0 [34, 33, 39, 43, 51] (by decide))
  have Z1821 := (m.lowC 35 0 [34, 33, 39, 43, 3] (by decide))
  have Z1823 := (m.lowC 35 0 [34, 33, 43, 51, 3] (by decide))
  have Z1824 := (m.lowC 35 0 [34, 39, 43, 51, 3] (by decide))
  have Z1825 := (m.lowC 35 0 [33, 39, 43, 51, 3] (by decide))
  have Z1826 := (m.upC 35 1 [34, 33, 39] (by decide))
  have Z1827 := (m.upC 35 1 [34, 33, 43] (by decide))
  have Z1828 := (m.upC 35 1 [34, 33, 51] (by decide))
  have Z1830 := (m.upC 35 1 [34, 39, 43] (by decide))
  have Z1833 := (m.upC 35 1 [34, 43, 51] (by decide))
  have Z1834 := (m.upC 35 1 [34, 43, 3] (by decide))
  have Z1836 := (m.upC 35 1 [33, 39, 43] (by decide))
  have Z1837 := (m.upC 35 1 [33, 39, 51] (by decide))
  have Z1838 := (m.upC 35 1 [33, 39, 3] (by decide))
  have Z1839 := (m.upC 35 1 [33, 43, 51] (by decide))
  have Z1840 := (m.upC 35 1 [33, 43, 3] (by decide))
  have Z1841 := (m.upC 35 1 [33, 51, 3] (by decide))
  have Z1842 := (m.upC 35 1 [39, 43, 51] (by decide))
  have Z1846 := (m.lowC 35 1 [34, 33, 39, 43, 51] (by decide))
  have Z1847 := (m.lowC 35 1 [34, 33, 39, 43, 3] (by decide))
  have Z1848 := (m.lowC 35 1 [34, 33, 39, 51, 3] (by decide))
  have Z1849 := (m.lowC 35 1 [34, 33, 43, 51, 3] (by decide))
  have Z1850 := (m.lowC 35 1 [34, 39, 43, 51, 3] (by decide))
  have Z1851 := (m.lowC 35 1 [33, 39, 43, 51, 3] (by decide))
  have Z1852 := (m.sepC 36 (by decide))
  have Z1857 := (m.upC 36 0 [37, 32, 44] (by decide))
  have Z1858 := (m.upC 36 0 [37, 32, 52] (by decide))
  have Z1860 := (m.upC 36 0 [37, 44, 52] (by decide))
  have Z1863 := (m.upC 36 0 [38, 32, 44] (by decide))
  have Z1866 := (m.upC 36 0 [38, 44, 52] (by decide))
  have Z1869 := (m.upC 36 0 [32, 44, 52] (by decide))
  have Z1874 := (m.lowC 36 0 [37, 38, 32, 44, 4] (by decide))
  have Z1875 := (m.lowC 36 0 [37, 38, 32, 52, 4] (by decide))
  have Z1876 := (m.lowC 36 0 [37, 38, 44, 52, 4] (by decide))
  have Z1880 := (m.upC 36 1 [37, 38, 44] (by decide))
  have Z1881 := (m.upC 36 1 [37, 38, 52] (by decide))
  have Z1883 := (m.upC 36 1 [37, 32, 44] (by decide))
  have Z1884 := (m.upC 36 1 [37, 32, 52] (by decide))
  have Z1886 := (m.upC 36 1 [37, 44, 52] (by decide))
  have Z1889 := (m.upC 36 1 [38, 32, 44] (by decide))
  have Z1892 := (m.upC 36 1 [38, 44, 52] (by decide))
  have Z1895 := (m.upC 36 1 [32, 44, 52] (by decide))
  have Z1900 := (m.lowC 36 1 [37, 38, 32, 44, 4] (by decide))
  have Z1901 := (m.lowC 36 1 [37, 38, 32, 52, 4] (by decide))
  have Z1904 := (m.lowC 36 1 [38, 32, 44, 52, 4] (by decide))
  have Z1905 := (m.sepC 37 (by decide))
  have Z1909 := (m.upC 37 0 [36, 39, 5] (by decide))
  have Z1912 := (m.upC 37 0 [36, 33, 5] (by decide))
  have Z1914 := (m.upC 37 0 [36, 45, 5] (by decide))
  have Z1915 := (m.upC 37 0 [36, 53, 5] (by decide))
  have Z1918 := (m.upC 37 0 [39, 33, 5] (by decide))
  have Z1920 := (m.upC 37 0 [39, 45, 5] (by decide))
  have Z1921 := (m.upC 37 0 [39, 53, 5] (by decide))
  have Z1923 := (m.upC 37 0 [33, 45, 5] (by decide))
  have Z1924 := (m.upC 37 0 [33, 53, 5] (by decide))
  have Z1925 := (m.upC 37 0 [45, 53, 5] (by decide))
  have Z1926 := (m.lowC 37 0 [36, 39, 33, 45, 53] (by decide))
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
  have Z1952 := (m.lowC 37 1 [36, 39, 33, 45, 53] (by decide))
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
  have Z1979 := (m.lowC 38 0 [39, 36, 34, 46, 54] (by decide))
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
  have Z2035 := (m.lowC 39 0 [38, 37, 47, 55, 7] (by decide))
  have Z2038 := (m.upC 39 1 [38, 37, 35] (by decide))
  have Z2040 := (m.upC 39 1 [38, 37, 55] (by decide))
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
  have Z2076 := (m.upC 40 0 [42, 44, 56] (by decide))
  have Z2078 := (m.upC 40 0 [42, 32, 56] (by decide))
  have Z2081 := (m.upC 40 0 [44, 32, 56] (by decide))
  have Z2117 := (m.sepC 41 (by decide))
  have Z2122 := (m.upC 41 0 [40, 45, 33] (by decide))
  have Z2124 := (m.upC 41 0 [40, 45, 9] (by decide))
  have Z2126 := (m.upC 41 0 [40, 33, 9] (by decide))
  have Z2138 := (m.lowC 41 0 [40, 43, 45, 33, 57] (by decide))
  have Z2140 := (m.lowC 41 0 [40, 43, 45, 57, 9] (by decide))
  have Z2141 := (m.lowC 41 0 [40, 43, 33, 57, 9] (by decide))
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
  have Z2181 := (m.upC 42 0 [40, 46, 34] (by decide))
  have Z2183 := (m.upC 42 0 [40, 46, 10] (by decide))
  have Z2185 := (m.upC 42 0 [40, 34, 10] (by decide))
  have Z2188 := (m.upC 42 0 [46, 34, 10] (by decide))
  have Z2191 := (m.lowC 42 0 [43, 40, 46, 34, 58] (by decide))
  have Z2260 := (m.upC 43 1 [41, 47, 35] (by decide))
  have Z2261 := (m.upC 43 1 [41, 47, 59] (by decide))
  have Z2263 := (m.upC 43 1 [41, 35, 59] (by decide))
  have Z2266 := (m.upC 43 1 [47, 35, 59] (by decide))
  have Z2271 := (m.lowC 43 1 [42, 41, 47, 35, 11] (by decide))
  have Z2272 := (m.lowC 43 1 [42, 41, 47, 59, 11] (by decide))
  have Z2273 := (m.lowC 43 1 [42, 41, 35, 59, 11] (by decide))
  have Z2274 := (m.lowC 43 1 [42, 47, 35, 59, 11] (by decide))
  have Z2276 := (m.sepC 44 (by decide))
  have Z2278 := (m.upC 44 0 [45, 46, 36] (by decide))
  have Z2280 := (m.upC 44 0 [45, 46, 12] (by decide))
  have Z2281 := (m.upC 44 0 [45, 40, 36] (by decide))
  have Z2283 := (m.upC 44 0 [45, 40, 12] (by decide))
  have Z2287 := (m.upC 44 0 [46, 40, 36] (by decide))
  have Z2297 := (m.lowC 44 0 [45, 46, 40, 36, 60] (by decide))
  have Z2299 := (m.lowC 44 0 [45, 46, 40, 60, 12] (by decide))
  have Z2301 := (m.lowC 44 0 [45, 40, 36, 60, 12] (by decide))
  have Z2302 := (m.lowC 44 0 [46, 40, 36, 60, 12] (by decide))
  have Z2304 := (m.upC 44 1 [45, 46, 36] (by decide))
  have Z2306 := (m.upC 44 1 [45, 46, 12] (by decide))
  have Z2311 := (m.upC 44 1 [45, 36, 12] (by decide))
  have Z2317 := (m.upC 44 1 [46, 36, 12] (by decide))
  have Z2323 := (m.lowC 44 1 [45, 46, 40, 36, 60] (by decide))
  have Z2325 := (m.lowC 44 1 [45, 46, 40, 60, 12] (by decide))
  have Z2326 := (m.lowC 44 1 [45, 46, 36, 60, 12] (by decide))
  have Z2327 := (m.lowC 44 1 [45, 40, 36, 60, 12] (by decide))
  have Z2328 := (m.lowC 44 1 [46, 40, 36, 60, 12] (by decide))
  have Z2329 := (m.sepC 45 (by decide))
  have Z2330 := (m.upC 45 0 [44, 47, 41] (by decide))
  have Z2331 := (m.upC 45 0 [44, 47, 37] (by decide))
  have Z2332 := (m.upC 45 0 [44, 47, 61] (by decide))
  have Z2333 := (m.upC 45 0 [44, 47, 13] (by decide))
  have Z2334 := (m.upC 45 0 [44, 41, 37] (by decide))
  have Z2335 := (m.upC 45 0 [44, 41, 61] (by decide))
  have Z2336 := (m.upC 45 0 [44, 41, 13] (by decide))
  have Z2337 := (m.upC 45 0 [44, 37, 61] (by decide))
  have Z2339 := (m.upC 45 0 [44, 61, 13] (by decide))
  have Z2340 := (m.upC 45 0 [47, 41, 37] (by decide))
  have Z2341 := (m.upC 45 0 [47, 41, 61] (by decide))
  have Z2342 := (m.upC 45 0 [47, 41, 13] (by decide))
  have Z2343 := (m.upC 45 0 [47, 37, 61] (by decide))
  have Z2345 := (m.upC 45 0 [47, 61, 13] (by decide))
  have Z2346 := (m.upC 45 0 [41, 37, 61] (by decide))
  have Z2348 := (m.upC 45 0 [41, 61, 13] (by decide))
  have Z2351 := (m.lowC 45 0 [44, 47, 41, 37, 13] (by decide))
  have Z2352 := (m.lowC 45 0 [44, 47, 41, 61, 13] (by decide))
  have Z2353 := (m.lowC 45 0 [44, 47, 37, 61, 13] (by decide))
  have Z2354 := (m.lowC 45 0 [44, 41, 37, 61, 13] (by decide))
  have Z2356 := (m.upC 45 1 [44, 47, 41] (by decide))
  have Z2357 := (m.upC 45 1 [44, 47, 37] (by decide))
  have Z2358 := (m.upC 45 1 [44, 47, 61] (by decide))
  have Z2359 := (m.upC 45 1 [44, 47, 13] (by decide))
  have Z2360 := (m.upC 45 1 [44, 41, 37] (by decide))
  have Z2361 := (m.upC 45 1 [44, 41, 61] (by decide))
  have Z2362 := (m.upC 45 1 [44, 41, 13] (by decide))
  have Z2363 := (m.upC 45 1 [44, 37, 61] (by decide))
  have Z2365 := (m.upC 45 1 [44, 61, 13] (by decide))
  have Z2366 := (m.upC 45 1 [47, 41, 37] (by decide))
  have Z2367 := (m.upC 45 1 [47, 41, 61] (by decide))
  have Z2368 := (m.upC 45 1 [47, 41, 13] (by decide))
  have Z2369 := (m.upC 45 1 [47, 37, 61] (by decide))
  have Z2371 := (m.upC 45 1 [47, 61, 13] (by decide))
  have Z2372 := (m.upC 45 1 [41, 37, 61] (by decide))
  have Z2374 := (m.upC 45 1 [41, 61, 13] (by decide))
  have Z2376 := (m.lowC 45 1 [44, 47, 41, 37, 61] (by decide))
  have Z2377 := (m.lowC 45 1 [44, 47, 41, 37, 13] (by decide))
  have Z2378 := (m.lowC 45 1 [44, 47, 41, 61, 13] (by decide))
  have Z2379 := (m.lowC 45 1 [44, 47, 37, 61, 13] (by decide))
  have Z2381 := (m.lowC 45 1 [47, 41, 37, 61, 13] (by decide))
  have Z2382 := (m.sepC 46 (by decide))
  have Z2383 := (m.upC 46 0 [47, 44, 42] (by decide))
  have Z2384 := (m.upC 46 0 [47, 44, 38] (by decide))
  have Z2385 := (m.upC 46 0 [47, 44, 62] (by decide))
  have Z2388 := (m.upC 46 0 [47, 42, 62] (by decide))
  have Z2390 := (m.upC 46 0 [47, 38, 62] (by decide))
  have Z2393 := (m.upC 46 0 [44, 42, 38] (by decide))
  have Z2394 := (m.upC 46 0 [44, 42, 62] (by decide))
  have Z2396 := (m.upC 46 0 [44, 38, 62] (by decide))
  have Z2399 := (m.upC 46 0 [42, 38, 62] (by decide))
  have Z2406 := (m.lowC 46 0 [47, 44, 38, 62, 14] (by decide))
  have Z2410 := (m.upC 46 1 [47, 44, 38] (by decide))
  have Z2411 := (m.upC 46 1 [47, 44, 62] (by decide))
  have Z2412 := (m.upC 46 1 [47, 44, 14] (by decide))
  have Z2416 := (m.upC 46 1 [47, 38, 62] (by decide))
  have Z2418 := (m.upC 46 1 [47, 62, 14] (by decide))
  have Z2422 := (m.upC 46 1 [44, 38, 62] (by decide))
  have Z2424 := (m.upC 46 1 [44, 62, 14] (by decide))
  have Z2429 := (m.lowC 46 1 [47, 44, 42, 38, 62] (by decide))
  have Z2430 := (m.lowC 46 1 [47, 44, 42, 38, 14] (by decide))
  have Z2431 := (m.lowC 46 1 [47, 44, 42, 62, 14] (by decide))
  have Z2433 := (m.lowC 46 1 [47, 42, 38, 62, 14] (by decide))
  have Z2434 := (m.lowC 46 1 [44, 42, 38, 62, 14] (by decide))
  have Z2435 := (m.sepC 47 (by decide))
  have Z2437 := (m.upC 47 0 [46, 45, 39] (by decide))
  have Z2450 := (m.upC 47 0 [45, 39, 15] (by decide))
  have Z2456 := (m.lowC 47 0 [46, 45, 43, 39, 63] (by decide))
  have Z2458 := (m.lowC 47 0 [46, 45, 43, 63, 15] (by decide))
  have Z2460 := (m.lowC 47 0 [46, 43, 39, 63, 15] (by decide))
  have Z2461 := (m.lowC 47 0 [45, 43, 39, 63, 15] (by decide))
  have Z2462 := (m.upC 47 1 [46, 45, 43] (by decide))
  have Z2463 := (m.upC 47 1 [46, 45, 39] (by decide))
  have Z2464 := (m.upC 47 1 [46, 45, 63] (by decide))
  have Z2466 := (m.upC 47 1 [46, 43, 39] (by decide))
  have Z2467 := (m.upC 47 1 [46, 43, 63] (by decide))
  have Z2468 := (m.upC 47 1 [46, 43, 15] (by decide))
  have Z2469 := (m.upC 47 1 [46, 39, 63] (by decide))
  have Z2472 := (m.upC 47 1 [45, 43, 39] (by decide))
  have Z2473 := (m.upC 47 1 [45, 43, 63] (by decide))
  have Z2478 := (m.upC 47 1 [43, 39, 63] (by decide))
  have Z2482 := (m.lowC 47 1 [46, 45, 43, 39, 63] (by decide))
  have Z2483 := (m.lowC 47 1 [46, 45, 43, 39, 15] (by decide))
  have Z2484 := (m.lowC 47 1 [46, 45, 43, 63, 15] (by decide))
  have Z2485 := (m.lowC 47 1 [46, 45, 39, 63, 15] (by decide))
  have Z2486 := (m.lowC 47 1 [46, 43, 39, 63, 15] (by decide))
  have Z2487 := (m.lowC 47 1 [45, 43, 39, 63, 15] (by decide))
  have Z2488 := (m.sepC 48 (by decide))
  have Z2516 := (m.upC 48 1 [49, 50, 56] (by decide))
  have Z2519 := (m.upC 48 1 [49, 52, 56] (by decide))
  have Z2522 := (m.upC 48 1 [49, 56, 32] (by decide))
  have Z2523 := (m.upC 48 1 [49, 56, 16] (by decide))
  have Z2525 := (m.upC 48 1 [50, 52, 56] (by decide))
  have Z2528 := (m.upC 48 1 [50, 56, 32] (by decide))
  have Z2529 := (m.upC 48 1 [50, 56, 16] (by decide))
  have Z2531 := (m.upC 48 1 [52, 56, 32] (by decide))
  have Z2532 := (m.upC 48 1 [52, 56, 16] (by decide))
  have Z2537 := (m.lowC 48 1 [49, 50, 52, 32, 16] (by decide))
  have Z2541 := (m.sepC 49 (by decide))
  have Z2562 := (m.lowC 49 0 [48, 51, 53, 57, 33] (by decide))
  have Z2563 := (m.lowC 49 0 [48, 51, 53, 57, 17] (by decide))
  have Z2565 := (m.lowC 49 0 [48, 51, 57, 33, 17] (by decide))
  have Z2566 := (m.lowC 49 0 [48, 53, 57, 33, 17] (by decide))
  have Z2567 := (m.lowC 49 0 [51, 53, 57, 33, 17] (by decide))
  have Z2568 := (m.upC 49 1 [48, 51, 53] (by decide))
  have Z2570 := (m.upC 49 1 [48, 51, 33] (by decide))
  have Z2571 := (m.upC 49 1 [48, 51, 17] (by decide))
  have Z2573 := (m.upC 49 1 [48, 53, 33] (by decide))
  have Z2577 := (m.upC 49 1 [48, 33, 17] (by decide))
  have Z2579 := (m.upC 49 1 [51, 53, 33] (by decide))
  have Z2580 := (m.upC 49 1 [51, 53, 17] (by decide))
  have Z2583 := (m.upC 49 1 [51, 33, 17] (by decide))
  have Z2586 := (m.upC 49 1 [53, 33, 17] (by decide))
  have Z2593 := (m.lowC 49 1 [51, 53, 57, 33, 17] (by decide))
  have Z2594 := (m.sepC 50 (by decide))
  have Z2615 := (m.lowC 50 0 [51, 48, 54, 58, 34] (by decide))
  have Z2616 := (m.lowC 50 0 [51, 48, 54, 58, 18] (by decide))
  have Z2618 := (m.lowC 50 0 [51, 48, 58, 34, 18] (by decide))
  have Z2619 := (m.lowC 50 0 [51, 54, 58, 34, 18] (by decide))
  have Z2620 := (m.lowC 50 0 [48, 54, 58, 34, 18] (by decide))
  have Z2621 := (m.upC 50 1 [51, 48, 54] (by decide))
  have Z2624 := (m.upC 50 1 [51, 48, 18] (by decide))
  have Z2627 := (m.upC 50 1 [51, 54, 18] (by decide))
  have Z2632 := (m.upC 50 1 [48, 54, 34] (by decide))
  have Z2633 := (m.upC 50 1 [48, 54, 18] (by decide))
  have Z2636 := (m.upC 50 1 [48, 34, 18] (by decide))
  have Z2645 := (m.lowC 50 1 [51, 54, 58, 34, 18] (by decide))
  have Z2675 := (m.upC 51 1 [50, 49, 59] (by decide))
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
  have Z2695 := (m.lowC 51 1 [50, 49, 55, 59, 19] (by decide))
  have Z2696 := (m.lowC 51 1 [50, 49, 55, 35, 19] (by decide))
  have Z2697 := (m.lowC 51 1 [50, 49, 59, 35, 19] (by decide))
  have Z2698 := (m.lowC 51 1 [50, 55, 59, 35, 19] (by decide))
  have Z2700 := (m.sepC 52 (by decide))
  have Z2703 := (m.upC 52 0 [53, 54, 36] (by decide))
  have Z2704 := (m.upC 52 0 [53, 54, 20] (by decide))
  have Z2710 := (m.upC 52 0 [53, 36, 20] (by decide))
  have Z2721 := (m.lowC 52 0 [53, 54, 48, 60, 36] (by decide))
  have Z2722 := (m.lowC 52 0 [53, 54, 48, 60, 20] (by decide))
  have Z2725 := (m.lowC 52 0 [53, 48, 60, 36, 20] (by decide))
  have Z2726 := (m.lowC 52 0 [54, 48, 60, 36, 20] (by decide))
  have Z2730 := (m.upC 52 1 [53, 54, 20] (by decide))
  have Z2732 := (m.upC 52 1 [53, 48, 36] (by decide))
  have Z2733 := (m.upC 52 1 [53, 48, 20] (by decide))
  have Z2736 := (m.upC 52 1 [53, 36, 20] (by decide))
  have Z2738 := (m.upC 52 1 [54, 48, 36] (by decide))
  have Z2739 := (m.upC 52 1 [54, 48, 20] (by decide))
  have Z2745 := (m.upC 52 1 [48, 36, 20] (by decide))
  have Z2750 := (m.lowC 52 1 [53, 54, 60, 36, 20] (by decide))
  have Z2753 := (m.sepC 53 (by decide))
  have Z2754 := (m.upC 53 0 [52, 55, 49] (by decide))
  have Z2755 := (m.upC 53 0 [52, 55, 61] (by decide))
  have Z2758 := (m.upC 53 0 [52, 49, 61] (by decide))
  have Z2759 := (m.upC 53 0 [52, 49, 37] (by decide))
  have Z2760 := (m.upC 53 0 [52, 49, 21] (by decide))
  have Z2761 := (m.upC 53 0 [52, 61, 37] (by decide))
  have Z2762 := (m.upC 53 0 [52, 61, 21] (by decide))
  have Z2764 := (m.upC 53 0 [55, 49, 61] (by decide))
  have Z2765 := (m.upC 53 0 [55, 49, 37] (by decide))
  have Z2766 := (m.upC 53 0 [55, 49, 21] (by decide))
  have Z2767 := (m.upC 53 0 [55, 61, 37] (by decide))
  have Z2768 := (m.upC 53 0 [55, 61, 21] (by decide))
  have Z2770 := (m.upC 53 0 [49, 61, 37] (by decide))
  have Z2771 := (m.upC 53 0 [49, 61, 21] (by decide))
  have Z2775 := (m.lowC 53 0 [52, 55, 49, 61, 21] (by decide))
  have Z2776 := (m.lowC 53 0 [52, 55, 49, 37, 21] (by decide))
  have Z2777 := (m.lowC 53 0 [52, 55, 61, 37, 21] (by decide))
  have Z2781 := (m.upC 53 1 [52, 55, 61] (by decide))
  have Z2782 := (m.upC 53 1 [52, 55, 37] (by decide))
  have Z2783 := (m.upC 53 1 [52, 55, 21] (by decide))
  have Z2784 := (m.upC 53 1 [52, 49, 61] (by decide))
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
  have Z2802 := (m.lowC 53 1 [52, 55, 49, 37, 21] (by decide))
  have Z2803 := (m.lowC 53 1 [52, 55, 61, 37, 21] (by decide))
  have Z2804 := (m.lowC 53 1 [52, 49, 61, 37, 21] (by decide))
  have Z2805 := (m.lowC 53 1 [55, 49, 61, 37, 21] (by decide))
  have Z2806 := (m.sepC 54 (by decide))
  have Z2807 := (m.upC 54 0 [55, 52, 50] (by decide))
  have Z2808 := (m.upC 54 0 [55, 52, 62] (by decide))
  have Z2809 := (m.upC 54 0 [55, 52, 38] (by decide))
  have Z2810 := (m.upC 54 0 [55, 52, 22] (by decide))
  have Z2811 := (m.upC 54 0 [55, 50, 62] (by decide))
  have Z2812 := (m.upC 54 0 [55, 50, 38] (by decide))
  have Z2813 := (m.upC 54 0 [55, 50, 22] (by decide))
  have Z2814 := (m.upC 54 0 [55, 62, 38] (by decide))
  have Z2815 := (m.upC 54 0 [55, 62, 22] (by decide))
  have Z2817 := (m.upC 54 0 [52, 50, 62] (by decide))
  have Z2818 := (m.upC 54 0 [52, 50, 38] (by decide))
  have Z2819 := (m.upC 54 0 [52, 50, 22] (by decide))
  have Z2820 := (m.upC 54 0 [52, 62, 38] (by decide))
  have Z2821 := (m.upC 54 0 [52, 62, 22] (by decide))
  have Z2823 := (m.upC 54 0 [50, 62, 38] (by decide))
  have Z2824 := (m.upC 54 0 [50, 62, 22] (by decide))
  have Z2829 := (m.lowC 54 0 [55, 52, 50, 38, 22] (by decide))
  have Z2830 := (m.lowC 54 0 [55, 52, 62, 38, 22] (by decide))
  have Z2834 := (m.upC 54 1 [55, 52, 62] (by decide))
  have Z2835 := (m.upC 54 1 [55, 52, 38] (by decide))
  have Z2836 := (m.upC 54 1 [55, 52, 22] (by decide))
  have Z2837 := (m.upC 54 1 [55, 50, 62] (by decide))
  have Z2838 := (m.upC 54 1 [55, 50, 38] (by decide))
  have Z2839 := (m.upC 54 1 [55, 50, 22] (by decide))
  have Z2840 := (m.upC 54 1 [55, 62, 38] (by decide))
  have Z2841 := (m.upC 54 1 [55, 62, 22] (by decide))
  have Z2843 := (m.upC 54 1 [52, 50, 62] (by decide))
  have Z2846 := (m.upC 54 1 [52, 62, 38] (by decide))
  have Z2847 := (m.upC 54 1 [52, 62, 22] (by decide))
  have Z2849 := (m.upC 54 1 [50, 62, 38] (by decide))
  have Z2850 := (m.upC 54 1 [50, 62, 22] (by decide))
  have Z2853 := (m.lowC 54 1 [55, 52, 50, 62, 38] (by decide))
  have Z2854 := (m.lowC 54 1 [55, 52, 50, 62, 22] (by decide))
  have Z2855 := (m.lowC 54 1 [55, 52, 50, 38, 22] (by decide))
  have Z2856 := (m.lowC 54 1 [55, 52, 62, 38, 22] (by decide))
  have Z2857 := (m.lowC 54 1 [55, 50, 62, 38, 22] (by decide))
  have Z2858 := (m.lowC 54 1 [52, 50, 62, 38, 22] (by decide))
  have Z2859 := (m.sepC 55 (by decide))
  have Z2862 := (m.upC 55 0 [54, 53, 39] (by decide))
  have Z2863 := (m.upC 55 0 [54, 53, 23] (by decide))
  have Z2880 := (m.lowC 55 0 [54, 53, 51, 63, 39] (by decide))
  have Z2881 := (m.lowC 55 0 [54, 53, 51, 63, 23] (by decide))
  have Z2882 := (m.lowC 55 0 [54, 53, 51, 39, 23] (by decide))
  have Z2884 := (m.lowC 55 0 [54, 51, 63, 39, 23] (by decide))
  have Z2885 := (m.lowC 55 0 [53, 51, 63, 39, 23] (by decide))
  have Z2886 := (m.upC 55 1 [54, 53, 51] (by decide))
  have Z2887 := (m.upC 55 1 [54, 53, 63] (by decide))
  have Z2888 := (m.upC 55 1 [54, 53, 39] (by decide))
  have Z2889 := (m.upC 55 1 [54, 53, 23] (by decide))
  have Z2890 := (m.upC 55 1 [54, 51, 63] (by decide))
  have Z2891 := (m.upC 55 1 [54, 51, 39] (by decide))
  have Z2892 := (m.upC 55 1 [54, 51, 23] (by decide))
  have Z2893 := (m.upC 55 1 [54, 63, 39] (by decide))
  have Z2894 := (m.upC 55 1 [54, 63, 23] (by decide))
  have Z2896 := (m.upC 55 1 [53, 51, 63] (by decide))
  have Z2897 := (m.upC 55 1 [53, 51, 39] (by decide))
  have Z2900 := (m.upC 55 1 [53, 63, 23] (by decide))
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
  have Z2928 := (m.upC 56 0 [40, 24] (by decide))
  have Z2929 := (m.lowC 56 0 [57, 58, 60, 48, 40, 24] (by decide))
  have Z2936 := (m.upC 56 1 [58, 48] (by decide))
  have Z2942 := (m.upC 56 1 [48, 40] (by decide))
  have Z2943 := (m.upC 56 1 [48, 24] (by decide))
  have Z3052 := (m.sepC 59 (by decide))
  have Z3073 := (m.lowC 59 0 [58, 57, 63, 51, 43] (by decide))
  have Z3074 := (m.lowC 59 0 [58, 57, 63, 51, 27] (by decide))
  have Z3075 := (m.lowC 59 0 [58, 57, 63, 43, 27] (by decide))
  have Z3076 := (m.lowC 59 0 [58, 57, 51, 43, 27] (by decide))
  have Z3077 := (m.lowC 59 0 [58, 63, 51, 43, 27] (by decide))
  have Z3078 := (m.lowC 59 0 [57, 63, 51, 43, 27] (by decide))
  have Z3095 := (m.upC 59 1 [63, 51, 43] (by decide))
  have Z3096 := (m.upC 59 1 [63, 51, 27] (by decide))
  have Z3097 := (m.upC 59 1 [63, 43, 27] (by decide))
  have Z3098 := (m.upC 59 1 [51, 43, 27] (by decide))
  have Z3099 := (m.lowC 59 1 [58, 57, 63, 51, 43] (by decide))
  have Z3100 := (m.lowC 59 1 [58, 57, 63, 51, 27] (by decide))
  have Z3101 := (m.lowC 59 1 [58, 57, 63, 43, 27] (by decide))
  have Z3102 := (m.lowC 59 1 [58, 57, 51, 43, 27] (by decide))
  have Z3104 := (m.lowC 59 1 [57, 63, 51, 43, 27] (by decide))
  have Z3158 := (m.sepC 61 (by decide))
  have Z3178 := (m.upC 61 0 [53, 45, 29] (by decide))
  have Z3179 := (m.lowC 61 0 [60, 63, 57, 53, 45] (by decide))
  have Z3180 := (m.lowC 61 0 [60, 63, 57, 53, 29] (by decide))
  have Z3181 := (m.lowC 61 0 [60, 63, 57, 45, 29] (by decide))
  have Z3182 := (m.lowC 61 0 [60, 63, 53, 45, 29] (by decide))
  have Z3183 := (m.lowC 61 0 [60, 57, 53, 45, 29] (by decide))
  have Z3198 := (m.upC 61 1 [63, 53, 45] (by decide))
  have Z3199 := (m.upC 61 1 [63, 53, 29] (by decide))
  have Z3200 := (m.upC 61 1 [63, 45, 29] (by decide))
  have Z3205 := (m.lowC 61 1 [60, 63, 57, 53, 45] (by decide))
  have Z3206 := (m.lowC 61 1 [60, 63, 57, 53, 29] (by decide))
  have Z3207 := (m.lowC 61 1 [60, 63, 57, 45, 29] (by decide))
  have Z3208 := (m.lowC 61 1 [60, 63, 53, 45, 29] (by decide))
  have Z3209 := (m.lowC 61 1 [60, 57, 53, 45, 29] (by decide))
  have Z3211 := (m.sepC 62 (by decide))
  have Z3231 := (m.upC 62 0 [54, 46, 30] (by decide))
  have Z3232 := (m.lowC 62 0 [63, 60, 58, 54, 46] (by decide))
  have Z3233 := (m.lowC 62 0 [63, 60, 58, 54, 30] (by decide))
  have Z3234 := (m.lowC 62 0 [63, 60, 58, 46, 30] (by decide))
  have Z3236 := (m.lowC 62 0 [63, 58, 54, 46, 30] (by decide))
  have Z3237 := (m.lowC 62 0 [60, 58, 54, 46, 30] (by decide))
  have Z3245 := (m.upC 62 1 [63, 54, 46] (by decide))
  have Z3246 := (m.upC 62 1 [63, 54, 30] (by decide))
  have Z3247 := (m.upC 62 1 [63, 46, 30] (by decide))
  have Z3257 := (m.upC 62 1 [54, 46, 30] (by decide))
  have Z3258 := (m.lowC 62 1 [63, 60, 58, 54, 46] (by decide))
  have Z3259 := (m.lowC 62 1 [63, 60, 58, 54, 30] (by decide))
  have Z3260 := (m.lowC 62 1 [63, 60, 58, 46, 30] (by decide))
  have Z3261 := (m.lowC 62 1 [63, 60, 54, 46, 30] (by decide))
  have Z3263 := (m.lowC 62 1 [60, 58, 54, 46, 30] (by decide))
  have Z3291 := (m.upC 63 1 [62, 61, 59] (by decide))
  have Z3292 := (m.upC 63 1 [62, 61, 55] (by decide))
  have Z3293 := (m.upC 63 1 [62, 61, 47] (by decide))
  have Z3295 := (m.upC 63 1 [62, 59, 55] (by decide))
  have Z3296 := (m.upC 63 1 [62, 59, 47] (by decide))
  have Z3298 := (m.upC 63 1 [62, 55, 47] (by decide))
  have Z3301 := (m.upC 63 1 [61, 59, 55] (by decide))
  have Z3302 := (m.upC 63 1 [61, 59, 47] (by decide))
  have Z3304 := (m.upC 63 1 [61, 55, 47] (by decide))
  have Z3307 := (m.upC 63 1 [59, 55, 47] (by decide))
  have Z3312 := (m.lowC 63 1 [62, 61, 59, 55, 31] (by decide))
  have Z3313 := (m.lowC 63 1 [62, 61, 59, 47, 31] (by decide))
  have Z3314 := (m.lowC 63 1 [62, 61, 55, 47, 31] (by decide))
  have Z3315 := (m.lowC 63 1 [62, 59, 55, 47, 31] (by decide))
  have Z3316 := (m.lowC 63 1 [61, 59, 55, 47, 31] (by decide))
  have Z3317 := (m.bitC 0 0 (by decide))
  have Z3318 := (m.conC 0 (by decide))
  have Z3319 := (m.bitC 0 1 (by decide))
  have Z3320 := (m.conC 1 (by decide))
  have Z3321 := (m.bitC 0 2 (by decide))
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
  have Z3352 := (m.bitC 3 1 (by decide))
  have Z3359 := (m.bitC 3 5 (by decide))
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
  have Z3415 := (m.bitC 9 2 (by decide))
  have Z3433 := (m.bitC 11 1 (by decide))
  have Z3437 := (m.bitC 11 4 (by decide))
  have Z3441 := (m.bitC 12 0 (by decide))
  have Z3443 := (m.bitC 12 1 (by decide))
  have Z3445 := (m.bitC 12 2 (by decide))
  have Z3446 := (m.bitC 12 3 (by decide))
  have Z3470 := (m.bitC 15 1 (by decide))
  have Z3472 := (m.bitC 15 3 (by decide))
  have Z3488 := (m.bitC 17 0 (by decide))
  have Z3491 := (m.bitC 17 2 (by decide))
  have Z3495 := (m.bitC 17 4 (by decide))
  have Z3500 := (m.bitC 18 1 (by decide))
  have Z3501 := (m.bitC 18 2 (by decide))
  have Z3505 := (m.bitC 18 4 (by decide))
  have Z3506 := (m.bitC 18 5 (by decide))
  have Z3508 := (m.bitC 19 0 (by decide))
  have Z3509 := (m.bitC 19 1 (by decide))
  have Z3510 := (m.bitC 19 2 (by decide))
  have Z3512 := (m.bitC 19 3 (by decide))
  have Z3517 := (m.bitC 20 0 (by decide))
  have Z3519 := (m.bitC 20 1 (by decide))
  have Z3521 := (m.bitC 20 2 (by decide))
  have Z3524 := (m.bitC 20 4 (by decide))
  have Z3545 := (m.bitC 23 0 (by decide))
  have Z3546 := (m.bitC 23 1 (by decide))
  have Z3550 := (m.bitC 23 4 (by decide))
  have Z3559 := (m.bitC 24 3 (by decide))
  have Z3563 := (m.bitC 25 0 (by decide))
  have Z3564 := (m.bitC 25 1 (by decide))
  have Z3566 := (m.bitC 25 2 (by decide))
  have Z3568 := (m.bitC 25 3 (by decide))
  have Z3569 := (m.bitC 25 4 (by decide))
  have Z3570 := (m.bitC 25 5 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3591 := (m.bitC 28 1 (by decide))
  have Z3593 := (m.bitC 28 2 (by decide))
  have Z3596 := (m.bitC 28 5 (by decide))
  have Z3602 := (m.bitC 29 3 (by decide))
  have Z3606 := (m.bitC 30 0 (by decide))
  have Z3608 := (m.bitC 30 1 (by decide))
  have Z3610 := (m.bitC 30 3 (by decide))
  have Z3611 := (m.bitC 30 4 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3620 := (m.conC 11 (by decide))
  have Z3627 := (m.bitC 32 3 (by decide))
  have Z3629 := (m.bitC 32 4 (by decide))
  have Z3632 := (m.bitC 33 0 (by decide))
  have Z3635 := (m.bitC 33 2 (by decide))
  have Z3639 := (m.bitC 33 4 (by decide))
  have Z3641 := (m.bitC 33 5 (by decide))
  have Z3645 := (m.bitC 34 2 (by decide))
  have Z3651 := (m.bitC 34 5 (by decide))
  have Z3652 := (m.bitC 35 0 (by decide))
  have Z3653 := (m.bitC 35 1 (by decide))
  have Z3654 := (m.bitC 35 2 (by decide))
  have Z3656 := (m.bitC 35 3 (by decide))
  have Z3658 := (m.bitC 35 4 (by decide))
  have Z3661 := (m.bitC 36 0 (by decide))
  have Z3663 := (m.bitC 36 1 (by decide))
  have Z3665 := (m.bitC 36 2 (by decide))
  have Z3670 := (m.bitC 36 5 (by decide))
  have Z3675 := (m.bitC 37 3 (by decide))
  have Z3684 := (m.bitC 38 3 (by decide))
  have Z3689 := (m.bitC 39 0 (by decide))
  have Z3690 := (m.bitC 39 1 (by decide))
  have Z3696 := (m.bitC 39 5 (by decide))
  have Z3707 := (m.bitC 41 0 (by decide))
  have Z3708 := (m.bitC 41 1 (by decide))
  have Z3710 := (m.bitC 41 2 (by decide))
  have Z3712 := (m.bitC 41 3 (by decide))
  have Z3713 := (m.bitC 41 4 (by decide))
  have Z3716 := (m.bitC 42 0 (by decide))
  have Z3718 := (m.bitC 42 1 (by decide))
  have Z3719 := (m.bitC 42 2 (by decide))
  have Z3721 := (m.bitC 42 3 (by decide))
  have Z3722 := (m.bitC 42 4 (by decide))
  have Z3733 := (m.bitC 44 0 (by decide))
  have Z3735 := (m.bitC 44 1 (by decide))
  have Z3737 := (m.bitC 44 2 (by decide))
  have Z3739 := (m.bitC 44 4 (by decide))
  have Z3742 := (m.bitC 45 0 (by decide))
  have Z3743 := (m.bitC 45 1 (by decide))
  have Z3746 := (m.bitC 45 3 (by decide))
  have Z3749 := (m.bitC 45 5 (by decide))
  have Z3750 := (m.bitC 46 0 (by decide))
  have Z3756 := (m.conC 4 (by decide))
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
  have Z3782 := (m.bitC 49 4 (by decide))
  have Z3784 := (m.bitC 50 0 (by decide))
  have Z3786 := (m.bitC 50 1 (by decide))
  have Z3787 := (m.bitC 50 2 (by decide))
  have Z3789 := (m.bitC 50 3 (by decide))
  have Z3791 := (m.bitC 50 4 (by decide))
  have Z3801 := (m.bitC 52 0 (by decide))
  have Z3803 := (m.bitC 52 1 (by decide))
  have Z3805 := (m.bitC 52 2 (by decide))
  have Z3806 := (m.bitC 52 3 (by decide))
  have Z3810 := (m.bitC 53 0 (by decide))
  have Z3811 := (m.bitC 53 1 (by decide))
  have Z3813 := (m.bitC 53 2 (by decide))
  have Z3816 := (m.bitC 53 4 (by decide))
  have Z3817 := (m.bitC 53 5 (by decide))
  have Z3818 := (m.bitC 54 0 (by decide))
  have Z3820 := (m.bitC 54 1 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3824 := (m.bitC 54 4 (by decide))
  have Z3825 := (m.bitC 54 5 (by decide))
  have Z3826 := (m.bitC 55 0 (by decide))
  have Z3827 := (m.bitC 55 1 (by decide))
  have Z3828 := (m.bitC 55 2 (by decide))
  have Z3829 := (m.bitC 55 3 (by decide))
  have Z3830 := (m.conC 9 (by decide))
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
  have Z3913 := (m.pairC 1 0 31 0 (by decide))
  have Z3914 := (m.pairC 1 1 31 0 (by decide))
  have Z3953 := (m.pairC 2 0 31 0 (by decide))
  have Z3954 := (m.pairC 2 1 31 0 (by decide))
  have Z3989 := (m.pairC 7 0 31 0 (by decide))
  have Z3990 := (m.pairC 7 1 31 0 (by decide))
  have Z4032 := (m.pairC 19 0 25 0 (by decide))
  have Z4034 := (m.pairC 19 0 28 0 (by decide))
  have Z4035 := (m.pairC 19 0 31 0 (by decide))
  have Z4036 := (m.pairC 19 0 35 0 (by decide))
  have Z4037 := (m.pairC 19 0 41 0 (by decide))
  have Z4039 := (m.pairC 19 0 44 0 (by decide))
  have Z4040 := (m.pairC 19 0 47 0 (by decide))
  have Z4041 := (m.pairC 19 0 49 0 (by decide))
  have Z4042 := (m.pairC 19 0 50 0 (by decide))
  have Z4043 := (m.pairC 19 0 52 0 (by decide))
  have Z4044 := (m.pairC 19 0 55 0 (by decide))
  have Z4045 := (m.pairC 19 0 59 0 (by decide))
  have Z4046 := (m.pairC 19 0 61 0 (by decide))
  have Z4047 := (m.pairC 19 0 62 0 (by decide))
  have Z4049 := (m.pairC 25 0 28 0 (by decide))
  have Z4050 := (m.pairC 25 0 31 0 (by decide))
  have Z4051 := (m.pairC 25 0 35 0 (by decide))
  have Z4052 := (m.pairC 25 0 41 0 (by decide))
  have Z4054 := (m.pairC 25 0 44 0 (by decide))
  have Z4055 := (m.pairC 25 0 47 0 (by decide))
  have Z4056 := (m.pairC 25 0 49 0 (by decide))
  have Z4057 := (m.pairC 25 0 50 0 (by decide))
  have Z4058 := (m.pairC 25 0 52 0 (by decide))
  have Z4059 := (m.pairC 25 0 55 0 (by decide))
  have Z4060 := (m.pairC 25 0 59 0 (by decide))
  have Z4061 := (m.pairC 25 0 61 0 (by decide))
  have Z4062 := (m.pairC 25 0 62 0 (by decide))
  have Z4077 := (m.pairC 28 0 31 0 (by decide))
  have Z4078 := (m.pairC 28 0 35 0 (by decide))
  have Z4079 := (m.pairC 28 0 41 0 (by decide))
  have Z4081 := (m.pairC 28 0 44 0 (by decide))
  have Z4082 := (m.pairC 28 0 47 0 (by decide))
  have Z4083 := (m.pairC 28 0 49 0 (by decide))
  have Z4084 := (m.pairC 28 0 50 0 (by decide))
  have Z4085 := (m.pairC 28 0 52 0 (by decide))
  have Z4086 := (m.pairC 28 0 55 0 (by decide))
  have Z4087 := (m.pairC 28 0 59 0 (by decide))
  have Z4088 := (m.pairC 28 0 61 0 (by decide))
  have Z4089 := (m.pairC 28 0 62 0 (by decide))
  have Z4090 := (m.pairC 31 0 35 0 (by decide))
  have Z4091 := (m.pairC 31 0 41 0 (by decide))
  have Z4093 := (m.pairC 31 0 44 0 (by decide))
  have Z4094 := (m.pairC 31 0 47 0 (by decide))
  have Z4095 := (m.pairC 31 0 49 0 (by decide))
  have Z4096 := (m.pairC 31 0 50 0 (by decide))
  have Z4097 := (m.pairC 31 0 52 0 (by decide))
  have Z4098 := (m.pairC 31 0 55 0 (by decide))
  have Z4099 := (m.pairC 31 0 59 0 (by decide))
  have Z4100 := (m.pairC 31 0 61 0 (by decide))
  have Z4101 := (m.pairC 31 0 62 0 (by decide))
  have Z4102 := (m.pairC 35 0 41 0 (by decide))
  have Z4104 := (m.pairC 35 0 44 0 (by decide))
  have Z4105 := (m.pairC 35 0 47 0 (by decide))
  have Z4106 := (m.pairC 35 0 49 0 (by decide))
  have Z4107 := (m.pairC 35 0 50 0 (by decide))
  have Z4108 := (m.pairC 35 0 52 0 (by decide))
  have Z4109 := (m.pairC 35 0 55 0 (by decide))
  have Z4110 := (m.pairC 35 0 59 0 (by decide))
  have Z4111 := (m.pairC 35 0 61 0 (by decide))
  have Z4112 := (m.pairC 35 0 62 0 (by decide))
  have Z4114 := (m.pairC 41 0 44 0 (by decide))
  have Z4115 := (m.pairC 41 0 47 0 (by decide))
  have Z4116 := (m.pairC 41 0 49 0 (by decide))
  have Z4117 := (m.pairC 41 0 50 0 (by decide))
  have Z4118 := (m.pairC 41 0 52 0 (by decide))
  have Z4119 := (m.pairC 41 0 55 0 (by decide))
  have Z4120 := (m.pairC 41 0 59 0 (by decide))
  have Z4121 := (m.pairC 41 0 61 0 (by decide))
  have Z4122 := (m.pairC 41 0 62 0 (by decide))
  have Z4132 := (m.pairC 44 0 47 0 (by decide))
  have Z4133 := (m.pairC 44 0 49 0 (by decide))
  have Z4134 := (m.pairC 44 0 50 0 (by decide))
  have Z4135 := (m.pairC 44 0 52 0 (by decide))
  have Z4136 := (m.pairC 44 0 55 0 (by decide))
  have Z4137 := (m.pairC 44 0 59 0 (by decide))
  have Z4138 := (m.pairC 44 0 61 0 (by decide))
  have Z4139 := (m.pairC 44 0 62 0 (by decide))
  have Z4140 := (m.pairC 47 0 49 0 (by decide))
  have Z4141 := (m.pairC 47 0 50 0 (by decide))
  have Z4142 := (m.pairC 47 0 52 0 (by decide))
  have Z4143 := (m.pairC 47 0 55 0 (by decide))
  have Z4144 := (m.pairC 47 0 59 0 (by decide))
  have Z4145 := (m.pairC 47 0 61 0 (by decide))
  have Z4146 := (m.pairC 47 0 62 0 (by decide))
  have Z4147 := (m.pairC 49 0 50 0 (by decide))
  have Z4148 := (m.pairC 49 0 52 0 (by decide))
  have Z4149 := (m.pairC 49 0 55 0 (by decide))
  have Z4150 := (m.pairC 49 0 59 0 (by decide))
  have Z4151 := (m.pairC 49 0 61 0 (by decide))
  have Z4152 := (m.pairC 49 0 62 0 (by decide))
  have Z4153 := (m.pairC 50 0 52 0 (by decide))
  have Z4154 := (m.pairC 50 0 55 0 (by decide))
  have Z4155 := (m.pairC 50 0 59 0 (by decide))
  have Z4156 := (m.pairC 50 0 61 0 (by decide))
  have Z4157 := (m.pairC 50 0 62 0 (by decide))
  have Z4158 := (m.pairC 52 0 55 0 (by decide))
  have Z4159 := (m.pairC 52 0 59 0 (by decide))
  have Z4160 := (m.pairC 52 0 61 0 (by decide))
  have Z4161 := (m.pairC 52 0 62 0 (by decide))
  have Z4162 := (m.pairC 55 0 59 0 (by decide))
  have Z4163 := (m.pairC 55 0 61 0 (by decide))
  have Z4164 := (m.pairC 55 0 62 0 (by decide))
  have Z4165 := (m.pairC 59 0 61 0 (by decide))
  have Z4166 := (m.pairC 59 0 62 0 (by decide))
  have Z4167 := (m.pairC 61 0 62 0 (by decide))
  intro h11 h12 h32 h43 h44 h52 h58 h59 h61 h64 h91 h96 h113 h122 h125
  have u11 := posOk (f:=f) (i:=11) ((cell (p:=z) (x:=10) (s:=0) (by decide) (by decide)).mpr h11)
  have u12 := posOk (f:=f) (i:=12) ((cell (p:=z) (x:=11) (s:=0) (by decide) (by decide)).mpr h12)
  have u32 := negOk (f:=f) (i:=32) (fun eq => h32 ((cell (p:=z) (x:=31) (s:=0) (by decide) (by decide)).mp eq))
  have u43 := posOk (f:=f) (i:=43) ((cell (p:=z) (x:=42) (s:=0) (by decide) (by decide)).mpr h43)
  have u44 := negOk (f:=f) (i:=44) (fun eq => h44 ((cell (p:=z) (x:=43) (s:=0) (by decide) (by decide)).mp eq))
  have u52 := negOk (f:=f) (i:=52) (fun eq => h52 ((cell (p:=z) (x:=51) (s:=0) (by decide) (by decide)).mp eq))
  have u58 := negOk (f:=f) (i:=58) (fun eq => h58 ((cell (p:=z) (x:=57) (s:=0) (by decide) (by decide)).mp eq))
  have u59 := negOk (f:=f) (i:=59) (fun eq => h59 ((cell (p:=z) (x:=58) (s:=0) (by decide) (by decide)).mp eq))
  have u61 := negOk (f:=f) (i:=61) (fun eq => h61 ((cell (p:=z) (x:=60) (s:=0) (by decide) (by decide)).mp eq))
  have u64 := negOk (f:=f) (i:=64) (fun eq => h64 ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mp eq))
  have u91 := posOk (f:=f) (i:=91) ((cell (p:=z) (x:=26) (s:=1) (by decide) (by decide)).mpr h91)
  have u96 := negOk (f:=f) (i:=96) (fun eq => h96 ((cell (p:=z) (x:=31) (s:=1) (by decide) (by decide)).mp eq))
  have u113 := posOk (f:=f) (i:=113) ((cell (p:=z) (x:=48) (s:=1) (by decide) (by decide)).mpr h113)
  have u122 := negOk (f:=f) (i:=122) (fun eq => h122 ((cell (p:=z) (x:=57) (s:=1) (by decide) (by decide)).mp eq))
  have u125 := negOk (f:=f) (i:=125) (fun eq => h125 ((cell (p:=z) (x:=60) (s:=1) (by decide) (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u6 := Z247
  have u70 := Z248
  have u7 := Z281
  have u71 := Z282
  have u75 := (R u11 Z474 11)
  have u9 := (R u43 (R u12 (R u11 Z478 11) 12) 43)
  have u15 := (R u43 (R u12 (R u11 Z481 11) 12) 43)
  have u27 := (R u43 (R u12 (R u11 Z484 11) 12) 43)
  have u76 := (R u12 Z527 12)
  have u107 := (R u43 Z2170 43)
  have u49 := (R u113 Z2488 113)
  have u57 := Z2912
  have u121 := Z2913
  have u123 := (R u121 (R u113 Z2936 113) 121)
  have u105 := (R u121 (R u113 Z2942 113) 121)
  have u89 := (R u121 (R u113 Z2943 113) 121)
  have u5 := Z3893
  have u69 := Z3894
  have u2 := (R (R Z3913 u32 32) u96 96)
  have u66 := (R (R Z3914 u32 32) u96 96)
  have u3 := (R (R Z3953 u32 32) u96 96)
  have u67 := (R (R Z3954 u32 32) u96 96)
  have u8 := (R (R Z3989 u32 32) u96 96)
  have u72 := (R (R Z3990 u32 32) u96 96)
  have good : Claims4 f s2474338 := ⟨⟨⟨⟨⟨⟨(R u1 Z17 1),Z3780,(R u1 Z17 1),(R u1 Z17 1)⟩,(R Z1291 u58 58),(R u57 Z2070 57),Z2805⟩,⟨⟨(R u6 Z638 6),Z4042,(R u6 Z638 6),(R u6 Z638 6)⟩,Z1517,Z2339,Z2909⟩,⟨⟨(R Z894 u66 66),Z4135,(R Z894 u66 66),(R Z894 u66 66)⟩,(R u43 Z1754 43),Z2463,(R Z3314 u96 96)⟩,⟨(R u6 Z1063 6),(R u6 Z1921 6),Z2687,Z3569⟩⟩,⟨⟨⟨(R u70 Z279 70),Z3818,(R u70 Z279 70),(R u70 Z279 70)⟩,(R (R u91 (R Z1373 u75 75) 91) u123 123),Z2161,Z2823⟩,⟨⟨(R u70 Z677 70),Z4060,(R u70 Z677 70),(R u70 Z677 70)⟩,(R u91 Z1578 91),Z2360,(R (R Z3099 u122 122) u123 123)⟩,⟨⟨(R Z947 u67 67),Z4151,(R Z947 u67 67),(R Z947 u67 67)⟩,(R (R Z1825 u44 44) u52 52),(R u121 (R u113 Z2519 113) 121),Z3339⟩,⟨(R u70 Z1100 70),Z1958,(R (R Z2721 u49 49) u61 61),Z3635⟩⟩,⟨⟨⟨Z454,Z3854,Z454,Z454⟩,Z1433,(R (R Z2271 u76 76) u107 107),Z2850⟩,⟨⟨Z792,(R (R Z4091 u32 32) u96 96),Z792,Z792⟩,Z1693,Z2381,(R (R Z3206 u122 122) u125 125)⟩,⟨⟨Z984,Z4167,Z984,Z984⟩,Z1848,(R u113 Z2570 113),Z3415⟩,⟨(R u71 Z1142 71),(R u71 Z1997 71),Z2759,Z3689⟩⟩,⟨⟨⟨(R (R (R Z601 u5 5) u9 9) u15 15),Z3879,(R (R (R Z601 u5 5) u9 9) u15 15),(R (R (R Z601 u5 5) u9 9) u15 15)⟩,(R Z1478 u125 125),Z2311,Z2887⟩,⟨⟨Z856,Z4109,Z856,Z856⟩,Z1727,Z2418,(R (R Z3259 u123 123) u125 125)⟩,⟨(R Z1025 u5 5),Z1883,(R u113 Z2624 113),Z3508⟩,⟨Z1193,(R Z2034 u8 8),Z2783,Z3739⟩⟩⟩,⟨⟨⟨⟨(R u65 Z33 65),Z3787,(R u65 Z33 65),(R u65 Z33 65)⟩,(R Z1295 u58 58),(R u57 Z2081 57),Z2809⟩,⟨⟨(R u6 Z648 6),Z4046,(R u6 Z648 6),(R u6 Z648 6)⟩,(R Z1529 u96 96),Z2343,(R (R (R (R u57 (R Z2929 u49 49) 57) u58 58) u59 59) u61 61)⟩,⟨⟨Z902,Z4139,Z902,Z902⟩,Z1773,Z2468,Z3318⟩,⟨(R u6 Z1071 6),Z1926,Z2691,Z3593⟩⟩,⟨⟨⟨(R u71 Z311 71),Z3825,(R u71 Z311 71),(R u71 Z311 71)⟩,Z1390,(R (R Z2167 u105 105) u122 122),Z2834⟩,⟨⟨(R u71 Z720 71),Z4078,(R u71 Z720 71),(R u71 Z720 71)⟩,(R u1 Z1644 1),Z2365,(R Z3104 u122 122)⟩,⟨⟨Z954,Z4155,Z954,Z954⟩,Z1830,(R u121 (R u113 Z2528 113) 121),Z3372⟩,⟨Z1110,(R u7 Z1968 7),Z2730,Z3651⟩⟩,⟨⟨⟨(R (R Z469 u66 66) u76 76),Z3861,(R (R Z469 u66 66) u76 76),(R (R Z469 u66 66) u76 76)⟩,Z1445,Z2276,Z2856⟩,⟨⟨(R u1 Z806 1),(R (R Z4096 u32 32) u96 96),(R u1 Z806 1),(R u1 Z806 1)⟩,Z1698,Z2385,Z3211⟩,⟨Z992,Z1852,Z2579,Z3443⟩,⟨(R u71 Z1150 71),(R u71 Z2003 71),Z2764,Z3708⟩⟩,⟨⟨⟨Z612,Z3883,Z612,Z612⟩,Z1486,(R Z2326 u125 125),Z2891⟩,⟨⟨(R Z866 u2 2),Z4114,(R Z866 u2 2),(R Z866 u2 2)⟩,Z1736,(R Z2430 u107 107),Z3291⟩,⟨Z1035,Z1892,(R u113 Z2636 113),Z3517⟩,⟨(R (R Z1213 u72 72) u96 96),Z2042,Z2790,Z3749⟩⟩⟩,⟨⟨⟨⟨(R (R (R Z164 u2 2) u3 3) u8 8),Z3803,(R (R (R Z164 u2 2) u3 3) u8 8),(R (R (R Z164 u2 2) u3 3) u8 8)⟩,(R (R Z1318 u89 89) u122 122),Z2126,Z2813⟩,⟨⟨(R u70 Z661 70),Z4051,(R u70 Z661 70),(R u70 Z661 70)⟩,Z1534,Z2351,(R (R (R (R Z3075 u44 44) u58 58) u59 59) u64 64)⟩,⟨⟨(R (R Z924 u3 3) u27 27),Z4143,(R (R Z924 u3 3) u27 27),(R (R Z924 u3 3) u27 27)⟩,(R (R Z1796 u67 67) u107 107),Z2478,Z3323⟩,⟨(R u6 Z1077 6),(R u70 Z1941 70),Z2695,Z3608⟩⟩,⟨⟨⟨(R u65 Z399 65),Z3829,(R u65 Z399 65),(R u65 Z399 65)⟩,(R u91 Z1405 91),(R u43 (R u11 Z2183 11) 43),Z2838⟩,⟨⟨(R u71 Z732 71),Z4083,(R u71 Z732 71),(R u71 Z732 71)⟩,(R u1 Z1655 1),Z2369,(R (R (R Z3180 u58 58) u61 61) u64 64)⟩,⟨⟨(R Z975 u52 52),Z4159,(R Z975 u52 52),(R Z975 u52 52)⟩,Z1837,(R u113 Z2537 113),Z3378⟩,⟨(R u7 Z1120 7),(R u7 Z1976 7),(R u113 Z2738 113),Z3656⟩⟩,⟨⟨⟨(R u12 (R u11 Z530 11) 12),Z3866,(R u12 (R u11 Z530 11) 12),(R u12 (R u11 Z530 11) 12)⟩,(R Z1453 u61 61),Z2283,Z2862⟩,⟨⟨(R u113 (R u65 Z828 65) 113),(R (R Z4100 u32 32) u96 96),(R u113 (R u65 Z828 65) 113),(R u113 (R u65 Z828 65) 113)⟩,Z1707,(R u43 Z2394 43),(R (R (R Z3234 u59 59) u61 61) u64 64)⟩,⟨Z999,Z1863,(R Z2593 u122 122),Z3472⟩,⟨(R u71 Z1156 71),Z2016,Z2768,Z3716⟩⟩,⟨⟨⟨Z619,Z4032,Z619,Z619⟩,Z1491,Z2330,Z2896⟩,⟨⟨Z875,Z4118,Z875,Z875⟩,(R Z1744 u66 66),Z2435,Z3296⟩,⟨Z1045,(R Z1904 u69 69),Z2679,Z3545⟩,⟨(R u57 Z1225 57),Z2049,Z2794,Z3759⟩⟩⟩,⟨⟨⟨⟨(R u6 Z262 6),Z3811,(R u6 Z262 6),(R u6 Z262 6)⟩,(R u91 Z1353 91),(R (R Z2143 u44 44) u58 58),Z2818⟩,⟨⟨(R u70 Z670 70),Z4056,(R u70 Z670 70),(R u70 Z670 70)⟩,(R u91 Z1572 91),Z2356,Z3095⟩,⟨⟨(R u91 Z933 91),Z4147,(R u91 Z933 91),(R u91 Z933 91)⟩,(R (R Z1820 u44 44) u52 52),Z2485,Z3331⟩,⟨(R u70 Z1093 70),(R u70 Z1949 70),Z2700,Z3620⟩⟩,⟨⟨⟨(R u12 Z434 12),Z3837,(R u12 Z434 12),(R u12 Z434 12)⟩,Z1428,Z2260,Z2843⟩,⟨⟨(R (R (R Z763 u8 8) u15 15) u32 32),Z4087,(R (R (R Z763 u8 8) u15 15) u32 32),(R (R (R Z763 u8 8) u15 15) u32 32)⟩,(R u113 (R u65 Z1676 65) 113),Z2376,Z3198⟩,⟨⟨Z979,Z4163,Z979,Z979⟩,Z1841,(R (R (R Z2565 u49 49) u52 52) u58 58),Z3385⟩,⟨(R u7 Z1127 7),(R u71 Z1988 71),Z2753,Z3665⟩⟩,⟨⟨⟨(R u12 Z538 12),Z3875,(R u12 Z538 12),(R u12 Z538 12)⟩,Z1462,(R Z2301 u61 61),(R Z2882 u52 52)⟩,⟨⟨Z845,Z4105,Z845,Z845⟩,(R Z1717 u2 2),Z2410,Z3246⟩,⟨Z1004,(R Z1875 u5 5),(R (R (R Z2618 u49 49) u52 52) u59 59),Z3500⟩,⟨(R (R Z1184 u8 8) u32 32),Z2023,Z2776,Z3722⟩⟩,⟨⟨⟨(R Z628 u69 69),Z4037,(R Z628 u69 69),(R Z628 u69 69)⟩,Z1512,Z2334,Z2903⟩,⟨⟨Z884,Z4122,Z884,Z884⟩,(R u43 Z1748 43),(R (R Z2458 u44 44) u64 64),Z3304⟩,⟨(R Z1055 u69 69),(R u6 Z1914 6),Z2683,Z3563⟩,⟨Z1271,(R Z2060 u72 72),Z2801,Z3763⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R (R (R (R (R u1 Z18 1) u2 2) u3 3) u5 5) u9 9),Z3782,(R (R (R (R (R u1 Z18 1) u2 2) u3 3) u5 5) u9 9),(R (R (R (R (R u1 Z18 1) u2 2) u3 3) u5 5) u9 9)⟩,(R Z1292 u58 58),(R u57 Z2072 57),Z2806⟩,⟨⟨(R u6 Z641 6),Z4043,(R u6 Z641 6),(R u6 Z641 6)⟩,Z1525,Z2340,Z2910⟩,⟨⟨(R Z895 u66 66),Z4136,(R Z895 u66 66),(R Z895 u66 66)⟩,(R u43 Z1760 43),Z2464,(R Z3315 u96 96)⟩,⟨(R u6 Z1065 6),(R u6 Z1923 6),Z2688,Z3570⟩⟩,⟨⟨⟨(R (R u70 (R (R Z280 u66 66) u69 69) 70) u72 72),Z3820,(R (R u70 (R (R Z280 u66 66) u69 69) 70) u72 72),(R (R u70 (R (R Z280 u66 66) u69 69) 70) u72 72)⟩,(R (R u91 (R (R Z1374 u75 75) u89 89) 91) u123 123),(R (R Z2164 u105 105) u122 122),Z2824⟩,⟨⟨(R u70 Z679 70),Z4061,(R u70 Z679 70),(R u70 Z679 70)⟩,(R u91 Z1579 91),Z2361,(R (R Z3100 u122 122) u123 123)⟩,⟨⟨Z951,Z4152,Z951,Z951⟩,Z1826,(R u121 (R u113 Z2522 113) 121),Z3341⟩,⟨(R u70 Z1102 70),(R u7 Z1962 7),(R (R Z2722 u49 49) u61 61),Z3639⟩⟩,⟨⟨⟨Z457,Z3858,Z457,Z457⟩,Z1434,(R (R Z2272 u76 76) u107 107),Z2853⟩,⟨⟨(R u1 Z795 1),(R (R Z4093 u32 32) u96 96),(R u1 Z795 1),(R u1 Z795 1)⟩,Z1694,Z2382,(R (R Z3207 u122 122) u125 125)⟩,⟨Z986,Z1849,(R u113 Z2571 113),Z3433⟩,⟨(R u71 Z1144 71),(R u71 Z1999 71),Z2760,Z3690⟩⟩,⟨⟨⟨(R (R (R Z602 u5 5) u9 9) u15 15),Z3880,(R (R (R Z602 u5 5) u9 9) u15 15),(R (R (R Z602 u5 5) u9 9) u15 15)⟩,(R (R Z1479 u89 89) u125 125),Z2317,Z2888⟩,⟨⟨Z858,Z4110,Z858,Z858⟩,Z1730,Z2422,(R (R Z3260 u123 123) u125 125)⟩,⟨(R Z1027 u5 5),Z1884,Z2627,Z3509⟩,⟨Z1196,(R Z2035 u8 8),Z2784,Z3742⟩⟩⟩,⟨⟨⟨⟨(R (R (R (R u65 Z34 65) u66 66) u67 67) u69 69),Z3789,(R (R (R (R u65 Z34 65) u66 66) u67 67) u69 69),(R (R (R (R u65 Z34 65) u66 66) u67 67) u69 69)⟩,Z1307,Z2117,Z2810⟩,⟨⟨(R u6 Z650 6),Z4047,(R u6 Z650 6),(R u6 Z650 6)⟩,(R Z1530 u96 96),Z2345,Z3052⟩,⟨⟨Z905,Z4140,Z905,Z905⟩,Z1775,Z2469,Z3319⟩,⟨(R u6 Z1073 6),(R u70 Z1935 70),Z2692,Z3596⟩⟩,⟨⟨⟨(R u71 Z312 71),Z3826,(R u71 Z312 71),(R u71 Z312 71)⟩,(R u12 Z1391 12),(R (R Z2168 u105 105) u122 122),Z2835⟩,⟨⟨(R u71 Z721 71),Z4079,(R u71 Z721 71),(R u71 Z721 71)⟩,(R u1 Z1647 1),Z2366,Z3158⟩,⟨⟨Z956,Z4156,Z956,Z956⟩,Z1833,(R u121 (R u113 Z2529 113) 121),Z3373⟩,⟨(R u7 Z1113 7),(R u7 Z1971 7),(R u113 Z2732 113),Z3652⟩⟩,⟨⟨⟨(R (R Z473 u66 66) u76 76),Z3862,(R (R Z473 u66 66) u76 76),(R (R Z473 u66 66) u76 76)⟩,(R Z1450 u61 61),Z2278,Z2857⟩,⟨⟨(R u1 Z809 1),(R (R Z4097 u32 32) u96 96),(R u1 Z809 1),(R u1 Z809 1)⟩,Z1701,(R u43 Z2388 43),Z3231⟩,⟨Z994,Z1857,Z2580,Z3445⟩,⟨(R u71 Z1152 71),(R u71 Z2004 71),Z2765,Z3710⟩⟩,⟨⟨⟨Z613,Z3884,Z613,Z613⟩,Z1487,(R (R Z2327 u105 105) u125 125),Z2892⟩,⟨⟨(R Z868 u2 2),Z4115,(R Z868 u2 2),(R Z868 u2 2)⟩,(R Z1741 u66 66),(R Z2431 u107 107),Z3292⟩,⟨Z1037,Z1895,(R Z2645 u123 123),Z3519⟩,⟨(R (R Z1214 u72 72) u96 96),Z2043,Z2791,Z3750⟩⟩⟩,⟨⟨⟨⟨(R (R (R (R Z188 u66 66) u67 67) u72 72) u76 76),Z3805,(R (R (R (R Z188 u66 66) u67 67) u72 72) u76 76),(R (R (R (R Z188 u66 66) u67 67) u72 72) u76 76)⟩,(R (R Z1319 u89 89) u122 122),(R (R Z2138 u44 44) u58 58),Z2814⟩,⟨⟨(R u70 Z664 70),Z4052,(R u70 Z664 70),(R u70 Z664 70)⟩,Z1549,Z2352,(R (R (R (R Z3076 u44 44) u52 52) u58 58) u59 59)⟩,⟨⟨Z925,Z4144,Z925,Z925⟩,(R (R Z1798 u67 67) u107 107),Z2482,Z3325⟩,⟨(R u70 Z1086 70),(R u70 Z1944 70),Z2696,Z3610⟩⟩,⟨⟨⟨(R (R (R Z417 u75 75) u89 89) u105 105),Z3830,(R (R (R Z417 u75 75) u89 89) u105 105),(R (R (R Z417 u75 75) u89 89) u105 105)⟩,(R u91 Z1410 91),(R u43 (R u11 Z2185 11) 43),Z2839⟩,⟨⟨(R Z735 u75 75),Z4084,(R Z735 u75 75),(R Z735 u75 75)⟩,(R Z1661 u49 49),Z2371,(R (R (R Z3181 u58 58) u61 61) u64 64)⟩,⟨⟨(R Z976 u52 52),Z4160,(R Z976 u52 52),(R Z976 u52 52)⟩,Z1838,Z2541,Z3380⟩,⟨(R u7 Z1122 7),(R u7 Z1977 7),(R u113 Z2739 113),Z3658⟩⟩,⟨⟨⟨(R u12 (R u11 Z532 11) 12),Z3868,(R u12 (R u11 Z532 11) 12),(R u12 (R u11 Z532 11) 12)⟩,(R Z1454 u61 61),Z2287,Z2863⟩,⟨⟨(R u65 Z830 65),(R (R Z4101 u32 32) u96 96),(R u65 Z830 65),(R u65 Z830 65)⟩,Z1710,Z2396,(R (R Z3236 u59 59) u64 64)⟩,⟨Z1001,Z1866,Z2594,Z3488⟩,⟨Z1158,Z2017,Z2770,Z3718⟩⟩,⟨⟨⟨Z622,Z4034,Z622,Z622⟩,Z1499,Z2331,Z2897⟩,⟨⟨Z876,Z4119,Z876,Z876⟩,(R Z1745 u66 66),Z2437,Z3298⟩,⟨Z1048,Z1905,Z2680,Z3546⟩,⟨(R u57 Z1234 57),Z2051,Z2796,Z3760⟩⟩⟩,⟨⟨⟨⟨(R (R u6 (R (R Z264 u2 2) u5 5) 6) u8 8),Z3813,(R (R u6 (R (R Z264 u2 2) u5 5) 6) u8 8),(R (R u6 (R (R Z264 u2 2) u5 5) 6) u8 8)⟩,(R (R u91 (R Z1370 u89 89) 91) u123 123),Z2154,Z2819⟩,⟨⟨(R u70 Z673 70),Z4057,(R u70 Z673 70),(R u70 Z673 70)⟩,(R u91 Z1573 91),Z2357,Z3096⟩,⟨⟨(R u91 Z935 91),Z4148,(R u91 Z935 91),(R u91 Z935 91)⟩,(R Z1821 u44 44),Z2486,Z3333⟩,⟨(R u70 Z1095 70),(R u70 Z1950 70),Z2703,Z3627⟩⟩,⟨⟨⟨(R u12 Z437 12),Z3839,(R u12 Z437 12),(R u12 Z437 12)⟩,Z1429,Z2261,Z2846⟩,⟨⟨(R (R (R Z786 u72 72) u76 76) u96 96),Z4088,(R (R (R Z786 u72 72) u76 76) u96 96),(R (R (R Z786 u72 72) u76 76) u96 96)⟩,(R u65 Z1679 65),Z2377,Z3199⟩,⟨⟨Z980,Z4164,Z980,Z980⟩,Z1842,(R (R Z2566 u49 49) u58 58),Z3386⟩,⟨(R u7 Z1129 7),(R u71 Z1991 71),Z2754,Z3670⟩⟩,⟨⟨⟨(R (R u12 Z553 12) u44 44),Z3876,(R (R u12 Z553 12) u44 44),(R (R u12 Z553 12) u44 44)⟩,Z1468,(R Z2302 u61 61),(R (R Z2884 u52 52) u64 64)⟩,⟨⟨Z847,Z4106,Z847,Z847⟩,Z1720,Z2411,Z3247⟩,⟨Z1013,(R Z1876 u5 5),(R (R Z2619 u52 52) u59 59),Z3501⟩,⟨(R (R Z1187 u8 8) u32 32),Z2025,Z2777,Z3733⟩⟩,⟨⟨⟨(R Z631 u69 69),Z4039,(R Z631 u69 69),(R Z631 u69 69)⟩,Z1513,Z2335,Z2906⟩,⟨⟨Z886,Z4132,Z886,Z886⟩,Z1749,(R (R Z2460 u44 44) u64 64),Z3307⟩,⟨(R Z1056 u69 69),(R u6 Z1915 6),Z2684,Z3564⟩,⟨Z1274,(R Z2061 u72 72),Z2802,Z3775⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u65 Z31 65),Z3784,(R u65 Z31 65),(R u65 Z31 65)⟩,(R Z1293 u58 58),(R u57 (R u43 Z2076 43) 57),Z2807⟩,⟨⟨(R u6 Z642 6),Z4044,(R u6 Z642 6),(R u6 Z642 6)⟩,Z1526,Z2341,Z2911⟩,⟨⟨(R Z896 u66 66),Z4137,(R Z896 u66 66),(R Z896 u66 66)⟩,(R u43 Z1763 43),Z2466,(R Z3316 u96 96)⟩,⟨(R u6 Z1067 6),(R u6 Z1924 6),Z2689,Z3589⟩⟩,⟨⟨⟨(R u7 Z297 7),Z3823,(R u7 Z297 7),(R u7 Z297 7)⟩,Z1375,(R Z2165 u105 105),Z2829⟩,⟨⟨Z682,Z4062,Z682,Z682⟩,(R Z1584 u96 96),Z2362,(R (R Z3101 u122 122) u123 123)⟩,⟨⟨Z952,Z4153,Z952,Z952⟩,Z1827,(R u121 (R u113 Z2523 113) 121),Z3352⟩,⟨(R u70 Z1103 70),(R u7 Z1965 7),(R (R Z2725 u49 49) u61 61),Z3641⟩⟩,⟨⟨⟨Z466,Z3859,Z466,Z466⟩,Z1439,(R (R Z2273 u76 76) u107 107),Z2854⟩,⟨⟨(R u1 Z798 1),(R (R Z4094 u32 32) u96 96),(R u1 Z798 1),(R u1 Z798 1)⟩,Z1695,(R u43 Z2383 43),(R Z3208 u125 125)⟩,⟨Z988,Z1850,(R u113 Z2573 113),Z3437⟩,⟨(R u71 Z1146 71),(R u71 Z2000 71),Z2761,Z3696⟩⟩,⟨⟨⟨Z609,Z3881,Z609,Z609⟩,(R (R Z1480 u89 89) u125 125),(R (R Z2323 u105 105) u125 125),Z2889⟩,⟨⟨Z860,Z4111,Z860,Z860⟩,Z1731,Z2424,(R Z3261 u125 125)⟩,⟨Z1032,Z1886,(R u113 Z2632 113),Z3510⟩,⟨Z1202,Z2038,Z2787,Z3743⟩⟩⟩,⟨⟨⟨⟨Z141,Z3791,Z141,Z141⟩,Z1312,Z2122,Z2811⟩,⟨⟨(R u6 Z651 6),Z4049,(R u6 Z651 6),(R u6 Z651 6)⟩,(R Z1531 u96 96),Z2346,(R (R (R (R (R Z3073 u44 44) u52 52) u58 58) u59 59) u64 64)⟩,⟨⟨Z911,Z4141,Z911,Z911⟩,Z1778,Z2472,Z3320⟩,⟨(R u6 Z1074 6),(R u70 Z1938 70),Z2693,Z3602⟩⟩,⟨⟨⟨(R u71 Z313 71),Z3827,(R u71 Z313 71),(R u71 Z313 71)⟩,(R u12 Z1395 12),(R Z2169 u122 122),Z2836⟩,⟨⟨(R u71 Z726 71),Z4081,(R u71 Z726 71),(R u71 Z726 71)⟩,(R u1 Z1649 1),Z2367,Z3178⟩,⟨⟨Z972,Z4157,Z972,Z972⟩,Z1834,(R u121 (R u113 Z2531 113) 121),Z3375⟩,⟨(R u7 Z1116 7),(R u7 Z1973 7),(R u113 Z2733 113),Z3653⟩⟩,⟨⟨⟨(R u12 (R u11 Z528 11) 12),Z3863,(R u12 (R u11 Z528 11) 12),(R u12 (R u11 Z528 11) 12)⟩,(R Z1451 u61 61),Z2280,Z2858⟩,⟨⟨(R u65 Z821 65),(R (R Z4098 u32 32) u96 96),(R u65 Z821 65),(R u65 Z821 65)⟩,Z1704,Z2390,(R (R (R Z3232 u59 59) u61 61) u64 64)⟩,⟨Z995,Z1858,Z2583,Z3446⟩,⟨(R u71 Z1153 71),Z2005,Z2766,Z3712⟩⟩,⟨⟨⟨Z616,Z3885,Z616,Z616⟩,Z1488,(R (R Z2328 u105 105) u125 125),Z2893⟩,⟨⟨Z872,Z4116,Z872,Z872⟩,(R Z1742 u66 66),(R Z2433 u107 107),Z3293⟩,⟨Z1039,(R Z1900 u69 69),Z2675,Z3521⟩,⟨(R (R Z1215 u72 72) u96 96),Z2045,Z2792,Z3756⟩⟩⟩,⟨⟨⟨⟨(R (R (R (R Z189 u66 66) u67 67) u72 72) u76 76),Z3806,(R (R (R (R Z189 u66 66) u67 67) u72 72) u76 76),(R (R (R (R Z189 u66 66) u67 67) u72 72) u76 76)⟩,(R (R Z1320 u89 89) u122 122),(R (R Z2140 u44 44) u58 58),Z2815⟩,⟨⟨(R u70 Z667 70),Z4054,(R u70 Z667 70),(R u70 Z667 70)⟩,(R (R (R Z1555 u15 15) u27 27) u32 32),Z2353,(R (R (R (R Z3077 u44 44) u52 52) u59 59) u64 64)⟩,⟨⟨(R u91 Z926 91),Z4145,(R u91 Z926 91),(R u91 Z926 91)⟩,Z1799,Z2483,Z3327⟩,⟨(R u70 Z1089 70),(R u70 Z1946 70),Z2697,Z3611⟩⟩,⟨⟨⟨Z421,Z3833,Z421,Z421⟩,Z1416,(R u43 (R u11 Z2188 11) 43),Z2840⟩,⟨⟨Z739,Z4085,Z739,Z739⟩,(R u65 Z1670 65),Z2372,(R (R Z3182 u61 61) u64 64)⟩,⟨⟨(R Z977 u52 52),Z4161,(R Z977 u52 52),(R Z977 u52 52)⟩,Z1839,(R (R (R Z2562 u49 49) u52 52) u58 58),Z3382⟩,⟨(R u7 Z1124 7),(R u7 Z1978 7),(R u113 Z2745 113),Z3661⟩⟩,⟨⟨⟨(R u12 (R u11 Z533 11) 12),Z3873,(R u12 (R u11 Z533 11) 12),(R u12 (R u11 Z533 11) 12)⟩,Z1456,(R Z2297 u61 61),(R (R Z2880 u52 52) u64 64)⟩,⟨⟨(R u113 (R u65 Z834 65) 113),Z4102,(R u113 (R u65 Z834 65) 113),(R u113 (R u65 Z834 65) 113)⟩,(R Z1715 u2 2),(R u43 Z2399 43),(R (R Z3237 u59 59) u61 61)⟩,⟨Z1002,Z1869,(R (R (R Z2615 u49 49) u52 52) u59 59),Z3491⟩,⟨Z1163,Z2019,Z2771,Z3719⟩⟩,⟨⟨⟨Z625,(R (R Z4035 u32 32) u96 96),Z625,Z625⟩,Z1500,Z2332,Z2900⟩,⟨⟨Z880,Z4120,Z880,Z880⟩,Z1746,Z2450,Z3301⟩,⟨(R Z1051 u69 69),(R u6 Z1909 6),Z2681,Z3550⟩,⟨(R (R Z1237 u9 9) u27 27),Z2054,Z2797,Z3761⟩⟩⟩,⟨⟨⟨⟨(R u70 Z277 70),Z3816,(R u70 Z277 70),(R u70 Z277 70)⟩,(R (R u91 (R (R Z1371 u75 75) u89 89) 91) u123 123),Z2156,Z2820⟩,⟨⟨(R u70 Z674 70),Z4058,(R u70 Z674 70),(R u70 Z674 70)⟩,Z1575,Z2358,Z3097⟩,⟨⟨(R u91 Z939 91),Z4149,(R u91 Z939 91),(R u91 Z939 91)⟩,(R (R Z1823 u44 44) u52 52),Z2487,Z3335⟩,⟨(R u70 Z1097 70),(R u70 Z1951 70),Z2704,Z3629⟩⟩,⟨⟨⟨Z440,Z3840,Z440,Z440⟩,Z1430,Z2263,Z2847⟩,⟨⟨(R (R (R Z790 u72 72) u76 76) u96 96),Z4089,(R (R (R Z790 u72 72) u76 76) u96 96),(R (R (R Z790 u72 72) u76 76) u96 96)⟩,(R u113 (R u65 Z1682 65) 113),Z2378,Z3200⟩,⟨⟨Z981,Z4165,Z981,Z981⟩,Z1846,(R (R Z2567 u52 52) u58 58),Z3388⟩,⟨(R u7 Z1130 7),(R u71 Z1993 71),Z2755,Z3675⟩⟩,⟨⟨⟨Z580,Z3877,Z580,Z580⟩,(R (R Z1476 u89 89) u125 125),Z2304,(R (R Z2885 u52 52) u64 64)⟩,⟨⟨Z849,Z4107,Z849,Z849⟩,Z1721,Z2412,Z3257⟩,⟨Z1019,Z1880,(R (R Z2620 u49 49) u59 59),Z3505⟩,⟨(R (R Z1189 u8 8) u32 32),Z2028,Z2781,Z3735⟩⟩,⟨⟨⟨Z633,Z4040,Z633,Z633⟩,Z1514,Z2336,Z2907⟩,⟨⟨Z889,Z4133,Z889,Z889⟩,(R u43 Z1751 43),(R (R Z2461 u44 44) u64 64),(R Z3312 u96 96)⟩,⟨Z1057,(R u6 Z1918 6),Z2685,Z3566⟩,⟨Z1277,(R Z2063 u72 72),Z2803,Z3776⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u65 Z32 65),Z3786,(R u65 Z32 65),(R u65 Z32 65)⟩,(R Z1294 u58 58),(R u57 (R u43 Z2078 43) 57),Z2808⟩,⟨⟨(R u6 Z647 6),Z4045,(R u6 Z647 6),(R u6 Z647 6)⟩,(R Z1528 u96 96),Z2342,(R u57 Z2928 57)⟩,⟨⟨Z898,Z4138,Z898,Z898⟩,(R Z1769 u3 3),Z2467,Z3317⟩,⟨(R u6 Z1069 6),(R u6 Z1925 6),Z2690,Z3591⟩⟩,⟨⟨⟨(R (R (R u7 (R (R Z298 u3 3) u5 5) 7) u8 8) u15 15),Z3824,(R (R (R u7 (R (R Z298 u3 3) u5 5) 7) u8 8) u15 15),(R (R (R u7 (R (R Z298 u3 3) u5 5) 7) u8 8) u15 15)⟩,(R u12 Z1389 12),(R (R Z2166 u105 105) u122 122),Z2830⟩,⟨⟨(R u71 Z714 71),(R (R Z4077 u32 32) u96 96),(R u71 Z714 71),(R u71 Z714 71)⟩,Z1640,Z2363,(R (R Z3102 u122 122) u123 123)⟩,⟨⟨Z953,Z4154,Z953,Z953⟩,Z1828,(R u121 (R u113 Z2525 113) 121),Z3359⟩,⟨Z1105,(R u7 Z1967 7),(R (R Z2726 u49 49) u61 61),Z3645⟩⟩,⟨⟨⟨(R (R Z468 u66 66) u76 76),Z3860,(R (R Z468 u66 66) u76 76),(R (R Z468 u66 66) u76 76)⟩,Z1440,(R (R Z2274 u76 76) u107 107),Z2855⟩,⟨⟨(R u1 Z804 1),(R (R Z4095 u32 32) u96 96),(R u1 Z804 1),(R u1 Z804 1)⟩,Z1696,Z2384,(R (R Z3209 u122 122) u125 125)⟩,⟨Z990,Z1851,(R u113 Z2577 113),Z3441⟩,⟨(R u71 Z1148 71),(R u71 Z2002 71),Z2762,Z3707⟩⟩,⟨⟨⟨Z610,Z3882,Z610,Z610⟩,Z1481,(R (R Z2325 u105 105) u125 125),Z2890⟩,⟨⟨Z863,Z4112,Z863,Z863⟩,Z1733,(R Z2429 u107 107),(R (R Z3263 u123 123) u125 125)⟩,⟨Z1034,Z1889,(R u113 Z2633 113),Z3512⟩,⟨(R (R Z1210 u72 72) u96 96),Z2040,Z2788,Z3746⟩⟩⟩,⟨⟨⟨⟨(R u12 Z161 12),Z3801,(R u12 Z161 12),(R u12 Z161 12)⟩,(R (R Z1317 u89 89) u122 122),Z2124,Z2812⟩,⟨⟨(R u6 Z653 6),(R (R Z4050 u32 32) u96 96),(R u6 Z653 6),(R u6 Z653 6)⟩,(R Z1533 u96 96),Z2348,(R (R (R (R Z3074 u52 52) u58 58) u59 59) u64 64)⟩,⟨⟨(R (R Z919 u3 3) u27 27),Z4142,(R (R Z919 u3 3) u27 27),(R (R Z919 u3 3) u27 27)⟩,(R (R Z1794 u67 67) u107 107),Z2473,Z3321⟩,⟨(R u6 Z1076 6),(R u70 Z1940 70),Z2694,Z3606⟩⟩,⟨⟨⟨(R (R u71 (R (R Z314 u67 67) u69 69) 71) u72 72),Z3828,(R (R u71 (R (R Z314 u67 67) u69 69) 71) u72 72),(R (R u71 (R (R Z314 u67 67) u69 69) 71) u72 72)⟩,(R u91 Z1403 91),(R u43 Z2181 43),Z2837⟩,⟨⟨(R u71 Z727 71),Z4082,(R u71 Z727 71),(R u71 Z727 71)⟩,(R u1 Z1653 1),Z2368,(R (R (R Z3179 u58 58) u61 61) u64 64)⟩,⟨⟨(R Z973 u52 52),Z4158,(R Z973 u52 52),(R Z973 u52 52)⟩,Z1836,(R u121 (R u113 Z2532 113) 121),Z3376⟩,⟨(R u7 Z1118 7),(R u7 Z1974 7),Z2736,Z3654⟩⟩,⟨⟨⟨(R u12 (R u11 Z529 11) 12),Z3864,(R u12 (R u11 Z529 11) 12),(R u12 (R u11 Z529 11) 12)⟩,(R Z1452 u61 61),Z2281,Z2859⟩,⟨⟨(R u65 Z824 65),(R (R Z4099 u32 32) u96 96),(R u65 Z824 65),(R u65 Z824 65)⟩,Z1705,(R u43 Z2393 43),(R (R (R Z3233 u59 59) u61 61) u64 64)⟩,⟨Z998,Z1860,Z2586,Z3470⟩,⟨(R u71 Z1155 71),Z2011,Z2767,Z3713⟩⟩,⟨⟨⟨Z618,Z3886,Z618,Z618⟩,Z1490,Z2329,Z2894⟩,⟨⟨Z873,Z4117,Z873,Z873⟩,(R Z1743 u66 66),(R Z2434 u107 107),Z3295⟩,⟨Z1041,(R Z1901 u69 69),Z2678,Z3524⟩,⟨(R u57 Z1223 57),Z2048,Z2793,Z3758⟩⟩⟩,⟨⟨⟨⟨(R u6 Z261 6),Z3810,(R u6 Z261 6),(R u6 Z261 6)⟩,(R Z1321 u122 122),(R (R Z2141 u44 44) u58 58),Z2817⟩,⟨⟨(R u70 Z668 70),Z4055,(R u70 Z668 70),(R u70 Z668 70)⟩,(R u91 Z1571 91),Z2354,(R (R (R (R Z3078 u44 44) u52 52) u58 58) u64 64)⟩,⟨⟨(R u91 Z929 91),Z4146,(R u91 Z929 91),(R u91 Z929 91)⟩,Z1800,Z2484,Z3328⟩,⟨(R u70 Z1091 70),(R u70 Z1947 70),Z2698,Z3613⟩⟩,⟨⟨⟨(R u12 Z433 12),Z3835,(R u12 Z433 12),(R u12 Z433 12)⟩,(R (R Z1427 u76 76) u96 96),(R (R (R u43 Z2191 43) u44 44) u59 59),Z2841⟩,⟨⟨(R u12 Z752 12),Z4086,(R u12 Z752 12),(R u12 Z752 12)⟩,(R u65 Z1673 65),Z2374,(R (R Z3183 u58 58) u61 61)⟩,⟨⟨Z978,Z4162,Z978,Z978⟩,Z1840,(R (R (R Z2563 u49 49) u52 52) u58 58),Z3384⟩,⟨(R u7 Z1126 7),Z1979,(R Z2750 u125 125),Z3663⟩⟩,⟨⟨⟨(R u12 (R u11 Z535 11) 12),Z3874,(R u12 (R u11 Z535 11) 12),(R u12 (R u11 Z535 11) 12)⟩,Z1457,(R Z2299 u61 61),(R (R Z2881 u52 52) u64 64)⟩,⟨⟨(R u113 (R u65 Z837 65) 113),Z4104,(R u113 (R u65 Z837 65) 113),(R u113 (R u65 Z837 65) 113)⟩,(R Z1716 u2 2),(R Z2406 u15 15),Z3245⟩,⟨Z1003,(R Z1874 u5 5),(R (R (R Z2616 u49 49) u52 52) u59 59),Z3495⟩,⟨Z1170,Z2022,Z2775,Z3721⟩⟩,⟨⟨⟨(R Z627 u69 69),Z4036,(R Z627 u69 69),(R Z627 u69 69)⟩,(R Z1502 u32 32),Z2333,Z2902⟩,⟨⟨Z882,Z4121,Z882,Z882⟩,Z1747,(R (R Z2456 u44 44) u64 64),Z3302⟩,⟨(R Z1053 u69 69),(R u6 Z1912 6),Z2682,Z3559⟩,⟨Z1269,(R Z2059 u72 72),Z2800,Z3762⟩⟩⟩,⟨⟨⟨⟨(R u70 Z278 70),Z3817,(R u70 Z278 70),(R u70 Z278 70)⟩,(R (R u91 (R (R Z1372 u75 75) u89 89) 91) u123 123),Z2158,Z2821⟩,⟨⟨(R u70 Z676 70),Z4059,(R u70 Z676 70),(R u70 Z676 70)⟩,Z1576,Z2359,Z3098⟩,⟨⟨(R u91 Z942 91),Z4150,(R u91 Z942 91),(R u91 Z942 91)⟩,(R (R Z1824 u44 44) u52 52),(R u121 (R u113 Z2516 113) 121),Z3337⟩,⟨(R u70 Z1099 70),Z1952,Z2710,Z3632⟩⟩,⟨⟨⟨(R (R Z446 u2 2) u9 9),Z3841,(R (R Z446 u2 2) u9 9),(R (R Z446 u2 2) u9 9)⟩,Z1431,Z2266,Z2849⟩,⟨⟨(R (R (R Z791 u72 72) u76 76) u96 96),(R (R Z4090 u32 32) u96 96),(R (R (R Z791 u72 72) u76 76) u96 96),(R (R (R Z791 u72 72) u76 76) u96 96)⟩,(R u113 (R u65 Z1685 65) 113),Z2379,(R (R Z3205 u122 122) u125 125)⟩,⟨⟨Z982,Z4166,Z982,Z982⟩,Z1847,(R u113 Z2568 113),Z3390⟩,⟨(R u71 Z1139 71),(R u71 Z1994 71),Z2758,Z3684⟩⟩,⟨⟨⟨Z590,Z3878,Z590,Z590⟩,(R (R Z1477 u89 89) u125 125),Z2306,Z2886⟩,⟨⟨Z854,Z4108,Z854,Z854⟩,Z1724,Z2416,(R (R Z3258 u123 123) u125 125)⟩,⟨Z1022,Z1881,(R u113 Z2621 113),Z3506⟩,⟨Z1190,(R Z2033 u8 8),Z2782,Z3737⟩⟩,⟨⟨⟨(R u6 Z635 6),Z4041,(R u6 Z635 6),(R u6 Z635 6)⟩,Z1516,Z2337,Z2908⟩,⟨⟨(R Z892 u66 66),Z4134,(R Z892 u66 66),(R Z892 u66 66)⟩,Z1752,Z2462,(R Z3313 u96 96)⟩,⟨(R u6 Z1060 6),(R u6 Z1920 6),Z2686,Z3568⟩,⟨Z1286,(R u57 (R u43 Z2067 43) 57),Z2804,Z3778⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p2474338 ok2474338)
