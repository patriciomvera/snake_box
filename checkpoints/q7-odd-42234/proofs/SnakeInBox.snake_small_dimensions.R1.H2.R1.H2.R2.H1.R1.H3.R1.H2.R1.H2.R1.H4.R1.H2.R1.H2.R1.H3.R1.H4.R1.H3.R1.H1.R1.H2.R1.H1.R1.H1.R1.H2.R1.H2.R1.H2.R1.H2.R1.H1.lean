import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H3_R1_H4_R1_H3_R1_H1_R1_H2_R1_H1_R1_H1_R1_H2_R1_H2_R1_H2_R1_H2_R1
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
private def s2223028 : Store4 := (node (node (node (node (node (node (lf 155653) (lf 69826438324271) (lf 155653) (lf 155653)) (node (lf 12013854883) (lf 3539291) (lf 12013854883) (lf 12013854883)) (lf 846779546229620890) (lf 5973401625)) (node (node (lf 1695889) (lf 16712007896) (lf 1695889) (lf 1695889)) (node (lf 92919941079177) (lf 57349) (lf 92919941079177) (lf 92919941079177)) (lf 6644392003) (lf 1004422578034032798)) (node (node (lf 100615582834835) (lf 3260687) (lf 100615582834835) (lf 100615582834835)) (node (lf 3154468903) (lf 2064391) (lf 3154468903) (lf 3154468903)) (lf 1044949476048404616) (lf 57731273252903)) (node (node (lf 6241361947) (lf 3424565) (lf 6241361947) (lf 6241361947)) (node (lf 1499191) (lf 131953610063926) (lf 1499191) (lf 1499191)) (lf 13893198023) (lf 109412288176133265261412394))) (node (node (node (lf 1089541) (lf 140203773485263) (lf 1089541) (lf 1089541)) (node (lf 125905424130211) (lf 3359079) (lf 125905424130211) (lf 125905424130211)) (lf 1564735) (lf 1558296054712582170)) (node (node (lf 1712273) (lf 139104060407996) (lf 1712273) (lf 1712273)) (node (lf 58827026571307) (lf 14227767301) (lf 58827026571307) (lf 58827026571307)) (lf 55531042086981) (lf 6913040483)) (node (node (lf 31337759301653) (lf 3473689) (lf 31337759301653) (lf 31337759301653)) (node (lf 16040583343) (lf 14630469649) (lf 16040583343) (lf 16040583343)) (lf 120410416455883) (lf 1071984270166999238)) (node (node (lf 14832345237) (lf 3350935) (lf 14832345237) (lf 14832345237)) (node (lf 855785096552530086) (lf 125358553464916) (lf 855785096552530086) (lf 855785096552530086)) (lf 14698586323) (lf 1062978719843958954))) (node (node (node (lf 1368199) (lf 62129722499121) (lf 1368199) (lf 1368199)) (node (lf 56628540203047) (lf 3342701) (lf 56628540203047) (lf 56628540203047)) (lf 105015911309471) (lf 999920078253801626)) (node (node (lf 12013756563) (lf 1056895) (lf 12013756563) (lf 12013756563)) (node (lf 129205167055019) (lf 2064389) (lf 129205167055019) (lf 129205167055019)) (lf 56630687883331) (lf 15772442819)) (node (node (lf 7969822190145161576596) (lf 3178789) (lf 7969822190145161576596) (lf 7969822190145161576596)) (node (lf 797232803100295312) (lf 92369177608216) (lf 797232803100295312) (lf 797232803100295312)) (lf 5167996997) (lf 128108608659625)) (node (node (lf 12819095707) (lf 3227975) (lf 12819095707) (lf 12819095707)) (node (lf 101717107875993) (lf 126458467762266) (lf 101717107875993) (lf 101717107875993)) (lf 12544308438262509764628) (lf 132507057873069))) (node (node (node (lf 1679505) (lf 1085497268139327664) (lf 1679505) (lf 1679505)) (node (lf 8486322021408760414342) (lf 3252619) (lf 8486322021408760414342) (lf 8486322021408760414342)) (lf 4228259873) (lf 139103053766813)) (node (node (lf 954846693886673028) (lf 3547567) (lf 954846693886673028) (lf 954846693886673028)) (node (lf 11879686315) (lf 14227767303) (lf 11879686315) (lf 11879686315)) (lf 15637995717) (lf 130307766132963)) (node (node (lf 120407194837147) (lf 3244331) (lf 120407194837147) (lf 120407194837147)) (node (lf 12282388627) (lf 117659019165736) (lf 12282388627) (lf 12282388627)) (lf 14832738501) (lf 16712016041)) (node (node (lf 88521156264080) (lf 3375445) (lf 88521156264080) (lf 88521156264080)) (node (lf 94905178124558541550600218) (lf 139653412798566) (lf 94905178124558541550600218) (lf 94905178124558541550600218)) (lf 188022394642454) (lf 9298240007368015970476)))) (node (node (node (node (lf 548899) (lf 132507192090855) (lf 548899) (lf 548899)) (node (lf 8338730055520019054755) (lf 3408225) (lf 8338730055520019054755) (lf 8338730055520019054755)) (lf 4094124077) (lf 119311441764505)) (node (node (lf 1433759) (lf 136904768684216) (lf 1433759) (lf 1433759)) (node (lf 128105521160359) (lf 139269) (lf 128105521160359) (lf 128105521160359)) (lf 14161584323) (lf 6241853521)) (node (node (lf 118209782161559) (lf 3424531) (lf 118209782161559) (lf 118209782161559)) (node (lf 7449468967) (lf 10200743953) (lf 7449468967) (lf 7449468967)) (lf 1663051) (lf 13208364209916567371846)) (node (node (lf 4093878293) (lf 3359031) (lf 4093878293) (lf 4093878293)) (node (lf 11437260579666835947558) (lf 116560715481146) (lf 11437260579666835947558) (lf 11437260579666835947558)) (lf 16040714439) (lf 131407546245323))) (node (node (node (lf 565253) (lf 9372026984762366017742) (lf 565253) (lf 565253)) (node (lf 1026913085091496068) (lf 3506535) (lf 1026913085091496068) (lf 1026913085091496068)) (lf 8523341883) (lf 1558312547386998810)) (node (node (lf 3422724115) (lf 14093889002893577404478) (lf 3422724115) (lf 3422724115)) (node (lf 58827831894059) (lf 14630469637) (lf 58827831894059) (lf 58827831894059)) (lf 14295802051) (lf 7181492323)) (node (node (lf 84628054252200188107210772) (lf 3195163) (lf 84628054252200188107210772) (lf 84628054252200188107210772)) (node (lf 62125695688749) (lf 15435874321) (lf 62125695688749) (lf 62125695688749)) (lf 129207314784459) (lf 1071983720075411622)) (node (node (lf 2214846491) (lf 3473729) (lf 2214846491) (lf 2214846491)) (node (lf 855784546461073558) (lf 16644735060) (lf 855784546461073558) (lf 855784546461073558)) (lf 14430134467) (lf 62129722712141))) (node (node (node (lf 9740061023700435124228) (lf 111225344864161882050265136) (lf 9740061023700435124228) (lf 9740061023700435124228)) (node (lf 96218610196643) (lf 3408241) (lf 96218610196643) (lf 96218610196643)) (lf 140200551833775) (lf 6241869909)) (node (node (lf 1677893651) (lf 3195139) (lf 1677893651) (lf 1677893651)) (node (lf 1053944579064430763) (lf 139271) (lf 1053944579064430763) (lf 1053944579064430763)) (lf 13893165251) (lf 59930162520133)) (node (node (lf 1269787) (lf 3162407) (lf 1269787) (lf 1269787)) (node (lf 1466419) (lf 117657945423896) (lf 1466419) (lf 1466419)) (lf 7315529805) (lf 16712016103)) (node (node (lf 14966841503) (lf 3195211) (lf 14966841503) (lf 14966841503)) (node (lf 101717040758936) (lf 16913219674) (lf 101717040758936) (lf 101717040758936)) (lf 121510330785941) (lf 139104127639757))) (node (node (node (lf 1417373) (lf 1007715) (lf 1417373) (lf 1417373)) (node (lf 26940786663461) (lf 3195259) (lf 26940786663461) (lf 26940786663461)) (lf 11806195463340117327904) (lf 995415378645057692)) (node (node (lf 30238247673875) (lf 3227913) (lf 30238247673875) (lf 30238247673875)) (node (lf 11879686309) (lf 14630469639) (lf 11879686309) (lf 11879686309)) (lf 15638143175) (lf 130307766132901)) (node (node (lf 102815008776339) (lf 3440941) (lf 102815008776339) (lf 102815008776339)) (node (lf 3825623077) (lf 128654135607336) (lf 3825623077) (lf 3825623077)) (lf 1695823) (lf 67627415085163)) (node (node (lf 6644080675) (lf 3490133) (lf 6644080675) (lf 6644080675)) (node (lf 105016045559979) (lf 139653681234026) (lf 105016045559979) (lf 105016045559979)) (lf 122610110882003) (lf 69826572574827)))) (node (node (node (node (lf 1597573) (lf 140203907735783) (lf 1597573) (lf 1597573)) (node (lf 3020202019) (lf 3514795) (lf 3020202019) (lf 3020202019)) (lf 499757) (lf 16711885013)) (node (node (lf 1187857) (lf 8255266907) (lf 1187857) (lf 1187857)) (node (lf 6789194545579406164104) (lf 10200743941) (lf 6789194545579406164104) (lf 6789194545579406164104)) (lf 15235342531) (lf 5973352481)) (node (node (lf 118209782210711) (lf 3277077) (lf 118209782210711) (lf 118209782210711)) (node (lf 11879702695) (lf 12214255633) (lf 11879702695) (lf 11879702695)) (lf 58829979623499) (lf 13208364209916567142438)) (node (node (lf 10805813403) (lf 3506487) (lf 10805813403) (lf 10805813403)) (node (lf 105015777091763) (lf 126456320278586) (lf 105015777091763) (lf 105015777091763)) (lf 7583965263) (lf 130307900137643))) (node (node (node (lf 1613957) (lf 9372026984762097385646) (lf 1613957) (lf 1613957)) (node (lf 30239321546787) (lf 3342697) (lf 30239321546787) (lf 30239321546787)) (lf 8523341871) (lf 121510733439179)) (node (node (lf 10109040946669330530323) (lf 1720444884832075838) (lf 10109040946669330530323) (lf 10109040946669330530323)) (node (lf 10994736881380318609451) (lf 15435874309) (lf 10994736881380318609451) (lf 10994736881380318609451)) (lf 14295867589) (lf 7181459491)) (node (node (lf 101715094462613) (lf 3490077) (lf 101715094462613) (lf 101715094462613)) (node (lf 3288703017) (lf 16107044881) (lf 3288703017) (lf 3288703017)) (lf 129207314768067) (lf 62129454243881)) (node (node (lf 4228112411) (lf 3391811) (lf 4228112411) (lf 4228112411)) (node (lf 3825655833) (lf 125358687682646) (lf 3825655833) (lf 3825655833)) (lf 8043744303020015894674) (lf 62129722662989))) (node (node (node (lf 368657) (lf 132507192107241) (lf 368657) (lf 368657)) (node (lf 127005338443943) (lf 3506545) (lf 127005338443943) (lf 127005338443943)) (lf 1144019321196298398) (lf 51133398294557)) (node (node (lf 5704458261) (lf 3260675) (lf 5704458261) (lf 5704458261)) (node (lf 3020251173) (lf 10200743943) (lf 3020251173) (lf 3020251173)) (lf 15503843527) (lf 57731139018789)) (node (node (lf 50029859659795) (lf 3375401) (lf 50029859659795) (lf 50029859659795)) (node (lf 417811) (lf 128653061865496) (lf 417811) (lf 417811)) (lf 100344827939109294114947140) (lf 16175145189)) (node (node (lf 2214846489) (lf 3391821) (lf 2214846489) (lf 2214846489)) (node (lf 1531963) (lf 131956697071716) (lf 1531963) (lf 1531963)) (lf 990910679573217476) (lf 132507057823917))) (node (node (node (lf 253969) (lf 1859795) (lf 253969) (lf 253969)) (node (lf 57727112224777) (lf 3416479) (lf 57727112224777) (lf 57727112224777)) (lf 11806492702015035408416) (lf 122610245099727)) (node (node (lf 47832447000599) (lf 3195149) (lf 47832447000599) (lf 47832447000599)) (node (lf 15906218149) (lf 15435874311) (lf 15906218149) (lf 15906218149)) (lf 15638077637) (lf 1062977070778040484)) (node (node (lf 837756402579759250) (lf 3440943) (lf 837756402579759250) (lf 837756402579759250)) (node (lf 3422855189) (lf 139649252048936) (lf 3422855189) (lf 3422855189)) (lf 5302214727) (lf 67627280850987)) (node (node (lf 3422904355) (lf 3424599) (lf 3422904355) (lf 3422904355)) (node (lf 103916399583387) (lf 2064632) (lf 103916399583387) (lf 103916399583387)) (lf 999917878962176198) (lf 62129856897103)))) (node (node (node (node (lf 1335443) (lf 140203907735727) (lf 1335443) (lf 1335443)) (node (lf 6778331173) (lf 3424613) (lf 6778331173) (lf 6778331173)) (lf 103916332482716) (lf 1117012018962530456)) (node (node (lf 663569) (lf 139104127525053) (lf 663569) (lf 663569)) (node (lf 8560118009301034123400) (lf 12214255621) (lf 8560118009301034123400) (lf 8560118009301034123400)) (lf 1613893) (lf 1585337443753263136)) (node (node (lf 7896026205551422750854) (lf 3277079) (lf 7896026205551422750854) (lf 7896026205551422750854)) (node (lf 12819226795) (lf 14227767313) (lf 12819226795) (lf 12819226795)) (lf 58829979607107) (lf 131407277777063)) (node (node (lf 10805813397) (lf 3440955) (lf 10805813397) (lf 10805813397)) (node (lf 105015777091735) (lf 16912957498) (lf 105015777091735) (lf 105015777091735)) (lf 16174948559) (lf 129207851638955))) (node (node (node (lf 319495) (lf 62129856946225) (lf 319495) (lf 319495)) (node (lf 56628540153895) (lf 3457387) (lf 56628540153895) (lf 56628540153895)) (lf 69823216705567) (lf 122610245001371)) (node (node (lf 14161191059) (lf 17114579134) (lf 14161191059) (lf 14161191059)) (node (lf 129204227498147) (lf 16107044869) (lf 129204227498147) (lf 129204227498147)) (lf 8412670172895966150788) (lf 15369789603)) (node (node (lf 119307280490633) (lf 3522847) (lf 119307280490633) (lf 119307280490633)) (node (lf 91882494582086001678942224) (lf 2064401) (lf 91882494582086001678942224) (lf 91882494582086001678942224)) (lf 1053962173263995074) (lf 1621357445551783976)) (node (node (lf 10805829783) (lf 3293509) (lf 10805829783) (lf 10805829783)) (node (lf 466985) (lf 16644751446) (lf 466985) (lf 466985)) (lf 12544308438262711230532) (lf 13429734148748914294828))) (node (node (node (lf 630829) (lf 1085498367919587504) (lf 630829) (lf 630829)) (node (lf 127005875298467) (lf 3424627) (lf 127005875298467) (lf 127005875298467)) (lf 4228358177) (lf 121510733455565)) (node (node (lf 117108257235091) (lf 3416479) (lf 117108257235091) (lf 117108257235091)) (node (lf 4094009381) (lf 12214255623) (lf 4094009381) (lf 4094009381)) (lf 127008023109831) (lf 107598382910851810972958756)) (node (node (lf 10404368998033204142098) (lf 3506473) (lf 10404368998033204142098) (lf 10404368998033204142098)) (node (lf 3959840803) (lf 139648178307096) (lf 3959840803) (lf 3959840803)) (lf 15906480331) (lf 15638241449)) (node (node (lf 270365) (lf 3211601) (lf 270365) (lf 270365)) (node (lf 34638576050203) (lf 128658296356966) (lf 34638576050203) (lf 34638576050203)) (lf 990910679573102740) (lf 139104127590573))) (node (node (node (lf 647215) (lf 7852564565) (lf 647215) (lf 647215)) (node (lf 89464347826474012186542088) (lf 3441023) (lf 89464347826474012186542088) (lf 89464347826474012186542088)) (lf 5033730115) (lf 140202699612319)) (node (node (lf 47832447049751) (lf 3326221) (lf 47832447049751) (lf 47832447049751)) (node (lf 3288719403) (lf 16107044871) (lf 3288719403) (lf 3288719403)) (lf 15637979273) (lf 1892455)) (node (node (lf 1286173) (lf 3260721) (lf 1286173) (lf 1286173)) (node (lf 11363716799950966112276) (lf 119858981978166) (lf 11363716799950966112276) (lf 11363716799950966112276)) (lf 14027448523) (lf 61030076604459)) (node (node (lf 11476967587) (lf 3359067) (lf 11476967587) (lf 11476967587)) (lf 102816351084699) (lf 999917328870719638) (lf 69826438324327))))) (node (node (node (node (node (lf 286725) (lf 69826438291535) (lf 286725) (lf 286725)) (node (lf 15235080355) (lf 3277149) (lf 15235080355) (lf 15235080355)) (lf 855786745484361882) (lf 5973385241)) (node (node (lf 1302663) (lf 16712007864) (lf 1302663) (lf 1302663)) (node (lf 128104447402149) (lf 1105925) (lf 128104447402149) (lf 128104447402149)) (lf 11880144576919061954627) (lf 1144036915530088606)) (node (node (lf 118207768879251) (lf 3293455) (lf 118207768879251) (lf 118207768879251)) (node (lf 4228243499) (lf 2064519) (lf 4228243499) (lf 4228243499)) (lf 1044953874094915720) (lf 61029808365639)) (node (node (lf 2214830101) (lf 3473717) (lf 2214830101) (lf 2214830101)) (node (lf 30239992635415) (lf 16644489270) (lf 30239992635415) (lf 30239992635415)) (lf 14966972619) (lf 109412288167125515646877738))) (node (node (node (lf 73733) (lf 140203773485231) (lf 73733) (lf 73733)) (node (lf 125905692565667) (lf 3408231) (lf 125905692565667) (lf 125905692565667)) (lf 4228341815) (lf 1558312547454246938)) (node (node (lf 1204243) (lf 139104060407996) (lf 1204243) (lf 1204243)) (node (lf 32438613270563) (lf 14228168788) (lf 32438613270563) (lf 32438613270563)) (lf 11953868503918561476612) (lf 7181475939)) (node (node (lf 48932092846103) (lf 3490073) (lf 48932092846103) (lf 48932092846103)) (node (lf 8781505959783715651750) (lf 14630920282) (lf 8781505959783715651750) (lf 8781505959783715651750)) (lf 129206509478091) (lf 1071984270166999206)) (node (node (lf 14832607389) (lf 3375425) (lf 14832607389) (lf 14832607389)) (node (lf 855785096552530070) (lf 126458065109076) (lf 855785096552530070) (lf 855785096552530070)) (lf 14295916739) (lf 1071985919098699946))) (node (node (node (lf 1630343) (lf 62129454063665) (lf 1630343) (lf 1630343)) (node (lf 88858040197222780681601030) (lf 3285391) (lf 88858040197222780681601030) (lf 88858040197222780681601030)) (lf 140200551866551) (lf 990912328639266970)) (node (node (lf 14161240211) (lf 1056881) (lf 14161240211) (lf 14161240211)) (node (lf 129205167022243) (lf 2064517) (lf 129205167022243) (lf 129205167022243)) (lf 56630687948871) (lf 15772442787)) (node (node (lf 7969822186296669536392) (lf 3227941) (lf 7969822186296669536392) (lf 7969822186296669536392)) (node (lf 1080961229026328720) (lf 100065759117336) (lf 1080961229026328720) (lf 1080961229026328720)) (lf 7315497035) (lf 136905372803303)) (node (node (lf 14966579355) (lf 3293511) (lf 14966579355) (lf 14966579355)) (node (lf 136901614297257) (lf 128657491050586) (lf 136901614297257) (lf 136901614297257)) (lf 119311307530437) (lf 139104127639781))) (node (node (node (lf 1286277) (lf 1007733) (lf 1286277) (lf 1286277)) (node (lf 8486322024707362447494) (lf 3449251) (lf 8486322024707362447494) (lf 8486322024707362447494)) (lf 8657559601) (lf 139103053717709)) (node (node (lf 954848892909928580) (lf 3383707) (lf 954848892909928580) (lf 954848892909928580)) (node (lf 11611234469) (lf 14228185172) (lf 11611234469) (lf 11611234469)) (lf 13356277897) (lf 128108474425541)) (node (node (lf 102814874558611) (lf 3260715) (lf 102814874558611) (lf 102814874558611)) (node (lf 12550824099) (lf 119858042454056) (lf 12550824099) (lf 12550824099)) (lf 15906480325) (lf 9150666052579048063144)) (node (node (lf 1335331) (lf 3391829) (lf 1335331) (lf 1335331)) (node (lf 94905178115550791936065562) (lf 131957099724906) (lf 94905178115550791936065562) (lf 94905178115550791936065562)) (lf 1540279456911376406) (lf 9298240007367613317292)))) (node (node (node (node (lf 9518817198302440767492) (lf 140203907735787) (lf 9518817198302440767492) (lf 9518817198302440767492)) (node (lf 1351717) (lf 3440993) (lf 1351717) (lf 1351717)) (lf 4094124061) (lf 16711885015)) (node (node (lf 1695903) (lf 8523833451) (lf 1695903) (lf 1695903)) (node (lf 101716705222821) (lf 1187845) (lf 101716705222821) (lf 101716705222821)) (lf 15235326147) (lf 8657805401)) (node (node (lf 100615985488019) (lf 3178773) (lf 100615985488019) (lf 100615985488019)) (node (lf 7449600047) (lf 10201735192) (lf 7449600047) (lf 7449600047)) (lf 43435877294147) (lf 13208364209916567371814)) (node (node (lf 6241361941) (lf 3408183) (lf 6241361941) (lf 6241361941)) (node (lf 11437260579666835947542) (lf 117660227125306) (lf 11437260579666835947542) (lf 11437260579666835947542)) (lf 16040845519) (lf 131407546245291))) (node (node (node (lf 1122437) (lf 9372026984762366017710) (lf 1122437) (lf 1122437)) (node (lf 1026915284114751620) (lf 3539303) (lf 1026915284114751620) (lf 1026915284114751620)) (lf 4228309039) (lf 122610379350227)) (node (node (lf 1812127763) (lf 1720445434923532350) (lf 1812127763) (lf 1812127763)) (node (lf 58827831861283) (lf 14630821978) (lf 58827831861283) (lf 58827831861283)) (lf 15369543875) (lf 6913024067)) (node (node (lf 84628054252196339615170568) (lf 3244315) (lf 84628054252196339615170568) (lf 84628054252196339615170568)) (node (lf 3288719401) (lf 15436226662) (lf 3288719401) (lf 3288719401)) (lf 120410416439491) (lf 1908841)) (node (node (lf 2214846487) (lf 3506497) (lf 2214846487) (lf 2214846487)) (node (lf 1515577) (lf 16913170516) (lf 1515577) (lf 1515577)) (lf 14430134419) (lf 62129722712109))) (node (node (node (lf 11342651529) (lf 111225898279995991998988336) (lf 11342651529) (lf 11342651529)) (node (lf 100616656707747) (lf 3441009) (lf 100616656707747) (lf 100616656707747)) (lf 140200551833759) (lf 6241869901)) (node (node (lf 1946329107) (lf 3219847) (lf 1946329107) (lf 1946329107)) (node (lf 1053944578930204834) (lf 1187847) (lf 1053944578930204834) (lf 1053944578930204834)) (lf 14430036163) (lf 59930162520101)) (node (node (lf 50029859676187) (lf 3211559) (lf 50029859676187) (lf 50029859676187)) (node (lf 450611) (lf 119856968712216) (lf 450611) (lf 450611)) (lf 6241755205) (lf 136904835915945)) (node (node (lf 8191210140627843104918) (lf 3244363) (lf 8191210140627843104918) (lf 8191210140627843104918)) (node (lf 136351858475176) (lf 139652607492186) (lf 136351858475176) (lf 136351858475176)) (lf 121510599237829) (lf 139104127639725))) (node (node (node (lf 1679517) (lf 1007667) (lf 1679517) (lf 1679517)) (node (lf 57727112241189) (lf 3219847) (lf 57727112241189) (lf 57727112241189)) (lf 11806492702015303909424) (lf 1135028616763703452)) (node (node (lf 47830433718291) (lf 3293449) (lf 47830433718291) (lf 47830433718291)) (node (lf 12685025453) (lf 14630838362) (lf 12685025453) (lf 12685025453)) (lf 14564253833) (lf 128108474179749)) (node (node (lf 120407194820755) (lf 3457325) (lf 120407194820755) (lf 120407194820755)) (node (lf 3825623061) (lf 131952670539816) (lf 3825623061) (lf 3825623061)) (lf 5436465227) (lf 61030211084363)) (node (node (lf 2886000675) (lf 3539285) (lf 2886000675) (lf 2886000675)) (node (lf 105016045559963) (lf 16644964464) (lf 105016045559963) (lf 105016045559963)) (lf 122609976631447) (lf 62129856929871)))) (node (node (node (node (lf 1204359) (lf 132507192058063) (lf 1204359) (lf 1204359)) (node (lf 6778298403) (lf 3539297) (lf 6778298403) (lf 6778298403)) (lf 499741) (lf 14564368537)) (node (node (lf 139273) (lf 8255266875) (lf 139273) (lf 139273)) (node (lf 8560118009301034123428) (lf 10201636888) (lf 8560118009301034123428) (lf 8560118009301034123428)) (lf 14161633475) (lf 1585337443753328720)) (node (node (lf 6715326495144419672198) (lf 3162391) (lf 6715326495144419672198) (lf 6715326495144419672198)) (node (lf 12819243183) (lf 12215001142) (lf 12819243183) (lf 12819243183)) (lf 50033081278531) (lf 13208364209366475784230)) (node (node (lf 10537361557) (lf 3522871) (lf 10537361557) (lf 10537361557)) (node (lf 101717107957927) (lf 128655343566906) (lf 101717107957927) (lf 101717107957927)) (lf 7583965261) (lf 131407411962059))) (node (node (node (lf 1105927) (lf 9372022478413690945710) (lf 1105927) (lf 1105927)) (node (lf 56627600613411) (lf 3359083) (lf 56627600613411) (lf 56627600613411)) (lf 8523341855) (lf 121510733439131)) (node (node (lf 10134659219) (lf 140203773386943) (lf 10134659219) (lf 10134659219)) (node (lf 102816082665643) (lf 15436128358) (lf 102816082665643) (lf 102816082665643)) (lf 15369609413) (lf 15504023779)) (node (node (lf 101715094462601) (lf 3522845) (lf 101715094462601) (lf 101715094462601)) (node (lf 62125695672361) (lf 16107315312) (lf 62125695672361) (lf 62125695672361)) (lf 981897982156300482) (lf 62129454227497)) (node (node (lf 4228112407) (lf 3424579) (lf 4228112407) (lf 4228112407)) (node (lf 3825655849) (lf 126458199326806) (lf 3825655849) (lf 3825655849)) (lf 1744981) (lf 62129722662957))) (node (node (node (lf 630801) (lf 132507192107217) (lf 630801) (lf 630801)) (node (lf 127005875314855) (lf 3539313) (lf 127005875314855) (lf 127005875314855)) (lf 1144019321196232862) (lf 6241820749)) (node (node (lf 5704491029) (lf 3293443) (lf 5704491029) (lf 5704491029)) (node (lf 7315234859) (lf 10201653272) (lf 7315234859) (lf 7315234859)) (lf 15503909063) (lf 59930162274341)) (node (node (lf 50031738740763) (lf 3408169) (lf 50031738740763) (lf 50031738740763)) (node (lf 3959873587) (lf 131951596797976) (lf 3959873587) (lf 3959873587)) (lf 14027432139) (lf 132506789388457)) (node (node (lf 270367) (lf 3440973) (lf 270367) (lf 270367)) (node (lf 34638710399019) (lf 16644866148) (lf 34638710399019) (lf 34638710399019)) (lf 990910679573217428) (lf 139104396091597))) (node (node (node (lf 385041) (lf 1859763) (lf 385041) (lf 385041)) (node (lf 57727649128457) (lf 3359103) (lf 57727649128457) (lf 57727649128457)) (lf 11806492700915523780640) (lf 140202699612375)) (node (node (lf 30238650327059) (lf 3244301) (lf 30238650327059) (lf 30238650327059)) (node (lf 15906349229) (lf 15436144742) (lf 15906349229) (lf 15906349229)) (lf 14027366537) (lf 1044961022799544484)) (node (node (lf 981871590655615122) (lf 3457327) (lf 981871590655615122) (lf 981871590655615122)) (node (lf 7852236837) (lf 102266795671606) (lf 7852236837) (lf 7852236837)) (lf 7449731147) (lf 59930564976683)) (node (node (lf 6644129827) (lf 3473751) (lf 6644129827) (lf 6644129827)) (node (lf 105015911276715) (lf 17047683198) (lf 105015911276715) (lf 105015911276715)) (lf 999917878962176150) (lf 62129856897071)))) (node (node (node (node (lf 1597587) (lf 140203773485287) (lf 1597587) (lf 1597587)) (node (lf 6778363941) (lf 3457381) (lf 6778363941) (lf 6778363941)) (lf 138551150198956) (lf 1794139)) (node (node (lf 1187977) (lf 16980476124) (lf 1187977) (lf 1187977)) (node (lf 8560118009301034107016) (lf 12214902838) (lf 8560118009301034107016) (lf 8560118009301034107016)) (lf 46734412128323) (lf 1585337443484827680)) (node (node (lf 1253401) (lf 3375385) (lf 1253401) (lf 1253401)) (node (lf 16040452267) (lf 14228267092) (lf 16040452267) (lf 16040452267)) (lf 12175256455500821782594) (lf 131407143526599)) (node (node (lf 12684894365) (lf 3506491) (lf 12684894365) (lf 12684894365)) (node (lf 101717107859607) (lf 139650460008506) (lf 101717107859607) (lf 101717107859607)) (lf 16174948557) (lf 1071986469458690250))) (node (node (node (lf 581639) (lf 62129856913457) (lf 581639) (lf 581639)) (node (lf 30239724199971) (lf 3506539) (lf 30239724199971) (lf 30239724199971)) (lf 69823216672799) (lf 120410684874907)) (node (node (lf 10403111059) (lf 140203706269886) (lf 10403111059) (lf 10403111059)) (node (lf 129205167038635) (lf 16107217008) (lf 129205167038635) (lf 129205167038635)) (lf 1630279) (lf 15772475619)) (node (node (lf 119309428007061) (lf 3391779) (lf 119309428007061) (lf 119309428007061)) (node (lf 132503030849709) (lf 2064529) (lf 132503030849709) (lf 132503030849709)) (lf 1053962173398212802) (lf 132506789404901)) (node (node (lf 12819112095) (lf 3342661) (lf 12819112095) (lf 12819112095)) (node (lf 466969) (lf 16913186902) (lf 466969) (lf 466969)) (lf 12544200349672429617172) (lf 132507057873125))) (node (node (node (lf 9887797121271134814212) (lf 8892402629997261095088) (lf 9887797121271134814212) (lf 9887797121271134814212)) (node (lf 127005875364007) (lf 3473779) (lf 127005875364007) (lf 127005875364007)) (lf 8657559613) (lf 139103053766869)) (node (node (lf 117108525670547) (lf 3449251) (lf 117108525670547) (lf 117108525670547)) (node (lf 7315234853) (lf 12214919222) (lf 7315234853) (lf 7315234853)) (lf 8486466157489704943750) (lf 107598678058756990325784612)) (node (node (lf 10404369013426501156891) (lf 3522857) (lf 10404369013426501156891) (lf 10404369013426501156891)) (node (lf 3959840787) (lf 100066832859176) (lf 3959840787) (lf 3959840787)) (lf 14027432133) (lf 16712081641)) (node (node (lf 270361) (lf 3244369) (lf 270361) (lf 270361)) (node (lf 94902964506261946789871642) (lf 131956831289446) (lf 94902964506261946789871642) (lf 94902964506261946789871642)) (lf 1761367) (lf 9298240007368016167116))) (node (node (node (lf 9961593105864873607174) (lf 958565) (lf 9961593105864873607174) (lf 9961593105864873607174)) (node (lf 89464347826477860678582280) (lf 3473791) (lf 89464347826477860678582280) (lf 89464347826477860678582280)) (lf 6644342851) (lf 140202699579599)) (node (node (lf 84022336846697872777953286) (lf 3162383) (lf 84022336846697872777953286) (lf 84022336846697872777953286)) (node (lf 3288719399) (lf 16107233392) (lf 3288719399) (lf 3288719399)) (lf 14564335753) (lf 57731273482311)) (node (node (lf 2214830107) (lf 3309873) (lf 2214830107) (lf 2214830107)) (node (lf 11363716797751540088852) (lf 125356540198966) (lf 11363716797751540088852) (lf 11363716797751540088852)) (lf 14027448519) (lf 109412288176133265261609034)) (node (node (lf 12013838499) (lf 3391835) (lf 12013838499) (lf 12013838499)) (lf 855787295844221098) (lf 1777753) (lf 61030076833871))))) (node (node (node (node (node (lf 286739) (lf 69826438291503) (lf 286739) (lf 286739)) (node (lf 12013887651) (lf 3318163) (lf 12013887651) (lf 12013887651)) (lf 1548349) (lf 14564384981)) (node (node (lf 1433735) (lf 16711876792) (lf 1433735) (lf 1433735)) (node (lf 97318121824393) (lf 1089543) (lf 97318121824393) (lf 97318121824393)) (lf 13356277955) (lf 1144036915530023070)) (node (node (lf 100615985504407) (lf 3326223) (lf 100615985504407) (lf 100615985504407)) (node (lf 7449468971) (lf 17046683655) (lf 7449468971) (lf 7449468971)) (lf 1044953874766020744) (lf 61029808365607)) (node (node (lf 4093911069) (lf 3506485) (lf 4093911069) (lf 4093911069)) (node (lf 34638307581975) (lf 16912924726) (lf 34638307581975) (lf 34638307581975)) (lf 16040714443) (lf 109412288176132714901618730))) (node (node (node (lf 172037) (lf 140203773452495) (lf 172037) (lf 172037)) (node (lf 125905692598437) (lf 3424615) (lf 125905692598437) (lf 125905692598437)) (lf 4228341807) (lf 12765696388745191309338)) (node (node (lf 1543675923) (lf 2089087) (lf 1543675923) (lf 1543675923)) (node (lf 58827831877675) (lf 14362001413) (lf 58827831877675) (lf 58827831877675)) (lf 11953940561512599404548) (lf 6778806339)) (node (node (lf 48929945329673) (lf 3522841) (lf 48929945329673) (lf 48929945329673)) (node (lf 1450033) (lf 15301640209) (lf 1450033) (lf 1450033)) (lf 120410282221763) (lf 1044962122311188646)) (node (node (lf 8117414157133615939732) (lf 3408193) (lf 8117414157133615939732) (lf 8117414157133615939732)) (node (lf 828762948696850582) (lf 128657088397396) (lf 828762948696850582) (lf 828762948696850582)) (lf 14295916691) (lf 1941613))) (node (node (node (lf 1122313) (lf 111225898279995991999184976) (lf 1122313) (lf 1122313)) (node (lf 88859811084653856798556166) (lf 3342703) (lf 88859811084653856798556166) (lf 88859811084653856798556166)) (lf 140200551866543) (lf 999919527894007962)) (node (node (lf 7748434236364146507923) (lf 3162371) (lf 7748434236364146507923) (lf 7748434236364146507923)) (node (lf 837765199746654370) (lf 17046683653) (lf 837765199746654370) (lf 837765199746654370)) (lf 12027664488512300269574) (lf 8634112179769926238370)) (node (node (lf 7969822190145161576584) (lf 3309861) (lf 7969822190145161576584) (lf 7969822190145161576584)) (node (lf 1080961229026295952) (lf 102264782405656) (lf 1080961229026295952) (lf 1080961229026295952)) (lf 5436448837) (lf 16175145191)) (node (node (lf 12819095703) (lf 3342663) (lf 12819095703) (lf 12819095703)) (node (lf 136901614297241) (lf 131956025983066) (lf 136901614297241) (lf 136901614297241)) (lf 119311307530389) (lf 130307900350669))) (node (node (node (lf 1417349) (lf 958563) (lf 1417349) (lf 1417349)) (node (lf 8486322024707295297670) (lf 3162491) (lf 8486322024707295297670) (lf 8486322024707295297670)) (lf 8657559585) (lf 139103053717661)) (node (node (lf 954848893111279748) (lf 3178761) (lf 954848893111279748) (lf 954848893111279748)) (node (lf 12684992683) (lf 14362001415) (lf 12684992683) (lf 12684992683)) (lf 14564335815) (lf 130307497681093)) (node (node (lf 120407060603027) (lf 3309867) (lf 120407060603027) (lf 120407060603027)) (node (lf 12550824083) (lf 125355600674856) (lf 12550824083) (lf 12550824083)) (lf 15906611405) (lf 1925227)) (node (node (lf 2617548835) (lf 3424597) (lf 2617548835) (lf 2617548835)) (node (lf 94905178124557991190806554) (lf 16644915306) (lf 94905178124557991190806554) (lf 94905178124557991190806554)) (lf 1540279456911376406) (lf 1957999)))) (node (node (node (node (lf 1204357) (lf 132507192090831) (lf 1204357) (lf 1204357)) (node (lf 2751766563) (lf 3473761) (lf 2751766563) (lf 2751766563)) (lf 4094124077) (lf 14564384921)) (node (node (lf 1695919) (lf 8523833435) (lf 1695919) (lf 1695919)) (node (lf 128105521160357) (lf 1089553) (lf 128105521160357) (lf 128105521160357)) (lf 13624729795) (lf 6241853473)) (node (node (lf 118208171532435) (lf 3195157) (lf 118208171532435) (lf 118208171532435)) (node (lf 91277957943850287122169894) (lf 11274616849) (lf 91277957943850287122169894) (lf 91277957943850287122169894)) (lf 50032947060803) (lf 108202919607636519910162470)) (node (node (lf 6241624093) (lf 3424567) (lf 6241624093) (lf 6241624093)) (node (lf 11437233557518980268054) (lf 119859250413626) (lf 11437233557518980268054) (lf 11437233557518980268054)) (lf 8781650092566125297862) (lf 130307900334283))) (node (node (node (lf 1220741) (lf 8855513644349823500462) (lf 1220741) (lf 1220741)) (node (lf 1026915284316102788) (lf 3211625) (lf 1026915284316102788) (lf 1026915284316102788)) (lf 4228309023) (lf 122610379350219)) (node (node (lf 3422740499) (lf 14093889002893577404478) (lf 3422740499) (lf 3422740499)) (node (lf 10994520702001000833058) (lf 15301640197) (lf 10994520702001000833058) (lf 10994520702001000833058)) (lf 125907840311491) (lf 6913024035)) (node (node (lf 84628054252200188107210760) (lf 3277083) (lf 84628054252200188107210760) (lf 84628054252200188107210760)) (node (lf 62125695688745) (lf 15704342545) (lf 62125695688745) (lf 62125695688745)) (lf 129206509461699) (lf 62129454243941)) (node (node (lf 4228128799) (lf 3522881) (lf 4228128799) (lf 4228128799)) (node (lf 466999) (lf 139652204838996) (lf 466999) (lf 466999)) (lf 14698569923) (lf 59930565189709))) (node (node (node (lf 6198790635083801870468) (lf 111225898279995991730552880) (lf 6198790635083801870468) (lf 6198790635083801870468)) (node (lf 127004935774371) (lf 3457393) (lf 127004935774371) (lf 127004935774371)) (lf 860289795624386718) (lf 6241869853)) (node (node (lf 5704425491) (lf 3227907) (lf 5704425491) (lf 5704425491)) (node (lf 1417261) (lf 1105937) (lf 1417261) (lf 1417261)) (lf 15503777987) (lf 55531981545509)) (node (node (lf 50029725442067) (lf 3227943) (lf 50029725442067) (lf 50029725442067)) (node (lf 483379) (lf 125354526933016) (lf 483379) (lf 483379)) (lf 7315497029) (lf 15638257833)) (node (node (lf 1318945) (lf 3260747) (lf 1318945) (lf 1318945)) (node (lf 136351858475160) (lf 126459138850916) (lf 136351858475160) (lf 136351858475160)) (lf 121510599237781) (lf 139104396091621))) (node (node (node (lf 1679533) (lf 811059) (lf 1679533) (lf 1679533)) (node (lf 57727649128487) (lf 3277179) (lf 57727649128487) (lf 57727649128487)) (lf 11806492702015303909408) (lf 1135028616763637916)) (node (node (lf 30238650343447) (lf 3326217) (lf 30238650343447) (lf 30238650343447)) (node (lf 15906250925) (lf 15301640199) (lf 15906250925) (lf 15906250925)) (lf 15637995657) (lf 130307497435301)) (node (node (lf 120409073901723) (lf 3522861) (lf 120409073901723) (lf 120409073901723)) (node (lf 4094058533) (lf 16644374568) (lf 4094058533) (lf 4094058533)) (lf 5436465223) (lf 61030211084331)) (node (node (lf 3422871587) (lf 3359063) (lf 3422871587) (lf 3422871587)) (node (lf 103916399648939) (lf 16913399920) (lf 103916399648939) (lf 103916399648939)) (lf 118211661586583) (lf 62129856929839)))) (node (node (node (node (lf 1335431) (lf 132507192058031) (lf 1335431) (lf 1335431)) (node (lf 3020234789) (lf 3375461) (lf 3020234789) (lf 3020234789)) (lf 139100906021037) (lf 136903762026649)) (node (node (lf 270353) (lf 8255135803) (lf 270353) (lf 270353)) (node (lf 8560081976655523119240) (lf 11274616837) (lf 8560081976655523119240) (lf 8560081976655523119240)) (lf 15235375299) (lf 1585317652275527712)) (node (node (lf 7895918115861830975622) (lf 3211543) (lf 7895918115861830975622) (lf 7895918115861830975622)) (node (lf 16040468655) (lf 12482723857) (lf 16040468655) (lf 16040468655)) (lf 58829174300739) (lf 128108608643271)) (node (node (lf 12684861595) (lf 3359035) (lf 12684861595) (lf 12684861595)) (node (lf 101717107957911) (lf 131953878499386) (lf 101717107957911) (lf 101717107957911)) (lf 12396716465226540220432) (lf 131407411962027))) (node (node (node (lf 73735) (lf 1974385) (lf 73735) (lf 73735)) (node (lf 30239724216359) (lf 3391851) (lf 30239724216359) (lf 30239724216359)) (lf 69823216705591) (lf 121510733373595)) (node (node (lf 10403094675) (lf 17114710238) (lf 10403094675) (lf 10403094675)) (node (lf 129204361732267) (lf 15704342533) (lf 129204361732267) (lf 129204361732267)) (lf 15369674949) (lf 15772459235)) (node (node (lf 119309428007063) (lf 3408159) (lf 119309428007063) (lf 119309428007063)) (node (lf 7583703085) (lf 2031633) (lf 7583703085) (lf 7583703085)) (lf 1053955576194228418) (lf 1621353597059760168)) (node (node (lf 10551816850933027127318) (lf 3178821) (lf 10551816850933027127318) (lf 10551816850933027127318)) (node (lf 3825655833) (lf 128657222615126) (lf 3825655833) (lf 3825655833)) (lf 48933972254741) (lf 13429734148749316948012))) (node (node (node (lf 237573) (lf 132507192107185) (lf 237573) (lf 237573)) (node (lf 100617059360931) (lf 3359091) (lf 100617059360931) (lf 100617059360931)) (lf 1144019320927797406) (lf 6241820701)) (node (node (lf 83418980732527781374738436) (lf 3326211) (lf 83418980732527781374738436) (lf 83418980732527781374738436)) (node (lf 3288703013) (lf 11274616839) (lf 3288703013) (lf 3288703013)) (lf 127007486173379) (lf 107598678076773038304280644)) (node (node (lf 50031738707987) (lf 3424553) (lf 50031738707987) (lf 50031738707987)) (node (lf 3691405347) (lf 16644243480) (lf 3691405347) (lf 3691405347)) (lf 13758980293) (lf 16712016101)) (node (node (lf 2214830105) (lf 3440975) (lf 2214830105) (lf 2214830105)) (node (lf 34638710399003) (lf 16913301604) (lf 34638710399003) (lf 34638710399003)) (lf 972894631594852500) (lf 139104396091565))) (node (node (node (lf 647185) (lf 1728691) (lf 647185) (lf 647185)) (node (lf 89462576903014139050622984) (lf 3383707) (lf 89462576903014139050622984) (lf 89462576903014139050622984)) (lf 1597507) (lf 122610245099679)) (node (node (lf 47830836371475) (lf 3260685) (lf 47830836371475) (lf 47830836371475)) (node (lf 8707709976289488486564) (lf 15704342535) (lf 8707709976289488486564) (lf 8707709976289488486564)) (lf 15638143173) (lf 1062975421309026468)) (node (node (lf 981886983818403986) (lf 3522863) (lf 981886983818403986) (lf 981886983818403986)) (node (lf 11363464596172407341076) (lf 116560447045686) (lf 11363464596172407341076) (lf 11363464596172407341076)) (lf 7449731143) (lf 61030076801099)) (node (node (lf 87650737709102135901454371) (lf 3490135) (lf 87650737709102135901454371) (lf 87650737709102135901454371)) (node (lf 105015911276699) (lf 17047715966) (lf 105015911276699) (lf 105015911276699)) (lf 972895731106496662) (lf 69826572574799)))) (node (node (node (node (lf 1597603) (lf 131407411994831) (lf 1597603) (lf 1597603)) (node (lf 88255274378863047984037892) (lf 3506533) (lf 88255274378863047984037892) (lf 88255274378863047984037892)) (lf 138551150198940) (lf 51133398212635)) (node (node (lf 1319057) (lf 16980476092) (lf 1319057) (lf 1319057)) (node (lf 1400875) (lf 12482723845) (lf 1400875) (lf 1400875)) (lf 55530505150531) (lf 12987084339227268874272)) (node (node (lf 18143619768341) (lf 3408153) (lf 18143619768341) (lf 18143619768341)) (node (lf 12819226791) (lf 14362001425) (lf 12819226791) (lf 12819226791)) (lf 12175328513094859710530) (lf 127008828350631)) (node (node (lf 14832378013) (lf 3522875) (lf 14832378013) (lf 14832378013)) (node (lf 105015642841239) (lf 117661971955796) (lf 105015642841239) (lf 105015642841239)) (lf 1080978823360118928) (lf 1071986469458690218))) (node (node (node (lf 1122439) (lf 62129856716849) (lf 1122439) (lf 1122439)) (node (lf 56628003266595) (lf 3539307) (lf 56628003266595) (lf 56628003266595)) (lf 96114251522628260181950494) (lf 999920078253867210)) (node (node (lf 12013723795) (lf 8658083953) (lf 12013723795) (lf 12013723795)) (node (lf 102816082649251) (lf 2031621) (lf 102816082649251) (lf 102816082649251)) (lf 47834057990211) (lf 15504007363)) (node (node (lf 6789122479188201341064) (lf 3457315) (lf 6789122479188201341064) (lf 6789122479188201341064)) (node (lf 132503030849705) (lf 17046683665) (lf 132503030849705) (lf 132503030849705)) (lf 1679437) (lf 136904835916005)) (node (node (lf 14966595743) (lf 3162439) (lf 14966595743) (lf 14966595743)) (node (lf 3825541145) (lf 139652339056726) (lf 3825541145) (lf 3825541145)) (lf 12544308438262711230484) (lf 139104396091627))) (node (node (node (lf 1286289) (lf 1085498367919390896) (lf 1286289) (lf 1286289)) (node (lf 6715398561535624495238) (lf 3506547) (lf 6715398561535624495238) (lf 6715398561535624495238)) (lf 4228325425) (lf 121510733455517)) (node (node (lf 117108525703317) (lf 3482023) (lf 117108525703317) (lf 117108525703317)) (node (lf 7315365933) (lf 12482723847) (lf 7315365933) (lf 7315365933)) (lf 14027382981) (lf 107598678076771388835266596)) (node (node (lf 87421711769747) (lf 3162411) (lf 87421711769747) (lf 87421711769747)) (node (lf 12550856883) (lf 102265856147496) (lf 12550856883) (lf 12550856883)) (lf 14832771277) (lf 136905372803241)) (node (node (lf 88521290514576) (lf 3260753) (lf 88521290514576) (lf 88521290514576)) (node (lf 94905178124558541550665770) (lf 16644882534) (lf 94905178124558541550665770) (lf 94905178124558541550665770)) (lf 188022394642502) (lf 9298240007368016167084))) (node (node (node (lf 1302673) (lf 958549) (lf 1302673) (lf 1302673)) (node (lf 89464347826477860678565896) (lf 3506559) (lf 89464347826477860678565896) (lf 89464347826477860678565896)) (lf 5033746499) (lf 140202699579551)) (node (node (lf 84023517438318590189256710) (lf 3211535) (lf 84023517438318590189256710) (lf 84023517438318590189256710)) (node (lf 4228259887) (lf 2031623) (lf 4228259887) (lf 4228259887)) (lf 1044953874766020804) (lf 57731273482279)) (node (node (lf 1946378261) (lf 3375413) (lf 1946378261) (lf 1946378261)) (node (lf 11363716799950563344404) (lf 126456051843126) (lf 11363716799950563344404) (lf 11363716799950563344404)) (lf 14966989007) (lf 109412288176133265261609002)) (node (node (lf 15235063971) (lf 3440987) (lf 15235063971) (lf 15235063971)) (lf 855787295844221082) (lf 5973401685) (lf 61030076833839))))) (node (node (node (node (node (lf 548883) (lf 110621361574202983892762670) (lf 548883) (lf 548883)) (node (lf 15235113123) (lf 3375457) (lf 15235113123) (lf 15235113123)) (lf 499771) (lf 136903762043093)) (node (node (lf 1695879) (lf 136904768684216) (lf 1695879) (lf 1695879)) (node (lf 101716168335497) (lf 1106053) (lf 101716168335497) (lf 101716168335497)) (lf 13624713411) (lf 1144036915261587614)) (node (node (lf 118208171548823) (lf 3391763) (lf 118208171548823) (lf 118208171548823)) (node (lf 4228243495) (lf 17046757502) (lf 4228243495) (lf 4228243495)) (lf 1044953874766004360) (lf 61029808136231)) (node (node (lf 6241394717) (lf 3522869) (lf 6241394717) (lf 6241394717)) (node (lf 93694038668630720082395158) (lf 139650191573046) (lf 93694038668630720082395158) (lf 93694038668630720082395158)) (lf 14966972615) (lf 131407546245347))) (node (node (node (lf 303109) (lf 140203773452463) (lf 303109) (lf 303109)) (node (lf 774711505958748292) (lf 3457383) (lf 774711505958748292) (lf 774711505958748292)) (lf 4228341791) (lf 12765696388745191309338)) (node (node (lf 1812111379) (lf 1720445434923532398) (lf 1812111379) (lf 1812111379)) (node (lf 58827026554915) (lf 14362386518) (lf 58827026554915) (lf 58827026554915)) (lf 13758931139) (lf 6778806307)) (node (node (lf 48930482233353) (lf 3162395) (lf 48930482233353) (lf 48930482233353)) (node (lf 26941189365801) (lf 15302008932) (lf 26941189365801) (lf 26941189365801)) (lf 129206375243971) (lf 1071984270166769830)) (node (node (lf 1302559) (lf 3440961) (lf 1302559) (lf 1302559)) (node (lf 855785096552431766) (lf 131955623329876) (lf 855785096552431766) (lf 855785096552431766)) (lf 14698602707) (lf 62129722712165))) (node (node (node (lf 9739988966106397196292) (lf 111225898279995991999184944) (lf 9739988966106397196292) (lf 9739988966106397196292)) (node (lf 88859811120685952352403462) (lf 3375473) (lf 88859811120685952352403462) (lf 88859811120685952352403462)) (lf 140200551866527) (lf 1810525)) (node (node (lf 1220629) (lf 3187075) (lf 1220629) (lf 1220629)) (node (lf 1053937981860438178) (lf 17046741118) (lf 1053937981860438178) (lf 1053937981860438178)) (lf 12027736546106338197510) (lf 1876069)) (node (node (lf 7969822190145161560200) (lf 3326245) (lf 7969822190145161560200) (lf 7969822190145161560200)) (node (lf 1080961228892078224) (lf 116558433779736) (lf 1080961228892078224) (lf 1080961228892078224)) (lf 6241787981) (lf 132506789404841)) (node (node (lf 14966579351) (lf 3162443) (lf 14966579351) (lf 14966579351)) (node (lf 136901614182553) (lf 16644784218) (lf 136901614182553) (lf 136901614182553)) (lf 121510330785989) (lf 130307900350637))) (node (node (node (lf 1679493) (lf 958515) (lf 1679493) (lf 1679493)) (node (lf 1384489) (lf 3187075) (lf 1384489) (lf 1384489)) (lf 4094042145) (lf 1135028616763703500)) (node (node (lf 1237015) (lf 3211529) (lf 1237015) (lf 1237015)) (node (lf 15906218155) (lf 14362402902) (lf 15906218155) (lf 15906218155)) (lf 14027382921) (lf 130307766132933)) (node (node (lf 120409073885339) (lf 3391789) (lf 120409073885339) (lf 120409073885339)) (node (lf 837769598262853778) (lf 126455112319016) (lf 837769598262853778) (lf 837769598262853778)) (lf 8707854109071898132676) (lf 61030211084387)) (node (node (lf 2885984291) (lf 3473749) (lf 2885984291) (lf 2885984291)) (node (lf 105016045559987) (lf 16913350762) (lf 105016045559987) (lf 105016045559987)) (lf 188022327394326) (lf 62129856929895)))) (node (node (node (node (lf 1335429) (lf 132507192090799) (lf 1335429) (lf 1335429)) (node (lf 55528088969251) (lf 3490145) (lf 55528088969251) (lf 55528088969251)) (lf 4094124061) (lf 136903762043033)) (node (node (lf 927837191354318982) (lf 8523833403) (lf 927837191354318982) (lf 927837191354318982)) (node (lf 101716705222793) (lf 1187973) (lf 101716705222793) (lf 101716705222793)) (lf 14161600707) (lf 6241787937)) (node (node (lf 118209782145171) (lf 3227925) (lf 118209782145171) (lf 118209782145171)) (node (lf 11879702699) (lf 11275477032) (lf 11879702699) (lf 11879702699)) (lf 58829040083011) (lf 13208337187768711561254)) (node (node (lf 85837127663781805736280084) (lf 3473719) (lf 85837127663781805736280084) (lf 85837127663781805736280084)) (node (lf 11437260579666835849238) (lf 125356808634426) (lf 11437260579666835849238) (lf 11437260579666835849238)) (lf 1712209) (lf 130307900334251))) (node (node (node (lf 1351813) (lf 9372026984762365821102) (lf 1351813) (lf 1351813)) (node (lf 1368103) (lf 3309929) (lf 1368103) (lf 1368103)) (lf 8523341879) (lf 122610379350171)) (node (node (lf 3422773267) (lf 1720445434923434046) (lf 3422773267) (lf 3422773267)) (node (lf 10994736874783114616866) (lf 15301910628) (lf 10994736874783114616866) (lf 10994736874783114616866)) (lf 125908377182403) (lf 7181459523)) (node (node (lf 84628054252200188107194376) (lf 3440925) (lf 84628054252200188107194376) (lf 84628054252200188107194376)) (node (lf 7583703087) (lf 15704662122) (lf 7583703087) (lf 7583703087)) (lf 129207314800843) (lf 57731273498665)) (node (node (lf 2080595991) (lf 3547567) (lf 2080595991) (lf 2080595991)) (node (lf 3825655849) (lf 119861129461846) (lf 3825655849) (lf 3825655849)) (lf 14698569875) (lf 59930565189677))) (node (node (node (lf 237585) (lf 111225898279994892218925104) (lf 237585) (lf 237585)) (node (lf 100617059377319) (lf 3482023) (lf 100617059377319) (lf 100617059377319)) (lf 1144019321196298414) (lf 51133398294605)) (node (node (lf 1946361877) (lf 3252619) (lf 1946361877) (lf 1946361877)) (node (lf 3288703019) (lf 1187975) (lf 3288703019) (lf 3288703019)) (lf 14430101703) (lf 59930430971973)) (node (node (lf 50031738724379) (lf 3309863) (lf 50031738724379) (lf 50031738724379)) (node (lf 417827) (lf 126454038577176) (lf 417827) (lf 417827)) (lf 7315628109) (lf 136905372803301)) (node (node (lf 2214846489) (lf 3342667) (lf 2214846489) (lf 2214846489)) (node (lf 136351858360472) (lf 128658162139236) (lf 136351858360472) (lf 136351858360472)) (lf 121510330671253) (lf 132507057823949))) (node (node (node (lf 918828892453732484) (lf 1666398940121808946) (lf 918828892453732484) (lf 918828892453732484)) (node (lf 57727649128485) (lf 3342715) (lf 57727649128485) (lf 57727649128485)) (lf 11806492702015303843872) (lf 1135028616360984732)) (node (node (lf 47830836387863) (lf 3178765) (lf 47830836387863) (lf 47830836387863)) (node (lf 12684992677) (lf 15301927012) (lf 12684992677) (lf 12684992677)) (lf 14564335813) (lf 1062977070778040516)) (node (node (lf 120409073868947) (lf 3408175) (lf 120409073868947) (lf 120409073868947)) (node (lf 4094058517) (lf 16912810024) (lf 4094058517) (lf 4094058517)) (lf 7449747535) (lf 59930565173323)) (node (node (lf 6644097059) (lf 3408215) (lf 6644097059) (lf 6644097059)) (node (lf 103916399648923) (lf 139654083887216) (lf 103916399648923) (lf 103916399648923)) (lf 122609976533143) (lf 69826572574823)))) (node (node (node (node (lf 1597575) (lf 140203907735759) (lf 1597575) (lf 1597575)) (node (lf 55528357437477) (lf 3391845) (lf 55528357437477) (lf 55528357437477)) (lf 139100906021021) (lf 16711884953)) (node (node (lf 401425) (lf 13946306040904549089338) (lf 401425) (lf 401425)) (node (lf 8560118005452542083208) (lf 11275378728) (lf 8560118005452542083208) (lf 8560118005452542083208)) (lf 8338874188302428700867) (lf 1585337443753328672)) (node (node (lf 7896026202252887867526) (lf 3227927) (lf 7896026202252887867526) (lf 7896026202252887867526)) (node (lf 11745452199) (lf 12483436602) (lf 11745452199) (lf 11745452199)) (lf 58829979639883) (lf 131407277777095)) (node (node (lf 14832345243) (lf 3391803) (lf 14832345243) (lf 14832345243)) (node (lf 105015777091751) (lf 16644522042) (lf 105015777091751) (lf 105015777091751)) (lf 14027448525) (lf 131407411765419))) (node (node (node (lf 188423) (lf 62129856946257) (lf 188423) (lf 188423)) (node (lf 56628003282983) (lf 3441003) (lf 56628003282983) (lf 56628003282983)) (lf 69823216705583) (lf 122610245066907)) (node (node (lf 12013707411) (lf 17114710206) (lf 12013707411) (lf 12013707411)) (node (lf 102815948431523) (lf 15704563818) (lf 102815948431523) (lf 102815948431523)) (lf 125908377247941) (lf 15369789635)) (node (node (lf 101715094446217) (lf 3440927) (lf 101715094446217) (lf 101715094446217)) (node (lf 7583703081) (lf 2031761) (lf 7583703081) (lf 7583703081)) (lf 1053962173398221003) (lf 1621357445551800360)) (node (node (lf 10805829787) (lf 3195205) (lf 10805829787) (lf 10805829787)) (node (lf 31339772715033) (lf 131955757547606) (lf 31339772715033) (lf 31339772715033)) (lf 51132995510293) (lf 13429720636300764741676))) (node (node (node (lf 368645) (lf 1085498367919587536) (lf 368645) (lf 368645)) (node (lf 127005338427555) (lf 3391859) (lf 127005338427555) (lf 127005338427555)) (lf 4228358193) (lf 12839352759550854397980)) (node (node (lf 86321931657363) (lf 3350935) (lf 86321931657363) (lf 86321931657363)) (node (lf 7315267629) (lf 11275395112) (lf 7315267629) (lf 7315267629)) (lf 127008023044291) (lf 107598678076773038304280612)) (node (node (lf 10404224882845128286226) (lf 3457321) (lf 10404224882845128286226) (lf 10404224882845128286226)) (node (lf 3691405331) (lf 16912678936) (lf 3691405331) (lf 3691405331)) (lf 14832738507) (lf 136904835899561)) (node (node (lf 2214830105) (lf 3178833) (lf 2214830105) (lf 2214830105)) (node (lf 33539064422427) (lf 139653278580836) (lf 33539064422427) (lf 33539064422427)) (lf 990909030104334484) (lf 139104127590605))) (node (node (node (lf 385055) (lf 15168323762) (lf 385055) (lf 385055)) (node (lf 89464347826477860678582308) (lf 3408255) (lf 89464347826477860678582308) (lf 89464347826477860678582308)) (lf 4765294659) (lf 140202699612367)) (node (node (lf 47832446984211) (lf 3293453) (lf 47832446984211) (lf 47832446984211)) (node (lf 1433647) (lf 15704580202) (lf 1433647) (lf 1433647)) (lf 14564237449) (lf 1062977070777794724)) (node (node (lf 981886983952621714) (lf 3178801) (lf 981886983952621714) (lf 981886983952621714)) (node (lf 11363716799950966112292) (lf 117659958689846) (lf 11363716799950966112292) (lf 11363716799950966112292)) (lf 12322920481182758551622) (lf 61030076801067)) (node (node (lf 11208532131) (lf 3539287) (lf 11208532131) (lf 11208532131)) (lf 105015911211163) (lf 999917878962077846) (lf 69826572574767)))) (node (node (node (node (lf 873787397950718084) (lf 131407411994799) (lf 873787397950718084) (lf 873787397950718084)) (node (lf 95119098552483) (lf 3539301) (lf 95119098552483) (lf 95119098552483)) (lf 138551150084252) (lf 1558312547454246986)) (node (node (lf 1450129) (lf 16980345020) (lf 1450129) (lf 1450129)) (node (lf 32438747504683) (lf 12483338298) (lf 32438747504683) (lf 32438747504683)) (lf 55531042021443) (lf 1859683)) (node (node (lf 13745439023113) (lf 3424537) (lf 13745439023113) (lf 13745439023113)) (node (lf 16040452263) (lf 14362484822) (lf 16040452263) (lf 16040452263)) (lf 12175328519692063703115) (lf 131407143297191)) (node (node (lf 12684861589) (lf 3309887) (lf 12684861589) (lf 12684861589)) (node (lf 105015642742935) (lf 119860995244116) (lf 105015642742935) (lf 105015642742935)) (lf 14430150867) (lf 1071986469458493610))) (node (node (node (lf 1237127) (lf 70926084186161) (lf 1237127) (lf 1237127)) (node (lf 56628540137507) (lf 3309933) (lf 56628540137507) (lf 56628540137507)) (lf 105015911309487) (lf 999920078253867162)) (node (node (lf 14161207443) (lf 8658083953) (lf 14161207443) (lf 14161207443)) (node (lf 129204361715875) (lf 2031749) (lf 129204361715875) (lf 129204361715875)) (lf 56630151012419) (lf 15504007331)) (node (node (lf 7969714099905612644488) (lf 3522851) (lf 7969714099905612644488) (lf 7969714099905612644488)) (node (lf 132503030833321) (lf 17046839422) (lf 132503030833321) (lf 132503030833321)) (lf 5436448843) (lf 15638257893)) (node (node (lf 10671579287) (lf 3211591) (lf 10671579287) (lf 10671579287)) (node (lf 3825541145) (lf 125358956118106) (lf 3825541145) (lf 3825541145)) (lf 12544308436063486509076) (lf 132507057873101))) (node (node (node (lf 1417361) (lf 1085498367650955440) (lf 1417361) (lf 1417361)) (node (lf 8486285992611741450374) (lf 3539315) (lf 8486285992611741450374) (lf 8486285992611741450374)) (lf 4228325409) (lf 139103053766861)) (node (node (lf 702645114753925252) (lf 3514795) (lf 702645114753925252) (lf 702645114753925252)) (node (lf 90673421238059478307651620) (lf 12483354682) (lf 90673421238059478307651620) (lf 90673421238059478307651620)) (lf 14564253893) (lf 107598678076773038304034852)) (node (node (lf 102815008792731) (lf 3195179) (lf 102815008792731) (lf 102815008792731)) (node (lf 12282388643) (lf 116559507521576) (lf 12282388643) (lf 12282388643)) (lf 15906513101) (lf 16175145129)) (node (node (lf 88521290481808) (lf 3342673) (lf 88521290481808) (lf 88521290481808)) (node (lf 94905178124558541550665754) (lf 16913317990) (lf 94905178124558541550665754) (lf 94905178124558541550665754)) (lf 1540279456911376406) (lf 8855504637150434525356))) (node (node (node (lf 1433745) (lf 136904835801273) (lf 1433745) (lf 1433745)) (node (lf 101716168335525) (lf 3539327) (lf 101716168335525) (lf 101716168335525)) (lf 6644359235) (lf 1144036915530088654)) (node (node (lf 84023517546408279781031942) (lf 3244303) (lf 84023517546408279781031942) (lf 84023517546408279781031942)) (node (lf 7449485359) (lf 2031751) (lf 7449485359) (lf 7449485359)) (lf 972891882010476680) (lf 61029942616135)) (node (node (lf 4093878299) (lf 3391797) (lf 4093878299) (lf 4093878299)) (node (lf 11363716799950965997588) (lf 128655075131446) (lf 11363716799950965997588) (lf 11363716799950965997588)) (lf 16040730831) (lf 109411845445267746617638954)) (node (node (lf 11476983971) (lf 3490139) (lf 11476983971) (lf 11476983971)) (lf 855787295844155546) (lf 48934106603545) (lf 69826438324303))))))
set_option maxRecDepth 524288 in
private def p2223028 : Prog := (q (q (q (q (q (q (ReplayFast.packedGroup 6 0x8c097837508d3350c48e437f91fa2af41368421000201540d78a81070203fc48a88cb1252055c1ea8917119e23fc5528a8b15062a240138025004617ec091837512fe23644a9888507862a542128d1300f62b142b4837f04fa0cdc55c88b719ca22e2136c055035e000454088fd070203fc48a88cb1252055c0ed826d077611a24cac31d011d255e61b8a7288d30094011812f123a23644bf8cbe84db01540d78001150223f41c080ff122a232c494815902ae245c46788ff12be244c463897703b6039c0918aa500ae2a240018a81197e0d34203897d12fe238c46c8995144228cc52a89a507ba11b423482f900f609b4157483f8e9e2202136c5170bf6015c5448d0115621aa43fd877b107e0ce46478aa10b3e255c2fa826d1945323e43e8c8e9a8f350c4d24d458ade229a690c5fb1102009c011872b0ec234826a1ca7112fd34066a185fb1a0134d65388a169a3f1f540374c2398262542491ca11124523f654c8aa503b606bc0a480e715162a0c02a8a89004200045408c231a6a347c2108d130856108c5628a9d02ae24a446588fd00f615a445b88b90cfa023c301831b1542100c65084cb1859347e54c83b512af2af42fd802700462204395875b0ec22ae454a88c304f20cdc4ab8d1f08e1350e3018aa09a831d6c4404d3f8ff21c4a69ec4b10ba134ee4c48d3994ea268a69acaa518462a640738abd19eb17ec440822f193633d2493ca67124d33d6558876104722a52611ca99076a076c0128023025e246c4718989184633d42108d35153134ae0e4845499eb10841c18ac1123e236c4d3891d11b2278c0a48029004a33d45628abd1a56181c55088c10b7611b469bc6471a63101444f4cf5923a23644f18029004a2af46958607154216ec32386491552169c67a4c23923e236c50589a7123a23644bf891b11c628cc4c48d3118462b142178d3586960e22611c14915162a0c0138025184622dc45c84230cfa19ec54e808f06360ffc699c40506e934c61c2891f11b6282c4d3891b11c629cc5198c23158a34be46088aa9a5b29ac4944d2b924223744ab891d11b225fc0138025110234a454a8757155a21ec1bd4d298e56009c011823904fa2ac419b87431571308e5458a83116e22e43f2867d0cf619cc611808f15522ad4413881915622ae435488c308e21a6c34b88410c3a1dea661c0550002330a693c5310c8534962ee8575114d348e1e1835d0745348613c8a949a3f23744d44d1d91ba255a68dc86f12fa29d452a4d198ce214bc3224d178fb201ba68ac4cb0be9344e0d7805500022a04214842f02ae03fc4948a6b1229344640888b69a1f135c2fc4d0d8cc6226a685c6b30e7a1c82684cccd12f9341e30388869a0b00a401285be9a07181c4404d018b3e33fe26985f499fb167c2fa4cfb804e00941a5837b071233e6609897c99ef1d846694cf58ce618fa679c8d9144533c63b0888099df19d42fc4ced878633a2675c5310c89303e2668c0e99d31d84441498791c2261a673c6731171339633e8819011d338e46f89e899c3181c4424cdf897617d266eca1b149e279a66dc37b19b327a466bca111309335653889e299a7182c4434cd18db6333e6238982999b29d45394ccb8ce617e2664c6a10db5331e1b0835f003d331603d824711fe2536530894c86ff1cac659437586ea219c1bf4cc382ae22540ac4cc191c6265265fc34d004e00942038374997b134c6504cbb8976328265cc73d110132de3e1889c996b18444404cb38c162202658c5dd116232be4f88a6314f132b62698724995723fc4e0ca61138132a63088ca78eaa2202652c4c30bb9328e25d87089943167c30285f4993f204442f4c9d8e86220264dc4d30e92182c39288710be9326649689639486258a64bc34b075e08e41bd870f192b25f4649ca751441324635086d6991f22444374c698aae31a2646c59f0c0e17ca645c2f90559322623c85410a3612944e38a671369321e37986f10ac61f440374c7b8b1231ea642c8270b12023a641c2c30f45320635187a70ef931fe126874b0e4931f653a8a3298f70c840474c798d7e007a63bc6a30f0931d6117820898e70af42014c71875a1cb44348337047208643858c6f84ee2884636ca7512a131ae1d483a1078a0452634c5591135319e43a83ef0c7d319615983fe98c70b9c44e4c618d7e21da62fc6b910ed317640b88b498b7292c4234c5981f203dc6284c5787121c2c62ac98f18a7293c5134c51847e0904604cc090015313e2c288b4989b031c1bd4c4b82de18fa624c647113d311e46e8a1a988b03c41c54c4384720e22620c0d10bc216f461fcc3713d930f63c7887698771e2c44e4c398d7621da61bc8e313c130d63958880982b002c10d8c14986716bc2d6801e9863197c0374c2f882e3042616c36306ca007a615c79d0f460bcc2ac806e9853304444e4c278c1a17d2612c20b0411308e4118821011d308647e88f180b6232c4784c1f8fce1c2a60ec8c7019a2316462800a98371b0429887a098331b04361801e982f002c60ac05b118a299c4774c1394ea2622608c7cb0f9201ba607c87317f9303626985f0981713242958496981301ec4648a6b11f9301e47e807a980b122c243879a98070f040a24c01849a1c925ffc1090be92ff6129872497f72f4c5ee872d17d52fe65d485fd17712fde0b8800d00dd) (ReplayFast.packedGroup 6 0x227444d84050c8e16f466c837c9c2b385447189e11c4316f43238de0918f184458d85fb165e2cfc44588c71c422ccc6cd8e238fd2229a710c5fb0c222c6c59f88c7165e222c050809f10be1f947064e1f8b5e05c2463c0a1013629cc53c88e311b627844f888c69c3b23046b24e1b8d461e9c3f488bd1ab3356436b4e19870a1b5a70bc88b1c1938564f68a550bc221bc07380f106922c4c1298e1387860e926f6cded1616185c59b4e1194ea25f2707c405114107460e8869a9c1b23044534e0b84b21ca2704c2590e49381e050809b0e561402702c5350c8937b66f68b369bfb29fc23688e191c226b26f6c11b00ba2a3c6f64def8ff21c226f6c61101c9285e59786a30416285c46c8a23166e37b46fe8dee9c07185c5854ded966e285c46c898b1bd938060ed81289bdb21fc1d5820b013e026c10c8b0f07860f1c14a8b13161608bc1a5838d01e237b26ffc353071537f604f809b05220a6c117872b0eba1d2c5998c1f165537ee04f809b07860a6a6fcc7f90e1537de1c4826908d537d6211838a9be71e944504df18d461eb425086d4942f285c6f7c219161d37b63058b1e9bd71d0c4414de99312379e53a891a9b83028404f87a50f4e37026f2c743193d378644d8b3a942f082c04f809b142e2cac59b874b052a0a6c117825307560f1c5898b0b0696378424c860b163e2c2c2fd80a1013603c41c6899111be27d42f18de3897614026f0c87b13c617ec3088dd3163507560ea80cf0251232653588c89bbf076c2394ddd83b23086610807a85b30b6416a84729b9f03c41c64a17965e1a8c6e78b330f4e285c43c8b371bb7184458d4a178e5a285c10586d5166e373624c86f90142027c04d808100fe2b3c3058761052a0a6c28083c31b9937661a5838a9b9f21ec6e74dd583a610b42384dcf93c6028404f8dd51b9e1e94430875d166d375e06783789bab17ec3688b370c22185c58d8b0b1ba703442df4dcf942e082c59786a30daa12646e74dd1880e11b26e7c6f90142027c04d808100fe2b3c3af82950a020a6c59b83c30c163736132801d09b5372e117870a993f028404f8c9e9b931d3439048ef91de016a6e3c5fb0c2e2c2c6e2c0d10b79370e1a888c4918f17742df84bb09321402462c8c7118937064308b329b7f338c2de4dbd81a20de268cc5a71a3136ee43b84931b4618c444d4db9854a0aac311861f029e055428c8511182d36de45f8db5885222b24e3ca67138d107624385550971106e20e8069083536ce2d0863e9b63227c44e866507a936be35086a317ba20245f24dad817a044a6d5c253053136a62af855b0ddd369e40a8da584ae1c8a6d1cc690a65362626c8d889b43007426b87210e4a205412e4d9f8ac212e26cec81510bd366e59988bd167d366635986f2986319846184d978b0a15e442f4d95902e166442f4d9389a21c826b4c8710ba925fe6b4897e99fb182467e4d918e8a1c8a6c7c22f04f136364468d649b17092c1d24d8990261c826c3c2590749361625d87289b0708bc1c44d81886a22aa6bfc2ef00dd35f621788a89af71a7c11787229af3237c50e4d778d761c8236fcabd0dbe01545488d758c2e354a6b9c3ab110535c630b888699f7183c44346df957a1b7c43e887b15422ab402a8a910c2a329a36fc055152234a40138025078a0f1c54c8a9506960dec4bf898511b2237c4a989e919f622042fd86150dbd35be40588b499f7009c011872b19f535b63d2884a9ad71d544434d6994e2254a6b3ca751429359621788aa9ac732bc2ee4d6194c627c26afcc3f0bb9357653a89ec9ab7255c4534d298c2e221267dcd2904f130de6498a1480ab015455e49058d6a21da46bc6b30e45048e03d88d7120901560918055186e21ac4318027004a008c1bd897f11b2247467d4055986e01526acc385114d0156091805503b600a40128023025e246c48e88e311b227e44f188cf080a2b0444f86470b762a8432d86231551355e43d8d1e9aab05bc3224d5387562212690c9e314e2282267dc1db025d33d640188a682472af409185fb023622144408cbf19cb1d841e44cc382de100a540c7cf00dd256e470895a92531eec42d48cb94c625521c2cccd142903fe1e18761110d01560ed805501fe2af461b886b10c6009c012802319e903fe6728385035e0154661892911962454540800101fe21ac43181db004e009401183b519eb04bc48e88d912fe0dea1c2cabd00aa039c0d78cc31252232c55289151502000407f812319ea21ac0138863004a0dec4bf88d912a60e146904cf590c633d467d4d518bf6220202ac0551579347e01480271991340625a86ee87ab1f4c68f405583b6015467280f11532340421081490776233c20283d5153a353e1ae83fc9a03076c02a80f11532339461b8d009a9b1fbc6a5c6a10e1134be350870e8dbf341455046d98db2219436f4d01919e34046978ac49a93094c3914d2f8292101468984071539344e1ae844307f934060118025025e246c4718a731a5d33960788a990bf6048c55e8cbf8052009c011888511020f0c395875b0e921d5454a8ab915622ab419b887b0d4209f436d8c8f9a6a254a47ec67b06ff209445a426d89a61c8202ac055035e000454088fd070203fc48a88cb1252055c0ed8abd04da0f541bf88cf186f0eac1de8ce915292a264538a33999a281a467c027004a)) (q (ReplayFast.packedGroup 6 0xd24435834d134621dc58b88e30f2a100c4fc8ea98292188a753c405080e227458b878b06ba0fea752c4051d471e9444e48dd8e562372714c421116d23764c188dd143625f44718a210d42028404d82191ace1b6c3d287a709322cbc27f8e37097638a2749c0c71d253a8646c8b370c0e22043aa887b164d3a7e2108e9b108d26264c48a2107123a7638584211d371f9445b4e999196282a74bc10919f93a5646c8b370c0e3502749c4990ba9388e72e88769acf21ec10c8c9091b7359c4c448d980c2017446c88db0ce619a246dc8d911b6388c5994e9184321b6a747c75b166d3a363de80a1013e2182745c8a7115e223c210842f1a9f2c5c6a78b129d0f028404f885e9cfb028404f874310bd388e59b8c418eb632ca46dc06100ba19a4317862d11b2169c62086471cfa2c4c46d8b369c37222c71148db967e22f441a8b1b0142026c040807f159e0184547860b1d0a2cac41887ef1c362cbc7438b270e5a1a8474584b909fe12ec2f78709144a236c53c88a7115e223c2108b1706ba21dc1d183a90d860f0c12f4e8b80fe017c00e86c10f4621dc1ae82c49c371fbc45e888b0d52229c5398a7911c6236c5238a251d161cac3aa87610e162c9c58788790f4e386c13488469d17028404d8505110e12ec1e187090e622c3a743c07f00be1f0c35a87a110ee0d741af82c49cfb2cfc73e8b37167e223c58b888b165e21a443188351636027404d808100fe2b3c547860b1d0a2cac41887ef1d0e180c5858e8b0bde132c0a28c2d078e21dc58786b518e22c9a745c0a10136018454784ff0a0a12643958e790eaa288459384b911c6301450a8e898f4a1b52743ce851656182c050809b1d1213fc28284991cf23a1c2dc4e89959e2a3c25d85ef099630b443b8c190d6a031459380c70e5a16f43848e8799262782655ccab00f539f659b8e7d16563a16050809b1d07134c3a4860b0a0939f645e8e7c9d03180c73fc1db0d2d39f63f788a714f2236c5128b371cf232ca73dc0d106f539e639587550ec22c9c58786a11cef08e43854e758ec22c3a739c34b01a22c4c1e28b0a99e708e4437870b19e6295a738c8bf085e3594737c3891cdb29e44c6ca63131939ae3aa8b269cd329e4733ca63144939963a488809cc729f467185b89c971ef44194e478d761e6a71dc10902893106030805d0cdd236603e80810d0218b46208e4b11b22cdc58d8b1f0bfa191c04e809b00fa2b3c02e8a8f11be391c00c835f01c62c4c08c887d027a38ec5854e47910621cc58f85fd0c8e2b3c54784e90c2e13d424b8b0b1cc6007a46fc61716362c7c2fe8b0b07560d2443e8dc701a227844f488e311be27b44c28e3f06f22c4c1ae8e469cc70d84589887d1c7738ec6e348d9963621f446c4e6193ea28444c84e5f8eaa220a46cce4b00fa0204340862f1882191c46c4135827604d40624e5d8032006c3624e3193de29c452b48d990ee2c7c58d8b3711b230e43598c79164e37b446380c51c42220c09a8e309c431cac71048d996362c7c2fe8081159e395c35b84db0142027c04d86170eaa2c2c28081db09321b942dc886113c62ccc46c88c314121a5a72bcb1b163e17f430b8e5716161d6c0ed8b331186396e34b8e59941223644f18dc49caf028404d8e510922122c2804e518142026c0408acf00c22a3c26d84b90a0131e65678a8f0d7a31e2620cb37110a310458f8b1b0c8e027404d805d151e3944585813f01c6006c44080a1013602045678061151e1d5425c874909b613fa72acd5f0b79394643e85ff01a216f44f089e711c623744f68a1b1c7e2c4c1e18b0f110239442ee4e5384320dd2728ccc90e922caa664c72b0976028404d875509fe2c9c24c82191991393e19b827a9c9b12ec27f4c41966e2c6c323887d01ce2c7c7268b0b0bfe3102726c09d013601745478e4d02020f1407181469c9b039c58f80a1013a026c03e8acf00c22a3c58981190696006400d80b3017602f40a383ab078e2c3c726899111be27d42f384bb0a0a1d5425c84fe9c9b01fc02f838d071608e4210842f08462cac59f8b17116e100c40d82c69c97018402e862b0cd1392643e8b1a9c8f101c58b4e4590fa3712721c07d00ba390606181729c7f03c42f04e3d80ba2a3c05c80e29c7727840788e3991c627b42f04e259c4a0de271bc08100fe017c45b88b5113a226c71b83e9058a08141038dbb9b761e6a71bc08100c21e7c3ce862d092a14ca71ac0a1013e202c3de885c9c67231c3088617163638c60688b0a9c5f0cdc4234e17967e2cbc4458e21142e1a8c050809f1c362ccc6e086d7142a238c539885f0fca385a716c6471135388659d8a17165e1a8c71086d70f4e38ae3ad8b329c431d6c02f86c700c21f7c44d8ddb0c8e286c46e89e71b8d38560fe8876918f285c59786a30d8e17ec030805f0c222c6c70a88c70eb62ccc3ef87a70dae286c46e89e71c41231e4638e150c222c6c50b8b2f0d461b1c2fd80a1013e026c030805f1b821b5c50a8a1b11c6237451089e70b7a16fc32384991676140425d889b0fbe327c42f8b2b1c531f943844e27813e026c1e18daa9c2b1cac46386171616285c2fd8e151666327c4418b2b07561cbc58783c3162603c41a5837b0bc238966ae897c9c2b17ec3088b1b0c2e2c2c50b8b2f0d461b1c030805f106a1ccc39687df161e2cac70a886b1676) (ReplayFast.packedGroup 6 0x1cb436a4c338fca1fbc45a8b3e98331d5428385050956136a494c35d0751237e60c88d91dee306409286bb1676237c43a8a8f159e30cc3188633185a2c5c494865b00c216b425c85af135a2c6c2fe87490bb601f459f8e8d1b36223c7018d8111562c4c210825918d5380e050809b14f2298c4f88de79bc61772616c2c30f42226420048df824a2cec32d874918321aec4d685db0c8e21dc44088df110524a64948e731c9124a660c874912521aec09289ad00fe017c5478acf0c8e2cec32d87c316361bbc37885fd093216e44f08a7513da29cc70187e510362cfc6cd85dd114e12ac25d888f0e4a2c5c0fb8c2d1bcd380e35d87231c063b8a494c0a1013e20244944e738c223b92710ca6313c930663a48c191101385e3008e7e9c1b0d7443b4e0383ee30ca663c4bb0a0930664d6812518321acc5938b3b0cb631e458d4c1998322cea50cca631431306659789ad0bb6049454780610c8e196c58d8c19198e3b8464f8b2711062cfc43c8e171116237c43b85ad0972381c4d68e870fca17ec25d85dd13ea284453e8e0c998f049432d8b1b10fa331a6f3cc3310ed331e32388d9135a049432d8b1b183231e45938883075617ec03f8081198e185c58580d11b8e27a450889851bce1bcc26f87250e4220bc45c8421072e3b545894de7824a2a3c567820b06f60d241a68877162e30cc31981f90801331e1d581250cb62c6c323840511321bbc3788499041616e44f48a11130a0dd4739837698f321e446380d11c05306639e8b2710f238824d6cb1f166e182c59b8125163e169c46c807f00fa2a3c56785f30be226b445c88850732113460c887707ea3c146164c1980fe2cdc4d68125163e236445c85a70be622141cc807d010222d422685f111021c5c439875b1d6e20b43c98644935b049458f85a711b22cdc2f884bb0be6039c59d865b16362a3c5678b3f135a3a540878b0b0c06331c43b869f18322cbc63c8b2b110a22043fc83ab0e561c240688a2103b6379c094491f94c6247a663cef91e0a331a4d6cb3f00fe01f422a89ac9e0b123432249ad962623640928b1f0b4e2cdc59d85f30be210bc44288811d0a1cac1d58b130976039c03e8acf16563c1408983c7161e0d2c11c838b131e293c5138711135a3baa782cb2b0e5612ec073808100c202f405d8f05162e1d543ad8353164e2ccc1c58c551a993c1675d840310ee1e643224f038d421cbc7484ebd8c0a3af24c9c9af13253b8e43b879b0f3a14c41028ee29e03006c05d8e049dff222c4544efd8f32100a77dc0c102e1331e5478acf198d3be603e805d06ba0d840b84ef7903622d277ac0bb07f93b9e3f38b2e824b049459b4ecb902222d273cc5dd0e12392e62989f29c23028404d8acf0102141428384a909b526261b3887691bb028404f87e50ff221743de8b2e824b2cec7738b271d96236402f805d024a2cfc45c8885110222d41d5872b1c96204446e875d10a22cac587889d080a1064221887b04322c4c1a5823906ee38444c44e4b9666230c45a88b9110a22043a48b2b16661f94210805f00ba392c3d2889d080a10644aa8443134e2c4c5318a251cf1392e5958b3311021cac5938761161e392c5318a4b1c5d392e3b08b0f0e5628646b34d4f9dd226a2092cb3b1dce3b2c32381251a822cca61ec0a1013e01fc0408e871c9621824d6c0a1013e1f9442e8e7d0f7a2cac3fc8b2e824b22f4591888d164e30f42028125162610bc6b28a7314ea268c4428955875611b423581db066e2c2c1e38b0e824b221444083ab078a0f0c3958b0b161e076c19b821908e6269c4d68a63135e25544c08a1304fa0dd40928696987b20d4591888d164e017c030889d0f4a1f7c77a8421085e10a46a78b13162e390c1ae8c3d07f53bd645e80a101363994595872d0fde3bd445584bb14f6293c5268847066e2c3c3b085049deb1cb46a68e6911553bce73488a69de31d244434eef81ce04fc5854eed849a1c8a772c7551dc93bae3f78b329a9f108421784291a9d3b9e59b87551dcd3ba65278a4c9dcf3b2c4404ee5896a028404d85069dc730b41624ee18f9a028404f874f10c13b7e2cf85f099af27a466b83789dbb12642dc4edb8f4e3b4276cc0f1076a38fc2178e6107153b5e00c801d0b613b5607880d1069616f41c58c1313c13b4e202889c9da31a8c36b4ecf871631641c448ff91fe01ea766c73b0ddd3b2e02e80610cd23b263088b369d8f1f3444e4ec594661a5a761ce6d07153b0634e8ebf9422283a75ec59f18193aee00d816f1c093ae63d386d69d6f18cc0b78eb710ed0fe643a853118360fe43224eb7810201fc5678a8f18f230644164eb584161b5a759c1db1c7e1a5c735cd5d140d236646c8b3a91bb20444058b2b0d522cba46cc8dd11b2020403e865b0d01237646e8e6b16753ac65398eaf94ea291a753c8310f353a864ad827c9d2b027404d8109078a0512735c8d9010201f432d868491bb3a5402e80610ce619b446c86471d42237459b48e38fce1aa438448dd8c0e220473a8607110219cc591859f1d0a39ac59588810e5622141d58b330d42237410c88e3116e0cdc7538b1308862c5c756c34d080e0dda471cb2b1666020403f88b311c620b2755c34b06ed238e13383ab11860cdc4718b0b078a2c4c753c23918db0d2c13b8c6d1311238e1d5811b03b60f24753837708e6))) (q (q (ReplayFast.packedGroup 6 0x24bc0c740b1920e02c247cc909016101ee481807a91eb240403d405b91f2016a479c8f300b5235647a805a8017235400548d391a6002a468c8d100152336466800a99071b0c6414db9912636e2718c87b1c61255643c8954944f1a845134da1802e368262cc03718b1314601c8c509c4703047114f018b5e3c0275dc5af1d7539363088e4c83ab0eec0ea4db7911e36da7c5c88f1b0134fe3548d3e9eb30f1c7ac4f338e5a3cca790c0431e413cae1af8f2a9e930f1c7a44d678e5e359a6d3c6bf1b4d37c643c8df0990b010c64240fd806e03f219cc0970671035601280d4843b009c10e40fb806e03ea122c0390489090e01c8242848f00e412344c580761312263c03b098d129601484a4991300a464444a38052128a63fc6bf18fd011e01180468b2b02642ca40498046012274ac60f1d29389e3a58e269b3f00c46cf4dad807e36b226dc04309b51676050859c81bf00b406f40e1805a0382071c02d01c50d0604f8340868b027c1a24347813e0d1a0efc09d03bd013601e804c83c302740f04c8b859e322a63dc04318f5044e01f8112822b00fc08a4117807e045a131c04104c50976020825c823300fc08c40e5805a03921a1c09f068508b6017822c83bb02740ee426180820982132c04104c9097e020825e897300c425c422b805e08aa114c02f0451089e01782269eaf00b47ab4c198aaa306220ec03108393e263ab88869f0f0d747984f8583b60eec2364f83834619bc7c0c06d083d3dfe297863c9efb3ac44544f7b8a5e1e6a7bcc58b0afa217a7bbc8590afe21827bac52f0d7620743cd4f738a5e16327b8c5a70be128e65278a389edf012c0a3498194c6260251aca7114693db60cb83fc9ed7070c1fe47bf8f7e1f040374f6985760fea47dc8fb00f53d9e2c7869a9ecb0c2c184838891ef016c50288f6949b29345278a0c9193232400549b9940a26e27b1c2fd05f60e227b0c2c107f53d7e202820b06ed3d764ec89b794d626da7adc7a717493d663b08d709eaf02d40c980e29eab012c09e4f53840207fc1fd4f5190e61ad435c8f4f858e0fea7a6c7e509761c827a5ceb1108d3d26025861702893d1e32386969e8b03c45a34f438fca22ea7a0c23f0d5a1c2a79fc7f9114d3cf616183fa9deb0d9477a4f3b8ce622ea79cc5a710ed3cde14e84029d5f1d5c4414a219d5e2882540c4b30ddd1f7620183fb032a30aa3e8c7d115011f6e3ed806d0fb9388e0618e22937b299c4de4f358dae1b6435284a29e671a843f7870a9e63094c1d04a2594c628943854f2f8e6638ba796c353086a0f7a795c25907513ca603580690fbd3c9e2d0865b113e36cc792c63d05e60654634806e9e4713443924451838a0724646444f88a202242274d39876a076c71f846d13db34e44f64e098d7e3822720c35d10ee0fec20084411c813c862208c7a9e3f1994331806e9e3b1a6c2b685dc9e3701ac03684189e330f144424f178bfa16e278ac0310de53c4e1d98f1186a63c3e211838894af295c4374f0d84421bc24cac04113293c2e40c8445116d3c2601680310ba93c1e3a786f69e0b112c45c4ef985d61062777c46906f13b961a6834b16e53b8e43e887b17413b562cf86070ba53ade2ae889a9caf112c33e88b89c6308646198d669b9b2bfc0474dc7838a17e26cdc01b003a26226bcc63f0c82124c29a4cc98d421a8c5ec4c3d991e09e247dca6711f530ce66783769833121c29a4a738c222f1a513c709186e1b5250dc02d033e0f52507c86f1c6217724f4c02d0062175a4f2c125166d278e03d80fb1202290c48c49ad869a0dda4aac5b919ba1b6a46fc0e70bc5236622183a8824b049459d865b163627945938879187a2ccc46f8b2b13ca25544d681251676196c46c8647164e1cb43508b1b0bfa027404d807d00ba2a3c03089e9167e22e46198a0f1c061c245118a2714e2293c4f189f30b7a178c06380d11ddd283e25c841d0036122c2d6864510ee0fd40b849e98e5a1a842fe80a101361fbc73c84bb1c06141424c87610b722c3c4f48d79199127c672585dc93cb25544d688df0bb6028404d8acf010230624aacc3d1666049459d88c31b36236445c842111be2cac6198647135a196c58d8a7313e2278c4f289e714e2298c52789a51492255450d8b270d421cb443c86171616395c202889d0f4a1b5c36a884704160cdc6e68b0e93e330f459981251676230c6cd88d91172108446f8647135a196c58d8a730bfa371c53189f10c2e2c2c71f81db16261a5c2218a0f162e28444d584071cad371e4aa8b2710f2371a4aac9a711861f0c44e840512aa397a745c87d0b71395e0ed895508da36ee44183bf1ce9366e46f8b2b1676049432d8b1b0c8e30f459f8d9b16661fbc43e8e57114e36ec4478b169caf29e453189e51b8d36ee4d688df16562cec092865b1636191c46c8c3d14e62cfc6cd808100fe20c459987ef10fa176c457842f16260d747458dbb0d6a395a745cb3f11be2cac61e8b330fde049459d8d9b135a191c46c865b163629cc2ed88990f863a2c72b863310ed3a3621483dc94e72ccc2fe8b2b00fe0204597882d0fce22d459f8d9b1116229c5398a75140e1a5c30b81db161530f60928b3b0cb62c6c4d68ee1164e21e461e8e351c66350261ecb3b11be1d6c61e4e8786963112726c75b1c21392619b884e9c07028404d8e4c98d7) (ReplayFast.packedGroup 6 0x33544e885b90b7a188c30f849f01a6033481289b11aba29f450388ab114e1a5c0d685730616409e7ec8156a04b17742f09017035e274c0ab834f204723344955021971217f45c68fd30c922c5456e89ef141229dc2ee85e10d261a5c45588a70ada06ac185812311ea27144ef892d203e188c4fe8e210b72407425087ef0b29407e0d580ab02f6055a80ecb89171a19242dc849f098d406e3a49019878a220a7fbd0151fed405e35086a71ff54056447889517953fde7fb9013975a2e847ed8b5e9fef0d347fb8aad15da2f5c5d88bbf0c9217f48038cd513a2274c2dc85bd0c3e11ec0668541201a1774808c571201f12944da89bd118a1ab4263500d936229f47d34ff7869a3fc47fb8b71161a2a5456a8b610c9217f48038cd513a616e435086cd16ce400c7f5500794ee3e9a7fbd0070bfa3fda805cd812013274c53b50079fbe3fda802cc69092e158c2b0889aa0070eac7f950018f4a226a7efc6491ffa27bc50485dd0bc21a4c36f83b9013215b401d821920021a943538ff913c227ac4d789870c46187c4d6814f02aa14fc7ef4ff98d4e1a94350803b0b7a03347fc5001869a3ffe437898715a53ff66a18ad29ff700ec2b88ff9898e002c4e24ff79fb62ef27facae5163a2a941a689d31fd61a841d58bb31fe71d244414ff197963f6c5b14fef87560ef46948b4a9fdb1e947164feb869a33546a189d306f626b435286a701a6033420688c511de3fa632984a10b713f8645c8fe09fcf14747f2c8cd13953f8e5da881b17653f865f98fd316da2f4c7ed8b969fbf103460b4fdd9c4227f27edc42915a634244554fd99a5a301a7ebcc07139214727eacfd31f3d2b4e2038ad29fa7223c4468b8c9fa3223c7cf4fcf86a60e227e6c2b50f3d3f2e33d867d002d3f262be85870a093f1e7d784910be91f7616187dc9f8b164c2c88c209f8713bc27a885a8bcb03c42f24fc1838605ca7dfc31b063e08227dec2570e513eee16187bf0f393ee63df879a9f6f02342c18fb58f462aac1624fb38e8a1c827d8c083010e1a027d7c043007e17d27d6c1db0d313eae2c384da9bf31aa46fc4f9f9f4e3e7a7d4cb6916a2076c1df846c9f4f10a44554fa59b022e0470d8b7e9f471f9c3bd4fa1838605c27cfcd6516e53e7635186d49e2b00bc78a4f9b8b1620c4341c0890d0d19fe341808b0cfd3e6604380830d0d3e5e2d186c110ed3e560e381149f2721ac2f08f919cc20e327c7c4b109fd3e3625484fe9c63071c08c4e178d7a1c826d0c73317a535366a68b5b076a2d026a6c3bf07662d0a616cb451c2e2e2a583c00d001e0d9a581cb4b01e22de257fc01d040a14cc3d14afb8baa06842e84af78b4a21da579c10f07452bbe5dc860116a92bae1b3803f00820e9a573c06b02e12b8e02180410e512b7e3cd8aab0fc52a0e0fc8a8295b71cb45b34ad796f60f145a64ad3869a0ee410c8376959f108c1d9846a959b14c424b4ac38c2235aa555c79b05ce1e8a543c1db077e11ca541c2e3044d29d61a98423076608e41c48a719a7611aa537c3b3047209ec0238a6d8c0238fa535c217192129a634c8a4d109d299e3978e3094cb0d8c6164a638d7a3682530c72d1a99007e55d801e94bf2a9c52f4a5d9546297252dca9b14b529665618a5894af2afc52b4a55958e2952527cab7149d290e5498a4294232acc5084a05955e28124ffca9713fd27ee54f89fa93f32aac4fc408f951e023a4faca8f13e9277654689dc807b00ac01e4033950a00ca4d0c02113410136015804c808f024c023404981260122023c035008d012601a8048811f2a1c0474017802e023a00ac015011d004e009808e803f2bec00f4a5f95ce007a52ecae3003d296e56d801e94b32c0c00f4a5795fe007a52acb07003d293e57b801e94872b4c00f4a1195e6007a502caef003d27fe56b801e93f72b7c00f49f995d6007a4facacf003d2776566801e810b021400f40838106007a021c043003d0106020801e807b00f400f40338066007a4d0ca83003d021e043801e807f00fc00f405b9342016a005c9a10015251e4d0894691db2684476407b940a01ea469ca0511a5270e50289c291d7281447548f5948623d246aca4311a9234652188d093ab290c4ee49cd948627324bcca4312f1233653088cc928729844a1491794c2245a487ca61121d23a653088e892eb29ac4ba49c994d627224afca6b12bd2436535890c92e7299c4b9495d94ce25724a4ca671291244e533891292db298c4b6493f94c624fa47cca6311f1274e5388a568aa329c42a8448394e2120a49aca71126924c65388930816329c405849d194e227ea4cbca71132d25ae53a896a935f29d44fc493d935e24f216fc9af05bd24be4d7892e836b26bc0da418f935e063a4cec9af133924964d789249207284448149b3942227fa4d8ca1113e90c36527830c926f293c49b41f5949e07d244bca6d112d25d6534889692e7299444b497194de225a437ca5f10dd25be52e886e92db2964437496b94aa21ba4b4ca5b10dd15de4ea85768aa327442a8496793a61542241c9b1090524fe4d98482861b25cc186493d92ea0c3249dc96f061924e64b8830c85bf25b416f493792d60b7a49ac96705bd24ce4b482de83eb24f40fa4931927607d2497c93f03e906d649c81b4921324d40da4907926e06d20c7c933031d240e498818e9203)) (q (ReplayFast.packedGroup 6 0x1c943f2831f114e29e453f898112da238423f900704ba0e04214840708da26b41bc8f8503a607a40528ffca00f0c7c01d86b31e2a00740f181f7200e1bc446487c30f9a26fc4178569098d41065588fa71ac600ec1a68ba30c9241047d35043995e229a820ca7914fa38844b68ebf1fdd40fe0d5890b9952242a81ec8ab1f0a40ee4708a7e9b03360421a83af047239b47e7503986a60ecc1c45037866e0ee4235503594f229dc53f8981132e2384487c37907be3e14236817b014e06a40ac80d5121e24aa819c435071540c635487f9205f274c53b88a6a00f028c07b80eb008209645a1490b97e6242c5b64ae98c2613f2485cae9202a3fac5e38a7f11c2401c4cb8d43069a16cc55e8afd08520ee42038f8506f20f7c1ee89ad08d6053c0aa81e7042a0cac06a890b12ba231435782aea05b168c25784969fff1eac4784feba02a3e9a574c34d202a3ffa0d5c67f202a0f440d58ae916ca2f5c1a68bd31f4e29e453f8981131a238421483b9080e3e144d6846b169a09a430a838915ae2212574c67f07a206ac5748fea886f10e421b8c209fe321cc1d14feba02a2fcc7ed8b6c95d340547f5901515d23fc2655c0d511a22442574cae90bf640541a68cab069a40548168ad312fa25ac3508e6517c140b680a8fdaa057185478c501d82aa305a574d015069a2ba4655cb7119563ffe4e9900699572b5454a834d0b661a943538429080e22ac53c8a7714fe26044cb88e107be3e140a781551682231430a890b110a03541d5837895d30d3480a8ae919563ffc5fa88ab14f240ac4b64fff869a3ffc34f86a3203a1994092902b11562b1c5f48f1f15a630444be889d135e0b9430f85090f4140ae35386a50d4229e453b8d6113a217742f086230c3e1b7c0aa8ffa99570d347ff864719564076351901d17d22b4c1dc84071a86226c4d287bd08d6409619b8beea03b1a9c3528219069a22ac53c8a77130235844cb85dd0bc200ec36f889f080a0df44d683df014a0ebc1de81531ffb232448a80fa95d30d3480a8ae91ffd3f8648788f299573f6c5fa4ae99ffa27bc2f085dd202a28244ea81b314ee1a943508ae917c230b63088e6495d300ec21b88a70aea32ac26349d58132025434d41f58c2222120d5cfe108422ba40fa8b5d171e2e640d58b968653274431190250c3d06ae5c68b8b171217f410c8649084222d43f283211fbe0ca44358891172635bc40d8821172a2e4439981ab1a6a33546a18d670b7a1e94068889d168a101430b8d5306ed06ae73c84c109862c5456e8a9d162e27bc5048a230bc21a5c38581ab046e08e41198c0716e6232422580a3002e00544fd4329916a3f7c5c48b8b0bfa2e34324832919aa274c2de8ee501a227345a24329916a3f7c3f28b8d17162e242fe864913de28242ee85e10d261a5c1948ee5185a27361e28d28865306ac2b68b89171a192458a8add153a25ac4b789e1136616e42de86230c3e128424f80d301a2033480f892b125a245c4e088cd139a275446a88f501f6407411f851d0b2a0a84194893a9fbf1a843518b9110362e4a0fac1f5112a224c5b18bc3116a35bc190881b10422f145e08b2308963f9c5bc4b239646005c009801513f107d60fa8fdf17a5403e75f85dd1fdf3fd43494fdf97f22ea45dc8bc71fbe2db20fac1f51fde2e842fe8bb09fdf3fbc2fd85fd16c2180c442888116920f143a4875b16ee2ecc5db8fe7880e3f8e19b8a7483eb3f8c5d08aad16ca2bb45d88bbf116a19241a681f519aa27444e985bd0b72187c24080cd0a82403c2ee8d5d140e1a4c2b5902b1fce2f32815caed155a206c5e786b120431294809c00b1375403e32485b90a8216f4066848115da2ab42b8900e83eb0d343248b2515da2ab44f78a090bba178434986970ada06ac809896b12de25a44f089b30b7a16e430f80d1019a11dc2a284a5136a244c4e388fb118a03ec28e8235041a0a9c0fa50138c921a4c2b68aed155a11fc7fa89e1135e188c30f81550a7e403e8078fe78d5a1aa47f3500f88fe2ab45e6881b179e1ac47fd4ff588fe15b42de85b9019a15148074fe39fc63fbe5af834d116a3ffc35086a31746206c5d24fe388423fbc5b08baf116a08641a686491fea262c80989e112d61a843518fe2a02716f40688b490c2e221444083ab078a1d245bb8c4317653fbe7f78b63069a22d47ff86a10d462f0440d8bc29fdf1084324834d1fbe22d480989d312de283c4c58a0919c61a4c2b68feea0271a843518b6710362da27f7cad5152a2c342de85b901a2127c5a08617110a22041d583c50e922d6c7678b6695d33fbc80a8ae917f22fcc4558a7914ee38846b08bc717a62ee42ee85e11752274468286490b7a187c052847d202e40461a689d29fdf2e245cd8a9d15ba2e3c5c68b8b0c9217f47e988ab204229e466a89d11ac23c5c2de86230c3e127c06980cd20492ba680a9013202a2ba45d88feb977a3f6c5b04ae9a02a40445e58bbf15522ba45908b63115617f410c8a771fde3faa808d02b155a2bb45eb86490bfa0d344558a7914ee38846b0896d13a216e42de85dd08fe187c2a080cd202140ae2fe902b11563f7c5b8502b869a3fde53c8a771c4235844b689d11a0a1774324861f0ae23fe27f0cfe111723fda814c9af18fa36e43be4ff79fee2e245cd8a9d15ba2c545c78b8d171619247e985fd2042) (ReplayFast.packedGroup 6 0x1cac6b84ead8f4a0b3c152884716d21ef45b54d73881a0d341688e8c92f3229c756872b1ae62b5454a8b0d0c36142e53c8981210629fc4708a77132e0d3421484071fb211ac1ef83dd135a0de403c80a703ce0564495892d128623344bc88d5043a127c19c86530a161ec42c985509d5b3ab41d583bb1a522d02756c8a714f2260484190351d59420e1a6840f2103034c1bc503594ee265c53c898114322b5454a8b0d069a186c21484071fb20de41ef83dd00f203340f38159125624b44a1896311aa08746f882ae9fb329fc4708a77132e29e44c0834d0852101c1ef83dd06f211ac053815905f23f62487c1ab07a2243c4478b3f17ea2eb47938bf2921f06ac4879034a0ff005c0098040a0fb1df42a18784a0f71ad43e386f4a0f31acc39d86f0a06b40d45f950778f62164c4225035a06a2db2839c2190db1243e0d5861b20e62fd45b783b91f4e29fc4708a77132e29e44c0834d0852101c487507387a241cc59f8f27175941ce839903516bd3c9644f889b1e4a18fa81ac34d0c3610a420383b9206a22aa839c3d120e63c9a83ac583183141ce32d889f11360bcc1e8805d08313c9e32d889f11360bcc2d089e91e4e41c40cf806f18d2190c05a8fa0a0e3168432d906f8c22174a806c2ef044d242e40487208edf267453f426f8bf639920d5c90b035640541378bcb17e62eb43248b710ede41b45eb4fe78c1e2204442873d0e9e0f145f08fe717dd1dbe1a682190ede2d643078881110a0eac1e28b8708462b4c203897d1a8625ac4d286a108d636065f083370e862fba137c90b035640541378d809fd7195432988f084df40541378bab17922fc47d3864914f229fc71088e120ce2d5c3078fdb17aa2204442874f075610a4203846b066e2fb2137d01504de3faa66dcc07015623223b7c3bd064f034466d906684df29dc4e88a79069a0f441378ba9157a2bf459a8bc70c9225b4311861f0d3e053c0aa81530a123f6c5e9832717ca40343e1889d11361e840d182e5063619a4162856103f21bd2193c48114ee274453f8db90d62144428b876f119223144778c07081a085419382de84df09bc7ed8bbf20db182c653506b8e7a3662137cfdb04de29fc4708a7713a2265c53c8981069a10a420383b907be26b423683dd08d607a40a78155041a085404a833706560abc4b2896111ee192c30f896d090223345768af515f21d3c803426f94fe238453b89d1132e29e4733898d13020d34214840707723e141ee846b135a07a404b826f066e09a46fc838920d6183c5a38ad10c9236e2835c881110a2b5c39e874f17b541a630588849b032db45b18b5f0c923602833c6031b89360656a8a95069a176c2148407115629e453b8a7f131a25b44cb89d111c20f7c1ee861f1f0a05540a981f309022d04464860f122a221407e83ab078a0e2c5ad490ba0ce242c0d58d8120d11ed63da805b148141a6834834d20ce242c2d981ab202a2d945b18429080e22ac53c8a7714fe26044c6899711c20f7c1ee8f85029e05545a0860916da2d04203834d110a0eac1e2846b135a0de45ad82d51ec6084c06a82af12c62442834d067035640548348b6d0c0e41ac7328b66a0d70d348185069a0ce242c0d58d81a02a3f6c6c0504b96522bc46104d8197a6181c7d38881110a29fc470875b0e922f445e68d8120962b5a833c90b03562dc45eb8bf30c0e221456984071a8626948319065866e31045f75063950e2b3c5ac83c5170d3a4e69a8d430db63a4c1bd50618b3e182482fc1090be5417611b82331811416e2c78692a0b3163c430505791f626d282ac6f30dde0bc411350538f9a215a828cb6d206e2faa827c33708d5413608483a2a097101c824c337150d403e3e1900f1e3e226a823c2391bf13f9e7f38b86a07f0cdc426500f8fb21ad444e82ef05ca1bd43ce87a1095e16146d141e9804a009c1bd41aba02a06ac363903f03d22eac5e48b0115822eec5fa8649069a3e9c7f7c5fd14f229f47108d61201e25b20f4c1e917e607a45dc81e917f22f1c1a686c7202a3fbc7f550459d7e1a4a7f7ca7914fa38846b0896d1d7e17742f0803b0dbe2ea43248feea0832fac3f48be4a01b1ad43e1879b1fab226c44e8c691ff907a680a81e9177a2eb45e585fd0c920d343aa900717d23f543548a0f13a625ac25d89ef141227842f086930d2e16f42dc858f023a126427e861716b13f561a68bbd175a19242fe8ac517c2220c7ea8b5901a216f44f08d5d135e25ac2ee85e10c3e1abc35880eb1ff53f561d5834d167a2c1456283c5170e108c2038df71c4226042dc8fa9135937de4cc89fd126f36e41ee41e9a02a07a45ce8b61154a2c745728baf069a19243aa9007176a40c45d988810bf63e9c53c8a7714f638844b689d10b7a16e435786b11b72187c06980cd09322314288876f1b3223bc105840d066224da0f4c755200e40541a681e90bf639942fe8ba320622e920f4d007202a07a41a68b9f16c62f0c8188bc111060eac6fb8b4b01a23e9c53c8e21130216fc1bd8fa98932082c6cc4df787560d341e883c516f23f54214840714f229fc4c0898d11c237dc4d641e9869a401c80a81e92062220430b8429080e22ac81d8fa8a00f1ad43e1889b113a1bbc2b08ffd834619a20f4c6c7202a41047328617201a1b1c820888307561acc1a685dd0bc200ec25d86df1a16)))) (q (q (q (ReplayFast.packedGroup 6 0x458453f516397d61f943f487ef17ca2f74569911517a545864709050a2bf101c827515d8b3e4322828c40720a1456e6b08e210bc204742de51598c8e383a8abc3bf03b611c28aac2391f9d454e3d98846a2a31ab4119870aa22b1aec3e1873f222a1e7286fc42921bd35a63088755096a35a4379514f91d223ca8a6c8e11425452e25a85d6a293052432251478b26153442251458d5e23328a1c1d903161a5a8a0c59f0c0a174289fc0a501f931361058c4ca27b18242e9513b8b42196c2e951398c2e35aa89bc5550c8544d63aa86f0a2670ef46de5131896a1752897c0991f89438e1dd90e2a17b35844c08407069a17f42ee90c50bc225b423f81af03e623244668915125603ec1d690bca25b0f1467d512b8eaa1bca894c74904d9449e4df84c49de3185c77851258b4e30363058c0ca24726bc5035121885240de2039036a23f15ec2ce4fa19f42190a88ec6112191446e87b863ca2331eec37751178dea2a0c3d0511595061bc2889c6552223034c2de510f8d3e1c2a886c5af06c221da885c73b0d661f3437850fd8c9a43f2884cbe50d462f4a883c429220b101c7c251038b0e1a12880c35f21ff1b0c43b50fd829e188a87dc22f1b0943e60e180c4a1ef070c32150f58d36151c34b50f384b61ca2878c5090f3543be0c980b501bd43b61ef90eb932e2692874c73f04d9439e3248bc6a1cb1f0c4504dd78f861bd2207c34d081e375a871c34d213943862fd8bf916aa169c82f503386a640ca86fc1db08d943762cf85d4959314744e7805b1592002a86dc1af0156056286cc6a10e5e1b6a86bc01513fd435600a8a569fc33f8406a50d39d7e1a5a868c0a50bc104ae3fc8bdc80ab009401180550255433e25a86f6a19b04240a150cb930a248c09550c9896a1742863c20d182d431605585e0a18712bc2e850c1925a056285fc5a70c1e417a85ec34d21060de40668158a17703342de50b998a625a22bac5750bb942de6b18cf4a16b1aec39448d7845e1d5446b50b3913e22743ec8c30921f1acc378432b8e8a09b2134c6a70d4a23220d5c34d0356243c1958b6f17ea09a45ab83bd08524272858cfeb20cd42be24c86f2a15b1ad437850ab91f6301c47f88cd11de3fac84750a983fe0b126bac8cd035e24ac0ac426984d235d45f84269911e2dbc30d8bf1085222ac53c8a7714fe265c4708d7104d1429e66688aaa04b29dc4554fe781ee23126c0c95304ed0cae487834d03560cac447889316e22fa46c08b59077a03447f389851a86338c4d290670c8e227c44d84050f7a40945434fe786f20dec2028219196e2f5a6c0c88f11262fa45b8886917e60ee45638b3f080e046c59e8b05158a0d3430b8e6517c23f9c5eb821915a61cbc5338983130a1e946238d1d19c6226c36d86471862128424f82cd214e16f42fe8bbd213e42946c050a781a6033447788f3118a41964748233008e09e27f3ccb70f861ad43aa889b0de20bbc618432b86562dc41dc834d20ca3f9c5ac909d880e336a7f3d06516e22fcc59e8b05158a186c6c08bbd139a2e1c7f3906315a62f5a831c617194d3f9e2fe8407069a25f44c28d431826330467189a507160e241ef8d7108da11ac07b823102f60cc484e81589b03101c1a68fe70c1e427c4408bd7110a2e1c569897d1a86304c4d2838920c608e46c0506597e641942fe8603177a2d6484f90a588462e1a832cb7117e62cf45828ac5069a41945de90a516b203442038425084e076c1bc897d130a350c6ae8ce31d7e26942de8f1d150e195432988fb066223ba852cbf3084627345c350a399ae16f2850c96b142a1b5a832c34d080e108c5c3909f16b203441bc8d43134a4194543509f8c1e3c6284ec92b125a233446a8653211d10e61af836114a90cae21c832b16d9426e0848cfe86570ee41954cff8c1a33fa84cc25909b241fa84bc6bb19594256049809704f9424e17f830904ed424647d8c0711de3fac25085baa11f126c2dc432b88720cac5b6508d8b4e422e08489638c1a17ca195c61b06563e9a285cd450d250cae53c8981081a420c1a681e914fe238453b89970852101c6b8846b07be0f744d683790656079c066815915fa24ac49688cd12c635cc15744398a160ee421c4e9596262c2c74a8b1ea113185c5a6503598822aea21cc4390a153a363058e64887310e47d34c9982b232641574439a06a10e4746508797a21fa45e750358c3640d2842c6a3176910362068215135940d653c8a77132e29fc47082689fb3185c732432d908e21141968fc484d32604841834d03d2263421484071fb63e1423589ad06f20f7c1ee833706560cc4134820d019a05647e7892b125a258c1578d73119a2b645688aed15f20f14756c74f110535ce357896c99b703447c28d4706f125e636182b90f39142e56a8a95161a0d344bc8429080e22ac53c8a7714fe35844cb88e107be0f747c283051682142c1d58fd9110a17ec3078b6112da17742f081f30aea11fc66d450b94fe238453b899714f22604203842915aa2a54586861b135a35c46b9850a92f3229c53c8d6114ee265c4bc84391d5a3f661d5834d080e0eec1ef8b41035e22142fd860f0bc22d82756c9790872229c746ca7f11c235c620381d308d925e64538a7b1dd229dc4cb8a7913022a5c587834d12f20b342068c31113635cc4d6837d075603445a08e8d1d5a) (ReplayFast.packedGroup 6 0x48561978f65108d415e82b84a4a4270b043ce5211885e0e226dac88f1b69483e2db837aa41b202419546c999aa274c36485b8a41707240e183fea3bb476c8ee81dca413206440b808ea40f08bc0738c9aa40b018c016802b028e050c08381dca4071a9435388c49cb30194015802f052e0a6c188834293d327a472c8cb28b77335c2dd51ff8c1e47861e388849cb31cac006800f002229644f491e1154621f41a4860b0eaa1d843a4875b110a2abc4ff8a11003e0eac10c91ff143e359c3d2889d080a39641bb8a9b130608e468e9201866e09da8ffc3ab13d24784551887d0692256c4c3837b01a22a4c1e28a9b066e47f611c8276a19b00b401590cca3f30cdc5674e2590fa17fc0688e251c7d47d62ff8ed8a3db086439983372362269c2354e5980ca018c8f64bf7911a39c24f4cbf713d22212583c147028606e40ee49e997ee2a9c5838ac713d2191c30891fd1cb23fcc5594e598022003c0068aa30bf6185c5218e590eaa2abc43c86a123ea47e44478a9ea3fb1d6c44151eb8022003c006872b0e7a1d0c3a58aaf003e3b6c4ff4bf7954e2c1c563800d001e004452c89e910ea47ac5fb51fb806200ac0338ff98a06447c2834e5b8bfa076c72d4f159a421a5a5fbcaa300ce018c33483ab0c8e0d244398011001e00345fb8a431ff221fc78a8aaf10f247d41b38327078608644ff51f9869225bc6718dc4a3eb0d747fb8a9a9cb321cc78a8aaf0d4221e42fe803100560044007800d003e1fbc45e872d1cf212ec280858f1cb21a4a7fccaa30bfa21d40318031005600440078067001a22043958755155e1d6c3a4801f14221fbc45e86a11cf212ec27f858f0b3a15e4349808b0afa28347748645108a05c41f78ea297ef2a8c323834910e60044007800d005e0f141e38a9b13fe21f47fc888b149e185c4408bf7155e1f0c89a4bf78022003c006875b0e92007c50887ef18e12c1e553800d001e004452c89e90c8e018c016802b17ee2c1c1ae8a9b1c6247d4551887d1fee2a4c8ed91e6a3eb21d48f551f3903622da583c9e9001a003c0088a5917ee21d4031806723ea22dc2c58b07104e47cc04751f790e60e4c43f8724960f0034007801114b227a45fb887500c6019c58391f38cf247ca583caa7002200340078a1113d229645fb8fab23ea22dc2c58a9f069200c40158067011e1a0440c8823063e196c2ce8ab71546224c35485fd160e21f44e989ef0bc2039c28084ff10fe0e9a8fac9e9001a003c0088a5917ee07248fa808f08922c1a8fac87500c6019c33b91f2a2571d243914bf7a25621d4031806717ee47ce33491eb8c223c22895c8b9116a0c8443980650062019c017844707ce023c44e8817104244ac3ef4bf7916a22e41908875151e01940318067160e112c0478bf70b0a19124f4c011001e00344f48a58a3d3128424f8c16a17b0cdc4ff4ff78bfa38fc61f906693d321d44f48aa310fa47ac5638aa710ea27a455185fd217a2a6c1a48ed91526018c008800f001a3fdc4fc91f323d221d47188119037e18fa8f9c87503ba06dc8ed863e9ff323042fe8a850042387453c8a7d1fde38846b0896d1d7e1774349856d1ff13fde46085fd150a008444686491c3a3fdc7f750bd954e47ac563887513d22a8c2fe8349150a00b4015802106ba2a7c43e888f1182101c21481ab1156438c1e18a7914ee29f45498d61132e3afc2f083dd07be039c85e813d0c92073434b51f1917a06aa8f7c5830c8547ae0328063113e47ac8f6c35d083147ae44f8aa710ea27a455185fd00c60044007800d15362c1c1f388b91c62476c8f48a4301e247960ed8e3f23ca27da8f4c02d0056479e30b813ea3cb0ed449291e381a204a28f0c8750c0e3c228efc60b14bd47760dd88b8a3b706f40ee51d991823f42768c21b1da1475e3e387c500dd47562f18e4b0e1d474e3ad8506a3a3123c2bd84daa39f13042618c089aff227444d86f1034635fa8e4c415082e47228e6c38b2397264c43751c99e3e01bc8e3c56311354716793865b113e226c20a84170ac601ba8e1c42107f947062ff8dd2a37f17fc0688cd70b7d46f624284daa3770ff41728402a3730c040f582aca31f1a7c438918f0da946de39986a30fd21b548dacf2f22f734d45244edb90f61a8c8bd8edaa3670e2c8ce842d11f546c650c89810dae46be43683769d633ac479751ad88860fea8d5c541094546a68bd86d4a34f1a9c1a7896c982b084c60a490b8d76242a8d2c6a7069e274a8d1c67b104a22ea8d0c1bf0225467e35e86bf149d46761c583070719466e12983c3052d4666064835106f1465e3ac91958096140a60fc6a9183d3ed64398fb4a327005400b803ea3232024391518f893217428c6cccf21b10abe0f382d1055d432e0a7890283d3009401186df03d2432c548518b924e436a8c4cce312dd461e197846a9b7b0eec6de518585e610628c1c7331db545961dc91649db7086476d5181824a226a8bfc8a71c361fbc5ec5161a2c22db28bec3851c3545ee6238968a2f3026404b884c9a2f1f5c68b5177a12a086459251758d6a1f0c01780310de945868b08bf0a2e700ec01b85e2a2e31aa44e9516f80b6277a8b6cc1d11dd45ae25087b120e545a635187a70da943a635990e8a2cf193c2dc5165911e10a48af9163a07622aa8b0c42922c2350c4d29050a2c310a444791631152)) (q (ReplayFast.packedGroup 6 0xee48358e59084249348ba8ab714221f9c0dc8a4714a63334470915f13f6110c56391e71151491e18e825ea0d700c4017906a9cb320d49269175156e2afc0dc80310022003c006802f14221f9c91e86f70f4a491c93883c31cb149c61178011001a003c50887e713fe097c19b8731063e211c5258e671bf222dc5635247801e003400881b913d20e841d483ab078a0f0c0738a4313fe0cdc39888471496247c44085fb0c222a8c8f1c1db23c548f63aa8abea45f08bc1d4520584be0ea28f3c011001e00344458a4f22ea29628eec7e7108d434e18390d2a1bb07b40f28376a1a70bec2354dd78d6a375a7a3ce610bc538c61ab89d298af21042394a9ba1a626aa2f4c5ff1c7d06e654d8e31158e23042178c5721ba06e453f88e1245d06e662b8f47152600ac0168a9b069617a455383ad1c622b1c21790dd0716039c09f81cd24be06e44608a8d150a00440078021001a38744578863111a3d949178a5913f2269c4d5923d1302358475f8aa30bfa2afc78e8697078e301c4ff926d1fd5437662b91dd0bd22a9c7188ac7153610bc4608f471526018c016802b0022003c0068991131a26c44d38a7914b2387444689f9247a2a8c2fe85e101ce04fc0e690dd03b947768f381bb1e8e2a4c015802d038a47728f3c5e91e8e2a4c031802d005600340ee811923bb315c09f4e318bd23d1c549802d00560044007800d240a27ec93091dd1c62491c22391e69c6349847a38a930c2a38c2923d273001a0044007920513f627a40328063116e22e493881c3248d49ce006926123ba17a47a38a93005a00ac8f3c11923cd49c64f4806500c6003c03380890cf2070c334840311361e2c16351dd80c64772917ca9b1e8e2a4c1a583ad00c600b4015838b01ce48bc09f526d882208541bb526b88220ddc16a846aa4b324bc20882b0a45f07340ee81bb21bb06dc86e52059e8e2a4c008800f001a481452e8e310c2a295a718c5e91e8e2a4c031802d005600348ee813f023238c40e288b8a40b0044007800d14b20044007800d1e8e2a4c2f48c57037221f455f83c713fe019403183d10832101c54d8423075a227444087a50eb6007c461833714ea47b49174c579e8e2a4c30b8abe8bd33d1c5498011001e003493585e91e8e2a4c083802b005a04fc0dd806323b6315c45c8ac6a1bb2a6c1d689e90022003c006846d1ba2101492c4c579e8e2a4c2f4810724da2a8c0068011001e018c015802d027e476c2f985a713f219240e6887d034e2a6c1a583ad150a0084460842f111a359453c8a7714fe26044c6896d13a22384840838b071207bc30f86231ba21204055902302ad2a3e30490dc8bd32a6c2f48ac7085e3d1c549834b13d20044007800d151e21a4446888b13f2293c2d392610c1e21dc48292050d762abc1e38a1113fe1cbc62b87ef2069494e2088378951f3d1c5478a9b0bd22b1c21788c100c607747a38a9306960eb4016802b027e039c1c591eb931a3f0653c88aa951f2a4c008800f001a49aa2f4cf4715260034008800f24d627a47a38a9300c6077454785e910ee00c4016802b027e175407385ef15460034008800f151e19cc4fc887d0d3e19ec04780631f822a6c1a589e924a649c44fd844524ca100c55b86c506360c5c448872723d6295a938c34b239b0eb42118895239949be1608402a4a71a7c0068011001e2a3c33989f915360d2c1d686b5156e2244437899324a60e2a2f4c02d005617a42f5813ea17b310452b4a8f951e230c45a920915752a3e7a38a93249a49b40318a8f00ce42f42028abf0c1e22d445c889f18f63dc4334526d8c123c2285ec06303ba494c7a38a9315360d2c1d6802d00560044007800d217a0e2c073813f24d7183c52b50bd8022003c006898d134e11ac52b8011001e00343078c41240a007c1e390bca4d30c5c3ce526786421152932c2c1088a100a931c2c708014986008800f001a295a92fc34b075a10b407c838aa18f0854863508190fa104c840525d839a04fa6e8c3ad0846374292dc7e91dfd49661fe89fa837300b4015800d0286051c0dc8118a4af1d2c4434f478022003c0068f4714ad495624f88cca48f107c1fe4f478022003c0068a59001a00440078f4714be182c9235253953627a40318011001e00342108423085e27ec56388b7117219cc33d867d1f82023c928c31b08053d1e0ed8a9b06960eb44f4806500c60044007800d0bb61804078925114ba48f476c85e1158e27dc6b0899314160e2c2108423117222dc4fd858b1f821a042018089058e202c3c5801f1136230c7a3525195364796078860123c9493e71c891aa49b0044007800d14b1335e06885ff19ae3712925c88511021d5c1e452498022003c0068405113e2962923c11b19cb2214672888091131d6c444524584ba1ca2921c7ff11f549064da88e5008e0344251523f887603b41c5523d806200b491dc65b247316842eb5237911a22ac311842102920ff291ac7411b3148ce3038f098b3e3c22918c6a1141d48be5578cb9156548b61c5922b99f20de2914c4790a35489e4e084c6a44b03e42f0522398260e3276dc7331db5315e11c83af18ad27a6008800f001a27a452b52218fce1aa46794d71884e35c290fc7f5115d0616238818508d548762a285470b71061e90d846d030e060c2de521b831a06242de52198f4a383a90bc3ed0589) (ReplayFast.packedGroup 6 0x84c1a7837a801f03c4094400d801a2b1c4608020801b0044007800d14ae00ac0dc802100ca00bc3a488c31576204445b8e5908920d046ca402b8022003c0068a5700420044007800d005641ac0dc802d0bb62adc4f48011001e00343ad880b24122204362844b0c2221dc45c86790b6100ae92681b9005a176c0328063006200ac0088067116a22dc7d58e59088615f433b841909fe227c3088668805b0034008800f14ae003c006801114be40d44618021811e008455f83bb152649cc0168aa280430044007800d14ae023c2fd81b9004203fc54b402d83720044007800d0c0617f45498a5f078a4332010c08f0bf6221455b8aaf043200b404781b90022003c00683c5148617fc0688a5f24662844943872f12a626940108d670f4a07d4620801f066e09f4093847283eb0044007800d080a4a3a010cab7155e21ec5468a850042287450f8ce3130e0dec1ba8b0706a20d3c20992490c8e47a42e0402d811e0044007800d14ba17ec7848aa7157e17ec0dc860115260f14016408f83720044007800d03ea023c9178a9284e71aec40f9212811f0034008800f04e6023c5598a57001a00440078a5d19ce18443a491fa9d4706fc08a4ce78c223272139c0d1156e2abc8cd8011001e00341398411160e350c4d2908d13fe0cc4543427381a22adc557887b23362a34008800f00420034673821904e6279c4f58c47130e0dec1ba886d080a104c52c91d3156e2abc75186dc84e7034455b8aaf10f616fc8cd80d1156e2abc6738219240a269448e81f50236099c1e7887b011e2acc5468a850022003c010800d0942127c8f1837b1306311c9198aa71b8a191c32a88ef03b62964097812901d6231444f889b0d4e10143d2847304e61b5a919c749006200ac269860b0a05478e55b8aaf10f62a3401091e30b7a19544775205956e2abc43d8a8d004233546a1837b06ea104c2df91d389424a12673c1f503720044007800d19ce2a5a846c011001e00340dc8ce703e9023e0fa81b90022003c006808f19cf0f0c52b4b078822086c1ba408f801a00440078ce714ba2adc55789ff03ea06e49308219078a290c0478aa70e5e466c5468a85006200ac01081db211a32942f085dd01d603bc25d84c120ba2c1c3088a0b0a06232c3ad8277066e007a846c00d0022003c0dc81f524c20f1452181db13fe2adc55789ef1ac234d45058d670d2e1e949454ce78022003400781b903ea49841e28a43011e2a9c4ff919b19cd3d9e07383a899cf03440ed928713de2824583c1f5006200ac2ee869b0976163c27f887f0a0106d60a9842703692a7e198821704ed023e6738ac703720044007800d13fe07d48cd80310056023c3f78abb157e0f149198a431546076c06892871412182c7b391d2811f2a7c902908d0ce2023c008800f001a07d48cd81b9160e48be1e28a56a11b2a7c90285a7037207d4846808f0732133c2fc508da40a07d48cd8b07211a06e2583c00f001a00440dc8ab7155e27fc39786a113d2290c1e7923315460344943891d14462c1c917870aa50f2adc557821910f634d46a18d6721b20dd41bd82dd08264a1a673d205153e06e42218ce6953f4814008800f001a27fc54f919b156e2abc397887b15a6350c55f8011001a003c203860b037207d41e28a43134a260c629928d21be2b1a946c5a703722adc55786a10ce617c42f984bb07323d0c38452058022003c00689ff240a2a7c94687a500ca018c008800f001a1064947c89d14b14a3655b8aaf23364a0a944c42111714a0e203834d14cd48160068011001e27e455b8aaf13fe1cbc0dc92050842110c563888d10f608649418c91214e2852941c00f001a004444689ff03ea466c0dc9261078a48cc5218aa301a2409455b8aaf043221ec3508a8d004234d466a8d4313a643642de83750a9a127c32884112505481600686f900c648140b9928d0022003c00689ff156e2abc9448ccf1acd4a3600680630df248140b98011001e2adc55781f503721e9443d9289130a338c55f83c52466290c55180d10b7a4a2e7168a58a5130044007800d13fe07d48cd8ab7155e06e44f4821924c20f149198a43154603441ba840507f94a1e55b8aaf151a00842a69285893e4a0e8f188eea40b06e44f4800f01120444902528182220ea2934c25f063e49a28f1ca8500420d441a788c483eb0044007800d03ea295a8efc32508d5396672c81b8811f06e4220843f011d2c1e0dc8011001e0034073810923c6290a0fac00f001a00440dc81f5154627a444288831a52290c58383a3074a1d843a49246960f076c068919b0022003c00680e70252246c6ae85e123bd00b6031802d00562c1a93fc7490a0149f643588a683eb07d4930527b81ce10841d15279888622da93bc4310866308293ac88d115549ce81581b8a19b06e430790cca337003c006801123360ee44ff519b957e0eac674402f837200ac017874b233549c631e858b0f3548f64108677117545d61898342956f0044007800d156e295a72cc4490896023a55bcab70022003c0068e5920d7230c00f4e5980620044007800d005e3c1c3e68a58956f00c40178abf249a2adc55d87cd1e0d2ade55f923d110600bc018923d0dee1e949269175156e0044006800f157e41ac50887e703720f0c4ff8731066e396442351e788d6457e47089ea9cb3003c0068011157e))) (q (q (ReplayFast.packedGroup 6 0x16bc62552a189321bba94fc42f18894a76298863c97fb1d045fe516f866e3a7e74f846a9ca30cdc23946e18dc22cda62bcc570d35381e24884da9bc30b5c2354ddb87520a241d14dc582de10026e0c1831ab345bc2ca4c9f93b21652370cc9f164e1acc3aa80a101361adc04086e10c16136c28086e5024a378264fc6e10c22327c6e28b330d8e1b84050809b00c2463c305875b1ca1327e7038dc516661b846ed869f0d761d0c5978a17193e39f46e08611167e1f9458d888b10f23562703c6e10c221cac36386e10142026c030918f1c0e182c7284e079b8a2ccc73e871b1c0d37163708dc50e5a2cac35d8e850c2e184458f8b0b163621e406888c69ca3394424885009d731f7c6f04dc58dc21a7c43d8dc51d721aec305929c9d732cbc50b8eb8a53b37143608b2b0d8e1b8409286111ca21d845878d6725371e946f04dc590f61b1c37085fb024a2b2c0488a8b143a287c67189870c222c6c3058617163e2c2c6e280d10caa16fc4638b3b0d761b0c36089f51ca2028c3b08031161e227c1de8d32a533185c30880e4a31f122c25c4e2b82de190a370c125110238ac3708de09c5722141d588810e5604944388b271676227c44d84050f4a21ec7158b1b0ba6463c0638a1f0ec2261c7298b0e9c572c9c4408d411666049459d889b0f4a38ac59f805f00c21f7c35d8b2b0d82028404d85b309721d8427f8b0f0976359c61b8a609ceb39a44544e2b910238ac59d8125113e221444d805f106a018444086e10fbe1e1c45b8421164e1e9420283ab1bb621ec8f68e749bb7376c59d8b37024a226c3de92989bb7376c94cc8c316654a5e34088b49bb72cec59b812511364a5c42888811bb631e66208b1f1dc231e45935297966e028404f875b10bd4a564e9898b18894a4e44f8b3aa523402493a528f9ea60972946c0bf02314a2e04e809b00fa051c0a280b302314a1e46681b311fd380e03f807d0102018458d85dd1c06126425c841d0b721224324863d16454a1636d886d06f549ce3ae92618786220a926c7a70ef5491e1d2924707452b3e2118353159e43ae87583dca4930b0c3d04a4582462912919c36306ca296a918c351182d39162ff8e44a45f26cc53e521b8b3e181c2e852178aca068c0375209832205ca902c31110b523d64e88879111a187c31188ab0ae606c4053817d061623d447f8c07125a2334134815706b2274a8fdc4151139409e314861f0362060481351ef913e226c20b83d4a11b28644c0908d0db5478e1288722a053224481451d796260054009801714b5474e5cc8f0f17091b6601480270db147463918721099a096402146cb8d9642328e4c5a123de36ca8e2c5fd10fa034c8668d210b793e5605f8f94a35f2c2c00a80170026290a8cdc34b10f648c28c9c34b075a0e228bfc5930ca61a4a866c1d90caa1a5a85ec87507420e940e28114a167141c8e88502a16302e40705099833e037a846c865235d41fe45c8f95075140d681a8389071608e40788b4e94eb0cdc4618a74a06b2ecc8aa8b8aa01f017c02e844308313f1e19a8c209f7711dc2ee400d801a47127dcc00d23913ec600691929a2f003468b4faf801a475a614c00d185135fe0068d7e9e4b00347924f99801a42ca78fc00d21313c26006907e9d6300348074ead801a3eea3eec00d0fb9021600680849cb300347cc4db1801a3ee2041c00d010500fe006803e95d700345754087801a021a020c00d0081321e0068fae808700340214ae3801a2b8a618c00d1f8d30be0068f1e8fa300343e847bf801a1efa615c00d1b610f5600683d4982b00346184c11801a321a037c00d00dd2b1e0068c2a957f00346084abb801a30ba55bc09115162abe06881db160e04bc8588aa391ce01224f4c1a3032e0ffa107c20f0c22295a107c00d155e27a410789f5156e0f546088aa3113d2ade43a89e90ba62ace0cf889e955f27a443a911d14ad2a9e44688a695470bcc43a87df1e5212c454bc5d10bae184c06f49e994ae003410789f5113236c400f865b007e010c6508fb1118627e43328c29149e224478f87d9140a1e9404280870c2222047328761142220b44ff87e7116a2954758917e841f083c52b42178c2604fa107c217003e27a4461820f14bd27a6006887513d1083e006889b0cca020c33181dd010e085c2ce865b0c8e007c01f8043007a083c30885050ec227fc19b813f1486076c30083bf0d2e284c4708ed308e52a4e2aa8532951b0b9490b4a8585d60d0a4f4c6071f5d085e10b889a926f06540b84217801a27d46d8800d010e198c32d853313f227d478f8647069221cc01989dd1342101420a82e513f61e8444a8a4f042e29544608429115629dc4cb89d1126d085e00680870cc6196c299887313ea3c7c17287a1149e10541b389fb080a191c85e800d13f222541a4803313ba26847d888b91d9610841c88a111bee1aa44b6887b14ae3ab4502420f834219a42e785cd09fd07d617182c4824f003409341b9832e05ca093c7e50fde2b8c508408f8b3a13fa033c433115d00c6250849f182900be3508031005e0194033402f992229ac0174067a0ba301c13b82d711e1019611b90930e15018e07785e08063085c017c20f182d00b62df82190022127c1bd837510da0d4490d86d7119a0b74479402b89661402010c00d008200fc1a4834b069a296c46c89fa8023) (ReplayFast.packedGroup 6 0x287c47081db13ca227c6dd840508da108423982fd130e017c02e84191c0608642f28b0e9c071b841bb837506920d2c068887716262c6c2cf8e028bcb0a2450f8987233228546ae88c716562b2c0488a8b042633a41e18b13069610b41bc80c701a22c6c76a8b1f0c02473c2f24c7988da11cc17e8338851331e41448b331d923a3c4408b3698f32c6c1448b3316762cdc31d8b3f1c6a31e46a042899676231c595872d13ca2cdc44d87a5118e2cac350887b1ace324436a8b0f041633a470c83c30511386604f809b0ec20a52144c499118e028404d807f01020994144801d1102182c26d85009b770eac6dd48c79d222c6c3018e190c762cfc37088c710362cdc7428749163e1c8471b8b0f1c4e2c4c1da80f106960e347308e4c9c6f18ec59f88c710361b8459b87490e4212ec6f28b331d0a2c7c71b8e91163621e470c83bd04321ccc74a886d0dae287c4ad92009d2b0344301837b11bb25f46ae85dc918f3a4458d80d1166e2c6c43c86c70142026c0308e850e922c7c46388dd0a0d3a466168b369cfb0d2c1c64a458d4e079436b4807948a201a71bc63b167e1e9471b8b3a9c9b12ec26985e3163d38661178b370dc218ec59f8d910d8e279402f80610e921c8c40d8eb89b2320446c84c4d92fa0dda57bc01b01bd23762828485097118ee31d8e19166e237458f863b0fca1b8489448dd8bb62cdc31d87e5189a230445288dd1c9a389c96786e10e922bdc8e848dd9cfa2c2c626863b166e1f9446088a50dc201fc03e8081163621e474892cf1cb6192459d8b2311ba2cac43b87490b5e4742748ce271c3139f66268b371cfa406c5954e7da57a18ea726cb2b1c9a3baa70cd2bd1655384616b82dd08e5339e47380468c772cdc626863b1c32389c5878733166638446738b1a9c23313431d872b1c222c7c70c8e27161e1ccc599887b11060f1458580d11cfa327440488c69c33313431d872b0d8e017c70c4e118e561b1c02f8b371c223866595872f161e0f0c6fd92b5045538467428b368c7718ec59b4ab78d421c2a31dc8c1156e10a458b8c4d06ba10841c086c70dc22b2c0488a8b1c222c6c43c88770c7629e453e8a191c4226046b08ebf1c3217f482780e707460eac1e283c316162c3c72d80d10ca600b231dc35d0dc221dc1ae88a50dc201fc03e805f0102229c59d888d11162c8c59792bb0586100c31d87a119061ef44188e2704b2390e11682089c33230458f8e9503b64b4a708cc4d1c22167c96b4e11989a0d7437088771c070d7403e85a10b4a168c72189f5080607fc1d083a9078a045255bc8c11c322cac3508b37257e2c7c4578a7914fa2864710891f119626046b08e671d7e1c2425d84c3098221ec452808100fa1a1c58f8b2b0d42028404d8ab71636184470884ff0ec212647488b0e956f049446086c71596024454585b3209e17f48668e030c2e2c2c72d83bb00c603ac329802f156d4afe59b8c4d070223042ed8e9503b64afc53e8a7f1d7e238496992d525af1b8470652d59182441c58b52d380fe01f404085a70b3e2c8c58d860325a3192434b52bf91821b8403f807d010222a46da888d162e3df45914e19989a38645878e27166d386670c8b3aa09f17f42f04e1991824afc59b8a7f11c2279444f840510f638641dc904f16654b3e1ae8b17259b21ec0d552bf918222ba7bec35d1e7131364608b13189a2c3c95f92c916563df459b52cb8f6623ba964c3b3085e1a8439782390e1628ac629899314f6484443588a89efb4afc5898c4d161e10bc46092c910f63df2964c73316663a1464e8b1f0bf6185c58588af258f03c4962ca79258735842f04f7da57e2c4c21788c11c323df45994e198142027c73e8743193a20244308a17165e1e943518e191dfd3df695f8b13085e23047be89a3199a22ba7becc4d161e0cdc95f8b3b13ca2c4c1d9842f118211ac20288a10f4a211c7be8a4b10d24b0650c82190dad4afe95e8b2b0fca2cdc59d8e7d166627945898c4d161e0ecc21788c110f6226c44f87a5080a47b295ecb3b11bb1fbc46e8b32a5171fa47becf7d1e5d3136050809f25162ccc62687e5166e1d7442f52bb8b5e16b44fa52b5813e026c14d81f7053136364608d8c989b2cdc9458b33162610bc4608125189a3bfc5978b3b25571ef444d4c4da5162ccc3ae8b13085e29e44c68981024a027c04d887b075a0d2c8c992ab256a08bc58d8b1f052a313476a52b5813e026c1d6834b232631141178b0b078e0a62955c98d1302027c04d83ad0696464c11782950532082c1e38e7b16154a2e59b92b525164aac58583c70c1e4ab2955d28b256a2c6c58983b503b6180c21788c1257629e453e8a7f131a3afc47090cd0d3611c42c9859125560d2c91f52bb885e2304370807f00fa02046b288af111e22343f287ef162e2c8c59585a70e961c8c43b8721049a0d9426b89f4a5174ad458d8b13163e17f49458b0b1db238fc43592b99ac229e470e528b878e185c94552b78e96099414852b5824a2c4c21786e10142026c02e86110ec2141444383ad069612ec1e38b0b256a2c7c2cf8ed501be02dc43b52b58c02311473085e4a56720c43ce52b1915606cc2f052afa4d63082956c09d013601740a381450166038a955cacb01222a2c7e3c32f1f8d4aa639e8882a54f1154952c1ff08054a8e2d688769a4b35746668d249897)) (q (ReplayFast.packedGroup 6 0x127c767521f912247b685c88e2a39f180c0ed8f159e2a39ca8dfc24f0741380606883bb1c0146de0ee81df0332012c0a151b19e92012c0ee8199028546b60cf841ea3570eb41a585fd0e5a1a848cd886f12d2274c8d284c30982261c62989ef084610ac21685e111fe01ec07b8c59119a259455b82130fce49641bb51a78786100c0ff825ea34b17f4507886f098613044c98ecea33311248cc51a18cf6467e41088b4a333208c45b5183864220b28c0c3ad0bfa0d2c07880d103b631146f48128a2df2dbc8b5cf5916ad456e9158c44a267017400a801700262962883c5030a0a156c25c50fd838a31ea871c219064d43860258298a1bf0c7c04d50bb822217ca04dc05d013542a602e867d1f96005400991d7008200fc1d4432990f60ca2841c731244140c643d9030a0cf099c7fb4fdb90f63f6a807c7a7201d3f462d98fd0a0bb0ed494f4e2586963892825c8bd1c353a1e1d88e869d231ebc7484af390f6460a415c36115e520a602e819300dd19ae414808d1055199e333806b0cd53fd64328ff49d2721ec7494c579186315a364c8790d9140c61dc91ec9fb7223c7ed4d398c0234e2816c87b250900c601380309cb721f472d50178076473a807c8bf236d3fee2ff915a864f21f41934ff7914a06aa7e8c60321c13f1644590309f7b00e482e4fa5911e3e9266bc87d19ad3ede43d91b09f4f21f48df4f2d90fa3fda712c3b11c493c2646090de9deb21f48714aff90e62bfa775cab120953b9e1e88fd09dc31a8c9264e7b90fa39ea768c88f1f4d3b261dc92829d7322f490f4eab877249b2751c87b234d3a56399916a9d2321ec7684e8f90f64692742c8c1220d39ce43e90669c9b225487e4e3790fa44ca535c72f14d538d623e8ffa9c67120480b4dfb8b163eda6f7c6a91bdd30c64388c3094cb1b0c5324d938ff23bfa008c87b00212cfe4468cf4967721f485d4b3790fa420a599c6bf1f792b4e43d8ad2965f223c7964b2b8d864922593c81b21692c7e23c91aa96370d748d64b178d6e40b2589c31721512a361028a8c83eb07e40fa4b0f81764682585c6bb233d2b2e281857b0a0d2a2e02e80150026005c50849f59b260a224cac0bb1d451b861fe83a9037e3bd408a428980ba004c00b801515c504965b6825317b9028602e899481370054784407d9756413c5dd405d80ba2c9c71a807c80ff089c37a407d80fa01fc1dd8b371c9a2c2a03fc05d164e2cec59b8ee11666230c7398b1b00fa393458580d1024a01fc441889f07861014587837501230cdc6a1809a80ff01f402e8b270dc2082c37886f30512126425a8b331636024403f837106da2cdc43e88c31c9a37ec5858b0f0c060cdc71b809b934a2a1a048c05d164e1b8437984b5163621f403e8499130a338c59b8e4d1616180c6e9407f80fa017459386e104161bcc25a8b1b0de22cfc5978289166612643d28b37210221f4461820b159602445458e4d1bf62c2c587860303b6034493683371c6e24744d28a49025204bc8ab81b304e20cb472487ed1f8901f659b8b131676017459386e10142026c7398ee11666230c03e820b0de22cfc597807f1616185c9568505078e12ec587833713ea2cac3988e331442238a4fac07f161601745938617197101fe370805d164e2c4c03e820b0de612647428e73163621f41d680d103b601fc3058b1f01e216fc0948081924a27aa03fc11b00ba492c593407d9d0a01745938b3b1dc22ccc461808100fe01f47398b1b10fa0d2c1d686e10142026c74a89a71d2219245918e8f161603440ed8e7b1ba2261458b8923025203c458f860b1e72141c1b28363095627d2747ce95149601745938e731d1d3a5602e8b271ce62c6c43e8125130234c47134e9180ba2c9c7398b1b10fa0d2c1d68a4b1d220c9c5854e9180ba2c9c7398b3b1d1f185c95683c7161e3a3c65c8b2a9d1f01745938ee116660cdc46187311c664602742c05d164e39cc58d860320c62c2a726c05d164e38f61e291389c6f33542df4e358eaa2cda719c7a5167e3b9c4234e27875a3aaa70cc42f0472464a6f6c36310ed37760e98ddc9bcb07dc3924493892614ca59fc05d164e1f0c59d463b86ba110c1d0429b8032037a144c05d164e1f3459d409f81a20ec41bc409d885e464a030c20104b9017659d8b370c762cfc0308c41163e38d402e86e110ee21ec1448b0b013a026c03e809f1c663c64946813e813f2cdc31d8b3f00c23104092889b00ba1b8443b807d010237b471e88810b42214494b406196662cdc31d8b3f024a227c202806110f6027c58782190e660a6c1d591b1134e292c461916e85372cdc1448d291615027e59b82891eb22c2a030cb37024a4a6a02fc48d1f69017659d8b37024a18ec59f889f080a226c3d28e1916260d24363805f00ba01841d6841906c60f9c115809f161e299c5958de523e61f7a04fcb3705122c2c04f809b00fe0f1c95b829a9c332cdc092805f00ba0d7420c92929947328c27f4e038c26174a6ffc2c30f39332e2d38cca9b7733542dc4a1784960e824f2c01901c5231e2118dfe8bcb074c17ec42d08d90a2643d8b3b166e0bf431d8b3f13ca0a2450f8987118e2cac02f805d1136227c3d284051b76230c5998e3508321794589834b06ee299c50b8b0f0eba22022f2c4050c762cfc1448a1f130e49cc8078b0f0432380a17ec289166e) (q (ReplayFast.packedGroup 6 0x295600a8a54a3db1aa48f653e98b42472460c8642a7cf196c2d08f9911361f0c68b8195033e47243218c190bad4f9640d88ba933f1acc39087290e82097221ec99f08794b5696a8470a7c71acc3a08722a03b053c80e53e1863a09729efc41d0a014f7633e93dc997b3af465e867d0cf64a0a9eec67b01354d7e359935ea7b704041e753d986c20d7c10753d78d661cfc97b53d586be096479583a1020a0f3a9e9caf30f4e46d29e8c1c306ba100c7b582e5058d4eb633e867b279e096c9d6887306be4ec439453ad84b60ea49d685ef16654f3e1b0801304b64bb29e6c04107514f2e1af8082a793104c23953c788424f1681b8b90a787260449953c18c9239ca9dfc819116d4b7e30292dea77b093c1d453bb8892112c00b40df8baa2bec06f53b9849e0e9a607c74d181d4ece1e093b2a76f1d3499f53b58896042c1d4533f904a4cfa9d9c44b020a0e9a9d8c4d700854ebe088938ea75b4a041d492ed271e4e4c9d4803ea503112c940471589b23c8421f84410e294eae86f872497fb1acc5fe53a989ae1ca29d3ccbd021e4e4a9d2c31310b92956009801714a94e8e2c581c906420052612c29d18494e86409881525050bb642f885705da0d027e5c67d0222112c0448f2b0e3e3f2c2fc85ab01054e7e2989302a73b005c009801514bd1c5699e82890e2a21c42fc539b84b63c7c2fc53998c8e37ca9cbc299052e0ba41a15395904222ea9c9c6bf0d7a00fa9c8c25b08920e829c7c825104e4a0a7e5cfcb0b5217e29c6c443117525060f2830105a22502544ca890d314e2e10081fb05294e260788e00a70f1e7c3cd82070589490e4009242a70b3c2c45b881725054e0e12983a4a4373b5490d819f0ac601ba9c0c63f0c7a059c294806e928309144a0821c9d9f26344b686ab1d9d4dfe43887a315562c4a9bec5ad0b5e28429bdc46b1a8e0dda9bcc3c50786013276fc6071dbd3da620a8f68a6ef1d8430883c3110d4dd65dc8b5517d62e5c5c18423118634e29b9c89311222e329b8d0bd049601029b7c6111a814db620284071a262e429b5c2e505914da66ea912ea2af230c8ab4ef384421bca6fcc7f91de637e28abc33722ad4d9e569887b0d42346a9b2c04d09fd0afe15f8014a6c726641ee5361904e22da9afc73f13e94d7643886f5096e171c9adc8a126b3105c9abc41500dd4d5644f889b26a7105c68b53518a2230829a7c87119061e7455d82f30ab21f8a9a6c415185d4d2e43888251176161c3944de185ba37829a4c3b306aa08c4908534782e601bc0e08415268b0adc1fd5343916e22e418d858b0025485e06c8e0280bb017490b51ef80ba47ba006c05d00193ee602e8fb89f6301747d84d1780ba345a7d7c05d1f5d30a602e8c289aff01746bf4f2580ba3c927ccc05d1f313c9e02e8f269e3f017478f4eb180ba3ac2756c05d1d591f7602e87dc9b6301746d8401580ba0052009c05d0025005e02e80169f9701747e54c2f80ba30ba3e8c05d0fa13c8602e8f208f7f01743df4a1b80ba286a615c05d18550f5602e83d4982b017460a4c8580ba3212608c05d1821013602e804c98f7017463d406f80ba01ba563c05d158d2afe02e8abe9577017455d41b9838206e29a0c74510264cfe2688726a67b017404d8013002e005402187269b2320446c8872109a2028271dc3c11c754cee3de879e860b0cbc182884a8cb3017432e865900dd4ce6177822aa66f0f0482650d580ba005c86a4dcd80ba19dc33c8dcca6670174999867d0cf6004a99ac8c911e20d3c755533380ba19f433d80151f96295a998c8b721be0ea2997c05d185e1f82996c42f17dd4cae4339329885e0e2a6acc69322863562993c05d0e92140427e861700994c9602e8abf0f394c8e2f885f90c1a044a990c05d0b5a01bc60a85250c794c7e02e8417082a0fac0378c150a52190286bc05d002e435a87ec05d074a1c9487e8722a63b161498dc5a70c8a332c31e9319832e4a3298bc0b302253dae0e48f6aa62b30f486c4457875e08e439786a110f6086436d8a15143e304c4ad8987071209dc22b8376a62721cc3928e1726230c7c12e530f917e4c3621788aea6174c14984c5af0b5a2962983c86b1db14c165fa888d17914c0e3d0879b06360b128a9c33522a54c0602e80150026005c4fd52fd8f364bf43cf52ff921a245297ec6c325f70c6416252f980ba1f345408d7ea5ef017425a90c90dde1bcc57d856505e201ba87cc87310e2071c87c52f58dde1bdc28386b90096089a979c581091a14ca978c01d0a5a0b1a977c74b0e4532b63a68caca5db043c1d452eb84423efa974c01b02294b9e41388baa51b06fc94652e183924b82972c73b0e454b8e39f8722a5c3070431f52df899e17c296ecca51d9d25064a48940a5b723bc47d834b24291866025861886770cec42e410d821a020a96cc1c501890a3e02e828f00994b5e0578156a5ab074c89752d384b61c8a967c435257f274c53b88b0a57b0bbc1fd52bb8ff24b2295bc5570a694ad62fe86929beb0eb46fa52ad971e08645ae529f875a0ee45ad529b838a113294bc6450c7a065c0b8529380d219ba946c0bb02e14a1602e88b921fa22d2941c05d00263ec292cc6a124b149b63508c6aa4b31c24397924d8e5a2daa924c5530c8a18f40cb855d0cdd154e2bc85530b3948ae20e86450c7a065c2b0866ea443) (ReplayFast.packedGroup 6 0x2b9e7d08ae70dc650dc4518f7f039237ec44d9132a86b169ca3e4f7f9f422b9c371943711464a743aa942714ae16bc7bf8012a84f070404185af0c7d2b9e44d943511463e8457394570b4252ac0099427239152ae4518fa115ce52a62548a58a90f1684a13863ea86b228c7d08ae70b420c84a538c050a52021427a85d306260c6444d9487286a08a2573c41d2862529c57394650c7a37ec2c5918f00da4bf2573c41d15ce005c32184b910e201b498154a786423f3497e54a59142105420b84b300dd528e0b78a58a94351b47348d92a93f312ca40863ca93b004c2c18e2b8b5e38aaa4dc8ab14f2399ca4ccbe7170a2f7c8238b6ea92f21f45d554958bf217c43078b0ea92720bc1445161972e45845f954919fee2e62a47cb991fee2fd2a46cb910fde2e52a45c677226552265cb834d07bd521e06d841b05ea01baa42ce691bdd520e02a8a909f4350fc7d04399869a101c1ef4147827e0e640a3547197322eaca37c87d0355518e046844c9f433e842d0947111464fa40b794810c7a0fac45083f528ae520ca37946308a951be222946ea907110c2d08bf110ee122c72c8607190d520660c8487010d51fe43d8bd4a8fb19c400b8013190d51ee05d8114a8f32f9c3fc8bdea84f064ca1354719f424fa40e081930b42509a7d0c89b1f41512e6438e589f433e84451944b28e149163a59244a8ef004c00f5471a8e251d624c872b070951ce1fa8876a8e31074a18946fa8d244caa36c239183d3e867d0841d1146403c321816f07ea518ea318084a8d70eb45c15463891621da7d0c8a31f42226c20e943108a61074a348ae728c551a633b94678c7a51962d685af010d518e70a913295cf005c0098ae709710e165ea8be70d460e12a30c93711413e8644d8fa0a8bb21e45e9544fa89e223c4458b92a89f2e6c4498be89f43512c7d04193816a064a7d0d44f2866108424c872b17e21d24a038bf528ba51447d0544fa8a211245f887490ec2513aa2dc8c317d951465cc889317cd513ea198b9917ce2f7c5f68b8516de0d4c841544b8eb62fc2807c5ad0b5e02127d0c8ab14f22864627d44b17a9228e6278fa128ae0054807944f28a2228aa27c6b90dd6513a451d00f189e3e84a2b8015088a4fa41f588a10b420d8c21f84210932228c630945b0eb6517e5fa945d917e2fb2a2dd40728721caca08875d28b32f545fa8be717da22ac3d3887b2801228e8078fa111464fa2807cc4f1f42515c8078014a8af07240e08db2a8ab0e64442545390f61b6aa24d44917a9403e80794518d8650da807c0891f42168400c93e90326509a7d0cc4f1f42403c35c86eb27f6513c00a816d0392190460c82c30f3a1cfc3a88830a89f0d8c18e9443857a08229fdc445088e0052807cfa106c6313c00e849909721074035806d165613d427c84e127f6072400a80a1057a1114a2187610eb6403ca228e42a01f50cc5fa8bd517ce2dbc8078beca89b50e4a038bf5288222ac53c8a1928971b54a24cbe70f4e2fb2a21c1c9002a10fc22282bd01420d8c00c8bf101c65114104822d051a510c08c814317522fcc5dc8b8316aa511e1a591f4a887169ca21544590e2510e45083eb0c854fee595872b27f619040b6801506421114599940717e21d6c1c2544196ca2f345e78b7b1b2639a4823542f974a2dd45d08ba717462d7c3f492c89f43007400c942f10e21b8c25c841d00d63e8431e542fa85e50fe3aa93fea87b223c5cc543ba87621f45d4543b97f22c2c66a8ba91ba62d52a1bc32106321e72a17cc4f003a12e420e806b285e01b4a1b5439a6b62fd2a1bc89b045a50d63b08bf0a8672f5443c8baaa85f50bca18c1c903821902a17c019002a02840b883190c8621d4104540f8896112400a4c4f989e503c27a808b0b4200648e481930ba550b65cc92cd17a9064e0c98170a8571ae41af8876a8532fd45f38df917bd509e27a85d2a84b1ca4a11c20110ed503ea0786b90dd644d49ff53c5a78a2d9aa10c143028a0664071541f8d521c2aa0ecb91220a2d3aa0dcb951dea2d4aa0ccba50d522e8aa0bcba71ba62d4aa0ac4f509c217c2a09d13517e1503e627808d0116007400c84b9083a01ac0b884531c2b19dc3204c4f989e1d6c70a540384322da29adc88b17cd3856a018e14825704ac5f24e15989e1d6c6278751189e007425c806d0ab61d7c9ad858b011a0d0442e4c4f86c64ffc62785a123920fac0b383f70ec212c40378e15281d50465ea8bdf16de2e1422bc34b08ad503e046834505e9313e9ff8755189d503681d9156a8172fbc5ed8df917c550261318208989f4ffc62784990e5610745958749280e226c1c2cbed17ea2f9c5ea8bab0f4e21e436a83852095501e6648bcf0d522f32a02cbad0bfa2ef2a01c8a3239150061c286d4a7ff226c5f8535ba6b62fc2451c3eb11462fc2627c67726b62fc43aa867727fe1684627863ca7ff007433b935b17e2110c1b1808d09721074036863d0c821d243b0887107ee098c72153fda7fa17f43008b46a7fb2e743018b48a6b74fec290935aa7f719041f588a09617262c5c18b551d0e2ee2508c41700dd049e09387ef0fd22c2c50853f998a20e229fbc01321a94fd62b2879a9b6301bc2948db0a7e707140df8402a7e306fc05d8118a7df197476a427984320ee413c53ed8ea2340294ec5ad25394fae11b87fd0e15)))))) (q (q (q (q (ReplayFast.packedGroup 6 0x3c45c254f190f62f4aa77c42f16e553b63b783dca9d71b0c15f879ca9d31b0c15c87a0a9cf4b248eb53db87520e849ed803ea9cb17d443b810f0d8600faa71c63d29aa190aa6fcf731155536e21a8b74a9ab070c0c954d189821772a66ce6911613ec60098fb101360ea2a56cb550c062ea2a4dcb99086a2e12a39cb8f17264ab435186daa8b310a45c7544d88522e627b9c4291725228e5f8889b0dd7196c6cf444f8cf244ca1f3c01302e1051e39588a3028e536c7b985ad090e122c2279457289a1bac3a7873d0eae3834a2c947307ce1152a4cd4990fde1fa45ec549997b61fe45f143e786260f9aa39c421182a50e45fa945f293551367b984a9028e3dcc22785ad28ae122c24394db1146158424c875b0ec21d24395801d0b5a5164a268e0d28e650cc5fa94071efe288ca4c54739c1a105422a94dd29a221daa26c421182a01bca1981670346498ca2f944ca8b316b4a6a94729ee7536ca6f945911461584a6d875b028e126427084b90b42196c32c84f10ec21d2415d8f73299a1b0ca56852f28225386220843f226552b63cf8321295a162c6aacd55010d3dce22284471ee55166a6d945929bf1b8c375913487cf0f9c43b545991461584a6d875b028e126439584b90cb61d843a4945908865042a2cd45f2872501c2109458a9bb0c6418982f4a4c710fc1ae9262889f122c24385ad0f4250dc60283f70c8a072422754db9146051c5f894d9a3f63052a6bcbf922d32ea4a2e8fa117a62f948b48beaa9ab111433b8016a8e751cc32254d385761e82a2bc1c928ad42168428bb0a9a30d8c1144f73a26619dc4108f72a99f19cc7b854cda86e0aec3ce87a10a5e20c2a65c3f70c8953260e29282a9432fcc5f28b6d17ba2faca508b82a98f2fc4a0acc15082a3e621f3c3f307ce0bd21cec6732829051e1ce8755028d531660a8bf0a8fb18b43cd858b1061051e0a3839d114652eca3e54b1a87a2fd2a3ec7590ea24146a619412828f051c1ce86e30dd6228c8aa913520a140d65b98b9516ba2d141d79035253734ec8ab51558c5a22cc3cd50519146051c86a94bb20a143562d6947ca0a3051c1ce86e3286e228c27a84f90e7e1d643a890510b5e18c43cd882122aa112c86a5051a86e41448aac4210796113494d81bb028a52dc6a69155134e52c45c48b5f206e2e9aa58cd4d22aa269ca0d8b97206e2db2828c44b10ee52c4828547d803614c4a3e54c39182230c5f754b5973651bc5d6543b975a473c5ac4147873a12d40a3505186c243520a3c14711460e7437586e3084213d489a84f90eb21d4482881c90c56108424c86730cee21dc5f8866123b652d41b080bd016e0f2c09e943aa96b1084a5a811907965084a1d54b5889243520a3c8a3028e006c2d694b4a97f2e247fb8baca97b2ea45cb8be517ba16e4354834d231116ee5d48b9716da2d5406883bd069a16ea0a3c39d096a051aa57cb8b01e22d120a3c39d0dd61b8c451842109ea44d427c873f0eb21d440a39050a8272ea443e9160a0a3513ca5b8bf3115629fc4709051172d25e61048084828f44d4a09814717522e5c5f28b6d17ba2e0c5f5889306a621f484141478cc2112c22481dd12f216bca5b80e30842051ca5754b791862faaa59c8c3174d52be5d48b9728ab3bd45aa4979a95e52c443b444f8b16005a1cec39d1146113c31694a7039225e4229865b0392522a4bcc5611b3e463c00e8dfb002d113e1ce88a309c213d427894b30b42173c32d8659095252dc22794bd17e225e4190845292f33dcc4bc9133286e529c0429455297d52f688081c50382020c1b080c4a96f228c1ce94b30b9e13c427c84f509c2196ca5e94bb0ec222d4190844d253622140dd94b6a9832e642038a74a97f21cc31a80c4a97b112c22494bd104244caa5ecf73226552ce20e8d9f003616b4a3e5155931a2e5c5b68bdd22aa2e0aa0ac5a728294e9619093a4873b52cc451839d0cb652f43ad8761285b517ca1654bd91460e74a5dc65b17e152e69468644a967228c1ce865b0cb2172c2e7865d0b4252cc0e488b30ce619dc2788bf12266221418c8313089221740ee84a909f21d843a494b90d8a07f417a840514eb2e645c28bdf17da29d45b754b990ee52e405e94b6a9730464a5bc13f079152d6243947ca9670e742d094571146196c32e9445295e2fc43a488b50b0a19147118170a9630d7c1b08086a95f515c60c801328fb2b9c32254578116070460c8644a88b0c8445a439d9146158420e84e11b3e463c00d85ad09ea2b9c1ce8644a62f0234229439da62e07242d6845303920234343844f1e720e742fa53178b5a007400d8677277626227d0ca1d19c616e45d44f7f9a6a313a573c197038205c2451cfa115ce3dfc37188a321ca105420b83e900de15543d048a39f423dfc371943715ce228c98b81c9293a12ac52c531795ce3e84451929d226f312c52c4f7f95ce3dfc2d093171142105420b83eb226e01ba98bcf7f28ae2b9ca229317293a228ca545317a88a3dfca2b85a115ce3e84451808d088a10fca3e84f509c2485c2e9931719421a1aa22cf7f28ae2b9c7d088a3253a312c6d98085010e0fac45091329eff2b9c7d088a3083a50c47158f7f28fa52ac2c5801714b251143d083e9114152b63ad8749106152ae3cd879f10e20fdc321547d864230140424f7f8c7a190443883f70f41) (ReplayFast.packedGroup 6 0x16ec278959118ca513c9ab84990e565654a6287450ebe56345f95595895616eaac9c1d3180d319620a8c6489e30cec1f78bf1182a4d5ca3a85bb0c5e191c0a395752b250cee1f78bf1182a16ec33b867909e2005c40c833aab272fe424c872b095653143a2875f2b26513ca5e5593a3760d745f9944117ba2db4ab7c457170551d62dd848b003a0fbc316856118364d5ca3a930300d20b9444e866ea98b51745d45475857653129abd4bb07dd16ee1f78147041a15843159357097216ec1b29474a6af18bc32c86392ade46ea31cc363056e100a1f7c639003616b4243848b07de4d5aaa7c3c52a9d0fbe4508643223621dc1f78936870b1cac24c84ab070956463388675002d56262c5882ea6af18e42439589091625e49ab84a90ec212ac24c872b0e9213e2ac7cba7176e2e047128b52ab1b3dcc0d58a79143251caac5c8c117e956263ad9356ab0f1a8c5f35461879e0e8a9abc639090e16b400d935717e2190c88d94609b9f2dd46e78b46ab07108c5c74f739ee6229aabfcbf32af722fc5f5557591822fca9abc639094e4d5aa21c21916bd50fe5f9917d97ca2f4c5f587a722f950465d28e0116a14d5e31c84870b5a190c0b38bf126ae22829ffc31105e945f65f28bd317d645f47ce5345885e2e0a959cd6516f549c6127832290bb15f42c5885c92f316b488d92712a0a005a371c34b235118e69ff943f041a051c24c8639256625e4625863d0c7e527cabd8c6718320fc4630841505de0234371841d09ea1d842e993452132080ca0846e38dc61d5c9a2497991360834959943f0c7241d432183ef02ce38ac9ff814712f231842dd88770406510c7c084b8a887126427a87610ba64264a08c131282150a65bf8bb51c4a2d42a04d43928514d167069408a56718e4a1f820d028e2284959949f2af60d8c9a252b392f20d8c1fd9137840e21da4bcd0752b0518e69ff943f041a051c31c9137189618f431f93812aea319c0b682ef12f254f445d49798eb614bc1068a590d86510c4bc51379136051c10692b3226e18e4abf8147041a4accac18147041a4acc9ff943f0b063bf43a483ed10ed44de3ad93fe8c7308340a38f3d114218e489b557faafe296231cc147041a3cf4ac1863907fa0d9452c5585901622daac1ce2b14b14ace59586392aad3bf643986391df93cf61b18f3c87db0d941f68085256556061f887a0aaaf0d8caab557f8cf20d940b79265293955f6a4c88a6aaf718f431f855502ce01baabcc42f16fd55de0b68402aaeb50fc10693812ae71054450557186ca21daab7c36514ad3d2e70d87e91e9555b62c3858b0e5155ae35f8decaad30d8ca21c6bf2886095c00a556386c65572a3ac36314ad50fe1068147093221c443a85a10b5e4ffc3a4943f083a1d84a3a8b2b2a0a010401f8a05010e020c9be89ff0752558aa3ac89b28e9559e5eb8b7108ae2e1aab1c45723ad51d62d093ff2ac650fc3ad9474aac74ffc2d0943f0ec21d6c25c806d0e92051c44d822d0b5e21d4438956314b155965f78b71170e0d2c8415563917222dc33b8fbf1059558610c8b6eaabf0d2c76d555d810a021c0419492a28b451447f532da65a2e02aadc42f16f9092643a8871049155665f18e5116d1555e1618402a8832dec217944084930054124944289f3501ca24943309f14aee5d98b61176a4aec5bb55558fd22e02a21d4430029554e3cd9505106155460d595332a6a2e3c5ae87e927a5553ea9681148d070234341554d8b42538c2e9554b97ea55265ef8bd517da2dbc5c295478fde4b22aa2c0b3248d550e2d094e327d23064aa0c08b032554fe5bf8bd91fc62da2753d50524e23a9a2ddc6e310ed0836106953f0e9216eaa9fc20d1e4e226c44e8d9f182a0bbc3719134aa7b1e4c43b45bb873a0834a3f84990e561d842dd553b979a2b4c5b3518d84324634569505188462df2668cbab17aa2f7c5b78bbb0d42237e10c88a38bfa25522ddcb9917be2f545b786a10432334456944f9a8b62f7c5f68b6f17ce313c19b87e71a6a2924423439d8eaa083645193ff17e2196c3ac875120a2228c9ff8bf10cb61d443ac873f09f213d43238499073a2fe4a5b8abd166a2e5c5ee8beb16da2ea45dc833710fa0d341dc84070b763c5c4f089eb1aba261c47089ad06f211cc81b8d71041a031c06681cd084a405c46f813eaa73238481b4f1384723c4a911d22313c154ae0829282a7b34f6443b4131874204c41d44f7391563dcc3fc952e9f4b3e94a958b92aa6f16bca9155359fee2e52a99cff7172554c605d803ea14b42945cd4cef8b4e33baa97c429172154b60e381bf0c8154ae70d8b94a4e314bc9384979857e1e7486f8979106154a631f86430cee3062a93cd71180d54965da8e3f16a1548e43a83a9013654640205521909a0b5c422551f968e41245af551d9ca22d9aa8dcb611ca22eda860c8d52181546643a82550751545e43a8fbf201d54562118b80aa27108c5ba5511908e543e19b8b64aa1b0d4c5c14b3385122ccc571550b8482542607b9016816702cc01f550791262d42a82c79b06361e82a81d5030fde2e047c58b94aa072e447c58b7c9f9b208c7e655019756374c5ab54ff843e0822a7ec089106153ee41182b50f3951ee0b58082a7970d849e54fb19f62093c1d083a9078251eaa7cc82704a21ca2a7bc8bb0c7a53d62c28c18a9e7)) (q (ReplayFast.packedGroup 6 0x3c0c10c83b91d22127ca1f85fb17f2180c2d38bff16a950fe866943f11de16dcadd543fa19a1a4c478856d1fb72764ae74d5997e2051c5b6941517a6571c6ac865b114248e40cf8fdb00de10545cb4d59a82a2db45e98d591fb62e5a6acd41517e2051cae38835287e35641ae8a11039210fc9fb852f101a4ceca5582bb182950fe5f89415028e571c41a8d5906ba2844a65843f088221c4a2593f69ab32db41dc8bd3043253145d48bdd166a2af45c19345287e08e41a592c923261284401898b1322350c75f837b1d5616dc2da8d58a997110421f93f70a5e2034a65879eabab169c0b783652902346420186750582004a3eec6c306c61f72ae9c3652901074602d88f113be0742ae8c80309861c220e8cc070b2a0742ae7cc070b2a074c34c54a98d8214c4a5455cd808e09f2ae5c095012e11c286bc01321ad57262b687089b83191c60a85bd0d2e1a4c1668dc0ab8f1ef4294859b0cbe159aae0c59b0acd2846ae08f69142157164eb8594ab830ff41fd81672b812b363608accab8708dc4028ab6ab830aec03755bf807600e438755bd982a4e02744c5290acd0fb639584991d120fb2addcdc306f534ce32d92391142031c69955b981a6104c1ba55b7a472184c87755b596ca39dc5bd55b3821e132c02155b197221fe45c9541597e655d43a8941517ba2fac3f7875916da2e5c5f595399b6a10a4a9c8a7eab5f405c38455ad8cbe226aad5c75916d952861a983991bea06bc0558c50a82b1d645f894151a2e105c0b387510f8652643d2872b17ba2f9444586a929420d7420083fd053a10843be8d932b5328e453d54a1a68a5282ad3c101007d56963558708ab4717e427485f2ab431b9c1f6559f829252223c8d3810c8221d43c88400ab3b22ac453932d0fde556a9a2d34517e5566e32c8db2ab3314d4715549da93a312aacbc67718b956561fa852b0c8950565f8941511355636220843f002955be11c904706963154908555186c6100c191816d002937161b28dc4a9af14c424b879b0b12554aa63cb2b05860824297879d063e20c2a54c4cb092d528e2d6863f0c7a059c292806ea90305bc62591bb07fa191432c81a30aae19ba54bc5a10cb22a5a605cc0b010d18ae541862b044d51ce43a8402a4670d749195213901e484a7b0d4371ec14af695e8226a89714bc406879aa82746ec32c54038a56005a949c06d25253d4635b86b9010a3d42278cf5309e137be177841e8c570bbc1ff439d8d6e1ae401f420d97ba37bc5f2414787da1d24106814711720e721f7c5ad002e05b4322439daaea0fb41f78bf10cb61d343a2941307de2fc432d8c1507da08342b08647028e12643958f19073a138420e918f29a613d43a285f129ad0fb61068147117218aca01820d07da0fbc2b0839d097216b43b0875b083a1914330801b231e530ca2581710116554ca3a540387da0e741f78561097218ac60a84f509c2191c24c872b28e6533c5fc9403290245a2a01cbf909321d7ca01547387da0e741f78561097216b4106862b2896138427a85f1182a191ca39948198360b9444e5473a98a1264a278bf92979512e1f794d90c5550fe5ee8b6d2ade2f4aa01d4c51f423c0e5ee8b6d1e062f4a315c3ed07de15841ce84b90b5a083491544f189e2097a1cec62b09560e729abc42921493dfe5b08bb3176a2ddc11c941e9e3321d431991ba8c730214416462b8eaa531c1f745bb96be08e45ba43ed841a0fb40a388b887db52a41f7862b0b76530c32d814709321caca3f83ed280e50e45fa8f7f14ee55f21f6c65907da0aec60d462b8eaa4d5a2ddc75b26ad0fb632d865907da21cc36194a323750fb6a6982bb0c6a14bc31c91bb07da0ffa27cc043007e17da1c2c6450c7246ec1b29480841b0cec3a484f90ce60fbc2b0833b070a1d6c106862b0c8e051c24c872b09f219dc33c88b7287e463c25c84f50ec2005ca2d8823113a501c43b8885080a0d241d594731186237a27cc33b0eb6530c106438587de196c19d820d0eb6516a106c33b07de18bc316862b0ac2051c24c85bb070a19cc3388675041a13d427087550ec21d242fa918f2506554ca3a84f918ca305227cc72b09f133465d3887d2a69172e5b58bdb170208e4a05420d870a19cc1f7862f0c56051c2e58659095208348dd863906ca512a1c2c5bb06760fbc3158647028e1264395838519a2305432d889d116e101420a82e50fca083460d801b003a122cac6887713120d243aa84f50ec2221478c83ab27fa51cc7719402a8e72ed45db8bb116c22ecc3d38a66a807501c46f93ff0b7227844f38c4728e6500c449896aa807500c5e753ff96be2e949e98ba091bf2dac5d388df17a1334619d83ef0c8e126439593ff287e1d843a48cd0a7ff0fbc32c81470c5e4ffca54c4a904194ffe8dd863906ca52a21c2c5bb06760fbc1c28c150cb64ffc341848b287e1d843a4947d23f651d6a5a8ee32aa1500ea018954870b16ec19d83ef0ac250fc34194750972463c3a4947d070951d61f7865909524ffe1f7862f028e4ffaa1fc75506754ffe106863923760d9472c45bb8eb60cee9ff86732aea51d49ff86730b760cec9ab84990e5612aca62943eab230c6c18b8728ab1b19dc33c9361002d4ffe1f7935717f20ceca3a864709321cacaca916889e30c5c9ff433b867655d4a3a833b028e0fbc3178bf1182a) (ReplayFast.packedGroup 6 0x52e6197824108d62adc64989a2a3cf4f2c6ed42af97722e5c203834d17a621ec3d281470f621ecc3b286a1166a2bf455e872b0c36191c32d8ba917f213a45c1946b084648b496e82af0da60cbc8f385b889d3196c5d486610c8e208c41093f70fca1cac22594b910ee0d849e580e30a622b3432284bb09d213b494683e70e1204fc5118b5519aa3912b10cb972c42568c083865b02222d545d48b832cdf108c77a55dd91260d344378969133a28e41cc8fa302925772b36c0d3152d59ae21088baa45b03dc066922c9f43531485180cd1f41462e4cc83de9f43531485192dd01a600c41edcfa12be90abe2118353298a1a8485192dd01a600c447783db12ba0aba1edc40708460d4ca628fa10b721b544f087b1182633044778df523160f6ab34c8b504194b7643586a11c4e228c4be849f1826357496e56678fb2088c37a566597222e545c987e72cc1598e5ed963317c559865ca8e2f16b9597e5b38b690d52577c5b4565d971238045a2565b8b0a14d2b2ccb811e262daab2bcd1711421bd4b2ac2ef0831594e5da8c4516a159460ed8b50ac9f007435b8988a473196c91c46398b5e16b4a3286389c0b4c74702564d974e38045a9546397661f9c5db4f018116518a702d5a31c0a18347808112ac97112445d56498116006c29581710c89591e872863f05de065403751fd97222e545ae833723f959163208789113556de44d8abf0f1219040ca889e993356dcadd42f9884631120d4c46b08da0be40d48c98ac8712ec56654b990e61e4ca5c8ddaac832dd47398b42ac7f21c460a8631155558f621191d6ac772c4401856398b12161424b8086ac6f022c044882cac6b1914a74947a9ef720847bd56338d52577a98ec589263958c605d8f010c8a155c31f51fd96ba47f45b9562f85c6306a83dc22520f558b6356962ba02e17727d1c6a91f4558a65ad8ad916222dfc3f3832cac4f197432c8faf20f60b8c3ce56258a5e2aaaaf5d5eb117157f645c83212bf9588e2608c58abd70c842d395eb2b4631ec98e9282ac43169c31f81bf2b454fd629493f4ac3f20b445d4e05ab46533c94684cb1c09521ea439238ac3b0eac1d2561b975639145dd54c98ea25322b0cd609116d582eb058bdcab9f573c5f85617888e020cae9c5af2ba5512e35a944a87cf06dc0c883e6ac2b155c32252399b66064c91c56138d6a50dc3ce81f50de95326a648bf12c2347bc60a87d523f5532610694c911724efc6e654c9841a2fc4a648bb92b9e2ea4a628b9717ba2f4c3508b3515fa2af4210960917060d4c4288dcd1166583c5f28893075a4692b07c319267618b49554851841a58245c184212992573c6b788510c8e51ac910cbf917ba1a845dc8ba9172e0d4c5f2889313a627bc4c58b3515fa2af4a5e8ca5244158363df944aac173c4c5c1560988961124acb93f6ab3f1084acf55df9126577a9c2c35d08864e149985607802a005c50254c98ce65322535c7af14d5504e3179412aaf72e145dd957b16ad53262d3917d2b46565c45c8819299158161f380171c09214645a88511135580e2fd8bf9299e169c3399601a50a17caafec44b226557ae33981c52b4555ee0ed800ea82b11143ee808492f31b042988978a2fb19cc45a4acd8b5a2b3278ac103007d08361068bf29c07037470142fb98a63ba43f98ab705f6211a651c8370d252a8e4a488fb24be090a54bc0cd0061083654b820d2af52a5ea0a8bd310f650545e9872b282a08343b18bf117d6328c5aa95eb2bfa3c547948be517ba099c5518ba9113e0bcc8be806f083212642ac8e2b152d2a8e0ed83bb0f4e2cd455e80d10c063cfc7a58a7914ee0cd448f95fb025e3fac55155ff9bfa364aafecbf119462d5444d8f1583b6191c32d8ba90c063c52afdccd51ce557d635095f4abf32afc33095f79576227aafacc9100621b52af9c5a706c2043cad1862f018923b647689baabe305bc0435011911e4042651d415041a1cacaf58afd166a2f745f58be511161e9c65185fb0c262ea48be957d14f229f47e28a191d7e0d4464890cd0061328e1068beb2bd62f943d38bdd293250543b1804b1e7e1cac65155ed886244baaf5cbf1041a2f745f595eb2be22aecaf655f18fde1a845cb95ef911e0d348048db4abdb56b49ac55eb97e257ac55f8661113d57ae44e8bf0994729e453d8a191cce3ba46514e038b42380a651c8450b1e1cac35087ef07da328aaf4c5a726e316b42d79370abcf0b0c104420d841a2fcaaf2c3630801578e36d8ccf1c4d0836aba820ca08f0d2c44586a12172411aaf0c31907f9577e1a6896aabbb14243204e1f8c7a387c32055db99ba359aaecc2b307f5575e4e9898b0711573e32d8c2b2556226c1ea8a1b032a4fa491c4cdf8212337a106c75f0419571e72e9570ab7716842e84f3f91163cfaa65c4150576534c4398400a9570d345c54a1786be285aa40c3710b7d50fe0438534a73f0074360939ea5b3203c00a4d598a522caa699c36529024b640094d0982ce1912106cbf1041a1f5460a87bd282a47bc5cb8b6d17a62f745f287f91b6a29e44c08ad2841b2f746ac8be50ff2222c5f8814716da50545e9820d04320ee44538d091a6508365ee8d5917ca1fe44458b6d282a1cac6fc88a7046e08e41198a7914fa2e0c50c89811cce3afc10684bb17522f4c6f894c516da2cd457e8abd106a))) (q (q (ReplayFast.packedGroup 6 0x1c2c5118cd51dc60d342de89d301a2541aa0dd41b174d479e45c844b064210848f388212776503c00991af14ba007cb45c8c31de95a266cf85ad2c915a1e00d85af2cb6191270fc8b911363ca470f55a3855e1d54ad1568591c2547ab41c10f248d568e15787612b455a06a618ba7265a506aad1c2af2b461d6ca619677296a21ec0d58b5d16e659fc8f88cd0acff551c66855a3855e1d84ad1567b971e2f5c5d08b4d08523bd2b38d03b1d09568eb3d8381055e474c395967d0b4e568c305810f05aa17c4246858100860d7c79c86c32ce159f6b3e887b24ee47c65c891f117c159f65c78bd71dc622f47fb5277906a1a8443d967d298606aca5a8a9d162a2e2c56e8b5d255a1fbc2fe83371cf21304261967f24ee101445087a52cc245ec6b35277866e0ee43f796810caa194c93b5681866e0ee43f786a1114647142509277ad02299c9bd87b324ed5a064358351069e229c4668a7911e61ecc7db567f877217f43238c151146396c8e282cd094223cc4748917008e09f44a9895119aa33346ae8b3b00ce03ec827567d975a22f4a5f567b855e1d84157875b29863342b3cd1890b7159de5c78bd71dc659d64608ff6ace723045d64e1fa862387ab38c53500d6197c946863eacd3182c2f85369a6d239228e9d1d317bd588619b937aa3a70abc3aa91d294e329c48c951e7917222d48cc844b23cd528621194a0a85b084c0d451d3a85a3b94157876117322f545b78b85075e08e48e98cf999f22b4aa16d42d055e3e8445a876117322f545b795fd1d922084a245607884a58b2a16c2af0ec23e84a164cd199a22fbaafdcbed0fde2fd2adbcbd10fde2f5aa7ec08b29f956b65cc8bab29b72fd45ab9487a89a3bd2a3dd61b16ad1f8e2b287e2a8ef2eb45de8cd716b14c665db8ba719ae2d4a981c8b9116a3c048c1408f8086021c04752e1a9321f9c5f44efb832e3bea91cc01528ed48860099606a3cf2084980507b936225ba7f2c1f700813f46a6d8b889f431d6c15746e99ade52da157c2af296e2fc4702820d0ea21ba2702c5a10cb63c92428c7d72b591ba6a628bd310a222e222ecc5d27ed0abe1578bf085ab18f498c8644855f0abc3ac82af041a532416a95a10e562db422e96692bd658dc91c8ba916da2e5c5f2889317ba1aa45f586e91c0a20b417b8bb917ba1f9c44986a9166a2bf455e834d077221f462d91ed12da25ac21384c3149625f447d8e2f166e10347bdc7a911dd38165d48b6d172e02342c2863d0c8a198494681711df6006412f83a90842316a22ed4c917d6083419b82d5172e2f944498bdd0d5216845d4845d2cd6316e1a6887d206e238443746e997ba2e0cb058c5528d9117615795a110e216b42d78a572cce30542d08ba910ea2f74a648beb05aa2f943f38b9711261aa4395963708ba16143208937069a21f4450896d0f4a316a22ed6372b42599c60a882d1f7e1ba44508f1b126e35e216ac2af2b422e5ca648beb17ba083435a8bf10f863dec37a840705aa2db45418fe30f3a2e0c4118f0527ed0b5635a87c30dea41ec1108c15273e295c98185af0a52591a157d66929921d8c5e98b9717d62f7459a8afd157a083439582af17ca58dc5f882d50b42169c31c94c517522ee45fc81e308ba318e3d388930d420d34aee95df23da10942138a1513c2130c80b8c071d221e267f58b3a88bb21d44388c15043e22e4a8b844d049653fc9b58c6285ab5324157872b17d62e5c5e98be50f4e224cb3496370fca2f7457e8abd0f1218fc31e9487029214242c294c517523e8c4168a37147a28d417b8a19130226745248c91108e211416a8399084e117459b912e8f1353245cb82af17e2196ca6286610cbe191c10696692c6e1f945e9878917063814a35842324411e261a6861b0e5653245f58bf10cb62ea4a62864717a62f943d3889317ba1a8457e8abd1fa21e245dc896d22d228dc24f84a123da25bc7d18c810986338c91482ab16763f923c4d5a301ce04245aa95fb123a3802157d66917e20abc2d685af14ae56dc274cc150c621f2ca7442af855e2fc4b34820d104620849fb81a717ba2f4c35094c90ec62e5c5f58b3515fa2af4395887b069a58845dc87890cb630547d08ba917f20b343e5896d028e25bc43791a9149613a44d88987132612845c1946b166e329496d4789880e0d3443d882310424fdc0d387e50d422cd457e8abd0e564a7431f863d25c21b240b081bf0a521e240f191e700de051c5c1946b059a326421194b9175248b480b8a270e12127c2508a23119a350c59b88f29f432ee45cb8407069a2f4c3508b3515fa2af439586470cb630545d48bf90f96051c2748b8328d6108c7d046c9a53a51ec31f42af97e259a4106882310424fdc5ee8bd30d4253243b18b9717d621ec1a69621055e1b2494e863f25c205240df91e7170625b4211899907311b26b34820d104620849fb8bf12c422f74a648beb0ec60abc5dc8b97080e0d345e9887b0f4a051c3d987650fca1a84395861b0c8e196c2748ba917f22e0ca35896d0d92108c8518999134e288c1cc83dd245a034c7a081a8855f2ee45cb8407069a2f4c43d87a5028e1ec43d9882310424fdc0d387e50d422cd457e8abd0e560abc94e863f0c7a4b840b581bf0a12295c0f191e7170651ac2118c99175248b4a5c90170e12288c6a18e27166e1b4c47984831199) (ReplayFast.packedGroup 6 0x353486ac617110135366208aeb1dca1e4ca2782af1c3e4d5c6a690b99f321f3444d8c151102365e17582ef10c213bc7834d4d851e191c3308c1507aa227420282eb05de353442c8f7710660c7c14983ab113242e2147c89b1e4a227c1ea87d30b5a065444184b90c8235e46cb85810af20a3c28050b99dc6501c3238661182a0f5419f889d10b23ddc20282ef0fca20cc18f8293075651dc80488a89c3f2e245c58b9b168a47d45b94d4d9dc606ac94f8899918251da3c9d38b055e1e4c80c91e715d622e445a8793089631ec157888326f20f0c80c88812716182c21091830afe140424c8e1f1f3221446a684051132191c6bf936d0d3e325485c8b89168a39cc461915f1f0942e64618883075622e421090b9069a3e9c5a88b411126316a70fc8b50b0a387c3309688a17322d445c91830b0a10843f293ff168e2e948828f9910a2353444989a51132265c6bf839910e245223c9caeb055e22049c5860b11060eac45a88b9064210843f29303089a069c0e096210c8e197c3308c1521aa30a455f840505ca58d43c98d7f0c2e3b8c77285fb2632506c96e8c95171242e45b953199dca230c98c52dd9dc63b94a0d8c952776427485cc1e922b648b45a78b0915a22d34350872d29725a3c1098f4125ba42e29ddcb75173a2d1c69dd1051a763a1a981d303271722d445c8321055e35bcacb938b11060eac80c93bb0896503c8d7801326022a2c0108a5d01a2293c20386a910fa5a9e1bc95df12f94e2e5758d6f18820abc44085fb11060eac45a88b906421084772844d03824e2c43896a90c2e5a9ca08cee3280e50445ba8b4316fe101cb5654119dc6501ca08940703d2101cb57915b2d562d3ab57c407176a2d24b56d5df12fa36f2b55d15b16122b445a88893234950465ce8b4728222e92b54c8510f9a35fab53cb892d4b2e2c5a2918116e5504674388932395430684e90c10716262c4c889d31246224ca0850c18dbe430284ecb75213a2d0a860cf45080e3bd45a68b4916122d4491688932bbe25b44f089a312fa26647f4818724d643041cc4f459e8a2e729c5d5971ade3c94322938b0cbe541c29a8989803a12544c44a75a92e29d45d54aeb855e32cc57556a38ab21bbab50c5610ddd5a6e7e28b50a2b703441d8915aad333f145c950af89de21826e9c0d10bfe38844c08dd3215e0dd26f1cd1d04ed35d62fe81db01e20ed417c898b1322335449189b11e2e04b42f18499008a378a575cbab17762f7c5808ac117322bac363861b292e0d34b4c958b17ea50f4a268ed114f229dc7f78d6112da265c32a807d0d561ab41cc80ab1ae95a665cc949717562eec59c8b0115820abcb4d8bed28b629d444396992d3f101c1a685fd03b603441dd8ef51b7a428c213842512fa26146a18d5d1d7e269478e8473180e0cd47f5569da4be301ab4dcbbb175622d444088172bfa22e45c2842123025a6630b8b56ad2f54140fa87a0ad2b0f1c4415687975a2d1c214964fa2c63a128f3d1e7116942be10590aeac873c0445d55a388462d0aa19c3c722714e2e31f86450aae14d4b43964e85f30d4c1da82f8a2df12ec2c784fc95d745bca198bab15d629d65f68b9928b6101c7288b57078e0f1453a4e51880e0d341d581db1dea03442118379170a350c1e189a51ca22dba575d5a322de516c15788870bf6185c5ab8b99080e0d345ea8bdf17da1cb43508bab28660abc77a80d103b60eec210842306f222ec5c28983130a350c3f28c5312462694700812f08e6039c0228325066e0e8c1d38b6f10e621d49c58361045e093c915963915d61c34b21882cad17185c5a7564586e216f28b7d5a31172565c45a82af1102182c44183ab084235bca03945128662e645ef95fd17762e141a9886f13263114789916eabd70d4c8e58f12ab472f7cac5943317322f545fa86a123a73b448088a76a06b00741154fa1ab162eec70ace5b16ad2b9e2b2855d10c10abe15791d31e4e2b9a6a6c8511f3222e445a8f25113616b43e18d172cb6460c0ca8e1495cf0abc3aa8ae6992b2e2c5ce968b16912b9e157876123a60abcad188b511720c842108fa12bd62b9c7729303089a070485e96210cc230a42028c950c2e40d44618d4d1dc6591419b965926f608645e6564596be3bd45a04c95a3a6568c7d08ae7260622e445a8321089a0704b1090bd11863252b10d6451169325615791d32b4622141d58fa115ce22d4af590bd11720c8422681a726063b9421087e50e56198461484051dc632545ae92ad2c41325685e8ee5192a4f169e296939a8e54ea64acee32cb22a545868b5f16ca2d6c5b0922d29725a4c1098f41192a389ab49c5fd0d425a3e80b8e78acb33f8c19b8b7b04324deab1ad63510e21e8285ecb6b172a2f6c5e88cf92cb12b9ead191d3055e22d47d095eb1172112c4e68c7b009a479c8c185850afe387c323865f2a0e2b9c32285ad26da230c37590bd10fe13fa9b6cb6b172a101c1dc834d263142f6ad191d3055e22e47d088b5139a479c8c185851c3e197ca838ae7280e57ac9fe84210fca1caca0d9691217a4db4b475691971e2d749e98b92ad1f474c15795a3116a1f947d089cd23ce22e4210941b27fe460c2c28e1f0cbe541ca0395eb27fa1cac85e8bcd16ce2d3c1dc887b069a336ab46cbb116c24f4c5da55079c465a1a85ed3ff0c8e2b9c32290bd045e)) (q (ReplayFast.packedGroup 6 0xa3c5fc82af0c362af457e8b3517ba2ea45dc944b17d621f41a6840711865a7c5aa8c6307ce56bc49f88690d3e1a8435586ad17a61f0c37886ef041612641bb897d130a350c6608d5d19c626942df8d71019a234449681592c0e5222ad7c87d01a6195485143e787560ee4a358b6d009656bc1f3836102020e8c1d2844b233e02821f3ca570d8216b494e85310cc2305432282d5157e038cb2494fb07ce3d52ad7ca17049611249cb559f83a658aaa7bc1d30d2d2a5e3f989c7847a1c2a49fc76517d6230c203834d175221f45dc8bdd166a2af430d83db0d6a1f0c37886ef0416126425584b306ee260c4c28d431a3a314c67189a50b7e3c5c6b880cd0c8e591c2d78a5703c608840fc8b6d0f3a1cc403287e52b5d0f6e5f588c3080e0d345d4887d17722f7459a8afd157a2fec5e983db019a0de44c1897d130a350c6238c531aba338c4d28ca50b7e35c44e38c910f6624fc84849c784361b4c17d909087b7230c203887d07b6260c4be89851a86311c6298d5d19c62694afa8ca51fd235c43d988ef11f624fe3f990d30e150f6e203834d10fa0de44d6821b04262a5c28f87b10ca60f6a28fc8c3080e23bc47889c7118a130428f89a71ae224fc514870f0e12434c63ac7f1180d24fe4d885dc8a3f13046b0893f194a147a631c28f175221f45dc8bdd17f22f9435495df13c231d48898c6298eb186c147944b18ea51ac1dc8b6d07560d345d4887d17ca224c5ee86a912da28dc4cc840717d62fe4a7b87a51a2e3e8c33085092bba18f4210966b142e18e2a7bd4f70442089460a88a11e3610640ca8d7928ca18fa631c87d17ba1aa4aef89e1142a2fac59a8afd157a2fec5e99609000a2cec3238c6298eb0a3c5d48bb9069a2f94449887d17ba1aa44b48c532bbe25f450a896d146e269c4cc8beb0fce230c203861b28962cd455e8bf91ae20de459b89ad019a082cb0494f70f4a345c7d1877d0cc2142414e82a90556577431e90172cd621c443a871318ea18e2a7bc28f175221f415786f70de2126443894bd0c8e18fcacf94f6ac1321f45f58bdd166a2bf45fd8bd30f4e57d29b8c28f26e22e5aad9c431100a22ba9b8c28f26e235bc30d944baaea2fe455e8afd17ba2ea45dc8bf310fa0d34203888f08523b4453c8a7714fa35844b689971d7e413c35586ad2912433486d90c520454dc61479371172d507e3fe8241283d4dc627d9371051e2fe45ee8be510fa0d3444986a913a629dca258bf32aea1fe46da544b851e0abca3b946b2895541e21191a4a8ef582445c544b97ba2f94354887d069a224c5dc89d313de577c4be8407166a2bf455e8379135a4204066944b297a191ca3b8bd329731f3444d54778ca60d34203887d06f2033484089ad0436084c47794d11189512e1058b3515fa12640188bd30f9a1bda9b8c28f17512bae3dd944a89f72fc4147c2af19662bac27d82af051e49de3e186b522bf1bbc3c9c4b31afd0a3e8af879315d60a3ca6182af1dc64dc4b4a967719a206ac8f88b5d0e5a59fc93b53719dc6457c3c98aeb051e530c157967b284651dc9b88b9115622bc45948ba317665a7c5a753718702530ca11967b27fa3b8c350872d0fde49dc1e1937129722a7458a8b8915ba2e2c5a281db01a20eec8e78e790c8e195425d84c30c7a154c20e8501008a04bc48e8921123633546a18c53199a2c1c7998067115e0c1c84854b98fde1a84af75477a9863b9470f888f26ae22ac53c8a7f12da2384350941ca8473c945ca515f8f260a3ca6182af296a5a548af476f885236d43b78398a71721f4808536b973a2d1c17c8b74a6332f5c5de8bad17362d645c3887906a6472c17c5303ad322e4296ec5590fbd47d65a78b43169a1cb4b118ab6a3cf182c2f995b30be1457e5d68b9b10fa365a792c4292835365e5de8ac5160a2cf45ac969f17dd13ee3c9944f051e2bac15784fb2032220c44094c30786457c44d8f25113e21d42d785a705e63c6c20c8195296a33446bc808b011a114c08a83a91b2e08bc5c88b5d17261cc46fc515fa986513c323860b1b2e2e245c58e5b1689365e6cb81aa913310a4aff44fb8f260a3c57582af09f6226c792889f10e221d42d38405110622042fd889910a2345c0ca8d79011a51949b5906303c63b94a6183ab289e5a041e48e1f04424d5cb438209192a08bc8a494991b6a29e453b8a7d14fe247c4c68d61132e3afc47094830712413c2ee83df07ba2754a0e8b4316fe03ac0d782a9202d452677a8b5891332bac44d889f05e60a3c78d87de89f71e4ca27828f15d60abc323865f0cc2226468b94c31dca35fc34f88810c16185c27d8e1f1b2f21f4b434899851e1e4c157889929865a54a3a48998c8e3b8ca038793289e0a3c1578cb309f7530c77293fd1c3e5a1c9ab89d312d629dc4f088ab0b7a03445ac428f8f262bac157828f0f7a4aac44e8647080a310427d8ee304ca49cc80c8883075622645c48b9b168a353646091ce913306ac1a6889889f71ad4b544265a1aa4aac3de889d182a0bac42c880f10c20bbc4418881079213ec14a826509d21b0ca11428f95d60abc4408d4d18820a3a6a6cf990f9a226c6cb8c14851f1e4c57582af1a9a220c1d5901924e63b8c14786470cbe198460a83d5113a101417588591eee20cca83808906420c7c08a83a9069222640d58b891716335c5a24d4d855e) (q (ReplayFast.packedGroup 6 0x549c9fe887d069a50a467695b12bbe0eec6de81e912fa26146ae8ebf22e62754b1155df90fa0d345688a91235e2d04b2f91c505ee1cc419b88930fce577c62d8a4712fa109c4268eab225d56c643e834d16a64db46de864712fa226c3e19662a8534ff443e834d2b1e1d5444183ab03d256c45848ad12b462d0c8d2889328521f0c35a8d7eaa4f549c5db8c95273a108421188b716ee1f944118ced2d1934de7128d371e59549e9fe952719da3fb4b41969995da2ab4592962316995a0e43e872d2d52260c4be8985188e314caef8ebf1a3e56fc4ea96232cbf46bc8cc8b509fdb2f445b5936d1fda3b22a93c40727fa563ca93963d875a0eec5a1552790fa0d340f495b12a4e2d32ad8c4071c4a2c4456c9622aa4f1cb45848ad1235e568c5a182f7282239e42ee87f113de27dc69a8cd5132658acb4e54118e5a0d3426184c127f2262c4c68d3519aa269cb159526a1832b0459c8bbb17da2c04b118b569c6f2e9ca598bab1c6e418c8608e36a633005452e4cab875a389c1bc821319554306771834d139a3d64a89962116bd38de20393fd168e5a0c0ed8ced16be547c5358731135226ac5d08ee91d7e1a5c323889b0f4a1f0c7178dc18fce2e92535c40716be547c6a38ad2867f0f9c19f8b8b17322e2485c8b8f1c6e37045c48b8b173623048e285fd10fa2c5454e8add01a20eec72d81db0c8e4aac44f95b12606513c5c98405114e3b9485b95ff14f249cc2198431143238845ae8a6b212138de33b867926024efc210844916e646046e0d68916890cfeb4c8dc1067e5a2471b905991822ef271bd58b10fa0d342038e29077636f466b897d0c8e577c4b592ab111e2fa2714c8c116b10cfeb4483e7069a5a6433b86791c5242e49fe833f273a2d2440c93bf07761084224960f28210cfe33c86770eb6101c1a6888307560cfc1e48e37255646643238cd7235d38de20390b910fa0d3471b8b4d2d5a2f3a71bd3fd10fa5aa44be95df2cbe594482c433f91060eac9fe90b924e60cfca088421277e58f2714cbbb2266206445b842108922e148c0968916ad3706b4c887d1b8206acb47887d069a536c85c81ab24e61d74132944f263240247cf4dc187ce5a6433b86791b821d3c85c88810c2e5a7a6e0c3e72d325a2433c86772d3e0d342038dc1273a38a45a44dc1a7fa0d3443e875b11060eac0f48407218237045b28b4d1c6e396c4be86472bbe4aac5e74dc1a7fa21f441a96a912fa26146ae8ce31d7e17744ea84c32d563fa46e056ab91364aac3d28ec92cbd5aa6203834d1b7a2b4c5a050c191060eac30d927321820cfe95587bd1016305419f8858a183101c9fe887d069a50a4aef89a312fa35c46de95a321815a7e1a68b572266101c714ccdb103238a2b4ccbab2d124ff45a381db21722e845ce875b20b22d7c9398b7526d626444d88e3ea0b32b4c76489850f4a3afc44d889d0c8e305434a82eb20b142e63a790b8ad1f1d74b4a56898eb64352b41d513277559ae59d95f48abf157c2ce5667802a0d7ca07951910ed59662608a0e813f21f404f5647947225a2364d29d14ae16bc364494390fa23bc47988c5128603341bc837d07720872b1ac4270731444e43e9112ac5721f47f4962711e23fac88856278f66086c64843e7851e0f9c5cb4aaf90fa2aba016c87d00594e262fe9388a35721f48d5562390fa588ab10c4072c4148b643e922ca08f21f4823528b8f4e4a2a66dc87d19b505d600c8174a5232234948515b8696456aaeec0192bb9558e1b29562a86b19d4a1a53ad88924eb29e8c1c927a137e64458df8a5f31d4497c55c3917a570a890c8bf2241532e3e594caa8db1cc4a3651c190fa4702970c83525c14ed61b093b4a437017490d52ed86c24bb2758d3e71d6145f640d917d0d7647cc47e88b50cfa0284394828906321e8ca1b855925e54fe61c580f901ee4fe296dc6d925b500be397802e955f0eec55748f5804a23d2016cd05005907464ea81d0ab3f0254acf4fef90fa3fbab11c8c32d3d58861dc9658865b45e41964df7912237da6e9c87d1ba557d643d95f4ac0f21ec4e95475a98651d2699c16f1a65487e354921ea517222c9454cdb8776336a7fac03b1fe93cd636c8f3494e30eb453855e390f6578aa80c87d2145023e01e808ea68f525ca804175a68e05d298ac72f262942de26190b6ab5f17f4ad7476f911e1dba8adc87d22b557761b096829933196c64c42fb8e5a0beaab7c3b92add558e4399562a75b209c9d654258d7e50929a7c2c3269d4f4604493d0a15319ec85451c58caa4712846c87b2119570e2fe917e952f1ab454b4dbd90fa36f2addc6b52c4d302ea328c0aaa871cbcae14fe990f23fa2a9bc5cf2a85509e0e49426a7d716b4a9b531b8d524faa700c6031c014c4e00e9312a56b192495a53078ce64c6a6c8c7451b21476630093069beb0d2c6fa500787a24762701ceb1200d197632e8e02a82b208ca0a52e18df24b82a54c5ad2951486e179921aa42f169490b4e0b8d7e382a96fc59f25bd4b8e35992e2a65f159499752eb8d724baa78fc25b1e3d3ab63618eaca6af0f449ab55178d72599a9b8c65b2b754bc64389516a453023497852098a8248a27cac1b7241117ae2f58f949527121c549405d85e60172856c8f111de301c54b88c498c7451c252493f812a025c23944fb8f8642b21f3d37109f6) (ReplayFast.packedGroup 6 0x45565dd8bdf17562e145608b01167210bc1d6834b23494466044816d0c7e19142ab8f83252619bc20081a11a66430429a801d058d430629882c30105415e1d99210a017223c1a9900a9bd3163c34a42f983b60ed417c8de9001d404e35a91189f232e1c5b88b5912ea08e41db80f11f213e6e3988b6e9c471e9c0f94a2194f2358482743e7969a2dec19dce3f1cc20be2148c449277d07ce3968f2f144239da080c1f317ba04043548be50d422f4c34f8b9707ce186ca258dcd17e21f0ca7d8c15113504060f98bf917522ee443e8b9717ba2cd455e83e70c36512c20386770cf237345f882f702020a444498be510461ad43e194eb29f64e7c52b80a3221a2e0c2118aab12fa389c10584fb06761bd2555cc131aba497c8c985dd07b708fc80b429183e62ea45dc8b9702021b1c1f38bdd0c36512c5f88e2317d6373433c867717f20d3443e896f136217840738aab05222f9435a87c32cce4434a7d939f14ad0a465d48bb917ba2e5c5fc834d10fa283c261896b12fa25b451b8a0b2cb22cd455e8afd1186471417b8bf10eca1f9c14883da9e4b0f049dc4aab869a21f457e8b35157a2e0ca35950687b7230c5fc8afd166a52f434994f70b26415a148c407069a191c329889b0f4a1df415282ab128504060f98ba9166a2ee45cb8abd15fa0f9c5ee861b28962fc47118beb2c462d5446191c51b9a0bdc5fc8bd317f63c944498be507b6208c1d583b928d62db4224804b049e285c1d383a1020221cc52b853115561e8c115830f05213c965cb8407069a2ee443e8bdd15fa2cd455e896d12de25ac507899919c626c450a84c30bc258ac6038427035e5222711cdcd069a21f457e8b35157a2064b0c8b8328d6108c8d2889317ca11feb0793be867f3d645a742659b7a2d320f9c3e70c360cfc434886d04ca2bc45d18ab117662e442fe8e23080e3c945f088c12a5e3b448e28a7914ee35844cb904f0bba0f7c1ee847f218a436c0f990229e4b2e445948ab117462bc433b867922aa2a2c5ed88c32c462d3c792906317993c965948b9115622bc4b118b4f0d8e4c646644e2384ca2f7a6cbc4a501d6404a53ace611d0d099635486a104ca2e3c5c9875524ee2e62132ca750d061aa435088650d3e0994a618f9b0356365c5d88bb517761d5c0fac7c309f607d43ce4d9794ea219413294c3035621a471186a110da3c94a0894c303564ff46cb967b28463b443ab8a7914fa38846b08ebf24ee34148b989d52c465a6a792c865298606ac4348e2328224302132ca750d4221944348f252172501cb3b92730eba0992792ce232b1606aca08958b29b5388e5c4967303565044b434a758cf219dc35486a10d3e388c9818a75278a3c945c78b9328524c029e2cbb1176a50a49ce4f259e4a1a849e2840720c61a84a038bd12332230c5bd8fe31eb22d92792cf2528321aa4350869f2d3250a45a88af5156a2cb4b1154298f86208ca1b88b6a833004c00b8015235e277401989a12c4529d69818e23173243043508a7522722f52981ce230cf219dc8aa8b990d424c0c8318bd4a78b004c00b801520c628128aac69f2172501c40592ab0f7a455445b5303a2664efc2248bbb16ae2e148e9c4071c49388e33c86770d421a7ca0c8ba10a3e208c5d587c327890cfe1f3833f174621f45c88e2317c223048e94e23976619e433b8a8b17222e8c5948ab115e2388c5ed88c32c462d3c8319302a78b22dc8aa889aa6072ca45c88ab115e2588c5a78a8b179a4c0c5ec9319a3322df42118f5927894c0e1a688931db63fb67ac8b669c472e8c9df842108922df48c09689169d24de71189369f6b46bc69b91d69c6f185c4444e1f9c8a2d624bacb591c7e2e1a28fc013002e4c6219fc3e7067e147c5c58b95171217f470f8975173638dc1c083c522722e545cc8b8f0e5a5044b3e4e378fde2c5454e8ee516e610bc1d6930f14f226346b0925f07120e2c2ee8241047e54224bacb950c36229433b867926020bdc4ba89cd16e525d65c58b8912ea418c5c74975875a17f458a8a9d15ba46ac7ac8b5d047231c47c987e70fe203e44ba8c069c3f2e245c58b95118647142fe887d17322c5454e8add168a473c32386531c6e3e6c5cd87ef1c3e0e047da8b5d0e620cdc73c84c12cfa1d5493b930317260d3c1a88f4b119a1eac4794fb597361a0c1e195e91fda4c042298583142e190c4ca83a306923ed49814fed8392071c88d83a306924f2c29893029c3f3b9470f4e37972a230c5c48b45239e191c5c586770cf24c0469b889b113e2dcc3d2840519da46645ae8731066e59946a78a868a3f0cfc28f8e371186418c7ac89cd217938de19f8e370a3e516c4618f25880e563c67695b11fd9147e1f3833f1c6e21f428f81ab1e4a504630b804b0ec23f2434381c7037a3d22792c87d1b2e3c943f795ee8a3f0f9c19f8e370cee19e4a14851f176e50444e68b76a823101c7f18f5916c1147e30d9063139a21f4a8d8f59253e147c203834d23ae2dec5ad96211d9210843d388b7104654fa28fd1c50bfa101c1a684231fc648b45868a9515aa435c5b291ab05ee1cb4449941111ba549c203887d069a0de41bb966d0426086c28f55278f623fa466e95f4aa373d6485e542987ce19e433b833f1c6e0d3486095271f3221442029429176e32545a481db08460eec6de8b771a8633b44d2951aa853))))) (q (q (q (ReplayFast.packedGroup 6 0x38bc5258e670e160cfcada48df99da3d645bd8d3716990bf61fb81011c6e57e43d283db0c360bf219fc22f06ba110c4e6907f1cba443217ecc4f067e2a9458e8ae517662edc5da872d1186518cb4693d30ec233b47ac888316ee2d249fe83ab03b617944d38a0b1496211c4228335065e39fc3238655113e44bc20282fc8bcb388448f8981155d0cfe62794071dc60f442fe833f134e282c51b8a4b11be230c2f28bd913b22d9c1dc833727a61ccc7248e9f0fda1fac2c984050822104c44f8eeb0c8e53da4eccced1eb22df469b8b4e8bcb17944ec88c30e5a4c0c2c88593013217f471c868f0c8e195444f840525b21f9c9e988471cf22a5419a84c100b623dc4e789650a361dfc8dc870b144634d419782ad000a57d296ccb69077255624ecc8c30e5a4c0c2fe8e3929ee27644e6929f25b21044209930b2c5244bc1a5921505f6263a985c0291532115c54a53039c9221143f38b68a5b31cb44618e9f066a0cbc19b8a9525b22da22f2c5fd0e5a38e498586470ca6195444f84050bc94abe19788468bcb099c39688c30ec233b47ac888307563a7c19a832f0bc938e601d8037007247522f2c8c3127e17f42f280d103b6233c47888e700921a6c09792af123603bc71c45e591862d0c54885e526054c2e7ac89d98bfa230ca7b872d13b227844f38c93188e0becadf8d1f2c4e39fc981c72d11862d4496cc7e7255e21124ecc72d118617f46828e4516a22b443f38847108a0cd419792ae91bf501c5ed8be311be191c44f840513b22dac1dc82191ace299c50f834b130e2e041ba89cd01a22d4a4eccced1eb2563a46fc5fd25b22dac6b38a15143a287c6498d5d19c6261c8898b3b0e5e2dac5988af9157217f477188df0942127c652931b266a301c4ec81d30b2a1a5296cd2d919da3d644f58b8116a624949c4433f8bfa501c50c8e21123e26046b08d0526064c2c5948bd915e62d9c557833ea61717f48898d051ace31ac39691730dae4c2c32385b7113e10146b393b9161a57d4557835116820de44e6929ea7731d84676888307560de41a8834b2c754c2e7228b3b00622c347ac8b08a60717f47108d051302247c50c8bdb1662359c5b58aaf1ddd4b667228eef9eb22d4a627cee317462a845708ba729662e9439687e7189e4ffc4d38a0b1496211c4228335065e33b47ac8b75168e4ff41d68f45069639fc323889f080a3e14216912f03163bbc0ea4e37a9b2226a627ce67131a247c5ce8b1915422e943f388e3183e4ffc26184c119da3d645ba8b4727fa0eb492f8c5103b6032400743f787b6516c771810107ee2eec5ef8bab15822c0459c95fb17aa2fb45fa85fd0d421cb48e28e7922a6130c26089811ac2399c71b807d1e6621ac0738c59045e2e141ae89cd19da0e945ab9561075639ea1fbc3db28b63b8c08083d10c362eec5ef8bab15822c0459c8bd517da17f4350872d07ee2f9ca248c4f0fce28dc5259077186f211c4228335065e16448e28e7911ee016c2608965139e146c3bf82ad237200143858c372be94abe8e2912e87ef0fdc8aa913324cb111c9574c4f9cce260448f8e2114322f545ef8bed0e5a1a842fe8b3915822f9c6278af311c612645b78aaf09761d845ab8617232945568aa836502de4992957c16d2aae022433c9617246314c41f7515590460b04a0a86c10fc714c43d143f78cee48f4297882119065194a34864525261f8c1fb879e95471cb435087090e1645542618aa31369455639686a10e1241dc26084a2a2a71a842fe872d1cf2130c5058a4b14f2570cad9806711f6454c4774e378e5a1a844538a7914323884751896d2c4e3fa49184791a5261f8a1edc1012c221e44046808b27723b8c0808bf517be2eac5ea915510d64d6c297880d19064c2c1ed8647293a190c04381670d8258321edcb3916022b045fa8bbb2b1620d471b83db17094556ac58bab177647145ef86a10bfa2ce45808ac117ea15a4046808b0202186c8aa835d1c6e191c329949d255e51e45f388a71f8a29e453b834f06a2358451a9302a55f14bc40692a31906021a3c8c10127721e4434186870386071c0e48aab2b1620d47718bbb17ea2f7c5d58ac116022ce45ea86a122aa2e14435935b07b6555c323930b223614c472c91a786ca3dac8dd91ad01892aae1ae83a3234e0ea23c8d3b92b163b8c0808bbb17ea2f7c5d58bd5285221ac9ad8791170a0d7471b92a30c8e312c52c958d0fba4b64aab4791a38a17f459c8b01158220d421783ad07b6191c3298c4b253a29640f186c30586512c4d38a792b6622bc3f288031d5a1e7403481670f221014916846d1556074c4be92aea8970eb44c68d6124be464c1c5950b0bb90f6e1d6842f0bfa0f6c5058a790d2653dcad988af100623ec4eb8595243a27846098aab000e4fe21edce21131a358459d925f2326177412083daa853562c5d58bbb238a2f7c3508bf5020245541ae8e370c8e312ca148a791e7e2f9ca0c92a314b150a63238c4b1756194c1ae86a1177617f459c8b01158238844c08d611d4625b403e85dd06a2039c26088c511de0b34a518a592b1a0e8c1d583c5160e16dc9a34e379f420f1471b52d982da4b62a0cc8ab114e10843f287dca5471b0495153c5acda0dda9dcc10126333c2cacb844f1e1622e42239132a607177426088cd139623cc28d87af0ef534262978d092c19) (ReplayFast.packedGroup 6 0x17f48e28a1716ca1cc419b8d1f149629e440188472096019cad9930f115e1e945e7912f16f61084166835d1422305495185291ab238ac5024d1f866e1cc41dc91c50bfa38844c08d611cce17748a884c11a3e29ec53e8a7f1dd23afc47088472b86370c6f08e111d5610c41a8959e9b8723dc4778a3f118a1edc1a88fc49a3f130c2fe80672b66229c80b8c0710d62cec7558fea942f347c53c904b261e22bc5e78b7b08420d741e18f691422285c95183a3074230542948a052a5a3bba68fcbb1238a17f45928aed155a2f344c68d61209e17743b080e7098613044ec8b7b06ba0f0c44383a30c2e10845a688af0776076c72d806314fe194c7e388e108e130de39685fd0d4239e426084c3143238846b08e672c4e3a54b159113209e550c8a888f3180e297e07a88cc92e719540ebc1d70d2d200e53c8a4b141630dc34d41d187b607445db8bb305fa2ef43f7833f29860fdc7718101100629e452f968d16c24b2446f8b770f4a0d749518973084222ba4b9cf69142230542948d5912e52a967ac93fc94bf3b8c4018a79176e2ecc5de87ef02023d6479f930f115e2d245da8b770842473c1ae83c31422285c32392a30a5225ce7158a5e90072edc5d98bbd0fde1cb45728b1d154a286446589811cce589c4018b610772086419b8e9522a2436413e849f2b7223c447788e7118a011c1a88e7a9007099c3b09695163a2a945a493fd0bc9074619f83db05fa530c771810103a2200c4b98b670e660cdc10c83b917c247142fe8b2915e22ac468f89a7141629e4ae1904b17b2370c3fb87f5249e4c0c36b8a15143a287c6ae8ce312b6261c13e930b008e03440318b0721214c2e5b383b916522bc455888e511ce23ec47881d308225472981c7b3106e3bac96cc1d30d35493e5f088690d3e5674a0c937d1c19370e53c8a4b0e660cdc03388af109a38bc21887b3225d347e399833704320ee450c8e21119626046b08e95005a09f42ee80cd01a2011c47288e724064cd423b9452986f22bc230884c92e72f84080897314f2412c5ec8f59169e396c8da80f10c8e039c9278b7c92e71d8413385fd16522ac46b085e5209e17745a780e70976012c1e38617220e006ca10480383a21cb4350833f07b60bf4a618ee3020217f471c880319ce25cc3f791c5186e282c4ea915299cf341466e8d1e986f1cb450c88cb1a3e30dc58683b922ed30de7338f33045e358482780e7131a1cb42fe86a10fde39e426084c313b230dc2f28b5b16820d741e283a4986f0ee419b8ce692e70f4430d8ac5167a2dc41dc833719ce30dc3b283b9066e339c50582190d421cb42fe8e39238a25cc3f987f11b86359c74a9627106e23c4ac9869a9b87285450f8d5d12b61774383827692e747141dc833719ce292c10c86a10e5a17f471c88df20ee213473c87b30b22130447888ef11ce25cc6e1895313de288c032827d0bc2301c07780469b87274c7478dc299cf0864350872d0bfa38e450c8e211196260474a802d2c5609f40688ce690071a8419f81d10e5a17f471c83db05fa530c08083d10c36200c5058c371eb24b643f791c513aa454c36f91b515214b665ac943b0c8e46d407380f1170e493e1ae83c320fe4a8c1d1831d049601048fac441293946d62fe924f1c0130de53c8a4b0d421cb42fe8e3925c245e461b904b238a2ad48a94c378e5a292c970917920ee28dc35085fd1c722b145f487a7186d200e133872d0bfa3b8c0808a191ac2347c7ac8803209e1fbc0738d610bfa1a843968e67194a099c3848ab7045e41fc8da89d5149a45e28dace670bfa17948fa507f86ba384a401cb3d0bca2d620e8c33f05fa0fdc1ed8ee3020207445b583b9298647142fe8b3115722fbc5ed8803134e282c53c8f3f17c6313c45588af10d641fc6f087b50a92153c349507f8e5e08641dc85fd1ace299c50a8a1d143e10446ae8ce312b6261c2ee8fe91cf61c1c4788ce704f1313e210932d06ba3da450892a3182a1f242948d591c56007a401c72f04320ee42fe86a116622be455c8a191c42232c4c0898d1ac2399ca298fe9005a413cae8849f019a034407389d9266a2d4c5c088e7078a0d7402383a5045e09e20e8c3db05fa530c19f91c50bfa2f6c5f78c4f134e282c53c8f3f17c60f6c17e94c317b62fbcad98af915720fdc080907f115e200c7ac8b5303b63e1487a841103a141fe3b08421265a0d741e188871ed228441d183a10c2e3054294952d022a3bbe127949c989f099c2fe8b3115721794777433f87b60bf4a6183f71dc604045ce8ba315422c645708ba1175a2e9c39687ef067e2d7ca2183b9066e237c3d98aa3134e292c53c884d00ce56cc89781d927912a8e3f788df0f661ec419b83b90e5a1a8450c88cb1cce514c0328a612ba2454423b84a3136a26ec47d88c500b610cc1a8841326f5237e8da8d66867f2e9c3f7872d0d422b8458c8aa104ce1d8419f8ba511be29e448f898d1cce2984ae88f33098208bc4ec8b7506ba0f0c44383a1074a17ec30b843f01ce2d1c9cb83bb03b6011409649d9869610bc1d693f891bf4c3c4578b7508420d741e18f6914224a8c1d18a17182a14a4715803e867f1fbc39686a10f4e412c6fc8f4b14f229ec1978a19131a399c77486d5148a2a8a17ec3f707b6040471b87a52bf2501c17e8bcf179a2e845d88bd10fce230c46f8b650e62)) (q (ReplayFast.packedGroup 6 0x3d641ed91e50e722304a619273170d1ce68f281db0776034413385fd0d8e25244f089eb1aba24948b98f1d1c02018c09780e70126012447288eb11f628bc39c832f08e210842188d23170d252613386c711db391432991c10bfa444c43e8d0503b60eec06891b513aa00dc0758c1d025e23b44a48e4b1f75307648e891b1a8635747dd84a5204226ec1a7925300b5252602488ed11ca239c00484c10d56252447887130822434c121415b925a056a02ac10103a2285c1388a0b149629e4a19805494870d741d049b99c7a2e124a3cfc7109907969868bf480ab099c2fe89b907b603441dd81db128e27844f58c931aba24944c3938922e60154700812f01d6012447288c50d5a0d3c38581e51cf5251e1ed81db0776034413385fd0d8e251c4f989f718a624949a343db9c522d6479f88af16a210bc35a83db1685251e2fe82670d8e290c06883bb03b639148e086470ca612646cb94c31e3a251c51489231ab204ba4a3c1db0776034413385fd0d8e4e2447684a5025e26ec48e89471a863074809835d07860f6c34f870b045e41fc1d0839d087e47d2809d173170e2c4403195b30245365e85c90132b162fd479f8be6983b0eec1a58f411b7a39ec208821c948738a45ac8b57261a290a4dcc5fd067e26e460e89f693730cfc2fe89b91a3f27ac60ec925249d26e619f85fd137228a4491924e93730cfc98c945b0bfa45cc363938913722d5c1dd81db23822fb49278b39170a3c74631891b069603c44da8c13236511ee72291c101d64ee2138c27108f61cc450b887d106a365ca618d61131a247c71081d10d8e17f46828c1d16e22c342ee84c3098227646e58d1f01a20eec0ed8e45238204bc32988ec983b0744a198c1c9d8338f45c34c1d942e17f4138847b0e62365c6b0891f1c4207443638101265a307452180d10776076c72291c1025e194c6accfbb11d9290e5a1904f06ba0f0c1ed80e72bd20e8c35b86b9087e1104521949d02de198407280c4983b17f41a583ad183a4c0c5ac4c1d9ac2263490887010bb911ee50b8271106a365ca6181d102020f4430d8d590d8e502468f8d610bfa45cc710887d1a0a444c73393891196451c6e58ec126fa0ee419b91510ca611ec8878c1d0b7d4e2626095a4a21f23944778047042a09f223dce6713021b1c23d84a5221e26ec1a88eab00b54df671e8b109d83399c6e591511ac217f48b98e2110fa341436385b9167611ec76088d103a6246407d85e0a28f35842fe91731c4221f468291131cce2634363834b075a497c7a091470ca64e242df80cd27924df411c921116794f261a58b71161a4f228a3c6c72812347c6b085fd22e6388443e8d051cce16e459d847b221e164c8a3904514a150266b085fd22e6388443e8d051cce247c06883bb03b6391470091c1025e194c075847b11da45448104d1f9c4235842fe917310fa34145ac8b091a3e2d026acc1d1142e365c0808f591ab14f26217944aa713399c7a0847b0b6e129481089b501ee23e4493815a9ab3099c2fe8e67123e38843638d5901a20eec0ed93479c8a4704097865308f623b602488ed09493566710887d0bfa34147338d61131a2d64584904f0bba039c26184c113b22d0c6ac83daa65b2d5c03e8ced29e54c0e6b085e89d8323144da902118c6164c7608a509b2f04040e8833f04e2247c50b85fd1b2e1cc49818b6e9b2f2ce4560898d0d8e4cb45b783b91b2e38f45c2937d047203dc73e4d979cce45442fe8b011582247c7108b5728f64d1c700865308f6365a996c5fd123e4c0ea19924f96ae03441dd8e012af6039c1ae844307860e8a887c6c7204245447a08dcb9c7a2d6a23dc4c108f61c224dcc3c30c760f6c117910e84e3372c92781d1142e26e443e8d61131a38842fe8d05260635842fe91731c4221f468283b91302247c363932d21722d4ca0b964d01a2076c72280eb1f7609c2996cd610bfa45cc710887d1a0a0ee44c0891f00fa2d5ca3d934701d63eec06881db04e3194c252812f136a09c4462834f1cf526e643e8d61131a38842fe8d05260617f443e8d611c421b1c99690b916a6505c4dc8e44a65b17f46b08e2128f64d1c4dccfbb0ca61ce425289b9145d372e9278a1703a2040419f8dcb26171cac5f68f0b2b2e220c89996890cf20f24afe88b4a49f285c43e932d1ac2263471081d10bfa34149279303a61635844c69302a0271d3c809524f942e35842fe91731c4221f4682932d249e399c48f81d10d8e4e2485c8b53282e59345b58e4501d63eec8a893b98ca640829c4cd611c42562c59c8bed00fa2d5c9a38b6f0e9e03bc07585dd1f7612642618fbd20265022996c10103a20cfc996968917d94df67339151131a08e492f8711232610ac80b532d8202074450b93fd067e247c5f68b571e1603441dd8e012b2e55ec073913308864c3e0b68aaaa61742e45988bef0bba130c2608e3d13b22e02981cb3917ea177471e84c3098227645c24d598d3e3562927ca1703a2040419f8dcaa12319e4777c4471171372ea19891f27fa2fb45ab80d1077649ccabd4dc391860eec0ed869b108611cc2388411082610ccaf64a1783a2285c0804d599b9641fa50bc33f17550fde4238d4f08e50f6e70683c32bd10cfe7cc885126b10bf61e38d6a83a30f6c17e94c307ee3b8c080833f03a22f5c5e68aad15da2c945d895b717a2) (ReplayFast.packedGroup 6 0x3e6c58781130c8a18fc04592b68923172c19f89710cd601542d3835d1c1a03fc24890e3087e30c42f78e36a4674ffc5d3518997c246245eb4e3780aa19c402685a71c1a38dc2af84ff0ac6463a618cc3104060ea28fac5030916441a7b3cbcd17a22f3c5b28b4d1e7e1cc453c91b1123e08bc7b38e00a37f4f4c5b351b1979a37e45e744918b4e38341ae8f710922321c1018207099e5634aa883fb068f0bac1a350e38ce219d400a9434a17f0d7421f91be8b970cfc4b894c300aa172c5d690bf23fe50ba85fcf91217e04241e286752361172e4b8833f280e530c02a90e31f222bac2e58e2397c22fbc5c38b7117d24b8471145cb9f2252645759147075a2baca4c9147145e29ec77491f50b964864964924ca4332f6c5b392138f4e3cba2e5caeb2932451c43c9407145e29dc8fa888b1c6229fc470842f2b9629ec7748a79130228642e587a71e5e1b5c7ce834b21022b5401851f597b24b245b4518997de2dc45f492e127a5451e5bf8b8127a62d6a871d1ff00a94306450856726b137661d68dd8a1732dec5bf87a7170128ce34d8a331e7d11a62348e00a02738045a14a2f945e556c5178f3f2af112b637788a1095a4d627f3c661182a345c11286f09f37169c2f885f3091a2c3c3224f6185de08b27a8c2f1045939be18a82989b1704246c549719cde530c02a8f511d4e2f545ef8bed2a962dbcafd88df0f4a25c436086c31f3525c61ae805512e23e6c16194c716561e74116852f10620bbc7b04f9b8c16169c52c91e7286a10fcaea4f9186ba42fc08483c5209a19c4ac692469ea3015478ec60b19e13a9eafc8e369d1302841d24e6f80aa1ad47be90630c16492a476c8ed29a538e673788a89c5346247394de396e2438c5ac4dcb970234dc5a94d97a58a3cfa6b6d23d226535662a290209a4738844b685b906ae0d5492a4a1797ea51e450b4d1f963e1b7262bcbdf28b62fb4a24940717aa2e145f387e703e62dba627c7e717cd30765d08ba7175a2e949458b5e95d72f345e88bd716ca1cc4a204a2fa93222ba50bcbdf17aa2fd45b792c917090796ac581e5170925c62d685311d4e535ca82947d24551f3e3e78a80927301ac03487e083a31bd40a386f080ab01540e88bba91db18d41ff41d183a20cfc08048039c7a2d22381ce3d27f901560e8810100aa0cfc5ef43db96763fbc7dd834f204109c6323846b08e210143478d6d1141015608081d100aa0cfc3f2827107b6200ca2d42718202074402a833f142e1c0c13848d98136005c94191d724662362381c7e50e062fb4401cf0b116a565c227470396022ce456088a50bfa525c3f283d10c361f9c3f987f117ce1ad44768b850696200c4c68d6124be048c4b8896d0e0658b4475c0f70bc5200e5f386b511da2e148f28b5716022ce45609497134e282c49c943310062dbc2fe94f7238a1a4c4758949882244ba49cc9a723ca2d5c1d6834b16022ce456094972866200c5b78337047237546038feb1d5608546f1898291db0d74221910d25461f7452c4271942e17f413844f18d3e25b2138c10103a2015419f87e52bf62fd43a794790d6a1eec57592130de21e6c3ce9133150643042d783651c1a44645c2941106963b645ab4057a3760b1a02ac1d10202015c19f80552632516a02ac10103a2015c19f949700aa09c450b84f110060e043638ac116de2ce4580875511da2fb4b4483c9110523b61d6834b1496269c71783371baa2134476893919ae23aa49cc593066e08e41a58411082623dc8978a3f08561edc49c8771210523ae2c88593075a0cdc6ea834b2b5e11ac21588fb11d644ba476c6550d1e384439c912e89e304040e88057067e01541388a4b134e13c4401cf9b261513c6080833f16de2e144dc875508862d5c2788bed2b2e22e433c938489e3110c1ae83371c5e2a1c3d284051a262c6c0b7899515060ea437884f11ea1015e0e8805707b7562c85c94c280af285c02a827114f2074408083db03ca29e44dc8bf510062dbc39880569007229c457935b17da2e145ab84210d6a1eec5759213236a44cc073930e80af29e45258a0b00ae2fd452591790bfa29e450589a700ce56ccae18803238a2b045b78b0116ae16447e3912f08222a1a1edc05504e229e450b81d102020f6c476930d16e21cc453c930d16e22c14562834b070217f47c88a4b066e21342c78e2f0f4a1d5408d8617145e12645258337109a164c717917904720eb443e85fd238a252478b89e113ce324c6098d1d27123d0473e8fe7221d28be97a86ef0dee141c17782e32a2e1adc6e2803c92931e9450589a70c8e1a3c450840518ad23b62fe8a0b134e23b43988b711b962a5456a8dc3168123b653c8a4b1416015c52591790bfa282c4d391c511da0eec0ed91b51cb61a6c87a80370dbe03bc32385911f8e211c90c847291db29e45258b4116b22d0c7178f3f115e200c1ae87a516a210842c78f69142230542598e8880af45e443e85fd0d8e046c6e58ec1077238bc19b8f3f00ce229cad995c3109a4714434886b0b2238e403d88fb147e1edc02b88eb9d5625fc887473988560cbc23843dba1722fbc79f88af189e2f8a02aca1704e2282c4d381d10202015419f943307b6516c9398b5723ca2e121edc33f07b647945ab43db867e17f468f833f04ce1b1c4768b5680ab01541388a791416269c50b81d10202))) (q (q (ReplayFast.packedGroup 6 0xacc18a83fb21c210149fe958f24aa33449fe8cdb06963df65c38b1115322dfc5a185e58bca412a66dcbb117ae3df45bd4cd1a7fa3b8c6688cdb24ab2e745d68f7d16e9336e9fe942f24aa2ef45a4842f19b549567be9254a85f2ddc5c38b7f11163b663518a0e99a32ec45eb8b7b1db22d32633c8770c7a18fc66895629423319c43a8a110f9214a445095810c81319e43b95bd18ce4d1e3e588a09f0f0f0c7c35319982a123431a872118ca20ba7becd6326190fe655f83f899a312340b6839d8e4a437c390424980aa1acc39e82490b4e3df4757887706ca3f449d887250e42334498982510b0a14c4417424980aa1cf4359942f2ba6220c1248f2309a2418c98c8c7f04b20f22124c0550e7a50bc441906304920f24ae9873d0d660e748e8808923e220ba124d42f00aa574c39e86b304924a4c7c1934720261bc43778221095655729a3d5d323e23cf48998085159b13342558acc8493574c02a873d0d664d1ca0b816d226609241288eaf0c7a1c942468084a68f574c8f8929d22664d1c042542f80aa1cf4359942f01160234791935309a24d7c2bf9435251e4c9c62584b326324d647a954358d663f9c1269466a6a716142c08720a51f197c60a93591e323834947530ba6164d4c377542f80aa3a9c39e86b3285230549188f190956558c43b5429a82e059c68b94a50ddd505e3208d790aaa5a8aa0ac64502de0fd49968876a8131614757864502de4cb4b1c53eb888e111489950e18ec20f1c87050bf878642fa9e6c6a90ef94f263988e2e9afb50e4a2f8bdf17ea2fb45b78b8517ce35f4734946ca773517c5fa8bd517da2dbc9458be69c23517c5ef8bf517da2e147088b6f2bf60eb41a5898f0e6208e4629870b10d238e2124c089011a403c1108248a72f2f7c5ea8bed11be2dba9bec34b201131ae3508cdd18d530c66188bd4a6b7330c042534786c64bac3ee532d8d6e1ae404353299e1a4c6660584ab010d330e1b28cc2a6171bcc82a8a8326154c3e11c87ef1c714c2e1b183faa6070bc411552f5856651cc31f52b7a2b62d5a92acbad177a2e1c7128b588567312c15e82b3294602121ced5d3073a04549f5525392fa389a927d2310dde1564037524daaca2fa204fc34b013d0e76757835d1c1a1adc1ce93cca4631bcc17886ee9afb52646be51f1a31205b4ae9955701054626044808b2461015602a85a701ca19cc3059601299d45260459118a08f1cbc82350ff956a2bd45968c20a1c72ab45768b251841404e2b287e09fa3010c01f85f887630ec473d4e8982120f14744904c9f230cf412782989e272e645b78f1317093dc643983a89ecf12ac82a4eaf8d7237b270cd5e1080138465ef8b6f1c322e126b5c5f30be2040c265839d1bda321a68ac86110ae0c541a045e58bca29e267dc1112505039602a8c4101c9044e64381131a2933462d394950c8932ce5ef8b57170a2f9c0ed83b5085e57fa44cc36321fd1f8e1058294868f076c5ab40e5868e03943f18cb311322e6c8528be117de2e1c5b88b5925363c4a44cc7e301ca33441a3889899a341b402a48438c06076c34d884308e1156e28285030ab61672659c7e3068e530ca5a87e301ca0d1c8318898942f2dec7898b6492e72d745c792c916e52266a618cd12cee3b8c0d591f116ba59fc5b947e381ca0d1ca6180550b4e182c3b091ff2d0222643168a7914fe247c4c68e6711c225ccb3d87e30756221a4b9c0e500aa182c8ff924a8fc73b943f18a1714c212ec2fa80e72652404a44ccb9b214a45245d647e39fa22d1c8828b888c5b540c77394ef115d0a3e1e38cfa81cb0d1ca6180e50c5a51c2072c347051e0154072862d0c16438c17b87e3298652d444c83ab1ad651d244cd4c3284625cc5d18ba5168e2e240ed8407113125cea4c944f2986285cabe8a7b14fa29fc7748ebf11c251bc54e8add16ba2d1439883371c5e455c0ed860312e621347088a6b886644ba3f1c60b0b4e04241e28cfb0fc613b42fa47e382120f14aee94208c5b172c02a431981364e5a072c055068e530c30580ff296a01542d3860b01fe0d1c14786710fc6530c33a90e3063259ec771942314d632cc50b8eaf0f4a051c44d94a90cc2305431680e529d257cc6434a6b94d62e22659ccb300a93abe3f781ab11be2d7218cc60b0b4e04241e285f506325774265825500811f8e2d386b50f863ce4886955306be14c46434319874a0e9c439835f06c2114c18c83210fc6021250bd52f169e3bd45c8434780aa182c1a3497183420392248c3c31d5d0d1e248897129860d1c6538cf1142d38de32292b70c7d388e30185e4868f25c4248866b298601541ae8ca71756172c7c883470ce253848c494991ece30c65f38bed27a62dba1a3c35d0b4e3dc42f991e7099e0444ac68015057a09541fd83470645172e1e18cf6892325c402a85a7067e571c3058971067e501ca6180550b4e172c2488c310cea044c2fa84bb1c6e2bac7119219a93228bc53c8a7b1cce3ba492c8f9ba4322f6271bd4072986099c71b8be1175a2f5c5628b3d17de2d64970872d0e12288c5148cd51a86248c5574e3784ce28bc53c8a7d14fe388448f89811cce3afc4708e3717462e845308ba69c6f5264a038e371f3629845988ab9155e2d4a7cdcab116522d3c557c603155d38de5e68aad15da2f445a687090c06370a618c5a70be6) (ReplayFast.packedGroup 6 0x29e4ac3896c84ff1d0c6cc827f11050fe6b0880550e860fe4a328d0887f301541fc876687df19bc16381a31b890ace15983ef10e2015435f86bd010e05bc32285810b0a154c3598c4b1b3e0234045824908aa1d247a8c72704a64c9a75dc52f103a320a1f7c24907de0154159808d0116115412c8f528c6b18d43204ded8b0a1604705463586c6197c60a9359056f0adc20043ef84920acca328ceb10ee565404342b380aa0fbc15988710d7637b431a816f183b585475d42b380aa1d241594a8586c6015488c80152ad23d4413942b3849230741b183ef084201543b3911911020acc3b4946f0e46137c12681f71b324ee2159c0550ece05b4044958d06c610841618401150a101402a88810bf6169ca2f9147269e1f948a484bb0c2e0acc92a51498e4a31fc117945f17da2e14a018b6ea28f220c4409063079231fc126822109d60a5260ec0550e92307285cc74900a930761f7824900aa1d9c1fc946f183a34ce2d685af1bdd30760b6805522921914246956287f305b48c480830b5e0fe23b3c39d014231ec39143f980aa18fc3228f830aae14c43378def03420d9470c8d3287df01543a4805507de1acc35d86bf0d7a18d432f8d9f26310fbe02a8749049201541f7836318c20fe43b48723014205b43b34769864220ba3b3d4c300aa09241f783631e7231841fc946f09765634210822f049a07fc200840526b2197ca0b86410a121d9c5f78b8728062dc23b3cee3298630749d5922b1de20eac3b3876911161a8c85c8fd10fd20d2c5db85fd141d3f464458fd0a17355548a34769a8e22dfa3b3d0b9261a51c41a587690ece575a915d4c32b1e4944911c7e911161e9c3518fd18ef656a477f43f986c64c7c27482c3114210040b38abe87df33ac1f783f58b5a3a9caae43ef99d60fbc43b8e0d07ea18fc322866107f25574246946306420c7439443f987e60fe4992808324cd33ae2d7957087df37bc2d6887719d60fd4330864507f21234a37424984925844ae980550e861efc1f7808b011a3df640989f49eeb2eec5c292b90bb91efe35e86bf14b10fbeb0880550e860fbc1b18da704ae0054404816d23760ff420f806b034635e208bc11703c2072a1f7d6112ba601543a187bf1bde16b46758f75091a0fbc322881502ce1c8c33783110aca157442d4def8082010c3924ceb8c7a18fc0b6839d091a010a3dfd5d323e237bc40487bf05122b8c0b3900f19d53dd6b08929300aa1d0c3928721102a437c163816d1f060ffa7a9c7491e45389626893269bdb015443886bd0d7e1acc924479197aa2fb45c2955f16dd18d602a88710d7a1afc35d94670e964382159cbbb170a38945ab424980aa092415985a71efa18d4ae9879124563d4c7e88f751bd93f4602a82b30b4e18d4ae98f53049248ac7be87911fa237b66f692932aba4ec424b85570cde27a4ac882c69fa3574c2d391f104e6302e00b80151fa118d602a82b31efa169c31a84d92cd118d632f85a70c6a1aec75d8f528c6b305432f85a711da383479c8ebb06c6558c60593b1070a18d4a374f7d8b4e312c31f8c0b1ea71af435f8fd0981721dc706836327625252159c0550566302c43986bd0d7e021c0b795d3189646ec60a4c0b85660234045824900aa1d2426889f50afe3d4c7be95d31816007463f8d9f264d302ea32922b18153df67a9864700aa0acc046808b0e9227d440e87e51e4608bc9a984d10492198460a928f03ba3c641338f8718fe21dc32293f106920d947a48c0b1dc64ff424c8f7d175a2ef45c38b590b720eb407892229efb530c928888b24fe3df4959c3ad285d3df69fe8b751efa2e0293fcba117622ab45768fef256549465d28bb52af22dfc8c08b509ea70acc02a808d01161d244fa881d0fca3c8c11784d10492312c97a9563010e49fc7a98c7f080a530c771947324a22fbaa39d3ab228e51c4351888b0696274c4c583ad24214eae5bd92f127554c3685c834b275651c4351888b13a629dc986547197c655e45b49403866e29c29d5cbcf17a20eb44458e70a5eb023404585ad280618f2978c34b16f549fe12c8e0b1e560e842c2954ea4a32fa45b88c67a7a62f5a159c24900aa319cae982b310e21af435f9249a4564924021803d24fd0ace63395d30492015415987910e9237bca3784cd2ac6557443b82570c6649444174defaba647c41398017002a010c66842b398ce574c02a93ab0e9251bc26695632aba21dc12b882f25e24bd415981671bde0feaa37c7250e420c7c41753ababa601548f8929d0e92334402187dd103e0052668d3ab1665319e124805519a2319c35e86bf0d76519c32f86eb0b3a3aec0219326a8cf015435d86bf0d7a21c4625863d293e010c2a9932698cf334402a8c67182a23b478c8e0d10ee558c3a484cd262518d660a8f1911da125c31a8c6528c720bc92254358fd22e92a17c42f1c71319e668824900aa312c508874918ce21d42d6955d04ae20bc15992f107f6105411642578e46095c0ff95772679334612480550e96334443886bd0d7e1aec870865f0dd64c662ce8ebb008600f428050e1989618f4a4f8043007a336e2a9850099a301543a58cd1182a3c6443b88ed2ac6133498c872504a20fba476c65f26b230543308abf057623b2668c0551f0e1d2c13382492986312c5088c6710ea16b4aae8c7f049a12ec39187e5105e)) (q (ReplayFast.packedGroup 6 0xf20ccc1dd033206742e94c578d6a4bda3edd0d723ae3f8c980444f803600741b38f9686330c6486f8e6e87232e645c2842307210abe67882ae87232e645c28b571a762eea157c7db18ae0e048cc82af2122110c91e88d8855f16843ed8c5723323c9c15788b9247a113a157d199089635b445a82af1042220c00983912a7a4a5a6b6c44b2915315e3ed8c5721223a9c8aa8d6d0fb6315c75391471cba22d28a3c67727d5397641093ea98af4dbc8f147db8b421f6c33b9597117222d42c28645228e110ca0a8c571cba469e30a91e09cbb43bc72e4c579c0a315a8a3c7db0cee451a3edc7db26de20b445a88b70cf2469c8fa8615001a4faa8fac01321324faa8d3cf272265262622688b30382191471b801b1311446645a88b70cf211323edd36f0fb53396a9d8b908fb71f6c45b844508923c9c672861523c25302672c4490c22339272ec6111cb91f6e3f287db0c2a4464006c00d26e1446630a91e128b6418c8fa4e5d9102168489d85d5234e44623edc31b0642168472e90990c2232a444087db028e037a8fad449272d42662d0865b113e003484c85d69cbb330c72e910d23c633c63088cf0a3c73c9ca6051a78b422204ad085d4a29319dc1bf5147855e32d272ecca91cb944663ed814684af1d0c12b50e1903e478a85cc253078643f47984fa1a6a612341ce4e5997162e245b985e9168901060218041010a37bc39386bb105d0926030909100c2015412487431e16565c12bc81126790926030805504ae110c72c82492686330a72cc4431e564e3c45b4249a172095c1c0806100aa092433b88d9104e021412d86bd0e45095e02a874900c2396433b805504ae3e847da801284af1afc1b1801527f6209c12b4fa180c2396433b80551f421acc6f7839d002e3214242872304a241527dac44526c13e860308e590cee19cc02a8f83273a005c28f8def008600f48fa91330c2e3ed27c1c827010a133470b4e5980c201547c08f830e9239627c1c05500c23e041bf80129f0311149734e5980aa092435f8061002a20944fa4d09aa3e2e9a124c06100aa092443886bd0d761acc021803d010e43846cf850109ab15742ce42499bde07943b392e7002d079641284d50e41018602a824900c21af435f86bb03ca05b40e483ee83cb34240f2961100aa1d0c03086bb0d7e1af443982491cb219c43df8013087e4f3a72cc6870d0639642c3857d0b1605bca4e872700ae4a4c129834124c6017442d4d0983ca584402a80610d761afc35e88730f7e05bc684808d1c322a147c195989ea31acc43884d30c1647d42fa8887026601320f2c0550e9207926d8c98d1bb1342622a80568ed331a471541e580aa09243b4858703c933ae3d390308ed3015403086b30d761afc35e887304921da4046857d0b16021c0b7949d00ae367c7a884548ed333ac05087690e4d33ae675933d0e4e021418b8cc299d7562418d935a87df0224041836500ad0796269868680c3092402a80610e8658441fa81e506c6369c00a867502da07240e384032aae3cac68441e580aa0924030874307ea584469981e51012242c1f78db102ce33ac8a384cd1bdd349e2178b8499d71d9c7c0933c83cb015403087431a6658441248ceb011205b48a38def03ca123488d92931f060b1c90541e580aa09240308ceb27a258443a187210e4a1f941178bf503ca29e44c6809d170933ae3a183f50ece33ac6f780131eea330a675c74307ea006c8a443f58b0e162c39040618492015403083f506c6318431b924901120724aab882f0e92095a1fac0551f4233ac1fa80551f4233ac0308249234e05b40e480831a4e1d2488c4d2791da349a8d3c055049233ac85c91489f43018412480551f4221d431b91a7249202240e484032aae07fc417912aa493005415e840324571d243b351a7a6123e8602a956b00aa1d247d051498d0e4ec41ce4fa180c2092402a91191f421a1c1ce87672baa4ec27d0d11900aa09240b681c9228e37bc298911b1f060ff41ae8055099a01547d09312a28f071c0e491a69f4319d4298911b0c8e2eaca088fa0a2330184124805528de446404486831eea1d9c66193b0a23301540308249292605b40e484cd2ac6015e02b84029f03207c16087a3198614c40214f7d862a0c443914f75862e0c6c391406184920154046956d0b0e162c390874b1eea21dc70680609eeb0234045887528ca18dc12c92a69ea72ec45bd8e8716993aeeb468bb69c3f50d45d34dcf9b9e2e72677cbef16e23cbc5eb4c1d94321b741b8896c8f832eb470f8bbc87f32e84978826487df0aec3e0879c8567421c5eb424980aa0accb08824910e21afc35d87bf02de312c13f86452526023429083ee84ff05bc60e8c4a84930154159874304fe369c124808b1ef9092613f82492b1a0accb08836300aa1d0c3b391190b4e05b41fc8cef080234260ff8725097634246bcc66f175534265fa94391ee933be7c18d79150b01ac7c043f984fe0accb0880550e860924210880912160b0c75d872309761e74ac6822f049a1eec54285a707f119be2fe8bba87f32eec5d585fd170a1774730919284ff015415987431a6609fc40993530e42191426a95f084ff0accb08824900aa1d0c3b3958b038a11040b683f92872108488c94570c8a18fc1a483650c8e020c246872126261c9467787e504fe2fd4a4b88a924fe) (q (ReplayFast.packedGroup 6 0x2f4c5dc8be511261a8c6c18b82841f369c40c833d04a23194115865d052a50441e684e70892083c165885a8457206411582f110b10abe33980b7055e01541248d3b0c6e1cac2568be317a21a8c5d38879172a224c5db85fd1f6112b633982af016e015469d8637049212b2552c353141d12b62568f03095a336c771872b11262a9467593fd203638aa675c82719d52a965528da499b72e3c66d873316b918de1578d3b016e092402a86730c6e2e9c5db8bd1172a17f443c874917c6224c5e886a3176e3ec6413834d1b06478c5c04d3b816e015433c86770e7a1acc3b393608c6f18dc05b82af049201543398d3b1e072f3c43c8bb517262cb457a8ab51e062da4b118f5916a13c0e19b834d080e08641dc937b08424d8269dc637016e0abc12480550ce634ea753c98d1ac225b41c485dd0d3e43ea69dc8271a7617ec9fe874923c238ac12d83c50e4621cc9c84e2b9c0a17f45d88b6116ee101c3d38423206138162fe8b8a9a773b8c41387491a76224c6d28ceba3c63b946ef84231c0a2ec45b0840719d5381621188931b061a7c35187232a1e08bc2038a709bbf2dec93f8b5a9b07108c1d68a0f10de12ec4c98d830e4d3696676882704a24bbc7ac8ee50d3e319425d8da50846283c64a4da59eb24d845a184211de934ee3a4882717162e3c35187a719b64ab45ae86d707720cdc50a8a1f1aba256c13b822f0e4e12ec2ee4cdb971633b45b991e51eb22d1231bc0b7055e092402a8673095b2e945c48827080e12b439e86b30e4608bc12d825116ea544ca018b5e895b2e843d391e3080e544c81893bb1eb22d7a157c0b70ce62fe469d8be5020236945ee8beb0e622db45fd872b0ce602dc08084450c6e2ea45dc8bf10c5e12b40258b5523ca46d45c180e706ba0aba256c673016e0404757867719b612ac35b84ad0abe345c280816728fa190a66dc673016e04047d58a5702de38aca948cda9b4b11141e88beb17ba1f9c35480b7175219cc5dc91c505ee186c73c892916160cfc5f849298fce1aa473c84c109862cd455e89ef1446178460f80e7045e31644948b8296172fac5e987a717ba1f9c43e8b35157a34d451a96091d2237c4002805b11ee273c4b282ad161534ee05b867317f2209c7da8be517d62e5c5d48893069a101c69d8bd325c608bc12d825117062db421194029a772ee443e88270d463b6c5078b6d09763192639c4051c4d31963a692549667227c8c2889a85970b9c1654b0b8f02522c7ce462f982a18bc632463790ea18dc639900e82d7006c0b54ae38096085a0b5c16b2c091f6e129933e8f3352a4322478d8c26465232ec25109ef012c14a44f58e8a5322157c449055d0c8e40887450e4d0956224825506be0ea217cc3c100963e42157d23b28c1093e8bb8b0c841f0cf493840b7a6120abca5b82af17e238141578bf1292619dc10786790026455433982af0cb6485c17c82af0ce6524c3c6820f0cee19e40098823016e12d432d921715de455424c85a106c244345cb8bd317722d5443d83bb080e076c1278b6d1e06333c569424f8892208c91d8fb1049e039c321879906460c9423992c3134d13865e88b4d16ca543c54343199bbe2d1217ccb9717722d545c184231a7502de2d086bb187202dc89d84df09ea1c82107c2af17e238141578bf1055e19cca49878d0952138425a86790cee168432d8ea70cba083c58583cd05f2174c27b8ae310460c6444f8a8b217a10143ed42f995de031c17c4ae3895212d424c8ae29617440452b4ae397d62e5c5e98bdd14ae2e0c43d94eb08461e945858d3524d9083e15786730f1a197457794931d4e196c25485a109ea44ec107954c8cbb196ca49865d157e226a270c6790cee1aec40d8b3325ea2b8c2708da48f1b4e3c3c64c99879a0a4a3c6c5a10f1a18fc1578c989de71d64779523b88924ef23c6d2b90ce6524c15785a10cb64dc491d85fb0c263a9ca718531041f031c10782f9972e2e0c5dc82f916a9083e880820f10ee1e3444d420f816e083a9fdcbf127ce4feaa5ec73f0d6648c2a54c581091a38da64ccc9917e105c60358525010605c2a4ec4452bb15256223816d2375524e157949327ce2fc2007c1db076a003a927c6b310ed1e069278780a9270abc9fd8bf0a91715c490453fb8cb6226c44f93fb05e61f7a6d2d4351b4951f62468faaa8f3152c2a28692a8e72f9c3518bd4a8e3133424b546796f6560c7a954639e362282a1ac6bd0d7e0212a08c74d05254fee2d084b10ab232643215265a4ca4fda9f5c6b524614f3e32d87cb2ae54ee6355965884471ae411186f0a757345c03788a105de1bc29cbc363002a0af49fd83fa9e4b112479251859e52461296ec2f325b93ee67dc889e82d705ac71b524f90d21dfa49cc6b326a630643778939249d4e3e32d92b8a6b71af435f8082a69f2fac9a1cbe517a64c7e9e98b6ca6332fb47178b6e828f1b9c0a3530d904e22d2770cbed17ce3b845ea5309855e573a97ac6770cf20a2295cc2af17e14a9e41293f6a51f0d8c10741e58d7a0792946c41111a90abe3088e65055d49fe5698ccf15e50b5616a85351c6e01ac946525584a21c9a928c1d908d949260ed8b4ca47b123470b51f5904a590a08bc16d022d478e2249360a37b0864203834d26f5451e8de855a9cdf0ee45a04e5d8cee19e400b42fd8c2a0bf26b6c013002e) (ReplayFast.packedGroup 6 0x47945b68b5518c6012c21082a713ee264c92f8186854f1cb43958cd522260d2c43e8d43106a48940c3898f1322263475f89a724d60a9c120823f0e0223ac85542a790fa350c9358c531dd21aa44e98cd50fce1c4c260877f065e0c341388771060a0a9c59d8d590b711dfe66a911310fa28d46a187e70d52301c89788f11fd61ea459d85b90d3a212c80b8c8908ce1dfc0f38376830f3354889834b10fa350c8c993f9045e090411f800721560b3420883430fc60dda0adccd50ad22f743f38bb9016e2ea459a8afd157a2fe40ad89f313ee3ba462989931a0a238ca0f8f4124be405c3c48c0682b72ee405b8ba919aa2fe4889887d0ad22f743f3810107a22cd457e8abd027a186c912815b0d8e39745b695ab18c610840c3898f1dd2314c68288dd283e44bc3d48946830f0d2c43e8d4319aa1f9c9fc93891456399c4708a4b030d397611c946d18aa444c43e87e7183e464c7338a4b1a75056e1a5887d1a6a20d45ee8b35157a2f4cb0496271be203dc06688d502b602c2715c82d04d64fda682c3350f56211a631c8bb0b0a10343238c150b723c6424c9408881b312c320932d0819061e0c391791a0a48941a588dd24d61ea47e3805b04e226ec7458fbb18c534ee8bc8d05244a10ac60388dd0f523ffa46ed1791a0a211c422921d1f8d103699481671a2d09ae22388ba83a3090455b4117827a3b2c5f5826b022e04f405b82d517522ee45f28b971a7623741a6840716da0ee4ad78da103a24fdc412935e83a32db41dc80b7175221f4359910d089622ec3f293d503a21cac2064da1880e0d344498425055243ac81b440d9ece295a0e8c1a7066e101c1a68afd157a07444d389a913023ba4206912f109907460d383370d662bf455e8473150e07345aa81051e56072c52b81612642345c166912f109a292c4c083770416074269dcd3b17a535567f48cdd1be134ee5cb80b717520b5493f8b6d166a2bf455e8253065a4fdc9d9962316a923765fe86190b122374642477797fa094c30c93b31909186612993e2865b094c9db426b827a3b2c5f5946b022e2e0c5dc80b7175204f416a91f50c324fdc5f28b971126108c1a98b3515fa2af40d388dd10fa101c5b695af245a0cdc81b8c5b14e22b3c9bd89a90d5e1ac4152877704d63ba4462832c86671eac1998846865b3dec1964ceb918a03dc2f048dd8d661d047f3941702c218de68b94632755186609e8ecb17d602dca628117027a47d437c8bf905aa2af457e8b3527ee2ea45dc8be517062f4c5cb81a706a61a8c3d3889312de338c7f4946b08130d4c449896d146e25bc4d88ce310de23844c984230716102407b877d0ef60aac71a85dc88130d4c2118f650aea102208bc13d022e107622188b8822f0cfc08b844705aa4a9c09e8ecb17d62f4c30c813d1d96045c223841d263e2f9230cc13d1d962fac09e8ecb022e111c20e80b70842531431b8be517a61fb435187a716da0cdc5c183b315fa2af49609031134e292c208841326d1107616a813d016e1d3499e89f503ca13442348871083a3552234c6bf049a3c8a08bc13d1176209430c8871022e1cfca148f191829045e30c85af0b5a21d409e88bb0fca3b2c16a92a702da0fbca4a840307fa0d0c0fc81ff082e045c23484f7269d19765f586379b422db230cc13d1176209413f86191d5e1cfc35988dd1bde12ac9854619827a22ec412827f0fca3b2c05b82d5254e05b49ad86451c6e52a443b861908d311a45f54619883a4c4a234c74d26850b5605b82d50cba015216acceb172e04f469d8bb90b4e02dc5d48089011a0b54b2584491046437c97692970c32123466580e702122d541a6840708d236f216ac2d5104618da16acceb172e2e0c211813d1a762ee42d380b7175202240468d8305aa17cc30694549b07006c6c14da78d664b9230cc08d05aa0954042441d883a154c66d861909f9369660a94a29b07132c9914c11982208940374d3b816e176c32e810119d704f422288b89617206445a44099a0a1024603492997f62f743548beb0fce0f4473c892919aa2fec8898b0a99b7154c9ef48dd8eb23f9ca14465d904e18de09e88b48813061cae58fc711e2102423544f5881223c2157c8931db1083e19b95cc827b19dc33c820f22660abc33b8679041e005472e8013008602dc02a862f01362c9c12b8249007a19cc9ce84f5027a2cca317c73d0d660e7209ed2830026147c32386611cb6476c07191af078a04f227ac2af041e19e433b80b700aa0924980851f0ce64e742fe91d706763f648d742af9b9a083e05b820f055e01541e691f2895b00dc4f1447f8d761d2c87043cd816e015435d86790cee48aa157c0b70ce6083c8aa82af02010bc63e184fb028e1bd2157c20f055e2fc4165c82308fd0abe05b867317722fac1079155172e2fe441182af04b642d497184bb17a60b2c5b688dd15a50b2e165820e855f19cc8aa8b9717060abc4d182f105962db2178d155172e108c81b42cb8d761d3487042af9aba304c5dc86bb1706177421184bb164e53e4117903916d9083e05b82af1032083c02a93bf0e860c741898251993a08ae39384e51b39083e339820f016e04041578bf1088a18bc8f7420f8cee19e4157820f0e761acc3b393be841f0abc33980b709ea369c7c1801b1e16083c115825b08920d849ed422ba98a2fe440c8ee5172e))))))) (q (q (q (q (q (ReplayFast.packedGroup 6 0x4f413f8743193a3b2c4088679223222dc050831304550b56272872684ff02dc08b810100aa52cc4618bb71fb2372a0b8c01520d5040605b8117027a52dc0b88ecb020105c605b813d020202dc08b94b70cee19e49fb881926c20c746d394c51dca580c0b8869f17ca2ee45c18bd3172e224c4378aa5130e12ec56987270e8e2db20b8c117296e19dc33c93f71b224d8209ec0b70492045cb0894b6822f02dc09e811700aa3bdc09e8117016e0154765827f049205c439e86b312720b542d388770c7a19142958efa85ab02dc08b805504fe05c439e813d1d9624e4359824905aa0e4471e910d23a22094317852b089621d469990b91e560964a9683a10c8e4db4a4b8bab173239445ab4391816e045c02a827f027a3b2c0b8873d05aa0e44317852b10ea1acc6998563049251445cc8bed170a2dbc1a9842307660cdca4b840714e24dec567822f1849158e359824d04423bcc37882090ac60b9c3f0462f8d661cf44fa8c850c5d14ae05b811700aa09fc0b8873d12721acc09e863d0c8a4a4c80981612d4201ba1c8c0b7229201520b8c0b7022e015409e9125022e05c413f80b70492015409e88b9116a112c3f28811072110269e58c0f099a4c9a1c8c3911eb230c20b8c409022e02dc124805505aa04f41bf8017002a05c4438922a82e3004c71b9297002605c429a4409827a22e213fc0b7022e015409e88b511720dfc40d8409038209fc39e86b31f322144a0b805d1afd09fe204827f016e045c02a813d116a206c1bf88b91d9614ac2d685af010631fc364865f0dd61674993452b827a045c45c8409089602dc02a88b510360dfc12482d51311102613f80b7022e015409e837f1d96092416a8013013600546b6862f0e92336c3928871252d09fe05b811700aa04f445a881b06fe22e438d8c850e2e070444084df04fe52f460a941684ff02dc08b8249097604f445c8055116a206c642828908961c5c44085fb1fb209fc27281a708423b2c37c96a50a56102432386c99136227c96e94308a573bd45a144099dc622042fd8883075610242958d75176d178e6a791568a5735d464a440986a62d245a88b4d16a62a445688b0911261a8c3d396790942102213fcb9d17122dd47a28f4726d5061e4d885e2822f061c08b827f0a5614bc26793068a57061c08b82d5027a4fdc7828b83172e108c9fb80b71752169c241945484ff061c08b813d04fe4c7445a4521932e0e6213fc13d022e0b549fb82891171061e09e841d030d09ae7e59280830f2fc45c180b71752045c2d382d5027a09ac0c386c91d5e09fc4768ccb01ce23ac290852b0b0a50fc79d8103128d23ae2d388ed011619140b7932284ff045c2d38eaf027a0b540c3826b27ee09fc715816d14ae19146d28c1929791b2613585a71252332c84888eb27ee039c5c180b71752468c364894788422d541da834b1c02246c609838a925309ac49484cf1c5524a62d384d909ae4fdc490c16d1c6d23b62d385890b02505479d48ebab8e4c8a46ecdd916e91b262d384d90c6718342f84483820e258a22ed05128390a262d381c503821e6466541f58026302a08bc0b7022e1174080881b0d7607d429796250f462c4c268872883eb045c22e813d016e04045fc82d517e21aec14493e527ee0704210881b172e02dc5d48d6f0c662fac28481f510f22e0c1a986bb177251ac20395af11ba48b424141f583ea2f4a241c4071a860ddc1bc8cd50d762cd457e8abd1fd22b4c5b6877f0436084cb36864711de1b244629203049a361424148dd86a6262c4d28f0f206e08bc5b687898e9a1c8a3bfccd51a864f142dc4771818e3d520e8c7f303a118e60ff825c8c6b44145a34289a7ca206c35d844b051118cea18963f0c8907d63e19613028e07d228fd2ad23f9117608b82d5027a02dc1359265104214bc641946528d21914949816702de01bc28f8a5684d7467c9fb9189088e1174135451f8d824fd222ec16d2aae11740418795198511764768a10881b314c73b430599d623ba08bc11717e1056e1bf845d1171045e08b82d5027a02dc0ad8bdd020251dc9c6835d1c562fac2c2851f0e561cc45fd8b6d060a10344388fe68a3f02dc16a815b022e040409e938d28ee38ac2bf85850fca0d745d48bf90c36147c18286390c6a059c3198d17294a430228fcbeb08862f745f28bb9166a2af45e989290f4e4f4c19782fb16da211c4f389211306292c5578e6716aa307c1e0822f0c75143e5d388b918ba1176225851e870b061496a430590ee1dc432242e385c60b1a0adc117016e04040ad961117d5061e848845c82b751ac09e82d5022e02dc08088351c562ee45c18be517f2056c4c589a513de288c5248be517ba51b45b680b71752489409e82d5106a38ac2b48b3515fa2af443e834b030e27ac710898721020c143958bfb23ca2d5402583850842464c9fc926b048244bc6038feb11e21ea424d850f12cd0e1645d85850b1215fc2068501182a3f9c78c83850ee305bc99643058fce3414a0f912f180e21143d488f0830f21f49128569106a04f488981870e562fec631842123263764120823f01ee42ac19a82a7882211aa0c3d113069621f491287e71a761f9c9fc8389000e00249c482412156399c5258d0482b733542b48835016e04045ee8bb917522cd457e8abd17f20b5409e861b10fa056c395873117f6) (ReplayFast.packedGroup 6 0x5400980b704ae4e140108b23151627ec44a840714b236f4620897d273a335c4b586470d524aac09e422b901208ac9fb936f09f122262cf8c86901322242fd93f709f239945458017002a004c6548a050d4233c486b9283008632849ce88090d02180445a91af0fca27348eb8337043214aa444c5fb09f24fdc7328a8b19e2435c00b8015002632a45029283008632849ce8a550fde180445e91af139a539a27cc0150026005c52e84f90bfa4e7227cc4f9045631049fb44f99112005c2fd8013002a4fdc64385a710ea13e44048043007a4a0c04d88350d0a180c8d7855b19363d643aa8e891516435c50291d704720cdc350821918d922262fd8d5327ed202639585fb002a005c009888114ad114628e862087db01a415d932483fb375439c894908e5037e06f811300aa3a346e64113ab16202206fcdcd01be3a3444440dfa496037c5ef874b1101037e8f08bd50d421be4a3f8b85075a562c5fa842f16ae37340ed859f1a9e3d1c117845102262f9ca1c8cb32b8e364c812840501be29fc69a8b0f090a0fb44708a5908e20d8c271832510ee07f414a445186962fd4217930513a64092089c59f11322f5435086f928fe2e141a583ad085e11440898405150a4ce423689a7143226044c683791bb2031c07385d527de17d41f684e300de0bac14a445188a219d48f841138b3e2c3c267889922660b046e281129e8f2e146e68d4f0b3e2d5cac58bf5085e02744c689a714f23e146c68d93080a2f245f38899161e132c52c8dc52baa0b042288454961f17c42fa86750ce22c3c9418dad1c3122266e68607170a2fd421783c9111238426a7cbf52b1650f46a74dcd97762d5c300958b1b993cee21091569e3317bc0e3839c9e1f0ee419b8219085e35941a58e7114f24dec1188a19130225b420884131d2a0dec352916c9e0b3ca42b248f5911a23d44534f03a6221c926f7c04d0a0d0cae67f832b020e4e8267dcbfd09ae094c3a086b31e4618649768def06be3cac9758cfa9df723045c58b451b4a47648f54ed9970e2ef45d68b5923a62e6a762c3c31f111fee28b87fb0ef53a9e59080b716793a2e0ec817f08e539fe8228a7c9cbb2df45c388bd1ca31fbc553466d80d219b271bca6d169913d620584f49b9b2d5c6e68b849c571afc9ad9435010e4cf26e6cbf523b24b1c6b24dcb999a3632404ca8116ae2e145d58bf51792076c3018ec51b19045e6e593fd1b4e373408b8809176221e45ce4dcd97162e245b98b9b171a23043248eb2822f4ff480a811710130cec6e68b74822f2ef45bb905906a6402c6b2908514f229dc404898d022d37360ed833b170e2de446090070c923b126e5d3fd1b4e2d0c5ac8b45168e2d345a48b4b1fa60d4c4608e1d10f24a4453c86a31d4e20245a84d639ac622aa6d8c40107f607049334da7a14a4d5ca774da59f9e52bc1c74d8596062eba6bdc42f16f135d673f8b489adf076c5a34081810204ba6b6d30517ea57ec45341b7833606dc0ee4d599aca10bc6d88a789a9f2fd45ab8b991d0a268c6668f9e984b4d6461283fc9a772e545c78a61172133ae5a18e8516e5336e445888d17850ade1b182b6999721ec1bc4cc3a0764412644c7b1259531be1298cac98c71f349f64c2586ca4a3a605c9811c422eb46de834d173601849e08bca83af19340eb4b3788ee131257fd0e717512a965d08649177d2a065e486491755293e5df8a2f8c92473a508cd4313a63a3c1ba835113c7231420988ee938b1ac44e949898e96220a4b1c6bb128f1d2c85c49418c9216e229ad3530a6924e60e386809253048c4e285e10bba278c00384c691db0abc5f448eb8dd62fc2449c4cd09561402375c06f1a2e2a02364c87310ea125a264cbab25a22f22253c4a7002e1324364468789961324340c681016e1a1a2b2c5650cd11ba65f58bdd183e2f92106c0b7041919de33b85bc8d93165c28046798bc22eda33bc6491791046600d81188ce71acc39f86ee8c5f0d04187831307f50c562b186ef062a13bc42b4563a15e1bba295c3b3047231bc73b43cd848a252c4a788c900f612f42ee40bd8be217d433d867d017a00fc941882315fd0e46b17939e84ff02dcabf827e859708bc3934289816e0e4213fc0b7051209fc5f28bf317e228bc53c8a7714fe265c4708981016e2fcc445934517062bf455e861b27ce0cfc7cc8ba9172e10147728b2f07ba21f4a358b3706f20ddc6b880a702b2079c6b9902285132fac5f8827f05120b2a1c8c67109a651ba165c0b7289e4f9c37c8ba917e62e5c7d28a7914ee29fc4c0898d132e23845c18353016e4d143638f99080a0f748fc887d28d60ddc4a0919285130cfc13fcbeb27f602dc5f294c517a61a8c5f98b831c36222c9be42518d461e9ca008e1a8457005c91c41f59046592a0b8c34d1b79027e04f8b44827b005c0098015149d045e4e98d7b0711040624c872b0ded02de05b8101022e01548f9881b079a22d208bc13d0202045c6e686e8827b2fc408081170dd20b2ca5b4101822e02dc08085a70ce622d445c8321051207d498e9597049252da080c117016e040409e8055229205c489986791d96516a0b8d361104e0c74189945b0e86094209ecbf10203045c05b8101027a08ac02a914923c6095c009801702e108ae0808117027a52dcacb829127ed04f633c8f04820302dc08080552292)) (q (ReplayFast.packedGroup 6 0x3e0e1b18ed718c13dee33383ef00ae1af426688750e4a4014143866926b216744498f291139267e2238445002e209423493b706fe161c2be81e5133e0a1c6cf850088ff1d2c40d8ef708fe1aec8f981c913e9171e12483d1298650ec7b3888d1aca29e453b8a7d1ac2274475f86231aea43142e385dc9ecf473c5a548fd91fa3d547adc447088a005a7aac8fd1ea93d1ea598f469eab22e49b0867d002d3d3e4118a5a9e8f191c7ac8ced1e3a2d1c9fe8b751d662e7278ccf1d1739036e06d808287630d2c1d84c4ba53a312c0414d6d9ada2f7a75ecb5f17422e8c350872f0dad3ade02a8bf09d4b0b0caf24e638d56274a71dc5a50b46020c438821f896a3bca019c21f006653fa6e3c5f51e3217c26e2cb590fd22d426e0c01704ba55b26a9c6b30e7e0e761fa839c9a9f2d6401e8b48949b29344254d418db22ab266bc81d103e005a042d3b10e5202140504cd197e600f45dc45af8e463c8c41745ad8b5e16b40414cb38c922de2653c4d30bf1021e7e988a6810b07246e340838106021c0428016993705843214c3f84a61d1c2904975977a1f0461f897499332054409801694ab13447d945218d7646421f3c64f11dd045e46088a527fa0f9c7718fd31dca3e7c53c8a7f1ac225b44708e590d4233ac29083ad14aa045a643cbbf0e662d8a636cbd50e662dba632c88726f23f22624c67b0cfa134c632801689ef13dc64c4b2383ee0972587d2c524e90626109887b000a00441bb81891fc12a6e46484770b7d1f6e224844b0fb6005a545c04b20be042471d81bd236d297605b8a5d0f3a1e6c97d806d25e5297605b87c50f8e4bcc97d87a294b719f433d801694b300dc01c8e7d15b1295e453830b115529563a58ff6940b1d6468049ff96d20f0c5bf49fb96a63d645b549f996122c347ac8b3493e3112c00b49dd9dc625ac4be82659dc6101c1bb82652d52510a4d0cb6315a62efa132c265174124266e08ba687cf2ec41f38b8e91b33c0445b858b117105de0bb81df034922b6046845491132d445bf87118c023aca2e3d0cd0c924ad4a7b86230c3e15b40ab847d244e24aa290cb4f17c22ecc5d1944716f913e6308937088f7196c03044538c0e134c3a48ebd1f92156a12bcf5b174108aea3c85b8839f21b41a78351119a3ef447f88050e1506e63f393c8827b22448b841278f861ad488b40e38e821acc39240cf9a2e1f643e184171e9d00ce170829480432afc450401f8c920c9a00bc01327ed005675283768027005c00a80130042007c4618032811f22540a981cf084e03bc290890880870d349b3404193e21c4201ed0430bc100ce0108015002e004c021803d00822a2c3a480328083008400a80170026010c01e8041006700cc2ad4041808200ce01980b71646005400b80130c222974324861704ad010600b801500261d5450286a10ec2435c39586f9006602dc07186810042007c52c88b51b4622e4442882d08420eac020808f1b3e171c33281b9185e30a4a658405066e11ac4fd89a5069a026e10c8e92811f005400980170042007c44d889f0f4a10148184041808600f404784ff0f923ada019c0150026005c010801f14aa010454587ef01c61a0452a8013002a005c010804101362a2c9ce801f0456010c01e8033114e1cac3968a790ab648847108d610c2e114c8d78e3f23ad01063a480408067038c52a86810df2026c4538a791cce00ca04dc017002a004c446888b111e29644fc813d13f601542d0865b279e4e02019c0e3273a4e2437c80150026005c010801f045627744d080332506026c45390b714f229dc53d8a191c42358477485e1024e1c2c62c8a5b08a6281483b887b1d1e589c80889d313f60d24056907f074a231486b83ab078a23bc10c8a11019e46ba229c021002a005c0098043007a1d5471e855b235e184452e805527822c8a093c0e3273a008400a80170026010c01e89a100661a8435692210eaa156c30b8611235e11ec52e40e38c16005400b801308a62974010801f00864a0c64385f710ea049c461888501c6296c85488d91d1210844fd8ef5235d038e00a80170026008400f88c3190e169c591845314ba192407191e104af473c8d740e387560e0400a801700264a0c010801f1186321c2d38b2308a629743248875045600f486b833714b20f24071813f039a2a6c12b40e381c606845594257839a07747ca8dd108e2066c8e189fa824f005c0098015190e169c5918a55111a008400f8127250621d42298a5d0456026c45f825714b6548c1d28e8908420eac1e191af10fa22b486b80d114f229fc19b8e2111c211ac2de84051892296212bc0150026005c010801f14aa22fc09380432506114c01e809b19362a2c6538a05220e4b243b089fe804331049b7802123ae4e7400a801700261a0427c90d7076629746a08617235e03c4a238a5504ae2a2c536823913ee264c944838e89f331049ce84f91eb246ba27cc015002e004c9b78a5d0042475ca238a55016e13e459148099cc636323dfc87d069621bcb3c898709321bdc1058c73113913e63248f2c80434dbc01044538c0e2222010c02118824e72010c015002e004c52e802114aa5a248d792830136010c27c874319a221cc3df83a91182114c72d864723dd13e652a8015002e004c52e8d4d00aa2c8c00a80170026192452e402190fa5a248d783bb002e) (ReplayFast.packedGroup 6 0x1c0c9fe80e710ee2dd476b85b1085e415405c847109c649725fbc59b14f226346b08ee3107e2d7c1dc8ba920d62e943f488bf005618d45c48249173e2eac3598a7f11c2229441a8d0b28de1c942bf8e25045e12ac2598bf72ac64d645ba88771c7a16c45a380c32386455a41fcb9d175200ac4338f59168e4ff482e85dd16ea16ee25d8bfc8b3722fc5d4906b1c362e92015cba900562e9c78c8b5f174641ac5d28867107e2dd42dd946d076628ac73389931496166c1c48bad08422e8ca5990ab1f5520fe5d4802b107e52cc5d18f1916be2e9c398906b174a415c84f8b47009a42ac5258a531cce238447191570976108445c8ee30cf6182c3aa855aa1572e9c5d281b920da095a82bc02b20d6415c5c48fab08422e745d18f1916be00ac5d3873120d624245d28aa11632219c43288631dc61c0c2038da1206e39e44d389a51ac2399c4cb85e122a20f7c0d780ab202d3eae7d588b8a0af110c20e8fab916e58dc6e7c58b0d0120fe0158ba720d62e945d688bf107e29e470d483f80562e9c5d688bf1e322d7c19b8ba30e6241ac02a8b9f174a2a845708e67263620fc2fd8e1b1e9629f453f87ab1d7e23846e789cd168d373e45f81db1466075c5359156907f22043aa8ee28b372d7c5ba85bb20ad00ae015883f1dc5143e52d88b8805717ec41a8f1900aa2e8c8358ba50c2e182c3ad804d1b9e3b8ca4b87cd21562eb444d82910a1e227497c81a30d6e19a47d5859b005542ae5a381db292e3b8c3e68863114a230451996870b1e2e248fd8d149b9f2d1c6e78b5e9e333b8c24894971e323d6462087cd16ea2d1c5ce93fd06762e24007889a9e333d6478c8f1d27f93c66a19949729662dd45a38f1921533acc19d864726aa2e225fbc86717ed41ae8358baa9b9f16ec5ba83b716ea2d1c4338b9d1b9e39867308a6ca0d741ac77190a58d6a1f0c65b889b034601bc17791348c6b10a46da8a7f11c2448431a943316bd42463e4889b18d21584093506ba0d61ad4771506b975601ac036906b1dc541fe634879aa0d71d54375499b9366266a7c8c8651fa10d961b2808289cf161c0e38016830f061c4b7433d84a61d1c7989383038a43f49d086bf04a61d1c3939341002e0cf47c8941109ce4c0c42d4c578c22315a832c6b50dde1bc4b4b8a8315272a4c2c2879c9fcb3cf40ca95568e33007400c8fe50e321bc2406c80d101e005a822c879160e0dec008837506a2104c8f450398e5e23cc83291e894230ee410c872f0d4221e469a8d431ace514c583837b0a9a127c4358a10887308bc11c8b87078a04241d288750872132c5ff5031803238248e88589105d40967d8924ea0471d3493050158e5a1fc4ae48844915b022c45648db875e236a24ec8c9093a23c2809c75f09ed236e1a58d6711b6310a807c35323963f3a803c871200b1e742c287a09fff21c42d485a71fc31e743d185590a653ed69be8d649f6316ac2d48082991f323c7a44f89887e49ba7a4c3370e6609da7a3c08b262d33a63248bca93b7276c6788bac93b71d8467483c3078e22045c38b590c1647945de49758c2e012c3b094211e92006c8db808b09b6156a3dfc6a1093e12840148e67111a3ccc3f78a6112da56fc45381ed14ee29ec4e88a351dd2188c30f9179015e15c44668961139614743d38f4b190236e4645475d8e5a589a22ad1cf1691075620083fb03821152097c55725e5003e00782490c8e199c2e38f1d0eba49cc41a826703aa4ff43df8b7916863d1cb2080d12c7a076c4f089eb19aa26bc4928a091f6204bc34a804912ea2dfa3dfc6470492199c9fe83d1075a1efc5d78b4927820d2c06881db239e27844f59059135e24944c38e01025e420407480ed1f6201245da88e51122249c0ab862292eb23a444889db0c3e14fc28b85948f7f092433383ad27fa191c1e8887d06963cb40f48b4b16122b447c489751f622d4444887bf169a1a8c4b78ce313622cec9128fb48f7f4be43e6869f0f7d3ed6448887d0d4625bcb3c896b19c626cc250897d0b7a444c311966d02ae0ddc946892c9f631ef4405889d10ae166c9ac4f89869621f4460888d1b1a20248e28d5914f229dc7f7849f01ee358419441d5ad1e171a007c2490c8e171c78e927304ce0f445cf8b752d1e2e741d6834b16322b849fe8b471e8a38fc0ed89ef13ee35844e889251326282c007812d03aa497c8ce869501920124472892711f6055c2b586209e8f2d0c6a68b86949f293c5a645c79e3a171c7a386471eb233b45a18b8116ee230c72d4c3b936217822e3cf590b8d267e43e8fb08b8f3c742e383811e8e0924333864727fa267c7bd8b4916a62d2c5488b0915a2230c8e28f8912ea1d8461d4f8991860d2c6c6888d23563fba61dc2490cce21f41a58ad116122a445a58b531692191c4cf93fd11060eac61d8421088e111400b85691f122d4493b8b4d0e5a3e947d8ccd51f2a16f43d28ed30efd3e964c589ef29a24fe27cacd3519aa59aa7c4c8910d52469261dc2490cce220c1d58ad116122a445a98b490c8e267c9fe88b9116e162c3f28681034e58dc93b8ee3169a1cb43508e79098613047c484051876482a7c4c34b2a0203343bf8a2318a22ada7bdcd37176e230c8e7499f969e3cb45d945c787023d1c12486470df21d2c4c48881078e17ec78e85c708fe267c45b88b926c2209434081c31ef6))) (q (q (ReplayFast.packedGroup 6 0x2dcc04f8b88822f3b941b3802b0725042e07287d5185e042c42a8117188222dc45a82d506261a041a0800f24e6236208bc0e50faa30bc60a828b188204d400792732d1e045a09ac28b01ca1ef43ea8c15188230bc085805d0f4a04d40c38647040e220418794070c5e2f2c5f48891062118bea038cdb062300ac1888ba11c524222188c02b12d2311c18894431d790c464b78ce312d2311c72283111ace5a2a188c61716810c3e5de8b9d16c22ec45d98b77208e2ed2103c3490c5e3b920c3c207026b0a2c07287bd0faa30546208c2f021621541ea81a1032e191c6f58c9d04de0d041898311061e3df439389e90d3e21c443986bd1c5612ec1b380c5026a039c0c394ab0bba27dc492834d2cb9061e015818700562e745a490851c51042e07287d5185e305414588831102042cb47800f078621843058117822e3b62430c0e50f7a1f5460a8c2f0516042c007836711060f0c772968f110217ec1d5802b0c8e1e946208d9510be0b543f28811280e0e4e4e9896912da25bc48e898b13de282451c89fd19c6520cb2083671cb25494463877d006e36146dc8099012a1a5216ac8b7039222d2085c8830516039408582d518823654b44839310bf005c3408b0a87271f5461787bd280e0eac1ea8197182a017432387a50792344c2258367116e1f941c987c109ca1c6c5c447c189ca2e3a38dc36709ca2d745c68b451ace33749e044e5869a27721c9d40715622ca45788bc117b22e44672902912f90b5608582071102220c30b83c8840f03943de828b280e22042fd888307561f546178c150c8e1e9480c860b05aa336c16a8207005613941c98b411a9a2d7a272cba31a9a2d3a1c9cd670e5e285450e8a1f192635744d7896b12463afc4ad9543069e0d44a418ae7049e17742f0901700c606bc3118b4a85ab2dc45eb8be12bb61f02164d1cf169d081e5d088c1149d042e440860b07260d2407287bd0faa305402e83d5032e220c2cd820706ce4064145822d110206840ce8c2f0c8e1f4c204867f12160b5447684cd09ca217c6ce8c990e3e1c6c164810b03950b562fd8421072e0b543f28853116229e453e8d611d7e2b9c43085dc95cf41646ba490b869a2e6a1c9c0e50f7a1f5402e83d5032e220c2cd8207110206840ce8c2f182a0a2c3e9860b0726102614888111d96365400b81c9116d0e4e1b3822d0cfe59dc1c988ed099a139426f885f1b3a326438d871f0592072c204810b841200fe085803e91db47dc4768fb30e4e385c4388e2b07360312476c85319324c9c0e5918f07361c921c9c5fb005610841cb82d50fca214c1c9886189764c9c8c7872487270e4c5cd88ed17790e4e1c992be85ab0b5442f420786ba0ff4220840124c60e5c64c82070e4513be3519652872721a4658908486cf4dcc5c98895178508065bf8d8d178505ae5bd8b5b043221ec1bb40e582d6226c44e81a31106220427783ab00de4d64175886110b21f9430586170c2213942d880b701ca242c40a872515ce080443b8d3318fe38241e44201872608041b34ae7845e02dca278019221a09746d389db116229e453f898d11c23694675416b913622740d18871110213bc037935905d6218442c8f770c224a6427285b1016e03944858c99102a4d6c87c816a89df068c03686630aba3454007841885171d3c3e684ef1106226c44e81a305d601bc2b0855d1e0e0a2c68a44ef8f9a1d3c43088811136227457381a300de13bc1778f069dc7182c3a484d3181a162c6e349e38866438a3e7c7510f9d00460088b0713c60dd21e9c33703b6219443187e703720fdc5248a53146a23843be83d322ad3b367818720947726cc51d4e0f9c1e0f722b2c89f0aca22720acc86710c60f7c1ee90c502b224ac49688cd0546235273fce7f1da13ace8d091991caf395c00b402b90fa00aa510ca21209538961e38ef09aff42448524c6f8c161d5474184d321d215fc2ad4bf7a45e188a41fc8c31d651d0e8c188b50e07072434045b191363ff444e45638d72089a18ac6b31d990af602284fe82b749a41d440b9866e14aa015d497005602e45d38ba91bd632743a18ee30d661f342b183150de20ba41458340817320d4a598ba900563a3405c8bad175200ac77186b3057a02dc835815b0b6218d42cd841d07ea4f4434046359dae3aba2d8d4971dc62ea45ce82bd110217eca198491168e42a45ba415b973a2ea415e88810bf63b8c5c4815b16be50cc2488b4706762dd20adc407173a02e45d68ba9292e0af444085fb00563b8c35980b7173e20d48358ba515422b8413383371b4216c480c91e3168e056c04783f5002e112c0e38d091e56076c4d289ab20aa274475f84b31c9a1a6c6bf912f0f4a0a9410a89348b632ea4015859b91063f641e442bd80561d245d440b980562ea48358ba50fd222fc2cd8a7b1dd202e439e874b1742095c7978b5e81733b8c5d4802b017222fc8358ba50fd2219c43186b3057a32b4637822f25662dd215ecba9005602e42cd8a7f11c229e44c688bf20d62e943f4886710c62d7c15e8b75085e0ecc99592071c710af68968b5f0d6622fc4528835168e547c8ab8405084210a45c48e0d06ba0fec7d882bd206102e60158ee30d662e742cd8a7f11c229e46b0898d117e2ea48358ba50fd2229441a86351712092441f8b5f066e0ee45fb84bb099a17742f395630bf6) (ReplayFast.packedGroup 6 0x2dc04f94c309f20184b3d882f0ab22e4c58a8b89168a2a7430185e48ab309c405b809f298613e4030882f019e10a42ac485196a23bd45d24559acf600ac2ac8a7714fe274c47086a3220a2d42417d4c328462fba320c0b7013e13e40309474852b1acc7f34289852a09c604f84f900aa02dc030802b019e3bc47ac94c307560f146d38ee5051251d4a5f81ab0d8e2d7454e8add171652d4a9a95330ab21fa453d8a7f066e3fbc77488e104e10a2604f84f900aa1d242d38c0d1ea20a2231bcb89168a2dcca238b8a8ab3496ca6f44e38786495a14ac4e3003613e402a889b149e1cf435988511a2e220c8868535052a0f22271c4f900aa1da405b8061149e1cf431b809f09f20154527873d0ed2156405b806100560a54271864107ea3c8c31e822f04b2530c2d38da7296a06ac6618efb16e5190604f84f900aa15645278769052a0134035859d1d06027c27c80550ab2293c2718769052a1cf405b889f110606541e486410d0640c2271c73d0ed2138a14ac09f09f2015439e80b7052a138e6998643032a3e6214ac73d044211a41268c7f1de64bbc271882f1efa0a52527c09f09f202dc0308b328ed31af435f80828ab3226c04f84f900aa02dc2ac87490ed248f471585349167135c70b47698b0a20bcb2d8089286a3e822cdc19f2ca913e623d84f92a6e41c2067c0cf016e50e4a27847b816e11ec124800d113e18549ac87692131033e1b38cdb149e027c6f58b2911fa22cc0678bc3175e166c3a58f871c4a22045bc8b4b1a6e39865398b9e819f0d9c66d8a4f1bd623f44488bb51cc22d44067826713121d2c4ff88811a6e3b62067c367149e224466d8e6116a20eec6f5886b16d2033c5e78219003e399476cc611174939865278fd91bd522ce1b38cdb149e37ac47e886b0842110c459889116fe0eb47ec8bb516a23984b2948b386ce336c5278deb1d3a111422380170b0e22cc22188fd013e2ca45e18baf16f2166c1d689890e960f1c44087271b0a17ec1178f929d3b22e41bf930d088e005a71fc69b1cd638fa2cdcb63019e2efc5798a1f11c2230c7ec8b4b27a61f9479d88b6819f23f439e8e6f0d6618d42cd905506ba478c22180cf0f25293e5278be69bd7336c1b3809f017637ac5ec8b7f1d3a3b64781ce4520c60f2472f4ed99bd6336c5ec809f06ce02ec5bf8b29179e39645b48deb19b62f6404f836701762dfc74e8ba517863b6478e8bb49d3b0d9c66d809f165239bc5e78e5919e22da272cc33704721cc41d6886b1d3937ae6f583671122336c04f80bb16f22ca45e087e719e22d8c6388e589bd70d9c66d8891013e02ec5bc8bc116522e7c6f5800f113e101478e8f59175e3eac5a5842122b53b66448809f1652230c75ec6491eb2222274ec21918e209dc3f28951116e304c2108c429cdf4d5461787d923f539666548bbe9c8b003c9aa40bb86ba110c20e88b70b1658dc416933106362c6c2018417017605ca6f5c89116c61f9c5e48c7128da2efc511935519aa191c7398dbda0c62d2a66dccdb17d222445e54da5813e2f145b58be3075a0d2c09e82392ade1aa44c58a2317de3a746214d95880a29c26a6c31d04c5345600b81070bed33ae45f8ceb1fee08e45ae4ceb8fde50ba674c34b085e22fc9bd4cd9858607524a3c87510e2251a661c3bb1cdd32c68829037168132764618c9d069a2e5264ec8c3178a2d4c5ca8407278233646de4c419e0a2cca594cbc511222f8a585c67b18b92a6e5ab8e731755293e4488bc893bb2d5c5c28bab2cde2e6215fcfb1057e3ffa4cfc8211046005a491d40f09b2382a485cb331e0a0d02476d4b327fd217e42f8ba490c333a45d6485f96a24f045e14855969e4f045e0480982be3dac1fe81c50bed1f061268cac8e371acc2698d0b18fe3ec4771462f971a2e249e08b4489df4f74ac444e58a2e4d42204c6bb23e6206c77b81c90d0223646fd85871c150fe643d834d12dd0e4e4ad886e8683227478d85b08623108c807409f8eb6027a187d1130f690a2e25082191d5642041bd899f019a254c81c418797622e2c5b08043176504d65d08b8916be010c5d1410b9b4e2e2c5a4905916ee330c6b240e58c92202204fc28b01ca1ef408591ef113e101404f888311020eac2fd8cb50056182c30b8187114a513cb3b8135114a00ac1878b8b20b23fda187c8a52cee00ac1878b89255a2c5456e8a9d168a23048da80d101d603bc1ba897d130a33346ae896b1a4a338c52b85dd069e2a6c603430f805606acb39834d1a365aa2103c6491cb5061e04f810b110603944408617079232d41d591ef0faa1ef43d2828b030e02dc148836706821024a0387c1280e081c5c4871b1721081e1a68265130a338c1038b4116c64f045af4207869a3b2410c8bc1169e007c5d14187a89e2f5c5f48b9b0d46139209ac6a32cea2e4a08bc429171903160628082813f0394085889f23de49cc08b8da70f7a513c44183ab2d1e220477284050516182c30889db005604d4103897d013e061c460900a840f3b94609896b09de519a0c3c3f90d462d446de8ba4826b00ac7728b731182427208bc8810bf6220c1d5968f021647bc93980e5113e10143de87a526de310401580b706ce2364772828b10be0b543f28811280e21bc4c38993013e4dac08b8dbd2b45045e7728367005621bc4c981170c922de46c28dd8813f)) (q (ReplayFast.packedGroup 6 0xcdc54e8add0c36021c53c8a7b14fa29fc7338ee91d7e2384aa19661109a075c8ab87b314d53bce2528f5d0b293b8e06380c49db310cc4554eb7816e513a545c3c10c1a2a2a744c351019a0dea741c09f173130865cc8b97117e027c5ca4245929e091236ac87b04d21b5c36a8213093906163d987b1107237540c28c209cff1ccc19b8dd5030a0e1447d8c891c91391e35e86bf01651e063c087830fda1fac8a2415d807e05740624e3f82e621da040c0810b792a8e43d8aa29c5756fc8564e299182454a61bc879186d0af601282bc995721ec65541fd918607f23bfc8790efd348e43c8d22870b230c1c2410b914a042a421c8c310851f1ea2f87c6905721ec415476990f61da205dc0b7017502f605b80bc88bb11745c84c1d90f6307270ac87d1c513846452959c9ac717f46b14dfb8c0238fa674c3ad19d132c64618cb09bd71a8480a4dc1918239fa6d2c09f1f553426a598d0883e71a840f94d8b82c653926c3c02b297d360e45f928a8ff71aa43fd4d3391823b42693c5a91b0509be1378bf899cf0d7c6c543ef82d20fba66dc87919cd325e2d6949e83a31cb40e84c659f62479a62bc35d1f11303e40d8e468b4b168c86144e989d216b21b0cc0f02c505ce2d1836082c70d7c0b9408382c6020a0aec15d010505a60b48082821f043c04140d781ae020a06cc0d9010505be0b780828183030404140c38186020a1b0c5a5010502d605a808282e70d8404140bf817e020a051c0a30105006e00d8172803300640b9411580320452601c0250b6600ac01485be96a70efc9004a9f899e18342fb4a5d96a62d0481b8b44857f17dc2fa867d0cf60afa3e3d30517ea57ec0ef88a88dcf1924a7b41f5811a022434081f48ccf012c601428f8f761f0c60b80e10cce0a3ca2d8bab15022eeca198e14851f199c0708757182e1f0c3dd828f28b62a045d591cf16ad199e07087571c76315a264c8a71da252320c8c19b03223a92070c0e10f861eeca2f84c90f86305c07087bb0f4a2fb45ef8bc916de57ec39893190b57291c6668aa68a0b0a2c5a944c98f8603845fa449396c64c3c5e0441b90aa2e8a1cace1103bf349c5fa40e18eaa0384440417797661cc45b040e19952182c30b87550bf603843e18c17150200ac3dd86b528b62fb40bb863520aa12645d585b919aa28241a384c882ef2a0464b8cdb2c8103863e18c171952199c7d786b501c238f43aa860b08364154255808306c221dc85880c3017e466412f83a9276a110c0ef8a9e81c30e043e189b9009a305c65480e1083605dc1ca441b9dae50aa1cac7550f8e1eec35a9055228e02344108dfb058a22ec3d18a5d0aa614120bbc75501c232a460b87bb0d6a110c31a9055228e31949ca40e19952305c7d787c50f861eec1ca8fb11c7a03842218fe481c316ac07088750cce1e9420d817701164a04249937f0fca0d1c661945b17da2f7c5b78b99066e1cc420383f6872b1ad443b910106c2020c1ca875520a90e563738485110e0e542fa483f8c0220fa66dcb6f17322f7c5ab8f1308464a6a64bc9e118263c4c5ef4c178f862fc460b85a10f8e196488e4c7fa21a44040414c17982e02dc3e187bb28be27ecad64c178056305c3e187bb13f631fc05b945f1fb202dc8b04c7f8f863d645f84c7ba1c21ed261ec81d0ab5305e60b87c31d6d305e3e386590b421f0c88e8bf082cb05940414a9f883606924fdca9f04923ebc0b387c713f52a7e3e18bf093f7168432c86430a6225fe482836586c60d923dac017103a27d223dc873074a080c92344578cca345a187cd7f019d026e1a586a1075e1cbc04d42bd8c46187c0be8479182d0a2e5f6828b176e47fc5b586171fb22f6c08d89cd1102418c5c0872b17a242f443d847b1b4a0d2c11c830f08ae12645f682190d4221ec1dc876516522e9c25087b502f242040698c29157e260c64b93591136347425d855d057a09e23dacb31157223cc3da88e91922011c61e430f90f60ee4755897f153d0a2e5f686171fb22f6c08d8b3115f22ae463f8c7b00562e9c02a8bc51eb227ec4e6929f17020d2c11c888120c61cac5e88da50eca115c32484a10516260c4c28c471a3a338c6b38a9f061d31fe63d85fd174d31ee815906317a221ec30b8fd917b6046c5c08f5913f6003485e872f1b4a2ca65278415157630bc44d4a4f913e19946144947911a3ed2415c34b043225ac92947698696086485047678d76206c8f98ef708120b542228dc10d02160c64146838c2a22122f7c74919fe0a54081c103272502161e28109010a21d46c38fb0810b0f14307905f17fe13642f781c9010a21cc74445ef905617ba042c60f17fe136482f81c91d1231ec1af8361010917be9d885ef1e5519060e487668bcb1d242acc4d31ea238247d882948a6b26d44dd895d00b63934645428984e20a2227cc615078e495a030c0551c4a018214acee304d9018605b82712b160182144c0b717e9018613880b700c256b2138c55904e20a2432f8661182a027c27c8055016e018439e86b30fb21bbc11182951a66013443b853518de179229acd33016e14d4242964928dd14d669985350106030432245e58d060fd400b958928de1c8c24293cb04b9156627c8055016e0184320874b0bca15641a48ee521720f0c4a387691e624e0c2e58f47127258c22f2c0b713b51566320826704e2) (q (ReplayFast.packedGroup 6 0x101c9bd4d699ad21f9c7b5d27f16cd3d765f787491e8f4b845f04c4f97be313c5f64c4b86ba4a8c6254efdabf62f7a625c5a11c1a4404625816f18ae190c8e48017284e3bf223dc35d02124134923847b0586563454f93a31e77160c3d14f39893e1b6a78cc8750ba13c4e3a68daa9e0f2e64b198be69df73b6492188a69d43139430f4e699ca239a4799451f896a1d5430885070a0615ec28f4e838e9a352270bc74904da21c42f74d53895e1bd203fc06d0fae01fa67fccff0c1a041c6a985f09c0b22d445b844514b537b662a8c429bbb2f149e0850499b333647d84dd385ce0ffa63ac7f318e935a65b5804317b534ee04f8bd49977027c5ef4c7f969603445cf4c73813e2e1261ec23906213006a3f949097371aec1ae8e0d04e605cc59582c31bda563400b93f31e552e3e2d58e2e9717039c65d470f94b64b7c241801686131c3c1848708828703640a14b899c16043c1cf86bd0e512d763a382530e4d2d1612d8f7121e52b7633a8671002d2a767368f8a938b0344040439d86aa2712081ca9d0bea17c4083810307392a764388c011f6125ce26b81628b331d142cc88568d131a240df80188d1354c40df801a8c6f1a4c34b85491bb918be87e83a08b3b1d0410644e9810e2e5a178c6cd241d021e5cc808718fe2dcc80d8b450d1225cc5c4863705e22e3413886bb0b3a396c5c542f1810e1d2444189731712021c63f8b7320362d14301861b09d22e3c1788e83172a18dc54e8b1515ba0eac1e192ad0c5e2d7406889eb0e66261c8228954972745f420442f185e22e6c04384e9171e1a8c5c98fdf0d3e44a420444e998fe2dcc71e8b4512e62e2431b8689239d0e4660b8c7307221bc2178c08705e22e3c39e8c7f16e63a0c5ca8973171218dc37c8b1515ba38f45a288bd0c0639cc69d8b8b18de182c9bc888685e31a8c5c98c7f16e6021c178831916b90bc67418b95117a1a8c5c986a50d4e1a7c4348c7f16e625cc5c4802b0c6e021c37c8a9d162a2b741338c3d1716381469d85bd05e2282c5038d61199a349482790d11156295c94342f192e62e2431b80871d0631fc5b9869f0d462e4c1338c3d1c0a00ac56e8b150df22e5445e8b8b1a7616f46b484a109321a9434986970b1e060c99384bb099a17745cc816313de358443b8a7911ea2e3427482f09a7721a469d4d6990d216e469dc9e119aa33346ae8a090a16413c45581b314ae1a5c0ed8928987b1d24042860b09a644a40268c3c98ff021c3a48c7e99d7160c3814c7fa1aa2d147418b950c6e31fc41f8b8a98ff3a340434c738d7631fa610c73d0c2212d4281850709a2147a5c8c20b1ad12b360e2811493db3c7c1d446378c6e2e244b9cc2d010d1c6e0fb82268c6f191c32486530caa2e645c682f1810e027c05b94c317362e542d9802b153a2c5456e82f1171e18dc08d8f591de24ab45ae83ab078a0cdc3998b7319d23c3c202841110d2228447887a511ce1b5c0238ea1143d18de05b8b9b010e09c435d859d171638143a4809f172a16cc5a2863706322d748da80e70e3616b47048f2b097610842ee89ed22ad1c6e35d8c7f099a4a742988e1721ee373a2cec7490b4e0a5218cc36112c50bc604382710d76027c05b94c317362e542d990e505e22b3420282ef06321c6c7ac863702c6258a18cc20b010e1d2435d80b7173616cc0158b5d044e0cdc1dc81fb19d23ce45b98b8b1c7a2d1418c8dd3134d021e0438cea8ac7310c4368e768a3f12d42af859d1a021bdc0368562881b1fbc39888bf0819021e6548ceb19e2021a08fd2851dbd021e7418b950d122e445c78b5d0e5e33ac3088087168a221481583ab1df62dcc956851f10f62e644a98a4f1a8631ca043cb5d077e046c6758b95066e1a245c88b8f0e5e021c77d89731d664ab45c58b990c02293c2028319134e232c4c08d6104fa0dd408f85e092e71844442811b07911a2674188c31729021e7418b99010e2e347938cea8993476470e8601258d021e5cd8b91010e223430d8b950fde2e3c3968ceb153a2c5456e8c21099229e453b8a7b1cce27447748d3b20ee12ec7838f5916ba25ccb3083372a863a5c3d987a7109a2e2c2c886892712187c311851d139e016c0a581229e0f2e6c61085fb172a1fbc5c7872d168a18045c58cf10b3e3b7c65089732cc2013408887a70d0a2e4c2be8a5f9f1a362a043cb9b172233ac5c78a5f168a33c40434a5f971e2e545c88b9b111a1fbc45e88a714f2399c53d8ee914fa3afc783864d1a7612ec39690771ac233ac54e8b1515ba3d645ae89732cc20cdcaa191511d2e1ecc4268b8b225e23cc2f0938914bd3c1e5c88b9b0fde1cb445e9077153a2c5456e86970d26076c0ec81d30b222d147e38f59108e2d743d99543225d3c16324872d117a394453c8e210f7e16e2675cceb17313bee5c987e72d2133ae5c48055171a192404f8b95118633ac8e78b449d6f1854443440d87720d2c2178239188638e44c78869081933ae5ca88c3172200ac02a8efb17363f4c2648a791d6e3d645c78b5d1c7a0ee45b98ee519d53bee4e6834116e61e948318b8f1eb22d7477bc7310d4239643b444c99fa6132275bcb89023621ec5c88b950e5a1a843638a9d162a2b7450c88cb13021d747ac8b5d255a0ee474a8e890db640e4069904486cf3adc1b34a6b84a60d841d44087972a1fbc6108b5d0e66) (ReplayFast.packedGroup 6 0x1d5406789b915822c0459c834b28be077c1d68eff1c7229e453b8a7f045e26044c68d7312da274409e88e124d642046ec869f0d622f7c74685af17760bdc92f80f7118a0f9c75042899c6a187a0bbc1771efd04ce0998bad051212e433c89db16e119e65f08be901862fbc39886a9298619e419b872717ae2b0c7608137172214aa393c7a711bd1b863aa84b51a0e04dc5474679a986099c5f7851f18cd12e65d680c317de2fa44ed8b71009a147ca618c66851330b45d6418581de03ac6044133830a0a24a61813313b612e45eb8be917de1e9c5f08b710186237a25cc9db026616cc430802b097238f4a1d44b997c2033c926413381862fbc5f485b309722f5c35989db0b8e185c71e8ef10cf243a463784d3026651bc2c585f68cf31acc2d9886100562ef4a0294b50c6a4154766849909762cb22e3c861287512e64ed93d316e106165f4875501861d845eb8bef0f4e1d245f08b7117ae359c69a8a49298633ba061c8d7116608040c287e501862ef405b8baf177622043938fd90c222ddc5a48b9d0c923dea159c7db07860d8479841e5811a02243408f80818722cc10081850fca0a24061872704020a2406188b32036530c5ac81e5175a218472d41e5840222cc4ed8b7120362d641df8679066e0134a618be911ae147c1598af3043249fc50f808712b623841ae8f49150e455c117840508421b82061c7e5030a22cc46b8775018627b445a8881116e18440e488830d0202342c383f5267e07942be86bf04ba0a1c46c85010b8e471c25c49ed818619e410080cf17d22e1c4ed82b32abe2dc2061c8d7116608040c287e50d66342c97184d1099a2ae43c889db298652d44f6863506ca12cc43b80c304ba4d6470c4b2d8bba36ec4f74791916a190445b47758fca061445988d7019e2f9c5608b01170a2f243c886c71a164b8c25d8ab9005635e45d58a810bba39544f78cd513a216e4311861f0a82029c28c877520420d545074ab98c224f5c25a817303ee36623c8cbe71166033c6168bab15022e14796916b0f212ad643d8bb08e4f22d445b84490392220c00b83970b0e1c9a53ac3c51d6d27b637981f720a924262c388b491af235c45981850fca3c7413684531ea1235e70b88b38cf208040c287e51e8e22dc21088b30fce235c4848d031c0a021c4618850921319e445987e7176a19e445987e711ae2d441008f47016e2f0c0c2888111861844103890891af061486a48b3830a220430b8b4f040219e47a387e5189e22dc21088b3017638145be8a75176522ce10086791e8e1f940c288c3169e220445b8421010e3bd43088ba28cf308040c287e517de220445b8421110602dc5e2828b0cf23e6422183c30c221fa65d3864926d919e645b8421016e0a2c7028d03174e3274a0d42018402141433c8b811eba13245db4453809a114a33cc2010a0a52640c287e5019e1fa40ed8949172a2ae433c8421087e1104455801714fa2ad475f88870d2e0e5c300872709b22eda33ccab904022fb428282711ad20614a4c88d712922e540ed87e90fca033c4598bb70c021a5c5058a091ac2274433c48b386ba22cc303859f18c2043c1f789ed0be919e61ae8bb70cf21774073862309763cac0a48b4500ad2ae6100850517da09c46b4949911ae25245ca83bb03b61fa45f187ff16622ae457c80cf0c8e19343258b2d1df622ac4eb88ef084210447c38b6b0662085454389a71356260475f8375018e3b545db86010b2a1a6a596d4990402235c282828b156a138c0268b2d0c023082596c20129322ad4271828b009a29f475f8a791ac2235c28281db0fd21a6c2c78b2d1843114c5db4b2d84020a2c0268185198e177255ac61111ad2526b388d3291af08045f682711ad2387c3f48a2f0a091fa645294c284031fa41008be689f33b64657806284031fa44528185040213e46e288d726ee06143f482710402526445284f91b8a235c1c096511ad222fc5968ab515ea1fd43fb86f9019e2da40268337077e114c5da860118420acc3998cc5134e282c53c8a870d36075c76c8948998b08644658d611d4609dc0318cc491af2dfc2648d03176913e61389499030a08043fa87f70fd21f940678eb709f20eac1e28b6916fe3bdc1a5908711ae39c2100c8bf04e235a43fa87f70fd25264067802b1c3e3dac7be8bb5203617f43248b2d15ea08045bf957914f229dc53e80e5161e35844e88ebf28f23eec07c8fd70c3d3df6a4c8f6b1c2f1f9470b4f6b914a37141388d691c3e22fc3f48f5d040e2ed27aece8d29313bde1dc821910f60cdc45f8b2d156a2bd41008b7f2af229ec53f8ce91dd223842088e7e9ad32f143f48bc2830b06143a49498830b033c6b48749030a2f6c5ec8b7d06961d847c48edb16cd06167ae87e51ed635a445b84211f321f9c5bf834b075a0614621876116d106163f28f5d116e35a416a88b51ed61a042108f990fce2dfc1d68b2d156a2bd446187f30ad226344d387611f122da40c28ef69ed71d543a48f5d0fca38140438d691efa3f9c14591ff1186101ca9f8fdf1ed53f9e6b487611fcb182c1e488849fbf1f9c461953e921324245d14ddf9bbe2dfa7ccc505176e2e0453aca7514d935a67ae89cd19da35a47c4c7490eaa3df65e68bcf0fce2f426b4c7e5116e110c0438421019e1d24661887b069a35a45f18b6911863dde10c83371ee3))))) (q (q (q (ReplayFast.packedGroup 6 0x27c061809700ea01cc0388053009e01443088ca91652293c44290e3162a10141d5834d043221ec9bd424f96722754753807100e6014403a804f00a604bc775809f16621cc41339179149629444658e671d7e2ae487186a11cee2c444e68b090776093a55cc099195241b458c92b51639275659c809f1662099c45288bd13aa2c94654811293ab01c4039805100ea013c029812f1dd62ce404f8b310fde1cc48bc8a4b1196099c36383b9049d243e2178d92909307ec114428f89521742097cb35025e0144029807100e601d4027828f21c6243c105900310921ccc60b484980a201d40298073009e01c487f8097013242544658a4b1672027c59880c30f4e2122147c90f182a275439f86b30416099c04b809301322cc459a8d0b0e4a0c7c1178ab916462c64089828f1c7a229458e8b091d4e0efc46192b51d3209d260ac12f04ce134c4ea8c15166a2c640158b31163a025c04a80990226030c4528ea70c9217f434a8a0b141a388477485b9093219cc3d288c3109530566168b3493ab305459a490f966a2ce404f8b3111862ce404f8b31025e014403a805300e6013c03890ff121e292c5288a191d7e2bcc592873d1aa22752610cc1511862cc260bcb31182b027c59c490f80a201d40298073009e01c487f88350186025c04c884b22f21e943d3872b121e2c92097c12f167124fe1dc8472825f305c0979277164904be6108b311186305c59a812f07560efc4438617161104be60b8c2116621ccc36386bb04ce025c04c824f12a634744658d431352292c569893f109e45e458a84050f4a1f941f688a10e421e6c60a812e9843027c59a4c178e922cd2605c5dd1775276e35d920c80cb276c0324c0996523c9a5f7cafd157a3022320c0db0bad170e1fa8640887312bc2e1843897d33ec484d4bd789522bdc2ea4bcb82de10025dec36508012eb62d68c9720ea190a5cac5910d252e360eb80eb1c552dc6254810e96b311e428e4b05898a2b1e2b8861e958b1d6493b4a93abee226a533c8f3119a11e430f420f91e623a410749ed8b5a068c0cf8c9b0a6203124abd1f327a21072430cb6320ce2e32402c0d90ba9171e00e86c31165137e177819f00dd10e60b1887687cf0a545d58b57170a2eec07885ff00790e46aa18805086239d214ad305049252c2147c29509a638247d840e18eaa038421c4113a0da0f9c100945f00560194089828f04922fb45f38e1b14f23884540947a851f517ca47411382261d5435a828f00aa092460b83910ce616b470484df1cc90a3e100945f0056523c10086b502260f9c3aa8e0d06ba3b5c21c9055051e3ebc24c84ab0106315c3da844108061e2c68584bb17562eec5ab85ff1abe4702089c20128be00ac0328ff7010e092408944398d6a10e2089c20102260f9e7ec820107ce1ad43aa80e100aa10e621c86f0840341b410044b98d6a13ec3e1843995061bbc54987a0861f3c5c2fe84990d2645bc2ee4201968a10e43aa806524ee4d5418782010c8e418c25c43db94fa3afc53c8d611c423c5c2fe8c032b860f6a25cc04d114e255c9fe802b114e29e453e8d611d7e2b9c34b86930bba163c25d8501093216e46b744398056026a099cb450355026e5a281ab010d0196032875513da04cc93b8bf480cb27b4032861117ae171c5f086a116e21cbc10c887b17de04cc5fa8337087212e450f8a2b1ace43643d2849914ce021c3ba8b871cee026c3f288711bfe05ca3bac35d10c222842e88f61082e21c40b982c3158e401c3ba48618cca30bc20a886094cf2d149668bd690c30d7415d8f970e4e390420090070d8602d42ea44b996e22f5c032813317ea261c5698b29010d10e6397821910f6196c2d09371013612645c390d91896287c043898715a501965a285c700aa21845e58bad17ae2f843508b710e5e086459e8ac5160a2fd404f8bef02660ee4032886b296a378c00f843907020f1423d8bbd280a228c8e284a10972359c5338f95143a10444a98ce3167640e225cc33704321ecc64488f11226239c023827d12a625444ac8cd51aba3afc59d85e129ee03ea21ccb71066e2f5c3978219167a2b145828b872ace08e4638827712a6256469a8a111d7e359c2da8ca280cb2dc45eb85c717ea027c5f7805510c22eb45f0806506a20d3c25c8953175a1a84397821910f62cf45628b05066e3d2413e843912aa128424f8b95118a26149208dbe88732eb42fd94050c0610e45ac4b95893e411446292408973086443d8b3d158a2c1469a8d4321b23a543ae849f23d2034c008406596e22f5c2e38bad00aa2fd404f8bef097204cc4308de3078a21845d68de316e212e45f086a10e5e086443d8b3d158a2c14a5a896b2c0e11ec50a8a0712a227bc5118bbd280a359c3ae8065194a18da25ccbe10d421cbc10c887b170e12e41a582392c0e1da44a88277144620e473b45c793da2dc45f794c3185a3f645ac85c70492021c2038c0b134e41225c8c4cd06c92d16ac5809f2985026e11c83af0432026c6c0412d83b60efc0964a8f8136288a4f6c09f17e912e625c8b86937303642e948d785ca1e7a0e0c1c1003122ce3ce87a10b0a14ca3bacfbf106116ae2d5884c863b0fec6d881d5063a1c8a393c3fb0cf3110421f801687cf185c33c85b307ce2f2473280548cf332a45d544b9869625aa1f3c13317ce16cc01580c31c7a) (ReplayFast.packedGroup 6 0xd9411180c48b9f05b40e48db32b3616842e78d9d1b7f022c91893eb0d6e24825c6c3a5074608bc5c64dbb82123c949994db98fe64aba6cec73f041936065b683af170535fe7a08b211a950c3e75f830e9ae718545a74d6f919a23fa4bac065168a384453c898d1ac2388420688dd01ce00ac4b6828b00ca25d40898bef0d4222fa46ec5e10bfa10bc46e440d80ca2ebc5d98b9d176e4f042178dd9081a2d240738b6112eb0f1c4ba42a798c20a9a6b4c8d11259357e20992509a77380c3ab8d7e9a5f22f41ed4b8d88422e322b1cc931826158a691c8c511dd342e69d8bd09a0f23ec47748bf80562ac45e08ba316ce223445f8cae97df2f342068b64944b29e44368a24971b533455b43b781e20edc1c7404f809e2fba533c04f171900d601a804f14cd083e027820e87b700d41ed4185806a013c0c24637806a013c31b4c75806a013c63a4535809e14d23c0c04f006a1e02272c04f006a139236ac04f006a1b5267fc04f006a39fa15ec035009e0af227ac04f09e932260278c8899ef00d40278f94893b013c01a849c8313013c0c44159806a013c0ac4cef809e3e92008c04f006a0042673c04f006a431a508c035009e2842663c04f006a411247ac035009e23d20e7c04f006a073a403c04f006a201a0fec03503f924a601a804f1251331601a804f23d10f3601a804f079932be02780351e1d0c1601a804f06091dfe02780350efd0e1601a8384895b013c2564cab809e512a4a1c035009e250a651c035195532760278e2a993700d48104c97806a013c7144c7b809e443a4ecc04f13b131ce01a8dc298e3013c7114c6f809e00d4b114aa3809e00d45514c37806a013c61b4c67806a348a630c035009e3f1a62cc04f006a59b2628c04f006a57d2557c04f155d313e02794a0984300d40278fda982f00d4027901c982b00d49014c09806a013c9214c07806a013c7674b3d809e00d48d24b39809e00d496d4b35809e00d499a4b31806a013c8134b25806a013c814402d806a013c0164031806a013c018402f809e00d40174b23809e00d48d94b21809e405a58ec04f1fd509a601a8268886f013c01a8436963300d489748d3806a234a005c0350015234601a88d0919300d44644b15809e00d46fb48cd806a2332462c03511892c4601a804f180d23fe01a804f11fd23ee027803511f5048e01a804f024501ee01a804f00f5235602788d491ef013c47b405b809e016a479c04f11e523c602788f091df013c4774329806a0ca2586c0351fdd2c260278fbc95fb00d40278db895f3013c62c4af1809e3142576c7e5115d2b962fe8f0494c7298c5e94ae19656155c2e34a6397ba1a84225ca6317b90e861d2844b07412b361d28acd07412b7e282833b176d2b6645b84030386373a225c44b02292b564618ad198e62e02531cb9716da57ac5c1491b92d61c66a868b9689fb1d7c27e432b8f46160c7f042798e9a1aec63d412d8d1217d2081c60d0656134c53185f50d7e3c5201dc23504822d9a01ac03515f900e638c8724806f1d34269860d020500d601b803b15be2b9401a8d5d00722b842fe85de807309e46168af0806b2b7c572827915e200e401b803515b20d2c1d6838d132226c48b985fd185a2b8201ac03515c2246c13c8af1006e380480d8ad0806b246c13c8af10e922b7c5728035006e4ddc53a8ad515a218040964adf84f23a34578427995fa09e45848af884f32b7c5728afd04f21a848368aec94b322dc45a943714b509e601c80352b7e28ac4ad8b0915da09e4adf8a2b13262bf456f8ae519ee0eac1e18a5896132bf456f906d15c92bd61e08ce695bf2bf457a8adf15f32bb43968b0895bf00dc01d8afd0bce27dc4c9892515ea2b7c01a88810bf62c3456a873115f25a240968ad0961b220c1d5849114b12c068678225185d2bd65808afd15be00e401b803b16222bd43548b0c96232bf456f8039006e00ec93b8aed0d422c366a891d496132be404f8b0095bf2b7c3aa8afc95bf2bf4395803900762bb46978a2b12b61d84576872b007200d413cc27915a92ae635c86b7100909b639f86b309a609b439284fd1b3207dc2bf8fb11b8d29a63a28d9d06263442528c649173927e67b38b9e82bf111c1fe815f1851258e39586ef17f5242616182bb02d2057c293806e83ab0224045872703a91f8e5e2809f178d1e469798ade81330d0c3f1409790361aec39089090f2102561ae89628093013c011914f009101466048270809f014459a804f19e22c32028c051009e27e2028cb35012a015459083bb00a1025659c809501322cd404f88bf166102560278b0d166a262404c804f161a2cd404b809507560f1c1e18b09162210bc1a58471134e263482e91930716481c58e4099809e2c3459a874b012a02647538a511c4a220c58483ab078601445888d031bf62c72528cc21166927567d889c589a633fa3c9c605096a38ec57d424f90e23ec40fb86f0825f1afc40240938f2619ca03ace3b219101ce041806e80e3222c455405f80be058a029c16309523c62027cb351672027c59888c3009d0146049809500562c6432486031389013e59c89d5167a02dc753807100e6014403a804f00a604bc775809f16621cc404b80950132093c3f280c3116e294458c864914d21e9444e85b100da31a43cf83e925f9294659c89d5167a093c3f288b70842)) (q (ReplayFast.packedGroup 6 0x8bc0738b1707bf058c1d4418fa9e22fc419f8bc70c822f7455e802b10ce218c7378eb1172e2f9428c85170ace227444d84050c8e30bc16687d514461fe43118a01133a0f8c1ef82ab0552109c232804f09ca032c0c747f98a2214640ac886502a6305c0a784e50ffa271a3eac02b17e253c42b3889b185e0b34323889d080a0cfc5e38eb117ca39bc5cb8abd10ce218c4cb87938f260f741f18427084a2b723c9c9d115f9159ea788bf10f9a52da077d57501de2db45f994f117e20cfc5e3864117ba0564284802b096a049c5f285670f2622843d287cd1cca2faa3c9c7f90a22145c28c8abd02b21424015886510c6191c61782cd2a2e3cfc6fc8a7914ee08cc73389d10e12188c25d8b1701462c24462814b11dd159e0778bf329e22fc419f8bc70c8205640158e7f0ace318c3a886b9201a433a2b3c1590c820cfc5e38bf129e22fcc73f8bdd0a1203bc01584b5024e2f943fc8b6d17d6343472040ef97e653c45f8833f178e19045ee8abd02b21424015886510c639d473f87d5096a38ec3ac879316020a1c3cc85d1219e2ee45f285fb0c26229c26f85190a2e14446688b5514f229ec53e85670fa603bc7338ee91d7e163c5f5952114cd39fe55e87a51a2e1f0c3e68179082e2f94a4c8beb172e145c288876f02a631847a547d58fca1fe43ea8be49ceb53c45f8802b113e2c063ac866516011e4e3ac89ed0f262c0668b8b008817219c431840b029e43b42364e6d9cce1ba2732c7ef171d38de33d92de8cdb167c89e406d80da19b219fcbf129e2142401585a10cb6452c2d0865b067e538a320ce370c821cfca784e41a6b254e45cb462b8d7638322d5c87b066e056428485ab0c56021ca2c9037207634ca71cc87b179d1676331859c9c6f1d2432044f589ea0f7a715c8c30a0938a643d8d0a975b21ec5d64e2390f62d9270fc6151101385e423887b2a1d380e45082f5185d32d643d8bbe95bf027c56f4c3590f62dea56fc8c315bd2eb671b8b7a863b0c7416182e70fbd190632086e5985a00aa320c50900562fc4a7886b30dca19045d6947127b12eb632094f117e21acc37286ef005648c461787d70de621d40b9822104b22eb42ec8613079e18ba320d4f117e21acc37286ef0f9a2fac0159231185e1f5c3d286f302b22e0c32081730b3e08840fb8bb916da1c8c3f28bad0bb2184c5aa94b714da38bc77489f2975b00ac6178ab389be227a320cbf129e21acc372850910ee51c432046e59c0653c2320c02b0dde48c43798d17185e07ec32043a18c0a174a0acccb5005612d465a8c350056385c68b8665156632d470b8c351a2e00ac33286e50e561bcc5d687c317ca4f9c5e3851126aa2e5c3e685d90bae21d40b9859f113e08840fb84050c2605649ba83cf07422fca372c02b10e21adc35c86e50c81385e65a8c350e5600ac44d889d185e0bbc8674e03896a00aa6fbcca90055378ea6e95d89ba71a0400b94451171371ea8a8f98949b293434d4a5d810e10a47428a5c9b8b17642ea8c2f2a2e05ca370c6e10a3d32d6395802b196a53c26e1ccf1005536fe35e94708fa7198c3e984b12b8105665aa8429114a2ee455e886710c655d457781db115613e453c8a7714fa35844cb8ebf0bba0f7c34b847d0c3a06040ac4adb9b7e1ccc56d4dbf96d61cbc5ed4db393922c426cec137009935f66c68e6d242130d65f88bad8056184461a439b82c60e6c06249f1889227c256ec14f09c927ee35a96970de927b625a914092f3362464c92d3002d24863a890ce8fab1ad43cd4799896a1ad450281268ae721942b985711cf1159e25b87d70acd1d3e06e81a48c57229401587e52b6e421c6418bcd0d7605cc70645cf83a631822e6c2a9055606122cec4b12281149636187a087971aa444587ef114e29e453b8e67146a1c242b88fa285e7030c82042878eb22c0413fce3b2295051e1ae8287002d037e17980df003a05b42d081470cb609c488d8db3175a14949e8827f0c564d643ea88a0828f0bcc06f801d028e05b404485a1016e2fc41e585cd03924f4402b8349095216722e6c08902da0bcc5f883cb016e051c06f801d011616843228c19092a383471f83490b3b0194ac5947f17ce37340ef8b8517aa01c41d6861514f217544c080c706f64784ab043cb8b422b743cc8ede85e7037c2d091890a621b0488d86590576534c179920a850f110402b420d8c222fc20e2c141027e0a1c1e540df82da16746d994bb02da16746d9865b2b3602dc1b291bb041a11040e285a1113203142e680d901bd167610683650b4207240e394130b9e446a106c5a106ca022c49081c902da100c89b83ee828f168410681470b3a1d3a2e7c16d07fa46ec294955713da01ba2cec59d13f6306c4bc82bb0cb1167625786b7003a08340a3816d0b3a18acacd459da46216742e7462b803a02242d08659058e446c2eb920b0a4a4d648d6420d82da02242d08eaf041a1964acd911b039218ac2eb874f0a4a14c403782c7033e482a3a7ceaf12fe0fba315c5a1095e25fc9f4420d82da168410684af06ca25fca2b91ba841b1684757816d041a46ec43992310eae173e31586f505e6374a106c0b702da16840e484411b6636fc32d873d0e9e1d5ca7e95bb1af9051e0b681c92b3616842e781471b7e08340e4816d2b36173ca5e814782da0724acd81c50b42051ca2b84af13f6) (ReplayFast.packedGroup 6 0x32a462d8b9e8f3334ec5e44779916e33ac3cd46e19792027c65482008d931f8c5e44091880e230c5b180911341190644d889d03463c6c20c85b105ca113c45945e38d920d92046c08d01121a022bdc7ed09c90c360f681f1061915ce47f894d0485075e726912303ad0fde15482a509c90d7e6e18e22867f016c4dd40ef86be2b32065c163021e491a02ec4b50a06141c2bd8e0721664bda028c051019600ac654947e80a30cfc32080cb01de014402e8e230056027c14588c31652293c8158087080a30d47f186e082b330d443d8bee80bb032c02891a700550146065833f1c5221ec32080cb067e03bc015805100ba019421088b9116e208c52d8ab51652021c2138425149e10143f288c30eca05644328bcd169a0eec0ed86010ae639e46788b1108fa543c4e483f70a86147202ec0cb005603bc594805c881736cc28e405d8852021a028c33f0c821b84065805d058a0cfc0ac80510bc50b163f287ef116e019202ec05101960cfc0ac805d00ca1fbc2f1405d867e00ac06580ef149e2ca40ac850908160b542b3921b157e1f2c02e8dd3033e023478082c50f461d0e438906e858b1014043886710c60a745468b13058a0f7408a89971c262694658456791ae4bf2205c7e50bc5014643d8543019603bc19f802b169a0eec55687a50eca0144594889b196a021c61788c303b6102c166837391ee28fc3db40ef867e032c04f864104e20dcc2b38da508421a0c3bc87a5113a226c3a18e291c7232d42028647010e1e9c3d58aad01de2f32341c02b10ce469c1458683205638e471183ab186a1b843c9cded28d91de632080cb06e6159c19f8da50842027c06181590bc700ac714887b169a230c6788e230bc6385a2b3c33f019638a4461833f01960dcc2b380c18056047c33e867b14b609c404f8e05088a0c6c3a1921b1e524e5c1ff83fb003603023a1c02b113a4d3444d45678196027c19f8e29005633c4711833704e232d471c85110a2e0dcc08f8a5b05ee3384061864102b2218c0438b330c8e30bc16685670f4e1dcc2038aad179a2b3c0778ad7084e2a1c87189a50b572744726456790ca385c5258a47143235045924373819600ac19f837319e20194138809f018619040ac88631c5238e465a88bd0a2e1444abe8a7914f6399c77485670b551b8643d8bcc8b5722f471c8e2310c655f453d8ee9066629fc4708e170f4e2f348d88b4d09c208dc8ab841313c5159e71c809f1c5200ac303859f19e2030c4328e170f4e2f34a208cdf0e110dce0658065013e530c43180cb013e1904abe8a7f11c229ec7748a791ac20cfc015861104e2030c0ac8e291c7232d455a8567023647847118e1706661e9c5568bef179a51048d8950f15ae08dc89085ab077208bc04383730709159e19f80cb04e232d471c809f1c52030c320815900562eb49bb8e231c2e0ccc3d38aad179a46c45a684e1046e455c209843309c90f4e25a8ac3223a1d5485985d91c76367219fc33f00561844065433f81961d5419f43738842290a19fc881019509ee9058684831f33c404f851f0dc20132098cda5013e1d0a08fc11f191903be4338863162a399c3fc862313360e62065c50900562fc4a7880cb17ca1f0c3cc40cb80562fc413d94f113da2ee43208bdd29722fac3f3833f178e144428b80cb1cce292c51489b1031e2af40ac80ef0f4a345c0dc884702f22db46308e3b04fe432406e85fb00c62d52077c02b17e209eca7889ed177212d40658a2b132628a475f8a23132e063c077833f178e142443188a1080a0dcc30e864d07a6069c92f81d3170604c45cb8427291104c601588a126b24304221835d0b1e165c34d80170d0217ec577964b063e04c21e9c27b17e22284202864117ba53c4a5c8beb0fce063c0ac80cb1cce292c682833f178e144428b8a23132e2af4284886710c613946308db9109a1dcc2c783e321822e5a1b9c02b04f62fc445084050c822f74a7894b917d61f9c0c781590196399c5258d05096a28a475f8a2313a20cfc5e38abd0a12218c3118373172e43042c7884d0d320cbc0ec81d309c90dce4338153029e115c58a427b8196399c5258a2b11c2256c51189d1031e53c45f8833f178e19045ee8abd02b200ac4318647185e0b341e98be50ace2fac3f38b0116da0ee419b884d06e609ec03b83850362188a1b9c1d9082611cc1dc8b0116d909ee2888517005630bc1668abd02b223cc63084e511d22c045b683b9046e09ec13b804706e641222b3c33f178e0f4c5f28bf129e200ac61782cd0c8e032c5118997157a219c4318c2b1cde10143c98b9688af109427243d397e253c401586651a2e14243cc40cba9e22fc419f8bc70c822f7455e85090056159c5cb80cb07a619946178d17059a1fe422b43d38ace2e5c19f8bc7019618740c794f117e219045ee8abd02b221941e98be50ff252e45f587e70f562c945238d048acf53c40158e6f17e104c609885d888af1e645f243d3a9e22fc43e194f117e214243cc802a81972e5c0c794f117e20cfc5e3864117ba00ac4318eb117ca032c22b86230c8e226c3d28d170f9a067c5f58159005612d413f85d916da184c1dc83d316a9115e015889d08ae227a065ca01133a27f428b8519157a0564284802b10ce2194431840707320f8c21084270846109415582a50ef22e0c272804f0e121c2c06588f90976))) (q (q (ReplayFast.packedGroup 6 0xe3434a80a9036211e421583550ad635ba1c9c3b3145228ac4d8895b11c229bc6ea856282b71d845b7815b170a0ecc3ad874917be08e43aa8bd50d422fb4a3f9561069639641c98f489093110c3ee415b8eb61d843aa815b1d661fe6a2d80c31861056e3a4875b0ec21fe45cc844306ba107445b8fab15b2162c3c58795058624e40ad47f98e922f7c05b80910ec22dbc3aa8bd5112a010a38bc8271a06296c38b8ede8fc702242238056890f1adc24386ee8fc3065434447d598c211ca3e2c0cd01a6348a3dbc0511f21091646982448f3322e445a8447102e374a15bc66507a905d63318c2f0cb64d640ba82b68dc312d49f686c990e22ae22f2c6db093220122e3c663185e196c15c85c68b2f30ac5f8452b90e2174a283c4db1f1d12463f28d4a86ff10a494842eda6b2344a174c0dd033a3dba139c8910fce3e8c9e69077108e14d458f414380960f04139806f159612a414c824b2b4e050a14cc29705d20a62139c4b10b2e141a0a2cfc912721a040de8144822f1d144088a6905d902461bf8bbf0dc22d8c3ea8bc5118612443ea8bc50dc22d8c19b88c317920dfc5df81171652293c65a8087080a08641dc8091069a4dec5a5842320562de208bcbc9005a09cc44f8565032e05e444e87a5173e1f545e286e116c60cdc461811706fe2efc554821907720c742038411010e344c5bc852b1432232c4c08e950762083a295cbc9005a09cc44f8565032e0dfc5df81170faa2f1446186e116c60cdc44e87a504320ee418e8407010e344c5bc841102f22aa44d38a4b1baa38bc7248b190fca1fcc7028767178109ce3ea8bc50dc22d8c19b802d1186045c1bf8bbf080a09cc3d2821907720c767db89a714963a7a139c37f177e00b45e485b118d2303c5e086a11136191c202802b0faa2f1446181170dc22d8c10c827316f227344fc427387720cdc1a5852b26f6108416241b3913a3ca42b241178dc20dfc64386c8805b01940168b9f022e4c147e98b29019d045e3648bc900ca22f41bf86e1005a2e7c5df81b316f209cc08b8a730bca1dd45e086a106391dd61ae86bb173638fc3e582590586390a2f2c8350dc22d8c1bf8bbf09232f0c193c0c327a50c763708b6306fe2efc10c8c87106a01945e087ef11be4f4c45387a5178629e43ba8a190932514a139c6e107722d8a08bc065022e021c3708b63066e22f41bf8bbf237a0dfc65a41b386fe32d43708065117a0e045b183b309220dfc5df842f1b062f0c35d8337106a00b45cf81b3185e1f2c18e846b080a21841f682bb04e636c41a288491c050c7621789a3199a22a43f28f8b07da021a0d9c6e100ca22f41c08b630766124421791630dc22d8c032837f177e360c5e186bb066e22f441a802d173e455c2358b4b080a185445080210f9203742e9887502e61d2418e8860805b01940168bc9064e0dfc5df88790c8e17943f188bd0dc206cc5bc45e58fc622f41bf86e1190e2de45b18bbf155221a44358d7b04320ebc19b8ce9080a104445087a50dae285450f8d35199a304c4708a491d72485467f432780ca2f243f188bd06fe1b84643802d16f22efc43c8b6315521794434886b019e3f4c10c83af066e551c1938ce917822d2c20286bb0f3217f45d791290bde207c43a8cd88f3321e419b821919d2104c20883af12aa1284107895312a233546098b3b269233122f2c06517921f8c45e837f0dc200b45bc8bbf10f206ce5b18aa9195d00b65e480650fc622f41bf86e1190e00b45df88790b662d8c5548799169631fc0d985e5178106ce19b88bd0fde284446f891d134a288c52487b31c0241248ab9543109a06cc2098b188f331f8c03286e116c60dfc5df8085078a2f043f7886127a611ec5e1473d9c9245ec839430f9c423584187402d975e01940168bc917821f8c3708b6306fe2efc55487ef117a471461b8c96805b01945d785fd0b660dfc5df88790dc22d8c3a4901b16963fcc1d58b4513f206ac3cc8c7f0432194c540808701ce1f8c1ae8c870e7a10841d4822f1e92254c69a8cd51a8600b239ec5fd0dc22d8c1bf8bbf22ae360c4d18bc30d761cf23cccb4b236a2eba39ecccd1aba22bc7a685dc8dc32f246788b9f1eb22d2c78e8ced175e34dc5bc456391d223fa281d2310dde141c2818da90fc1140e37785070a061f1488f4493a6f20172248cbc10fde2d8c3988b791af608e42498a25115110e654192bc87eb3c7404f818f02250dfe1fa906316960dfc032906d09922eba1fac37f16f21244370437f8faa41b41bf906316960fd445a88b906421e644168421175e10e45bc88d923022f247378b9e876b0ed48ab87310ac6268a21cc37f07ea10743db808686ff418c1fa88b906fe27c45bc8e9d010e4aa41d58421178a2d2c21c906d175d10e60ed8353118631144c689a71ba10fd61fa87f919721acc39e85c31eaa2ebc8318b0310ca2d2a1fac7f925520eac359873d07ea170c65c849120322d2c45b8f551b9e2ebc49c8f2b12ae4154043849908720d342038fa7173d1fe63fc87d516f21e645e08bc5018641b47d5842111662d8c1d987310ac6268c8ab8dbc916741b45d78757286622045a58d8510cb46d473047f98f321edc04381c701762f220e3c443116e162c1489385038e070c55547b78f6e1f5604f8bc88f6f41b42488b63178a2f04461879917861aa40678fab0842) (ReplayFast.packedGroup 6 0x35942ba8928823b056c5fa88c101be2eac1d98a81239d01f606f8bab023a19bc5dd805502b62a0401683d317aa2f7c35080610eb60a540158bf503be2dbcab0872f12aa127c0e7813311822e644a3830f068e2e1403e88ab078a0d7493d41cf975600ac5608b571536034470a89e11caa324c6ae84c300c6073a0efc15b2b16037c5d5811d0cde2eec02a815b150200b41e98bd500c21d6c14a802b17ea0c3c1a3807d1156039c0ef842102b62fd41e183a306ba513208ec0df00aa2a045d5847b023a473c8b5447b82b6562a08ecb6f01be01540ad8a8117560f4c5ea8bdf0d420a540158bf5291e04744b68e151f8a29e45ab8be71156077c1e2847a823b0f4c5ea821917be1cbc06f805502b62a045d5802d052a00ac5fa8ac1023a27844f38ccd192626bc6238cf51156188c86c81b1093e073a08ec0610eb6037c54d834b20322e12030c0df175600ac1e98bd502b62fd45f6806128be3a345ef80551ada0474396802d150229e45b7956114321efc86c411d823a2e141a5815b28be037c14a802b07a62f545ef80551ada179e3509008823b172c030c15b28be037c08e824902b62fd45dd802b07a60184a4780df0492056c5fa949b170a021c5d58f59080e4ada030c24900c230021a3ca7d1d7e29e406f8bab00560a5c34b86171ff62d5a187c9ef1ac2335453c85b90b7a127c47a429794f20c3c53e411d82b62fd40168bbb17da037c5d5802b07a62f54560945b0f2229e453b811d1432399c2fd85ff16ae0d1c5ef8e6914c208bc25d829716de5584271d0d90b6a284214bc76100960f1c14b8299206a441a1a3c15b17ea516c5dd879114f226346b080df175604742ff8b570bce17ec465802d00560f4c3e384e3068e2e14a3989468f8f1d24a2d815b17ea037c5f68295175600ac1e98bd515822dbc3fc948f2ac232bc1dc86bb170a3d241e2835d045e18ba2f3c15b17ea2eec06f802b0fca3bf406187490d76218439184bb099a08bc04e85e7170a039c18c83c525a6058ca4783a3088227d23c8d45b02b600b45fa80df052a0f4c6b28ed1154e22ac5c28b990fca3bf4061842106ba50643a486bb10c24b4c266879113ea2a141f3c16907f90476a2d8bbb17da056c06f829507a62fd453c8a7714f6358451a8ee9181604743fa84c30ada15c45ef8ee1068e2dbc636903e868f037c0ad8bf506323d641f3411d87a62f5406f802b1756056c0168a791c4213e414a81211ac2302c25d8a7d1d7e29ec7748a1928b62fb4560811d11e21ecc3e38bdf0e9221847978b6f0c921a5c7ac834690c31f946bb80c2823b0f4c5ea80df00562eac0ad802d14f2388427c8295024235846058a1917da26fc08e87b30f8e131c24f86a5183a16fa3e3c75d17d913e62509166824329dc4e88a791c4219442de817d0c4504764df8bbb02b600b45fa8a791ac217840738c0b14fe238453d945b01be2fb414a8bab00560f4c5ea8ac111de04745ab87c7170a03dc60a8946823b23bc71084f901d631845888c150fee10c44b6830d198a16fc090811d08e11f1e50c815b01be2fb414a8bab00560f4c5ea83c50c2e1f1c5ef84c709c6127c352956118da1b6a3e3cbed17ea1a84afd872d12da0d245c647bb9db2295c58847998b7227846668d5d135e3b6452b85e10c4602ac256406180aa0c640304677981223ba32ccd45072b23ecae240dfa6de056ca2f8c2d01bd061654e903281bf19645b7815b07a62f545fa8bdf01be4c141c88bed0e5a1a8477e839516ae2b043cc925922a219dc5dd95d127120614300803c8f33314c53d8d6c8cef167c0ad8bf507a618441ca865916de2fb419b9549009a037c9828bd517be1cb477e84bb114e29ec7748f2f109a51242c78a5e8cb3056c06f930507a62f545ef86a126ee51fc5c2937d0f8d037e678815b07a618442d08bd517da2f7c3968efd16de51fcab0948f0c722e143fc835d01be16845ef815b072a2d5c2d983d317aa2fd456088991896383432c86c1057605bc5e58c57080a005c8248d19134e2a8c5dd46398d422a3c73b43959eb240ac1ca456b839202821cac56b1c3e056c3ad83948ad71d2470f43b382b62fd41d98baa87a741b4654856b0d8e18e40ad8b8506960a545d5802b17ea2eec560958b1c3a04cc1e98b0c8c7315ac0ad94331b9915ae6548e5f0786056c71e8b57177600ac5d5958b1cb606ac1e9ca8104922e621d9c249290e021a0e3c61107a5056e0e380b707662d5c0ad86111502473c5d5415b82b622022b1c72d144629246a58f411bd611e64649126876f1cb435089d312d225bc8d48a23149228e44d98f411a0a09ca1d9c15b21a90e3605b86bb10361c8c39084d1099a3f841aac3170c71071e0ad81c716de33c45d580b715023d645ab8e7313d6249430180d111063c7467683ab2af5071e0ad80b704ce0d545c2838d17be220444190190c1618441d58b5728b600ac540961b13c227ac4c381c7010e3c1c1a682650f7641920e3c1c70f310e361aa8b8504ce02dc6168e8d1502406ca3d8cd5141202dc7468c2d1af22a041c6435584ce0d545ef8fd91d1a2eec05b8c2d1af22a045ab8a6d1ac2282c1c6d45b068e37a408b4355816e02440ad8ac10472220444185fb0c16184430b83ab177600ac5408bab16ae29b407889ef13ee35847c98cd513a2264c50583470cee16e4311861f076e)) (q (ReplayFast.packedGroup 6 0x2f74ac28be50d52112c24a8291002e069c490854b869a225455e8bd329e20fe44b689b3162a393422bc4570c3d1256688892128d62e0c05b8bc7112a2f4ca78846516da404c117831088cb33e4b054409985e0bbc17282eb056e199419180b708ca3c04204880b0ace4c9424a8da288cb27c4225c85d18b910265f28421056e2e5ca358f010812005c0e48ecb08962484a78444b97ba1aa4a358b83172e02dc5e38895201e112c117901288132e0c05b8bc7112a206442c875f0ea21d145b694f1221230f45ee4323a69a47ba170d575016e52dc5f88aff05c20bc45fc84090842110c2238445002e15bc05b8bc717ca22445c1802b28d60d2c2328ecb0afa161c2a5910913a6262c1c4822f064515be2238445002e205c3de8c5d0b061e7c1f4889c88cb2f745dc8ba90056230c55e88910d5206b459e896d141e2824232842b085a27f4261869511f617fcae2440985c252dcaba8d1105e22fe41e880b715fe22dc45c880b102e373c49c81a7038610241ae845ba7a24a941d4440997ba22dc4058be50d5202dc5e3889117722ea40158b8328d60d2c2b7896d141e116c21589fd0986540458886231a5a0382178cb0b1e16005c52d8eee85c355d4a5b8bf105c21cf478084090ff22f9417887190d522f723fcc0b70f7a202c16a8a59002e1b046d194a68e3355d41708b97080e2e0c2118719016e2f1c44a8aff00562af45f2877992da2c52204c779005602dc5e38b97112a2ea438c896d17722e0c2118aff157a51ac2038b3d17ba2c542048be48ef31a7c3bc8be50d520bc45ee47798f7a202c3bc88b48e7b2e5c1708b8308461c64aba80b7178e2254a5b946b0adf34445ee8b83175200ac55e88b9116e4efc52d880b17722f943548b3c85c355d4a5b829105c22c2c72b42e1aaea52dc05b8bf105c22f4c3e694b9113a068c78d86688a97204439d905285c355d4a5b82e11d9634442a389f10afa045a170cb972aea02dc5e3889517ba0b840218b6c8a8f3b2c4088d1116ba161c4f842e1972e101caba80b7178e22545fc8aff175252dc1488bf117ba1a843af856f13fa187c284854717ca1ef4405879f270e0b8442c4547912a27f430f8a0b0a9617fc21385170a8d15beaba80b7178e2254015834d12d9152e3508895157a27f451b8b150bfe188c30f8afd06b60d640a985170a32305c02787af0ffa1df22a3c8c308ca10941ca869485e3344440882d51d96236405086810483134c19141ad805604f20c6c24108560e220c1c46b035a11ca011c023004e09f2076ccbb179a2f6c46180ed17b6230c1338adb04320ee443d86470d1e060c5f0818d0f4a20dc5ef88a1080a54744d389a31302333493e8376831b1a3c2a388c3066e08641dc826715620bc40c6841100b626ec2a589a7149611c4797830b08662c622a5c219077221ec50c89811e6a41cc2db8cc685e354747db89a683072f6c461833704ce2b6c10c83b90c8e2f7c44d889f0f4a101418e40ed97b62f341338adb0c8e209c2b780ed17b60cdc5e6826715b608641dc887b0c8e2ac40c1884f0e7a292c24c854b14323edc36b818d082221b435386a505e22f74479837b119a2e8c06380c91ae617620c1c2190772099c43d86470f4a153c3d98bdf0ff2292c4658f491142101486981828ff3191c8008e4883072ac4a8e837521ba060c123894d11e515be5ed8bcd04ce2b6c32387f9135103b65ed8bcd04ce2b6c46180ed0c8e15bc413c9830ff33ba472487a511362f7a2b7cbcd043221ec3238e27080a227c5ef41fd982a514a076cab1066e0ee40fe89a91dd2269c4c08647043221ec0768e271e5e10146f98bde81db20dc2b7887b0432151c1a583b9066e2ac450c88cb130226347db86d720e609f4849837b1d56063435292411632083c0768b2283fb1a3c239818d03f91f1e7a48c2323251e4608d866f179a2f6c05b8bc1156200ac5d187c70c922ecc5ef85fd1eb227345b38adb16fa0cdc1d6834b04321e444d38a0b149637545ca87f91e5e1e943d98637113a00ec2158d948ff322940618765100e3d9461190928f8f2e8c015811b0cde2f345ed91ff213e41a45b38adb16fa0eac3c889a714961f1c3f28e9b1c0a4f1a3e3c33717be02dc9e98bd91e5e1e9444e85b1080a3c6c2358e051e9e4a223c8c34b16ce2f3410c8ab11432232c4c08e951d564204107466f99522e8c3379063169d19be05b8a2f1781193e1a5919c85f3345c06e8dc48287050c17c80168bff1444327861e8aeb2a2c57a8fb089b30894867447b9db22cfc47d43d3919a272a131c0a50715098613082631a9a0c7c3ee43b3805200942e041c1838210021d7c5b327fa1a4c6ba858f1bcd00be2fe83af06964ee4350919b0432274c4b4886f12d659e4261895313de288c623898713c212849128e89222600ba1a3d3ad14b50a5e4128827275e27c400b8f2b1f963ec494089730bf10a564f881df924613647d88b890bf1073e95085b882b717f42ee8c031fea4ad208ece810a090386053817d02ad037e66689af246d01f605b80e080c3146428882a51a4500b608e8b571eb204745ab861702b62fd4460806101be01f437c875b052a2eac01583d317aa073c5dd8ff7173209240168a810265073e08e8b5702b62fd4460806101be01f414a802b07a6276c04294731f6a2e12099c5fd061e0a5c5538a572562) (q (ReplayFast.packedGroup 6 0x4fa3bcc8f1193d1d6e34985dd0ada18da39ec6c31bfd1cce590835113a51c561ae8e0d18721afc35e83ef021e4e6c1d4439b82120d7482f85f909ae1c5482683a91e5604ec1cd81691e3d098e05482628e33181489844098d663b2c2048d108e0b1adc6a946e1811a592a1e9c3d30a351b6e3558705118a21142c988ee8adf202c2b788b68d2b0d44466468b9a4e3c52320caf11cf917be309828e8bcb3ec4161900682eb19940ba45cd8b1653f4342431d83861f8a048c091178d0a3e0b9828f063913663ac84d88b8f03641e745c590e205cc12687888b8708647a4459786ba1c9c3f084028b0b0c840e4858b002d148ea9883a880e70b0415d8909002e148c91480728287184c3af81428af303dc5904567885a2c422afc3fb0806105c344431b86ba0c6c18f8c5707f61f841d44015a2860052281c8b918ba27c222dc44306ba205c6e789390386116a228c32f046510f6228889685030d8caf3420d8f82134c7d885f883f7516c4ee4137805a2fc2071c73f0d66340407187c30419038e0fd821f096a1cfc359813725ee1844a5e8d010a064cbc13f80e301b623aa071c73f096a07ec2818d99099a10f414080e2841b04dc10692f6887b04dc25a873f0d66340444994710af2157a0fdc73f0d6612d46cc905503f61acc43b8137896a04dc21e8dc519522fc221ec43d1c7612d4a5e873f1b321c6c35987250976167c2fd86110c2636041068b8317722d542ee834b01e227dc4c98c4508424c2c4638b968a071cfc35985031a0110f639f86b31a0210f4281c7cd185a2fc221ec875087a04dc71d8567009a140c30883ce8a0712d439f86b31b8a140a2b3c137096a1cfc53a86131b8a2fc209bce3b096a52f439f8d990e364b8c3598d010b8a04dc25a87d110a603746f741378b8a38ec25a873f0d66340409b82f90fae01347fc41378b8a38ec39f84b50d66140c026813722722fc221ec73f0d6618bc25a94bd0e7e3664129871a864f1cfc35984d31f62044408784ab1f42125a191c7a10f3a53f42c290de843f1ae410f431d82e617442e984b101b601ba119c07b0879083e1918c2a826700345c1401596321a6a006c1330c22221400a800d079105ae46c813082672dd45c2809f170204cc02a88c3041d04ce7468ad502d602dc099820f801a2d0c65991ce82d72b4456a8c2d16ee2dd40068b4302d609246598e5a82d72e1c00a8b5b001a2d0c5b98da7281a3b9a099cc2d16e900565688cf116ea00545bb8ad5001a2d0c54c8e5b196609246378b72802b3a34678800d16862dd402a8cb315aa473a006c0150c2a469c4408b5b15aa1d6c8318b7b02662e14594800c82672e041938b7e801b005430a800d1fb22df48318b7b0d42469c5ad821911021d6c5c08c350e562dcc6ef8ec915a6113c3d289831136190462385c710e2179200acd29002a418c5bd4015970a04cc2cb809f17020f1c5ad833715aa0eac10c8733002a2dcc203831d0f4a0d0200acb75170a027c5c083c716b61ccc10c81330b2e32cc19b8ad5075600ac08d8a991fb22df4350801502d6514c4518a1d143e34d45bb8ce312b6292470285c104fa1f940698047108e41dc47387b311e105ae3998219066e127c250816b12a6269413e804711ca23a44628e89019a260c4c28c470eba23cc74581d90826240a0b5c4a1093e34d4508875d0f890056350873304320d3c1198f4912a634d46a180150dad04ce5ba859716f232cc5c2809f17020f1c5ad833715aa0eac015811b15322e1c446861704022dec10c87330b9a159c1e88e8902661044209816b06f6170c2da84a111de083c493895312b2274475f86230dce055a2e1cb75170a027c1e38ad50756165c5c3820116f61a2c353811b16f232cc30b802b17022d6c19b82190b9a159c09984050b861ccc2f794528d170eac5c383c716b62dd45c2809f15aa165c1008b7b0432159c0158a9919662de45c087330236185c19b85cd02661044209816b06f6101474485c3198a17bc74a86db0d4a1f122f7cb79170e22345ba8cb3170a027c5c0802b142a287466689af19c639743118f1702922ddc7528fb10bdd05ae744834f06de33142e08cdd205904ce5ad8b75170a027c1008b7b043200ac7448b870b8622345c0816b06ea0d3c3458e5d28321be435d87491d9a04cc2698b768d171ccc10c8a7914ee28648468fb713a23a543d982bc8acf2dd42cb8cb3078e2d6c56a83ab170a00ac4be8ccd0acd17365b98da71dca3dc22cbc3c715aa165a2e1cb8116fe0bcc9e94597805602dc1248b871fee2dca2b3cb79114a027c5c08e5d130634743a48c470df2099c446811b0ace2dd4100861716f62bcc7a4813316fe08bc84b8b768acf2de4452809f170230b472e44958c261b82231c8910ef1102639d85c287c72fc4a5b9575016e2f1c1708597080a0c8c5cb82b7113652e495587a507aa286c8848be5033610241d083e31d9607240468681089a109e2be81178a8e045a1d0c59f0741102605b8bc71a220f8c9df850e87c72f4c5ee8ec916da53c41a68895157a2ee41fc896d13620f8c58a842708110f8e44a896d146e1fec437899d157a1a2c9dc85e101ce2b8c5aa85cd07c618743c1440997a622541fc89b329e20d344b6886f157a2c5457e854b08c6086c16f42b786462e5c05b8bc7080a191c15b8c2f059a0bac17784091a22) (ReplayFast.packedGroup 6 0x22ac53c8e21123e106ca4181e10a86172c1d941e18fde150a0e5c3af04920cac0f081690636097c162833306ba40640268479039621dc2208f21002e15fc28084891b3e2a4a18dc43f063511e63c386c1075e0b1480c804d06564ff43f2824903c205a4199809f012200ac12f81cb084211042218f21002e01945a2857f115e140453c8a7f0932367c71088e1114210144a08d0883970d740e583a883c33b5c88041cb84920c6c1d782c5203201340b4832b013e0d744ca855f2aae0ff43ca935910ee02fc2f584a7083a53f20b4c2c504920cac048835d18721aec76b8479012e01945a2867f111a406c9fe81690fca072c073803d1a9e21945ce41cb858a0d7461c86bb04920cac76b8479012e19fc80d8169075e0ea438f8a9307e24d642ae8561264d05a61ae92d30e4227d42668169017e0ff40e5841703c111e635d82c5088210fc3da42c58e920b121f8cf6d0ac90fa69ac8abb20fd0b161f486c10d8621c41d7824906ba2734549864712e20fc4a98847907fa105c162447981ce0cac9fe8249012210842218065168a2c3c22a8b9c858b2a4c12486690aba30a420283af07d221c436186c10666027c4e6897107e2039c6cf8647009a0cac9fe869f0e560244015835d0abe11e43ca887f116e13fc0328b4509760b144d38a0b09c23424573830f0bc10b1604f8e21123e399c20d964d058a1c221f8ca9306ba03140cb8abf185219a41f583f118d20ea43cf831b04bd0fa604f8333075e1cac124832b01220d7443b8ed7091e491c1d583c510fe4ff45498cbf0c8e13542108441087e110c00b8065168a22344558a7914ee29ec53e8a7f1c4235844e88ee91d7e106c3118ae70bba13041f485439bba2e9a26ac35d075249a412f8abf058227a2247c24906563b5c04f80bf091e12242a18479078a21fc9bc92e909fe2a4c04584d48a8709241958ed7017e11044e692e888f30ebc124835d0abe290c160825e87d300ac1d984b90fde15a4210888d0eca05242a1829d07d211e430f864711421e945c74543a00e2aec20044799cce00ac1d9847909732d945728b6088f30cdc8a88e2f0a8614744e789c900160544588823712790ece5af8ba1173a08645514333849234ea195c3af04920cac199875509710cce19988fd01750cce1fa832b8bb6027c1d78249012200ac2ac832b019e030ca0380bb00ca2d142d481e3246619242b988a714f229dc53d8a7f1c42399c4b689d11dd223841d98ddd0c46187c057833315b6352c2b8847d08f10cce5e78b652a1e0ee439883331d161fe22d4c559065602ec30583af04923ec46328e0d27a21b14343868509162ffc2be93648657182c2ac809f075e092419585a91c1a22643608c65021e362c26785cd011211040b48aaa8b9b004c8cc86848b53027c2f28fb105861cf4ac68ae1063613ac418432b8f962aec116866b10e23ec42d482c305023cf4ac68b1b073e133c2fb85cd065519ae55d8abf06ba383444c80838d821e3c0418400875f00b40079023049213ac54983ae89d72a4c05d43c3967e1eea1d7c02b06ba0244032888d013e2d14061866b07863b1478e87570bf618d433f957d14fa29fc75f88e1075e2a845d38ba517462e747ac803d168e039c6398e13045e37e21d7ca7d1d7e29dc4e88a791ac238842fd90bf0122223432486230c3e16e434981490a1212642c78f59028e0ebc275858c8787027c5a2802b012201941e18ba115422e9c5d28ba304ae1cb479f8df91e96094453c8a7714f60cd450c89d1146a3ba4139ca4504e50f0e0328091013e030c5a2888d0ae6229c53c8a7d1c423afc6ee80650c920f0c7ac80ff0ec2334c2fd869715ce3fec5728b4c90c300b404f80c3168a0d7404885b3111a406c3a4855927fa21841e1938301ce00f46a7886594a2473a430c02d013e030c02685cb8c9216cc9fe802b154e29e453e8e211ac23afc2dc8499075d15663a485cb0ab115ce016809f01862f6432491cf169e38f41afc649239e2d3c016809f17b62f349e98fec86030d340a9896d23150756556872d1aad06061388091146a2744a03809f0186033c0ea805110f638e43bd87a90f0a1eac314861f030223bc493835f060218043468b4d1eb2543c49f8b6486bf1cc41af43019cf2130c87182a90602055c60f8e4b21890756a03809f0186033c4e9834d06960d3c1a884e9001a02ec413957d14f235840ea85fb007a17742608733119210c4197891508d60eec07d41d5819e501c4e9834b001a0d3427480bb013e209cabe8a791cce0d3c51a80c303aa003406783ab0772221c39595d10e1615cc07f830116ca32045b441d5819e09c4a0389d3069600341a684e90176209c04f957d14f2399c1a781d508d6006c218873314c22a941ed8ba08eeb074c219846c8bb30094013837483ab0cbc19b873314c203fc5b241c1813e030c067827106ba22843d281c1053a1df45f18bd927924ddc5b441c183820fea00dc0bb04e20d742ec8c2f0cca05d420a8e3f113a1b14173840103aa006a2ecc09f20560d7444d8fb91e52176205dc09f0175025604a87748bb3184461685d910bb0a6c57b86c51c7d214e63083ad08e61ce42088d06904f01945f947f98a321444691428f985e0a3a3f0c20b1bad1f463f692ae831743d434b88ef03161f0620983788f6710149ac84730a7a0764477478989da)))))) (q (q (q (q (ReplayFast.packedGroup 6 0x65c0f0824907e23864200878b02d21d9c0ee831b002615a42108f99034205e43d28091014602fc0ea886b04f601165d88b650e220eb411c8b4d1886185c4c7813f1a3a0114727427b90d6236c54a8b5f16c231442fe83ad1a6a33ba0eac1d5038107765d18bb30f223cb45a741d586961a84015896b235228546488031288507060158ba125e22ab45d88bcd16ca0eb42fe8c43180e2cf46778991141633544d8815a82d3092400d84211f320244015800d00ca22344568b451156070453b81d502d22fbc1a588bf1cc605ea0ead12b09b504b655f8a93032e2aec04f801b10ea07543c583ff064208a414081dd0116162c2c4812c83bb1e2c01e8249106209ec0ee4281807a092404881d5157e2a4c0cb8abb0f160ffc1148065111a10843f2836508ea0d2432381790f86006c1e88281116209bc53c8a7714fa26346b08ebf1fb22744311802b2c7a2b9c7a981e9218a0ca2140c249013e006c14042299042004a0eac36508ea0d2455f803d01da2aec041809f0492006c0ea8229050222dc45a83f31e76004a140cb4502f508a60ea8365003603b455d803d1526003c55f819703c2020c04f82490e5212343d182c107e622dc5a281c083ab0d9400d80ed157600f4549800f157e065c0f080831c0a4ea40ea41e186aa4f841ff41d586ca132c04f803d0f8641a41d5824901220194446801b001a0d2443a8abf02f21e9430585f5168a075470880e708763b0a0eec8751819020e439808283ab0194048888d001a00ac7088a7914ee29ec53f8a191c4226344e88ee911c2150c0ea8aa117422e8c1d6818d0e5a1d740f08b1910890756710854313022864048888d005625b40ea8bcd1562106c65791ff16cd0756048888d00561ab40ea86a1154a10bc6ac83ad1ce2188c93580ab0dfa1b6a0e0c475001a07041a5817a838313340b4417b81220194446800d12ea38449fe963d14f2388448f898d1ac2106ca41840d2422178485b8af882d34914390412d8be217e43078dac81db03b455d8abf1d4a065c54940ed807a09241618ae1113502ee15d83fb07fe21cc1b294d3183612340964095a0f61782009c447088a004a036c09f005900f6594802c803705a400d803d1896196c016403d803609c4016401b805a006c221803d1f0e05a459480ba807b006c221816906ba00f4076806d116e10746178b290b160c7420a949d002501b60b480ed02e600f400d806d012a110c1ae8b1b1a26065c34483a9062e097c61c82c681db00f40b4835d02ea00b204ac1a3083d00f600d802d088605a445b841d09d62ca438b88251b9e24e479593d0803705a41ae802d01da38fc0e0801b012a1af49bb803d02f607748778229114210041fe82e724c508a6016816901da08a420a828e845318440b441dd82d20d743a18e3e82f705cc30a89b8807b00b40b486650c8e027c0e0801b012a030c1ae80ed1c7e1af45a2809100ca22345538a7713a2188c0a482c503ba00f41e295a701b218540a0403d805a027c5a281c102d2006c04a80c304523aec61782cd0c8e019404883d102f6330c01e4229805a05a41ae80ed1c7e006c35e81c1012a05cc303822882f700b404f8b45038205a400d809501864ddc0bd835d01da38fc35e81730bf6180475d8229821e32342fa93d1220505ee5a0850516a24f4c5a6403d911a2a9c53e89b30c3e188c75f8a79123e00f4a4186970d2605ec80f853f124e23ba00dc02d01da07040b4835d013e4ddc3088229051e006c20a87cb05760bd46f18344838300b40b4835d01da38fc359818f158618443aa849281db00b40b4835d02ea03b462f859f01c6071a076c169005a0704ab586bf012a03b404f874920623c8c21f8f750b2e54620e0c16926ee0702116c2811ec24d1c11641c181da00b45a280650122223404f833303820e5c19142818d860a020e0ca7b1dd229dc51a816906ba05d445081c10f961b0c1168280872f0d7420b83eb0d120ea2199d4192af90c8e07683230d863a947b08280864700b400d81688383501c0b4835d02ea027c4508f2903810b2636182c30f420a043e5822c81db00b45a2809f01220194446835d045e096410181ff04960b2418d832b28320c8c53b8a7b0f4a2aec4e88ee91e7a3a941cf83970292188c31485090f461f940768b8d2a22342a076c0ed16cd0cae18d802d013e019444680c32afa46c4a058a7b1cd23ba47cd431b805a027c56d8d0b179a1cc45b242c982d20d74016820310ee167c12c8175038d081e028861e8403163400b41cb94f229f46b08ebf0bc235d20b4c02d065605a404f80c3075e09241ae81cb296648cc31a82c9013e0ebc10041cb865605a40e5809f0186033c1d78249012200ac3248207017601945a288a70ae60ccc08d831b10065a32199ca7d1d7e1924032802b27fa2b9c18dcae507b50b160458089028d081e0b4832b04920d7410382c50593110c45b841d063a373a162c86100c9081e1248f828397033c124809f075e02441ae8ba7051614142a1864927fa330c06881db13c227ac8e789af124a2d143118129088602ec0f2814901ce3cac02b416984920cac04f83af01220ccc16281690396406418d88b700ca2d141648ba70a0a081c5db42c9809a0b245508ba3076629e472842c98c92172c3f782c886370ebc661804d27fa092404f80910842110c0328b45111a) (ReplayFast.packedGroup 6 0x4b607680410d8e04b40168001013e030c919412d82ee03b412480910182000404180410d8e006c006802d0636027c061816903663aec32485fd080a4d640ee853d19b604b20bbc0ed04920244060802b0002020c0208cc90d8e006c067800d00ca10bc95d88ab252229e4195898d1ac20e0c46e40ed80da33c407641698182020c000801b001a2edc28284c9005a209c6d284211f3103b600080c301da020c0208cc90036033c0068adb02ee0d2c43d8cf302d22daa0bbc08300822b6c00080c301da332400d80c1001a05dc5db8b6b0a0a39dc30080f1187628a20bbc02d00020104076801b001a07cc54a8b690b661b1c06782710122388c11440ed8082020c0008bd900da030c5ed8cf1237d01060418041104e03b403681770082209c0c0802c80bb18443aa805c830303040418001003600346d284211cde3e645e792f1075a1e4c6788b6482ef010441380c101060004067801b001a00ac0768177005a36942108181280e2ab45d892f1075a2cf20c0c02d00363c0a0bbc06d0106010441380ed0182000400d800d174a2e845d3802d1b4a1084722834b075a1e4c5af40ed8cde2f32020c0830036030400080cf001a2294217802d013e09c44558a791c4226346b080ed081a23740bb8975008221547a2417780360d2c00640ed8182020c00080cf00360034217802d013e22ac53f88e114f2399c4c682711f320244061834b2326376436f83ad01da2ecc5d88bb502ee063411f86a91abe0bf45a48f85247e076c074840508221fe458c8fd127322a22076c01b001a00b40608001019e10bc04f88ab14ee27441388f9901220f4407686470302030404181c7179906061e8801b001a0004067802d04e2024404180c1085e027c4558a7713a23e6407686470696030c0c081d5038e2f3a0eac7b7027906063d2800104e202440608083019e006c006842f013e22ac53f88e114ee274453c898d1f320f446ec925f01da1b7c32388a1080a071c0c040c180da3c7400d81d5018233841e488c3051503060f080011e3a020c0ea80cf00360034060806524322e2c6ac40c183c241b400080c31e3a00b4138809101060c6c0ea86070b3e033c00d800d018233841e4828b047246fc5ec42398b6618e454a8b690f4e08a61a583b683c341b40008f1d005a020c067801b001a2f3c5e892f116ca2f3457580c12105075678e801b1fca00b4145800101863c7483688ed0516230c78e801b01060004067802b049241b418d828b0c16030ca03800d03aa1e440d98885080a4d641d5853d069633cc4b4886f152a2da45b28c4718a628e44c391ed0f4e1d746658f411f4611f43e241d584920244041906d00560004a03801b001a251c03241c180360034000802b0106501c0678065168a0d2c4e98a77121d06864e8819d8ff2187a0b4c7a716d1044e1a58ca281db187c0288044810730b4076802d022623f41378169001e39144c48e25113e226c1d584050f4a00b404f824900560004067801b001a020c048864908aa1c44444819d169a0d2c351886f2cf2261c3688376833b0244324871111122d341a586a32a0225a4b3c8c4718b21b5a0b4c01b1fb20f247f9411381da00b404f94c300360034032800101860924048802b019e0f4421788a914f238842a18649008903b600080cf00360034016809f296605a40328d5902263c7407641138186044c9194169800200b404f80c32966006c0b4923302f7418c1e492a882d3006c006802d11fa2e74137834b00022e9401580cf1c8a38945d08f450d46025201ec3550f450006000802c80274bfc07e4001802605ec5a2803d04920244009817b00ca223400d81690002027c44e819d1c22229c35d87e507d10676124801b001a0f4453c8e210a860244015804482f738141148f4f1171004e00981698c8e2a4a08cc09114a20034032888d1aca29e46b0898d11ba1924076cf591e89004e01e8013001e2a4a009c0ed0002027c01e824900360034009811903ba3f54607411981da00f4124809f012200ac00d800d07a201942178f99008b22341a583ad1aca35644a38e7114f229dc36f81ef13022744311861f015606bc24088cd125603843e08156802703b401e82490002006c44e85b1080a14f404f8045001a0d2c0208d3b00262e8408c8b5e80831be4048802b00ca05ec4468e6314ee3842009c09f008a00341a586f9012200ac69d831b002601940bd888d09721fbc3558cf280270114006834b00262ab45d88b652a1e0eb42fe82392a0229c40668421085a10ac74d804109862c841c99150802700343508013025b0d2c1d6811916c217f4ad795010efe262c4d289ef1492063492f8ca511f631846448e9e82331a8472c882a81db00f4000809f00362274202808391860116145958e802700a401395e2800303b404f803d0492006c55d8abf01062a4c096887707e23ec42108f99118600f4549800f0f86027c0768abb157e020c323819d0036065c0f08249025a0fc470c88771f6210043c581690ece0c6c009856902be10847cc81a102f21e94048802b0eca00340ee828108ea046400081c103aa1a841ab896d12d246a44fe82fb0c46187c0a8854108150006435804504f6000446d8b5f16c217f41d68cf719dd011643580448503006c006803d013e2a4c32380ed15762afc041812d10ee3ec43e1800f033a)) (q (ReplayFast.packedGroup 6 0xc6c09a85fd01060472032c0b700ba010c69d801a80bb00040218ee5001a01b404380651e3a02146168423075a338483683c90516230c02e8bcd1eee2d9a02ec043001a0214305859f00ba3c7467083c90e1e02240cc806d0516230c8368d03075a00040438065016e024444a8ee5080e3f8c5b286a1012e039c67e84ed042e031c68d8378812f1a848e640859e3a019402e860b00862204746906d110a1cac1e48083816e024401680410f4a010c00683ad0002021c44a8ee500da42f44618791080e3f8c54a8b5f16ca1a848d480ed13a60c4424f89991496262c5118deb189d01960158cf10c16220402e802b1c6e02dc021800d00da000404387490eaa51fc2118ce1023e0f2452d86831046113c52788b71b46486ca53405d808600040438065168a020c0d5805d0e921d540ac8e2880bb340c02e408380ba1d84681405d808600045a2806d010e00ac0d591ff1d1a01740fd83f52cf501760368001105e00ac0218065010e223c6d38b451dca18b453f88e108ba1fbc35092be80870004043805d008616cc01580850c1603fc0d580430b66020c02a802d00ba01b4000906d1d66242a042c04300da16cc04180550122017484f8e2b278227ac4c38001010e0d3430580ff20da330c132408380ba010c2d9855880fb024405b882680870174021807d0ab22e8a03ec05d00fa027c03e80830086000404388c30cde101c8158b4f03b60eec678951d1a8e339203ec043000201945a2807d2a5e40ac0368001283a269c4c08cf1009a147c672407d80ba01b4042807c8107010c02e806d05162f6c5d3807da6ee114a021c07d005a01740c78cf1008600040438065168a06ac71480831c45010e02e8cf10df20c6c2cf8607070201b400080b7012238dc8158eb3110a047c4f88cc3166619f445b8cbf0c8e199486f8bd702c60ea442e80e70baa126404b88c30085025e0368001010e2dac5e88e292319010e37c940700da030c6618001010e22540218b4113fe2d9471181db0f4e3e7450a8a1f18fa261c0da840f0181010e37c9407112a0d3404b8043080e138204bc9a7134a25b44e8820680fb01740368001174e52cc30580ff1b0e22043aa8eb301864ffa02ec9cd00fa025c02e8ced00da0154048800111861fa203ec05d27fa0004043809700aa024444a834d005601f403281b31da205dc3248a7914fa072c4b68ebf0dbe1a845868d7480fb017404b8ced0002021c02a8091112a01f432480eb239e04c45a040eb805a00040438055012201b43f4866f1a763694210834d005632c4428813d134901f602a8091000201b43f48cc3010e0d340158b9d17462d1c5af840701d641244d389a51c4204f403e885e812f1d2404b8091016e00b4138831924ee05a20d9cb47080e060204bc61b0e920004043834d00ba00ac036901b27fa06cc3238649150229443268ba729662a845a3840703b6023c0c088270566025c44d8b5f2a3e030c5d287a5066e269c5268da113023aac58c41b380ba406c9fe874900da000404381b3174e52cc5a3840703b6060434b882714260accb4241b3a03601749fe8001010e1d24015806d19da330c3f481c1118606ca0e0c34d1692034420390a2836700049fe806d0fd20004043834d0056330c0f4889500da101c8e791c516820cdc0d989a713fa282c52e8cb11ae2188c95a8827084a0f6404b8b1916a21eac10a89328367101c1a6802b1c4226042dc82651f520dda02ed37700b906064478429207905de0008087111e2d3ca97964e80bb40ac02e416b982e18a202ec16b19860134616806d0002021c1a68407030202dc0488177112a017454a8b6716822dac5b28e2303b6180404788c30d420fe44b68a0f03ae3afc4d384c321ea1f520c0c06d0002021c0328b451da240ec52e417782d6330c0268c2d00da000404380b70122225402e813101d62f6c0218bd082632d3c0218b4c81d7230c0008087080e076c3008131011e233c0eb89a71356232c4c08d611d7e339465285dd063643d426085e101d6339c5848b5282d70134616806d0002021c5a48b61176e101c09889a700ba26045698bb082d300040438065168a06ac71191651c5104c64619048825b02dc048411d8c920004043800d06a6225407689fd1416187c31186930d2e04745ca853f02a6492435089692cf2314c24f81d1081503b64c6896d0d42285a067c1d90b9d03063be83f70ef5027e1a38297052a22ea04dc0010135020e89087ef207636da03dc6a903b6180446184072092023c4d389a9135635847338ee91d7e4e2468285e121ea299a020c0010681006e000816a801f07e4171400180da003c5a280c10106000400d8fab0842230c7cc400f81da04b4016800f0082400403d4041800205dc016809f018603b4124809100821b1c041835f17b101ee076802d013e05a4015800101060104664801b019e0034396813100f600a43714131800205dc09680ed04920244060801b1d7a2ed203dc001005a027c06180ed049205a404880c10056020c0208cc90d8e006c067800d07a207046d28131084215a40d993590a7a0d2c396921f12da46a44e9896908ee28dc5258a2305f632046828c1f1e8246e44b289c311a601ec47b84c501ee05340e9890682ef03b412480910056010436380830002033c00d800d15422e945d1802d013e030c5d382570451) (ReplayFast.packedGroup 6 0xf163388090878714c404843b78a5202421d9c5ad01210ebe2d3809082b7168404840358c92056a012c02500690b3e1678534875b1cb43df439f8d22567a0c4c7ef192d008e0118c7a818322440604003800606221cbc77f2a010e4e3068d6a8707230481e43678db21b52014c029198d02f643a80bc86c70d9c7b9435f911a0f0a1abc88d08f503e607c8578820700dc08143538b462f5a1a2c75318210d064608774867b15147794333804a1f120aec16302b904be438812e865705cc4024329911a3b62191c8c11db10c7646092d8863700a424e4027804e339a18cc02919890c460148c9a813719ec04d42fd86ba1c9a17dc8130b310bd643e8e8885d70c7c27742e790262952171c74d0fb50b8644887fa858f1cfc44942c590f61d72155c3c10555081e4318206856f167c38c4073858601ca0bac36302e90ace25591968557042457a8fb105550a5e025874d052d0a3699b856b05190aae1299383074e21cc0b184d7275216142fc42998c8a024214bc25306c23c4c14c91751e610a563a3825327c63524439833c8527162486f883306420ea2146c10907820e92145d499026a020c0a0810b1e7e222cad48c8084e321cc35f825b0d7a09c2141c1350106056439881ca8503223c45541a99dca06cc27481350266223c77384071ab239c453b8a7f132e23840c383dd1abe11ac05582cf03d606a213dcf15184d09c608783a88257101ca764001800204aa137c00105c1099e00083e284cb000423242578002171a124c0010a9508e600082b6838b00040e24229800253c20fdc0010cb907ce000891a83d300046dd404f8002013a0f0c00112c50776000910883af000427b41d5800252b20e5c0010dd1071e00094b6838300049a241b5800255d20d9c00128d5063e0009168830f0004a444185800251720bdc00122c10496000812482ef0004577416b800236ba0b4c001079d05660008b6c828b000455e414180022f9209ac00117d504c60008bb8823f00045fc411d80022ea208cc00116a9042e0008bd281ff00043b140ed80022fea075ced914ae23ea061ca57095902de2f080ad218a25bc4d986228137133c31940978002298a043c4cf099627c41ef4075800217ec03a8aee810b00045f887bd113a4aac3de856f101602dc0d1841905d60b9422593250d82368c99d408380022f7203ec6a50d4e0c1203ac3c10ebe012c0a2406d9432359a032c0011cd9017635b84890de901561a887f880870a0c146863a80830d941f3403b8f3a01cc3cd402d911a18a200dc001157a2e5c5f28155029e1fe2006c3532396231a000c02d0002046c03a4001805a01b402e8001010e010c6e3800d0846006c6788c94805b010c00683ad0002021c203802d130217644c6842300363b947438fcf007601545a7823f0ec23544655403b80361d2c00080870086003421183ad005a26347e7822f1ac23b9402088810bf6177425d87250dca13c2016c06d00ba000404380430076209c05b8dc71186024400683ad080e108c00d8ee5008226644d389fd07ba44146b88d5f1ba211ac19a832f11b201d46e982d50fca00b423f8e252ca22a4457e84e505562c64325816b18c212f42bb402d8076209c0008087080e02dc048806d00ba010c6e388c3005a23646e982d50fca003421189a7220a01d41d6846b065e01044cc839902aa35c4772806500aa2d34548845d10f61a8439689d3144635fa03ac05d169201567ac801a8077010c0068001010e108c02088c11f82017401d80430002006c0208f59021500ee01d8043001a0eb443d8001010e101c4c089ad0426108c4c68ee51996098c90885d91182006c133805d03023e2c53b8a7f11c2357c02a80830b66328c352901080ab010c00683ad0002021c211806d1182101c7c58a7f11c211ac1928dd1039a26042ec803b10f626b410d898d24be3b9490890d3030214146af8b19045e40cc073820b1996031c452801b00ba0f1c0a082930bf618543a58dc100aa046201dc03b0086003400d805d176213247ac8b4c80772304021800d0002021c7c58a79008600341d680011dca2634908822f130200ec4608087080e108c00d805d00823e2c0858a7f00fa23848ef403b8086003403688c1075a000404384070846006c133805d1dca01040c08f8b030a141453c8a7714fe1b7c07c80f71ce226044cb88e1045e434c1ee802d08d607ac192807d010600ec2fd8b0100e900ee6b0803a81073e2c53f88e1075a101c8698a791ac2061407b80f908464ff401d407d8eae000404383c705fa0a4c015820b135901060008087112a223c03e401b803605a400d8df7013500ee65583cc8037006c61680408037006c036805d0002021c0218dc720a22d9c46190370cde5a4a00dc02d0106010c00686f90002021c05b8091112a01b402e8dc700823b94032801b11b2293c6e98405034e0b543f283ad1fc62d847118b65152a1a8404b89d3062203dc511823f00762c8492c408380860004043806d00ba230c6e3404180ba0004021800d010e00ac04d80b701222254016804100ca061c09a80830bfa2b7a041c0410056026c0418084808300b4021817b0056026c05b805d008601b400080410ece3102042c0b701220174021800d00da2e8c32481dc81070004043802b013602dc048889500ba010c03686f9005a006c0328765030e))) (q (q (ReplayFast.packedGroup 6 0x4d64450817502fe04449e885f28007209c21888af14ee2744120820714fe238453c814111161a8c14a811905ee005c10384e90282051433c810500060eac1dc83a702b2092c754814680ab209c1338431115e29dc4e8820714fe238453e8ebf14f213a408e888b0d460514045810f02320bec00183ab077205643098143082e0ba4450400393021a8c0018d5f11aa24b402a81ba85f7209c14acfb50265043e03c8267028a046c0ed8fad0d2e163c2fd81770b3a1de42679359114205d4087817fac7a11b40bf8622821f167c70685f5021e122c7c684fd009909064138431115e29dc4e88a790282222c36381450c9a2354114892d0c9a1a8c0dd8ea300ab01544b641bb80ee18a496b896c8247025c3638137005a00bc41382670282222c3d787ad0d4605143d281230a2e229c53c8a77130228d43c281bb0c8e193445088d511ee1014114891112ca0ab4002834f03ce0ddc1be83bb01a906ee0a085171116229c53b89d10c3d048e04b802f104e099c09b814111161ebc3d687a7028a1e9409180831e7e29dc53f89d111c206ec0e48a8904821de20e4c1d903a6341a0ddc1450c8e193445088f711e210144bd8b110866074c1a0846f07720ce2091c6c7026e00bc41382670282222c1aa87af0f5a1e9c3d281bb0392076414a84330246277c413859515110a560ec882704ce22bc53b8a7d13a23afc34c8241872a052c31141c98f4a06ec0a288f1162210cc4578a7d1d7e30820ddc1450c8e193445088f1080a2c440d3843303a6326445781bb1bf9025e3638137005e209c133814111160d543d787ad0f4e05143d287e50ffe0004400876b012e072412086250c8e193445588a111e229fc20281bb162223841a0424184ce274453b927483931dac413880104ce222c0a28433181223bc32681d90c4a27445048a770cb21a6204bc1410ed600bc413880100021ffc3f286c7026e099c44583550f5e1eb43d38145012e10cc60481bb12ee23bc32681d9082605f430f89fd140226044708e5318f1025e41382670f4a22ac53b8a7f13a223840a2809703770eac0d983b9052a056204bcd5f11e22c4404b834081434e9c7064097a2b2187a016c02f104e025c017882708520f4409b814111161ebc3d2899713a200b43b980a10c4611fc20383dc8143191c30e88a1080a0f82016c02f104e05140a087ad0f5e00b451a89d107a2222c35187850c520f5c050402d93a21ffc400876b037619344788b1102a600b20ddc88b0ffe20043b5862502a6053c68340a1904e13a4214888b0d461b1c114834d0142265c1ee80a98eda4afa050c82709d2025e53b8d32805f1b1c1aa81370f4a00bc08e8c2b0472226a017c141025a2244363813706aa1e942d98185005e17ec08f81d505220bc458580a9116a22dc16a8a5b01420c4c12088590ebe025a054cb0b05e20a4440c881114b6005c04b88b90906041c02581bb1f62226c44e813f03462792017c12d0c921b1c0c2814111220d543d787ad0d46051401787e51032204440b80a90106005c098867d05220bc445c813309d23b9421089d32cf221bc4b68a230d9e127c4ce89fd1a963d045828c1709ea26fa017c12d0c921b1c0c285b30f5e1eb435181450f4a00bc09882911c0a22dc16a826f09d2113423b93a51412416a017c12d0c921b1c0c288910f5e1eb435181450f4a176c45b88b505aa023400b857d10ae1cac0e480830ebe056401782fb026611dc22184e8815304b432485fd0d8e06140a0889106aa1ebc3d686a3028a1f9440c8811102e020c00b81a7015227bc511847b0bba02dc652815909821cbc584870a815304b40a08891028a33544e889d308ee16f42dc8623069213a405482bd0292078c3f1447b8d8e0d5440c8817002e04b432485fd030a16cc0a088910f5e1a8c0a289ef141202dc23d86cf0b7259e44f08349135e187c311814908fe1f8c13781e3219a1fe223fc4e906b2006a23dc811010604b42fe89ef0bba13042f08ca51446206440b80170fca19242d986a3028a1c2c1178af902664ecc13791cf02310bee096864914461ebc98d8a0913de0514133875a83933b2c688808d03920bec00b44779122274423b85190c3d11e6260849f165911de4e889d30c460d6460b41df93e220941a381de86ab050409a87a7021503be07780bf074909ae1a391a311764b9c135801681271cfc359809284bb0d5412e879d0f4600743e4858307e111962698e0917d10836073820c888b192c222445d8e7e1acc2698de5204911562a281d30d1e2c4430f89c916b10ad60968e370b3a18144f8828f11761f2c52d8fcd056a0fc4360879c8523140c1488a5a88a73ec42f28f5b1e79112e37786f50eb22a0a222c64d18c10b3e44888e3144e288c7338d3513a228d452586d70ef6320483b8847163e079c167443b826613a40ee900e883f0d34b53441b8d7e09643174419911a1e62207c87d1a5d0eb643c83ac80070d3c0014103a136040a01dc73d0075103644885fe825f1af4097440b8c3619a200cc61b00310fde30d8ed687eb186c29c43f38c3614da1f8c61b0a650fae30d853a87d3186c33f40918c8602421f3c63d01210f8e31f809082df05bc048416582ca02421efc661012105860b0809082cf059c048416d82da02421edc63101210f6632d8090879f197c04843c98cea02421e3c52f0121) (ReplayFast.packedGroup 6 0x5040a287a5069a0d2c8e284e9026609044eb826f026a0c4c413834106aa0d8c53c8d610bba15b42ca43638646295c32c435586960d441a684e902660c4c41380c3026221ac349831d0c8e22849ac83551ac229e445380010d661f3a1aac351069e0d2c0a285dd0bc203ec48a88c90982020c2598672818704c44358a0b140e35846668d252562030a1a0c5490a9e15343498d211e2d09be3d587a911dd09061a58133069a13a41338131238a0d441a7886b000605040a288c50482104416b87ab026a09bc41383138a06116c93c426f84de268c189843303a611ba189c91301f63024821904e84df333469280ea84830d441a781370262219c43581450f4a09bc0968241055a15242a7908f060f348434942ad80b629043dc426f90ce21ac32487f90c3e27f47108d611f7616e2120c131104e226c70d81b18c8e103a061c86b0262030c2f04185914204da054ce6f026d00be2fd81d522ba05da014c86b17ee229a001c1b1015213a400185b3028200bc413888b0d8e0d543d787ad0d46051413782ad06960d3c1a8813300e229e453b8a7f1c4226046b08e67146a2384014836f06e20dac06980d106660d04235846d11aa23dc47783190232302448c8965211a03ec645872b209e1e1409885190a2a11f412081c90106434c69f40298d8e06142d981450052192432a83190b7e047c0ea83af028e15d40418a1102b100a636381850b6639cc2de85c10232047c36980290aea0ee40ac42e98bf6417c08f42ad904e05040e082e9086610c421085b304de0d244458145069e0d44183811f02124cdc82683a902b20eac117821906261ffc4538a7914ee38844c08a35055a0ce636381850caa034c01485c08627086408d86c7030a23ec02788e5093e011c0e1931501050c1e2198431060e23ec477911319aa2824866430791161ffc4538a7914ee388451a9113055b23dc4778965118a0ab428a8c7685d310cc21885b304de1b1c0c2888b028a04640ea80d1069e0d448e78b1d0caa2c4418c87ff1ab616fa0d8c02f0362000c413814101061b1c0c2827184ce3f120d8c6c70152000c0c285b3028200bc413888b06aa1a8c37c827105d206c40ea814710e21d142698fb308ca1f940e092be8363192441385b311161ebc0a281b113c2335466689af1412187c3b5851704de22bc21886368363192441386c7030a222c3d787ad0d4605142de896d13fa188c0be88d5125a06c217dc74508ca034408c41b1911625b44fe8a790c3e188c3b580a702ae06c445842e98c92209c36381850b66222c3d786a3028a04c408f8a0f012a25b44e9896b10de59e44fe8a7913de2784369861f0c4602dc2de876b0ee638d40d7817d116224bc18384e484e31b1c00181850b660504017882711161ebc3d686a3028a09c408f896d141629e41378ed9219a19dc4534271815213a4017827108420ebc02a81c084e31b1c1aa80030b6600bc413814104e229e4137807084e30ebc0a38e211302040c08c80d10d8e06141dd8e7b0da616fa120c3af073604ec21f881504e24b4a0a3c5b303aa040e3a281028273046465380e71c0102a60a086c7026e0d540178003069a02a409c413b87920f1400b40a981521b1c0c285b3104e222c3d787ad0d4605140a3813b0ffe20041208131023e25b41fc899919c626c488985e111e210dc58881af07c90906214818112fa333413382808277051c05488270f5e1eb43d282410852209c445813b0c8e0ba44be818085d33304707413b9116070c08c8e7313c2330409d42af87560ef4826811884831b1c0c285b3104e222c35181450262047c157896d07f24afc51b8ce318ee444c2b88436828f209c214876d104e222c351814683871d1423241818b6609bc77a8ad302320aac0ac417fa13604620a3c6c7030a4afa054c6c7030a209c44586a3026610d405485b3111604ae099843507a209bc0958f9e82731b1c0a086a3005e000c0c2834d027104ee76983dc8273050441383d10b66222c137900906c500b62ba811880071b1c09b811d005e0d543d2800302b60f64450802d027204ec2eb85d3028e0f9c04881c3126d04ee41384e90852099c0a080831b2629dc4cb840502b606ec0ca85d102760f8c2c186050bf6209c21481410106364c53f88e1011a20cc309811903b63c242378a33077e0c942c781590ebe216a09dc405111605240c34139904e0f64450815b0282222c0bf81bb032a17440cf80c7104e13a4214840504ce1b1c4558a791302060409c813b04523be40d581230e8e36aa0c0c405030204620ddc3e729aa02420cad075183255041f1417f904e0f64450840502b6099c0a085d70ba6051c1ec815b012205242748429111601c453b8997030d051e83a94f507c63f0c0ca8ef8805b0f64450840502b64d6401680970231050e35f86bd01b1048e09981b30696332a04bc6131a7900b61338827005a10840e0835d02360f640ad859d012e383435f86bd02de043e02b808d07c5025e0a0888b0d46020c0008f3f14ee28d43e984b10a12175c3c290ef1e6d015670687150d7e09c435e83c502de051a016c141104e222c1c1400384ce1b1c09b811d028200bc413888b06aa1ebc3d687a7028a1e9401684e9012e048c17b8079086222bc53b8a7d14fe274475f88e10482015400b80030236076c7d686970bf605dc3bc859f0b3a)) (q (ReplayFast.packedGroup 6 0x4c404181590e62099c3f386a9112204640bb81db1cf212ec261807b003a1c1458b822705de14244508647067901ee08c81310106056439887e7025a05140b181e9015201ec27441e982c60464098808302b21cc43f3812d028a50ac0f485d702d2198c03d924709d2265417641e982c6095caa240cb896a167c302942b15f607a40b48353019507a63028e9709960caa0a5c1e920c1009e09686490282020c09a87e70d52224430681090296296c0f48255089205647d887310bea12ec26580870146058c11782af0e1a288c51583371a8627444ad90810c3e09dc28c8026846f099c740414b8c1a04241118a9f04aa20b44f888ba804b08844138003004a04b40a088910126020c3548341026a1eac3d482b3023a192401587e702161e940d6896b12de288c4f089b306c617ec0ea814b046e170211ec73102b108de063812d0c9222440a2861f0c460524053817d0ff2078c7d88223046e0b5c78a80c506ca13a20a5c141010604d42ed86a9112225bc4d986490fce051430f86230a32145c25289b5137626f402d84c50296053438988fb047a0c421b1c8910d5225bc4d9896b13c219240a296790b7a0cfe448861f0c46146419f42b3823a19240158083028a04c44b6811f05664ee44fe896b0c4627842de833f894a05f419f43418442209c001810b060e0c5c09b433d8c3e448c34b4317a97208e4763430784ce20d40a0809301061aa41108827025a22440128003021604dca5c8ec70346102c16e82e985e23c6a16ec11d0c9200ac041813112da047c15993b91416283c95a84c306790b5e09686491122296c311861f1c9a0bdc0a984e48567047cb3c426b83be09aa01fc6b30e82097c30c825317fa1bbc4128485190a27c40b1803f07510ab62448d9a84e3075401c811e8127000c08587a5012604da110c2210006042c39f8003021608843d28270852740949278e090bda3caa141c2530b5d09c6359915f026d088611080250282020c015827084df4d5444e83cf26b1097e35c8f0c849f1adc25786ee8443000c0a082210106099c79f8a7713a204dc085824f1cde13a2127c13704ce042c127864707b2081c5808ff6849f400409b42218006038c08541a18a7a0ab483e4185880a0612012c003021604dc0d08137004a1e9411042418c8e473a110c11d0232099c71691ce834339bc08040a982e64d7400e81f7044205a407740258006042c3d28025023a02a40d08241026e0d2408081f9825a110c127887702e64d740ba81f703f222841d48403082e041400c424f8d661adc35c95a707460ea41e0825f063e1b82120c3490b3e182474b90610212161c52d89f1069a0ea42748317026e2c6c7069359096e1b220d0c025023a099c433800302161e9424a8613096a1b2409b8e6f140a05ea080c34d09d102a6012811d0006042c0548ee4804b000c08587a50b66009408f80390202093c032c5b3023e099c084857502b2020c1a48141069a0ee4274844305220ea409a822f0e620cdc3f3828300ca28ac4d38a4b12b6213413b869106da11ca080c8270f4a000c08580250bf616cc08f80390002020c133886d0692219c435814102023ec44538a791cce068411b8f1504f6133c120824f869604ca120c2670aea0ea40d5867909d108de01c80830d6e12ac26582b30dde2ffc0ac872b1cee04ca0d0c11f1f6208bc0d08d3f097609ec35b84ab090e125a111cfb120be17cc241868a834308bc0d04101904e1e94001810b004a16cc08f80390106099c0a086b9020208bc0fb86f103431cac6fc41018006042c41387a5004a16cc08f8039000204040418267069205040a281a10e561d643a88159026a0cdc1a583b902663cfc0848df914f629fc1d482371dd2238421083851099068635c81e3104e0d24433886b028a088c37786f10966088403781ab02f20d2c1a884e9026604241d484212b1a364c54f83c514ee19240d040398d661cfc4ea90e909a600e2080c827004a16cc08f85fb04ce0d24001810b02821e9416687ab026a0404120845d20f109063d581350ea20b7416b87a50106364c53f88e11bc211bc1d581cd0366042433383a5248e093c62f41018ea2209c08f85fb084210a40e0933709d2042423283a90e36093c37b82e917fe50ac9e8829309ba481412f40258f4a04dc7168003026e09bc413824104ce21ac08581410f4a0c1c01282cd05ae0b6c16987ab026a04041a090a713c10d561d7924e86831eac09a88670f4a16e424c831510ce16f40418d9314fe23841b58de08203209c436834910ce21ac0a08421038210c4219904d266e04241d58159075208bc38d834f06a2442c0418001068227844a885b9020209da1a0cccd192631f467a8d3f0f0a11f4027430784ce219c2a4854d060e16e2156c29d26b20fea012c341026e209c133886710d605143d2834d069e0d44012883500e20ab453c8e2122250096274882704ce04d444d925b113a29e453b93591c42274401283ce868304dc41382670692042c3d284210852070499b84e902120ea4117889b113a10549ac871b0ac21bdc37a872b0d6637e4041426f825a1924120834910ce21ac0a0834d06960d3c1a884e90266110c0849337052209ac1d48159026a020c11787ab0f521cc41418065144627f466a8025a22616f401285b88483046c00181370262099c433886b0216) (q (ReplayFast.packedGroup 6 0x722044c089172230e2044c1e5025a0224315881b0d762c9c6e4825c811330e49f2836505de14b47ad4053875606cc1dc81250c75004e4138089045216cc009815b02e622340a2810b09d20dfc7688429080e0d340d5894914f229dc94881191302265c2d586a10d4a0e6404181550e9a0934089852101de04ca009c0890b66042c274888f0852025c2ed8053115629e453f898111c22b4c7428159023215d40d9801280a7025c302808909d2101c214888f02160f640ca85d3018e06ec1e380a1115629e453f898111c22b4c742812302b20464029828c81430f648a084a90c0a174c0ca859d07c605240c980b5105205843b786c3057207a204bc08909d2101c214888f069a042c0a282290b6606ac768838314f229dc08c8981132e061c0a4809706fe4a442d581550d421a94041811302660d8461c40978c2613a420383d9032a02441f185d3078e1a0449c80c7037a199c0914089904e2ca41148097021605140ad888d02e6078c43a88710b66000c0a081dd1f6a04cc044808300023cfc7e28a7914ee0d4450c8a351ace1df43bd8159053a14641258209118a082c4da8d1e811308a404b859f02b622340ee8fb5026605cc00e887101120b9c1f587d326b230aa044c88d10ea21c41148385052e022204bc8271652025c2ce93590c0a042c11480030282077444580a114f229dc50c8a3501b60d7470693a7010600046b3877d02b20a742ba840105fa43bc26785d30baa32840ba8b7081b7050444582948143222c6b28f3f0266028404140979652042c1e88229000605040ee888b025e29e453b89d1146a043c751896d06a2025c218843301b6059e28c8517009d036e4458b310ffe1dea04bc12f14f20504445810f12da0d441a48fb502663a8c53f88e114ee28d450c8003028a0f442d9809700021df43bd8519119a23144b089b519162c7c36e836d06d211aa04bc12f14f205044458131021e3a8c53b89d11ac2383435e86bf01b605dc04b83752b4e191c75480c481b7383435f86bd0df2050444581450bba178471a80e70c3e18a49118647029204d406d80c4821f29fc4708a7d1d7e04c40a285b307b2025c08c8177077613240ed813306ba043c2108f851abe059a097c141111604c40a283d114ae22ac45383231aca10840e087e500020bcc3ff8b1111fe0d7470686bd0d7e245c08780a307de0fa414d89ef05da17ec0bb8199012e0dd4ad3812f05ae085c279820085db17742f084bb01ce03ec5ae83a3023605a214dc9d11d1e0e9c598416788220bb204bc09726b2227a087cb2907b2059c9ac84170962025c2eb90ef0536043a0b3c3d9113d02960b383fc802713a42148407111a3e7c099839b129229e453b8a7f1ab226342d588e1014a0d4c6b8801280bf440402f8876874f146446442ed8d2e43d417643a5835613a21cdc1230266372c4be43958d82149c3cd425b876e02440b7c16f02da203206dce0d0d7e1af41ae814111160dd472380db016a04641ea8185070610841d4825b00ad08061ae8e0d0d7e0fbcad383a904b61c74100437f8452209c27481dd069a0dfa14bca77146a29e450c810b026a000c0a081dd05e64f4c6408159053a092c077820901da3ad2077c3c1052d032e39581fb0782106a044c01d10e2096407781690e9a0a0c044843f01950e164468aa728320bca1bec55526b10dd60a18e0c832b056c2e9815b037606542e8437190d6189a19dc119026205dc19d43639c6e52747ad8a5b197a587a1a9c26301a90d062158566833f1f7c0cf42cfa80e051408581410006020c3f382ce833f01bc61785d3033e228219ec67d14b638dc3028fcd1e9e53ac147406191221d9400181450ef601843be432b826613a477292ce812710a444588b1012629dc1528a3527990c9e39587470ed2056218fd4c31e7e209a177c4a91b7d0bb632b88d514050b5e2ab83f4839f1acc39f84d30e4a07dc4ea81191f6243a418f85b3005638844c082d7064e17e4ac4813b0f9a19240e742d784160ec409942b78282209c79f8082855f1a7c0b5879c850f1e0c3be87ff0a3505be0b3827f1d5a05ba13fc3c30d821e6a12bc6bf1dd9095643986c102de1002127c2c110461e72113c79b076e01ba110c6490bfa17842de80e70ee1087e3508082834b1a843f7902e81af0f7c0b38ea5034a0ecc06b83c30121081e3598d8883f30edc1f341e98fca4c920f0c7e5270d05c60b38090822b12d43ac8137160209fc08a8a050de61f5c5594115826e2c0413f821f0d6e036c68b889a8197045479540b9a6b20ff2059c40702e1024e4458429116229dc4e8840d08ed0096359873b12f1003e085875304be1bc443888730d6e0312001c1410f4a000c0858221104e04b404980830d520d0409a81370f561f9c0128267096a003c09980b90d6e02cc30986c8817312d409a8083140a1bd40f08159041602e2059c1190166191c3318b01107e056409883b5056e108421184e921de3092059c1db028a22844f6840502621c446fd8d390c9a10b42158b18801f12d40a0807b0eb2136410f8b01050e281412786f7114217bc87788730166166c91d8443001e100a03dc4b501061aa40ac80cb00f6184c3648dc50dea031c06e83b9041607a40b181f910ee1724b2b41e9825a00742d281730c8e21dc1ae84e9080e107c1ba8207015326bc4be407b825a) (ReplayFast.packedGroup 6 0x1a84274812d045230ac11c889b07aa286c0cd83a1112a0cec57180e7001900ce0a080030846042c04186a1080e0d340a280ed026a1f9c01089a5144629246b8846b1abe37ac83b8c60804322544e940158026005400dc1b307720eec0ac81190a8e03ba00ac013003a13a4085801b12a6262c4d280150d3e077435386a5010a206c09a8021006607d402b8219206e3d24210822f27ca2c9c273805e80af206c7418158804313a42038085026a028437c81450266113c8fc88c71e22091407b80a30262167c02b401580362694009801d09d2101c00a8d111d96204461582d5084208e47c2889b0232286c3368021084e1a0200ac013003a13a400d89a51412254c0858229026a02540198015130625f44d7808b10361aec0fa80bb011e056481b8f49084208bc9f28b272ada24e402fc05f10ea0ea2047c253011d02ee37c821902b20494047408b9472042c09a814124fe022c0ac401589d2101c09a80a100660052050c425230d0056085834d080e0ddc10d8ad302b20de409a8d71028a03bc08c817703b6005204cc0ef02310256009801d09d2006c4d28d7113de262c203812d0266108c8fc8dd11f0a11ac6af811917260cbc19a84e90266108c2038895021605140018141012a260c4be8c471472330406081870fd620ec0aa8367162102560ac86f909d2101c1a6810b04520de41bb8213006e05042748133084622540a28229026210ec12482630d1a0f3200dc6f900260074274810b1a86274451a8ad302b2006c01981250a8e023c0ee808a811f00cc40d86bb03ea2c9c2e2805e811704b40988e4d028a000c0a080ef05c60cb408c8a6b011e24e47a180c08037004c0858229003a13a41a684071a860ddc109821b15a605644cb812d112a05140998423030e0f7414e808b026a006c34f81dd0d4a1b2c366881b182e1e8c32585930a121542045cecb10223124010401b932e004c00e84e9080e04b444a834d0266108c1ee818702162e4c274814f02aa054c51a81450006050400d82a900c22c643f58b11063623c4325855080d7167c096859d0c0a38dc03583f1051e1f2c19e8fcd0be6043400b406b9c6e04b42ce83f10c0a167c3618877040a02f43d184bb092100ce2cf803280d31a94122405798721aec40d812d040a509499287a300d616041f8403384d60d1c0ef81631176135c9d785f88043344476588d90e050076009812d0452083c02b887110ea167c0b9801d02ea00cc1618145021604c409a809901da020c04581b3026601a404a85fb02ee012c0508abf00422cac80393590aa6141a050c175082e064406e874f27e22b8a04ac34b016a1a8416181e3012a177473c89ef13e627dc6b087e50fe234d4774899314164c9439e82c524be05e43d280970c962ce204ac34b016a1a8426180f9012a17847c989ef13e627dc6b087071a6a350c7748993141641dc1628b230392062a04cc6f91036014c42487dd190604cc2108f5b088e160413c8b2702b208bc10c87c681170b0c00e820f0886212458d9557133e20849ac8abb037e136c2588b2b07520e8c2a9824b02d203fc574406982ea0984116403380ae167c009820f045216cc098808b002604b40a0889103ba000c02b859f02e621d4438820f04521be40f2805300d21cac0fd825708d209343f28f5b0e4a12ec04c813301420d2c0bb896910de012c51c898700661df41a1829d03ae3d7c1fd40998e5605cc10781fb08d23d6c43a80cb1e5617ac20e406980ae167c00981e5025a050444881dd0006042c0b9887510e2083c114806902ee026422182591e564d2ca95409982660d2c3b4896902b2311c3a6824d00961b5c019809880d3015c2cf801303ca04b40a0889103ba000c1078135021605cc1148069097613447ad80a11e56139c20e40a1826204cc1a58a0e80d322440348e0b1c121f943a693d302b101a6098813306961da404a91a902b203c424c874d0f1a046202bc01300ae16743028e3701424d647ad8899051e01a43e580ba81b3072434d40b583a231540c640a18b3a4d6471b8605041e04b40cf83f306c60d9425484cb0bc502261ae826a80af004c10782290b6604c405a80130262036402b81770bf6083c09a810b0452079404480a1025a050444881dd0006083c09a810b028a25a4437896d1db6311c47089fd02b21d3402580db093212c425486dd033e0d9410d821310ee1afc0a180a30a56191c311861f02921fe48dd84211abd036e2e886631ff1036610782290b660eac0d983bb00a618ec1ae844310ee046437c82030c26022c7b4828e80af16cc1148013041e04c402b80b59652022e08580830d4203b40968135028a000c0a082cf11221f9c260808b027a25a44b691a9144629246238a3913fa072c68282728117050409a80830fce4f4c096889100061a840a2834906960d3c1a88133118a232422189b51296022c5118a4903961f44121408b9a6a28d47ce81a10945015e1078135021608a437c81e5011205040ee80a101160d7470684430d7e1af402b953107523fc4535822f024a05a40fd82190c263a4c4a98f48811704b44488131026a04cc04a8a0f1db6039c07884bb02b204643a6804b0c261e342ad84a9011611a49db80d903320712050c14106920d2c43b81330d7e1af422180572a6229ac1d48159045e08646478af2812f1a5c3498b950b26))))) (q (q (q (ReplayFast.packedGroup 6 0x3e201ece21104e007404186bb0042003408e8135036a00ac03480b30c924f0430f81190a12134c04a8dc9017a00f2059c01d0eca209c0da80b3009a06a2034c98d1196020c0988d631d4612ec03490b5045e170c09240ff80f6020a074c827003a1f9409a87ef01061aec0748021911a223c01084e881d3007409a88270fde020c35d87f70fea1f94006811d036a359409980e9084210a421984e928320d74052864901e2473c07ccfb102fd03c608e86490056047c09891cf061e24a2052c3ed005e105c05240e9836a22ac41340bd89a6382c5f440b3801a047400e81b5009a0ebc07484e881331f0c44d8cb703461ad43ce879b05ca31a4037404d95260f7c1e79359185100861f6802f07be2a4a00ec827036a003409a811d00060504179801d0106013404c831f14f229ec71089811dd24f240ac80210aea046405993c10179008600e8083000604d441382f30282013418f888b14ee28d47d1800d00561aa40998e3100420caa071d0cd22fe23ba010c1b501b606cc01040bd81b613a204cc1410d52222c0988f3f021e29dc9c584e8809b050400e8083104e222c1798003001a047409a8145036a00ac08580ed079601342ed809914f229dc53d8a7d1432399c51a8ee91f3a37c44718c1f279a3e8c4238d05166e033c4df895f139223c458e91b92412034c20990ca813306d400e82b6809b03b4085814101061aa4001813500563cfc6fc828b1e96094453b8a7d03d60cd475f80f0803b209c1798003026a06d407c80e314f229ec4c68ee9013202f439580ff003a056419b804d109503fe04c80e314fe238453d8ee9104e0bcc001800d026a06d40e080ff03aa00dc0ac81b3066e11c4348884a81ff07040da882705e603e40718a79131a29ec7748099017a1cac53f88e11c421acc001800d023a04d401580ff02b206cc19b847110961a3c0e78edd0de503fe41380f9013206d417980e314f2263453d8ee9017a29fc4708a7d1d7e003408e8135006e03fa05ec6b3000604d47178159003a32b401b90e9038204cc11782eb2c7a08341c7409981c629f475f8a7b1dd229e46b0898114ee03e436386f9104e050444582f30006003408e8135036a00ac08f81311442570c86685dd097602f408681330132043e36381b126a9043651a888b028a03dc1ce8e350ef621b435788c9119a28b44798eab0e6902f60a28e2f1a0a1f44422815916322ff49128132809b163c23280bd009a0b1c0b140f98df2209c0a0888b05e6000c006811d026a05140da81dd0216038c53c8a7714f6358451a8ee90ef61df4909815901f200dc638811881ff0464b1e81c1108503e6445811d028a00ac08f8131144217744e980ad03e238d2078c88b023a00ac08f8131144243344e980ad063103a684d8ef50231038e09a88272096050206ec1c11dfd036e9aa826f07be345a030c1410d5210a44458003028a024c95f88b10ca20d641ad8a77146a018206acd3519aa274ca4086dc8197194488840c98a32013a00cc6b526b2105c259807f0032555a05ec73f09a63824812409989d2530c0bd80b3013102ee4468ac6812b134c85a408f8432138a034c145038204cc6ec9193195e3ed407b806880f70eec0d983b900f60462045cb1111f623c464484a124d901ee077815880eb051469a8d431d1e0bd41348f39009d01ae24f922680c7244c47d842b01f501466308c89108d00be55f8226803b1acc3a0861919f60c84141400d84ce003403583171d62038c0418135025a05140018141022a224435487e702b208f40dc8a4b1492294c6b08e67146a2384a368fa30efa04cc028807b0fb200746178119005e27b48ab81310606018c47191510e6501ae0068eb1001a038c041882700060504000888b0d5201ac274834d085236d43db900880d739bc00640338852101c1a6837726f625f41928ccd15da216a010c051104e3cfc53f88e114f226344c08145038204cc8c98d5f069608fc93587f8803b12d430982f8802b0324074812880270d3c34a400d8452004c096801d028a042c2748895069a005404186a1001a00840428503052230ac0018141026208e4764889b02b2274c4b6896907aa01d44f78a09133228dc62381790bba329402f80c10ffa1bfc58891a91d2251e44784021801a042c00a80830d42004c00e84e9080e0d340968895028a08a4076813500420ee41dd81590232052c09889d312de25b44b48a23149226cc4cc8c471c9a017c1628033084a0c243f98a97030e130483b8c1680671a844e98a230065008609a801501da0034009801d09d2042c09682290042015c2cf91010c0a0ad47a790bb133d017e44a81532c69015e04186a1080e0d3444a81450262274c4b78969134a288c4d98c471ae2028472682c500672c6401987b1191223c447d8c750986352a019c6a112de26cc4e98a49144646a46f5884f088a31842a0861e804304d400a810b01061a84009801d09d204b4114800302821f9c041834d112a051409e896f12da26944d98a371ae23934060400d802a020c009801d09d2042c09682290b6606cc099826502b2015c076813500660034098844f0042288c035402189d21a841a68020801b020c09984e9069a02d421186a1080e22540a2929503e6403c4e9800d0602268c4be823f144603e407b8d5f06f2352c06a890d18e9015e09981b30216) (ReplayFast.packedGroup 6 0x6d4015800f005e13a4214834d00223f140414011904e004409881ab0b76358a016c6530455003e0a088271116007400587cd0d8e06d4006802b038204cc0168a7914ee26044c68997005e13a477281b30356101c1cc8df506ee0de40a480e70416031c007402f81b6002a016c1330282209c44581b51ac900964e888910c3e008428c80131255008666a802c80230ebc1aa802502c60f240888d0e80170074006830702820774085800b03aa047c413801d036a00442ba81590386020c79f806d14f100460068827111606d401582948017003408e800b104e050408581dd003a0c1c41a81b50056004432481411116051404180011e7e3f140148a7914ee29f409080af1c4228d475f8fe90b720b849e686e70d26127c3bc81f10542013a008c00d005606d408e810b00220e0432488271116051400e86f9239e04640e18131061e177405b802114f229dc75189d1051100864458323114e295c3ff80f080231924413888b028a07040998071201629e453b8a7d1c42319c4e88ebf0b7a24ac31186e701c1002e41381410216077400681b50016020c0008011023e0ebc010811f03aa17ec5ff85750976056479f872f290900860da800d00560082008c82700160004041810b03ba050400e800d060e04740da802b00220ebc010802f0232422c1e28f3f1f8a29e41a48a19051a359c0ac402f828a034479f8a7914ee388448f898114222aba010c827111604cc9be80dc8023222c0a281311f8a365c79f90b7015a29e453b8e211ac228d47f485dd279a1dec26081f107a5002e006811d003a002c08f83af028d002e0ee8141003a00341838827036a00ac00583af005e004453b8ed100e213a421080548023222c085811d005633546a189d31d1e0354081911306a20c6408c82fb07762c1a005c6f9104e222c085800d023a007441a81b5005604c40178fb5001627bc53b92b1114e3b440388a570fca1ffc274842106ba008408d8928801704c48e2888b1f6a051469a8cd51a8628d44e98e8f01aa3fa41a8849f00620c64009800b11a6231446486d7139628c44a78737050e0ee419882a10022091c2db80d12482030c13a8c211a4a2542017c82711160704099834b13a629dc038402d93a216f407086228043413c2ee80e709760e8c5ae8168803b06d4006802b104e007409a811d007a00843e186b5196e226c323802d07a2036c9ac888d048231a42b088a7021e011408c8b2b00fe04c42ba8132805b007401081b5001a00ac562817a80430084041803d001a047409a8145003a1d9441381b50056042c076802d111a192445381a514f229dc53d8029015e28647108e67075a27447748f3314c2170430f90770eba07b405d817d08fa2b22016c02f001a047400e8765104e06d4015804d09d205ec2148ef5005a06a2026c04d0039019e1e781f8805f0084041810b0d4203b401e800d023a04d40a28827036a00ac08f81311cf2130426191c52bde06242748a19131a358473382c513b2413c799813301ce08bc1ae802f14f629f453f8ee91d7e2384034961d00cd01a621984310115019e0c48d61209e38847f48a19058a399c350806703a60c7407a847110823142033cc61193a11c4426868f167500be03395b30115008600e80210e7e49da010c01d0d76003408e8827017a29e448f802f111a223c01084e9103e335c0b68079013201a203cc3b315260f6c5324069904e051409a810b017a29e46b0802f003a1aec0108cd7001a047c098811d14fa3afc0da90cd1c42223444784e9209e039c04881c1130229fc470802b10d606cc93580e3137a04cc07b898d013a17740b686f900d201e411d90d3098e0c6420284750b7e3a941b28ee280d306d409a800d023a02f453e8ebf028a047c00e8827005e223444784e90d76008453c8d610262413c07380910382260453f88e1005621ac0d9926b01c62634099809d0bba042c7108fe9219a335c0d38b1911f61a4c25e8647060a34c486e402f817a29dc4e88a791302232c710810b0df200f4006811d026a051400e8765104e06d4015802f0c924f0430f80b30232142403d803703f6056419b8caf04322b4c099827709d22fa411782c8805f02f453c89810216003408e801d0eca00bc0268068813304ec241813880d3209c0da84e9085206040d4402f817a29fc4708a7d1d7e29e46b0898114ee042c006811d026a007441381b50056047c09890cd209e570c75180e7005e01a40e08429012213a2034c0e7132e0514034809109d20e649c590c521b61a946b4409199ae20740b6867906ba3cac0484069828a04cc0d9834b1f6a49ac03e402f803a1aec413802f0842070421484e906ba0292017c01d001a047437c80ff017a29fc4708a7902161aec09a8827036a00ac034832f08d611c42028407039a076c274811907da035c017403d803a1f9404c803c817b007435d803d026a209c0da88af1b6e10840e084e906ba229c4468021103e207400b816d2aae02461fe840307664d643cb83cf012102ce08e8a7713a2187c3118a791c4229f475f8d6114f60514015811f0262048427c86e70d26177434b85b9172a43146308e3308aa38d44b68431061900f6085800d023a04d400e8827036a1f943f787f50fee020c35d80ff01d229e453b8e2113a200f421081c1085210cc21784e906ba1f7405280f12782)) (q (ReplayFast.packedGroup 6 0x148a00dc083023a19240a2802b026606cc1a580b5008a006c50486e7172a23ec01188ef0116337427c4023858a333c019401b823a0d2c02280b50d4205140158d3519aa06b41cb8cf7058a2cec2dc840719120c64018895d047e0ac4498400b8002006c000812d001a047432482670056002c68888111d960b548e781190046262c50486930b1e045c000812d010a05044488d110842077440882d5001a0c1c765810b008229a452d404182660d2c340858707120c9c1654023825a02140a088910c9233544e885b90b7a188c24c80c702921d146c8887110e61afc35e8103018a023434084e72b4e15f49a08f790a020a149f0400b825a04743248267021600ac0208953131626944f78a091492002c04f8131238a396c011811901de07ea011c1350c92099c5ca86e7028a04c472d92b50d2e04642c980cf01de056410c827d004609dc02388fb21a6239c20888f0801704d437c812d023a1924133810b005604cc1a5804500161cac0fd804d006e08dc08c404d8c9204cc1a58045172a1b9c0a281310bd24ad42f085dd0232163c2c980f70976012c28084991e2e27844f589af130e00cc47988ef00fa27044939679098e225423e81570c41011606984132a01002e0998135025a04743248b950dce1be408588a5001601143b2881b009a164c3d89077109e0bfc403404d828a214c0ed8119012a00dc11785c302b101160a28003028235543e88c6110a623ec0ed8023023200dc0ac400b82660d2c09a812d023a19245ca86e70df2042c0a288a5026217a495a85e10bba164c07b84bb00161d945938045045e01440319192801704743248135172a042c0018141031e01ac0054041826a1be4096864904ce042c0a28cd51a86032c27c93c1167616e408c8031093e01041c080ef02b207ec5698337166a13a44738915137e0224023813104fa25444ac8d5d1d7e1b9c5ca80fb098e177a020c10b0062350c69a812d02660d2c0198e270632101420381e30d4e13a402686d70e5607ec74788910282206c35d82790e42111c2668040809b1e94001881b0d761e7414e8931045e08c4391874d02b101167b28806807b0d340a2896d12d6266451b89e100be032c060403384361044713402f89321f8200ece2112010046000812d09d22254006811d0c9205140158697172a0734067800f13fa292c30f88470a120782007ce211ac20882005c7d10dce23fa000c00d005606d400e80010f7a002c0078827023a19248e781190022047c08489db0aea020c0d5815909d20ee41ae802f007a042a017c145043200bc53c8a771432138a017c72f043222341c8832911562cfc1af8357084201d447283a912a6011c6c74011823a1924413888d005600bc0858033111a34cc00884e880671ad43de8a7914ee38844e885b90c3e126428486ef0ea6049a008c6b50f7a229c45587e508420044014402f904e22340a28835005e13a40d58d33069a30fc53b821f13a500be324888d07a20d740228a7714fa00bc019404587a21924446832914ae22ac01989a51412142c34b869301d6118432c805909f2278406f845f0f6500ce66a8b3b006500f635a875122bd00ce66a85b9093e3a3c6b4802080530d7401d80b880231ad43e7400f801606d4006802b001e1b1c0d98145104e047409986491b1a22341a591cf1ab23ed453b8b0d1afa07bc4e8861f0c46120405581af11a2246407e400f8016007400087bd001a06d40158827023a042c0998d8d0c92223453b8fb513a21a7c0b590f10c3d002e000801d036a00340158029001600441d28033007a004435a87bd0ea6097c27d86ef07661f3cb4b822509560d141e383df02ca228400784df02ba1a0201ec3af120900ce35a87bd02c609fc1e1880f0f422a3465b400b800200a400e81b5001a00ac00581b3104e04cc27484071fee1d4c27d820b135a25f46668f8a8053000400e81b5001a00ac0858029002213a41a688270852223c01980830bce0a02019c011006613a2014c10b001a0474413801d00021ef43b281b50056070409981b30696002c274888f080e0a040958a7914ee29fc14e8981132e23841578e27210249ac5978e312859002e00e80010f7a00a4000801d0f7a05bc9ac8ea5076600f40058d2b05820954a1b400ba6b20ffc15d800b114100f63de816f26b2003c14c82bb07862ef2019cc3f035500463de816f002200a61e783b704b62cac1d9401198ae0d749ac8ea507fa10041d984410576005c03783c707be05c2007c06707c6002e1ef806e8003007441a81b5001a00ac00586c70f9a0514413811d060e0504445801104e2020c00086a9001e192479f80931f8a29e453b8a7d005238844e88a351d7e02bc30f840d05c21df428c81f100260c44464892b0b82308403b80e080230504006811d104e05140da802b001e1924008808300023cfc0308fc514ee29f4012802f9d7e1b9a008c00d023a003c32481b5104e0074005830700561f3400891cf02320e040a0888b22161cec18a820b093216e44f08cd5135e282430f86930a2e163c20c8131040e0aac0ac83b9006613a41ae86790525004632488270282222c0a281c1026601c40728a7914ee29f424c8e2113a228d41ce8ebf062a16f4311840d0c3e1b9c0418001014e0af428b85190d521df446482a11621003e0a0882711160074006811d0016) (ReplayFast.packedGroup 6 0x4d4005802b07a2004a01fc00511860d2c4788853122a0d0458881db01fa08ec1c340358ff200b401a85930936423c7108966806b224447888d5162224b43f681570ef628ec313402d8282000c4618145119a013c479832f0fda164c4254013828222441a58649008a230c0a286c70026540406880cd005a1aa435786b101062334464892b006a262c50486e7172a038401185db004100d61a5814519aa350c02485b91c4e3aac24c820b246a0562010c649028a04c4311802113fa27bc5048e21006900b61a586490282004ca8080cd1122000c461814512d225b4437802d1472269c50589870dce2e54713926b05a2084421580c90f01004e448834b0c9201144618145082200b435786b1008e176c024891d1316269450486e7172a004c01f8b3b13c227ac4d7898705ea012c2c985110d3a189c22c80ab0715012e47888f706822c444a28389046a0872024c89119aa274459d819c808f0d2c32480451186051409880470dce39ac91240478c9200844f78a09060a164c95a402199aa008459d8d68805b22441a58649118625b44b7967913fa282c67186490b7a0514016833e8083002c0008ec72972068c042812d001a0a4420583131e3500fe46480228067002c27d8dd70d6a1f0c000835d088621dc02e80331e7a0df45954033817e0ea46ed926880631f946024029801600043e1881b007e4452011c915162203f432740158016000440d90e88027076c00a8739119a23fc2c8869a80170004096800d0056051408e86490016047c009808505220bc40a081dd026613a47728423080e118a009c11d0bfa180c08f81d50bf6099c085802b026a00a404180ed0026254c52480230aea04240ac83b904320cdc13b804d045e021c01b402394122694041812d0c92051409981b30696008c0ec80d308264204239898519c6240c2e0814d093e1a64420883d0ac5008e011834b016a29245118a09131604b4324814500662c6401887f11bd61a646a5884d0006118425d838b01ce00de15f8f4f0bed00ce1a58a23141226944c5864903a610b46ea8699071620f442081af01e6352c2b18c5108fa28544d78620806319240458b19162223ec47f8a1d143223c4644891719c612844b385c10a1a033489f86408027020c08e811f03aa099c0a2802b1a6a004c2ba808f02b1004e0418d35058a350c66a86a1023a17ec0968649028a00ac09981b300360d2c05a89d30282004c840889502b213a4025803314162834509898d1cce3ba4470803101161fc46f58d4b1e8241dc25f83330b821b4c1bd40319a860d2c84089d10c9210b40188dd507160e246448839035e03cc11f88c51a9611f43104033825a1a84015834b13a622546a19081016a34d416289d10c9200cc0458b190ad21fc434c8f5b00820de40668c510f623224493803680830734202846708b23cf442682231496296c4c682c11bb20ffc0738f57027d00de1a58e2706f2084c07083330a261882019cd43069642040968649034e074c4cf869900621e9441b88410e7a37547d88223134e296c733824f1a961b0425d827a80630d2c69a8c9124da314462c80f302a202c2014c1350c06042c0a2809f00f600dc269813302b207ec1a58219066e004c4a989a5149209dc13e8dd5045e08d40238b2711ca000c47d85911c91004e10c8d3519aa350c74a83391d560dec17a88ef0b6a07f2005c2670216003408e8001025a00ac0058013106a021418381410052262c5048033036600c2019c00d023a099c000812d0052282437389ef002602140a08891060e042c00580830d4219240a2802b07020a4409883131cb6329405b85e109d212b41a68407007a0c2c23140319122020c32486a1028a04cc1a5818d12d221bc02296791472261c25082e100661de406c40298002004c04281410016020c096800d00360a4418981010359006e0418133069606b2009c10b00160004096800d023a099c452802b026a03b400d801307560ee41dd8159023200a44f78a09144629242ba8649172a1b9c04180550d4205140988479238a1a5c63081cd009a0884007876513ce27f462382c500b6235464e89cf016e431444a843c8053000400983bb02320eac006812d0216099c005813501da006c04186a1023a19240158d3519aa0b140658b3b0b7216f467b831906d61e9400181e313a62254274835d08860e8c08295a7133e1b041ca802880270034000812d0216099c005813501da006c1c0811d0c922294015801312a626944f78a09144629243738b95006201040ec8d5f08260114239834d08a1010609a812d0c92099c5ca86e7010601540a2804118c2014402488f3023223a4023857502b2086413e40558f62128463584f880a30b1410d84111865012632481db01a2007c04082d904320122026c00323ba0502020cb9507020514452834d09d201049c68a5b0d260bdc2c98233054e025a020c349028a1f9455b9077045e31849408847133e000a018c12d0c922e5437381450262015c72d91c50bc24ad4274811901ce164c1ae844307460ea463083c1045e056410c827680270004006812d0216099c005813501da006c04186a1023a19240a2802b1a6a33546a182c5019613e459d85b911e633dc018849f0632004c3d2800306ee078c202840709d20d742218d131636057c039829d133e1e6c49886c1045e))) (q (q (ReplayFast.packedGroup 6 0x4cc448834b04ce102c78d840905e2020c35482dc800b003408e800b0d8e0004096802b026a00140e38649000e00a400484e9112a0d34203801312a626944f78a091492006400882db05a600741d583b90776056408c857502621a5c0e6845f001e4d8a00ec335025a19245ca84e90046101c1a6889501065404050846b08e6007c4d680cd084204644be801d0d5a25aa008c135001a000400586c7000a001c3e18029038e002400989a513de28245248019066a0b3402c812d023a19245ca895309d2008c041802b00420eac1dc83bb02b204642ba813103ea00942ee8697136a26dc22f88fb18ea004414f870112750096000800d005604b408e8135000a071c003802901060024274801312a626944f78a0900161b1c3e18a49003200841dd8119077205641d582cd00b20d3444a8649026207d42ee93b9094a004437d967880430cd43248b950046101c1a69501014211ac23980d1019a108408c801d054608449e189ac803b0cd40a2804f08ea058c00e813102124cdc1d48159047a08bc10a8276803b0e7c95a4019805604b408e84e9003a1d940e38135028a00641b98593256a3acc0984019823a13a40e3834d112a192409a814500420ee41dd81590232006404b40218c92101c0a28020803b101c32481d90196034c0a7801c8033020c0e38135065e1fcc6dc884b0aea164c09882b30df61772009c001000a001c00484e9025a225400587c3001a0474324802b19aa27442dc849913f6142430f400980161ad43e1800106ba110c7b48009082e1bac000800b0f861ad4004844306ba3da44828029006604b400680430872006438d928107ed00261ae8d1302be267c01d4007800204b4006811d000a19240e38135028a002c01580030282001c274834d080e008c0048335054a00944d28a0900262e54a8080a11622033401788c904224f0c1bb402f825a050444880030d5e1464b238782804b0a9419a8407069a22440a28cd5132e28d449a8b3b07ba084421281670f01008e373805f1982281a004c001000e13a42038141000604b4006811d000a19240e38135028a002c0158009134a282400980218142025a009c12d11220ee41dd815902321ddc04186a90fce00f2004c34d025a2244324814519aa27440658457008d001e000812d02822244001800d023a001432481c7070204d400586c7114a00ac1e88009002626944f78a090dce2e548668023000e0cd4235823306160a840129501019a00b435883d1025a05044488003028a00b435486af01062344044892d02ae0082016d6470ef90096436877d146e28f4710964505bd008e221835d07560ee41dd81590746046499b80e70bc204c2003c007001a00ac000812d023a04d400283d10016071c0098a4914121b9c3248b950d8e0024866802f0282000c0a286b11122008c4b581e71899001e006802b000204b408e8135000a0f4400581c70026292450486e70c922e543638009219a00bc221835d028222440a28025000e033459d950113c227ac0298c7d130e1aa43f381a1128500960a0802d0d5e0092017c86d06a20d3c012c141000619240a28034802700ac363811d00120504096864919aa4f042de811900260cd4017836b004a060c8a686e6804b0f440a0812d0c920514012402f9a8604b40158eab02b21ddc0d68082802704b43248cd50b7a16e44e88141028a103419f4009825a05043248145080a104c2088d131636052414e800914121b9c00983d1025a05044488003028a008c35486af0d62020c0448020804722444b48a390efa15ec3c1401386a20d3c1b787f90b7a3f741b84009825a22444e88622800b04d4000812d001a04740a28133036619244618013000a13a4203842300120122002c01300161ad43e18001025a003408e8133069606cc3248045026a230c0a2802b07a2093c002950101a20334004898b134a27bc5048a490dce2e540118059066a214c235842108560d0469689c902ae143c02c88c3025a19245ca87650266051409892b50bba12ec0178083073e1304108851d1c4e02a4310402f8d6a206c39f8dc90719008e4618001025a003408e8649172a1b9c3b2834b008a051400586c700aa176c00a8023010623c40c6853d11fe4d6448b805701fa08fc73e4009801a0474005802b19aa350c2dc802f1c4d001600981b3026604d4028898b134a27bc5048a4911860004096800d023a19245ca86e708221d941a58045028a002c3638031000a002402a85db002a00fc041859315e21a7422c91928063230c000812d001a04743248b950dce002c3e18185082210141a58045028a1b1c02b8b3b13d6261c17a820b0096375c27d853d0b261cac205869d032e119c752884d0062028a02bc8c3000204b4006811d0c922e54373800b0f861d941a580450d8e015400a8453010625fc0c68475009d01564618649172a1b9c0a28131107e178495a80e3012e018c2c98f631eca06341c488f106e6211c11a8a2d0e690146005800100261f0c0c2812d001a0474324802b19aa16e424c800b0d6a1f0c3778001025a00343ac844b024e40142ab8f5b13d2102a009c001025a003408e8133069606cc3248135118605140a0801309d2101c2118047009326945048d71014211ac5ca88fb066a038a023c407112219244cb89d115fa0f72009c001025a003408e81330366) (ReplayFast.packedGroup 3 0xd2c0a2802b0282001c04186a908c5001e08f81d50bf61acc13884d304da27144ea873f21d21c9437688751f7e20941758d14800700140068001023e07540d985fb001604b41e8800700061f0c35a824f14b60e4c11185e508a63d6c00b8415082e555c08386eb13ca06dc3c485f68007020c099834b023a051401580030282224400d86a90fce262c4b58969005a06344be8a3921023e8c004841105a2389a004c51109ca23bc216895d23720e22003c001000a003408f81d50bf6002c35984d3138a00e439f90e90e4a21d468b882521be105c404400580161b1c000812d001a001441a80851d8e52e402081410346)) (q (ReplayFast.packedGroup 2 0xcdc000809f010608f40e3812d028201940268027149227442064007806e132c04384cf24d207fc0fb85251bae15541f84003800a002c000812d001a04d409981c703aa047c00184e9080e001c3e186b5002a020c7f181590eb213ec12f86ef2d2e3ec415684b301360fc2003c1330846101c096811d0c92) (q (ReplayFast.packedGroup 1 0x4b4006811f05d2102a001c0050bf6002c000812d001a000c0ea811f013e04242ba80090f861ad40034009826a001400681d5023e000c08e857502b2) (ReplayFast.packedGroup 0 0x4dc005800100063b1ca5c81a3000a))))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok2223028 : (runProg 6 (evenMask 217) (s2223028,get4 s2223028 0) p2223028).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit123444.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H3_R1_H4_R1_H3_R1_H1_R1_H2_R1_H1_R1_H1_R1_H2_R1_H2_R1_H2_R1_H2_R1.H1 := by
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
  have Z6 := (m.upC 0 0 [1, 16] (by decide))
  have Z15 := (m.upC 0 0 [8, 16] (by decide))
  have Z16 := (m.upC 0 0 [8, 32] (by decide))
  have Z17 := (m.upC 0 0 [16, 32] (by decide))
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
  have Z88 := (m.sepC 2 (by decide))
  have Z89 := (m.upC 2 0 [3, 0, 6] (by decide))
  have Z99 := (m.upC 2 0 [0, 6, 10] (by decide))
  have Z100 := (m.upC 2 0 [0, 6, 18] (by decide))
  have Z101 := (m.upC 2 0 [0, 6, 34] (by decide))
  have Z115 := (m.upC 2 1 [3, 0, 6] (by decide))
  have Z125 := (m.upC 2 1 [0, 6, 10] (by decide))
  have Z126 := (m.upC 2 1 [0, 6, 18] (by decide))
  have Z127 := (m.upC 2 1 [0, 6, 34] (by decide))
  have Z141 := (m.sepC 3 (by decide))
  have Z163 := (m.lowC 3 0 [2, 1, 7, 11, 35] (by decide))
  have Z164 := (m.lowC 3 0 [2, 1, 7, 19, 35] (by decide))
  have Z187 := (m.upC 3 1 [11, 19, 35] (by decide))
  have Z188 := (m.lowC 3 1 [2, 1, 7, 11, 19] (by decide))
  have Z247 := (m.pinC 5 0 (by decide))
  have Z248 := (m.pinC 5 1 (by decide))
  have Z255 := (m.upC 5 0 [7, 13] (by decide))
  have Z256 := (m.upC 5 0 [7, 21] (by decide))
  have Z257 := (m.upC 5 0 [7, 37] (by decide))
  have Z258 := (m.upC 5 0 [1, 13] (by decide))
  have Z259 := (m.upC 5 0 [1, 21] (by decide))
  have Z263 := (m.upC 5 0 [21, 37] (by decide))
  have Z264 := (m.lowC 5 0 [4, 7, 1, 13, 21, 37] (by decide))
  have Z271 := (m.upC 5 1 [7, 13] (by decide))
  have Z272 := (m.upC 5 1 [7, 21] (by decide))
  have Z273 := (m.upC 5 1 [7, 37] (by decide))
  have Z274 := (m.upC 5 1 [1, 13] (by decide))
  have Z275 := (m.upC 5 1 [1, 21] (by decide))
  have Z276 := (m.upC 5 1 [1, 37] (by decide))
  have Z277 := (m.upC 5 1 [13, 21] (by decide))
  have Z278 := (m.upC 5 1 [13, 37] (by decide))
  have Z279 := (m.upC 5 1 [21, 37] (by decide))
  have Z280 := (m.lowC 5 1 [4, 7, 1, 13, 21, 37] (by decide))
  have Z281 := (m.pinC 6 0 (by decide))
  have Z282 := (m.pinC 6 1 (by decide))
  have Z285 := (m.upC 6 0 [7, 14] (by decide))
  have Z286 := (m.upC 6 0 [7, 22] (by decide))
  have Z287 := (m.upC 6 0 [7, 38] (by decide))
  have Z295 := (m.upC 6 0 [14, 22] (by decide))
  have Z297 := (m.upC 6 0 [22, 38] (by decide))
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
  have Z385 := (m.upC 8 0 [12, 0, 24] (by decide))
  have Z391 := (m.lowC 8 0 [9, 10, 12, 24, 40] (by decide))
  have Z396 := (m.upC 8 1 [9, 10, 0] (by decide))
  have Z399 := (m.upC 8 1 [9, 12, 0] (by decide))
  have Z402 := (m.upC 8 1 [9, 0, 24] (by decide))
  have Z403 := (m.upC 8 1 [9, 0, 40] (by decide))
  have Z405 := (m.upC 8 1 [10, 12, 0] (by decide))
  have Z408 := (m.upC 8 1 [10, 0, 24] (by decide))
  have Z409 := (m.upC 8 1 [10, 0, 40] (by decide))
  have Z411 := (m.upC 8 1 [12, 0, 24] (by decide))
  have Z412 := (m.upC 8 1 [12, 0, 40] (by decide))
  have Z417 := (m.lowC 8 1 [9, 10, 12, 24, 40] (by decide))
  have Z421 := (m.sepC 9 (by decide))
  have Z424 := (m.upC 9 0 [8, 11, 25] (by decide))
  have Z427 := (m.upC 9 0 [8, 13, 25] (by decide))
  have Z431 := (m.upC 9 0 [8, 25, 41] (by decide))
  have Z433 := (m.upC 9 0 [11, 13, 25] (by decide))
  have Z437 := (m.upC 9 0 [11, 25, 41] (by decide))
  have Z440 := (m.upC 9 0 [13, 25, 41] (by decide))
  have Z443 := (m.lowC 9 0 [8, 11, 13, 1, 41] (by decide))
  have Z448 := (m.upC 9 1 [8, 11, 13] (by decide))
  have Z451 := (m.upC 9 1 [8, 11, 41] (by decide))
  have Z454 := (m.upC 9 1 [8, 13, 41] (by decide))
  have Z460 := (m.upC 9 1 [11, 13, 41] (by decide))
  have Z468 := (m.lowC 9 1 [8, 11, 13, 1, 25] (by decide))
  have Z471 := (m.lowC 9 1 [8, 11, 1, 25, 41] (by decide))
  have Z472 := (m.lowC 9 1 [8, 13, 1, 25, 41] (by decide))
  have Z473 := (m.lowC 9 1 [11, 13, 1, 25, 41] (by decide))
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
  have Z496 := (m.lowC 10 0 [11, 8, 14, 2, 42] (by decide))
  have Z500 := (m.lowC 10 0 [8, 14, 2, 26, 42] (by decide))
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
  have Z524 := (m.lowC 10 1 [11, 8, 2, 26, 42] (by decide))
  have Z526 := (m.lowC 10 1 [8, 14, 2, 26, 42] (by decide))
  have Z527 := (m.sepC 11 (by decide))
  have Z528 := (m.upC 11 0 [10, 9, 15] (by decide))
  have Z529 := (m.upC 11 0 [10, 9, 3] (by decide))
  have Z530 := (m.upC 11 0 [10, 9, 27] (by decide))
  have Z537 := (m.upC 11 0 [10, 27, 43] (by decide))
  have Z542 := (m.upC 11 0 [9, 3, 43] (by decide))
  have Z545 := (m.upC 11 0 [15, 3, 43] (by decide))
  have Z550 := (m.lowC 11 0 [10, 9, 15, 27, 43] (by decide))
  have Z551 := (m.lowC 11 0 [10, 9, 3, 27, 43] (by decide))
  have Z552 := (m.lowC 11 0 [10, 15, 3, 27, 43] (by decide))
  have Z553 := (m.lowC 11 0 [9, 15, 3, 27, 43] (by decide))
  have Z556 := (m.upC 11 1 [10, 9, 27] (by decide))
  have Z561 := (m.upC 11 1 [10, 3, 27] (by decide))
  have Z563 := (m.upC 11 1 [10, 27, 43] (by decide))
  have Z567 := (m.upC 11 1 [9, 3, 27] (by decide))
  have Z568 := (m.upC 11 1 [9, 3, 43] (by decide))
  have Z569 := (m.upC 11 1 [9, 27, 43] (by decide))
  have Z574 := (m.lowC 11 1 [10, 9, 15, 3, 27] (by decide))
  have Z575 := (m.lowC 11 1 [10, 9, 15, 3, 43] (by decide))
  have Z576 := (m.lowC 11 1 [10, 9, 15, 27, 43] (by decide))
  have Z577 := (m.lowC 11 1 [10, 9, 3, 27, 43] (by decide))
  have Z578 := (m.lowC 11 1 [10, 15, 3, 27, 43] (by decide))
  have Z579 := (m.lowC 11 1 [9, 15, 3, 27, 43] (by decide))
  have Z580 := (m.sepC 12 (by decide))
  have Z584 := (m.upC 12 0 [13, 14, 44] (by decide))
  have Z587 := (m.upC 12 0 [13, 8, 44] (by decide))
  have Z590 := (m.upC 12 0 [13, 28, 44] (by decide))
  have Z593 := (m.upC 12 0 [14, 8, 44] (by decide))
  have Z596 := (m.upC 12 0 [14, 28, 44] (by decide))
  have Z599 := (m.upC 12 0 [8, 28, 44] (by decide))
  have Z601 := (m.lowC 12 0 [13, 14, 8, 4, 28] (by decide))
  have Z602 := (m.lowC 12 0 [13, 14, 8, 4, 44] (by decide))
  have Z604 := (m.lowC 12 0 [13, 14, 4, 28, 44] (by decide))
  have Z607 := (m.upC 12 1 [13, 14, 8] (by decide))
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
  have Z632 := (m.lowC 12 1 [14, 8, 4, 28, 44] (by decide))
  have Z633 := (m.sepC 13 (by decide))
  have Z635 := (m.upC 13 0 [12, 15, 5] (by decide))
  have Z638 := (m.upC 13 0 [12, 9, 5] (by decide))
  have Z641 := (m.upC 13 0 [12, 5, 29] (by decide))
  have Z642 := (m.upC 13 0 [12, 5, 45] (by decide))
  have Z644 := (m.upC 13 0 [15, 9, 5] (by decide))
  have Z647 := (m.upC 13 0 [15, 5, 29] (by decide))
  have Z648 := (m.upC 13 0 [15, 5, 45] (by decide))
  have Z650 := (m.upC 13 0 [9, 5, 29] (by decide))
  have Z651 := (m.upC 13 0 [9, 5, 45] (by decide))
  have Z653 := (m.upC 13 0 [5, 29, 45] (by decide))
  have Z656 := (m.lowC 13 0 [12, 15, 9, 29, 45] (by decide))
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
  have Z697 := (m.upC 14 0 [12, 10, 6] (by decide))
  have Z700 := (m.upC 14 0 [12, 6, 30] (by decide))
  have Z703 := (m.upC 14 0 [10, 6, 30] (by decide))
  have Z709 := (m.lowC 14 0 [15, 12, 10, 30, 46] (by decide))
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
  have Z789 := (m.lowC 15 1 [14, 13, 7, 31, 47] (by decide))
  have Z790 := (m.lowC 15 1 [14, 11, 7, 31, 47] (by decide))
  have Z791 := (m.lowC 15 1 [13, 11, 7, 31, 47] (by decide))
  have Z792 := (m.sepC 16 (by decide))
  have Z795 := (m.upC 16 0 [17, 18, 0] (by decide))
  have Z798 := (m.upC 16 0 [17, 20, 0] (by decide))
  have Z802 := (m.upC 16 0 [17, 0, 48] (by decide))
  have Z804 := (m.upC 16 0 [18, 20, 0] (by decide))
  have Z806 := (m.upC 16 0 [18, 24, 0] (by decide))
  have Z808 := (m.upC 16 0 [18, 0, 48] (by decide))
  have Z809 := (m.upC 16 0 [20, 24, 0] (by decide))
  have Z811 := (m.upC 16 0 [20, 0, 48] (by decide))
  have Z814 := (m.lowC 16 0 [17, 18, 20, 24, 48] (by decide))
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
  have Z847 := (m.upC 17 0 [16, 19, 25] (by decide))
  have Z849 := (m.upC 17 0 [16, 19, 49] (by decide))
  have Z850 := (m.upC 17 0 [16, 21, 25] (by decide))
  have Z854 := (m.upC 17 0 [16, 25, 49] (by decide))
  have Z856 := (m.upC 17 0 [19, 21, 25] (by decide))
  have Z858 := (m.upC 17 0 [19, 21, 49] (by decide))
  have Z860 := (m.upC 17 0 [19, 25, 49] (by decide))
  have Z863 := (m.upC 17 0 [21, 25, 49] (by decide))
  have Z868 := (m.lowC 17 0 [16, 19, 21, 1, 49] (by decide))
  have Z872 := (m.upC 17 1 [16, 19, 21] (by decide))
  have Z875 := (m.upC 17 1 [16, 19, 49] (by decide))
  have Z878 := (m.upC 17 1 [16, 21, 49] (by decide))
  have Z884 := (m.upC 17 1 [19, 21, 49] (by decide))
  have Z892 := (m.lowC 17 1 [16, 19, 21, 25, 1] (by decide))
  have Z895 := (m.lowC 17 1 [16, 19, 25, 1, 49] (by decide))
  have Z896 := (m.lowC 17 1 [16, 21, 25, 1, 49] (by decide))
  have Z897 := (m.lowC 17 1 [19, 21, 25, 1, 49] (by decide))
  have Z898 := (m.sepC 18 (by decide))
  have Z900 := (m.upC 18 0 [19, 16, 26] (by decide))
  have Z902 := (m.upC 18 0 [19, 16, 50] (by decide))
  have Z903 := (m.upC 18 0 [19, 22, 26] (by decide))
  have Z905 := (m.upC 18 0 [19, 22, 50] (by decide))
  have Z907 := (m.upC 18 0 [19, 26, 50] (by decide))
  have Z909 := (m.upC 18 0 [16, 22, 26] (by decide))
  have Z911 := (m.upC 18 0 [16, 22, 50] (by decide))
  have Z913 := (m.upC 18 0 [16, 26, 50] (by decide))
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
  have Z945 := (m.lowC 18 1 [19, 16, 22, 26, 2] (by decide))
  have Z947 := (m.lowC 18 1 [19, 16, 22, 2, 50] (by decide))
  have Z948 := (m.lowC 18 1 [19, 16, 26, 2, 50] (by decide))
  have Z949 := (m.lowC 18 1 [19, 22, 26, 2, 50] (by decide))
  have Z950 := (m.lowC 18 1 [16, 22, 26, 2, 50] (by decide))
  have Z951 := (m.sepC 19 (by decide))
  have Z952 := (m.upC 19 0 [18, 17, 23] (by decide))
  have Z955 := (m.upC 19 0 [18, 17, 51] (by decide))
  have Z958 := (m.upC 19 0 [18, 23, 51] (by decide))
  have Z964 := (m.upC 19 0 [17, 23, 51] (by decide))
  have Z967 := (m.upC 19 0 [17, 3, 51] (by decide))
  have Z970 := (m.upC 19 0 [23, 3, 51] (by decide))
  have Z972 := (m.lowC 19 0 [18, 17, 23, 27, 3] (by decide))
  have Z973 := (m.lowC 19 0 [18, 17, 23, 27, 51] (by decide))
  have Z975 := (m.lowC 19 0 [18, 17, 27, 3, 51] (by decide))
  have Z976 := (m.lowC 19 0 [18, 23, 27, 3, 51] (by decide))
  have Z977 := (m.lowC 19 0 [17, 23, 27, 3, 51] (by decide))
  have Z979 := (m.upC 19 1 [18, 17, 27] (by decide))
  have Z980 := (m.upC 19 1 [18, 17, 3] (by decide))
  have Z981 := (m.upC 19 1 [18, 17, 51] (by decide))
  have Z983 := (m.upC 19 1 [18, 23, 3] (by decide))
  have Z985 := (m.upC 19 1 [18, 27, 3] (by decide))
  have Z986 := (m.upC 19 1 [18, 27, 51] (by decide))
  have Z988 := (m.upC 19 1 [17, 23, 27] (by decide))
  have Z992 := (m.upC 19 1 [17, 27, 51] (by decide))
  have Z994 := (m.upC 19 1 [23, 27, 3] (by decide))
  have Z998 := (m.lowC 19 1 [18, 17, 23, 27, 3] (by decide))
  have Z999 := (m.lowC 19 1 [18, 17, 23, 27, 51] (by decide))
  have Z1000 := (m.lowC 19 1 [18, 17, 23, 3, 51] (by decide))
  have Z1001 := (m.lowC 19 1 [18, 17, 27, 3, 51] (by decide))
  have Z1002 := (m.lowC 19 1 [18, 23, 27, 3, 51] (by decide))
  have Z1003 := (m.lowC 19 1 [17, 23, 27, 3, 51] (by decide))
  have Z1004 := (m.sepC 20 (by decide))
  have Z1006 := (m.upC 20 0 [21, 22, 28] (by decide))
  have Z1008 := (m.upC 20 0 [21, 22, 52] (by decide))
  have Z1009 := (m.upC 20 0 [21, 16, 28] (by decide))
  have Z1013 := (m.upC 20 0 [21, 28, 52] (by decide))
  have Z1017 := (m.upC 20 0 [22, 16, 52] (by decide))
  have Z1019 := (m.upC 20 0 [22, 28, 52] (by decide))
  have Z1022 := (m.upC 20 0 [16, 28, 52] (by decide))
  have Z1025 := (m.lowC 20 0 [21, 22, 16, 28, 4] (by decide))
  have Z1027 := (m.lowC 20 0 [21, 22, 16, 4, 52] (by decide))
  have Z1028 := (m.lowC 20 0 [21, 22, 28, 4, 52] (by decide))
  have Z1032 := (m.upC 20 1 [21, 22, 28] (by decide))
  have Z1034 := (m.upC 20 1 [21, 22, 52] (by decide))
  have Z1035 := (m.upC 20 1 [21, 16, 28] (by decide))
  have Z1037 := (m.upC 20 1 [21, 16, 52] (by decide))
  have Z1039 := (m.upC 20 1 [21, 28, 52] (by decide))
  have Z1041 := (m.upC 20 1 [22, 16, 28] (by decide))
  have Z1043 := (m.upC 20 1 [22, 16, 52] (by decide))
  have Z1045 := (m.upC 20 1 [22, 28, 52] (by decide))
  have Z1048 := (m.upC 20 1 [16, 28, 52] (by decide))
  have Z1051 := (m.lowC 20 1 [21, 22, 16, 28, 4] (by decide))
  have Z1053 := (m.lowC 20 1 [21, 22, 16, 4, 52] (by decide))
  have Z1054 := (m.lowC 20 1 [21, 22, 28, 4, 52] (by decide))
  have Z1055 := (m.lowC 20 1 [21, 16, 28, 4, 52] (by decide))
  have Z1057 := (m.sepC 21 (by decide))
  have Z1060 := (m.upC 21 0 [20, 23, 5] (by decide))
  have Z1063 := (m.upC 21 0 [20, 17, 5] (by decide))
  have Z1067 := (m.upC 21 0 [20, 5, 53] (by decide))
  have Z1069 := (m.upC 21 0 [23, 17, 5] (by decide))
  have Z1073 := (m.upC 21 0 [23, 5, 53] (by decide))
  have Z1074 := (m.upC 21 0 [17, 29, 5] (by decide))
  have Z1076 := (m.upC 21 0 [17, 5, 53] (by decide))
  have Z1077 := (m.upC 21 0 [29, 5, 53] (by decide))
  have Z1079 := (m.lowC 21 0 [20, 23, 17, 29, 53] (by decide))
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
  have Z1164 := (m.upC 23 0 [22, 21, 19] (by decide))
  have Z1167 := (m.upC 23 0 [22, 21, 55] (by decide))
  have Z1168 := (m.upC 23 0 [22, 19, 31] (by decide))
  have Z1170 := (m.upC 23 0 [22, 19, 55] (by decide))
  have Z1172 := (m.upC 23 0 [22, 31, 55] (by decide))
  have Z1174 := (m.upC 23 0 [21, 19, 31] (by decide))
  have Z1176 := (m.upC 23 0 [21, 19, 55] (by decide))
  have Z1178 := (m.upC 23 0 [21, 31, 55] (by decide))
  have Z1181 := (m.upC 23 0 [19, 31, 55] (by decide))
  have Z1186 := (m.lowC 23 0 [22, 21, 19, 7, 55] (by decide))
  have Z1193 := (m.upC 23 1 [22, 21, 55] (by decide))
  have Z1196 := (m.upC 23 1 [22, 19, 55] (by decide))
  have Z1202 := (m.upC 23 1 [21, 19, 55] (by decide))
  have Z1210 := (m.lowC 23 1 [22, 21, 19, 31, 7] (by decide))
  have Z1213 := (m.lowC 23 1 [22, 21, 31, 7, 55] (by decide))
  have Z1214 := (m.lowC 23 1 [22, 19, 31, 7, 55] (by decide))
  have Z1215 := (m.lowC 23 1 [21, 19, 31, 7, 55] (by decide))
  have Z1216 := (m.sepC 24 (by decide))
  have Z1220 := (m.upC 24 0 [25, 26, 56] (by decide))
  have Z1223 := (m.upC 24 0 [25, 28, 56] (by decide))
  have Z1225 := (m.upC 24 0 [25, 16, 56] (by decide))
  have Z1226 := (m.upC 24 0 [25, 8, 56] (by decide))
  have Z1229 := (m.upC 24 0 [26, 28, 56] (by decide))
  have Z1231 := (m.upC 24 0 [26, 16, 56] (by decide))
  have Z1232 := (m.upC 24 0 [26, 8, 56] (by decide))
  have Z1234 := (m.upC 24 0 [28, 16, 56] (by decide))
  have Z1235 := (m.upC 24 0 [28, 8, 56] (by decide))
  have Z1255 := (m.upC 24 1 [26, 28, 56] (by decide))
  have Z1257 := (m.upC 24 1 [26, 16, 56] (by decide))
  have Z1258 := (m.upC 24 1 [26, 8, 56] (by decide))
  have Z1260 := (m.upC 24 1 [28, 16, 56] (by decide))
  have Z1261 := (m.upC 24 1 [28, 8, 56] (by decide))
  have Z1263 := (m.lowC 24 1 [25, 26, 28, 16, 8] (by decide))
  have Z1271 := (m.upC 25 0 [24, 27, 17] (by decide))
  have Z1272 := (m.upC 25 0 [24, 27, 9] (by decide))
  have Z1274 := (m.upC 25 0 [24, 29, 17] (by decide))
  have Z1275 := (m.upC 25 0 [24, 29, 9] (by decide))
  have Z1277 := (m.upC 25 0 [24, 17, 9] (by decide))
  have Z1287 := (m.upC 25 0 [29, 17, 57] (by decide))
  have Z1290 := (m.lowC 25 0 [24, 27, 29, 17, 9] (by decide))
  have Z1291 := (m.lowC 25 0 [24, 27, 29, 17, 57] (by decide))
  have Z1292 := (m.lowC 25 0 [24, 27, 29, 9, 57] (by decide))
  have Z1293 := (m.lowC 25 0 [24, 27, 17, 9, 57] (by decide))
  have Z1294 := (m.lowC 25 0 [24, 29, 17, 9, 57] (by decide))
  have Z1295 := (m.lowC 25 0 [27, 29, 17, 9, 57] (by decide))
  have Z1322 := (m.sepC 26 (by decide))
  have Z1336 := (m.upC 26 0 [24, 18, 10] (by decide))
  have Z1339 := (m.upC 26 0 [30, 18, 10] (by decide))
  have Z1343 := (m.lowC 26 0 [27, 24, 30, 18, 10] (by decide))
  have Z1344 := (m.lowC 26 0 [27, 24, 30, 18, 58] (by decide))
  have Z1345 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1346 := (m.lowC 26 0 [27, 24, 18, 10, 58] (by decide))
  have Z1347 := (m.lowC 26 0 [27, 30, 18, 10, 58] (by decide))
  have Z1349 := (m.upC 26 1 [27, 24, 30] (by decide))
  have Z1350 := (m.upC 26 1 [27, 24, 18] (by decide))
  have Z1351 := (m.upC 26 1 [27, 24, 10] (by decide))
  have Z1353 := (m.upC 26 1 [27, 30, 18] (by decide))
  have Z1354 := (m.upC 26 1 [27, 30, 10] (by decide))
  have Z1356 := (m.upC 26 1 [27, 18, 10] (by decide))
  have Z1360 := (m.upC 26 1 [24, 30, 10] (by decide))
  have Z1365 := (m.upC 26 1 [30, 18, 10] (by decide))
  have Z1370 := (m.lowC 26 1 [27, 24, 30, 18, 58] (by decide))
  have Z1371 := (m.lowC 26 1 [27, 24, 30, 10, 58] (by decide))
  have Z1372 := (m.lowC 26 1 [27, 24, 18, 10, 58] (by decide))
  have Z1373 := (m.lowC 26 1 [27, 30, 18, 10, 58] (by decide))
  have Z1374 := (m.lowC 26 1 [24, 30, 18, 10, 58] (by decide))
  have Z1375 := (m.sepC 27 (by decide))
  have Z1376 := (m.upC 27 0 [26, 25, 31] (by decide))
  have Z1377 := (m.upC 27 0 [26, 25, 19] (by decide))
  have Z1378 := (m.upC 27 0 [26, 25, 11] (by decide))
  have Z1380 := (m.upC 27 0 [26, 31, 19] (by decide))
  have Z1381 := (m.upC 27 0 [26, 31, 11] (by decide))
  have Z1383 := (m.upC 27 0 [26, 19, 11] (by decide))
  have Z1386 := (m.upC 27 0 [25, 31, 19] (by decide))
  have Z1387 := (m.upC 27 0 [25, 31, 11] (by decide))
  have Z1389 := (m.upC 27 0 [25, 19, 11] (by decide))
  have Z1392 := (m.upC 27 0 [31, 19, 11] (by decide))
  have Z1409 := (m.upC 27 1 [26, 19, 11] (by decide))
  have Z1410 := (m.upC 27 1 [26, 19, 59] (by decide))
  have Z1411 := (m.upC 27 1 [26, 11, 59] (by decide))
  have Z1421 := (m.upC 27 1 [19, 11, 59] (by decide))
  have Z1422 := (m.lowC 27 1 [26, 25, 31, 19, 11] (by decide))
  have Z1423 := (m.lowC 27 1 [26, 25, 31, 19, 59] (by decide))
  have Z1424 := (m.lowC 27 1 [26, 25, 31, 11, 59] (by decide))
  have Z1427 := (m.lowC 27 1 [25, 31, 19, 11, 59] (by decide))
  have Z1428 := (m.sepC 28 (by decide))
  have Z1430 := (m.upC 28 0 [29, 30, 20] (by decide))
  have Z1431 := (m.upC 28 0 [29, 30, 12] (by decide))
  have Z1436 := (m.upC 28 0 [29, 20, 12] (by decide))
  have Z1442 := (m.upC 28 0 [30, 20, 12] (by decide))
  have Z1449 := (m.lowC 28 0 [29, 30, 24, 20, 12] (by decide))
  have Z1450 := (m.lowC 28 0 [29, 30, 24, 20, 60] (by decide))
  have Z1451 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
  have Z1452 := (m.lowC 28 0 [29, 30, 20, 12, 60] (by decide))
  have Z1453 := (m.lowC 28 0 [29, 24, 20, 12, 60] (by decide))
  have Z1454 := (m.lowC 28 0 [30, 24, 20, 12, 60] (by decide))
  have Z1455 := (m.upC 28 1 [29, 30, 24] (by decide))
  have Z1456 := (m.upC 28 1 [29, 30, 20] (by decide))
  have Z1457 := (m.upC 28 1 [29, 30, 12] (by decide))
  have Z1459 := (m.upC 28 1 [29, 24, 20] (by decide))
  have Z1460 := (m.upC 28 1 [29, 24, 12] (by decide))
  have Z1462 := (m.upC 28 1 [29, 20, 12] (by decide))
  have Z1465 := (m.upC 28 1 [30, 24, 20] (by decide))
  have Z1466 := (m.upC 28 1 [30, 24, 12] (by decide))
  have Z1468 := (m.upC 28 1 [30, 20, 12] (by decide))
  have Z1471 := (m.upC 28 1 [24, 20, 12] (by decide))
  have Z1476 := (m.lowC 28 1 [29, 30, 24, 20, 60] (by decide))
  have Z1477 := (m.lowC 28 1 [29, 30, 24, 12, 60] (by decide))
  have Z1478 := (m.lowC 28 1 [29, 30, 20, 12, 60] (by decide))
  have Z1479 := (m.lowC 28 1 [29, 24, 20, 12, 60] (by decide))
  have Z1480 := (m.lowC 28 1 [30, 24, 20, 12, 60] (by decide))
  have Z1481 := (m.sepC 29 (by decide))
  have Z1482 := (m.upC 29 0 [28, 31, 25] (by decide))
  have Z1483 := (m.upC 29 0 [28, 31, 21] (by decide))
  have Z1484 := (m.upC 29 0 [28, 31, 13] (by decide))
  have Z1486 := (m.upC 29 0 [28, 25, 21] (by decide))
  have Z1487 := (m.upC 29 0 [28, 25, 13] (by decide))
  have Z1492 := (m.upC 29 0 [31, 25, 21] (by decide))
  have Z1493 := (m.upC 29 0 [31, 25, 13] (by decide))
  have Z1516 := (m.upC 29 1 [28, 21, 61] (by decide))
  have Z1517 := (m.upC 29 1 [28, 13, 61] (by decide))
  have Z1528 := (m.lowC 29 1 [28, 31, 25, 21, 13] (by decide))
  have Z1529 := (m.lowC 29 1 [28, 31, 25, 21, 61] (by decide))
  have Z1530 := (m.lowC 29 1 [28, 31, 25, 13, 61] (by decide))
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
  have Z1547 := (m.upC 30 0 [28, 26, 62] (by decide))
  have Z1549 := (m.upC 30 0 [28, 22, 62] (by decide))
  have Z1550 := (m.upC 30 0 [28, 14, 62] (by decide))
  have Z1553 := (m.upC 30 0 [26, 14, 62] (by decide))
  have Z1560 := (m.lowC 30 0 [28, 26, 22, 14, 62] (by decide))
  have Z1571 := (m.upC 30 1 [28, 26, 22] (by decide))
  have Z1572 := (m.upC 30 1 [28, 26, 14] (by decide))
  have Z1573 := (m.upC 30 1 [28, 26, 62] (by decide))
  have Z1575 := (m.upC 30 1 [28, 22, 62] (by decide))
  have Z1576 := (m.upC 30 1 [28, 14, 62] (by decide))
  have Z1578 := (m.upC 30 1 [26, 22, 62] (by decide))
  have Z1579 := (m.upC 30 1 [26, 14, 62] (by decide))
  have Z1581 := (m.lowC 30 1 [31, 28, 26, 22, 14] (by decide))
  have Z1582 := (m.lowC 30 1 [31, 28, 26, 22, 62] (by decide))
  have Z1583 := (m.lowC 30 1 [31, 28, 26, 14, 62] (by decide))
  have Z1584 := (m.lowC 30 1 [31, 28, 22, 14, 62] (by decide))
  have Z1585 := (m.lowC 30 1 [31, 26, 22, 14, 62] (by decide))
  have Z1587 := (m.sepC 31 (by decide))
  have Z1589 := (m.upC 31 0 [30, 29, 23] (by decide))
  have Z1590 := (m.upC 31 0 [30, 29, 15] (by decide))
  have Z1591 := (m.upC 31 0 [30, 29, 63] (by decide))
  have Z1592 := (m.upC 31 0 [30, 27, 23] (by decide))
  have Z1593 := (m.upC 31 0 [30, 27, 15] (by decide))
  have Z1595 := (m.upC 31 0 [30, 23, 15] (by decide))
  have Z1596 := (m.upC 31 0 [30, 23, 63] (by decide))
  have Z1597 := (m.upC 31 0 [30, 15, 63] (by decide))
  have Z1601 := (m.upC 31 0 [29, 23, 15] (by decide))
  have Z1608 := (m.lowC 31 0 [30, 29, 27, 23, 15] (by decide))
  have Z1609 := (m.lowC 31 0 [30, 29, 27, 23, 63] (by decide))
  have Z1610 := (m.lowC 31 0 [30, 29, 27, 15, 63] (by decide))
  have Z1611 := (m.lowC 31 0 [30, 29, 23, 15, 63] (by decide))
  have Z1612 := (m.lowC 31 0 [30, 27, 23, 15, 63] (by decide))
  have Z1613 := (m.lowC 31 0 [29, 27, 23, 15, 63] (by decide))
  have Z1640 := (m.sepC 32 (by decide))
  have Z1644 := (m.upC 32 0 [33, 34, 0] (by decide))
  have Z1647 := (m.upC 32 0 [33, 36, 0] (by decide))
  have Z1650 := (m.upC 32 0 [33, 48, 0] (by decide))
  have Z1653 := (m.upC 32 0 [34, 36, 0] (by decide))
  have Z1656 := (m.upC 32 0 [34, 48, 0] (by decide))
  have Z1659 := (m.upC 32 0 [36, 48, 0] (by decide))
  have Z1661 := (m.lowC 32 0 [33, 34, 36, 40, 48] (by decide))
  have Z1670 := (m.upC 32 1 [33, 34, 0] (by decide))
  have Z1673 := (m.upC 32 1 [33, 36, 0] (by decide))
  have Z1675 := (m.upC 32 1 [33, 40, 0] (by decide))
  have Z1676 := (m.upC 32 1 [33, 48, 0] (by decide))
  have Z1679 := (m.upC 32 1 [34, 36, 0] (by decide))
  have Z1681 := (m.upC 32 1 [34, 40, 0] (by decide))
  have Z1682 := (m.upC 32 1 [34, 48, 0] (by decide))
  have Z1684 := (m.upC 32 1 [36, 40, 0] (by decide))
  have Z1685 := (m.upC 32 1 [36, 48, 0] (by decide))
  have Z1687 := (m.lowC 32 1 [33, 34, 36, 40, 48] (by decide))
  have Z1693 := (m.sepC 33 (by decide))
  have Z1698 := (m.upC 33 0 [32, 37, 41] (by decide))
  have Z1699 := (m.upC 33 0 [32, 37, 49] (by decide))
  have Z1701 := (m.upC 33 0 [32, 41, 49] (by decide))
  have Z1710 := (m.upC 33 0 [37, 41, 49] (by decide))
  have Z1715 := (m.lowC 33 0 [32, 35, 37, 41, 1] (by decide))
  have Z1716 := (m.lowC 33 0 [32, 35, 37, 49, 1] (by decide))
  have Z1720 := (m.upC 33 1 [32, 35, 37] (by decide))
  have Z1721 := (m.upC 33 1 [32, 35, 41] (by decide))
  have Z1722 := (m.upC 33 1 [32, 35, 49] (by decide))
  have Z1725 := (m.upC 33 1 [32, 37, 49] (by decide))
  have Z1727 := (m.upC 33 1 [32, 41, 49] (by decide))
  have Z1730 := (m.upC 33 1 [35, 37, 41] (by decide))
  have Z1731 := (m.upC 33 1 [35, 37, 49] (by decide))
  have Z1733 := (m.upC 33 1 [35, 41, 49] (by decide))
  have Z1736 := (m.upC 33 1 [37, 41, 49] (by decide))
  have Z1744 := (m.lowC 33 1 [32, 37, 41, 49, 1] (by decide))
  have Z1746 := (m.sepC 34 (by decide))
  have Z1757 := (m.upC 34 0 [32, 38, 42] (by decide))
  have Z1758 := (m.upC 34 0 [32, 38, 50] (by decide))
  have Z1760 := (m.upC 34 0 [32, 42, 50] (by decide))
  have Z1763 := (m.upC 34 0 [38, 42, 50] (by decide))
  have Z1768 := (m.lowC 34 0 [35, 32, 38, 42, 2] (by decide))
  have Z1769 := (m.lowC 34 0 [35, 32, 38, 50, 2] (by decide))
  have Z1773 := (m.upC 34 1 [35, 32, 38] (by decide))
  have Z1774 := (m.upC 34 1 [35, 32, 42] (by decide))
  have Z1775 := (m.upC 34 1 [35, 32, 50] (by decide))
  have Z1777 := (m.upC 34 1 [35, 38, 42] (by decide))
  have Z1778 := (m.upC 34 1 [35, 38, 50] (by decide))
  have Z1780 := (m.upC 34 1 [35, 42, 50] (by decide))
  have Z1784 := (m.upC 34 1 [32, 38, 50] (by decide))
  have Z1786 := (m.upC 34 1 [32, 42, 50] (by decide))
  have Z1789 := (m.upC 34 1 [38, 42, 50] (by decide))
  have Z1798 := (m.lowC 34 1 [32, 38, 42, 50, 2] (by decide))
  have Z1799 := (m.sepC 35 (by decide))
  have Z1826 := (m.upC 35 1 [34, 33, 39] (by decide))
  have Z1827 := (m.upC 35 1 [34, 33, 43] (by decide))
  have Z1828 := (m.upC 35 1 [34, 33, 51] (by decide))
  have Z1829 := (m.upC 35 1 [34, 33, 3] (by decide))
  have Z1830 := (m.upC 35 1 [34, 39, 43] (by decide))
  have Z1832 := (m.upC 35 1 [34, 39, 3] (by decide))
  have Z1833 := (m.upC 35 1 [34, 43, 51] (by decide))
  have Z1834 := (m.upC 35 1 [34, 43, 3] (by decide))
  have Z1835 := (m.upC 35 1 [34, 51, 3] (by decide))
  have Z1836 := (m.upC 35 1 [33, 39, 43] (by decide))
  have Z1837 := (m.upC 35 1 [33, 39, 51] (by decide))
  have Z1838 := (m.upC 35 1 [33, 39, 3] (by decide))
  have Z1839 := (m.upC 35 1 [33, 43, 51] (by decide))
  have Z1840 := (m.upC 35 1 [33, 43, 3] (by decide))
  have Z1841 := (m.upC 35 1 [33, 51, 3] (by decide))
  have Z1843 := (m.upC 35 1 [39, 43, 3] (by decide))
  have Z1846 := (m.lowC 35 1 [34, 33, 39, 43, 51] (by decide))
  have Z1847 := (m.lowC 35 1 [34, 33, 39, 43, 3] (by decide))
  have Z1848 := (m.lowC 35 1 [34, 33, 39, 51, 3] (by decide))
  have Z1849 := (m.lowC 35 1 [34, 33, 43, 51, 3] (by decide))
  have Z1850 := (m.lowC 35 1 [34, 39, 43, 51, 3] (by decide))
  have Z1851 := (m.lowC 35 1 [33, 39, 43, 51, 3] (by decide))
  have Z1852 := (m.sepC 36 (by decide))
  have Z1853 := (m.upC 36 0 [37, 38, 32] (by decide))
  have Z1857 := (m.upC 36 0 [37, 32, 44] (by decide))
  have Z1858 := (m.upC 36 0 [37, 32, 52] (by decide))
  have Z1860 := (m.upC 36 0 [37, 44, 52] (by decide))
  have Z1863 := (m.upC 36 0 [38, 32, 44] (by decide))
  have Z1864 := (m.upC 36 0 [38, 32, 52] (by decide))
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
  have Z1890 := (m.upC 36 1 [38, 32, 52] (by decide))
  have Z1892 := (m.upC 36 1 [38, 44, 52] (by decide))
  have Z1895 := (m.upC 36 1 [32, 44, 52] (by decide))
  have Z1900 := (m.lowC 36 1 [37, 38, 32, 44, 4] (by decide))
  have Z1901 := (m.lowC 36 1 [37, 38, 32, 52, 4] (by decide))
  have Z1902 := (m.lowC 36 1 [37, 38, 44, 52, 4] (by decide))
  have Z1903 := (m.lowC 36 1 [37, 32, 44, 52, 4] (by decide))
  have Z1904 := (m.lowC 36 1 [38, 32, 44, 52, 4] (by decide))
  have Z1905 := (m.sepC 37 (by decide))
  have Z1909 := (m.upC 37 0 [36, 39, 5] (by decide))
  have Z1912 := (m.upC 37 0 [36, 33, 5] (by decide))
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
  have Z1968 := (m.upC 38 0 [39, 54, 6] (by decide))
  have Z1971 := (m.upC 38 0 [36, 34, 6] (by decide))
  have Z1974 := (m.upC 38 0 [36, 54, 6] (by decide))
  have Z1977 := (m.upC 38 0 [34, 54, 6] (by decide))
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
  have Z2019 := (m.upC 39 0 [38, 47, 55] (by decide))
  have Z2025 := (m.upC 39 0 [37, 47, 55] (by decide))
  have Z2034 := (m.lowC 39 0 [38, 37, 35, 55, 7] (by decide))
  have Z2038 := (m.upC 39 1 [38, 37, 35] (by decide))
  have Z2043 := (m.upC 39 1 [38, 35, 55] (by decide))
  have Z2049 := (m.upC 39 1 [37, 35, 55] (by decide))
  have Z2061 := (m.lowC 39 1 [38, 37, 47, 55, 7] (by decide))
  have Z2093 := (m.upC 40 1 [41, 42, 56] (by decide))
  have Z2096 := (m.upC 40 1 [41, 44, 56] (by decide))
  have Z2098 := (m.upC 40 1 [41, 32, 56] (by decide))
  have Z2100 := (m.upC 40 1 [41, 56, 8] (by decide))
  have Z2102 := (m.upC 40 1 [42, 44, 56] (by decide))
  have Z2104 := (m.upC 40 1 [42, 32, 56] (by decide))
  have Z2106 := (m.upC 40 1 [42, 56, 8] (by decide))
  have Z2107 := (m.upC 40 1 [44, 32, 56] (by decide))
  have Z2109 := (m.upC 40 1 [44, 56, 8] (by decide))
  have Z2112 := (m.lowC 40 1 [41, 42, 44, 32, 8] (by decide))
  have Z2117 := (m.sepC 41 (by decide))
  have Z2132 := (m.upC 41 0 [43, 33, 9] (by decide))
  have Z2135 := (m.upC 41 0 [45, 33, 9] (by decide))
  have Z2138 := (m.lowC 41 0 [40, 43, 45, 33, 57] (by decide))
  have Z2139 := (m.lowC 41 0 [40, 43, 45, 33, 9] (by decide))
  have Z2140 := (m.lowC 41 0 [40, 43, 45, 57, 9] (by decide))
  have Z2141 := (m.lowC 41 0 [40, 43, 33, 57, 9] (by decide))
  have Z2142 := (m.lowC 41 0 [40, 45, 33, 57, 9] (by decide))
  have Z2145 := (m.upC 41 1 [40, 43, 33] (by decide))
  have Z2147 := (m.upC 41 1 [40, 43, 9] (by decide))
  have Z2148 := (m.upC 41 1 [40, 45, 33] (by decide))
  have Z2150 := (m.upC 41 1 [40, 45, 9] (by decide))
  have Z2154 := (m.upC 41 1 [43, 45, 33] (by decide))
  have Z2156 := (m.upC 41 1 [43, 45, 9] (by decide))
  have Z2161 := (m.upC 41 1 [45, 33, 9] (by decide))
  have Z2164 := (m.lowC 41 1 [40, 43, 45, 33, 57] (by decide))
  have Z2166 := (m.lowC 41 1 [40, 43, 45, 57, 9] (by decide))
  have Z2167 := (m.lowC 41 1 [40, 43, 33, 57, 9] (by decide))
  have Z2168 := (m.lowC 41 1 [40, 45, 33, 57, 9] (by decide))
  have Z2169 := (m.lowC 41 1 [43, 45, 33, 57, 9] (by decide))
  have Z2170 := (m.sepC 42 (by decide))
  have Z2191 := (m.lowC 42 0 [43, 40, 46, 34, 58] (by decide))
  have Z2192 := (m.lowC 42 0 [43, 40, 46, 34, 10] (by decide))
  have Z2193 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
  have Z2194 := (m.lowC 42 0 [43, 40, 34, 58, 10] (by decide))
  have Z2195 := (m.lowC 42 0 [43, 46, 34, 58, 10] (by decide))
  have Z2196 := (m.lowC 42 0 [40, 46, 34, 58, 10] (by decide))
  have Z2197 := (m.upC 42 1 [43, 40, 46] (by decide))
  have Z2209 := (m.upC 42 1 [40, 46, 10] (by decide))
  have Z2211 := (m.upC 42 1 [40, 34, 10] (by decide))
  have Z2214 := (m.upC 42 1 [46, 34, 10] (by decide))
  have Z2217 := (m.lowC 42 1 [43, 40, 46, 34, 58] (by decide))
  have Z2219 := (m.lowC 42 1 [43, 40, 46, 58, 10] (by decide))
  have Z2220 := (m.lowC 42 1 [43, 40, 34, 58, 10] (by decide))
  have Z2221 := (m.lowC 42 1 [43, 46, 34, 58, 10] (by decide))
  have Z2222 := (m.lowC 42 1 [40, 46, 34, 58, 10] (by decide))
  have Z2223 := (m.sepC 43 (by decide))
  have Z2224 := (m.upC 43 0 [42, 41, 47] (by decide))
  have Z2227 := (m.upC 43 0 [42, 41, 11] (by decide))
  have Z2230 := (m.upC 43 0 [42, 47, 11] (by decide))
  have Z2236 := (m.upC 43 0 [41, 47, 11] (by decide))
  have Z2251 := (m.upC 43 1 [42, 41, 35] (by decide))
  have Z2252 := (m.upC 43 1 [42, 41, 59] (by decide))
  have Z2253 := (m.upC 43 1 [42, 41, 11] (by decide))
  have Z2257 := (m.upC 43 1 [42, 35, 59] (by decide))
  have Z2258 := (m.upC 43 1 [42, 35, 11] (by decide))
  have Z2259 := (m.upC 43 1 [42, 59, 11] (by decide))
  have Z2263 := (m.upC 43 1 [41, 35, 59] (by decide))
  have Z2264 := (m.upC 43 1 [41, 35, 11] (by decide))
  have Z2265 := (m.upC 43 1 [41, 59, 11] (by decide))
  have Z2269 := (m.upC 43 1 [35, 59, 11] (by decide))
  have Z2272 := (m.lowC 43 1 [42, 41, 47, 59, 11] (by decide))
  have Z2276 := (m.sepC 44 (by decide))
  have Z2285 := (m.upC 44 0 [45, 36, 12] (by decide))
  have Z2297 := (m.lowC 44 0 [45, 46, 40, 36, 60] (by decide))
  have Z2298 := (m.lowC 44 0 [45, 46, 40, 36, 12] (by decide))
  have Z2299 := (m.lowC 44 0 [45, 46, 40, 60, 12] (by decide))
  have Z2300 := (m.lowC 44 0 [45, 46, 36, 60, 12] (by decide))
  have Z2301 := (m.lowC 44 0 [45, 40, 36, 60, 12] (by decide))
  have Z2302 := (m.lowC 44 0 [46, 40, 36, 60, 12] (by decide))
  have Z2303 := (m.upC 44 1 [45, 46, 40] (by decide))
  have Z2304 := (m.upC 44 1 [45, 46, 36] (by decide))
  have Z2306 := (m.upC 44 1 [45, 46, 12] (by decide))
  have Z2307 := (m.upC 44 1 [45, 40, 36] (by decide))
  have Z2309 := (m.upC 44 1 [45, 40, 12] (by decide))
  have Z2311 := (m.upC 44 1 [45, 36, 12] (by decide))
  have Z2315 := (m.upC 44 1 [46, 40, 12] (by decide))
  have Z2317 := (m.upC 44 1 [46, 36, 12] (by decide))
  have Z2320 := (m.upC 44 1 [40, 36, 12] (by decide))
  have Z2323 := (m.lowC 44 1 [45, 46, 40, 36, 60] (by decide))
  have Z2325 := (m.lowC 44 1 [45, 46, 40, 60, 12] (by decide))
  have Z2326 := (m.lowC 44 1 [45, 46, 36, 60, 12] (by decide))
  have Z2327 := (m.lowC 44 1 [45, 40, 36, 60, 12] (by decide))
  have Z2328 := (m.lowC 44 1 [46, 40, 36, 60, 12] (by decide))
  have Z2329 := (m.sepC 45 (by decide))
  have Z2330 := (m.upC 45 0 [44, 47, 41] (by decide))
  have Z2331 := (m.upC 45 0 [44, 47, 37] (by decide))
  have Z2333 := (m.upC 45 0 [44, 47, 13] (by decide))
  have Z2334 := (m.upC 45 0 [44, 41, 37] (by decide))
  have Z2336 := (m.upC 45 0 [44, 41, 13] (by decide))
  have Z2340 := (m.upC 45 0 [47, 41, 37] (by decide))
  have Z2342 := (m.upC 45 0 [47, 41, 13] (by decide))
  have Z2354 := (m.lowC 45 0 [44, 41, 37, 61, 13] (by decide))
  have Z2360 := (m.upC 45 1 [44, 41, 37] (by decide))
  have Z2361 := (m.upC 45 1 [44, 41, 61] (by decide))
  have Z2362 := (m.upC 45 1 [44, 41, 13] (by decide))
  have Z2363 := (m.upC 45 1 [44, 37, 61] (by decide))
  have Z2365 := (m.upC 45 1 [44, 61, 13] (by decide))
  have Z2372 := (m.upC 45 1 [41, 37, 61] (by decide))
  have Z2374 := (m.upC 45 1 [41, 61, 13] (by decide))
  have Z2376 := (m.lowC 45 1 [44, 47, 41, 37, 61] (by decide))
  have Z2377 := (m.lowC 45 1 [44, 47, 41, 37, 13] (by decide))
  have Z2378 := (m.lowC 45 1 [44, 47, 41, 61, 13] (by decide))
  have Z2379 := (m.lowC 45 1 [44, 47, 37, 61, 13] (by decide))
  have Z2381 := (m.lowC 45 1 [47, 41, 37, 61, 13] (by decide))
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
  have Z2446 := (m.upC 47 0 [45, 43, 39] (by decide))
  have Z2447 := (m.upC 47 0 [45, 43, 63] (by decide))
  have Z2448 := (m.upC 47 0 [45, 43, 15] (by decide))
  have Z2450 := (m.upC 47 0 [45, 39, 15] (by decide))
  have Z2453 := (m.upC 47 0 [43, 39, 15] (by decide))
  have Z2456 := (m.lowC 47 0 [46, 45, 43, 39, 63] (by decide))
  have Z2457 := (m.lowC 47 0 [46, 45, 43, 39, 15] (by decide))
  have Z2458 := (m.lowC 47 0 [46, 45, 43, 63, 15] (by decide))
  have Z2459 := (m.lowC 47 0 [46, 45, 39, 63, 15] (by decide))
  have Z2460 := (m.lowC 47 0 [46, 43, 39, 63, 15] (by decide))
  have Z2461 := (m.lowC 47 0 [45, 43, 39, 63, 15] (by decide))
  have Z2488 := (m.sepC 48 (by decide))
  have Z2490 := (m.upC 48 0 [49, 50, 56] (by decide))
  have Z2493 := (m.upC 48 0 [49, 52, 56] (by decide))
  have Z2496 := (m.upC 48 0 [49, 56, 32] (by decide))
  have Z2497 := (m.upC 48 0 [49, 56, 16] (by decide))
  have Z2499 := (m.upC 48 0 [50, 52, 56] (by decide))
  have Z2502 := (m.upC 48 0 [50, 56, 32] (by decide))
  have Z2503 := (m.upC 48 0 [50, 56, 16] (by decide))
  have Z2505 := (m.upC 48 0 [52, 56, 32] (by decide))
  have Z2506 := (m.upC 48 0 [52, 56, 16] (by decide))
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
  have Z2547 := (m.upC 49 0 [48, 53, 33] (by decide))
  have Z2548 := (m.upC 49 0 [48, 53, 17] (by decide))
  have Z2551 := (m.upC 49 0 [48, 33, 17] (by decide))
  have Z2553 := (m.upC 49 0 [51, 53, 33] (by decide))
  have Z2557 := (m.upC 49 0 [51, 33, 17] (by decide))
  have Z2560 := (m.upC 49 0 [53, 33, 17] (by decide))
  have Z2562 := (m.lowC 49 0 [48, 51, 53, 57, 33] (by decide))
  have Z2563 := (m.lowC 49 0 [48, 51, 53, 57, 17] (by decide))
  have Z2564 := (m.lowC 49 0 [48, 51, 53, 33, 17] (by decide))
  have Z2565 := (m.lowC 49 0 [48, 51, 57, 33, 17] (by decide))
  have Z2566 := (m.lowC 49 0 [48, 53, 57, 33, 17] (by decide))
  have Z2567 := (m.lowC 49 0 [51, 53, 57, 33, 17] (by decide))
  have Z2568 := (m.upC 49 1 [48, 51, 53] (by decide))
  have Z2570 := (m.upC 49 1 [48, 51, 33] (by decide))
  have Z2573 := (m.upC 49 1 [48, 53, 33] (by decide))
  have Z2579 := (m.upC 49 1 [51, 53, 33] (by decide))
  have Z2580 := (m.upC 49 1 [51, 53, 17] (by decide))
  have Z2583 := (m.upC 49 1 [51, 33, 17] (by decide))
  have Z2586 := (m.upC 49 1 [53, 33, 17] (by decide))
  have Z2588 := (m.lowC 49 1 [48, 51, 53, 57, 33] (by decide))
  have Z2589 := (m.lowC 49 1 [48, 51, 53, 57, 17] (by decide))
  have Z2591 := (m.lowC 49 1 [48, 51, 57, 33, 17] (by decide))
  have Z2592 := (m.lowC 49 1 [48, 53, 57, 33, 17] (by decide))
  have Z2593 := (m.lowC 49 1 [51, 53, 57, 33, 17] (by decide))
  have Z2594 := (m.sepC 50 (by decide))
  have Z2597 := (m.upC 50 0 [51, 48, 34] (by decide))
  have Z2598 := (m.upC 50 0 [51, 48, 18] (by decide))
  have Z2600 := (m.upC 50 0 [51, 54, 34] (by decide))
  have Z2604 := (m.upC 50 0 [51, 34, 18] (by decide))
  have Z2606 := (m.upC 50 0 [48, 54, 34] (by decide))
  have Z2607 := (m.upC 50 0 [48, 54, 18] (by decide))
  have Z2613 := (m.upC 50 0 [54, 34, 18] (by decide))
  have Z2615 := (m.lowC 50 0 [51, 48, 54, 58, 34] (by decide))
  have Z2616 := (m.lowC 50 0 [51, 48, 54, 58, 18] (by decide))
  have Z2617 := (m.lowC 50 0 [51, 48, 54, 34, 18] (by decide))
  have Z2618 := (m.lowC 50 0 [51, 48, 58, 34, 18] (by decide))
  have Z2619 := (m.lowC 50 0 [51, 54, 58, 34, 18] (by decide))
  have Z2620 := (m.lowC 50 0 [48, 54, 58, 34, 18] (by decide))
  have Z2623 := (m.upC 50 1 [51, 48, 34] (by decide))
  have Z2626 := (m.upC 50 1 [51, 54, 34] (by decide))
  have Z2627 := (m.upC 50 1 [51, 54, 18] (by decide))
  have Z2632 := (m.upC 50 1 [48, 54, 34] (by decide))
  have Z2636 := (m.upC 50 1 [48, 34, 18] (by decide))
  have Z2639 := (m.upC 50 1 [54, 34, 18] (by decide))
  have Z2641 := (m.lowC 50 1 [51, 48, 54, 58, 34] (by decide))
  have Z2642 := (m.lowC 50 1 [51, 48, 54, 58, 18] (by decide))
  have Z2644 := (m.lowC 50 1 [51, 48, 58, 34, 18] (by decide))
  have Z2645 := (m.lowC 50 1 [51, 54, 58, 34, 18] (by decide))
  have Z2646 := (m.lowC 50 1 [48, 54, 58, 34, 18] (by decide))
  have Z2647 := (m.sepC 51 (by decide))
  have Z2648 := (m.upC 51 0 [50, 49, 55] (by decide))
  have Z2651 := (m.upC 51 0 [50, 49, 19] (by decide))
  have Z2654 := (m.upC 51 0 [50, 55, 19] (by decide))
  have Z2660 := (m.upC 51 0 [49, 55, 19] (by decide))
  have Z2671 := (m.lowC 51 0 [50, 49, 59, 35, 19] (by decide))
  have Z2672 := (m.lowC 51 0 [50, 55, 59, 35, 19] (by decide))
  have Z2673 := (m.lowC 51 0 [49, 55, 59, 35, 19] (by decide))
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
  have Z2695 := (m.lowC 51 1 [50, 49, 55, 59, 19] (by decide))
  have Z2700 := (m.sepC 52 (by decide))
  have Z2701 := (m.upC 52 0 [53, 54, 48] (by decide))
  have Z2702 := (m.upC 52 0 [53, 54, 60] (by decide))
  have Z2703 := (m.upC 52 0 [53, 54, 36] (by decide))
  have Z2704 := (m.upC 52 0 [53, 54, 20] (by decide))
  have Z2706 := (m.upC 52 0 [53, 48, 36] (by decide))
  have Z2709 := (m.upC 52 0 [53, 60, 20] (by decide))
  have Z2710 := (m.upC 52 0 [53, 36, 20] (by decide))
  have Z2712 := (m.upC 52 0 [54, 48, 36] (by decide))
  have Z2713 := (m.upC 52 0 [54, 48, 20] (by decide))
  have Z2716 := (m.upC 52 0 [54, 36, 20] (by decide))
  have Z2721 := (m.lowC 52 0 [53, 54, 48, 60, 36] (by decide))
  have Z2722 := (m.lowC 52 0 [53, 54, 48, 60, 20] (by decide))
  have Z2723 := (m.lowC 52 0 [53, 54, 48, 36, 20] (by decide))
  have Z2724 := (m.lowC 52 0 [53, 54, 60, 36, 20] (by decide))
  have Z2725 := (m.lowC 52 0 [53, 48, 60, 36, 20] (by decide))
  have Z2726 := (m.lowC 52 0 [54, 48, 60, 36, 20] (by decide))
  have Z2727 := (m.upC 52 1 [53, 54, 48] (by decide))
  have Z2729 := (m.upC 52 1 [53, 54, 36] (by decide))
  have Z2730 := (m.upC 52 1 [53, 54, 20] (by decide))
  have Z2732 := (m.upC 52 1 [53, 48, 36] (by decide))
  have Z2733 := (m.upC 52 1 [53, 48, 20] (by decide))
  have Z2736 := (m.upC 52 1 [53, 36, 20] (by decide))
  have Z2738 := (m.upC 52 1 [54, 48, 36] (by decide))
  have Z2739 := (m.upC 52 1 [54, 48, 20] (by decide))
  have Z2742 := (m.upC 52 1 [54, 36, 20] (by decide))
  have Z2745 := (m.upC 52 1 [48, 36, 20] (by decide))
  have Z2747 := (m.lowC 52 1 [53, 54, 48, 60, 36] (by decide))
  have Z2748 := (m.lowC 52 1 [53, 54, 48, 60, 20] (by decide))
  have Z2750 := (m.lowC 52 1 [53, 54, 60, 36, 20] (by decide))
  have Z2751 := (m.lowC 52 1 [53, 48, 60, 36, 20] (by decide))
  have Z2752 := (m.lowC 52 1 [54, 48, 60, 36, 20] (by decide))
  have Z2753 := (m.sepC 53 (by decide))
  have Z2754 := (m.upC 53 0 [52, 55, 49] (by decide))
  have Z2756 := (m.upC 53 0 [52, 55, 37] (by decide))
  have Z2757 := (m.upC 53 0 [52, 55, 21] (by decide))
  have Z2759 := (m.upC 53 0 [52, 49, 37] (by decide))
  have Z2760 := (m.upC 53 0 [52, 49, 21] (by decide))
  have Z2765 := (m.upC 53 0 [55, 49, 37] (by decide))
  have Z2766 := (m.upC 53 0 [55, 49, 21] (by decide))
  have Z2777 := (m.lowC 53 0 [52, 55, 61, 37, 21] (by decide))
  have Z2778 := (m.lowC 53 0 [52, 49, 61, 37, 21] (by decide))
  have Z2779 := (m.lowC 53 0 [55, 49, 61, 37, 21] (by decide))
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
  have Z2802 := (m.lowC 53 1 [52, 55, 49, 37, 21] (by decide))
  have Z2803 := (m.lowC 53 1 [52, 55, 61, 37, 21] (by decide))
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
  have Z2853 := (m.lowC 54 1 [55, 52, 50, 62, 38] (by decide))
  have Z2854 := (m.lowC 54 1 [55, 52, 50, 62, 22] (by decide))
  have Z2855 := (m.lowC 54 1 [55, 52, 50, 38, 22] (by decide))
  have Z2856 := (m.lowC 54 1 [55, 52, 62, 38, 22] (by decide))
  have Z2857 := (m.lowC 54 1 [55, 50, 62, 38, 22] (by decide))
  have Z2858 := (m.lowC 54 1 [52, 50, 62, 38, 22] (by decide))
  have Z2859 := (m.sepC 55 (by decide))
  have Z2862 := (m.upC 55 0 [54, 53, 39] (by decide))
  have Z2863 := (m.upC 55 0 [54, 53, 23] (by decide))
  have Z2866 := (m.upC 55 0 [54, 51, 23] (by decide))
  have Z2869 := (m.upC 55 0 [54, 39, 23] (by decide))
  have Z2874 := (m.upC 55 0 [53, 63, 23] (by decide))
  have Z2875 := (m.upC 55 0 [53, 39, 23] (by decide))
  have Z2878 := (m.upC 55 0 [51, 39, 23] (by decide))
  have Z2880 := (m.lowC 55 0 [54, 53, 51, 63, 39] (by decide))
  have Z2881 := (m.lowC 55 0 [54, 53, 51, 63, 23] (by decide))
  have Z2882 := (m.lowC 55 0 [54, 53, 51, 39, 23] (by decide))
  have Z2883 := (m.lowC 55 0 [54, 53, 63, 39, 23] (by decide))
  have Z2884 := (m.lowC 55 0 [54, 51, 63, 39, 23] (by decide))
  have Z2885 := (m.lowC 55 0 [53, 51, 63, 39, 23] (by decide))
  have Z2886 := (m.upC 55 1 [54, 53, 51] (by decide))
  have Z2888 := (m.upC 55 1 [54, 53, 39] (by decide))
  have Z2889 := (m.upC 55 1 [54, 53, 23] (by decide))
  have Z2906 := (m.lowC 55 1 [54, 53, 51, 63, 39] (by decide))
  have Z2907 := (m.lowC 55 1 [54, 53, 51, 63, 23] (by decide))
  have Z2908 := (m.lowC 55 1 [54, 53, 51, 39, 23] (by decide))
  have Z2909 := (m.lowC 55 1 [54, 53, 63, 39, 23] (by decide))
  have Z2910 := (m.lowC 55 1 [54, 51, 63, 39, 23] (by decide))
  have Z2911 := (m.lowC 55 1 [53, 51, 63, 39, 23] (by decide))
  have Z2912 := (m.pinC 56 0 (by decide))
  have Z2913 := (m.pinC 56 1 (by decide))
  have Z2915 := (m.upC 56 0 [57, 60] (by decide))
  have Z2916 := (m.upC 56 0 [57, 48] (by decide))
  have Z2918 := (m.upC 56 0 [57, 24] (by decide))
  have Z2923 := (m.upC 56 0 [60, 48] (by decide))
  have Z2925 := (m.upC 56 0 [60, 24] (by decide))
  have Z2927 := (m.upC 56 0 [48, 24] (by decide))
  have Z2929 := (m.lowC 56 0 [57, 58, 60, 48, 40, 24] (by decide))
  have Z2942 := (m.upC 56 1 [48, 40] (by decide))
  have Z2943 := (m.upC 56 1 [48, 24] (by decide))
  have Z2944 := (m.upC 56 1 [40, 24] (by decide))
  have Z2945 := (m.lowC 56 1 [57, 58, 60, 48, 40, 24] (by decide))
  have Z2954 := (m.upC 57 0 [56, 49, 41] (by decide))
  have Z2955 := (m.upC 57 0 [56, 49, 25] (by decide))
  have Z2956 := (m.upC 57 0 [56, 41, 25] (by decide))
  have Z3098 := (m.upC 59 1 [51, 43, 27] (by decide))
  have Z3099 := (m.lowC 59 1 [58, 57, 63, 51, 43] (by decide))
  have Z3100 := (m.lowC 59 1 [58, 57, 63, 51, 27] (by decide))
  have Z3101 := (m.lowC 59 1 [58, 57, 63, 43, 27] (by decide))
  have Z3102 := (m.lowC 59 1 [58, 57, 51, 43, 27] (by decide))
  have Z3104 := (m.lowC 59 1 [57, 63, 51, 43, 27] (by decide))
  have Z3116 := (m.upC 60 0 [62, 56, 52] (by decide))
  have Z3117 := (m.upC 60 0 [62, 56, 44] (by decide))
  have Z3118 := (m.upC 60 0 [62, 56, 28] (by decide))
  have Z3122 := (m.upC 60 0 [56, 52, 44] (by decide))
  have Z3123 := (m.upC 60 0 [56, 52, 28] (by decide))
  have Z3124 := (m.upC 60 0 [56, 44, 28] (by decide))
  have Z3129 := (m.lowC 60 0 [61, 62, 52, 44, 28] (by decide))
  have Z3204 := (m.upC 61 1 [53, 45, 29] (by decide))
  have Z3205 := (m.lowC 61 1 [60, 63, 57, 53, 45] (by decide))
  have Z3206 := (m.lowC 61 1 [60, 63, 57, 53, 29] (by decide))
  have Z3207 := (m.lowC 61 1 [60, 63, 57, 45, 29] (by decide))
  have Z3209 := (m.lowC 61 1 [60, 57, 53, 45, 29] (by decide))
  have Z3210 := (m.lowC 61 1 [63, 57, 53, 45, 29] (by decide))
  have Z3211 := (m.sepC 62 (by decide))
  have Z3232 := (m.lowC 62 0 [63, 60, 58, 54, 46] (by decide))
  have Z3233 := (m.lowC 62 0 [63, 60, 58, 54, 30] (by decide))
  have Z3234 := (m.lowC 62 0 [63, 60, 58, 46, 30] (by decide))
  have Z3235 := (m.lowC 62 0 [63, 60, 54, 46, 30] (by decide))
  have Z3236 := (m.lowC 62 0 [63, 58, 54, 46, 30] (by decide))
  have Z3237 := (m.lowC 62 0 [60, 58, 54, 46, 30] (by decide))
  have Z3257 := (m.upC 62 1 [54, 46, 30] (by decide))
  have Z3258 := (m.lowC 62 1 [63, 60, 58, 54, 46] (by decide))
  have Z3259 := (m.lowC 62 1 [63, 60, 58, 54, 30] (by decide))
  have Z3260 := (m.lowC 62 1 [63, 60, 58, 46, 30] (by decide))
  have Z3263 := (m.lowC 62 1 [60, 58, 54, 46, 30] (by decide))
  have Z3272 := (m.upC 63 0 [62, 55, 47] (by decide))
  have Z3273 := (m.upC 63 0 [62, 55, 31] (by decide))
  have Z3274 := (m.upC 63 0 [62, 47, 31] (by decide))
  have Z3284 := (m.upC 63 0 [55, 47, 31] (by decide))
  have Z3317 := (m.bitC 0 0 (by decide))
  have Z3318 := (m.conC 0 (by decide))
  have Z3319 := (m.bitC 0 1 (by decide))
  have Z3320 := (m.conC 1 (by decide))
  have Z3321 := (m.bitC 0 2 (by decide))
  have Z3322 := (m.conC 2 (by decide))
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
  have Z3351 := (m.bitC 3 0 (by decide))
  have Z3352 := (m.bitC 3 1 (by decide))
  have Z3353 := (m.bitC 3 2 (by decide))
  have Z3357 := (m.bitC 3 4 (by decide))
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
  have Z3403 := (m.bitC 8 1 (by decide))
  have Z3405 := (m.bitC 8 2 (by decide))
  have Z3412 := (m.bitC 9 0 (by decide))
  have Z3413 := (m.bitC 9 1 (by decide))
  have Z3415 := (m.bitC 9 2 (by decide))
  have Z3417 := (m.bitC 9 3 (by decide))
  have Z3422 := (m.bitC 10 0 (by decide))
  have Z3424 := (m.bitC 10 1 (by decide))
  have Z3425 := (m.bitC 10 2 (by decide))
  have Z3427 := (m.bitC 10 3 (by decide))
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
  have Z3454 := (m.bitC 13 2 (by decide))
  have Z3456 := (m.bitC 13 4 (by decide))
  have Z3458 := (m.bitC 13 5 (by decide))
  have Z3462 := (m.bitC 14 1 (by decide))
  have Z3463 := (m.bitC 14 2 (by decide))
  have Z3467 := (m.bitC 14 5 (by decide))
  have Z3479 := (m.bitC 16 1 (by decide))
  have Z3483 := (m.bitC 16 3 (by decide))
  have Z3486 := (m.bitC 16 5 (by decide))
  have Z3488 := (m.bitC 17 0 (by decide))
  have Z3491 := (m.bitC 17 2 (by decide))
  have Z3495 := (m.bitC 17 4 (by decide))
  have Z3496 := (m.bitC 17 5 (by decide))
  have Z3498 := (m.bitC 18 0 (by decide))
  have Z3500 := (m.bitC 18 1 (by decide))
  have Z3501 := (m.bitC 18 2 (by decide))
  have Z3505 := (m.bitC 18 4 (by decide))
  have Z3508 := (m.bitC 19 0 (by decide))
  have Z3509 := (m.bitC 19 1 (by decide))
  have Z3510 := (m.bitC 19 2 (by decide))
  have Z3512 := (m.bitC 19 3 (by decide))
  have Z3514 := (m.bitC 19 4 (by decide))
  have Z3515 := (m.bitC 19 5 (by decide))
  have Z3517 := (m.bitC 20 0 (by decide))
  have Z3519 := (m.bitC 20 1 (by decide))
  have Z3521 := (m.bitC 20 2 (by decide))
  have Z3522 := (m.bitC 20 3 (by decide))
  have Z3524 := (m.bitC 20 4 (by decide))
  have Z3528 := (m.bitC 21 1 (by decide))
  have Z3530 := (m.bitC 21 2 (by decide))
  have Z3531 := (m.bitC 21 3 (by decide))
  have Z3534 := (m.bitC 21 5 (by decide))
  have Z3538 := (m.bitC 22 1 (by decide))
  have Z3539 := (m.bitC 22 2 (by decide))
  have Z3540 := (m.bitC 22 3 (by decide))
  have Z3543 := (m.bitC 22 5 (by decide))
  have Z3545 := (m.bitC 23 0 (by decide))
  have Z3548 := (m.bitC 23 3 (by decide))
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
  have Z3595 := (m.bitC 28 4 (by decide))
  have Z3596 := (m.bitC 28 5 (by decide))
  have Z3611 := (m.bitC 30 4 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3614 := (m.bitC 31 0 (by decide))
  have Z3615 := (m.bitC 31 1 (by decide))
  have Z3616 := (m.bitC 31 2 (by decide))
  have Z3617 := (m.bitC 31 3 (by decide))
  have Z3618 := (m.bitC 31 4 (by decide))
  have Z3619 := (m.bitC 31 5 (by decide))
  have Z3620 := (m.conC 11 (by decide))
  have Z3623 := (m.bitC 32 1 (by decide))
  have Z3625 := (m.bitC 32 2 (by decide))
  have Z3632 := (m.bitC 33 0 (by decide))
  have Z3633 := (m.bitC 33 1 (by decide))
  have Z3639 := (m.bitC 33 4 (by decide))
  have Z3641 := (m.bitC 33 5 (by decide))
  have Z3642 := (m.bitC 34 0 (by decide))
  have Z3644 := (m.bitC 34 1 (by decide))
  have Z3645 := (m.bitC 34 2 (by decide))
  have Z3649 := (m.bitC 34 4 (by decide))
  have Z3651 := (m.bitC 34 5 (by decide))
  have Z3661 := (m.bitC 36 0 (by decide))
  have Z3663 := (m.bitC 36 1 (by decide))
  have Z3665 := (m.bitC 36 2 (by decide))
  have Z3666 := (m.bitC 36 3 (by decide))
  have Z3670 := (m.bitC 36 5 (by decide))
  have Z3672 := (m.bitC 37 1 (by decide))
  have Z3674 := (m.bitC 37 2 (by decide))
  have Z3683 := (m.bitC 38 2 (by decide))
  have Z3689 := (m.bitC 39 0 (by decide))
  have Z3690 := (m.bitC 39 1 (by decide))
  have Z3691 := (m.bitC 39 2 (by decide))
  have Z3692 := (m.bitC 39 3 (by decide))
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
  have Z3735 := (m.bitC 44 1 (by decide))
  have Z3737 := (m.bitC 44 2 (by decide))
  have Z3739 := (m.bitC 44 4 (by decide))
  have Z3741 := (m.bitC 44 5 (by decide))
  have Z3746 := (m.bitC 45 3 (by decide))
  have Z3756 := (m.conC 4 (by decide))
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
  have Z3794 := (m.bitC 51 1 (by decide))
  have Z3799 := (m.bitC 51 4 (by decide))
  have Z3800 := (m.bitC 51 5 (by decide))
  have Z3801 := (m.bitC 52 0 (by decide))
  have Z3803 := (m.bitC 52 1 (by decide))
  have Z3805 := (m.bitC 52 2 (by decide))
  have Z3806 := (m.bitC 52 3 (by decide))
  have Z3808 := (m.bitC 52 4 (by decide))
  have Z3809 := (m.bitC 52 5 (by decide))
  have Z3816 := (m.bitC 53 4 (by decide))
  have Z3817 := (m.bitC 53 5 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3825 := (m.bitC 54 5 (by decide))
  have Z3826 := (m.bitC 55 0 (by decide))
  have Z3827 := (m.bitC 55 1 (by decide))
  have Z3828 := (m.bitC 55 2 (by decide))
  have Z3829 := (m.bitC 55 3 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3831 := (m.bitC 55 4 (by decide))
  have Z3832 := (m.bitC 55 5 (by decide))
  have Z3833 := (m.bitC 56 0 (by decide))
  have Z3835 := (m.bitC 56 1 (by decide))
  have Z3837 := (m.bitC 56 2 (by decide))
  have Z3839 := (m.bitC 56 3 (by decide))
  have Z3840 := (m.bitC 56 4 (by decide))
  have Z3841 := (m.bitC 56 5 (by decide))
  have Z3854 := (m.conC 2 (by decide))
  have Z3861 := (m.conC 8 (by decide))
  have Z3865 := (m.bitC 60 0 (by decide))
  have Z3866 := (m.conC 0 (by decide))
  have Z3867 := (m.bitC 60 1 (by decide))
  have Z3868 := (m.conC 1 (by decide))
  have Z3870 := (m.bitC 60 3 (by decide))
  have Z3872 := (m.bitC 60 5 (by decide))
  have Z3875 := (m.conC 7 (by decide))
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
  have Z3905 := (m.pairC 1 0 19 0 (by decide))
  have Z3906 := (m.pairC 1 1 19 0 (by decide))
  have Z3909 := (m.pairC 1 0 26 0 (by decide))
  have Z3910 := (m.pairC 1 1 26 0 (by decide))
  have Z3911 := (m.pairC 1 0 28 0 (by decide))
  have Z3912 := (m.pairC 1 1 28 0 (by decide))
  have Z3917 := (m.pairC 1 0 41 0 (by decide))
  have Z3918 := (m.pairC 1 1 41 0 (by decide))
  have Z3919 := (m.pairC 1 0 42 0 (by decide))
  have Z3920 := (m.pairC 1 1 42 0 (by decide))
  have Z3921 := (m.pairC 1 0 44 0 (by decide))
  have Z3922 := (m.pairC 1 1 44 0 (by decide))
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
  have Z3937 := (m.pairC 1 0 62 0 (by decide))
  have Z3938 := (m.pairC 1 1 62 0 (by decide))
  have Z3939 := (m.pairC 2 0 7 0 (by decide))
  have Z3940 := (m.pairC 2 0 7 1 (by decide))
  have Z3941 := (m.pairC 2 1 7 0 (by decide))
  have Z3942 := (m.pairC 2 1 7 1 (by decide))
  have Z3943 := (m.pairC 2 0 11 0 (by decide))
  have Z3944 := (m.pairC 2 1 11 0 (by decide))
  have Z3945 := (m.pairC 2 0 19 0 (by decide))
  have Z3946 := (m.pairC 2 1 19 0 (by decide))
  have Z3949 := (m.pairC 2 0 26 0 (by decide))
  have Z3950 := (m.pairC 2 1 26 0 (by decide))
  have Z3951 := (m.pairC 2 0 28 0 (by decide))
  have Z3952 := (m.pairC 2 1 28 0 (by decide))
  have Z3957 := (m.pairC 2 0 41 0 (by decide))
  have Z3958 := (m.pairC 2 1 41 0 (by decide))
  have Z3959 := (m.pairC 2 0 42 0 (by decide))
  have Z3960 := (m.pairC 2 1 42 0 (by decide))
  have Z3961 := (m.pairC 2 0 44 0 (by decide))
  have Z3962 := (m.pairC 2 1 44 0 (by decide))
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
  have Z3977 := (m.pairC 2 0 62 0 (by decide))
  have Z3978 := (m.pairC 2 1 62 0 (by decide))
  have Z3979 := (m.pairC 7 0 11 0 (by decide))
  have Z3980 := (m.pairC 7 1 11 0 (by decide))
  have Z3981 := (m.pairC 7 0 19 0 (by decide))
  have Z3982 := (m.pairC 7 1 19 0 (by decide))
  have Z3985 := (m.pairC 7 0 26 0 (by decide))
  have Z3986 := (m.pairC 7 1 26 0 (by decide))
  have Z3987 := (m.pairC 7 0 28 0 (by decide))
  have Z3988 := (m.pairC 7 1 28 0 (by decide))
  have Z3993 := (m.pairC 7 0 41 0 (by decide))
  have Z3994 := (m.pairC 7 1 41 0 (by decide))
  have Z3995 := (m.pairC 7 0 42 0 (by decide))
  have Z3996 := (m.pairC 7 1 42 0 (by decide))
  have Z3997 := (m.pairC 7 0 44 0 (by decide))
  have Z3998 := (m.pairC 7 1 44 0 (by decide))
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
  have Z4013 := (m.pairC 7 0 62 0 (by decide))
  have Z4014 := (m.pairC 7 1 62 0 (by decide))
  have Z4015 := (m.pairC 11 0 19 0 (by decide))
  have Z4017 := (m.pairC 11 0 26 0 (by decide))
  have Z4018 := (m.pairC 11 0 28 0 (by decide))
  have Z4021 := (m.pairC 11 0 41 0 (by decide))
  have Z4022 := (m.pairC 11 0 42 0 (by decide))
  have Z4023 := (m.pairC 11 0 44 0 (by decide))
  have Z4025 := (m.pairC 11 0 49 0 (by decide))
  have Z4026 := (m.pairC 11 0 50 0 (by decide))
  have Z4027 := (m.pairC 11 0 52 0 (by decide))
  have Z4028 := (m.pairC 11 0 55 0 (by decide))
  have Z4029 := (m.pairC 11 0 59 0 (by decide))
  have Z4030 := (m.pairC 11 0 61 0 (by decide))
  have Z4031 := (m.pairC 11 0 62 0 (by decide))
  have Z4033 := (m.pairC 19 0 26 0 (by decide))
  have Z4034 := (m.pairC 19 0 28 0 (by decide))
  have Z4037 := (m.pairC 19 0 41 0 (by decide))
  have Z4038 := (m.pairC 19 0 42 0 (by decide))
  have Z4039 := (m.pairC 19 0 44 0 (by decide))
  have Z4041 := (m.pairC 19 0 49 0 (by decide))
  have Z4042 := (m.pairC 19 0 50 0 (by decide))
  have Z4043 := (m.pairC 19 0 52 0 (by decide))
  have Z4044 := (m.pairC 19 0 55 0 (by decide))
  have Z4045 := (m.pairC 19 0 59 0 (by decide))
  have Z4046 := (m.pairC 19 0 61 0 (by decide))
  have Z4047 := (m.pairC 19 0 62 0 (by decide))
  have Z4063 := (m.pairC 26 0 28 0 (by decide))
  have Z4066 := (m.pairC 26 0 41 0 (by decide))
  have Z4067 := (m.pairC 26 0 42 0 (by decide))
  have Z4068 := (m.pairC 26 0 44 0 (by decide))
  have Z4070 := (m.pairC 26 0 49 0 (by decide))
  have Z4071 := (m.pairC 26 0 50 0 (by decide))
  have Z4072 := (m.pairC 26 0 52 0 (by decide))
  have Z4073 := (m.pairC 26 0 55 0 (by decide))
  have Z4074 := (m.pairC 26 0 59 0 (by decide))
  have Z4075 := (m.pairC 26 0 61 0 (by decide))
  have Z4076 := (m.pairC 26 0 62 0 (by decide))
  have Z4079 := (m.pairC 28 0 41 0 (by decide))
  have Z4080 := (m.pairC 28 0 42 0 (by decide))
  have Z4081 := (m.pairC 28 0 44 0 (by decide))
  have Z4083 := (m.pairC 28 0 49 0 (by decide))
  have Z4084 := (m.pairC 28 0 50 0 (by decide))
  have Z4085 := (m.pairC 28 0 52 0 (by decide))
  have Z4086 := (m.pairC 28 0 55 0 (by decide))
  have Z4087 := (m.pairC 28 0 59 0 (by decide))
  have Z4088 := (m.pairC 28 0 61 0 (by decide))
  have Z4089 := (m.pairC 28 0 62 0 (by decide))
  have Z4113 := (m.pairC 41 0 42 0 (by decide))
  have Z4114 := (m.pairC 41 0 44 0 (by decide))
  have Z4116 := (m.pairC 41 0 49 0 (by decide))
  have Z4117 := (m.pairC 41 0 50 0 (by decide))
  have Z4118 := (m.pairC 41 0 52 0 (by decide))
  have Z4119 := (m.pairC 41 0 55 0 (by decide))
  have Z4120 := (m.pairC 41 0 59 0 (by decide))
  have Z4121 := (m.pairC 41 0 61 0 (by decide))
  have Z4122 := (m.pairC 41 0 62 0 (by decide))
  have Z4123 := (m.pairC 42 0 44 0 (by decide))
  have Z4125 := (m.pairC 42 0 49 0 (by decide))
  have Z4126 := (m.pairC 42 0 50 0 (by decide))
  have Z4127 := (m.pairC 42 0 52 0 (by decide))
  have Z4128 := (m.pairC 42 0 55 0 (by decide))
  have Z4129 := (m.pairC 42 0 59 0 (by decide))
  have Z4130 := (m.pairC 42 0 61 0 (by decide))
  have Z4131 := (m.pairC 42 0 62 0 (by decide))
  have Z4133 := (m.pairC 44 0 49 0 (by decide))
  have Z4134 := (m.pairC 44 0 50 0 (by decide))
  have Z4135 := (m.pairC 44 0 52 0 (by decide))
  have Z4136 := (m.pairC 44 0 55 0 (by decide))
  have Z4137 := (m.pairC 44 0 59 0 (by decide))
  have Z4138 := (m.pairC 44 0 61 0 (by decide))
  have Z4139 := (m.pairC 44 0 62 0 (by decide))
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
  intro h26 h32 h41 h47 h48 h59 h60 h62 h90 h100 h122 h123 h125 h128
  have u26 := posOk (f:=f) (i:=26) ((cell (p:=z) (x:=25) (s:=0) (by decide) (by decide)).mpr h26)
  have u32 := posOk (f:=f) (i:=32) ((cell (p:=z) (x:=31) (s:=0) (by decide) (by decide)).mpr h32)
  have u41 := negOk (f:=f) (i:=41) (fun eq => h41 ((cell (p:=z) (x:=40) (s:=0) (by decide) (by decide)).mp eq))
  have u47 := negOk (f:=f) (i:=47) (fun eq => h47 ((cell (p:=z) (x:=46) (s:=0) (by decide) (by decide)).mp eq))
  have u48 := posOk (f:=f) (i:=48) ((cell (p:=z) (x:=47) (s:=0) (by decide) (by decide)).mpr h48)
  have u59 := negOk (f:=f) (i:=59) (fun eq => h59 ((cell (p:=z) (x:=58) (s:=0) (by decide) (by decide)).mp eq))
  have u60 := negOk (f:=f) (i:=60) (fun eq => h60 ((cell (p:=z) (x:=59) (s:=0) (by decide) (by decide)).mp eq))
  have u62 := negOk (f:=f) (i:=62) (fun eq => h62 ((cell (p:=z) (x:=61) (s:=0) (by decide) (by decide)).mp eq))
  have u90 := negOk (f:=f) (i:=90) (fun eq => h90 ((cell (p:=z) (x:=25) (s:=1) (by decide) (by decide)).mp eq))
  have u100 := posOk (f:=f) (i:=100) ((cell (p:=z) (x:=35) (s:=1) (by decide) (by decide)).mpr h100)
  have u122 := negOk (f:=f) (i:=122) (fun eq => h122 ((cell (p:=z) (x:=57) (s:=1) (by decide) (by decide)).mp eq))
  have u123 := negOk (f:=f) (i:=123) (fun eq => h123 ((cell (p:=z) (x:=58) (s:=1) (by decide) (by decide)).mp eq))
  have u125 := negOk (f:=f) (i:=125) (fun eq => h125 ((cell (p:=z) (x:=60) (s:=1) (by decide) (by decide)).mp eq))
  have u128 := negOk (f:=f) (i:=128) (fun eq => h128 ((cell (p:=z) (x:=63) (s:=1) (by decide) (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u6 := Z247
  have u70 := Z248
  have u7 := Z281
  have u71 := Z282
  have u96 := (R u32 Z1587 32)
  have u36 := (R u100 Z1799 100)
  have u112 := (R u48 Z2435 48)
  have u57 := Z2912
  have u121 := Z2913
  have u5 := Z3893
  have u69 := Z3894
  have good : Claims4 f s2223028 := ⟨⟨⟨⟨⟨⟨(R u1 Z5 1),Z2821,(R u1 Z5 1),(R u1 Z5 1)⟩,⟨(R u65 Z832 65),Z3741,(R u65 Z832 65),(R u65 Z832 65)⟩,(R Z1479 u125 125),(R u48 Z2230 48)⟩,⟨⟨(R u71 Z303 71),(R (R (R Z3099 u122 122) u123 123) u128 128),(R u71 Z303 71),(R u71 Z303 71)⟩,⟨Z980,Z3895,Z980,Z980⟩,(R u1 Z1659 1),(R Z2430 u112 112)⟩,⟨⟨Z503,Z3386,Z503,Z503⟩,⟨(R u7 Z1122 7),(R Z3975 u62 62),(R u7 Z1122 7),(R u7 Z1122 7)⟩,(R u100 Z1848 100),Z2604⟩,⟨⟨(R u6 Z642 6),Z3566,(R u6 Z642 6),(R u6 Z642 6)⟩,⟨Z1322,Z4073,Z1322,Z1322⟩,(R u71 Z1997 71),Z2724⟩⟩,⟨⟨⟨Z35,Z2846,Z35,Z35⟩,⟨Z875,Z3784,Z875,Z875⟩,Z1534,(R (R Z2298 u41 41) u47 47)⟩,⟨⟨(R u71 (R u70 Z345 70) 71),(R (R Z3209 u122 122) u125 125),(R u71 (R u70 Z345 70) 71),(R u71 (R u70 Z345 70) 71)⟩,⟨Z1008,Z3917,Z1008,Z1008⟩,Z1710,(R u57 Z2490 57)⟩,⟨⟨Z530,Z3436,Z530,Z530⟩,⟨(R u71 Z1156 71),Z3997,(R u71 Z1156 71),(R u71 Z1156 71)⟩,Z1880,(R Z2641 u123 123)⟩,⟨⟨(R u70 Z677 70),Z3613,(R u70 Z677 70),(R u70 Z677 70)⟩,⟨(R Z1370 u123 123),Z4116,(R Z1370 u123 123),(R Z1370 u123 123)⟩,(R u121 Z2096 121),(R Z2751 u125 125)⟩⟩,⟨⟨⟨(R u71 (R u65 Z126 65) 71),Z2875,(R u71 (R u65 Z126 65) 71),(R u71 (R u65 Z126 65) 71)⟩,⟨Z916,Z3817,Z916,Z916⟩,Z1572,(R Z2326 u125 125)⟩,⟨⟨(R u65 Z411 65),(R u48 (R u32 Z3274 32) 48),(R u65 Z411 65),(R u65 Z411 65)⟩,⟨Z1045,(R Z3935 u62 62),Z1045,Z1045⟩,Z1760,(R u121 Z2531 121)⟩,⟨⟨Z576,Z3488,Z576,Z576⟩,⟨(R Z1210 u96 96),Z4015,(R Z1210 u96 96),(R Z1210 u96 96)⟩,(R u6 Z1912 6),Z2677⟩,⟨⟨(R u71 Z726 71),Z3645,(R u71 Z726 71),(R u71 Z726 71)⟩,⟨Z1409,Z4134,Z1409,Z1409⟩,(R Z2142 u41 41),Z2783⟩⟩,⟨⟨⟨(R u70 Z273 70),(R Z2911 u128 128),(R u70 Z273 70),(R u70 Z273 70)⟩,⟨Z948,Z3854,Z948,Z948⟩,(R u32 Z1595 32),Z2365⟩,⟨⟨(R Z471 u90 90),Z3339,(R Z471 u90 90),(R Z471 u90 90)⟩,⟨(R u70 Z1086 70),Z3957,(R u70 Z1086 70),(R u70 Z1086 70)⟩,(R u100 Z1828 100),Z2568⟩,⟨⟨Z610,Z3521,Z610,Z610⟩,⟨(R u121 Z1258 121),Z4038,(R u121 Z1258 121),(R u121 Z1258 121)⟩,(R u70 Z1949 70),(R u100 Z2693 100)⟩,⟨⟨(R (R Z791 u96 96) u112 112),Z3707,(R (R Z791 u96 96) u112 112),(R (R Z791 u96 96) u112 112)⟩,⟨Z1452,Z4157,Z1452,Z1452⟩,(R (R (R Z2193 u41 41) u47 47) u59 59),Z2803⟩⟩⟩,⟨⟨⟨⟨(R u1 Z17 1),Z2833,(R u1 Z17 1),(R u1 Z17 1)⟩,⟨Z840,Z3759,Z840,Z840⟩,(R u32 Z1483 32),Z2253⟩,⟨⟨(R u71 Z311 71),(R (R Z3104 u122 122) u128 128),(R u71 Z311 71),(R u71 Z311 71)⟩,⟨Z986,Z3899,Z986,Z986⟩,(R u65 Z1675 65),(R u48 Z2446 48)⟩,⟨⟨Z510,Z3405,Z510,Z510⟩,⟨(R u7 Z1129 7),Z3979,(R u7 Z1129 7),(R u7 Z1129 7)⟩,Z1852,(R Z2615 u59 59)⟩,⟨⟨(R u6 Z650 6),Z3572,(R u6 Z650 6),(R u6 Z650 6)⟩,⟨(R Z1344 u59 59),Z4079,(R Z1344 u59 59),(R Z1344 u59 59)⟩,(R u71 Z2003 71),Z2729⟩⟩,⟨⟨⟨(R u6 (R u1 Z42 1) 6),Z2853,(R u6 (R u1 Z42 1) 6),(R u6 (R u1 Z42 1) 6)⟩,⟨(R Z895 u90 90),Z3791,(R Z895 u90 90),(R Z895 u90 90)⟩,(R u32 Z1538 32),(R (R Z2302 u41 41) u47 47)⟩,⟨⟨(R u1 Z376 1),(R Z3233 u59 59),(R u1 Z376 1),(R u1 Z376 1)⟩,⟨Z1019,Z3921,Z1019,Z1019⟩,(R u100 Z1721 100),(R u57 Z2499 57)⟩,⟨⟨Z550,Z3443,Z550,Z550⟩,⟨Z1167,Z4003,Z1167,Z1167⟩,Z1886,(R Z2646 u123 123)⟩,⟨⟨(R u7 Z688 7),Z3617,(R u7 Z688 7),(R u7 Z688 7)⟩,⟨(R Z1374 u123 123),(R Z4120 u60 60),(R Z1374 u123 123),(R Z1374 u123 123)⟩,(R u121 Z2104 121),Z2756⟩⟩,⟨⟨⟨(R Z164 u36 36),Z2882,(R Z164 u36 36),(R Z164 u36 36)⟩,⟨Z925,Z3827,Z925,Z925⟩,Z1578,(R u48 Z2330 48)⟩,⟨⟨(R u26 Z424 26),Z3319,(R u26 Z424 26),(R u26 Z424 26)⟩,⟨(R Z1054 u69 69),Z3939,(R Z1054 u69 69),(R Z1054 u69 69)⟩,(R u100 Z1773 100),Z2547⟩,⟨⟨Z580,Z3498,Z580,Z580⟩,⟨Z1216,Z4022,Z1216,Z1216⟩,(R u6 Z1921 6),(R u100 Z2681 100)⟩,⟨⟨(R u71 Z732 71),Z3663,(R u71 Z732 71),(R u71 Z732 71)⟩,⟨(R (R Z1422 u90 90) u96 96),(R Z4138 u62 62),(R (R Z1422 u90 90) u96 96),(R (R Z1422 u90 90) u96 96)⟩,Z2150,Z2787⟩⟩,⟨⟨⟨(R u70 Z277 70),(R u57 Z2923 57),(R u70 Z277 70),(R u70 Z277 70)⟩,⟨Z952,Z3867,Z952,Z952⟩,(R u32 Z1608 32),(R Z2377 u112 112)⟩,⟨⟨Z477,Z3353,Z477,Z477⟩,⟨(R u70 Z1095 70),Z3961,(R u70 Z1095 70),(R u70 Z1095 70)⟩,(R u100 Z1833 100),Z2580⟩,⟨⟨Z618,Z3530,Z618,Z618⟩,⟨(R u26 Z1271 26),Z4043,(R u26 Z1271 26),(R u26 Z1271 26)⟩,Z1958,Z2702⟩,⟨⟨(R u1 Z802 1),Z3713,(R u1 Z802 1),(R u1 Z802 1)⟩,⟨Z1456,Z4161,Z1456,Z1456⟩,Z2197,Z2808⟩⟩⟩,⟨⟨⟨⟨(R u65 Z23 65),Z2837,(R u65 Z23 65),(R u65 Z23 65)⟩,⟨(R u26 Z850 26),Z3763,(R u26 Z850 26),(R u26 Z850 26)⟩,(R u32 (R u26 Z1492 26) 32),(R u100 Z2263 100)⟩,⟨⟨Z315,(R u57 Z3122 57),Z315,Z315⟩,⟨Z998,Z3903,Z998,Z998⟩,(R u65 Z1682 65),(R u48 Z2453 48)⟩,⟨⟨Z519,Z3417,Z519,Z519⟩,⟨(R u71 Z1142 71),Z3985,(R u71 Z1142 71),(R u71 Z1142 71)⟩,Z1860,(R Z2619 u59 59)⟩,⟨⟨(R u70 Z661 70),Z3578,(R u70 Z661 70),(R u70 Z661 70)⟩,⟨Z1349,Z4084,Z1349,Z1349⟩,(R u48 Z2019 48),Z2736⟩⟩,⟨⟨⟨(R u70 (R u65 Z68 65) 70),Z2857,(R u70 (R u65 Z68 65) 70),(R u70 (R u65 Z68 65) 70)⟩,⟨Z900,Z3800,Z900,Z900⟩,(R u32 Z1543 32),Z2307⟩,⟨⟨(R Z391 u41 41),(R (R Z3237 u47 47) u59 59),(R Z391 u41 41),(R Z391 u41 41)⟩,⟨(R Z1028 u5 5),Z3927,(R Z1028 u5 5),(R Z1028 u5 5)⟩,(R u100 Z1730 100),(R u57 Z2506 57)⟩,⟨⟨Z556,Z3456,Z556,Z556⟩,⟨(R u32 Z1174 32),Z4007,(R u32 Z1174 32),(R u32 Z1174 32)⟩,Z1895,Z2654⟩,⟨⟨(R u7 Z700 7),Z3623,(R u7 Z700 7),(R u7 Z700 7)⟩,⟨(R u26 Z1378 26),Z4125,(R u26 Z1378 26),(R u26 Z1378 26)⟩,Z2112,Z2765⟩⟩,⟨⟨⟨(R u6 Z256 6),Z2886,(R u6 Z256 6),(R u6 Z256 6)⟩,⟨Z931,Z3831,Z931,Z931⟩,(R Z1583 u96 96),Z2336⟩,⟨⟨(R u26 Z437 26),Z3323,(R u26 Z437 26),(R u26 Z437 26)⟩,⟨(R u6 Z1063 6),Z3943,(R u6 Z1063 6),(R u6 Z1063 6)⟩,(R u100 Z1778 100),Z2557⟩,⟨⟨Z593,Z3508,Z593,Z593⟩,⟨(R u57 (R u26 Z1226 26) 57),Z4027,(R u57 (R u26 Z1226 26) 57),(R u57 (R u26 Z1226 26) 57)⟩,Z1926,(R u100 Z2685 100)⟩,⟨⟨(R u48 Z746 48),Z3672,(R u48 Z746 48),(R u48 Z746 48)⟩,⟨Z1428,Z4149,Z1428,Z1428⟩,(R Z2164 u122 122),Z2792⟩⟩,⟨⟨⟨(R u7 Z285 7),(R u121 Z2942 121),(R u7 Z285 7),(R u7 Z285 7)⟩,⟨Z967,Z3875,Z967,Z967⟩,(R u32 Z1612 32),Z2419⟩,⟨⟨Z484,Z3373,Z484,Z484⟩,⟨(R u70 Z1102 70),Z3967,(R u70 Z1102 70),(R u70 Z1102 70)⟩,(R u100 Z1837 100),(R Z2589 u122 122)⟩,⟨⟨(R Z627 u69 69),Z3539,(R Z627 u69 69),(R Z627 u69 69)⟩,⟨(R u26 Z1277 26),Z4047,(R u26 Z1277 26),(R u26 Z1277 26)⟩,(R u7 Z1971 7),Z2709⟩,⟨⟨(R u1 Z809 1),Z3719,(R u1 Z809 1),(R u1 Z809 1)⟩,⟨Z1462,(R (R Z4165 u60 60) u62 62),Z1462,Z1462⟩,(R Z2217 u123 123),Z2812⟩⟩⟩,⟨⟨⟨⟨(R u65 Z31 65),Z2841,(R u65 Z31 65),(R u65 Z31 65)⟩,⟨(R u26 Z860 26),Z3778,(R u26 Z860 26),(R u26 Z860 26)⟩,(R (R Z1528 u90 90) u96 96),(R Z2272 u112 112)⟩,⟨⟨(R u7 (R u6 Z319 6) 7),Z3204,(R u7 (R u6 Z319 6) 7),(R u7 (R u6 Z319 6) 7)⟩,⟨Z1002,Z3909,Z1002,Z1002⟩,Z1693,(R u48 (R Z2459 u47 47) 48)⟩,⟨⟨Z526,Z3427,Z526,Z526⟩,⟨(R u71 Z1150 71),Z3993,(R u71 Z1150 71),(R u71 Z1150 71)⟩,Z1869,Z2627⟩,⟨⟨(R u70 Z670 70),Z3593,(R u70 Z670 70),(R u70 Z670 70)⟩,⟨Z1354,(R Z4088 u62 62),Z1354,Z1354⟩,(R u100 Z2043 100),Z2745⟩⟩,⟨⟨⟨(R u7 (R u1 Z100 1) 7),Z2863,(R u7 (R u1 Z100 1) 7),(R u7 (R u1 Z100 1) 7)⟩,⟨Z907,Z3806,Z907,Z907⟩,Z1550,Z2317⟩,⟨⟨(R u65 Z403 65),(R (R (R Z3260 u123 123) u125 125) u128 128),(R u65 Z403 65),(R u65 Z403 65)⟩,⟨Z1037,Z3931,Z1037,Z1037⟩,Z1744,(R u121 Z2523 121)⟩,⟨⟨Z568,Z3467,Z568,Z568⟩,⟨Z1186,(R Z4011 u62 62),Z1186,Z1186⟩,(R Z1903 u69 69),(R (R Z2673 u36 36) u60 60)⟩,⟨⟨(R u71 Z717 71),Z3639,(R u71 Z717 71),(R u71 Z717 71)⟩,⟨(R u32 (R u26 Z1386 26) 32),(R Z4129 u60 60),(R u32 (R u26 Z1386 26) 32),(R u32 (R u26 Z1386 26) 32)⟩,(R Z2138 u41 41),(R Z2779 u62 62)⟩⟩,⟨⟨⟨(R u6 Z263 6),(R Z2907 u128 128),(R u6 Z263 6),(R u6 Z263 6)⟩,⟨Z939,Z3837,Z939,Z939⟩,(R u32 Z1590 32),Z2360⟩,⟨⟨Z451,Z3331,Z451,Z451⟩,⟨(R u6 Z1074 6),Z3949,(R u6 Z1074 6),(R u6 Z1074 6)⟩,Z1789,Z2564⟩,⟨⟨(R Z602 u5 5),Z3514,(R Z602 u5 5),(R Z602 u5 5)⟩,⟨(R u57 Z1234 57),Z4031,(R u57 Z1234 57),(R u57 Z1234 57)⟩,(R u70 Z1941 70),(R u100 Z2689 100)⟩,⟨⟨(R u48 (R u32 Z755 32) 48),Z3690,(R u48 (R u32 Z755 32) 48),(R u48 (R u32 Z755 32) 48)⟩,⟨Z1442,Z4153,Z1442,Z1442⟩,(R Z2169 u122 122),Z2797⟩⟩,⟨⟨⟨(R u7 Z297 7),(R u57 Z2954 57),(R u7 Z297 7),(R u7 Z297 7)⟩,⟨Z975,Z3883,Z975,Z975⟩,(R u1 Z1647 1),Z2424⟩,⟨⟨Z493,Z3380,Z493,Z493⟩,⟨(R u7 Z1113 7),Z3971,(R u7 Z1113 7),(R u7 Z1113 7)⟩,(R u100 Z1841 100),Z2594⟩,⟨⟨Z633,Z3548,Z633,Z633⟩,⟨(R u26 Z1292 26),Z4068,(R u26 Z1292 26),(R u26 Z1292 26)⟩,(R u71 Z1988 71),Z2716⟩,⟨⟨(R u65 Z824 65),Z3733,(R u65 Z824 65),(R u65 Z824 65)⟩,Z1471,(R Z2222 u123 123),Z2817⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z6 1),Z2823,(R u1 Z6 1),(R u1 Z6 1)⟩,⟨(R u65 Z834 65),Z3746,(R u65 Z834 65),(R u65 Z834 65)⟩,(R Z1480 u125 125),(R u48 Z2236 48)⟩,⟨⟨(R u71 Z308 71),(R (R (R Z3100 u122 122) u123 123) u128 128),(R u71 Z308 71),(R u71 Z308 71)⟩,⟨Z981,Z3896,Z981,Z981⟩,(R Z1661 u41 41),(R Z2431 u112 112)⟩,⟨⟨Z504,Z3388,Z504,Z504⟩,⟨(R u7 Z1124 7),(R Z3976 u62 62),(R u7 Z1124 7),(R u7 Z1124 7)⟩,(R u100 Z1849 100),Z2606⟩,⟨⟨(R u6 Z644 6),Z3568,(R u6 Z644 6),(R u6 Z644 6)⟩,⟨Z1336,(R Z4074 u60 60),Z1336,Z1336⟩,(R u71 Z1999 71),Z2725⟩⟩,⟨⟨⟨(R u6 (R u1 Z36 1) 6),Z2847,(R u6 (R u1 Z36 1) 6),(R u6 (R u1 Z36 1) 6)⟩,⟨Z878,Z3786,Z878,Z878⟩,(R u32 Z1535 32),(R (R Z2299 u41 41) u47 47)⟩,⟨⟨Z368,(R (R Z3210 u122 122) u128 128),Z368,Z368⟩,⟨Z1009,Z3918,Z1009,Z1009⟩,(R Z1715 u36 36),(R u57 Z2493 57)⟩,⟨⟨Z537,Z3437,Z537,Z537⟩,⟨Z1158,Z3998,Z1158,Z1158⟩,Z1881,(R Z2642 u123 123)⟩,⟨⟨(R u70 Z679 70),Z3614,(R u70 Z679 70),(R u70 Z679 70)⟩,⟨(R Z1371 u123 123),Z4117,(R Z1371 u123 123),(R Z1371 u123 123)⟩,(R u121 Z2098 121),(R Z2752 u125 125)⟩⟩,⟨⟨⟨(R u71 (R u65 Z127 65) 71),Z2878,(R u71 (R u65 Z127 65) 71),(R u71 (R u65 Z127 65) 71)⟩,⟨Z919,Z3823,Z919,Z919⟩,Z1573,(R Z2327 u125 125)⟩,⟨⟨(R u65 Z412 65),(R u48 (R u32 Z3284 32) 48),(R u65 Z412 65),(R u65 Z412 65)⟩,⟨Z1048,(R Z3936 u62 62),Z1048,Z1048⟩,Z1763,(R u121 Z2532 121)⟩,⟨⟨Z577,Z3491,Z577,Z577⟩,⟨(R Z1213 u96 96),Z4017,(R Z1213 u96 96),(R Z1213 u96 96)⟩,(R u6 Z1915 6),Z2678⟩,⟨⟨(R u71 Z727 71),Z3649,(R u71 Z727 71),(R u71 Z727 71)⟩,⟨Z1410,Z4135,Z1410,Z1410⟩,Z2145,Z2784⟩⟩,⟨⟨⟨(R u70 Z274 70),(R u57 Z2915 57),(R u70 Z274 70),(R u70 Z274 70)⟩,⟨Z949,Z3861,Z949,Z949⟩,(R u32 Z1596 32),Z2372⟩,⟨⟨(R Z472 u90 90),Z3341,(R Z472 u90 90),(R Z472 u90 90)⟩,⟨(R u70 Z1089 70),Z3958,(R u70 Z1089 70),(R u70 Z1089 70)⟩,(R u100 Z1829 100),Z2570⟩,⟨⟨Z612,Z3522,Z612,Z612⟩,⟨(R u121 Z1260 121),Z4039,(R u121 Z1260 121),(R u121 Z1260 121)⟩,(R u70 Z1950 70),Z2695⟩,⟨⟨Z792,Z3708,Z792,Z792⟩,⟨Z1453,Z4158,Z1453,Z1453⟩,(R (R Z2194 u41 41) u59 59),Z2805⟩⟩⟩,⟨⟨⟨⟨(R (R u1 Z18 1) u5 5),Z2834,(R (R u1 Z18 1) u5 5),(R (R u1 Z18 1) u5 5)⟩,⟨Z845,Z3760,Z845,Z845⟩,(R u32 Z1484 32),(R u100 Z2257 100)⟩,⟨⟨(R u71 Z312 71),(R u57 Z3116 57),(R u71 Z312 71),(R u71 Z312 71)⟩,⟨Z988,Z3900,Z988,Z988⟩,(R u65 Z1676 65),(R u48 Z2447 48)⟩,⟨⟨Z512,Z3412,Z512,Z512⟩,⟨(R u7 Z1130 7),Z3980,(R u7 Z1130 7),(R u7 Z1130 7)⟩,Z1853,(R Z2616 u59 59)⟩,⟨⟨(R u6 Z651 6),Z3574,(R u6 Z651 6),(R u6 Z651 6)⟩,⟨(R Z1345 u59 59),Z4080,(R Z1345 u59 59),(R Z1345 u59 59)⟩,(R u71 Z2004 71),Z2730⟩⟩,⟨⟨⟨(R u70 (R u65 Z62 65) 70),Z2854,(R u70 (R u65 Z62 65) 70),(R u70 (R u65 Z62 65) 70)⟩,⟨(R Z896 u90 90),Z3792,(R Z896 u90 90),(R Z896 u90 90)⟩,(R u32 Z1539 32),Z2303⟩,⟨⟨(R u1 Z379 1),(R (R Z3234 u47 47) u59 59),(R u1 Z379 1),(R u1 Z379 1)⟩,⟨Z1022,Z3922,Z1022,Z1022⟩,(R u100 Z1722 100),(R u57 Z2502 57)⟩,⟨⟨Z551,Z3445,Z551,Z551⟩,⟨(R u32 Z1168 32),Z4004,(R u32 Z1168 32),(R u32 Z1168 32)⟩,Z1889,Z2647⟩,⟨⟨(R u7 Z691 7),Z3618,(R u7 Z691 7),(R u7 Z691 7)⟩,⟨Z1375,(R Z4121 u62 62),Z1375,Z1375⟩,(R u121 Z2106 121),Z2757⟩⟩,⟨⟨⟨(R u100 Z187 100),Z2883,(R u100 Z187 100),(R u100 Z187 100)⟩,⟨Z926,Z3828,Z926,Z926⟩,Z1579,(R u48 Z2331 48)⟩,⟨⟨(R u26 Z427 26),Z3320,(R u26 Z427 26),(R u26 Z427 26)⟩,⟨(R Z1055 u69 69),Z3940,(R Z1055 u69 69),(R Z1055 u69 69)⟩,(R u100 Z1774 100),Z2548⟩,⟨⟨Z584,Z3500,Z584,Z584⟩,⟨(R u57 (R u26 Z1220 26) 57),Z4023,(R u57 (R u26 Z1220 26) 57),(R u57 (R u26 Z1220 26) 57)⟩,(R u6 Z1923 6),Z2682⟩,⟨⟨Z735,Z3665,Z735,Z735⟩,⟨(R (R Z1423 u90 90) u96 96),Z4139,(R (R Z1423 u90 90) u96 96),(R (R Z1423 u90 90) u96 96)⟩,Z2154,Z2788⟩⟩,⟨⟨⟨(R u70 Z278 70),(R u57 Z2925 57),(R u70 Z278 70),(R u70 Z278 70)⟩,⟨Z955,Z3868,Z955,Z955⟩,(R u32 Z1609 32),(R Z2378 u112 112)⟩,⟨⟨Z478,Z3357,Z478,Z478⟩,⟨(R u70 Z1097 70),Z3962,(R u70 Z1097 70),(R u70 Z1097 70)⟩,(R u100 Z1834 100),Z2583⟩,⟨⟨Z619,Z3531,Z619,Z619⟩,⟨(R u26 Z1272 26),Z4044,(R u26 Z1272 26),(R u26 Z1272 26)⟩,(R u7 Z1962 7),Z2703⟩,⟨⟨(R u1 Z804 1),Z3715,(R u1 Z804 1),(R u1 Z804 1)⟩,⟨Z1457,(R Z4162 u60 60),Z1457,Z1457⟩,Z2209,Z2809⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),Z2838,(R u65 Z25 65),(R u65 Z25 65)⟩,⟨(R u26 Z854 26),Z3764,(R u26 Z854 26),(R u26 Z854 26)⟩,(R u32 (R u26 Z1493 26) 32),(R u100 Z2264 100)⟩,⟨⟨(R u7 (R u6 Z316 6) 7),(R u57 Z3123 57),(R u7 (R u6 Z316 6) 7),(R u7 (R u6 Z316 6) 7)⟩,⟨Z999,Z3904,Z999,Z999⟩,(R u65 Z1684 65),(R u48 (R Z2456 u47 47) 48)⟩,⟨⟨Z521,Z3422,Z521,Z521⟩,⟨(R u71 Z1144 71),Z3986,(R u71 Z1144 71),(R u71 Z1144 71)⟩,Z1863,(R Z2620 u59 59)⟩,⟨⟨(R u70 Z664 70),Z3579,(R u70 Z664 70),(R u70 Z664 70)⟩,⟨Z1350,Z4085,Z1350,Z1350⟩,(R u48 Z2025 48),Z2738⟩⟩,⟨⟨⟨Z88,Z2858,Z88,Z88⟩,⟨Z902,Z3801,Z902,Z902⟩,(R u32 Z1544 32),Z2309⟩,⟨⟨(R u65 Z396 65),Z3257,(R u65 Z396 65),(R u65 Z396 65)⟩,⟨Z1032,Z3928,Z1032,Z1032⟩,(R u100 Z1731 100),(R u121 Z2516 121)⟩,⟨⟨Z561,Z3458,Z561,Z561⟩,⟨Z1176,Z4008,Z1176,Z1176⟩,(R Z1900 u69 69),Z2660⟩,⟨⟨(R u7 Z703 7),Z3625,(R u7 Z703 7),(R u7 Z703 7)⟩,⟨(R u32 Z1380 32),Z4126,(R u32 Z1380 32),(R u32 Z1380 32)⟩,Z2117,Z2766⟩⟩,⟨⟨⟨(R u6 Z257 6),Z2888,(R u6 Z257 6),(R u6 Z257 6)⟩,⟨Z933,Z3832,Z933,Z933⟩,(R Z1584 u96 96),(R u48 Z2340 48)⟩,⟨⟨(R u26 Z440 26),Z3325,(R u26 Z440 26),(R u26 Z440 26)⟩,⟨(R u6 Z1067 6),Z3944,(R u6 Z1067 6),(R u6 Z1067 6)⟩,(R u100 Z1780 100),Z2560⟩,⟨⟨Z596,Z3509,Z596,Z596⟩,⟨(R u57 Z1229 57),Z4028,(R u57 Z1229 57),(R u57 Z1229 57)⟩,(R u70 Z1935 70),Z2686⟩,⟨⟨(R u48 (R u32 Z749 32) 48),Z3674,(R u48 (R u32 Z749 32) 48),(R u48 (R u32 Z749 32) 48)⟩,⟨Z1430,(R Z4150 u60 60),Z1430,Z1430⟩,(R Z2166 u122 122),Z2793⟩⟩,⟨⟨⟨(R u7 Z286 7),(R u121 Z2943 121),(R u7 Z286 7),(R u7 Z286 7)⟩,⟨Z970,Z3880,Z970,Z970⟩,(R u32 Z1613 32),Z2420⟩,⟨⟨Z486,Z3375,Z486,Z486⟩,⟨(R u70 Z1103 70),Z3968,(R u70 Z1103 70),(R u70 Z1103 70)⟩,(R u100 Z1838 100),(R Z2591 u122 122)⟩,⟨⟨(R Z628 u69 69),Z3540,(R Z628 u69 69),(R Z628 u69 69)⟩,⟨(R u26 Z1287 26),Z4063,(R u26 Z1287 26),(R u26 Z1287 26)⟩,(R u7 Z1974 7),Z2710⟩,⟨⟨(R u1 Z811 1),Z3721,(R u1 Z811 1),(R u1 Z811 1)⟩,⟨Z1465,(R Z4166 u60 60),Z1465,Z1465⟩,(R Z2219 u123 123),Z2813⟩⟩⟩,⟨⟨⟨⟨(R u65 Z32 65),Z2843,(R u65 Z32 65),(R u65 Z32 65)⟩,⟨(R u26 Z863 26),Z3780,(R u26 Z863 26),(R u26 Z863 26)⟩,(R (R Z1529 u90 90) u96 96),Z2276⟩,⟨⟨(R u71 (R u70 Z342 70) 71),(R (R (R Z3205 u122 122) u125 125) u128 128),(R u71 (R u70 Z342 70) 71),(R u71 (R u70 Z342 70) 71)⟩,⟨Z1003,Z3910,Z1003,Z1003⟩,Z1698,(R u48 (R Z2460 u47 47) 48)⟩,⟨⟨Z527,Z3432,Z527,Z527⟩,⟨(R u71 Z1152 71),Z3994,(R u71 Z1152 71),(R u71 Z1152 71)⟩,(R Z1874 u5 5),Z2632⟩,⟨⟨(R u70 Z673 70),Z3595,(R u70 Z673 70),(R u70 Z673 70)⟩,⟨Z1356,Z4089,Z1356,Z1356⟩,(R u100 Z2049 100),(R Z2747 u125 125)⟩⟩,⟨⟨⟨(R u7 (R u1 Z101 1) 7),Z2866,(R u7 (R u1 Z101 1) 7),(R u7 (R u1 Z101 1) 7)⟩,⟨Z909,Z3808,Z909,Z909⟩,Z1553,Z2320⟩,⟨⟨(R u65 Z405 65),(R (R Z3263 u123 123) u125 125),(R u65 Z405 65),(R u65 Z405 65)⟩,⟨Z1039,Z3932,Z1039,Z1039⟩,Z1746,(R u121 Z2525 121)⟩,⟨⟨Z569,Z3479,Z569,Z569⟩,⟨Z1193,(R Z4012 u62 62),Z1193,Z1193⟩,(R Z1904 u69 69),Z2674⟩,⟨⟨(R u71 Z720 71),Z3641,(R u71 Z720 71),(R u71 Z720 71)⟩,⟨(R u32 (R u26 Z1387 26) 32),(R Z4130 u62 62),(R u32 (R u26 Z1387 26) 32),(R u32 (R u26 Z1387 26) 32)⟩,(R Z2139 u41 41),Z2780⟩⟩,⟨⟨⟨(R u6 (R Z264 u5 5) 6),Z2908,(R u6 (R Z264 u5 5) 6),(R u6 (R Z264 u5 5) 6)⟩,⟨Z942,Z3839,Z942,Z942⟩,(R u32 Z1591 32),Z2361⟩,⟨⟨Z454,Z3333,Z454,Z454⟩,⟨(R u6 Z1076 6),Z3950,(R u6 Z1076 6),(R u6 Z1076 6)⟩,Z1798,Z2565⟩,⟨⟨(R Z604 u5 5),Z3515,(R Z604 u5 5),(R Z604 u5 5)⟩,⟨(R u57 Z1235 57),Z4033,(R u57 Z1235 57),(R u57 Z1235 57)⟩,(R u70 Z1944 70),(R u100 Z2690 100)⟩,⟨⟨(R u48 (R u32 Z758 32) 48),Z3691,(R u48 (R u32 Z758 32) 48),(R u48 (R u32 Z758 32) 48)⟩,⟨Z1449,Z4154,Z1449,Z1449⟩,Z2170,Z2800⟩⟩,⟨⟨⟨(R u7 (R Z298 u5 5) 7),(R u57 (R u26 Z2955 26) 57),(R u7 (R Z298 u5 5) 7),(R u7 (R Z298 u5 5) 7)⟩,⟨Z976,Z3884,Z976,Z976⟩,(R u1 Z1650 1),Z2425⟩,⟨⟨Z495,Z3382,Z495,Z495⟩,⟨(R u7 Z1116 7),Z3972,(R u7 Z1116 7),(R u7 Z1116 7)⟩,(R u100 Z1843 100),Z2597⟩,⟨⟨(R u6 Z635 6),Z3550,(R u6 Z635 6),(R u6 Z635 6)⟩,⟨(R u26 Z1293 26),Z4070,(R u26 Z1293 26),(R u26 Z1293 26)⟩,(R u71 Z1991 71),Z2721⟩,⟨⟨(R u65 Z826 65),Z3735,(R u65 Z826 65),(R u65 Z826 65)⟩,(R Z1476 u125 125),Z2223,Z2818⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z15 1),Z2824,(R u1 Z15 1),(R u1 Z15 1)⟩,⟨(R u65 Z835 65),Z3756,(R u65 Z835 65),(R u65 Z835 65)⟩,Z1481,(R u100 Z2251 100)⟩,⟨⟨(R u71 Z309 71),(R (R (R Z3101 u122 122) u123 123) u128 128),(R u71 Z309 71),(R u71 Z309 71)⟩,⟨Z983,Z3897,Z983,Z983⟩,(R u65 Z1670 65),(R Z2432 u112 112)⟩,⟨⟨Z506,Z3390,Z506,Z506⟩,⟨(R u7 Z1126 7),Z3977,(R u7 Z1126 7),(R u7 Z1126 7)⟩,(R u100 Z1850 100),Z2607⟩,⟨⟨(R u6 Z647 6),Z3569,(R u6 Z647 6),(R u6 Z647 6)⟩,⟨Z1339,(R Z4075 u62 62),Z1339,Z1339⟩,(R u71 Z2000 71),Z2726⟩⟩,⟨⟨⟨(R u6 (R u1 Z40 1) 6),Z2849,(R u6 (R u1 Z40 1) 6),(R u6 (R u1 Z40 1) 6)⟩,⟨Z884,Z3787,Z884,Z884⟩,(R u32 Z1536 32),(R Z2300 u47 47)⟩,⟨⟨(R u1 Z370 1),Z3211,(R u1 Z370 1),(R u1 Z370 1)⟩,⟨Z1013,Z3919,Z1013,Z1013⟩,(R Z1716 u36 36),(R u57 Z2496 57)⟩,⟨⟨Z542,Z3439,Z542,Z542⟩,⟨Z1163,Z4001,Z1163,Z1163⟩,Z1883,(R Z2644 u123 123)⟩,⟨⟨Z682,Z3615,Z682,Z682⟩,⟨(R Z1372 u123 123),Z4118,(R Z1372 u123 123),(R Z1372 u123 123)⟩,(R u121 Z2100 121),Z2753⟩⟩,⟨⟨⟨Z141,Z2880,Z141,Z141⟩,⟨Z921,Z3825,Z921,Z921⟩,Z1575,(R Z2328 u125 125)⟩,⟨⟨Z417,Z3317,Z417,Z417⟩,⟨(R Z1051 u69 69),Z3937,(R Z1051 u69 69),(R Z1051 u69 69)⟩,(R Z1768 u36 36),Z2537⟩,⟨⟨Z578,Z3495,Z578,Z578⟩,⟨(R Z1214 u96 96),Z4018,(R Z1214 u96 96),(R Z1214 u96 96)⟩,(R u6 Z1918 6),(R u100 Z2679 100)⟩,⟨⟨(R u71 Z729 71),Z3651,(R u71 Z729 71),(R u71 Z729 71)⟩,⟨Z1411,Z4136,Z1411,Z1411⟩,Z2147,Z2785⟩⟩,⟨⟨⟨(R u70 Z275 70),(R u57 Z2916 57),(R u70 Z275 70),(R u70 Z275 70)⟩,⟨Z950,Z3865,Z950,Z950⟩,(R u32 Z1597 32),Z2374⟩,⟨⟨(R Z473 u90 90),Z3351,(R Z473 u90 90),(R Z473 u90 90)⟩,⟨(R u70 Z1091 70),Z3959,(R u70 Z1091 70),(R u70 Z1091 70)⟩,(R u100 Z1830 100),Z2573⟩,⟨⟨Z613,Z3524,Z613,Z613⟩,⟨(R u121 Z1261 121),Z4041,(R u121 Z1261 121),(R u121 Z1261 121)⟩,(R u70 Z1951 70),Z2700⟩,⟨⟨(R u1 Z795 1),Z3710,(R u1 Z795 1),(R u1 Z795 1)⟩,⟨Z1454,(R Z4159 u60 60),Z1454,Z1454⟩,(R (R Z2195 u47 47) u59 59),Z2806⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),Z2835,(R u65 Z21 65),(R u65 Z21 65)⟩,⟨(R u26 Z847 26),Z3761,(R u26 Z847 26),(R u26 Z847 26)⟩,(R u26 Z1486 26),(R u100 Z2258 100)⟩,⟨⟨(R u71 Z313 71),(R u57 Z3117 57),(R u71 Z313 71),(R u71 Z313 71)⟩,⟨Z992,Z3901,Z992,Z992⟩,(R u65 Z1679 65),(R u48 Z2448 48)⟩,⟨⟨Z513,Z3413,Z513,Z513⟩,⟨Z1132,Z3981,Z1132,Z1132⟩,Z1857,Z2617⟩,⟨⟨(R u6 Z653 6),Z3575,(R u6 Z653 6),(R u6 Z653 6)⟩,⟨(R Z1346 u59 59),Z4081,(R Z1346 u59 59),(R Z1346 u59 59)⟩,Z2005,Z2732⟩⟩,⟨⟨⟨(R u70 (R u65 Z66 65) 70),Z2855,(R u70 (R u65 Z66 65) 70),(R u70 (R u65 Z66 65) 70)⟩,⟨(R Z897 u90 90),Z3794,(R Z897 u90 90),(R Z897 u90 90)⟩,(R u32 Z1540 32),Z2304⟩,⟨⟨(R u1 Z382 1),(R Z3235 u47 47),(R u1 Z382 1),(R u1 Z382 1)⟩,⟨(R Z1025 u5 5),Z3925,(R Z1025 u5 5),(R Z1025 u5 5)⟩,Z1725,(R u57 Z2503 57)⟩,⟨⟨Z552,Z3446,Z552,Z552⟩,⟨Z1170,Z4005,Z1170,Z1170⟩,Z1890,Z2648⟩,⟨⟨(R u7 Z694 7),Z3619,(R u7 Z694 7),(R u7 Z694 7)⟩,⟨(R u32 (R u26 Z1376 26) 32),Z4122,(R u32 (R u26 Z1376 26) 32),(R u32 (R u26 Z1376 26) 32)⟩,(R u121 Z2107 121),Z2759⟩⟩,⟨⟨⟨Z188,Z2884,Z188,Z188⟩,⟨Z928,Z3829,Z928,Z928⟩,(R Z1581 u96 96),(R u48 Z2333 48)⟩,⟨⟨(R u26 Z431 26),Z3321,(R u26 Z431 26),(R u26 Z431 26)⟩,⟨Z1057,Z3941,Z1057,Z1057⟩,(R u100 Z1775 100),Z2551⟩,⟨⟨Z587,Z3501,Z587,Z587⟩,⟨(R u57 (R u26 Z1223 26) 57),Z4025,(R u57 (R u26 Z1223 26) 57),(R u57 (R u26 Z1223 26) 57)⟩,(R u6 Z1924 6),(R u100 Z2683 100)⟩,⟨⟨Z739,Z3666,Z739,Z739⟩,⟨(R (R Z1424 u90 90) u96 96),Z4147,(R (R Z1424 u90 90) u96 96),(R (R Z1424 u90 90) u96 96)⟩,Z2156,Z2790⟩⟩,⟨⟨⟨(R u70 Z279 70),(R u57 Z2927 57),(R u70 Z279 70),(R u70 Z279 70)⟩,⟨Z958,Z3870,Z958,Z958⟩,(R u32 Z1610 32),(R Z2379 u112 112)⟩,⟨⟨Z480,Z3359,Z480,Z480⟩,⟨(R u70 Z1099 70),Z3965,(R u70 Z1099 70),(R u70 Z1099 70)⟩,(R u100 Z1835 100),Z2586⟩,⟨⟨Z622,Z3534,Z622,Z622⟩,⟨(R u26 Z1274 26),(R Z4045 u60 60),(R u26 Z1274 26),(R u26 Z1274 26)⟩,(R u7 Z1965 7),Z2704⟩,⟨⟨(R u1 Z806 1),Z3716,(R u1 Z806 1),(R u1 Z806 1)⟩,⟨Z1459,(R Z4163 u62 62),Z1459,Z1459⟩,Z2211,Z2810⟩⟩⟩,⟨⟨⟨⟨(R u65 Z26 65),Z2839,(R u65 Z26 65),(R u65 Z26 65)⟩,⟨(R u26 Z856 26),Z3775,(R u26 Z856 26),(R u26 Z856 26)⟩,Z1516,Z2265⟩,⟨⟨(R u7 (R u6 Z317 6) 7),(R u57 Z3124 57),(R u7 (R u6 Z317 6) 7),(R u7 (R u6 Z317 6) 7)⟩,⟨Z1000,Z3905,Z1000,Z1000⟩,(R u65 Z1685 65),(R u48 (R Z2457 u47 47) 48)⟩,⟨⟨Z522,Z3424,Z522,Z522⟩,⟨(R u71 Z1146 71),Z3987,(R u71 Z1146 71),(R u71 Z1146 71)⟩,Z1864,Z2623⟩,⟨⟨(R u70 Z667 70),Z3589,(R u70 Z667 70),(R u70 Z667 70)⟩,⟨Z1351,Z4086,Z1351,Z1351⟩,(R Z2034 u36 36),Z2739⟩⟩,⟨⟨⟨(R u7 (R u1 Z89 1) 7),Z2859,(R u7 (R u1 Z89 1) 7),(R u7 (R u1 Z89 1) 7)⟩,⟨Z903,Z3803,Z903,Z903⟩,Z1547,Z2311⟩,⟨⟨(R u65 Z399 65),(R (R (R Z3258 u123 123) u125 125) u128 128),(R u65 Z399 65),(R u65 Z399 65)⟩,⟨Z1034,Z3929,Z1034,Z1034⟩,(R u100 Z1733 100),(R u121 Z2519 121)⟩,⟨⟨Z563,Z3462,Z563,Z563⟩,⟨(R u32 Z1178 32),(R Z4009 u60 60),(R u32 Z1178 32),(R u32 Z1178 32)⟩,(R Z1901 u69 69),(R (R Z2671 u36 36) u60 60)⟩,⟨⟨(R Z709 u47 47),Z3632,(R Z709 u47 47),(R Z709 u47 47)⟩,⟨(R u32 Z1381 32),Z4127,(R u32 Z1381 32),(R u32 Z1381 32)⟩,Z2132,(R Z2777 u62 62)⟩⟩,⟨⟨⟨(R u6 Z258 6),Z2889,(R u6 Z258 6),(R u6 Z258 6)⟩,⟨Z935,Z3833,Z935,Z935⟩,(R Z1585 u96 96),(R u48 Z2342 48)⟩,⟨⟨Z443,Z3327,Z443,Z443⟩,⟨(R u6 Z1069 6),Z3945,(R u6 Z1069 6),(R u6 Z1069 6)⟩,Z1784,Z2562⟩,⟨⟨Z599,Z3510,Z599,Z599⟩,⟨(R u57 Z1231 57),(R Z4029 u60 60),(R u57 Z1231 57),(R u57 Z1231 57)⟩,(R u70 Z1938 70),(R u100 Z2687 100)⟩,⟨⟨(R u32 Z751 32),Z3683,(R u32 Z751 32),(R u32 Z751 32)⟩,⟨Z1431,(R Z4151 u62 62),Z1431,Z1431⟩,(R Z2167 u122 122),Z2794⟩⟩,⟨⟨⟨(R u7 Z287 7),(R u121 Z2944 121),(R u7 Z287 7),(R u7 Z287 7)⟩,⟨Z972,Z3881,Z972,Z972⟩,Z1640,Z2421⟩,⟨⟨Z487,Z3376,Z487,Z487⟩,⟨Z1105,Z3969,Z1105,Z1105⟩,(R u100 Z1839 100),(R Z2592 u122 122)⟩,⟨⟨(R Z631 u69 69),Z3543,(R Z631 u69 69),(R Z631 u69 69)⟩,⟨(R u26 Z1290 26),Z4066,(R u26 Z1290 26),(R u26 Z1290 26)⟩,(R u7 Z1977 7),Z2712⟩,⟨⟨Z814,Z3722,Z814,Z814⟩,⟨Z1466,(R Z4167 u62 62),Z1466,Z1466⟩,(R Z2220 u123 123),Z2814⟩⟩⟩,⟨⟨⟨⟨(R u65 Z33 65),Z2844,(R u65 Z33 65),(R u65 Z33 65)⟩,⟨Z868,Z3782,Z868,Z868⟩,(R (R Z1530 u90 90) u96 96),Z2285⟩,⟨⟨(R u71 (R u70 Z343 70) 71),(R (R (R Z3206 u122 122) u125 125) u128 128),(R u71 (R u70 Z343 70) 71),(R u71 (R u70 Z343 70) 71)⟩,⟨Z1004,Z3911,Z1004,Z1004⟩,Z1699,(R u48 Z2461 48)⟩,⟨⟨Z528,Z3433,Z528,Z528⟩,⟨(R u71 Z1153 71),Z3995,(R u71 Z1153 71),(R u71 Z1153 71)⟩,(R Z1875 u5 5),Z2636⟩,⟨⟨(R u70 Z674 70),Z3596,(R u70 Z674 70),(R u70 Z674 70)⟩,⟨Z1360,Z4113,Z1360,Z1360⟩,(R Z2061 u112 112),(R Z2748 u125 125)⟩⟩,⟨⟨⟨(R u71 (R u65 Z115 65) 71),Z2869,(R u71 (R u65 Z115 65) 71),(R u71 (R u65 Z115 65) 71)⟩,⟨Z911,Z3809,Z911,Z911⟩,Z1560,(R Z2323 u125 125)⟩,⟨⟨(R u65 Z408 65),(R u48 Z3272 48),(R u65 Z408 65),(R u65 Z408 65)⟩,⟨Z1041,(R Z3933 u60 60),Z1041,Z1041⟩,Z1757,(R u121 Z2528 121)⟩,⟨⟨Z574,Z3483,Z574,Z574⟩,⟨Z1196,Z4013,Z1196,Z1196⟩,Z1905,Z2675⟩,⟨⟨(R u71 Z721 71),Z3642,(R u71 Z721 71),(R u71 Z721 71)⟩,⟨(R u26 Z1389 26),Z4131,(R u26 Z1389 26),(R u26 Z1389 26)⟩,(R Z2140 u41 41),Z2781⟩⟩,⟨⟨⟨(R u70 Z271 70),(R Z2909 u128 128),(R u70 Z271 70),(R u70 Z271 70)⟩,⟨Z945,Z3840,Z945,Z945⟩,(R u32 Z1592 32),Z2362⟩,⟨⟨Z460,Z3335,Z460,Z460⟩,⟨(R u6 Z1077 6),Z3951,(R u6 Z1077 6),(R u6 Z1077 6)⟩,(R u100 Z1826 100),Z2566⟩,⟨⟨Z607,Z3517,Z607,Z607⟩,⟨(R u121 Z1255 121),Z4034,(R u121 Z1255 121),(R u121 Z1255 121)⟩,(R u70 Z1946 70),Z2691⟩,⟨⟨(R (R Z789 u96 96) u112 112),Z3692,(R (R Z789 u96 96) u112 112),(R (R Z789 u96 96) u112 112)⟩,⟨Z1450,(R Z4155 u60 60),Z1450,Z1450⟩,(R (R (R Z2191 u41 41) u47 47) u59 59),Z2801⟩⟩,⟨⟨⟨(R u71 Z301 71),(R u57 (R u26 Z2956 26) 57),(R u71 Z301 71),(R u71 Z301 71)⟩,⟨Z977,Z3885,Z977,Z977⟩,(R u1 Z1653 1),Z2427⟩,⟨⟨Z496,Z3384,Z496,Z496⟩,⟨(R u7 Z1118 7),(R Z3973 u60 60),(R u7 Z1118 7),(R u7 Z1118 7)⟩,(R u100 Z1846 100),Z2598⟩,⟨⟨(R u6 Z638 6),Z3563,(R u6 Z638 6),(R u6 Z638 6)⟩,⟨(R u26 Z1294 26),Z4071,(R u26 Z1294 26),(R u26 Z1294 26)⟩,(R u71 Z1993 71),Z2722⟩,⟨⟨(R u65 Z828 65),Z3737,(R u65 Z828 65),(R u65 Z828 65)⟩,(R Z1477 u125 125),(R u48 Z2224 48),Z2819⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z16 1),Z2832,(R u1 Z16 1),(R u1 Z16 1)⟩,⟨(R u65 Z837 65),Z3758,(R u65 Z837 65),(R u65 Z837 65)⟩,(R u32 (R u26 Z1482 26) 32),Z2252⟩,⟨⟨(R u71 Z310 71),(R (R Z3102 u122 122) u123 123),(R u71 Z310 71),(R u71 Z310 71)⟩,⟨Z985,Z3898,Z985,Z985⟩,(R u65 Z1673 65),(R Z2433 u112 112)⟩,⟨⟨Z507,Z3403,Z507,Z507⟩,⟨(R u7 Z1127 7),Z3978,(R u7 Z1127 7),(R u7 Z1127 7)⟩,(R u100 Z1851 100),Z2613⟩,⟨⟨(R u6 Z648 6),Z3570,(R u6 Z648 6),(R u6 Z648 6)⟩,⟨Z1343,Z4076,Z1343,Z1343⟩,(R u71 Z2002 71),Z2727⟩⟩,⟨⟨⟨(R u6 (R u1 Z41 1) 6),Z2850,(R u6 (R u1 Z41 1) 6),(R u6 (R u1 Z41 1) 6)⟩,⟨(R Z892 u90 90),Z3789,(R Z892 u90 90),(R Z892 u90 90)⟩,(R u32 Z1537 32),(R Z2301 u41 41)⟩,⟨⟨(R u1 Z373 1),(R (R Z3232 u47 47) u59 59),(R u1 Z373 1),(R u1 Z373 1)⟩,⟨Z1017,Z3920,Z1017,Z1017⟩,(R u100 Z1720 100),(R u57 Z2497 57)⟩,⟨⟨Z545,Z3441,Z545,Z545⟩,⟨Z1164,Z4002,Z1164,Z1164⟩,Z1884,(R Z2645 u123 123)⟩,⟨⟨Z686,Z3616,Z686,Z686⟩,⟨(R Z1373 u123 123),Z4119,(R Z1373 u123 123),(R Z1373 u123 123)⟩,(R u121 Z2102 121),Z2754⟩⟩,⟨⟨⟨(R Z163 u36 36),Z2881,(R Z163 u36 36),(R Z163 u36 36)⟩,⟨Z924,Z3826,Z924,Z924⟩,Z1576,Z2329⟩,⟨⟨Z421,Z3318,Z421,Z421⟩,⟨(R Z1053 u69 69),Z3938,(R Z1053 u69 69),(R Z1053 u69 69)⟩,(R Z1769 u36 36),Z2541⟩,⟨⟨Z579,Z3496,Z579,Z579⟩,⟨(R Z1215 u96 96),Z4021,(R Z1215 u96 96),(R Z1215 u96 96)⟩,(R u6 Z1920 6),Z2680⟩,⟨⟨(R u71 Z730 71),Z3661,(R u71 Z730 71),(R u71 Z730 71)⟩,⟨Z1421,(R Z4137 u60 60),Z1421,Z1421⟩,Z2148,Z2786⟩⟩,⟨⟨⟨(R u70 Z276 70),(R u57 Z2918 57),(R u70 Z276 70),(R u70 Z276 70)⟩,⟨Z951,Z3866,Z951,Z951⟩,(R u32 Z1601 32),(R Z2376 u112 112)⟩,⟨⟨Z474,Z3352,Z474,Z474⟩,⟨(R u70 Z1093 70),Z3960,(R u70 Z1093 70),(R u70 Z1093 70)⟩,(R u100 Z1832 100),Z2579⟩,⟨⟨Z616,Z3528,Z616,Z616⟩,⟨(R Z1263 u90 90),Z4042,(R Z1263 u90 90),(R Z1263 u90 90)⟩,Z1952,Z2701⟩,⟨⟨(R u1 Z798 1),Z3712,(R u1 Z798 1),(R u1 Z798 1)⟩,⟨Z1455,(R Z4160 u62 62),Z1455,Z1455⟩,(R (R (R Z2196 u41 41) u47 47) u59 59),Z2807⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),Z2836,(R u65 Z22 65),(R u65 Z22 65)⟩,⟨Z849,Z3762,Z849,Z849⟩,(R u26 Z1487 26),Z2259⟩,⟨⟨(R u71 (R Z314 u69 69) 71),(R u57 Z3118 57),(R u71 (R Z314 u69 69) 71),(R u71 (R Z314 u69 69) 71)⟩,⟨Z994,Z3902,Z994,Z994⟩,(R u65 Z1681 65),(R u48 Z2450 48)⟩,⟨⟨Z516,Z3415,Z516,Z516⟩,⟨(R u71 Z1139 71),Z3982,(R u71 Z1139 71),(R u71 Z1139 71)⟩,Z1858,(R Z2618 u59 59)⟩,⟨⟨Z656,Z3577,Z656,Z656⟩,⟨(R Z1347 u59 59),Z4083,(R Z1347 u59 59),(R Z1347 u59 59)⟩,Z2011,Z2733⟩⟩,⟨⟨⟨(R u70 (R u65 Z67 65) 70),Z2856,(R u70 (R u65 Z67 65) 70),(R u70 (R u65 Z67 65) 70)⟩,⟨Z898,Z3799,Z898,Z898⟩,(R u32 Z1541 32),Z2306⟩,⟨⟨(R u1 Z385 1),(R (R Z3236 u47 47) u59 59),(R u1 Z385 1),(R u1 Z385 1)⟩,⟨(R Z1027 u5 5),Z3926,(R Z1027 u5 5),(R Z1027 u5 5)⟩,Z1727,(R u57 Z2505 57)⟩,⟨⟨Z553,Z3454,Z553,Z553⟩,⟨(R u32 Z1172 32),Z4006,(R u32 Z1172 32),(R u32 Z1172 32)⟩,Z1892,Z2651⟩,⟨⟨(R u7 Z697 7),Z3620,(R u7 Z697 7),(R u7 Z697 7)⟩,⟨(R u26 Z1377 26),Z4123,(R u26 Z1377 26),(R u26 Z1377 26)⟩,(R u121 Z2109 121),Z2760⟩⟩,⟨⟨⟨(R u6 Z255 6),Z2885,(R u6 Z255 6),(R u6 Z255 6)⟩,⟨Z929,Z3830,Z929,Z929⟩,(R Z1582 u96 96),Z2334⟩,⟨⟨(R u26 Z433 26),Z3322,(R u26 Z433 26),(R u26 Z433 26)⟩,⟨(R u6 Z1060 6),Z3942,(R u6 Z1060 6),(R u6 Z1060 6)⟩,(R u100 Z1777 100),Z2553⟩,⟨⟨Z590,Z3505,Z590,Z590⟩,⟨(R u57 (R u26 Z1225 26) 57),Z4026,(R u57 (R u26 Z1225 26) 57),(R u57 (R u26 Z1225 26) 57)⟩,(R u6 Z1925 6),Z2684⟩,⟨⟨(R u32 Z745 32),Z3670,(R u32 Z745 32),(R u32 Z745 32)⟩,⟨(R (R Z1427 u90 90) u96 96),Z4148,(R (R Z1427 u90 90) u96 96),(R (R Z1427 u90 90) u96 96)⟩,Z2161,Z2791⟩⟩,⟨⟨⟨(R u70 (R Z280 u69 69) 70),(R (R u57 (R Z2929 u41 41) 57) u59 59),(R u70 (R Z280 u69 69) 70),(R u70 (R Z280 u69 69) 70)⟩,⟨Z964,Z3872,Z964,Z964⟩,(R u32 Z1611 32),(R Z2381 u112 112)⟩,⟨⟨Z481,Z3372,Z481,Z481⟩,⟨(R u70 Z1100 70),Z3966,(R u70 Z1100 70),(R u70 Z1100 70)⟩,(R u100 Z1836 100),(R Z2588 u122 122)⟩,⟨⟨Z625,Z3538,Z625,Z625⟩,⟨(R u26 Z1275 26),(R Z4046 u62 62),(R u26 Z1275 26),(R u26 Z1275 26)⟩,(R u7 Z1968 7),Z2706⟩,⟨⟨(R u1 Z808 1),Z3718,(R u1 Z808 1),(R u1 Z808 1)⟩,⟨Z1460,Z4164,Z1460,Z1460⟩,Z2214,Z2811⟩⟩⟩,⟨⟨⟨⟨(R u65 Z27 65),Z2840,(R u65 Z27 65),(R u65 Z27 65)⟩,⟨Z858,Z3776,Z858,Z858⟩,Z1517,(R u100 Z2269 100)⟩,⟨⟨(R u7 (R u6 Z318 6) 7),(R Z3129 u62 62),(R u7 (R u6 Z318 6) 7),(R u7 (R u6 Z318 6) 7)⟩,⟨Z1001,Z3906,Z1001,Z1001⟩,Z1687,(R u48 (R Z2458 u47 47) 48)⟩,⟨⟨Z524,Z3425,Z524,Z524⟩,⟨(R u71 Z1148 71),Z3988,(R u71 Z1148 71),(R u71 Z1148 71)⟩,Z1866,Z2626⟩,⟨⟨(R u70 Z668 70),Z3591,(R u70 Z668 70),(R u70 Z668 70)⟩,⟨Z1353,(R Z4087 u60 60),Z1353,Z1353⟩,(R u100 Z2038 100),Z2742⟩⟩,⟨⟨⟨(R u7 (R u1 Z99 1) 7),Z2862,(R u7 (R u1 Z99 1) 7),(R u7 (R u1 Z99 1) 7)⟩,⟨Z905,Z3805,Z905,Z905⟩,Z1549,Z2315⟩,⟨⟨(R u65 Z402 65),(R (R (R Z3259 u123 123) u125 125) u128 128),(R u65 Z402 65),(R u65 Z402 65)⟩,⟨Z1035,Z3930,Z1035,Z1035⟩,Z1736,(R u121 Z2522 121)⟩,⟨⟨Z567,Z3463,Z567,Z567⟩,⟨(R u32 Z1181 32),(R Z4010 u60 60),(R u32 Z1181 32),(R u32 Z1181 32)⟩,(R Z1902 u69 69),(R (R Z2672 u36 36) u60 60)⟩,⟨⟨(R u71 Z714 71),Z3633,(R u71 Z714 71),(R u71 Z714 71)⟩,⟨Z1383,Z4128,Z1383,Z1383⟩,Z2135,(R Z2778 u62 62)⟩⟩,⟨⟨⟨(R u6 Z259 6),(R Z2906 u128 128),(R u6 Z259 6),(R u6 Z259 6)⟩,⟨Z937,Z3835,Z937,Z937⟩,(R u32 Z1589 32),(R Z2354 u62 62)⟩,⟨⟨Z448,Z3328,Z448,Z448⟩,⟨(R u6 Z1073 6),Z3946,(R u6 Z1073 6),(R u6 Z1073 6)⟩,Z1786,Z2563⟩,⟨⟨(R Z601 u5 5),Z3512,(R Z601 u5 5),(R Z601 u5 5)⟩,⟨(R u57 Z1232 57),(R Z4030 u62 62),(R u57 Z1232 57),(R u57 Z1232 57)⟩,(R u70 Z1940 70),Z2688⟩,⟨⟨(R u48 Z752 48),Z3689,(R u48 Z752 48),(R u48 Z752 48)⟩,⟨Z1436,Z4152,Z1436,Z1436⟩,(R Z2168 u122 122),Z2796⟩⟩,⟨⟨⟨(R u7 Z295 7),(R (R (R (R u121 Z2945 121) u122 122) u123 123) u125 125),(R u7 Z295 7),(R u7 Z295 7)⟩,⟨Z973,Z3882,Z973,Z973⟩,(R u1 Z1644 1),Z2422⟩,⟨⟨Z490,Z3378,Z490,Z490⟩,⟨Z1110,Z3970,Z1110,Z1110⟩,(R u100 Z1840 100),(R Z2593 u122 122)⟩,⟨⟨(R Z632 u69 69),Z3545,(R Z632 u69 69),(R Z632 u69 69)⟩,⟨(R u26 Z1291 26),Z4067,(R u26 Z1291 26),(R u26 Z1291 26)⟩,(R Z1979 u47 47),Z2713⟩,⟨⟨(R u65 Z821 65),Z3724,(R u65 Z821 65),(R u65 Z821 65)⟩,Z1468,(R Z2221 u123 123),Z2815⟩⟩⟩,⟨⟨⟨⟨(R (R u65 Z34 65) u69 69),Z2845,(R (R u65 Z34 65) u69 69),(R (R u65 Z34 65) u69 69)⟩,⟨Z872,Z3783,Z872,Z872⟩,(R (R Z1533 u90 90) u96 96),(R (R Z2297 u41 41) u47 47)⟩,⟨⟨(R u71 (R u70 Z344 70) 71),(R (R (R Z3207 u122 122) u125 125) u128 128),(R u71 (R u70 Z344 70) 71),(R u71 (R u70 Z344 70) 71)⟩,⟨Z1006,Z3912,Z1006,Z1006⟩,Z1701,Z2488⟩,⟨⟨Z529,Z3434,Z529,Z529⟩,⟨(R u71 Z1155 71),Z3996,(R u71 Z1155 71),(R u71 Z1155 71)⟩,(R Z1876 u5 5),Z2639⟩,⟨⟨(R u70 Z676 70),Z3611,(R u70 Z676 70),(R u70 Z676 70)⟩,⟨Z1365,Z4114,Z1365,Z1365⟩,(R u121 Z2093 121),(R Z2750 u125 125)⟩⟩,⟨⟨⟨(R u71 (R u65 Z125 65) 71),Z2874,(R u71 (R u65 Z125 65) 71),(R u71 (R u65 Z125 65) 71)⟩,⟨Z913,Z3816,Z913,Z913⟩,Z1571,(R Z2325 u125 125)⟩,⟨⟨(R u65 Z409 65),(R u32 Z3273 32),(R u65 Z409 65),(R u65 Z409 65)⟩,⟨Z1043,(R Z3934 u60 60),Z1043,Z1043⟩,Z1758,(R u121 Z2529 121)⟩,⟨⟨Z575,Z3486,Z575,Z575⟩,⟨Z1202,Z4014,Z1202,Z1202⟩,(R u6 Z1909 6),(R u100 Z2676 100)⟩,⟨⟨(R u71 Z723 71),Z3644,(R u71 Z723 71),(R u71 Z723 71)⟩,⟨(R u32 Z1392 32),Z4133,(R u32 Z1392 32),(R u32 Z1392 32)⟩,(R Z2141 u41 41),Z2782⟩⟩,⟨⟨⟨(R u70 Z272 70),(R Z2910 u128 128),(R u70 Z272 70),(R u70 Z272 70)⟩,⟨Z947,Z3841,Z947,Z947⟩,(R u32 Z1593 32),Z2363⟩,⟨⟨(R Z468 u90 90),Z3337,(R Z468 u90 90),(R Z468 u90 90)⟩,⟨Z1079,Z3952,Z1079,Z1079⟩,(R u100 Z1827 100),Z2567⟩,⟨⟨Z609,Z3519,Z609,Z609⟩,⟨(R u121 Z1257 121),Z4037,(R u121 Z1257 121),(R u121 Z1257 121)⟩,(R u70 Z1947 70),(R u100 Z2692 100)⟩,⟨⟨(R (R Z790 u96 96) u112 112),Z3696,(R (R Z790 u96 96) u112 112),(R (R Z790 u96 96) u112 112)⟩,⟨Z1451,(R Z4156 u62 62),Z1451,Z1451⟩,(R (R Z2192 u41 41) u47 47),Z2802⟩⟩,⟨⟨⟨(R u71 Z302 71),Z3098,(R u71 Z302 71),(R u71 Z302 71)⟩,⟨Z979,Z3886,Z979,Z979⟩,(R u1 Z1656 1),(R Z2429 u112 112)⟩,⟨⟨Z500,Z3385,Z500,Z500⟩,⟨(R u7 Z1120 7),(R Z3974 u60 60),(R u7 Z1120 7),(R u7 Z1120 7)⟩,(R u100 Z1847 100),Z2600⟩,⟨⟨(R u6 Z641 6),Z3564,(R u6 Z641 6),(R u6 Z641 6)⟩,⟨(R u26 Z1295 26),Z4072,(R u26 Z1295 26),(R u26 Z1295 26)⟩,(R u71 Z1994 71),Z2723⟩,⟨⟨(R u65 Z830 65),Z3739,(R u65 Z830 65),(R u65 Z830 65)⟩,(R Z1478 u125 125),Z2227,Z2820⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p2223028 ok2223028)
