import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H3_R1_H4_R1_H4_R1_H4_R1_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H1_R1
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
private def s2176902 : Store4 := (node (node (node (node (node (node (lf 286739) (lf 110016824881924623630434348) (lf 286739) (lf 286739)) (node (lf 55528894308389) (lf 3178861) (lf 55528894308389) (lf 55528894308389)) (lf 106115557187765) (lf 52232641372183)) (node (node (lf 1433735) (lf 62129856716849) (lf 1433735) (lf 1433735)) (node (lf 128105521225897) (lf 12885426183) (lf 128105521225897) (lf 128105521225897)) (lf 292768064666533936) (lf 68725718605901)) (node (node (lf 84022336846697872777953286) (lf 141304224522429) (lf 84022336846697872777953286) (lf 84022336846697872777953286)) (node (lf 97318524526761) (lf 126454038577176) (lf 97318524526761) (lf 97318524526761)) (lf 1035941177416278150) (lf 17248755921)) (node (node (lf 1286173) (lf 3195157) (lf 1286173) (lf 1286173)) (node (lf 31339772813337) (lf 139650862661696) (lf 31339772813337) (lf 31339772813337)) (lf 1695823) (lf 57731273498665))) (node (node (node (lf 1105927) (lf 139104127590605) (lf 1105927) (lf 1105927)) (node (lf 30239321546787) (lf 1187845) (lf 30239321546787) (lf 30239321546787)) (lf 7084401006900703232156) (lf 9076770979996205891734)) (node (node (lf 1543675923) (lf 132507057856721) (lf 1543675923) (lf 1543675923)) (node (lf 1417261) (lf 16107044871) (lf 1417261) (lf 1417261)) (lf 141300197728417) (lf 16980353237)) (node (node (lf 7896026205551422750854) (lf 141304358953151) (lf 7896026205551422750854) (lf 7896026205551422750854)) (node (lf 12282388627) (lf 131952670539816) (lf 12282388627) (lf 12282388627)) (lf 119310502125765) (lf 59380608049220)) (node (node (lf 14832345237) (lf 3178789) (lf 14832345237) (lf 14832345237)) (node (lf 3825541145) (lf 138552693194836) (lf 3825541145) (lf 3825541145)) (lf 16040714439) (lf 132506789404901))) (node (node (node (lf 7379382255801213173892) (lf 69826572574799) (lf 7379382255801213173892) (lf 7379382255801213173892)) (node (lf 819750800968704134) (lf 13422862408) (lf 819750800968704134) (lf 819750800968704134)) (lf 69823216705591) (lf 119311441764505)) (node (node (lf 29139004465171) (lf 2023635) (lf 29139004465171) (lf 29139004465171)) (node (lf 12684992677) (lf 12885426193) (lf 12684992677) (lf 12684992677)) (lf 46734412161093) (lf 14967070935)) (node (node (lf 119309428007063) (lf 17249067249) (lf 119309428007063) (lf 119309428007063)) (node (lf 6936804533563976614036) (lf 102266795671606) (lf 6936804533563976614036) (lf 6936804533563976614036)) (lf 1663051) (lf 1062975421309026468)) (node (node (lf 10671579287) (lf 3277117) (lf 10671579287) (lf 10671579287)) (node (lf 279256166205571098) (lf 128658162139236) (lf 279256166205571098) (lf 279256166205571098)) (lf 8855378520966094717072) (lf 7449976939))) (node (node (node (lf 1679493) (lf 140203907735759) (lf 1679493) (lf 1679493)) (node (lf 97318121824421) (lf 16912523388) (lf 97318121824421) (lf 97318121824421)) (lf 140200551866551) (lf 121510733439179)) (node (node (lf 117110136316053) (lf 1024059) (lf 117110136316053) (lf 117110136316053)) (node (lf 12819226795) (lf 16107044881) (lf 12819226795) (lf 12819226795)) (lf 47833655337027) (lf 9371950412022486253726)) (node (node (lf 50031738707987) (lf 3350935) (lf 50031738707987) (lf 50031738707987)) (node (lf 105015777091735) (lf 119859250413626) (lf 105015777091735) (lf 105015777091735)) (lf 7315529805) (lf 131407277777063)) (node (node (lf 106113677893785) (lf 3195211) (lf 106113677893785) (lf 106113677893785)) (lf 35738222026805) (lf 50583239688212) (lf 1941613)))) (node (node (node (node (lf 1204357) (lf 132507057873101) (lf 1204357) (lf 1204357)) (node (lf 88255274414894044026257412) (lf 3162479) (lf 88255274414894044026257412) (lf 88255274414894044026257412)) (lf 103916399665325) (lf 423386749323493398)) (node (node (lf 1695919) (lf 4169459615997977296944) (lf 1695919) (lf 1695919)) (node (lf 8560118009301034123428) (lf 14227767303) (lf 8560118009301034123428) (lf 8560118009301034123428)) (lf 292766964886405152) (lf 12839492372788973043740)) (node (node (lf 118207768879251) (lf 140754468700348) (lf 118207768879251) (lf 118207768879251)) (node (lf 106114751766697) (lf 139648178307096) (lf 106114751766697) (lf 106114751766697)) (lf 44535120453701) (lf 999920078052524192)) (node (node (lf 6241394717) (lf 3211543) (lf 6241394717) (lf 6241394717)) (node (lf 4362543159) (lf 125357748158536) (lf 4362543159) (lf 4362543159)) (lf 5302214727) (lf 7047274569))) (node (node (node (lf 581639) (lf 8855504637150434525356) (lf 581639) (lf 581639)) (node (lf 56628540153895) (lf 10201636888) (lf 56628540153895) (lf 56628540153895)) (lf 9298010295745849426076) (lf 48934106603593)) (node (node (lf 10403094675) (lf 132507057660081) (lf 10403094675) (lf 10403094675)) (node (lf 4094042157) (lf 17046683655) (lf 4094042157) (lf 4094042157)) (lf 9445602264933595545760) (lf 139103053717709)) (node (node (lf 18143619768329) (lf 140204310388959) (lf 18143619768329) (lf 18143619768329)) (node (lf 33538661720085) (lf 102266661453876) (lf 33538661720085) (lf 33538661720085)) (lf 128107668906183) (lf 486445941139210276)) (node (node (lf 2214846491) (lf 3162407) (lf 2214846491) (lf 2214846491)) (node (lf 106115288719529) (lf 126458199326806) (lf 106115288719529) (lf 106115288719529)) (lf 62127843434569) (lf 132506789404841))) (node (node (node (lf 630801) (lf 61030076833839) (lf 630801) (lf 630801)) (node (lf 1384489) (lf 14362386518) (lf 1384489) (lf 1384489)) (lf 96114251522628260181950494) (lf 14564368585)) (node (node (lf 46731190542357) (lf 1728691) (lf 46731190542357) (lf 46731190542357)) (node (lf 1433647) (lf 14227767313) (lf 1433647) (lf 1433647)) (lf 97926090784102505085681668) (lf 14967038159)) (node (node (lf 119307280490633) (lf 141304224686273) (lf 119307280490633) (lf 119307280490633)) (node (lf 846776247694688404) (lf 117659958689846) (lf 846776247694688404) (lf 846776247694688404)) (lf 120410416455883) (lf 61029808136231)) (node (node (lf 14966579351) (lf 3309887) (lf 14966579351) (lf 14966579351)) (node (lf 103916399648939) (lf 128658296356966) (lf 103916399648939) (lf 103916399648939)) (lf 14698602707) (lf 130307900334283))) (node (node (node (lf 918828892453732484) (lf 131407411994799) (lf 918828892453732484) (lf 918828892453732484)) (node (lf 101716705222823) (lf 1105937) (lf 101716705222823) (lf 101716705222823)) (lf 140200551833759) (lf 122610245066907)) (node (node (lf 7822230220957683957892) (lf 876635) (lf 7822230220957683957892) (lf 7822230220957683957892)) (node (lf 16040583343) (lf 17046683665) (lf 16040583343) (lf 16040583343)) (lf 56630687899719) (lf 14967087265)) (node (node (lf 87421711769747) (lf 3178765) (lf 87421711769747) (lf 87421711769747)) (node (lf 105015642841239) (lf 131953878499386) (lf 105015642841239) (lf 105015642841239)) (lf 3984911095072614334532) (lf 131407143297191)) (node (node (lf 7084274890716363292816) (lf 3244369) (lf 7084274890716363292816) (lf 7084274890716363292816)) (lf 33539064504365) (lf 117112149942421) (lf 62129722712109)))) (node (node (node (node (lf 73733) (lf 130307900350637) (lf 73733) (lf 73733)) (node (lf 125906229502117) (lf 3252619) (lf 125906229502117) (lf 125906229502117)) (lf 139100906021021) (lf 135804653084887)) (node (node (lf 270353) (lf 132507192107241) (lf 270353) (lf 270353)) (node (lf 8560118009301034107016) (lf 14630469639) (lf 8560118009301034107016) (lf 8560118009301034107016)) (lf 141300197744829) (lf 16980353243)) (node (node (lf 100615985488019) (lf 2089087) (lf 100615985488019) (lf 100615985488019)) (node (lf 7084346957107568115856) (lf 105564391079976) (lf 7084346957107568115856) (lf 7084346957107568115856)) (lf 44535120437257) (lf 1153042465383121056)) (node (node (lf 10805813403) (lf 3195163) (lf 10805813403) (lf 10805813403)) (node (lf 35737953542169) (lf 138551887888456) (lf 35737953542169) (lf 35737953542169)) (lf 14027448523) (lf 62129454227529))) (node (node (node (lf 1630343) (lf 1957999) (lf 1630343) (lf 1630343)) (node (lf 56628540203047) (lf 12080685108) (lf 56628540203047) (lf 56628540203047)) (lf 35738356244527) (lf 48934106505241)) (node (node (lf 12013723795) (lf 141303419117745) (lf 12013723795) (lf 12013723795)) (node (lf 7315365933) (lf 11274616849) (lf 7315365933) (lf 7315365933)) (lf 4765294659) (lf 52232909938767)) (node (node (lf 3246879176145877778452) (lf 1153061708850118878) (lf 3246879176145877778452) (lf 3246879176145877778452)) (node (lf 270246767524872212) (lf 117659824472116) (lf 270246767524872212) (lf 270246767524872212)) (lf 128106595131529) (lf 130307497681093)) (node (node (lf 6375596059) (lf 3326247) (lf 6375596059) (lf 6375596059)) (node (lf 106115288703129) (lf 139652339056726) (lf 106115288703129) (lf 106115288703129)) (lf 14027448525) (lf 128108474212521))) (node (node (node (lf 630813) (lf 110621361574202983892762670) (lf 630813) (lf 630813)) (node (lf 57727649128487) (lf 15301910628) (lf 57727649128487) (lf 57727649128487)) (lf 140200686117051) (lf 977398781112287384)) (node (node (lf 86321931657363) (lf 17114783927) (lf 86321931657363) (lf 86321931657363)) (node (lf 4228243495) (lf 14630469649) (lf 4228243495) (lf 4228243495)) (lf 125908377215173) (lf 17114587295)) (node (node (lf 7969714099905612644488) (lf 3162371) (lf 7969714099905612644488) (lf 7969714099905612644488)) (node (lf 34088619008038) (lf 128655075131446) (lf 34088619008038) (lf 34088619008038)) (lf 119860593524939) (lf 57181517430822)) (node (node (lf 35736342749209) (lf 3293509) (lf 35736342749209) (lf 35736342749209)) (node (lf 105015911276699) (lf 131957099724906) (lf 105015911276699) (lf 105015911276699)) (lf 1744981) (lf 131407411962027))) (node (node (node (lf 385055) (lf 140203773452463) (lf 385055) (lf 385055)) (node (lf 128105521160359) (lf 11274616839) (lf 128105521160359) (lf 128105521160359)) (lf 9371810785588751483038) (lf 999920078253867162)) (node (node (lf 47830433718291) (lf 2072701) (lf 47830433718291) (lf 47830433718291)) (node (lf 62125695688745) (lf 100065759117336) (lf 62125695688745) (lf 62125695688745)) (lf 56630687948871) (lf 17248805073)) (node (node (lf 120407060603027) (lf 3293453) (lf 120407060603027) (lf 120407060603027)) (node (lf 9076653869361651925158) (lf 116561118134336) (lf 9076653869361651925158) (lf 9076653869361651925158)) (lf 15906480331) (lf 8781695141208057757862)) (node (node (lf 1351717) (lf 3244381) (lf 1351717) (lf 1351717)) (lf 35738221977629) (lf 121510330671253) (lf 68727060930661)))) (node (node (node (node (lf 1122437) (lf 132507057823949) (lf 1122437) (lf 1122437)) (node (lf 1026919682631049348) (lf 3342715) (lf 1026919682631049348) (lf 1026919682631049348)) (lf 139101174472877) (lf 122609976533143)) (node (node (lf 1319057) (lf 132507192074449) (lf 1319057) (lf 1319057)) (node (lf 129205167038635) (lf 15435874311) (lf 129205167038635) (lf 129205167038635)) (lf 141300197744817) (lf 121510733455517)) (node (node (lf 6715326495144419672198) (lf 69826438225983) (lf 6715326495144419672198) (lf 6715326495144419672198)) (node (lf 12282405043) (lf 119858042454056) (lf 12282405043) (lf 12282405043)) (lf 3837319124235667931144) (lf 128658297356515)) (node (node (lf 10805813397) (lf 3211553) (lf 10805813397) (lf 10805813397)) (node (lf 3825639449) (lf 125358553464916) (lf 3825639449) (lf 3825639449)) (lf 13893198023) (lf 7584161865))) (node (node (node (lf 79791760533807327459983364) (lf 62129856929839) (lf 79791760533807327459983364) (lf 79791760533807327459983364)) (node (lf 100617059377319) (lf 12483338298) (lf 100617059377319) (lf 100617059377319)) (lf 35738356211743) (lf 5973385241)) (node (node (lf 7748434236364146507923) (lf 9445818464107209818288) (lf 7748434236364146507923) (lf 7748434236364146507923)) (node (lf 15906218155) (lf 12214255633) (lf 15906218155) (lf 15906218155)) (lf 55530236715075) (lf 69825364418639)) (node (node (lf 88520954929301) (lf 1148553160883421374) (lf 88520954929301) (lf 88520954929301)) (node (lf 103916265447589) (lf 128654940913716) (lf 103916265447589) (lf 103916265447589)) (lf 8560226109437932765320) (lf 130307497435301)) (node (node (lf 10805829787) (lf 3178801) (lf 10805829787) (lf 10805829787)) (node (lf 864792845495992472) (lf 131956025983066) (lf 864792845495992472) (lf 864792845495992472)) (lf 14027432137) (lf 1049465172316979368))) (node (node (node (lf 1417361) (lf 132507192090799) (lf 1417361) (lf 1417361)) (node (lf 3837138962656239321096) (lf 15704563818) (lf 3837138962656239321096) (lf 3837138962656239321096)) (lf 140200686117039) (lf 423388948615217178)) (node (node (lf 117108525670547) (lf 1144050110474928310) (lf 117108525670547) (lf 117108525670547)) (node (lf 11879702695) (lf 15435874321) (lf 11879702695) (lf 11879702695)) (lf 1026937276696404100) (lf 140202699612367)) (node (node (lf 7969822190145161560200) (lf 3227907) (lf 7969822190145161560200) (lf 7969822190145161560200)) (node (lf 34088551759894) (lf 105565599039546) (lf 34088551759894) (lf 34088551759894)) (lf 5436448843) (lf 128108608643271)) (node (node (lf 10805829789) (lf 3227975) (lf 10805829789) (lf 10805829789)) (node (lf 855787295844155546) (lf 139654083887216) (lf 855787295844155546) (lf 855787295844155546)) (lf 51132995510293) (lf 1071986469458690218))) (node (node (node (lf 1302673) (lf 9372022478413690945710) (lf 1302673) (lf 1302673)) (node (lf 128104984289445) (lf 12214255623) (lf 128104984289445) (lf 128104984289445)) (lf 35738356260913) (lf 1810525)) (node (node (lf 30238650327059) (lf 68726792364093) (lf 30238650327059) (lf 30238650327059)) (node (lf 62126769446957) (lf 116558433779736) (lf 62126769446957) (lf 62126769446957)) (lf 127007486189767) (lf 14832836769)) (node (node (lf 120409073901723) (lf 3244303) (lf 120409073901723) (lf 120409073901723)) (node (lf 9076653868811560468630) (lf 126456722931776) (lf 9076653868811560468630) (lf 9076653868811560468630)) (lf 14832738501) (lf 1908841)) (node (node (lf 55528357404707) (lf 3211615) (lf 55528357404707) (lf 55528357404707)) (lf 68723570810925) (lf 972894631594852500) (lf 68727060930605))))) (node (node (node (node (node (lf 548883) (lf 110016824868412175078228012) (lf 548883) (lf 548883)) (node (lf 55528894341157) (lf 3195245) (lf 55528894341157) (lf 55528894341157)) (lf 106115557187757) (lf 51682952798278)) (node (node (lf 1695879) (lf 62129722499121) (lf 1695879) (lf 1695879)) (node (lf 128104984289417) (lf 12886007872) (lf 128104984289417) (lf 128104984289417)) (lf 292768064666533920) (lf 68725718556749)) (node (node (lf 84023517438318590189256710) (lf 139104127525053) (lf 84023517438318590189256710) (lf 84023517438318590189256710)) (node (lf 106114751783081) (lf 128653061865496) (lf 106114751783081) (lf 106114751783081)) (lf 1035945575462789254) (lf 17248755873)) (node (node (lf 4093878299) (lf 3227925) (lf 4093878299) (lf 4093878299)) (node (lf 3825655861) (lf 116561655005256) (lf 3825655861) (lf 3825655861)) (lf 5436465223) (lf 7584161895))) (node (node (node (lf 73735) (lf 139104127590573) (lf 73735) (lf 73735)) (node (lf 56627600613411) (lf 1089553) (lf 56627600613411) (lf 56627600613411)) (lf 9298023808194401697964) (lf 9076798002144061472918)) (node (node (lf 1812111379) (lf 132507057856689) (lf 1812111379) (lf 1812111379)) (node (lf 3288703019) (lf 16107233392) (lf 3288703019) (lf 3288703019)) (lf 141300197695665) (lf 14832803997)) (node (node (lf 1253401) (lf 141304358887647) (lf 1253401) (lf 1253401)) (node (lf 12550824083) (lf 138549740404776) (lf 12550824083) (lf 12550824083)) (lf 128106595147973) (lf 59380608049188)) (node (node (lf 14832607389) (lf 3195173) (lf 14832607389) (lf 14832607389)) (node (lf 106115288719541) (lf 139652204838996) (lf 106115288719541) (lf 106115288719541)) (lf 16040845519) (lf 128108608659657))) (node (node (node (lf 7379454313395251101828) (lf 69826572574767) (lf 7379454313395251101828) (lf 7379454313395251101828)) (node (lf 1035923583082487942) (lf 14227767301) (lf 1035923583082487942) (lf 1035923583082487942)) (lf 69823216672815) (lf 14564384969)) (node (node (lf 46731190509587) (lf 2023603) (lf 46731190509587) (lf 46731190509587)) (node (lf 15906218149) (lf 12886089792) (lf 15906218149) (lf 15906218149)) (lf 55530505183301) (lf 14967070927)) (node (node (lf 88520954912905) (lf 141304358904001) (lf 88520954912905) (lf 88520954912905)) (node (lf 846777897163571364) (lf 105565330604086) (lf 846777897163571364) (lf 846777897163571364)) (lf 58829979623499) (lf 1062977070777794724)) (node (node (lf 12819095707) (lf 3309885) (lf 12819095707) (lf 12819095707)) (node (lf 105016045559987) (lf 131956697071716) (lf 105016045559987) (lf 105016045559987)) (lf 14430150867) (lf 61030211084363))) (node (node (node (lf 1417373) (lf 140203907735727) (lf 1417373) (lf 1417373)) (node (lf 101716168335525) (lf 17046683653) (lf 101716168335525) (lf 101716168335525)) (lf 140200551866543) (lf 121510733439131)) (node (node (lf 117110136348821) (lf 1040491) (lf 117110136348821) (lf 117110136348821)) (node (lf 16040452267) (lf 16107315312) (lf 16040452267) (lf 16040452267)) (lf 56629748359235) (lf 14967087321)) (node (node (lf 10404224882845128286226) (lf 3178761) (lf 10404224882845128286226) (lf 10404224882845128286226)) (node (lf 135802505339063) (lf 125356808634426) (lf 135802505339063) (lf 135802505339063)) (lf 6241755205) (lf 135805324288199)) (node (node (lf 10805813401) (lf 3244363) (lf 10805813401) (lf 10805813401)) (lf 35738222026797) (lf 414379549934518292) (lf 62129722712165)))) (node (node (node (node (lf 1204359) (lf 132507057873069) (lf 1204359) (lf 1204359)) (node (lf 99517413531813) (lf 3211631) (lf 99517413531813) (lf 99517413531813)) (lf 103916399665309) (lf 51682885550102)) (node (node (lf 927837191354318982) (lf 508967238280806448) (lf 927837191354318982) (lf 927837191354318982)) (node (lf 8560081976655523119240) (lf 14228185172) (lf 8560081976655523119240) (lf 8560081976655523119240)) (lf 106115691421881) (lf 12839492372788972978204)) (node (node (lf 100615985504407) (lf 1153060608667254972) (lf 100615985504407) (lf 100615985504407)) (node (lf 132503030833321) (lf 98967321215016) (lf 132503030833321) (lf 132503030833321)) (lf 57729259987013) (lf 1153043565163249824)) (node (node (lf 4093878293) (lf 3227927) (lf 4093878293) (lf 4093878293)) (node (lf 3825655849) (lf 126457259802696) (lf 3825655849) (lf 3825655849)) (lf 6375989319) (lf 7047274537))) (node (node (node (lf 1122439) (lf 9298240007368015970476) (lf 1122439) (lf 1122439)) (node (lf 30239724199971) (lf 11274616837) (lf 30239724199971) (lf 30239724199971)) (lf 9298023808193998979228) (lf 5973401685)) (node (node (lf 12013707411) (lf 141303419314385) (lf 12013707411) (lf 12013707411)) (node (lf 7315267629) (lf 17046757502) (lf 7315267629) (lf 7315267629)) (lf 9445602264933595480224) (lf 139103053717661)) (node (node (lf 48930482233367) (lf 140204310388927) (lf 48930482233367) (lf 48930482233367)) (node (lf 32989107363876) (lf 105565196386356) (lf 32989107363876) (lf 32989107363876)) (lf 128106595147913) (lf 130307766132963)) (node (node (lf 2214846487) (lf 3211559) (lf 2214846487) (lf 2214846487)) (node (lf 106115288719513) (lf 128657222615126) (lf 106115288719513) (lf 106115288719513)) (lf 62127843418185) (lf 128108608430249))) (node (node (node (lf 237573) (lf 69826438291535) (lf 237573) (lf 237573)) (node (lf 26940786663461) (lf 14630469637) (lf 26940786663461) (lf 26940786663461)) (lf 106115691405495) (lf 14564368537)) (node (node (lf 46732801155093) (lf 135255098540210) (lf 46732801155093) (lf 46732801155093)) (node (lf 3288719399) (lf 14228267092) (lf 3288719399) (lf 3288719399)) (lf 97926681079912863791333380) (lf 17114587351)) (node (node (lf 119309428007061) (lf 17249050817) (lf 119309428007061) (lf 119309428007061)) (node (lf 846777897163456660) (lf 119858981978166) (lf 846777897163456660) (lf 846777897163456660)) (lf 129206509478091) (lf 60480119693382)) (node (node (lf 14966841503) (lf 3350935) (lf 14966841503) (lf 14966841503)) (node (lf 103916399648923) (lf 131956831289446) (lf 103916399648923) (lf 103916399648923)) (lf 14430134419) (lf 130307900334251))) (node (node (node (lf 253969) (lf 140203773485263) (lf 253969) (lf 253969)) (node (lf 97318121824393) (lf 1187975) (lf 97318121824393) (lf 97318121824393)) (lf 7084410014100092207262) (lf 122610245001371)) (node (node (lf 7822230220957885309060) (lf 876603) (lf 7822230220957885309060) (lf 7822230220957885309060)) (node (lf 8781505959783715651750) (lf 17046839422) (lf 8781505959783715651750) (lf 8781505959783715651750)) (lf 47834057990211) (lf 14967054545)) (node (node (lf 102815008792731) (lf 3195149) (lf 102815008792731) (lf 102815008792731)) (node (lf 105015642742935) (lf 138550948364346) (lf 105015642742935) (lf 105015642742935)) (lf 14027432139) (lf 135805189808295)) (node (node (lf 2617548835) (lf 3260753) (lf 2617548835) (lf 2617548835)) (lf 33539064504349) (lf 121510599237829) (lf 68726792478821)))) (node (node (node (node (lf 172037) (lf 139104127639757) (lf 172037) (lf 172037)) (node (lf 810742502202318980) (lf 3162491) (lf 810742502202318980) (lf 810742502202318980)) (lf 106115557138605) (lf 122610110881943)) (node (node (lf 401425) (lf 132507192107217) (lf 401425) (lf 401425)) (node (lf 1400875) (lf 14630838362) (lf 1400875) (lf 1400875)) (lf 106115691389089) (lf 14832853149)) (node (node (lf 118208171532435) (lf 8523735135) (lf 118208171532435) (lf 118208171532435)) (node (lf 8855234388183685070992) (lf 109962437656616) (lf 8855234388183685070992) (lf 8855234388183685070992)) (lf 3837319128084159971396) (lf 15504023779)) (node (node (lf 10537361557) (lf 3244315) (lf 10537361557) (lf 10537361557)) (node (lf 4362543157) (lf 139651399532616) (lf 4362543157) (lf 4362543157)) (lf 14027448519) (lf 62129454227497))) (node (node (node (lf 1122313) (lf 62129856929895) (lf 1122313) (lf 1122313)) (node (lf 88858040197222780681601030) (lf 12214255621) (lf 88858040197222780681601030) (lf 88858040197222780681601030)) (lf 35738356244511) (lf 5973401625)) (node (node (lf 14161207443) (lf 9445818464107210014928) (lf 14161207443) (lf 14161207443)) (node (lf 11879686315) (lf 11275477032) (lf 11879686315) (lf 11879686315)) (lf 40686628405315) (lf 69825364451415)) (node (node (lf 3246879172297385738248) (lf 1153061708850118846) (lf 3246879172297385738248) (lf 3246879172297385738248)) (node (lf 103916265447603) (lf 119858847760436) (lf 103916265447603) (lf 103916265447603)) (lf 128107668971721) (lf 130307766132933)) (node (node (lf 4228112407) (lf 3162411) (lf 4228112407) (lf 4228112407)) (node (lf 101716973658265) (lf 125358956118106) (lf 101716973658265) (lf 101716973658265)) (lf 14027448521) (lf 132506789159081))) (node (node (node (lf 630829) (lf 132507192090855) (lf 630829) (lf 630829)) (node (lf 26940786647049) (lf 15435874309) (lf 26940786647049) (lf 26940786647049)) (lf 106115691372719) (lf 1794139)) (node (node (lf 99516071190675) (lf 16577781975) (lf 99516071190675) (lf 99516071190675)) (node (lf 7449468967) (lf 14630920282) (lf 7449468967) (lf 7449468967)) (lf 125908377247941) (lf 122610245099727)) (node (node (lf 7969822190145161576596) (lf 3187075) (lf 7969822190145161576596) (lf 7969822190145161576596)) (node (lf 34088619008022) (lf 131953610063926) (lf 34088619008022) (lf 34088619008022)) (lf 128656686547147) (lf 495453140528185382)) (node (node (lf 35736342732825) (lf 3342661) (lf 35736342732825) (lf 35736342732825)) (node (lf 105015911211163) (lf 138554169589866) (lf 105015911211163) (lf 105015911211163)) (lf 51133264076869) (lf 131407411765419))) (node (node (node (lf 647199) (lf 8855513644349823500462) (lf 647199) (lf 647199)) (node (lf 128104447402121) (lf 11275395112) (lf 128104447402121) (lf 128104447402121)) (lf 9371810785588483047582) (lf 999920078253801626)) (node (node (lf 30238650343447) (lf 8389501021) (lf 30238650343447) (lf 30238650343447)) (node (lf 62126769446959) (lf 102264782405656) (lf 62126769446959) (lf 62126769446959)) (lf 98530627489893313900199942) (lf 14966988961)) (node (node (lf 120409073885339) (lf 3326221) (lf 120409073885339) (lf 120409073885339)) (node (lf 9076653869361651925142) (lf 117660629778496) (lf 9076653869361651925142) (lf 9076653869361651925142)) (lf 14027432133) (lf 9076843046387410583718)) (node (node (lf 29139809902627) (lf 3277149) (lf 29139809902627) (lf 29139809902627)) (lf 68723839311925) (lf 990910679573217476) (lf 62129722662989)))) (node (node (node (node (lf 1220741) (lf 132507057823917) (lf 1220741) (lf 1220741)) (node (lf 8412526040113757855876) (lf 1105925) (lf 8412526040113757855876) (lf 8412526040113757855876)) (lf 139101174472861) (lf 9076798002144061571270)) (node (node (lf 1450129) (lf 132507192074417) (lf 1450129) (lf 1450129)) (node (lf 129205167055019) (lf 15436144742) (lf 129205167055019) (lf 129205167055019)) (lf 141300197744801) (lf 139103053766861)) (node (node (lf 7895918115861830975622) (lf 69826371108926) (lf 7895918115861830975622) (lf 7895918115861830975622)) (node (lf 12550840499) (lf 125355600674856) (lf 12550840499) (lf 12550840499)) (lf 3837319128084159971336) (lf 1876069)) (node (node (lf 12684894365) (lf 3244321) (lf 12684894365) (lf 12684894365)) (node (lf 35737953443865) (lf 126458065109076) (lf 35737953443865) (lf 35737953443865)) (lf 14966972619) (lf 7584161833))) (node (node (node (lf 79791760605864921497911300) (lf 69826572574823) (lf 79791760605864921497911300) (lf 79791760605864921497911300)) (node (lf 127005338443943) (lf 12885426181) (lf 127005338443943) (lf 127005338443943)) (lf 69823350956087) (lf 5973286937)) (node (node (lf 1220629) (lf 9445818464106941382832) (lf 1220629) (lf 1220629)) (node (lf 11879686309) (lf 12215001142) (lf 11879686309) (lf 11879686309)) (lf 46734412128323) (lf 69825364418591)) (node (node (lf 101715094462613) (lf 141304359002353) (lf 101715094462613) (lf 101715094462613)) (node (lf 103916265447573) (lf 131953475846196) (lf 103916265447573) (lf 103916265447573)) (lf 8560262138234951729288) (lf 1062977070778040516)) (node (node (lf 10805829783) (lf 3211569) (lf 10805829783) (lf 10805829783)) (node (lf 864792845495894168) (lf 138553095848026) (lf 864792845495894168) (lf 864792845495894168)) (lf 132505178579145) (lf 1080992019110232232))) (node (node (node (lf 1679505) (lf 140203907735783) (lf 1679505) (lf 1679505)) (node (lf 3837174991453258285064) (lf 16107044869) (lf 3837174991453258285064) (lf 3837174991453258285064)) (lf 140200686117023) (lf 122610379350227)) (node (node (lf 117110136283283) (lf 1040509) (lf 117110136283283) (lf 117110136283283)) (node (lf 12819243183) (lf 15436226662) (lf 12819243183) (lf 12819243183)) (lf 1026937276964839556) (lf 140202699612319)) (node (node (lf 1269787) (lf 3260675) (lf 1269787) (lf 1269787)) (node (lf 105015777091763) (lf 109963645616186) (lf 105015777091763) (lf 105015777091763)) (lf 7315497035) (lf 128108608643239)) (node (node (lf 106113677910169) (lf 3293511) (lf 106113677910169) (lf 106113677910169)) (node (lf 846779546229620890) (lf 139654889193596) (lf 846779546229620890) (lf 846779546229620890)) (lf 50583441154116) (lf 1071986469458493610))) (node (node (node (lf 1433745) (lf 1974385) (lf 1433745) (lf 1433745)) (node (lf 101716168319113) (lf 12214919222) (lf 101716168319113) (lf 101716168319113)) (lf 35738356260897) (lf 51133398294605)) (node (node (lf 47830836371475) (lf 68726725247036) (lf 47830836371475) (lf 47830836371475)) (node (lf 62126769446953) (lf 117657945423896) (lf 62126769446953) (lf 62126769446953)) (lf 127008023060679) (lf 17248788689)) (node (node (lf 120409073868947) (lf 3260687) (lf 120409073868947) (lf 120409073868947)) (node (lf 1515577) (lf 128655746220096) (lf 1515577) (lf 1515577)) (lf 15906480325) (lf 62129454243941)) (node (node (lf 55528894275619) (lf 3277151) (lf 55528894275619) (lf 55528894275619)) (lf 68723570810909) (lf 990909030104334484) (lf 68726792429645))))) (node (node (node (node (node (lf 548899) (lf 132507057873125) (lf 548899) (lf 548899)) (node (lf 88253503491431971867082756) (lf 3309933) (lf 88253503491431971867082756) (lf 88253503491431971867082756)) (lf 106115557187741) (lf 51682952798230)) (node (node (lf 1433759) (lf 508967238281003088) (lf 1433759) (lf 1433759)) (node (lf 128105521160329) (lf 13422362631) (lf 128105521160329) (lf 128105521160329)) (lf 292768064666468384) (lf 68725718556701)) (node (node (lf 87421443301523) (lf 140754468831452) (lf 87421443301523) (lf 87421443301523)) (node (lf 132503030849705) (lf 131951596797976) (lf 132503030849705) (lf 132503030849705)) (lf 1035945575865442438) (lf 17248690337)) (node (node (lf 2214830101) (lf 3277077) (lf 2214830101) (lf 2214830101)) (node (lf 35737953558569) (lf 117661166649416) (lf 35737953558569) (lf 35737953558569)) (lf 6376005711) (lf 62129454243913))) (node (node (node (lf 188423) (lf 9298240007368016167116) (lf 188423) (lf 188423)) (node (lf 30239724216359) (lf 1187973) (lf 30239724216359) (lf 30239724216359)) (lf 9298023808194401697948) (lf 9076798001593970114710)) (node (node (lf 14295127719955) (lf 141303419347153) (lf 14295127719955) (lf 14295127719955)) (node (lf 3020251173) (lf 16912449543) (lf 3020251173) (lf 3020251173)) (lf 7121298999747529801888) (lf 16980353229)) (node (node (lf 18143619768341) (lf 141304358887615) (lf 18143619768341) (lf 18143619768341)) (node (lf 837769598330101906) (lf 139649252048936) (lf 837769598330101906) (lf 837769598330101906)) (lf 110514274869385) (lf 57181383196708)) (node (node (lf 8117414157133615939732) (lf 3227941) (lf 8117414157133615939732) (lf 8117414157133615939732)) (node (lf 101717107974313) (lf 119861129461846) (lf 101717107974313) (lf 101717107974313)) (lf 8781650092566125297862) (lf 128108608659625))) (node (node (node (lf 237585) (lf 69826438324327) (lf 237585) (lf 237585)) (node (lf 1035927981128999046) (lf 14228168788) (lf 1035927981128999046) (lf 1035927981128999046)) (lf 69823216672799) (lf 14564384921)) (node (node (lf 46732801122323) (lf 1859795) (lf 46732801122323) (lf 46732801122323)) (node (lf 15906349229) (lf 13422362641) (lf 15906349229) (lf 15906349229)) (lf 55531042054213) (lf 17114587355)) (node (node (lf 101715631349909) (lf 17249067201) (lf 101715631349909) (lf 101715631349909)) (node (lf 846777897163571348) (lf 109963377180726) (lf 846777897163571348) (lf 846777897163571348)) (lf 12175328519692063703115) (lf 1892455)) (node (node (lf 14966579355) (lf 3162431) (lf 14966579355) (lf 14966579355)) (node (lf 105016045559979) (lf 138553766936676) (lf 105016045559979) (lf 105016045559979)) (lf 14698586323) (lf 131407546245323))) (node (node (node (lf 1679517) (lf 140203773485287) (lf 1679517) (lf 1679517)) (node (lf 92919941079177) (lf 17046741118) (lf 92919941079177) (lf 92919941079177)) (lf 140200551866527) (lf 121510733373595)) (node (node (lf 6641530511650192507012) (lf 1040475) (lf 6641530511650192507012) (lf 6641530511650192507012)) (node (lf 12819226791) (lf 16912449553) (lf 12819226791) (lf 12819226791)) (lf 47834058006599) (lf 14967087313)) (node (node (lf 10404368998033204142098) (lf 3211529) (lf 10404368998033204142098) (lf 10404368998033204142098)) (node (lf 101717107859607) (lf 126456320278586) (lf 101717107859607) (lf 101717107859607)) (lf 7315497029) (lf 131407143526599)) (node (node (lf 12953329821) (lf 3178833) (lf 12953329821) (lf 12953329821)) (lf 35738222026781) (lf 119311307530389) (lf 68727060930667)))) (node (node (node (node (lf 9798992004) (lf 139104127639781) (lf 9798992004) (lf 9798992004)) (node (lf 125905692598437) (lf 3285391) (lf 125905692598437) (lf 125905692598437)) (lf 139100906021045) (lf 122610110882003)) (node (node (lf 1187857) (lf 508967238012370992) (lf 1187857) (lf 1187857)) (node (lf 8560118005452542083208) (lf 14362001415) (lf 8560118005452542083208) (lf 8560118005452542083208)) (lf 106115691421873) (lf 14832853205)) (node (node (lf 118208171548823) (lf 139104060407996) (lf 118208171548823) (lf 118208171548823)) (node (lf 132504104607917) (lf 100066832859176) (lf 132504104607917) (lf 132504104607917)) (lf 40136939708425) (lf 1153043565163184288)) (node (node (lf 6241361941) (lf 3277079) (lf 6241361941) (lf 6241361941)) (node (lf 3825655833) (lf 128656283091016) (lf 3825655833) (lf 3825655833)) (lf 7449731143) (lf 57731273269289))) (node (node (node (lf 1237127) (lf 9298226494919463764140) (lf 1237127) (lf 1237127)) (node (lf 56628003266595) (lf 11275378728) (lf 56628003266595) (lf 56628003266595)) (lf 1564735) (lf 48934106603545)) (node (node (lf 14161191059) (lf 141303419314353) (lf 14161191059) (lf 14161191059)) (node (lf 4094009381) (lf 10200743953) (lf 4094009381) (lf 4094009381)) (lf 9445602264933327044768) (lf 9298154428528259072156)) (node (node (lf 18143619751945) (lf 140204310257855) (lf 18143619751945) (lf 18143619751945)) (node (lf 32989107363860) (lf 109963242962996) (lf 32989107363860) (lf 32989107363860)) (lf 128107132035269) (lf 128108474425541)) (node (node (lf 4228128799) (lf 3227943) (lf 4228128799) (lf 4228128799)) (node (lf 101717107875993) (lf 131955757547606) (lf 101717107875993) (lf 101717107875993)) (lf 12396576851988690042896) (lf 132506789388489))) (node (node (node (lf 368645) (lf 69826438291503) (lf 368645) (lf 368645)) (node (lf 22542605918217) (lf 14630821978) (lf 22542605918217) (lf 22542605918217)) (lf 106115691405487) (lf 119311307448473)) (node (node (lf 46732801187861) (lf 17114783975) (lf 46732801187861) (lf 46732801187861)) (node (lf 4228259887) (lf 14362001425) (lf 4228259887) (lf 4228259887)) (lf 117111747322053) (lf 14967038111)) (node (node (lf 119309428072601) (lf 17248952513) (lf 119309428072601) (lf 119309428072601)) (node (lf 1499191) (lf 125356540198966) (lf 1499191) (lf 1499191)) (lf 129207314784459) (lf 60480119693350)) (node (node (lf 8191210140627843104918) (lf 3195205) (lf 8191210140627843104918) (lf 8191210140627843104918)) (node (lf 103916399583387) (lf 138553901154406) (lf 103916399583387) (lf 103916399583387)) (lf 14698569875) (lf 130307900137643))) (node (node (node (lf 385041) (lf 140203773485231) (lf 385041) (lf 385041)) (node (lf 128104984289447) (lf 10200743943) (lf 128104984289447) (lf 128104984289447)) (lf 9371810785588751548590) (lf 120410684874907)) (node (node (lf 1237015) (lf 745531) (lf 1237015) (lf 1237015)) (node (lf 1450033) (lf 92369177608216) (lf 1450033) (lf 1450033)) (lf 56630151012419) (lf 17248805081)) (node (node (lf 120407194837147) (lf 3244301) (lf 120407194837147) (lf 120407194837147)) (node (lf 135801968320663) (lf 139650460008506) (lf 135801968320663) (lf 135801968320663)) (lf 13758980293) (lf 9076870068535266394310)) (node (node (lf 2885984291) (lf 3342673) (lf 2885984291) (lf 2885984291)) (lf 68723570860085) (lf 121510599237781) (lf 59930565189709)))) (node (node (node (node (lf 303109) (lf 139104127639725) (lf 303109) (lf 303109)) (node (lf 1026915284316102788) (lf 3187075) (lf 1026915284316102788) (lf 1026915284316102788)) (lf 106115557138589) (lf 118211661586583)) (node (node (lf 663569) (lf 132507192107185) (lf 663569) (lf 663569)) (node (lf 10994736874783114616866) (lf 15301640199) (lf 10994736874783114616866) (lf 10994736874783114616866)) (lf 141300197744825) (lf 121510733455565)) (node (node (lf 118209782145171) (lf 8523735103) (lf 118209782145171) (lf 118209782145171)) (node (lf 8855301943827497320592) (lf 116559507521576) (lf 8855301943827497320592) (lf 8855301943827497320592)) (lf 3246987285079943315464) (lf 15772459235)) (node (node (lf 12684861595) (lf 3277083) (lf 12684861595) (lf 12684861595)) (node (lf 31339638497305) (lf 117661971955796) (lf 31339638497305) (lf 31339638497305)) (lf 14966989007) (lf 7047258185))) (node (node (node (lf 40134926082057) (lf 69826572574827) (lf 40134926082057) (lf 40134926082057)) (node (lf 88859811084653856798556166) (lf 12214902838) (lf 88859811084653856798556166) (lf 88859811084653856798556166)) (lf 69823350956091) (lf 5973385289)) (node (node (lf 12013756563) (lf 9445818464107210014896) (lf 12013756563) (lf 12013756563)) (node (lf 11611234469) (lf 12080021521) (lf 11611234469) (lf 11611234469)) (lf 1613893) (lf 52232909938719)) (node (node (lf 3246879176145877778440) (lf 1153061708849987774) (lf 3246879176145877778440) (lf 3246879176145877778440)) (node (lf 103915996995749) (lf 125356405981236) (lf 103915996995749) (lf 103915996995749)) (lf 8560262142083443769540) (lf 130307766132901)) (node (node (lf 6375596055) (lf 3244331) (lf 6375596055) (lf 6375596055)) (node (lf 106115288604825) (lf 126458467762266) (lf 106115288604825) (lf 106115288604825)) (lf 132505178595529) (lf 1080992019110461640))) (node (node (node (lf 9887797121271134814212) (lf 140203907735787) (lf 9887797121271134814212) (lf 9887797121271134814212)) (node (lf 2066251531580122365960) (lf 15436128358) (lf 2066251531580122365960) (lf 2066251531580122365960)) (lf 106115691372703) (lf 6376104027)) (node (node (lf 117108257235091) (lf 16577781943) (lf 117108257235091) (lf 117108257235091)) (node (lf 7449600047) (lf 15301640209) (lf 7449600047) (lf 7449600047)) (lf 954875284611965060) (lf 140202699612375)) (node (node (lf 7969822186296669536392) (lf 3195139) (lf 7969822186296669536392) (lf 7969822186296669536392)) (node (lf 30790016876566) (lf 138550679928886) (lf 30790016876566) (lf 30790016876566)) (lf 128657491869899) (lf 60480052314150)) (node (node (lf 10625473221738958618640) (lf 3162439) (lf 10625473221738958618640) (lf 10625473221738958618640)) (node (lf 855787295844221098) (lf 139653681234026) (lf 855787295844221098) (lf 855787295844221098)) (lf 51133264076821) (lf 129207851638955))) (node (node (node (lf 647215) (lf 9372026984762365821102) (lf 647215) (lf 647215)) (node (lf 101716705222821) (lf 12080021511) (lf 101716705222821) (lf 101716705222821)) (lf 9371806279240076607646) (lf 990912328639266970)) (node (node (lf 47830836387863) (lf 8389500989) (lf 47830836387863) (lf 47830836387863)) (node (lf 35737416605737) (lf 105563317338136) (lf 35737416605737) (lf 35737416605737)) (lf 98531217785703672605851654) (lf 17248805025)) (node (node (lf 102815008776339) (lf 3162383) (lf 102815008776339) (lf 102815008776339)) (node (lf 9076626847213796245654) (lf 119859653066816) (lf 9076626847213796245654) (lf 9076626847213796245654)) (lf 14832771277) (lf 9076870068535266164902)) (node (node (lf 55528088969251) (lf 3342685) (lf 55528088969251) (lf 55528088969251)) (lf 68723839311917) (lf 8117540287063797563540) (lf 62129722662957)))) (node (node (node (node (lf 1351813) (lf 139104396091597) (lf 1351813) (lf 1351813)) (node (lf 1368103) (lf 1089543) (lf 1368103) (lf 1368103)) (lf 139100905971885) (lf 8191327264458147414166)) (node (node (lf 1712273) (lf 132507191877809) (lf 1712273) (lf 1712273)) (node (lf 102266259734699) (lf 15704342535) (lf 102266259734699) (lf 102266259734699)) (lf 141300197728441) (lf 139103053766813)) (node (node (lf 7896026202252887867526) (lf 141304358953199) (lf 7896026202252887867526) (lf 7896026202252887867526)) (node (lf 12148170899) (lf 126455112319016) (lf 12148170899) (lf 12148170899)) (lf 3837319128084159954952) (lf 57731139018789)) (node (node (lf 14832378013) (lf 3277089) (lf 14832378013) (lf 14832378013)) (node (lf 4362543145) (lf 128657088397396) (lf 4362543145) (lf 4362543145)) (lf 16040714443) (lf 62129453998121))) (node (node (node (lf 110512261243017) (lf 62129856897103) (lf 110512261243017) (lf 110512261243017)) (node (lf 127005875314855) (lf 12885991488) (lf 127005875314855) (lf 127005875314855)) (lf 69823350956079) (lf 14564384981)) (node (node (lf 29138736029715) (lf 9445818463007429755056) (lf 29138736029715) (lf 29138736029715)) (node (lf 12685025453) (lf 12482723857) (lf 12685025453) (lf 12685025453)) (lf 55530505150531) (lf 12913148743045081579550)) (node (node (lf 101715631349911) (lf 17249067261) (lf 101715631349911) (lf 101715631349911)) (node (lf 101716973625493) (lf 138550545711156) (lf 101716973625493) (lf 101716973625493)) (lf 8560262142083443769480) (lf 1062977070778040484)) (node (node (lf 12819112095) (lf 3309873) (lf 12819112095) (lf 12819112095)) (node (lf 864792845361676440) (lf 139652607492186) (lf 864792845361676440) (lf 864792845361676440)) (lf 16174948557) (lf 1080992018976014504))) (node (node (node (lf 1286277) (lf 132507192058063) (lf 1286277) (lf 1286277)) (node (lf 3837174995301750325256) (lf 16107217008) (lf 3837174995301750325256) (lf 3837174995301750325256)) (lf 105015911309487) (lf 122610379350219)) (node (node (lf 99516339658901) (lf 1024107) (lf 99516339658901) (lf 99516339658901)) (node (lf 16040468655) (lf 15704342545) (lf 16040468655) (lf 16040468655)) (lf 8412670172896167501956) (lf 140202699579599)) (node (node (lf 50029725442067) (lf 3318163) (lf 50029725442067) (lf 50029725442067)) (node (lf 101717107957927) (lf 116560715481146) (lf 101717107957927) (lf 101717107957927)) (lf 5436448837) (lf 135805726957799)) (node (node (lf 10805829785) (lf 3342663) (lf 10805829785) (lf 10805829785)) (lf 855786745484361882) (lf 50583441154068) (lf 1062978719843958954))) (node (node (node (lf 1695889) (lf 62129856946257) (lf 1695889) (lf 1695889)) (node (lf 128105521160357) (lf 12482723847) (lf 128105521160357) (lf 128105521160357)) (lf 35738356162593) (lf 68725718605909)) (node (node (lf 47832446984211) (lf 141304224653533) (lf 47832446984211) (lf 47832446984211)) (node (lf 91880723694654925561987088) (lf 119856968712216) (lf 91880723694654925561987088) (lf 91880723694654925561987088)) (lf 127008023109831) (lf 14832771233)) (node (node (lf 837756402579759250) (lf 3293455) (lf 837756402579759250) (lf 837756402579759250)) (node (lf 35737953558581) (lf 131954281152576) (lf 35737953558581) (lf 35737953558581)) (lf 15906611405) (lf 7047274597)) (node (node (lf 29140078370853) (lf 3318163) (lf 29140078370853) (lf 29140078370853)) (lf 95509714830349899919622172) (lf 990910679573102740) (lf 68726792429613))))) (node (node (node (node (node (lf 9518817198302440767492) (lf 139104396091627) (lf 9518817198302440767492) (lf 9518817198302440767492)) (node (lf 88255274378863047984037892) (lf 3342701) (lf 88255274378863047984037892) (lf 88255274378863047984037892)) (lf 139101174472891) (lf 48384350666774)) (node (node (lf 1695903) (lf 508967238281003056) (lf 1695903) (lf 1695903)) (node (lf 6789194545579406164104) (lf 13422878792) (lf 6789194545579406164104) (lf 6789194545579406164104)) (lf 292768064398032928) (lf 12839352759550854397980)) (node (node (lf 100615582834835) (lf 140754468831420) (lf 100615582834835) (lf 100615582834835)) (node (lf 132504104607919) (lf 138548666662936) (lf 132504104607919) (lf 132504104607919)) (lf 1646665) (lf 1153043565163249872)) (node (node (lf 4093911069) (lf 3162391) (lf 4093911069) (lf 4093911069)) (node (lf 35737953558553) (lf 119860189937736) (lf 35737953558553) (lf 35737953558553)) (lf 7449747535) (lf 62129454243881))) (node (node (node (lf 319495) (lf 9298240007368016167084) (lf 319495) (lf 319495)) (node (lf 56628003282983) (lf 10200743941) (lf 56628003282983) (lf 56628003282983)) (lf 9298023808194401632412) (lf 1777753)) (node (node (lf 10134659219) (lf 141303419347121) (lf 10134659219) (lf 10134659219)) (node (lf 3288703013) (lf 16912539772) (lf 3288703013) (lf 3288703013)) (lf 9445602264933595545776) (lf 16980353181)) (node (node (lf 13745439023113) (lf 141304358756543) (lf 13745439023113) (lf 13745439023113)) (node (lf 1482805) (lf 100067638165556) (lf 1482805) (lf 1482805)) (lf 128107132035271) (lf 59380406452260)) (node (node (lf 1302559) (lf 3309861) (lf 1302559) (lf 1302559)) (node (lf 101717107974297) (lf 125358687682646) (lf 101717107974297) (lf 101717107974297)) (lf 1712209) (lf 132506789404873))) (node (node (node (lf 368657) (lf 61030076833871) (lf 368657) (lf 368657)) (node (lf 1035927981531652230) (lf 14362001413) (lf 1035927981531652230) (lf 1035927981531652230)) (lf 96114251527134608856825886) (lf 119311441666201)) (node (node (lf 29139004497941) (lf 1859763) (lf 29139004497941) (lf 29139004497941)) (node (lf 8707709976289488486564) (lf 13422960712) (lf 8707709976289488486564) (lf 8707709976289488486564)) (lf 55531042086981) (lf 14967070879)) (node (node (lf 101715094446217) (lf 17249050865) (lf 101715094446217) (lf 101715094446217)) (node (lf 828761849185206420) (lf 116560447045686) (lf 828761849185206420) (lf 828761849185206420)) (lf 12175328519692063694914) (lf 57731273252903)) (node (node (lf 12819095703) (lf 3277119) (lf 12819095703) (lf 12819095703)) (node (lf 105016045559963) (lf 139653278580836) (lf 105016045559963) (lf 105016045559963)) (lf 14295916691) (lf 131407546245291))) (node (node (node (lf 1679533) (lf 131407411994831) (lf 1679533) (lf 1679533)) (node (lf 128104447402149) (lf 1187847) (lf 128104447402149) (lf 128104447402149)) (lf 140200551833775) (lf 122610245066955)) (node (node (lf 7822122132367603810436) (lf 1040443) (lf 7822122132367603810436) (lf 7822122132367603810436)) (node (lf 16040452263) (lf 16912621692) (lf 16040452263) (lf 16040452263)) (lf 56630151028807) (lf 17248805085)) (node (node (lf 10404369013426501156891) (lf 3227913) (lf 10404369013426501156891) (lf 10404369013426501156891)) (node (lf 105015642841255) (lf 128655343566906) (lf 105015642841255) (lf 105015642841255)) (lf 7315628109) (lf 135805726941383)) (node (node (lf 12953329817) (lf 3211601) (lf 12953329817) (lf 12953329817)) (lf 68723839311931) (lf 121510330785989) (lf 62129722712141)))) (node (node (node (node (lf 1089541) (lf 130307900350669) (lf 1089541) (lf 1089541)) (node (lf 125906229469349) (lf 3342703) (lf 125906229469349) (lf 125906229469349)) (lf 139100906021037) (lf 119311441748119)) (node (node (lf 139273) (lf 508966138500743216) (lf 139273) (lf 139273)) (node (lf 8560118009301034123400) (lf 14362402902) (lf 8560118009301034123400) (lf 8560118009301034123400)) (lf 106115691421857) (lf 14832853197)) (node (node (lf 118209782161559) (lf 1153060608667254972) (lf 118209782161559) (lf 118209782161559)) (node (lf 132504104607913) (lf 102265856147496) (lf 132504104607913) (lf 132504104607913)) (lf 48933703852103) (lf 1153043564894748832)) (node (node (lf 6241624093) (lf 3162395) (lf 6241624093) (lf 6241624093)) (node (lf 35737953542185) (lf 131954818023496) (lf 35737953542185) (lf 35737953542185)) (lf 7449862223) (lf 7584161893))) (node (node (node (lf 1368199) (lf 9298240007367613317292) (lf 1368199) (lf 1368199)) (node (lf 56628540137507) (lf 12080021509) (lf 56628540137507) (lf 56628540137507)) (lf 35738356244535) (lf 5973401673)) (node (node (lf 10403111059) (lf 132506789224625) (lf 10403111059) (lf 10403111059)) (node (lf 7315234853) (lf 10201735192) (lf 7315234853) (lf 7315234853)) (lf 9445602263833815416992) (lf 1826911)) (node (node (lf 48930482233365) (lf 140203773386943) (lf 48930482233365) (lf 48930482233365)) (node (lf 30789882642452) (lf 116560312827956) (lf 30789882642452) (lf 30789882642452)) (lf 128107668906181) (lf 128108474425509)) (node (node (lf 6375612447) (lf 3309863) (lf 6375612447) (lf 6375612447)) (node (lf 106115288703145) (lf 138552827412566) (lf 106115288703145) (lf 106115288703145)) (lf 12396716465226540220432) (lf 132506789388457))) (node (node (node (lf 368669) (lf 110621361578709332567638062) (lf 368669) (lf 368669)) (node (lf 26940786663433) (lf 15301640197) (lf 26940786663433) (lf 26940786663433)) (lf 106115691405471) (lf 14564270233)) (node (node (lf 83417800140907063963435012) (lf 17114783959) (lf 83417800140907063963435012) (lf 83417800140907063963435012)) (node (lf 7449485359) (lf 14362484822) (lf 7449485359) (lf 7449485359)) (lf 125907840344261) (lf 17114587343)) (node (node (lf 6789122479188201341064) (lf 1157564759124345024) (lf 6789122479188201341064) (lf 6789122479188201341064)) (node (lf 34638307581975) (lf 126456051843126) (lf 34638307581975) (lf 34638307581975)) (lf 129207314800843) (lf 495453140528185382)) (node (node (lf 1318945) (lf 3227973) (lf 1318945) (lf 1318945)) (node (lf 105015911276715) (lf 139653412798566) (lf 105015911276715) (lf 105015911276715)) (lf 981902380739747986) (lf 131407411962059))) (node (node (node (lf 647185) (lf 140203773452495) (lf 647185) (lf 647185)) (node (lf 101716168335497) (lf 10201653272) (lf 101716168335497) (lf 101716168335497)) (lf 9371810785588751548574) (lf 999920078253867210)) (node (node (lf 30238247673875) (lf 13946306041454304903226) (lf 30238247673875) (lf 30238247673875)) (node (lf 35737416622121) (lf 98966247473176) (lf 35737416622121) (lf 35737416622121)) (lf 56630687883331) (lf 14967054497)) (node (node (lf 102814874558611) (lf 3260685) (lf 102814874558611) (lf 102814874558611)) (node (lf 7010591510958326464662) (lf 109964048269376) (lf 7010591510958326464662) (lf 7010591510958326464662)) (lf 14832738507) (lf 9076870068535266394278)) (node (node (lf 23092294615075) (lf 3195229) (lf 23092294615075) (lf 23092294615075)) (lf 35738221977645) (lf 119311307415701) (lf 59930565189677)))) (node (node (node (node (lf 565253) (lf 139104396091621) (lf 565253) (lf 565253)) (node (lf 1026919682362613892) (lf 3219847) (lf 1026919682362613892) (lf 1026919682362613892)) (lf 139101174472885) (lf 135804653068487)) (node (node (lf 1187977) (lf 141303419363561) (lf 1187977) (lf 1187977)) (node (lf 129204361732267) (lf 15301927012) (lf 129204361732267) (lf 129204361732267)) (lf 106115691323553) (lf 139103053766869)) (node (node (lf 118209782210711) (lf 8523604031) (lf 118209782210711) (lf 118209782210711)) (node (lf 8855301943827497287824) (lf 117659019165736) (lf 8855301943827497287824) (lf 8855301943827497287824)) (lf 3837283095438648967176) (lf 15772475619)) (node (node (lf 14832345243) (lf 3178785) (lf 14832345243) (lf 14832345243)) (node (lf 3825639465) (lf 119860995244116) (lf 3825639465) (lf 3825639465)) (lf 16040730831) (lf 7047258153))) (node (node (node (lf 79790579942186610048679940) (lf 62129856929871) (lf 79790579942186610048679940) (lf 79790579942186610048679940)) (node (lf 88859811120685952352403462) (lf 12482723845) (lf 88859811120685952352403462) (lf 88859811120685952352403462)) (lf 35738356211759) (lf 48933972287513)) (node (node (lf 14161240211) (lf 8892402629997261095088) (lf 14161240211) (lf 14161240211)) (node (lf 12684992683) (lf 12080783412) (lf 12684992683) (lf 12684992683)) (lf 46734143692867) (lf 69825364451407)) (node (node (lf 3246879176145877762056) (lf 1153061708313116862) (lf 3246879176145877762056) (lf 3246879176145877762056)) (node (lf 103915996995733) (lf 126455917625396) (lf 103915996995733) (lf 103915996995733)) (lf 7969930299079227113608) (lf 128108474179749)) (node (node (lf 6375858207) (lf 3309867) (lf 6375858207) (lf 6375858207)) (node (lf 864792845495992488) (lf 128657491050586) (lf 864792845495992488) (lf 864792845495992488)) (lf 16174948559) (lf 1080992019110461608))) (node (node (node (lf 1286289) (lf 132507192090831) (lf 1286289) (lf 1286289)) (node (lf 3837174995301750325284) (lf 15704342533) (lf 3837174995301750325284) (lf 3837174995301750325284)) (lf 140200686117047) (lf 6241869851)) (node (node (lf 99516339626131) (lf 16577650871) (lf 99516339626131) (lf 99516339626131)) (node (lf 11879702699) (lf 15302008932) (lf 11879702699) (lf 11879702699)) (lf 1026932878649892996) (lf 122610245099679)) (node (node (lf 7969822190145161576584) (lf 3219847) (lf 7969822190145161576584) (lf 7969822190145161576584)) (node (lf 279253966913847318) (lf 139650191573046) (lf 279253966913847318) (lf 279253966913847318)) (lf 1679437) (lf 131407277777123)) (node (node (lf 10625612834976808796176) (lf 3211591) (lf 10625612834976808796176) (lf 10625612834976808796176)) (node (lf 855787295844221082) (lf 138554572243056) (lf 855787295844221082) (lf 855787295844221082)) (lf 48933972254741) (lf 1071986469458690250))) (node (node (node (lf 9961593105864873607174) (lf 9372026984762097385646) (lf 9961593105864873607174) (lf 9961593105864873607174)) (node (lf 97318121808009) (lf 12080701492) (lf 97318121808009) (lf 97318121808009)) (lf 1581121) (lf 999919527894007962)) (node (node (lf 47832447000599) (lf 8389369917) (lf 47832447000599) (lf 47832447000599)) (node (lf 62125695672361) (lf 109961363914776) (lf 62125695672361) (lf 62125695672361)) (lf 118211393167559) (lf 17248788697)) (node (node (lf 120407194820755) (lf 3211535) (lf 120407194820755) (lf 120407194820755)) (node (lf 9076653869361651826838) (lf 125357211287616) (lf 9076653869361651826838) (lf 9076653869361651826838)) (lf 15906513101) (lf 9076870067985174806694)) (node (node (lf 29140078338083) (lf 3162463) (lf 29140078338083) (lf 29140078338083)) (lf 68723839311901) (lf 990910679573217428) (lf 68727060930637)))) (node (node (node (node (lf 1613957) (lf 139104396091565) (lf 1613957) (lf 1613957)) (node (lf 25841275035683) (lf 1106053) (lf 25841275035683) (lf 25841275035683)) (lf 139100905971869) (lf 9076798002144061571222)) (node (node (lf 1204243) (lf 141303419347177) (lf 1204243) (lf 1204243)) (node (lf 128654538801323) (lf 15704580202) (lf 128654538801323) (lf 128654538801323)) (lf 141300197728433) (lf 14832804045)) (node (node (lf 7896026205551489900678) (lf 141304358953183) (lf 7896026205551489900678) (lf 7896026205551489900678)) (node (lf 12550856883) (lf 128654135607336) (lf 12550856883) (lf 12550856883)) (lf 114912455614661) (lf 59930162274341)) (node (node (lf 12684861589) (lf 3293473) (lf 12684861589) (lf 12684861589)) (node (lf 4362543129) (lf 131955623329876) (lf 4362543129) (lf 4362543129)) (lf 14966972615) (lf 7047028777))) (node (node (node (lf 6198790635083801870468) (lf 62129856897071) (lf 6198790635083801870468) (lf 6198790635083801870468)) (node (lf 127005875364007) (lf 13422362629) (lf 127005875364007) (lf 127005875364007)) (lf 69823350956063) (lf 119311441764553)) (node (node (lf 46730922074131) (lf 2023651) (lf 46730922074131) (lf 46730922074131)) (node (lf 15906250925) (lf 12483436602) (lf 15906250925) (lf 15906250925)) (lf 55531042021443) (lf 12913288357382577569822)) (node (node (lf 101715094462601) (lf 141304359002305) (lf 101715094462601) (lf 101715094462601)) (node (lf 103915996881045) (lf 139650057355316) (lf 103915996881045) (lf 103915996881045)) (lf 8560262142083443753096) (lf 1044961022799544484)) (node (node (lf 14966595743) (lf 3326257) (lf 14966595743) (lf 14966595743)) (node (lf 1531963) (lf 126459138850916) (lf 1531963) (lf 1531963)) (lf 16174948553) (lf 1925227))) (node (node (node (lf 1417349) (lf 132507192058031) (lf 1417349) (lf 1417349)) (node (lf 3837174995301750308872) (lf 16912449541) (lf 3837174995301750308872) (lf 3837174995301750308872)) (lf 105015911309471) (lf 122610379350171)) (node (node (lf 117108525703317) (lf 1024091) (lf 117108525703317) (lf 117108525703317)) (node (lf 11745452199) (lf 15704662122) (lf 11745452199) (lf 11745452199)) (lf 1630279) (lf 140202699579551)) (node (node (lf 50031738724379) (lf 3326211) (lf 50031738724379) (lf 50031738724379)) (node (lf 105015777091751) (lf 117660227125306) (lf 105015777091751) (lf 105015777091751)) (lf 6241787981) (lf 131407277777095)) (node (node (lf 12953329823) (lf 3162443) (lf 12953329823) (lf 12953329823)) (lf 1548349) (lf 48384216432660) (lf 1071985919098699946))) (node (node (node (lf 1302663) (lf 62129856946225) (lf 1302663) (lf 1302663)) (node (lf 128104447385737) (lf 12483354682) (lf 128104447385737) (lf 128104447385737)) (lf 35738221944865) (lf 51133398294557)) (node (node (lf 47832447049751) (lf 141304224653501) (lf 47832447049751) (lf 47832447049751)) (node (lf 91882494582086001678942224) (lf 125354526933016) (lf 91882494582086001678942224) (lf 91882494582086001678942224)) (lf 963883583378350214) (lf 17248788641)) (node (node (lf 981871590655615122) (lf 3326223) (lf 981871590655615122) (lf 981871590655615122)) (node (lf 31339772813353) (lf 138551351017536) (lf 31339772813353) (lf 31339772813353)) (lf 8707854109071898132676) (lf 57731273498697)) (node (node (lf 55528357437477) (lf 3342687) (lf 55528357437477) (lf 55528357437477)) (lf 95509714816837451367415836) (lf 1761367) (lf 110016382146554406048989228))))))
set_option maxRecDepth 524288 in
private def p2176902 : Prog := (q (q (q (q (q (q (ReplayFast.packedGroup 6 0x355661880691aa7106c4844d51920a241c20c8c309a9f0e5401a81369a9b172433b866f0c4a02bc34e817c98631a746184d4b90c216d445d4d4988ae24d26a3c3b51a8b079c0ab4d438c9e1c3a6a0c417068934fe27c876c998319046604d3d8f4e1dba69dc69f0be534e60f3815299ef06742be8cf68dfb1bf42fe4ca794660e0c6534d379a62290a50dca1b001e003269ac6c909ee188a699c85d0ed934c63158cc29a5f137c3bb4d2d843a0d42695c2c100d1349648489070d3a302a675c83b1819338e38b876c997308741ba4cab8b7e214c4594ca18fc2222a515c2fb04bd1c9e0768a21001e048c65080f714661c9c1bd8399073e28bc51d83191a1a298c67588e711b623944718a3714be292c52b840d02e605ec1a28c0b1a4a039a393cca101ee28cc65c80ed002a004c655872714c623440918a211436330c5218a2b19c611a4230846714be022c51b893d0d9e23ac498886b14ad1c9e00a801311ce236c47288e3146e297c5258a571956005c00a840d1986290c34b890d0fc220343938a4e9a5325ec50689c69a4f169c3864c25984a27ba691c3df0661334620f841d1a4532d63c18c0c94570c645108a1b001e0dcc1bc83a5043a28ac01f8cb50f361e7c3cb877914b628fc52786490b7e323a651c715119532860768a4719420dec1cc838d073e28bc5198a3b11ae337c65d8a3719a2328a650ca4701da32e46504cb18d22242a650c017002a004c65088d3119e294c5318cb111ce236c47288e3149e28dc52f8a4b14ae203419785df145e290c2068d258d2e2432650c0170026177c6508a42995f0ebc6574d23903a01a24fbca1513ed34865fc88ca9a3f0c6c200834292ff27fc4b0c07712c225fa68ec8c70fb133e60bd8676999f172467c4cb98c66189c09180ed1442003c52386391972290c53185c3199e239c46d88e511c628dc52f8a4b14ae1a5c0bd81730bee03946058d1b881a243268cc17b07b9345e20389089a2b20640344d1389a21cea688c8191179343e40e8cf69a1b234422b8cba9a1720ec3a54d0989d21d4266fc44b19bd341e11e876e9a0b0c7c23083d69a071b74680c86f126133fe27d876c99fb0b940454cfb89be1d2a67cc6c10c3d33de40f80688eab21143aa4cf58d3e33ce26685f2931f28544c74cf186360f5a65cc8cf0c7232e45214cef839611ca676c6dd0115264650b899099d733ac22b844b14c6239c51b4ceb9442286c6768a5f11be238446d8a4b146e298c18f83dd11a233ac49a837905be30fa676ca21143633a451b88e711d623b45318a571496234449f8933126a21b461f4ce9863e33a2675c31f11a20dcc24e83d699d3101c1eb4ce7882e2422672c30f0959338e47088db146e11845314ce1881a0f5a66fc31f06e533761f9833099b721842db88b899b31e0c3a64cd789a601a266ac6d319a7153c33b4cd19442286c467845108b2116c51b808b11c223ac36e8a5f14ae24fc6138930999f236c4728a5f149617243488ccd8d8219c2665c82300d133264678cb8998f216c4994cc58d522412661c0170026177a660c5c30c4132fe2288c06997b0c644654cbb86320e8c1b94cb98b8618f4365861e996f329c5174cb5802a004412d4cb3841e0d0a658c77d193532be18784ae995b1714346867099570cbc5174ca9883201a2653c01500260cba652c319074a0dd2651c8e714c532862e1863d0c3e1b2c3608a6311ca292a64fc93d120d32765278c9b802e00543924c998daa189264bc4e70e953256190800c935b28444d64c9380ee16040454c7b89f631ea648c7ad191f134429f4c8d901a241a645c4f10c06163c3a54c8989be180a643c4fb0ee5321600a801104bd320e4bc89d994222762640c947120931fe35884f10c0531f61d18c7498f7170c31f862098f3216c45d4c77928a190c365870e98eb105c2574c73882e241a638c3ed065531be2bc806898db13143924c5d8ade3172635c73f0e7a15ec40d806898c716846314c6990e216840454c678bbe1c94632c0bb03e20d22631c2e9011531860bd800c98bf15c415c806898bb15c448243cb91920f2c3384c5b90c224ec4984c5981fe03f46004c579066221262ac0bb0bb9314e0f8832a98a307c43a04c4f8162232a626c8cf08ca1b7c49c4c4b87ae072c3384c4982f619c2623c44f07ad311607b8352988708a41a84c41920e24744654c3f8db61b640454c3d818a0cb261dc8cd18731c5c4654c37917e1f5a61ac0c50bb930560038203182930ce2e6800c98631a6c0344c2f8822302a616c323001930ae3ec87df058a15c40344c2982ea0032613c86d10d6022a612ca171331308e4bb8c2180aa307e4ab896a983b20cc3a64c1b92a2001a60cc0cd182f001c60ac05512a2304e50a896898231e3c3914c0f80ee16b44ba8a1513c93036274874a9817205440980689813153c36c866e980f0c6c20083d6980b231c4618bf4980713ec30d4c01845e08c45ffc00700ee255450b897697fb25dc03b4bfb875a055a5fcc5cb00192fde087862097eb08f43b94bf381c20d1a5f8c20f0e7d2fa65f28be717d2083c5f7cb4317db0e745864beb97361e0c5cf4be997ce0e2c1c4820f16212f9e1bd834317cb2f8c5a18393164d2f8e1c1838916552f865f08bbf0f062f0a5f0c77d0f1e2f2a5efc17d001201a25eec01b0152064c0be807900d1) (ReplayFast.packedGroup 6 0x362607b8dde98cf026404b807914d603841a3814f063a0c6409049778e3a2acc3cb8201156e07c456f862700ae28945658ddb0e9e25dc6e783470686131405d83df158e17743278aaf01ce0e8404f88dd15ce105c6cc8ac292ef2b7c38e8ab303fe07d41008ab70f2e2b2c6ed874f03e2189c5338a21011a01f402d8057144a23745738d89155e25dc33c8dbd0692319c07384bf013e02b405480070aa625444a9896900aa19fc33a8ad292ef376c2ed85dd097e25da6decadf0e3a2acc416c201156e23744168ae69b3307d40ff8a671442023425f85d9000e25444a9896900aa074c6e94d89829620b41a446118e3a2acc1008ab715be189c56786110c82378c56587e10fd61c7c57385db0cf220b4486461195be366438e8ab304022b3c6eb8dbd15962adc56f86270c220cec3218ac71b2a13143f087e30bb62b8c33c890f928e243a309c6791219184638e8ab303e208045678dd71b7a2b2c55b8adf0e36189c04e809b013201ec03c8643158e365426287e10fc6176c5718679128e1c346f58d891172184430986cb0666105c20687b908e20eec3b083789bd7016c02c83490632242448683bb129220a26f4c74f0691379e3f0890c9bcb08a43a84de38c8e19045638d951595378605d85de9bbf10bc1a94dd78e3a2acc31e8201156e07c45658dd714d6289405d83471bbb0c740064ddb8fda376626387209baf189c3218ac71bab13142ef4dd38912094c09b4dd180ae28941a1834b063a039a6e7c74f0bbe02ec1a34d89813a026c3f087e31b1125de5338a21011a02fc0648c16905b10346d3474f8636369a38ec74f15b61c7456f871b12ee37344168ae29b9b1f8c6ddc78f0e4125de3bc87a90e421f8c571471d8e9e2b6c0f8862714ce288404d8097011a1c7c4bb8ae30e3a2aec11e828b050e1eac1bd83a9074a0eb45638ac3156e2abc6ca84c3097207ec1018acb0c7a2b3c6dd8dcb00aa25a44a98951000e02f4303850d0265372e0e980c7026136ee5338a21011a03c4003895112a625a402a80c707e20cb24aaca1712a9308e611807698270dec1aa495d871a0d5238ec6270e3a1c7c56d824912ba1eac5638d9509862b2c325863d155e2b3c1c680f706aa03dc5338a21011a07ac30385090a1a223c4428133026a0a9c1678185046a015460989a892bb12d40f88627013a026c04b828b052208744ae49778e9e2b6c3d4897692bb25742628ac70c9e190c29c8aaf159e137c07b860692ef2b7c38d882d9b3a027404d805b00b2216c63c882d116d25ae15682a709112576565837b0c9618f45578acf12af03dc1aa474f95be1d3c57187e310661dec12481f10c4e299c510809b012e0234390874d0e962214443821d03d612c42ae85090b060a9c143896b06f62adc10283b3074a26844d189a7155e2aec4a9895712ba36ec4a8896513a2001c01d84c9017e04ca4b5c24914ce288404d8097011a1d343a58885110e0874258855d0a12160c143837b12ee255c4aa896b139a001c02a84c901863726196818f0bb925de1658a67011a25dc4d589bb13ae01dc11982fd09e636fe21c80ff06a51d3e56f874f11c62bac49d8d988e9f2b7c3be874f0fc21fac38f8ae71b7e24126e3cdb7050d371604d809907260e0c6c68ac29b7f36fc34b8dc191d22b4a6dfc6790c4e36c62ed8aca97e7032c2ef474f83e21c6c04d80970e4212d43a78ac7098a2b2c6d8837b050e08743a6837b15be027404d809900b60164418884511722bac4168bf315760e241c18ac318ea2ada5f9c37b11a224cc22b836715860e4c1cf8ab717e62aba6d8c1f1096a1d3c56384c51596026c04b8db1050e08746df4db195be07c425a874f158e131456584b90e36027404d805b00b2370441888b9105a36c46dfcdbf0ea1370e1f084829b6321145758847106207c43138dc3157636c42168dc5076a2abc6dd83529b631d244228aeb108e20c45338a21011a36c449b88cf0d5e2b3c62c86089b8b01ec03c842d08d6371455b840d063624242f683489b8b2aec5338a21011a0c9c1dc83530c8231645674dc391a224cc2308da69b831d2c6dfc4e91b7b18f45674dbb94ce288404680ef01e630023a7c09d0136025c3d988bb051614e4418821d09be1d3a6dcc8311b6f08743a64db5872636ce1f0832a9b6320c4419893312762b8a6d7c8e315bd31e604e809b127631e26d6cac71b571f8c6ca4d939b261c826d4c23d06f1369e4758abe9b4b1abc3384da392d201526d0c20118d9367e6ca8ac69b3b238c5754d9b95be366646e8ae69b2f0a3c11e8aba9b2b1e546bf4d93896a14e260dc9531835364656d8d8f89d2180a6c6cd831575362e06585dc9b1322f45714d878f1e2b8a6c2c8dd15bd360e22b84ac9b03032c1964d7f898a1c8266ac5c919a935f6312861f0c8614026bdc8cb1aca198448249df942a277a212c56d09b5108e2128063084535e62e28670998b25246bb8ca9103a33126bbc909120e1aac6874d118b7a34426bac0b1023135ce1d48d71847a0a3a654c41b195135be2bb85730e7535b61d483709ad335a46b5c6a5104224126b4cccb1acf241448386a71951359662e85509ac724c449a845b18c534ce27e8d329ac315f403486a71059357e2bc84d49abb15e426d4d5590be22ea6a8cd511042208c6aa4d5b94aa29446acc7130e7d355e6a8881f103a)) (q (ReplayFast.packedGroup 6 0x394a73fc5c3180539de5738e09124225045718e771cfb231c462850b0cf229ac51288dd15be003438a817b15ae19dc3f887d511f60f7c1ed4e7794d628946198a6b144a30b44654dcf82f6373a71ec537158d38264a08e3d00f6016470488c307aa39dc14f4e7b8c2237aa73bce09119e234453580791c7a230c1eb88bf123a0f5473b817b0242199456787d7128a23f457387e10cf223ec02c805b105e026404b8ac307e61bdc3468ab7159618ac2ee80bb02a239e61a28349041e0eea73bc07d00f6016c02c8ad3053e15443eb88fd1cdb237c5734e099c7a142c03d8059127239c41ea83d71cea382473688ca9ceb05ec6fd4e7194d628946164e6581da0d4a71ec05900ae240471e831b1cc938f6480805900ae38f4732c945085538f64808ae707be19e404e809700fa29ac37b894115c6399445f88cf119a2b3c47d88df0fc21fc45698ad70d1a2b2c282862b0bb612d43a0873b0a6e38f2732c50b00fa016c02b89391cca1ab4738805b00ae1ab45358a25186539967328ae69ce71fc43904e719bf605ec33b83dd0fa6154a737c8cf0c3d39b63e8829e9cd707c43914e698fc21cf2733c6af1bf939963468e5391be2b4a285ce530a16398e5738e6191be1b145694e5f885a0d4a72ec8e1157d396e11483549cb32b7c42a88b89caf21546c24e5581c2056262ac09d012e1de43ca8c549ca7142c728cae71c9f236c575450b8d42142a6c1c09b013224fc6c14e4d90661d2a725c42d06a139261ef8e478fc2241a722c42d1c8339044434e43885a390641889329c7f0eec1a34e3d841e1eea71dc29f07a938e60878cc09c6f0edc07083ba9c6b12d42fc4e3384021c8a6e0cdc115bd386e4748ade8a17142c3658e1a9c6308043924e2f8fa20f72716c8e7157d38ae3f087209c5313ec56d4c83990601da713c0cb065d3896114874c9c4708041954e21821e0eac0ab4e1f8c72362a70ec7170fad386e28586c115a638664728aea98eb026c04c837b071231d45614c7d8136026463e450b80fa01e42858aeb0dc2385e3488e1591b62b9a709c22f0e9938460658ab69bf729ac512800c8a17142c5658acf0d5e19e404e8099012e1b8c6fd862b0c0617742ed84df017612d40a88537155e2b1c6fe80cb09d2131455d8ab715b62b5c46883190e26232a707c157155d383645d88bd10b6205c56d877d15ad3806315809b013237f42ee8abb01962adc1d184ad095e112c20b8abf11c22b9a6c6c09b01320dec1c68d8c9bff0bec12e4dfb81da2b2c5678d7b8d5e381a62ac53f158d142e567867900fa01e4535805b00ae289432d86ad0dc224f43718d7b0a1602cc006450b959618ac5658099012e142c5578c5502a1142e56588c1119237ec1bd86af013a025c2ed85dd096a02ec0658ab7069207c46ff86050c0603dc09384df157614dc1bc83a5158e0874559850b04b537fe48386af125e2314460809d012e016c51286050c0603dc26f8abb06be1ddc56d84e9158e14dc29e873309b537ee04c809702ae2abc31585dd1b5b02ec0658345156d35ee32d805b00ae1b8c356807900fa1b8449e88c9118a23045658acf0d5e19e44818dfb1c022abc3168e051bfe18b4499807d1af6027404b807b14d601647058ab7081a0ce414e87dd15be181430180f709be2aec1bc83a50486216c3b08ae30e7a14f46d68ad69c1718b46c54e0980f2015c05b817e9bff0dcc6ff4e0580f229ac059811a9c032b2c5678099012e3814700815101da381e31586049c0b2b3c04c809700f229ac3158c5502a2056405983a7024137ee5658acf0d5e37ec557862b18aa380e04c809700f229ac0a8815906c202cc0904e0180ae289405680e89bf718b41ef842d1bf62b0c22b8dff957637f607b86049bf718b41cf86050bba04942414df9813a026c42a8807117137de17d88869beb13142ed4df38d8a1c326f8c8310e9537ae3f1872281d72b7c30880eb155e37ac565864f158e37be3ca8c6c9bdb12d42ef4deb91ba2b9c32685ed158e1e543918dd78fc21f8c5718dbd9b3236726d3c3311b370f7c48640eb81d6366a6cbcc0d15b525de04d809706f60e346cb40eb9b7a18446eb80eb1276304457140eb824625dc56f807b00b2015c51289090bda03ac073831d01520a7c1ed8da69bd31a444844de38cf217726ebcdaf15d536f656f87eb0fc62b9c57189471b79373e2a986769b7b25dc3f08adf0fd6241c5734c679276241a4bbc12315be319c3f5897715cd32664678c989b3324ec4824c6787be02ec3088c67156e0e641984c67867e0cec391809b012e1de43cb8291156525de56f807d00b6015c51288eb11d22afc569840d01d603942f685e50152154c33a4969908a1d2a4a9c39d1566026c04b823d050d2546422874c905b0e8c257471d90621d32308cadf0e3a2acc41686108fdb092c24046118e3a2acc4bb8201156e07c456f8611155e03846f446118e3a2acc1008ab703e22b7c6f486270c221c74559879718ce0dec4bb8201156e07d40ff8adf14ce288404680bb1b7a03dc0788abb07462b0c6cc813703a619245638dcf000e25444a9896900aa1fb46e9c4c30e41373e25c84e10a31366638e8ab31b3225da6dec37b0c4e04cc6ccc0350c922b1a633c9770c2217fc38e8ab304022adc0f8862718ce2abc1d08dbd06860d2c18c80bb157603dc1aa824d0265) (ReplayFast.packedGroup 6 0x28544ea4f1584961c8a789c83b0e993c4611e83709e1f1e4c6fb446f80ca018c414446d8cde0b140ca8c5d00d10dde237808508d90dbe1bb88c306dd341e46a8d069e1b13a4304463181ee18c43034f0b89fe164c2d088b69e13117c6314f0785c60a7a782c6ab0d5201a2781c6a50d4e01a2780c27d04f614fa77fc5830c053bf624e849106e13bee032806708413be60e584709def1df43a84ef5868e0d0c0cf80e69de7115408583729de3007c39f4ea3882e3a8a777c42f06a133f60178cfc9ddb218c23189329dd70c1443188ba9dd3006c00f85f89dcf11a449a4ee58b9219c2771c5530ce53b8650a89749d97006c0cf8d0e99a329446688b349cfb006c00f85fa94d72b6c7708aeb119a0cd47438ae71a9a142c02c8a2514d6016c33c8ee315c620bc3468acb0c56238446e8abf15be39f443285dd0fb21f5c49c80bb079e0f4c330800d085a114423080b91d962b0a771cadb1dc22bac4668e8715ce142c42d8e9b12613b867438e14941328545044edf83fa3b761f7832a9db701dc080897b141a263276cc93f06f631d46c18aba9daf11841bc4ed5843a1d42769c7e11da30bec4474e3d813a025c26f84e91c793b3e3bd87209bbb28945358ddc9d9b21944984e7f85f6121a72bc7811c6135365678e871a99394631f8e7e9a9b35347284e2987060d4a6c6c7790e9535366c68ae3066a1724285807900fa016c4678e57127637e47068e83126a3a3456d842d106238a4561874b09be189476584610aa63532765c0ed15763b261c483529c533a3441888cf126a115c55d874b1c52137c763c0ed0c49395e5738d8d15c6395c2858ae71d363a326c6c3350d1a0cd43488d8c9d8b1f541ee4ec3907620d456d871715bd3b0605a817c9d6713142894c95944a29ac64a4d8d9596363457386430c8a2b1c55787991b1a189c19a85c90cf2237456f8ebf15ae1c546c58ab71d66230c75b4eb3866a172475988ca9d7f1fc46bf4d8d866a142c6c685c911ae187c08a8dfa9d7b0c7c4654ebb9be21f5a75ac7e11cbf20c43ec4d8d9d0e2b9c19a850b1d6a363456d85c911a62aec46e8adf0e2e397c1c18eb7156d3ae626285e29cbf237456f88d301da2aec72f8e4e9d6f28945358ddd1195397e4328e5e9b1b2aec75a80ed1d0e2b9c6c683350b92142c75b861b11b62bac75c8cfb1062397e72f89389d73142c04e809907122b0c4a2870e9d6f3a1c7598ae69d6b3a1c57383350b92142c30f8eb3919e393a758c4c515ad3abe08c8d751d5b02bc1eb4e878d220cd2714c93f126a31d472f4e19885a121a6c6c7991c522b1a19ac50b013a026402b805b15a60cd474386ad1b1a3862755c5f102a139fe4698e7e9d5308041974e839276216c7414ea79b1e2b1a752c09d012e29ac03e85050a793a8e206846a9d4305445574e9f806a096a74ec4b50a313a6e7298e5c9c53027404b87790f0638a429e4c8f813a025c6474e99991214da74bc62b1d2b1acc3014e918c6a176a708c51104bd363649e870e9afb233c30d474f8b86186a19acad30a16027404d807b00f2015c535807d00b619e431386f71b1a2b3c31e86430c8a2b2c3568ac7155e392456b8e911c32233c49a8e111bf2216c40b88bd18ce2b7c70f8ab7082e103423585db0bba1d3c25a80bb066a23143978d7d06c20d1a708c6f70cf218f45658643158e142c7248ad71c32233c49a8e111c37203470d4e938e26083c3d2873e9c231914557863d1596384470f8ab69c23241c21688cf0c8a2abc63e863d1596189c03d807900fa105c2068ac3157e11ac2ed85dd096a0cd4708871510e53a462858e191d1b233c4984335944a29ac4838741066a3482724c6271be9370642d886515c62b7c30887911bd5363656986f70a16015c02d86791b1a1acc5758e8715961ab46e08abb11a224d423088ed157d3846418885b10ca2b8c7088e7b15ae3a3455982fb110e39242404e8d8136025c3d2823d051e0a2c1d281f11b6a2ada73dce7b15bd38463bc87990f1e1e6c5638ad71566193c6ac8aaf041e38426e0cad30d662bac35a86b10c4e17742ed8e8d15b6233449888651b813a3e3d2873a9d1b31d47458e8d085a24dc4188e8f0c020d3c3a94e8f8c4e299c0468a210c0e13a42778ac70c9e2abc05f8c0106a93a361a98a67011a288430080f7155e193c56384b718b21d42745ce0d0f062b8a744c35318b20d4263ac37b1b8a31d455b497992f201da743cad30d4239b2742c4e90c0d3806418885b15b636463c48c0c9b1b2b4c6c68e1898fb0e7c1c6839915862aec63e8ab69b1b1bdc02b805b1b223804356864b155e0e7c6c68ac29c031bdc1bd8dc5156e189c04c80970cf21a8463a8acb1576360c561839f155e177430280bb1b5b03b40a74d918dee189c2858099012e19e4301860501da3a143508acb0bba176c05d84b51b5a193c0a78ac7098a31e4274850915ae2b6c38988cd126224d44188d9115c6223444287e1120e1cec24587a51d0e2b0a6d6c0bb1596189c302860309be17fc04e8097155e19446fe8e01024a032c29c8abb15862adc4688319126224d42168483090e0f7c48383491b5a224413e8ae31d0f0bec5594e859cda2b4a741c8cd1261364642d8d909c1b027404d87791c193a06308872292ef0e844bb8ab298f31de43c4879915b631e45714e77927e3522729cae71cee))) (q (q (ReplayFast.packedGroup 6 0x2e7c184830305da11dc5458acb1efa2e8c22281df19253df657c8633126a1bbc7be4f798c663de27b4c3df1eab02ec1964f2d9e0624226c9cf3317323d546768cb3168e364c57c80f70c660e34796830f173e3e2c1768477077e221c7b48ba31f2f181448c83529ed323347c88b9a9e6b279c4e6ca1713993cb66598b47094e12b41ef8401039e3cb45974d939eaa2e647998cb3007a3da4176830f06062e7c7c58f351f26223c2d3872303e20a343b58d929f2b12d43904f9395161c8c0f8824705193cd667685ff1e663d5479a8b991ed20c3c5cf8f8b05da32cc5a38477077e1eac13c8b9b11b2347c5978383110e3e464888ac9151220c449b86af0c0a180c07f87491ece0d4279ac03d148a3cd478e4f8b8fc21fc45d08f89880e241a7aacb991e6632cc5a38ced159629147938af901ee3e14176830f06060c245cf838d1eaa2e6c3d58f8917463e2c7c7c8db110e2e843f08f8d880e3c0c4854f8b906220d45ce87171eea1dba7aaca8b1596391c5d18933126a1b447aa4f8599662d1c6768f2715f203dc79984a7095a0f7c20081cf165e0e043198f2d86560d547bc81f11e593c9e7c28f269f1324cc4188865110e3e1e3f18b9c9f0b3ccc01e8a451e6b193c0f381591e6a12a27b4c03d1e6632cc5a38ced08ee0efc5648a89094e0f7c2008b2f07060cac0f88291050e1eac3d9821d17362e7c1aa8f1306a203fc7b44e699cd2221a7c1c0a9032603a27c0c03d029d3dfe14f8069101e3c7a7bec21d12223df43d883bf15162b245448a451efe2e6c3b78865185a38ea7bfcf7f111a1d2c2d384df0a793dfe7b38749036e18227bec8c70e2a38ea61fcc3f1e413dee3f887229ef300cc01e8af901ee0e3409a4f77807a14fa79ac0a71e693dce15a83d49ec7219449c4f5b906224e2756c2df07b933b66598b47151629145ca8f63173613ec3d588d317f23ab43898f450ee62cbc10e823b070633b47a38ba306aa03b47ad862499db2a2c565835501da33b2756ca4515162e547b18b9b09f62fe44698ead0c861882756cb951e662a2c7b18b9b0f563d1c5d18cb309f63dcc7564ced8c4a33b47ad8ba299db248c6764f75843a0d527b9ca450c8e00f429e853b0ae6136a7b8c8870fc2236c4838ba099db233c6764f6f91c62e727b6cf1917453dae2dc87089ed31d347b3c83d107e3d9603b8d29088d3d8e5ca8f331e8e2e8c7238f61973e0c3c7afc4a71ebb101c78c4e479076236c5d08407094e0bb472388869e8f233c7a34ced989a33b449c4f33928a3cca7adca8b15963d6c472808b0dae2e5a7adc6d311ca2e5a7acc2b504313d5e4a58ba09eab168c0454f53918218727a8c5770a6d3d3e1878b9e9e9b0f7c6294f4b929a2e7a7a4c8cf128a3d1e36589349e8b083c68f4ead9e32101c2548ead03760462757c1bb09423aba756c3231d593d0e29d8f41896a1c9279ec933126a1b7c36a8c27172e3ce64748b9c9e6f1b5449c4f2d843a0a1a791c5c911953c8646f8b9699672b2c52283a91e4622fc46a8b9b19661de45f5877d0f123c841878b991e5a2e0a798c5bf03ca3caa793c03d03ce193c0ab4cb3875232cc1b7821d1e46235c5ca88d517363cc479188d517360ea4659836f043a23445d18f130e9a2e7c4188f2e9e3b2e54313863315f200f46a34cb387523c8c46b8b9511aa2e6c45f80ed06da3c743bc8beb0efa1e24790830f17322e0c0e7828f196600f40198b2f15f218cc1cc81349e3b0ea45658a451e6e3c9c78e8b9f061e1ebc25684a70336100c68880689e4f3cdc791836d01da0ea44688ba311ae2e5446a8b9b1596291478e8b9f061e12b4253819b0802100c0348f27170618bc78686af0d662e5c2de81e70d1e19443834f278f6608641444f1d9e4623545cd83a911a22e8c46b8b95118220ec78e8f3d181a2e0a78ec83b172a2a2c5228af90c663c7435786b3172e3c9c79c4f3f973a23745d04f39863e2a2c08d8f39015e33a45d04f3d9e6e0ea45228107007a079c32784a91e6a056279cca8b15963ce479dc8dd17393ce608d80af07ba19dc14d854f01153cde79188d11e672e8c4a58f189e470ea466f8a8b148a3c8c7998b950c662be4083800c9e6b100420280e89e672a2c7994f239e462e5454583a919be3cce08a8a4500193c8e7918ba307520c7c1b8823d1736087466f80ed1e662e0c3c484e91e1a1abc49c88310ea53cce7918ba307520c7c1b8823d0472337c5458acb1e661de45f58943061e12b46a581bb01153cce7918ba307520c7c1b8823d1736087466f80ed1e661c7638e89389e671abc3024f2387520c7c1b8823d17363ccc3c48f2317053cce1d4831f06e208f45cd821d1e463cc66848b829e470c7c1d483711e4620c411e8b9b10762e7c797c30f0f663ca64a685bf11753c8e1d4831f06e208f45cd8cdf01da3ca43bc8beb0efa1e241878b99170618145658a451e463cb60f2894d0b7e3cae41388bc99670ea418f840119653ca618f8db706e13c9e088800c9e4b152c034800d080a05bc1eb4f239596291435786b3172e25342548405080601a42de868f0e193c865cd8acb148a1de45f5877d0f161e245cc8b1517060c3c25284050806209c0348f1f899e1cea78ec74d0c0a0874076836e9e37252478cc8db17413c5e1ee83d5032a30aa68ac7e1111d209e40d8d14904b2094033882693ab) (ReplayFast.packedGroup 6 0x75a757c7cd0ce930fe6168f7e9853075c6148b830f323d2a614cc3f17463d7461f8ba31e3630a41da8af91f2e075c5cf878f17321c4c5228a8b0ef230b461f8ba319662d1c56583d707aa3c7479288c111a62e5407b8eaf0c66181403284cf0d5e1acc39d8b970afa317c3374f258ede08ec7ba4f1d985a0f5415c8f249d5f3df40344c6191a6232a614ccb3168e075c5cf878f173212947cb8713148a2a2c3bc8c2d187e2e8c56583d707aa06444a586f50e061bfc38281e715f23abc6148c61057220ac267853509f62e5478e800d01ee05ec3028f5f8d662e5a630cc2d07ae3c9403484cf0afe14d42cc8c610aa93c96389820d0e7930a661683d505360a646148f5f1e4a16927cbcc3f1746075c78d8bea987f250c49f8b9f187e2e827b8c713185a0c241818c2907ae3dc43b8880f04d201a40c884a89f271e645c14f919a423e3e46689329e7f2e6445a8817100a3cfa7c6c779126623347948bea9ebf3dd404588c31ebd3e167b8880f00d23dd44618f7f87ae3df60b7800c9eeb30a43b64f718e2e1cf41308771185313e46144f61899e1d0a61fc87b03ae1de45458acb17d61e3c4668b9912721c4c3b7823b187d3d7e0dc83d697f307141eb41d79e662b2c52281d7173e0c3c5fc8ba1080e33dc2554f4f8b7a1c3267bc90719ee2422613c809101601a20ebcc271e662b2c52281d711b62e8420388e3173a324c0f286a70956242c1768e478fc2221a649cc0b120d16c614c83d483af075c6138f3315962914418883b106a2e6c5ce871717f22e8420385b1050209a43b788c3120e24241eb8197181516c62038acb148a12ac0f28c0b0fb2242c14c8f0283af309c7998f61184e3ccc5658a4503ae16c417683091f1d16c66138f331ebd075e2d88b2f184e3ccc5658a45106a2e740eb830917f22e842038f030952242c0f28c0a97f3236c61341d7984e20ec5cd8835173a1c5c4188cb3168e0e0c79981d7094e3dd45ca88d317f116c66138f3319662d1c0eb8b8315162b2c5228401094e12a41768303061207940ef81e7011601a457c8e471ee22e6c2d88831106a2e74649854b172a1b2427e85a49dc33b8403b4f3d8a961f5a763c2b9053d309e5d18f3319662d1c0eb8b83184e0ed457c863b1e8e2e543188dfd09d21abc5cd88cd1269309e7998cb3168e075c5c18ec7165e0e0c7a38b950c5e3dd4176830306123d3c7a38b9508ee2b2c5228f7d111a221c2d387e1184e3e345d04c278fc22a2c5658a450fe21f945cc8b9d1e7a077c0458c270d9e24da79ec71509520f7c202832b00d207c479e8c270da21c342bc87409efb0efc4188f91126623345cd4f7595162b2c52284a7095a0f7c0f3832b15f201040f880f71eea0a1a79ec7150fae15b43a04ec79e6632cc0eb8a8b159629142008f45180e129c2548b9903720c3c1818b9f0116079c3678041126a23347c587b51f2539a6157832a9ccf0b54169835087f7031c1fd832c9853022c6168c289a43236c5d1497180aa27f44b84c938c5e03dc1c68f96985330a41eb4bf995162b2c522840518560f2469049d1916a15dc45d49bd837e12b24bac21d01da0d520ebcc93076a2be41d78b2f19662d1c799824908ee141c1bd89d1174626f407b863306a62a245218ac9088611140eb86330c09075e35c807712f625d45068a15133a258c01d8133026a031c0eb49bd99260dec1d78b2f19662d1c12484770a0e0ed457c8f3313a22e8c5ca89bd173613ec469864317f139067638354937b2e54124847719662d1c2838c9306f60ed457c83af165e3ccc4e88ba31cce26f45cf830f0f662b2c52285bf117a3cf478c49bd9c82092423b8cb3168e141c649837b076a2be41d78b2f1e6627445d18f5d137a2e643d88e691efa12aa734c8bf05da09d47344f7d959629140f28f659ad23c624decd0b1e263e2c1188721096226f279ec4071a1e07942554e67972a3904124847719662d1c2838c9306f60ed457c83af165e3ccc4e88ba30c861d2c26f8bf9951629144728b9717f21b0430d4e41849211dc6598b470a0e324c1bd83b515f20ebc5978f3313a22e8c4188e67173613ec3d588d30eea39041348f29173d399e418884510762e745cf830f0f6622d44038f1893a30efc5648a43151224447be8f3d0c6603dc1aa835305a2399c4668b9b1c261d2c27884ef13a206b47b24d299a5201da4e8c135026200ec05e896512ab255400349bd88ee2b245218f8b0e461c841018887110a0bf42ae89bd099227f44e84e679cce24d279eca8b15962e544678f3c9efb20c44998937119e23343578b95173618cc07b83550e9218227bcc6790cdd307e17e8055183e26ea793c94312923db268ecd1d07a9273e50889ce9c8320c441d883517362e7427d8ce29b270b34165835099db0a6c1ea4c9399662d1c5658a451b261ec47a28b2f1e4e2be41c08f850612324c45f8ced07be1014195806903e2133c39f4ced9b263ccc3d88f850612324c46188bf06062b2c52284a907ae0f540c88f7e99273e141878b9f06120bb46598b471b263c9c57c87b11e6633b45658a45192609dc7bc81cf0952101403484cf1eba1d0c5d187e11c81324e283824915922a245218f2715f233b46c98f330c6632cc5a38f45165e0e0407b87b106aa087414681f106560f7c25481cf026a00ec4b18a1512ea0d4c1688f85061e)) (q (ReplayFast.packedGroup 6 0x29945344a1994b2286250bca41142d28565188a14942728a45094a1194aa2842506ca511419280e5168a0293fb28e44fe49ef949a27ba543c44b19d1022e512808a9397288c4e5402b803200aa010ca1d00412a0e00e8f58943f0b5c79440438032010a01fc019007d010600c80408073023c01c4037811e00da01dc08f007500e60118038806f008c01b403b804600ea045ca1f0115002e005808a801b2a8c0064a7f951e003253dca8b001929de541800c94e729ec0064a6f954e0032534caab0019286654f800c942f2a1c0064a1594ee0032509ca6f0019284654d800c941b2a5c0064a0394e600324feca7f001927be549800c939729a400640818102003203fc07f001900c6018800c805f00bc006402b80560032010c0210019020e041800c805b00b4006405593960152003c9cb000d26fe4e589be9363272c4d8407793fa01da4edc9fd13b5267e4fe899e92df28344b7495f941a257a4adca0d12b527ae50689ea92b328444ac49a5942226924c5ca111315260e508898292cf28444b349e1942e280a4e2ca1713dd26ce50b89e09347285c4d14981942e2602477ca1511dd26a650a89c4930f28544d9497d942a26a24bdca15130d23be50988ee92e72864477407792fa01da4b7c97b00ed01564b9805492db25b402a495f92de0152003c95f000d256e4ad800692b325640034f4b871a31127a2c83b1ecd3c363178f0c9e171dfc6bf4c59804a3162600c027180133de04c8cf69d7f00c478547858f0a3afa6e7c5cd1b9d358e0188d629aaf25246ab4cd1902e33426e5c3911b953cfe4198cb49e271dec7894cc7919a331a784c0311e113c9e46a8f269e2323547884ef387563bca670c31b19c13cee3c08e329c1b24ec7064dc586f63712634c03118d1040e012810285ff024c17f41d58122075217ec09305f9082600a8208840b00541024207802a081a080c025020108d601382348467009c1194237804e08da279c02909e513d601484f48997005c26544c9802e13222d6c0950b5900e60088038806f004401b45af812a16ba01dc0110075033e00980ce9e53026c7944f33875e3d126fcc93b1bf1357e00f8d5e9cef234473b4d5d803e35726bac02d1ae931ee4698c7a8a0b00c428244ff806213fa281c0310a051406018850089b3007c26c40438056010a2e0c09d0b81039600d80e481cf006c07340e9803603a2189c09b06250c4604d8310862f026c18b41e9813207a201fc02b007d0106015804098c700c46314119805a046208dc02d0235047e016811e823b00b408e4241805e0902090c02d0241135600f84d4862b026c18a421b803a086a122c02f0489091e0178246848700bc12144db803e136a26bc01f09ad137600f84dc8433007410c4215803a085210bc01d042d084e00e82129e63006c7c14f2d8ada154a212c01f08493cae3198dfc9e530acc18a4f27863e3c42792c06708553c7601e81569867153c3374beb880e37a224fc4fd0eed09d6386870703ce19420ebc49f03ae11445d18a8b15961134227808b04ea2e845458acb148a238c4728b9d172e1c5c433854f0fae1f7c60583d318661a7433a449f97d6127c0eb845117462b2c5228275174223946ab8b969e37201c4834d258a9e1f5a67fc8b50b2e22f25f5c1d708a22e8c24f8acb148a2fac24588e5172e236c4718ba11a4a2e725f5cb9b173e2fac0eb8451174620ec24f82751742101c67f8b991f16241c4848acb148a221c47182ed173a12bc0ce8c0a99ff075c2288ba315162b2c226844f19fe022a690c54f0e2e219c3eb4cff9596291447188db11ca2e745d08b970e2a20342a787dd121a0a646184cb3807a14f261fc54f0b49127e7ab827583ae114469041d784ea2e0c67f8b9b093e075c3cc8f25173d30a627d86430a6909d66148ba31eba09d2614c275080e2e8461f8cb3093d09d67998c3f093e075c3bc8a8b1596291478e8f1b061e0c0c1848275173e1e3c5cc8f2d18513c6e56581d7187e3ccc24f8a8b148a12ac7928b9f0f1e2e640f28f1b1eca2e8a78dc8711e353c9642d88531ede2e8a78ecacb187e3ccc24f8a8b094e12a41818f1b1746077c04588671edd3c6e43788cd011606fc49a4f018d5e1c22659c8651e7530a63898c291e0220443e3880f10ce32cc1ec4f018e2630a47a58d589adf00f40ac4c3f83ae1de45658a45173630fc6b78405080601a45f5877d061e16ec7958b989adf30fc5cd81d70ef22b2c5228beb0efa0c3c5cc8f31095530fe0eb8f2717d530a639d873d187e133c1068068893f075c3bc849f18522e0c67f8b9b1f1e2e8c3cc8795173e2e6418788b5102e3c62699c8d31a6533fe3c481d69853127c6148407174235bc1878cfe9adf30a42038ba108062b2c522840500d2127c0eb877913a233fe7c88f1a985b234c67f4c29893e075c3bc8a8b15962914614830f06060c245cf8f1b185a0f543c78b991ee20a7a659c08b02d601a2614c49f03ae1de46598b4715162b2c52284a709560ed457c8f8d174630a479481e5173e1e3c5cc87131e3a3c9403488c111a6133c6b78b950e76356407b86330ae215f478086ef0c0a19bc7af4c298ef22e6c5f5877d1e7d127e0eb8c29061e2e7c24f8f929e97133c415449f98520c3c5cf81d70f1e2e647cb8a4515161de4616849f06120c0c56583d5053e1c4c7c24f1b97d6) (q (ReplayFast.packedGroup 6 0x642fe87430d46209a892c8530edd448e1cb8e22a243006c00f85fca23f12d42f9511d812a023c28e8ac4a2371a843528691066a29146548b70a23308043cb8722a22f16f43885115814e0392889c5650e49444618688b8992316fc64850d78d82435a152c94712110a56350868d177507b60f682a505292c6e3c78b1aa21f032c099510d818a2562885c5ab0ad144263f8888ea20f1fc444250b98b5622122eac0c50baa42e2882c62b0c05440e3cd825ca2030bcc24050ff8722360287ec2c5084143ee2e2868d0bed43e60658dd4a1ef25fc35e50f58d4e2422879c70b0e2216542e050f1840237aa4cfc20703aa267c4d350d593ca16b27e6cfcd0d4e4352877c6cd0d924032876c4b51bc143ae0118027152a080412d50e9812a024c44650e7813202746a6870c9997208466550e5a042080456a50e383ce0eac25450e18982144a863d0c721bb1c54406801d003e1d02869d0dd21a5437e00d801f148a1a842fe50dd813202742858710a1b71a8486cc5c30bed38860f386451c41435e34885c908d943567e68c9308323c0a0b0c0c502c20292869c099013a1c3a868c6a11211433e01480250c0d433634886c10e15432e2d6805513d9432626387f31ffd431e646841b151d41ee389907aa18b077c25550c38982430633d85daa17f0f847f350bd8c9242ee34685c520a5300e3218c02859f0b3c169825ca173040430250b784461d3285ac56d09ad42ce83f85faa0c71e8c83150b189d2144a857c96712d942b62a690ab8fba1f5c171829ca153138430150a791d62f52852c4d12141428e05d85faa143170c31f85f2a13f171434b85f6a13b420c0ea509b8ada19d21cac3951b01426626885f8a12f1ff46104fdf87c23f7a84ac3df0659424e2cc8552a10b42143375091900a1cea847c5cd0642232a71cc8d71c7142363d08713102e1cf2845c5ab0fce2212844c3df1bcd34be10e8d2ea10f41fc33a5085838a19d2841c96f1339420611f8776a0ff064c05480e4a0fb234c30f507b8f4630b283cc80d121941de26f851aa0eb07cc1975073901a1d02838c963006e146a837c5c91fe141b64a48a5ca0d71ff4549506989821472833cab700162852832cfef0e99418e3898d12a0c3043c46b8372a0bf03b472d505d8f021c9282dc68712be27ca82cc0a10c091c9e00980110e4e04ca82bc4d10e853fce46b8ff2a0ab043c0aa505389a217ca1f4c32b07d241460f98c16a09f1634301504d8ff6305a81ccee120722ff2825c8e7167d3e7e34b8905121217147cf846ca093131c6115047967620ec59b5045967220d459d5043819204da820c909120e208c618503f898a146281ec7a7185940ee06480bf2073368c25d8954a06f26cc5fe503591ce2f6a819c7150e7940c606680c51b4625b460d902f92ce088c816c03904b540ae5c0842f16ad40a61908a4ca04f235c2e490230c4a1b4c80650258c8e13ec310502389fa4032810c08f0126097a80fc2cf05a6095a25dc4bb0bb53fc646b8ff0a03b12d43a0501b898a1ca280cc83b16f1405e528880d102e296441a8a5ca02b2f0c41a8bc0a0272dec41a8b7c9aa71a746a943eb87d64046066832ca01f06fc255500d801600ba805c03504b9400e38988052005402638a88110e81401e01a851ca00b1c4c801c7a10e7940064068dae9fff08043944f9f883632a462e857b0cea3e7c2fd446d9212241423686709ffb166c7964f9f81523e7a7fdc8530ed93fe61cb83e89fef200402a8a0697ef235c5fb4ff595b22a646114ff38b8619047f8c10f0c3d3fbe113822317fd3fb61f0832c9fd71cfc39d82c304253fa640b88b29fcf0bec2404fe5821e0dca1f4c3e903fa0caa11bc25f04ba07ac11b4fe3901a3f8c78289049fc7208c38a8907056e1f643ee859d1ac93f8625a81f11ab13f7e17d838f09013f7622083529fb7168427f4fd9918e0dca7ebc3df06553f560b08c169fa7159c6d14d679f9a1aac3548c0b1acd3f46569800b13dd001e265800713a53f3e47388ed17793f3648289090836302a7e5c98b12f13f2626385da9f8f3f1c1ce839316153f1e588839716553f167e2838b072e2c9a7e2cb0b07062c32555c3e115553f0e47388e516c13f0614b87da9f7f10bc1f384809f7b237450c4fbb81c610541a24fb9838a05fa7dbcbc70f2e2c927dacc270fad3ece044859b0fbe2a8c14e4fb18f4e1db27d7c8e111ba2d9a7d6c031005a18827d5c59f0a093ea646f8fa791ba2eda7d2c43508822d0a7cecf9d1f472f543f58bc69f43238c5a84f9f838a05f27cec721178d3e6e3908a0c9f073e0c5e887eb17853bc600e8ef09f332c945e78de516ad3e5e00e801b068d3e4e47088db16d93e460e4811a9f1b133429b4f8b839204827c2c2150695010e04b80429f071f943f88bc09eff00241924f7d95fa03dc5a54f758bf206842f94f71863a171c4654f6791be3d964708b609ebf0acc3ec4f5d864a00b4017836e9eb301940be4f57803a006c1a54f29806200bc3bb4e7b8fae2a8c4174c71840231c26b4c347068a33a6160821495570e3c7114aa7885e0e142404aa38fae0ae43ef4a9f856a084a54dc42f152f0e146214a9383fe1c8a547c94b1ad12a2e3c78e7a94ff18a46c74a7b8ef6342a006ca5d001929de5248a7e94e7291453d4a6f947a29da534ca3514e529865308a6e949b) (ReplayFast.packedGroup 6 0x4712778c8c3118e1de47788a510efa1e5c52a8a2d0ede341c10e91c5946a470621d835086b746e451e800906b6299441881bf06f6239c4fe831f146a26f446d8a611a9e20c400488c7003e00744298a110e96201c3be917c937b137c00488c3119210ec1a9891b01da1abc300862514ed0d6e41881bf06f6002446188c9118e288c50e801f001e007442d886310c22154508808b14b2069c8e0874114a21df43a6874b09be26f449a842d06b6071c51a86251c2608c41a98a4901fa458a4dec0091379470642a8a590012216c5088831118e006400e87e1112222547788a510efa1c8c3a6821d0516280c10088eb22e946e60df8009118646e45328f4b10c6218442a808b14b2116c4de89349e97230c00489311266072c216835b209a116451a83b10116284c36e8f4b149146fe2ec832ea373002447188db11ce286453089fd100e3e2281ec853207946be7788a508dc706b461141bf80121b8c53291cd001206fc53986e314ca007c00d88c9235e17ea8d9c009003e006c46485fb11b629848d7c697234723944f746e3a346230c8df91b9238a007c00d88c9001206fc53985fb1dd2230c43086e3126126f636d88a391d227ba0dfd1a3118646cc4518a65037e4134499893510c6218444a89bd0115413622884571efd06fe8d988a314ca06fc633917308ae46fa0dfc1bf118e007c00e874114a2228c53291b30012468c50a805f00ba29848268397070628b4534830f063e115c21484a6a09b46bc0048a23143a0064007801d06560cb410081fb040603140668a2d061e46b43d987a9050e2904508821d098a1d4439084e3209906fe4518a65236600248d18a1511860f7c4838a6107da27f42288eed126624d42548861037e022a75ac1e70959228e00491b3235e468c50a88c700be006400e88a3072e0e0c5168a69061e46b43d987a9063e0a1c3d78a411422087411c8a51098a25443a6829d0e423ad450c48a3801246cc8d788c700be006400e91c111461ebc18787b30f5229441438a411422087426289510e9a1c8450c88310fc21f6416f829d063e091a451c00923462854463801f003a280c45183df065608048e7ca510e8220146a7c8e314b1228e00491a3142a46cc8e08a03114612bc0e791cf1426032c31c8d4f065e285c10087ad14a1473e8d98009234628548e08a03238e228e00488c7003e0074451874114a2080419583df120e473646d8a60a38300248d18a152366231c00d80191de229448d68a0304020cac19783df019628a40f384a902b2053c8e0864506d204828e3c1e7095d46b600c801d235946be4638019003a1de47788a510f2e46ba8d9c0092346285451e91b307be0fcc1f08a6113fa241c4038a59238e472e4718a64a39313ec52a51c7920e201c461805f1dda0a7c8e1808b08ca24d40e283d8a38b022c77684671efd470e3678c5aa383006c00c81dd038e053a8dfc8c3126624d44318861237b1b4404551b988ca11a47bf51b38012468c50a8a3d072646cc6c08a12a36700248d18a15147a46e45328393236646f43228a76a37b46cc51e88c3003600648de814f01da381c3578935085a0da41a98a34a37b230c0e78483085a1bbc49a51b3947a0024461801b003205640aa81bb01da46cc524812106d235ec49a51b39e8e10b48d951b980120e4c6c08a29237246ee534831f231d46e600d801908760d4c24180ed236f073c0a751b3803600648d951b5a31e29928d9c1592363073c24151a3a34646a453251af945a46b61878290a35720143a051a98636463a8d3ce071491468e8d186cb2346002446188c9118e24d4498883110b6218c4308a110116071c30f862509be14042948ef114a21df43a551a3a346002418c8a351186006c00c8a49234e24d4498886310c2022c22d81bd038e28f40a78389188a284a8d3ca4923460c6451a801b003200247c58f4b14520554377814ea34b218c430808aa3470c6451a831b1472230c216844114ca24cc42a88eb14b1468602f8019003a0a3414882d90629467e17d8256a33b08a412b519b9076221a8ccc9330dbe1b7422c808aa32f006c00c9054954f0bec553519589d239328c9c6b314c946463168dfca31f239c51c518d94d20c64518518b8452280a8c4c7f10019461e61a820303f646160669183898e460625f8c16a2ff1f843f8917d8e8229428bdc59b0ce945e600d801903b6042c0a75177838611aa8baca31063627f28b9c009082e101c192517183d21bbc0de8934a2df1ff41fa88faa1b318f486c516d84061c8a8b5c811101e01a28b4c3df0691459e274878d8f1a1d428b2c4e90c61458e27784f117fd458620e841f00d131be4838905083a107c6374d2b920e241439e81a31a5511ee23d8130a2bf103c2088f0500d215ec482515d82e619d28adc62d17e5456607b8b08a2af065c1ed515585720f6a8a9c201164945461eb82b707b9453e0dc8708a29b33c41ed82e11d8d452e107873ca2930bec3cd888ca28f23148a2d11f0e41450e3c98720a2830d4c89784391dc144fe0df81e8a27b11841ea513b841e20444078343068e067c0344c1583f630527fdc7171ff544e61d88d1ea26f21bc49c513583820462899c58b226306dc5fe512f86a60b441aa512d89c2181a895c0bd0659335e2fb85f90346335a894c7b1007a14ea893c1e702b132463d68c9109a2))))) (q (q (q (ReplayFast.packedGroup 6 0x6fc00688c31192288c50e800f23fe29dc30f91d70c4e190c5098a410b5616a45fe8c2103a603242418137031e14442f151ff9e963dfc8e8835323b2478c52291ed14462874007862b23f647f46d18ee10b0a3bfa8fec55d0abe176a8fdd1f9090606240c285dca3f3063c0c585dca3af230c46491d6a3b303b446188c9001203fc07991d8a2eb0f941f89174a3ef087402f8019003a0b241128231062a28b452a87ab051547c68448480a3db47440048f7f037e003417c91ed090147467a591d3118610b48e88a6523df24f449a518b819a17724a8c00923161e8c4a88a10a3a300248e9834d08764636537917311ca27bc8f2869123a53d2e00491d3231a3d2c4a58a6e9e9746347a58a650d5e00247bf88c30036006423b843b11ca0d4c37a86ed13de03b48e88159199e284c5248bdf1bf9463600486af037e00347bf8f4b14ca238c50c834d23a605848d788c914462874007918d0fc2203452891ef1cfa242452283df22e628f421d91eb06a60d4448d84830e461c8442081ab03d612fc5ff51ef8012474c7a58a6511ca1a444f7518d80121abc7a58a6511c628641a691d3118e241c4829173231a28f43eb843b1062246a7a5cf7f23a600240df800d118e017c00f801d1e961f843a08a510fc628648f891ef120a46343eb87dd10da47d61e4829ca31b01848c651f1a3a6231c0308907121a248c3eb918d8b3619742a8504d927e241a7bfc34d23a600241bd918d070629bc51891731ead3d2e004834d235e06fc0068a23143a47bc8f8842d125e0d4c7a58a3d1efe47ac443888f090e12042c381ab030e3b844cb904d03a93dfe1a6892f1e9628f400c801d001210b41a8821d05da06fc00682fb145a0a1c1a981cb069a413451483b31efe118c8f9c6cf0115413600480f70d9629da7a5d1d3209a45cc7a58f56a3e347bc00491af037e003446189331062221c6c985a310621abc0048161235e288c50e800f23c61b443658a4501162924438862b0c0a180c50880ff1c26458a8f7c93d23a547b600483e307de45d28f5c2f31cce221a8e9c00914c223844fe831b142a0c7c51a838323a646bc46188c9118e007c00e91e3148a236c46f88dd14ca27bc50c86c51b4a28f41f9832d11f6176433c87210ce219bc52883d10e821f1449c51e98e1a45e617685a7111d36964618451128a1b1449a418390e2022a0b0d179148a00240b08a1317be060c5348319142a02f46d2831f147230d4196867907be0fb41f08a6114de47964a58908a2f300240c18a69063e28e4464801f003617ec3468c3d91da27ba5efc0091192007c00d86270c7246a20b0cda50012060c5348319142a0c7c51c88c9003e006c0b08a3d07c230f42fc8bde987b00240c18a690632285418f8a3902c228f41f08da50c962f7e61e8a4482c300240c18a690632285418f8a391192289402f805d0036006403083ab03ce45e47108159029e2f7c52486270c9605826d2c009030629a48f28627144a017402f8061063e0dec8c68a6f063228541cc8a2922f22f7c51c88c90036006432281e70c9629240a78161948a03b461a81611b4a381a8f3c23908a60dba8f2c009030629a41bd918d14de0c6450a83991452449e00d8019224d36964f786791b49060e004834d03060dec1c4838314de28c418d8f57147245cc8eec8e114c1060e0c180ef1452002407e8a7701da002446188c90c8a187c66786cb13de473e4728a648307478c522818323ba0d4a0c1c00923c62914463801f0036006400e835306aa10b40c186270c7218ac31a8a2914ee285c7a38a650876110453789fd03ce0c6c0ac8a15076a0314501832f040208a45288a550f461cfa0c1c00906a610b48f18a45239e2994220844513fa0c6c50a80c5014a177c197832d03060ab41ef8c351446003c00486790ac6368c484898f14c219f40b351cf918624d47a386af239d478e00488c9003e006c2fd91e18d1a1a8477851df91be29828c5c0090f461ec48c58a10a35f00240df800d118e1de43c791aea3bb00248ee8a65128a24f451e8a61085e27f418d8a1507e630f28eed1dd147a463421d83531186232400d8019001203b407e80ef14ee28a4322861f0dea05428eec00923b7252c8e651d994ee28a48ebc6450c3d475661081b517f9474e00481bf001a231c8bfc01f003a45fa8e7c60514910d765188a2907623d5a0dfc009037e0d748e2c94714c13b761018edca377239c532518d80120e4c1c4918c86bb0d748dcc8db14c946a62fc8a7286bb25040df435b85361f620dfc1bf14ca00241ae8a6106b6230c4998931039646a436c808b1dda46ce4708a38a3530024778ca61137b237c4f7435d86b6230c0df8a65126624c40e5800923861b1404589ef1dda0a064768a38837f231c00f801d239e06fc1bd91b9147a0d6c778835d237628d421d8351235228d41ad91b9147a06fc1bd8009076e46cc14087b30f5229145208a110c6a131439087e11172169c2898749137946ee004837b06320c7c50a8a3923660f845558a45145a36041d68a2886bb00248dd800911860d6c46381bf237228f41ae876f14220dec00c801d0876238c1a88a19045228b414582ed09020f7c8e283b3142a0fcc78d8a60a38b0d348e251d181da0d3400d801902a247168d483b88257073c076801b0032189c095815114510d761bd821d06ba) (ReplayFast.packedGroup 6 0x2453091a92426284a90dc0092345484e0048a61077e11dc9098a732346486600f801b242f1a5c90ac5c50bf5484e1c180cb1b020cbc1569211819618e4511800f1c3e177c0c78563241f0ff4906c95f1381482e33c86a12413387c52251a9876a46a2902cc590c0946a664f840700360064004894b03ce449c254814f0c8a113c0905199801229cc32590dea2eb1e946ac4ee98b863ba27c5d1751489327e8da835d801246645308c9f128a0d724abc29b01150d760048a3512ae481449988cf1f16002446088cf149246a44668a110d5e37f41ae8a28a35f1b2c7958a48a33328d48d79198a40f276427a519992ae481449f9199118224cc22c845b23e546660048957240a466452486af146a481c50991a91bf9466649f88cf2331481e0048a35127e48143578957240e10b449988cd119e28445248f8b23520d760048d8f06b9481e004893f240e24cc228845908b628e404586d91879481e3578a23143a003c00488cd119e284452491a906a20d4c118822f01fe03f48b18602a40b255c51a801b0032002400e8945126e10b422c845b12623a344668a49024246bc508824706a20d4c11480f7145a28a41da8287092e053a8f4c8c112613e26278874a993f11448d94957946a3e2464f8a310012116c9028a4923d2255c49a86db038a27bc603828092af058400d8009003a23348d7834714220ebc1d88a03142608a44ab51e9a3d228c2902ca3108b6233c36f893523d3058400d801d068e12741a44c9f80123e2422d8c9f14ee233c36f8935127e298490189bd02c200242e488e113fa05e48f48676a407237452c4d5b8ef2007c00e878f0f06356a8ffcd5914a9478e00488bf119a478c50851f780c21f142a951ed82f219cc8f4c7d307b9479601d8132993f28d47c4800908b620c44a286d1126a22fc46088cd1422478c8d48c9f14e63ba43258649142645945204c9f946a0e0c70981df0bfe069c5118a1d001e00248f28c9f1426047407b80cb039a44bc303815b014a458a64fc01b0032193c52084e90c0e1d4c0768229193e053a8f2c3831446287400d8019001e1c2c33c8e1f186a28a40a880ed225e458c30351a9803e006c00486270c5646a28f1c01f003a1de43be873f14a147662748a40a31b1e4c8784f899f120b8c4368a5902c2002446e88eb14c247644fe51758c72284a7c4ca3500be022c43085a310de21ac123829f1f1200245088a591062058402f806122ea46344158f5723b3114420383d4a3a7058400d801d082e0d228e8c6270c6a437a8d7c16106f60e0c8d3cf971461463600f8019001200743a1877911ba29843a08907117e24d4246848b050e45f67128a02a2eb45d452c4f89811621ac52c886100c2017c4149175001223744758a611f1227f28bac009127e45ce46e8a609eff10041ea4f5791d628e27a5c2dd06250cce076810f234d06fe49f91ba82c300240b08a69063228548e991e3148a3d2c199890907be06fc5098369873236020dfc00902c229a48e9831f0632017c02e8f4b0666242421089050fc2478c52291af037e003400d8019075638840f38a49029e03b41b48e07095a1abc8f44f4b8012058453491d30d2227bc18f828086670c7c51c91d3127a46ea0b0d1d30012230c4648a251efe3d2c8e8835301da0ccc537816114ee18946b18f5714c9358e49f8d629eaf00248e9834d066646320b0d1d302c2189c31590de993f0ed4516498d90821ae448d416180120ccc53791d3069a45cc0b0867923c90586004833314de3dfc8e8835301ee28a407691e3148a176c0b0835d942e006c00c81e70c9e05420b0c0091efe47441a980ff06ba0d448e98161235e06fc00688c71446287400f800f003a130426284b714a21cfc3a0880d14b23cfc52a87a5140608941108c1b12b2368c4bc82f70b5220dc446435d86ba063c0c591e3148a26345248bdf8c5617724c6cf7f1e9647441a9835d031e062c8f1898d01da475a4c6c009148a284c5ef85dc8d6f252c6f4435da3a60d34004833314de45cc7bf91d106a603b41a88f4b1186232435b91e3148a0d741968a311eae0ebc1d88a03142608a452a80f714ee18945ef813709f600d4520435d819a03241ae46b780123dfc8e88353025606240c285dd23c629ca199cf7f23a20d4c8f18a450d6e0ccc4c68483025647ea4c6c00922e9061e243818709011ade00481bf001a46bc7bf91f723a2478c5228351043a474c463801f0032007435b8885111e0bb417d8a2d0516263452887410f4a2034508883314b1263635b91af1bb11ade00481bf001a231c00f801d0fc21fcc8be4333801206fc00691af1efe47dc8ff8f4b23a20d4c8ec91ed06a208741a691d31186288c50e8019001e00744af8da3131a27cc7708c9f05da0bec5168287240622143f086b714ca24f449a890707860ccc19246b79e96480c0048f7f23a20d4c8ec91e3148a474c47881611236239c35c86b713fa040c345831b1c3e2852901d1d3001206fc00688c3106221045329201927a24c264fd1f723a200247bf91d3235e06fc006888d111e120442087e107be327c53251ff85e6399c44651f780123dfc8f18a4508ee47441a8835323a646bc0df800d118e007c00e91ff05e647ac8fb848709021f84520812b07be1d044868a510cf237d28ffcf4b00123dfc8e8835323b2478c52291ed01da)) (q (ReplayFast.packedGroup 6 0x420c8088a4114462874007901712c6259c77084e50c06181c2c280fd0a26130425b896d12aa0fbc0fb832aa0230fc480850178c56288c0078009202e0f7c1f983ef14c2308449e91f6a10729043bc87950f121e645288a5514ba233442d87130eda13fc3679069928224c280bc62b065a0cac0628a23143a003c834895503e607dc01b9016a0d3288c00784b709c2176c28985190abe489401b425185da087400c801d0ef209441458a2c845744cc51489b90c9e290491a8a450c5628d41ae8a3d06fa288c50e843b06a647ec07f906923e208ac241848103aa364c841422b946a18ac1ae8a3d06fa47c4004843b23f60d4c07f88db14c2288c50e800f07be0fbc1158bfd184247de26085db0cf224228f8c6b923031394301422b86ba28f41f783df001228d41be862b087647ec1a980ff11b6298407e83512266288c50e800f1b26399c11584871236238c0ea86011432265c4cc8c8d1836308452884bb0f2a4882834c00911b62984193835d146a28f41be843b246a2914004862b06a603b400d9133145200644dc8703029e0edc12486f701fe193c5208947001a356c4c6906905e647c48f55069a3f6288c50e800f17fa3b844b18997006e075424183ef202f30848fe9068937348d452280090c5628d42ff913314520d7451e837d064e288c50e801b0032003c00e9181076e26e446085cf23ee299421d835306a247ec07680ff043a05440e78483090e0f7c1f983ef05da364c530828b0d2237a44a38779121a00343f0898d17fa30848fe88851bb2405a8fbc32706ba28f451a816100be017400486c523ee10b42178935127227f449e842b07ae0f540bc923ca3ef44cc514835d147a28d41be832700be017400d8019001247dc49e8a6108560fcc2419239039e05428fbca35226628a41ae8a3d06fa006c00c800906a603b40a881cf09060f7c1f98de914c126e6193835d226628a42ff9181076e092491a8a450c5628d42ff913314520d7451e837d1446287400d8019001e00244dc91f702a203b40909239225e0d543028607034e0f7c2c5832d065625e406281eb135a458c11a51f786ba28f451a8009039e370c8fb89fc9b870df42178dc2a3ef44cc51481dd039e28d41ae8a3d06fa058402f805d001248dc1ef8483085a10ec532893d23ee05fc1ee923b126e48f6171808b10d60a7a91dc01f0032002435786cf0de6180c04584df05c614dc7c78a4109d228428fbc93d0d221b14482866f0e0e24dc2cb91f6a46f44cc51481dd039e48d45228a3506ba28f41be816100ba0064004801d246e120c1a9835123f6121c1f780fd01fe08741768d9305161de491d8a65247a0f5c1ea817f1bd21a4437a866f121a1f346a7523d94ca48dc1ae81611446287402e800f00c20024239808905c20f6c0bf8de90d22251c37a866f121a00342a987e1131a41e45fe8a511bb2308291dc1611446287402f805d001e002449e89091bd219e40bf83d707b6118c045829f0b0230ec81c822f142148de1ae8a3d146a058402e8009085a10ec1eb8a6502fe24f46f449b986ba28f451a837d246a2914315913314520c9c5118a1d00be017400d8019001e0024530842b07e60cb419580cd247205440e78483091225ac21d84370872299491b88cd23c628446458bfd1dc230844dc868305fe1fdc47d5239946a17fc1ae8a3d06fa058400480ed024207041a981c7085e0f5c4fe5237a26628a41ae8a3d146a0df40b0805f00ba00240e781dd090610b4217843b13fa29941eb83d502fe1b1449c893505c61bfc14f8c33011548d68998a29246700242e8864b233229848d7d1210d1a26f28c0c01b003200240aa815903760482899ca3506ba28f41be8009235e19e48c08a61245629cc9188a490c6628d48d7867900120d7451e837d230229849158a732462292407b83f314462874007912b06560d4c897835503d644843038dfd0c9244cc520912d12a948c600f801b0c7a170c2fa52098d82333c312864309be40fc520518180120d7451e8a3506fa46bc33c920907e20fbc1ef8a23143a006c0078909121a24f4532843b06a60d4407b80ef14ee436452280cb0c720cbc0f592290bbe158c8c052099446287400d800f00123604539912121b2189c3248a49148203dc895832b06a644bc1aa8607225a37f40f58955226546be9048009003e006c8d789ef0b8a1a342fd51af946a48cc4728a65235e48c2919c00900361abc9188a650d6629dc31e90db239948c60048123064e0d748ef922f8ba2017c02e86a121be24f473e8909118247a42109171126a1c342318465245b165c045522b87e63602913cfb901160b8c1ee51a98262073c3854eb98fe223ea4a8c6371d710d761ae8a650012254451891d323993e6e1208776993f1fac7cd4951993e28d41ae8a65001246a44a891cca44b07f461051ff803e00748ff49518012280c9128a51003e00744a891ff8ef21e2c8ff49518012280c9128a51080e489c914894912a148a6528880d1a9d254600f801d0e861d0438a871314b225443dd522794a232346a75225877e236c100879707064464197832b2227062c23b8a23001e0ac41fe89c3222625c28d4c35d14ca236c8d4522385be0a7a222c44501e60d4a910c4c30abe144a90fc3b5224d487600f80190b7e190c29f5213803e00743d78742a35328d464f835d14ca) (ReplayFast.packedGroup 6 0x26ec3ca88830596492417f8a45049e13142d7c51d0a32160c2d7524d987a0d7451e899b146a00240958627248e12041558795090608ac5188161003600749258e490986158428e824f145a0d1c1d98a1302520d4a724c009248e492c1ae8a3d187a266c24184811c924924539524b946a30f44cd8350a493288c0079249184226ec0b0801b003a08ac5188347110604ac1ae82cb05fe092432583baa49304ac1ae8a3d03a6192c5144e499c9204aa923c22b22d328c40b0801b003a45a24fdc7f11b29220e004835d147a266c51a812b0c4e30f41158a3102c2007c00d801d1ab60d1c1a483df06a6120424182fb145a0ecc50980f7025229dc31e8643148a29044fd8a551d2629442628d95110614724fdc12b187a00241ae8a3d146a08ac518899b06a6058400d801d068e0d241ef848105f628b41d98a1301ee29dc31e8a45090604943218a4101de074c17c8351045e04ac3138a23143a003c2ee85df0ac612dc60b499b845628c40b0801b003a45a4004822b146228d41ae8a3d085e27f49218a6108762994216816100ba27ec52e920310aa25049238937133626e2923c941237a24da8d5c01f003a46aa4fdc87b00120d7451e8a35025608ac518842f13fa490c530843b14ca10b40b0801f003600741a3917f0cf2478c46e88df143227bc4fd90171452193c32591ed0766290452289391b2a22fc4668a510f761cfa4fdc009045628c451a835d147a10bc4fe924314c2237c4f788dd143245fc33c8161003600741a4887b08762994216805f00c2048c80b9247105e47b449c88bf118227ec3ec51ed82c221ac43691ed0115491e0b0801b003a08ac518834706ba0eec51e8a3508762994095801f0e2a1cfc3d89247194617242e28650a48f04ac46088cf1cfa19428f1c00923c545fe00488fb1d7223748bf524382c2006c00e9241881a0d22828ca1301ee0d5a4fdc3cd0ce104ae1ae8a3d146a04ac21d8a650012414449e894114c2003400489fb23c71f943f8917fa2fe286438a8a5093f700244fd822b1462058400d801d06920f7c6ad8a3506ba28f421d8a65087210dc2168a23143a003c47d901711ba19e449c8a19224220c44328a45110a221c50886850d060be43a58c210b062ff24fdc22b1462058400d801d06920f7c6ad835d147a28d421d8a65087210dc61e8a23143a007c0078009117e230446788cd22fe17e45248a1111f6291431588df0d0a1a0c6458bfd1dc225bc610899713f60be435f84891e560752828c009025628d41ae8a3d085e27f421d8a65085a08ac51881610036007482888bf23c60d241ef840d14c2405c49b883111ba286442a800d22fe221447d85a70cf21c1a8dec6cf237904ae0958c3d86ba28f41c48a34825f288c50e800f0ea21d342c68bfd1842131c39085670bb604bc2f0412b946a0d4c1a8821d01da08ac518835d147a058400d8019001200741a3834907be120c24081cf02560bb40a88a13077603dc092828b14ee3ba4522924114c210346f18a392486172461e52438012490c61e5245919e232a921c01f003a1b0466790cd0c3a1c2445f88d3128e23fc29387410f6949060048a77247e27bc66788cf237148fe33e85dca47b0df4696523b87de0cac91cc2a7090148de06280a4a46b19042e185f8a45b1ea43b7522986fa377a90dc29b07b944ce3208ee8a1072694103422b80be0174193835d210610ac9148a65001208ac53b88cf0d9644cc514922d246a486a0c1c86f030548d61ae8a3d146a058402f8009085a10bc4fe83d5247a24e2916c645003600640ee810d02a1486e51a835d147a0df4004908314c244cc514822b14ee39941f986450036006490d522986ba28f4004908314c20fcc8998a29045629dc3228a3506fa006c00c843b06a603b490dd1b102a1420e8418a65001208ac53b921b0d82468a90dc35d147a28d48418a65087644cc5148009045629dc322837d0036006490d8947001a0d4c0768151039e1bfc24183df245217248d152298012187c30e88d309be24345088a7b2451486e1ae8a3d146a420c532843b226628a4004822b14ee19141be801b0032486c46088d31422238c1a98a1901da054430e81cf09be120c1ef8907191a201c5288a7b0019489e16f87d8a437420c5329133145200241158a770c8a489c667921aa44f0d7451e8a352106299421d922586fa39928fbc2e908e5420e8998a29001208ac53b8645119e1b2c49e8931126a4144174908323ee04f4086922d0e1d47de3228a25003600640a8862303ba318a841ca35226628a4004822b14ee19141ae8a3d06fa006c00c8e6502a941461ae8a3d146a058402e8009085a10bc49a893313fa1b3c36886c5244d405e0b0805d00121b3c36886c51f72022c4f788e911da28644fe89b98536118c1ee499b8d8a3ee237cc29f07b508ae91a8a45146a17fc8998a2906ba28f41be89b90c9e29041158a65210640446df86f9086e364c24381d51332266c4b390169b7f0df46df46f986ba28f451a837d246a2914004862b0bfe44cc51489b90c9e08ac5329083202229041938a23143a006c00c91f712ca2ff427286030c0e161407680fd0a26146c26084b7006e09241db814f0e061be4828832b07be0fcc4848a60a0a3288c50e800f03fa41428fbc35d147a28d41be9235148a18ac2ff9133145226e4327822b14ca))) (q (q (ReplayFast.packedGroup 6 0x43744e38a6111c2112271fc60f147a00241288a030456003417d91ff02c2006c00e83df069228541f98a6121ba38fa115c009003e00747ab822a884f04ac02f805d08c2119c23484272386022a7abc2510e2a29643a2812b133629947ab8f8b117e04ac0b08933126a469443181c91fa7090c1bc4f8b801224ec8b94f5788c23d5a3f6c327147a0024501812b043a392421687ec9c9304ac0b0837106f2043c1de4a25825610b44718a650fdb118451c83e10fda36d2307c00904a2280c4dd91ff0256007c00e860f14ba28947248f8b117e231438a874b0e9a29647e987430f5a29042748a772036414622b91caa03708740048d5b142a04ac0b0801f00360dc41bc83ab01da284c01a8133019629cc31e85f89fa7002440b91729f1700243078a5d003e0074115c741235608aa724c60f14ba04ac00f801d106239243a0873f2356227c52c884514ca23447e94e49906204ac45f871514b221145328c9192863f4a512ca250036002400e86271c922924317862b142e32445394e498c4e04ac7748a450c7228a41d591968c1f183c313800904a2280c8ff801f0032266c80d8a651f161d2c2d384df0a1e14dc50b460f801209445018d5b142a39248ff812b02c2266c532845720363e2c3a5874d0b4e08741b883790756183c38a8a5911ba23a453089ef1cee1b547c8460f8012284c07682511406089c26f91ff137642dc43d874502c2288c50e801f0032003c00e87410e7e232c3f087bb110e14dc127860f0266292408d80bd20a1406e724901aa0a3069c8b14f8b8012094450189bb1ab628548ff8885111a1f848f18a61127e1d34483824b1fad392609588d11ba7266c5324d5b8256058400d801d07460d1a4ddc16106f60e5c8d3499b8012238c46d8a1921ba2982128c12b003e002400e899b1422094453783a920e600346ad8e490f6229044dd8c3d149213a479f8a190e2a43743a08a610fc2374c76ac8d12371374e09583a9003200747c58ed5050d30f631e8ee8937704ac004825114de0ea4839800d1ab6266c5088c3d1c921ec40b08a451ba636b446b89bb021e371e1b98cdf08ae46d24ddc12b0012266c508825114de0ea461e89bb142a41cc0068d5b1c921ec45228dd31b5a235c50980cb1b8d36b6520801b0032292432884e903ce36b43034dd38012266c508825114de30f4839800d1ab604ac1d4801b00324144514919702aa29240768dd323b2181a828c00904a229bc839800d1ab630f409583a9137628544cd8a1100c2032c6e98a4122ea29242748d8f1b163cfc30386af0cf2286407690dd23ce298491f89ef20a22304337854f0b82022c0ef8708a2eb04ac004825114de41cc00688d720a141ce09583a90f5e46b2828c00904a229bc61e89bb142a266c50880cb02560ea46ad8e491b8f406c6e387e123c629844a58de31209371e09583a9003200747c58dc6a03704ac418883b14ca25147e9c45712653e2e095816105da09b44438d6d10763c5622b8a649c9300244cd8a11003e006400e87430e7e0a443f0871505da38fe52c8833110d374e00f8019003a1ec43a182910a7e1f848bc4c3d82560ea40048627146a465c7748f8a946b189c5248633243e28a2128c009137628541c98250937704ac0b0801b003a0e941a342518012266c50881610036007412883df069228541f983ef07c2298486e8a59146a00346ad883313761d3251ac817242526ee10e800914b227f438d8c3d146a07ac197812b02c2002447188e9137528d6124812b069a28d4668c9ab046530f652c812b02c2017c164829f11c644f45324a35843a00244fe8249025605844d1820711c623a419789bb94ca27bc468846124320dc452283ad0196284a17fc2d105fd220e0f5832a85ff0b2c240425188ee0024128800d05fe298486e888314b1266e00f801d22e9220e004800d0256058447588e311d227f453289ef08c2490c4689219142a29146c08a29075a0dcc8d08f27021e1ec45088a491e7e29021aec71520e50bfe095800922fe236c47088df0cf2237453289fd13de2864468901708c247b449c42518012484c402822b902e0bfa095c161144a006c004801d045628c44418a5d025629441a48251145a484c668880505ff480c530425180120944508899b146a30f46214251825629444418a5d003e00743d08d58825700244418a5d133628d461e822b14620d7451e8019003a491c24082ed05fe285c78a8a4902561ecc4dd8291043a0ecc828412b86ba28f461e899b001204ac923848305fe285c78a8a491c92120412882ab1406374c1778a451c7e3f4c3278a289fa7266c51a812b0c4e30f41ae8a3d1446287400780f703a23cac1ab86070b1608847708fd320713c56321812a9c93266c51a8009025630f41a980ef01fa28a43238a769c7f04ac3138c3d13360d748fd8a3c84a3002417f8a17187a0d7451e899b248e1204176888314ba492c10e825113763c545014dd3825608ac518835d02c2006c00e864d1c7d26ee00c801d0f660a2a17fc795249a26ec6e982fe9377491c9268795187a0d7451e899b09020a9c39142ff987a0d7451e899b248e1204926924b05961e5424188831446003c7248189184226ec92482ff148a092c80d524d987a266c51a8351144649342b3800f187a0d7451e899b0256189c92384810556120c0c48c2113ce) (ReplayFast.packedGroup 6 0x5848de924914ca118449d8373126624d40e491a4a49300249218a15028229449018a45181e04ac00f8019003a49243f08d952232285c51685bf051a08f429c821d1422137c77b52498012490c50a8947240629144dd8c0f147a04ac0b0924906e610b422f845d0902022c1768cfea493251c004924913de49363488904a49303b49248a4924971acc3025249828229440958009243a043c52090f91425491e2db88b2a37b002453091bd237148ce3f58a58a43f042c04551bd928246f2607c01d02c2006c6079174a06323cc2ed4c0f937600243bc814114a2480c5228a3d143a003c6078a5d206228b43d987a914822844262872118da0abc0fd85df018a032c066921f0ac2159c25d851d1836258c01b521f944628740078c211b46259460d803709c61462818c7790282294400482011b42285c3d38a1120ba131c7c0c4bf028229441008a23143a003c1978edf019640c26d0c1411b422942607c9bb00121de40a08a51147a04ac0b0887b1f02280c3db820105f643c455588d504ae28644fe821d0e2e0dc422f845d0116219c6074f8190f626ec0048779240629140a0812b02c2017c00f8019003a487c50887b51f0245cc1b68371050e234446b82ed062a299404480851076141408d888d0b4e193c29b436d828229440958009043a08e41b6874d1e2620c453289390d5e0724199808b0dba3e427c0c00910f6487c508814114a228f4095805f0036006400e842d1eae0a1c10e836b1e2629942308a3907c236042418a29039e3e0290fc12b02c2017c00c801d22fd46f6095816108c224cc1b8893505ce46f2909c4611265480e004920323c248c2901c0092466480c5309213237204ac23091b2a42700240a088dd143204ac0b088db14ca23441b983711f22087449a8939128220c44328be10e9a2842901c00923a22924919812b02c2007c00d92190d4227bc2fd88c123e60dcc0768f91232718149179192a3e7002490c89ef025623945328469245e119c8f951ff88c227f28f6c93b1269478e7118a02a3b30fcc44149bb80120dec8e88a1513760e4c51e49bb801226ec539837b23a228541cb8a2d073247645144d4991a235228ecc64b243d47460b08f96a36f112c8c7422b825605841b980ed021e3a145244183830608aa8dac5a3011546ae42b87d69e2b006400e828d043a0504528812b001200348d08f131e2945e67c58956a2e70504528812b02c20dbc1b9821d11a23c4c532511b880e28e4095816111ce29944688e7708ae0dcc3578332937717441bd81610036002400e917314ba26ec5089179223629ba8bcc37b02c2006c00e9178a34f04ac00d8019085a0dac8db848493770dec0958019003a26ec51e839d145a1ea411e828c93770dec4dd8a2d0f5246b28b9c37b0256058400d8009003a21ec8b98a55234e46ac7888a03072e437a8d5c87b1ba6469a607c12b11aa05841ba877701da137c27e8c0ea34f0dec095816100be006400e8a3d073a28b48bfc23d1e223d5c143517386f6058400d801d22e628f48bcc39322eb0d1c51851738ba20dec0b0801b0012007488dcdad14260e6486fca3123a60d045308401236536b609580191c42449c3278daca1bb193c89350738cde406e2d187d69f1721ac36c89389eaf0b6c18a4e3f9272225c49a4dd38256115c22591b4944b0eac0878cde9337043c3228cce9057118449c466988ce11a4045461583d21c3a128c2e5048508ae173824282831854216822b0282295400e801f1ab200243d0800d04a2280c4dd812b1336299422b8fe714791856334801f003a050452a87130e821f846ac87a3148200243d0800d025623541288a0323fe058402f80610c2a20c43b08f4b06e20de4512882b1336356e4328a64944b03b44dd812b00124744443888505f6169c5378d5b0756252c50a8a13006a04d409981cf019612ac53990df223618f47c8870c8cd3050452a8713025623540b088ca8c2b050452a8713003a007c6ac87a30c2a19a451c812b11aa28948dd4c0f8c0e292230ac12b11aa0584044823f0eee0de430a84fe8cd319a400f801d0282295438987411ab21e8c3d0812b11aa09440b0805f00c20f741eb8c0f10560a7c203840d01120b7c3bb8e4909fd303e334816107ba050452a812b11aa0a6c4cd8a65144b46f449c466982822954389812b11aa0584465814114aa04ac46a86691272374a334c05d001219a47dc422b8012094450191ff137604ac0a08a5511aa007400f8d590f421e8c520816100360f7c1a48a150e261d041158a1921ba29841f98a6f07da27f422583d500be0a6c1898a25128a374a512c3df0256002425383ab142618ec512422b8012058400d801d07be0d2450a87e1001a017c03087bf105608ac537894b1bd2228a512c3df0256058400490e30956284c0e78035026e04d419480ed04b6183e10e8378845704ac00482fb07c2221c4fe8831106a2994230893d1f1d05060048251140626ec8ff812b02c2007c00d8019003a1d143078a3d0456003417d8e3f0fc21d043a188bf0e2a1eec52c850710661f9c446874b0e9a169c2c184df043a089c29b8c0f07be0d2450a8a2506e20de40a083bc981f288c50e8489090206b46074e3f8012094450191ff1376183c51e822b001a0bec095834d1446287471f888709121204419883b107a20fc0d68a1912de)) (q (ReplayFast.packedGroup 6 0x20ec8b9821d01da0a1c92582ed13de221c3f0924c981f050452882011e761f847eb890686db05045288019003a31c41878a41050e13a48de433382563b540dfc22b025605846078a6508ae0dcc1b881bf128a24cc49a81c9030506fe0a08a5100120584115812b181e299422b8f11142206fc638800d0ef60dc410e8373066623c477b84df06da1d32638c7b323590db6418814114a21df4095823900be007c00c8061001221ec1b68833105e29cc50c89390392022c90186dd0a6e19347c84c0f91b60cca334cc0f04850cce115800914c20ccc532918f04560ccc53286690256337c54381c118e10cce095816108ae39dc19981c906e531c6004822b037e04ac63886430236337c8c74c718456252c0048a1323a628540df89bb0256058400d8c7119c60dcc076811b21b629140658de32351338e4a5800923a628540958453011616cc905870698e304ac8db812b02c2007c00c800906e60dc408d86190d9214dc04586f305b212b2334c1bf21ba08aa199c12b02c2115c73b893f06e224cc17391b484db486453941bf84da291400481bf0cd22924115812b003600646388dad03ce29540a780ed06661abc6718a611cee299492589ef22361ada671c22b14821de48e88ce323660504095844b1e4e438c4a687bc99c723c40a08a51098a002450a822b0256017c02e842908963c9c65cce31140531c61368a450282294452084c50012177c0b0801b003a284c065917493833e4c5304669948209b45228009025605843348373021e284c0b0801b003a27048ba4c0f85ce489a4e0c14121f22942334cdd304550d0633e85da84db30f4115826d0c96449a136c009037e0504115812b068219a408d8f9106d607040dd826d150e29848dc89351272250c3b087b484db00248e88a15045626ec0a08a510256017c02e8a3911ce299473b8a61085231c4252826d145919a6115812b02c2371a1a0c12b02c200241b8837508aa046a0dfca4104560504528812b02c20064004801d0f2a06fc516828d047208f48d6821d142200347898ef71e2a2994274874d06e629dc418811701161b7449c41bf8456058400d8009003a437c52081bf137605045288795045608041a08723028229441008a410f2a04ac0b080090fc219a452c87eb14c225244e08a55181e0dcc1b8821d047e095c1768cff095a06ec0454c0f8256114c22a808b10ba491a4e0c14114a204ac0b089c1043a41441b849c18f2a303a334c0090282294452084c514e61e5409581610cd228444e08371043a303e77b850d04b52706095845308aa022c42b894d248d19a6520812b10a61c5c7fd876f043a095c12d82ed006a3afc5148641232d0d060a08e3114a106fe4dd814114a208ac004800d23a2285410083410fc21fcc3f887f5001228540df832f03160caa0dfc009142a288c007895f13820cac0048a6108ee0f7c1fe81bf120d0d06004814114a21e548e88e33142908ae0b0801b0012007451e8c0f068200348d08a031ef219a4520822b22e919a651e8009181e0d0400691a114063de4095816119c629948e48a49243a137c3038cb901da29541b984f90cd14876004800d05f60504528878f003e006429c853b0b4e223c8a487e10fc620c450c92030cd21c0449952038256017c04485950b2224e43ed84610539472600f80192392478e321853aa3930504528812b02c2002426f84f709f619a45088371237b087477b4ce3947a00246078341001a4684501814114a23de467184df237a29ec8e48a7699c70bec0a08a510f1e007c00c80090a72169c44791490fc620c441d8a1919c629528dec009147a303c1a0800d2342280c0a08a511ef204ac0b084df14f6181c52a80ed09f20dcc8d391e29ef30504528812b003e006400488d111ae23545328a49142220ec53d84e92292137c50b85a70a710d0602f805d068247442108f79068228e451e800923a228541f0814114a2480c52289bb025605841158a17237a478c1b9837115560cb451680cb0472487c51451e3947228f400491d1142a0f84607814114a226ec00c801d085a448c516829105da1202334c669025546f66078009003e00642da853909be13dc27c8a49197228421a0cc0f02c2006c004801d237a0d0450a8f7923c629dc115921d142d469e095845f08ba022a115cc0f0012480c5228a3d028229440958019003a1e542628da1145a0a3411e829114220bb463685df01960ca451491a70455478e8de8f79001200740b0801b06822854607814114a2480c522812b0032478c52087951b4228b4146823d142213a465c51e3a37a3de4607812b02c2478c26f8607197203b452a837306ea08fc27c845f0115478e00f80190b7e14e265cc14114a204ac0b086071dee03b465c4f79801200740b0801b06822854607814114a2480c522812b003e006446088d111ae23545328a4914221df485891e3142e14e429f84df0a0a3eac32786030b32284c3598d8b1ef227ba8f1c14114a2480c522800902562354508877d11ae29246078019003a36842748a2d1dee087414650b1828229442d385bf1482131485851bd801204ac0b0805f00ba0f7c8de88bf11a223547cb8a651422285421591e31062211450c88070fae251c6078061120a22cc2c886910aa1478e0a08a51137600243be8c0f003200743a6821d051a478a8dec3df0256) (q (ReplayFast.packedGroup 6 0x6fc09783a5142a0eb4509824d148a032c136877d0492288c50e800f1916177c26384c5097e0cbc0fd833307e247ec6e581d32256122407a8955059a2ff2199ca23143a003c6d18c211836259407891e484db0fbc1018330849f1404312424d82822944004812b037e04bc3be83a5142a0eb45098249030628f44dd834d14462874007822b246244845248649148213a477b874b05a609344f7921914c20fcc8958883046626ac4d78955225a322c6c781b500ed09360048a15147a04ac1a68a23143a31fc6c786af0d661ad45328979245e26b453091d9046508ae00491e0825f09341158a490e8a00241368a13049e180c6c784df025d09b6004824d04da29cc8cc85c51de1093e004824d045629240c18a3d0e8a06fc0b0801b003a048c1de834907be093c0e881d31366137c274812f942e0ccc3248a45025e173a4d9c24d028229440048a030f0208ac5248c8b1182060c51e89bb025605845118a1d001e3bdc303821d044e03b40788bfd06f23fbc216848105ea092c61084bd20b9093e1268161003600740df818302460ef41a483df02822944460822b149228f44dd812b090610b41278ef70c0e08743e1c0ed06f1093e0a08a51001226ec0b0801b003a06fc0c18123077a0d241ef8a3d090606dc2448a030f0208ac5248c8b0e8a137c2748601142e04d4199824f0c921d3467f8a4486c30fcc19542819a521122126c00906c227bc1268a730012007c00d85fb0d42477a126c14114a208ac524800914061e040c18a3d137609b450987c3040207d45188c8b0ab6093477b874d136648fc5309243050126ce0a08a510f02288c50e800f017e458c17782d504ba04b4243424d828229440fa81ff144628740078227049a2ff47708c3d019240ec33d8c208f87050452880091406417425f84c70f021c8c3f08c6d04da284c1158a49030628f44dd8a23143a003c645855b13661d346d087c3203e17745fe867f184126ce1158a49028229442ad800914061e046458183147a288c50e800f044e3fbc77080bf01e227942ee923f2496181c2d6867914c229943a491491b3229722adc0f50ab51f0e064825b04ae049c671855b8d6a1812136c14114a200245018781030628f40df89bb04da04aa1b0c14114a200245018781030628f40df89bb02560d84522812f04db0e9c50a91190402337a097c22b1492050452886530012280c3c08183147a26ec5098c8b0ab61f0c3a68831025e03d44d9826d03ea1c8c12d82570fc2049c17682fb19c6177452e86852162471445c49b3906204ac426883f14ca297446886c520d104be0a08a511376060c51e800914061e04095865314261f0c6d0822b14921d34418855b1916181435789b319fe074c097884d107e299452e88d120d1368617a81ff04ad33fe1158a49028229440048a030f02060c51e89bb144628740078131026a032405f8ce3090e095c16a81f522c5338e0a08a511446287400782f505de094c824872493671abc095800903a21aec0db8a650906234449c8c7123fd1f0e2ad822b14920504528800914061e046458183147a26ec113822304da18143e181d1036e04d412784868f87089c111826d028229443c08a23143a003c5fe9163138a02fc2ee85df187a04c4263824d03a61a2c84b872284db288c50e800f04d9156e1158a49028229440048a030f02322c5118a1d001e181c77b874b01ea03c41138fef17fa12fc25989b30e42156c3e185448667050400f8019066530f60a08a510bbe12fc3c08a23143a003c099813701ea03c40e98fef04b609740ff82ef025d0d863468e7c84570504528800914060d841158a65187a28541008781030628f40df89bb22320ef48998a4519bf41746d085651f0130f600492432399303e0a08ea914a108ae11583610256235c0048a030e8a118436a8c0f126a24e441891a5001a060c51e814114a2002449e8a610fe23c3a1b0ca3911ce299400481bf0256280c1158ce314620e9c509814114a230f452285c911ae1e0402e86d519be190c520803524120d8408b893502fa1bdc3384ce3830628f451c81411556294266fc5c90256235c36a8d7d0c3e137c1b08f5b0e9531c61f09168845700244f7822b05010cce29b853b0b7e1eda115c00913de04ac1158461239d08ae004805d0e8a303c0bf833304562852199c00913de490c8ef422b864e04ac46b81830e8a05847248ead0485060e0a08a51037e26ec095800908ee0e8c1d583a9142a284c50182012232060c53b833304562992607c12b11ae058404281171fa50db608b8378866704ac22b88d702822944004833314c21fc43f58a5d1432250c42a8932866724fc60741838282294400481bf02560e8c50a89bb0752280c88c82010efa0eac2ff833314ca060c4f788ed0656237c889832e830704ac22b88d10282294400481830db639dc49a8a61128646220c1c12b08ae23440048a0302c2046c1bc821d03061d3412b893310fe250c52e43338282294400481bf02560e8c50a83a91406446410083ab142611dc115426d81ea03c48b1422b9376002446d88e711ca0cac53089ef0562484413641bf825608ac0df88d114ca46dc1998009025606fc4688a6523b608aa199c009025606fc46a8a11028229443be81611f2e285446b8a4911a2299411589bb003200741998a61181e28b41b6800d1e26) (ReplayFast.packedGroup 6 0x28b41d78215069206840c98909092a3382516ca0d1cd6347a045c009011528a60048dfb11ce27f418d840d143a203440a8c0b1452246c47286af13de05cc1ed87cd186219ca514c009081a0c6c017802d085a10ec6708a6903260dbc1a483a50429288e47389fc943b238c50c49bb8d7610fc48d47ed99c223940b989ee8baf24f4482442787e623ea1fcc4c7097e3052129c6970b8a24347b485fa84571c5c4298770837f322c277854509650506303858b0c0904be113901f0e9904ae07a8605035e04c2045c94b1f99018639181ff03ea01844478253026e04cc0c480f1182d01860308189026204dc078825312b2221c4f482cc80c301544b689ed12b216b407885830c0d01760ff81f5182d007e1d4844b1e4d00761cc8d8111ee0e64065801b0bbe12fc2638d81065e47e4101895f12da27cc4ac868b01e2195c052401b83f60cba00cc3a906dd003e07b8130801304ac004800f0c4e0064518801b074e284c31c863314e63ba453b401b803247445184019801e00741bd86270256006c00c800907260e5c1cc8a6f145a28a482a8a34803b003c313812b003e006c00c8009003a18d431c862b142e28a453b810f11ae054402e8a5509f6188c02fc6f30a6d01760a08a510012003c00e8639145204ac313862b14ee465c1d68a030402303c2eb905c803b00240078a73003a298431391ae803b189c3509120801f00745328d4f003a2994004814114a204ac0df800f14520e9c50a83ad140608041d58a3d1b6a27f40978a5511aa1c5c02e835f234e219c3bb876f09f2166411587bc80bb00240a08a51025606fc0078a29074e28541d68a0304020eac51e8db513fa04bc52a805d00be1f84690816100c2022a0b0c71710d20d6a030c12b001e28a400489bb037e0eac51e814114a20eb450183a7142a08046da89fd02c205e47eb83d680bf050488c8a5080bb00240a08a51025606fc0078a29074e28541d68a0304020eac51e89bb0f2e36d44fe812f14aa1c5c00e8a6511aa058402e806100be0f5c0bf8087021615441bc821d04ae0bec52e885304571f5c40391cc80bf002409581bf001e28a44dd814114a20eb450183a7142a08047eb401d80120504528812b037e003c51483a7142a0eb45018201075628f43cb8db513fa04bc52a88d502c2017c02e8461003a297442d8cc7127224ec530842b227a34147dc81c5045648cc391422b825611848bc401d80120504528812b037e003c51483a7142a0eb45018201075628f44dd87971b6a27f4230812f14aa23540b082fb21e2095c50c821d0fda1c5c432877706f2292449c84df01da1abc304400f825604bc52a88d5037e26ec0a08a510012003c51883a3074a28f4501822b248628e463883f9084e299400e893d001a0bec3f18481143210b44abc8651265109e0078a310456490c8c743f9801e28c41159243147246ec0df812b001e28c41d18a3d0456490c51c8c71137600240a08a51074a280c0978a5511aa007449e800d05f63c3c7218480859b161c2d6401d8456003c5188161003600741a481bf02560e8c0978a5511aa216c213824d927624ca115c00914c204bc52a88dd143204ac46a822b11b6356a115c12b0012236c4708a6513fa118480b8938830724f4499400f82822944004818314e6003c10182cd147a093452c87ef0456304400642cd82822944101812b025e295446a81bf137600241d48a030f2e3fe44fe82cd14c20fe419542cd8256112c0b0805d001248642038a8702fe07040dc8379043a095c17682f720da12aa007c00f049a255a115c24d04560b32126c009030629cc091824d14c211dc193812b025e295446a8161143a288c8f983789447048c23b8327025e29540df812b047a0ef250ec009030629cc0b0812b025e295446a8123049a298438b88cb0b86292423b83271f2203b40049219232627ba4d9c1c10235255e007895704570f7c004818314e60934530814100be0184115890d1212251c414495782822964004818314e6003c1268a6100be01844ab88290456241449e91ca92af003c166c009030629cc091824d14c211dc193812b025e295446a81bf1376058400f801b003200741de823d0f520a2c17684890902073c21683790456251c2fd90d9118a3e443b7890511261c32126c12b025e295446a800911ba286402f805d064e11dc478842b0256058400488db11be238453289ef13fa1184682913d1f1605e44ab400f80120504528812b037e26ec53783a91406080419589bb001206fc0958a6f028229441d48a030402060c539832f018e0f7c00481bf025629bc0a08a510752280c3cb82011446003c1268a6124320b34392856512e2270c4d98fcf07f926ce3f0904c8667252448342cd828238cc528424d801206fc095814114a20ea45018797040223d43914183828229440df89bb02560024065818314de0ea47548a028307032c0a08a51137609b423b8327024606fc0c182490779060e0978a55137628b4065814114a2007c00c8009065e40440fd85df098e131425f8a1706661eac53b84fb23c504be004812b037e04bc1d28a15030628f41d68a13049a29140a08a511376032c1368d8107c227f4808922b059a29dc2ee85df0012298409588d702822944511800f098e257c4f9868b11ca2994365846123dd0b360a08a511376060c51e80090256)))))) (q (q (q (q (ReplayFast.packedGroup 6 0x435e1918a68a163118c14d886d1272425e45f87d8a0db230c1eb83dd03460adc03450698b9a29a282ac57d034601a2828c19102fd413682086a71ab6343c824c40f120d410648489050822343a81dcc0b083e2422813c5bf0c921c1a811c7a9202f08ec3b7500d88b624d27f1cabb001629a27e9cb7f16d63bbc5aa4fcd863a1c5c4618dac9f7303841a24fb58b7e25343884a07802e005439447ff87260fcc2138c3511ba0cac8189011055e0fe42b28055140e1ffa7d6c0db01c605fa7cfc5c522f635e27c8c0b31f213e5e557800b14253e561be835081cb067c0724f8190662ce27bccc4317513d762978d5e8c1b016402b845708c210822f2c7df119602b42f286670c1a173a794c347015a354a660c93d1981361e7068d869e2f0be46114f158962180a637c5c71bf500260048c6e9e0b00248af4f038012458277ac00921dd332e0048cca9de300248b54c938012324a6b3c0091acd3ba600490d69dab002489d4d2b801234aa66bc00919ad11b6004846c9d7f00248204ead8012408a73ec0092019392600490269c8700247cf4df380123f8a040c0090101374e0048fb480ff002403f402d801200b2041c009010500be004802e806300240184dad80123ca26bbc0091f5933de0048cf69ac3002478248278012209a6adc0091e05355e0048f16984f00246134d5380123bd26a8c0091aed34a60048d609a1f00246874cc580123312671c0091aa12a3e0048a8e995300246544cdf8012355a618c0091861317e0048c5e98d700246354069801201a2615c0091855302e0048c0a985f00246174c0f94ce023451083ad076a2aec56180ff23d60cac4bc8bfd12b207dc6104ad3a1a618ac3278aaf1b1619e46074a518bba19e45288ad31983027404c8df294a319e491f8a5115cd305e2858aaf181f032c6e28a51865a240e1ef89089147068c0cb83d88947461c2ee43378012230c46488c7005e00c40158dfb182e1f8448188a3141a337c3b98a11066e1df4251800d1f2a17ec29c8ecb114a2422251c0091146283401780311186231c66f877314220cdc3be8c170fc200ac6718f95181e14e219bc00912060cdc48488c9182e228c6e385fb005e00c446188c719be1dcc5088a0d142e1dfc3f0808100561c8c0f88a5100c6038c50a8f3b14060a2c14688a709460c52528c0091aa6240c19b89091146283460b8dfb1a1e294219bc0091192240c60b88a31b8e17ec50b802f0062230c4638cdf0ee628440168dfb1b5a067c19b800d1816039450c8cc11e7e29da66fc0091aa6228c4818c17119237ec6ad890919be14bc2fd8ecb033e302c6944cdf9206356c4848d531146305c464864b1b8e17ec0cf8cde9b8f15ec26b4dad919220747658d8189ae17ea6adcd531146283460b889f14a300343768a509aa700244518a0d1206305c4648dfb0be612d46a98d0f181600346e68a189aa7002460b88c9120617cc2bd88a309ae12d42fb8a0d0fc200c4015819f1212303c29e87790e41303e4518a0d182e229400686f114a1228e4518d530c92303a6a9c0090106305c40688210aa637ec66589031186232403f8fad0bee064c0cf8675121224f43704c0f8012285c4818c17102e00344068a1911862324463802f0062303c2fd87330ee6284479f90d914ed303e0048903182e228c6fd8ccb033e1bb448448a38012240c60b8821010620342a98a19119219bc4514a5180121c6c4648903182e37ec5288d531816204c26b85fb1192240c0cf8193121219c449e8c0e9aa700244648083143223a44f7866f0ae2154a528c8c914a2240c60b87e10c924512671c0090e3621ec4818c17119200bc040802b1bf624241ef82c51a521fb46b38c0b142a08645378cff033e338c2fd91230a5e0a2c5014d29858a2324414846f099a17cc2fd864d19bf0cdc07249038012305c6fd88fd12061a5c3558c931aa5305e3508c16987b19340a84c17801224344828c3d14de232466f85fb010234a44638083182e353c3ee8d53914628626a7c56d0aa134a615b91f499ff0af418a4a518012230c463802f00621de43c18a5099c7232466f85f6982f0024482890d187a29bc03f8c170dda43ec66fc3df01760cdc50a8c7187260cb261ec009082e124424e84071eb9305e4648671079630560ca817c981f468c5264a6591da27f252ec8310eed296615a829c94a31dcc5084a499296002452884170102292452c83af06260afc4834a59801229245288417010237ec67389070fda0afc2be831300d220a40d0820f0695292600484171bf629246498a1914b2241c51e8a4d08a223ac4fe4a49882e354c52489ee94b3105c2558a59033a242252cc00914a2105c04080831bf6324c50e8a4d19ce1ba449b8935119a21ca52ac199095529460048dfb1aae27bc4a484171493241c3f688e9143129161c1832a948316148984a3d943a1fb60048dfb102a28f478187ec947b00246fd88151e0600246fd8c0b083e28a649e89088fdb0024403800d005e00c452687ed14d228a4418883b142228b638b88d50eed28a60048a4d0fc2203440a8dfb1816201c006841f121228b45148a6e8fdb002452687e1101a20546fd8c0b100e003420f8909145a01fc040834d08e6239c3f689fc945b24fc5164a398e2e23343bb4a2d949a28343c78a2d144528d638b8a3191a61dda516c41f0636) (ReplayFast.packedGroup 6 0x18bc6c74e178e2a3612707c879116d380e76188e315be239c7018abe9c133f4433880af1bf5380e6fd88c7118a01ec03c807d123623942168fd102f63b1433a4d0b82f619d265dc6af1b1d323e04e809b0fc21fac72c4c4f817604da4bacacf0d96439a270c83110ca221c3f28ade816702cc627433d80ae2bac4ba8ae70bfe0d3417884e108ee0edc559837b00ae2bac04e809900f601e403e90d312822b8c17d8fbf157e0cf43848a6b8d8a25de46f8fd0867b0c6c466874514d61c4c72988cb1c1223f4701833d0e7913862ff834d05e20dec02b8aeb00f601e403e83b3076a419c56184e107e62b9c4bac93d21a5138604d8099012e291419681f101760a2c4ba815085ef0fcc19642f18132025c03c9186846f137c10fc62b0c0d015e6858adb00ae18ac3178acb158e087c53591608443026c04b823d075a0a3a10fc7a3191d015e74c8ac700ae45e4854405789c21de470b80ed1a162b6c4bb87a51566383c11087a115c63a645638a670132025c046807b00f2288403e8057017602840a88aaf01ea00d48f882f1135a32ec4ac9067043e031c0658ee1046e2b2c17b917b0bfa368c25a85ab200d369e18f898998de232a178ce99158e342c56d84e112ee1e8457187791c2e03b43d28ab31c1e015c8bc91f1012e026405d8151155e00d407a80a114ce02344bc821f1311015e6d384e10ef2385c0768d0b15b625dc3d28ab31c1e08843d08ae31d322b1c5338099012e01ec03c8057144201f44718adf05e232ec833907512b2027c078832d155e239446d83df02a23f4457380e90d2e41e265dc9ad15b62aec46a80ed14ce28847508aaf01e200d44ac821f046e0bec5618cbb089638b2178ce99158e342c56d84e112ee1e8457191f10ef2385c07687a51566383c1108abb14ce023473f898920ea2adc7508aaf01ea00d44bc821f85e2087c12e4ea18132025c1d381569cff03b45338099012e023407880fb155e25e40ab88430756246c21e8ac29313385c0768d0b15b613844bb87a51566383c5338a2112aa262473f4e0f8132025c7074e7f9d322b1c6858adb09c225dc3d08ae323e208843d28ab30ef2385c533808d1cfe03d401a897910860bc448d82d104b939fe55d80ed0132025c557810102ae06cc0d583ab1cfe2b0a110cd0b15b613844bb87a115c61e945598e1701da3a645638a670132025c0468a2101ee03fc07e8aaf02ae054405d82211d4242a48f8844317fd3a8670b80ed012e026407b8aaf02a202ec6d3d0bb0cf245ec2ee8aca84430e2c11044438886210c48d422180f601e403e822123822b0c1d8907520cd25de27087791c2e3a645638d0b15ae29ac8c780ed0132025c26285df1d4202ec55b8151155e03dc55d831911b6239c6368ae7157e07c492044e19a162b6c27087171b5d138674c8ac71a162b6c70b80ed12ee369c56b8a6b0f2a42ec270918f959601ec03c807d00b623947e885c509ae17ca270c0ed14ce026404b808d1442131430185db0bbe137c27080bb031a41640a88aaf01ee049c55d851d11aa157c3b9821d047a2acc02e825a9b4f38548008e991a162b6c70b80ed12ee01ec03c807d0e761cf425a81f1231e419c7508acb232602ec2f88da6a32701ec03c807d213e45aa750c099012e177c05d80cb1d41463e39d805b09aa37ec2e380db0bee427c19a49778132025c4bb518782b2055c05381208eeb22fc3ba4e1780f601e403e86052496385a8bdc68d066945d61d08035026545161cb8ea8a0cb23544654e999a16419453590bb0c0a342c8328e992289383e1bd83a11c1d3a660768adb0f562acc3bc8a6b21762b5c04e8099012e45d4557815122f612d474c517b817601ec03c807d0bbe2b2c0708e3120cd45d656d8a6b21762b5c04e809700b603dc55d8c890a6e136c46a88e315be1c5c3d58ab30ef212d46fd872504023dc455b51459a16419453590bb013a025c644853ca177027404c8f00a0cb342c56d809d012e1e8c647853d0a7e2b2c26f84b5013a026430186af0e123a9633c85da92ef0dec0ab8977155d342e2ff8a67013a025c0468a2122f645e485d91751b1e2b1c6858acb1c0e180c26f84ef09e238f429e84b50f621eb42ef8ab315c6416441d891b03664192685c7450bfe3a943d684d115c638f468550bb922217fc04e809900f201f4315862f15962b1c8a28ad721761b8419a8708a2f71d1404e809700fa1de43c4915f158d45e603c807b00fa1acc70bcfd101321abc04e8e170e1145d656b9145a28a434a8b9c05900b624346bc8bdd081a41fa8b5c8e51fa145862ff862b0c662b2c8b08aaea2d303842fb5161922201f403c8099013a1c2437088db15ce427c06a8dfaa28b1df48a28e14a2bf141429e5145a2be2b0c04e8099012e3a1c4a3870915c61abc41d8f1314f6246c26f84e91c7a10ec56384b50a7a1c940f59144a2bf252c70a51458e8a1c6c533809d0132023474389470e122b8c3db86af10763c4c53d8249123626ec278843d00ee26bc119513b9dee13a45638f130f662b8a899c3a3068944c618788b4a24f106c6055121881a446e18d83d492af23344ab502d86aa03f407b835103661d342748e6722c63b840fa89632059444e48b86bea1f318d46fa50f186ea09441b950df868e0d0c0cf90dea1df0c6c1a190e38812102c03450df858a01a286ec961141d)) (q (ReplayFast.packedGroup 6 0x127456b80eb1596360c51e87d10a162b9c7438643158e36543f089050bae323a6c1ca3d0fa2142c5738e871b06434c3658c8f928e323a6d8c347014e354a51ec6af0fa2127456b877d0e8a03ac565850b15ce3a1c46288bf00fa28f45638d950fc2241448683df0a02189430d8645129636c46fd8aaf15861d2c3a6839f09c6139c7064db18a162b9c7438905128e175c5718ec315d5360e2858ae71d0e027404c87089827159c2ed4a3d8fa2142c5738e870c8642ea4b4c6430a011f4624e8ad70efa03ac5658a67011a2884567862b19161f445638c6d1b2a13142748d8f055e176c2ef874b0ea2181c910818d05a647523e8c07d0e8a141424e80eb15962b3c315805b09b6142c5738e87118a027404b807b00f214e429b87d101da18143578e0901d62b2c31586050d5e142c5738e87013a02649258aeb127a1c323e8c49d15ae1d142858ae7118e22fc04c80970fa20dec4b4837506e6087412887b315c63c4c5758dfb1b062b0c1cf8393155e36c455b496986f6142c5738e870132025c55d838d07120e0c5578ac3156e053c76c841701a62bac51e890c8fa32b3c3e8896918262adc4b4850b15ce3a1c3f0890d081a2afc48288e7127a2baa6d8c0d3029d304e2858ae71d0e1f8448683df18260caa6cec2ab0901304e24e8ad701d62b2c315871f0bbe032c3278aae92d3127456b877d01d62b2c567862b0e8a231c45f8a67011a01ec03c8a2100fa1c8439184c7097e37ec04f896906f22aec6098d9d20cd304e24e8ad70c2237ec04f81f101d62b2c567862b0e8a142c5738a67011a28846d88ac318262acc3db805d1bf247ec21d8aea9827127456b877d01d62b2c567862b1916142c5738e87013a026c04c8097011a288414383b3155e37f407b86af0e1a24f457586bb1802304a6d8c50b15ce1274743809b0132105c67384a512920ebc3db4969893a2b5c3088dfb013e07c40758acb097e131c567862b0a162b9c7438a67011a28842168db1156e25a455987b700ba201c8fd8905121a124456149698136025c03d8079050e0e941d7896908e536c60758acb0c56127456b8a67011a28846cec4a307f217640c7832c92d3142c5738e8700f601e41d28ea314511f4624e8ad70efa03ac565862b19161d142858ae71d0e231c45f8a67011a01ec510821d0e9a090c12387b304ce09c489d8ae306e62bac41f842d08ae2b0c6fd91fb013e1f2439187d10e420fe41a38ab68fa3027c24e8ad701d62b2c31591fb118e299c0468a21017617742ef856307f22adc0698343155e0f7c0958f1709011f263f0887f121a0f7c24040eb893a2b5c2858ae71d0e231403d807900fa03ac25a87c90bee02ec3e8871715b637ec3be80d501b62abc83383990e421f8484a890c90f30de413883728fa32b7c3e4805b093a03ac26b8ad7013a025c43c8acf0fa214f426f84fb15b61df44b48e4d15c525a624e805b01d6135c3e4809d012e14f427d8adb09be127456b877d0a162b9c04e809b12d21d2c5758831127622ea3e8cadf01d612d43bc87d101d612d424e8ad70a162b9c74387210fc2320243ccadf0f9203ac25a849d15ae142c5738e8700ae2bac6c387d11c5636623e8c49d15ae373457147c980b6127407582538c92135a075c7c900f201ec03e82531fa2127456b88c50a162b9c74385f30c4e17ec075871715b601646fd80db0432035455780a70efa231c45f809b012e192431e8ac7159e13a43a886030c6208743598abb05160de41ba8aeb08ae0ef23e4c49d15ae142c5738e87118a17ec2f980eb0e2e19243da872f900e3202129c50b15ce127474388c50bf62b5c2f980eb1bf60354557807d00f601e406d9067073202a433a87c904a5127603e871515be1c4c56d850b15ce027404b87d10cf2127443c8ae30e5e2b3c2828f3f158e14e43988e0312091cbe38987150a162b9c2ff872f10f23672397c5ff0fa219e4395872f1b3b36745714c8f991e2b8a3e8c50b15ce1c4c38a849d10f22b8c3e88d9d8e2a2b7c2858ae71b3a353487389751d311f462858ae70e261c5424e887915c61f4456d8adf013a025c03e85ff0a0a380c8698627232a2b1c29c8649096a36c2701c71515be142c5738d9d927a367243cc09d013601ec03e8817116e22f449d8878893b1c4c56d871515be142c573809d01361de4395849d15c61eb4563872f1a9a13a43a5896910622bac49d88b88e5f1c5456f850b1b7a2b9a24ec50b15ce3a1c3bc871315b61c5456f88330e9a08743a584df0e5e1cac6fd850b15ce231445f809b012e241448683df1c062acc14387b106f612745638ac309d2138c2738acf1c1a188437686249c1b027c0468a21021204545578abb180210e40e884829c07142c573872b121a0f7c48287790e262b6c38a8adf10661d3410e874b1bf6027c46388bf14ce02345108e25216e089c55d8efd15860bec1ce8489090206b4216916306f204545674c8f9c062baa3e8c71315b61c542858ae7013a026c03d807d0f062b8c70688171c1d142e70b9075066a142c33c88f1118e22fc46d8aeb191e23ec47088dd07be2afc56f8e53126237ec3e88e9b82f60f6a647d07511e21fc45718e9b191d41d66fd8ea100f601e403e88df1fa239744628c48a00f1fac3914ea19cc2393a74ccaeb0d5e380a73fc07b00f201f433e86c51fa1385e70b8ad69cb3) (ReplayFast.packedGroup 6 0x23451081f106ce177c2ee84c7097e018455985d515760e9400ec01d20cd0d9e05d80cb156e37741a4435fa1a628f41af8aeb06ce31f4557864f0c962b1c56587e11b2a400456b436786be2bac04e80991d0e1c3403d807900fa151c1b3850a8a8f0d7c575900114790d9e743835f12122bac1b383e9956e1034716436795ae027404c8e870e1a0d7c03e80790bfe1b8448483df0ca62bac51e87e10d5e434c1b38acb0c9619242e28aaf158e1e54391912b0c4e42a43f088f114ce288430881fb04061efc403895915c6278c8f88547065a27c4565808d144202ec06385fb12da1a2425a910a86cf027404c8e870e1a1abc86986270c0a24241ef8a3d0fc236543138a67011a2884563864f155e03c40658d8b0bbe0cc400d84bf07f208044aa818912ca00ec09b435f9d0e24244ba8e871982027404c870d0d9628f43f090d301d62b4c46683e906be31d463e8ed91b8a2aec5578ac3156e192c1ce83191566232c11e8ca5020e173a1afcad71b0e1abc313860309be3a0446680eb00f601644ab8865147208742b4860d08c20d7c1b3823d053a08542f283468ad310b41a88aba87d32b4c46689751d0e027404c870d0d5e434c31380eb07d2192c5578dfd157632544c445438f4a2fd21f4ca3d101a2b7c40b8ae315a625d403c807b00fa3a1c6608fd1013a026438686cb0fc21abc86986271596305c3278ac70132025c7038603215203b41f4837b18ea3b646e2814f15762b0c55b833f12a50fa627280ed18f223341ef8a670132025c046807b00f2288403e8d9720ce294405d80c5019a053c2a18c0f15660fa455f840715860bec6c14543a3fa150c33d84c10ad1365e46683df0136025c20b8ac31b060bec55987a5041e0ecc1484d839c8a120260bcacb119a0f7c357862701d6027404b8aaf0ca2305c63e87a3156e105c5618e071bfa180c55d84df0a721dcc25a823d0bbe2acc0928d8185f61222569ca3d00f201ec03e8e8719823f445698e1b15ad2b4e56d89751d0e027404c870d0d5e434c3138dbd15b625d4743809d01321c3435790d30c4e2b4c3278ea695a72b2c56d871b1d1625d4743809d01321c343658a3d0fc21abc869862701d6025c557865115a62adc39087231bfa180c25a81f10c222aec26f8df911a20c6429c87b711960e947944a3d9d0e24124cfc7770eda09c43de49199d0e24323e8c0991d0e0274384805b0c9217148b98d8088fb3a1c02b86af08fa2b2c6bc8aeb11ce39d455f45d58876311223ec05712962bac5718daf1d0e2b0c575907907be11f455d83890876120424182f905f606bc1c483df0e3601ec03c807d11ce2afc20691c120ce220c1b4832b2022267a23ecac315d638b4743907907be20343df871b0132027435787090c4e23c4533808d00f601e403e840d20ce0e4c6c18369155e19143278acf158e1aec35c85d50eca10b421e8bfd1dc227844cb847d09120bec55983ad1e4e365a23ec47d03aa221c027805110051d96533808d0902120c8fd82f32139175635c86bb14ce023448c8843090647ec84e405792962b0c5758e8700f601e403e87d115ae28f421e843b086a10fc55d8abf11c62b7c406907907be103483383931b4e1d94565812301d6299c046807b00f201f4472832d06563f440f88741096a015c31386450c9e176c5678ac70baa47c47e54057813a026402b87088ecb027404c807b00f201f432587649b4f01ec03c807d155e0da456588e5065a3f4405d85c50bee43645678da715b6189c6dec6491d4d360e07587790f061e643cd873d15b62b1c55981f120c608841988acb01962aba62ac79b1bed28f657587d115ae03ac03d807900fa238c48d8adf11ce2394418880d157e3f443ec869120f237ec1e685cd0ce21bb402bc6c100ae2b3a3e8c94b15862b8c03d807900fa1e3c3e886270dda28f455d83890876110c48d88e5107621041a991c11fa22b6c0768c55155e03dc56786430c7a17244698ac7159618942628d9509be21f42894c558c4e299c0468a210c8a193c3258acf158e2b2c07f80fd215237bc5fe81eb12a928f6571878f0fa2189c376871b12962b0c533808d069a28f45678c55087a10fc6c181230c9e192c5638acb23e2381c26289790bbe262c82c81009b072b0c21a8abf159e360c56386511b4e2b6c2748a7a9b4f03ac46a8da69b0719245658e0701da2b0c21a8abf085a3a1c03d807900fa239448a8fd11b06230473a86709b072b0c18f8e870f1e0de41b9821d0e9a2b6c11e8ab3077a37dc647c40d1bcd31563138ae301d6246c418883b0c06181456d84df11aa1db43bb821d047a2acc3de839d05f6193c243825d02522aba51ec7d112962b0c74386450c8618f45578ac715960e7c51e891b0f92365251ec8d701d601ec03c807d086a2afc18f88e51e463f423e8ce87013a026403d807900fa1d9638480570a172b3c24ec6c122d503ae0758acb093a2b5c51e8ac7098a016c26d876518aa1f4456d871715be142c5738e87191e2b8c39087e11b79323e0758acb093a2b5c51e8ac70fa22b6c38b8dab15bd28f63b287d115b6016c24e80eb09b6027404b853f0eb214da3b2c7d115b61c5c24e8ad70c22016c07584db1596142c573809d0136025c6f78ac7147a1c8c3bc878f0a722b8c3b28947117528f63e88adb0e2e2b7c2858ae7093a3a1c6eb8ad68fa3))) (q (q (ReplayFast.packedGroup 6 0x2334488801d15ce0cf435f84e113ee24e42168364811b01ec56d88cd0136179400e8ae700c215a44a08ae3013201e433c809d1cfe1c243278ac70cfa1a0c34289451586244409180eb011a288411088310d1224e421682f1067a0d944fb86bf0c06137c3b6850b12be26740ea8485090e24661f38389157e118455d450b87ea1fe46ca848115ae0e743d28ab286cb0074573808d1442265c6d181d507ea121219eca67011a288419ac2f31e2d0bc607f89531575088603d8adb119a026c2f2801d15ce01842b4894115c6026403c8679013a39fc384864f158e1e6433e86830d0a25145618911024603ac0468a21012e368c4b6895f13ee259c4ce82f10c06137c272833501fe06cc0d58abb067a0bec55982210f4a08f456b8dc10eed0cf644388f909090cd6466801d15ce299c04681d51dc20bcc2708887127223e4216848485e31e640da86010d7e16a428d9149006d025e3fc82f9110d01ee04d85e5003a2b9c030856912822b8c04c80790cf2027473f87090c9e2b1c3cc867d122213a46c78607036a1d2c533808d0d1220fc3e84079813601842b485e5128a2b0c4a08ae3003a2b9c48c84b500f201ec2858ada80f701ec55d8097156608843d587a51d622b1a04bc07b1576026404b879b05f6177405d815102b2237427080ed06ca2b7c30384df147101ee2ff8099012e01ec1a6833d05e2177405d88dd02a22b7c07688650c0e137c51c8271048101e60308569123212d404d85e5128a2b0c4a08ae302460074573808d14421bb43278ac711ba13042628adf15ae17744708335157e2b6c4668865127210b42308abb071247ec03c8ab305f6120424383f307ea25b44af8983133a01f606781d5035e416203cc0eb00f601e403e87a51d261dbc91e90668ad32b3c32285689233176c2f2c6270c5615a219ac061096a0cd42858569813a02645678d4d0d961c22285c099012e18ac71e85dd0c0e02ec0768150866b026c4a08ae30f0601845338099012e023451086270c8a193c5678ac709d212dc30186070bba03b40da80a10176053c64587511fde300455983ad1575026e0308123003a2b9c5338099012e023451090d312ea189c3278ac70a16026c571879911ba3a4456f84b5098a12dc56b85dd01760cd456d84e91b1e181c35780ed036a02844bf814f157615a441887531c2608a46008c1b0b5241c22b4c37b15c61abc4bf8abb15b62b1c3cc80eb14ce02345108937085a15a43f080571d1115a639d874104fa1eea19ac01d15ce01ec03c807d119a219453589308137142c03090d30c9e2b1c313833501362b6c3d08df515ad026e03090d30c9e2b1c00e8ae70ad2026a285c01d15ce027404c86791cfe1c3204dc09b013a22e43f08f0b0a162b5a2b4c06121a6193c563897509d20cd43bc8df0866b25d403090d30c9e2b1c04e809b1c0222ea030c01d15ce15a402d8aeb12321abc04e80990e1a0cd44bf8abb00c22abc3168653071a17924bfc8d112fd246602d8aeb0ad20184557862d003a2b9c6fe8abb11a224644bfc93512a7118472e491980b62bac00e8e628fa325844ff86be8ecb0ea478846898b1e413a306c5cd18911796533808d0d1115a60308aaf0c5a00745738a67011a01ec03c807d0ad23f4446d88e111ba2bac55f8adf12821b144a28ac3073e48ac55b831b0bca183455d868981ee37f48978c45028206dc308c97f2225183657185ff01d6234449c883110ca2b6c3c1874d043a0de47028eb68bcb10b42308c451575173e3ce8035073628aa2b4c01d1cd9151e25a873a80c3018456b85471a9a2b3c00e8ae7013a026403d807900fa237c46d8fd115d61b044a0870915c6190c3f88d9e80c32b3c55785d1003a2b9c075807b00f201f42b480610a8e237c46d8fd115d61724467894515863adc91590668ad33534567801d15ce03ac03d807900fa237c46d88e11fa22bac55f86c10b920f2c92245479a9a2b3c00e8ae7013a026403d807900fa1c3436089768a1720146c2447d87e60da21f4c8c90b960d9e073834886bf2b0c4a28e4e80c32abc1bd839907422adc559820f1ba1016e00e8e1480af16142c78884803b027404c8e8706be251c49e805715d61abc384801d159e191431e8aaf1596018456b900100b62432030c35f128e24f457580991d0e027402b86af0e1200745678645155e190c563863d1596016448c805b87be0da41f440598fc2365200ec0991d0e02741af893d128e015c357870915d62b8c4a580eb00f601e402c807d00b61acc7e8847d15ae1e3c545801d1596192c6bc86490b8a19bc26b87d10bf61f8447f87cd20fe2f746ee9121119611cc1b18e6b068500761af80991d0e027449e894700ae1abc384862700f201ec03e8aeb15c61ae435d894b1586007448c83df11ce2afc20690670726018409189170ec901861af807d00f601e449e8aeb003a24644738abf081a419c1ef8369155d0076030835f01323a1c04e893d128e015c357870915c62bac03c807b00fa1acc7e8847d15ae1f8447f8d9f0c9e2abc2e886270f1e299c0468a210e4607c41b38dd1003a1772030c35f127a251c02b8ae315d601e403d807d0d663f4423e8ad70fc21e3c391835f12962b0c04c8e87013a24f44a380570d5e1c245718aeb00f201ec03e86b31fa211f456b87e111fe367c3278aaf073e141c313878f14ce) (ReplayFast.packedGroup 6 0x338e00e8ce2951f00745474ca9803a32a266fc01d19bd30c600e8c3098d300746344c5f803a317a635c01d18d500fe00e803e808300740204c63803a318a034c01d00d130ae00e8c2a981700746054c2f803a30ba90fc32b065e1c940c5856512d948763be82030e460ac419552198f4e2174908c4f90ee1483e5dd920d91ca2f6a905c01d1bae002c0188770a4131df43905203900e1f6a8ffc01d0d321a540344e858c5e3a128fac2c1043146be2e1831f119e3324365863d022a045c49c861b0b4238b48d782e307ba06540bf51f3875a3f928f3c391225547964a08f46a3c70b0c1a451e19266379c1bc51df803a083c8a5873f0af6437a8edcbd908762df28ecc8bf1182444a8eac70b0e1e15d42e051d38d963d1c74682e908d639840de86230a4e1c3a8e8c01d0d963d1c746846518c635f431191cf8b960462871c01d21c5472e16282c306953e1606e83b11f09472646f8b18a38b007460587d8a37b0074208840f078e01a4618854d0ce546ee00e8f03102e3c7a6fac01d11aa0dd43b98df50edd46e61078346a36f16748dac5c90cee262433791b3832e393a8d7c46307aa0b8c49c4bf983962fe28d6c2e70481094e2fb82530bf546a600e869f0d4601a28d3c6950ce9469621d891aa347465c2e691a194c2466646d8a4ca32f464c5ed919591be2ef28c9c8db11ca2eea8c7cbd711b62f628bdc01d00161fb28bcc01d001627f289ec01d226a44f420e8d5aa2e7450c3ed516b917e24ac3eb5163885e45861c48e88a2870b8414e513d803a44d43538c92a277007434d869d1e06324a89ac01d20762412889c01d09a2414c39d873f1eea15f416180688f1b08a43c6510b8e8614fc01e8212a1cf16642a850dd803a1534034869302da19c2643c7ab190d436e08a8378a1a70c8c50a50c990e224e2727c1c11c9d42ee4718b3ea14706640f450758f421dba838c8e5167d3ace31a87951d6541ae3d1876ea09f0644386502582e60f6a811c2990fb1400627b861a9bd71ecc6f54ff5871a2c9a7f7c8e916713f2e4768b289f6720fc6d34f818186029278bc46908ce419a76fc229045e081276cc3f505f2120204dc3f7013623ea761cda323d63b8275ec1e70e1d3ade46e8b389d631b3c753c86112613a8e3d988bc9d4300f429b4e9988b611648334e8b861a12ba743c8e716513a064718b389cff072c3864e7d822601fa220c1c701710d662208358820b041403f4e7591b62cfa379c01d0de6079461388b89ce3167c575477f89d21dfc3a54e6d8ade154a731cb6304022c3a730c1c708d5397633b866f032e05f2729cb690fe22d8a727c0af02f9391600e89351bea24c271ec77f0ef62e3a716c01d001600b270dcb3b1f022cda70bc23906e1385601e81549c1f067c2154e0d88ce380a704c6dd1c0b21ac4984e0390da24ca700c2e910e537ee00e800b14c137e629d853d0ae6136a6fac1c718c537ae01e828e9bcf0b9c6eb4ddd822e187a6ebc01d1cf937463f88f3a9b8b1f8c8a143e98b860fa22eac3870ba90e061c08c449b831dec7bd4dbd8fde45b26a6c8bf1a991dd600e819300d11dc63ba877080bb005402e43f9802a0fe26d7c78b1c49369e01491629b3f009c7f74d9794a63fd2316c62d0ab5362e1c78ede9b0f1e4c8644a938f022a4a6c2c5a31f6535364628d769a7f1e048354d03919e340a69ec85f2045290604a8a4099fb234c8124a3990ca28e24cdc8d7133533061d491e6993318f486d4c95863e44f263ec2df053931e62cc850098eb02bc89a4c6f8e2e2862624c01d0016284260bc01d001629ba607cd3f17b92fd600e886f18d22bac3b949b3815e26ca5eec01d001636b2575c01d19f92b9e01c825e95c723444654adf8746115c1b84adb88820d4256bc3f315a70df41954acf84523e52565cd9b06552b1e1ef8a449587233c2e188ca957f02f4197436187260d8255dc8d1063e11841b84ab78632235c08783a706e92ace1098740955f0384545c3b3068d29ae1ef88fa94cf23344654a5188763e5251ec2ad0552095a1ffd20d07fd28ae67d85369443043c68649f18c9a17da4f1c0bb069526262e48c9892ff21544a184511265032606485dc92eb20fc17e4953927e339a48cd0dd10a118c63f188848bcb115c6b645698f1e37aa285c8cd10b634f2270c565241d1216156872286cb0c7c2e488d711950d7e3fa8da2813b10ec6214099906a3c3a046c5cb119501ee403890480c308d402dc1eb0e45007602d801d15ce026403d809d00c22b2c0468ac70c923984384408d803a2b9c0468e5c81370624241408d803a2b9c6c2809b011a007457389411c9d08865048da281d7235c75e409b80c22b2c637809b08ee08845758e7101d60d7c46588cf159d0d7e046807b00c22b2c075809d0132232c61d88d1123e2b6c55d870909d2192c3188aae85e3428c1964221811a0074488894e8137023400e835f15cd023603d801d15ce027404c8ea10e1901ee030917b1595016e02d8aea80c3007457380611c9d01e634184c10bb501860308123003a2b9c075809d0132026c4a0894515c62b0c2f2856900f219e4342867d0d0639fc384864f158e1e6403d8adb119a023470386070282137c11081b7035e0bc417d8ab306ca1dcc3bb87a51b822b5a1b2c21d047a2aec19ec38906ad0bc646684e1090a121c48c89388443)) (q (ReplayFast.packedGroup 6 0x3e0c5e28bd30fc62f5a9bbc8c5121a0f1c33a5375978e2f546e68bd8a6e7346c9b7537191c62f029b7d333265d4db65ae836915e54dae17482e10fb14da65928b3f072e2c945e78c4316ad4d9e4a688b8a5f74bec5d153658396070c3395363832605f29b0c52f0bed4d7e3908b62a6bb172446b861aa6b73ebc5b588eb17a54d6658e8b6516f23f7c59b5357873a120a9aac15502ae0664074535397ae2f4c5918b55179a4d464198daea69f17246be534d995224329a5d27326930e8c1a153479f26239c5b55345921a124448253438db219ca9a0c201163d4c7e46d931ea67f0ec47dc533d92821c1a99bd337167d4cee46d8bcca6731c945e35337964a38c45e35335978a2f345918e5716794cce46d933191ba2f52997cbdb263f238c5e94f9da63e236c7ce532d86860d241d980e6a6572e645ce8dcd173d4ca68c68b14a64f2e9c5d68dcd17554c9633983c712194c8e5eb8baf17222f3479f8bd2a6434c7c7c188dd0e422f02680c8cd1a014c7e5eb8bd31b9a2f1298ec41100d14c6e2b984d4a6330dec1c183751fc54c5e4698620a62b05cc0cf83daa627236c955531180164c3e47089fc937b002c34989bc980330041a8530d94e60da47cb530ba5564c2646d8dfaa60f01a42a68dd2a04b438c8125305838e07041ee4121838202bc0905303979a19f45da5301929a3af297fc77d0e994bf63d68d12a5f718ac97cc6c117614bde10783af069543d641987830e952a3e4a590f5151d4bd636686c92555445e4a69116a5e715cc2bc8710a5e30c0c22984aca483107440f8906a05b0c6c9204c8384521d342c6902d06aa0d4473384f30366320a977c5c51f3e3cb433a52ed8d2e0e0c2e283df05e2134c6548b811b860cb491480bb024a43ec3258b08a5d71a5c2e28ebf120a20346658195033e3e7c33a8f2d0bf54ba645c88b305ae0acc3d783109fcb01a49398fe4a5cf15e49394d438b7e350a972c6491e2d4b8e465831d00614b864638346a5bf1c4c3b687770f4a090296ec4b51d254b6e105834aa5b335f430f84fd021a38b296bc9c9089148d60709234a5ab1ddc3b887130f793f5638987a50edd057e0af8fd49fcf0e747f3528389f64a0a969c8e1168138ce3cb87eb1c6548f6389923ca5a3041c1de52cf86420cda85fc4690da224e278bc7130f46444a3b4c6cb0ed242fc746885b1e2d1da6954876908ce11a494d4769a5520c8449c876921b542fe85f8939257a00c431288c9252700bc1bc50bf88ce11a44928083005a4a4a78bcd031a9224d47e3842d08c2119c2348f1722f2002c60b8a03217e0032966c10f0c8a188c7a38e8d08d2318a126c8630499400631f9000a59708e41bc52c984720dba963c6ed258d4afe1d692bea58f1b9c2f952c58f564842961c6cf24014b06234811106f148464379210a57f11a4085836ea45b216c91652bd822e49f295dc6390c6a2bda1b6c46906d94ae61f98482a56f0eb402181509e1313f4784845d08be4a4a2a1c7130a854ad622583d6a12b425448552b39952242a958c2db11714abe3f18f0ea55b072c2d182e92557002c52642f5a4420bd412f504383a6410a954c1150b961892953c4b51b994a962e58a4ca54721a44338e2ca54326944b6529f86320e94788529d8fca37da94dc4fd001600c294cc19b03d14a5e0058a76a52b0c641d28f52a527482c5ee8759118a1892948c7e5110d4a3e0d080e6a51b0c641d28e16a51701a426985f2a51301940cc85c10e11354e6a980e700c6085274fc3a11d3d4a1e4708b5ea50b0aec18952838f561dc2940c64b235217da93fc46706e149f643788711c5949ee27b8622a4f3010c0aa8703029d437636390dc9a730ed469c50e1a3fa438293bceed126621847164fe581ba0d127a9c23d11aa0dd2311cf530c4534d6327831911ae2adc0878fe51de634d45755275915a227c1635273882a104c034526fa4de19c2938c5c51af249be33781730a9a01a2936c8c50fbe2a8c63e526b8b9a28422d8c40f0b6128a63508a28a4d324f47a35267874a0c6486f5265a4ca2bd41c48af0a4cb0e7c1c68b42a4c72c0c1cf8b7aa27f1c4489f8706a4c323ac4748b60a4bf241c48286a91e05497667382c30afa20a292dc909120a20747814fdb8ede3f6c3b952598d42175a92bcbb124ab238c5d552538eee1dbc3d184fea4a321c4499524f99962432924c3db038605fa923c37508e549162e185c714ed490e202840300d148f63d18c0ea4732434919c411081e01a2918c909120a1044665522f881e3582915c8e91755489e49d90409c6f0d0c71b8348a09b251c826513791821b3c89b4d9d85623672910c2ad2471449e1e9914293e303544f8401d803a449a82ac01d20a941b600e906ca1bf007486f50ef803a43ba81dc01d2075413600e904ca08300748204d63803a358a045c01d0115002600e80089e0b00747824f03803a3c0a77ac01d1de9332e00e8cca9de300747784c93803a324a6b3c01d1acd431e00e90c69dd300747744ed5803a3b52695c01d1a55335e00e8cd688db00742364ebf803a3afa756c01d1d59392600e8e489c8700747214df3803a37ca6e9c01d1ba5002e00e800a9ac300746b04827803a209a784c01d1e11356e00e8d5a9aaf00746ab4c27803a309a765c01d1d95354600e8d509a5300746944d0f803a343a662c01d1989) (q (ReplayFast.packedGroup 6 0x124c24a870ea6970c649a553ed8c7218ac57d53eb927e338a9f4c3a706853af64a28ebca7cf0e9c9d653e19f2640d29edc3d1277b1a346ae538f87da0f9c5955379817201fa9bbcb55179a310c591533591c22d8a958c2e925614ab60448474a3bb0c84041509b87a21a449ad4c9f861a4e3a24dcba1175e124631585da87a3327c248909b0e5a1cdc9b5919909364de48ee933523ba17149b5860d24e235e40418299078e0f443ec82c71946226c3ae8876a3bb17148ee892f125a1f641e788caa3bb17149388d7905320f443ec892b1945466683c840f08220f14034856d0fb9126e64f909b0e5a4dac248849b2332072c99a51998936124454bc60d2341126e84d872d0922327c24d892f125a36143ec8667079e328a24dc49108ca11442308c9f21361cb49b5842d0c1a126c041802f006229bc53493c914721ec46248a971405451e8718348a13712448ee85c5228e24342078411078e426c0345147a55a47749bc8491228e466499ad3df23414ab63629146a33347742e28491193e12d4174844d08c60b849b5816101023614463817b0a9a42d41ed852f0a5a27c487185f701b201a4207913f0ef2253c3d9933511b64cda8a3d1dd26f21714248860d1af219bc0408a0d01060f1c85a890d1bf6466464f84910c1a020404193791af20f1c4868dfb0a5e49c414c85c50cde12d43bc92ad117e1f3c4988779228e1c943f881f124ea0032956c4b50fb22154739800ca3bb124464f84251a16126c6c2892f255a47349bb87dd078a24326c2c7d70fb623141e98674893719bc33988c507a61f72248cc9f09221cb49b5849b26f2134c8ee93bd0922126c9bc8c9f0e5a4dac8ee8d85278147769b58d79186605f44fe8195121a477224dcc9f09221cb49b5849b0396361499284cf27b637ec9dec905269a4ef29edc1cb2621126e64f84910e5a4dac21693250a5e14b43d884cf0f5a4d5c6198a03001a126c83c934d07be3f9c5374c338b9a30cc0055357838601fc2e68670893710b453089fd14061c2438381cf093629bc1f39356a64b4f249a284d49eb319bc33893c902fa14bc29689c183221c22248cc9f1eb24de499289c1121a241499c8491277b249c2384f9f91ce4aaa4e0d325193e3d649bc85c5267227040058f9f0b464e0c9b093bc938327049928c9f1eb24de42e28c0927814ef685a93bd09ad4ce62e2866f0ce242d49c19360a64b327c7ac93790b8a12d49b59325216a22fc46387170a9a020429785310a5a27c42fb93831af24f6c2e285f7014e036c05d82e5267224349a683df06ee0dd49eec37b278b4dfc473832d16514dfe1968b3ea6730b6c17282e90ef24f141bb936726fe1edc14381f1268e4ce29e2c0a701b60b6c17082e508a60dd49e2827d07794f6e16d82e10ef211644938905278a07c43928b6311c22f127acc42526ca4c947ac93910cde168c26d93bd80ce45ca7acc4251eb219d426d88c5268b019c855532585d23f048b94c9f993e4ef49a293e127b6241448683c7081e104420392ef00d215b426793250d5e249c9ee8472a7cb05ec9e153dba68a4f6c9b753e38c1a4ec433753e181123cb46858080a7bf002c2cd8d0aa7bb1cb41b293c91a16020c9ee87a111aa4f32685c5cd1a154f765398a77142e29fc50853db8d8a118c9de860d27624e4c9c2cfbd1bf54d169c2934526b54f665ea8b9317b22f3c79f8bb0a7af2db44708bdaa6634cc45ed53d58d86002c9e9d29727a318ac53953cfa556239c8bc53cd90ea2f729e5c62f0c562e0a9d7d3af174541168228b3ea79315b426a424f9c5a093a81ad03516d53de65a48f79162d4f1e9398348a70b4e149c453c581b6036421182c700d14ed64738b5ea75f2e4c3148bb0944f2e4c5d88d8f179d1c9e3938a26a70b327c39693af0b8a4e1449392eb26b54e169da88d127094f0e7de8a60a75f4ebc493890526b54f068bc88e11bf54efe5af8f2b15e54ef60438f2d26c94eee59e93b987c20da29dbc8e316f54ebe9d793b50b9a4e0403f846aa76b19c433781c31e5a4ece044846aa75f327c39b872d08d223449c288c90b9a00bc015802d27620dd4339938302fa01940ca819109aa0d2429787b102a20ef29c2c8cb0ce219bc05a93b0993f4e149d792ef02f64ec41e3890d26f212d464f936ea2cf08a48b34c9f8ef2118c9c98c9ea763020c79653afa70a4de42e2935b25de24149c1909f0a5e42d4337892727114eb618c83469cc7398c59453a78c7a4e9a9d5cb55167a2ebc1c08b06a7532d5c1c18b3ea74f235c30f874f022a00c29d2c52309fd4e8e4708b68a7431bac37688b8a73f02bc08d539b96ce2d8c6e68b68a72f0ecc1a25385a70a10949cd9397096a4e8499293650d864e7a9d0cc8127374e5c9cd936ea73f002c9ceca19141a3734006539b884a4d9425a877927264e660058c9f9bf6286464f8a0ca72f4e142128463270219d41e3890d26dd4e368088ff6a70b4e349ad938527114e5618c8d40a70b10949b293931eb24e1433953938db219bc9c8c5cd01053d660058f5909b54e3e4a488b8a71b10949c0935b0cde4e149c4538b832a393a9c4d0a7270f239c4718b66a14f429c5b65385924e24129bfc49526fd4e0e0549362a7031734040537f89261c429becb8d0c6a2e7226ec52d0ae613729bdc52309b13ebe7d79322a6f3072c0e18d789f07) (ReplayFast.packedGroup 6 0x19bc33893c90a5e14b438481911d82232c7ac935aa7fb3efc55e4a55833e29527acc72d18124c9426786711eb224743ec93dd00d251bca1653dd80c605c4040829ca78b4c3c5304f5998120c9449b886d00163d629b6cf2d28621b6449b535fa6da2ca29a2c5cd00fd4a8639287210fea469e9508204a29f177c0c685da93e327c42e6807f13e2171426d8067084a2314855935f13e21714212942f0b9a136c032817d0ce650ac25a86c5273527c69af942f13e2421485a852f0a5a1b1c8a7867093e34d7ca17942b064a4ff4a3f9345121a241499c808b07be1bb436190fb017651440cf854d216a01a47818531057a0b0415b91a70f6e4f748e29429117e231c43c948713e249949e253dd9bce4f7414351a7a6be50bc9a2890d27fa4ce448286ed21f651442a68f030d860f7c8d394570016419c501912314194d169fe947f26be50bca15832509b61364212934500ca019c29785310cde19d4a2887b71d82393c35786c30d8242ac45f8905273e1bd40a893bf11ce2ec45d18b5723222c229dfd3bf1681521e5378a69142a0e241965429814e00b29fed35f285e4ff4a14539ba7364dd2a2ecb4d16a237345a9535fa6b651749af54858fae0b8c3ee54578e2e21a43ec829728ae17da9afd42b28fe4d7aa41c38307322bc2a40c8e716c551fe9de86c5286e19bc338852f0a5a109438481b9267151f6a3c883b28f7239c5b4547991ce2d92a3ac00b28e951de04094759bf63124506800d0fe24822a39cba1167a2fcc583535f896a1de49af9034a8e3021443b5469a8d223eaa37c86d052e1f62a36c32100fd51ae4708b64a6bf4d7ca34c8e11ca54d7e470935ea34f1eac6908717268a42d426b94370fae469c0328869038a50b2a21d4431ec723347b154438e2e34844ab86db124628e446687d905be2f729a2c71726894e7ea21823906e20de41d6939ea8cf24e4a18866ea8cb082c1a154638d821d3aa30c34504fa0d22a18c59d1e594e6e473939aa85750c4a15942f0e5d517e5ac843b168150aea18942b28bb23142e2934589b610949a2542ba8564f82a2dc621014e35daa2cc1771af24de60e4937882ef05dc03f52d186f20dc4968802ca8af01a414e80d901015156a209453822a00b2a28c66f288e19d270ed0b50f72214c70e544d942229bc50189fd153629a2a15d44d0a5e14b4a15544fa7060d22a26c6c5286d512e5d78bcd1b1e2e42a18d43127113e4646488c106f20dc41d38f90a8934bbc84f9447838a4e0aa22c75b0f720e949f9826706dd1d6e46a88cb0eb60de2a14c66f2852109257dcafb0c5e2bdaa21c00b005a375c1bc544191ae1882a1fc8d7259550f65c88bcd181a2ebaa1dc52f0a5a1c1aa1cc63d199d50de85a84d70af219baa1acb6b086a2dfaa19c201167950c69ad8d99285f1a5c6ae542d801605f2a15c6c512824ef4383537796d62c8c5aa8b7f071610bc9bb54298cde4ce40438f2ca84f24ec9ad5425a84a20ec41a8bc8a84b2f2c4228bd0a6571b0c2d246f988ba0c7c37c5327a6561244993542391a6186aa10cb4d07062cd2a0fc31f20c9507614c87dc9ce72f1c5ec8e7317b5506e3d787b309ad506646988cb064635daa0bc08108e5505614c936ea8272f2458f8c4316a10f463ee854f26250c961e8868d0649503e36a914718c63a3261fc6d910d630fa9a7cc491406310c7f151478daa4d3a75bc31b228d0c961e883250af235746af872d0f461eb475b869300d2503ca08d36b05321f643ee854f10ed503e348936ea7b72ec49e9c8db175d426e84d9296a6a7071c71649bd8cee153c4de8dfa9ebb30c42078ebe9d6f0f446ae8d5f0f5a1ec43d1852d0e6e1cb42f583250af2118c22883171eba3adc349806905324f6c3ec87dd125619846514eb788c6114418b85790cf212d436286930d2201a49ed93d31d6d426e2488a729d6f1184228842d2136232c490870f039e4d4c7e28eb7257223745bd5405906637da9edc3cf07860b1a84dc45108c20c6c87190ef11960d241dd8921028a1c3a7aec6d528050c96192909b27b61cb49b583d11eba17143308d5f0fae1e8c3d6939110ed3d761e8868d07a217ac192909b27b61cb49b58679085a12d46af85230f461ec43d68f5d280a11d40e3862311b250249b493f909224ed2a02d35d27f212449da8bb09ebb19743eb85a310ed17ae2f58f5ca7df00ac1434325a1364f6c39683d1064a197449787d6864b426c9ed87370e5a0f442bc8679096a5014349868d0d22357c7ae85310a5a1e8c3d8832527a7173453993a5892229da192d36b085a4e949e98325038e06f422d83b702ae3f1c9bb8e999d324fb48b5c8e116b93a6647093ee864b4dac216846b1d7a0c94465916b0a9e3a647f1929707023e5a9e9d36b08d22344a0788cb23ba0c849e953a5a80e4e942358ebd24e6124c1a1834b063a039a9d2c1bd281224843874325864a3b04669800a9f371cb44668d210f4a21949d28f9aa81f234446583210bb629caa06ca11140629a4a05c38b18855026465831d00fd501e4688cbca80b4f6c39683d10b92233c46594030bd6187c058c0b10059500e6af8f5d0a464d3aa00c69300d14ffe040846aa7fb1b149c453fb91860c746bb53f996ba239c5d153f786920d0c1d380e6a7eb06840d18348a55b021c95653f3874a4eb29f8cec10ced4fbe2ed8b5c8927))))) (q (q (q (ReplayFast.packedGroup 6 0xf5414c939c9e1b17142fb836701b645a484f90b50f7250dc84294bf0d5e1b0c50b80811426284453b8f0d01ee29a41d294c0a13f17142fb909f01c60c6c29684cd267a438c034941507a9427e1b380db01c6171418d87b5099a438c03483d5053246846e2c6c527c50d9e06d80e30636134c871806907aa0a649e14149862e0c940a485791aba357c87187a30f5a33c40bd932482930c9418b909f06361de468d8d0b1b8a14bc26c84d50e5a1cdc032836702921e843d2949526e64a745268a03001a29845378a1905f652f29b9cd210fae2194a5a4149864a0c5c84f8dc50a5e136426a80650e6e019c39684b502924e2c9b986c51c7e2304337538b9a3652546859487010652d20a4d4bf0ca2346c68583670c4e0c6c3dd83b3151602ec0a49393271553260068a771e7e28629c5d38b11ba177c5d05393a90a00bc18a8286a71f236c5e24dc5a71e13649c98317064a427c68594c90f561e9c25a8a03143228346e2800ca9930c5c192909f26f6342c68d94432341531e0408083298b01fca3a5393a71e0c5c68d84dd064a427c6859393267a46829c9c317064a427c9c784d90a62136c0328d1b26f6137468584b50f6e4e4c8d0549582f21b1c3395393a97e342c362866f0ce61c2438388c5118205e44a2893903d20ecca4a9381272621caa54c62b0bbd525661f9485252e00b4539862b1bc205529c7c7370e5a0c5c192909f1a16346c18d938f200a1e8c3d284d500ca15cc1b394950e6e40144a7872d0e0e52a4361936f296b521498554958ef24a765339137919a342c36291370ce63d8c49c90c902f220c45018dfb182e286494e800ca71f0c5c192909f1a364e3ca4a94979a164682a4ac7ad09aa15cc99e43678636100489c8366a67b1b1499e548790aa4c1a9c7c3171a361cb4192909f1a164e3ca01d36f27ef020c9f8c7d7290a21da9c7c317064a427c685932509aa01942b98325213e342c3dd873706364cb47998d1b0e5a12d436286730e1205e41e681e90fba2a2c05d938b11ba2e845c886350bbd4e2e5ce937d0bbd4c9639b831b0f62133c8718eb707aa33c40b9877527ee0a645018a19142200349a88a68a13f0c6c2b6842521c61cdc1ea8cf11d6e05ec3ba8299276140a6a58811a9ef308fc1b84ec190761d4a74cca9b164d30965b68bcf164a2e0454d8b5693e3232433a90851d810c5e6128691184a0c5c4f887a30d1a357a18bc31727c12fa64708b5d09222d7a211d38f290e2ca218bcc250bd627c439b872d064a1a343628d5f2806148c29687b10f5a15e434980690d1a1b1433c84b50846126c18b8935118623445f48ebd1d312fa65f48f78862f1a3434986c50dfe25149ad867928de30fc18b82c70cd240a47e3909f26ee3de68b584911ef1427e468893925a21f4c464946d27e140a6814909f123a4bb42e6940900154bb603f93c0a13f1f5c49c866511860d241a19429077607340699456a053234418c8cbd0b9a4fda211c68d0d8a15e425a8423126a24dc4688831205249cc75e93ed1eb251ca814d3771eb323845878b651b5e2d02211c5790d2601a415b894508464d6c61f87dd0fb2198448e949711953c062e48b5e984b3d649c48f0113e21e943d08f59292a2434612872d121a0f7c482894b264a17142698f032052427c967c8d5259e232a814c5c516da2cfc9768b572052419284fc8e7161e2da45ac8b4108763f9a780c9f11eb252544868c250e5a12d43bc8f010f5e4c9426985c5121a32a4839850127163c0c1ef909f26b3239c5ad8b6516d233ac5af509f97b22f3c5c98bb1167e528c5c0862f09d20cb405d909f0a32144c3258b09025a1224440874a9e0324144868c25128e1eea612c3df11e212d4329852f0a4614b426887a30f62133c3d68f03195252649fc8f0128f6309441d94b526b13096a3d8fc711ce2c3c5af8b2916b218ac2488bf3229e0bec4dd9149091247f40ea8c250d153c067e393f915d2298c5b68bd9179e2c945d88b3f17023f7c31585df06560bec2198431018a07cc2448da7039e3c043014afb95f618ec3198b84a987192c8b454bb831212220bec673297605f2a60cdd71c5a0dbaa5fc5c90d8219baa5ec835252152ee2e6866ea9732f645ea8bcf164a4d445ab54b7815e00b2815d02b16d952d65b2843516f152c60e494b0a96710ec5ac54b1838219caa57c8e716b91bae37686eb25d21f62a56c8e711b62daaa55c1a500d152a6363867303721c32a53c0df0bed529606f9280a0e7153c839501b8a9e406aa51cb3f07262e0280cd01916f9528618c83a50685527e41d800ca93b0af4214549b96ba23845d0538b8d8218f49c554998d824e2aa4bc8c3063a5024a2b538b8b9219c49c58622a92b3d649f054938a9e1b0c33754918fb2020443b4f598bae3d62949c8c911824a4aa47d059019d0aae44682ab11093d667ac9345291d4fb69f68b950c662be2a47cf590db6522aa46c8e126bd522e0bb86709eb327c43968f590b8a134c3628d7926b63024a2b9489801605c4a378068a90f0fcc5ac536d8d8a25049b6947f90aa24daa2bc081278150ae6068a169ef32d7c5a48b73085e3de27acc9f1064a1b147ac88c11192173449a8939128a4e04a158673279216743d187b11bce305c5018e2d22f231241bc8a9b20d150ae0be806503221354297852d0e113d6636289f10e5a) (ReplayFast.packedGroup 6 0x524192890d096a4c849bcc73707a14c8625a94970cd60f5c19183d08dd70c0450984d909ba0c5c192872d20e61bac3d7932126e615b491986c520534dcc335907307920f7414c829b00d2067c8d0902927bd0f2619183c929214c8683c86c526174de49f846eb8e5a0c0450984d9062e0c94375907926161eb4990949726f319ac89b83d6a643215436a87370fae29dc5088a03142e19ac2748d050f1a29a2985ca130dd641e426e872d20e60c0426c8317064a1b149f8866b07ae230c98546eb8e5a0c0450984dd062e0c9499087ad0d8a4dcc2b693c9246644dc9b9866b07ba0a643e98069080a067c37585f6a6e719d4992c3cd0fb94c8639683011426136426e8317064a1eec297852d099e48cc83986c527e219ac98588c307ba0a6403484050336253c3885029839202e239bc6db064605ec4dc93de8603284c26c84dd062e12d4306866f0ce240a42b6854f02f20c0439b941b28ed1cde1808149062e136425a860d07a328545068a111cae280a180ca13062e137493782990ce205e4337854f0c1a136419287790e5a1cdc3ec883107a21ebc3d893c9264a0f5416388c30602093c5089321142d4c96337854f0ce205e493782990fb220c430683cb010252446248a1715864c866068a7687a30c5c50984dd24de0a6439687d91062183426c832507a20f5418f8a1114063e6e6d78a6887a3284c18b84dd0cde153c338817924de0a6439687d92052183426c83cb194629841e887ad29222474a1d43d181021cb43ec87bb10aa0f4275dc311117138766c78bb09b8b2d4421d8b7a94270c5c26e93e31ffa342c50c8a1311c62932509c4dd1b8a0c5a26ccebb1426136465cc7a70f52387226ccebb14261c5c26e831702920c943bc8f9b264241a465c87ab09b20cdc46553218e2e230c3ae890d0b621f5c208856d00d132e625a9069197138c67188a0ca053137418b926b24dd3e6e75d8f9b14260c5c81487ab216a525a814cebb1f36284c18b871709ba052419284b50ef21ef429790292616230c3ae94970fb215b4212866b053201a42fb819f07ad4c2e8d090698646232a814c60d20513e6e6908325119a510c43285231e6e13fa509c4dd1d760c5c0b08717283e1e8c3d280431a4205247cd9079120a101c2078411076e49bc03486af0dda1bd436086c709a64f7c7f19297230e29cc8c88a129f37137475d831702c21c5ca0f8f9b1a420c9483494970ada19ac99088c307ae0f7415b8069033e4de49855321994644de19191a0a0d3137475d831702c21c5ca0f8a971f370c9446688651e6e3e6a75dc31702921de475d90690f4e1ea485a8d0b226d49e65e08b39163e2d441008a44a26f12d465c50699d760c5c83492ef02f644da834cebb062e12d42128d0b27393aee26e8317064a3aec97784d302e601a4834936f24d7103c4865069919a1b14a334ebb8f461e94021831709ba1cb4a0f87a1029213549e480651a1619bc07486af0d8a360446588d326de2414376894b0dea0edc0ac8a1314e629dc8c88a689b03230c75d44dd8b9a17140a484b50ef2360426c84dd0f6632e226ec31709ba243448290690b8a360421285cd118a49ac3eb87dd27ee248c93c526b9b02173489bc4b5273913766c084dd029244da8edd433164544de2e284d90f66173425a87791973285465c8a0c89bb41a42e28d8126f6109426e85cd118a1de4a0185c5084a173446284b5226e521461f94c4a26f12d499050698b8a360426c85cd1192230418b8149064a1eac89b890d07be101c5018a15005e28349688201148a41a289bcd810b8a052426c87ab0f4e173425a8779205328545068a61001a280c3f88ffe9d770204041807f279936062e28317064a1de46c0852f27923aec3d087a52052468c46086c5226e251449a4f0da3b62d4a75dc3170b8a360429793c90b92173446287791e1a285c530926b14ee13a446e8ebb143109d64a682749ee72de421d8b4e9e1b17242e688c51ee536062e685c90b8a23244608149064a12d478687a50f46010c26a806501d229cc50a802f142e00b453b86291b0149e61e68672a05317140a485cd0f46135403280e90f4a172446488c1062e0c9425a8905121a101c5398a15005e285c0168a7725a218a42ef83b7019649e45094f0d8b9a17242e288c9118223140a48317064a12d43bc8f0d09aa4f2403280e9205252540158a73142a00bc50b802d01022984041926b14ee18a42748379263241a446e8bf314323a1450987d702a2079c41881cf14de1d4c1f9834f0905427e5c68bc9181a2eaa814c5c51e1a17249e485cd118a0c5c7b9d04d0bae4fdc50b94c924d53c362e285c90b9a12d47868a7314ee02eca544f0d8f6214c42e485cd119223040a48325096a29cc50a802f005a29dc3158d8186f2177c0658a1302a2079c1db935486cf2f445bd8d81163d052618b8325063605241b385790be247fc8718f731d6d1d6e18d8401267d0d9e0a485c506ce14bc18b85ef0eb650dc35790b51a16189c18d8325298618f48149445142629a46fe8a768eb71cdc2698eb686cf05242e285f701b602ec8b483171a360c6c19283671e1a427c3d387a9216a52fc814875b142e284c5018a7714d22bec07b9174a13f0c9418b81491a3617142fb836701b6427ca1b929d8d8a468284fc5c50bee0d9c06d80e3063612d426690e300d2)) (q (ReplayFast.packedGroup 6 0x1a444828d1b121a252c208840f00d216e42bf8e9f0d5e19ac985891b085a488a74fc8c50c1a19c41e38e9e87870c5c0a48741205207c4968942527320834133827d18622414486894b07be4e7421683c70786491c357891aa48f18349ab8671010200b44609246a73b4de419185cd0c1a4b1c46586af0d8223641b780ed020e4fb43029254a6f3020c03f8081142a53049bc5399862e05243a0902904260b049c5c69112194b468268316a4470f7491192d0a6173f1c4718dc5282544de22e92aa9d370c8c74d50299a360844618501b91c62f2218bc31726de1c549858a4d0b9a44dc80d902926d6072c955530ba6de1c5418b938b203640a49b581cb261140a680d93f10cce19742a6902926154e2e9b7831711b6468c38a8a61226f0c8c0bd8f9b0c1a19dca08936b0a9a153c034913700154aa68ff85fa9f3705ec306915123553a7e46388bf005a28440178a0306f23e6a299d1ab06b71c34299870a862f05243d7936f0e2a3e741ad831725561b1c38a8f9d06b64aac0bc8e9f06361d0410893990b9219c465186770a9a01a4836913714993a7e38a8f9d06b64aac0bc8e9f06021d0274fc42d08be4da2180ca9f0602084a18bc3171d3e4dba7f2c3b11fc93a7e38a86c71d3d44de0e392a8862f4dbc38a87ad0f5e05243bc91370e8207c4108831b062e4e2c9ccd34502f2328c937867711b2153422f906ca7171c5474fc35b1f3a4c2218bc31b0e2a0d6c7ce85c9062e49bc46d8bcd16462e446fd8b5502f208a433b8e9f0a9a2c1c034807f021a4aa60d080b8a26f4dbc3d687af02921de489b92a8a70b002c94b862f142d4aa638a92a90e814ba68d5926ea5532a7c3ec8831236b236ca1e50d7863e435a1adc85906b533b69b58ceca3571a3ca005137a6761eb43d781490b921c547ce83170e823f140f88a9f11b61f645918b3d16aa21641148a451bf60d441ef8179085a0f6284dcc790c493e762a791aa9abf1a342f94acf863617140bd860d01b62b3c34a82111d6d0c5e1b2831711ae4aa46af4f079e0e4ba26afc8bf197300b43124acf8cee15bc871875f99e20f6c170829e8cb700bc968452f979a2c8c5bf8b55159e2cf2192c2c108550c5e63c8cf900610c0616083d882930524180942f0a460c040a486970f46357a180c3250a460c0432d8f63119a24e4a18886f0ebe43240a48679062e32e48da868d0a5d32e625a87791aba171433b817927310c5e19285230602196c7b188cd127250c443790c902920c5c3d185791b9e357c2e2867702f24e1232dc1490d224f840a48301064a426c2e291ff0cb619948a8938b118e44da32dd09b0b8a148c18081490cb647fc25a867702f632e47ce871727393e763bc941d1f3932e6291865b19724dba84dc65b1aba052232dc30102920c94396865b0b8a47fc18b909b0cca4e2c89bc299226d426e0a4865b062e171439691ff060219dca0e93e48cb7148c3d193c28a4705242bc865b0a46136a7d2c4a9057a12b25f4cfa5205517ae5b388e316d9148e29183168a5f12d45f4849a8a47148c34881488a4717ac396865b060205242bc8325096a4f5429785230a5a451c9d88c3f216219e43498069283a19948a8832321354ec633c93b0a7ab196c9e1cd5f02914ec624d88dd27374f0c5d548a39e8e1bdc8a345eb82921a4432d8301029215e433c8325096a4e6c03481730346228c83683d711920c8c33b93b10a9e0a6c2f58d7721354e6e19281490e5a4f549cd509b80fe426a9eac65b029215e43d684d4a79b2b345468a47172a2e145988b730c6a1ffa9e1c4911739165675b831b056a16529d7c8d112694e96a159296a7374dbc1e4d41d053219942a7915107920f629c9c031005a188a9c5c67722a20c8c9d851378d2e47fc3ee8665226e454294ed24307b1196e34681488603052432f865b0af219e419284b5062e17ac836938b253a50bc34b8301064629cc6bb93a4a53b15e432f906d0cb64e4c26d830106464a729c9c65f23fe454419193c294ef459c53b538b829215e4192865f062e41b42f5865d0cb619e425a938b118e0c8c3ee94851aee01fc14c91ff14e64f542ed538b8af2197c836865b07ba0c0414c91ff1ab94dee2d18874a6430c6c465527587aa0b5c2535251982a513a457c2c724ea22bc3865081919a4942839c4b527352fbe46a9080944f2d5c6fe8b089427238c375d1a516f5137626e88e30799165687183d489bb2e345e48bab26fa363a26ccbef07120e2c58843d18b2a168c45c43cda75e289a180c72d1195052650984d909ba0c5c19284b506021bac0a483d120e63b146858675210a020404183cd0fb621dc491890528e941ce25a93730ada48cc8148737298d0f4626c86eb02920c9418b8a13060212d41e88ec5121a342ca6343d189b21bac0a4831714260c0426e84b520e60f4468593f10fae248c48594c687a313643758149064a0c5c18084b50cd624341eb8323298d052618b8a1309ba4c840a4941b0ada342c33a83cd0fb6215444b8a4d120a47320a4d321064a0c5c50983010dd6136426e814907be0f4445f88c71d8a342c50a802f005a280c506837904024de65228a689d8b231c3358ec487a312d49b9856d084a48cc9bc93730cd644dc1ee8299053601a40cf83d128b24f7a990c301062e4c84a0d856d1a16243494e532189b21bac1808a13062e) (q (ReplayFast.packedGroup 6 0x446485b921d2219487e10083970e4a44642b2812f243e212c9b4843f1b3a4e329b4c3971dc2280490e8800a6b30fc4241521f84020e5c39284bf223242dc6c5910da43e44341974d238d2e485448680bb1a454d3e0dc819103d14aee3469026a15b25342df86430d8244448d5870699c718f42f94ccd81da04d2576d2bb15f218ec5c1431796b618d45ae41fd873a0e7c576410783fa041c4a58ce2820f041c0fe83651702333438a880d062e1d045b681f104fe36d459f50ab81b64852666c10721561ec49a793d9271217240fe831719961a740b98ccca157041c5c0934f17b22c9417d8bcf17aa20cc3bc88870fc24da213fd0ad27ad041e1b281fd276e203438a874103e24d3c9ce877927aa1ec4107820d04fe09f48558c310a9a41e49a6806907be067c0cd9359242a239c4fe935f020e053a9acc54d00d206541ef8c3106ee4de42e686710d824d629eac36503fa4edc40687150e824e749ea53d7842230c483c53d5901a4e2c1608213215b0b044068715215a3c0a9e1c211186224329dbd39d271117ae47385eaa763021c3638ee2a73b07f418b8ccb0d3a05cc9a7880d0ef24e743d8901b284a238c5c68c0d17561724666539d83fa0c5c6658173269e20343f08779284a4e7454388e3276e2f446fb8b1ea73b50949ccc8e3163e2d447128bc8a69f07f41b28817062e4d3c9cc87150e82084461890ab20f21534781539983fa205c9b4c31727114d3e0fe8817062e0d949c488170e2a1d0426e89051d7e0b046184c81902e1a44640461d8b921b04321861c9dab083c38a8ed50e814c2e083802ca1bf1cd440790dea55303741a552238c4a14a430f51b58fc23142783cb2d07062d120fec1fd1e0e4f5a8cdc5c501c64aa2783c1fd268d3a9e0da81af026938760e98c228e57171434694c28dc72c3c1c58b4086cb1ccc29141fd8ef20c5c3f0872b0e6a3a9c9b7880f1de220440c081731e0e07f418f92d106ca1ec48d58e1d07be3f1c8cd8ae914c62aa45e78bdb164a2e0459f8bd911f63b4417d8fe70abe221c2448d8b05aa20f4371519b91b62f345918b7f17ae0bec8cd436586ca46ac8da8bcf17262ec43178cbb24454b469218e9ea36b236c5e68bd7107646d2783c1730636438c9fa8e1d87b61f3496841fd862e4dbc7788811101e3a9c3998e1d0f6205cc0c087e10ef246ac9a78f0726162ba45318aa917b62c945c09369167e2d5c5ec82fb07e62b4c7688439086e221c0fe85870abe308a9a7d24325a21f3494e8e9b085a5032985c173129e491c3579137033614ca783cf0711b64be65aa852f08762dfa70ec1730ef2387492191ab25a21f3474d91a0a5a3468c33a5137a4de19cc46487cd07b538765f291ab226e2f3c5ed8b9317022cfc1f992230d5e387417892fb256b363c97c4e1d8d5e17142e492fb1c39488e8d1926ea26f46ac4a78173226e1f342a785c1248e1abc9115247a31e236c5e68b5516fe20ec8d2522382e649bc46483db22fb066c38651378cea17248c788db179a2e446758bae9e0f2f6c5c08427167d3aee20182b907a93a9e18b880526dd3a7e18f92b48cdb47fc6bc43c9917e1b1471f43398f5e0ce4216846108a20f2232dc46508c2118c0058f5c879314bc7e38e9e867322fc3d687af0ef238fc36c86db0daa0ce44a18eed126631240058ea68673231c19c817b22a20f5c21580650346154c6854339918e22fc040865b14ed09161e487ad0f5e0c5c122846308c2119419c83c3a7be183219cc08314ed09160a48741048a084418d83c9062e0f0c871840106723c1c455857f0cda0f7414f93811196247c338466da1c615240bd81790cda501c75d4f07862e44dc1ee829f1e0e4e042b58674a26f05ec0bc80831d76234477694c09d771eb43d7808114ef3f8c6248a031c5a285c018898914ed0f0e18d875f07aa05ec040829e848b05243a087af04261ebc54f81f10f5a0c5c15d82c11d36325412280831eba0c041e18ebb038a248c4a182eb076e305c8338dfb07e64de27aec42d08c611947f18c492816280a75dca9f1d361de418083d50786071446183d10daa3bb44998c491d4f4a5c418942a9d3f2374a094acb8db23a9a1e4c31712820f2250ed1651f2d1e365c884e9175d198e3c68b548aeb218445c43c982921d043d783170ef20f241088a1d21c610042ba8f070cc6118c2308465062222e441888611fc63124005917c8cc70c6c3d7877907ba05ec32f81790cc624dca03883110c621847f18a031c4a312250ec31b0ebe05cc32f866300d2232c2ba8a1d08c611444958eba943b0f5449b8863053d0f2618b87af153e1b148d582bb05823a6c64a8fc5078610b4231846519b64d3a1e1c3d5118638fa18bc149062e0f0c38a874120520f3426e83c9186241e420880690a9a342c9fb43c98e2a0b04a0883c920f1137638a87af112e2a7c3ec43cd9eba24121e1c31702920f0c26e88c5149a28743d88691120a183435786c1258e0f3250ec4dd078629340bd88c7117e4b4418b8691120a346c486860d1296103c36186c7297244dc91144dd87864b4418b81490e8207c48148b3f09ba1ec410693d918620d944868ac716ad13761e1831702921d045929029167e0e5c0f8869115950f0e74f83c3062e052434889050f62231450e860d0d5e1b0496384dc9d3f0f0c968831702921eec46388bf284a) (ReplayFast.packedGroup 6 0x4cc64a4890b095e07846874cf9a662337c67c5331825e2f6c9988f92a7ef19348b45331825e537c67c9331080646aa998c12f17b653749994cf999f24cc49fb9388a66333e4998840f025e30c4a6f5331a66233e2a71c909113e2432a70c201237d4cc64a38de8a083346c44f904099f304bc0838bc717b64cc47c98cf90d1a537a67ccba329be0f7c33c94e121c615bc8d18cf91499538659f94a321f20cac5c982010f662c92998c12f17b63e4c097933129bf1834526533197b64cc44708b6d29bb46aca6dc2991d362932a6cc691208145f6450917d1a1d403e0e5900ea92f0b841eb504fa09e19c2a22c30f23b65114a5a949715d60794a6780689aa31a5c6a88ecb80f624146878ecb032a4bbc90a46ef89561bbc0f3803f27ae14daa6bc5bf06b61c1c0dc864f03d153560f88c6ca9a707c419854d180d205cc3288ee30b2219ca7e0cc2710b23f02a67c3af04160a1a834c71920d13e6e1c982f0825f3e6c9c4904d025d5336262911ca9972594a54465f91c62e3232ecc310cba197c89153a1a466242a891c40f0532507446383da9f374fdc0974f0b87c20e4c240412fa6de04bc9a34ce38d1a17142f9921501c6309c034912306164e82291c68d297e42d4671412f9e163e6c083812f0f661714346852319c6236ca65944a99c71a342e28ce2a9971a342e286270be5457604a808f159a13a428d45238a4642d48ae8c26a9930c7c22594c5a48642b2a60c5c50be552f62c685871d6551168ed830f075e253493984a6a3b716f48ed4f0b8f7e041c09787b310f6236c52f8ae5178a2e445d08f0b0c6a13146f782af21f2453c2b38ff69dcb202ca2248f9910608ca3fdc60d00c60c6c204820b26591fae0db90f68b5f1fac3fd88f915ba295c5c68b9d26fa13143428369184225944f380370b5d19468d587070e1a078c0c88ee50ca1278e0f889e2a96b25346574f9b9f364d1aa54c0370a39471e1da91c6a92f25340ef8caea92323845ad5459978a3c2e5e68b911e162e828e6c173235645f489b4f9b820e4e3ca2c86af0d1a4732220c3231f361104005547780d2438c0d0834aa04b0c6c8128068a8b304bc3d986af28b2473630691cca8cf20c410e92fea8b319e446d944f972243e45d0544588120c2c14c820b058d510e7818908a85f05ec1918f9b19aa0f7436b829b001549c61918f9a9f13212c7c44801a3fe49c2097c1070f722004097942f1016227c4508c2723fe510a9b0d1ff0b8a466c0719360a8871924388819921f550bea17812ea867235c512542f8292041ca01cd5f0f714d8e0488093090d448e6bc90ab242a05dc9b1412f9002041c0978b1d177e4cec4038691128e350c4858b3707be448a097c80127ee04ba9dbc00b14054c762c1874aa43f201c2a685bb0d3615fa886c54d0b7615fa6f2d0ad0b624c72549cf03121904be083938f025e500a44dcc831bc904be08388010f7216fc8ed812f073a0e5c44d86c70d86443244dc8db0b7e476c5bf889b167904be40081070f7216fc8ed8779025e1b1c3618d3f152644369a388db16fe37ec4a692430de72164183844d0de612aa69fc8db15c92a4e43d8f1908ee504c64d87bf268e236c90f8dfb167a0a6c871831b285e0f54621845d16a904be08388010f7204bc69f8a931e321de4a098c9b0b7e476c46d8b7f1136506c59e8831221942b61eb83d502e64da269fc5bf23b61de4856941095273c6423b87792826326c2df91db0f7e21ec9db8d3f28862a4a9dbc77911ce11dca199413193616fc8ed87bf10f6236c90f8b3d285e246c621884b16aa4edc5d7942b1c0e18ac8fd83ff1842120c0d58bfca88750bc90f8b3c825f20049fb812ea87b239c58754358aba4822097c12f2675476e404814923b504be097940391b62c8a9dbc6430b92235c9a5c61f022a4e4a097c1070f7216fca0186af10021de49eb812f23b64d2c46d943311362dfca17839d276d226e3bc894d24e6506c418889b10ae21647128dfb16aa077c4165433844e21343a6542f885a50d418d90e307aa0f5c14c82150eea0d229dbd41319361abc549942f0c8650cc9db8b54a85f2ebc35c942ea8671abc321935d09be244c3a5542f97422ebca1586bb0c5647ec611542b9742131c24d93e58ace1c829a5c5bf215a0e741d08ac127ca2ab2856c093011e1de4810825d03e208a455c8319215a4d2c56050ad812602448568486a83716fc4a6941510164442a0ac06903ca14ca9b4c29900d1476e404854d0d1e15fa856c093012210b421a8489157a0f7c1eb817b139504be3bc941319361abc3df887b2822236c59e8ba123b60e5c886921f223204bc392883110962dfc2b290ad26d21aec5d754138052009c3a85411956a0e5c8725403820e20049fb938ea80330c493753f78d221cba9f2c64f26014f8e2a6857e82cf263c60d8167246d42b64a685bf0c8642b438393df901646aa6afc5c50c92357a9ebc779096a38ac29153d5856a0852400c8011a864dba549cd9d15254ede114875106ae137c9cec0ed0c454e3626387fb0e414de631c81309a871a444a3925a9a4725340f38d429003041c43d877926de23c44718add153a295c5e08bc916722c7c88c8201072e1f840a487251a4615945ce921f16f6252440082a11ff230c45b38407121520061cb8801140a25c4066832ea21b08041cb8725097e)))) (q (q (ReplayFast.packedGroup 6 0x4686083812f0f6a193c8bd8ecb1d4e1edc01e85eb00321de40a486ef246651e48d0842103c6067c0ac8151075a03b47b9c8e716b22ca47b98b40a34320ec15e82c1193643a47898a7b043a137c1439499075a239c5ac8b2916be2d047c484ef08763164714517b9d963a9c00c8107025e1ed49eb917b185e51ea8bdc6ef246651ea7b9c43b1c513b2e75385eb0032041c09787b50f6e3b2c757890d0fc23dcc89dd479204b041c09787b50c9e1edc01e8fb390761de444285a714553dce3f081e300c60604032864f007a1de40b99137034a1abc36086c30d8e02ec06f89090de23cc41bd83ad14562d3c5bc8b3717363dcc5d48443065e080c4c68bdf1b7e1c842b18d9694571de441d93d714553cc60ab91871c5a0c7c22e90ac9d9723c43bc8bcb16763abc48687e10e464824101947b03c6018c0c08a5b15c2194c0b99137034a1b0405d80df175a2e7c31584c71f821772757cc0b12193a9e34880189d3f2de41c98b369cd705cc75790248bd7041c09787b51d9600643488107025e1edc3bc8e6b0bd610349c445eb921a1f84237872303e217ac18d8e73a65a05ec8a64e6b820e1de409787b500321a444ff806515261f847358cbb80ca2a4c65d831d0fd932ee0328a93083e0d2406b87ec952f1a440328a93083e018c18d81731bca409489b82e10d861b1c8bd49ff8d22302c0a488ad915a24324bac64f076603740f18d6e915b1a4489a8f0311fe1bbe2dc93e2867724349cb80dd1815059e89d913481d3238c5e8405f9546200200cc12f00322f640838bc717b61fc45e78a6315d21edc12487b50ef2194c7398dc127ae059c5d8805f167e23841018b6d152e11dc0748b09073218cc1fd89f9191625d45d185c50d1a19242fa80bb20fe0cb409583df0d7e3a7c7958b5681d32ec45ed83b503ce193c01e815902ae029c0748d5f174503a605d8b3f0ba22f7c79880e911ee019419692d12751017e00c8bdb020e2f1c5e7812f17b237040f887b7115a00640b38bb117b6041c5e38bcf025e2f646e081f127ae1fc45548a6315d21ed428387b704921de45c0894f11c232ec5b68ba30c564e34645805f16120e7c064833b0c0a180c07a80f10dde025c0fc8fb28ddf368c6108ee113ce20fc2d688848677141c32986af06760a844b581cf0a65032634280c88677368c61089f712ca1afc01d8ea680bf0ecc327803d06761abc302860301da137c02f81568677193c1d986ef21dd059e0838019178e2f3c9eb8bdb025e2f646e087791ce61fc43da87b70ca61724360864306762cfc1018a9723422c244fc8ba30d1a059c65649f986d223dc70f497593f227fc61089bf0aba22144ba888ea343190c855c3b51e33079c01e81592852055a54bcb3f14c62ba45c094a307e6109c1968563031a176482d433b820e04bc00c8bdb178e2f3c5ec8dc103e21edc19d88ad875e347c7c9433b820e04bc3da86c100322f6c3db894f11c232ec19d8b6c8fd7191c9fd923527ee4b9c99f4019820e00649c74167a0fe17d200cd33b152e04bc08387b50f6e236c0b38bd710763c4c48d931f268e10b43f593d30032381c7658ba0803310b410e80ed069e00645aa47eba85e46820b3c12f020e1ed4765812f1e32236c5eb883b15ca2a9452f8a97020e1ed428387b704921de432993d714f63c4c26f858b115a2cf43f593d3285618ac35d860109de42ac58380cb0732382c09881330036062401d88e702ce258a855c3b503ce193c01e815902ae14dc05d80a701d2169c5ef818105563f0602a8fa393ea1a2a3f5c6af15ca2a9432985ff0c8618749ae80ed16aa38a411887ea915b1abc1d788e716d622b468f4a97825e041c3da8a97271e3b2e9eb8d5e9977192434685c50e5643ec2f980e30a5a44fa54bc12f020e1edc3bc8a970d5e1b0436186c7267632ec9c78f1927a6326ca098f89231e236c41d90e916fe50ac59e8dfb13760e4c164921d2022308a65dd38f1e324f4c9238e07074a03b48c7934711b63c4c6fd821d08ba0dba54bd33b020e4e3c9a38cbb025e041c3da87791e322a5c33c91ab05423b2c9e9862b0922005c26384bf17be504c7c4918f11b620ec8748f1316fe2cf44dd8c35019a368c60d822d1dc13e661c98aee9d97190c8c788db14f62dfc59e84df07264d7430e924716aa03b448b8352997732ec9a34e9b91ce2bca67ccaf311c22c1a65dc107025e1edc19dc33b26dd22b610591ab152d1bbe34785b90e0d0cee54b831b0d261a3c8d590e304160a6474d932c825f1bbc66f812f0dde33e42e2869729c60f7c765889f02920cec59f94a305e10cee3778cf90d2e538c765889f029248544568cbb0f660cfc85580e10676010401782869d971a5c7654cf9825e32ec3d98b9319f22f3c97d86af256932ee09781070dde2c945e38cbb19be2e0265dcd43167e251c55594d916d91bbe377812f19f21ecc5c98bcf0d822ec43178cba8ddf04bc5ed8f931f8204bc08387b917b633e436186c7129a16fc95583071f322c945e38bcf0dde3cec59f4f99860e1f847d1885926cd1bbe36186c7255611345e387790636100493a86ef0746137c7cc4fc1820e1ee40978cf9178e4f5c5c08bdb1abe1b0c36392ab10f61de45d192fb2666476c99b90e31f814cde5e38b25073a2aa45318ae9167e4cdca7087fe9f830c6c8ed829b07b6409433581731f81) (ReplayFast.packedGroup 6 0x215445f87d922863b1636289368b6b21544a18d43222216d47628c9113ff24cc216845913fd3b1645f946f27811a6600c885508a225fc34c88bf11861f5ca43854d080a42b2455c0191d8a22ac711cc311b3122ae1428ec511561ee40a4801910aa388c88680691e623e8c565893112661b6c9e2800b08ce3d527d1c94100313d569bb88e11cc62ca41b08b589e63230436289410b7e413a711cec5235522ae76287b902920064455893b243e30c49d048ab850a3b1400c8855235622ac0b98fa31e621b647aa80191e621cdc36d86d91f8e21547d9892707be449c14d90671406388c50651278fb2231c1ee4fb38032215479886d90db61cdc4938d1d053637ec8338c171406283410083609f47230436286709eab196c4994f31803238fc32d854f272219da772c06310aa22fc8e282b718cd3b1600c87b910aa1b144a085bf126222e445f8f5e8d33006442a82990fb21f6c2a7865b0d3127fe005940c8d3322fc7628e3e850b006414285c513fe309c405869919c64d8485a86c50cdd27fe14281491e6227fc671c063233527fe0a485c50032338c033854d0d2a22ac4ff4ce390aa01a47728ce29e630524a0182849dd3230c1a24ecba2861f7a739c6d51d19226e25f889a9a87116c36d893699774a1c5d7492d918224b446886ef0ce122ae0a48855290e01a445f854d27c63614455893297971194508c00b14e527d6a488b9092e7042401642fd924e449c33b428580322154362894123b624dc8f48931117e230c3288f9d26d61f6417e845124e6506c52c87b906860a14a2246519142309c40586930ca214cc0c8867085fb250442a86c51262234446188bf23d224dc6a1936b0fb21bbc33891ab05fa0a64a4d46ef82ee0f4c23542fd8cf246ac15b829905660ad423588b9069201fc2df80bb01a62bb42ee42cb907e1d341658886845b0cbc097c71f0bbd041e116874c809703141fc4019820e012c5e38bcf025e2f645548a6315d2006447887b50f6e1de432986910dde3b2c4a58ce716123ba459f8bb1073218cc9eb8d5f1746032c705812b003625cc5ea87e31066393460e82fd110e063c165912b1b4d25ce47887790ca62f2c3f08c0b03020bf2377c10700962f1c5e7812f17b22aa457480190f6a141c3db82490ef22e043778bd50fc620cc4b98a11167e30446e692ff110a07ec2ae88871c9a0bcc25889f494232f545ec8bc714224a9c6af4a11a71211bc5e38bd917aa1f8c206831b182207c4739497397aa20cc3f18b8115522ba428387790292357c5d18973167e30446e692ff110a07ec26384bf110e393417989f58b0616b44f2897d13aa3b841198dbf09e525ce3488d1b27111bbe0258b81020e2f1c5e7812f17b22aa45318ae9003223c43da87790ca61efc37787e1181606044fa8b3f2946304410193d72412357c5d18531098e031402a832d07c225ca4fac019020e04bc3da804b0dde302c3f08691178e2f6460881f119751bbe5c086910292357c3778ba315262cfca5189f5161228440658ea796da0f849bf49f597b22e045e7869102921bbc5498b3f2946357c5d18bc71552298c57488f10ef2194c0918a1116da0f846da83eb243a4dfc062853107f21fcc6108055133227d434584911762266c5ab8dc324523a260d581d49c87345c7214a978d2e17144848905081a3c0c2bd857113ff514490a404b8096041c09787b70f6a00644ff9370945716e429b49ff93fe2cd45158a9716ee252c5e589bf29012f2e4a5869102921bbc9594a9795fe0e643488bbf178620ec3bc88e716c628443f08c0b102a30bc4df888702e644dc35786f51236069423c8f5494572f0c5df8691107600f43278ecb16ee239c5b18a111026302c40a8c2f02e6078c89b86af0d821b0c36391a51e620eb45a64a118d220524377923893ff27fc54b9480937f302c34e85eb985e2422298c72307f21c82025c04b20361de42f5804b145604bc5e581070f6a00647538c0b03022cdc5808a5315322b643f088f10ca60bf45cd864921f6036450842fd8c720146608872104063e8a025c779020e04bc3db87b50a0e17ac75387e10a623a0407494250492491c0278045009601443919209110e2214a098a7b1e2607ec16585830b5a12c44f289ed12fa275477089bf046613cc17e838908723a22298c12f020e1ed400c85eb14563a9c3f08c0b030214c428387791f66491e41d8c9b0e464824874888514f6080c2ae92469f6723c43bc865315c2296c5508b0527ae1c8c9048d5f04062e7c31c8fa3898e0fe402a8fa3186914c659d9047145e2ad4283877924ea2cbc3248d5f0a623eca93ac7232412221c4428a7b098e0a9c923c58321953a9e51585eb0032041c09787b502923a9c9238d5f1d0224341ef917b06d23dba923cea7145617ac00c86790d2e3a048bd8e1f1edd45ee4718b029d4f041c09787b5003217ac51581491d4e1bbc6af890d07be48cc8bd523592963ba28d0cb2907322bca8bdc8e726bd44ee34d9233120d433616f8246a04b05ec0414a2b820e04bc3db87b5003228ac765c3b5007a1a444a581e70c9e351c1ad90cd0d861b1c8c392f11c5928ae765901b020e04bc3da864f22761edc76580e9007a006481287e31456239c2dc923316cd44ee765913b20361f840978ecb204a03a289dd38b00313b2e8bd8ecb003246843f08c2f2275)) (q (ReplayFast.packedGroup 6 0x373c7ae89368a5f0f2400c8ec50f5a1ebc45f8eed13fe14ba1e4c0191d8a1eb43d7889f048a0f244ff84630a5f002c53b4339803208843d787ad09ba3b1419c824f10f6218432d8fa3159624dc8f488bf118610b422882450e6a209c0b986710cf24fd429787fe8cb700644a0865a849f215440290b10fde093c4ff9297001631247f18a1722ce280a4ffc46513eb49c403f424f8b92233c626824e867300646408339079b24ec1e64339803232044fa8ec50f5a1ebc1228339079227fc567846308ca29da640c81b104e05cc33649ff803227d419c8acf010527d638a8855100a1f6414c88008fdf1c547ce44dd80321b141108c8100321fbc26e893710aa4d6a457c2c121892286338870d113706e40c8942c89bb13749ad48979d322c2a26ec22106ca00643f78e3f117e227c3a088971286233c46888c311821eb43d787d909ba296415a948701024f7406b80b926ee03b44fa89ff19751fbe110836500321fbc9ad48998a9201a2423c56f0ced0fb683383ed22f11fbe42a88050b5d1ee66bc921503864e0a2d7c71526d6126e3ec8a590e81017e2a7805e850b24ec42a88071c4624c213ac8cf1e6d0886142822104ea2f0466f8e6084eb126c00c82211286196c14286c519be3ecc22885af04ea1ecc3dc45af928624dc418877917922eac2d78c0d163e1ecc5c642758d8a250c888867904ea22642de85b723d2154c33747b992861de446e8bcd0fde2c8a2d7cd49126e1ee45a8449b8936006411089430b8a196c3bc86c50d1a32b495d866f216a16bc2288179126e218484d45af8032250c6a8865b0ef223745e68b91175e16bc60647ef9a9224dc5aa87b99062389231fcb911a122eba2d7c8311a861bba24dc0190442250c2e2865b050a1de45e48bab0d8a1a3495d866f171a42d460688311a8624dc22886ee844336647d185af108e08847308221003236643628ec51f4616bc423863f0cb60a143bc87ef0f72141c7aa867909351fee5d0862b175d126e46e8a5f154a2b945e68b7f17422c8c5aa889b09351fbe11080190d8a36647d185af108e18fc32d82850ef2194c3d991110cf21fbc313933d0b7a1feca6847efa2221ff446e8a5f17422e44a2c942b0fdd1ff656c915d1589088600c8d990d8a3b147d185af108e18fc32d828510f624443bc8bc117922b7454e8a5716f62e745d58bd316a218ac1c4938d191608845c687b31eaa2c7c33c822927361d4425f8c82844318ac2748c0d098a36543a882d3109e453c3fe8220908f490461890408c7f16bc7d18d9900321714362868d195a4aeca61866f02f205cc3dc81e90e1a228444c856b126e438c03483d3041622ba2d7c0190d8a18fc00c8fa30cb63664142887b0ef216bc3d988471eaa19e43ff91cd1d8b118476247ff96722b7454e8a5716f62e745d58bd30c561ffa423c847003116be31f80191f46196c6cc828510f61de432987b9049216bc4238e61209e23745c8504fa222237452f8ae517425164a1586350fdf13143f78f9ba29e3f022d7cbc117922ce456e8a57173a4df45c68bab1bde131427482032736453c6ca90e10b5e3f02423d2271862207c2078c668cb71b54886904e8c7f006436287790c7e1ecc00c8fa31aa2366414291db10c2196c71f88d1233518fe00c8fa30c7e35442e28d99050a1de4362868d0cde42d44238bd316722dec1f98f9a908f23745e68bc517222ebc60688311056211a914cc590ea1487e9b18ac091370e2444d452f91ba14ba8edc82b2337466c8e6ce6111ba2f3459e8b55164638943e09118a3372f4c59c8b7b07e649e2415c8d11055444646e8ba11722131424d484791ba297c5728bcd17222d545d784e90ea2303442387c11d0a1c8425c8c589cc323745e24d99803239847d986c50d22366284bcc5b11a2425a886c5c9119e39cc9118acb1c7e218c9a950ad96ca2d7c6c78b5aa13720c44318c4900164e9284bc0870112218423589369b333664460846c9b3324c44488d98a09f172436a88cf1ce62b2c71f8863137a093a7d9c28526b53d562df86c506b64cf43278f55118219c40c894d69eab2b2c8b8806503223b8a798c46712653b962348dfa9d8b234471f463f8b8a1b544678e73159638fc43189bd281e18fc12749bd8daa071c0e189bd0ced39861429427003138362ec8724937b233c911909a925b07943864651876a12b22dac19713790a16142880b184e228444f80190b6a1b148e645b5850a227c00c88550b6a1b148f486508b6b16d41428c2700321b144964cdb91a23832496c5c50ce205b434cd3390ddd16d69ef82858032215414285b512861a6400c88550b6a250c6a1828502921a3436286ef8b8a19c49c185fa8d331b1440089310532425a2dac0190d8a00647d18855050a24c449b88bf26d61f64346892c850b00642da8699050a250c18786ef10aa250c6a186c519b624dc22c93c0850b3e8c37782849c473b9471146ef8d2201ea142c5b50f660a1400c88551f4639cc34c887b0d8a47a44988937117e230c46887d926d61bbc730892d0cf24f1405c80bb1d8a513c5e24ec5a79a2f7c8b54c919b1e2f324ffce8528d522ae9698b548d33006442a8699128611447624699803221544a08ec508c621543628931117e1f6414c91ab125916d600c87b911561a6466f88551286350c2da8f3119222b2c4ff4f319286) (q (ReplayFast.packedGroup 6 0x21b441881bf0e2a088405887bb0a064f049a2849a8a673bc43e286930e69126e38a8a77119502d600c81bf0e2a088405887bb0a060d9424d80b50a66230446885b526ee203c4088945282914ce49889390ffe25149bb449b86ca021424d8811268a32ea05ac019037e1c5411080b10f76140c1b280b5118223442da8ef110221a4c338819102e214cc4a2944c8b6b1c543a087d70fb2126c2a682b50cb646ac33840b5803206fc38a822101620d944988939128a10b412786930b6a02d42e6930e816b232c33880b5063251322dac8e116d22c3c5948b590a530fcc7f3450390d6153c19c91ab0a51140605d8bde892b21ac69240b1837e1ec4110866d0e2a0d9400c86530fde46ac2818501016216d45eb8bcd17222e843fd8baf09d2087ca2581b5186612544368dfb197617345304cbba35643743374c33a3562304619449595ca2a944888779092a24e43ff8b7f085a16bc5aa87e107120d4411880570fa116d600c81bf06ca1fbc3d891ab044219b42818cbb0b9a16d443692ec8e6b05b433945b5997617344608019037e1c541b287ef0f6246ac110866d0a0614040588779092a24e42d7824f0e6a203c2e08cdf00fe093c0c085af101e16d493393fe99bf189c57681e30e1132ee00c81bf06ca1fbc3d891ab044219b42818c338cde19c42a690dd00d205c4a2b45b58ffa10b42d787e111c228dc53e8b6516d22d6c5ae8b5f22f242b45948b5900f23a1416481b500ae0e4c76c8c228163172446786250162232a281c71506ca1de404380890b0221aca49854f0b6a126c61988c90b9247a43ef867302fa24e43f087350a062514149815b030210b492885a50b4e32ec5b58b3d16fe0f841e04cbb91c228dc53e8b6516d22af418b8b5b16ba2d7c8568b2916b2223c7428079036a0e4c76c82f3184519b61b290bd0cda1eea640c5a1236d2b3e5918bcd119651b46d78b54954723447ac4a77a8da3d62448cb0f233a2d02336c5c50fde47fc33692150cde15343ba47ef841a40222dac8c1010e0224604849b0b6a3bc234cc4f7228d126e38a849a8cb752240404495926224e422d8459093212542d78aeb00161cd49f7452d86720a743ef43398a9e2a8a127cef10b5d06fe110801912221de432987b5049e0ce434c8a5f154a2b945e68ba1037e20c429687fb175e322c3a6874b0cb613bc4e08b55046231649ad8e0710da37ec0d387d0837f2f145d08b6b15ca2a9452f86531ce647a449b89310ff62ebc21688bf11a22d54645935b11d650ac53b852f16fe0e248b1835106a612fc0df823101fe40da34cc01904421ed412787b7159e196c29683390a0e1de43f7869911224d6c436931103be14cc1ad83090cf212ac1ef946891230ba444846998d3251aa3f7c8d1126a0ba43f74acf803208843da824f0672141c3bc893712622344567946b1ce61a646a1845926212b3e00c824f126222fc8f4822126b629de604868f13790ce63468cad28760d6c0dc83388a5b233c29689349383234449a82e91dc926f62a78e7a9123116c98847ef88d24c4232dc86b26b514b617485c9137a488c63191b71c59093e32d8bcd178a00644a28b7f0a5a2e845b58ae5154a297c1108bd7049e1edc12487b50ef2194c3f78baf0ff650ac64589c111a22d541c4842f1122458a4e0cbcd128a2dfc5b58ae5154a297c5eb82490ca6270441889250e961d34277821d22c62d549ad886d1bf64afca368b0706e20e949dd49c195ca2a9452f8939085a1ffc5aa838922c222468fd8005097e1244950921d1f811ffe85f84671bf51fbe5e687790b92233c32191470c3e137c076874b106224e421689bd1bf6119c7648b548cb751ac9ad8019128a14b412782210f6a1edc32d8925123a20c428387790fde1a6443688310ef21d3410e931128da21e4960802c8fdf1de43218cfb228d196e00c89450a5a08843da85070ef2196c46888cf0d332384a098b63146e2da455e8b5d16b2394c5af8b4105964e34904862b19160e2425f9161087225844f685ad111e0be423c8ec30d0a51a232dc019128a14b412782210ef224e432d8939085a2384a098b63146e2af45ae8b591ca62d7c904862b191612fc8b08b41217e119c8bc465b885a08843da80190b9226f491180ed1c5a119c4708b591d922d022fac00b23122832296c2210f6a1924656868d0bea06e4384852d1abd17d634686988a5f116422d8dfa849f093c9ad45298b66021c2d2934302fa14a44e0452b8c4e3a849f643c9919e400219cc5c50d1a32b432493830be9093e00c89450032153c4358221010e0ce426e8e7b117e24e412787b50ef216cc61f85290a5613dc1e4946b17991376032857d02f90f26044808708d64774490842d09be153c4628c090cee00c433c91ab0d261bfc7279383013e0b141618151069233e43a89413079a08741e4837b06e90ce6110824f0a9e00644358089010e1ed43bc87d70fb622fc46288c714b20a7415b8939181219dc0418063085a19e437d8e4f2706027c4a2932b0dee1bfc91183490a56054467c83cd11c2394c99a8a7d157a2ca48d08338879b2e845d78e0b16790f264708e53266a2af4594833996ba2d6404d8530849f00642e2868d181109164318459126d0886110801909ba093c3628244849f205c1e642458442137400c8ec50f5a1ebc1278339079214bc12288191122) (ReplayFast.packedGroup 6 0x308a65cc03119714fee1828239051d4fbea4b83daa7d7187c0848d76a7cb22f445982dd06214f8e34e8d0ea7bf045c7164fdd86a63f74a5953dda8fa239ca2f891a9cdb19dc73686709c2f0c7c22e8e16a7af0df41c28b0aa7a724342bf9232a79b10b49e25041a0822cea9e2c37d06a54e9e9d393c391c637129e0cc750ced4ef6162842aa27726fc89d46658cca50729ddc54f272219d29d9c78728094eb63068a18a74f509448d45bb8b7622f29d2c8191e3d44de0b99136a743342c52650ef8636438c877834504220374034539b881a346c6658173229940a638a880d20521d040a4873c8ccb19941ec4ed79bae38b47f190d71dad0bf63ef939105f94e568a8829ea71f0bec592538b886e0bcc243537d89de1d2a9b0c6db1d7f119449a4e4f9d7e393c919535d88760df4600535785e6221a89dd13b12094d1e4ff8dfaa68b27fc772933f81020c8c0bd89b893ff1b6c4ff533b88c6119460b4bcb88c62f2a99cc04b06554cde25782db09514cb646d8b54a657205c39e91bb27854c66107930f85220a3416c8246a1231c5484852f58ef61f8ca0252f19b7e3e54301822f1b4d4b261d692c8a5db12dc25952e794b21f62701c4591c054b660058a16a5a33e5c66d8b02a59b1c54402936aa58330d42984c198cf246ac2ee8c350542306295bc64f03ba1c2a95ac64f0b7e32ca2d7c8051282215449b88b30fae16bc2df93c8a2db1fd48b64c838f02320a251c62b0945438646790e08ed3234c3b4525b8fc602628ccc80d233145f671692b6913f227c8be4d8186463602911c697256945d631d9174a3771eb48dd4f85882a3e12891c81522453d6643d8f58a3a70c849114e09919e382286dc32121b537ce9758df29ce72194739871712ae340c46789310dbe2f7417087df26d615c457590e70eed35ae4a392411ab6496a547c94b151e35ac6544c0186a603fc07e8c009d87281c76147918f223032251c0170945438632191d29cd739ac034444182f61102064c63901911ffe46887fe8c5318a487052b79bae4c628f0c8d123c1413e37b904e85971dec165517da0aa45f26c0c8c71b011d7e18d875ea56b51248e652b38b864e9a784c8d71e114a9e46992d8a513068494451d1919e47427c2c0631f09453618d914c8a671b1c29950979276425a2cac0670b294a860e593569a6b0e9c69a5279a56e054a7bdc78f1ef52fd64668bf4a35f11848d74e49847e392293ac8c927f51fae2e187ea816b1b4405a52518612533a7acc7451eb11cde39b860c9ef323547bc524782e64f7264fc81f193d48b631e9462a447234496050bf91a242fa90ec8cd2459300e4698c02a003170c800506b8e2641aa1b6c8cf06d947ce1d492f0a3bb1b2c96645e591a217928edc8d723e5432646690c8a1b7235c86d4c8791a6321a756c23f1d592fa61df8be8848b250c1224c338d8a30ca8e6c697298146de1d193948a8723542a150d38d964bd2863c94b218d414618d90d2837306e48285055858a4152083cc211b462ff40838c1aa36702440498488a06720348194107907e041a8cec83f05fe1d328cdc83d17f94036468900c909b10f4426891a909321248c4c2310e99431638a880d0e76431439e514787c22b4a7b0c8ff1ec23c0a888c5711051443610794a0a18b4f24858d48514b21f7224ac4951271413e37d93bd0a7d36261c38d8881cf02a40c980e692a3032c4a85041966a1f8c59c5037a7c62a4a806c93110d627027d9c2e5048d3e8e5eb883b17b53e760439470879b0f345834f5d8afa20ba7acd42510662f527aad4291ad13cde2628b9282fb0194033854d0d1e32ec0be4ee580162832762c1f11d4302ec9d64e99a9aa0d0a73dc5c90c3e186c63c835a8a93021c032868f0a9205f2730c5c50d2e11b2727c8210d36241224dc49b126d38fe3368d4286b719bc8d986768097033402540b181620064110835b19f5388e4758b7a9b33332c4868741058210826bccb51175631145814d25841e4fca67dc93d0d2230cc3368d25118217346f48935182a33ec7004d258d2224f42364cfb8b3a19ca67cc8eb143131065be856916ed19865bd838916a1125604393b286cb2344233893886b702c4110835b0f6e203438a83650e8209fc54f87dd092a198483c82c104251256058822106b61edc406871506ca1d0413f8a9f0fba153424a8897a0f219c41608891832a01a224ac0b104420d6c3db801927d61c54406849506ca1d040f8827f153e1f64436877914de20c47e38c3105823104a368891112e2de45888e251685225e6da8897166d22465b28b69161e2d6417d889094df419c60b8db522f10d6e058801906b60d9440687150fde4fac3a08c3103e2083c83c8421032a19c42e68a6f13fa36d450a435b8162088400c87b5127a1a441ad8c3310d621b444d867319bf1f142eb4c338d2224f48f4846c959f2a4c551c54d0fad29de2b193e4923b0adc14e48af982e10bc7f147b9874e046a39ac063042502c6058935a8cdb021c04288728b6b25146a441198c8a0462281c6f70cdd126e34687b8837f26640ea40b5928a4032058c019037e1c5411080b10f76140c1b280b510da126c6fd85330e824a142da88c111a224744958cbb115e4dda2dac1bf016a006438a822101621eec281886d093637ec4189345159d126e00c80b5106202c45518019016a))))))) (q (q (q (q (q (ReplayFast.packedGroup 6 0x12d49db85a726d9531ea4e8bc30f2a2e3a83ac71320e94f8e74193e2a93b1e3ca7c5483843e1d241aa4485998647e46d182b109092fb61c48bec9c47388c5ac543b934608129f1c86304424f8a3dcc31906e21ee41bc53e3927650ec8f482db116a4f8c236520589de13c4902543b90c624ec49b42a387c6120415183c0a86f4d8c19a8c2107c61202a18c3e31841494e389925295cf0bec5734ca5a0ce32949db53ad87be3f9a9b6c7ab0a714d1e0128edaa68b2d644708b7ea67b203481987330e814b9e1c483509e63234479852cb8f5653c295dc7ab0476180c26f8770a1fb2e3c6ca8bc28293242487e890480bf017c0a486c512824aea935c451262148b609a8aaca42b4fcc01f51e3807a30f284dc23d242139b673686769b4b00f41454d5f875a00f49fd4d51876e054a656cab521ca2ac2604c4511b4a53120a4c6c500be32b43248149015243ea0a4c1490d8a017c85e8d510b8a1a3460480811abe12d403f8dd7006228e4a634b218f2e2c827fad05523c53cb61dc82889e3b119c9654ed7a9063fd4577414980be171434686c50c9232b485e8d510cde20946af8f2d0292021c2d985990e0e1c2429e8945032207a40a190fa9abf357c02f4e6d8b3239b267cc66d038624e2533c3b51e39287645f8934942b11940bc9150913b1c4c5334801906636da39bc74b1799196e67c91788a4723ac5b544138f6e00fc29c417788b221b449b405f8d8a104c02f85c50d1a32b4604866f0a9a05dc42a89410442522c49888bf0a4648b4402865b2135148e80a880082ef1b1465681770b8a1b14346866f0e6e32b42918d51082630242a6889d26221c5432d8ef102e305c4040489d8e2a37ec32d8ef102e2298239bc6c50826148c38a868d0b8a3024656805f10024cfc0bc8299102238b462492d90fb2332499e88311139148e3628cad02ee171436284130d1a017c2918c090e6e1cac916933f0daa312496c8a1d252d1cde36285c50d1a485402f87b50a46104c362868d0b8a30246a88801267e3b5c39b8a15268a1b5414c8dd718924b6466992970bea272c50d800d0706374460893b703e20a2ca3a877f057a0afc25c8831107a34742168c00a45b171490ad4370ddd426e973873c9f5f08448044ed78d8a104c400933f29d6226c9a3473f8e2a1cfa62cc75118b23a12450c83118192276606929691371a5c40a926a8db324fc6b346d59dae23447f1449b874e0dca209c6c500be1714346866f18f2104c467922c88271b544a285c50d8a1a343378cad00be3ebc11082452136126c43094311136228437785bd113a05b422d80690956104c36c449b928a1714346866f093624dc24b8f2ca1372514228817902e64db484d4faf8d8a1b546a8805f242a3eba99ec7830f122e3a90ac9450b8a1a343378451126e1674a1d88729b232efc5c48d91174d1b563628d5126b61b54362868d27591b5602f86c51aa21b542e2868d0cde48542de85b70aa548564a08cad0d1a4cf4386864b269d1b664a186d90b8a19c449b886111361bbc90a85f302da41fc0a5949ca13724dc49a909b117e50aaa83c77d0f122e2284dc861213553f63c194fcaa0b332c034890d05821cf284dc86321363b943be8c48aa070c2c14882c3116d54061d991dea93b12a4a4e84aca9ff1e243a854fd8f322e2aa7dc90512122a5c87ec46f21f950e678289088dab2374991405f80be1b544669439195a48b4057803080bf171402f868d0d8a32b46048f63038613fc5758a38a9f31e645c454f797ae1e3c5e254f59f8e0cb2730cbd7164637dc5bf47338e66052202fc6c500be4d6c6a8c93d1cc11b6649d8d5080bf2334a7a871710ca4cfc36c805f1ec611945ee46d9919a1b6436d8bdca9eb1b1486485c50d1a32b4337860d02f2020c2a98a1929ea24f462e54f591ba37eaa79c23b1fa953c611d8770a9df0c6c75b8409056a0f6a24ac86f092953b64d98378a9d7171436c94e98a9e4096812867699a7002c0154a15a67e27fc50a906702f6334aa73c00b0019539638a9112a9c322bc8bc54df91c22d62a6ec6d91a01536622c908099a71b64669501790d2405aa6bc8671379354e6a98d68a6f721a43ef520b806200bc04094910ee21c5c43a50c988c6432268ccd1915d6525c3b84d19a6f6482c3b8808105be34629bdd37b05c6346404054d596fe10ec5aa54d18b3e168c3b65395a72a0f72a67cba317b22f545e38dab172553065d88b3f16ae0e045845325a64a2e7a80ac29910161f62792d015178d211e0bd88470c19373e0328f24908f211c6e754b38b9a5242a4cd48915d6318c3b74441a7de1102a4bc2e910e9524601780310ee54c9641a8b9c8ccb1a6c9198c310d3a302c14c866487970f2c4648de51026153448693250ce50f2e46594010796205448654898ee6379c3b6547d8b3a16643b654798ede16843b95471899e48caa37c5930e1d518e033868f24dd516646d8b06a8af1e1c6fb544f8d8e49ba97cd2f917b53ef60058fbc9a330c8c68c44978b6e1b0c45d830d092e46ac386544d918622fca24c29b1aad08661618218a88b23048368670a8771834040542f86364fbaa16c71505323bc43ee542b8e7e1cec2b88068a84f0fcc59f473f8e7e0b0c39d541ba65a2d5aa0ac451126950360738348a80b0194031882ea807295c54e8add18454ffe5278a9515aa) (ReplayFast.packedGroup 6 0x3a34a918c63281e16744c486452781032608c8925108e1b1450c951301922dec22892710105032650c8119108e2494a8994dd17922eac36284bb16a204f41c4822117a203243fc83c281932f245e8878300be2e745d5862b071211dc2c0889902361fdc47988f5142e17748ce84390192500a50bd1fb06a208c450b489997922f441c488f11f060f0a3dcc4b50921088636282210b6e2b2c43088b31176230415f91ab0e1a19bc3388191113112ee46884611269046609e88f1108e12ec9ad8e6d119e1724362817b02f2548c3dc803102311a6646786c50d3239ea3dcc6c50f7112ee09e88f109764d6a35fcb1107422bd224ac6c5119a1c4ca0384948cb745e45948af32a2e2d02291c0571dfe221225dc945128204f442386c50a46196c50c8bd117921e0c25d837b0cc22aec6dc882a8977017c5ce8bab0c5625045e88783128a2dec56e8a570b0223c436289110ca6046c7c187f10ff21fdc479903111ea17748ce80c9142e25b46d18b51139e27dc41586bf10620d9e9be84ca819302ec5bd80c9202206145818b3906ce0ecc18d91b882372eac3c180870d8a0f0c5a888d108c220ac18f927110621d34a2b821d163e2aec1bc83ad02350f0e02f8b9d0c561e0c2c08087097619e41e144bba3d62b7452b88fb07ee0fd450b91fd0976223c23c8c00942f2b7454e8a571b46500c07f91408d7f29fc74281b50d7d196e09e805f0cb6148c43786c5119a24e4216882b0b02021c4a2894100be04f44238a19173a295c54e8add17a22d445d58b7b0cc247ec76c8bcb0cf2176c60a8713247a285c03c8b8c982b2f444788f8317821e3c263835323d603fca014bcb810e0f0e1e18082942f3b646108999142d286646e813c942f4d8c45180ff01ee0cd40ea84869147181c69783568cb723745ce862b1755148e09e884713fe3ef209ec8470d8a148c09e85c9119e3d1c74695252a46318c2ce940f1902262433b864508c231d209ec5230cb64d6c42385230cb6228c362813d044224946fd85b71596218445d88b311820afc8d5866f2a2a19c2492c6c508ca05e49b0944511821a3c338413d91461b1409e84511c7e49c40418dfa91471b1446694dd126a37ec232935a8cb7211c3628c330d2254bc49a892518c6196c4c494bf0b3a38b232dc9252a5e211c36288a3142e33ec8e1865a942f228c49286c52a5e24d42168c3310621a444238c311c9e0f0c50b8c49252e4cec36a8ee51396286c010877d0e9613c42779160942f1b14a9789350d2230cc2ce9343078e37a2451c9250d22211c36294dd1146002c6f48c150ce6317477149258d8a54bc49a869103864d9462e93b091471b1474194dd2a5e24d43488c33108e017c9b08bcb1862393ca7883c31dca4db450c8dab142d148e42386c51282251449e8925027a233c7368cf91bf64d6c36288cf19f205ec29187b988c220ac2ce85a1114652fa291d0f509be046209ecbd30a462f5c5e98bcd10661e0c02f874d043a2dfc5d78ba10ff61d2c2779323154a297c57286c50ca618445aa88d108c220ac18f8abb24e221cc33683790b2e1ee408d8b3d075a193c09e8b231cc21c2485b87e7183118463a684ef09e22124902916108721842492c93d124a4d6a50ac8cd0d8a24e42168b6b0e2654345918fdf280e2cf2492c93d108e28544928e6d02f205ec6fd84fd0231285649e86c508c220ac18f886f1bf605e450a91ab2a31249642392c5124a21bca995535a0220142a99c6c5127a27d46fd52c580be24f45d08baf128a2dfc5aa83890ff623344a08bd717a62a9457288470d8a24e4216846523f637ec2c0835306a2311407f821d213a2c8c9628fd52a65427617d8225213a121aa99cb911b562f12a98c6c5186654bc17489349dcf3d1c1748e8c908f211c773935aa7c7233443889309dcf1b1461993e310e233ea423cee70d8a118c49a88c10d8a02244238080aa5f2304362869108d939b646785c90d8a19c473686f70c354b8e38992e2aa5b19149f550f597a62f3487a8bd68233233c2e486c51312046430d4ee7927a4d6c362846324e20202328c1db0ca11b6e46886db1dcd535e4318f3089bb1c5c7b18bdd08d2153c69084dd29ad54ae40d88b6aa53541c3a85527a7462f5aa92c5c9038e070c7368988aa47002c65c5339a672176aa90c05f22d514b62a788bf0a59547e0768e84a31320fc8c4547f928651fa8a3c1f1228d2f764688f6310ca1c5c2348bdcaa3b08a412e495b86a603f44ad9509132a0594151551b869a23442308f8b13ea1b521e5c66507950bf64668f6310ca1c5c232893117ba153c19c82fc96a72d4c1c18b3aaa1325b46d189592a1203f489755198ce223249ca551788d2126aa03d391280d54560b98898986324fc2288407126a241c4618ebb1862345aa89c00b14314226a2b90891fcd0ad625885de853f0ad414f551187660d0a4edc231086e0d424d3c9db134d543e17c87e9110d4afe19a8480998743a46618887110a47f419a449b8632126a634c8cd0a8608f4a8692bf18d1543611e8fd48937042c24d550b805200943038a8caa133b8460d80fd0281407605d80dd0bbe332c80e54f98052009410f8a8c8cb7002c32d54f188ca539aa75d2210e452c8605d902c96372c6c5908bc296371e6c58d536d90de20c460b8c691dca334c50c800d0fc63734787878f110a)) (q (ReplayFast.packedGroup 6 0xa0408d81f706b6380c05a93108237336c08d435b8d8a09d414282810232059c02f8ba1201a2f345b58baf0ff62dfc5aa852f126a24dc460883110da05f46fd81a703be32ec1ad837b1f490d6e15087831c264df45528a5f15ca0d9ca8483eb167a49cc25583091c4a2c8a142c6c50b92233c7a38ee72a46071c0e182848503059c08c835b08ee1b1413a80b100be194c0fb88e105010d6e23b86c504ea017c4888653201a2d5445184850b92233c7a38ee701da45dc142cccf131219dc3218c78823321ec0b386c5267e546c1108c0908a20464a3141678d8a0a14a979531126a0d6ca7381670116305a13ac8cd1d99059e23b87bf0d8a017c619869102ce54bca988865126a10b413a80b106b645e4508906708d6334c1f0839306d24b445378fe7090207c49db82ed075a0a421adc6911866337c9b24275937e46f448541078192250449e827505fa549c064827505fa251408394df019209d408388e107861e0c064827505fa1b144a08945127a041c1ad80b1092a2ca41c9836a892b017c17e8b5d128a022404386c510d614b47c5846b0a92153c49e89411156394c4de8b630e4623143c281f10cde19dc5ad9383209e4f9c90a436b8192017c13a8107128a022417e80870d8a21ac2968f8b08d610b42a78b2907e60cac19692b91fce12049af81f10176073c58782ed075a0a44144803d06d649b428192788787032413a82fd1282251449e810728d60d6e04482fd010e1b14435852d1f1611ac21684dd2a1a12544708b0f0a522ca2083c94501120bf4043886b0a5a3e2c235854f127a25045bf83c3020e1a6437b94be820f041c49e894516fe022417e80870d8a21ac2968f8b08d615242a7894106f60e4c1cf8b3d160e22ac4de88c51cba0d6c33780d30dfe1bdc0a9410780be24f43fd8941128a022417e80870d8a21ac2968f8b08d62dfc1e18bcd175e02c45b58ba1085a47ec32d8b3d020e22ae38a9406820f1e0c49e8aa514be2b9402f8ba10d8a0bf42a4854f10d616040438941178a26f44628e5d0cde027c33c91ab0df612441508c3f098e12fc26f8107043e06d4301465b8f060f8487f832b1fbe3c2c58381f116460bb41d68291051200f410e8d0917210f0e17e886b01121b1450a84dc85fb153c3629391204909d649e8941019209d417e9527019209d41e1893d05fa251432d934487871b1449288ab11a217241e181172a45196e36280c904ea24f417e805f0502238432d48f59c5a375c652465b8d8a24f449288ab179a37ec85f8831127a1e0c3a6821d23a629821b3d1fd06ce2212140c925115623441a68b5d16d62d7c5b29179050242fc41888f507260e7c32d48f58f0618ac8bc81a7157a29f451b91fb1916330c3fb88f5257d24964368364850318ac3c18abd14fa24442168939106221b48bc81a719161d34168828091573d8c2338bdc85fb1b1499f951a84eb24f44a289410192088417e95271282251449e8221115625044a2893d04424d14329805f0d8a25044a2893d044202c40fb83c301da0e246ef805f1282251449e82210ca61b1405881f707860e242e486c501da233c1a9842d04ea21b48bc8113197112161c48ddf16d50f0e4678ccf12d226220fbc91111464b4ca6f88e122d60e244888a3714fa2af45af8b650c561e0c64581f706a20d4c600823101fe13bc3e8860283ef2d948b583890f062d7c3158abd146e29f46458911085a10e421b8bfd1dc21f444b18e0714fe180c85693bf1bfa00e407e834f09be193c6d3874d106224e445f88c3090a4cd46ff8b0f2252540425a8b2920620fcc1959011084e07dc1e144858f0618ac6e0938d090a3ae40fc86851b45228e5aa8bcd175e1fec5bf8ba115ca297c5528b6b0f0610bc1c491fb1fa60d4c118822f01fe03f46d386030fa21a2402b937d12b60d9e2b2856709210bf60648941128a24f41109527019225044a2893d04420bf41b392d31282251449e822106ce537c1b388e100be1b142e48c0306ce45ac1c48f63085a1c5c466894516b60d441a9821d01da28e466786450dee2bcc338847d22ee2ca49b592e30fc236545b143678d8a17246018f63085a1c5c43288cd127a251402f8b5516fe2e845b58b9107123f4c6ef821d01da28e466786f70ce245dc9b587e11b2a2f147ea92e316463f7c59e42fd819225044a2893d00be08843628f63085a0bf4969805f0192251449e894104421b147b1842d05fa0d9ca6f48478f4a452a1b3d521250e0e243628f63085a1c5c43288cd0c56228c1a88c4501fe087447090cf26c628e49298e5301361dbc26f84ff0ef2180c3d58057213a2c3a17ec71710ca23345aa8baf0ff62dfc5d08ae5154a2dac1c48d891fa6377c8fd821d01fe28e43b784df09fe180c3d58b23213a1a242c2914884431b1402f933f05fa27fc6fd8a111c5a002c6248c171fc6272c50d8021001a00c43c1838913124a5c3158c8b108e1fc43fb903111ea467444c842d087208845fe8831139a30341b348999802120443f937c908f1e0c3158c8b071247ac423842d08720884770883113ca221460691fd0b59211e04d83511db20d4c11780ff01fa2ff481c83c38d063082110c6c5127222fc46088c325d20a646ab413d8b4e3b42064c13d11e203249ad411b8d8a16d436d8c168233230449a40c98232211c3628925097603242e488cf1e8e) (ReplayFast.packedGroup 6 0x2c6eb80310c4e1de4697929700564e14684862b0a760034539878f09a23b92697cd4d11a61dca68cd4e725b2342e2df853c9a13002c018802b270a16fc3d3853c99f7002c95588e713fa11cc46d88e514c237944f7446b89a201fc0418081217a19243508fd10bfa11ac67cc8e52555337e32486a120a5334e46f8dfa9977018c14c91c49973252478d4cb3917e20448114ca591c6544a640c05f2556230c45f842d1aae0a6464080690a9a1f5c40993089903017c95588c3085a01946f2930898f310ec1a9891b01da1abc3a584df0c451ffe468893112661b3c3ff4c618c8613ec3114c3f9506287c1434c338d3e3daa618c31923bd30664698619039252224ffc3191aea00c44ff4c15a35a1dca604c23d0f4a234c38990db29210cce20b881706652ffe568805f15d12fae5ab805f16952fa61f2943097bb3fec42990e70fad2f2e90c8e2c962335a40538d5295970f6c1ea81c323ed2afe8158be928bd2a5e7be8ba494df48fc2ef8a4d972213145e24a19969610ec5ba4a1796fe19f45b84a158d961c1a2f2c2390bc9284e8a88e0f07ad2846350943893ff072430d49bd97022cfc17b8bda8e6748cc39983d693132da45b18a7b16c9256e47188e5176d22aea32806886bf1fcc1af48a3921220546ad4637819618dc2ef47e9842201a2399c323066d139e27184e717fd12c625884f284971c8c443805b054e092c8d346ff8d9249ea375c907120a103c6ad46db9d8a177a177c48109060bbc70e46c58bbe2e8a34cc7131a0e150c22a8c628cc301a46658f1e8cb7034c52446118c9e42aa2d7c6dd1af915267908ba08a67017c00c452fa4e64b6c034452d87322afa294c7130f461cea281c9050aee1c4226ec6a51e05125692294e4890b0fe42ef446b9452175c0cf8cca878717bc0c9907f181640da1b5c947204d03263898c6080a30144064805f151e4cba1adc1ad03560d4a028c05f265e017c08380c905fa1a444a58ce700a2252c5f5938680a3017c3298a6315522ba45ea8bc717464bec9d48b3f26ea1f8c3c7856900a2012c6e442fd92961a447214119a2322c7a072c2031821032606486af00be03949d38bd881cb039406486af00be04643c193a7179d046635793a70d82017c3298bcf14c62aa45748b5717aa2e045d893d91eb21d2c85e92fb0c210396064805f020e4cbc5f086af00be1b040728221274e1abc02f8bcf14c62ba45ab92fb17623d643a5920525fd039602f86c111b21abc2e2811920d2039425a93a726e903962e291cd242e4b1c3258a9701ca37a2064c05f020e017c9b780c902e10a165b9862b16e103260648713050a393c37a86ed0de21b9c36086c30d8e4e6c17e87790d5e1e6c3cc835b11c62e745a88b7b1756544c58f8b8d234a18ac41892ba86b71abc02f92fb17622c945c98603144e137c65942fd81921abc02f8be505fa2e7454e8add17aa2d445bd8dc50dd62eac59c8c45131a3e54418862b1b7e087430191fb09be42743b887a5163d0bf65f2871b0d5e017c32988e31746298c5548ae916ae2e0497d8bb125562cfc3018a27059236fc80882fd0fce1fa402a8fc11842274c2488bfd1e2a139426542fd80be2aa417e852319850bf6357860309be1814076805f25560b245748aa914c6194c3448bfd138a0bf45c987a31a310bf617e84910bbe1a2c05d91fd02a200cc28e42fd8a12130419a888e850b171497586970dda4b1c91184d325de1ccc0b995048193017c083805f265e017c110878f02e2017c0648221a6e22f1a064c0c90d8e1b0c36087450d5e017c1108b9d153a2b745ea8b5116f619846e286eb1756544c4188841108618ac62291fb0c0a180c07f84df06a225e484e89ad163e08d496581eb1bde2e32110c8e30d5e017c3298ba314c62aa45748b5717024bec5d8856903e2289c1108b3f205a034c526422187121f8ca9a417180be4e220b3cba31e6e2f1a064c05f01924e2208cd2230dda1a5ca7d40c980be0324083c0e917b1032602f932f0d1a17140648a97287224248e692172466192c62e908681931b1c34685c50d5e017c96386ed096a3ff497790fb1a16041ca4e80c8820f13346c092330eea243415c941707a903269ba945d14264dd4a2e8f25202620d421d86610f921c82058c7152295017e06486c5020e017c044886b05fa14b4498405f8192041c08c86c502ce017c0bb80b102e22154a3f8d4324d505c63628167016205dca7389ff274502c65eb852f28fd017e0648107023205c4058805e82e31b144688cdb0db624c442a94e681631b1413a822101624e8c42a893123d224dc45f8281197646aca43846b02e219c2140c80b1ebe22d202fc6c50192041c13a805f02ce08840588119050a24443298bd715ca2a948068bcd16d62ebc3fd8b7f16aa4ddc42a8389126222fc2d78505178a36246ef8fd30efa2c1c07f823119164ad43e8944a8443059c362933f2a36088442a893123d222fc80a92e883ef0afc16284aa8233032408381188237084439e411986b62384362865300be21ec13a81190162059c1428281023607dc0bb836b118222fc1ad8b5d146e29f455e8b5f16ca2d043c19179034e116c0ef8d43197620c4150937d1c260f0c242837b0dc60c2425644858c560d9ca8443c38c561a148fc914f28d212d4299873a86d7194c02f86c504ea04640588167050a))) (q (q (ReplayFast.packedGroup 6 0x3f442e887ed0372002c01889cb0056286c0108e2d1bae0c9c46f88e914c2544c51c8c490bba30d42ed8e1f019a12d47cb8f95247608c411792f1252e460c772880d0e2a1cec3a0827d0c8a4d5224ec3cb25561fb430e8c17049206e4005802b1c5a127453486d511a227f447a839307c20da42ee8f9701760eb48d8814e893b12740dc861d182e0e243f6848105da120c0d783cb2556017c7e885dd030a073c05d800b0062272c0158a1b004238b46eb88e906a20d4c6c995130142049451c8f971892053c11783b320ce48ec195903903e2162c2c78d8d051512760dc861d182e0e241e592ab00be3f442ee800b1a1229843f680311396286c0108dd7031622bc474835106a6544c0da80a114723124118822f20721ac42c5858f252e1d2c3c4849d25b132c624e9296915f0f7c1e592ab054224f46ad89088fdb10b41e592ab00be1874124800b1a12298445787ed29c2234447a47eda0ce002c6588ce10fda05fc0cb8d1a915f0f2c955800b1a12298402f8fd1115e27f447495131a1724f437ec6fd0dd522be1e592ab0016187460b8d0914c210b47168dd7115e0f84468836f06f20eb419b930c9a130f2c955897780be25da658c00b20ce41449ca817f00c6102c71d43cba612002c684800d079629a430e80311c5a375c65888e32a2628b4624883b0cca239c35788e513fa27bc86b8d0b0b624a4c9744d0b8d222444238800b0062375c5168c491076199435791bd121a302c40a91369963002c684800d079629a4478861d182e244412481b90062272c50d80211c5a375c418887510ee239c332871711aa150c4fe86af11ca23d49058a0d21ae27bc1c9877906f21a448de941f121a17143f0953514e50f2e30e83cb189232c4a738d098016239c82689fc9963305c21d83890016272c010883b0f0619941a988e5036a1d2c3a6858b0c0208c487b43cb8c3a32c41e58ca5001624441a6871719f336b44618aa391ca27bc67d881315451d5e00588e70cca27f43578cbb25d10f2e488834d08e633e400588310eae1d7443a88e70cca27f435788e5079627ba67cc911001600c46eb8771241620c443a88c11186234c4738665252e27f435786b30b624ba44f74cb1801600c46eb822b1949199660b89111c5a375c00593cf12362394471842d087627bca898a6921ae3794949837900ca204c34d854d117e4dcc3324c8190261a6c48646658cca3aba61eca39137f23a4a89461d987a002c46d88e511c6239c53089ef2a2627f44a58407137e32c224ec00b006238b4321861d093a188a62cc5bf0f6614f261ed2ab00be3f4400588df11d229840459512914731fc3c184e918b108ae3d4822a8dfb30bc45145e78b8a1a5c44d926e88d71a8403d41b98c4e002c23581b92726172424e41b988d6002c313802b1c5a4a5c315863314e63e5c2e28fd107da06e467c43ed81be078c0a841b98c4e002c0dc846b252e18ac53986331f2e00ac01893850bd2171446488c11c5a05fc03485e70a6e17d46fd83ed0dfa05421f6c0bb01c2419c8be832d05ee0f7c1f68c1708a20f5a2faca290d420b142eb45e7801600340188dd7096a13442f38a0d1b9a544c51c94751816175a2f4c5b91f1911ae00581b9001a189c0188e2d08d64e4c98b8d770d5e312446792ab10ee20ec00588e711ca238c4fe89ef2a26320448d446b8bd2002c0dc800d1a32189c018802b1c5a4a5c9c2862b0c6629cc7cb85f520ce11ac68581e7276e055c61e83ab0176037c7f18d090a7614dc19785b903e208040348ee50f4640246248c6fa6a2544a2fad3f70e561a846a2446b88d63f8c60b92970c663e5c005862b14e617a4313802b1c5a17d40a881cf140637ec95c843b11be4aac02f89ee94071a842fb45f58176037c19682f707be0f8453089fd066e1a84514890d08e6302c76383d488d7305c94b86331f2e002c3158a73270a06e468c8627006200ac50183ad074e4edc833846b141a08047a193b700160034506918d0f6e350c6378831259e3c3c2fa8dfa88d7002c23590bd1a8b25dc6fd4d43a76e002c00680311bae28343db918d145a544a684c4b509a238c2501d2970c663e5c005862b14e64e142f481b9001a189c0158e2d1bae055c0aa836f039e078c070842d20ce120c95c848707be298417682fb08d61a8450185f3121a0a1c2668c0b058620a22f4c627001600c40158e2d06f617a460b838907260e7c53490671f2e51040aa929701c24f422f4c627001600c40158e2d0bd2280c68594411fc60e346844d0b8c4e002c0158e2d252e18cc684cd471f2d17a61bd8627001600ac71683a11a8a3e5a0dcc627001600c471681b914e618ac31a929725b218749c9849d9a163f420dcc627001600c471681b91a12170c98b41b9893a14cc7e88627001600c401581b90bd2350c9c245e98b7e14da0dccfd10c4e002c0dc8f970c66350c94b41b9896a3f446248627001600ac7168d531a9a170c2f4938502a205543d687b3099a079c0f181b9141a4edc60b8069001641741009067074e53bc7f18a9b13f9354e3508cd29a9b12d47e88627001645a48338d4d270a1eb43d98a0d1cae4eda6a6c6270016350e9c98d0b91ca434a24ecd0b093934be3748eaa893b002c9c28627272612748694d0b8c4e002c018802b1a153466313800b006200ac3bc8d2f18921e243c18d189a5f) (ReplayFast.packedGroup 6 0x1f5c459856b194927463d48853116a274445d880b0b6e16fc658800b19ca33e4403880b10a61c5c3ef8ca5994a3fec46090dd232d32963b58ca499f31ea4429871704561dbc4608c6f0fbd339642987a9116a1f3445d85b70fc216fc4028bc7100e32c40058b9310160a746ca8ba32352334ea4a919699631c5c11d8d3d0456234c27f4ca58e2e439ca598c6e9903490c22784aa98df43748734a6783ce193c5334c5991aa08f43d48c1690bf2e8c33e8bbc90bb217c42e800a9893252c65484a8987b157c7684c178e2e4492039c6050c06040403984f498132514a6c4aa397321e3c5cf4a739b4a3cb2534c2b3062529961d390608c2b285466486cb0d46045c30a4a618c92414a524c64f007a3162511c0e11437192c5014a0d91ce23b45c0805f16e927f615a895493df119c234909b0015272e1d9803d0f62540498c88c3063a52422a1c8d32a1a302411e854318c6071ca368374937f017c4df87d90fae450c03390e6937f017c407881121ce3b2a4bbc025004e0d5453c491d876a3392481c00b0d9e381247ac6eb19961a9c208890891731c5440689050e7622be2bc8d2a913721fc24447ed99b6382493487bd88d2002a3bac9090d4e324a3abc7db117216dc2a846d58bae1f6c35285508cd715ec2f94665811211ca32ec91b11ca20ec5dc45e79c7a1d32270c5f30bee15ec3ba4367863610349249120866f4f541a142b1881a241c4848c8d1996208c0cb875e813b1b2c7734021883a241a00ccf871731002e00692ab00be3f440058031003231246eb8c3c801b4c240058a230016003460b8a4920ce00849db809d141a08043cb839711e2272c50d83bf029b0cac3918725065e062c15884e0801b0034772809d8032312465287170042002c47388e513fa27bc814933d04261a442079078801b32940058dd71c5a0064624809d00424edc1ce84770372272c50d8797029a4b6419b8a730bce199447286af13de318494b91fb0d721974429800d1bee45241b38d9d2195197600c8c490e2e002c3ab88c11b59179e00580191892329438b8dd708ee24440188831145a33e219bcca50032312438b800b1bae11dc4888031066e179c4188a2d1545053638d8ca50032312438b800b1bae008423b89110062141c0a68a73066e179c4188a2d0ee21ef440388e50fae27bc2a68cfa8bcf329423b800b11ce199447289fd0d5e179c4f7414d8a0e00849db8797194a23c400c8c490372002c4e58a1b098a05344188853001a239487c8df70fe61fd47cd414d80421c6c652801918921c5c0058dd708ee24440188a2d0ee228c46d684730f7a4a5c461880711ca12443ec87d713de19e42a694e31bca247204ec43513fa10b421d8a6921ae23541bc401980564aac00c8917013a127401592ab0cca4c2204ec019005624549554019801602745348021093a00ac95587451c5a375c471951311b623944738a6113de27f486b8019252e235c2e4837921e2548c6bb86af123620c441d94e7100e19746c28d1b0a9a19ac1de923307b605340a582992955006601093b70f1600ac955800b0daa29cc00c8a7f1226303200cd2d90e8a00ac00592ab11ca27bc00c88e713fa236c5308021093a238ca8986910fda201c4a385bf1216103c9f247ed801600ac95588db14c223944f7869100424edc24e8c17001a20ec84446d5801600ac95588e713fa23944f788db14c2238ca8985c5113644eca0086af1236251ca4f409d80424edc24e8c17073a00ac04e92aa893b00ac9558021276e1e2c005849d14c2292483383970daa3f8c712891518851b56005802b255623944f787ed093a298436a89fd080e3204a6447ed8056329495546d580563e7a24ec02b26250f2e49e85d709ba241a015c02b0daa002c4bb8a6100424edc49e904d0dfa31bc006402b8016017c5328fd080430f2c955800b00563b940108a7300be3f4446f88e914c2544c49e8df2862b1e943898772805700ac6848dfa8057002c0108a7307964aac0158a2882930afc18a402b87964aac00588f50c3a305c1c98327115e06e424e800d004229cc38d87ed0062272c0158a1b1c5a375c1ef91f519fe0cb4240848306560a1c05d82f303f6240c7cb83b9225604940e8834d0daa24f46648149252e28e43038da71891240e0e7800b004229cc0158e2d0c96054247ac00b07964aac02f8fd120ce23d42068a6491eb002c1e592ab004228a453948af80160f2c955805f1fa229941e592ab0016017c0108a730d521544355817f1ac23f4489189be893b002c0108a730d420f2c955800b00be3f449138a6480430f2c955800b00be3f4424e867d14c224f433c802120ce44d44df40218372187460b88af07120f2c955805f1fa2127433f867b0fda092400589cb143600847ca8e29247625b44d288f5065e177c0f5820707f2131407e8cb125b123d61e592ab00be3f4424e867f0016286c4e5867b0fda187460b88af071248ec61089991c5219f4530893d0cf2032c7448903090522be1e592ab00be3f4400588ae893b0f2c955805f1fa2002c24e88af8daa299224ec00b093a27f41e592ab00be23b47e8449d915e4144833849d07964aac02f8fd10372002c2ee80bb0bb623d450684c525b2237c530840d272e3e5c8c88cb091eb419c1e592ab00be3f44107902d19a522be30e8c17071212741e592ab00be)) (q (ReplayFast.packedGroup 6 0x2bea0a1c0e30d4617da018c8d30e2603247b88030822b171c03f403fa7da00fc053c5cb00fd00fe9f688d30616189c31094230d821b2c0168aed04ca1eac9f688d30c4e0c2c3108115284607240538503028602bc18e827b11a6188401f94230392029c18e81e90692085403384db0a6e1bc4372890b232d09ee46994230c4207240f488d311963d5438b83bb0916301c9c442658c4e0c2c9f688d315da508c31081c9014e140c057831d03d20c146fc8717007e26f413d8265114e0d124dec30b27da234c5768627284618840e481e91bf200fc1828717014e140c057831d1b620d2413788a7a506168c93e800b292e0b8c1ee88a71e0626f431c949a937b516458448a78b7241cc614450383d21e9c42e83051bf21dc401f826f04ca4b820a1d3ed11a6189c185862115da508c0e4814303d31c4c3d1830482872bb4185862702860b0c4e888a70f5620a42bd85770a69050e0a193ed11a6189c1858621014e0c74a1181c9137a229c237882503d20d2447f90550a063c0a4dec115063a0eec5884143a7da234c313830b0c42508c0e48aed028600fc4de87a313a227c42bd8f5093e3029c18e93c693a30b0c10a49bd860a1c4c6fc4305a9a252220a1c31d075e050c45388250f4a0c12453d3ed11a6189c18586212846072438b92a3146208ec77a403193fe00c229cc8c91e510c2e9f684fb15d909861858bb281b7098420080db028614e477887e11152229a458ca07149d22a602f903500be3e4a453c4010c22531c7b38bc517422934390426184c2034e069807e8cb723b45ae427991860d0a13bc869001509860f383af028614e4297857106963bc48e58f5d1dd21c5c32d830304f2098413b876f28f2053c432800b2962465a452c76d04ce1dda417c67d1749196e1d784a50cb60d123b5c44f0015196e38b831b13e2450c3ef8865232d14e60328063082a037497b882e82871dac29c8143102620540418fe48a73105c1d7830f1292343c657819d2661050e4a583af0ed6196c20b853902860c6411e9295253e46dca5081391bea202e13c84ae8a73105c4a9857d03b6068497b846e83b701a418491c682871dac20b83af0a721e94237880b0636339c2be852f00d20c2425784a70286076c9568aeb24a1202e29c87a5075e105c92e83428cb7231c32d8d408a731dac40582c3041e14e4414480b882e0ebc1a580dd19ce15f403483090522050c257476b882e0ebc4a5876b1296105c1d7880b25ee339c2be852f033a32bc89e846e9017252c06d928f19cd1dae18e8d410686035c16180690a7315f4673403191a6232401886208683173403f430b8f1e2ee2182c71323bd0a5e4a581df1cfe12a2135cbb3176e15a45dc40db810609a42bd857d00fe036c2e385fa8103036c03fc07f010109a61d78fbb24e622aa041c31d1186232446394090103020c040800a8457252c67341918af617ea0b6cd8916d9044e4298717101222dc2b587d6805f1ea442988a9005e044c40485bd116d044e4548947005e1ea438b81911a7a08ac40591a31962251c3d4802f0e2e34f4115880b184e214c3b6816d0226002a0b6cc6f232e05b433a422b90a61c5c45b86fb0de216dc005822b2966522a115c71717b90646454894717b61ea442987171182234c5d881910df61bc438088a50b6e16fc3ec87d7172618bc115948b0ce2491c005829700d108ae5de8d4f212217cc5d181670681064646088a9128e00bc5ed87a910a622dc4058cb111c22db40c8944f232d0646454894717b600bc42987a9116e25345c08c5916ae0e2446088d3101623845b68cb10e2e0644005823b04560a6c9bd90e71cd613fc59f8a7307e6314a0c8c80b118232c4089d493232d00be62c8b57129a2e041c4894717b61ea438b88b1114e0c2c182802f022601a40ec81e3033606440058473161234cc5d8863301ee181c26f8ffb1bbe230c1eb8b6c82270c2c429871700ca4c1c8ca402f860a0c2c429871713a201a40178f3d001500be18588530e2e27440348c5916ae1ea4043802f04561dbc26f88c111a61f5c5d8856f0ada13fc089876b0c0e00f48ac41138c4e18ac2f98ba2805f021c18588530e2e27449838bbd00d20c141768c5916ae2e041c48bdb0f5209a4130826b1f7e1f5c5b6856f0ada00bc0ba83230a721db408986270e1214fc77a84fe822700bc043876b254a3bd4089861f017218f405d8ca48ed7137c5d884ff0a7e193c8ac86068a7308745ab8b8107122f6c469876b176214e45c9862f137a0d1c05d80db194b48fc5d149d186161ea4429871700ca27443eb8ca50f52214c38b822b0ede230463749d1860a002c6909196915331645ab87a910a62744176830f06160c145c0838918fa01a4454800b08e616dc459880717b63efc5b68cb119a61c34361919699a72e040e781e325324d3c2448cf1284d22a64e8830b10a61ea463e8c5916ae0c3c5c0838905da1c5c454822b0ede230463787d7100e2f6c7df8b6d19a632c68d5919698fb20242de88b2915331644e8830f060a0c2c3d488530e2e09a4130826b1152201c6ad87d90fae22cc4858c7d0ad648ca454c2ed16ae2e041c4821d10a62f6c7df8b6d19621f844048c27115207646728b3f137a109c5d886791dea1c32672c1d908163f34a3b8bf90e1926f65ab89bd06aa02ec07680f7029e2c22658c8530e2e) (q (ReplayFast.packedGroup 6 0x221c3ff8c0d0e9618042ac47ff85920bcc65885b516fd15665fe8961132227b42ac467b979a31fc5728aa5106220fc7ad87ff17fa25843578cb1128a26444f68d8f16fe15643c38b231e3a0c86190807e8ab316b42ac855f0cb223b40b1466388c23bfa1f6c80d175e02e45dd8bcd100a3bc440787e107da398433d86630c96193c52a8b5511ca2f6c699c9451a6529565d08bd7175e2f345c88ae514be228ca2584b70caa176a331c0ed08ee078c5eb8ae5154a198c5338b2314aa054c1bd83ab16aa03fc1148daf06a223b47a24a5597ae1e0c0d088e517b625146a985a70b66223c24e82ed14a9198e0f186631a72068476589452419198e5c884e91646010c0ab83ab0cc539865d786270ff618bc7748b908cf720345d78e610c9e19ea699ccdb1a65398677881e3101a2ebc05c8bbb1cc23b6c472860517b61abc4a28ebd0e1616cc82a849d09513ba606f86a309a217f276dc37b07560ed45aa8e5b164539865d7867b9d0a2e421f6c1e3175e2f5c5e6878303021f8433d80df0d46192c2fe84d1172218bc274951f01be192c35185fd096a0fb401985188cf72dfc0918baf17ae2f343c18ae5154a297c38d8ba10ff631fc4728bdb1dd22d5478d8e0714fe512c30180ed0c9e13bc5fd8b231cc21e1c41f91fd0b5a19ec4f381b3035603ec76d4bfb807a2fea76dc9cd1302308426582f90bbe121c1c980ce8cf7381c5fe8edb139a41642ef85dd0cf6132a78dcb5518fe1e0c55286af0d6a3c2e661883110563bfe4768b6a9dd32ebc3fd8bcd0f0631fc5d0812315ca2a9452f83891dce330c41f89791dc2259c4cb81d51dd2520c63f80fd0c0248a40028751069e19542418487055240e2774c389179a1e0c3fd8ba102462ebc5728a5f1c0e29fca25860301da00e432784df240a37fc591803d225243b40a84ee78d6a3b9607f8e069dc70c8c6514ecd91b62ef2765c1e521e53b1ea6a8bda9cff39fc593411d817603b40aa40b381660472481ccdb08d2240a754cf7100fd1e1e3c38ed098a74c0c5cd4969895e3aa425448a991aa423c03f4667a02e303a2e6d1ab18a5110630f89690c4902e640688a908821abc778817300be204436091ab0d8e1b0c005829b0b9a199c19189ff262a3b2c5d8807f017203b408f8e071d8e2e8a765c4410d8e1b0c7788173102246ac00585cd06460a6c98a89ff0cce1b0440686af11b638145d780ed023e381c5d08ec78c9643ea2e6d3810ce9110677881730646171c763807f20aa06842e684409d8f4e44a74417b82f601fa762c90d0e860f7ca694ebb83ce193c3844c0f8016219c60746ff8c861bfa758c44b080e345c483857d0952129c0ce82bf00d13aae06e91b69d530b6c9424e8d97ae237c8c7805f17713a2e07093e68d5724243558c928eb31144254410980fe1d6408493169d07072ca4c4e7f965610ec59f4e7b833e0b0419f84209cdb2dec4718b809c9f42ec59c4bd388ca002a439cfa91c9e2f4a0bfd2311ac2208c82440af863e118425d89330b4619b443991e105c632541ee8411015e05fa735c95b17aa23a45de4e5d8d963a3272bc8e917a1394e36e88611d19393e4748bba9c9321ac436800a9c8736ac5c34dd79676375c59a4e3f817634925f7c16b17f20f5c0e3862289ff1c5c27f8bee8c6f131431b4e3d8d4a32a271dc77f176938c60e492768eaf0adc15e87569c3b470c6fd94d70f79383e5ba843516c1381605c807e9bf7093465891ec9bf324cc0e589308223116c255402d822200b26fad26116ce23b45db48af915e241216cc2e705b222d21b3c31b081a40b41ed80a903260d9a6f9cabd14fa01da6ebcb2d1b562cba6dcc1e7129a12ba6d6c8d306322adc0878ef31c911eb63d693a49b27535c6994d8d857e356a6c2c30708b212b22e5c57d20aa172a6c0c05f1b010ace18f84a51b0a0acc1ea4d85863e0c4c16b83d49aeb35d46ad4d8191b62c926bbc6cf232d35d620c8e8a9ad3242c24683d09a6723446a480b51a6532be0f389490762105c65784af1f0a0c346878d5b1a85354e0f3864f0e21243e350890e9a9b1c5c8324c15982a1db26a2c3b325510fa61f480ea9a87105c4a5890a9a7b507465d859d1a9d34ce367800a9a57029c0754d199a32107420f8ccb1a11346649e8cf899f7037467d4d099ab6175a67dc3a7068933e648389091046356a06bc0d700fd339e411811a99cb147c98d4cb18d9e32c23f4c7e90685334e25484af05b60c4a658c6d1001532969f78323864601fa637c1c9001531667f68b6c90b3353c2ce87d890af215c42c800a98a7437484247818f0225b48179182871f0e3c754452d814e0322198c63901961fd42ef80cb0732006c38f852d0662063c8c14c19837a06ec1bc4c078ef620f498e88848ccb021c3324c0592aa12f46104bdd86360f6a588c8c50fbf1f642ce87dc893f219c24f45718fb21f7c2b8855095db072c0054a07a0fe0f5a4ffc45d243527c606f81a30bed26f617d879304ad24b6043808908e1229e6028f5284971dec8b687f504950236191808c8df31be41eb41c387b60f540e184728dcb39345db46df88ca118c005460d8dbe002a2e5c3d71d76065c03440d981b201fa2e3c60d00fd140e4a6892c893b116c22c849c863b25044608eb086172c143198bac84f74c5c60c942284cb46a49454031807e189c08a8f170062) (ReplayFast.packedGroup 6 0x18dc60882031b7e3114714848301fa075477f899888db2d8c5b48b29157a29f446088d1119a2f945f08c11065a1c8425a804b0bf62d721fcc77500be241468486a7056e1b548e288bf258503be02f880710aa01ec6ad86a50eae1dd204ecc990eea24140cf8c0a80e718dc33c88f1146e2af453e85d1115a0fe40398b5f096a13142e985d916b61734594809d15e64d7c8d08e27031e0ab42428fc111ca195c5b680a5127a1fb40778b40813b190c2368fc316da24f4365809d1c124adc8bc446d9652017c360923520de2db45f2846c915b18dc53b40738c6e19e44788a37157a01cc31a8def229e22b2039c3f916be174431b871b0cf201cc5949135127a2db47e194bf084a1732039c989129624f45ac8b6d072601cc23649898c6e38ac48243f98c6e19e44788a37157a18ac1fc914f0e4a22b639087e1055e3f0447285d716d90fe631b84b5098a17642e68b2907f20e4c79245cd96b619e44788a37157a44d46b5808b127a2da45ac8b6d1f8623942e68181181622b22e6cfc10d161fd417c89f3111e221c4f582cc87f323c4116832d11ca0f7c5b6893d0ee908b65b5862b0a7628dc55e8b6100be1a449c485cd16c618dc34b817d1f82080c8df872482fb18ac02f93890d2217345b1863716da14ec55e8a7d17be30d42ed933907f20f7c39187e112160d04039817d04591a5e53b8fc88c6f1de43c7877d0f2a2da45b28b5b128e201c655453b819a3722236c91127123f0c47394ad0d2e2d8c23686430c8a2d6c31b8af288db3f0c2e494ad0d2219c4a5b8fc30b9252b434888e70c46333c26f88d31312251c23644db88ee3f0c4889389295a239c5ae86270c720c5c3158af316be1724601899b02fa2d942998b41157e1a5ca0584db161e00f429f853b0b7e336a44bc8e71f8652b43488a9316522d7448893891296251c5ac8b6907261a5c5b1878f00e608b43138639062e18ac5798b5f1806266c5b28b410ddf20ec63c422da95a3f0c34888e715262ca4488938912962d641c9869716c6251c5b4901101ca1e3c51b8abd14fa239446d95350fe608b47e08d9b267101ce47394ad12962d641c9894716d24044072878f146e2af453e88e51f86236c35786f50d821bb43978b5f168218ac703953501da1fcc1168fc120b2032c87c8af300e62d6c5fd8b0e8d2f1a442e6c715267a3d3483c43c391ce2da448893891f8652b42e2869701161734486890507861bbc38a933d09a6225c73d86ed14051bbe34b890d07be24140458b590b8a2b3ca288ac70a9a0e4c3774acf8d2e17141298a030dda05f2563c0bb28a20cb42a686ef95262ca21e1c6970b8a485c8e692c70c961c041e186708b9b1a5c2e287e1017220546058b630b9a1e3c39084b5242e4734377819f0dda37a2397d4ad1f861a4448893890e5e10ec48d8477159e2ca4a568fc30d2224449c48f29069a2da49ee84430e2e2b1c5b18f7301ca1e3c420843b146e2af453e8ce3135626bc6f987c901f206ac9ac8efe958f4cf483c81f1158d338e41d843b0f1e47043e4805b223208d2567d4ad1f861a4448893891e520d3451b8abd14fa35ac0458b6916b22afc9ee91a50e2e20c44208acf0fc202e46058b6303021e3c60887211fba470491084b500b6338c5ae9183098e03e47614f2987123c960458b588a471a242914f21847a235419083789e3b020c1a44f1b8cf23a4240fc0a7156e226411c8ef48c3b0c3c2df87b31e5e22f44038817103e343c694850303ca168c80784ab05d2187278ac20d1ab53876366810d18c11e064688e1c81cb1fd4072476580be3d9a34cc7a50d321d92039cd87072e08043c791191bde1c943fa835f097e1e044bd89d500e5336e26f8988920724f44818cdb1e1732c449a4eff8e461c840fd8c049dd3239c5a04edb928a354a765cf150995398606a8a028b8317042c986c90e9d22663228ff08a1f142428785da873746cc44c4385870a4272177c39b05dd092e029824a914718bc45140af80be02ba1e1c697078534e602f93a099f70c9ca7a4bf380be536a318c78f0c612f5e31a90c28ef71dec8b64a65814e516a530c31919f50dae350836a94ab1dec8c443c98b860f2250bc05f235d27fe18f89fe82df0c64532407f82de01fa0b4c16900fd05d60ba807e81ab035403f40ab815601fa05bc0b700fd02b6056807e815302a403f409f813e01fa3ffc39b233d19ee50b8b748cc718e45f94621814e18822acc86d10d606e2078c0a70c3d0346068807e811b023407843ed814e4c8206ec39d073e0e241c98b23160e2d5459e80dd1a490f36053861a811b203405c9197119e203405c8bbb0e2a3bfc046807e834325148cb40f1901a2ebc1f68b070c6602e45dd880517ae2f343c18ef10fc223945ed8c7f01e22d541c68f2b01ee3a1435786b50c0e2e443318b7f128a0f342ac81a0879b20c449b842d188906860f287830fc222146d785a716461c3433c905503424bdc1e64663960e03dc55281810ab20d545d08749198503c6406880517ae2f3405c8bbb175e3bc41f688e517b6234458386330f062a940c087e118fe03c43028e850d5e1ad45c885b516fe15647858ba08ab31a8c07ac11514c103c640680b9177603c4331920e81e320345d783ed160e03c407a80ed0c6602e45dd8bcd18fe20145eb878315ca2a9477881810fc223945ed867b110a))))) (q (q (q (ReplayFast.packedGroup 6 0x23344328fdc9fdb25147ee80b51fc721ac0054e09928a233c70480b5001537a636588cf0c7a37a250ac9411fc618f44498a149fc7250472e4fdd926624c422c8cb09c5723447154e83a9a23a0a396c8c50e59216614988589fb344245704fd395d23f3e41d888c9f9b0e5c1c1839915622ae4556830f08ae05f27dec79f0a31359e4a58d66860f0c1c4a681e71b7212b482a92b09f77019c03186ac9f6f0eb44d94fa58c721772623c179188d3e8e7e78b6c9f3f0c649a446ab81c6332a2f5c5eb245e1aaa577c5c51cd517ae2f5890495cf08043cd839715de25c44b689c312ce2b9c1fe4f9b8682067c7024f9791aa043c1bc823f00163e3e32280a719b53e364738b609f1703542fc4f878582067c0344f85976e19f45ce4f838e2a40cc4068a9f0e76216642c87dc94b31c54819880d21621cec6a784cf011229647b84f738646232a66bc0e119ad3dc63ec87dd0b3a15427b5c3d508be11740054f5f811202143704f5b93de4a7a7acc0d31c093d565dc8835176d1b6e36d87249ea33d645e7472d8e5a17e27a6cfa31799147e28f85fc9e97214c3ec402f8e363edc3be802f179d312e62593ef0ce219d42cd800a989705e46254f4791ca2f626b8c7ab1ae13d160878cdb1fe63304364800a8627115c1d581e702fa12a415e83131e963cc27a1c41712d20d0a66bcf3d0422335c04183449e7b020c1a34f238d621ad44bc4e758f56341a739c4e916dd386e191889c9617358420e8d610422020478e4aef8fea3042559c06710422aca565c8d319fa191c08681e9284500d65938b0b006a2cdc5658e7f28152b2e1778b3d161600d459b8b2715962cdc5958a9b165224f482686fd1c352b2e6d78b2685df237c599805f1ce900d601a82ef11be2cf2177c03515de2cac59382ef166236245949071088b233449e8e4510de21c417accb11d7e002a177c03505de24f47398fee85df41c401acb33006a2c9c577805f167e175459540359662234c5858b2716564f5c599805f167e2b2c73f8aef1e7a189c7a187171e4600d43218b2c806b20c455a8a2f14ea00d43cf91c11cce111417a821d1462137c28d85190646161c2ae8b2917fa2fa41774f439666017c7274f3d96662cc402f8e4f0b92017c59f871728323a1a565cb27122239fca058b3715de236c47288e71c9e2cf45998b290e2e246c62286af16621724a008cbb0532103c1918aca821323140844f378e2e5062796c6cb1afa51bc8ea4f2986460f52792c7e527653c0641f919a9d472d2c33e8b469cc70ba49a94e45926624c42318cb09c5724c47988cb09bf34b0c6fc8f31001537ce57e80cb172d37a663c8cc89bbb00f432780d31b934c2c0aa4ce38d92400266dc8d70d9a3772655c75105a61d2a63cce450c3531961d38fb88dbb03540aa460d8dba18325fbc94d061e2fda5fdd1a9204d2fde2df8ea296d316dc2ba4b6592823bb4567ccb112611d5e4698756958f1e5428e49eb8356120a4c4c6c90d9a002a495c7a9047a1dc22bac9430ae91b5e36b86d3001518864698620923b0eb445448ad814e25cc98b48a9821e212e1908f5288ab212c9b7445388a611540054897996224da425c05f10e51fb64a1885b08a23e3a3cec8cd10b61e844a1907505b209023b2c8bf1fb11d5e31e84fd0c3504460ef81108e53368c1af82030e5111ae4a3846a8abf014c2b3855f1dfe3ffca65472f8c8a2fda36ac84b192d195e1d58db88c6f079c4a6891c8ba72f7c2ed8c352309173608a911289b71c5c45444859d5a0de2236c79d1da10fe627d85c90d82508a116c0811a4905f60f383ab095901ce3d98eea80af01cc02b817182e237d2039cb6b0eca4f8202bc07316da24f402f808b00ae05f46ad86a5045a2d8c38a8c8d07f20adc43585510fb908b60be86a116ba01cc5b6893d011603bc5b48b59227a2ca404e8b4106fa28dc55e8a7d0c6e40443ba83f907be20c4432886d10d629141968b6522f207ec062874b0a6246740d3835f1dc213b460d417d80e62db402b85d680e7022c02b88f11f861a440be8947078624341168b2900e62d8c38a827f267901ce7e1869100ae23c4045817d128e0f0c486822d16522a4c2a694bf16be2d740398491096a13142bf85b916b508b65ae8b5911ca3f0c19383931df608b4780889682fb015c9268fc280af022c5ac8057013a2db47e1880d16c6201c5b4881318161f841e18b5d00e605f45948f03063229845798639182231942ee417d872605f470f8b5f13362bca04ec8d11205015e5ac8c0b030220546ad880d16c6201c3f08b410c6e3ca402b893d08da10b426d8b5d013a0fe45af892b0909136e5a08f29101a2d8c4038b690fc2302c0c0863700ae24f4236842d06a2087440a8f57182244f47318b290e4207c455e8a7d00e636542518b5b16be4384539405796d22d643908c1116822af453e8b6d157e0f0c3978fdd24422d740da8057098e3b0a236c7e1101a2d8c31b8b411e52201c5b48b590e423044605818111e22af453e913d1652080c2368b6d12ae3d1c5b28b5f180e36fc761855d110a20c41fc446d96d228dc55e8a7d11ca0f0c3978b5d0d5e136ca9a43f980be3d9c5b5877507be03bc89e8b5907f21f844068c0b20aa06040cf846d126224cc365842d16be121602f8f6716d6240c5a08b630eea0f7c5b4913d16520df451b8abd14fa) (ReplayFast.packedGroup 6 0x46c55a839704361de487287a3158a18bc81180c91599086e10d8ae10ec70e5c023806f009201b4022806b211a4ffc10087972041086e1cb879b21ca1c4c140411b808e0124035806d00de0114021821b02362b92188c7e5111d086e3b1821b01760c44023806f009201b4022806b0086500c0478091026e2ab414e834307620e9c5608ab926c610ec4748bfe8ec70dec1ce8343082e2b0210dc763155a0e8410d489b8e2619823b1c76315820e741a4879387be46ca3b1c04700de0124036804500d6010ca0183b11a820fe646e8ae486230c441bd838b073a0e8455c8ac1155a0d1c3ae8305159a34d45624311808e01bc024806d008a01ac021940304360c14562875d159a189c1fc88e915a10c1631a863b0ec5086e021821b15ca0d2414ec3df082e09e68d98ac08437011c037804900da0114035811b91ba500a021c27915ca1e4c124829d04360c4408d8717011e02547f78ae900860c1426f851b158a020c27d8acd1d2a2b441a088ca860b1c5c7fd876d19fa2b82021c627060a2b1402186350c762b2455683b103ce3952182c6270106226c1828acd0eba18cc55683b11f7249cc34f84cd0bf90c1638b84fb0b863944a0483049137189c38b8ac9007e18ac56684fb185a387418292a30c450e8e04980952211046e188829d04361c5c04780910f361e5c3cf8ae115aa2b1440280830f5a3e4c08d927300d23f9456680d7155a00c41a283a107462ae426dc0f702690c4614e827915ca1c5c560839d06222b541408ae1100a424480284b503e240843cf8ac51f264bf45668ac9092219f45688bff09b64d8c21d8ab88503024c04a879b050207c468a873c862309e45728093012a1e5c7ec809315820e740478797053a097410e8c1706220eee4668ae884372ad444d8ae1008e0124035806d00de011410d93ff04020eea10dc89b15c2086c14e87170126025439e87e10f36223a67ec83121d12966049808f072e440a44dc21b1136400c56a489b956a092438d8797072e32b23c9c8cd1871086e55a8717049207c454f879304360b0c1dd8f4b15c11e4e1248a9f0e2e1e4c57088051e951e4e55a81f107770e5c140c79b204109e613c8ad50e2e0a74406873b096a0a04041827f1a3619e45858ac9092214b4566427fa06609fc673880d0e7642c452c856d27923584549427fa05209fa140c249053a09e456a8717101a1cec8198f83153e194c3ee8bff0ada239c55e8691064646646f2427985022b843c9871b0492024c04a827915820eec67e888f21d232b43f0889b120d33f61d0838b072e2ab455c8ab51d56105c64943bb84f2252c560427985022b843c9871b053a1c5c1248093011e11dc1ce91b307be43a4656902104ba20c40f8821d0ede230c46a82790692034c1dd4281853a09243cb8281127625245748ac106230e7414e8093011e024412e8487043a10ec60b88d515710a0638b8853100e1f643eb88b511660a0416b856b062232a465c429d99fa0a741ce83a107160e5c5608aad15722ad406991b699fb2b9414e839d15823fbc61cc8db15d1178e15b8d5a853b011c024806b00da01bc022829d27fe178c3bc82490126023c656825d204208740f88cfd187240ac570808306923bce1ef8ef2a05f239c574502b8ef21c5c047809510a61e9c3bb907715893bce049809523662b0420b910915c930e60418349068e0f7c61c91b315820ec4556803f0c66491267ec779053a0924656808301761de4810808f053a09246568047009201ac036806f008a4ffc2f1809119fa04dc55680e1159204bc3bc8093012a365456287a7111e2b8267ec75d159a029c61c4a5d814e33f23aec6330c561d8a2f1c047009201ac036806f008a0a749ff87790e2e092404980951182230c46a875d11a62ae4566838b14ba2b143d38ae121d2223c65690210fc21fc438f81f115ca226c1a4890d017619e42f18bdf0c661d8e56480e11559178e05d87630bc62b2244dc09107be105c44d8ac094bb0e2c023804900d601b4037804527fe092404780950c5e32b4810851d03e212d42628ac90ec60d242fd905527ea1f5c3ec856f056e01a23b1c091017603840078aac853b1de43d087a3158a0a7446a88d315722b341c5862f1de50a763b187a115c21de438b8093011e0a7455a839704ba087452e90e8853b1e8c56287a10ef21c5c14e8ef3006218d48118ac92642038450d9027957a40964708ae4853b0e8414e8aac9de72b8438b8093011e0254810851d03e212d468a8740853b1d8c1bd839d07162b0455c831921be3bcc6978761047e034c0058347068a08442009273053a152c3ed4d2f8e2e1ddc95183748ec709243d18043158a1de43b184df0e2e409431386350c7618bc8118ac9155a2b3446580d512e63e2c2fb8d2f23ad409604780950a35408e31a862f248a2b2280bc8e5152100be017878f17b13dee0f88f7a82371c5408d5013863244ca800c08304d13e4e38b903c9a730ec46dc4bf391e23e4c99991972002404c69c8bf3235540068cb869302e610148d1900097e7100c5f949f58d8e113c4fa50138a9a490c5f98068a01f0ebc68f500d861201a2804c649118233d2679c069235233ca800c32318953fce32183f89fe3209c40d94a49fdb48245e74e09822a4a020bec30f129a05f2701c9451c063fb20bbc6cb128a05dc7044fef928a)) (q (ReplayFast.packedGroup 6 0x2b24562879529990976327803d1b9109660708aaf04164a0210bc0431562085c560839f07120e4c5568ab9156a0c6410dc81f159a18ac3ae8ac9155e082c70442178c4e0dec0218ab1042e2b3410d8ac5204618ec31a8aad15923d1455c8383156a0c148b481430d3e14ba10dc0431562086c55c838d04471844556421b842e2b340218ab104362ab401e8e208437085c313804315620e6431c8ab5159240049228cf4842f189c1bd804315620826319862f155a3c6456241b99952490c81340c99aea3ed2021c0c9008606e469f4043819201ac036804700de011402480431b2e1e2c570883b21d106ee18c8417269106e6064904d01af239c55e40c9837606e4560839d15d2035c57080c915ca01ac036804700de011402480431b2e1e2c1248cad102e1e4c63341bb81ae2b840648d6b15c906e60648ae501ae2b84574893b00d601b4023806f008a01240218d970f1609246b58781151e3f14656411b8c7618cc31c8ac5159a2b242df8cc90d960f2463b8245037606e2064c0d715c22ba4035806d008e01bc02280490086365c3c58093011e032455a820907160e741d08ab915822ab468689430236043c6a480ed043a2b3435782591c0e07c47458ac88413032455a80d715c22ba4035806d008e01bc02280490086365c3c58093011e024412e821d04522ae418c88d102362b048d9848707be0f9c2168abd06e20de468283a723ca26ca08dc8d106322b7a064c0d715c22ba4035806d008e01bc02280490086365c3c58093011e0e5c47080c904ba2af455c821d08c20c7c46883790aa62b044a18e312829035e574806b00da011c03780450092010c6cb878b0126025410d8ae504122ad406b8a5911c2046c56a821d04522af456e87151572118418f88d1111a223c1bc88310fc21f643eb882b0536166c637420984362b94574832704122b0443d8249128a085c1c583a115720c4c556421780d601b4023806f008a01240218d970f16024c047811b15ba34cc10b420984362b94035806d008e01bc02280490086365c3c58093011e024404a839d20423b4412e91b3090e1fc4111822907ce082422489a91341086e574806b00da011c03780450092010c6cb878b012a24f410d8ac1073a46cc1ef8ed3120d086e023804900d601b4037804517fe022c4749402842f09741148ab881af01ac036804700de011402480431ba2365a064c06b00da011c03780450092010c6cb8093011e0dfca8e404387f22b041998ab501ae0324464804700de0124036804500d6010ca018093012a085c570879b21ca22348d9883507c22ba470d8abc842f0ccc55a83f91582035c10b87a10a16086c2fc450b86662ad41fc8ac101ae142c2fccae50aa70fcc8d9450b8666092406482170f42231c7f58739128e22ba10bc333156a011c037804900da011403580432806092410b43f986662ad4023806f009201b4022806b0086500c12483f915c2142c10bd3ff1c662b9410b87628a170fe457083330192231c12487a10a163fac39c832306422af43ce902e8a170ccc55a80c904362b94470832315790fe61998ab501ae011c037804900da0114035804328061e6c872811b07772a3c57243338192010c18d817081af03241cb838b156a0c6455c40c9808e01bc024806d008a01ac0219403019207c406b93ff066615a45704333808e0124035806d00de011406b93ff0f2e50441998ae501ae03240f88047009201ac036806f008a4ffc3cb9021073a0e845608caf15590cce023804900d601b4037804501ae4ffc3cb80c903e2010c803940281af035c562879f019207c4810833315d20e5c1c5839d07422ad455c8ac1155a4c2c686433381ae2b143cf804700de0124036804500d6010ca01833315c220d487443338f42035c562879f01921c4c0f89021072e0e2c1ce83a1156a2ae45608aad0422235465e83331fca0d04053811515ca20645688acd15921cec33e87b881af011c037804900da011403580432806035c466825591c62ba206bc0d70086032412a87131f62216c574804700de0124036804500d60a06471940284ab07c457087a30e261e6c12a88d515720e2c14042558126023c3b9821d04b1035e06481f1008e01bc024806d008a01ac02194030126025427c80d715c21e6c446883515d22334049808f204209641bd838b073a087455c8ac108a60dc206bc4fb159a13e426f87a301921c4c02187ad0aa6035c46088cd0ece2ba412a910525ca2b2212ac6af0d662b4433785bf23560aeca9540d784aa418c413871309a213ec56684df0f4609247f580d7022a17e42fd8627032e181c0768e048623239456842558e2603243d684fb159a137c3d182491592095457288170e763394188873500d20aec4a388bc8623205c8dd932b18ce2b4474b8ae884ab13ec566862b0e2603243d684df03e2024c0478311156a084403480d707f20954303821d01da0eea1fcc37b073a0d1420a8ac087771c4c83a850b10ba2ba40b488e51c0a0d0456843118e2603240f88093011e0e5c12a821d0a1630e2064c04700de0124036804500d6010ca0180c907f1046e04980950f360c42064c11b156a0e5c023806f009201b4022806b0086500c1248093011e025410d87790ec62b8487287130f462b1412e821d0192146c88e84df096a1d043f08889106220d41dd92d48193) (q (ReplayFast.packedGroup 6 0x125c5704503812602543cc888f11c61f846908adc892f1ea442e894d092d13863d68ac11186010c558808f00de01b40358049008a025402388d31b2e1e241bf8ae1061e146c47184df15ba215c36485b726ce16942708c270f9a490c8ab850284d30e8c21680db00862ac4037806d00d6012402280470c4e09a4564862b0c6a18e45668ac5155a234c4678d9715d20dfc57087b30b7e4ad430b9301243d09a61d1842d00862ac413488d3159a18bc3198ac5155a18442494269874610b413484938f5a2b02134c06b00da011c03780450092365c31383a3118608240218ab1089a113c228800b15d223641bf8ae1061e253436485b70e0e124c980869f155a09a431d8ac50ec61ecc5fb821905111e761da8dea87470fe43d0822286ff024c04a879c8447036c1118acd119e0dfc57442238746036c0218ab1012602442438ac109b6088a3fec093012a1e247e74217880e230c10b43a3958a22fc1048ab901b6010c5588093011e01bc036806b0092011404a80470f421eb4560821b15ca1ff4556863715c20e8c3cc888f21d22b5428e851b0fc212d439d83510f4a1d246cb47fd89b62b344678c388f73136c56647ad81b64d8a3d0c0db0f260dfe1bf921e8f3b20ec3c1888c8f272ba45ff88cf159a18ac3178ac9158a40243ae8767a46628a23b1c7b123b1172e03f806887f301bc036806b0092011402383f915d22ffc02f88cd1b2e172c2f2875d91be2b922f2c93d0dd5172e3f08093012a172c56a85e50e6b2b8434cc783111d179640b880510e5172e3f08093012a1df444788e915c2237c56e880715c9136e1048ab901b6023c04884da89c30194037806d00d6012402280471de2204c40493ff15ca0e8c57043f984122ae421d8ac106ff34fc10dc8c31296101c10bc6eb0b962422104c0db00862ac4049806f00da01ac0248091008a011c10d8ab504122b041bf91b3090e154c1ef83e1085a2b9455e831f07ae0fe42708ae90bca23548268d9715c21e0c10b45e580862ac4047809106e20de41d6825c89c3234493484e087f30dfc0218ab100de01b40358049008a011c11e8d970bca2b843c183f9042e234457445e584122b0410d8ab501b646cc1f08abd0aa614be8268ae487f301ac036804700de01140248043156208f46cb821d04122b0410d8ab501b60dfc2a98ae50f06085c60e83f889c30dc47db837886ff0dfc566862b159204541bf8acd0c562b2431382091582086c55a80db012602448d984870aa60f7c1f0842d15ca2af4350890d063e0f541eb82b909c10dfe31382091582086c06d88d706fe2ab431c863b15922b142e18ce319b6002c2978abd063e117455a91b30aa60f7c5728a07140514be1048ac104362ad406d83e123650dfe1048ac101b6010c558810f014e3e3c44c86c900164b2413cc42d26c50976076922c841301bc036806b009201140238209063e2af44708ae5011623aca01420980862ac41d4825d0c4e09e41bf820915990dfe0218ab111ae476c1b88aad04723bd431c92b3159109e6225845706fd097612e8ae904f2112c06b42799a7e086c55a80db04f214bc570427980862ac4047809102fa2ab409b80cb198a2b2212ec0431562251446885e51962505473b90268437010c55883a50436097413c43cd89ee0f322dec08f012a13145634279955a086c0218ab101b6023c048827915aa313c6924279955a086c06d808f01223334556821b0632010c55883a501b6023c037806d00d601240488045008e4a546cb813701760d1406d877d07be3bcc570875d04f1086e0218ab101b6189c10d8aad0c7218ec3198ac9158a2b349228cdb11ae338c005928d085a114c90f421b8632010c10d8ab084b3045412c452f8a5e085a285c7e528050e8e3c783a2842f1a6487440db86f6010c55882170a162ae41c1838d07122ad45568ac103ce036c18786371a7249cc20b8ae5187215d62de894d1b0a116c658800b0e1a15f42ba40db80862ac43088ae101b62ba456287990126025439a8ad5151e2b9444787e515ba3fbc0bb87fc8e6b024c04a83a3111e2b943f1808b15b9036e0218ab10c222b14570879900de01b40358049008a011c39a883510762b7456c808b01b61c5c572884707464ffa39ac04315621844562879921d1142e10b837b012602542858aad07320e7c55a8ac10e6a1d74570852f11191d764a680431562364c57487631a7d1cd60218ab110621d74570830f1e5e2b1402087350ef21e246b98ad88e6b010c558875d15c220c47978ac506321cd4574808f00de01b40358049008a0254023911d0a3612d426f892b1b2e1ff442284e915ba3b549ff84c51592491431e8d3b04d11d8e4a6830f0376105c105882d1ab607946878d428ebb010c558831910621cd4574852f0d311cd64a284570bca225a285c21706f6010c558825d156a0e4c56081e70a162b8429790e910621a64574894508ae47cc44b46999062010c558808f012a20d441d8add15b208f446a87170eee341c26f87ab0a362b12297c04315621e3c3c18ad515b20c8434c450b86f6085c12e8ab507262b040218ab1129a18dc7e6844b06ff035c574425d86fe045412e43f995ba240c57443c98f6230c21bfc04315620c6412c825d81a60972199c04315621de43d287fc84bb010c558806f00da01ac0248045008e34949ff825d060b) (ReplayFast.packedGroup 6 0x2ab20bbc8171952243a06bc04315621ebc058821d04122ae406d808f0122035c560830f129a34440bb8adb157a3ccc9218ab5238e06e655680cb0c7204da0bbc0d715822ffc547875c81af02c410e82091572036c777936308362af421683f905ea2ba2058c30501ae491456681b9155a19140bb80b115aa1c4c1dd8ae511c2506455e40b182ee0c1456681b9155a191445684df01ae49140588ac5011e02543ca8517096a3e2a06bc17701622b1406b80431562023c037806d00d601240228095008e2b2431a85bd15aa1e9418a871309be146c3cc825515c106e60bb80b1158a035c06d80431562023c04880950c7609140588ac50c760c1456680d701b6023c04892450c7a04d407681b8848b2b242de8ad5062a04dc26f80cb0a2a4b7455a41b99992187c1888ae882ef0c7424980b1158a05dc31d8aad0c6a2b24811862700d601b4023806f008a01246cb8305159a079c0dc86cb1992140c75e8245021a0cce2db800a8373010c55883b503ce2ba41bf8ae1061e36e40dc869f222d0c760588ac502ee18ec55686351592408c313806b00da011c03780450092365c3c48305159a035c1048ab90126025418e8ae106662b040f38fd30a072514796433384122ae418e8ae1085a01bc036806b0092011404a804708762ba43658cc924d224e40868ae5106215642858884863b10b40218ab10c6e2b0421d842f04bb2ba417a8abc82ef02c4562806b00da011c03780450092365c3c480d704122ae40bb8ae104ba140c57482f5157a0c74216842f06662b0218ec2091572035c0bb8ae10a062ba41828acd0d9602c45628789012a023c06d851b09be4d8c1a98ac101da0ccc312831d0939140e0bb8ae111b6239c297805686231b0418843338162036c88e84b5158a0254047851b09be0c1456680d704122ae40218ab1012218dc187894d155a010409b828b051e02ec0f883af156a291406583df159212ac31e874f0dd217f212ec06b00da011c03780450092365c0bb8ae1060a2b340218ab10a662b443d793ff04ba1b2c4728ae882ef02c4562878901b60c1456680d70126024487487fd106220cc5748add0d9605dc49c8e1915810c160588ac500de01b40358049008a011c2ff862f060a365c3c4915c860b0c140588ac50c5e17fc06b808f012a0ccc27087790a3513864628fda86670c1446280b1158a035c0218ab100de01b40358049008a011c26f84e10eee1dcc9ff88310f52185c570430581622b14317806f00da01ac0248045008e0ccc9ff8795060a447426d84b5155a192c7c5433381622b1431785ff01ae010c558808f00de01b40358049008a0254023833309c2146c3c4879915b22b843898255982e487412a940289c3010c55884df09d20c5456c43bb8c96398213ccb0b0bf6134c7818f1c84bb2b340588ac501ae036c0478091012a1e542de851b1592137c3a792450c82097431240b180862ac40588ad90f56024c037806d00d601240228095008e1384570850310620eec04380850c2e2b5413c8713280621d444587e10fca2b9449e88af0a51187656485bb822a3c5a13cc4e115c2140c418861715aa0eec0218ab101622b643d580d701260254432871715d2321c3b98acd09be32841048ab901b616ec13c8ac08c2f1e3c87445bba18e418c5728ac9220a1acc4708ad113ea2af21ddc4e115c2140c0218ab101622b643d580d707762b7438b8869181d0eee2708ae10a0616ec5608831012602543188ad511161f941dd45bb80862ac40588ad90f56185c00592110b75185e43885bb88362ba2281c043156202c456c87ab01ae024c037806d00d601240228095008e41ac3b793ff0e2e1e3ca0187e3111d13e620d8ac089c3011c037804900da01140358043156202c456c87ab01ae305ca0182550b7e1eac4a0885b1dd62b3a08dc7b30b7e3bac6588f2f17ee0c3c430800b03be044482a870c8163046c06b80b08837082455c80db04f102c656082091572036c0588ae904f310ec9b140b1958202c420d8ae501b609e46fd42f592822d94776886105e9106e1048ab901b6024c04884871f7e10b421d8abd15d225047768f0a81632b0406d80431562024c04a8ae10f06106c572888d111e154c41987e10fe202c455a441b8f06082455c8093012a1eb4217843b157a2ba449e888d1062391208dc0d70126025420d8abd02362b843c1888d106220ec5748451128a24ca08dc41b157a010c558811b15ca101c4a4861c8237010c5588497155a106c55e80db011e024427080ed023604d2270c0431562125c06b88f1155a2534270811b823630e2270caad0412136c5668643199e47448cb4497861e1e7220dc41b204902c656e8ad50f6202c220dc4f9092e32a420d84e089f3252449f8ae106fe2ba2270c0431562138457087b3061e343c2dd44e18f0643a441d88ed17fd125e0218ab1012602544738ae9127e241c3f08735127e1ecc1878cf71a9612742554269841e020c1a140d784d2035c227cbff11da2af206bc26901ad0e8e5fb861d103a32a2140c4db155909a60218ab100de01b40358049008a011c1d1842d04d21eb4560844d089e11440058ae9092e2b142708ae106fe2b643d584f90ee2219c14044e1874610b43d68ac108a22ba446d852e892f10b43d68ac108a22ba4226844f001608240218ab109c223644728ad10a06)))) (q (q (ReplayFast.packedGroup 6 0x18e45428a890f62125412641838732009c011802500523bdc54a81830eaa04cc5508a9d01961ebc38a880515124bf454290910f123a720dcc22d004e00a40c18aa1063a0e7c540826903710c760138023004a00a477b81331c7e2a52116c027005218e4544822d037108261d0838b041109a61d78269075e1ebc107830f052249cc20a881918d61d0c97084cf01a6010218ac281154a504c3c1894715410c460c18aa085030a0446d8aa8860b10ec19e428180be0a0216cc8df15490a7646d8aa48503237c548427b94e21e2ca09420994da05bc53c417784122aa4a09802500521e0c3c4877d15422a1454a894102ee206c867860b0c561abc5fd8a8882ef504c3be8a950f1629c43c48a8502ee0954544905709a2045410690cf0c4e09767ba826484ab17fc12e4009841e00243a1420984122a44012802904a90976315950a84ab1acc305424d8eaa2a72111c633219d0826012802904462a14104821f1511088e013802929fd08260138029217a06e677b8a948307009c01487831d8105de3bc941282d7020c12c411b8f461c4c27d8c2d0a6a165c089c0a704f5036e4608649235240242fb871100d2037c85140d78f4e355416d8cc6817324b423882e909fd025618c83a5252a50a41a2409380ae3d9c4768bba811f4f2c5c28635172901be46f874b176901b60b58eae80d71de439d8be080932a0c10c87d8808f183495340458d063f22008c031002242bc01d4043806200440118c228063011c024806b00da01bc022803127fe023c3c78ae10f2a2b140218ab1012a2b940498ac1129a046c61c4093812a2b94023804900d601b4037804500624ffc047878f15c21df456c82091572036c049841b15d24ff4058c8cd05e90256023804900d601b4037804500624ffc047878f15c24134023804900d601b4037804500624ffc047878f15c2251c0218ab10f2a2b141d18ac1016208741048ab901b602e2048cedb0d4e076a047c047009201ac036806f008a0254a0188e3008e0124035806d00de01140478ae1012a05c4a018ae902262b043d6842d01ae237442d809115c9035e05880db23660f7c10490cd048e0f54461831b049a035a089cae9008e0124035806d00de011401893ff016208744a187ed08a2365c97f883112661e4c1fc8222812b036c058821d04122ae404a8abd15b6113a04ac0db016208741048ab91c96044c5608047009201ac036806f008a00c49ff80b1043a02546cb92ff1062023c5708209048e51344bf8ae91a7e101c65c4113808e0124035806d00de011401893ff01b602c410e80951b2e4bfc4188209219a023c5708ab91dde46cc3d68abd07be10b41ea8d1d0636201c06bc5f9156902560478ae101b602c410e82091572025406b8ac11dde106c12e40d7816208741048ab901b6035c55e8adb06a22ba42168943198d035e0218ab10f520c3c08988530e2e02c411d901500d225340f288bb19020cca04ac85300862ac43d480b1043a082455c80db119a234c5748acd08362b6c5608abd061e25347978c7d158a490c31791c70501023e023804900d601b4037804500624ffc04980950c2e223c41887e10fc61fc456e8ae5011e2b640488ae9122a036c1048ab91a5a02c2048c0b1043a082455c80db119a392c0c1408f808e0124035806d00de011401893ff0c2e20c4058821d04121d147898ae9219a1f6445f8fb3030500c6058820900de01b40358049008a011c06b8ae10062023c6cb878301222b7438a90e9106243343ec409181ae2b84035806d008e01bc0228049011e365c3c188010161023e058821d04122ae406d8043156208ec0478ac506aa03b40488627204618bc5668ef520f9024606b8ae1011e2b143cc804315621c4c01887a50a8e4472047c04315621c4c0188847156a036c047809120c62b240dc82091572010c55887130062211c55a80b1043a036c1aa80ed14ce2b0420d8eef0aa62ba455e85e515c900c606b8ae1016208741048ab901b6010c5588093012a1f840188ab504aa2b6411d829d0f322b140bb888b06aa20c4076907b159a136c5568a671582106c2a98ae915ca2334658920082ef035c570829d0f322b1412a8ad90c4e05dc55682d9159a18ac30e42d9814e13ec565429d8fc2035c5708093012a223a12ac7e101ae2b8404980950d3105de0218ab10f62189c3f080d715c201bc036806b0092011404a80470c7218cc5649245092a3c5ca0182451b2d00c606d8043156200c45608f33075e2af4134829d204900c6058821d04122ae406d803101733bbc55e403180862ac4107803115ba203440780b91de22b948718eb702ee2b446a280bb159219f47d28aac80630c6c0218ab1041e1f8406b8ae101b6023c0488095048a2b643d287131d2654042bd8aad0062313c75b42458f06315a0bbc0431562083c0408eb681af082455c80db00862ac404980d7159205dc5608245102e20644138ae523663efc1f98abd156a083c0718eb6848b05dc560804315621ebc058820901b6024c048825515d23864122425582ee13e2122c94105b2095444b417780862ac43d780b1041225340bb8ae9048a44c416c825590b6091a122c043156225340bb8ae902362b1406b8ac9022a206c7f8824523522ab450a87b882ef035c564804315621ebc4a6830f1a2205dc69f424581ae2b2431d90231fe2) (ReplayFast.packedGroup 6 0x4841ed424da4e64f8418d8c46845b193c0f38051041249cc35b83b103ce193c104927304aa4f82028c3b10d861b1c005824d045a01440458bdb11ce2dac200844d0536446a12ac44d22360b5c252424d8c9e079c2df83071f6904e620b86110762079c09c422d91b62fca111c8df1696017c11142098b721a3c38441b9876200fe0698344805300a41c581b90c9e00fc5aa82090447236c5ab420980520e2c0dc864f007e2d5402f88df169506e6308831b0dc62384014838b0c220ec45aa841703ce252c09ccd6b037100a6308802906362c3c09c8b2500be23b458c41398c2204e20dcc90702ef12bc15f8cd282d33eec6694139863650f209ac1e707621c2c0dc8d530d9216e40059273266d03262df9301060e262201fc1e70c220ec44a580c91e8500a630883b101a635045918d810c224722011c02305022a92013c0d902d20692011c023150200fc17e8a911ace23a454e4023804629e41c48976804700fc08a803f027229b4011839d072629c453a802586320962011c13914da04d45468023155205dc54c88d5007e0094014864b0c0e18bc5428f17004e29c411e83ad0f5627bc19083708307192c49e85f50d4228a451185f313e23c142104139826a088c546413580462aa40bb8a99007e1b2c6648757257a045c1b2800a804700fc0118025005204d45388139151a491431e818314da082454291750c7602ec71a8fbc841305dc54c8ff3202d060e01f863d19b605dc54c88d51c7208b40878ead00160c841bc845d04a904e6867813514e20e740bb8a99007e189c3178633150a29b42dd8027807e009c0118a950f2e43ac12d8a7503e23a2a09ac13502ee2a64389803f11ce405c53e85c5283d04d654a8177153204e494a8a75026a29b41d68f53063e095209aca95026a2a143ca8393007e008c01280290c76146409984b50176060c5468e951522485c14e4183807e326414e4139826a2a143ca813928a62a14536863b2a1504e601f8023004a00a40878a8d0c5e146428d86091d2a12d42d386af1522192c3468709027217f209ac183041204d4126930b14d90936546803f00460094014839f0c66192474a8133152202ec87d413583062a340bb8a99064200fc011802500523d4c1bd83ad14da18cc4728a910c921a343048133026a1abc05d81cf0a3e1c22104c17715321eac11e88d50ee61c5c126418382ee2a6401f945318f500fe0bb8a99004600945448209007e29c41888a6d0c7209ec540839f29f204cc13488d3017629d41828a79047a34941d28319252a4a7c54a811703062a1427d8315250634bc364885d292d0c161048aa904f62a040138025060909ee18e827b15290c76544831114da00fc53881771532009c01294f903062a1418e895d14f10c7627d87ab0752514c453427b807e29c45448177153209eca7c83a90a850c4601f8a7104122aa454481771532009c01294f906222474540830514f10c465448177153200fc53894f905b22a140c18a95076a150c13d41838c6a008c014818284f729e44bb803f14e208245548027004a0d641c18a7d1e6629d201fc209155200fc3cd8aa10f3e2a145448177153253e47c9824d91c62a7201fca8929f208245548177153200fc1c583a1072e0e7453c8a6d14ea2a046d69016807f08245548a8902ee2a64013802304b607c41268a79007e29d4875826914da09ec5408dff1542423414e427b82ee2a644698a2514fa08244738aa884d3008c0128639221d00fe1048aa9007e09564738a7c807f093453c8023004e096c0f88209155205dc54c802504aa05bc01f8a6d026602ec816829c84ab05dc54c88d308ba117c00584fd28a6029c31286d3202d08261348a71041229e41c5824c841309545468177153208241888a8484130954546826914e20c7453a827b04120e7422b8a8084f70c7453a831915120954546827b04d229c40bb8a99004e008c31a879f04b607c42ed85dd096a131405d8a950e261d0468c83490fc229ac552431d84d229c412a8a8d02ee2a6419383970ed225da134ca8904aa2a341348a75014e05dc54c86cb062a2a141998a6d07320c72199c6cb119a54b218ec635004600948874315814e300a134c255151a05dc54c82690623029c3658c0285b313ec32388ac84d32a2412a8a8d04f62a1431a82690bb509ee02f8a9102ee2a6433c867d154a1b2c49e9269120a4f8c6819443001615dc0de870c84ab0954544426982ee2a6425a84c51d262a520c1c795207d05de18a8177151a060c554831105b229b418e826912ee3524a6b860c84d305dc546826914e20e2c1cb8a79144229d2134c177151a0c5413d8a79070629d430882692a0e504a13dc10f04f63522126c02704990c7654082d914da0c440bb8a8d03062aa44678315004e00948ee82f514f229f4217833c85b305dc546818315520c448f2818315520c4402f8a9102ee2a34467842d063a29e423484670c1a002c62d82d8863b0c540c18aa906220c74013802506ad0c761c6839f14f2364c540431195421e0ca09427b998218320c1c311030629e418e8a6d071a09ea18ec18314f2009c014827b07060e241c58a75150229c430882692a5109ee013818314f209360128354845b1b2444c418382ee2a340c1899b202d06e636692b6830709ec5368177004e00a40dc8a751dee060c54a86270c76)) (q (ReplayFast.packedGroup 6 0x243e06992e091fb21b4306446b88d623668268170915f48cc83c8f15206522b664f8d5a914f1df46ce94ea841b083482b4827904e1f6a451cb3901962c0a444c0a106a5055e0ee810b02ad21766eb8b38909f2c7c3f09456908b029c61d483582ea0f5a416c4c72181206e40d81d4904f153c005481f850227b240dc27713390b7e0c380558b5a01544f6424185be090240cc74d012e3b7a2dec0c5019a16f2328c45b0ca1205e759880f90fa3652404cd3d0fdd20060d586048ffb1a840cf82c500d215ec34c430b86161a84486430b8d42189c1858699822a17ca185d0d1128e1f843fe84b51002302c06f86991b760c2a400c4b521a2251c3fe80d50d320c2c6e68bab0c662c0a3fec11519be0eec57d47ed918a17da3d7c3ad26160dd236ec0d50bed0ec601e83ad26161b7215dc28d05760a3a19bc3ad1add0946322810f02de2adc3118f0904a10c4e38a932080432ecc5cb833716ea00845dd919717720c4c0288b87098a37345db87851fde2ed2010c3b103ce008219bcbb916322ecc3cb8b9705f60e743d78337177a1fac1ef841d081a3f9c6848b61085e1f845a588d11b051fae3cb8a4b1212241c3ba8d5b0fc22edc16182b91bee3b446d58ddb106e0d9c41885ad16c238ac4f3851b154e2d2a19bcb19073a0bec5d9833724b612045db83df0ee91ebe58c8bb917661e5c5dd87f111c237dc5b088310b23465c4398e450b221b4ea268896866f11dc193842d1432383c21a86d306320e9c20683368e6b210416b4545885a465c049887308a21194231846100161ebc493807996ea002c5a58389232e21cc43585810f7e2eec58c835306a23b64076821d1faa2ed43c1873519921bfc2a48b870c6a01e42a284df0fa3029c312454586a22ed41178ed906a6292c037809b034205dc29889df01f2151497682fc8137026c43f81868e6b2d2c1c48351046208bc1a98bbb23262c64525871b174a2a5c23480ff09de0b5c24f910513461524103873515ae2cca3d7c86b1c891646478919710e63d9c2328463001621ac2c088df08c22d2c2288b75085a292c46e9193117e23344678921176a2e941c4940b16321f445d985911d1a1fac2a4835306a20ebc07f823109de127c8824591900a1ebc3eb859111651fae46f88f123262374525842d232e3d9c2288b7508c22d2c2328463001616044668bb5119e2e943e88bb328162c641c4835306a23b6454b80ff045e08c439a82d71666268c1f9820706551f461c4877d06a60d441d780fd01fe08c49be82d70502268c507884f0fe2304476c809b0a5e3b7a3dec939117e355a3dcc31b1efd137689a84dd19251eb615f89ad04651e860e58e7088e311c4435872888e33e74238479d8412281440147938fc62dda3c8c1150bf51dbe65889388ec70c64632475d87664b6a3acc46129da34123abc0810bed1d5608a8cd68e9f23f4a538c0a8e8f2e9c5b98b1724b62eaa39ac0e10766083c79e472b92e60542394c4670f79185631e86148e1715fc03446e3853a4352369cb3322422d8235bc8d52a19199e18f866700151a6657f8633174d1a367f68bc68ccf117c9ca464796720e0c5a843b785324a72137c17922a20f5c7cd842a82a7054c0a8826f076d19065e392ff179d18ee1918e048c3b20fc9ab4617a40249a4436886b17a5182e1a0817b0ce917e649f8451042d1796709831d0e95174e5da8d8f170d16f617e81768b771e445d9455f853a05da2acc7471dbe1c92018c03115cd008e01180311e45154e01180310abd151e01887288a8700c401185d28a63008c0188f008a5f00c40118efe849700c4125451f804627f228dc03117d10cc6011803106610d7e018835e8a2f008c01892c08a2b00c40118c0489cf008c01884e68a1700c4451414d80620532281c0310046246227fc031245113e601180312305136e01891a6895f00c490244a5804600c4a8444a3804650da24fc02300621f421c2c03100460e1224ac03100464ce2249c023198511a60188c00889f00c49a340078046001a20dc031183d105e0188ff6882b00c49ae4335804600c419a404b8062008c02543ff80623f021fcc031004614c21dac0310046458a1d7c023006245821d1c031004643da1bfc0230062320a0afc0230062057a1b2c03100463b0a1acc03107fd0176011803100b90d5e018802309450cf60118a40866700c40119140863b00c46d343118062416a183c02312a90c16011895885fb008c60d42d7804600c45fe42bf804600c44bc429d8062008c7704281804600c44b04277804600c44b74077804600c403b42698062257a104c03112e101560188054837300c44b641a1806230820bbc0311b4505a60188d9e8273168c37041358f561c5c33340c991a6127c13b405180a2079c32380c90d82082493981b881930ec402880c9027205dc20081348193079c32380c91f6904d60d0813903ce191c3f58611076205a409a41b98c8e49d40dc41778272024a01fc083007d008620b8cd302ee0082028c13904d2014213dc2d714d109a602f83b103ce251404984010eb1096e89e895a84ab238c5db424d9f863e8a116c8ed16d901460288139929604e2028d1970c9e079c028820924e61adc9f081e700a2193c11686110e56082493986b7049a002c2d987090cf20ec4877825501763db45ef93da84ab0c6c1a5815327aa) (q (ReplayFast.packedGroup 6 0x2d2c46888e11776240c0b840a39b6a07c44708bbb07260f8419680ef077e48ec24184811fbe2c6417988eb02e207b45d98715206620341ae87790f4a1ec45da8b87014621641e040a3830a06a40518165132a264413b8531192d07b60e7818507c2292c0fd878f12be07b41e081a9014605944c98995131e0c14134835f097a1c824afc78f01760e4c52589b7136a261c104835f0e42131c25e84c3172e0c145c380a1017a377c57e8b4b0c9a0cda077cbb9077e03ba495c8e11775217e4468887055e15840d040ef96c223845dd88e7177a251c07781708f7324ac7b344f591e23ea41a5cd33232d011634180451666109c2b285da808b23845b088f1232e233c488831b008a13d40538ca31f510ab634184910aca109a0ffc315170d00e60918327055a292c3f8878f13f62e1c022834b169601440ff8b7507ee05dc0d08a0912ca00e43dc8f0f1da237fc46e88db0b0e0b3c11488508f7301141568269130a136c00080cf0f710d2e1ef81f1074e0d2c05d87b8859b0f7c0f8863915fa0b345a5831927d10b363c7863915fa18d45c3834d00a22dd452588e116c20c6c1fb82ad0fe24e340d089e710be3c3c1668ed090bf0f7c0f8951116311ee647b85dc83ff0d341c1838d07122ccc57e8b7500a236545c3412b974a18ac3c780450fe2174452587b908921a145ba8c1107160d343158a4b03ea07fc1008b331b2a1c845c384bf0bb20144252812b15f91ee61c5862b0f1e01143f885db0bba1c8c47d84bf031607d40ff8423094907763f8878f174a23845b0862b0f72011447885d103ba112478785dd0bb61c8c4189197097e017441586af20b107763f8878f174a18ac58c81dd07be0fcc59983a511ee17744f1872283bb2c644708b610c56174447d88db0e46217c13d8b330726077238ec78f0c561ee43f880450ba20e24291895d11b645bc1fa8bbd0e3a151428f495d87121e3c21183648f731a148fc8eb88e3b23343f8805f11ba36545db8b87026a11943688f6286e30e242e8820f068e0d0c05d83df0bba177c2a284b51d262ed213dc31b1222234423083a51c2e0dc47888cb1043a1c7428f425d8e2a017c488867b22ce36bc5c3883109a2192408a8ea919660972088c451128a3ccc20087b9053609ec44b81111fc51dce02f8e031f5114865478bba8a3f2f3c02f8bb489eb2ecc02f8bc6884703fc1a982b5836e381a011c5df229e033a001c9590a0e2e8c76b800300462d5c3d1871311a641ec27d85c90ee6087417386d71c81008e5ab8b09176203dc59f80cb0c723b5c3a294c1225e289c0a08607036e0afc4ec82b509e9000e59f895917462c24065863916ae3b5c53187450a0e2ef42118bb101ee289c2ad912f0282181c01182d713b213d400180050a3d108e3d1871311a641ec27d8773043a0b9c1aa80ed21a631820a9c44704ee271a0a7cb47164e2bc45a193b9168102ae3d1871301562fd4232895d02e102ae38987a3119a3a0c4ac8c2d1faa1db4a79923d038e06f422d80ab119202b40a98423007a053a0a9c9590f461c4c5f8820f22963394290834920aa1c22055c8cd0f461c4c3b692e3119a3f543d187130eda53cc91e81c7037a116c4ac8c2d084600f446687a30e26232c055814f829e054c13185211ab1108e4668e832402116c232842d2756108ca46495d919a1e8c3898865026a1db423289be92b304549724955822a17cc2fb84cd01b201a23abc1150ead20be08a808104f1206e03b92d68ff324f4350903a8f0b1c5c99043d187a2425a35fc46508c6002c43088070f0a316c2cd86bf0fb51e1640388bf0fb21afe1e289068d03233c7298eed0016183475f467d8e5224d20fec1fd0d7d19ee58c805f1649187630e86810cfa290c0d0461d94962e5c34181a08a8b23cc4708b610f0618745cb86850d06292c47888db1f52465c10382a70342025c17c883d111e122414e849f132e27940ea85ad0c7237f43c287f91766233c0538ee2854f1d1429882d7110a160c037420788720d6c24141dd96322e5c342868311e223845b088f31f52465c417892b1be63a340ee89450cf625241038783054e0982103c8f1172e1a0c34288f31f52465c4708b6112563a344178df303ba251433d89490bb20da458c87211766081c153cc53119a53cc2a2876e840f2e5c3428683149618744aa883d040e0a9c4b581ad1035081e5258b970d061a144aa883d176607c458c81a1037225944eb82d7134a00dc103800511061d440d682ed110214745c384f30f6200f46df8291075a3a8a0d6c481035a12224aac0970e9a06e40f590829293292c418886510da21ac629800b0f061d2c0d38885110e160c19a41dd91e224ac74691971f5223cc33c859110622194436886b18a632c4005878303ba349c442492b91e2465c7d4894110aa164248cc9f9172d20be47b832c8ff320bc5ca4449873a0bec495839d05f6163c3cd844911e637da2c7c3f7297511263cd839d0b1e0bec6428449035a23dc244458f8fee30f2224c2d5085a0e7417d879b11be163403b827705020a744e4899d13da23840bb87f907ea3b4446e88db091216b4281844903aa08a448c458d972e23c42c7883d1082163441b8c5310be44147c28f630d962e924a1c39d05f624ae47b8480837f06840df491d83aa122248cc3a120150ace0f383a70802112c254894d0565) (ReplayFast.packedGroup 6 0x2bf46628395172d076e0be8b8717ee2c642df894d0cf21a846ad8b9708320c3445e87790f4e2ed40888b33012220c470f8e2515fa195c5a5417d82222ccc2538bb30f2a1ee45dd81db163208040be86a118da2e5a0bec1111666129c5d981db163208043dc8bbb02fa25347eb890a83b7129c3dc8bbb02fa2ecc2db8bb50f2a2534048883102222ccc0ed890b07be077c31b832d181a02ec6f98c991749077e25387b9177625345d981db1216101c9a6830f01220ba422981df0a42122c2ba81cb08e9076e0888b330cf21a840ed8b9712a22bf20efc09105d2077c42b800b10c239aa229c7b9177625343c0844b08ad05f64a6811116660e0c1cb839916962c6457e817d03ce076c2298d690a4116de048885310b639aa290c94d1e9e4d32253c7b90a41086e4a689370de6225a048c091094e2eec4a585b70b96086c7ee8e6a8b9705c42dbc4a701162eea253c8f1232e3ea40488945112e380ca268f6489330a6c14c81750016152c2e5448f91a237e2246c94b1952312425381e52019115e7c68bbc83b7252c3538d5b0d4a10640ed40918122465c4a58091177a115c3ba895a88af101c126444d889a1daa048c48d128a115c228845b08b232c45a58b61001624ac547808b1cba02d45db8ba5176a12645dc935110662c6404885b30b762e1a048c0b5176a251472e8ba5151e2ecc22b8b4b085a0444599848f1ab61a943bf838108322e1c0488afc891f116465889450e1a123c4844499928a16dc5b488bb115a227ca71448d891a12643438bbb0b223d92343c9091b1a241a308c8f1232d163e3dc8bba89eb02d45de411182222ee43dc84f486671e7c3c58797170e2ed44ac8bb2822313d4478919710f613d41998111176502d64668945181202d47ee886f001504467b381111f510cce27a847711ba2edc7f78bb51c06370446181f11ece100465f91390666503227acbbb0116252c27a858f177a254c6398d5b05720d9c0b8458f9776022c4ad44f597762a3c1d0c94b011631cc11582c31a510e2e134899c85670dec28482b3172e00945ba84f516320e841c58afd1696038432587551d1633a4809458d8b72354a27ac4f5177214241598b97004a16345ba44f58a120acc5cb802516ea13d47664025873a0e241cf8b191696009457e44f59282364c5a5838d071605ae57e816b16310ace47882b301250d1e6f68740856714241bd831b056613d45d9820f1e660d1c5ba839f01a62bf227ac58f15fa0e7c1c684f516e9163e28482b30c222d2c1c4858f16ea2e1c0f38401296a27ec5dc46118a120acc1bd8ddd170e1e5413d8ecc85672c641d0839d07162bf45ba82b31695163e1c4838d16ea184457e458d9ece14241bd8f331a3e3dec5d945098a122cca1d8c64d0761161e4c488988a130e4c5ba838309eb13d45a544db8f62083c4878c31139507e607e831c812f233c1f640398712292c3c787f100c200e4002822f24121c8c709875103f20d4421c8531139a0c4475c854514ee025c2e8850909910c461fb84790342157444740978fe21e3c44288311da22c64447872300b6025c59981f111b62ef44708b6106360c445a5838906aa0d4407684790a8a2abc6648a96862323441d2882b1c2e32c20c6d4c315f9025e3f881fb182100e63c787f100c21c8c60382cb07120d34525818d1da2223c17c809714ee3ae421384791666081401c835313422bf4079829c812f1e3c3f8872305960e2418888f7040e0a9c04b943a86231fc475c842707ee136a0c6c78f0fe201843918c0724120b2c1c48a4b0aba063475c916f084e0fdc26d81a118860b3621c82d6831b1fc43c780612412157439182cb071223dc10382a71346271404b88190a8a22042e8858f0d0d025e3c787f1180e0e2407282f7031a0d92030c78f14960e243f88061012e441c3918721059a157459982f7084e012c0c68310859b1e3c3f888e116c22ed403088870b0e0bcc04b82cd071223c43918fa9232e219442c45878712016c12c8723238210b40fd8bbd11ba2ccc5db831b0e2e21943b98f6280c32ed43c783890fe2018441b88410b0e2edc5de888f0e2e233448182590e4610b423c81fb1d722ccc754858c92071e3c3f880610b0e223c17c8a4b11c221045de8837176e01d441882cd176a2d841c487230e42216459982f7084e012c0c68a77062121664668717064e0c6c10289a112fa08d41a8842d12721dce6ab86ef853632c2166c78f0fe23c3c768858700c3237446d806084b3016c1a840618f1e0e243f891eb10a2140c507835b087226c4243835105f6018201cc1f111c22d8418d847707be00e45cb82591c6d00e616680388b9b1e0c37740519a6a0142217c8cf0ee50cce57e8b751f3e2d2c1c6831b201e32fc1a48b191f5a36bc4188e5b189a2a5a060c7b10e2a173205ec2fb05e61e0c0f88a4b0782028406080bd1d0a2bf45c382fb163200f4176878314961d343a5821d09e2369414387b1075a2ecc5a5820706660cd41af943511090f069be874d0e9607ac18e83071b7e3342077c31f069a2c646f983ad23b63c9c5d28bb510761d347c480ee85cf52dc1ee41ed863e0b9c4ff94b706f106a643d831f0b4639ac0d488771ebe27fca5b943e8353168c11e886918de0de20b2c93d11a2027472280af126a21c465840ef83d61eb2051c3bf08ee028c7078bbd085e)))))) (q (q (q (q (ReplayFast.packedGroup 6 0x2d8409c8ba50d5e2e5c3159191220a381c57e84df01da193c1208e450de21bd416e8b19089204ac46e85dd17662edc05d87152642354216ec64f01222dd438e803d17661ec429e4241977605445de800d11c22d8448f859082d302445ba8151177a32c45dc8139174a008400686af149624f40d49081126609845da88c102d2060c5cb9105191613bc25783b5183a2d8437e8bb6830728a492c86490ffa280a0b4c0910c5618cc5cb818315f905465dc86af01222dd40a88bb5107646945a5834d02a22ed409c8ba50d5e2ee441d8cb5170e1e0c46d891101222dd40108241172e18ac3a58605049a13c4076874d109a26ec18f8281043a07944f6836f02d2000482c87ad0bba177c8a485630b5905a627884ef069a292c227831d02d207ac58c8e27074a2cca120cbbb00420a54324832111c62edc1208fc2804b009459942418b6225520a8c8db177602445ba8bb902722e94010800d0d5e0b7446288c11192054408a8b97220a090426f8b330eda1ddc4528271068610347e14241a20a381c26f80ed0eda1ddc43c821d14a22d2a0a8c8c9118223140488b7500420b9c09c8ba5001a1abc58c879b05f6239c4718b61176e355c37e81150dda1bd45cb91051c0e137c0768777043a09046ff825706e600cc0f88395077a02b40a84395874e3384073902c85bb02445ba802105ce236c5dd82dd17710b9e1c4839d07262d2c58c929f16650b763a2809116ea04e45d2800d0d5e239c4718b61176e0b745cb862b220a381c26f82e51696286422191a5188a03fc4c691fb057e09dc8e089ad133a08741c281d50ee22c6411a84870f4a07ac43f8c1117650b9638b941e85bb02444738b610e2e04e45d286fd283e1bb45a58a191406311406a8afc82731b2c5de8139232508fe18f82e683db35ac5994139827202445ba81ed1666028c8268b6083db04e44a386cb04b62ef209cc6cb177a3e345dc86cb177a262401081391696235c18f81ed06f20b9c14d825483db087411f8bb51076336209cc6cb177a02445ba843b0d92262400686af234a0b9414d8f5480430034357809116ea10b409c808905c20b740108bbd03da2d2c172d1a50cba3d545da87170ae100860488b7505ba2ee409c82e5085a1abc52586cb124e119c2318ba516962d840108b19072a2ecc1808b870c5e42a41fd8bb50c06137c51c817087f71dfc41e83b4872b06a4495430181222dd45b080a316662e9401c8bbb1b122bf44ba84dd02e100860488b751772028c599824911c22eec0d48d891fce2bf41ef8a2900410b7609c842d05ba249c2338b4b06022e1c2df807301ae2c64a058bb48603003409c82dd124e1b2c5d283011766118c5b08467169602445ba838905b60b2421686af1496141c3ca862f1bbe03fc07e839507f62c643d485d287f702445ba8b6115562ccc6b58092872b42a445a87e104b20c148c082be8603118c966817085bb04e40488bbd03da0ddc826919283db11747c64139839610b40488cb11fa23be4239859b0b3e04e45dc904d232d04e618f809116ea0efc00686af10f6079409c879b04c21e0c58c86b7176907960488b7506f60acc1ce8393073e2eec58c8b3315fa10341a181f1041e082c6ad833b04d504e643d8bbd1496238c32e8bb7232e236c5da8a2d0e2e087411e87d716321f84605880d1da23f9c0c08bb3147a1c8488c855d06b100362d181e510621abc0068139177a1b2c658892910c621c44368bb5176e21cc5dc878301222dd45d28a4b03522ecc3f18f3f1e1e2e1c58c81ed16c205945a58dcd0c624bfc3a584b50b4e137c257852b0c4e28a435092590ffa17f20f6c7e31e1e2c643c18a4b01462ccc9468b4b0e9618c42c184ef076906a60488b751a3223d40becb3301462d820a9d04d1f8504e67e19193001a1bf44ad400d81222dd449186e7177a09348cb895b001a0e241ce8393073e2d2c58c8b3315fa0c7c088c40d067500364919197128e2ee45de895b049a168c41886af01222dd48d28b4b063e04440f681a910ee003458c8717038a07245fc8ce106020de41ef88ff16661d84195873d04022eca088c8d711aa3e7409c4091812204440a98bbd03be05f44a5919283cb0ba4576417d82fa054c04881110b4607947af8875049a1bf48cb41e583ca054c088809113120b74255824d080e465a0f2c15302221ba41268d17232d054e0888091128a24bc65882dd10da2edc0a984ab0dd22424439415391ba2eec20392608223044459981e5177a054c2848383177639dc5a5415383ca2ef4048815317660444599817d17720e545da8945106216d45a58a551b5e0fec5dd841b1c9205c42fc94148837022c33643fb96321dec3c1883108ee292c3f891071f52221c767855d10d621b4176841b001619441fd8afc82a705f45dc8395176a1e0c0f28bbd128a0244418847714962a3c5dd88e116c210bc25d8ba516964df4229886b10da002c0d3806f0e9a13c4118815308d1114e5478872872b13d40f2c1e523250c369b48f7083cb252c0f286eb1f19079646d8bbb061a0794605895a861b1f8446d8bbb129605f45dc809110620c3438685a7110a2a3c130430d8d4e302c12a417d812205f42c78893112a253440e8d0f19521a9c0f284ab0e1a077e17481db8396168c005417d8b1e0444599817d170e2fdc58c85bf129a076c4858d5307be) (ReplayFast.packedGroup 6 0x2ee40118bbb209a2d8405181ec80432e5c0068027176a00840158049177100ae0488b751696192404a8bbd01ae20c40908ba500562d840518d89153605ac599402b81222dd41c4883110662edc0908ba5107e20f4324800d025610b42328463027200ac07f80f70b660a744cb80db24022eec01c809b17660754060825d25722cca06dc00d025611940488b75118224840c180db177632cc01c8bb28257192449c88c30f7a0a64095413981223b245ba412181222dd41c4800d119e3324671893901da071c6ef8e2d08c62d8206bc783177a1924006874b1c4a1d3426f8b190462035c9be84f1149602445ba8389001a19245de80d7076a2d842348439093e3cac57e803d0bd21d9c5dd8873007203045d940d7974a49146be409596ea2d2c1c48783143220ec8d2874b06a617343008ba48043009c5cb80950042035c090887324b239aa090c649176a2ecc06b8121025746a44aa412181222dd4033806302422eec14a8eaf1526103c0be4121801a236c5de88d111c22d8418f882b08c20a64418823f01eb183c97f40d781ae048440a82c505722eec46d80f4824346a4324895481af192441286a101ae20a4266869881af17d47354021804e02545dc8b970042035c4118811058a0ae45dd8bb711c603d65de88e1192a2d8206bc0d7172d008601080d7a35203d2010c4d1176a19240488b7501ae2c641ce812102561d0445f88c70e5a50a401090f0825719240488b7503e2084408a8b3319be42645dd80bb19b9048606b8b1909a202445ba8d130e7e23145db8cdf1e4a2eea06bc7b1041902560068049172d009e5cb800d004e01261b5858e804f01245cb89590c9201b48c986a10642009c3ab8b1917722ecc599918d176e01ce08a8d4c804f1924350809116ea009c5b080a30eae2cca013c23d0f56192419088d5001a02440139233186613342dc8c191eee4a62013c073012200343508095004e243204ac23d0f56192419088d5010e16cca3c87090f5e428c3f64027847a1eac324832111aa256400680911ed6287c15c8a831b4a0254619882900d2009c09a409598324d3c9f78fd080e7103404a406d801a2ef40308bbb11c22d84415886510e5018646a893d1a0219f2024cb9712b22ecc3a2864901222dd45a580490f4e1eac5dc8b1900c22eec090842d00d901260488b7516962e5c4ac8bb30e8a1924024842d00e62ee40308bbb0256035c58c806d80da3f9c5de83df145104ae0488b7512b22ecc5a5874500c22eec14a8649001a175c5de837711c62edc4868161246611cc0de8c3281af02445ba895917662d2c5dc874500c22eec216800d1ca22e9432480d71222238c1bb8bb70dfa302c08a81430e9e2ccc1c08afc81af1d144ac8bb301222dd40308295177600347288649177a28a449e87fd060250e42fe4073972e00341b580d7177501260488b7516962e5c4ac8bb300922c64090807317750486324800d06d62ee40368bbd119a47ba036c09116ea0bec350833316960e240068a191fce121c1ef81cf121a1c243f0813c809302445ba8b4b071225645d9800d1ca21d1409585bf0b722ee40308bbb00da2ef450c804901da04846ef93c516c23384599406d945217d492c87671ec63c0c2378420809302445ba895917662d2c09585bf17721d140308bbb001a39444718bb7009217ac180404981222dd409585bf177228644ac8bb316960e244718bb70e2e1d140308bbb052a09842dc85b30b4e003472886490e0a04e424082ed00da3f4411d88690eae0124539406d839a239c5b0923300d904e60488b7507be24343f0888f08fe04540488b7507122e94501874f01760c2c0078afc825702445ba8b4b0712192400680d717760a543848707039e24f45de8a1911c6120c5db83df1d5e07640cc81351182280a06bc09116ea25645d98b4b00e700e4011c7b91771003601187b90019008606a8081077900365dd800d177a054c011400d82722e940068b870c5e008c4a080210d5e331c2e9400d82562d2c0488b750712008c4a08cb1001a16fc03980d716322ed41148eef16c241342c88bba8257008c4a0812a82a323745dd4023804605445de8cb101222dd45dc8139004200340f486ed0dce24f45dd88e116c20c7c43989ff053607cc6ab8bb3118a077405485f7172d07ce14d87151aad07a67988bbc825732c40068f30804705445de8cb101222dd45dc8139174a00843578a4b169604ac5c387990c5e05a45da8023176601845dd893d2101008e0a88bbd14961abc09c8ba517722d2c0958b870f3218bc0b48bb5119a008a0b4d0a909d21d2c304883d09fd008e0488b750d5e003409c8bb902a22ef46588b4b0256008c5c38ba50c5e180c0488b75071204e45d2800d09be13a45da8713022a1ddc10e8eef1c362d82011cb87174a18bc1c4879921520b245258b972322441470385d309be139407f80fd119a1c4ca7982bf0eee2c644c18305043a0bec6ff82570a1a07cc011412b81222dd45a58151177a1b446588bb902722e94010800d0d5e05a45dd88e116c200e45d9812b118a23044648f2b1c8a2bf43788115172e441426f82dd03d22c645da935128922eda095c09116ea2ee45a58169177600e45d98151177a00344708b61004204ac32490530dce46a446e893319662eda095c151169605a45dd8bb901222dd45de800d11c2)) (q (ReplayFast.packedGroup 6 0x3d8c5da89110e8207c41078b190cd20bec12b82291696206c46887c30281037e21391b506c1001e048806b085a24f45de8a191c1e0c7c00381211ab5001e06f8b33012201ac49e8bbd1c1e2dd421f843d143223c40108027174a036c3158a4b02860f7c47f840f246610442ab8007176603bc072813907fe04f2003c55711e200840138ba50c56054c0038713283e05a43d287a315662e1c25a91f11d22453c16b89c50d15001e38d8557166602445ba8027001a2ed441d937d02d60bec85b91490912169c0e78709181a00840488b7514962e1c3278afd22b6479c003416b9666008401385d1163233ac5c384cf0b721ec47628df30c9e442a0b4c71311aa1cf43308213047a13820a9c7790f061e645da889b170d050e035893d121a1f8407790791cd503be06f8b33012201ac49e8bbd1c1e2dd421f843d1432009c06d842d10f62ecc13080ee824b47f444740df812201ac49e8bbd1c1e2dd421f843d143200840138ba5085a21ec2068ce101be24343f08125176a4a7c58c879b1bee3d544068eaf13a2064c81641258fc200840488b75004e2e9431587831076148c442829d092647f44f281810b5a332c2dd40df8cf2356c5ef80bb0b29036e0488b75004e21ec159838907262eec5a58b33127a0c645de81e51c1d01ae216809116ea009c43d800d00d60e241c98b4b16660c640f28e0f275e2ef2035c09116ea01ac5dd812501b6356c207841d02f9036e0358bbb004202445ba8027174a10b4315887b001a292c06d8bbd126e06a42eb8935106209843f088cd11a2221c2918bb516960bcc3a6874b0872037a06dc12501b601ac5dd802101222dd40138ba5085a18ac43d8a4b143210f421f8e0f246210349198bb304c22ccc2ab80ef02720094015813d892a2f7a09cd14f019a1c7c19740ef804202445ba8027174a18ac2e88a4b0a461c8c14e80ee824b01ac5dd8125121103be10080ef004504960358bbb085a00346ad8125120e1dd449a82b9176e230c1ea926081b701ac5dd809116ea009c216887b001a0f7c23c80db1ab6049449b81a9120e20c41308e46824b10b40488bbd1432383c18f81218b6239aa06dc3df00d624245dd406b804202445ba8027174a10b42e8800d01b60f7c1fb83f507ce0fcc23c8b61166601ac33c844911e61a0c30e8b1913ce048441889371d9904860108ba50c56009c43d800d1116221c2d382610f321c1c1078b870b5a193ca508f7d028101ae18d88f10042009c216887b001a124446e8bdf096a2edc05d8cf107aa126409091970b22287413a88310f8e01ac4434121896a0084013862b14961f843f887f7176606840dc8715139e1cec3a087d70ef251840f888311632095c446825f05a20cf42888eca81b723c4010809116ea009c5d2862b10f6003452588dd176e036c2488eb91ece23ec25a8bb3232e236c2c887e10e2a12ec13a88311c9201ac5a58bb50e96069c21b874d1916037e24f84ae81b7009c01088dd176e23c40488b750ba223cc34286831ece465c4a48590817b029c44c406da02218ac34b802500562f7c1ab84950e460fbc20b402b8bb209b41ff40258bb61c9410183fe804718ac5ef826d0bbe158c80881768043036c5dd802300da2ccc0488b7501b62eec0518b6111ba2edc06f8b4b00722ecc01088c911863b8a010c0db177602445ba8b97004a23745db80df169600e45d9871500562ef45618ba500422ed408a889c804300845c3862f01222dd40368b3301b62eec1f98b97004a1e6406f8b4b040e0bdc522802b149605a44ed849f0b5220f405e888c81bf036c5dd809116ea01b45998b97004a00845c3879911ba2edc0518b6100562ef40068a1710562e944188865181a2ed206dc06d16662e5c012802b177a00340488b750d424964514893d07be028c5b08a110ece10442bb87070e1a0bc432588c122e101ce26f86e480db2e5c012802b177a01cc5d980d7177601b401140d7a4b228a43fc809b881a05c2036c021170e2e5c012802b177a00340488b751776024c01c8b4b142e20ac0368ba5106238ea039cb97004a00ac5de8d191776024c43987b906362ee40398ef10d46102c071809b069101ce38a8b9700e61a7c351830c80e71c5418d8b9700e6026c3a0834909a6038c186409b80422e1c5cb809116ea07c41078b19022a173c0c64073a1c6134c3a0833f0f2100960488b7507260092015cb9700562ecc488824d232e256c3508715101a41e468d83df2466026c599402b91b6239c5b0802b169624445cb80d7176a39ac18f807281af2eec4738b6100422e1c3ca8b97209a2ee414a802b169620ec53d8c0d09be2e9431e88d714ca4362024c2fb1ffe0804708846c805702445ba8b97004e01245d9803917760a544718bb701b62ccc06b8c0b0055035e0488b75004e01245d9803917762e5c06d8b3301c632645d282950042035c2ea8afc81b702445ba843b004e0e240248bb311c62edc5cb803917760a5443d834d0042003452580a301ca4f145b080ed01823abc06b8a970c7a173486c8623176a13f494440d780ca192c06f84d70bf903069e283df2466120c19682070aae04940c281be809302445ba8389172e012459980a316c2236c4718bbb052a2edc38a880d20f20f7c919809b8656134c628404991b62e5c5dd829511c62edc406802b9a363f0a013c09116ea) (ReplayFast.packedGroup 6 0x2ed4003820f008a2e1c32187b124ea23845b0806f17e2540425a84cf15fa3adc31c8de080df01740038027001a22fc462871500e6186a022c20f004e00845dd8635008a1f843f28bb70e2a1d0425a9030808b009c02c8bb5008a20cc5db871500f901160488b750042009c5dd805d00b22ed40038635008a2214037809116ea00840138bbb0566025c4708b610ba200348cb887311ee25244158545169501be287806e812f1a141fb88fa80fb2eec4708b61000e025c8cb406b83a203cc0984059800e00842e8800d062a2e1c02c8bbb00d62ecc3898e93108e15ec26a406b804e27ec01040598042001c0068315170e01ac5d984c51e3600840138dab176e44d449e815300b20082035c20f0f4a34648198e6a80bb001c013800d0f061e640ff8bb4800f02ac599806b177601745d98d19177a001c2ab8f0300422e944718121176d01760038021004e1e3c3f98dd8800f00845d2806b177602ac599809116ea009c43d80db04c2001c1ce8b19073e2bf409e8389169601743f08bb3001a1c8c6ca81f1170e5284933864f11fe15dc383400780ba1f840108ba50c5602445ba802710f6036c1308bb300d602ac5998007149647ec29180ef163201f439181f124420ffc4ae8bdf1d422d2a077c021174a18ac0488b75004e21ec06d826100ba1f84291800723f62ecc5258ed1017f1c8c6ca922100a901f65d2800701562ccc1d283b301de2d2a02ec14300422e94315809116ea009c43d80db04c22ecc055806b1776001c52591fb02aa19e46ad849117be0a8425f81a1037226644c1816916320bec243807d017e04b402e825e82d300845d2867917be02ec0358bbb01562ccc6ad841d0d4a02445ba813d0416528475b8b4b1efa377c5b0415580d62eec0558b330bae054e68d824c828700845d2809116ea009c43d806b177602ac5998389073a0e7c5a58b1915fa0c640f2813d0bae093209ec6791ab62f7c20e80bb0eb9036e0358bbb01562ccc0108ba50c5602445ba80db06f60e241ce839f16962c6457e8d25041e243c80e40db81562ccc0358bbb1a322ef40038021174a18ac0488b75004e292c4c688e323f62edc406871501b60cd424083df024341e433c8d5b092212d47d740db937609344188d1b1976356a055c06b1776001c0108ba50c5602445ba802714960e4c0518b6123f604840558bb301b623d43528821127a24345de83df131a120c24083350d762002055c12101562d2c0488b75072600840038027174a18ac8fd80a300d6174452580e502ee0ffc2488bdf1c160d5c26280bb1be60cac2b48b87006223bc3278b19131a0eb419b803d02aa073c07684871c0e1aec19a41218042009c5d2862b10f6155c06d8bb304c21a5a06dc09116ea028c5b0806b177648cc67c893d177a238c5db9079101a1c54353830c815702445ba83930042001c0138ba50c5647ec0358bbb01462d849e28dbf07023e5407e923b0156155c8fe923301b63a244cb8999024233e449e8bbd131a238c1c2829d176e2c641798843115e1de444640db81222dd401380a316c201ac5dd80ab0aae48cc0108ba50726001c91d93c501fa36fc31591fb090e4e2c17d8b1901b62ef44c688e305ae2edc0909079101a1c544048d5a824321ec5258bb304c21fcc29740db804202445ba8027174a0e4c31580ab000e4f1407e91fb00d62eec43d893d03522ecc13087f307f102ae010809116ea009c5d28393000e48ec9e280fd070236fc31591fb00d62eec43d800d149606841ff899917be0754243848327160cd4194898d0d122ef449e81a904c209ac2f28275176901ae0038021174a18ac0488b75004e174452582b323f63b640358b4b01562ccc9e282ad12324ae41c58e88815702ac0108027056602445ba8ba50c5601ac5a588e116c2184448880db1766001c18d812116320bec4a18fe711ba2f7c1ef8bb701760d240f88257043a08a41128bb5119a28e443284df24a6181c8828581036a127a090c021004e0acc0488b75174a18ac0358b4b11c22d8418d80db1766001c1b883b301df311457e40ab8c220084013809116ea01ac06d8bb3001a1e6c3c1879916322ed45c380ab01dd01ae308802101222dd401380db1766174403587790f361e0c3cc8b19176a2e1c6348f5b15fa2464599406b9f4e009c00382b301222dd40108ba50c563b648fd85d1001a292c4708b61105639240d3806b16660ab448c81bf257101ae7d3800d004e23845b0882b1c9211847b1831f124a23440488b75000e09ec24d8b1904864eb43ac4007804e00840488b75000e2eec0358bb301b7077401c8b4a80d701ac013887b0122001c4a78bbb085a003406d8783176a03be7b18fa681b71c6c0108ba501222dd4013806b01be21ec003894f177618ac00688e101b62d8403a843705e60b541688b4b111a4a44443882b23fa2edc479886509222ed49be87530a1e132c79a85ac81bf06cc15a40db81be001c5dd802700d621ec048894f11c224440108b75174a036c31585d1149623cc341852305ae0a7424f881b132e3cac34283350c3a0fd448e40df80d6009c43d8091000e253c5dd802116ea2e94216800d1496124446e8bb71ec62ed406f87e111f60a9c1fa831081bf001c5dd802700d621ec048894f11c22d845ba8021174a18ac06d8491096a23745db871501be2ccc18d800d085a))) (q (q (ReplayFast.packedGroup 6 0x6368d5860a82a30a648a883db05d20b143ee88c503b619da09ec05f27c205ec3498341031a04f45bf809f00be064c9f0832314be002c164829b13fe32940a883dd16aa0f7c82a8c2b21c62bac16d838902c21c5459e832525f20cac5e68f4d0a662f845e281fb14e6081c3a584e71721064e02f93e10646065c613817b0326002c14d8161224e14cc16d88b50df622da0cbd3e10346065c9f78193001504f602f93e1033206a409e819c83530d049dd8675089a153419194c4833b2e84076834100be4f840ce844d0a9e335433b8d7b175d067602f93e1064603b41a083dd298a0a6c2b786770d5e1b5c7038bae8333017c9f08199027a06a40ce413da3fe04f434a83b6835302ec33c85dd174106761a0805f0c764f820ccc34100be4f8433a854d0646381462580bb07be490c8718b7f18e22cf20c9cbdb263e465c1a0818d8a9e1b0c33b418b807a1ecc02f85bf0c9e32c438787070a7e06742bc83b10d59060e02f800682fb202c4b4416b8a2a0b5a086c8c7021905a61918e2f1ee5055614c8f2882a715f433541518afa15bc3ed41439c9247da09ec5c5089a4eec2a7869523fe19dc921829903be0f6c46383388263068c2154123810e0214333410d8f9601fc1ed40f1866a0df4244938b07de157a077cd6112a9028e67687dd0fb2070c2ce8f6a812b0e4c76e4091840244648a2832b03160d7a03ccc1112d613e2030c5fb04f2134c39c8a9280bb0c647818a61115501661d383191e0629843f440479b6221e2022c79b04bd00e64998c5d186d009e42a893b100e319c35f89332466104445f8c5d1ba50086203893f08a2345c4838d6105723ca2006c64d12a9001e0488b75001a001c0228b3301462d8402c88cf004e008418f882b08c21da495e8da8804302445ba80451666028c5b08059001a009c864800700422bf432280a7008d009e0488b75004e011459980a316c2016400388cf10f6003402e8b4b00422bf43228061177623745db80391272392408680f080730114599805d169602445ba8027001a21ec00380a316c201640108afd0c8a01845dd803917660fcc467842d08c611947f3807880c3233c30b9269240219b42168c63273a4f12010c045166602445ba802701462d8402c8007119e0084006812306d211f41ef8bbb0c2e24f45db8cf923a22ecc3218e4280bb01640488b75004e011459980a316c221ec18f846102ca01845dd405981222dd4010804516660e4c00385d1001a01645a5809501de2ed402e80bd0262073c57e8df301da4de2077c095000e003418a405d81de001c04a8643177a236c02c8b4b00ba009c010804516660034525883b017a2bf470f86630cf2158c38483ff0b4e0aaa098c64311ae03c2077c09116ea011459980db004102565de88db008a2ccc010809116ea025406dc393202102560108b870c6a02445ba8027008a2ccc0518b6100b22d2c18f800711ae017452580971766036c098837901de0252098c42d0129025e072809681df02445ba8021008a2ccc1c980070ba203b40878afd1be611ec1b440db81222dd401380451666028c5b0805916960c7c5de805d000e21ec10e80db1eaa1d342968bb481b7235c0984095970e02445ba80451666028c5b0805916960c7c00388d7177a017401083931496238c91d8bb7012e04f202ccbbd00ba02445ba8027004201145998393000e17fc43d834d11b610ec91d901106a601645da809513b6197432181b5170e1b541d1405980ba02445ba8021008a2ccc0518b61000e00345258315170e025c02c8bb2812f18d426286630bbe3a44062855307fd0166191852c808b02445ba804516320e7402c8b4b01b6025c5da80ef177a286462140ef81b6025c022805901222dd458c802716962ed49a88bb70636001c46780ef177600e409ecbb30263029c65140db80b22d2c010809116ea011458c802716c209344708aa717760f7c06d4097812e2edc12a8bbd02a203be010809116ea011458c8027081a036e49e8d190fd62eca04bc00700df234c04b4059800e0c6402c8bbb11ba2edc0308319108a465a030c8dd176e23845b0805d000e00345da88db177a20ac4188e491b6e0db202cc09116ea011458c8027000e003402c8bbd049a1034128806117660ac406d8bb51076515c3f08d1b0d4e356c37b821100de0fa206dc059000e09345de80ab04a901860228b1900b209345de809116ea009c003887b00c22ed40558bb71eaa4aba055c8d7012f029c3c24061808a2c6402c824d081a2ef418c809116ea009c003883b14f63c3c26f87e10fc6025c68d86eb176e3dac58886f728a901660488b75008a2c64013800d013a34640308bb717664bd45da4045800e00842e8800d0122016402280ab041e346406d8319074a235c05e94a11b6214e42068373125a110206dc02700b22ed402280ab1a322ef4048809511c62edc126825b101a1bdc68d40ab976602ac5b0804511ce2ef449e913d1be902ae02c8bb5008a0924193805d01222dd401380210ba20c6c2068073205a0d9ca50834301762d2c5f383b314aa2bf4073863900d6338421688a7012e1c8c603825928760b5a04bc0270fc21f8c68d8bb700fb0a646ad407383e2082c6088d5b191d011602c8bb501222dd4013800d177601145d9803911c2236c5a58b61177a0e944159467157501160108bbb00b2) (ReplayFast.packedGroup 6 0x3d8c1eb88c120da2f340cf8e0501da047c7428b91001a152424886551c0d02b609880290e2a1f5c06e856d01260c346a78581096a001c46f8baf01622dfc8cb808510562d543ec84990a82297c21680ad119a04fc5e6873d28162c8c3d883af0f1a12ca056c13100521c543eb80930fb20a6c042800711be2ebc06e83c5085a15b418683231a9e166425a919710562d5424c8ca325be04540568bcd0a921fec9e4940b09222c8c33c87b1034a452c0f1947281bb04c401487150fae024c3ec829b232e0374232800b0a960c342cc8581079e10b400388df175e02144158b5501622dfc24c854114be1d0439d813f19464b7c08a8bcd0a92502c59187b1075e2e443c692ec827f024c1e7842d000e237c5bf8b550712465c46088cd179a502c591820f06a64eac076813d81a2381206ec131000e237c0588b7f232e024c042882b16aa0e2401487150fb21f5c24c89391ec623044618bcd0e820f5c0f883df148a2cf4107833f1646417c70240b1810a04c400388df232e024c01487150fae1f6424c8d3316aa32fc59e84511272230c1eb83df248629142b68c50810b04c4049919700521c5437787d8805304c400388df232e00a404680b50262465c00388df005202344668093010a02c462686cb21924a6c96f40b18262001c46f8baf232e024c0148805011a23340428ef116fe03740c087150162022414d85708163001c46f8b5516fe465c4668e8d01261dbc216846525ce0d4c622800b043a03fc2c08fd5070a2c8a042c31f08c207cc3b740298fc204c400388df0126465c5e280b1280a00a418f88d108c220ac09e813f0ede0224042829b13fe1b2c37886e70dda32546ab823f273e0b1421587170a0a1d943ab8069179a0e9c2a4857b2412104c526413f82620d2a014c131000e237c05894f71d1a2f143f0809316aa06640ce81a9001605ac09f837b07060e3459e8b0706361d6c01484010a923a645c8413f8262001c46f81a7232e04fc05a8bcc827f11dc00388df175e297c47691930596301c13b89c7088e0d4c622940b027e03b45838b2314ce2e420b5c1990352002c0d38131000e237c3f080b116aa06745d7816b29ee50147468bc50126465c5bf8149031a1dbc1c48bcd048e22fc46088c318220b2c6ab82990e42301c0348f5d096a0a0414e81510aae27b44d0819306aa3a140d98edf06ca40441f882f1174106ce17c85ad111d06a6098800711be1f840588b55033a2ebc0b594f7280a3a345e28a5f0126465c14d944d126624e435789450dce1bb45bf8389182207c43908f2b160e3ca461582c50856231c38b875701a62f342a487fb19222a2c25f910506fe2c8a0cec16b0262465c46786cb127106663f080b10262001c46f8b5502d6465c0448199119e183449c41998fc202c4098800711be3a345e28c1101121f840588131000e237c5aa816b232e06644a28896833304c400388df175e160404487e101622d540b594f7280a3a345e28093232e2dfc0a4838923d606345e6824702a2064c7428b910ede22fc4618d5705321f340348577011204c40499197196204ac2d282370a91064e0f88baf178a297c07f80f7160e0d3c77b863f09de13a40fc837f03f62c8c59e803d07660a1a0c6ccb11ec505ae098800711be53dc7468bc50126465c8c987bf085a118c232845100162dfc2c0838918224b9c0f5872123d60d4c076816b175e03fc0a880770a0626bc787823482d7001c46f919719921bfc526854882a3502c591838906a603b4608922123d61c849738a5f188a0ebc07f813f160e12fc25e829d17222e841b289a101aa3b7c8f183f1236104fe90484b908d104f64689212816304c40499197016223445b240b18262024c8cb80b10262001c46f8bc5027a04c40499197085a04fa09ec131000e237c5e6877d16aa309c0c087e114be024c8cb813d16fe0e249738231045e1c8c3908353244203b40a8846308ca002c2c0818d175e03fc07e816a831b060452f80a70646027c03f8e0509f203645d041518262024c8cb813f92821b4c17a413d88a2101410d413180be4f840bd805f27c20c8c09883db05320d048d58c4a8263017c9f0818d00be4f840a8813d11b606746e78199064604c42e393bb027e27fc00581cb039209ba09fd3bb0b8e0d0402f88db167e2e041918223027e01a40cf8e0501da0724005829b279a0f7209fc22327760d0402f88db167e2e0419186530532454415e82c1058a1f6421692a115d61c5c2998bcf281619ec17b8289051602ec1dc813f1c0904c61a0805f027a236c59f93e102a206740cc83df064604c482a81930532454405d87db085a38142a780ed260a002c4ff8e290445067602f8bf28333017c09e88db03322fcca51419980be06349f0413d80be4f84191819d16fe06641cf839307122c1c59e8b55027a0d047ac419980be06749f08199031b10240c690e2833b017c9f08403248606362a6818c8333054402f93e1064606644ff8341027a38140cf8a13277a0f1422f8826827b017c9f0815113fe4c2c0169453160e002c5d793bb0c6604f20cccb7f167a017c7638b55032e017c9f083230682489470241979ed22cf20a8c05f27c20c8c0a8854d0a9e1f3c3e987c507ba0f6c9b5844d1cc60f7c871800b08be2f941a08e050176064c46d832d1679064e02f937e82a3017c9f0832302a2)) (q (ReplayFast.packedGroup 6 0x2f947e38b2b07322bd411c803d010e0dec06194a3010a4c2c1b7408585b60a3c29980848187234493f40b7810e3a7c3c18e4d16f502ce053872e810f2cac1cc8af51f8e2f941bd808701662dba043c03d0c9e055c04340b386f62f947e38b2b07322bd4059810b109502ce1bd8be51f8e2cac0598e6d06f60e6457a88a90a0e02cc05b8b59063e4c2c7a940b7877e02e41908f10816708f40594087847a00f404340b39576023203bc03d0f5601da058c8f1001902b63378006813f19cc0034093863e02365068b58810f0c843d58f5300ee4fec5e5408591ca001a03fc7b31abe00f40ab85bf256a251c00585a10b3e22cc7f495030e0e201c6944077847a0c846b882bb1eae3c42016c0a71132262411c83210059017e3d98d5f1282062a01ccb3d07262dfa016c8d7021e0eb41ba4027801a2154013893b100e01ec6338039083200b46544039927601ec01c8807004e215402f81a308420af415b83d11aca480a01cc8071276009c42a9241120e44d4781802d807215bc8b9402380be1c5c13a8cb105c215c2006c4550262001c46f9197001a21940498e4908ca01dc0118bc5011a21b4191807f07ae0214016809f16aa021c47e80a7126a07341898e050942284a04fc32306f20dcc121827104c61cf2043c131000e237c5d79197001a392404f8865179a21547468783034e20c452f874d0e96384c118831c805b02140988093232e0034724846500ee041473e802d016502160988093232e0034724846500fe027c19183d7000e237c4328bcd10aa3a343c181a71062297c46788d1175e2d54042808701da1d2c709912f0639021e0988093000e237c1919197001a3924232807f07ae23445aa8085119e23041ef886500ee008c5e2808d1c0a02ec1968b3d01020cfc2a487fb068d01fe0988093232e00340ba8e4880ef22fc462817502d100a6118822f00fe07e427884ef05020a744e989ed134216b444282ab06be15640ae8f810991008e0118131000e237c8cb800d10ca2f3442a8e8d0f0620c426f8736804704c48cb8093001a39242328323106a00a409880930646001c46f9197001a21945e68e4908ca01dc0118b55010b0e241c18b7f08022cf203bc13101260c8c03b80290262465c006809f010a233c47e87d0810b04c400388df232e00344328bcd10aa3a343c18e49034e20c452f8084805304c40498323000e237c8cb800d10ca2f3442a8e8d0f06392423281a71062297c0e083d70052027c73e8077010b2ebc03fca550bc901de098800711be465c0068865179a024c724846516aa008c0989197000e237c5aa88d107be00344328bcd10aa3a343c18e49034e21ac4188a5f11da464c0e4810b022e27045838baf0c664bfc10e8efd19162dfc8ce829d00ee206c4d784831fce08cc0e9835f00b500a6098800711be465c0068865179a21547468783012620c41bd80b116aa36dc55d40239062234407a400d801a008c0988093232e0c8c4dc8cb0801b008c09891970d9604c4049802900fe22fc006407f8fb212643eb400d80460714357800d005204c400388df0126465c05b80a900fe002c17a8e450dda118c14d81610de21b9c2fb87db1f561fec212944b0a6e14d43db828304e60baa03fc1311aee008e098800711be00345e2802914be024c8cb882b16aa021c45f88c70e2e24e4498809f179a10b4231846508a2502c0058b7f164616041c492e7045e08c41a9802300fe0f1c1e980a90fb615042cc854b010a01a45d782a1075e311405680ff03f212cc58382d7272e14541f88b3c804704c400388df232e024c4158b55010e22fc49c842d08a22dfc1c4800d178a1c5c5e6835301da4b9c118846308ca002c2c088c7118a00a452f8e050176030c59e819707b60a643ea80d9175e4eac07f80d5053a008c2a440d98176237c312861f09ee164c3138a6f174203642f685ef0e15030e05d8131000e237c8cb809310562d5404388bf127210b42288b7f071200341a980ed08c6119400580d301022c1c2a480f70c7229bc37f8bae810f04c400388df232e024c4158b5500521f643eb8499010e02c61c4838316fe32fc59e40878262021c8cb800711be24dc058894516fd02c6098800711be465c0438f63179a00345e28939119e24dc049882b16aa276c01487d90fae126446183d707be081c23b8baf015a0a6c123829314be25047468a1f01623a141aa8b91045e04ac2a487fb105a381c10f8655063a13bc3a485dd0186092c25240b1978a1df45d78a5f01fa064c1a78ef703de0c72056c00711be1df452f919706a20d4c11880ff01fa17944a089451d1a2dfc41e839b02a1021e01487d90262024c3eb84990536001c46f919710562d54216846508a20f3c0058b7f0a960e2418680871182233c5d78353188a03b409e8b06810f04c401487d701261f6414d919708ca002c2a5830d000e237c4158b5508a22dfc1c485990b020f3c21684990a8200345e28a5f010a2ebc1a88353188a087407680ff160e28e40688bcd1c0a276c1d7822f03f2045425984bf0a9102160538e650c4900360148131000e237c04991970e2a1f643eb829b01622dfc042882b16aa003446780a7189a24e4189800b085a2cf42cc92250c490036098800711be465c0498085105600a438a87d90fae126414c8baf01ba12d46a7856d010e0c8c18680ad1272) (q (ReplayFast.packedGroup 6 0x8e467f42419ad62c1411e806500ce07f408a813d15ee1e6411f840d0d4207c473d820f0bf63d0457f423f9ad61a8411e8065046e0c641bd876306863abc0f8926303fa083c620839f160a15a457f423d846e0c641bd8f030ec60d141a180e300d2082c0fe423b80821ed41484237a4ca08c608a8a2284530e24774412d817604b450d8b08844b2c9454f8e5f2291088e43d87bf106e4f64318888522922f1c3f081dd1649086e4748bd48427074c19a420d82d207fc83f8007038215b496341ff82d217dc2fd86ed0ada02b20fcc437059907ce41480691ac217dc0cf890c83df001c62f83d883db09a44f941e9920a242416280ad0382317444841e591c635e20f0c94b02b238f46a985b9195107763898e8e839752140058175035202b20dec18d039602120c9c8430e69017e02f87d682b3252c8e3890b0612356a02fc18b00d1007602f838302b22cf403f8b3f003a2f9447388e51652101c0bec94b032e242a0acc05f07060bba00ec01d1dad054e36484fd014e508a058c1531951021e0f3808710490076006801d0161021e4a58087105215dc0f4401d80be0e0c5f28c0b003a07840ac817d037a0344594417d80fe412a0acc07f20e103460b980d1034902c602f838300fe42ec323408786120b148e3405f97ca077402f4085832605d40c681a30159017e76b8be503ce05645a980852752021c02f8f0728421e547e2837b001a252c8e382ed06120c0c6ad890b0fc2223c2d382970e1a002c47281a2810b2f940588b55127e021c76b837b03ce12a4228808482b33b5c1bd808717ca3f141878db8810f00345f28407010b2d0447688e717d5017e76b8fc5007a2f941bd81e70c9e021c042815902fa16e424681e516ae251402f84a90612067c921842883cb24447e28be5010a0dec043817d0b721234a0d40859dae021c0be8fc517ca193c1bd808503ca4ea2042ced717ca02146588ebc83cb193c0f381e506124cb40f4c94b1ab61c420f2c4ad12964cb20bec64f06f63f1401e8be503ce05646a381c7230e0b645a781e503da31dc29b81e927521b244c4932d15d60c0c4a592f302f907b67e28be506f616e42d9800b093a0c0c9d48aeb02fb0a3c1438f87265a252c0be41e98c9e00f475d853d0a6e17c43d88d5c83cb3f1401e864f06f62f940f38d47038e461c16c8b4f09ee18640058aeb093a0c0c9d4828f0a4e4cb44a5870e810f3b5c7e28be5010e348c52487a1092d077e0b9800683bb2a3c00641db9ea22f620ecc8d71ef24f7c1b9419982f607020c9c193033201a20d9c1971a35055e05393ea82632f749f7829e825f10348908ce101ce0d141a483a527a904760658391025e389a07fc907120a06cc65440f5815a511c00340bd96fa1e4c5bd40b797561f8c5d3401980322e7a011c865119a24f4961802312ad01fe0c18fcb001a24f437e807e811b1cec3a087b1153d01fe03f8b38810f3b5c31b8fc4810b3f144a284590606017a03fc8e90305017e1bd8eb51dad00e644385611119009e3218989079a002a000cb2b17ca3f1c1cc8af5011a2f947e3808716f22cac1cc8af5007202141cb8be306f617fc0138b6f0f6600f4524864f0b7e457c2d08fab00fe540c02f8b8100020ec42ff82850c0500062c08af50b7e193c01e87b30a7e17fc35983b1050a02dc0348001099e1df45bb40b783c6066438440018d762bd404280010c0d009e5f28be316560e5c1cc808716f200e47e38af5010a009c5c0862f0f12363c74291f1036a00063a88cab0f5a0004227402791a2009c17a8e22810b137c0598a491ce62dca01ccb2b07322bd40438b7917ca00e45b7808509be13a40598b72810b2cac1cc8af51f8e2f94042808d805a2dca042cb2b17ca0e640438b7900722dbc0428b7d0f0602dc72c86af124a33ac5c0408596fa1e0c57a80bd16e63034418883b17020364006403996560e6457a8fc717ca021c1bd8039010a02345b980bd931202f2046c64f007a055c00585ff01fe12d404684d1050a2dc410f811d0bbd023604680f5170102365bc8b7d0f0632c46f8808c81ff17fc2d985370a7e16847d587b1011b03d45c0882b011903d65bc8b7714f62df201ccb2b07322bd432780ff026203fc2688b77096a2cac1cc8af51f8e00f426f80f516fa021c5bc92090fc21fc401c86a1141a24349198b5881ff2df45f28b2b07322bd4327837b1f8e00f40438b790f06137c059828516e200345068b59021e2e0480c874d043a013c25a85df01763722027c64f007a14dc89485b90b6630fc91980fe809b013c02640af91a202ba0e7d1dd0c29018608a8060821f118408741cb80c650b20e4c6530dc1071632985508387194c2aa40078cea001a0e0c671000d05ee0bd8006837b1a74003417382e6001a0bcc179000d06ce34d800683531b1c00341a38d86001a0cec6c1000d06663498006832f1a4400341938d1e001a0c6c54f000d062e2a6800682eb0d04003416b8b92001a0b4c5c5000d0136026824a82cb1254196415d802a217a0a8c2e908e104fe39491e0827b1924679406196160182035c38700d5004e00985bc826304547c5412b907632d208fc01709f101761d3805c821f41340b2410b8e2a09fa082c3a50791032638b80c881ff0c7c7b540f58c9217a206ec3b309b5036649e848e818724ec3c04093a27a0032042cbe50126) (ReplayFast.packedGroup 6 0x5e08a86a1011201240338149000e005c06b87150d424b3c83c83df15f6003c59f8a631702528c5ec8bb117262c2428f82f129fa13a419684b5018e1464289812d024e16a42d58483091218240db8334829301241e140d782e2012635080490113192c36e4049800e005c09e86a1001e035c024880d20f2103c919841109a6099404485fa827b1c4ca0f40d782fe1a840e79079121a035c099c1731995005e08a83bb002d012647293d8802f012400b816900cf0f0c1164017801e012400b8efb09ae019a00bc0170d423abc03281330176094a099c049001e04361e1809b967e2e04a518ea680cf0124350800f01362cfc5c094a300ce2db204dc0490785019e1f082f080930454007801700ce0efc003834d0d420b94024890d07be48cc2ab88e5013502262f586a10e061c0437680888137531c64e8afb1702528c5ec8bb116122f3c0f2855b233a206c09e4089921a1044919907f0bde44544ff93d30a96002c22f81cc8093005c00382e5001e019c35087e1181630bc024907f0bf612d40e940498fc2531c1729071063e27fc1eb81490432043446582131e8e0d8c1cc823b11ca2e045c98049178d019e2f586a1039e077c7574017801e1a8400b809b02662bbc88f401782e2531c00780070d420c7c57780670dd6243438081cf1c9e04cc00b84b50bf60224091c3930001022648692330aae0f7c007907f0bde4f4c0e180890b024e54216813c80cf1f84458846f000e0c7c350800f00ce0f7c0e788ff246650e42ab85770bf641fc09190a30e1a07240448581272a10b4109813d073e000209ecf4703fe084a033c31f027a019c2bd85fb20fe1be209ec31f00d20ae41ed907f04a5001e2358006806b170c6f440078d42001c2eb8a29030600d461780f791da015a01ac0070d4224f401a923102e100d60038a2907be003c03f86a10bae17d400e88290af6045417840078d42001c32581150db9001e35080350c92001c4a385bf227e1c440cd82a4800f00d4324800f003a1a840038c99027e02ec07b806311ca08e207bd0a5214212d409940efa4660c8c0f991551219001e07b80350c921a84003806302d9001e472800680c7018c20780ee80c73abc03180ee800f03dc01a86490d42003c0b48a0320fe001c0e0818d0352002c0f781cf194903de01a8649001e020404dc6a102d217cc501907f027900d623586a10136083407b85c3193218f42f9803520f21c5440684d3033e01a411ec2b700831f743ef81c4806b170c2f980bb0082003c1dc823d07be135c8fa8efb1e6e1ed49878cfb006908f62e182428093012459240f7841a026c007801d0d422bec393823d20f20f7c4728b3f17022c245c98b571762530489580f703ca0d5489681f911060c1a11ec00f003a2bec393809b047a239459f8b81178e2c245ec8b57176205b4a6080e50ab6079407b843724660a746e5855702ed08f6007820d0f7e026c3508eaf121a06043f088e5298e007457d8b3f17022f1c5848b9317b22d5c5d894c101ca45942ad81e5086e0d9428190b884732cfc62c8b80841b020404dc00f0d4204fc04d820d047241e2106c00f027e083411cc1cf03dd083604d800f027e1a844848eaf03be07be1e1816c83bf05a40ef8173216a4b1c0e0409b801e026c0e781708137026c007813f0d4224244868ccb01ae05cc9c3816c81af05a40e0813d258d026e007813f0136035c0e7c1690d4248cc1068c5d1e0a42cc003409b801e04fc3508909121a026c06bcabf02da238c06b8baa827f05a43508c99033a41fc0e0409b9cda495c04d8b4515ee17545c9409ba98e03641068829054211bc3f08169003a026c06b842d1cfe07bc83f82f1047217da06bc0d701b32ce45818b5117aa03dc6e28e28813722c404d80d791c6530204dce7f1e1a11e41f88887111e245441b85ab16ae06840fc400f801e3c0c354809b0c961d5a04dc00f0136035c46883191e061aa420f893d079603642bd8577039e44fc8b8870d0d9e1b44394813f1bce3e44a1485fa81af003c20680e301ae003a0ffc1ff11ca2e020ffc48103fe120a109c8e5161107fe0e8821283cb23945c98bb109ca1ac430140d7881a07940b8409b81ae003c04d81e51e061aa4206823d11ca05b60b68b8083cb3c0c354840d02d2062c07a81e48137026c00741e582d21aa42fd81ff0af6497a0e9c8e50d1904f60038ffd038104ce4729374801f003c35086490ead003e350800e81c7239411640e191ca429a040c8e5043501ae1a283a513a1003e00790791d5e038c032811504a5003e514800e80c315cc2e0400f801e243403087e1063235aca63806b178e1c8c0f88081069101ae4728169121a01846e3823e801f0904736813d121a35ac3f08061298e038457d81e516ae2f1c5848a6317262f649ba8bd5176203dc26185691bbe07c45b6902d0176003c099806b03a61444442888f106e0cd2070c0e10c96371c2fe41e5a7860792030c6ab00c105b65ab8b0902da2ec2120c2410b8618f4121c5f31b8e2432120cc9901c6493a11fc0810bf508f631e875684731bb485a80ac846f31e4737423197020e74592413d846208fc2068d6b0d4208f4033806503fa045409e823703e239ec10782410bf6531c1cf84b50e4a2dda11bc23d00ca019c1bd823703fa045409e8041047e35ac18c917f105e01043da823b051a))))) (q (q (q (ReplayFast.packedGroup 6 0xe24a5e88310f7e1d1404b80b99dce399c28140978e2e32ec3cc8a6311e201dc04b805f0352068c59f841102e650bc00540578112015c5b780b9000e2dc45be88f116ee18d43cc81ce80af015c0b7404786320e94107804680c3235c0b5806080af02240b68056810b030c68d405780ae10d40bf8089000e23c4a63808516ba2d8c5ad8317039d021609f80848257356c0ce816b015a07040c5817300d1045e46b886910ce07640058f97077a045c6d44085a98e10ec21e8435087e10b4003808f122a04cc0428b6316be28dc0e58b5a810b001c0478085025628fc5c48b85168a23940cb809f1716322c0bc8b2d024640440d5c697038505e618f840d025e2984757412b810a023c0e6831f0b62356c0e988e51b22027e43488670356027a042c12b168a239418f85b100ee02140bd81a913fe002a095c08f039a074c5d391f111ca0a740cc812b02f1074e47881cf91ca00520e6cb4d169228cc0e5c4c523e2453c0e4c29d06be124a099c00717062e645ca94af0efe23940998b9b00ee21a443381ab8352002a0bcc717193a2efc5c584c51b2a453c1af4133972a2d745a38b9b11aa0c7c38b81991d2a492c26f80ed133e0dca02bc08900ae02e60b6816e80af02e402b88e7123605e45b14057811205fc05c81ab298e001c0e488e7123623940998056839323c404788e711ca1a5c02b8197002a28fc5c2898d1376070c0c091fb18160e4c68d8b2c8387124c19a87f5037b015444640158d2e131487c8d951bde453c34587f5002a07b2099c6af026506ae00394af123605e647286af00ed027e4348867001605e404f818b0f8a48e205cc0890172064e09f816e831b21fc6ca411186be03462d68335111d02e6003808902fe063441d8831298e034405c8bbf0e2e23940cc9480817302240bf94c7000e0634068883b106202e4088816f91ce015a088c8e5011e05bc0cc8717171502e60688007011e210c420883b10620afc4b3811103260e741cf8393006e02e4262880f0a3902e65c58b13165a4a7c94a81c70171064e04781ab053a023c69b91fb06be36540e14111800e064c1ce839f11ca0c7c0cb81990e2e2c0474f81111639064e14e808f032606ae0de8b84832734dc47291fb03320d7c38b8d951715034600388f101a206ac0c9948083573ba40db93b48327023c4218841032606ac0e1c8e716b506ae11484c5138a06f424888e523f61a5c34540d1907620c40d58bbf174e2d3438b88e51976065c02f84110baa034457f41ab811e20ec41881ab02de2e140db8b4482df23940d388f1098a070c69b85db0d2e37bc0b78d94838723c45238ba90e2e32ec03b805f0346060420881730016025c14d8bdd166106de35d8ee48357023c421884103260a740db8a3f168a0e248fd8697035506de0db837b003a103418d8345017637520dbc29d036e06f6262829d148e453c1af8720836f34dc8fd835f1b2906360c694af106220ec5cd8717168e23940cc41ab86be06849108c1080bf302c02f4199863e01dc0d481a300160a6c22e8d56831b063409f94ae831b20ec5cd8831172a2394a5781970e2e01dc0d481a30baa002c57c829b02c2471461780d183c603420bfd47b000e02240b68b8f173e18d452d88f1298e2f0c26288e521f21a5c6f790fd02df453c15783fe82db23940a4c715101a06f40cb812d0396062c919413f91ca04f60ce8133832e05ac05681c1031605cc9198eae811302240b8412d832e243208ac6b501e306ac70340ef82ea32f2056c19d032e05ac0564089811203c45ea88e501dd03c604488e901df067403bc19700ed03560b7812e81130354044800701de2cfc5c094a317aa23a40478bd517b22e4c3cc811527b22ec45d18a6311e203c40868b5681e31e6406d8423025a422ca8780f103420ffc4cc8e1f03a904b641c87c104ee0afc24f899d12ce37f40ea80f1098247f476894a8822b2ec45c984e50b52144c25a822281df03bc07487990cbd03be47280ef01121c4c003808f01aa23c40cb8e4f11c639b40918a57171a2f445ce8bab01b6045448683df24660cac2ab81f10e821cf425a87a509222c7c6c583fe822b001c5ce80db23e2048c0cb88f50fc2332c47f810d02e637145a880d92476108c8f581e3280606942608de0821b05d409e40d5811203545ea88e9018f103406340efa84a238c84f40d7826606ca06ac40d01122394063c1b31046332c0b9875e8187356c6f182111641022600388f10112531c42e8123299e23944718e6d196e2f045c68bd1173a404404b4089800e022433c8197264e23940b3409b81ce4532044c007298e0884206890d0fc21c840b388e3171a35fc5ce407782ea0662030c321194501262189100802f0fc41af400f91a64faa003c00f0d42001c00b80c31452043c2fa85d7013a3bec0348829033e04542fd873106422b8a00bc46b002e326406a801719321a8431e85c30be6001c66d88d7001e41fc851804919be134c03083210e12328c4c4817108ba1cca024c00f000e005c64c863d0b86336c8518049027e02ec00788e50135019e000839f1f31012664c907f0d4218f42e185f319b6235c18f804901d6018426b870900ca262488a8a6508ba27fc2428718802f045400b4063875a01da00bc00f002e01243248a0301760432024c6a10c92280c66f80d50be61334031907f01dd) (ReplayFast.packedGroup 6 0x5cc652400f8112001c02b8b8117462e4c31a8015006e025c21680450186003c04190c5157e1eec46b802d1612011c0bf408387be1c544068ba3081a2cfc3318b0901060d7439d81f10f762b4c0168b568107191438a93c90fae52149f8897313121684311400f801e2afc190852c801f001c5d18b930c6a030c4068161081a262459f866316121914053800e808b00dc04480150e2a203402b8bd917262e0425a835d0e7607c405081f10e2a12d439d8b810f4a08c459282fb008a144411280830a59025e01b8089002a001c02b8ba317b22e4c31a8097018603145b688ed0e2a2034003819702d602b40ce80ab03824f240ca8d98818b2e040038ba30c6a030c1ef8fe7164a298c0a48179081a2f5c59f94a30cc612042418b0905f200b41348b57133a3a249e240c39d4a41e204bc0370112005438a880d00ae2f645c98b81096a0d7439d81f1012e02863dd820f0fde2cfc6ad80a71b6a41e45b683df01d629145ab4097896a0d740f8800717461304406871b0f322e0453187bf11e2030c0ee8b6d04622c9417d8fe7008a061c1f185110f3a223a01bc015000e015c5d18bd9172618d43cc8b8114c602245d880c5179e29fc74284e9036a18a404b80db0d8a3a448a785130a32028409386790b5241e419a83df01de258c4cb803703aa0e7424440ef92f60a7421b810081b7025c216800700ae2e8c5d88b9317b2022400a80c5179e3a140768715101a298c25a84b706ba1cec3dd827d04ce0dbc55f8b570a16052204bc0571762001c5ec8b930f32022400a80c5179e1c544068097279222843eb409780ae2ec40038ba317b22e4c3cc8089002a03145e784e90c523a1453f81b50e2a203431a8b8114c60d7439d81f10f76083c3f78b3f2946356c06d8db520f22db41ef8149012e1202062cbb1000e2e8c5c986350f322e043df8745018a037c08b90c516da2afc3d2843104622c9417d81031d22453c33c907907be122409080ef03ca0a7416b8503132e05742e781d481df001c86287a5164a2db453188f101de0ffc7fc8b3e824316ac2b3888e81df235438a80ee8207045c5b680c50e2a20345c084b502060d740cb81f1216236d40c58a93167d045e5d8800717462e4c06280df101a18d43cc8b8114c605245eb81031d22453c33c90791a360f7c59f94a322b6079419a848903aa265c4cc829d05aa057419541039762001c5d18b9301be1d1440686350f322e043df84b506ba07740f88231164a079417d8257008a0b442888503111903165d8800717462e0406290c516da1e945928fe71fbe0f7c0908b3e818b2ec4003880d17462e4c31a8b8114c605245eb80c31d22453c33c90791a360f7ca5184830902079408a833481871c544068007174618d45c084b506ba07740f88231164a0bec7f3804507be144483c80c3044902ae0cb80ad03162a4a021c77f09d2205a00ac05700862db40038bc717462f645c988f10029025e0f28334802b23b43cc8635002901ae1c48e670846140a021c00700ae059c5e38ba317b22e4c31a8089008606343a28717025610b403588d3027a20b404b831f0156045c59f8d570cc60a6c05385871611025e0038ba30f3218d48a78dd50bfe2e045318b5707da0e2421b8439167e151c33180c512f625f40818def06aa07ac100823480d704ac021800702ce2f1c5d18b930c6a1e645c08a6317621b1487c914f01be02ec33c8097105a04bc5ab806b167e528c072915b03ca09a419a899d1bde07541948488825f10dc0f281c88257001c0b38bc7172604bc095418d978e2f645c986350f322f3c346874b0bce1fd43f98def09c607c40f58dd50176004c8168b3e825f001c5d186350e2e234c09e882d025e02ac59f8663161237bc0169152825f001c5d187990c6a453c6ea85ff1702298c5ab838911120fb459f93c50a8e198c4bd81031bde0ca4103412b80860efc0038167178e2e8c5c986351702298c4788bb10d8a43e48a7877f017619e45e78097105a04ac5ab806b167e528c072915b04d226746f78329090604540ea412b8c6a20b43cc838903ca3b9c19a849309021fd41ac83291bdd025e04f80968087001c0b38bc717462e4c31a8b8114c61efca5e8043085a0b5409980a702561a343fa87f3102e137c0bc81a103f22d5c18f872f161204bc0bfc663167d05e631a914e825720c40038ba30c6a1e645c08a630f7e1d1438b812b015621440cc8b3f141220b406d854682670b545d18a631762453c06f8503053a0d7c90440439726001c5d18bc7297a059c31a8799170204cc0bc817f179e1a3441f87f50fe621fc43e88170a3a137c053872f16120e7c0c3848703a2010a0bfc007174618d45c08dd501562cfca51818d1bde0ca42404179800e059c5e38ba317262ec40bc8b93178e001c5d190f90cf218d40b386c501761e648a78bb1026652f44188b8114c61efc3a28097105a05fc03882f300d62cfca5180e522b606fc243406b863e103468d806b205905fe4288503141628242ad86b51302151ca474133800e2e8c5e394bd077e2e0453188f116ae0e24099812b179e1a3445387f310fe205c24081870e923e541ac412b97022d5c1c48831000e2e8c31a879914c61efc3a2871711a632ec1f6812b167e20b406d85471cce28244284133978e2e8c31a8bb1229e04cc0bccbcf0d1a13a443e8eb28267)) (q (ReplayFast.packedGroup 6 0x1a5c29d81a102ee26ac47782330d6a18b400d8e07161202ec076864f075a385204cc2f305fe0fc40194075903647ec0124069800e2f643c78ba30c562e04531800f0a0e005446a8069105a01d40e185810d62148c0a091050fc203b42c181612292002c592845f1e4101d60d3806d026a4e3a014c007001e00640028b8117b22f1c015878f17622e8c3158a630a0e01d45e786410e964df452a8e13191612bc02686970846129424f853b005101d61df800717b21e3c5d1862b1702298c00785070e2e0054773882d00d2070c3588523028244143f0835f01fa16242758045131e0bf459f816303f6006c706865880d3005438b80071746060433f8c0b17be01140668b3e80570efc3c78bb1174618ac53187bf0a0e23c4344806916ae01d45e7883f01322cfc0158077105a2c9417d806d053a206c8fd8056813320fc3c78bb1174618ac3448a6301ca14ec34b802502ee23bc35a806d1c0e21fc07d83f880ef103403994a080eb20c41df878f0c56298c3df88f10e8a1c5c00a8e75105a2c9417d806d0a060b54169901f23f63f9c6d0820106b101b606f8115090d01a63c7862b14c601a45e7883f0d2e108c14e8057030214ec8fd8c0b167e10b468d831b0b62356a034c7bf0e8a02e400a4067a4ca25d45f6404fa3f60d7c6ec84a2800b00140b740478fea00ce01c81bc804b0b5c14e81a106be131c7674005877e006400388f1000a28ec5b88b7d16ee2dcc142878f11ca00540158b7900022cac3bd814d0a761a5c0fd83ff0a85001600c87bf11e2011c012806d006600145278ba7166a18ac09188e5137600545f08bbf0a763e2424980170f3a0fbc73440178aca304a002c03300da00940238019001e141c3c7804f148e2cc409188e5202200545d4874b25fe001403a8c070b16160c1af91a512364524446897d08f223e2002d2ff0f1e1d2c00b8071087e246c0d881b5035e38a491b848707f20bec1af897d13aa08cc00284f2802f4bfc00b884d05961af44fb835e802f1e3c00b83a32349013e3c7800f0a0e001c3158d3711ca26ec00a869700d20dec0338e9f003a3f1c3a58f891e26137c0e1821d229e12d40274069802a065c003878f1a6e18ac007850711e201dc59b8f89038606048fd914f181610b473f84b5063e16c403480978b7202460c5857e80ef18ac3c780e5202206e40e183ff13161ae40a08e1f186a4694080406d804a011c00c800f0a0e001c5218aa317322e540198b2f0246039447289bb002a2e6c97f8f8926fa105400b843d05e6223401c82de802f0a7404887ad00b6005c4414025808e0064007883b006601dc012806d177d0096420883b0a0e23c43c788e51226245400a8ba914a6411c74f862b23f603948828697004a06e425f920680ef001c5cd806d91ca0052023c0190f7e001c4788a5b173e2f0c5d680331676048c472801517c201b2019c01911ca00ae206831b032e3abc0b9807727de2fe40d1800a803305c40078507000e00ac2ff801917aa2e8c5ec8bc70f1e1f8c0198b3f22324dd459284c701363d445e788850e96301c04b403380322e0401585ff001e141c0038327008e2f3c5ec8f5117aa2f1c3f1878f18224dd432081eb009a4abc3a58c07040a269c2584019801e00ac3218007013200cc04f80bd0032410409180e911c62f045e48a7b0b9a137c5a880a101662c0a050c6390239027e003800f0056026401986430a0e03a404f8249284a2f842ff8f6f11c62dec5e08bc91672048c60892ff03f60b2c3908a7b180e173425f84f3046626c44ee40338c8613ec04d8b1b013e02f400c90411f8e03a44718bc1163e0bec10089bd04be087401980a1106245242d38f410a6d02863b88a310212228c197409f91c62f0408c8b38813713ec32183150d9a262431092cb064652dca2982e323ee0f7204cc0990fc223940d94099800e003c0158047284a2f8407485ff0a0e001c4718b9d17822f24390888514f6301c2638097896216b44ec89e8808f103418d8047012e40b41a1809b0276297204bc04708de0b0c03485b90af630a43d5821480bf0c6c06a40479a361bac37383148057003c00388f1008e00ac04b805f17aa2f643f18bc6812f02dc5d6405f808e23c4003800f00564104091801901d24dc4698862b0fc223c43fa87f3027223940cb83ff1b360592015c05f14c62e045ea8ba317b22f1c5d88b3f29464dd460884c700962f7c47490110055022606f91fa80bf495473680e90a0e4dc43c780891ede18ac443888513760bcc8fe805e81131e3c69b9325208a18ac09180e511ca1a5c29d87230e42020e1ff835680bf148c3714047808e346c0d98679000e23945ea8ba317b22f1c5d8856903e214048164047800e01f43f0840d0636003c0238b8117aa2e8c5ec8bc7176218ac3c7856903e240b41a18721013605140a58147096a0ecc5928ed10b4e1c2429b86af1911011e73680070fc2103418d804700be10b421d912127aa0d0c1ca8f0d1b8a2d3404c8b0c80fb103418d8d5b1fea034c04d405f8fc2001c074804716361d1c69b805f0c56238c4c68bc1163e0e7476891fb23fa02fa02fd32517323c3c58a405793ca0442023c40d0636001c023809b205a04c4472817a808f0c6c0699396808b0c6c2068d1b00fa028a01bc01307fe177200ac717032e01dc04f81a9034632ec02f800b0822) (q (ReplayFast.packedGroup 6 0x20343df871b001e141c00388f1029201140028011179e2e045d18bd917622d5c59f87830c56404421189db18fe0a744f28a01003220c42498017100616b415540198e2a203465d87d91ab60234a3890788023000c0b68000800b000438a880d008a003c3d185292066133c91988af06462a7c05140039cda05c40008007000a298c5ea8ba317b22ec45ab862b00063d445e787831c9a1d346458849095e23a45ab80c7093e36fc59f4003800e00145d18bb10c562f544748001001e1e8c0038ba311ea065c00880c7199623fc59f800302e6078c0d280bb065e3f842ef4005800e0014a12901b01d21e0c92a93a71a6e4df435c88e3122e11a45a8400591ca0004389800f0f4623d400388f1032e00140088ccb11fe06040b988e31c9e295c5ce8bab1b8a18ac91d80d903c6069405d8bdf0bbe158c1ff4011825a51c42944005881a339c06b875e8003003c00c80050c8600440158b810002239401440018002499426c8975004d00ae008800500320e741cf802b006208c40168b08806304fc4738b0f005a2bca015c01107120064002800f16ae0074033802798162394055401180222e0400c800511ce04fc5ac401b82d6067430d40118036003c002802700222db432188ed0053235c0b5819d2695009e008801b16da003c00c80050052190c5ab8ddf1dde03b410e802b004e2f3c3a584df0c4623b40ce402798c2009c43489888057003c00c80050052001c008801b16da2d5c777821d1bbe2afc5e38ba314c600ac28388311cce009c5e7822f107a23b40cb816b033a07040ad87c905464824391803106b6081c07c83e500f100c616b805713460fac76f402789f628d200dc16f0023003c00c80050052001c015813d0036298c5d18bc700762f3c02380110e96137c0138b3f01662c2431c80a11c3e01244168c07110a221c33f91e708f202fa008cbcf178e2e8c531813d077e00a428388f1107a20fc0138b3f01ca404402b8011164a0bec1c78d87035a032c0184011849200b4584863903a2032c09b882d002101260508e1f0cfe0fe2023c01b178e00ec5e78019000a001c5d18a63001e00a401586430a0e2d5c52a80470c821d2c7128e13009a137c5928049167e4044027803300ae0bb40d3843906a6030407680f90dfe047c1fc800b0e4a1f8414d81f1058e356c486404f8e96384c60384ed0fc21fcc009832f065a1c7c1ef86130bc101260038ba306361034039902d068602ec1d98b0901ce18e467093ef1bc611cc5f78eae808f006c5e3800f003200140148007005600ec5e78b5714aa2e8c5318507107a011c02b843906b6081c9738353090e0aa411780f910fe047c9044047800e2e8c32181812022302c59f80451a36103404980a7117e356c373861f0532055c63a8bdc8077006c5e380071746003c00c8005005200ac27d871700de026c59f8b25040226f410e8a31106203246fb8e1d01422c22013c8d700be117c22e802680572f6400d816e8053190c3bc8be109f61c5c0a981128037001409f8018800b00640078007000a2e045d18bd9178e2ec4315878f00360deca518231073e0e245848b570c9e018c01e805d0d4a16e440986db096a012200dc01b000a001c5e38bd90f1e2ec45d1862b1702006400788f1005200ac29181410fea1fcc0768037008e4524592803b19162f3a023c5830b0a441201dcb8100c64a5458480a1167d00de5b6862b1702298c55f8b5723f6362407e81a1037226644c188ed1d120ffc6e180cf17bd00ae00c8005178e006c0148b6d000e2f643c78bb1174618ac5c08a63001e141c478802b0076069c038843323f6011c592804f179e19049be88a700b62cfc1f088ed11061a5c01b405b869a0e9436d84b5098e06844d5823311da016c0cb87e1012e2a4a027c8d50269011e3c78f0f05f6011a01dc78f0c56298c28381ab07d6453c8fd8069167e12d4216843105f60afc5928967253e00ec5e790430e962c2426f864f00ba00f4515402b8f1e18ac5c08a63157e2d5c8fd8423035500a65b6800717b21e3c5d88ba30c562e0453187bf001e141c344802900562f3c41f804f164a0bec03480570866121c0d780f080d30f94244818503122f7a02bc29d004a014c02b404f96da00ac5e7878f17622e8c3158a6311e2013c21991fb114e01a459f83e111da1a5c1ff816480d31e3c31588f1074a1b6c26388ed032e0ffc3e48bdf0e4602ec0f893f2809f09240158bcf107e1e3c5d88ba30c561a2453187bf0a0e14c415f829d12ce013c01d8133096a131c02b818107d6410c6058b3f1612193c02e803d0d4a16e4024c57f0a6e152c282402b8f1e2ec45d1862b0d1220c453187bf11e21d1438b8e75164a0bec015850310a210cc0d68a0b141247ec28d835f024900ae3c78bb1174618ac5558b3f06320bec531843105a60b3c024901f23f6121c6d083df03e207d41a18349074e02ec58486c517be04a425f84c7023e0ffc0af80a4805318ac5c08a63157e2d5c8fd806b0846399c4538024803700145c080190036528c118839f07120c6c2068b0916ae528419d820b1ab5006e1df8005000e2f1c5ec878f17622e8c3158b8114c600643df800f0a0e00ac0148b5700d22f3c3208c8b009a006c59282fb044e00cc044807480371e3c5d88ba30c5601346458b57077e298c28388f1049201dc59f809900ea) (ReplayFast.packedGroup 6 0x4dc400a9480801f003c013878f0006326c0028e4f000211dc47888e311ce05bc0a6801f2681009e471800f17a10016001800b000211dc478801d000a19e40cb8d5b0542009c5318ba317622f1c59f8bdf0922033426381650412270c47683fc804f00144728196800b00040458027000600740058001129623c40028a6317462f545d88bc7167e1f8c3c793751822376c6de88e9005314ec0414005a6e23e8400e800502e21e3c000847711e20efc203890b0fc2238c5ce8bab167206dc34b814d0a761c840fd8203097e1292013cbd911c62f44472801528f5003e00a816e80070004045800b001e000c0b84023874206ea001c0010116252c03e8002801f08ac000400b800e00044a586a11a2e359c07040078002252c3508d171ace05a407f8a8f21a20b148888ca901ea0642000c001127a001c47a80f70305001e0008007013a043c0b840078002060c007800b0c4e000449e8023001600040c180070031008e46786cb014e08da00ccf390c5648aa005c0010306002c007cd0b01ed002e0b88001004649a4216893d1cba1b2c00c800b00fe048c0c18007001e1b7c5f085810b42327479c801311d22f445a88bc1179203941a98a55004a03b407986230c8a2c0a011c0190016000403f8183000e23645f08c9d1e72004c4748bd116a22f045d58bc900863b9c52a8c7f00ae2dea00cc001002f008c2228170801f24ec340400b800224f489e800102e200261e5893d081a0c6c4848d5b05723fd40548bdc800b329c5174003881a241a000c00f0002001c0048d6b003200145e38b8117462cfc00b862b0c72000c5d88b0916da00b40054017801200140008019178e00bc6b58b3f2946001c5d18b8114c6201c3df894710f623c40018b6d07d602540138017082d009e39187210a2e012c33c90948033201c4a38019032e2412009c67f2315004633c8d5b1bc6176c15084bf0025003e000800f0022009c826822c803335ac4038947209a1c5464680191df60102013c001001e23940084019928e01ec2f187748023251c0cb816b033a07a2007c001128e00244038d6b001e413438a8c8d120a3bec6ad823d032d003e00080091ad6007400388f100062afc0b78b8117462f1c5d88b57167e48ec9e2802f0c561a5c01b400b95562c92004c00302e100160b78003a09a00060018001000a002c00480e300c1002e00280030002003c55f8009001600440b78b57179e502c59240118032001400780010006002438a880d0c86001c3d88011206622e41ef8efb120239ec0f895050336009c9af814f148a412a013c03d0e550066007800100060014004800b02161ec40b78c2480171c54406864320f61e8c27d88d30236219c819801b099e0714858400982e200160018001001e00244068715000a011400c8f9d001634ac0a1400b809e002c83c81551ab5002e38a9233099e2aca004c003001e190c00480810051002600780030c8600040048027003a002c26c4027801200ac01394b8805700240018001001e1ec40138bd917aa2f3c0ed87830e96137c4748643032e05ac0ce80ad0036070445f81732856133ca8240279cda03a4004800f0006190c80d85cd1f4100464868f150e790026007800300120002005c31b081a001c3d880dd041e39e40738ce117ba4fbc3328cef143e4334005828b038e188c292914d0e8500263d184fb0e26234c04d8c148007003c0008003004e00440b8802b00621c54406837b001207f402c8065099e19a4985836f02a2093a015d4a302463a1a004c7b11a4a083c886819f1ec2332c0044027802200040078027101a1c5402780451f8d009e00880030002009c0918e4e804f0dec206802b007e07f2008c0030002003c2838007004e298c5c08ba317b22ec4315804716da01240188bcf0f06004463f804d164a0bec01d806900da515c8a48039006636742d68431103d013638a87b1020a40cc59f81f11b6500ee41f862b18fe1e0c17d806900da0a744cb89e50076014c1f180d109120abc0ea825f0ffe04a43a4821e807705dc02680170f0d00464068b6d0c56298c4788197025a00441ef8f03167e404419581f120660d743d884b5164a176c7fc83ff002e47f43c34031807600c2024c171008f001c0138ba3176218ac5ec8b810006000438d800f0a0e23c402380490f7e20340028085179e006459f878318fe20c40278b2505f631548a480390b5a279c4f08d8b1005013e38a880d0f623c7c457404997462ec410d80478c562f645318507029204345ea81db179e1e0c7268c1d1916543c02382f305f62c940158b3f0a76013412287e10fce04b419a83df01be01244f58e06809b47f402a4049964a298c300849f036206bc91b848307820f7c1978e27025a02ec5848ccb0c9e078c19b40478c5600e444680330b5a47ec4f280df05a20a72013c02702dd00ee38a880d0f4623542949033099e42c4a3e81c480630c840ba8d4c804f00040b6816f1cda2394013402b881a4432013c0010006009c074871b11e20434a1288e314ae2eac5e4862b13761e0c7c4802b1c9e404424987e1002e04b43ce83df1cd100ae2068085221a213a013c0071edd000e000800f0006007493280dd09b100462dc84cf0121000e000800f000600440138b8116ae00ac3d187b1184900ae5b6810b2066451c59f402782de004600080030e2a)))) (q (q (ReplayFast.packedGroup 4 0x1635080011296434405889048007000454780010116000c5e38bd5000a00044a5800f004a2cfa001c00326e1003e011800080070014001800b01d21e3c0078f6f00223274a12878f11ae00044718b391792239c3a68b67043a112c18f94331ada228c5818b1f0bba0cc479d4011801e3dbc47188e5033a05ac44c8c03114637545c64005801623c40088a6317462f645e38bd50f1e1f8c002801d167e4dd46ed8c111b7a012c19688e90bba063c1ff4011a6e205bc005801517c2003c7b78697284a00044a58e8111c62f245a88e130022345a00ac01526e1007e5ce8b2f03ae4ca200ac16f00163dbc00188e50002101c0ce816b02fa238c60187e11b2a2e32001c0010116000c5f0800b0002252c478801517462ec45e38bcf17aa001459f801f004b2f6400088eb231a2db459283a91d61007e59f8bc717b22f543f18a63003a23a49ba8ddb18221dec014400591d2001200ac003002a03a49b880011296000447388e317922d9c789844b150e0c7c758821d042e0eaca7640158006002c00781071c9e4dc400e8fa117c232747b788e317922eac29d877b1f1229540db8024801f2394002c001032e08aa001c00100060014007808b17b22f1c59f800117aa23ac8c68b6d003e2c92007c8e50002252c002800f06f63ac40b7400f801e) (ReplayFast.packedGroup 3 0x1c592862b176200040288b3f178e2f648c68bd4800f00040f0808b010d00160008a8f0002022c00180070c4e001400788d70029003e001800112964fb41d58eb127f218ac9da40058036064c00f8be1284a4e64001862700020014007840702dd0016001800500223dbc31c8e9a800b000c313801b0b86001200dc0010116006a00fc01f0047022c000401f8006006c4698627002b239400a401d803e2e6200dc003000e023c9f688e5270e000420381e71296065c0be858d1aa620a42d9844d03ed001e4728006802b00044a58197015a067400d87070ad6424a008c6270002101c0eb863922f6003e000808702b1)) (q (ReplayFast.packedGroup 2 0xd43658e5d08b6002c6b18e010c4e165c2d786231d7a473a005c0030046000403f81830016003c00988e917822d445d58bc9105a31fc773877b14aa500a007c01d0cb5002e01180011e9211440b840078006000436c802102e1001600b800380022a3c000808b000a000c313800b174618e458486351726) (q (ReplayFast.packedGroup 1 0x24fc0038005001602bc0b8400b8002000c69980078006060c0118e570002000c05a80230306003c00380190015003e0018023000202d449f8f49119e) (ReplayFast.packedGroup 0 0x6800100462362000c0030306000400480f68003000454780030002))))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok2176902 : (runProg 6 (evenMask 217) (s2176902,get4 s2176902 0) p2176902).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit123444.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H3_R1_H4_R1_H4_R1_H4_R1_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H1_R1.H3 := by
  intro z inj adj a b c d e len hb hc hd sh he
  have ord : Good z := ⟨inj,adj⟩
  have witness := physicalSet len ord sh hb hc hd he
  have cut := (bridgeSet z a b c d e len ord sh hb hc hd he).2
  have m := witness.model cut
  let f := assign z
  dsimp only
  have Z1 := (m.pinC 0 0 (by decide))
  have Z2 := (m.pinC 0 1 (by decide))
  have Z15 := (m.upC 0 0 [8, 16] (by decide))
  have Z16 := (m.upC 0 0 [8, 32] (by decide))
  have Z17 := (m.upC 0 0 [16, 32] (by decide))
  have Z18 := (m.lowC 0 0 [1, 2, 4, 8, 16, 32] (by decide))
  have Z21 := (m.upC 0 1 [1, 8] (by decide))
  have Z25 := (m.upC 0 1 [2, 8] (by decide))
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
  have Z255 := (m.upC 5 0 [7, 13] (by decide))
  have Z256 := (m.upC 5 0 [7, 21] (by decide))
  have Z257 := (m.upC 5 0 [7, 37] (by decide))
  have Z258 := (m.upC 5 0 [1, 13] (by decide))
  have Z259 := (m.upC 5 0 [1, 21] (by decide))
  have Z261 := (m.upC 5 0 [13, 21] (by decide))
  have Z262 := (m.upC 5 0 [13, 37] (by decide))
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
  have Z296 := (m.upC 6 0 [14, 38] (by decide))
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
  have Z425 := (m.upC 9 0 [8, 11, 41] (by decide))
  have Z427 := (m.upC 9 0 [8, 13, 25] (by decide))
  have Z428 := (m.upC 9 0 [8, 13, 41] (by decide))
  have Z431 := (m.upC 9 0 [8, 25, 41] (by decide))
  have Z433 := (m.upC 9 0 [11, 13, 25] (by decide))
  have Z434 := (m.upC 9 0 [11, 13, 41] (by decide))
  have Z437 := (m.upC 9 0 [11, 25, 41] (by decide))
  have Z440 := (m.upC 9 0 [13, 25, 41] (by decide))
  have Z442 := (m.lowC 9 0 [8, 11, 13, 1, 25] (by decide))
  have Z448 := (m.upC 9 1 [8, 11, 13] (by decide))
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
  have Z486 := (m.upC 10 0 [8, 14, 26] (by decide))
  have Z487 := (m.upC 10 0 [8, 14, 42] (by decide))
  have Z490 := (m.upC 10 0 [8, 26, 42] (by decide))
  have Z493 := (m.upC 10 0 [14, 26, 42] (by decide))
  have Z495 := (m.lowC 10 0 [11, 8, 14, 2, 26] (by decide))
  have Z496 := (m.lowC 10 0 [11, 8, 14, 2, 42] (by decide))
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
  have Z524 := (m.lowC 10 1 [11, 8, 2, 26, 42] (by decide))
  have Z525 := (m.lowC 10 1 [11, 14, 2, 26, 42] (by decide))
  have Z526 := (m.lowC 10 1 [8, 14, 2, 26, 42] (by decide))
  have Z527 := (m.sepC 11 (by decide))
  have Z528 := (m.upC 11 0 [10, 9, 15] (by decide))
  have Z529 := (m.upC 11 0 [10, 9, 3] (by decide))
  have Z532 := (m.upC 11 0 [10, 15, 3] (by decide))
  have Z534 := (m.upC 11 0 [10, 15, 43] (by decide))
  have Z538 := (m.upC 11 0 [9, 15, 3] (by decide))
  have Z540 := (m.upC 11 0 [9, 15, 43] (by decide))
  have Z550 := (m.lowC 11 0 [10, 9, 15, 27, 43] (by decide))
  have Z551 := (m.lowC 11 0 [10, 9, 3, 27, 43] (by decide))
  have Z552 := (m.lowC 11 0 [10, 15, 3, 27, 43] (by decide))
  have Z553 := (m.lowC 11 0 [9, 15, 3, 27, 43] (by decide))
  have Z554 := (m.upC 11 1 [10, 9, 15] (by decide))
  have Z556 := (m.upC 11 1 [10, 9, 27] (by decide))
  have Z559 := (m.upC 11 1 [10, 15, 27] (by decide))
  have Z561 := (m.upC 11 1 [10, 3, 27] (by decide))
  have Z563 := (m.upC 11 1 [10, 27, 43] (by decide))
  have Z564 := (m.upC 11 1 [9, 15, 3] (by decide))
  have Z565 := (m.upC 11 1 [9, 15, 27] (by decide))
  have Z567 := (m.upC 11 1 [9, 3, 27] (by decide))
  have Z568 := (m.upC 11 1 [9, 3, 43] (by decide))
  have Z569 := (m.upC 11 1 [9, 27, 43] (by decide))
  have Z572 := (m.upC 11 1 [15, 27, 43] (by decide))
  have Z574 := (m.lowC 11 1 [10, 9, 15, 3, 27] (by decide))
  have Z575 := (m.lowC 11 1 [10, 9, 15, 3, 43] (by decide))
  have Z576 := (m.lowC 11 1 [10, 9, 15, 27, 43] (by decide))
  have Z577 := (m.lowC 11 1 [10, 9, 3, 27, 43] (by decide))
  have Z578 := (m.lowC 11 1 [10, 15, 3, 27, 43] (by decide))
  have Z579 := (m.lowC 11 1 [9, 15, 3, 27, 43] (by decide))
  have Z580 := (m.sepC 12 (by decide))
  have Z587 := (m.upC 12 0 [13, 8, 44] (by decide))
  have Z590 := (m.upC 12 0 [13, 28, 44] (by decide))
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
  have Z633 := (m.sepC 13 (by decide))
  have Z641 := (m.upC 13 0 [12, 5, 29] (by decide))
  have Z644 := (m.upC 13 0 [15, 9, 5] (by decide))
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
  have Z686 := (m.sepC 14 (by decide))
  have Z688 := (m.upC 14 0 [15, 12, 6] (by decide))
  have Z691 := (m.upC 14 0 [15, 10, 6] (by decide))
  have Z694 := (m.upC 14 0 [15, 6, 30] (by decide))
  have Z695 := (m.upC 14 0 [15, 6, 46] (by decide))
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
  have Z751 := (m.upC 15 0 [13, 11, 31] (by decide))
  have Z761 := (m.lowC 15 0 [14, 13, 11, 7, 47] (by decide))
  have Z763 := (m.lowC 15 0 [14, 13, 7, 31, 47] (by decide))
  have Z769 := (m.upC 15 1 [14, 13, 47] (by decide))
  have Z771 := (m.upC 15 1 [14, 11, 31] (by decide))
  have Z772 := (m.upC 15 1 [14, 11, 47] (by decide))
  have Z775 := (m.upC 15 1 [14, 31, 47] (by decide))
  have Z777 := (m.upC 15 1 [13, 11, 31] (by decide))
  have Z778 := (m.upC 15 1 [13, 11, 47] (by decide))
  have Z781 := (m.upC 15 1 [13, 31, 47] (by decide))
  have Z784 := (m.upC 15 1 [11, 31, 47] (by decide))
  have Z786 := (m.lowC 15 1 [14, 13, 11, 7, 31] (by decide))
  have Z795 := (m.upC 16 0 [17, 18, 0] (by decide))
  have Z798 := (m.upC 16 0 [17, 20, 0] (by decide))
  have Z814 := (m.lowC 16 0 [17, 18, 20, 24, 48] (by decide))
  have Z845 := (m.sepC 17 (by decide))
  have Z847 := (m.upC 17 0 [16, 19, 25] (by decide))
  have Z849 := (m.upC 17 0 [16, 19, 49] (by decide))
  have Z850 := (m.upC 17 0 [16, 21, 25] (by decide))
  have Z852 := (m.upC 17 0 [16, 21, 49] (by decide))
  have Z854 := (m.upC 17 0 [16, 25, 49] (by decide))
  have Z856 := (m.upC 17 0 [19, 21, 25] (by decide))
  have Z858 := (m.upC 17 0 [19, 21, 49] (by decide))
  have Z860 := (m.upC 17 0 [19, 25, 49] (by decide))
  have Z863 := (m.upC 17 0 [21, 25, 49] (by decide))
  have Z866 := (m.lowC 17 0 [16, 19, 21, 25, 1] (by decide))
  have Z868 := (m.lowC 17 0 [16, 19, 21, 1, 49] (by decide))
  have Z870 := (m.lowC 17 0 [16, 21, 25, 1, 49] (by decide))
  have Z882 := (m.upC 17 1 [19, 21, 25] (by decide))
  have Z884 := (m.upC 17 1 [19, 21, 49] (by decide))
  have Z886 := (m.upC 17 1 [19, 25, 49] (by decide))
  have Z889 := (m.upC 17 1 [21, 25, 49] (by decide))
  have Z892 := (m.lowC 17 1 [16, 19, 21, 25, 1] (by decide))
  have Z894 := (m.lowC 17 1 [16, 19, 21, 1, 49] (by decide))
  have Z895 := (m.lowC 17 1 [16, 19, 25, 1, 49] (by decide))
  have Z896 := (m.lowC 17 1 [16, 21, 25, 1, 49] (by decide))
  have Z897 := (m.lowC 17 1 [19, 21, 25, 1, 49] (by decide))
  have Z898 := (m.sepC 18 (by decide))
  have Z899 := (m.upC 18 0 [19, 16, 22] (by decide))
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
  have Z929 := (m.upC 18 1 [19, 22, 26] (by decide))
  have Z931 := (m.upC 18 1 [19, 22, 50] (by decide))
  have Z933 := (m.upC 18 1 [19, 26, 50] (by decide))
  have Z942 := (m.upC 18 1 [22, 26, 50] (by decide))
  have Z945 := (m.lowC 18 1 [19, 16, 22, 26, 2] (by decide))
  have Z947 := (m.lowC 18 1 [19, 16, 22, 2, 50] (by decide))
  have Z948 := (m.lowC 18 1 [19, 16, 26, 2, 50] (by decide))
  have Z950 := (m.lowC 18 1 [16, 22, 26, 2, 50] (by decide))
  have Z951 := (m.sepC 19 (by decide))
  have Z952 := (m.upC 19 0 [18, 17, 23] (by decide))
  have Z954 := (m.upC 19 0 [18, 17, 3] (by decide))
  have Z957 := (m.upC 19 0 [18, 23, 3] (by decide))
  have Z958 := (m.upC 19 0 [18, 23, 51] (by decide))
  have Z963 := (m.upC 19 0 [17, 23, 3] (by decide))
  have Z972 := (m.lowC 19 0 [18, 17, 23, 27, 3] (by decide))
  have Z973 := (m.lowC 19 0 [18, 17, 23, 27, 51] (by decide))
  have Z974 := (m.lowC 19 0 [18, 17, 23, 3, 51] (by decide))
  have Z975 := (m.lowC 19 0 [18, 17, 27, 3, 51] (by decide))
  have Z976 := (m.lowC 19 0 [18, 23, 27, 3, 51] (by decide))
  have Z977 := (m.lowC 19 0 [17, 23, 27, 3, 51] (by decide))
  have Z978 := (m.upC 19 1 [18, 17, 23] (by decide))
  have Z979 := (m.upC 19 1 [18, 17, 27] (by decide))
  have Z980 := (m.upC 19 1 [18, 17, 3] (by decide))
  have Z981 := (m.upC 19 1 [18, 17, 51] (by decide))
  have Z982 := (m.upC 19 1 [18, 23, 27] (by decide))
  have Z983 := (m.upC 19 1 [18, 23, 3] (by decide))
  have Z984 := (m.upC 19 1 [18, 23, 51] (by decide))
  have Z985 := (m.upC 19 1 [18, 27, 3] (by decide))
  have Z986 := (m.upC 19 1 [18, 27, 51] (by decide))
  have Z987 := (m.upC 19 1 [18, 3, 51] (by decide))
  have Z988 := (m.upC 19 1 [17, 23, 27] (by decide))
  have Z989 := (m.upC 19 1 [17, 23, 3] (by decide))
  have Z990 := (m.upC 19 1 [17, 23, 51] (by decide))
  have Z991 := (m.upC 19 1 [17, 27, 3] (by decide))
  have Z992 := (m.upC 19 1 [17, 27, 51] (by decide))
  have Z993 := (m.upC 19 1 [17, 3, 51] (by decide))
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
  have Z1027 := (m.lowC 20 0 [21, 22, 16, 4, 52] (by decide))
  have Z1034 := (m.upC 20 1 [21, 22, 52] (by decide))
  have Z1039 := (m.upC 20 1 [21, 28, 52] (by decide))
  have Z1045 := (m.upC 20 1 [22, 28, 52] (by decide))
  have Z1051 := (m.lowC 20 1 [21, 22, 16, 28, 4] (by decide))
  have Z1053 := (m.lowC 20 1 [21, 22, 16, 4, 52] (by decide))
  have Z1057 := (m.sepC 21 (by decide))
  have Z1060 := (m.upC 21 0 [20, 23, 5] (by decide))
  have Z1063 := (m.upC 21 0 [20, 17, 5] (by decide))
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
  have Z1174 := (m.upC 23 0 [21, 19, 31] (by decide))
  have Z1176 := (m.upC 23 0 [21, 19, 55] (by decide))
  have Z1178 := (m.upC 23 0 [21, 31, 55] (by decide))
  have Z1181 := (m.upC 23 0 [19, 31, 55] (by decide))
  have Z1184 := (m.lowC 23 0 [22, 21, 19, 31, 7] (by decide))
  have Z1186 := (m.lowC 23 0 [22, 21, 19, 7, 55] (by decide))
  have Z1190 := (m.upC 23 1 [22, 21, 19] (by decide))
  have Z1194 := (m.upC 23 1 [22, 19, 31] (by decide))
  have Z1196 := (m.upC 23 1 [22, 19, 55] (by decide))
  have Z1198 := (m.upC 23 1 [22, 31, 55] (by decide))
  have Z1200 := (m.upC 23 1 [21, 19, 31] (by decide))
  have Z1202 := (m.upC 23 1 [21, 19, 55] (by decide))
  have Z1204 := (m.upC 23 1 [21, 31, 55] (by decide))
  have Z1207 := (m.upC 23 1 [19, 31, 55] (by decide))
  have Z1210 := (m.lowC 23 1 [22, 21, 19, 31, 7] (by decide))
  have Z1212 := (m.lowC 23 1 [22, 21, 19, 7, 55] (by decide))
  have Z1213 := (m.lowC 23 1 [22, 21, 31, 7, 55] (by decide))
  have Z1214 := (m.lowC 23 1 [22, 19, 31, 7, 55] (by decide))
  have Z1246 := (m.upC 24 1 [25, 26, 56] (by decide))
  have Z1249 := (m.upC 24 1 [25, 28, 56] (by decide))
  have Z1252 := (m.upC 24 1 [25, 8, 56] (by decide))
  have Z1255 := (m.upC 24 1 [26, 28, 56] (by decide))
  have Z1258 := (m.upC 24 1 [26, 8, 56] (by decide))
  have Z1261 := (m.upC 24 1 [28, 8, 56] (by decide))
  have Z1263 := (m.lowC 24 1 [25, 26, 28, 16, 8] (by decide))
  have Z1269 := (m.sepC 25 (by decide))
  have Z1286 := (m.upC 25 0 [29, 17, 9] (by decide))
  have Z1291 := (m.lowC 25 0 [24, 27, 29, 17, 57] (by decide))
  have Z1292 := (m.lowC 25 0 [24, 27, 29, 9, 57] (by decide))
  have Z1293 := (m.lowC 25 0 [24, 27, 17, 9, 57] (by decide))
  have Z1295 := (m.lowC 25 0 [27, 29, 17, 9, 57] (by decide))
  have Z1296 := (m.upC 25 1 [24, 27, 29] (by decide))
  have Z1300 := (m.upC 25 1 [24, 29, 17] (by decide))
  have Z1301 := (m.upC 25 1 [24, 29, 9] (by decide))
  have Z1306 := (m.upC 25 1 [27, 29, 17] (by decide))
  have Z1307 := (m.upC 25 1 [27, 29, 9] (by decide))
  have Z1309 := (m.upC 25 1 [27, 17, 9] (by decide))
  have Z1312 := (m.upC 25 1 [29, 17, 9] (by decide))
  have Z1316 := (m.lowC 25 1 [24, 27, 29, 17, 9] (by decide))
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
  have Z1349 := (m.upC 26 1 [27, 24, 30] (by decide))
  have Z1350 := (m.upC 26 1 [27, 24, 18] (by decide))
  have Z1353 := (m.upC 26 1 [27, 30, 18] (by decide))
  have Z1354 := (m.upC 26 1 [27, 30, 10] (by decide))
  have Z1355 := (m.upC 26 1 [27, 30, 58] (by decide))
  have Z1356 := (m.upC 26 1 [27, 18, 10] (by decide))
  have Z1359 := (m.upC 26 1 [24, 30, 18] (by decide))
  have Z1360 := (m.upC 26 1 [24, 30, 10] (by decide))
  have Z1365 := (m.upC 26 1 [30, 18, 10] (by decide))
  have Z1368 := (m.upC 26 1 [18, 10, 58] (by decide))
  have Z1369 := (m.lowC 26 1 [27, 24, 30, 18, 10] (by decide))
  have Z1370 := (m.lowC 26 1 [27, 24, 30, 18, 58] (by decide))
  have Z1371 := (m.lowC 26 1 [27, 24, 30, 10, 58] (by decide))
  have Z1372 := (m.lowC 26 1 [27, 24, 18, 10, 58] (by decide))
  have Z1373 := (m.lowC 26 1 [27, 30, 18, 10, 58] (by decide))
  have Z1374 := (m.lowC 26 1 [24, 30, 18, 10, 58] (by decide))
  have Z1375 := (m.sepC 27 (by decide))
  have Z1376 := (m.upC 27 0 [26, 25, 31] (by decide))
  have Z1377 := (m.upC 27 0 [26, 25, 19] (by decide))
  have Z1378 := (m.upC 27 0 [26, 25, 11] (by decide))
  have Z1379 := (m.upC 27 0 [26, 25, 59] (by decide))
  have Z1380 := (m.upC 27 0 [26, 31, 19] (by decide))
  have Z1381 := (m.upC 27 0 [26, 31, 11] (by decide))
  have Z1382 := (m.upC 27 0 [26, 31, 59] (by decide))
  have Z1384 := (m.upC 27 0 [26, 19, 59] (by decide))
  have Z1385 := (m.upC 27 0 [26, 11, 59] (by decide))
  have Z1386 := (m.upC 27 0 [25, 31, 19] (by decide))
  have Z1387 := (m.upC 27 0 [25, 31, 11] (by decide))
  have Z1388 := (m.upC 27 0 [25, 31, 59] (by decide))
  have Z1389 := (m.upC 27 0 [25, 19, 11] (by decide))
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
  have Z1426 := (m.lowC 27 1 [26, 31, 19, 11, 59] (by decide))
  have Z1427 := (m.lowC 27 1 [25, 31, 19, 11, 59] (by decide))
  have Z1428 := (m.sepC 28 (by decide))
  have Z1449 := (m.lowC 28 0 [29, 30, 24, 20, 12] (by decide))
  have Z1455 := (m.upC 28 1 [29, 30, 24] (by decide))
  have Z1456 := (m.upC 28 1 [29, 30, 20] (by decide))
  have Z1457 := (m.upC 28 1 [29, 30, 12] (by decide))
  have Z1459 := (m.upC 28 1 [29, 24, 20] (by decide))
  have Z1460 := (m.upC 28 1 [29, 24, 12] (by decide))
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
  have Z1484 := (m.upC 29 0 [28, 31, 13] (by decide))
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
  have Z1505 := (m.lowC 29 0 [28, 31, 21, 13, 61] (by decide))
  have Z1506 := (m.lowC 29 0 [28, 25, 21, 13, 61] (by decide))
  have Z1508 := (m.upC 29 1 [28, 31, 25] (by decide))
  have Z1509 := (m.upC 29 1 [28, 31, 21] (by decide))
  have Z1510 := (m.upC 29 1 [28, 31, 13] (by decide))
  have Z1511 := (m.upC 29 1 [28, 31, 61] (by decide))
  have Z1512 := (m.upC 29 1 [28, 25, 21] (by decide))
  have Z1513 := (m.upC 29 1 [28, 25, 13] (by decide))
  have Z1514 := (m.upC 29 1 [28, 25, 61] (by decide))
  have Z1516 := (m.upC 29 1 [28, 21, 61] (by decide))
  have Z1517 := (m.upC 29 1 [28, 13, 61] (by decide))
  have Z1518 := (m.upC 29 1 [31, 25, 21] (by decide))
  have Z1519 := (m.upC 29 1 [31, 25, 13] (by decide))
  have Z1520 := (m.upC 29 1 [31, 25, 61] (by decide))
  have Z1522 := (m.upC 29 1 [31, 21, 61] (by decide))
  have Z1523 := (m.upC 29 1 [31, 13, 61] (by decide))
  have Z1525 := (m.upC 29 1 [25, 21, 61] (by decide))
  have Z1526 := (m.upC 29 1 [25, 13, 61] (by decide))
  have Z1528 := (m.lowC 29 1 [28, 31, 25, 21, 13] (by decide))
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
  have Z1547 := (m.upC 30 0 [28, 26, 62] (by decide))
  have Z1552 := (m.upC 30 0 [26, 22, 62] (by decide))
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
  have Z1582 := (m.lowC 30 1 [31, 28, 26, 22, 62] (by decide))
  have Z1583 := (m.lowC 30 1 [31, 28, 26, 14, 62] (by decide))
  have Z1584 := (m.lowC 30 1 [31, 28, 22, 14, 62] (by decide))
  have Z1585 := (m.lowC 30 1 [31, 26, 22, 14, 62] (by decide))
  have Z1586 := (m.lowC 30 1 [28, 26, 22, 14, 62] (by decide))
  have Z1587 := (m.sepC 31 (by decide))
  have Z1589 := (m.upC 31 0 [30, 29, 23] (by decide))
  have Z1590 := (m.upC 31 0 [30, 29, 15] (by decide))
  have Z1595 := (m.upC 31 0 [30, 23, 15] (by decide))
  have Z1601 := (m.upC 31 0 [29, 23, 15] (by decide))
  have Z1609 := (m.lowC 31 0 [30, 29, 27, 23, 63] (by decide))
  have Z1610 := (m.lowC 31 0 [30, 29, 27, 15, 63] (by decide))
  have Z1611 := (m.lowC 31 0 [30, 29, 23, 15, 63] (by decide))
  have Z1612 := (m.lowC 31 0 [30, 27, 23, 15, 63] (by decide))
  have Z1613 := (m.lowC 31 0 [29, 27, 23, 15, 63] (by decide))
  have Z1614 := (m.upC 31 1 [30, 29, 27] (by decide))
  have Z1615 := (m.upC 31 1 [30, 29, 23] (by decide))
  have Z1616 := (m.upC 31 1 [30, 29, 15] (by decide))
  have Z1617 := (m.upC 31 1 [30, 29, 63] (by decide))
  have Z1619 := (m.upC 31 1 [30, 27, 15] (by decide))
  have Z1620 := (m.upC 31 1 [30, 27, 63] (by decide))
  have Z1621 := (m.upC 31 1 [30, 23, 15] (by decide))
  have Z1622 := (m.upC 31 1 [30, 23, 63] (by decide))
  have Z1623 := (m.upC 31 1 [30, 15, 63] (by decide))
  have Z1626 := (m.upC 31 1 [29, 27, 63] (by decide))
  have Z1628 := (m.upC 31 1 [29, 23, 63] (by decide))
  have Z1629 := (m.upC 31 1 [29, 15, 63] (by decide))
  have Z1631 := (m.upC 31 1 [27, 23, 63] (by decide))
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
  have Z1802 := (m.upC 35 0 [34, 33, 51] (by decide))
  have Z1803 := (m.upC 35 0 [34, 33, 3] (by decide))
  have Z1804 := (m.upC 35 0 [34, 39, 43] (by decide))
  have Z1812 := (m.upC 35 0 [33, 39, 3] (by decide))
  have Z1820 := (m.lowC 35 0 [34, 33, 39, 43, 51] (by decide))
  have Z1821 := (m.lowC 35 0 [34, 33, 39, 43, 3] (by decide))
  have Z1822 := (m.lowC 35 0 [34, 33, 39, 51, 3] (by decide))
  have Z1823 := (m.lowC 35 0 [34, 33, 43, 51, 3] (by decide))
  have Z1824 := (m.lowC 35 0 [34, 39, 43, 51, 3] (by decide))
  have Z1825 := (m.lowC 35 0 [33, 39, 43, 51, 3] (by decide))
  have Z1826 := (m.upC 35 1 [34, 33, 39] (by decide))
  have Z1827 := (m.upC 35 1 [34, 33, 43] (by decide))
  have Z1828 := (m.upC 35 1 [34, 33, 51] (by decide))
  have Z1829 := (m.upC 35 1 [34, 33, 3] (by decide))
  have Z1831 := (m.upC 35 1 [34, 39, 51] (by decide))
  have Z1833 := (m.upC 35 1 [34, 43, 51] (by decide))
  have Z1835 := (m.upC 35 1 [34, 51, 3] (by decide))
  have Z1837 := (m.upC 35 1 [33, 39, 51] (by decide))
  have Z1839 := (m.upC 35 1 [33, 43, 51] (by decide))
  have Z1841 := (m.upC 35 1 [33, 51, 3] (by decide))
  have Z1842 := (m.upC 35 1 [39, 43, 51] (by decide))
  have Z1846 := (m.lowC 35 1 [34, 33, 39, 43, 51] (by decide))
  have Z1847 := (m.lowC 35 1 [34, 33, 39, 43, 3] (by decide))
  have Z1848 := (m.lowC 35 1 [34, 33, 39, 51, 3] (by decide))
  have Z1849 := (m.lowC 35 1 [34, 33, 43, 51, 3] (by decide))
  have Z1850 := (m.lowC 35 1 [34, 39, 43, 51, 3] (by decide))
  have Z1851 := (m.lowC 35 1 [33, 39, 43, 51, 3] (by decide))
  have Z1852 := (m.sepC 36 (by decide))
  have Z1860 := (m.upC 36 0 [37, 44, 52] (by decide))
  have Z1876 := (m.lowC 36 0 [37, 38, 44, 52, 4] (by decide))
  have Z1878 := (m.lowC 36 0 [38, 32, 44, 52, 4] (by decide))
  have Z1880 := (m.upC 36 1 [37, 38, 44] (by decide))
  have Z1881 := (m.upC 36 1 [37, 38, 52] (by decide))
  have Z1886 := (m.upC 36 1 [37, 44, 52] (by decide))
  have Z1892 := (m.upC 36 1 [38, 44, 52] (by decide))
  have Z1900 := (m.lowC 36 1 [37, 38, 32, 44, 4] (by decide))
  have Z1901 := (m.lowC 36 1 [37, 38, 32, 52, 4] (by decide))
  have Z1904 := (m.lowC 36 1 [38, 32, 44, 52, 4] (by decide))
  have Z1905 := (m.sepC 37 (by decide))
  have Z1909 := (m.upC 37 0 [36, 39, 5] (by decide))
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
  have Z1965 := (m.upC 38 0 [39, 34, 6] (by decide))
  have Z1967 := (m.upC 38 0 [39, 46, 6] (by decide))
  have Z1968 := (m.upC 38 0 [39, 54, 6] (by decide))
  have Z1971 := (m.upC 38 0 [36, 34, 6] (by decide))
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
  have Z2017 := (m.upC 39 0 [38, 35, 55] (by decide))
  have Z2023 := (m.upC 39 0 [37, 35, 55] (by decide))
  have Z2033 := (m.lowC 39 0 [38, 37, 35, 47, 7] (by decide))
  have Z2035 := (m.lowC 39 0 [38, 37, 47, 55, 7] (by decide))
  have Z2039 := (m.upC 39 1 [38, 37, 47] (by decide))
  have Z2042 := (m.upC 39 1 [38, 35, 47] (by decide))
  have Z2043 := (m.upC 39 1 [38, 35, 55] (by decide))
  have Z2045 := (m.upC 39 1 [38, 47, 55] (by decide))
  have Z2048 := (m.upC 39 1 [37, 35, 47] (by decide))
  have Z2049 := (m.upC 39 1 [37, 35, 55] (by decide))
  have Z2051 := (m.upC 39 1 [37, 47, 55] (by decide))
  have Z2054 := (m.upC 39 1 [35, 47, 55] (by decide))
  have Z2060 := (m.lowC 39 1 [38, 37, 35, 55, 7] (by decide))
  have Z2093 := (m.upC 40 1 [41, 42, 56] (by decide))
  have Z2096 := (m.upC 40 1 [41, 44, 56] (by decide))
  have Z2100 := (m.upC 40 1 [41, 56, 8] (by decide))
  have Z2102 := (m.upC 40 1 [42, 44, 56] (by decide))
  have Z2106 := (m.upC 40 1 [42, 56, 8] (by decide))
  have Z2109 := (m.upC 40 1 [44, 56, 8] (by decide))
  have Z2112 := (m.lowC 40 1 [41, 42, 44, 32, 8] (by decide))
  have Z2117 := (m.sepC 41 (by decide))
  have Z2128 := (m.upC 41 0 [43, 45, 33] (by decide))
  have Z2130 := (m.upC 41 0 [43, 45, 9] (by decide))
  have Z2132 := (m.upC 41 0 [43, 33, 9] (by decide))
  have Z2135 := (m.upC 41 0 [45, 33, 9] (by decide))
  have Z2138 := (m.lowC 41 0 [40, 43, 45, 33, 57] (by decide))
  have Z2140 := (m.lowC 41 0 [40, 43, 45, 57, 9] (by decide))
  have Z2141 := (m.lowC 41 0 [40, 43, 33, 57, 9] (by decide))
  have Z2142 := (m.lowC 41 0 [40, 45, 33, 57, 9] (by decide))
  have Z2143 := (m.lowC 41 0 [43, 45, 33, 57, 9] (by decide))
  have Z2147 := (m.upC 41 1 [40, 43, 9] (by decide))
  have Z2148 := (m.upC 41 1 [40, 45, 33] (by decide))
  have Z2152 := (m.upC 41 1 [40, 33, 9] (by decide))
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
  have Z2193 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
  have Z2194 := (m.lowC 42 0 [43, 40, 34, 58, 10] (by decide))
  have Z2195 := (m.lowC 42 0 [43, 46, 34, 58, 10] (by decide))
  have Z2196 := (m.lowC 42 0 [40, 46, 34, 58, 10] (by decide))
  have Z2197 := (m.upC 42 1 [43, 40, 46] (by decide))
  have Z2200 := (m.upC 42 1 [43, 40, 10] (by decide))
  have Z2202 := (m.upC 42 1 [43, 46, 58] (by decide))
  have Z2203 := (m.upC 42 1 [43, 46, 10] (by decide))
  have Z2211 := (m.upC 42 1 [40, 34, 10] (by decide))
  have Z2213 := (m.upC 42 1 [46, 34, 58] (by decide))
  have Z2214 := (m.upC 42 1 [46, 34, 10] (by decide))
  have Z2217 := (m.lowC 42 1 [43, 40, 46, 34, 58] (by decide))
  have Z2218 := (m.lowC 42 1 [43, 40, 46, 34, 10] (by decide))
  have Z2219 := (m.lowC 42 1 [43, 40, 46, 58, 10] (by decide))
  have Z2220 := (m.lowC 42 1 [43, 40, 34, 58, 10] (by decide))
  have Z2221 := (m.lowC 42 1 [43, 46, 34, 58, 10] (by decide))
  have Z2222 := (m.lowC 42 1 [40, 46, 34, 58, 10] (by decide))
  have Z2223 := (m.sepC 43 (by decide))
  have Z2225 := (m.upC 43 0 [42, 41, 35] (by decide))
  have Z2226 := (m.upC 43 0 [42, 41, 59] (by decide))
  have Z2227 := (m.upC 43 0 [42, 41, 11] (by decide))
  have Z2231 := (m.upC 43 0 [42, 35, 59] (by decide))
  have Z2232 := (m.upC 43 0 [42, 35, 11] (by decide))
  have Z2233 := (m.upC 43 0 [42, 59, 11] (by decide))
  have Z2237 := (m.upC 43 0 [41, 35, 59] (by decide))
  have Z2238 := (m.upC 43 0 [41, 35, 11] (by decide))
  have Z2239 := (m.upC 43 0 [41, 59, 11] (by decide))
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
  have Z2273 := (m.lowC 43 1 [42, 41, 35, 59, 11] (by decide))
  have Z2276 := (m.sepC 44 (by decide))
  have Z2279 := (m.upC 44 0 [45, 46, 60] (by decide))
  have Z2286 := (m.upC 44 0 [45, 60, 12] (by decide))
  have Z2298 := (m.lowC 44 0 [45, 46, 40, 36, 12] (by decide))
  have Z2303 := (m.upC 44 1 [45, 46, 40] (by decide))
  have Z2304 := (m.upC 44 1 [45, 46, 36] (by decide))
  have Z2306 := (m.upC 44 1 [45, 46, 12] (by decide))
  have Z2307 := (m.upC 44 1 [45, 40, 36] (by decide))
  have Z2309 := (m.upC 44 1 [45, 40, 12] (by decide))
  have Z2311 := (m.upC 44 1 [45, 36, 12] (by decide))
  have Z2313 := (m.upC 44 1 [46, 40, 36] (by decide))
  have Z2315 := (m.upC 44 1 [46, 40, 12] (by decide))
  have Z2317 := (m.upC 44 1 [46, 36, 12] (by decide))
  have Z2320 := (m.upC 44 1 [40, 36, 12] (by decide))
  have Z2323 := (m.lowC 44 1 [45, 46, 40, 36, 60] (by decide))
  have Z2325 := (m.lowC 44 1 [45, 46, 40, 60, 12] (by decide))
  have Z2326 := (m.lowC 44 1 [45, 46, 36, 60, 12] (by decide))
  have Z2327 := (m.lowC 44 1 [45, 40, 36, 60, 12] (by decide))
  have Z2328 := (m.lowC 44 1 [46, 40, 36, 60, 12] (by decide))
  have Z2329 := (m.sepC 45 (by decide))
  have Z2334 := (m.upC 45 0 [44, 41, 37] (by decide))
  have Z2335 := (m.upC 45 0 [44, 41, 61] (by decide))
  have Z2336 := (m.upC 45 0 [44, 41, 13] (by decide))
  have Z2337 := (m.upC 45 0 [44, 37, 61] (by decide))
  have Z2346 := (m.upC 45 0 [41, 37, 61] (by decide))
  have Z2348 := (m.upC 45 0 [41, 61, 13] (by decide))
  have Z2351 := (m.lowC 45 0 [44, 47, 41, 37, 13] (by decide))
  have Z2352 := (m.lowC 45 0 [44, 47, 41, 61, 13] (by decide))
  have Z2353 := (m.lowC 45 0 [44, 47, 37, 61, 13] (by decide))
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
  have Z2380 := (m.lowC 45 1 [44, 41, 37, 61, 13] (by decide))
  have Z2382 := (m.sepC 46 (by decide))
  have Z2393 := (m.upC 46 0 [44, 42, 38] (by decide))
  have Z2394 := (m.upC 46 0 [44, 42, 62] (by decide))
  have Z2395 := (m.upC 46 0 [44, 42, 14] (by decide))
  have Z2396 := (m.upC 46 0 [44, 38, 62] (by decide))
  have Z2399 := (m.upC 46 0 [42, 38, 62] (by decide))
  have Z2401 := (m.upC 46 0 [42, 62, 14] (by decide))
  have Z2404 := (m.lowC 46 0 [47, 44, 42, 38, 14] (by decide))
  have Z2406 := (m.lowC 46 0 [47, 44, 38, 62, 14] (by decide))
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
  have Z2434 := (m.lowC 46 1 [44, 42, 38, 62, 14] (by decide))
  have Z2435 := (m.sepC 47 (by decide))
  have Z2462 := (m.upC 47 1 [46, 45, 43] (by decide))
  have Z2463 := (m.upC 47 1 [46, 45, 39] (by decide))
  have Z2464 := (m.upC 47 1 [46, 45, 63] (by decide))
  have Z2465 := (m.upC 47 1 [46, 45, 15] (by decide))
  have Z2466 := (m.upC 47 1 [46, 43, 39] (by decide))
  have Z2467 := (m.upC 47 1 [46, 43, 63] (by decide))
  have Z2468 := (m.upC 47 1 [46, 43, 15] (by decide))
  have Z2469 := (m.upC 47 1 [46, 39, 63] (by decide))
  have Z2470 := (m.upC 47 1 [46, 39, 15] (by decide))
  have Z2471 := (m.upC 47 1 [46, 63, 15] (by decide))
  have Z2473 := (m.upC 47 1 [45, 43, 63] (by decide))
  have Z2474 := (m.upC 47 1 [45, 43, 15] (by decide))
  have Z2475 := (m.upC 47 1 [45, 39, 63] (by decide))
  have Z2476 := (m.upC 47 1 [45, 39, 15] (by decide))
  have Z2477 := (m.upC 47 1 [45, 63, 15] (by decide))
  have Z2478 := (m.upC 47 1 [43, 39, 63] (by decide))
  have Z2480 := (m.upC 47 1 [43, 63, 15] (by decide))
  have Z2481 := (m.upC 47 1 [39, 63, 15] (by decide))
  have Z2482 := (m.lowC 47 1 [46, 45, 43, 39, 63] (by decide))
  have Z2483 := (m.lowC 47 1 [46, 45, 43, 39, 15] (by decide))
  have Z2484 := (m.lowC 47 1 [46, 45, 43, 63, 15] (by decide))
  have Z2485 := (m.lowC 47 1 [46, 45, 39, 63, 15] (by decide))
  have Z2486 := (m.lowC 47 1 [46, 43, 39, 63, 15] (by decide))
  have Z2487 := (m.lowC 47 1 [45, 43, 39, 63, 15] (by decide))
  have Z2516 := (m.upC 48 1 [49, 50, 56] (by decide))
  have Z2519 := (m.upC 48 1 [49, 52, 56] (by decide))
  have Z2525 := (m.upC 48 1 [50, 52, 56] (by decide))
  have Z2537 := (m.lowC 48 1 [49, 50, 52, 32, 16] (by decide))
  have Z2541 := (m.sepC 49 (by decide))
  have Z2557 := (m.upC 49 0 [51, 33, 17] (by decide))
  have Z2560 := (m.upC 49 0 [53, 33, 17] (by decide))
  have Z2562 := (m.lowC 49 0 [48, 51, 53, 57, 33] (by decide))
  have Z2563 := (m.lowC 49 0 [48, 51, 53, 57, 17] (by decide))
  have Z2565 := (m.lowC 49 0 [48, 51, 57, 33, 17] (by decide))
  have Z2566 := (m.lowC 49 0 [48, 53, 57, 33, 17] (by decide))
  have Z2567 := (m.lowC 49 0 [51, 53, 57, 33, 17] (by decide))
  have Z2568 := (m.upC 49 1 [48, 51, 53] (by decide))
  have Z2570 := (m.upC 49 1 [48, 51, 33] (by decide))
  have Z2571 := (m.upC 49 1 [48, 51, 17] (by decide))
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
  have Z2604 := (m.upC 50 0 [51, 34, 18] (by decide))
  have Z2613 := (m.upC 50 0 [54, 34, 18] (by decide))
  have Z2615 := (m.lowC 50 0 [51, 48, 54, 58, 34] (by decide))
  have Z2616 := (m.lowC 50 0 [51, 48, 54, 58, 18] (by decide))
  have Z2617 := (m.lowC 50 0 [51, 48, 54, 34, 18] (by decide))
  have Z2618 := (m.lowC 50 0 [51, 48, 58, 34, 18] (by decide))
  have Z2619 := (m.lowC 50 0 [51, 54, 58, 34, 18] (by decide))
  have Z2620 := (m.lowC 50 0 [48, 54, 58, 34, 18] (by decide))
  have Z2621 := (m.upC 50 1 [51, 48, 54] (by decide))
  have Z2623 := (m.upC 50 1 [51, 48, 34] (by decide))
  have Z2624 := (m.upC 50 1 [51, 48, 18] (by decide))
  have Z2625 := (m.upC 50 1 [51, 54, 58] (by decide))
  have Z2626 := (m.upC 50 1 [51, 54, 34] (by decide))
  have Z2627 := (m.upC 50 1 [51, 54, 18] (by decide))
  have Z2628 := (m.upC 50 1 [51, 58, 34] (by decide))
  have Z2632 := (m.upC 50 1 [48, 54, 34] (by decide))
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
  have Z2666 := (m.upC 51 0 [55, 35, 19] (by decide))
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
  have Z2703 := (m.upC 52 0 [53, 54, 36] (by decide))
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
  have Z2856 := (m.lowC 54 1 [55, 52, 62, 38, 22] (by decide))
  have Z2857 := (m.lowC 54 1 [55, 50, 62, 38, 22] (by decide))
  have Z2858 := (m.lowC 54 1 [52, 50, 62, 38, 22] (by decide))
  have Z2859 := (m.sepC 55 (by decide))
  have Z2862 := (m.upC 55 0 [54, 53, 39] (by decide))
  have Z2863 := (m.upC 55 0 [54, 53, 23] (by decide))
  have Z2869 := (m.upC 55 0 [54, 39, 23] (by decide))
  have Z2875 := (m.upC 55 0 [53, 39, 23] (by decide))
  have Z2880 := (m.lowC 55 0 [54, 53, 51, 63, 39] (by decide))
  have Z2881 := (m.lowC 55 0 [54, 53, 51, 63, 23] (by decide))
  have Z2882 := (m.lowC 55 0 [54, 53, 51, 39, 23] (by decide))
  have Z2883 := (m.lowC 55 0 [54, 53, 63, 39, 23] (by decide))
  have Z2884 := (m.lowC 55 0 [54, 51, 63, 39, 23] (by decide))
  have Z2885 := (m.lowC 55 0 [53, 51, 63, 39, 23] (by decide))
  have Z2886 := (m.upC 55 1 [54, 53, 51] (by decide))
  have Z2888 := (m.upC 55 1 [54, 53, 39] (by decide))
  have Z2889 := (m.upC 55 1 [54, 53, 23] (by decide))
  have Z2890 := (m.upC 55 1 [54, 51, 63] (by decide))
  have Z2891 := (m.upC 55 1 [54, 51, 39] (by decide))
  have Z2892 := (m.upC 55 1 [54, 51, 23] (by decide))
  have Z2895 := (m.upC 55 1 [54, 39, 23] (by decide))
  have Z2896 := (m.upC 55 1 [53, 51, 63] (by decide))
  have Z2897 := (m.upC 55 1 [53, 51, 39] (by decide))
  have Z2898 := (m.upC 55 1 [53, 51, 23] (by decide))
  have Z2899 := (m.upC 55 1 [53, 63, 39] (by decide))
  have Z2900 := (m.upC 55 1 [53, 63, 23] (by decide))
  have Z2901 := (m.upC 55 1 [53, 39, 23] (by decide))
  have Z2902 := (m.upC 55 1 [51, 63, 39] (by decide))
  have Z2903 := (m.upC 55 1 [51, 63, 23] (by decide))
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
  have Z3158 := (m.sepC 61 (by decide))
  have Z3166 := (m.upC 61 0 [60, 53, 45] (by decide))
  have Z3167 := (m.upC 61 0 [60, 53, 29] (by decide))
  have Z3168 := (m.upC 61 0 [60, 45, 29] (by decide))
  have Z3178 := (m.upC 61 0 [53, 45, 29] (by decide))
  have Z3184 := (m.lowC 61 0 [63, 57, 53, 45, 29] (by decide))
  have Z3198 := (m.upC 61 1 [63, 53, 45] (by decide))
  have Z3199 := (m.upC 61 1 [63, 53, 29] (by decide))
  have Z3200 := (m.upC 61 1 [63, 45, 29] (by decide))
  have Z3204 := (m.upC 61 1 [53, 45, 29] (by decide))
  have Z3205 := (m.lowC 61 1 [60, 63, 57, 53, 45] (by decide))
  have Z3206 := (m.lowC 61 1 [60, 63, 57, 53, 29] (by decide))
  have Z3207 := (m.lowC 61 1 [60, 63, 57, 45, 29] (by decide))
  have Z3208 := (m.lowC 61 1 [60, 63, 53, 45, 29] (by decide))
  have Z3209 := (m.lowC 61 1 [60, 57, 53, 45, 29] (by decide))
  have Z3210 := (m.lowC 61 1 [63, 57, 53, 45, 29] (by decide))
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
  have Z3263 := (m.lowC 62 1 [60, 58, 54, 46, 30] (by decide))
  have Z3292 := (m.upC 63 1 [62, 61, 55] (by decide))
  have Z3293 := (m.upC 63 1 [62, 61, 47] (by decide))
  have Z3294 := (m.upC 63 1 [62, 61, 31] (by decide))
  have Z3298 := (m.upC 63 1 [62, 55, 47] (by decide))
  have Z3299 := (m.upC 63 1 [62, 55, 31] (by decide))
  have Z3300 := (m.upC 63 1 [62, 47, 31] (by decide))
  have Z3304 := (m.upC 63 1 [61, 55, 47] (by decide))
  have Z3305 := (m.upC 63 1 [61, 55, 31] (by decide))
  have Z3306 := (m.upC 63 1 [61, 47, 31] (by decide))
  have Z3310 := (m.upC 63 1 [55, 47, 31] (by decide))
  have Z3312 := (m.lowC 63 1 [62, 61, 59, 55, 31] (by decide))
  have Z3317 := (m.bitC 0 0 (by decide))
  have Z3318 := (m.conC 0 (by decide))
  have Z3319 := (m.bitC 0 1 (by decide))
  have Z3320 := (m.conC 1 (by decide))
  have Z3321 := (m.bitC 0 2 (by decide))
  have Z3323 := (m.bitC 0 3 (by decide))
  have Z3326 := (m.conC 4 (by decide))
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
  have Z3424 := (m.bitC 10 1 (by decide))
  have Z3425 := (m.bitC 10 2 (by decide))
  have Z3427 := (m.bitC 10 3 (by decide))
  have Z3437 := (m.bitC 11 4 (by decide))
  have Z3441 := (m.bitC 12 0 (by decide))
  have Z3443 := (m.bitC 12 1 (by decide))
  have Z3445 := (m.bitC 12 2 (by decide))
  have Z3446 := (m.bitC 12 3 (by decide))
  have Z3469 := (m.bitC 15 0 (by decide))
  have Z3470 := (m.bitC 15 1 (by decide))
  have Z3471 := (m.bitC 15 2 (by decide))
  have Z3472 := (m.bitC 15 3 (by decide))
  have Z3473 := (m.bitC 15 4 (by decide))
  have Z3477 := (m.bitC 16 0 (by decide))
  have Z3488 := (m.bitC 17 0 (by decide))
  have Z3489 := (m.bitC 17 1 (by decide))
  have Z3491 := (m.bitC 17 2 (by decide))
  have Z3495 := (m.bitC 17 4 (by decide))
  have Z3498 := (m.bitC 18 0 (by decide))
  have Z3500 := (m.bitC 18 1 (by decide))
  have Z3501 := (m.bitC 18 2 (by decide))
  have Z3505 := (m.bitC 18 4 (by decide))
  have Z3506 := (m.bitC 18 5 (by decide))
  have Z3512 := (m.bitC 19 3 (by decide))
  have Z3517 := (m.bitC 20 0 (by decide))
  have Z3521 := (m.bitC 20 2 (by decide))
  have Z3524 := (m.bitC 20 4 (by decide))
  have Z3545 := (m.bitC 23 0 (by decide))
  have Z3546 := (m.bitC 23 1 (by decide))
  have Z3550 := (m.bitC 23 4 (by decide))
  have Z3551 := (m.bitC 23 5 (by decide))
  have Z3564 := (m.bitC 25 1 (by decide))
  have Z3572 := (m.bitC 26 0 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3602 := (m.bitC 29 3 (by decide))
  have Z3603 := (m.bitC 29 4 (by decide))
  have Z3606 := (m.bitC 30 0 (by decide))
  have Z3610 := (m.bitC 30 3 (by decide))
  have Z3611 := (m.bitC 30 4 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3616 := (m.bitC 31 2 (by decide))
  have Z3621 := (m.bitC 32 0 (by decide))
  have Z3633 := (m.bitC 33 1 (by decide))
  have Z3635 := (m.bitC 33 2 (by decide))
  have Z3639 := (m.bitC 33 4 (by decide))
  have Z3641 := (m.bitC 33 5 (by decide))
  have Z3642 := (m.bitC 34 0 (by decide))
  have Z3644 := (m.bitC 34 1 (by decide))
  have Z3645 := (m.bitC 34 2 (by decide))
  have Z3649 := (m.bitC 34 4 (by decide))
  have Z3651 := (m.bitC 34 5 (by decide))
  have Z3656 := (m.bitC 35 3 (by decide))
  have Z3661 := (m.bitC 36 0 (by decide))
  have Z3663 := (m.bitC 36 1 (by decide))
  have Z3665 := (m.bitC 36 2 (by decide))
  have Z3672 := (m.bitC 37 1 (by decide))
  have Z3689 := (m.bitC 39 0 (by decide))
  have Z3690 := (m.bitC 39 1 (by decide))
  have Z3691 := (m.bitC 39 2 (by decide))
  have Z3692 := (m.bitC 39 3 (by decide))
  have Z3696 := (m.bitC 39 5 (by decide))
  have Z3708 := (m.bitC 41 1 (by decide))
  have Z3716 := (m.bitC 42 0 (by decide))
  have Z3733 := (m.bitC 44 0 (by decide))
  have Z3743 := (m.bitC 45 1 (by decide))
  have Z3745 := (m.bitC 45 2 (by decide))
  have Z3746 := (m.bitC 45 3 (by decide))
  have Z3749 := (m.bitC 45 5 (by decide))
  have Z3750 := (m.bitC 46 0 (by decide))
  have Z3752 := (m.bitC 46 1 (by decide))
  have Z3754 := (m.bitC 46 3 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3757 := (m.bitC 46 5 (by decide))
  have Z3776 := (m.bitC 49 1 (by decide))
  have Z3784 := (m.bitC 50 0 (by decide))
  have Z3810 := (m.bitC 53 0 (by decide))
  have Z3811 := (m.bitC 53 1 (by decide))
  have Z3816 := (m.bitC 53 4 (by decide))
  have Z3817 := (m.bitC 53 5 (by decide))
  have Z3818 := (m.bitC 54 0 (by decide))
  have Z3820 := (m.bitC 54 1 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3825 := (m.bitC 54 5 (by decide))
  have Z3828 := (m.bitC 55 2 (by decide))
  have Z3854 := (m.conC 2 (by decide))
  have Z3858 := (m.bitC 59 0 (by decide))
  have Z3859 := (m.bitC 59 1 (by decide))
  have Z3860 := (m.bitC 59 2 (by decide))
  have Z3861 := (m.conC 8 (by decide))
  have Z3862 := (m.bitC 59 3 (by decide))
  have Z3863 := (m.bitC 59 4 (by decide))
  have Z3865 := (m.bitC 60 0 (by decide))
  have Z3866 := (m.conC 0 (by decide))
  have Z3868 := (m.conC 1 (by decide))
  have Z3872 := (m.bitC 60 5 (by decide))
  have Z3875 := (m.conC 7 (by decide))
  have Z3876 := (m.bitC 61 2 (by decide))
  have Z3881 := (m.conC 6 (by decide))
  have Z3883 := (m.bitC 62 2 (by decide))
  have Z3893 := (m.unitC 4 0 (by decide))
  have Z3894 := (m.unitC 4 1 (by decide))
  have Z3896 := (m.pairC 1 0 2 1 (by decide))
  have Z3897 := (m.pairC 1 1 2 0 (by decide))
  have Z3898 := (m.pairC 1 1 2 1 (by decide))
  have Z3900 := (m.pairC 1 0 7 1 (by decide))
  have Z3901 := (m.pairC 1 1 7 0 (by decide))
  have Z3902 := (m.pairC 1 1 7 1 (by decide))
  have Z3903 := (m.pairC 1 0 11 0 (by decide))
  have Z3904 := (m.pairC 1 1 11 0 (by decide))
  have Z3905 := (m.pairC 1 0 19 0 (by decide))
  have Z3906 := (m.pairC 1 1 19 0 (by decide))
  have Z3907 := (m.pairC 1 0 25 0 (by decide))
  have Z3908 := (m.pairC 1 1 25 0 (by decide))
  have Z3909 := (m.pairC 1 0 26 0 (by decide))
  have Z3910 := (m.pairC 1 1 26 0 (by decide))
  have Z3911 := (m.pairC 1 0 28 0 (by decide))
  have Z3912 := (m.pairC 1 1 28 0 (by decide))
  have Z3913 := (m.pairC 1 0 31 0 (by decide))
  have Z3914 := (m.pairC 1 1 31 0 (by decide))
  have Z3915 := (m.pairC 1 0 35 0 (by decide))
  have Z3916 := (m.pairC 1 1 35 0 (by decide))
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
  have Z3935 := (m.pairC 1 0 61 0 (by decide))
  have Z3936 := (m.pairC 1 1 61 0 (by decide))
  have Z3937 := (m.pairC 1 0 62 0 (by decide))
  have Z3938 := (m.pairC 1 1 62 0 (by decide))
  have Z3940 := (m.pairC 2 0 7 1 (by decide))
  have Z3941 := (m.pairC 2 1 7 0 (by decide))
  have Z3942 := (m.pairC 2 1 7 1 (by decide))
  have Z3943 := (m.pairC 2 0 11 0 (by decide))
  have Z3944 := (m.pairC 2 1 11 0 (by decide))
  have Z3945 := (m.pairC 2 0 19 0 (by decide))
  have Z3946 := (m.pairC 2 1 19 0 (by decide))
  have Z3947 := (m.pairC 2 0 25 0 (by decide))
  have Z3948 := (m.pairC 2 1 25 0 (by decide))
  have Z3949 := (m.pairC 2 0 26 0 (by decide))
  have Z3950 := (m.pairC 2 1 26 0 (by decide))
  have Z3951 := (m.pairC 2 0 28 0 (by decide))
  have Z3952 := (m.pairC 2 1 28 0 (by decide))
  have Z3953 := (m.pairC 2 0 31 0 (by decide))
  have Z3954 := (m.pairC 2 1 31 0 (by decide))
  have Z3955 := (m.pairC 2 0 35 0 (by decide))
  have Z3956 := (m.pairC 2 1 35 0 (by decide))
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
  have Z3975 := (m.pairC 2 0 61 0 (by decide))
  have Z3976 := (m.pairC 2 1 61 0 (by decide))
  have Z3977 := (m.pairC 2 0 62 0 (by decide))
  have Z3978 := (m.pairC 2 1 62 0 (by decide))
  have Z3979 := (m.pairC 7 0 11 0 (by decide))
  have Z3980 := (m.pairC 7 1 11 0 (by decide))
  have Z3981 := (m.pairC 7 0 19 0 (by decide))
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
  have Z4036 := (m.pairC 19 0 35 0 (by decide))
  have Z4037 := (m.pairC 19 0 41 0 (by decide))
  have Z4038 := (m.pairC 19 0 42 0 (by decide))
  have Z4039 := (m.pairC 19 0 44 0 (by decide))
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
  have Z4095 := (m.pairC 31 0 49 0 (by decide))
  have Z4096 := (m.pairC 31 0 50 0 (by decide))
  have Z4097 := (m.pairC 31 0 52 0 (by decide))
  have Z4098 := (m.pairC 31 0 55 0 (by decide))
  have Z4100 := (m.pairC 31 0 61 0 (by decide))
  have Z4101 := (m.pairC 31 0 62 0 (by decide))
  have Z4102 := (m.pairC 35 0 41 0 (by decide))
  have Z4103 := (m.pairC 35 0 42 0 (by decide))
  have Z4104 := (m.pairC 35 0 44 0 (by decide))
  have Z4106 := (m.pairC 35 0 49 0 (by decide))
  have Z4107 := (m.pairC 35 0 50 0 (by decide))
  have Z4108 := (m.pairC 35 0 52 0 (by decide))
  have Z4109 := (m.pairC 35 0 55 0 (by decide))
  have Z4111 := (m.pairC 35 0 61 0 (by decide))
  have Z4112 := (m.pairC 35 0 62 0 (by decide))
  have Z4113 := (m.pairC 41 0 42 0 (by decide))
  have Z4114 := (m.pairC 41 0 44 0 (by decide))
  have Z4116 := (m.pairC 41 0 49 0 (by decide))
  have Z4117 := (m.pairC 41 0 50 0 (by decide))
  have Z4118 := (m.pairC 41 0 52 0 (by decide))
  have Z4119 := (m.pairC 41 0 55 0 (by decide))
  have Z4121 := (m.pairC 41 0 61 0 (by decide))
  have Z4122 := (m.pairC 41 0 62 0 (by decide))
  have Z4123 := (m.pairC 42 0 44 0 (by decide))
  have Z4125 := (m.pairC 42 0 49 0 (by decide))
  have Z4126 := (m.pairC 42 0 50 0 (by decide))
  have Z4127 := (m.pairC 42 0 52 0 (by decide))
  have Z4128 := (m.pairC 42 0 55 0 (by decide))
  have Z4130 := (m.pairC 42 0 61 0 (by decide))
  have Z4131 := (m.pairC 42 0 62 0 (by decide))
  have Z4133 := (m.pairC 44 0 49 0 (by decide))
  have Z4134 := (m.pairC 44 0 50 0 (by decide))
  have Z4135 := (m.pairC 44 0 52 0 (by decide))
  have Z4136 := (m.pairC 44 0 55 0 (by decide))
  have Z4138 := (m.pairC 44 0 61 0 (by decide))
  have Z4139 := (m.pairC 44 0 62 0 (by decide))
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
  intro h58 h59 h60 h61 h64 h81 h97 h112 h122 h125 h188
  have u58 := negOk (f:=f) (i:=58) (fun eq => h58 ((cell (p:=z) (x:=57) (s:=0) (by decide) (by decide)).mp eq))
  have u59 := negOk (f:=f) (i:=59) (fun eq => h59 ((cell (p:=z) (x:=58) (s:=0) (by decide) (by decide)).mp eq))
  have u60 := posOk (f:=f) (i:=60) ((cell (p:=z) (x:=59) (s:=0) (by decide) (by decide)).mpr h60)
  have u61 := posOk (f:=f) (i:=61) ((cell (p:=z) (x:=60) (s:=0) (by decide) (by decide)).mpr h61)
  have u64 := negOk (f:=f) (i:=64) (fun eq => h64 ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mp eq))
  have u81 := negOk (f:=f) (i:=81) (fun eq => h81 ((cell (p:=z) (x:=16) (s:=1) (by decide) (by decide)).mp eq))
  have u97 := negOk (f:=f) (i:=97) (fun eq => h97 ((cell (p:=z) (x:=32) (s:=1) (by decide) (by decide)).mp eq))
  have u112 := posOk (f:=f) (i:=112) ((cell (p:=z) (x:=47) (s:=1) (by decide) (by decide)).mpr h112)
  have u122 := negOk (f:=f) (i:=122) (fun eq => h122 ((cell (p:=z) (x:=57) (s:=1) (by decide) (by decide)).mp eq))
  have u125 := negOk (f:=f) (i:=125) (fun eq => h125 ((cell (p:=z) (x:=60) (s:=1) (by decide) (by decide)).mp eq))
  have u188 := posOk (f:=f) (i:=188) ((endpointIff z 59 (by decide)).mpr h188)
  have u1 := Z1
  have u65 := Z2
  have u6 := Z247
  have u70 := Z248
  have u7 := Z281
  have u71 := Z282
  have u48 := (R u112 Z2435 112)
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
  have u145 := (R Z3477 u205 205)
  have u148 := (R Z3512 u211 211)
  have u154 := (R Z3564 u207 207)
  have u155 := (R Z3572 u205 205)
  have u157 := (R Z3589 u205 205)
  have u160 := (R Z3616 u210 210)
  have u161 := (R Z3621 u205 205)
  have u164 := (R Z3656 u211 211)
  have u166 := (R Z3672 u207 207)
  have u170 := (R Z3708 u207 207)
  have u171 := (R Z3716 u205 205)
  have u173 := (R Z3733 u205 205)
  have u178 := (R Z3776 u207 207)
  have u179 := (R Z3784 u205 205)
  have u184 := (R Z3828 u210 210)
  have good : Claims4 f s2176902 := ⟨⟨⟨⟨⟨⟨(R u1 Z15 1),Z2777,(R u1 Z15 1),(R u1 Z15 1)⟩,⟨Z860,Z3810,Z860,Z860⟩,Z1508,Z2188⟩,⟨⟨(R u71 Z309 71),Z2869,(R u71 Z309 71),(R u71 Z309 71)⟩,⟨Z995,Z3953,Z995,Z995⟩,(R (R Z1609 u64 64) u160 160),Z2337⟩,⟨⟨Z495,Z3200,Z495,Z495⟩,⟨Z1190,Z4026,Z1190,Z1190⟩,(R Z1795 u97 97),(R u112 Z2478 112)⟩,⟨⟨Z633,Z3413,Z633,Z633⟩,⟨Z1378,Z4101,Z1378,Z1378⟩,Z1958,Z2651⟩⟩,⟨⟨⟨Z88,Z2796,Z88,Z88⟩,⟨Z900,Z3900,Z900,Z900⟩,Z1528,Z2220⟩,⟨⟨(R u1 Z370 1),Z2897,(R u1 Z370 1),(R u1 Z370 1)⟩,⟨Z1057,Z3971,Z1057,Z1057⟩,Z1629,(R u112 Z2367 112)⟩,⟨⟨Z526,Z3244,Z526,Z526⟩,⟨(R u121 Z1258 121),Z4044,(R u121 Z1258 121),(R u121 Z1258 121)⟩,Z1827,(R (R (R Z2562 u49 49) u58 58) u178 178)⟩,⟨⟨(R u70 Z677 70),Z3488,(R u70 Z677 70),(R u70 Z677 70)⟩,⟨(R u60 Z1395 60),Z4121,(R u60 Z1395 60),(R u60 Z1395 60)⟩,(R u71 Z2003 71),Z2674⟩⟩,⟨⟨⟨Z189,Z2814,Z189,Z189⟩,⟨(R Z945 u81 81),Z3916,(R Z945 u81 81),(R Z945 u81 81)⟩,Z1547,Z2253⟩,⟨⟨Z427,(R u121 Z2937 121),Z427,Z427⟩,⟨(R u70 Z1100 70),Z3989,(R u70 Z1100 70),(R u70 Z1100 70)⟩,Z1704,(R u112 Z2409 112)⟩,⟨⟨Z563,(R u112 Z3298 112),Z563,Z563⟩,⟨Z1316,Z4063,Z1316,Z1316⟩,Z1852,(R Z2592 u122 122)⟩,⟨⟨(R u71 Z723 71),Z3602,(R u71 Z723 71),(R u71 Z723 71)⟩,⟨(R (R Z1449 u25 25) u157 157),Z4148,(R (R Z1449 u25 25) u157 157),(R (R Z1449 u25 25) u157 157)⟩,Z2060,(R u61 Z2702 61)⟩⟩,⟨⟨⟨(R u70 Z276 70),Z2840,(R u70 Z276 70),(R u70 Z276 70)⟩,⟨Z978,Z3936,Z978,Z978⟩,Z1573,Z2307⟩,⟨⟨Z463,(R u61 (R u57 Z3112 57) 61),Z463,Z463⟩,⟨(R u71 Z1150 71),Z4007,(R u71 Z1150 71),(R u71 Z1150 71)⟩,Z1748,Z2434⟩,⟨⟨Z599,Z3328,Z599,Z599⟩,⟨Z1354,Z4081,Z1354,Z1354⟩,(R u6 Z1921 6),Z2627⟩,⟨⟨Z777,Z3663,Z777,Z777⟩,Z1482,(R (R (R Z2142 u41 41) u58 58) u170 170),Z2753⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),Z2782,(R u65 Z21 65),(R u65 Z21 65)⟩,⟨Z870,Z3818,Z870,Z870⟩,Z1512,(R (R Z2195 u59 59) u171 171)⟩,⟨⟨(R u71 Z313 71),(R Z2882 u184 184),(R u71 Z313 71),(R u71 Z313 71)⟩,⟨Z999,Z3957,Z999,Z999⟩,(R (R Z1613 u64 64) u160 160),(R Z2352 u48 48)⟩,⟨⟨Z504,(R (R Z3207 u122 122) u125 125),Z504,Z504⟩,⟨Z1200,Z4031,Z1200,Z1200⟩,Z1800,(R u112 Z2483 112)⟩,⟨⟨(R u6 Z648 6),Z3424,(R u6 Z648 6),(R u6 Z648 6)⟩,⟨(R u60 Z1382 60),Z4106,(R u60 Z1382 60),(R u60 Z1382 60)⟩,(R u7 Z1971 7),(R u60 Z2655 60)⟩⟩,⟨⟨⟨(R u7 (R u1 Z101 1) 7),Z2802,(R u7 (R u1 Z101 1) 7),(R u7 (R u1 Z101 1) 7)⟩,⟨Z907,Z3904,Z907,Z907⟩,Z1532,Z2225⟩,⟨⟨(R u65 Z399 65),Z2901,(R u65 Z399 65),(R u65 Z399 65)⟩,⟨(R u6 Z1071 6),Z3977,(R u6 Z1071 6),(R u6 Z1071 6)⟩,Z1636,Z2372⟩,⟨⟨Z532,Z3254,Z532,Z532⟩,⟨Z1286,Z4049,Z1286,Z1286⟩,Z1833,(R (R Z2567 u58 58) u178 178)⟩,⟨⟨(R u7 Z688 7),Z3498,(R u7 Z688 7),(R u7 Z688 7)⟩,⟨Z1406,Z4126,Z1406,Z1406⟩,Z2017,Z2680⟩⟩,⟨⟨⟨(R u6 Z257 6),Z2819,(R u6 Z257 6),(R u6 Z257 6)⟩,⟨Z951,Z3920,Z951,Z951⟩,Z1560,(R u112 Z2260 112)⟩,⟨⟨Z434,(R u121 Z2944 121),Z434,Z434⟩,⟨Z1110,Z3993,Z1110,Z1110⟩,Z1715,(R u112 Z2413 112)⟩,⟨⟨Z568,Z3305,Z568,Z568⟩,⟨(R Z1320 u122 122),Z4067,(R Z1320 u122 122),(R Z1320 u122 122)⟩,Z1880,Z2613⟩,⟨⟨(R u71 Z730 71),Z3611,(R u71 Z730 71),(R u71 Z730 71)⟩,⟨Z1459,Z4153,Z1459,Z1459⟩,(R u121 Z2102 121),Z2732⟩⟩,⟨⟨⟨(R u70 (R Z280 u69 69) 70),Z2845,(R u70 (R Z280 u69 69) 70),(R u70 (R Z280 u69 69) 70)⟩,⟨Z982,Z3941,Z982,Z982⟩,Z1579,Z2315⟩,⟨⟨Z472,(R u61 (R u57 Z3122 57) 61),Z472,Z472⟩,⟨(R u71 Z1156 71),Z4013,(R u71 Z1156 71),(R u71 Z1156 71)⟩,Z1754,(R u112 Z2465 112)⟩,⟨⟨Z607,Z3372,Z607,Z607⟩,⟨Z1360,Z4086,Z1360,Z1360⟩,(R Z1926 u166 166),Z2639⟩,⟨⟨Z786,Z3691,Z786,Z786⟩,Z1486,Z2152,Z2757⟩⟩⟩,⟨⟨⟨⟨(R u6 (R u1 Z36 1) 6),Z2786,(R u6 (R u1 Z36 1) 6),(R u6 (R u1 Z36 1) 6)⟩,⟨Z889,Z3854,Z889,Z889⟩,Z1517,Z2202⟩,⟨⟨(R u7 (R u6 Z317 6) 7),Z2886,(R u7 (R u6 Z317 6) 7),(R u7 (R u6 Z317 6) 7)⟩,⟨Z1003,Z3961,Z1003,Z1003⟩,Z1617,(R u112 Z2358 112)⟩,⟨⟨Z512,Z3211,Z512,Z512⟩,⟨Z1210,Z4035,Z1210,Z1210⟩,Z1812,(R u112 Z2487 112)⟩,⟨⟨(R u70 Z661 70),Z3443,(R u70 Z661 70),(R u70 Z661 70)⟩,⟨Z1387,Z4111,Z1387,Z1387⟩,(R u71 Z1988 71),Z2659⟩⟩,⟨⟨⟨(R u71 (R u65 Z127 65) 71),Z2806,(R u71 (R u65 Z127 65) 71),(R u71 (R u65 Z127 65) 71)⟩,⟨Z916,Z3908,Z916,Z916⟩,Z1536,Z2232⟩,⟨⟨(R u65 Z408 65),Z2905,(R u65 Z408 65),(R u65 Z408 65)⟩,⟨(R u6 Z1077 6),Z3981,(R u6 Z1077 6),(R u6 Z1077 6)⟩,(R u1 Z1644 1),Z2393⟩,⟨⟨(R Z550 u140 140),(R Z3258 u125 125),(R Z550 u140 140),(R Z550 u140 140)⟩,⟨(R (R Z1295 u58 58) u154 154),Z4053,(R (R Z1295 u58 58) u154 154),(R (R Z1295 u58 58) u154 154)⟩,Z1841,Z2573⟩,⟨⟨(R u7 Z701 7),Z3506,(R u7 Z701 7),(R u7 Z701 7)⟩,⟨Z1413,Z4131,Z1413,Z1413⟩,(R u112 Z2039 112),Z2689⟩⟩,⟨⟨⟨(R u6 Z262 6),Z2832,(R u6 Z262 6),(R u6 Z262 6)⟩,⟨Z958,Z3926,Z958,Z958⟩,Z1564,(R Z2273 u124 124)⟩,⟨⟨Z448,(R u121 Z3038 121),Z448,Z448⟩,⟨(R u7 Z1127 7),Z3997,(R u7 Z1127 7),(R u7 Z1127 7)⟩,Z1733,(R u112 Z2418 112)⟩,⟨⟨Z575,Z3317,Z575,Z575⟩,⟨(R (R (R Z1344 u25 25) u59 59) u155 155),Z4072,(R (R (R Z1344 u25 25) u59 59) u155 155),(R (R (R Z1344 u25 25) u59 59) u155 155)⟩,(R (R Z1900 u69 69) u97 97),(R (R (R Z2618 u49 49) u59 59) u179 179)⟩,⟨⟨Z745,Z3639,Z745,Z745⟩,⟨Z1466,Z4158,Z1466,Z1466⟩,Z2117,Z2739⟩⟩,⟨⟨⟨(R u7 Z295 7),Z2850,(R u7 Z295 7),(R u7 Z295 7)⟩,⟨Z986,Z3945,Z986,Z986⟩,Z1584,(R Z2325 u125 125)⟩,⟨⟨Z478,Z3158,Z478,Z478⟩,⟨Z1170,Z4017,Z1170,Z1170⟩,Z1763,(R u112 Z2469 112)⟩,⟨⟨Z613,Z3378,Z613,Z613⟩,⟨Z1370,Z4091,Z1370,Z1370⟩,(R u70 Z1941 70),Z2643⟩,⟨⟨Z845,Z3745,Z845,Z845⟩,Z1493,Z2161,Z2764⟩⟩⟩,⟨⟨⟨⟨(R u70 (R u65 Z62 65) 70),Z2791,(R u70 (R u65 Z62 65) 70),(R u70 (R u65 Z62 65) 70)⟩,⟨(R Z896 u81 81),Z3872,(R Z896 u81 81),(R Z896 u81 81)⟩,Z1522,Z2214⟩,⟨⟨(R u71 (R u70 Z343 70) 71),Z2891,(R u71 (R u70 Z343 70) 71),(R u71 (R u70 Z343 70) 71)⟩,⟨Z1039,Z3967,Z1039,Z1039⟩,Z1622,Z2362⟩,⟨⟨Z521,Z3231,Z521,Z521⟩,⟨(R u121 Z1246 121),Z4039,(R u121 Z1246 121),(R u121 Z1246 121)⟩,(R Z1823 u164 164),(R (R Z2537 u81 81) u97 97)⟩,⟨⟨(R u70 Z670 70),Z3470,(R u70 Z670 70),(R u70 Z670 70)⟩,⟨(R u60 Z1391 60),Z4116,(R u60 Z1391 60),(R u60 Z1391 60)⟩,(R u71 Z1997 71),(R u60 Z2664 60)⟩⟩,⟨⟨⟨Z163,Z2810,Z163,Z163⟩,⟨Z929,Z3912,Z929,Z929⟩,Z1540,(R u60 Z2239 60)⟩,⟨⟨Z417,Z2909,Z417,Z417⟩,⟨(R u70 Z1093 70),Z3985,(R u70 Z1093 70),(R u70 Z1093 70)⟩,Z1696,Z2399⟩,⟨⟨Z554,(R Z3263 u125 125),Z554,Z554⟩,⟨Z1306,Z4058,Z1306,Z1306⟩,Z1848,Z2586⟩,⟨⟨(R u71 Z714 71),Z3545,(R u71 Z714 71),(R u71 Z714 71)⟩,⟨(R Z1424 u124 124),Z4136,(R Z1424 u124 124),(R Z1424 u124 124)⟩,(R u112 Z2048 112),(R Z2697 u124 124)⟩⟩,⟨⟨⟨(R u70 Z272 70),Z2836,(R u70 Z272 70),(R u70 Z272 70)⟩,⟨(R Z974 u148 148),Z3930,(R Z974 u148 148),(R Z974 u148 148)⟩,Z1569,(R (R Z2298 u41 41) u173 173)⟩,⟨⟨Z454,(R Z3050 u124 124),Z454,Z454⟩,⟨(R u71 Z1142 71),Z4003,(R u71 Z1142 71),(R u71 Z1142 71)⟩,(R Z1743 u97 97),Z2422⟩,⟨⟨Z579,Z3321,Z579,Z579⟩,⟨(R (R (R Z1348 u25 25) u59 59) u155 155),Z4077,(R (R (R Z1348 u25 25) u59 59) u155 155),(R (R (R Z1348 u25 25) u59 59) u155 155)⟩,(R u6 Z1909 6),Z2623⟩,⟨⟨(R u112 Z769 112),Z3645,(R u112 Z769 112),(R u112 Z769 112)⟩,⟨(R Z1478 u125 125),Z4164,(R Z1478 u125 125),(R Z1478 u125 125)⟩,Z2135,(R Z2748 u125 125)⟩⟩,⟨⟨⟨(R u71 Z301 71),Z2858,(R u71 Z301 71),(R u71 Z301 71)⟩,⟨Z990,Z3949,Z990,Z990⟩,Z1589,Z2329⟩,⟨⟨Z486,Z3178,Z486,Z486⟩,⟨Z1178,Z4021,Z1178,Z1178⟩,Z1778,(R u112 Z2474 112)⟩,⟨⟨Z622,Z3385,Z622,Z622⟩,⟨Z1374,Z4096,Z1374,Z1374⟩,(R u70 Z1949 70),Z2647⟩,⟨⟨Z852,Z3752,Z852,Z852⟩,Z1499,(R Z2167 u122 122),Z2768⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z16 1),Z2778,(R u1 Z16 1),(R u1 Z16 1)⟩,⟨Z863,Z3811,Z863,Z863⟩,Z1509,(R (R (R Z2191 u41 41) u59 59) u171 171)⟩,⟨⟨(R u71 Z310 71),Z2875,(R u71 Z310 71),(R u71 Z310 71)⟩,⟨Z996,Z3954,Z996,Z996⟩,(R (R Z1610 u64 64) u160 160),Z2346⟩,⟨⟨Z496,Z3204,Z496,Z496⟩,⟨Z1194,Z4027,Z1194,Z1194⟩,(R Z1796 u97 97),(R u112 Z2480 112)⟩,⟨⟨(R u6 Z641 6),Z3415,(R u6 Z641 6),(R u6 Z641 6)⟩,⟨(R u60 Z1379 60),Z4102,(R u60 Z1379 60),(R u60 Z1379 60)⟩,(R u7 Z1965 7),(R u60 Z2652 60)⟩⟩,⟨⟨⟨(R u7 (R u1 Z89 1) 7),Z2797,(R u7 (R u1 Z89 1) 7),(R u7 (R u1 Z89 1) 7)⟩,⟨Z902,Z3901,Z902,Z902⟩,Z1529,Z2221⟩,⟨⟨(R u1 Z373 1),Z2898,(R u1 Z373 1),(R u1 Z373 1)⟩,⟨(R u6 Z1060 6),Z3972,(R u6 Z1060 6),(R u6 Z1060 6)⟩,Z1631,(R u112 Z2368 112)⟩,⟨⟨Z527,Z3245,Z527,Z527⟩,⟨(R u121 Z1261 121),Z4046,(R u121 Z1261 121),(R u121 Z1261 121)⟩,Z1828,(R (R (R Z2563 u49 49) u58 58) u178 178)⟩,⟨⟨(R u70 Z679 70),Z3489,(R u70 Z679 70),(R u70 Z679 70)⟩,⟨Z1402,Z4122,Z1402,Z1402⟩,(R u71 Z2004 71),Z2676⟩⟩,⟨⟨⟨Z190,Z2815,Z190,Z190⟩,⟨(R Z947 u81 81),Z3917,(R Z947 u81 81),(R Z947 u81 81)⟩,Z1552,(R u112 Z2254 112)⟩,⟨⟨Z428,(R u121 Z2938 121),Z428,Z428⟩,⟨(R u70 Z1102 70),Z3990,(R u70 Z1102 70),(R u70 Z1102 70)⟩,Z1705,(R u112 Z2410 112)⟩,⟨⟨Z564,Z3299,Z564,Z564⟩,⟨(R Z1317 u122 122),Z4064,(R Z1317 u122 122),(R Z1317 u122 122)⟩,Z1860,(R Z2593 u122 122)⟩,⟨⟨(R u71 Z726 71),Z3603,(R u71 Z726 71),(R u71 Z726 71)⟩,⟨Z1455,Z4149,Z1455,Z1455⟩,(R u121 Z2093 121),Z2703⟩⟩,⟨⟨⟨(R u70 Z277 70),Z2841,(R u70 Z277 70),(R u70 Z277 70)⟩,⟨Z979,Z3937,Z979,Z979⟩,Z1575,Z2309⟩,⟨⟨Z466,(R u61 (R u57 Z3116 57) 61),Z466,Z466⟩,⟨(R u71 Z1152 71),Z4008,(R u71 Z1152 71),(R u71 Z1152 71)⟩,Z1749,(R u112 Z2462 112)⟩,⟨⟨(R Z601 u5 5),Z3351,(R Z601 u5 5),(R Z601 u5 5)⟩,⟨Z1355,Z4083,Z1355,Z1355⟩,(R u6 Z1923 6),Z2628⟩,⟨⟨(R u112 Z778 112),Z3665,(R u112 Z778 112),(R u112 Z778 112)⟩,Z1483,(R (R Z2143 u58 58) u170 170),Z2754⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),Z2783,(R u65 Z25 65),(R u65 Z25 65)⟩,⟨Z882,Z3820,Z882,Z882⟩,Z1513,(R (R (R Z2196 u41 41) u59 59) u171 171)⟩,⟨⟨(R u71 (R Z314 u69 69) 71),(R (R Z2883 u64 64) u184 184),(R u71 (R Z314 u69 69) 71),(R u71 (R Z314 u69 69) 71)⟩,⟨Z1000,Z3958,Z1000,Z1000⟩,Z1614,(R Z2353 u48 48)⟩,⟨⟨Z506,(R Z3208 u125 125),Z506,Z506⟩,⟨Z1202,Z4032,Z1202,Z1202⟩,Z1802,(R u112 Z2484 112)⟩,⟨⟨(R u6 Z650 6),Z3425,(R u6 Z650 6),(R u6 Z650 6)⟩,⟨(R u60 Z1384 60),Z4107,(R u60 Z1384 60),(R u60 Z1384 60)⟩,(R u7 Z1976 7),(R u60 Z2656 60)⟩⟩,⟨⟨⟨(R u71 (R u65 Z115 65) 71),Z2803,(R u71 (R u65 Z115 65) 71),(R u71 (R u65 Z115 65) 71)⟩,⟨Z909,Z3905,Z909,Z909⟩,Z1533,(R u60 Z2226 60)⟩,⟨⟨(R u65 Z402 65),Z2902,(R u65 Z402 65),(R u65 Z402 65)⟩,⟨(R u6 Z1073 6),Z3978,(R u6 Z1073 6),(R u6 Z1073 6)⟩,Z1637,Z2374⟩,⟨⟨Z534,Z3255,Z534,Z534⟩,⟨(R (R (R Z1291 u25 25) u58 58) u154 154),Z4050,(R (R (R Z1291 u25 25) u58 58) u154 154),(R (R (R Z1291 u25 25) u58 58) u154 154)⟩,Z1835,Z2568⟩,⟨⟨(R u7 Z691 7),Z3500,(R u7 Z691 7),(R u7 Z691 7)⟩,⟨Z1407,Z4127,Z1407,Z1407⟩,Z2023,Z2683⟩⟩,⟨⟨⟨(R u6 Z258 6),Z2823,(R u6 Z258 6),(R u6 Z258 6)⟩,⟨Z952,Z3921,Z952,Z952⟩,Z1561,(R u112 Z2262 112)⟩,⟨⟨Z437,(R (R (R u121 Z2945 121) u122 122) u125 125),Z437,Z437⟩,⟨(R u7 Z1116 7),Z3994,(R u7 Z1116 7),(R u7 Z1116 7)⟩,Z1716,(R u112 Z2414 112)⟩,⟨⟨Z569,(R u112 Z3306 112),Z569,Z569⟩,⟨(R Z1321 u122 122),Z4068,(R Z1321 u122 122),(R Z1321 u122 122)⟩,Z1881,(R (R (R Z2615 u49 49) u59 59) u179 179)⟩,⟨⟨(R u71 Z732 71),Z3613,(R u71 Z732 71),(R u71 Z732 71)⟩,⟨Z1460,Z4154,Z1460,Z1460⟩,(R u121 Z2106 121),Z2733⟩⟩,⟨⟨⟨(R u7 Z285 7),Z2846,(R u7 Z285 7),(R u7 Z285 7)⟩,⟨Z983,Z3942,Z983,Z983⟩,Z1581,Z2317⟩,⟨⟨Z473,(R u61 (R u57 Z3123 57) 61),Z473,Z473⟩,⟨Z1158,Z4014,Z1158,Z1158⟩,Z1757,(R u112 Z2466 112)⟩,⟨⟨Z609,Z3373,Z609,Z609⟩,⟨Z1365,Z4088,Z1365,Z1365⟩,(R u70 Z1935 70),Z2640⟩,⟨⟨(R u1 Z795 1),Z3692,(R u1 Z795 1),(R u1 Z795 1)⟩,Z1487,Z2154,Z2758⟩⟩⟩,⟨⟨⟨⟨(R u6 (R u1 Z40 1) 6),Z2787,(R u6 (R u1 Z40 1) 6),(R u6 (R u1 Z40 1) 6)⟩,⟨(R Z892 u81 81),Z3865,(R Z892 u81 81),(R Z892 u81 81)⟩,Z1518,Z2203⟩,⟨⟨(R u7 (R u6 Z318 6) 7),Z2888,(R u7 (R u6 Z318 6) 7),(R u7 (R u6 Z318 6) 7)⟩,⟨Z1004,Z3962,Z1004,Z1004⟩,Z1619,(R u112 Z2359 112)⟩,⟨⟨Z513,(R u61 Z3225 61),Z513,Z513⟩,⟨Z1212,Z4036,Z1212,Z1212⟩,(R Z1820 u164 164),(R u121 Z2516 121)⟩,⟨⟨(R u70 Z664 70),Z3445,(R u70 Z664 70),(R u70 Z664 70)⟩,⟨(R u60 Z1388 60),Z4112,(R u60 Z1388 60),(R u60 Z1388 60)⟩,(R u71 Z1991 71),Z2660⟩⟩,⟨⟨⟨Z141,Z2807,Z141,Z141⟩,⟨Z919,Z3909,Z919,Z919⟩,Z1537,(R u60 Z2233 60)⟩,⟨⟨(R u65 Z409 65),Z2906,(R u65 Z409 65),(R u65 Z409 65)⟩,⟨(R u70 Z1086 70),Z3982,(R u70 Z1086 70),(R u70 Z1086 70)⟩,(R (R (R Z1661 u41 41) u49 49) u161 161),Z2394⟩,⟨⟨(R Z551 u140 140),(R Z3259 u125 125),(R Z551 u140 140),(R Z551 u140 140)⟩,⟨Z1296,Z4054,Z1296,Z1296⟩,Z1842,Z2579⟩,⟨⟨(R u7 Z703 7),Z3517,(R u7 Z703 7),(R u7 Z703 7)⟩,⟨Z1415,Z4133,Z1415,Z1415⟩,(R u112 Z2042 112),Z2692⟩⟩,⟨⟨⟨(R u6 Z263 6),Z2833,(R u6 Z263 6),(R u6 Z263 6)⟩,⟨Z963,Z3927,Z963,Z963⟩,Z1565,Z2276⟩,⟨⟨Z450,(R u121 Z3039 121),Z450,Z450⟩,⟨(R u7 Z1129 7),Z3998,(R u7 Z1129 7),(R u7 Z1129 7)⟩,Z1736,Z2419⟩,⟨⟨Z576,Z3318,Z576,Z576⟩,⟨(R (R (R Z1345 u25 25) u59 59) u155 155),Z4073,(R (R (R Z1345 u25 25) u59 59) u155 155),(R (R (R Z1345 u25 25) u59 59) u155 155)⟩,(R (R Z1901 u69 69) u97 97),(R (R Z2619 u59 59) u179 179)⟩,⟨⟨Z751,Z3641,Z751,Z751⟩,⟨Z1468,Z4160,Z1468,Z1468⟩,Z2128,Z2742⟩⟩,⟨⟨⟨(R u7 Z296 7),Z2855,(R u7 Z296 7),(R u7 Z296 7)⟩,⟨Z987,Z3946,Z987,Z987⟩,Z1585,(R Z2326 u125 125)⟩,⟨⟨Z480,(R u61 Z3166 61),Z480,Z480⟩,⟨Z1172,Z4018,Z1172,Z1172⟩,Z1768,(R u112 Z2470 112)⟩,⟨⟨Z616,Z3380,Z616,Z616⟩,⟨Z1371,Z4092,Z1371,Z1371⟩,(R u70 Z1944 70),Z2644⟩,⟨⟨Z847,Z3746,Z847,Z847⟩,Z1494,(R Z2164 u122 122),Z2765⟩⟩⟩,⟨⟨⟨⟨(R u70 (R u65 Z66 65) 70),Z2792,(R u70 (R u65 Z66 65) 70),(R u70 (R u65 Z66 65) 70)⟩,⟨Z897,Z3896,Z897,Z897⟩,Z1523,Z2217⟩,⟨⟨(R u71 (R u70 Z344 70) 71),Z2892,(R u71 (R u70 Z344 70) 71),(R u71 (R u70 Z344 70) 71)⟩,⟨Z1045,Z3968,Z1045,Z1045⟩,Z1623,Z2363⟩,⟨⟨Z522,(R (R (R Z3236 u59 59) u64 64) u191 191),Z522,Z522⟩,⟨(R u121 Z1249 121),Z4041,(R u121 Z1249 121),(R u121 Z1249 121)⟩,(R Z1824 u164 164),Z2541⟩,⟨⟨(R u70 Z673 70),Z3471,(R u70 Z673 70),(R u70 Z673 70)⟩,⟨Z1392,Z4117,Z1392,Z1392⟩,(R u71 Z1999 71),(R u60 Z2665 60)⟩⟩,⟨⟨⟨Z164,Z2811,Z164,Z164⟩,⟨Z931,Z3913,Z931,Z931⟩,Z1541,(R u60 Z2243 60)⟩,⟨⟨Z421,Z2910,Z421,Z421⟩,⟨(R u70 Z1095 70),Z3986,(R u70 Z1095 70),(R u70 Z1095 70)⟩,Z1698,Z2401⟩,⟨⟨Z556,Z3292,Z556,Z556⟩,⟨Z1307,Z4059,Z1307,Z1307⟩,Z1849,(R Z2588 u122 122)⟩,⟨⟨(R u71 Z717 71),Z3546,(R u71 Z717 71),(R u71 Z717 71)⟩,⟨(R Z1426 u124 124),Z4138,(R Z1426 u124 124),(R Z1426 u124 124)⟩,Z2049,(R Z2698 u124 124)⟩⟩,⟨⟨⟨(R u70 Z273 70),Z2837,(R u70 Z273 70),(R u70 Z273 70)⟩,⟨(R Z975 u148 148),Z3931,(R Z975 u148 148),(R Z975 u148 148)⟩,Z1570,Z2303⟩,⟨⟨Z457,(R u61 (R u57 Z3106 57) 61),Z457,Z457⟩,⟨(R u71 Z1144 71),Z4004,(R u71 Z1144 71),(R u71 Z1144 71)⟩,(R Z1744 u97 97),Z2424⟩,⟨⟨Z580,Z3323,Z580,Z580⟩,⟨Z1349,Z4078,Z1349,Z1349⟩,(R u6 Z1915 6),Z2624⟩,⟨⟨Z771,Z3649,Z771,Z771⟩,⟨(R Z1479 u125 125),Z4167,(R Z1479 u125 125),(R Z1479 u125 125)⟩,(R (R (R Z2138 u41 41) u58 58) u170 170),(R Z2750 u125 125)⟩⟩,⟨⟨⟨(R u71 Z302 71),Z2859,(R u71 Z302 71),(R u71 Z302 71)⟩,⟨Z991,Z3950,Z991,Z991⟩,Z1590,Z2334⟩,⟨⟨Z487,(R (R (R Z3184 u58 58) u64 64) u190 190),Z487,Z487⟩,⟨Z1181,Z4022,Z1181,Z1181⟩,Z1780,(R u112 Z2475 112)⟩,⟨⟨Z625,Z3386,Z625,Z625⟩,⟨Z1375,Z4097,Z1375,Z1375⟩,(R u70 Z1950 70),Z2648⟩,⟨⟨Z854,Z3754,Z854,Z854⟩,Z1500,(R Z2168 u122 122),Z2770⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z17 1),Z2780,(R u1 Z17 1),(R u1 Z17 1)⟩,⟨Z866,Z3816,Z866,Z866⟩,Z1510,(R (R (R Z2193 u41 41) u59 59) u171 171)⟩,⟨⟨(R u71 Z311 71),(R (R Z2880 u64 64) u184 184),(R u71 Z311 71),(R u71 Z311 71)⟩,⟨Z997,Z3955,Z997,Z997⟩,(R (R Z1611 u64 64) u160 160),Z2348⟩,⟨⟨Z501,(R (R Z3205 u122 122) u125 125),Z501,Z501⟩,⟨Z1196,Z4028,Z1196,Z1196⟩,(R Z1798 u97 97),(R u112 Z2481 112)⟩,⟨⟨(R u6 Z644 6),Z3417,(R u6 Z644 6),(R u6 Z644 6)⟩,⟨Z1380,Z4103,Z1380,Z1380⟩,(R u7 Z1967 7),Z2653⟩⟩,⟨⟨⟨(R u7 (R u1 Z99 1) 7),Z2800,(R u7 (R u1 Z99 1) 7),(R u7 (R u1 Z99 1) 7)⟩,⟨Z903,Z3902,Z903,Z903⟩,Z1530,Z2222⟩,⟨⟨(R (R (R Z391 u25 25) u41 41) u137 137),Z2899,(R (R (R Z391 u25 25) u41 41) u137 137),(R (R (R Z391 u25 25) u41 41) u137 137)⟩,⟨(R u6 Z1063 6),Z3975,(R u6 Z1063 6),(R u6 Z1063 6)⟩,Z1634,(R u112 Z2369 112)⟩,⟨⟨Z528,Z3246,Z528,Z528⟩,⟨(R Z1263 u81 81),Z4047,(R Z1263 u81 81),(R Z1263 u81 81)⟩,Z1829,(R (R (R Z2565 u49 49) u58 58) u178 178)⟩,⟨⟨Z682,Z3491,Z682,Z682⟩,⟨Z1403,Z4123,Z1403,Z1403⟩,Z2005,Z2677⟩⟩,⟨⟨⟨(R u6 Z255 6),Z2817,(R u6 Z255 6),(R u6 Z255 6)⟩,⟨(R Z948 u81 81),Z3918,(R Z948 u81 81),(R Z948 u81 81)⟩,Z1553,(R u112 Z2256 112)⟩,⟨⟨Z431,(R u121 Z2942 121),Z431,Z431⟩,⟨(R u70 Z1103 70),Z3991,(R u70 Z1103 70),(R u70 Z1103 70)⟩,Z1707,(R u112 Z2411 112)⟩,⟨⟨Z565,(R u112 Z3300 112),Z565,Z565⟩,⟨(R Z1318 u122 122),Z4065,(R Z1318 u122 122),(R Z1318 u122 122)⟩,(R Z1876 u5 5),Z2594⟩,⟨⟨(R u71 Z727 71),Z3606,(R u71 Z727 71),(R u71 Z727 71)⟩,⟨Z1456,Z4151,Z1456,Z1456⟩,(R u121 Z2096 121),Z2729⟩⟩,⟨⟨⟨(R u70 Z278 70),Z2843,(R u70 Z278 70),(R u70 Z278 70)⟩,⟨Z980,Z3938,Z980,Z980⟩,Z1576,Z2311⟩,⟨⟨Z468,(R u61 (R u57 Z3117 57) 61),Z468,Z468⟩,⟨(R u71 Z1153 71),Z4011,(R u71 Z1153 71),(R u71 Z1153 71)⟩,Z1751,(R u112 Z2463 112)⟩,⟨⟨(R Z602 u5 5),Z3352,(R Z602 u5 5),(R Z602 u5 5)⟩,⟨Z1356,Z4084,Z1356,Z1356⟩,(R u6 Z1924 6),Z2632⟩,⟨⟨(R u112 Z781 112),Z3689,(R u112 Z781 112),(R u112 Z781 112)⟩,Z1484,Z2147,Z2755⟩⟩⟩,⟨⟨⟨⟨(R (R (R (R u65 Z34 65) u69 69) u81 81) u97 97),Z2784,(R (R (R (R u65 Z34 65) u69 69) u81 81) u97 97),(R (R (R (R u65 Z34 65) u69 69) u81 81) u97 97)⟩,⟨Z884,Z3823,Z884,Z884⟩,Z1514,Z2197⟩,⟨⟨Z315,(R (R Z2884 u64 64) u184 184),Z315,Z315⟩,⟨Z1001,Z3959,Z1001,Z1001⟩,Z1615,(R u112 Z2356 112)⟩,⟨⟨Z507,(R (R Z3209 u122 122) u125 125),Z507,Z507⟩,⟨Z1204,Z4033,Z1204,Z1204⟩,Z1803,(R u112 Z2485 112)⟩,⟨⟨(R u6 Z651 6),Z3427,(R u6 Z651 6),(R u6 Z651 6)⟩,⟨(R u60 Z1385 60),Z4108,(R u60 Z1385 60),(R u60 Z1385 60)⟩,(R u7 Z1977 7),Z2657⟩⟩,⟨⟨⟨(R u71 (R u65 Z125 65) 71),Z2804,(R u71 (R u65 Z125 65) 71),(R u71 (R u65 Z125 65) 71)⟩,⟨Z911,Z3906,Z911,Z911⟩,Z1534,Z2227⟩,⟨⟨(R u65 Z403 65),Z2903,(R u65 Z403 65),(R u65 Z403 65)⟩,⟨(R u6 Z1074 6),Z3979,(R u6 Z1074 6),(R u6 Z1074 6)⟩,Z1638,Z2380⟩,⟨⟨Z538,Z3256,Z538,Z538⟩,⟨(R (R (R Z1292 u25 25) u58 58) u154 154),Z4051,(R (R (R Z1292 u25 25) u58 58) u154 154),(R (R (R Z1292 u25 25) u58 58) u154 154)⟩,Z1837,Z2570⟩,⟨⟨(R u7 Z694 7),Z3501,(R u7 Z694 7),(R u7 Z694 7)⟩,⟨Z1409,Z4128,Z1409,Z1409⟩,(R Z2033 u48 48),Z2685⟩⟩,⟨⟨⟨(R u6 Z259 6),Z2824,(R u6 Z259 6),(R u6 Z259 6)⟩,⟨Z954,Z3922,Z954,Z954⟩,Z1562,Z2264⟩,⟨⟨Z440,(R u121 Z3036 121),Z440,Z440⟩,⟨(R u7 Z1118 7),Z3995,(R u7 Z1118 7),(R u7 Z1118 7)⟩,Z1730,(R u112 Z2415 112)⟩,⟨⟨Z572,(R u112 Z3310 112),Z572,Z572⟩,⟨Z1322,Z4070,Z1322,Z1322⟩,Z1886,(R (R (R Z2616 u49 49) u59 59) u179 179)⟩,⟨⟨Z735,Z3633,Z735,Z735⟩,⟨Z1462,Z4156,Z1462,Z1462⟩,(R u121 Z2109 121),Z2736⟩⟩,⟨⟨⟨(R u7 Z286 7),Z2847,(R u7 Z286 7),(R u7 Z286 7)⟩,⟨Z984,Z3943,Z984,Z984⟩,Z1582,Z2320⟩,⟨⟨Z474,(R u61 (R u57 Z3124 57) 61),Z474,Z474⟩,⟨Z1163,Z4015,Z1163,Z1163⟩,Z1758,(R u112 Z2467 112)⟩,⟨⟨Z610,Z3375,Z610,Z610⟩,⟨Z1368,Z4089,Z1368,Z1368⟩,(R u70 Z1938 70),Z2641⟩,⟨⟨(R u1 Z798 1),Z3696,(R u1 Z798 1),(R u1 Z798 1)⟩,Z1488,Z2156,Z2759⟩⟩⟩,⟨⟨⟨⟨(R u6 (R u1 Z41 1) 6),Z2788,(R u6 (R u1 Z41 1) 6),(R u6 (R u1 Z41 1) 6)⟩,⟨(R Z894 u81 81),Z3866,(R Z894 u81 81),(R Z894 u81 81)⟩,Z1519,Z2211⟩,⟨⟨(R u7 (R u6 Z319 6) 7),Z2889,(R u7 (R u6 Z319 6) 7),(R u7 (R u6 Z319 6) 7)⟩,⟨(R Z1027 u5 5),Z3965,(R Z1027 u5 5),(R Z1027 u5 5)⟩,Z1620,Z2360⟩,⟨⟨Z516,(R u61 Z3226 61),Z516,Z516⟩,⟨Z1213,Z4037,Z1213,Z1213⟩,(R Z1821 u164 164),(R u121 Z2519 121)⟩,⟨⟨(R u70 Z667 70),Z3446,(R u70 Z667 70),(R u70 Z667 70)⟩,⟨Z1389,Z4113,Z1389,Z1389⟩,(R u71 Z1993 71),(R u60 Z2661 60)⟩⟩,⟨⟨⟨Z161,Z2808,Z161,Z161⟩,⟨Z921,Z3910,Z921,Z921⟩,Z1538,(R u60 Z2237 60)⟩,⟨⟨(R u65 Z411 65),Z2907,(R u65 Z411 65),(R u65 Z411 65)⟩,⟨(R u70 Z1089 70),Z3983,(R u70 Z1089 70),(R u70 Z1089 70)⟩,Z1693,Z2395⟩,⟨⟨(R Z552 u140 140),(R Z3260 u125 125),(R Z552 u140 140),(R Z552 u140 140)⟩,⟨Z1300,Z4056,Z1300,Z1300⟩,Z1846,Z2580⟩,⟨⟨(R u7 Z704 7),Z3521,(R u7 Z704 7),(R u7 Z704 7)⟩,⟨Z1418,Z4134,Z1418,Z1418⟩,Z2043,(R Z2694 u124 124)⟩⟩,⟨⟨⟨(R u6 (R Z264 u5 5) 6),Z2834,(R u6 (R Z264 u5 5) 6),(R u6 (R Z264 u5 5) 6)⟩,⟨(R Z972 u148 148),Z3928,(R Z972 u148 148),(R Z972 u148 148)⟩,Z1566,(R u61 Z2279 61)⟩,⟨⟨Z451,(R u121 Z3040 121),Z451,Z451⟩,⟨(R u7 Z1130 7),Z4001,(R u7 Z1130 7),(R u7 Z1130 7)⟩,(R Z1741 u97 97),Z2420⟩,⟨⟨Z577,Z3319,Z577,Z577⟩,⟨(R (R (R Z1346 u25 25) u59 59) u155 155),Z4075,(R (R (R Z1346 u25 25) u59 59) u155 155),(R (R (R Z1346 u25 25) u59 59) u155 155)⟩,(R (R Z1904 u69 69) u97 97),(R (R (R Z2620 u49 49) u59 59) u179 179)⟩,⟨⟨(R Z761 u48 48),Z3642,(R Z761 u48 48),(R Z761 u48 48)⟩,⟨(R Z1476 u125 125),Z4161,(R Z1476 u125 125),(R Z1476 u125 125)⟩,Z2130,Z2745⟩⟩,⟨⟨⟨(R u7 Z297 7),Z2856,(R u7 Z297 7),(R u7 Z297 7)⟩,⟨Z988,Z3947,Z988,Z988⟩,Z1586,(R Z2327 u125 125)⟩,⟨⟨Z481,(R u61 Z3167 61),Z481,Z481⟩,⟨Z1174,Z4019,Z1174,Z1174⟩,Z1769,(R u112 Z2471 112)⟩,⟨⟨Z618,Z3382,Z618,Z618⟩,⟨Z1372,Z4093,Z1372,Z1372⟩,(R u70 Z1946 70),Z2645⟩,⟨⟨Z849,Z3749,Z849,Z849⟩,Z1496,Z2165,Z2766⟩⟩⟩,⟨⟨⟨⟨(R u70 (R u65 Z67 65) 70),Z2793,(R u70 (R u65 Z67 65) 70),(R u70 (R u65 Z67 65) 70)⟩,⟨Z898,Z3897,Z898,Z898⟩,Z1525,Z2218⟩,⟨⟨(R u71 (R u70 Z345 70) 71),Z2895,(R u71 (R u70 Z345 70) 71),(R u71 (R u70 Z345 70) 71)⟩,⟨(R (R Z1051 u69 69) u81 81),Z3969,(R (R Z1051 u69 69) u81 81),(R (R Z1051 u69 69) u81 81)⟩,Z1626,Z2365⟩,⟨⟨Z524,Z3242,Z524,Z524⟩,⟨(R u121 Z1252 121),Z4042,(R u121 Z1252 121),(R u121 Z1252 121)⟩,(R Z1825 u164 164),Z2557⟩,⟨⟨(R u70 Z674 70),Z3472,(R u70 Z674 70),(R u70 Z674 70)⟩,⟨(R u60 Z1393 60),Z4118,(R u60 Z1393 60),(R u60 Z1393 60)⟩,(R u71 Z2000 71),Z2666⟩⟩,⟨⟨⟨Z187,Z2812,Z187,Z187⟩,⟨Z933,Z3914,Z933,Z933⟩,Z1543,(R u112 Z2250 112)⟩,⟨⟨Z424,Z2911,Z424,Z424⟩,⟨(R u70 Z1097 70),Z3987,(R u70 Z1097 70),(R u70 Z1097 70)⟩,Z1699,(R Z2404 u48 48)⟩,⟨⟨Z559,(R u112 Z3293 112),Z559,Z559⟩,⟨Z1309,Z4061,Z1309,Z1309⟩,Z1850,(R Z2589 u122 122)⟩,⟨⟨(R u71 Z720 71),Z3550,(R u71 Z720 71),(R u71 Z720 71)⟩,⟨(R Z1427 u124 124),Z4139,(R Z1427 u124 124),(R Z1427 u124 124)⟩,(R u112 Z2051 112),(R Z2699 u124 124)⟩⟩,⟨⟨⟨(R u70 Z274 70),Z2838,(R u70 Z274 70),(R u70 Z274 70)⟩,⟨(R Z976 u148 148),Z3932,(R Z976 u148 148),(R Z976 u148 148)⟩,Z1571,Z2304⟩,⟨⟨Z459,(R u61 (R u57 Z3110 57) 61),Z459,Z459⟩,⟨(R u71 Z1146 71),Z4005,(R u71 Z1146 71),(R u71 Z1146 71)⟩,Z1745,Z2425⟩,⟨⟨Z587,Z3326,Z587,Z587⟩,⟨Z1350,Z4079,Z1350,Z1350⟩,(R u6 Z1918 6),Z2625⟩,⟨⟨(R u112 Z772 112),Z3651,(R u112 Z772 112),(R u112 Z772 112)⟩,(R Z1480 u125 125),(R (R (R Z2140 u41 41) u58 58) u170 170),(R Z2751 u125 125)⟩⟩,⟨⟨⟨(R u71 Z303 71),Z2862,(R u71 Z303 71),(R u71 Z303 71)⟩,⟨Z992,Z3951,Z992,Z992⟩,Z1595,Z2335⟩,⟨⟨Z490,Z3198,Z490,Z490⟩,⟨Z1184,Z4023,Z1184,Z1184⟩,Z1789,(R u112 Z2476 112)⟩,⟨⟨(R Z627 u69 69),Z3388,(R Z627 u69 69),(R Z627 u69 69)⟩,⟨Z1376,Z4098,Z1376,Z1376⟩,(R u70 Z1951 70),(R u60 Z2649 60)⟩,⟨⟨Z856,Z3756,Z856,Z856⟩,Z1505,(R Z2169 u122 122),Z2771⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R (R u1 Z18 1) u5 5),Z2781,(R (R u1 Z18 1) u5 5),(R (R u1 Z18 1) u5 5)⟩,⟨Z868,Z3817,Z868,Z868⟩,Z1511,(R (R (R Z2194 u41 41) u59 59) u171 171)⟩,⟨⟨(R u71 Z312 71),(R (R Z2881 u64 64) u184 184),(R u71 Z312 71),(R u71 Z312 71)⟩,⟨Z998,Z3956,Z998,Z998⟩,(R (R Z1612 u64 64) u160 160),(R Z2351 u48 48)⟩,⟨⟨Z503,(R (R Z3206 u122 122) u125 125),Z503,Z503⟩,⟨Z1198,Z4030,Z1198,Z1198⟩,Z1799,(R u112 Z2482 112)⟩,⟨⟨(R u6 Z647 6),Z3422,(R u6 Z647 6),(R u6 Z647 6)⟩,⟨Z1381,Z4104,Z1381,Z1381⟩,(R u7 Z1968 7),Z2654⟩⟩,⟨⟨⟨(R u7 (R u1 Z100 1) 7),Z2801,(R u7 (R u1 Z100 1) 7),(R u7 (R u1 Z100 1) 7)⟩,⟨Z905,Z3903,Z905,Z905⟩,Z1531,Z2223⟩,⟨⟨(R u65 Z396 65),Z2900,(R u65 Z396 65),(R u65 Z396 65)⟩,⟨(R u6 Z1069 6),Z3976,(R u6 Z1069 6),(R u6 Z1069 6)⟩,Z1635,(R u112 Z2371 112)⟩,⟨⟨Z529,Z3247,Z529,Z529⟩,⟨Z1269,Z4048,Z1269,Z1269⟩,Z1831,(R (R (R Z2566 u49 49) u58 58) u178 178)⟩,⟨⟨Z686,Z3495,Z686,Z686⟩,⟨Z1404,Z4125,Z1404,Z1404⟩,Z2011,Z2679⟩⟩,⟨⟨⟨(R u6 Z256 6),Z2818,(R u6 Z256 6),(R u6 Z256 6)⟩,⟨(R Z950 u81 81),Z3919,(R Z950 u81 81),(R Z950 u81 81)⟩,Z1558,Z2258⟩,⟨⟨Z433,(R u121 Z2943 121),Z433,Z433⟩,⟨Z1105,Z3992,Z1105,Z1105⟩,Z1710,(R u112 Z2412 112)⟩,⟨⟨Z567,(R u112 Z3304 112),Z567,Z567⟩,⟨(R Z1319 u122 122),Z4066,(R Z1319 u122 122),(R Z1319 u122 122)⟩,(R Z1878 u5 5),Z2604⟩,⟨⟨(R u71 Z729 71),Z3610,(R u71 Z729 71),(R u71 Z729 71)⟩,⟨Z1457,Z4152,Z1457,Z1457⟩,(R u121 Z2100 121),Z2730⟩⟩,⟨⟨⟨(R u70 Z279 70),Z2844,(R u70 Z279 70),(R u70 Z279 70)⟩,⟨Z981,Z3940,Z981,Z981⟩,Z1578,Z2313⟩,⟨⟨Z469,(R u61 (R u57 Z3118 57) 61),Z469,Z469⟩,⟨(R u71 Z1155 71),Z4012,(R u71 Z1155 71),(R u71 Z1155 71)⟩,Z1752,(R u112 Z2464 112)⟩,⟨⟨(R Z604 u5 5),Z3353,(R Z604 u5 5),(R Z604 u5 5)⟩,⟨Z1359,Z4085,Z1359,Z1359⟩,(R u6 Z1925 6),Z2637⟩,⟨⟨(R u112 Z784 112),Z3690,(R u112 Z784 112),(R u112 Z784 112)⟩,Z1485,Z2148,Z2756⟩⟩⟩,⟨⟨⟨⟨Z35,Z2785,Z35,Z35⟩,⟨Z886,Z3825,Z886,Z886⟩,Z1516,Z2200⟩,⟨⟨(R u7 (R u6 Z316 6) 7),(R (R Z2885 u64 64) u184 184),(R u7 (R u6 Z316 6) 7),(R u7 (R u6 Z316 6) 7)⟩,⟨Z1002,Z3960,Z1002,Z1002⟩,Z1616,(R u112 Z2357 112)⟩,⟨⟨Z510,(R Z3210 u122 122),Z510,Z510⟩,⟨Z1207,Z4034,Z1207,Z1207⟩,Z1804,(R u112 Z2486 112)⟩,⟨⟨(R u6 Z653 6),Z3441,(R u6 Z653 6),(R u6 Z653 6)⟩,⟨Z1386,Z4109,Z1386,Z1386⟩,(R u7 Z1978 7),(R u60 Z2658 60)⟩⟩,⟨⟨⟨(R u71 (R u65 Z126 65) 71),Z2805,(R u71 (R u65 Z126 65) 71),(R u71 (R u65 Z126 65) 71)⟩,⟨Z913,Z3907,Z913,Z913⟩,Z1535,(R u60 Z2231 60)⟩,⟨⟨(R u65 Z405 65),Z2904,(R u65 Z405 65),(R u65 Z405 65)⟩,⟨(R u6 Z1076 6),Z3980,(R u6 Z1076 6),(R u6 Z1076 6)⟩,Z1639,Z2382⟩,⟨⟨Z540,Z3257,Z540,Z540⟩,⟨(R (R (R Z1293 u25 25) u58 58) u154 154),Z4052,(R (R (R Z1293 u25 25) u58 58) u154 154),(R (R (R Z1293 u25 25) u58 58) u154 154)⟩,Z1839,Z2571⟩,⟨⟨(R u7 Z695 7),Z3505,(R u7 Z695 7),(R u7 Z695 7)⟩,⟨Z1412,Z4130,Z1412,Z1412⟩,(R Z2035 u48 48),Z2686⟩⟩,⟨⟨⟨(R u6 Z261 6),Z2830,(R u6 Z261 6),(R u6 Z261 6)⟩,⟨Z957,Z3925,Z957,Z957⟩,Z1563,(R u112 Z2267 112)⟩,⟨⟨Z442,(R u121 Z3037 121),Z442,Z442⟩,⟨(R u7 Z1120 7),Z3996,(R u7 Z1120 7),(R u7 Z1120 7)⟩,Z1731,(R u112 Z2416 112)⟩,⟨⟨Z574,(R Z3312 u124 124),Z574,Z574⟩,⟨Z1339,Z4071,Z1339,Z1339⟩,Z1892,(R (R Z2617 u49 49) u179 179)⟩,⟨⟨Z739,Z3635,Z739,Z739⟩,⟨Z1465,Z4157,Z1465,Z1465⟩,(R Z2112 u97 97),Z2738⟩⟩,⟨⟨⟨(R u7 Z287 7),Z2849,(R u7 Z287 7),(R u7 Z287 7)⟩,⟨Z985,Z3944,Z985,Z985⟩,Z1583,(R Z2323 u125 125)⟩,⟨⟨Z477,(R u61 Z3129 61),Z477,Z477⟩,⟨Z1168,Z4016,Z1168,Z1168⟩,Z1760,(R u112 Z2468 112)⟩,⟨⟨Z612,Z3376,Z612,Z612⟩,⟨Z1369,Z4090,Z1369,Z1369⟩,(R u70 Z1940 70),Z2642⟩,⟨⟨(R (R (R Z814 u25 25) u49 49) u145 145),Z3743,(R (R (R Z814 u25 25) u49 49) u145 145),(R (R (R Z814 u25 25) u49 49) u145 145)⟩,Z1492,Z2158,Z2760⟩⟩⟩,⟨⟨⟨⟨(R u6 (R u1 Z42 1) 6),Z2790,(R u6 (R u1 Z42 1) 6),(R u6 (R u1 Z42 1) 6)⟩,⟨(R Z895 u81 81),Z3868,(R Z895 u81 81),(R Z895 u81 81)⟩,Z1520,Z2213⟩,⟨⟨(R u71 (R u70 Z342 70) 71),Z2890,(R u71 (R u70 Z342 70) 71),(R u71 (R u70 Z342 70) 71)⟩,⟨Z1034,Z3966,Z1034,Z1034⟩,Z1621,Z2361⟩,⟨⟨Z519,(R u61 Z3227 61),Z519,Z519⟩,⟨Z1214,Z4038,Z1214,Z1214⟩,(R Z1822 u164 164),(R u121 Z2525 121)⟩,⟨⟨(R u70 Z668 70),Z3469,(R u70 Z668 70),(R u70 Z668 70)⟩,⟨(R u60 Z1390 60),Z4114,(R u60 Z1390 60),(R u60 Z1390 60)⟩,(R u71 Z1994 71),(R u60 Z2662 60)⟩⟩,⟨⟨⟨Z162,Z2809,Z162,Z162⟩,⟨Z924,Z3911,Z924,Z924⟩,Z1539,Z2238⟩,⟨⟨(R u65 Z412 65),Z2908,(R u65 Z412 65),(R u65 Z412 65)⟩,⟨(R u70 Z1091 70),Z3984,(R u70 Z1091 70),(R u70 Z1091 70)⟩,Z1695,Z2396⟩,⟨⟨(R Z553 u140 140),(R Z3261 u125 125),(R Z553 u140 140),(R Z553 u140 140)⟩,⟨Z1301,Z4057,Z1301,Z1301⟩,Z1847,Z2583⟩,⟨⟨(R u7 Z706 7),Z3524,(R u7 Z706 7),(R u7 Z706 7)⟩,⟨(R Z1423 u124 124),Z4135,(R Z1423 u124 124),(R Z1423 u124 124)⟩,(R u112 Z2045 112),(R Z2695 u124 124)⟩⟩,⟨⟨⟨(R u70 Z271 70),Z2835,(R u70 Z271 70),(R u70 Z271 70)⟩,⟨(R Z973 u148 148),Z3929,(R Z973 u148 148),(R Z973 u148 148)⟩,Z1567,(R u61 Z2286 61)⟩,⟨⟨Z453,(R u121 Z3041 121),Z453,Z453⟩,⟨(R u71 Z1139 71),Z4002,(R u71 Z1139 71),(R u71 Z1139 71)⟩,(R Z1742 u97 97),Z2421⟩,⟨⟨Z578,Z3320,Z578,Z578⟩,⟨(R (R Z1347 u59 59) u155 155),Z4076,(R (R Z1347 u59 59) u155 155),(R (R Z1347 u59 59) u155 155)⟩,Z1905,Z2621⟩,⟨⟨(R Z763 u48 48),Z3644,(R Z763 u48 48),(R Z763 u48 48)⟩,⟨(R Z1477 u125 125),Z4163,(R Z1477 u125 125),(R Z1477 u125 125)⟩,Z2132,(R Z2747 u125 125)⟩⟩,⟨⟨⟨(R u7 (R Z298 u5 5) 7),Z2857,(R u7 (R Z298 u5 5) 7),(R u7 (R Z298 u5 5) 7)⟩,⟨Z989,Z3948,Z989,Z989⟩,Z1587,(R Z2328 u125 125)⟩,⟨⟨Z484,(R u61 Z3168 61),Z484,Z484⟩,⟨Z1176,Z4020,Z1176,Z1176⟩,Z1777,(R u112 Z2473 112)⟩,⟨⟨Z619,Z3384,Z619,Z619⟩,⟨Z1373,Z4095,Z1373,Z1373⟩,(R u70 Z1947 70),Z2646⟩,⟨⟨Z850,Z3750,Z850,Z850⟩,Z1497,(R Z2166 u122 122),Z2767⟩⟩⟩,⟨⟨⟨⟨(R u70 (R u65 Z68 65) 70),Z2794,(R u70 (R u65 Z68 65) 70),(R u70 (R u65 Z68 65) 70)⟩,⟨Z899,Z3898,Z899,Z899⟩,Z1526,Z2219⟩,⟨⟨Z368,Z2896,Z368,Z368⟩,⟨(R (R Z1053 u69 69) u81 81),Z3970,(R (R Z1053 u69 69) u81 81),(R (R Z1053 u69 69) u81 81)⟩,Z1628,(R u112 Z2366 112)⟩,⟨⟨Z525,Z3243,Z525,Z525⟩,⟨(R u121 Z1255 121),Z4043,(R u121 Z1255 121),(R u121 Z1255 121)⟩,Z1826,Z2560⟩,⟨⟨(R u70 Z676 70),Z3473,(R u70 Z676 70),(R u70 Z676 70)⟩,⟨(R u60 Z1394 60),Z4119,(R u60 Z1394 60),(R u60 Z1394 60)⟩,(R u71 Z2002 71),(R u60 Z2667 60)⟩⟩,⟨⟨⟨Z188,Z2813,Z188,Z188⟩,⟨Z942,Z3915,Z942,Z942⟩,Z1544,Z2251⟩,⟨⟨Z425,(R u121 Z2936 121),Z425,Z425⟩,⟨(R u70 Z1099 70),Z3988,(R u70 Z1099 70),(R u70 Z1099 70)⟩,Z1701,(R Z2406 u48 48)⟩,⟨⟨Z561,Z3294,Z561,Z561⟩,⟨Z1312,Z4062,Z1312,Z1312⟩,Z1851,(R Z2591 u122 122)⟩,⟨⟨(R u71 Z721 71),Z3551,(R u71 Z721 71),(R u71 Z721 71)⟩,⟨Z1428,Z4147,Z1428,Z1428⟩,(R u112 Z2054 112),Z2700⟩⟩,⟨⟨⟨(R u70 Z275 70),Z2839,(R u70 Z275 70),(R u70 Z275 70)⟩,⟨(R Z977 u148 148),Z3935,(R Z977 u148 148),(R Z977 u148 148)⟩,Z1572,Z2306⟩,⟨⟨Z460,(R u61 (R u57 Z3111 57) 61),Z460,Z460⟩,⟨(R u71 Z1148 71),Z4006,(R u71 Z1148 71),(R u71 Z1148 71)⟩,Z1746,Z2427⟩,⟨⟨Z590,Z3327,Z590,Z590⟩,⟨Z1353,Z4080,Z1353,Z1353⟩,(R u6 Z1920 6),Z2626⟩,⟨⟨(R u112 Z775 112),Z3661,(R u112 Z775 112),(R u112 Z775 112)⟩,Z1481,(R (R (R Z2141 u41 41) u58 58) u170 170),(R Z2752 u125 125)⟩⟩,⟨⟨⟨(R u71 Z308 71),Z2863,(R u71 Z308 71),(R u71 Z308 71)⟩,⟨Z993,Z3952,Z993,Z993⟩,Z1601,Z2336⟩,⟨⟨Z493,Z3199,Z493,Z493⟩,⟨Z1186,Z4025,Z1186,Z1186⟩,(R Z1794 u97 97),(R u112 Z2477 112)⟩,⟨⟨(R Z628 u69 69),Z3390,(R Z628 u69 69),(R Z628 u69 69)⟩,⟨Z1377,Z4100,Z1377,Z1377⟩,Z1952,Z2650⟩,⟨⟨Z858,Z3757,Z858,Z858⟩,Z1506,Z2170,Z2776⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p2176902 ok2176902)
