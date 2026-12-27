import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H3_R1_H4_R1_H4_R1_H3_R1_H2_R1_H1_R1_H1_R1_H2_R1_H2_R1_H2_R1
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
private def s2132160 : Store4 := (node (node (node (node (node (node (lf 548883) (lf 3195245) (lf 548883) (lf 548883)) (lf 15772016811) (lf 126457663258823) (lf 9076843046387410583718)) (node (node (lf 46732801122323) (lf 14228267092) (lf 46732801122323) (lf 46732801122323)) (lf 32989107363876) (lf 7449731143) (lf 62129856929895)) (node (node (lf 120409073901723) (lf 116560447045686) (lf 120409073901723) (lf 120409073901723)) (lf 4228358203) (lf 123709622509769) (lf 16577650871)) (node (node (lf 29140078370853) (lf 131956025983066) (lf 29140078370853) (lf 29140078370853)) (lf 140200551866543) (lf 123710025162959) (lf 3326221))) (node (node (node (lf 92369178460297) (lf 12080021509) (lf 92369178460297) (lf 92369178460297)) (lf 15906218155) (lf 119311039013063) (lf 136904835899561)) (node (node (lf 47830433718291) (lf 16644186232) (lf 47830433718291) (lf 47830433718291)) (lf 30790016876566) (lf 114912858317001) (lf 132507192090799)) (node (node (lf 10805813397) (lf 125356808634426) (lf 10805813397) (lf 10805813397)) (lf 35738222026797) (lf 6241869851) (lf 1941693)) (node (node (lf 1026919682631073957) (lf 136354877866086) (lf 1026919682631073957) (lf 1026919682631073957)) (lf 292768064666533920) (lf 15101321437) (lf 3277083))) (node (node (node (lf 1679517) (lf 10200743943) (lf 1679517) (lf 1679517)) (lf 12819243183) (lf 1663051) (lf 130307900137643)) (node (node (lf 117659959279767) (lf 139648178307096) (lf 117659959279767) (lf 117659959279767)) (lf 31339772813337) (lf 5704810516) (lf 9372026984762097385646)) (node (node (lf 10805829787) (lf 139650862661696) (lf 10805829787) (lf 10805829787)) (lf 12685107357) (lf 51133398294605) (lf 2089209)) (node (lf 127005875364007) (lf 46734412161093) (lf 59930162274341) (lf 3309867))) (node (node (node (lf 1187857) (lf 17046683655) (lf 1187857) (lf 1187857)) (lf 91882494582086001678942224) (lf 7315628109) (lf 13429720636300764741676)) (node (node (lf 119307280490633) (lf 102266661453876) (lf 119307280490633) (lf 119307280490633)) (lf 106115288719541) (lf 6308945990) (lf 16175145169)) (node (node (lf 123705863954585) (lf 128657088397396) (lf 123705863954585) (lf 123705863954585)) (lf 69823350956079) (lf 15101304989) (lf 3195139)) (node (lf 128105521225897) (lf 47833655337027) (lf 1062975421309026468) (lf 3227975)))) (node (node (node (node (lf 303109) (lf 3211631) (lf 303109) (lf 303109)) (lf 1417261) (lf 44535120453701) (lf 136904835916005)) (node (node (lf 46732801187861) (lf 14630920282) (lf 46732801187861) (lf 46732801187861)) (lf 270246767524872212) (lf 16040730831) (lf 69826572574823)) (node (node (lf 1286173) (lf 125356540198966) (lf 1286173) (lf 1286173)) (lf 105016045559979) (lf 136904298930389) (lf 16712016089)) (node (node (lf 10773132750418941878276) (lf 15436873830) (lf 10773132750418941878276) (lf 10773132750418941878276)) (lf 7084410014100092207262) (lf 140202833862815) (lf 3260687))) (node (node (node (lf 368657) (lf 13422362629) (lf 368657) (lf 368657)) (lf 12684992677) (lf 119311039013061) (lf 136904835670185)) (node (node (lf 30238650327059) (lf 98966247473176) (lf 30238650327059) (lf 30238650327059)) (lf 135802505339063) (lf 132505178579145) (lf 140203907735759)) (node (node (lf 14832345237) (lf 136351925076026) (lf 14832345237) (lf 14832345237)) (lf 35738221977645) (lf 121510733439131) (lf 8523735135)) (node (node (lf 56628540203047) (lf 139653681234026) (lf 56628540203047) (lf 56628540203047)) (lf 12953575585) (lf 15101305049) (lf 3293473))) (node (node (node (lf 385041) (lf 12482723847) (lf 385041) (lf 385041)) (lf 16040452267) (lf 129207314784459) (lf 1071986469458690218)) (node (node (lf 18143619768329) (lf 105564391079976) (lf 18143619768329) (lf 18143619768329)) (lf 66524816023607) (lf 119311307530389) (lf 62129856716849)) (node (node (lf 10671579287) (lf 15034024008) (lf 10671579287) (lf 10671579287)) (lf 12953559197) (lf 123709890977997) (lf 17114734817)) (node (lf 22542605918217) (lf 97926090784102505085681668) (lf 59380406452260) (lf 3326257))) (node (node (node (lf 663569) (lf 11275477032) (lf 663569) (lf 663569)) (lf 8855234388183685070992) (lf 15906480331) (lf 130307900350637)) (node (node (lf 7969822190145161576596) (lf 117659824472116) (lf 7969822190145161576596) (lf 7969822190145161576596)) (lf 106115288719513) (lf 119311441748119) (lf 2023603)) (node (node (lf 8265006124671624741008) (lf 119861129461846) (lf 8265006124671624741008) (lf 8265006124671624741008)) (lf 96114251522628260181950494) (lf 1826911) (lf 3318163)) (node (lf 8560118005452542083208) (lf 56630687899719) (lf 7382818886) (lf 3178833)))) (node (node (node (node (lf 319495) (lf 3162491) (lf 319495) (lf 319495)) (lf 4094042157) (lf 43985364631620) (lf 132506789404841)) (node (node (lf 117108525703317) (lf 15302008932) (lf 117108525703317) (lf 117108525703317)) (lf 846777897163571364) (lf 14966972615) (lf 69826572574767)) (node (node (lf 6241394717) (lf 136351656640566) (lf 6241394717) (lf 6241394717)) (lf 105015911211163) (lf 123709622395033) (lf 1040491)) (node (node (lf 15369314469) (lf 17047486590) (lf 15369314469) (lf 15369314469)) (lf 9371810785588483047582) (lf 140202699612367) (lf 3227925))) (node (node (node (lf 368669) (lf 1835013) (lf 368669) (lf 368669)) (lf 1433647) (lf 128106595131529) (lf 9150666052579047833768)) (node (node (lf 84022336846697872777953286) (lf 109961363914776) (lf 84022336846697872777953286) (lf 84022336846697872777953286)) (lf 9076653869361651925158) (lf 14430150867) (lf 140203773485263)) (node (node (lf 2214846491) (lf 117660629778496) (lf 2214846491) (lf 2214846491)) (lf 106115557187765) (lf 122610245001371) (lf 69826371108926)) (node (lf 12282306727) (lf 7121298999747529801888) (lf 8302034753247350751392) (lf 3309861))) (node (node (node (lf 9961593105864873607174) (lf 14362001415) (lf 9961593105864873607174) (lf 9961593105864873607174)) (lf 8781505959783715651750) (lf 128657491869899) (lf 1941613)) (node (node (lf 252219172996694024) (lf 15033761832) (lf 252219172996694024) (lf 252219172996694024)) (lf 35737953542169) (lf 121510330671253) (lf 508967238280806448)) (node (node (lf 14966579351) (lf 131954818023496) (lf 14966579351) (lf 14966579351)) (lf 1564735) (lf 14832853205) (lf 2040001)) (node (lf 252227970163589128) (lf 125908377215173) (lf 125909316706469) (lf 3326271))) (node (node (node (lf 1712273) (lf 12215001142) (lf 1712273) (lf 1712273)) (lf 12550840499) (lf 15906480325) (lf 132507057823949)) (node (node (lf 1269787) (lf 126455917625396) (lf 1269787) (lf 1269787)) (lf 101716973658265) (lf 8191327264458147414166) (lf 135255098540210)) (node (node (lf 1859749) (lf 128657222615126) (lf 1859749) (lf 1859749)) (lf 140200686117051) (lf 69825364418639) (lf 3211529)) (node (lf 1342104577880981547) (lf 56630687948871) (lf 135805726957799) (lf 3342673)))) (node (node (node (node (lf 79790579942186610048679940) (lf 3342715) (lf 79790579942186610048679940) (lf 79790579942186610048679940)) (lf 7315365933) (lf 114912455614661) (lf 136905372803301)) (node (node (lf 116558702772373) (lf 15704662122) (lf 116558702772373) (lf 116558702772373)) (lf 846777897163456660) (lf 1712209) (lf 69826438291503)) (node (node (lf 10805813403) (lf 116560715481146) (lf 10805813403) (lf 10805813403)) (lf 846779546229620890) (lf 9150562459341049888920) (lf 876603)) (node (node (lf 99517413531813) (lf 136354743648356) (lf 99517413531813) (lf 99517413531813)) (lf 35738356260897) (lf 8265145767599913156766) (lf 3227927))) (node (node (node (lf 1286289) (lf 16107044869) (lf 1286289) (lf 1286289)) (lf 4228243495) (lf 8560226109437932765320) (lf 495455339819909162)) (node (node (lf 118209782161559) (lf 126454038577176) (lf 118209782161559) (lf 118209782161559)) (lf 9076653868811560468630) (lf 1744981) (lf 9372026984762366017742)) (node (node (lf 6375596059) (lf 126456722931776) (lf 6375596059) (lf 6375596059)) (lf 103916399665325) (lf 999920078253801626) (lf 17114718431)) (node (lf 127005875314855) (lf 55530236715075) (lf 15772475619) (lf 3309863))) (node (node (node (lf 1433759) (lf 15435874311) (lf 1433759) (lf 1433759)) (lf 35737416605737) (lf 6241787981) (lf 59930565189709)) (node (node (lf 119307280507029) (lf 131952670539816) (lf 119307280507029) (lf 119307280507029)) (lf 35737953443865) (lf 990909030104334484) (lf 132507192107217)) (node (node (lf 35736342749209) (lf 119860995244116) (lf 35736342749209) (lf 35736342749209)) (lf 69823350956091) (lf 123709890928845) (lf 16175079617)) (node (lf 128105521160359) (lf 125358554284229) (lf 130307497435301) (lf 3293509))) (node (node (node (lf 1220629) (lf 12886089792) (lf 1220629) (lf 1220629)) (lf 1532083) (lf 5436465223) (lf 15906676941)) (node (node (lf 10404368998033204142098) (lf 139650057355316) (lf 10404368998033204142098) (lf 10404368998033204142098)) (lf 9150449853405433594008) (lf 9076798001593970114710) (lf 17114783959)) (node (node (lf 1466539) (lf 15034171482) (lf 1466539) (lf 1466539)) (lf 140200686117023) (lf 123710025195735) (lf 3195149)) (node (lf 12550774955) (lf 127007486189767) (lf 128108608413863) (lf 3162463))))) (node (node (node (node (node (lf 1161964988953313284) (lf 3309933) (lf 1161964988953313284) (lf 1161964988953313284)) (lf 129205167055019) (lf 126458200129735) (lf 9076870068535266164902)) (node (node (lf 29139004497941) (lf 14362001425) (lf 29139004497941) (lf 29139004497941)) (lf 32989107363860) (lf 7449862223) (lf 69826572574827)) (node (node (lf 102265185861787) (lf 117659958689846) (lf 102265185861787) (lf 102265185861787)) (lf 4228341803) (lf 123709622509721) (lf 9372063017957162926262)) (node (node (lf 55528357437477) (lf 136354072559706) (lf 55528357437477) (lf 55528357437477)) (lf 140200551866527) (lf 140202833862871) (lf 3162383))) (node (node (node (lf 109961364504713) (lf 12214255621) (lf 109961364504713) (lf 109961364504713)) (lf 11879686309) (lf 128107668906183) (lf 128108474212521)) (node (node (lf 30238650343447) (lf 17046683665) (lf 30238650343447) (lf 30238650343447)) (lf 279253966913847318) (lf 123709085573325) (lf 140203907735783)) (node (node (lf 12684894365) (lf 126456320278586) (lf 12684894365) (lf 12684894365)) (lf 35738222026781) (lf 122610379350227) (lf 1810621)) (node (node (lf 1368103) (lf 139653412798566) (lf 1368103) (lf 1368103)) (lf 292768064398032928) (lf 15101321433) (lf 3178785))) (node (node (node (lf 1679533) (lf 11274616839) (lf 1679533) (lf 1679533)) (lf 16040468655) (lf 12175256455500821782594) (lf 131407411962059)) (node (node (lf 1253401) (lf 98967321215016) (lf 1253401) (lf 1253401)) (lf 66524279136309) (lf 50583239688212) (lf 1974385)) (node (node (lf 10805829783) (lf 116561655005256) (lf 10805829783) (lf 10805829783)) (lf 106115557138589) (lf 51133398294557) (lf 2089201)) (node (lf 1035927981531660455) (lf 55530505183301) (lf 7248584772) (lf 3326251))) (node (node (node (lf 139273) (lf 10200743953) (lf 139273) (lf 139273)) (lf 106114751783085) (lf 14027432139) (lf 16175177963)) (node (node (lf 119309428007061) (lf 105565196386356) (lf 119309428007061) (lf 119309428007061)) (lf 101717107974313) (lf 6308945942) (lf 16175145137)) (node (node (lf 123705863938201) (lf 131955623329876) (lf 123705863938201) (lf 123705863938201)) (lf 69823350956063) (lf 14832804045) (lf 3219847)) (node (lf 6789194545579406164104) (lf 56629748359235) (lf 1062977070777794724) (lf 3293511)))) (node (node (node (node (lf 565253) (lf 3285391) (lf 565253) (lf 565253)) (lf 3288703019) (lf 40136939708425) (lf 128108608659657)) (node (node (lf 83417800140907063963435012) (lf 1835025) (lf 83417800140907063963435012) (lf 83417800140907063963435012)) (lf 103915996995733) (lf 13893198023) (lf 62129856897103)) (node (node (lf 2214830107) (lf 126456051843126) (lf 2214830107) (lf 2214830107)) (lf 105016045559963) (lf 123709622493337) (lf 16712016057)) (node (node (lf 10773348923201055662084) (lf 15705309290) (lf 10773348923201055662084) (lf 10773348923201055662084)) (lf 9371810785588751548590) (lf 122610245099727) (lf 3293455))) (node (node (node (lf 630801) (lf 14227767301) (lf 630801) (lf 630801)) (lf 15906218149) (lf 128107132035269) (lf 9150666052579048063176)) (node (node (lf 47830836371475) (lf 100065759117336) (lf 47830836371475) (lf 47830836371475)) (lf 105015642742935) (lf 132506252353737) (lf 140203773485287)) (node (node (lf 14832607389) (lf 139650460008506) (lf 14832607389) (lf 14832607389)) (lf 35738221977629) (lf 121510733373595) (lf 8523735103)) (node (node (lf 10846928735012546469894) (lf 136355548954736) (lf 10846928735012546469894) (lf 10846928735012546469894)) (lf 12953559225) (lf 15101304993) (lf 3178789))) (node (node (node (lf 647185) (lf 12885426183) (lf 647185) (lf 647185)) (lf 12819226791) (lf 129207314800843) (lf 1071986469458493610)) (node (node (lf 18143619751945) (lf 116559507521576) (lf 18143619751945) (lf 18143619751945)) (lf 66524279136297) (lf 121510330785989) (lf 62129789829200)) (node (node (lf 12819095707) (lf 125357748158536) (lf 12819095707) (lf 12819095707)) (lf 12685058221) (lf 15101305051) (lf 17114603713)) (node (lf 26940786647049) (lf 97926681079912863791333380) (lf 59380406452260) (lf 3277117))) (node (node (node (lf 1187977) (lf 12080021521) (lf 1187977) (lf 1187977)) (lf 8855301943827497320592) (lf 14027432133) (lf 15906726093)) (node (node (lf 7969822186296669536392) (lf 119858847760436) (lf 7969822186296669536392) (lf 7969822186296669536392)) (lf 101717107875993) (lf 122609976631447) (lf 1859795)) (node (node (lf 1368229) (lf 15034138710) (lf 1368229) (lf 1368229)) (lf 106115691405495) (lf 52232909938767) (lf 3326211)) (node (lf 8560118009301034123400) (lf 47834057990211) (lf 7382818854) (lf 3211601)))) (node (node (node (node (lf 581639) (lf 3187075) (lf 581639) (lf 581639)) (lf 7315267629) (lf 40136872591368) (lf 136904835915977)) (node (node (lf 117110136316053) (lf 15435874321) (lf 117110136316053) (lf 117110136316053)) (lf 846777897163571348) (lf 16040714439) (lf 69826438324327)) (node (node (lf 4093878293) (lf 139650191573046) (lf 4093878293) (lf 4093878293)) (lf 855787295844221098) (lf 136903761928345) (lf 1040475)) (node (node (lf 12148121765) (lf 126459138850916) (lf 12148121765) (lf 12148121765)) (lf 9371806279240076607646) (lf 140202699612319) (lf 3277077))) (node (node (node (lf 630813) (lf 15301640197) (lf 630813) (lf 630813)) (lf 3288719403) (lf 128107668971721) (lf 9150666052578913616040)) (node (node (lf 84023517438318590189256710) (lf 119856968712216) (lf 84023517438318590189256710) (lf 84023517438318590189256710)) (lf 9076653869361651925142) (lf 14698586323) (lf 140203773485231)) (node (node (lf 2214846487) (lf 119859653066816) (lf 2214846487) (lf 2214846487)) (lf 106115557187757) (lf 120410684874907) (lf 17114783983)) (node (lf 15503532199) (lf 4765294659) (lf 15504023779) (lf 3162407))) (node (node (node (lf 1302673) (lf 14630469639) (lf 1302673) (lf 1302673)) (lf 1450033) (lf 1679437) (lf 62129722712165)) (node (node (lf 252219172996677640) (lf 125355600674856) (lf 252219172996677640) (lf 252219172996677640)) (lf 66524816023605) (lf 990910679573217476) (lf 62129789599792)) (node (node (lf 14966841503) (lf 136352864600136) (lf 14966841503) (lf 14966841503)) (lf 35738356244535) (lf 121510733455517) (lf 1974497)) (node (lf 252227970163572744) (lf 125908377247941) (lf 130307766132933) (lf 3350935))) (node (node (node (lf 1543675923) (lf 12482723857) (lf 1543675923) (lf 1543675923)) (lf 1482931) (lf 15906611405) (lf 132507057823917)) (node (node (lf 50029725442067) (lf 128654940913716) (lf 50029725442067) (lf 50029725442067)) (lf 106115288604825) (lf 9076798002144061571222) (lf 17114800375)) (node (node (lf 1400999) (lf 131955757547606) (lf 1400999) (lf 1400999)) (lf 106115691372719) (lf 69825364418591) (lf 3227913)) (node (lf 1342130966160048171) (lf 98530627489893313900199942) (lf 131407277777095) (lf 3195229)))) (node (node (node (node (lf 79791760533807327459983364) (lf 1187845) (lf 79791760533807327459983364) (lf 79791760533807327459983364)) (lf 11879686315) (lf 119310502125765) (lf 132506789388489)) (node (node (lf 116560313417877) (lf 16107044881) (lf 116560313417877) (lf 116560313417877)) (lf 1499191) (lf 62127843434569) (lf 110621361574202983892762670)) (node (node (lf 10537361557) (lf 117660227125306) (lf 10537361557) (lf 10537361557)) (lf 855786745484361882) (lf 9150593986187843141784) (lf 745531)) (node (node (lf 125905692598437) (lf 139653278580836) (lf 125905692598437) (lf 125905692598437)) (lf 35738356162593) (lf 9371954918371161129118) (lf 3162395))) (node (node (node (lf 1417361) (lf 16643981317) (lf 1417361) (lf 1417361)) (lf 7449468967) (lf 8560262138234951729288) (lf 131407546245323)) (node (node (lf 118209782210711) (lf 128653061865496) (lf 118209782210711) (lf 118209782210711)) (lf 1515577) (lf 51132995510293) (lf 9372026984762366017710)) (node (node (lf 4228112407) (lf 128655746220096) (lf 4228112407) (lf 4228112407)) (lf 103916399665309) (lf 990912328639266970) (lf 17114718399)) (node (lf 12282355879) (lf 46734412128323) (lf 1892579) (lf 3326247))) (node (node (node (lf 1695903) (lf 15704342535) (lf 1695903) (lf 1695903)) (lf 62126769446957) (lf 7315529805) (lf 62129722662989)) (node (node (lf 88520954912905) (lf 136350717116456) (lf 88520954912905) (lf 88520954912905)) (lf 66524816023593) (lf 990910679573102740) (lf 16175194345)) (node (node (lf 35736342732825) (lf 15034122324) (lf 35736342732825) (lf 35736342732825)) (lf 35738356211759) (lf 15101305045) (lf 1144050660901912768)) (node (lf 128104447402121) (lf 125358554316997) (lf 1062977070778040516) (lf 3342661))) (node (node (node (lf 29138736029715) (lf 13422362641) (lf 29138736029715) (lf 29138736029715)) (lf 1482805) (lf 6376005711) (lf 15906676909)) (node (node (lf 102815008792731) (lf 102266795671606) (lf 102815008792731) (lf 102815008792731)) (lf 9150449853405433495704) (lf 123709622509781) (lf 17114783927)) (node (node (lf 1859755) (lf 125358956118106) (lf 1859755) (lf 1859755)) (lf 105015911309487) (lf 123710025195727) (lf 3244301)) (node (lf 15772000427) (lf 127008023060679) (lf 9076870068535266394310) (lf 3318163))))) (node (node (node (node (node (lf 73733) (lf 3342701) (lf 73733) (lf 73733)) (lf 15772115115) (lf 126458200178887) (lf 9076870067985174806694)) (node (node (lf 46731190542357) (lf 14362484822) (lf 46731190542357) (lf 46731190542357)) (lf 30789882642452) (lf 14027448523) (lf 62129856929871)) (node (node (lf 119857371906203) (lf 119858981978166) (lf 119857371906203) (lf 119857371906203)) (lf 4228341787) (lf 119311441666201) (lf 2039929)) (node (node (lf 55528894308389) (lf 139652607492186) (lf 55528894308389) (lf 55528894308389)) (lf 140200551833775) (lf 123710025162911) (lf 3211535))) (node (node (node (lf 109962438246537) (lf 12482723845) (lf 109962438246537) (lf 109962438246537)) (lf 12685025453) (lf 119310502125705) (lf 136905372803273)) (node (node (lf 47830836387863) (lf 17046839422) (lf 47830836387863) (lf 47830836387863)) (lf 34088551759894) (lf 123709085573321) (lf 132507192058063)) (node (node (lf 14832378013) (lf 128655343566906) (lf 14832378013) (lf 14832378013)) (lf 33539064504365) (lf 122610379350171) (lf 15839494332)) (node (node (lf 56628003282983) (lf 131957099724906) (lf 56628003282983) (lf 56628003282983)) (lf 292766964886405152) (lf 15101321425) (lf 3211553))) (node (node (node (lf 112161730035856) (lf 12080021511) (lf 112161730035856) (lf 112161730035856)) (lf 11745452199) (lf 120410416455883) (lf 131407411765419)) (node (node (lf 18143619768341) (lf 100066832859176) (lf 18143619768341) (lf 18143619768341)) (lf 35737953558569) (lf 50583239688212) (lf 62129856946257)) (node (node (lf 12819112095) (lf 117661166649416) (lf 12819112095) (lf 12819112095)) (lf 12953559221) (lf 1567303803656044572) (lf 2089185)) (node (lf 1384489) (lf 55531042054213) (lf 7248584740) (lf 3178801))) (node (node (node (lf 270353) (lf 10201735192) (lf 270353) (lf 270353)) (lf 132503030849705) (lf 13758980293) (lf 15906726117)) (node (node (lf 6789122479188201341064) (lf 109963242962996) (lf 6789122479188201341064) (lf 6789122479188201341064)) (lf 101717107974297) (lf 5839044630) (lf 2023651)) (node (node (lf 7084274890716363292816) (lf 136353669906516) (lf 7084274890716363292816) (lf 7084274890716363292816)) (lf 69823216705591) (lf 14832803997) (lf 3227907)) (node (lf 8560118009301034123428) (lf 47834058006599) (lf 1892455) (lf 3342663)))) (node (node (node (node (lf 73735) (lf 3342703) (lf 73735) (lf 73735)) (lf 3020251173) (lf 44535120453641) (lf 128108608659625)) (node (node (lf 83418980732527781374738436) (lf 1835153) (lf 83418980732527781374738436) (lf 83418980732527781374738436)) (lf 103916265447573) (lf 14966972619) (lf 62129856897071)) (node (node (lf 2214830101) (lf 128655075131446) (lf 2214830101) (lf 2214830101)) (lf 103916399648923) (lf 136903762026697) (lf 16711884985)) (node (node (lf 11611218085) (lf 16107962480) (lf 11611218085) (lf 11611218085)) (lf 9371810785588751548574) (lf 140202699612375) (lf 3326223))) (node (node (node (lf 237573) (lf 14362001413) (lf 237573) (lf 237573)) (lf 15906349229) (lf 128107668906181) (lf 9150666052579048063144)) (node (node (lf 47832446984211) (lf 102264782405656) (lf 47832446984211) (lf 47832446984211)) (lf 135802505322663) (lf 8855378520966094717072) (lf 131407411994831)) (node (node (lf 8117414157133615939732) (lf 109964048269376) (lf 8117414157133615939732) (lf 8117414157133615939732)) (lf 11658630518499585654812) (lf 122610245066955) (lf 8523604031)) (node (node (lf 10847144907794660253702) (lf 139654083887216) (lf 10847144907794660253702) (lf 10847144907794660253702)) (lf 12953559201) (lf 15101272273) (lf 3195173))) (node (node (node (lf 385055) (lf 13422362631) (lf 385055) (lf 385055)) (lf 16040452263) (lf 119860593524939) (lf 1062978719843958954)) (node (node (lf 252219172996694036) (lf 117659019165736) (lf 252219172996694036) (lf 252219172996694036)) (lf 66524279136281) (lf 121510330785941) (lf 62129789829168)) (node (node (lf 14966579355) (lf 126457259802696) (lf 14966579355) (lf 14966579355)) (lf 12685058205) (lf 123709890977949) (lf 2040049)) (node (lf 252227970163589156) (lf 117111747322053) (lf 128108474425541) (lf 3309885))) (node (node (node (lf 1319057) (lf 12080783412) (lf 1319057) (lf 1319057)) (lf 8855301943827363070096) (lf 15906513101) (lf 15906726061)) (node (node (lf 7969822190145161576584) (lf 15033860148) (lf 7969822190145161576584) (lf 7969822190145161576584)) (lf 106115288703145) (lf 122609976533143) (lf 1859763)) (node (node (lf 1400997) (lf 125358687682646) (lf 1400997) (lf 1400997)) (lf 106115691405487) (lf 69825364451415) (lf 3350935)) (node (lf 8560118009301034107016) (lf 56630151012419) (lf 6912786470) (lf 3244369)))) (node (node (node (node (lf 1122313) (lf 3195259) (lf 1122313) (lf 1122313)) (lf 4094009381) (lf 43985364631560) (lf 136904835915945)) (node (node (lf 117110136348821) (lf 15436226662) (lf 117110136348821) (lf 117110136348821)) (lf 828761849185206420) (lf 16040845519) (lf 61030076833839)) (node (node (lf 6241361941) (lf 105565599039546) (lf 6241361941) (lf 6241361941)) (lf 855787295844221082) (lf 9150593986187843240136) (lf 1040443)) (node (node (lf 15369347237) (lf 128658162139236) (lf 15369347237) (lf 15369347237)) (lf 1581121) (lf 140202699579599) (lf 3162391))) (node (node (node (lf 630829) (lf 15435874309) (lf 630829) (lf 630829)) (lf 3288719399) (lf 8560262142083443769540) (lf 1925227)) (node (node (lf 100615985504407) (lf 15033630744) (lf 100615985504407) (lf 100615985504407)) (lf 9076626847213796245654) (lf 14698602707) (lf 140203773452495)) (node (node (lf 4228128799) (lf 15033958464) (lf 4228128799) (lf 4228128799)) (lf 106115557187741) (lf 999920078253867210) (lf 17114783967)) (node (lf 100617059377319) (lf 1613893) (lf 15772459235) (lf 3211559))) (node (node (node (lf 1433745) (lf 1835015) (lf 1433745) (lf 1433745)) (lf 62125695688745) (lf 5436448843) (lf 62129722712141)) (node (node (lf 88520954929301) (lf 126455112319016) (lf 88520954929301) (lf 88520954929301)) (lf 66524279119913) (lf 990910679573217428) (lf 62129655382064)) (node (node (lf 8191210140627843104918) (lf 139651399532616) (lf 8191210140627843104918) (lf 8191210140627843104918)) (lf 35738356244527) (lf 14832853197) (lf 1974465)) (node (lf 128104447402149) (lf 116561924391109) (lf 130307766132901) (lf 3178821))) (node (node (node (lf 1812111379) (lf 12483436602) (lf 1812111379) (lf 1812111379)) (lf 12550856883) (lf 8707854109071898132676) (lf 16175177933)) (node (node (lf 50031738724379) (lf 131953475846196) (lf 50031738724379) (lf 50031738724379)) (lf 7084382990303170461848) (lf 9076770979996205891734) (lf 16712130791)) (node (node (lf 1466535) (lf 136353804124246) (lf 1466535) (lf 1466535)) (lf 106115691372703) (lf 12913148743045081579550) (lf 3293449)) (node (lf 102816082665643) (lf 98531217785703672605851654) (lf 131407277777063) (lf 3277149)))) (node (node (node (node (lf 79791760605864921497911300) (lf 10200743941) (lf 79791760605864921497911300) (lf 79791760605864921497911300)) (lf 11611234469) (lf 128106595147973) (lf 132506789388457)) (node (node (lf 1237015) (lf 16107315312) (lf 1237015) (lf 1237015)) (lf 34088619008038) (lf 62127843418185) (lf 132507192090855)) (node (node (lf 12684861595) (lf 119859250413626) (lf 12684861595) (lf 12684861595)) (lf 1548349) (lf 9150593986187708924056) (lf 1702429935492874298)) (node (node (lf 125906229469349) (lf 128658296356966) (lf 125906229469349) (lf 125906229469349)) (lf 35738221944865) (lf 9371954918370892693662) (lf 3195163))) (node (node (node (lf 1679505) (lf 17046683653) (lf 1679505) (lf 1679505)) (lf 7449600047) (lf 8560262142083443769480) (lf 131407546245291)) (node (node (lf 100066162573463) (lf 131951596797976) (lf 100066162573463) (lf 100066162573463)) (lf 35737953558581) (lf 6174711876) (lf 8855513644349823500462)) (node (node (lf 6375596055) (lf 131954281152576) (lf 6375596055) (lf 6375596055)) (lf 12685107381) (lf 999919527894007962) (lf 17114587327)) (node (lf 15503581351) (lf 55530505150531) (lf 1925347) (lf 3162411))) (node (node (node (lf 1695919) (lf 16107044871) (lf 1695919) (lf 1695919)) (lf 62126769446953) (lf 6241755205) (lf 62129722662957)) (node (node (lf 101715631349909) (lf 139649252048936) (lf 101715631349909) (lf 101715631349909)) (lf 66524816023577) (lf 1761367) (lf 16175177961)) (node (node (lf 10625473221738958618640) (lf 125358553464916) (lf 10625473221738958618640) (lf 10625473221738958618640)) (lf 35738356211743) (lf 123709890928797) (lf 3162371)) (node (lf 128104984289445) (lf 1026937276964864197) (lf 1062977070778040484) (lf 3162439))) (node (node (node (lf 46730922074131) (lf 13422960712) (lf 46730922074131) (lf 46730922074131)) (lf 31339638464533) (lf 7449747535) (lf 8855504637150434525356)) (node (node (lf 120407194837147) (lf 105565330604086) (lf 120407194837147) (lf 120407194837147)) (lf 9150449853405299277976) (lf 119311441764553) (lf 16577781975)) (node (node (lf 1017911383730471076) (lf 126458467762266) (lf 1017911383730471076) (lf 1017911383730471076)) (lf 105015911309471) (lf 140202833862875) (lf 3260685)) (node (lf 129205167038635) (lf 127008023109831) (lf 9076870068535266394278) (lf 3342687))))) (node (node (node (node (node (lf 172037) (lf 3162479) (lf 172037) (lf 172037)) (lf 1053944579064430763) (lf 1646665) (lf 132506789404901)) (node (node (lf 46732801155093) (lf 14630469649) (lf 46732801155093) (lf 46732801155093)) (lf 32988905898004) (lf 14027448519) (lf 62129856929839)) (node (node (lf 119859250954395) (lf 15033876534) (lf 119859250954395) (lf 119859250954395)) (lf 279256166205571098) (lf 123709622493385) (lf 16712130793)) (node (node (lf 55528894341157) (lf 15302656100) (lf 55528894341157) (lf 55528894341157)) (lf 140200551833759) (lf 140202833862863) (lf 3244303))) (node (node (node (lf 237585) (lf 12885426181) (lf 237585) (lf 237585)) (lf 15906250925) (lf 128106595147913) (lf 132506789159081)) (node (node (lf 47832447000599) (lf 92369177608216) (lf 47832447000599) (lf 47832447000599)) (lf 105015777091735) (lf 123709085556937) (lf 132507192058031)) (node (node (lf 12684861589) (lf 131953878499386) (lf 12684861589) (lf 12684861589)) (lf 33539064504349) (lf 121510733439179) (lf 2089087)) (node (node (lf 56628540153895) (lf 136355146301546) (lf 56628540153895) (lf 56628540153895)) (lf 12953575613) (lf 15101321377) (lf 3277089))) (node (node (node (lf 253969) (lf 12214255623) (lf 253969) (lf 253969)) (lf 12819226795) (lf 129206509478091) (lf 1071986469458690250)) (node (node (lf 13745439023113) (lf 102265856147496) (lf 13745439023113) (lf 13745439023113)) (lf 35737953558553) (lf 119311307530437) (lf 62129856946225)) (node (node (lf 14966595743) (lf 119860189937736) (lf 14966595743) (lf 14966595743)) (lf 12953559213) (lf 123709890978005) (lf 2089153)) (node (lf 26940786663461) (lf 55531042086981) (lf 6778552356) (lf 3211569))) (node (node (node (lf 401425) (lf 11274616849) (lf 401425) (lf 401425)) (lf 106114751766697) (lf 14832738507) (lf 130307900350669)) (node (node (lf 7969714099905612644488) (lf 116560312827956) (lf 7969714099905612644488) (lf 7969714099905612644488)) (lf 106115288719529) (lf 51682885550102) (lf 2023635)) (node (node (lf 8265006124671624773776) (lf 139652204838996) (lf 8265006124671624773776) (lf 8265006124671624773776)) (lf 69823216672815) (lf 8265136760400524181660) (lf 3260675)) (node (lf 8560081976655523119240) (lf 56630151028807) (lf 61029808136231) (lf 3162443)))) (node (node (node (node (lf 188423) (lf 3252619) (lf 188423) (lf 188423)) (lf 3288703013) (lf 44535120437257) (lf 132506789404873)) (node (node (lf 99516339658901) (lf 15301640209) (lf 99516339658901) (lf 99516339658901)) (lf 103915996881045) (lf 16040714443) (lf 69826572574799)) (node (node (lf 4093911069) (lf 131953610063926) (lf 4093911069) (lf 4093911069)) (lf 103916399583387) (lf 119311307448473) (lf 1121531562716496056)) (node (node (lf 12148088997) (lf 16644833400) (lf 12148088997) (lf 12148088997)) (lf 9371810785588751483038) (lf 122610245099679) (lf 3195157))) (node (node (node (lf 368645) (lf 14630469637) (lf 368645) (lf 368645)) (lf 8707709976289488486564) (lf 119310502109321) (lf 9150634525732254580904)) (node (node (lf 47832447049751) (lf 105563317338136) (lf 47832447049751) (lf 47832447049751)) (lf 7010591510958326464662) (lf 8855446076609906966672) (lf 131407411994799)) (node (node (lf 1302559) (lf 116561118134336) (lf 1302559) (lf 1302559)) (lf 11658617006051033448476) (lf 122610245066907) (lf 69826438225983)) (node (node (lf 11745435815) (lf 139654620758136) (lf 11745435815) (lf 11745435815)) (lf 12953460897) (lf 15101206689) (lf 3227941))) (node (node (node (lf 647215) (lf 14227767303) (lf 647215) (lf 647215)) (lf 16040583343) (lf 128656686547147) (lf 1071985919098699946)) (node (node (lf 252215324504653832) (lf 119858042454056) (lf 252215324504653832) (lf 252215324504653832)) (lf 35737953542185) (lf 119311307415701) (lf 508967238280806448)) (node (node (lf 12819095703) (lf 128656283091016) (lf 12819095703) (lf 12819095703)) (lf 7084401006900703232156) (lf 121510733455565) (lf 2040033)) (node (lf 252224121671548936) (lf 125907840344261) (lf 130307497681093) (lf 3309887))) (node (node (node (lf 1450129) (lf 12214255633) (lf 1450129) (lf 1450129)) (lf 12282405043) (lf 14832738501) (lf 16175177957)) (node (node (lf 7969822190145161560200) (lf 125356405981236) (lf 7969822190145161560200) (lf 7969822190145161560200)) (lf 106115288703129) (lf 9076798002144061571270) (lf 1728691)) (node (node (lf 1466533) (lf 126458199326806) (lf 1466533) (lf 1466533)) (lf 106115691405471) (lf 52232909938719) (lf 3178761)) (node (lf 1400875) (lf 56630687883331) (lf 60480052314150) (lf 3260753)))) (node (node (node (node (lf 40134926082057) (lf 3219847) (lf 40134926082057) (lf 40134926082057)) (lf 7315234853) (lf 43985364615176) (lf 128108608430249)) (node (node (lf 98966516727957) (lf 15704342545) (lf 98966516727957) (lf 98966516727957)) (lf 846776247694688404) (lf 8781650092566125297862) (lf 69826438291535)) (node (node (lf 6241624093) (lf 109963645616186) (lf 6241624093) (lf 6241624093)) (lf 855787295844155546) (lf 9150593986187843240088) (lf 876635)) (node (node (lf 15369412773) (lf 131956697071716) (lf 15369412773) (lf 15369412773)) (lf 35738356260913) (lf 140202699579551) (lf 3211543))) (node (node (node (lf 9887797121271134814212) (lf 15704342533) (lf 9887797121271134814212) (lf 9887797121271134814212)) (lf 7449485359) (lf 7969930299079227113608) (lf 7449976939)) (node (node (lf 118208171548823) (lf 125354526933016) (lf 118208171548823) (lf 118208171548823)) (lf 9076653869361651826838) (lf 119861130461395) (lf 140203773452463)) (node (node (lf 6375612447) (lf 125357211287616) (lf 6375612447) (lf 6375612447)) (lf 12953559227) (lf 999920078253867162) (lf 17114783935)) (node (lf 127005338443943) (lf 46734143692867) (lf 1876195) (lf 3227943))) (node (node (node (lf 1695889) (lf 15301640199) (lf 1695889) (lf 1695889)) (lf 62126769446959) (lf 5436448837) (lf 62129722712109)) (node (node (lf 101715094462613) (lf 128654135607336) (lf 101715094462613) (lf 101715094462613)) (lf 66524279119897) (lf 972894631594852500) (lf 16175194349)) (node (node (lf 1318945) (lf 117661971955796) (lf 1318945) (lf 1318945)) (lf 35738356244511) (lf 14832853149) (lf 1843393)) (node (lf 101716168335497) (lf 125358017413317) (lf 128108474179749) (lf 3195205))) (node (node (node (lf 14295127719955) (lf 12885426193) (lf 14295127719955) (lf 14295127719955)) (lf 1499315) (lf 1695823) (lf 16175177901)) (node (node (lf 50031738707987) (lf 136351522422836) (lf 50031738707987) (lf 50031738707987)) (lf 9150449853405433594024) (lf 9076798002144061472918) (lf 17114783975)) (node (node (lf 1859751) (lf 139652339056726) (lf 1859751) (lf 1859751)) (lf 140200686117047) (lf 12913288357382577569822) (lf 3178765)) (node (lf 129204361732267) (lf 118211393167559) (lf 135805324288167) (lf 3342685)))) (node (node (node (node (lf 110512261243017) (lf 11274616837) (lf 110512261243017) (lf 110512261243017)) (lf 12684992683) (lf 110514274869385) (lf 136904835899593)) (node (node (lf 30238247673875) (lf 16643981329) (lf 30238247673875) (lf 30238247673875)) (lf 34088619008022) (lf 12396576851988690042896) (lf 132507192090831)) (node (node (lf 14832345243) (lf 15033909306) (lf 14832345243) (lf 14832345243)) (lf 35738222026805) (lf 1794139) (lf 1941725)) (node (node (lf 125906229502117) (lf 131956831289446) (lf 125906229502117) (lf 125906229502117)) (lf 292768064666533936) (lf 9371950412022486253726) (lf 3244315))) (node (node (node (lf 1417373) (lf 1187847) (lf 1417373) (lf 1417373)) (lf 11879702699) (lf 8560262142083443753096) (lf 130307900334283)) (node (node (lf 117658348617879) (lf 136349643374616) (lf 117658348617879) (lf 117658348617879)) (lf 31339772813353) (lf 6174711828) (lf 9372026984762365821102)) (node (node (lf 6375858207) (lf 136352327729216) (lf 6375858207) (lf 6375858207)) (lf 12685107373) (lf 1810525) (lf 1148553160883421374)) (node (lf 15503646887) (lf 55531042021443) (lf 1876069) (lf 3244331))) (node (node (node (lf 113261375897744) (lf 16643981319) (lf 113261375897744) (lf 113261375897744)) (lf 91880723694654925561987088) (lf 7315497029) (lf 13429734148749316948012)) (node (node (lf 101715094446217) (lf 100067638165556) (lf 101715094446217) (lf 101715094446217)) (lf 66524279021593) (lf 52232641372183) (lf 16175177937)) (node (node (lf 123705863954589) (lf 126458065109076) (lf 123705863954589) (lf 123705863954589)) (lf 69823350956087) (lf 15101305037) (lf 3187075)) (node (lf 128105521160357) (lf 1630279) (lf 1044961022799544484) (lf 3211591))) (node (node (node (lf 46731190509587) (lf 14227767313) (lf 46731190509587) (lf 46731190509587)) (lf 33538661720085) (lf 6375989319) (lf 1957999)) (node (node (lf 120409073885339) (lf 109963377180726) (lf 120409073885339) (lf 120409073885339)) (lf 1531963) (lf 119311441764505) (lf 16577781943)) (node (node (lf 1351717) (lf 128657491050586) (lf 1351717) (lf 1351717)) (lf 140200551866551) (lf 123710025195679) (lf 3293453)) (node (lf 12550791339) (lf 117661570236615) (lf 8781695141208057757862) (lf 3178861))))))
set_option maxRecDepth 524288 in
private def p2132160 : Prog := (q (q (q (q (ReplayFast.packedGroup 6 0xd0419f80450de614dc29c86e7088a288439f46f393ee262c19b893514462794221871113220c2c39f86e50de61bdc3a1898f1312263434089fe944727943f389f713161c5c4bc8a291445279651289e5061a289a4f2c9f71316289c19e88ed063a1c5c4bc8a250a5e1c444c887470e821d0c39a8935131e263437882d3050205fc4f24a2793ee262c38b8979144a14bc3f389db93b61c92512c9f713161c444c8888d0e2e25e44fd838104f207fc18d47c38d022622221c9f713161c444c8873908851aa60d385ea888727dc4c5871113221cec33f87e713ee262c38889910e2e25e4446888b144a11dc3e186b5091e1aa44ad89890a6a14e44c686eb0dde12d407f896b0e8e1d0449a898f0bd20fbc4ff8725062607bc1108443008a19e44c349ff863a0cf418789ff11d928963f389f713161c444c8871712f228945148733144d28a6377830d0a6d289e4fb898b0e2226443a389350e82263c51287210e862634513888d0682011433f87e70e2e25e45148537063614e437581ef088211940b685e1130e194c31c4a2993ee262c19e88ed05a60c7433f871113221c5c4bc888d061e040402f86b713120a040bf8a290dd627fa514c9f713161c5c4bc86f113cb27942db8986944b27dc4c5871712f222345118313062a09245124a2793ee262c38b8979111a0cfc5118313062a07d4512c10100bd288e3f389f713161c5c4bc86ef0e4a276c29b4a2187060e0402f47e784f21f9a50ec3b509791f9e4fb898b0e2e25e42aa888d0aae011419f8a1d08ab07e418944438ca618e42e186cb08aa110c1e287e6943b27dc4c5871712f215544468557008a0cfc388899103f20c642948737143a26242dd86f0943b287c50e8986943f16dc3784a1d8e2226443a1898d0ca61c5c4bc8555111a155c022871113221c7c3a1898d0de21a040b8822f04a61b3250dc0af015a273a50cc1f90631285e03c84be942b05fc2f04a138df20e0c2cb873e942301e414249f7840a27da507c0a7053d28361e284bc9403069c14e49fd8e661bc24fdc5930b22017a4f4c003030e27a24fbc88d13fa280437586ed063227ec4fb89910e2625e41a0833f0a7628262aa804493ef27ec4fe8a010dda0c6418d888d070627dc505864a93f727f450086ed06320c6c44689fb13220e0c1c0805f088e2822500c9fd140e22345008991141a27dc5058648941b28044c889fd070609e418d4a0b8682275a504c341067e0112500c9fd111a1c4c4bc8a0113f6281e13c831893f70d044fd4a018c9a275c1a0855706321bbc29d49fd911a27f408e8a01020216f450189f7132227ec4eb89f894071924327822d08d20112500c9fd023a22344eb8a0093fb22342de89fd01fe09e41898a03140b275c32449fd940a263c2de89790e26264413c831306a2280c1bf83710c92241c49a86510cca0b244c3829d13fa1712502c2790b7a2234189814b140619243278469140a03fc225804500be08ac125817c940b25e438987411321280e0a5888d049e017c358848f132227e4389897901fe275a500c9790e26264418e830d066e0cf449a88ed0b7a192433f86ab131227844ffc2d30bd60a044fec1a302fe05f24fdc88d0e2625e419f8449008927e62de864c93ef1acc358805e93eb205c3d249f38f0a27be01b87630ef12796187811d0202279444689ef02fa27cc4c586490c9a123c126805e93e7068c18e8337067a24d447682d30502061446881b3131227c634085ea93df0c74446888b10aa20c42dd85bd1312262c3408653066e0cfc19e8935008a23b4229855505a617a414185c30d960ecc2048079076a11e424f84d90fd2256c3af808113db1d7400149e5823a2234116804508d211c42398453061e27924f5c00313d300dc3ae89e790261dda4f2c88d01fe275c4c587111322194444588551062170c4f2817d0dd616ec4ed853513120c7419b833d0ad21634340893511da25ac169828300f213644ad84e10d960efc1e2808107e2127c00187e910261d724f2c1a3111a03fc4eb898b0e2226444f28721062527961a8837f06e20c2c48389b70539278e328888d02fe08ac022867913bf17144c349db93be256c388899101fe0404328888d13c6017c23b85910a6a122c222804504f207e433d822b0cee0c4c4c3898d06a20dfc1b88907126a2784445885505920a7414f85c3034602741e383c502fa1b942dd84f9131225ac34081a9015e1b2c028849f13b61e0a4f1c71113ba26424f0c741131d277e3888991020222343e1805f13bb0e040ff89d88fcf127c3f389db90261fa24ecc279062527461ef84e08f8712cc446888b08ee2764220844b091a11144c585370e221c644c8891f01fe011413c81f904120cfc189872506a20dfc39b87430e82194433d822b120e1bc44c6898f130e27442dd89890d020a742f486390b861b2c0d481f108ae10243e1849f0eda1fc24ecc4b3111a14ec29a8591092a264438a8711123e262c07f89d70e4a0c3c32549d78cda19ac02249d58896164429a49d387f613ba4e8c2bb05860a4447649cf8352273600180510ec2205c3c249cb8f0a01424e4c1b30c01271e05c84f4938b06e430049c38dde024c4e0c18f052926fe04984d6937b0b4c47e49bb91fa26e616d88c4936f0aec14889b5936623f416988de93670b0c16488e29363046c08180530089) (q (ReplayFast.packedGroup 6 0x22043eb88850fb21f7c01b87770ebe1d74001807b09ca102e20580ce8fbf056c04180cc8fb320fc40d80610142000c3ae875f0eee00dc041832b05051f5e27d888c8f0b025c26c40d181a222323b0c8170ec11de64f980508ec70b3415040d18b8222540e287630c2e21f453e83c31102142c27d8865110a0b3405382a1014e20fc40d806109ca102420586d50d96033c068820f046e04340d6803713ce1eca3b1c3b502fe01c4037806b03ce07b40d18763078a21f428885010872219444283df014e13923b4c215041e0e923b1c8810576142c27d8865110a029c150409f91322a3c44e86530d0207140bf883f103601bc03580610b8617ac2f486cb0d9a068c1d98457081211e410781e30ef20aec436818905e20b8c3d587ad0f622194438875f0ec61da404f875d0ee21f64001801d079201f40674779838a20fc40d806f00d601842f585e90d961b340d183b308ae102423c81e305761e143b187610ef21f5c0018037079201fc3e3c283022e12fa3c2c235107e01843c287b50f8e1f7c02881ab04be0fcc550c35d015e0a7a547ca8f11312a7e3a188a4953b021c2604a9b863e0e8204fc83f1036018404f80a3139d2a661698a97863e0a0254ac17f0ca21712549c71111312a4644e8a8f8e862a12546c87d1517194c53e4a8983720ae2543c777006d2a1638888a4950707ac0dc887094ff021c25f4a7d878a170a4f6c75f13d929c61f484e094a7021c1414a4b896a294a521c46507b529062598536947b06e40f5434786920d1a513c1bd0bf920c61fe8830941311bc1ea49c388de0f6a40fc5b30bbd17262ab8a088b570d1414943af87f217ea1d4c1af03d104960d882b481d329b42d582bb146628fc40e809d103e28fc40e85c914660ebc41685ab05760274074882105a60b0c413882314aa20940928829144e20d40dc82b706ee2902092c5ab146603a41d4882081d30aec5198a3f103a027440d8093138603a426b84d5024a11bc022819905320a541d6826f104e0b2441143af8b560aec51f881d013a13fc25884f3147a208404983af0b4e03a251ec09d147e207427f84b109ea0f7c0058005147a104c4144a3d8b5628cc1d4c2c310460b4c41382bb147e207404e801f01da09dc1d482b2875f027451f881d09fe12c427a84f3092216ac15d881b012629c407580e909ae135400f8147024a11bc02f816708020f5c1d781b71479207e40f82cb05aa0b6c4118821104e09bc5258093074e0a4a2d5c009000e16ac52148318d4a17ea2d5ca3f103a002c00385ab098220ac2e4c50b106116ae51f881d013a206c0058007098220ac04985c9107a29f407580e914fe2a0c01289c30b561352541c3d1147129f653e8743107129f651f881d05de0bc44138a7d103d29fe26d85ab8b5620c2538ca3f103a024c04e881b096213d427984d709aa1074248846f0b4210041eb860d14fe009417780e7024a29c2540c1a30539289e0058005144d29fe51f881d013a206c04984b101d6135c27a841f004929f6004800514b928ce519883a94eb1a243984a71828e059a52ec25d03a528fe04e881b018628cc41d8a3f014e208c53e82bb05ae0b74410882704de29c441e8a5d0e2a1c4c3888825105e20dc19e80ff0526275c53a809894fb172441e87451061172600480070e2a1c4c3888825105e20dc521800b00120cf4526882b0aa21c9432886650b9220ca53dc1a30bdd27d651888208fe727d43f94a7987d217a252dc5b50de128fe519883b013a20b451f82bb059a0b7441188270e02295452d4a3f813a28fc4164a778b7a1bc251fc00b0012001c51f86f9107a28dc38a87130e2220cc412882f106e199414284c1104220ac19e8a758aa21c9251fc00b000e13044158a3f10611fe640987f8866309c419882908f1b1ff43b6c0510eda1e32338c671008929ce1e885da8cef19d433b4a718df60ddc5254a6f8d1217a2536ca4d105529ae34485ea94ab0dac52a4a69837217f2533c3fb0bf52996125805e8cef19dc0224a638ab229861e684d28f37204c3cd4a5f82a60e423cec8170f39297652e837706d620f438a882494bb296452dc8250e2a1d1c41e4a5984ea0cdc18a4a57867a0c5252ac2750565294e2c5844b0a7929462bc8536949f19ec0224a498df22922526c00b000e1302525c26f05c20aca524c4b109f6160c2794a478b1e13e2522c4b30a8e14da521c28510410d1e1a3804494831c5441e4a3f896213ec27985830af220f4389882e947b0bb40ce81e4947709cc1484a39906628de00580090b8d28d62c684f887cf0f9c2f44a338e9e20c23dbc80f0f6d28c60048007050928be1e8843e945b0fc427084830bd128ae1fd86008fc3203c3f04a2787d2104a512c56b07e21382511c3df0bd128861e285c693ff177c2ee847107a91f9e24987e693ef1adc249805e93cb081432749e380f2276e0bf82968fcf093c02f46f388d20884022444393ee262c38b89790fce1bcc4ff89db13ee262c38b897913fe03fc388899113ca110c3f386f30e82263c3a3893514461b9c37587250e7e0d441bf8311120e0b2414e89e3034605f24ffc9f713161c444c889e508861f9c3798743131a288c38b8979111a14dc29c831506321b9c3758441144207bc0b987250916194430289890d0218e2379c9e508861f9c4fb898b0e22264438b8979111a) (ReplayFast.packedGroup 6 0x1fec3f147a98ff61ea23bac7fb0ee91df6405877c8ed7202c3b5476790161d9a3f7c80b0fdd1d9640787648f5f203c3d74799901e1e623c8c80f0f211dce40787728e3b205c38e47bd902e20023d6c8170f591e3e40b878e8f13204c3c447b390261ef23cac8130f651e2e40987948e3b205438e478990221c723c0c8190e3901463c580508efb1e2402840378f0200da3bdc77b006d1dae3be803680071dac00147678ece000a3b2c7650005286e0078a1a939f00444e747df85a21f7a5bec68114f10e2e305838a966f09dc59b4b7b8dfe2dea59cc6ff16712c961748b2494af09c452b4b118dfe2c42518c2c3146102ce00780b284c3019c130415d80ca0572046c0070119097e033825e831300240c4418b8012062a058c00f016106b600881ac835700440d543f380260fca1fac01307e90f2e00583ca8793002c1e4449f80d2127a00dc005003500660028018803b001400e408b800e022a037c06f16f90cc61768330895f01c425744ad80e212b2134c06f04d109b6037826c82cb01b40b2416980da05a2135c06f04d5059e0368166970311942274b7f8c421c3a5bec21b04d52dee13a8b3896f30ff43024b778896191a5bac44b0b721ab43234b738ad216c25b8c01f01dd20c637e883094cf1bf45334b6f8dfa1bc256ec27915b9178e1e785e296db053418a4b6b83fa0c4a3c1c78300a12da611e823b05391dfe01b87fb0efd2d9e2b684e08ec31d840014b6584060c4a5b1c31d06252d8603c828296bf194c4b04b5d8236026a59fc205167d2d6e0ba817306252d6600f843e96af087418949c98dfa1bac4e44b558e2225825a9c4a70b612d4637384f0969f09c41894b4d876a171a5a5c31d02fe0a02198c19d06612d262c6873e968f12d43784b458d9a05fc12981e2968706c41584b41879e176a59fc31b0626047450146738ca21b52338c6730ce12cf6102831a96771d1c49747dd90261f7259cc1b905612cde0df82b8871b010401f867c871716cc1fc8600856f0e3402c838a855f0adc37482ae94d31bfc53446598b761bfc32c4b3584ea0c4c18c837d02092cce1be87e6966315942b18044965f157c2b08044965b11e42704b2b8082010c1a74b2982a60e3a593c2950522049c04c4b2586ea02d41594b2386a60a72590c1910bb91e0e4098782900f204c4034b1f83020ca41404b178c8e149c58b4b1d84ba1b52570c07100d60f7c1f48ae095cb152c57246158b7a185258dc25d07452b8e27e8ae296331a4c3544b178de205e43244b158b7a2b0a589c277143d2c1e38f8b06962316cc587c26f0de12c3613a86f0961719fc3244b0984e61bc2583c6470a560c52582c5bb15792c0e5728b018a962232572c039007a222457f85670e8a2b9257fc55b11192b8e37e8ae295fb06141424afb80e201ac02b8af9880a10f257bc0e710c92bd60d985fc95e7005c2094a2f80e201ac51747078e0e1bc2578c40f03a52bbe37c84ee813f027c44c4aed8c1a176a575c29f14360a723c3c78700a12ba60538ae787d21392572c71311491d7e16f875f10d12b8e25889d295c310dc43e4adf89662af256ec2050625027e04f8adb8ca6171256cc2050c912b5e0bf85c495ab08143264ad384e20c52568c6810bd127962de89e4959f0bdc04982fa959b0ed426b4acb830a1712564c5bd0c8d2b1e38a8874958b16d4561c2770de12b0632885c2957f09e453b4abd84f21bc255dc08705092ae60c28280956f16e43234ab581da2192559c1850b8d2ac612e81d0955b029c2714aa980a602fa548c09d09c52a1612e86cc950722643a08a84946b0f1426047d7863a1c923bbca7911291d7e037806b05760b3454143b98772027c2e2475d837e181232cc1bf0c01185654288988a271d4c33e8724877322643298a9085c3113c29e41c98df228d2068c6930bd1027e44c809f10d2034404f88690a260614436817f1132072443280931551072604f8869030a21b40bf889915521f5c04f886903920aec289818510da060c44c883f1036018403c8aad014e028443882e110f21854069815b111a141c43e83b900061d743af8777006e19641e185c287730ee41f084128c2b027c43486150a252ab615d80cf0c2b005c43e85098a0e22320e4c5130a1222843eb84dd013e21a40c2886d02fe185443282df155a0a4414c826f00f221c405382a10392033a4f3c0a715191856036806b00a6024c14a80e504de0302289c09f10d20614436817f113200e44408615111a279c2898295078a21f4288809893cf226404f8869030a21b430a817f0072279c5568aaf81320a5a556c899013e21a4068c18501a221b24f3c0e313cd2aae29f87248faf1f5c4424aa98c2a0a5a553c6510e492a960d385ec954701e42604a8d86a60a7a3ebc8990fae22044f9888d113a14045464a8f878e170a4f9c75311191c3601c80990531142628488990b86194c38645138c2a130403c82948a13027c434818510da05fc44c80390a1221f42868513013218544f3c0d1052d1c363a6889c8a130f1444085091119034619e80d08c2b09c4068c71910e9027e0bf806f00d6027c44a80d11142185438681ec81a3034444c8a910fb3194c2e140d1813e22540bf883f103601bc03580610b822a3c44e80d110e206e40f381e30c2e0aec17382e305d621f443c886d10ca29f41e183b9030e))) (q (q (ReplayFast.packedGroup 6 0x2fa682c127012d340e46188f111be238c40588e09a0328044b74cff84b61de267ec3b309c1324664884be99f711c41eb4cf987ae136267bc50f012d33d61da85c299e711942264cf1844a09aa677c11d020533b633f860499d70b0c1404ce98b721bfc3024ce78b721bdc3024ce58b7227ae37e860493d315cc1b1873083970f1c1df89e88307139423f84e2822317140c18ce50daa072c06980cf022202844f54ce599ca044406680d30142072c3b286cd0fda11f2672c0370ef61fc43b2849f014211e42724ce3830627aa529c2d714a5148616b808709820efc1e38a53050a045c0c3876b0ef61fd43b285450142148403b4ce1814e033264dc5b90d5e326a23ec47d093d337e0a4810499bb0ca40c3828899b702942b784e284b309640c181cc99b315b42714cd783722ce466881e299ab14d424a864699a71ac42c8873e99a309041354a5585d202e452a4ccf86fe1cfa666c7b50355332e11c8235073d2fd62da8bf499930cf414b4cc788c212f2662c3290502330e107839e9983020403b4bef89fe2fba65fc203063532f6127839095430af45504bcf86562f3a65dc57107ca138254dc2bd06a62a6a65cc3c308b2104265bc551196b12cc26c47cb8ed61f2a659c7e107e932c61f885e8995f02bc271437186e20cdc1894cad8a7e12fa655c68f0ae21cc2087c3a3021e0e7a654c45708b212f2653c11707423296088810d097d045e08b8113097d328e28284f29943095c5b486cc993f27bc09e89ca993b190418b4c9b8406192264cc35f0539325e25d8284992b054c0a68316992709740e64811834e0732243c25d102110ee21d8487087d32465eb8187191f0224614c3c718513236246853a828f051c0b34c4589f63112334c1870b89199e33486670089322e049829299130fbc1f889cc990f0d2c1a6804487330e640664c8584420c62641c18511b9320618a821f063531fe0a085b098fb06742ee4c7b84ba1b4a63cc6eb18c6170a63bc37f062531d6221871b123d31ce221891e98e31be42ca86b50e7d31be0a480bc98db0a7c11c82a098d70f842724c6980f60a0a2eac5d50bae11d2633c69d0bf93196248840098c70ed42694c6180d2018c20b887a841b08340f94c5f810e033a61bc081186d317612b839e98b70b445294c59883a0f5a62bc4b30a8e13523c6c78d0ae9315624583fe98a7061456d47a9831605743d487b098a31fa424f4c4f801a004442b8185039d313603480670da5293e33c8a4e98972f6c0c2888e98930f042084c478ab6311625884d49887004c00784e49883127c01b87f0987f0f1c32d8bc894cf16cc5334c3d85aa0b3c49f4c3b8a0e151c2598be693a714044e94bfb84ee2fea11bc2370476074261cc71511f130de05884e2986b134c619c46507ad30c638a8990985f05240814c2d8ee61dea615c95514e2268a614c3bf13d5309e078853c97ab05fc5ea4c258c360f52611c3e109c1308638c89a8983f0f4460ec4b109fa134a60dc4ff09a93066259855109a92ffe5ff815c982f17742f0861f07a92e8e25884b3174530563238c138e3e14d2387c6f50e1d304618f8bb4890f121c2574c0f972614ea606c31d0505302e245844e9803300429a4c0982da1932603c6070b6619bc2ee4c058ca22f52601c49d0caa1b2a600c14d0a752ffe3be87a697fb07043024bfb83760ac25fcc11b012d299e3058a6697ef19943924bf58cca17825f9c0b90ff52fc6436805e977b2ef42f54bef8962135a5f6c0b90e020aca5f5c07309c52fa60038005147e033a5e0c70117812f9e1e884d2890312042704be591ea1a244784be391e61a0c47a4085810a034a5f0c3c508252f7e2da85dc97bb25041a9891297b7018c03381d297b308dc11d81cc97af020425f43bb877612f25dfc701177d2f561da85e097a71a2449c4bd18b7a07ec3244327864e2f3e0448282979b16d433485e09797005c20b4bc9830a172a5e3c48d17012f162a08baa83030b540c0465f8cbe00dc40249c78e02271a5e1c89310b21de25e0c4b109fe2efe05c84f2977b06944e64bbb863e0a0a5dcc25d073d0c9605c82b283030c940c082808fab1f743ea4bb789820a141da817f103d2ed612e82cf073d2ece1b2829e9113124c1ff40f781ee27aa1e5c88900bd000e1e580030fb52ec638a8baf8e3626125d6c7990f0d2eae1e384bc97532ea416d82d311852ea646482d511c52e9e5d382cb05aa237a5d3c8c305862312409c31f10252e9638a871312392e8e4c889790ada25aa5d0c1f70c952e7e16f801703a52e76338804517370f4c2f04b99849209340be4b97837a18125cac35906ca23f25c9c14d02050ee61dc88909723125436080590b392e3e2de8b08971b1b6c36e86469717054405f4b89879a10da5c3c2730de205c41484b8584e60a4a012c06b00492e0e5c188c5058e229a5c1c2d9058a22aa59bc4b309aa134c04a8b811573040c29d4a599166029c482481989ae04a4269481782da178240ac3d709a51c3e28686130e1d204e1678ab890230d4c162839e901f191c110864e90170d4c1628a009003060c2e247fb8dfe2cda3e9c36b14b101be11f806e8037018c00d401980c6006200ec0630039006e006801a8033003400c401d801a007201bc7d3006d000e3e980028fa31f4c3e847c98fa61f223ddc7d30f7501463fd80508fc7) (ReplayFast.packedGroup 6 0x21e444e805500a6015c1dc85a30c2a21c4164835f06ce1cc438986890d1e0a7c1e58895013a1e5c43280a7110a140427d84b50dfa21f444084f9078a29f41ef86c508211e5e41f80611036140c288888510fa02bc0568c231399185644e83b90b7e1d5c43c883f00c20a6c30a88850f2e0d841b18a2f01861444285887d110232ec27183c50f0e13043cc8beb016128be517888495032aa43fd4a2f90ca138c270809d014221e41ac887506c60d841a8883f00c2206c3958a2f0dfe322444a4a2f90f209d4581870505720acc0d185eb112a06e443482fd150a27ce19e8aa68f2f1c1444e806b0e6219fc34484e109c622541ef86ff0bf618140d181b910d218cc16d825d0a220e8c0e880c910c918561dc875710f22c0c281850109f6219443e888105ba1854398850914f91856380806b00aa014c02b835910ea09d43898b4707950ee6581807100da0154029805701a316c401c88850af234a2035ca2f00d616dc1dc406b80d6034444685830c290346581807100da2ef2035c5b711220344440883f00c2206c4428a2d00d621f45108a7d078a0fa45388217097a13042f485ed09ca32e408a823b193d01ae02b85e5080a16dc44880d1007a0f6c038806b086e27cc3cb481582ee0ad23cbc7971139166e109839e8a1319443638725063a0e7a068c5bd01a10f8615c81d90565034644c8509007a16dc40a83d700e201ac1f088850b3610f41ef83fb112a0344568889c81a316dc01e881507ae1424038806b087a0fec44a83df01a1166e1f0888511321bac2db8509007a20541eb83b50dca10742778a810c4e21a42848815076a16dc4488b0300a6015c2e185c70ca20614392874310da1d4c2cd833d166d0f861f08898950316dc540889087c30f844508509007222942db8815076a22443a18a818fb22272284c5b7102a00f428483d6902b16dc58186eb102903460688a9e945f16ec44a48158772134a3cbc5bd013d1d7e18e8288877316f41dc43e18b7a2a0a174c4b30de1095654085fc807328bc43e80391a5a308a01ccb01107e206c01c80730eca2c0401c8d2d00e6095201cc81507c22c0404e8ae1112a1d7c3068869156a2bdc41f806d00d6015402980391036015c388889905d21e5c5f8876501420a0c4328713063a039c1e5809b0aa22fda3cbc871013a20fc40d879710ca02843b242e9945e21f4570889507c21d7c303889d19762c0457b887105d209523cbc06d00d60b9407642e9813a20fc036806b00c2028405588650f0e03b434882e90e620d8443c425596020274570889507c21d7c3068869156a20fc40d87610f2e095255ac06d00d62ad212aca2f10fa2b8444a83e10ebe181c44e8cbb15ee18344348b01107e018457f80a5002e1e1c34882550e6208e40e84aff90e20274036806b10ca02c4076813b02660ba458d887895ef2b8444a83e10ebe181c44e8b01145e21f441f8061103602bc0568af7184632ec1b389cc95ef2c0404e806b00da029c43280e700f22056692853f15fe12fc440436786ce1a44398475f960228bc43e88911606205404e806d00d60f142608af700f221b40738865014e21c41378715144221d40bf8cc887c32b8444a83e10b722a4a1f0ca2f10fa2b8444a8b01013a1d7c69a8891160634941f08815910201540298057007a1c4c1e584b310290f8604e883f00da01ac030881b078a138425e84c107be0f8403c811517d6039c43280a7018e21c420b86ff08b218040d181b910d2338c0e74d359a6a34de3328a929a6b2b8444a8b01013a1d7c02a805300ae176c2ee83b502fe34cc5f88af71102284402a805300ae30646944af780da01ac2608079010e2bda699c1970bb91d7e036806b0ebd34c606080ec8c071b943014b0180aa014c02b84e319b2349458083ca9a5f1bfc3784a2f960634942718ae1145e34c46974ab585760b7c55a4d31813a225430b886916063494448807100da01ac698886501ce34cc1da89d1086d34ce03c805500a6015c260888101262acc5f84d31813a22545818d2500e201ac053887113a210dc3888899083a34c439883510ff534c637f85b90cfe1d72697cb031a4a01c403589d108793496038806d0ad22ef62d8888c945f2b8444a807100d6182c517843d087e22041ef83b500e201b42708569111a16c457dc53f09791d7e15d80ed0ebe2192570c83f00e201ac030881b1a5a3494538887d15f6220427184e107be0fbc1f88ae1087a0ed4311861b098221a444e8beb0d121cc409d8bbc95f7179426e8afb0c360f4444e8ae114dd34b6446805300aa015c2b683cb00da15a4038854b0b6134964488d25111934ae01d803d0e4a29044d8833d17f134a638983ca9a4f024c26a4d258e0a1d5c43c807100da01ac58187530b6222742b4868914de1cc41ef83e906be21f421e85e50b7e20fc038806d00c22c0c3a985b1113a18b42b4868914d629bc0e2873113d20fc41b080510f7206aa691c34913ad2d3e19e8b4e9a3b0a5414881271a393486138829106770ce419d80449a3f09cc2db8295052217742ef812708e234761168044901b1db44064d1b8dd20c5418d812b043e011268cc5b70bc1345e239812b0089345608c81049a2713642ec82969a2306dc2fe4d0f801600242e54d0d8dfe06fc2fe4c8d896632345204d0b857a0a72684c6ef0dce341e15882b5029e)) (q (ReplayFast.packedGroup 6 0x2cfe01c8b3e8ce300e43384b3380722cca597c039165d19de01c8676868f00e41a345c9807217224fbc03913ed1bce01c86f2804300e401040238072008a3f3c0390fcd011601c8044940700e450149d78072275a505c039141534fe0c385c504320a0269ec60f0d4a0fe42ff4d2d8cc6192a524c0390aa6153c02249c18dde27022c1c4b104ea1be4524858309f602ec39f84ef09262a4c696824906360474082432585d60c9269dc2d118d127ee01c89fa966300e45984c7d8072067463e85df08e2347269cc9ad06be24f219dc03906752e1604782ef17091e3e3c787a4940b00e450240bd89de13e428280bc960700e437f82b50c022c0c2fe4d37891e34d625a853d039214d408fc11f185d34b61c0831304921cfa5b6c15316d934ae26a84d90a0e0f5a694c0390ab215740224d258a9e14ea685c35f0e6133fe1a9881985922baa239c03907a22f9c2ed85df103211cc115804499f316dc2ed4ce789161132671c039089201142a680fd0a6d28ae30b8a2a997306445cc4c9f8d6e1cfa644c71111f130de0a98c3698ef1c4c47c4c478c1617f261bc14b0a6d308e07f831897ff0fdc2774bc3859a237a5dec71111e52eb60d38188972f2a1c650878286cb1c5447042a586ca0a9259bc1b303d12c7e233844e96370af45464485829e0e22231c48508c612ba586c1ef0c9d2c0e0a787e69603093454946bb817613ca02fc0390b2e017a029c4b100a50b061608a0e8c0700e408d80448bff180c2ff46b98d72017435d4aff8012338a0e5c00903952bde0098c8895cb20d45e14ae1859e2c7a563c5bb172d2ad62de8ad4955f1aac6734aa989f6311a553c27518ed2a7e24584008b9f173c67d43af875e2a4e01c805e94cb00e45324a838df61bc2540c3b50981297615e8280945f1f5c1404a23863a33aa4e2c6f909621bc24d8c6810d95229600b82d903a522861f48a6e913b1bec13a837f05612266137870101720b9415a4895832218c2448c197052122360cb8294910b1cd429a488181260bc414a487d8df22e3a43cc1910bbd21d637b86f090e30d7c685486d842a08440e6486982ea1bc2432c16d0c911f2e19e8724865f1f2c197483f944610da40dc50f09a9203604984d88ffb024c14b41c9896a0722386c80d0d351b1632986ca8c2b2a9c2e2457787ae136a290c275090312d438086f0807300e444643b98cba2a1a1cdc2150b890aa634886d285470d7c1638a0e82231c0458640d185920a8a04fc25719fd01c6045815d026e2faa036c76d0ffa15da035c483090101860cb829680af005c16c8a5c80ab00dc3fe40538dde2aba01dc47b09061b2a01cc07100da2b943a787530e8a228401c88a50ad216c401d88850a0613ec432888100aa224469b80530e4901563a9874f11421d14452806d15ca01c401c85690b6200ec442850310ca140443e84fb110200f43628053863a294c436833d158d00f63288a7c807701b457280710e9e22843a28753007215a42d888a5113a1d5c035805500a600ec02b803d0ada0f2c0688891013e0184440850b1482141c259853507ae185426c86510e4219045fc89b104e62d3c378839105522b5c14840618e9e22843a287530072014c02a8057114a22742b885730eae21e403086c5063a1c5443a833d17e20b4c08880c30e5a0ee2088c74f1142015c02a80530e8a229403086c50e2a21d419e8bf1063a294c432406182221d3c450806d15ca01c43a28753007215a42d888a500a6015402b856d0796034444886510e4222642888865097220fc030881b0b8a05fc44a870d0a4212fa088c74f11421d143a98039114a014c02a80570ada0f2c06888910ca217143a788a10eae21e40368ae500e21d143a980390ad216c444e88a500a6015402b856d0796034444886510e422264288886505ba101c41f8061103605fc44a84c1097e0f1c1df811110d20e6c43882e30a4314845f8489580f2021c44a489994fa21f244ac86d0f5309cc14b47978c1a27123bbc25d07491cbe30285fb03b218ca362cae50e4918560368ae500e216c401e8507096634ac67c40d180da2b9403880390ad216c43ab8879114a0344440850b148213ec549866517ee219416e8885114a01ac02a805300ae1c5443a830b061e02fc32486c10ff621c41cdc35f141d034601c8757114a22745498ae510f222945fb831d01a221c4164835f073e0e8412d825d026e0b2418e85bf00aa014c02b871510ea0cf45f88a5305022f3c3d440d190f222945638ae517ee0c7431a85bf00da01c42b485b1107e018402a805300ae0cf45f882d314a621942818511110a21f42b9857101a20ee41a8836113961e0c3de87a307360e9412e886905d62dec3bb439b873605743668031006619821dcc83f00c20e7c1d08ca704ae2ffa068c5710ae620fc030872f0d220e846538bfe80731d5c43c88a515ca015402980570772224430a835106c20d7c1ac836310e221d4388889917ee0c7419e8bf105a61b140688881018620fc030805500a6015c3898283079600e42818511110a21f461b8cbb175900e6038806d007216c2068c07100da015402980570a160342362c05500a6015c4328a5311021c4c14183cb00f212cc26a8c45110a2a0444a850714e221f230ac8a50772224403587110e62226438a867f0cca2b6443a40398af200e444243b98eae) (ReplayFast.packedGroup 6 0x37b45498145029e0d446f18379038605f40fd80450e4a321c18e81271a06039c6f8cdf11be7259454e88be9be32ea414189891be2021c4808a01119537c64538a01115537be494891914a622b26f6c24f048e19226f5cde51bd6054c5498a65048e05f43778db30a7537ae29c80fd15262994123817d0dde14d26f3c3091bd210741ed8a431bce01046f28a930206093c29c8deb0a761b9c25a8ac70b3a1d3c39287530eae18b40c78b2a9bd7040c39e85389bd30f641ea85b70bae01042328de59bca379e0a9814b0a7137965498a650206091c29d86ef02f9378e1c383851525378608d81029bbf09dc6974393831e05f2184c3930612016c6db8c8c9bbb10b426a4d5d91e223a44798b7d11c921a637b88690c090e9e378817d0df6070a1c9c30900ba016c1d385b70bae0e4c222844b07aa182c311861b1aba375c1c74ddb896a1c042774d5d8e8a35726eac8d5124624e460888f09abb0d443928c870e8e0e2413b8d5d02fa068c6ea4dd981d603b4090809a9bab26344c489f1127623cc46b8c111249374634086a89b93258c47a8a9d1179371625a8aee87270c2402e805b1b8a0e3c3a88309074e016c02e8dc507260e3c2eb85b71b92375424a86471ba20f3c6ebc3470e49374613b83d51a9e37426eac05b1b6e14e26e8c17d0086081a6e4c05b061201746e28755071d371e53889709b8b0c2402d8daf1b6f040c6d9c11d0e490e9e184805d00b6290c1ed8041020636bc1c783a70e4936be2c88538861337141844c2b932a1a4c4c943099b5e0c24615861b1b8e1b6c6d94c2b985636be2bd84429b571c444d34311862223e2615c30914861b6c6d74a758b8e266a188c8dd1566266a156c6f102fa0ab438143099b8a36ac6db83510612187c30483d5062211942b4858b156a37246e88a75185625da6e8c9a31b9b1c444ce4dc992e613845dac99f07d22542184cdab1b6e09e41a883b507b6290c1ec804308d62ad420e86130c5237242b48dbf0dd61d443e5872503420c74184817d03462ed46e68dd11ba71c444ca4dd194d6373e3ec899c9b9b267c4d286930e612ed64d688dd11f22ed44a04dcb8f9606826e4cab50d72125a188cdc70bae16dc6db827907aa36cc2328ab50a721ae418885f502f9371e2eb85b704f2017425a81110de214d429b86fd088a0c441ea817d0c46070a46cc8d9132e2b2c47a4dc59b5232326d5cdb71b56370e2bd8dc18e4a0cdc3ad4dbf9b5214ea6dec291052e36ee17880989b7325b44b987d912e136de2c88dab9b5636d66d4853885d31bdc2dd82e89b67175c2db827907aa11942358539092e0c442018db18bf205f26d7c53509660f6c1ec846b083a125a6d6c8f511e61f644774dab888a35226d4c30b0e49369e2bf81450b6110a62148da588d60f5227ac6fd09e9273e4e7829c98470cec6114da3829203025bfc0ef16fe0092632c6eb0b6613d463284f29b4316142c08a92999309c46644d9f896632345c0853a963715444d782c309661b0c18e86a107a60d1c4a0875b15360a0c58d8079018a315c6cec50b11811a865b084d88d3f1a7c3508a92966f063c59b4d7b8a0e35ea6cdc6ab0e7d366637682949b0f16cc0d98d869b2f16cc306819113fd36562dd8b089b27350c27f8d2697df13fc5f7809309aa11bc5988c870533066414c47cf8f9e0da25f7c09317dd364630285ff0b6618ca07bc5b30c1a17f207ac0f501ed2ee616d8bb89ae30fec6b845978b2e16545494d7b8b66182c2394d6d816a0bf2276cd6d00bf165439e873900be09dc0e082b909da2b1a6b6cd7b0e7e35b43fd4d7b870a0e1c6bd4d8f82022a4a5ffc4fd17fd36360da82ae81b3136406c84d28b43168c2d084d29b17185c1fd86589adb02ec6b64d8986f60df454947978b661e5a6c3c60d0c0136161b583149b07054c1278a92810b056c042437386ea0dcc5494d818b761812353c6af0d5a2a4a352c6a50d4e2a4a6bfc7af0ef535f613782e3167135ee0df85bb15261ad45bc4d79824605926bbc26f05c62d426bac1eb03d2088c1354d73808a0f4c26944ad8082048425685b0802f0b7c00b80ce9ae3185c2ff4d6f8a1634a426a4d6d8d6a1adc5494d6b804a14540754d6987ee13da671c57f19c531266548c4896a306e437f82b489ef2d4427b4d67812201126b1cd630a6d35962598a411ac714d407f844900892dae19f8b6a859b0b3445782c911550b3616e82cd11f9358645d82dd1275357e38c8717123934260d88d089abb087c1034d5b831e0a42444c5fd111218026acc021086d355e1008a929aab1bbc0c9834b052d354e0b9820700ba2e646a8c6050bfa182c1ff4d4f837e06c43184d459a9e0d2c1a68d449a9f1bbc14b8335099a353652787249a970c640a58104866b1bbc04a829686670cd4199804489971bac2f083d3099635263928d4786820cfc0224d458dd601145cdca4f1735350e25884b312d2350c38989769a8712c43a2896a959f0a44567829699871b9c37586b50e7e1244302459b8432166a10ac2151985348e476850f1a45350608280450296115619f84549a47156c26984d5079a02443018d23067e1c944eb8745191332244794d2391c21d1461c40398072348a68bc0391a2d346e01c8d1a9a3b00e468e4d218072348268fc0391a3d321e01c8c86949f00e452746678072199a5cec0391739)))) (q (q (q (ReplayFast.packedGroup 6 0x383e49e8353121d38167398900822b130408a84bc9bef2ae425983db1a4a1bbc37386eb0c5e308402c8043040e016c18483b50b261cfc35e85f502fa05fc7028df69bd737ac4694e058b8e1c644ca4d25957212cc1ed804114861bac70b8d250c8e3a3c3264d25957212cc5218e1707b6010408185391d2a308455c84b31486385c1ed8041020614e42b483d9086210b43928375096a1bbc373862f06120ed42c887470e72059c5958c7f1a4a02641468e551a6134963168db909c6027407383e11c0a241c5568e9298ff2b1c5494ab99c2e18bc55c805b18022e042248c330e4a0d1c216842b1a4a1d6c2bf8c7f0a6d349670b8ab91802290c619842d183201e402d8b8108921c9418e8431190e164c29b814102922fe469180ed05760a0a5c6c0ad15ed2ae670b862f171a34947238ab90e4a377418e85a30af6315c03c8e5d024e11246198045190e10c411282291d1618b47328b011c1e078a745ce1715722e346928ddd0af63a2c5494e999c0a1c544bb8e9792262ab44604e059c0a23ea692cb8d1c2e18bc692862b085a2ae41e68c191bba375c6f0875b191a39d639c8e649573385c55c4e7386a624ba728caad115d34965c68e170c5e0c245ba8e731a4a18cc6ee842d083a39d4122859c971b385c7288b8d1d2b15f46104ab987b6290c0208ab89c7738ec4ae4e938e3222ea6dbc71112192e366db862f076a2e346f34db79c2e39442c88b811b6e14ea748c6b7158d39c62bf8e709d1f040c6ab84950a713a3632382490c993a2e3578e649d130b0c16b88aa9d0f1c544904e479c8e15f472585350a6e10b42158a430b6205046ee4e859d021a24741c715124d3a0638a892283ef07dc73f4ba18d662e8273ec5931cf939fe0d7817c9cfb2a4c3598e649cf706340be4e7980b21b047314e5b8a6a112c26a8ddd1cb639de02c86c09a4b185c7398c3307ae392c6928041172509161228d9b8dee366a122c5b916ea164c39c8aaf0c9209145494e758b721bf471c858f0d4e19240b986049ce716e45ba89c3148619346008d569ce314e42d88141020539be54981b505620ae417580be9cdb1cfc60785349caf06641484e45937a36b2719ce451b3e394c26a4c0f891e2e025c6cc311b5118be72b8e17171a18bc7198627008211946078e4a9cd724ac4a089131ccf0d4c183462f9cae18bc2168e170eaa1c9436d8e67079a3064643812717a20d3a734c91506be23ea733ca4315912e3637584b314862e32732c5bd1aae1922713c5bd1c4d398e07e8bd1008939860a481730571397e3808a769cbb14d4729853a8c5f30cc317869d156d396e29b8bd10c0539666f082969caf1d0c6104b8b8dde1b9c15c82b105ca2e2a72ac2b103762a4a729c14d1bc1394629a8e451485393e38a892897f7162c2c7870117f62a4a726c9b3137a237a725cc3307ae11bc29a4e498b262a4a723c5471385391629a8ddd00b62e024cfc353126d1a4e34986890d062672349c99f0d262692721c57b092d39061238241045d38fe2a5875a9c7b12f44ae89631c771f644b04e398dfa13ba71bc2751a5d38d60fe864c9c67187431383d69c631bf455e4e098e223822717c27910e937162c68dc49c2309c47084e2d9bda07f4324864d1c57112c3604e2986d61d6a710c5510a7e0ed47104e2783f61932561c6fb158538961658a00961f1bec5874e238a9a011270dc29705220b9404c412b825204ac14b4e1385c60a52184ce13061135766ae88f48613386c1844e219862387e25e89189c3b246438a89669c37152c29f83b5097a256a70cc2e50529385e2a889c297072ea45c1893e9c2b30bc29e4e138aa20c22708c33b052d189631286130d81377625985350a6e30cc6f08ddc9c1f0aec706871505062382706c28311f1382e4d48955135a268c5be897695e7255446e89a312ee2bcc4604e09929e235c4ce897115e622ea5f1cbe311f1381e23283d49a0324a438a89ae97d3240c68088cc95e70fa4579481d97d22072702c91b155a22b2701c931125a24e45be893c9c0330c44954dff8e2224ea6fec05d07110a5613782949bf7244c16188f89bf310741ff4df7924a24843ec89269bcb0bc41494dc78e22253c6e3899c937b26f448882bd127d26f64d989bc9b9704746174c21984236ce38a8da98e222492610cc21125536060bf81e298571bf46c043dd885611ac1ee4375883a0f62184c30906ea37d45498c2b1b660dd46d48d9e9b670c241ba8df51526091c1278dcb0b6e175c3248b811b3e36cc6f24df582a6052c5204dcb9856372a6f5c25d126d372e1ba80591b9610b46cf8de11831372e02c837507ae01040818d9e985716f46f6437586120dd461585b70bae36d46e58a930202054c29c8b81089208141ea86490c16186c3604dcb84f2092c6dfc1ff02f936d61c08383152530ae1ba8309076a0f6c52183d9008636d40a98a9314ca372c0a98a93070207fc5328569156a09e41a887cb1b7e05f40bf81a10c4e30ac6f34de992ea244455688be9857171c61587309b7f1bac6df4de7933626a43ec89ac9b9707fc13c85bb0c2e372c0be4da78e2226921bac3750dd617341ed8a4300820de6607853486eb0c246f4842b086210b41da8de70bae182c31183cf0c3e186c6f58b811bda2a4c6d381531bda2a4c0a5853706f20dd46eb82b686eb0dd43ad43798dde) (ReplayFast.packedGroup 6 0x1bbc3758e16818312d425981c30e4a0cdc1d589c307aa010404d846b1c0e175c1da8ab503b61d0c30e86db004a03040a385ef01ce02742b484e315e725c438889768bdf382457940c1804a12d4259809b08061bbc3758539092e04046cc81670182039c2598e4683b712cc70381c3156a12d43928337063a0eac1ea804101361bbc37386eb061218c46e08dbf17f6059c18d817d0a5e068c0ec81db0e7e03bc33f85ef1aba17ac4af8a531171270e0e183cf1a910eae0e1830904e20eac70f846f09a2292419d8b571c210eae0e182710612387c23783ab1385387e3e581c29c370a5c07182909c2f2a4c0d78ad29b971a045424dbf8202164c7384d99952606ec5694d25820215fc29c4bfb861e07fc7388daf1c912e4625a85d70b9a37e446a4ad39b7e2a4a46ac6e71a4a31fa312c6471d1a1b021d5c33b0bae0c4c5698e1103f2180a0e1c309076a070c46a86191c2e1c94384870b0e9a1d3c3a883ab16560f6c1eb84b3183238cc3148613024e396c02286251a0630c4383c9211566231a312cbfb17222f421d5c1c30c32385c3848725190e11946e586191c2e070c392834d190e11941d5870b11aa0f6431287071cba05c46cc46258dd618946104dcb8966397426a4cd58d121aa20e0c1c10561189674686470c9a189402d8e8e8c3323540e185cd0c3218243108dcb0966154439283d30e0e1d4438484d51ad6049c66a80451cce09dc5e88537101619fc2b48dd58e2a245468588fa9b97070c30f86090c32173446a8a091b963082405c92b134623744a0880b122535ae2598e5d1b3e2e0458dc05b1bc12b0e40588de91ab1d040e143ad9326235449c881311e10eae37783788387070c1d5854b1c410eae1d681c30aa22824311860b0a7e175c2e683b5075612f44b243ab8e8e155c2e485510a7e1af470f83ab17522c6c56184bd12be232c4808e0514012c6e29f8527097a389c38c896087570d2c1d587a900f213144af88cb1016240235ec4bd125d18be05a8a928c3707ec11743ab84de386a0e1c1c31842070c68086bd16ea0eb4306860703861c9430d831d0b9a0c2458d875b1bae0d141a483ab08ca0f4c323864d0c5e30c40bc85f102a2238404d8b471ad637ba58dc725063a1d5c6ea84b307a6321c58d8ddf0d912c6e259892b135a23e458d8ddf122537565ba8e071cfa18bc326857f03de14e40788e6b0d931c544638927122a23ec1af8bb88d7b0eb40e187250c3617341da8dd50c3a372c1e98d0109661c941a3875b19aa100435e8c87063a1b2438a89171246249c450891a8d9326b44d1895512ee23e473c894107d20a0c03c8c190826104428588c101960e9436485e89bab1c9430d86310ea62dce618891e8c370c741da851f085a107421583d10c16188c1e7861b190e0d1c3ad8b5d1a0238745b98e830fe61a247498dd48fe73a0c5d48715118e246c4708915097a2a7408a825d13d231ec1d28ca902ba1fcc2a24b7397523874451883d125626b44d188dd12ee23e44a08c11098209741ab835501020e9457b815716e61382753c4b50af214d2752c715123d3a8e15880d705713a862858d269ba326b44d489a311ba37444894e9f84ee0ae25eecbdd1255291e25a8a469d27248c1ac893882a305447494e9d86be245274dc14909f13a5638a89189d27052429c4e8b8122135266ac44b19a9098e131822e9cfb1bfc5ba8e070c5e193413b87fb1cc2054429c4e7991f20b4c4a04bd397a624f2733ce791bc137c613782e305211af62bc84fb0d79372e70383d50c8e193474680411d1e016c3604b5d8af21af625a85371b9613da0e1c3ad06121c943a181c316ba1af46778c2f8a6e14ec2c88b8096bb070c4ea8e7d038627541d68725063a1d143a187470b9a0c2429b8d9b0a6a04742328c2f008a321c10f8103140a050433f87330de209dc5ae8401039225ac4c48a7912912d761da842d08620f443118b5d1a06039c6f78df11c0a383c73388db134224fc40589109ccf294c45588a7090e22ba0e1c7450386399c739c91f0e32262a738c73f181e14e2733c6e7075a175c2e6830919a63494323852d0e7d34966928a9283870eb43a284b30dde1b9c392831d0e861d1c2e683090b261af439f8d9b0386381c326853903de03c47308e55923e24d473389068387016425986ef0e4a0c742eb85cd06120ed431183cf190e354c326817d0a66070c72a88db12ca26ac49f88f704ba0b3c54e88bf016a05540ab83a49cab2ea472380b502aa055c3bbc8d1131a1ddc49a42138da6084c3654e4792b623b454e88b49aa719140fd853901fa01122f7c953134225d41f485ee8d7b164c02c805b0bae17345c085350dce1bbc25984b50e7e1af430585f507aa05f40218d529bef23fc487890b121a2df448140e585ee0392552c3e915492fa648d890312620d4c5f44d258dde2e6255cc6b3152518be7038e8d15250eb63178e17157212cc39283db07b20f74521831d008210b42188d251ce237dc3ad834507560eb404d80ef186237bc4704df79a4a016455c86eb0966290c6fb864d02da05cc0f786471c2e0f741ed804107b210b4738843108a61c9418e83750dde1b9c3178309076a164c12287470a7218b45958cf101e239840e2827b03c60aec178881d0cfe247c1838e05022a383c6268e47133e2422723c5c70b8619746bfcd7f0311)) (q (ReplayFast.packedGroup 6 0x374413a86e11b8217241148e2906251b8629588f905aa05fc2a58a2e8d7316dc04d85e103221b844d389a10136178431486b90c621c0c6e08709832a1722381c8db02da152c392875706820cfc13680451632129c0b5870312211b8604d85e103221b82371c71112e11b8604d85e10c521ae4318816d032a05ac2e48dc10e4a1d5c18e834104da01142538475088a18641a887111bfe26945dc88d68c5316dc04d85e102fe14ac0b6862911f226bc0ca816b0b921c9437086db0dc60c741a08ceb008a244c381c475088a362430c46298ea61c444c5461984f20c6c1288d8e8a571f2c0cf85c88a53292426c45258966292426c8cf709a5148e6f68b6488ab1524711442b953e13e21edc54709a50f5626984d90126146a04dc09b0aa211bc1ed809b0aa20304237860b07a90cee6e9899a861312f44af40c1813611bc29283db01821862131cb9517b907d649287111255039601280e48387321c70d40c18612026c2e481c308aa14ac06041c38dde14a464040c184c6070c13c842b083a026c2e4833f0b9a030418489fd0626125c0fa8628838714940e142638bae1734292809b08de305c19d85d70b9a1494060809b08de0c242e485570a961d6c13183d5083a10ac30886b90c52148c24b46299526188608084548677149404d846f184908767088271043a0cea308c5231c6914962a8809a8a4714ac22a41c39412026a060c09b0612070c23785251a36148c30883db04f20302308c5251492115613c8c80885309c437843339c0624ea131c33304c601121ecccef1cb10eae4cf892086e31bfc5fe433b86760c4a131c1f504c50c46488835f127d07764dd82c90596232204dc09b03861d3c22140c18b9a1bc204dc09b03860c240608ab50a62051e13c8b3c8183026c0e180c11ac607f429b81010a6a112c18489d9145208a42de8b3f17322a4a04dc09b03ba0dc406081c306120f642b48bc70a7630040a386270e4a0c3c36d86e307562a4c2c58dc706210eae0d78250862325544d1856914e225da0a3c371028e0eac1da831087b3070c13c80c106120f6204dc7250612070c0ee814706e2030422a8bc7180214ec35c862d04f20c3c04d86e51b8215ec2bc8a930e0606bc2148d988137070c0608309075607740a3837108aa2f1c29d80ff0c56300419f8045079a0cdc187831d086210b435c862d04f20ed404d8dc083c306c415881df02f9026e04d85690af615e45498e6f035e368c12881e11bb2059430843718e86070c0608c2f01fe040413c814703ba0eac18483b50c5a18ac2168431083a371422a85690b2215f454981ff06260c7419f8371008a059c1e6809b0c22187e37d8e6e8c23368c6d680e71bd2372471d8a5311761f6445b445584f20f6622a85f8828f070c0a381c30182173413c86f10bae07741ec8dc10e4a0cfc2fc857b0af215fc6cc87028bf314d429b846501fe01121eec90d06be24ea1ecc1c30182173413c86f10612221461780ff04f2119430f41dd83860c240ee8b7519360dd613c8205048b2a4c080831a83bb03040e183ab07ba0774307861107b20f5c6cf8043034209e42dd824483bb0f7406081c306120dd46cf81010bf2188430b8e4b03ba3702309c491092a18120eec1b30b7609e42bd8a930c2607fc0ee82510be21bc2310c2791b3e03fc31983cd0c3f115402245f98dee39b42c685911bf22a4c35b8c7e86eb0f7406081c307560f6c1ec8a4306ea010c30b8c010a6a06842fc8dc30c3b09e4309c5bb15a606f454945f98dee16442fc86ed1c5d17e62dd8ad30bea31fa1eec1c307ba367c1e980ff008a17de19f87248a5f07e40be43dd8c16070c06085cd0bae381c29d8279048b1bc42fb8725061e05f2060c1c3096609145218ab5048a12cc1d580c107b218a41da83dd06230c446e9871111e62acc46b451598a623121eec7410181091625980c10386187c7038ab50dd6030425985d7182e010425a82450c3e381c31086ef0dce0eac18487510e821c24385874f1316026c012851502a237641ee451582ce2dfc05f83dd85661c444d1895512ee244c57488c0848b182430983d88183070c06081478ea6110a060c1c3096603045218ab5048a030431681c309660dd452183dd061214546e086b91a4a390c0a38a9302da07740ea82508a2b0ed41d586e70dde030412281c30c5a1c9419b831d09660f6c020809b07b210b452186eb06121d145fd8dbf02ce0c6c297873f0cfe14540be817f03be22745b88dad1be6171c67589088a2b18b40d181d916e237242f58dcf132510a60ee8250848b12cc06083db00860dd452183dd07b2070c1d5860f0c2e068439282451b82349437588d50af6270a122c3ab09660f6c02183d90c2e06841ba8a4303860c24122861c818317e406041db9a72243a060c1c30bae030421684b30852381c25a81db0a29100e49c835f1215076e25a840303b503062fc80c09387270c37786eb0a72125c1878db093871bbc37585f5092a05f418785388c3b1bbc37386eb1b7e18745ad8cc315a517e60e187250966182c1ea846b1c0e181c2eb86ef0dd60c2455a861d1b8234945c8857b0a720c3c0be85f90bea390a30ec6ef0dce1bac5fd831b02fa14bc2fa873e8bdf253c4ce8a7912e1030625989c307aa11ac25a84031c0e175c0e180c103b71d4c3a28d250c622ad435c8e43028f) (ReplayFast.packedGroup 6 0x194c4c543499b0a0a24517862d0c5603bc179801f069210cc2168a6b034620fc32887f3068e155444247f38fe61c9241fc689168a17121a4c289145e18ac077883f066e0d1c1a480390aaa112404d8475094218943758378907f36141448a2f0c5a18ac00f883f0ca2169241fc7251b0a0a24517862d0c5603bc3ab82f3003e15542e4866d04ce29ac41f81a308c612bc0f1848902da192a6c2ca2f01de1d5c4c64d318b9219b45e840ef945e03bc3ad481b8a1e134a077c0ef1b9a0a24517862b0a22206c31680ef1b4e007c6988653107e1c542538d471249206e517875b01de206c6e68651145e03bc6988da6880706c40f140ef851228bc31580ef08061d6c390854b01361b845aecd471c9d206e2a58724890312cc40d40ef945e1d6c6cc840301de19445058d8481df0a24517862b0a22366420184810c5a007c0fa809b0dc2351c7408b5d069e058c09380ef01ce0bac04e8db18e2a24544708d6511f52d763448225045228dc6268a6b14de068c1ef81e316ba0bac38a891511c2246c47d8b5b07de0d7c50d8c729b33100c2408289145e18ac060875b0e421b846a38e82880728bc201875a9acb0d7c6394403890207d41448a2f0c5618b46b28ad70e4a19442018d859d0234c61448a2f0c561444316801f0b4b1a243658499107d100e3288163007e04240208511003e03fc35c812d0ad215e42bd857f00f202442d28ab305760bac41f890b127223c44af840312de0d9c1428187195612fc55085c308ba2b9241fc689018220fa559cd31152609d41bd8ab29acb23d456b87250ca217142e181871d06058c08488391136147c07f812d00f202444b183c7198612fa56bc9d70e4928ee49c82d311e112062a5848085db1d6c6938d3883eb0a24517862d03ea0d141768ad70e4a2a5451d4ad785da0d142e4819914751fce2e4871f03ef099c0c641f5945e1d6c1448a2f0c5607d406083da83eb152c1448a2f0c5a07dc0fa833d184107d63928651071a17140bf81f504e236f20fbc28903ee28bc316862b0fe6152c69c804115a619445b28ad71ac70d346f88e990ad209cc0ecc04115a60d34148829703b2046c29c85bd0c8205f25b2c041007e08145b247f385e2349c69c8d63190e1fcc64384a7003e14442a584371aca1c8423a4d65888a10126b1c54b0e4a194456b829104e207d269cc54b13ae026c4edc9db0e49349e28882f1011e058c5b849db8a96321c39086e1894e2212278c7251bca023c4eb41f7851228bc315862d03ee1d6a240ca2f0eb507de25a854b0af214dc0fb85010af21b841ed841d09e2376c63741f7896a15e4139854b0a6e3a9c0fb89db1a4a120463784f10e220f7c537899c890312041718171164d349625a857904e6152c29b8ea70892321c569866d0c06063c14b49db9b4e11246438ad30ca219b42e2860313b507de25a857904e6152c29b8ea705e207dc610833d0f9603fc1488469033201120fbc2f1096a15e4139854b0a6e3a9c2248c8703ee180c6f24d1b901e2d5a661c03719631fdc2a24c7385860a7a61dc20502f930be2de817c984b0b4c45448ad8e2a22b20fbc19904e634742de8e2717a207dc7154c238a1e349a517c753145e264236ec6dd0e4914be13c852e982f091c18a4bfd820614e25fdc2d30d412e5625984d28ee31dc45ba4b91863e0b4c1cf4b4384ee2d0a5bfc06900c6220c1f484148c370ce40cc8271052106360c6861a96eb006420b4b6584e2308c0224b3f8b7a09e459f4b5b8d2e32c21b6c36d06de2a4a5abca491ac9006e00d81d2967b019403383a2963311e42f444a9895211d2569cc870e492ace18a831301fe26ea528c715118d28be3a98a298e2a31ca504c09d0199276623085c293871d6443b49bb83fa01124cfc013002217b246ac5c91ac52216224847487b712cc28383da81830ed456080c08fe711c4060470986560e82364c14102320592295ccb50a1e2fe2290c2db05ba229a144c2890a421d5c4c84521851226bc36d89410a5616d433285210bc224ac0bf8197153223e2295c2890d92188c2958e0b184212d41448521149e155c07f85370af22642364c289128214ac4d688dd04ba268c4d486810d9a1944442428991aa393c36d89bb0cca16d42f081910db626ec33285b50bc214ac46a8631051205b432684490e12375a144c17f0cca16d428f899f063a1d6c61d8197175205b47418e1d0d92192432682770cfe112c24086c10fe608c40058c4d0e2a248c470891512360a244f48081137f2bdc2f449bb91aa30824cfce3f0e4907d638a81f491ab1484527855701fe14ac33288d50c46267a2f7c7110bdd267e6e686930e22253c2218a7912e212d452848d58a42293c07f852b0cca194434988d50fa61c446ff89a5150a235a46ac6930e22235c48686a9133922162908c208a5719bc29086db184219bc2da852b0bc113c625a85790a0213c2432c1910bc11c2e28784b3137d1c0e27c842309e514a625980950a511b8625985471d411b6e2e980c08d73358c29c86ef0c820c62314c2751b090c4618889ae8c2329245204521813614842da85e10a5618442e48bf7068201142248ab48c2316d41148e2d0c222fda295c5b50db62192290c5b70d7226bc314809b0bc205fc29588f90dc2188c0cd8e0b0b9214843928a2312251b8635c89af0136178431488dd02da))) (q (q (ReplayFast.packedGroup 6 0x1b9460a844b089234c429b81f301fa292a0f9c0f10c6a1af44718bf111be08c41a981f28d7b03c431a86bd06020c0e1818e548d7b24d4119c31f172207cc11983068397072c47188df06a61d9a0e5c9f50d7a1d9c54c8e0506a62f3c25e8909108e21bc0e546bd926e24e4425887711fa1af449742619c9a18d448f873f04c20e241b6c36d186d1d9e4fa8b4502fe23b459e820917220c7c12983a1050608bc08681ef060e03e43d0876b13120eee4cf895b07761d9a130c35113ea08c45a4853701e224d40f9c9f5168a23b410a8b3d17220c7c1d08283060e04340f987c10f7e1ecc3bf87af0f8a062c130865b0b860f1c1de895f109e255c4808a2d19fd2d261a8853f0b921c7c3918e4102fe2d14370c9371272212c43b88fd125e238c35ec9310d7a28b43704b45967a2a6447788f1108a239c47488df0b8e28b41df881888571be43818b4908560274242835100ba0a7c4848901108e21bc46f88fd179e0c7c14180811cca19441564aeb95d600b258bc1991be12bae37d873f070e0e1457589d515252bae37d836d8e3e0db2561c4b30aa214dc35c8ab38a6a03f42248a4b93ae398a522c923124e245c48d8b7d124929063d2815c946f1ac45bb4a2f88aa338c29a483f8c7603f429c483b892634da410c5171ab12046463881111f51fde0cd8bcc8fe70fdc6e247dd8896203a3e4ca93016a09bc1f04781896a14dc0a48702872709cc1c946e1877e3244161828106022baa35ccddd06f118a637c8bfe8c4b1d0c01645a79586230a2d2c13d00d914a65208cb5029637821bcc379148112862258d1a88671be45a4443191262dfc43d40bd87ee02f2216c6fb199d0b8608182e0885716340a7814b0a7a1be4381842a87b70e0459f43799bc232d21b6c5bd162d030601f8528805b00b4060899085db024424042358d1a17ac11a86cc8513170426041f58102072a060c757051200b44cd89a3145e26b443088a30c56101c31681c5128203044d486530d0207d41b688f90fb217ac36584570d9a2b4412b83b305d90db64d489ad13360db41ed83b50fb10db6610838d133626b44d48653067a09c42e2817f1b7907d64d486810ca6250443088a3080e026c1ed896703ea23e43ec85eb0d960f1c1df86cd15a2095c176c479093e1fa43ca87dd0f0606ac55083f283eb152c3e58c20818300b44a08289133628bc4d78861107a228c315851f0c6a07d432889d702120bb447c8e790b8a061c06085c307b6259c15683c7010200dc141831f0f010bb61448a2f0c5600b44d781f513ae19442a5899b0c5a0bb45b285c502fe34946b141f5935a25042a5809b0dc22b4c47c8e7907b6259c4cd8861107a228c28f81f512560c7c54c83271a7e383404082ad0396196c1a4c0370fee151425e40ef82660572016c02d051228bc316862b1332261c0778dd283ef129c21b40ef81de23bc0fb83490eae24da1a4c8b705ae152c4c989970d121c5449081f50ca2275c3368a0b0d9a03fc35c85690b4e1cc4096839716c107de4cb89930a961a2400f85110eae24dc38a892103ea19ac4eb866d141603fc0b186b90ad215e42bd857f1a162acc175890883eb152c04d86e11a9103be69c8b651d0d00b60168dab005a28bc07788bf03ea07dc4eb866d0aae1d6c01c8e4f01fe1ae4314856912220d245568974869312d4525853b06da3272156c5c50396170a0fac02d134228bc4d5868903ea23dc07782890c560ab41a4850718ae2fe452285690e2a1cc44948351028d0d264eb81090ca222fc44f883b0a3e25941a48757127d0d262e183c705a2021c53f8cdd19850ab62a5802d145e0a24315809b0dc22d74392402d805a37340fa802d01de28bc144862b06920de44c489d7021223c441a88591126194428f825f12be12cc2838c5707b631e45fc83b5148a14ec74085cb0af219040bf814704f20ab212fc5c50b86061c219402d851228bc316862b080e07d41a4865108622ef46d38693038a00b2019cbf909a900b62168031004e00b401985c30d9a1b2c4cf8a6f14d608d423c849f07661fa43f887950fba1e0c3e481ab07e6097c164835d15d510c61448a2f0c56101c0fa83490ca2275c0848431085a128451782890c5607d407783490ca2275c084843106f203042e185a5096632d460e8bf9024e2904646853b0b3a190464a8e828b4b194445e85c5030e0b5c42e88391136275c08489631d060f1c0e582ff0efe31a43e6875b072a0cb2250ca2f051218ac0fa83490ca2275c0848431080e1284216c689146e17142e18c4d0d9629bc0c384570859128628f889b1072217406085c50b860f6c0c3896308670f1c0e5803719622f5a218c8f517ca23b4410886b080e10cc473850707b610c42d244338b8a170c36686cb14de0f1c107842d88f231021bcc53f0aa217243368378869303bc0fa8289145e18ac04d81f7085a0d246e08c2086930f6c5de8725063a0d245298b54885b07dc07781f50a7e15441bccbbd069229fc5aa43498e2222ea0fbc09b051228bc31581f70692010422486e1110a128431286eb1b820de21a4c289145e18ac0fa80ef013607dc6eb83490dc21d6a1a4c75b07b61c9418e8d4706ca1c546f741f7851228bc31685550b9207dc71f40ef81de0d243ab898883ef0d1c0fb4349869236141448a2f0c5a18ac077875705e6007c53581a3107e) (ReplayFast.packedGroup 6 0x1de2132c265036a07aa60bcc1706312af62db8abc9b0302ec5494d37896a13bc2798a9f1a6d2ece14f8bb31d3935ae48f895b126a22d456188ec9ac73a146ea4d598b8a171c32883b51109354e13b82b4921f261c4c689491516262a2c7c5e91311162e2c5858f1525145646f890d0a2a243a485c90b11e9350615e829e9a47348c69fc71107b934e6245853c9a6f31bc29e4d3584520682699c4b509de2a7c29a4243848607aa692c0b90249348e34987309a3f0dfc59f4cd387b6334a68dc25d11b9345e57086609a2b0d6c12b83a29a130fbc2f44cd399a60dd2667c7051973110c5a2471d8e3a272a658c35f057a273a31cc2570d9907c60f88638993f36d456e4c9d88961ac44f24c9583ea0a0236dc665032e2d2436d85e0992326fc45f4c8d93ae39925c2c6b30cca3992368c2eb1b1912be23684ae8907120c23d86d08cd3197433444ed8dfa13b2434c27710d10d0e1a18b8497df0bc45f7480f8d86203a3aec6ff0eb9273e14f80af015a273a5cbcd0f172d041e6a0810698f3308c69142618aa209820f0c27703c121a60a58e60895b16ec4344129825212b210ec043043931962688d6a97df12c45f74c5b8b1a34d22c1c37f0b050bb62a982ec87b71acc1ed480f8bca203a0e0c6ff0381274e37e89d2988f1b94632475d8b761d72620c5b3188d309e26e8d9297ff16dc65c43258e020c925fec6f7193d28ae37e8a2a84c70bfc13146258b6e18925cac551172926f613d89bc8f2f1bfc3cb488d84e622325f8c1411a2908b61168d1697bf019403383a4977b19945ef4b45968a263a5bfc6fb168606c41c28d7496ef1a3466585ea96e71a2c4e5469986c21a6439846958d2a2d960d485ea96c31c444a04b458e9e2d12525c5b50cca292a5aec31f14b92d167528b44969316d43328d32968b1d0470045e38e42178c6434b1f962e1c9408e834e962f11a433e4b0d833a37c2584c1971a3d2bae22e8cc29497176c52585dc93ff16dc4ff4ac3863e316a4ffc19713fd292e7038c08945f076439f49fd8e7e279e0a589d98a6e2c7c29e49bf858e279a455c11b0131042e0858741115523364b688e9119a314c4b8490b91de194c47948c391862a1447148ab82161d3c5b94885910a2b4a432c653150920fe0c78b26870f0e1c549482180b639da408c5b71611203e349868113511f2625a8b8e8f8b065c68c4781878a25522a4c041008611242a48a2f17f91d9e0bf870380f20a52370c2bf11ed047e29a811f0a79190e25f81f5811207d2085c10b005a1d144c7418b8316072c54946258cf606542f045a7891e113a299ca4f0e4a1784114834e8a571bec589442b921a25c450788ba87770674709410b805a1d1408543938aa20de2182c34b162d0c0e49e8adb126d042e0858e7286031c6448f41f3871a1c920ecc05b1bf9072e37d83850e7d062e37d83870e7d042e01687450c4a042c31686650b6a00b436d85e1032e05b432684490c921acc3a38ba902fe28dc3188463031612cc25a85330a4e10145fb8821063a08a439d80451526048c0aa80b50502340a0d7cbf70a6e08a408e804483171894085862d005a1d1c2da86650db617840bf819702da192433f8ba913fa09dc0c581af1272232435488fc835f2a642d388f08317248c49388c7122a0974408410b82161b6c33285b510c9042e0168745005a1d1c01681af0d661ac40e586eb0dde12cc119810b0e76062c0c781d913ae36f4569831d089214e432680f103de39520c5c4b50dce0b8c3e48d08821700b40d786b10d66072c25984b504661bbc37386eb0c4a071448f83011c9a2a4c0858725107e275a085c12f0cfe18d428f831d126a07cc182818b02160e82180c6b10602275c31d853901fa1cec73743018d661ac4392873b16562a4c6a981e084671724293866d1c4d072e01681af0cfe189431581c5039614dc29a873301e2190c224863b0de2026c3928ad3063a33bc097878104ee098448f8e4d0c6a24d40f9c9f5046623c443588df11d217ac2f48353053e0fbc0f9423393ea0a0c1198e051c1e0d4c1aa8081189a242c4df890284c314ac5ca41cb805a06bc0e58733171d07ce5168a1a83971c8c2e4866d0aa214fc0d7851f03e6247c1308e4d13ea1b841808e0506a60d5c46f8bd703950c0618088ec84c300b4399873b0aae098413b89fc86032e4418f8a9904a605fc11781ef0c8a309c18342618dda190c70a83e083e706bc01687330aa214fc35986b10c4a18ac381809d152602ec05b8e4d123e07cc14f8301060a0c0a0f9c90111be29fc45541af805a1d1c0168ac30c4a18ac0d786eb0dce1bbc39f81f304c20c244eb818f03b10c2656984490c8d09860e2842b1c9a07cc1a884b50dd6247c13089d70e420e4a130c51f123e0d44392864904c20c7459581ef043e04bc1838045021224d40c5c9f5168a23b410a8b3d050601d407c879f0f421ebc3b5818b0d7a0eec42c895f03ea0c2235ec45d13b110ae0f983510dd60e1c130865113ae19b43908cd1096a247c1c982bb1a12007c215864185a624d2215c8ef0b8a06c46c04393926a23b4375831f07420a0c0ab8079025a03c42998b0d060d09863248a371aad07ce37585c90a4e203a0d7c02d038a2bac0f98d310a6e275429a844915a6275c31f864101fa2a4c0d7839283e700b456186250c56247c726842b04c2)) (q (ReplayFast.packedGroup 6 0x3863a280e089ff067c5e640e181b212cc070887d09fd154e37d8b1489ff1d0406c820701c20dfc122810b096615445a48e4b07a903861bf80e0894314dc200814903910e4e259853717f232d208cc5ed14362b9a070c245040e042c06c84b30aa214dc3a385350486112407e804513ae16f43928e6302320c7411282290e6630cc3788b15196a134c0ba89b5012e038435081e71a050dfe06c820716ae0b862a8866d0bed090e25985510726392c1e981af1779081e12285690b1a15f44a4898914e225aa0f9c7350c2103663a280d881cb264c4a58a7912d9036607280d9048a1d0425985510e8614dc29a8a9f05c21be469984f909fe31bc0a481c307262c4c61941c38966154429a853701fe090c216837f169e303c5fc8cb681cb1544072417b83f22a9a072c74301c904662db81950bb903960bd82450966036429a8a9f0a6e039437c8d3309f213fc0a48a9318de123c13b842d143e30cc1c940e58e8e1d040bd84b301b214dc29a824503e6042c250855318ca303c5c08c1900b6039439f8b130711039628d84650dca1ba437d8da30a2a00fc08c8207066603940cb81c281cb26d4072819102fa068c6fb8b231489145652780450e4a08a42ee44a1986612820f9c0d90e8205ec25985370a6a091407f810104f2090c28a873706160dfc37887250b9e194452783d5196e2e543158bf91bee05dc07180e11aea230c46c87c303e514561898d47088a2a4a121c30f0de61c920bdc7470e86017425980d90a6a2e0402c8537048a1d0465b8b9506f201e408d838103fe2d3c04b84ff01c603840bd8a4f0b6e178444a85da82f70e0402c805d0c5626240bd867f1602090c2f4889d0a2a230c4668dbd03e6194c5da417b8e7e10b43748b6302f503663a180d88aa712cc65a84d31cba146c04885b71b2507ce4ce8971129e2a9446b417984f22a4c0ff8db5062503663a0858d048a0b8406c8735096620442c680d903e61d1c39a87390e7a164c2c8824509662a4c50f8b1302ea05e4199825104a629146fb8353172235720f9c0d909661cd455e40d98aa203642c985531b3e33bc0f98b928aa703642be858d048a1d04259874709430f541708a451aba0ccc136c31f17f503662a8873501b105ee17089b50506357206cc741048a128456f86ed13f603640ff8313063a05dc1eb845300860ed42c6857d0b2616442b484b309722d3c3a3873905c21864129826d0c3e39146d68df71b7210c41998a3119d60e94141807917d6043426a851b018602343c9876b030e261a06cc24515be1d04250857d0b1a12cc65a84d300f2146c07184d30a36036437682b30e8e0b841ea86ed136a3574141831d02f60c4a250c5911b690b864a98975134e26ac5be89a0848b17ec12282e10b1a12842a88d9b0b721bdc25989d50a6e14a40a58e231bdd128612285fb0b1a0b842598d3885c31aac2dc858d1bfe12845098a92848b17ec2c686f7096609142d982e10d46181c219883113fa37ba170c5fb048a0b8437b858d0aa216cc25986f10a6a303c2d3454f8dee3832170c6f7048a16cc25986f10bf6163458286210aa6153c17081b301ed188621984b30b1a14d429b8e1f0a52052c5498e231c0509162a886f70bf6163412285bb168e09cc58f42458bf61ae42c684b313ce1ad42dd8245149227dc1c1862093ef1ad437b89f71b9d091637b824493cf16346ff84b314262a4c2a88e0e8d7315442fd858d0dee12cc29a853718662c144f385f31d361ae24f3c58d1c3917ee70d855113ce2c1455f8d9b0d5616e437b84b313aa14a41ff8e230bf5386e4f38b0509662afc69cce4b1b36154429449e78e8a34e42d989e7157e2c1437b8741096615443a385351c4237245c04d398e8a154469c49fd8dee016c4fe4d39960a2afc3a084b30a6a30cc1ea8b1f896614d461985370e861d1c58f83929187230c46c49e78aa2386a170c7410dee12cc39f89e702ea0b840818d391b21386e70d8e230dee12cc2d986f1157e2c1429a85290e7e169e0b785a708d21782711c5d301353886259853707aa0de407e85329c3f12cc29a805d00b22e041bc4e1b8e86386a4f3c05b13cd386e2a887451c35387637b85290e7d386e3a084b3157e14d461983d50a6e2c143a386b9163f2c7c02d8043089d385e4838b231269385613c85bb10e92afe37b8abe960b1bdc5824e0f9c0614d2582c4b31609380e37b8e029c1b12cc55e4e038b763722122c5370202091255fc5910b26380a517c6b5145d230e4c586cd118637ac62988d08c2312cc55f45158a2a2422019c4b30c222924019424395262c041214e09916e242449089bf12d90eb61d689229a231abc6884e058d5e193a701ca9307fe3a42122c5bb04f22a4c6da86b7048937fe1c08bfc9bfb124424a85fa9bf325b448482c1116d233646689729bab37544b14df3891e122c3ae4def9b9e29943f385fc9bd3093c35f4ddd82d617726edc2490d7d376630085fb049a1afa6ebc6af152537563418960848b17f40de81730489373e3008b010bf53726247848b0bf5371e2fe84930c0137161e78d469b8709e460b4dbf9262394447e4dbd92da252c4c98909154a234a6ccc9771226366447c4dab84e2305a6ccc2c11181364e2ef85db08d20112667c74f199d177e2ef822b0bb5363625a8abc8ef320dc42d88970ef136164198857111e) (ReplayFast.packedGroup 6 0x247c49a8a9911d90a760d4829c890306742f18df0888309c419e8d5a885f06a41ad829c884b1f8c3d8442184b6195c366441d989a293436686cb1952027a07bc1b901ed0f6e3c189ed015a060a1d5c013001e139442843a98f4a29fc0ae439b878212f21a9c2150b890ce61e28a21098205fc17cc0791991072e2dd81b31b8d040e3a18033020506de3a0898f01b2017422181790e8e1acc0e5839b067206dc21983510496090417c80d90d6610cc12386f9096a0ce40e5874700b2017428f85bd1cca28143288109171e26d44fa888b06a50be637c84b50066042c4af892f120225741648e2511960a7c04e81c909e610042828421084a07ac0f382f902fe06642e48d58836f06dc4b543a78c7e304a1cdc0d902f21acc0e58747036e00cc28f86f717fa16e41a88247140a192408486510cca25ac25a8b8f136a27d44ad8935167a0d4e42a898704be23b210cc91f120e0d4c49a4117949a045c543821907350e4e16489b8836f06dc3a3893487031eb40c4433980b201745c241b783e606dc2218b4504620364393851f02f21acc0e58245988629344c4888b123e091427084e5145a1692180cd0919fd0bb639f86e50dce3052174c3ef07e2286c27141b78e8e06dc49a420b86420e7c105830685c32cf404f89ef06420e7a112c65d0b89075e19089ee836f137406c8bfd070a092c1a887431bfe263c483898d05920a7c05781d707be138406c8dff17fa092c0eb888b10aa091c35b85e50462017439385bb07fe0c040db898b11a2192412e865109061c3436641d7955e39ca0bac5b31aa1006e12e801a81b316442c98a930e8e07cc0ba81d70ad216344b584e3013a03620ffc665177a388c2f041d78ad216344458231044a07fc498882711fa24e40eb84e283ff08942c6896b0a3e1c9c2b4858d046205e431a83db168a222c0ff8a4d048b004c4c4890707e20fbc67f42258ad21634270896a83ff2124491891b11f6138427183f1015e1c720f9c03312b505d62c6896b02f21bdc359856902e907c670b891e83af02bc5c64179888639ca0bac4e107be2b1a0b4c95114fa265a081c90f12b5038600f81e681b31bec1c281bb1d3d00ce3a18032813721ac625886680671d1406c817900660f3407080d90e8212cc2a8874715a6321c61189d7012a09cc2a982970526063c17d40338e8203640bc83d1013605a41e683b501c212cc2a885370e8e00cc08080fd021601144eb85bd0aa61c94731831d044a08a439986f102ea040c5fc82f909aa079427e8b831a061c1c14081d717d2061446288a7137e2322081c4b30aa214dc2408c7900f226f414140338966026c2a887470a6e05e406c83cd07a20ed40708103007e03fc176811d00661c9432884fd0aa6170c0ebc24511dd040e02282e1020505a606c83cd07a2038425986f70aa2366c2dc86ab13aa37d46f78c5918fd026e3a0858d01b203840bc81d70b261644259874703e607fc04d85530e72154425983b507a207c426a8169191907c668281f104032b04392416987a20ed4267842f05f205a44cc8ac11cc905a654989b502d208042de8e650c9e1944298812d063a0ba40bf83a91a06170c12242e98b960a04477409b8b1a05e40ff80e103e61d1c06c83d1076a12cc04d86510e6a2c542e181f083ff036407085930b220bb44eb8e7483af164c2c886f70d5631fc4fd841d070105e62a881ff01c2036425989d50a6a14dc224846302f2030460e804505d2363c2948d9b0b7a09cc0c981fb021610141d3817d0872075c68e8ad285d301641ed810282f307fc0bc80d884db26f44da88f684c3188c43c42079d122f0c45441ff8b1a038406c8741096615445ca8cb70a1e07cc72e844903fe03044eb8ad283ff1d1c2b4855303fe24a449f8911192225d20ffc91f11da09b46df40e18e8a038473941f19c1224da0e1c60b0b66177a0bcc4b310360e4a070c1ff0386153c070827114920ce4256826102f1038607081c303fe03641e8854f096614d429b8cb503e2010c130844e83e3180c23487c4838727840ff81c3076a15443e586510b86261a0e1c74101c207fc10380d90e1612cc138827b05fe101c2a88747067a1f2c60e8cb7038614d41668651162e08ac03c844104122b3c0e28989130e262c2e281890f561ec43d98775003a241c0f88973075622f20f8c681046a07c2103c27105d107fe07080d9040e0f442a881fe84c3017406c83d1096616dc2ef819503f209e431183a6840f0384103826083ff12cc29b80ff03fd09863a08999134e26ac32980d90966154429b8cf504c112b61c181011901081e2a880e1096614d406c853701fe07fc6078b81091612b413c842d0c5211dc2fc81f9076a081c3a38d4706261c941a886510b8636e44ca89971066223c42b8909132624dc40c86811a1112862d988748757029c06740e18aa203821c0c6f70b76289a0dbc6f7036d03860708e72836f185c0db85bb0bf9091648483ab1bf1090e31680210871081e02083cd03fd03862c9859101c22a4a0ffc4b309a633dc65a40e181c203643e587251a8e0cfc1a083cd0a4903861c080e103fe2d3a070c5930b2203640708d4702f1038625983cd08d2098429d40d98aa209143a080e11342090c02d8953040e12cc250897501b20dfe33f8a7881b3036410384b3156614da121c24506fe081c085824301b1))))) (q (q (q (q (ReplayFast.packedGroup 6 0xdb2211c423052116262c48a9290630b8c6be881b8b762c0a40cc5bb111117462e884d8902324ac2598bb08fe733cc24786488fcf08142da85db0f8633cc55a45f582d617d42ee46bf99c63002167c2cf15f9124e32c8d0d09261afa0a1c14502860ae23f1c68b16321b2a2fdc05b0bf51f763b083bd13dd1f2613883188f871bac3d8c649091e19323cbc6ad16f11e4e37584b508d31924327846908991e062588b8e8eeb0dec65f476780b601741c7459984ba2c743288598838f19a432e81c682970c64189814b07211cfe38989408e772b444bf4737840a281a128c6eb07a209820deca93037a355c35782508e6b34a46b94733812a157426a47239bfa373a38ecd0f10650dbe1b783128e17063c6f8470784e6356a36dc97b12fe2b6c4c046b989b61364258851a8d6f16e463346b585ca2fb2359c50717cd1a8e59583d68b1f144400f858e8caf024c325c50b0af9186e171861b16621f2a322c7150e36250401989328c7f1d84310c3b309810c06178830081ef1bf407b852703721e5c3f3814f1aa5187e00780110542211a30cc6c70749184659884cd1aa917ee02e83908bf31cc43898689130117de23189850bc71c5c4d445df840a19f22d3ccfb09b5169626984d508e2180a2cec271067a352c5a74599914a2f545e5459396be2572135c22704d5164619e8b0c8b1f12ac313843c823328941f481188b1b129c5c4457d8ab613522b3c5070ab62f9a2acc03f03fa28122a9c35f053e1cc404e85690bd20f7c27b454f8a020fec27b453d82da01bc0f145318ab22d4a295c26f18f914a6010843e8a4f06e430686fd0b66371c07b82770ff62ffc6c045258dd21b9c04a8d1288df11bc14b812b09a2159a28ec8870066228a0ebc32303ad145e69e8a9289fb24d448388b5137e247a279c6eb037e2222256ca291321121e18c8313029632f2131cbdd04c639a2242ca5912d1120e482835f1265118e388871312fd10d613c8a1888672e945d7892a885b395c0224427812e01041eb43b98cb60ee2211c19f00890f660b58888875b1d3c4c8420f87660fca0e3c5c50d9a083c0e38d7e874f16046b44389879a136a1c3c71313590e163b384c086eb13044b3436d8b3200cc2ce402d806600b21a4c01f166d0c063118b0885db063c0d881e8855716cc30585da853b05fc2e3425584e20a4c69080950456011210cc4cf02362fe44eb888483e716cc5b741f1826a04cc14f41d99596235a0e4c033039236cc0198719125507266d989a8836f259c3c0899a8317369c4d6417b858e22fa081cd9b070a086207ec4991639036646482df115d02f601d8b2d0d9500ce3a2874101fa00cc05e84b50a5502f63a3818b01fa036405e883b03b210ca05ec03301fa1be46c64033831603f425a8033017a112c4ea8c9d18b614fc1fb81f312b502f673980d9017a062c07e84b5085a123c29a85c90e4605ea05ec1b70316016c07e86f9096a036408180bd0df200cc28e8d368207062c07e81030a0a1fca0dbc18b01fa31c41fe86b5039206dc1558c2a836f03f406c86f903161d1c51784b51c29062e07e81b7152607c412a814f03920f7c0c5867f0b1d062e0db80fd096a2a4c0f8818b1a6230da0f8c18b01b200cc07e86f90e8e06dc0f88a93053a291c05b87c91ad50a7612a80fd086619fc1ef858e84bf02dc651425581b206dc07e818b096a1be45498d9b0d560db20f9c987141a25220c5c18b1ce507c625a88d5067e327a0c5c0d9036e03f45498101096a276207ec0fd131d05e664a84bc823f1a345b240fd82f203f408f85b50cca28da08fc17906ea03f4019895b07561d1c48f8935149a036408f87470e86147c445898d130e120c476818705a60c9c12f865b0b820d2208fc6b10e8e112c17681d904ee016c08f86eb074e275429e864b0e4637840a8c16d052d047e22586b100b61f7432785c902da0f646d7410b82fe2d7207ec96b02f203641ba81b703e2062c08f873b00661d1c10c85b50db6042c5de817f02a2199452585db079e05ac1da86fb097a14fc5fb8515035e2a4c07e81230dde055415881911ad9054648c892f1532239a08fc1f103161cec0bc80d9036e07c410c81f306ea062c0858255080a13cc13b867f0e8e1bec3a1803314f217ac0d182b9016a16f428b891f023e118c22486450c76290c0be843502fe24b454c88e506022e3a08fc11f0466054212ac0d9036e086454985bd0df61d1c12a84490c760a7458783018a4e2b4a14ec92312720eb44788b4315860bac45c425584aa14f4119853884ab03f443489d70c99062e06c818a84330e1c6cd41f18e8e05e40f886ab06ea0954393851f0432241a12ac0330d5619fc415887f109e2464480895f0bd20fc41808b3a83e307cc0f8890706ea1d1c393851f043308644c44245834e07420f8c17903e609143a381b706ea0e240a2848506a2241c3a389350b721bdc164825505922cf465385b90dee1d1c3a1851f0592293448f898d03e226fc0d188b50c0a0ffc21184270c2e039c4688079090e12fc260832115d50916483851f00660dd40bc80d90e8e366c4ad89890e4e086649a8219048a0b2414e437582f232741ba838309e50dd60bc84ad0dca1b9c37483750d6228dc4ea822d160d0dd61ba817889e706dc54944ad99a605e21bac1b706e90f6e3bd8a870eca0f6c0568c6c8907) (ReplayFast.packedGroup 6 0xd1430c887682570b2c014802b008e012402580271b0a0714031806901362f6c20b817f076a0f1443f8609052e1364116812b0c8e1924233821f0089182603280790126338443146078c12181c305889f10f6273437f886f059627624e6c9cd0c0e226c304889f0b72019c03189d510d60b540e881a319da31324eac60b10f6181c4ec8609113e0b7c4ea886293b3226c2dc806700c601a45ed841702fe0ed433985e093ab2734304889f05b60b2c43b886f04de2c940df86a78b721a9c30249cd87be182c43d806300d210524e1c71310a511565e884551aad26e628386e714c51fce0228d2914c1072628081c883df07bc3f949b585a6270a2e4c5c90c4a00cc2a889670a7e2872406c1930f511f564ad84d110191f3604a8a4e865b0fd43ea83c8844b12cc2fb401b830a0b54112877f0ef61f343b9801b065918be37f81c10c5e0aca4c7c5bd1151249e114812700891fce3f9864c8d3b1a74324491f814a121a47dca79134522a6324864d091e1132407cb990d811fbe0b9860084970c4c243814b049617f2052cd890625028605280a113991f1e13b8b388f7305ac40f47b593021a0c4bf4385870a171a3b8c80f13451c8e30b8a3c8e1315ac2b787868ba3185c534452587d224b2250c27909411346598834b1662067c3d48b3109a21892237c2710a4a2cc42a8871f033e11bc312452584e2256c3e58a4f0cf202542928e110ba21bc235ec6bb18ed1a5e34b86bb8e8a23b234bcc7711d61a5c46f88a9006623e415188e28d2f23ac4748033191212d401988f90b7238c41b246298b7638c22d6c68d16e5165e459808712b1097e37c85970c52097c5494585803e0bb22a9c7010b0a1aea2a4c5ed047617a2074c2e51915015609e80e900aa15d227ac133074112be17584ae816f1bf44e484f509de02dc2dd8722895f02e423ec27716a1116654383b9030e172a1d8cb0305610de601a846108b21f745e48770866f1a5c1f341ff897e12f45eb8c8e83930fec25a85791c71045e25785b714e500ee01d80c183920ec201dc3790eae2e943a78929035e0304470803b124216d40cb81fe80772e942a5803b0eae1d3c49481af018223845698449123211f425e83b5078a11d425389168183246448a871305a60cda01dc75700761d3c494403b922a00ec3a2892b174a1994490866b0ca206bc48c847d01822384643826f0b8a278c25f40c185a6045a01dc9d70212199449086630ca223ec3a78929136a1d1449389150b86171447d8873109224ac13181af01822ecc10a8919027a00ec1e38b9688fb1af4412887308fa04542e385c3042e1524661447d876a0f1423e88e10aa60b4c4c7447d922e14fc41288730ea61d5c3a28927122a24ac5d2871308fa04244eb89da88fb330c2a2865d04b61fd436a86cd0fde11f22a9c3370a931c4c1bcc74512550cde184882510e62474019854b18420cdc4908367022e330c0c38c970b8d045e0198c210a960cdc4908367104a21cc42484bf17ae12f40bc83bf13da045a1b3c6bd17550cde2da81ff16962fda184c0890f8d08663448552835f1c543938c21174a12cc2a8891f0eae0c243928219066e16d40ff83d3035e0d3c2d1857c866f1544392831d0eae245425983791cba0d9c22482d3066d0de62a884b31a5615f42d1854886cf01e472e828308920cde56988e0843315442598cb7172a168428585ad043214da184c55109661944332866d124211542e183b5172a168c1bc40c1923e1d4c1af8731072a0304470891f174a152c3938c21136a0a6c4938d6306ce16e44dc89211b6219a4347835f104a21cc42483090f6a1ee419b8509015204cc38487dc937307fc5fb817f14450c26344835f1932142456581ac8183247c5d2854b0e4e30844da829b104a21cc42487530eae249c48a82631ac6342c2dc867f0d1e0c24328866513ae248408485c50b862ecc10a83b50182246461483c701522e5a4dac2c9131f1d5c48a497383721bfc74f419b83362cba4adc1971a8924d62c280b70a9d1f763ee85c2924b140c5df41c7806a071a10cc5510431248e13b8e5e919b09dc6924233846623322c4c26f0b1118a625886288b0700cc2c1477584ea1dd235ac26f0d69243e3558ab68a830b64649439b8a820e6a2aec0910aba0f4426d48fd8ade32ba45cc71512391afe45c88de875f34441d7445588aa1afa46cc1911cfd23566828736875f2a4c35683ae874f14041d348158dca1bb440a48cd8ac62cc43368e2703f61f0c22648c981263862463ca9502f9230e04884da9173238c1af88f8915b30c46d48e00869f049c114828f069d229e5b0893a914b22b446046b18d622ae244ecde307fa1d7244ac9871316194c4c6426991ea09a4477488581f62db418a814f09ed06ce0d98a2a8fa7191448a43718b720ffc1b8459d92660d6448e43b19abe249438d897e86ef09c419e8cc90632046c2ce433790e62124028426991ca2a2c473423f837e226210dcba90eaa08fc5d48ba705760ddc10d80331862231c19b8add0066237438888d684370ddc3a38c31118e0cdc3e98bf1043508fe3ab8ba8843709d41d8823f04360c4a11fc27504d208fc189437786ee0dac52888dc90f316e4697405380a60442434ce350ab2123c6794589811e0b94149446f88de1c9220cc4191b49161e2c38588907712dc55e436d892a)) (q (ReplayFast.packedGroup 6 0x18ba07bc851057e217c008800d001e004c16e88550a0e2d9c067885300f2315a068c99f10b2185c0dc86ff0c0216e411f40b7933e362c42c4011857e217c4cf8859001a003c42782ef039e210c05b884101ee212c16e88550756033c1a286fd00f22114008884703720eec6bb8d7d10ae02ec165884d07f60d0c6b886a70b021a946f44011857e217c177886101ee212c008800f01a103de15280f710ad0a9642782bf10be02dc42081cf1086267c42c8011001e0eac165884d1b161d8c42340f7839e210c4cf8859054a0eac17380f6816f073c42182ef10c20afc42f899f10b2004400783ab016e12bc425884701a30d7c06840b7909e267c42c81cf10860eac05b884d0596215c17980f705490b2e006801317c10a96423861f039e210c1778861057e217c008800f054a0b0c4248331108908fe388885a839f0eac15f885f133e21640e782cb05be0b544238841047e21120e7c84f133e2164008800d039e05fc1b4884706d62114627834510820dc44258ab1180e21721b8c99f10b21bf452a884905de1c54430436b85de21840e88369108e003400881cf02fe003c1b586b510820be4067436b933e2164008800d06d60dec1be884b15262ac41fe885d0d4a1d721b4c011001e0a821a2c00d001e317a1a1c3fb0c2e27244e940b78c2e0fec28280b685df1d1442a42bf8e9e2152122c581124908b638082eb1199074638a8848834f09cc015412b8c1616cc37e83fb0f72180207dc767071e093c1b8409b87062b72034c0fb15ad012602c805b014a052a002c027000a30b400e40278256012445180270689019e04a8e1080cb1bac6ee40638dd62222014c4d109b20f4c64387a8804f00a4437802706be2cf2025c25117cd01263a2888a8053069c44d888b00520bba016c2210b49009e013888a805300b46264027804e21bc164875710ed009e0338069004e218c16e887700521d64369889a8053012411640278576009c43582d310ee00a444d8c4d009300b43a588a2805b19fc032886700c601a43418689112e224c0dc86ff0b72181453483df0c2e105443d40298576009c4da886a804f0194433809b04de1c1401386eb005600a42c28617005a221c38982ee808f188c295402980ca219c122888f005214aa015c18f1101009e0328867013609bc0e88027048a223c4ff802980ca219c3068430804f0194433804b0092011c015802700520afc313861711362b94626868905df1d1445142bf80ca1614433424590fe0d0c43d41d1812622040cc8d6e81371c044664065834e019402380490052012c013802b01360afc57241a78ea6222a032c8a300ca1d0c44d4065914601943a3887680cb0bbc44f8047009200a402580270056026c572806700c60b6c12281d1034e21ac177889f05b62f6c0bf826f05de227c16d806300ca2f7c18e8297052201e417285f2848b0bbc44f82db008e0124014804b004e00ac04d8ae500ce01940348bdb030a1b4c58e824517be0e8c340831f0cc20da43e8880485df105c02380490052012c013802b01362b943a682bf91361a2462641a7834e21ba122c047009200a402580270056026c572806700c60afc122409b8256122c43b84c510d6119c17786ef0052012c0158049004e011c04d877900ce01a428e889b18961b4c5ef8683063e228c25088728a3b1314435851d05dd122e262886b05de1d4444f848b113614760b7851c89171314435846705de1bb403380691896122c5ed860b02fe1b546028c60898b0bbc04d82710181119e177812b05aa0b2c435826f10dd0bbe014804b00560124013804701361de4177817f08ce36142628adb11351316667889f05de05fc5ed82db0eaa21da233c12b05de05fc5ed82ef05aa065c43542ef85de21ac667889f05aa00a4025802b0092009c023809b0ef20714033806300d2131428e889b189616cc305887b03a2068c20a8c6107be0ed42f086510d9e19fc34184671b211316262889b0a3b0b54014804b005601240138047180e36140c28bda898b0b5462585b30915105e3a088a285df04ac20b85ab00f200a4025802b0092009c023809b0ef2018c03280d310c6131414882ef05ca21dc4378b3d06be1c5c28e441785760b6c20b82908b5716ac43182df0be116ae2fe85ab10ed17f616d8297063a2f7a2d5c2ef0b5517ce06988628917019c0348bdb02fe19cc2ee44678dee228a22ac5b90d39026e095809b068b21dc3ab888a81371c141a2889b013616e4033806300d20e5416d8bdf063a1b5462681d10ca219fc0d186470c921c942fe85ff08ce1b9c37b8ce7091611543ad43458e9a227c3a18755114621dc16d809b00ce018c03281d10746068c1af86b70dfe21ba1a1c3c518c1026e04d812b913e1d3c445409b81360aec09585b905b60b7c16582d510ee218c437886b068a0d0c1378291164a05b40df86a70be62812116c7591135026e30381c501362f6c0bf822d04e617c614b84c5863a2f7c20bc34510ed08b603c8bdb00c6181c0e2809b005200ac02380490096009c6c2806501a6218c049887f0512019c0348a7d10f6183c36a889a825700a401580470092012c01386071b0a16e40e2806700d21b9c37486f50dfe17c437e889f10de220c165812b10f6183c44d8c4d0daa026c5ed86510b8205fc11682970e4a14fc03c8609098a21fa116c065063a) (ReplayFast.packedGroup 6 0xd1415f83b9077a170a03dc6a5130601e4169882f0f821efc3d982a50772170c1e383bd078625641a2894700e601ec54688b3120a143c35b425185fe094421942f58da61b3410b845b03a109463a18980840f0b2405783aa817b01ac05e41c3934600cc4be40af815e0a7c0b7c13f09c5000602c840712ce00040b785c90c1616cc37e8a6707f612d4300824d0b1613e4637853682df244c4608977014e23e404383ad135e081c2f28d9918da3a5c0c184e5027e0bbc3f0862107e9000647c805912ce230404383ad135e244c103883d0bca101c4c2816f12ee029c74b8cdb18da060c272800d05e61f841fa8001095905be30585b30dfa299c1fd860103460934150809d132236842a7411784f230ea02cc60b0b6601641e8881f02de21d430585b300b211cc5398a4f07a2070c59884d90cca19e42878d7b103e02540b7816d124e2fe418c88ac80b30f4408b86090a0e182c2d983d1103e1b9c0b5860100b2143c1ef8907017f350c27280a71169016637383d10c16207c0b58c410b6629cc36b86ef0ed6045c373860b0b6609441e8881f0e1e05ac1c584b114e60bd421d850d05fa0dcc15c80bf00b219943a3849288770f4430442f5822e0f442878608822f1b9c12883d10c16207c0b58c4107161bbc2d98a73099210ec17a811701223a8c3338de31bd1045e377860b0b6629cc12886e707a2207c387816b1882132421d82f50ed60e2c010843f022e1d3c3ab82fc88770f4433886d9012214a217ac4c904a20f44305881f0e1e05fc2d98a730ea219e417a8021087616043ab8a110d2d1dae30585b30dfe0ec60df83b08e1f0f440cb881e8bdb19343248821091e2c02267c95b0052133c68c405180a21f3a2a4c5ed0a921a7217ac2f50e1d1d9626a84d301220f4c2db85148ec709bc43c452187a61f5206cc52101b11d86467803311b91d7e1ae81f1074104d61cf813507491d660e88a408ea3293c04886088337351c5fb819b17790d4e2cd835282c301cc14f40ed82c202d4076426984d223ca3a6c8d70ca22a123a5c6ab113a366a2c1c1b10b051d0616f87f08e1b16e471b410f821e00de24f80370fe11c262e786f08e0b054c53246f58bf611a2030c27300c11bb608e8cde8a570204044852a8dd31bbc3758a7907d219fc2f686490346231a370c8690fed04ce09984e2899b182403c86eb099a1784392817f0ebd041e2b28563166215446a3810708691b3e2b18b310aa207ec4c742d585aa2bf2111c6eb09a905263ec898c828305040a480ec83d707a411181ea8d6f0bac5b8405592d226141af86a513060b6c3a9898104ba0e8c09b8a0112fa1bf402a86910d1e0eba02ac2db04ba0d7c0878a8518f60a7c2cd845b08f6015208dc2e504e20a4c148816d0f92012408d81048d4b1d3c4bc469d85de1edc0d543d98b660f642ee468184ee341a339c2a51006198232fc653126d193e2588c1a8c87063c709463f84de03a214cc2f1053118962dc86248c5f024c44646258d5a193a30fc71f1d16275a30cc24b040a088433e42f58ea20bd2307c4f31bbd182626d86251661181e04982f11382308a254c5630cea0f3425445ff8dde00aa279c6ff096213ca2fec2e718a117ce1a785e08be302ac19845ad8a1e136a2d5c3cd1839169637782dd05b622dc01588d28b3f269c47982c3121916162f589a28b0708146174581974e236c37089108a8f0dac2f444fd89fa25aa295c331039d147617381ce804f2eb42e3401b804e006a006c00d004e1c221bcc00d004e0de2050c00d004e028222cc02708b10156013805483ff009c00681fe898b003401385ac895f009c00687dc838f009c0e344ad801a18fa0ebc02703ad0ee601383b88233009c08c44a1804e0034386448b801a009c61442e9804e0ba21edc00d004e0f6a170c00d05c101b6006802700d905e6013800d02f11076006841c88cf009c4e74003801a000a218c0270cbd105e0138cb0813f0034013809e83eb009c00681f4882b009c66142ad804e003415643af804e00343c640f5801a009c07a43ab804e00345cb432f804e0cba1c1c00d004e2bfa1b8c027001a190a1b5c02715ed0da60068760868b00343b24331801a27b2179c00d004e272a177c00d004e1e1a173c027001a1e0a16fc00d004e1db2165c00d004e1df2028c00d004e014215fc0270ed50a96013877e806f009c01b423f804e1dea0e8c02713dd073e0138a86839312542cf40f79a52311206ac6170b720eba068c6fd0f2e375a05bc7470eae12b2009c71112fd004638d892a801b215400687571095003615f885f001a211c164861e801f063c464400d8756215400688610066214c00885830e362122006c011057e217c006800f002602dc4218c4310a2350c42a84fb01a2210406a884d002e01e4566841281ab267c42c81c91385034600884fb0aa6267c42c86ff048a02e40df8a9304ee0ae41bd81d0816f267c42c80d11aee211405b884105d62d4413a81d0816f0afc42f80b7109a0b4c008800d001e004c42a8413019e0ed403c80d510a22d9c65b885281ab2aa400840d1857e217c05b884d0022003400780d110820b7442a80cf00f22aa41d540d180220034007801301722144209841509ce2d9c1da849910aa15a4429850b0a8e16c406a84da816f267c42c81b90c2e09dc05b80d107f203dc42082eb1036))) (q (q (ReplayFast.packedGroup 6 0x1b0c16482d3120a23ac3a2826f130a0c1c2ce415582f212fa0a2c115011217041424069801e1d5c499831b12d212e441780bd0b8a0b9c0c281ef00d104a65e7836701c2048425f837102f217141948430824312ec66e841481c312f42e38187082901a625f8cdd098211745e781ce807f0f7c39d400f92b2003c01f82a4801f1d5c49986a513060b4c007403f92b200fc4bd87270866118c2ad85b50cca2fdc3e5831d1a8e038447540678b6638dc30684f280b30b94317403f8e2a247401f86a50b7e0164482872712b21d4c0348d4700ce25f42fb80fd8dfe09d433585b910f213cc55a82050c6637cc6c481e080cf1c5448e8069068200fc4a3806712b21d4c4c0855b00b2241403d868914f225a45e08097188901a63ab89330d4a260c38a891d12b2156c03388eb0c2a05fc01f89470ea6260416987250ca201a44678059120a09d42c1846280d309745e4818515e22c72033c715123a25643a989810ab601644828275007e251c35289830b7e1d5c499833d0f9603a432888b300d2233c12e8a85173e1ed40bf8ad70cd6019a034c33d05c637c412a817f0cd61b6a02cc9590ab61c444bf80fd11d601a44eb805880d31d5c499806912b203f44758095155225a42ad803f01f20a8c45940fd8eae24cc352898306be0c6c164806912f61c444bf89590ab61b0c14d803f00f620bc03a86691a82247404e80c515ae03e424284fb0432311427b897d07fa04a207cc0410a1602442bb40c59a820c746a383a105061d7c22980c5021a1d62034c6a513061d5c49982c912b201a44758075123a1c442ad897f0b6a19945fb831d1a8e038614083d3142901a64ac855b0e2225fc33280598f962e9201fc95900b225f401f831b0eae141c152804b8d4a260c49989050592120c3448d0b0bd20a7c10c84df12d100fe02c89590ea6012c034850701c200fc69482770e8a261439285bd0e2a24743e58d470682081455a83cd140617b424784db02fa36243608097034203e4368403f8eae24cc021803f0ab62b5c569833f03910386034866d00d225ec69486510eae24cc283866b13ae038467a84da81c3180c09380950e6e0722034c7450bed012e4ac80690cf6256402c8753130201a4328897d0eae24cc2838d2900961acc46780e112b623aa070c075123a372c542897f0cfe1a2468f898480d30f4435289830a0e1d5c49980691a52012c35988cf0dd60b6c2f08197099a23aa034c3d1032a346202cc75300d2256402c875712662604152855b01c2233c12e81bf01fa22e42dd89810dfe1f2c32886cd0cfe1ed459f860507f2362207ec8cf130225ec47588b918a625fc2dc8117040a34d40d0803f1669038613b87571266185c0dc80e1123a01d441888ea81c306e430b850704ee1bfc03d875701c2351c29883cd094e050c5ac8d7881c3156c07e80e10e4903f630b86ff039503860dc86170a0e09dc37f805900f61d5c052806f044205b407080fd0a62177a07ec1430d92305c1e5406992b201a430b80fc80d32564034875302421d5c2ad850700f61d144c282b70e2225fc3928c9b1a8e0e440a2853082431d5c02c890506a201ec57189690a0e0a943938711056e25fc2dc8a0b0cd6275c09087330c3e23ac16088b282431b9c377861880d3256403480fd919e141c3a98981054a1d5c499825d0d4a260c2ad8905059201ec2418bb907460c740ab87250b62194407e40698d4a260c3ab8933120a0b2403d8ae30e8a26142418069013a368c5468d41123a295c47540698d4a260c3ab8933024212ac4c08483120a0b24388897f0ab6129c252849900f62b8c28385af02be0e7c12981bd02aa1c5448e8d4700d1057e2dc875712660c7439286510daa1b2c1ce867f02be1b9c57a415f8d4a260c3ab8933059225a42be861f00f2338445941218d4a260c3ab8933120a0b24283807b0ab616c40ab8745130a120c38883a112fe0c7456b815f02420354373857c80f701ec152c7451309003e00788ea82a70b9452b88ab199101ee388897f0e2a247403d8153167d03e613a80f90149054e03d85690eae24cc1a8815300ba091c3a9873d130a0a9448283459a1617e43da897d0b7211a2152c37b1171054e0a983510eae161c1e58b290722123424882a506371d4c4c042a584ea1d5c49982ff00f615a436182a5060f1d5c49986a513060aec16d82d305ba233c47588b3067a0a440bf819d03322cbc27886da854b1b0c3528983130a20bc38885f912fe25f467485b9034606e432388cf0ca2275c3328b1d177204244bd886d0b862b2c22b832e80f712546c1807a839323ac03a891c80f71ce43a9898508c610cc24a867f0ad21d5c4998d0b120a072403d8a93029a051a0e4c7010dfe20840e44251937622a2007c6a513060b6c16482dd119e241400788b2849b02b41b5424986ba0bca106cd090bd617a41b58369154233320f7c2750536233c2cb82eb064a2dec4b4897d0d1217ac5ad869c82630c4c07cc31b0682337a03dc275049209343ba83130dda0ae203ac2ff072a01d42ce89850e8a25e203ac6a513062a640bf82d3063e0a0c12882ff198a0e841cf8c11119e095c38c80c100f625ec2da8bbd0cca2fd4306862312fa251c03a81ef060d01d6086813100ea03e43d0879d059613141f3407b82ae043418f882f00f60834183813100ea03e43cf87a10f36) (ReplayFast.packedGroup 6 0xf44758053001d012e01e88eb001e1d5c49986a51306012c029c2d3179d012e00789470eae24cc18d803d11d601d448e8013120a09d40018701105e00fc4bd805300ca0ae402a804a80cb0d44025403f8cd200fa02ac6a513061d5c499800f007a23ac16980030972027405c88b30b2e0e6452940538d4a1d5c499831b007a23ac03a891d0026241413a898500061b0c0d180530f6a17ac0df897c80a71c043328a5b1a9e0192025c9470d4a260c3ab8933063600f44758075123a004c482827500061c044c2800f05a61b0c4178711198a25fc01f897b0cca296c10287e70f86353c6c481310571004e4c286a513061d5c499831b001e00f447582d300061374361829b06be33145e7829f0026233c029897d009610bc2fc8501027a251c19b83ae80a7003c01e88eb000612e403d882f0686251c01f8d9712f500fe1e28a9d098212f404083790829004e0018757126600f4475898506be0c6c66a897d002616e437e887103461e5c03a891d09ba1b0c02a8d0b0cfe08141a2403d8d4a260c3ab8933007a233c16d803f120a0334029897d0e8a26142418a00819b1d14219405380a6004c1524053800600fc482803d119e13743ab89330b720cf43a2898500aa342c1028add0cfe1bd201fc757126600f4467831b00061d144c28433067a046c066897b02be25f43448a850ca21f2c2b08b2f0b52067c01f805282bf1d140018433067a26140758012819b00f4467874508660cf44c2875712660c6c00186c3019a25f4075897f0f6a2192075c70104de16e40df82050f2e0292066c03d119e1d14219833d130a09bc3ab89330636000c3448a850ca2194c066897f014a1f0c491403d8006003c25c80eb033a00f413782e3045a2c9a01ec31b007a25f40758745130a1d5c025871112fe10cc33285a90f9503ae4bd8179007a25f40e2827b0d4a260c3ab89330636003c25c8271067a01f466483771be20a4403c8905136e0bc408f88b3115601c452b835106a603342e287e307020bca066c31b0ca2194c3e5897f014707f4597407d82fe06642e28b2f13e500fe001831b00f61b9437585b5007e13ba038c1590146033201ec00f000601ec1a1894700e225ec1e28afb0e8a072c01e800e80e306743068745177a17da001c0eb11d601c44bd8745130a000c2298c87001e1c440b7897e80e3000c007831b0cb62a3a001c6a5130603ac47587571266057c00182db119e0b2448280710ca225ec2e2817f0e4237c2001c0710ca21a944c1800f12d21d5c499831b02be25ec07588eb000620bc65380bd0342233c03e85c502fe085420a8207097e1c0c48241a1801e25a43ab89330636057c0388651017a000c653897b105e2c7409dc5c514fa085401b407d92d2000c07588eb05c60bc409d890480e3068400789690eae24cc18d815f12f603ac001882f194e078429f8b2f097a12fc10483bf03a208fc3d287910392233c12e83a300e201f4065838303a5072600789690a7e12fc03c80eb11d62cbc1a5855f0eae24cc0e481991be238444828a59151a24720f0c0eb11d61d140e5c7cb0865072629f8b2f097e0d2c03c829883431d5c49986a5130603ac475831b0d860b24482826f060e05e648e87450e2a26120afc0eb11d61a944c1800f0eae24cc0af82c905b60b7448288cf11660eec0ce85b700f2023c5278a810bc1057e07588eb0e8a2614001800f12d21d5c499831b105e32ac3888ca712fe19942da815f013e0e7c18e816f97ee14fc59784bd076a13fa0afc9e9086619fc3e58559165d03ae00186a51306003c4b4875712660c6c41782d3194e05e4075897b02de157c33c87450e4a261418e8cab07420e7c04f8573026503ae0bc815f120a1d5c49986a513060b4c0078003063625a46538075097220bc33481cf082a12f425f8a7f06e20f1403c859705022b6c4a3801b0f1214444678cab05d61adc00f80eb02ae02741d184e30ae6027a0bcc00f08a605bc1b3897a82df1d5c4998075123a351c3a289850e2225fc5fb86650b6a1584128415f8eae24cc352898305a6003c001831b12d2329c6a08aa10582057c654816f01de1e8c3a2898519560b9c12b82a882df1a944c1875712660c6c03a891d02be114c6a3800f12d20b4c0018cc51a8202b45508ca70746345412e88cf0e8a2614655871105e625fc0b78bf70cca16d43708b2e82df20bc4bd865b095d057e00786a513061d5c499831b12d20b4c0018cc505822a84653882f03a21e940ae83a3013e32ac152413b941e22ca034c13b02dd000e3ab83510e8a2614241859d04ea000c5978b6b0bed000e0bc88eb0eae1d144c2859d0906003c18d815f105e068418e87211a8e114c001897b00d219a40a281bd882a0552001c00f12d212e400186ff1075000e2df845311d61d5c499831b00f625f43448d09037a097463d83a50932055c2d88a79001e1d5c499882f128e14444598a9d1a76000a0dec31b119e22844a383cf0c4633e20d0c7450e4a19440348bf70bed01a60bc88eb0eae1d144c2859d12660d8c1b0848302be0d44034897a830f32a436a41798eae1d144c2859d12660d8c1b08483001e0c6c1a886c3067a05e43928651030e25f46be88cf150a19fc59f87b4830f1944007831b12d21a2405e86cb05ce32a43f48a79093d05e629f8b2f097e01e410e415f8d4a260c3ab89330636)) (q (ReplayFast.packedGroup 6 0x1476541836a898f1dc44d644a39a9206ba1ffc5b30dfe0ffc6ec82770bae06fc3ae8ddb02f9124e389817885731bfc2d981bf0c2609dc6f98e370926112c1fa8725061e351c0be84a30ba9070638081c1098d081e38082b9040e13da263cd8105650b3638981c682871bbc3738143057216c405d84c70599146e18a86ef0921146623e85b08a2f112c3e5450d868a1d141f8450585260a5c0ce82fa89ff00cc38b834489f30d141ea81790e2e00ca264c5b7164112ee38a81a0896f132c0b5819105fa1a0225ac5b7022112ce0b687c8895f05b40244151867a2d3c52b88ab02a10a2604382d105122aea256c3fd1ca6000a255cbc717022c6c248449587aa05e222dc50f14c10fc6388817881d309d419e80e887df0cf413887fc87631d1444a4393927a197c49d41038b26258a02fc5b90d56192437d826f0de2017c1c98de3020605cc5c543939be6243a006c7ab0f5e0b9c00684e319fa17c2162c39306860b141bb42d78dfe16ec1d8427d8d9a116c36940b591c609b45d482d7115e12b41f7826d175202d449c88e305ae22bc13e83f106f226cc26e8495125a189c00f851109562be43a4894109c211dc257446f82c611bc2d844af8ae622bc1f88548892b0fbc1368ba9016a24e447182d7115e09f41f8837913661d244a08a7115ce32ec09e854887e30f7c116858f0a4a24c213ec8e307de09b45d482d7016a24e413e892d127a22bc116893114f21a2424a427d816a0fbc13e83f0895b08b449843f187e212563a2894087e324e4537893c84fb09b41f788e305ae22bc28882bb1752007c07683df07e209f42188495086e129454981b50a7a156c26984db0dd639ec6b3449584fa0f4449b83b511c60b5c4578ba9003e0fbc1ef843107de170c328855b0c8a1c946a3891484fb09b41f788e305ae22bc15d8ba9016a24e41ef892f0c8a24543a28941114e2f4c2f581a300620ed4260827d0b8e24dc0c884628063144400f8437094e129429e8d47014900be018802e8053256c01441058a3e0412249c51f096d113628f844c88a3147c22840038a76000a248c5370005123e2ab800281ff03fc00141018202000a245c52d000512262a88002890b155400144838afe000a23ec57b000511ce2bc800288df1534001444b8a96000a224c44b00051116222800287671124001436f896a000a0e3c4b3000500be01781c685eb002417a42c78a0e1fca014c4d1005101c6163807080bf017c3a54007800e14aa196c3b3065901261b78048814328fc05044698b7617d2005c00b091503ce2ca80f280eb0b9403a446384f2160a023c2e3008d03462dc80d080c71b9c03140a584ea029212fc4b104bd0bb617182ec88af143c2ae443b8b6e2362219c5070a6110c6283858c84c316dc130442d8b723812211c5630b5506ce2dd81b287cf28ec15142659bf605e210dce7902f1017e37b805e837335841a240fb84360dda05ac8e305ae22bc1f78ba904da0aec07d80b5125903ee00f851101da099205ac2bb04da2ea447182d7115e03ec05a847c81f709b45d483ef11c61d1445382bb05ae22bc11684070e8a06e437f80fb122a2dec3538b3318aa279207dc2ff01f61f1a132c1b9003e09920f5c01f0c2e07aa192c3250e0a0f9a1fec53500050fd629c800287e309d43e943ef8c8223b2132c61703d6099428b41eb837209dc39181eb19a22ce21f3c70101720bac15a43d58e220d121e5c71502f103f666780fc8793333c2cf426d999e09b21decccf0b010eb666786b88487333c1214311999e0c421cecccf07a90e6666789bc872b333c680438b999e37021c1cccf1a9d0e06667872e86f3333c61e42fb999e0bea17ecccf05f90dde66788da86e7333c49f436b999e1d6a1a2cccf134d0bde66782f68687333c488431b999e26aa183cccf12a50b7e667851a85ab333c4ba42cd999e146215ecccf12c90ade66788f68553333c45f42a5999e18c2151cccf13410a66667862a849b333c4cc41a9999e18ca0bdcccf0c5903ce1fb850515dd01fe66782cd122205ec49f402783520a6412683f107de0b7c17387db0fe21eac24f86cb04260ee401380f3079201fc03b4299823e151a12aca15050109463288941134623744d486771b9626b210ecd890571085619e846e806700cc0014207837636820f7c63d090d078624a84890b61072e3588cbc822f16f408b41c9813e0af41d28d15065214720d0cccf125105e61d689ae82bf148c32686490296123c052410784f2041a098c6870c71044e0c28acb05aa0a0408983b8823717143b4848a8053136401483d30bb22b4a066c65100f716f456c407584de321c2c4842c80cb0b941378c870b12108a02ac0931bc9012e10287c2807b02743fd401393ae1c8419a400f856a350c5d18a90800725e43a286a513061d5c499831b001e00f447582d300ea247400184b900f626140098905009601544be86890236033403281571166165c504405580aa012c00989050d4a260c3ab8933001e00f447582d3000601ec417854f07f602e44598a7f153a196422e81210c1625ea08dc0550006012c2808985002624143ab89330636003c01e88eb00ea247403d882f0d1203344598a7f153a14fc22e85b1082a126410940658a0209d43808064819b140413a8701017201961d384f71b120f7c53d82b880ab1a944c187571266) (ReplayFast.packedGroup 6 0xdb419a817f071f17146e9436d871200ac392836b0cee0e74619836c87130e241c784b109f60ec626983ad99f61c921c7caa9012a35321c4c02b0e4a0dac0f4867507ad0db606087130a3d0d162e1899a805700ac1b5430583d20dac1ce83350ced07a625884d909a6025427d81e885af0b5c182833d072905c60498170860b1d1465c43038e021e0216bc2d71972156c3a2872515ae2fdc0bc866b012a0b3469542fb8e4a2b5c67d809507590b5e28682d685db321c19e895b0cf20f4c2db85f309b10b6619e80c085af13fc1b583450e860fc215accfb07590a761398ad7012a0a3e14b8293031e0bea114c3b30959078625884fb09a630cc2de8b8f0c8e1bf4407882102ca078210ac5a318660ff20d3c6f7184e1d0c13883ef00aa05ac0d4881883330bec5c341258bfe195a074c4d10e8a00a42db8215012a293c569872507a617ca015c66f09a22b4c01485b70e4a0104021828f1739003e15d81a7024a003c06c802b0df60a54092800f01b2069c0cc8423004600ac3a182bb060a09bc54185b709da0a64176402b805603a20f6c69f1a5900ae092800f01b206640158041034e186c0f4c67706d503a6092800f114a0b743e940598e262302007c1a71192063c0cc8563012605c4092802b034e232429080e904de0aec0b580590e86003c26c83b5036a07a414e893683d30b6c52841b592820b6c46e400f8dce003a0b8c3cd0b5901660d388c904de05c4015851d034e0664290826f057606a416b88c902d605b4092802b0ac6309c0bf80410dce0ac41b58de300b2275c3e14059876217142d28332805706640d3826f0ab61d4c0da88c901260164285802b0cae309c11184db038e119423883cd18121d140d484f303731c4c70541b583720cf42ad8125034e0aec06c8305036a05fc1a7819d0452136416e83b50b8e24da0dac1990082010c15d81a7024a036418282c7004606e43a9826f19ae06d433c84cf0e6906d6011829903da07a40da8cf08453049415d81a701b20c140dc833d0ab605fc1a7819d09b22d3445b41b98ea6156c0cc8041024a069c13782bb0c7e0a4456b817f037203640ce830305ba22f456d88b6833304940d3826f0576321c31f829305220254022819901b1078e04a8676824b069c1b9822904de0aec0f1809d024a232407481a102d60ad437d83ca824b0aec1b982a905b20ddc092870683db008c14c81ec824b069c1b982a905b20ddc15d822903c60274137836d0dca04921b6c33d03420aec0d3837305520b641bb824107950c16373836c848309bc37d836d150508a602c82a905b20ddc1dd819d161a16dc04a8b9b190d078e1b981a703c609041bb82d905522324049863f0a1e08a46438b31071109060f181a704de0aec1828b31071e05e422086e70482025416380450e260dac25483b30929110615d81a703c60c14598860704de0db41208095008a108c14a438f860a2cc413786fb06da090404a804508460c1459886fb0c0e0a52120c29309b20f3464341e3834e09bc0f1824106ee00ac0d381e304820ddc3a182bb00460e3c276829916fd0e3e12083770576069c37d829486db12c42ff829583621a02120c743060e0dcc0d3826f0576071416c81a90552024c14a82d705aa2b9c15141e386e6069c13782bb06da0b5438084b10de2078c1bb881505b202e415441e3834e1c0415d8bef0046090419e864304de078a120c2bb0e0d078e1a781b116860ad40f1814f04820e3a14ac26f05760a5414982291662193c15482d90c860dda1b6c1790e2605e41b982bb0912071c1b6809501260aa416c8377088212b4388834515ae0ecc643436d838e122426e8179034e09bc15d829309aa13646438c3308e2000c1fe814d0b460db456483d4834f01fc0d3840d858a07741b943e18e2e071a100c5070ab6045c4cd82010467071c18e828300f2136c1e68d470021045e13d89a90eae086c332811712aa141c1e884cc822f26a41198bf7063a199413d8757043625046a181c70dde1b9c08b84110826138427284990ad2027420683a1074a0d4412e88dd032213241f084cb04c510360ab80c91b3a16c208bc27b043605e44a089a907be0fa41f289a31b0e237412e8bb9026a14c42068ab103a6068c0bf8117002114c6369823d0e2e1282065c0790196192c460452d91ba05b45858c7a891f1b0c31a86851c161b143658c7b1336194429588dc80cf1bfc03382fd037e1a02242c15b013d10ae0e383c917f2000c24884650b410f260e384d509b2168c23283fc877b156c3288c0d0e4902360b0808c84930d6c1244149931605244c3438b8cfa011459884d5024e1c9218bc0030de60c5a1a3c5bb1c6d09b615f87f484cf11241fe42658e2210aa0c6c00317260ff201cc26d0eaa00e4136838b068e1c94136874704ca1c4c13683bd0716123c0228267068e00e40c683c887170b0c242826d00721d1c3ab838b072912161368747090a0992295c5b315d914962dc86ad0a49148e2918646890b1c4c242452387660112161c523058609b43ab88ec885b2a4c6ab842c807309b43a3826d0a56099438887150e260d140d089d7007214a2295c52305861aec6448523058609b44eb80390d7a14ac29488e08a571aec61c452981fe1cda07bc735012203da291c523120d1496224864687931c441e445238eae09b228fc0ff0005)))) (q (q (q (ReplayFast.packedGroup 6 0x3c00983510d7e0c5c5fc86a1042a1352009c013006723cc45d890d1352029c1ee8c72801f1c7400780138e223662007c6bf03b60e5c19586cd0daa1cac342849d12260744124400d80ba0034643800f067a01541b581490cd6158c0e383b307fa000c0a6869f1591003e0068c870ac60b5c0078c2702e2024c176833d0a16195c092801306da136c11186e70ea60ed461980331192302401140338352008c4fc8173103206bc40540238e26379a007c00d067a1f4c006809500461d1437d87430066321c2b182ed08a60c74007809b103a01543358b8f00be1bac6a1805b00d2261c4c48a25116a2634468877702b62ddc17381cf0772200204dc2d7001a0c740118743012a1d144c686fb067a2ee40608b8f0dd6234402dc2e30481008e02d8023017d016e0068c8700b60f342b1833d038e136425683b30181016e006833d012a09bc02d80c10e0212c453b405b80460034643833d05be02fc2b181c7008608a426a4023812a00346438563069a0d2c02d8423079a141c16389b90046136c37587530cd60a3434081bf02e617b202dc753012a003419e80f301360524006833d038e016c18283331c160d6452240f3801a025419e83030181026e0068c8708a60c74007881d01360e1c02c80e701d31cfc1cf83a102b21212073c71312aa25dc1f2856b09c1026e19e805b01810256006833d012a026c02a84fd096221f204dc745012b025404d80bf8e26264204dc055001a321c19e8563069a071c1d9818c812b0154006833d190e016c04d84230129026e006805500b61d4c643866b0ac60bb41a6833d012a2aa41a7828b03c10256389802992822304014891280b7321c2b1833d038e0ecc256801280ab0b640064043838e010c26a4029925626fc4bb4023990e158c1a6834b079a0b1c25381c70e4211d4228848d00b6059421940138ac60f22006c00f0046003404a80930c7e143c1398029052e01540bf816d002600cc3a18745017e2cc42b285630c221c7c26b83b5013603cc12f844d1741026e019809b0e36171c490409b81361f240b38da301ce171c00a899711a637ac0e940bf812a024c014802304e6004c3a2829702fe143c39284db0ca20ed42e58986802702541398055001a024c14b816d0c7e004c2ad84891662158c38f836b01d21154389880a812b0034083800d0e4a2b5c5fb8651012a004c3a280bf04de0a5c0bf89de817f0a740064013801a2b5c04a87250cc619445fb802306d6141c2be84db038e004c1da817f0b9602fa0a5cdf30c490036006805d8e8a00ae63a8032801b008c00680930a1e09cc02e87fd005605fc0b584890c22052c26b416b801a008c13987fd02fe024c02e802b0a1e308c26d81c702970ed43898a74801b00340a5880d1661052e011800d00ba052c0b5802b0e4a1b7432886df02ee09bc14982e3032606661da87130689064e01084d90872350c5d189d082ef09cc147416b80ba0daa0a5c023001a017401581c70e4a136432883b504e60a5c0bf838f0689018e0018bc7092101762ad850700ba135426d8d55079a144a006c063001901260fc843500920412006c095001a0dac33b872480bb256c2b3400d801a0302021c1c7095a12ac269400d8046156c2838273012a1f2c3a98335001a1c2c01080430cfa0b1c238846d0862350c21f83df02f613941fc809d1b121fea021c1f9086a012405286c9020a129428c400d801e156c3e583350ca21d4c0118507012a101c13d80430cfa0b1c22981c71a8601742f28a250e2620744a089a91336379c4d68913098e1aa409885c5084200340c4405d89721c4c6f388c1135a244c05380bd065a1392021c2730086064c0fc84350092052c082805d038e113c30e84d307fa0ed42b48d231bcd0526389801081d309c45b581fd009217ec22681ec804703a40118107966219b436740e980c6008a038c7130bc5018e08380c08047008c5fb80710e8a0bec038874500462fdc3928663184e03a41ce8d43002617fc0b6816b0352018c4a489870dd22622074c02317ee0eb2038c02317ee1c94331865115ae0254020836b00e209bc14b817f1a56071c2e280bf8e26266a038c02317ee1c94331836b06da0a72011c0710e8603a43a287250ca2008c31f814909da02fa0a4c74301d21bec3288149017e1bac30781bf03520b8c340414984de2a0c2e7839c8047008c06040bf834e0522011c07101d21d0c3928271017e309c25889c50df2008c2dd829913ba06640c7826b02ee079a0d3c98b129226344c48ad1081226c205fc27100e21c94328874301d21d1400780bf00aa0fbc0d3817f0b8a36f205fc651056a01e44c380bf19ea0e7205fcd431292241c45a8149017e029c205407180e209bc39281e30e0212c438481e883c71c9419a80710c7e099415a81e306d509960388725066a1944137875304ca266c70585c50dfe05fc6f881a90b7613cc378426580e21c4c13243058dfe3652132c1c70e4a0cd43a9870b035233ec2d083fd18aa1964067c6930bdd01c61828389114e003c39287530ca20cd41b682651226266c460883d12aa26b46f389a912ee029c1e18adb151a05fc4958cc900f23384067807102b6103c36586d50d0a027a1b6c0930a16169a132cd3f04c90cd63e68028860b00ac3928651066a266c2e185c5076a05fc182433580561c941b586770ca2) (ReplayFast.packedGroup 6 0x3401683950006141c2be800f001a00b403c8094805b156c28384d3079a15f42b382771a8e1c9402180c301220d1c02f838b005a01241158227094a11f41fe85b11816037406d843d080605ea021c4d3079a026c5fc805e8007000c0bc82cd000605e400784bb05aa0c6c0bc8307068e010645082a28027024c6a34003800606bc00188110025000e020850b0026000c007855b001a010c5d482cd11f201642798e0b0cca2fdc55a84cd08ca351a02cc0590996175c26640598ba61d42021c6ef0dce1bac17581b103220ac4265852f19a21d442e981e48083004c0e38003001e010c0e386e7001a019c25b86650371004e001800f0ab6004c285864b0eca134c13b80910ba6175c2e683830e6a05f410f87248027004c0218059001e000c02085b50ab6377c5fb831d001a23e441e8941043626b44bb89551182070c35083e905060ed404184130822032c063849b093a0e841d284e7027e027a02cc013035d010606080138006156c009850b017d004e00780030082156c0068013037219945fb8d4707a6025c26c40418b6638da009c55b00b62fdc3928013004703fc5274003801e010400181c70086350c0e386eb0ab60894102810d01f203cc6a38a0312aa03f433f88fa80070104285855b001a192c2698091076a30cc00184ad00461a8c56b40038ab6010428584d31866003c00183470372187c55a40038ab6010428584d3001e30cc3258079001a041c001847d005a0c746a387210126229c64482d3050500b6392802d0149010602c804100bb071c021c1af00210106006805900822cac1eb805c8083010c2ad8ad70082045c03c8d2a822f01640068095835e023647c89410436025202ec0590ab6003404688f91282086c02e892a811b01640d7405d863e1a8202cc043001a003c14d82ff00ba02346a1810d063a351c22980fd00b1043610280a502961c4c4aa899b0dd2268a046c00d0086017417f800f0536156c386808d0e4a0c746a3845300b31c4c02c40978ab6025a02cca391282086c4d689771182268c0738cdb16ee014402c40978e4a0d0404b408d8086003402e855b0ca2282c39b8bf90332136202ec55b00b6017456b4043818200342ad822500861c9402d8023076a023426c40e985a602d2046c7250682003404b406387c226a2021c38d001e156c0068721008501661c380e900b1010e02184710f09010e13a804504420c645fc8d2a801f1d143a9800e8053156c327809108460114258850b0186275c2de81fb0c9a19243d8844d08e62b8c24888211bc1003e021802902f20b340bc808d001e142c2ad80c3097500a6046800f0a16003401c855b005223e44d6811700c618d408681258466080456b83b51185045e285856707a2115c52784cc821b156c32580790122303456b40c388b6187c6a44029801e023406180290ab61c4c0e3864b08b602444eb84a281870b342b3408d8ea60234007817907aa12ec285855b01e60b3405f408d801e142c00680390ab6010c31a808d17ee0c7406188f9135a0a0c03c84d50c120ed408b40c38ab6003c2858043011a06bc3328bf7001a00e405f8d47038e350c1e9807b0cfe133447c88e311be15b4685408d8086003c061800d007212e409288f91282244c09382631256350418f8a9b05060434077878f0119049e285855b01f22b5c4eb831d050601e426d822318662b52092c043001e03cc0d74107838e30d41fe40f38ab603e456b89d71a8e1c4c049c3b31569010e007850b0ab6024c02180c113520f8405f4043859a02fc3898042817f134c3b283d30ba63522049c00f0a16156c01480639352379c1f08c6280530034007850b0072156c38981c70c96134c03c83b51b5a1c444ca83bd0b85003e3a9800d0126003c00680390ab600a4554805500f2018c04d871311f202544a04063983e30741da802280bf351c13c838b190a1c92014c0630c6a003c283800d0072156c02f88f9135a00a404d84d5014f136c1da820080bf1c4c02f409b97f2235202fc063001e141c2ad800d038e15f45fc8003092211242418a9300be016c6e14063801e141c00680710ab6071c269857d17f2018a007c753001a003c049c31102f2024c38980548127003415b834305520b0416a400f8ab6003c049809b09622aa427d84d3014e2fdc2da866507a6049c022821f0c9a1ec422640a7801a341425883b08137024c007800d0072156c40e809b17ee0c7438988f9128223044aa891312ee366463480a701ce31ac1b482488137003401c881d001e026c38988f91282266c46089ad122625dc0148d990cd2336c07380a706b6351c17387df08a6073a04dc00d012618d4007855b15ae1c9408486510e2600e447c8941133623044aa89ad122625dc6cc866915d2336c073835b0756128424e86ca812b2eec495409380e2003e006855b00aa003c049809517ed024e00680550126025602d805e8127003c00680550ab62b5c02e805f835e00a202ec1c70a3e03fc61985a10921003e006800f00b60302007c00f001a01542ad8725149e004c07f8db30051004e0e3849100c61682007c00d00aa003c009805b8ab610ac6a3400f801a01542ad8725001e004e13180290e22004c4b84055838e156c554847317f21242007c8a715e6003c47288ff116225540538d64801f00cc215867d04120e3432881c70072)) (q (ReplayFast.packedGroup 6 0x33a086c47301e503ae06682ff000606dc4cd896712aa250441e897706ea283408a8a790a7e268c01f8bc501d6244c05288f9043619a454e82bf0f4e288413f83a100ba0572075cbc50592039c47e809f083a0e7c32e832f04fe288201fc09b007d039611e8967107a25dc08a806905ce0ee42e140cd800619fc0db80cd0689036e19e80ea814b0cf4086876280cf23f45b484a0807f16e42ac883d01e600fc053848308fa23e41a080ff1b562a4a01dc017007624b40338003125e24f40928936807700ec05f409584de0b8c0ce8b2681271c041b78ac48077005c047803a80ab01543e5403b80760d6404a80170006036c04989191242049448b409386a20d8c1b0835f01260294072827516d604c63898113965e11cc1b7802d09220ecc07f804481cb0d7c484812511fd0296001890104ea2dac59780e511ce03a408980bb0149044e4ae89431056257c19b85eb020f0b9c089869c81771c0435786ad03822a4c5f982fd01762a22052c90104ea2dac05240db8e5600ea049c35f06c20d641b183510e56024c06d892112362094083891681b7000c59f80db1052252c4a288ff0e26112c04d894d145a039447280e9024f2f3c08bc36701f1039613a833d02a2162456b40db967e045c13a8b6b165e049438980e501371abc356809b01b504963898008822f24244818823020f0f1465d811501fb0b9c1dc841c8127000c4a189571d2a29e4389809312be03cc35786ad0137120c549409392ae2464480895f0dfe09d42dc809b16ce33641ef809d07020aca01dc0170076019e04780be8077005c049803b0e2a1cc449087130ad2112c079810701c900ee00b80950126019c07e87150e621c4c01d85690896041e1b7802d0922099c1d9820501fe351c13c89d7123e01ea07ec7150e260d9c01d844b001220a44a28cab13d203e40848ca713ae0b4c3e588e481f3107404f865d01ef00dc369400986ce0f145068a7d144204542a2865d001209b2033c0f700063a5439887130ad2019a07bc0031286255c53c8e950e621c4c4af856901e7112c2dc809b01b71abc3568a9302020fd41d9863b1a91033e2148b3f0bf608143c940cb811a02fa061c3b90143127c04f86d48127005c04a86890cfe024c4c985b90e26026c7434093802e025400180a10d1219fc04980bf8e2a00ea049c7130126026c2dc894c81271c4c1e28a6d097a0d9c510809314f9029e4eb8522814b1c4c04b40a18d12257c33f87131d2a16e404dc559012f27941d98d470a52011204ace830006005c047895112c620e44cb83c50e2628341b38a2102d2024e08a82170829024603a855f09e1023e38980138cca004c031408d8e26020e239806788960dbc0168491076603fc6a38ad6802f005c060406388961c9202ec56f026500f637f81bf0eba05d41ef8767007a139200bc017092900a63808527037e00a43fd402d88e6112c1b783fc802f005c001802d1352018c4ca871300b9018e001802d12c2062c4a7893b135220dc03188f300a61c4c01f4063800600b44b08339129d00b600b8003005a1c5c02e40618e4a2cbc2b0804880bb11cc225836f00ba124418580ff1a990176225836f00ba1c941fe84911a8e0d04186830f1c0e040422281f3152616dc21d82a51b2500b600187110059017e35a815080530ac405c82fc802f125400b80290006017c47c8941043626a438b89a9135a25540308e0b0b6625dc4b3883d0896018c48986ff00b21c941ec82b9063a0ffc12a406380a602bc0318c03084207240e884150751018e343863705960bbc03687a70ee62ab40ae81c9078232a458e8b7480c325dc4aa83e5093610441da848e80bf1c4c06780290b66000c00b844b19121c4445380e9106e253c4d2896112e2014c02f8725063a351c140845302fe17842ee83b50c1a12f446b8ae10829017e001896100a632ec074844b0ca2293c390805901fe0f744868033198a02bc65081630ef204b41e08aa280bb293c39080ff0a35016613a844b149e1c8407f83151b1211f46f983f4802f12540148059135226b470589770e2e000c4aa89671352250419e85170ca2293c0988d9700c21d8403c808f017a130400b88c080b3016406740238046145a02cc003067a00a438985170ca2293c38888a7129e26944b089711976365c03088d700f2023c54284c111761a4400bc3b70142005a02acb2f195a067c17c4029800600a424a826901d200b43898711114e27d44ca894f134a25845e7803e805b06dc6f34029800600a429f844b1c7a1c4c0db402980060cec19e87250ca2170c0db8711129e29f44b0400f83220a92006c35518b9000e001802b0006264400684bb035e003622180038e8a1d4c007800309622aa438084fb0aa6003412280b9152609dc0dd8ea3048e00a42b380f7188e06540be4029801e000c380800d09f612c44e382770aa609145498aa903763a8c1bd8bbf064a00b401480c0805b10040d485bb1bdd003600184b1001e1c04589800d001e000c554802d00aa01e400687130119010e05a82dd184900b6554855b09f612c4269802d084d000e02181c70926000c02e80428007010c00185070ab6003402c82cd11f2086c4d6806307c2049202dc2eb03d5016602181c70dce156c00780030a0e003402c871311f226b403183e10136029a02cc2bb052a2ea2021c00f0006) (ReplayFast.packedGroup 6 0x1a4c6d384dd080e000c3888961132a26742e186cb14de1f8c1e38057841e127c3f087ec80830cf41388041071a015c66482910132035c49a83a70c39015e020838d067a09c4259822b095e2c5c082802c80a709c402f4041867a09c403085168053002400180290082014c4d489ad0ca6266a029c0290006002402084f9121603a40818da71ba62934328865d0cb60514389844b082a1f5c0aa4041892a010441e89411352259c4cd88f90436379c2e283c703ea12fc38b8bcf024101260348ca680831b8c4538da7080e374c0208b550d9a1b2c4f4825719520122020ca6d1baa2f8c07486690e260d9c18485c50b8610541b84029805201c428b402980520cf41388003071a01044d489ad1336094456d817f199236ec14840418052002400188a7080e369c3718693071a1944020835106c60d845a78221008a114c3658049817a17f2020c69316aa1b2c36689e9195632a412b85fc805300a43e585170a7e000c38989a912ce26b44cd8adb02fe285c6644029892a000c1c680490ca20cf41388009005225044d489ad133625dc56d817f19920a442e1809901ba038c06f83b505e2237458e84990b6210dc2b489d08053229c0018651067a09c4004802900820d441af8b4f02da0a440a981db07ba23143418a8480930cf41388b2f0092112a020c6510012000c6d380290dc629b402087111956265446b82db163a329c654813a8083375454288ca807b1fa40614029871a000c0148099031e3322014c61705e20d2200bc271067a1f2c051815e801300a40048179002e1c4c38a81a1007a112c1b7811308e61244133833f03fa040454982790626093c732403d8cda04c201dc6fd0b7209c419e80db019e0814243402980120c1c16a831b02f201040048179002e006405f4025800e105425f40198e26003e2dc844b01e6026c241847d0ab2029c549834101fe370a004c017000600ec4a08967135a002400c8053001e00f401280291496098c152822d1182025454e88f880530c742da866512ce0cf447c8a9d118200a45fa85db02fe0a9452e822d122500a67038ab4804b000c4b38955007a0c741a885b51282009452582630c1a06d446e84bd04ba14fc1d2815700ae09dc01440578d6a2c4446085990ff6126427584e90b6100960018967007a199464d833d11f22a7446085030c521bbc02580291b2e051c54982f7004a0502029c019002e0024001803b12ce26b44aa800f007a014c495871b0b6a1994001844b06de00b4239803f0922381c08e853280a725040018967007a0c745dc88dd107a004c08a833d073623e410d8a9d073e0e84460825b045a0afc48987a701de350201ecafb17ed003e00b80090b6a199401d89ad12aa0ed45fa85db014a003a00cc009000600ec4b389ad12aa250441e801712ee00f44d18a7115ce0fa409e8c4900a6015c1ba84bd022a10442098073018e14fc24d8bf7013e0c74040876f0f4600640ae82db074902063c582e706b602c202bc05306a2000c01d896712ee25544d68017001200f44d18ae7013a16d4332883d076a0edc5fa85db054a077c0ea82af04c6244c08c801280a700ec4bb8003135a255400b8009007a268c2da866500a6381c1bf864680a700ec4bb800312ce26b44aa8017001200f44d183e918922b9c538813d0b6a19944a0883d17ea176c0bf82a5033a1fdc47c821b165e014c54c8bf712560c740098081073d00f64bb800312ce25544a086350bca02cc1a88069019a292c49582630c1a0d540da88dd04ba02ec1ba84bd022a01e429f8bf7063a0e94075803d01ce0b9c17984a10f460bd402b815c807b14fc0018a4b0c1a23744958977107a00f420a818111f103ae24e84610da900f6332852515a62c441d9803d032e11a43e2842d1c322e2c23581428177033449580b30b6a19944a083b501762fd4225817f18122a641d98ad311f103364bb800312ce255405980690cca250441e8013073602ec25e81150a7e2fdc3e5831d11f2086c54e80e7013e0e940ae87a30f4a0b9c11e82f5050102ee4bb895500d2179433289410c6a0ed45fa852b02fe06d446e80e704ba07340e98239081e128436940b38006259c4a080b3149624ac30688dd1772304418e816f11f102ce4bb80030cca259c4aa8941107a004c1cd80a5097a045429f8bf70f960c7410d83a1073e039c02e809e814b16d43328941076a2fd4295817f036a237412e81d3081e14b201fc44b005a0ecc5694009807600fc49580031336259c4d6800912a90206073809e80131c6c004403f800600ec0db899b12ce26b44aa8017019a05242f285b901d60d4401f86fd021a2f14040827501b602ec59f40818006259c506853f022a28d426e8941107a244c09282c906b60d7447c8459153a02043c58795016628841508185035900fe07580cd000606dc4cd896712aa250441e897706ea283408a80690a7e00fc5e280fd1226029447c821b0cd22a7407382bf013e1e9c510815d04fe0e9207ec35b01ce03f2075c003036e266c4aa813f01d505264cd89ad12aa268c1a285e90cba196c51083e302fe28d403c8007199223e209fc00312ce16e437e810d178a04fc06d88f9153a2304510822d190504fe0018967141a14fc08a8a3509ba250441e89130592058409288f91a82116454e878b0166288413f875e824b0cf413887cb03de))) (q (q (ReplayFast.packedGroup 6 0x230414488f8804b24ac4a0883d04c6244c65389bf015a074411f87a50f221c6c07784151536022c25f401d802a00644cd800f001a24ac00189ad12ee259c4a0883d0012101c013801d025e01341ab8ca70062237402789a30b0a34241a9805111f21c6c1b3802480a30a6c1718385078e019a027c6ff01a900c6542825d00c1007641e8407022e0c9c08a8ca7009223e41da835106aa097417788dd0ee635f400e89a3010a17a446083df0a2201d400f81f6804f250441e82631226329c0578116801b24ac00189ad12ee259c4a0883d0012101c0358027001a268c346803111ba0974024803d06ae0e8c09b813280930c8c65283a4807b0b9c0278035007900c64958967107a00c41ab8ca706a6012447c831f0e360d9c0de404985c60e141e3871b0896105428484bf0b8a01e40bf8e128063071400689a30d1a25dc4b3806b107a101c26282ef05ce1dcc018801d01ca0ed41e3803d02120c9c04289d711f223042888075003e157c253802988ea10dc2238404801b25dc4b3806b0cfe20f431a85e50b72174446e825d001a128434d8357026a20244038ca703ae0ee40c3400d92ce204c47c826f04ba20f41aa823b046e00345ec8ca70746096418e817f05220a5c172807911820dd425f80c9077e0f1c005841501ea01da013c941107a098c4898ca7015e2da41a9804e801f00644a08179002a003c10d81b505ba0b24138833d11820244489400f85fe0064001899b135a25dc4b38941107a005400484070052009c489800f13461614516802f00be237412e81a500ae0124028405f92ee259c0178a2d122620f420381c500e623e402f83670612019e0e88ccc80bf095c665832b00ad01460288ca7009d003e00189ad12ce250441e8009080e003c37f805f178a019c07c84770ad602f40c184e10ca2027423c8c9b18f62a4c46e837d12e5019e097805d01aa346a013c0030012005400c8941135a266c014897712ce20f42038067134616142f48d09023e28b4174802f06ce02bc1ed806d0612009a033c003135a259c4a0883d0012101c00788fd178a017c07c856b017a060c27083b9015a0fac198405f801e16e400189670212150c4eb84bf002e022447c402985fe25dc4b3883d0c6a101c035805f1226019c4d1868d012a23e40148073178a237412e805d05ce0144653803c812b1a344bb896700d620f4334830906ce013c0e787890ade017427186c701560ab2039c33d00fa37c2033c67f05fe05e441e86350bca16e400785d1178a237412e805d094208f411d8bd9194e2ee412c8185065d0176034805d0745017e41e805f13461a341b380af05ce00f40848309194e275c47c83510f9609c45b58b2e80bf18d42f28067001d006600c80be808301fc69382c48063329c1dc8a8f05c1006601882d50032010402f40618cba015a02fc2b700060af4126831b06e628cc00a80090e26003c151805f05a20de4154837716b6002400a871305760e64288801f01da01cc4f4806080e7144422582310d322a4c2b484a508de099c4eb804a80c319a4027832b01120a1c0bf846280bf1c4c00782a316b628cc20389e9024d015e13e80f6809f0bcc17381d107722a3a00cc031063600543448019054500c600a80030062209c497893d126e1c4c01480b511c619a41848367082a07fa018c0150c6a015c02f8061008200c4419896d11de03a438989e9001e264c1848b5b083a010c3398329008b085c140404388be331a018c04100c2017c02b8015006220b447480e90e262f3c007896f0bd217ac021804f0fc611fc23c83b91a1631ec02240438bd6010c02683630e6204e409e813718e633041d182ad04ba0ee4022c7950355010e2f580430d3208d42ba87f90771010e08383af1a1500c60048407000629b438989e9001e0d9c02282bb00860f9c01c8ba90bd22d6c53583df01f2068c08a83b500610116007844b000629b4004840700e623c45ad80f90212329c08a89d706a21afc1da827516d601142538081876611d2039c669179e08fc07c84150f3215c40c18a7f17ae342c058406180be015c00a8009080e000c415895d12ae010447380e90cd21c4c4f4800f12be17ac5ad8d09082e041c1b082570da609f4087405f80ae005400486890082017c0308019132501863478689080e1c4c394872b001e25bc41a8be507ce329c33484e106ce038411f83bf1965017e001801912bd015e00a8635000620e44b18997008223d407487130251010600a871300530cf4225851700522b5c31e80ff0f9100a628b866d012d00560608009080e000c01484dd002a26a44b389ad1336194c02088f91596379c46e83c703661dc44d186cb0bd21f8c02b4041802a250401484dd0012101c001827b0082268c4d687711352266c32985c51bce161401788650bd21f8c0c48425041d005600480290a02000c02f801500c213e41c98103121603a46d38711132a2674537821907be243413a8289117602e41d38d89040d018600180090052017c00a8501080e369c1ea8061038a1a4c26e8b550e2224ec4ca899d11e603a42f582350b8629bc3f18219077e0fcc0d587bb0fc9005628083fb0366018427c839312162ea46d38711132a235c12e81851926074c0d18015185619fc63d8499169a10da030c711132a0764479405f80be1944389851680bf000c00480290082) (ReplayFast.packedGroup 6 0x14046e682191b6d00360048001000a04ac1e782791a8e0032001c271067a000c3118301033a14144558a570f92305c2fd8a5f00de05cc54981e7029e13dc20f8260801b182c1fd85b30dfa1fbc1254001802e000405f8178800300240028001002e0034060801b0cca006406c8065079e1f1200dc21b01d20d9200cc6230901005e00680050012006433285b50046005c07d8ba906f20ada00cc495001a0004002801901d2322200cc27505760cf4448400d801a006c0bc400d8002001400484070006006c41e894112ce26b44bb800d1256008400e89a30032289401288dd04ba007c024805d150a31ec13e80570b36127c1aa8740804b16d43118047177a23e40bf8a96803f1a34512825d0092017417387a30fd2007c01a832101420e9410b815d03a6150406485e709c9007e0e7802500862c7200cc665125620f4225806300320c7464388f9179e0a040bf8bbd17ea188c1da88dd097a060420a804319522c7200ec01f00390086060800d8006006c4b38977135a250400080050b7e0024203800d004218d4332800b00aa268c00a88f9144a19fc01188dd04ba2a1463d827d093e1fac3de8d16804716d433286231682066a010c96712ee178c006c9ad107a101c009800d1352131c4d18ad113e228b4210802104ae097446e859111f20c2401289b10ca21954031809f063a01a401184f509c500966548036804720f426f806d02723304106402184fa1b4c02b849f194e1fa4034823905cd006e00d80be803f16d4332860b0dfe0aac5de83cf18123724226401d8896199400c80630b6a182c1558bbd0a2a3024091827710f2122c32c841b083216c200dc005011e02fc453871300120014000801b1b4e16fc00686930e2220dc4b8899d13d22d6c00e8c89179e1074328804300c619cc18e8044803b0cf402a8b0d0e99006e0018b54801b01640064001800a0024000803900fe0c0420640018002003e0bc800f017d006625383cf0101003e0bc8005011e1252000c0050012000400780191282244c00d860b0c46202a00dc92b16922ef408588f8803302fc007c005000216d433286350b7e002420380030026005c005800f134625044b389ad12ee244c47c8bcf015e10bc51282e70fd21ffc00a867f083a010c330849f042500562da86650ab2192459788171b8a2fda007c001011e0012005c0050b6a1994004860b05562ef41e78d4704f205b40af4001914e0304002800f107a26a44d68977122600043b889a315a217ac516869505d21c5c489800b00da2a8447c4001801e26a438b80050012182c0018967089600340058a4f0e4223e400080ff02c604b403c8bb6801f000c00786931b9a1b8c6918a6d1a1215c4388872d08ce2432007c713000a0024001844b001600345278721021203fc3888c89106e25844b883dd198a00cc0b1812d00f212fc260845d082900360318dc50555002e2258271067a008c28b8a57182e19e452f85fb089e0fd2002c005003205e2002c009002a0034002801b1282002c389800e801702d403f81dd1a4e002a00dc005001a005416e801b019606d411688c0803700141648015001a002448982c30082002e4eb8713007d00160028941002a003438a808d1229001e1b7847309dd00160038015001a002c002892b0e36003e380836f1629002e00280071256002400a800d0a02244c5468b23013a068c007800b134617a41ef84f70e3611ca005c54f00161abc6d0400f801200540068003000a001c49589131646068c54682631336259c41e801d080e19fc5b4800b13461a2c38d844b06de11cc24880f10a12082c2e185c5001e07c43af80a90646046a007c2f3007a1eb41938bac80170fec6724007817e00160048015001a000c00e8083001e20f44b3899b004a268c00380050b0a17a40d183df001623e400d88c1051229fc00f8bc50fc61b2c36685431a760e5c09d401b84ea1c0405c83a70439002e280805300e6002c44c837b02f6008436084a5087900164d1899b12ce20f404182ff080e19fc345868d001623e43348bcf007a001446e825d059e30fc09a8087003500160e2822d1182056404380d3178a001200fc28914fe150c156400b80a6007c1bd8da0800f003c4cd802513460054006800312ce20f4004801d0a02101c489811f004e16142f486a9005e0f7c46e802911f22f3c0038057007a094c097835d053e031404e80a9074e002c1568a930b8e1944101817f045e2cbc39240078bd21f8c1f686510cb6001c14282830b820c7455584c28053000c4b38271067a01f4664829100f20bc44558a57182e32b41c8888515ad009e007899b00120054001801d004a268c489811f12ce20f4203867f0d16009c01e835d03e21d7c14f83a3042202a4363800b0b85009e08489d700f50096007899b0006259c0048015001a00741fd85b9007606cc47c88dd030a324c0d189eb0cfe034454289350512230200fc27500a60df41bd8a93074e12941fb80b9054e125c41f8a43048500764d68019817e003e006808d0029003600a8009000600640bc894112ce266c00682bb043606d416e82c91182244c288805b003e01d42af84a70cd60e141da8028801b003c00c8003133626b44bb896712820054004800d003a02f40c1865d0cb60274012803118f623740138a2d134500c623c847b09c1009e4a0805b1aee)) (q (ReplayFast.packedGroup 3 0x1d14000c001132228a4000c753001e00040028003000e002c04980bf0021001e0018001000a0024131800b000e003405f89131346389446e400d8012001400586650c461322003c5b50cca1404533860b07f61bf409586ad177a001c1e7844d1811002e06080038002001400480030cca16d40058015104200340e58ded0222012c360400d80262b741a08105028d000e0028001000601c41b784b4800700240008501000a003401c8003081900360068019002e374200cc00d000200140048623002e26a44d184c70bd20f7c38b850108960dbc239802d000e124437280ff1b260f3c28a4017914e369c00680090002) (ReplayFast.packedGroup 0 0x16e000c01580008007))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok2132160 : (runProg 6 (evenMask 217) (s2132160,get4 s2132160 0) p2132160).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit123444.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H3_R1_H4_R1_H4_R1_H3_R1_H2_R1_H1_R1_H1_R1_H2_R1_H2_R1_H2_R1.H2 := by
  intro z inj adj a b c d e len hb hc hd sh he
  have ord : Good z := ⟨inj,adj⟩
  have witness := physicalSet len ord sh hb hc hd he
  have cut := (bridgeSet z a b c d e len ord sh hb hc hd he).2
  have m := witness.model cut
  let f := assign z
  dsimp only
  have Z1 := (m.pinC 0 0 (by decide))
  have Z2 := (m.pinC 0 1 (by decide))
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
  have Z391 := (m.lowC 8 0 [9, 10, 12, 24, 40] (by decide))
  have Z421 := (m.sepC 9 (by decide))
  have Z424 := (m.upC 9 0 [8, 11, 25] (by decide))
  have Z425 := (m.upC 9 0 [8, 11, 41] (by decide))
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
  have Z496 := (m.lowC 10 0 [11, 8, 14, 2, 42] (by decide))
  have Z506 := (m.upC 10 1 [11, 14, 26] (by decide))
  have Z507 := (m.upC 10 1 [11, 14, 42] (by decide))
  have Z510 := (m.upC 10 1 [11, 26, 42] (by decide))
  have Z519 := (m.upC 10 1 [14, 26, 42] (by decide))
  have Z521 := (m.lowC 10 1 [11, 8, 14, 2, 26] (by decide))
  have Z522 := (m.lowC 10 1 [11, 8, 14, 2, 42] (by decide))
  have Z526 := (m.lowC 10 1 [8, 14, 2, 26, 42] (by decide))
  have Z527 := (m.sepC 11 (by decide))
  have Z528 := (m.upC 11 0 [10, 9, 15] (by decide))
  have Z529 := (m.upC 11 0 [10, 9, 3] (by decide))
  have Z532 := (m.upC 11 0 [10, 15, 3] (by decide))
  have Z538 := (m.upC 11 0 [9, 15, 3] (by decide))
  have Z550 := (m.lowC 11 0 [10, 9, 15, 27, 43] (by decide))
  have Z551 := (m.lowC 11 0 [10, 9, 3, 27, 43] (by decide))
  have Z552 := (m.lowC 11 0 [10, 15, 3, 27, 43] (by decide))
  have Z553 := (m.lowC 11 0 [9, 15, 3, 27, 43] (by decide))
  have Z554 := (m.upC 11 1 [10, 9, 15] (by decide))
  have Z556 := (m.upC 11 1 [10, 9, 27] (by decide))
  have Z557 := (m.upC 11 1 [10, 9, 43] (by decide))
  have Z564 := (m.upC 11 1 [9, 15, 3] (by decide))
  have Z565 := (m.upC 11 1 [9, 15, 27] (by decide))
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
  have Z587 := (m.upC 12 0 [13, 8, 44] (by decide))
  have Z590 := (m.upC 12 0 [13, 28, 44] (by decide))
  have Z599 := (m.upC 12 0 [8, 28, 44] (by decide))
  have Z602 := (m.lowC 12 0 [13, 14, 8, 4, 44] (by decide))
  have Z609 := (m.upC 12 1 [13, 14, 28] (by decide))
  have Z610 := (m.upC 12 1 [13, 14, 44] (by decide))
  have Z616 := (m.upC 12 1 [13, 28, 44] (by decide))
  have Z622 := (m.upC 12 1 [14, 28, 44] (by decide))
  have Z627 := (m.lowC 12 1 [13, 14, 8, 4, 28] (by decide))
  have Z628 := (m.lowC 12 1 [13, 14, 8, 4, 44] (by decide))
  have Z631 := (m.lowC 12 1 [13, 8, 4, 28, 44] (by decide))
  have Z633 := (m.sepC 13 (by decide))
  have Z635 := (m.upC 13 0 [12, 15, 5] (by decide))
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
  have Z769 := (m.upC 15 1 [14, 13, 47] (by decide))
  have Z772 := (m.upC 15 1 [14, 11, 47] (by decide))
  have Z778 := (m.upC 15 1 [13, 11, 47] (by decide))
  have Z786 := (m.lowC 15 1 [14, 13, 11, 7, 31] (by decide))
  have Z789 := (m.lowC 15 1 [14, 13, 7, 31, 47] (by decide))
  have Z790 := (m.lowC 15 1 [14, 11, 7, 31, 47] (by decide))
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
  have Z897 := (m.lowC 17 1 [19, 21, 25, 1, 49] (by decide))
  have Z898 := (m.sepC 18 (by decide))
  have Z905 := (m.upC 18 0 [19, 22, 50] (by decide))
  have Z907 := (m.upC 18 0 [19, 26, 50] (by decide))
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
  have Z949 := (m.lowC 18 1 [19, 22, 26, 2, 50] (by decide))
  have Z951 := (m.sepC 19 (by decide))
  have Z952 := (m.upC 19 0 [18, 17, 23] (by decide))
  have Z954 := (m.upC 19 0 [18, 17, 3] (by decide))
  have Z963 := (m.upC 19 0 [17, 23, 3] (by decide))
  have Z973 := (m.lowC 19 0 [18, 17, 23, 27, 51] (by decide))
  have Z975 := (m.lowC 19 0 [18, 17, 27, 3, 51] (by decide))
  have Z976 := (m.lowC 19 0 [18, 23, 27, 3, 51] (by decide))
  have Z977 := (m.lowC 19 0 [17, 23, 27, 3, 51] (by decide))
  have Z981 := (m.upC 19 1 [18, 17, 51] (by decide))
  have Z985 := (m.upC 19 1 [18, 27, 3] (by decide))
  have Z986 := (m.upC 19 1 [18, 27, 51] (by decide))
  have Z987 := (m.upC 19 1 [18, 3, 51] (by decide))
  have Z990 := (m.upC 19 1 [17, 23, 51] (by decide))
  have Z992 := (m.upC 19 1 [17, 27, 51] (by decide))
  have Z995 := (m.upC 19 1 [23, 27, 51] (by decide))
  have Z998 := (m.lowC 19 1 [18, 17, 23, 27, 3] (by decide))
  have Z999 := (m.lowC 19 1 [18, 17, 23, 27, 51] (by decide))
  have Z1000 := (m.lowC 19 1 [18, 17, 23, 3, 51] (by decide))
  have Z1001 := (m.lowC 19 1 [18, 17, 27, 3, 51] (by decide))
  have Z1002 := (m.lowC 19 1 [18, 23, 27, 3, 51] (by decide))
  have Z1003 := (m.lowC 19 1 [17, 23, 27, 3, 51] (by decide))
  have Z1004 := (m.sepC 20 (by decide))
  have Z1025 := (m.lowC 20 0 [21, 22, 16, 28, 4] (by decide))
  have Z1027 := (m.lowC 20 0 [21, 22, 16, 4, 52] (by decide))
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
  have Z1113 := (m.upC 22 0 [23, 20, 6] (by decide))
  have Z1116 := (m.upC 22 0 [23, 18, 6] (by decide))
  have Z1120 := (m.upC 22 0 [23, 6, 54] (by decide))
  have Z1127 := (m.upC 22 0 [18, 30, 6] (by decide))
  have Z1129 := (m.upC 22 0 [18, 6, 54] (by decide))
  have Z1130 := (m.upC 22 0 [30, 6, 54] (by decide))
  have Z1139 := (m.upC 22 1 [23, 20, 6] (by decide))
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
  have Z1172 := (m.upC 23 0 [22, 31, 55] (by decide))
  have Z1174 := (m.upC 23 0 [21, 19, 31] (by decide))
  have Z1178 := (m.upC 23 0 [21, 31, 55] (by decide))
  have Z1181 := (m.upC 23 0 [19, 31, 55] (by decide))
  have Z1184 := (m.lowC 23 0 [22, 21, 19, 31, 7] (by decide))
  have Z1186 := (m.lowC 23 0 [22, 21, 19, 7, 55] (by decide))
  have Z1191 := (m.upC 23 1 [22, 21, 31] (by decide))
  have Z1196 := (m.upC 23 1 [22, 19, 55] (by decide))
  have Z1200 := (m.upC 23 1 [21, 19, 31] (by decide))
  have Z1212 := (m.lowC 23 1 [22, 21, 19, 7, 55] (by decide))
  have Z1213 := (m.lowC 23 1 [22, 21, 31, 7, 55] (by decide))
  have Z1215 := (m.lowC 23 1 [21, 19, 31, 7, 55] (by decide))
  have Z1246 := (m.upC 24 1 [25, 26, 56] (by decide))
  have Z1249 := (m.upC 24 1 [25, 28, 56] (by decide))
  have Z1251 := (m.upC 24 1 [25, 16, 56] (by decide))
  have Z1255 := (m.upC 24 1 [26, 28, 56] (by decide))
  have Z1257 := (m.upC 24 1 [26, 16, 56] (by decide))
  have Z1260 := (m.upC 24 1 [28, 16, 56] (by decide))
  have Z1269 := (m.sepC 25 (by decide))
  have Z1283 := (m.upC 25 0 [27, 17, 9] (by decide))
  have Z1286 := (m.upC 25 0 [29, 17, 9] (by decide))
  have Z1291 := (m.lowC 25 0 [24, 27, 29, 17, 57] (by decide))
  have Z1292 := (m.lowC 25 0 [24, 27, 29, 9, 57] (by decide))
  have Z1293 := (m.lowC 25 0 [24, 27, 17, 9, 57] (by decide))
  have Z1294 := (m.lowC 25 0 [24, 29, 17, 9, 57] (by decide))
  have Z1295 := (m.lowC 25 0 [27, 29, 17, 9, 57] (by decide))
  have Z1301 := (m.upC 25 1 [24, 29, 9] (by decide))
  have Z1307 := (m.upC 25 1 [27, 29, 9] (by decide))
  have Z1312 := (m.upC 25 1 [29, 17, 9] (by decide))
  have Z1317 := (m.lowC 25 1 [24, 27, 29, 17, 57] (by decide))
  have Z1318 := (m.lowC 25 1 [24, 27, 29, 9, 57] (by decide))
  have Z1319 := (m.lowC 25 1 [24, 27, 17, 9, 57] (by decide))
  have Z1320 := (m.lowC 25 1 [24, 29, 17, 9, 57] (by decide))
  have Z1321 := (m.lowC 25 1 [27, 29, 17, 9, 57] (by decide))
  have Z1322 := (m.sepC 26 (by decide))
  have Z1344 := (m.lowC 26 0 [27, 24, 30, 18, 58] (by decide))
  have Z1345 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1346 := (m.lowC 26 0 [27, 24, 18, 10, 58] (by decide))
  have Z1347 := (m.lowC 26 0 [27, 30, 18, 10, 58] (by decide))
  have Z1348 := (m.lowC 26 0 [24, 30, 18, 10, 58] (by decide))
  have Z1354 := (m.upC 26 1 [27, 30, 10] (by decide))
  have Z1355 := (m.upC 26 1 [27, 30, 58] (by decide))
  have Z1365 := (m.upC 26 1 [30, 18, 10] (by decide))
  have Z1366 := (m.upC 26 1 [30, 18, 58] (by decide))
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
  have Z1422 := (m.lowC 27 1 [26, 25, 31, 19, 11] (by decide))
  have Z1423 := (m.lowC 27 1 [26, 25, 31, 19, 59] (by decide))
  have Z1424 := (m.lowC 27 1 [26, 25, 31, 11, 59] (by decide))
  have Z1426 := (m.lowC 27 1 [26, 31, 19, 11, 59] (by decide))
  have Z1427 := (m.lowC 27 1 [25, 31, 19, 11, 59] (by decide))
  have Z1428 := (m.sepC 28 (by decide))
  have Z1432 := (m.upC 28 0 [29, 30, 60] (by decide))
  have Z1443 := (m.upC 28 0 [30, 20, 60] (by decide))
  have Z1444 := (m.upC 28 0 [30, 12, 60] (by decide))
  have Z1449 := (m.lowC 28 0 [29, 30, 24, 20, 12] (by decide))
  have Z1456 := (m.upC 28 1 [29, 30, 20] (by decide))
  have Z1457 := (m.upC 28 1 [29, 30, 12] (by decide))
  have Z1460 := (m.upC 28 1 [29, 24, 12] (by decide))
  have Z1462 := (m.upC 28 1 [29, 20, 12] (by decide))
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
  have Z1486 := (m.upC 29 0 [28, 25, 21] (by decide))
  have Z1487 := (m.upC 29 0 [28, 25, 13] (by decide))
  have Z1492 := (m.upC 29 0 [31, 25, 21] (by decide))
  have Z1493 := (m.upC 29 0 [31, 25, 13] (by decide))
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
  have Z1519 := (m.upC 29 1 [31, 25, 13] (by decide))
  have Z1520 := (m.upC 29 1 [31, 25, 61] (by decide))
  have Z1522 := (m.upC 29 1 [31, 21, 61] (by decide))
  have Z1523 := (m.upC 29 1 [31, 13, 61] (by decide))
  have Z1525 := (m.upC 29 1 [25, 21, 61] (by decide))
  have Z1526 := (m.upC 29 1 [25, 13, 61] (by decide))
  have Z1528 := (m.lowC 29 1 [28, 31, 25, 21, 13] (by decide))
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
  have Z1560 := (m.lowC 30 0 [28, 26, 22, 14, 62] (by decide))
  have Z1561 := (m.upC 30 1 [31, 28, 26] (by decide))
  have Z1562 := (m.upC 30 1 [31, 28, 22] (by decide))
  have Z1563 := (m.upC 30 1 [31, 28, 14] (by decide))
  have Z1564 := (m.upC 30 1 [31, 28, 62] (by decide))
  have Z1565 := (m.upC 30 1 [31, 26, 22] (by decide))
  have Z1566 := (m.upC 30 1 [31, 26, 14] (by decide))
  have Z1567 := (m.upC 30 1 [31, 26, 62] (by decide))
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
  have Z1612 := (m.lowC 31 0 [30, 27, 23, 15, 63] (by decide))
  have Z1613 := (m.lowC 31 0 [29, 27, 23, 15, 63] (by decide))
  have Z1617 := (m.upC 31 1 [30, 29, 63] (by decide))
  have Z1623 := (m.upC 31 1 [30, 15, 63] (by decide))
  have Z1626 := (m.upC 31 1 [29, 27, 63] (by decide))
  have Z1629 := (m.upC 31 1 [29, 15, 63] (by decide))
  have Z1633 := (m.upC 31 1 [23, 15, 63] (by decide))
  have Z1634 := (m.lowC 31 1 [30, 29, 27, 23, 15] (by decide))
  have Z1644 := (m.upC 32 0 [33, 34, 0] (by decide))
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
  have Z1803 := (m.upC 35 0 [34, 33, 3] (by decide))
  have Z1806 := (m.upC 35 0 [34, 39, 3] (by decide))
  have Z1812 := (m.upC 35 0 [33, 39, 3] (by decide))
  have Z1820 := (m.lowC 35 0 [34, 33, 39, 43, 51] (by decide))
  have Z1823 := (m.lowC 35 0 [34, 33, 43, 51, 3] (by decide))
  have Z1824 := (m.lowC 35 0 [34, 39, 43, 51, 3] (by decide))
  have Z1825 := (m.lowC 35 0 [33, 39, 43, 51, 3] (by decide))
  have Z1826 := (m.upC 35 1 [34, 33, 39] (by decide))
  have Z1827 := (m.upC 35 1 [34, 33, 43] (by decide))
  have Z1828 := (m.upC 35 1 [34, 33, 51] (by decide))
  have Z1829 := (m.upC 35 1 [34, 33, 3] (by decide))
  have Z1830 := (m.upC 35 1 [34, 39, 43] (by decide))
  have Z1833 := (m.upC 35 1 [34, 43, 51] (by decide))
  have Z1834 := (m.upC 35 1 [34, 43, 3] (by decide))
  have Z1835 := (m.upC 35 1 [34, 51, 3] (by decide))
  have Z1836 := (m.upC 35 1 [33, 39, 43] (by decide))
  have Z1837 := (m.upC 35 1 [33, 39, 51] (by decide))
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
  have Z1874 := (m.lowC 36 0 [37, 38, 32, 44, 4] (by decide))
  have Z1880 := (m.upC 36 1 [37, 38, 44] (by decide))
  have Z1881 := (m.upC 36 1 [37, 38, 52] (by decide))
  have Z1886 := (m.upC 36 1 [37, 44, 52] (by decide))
  have Z1892 := (m.upC 36 1 [38, 44, 52] (by decide))
  have Z1900 := (m.lowC 36 1 [37, 38, 32, 44, 4] (by decide))
  have Z1901 := (m.lowC 36 1 [37, 38, 32, 52, 4] (by decide))
  have Z1904 := (m.lowC 36 1 [38, 32, 44, 52, 4] (by decide))
  have Z1905 := (m.sepC 37 (by decide))
  have Z1909 := (m.upC 37 0 [36, 39, 5] (by decide))
  have Z1918 := (m.upC 37 0 [39, 33, 5] (by decide))
  have Z1920 := (m.upC 37 0 [39, 45, 5] (by decide))
  have Z1921 := (m.upC 37 0 [39, 53, 5] (by decide))
  have Z1923 := (m.upC 37 0 [33, 45, 5] (by decide))
  have Z1924 := (m.upC 37 0 [33, 53, 5] (by decide))
  have Z1925 := (m.upC 37 0 [45, 53, 5] (by decide))
  have Z1935 := (m.upC 37 1 [36, 39, 5] (by decide))
  have Z1938 := (m.upC 37 1 [36, 33, 5] (by decide))
  have Z1940 := (m.upC 37 1 [36, 45, 5] (by decide))
  have Z1941 := (m.upC 37 1 [36, 53, 5] (by decide))
  have Z1944 := (m.upC 37 1 [39, 33, 5] (by decide))
  have Z1947 := (m.upC 37 1 [39, 53, 5] (by decide))
  have Z1949 := (m.upC 37 1 [33, 45, 5] (by decide))
  have Z1950 := (m.upC 37 1 [33, 53, 5] (by decide))
  have Z1951 := (m.upC 37 1 [45, 53, 5] (by decide))
  have Z1952 := (m.lowC 37 1 [36, 39, 33, 45, 53] (by decide))
  have Z1958 := (m.sepC 38 (by decide))
  have Z1965 := (m.upC 38 0 [39, 34, 6] (by decide))
  have Z1967 := (m.upC 38 0 [39, 46, 6] (by decide))
  have Z1968 := (m.upC 38 0 [39, 54, 6] (by decide))
  have Z1976 := (m.upC 38 0 [34, 46, 6] (by decide))
  have Z1977 := (m.upC 38 0 [34, 54, 6] (by decide))
  have Z1978 := (m.upC 38 0 [46, 54, 6] (by decide))
  have Z1988 := (m.upC 38 1 [39, 36, 6] (by decide))
  have Z1991 := (m.upC 38 1 [39, 34, 6] (by decide))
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
  have Z2038 := (m.upC 39 1 [38, 37, 35] (by decide))
  have Z2039 := (m.upC 39 1 [38, 37, 47] (by decide))
  have Z2042 := (m.upC 39 1 [38, 35, 47] (by decide))
  have Z2048 := (m.upC 39 1 [37, 35, 47] (by decide))
  have Z2049 := (m.upC 39 1 [37, 35, 55] (by decide))
  have Z2054 := (m.upC 39 1 [35, 47, 55] (by decide))
  have Z2060 := (m.lowC 39 1 [38, 37, 35, 55, 7] (by decide))
  have Z2061 := (m.lowC 39 1 [38, 37, 47, 55, 7] (by decide))
  have Z2093 := (m.upC 40 1 [41, 42, 56] (by decide))
  have Z2096 := (m.upC 40 1 [41, 44, 56] (by decide))
  have Z2102 := (m.upC 40 1 [42, 44, 56] (by decide))
  have Z2112 := (m.lowC 40 1 [41, 42, 44, 32, 8] (by decide))
  have Z2117 := (m.sepC 41 (by decide))
  have Z2135 := (m.upC 41 0 [45, 33, 9] (by decide))
  have Z2138 := (m.lowC 41 0 [40, 43, 45, 33, 57] (by decide))
  have Z2140 := (m.lowC 41 0 [40, 43, 45, 57, 9] (by decide))
  have Z2141 := (m.lowC 41 0 [40, 43, 33, 57, 9] (by decide))
  have Z2142 := (m.lowC 41 0 [40, 45, 33, 57, 9] (by decide))
  have Z2143 := (m.lowC 41 0 [43, 45, 33, 57, 9] (by decide))
  have Z2145 := (m.upC 41 1 [40, 43, 33] (by decide))
  have Z2147 := (m.upC 41 1 [40, 43, 9] (by decide))
  have Z2148 := (m.upC 41 1 [40, 45, 33] (by decide))
  have Z2150 := (m.upC 41 1 [40, 45, 9] (by decide))
  have Z2158 := (m.upC 41 1 [43, 33, 9] (by decide))
  have Z2161 := (m.upC 41 1 [45, 33, 9] (by decide))
  have Z2164 := (m.lowC 41 1 [40, 43, 45, 33, 57] (by decide))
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
  have Z2200 := (m.upC 42 1 [43, 40, 10] (by decide))
  have Z2209 := (m.upC 42 1 [40, 46, 10] (by decide))
  have Z2214 := (m.upC 42 1 [46, 34, 10] (by decide))
  have Z2217 := (m.lowC 42 1 [43, 40, 46, 34, 58] (by decide))
  have Z2218 := (m.lowC 42 1 [43, 40, 46, 34, 10] (by decide))
  have Z2219 := (m.lowC 42 1 [43, 40, 46, 58, 10] (by decide))
  have Z2220 := (m.lowC 42 1 [43, 40, 34, 58, 10] (by decide))
  have Z2221 := (m.lowC 42 1 [43, 46, 34, 58, 10] (by decide))
  have Z2222 := (m.lowC 42 1 [40, 46, 34, 58, 10] (by decide))
  have Z2250 := (m.upC 43 1 [42, 41, 47] (by decide))
  have Z2251 := (m.upC 43 1 [42, 41, 35] (by decide))
  have Z2253 := (m.upC 43 1 [42, 41, 11] (by decide))
  have Z2254 := (m.upC 43 1 [42, 47, 35] (by decide))
  have Z2256 := (m.upC 43 1 [42, 47, 11] (by decide))
  have Z2258 := (m.upC 43 1 [42, 35, 11] (by decide))
  have Z2260 := (m.upC 43 1 [41, 47, 35] (by decide))
  have Z2261 := (m.upC 43 1 [41, 47, 59] (by decide))
  have Z2262 := (m.upC 43 1 [41, 47, 11] (by decide))
  have Z2263 := (m.upC 43 1 [41, 35, 59] (by decide))
  have Z2264 := (m.upC 43 1 [41, 35, 11] (by decide))
  have Z2267 := (m.upC 43 1 [47, 35, 11] (by decide))
  have Z2269 := (m.upC 43 1 [35, 59, 11] (by decide))
  have Z2270 := (m.lowC 43 1 [42, 41, 47, 35, 59] (by decide))
  have Z2272 := (m.lowC 43 1 [42, 41, 47, 59, 11] (by decide))
  have Z2273 := (m.lowC 43 1 [42, 41, 35, 59, 11] (by decide))
  have Z2274 := (m.lowC 43 1 [42, 47, 35, 59, 11] (by decide))
  have Z2275 := (m.lowC 43 1 [41, 47, 35, 59, 11] (by decide))
  have Z2276 := (m.sepC 44 (by decide))
  have Z2286 := (m.upC 44 0 [45, 60, 12] (by decide))
  have Z2303 := (m.upC 44 1 [45, 46, 40] (by decide))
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
  have Z2336 := (m.upC 45 0 [44, 41, 13] (by decide))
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
  have Z2377 := (m.lowC 45 1 [44, 47, 41, 37, 13] (by decide))
  have Z2382 := (m.sepC 46 (by decide))
  have Z2393 := (m.upC 46 0 [44, 42, 38] (by decide))
  have Z2394 := (m.upC 46 0 [44, 42, 62] (by decide))
  have Z2395 := (m.upC 46 0 [44, 42, 14] (by decide))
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
  have Z2430 := (m.lowC 46 1 [47, 44, 42, 38, 14] (by decide))
  have Z2432 := (m.lowC 46 1 [47, 44, 38, 62, 14] (by decide))
  have Z2433 := (m.lowC 46 1 [47, 42, 38, 62, 14] (by decide))
  have Z2434 := (m.lowC 46 1 [44, 42, 38, 62, 14] (by decide))
  have Z2464 := (m.upC 47 1 [46, 45, 63] (by decide))
  have Z2467 := (m.upC 47 1 [46, 43, 63] (by decide))
  have Z2469 := (m.upC 47 1 [46, 39, 63] (by decide))
  have Z2471 := (m.upC 47 1 [46, 63, 15] (by decide))
  have Z2473 := (m.upC 47 1 [45, 43, 63] (by decide))
  have Z2477 := (m.upC 47 1 [45, 63, 15] (by decide))
  have Z2478 := (m.upC 47 1 [43, 39, 63] (by decide))
  have Z2481 := (m.upC 47 1 [39, 63, 15] (by decide))
  have Z2483 := (m.lowC 47 1 [46, 45, 43, 39, 15] (by decide))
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
  have Z2566 := (m.lowC 49 0 [48, 53, 57, 33, 17] (by decide))
  have Z2567 := (m.lowC 49 0 [51, 53, 57, 33, 17] (by decide))
  have Z2570 := (m.upC 49 1 [48, 51, 33] (by decide))
  have Z2573 := (m.upC 49 1 [48, 53, 33] (by decide))
  have Z2577 := (m.upC 49 1 [48, 33, 17] (by decide))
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
  have Z2613 := (m.upC 50 0 [54, 34, 18] (by decide))
  have Z2615 := (m.lowC 50 0 [51, 48, 54, 58, 34] (by decide))
  have Z2616 := (m.lowC 50 0 [51, 48, 54, 58, 18] (by decide))
  have Z2618 := (m.lowC 50 0 [51, 48, 58, 34, 18] (by decide))
  have Z2619 := (m.lowC 50 0 [51, 54, 58, 34, 18] (by decide))
  have Z2625 := (m.upC 50 1 [51, 54, 58] (by decide))
  have Z2626 := (m.upC 50 1 [51, 54, 34] (by decide))
  have Z2627 := (m.upC 50 1 [51, 54, 18] (by decide))
  have Z2629 := (m.upC 50 1 [51, 58, 18] (by decide))
  have Z2630 := (m.upC 50 1 [51, 34, 18] (by decide))
  have Z2641 := (m.lowC 50 1 [51, 48, 54, 58, 34] (by decide))
  have Z2642 := (m.lowC 50 1 [51, 48, 54, 58, 18] (by decide))
  have Z2643 := (m.lowC 50 1 [51, 48, 54, 34, 18] (by decide))
  have Z2644 := (m.lowC 50 1 [51, 48, 58, 34, 18] (by decide))
  have Z2645 := (m.lowC 50 1 [51, 54, 58, 34, 18] (by decide))
  have Z2646 := (m.lowC 50 1 [48, 54, 58, 34, 18] (by decide))
  have Z2674 := (m.upC 51 1 [50, 49, 55] (by decide))
  have Z2675 := (m.upC 51 1 [50, 49, 59] (by decide))
  have Z2676 := (m.upC 51 1 [50, 49, 35] (by decide))
  have Z2677 := (m.upC 51 1 [50, 49, 19] (by decide))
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
  have Z2692 := (m.upC 51 1 [55, 35, 19] (by decide))
  have Z2693 := (m.upC 51 1 [59, 35, 19] (by decide))
  have Z2694 := (m.lowC 51 1 [50, 49, 55, 59, 35] (by decide))
  have Z2695 := (m.lowC 51 1 [50, 49, 55, 59, 19] (by decide))
  have Z2697 := (m.lowC 51 1 [50, 49, 59, 35, 19] (by decide))
  have Z2698 := (m.lowC 51 1 [50, 55, 59, 35, 19] (by decide))
  have Z2699 := (m.lowC 51 1 [49, 55, 59, 35, 19] (by decide))
  have Z2700 := (m.sepC 52 (by decide))
  have Z2702 := (m.upC 52 0 [53, 54, 60] (by decide))
  have Z2723 := (m.lowC 52 0 [53, 54, 48, 36, 20] (by decide))
  have Z2729 := (m.upC 52 1 [53, 54, 36] (by decide))
  have Z2730 := (m.upC 52 1 [53, 54, 20] (by decide))
  have Z2732 := (m.upC 52 1 [53, 48, 36] (by decide))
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
  have Z2756 := (m.upC 53 0 [52, 55, 37] (by decide))
  have Z2757 := (m.upC 53 0 [52, 55, 21] (by decide))
  have Z2759 := (m.upC 53 0 [52, 49, 37] (by decide))
  have Z2765 := (m.upC 53 0 [55, 49, 37] (by decide))
  have Z2766 := (m.upC 53 0 [55, 49, 21] (by decide))
  have Z2777 := (m.lowC 53 0 [52, 55, 61, 37, 21] (by decide))
  have Z2778 := (m.lowC 53 0 [52, 49, 61, 37, 21] (by decide))
  have Z2781 := (m.upC 53 1 [52, 55, 61] (by decide))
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
  have Z2802 := (m.lowC 53 1 [52, 55, 49, 37, 21] (by decide))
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
  have Z2819 := (m.upC 54 0 [52, 50, 22] (by decide))
  have Z2823 := (m.upC 54 0 [50, 62, 38] (by decide))
  have Z2824 := (m.upC 54 0 [50, 62, 22] (by decide))
  have Z2832 := (m.lowC 54 0 [52, 50, 62, 38, 22] (by decide))
  have Z2833 := (m.upC 54 1 [55, 52, 50] (by decide))
  have Z2835 := (m.upC 54 1 [55, 52, 38] (by decide))
  have Z2836 := (m.upC 54 1 [55, 52, 22] (by decide))
  have Z2837 := (m.upC 54 1 [55, 50, 62] (by decide))
  have Z2838 := (m.upC 54 1 [55, 50, 38] (by decide))
  have Z2839 := (m.upC 54 1 [55, 50, 22] (by decide))
  have Z2840 := (m.upC 54 1 [55, 62, 38] (by decide))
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
  have Z2859 := (m.sepC 55 (by decide))
  have Z2862 := (m.upC 55 0 [54, 53, 39] (by decide))
  have Z2863 := (m.upC 55 0 [54, 53, 23] (by decide))
  have Z2869 := (m.upC 55 0 [54, 39, 23] (by decide))
  have Z2880 := (m.lowC 55 0 [54, 53, 51, 63, 39] (by decide))
  have Z2881 := (m.lowC 55 0 [54, 53, 51, 63, 23] (by decide))
  have Z2882 := (m.lowC 55 0 [54, 53, 51, 39, 23] (by decide))
  have Z2883 := (m.lowC 55 0 [54, 53, 63, 39, 23] (by decide))
  have Z2884 := (m.lowC 55 0 [54, 51, 63, 39, 23] (by decide))
  have Z2885 := (m.lowC 55 0 [53, 51, 63, 39, 23] (by decide))
  have Z2887 := (m.upC 55 1 [54, 53, 63] (by decide))
  have Z2888 := (m.upC 55 1 [54, 53, 39] (by decide))
  have Z2890 := (m.upC 55 1 [54, 51, 63] (by decide))
  have Z2896 := (m.upC 55 1 [53, 51, 63] (by decide))
  have Z2899 := (m.upC 55 1 [53, 63, 39] (by decide))
  have Z2902 := (m.upC 55 1 [51, 63, 39] (by decide))
  have Z2903 := (m.upC 55 1 [51, 63, 23] (by decide))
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
  have Z3026 := (m.upC 58 1 [59, 56, 62] (by decide))
  have Z3027 := (m.upC 58 1 [59, 56, 50] (by decide))
  have Z3036 := (m.upC 58 1 [56, 62, 50] (by decide))
  have Z3037 := (m.upC 58 1 [56, 62, 42] (by decide))
  have Z3038 := (m.upC 58 1 [56, 62, 26] (by decide))
  have Z3039 := (m.upC 58 1 [56, 50, 42] (by decide))
  have Z3040 := (m.upC 58 1 [56, 50, 26] (by decide))
  have Z3041 := (m.upC 58 1 [56, 42, 26] (by decide))
  have Z3050 := (m.lowC 58 1 [59, 62, 50, 42, 26] (by decide))
  have Z3052 := (m.sepC 59 (by decide))
  have Z3083 := (m.upC 59 1 [58, 63, 51] (by decide))
  have Z3095 := (m.upC 59 1 [63, 51, 43] (by decide))
  have Z3096 := (m.upC 59 1 [63, 51, 27] (by decide))
  have Z3097 := (m.upC 59 1 [63, 43, 27] (by decide))
  have Z3102 := (m.lowC 59 1 [58, 57, 51, 43, 27] (by decide))
  have Z3105 := (m.sepC 60 (by decide))
  have Z3116 := (m.upC 60 0 [62, 56, 52] (by decide))
  have Z3117 := (m.upC 60 0 [62, 56, 44] (by decide))
  have Z3118 := (m.upC 60 0 [62, 56, 28] (by decide))
  have Z3122 := (m.upC 60 0 [56, 52, 44] (by decide))
  have Z3123 := (m.upC 60 0 [56, 52, 28] (by decide))
  have Z3124 := (m.upC 60 0 [56, 44, 28] (by decide))
  have Z3129 := (m.lowC 60 0 [61, 62, 52, 44, 28] (by decide))
  have Z3158 := (m.sepC 61 (by decide))
  have Z3198 := (m.upC 61 1 [63, 53, 45] (by decide))
  have Z3199 := (m.upC 61 1 [63, 53, 29] (by decide))
  have Z3200 := (m.upC 61 1 [63, 45, 29] (by decide))
  have Z3209 := (m.lowC 61 1 [60, 57, 53, 45, 29] (by decide))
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
  have Z3263 := (m.lowC 62 1 [60, 58, 54, 46, 30] (by decide))
  have Z3264 := (m.sepC 63 (by decide))
  have Z3291 := (m.upC 63 1 [62, 61, 59] (by decide))
  have Z3292 := (m.upC 63 1 [62, 61, 55] (by decide))
  have Z3293 := (m.upC 63 1 [62, 61, 47] (by decide))
  have Z3294 := (m.upC 63 1 [62, 61, 31] (by decide))
  have Z3298 := (m.upC 63 1 [62, 55, 47] (by decide))
  have Z3300 := (m.upC 63 1 [62, 47, 31] (by decide))
  have Z3301 := (m.upC 63 1 [61, 59, 55] (by decide))
  have Z3302 := (m.upC 63 1 [61, 59, 47] (by decide))
  have Z3303 := (m.upC 63 1 [61, 59, 31] (by decide))
  have Z3304 := (m.upC 63 1 [61, 55, 47] (by decide))
  have Z3305 := (m.upC 63 1 [61, 55, 31] (by decide))
  have Z3306 := (m.upC 63 1 [61, 47, 31] (by decide))
  have Z3310 := (m.upC 63 1 [55, 47, 31] (by decide))
  have Z3315 := (m.lowC 63 1 [62, 59, 55, 47, 31] (by decide))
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
  have Z3357 := (m.bitC 3 4 (by decide))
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
  have Z3437 := (m.bitC 11 4 (by decide))
  have Z3441 := (m.bitC 12 0 (by decide))
  have Z3443 := (m.bitC 12 1 (by decide))
  have Z3445 := (m.bitC 12 2 (by decide))
  have Z3446 := (m.bitC 12 3 (by decide))
  have Z3469 := (m.bitC 15 0 (by decide))
  have Z3470 := (m.bitC 15 1 (by decide))
  have Z3472 := (m.bitC 15 3 (by decide))
  have Z3473 := (m.bitC 15 4 (by decide))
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
  have Z3525 := (m.bitC 20 5 (by decide))
  have Z3545 := (m.bitC 23 0 (by decide))
  have Z3546 := (m.bitC 23 1 (by decide))
  have Z3551 := (m.bitC 23 5 (by decide))
  have Z3564 := (m.bitC 25 1 (by decide))
  have Z3572 := (m.bitC 26 0 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3602 := (m.bitC 29 3 (by decide))
  have Z3603 := (m.bitC 29 4 (by decide))
  have Z3611 := (m.bitC 30 4 (by decide))
  have Z3612 := (m.bitC 30 5 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3616 := (m.bitC 31 2 (by decide))
  have Z3632 := (m.bitC 33 0 (by decide))
  have Z3633 := (m.bitC 33 1 (by decide))
  have Z3639 := (m.bitC 33 4 (by decide))
  have Z3641 := (m.bitC 33 5 (by decide))
  have Z3642 := (m.bitC 34 0 (by decide))
  have Z3644 := (m.bitC 34 1 (by decide))
  have Z3645 := (m.bitC 34 2 (by decide))
  have Z3649 := (m.bitC 34 4 (by decide))
  have Z3651 := (m.bitC 34 5 (by decide))
  have Z3656 := (m.bitC 35 3 (by decide))
  have Z3661 := (m.bitC 36 0 (by decide))
  have Z3689 := (m.bitC 39 0 (by decide))
  have Z3690 := (m.bitC 39 1 (by decide))
  have Z3691 := (m.bitC 39 2 (by decide))
  have Z3692 := (m.bitC 39 3 (by decide))
  have Z3696 := (m.bitC 39 5 (by decide))
  have Z3708 := (m.bitC 41 1 (by decide))
  have Z3716 := (m.bitC 42 0 (by decide))
  have Z3743 := (m.bitC 45 1 (by decide))
  have Z3746 := (m.bitC 45 3 (by decide))
  have Z3749 := (m.bitC 45 5 (by decide))
  have Z3750 := (m.bitC 46 0 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3757 := (m.bitC 46 5 (by decide))
  have Z3776 := (m.bitC 49 1 (by decide))
  have Z3784 := (m.bitC 50 0 (by decide))
  have Z3801 := (m.bitC 52 0 (by decide))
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
  have Z3867 := (m.bitC 60 1 (by decide))
  have Z3868 := (m.conC 1 (by decide))
  have Z3872 := (m.bitC 60 5 (by decide))
  have Z3875 := (m.conC 7 (by decide))
  have Z3881 := (m.conC 6 (by decide))
  have Z3883 := (m.bitC 62 2 (by decide))
  have Z3893 := (m.unitC 4 0 (by decide))
  have Z3894 := (m.unitC 4 1 (by decide))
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
  have Z3933 := (m.pairC 1 0 59 0 (by decide))
  have Z3937 := (m.pairC 1 0 62 0 (by decide))
  have Z3940 := (m.pairC 2 0 7 1 (by decide))
  have Z3943 := (m.pairC 2 0 11 0 (by decide))
  have Z3945 := (m.pairC 2 0 19 0 (by decide))
  have Z3947 := (m.pairC 2 0 25 0 (by decide))
  have Z3949 := (m.pairC 2 0 26 0 (by decide))
  have Z3951 := (m.pairC 2 0 28 0 (by decide))
  have Z3953 := (m.pairC 2 0 31 0 (by decide))
  have Z3955 := (m.pairC 2 0 35 0 (by decide))
  have Z3957 := (m.pairC 2 0 41 0 (by decide))
  have Z3959 := (m.pairC 2 0 42 0 (by decide))
  have Z3961 := (m.pairC 2 0 44 0 (by decide))
  have Z3963 := (m.pairC 2 0 47 0 (by decide))
  have Z3965 := (m.pairC 2 0 49 0 (by decide))
  have Z3967 := (m.pairC 2 0 50 0 (by decide))
  have Z3969 := (m.pairC 2 0 52 0 (by decide))
  have Z3971 := (m.pairC 2 0 55 0 (by decide))
  have Z3973 := (m.pairC 2 0 59 0 (by decide))
  have Z3977 := (m.pairC 2 0 62 0 (by decide))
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
  have Z4013 := (m.pairC 7 0 62 0 (by decide))
  have Z4014 := (m.pairC 7 1 62 0 (by decide))
  have Z4015 := (m.pairC 11 0 19 0 (by decide))
  have Z4016 := (m.pairC 11 0 25 0 (by decide))
  have Z4017 := (m.pairC 11 0 26 0 (by decide))
  have Z4018 := (m.pairC 11 0 28 0 (by decide))
  have Z4019 := (m.pairC 11 0 31 0 (by decide))
  have Z4020 := (m.pairC 11 0 35 0 (by decide))
  have Z4023 := (m.pairC 11 0 44 0 (by decide))
  have Z4024 := (m.pairC 11 0 47 0 (by decide))
  have Z4025 := (m.pairC 11 0 49 0 (by decide))
  have Z4026 := (m.pairC 11 0 50 0 (by decide))
  have Z4027 := (m.pairC 11 0 52 0 (by decide))
  have Z4028 := (m.pairC 11 0 55 0 (by decide))
  have Z4029 := (m.pairC 11 0 59 0 (by decide))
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
  have Z4045 := (m.pairC 19 0 59 0 (by decide))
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
  have Z4060 := (m.pairC 25 0 59 0 (by decide))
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
  have Z4074 := (m.pairC 26 0 59 0 (by decide))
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
  have Z4087 := (m.pairC 28 0 59 0 (by decide))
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
  have Z4099 := (m.pairC 31 0 59 0 (by decide))
  have Z4101 := (m.pairC 31 0 62 0 (by decide))
  have Z4102 := (m.pairC 35 0 41 0 (by decide))
  have Z4103 := (m.pairC 35 0 42 0 (by decide))
  have Z4104 := (m.pairC 35 0 44 0 (by decide))
  have Z4105 := (m.pairC 35 0 47 0 (by decide))
  have Z4106 := (m.pairC 35 0 49 0 (by decide))
  have Z4107 := (m.pairC 35 0 50 0 (by decide))
  have Z4108 := (m.pairC 35 0 52 0 (by decide))
  have Z4109 := (m.pairC 35 0 55 0 (by decide))
  have Z4110 := (m.pairC 35 0 59 0 (by decide))
  have Z4112 := (m.pairC 35 0 62 0 (by decide))
  have Z4113 := (m.pairC 41 0 42 0 (by decide))
  have Z4114 := (m.pairC 41 0 44 0 (by decide))
  have Z4115 := (m.pairC 41 0 47 0 (by decide))
  have Z4116 := (m.pairC 41 0 49 0 (by decide))
  have Z4117 := (m.pairC 41 0 50 0 (by decide))
  have Z4118 := (m.pairC 41 0 52 0 (by decide))
  have Z4119 := (m.pairC 41 0 55 0 (by decide))
  have Z4120 := (m.pairC 41 0 59 0 (by decide))
  have Z4122 := (m.pairC 41 0 62 0 (by decide))
  have Z4123 := (m.pairC 42 0 44 0 (by decide))
  have Z4124 := (m.pairC 42 0 47 0 (by decide))
  have Z4125 := (m.pairC 42 0 49 0 (by decide))
  have Z4126 := (m.pairC 42 0 50 0 (by decide))
  have Z4127 := (m.pairC 42 0 52 0 (by decide))
  have Z4128 := (m.pairC 42 0 55 0 (by decide))
  have Z4129 := (m.pairC 42 0 59 0 (by decide))
  have Z4131 := (m.pairC 42 0 62 0 (by decide))
  have Z4132 := (m.pairC 44 0 47 0 (by decide))
  have Z4133 := (m.pairC 44 0 49 0 (by decide))
  have Z4134 := (m.pairC 44 0 50 0 (by decide))
  have Z4135 := (m.pairC 44 0 52 0 (by decide))
  have Z4136 := (m.pairC 44 0 55 0 (by decide))
  have Z4137 := (m.pairC 44 0 59 0 (by decide))
  have Z4139 := (m.pairC 44 0 62 0 (by decide))
  have Z4140 := (m.pairC 47 0 49 0 (by decide))
  have Z4141 := (m.pairC 47 0 50 0 (by decide))
  have Z4142 := (m.pairC 47 0 52 0 (by decide))
  have Z4143 := (m.pairC 47 0 55 0 (by decide))
  have Z4144 := (m.pairC 47 0 59 0 (by decide))
  have Z4146 := (m.pairC 47 0 62 0 (by decide))
  have Z4147 := (m.pairC 49 0 50 0 (by decide))
  have Z4148 := (m.pairC 49 0 52 0 (by decide))
  have Z4149 := (m.pairC 49 0 55 0 (by decide))
  have Z4150 := (m.pairC 49 0 59 0 (by decide))
  have Z4152 := (m.pairC 49 0 62 0 (by decide))
  have Z4153 := (m.pairC 50 0 52 0 (by decide))
  have Z4154 := (m.pairC 50 0 55 0 (by decide))
  have Z4155 := (m.pairC 50 0 59 0 (by decide))
  have Z4157 := (m.pairC 50 0 62 0 (by decide))
  have Z4158 := (m.pairC 52 0 55 0 (by decide))
  have Z4159 := (m.pairC 52 0 59 0 (by decide))
  have Z4161 := (m.pairC 52 0 62 0 (by decide))
  have Z4162 := (m.pairC 55 0 59 0 (by decide))
  have Z4164 := (m.pairC 55 0 62 0 (by decide))
  have Z4166 := (m.pairC 59 0 62 0 (by decide))
  intro h44 h48 h52 h58 h59 h61 h81 h122 h126 h128 h188
  have u44 := negOk (f:=f) (i:=44) (fun eq => h44 ((cell (p:=z) (x:=43) (s:=0) (by decide) (by decide)).mp eq))
  have u48 := negOk (f:=f) (i:=48) (fun eq => h48 ((cell (p:=z) (x:=47) (s:=0) (by decide) (by decide)).mp eq))
  have u52 := negOk (f:=f) (i:=52) (fun eq => h52 ((cell (p:=z) (x:=51) (s:=0) (by decide) (by decide)).mp eq))
  have u58 := negOk (f:=f) (i:=58) (fun eq => h58 ((cell (p:=z) (x:=57) (s:=0) (by decide) (by decide)).mp eq))
  have u59 := negOk (f:=f) (i:=59) (fun eq => h59 ((cell (p:=z) (x:=58) (s:=0) (by decide) (by decide)).mp eq))
  have u61 := posOk (f:=f) (i:=61) ((cell (p:=z) (x:=60) (s:=0) (by decide) (by decide)).mpr h61)
  have u81 := posOk (f:=f) (i:=81) ((cell (p:=z) (x:=16) (s:=1) (by decide) (by decide)).mpr h81)
  have u122 := negOk (f:=f) (i:=122) (fun eq => h122 ((cell (p:=z) (x:=57) (s:=1) (by decide) (by decide)).mp eq))
  have u126 := posOk (f:=f) (i:=126) ((cell (p:=z) (x:=61) (s:=1) (by decide) (by decide)).mpr h126)
  have u128 := posOk (f:=f) (i:=128) ((cell (p:=z) (x:=63) (s:=1) (by decide) (by decide)).mpr h128)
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
  have u57 := Z2912
  have u121 := Z2913
  have u49 := (R u61 (R u57 Z2923 57) 61)
  have u41 := (R u61 (R u57 Z2924 57) 61)
  have u25 := (R u61 (R u57 Z2925 57) 61)
  have u125 := (R u61 Z3105 61)
  have u62 := (R u126 Z3158 126)
  have u64 := (R u128 Z3264 128)
  have u206 := (R u188 Z3858 188)
  have u208 := (R u188 Z3859 188)
  have u209 := (R u188 Z3860 188)
  have u210 := (R u209 Z3861 209)
  have u212 := (R u188 Z3862 188)
  have u214 := (R u188 Z3863 188)
  have u207 := (R u208 Z3875 208)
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
  have u164 := (R Z3656 u211 211)
  have u170 := (R Z3708 u207 207)
  have u171 := (R Z3716 u205 205)
  have u178 := (R Z3776 u207 207)
  have u179 := (R Z3784 u205 205)
  have u181 := (R Z3801 u205 205)
  have u184 := (R Z3828 u210 210)
  have good : Claims4 f s2132160 := ⟨⟨⟨⟨⟨⟨(R u1 Z16 1),Z3811,(R u1 Z16 1),(R u1 Z16 1)⟩,(R u81 Z1043 81),(R (R Z1795 u67 67) u97 97),Z2644⟩,⟨⟨Z431,Z3994,Z431,Z431⟩,(R (R (R Z1291 u25 25) u58 58) u154 154),(R u7 Z1977 7),Z2807⟩,⟨⟨Z622,Z4066,Z622,Z622⟩,(R u61 Z1432 61),Z2254,(R u121 Z3041 121)⟩,⟨⟨Z856,Z4136,Z856,Z856⟩,Z1575,Z2413,Z3380⟩⟩,⟨⟨⟨(R (R Z188 u66 66) u67 67),Z3907,(R (R Z188 u66 66) u67 67),(R (R Z188 u66 66) u67 67)⟩,(R u70 Z1093 70),Z1830,Z2688⟩,⟨⟨Z478,Z4010,Z478,Z478⟩,(R (R (R Z1346 u25 25) u59 59) u155 155),Z2038,Z2836⟩,⟨⟨(R u70 Z670 70),Z4083,(R u70 Z670 70),(R u70 Z670 70)⟩,Z1483,(R u61 Z2286 61),(R u128 (R u126 Z3199 126) 128)⟩,⟨⟨(R Z897 u66 66),Z4155,(R Z897 u66 66),(R Z897 u66 66)⟩,(R (R Z1610 u64 64) u160 160),(R u128 Z2464 128),Z3446⟩⟩,⟨⟨⟨(R u70 Z278 70),Z3943,(R u70 Z278 70),(R u70 Z278 70)⟩,(R u71 Z1144 71),Z1852,Z2736⟩,⟨⟨(R (R Z526 u67 67) u73 73),Z4031,(R (R Z526 u67 67) u73 73),(R (R Z526 u67 67) u73 73)⟩,Z1378,(R (R (R (R Z2141 u41 41) u44 44) u58 58) u170 170),Z2857⟩,⟨⟨(R u71 Z714 71),Z4101,(R u71 Z714 71),(R u71 Z714 71)⟩,(R u126 Z1517 126),Z2334,(R u128 (R u126 Z3291 126) 128)⟩,⟨Z942,Z1704,Z2560,Z3524⟩⟩,⟨⟨⟨Z315,Z3977,Z315,Z315⟩,Z1186,(R u6 Z1925 6),(R Z2778 u62 62)⟩,⟨⟨Z568,Z4049,Z568,Z568⟩,Z1402,(R (R (R (R Z2191 u41 41) u44 44) u59 59) u171 171),(R u128 Z2902 128)⟩,⟨⟨Z772,Z4118,Z772,Z772⟩,Z1543,(R u126 Z2371 126),Z3319⟩,⟨Z995,Z1748,(R Z2592 u122 122),Z3645⟩⟩⟩,⟨⟨⟨⟨(R u6 (R u1 Z41 1) 6),Z3820,(R u6 (R u1 Z41 1) 6),(R u6 (R u1 Z41 1) 6)⟩,Z1057,Z1800,Z2675⟩,⟨⟨Z440,Z3998,Z440,Z440⟩,(R (R Z1295 u58 58) u154 154),(R u71 Z1994 71),Z2811⟩,⟨⟨Z633,Z4070,Z633,Z633⟩,Z1456,Z2261,(R u128 Z3095 128)⟩,⟨⟨(R Z866 u17 17),(R Z4141 u48 48),(R Z866 u17 17),(R Z866 u17 17)⟩,Z1581,Z2418,Z3386⟩⟩,⟨⟨⟨(R u6 Z256 6),Z3915,(R u6 Z256 6),(R u6 Z256 6)⟩,(R u70 Z1100 70),Z1836,Z2693⟩,⟨⟨Z486,Z4016,Z486,Z486⟩,Z1355,Z2049,Z2840⟩,⟨⟨(R u70 Z677 70),Z4087,(R u70 Z677 70),(R u70 Z677 70)⟩,Z1492,Z2309,(R u61 Z3225 61)⟩,⟨⟨Z916,Z4161,Z916,Z916⟩,(R u128 Z1623 128),(R u128 Z2473 128),Z3473⟩⟩,⟨⟨⟨(R u7 Z286 7),Z3951,(R u7 Z286 7),(R u7 Z286 7)⟩,(R u71 Z1152 71),Z1886,(R Z2748 u125 125)⟩,⟨⟨Z532,Z4035,Z532,Z532⟩,Z1382,Z2147,Z2869⟩,⟨⟨(R u71 Z723 71),(R Z4105 u48 48),(R u71 Z723 71),(R u71 Z723 71)⟩,(R u126 Z1523 126),Z2357,(R u128 Z3298 128)⟩,⟨Z954,Z1715,(R (R (R Z2566 u49 49) u58 58) u178 178),Z3551⟩⟩,⟨⟨⟨(R u7 (R u6 Z319 6) 7),Z3982,(R u7 (R u6 Z319 6) 7),(R u7 (R u6 Z319 6) 7)⟩,Z1212,(R u70 Z1941 70),Z2786⟩,⟨⟨Z576,Z4053,Z576,Z576⟩,Z1407,Z2200,(R u121 Z2938 121)⟩,⟨⟨Z790,Z4123,Z790,Z790⟩,Z1560,Z2382,Z3326⟩,⟨Z1001,Z1754,(R (R (R (R Z2615 u49 49) u52 52) u59 59) u179 179),Z3689⟩⟩⟩,⟨⟨⟨⟨(R u7 (R u1 Z100 1) 7),Z3865,(R u7 (R u1 Z100 1) 7),(R u7 (R u1 Z100 1) 7)⟩,(R u6 Z1071 6),(R (R (R Z1820 u44 44) u52 52) u164 164),Z2680⟩,⟨⟨Z460,Z4002,Z460,Z460⟩,(R Z1317 u122 122),(R u71 Z2002 71),Z2815⟩,⟨⟨(R u6 Z648 6),Z4074,(R u6 Z648 6),(R u6 Z648 6)⟩,Z1468,Z2267,(R u61 (R u57 Z3116 57) 61)⟩,⟨⟨(R u81 Z875 81),(R Z4146 u48 48),(R u81 Z875 81),(R u81 Z875 81)⟩,Z1585,Z2422,Z3415⟩⟩,⟨⟨⟨(R u6 Z261 6),(R Z3923 u48 48),(R u6 Z261 6),(R u6 Z261 6)⟩,Z1110,Z1841,Z2698⟩,⟨⟨Z495,Z4020,Z495,Z495⟩,Z1370,(R u121 Z2093 121),Z2846⟩,⟨⟨(R u7 Z688 7),Z4092,(R u7 Z688 7),(R u7 Z688 7)⟩,Z1508,Z2317,(R (R (R Z3236 u59 59) u64 64) u191 191)⟩,⟨(R u81 Z926 81),Z1634,Z2483,Z3495⟩⟩,⟨⟨⟨(R u7 (R Z298 u5 5) 7),Z3959,(R u7 (R Z298 u5 5) 7),(R u7 (R Z298 u5 5) 7)⟩,Z1158,(R (R Z1904 u69 69) u97 97),Z2753⟩,⟨⟨(R (R Z552 u44 44) u140 140),(R Z4040 u48 48),(R (R Z552 u44 44) u140 140),(R (R Z552 u44 44) u140 140)⟩,Z1387,Z2161,(R (R Z2883 u64 64) u184 184)⟩,⟨⟨(R u71 Z730 71),Z4109,(R u71 Z730 71),(R u71 Z730 71)⟩,Z1534,(R u126 Z2361 126),(R u128 (R u126 Z3303 126) 128)⟩,⟨(R (R Z976 u52 52) u148 148),Z1733,Z2577,Z3612⟩⟩,⟨⟨⟨(R u71 (R u70 Z345 70) 71),Z3986,(R u71 (R u70 Z345 70) 71),(R u71 (R u70 Z345 70) 71)⟩,(R u121 Z1249 121),(R u70 Z1950 70),Z2791⟩,⟨⟨Z580,Z4057,Z580,Z580⟩,Z1415,Z2218,(R (R (R u121 Z2945 121) u122 122) u125 125)⟩,⟨⟨(R u81 (R u65 Z828 65) 81),Z4127,(R u81 (R u65 Z828 65) 81),(R u81 (R u65 Z828 65) 81)⟩,Z1564,Z2399,Z3352⟩,⟨(R (R Z1025 u5 5) u17 17),Z1763,Z2625,Z3696⟩⟩⟩,⟨⟨⟨⟨Z162,Z3872,Z162,Z162⟩,(R u6 Z1077 6),Z1826,Z2684⟩,⟨⟨(R (R Z469 u66 66) u73 73),Z4006,(R (R Z469 u66 66) u73 73),(R (R Z469 u66 66) u73 73)⟩,(R Z1321 u122 122),Z2011,Z2824⟩,⟨⟨(R u70 Z661 70),Z4079,(R u70 Z661 70),(R u70 Z661 70)⟩,(R Z1479 u125 125),Z2273,(R u61 (R u57 Z3123 57) 61)⟩,⟨⟨Z882,Z4150,Z882,Z882⟩,Z1590,Z2430,Z3425⟩⟩,⟨⟨⟨(R u70 Z271 70),Z3931,(R u70 Z271 70),(R u70 Z271 70)⟩,(R u7 Z1127 7),Z1848,(R (R Z2723 u49 49) u181 181)⟩,⟨⟨Z510,Z4026,Z510,Z510⟩,Z1374,Z2117,Z2853⟩,⟨⟨(R u7 Z701 7),Z4096,(R u7 Z701 7),(R u7 Z701 7)⟩,Z1512,(R Z2326 u125 125),(R u128 Z3245 128)⟩,⟨Z933,Z1696,(R u121 Z2525 121),Z3505⟩⟩,⟨⟨⟨(R u71 Z311 71),Z3967,(R u71 Z311 71),(R u71 Z311 71)⟩,Z1174,(R u6 Z1920 6),Z2759⟩,⟨⟨Z557,Z4044,Z557,Z557⟩,Z1392,(R Z2168 u122 122),Z2888⟩,⟨⟨Z745,Z4114,Z745,Z745⟩,Z1538,Z2366,(R u128 Z3310 128)⟩,⟨Z986,(R (R Z1743 u66 66) u97 97),Z2586,Z3639⟩⟩,⟨⟨⟨Z421,Z3990,Z421,Z421⟩,(R u121 (R u81 Z1260 81) 121),(R u7 Z1965 7),(R u126 Z2796 126)⟩,⟨⟨(R Z602 u5 5),Z4062,(R Z602 u5 5),(R Z602 u5 5)⟩,Z1424,Z2222,(R u121 Z3037 121)⟩,⟨⟨(R u81 (R u65 Z835 65) 81),(R Z4132 u48 48),(R u81 (R u65 Z835 65) 81),(R u81 (R u65 Z835 65) 81)⟩,Z1570,Z2409,Z3373⟩,⟨(R u81 Z1035 81),Z1778,Z2630,Z3750⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R (R (R u1 Z18 1) u5 5) u17 17),Z3816,(R (R (R u1 Z18 1) u5 5) u17 17),(R (R (R u1 Z18 1) u5 5) u17 17)⟩,Z1045,(R (R Z1796 u67 67) u97 97),Z2645⟩,⟨⟨Z433,Z3995,Z433,Z433⟩,(R (R (R Z1292 u25 25) u58 58) u154 154),(R u7 Z1978 7),Z2808⟩,⟨⟨(R (R Z627 u69 69) u73 73),Z4067,(R (R Z627 u69 69) u73 73),(R (R Z627 u69 69) u73 73)⟩,(R u61 Z1443 61),Z2256,Z3050⟩,⟨⟨Z858,Z4137,Z858,Z858⟩,Z1576,Z2414,Z3382⟩⟩,⟨⟨⟨(R (R Z189 u66 66) u67 67),Z3909,(R (R Z189 u66 66) u67 67),(R (R Z189 u66 66) u67 67)⟩,(R u70 Z1095 70),Z1833,Z2689⟩,⟨⟨Z480,Z4013,Z480,Z480⟩,(R (R Z1347 u59 59) u155 155),Z2039,Z2837⟩,⟨⟨(R u70 Z673 70),Z4084,(R u70 Z673 70),(R u70 Z673 70)⟩,Z1484,Z2303,(R u128 (R u126 Z3200 126) 128)⟩,⟨⟨Z898,Z4157,Z898,Z898⟩,(R (R Z1612 u64 64) u160 160),(R u128 Z2467 128),Z3469⟩⟩,⟨⟨⟨(R u70 Z279 70),Z3945,(R u70 Z279 70),(R u70 Z279 70)⟩,(R u71 Z1146 71),(R Z1874 u5 5),Z2738⟩,⟨⟨Z527,Z4032,Z527,Z527⟩,Z1379,(R (R (R Z2142 u41 41) u58 58) u170 170),Z2859⟩,⟨⟨(R u71 Z717 71),Z4102,(R u71 Z717 71),(R u71 Z717 71)⟩,Z1519,Z2336,(R u128 (R u126 Z3292 126) 128)⟩,⟨(R Z949 u67 67),Z1705,(R (R (R (R Z2562 u49 49) u52 52) u58 58) u178 178),Z3525⟩⟩,⟨⟨⟨(R u7 (R u6 Z316 6) 7),Z3979,(R u7 (R u6 Z316 6) 7),(R u7 (R u6 Z316 6) 7)⟩,Z1191,(R u70 Z1935 70),(R u126 Z2781 126)⟩,⟨⟨Z569,Z4050,Z569,Z569⟩,Z1403,(R (R (R (R Z2193 u41 41) u44 44) u59 59) u171 171),(R u128 Z2903 128)⟩,⟨⟨Z778,Z4119,Z778,Z778⟩,Z1544,(R u126 Z2372 126),Z3320⟩,⟨Z998,Z1749,(R Z2593 u122 122),Z3649⟩⟩⟩,⟨⟨⟨⟨(R u6 (R u1 Z42 1) 6),Z3823,(R u6 (R u1 Z42 1) 6),(R u6 (R u1 Z42 1) 6)⟩,(R u6 Z1060 6),Z1803,Z2676⟩,⟨⟨Z442,(R Z3999 u48 48),Z442,Z442⟩,Z1301,(R u71 Z1997 71),Z2812⟩,⟨⟨(R u6 Z635 6),Z4071,(R u6 Z635 6),(R u6 Z635 6)⟩,Z1457,Z2262,(R u128 Z3096 128)⟩,⟨⟨(R Z868 u17 17),(R Z4142 u48 48),(R Z868 u17 17),(R Z868 u17 17)⟩,Z1582,Z2419,Z3388⟩⟩,⟨⟨⟨(R u6 Z257 6),Z3917,(R u6 Z257 6),(R u6 Z257 6)⟩,(R u70 Z1102 70),Z1837,Z2694⟩,⟨⟨Z487,Z4017,Z487,Z487⟩,Z1365,Z2054,Z2843⟩,⟨⟨(R u70 Z679 70),Z4089,(R u70 Z679 70),(R u70 Z679 70)⟩,Z1493,Z2311,(R u61 Z3226 61)⟩,⟨⟨(R Z919 u17 17),Z4162,(R Z919 u17 17),(R Z919 u17 17)⟩,(R u128 Z1626 128),(R u128 Z2477 128),Z3488⟩⟩,⟨⟨⟨(R u7 Z287 7),Z3953,(R u7 Z287 7),(R u7 Z287 7)⟩,(R u71 Z1153 71),Z1892,(R Z2750 u125 125)⟩,⟨⟨Z538,Z4037,Z538,Z538⟩,Z1384,Z2148,(R (R (R Z2880 u52 52) u64 64) u184 184)⟩,⟨⟨(R u71 Z726 71),Z4106,(R u71 Z726 71),(R u71 Z726 71)⟩,(R u126 Z1525 126),(R u126 Z2358 126),(R u128 Z3300 128)⟩,⟨Z963,Z1716,(R (R (R Z2567 u52 52) u58 58) u178 178),Z3602⟩⟩,⟨⟨⟨(R u71 (R u70 Z342 70) 71),Z3983,(R u71 (R u70 Z342 70) 71),(R u71 (R u70 Z342 70) 71)⟩,Z1213,(R u70 Z1944 70),(R u126 Z2787 126)⟩,⟨⟨Z577,Z4054,Z577,Z577⟩,Z1409,Z2209,(R u121 Z2942 121)⟩,⟨⟨(R u81 (R u65 Z821 65) 81),(R Z4124 u48 48),(R u81 (R u65 Z821 65) 81),(R u81 (R u65 Z821 65) 81)⟩,Z1561,Z2393,Z3327⟩,⟨Z1002,Z1757,(R (R (R (R Z2616 u49 49) u52 52) u59 59) u179 179),Z3690⟩⟩⟩,⟨⟨⟨⟨(R u7 (R u1 Z101 1) 7),Z3866,(R u7 (R u1 Z101 1) 7),(R u7 (R u1 Z101 1) 7)⟩,(R u6 Z1073 6),(R (R (R Z1823 u44 44) u52 52) u164 164),Z2681⟩,⟨⟨Z463,Z4003,Z463,Z463⟩,(R Z1318 u122 122),(R u71 Z2003 71),Z2817⟩,⟨⟨(R u6 Z650 6),Z4076,(R u6 Z650 6),(R u6 Z650 6)⟩,(R Z1476 u125 125),Z2269,(R u61 (R u57 Z3117 57) 61)⟩,⟨⟨(R u81 Z876 81),Z4147,(R u81 Z876 81),(R u81 Z876 81)⟩,Z1586,Z2424,Z3417⟩⟩,⟨⟨⟨(R u6 Z262 6),Z3925,(R u6 Z262 6),(R u6 Z262 6)⟩,(R u7 Z1113 7),Z1842,Z2699⟩,⟨⟨Z496,Z4023,Z496,Z496⟩,Z1371,(R u121 Z2096 121),Z2847⟩,⟨⟨(R u7 Z691 7),Z4093,(R u7 Z691 7),(R u7 Z691 7)⟩,Z1509,Z2320,(R u128 Z3242 128)⟩,⟨(R u81 Z928 81),(R u1 Z1644 1),(R u121 Z2516 121),Z3498⟩⟩,⟨⟨⟨(R u71 Z301 71),Z3961,(R u71 Z301 71),(R u71 Z301 71)⟩,Z1163,Z1905,Z2754⟩,⟨⟨(R (R Z553 u44 44) u140 140),Z4041,(R (R Z553 u44 44) u140 140),(R (R Z553 u44 44) u140 140)⟩,Z1388,(R Z2164 u122 122),(R (R (R Z2884 u52 52) u64 64) u184 184)⟩,⟨⟨(R u71 Z732 71),Z4110,(R u71 Z732 71),(R u71 Z732 71)⟩,Z1535,Z2362,(R u128 (R u126 Z3304 126) 128)⟩,⟨(R (R Z977 u52 52) u148 148),Z1736,Z2579,Z3613⟩⟩,⟨⟨⟨(R u1 Z370 1),Z3987,(R u1 Z370 1),(R u1 Z370 1)⟩,(R u121 (R u81 Z1251 81) 121),(R u70 Z1951 70),Z2792⟩,⟨⟨Z587,Z4058,Z587,Z587⟩,Z1418,Z2219,(R u121 Z3026 121)⟩,⟨⟨(R u81 (R u65 Z830 65) 81),Z4128,(R u81 (R u65 Z830 65) 81),(R u81 (R u65 Z830 65) 81)⟩,Z1565,Z2401,Z3353⟩,⟨(R (R Z1027 u5 5) u17 17),Z1768,Z2626,Z3743⟩⟩⟩,⟨⟨⟨⟨Z163,Z3900,Z163,Z163⟩,(R u70 Z1086 70),Z1827,Z2685⟩,⟨⟨(R (R Z472 u66 66) u73 73),Z4007,(R (R Z472 u66 66) u73 73),(R (R Z472 u66 66) u73 73)⟩,Z1322,Z2017,Z2832⟩,⟨⟨(R u70 Z664 70),Z4080,(R u70 Z664 70),(R u70 Z664 70)⟩,(R Z1480 u125 125),Z2274,(R u61 (R u57 Z3124 57) 61)⟩,⟨⟨Z884,Z4152,Z884,Z884⟩,Z1595,Z2432,Z3441⟩⟩,⟨⟨⟨(R u70 Z272 70),Z3933,(R u70 Z272 70),(R u70 Z272 70)⟩,(R u7 Z1129 7),Z1849,Z2729⟩,⟨⟨Z519,Z4027,Z519,Z519⟩,Z1375,Z2135,Z2854⟩,⟨⟨(R u7 Z703 7),Z4097,(R u7 Z703 7),(R u7 Z703 7)⟩,Z1513,(R Z2327 u125 125),(R u128 Z3246 128)⟩,⟨(R u81 Z935 81),Z1698,(R u121 (R u81 Z2529 81) 121),Z3506⟩⟩,⟨⟨⟨(R u71 Z312 71),Z3969,(R u71 Z312 71),(R u71 Z312 71)⟩,Z1178,(R u6 Z1921 6),Z2765⟩,⟨⟨Z564,Z4045,Z564,Z564⟩,Z1393,(R Z2169 u122 122),(R u128 Z2890 128)⟩,⟨⟨Z751,(R Z4115 u48 48),Z751,Z751⟩,Z1539,(R u126 Z2367 126),(R u128 Z3315 128)⟩,⟨Z987,(R (R Z1744 u66 66) u97 97),(R Z2588 u122 122),Z3641⟩⟩,⟨⟨⟨Z424,Z3991,Z424,Z424⟩,Z1269,(R u7 Z1967 7),(R u126 Z2797 126)⟩,⟨⟨Z609,Z4063,Z609,Z609⟩,Z1426,Z2250,(R u121 Z3038 121)⟩,⟨⟨(R u81 (R u65 Z837 65) 81),Z4133,(R u81 (R u65 Z837 65) 81),(R u81 (R u65 Z837 65) 81)⟩,Z1571,Z2410,Z3375⟩,⟨(R u81 Z1037 81),Z1780,Z2641,Z3756⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u6 (R u1 Z36 1) 6),Z3817,(R u6 (R u1 Z36 1) 6),(R u6 (R u1 Z36 1) 6)⟩,(R u81 Z1048 81),(R (R Z1798 u67 67) u97 97),Z2646⟩,⟨⟨Z434,Z3996,Z434,Z434⟩,(R (R (R Z1293 u25 25) u58 58) u154 154),(R u71 Z1988 71),Z2809⟩,⟨⟨(R (R Z628 u69 69) u73 73),Z4068,(R (R Z628 u69 69) u73 73),(R (R Z628 u69 69) u73 73)⟩,(R u61 Z1444 61),Z2258,Z3052⟩,⟨⟨Z860,Z4139,Z860,Z860⟩,Z1578,Z2415,Z3384⟩⟩,⟨⟨⟨(R (R Z190 u66 66) u67 67),Z3911,(R (R Z190 u66 66) u67 67),(R (R Z190 u66 66) u67 67)⟩,(R u70 Z1097 70),Z1834,Z2690⟩,⟨⟨Z481,Z4014,Z481,Z481⟩,(R (R (R Z1348 u25 25) u59 59) u155 155),Z2042,Z2838⟩,⟨⟨(R u70 Z674 70),Z4085,(R u70 Z674 70),(R u70 Z674 70)⟩,Z1486,Z2306,(R u126 (R (R Z3209 u122 122) u125 125) 126)⟩,⟨⟨Z905,Z4158,Z905,Z905⟩,(R (R Z1613 u64 64) u160 160),(R u128 Z2469 128),Z3470⟩⟩,⟨⟨⟨(R u70 (R (R Z280 u66 66) u69 69) 70),Z3947,(R u70 (R (R Z280 u66 66) u69 69) 70),(R u70 (R (R Z280 u66 66) u69 69) 70)⟩,(R u71 Z1148 71),Z1880,Z2742⟩,⟨⟨Z528,Z4033,Z528,Z528⟩,Z1380,(R (R (R Z2143 u44 44) u58 58) u170 170),Z2862⟩,⟨⟨(R u71 Z720 71),Z4103,(R u71 Z720 71),(R u71 Z720 71)⟩,(R u126 Z1520 126),(R (R Z2353 u48 48) u62 62),(R u128 (R u126 Z3293 126) 128)⟩,⟨Z951,Z1707,(R (R (R (R Z2563 u49 49) u52 52) u58 58) u178 178),Z3545⟩⟩,⟨⟨⟨(R u7 (R u6 Z317 6) 7),Z3980,(R u7 (R u6 Z317 6) 7),(R u7 (R u6 Z317 6) 7)⟩,Z1196,(R u70 Z1938 70),(R u126 Z2784 126)⟩,⟨⟨Z574,Z4051,Z574,Z574⟩,Z1404,(R (R (R (R Z2194 u41 41) u44 44) u59 59) u171 171),(R u121 Z2936 121)⟩,⟨⟨Z786,Z4120,Z786,Z786⟩,Z1547,(R u126 Z2374 126),Z3321⟩,⟨Z999,Z1751,Z2594,Z3651⟩⟩⟩,⟨⟨⟨⟨(R u7 (R u1 Z89 1) 7),Z3825,(R u7 (R u1 Z89 1) 7),(R u7 (R u1 Z89 1) 7)⟩,(R u6 Z1063 6),Z1806,Z2677⟩,⟨⟨Z443,(R Z4000 u48 48),Z443,Z443⟩,Z1307,(R u71 Z1999 71),Z2813⟩,⟨⟨(R u6 Z644 6),Z4072,(R u6 Z644 6),(R u6 Z644 6)⟩,Z1460,Z2263,(R u128 Z3097 128)⟩,⟨⟨(R u81 Z872 81),(R Z4143 u48 48),(R u81 Z872 81),(R u81 Z872 81)⟩,Z1583,Z2420,Z3390⟩⟩,⟨⟨⟨(R u6 Z258 6),Z3919,(R u6 Z258 6),(R u6 Z258 6)⟩,(R u70 Z1103 70),Z1839,Z2695⟩,⟨⟨Z490,Z4018,Z490,Z490⟩,Z1366,Z2060,Z2844⟩,⟨⟨Z682,Z4090,Z682,Z682⟩,(R Z1505 u62 62),Z2313,(R u61 Z3227 61)⟩,⟨⟨(R Z921 u17 17),Z4164,(R Z921 u17 17),(R Z921 u17 17)⟩,(R u128 Z1629 128),(R u128 Z2478 128),Z3489⟩⟩,⟨⟨⟨(R u7 Z295 7),Z3955,(R u7 Z295 7),(R u7 Z295 7)⟩,(R u71 Z1155 71),(R (R Z1900 u69 69) u97 97),(R Z2751 u125 125)⟩,⟨⟨(R (R Z550 u44 44) u140 140),Z4038,(R (R Z550 u44 44) u140 140),(R (R Z550 u44 44) u140 140)⟩,Z1385,Z2150,(R (R (R Z2881 u52 52) u64 64) u184 184)⟩,⟨⟨(R u71 Z727 71),Z4107,(R u71 Z727 71),(R u71 Z727 71)⟩,(R u126 Z1526 126),Z2359,(R u128 (R u126 Z3301 126) 128)⟩,⟨(R (R Z973 u52 52) u148 148),Z1730,Z2570,Z3603⟩⟩,⟨⟨⟨(R u71 (R u70 Z343 70) 71),Z3984,(R u71 (R u70 Z343 70) 71),(R u71 (R u70 Z343 70) 71)⟩,Z1215,(R u70 Z1947 70),(R u126 Z2788 126)⟩,⟨⟨Z578,(R Z4055 u48 48),Z578,Z578⟩,Z1412,Z2214,(R u121 Z2943 121)⟩,⟨⟨(R u81 (R u65 Z824 65) 81),Z4125,(R u81 (R u65 Z824 65) 81),(R u81 (R u65 Z824 65) 81)⟩,Z1562,Z2394,Z3328⟩,⟨Z1003,Z1758,(R (R (R (R Z2618 u49 49) u52 52) u59 59) u179 179),Z3691⟩⟩⟩,⟨⟨⟨⟨Z141,Z3867,Z141,Z141⟩,(R u6 Z1074 6),(R (R (R Z1824 u44 44) u52 52) u164 164),Z2682⟩,⟨⟨Z466,Z4004,Z466,Z466⟩,(R Z1319 u122 122),(R u71 Z2004 71),Z2819⟩,⟨⟨(R u6 Z651 6),Z4077,(R u6 Z651 6),(R u6 Z651 6)⟩,(R Z1477 u125 125),Z2270,(R u61 (R u57 Z3118 57) 61)⟩,⟨⟨(R u81 Z878 81),Z4148,(R u81 Z878 81),(R u81 Z878 81)⟩,Z1587,Z2425,Z3422⟩⟩,⟨⟨⟨(R u6 Z263 6),Z3927,(R u6 Z263 6),(R u6 Z263 6)⟩,(R u7 Z1116 7),Z1846,Z2700⟩,⟨⟨Z506,(R Z4024 u48 48),Z506,Z506⟩,Z1372,(R u121 Z2102 121),Z2849⟩,⟨⟨(R u7 Z694 7),(R Z4094 u48 48),(R u7 Z694 7),(R u7 Z694 7)⟩,Z1510,(R Z2323 u125 125),(R u128 Z3243 128)⟩,⟨Z929,Z1693,(R u121 Z2519 121),Z3500⟩⟩,⟨⟨⟨(R u71 Z302 71),(R Z3963 u48 48),(R u71 Z302 71),(R u71 Z302 71)⟩,Z1170,(R u6 Z1909 6),Z2756⟩,⟨⟨Z554,Z4042,Z554,Z554⟩,Z1390,(R Z2166 u122 122),(R (R (R Z2885 u52 52) u64 64) u184 184)⟩,⟨⟨Z735,Z4112,Z735,Z735⟩,Z1536,(R u126 Z2363 126),(R u128 (R u126 Z3305 126) 128)⟩,⟨Z981,(R (R Z1741 u66 66) u97 97),Z2580,Z3632⟩⟩,⟨⟨⟨(R u1 Z373 1),Z3988,(R u1 Z373 1),(R u1 Z373 1)⟩,(R u121 Z1255 121),Z1952,(R u126 Z2793 126)⟩,⟨⟨Z590,Z4059,Z590,Z590⟩,Z1422,Z2220,(R u121 Z3027 121)⟩,⟨⟨(R u81 (R u65 Z832 65) 81),Z4129,(R u81 (R u65 Z832 65) 81),(R u81 (R u65 Z832 65) 81)⟩,Z1566,(R Z2404 u48 48),Z3357⟩,⟨Z1032,Z1769,Z2627,Z3746⟩⟩⟩,⟨⟨⟨⟨Z164,Z3903,Z164,Z164⟩,(R u70 Z1089 70),Z1828,Z2686⟩,⟨⟨Z474,Z4008,Z474,Z474⟩,(R (R (R Z1344 u25 25) u59 59) u155 155),Z2023,Z2833⟩,⟨⟨(R u70 Z667 70),Z4081,(R u70 Z667 70),(R u70 Z667 70)⟩,Z1481,Z2275,(R (R u61 Z3129 61) u62 62)⟩,⟨⟨Z886,Z4153,Z886,Z886⟩,Z1601,Z2433,Z3443⟩⟩,⟨⟨⟨(R u70 Z273 70),Z3937,(R u70 Z273 70),(R u70 Z273 70)⟩,(R u7 Z1130 7),Z1850,Z2730⟩,⟨⟨(R (R Z521 u67 67) u73 73),Z4028,(R (R Z521 u67 67) u73 73),(R (R Z521 u67 67) u73 73)⟩,Z1376,(R (R (R (R Z2138 u41 41) u44 44) u58 58) u170 170),Z2855⟩,⟨⟨(R u7 Z704 7),Z4098,(R u7 Z704 7),(R u7 Z704 7)⟩,(R u126 Z1514 126),(R Z2328 u125 125),(R u128 Z3247 128)⟩,⟨(R u81 Z937 81),Z1699,(R u121 (R u81 Z2532 81) 121),Z3517⟩⟩,⟨⟨⟨(R u71 Z313 71),Z3971,(R u71 Z313 71),(R u71 Z313 71)⟩,Z1181,(R u6 Z1923 6),Z2766⟩,⟨⟨Z565,Z4047,Z565,Z565⟩,Z1394,Z2170,(R u128 Z2896 128)⟩,⟨⟨(R Z761 u48 48),Z4116,(R Z761 u48 48),(R Z761 u48 48)⟩,Z1540,Z2368,Z3317⟩,⟨Z990,(R Z1745 u66 66),(R Z2589 u122 122),Z3642⟩⟩,⟨⟨⟨Z425,Z3992,Z425,Z425⟩,Z1283,(R u7 Z1968 7),Z2802⟩,⟨⟨Z610,Z4064,Z610,Z610⟩,Z1427,Z2251,(R u121 Z3039 121)⟩,⟨⟨(R u81 Z840 81),Z4134,(R u81 Z840 81),(R u81 Z840 81)⟩,Z1572,Z2411,Z3376⟩,⟨Z1039,Z1789,Z2642,Z3757⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u6 (R u1 Z40 1) 6),Z3818,(R u6 (R u1 Z40 1) 6),(R u6 (R u1 Z40 1) 6)⟩,(R Z1054 u69 69),Z1799,Z2674⟩,⟨⟨Z437,Z3997,Z437,Z437⟩,(R (R (R Z1294 u25 25) u58 58) u154 154),(R u71 Z1991 71),Z2810⟩,⟨⟨(R (R Z631 u69 69) u73 73),(R Z4069 u48 48),(R (R Z631 u69 69) u73 73),(R (R Z631 u69 69) u73 73)⟩,(R (R Z1449 u25 25) u157 157),Z2260,(R u128 Z3083 128)⟩,⟨⟨Z863,(R Z4140 u48 48),Z863,Z863⟩,Z1579,Z2416,Z3385⟩⟩,⟨⟨⟨(R u6 Z255 6),Z3913,(R u6 Z255 6),(R u6 Z255 6)⟩,(R u70 Z1099 70),Z1835,Z2692⟩,⟨⟨Z484,Z4015,Z484,Z484⟩,Z1354,Z2048,Z2839⟩,⟨⟨(R u70 Z676 70),Z4086,(R u70 Z676 70),(R u70 Z676 70)⟩,Z1487,Z2307,Z3211⟩,⟨⟨Z907,Z4159,Z907,Z907⟩,(R u128 Z1617 128),(R u128 Z2471 128),Z3472⟩⟩,⟨⟨⟨(R u7 Z285 7),Z3949,(R u7 Z285 7),(R u7 Z285 7)⟩,(R u71 Z1150 71),Z1881,(R Z2747 u125 125)⟩,⟨⟨Z529,Z4034,Z529,Z529⟩,Z1381,Z2145,Z2863⟩,⟨⟨(R u71 Z721 71),Z4104,(R u71 Z721 71),(R u71 Z721 71)⟩,(R u126 Z1522 126),Z2356,(R u128 (R u126 Z3294 126) 128)⟩,⟨Z952,Z1710,(R (R (R (R Z2565 u49 49) u52 52) u58 58) u178 178),Z3546⟩⟩,⟨⟨⟨(R u7 (R u6 Z318 6) 7),Z3981,(R u7 (R u6 Z318 6) 7),(R u7 (R u6 Z318 6) 7)⟩,Z1200,(R u70 Z1940 70),Z2785⟩,⟨⟨Z575,Z4052,Z575,Z575⟩,Z1406,(R (R (R Z2195 u44 44) u59 59) u171 171),(R u121 Z2937 121)⟩,⟨⟨Z789,Z4122,Z789,Z789⟩,Z1552,Z2377,Z3323⟩,⟨Z1000,Z1752,Z2613,Z3661⟩⟩⟩,⟨⟨⟨⟨(R u7 (R u1 Z99 1) 7),Z3854,(R u7 (R u1 Z99 1) 7),(R u7 (R u1 Z99 1) 7)⟩,(R u6 Z1069 6),Z1812,Z2679⟩,⟨⟨Z459,Z4001,Z459,Z459⟩,Z1312,(R u71 Z2000 71),Z2814⟩,⟨⟨(R u6 Z647 6),Z4073,(R u6 Z647 6),(R u6 Z647 6)⟩,Z1462,Z2264,(R Z3102 u122 122)⟩,⟨⟨(R u81 Z873 81),(R Z4144 u48 48),(R u81 Z873 81),(R u81 Z873 81)⟩,Z1584,Z2421,Z3413⟩⟩,⟨⟨⟨(R u6 Z259 6),Z3921,(R u6 Z259 6),(R u6 Z259 6)⟩,Z1105,Z1840,Z2697⟩,⟨⟨Z493,Z4019,Z493,Z493⟩,Z1369,Z2061,Z2845⟩,⟨⟨Z686,Z4091,Z686,Z686⟩,(R Z1506 u62 62),Z2315,Z3231⟩,⟨⟨(R u81 Z925 81),Z4166,(R u81 Z925 81),(R u81 Z925 81)⟩,(R u128 Z1633 128),(R u128 Z2481 128),Z3491⟩⟩,⟨⟨⟨(R u7 Z297 7),Z3957,(R u7 Z297 7),(R u7 Z297 7)⟩,(R u71 Z1156 71),(R (R Z1901 u69 69) u97 97),(R Z2752 u125 125)⟩,⟨⟨(R (R Z551 u44 44) u140 140),Z4039,(R (R Z551 u44 44) u140 140),(R (R Z551 u44 44) u140 140)⟩,Z1386,Z2158,(R (R Z2882 u52 52) u184 184)⟩,⟨⟨(R u71 Z729 71),Z4108,(R u71 Z729 71),(R u71 Z729 71)⟩,Z1528,Z2360,(R u128 (R u126 Z3302 126) 128)⟩,⟨(R (R Z975 u52 52) u148 148),Z1731,Z2573,Z3611⟩⟩,⟨⟨⟨(R u71 (R u70 Z344 70) 71),Z3985,(R u71 (R u70 Z344 70) 71),(R u71 (R u70 Z344 70) 71)⟩,(R u121 Z1246 121),(R u70 Z1949 70),(R u126 Z2790 126)⟩,⟨⟨Z579,Z4056,Z579,Z579⟩,Z1413,Z2217,(R u121 Z2944 121)⟩,⟨⟨(R u81 (R u65 Z826 65) 81),Z4126,(R u81 (R u65 Z826 65) 81),(R u81 (R u65 Z826 65) 81)⟩,Z1563,Z2395,Z3351⟩,⟨Z1004,Z1760,(R (R (R Z2619 u52 52) u59 59) u179 179),Z3692⟩⟩⟩,⟨⟨⟨⟨Z161,Z3868,Z161,Z161⟩,(R u6 Z1076 6),(R (R (R Z1825 u44 44) u52 52) u164 164),Z2683⟩,⟨⟨(R (R Z468 u66 66) u73 73),Z4005,(R (R Z468 u66 66) u73 73),(R (R Z468 u66 66) u73 73)⟩,(R Z1320 u122 122),Z2005,Z2823⟩,⟨⟨(R u6 Z653 6),Z4078,(R u6 Z653 6),(R u6 Z653 6)⟩,(R Z1478 u125 125),Z2272,(R u61 (R u57 Z3122 57) 61)⟩,⟨⟨(R u81 Z880 81),Z4149,(R u81 Z880 81),(R u81 Z880 81)⟩,Z1589,Z2427,Z3424⟩⟩,⟨⟨⟨(R u6 (R Z264 u5 5) 6),Z3929,(R u6 (R Z264 u5 5) 6),(R u6 (R Z264 u5 5) 6)⟩,(R u7 Z1120 7),Z1847,(R u61 Z2702 61)⟩,⟨⟨Z507,Z4025,Z507,Z507⟩,Z1373,(R (R Z2112 u73 73) u97 97),Z2850⟩,⟨⟨(R u7 Z695 7),Z4095,(R u7 Z695 7),(R u7 Z695 7)⟩,(R u126 Z1511 126),(R Z2325 u125 125),(R u128 Z3244 128)⟩,⟨Z931,Z1695,(R u121 (R u81 Z2523 81) 121),Z3501⟩⟩,⟨⟨⟨(R u71 Z303 71),Z3965,(R u71 Z303 71),(R u71 Z303 71)⟩,Z1172,(R u6 Z1918 6),Z2757⟩,⟨⟨Z556,Z4043,Z556,Z556⟩,Z1391,(R Z2167 u122 122),(R u128 Z2887 128)⟩,⟨⟨Z739,Z4113,Z739,Z739⟩,Z1537,(R u126 Z2365 126),(R u128 (R u126 Z3306 126) 128)⟩,⟨Z985,(R (R Z1742 u66 66) u97 97),Z2583,Z3633⟩⟩,⟨⟨⟨(R (R (R Z391 u25 25) u41 41) u137 137),Z3989,(R (R (R Z391 u25 25) u41 41) u137 137),(R (R (R Z391 u25 25) u41 41) u137 137)⟩,(R u121 (R u81 Z1257 81) 121),Z1958,(R u126 Z2794 126)⟩,⟨⟨Z599,Z4060,Z599,Z599⟩,Z1423,Z2221,(R u121 Z3036 121)⟩,⟨⟨(R u81 (R u65 Z834 65) 81),Z4131,(R u81 (R u65 Z834 65) 81),(R u81 (R u65 Z834 65) 81)⟩,Z1567,(R Z2406 u48 48),Z3372⟩,⟨Z1034,Z1777,Z2629,Z3749⟩⟩⟩,⟨⟨⟨⟨Z187,Z3905,Z187,Z187⟩,(R u70 Z1091 70),Z1829,Z2687⟩,⟨⟨Z477,Z4009,Z477,Z477⟩,(R (R (R Z1345 u25 25) u59 59) u155 155),(R Z2033 u48 48),Z2835⟩,⟨⟨(R u70 Z668 70),(R Z4082 u48 48),(R u70 Z668 70),(R u70 Z668 70)⟩,Z1482,Z2276,(R u128 (R u126 Z3198 126) 128)⟩,⟨⟨Z889,Z4154,Z889,Z889⟩,(R (R Z1609 u64 64) u160 160),Z2434,Z3445⟩⟩,⟨⟨⟨(R u70 Z277 70),Z3940,(R u70 Z277 70),(R u70 Z277 70)⟩,(R u71 Z1139 71),Z1851,Z2732⟩,⟨⟨(R (R Z522 u67 67) u73 73),Z4029,(R (R Z522 u67 67) u73 73),(R (R Z522 u67 67) u73 73)⟩,Z1377,(R (R (R (R Z2140 u41 41) u44 44) u58 58) u170 170),Z2856⟩,⟨⟨(R u7 Z706 7),Z4099,(R u7 Z706 7),(R u7 Z706 7)⟩,(R u126 Z1516 126),Z2329,(R Z3263 u125 125)⟩,⟨(R u81 Z939 81),Z1701,Z2541,Z3521⟩⟩,⟨⟨⟨(R u71 (R (R Z314 u67 67) u69 69) 71),Z3973,(R u71 (R (R Z314 u67 67) u69 69) 71),(R u71 (R (R Z314 u67 67) u69 69) 71)⟩,Z1184,(R u6 Z1924 6),(R Z2777 u62 62)⟩,⟨⟨Z567,Z4048,Z567,Z567⟩,Z1395,Z2188,(R u128 Z2899 128)⟩,⟨⟨Z769,Z4117,Z769,Z769⟩,Z1541,(R u126 Z2369 126),Z3318⟩,⟨Z992,Z1746,(R Z2591 u122 122),Z3644⟩⟩,⟨⟨⟨Z428,Z3993,Z428,Z428⟩,Z1286,(R u7 Z1976 7),Z2806⟩,⟨⟨Z616,Z4065,Z616,Z616⟩,Z1428,Z2253,(R u121 Z3040 121)⟩,⟨⟨Z845,Z4135,Z845,Z845⟩,Z1573,Z2412,Z3378⟩,⟨(R u81 Z1041 81),(R (R Z1794 u67 67) u97 97),Z2643,Z3810⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p2132160 ok2132160)
