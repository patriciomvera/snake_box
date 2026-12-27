import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H3_R1_H4_R1_H4_R1_H4_R1_H2_R1_H2_R1_H1_R1_H3_R1_H2_R1_H1_R1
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
private def s2438095 : Store4 := (node (node (node (node (node (node (lf 286727) (lf 7315677227) (lf 286727) (lf 286727)) (node (lf 8412526040113556504708) (lf 1105944) (lf 8412526040113556504708) (lf 8412526040113556504708)) (lf 68723839311901) (lf 8265082710607389065360)) (node (node (lf 1695889) (lf 62129856946257) (lf 1695889) (lf 1695889)) (node (lf 3959791659) (lf 13422362648) (lf 3959791659) (lf 3959791659)) (lf 141300197744829) (lf 5973286937)) (node (node (lf 118209782210711) (lf 3162371) (lf 118209782210711) (lf 118209782210711)) (node (lf 62126769446953) (lf 116561655005256) (lf 62126769446953) (lf 62126769446953)) (lf 1630279) (lf 6376087583)) (node (node (lf 6375596059) (lf 3162431) (lf 6375596059) (lf 6375596059)) (lf 104465954168982) (lf 113263389532354) (lf 129757943210148))) (node (node (node (lf 1220741) (lf 7315693645) (lf 1220741) (lf 1220741)) (node (lf 100616656707747) (lf 14362402902) (lf 100616656707747) (lf 100616656707747)) (lf 139101174472877) (lf 51132995625029)) (node (node (lf 1712273) (lf 132507057856689) (lf 1712273) (lf 1712273)) (node (lf 7315234859) (lf 119858042454056) (lf 7315234859) (lf 7315234859)) (lf 7121298999747529801888) (lf 52232909905947)) (node (node (lf 1269787) (lf 3244301) (lf 1269787) (lf 1269787)) (node (lf 8855301943827497320592) (lf 15034138710) (lf 8855301943827497320592) (lf 8855301943827497320592)) (lf 127007486189767) (lf 123710025212113)) (node (node (lf 1318945) (lf 3162443) (lf 1318945) (lf 1318945)) (lf 35737953542169) (lf 14027432139) (lf 131407277777095))) (node (node (node (lf 9740205152083120300038) (lf 139104396091565) (lf 9740205152083120300038) (lf 9740205152083120300038)) (node (lf 22542605918217) (lf 11275477032) (lf 22542605918217) (lf 22542605918217)) (lf 4362592311) (lf 120960776315028)) (node (node (lf 46730922074131) (lf 2072795) (lf 46730922074131) (lf 46730922074131)) (node (lf 15906218149) (lf 131953475846196) (lf 15906218149) (lf 15906218149)) (lf 13624713411) (lf 51133398294557)) (node (node (lf 981871590655615122) (lf 3277079) (lf 981871590655615122) (lf 981871590655615122)) (node (lf 33538930286629) (lf 138553766936676) (lf 33538930286629) (lf 33538930286629)) (lf 3246987285079943315464) (lf 9445746397716005191888)) (node (node (lf 2886000675) (lf 3244383) (lf 2886000675) (lf 2886000675)) (lf 105565532881064) (lf 6375989323) (lf 62129454243881))) (node (node (node (lf 1417373) (lf 7584210991) (lf 1417373) (lf 1417373)) (node (lf 97318121824393) (lf 14630920282) (lf 97318121824393) (lf 97318121824393)) (lf 105015911309487) (lf 119311441649815)) (node (node (lf 954862087519248516) (lf 16980353213) (lf 954862087519248516) (lf 954862087519248516)) (node (lf 12819243183) (lf 117660227125306) (lf 12819243183) (lf 12819243183)) (lf 11953940565911115702338) (lf 123709890928845)) (node (node (lf 12684861595) (lf 3227943) (lf 12684861595) (lf 12684861595)) (lf 846777897163456660) (lf 8560262142083443769540) (lf 59930162520133)) (node (node (lf 10773132750418941878306) (lf 12214902838) (lf 10773132750418941878306) (lf 10773132750418941878306)) (lf 12819325083) (lf 1712209) (lf 132506789404873)))) (node (node (node (node (lf 1161964990027153414) (lf 6644391979) (lf 1161964990027153414) (lf 1161964990027153414)) (node (lf 30239321546787) (lf 12080701492) (lf 30239321546787) (lf 30239321546787)) (lf 95509714830349899919622172) (lf 5839167571)) (node (node (lf 1433759) (lf 508967238281003056) (lf 1433759) (lf 1433759)) (node (lf 96218878664867) (lf 1835032) (lf 96218878664867) (lf 96218878664867)) (lf 106115691323553) (lf 123709622493385)) (node (node (lf 963870386419851398) (lf 3227907) (lf 963870386419851398) (lf 963870386419851398)) (node (lf 91882494649641645356941328) (lf 125357748158536) (lf 91882494649641645356941328) (lf 91882494649641645356941328)) (lf 56630151028807) (lf 123710025195735)) (node (node (lf 3468267126628559306774) (lf 3309887) (lf 3468267126628559306774) (lf 3468267126628559306774)) (lf 1515577) (lf 1679437) (lf 1892455))) (node (node (node (lf 73735) (lf 68727060930661) (lf 73735) (lf 73735)) (node (lf 127005875314855) (lf 1835143) (lf 127005875314855) (lf 127005875314855)) (lf 7084401006900703232156) (lf 51132995510293)) (node (node (lf 3422724115) (lf 141303419314353) (lf 3422724115) (lf 3422724115)) (node (lf 4094009381) (lf 131952670539816) (lf 4094009381) (lf 4094009381)) (lf 9445602264933327044768) (lf 414381199000682522)) (node (node (lf 10404224882845128286226) (lf 3162383) (lf 10404224882845128286226) (lf 10404224882845128286226)) (node (lf 3557187619) (lf 138552827412566) (lf 3557187619) (lf 3557187619)) (lf 127008023044291) (lf 123710025179297)) (node (node (lf 10625612834976808796176) (lf 3342667) (lf 10625612834976808796176) (lf 10625612834976808796176)) (lf 3825639449) (lf 14027432133) (lf 130857454854342))) (node (node (node (lf 368657) (lf 1135039063399366828) (lf 368657) (lf 368657)) (node (lf 57727649128457) (lf 12215001142) (lf 57727649128457) (lf 57727649128457)) (lf 34638576148511) (lf 1761367)) (node (node (lf 46731190542357) (lf 2072701) (lf 46731190542357) (lf 46731190542357)) (node (lf 3288719403) (lf 109963377180726) (lf 3288719403) (lf 3288719403)) (lf 46734143692867) (lf 68725718556701)) (node (node (lf 2214830107) (lf 3277083) (lf 2214830107) (lf 2214830107)) (lf 252230719546621972) (lf 3837319128084159954952) (lf 9445746397715736690848)) (node (node (lf 11208532131) (lf 3178861) (lf 11208532131) (lf 11208532131)) (lf 34638710399003) (lf 7449862223) (lf 7584161893))) (node (node (node (lf 253969) (lf 909391) (lf 253969) (lf 253969)) (node (lf 97318121808009) (lf 15302008932) (lf 97318121808009) (lf 97318121808009)) (lf 864796144299262110) (lf 118761685827734)) (node (node (lf 47830433718291) (lf 901182) (lf 47830433718291) (lf 47830433718291)) (node (lf 16040452267) (lf 126456320278586) (lf 16040452267) (lf 16040452267)) (lf 117111747289283) (lf 139103322218653)) (node (node (lf 14832378013) (lf 3244331) (lf 14832378013) (lf 14832378013)) (lf 30239992635415) (lf 8560262142083443769480) (lf 57731139018789)) (node (node (lf 95119098552483) (lf 14228168788) (lf 95119098552483) (lf 95119098552483)) (lf 35738222026797) (lf 12396716465226540220432) (lf 132506789388457)))) (node (node (node (node (lf 1204359) (lf 59380205174826) (lf 1204359) (lf 1204359)) (node (lf 56628540153895) (lf 12483354682) (lf 56628540153895) (lf 56628540153895)) (lf 106115557187741) (lf 6107619411)) (node (node (lf 1187857) (lf 141303419363565) (lf 1187857) (lf 1187857)) (node (lf 95669055742114) (lf 16912449560) (lf 95669055742114) (lf 95669055742114)) (lf 106115557171361) (lf 123159866671304)) (node (node (lf 18143619768329) (lf 3318163) (lf 18143619768329) (lf 18143619768329)) (node (lf 132503030849705) (lf 117661971955796) (lf 132503030849705) (lf 132503030849705)) (lf 98530627489893313900199942) (lf 123710025162911)) (node (node (lf 14966595743) (lf 3227973) (lf 14966595743) (lf 14966595743)) (lf 3825655861) (lf 7315497035) (lf 61029808365607))) (node (node (node (lf 1122439) (lf 68727060930605) (lf 1122439) (lf 1122439)) (node (lf 127005875364007) (lf 15436144742) (lf 127005875364007) (lf 127005875364007)) (lf 9298010295745849426076) (lf 414377900465750036)) (node (node (lf 5570224147) (lf 8892402629997261095088) (lf 5570224147) (lf 5570224147)) (node (lf 11879686315) (lf 105565196386356) (lf 11879686315) (lf 11879686315)) (lf 5033730115) (lf 14832853147)) (node (node (lf 87421711769747) (lf 3293455) (lf 87421711769747) (lf 87421711769747)) (node (lf 3691405331) (lf 131956025983066) (lf 3691405331) (lf 3691405331)) (lf 8486466157489704943750) (lf 123709890961617)) (node (node (lf 123708011454621) (lf 3342673) (lf 123708011454621) (lf 123708011454621)) (lf 3825541145) (lf 15906480325) (lf 1071984270166769830))) (node (node (node (lf 630829) (lf 1957999) (lf 630829) (lf 630829)) (node (lf 3837174991453258285064) (lf 12886089792) (lf 3837174991453258285064) (lf 3837174991453258285064)) (lf 4228309039) (lf 47834326425623)) (node (node (lf 10182981046451145187346) (lf 8389361724) (lf 10182981046451145187346) (lf 10182981046451145187346)) (node (lf 3154468903) (lf 15033876534) (lf 3154468903) (lf 3154468903)) (lf 55531042021443) (lf 12839492372788570325020)) (node (node (lf 2214830101) (lf 3277089) (lf 2214830101) (lf 2214830101)) (lf 103916265447573) (lf 128107132035271) (lf 6778806339)) (node (node (lf 1351717) (lf 3219847) (lf 1351717) (lf 1351717)) (lf 32439015923739) (lf 16040730831) (lf 57731139051561))) (node (node (node (lf 385031) (lf 132507192058063) (lf 385031) (lf 385031)) (node (lf 128104984289417) (lf 16107315312) (lf 128104984289417) (lf 128104984289417)) (lf 35738356162593) (lf 48934106603593)) (node (node (lf 47832446984211) (lf 141304224686305) (lf 47832446984211) (lf 47832446984211)) (node (lf 8781505959783715651750) (lf 116561118134336) (lf 8781505959783715651750) (lf 8781505959783715651750)) (lf 125907840344261) (lf 9298167940976811278492)) (node (node (lf 8117414157133615939732) (lf 3244337) (lf 8117414157133615939732) (lf 8117414157133615939732)) (lf 252231819058266134) (lf 6107537483) (lf 468429893160960036)) (node (node (lf 125905692565667) (lf 15301910628) (lf 125905692565667) (lf 125905692565667)) (lf 33539064504349) (lf 132505178595533) (lf 1080992019110461608)))) (node (node (node (node (lf 1597587) (lf 8389533805) (lf 1597587) (lf 1597587)) (node (lf 88858040197222780681601030) (lf 13422878792) (lf 88858040197222780681601030) (lf 88858040197222780681601030)) (lf 139100906021045) (lf 6107586579)) (node (node (lf 663569) (lf 132507192074449) (lf 663569) (lf 663569)) (node (lf 1417261) (lf 105564391079976) (lf 1417261) (lf 1417261)) (lf 141300197728417) (lf 52233044189211)) (node (node (lf 3246879176145877778452) (lf 3211529) (lf 3246879176145877778452) (lf 3246879176145877778452)) (node (lf 132504104607917) (lf 126458065109076) (lf 132504104607917) (lf 132504104607917)) (lf 113812943986883) (lf 1008928926708973726)) (node (node (lf 12819095703) (lf 3162439) (lf 12819095703) (lf 12819095703)) (lf 31339772715033) (lf 6241755205) (lf 495453140528414758))) (node (node (node (lf 1122313) (lf 139104396091621) (lf 1122313) (lf 1122313)) (node (lf 8486322024707362447494) (lf 16912539772) (lf 8486322024707362447494) (lf 8486322024707362447494)) (lf 35738356244511) (lf 119311307415701)) (node (node (lf 10403111059) (lf 811091) (lf 10403111059) (lf 10403111059)) (node (lf 11879686309) (lf 119858847760436) (lf 11879686309) (lf 11879686309)) (lf 5570617411) (lf 999920078253801626)) (node (node (lf 120407060603027) (lf 3227925) (lf 120407060603027) (lf 120407060603027)) (node (lf 1482805) (lf 16107962480) (lf 1482805) (lf 1482805)) (lf 48933703852103) (lf 123709890896033)) (node (node (lf 2617548835) (lf 3277149) (lf 2617548835) (lf 2617548835)) (lf 106115288703145) (lf 5436465223) (lf 7047274597))) (node (node (node (lf 1679505) (lf 7584211047) (lf 1679505) (lf 1679505)) (node (lf 101716168335525) (lf 14228267092) (lf 101716168335525) (lf 101716168335525)) (lf 106115691405487) (lf 396364601467912214)) (node (node (lf 117110136283283) (lf 17249050845) (lf 117110136283283) (lf 117110136283283)) (node (lf 7449468967) (lf 138550679928886) (lf 7449468967) (lf 7449468967)) (lf 55531042086981) (lf 123709890977949)) (node (node (lf 6241361941) (lf 3227941) (lf 6241361941) (lf 6241361941)) (lf 103366442524836) (lf 128107132035269) (lf 6913024035)) (node (node (lf 29140078370853) (lf 1187973) (lf 29140078370853) (lf 29140078370853)) (lf 270248416591036442) (lf 14966972615) (lf 7047028777))) (node (node (node (lf 647215) (lf 131957436039342) (lf 647215) (lf 647215)) (node (lf 8560118005452542083208) (lf 12080021528) (lf 8560118005452542083208) (lf 8560118005452542083208)) (lf 292768064398032928) (lf 5973401625)) (node (node (lf 84023517546408279781031942) (lf 141304157569248) (lf 84023517546408279781031942) (lf 84023517546408279781031942)) (node (lf 62126769446959) (lf 125357211287616) (lf 62126769446959) (lf 62126769446959)) (lf 8412634141899923931268) (lf 52232909938767)) (node (node (lf 4228128799) (lf 3309875) (lf 4228128799) (lf 4228128799)) (lf 105015777091735) (lf 113813212455107) (lf 130307766132901)) (node (node (lf 125906229469349) (lf 1187847) (lf 125906229469349) (lf 125906229469349)) (lf 35738221977645) (lf 123709085556937) (lf 7449976931))))) (node (node (node (node (node (lf 286739) (lf 7449894987) (lf 286739) (lf 286739)) (node (lf 8412526040113757855876) (lf 11274616839) (lf 8412526040113757855876) (lf 8412526040113757855876)) (lf 68723570810925) (lf 8855378520966094717072)) (node (node (lf 1302663) (lf 62129856946225) (lf 1302663) (lf 1302663)) (node (lf 3959808043) (lf 14227767320) (lf 3959808043) (lf 3959808043)) (lf 106115691389105) (lf 123709622509781)) (node (node (lf 819742003734659206) (lf 3187075) (lf 819742003734659206) (lf 819742003734659206)) (node (lf 91880723694654925561987088) (lf 117661166649416) (lf 91880723694654925561987088) (lf 91880723694654925561987088)) (lf 47833655337027) (lf 6376054863)) (node (node (lf 4228112407) (lf 3211583) (lf 4228112407) (lf 4228112407)) (lf 101167352037526) (lf 119860593524939) (lf 1062977070777794724))) (node (node (node (lf 1351813) (lf 7315693613) (lf 1351813) (lf 1351813)) (node (lf 127004935774371) (lf 14630469639) (lf 127004935774371) (lf 127004935774371)) (lf 139101174472861) (lf 51132995624981)) (node (node (lf 1204243) (lf 141303419347153) (lf 1204243) (lf 1204243)) (node (lf 3288703013) (lf 15033761832) (lf 3288703013) (lf 3288703013)) (lf 9445602264933595545776) (lf 423388948615282762)) (node (node (lf 50031738724379) (lf 3260685) (lf 50031738724379) (lf 50031738724379)) (node (lf 8855301943827497287824) (lf 125358687682646) (lf 8855301943827497287824) (lf 8855301943827497287824)) (lf 127008023060679) (lf 141302345490653)) (node (node (lf 35736342749209) (lf 3195211) (lf 35736342749209) (lf 35736342749209)) (lf 4362543157) (lf 13758980293) (lf 131407277777063))) (node (node (node (lf 756683911430455428) (lf 139104127590605) (lf 756683911430455428) (lf 756683911430455428)) (node (lf 26940786663433) (lf 12080021521) (lf 26940786663433) (lf 26940786663433)) (lf 4362592303) (lf 118761551593620)) (node (node (lf 46731190509587) (lf 2072763) (lf 46731190509587) (lf 46731190509587)) (node (lf 15906349229) (lf 138550545711156) (lf 15906349229) (lf 15906349229)) (lf 13624729795) (lf 68725718605901)) (node (node (lf 981886983952629915) (lf 3162395) (lf 981886983952629915) (lf 981886983952629915)) (node (lf 33538661720085) (lf 131956831289446) (lf 33538661720085) (lf 33538661720085)) (lf 3837283095438648967176) (lf 8302034753247350751392)) (node (node (lf 3422871587) (lf 3277151) (lf 3422871587) (lf 3422871587)) (lf 1531963) (lf 7449731147) (lf 7047274569))) (node (node (node (lf 1679517) (lf 909415) (lf 1679517) (lf 1679517)) (node (lf 128104984289447) (lf 1835025) (lf 128104984289447) (lf 128104984289447)) (lf 105015911309471) (lf 122609976533143)) (node (node (lf 1237015) (lf 1153060608667254972) (lf 1237015) (lf 1237015)) (node (lf 16040468655) (lf 119859250413626) (lf 16040468655) (lf 16040468655)) (lf 112713432342723) (lf 139103322218709)) (node (node (lf 14832345243) (lf 3309863) (lf 14832345243) (lf 14832345243)) (lf 1499191) (lf 7969930299079227113608) (lf 59930162520101)) (node (node (lf 10773348923201055662114) (lf 12483338298) (lf 10773348923201055662114) (lf 10773348923201055662114)) (lf 855787295844155546) (lf 62127843434569) (lf 132506789404841)))) (node (node (node (node (lf 1204357) (lf 60480388087882) (lf 1204357) (lf 1204357)) (node (lf 56627600613411) (lf 12214255623) (lf 56627600613411) (lf 56627600613411)) (lf 95509714816837451367415836) (lf 6107603027)) (node (node (lf 1695903) (lf 508967238280806448) (lf 1695903) (lf 1695903)) (node (lf 102816082665643) (lf 15301640216) (lf 102816082665643) (lf 102816082665643)) (lf 141300197744817) (lf 123159866687700)) (node (node (lf 18143619768341) (lf 3252619) (lf 18143619768341) (lf 18143619768341)) (node (lf 106114751783085) (lf 126457259802696) (lf 106114751783085) (lf 106114751783085)) (lf 56630687899719) (lf 123710025195727)) (node (node (lf 10805829787) (lf 3350935) (lf 10805829787) (lf 10805829787)) (lf 35737953558581) (lf 5436448843) (lf 57731273482279))) (node (node (node (lf 188423) (lf 62129722662989) (lf 188423) (lf 188423)) (node (lf 100617059360931) (lf 15301640199) (lf 100617059360931) (lf 100617059360931)) (lf 9298023808194401697964) (lf 414379549934633028)) (node (node (lf 5570207763) (lf 132506789224625) (lf 5570207763) (lf 5570207763)) (node (lf 7315234853) (lf 138549740404776) (lf 7315234853) (lf 7315234853)) (lf 9445602263833815416992) (lf 423388398255423514)) (node (node (lf 10404368998033204142098) (lf 3211535) (lf 10404368998033204142098) (lf 10404368998033204142098)) (node (lf 3557187603) (lf 15034171482) (lf 3557187603) (lf 3557187603)) (lf 127008023109831) (lf 141302345490641)) (node (node (lf 106113677910173) (lf 3178833) (lf 106113677910173) (lf 106113677910173)) (lf 35737953443865) (lf 14832771277) (lf 130857454854310))) (node (node (node (lf 630801) (lf 1080994217999302828) (lf 630801) (lf 630801)) (node (lf 2066251531580122365960) (lf 12482723857) (lf 2066251531580122365960) (lf 2066251531580122365960)) (lf 4228341815) (lf 52232775721031)) (node (node (lf 46732801155093) (lf 68726792364093) (lf 46732801155093) (lf 46732801155093)) (node (lf 3288719399) (lf 116560447045686) (lf 3288719399) (lf 3288719399)) (lf 55530236715075) (lf 12839352759550854397980)) (node (node (lf 1946378261) (lf 3178785) (lf 1946378261) (lf 1946378261)) (lf 270245118056103956) (lf 114912455614661) (lf 9445746396616225063072)) (node (node (lf 11476967587) (lf 3285391) (lf 11476967587) (lf 11476967587)) (lf 33539064487979) (lf 14027448523) (lf 62129454227497))) (node (node (node (lf 385041) (lf 909359) (lf 385041) (lf 385041)) (node (lf 128104984289445) (lf 15435874321) (lf 128104984289445) (lf 128104984289445)) (lf 860289795624386718) (lf 999917878962077846)) (node (node (lf 30238650343447) (lf 770110) (lf 30238650343447) (lf 30238650343447)) (node (lf 12819226791) (lf 131953878499386) (lf 12819226791) (lf 12819226791)) (lf 125907840311491) (lf 139103053717709)) (node (node (lf 12684861589) (lf 3309867) (lf 12684861589) (lf 12684861589)) (lf 34638307581975) (lf 8560262142083443753096) (lf 59930162274341)) (node (node (lf 99517145063587) (lf 14362386518) (lf 99517145063587) (lf 99517145063587)) (lf 35738222026781) (lf 12396716465226540187664) (lf 128108474212521)))) (node (node (node (node (lf 1335431) (lf 60479716802602) (lf 1335431) (lf 1335431)) (node (lf 56628003266595) (lf 12885426183) (lf 56628003266595) (lf 56628003266595)) (lf 139101174472891) (lf 5839151171)) (node (node (lf 139273) (lf 132507192107217) (lf 139273) (lf 139273)) (node (lf 102266259734699) (lf 98967321215016) (lf 102266259734699) (lf 102266259734699)) (lf 141300197728441) (lf 1794139)) (node (node (lf 18143619751945) (lf 3326211) (lf 18143619751945) (lf 18143619751945)) (node (lf 132504104607919) (lf 119860995244116) (lf 132504104607919) (lf 132504104607919)) (lf 98531217785703672605851654) (lf 122610245099727)) (node (node (lf 10671579287) (lf 3260741) (lf 10671579287) (lf 10671579287)) (lf 35737953558569) (lf 5436448837) (lf 56631493189671))) (node (node (node (lf 1237127) (lf 68726792429645) (lf 1237127) (lf 1237127)) (node (lf 6715398561535624495238) (lf 16107044871) (lf 6715398561535624495238) (lf 6715398561535624495238)) (lf 9298023808193998979228) (lf 414379549934518292)) (node (node (lf 3025491222364862709779) (lf 9445818464107209818288) (lf 3025491222364862709779) (lf 3025491222364862709779)) (node (lf 11611234469) (lf 109963242962996) (lf 11611234469) (lf 11611234469)) (lf 5570601027) (lf 14967070923)) (node (node (lf 102815008792731) (lf 3326223) (lf 102815008792731) (lf 102815008792731)) (node (lf 3959840803) (lf 138553095848026) (lf 3959840803) (lf 3959840803)) (lf 1646665) (lf 141302345474265)) (node (node (lf 864779649745649808) (lf 3342675) (lf 864779649745649808) (lf 864779649745649808)) (lf 106115288719541) (lf 15906611405) (lf 130857387475110))) (node (node (node (lf 1207006484530167824) (lf 7584211047) (lf 1207006484530167824) (lf 1207006484530167824)) (node (lf 3837174995301750325256) (lf 13422362641) (lf 3837174995301750325256) (lf 3837174995301750325256)) (lf 4228309023) (lf 52232641372183)) (node (node (lf 10182981059645553156114) (lf 68726725247036) (lf 10182981059645553156114) (lf 10182981059645553156114)) (node (lf 4228243499) (lf 125356540198966) (lf 4228243499) (lf 4228243499)) (lf 46734412161093) (lf 123709890978005)) (node (node (lf 4093911069) (lf 3326241) (lf 4093911069) (lf 4093911069)) (lf 101716973625493) (lf 114912455614601) (lf 6778806307)) (node (node (lf 29139809902627) (lf 1089543) (lf 29139809902627) (lf 29139809902627)) (lf 279256166205636650) (lf 13893198023) (lf 7584161865))) (node (node (node (lf 647175) (lf 132507192058031) (lf 647175) (lf 647175)) (node (lf 6789194545579406164104) (lf 16912449553) (lf 6789194545579406164104) (lf 6789194545579406164104)) (lf 35738221944865) (lf 5973401685)) (node (node (lf 47832447049751) (lf 141304224686273) (lf 47832447049751) (lf 47832447049751)) (node (lf 1450033) (lf 117660629778496) (lf 1450033) (lf 1450033)) (lf 125908377215173) (lf 9298154428528259072156)) (node (node (lf 1302559) (lf 3309873) (lf 1302559) (lf 1302559)) (lf 279253966913847318) (lf 6107553867) (lf 486444291670442020)) (node (node (lf 125906229436579) (lf 15436128358) (lf 125906229436579) (lf 125906229436579)) (lf 68723570860085) (lf 123709085573321) (lf 1049465172316979368)))) (node (node (node (node (lf 1597603) (lf 7584194637) (lf 1597603) (lf 1597603)) (node (lf 88859811084653856798556166) (lf 14227767303) (lf 88859811084653856798556166) (lf 88859811084653856798556166)) (lf 106115557138605) (lf 102157552558725185994768402)) (node (node (lf 1187977) (lf 141303419363505) (lf 1187977) (lf 1187977)) (node (lf 3288703019) (lf 109962437656616) (lf 3288703019) (lf 3288703019)) (lf 106115288670369) (lf 51133398278219)) (node (node (lf 3246879172297385738248) (lf 3227913) (lf 3246879172297385738248) (lf 3246879172297385738248)) (node (lf 132504104607913) (lf 131955623329876) (lf 132504104607913) (lf 132504104607913)) (lf 118210990497987) (lf 1008928926708908190)) (node (node (lf 14966579351) (lf 3211591) (lf 14966579351) (lf 14966579351)) (lf 3825655849) (lf 7315497029) (lf 468430992672604198))) (node (node (node (lf 40134926082057) (lf 132507057823949) (lf 40134926082057) (lf 40134926082057)) (node (lf 8486322024707295297670) (lf 196625) (lf 8486322024707295297670) (lf 8486322024707295297670)) (lf 4362592315) (lf 121510330671253)) (node (node (lf 84672462880915) (lf 811059) (lf 84672462880915) (lf 84672462880915)) (node (lf 12685025453) (lf 15033860148) (lf 12685025453) (lf 12685025453)) (lf 6644359235) (lf 1810525)) (node (node (lf 102815008776339) (lf 3277077) (lf 102815008776339) (lf 102815008776339)) (node (lf 33538661834789) (lf 16913268860) (lf 33538661834789) (lf 33538661834789)) (lf 44535120453641) (lf 141302345441489)) (node (node (lf 2885984291) (lf 3342685) (lf 2885984291) (lf 2885984291)) (lf 105565532897460) (lf 6376005711) (lf 57731273498697))) (node (node (node (lf 1286277) (lf 62129856897103) (lf 1286277) (lf 1286277)) (node (lf 92919941079177) (lf 14362001425) (lf 92919941079177) (lf 92919941079177)) (lf 106115691405471) (lf 423386749323493398)) (node (node (lf 117110136348821) (lf 17249050813) (lf 117110136348821) (lf 117110136348821)) (node (lf 7449600047) (lf 105565599039546) (lf 7449600047) (lf 7449600047)) (lf 11953868503918762827842) (lf 121510733455565)) (node (node (lf 6241624093) (lf 3309861) (lf 6241624093) (lf 6241624093)) (lf 103366442524820) (lf 128107668906181) (lf 811075)) (node (node (lf 55528357437477) (lf 1089560) (lf 55528357437477) (lf 55528357437477)) (lf 279255615845777434) (lf 16040714439) (lf 132506789404901))) (node (node (node (lf 9961593105864873607174) (lf 131407076245678) (lf 9961593105864873607174) (lf 9961593105864873607174)) (node (lf 8560118009301034123400) (lf 12214255640) (lf 8560118009301034123400) (lf 8560118009301034123400)) (lf 292766964886405152) (lf 5973385289)) (node (node (lf 100615985488019) (lf 141304157569216) (lf 100615985488019) (lf 100615985488019)) (node (lf 35737416605737) (lf 126456722931776) (lf 35737416605737) (lf 35737416605737)) (lf 8412670170696942895236) (lf 6376087639)) (node (node (lf 6375612447) (lf 3178813) (lf 6375612447) (lf 6375612447)) (lf 101717107859607) (lf 120410416455883) (lf 128108474179749)) (node (node (lf 125906229502117) (lf 1105937) (lf 125906229502117) (lf 125906229502117)) (lf 35738221977629) (lf 132505178579145) (lf 7449976907))))) (node (node (node (node (node (lf 548883) (lf 7449894955) (lf 548883) (lf 548883)) (node (lf 1368103) (lf 11275395112) (lf 1368103) (lf 1368103)) (lf 68723570810909) (lf 8855446076609906966672)) (node (node (lf 1433735) (lf 62129722499121) (lf 1433735) (lf 1433735)) (node (lf 3959775267) (lf 14362001432) (lf 3959775267) (lf 3959775267)) (lf 106115691389089) (lf 119311441764553)) (node (node (lf 963857191810515078) (lf 3195139) (lf 963857191810515078) (lf 963857191810515078)) (node (lf 91882494582086001678942224) (lf 119860189937736) (lf 91882494582086001678942224) (lf 91882494582086001678942224)) (lf 56629748359235) (lf 6376054815)) (node (node (lf 6375596055) (lf 3244351) (lf 6375596055) (lf 6375596055)) (lf 855785096552431766) (lf 119860459299010) (lf 127558718357668))) (node (node (node (lf 1613957) (lf 8389501005) (lf 1613957) (lf 1613957)) (node (lf 100617059377319) (lf 14630838362) (lf 100617059377319) (lf 100617059377319)) (lf 139100905971885) (lf 46734814781461)) (node (node (lf 1543675923) (lf 132507057660081) (lf 1543675923) (lf 1543675923)) (node (lf 4094042157) (lf 125355600674856) (lf 4094042157) (lf 4094042157)) (lf 9445602264933595545760) (lf 423388948615282714)) (node (node (lf 50031738740763) (lf 3293453) (lf 50031738740763) (lf 50031738740763)) (node (lf 3691421747) (lf 126458199326806) (lf 3691421747) (lf 3691421747)) (lf 118211393151171) (lf 123710025212065)) (node (node (lf 35736342732825) (lf 3244363) (lf 35736342732825) (lf 35736342732825)) (lf 31339638497305) (lf 14832738507) (lf 128108608413863))) (node (node (node (lf 900799099506311300) (lf 139104127590573) (lf 900799099506311300) (lf 900799099506311300)) (node (lf 57727649128487) (lf 12080783412) (lf 57727649128487) (lf 57727649128487)) (lf 4362592287) (lf 120960574849172)) (node (node (lf 46732801122323) (lf 1794235) (lf 46732801122323) (lf 46732801122323)) (node (lf 8707709976289488486564) (lf 102266795671606) (lf 8707709976289488486564) (lf 8707709976289488486564)) (lf 111063963566275) (lf 68725718605853)) (node (node (lf 981886983952621714) (lf 3195163) (lf 981886983952621714) (lf 981886983952621714)) (node (lf 270246767524986916) (lf 138553901154406) (lf 270246767524986916) (lf 270246767524986916)) (lf 3837319124235667931144) (lf 9445746397716005191840)) (node (node (lf 6644097059) (lf 3318163) (lf 6644097059) (lf 6644097059)) (lf 34638710399027) (lf 6375989319) (lf 7047274537))) (node (node (node (lf 1679533) (lf 7449927759) (lf 1679533) (lf 1679533)) (node (lf 101716168335497) (lf 1835153) (lf 101716168335497) (lf 101716168335497)) (lf 864796144299327662) (lf 122060287959238)) (node (node (lf 17044108140563) (lf 7449862207) (lf 17044108140563) (lf 17044108140563)) (node (lf 11745452199) (lf 15033909306) (lf 11745452199) (lf 11745452199)) (lf 117111478853827) (lf 123709890928797)) (node (node (lf 10805813397) (lf 3162411) (lf 10805813397) (lf 10805813397)) (lf 34638307680295) (lf 8560226109437932765320) (lf 55531981545509)) (node (node (lf 10773348927599370608674) (lf 12885991488) (lf 10773348927599370608674) (lf 10773348927599370608674)) (lf 1548349) (lf 62127843418185) (lf 128108608430249)))) (node (node (node (node (lf 1335429) (lf 60480388087850) (lf 1335429) (lf 1335429)) (node (lf 30239724216359) (lf 12214919222) (lf 30239724216359) (lf 30239724216359)) (lf 106115557187765) (lf 5704933443)) (node (node (lf 1695919) (lf 508967238012370992) (lf 1695919) (lf 1695919)) (node (lf 102815948431523) (lf 15435874328) (lf 102815948431523) (lf 102815948431523)) (lf 141300197744801) (lf 119311374647496)) (node (node (lf 13745439023113) (lf 3260675) (lf 13745439023113) (lf 13745439023113)) (node (lf 132503030849709) (lf 131954818023496) (lf 132503030849709) (lf 132503030849709)) (lf 56630687883331) (lf 123710025195679)) (node (node (lf 10805829783) (lf 3178821) (lf 10805829783) (lf 10805829783)) (lf 31339772813353) (lf 5167996997) (lf 61029942616103))) (node (node (node (lf 319495) (lf 62129722662957) (lf 319495) (lf 319495)) (node (lf 127005338427555) (lf 15301927012) (lf 127005338427555) (lf 127005338427555)) (lf 9298023808194401697948) (lf 414379549934632980)) (node (node (lf 1812127763) (lf 9445818464107210014928) (lf 1812127763) (lf 1812127763)) (node (lf 7315365933) (lf 100067638165556) (lf 7315365933) (lf 7315365933)) (lf 1597507) (lf 14967087323)) (node (node (lf 10404369013426501156891) (lf 3244303) (lf 10404369013426501156891) (lf 10404369013426501156891)) (node (lf 3959873587) (lf 125358956118106) (lf 3959873587) (lf 3959873587)) (lf 7896134315035445444742) (lf 123710025113761)) (node (node (lf 123705863954589) (lf 3211601) (lf 123705863954589) (lf 123705863954589)) (lf 4362543145) (lf 15906513101) (lf 1071984270166769830))) (node (node (node (lf 368669) (lf 1135039063399170220) (lf 368669) (lf 368669)) (node (lf 3837174995301750325284) (lf 12483436602) (lf 3837174995301750325284) (lf 3837174995301750325284)) (lf 4228341807) (lf 52232641470535)) (node (node (lf 46732801187861) (lf 8389492828) (lf 46732801187861) (lf 46732801187861)) (node (lf 4228259887) (lf 117659958689846) (lf 4228259887) (lf 4228259887)) (lf 46734412128323) (lf 12839492372788973043740)) (node (node (lf 4093878299) (lf 3211553) (lf 4093878299) (lf 4093878299)) (lf 270246767524872212) (lf 119310502125765) (lf 6913040483)) (node (node (lf 11476983971) (lf 3252619) (lf 11476983971) (lf 11476983971)) (lf 34638576115755) (lf 14027448519) (lf 7047258185))) (node (node (node (lf 647185) (lf 7449927759) (lf 647185) (lf 647185)) (node (lf 128105521160357) (lf 15436226662) (lf 128105521160357) (lf 128105521160357)) (lf 1581121) (lf 122060220711062)) (node (node (lf 47830836387863) (lf 7382745150) (lf 47830836387863) (lf 47830836387863)) (node (lf 16040452263) (lf 138550948364346) (lf 16040452263) (lf 16040452263)) (lf 125908377182403) (lf 139103053717661)) (node (node (lf 14832345237) (lf 3178801) (lf 14832345237) (lf 14832345237)) (lf 279253966913945638) (lf 1663051) (lf 486445941139456068)) (node (node (lf 125905424130211) (lf 14630821978) (lf 125905424130211) (lf 125905424130211)) (lf 68723839311931) (lf 114912858317001) (lf 132506789159081)))) (node (node (node (node (lf 1597575) (lf 1941613) (lf 1597575) (lf 1597575)) (node (lf 56628540137507) (lf 12886007872) (lf 56628540137507) (lf 56628540137507)) (lf 103916399665325) (lf 5839151123)) (node (node (lf 270353) (lf 132507192107185) (lf 270353) (lf 270353)) (node (lf 102266125508770) (lf 100066832859176) (lf 102266125508770) (lf 102266125508770)) (lf 106115557105825) (lf 52233044189267)) (node (node (lf 2066179465188917542920) (lf 3350935) (lf 2066179465188917542920) (lf 2066179465188917542920)) (node (lf 106114751766697) (lf 15034122324) (lf 106114751766697) (lf 106114751766697)) (lf 98531217821735768226848774) (lf 122610245099679)) (node (node (lf 12819095707) (lf 3293509) (lf 12819095707) (lf 12819095707)) (lf 35737953558553) (lf 6241787981) (lf 61029808136231))) (node (node (node (lf 1368199) (lf 68726792429613) (lf 1368199) (lf 1368199)) (node (lf 8486285992611741450374) (lf 16107233392) (lf 8486285992611741450374) (lf 8486285992611741450374)) (lf 1564735) (lf 121510599237829)) (node (node (lf 10134659219) (lf 9445818464106941382832) (lf 10134659219) (lf 10134659219)) (node (lf 12684992683) (lf 116560312827956) (lf 12684992683) (lf 12684992683)) (lf 6644342851) (lf 14967070875)) (node (node (lf 120407194837147) (lf 3178773) (lf 120407194837147) (lf 120407194837147)) (node (lf 3959840787) (lf 15302656100) (lf 3959840787) (lf 3959840787)) (lf 44535120453701) (lf 123709890961569)) (node (node (lf 1008894837821505680) (lf 3178845) (lf 1008894837821505680) (lf 1008894837821505680)) (lf 101717107974313) (lf 8707854109071898132676) (lf 1908841))) (node (node (node (lf 1286289) (lf 925807) (lf 1286289) (lf 1286289)) (node (lf 3837174995301750308872) (lf 13422960712) (lf 3837174995301750308872) (lf 3837174995301750308872)) (lf 96111964126363120197550110) (lf 423386749323591750)) (node (node (lf 99516339626131) (lf 68726725247036) (lf 99516339626131) (lf 99516339626131)) (node (lf 7449468971) (lf 126456051843126) (lf 7449468971) (lf 7449468971)) (lf 55530505183301) (lf 123709890977997)) (node (node (lf 6241394717) (lf 3178789) (lf 6241394717) (lf 6241394717)) (lf 103915996881045) (lf 119310502125705) (lf 843875)) (node (node (lf 55528088969251) (lf 1106053) (lf 55528088969251) (lf 55528088969251)) (lf 279256166205636634) (lf 14966972619) (lf 7584161833))) (node (node (node (lf 385055) (lf 131957436235982) (lf 385055) (lf 385055)) (node (lf 8560118009301034123428) (lf 16912621692) (lf 8560118009301034123428) (lf 8560118009301034123428)) (lf 292768064666533936) (lf 48934106603545)) (node (node (lf 84022336846697872777953286) (lf 141304224555201) (lf 84022336846697872777953286) (lf 84022336846697872777953286)) (node (lf 35737416622121) (lf 119859653066816) (lf 35737416622121) (lf 35737416622121)) (lf 125908377247941) (lf 9298167940976408625308)) (node (node (lf 2214846491) (lf 3195187) (lf 2214846491) (lf 2214846491)) (lf 279253416822489110) (lf 6107521091) (lf 486445941139210276)) (node (node (lf 99517413531813) (lf 16107217008) (lf 99517413531813) (lf 99517413531813)) (lf 68723570860077) (lf 132505178595529) (lf 1080992019110232232)))) (node (node (node (node (lf 873787397950718084) (lf 7584194605) (lf 873787397950718084) (lf 873787397950718084)) (node (lf 88859811120685952352403462) (lf 14228185172) (lf 88859811120685952352403462) (lf 88859811120685952352403462)) (lf 106115557138589) (lf 1744981)) (node (node (lf 1319057) (lf 132507191877809) (lf 1319057) (lf 1319057)) (node (lf 3020251173) (lf 116559507521576) (lf 3020251173) (lf 3020251173)) (lf 141300197695649) (lf 51133398278171)) (node (node (lf 3246879176145877778440) (lf 3178765) (lf 3246879176145877778440) (lf 3246879176145877778440)) (node (lf 7084346957107568115856) (lf 138552693194836) (lf 7084346957107568115856) (lf 7084346957107568115856)) (lf 127007083520195) (lf 1008928926440472734)) (node (node (lf 14966841503) (lf 3227975) (lf 14966841503) (lf 14966841503)) (lf 3825655833) (lf 7315628109) (lf 495453140528185382))) (node (node (node (lf 9740061028098951421958) (lf 132507057823917) (lf 9740061028098951421958) (lf 9740061028098951421958)) (node (lf 1384489) (lf 1187864) (lf 1384489) (lf 1384489)) (lf 35738356211759) (lf 120960776315076)) (node (node (lf 1220629) (lf 679987) (lf 1220629) (lf 1220629)) (node (lf 15906250925) (lf 125356405981236) (lf 15906250925) (lf 15906250925)) (lf 3615931174303144902723) (lf 51133398294605)) (node (node (lf 120407194820755) (lf 3211543) (lf 120407194820755) (lf 120407194820755)) (node (lf 33538661834773) (lf 126459138850916) (lf 33538661834773) (lf 33538661834773)) (lf 44535120437257) (lf 123709622460577)) (node (node (lf 3422855203) (lf 3162463) (lf 3422855203) (lf 3422855203)) (lf 101717040857256) (lf 7449747535) (lf 57731273498665))) (node (node (node (lf 1417349) (lf 62129856897071) (lf 1417349) (lf 1417349)) (node (lf 128104447402149) (lf 14362484822) (lf 128104447402149) (lf 128104447402149)) (lf 106115691372719) (lf 423386199232135190)) (node (node (lf 810733704834072708) (lf 16980484317) (lf 810733704834072708) (lf 810733704834072708)) (node (lf 11879702699) (lf 109963645616186) (lf 11879702699) (lf 11879702699)) (lf 11953940561512800755778) (lf 139103053766869)) (node (node (lf 10805813403) (lf 3162407) (lf 10805813403) (lf 10805813403)) (lf 101167217803412) (lf 128106595131529) (lf 811043)) (node (node (lf 55528894308389) (lf 11275378728) (lf 55528894308389) (lf 55528894308389)) (lf 12819341499) (lf 16040845519) (lf 128108608659657))) (node (node (node (lf 1302673) (lf 1974385) (lf 1302673) (lf 1302673)) (node (lf 8560118009301034107016) (lf 12482723864) (lf 8560118009301034107016) (lf 8560118009301034107016)) (lf 106115691421881) (lf 48933972287513)) (node (node (lf 118208171532435) (lf 141304157438144) (lf 118208171532435) (lf 118208171532435)) (node (lf 62125695672361) (lf 131954281152576) (lf 62125695672361) (lf 62125695672361)) (lf 8412670172895966150788) (lf 52232909938719)) (node (node (lf 2080595991) (lf 3195197) (lf 2080595991) (lf 2080595991)) (lf 105015642742935) (lf 120410282221763) (lf 130307497435301)) (node (node (lf 6641602578041397330052) (lf 1187975) (lf 6641602578041397330052) (lf 6641602578041397330052)) (lf 68723839311925) (lf 132506252353741) (lf 7449976875))))) (node (node (node (node (node (lf 548899) (lf 7449698347) (lf 548899) (lf 548899)) (node (lf 25841275035683) (lf 12080021511) (lf 25841275035683) (lf 25841275035683)) (lf 95507501207548606221221916) (lf 8855446076609772716176)) (node (node (lf 1695879) (lf 508967238281003088) (lf 1695879) (lf 1695879)) (node (lf 10994520702001000833058) (lf 14630469656) (lf 10994520702001000833058) (lf 10994520702001000833058)) (lf 141300197744825) (lf 123709622509769)) (node (node (lf 963870385950048390) (lf 3219847) (lf 963870385950048390) (lf 963870385950048390)) (node (lf 91882494649641645491191824) (lf 15034024008) (lf 91882494649641645491191824) (lf 91882494649641645491191824)) (lf 47834058006599) (lf 12913148743045081579550)) (node (node (lf 6375858207) (lf 3277119) (lf 6375858207) (lf 6375858207)) (lf 104465886920854) (lf 119860593516738) (lf 129757741613220))) (node (node (node (lf 1105927) (lf 8389500973) (lf 1105927) (lf 1105927)) (node (lf 127005338443943) (lf 1835015) (lf 127005338443943) (lf 127005338443943)) (lf 139100905971869) (lf 51133264076869)) (node (node (lf 1812111379) (lf 141303419314385) (lf 1812111379) (lf 1812111379)) (node (lf 7315267629) (lf 126455112319016) (lf 7315267629) (lf 7315267629)) (lf 9445602264933595480224) (lf 423388948615217178)) (node (node (lf 50031738707987) (lf 3326221) (lf 50031738707987) (lf 50031738707987)) (node (lf 3959857203) (lf 131955757547606) (lf 3959857203) (lf 3959857203)) (lf 127007486173379) (lf 123710025179345)) (node (node (lf 10625473221738958618640) (lf 3293515) (lf 10625473221738958618640) (lf 10625473221738958618640)) (lf 3825639465) (lf 15906480331) (lf 131407143297191))) (node (node (node (lf 237585) (lf 1135039063399366860) (lf 237585) (lf 237585)) (node (lf 26940786647049) (lf 12214255633) (lf 26940786647049) (lf 26940786647049)) (lf 34638576148527) (lf 990910679573102740)) (node (node (lf 29139004497941) (lf 16913219770) (lf 29139004497941) (lf 29139004497941)) (node (lf 1433647) (lf 105565330604086) (lf 1433647) (lf 1433647)) (lf 1613893) (lf 68725718556749)) (node (node (lf 1286173) (lf 3244315) (lf 1286173) (lf 1286173)) (node (lf 270246767524986900) (lf 138554572243056) (lf 270246767524986900) (lf 270246767524986900)) (lf 3837319128084159971336) (lf 9445746397716005126304)) (node (node (lf 3615787041520735256611) (lf 3342687) (lf 3615787041520735256611) (lf 3615787041520735256611)) (lf 34638710399019) (lf 7449731143) (lf 57731273269289))) (node (node (node (lf 918828892453732484) (lf 7449927727) (lf 918828892453732484) (lf 918828892453732484)) (node (lf 128105521160359) (lf 15301640209) (lf 128105521160359) (lf 128105521160359)) (lf 864796144299327646) (lf 122060287959190)) (node (node (lf 30238247673875) (lf 901214) (lf 30238247673875) (lf 30238247673875)) (node (lf 12819226795) (lf 125356808634426) (lf 12819226795) (lf 12819226795)) (lf 125907571876035) (lf 139103322218701)) (node (node (lf 12684894365) (lf 3195179) (lf 12684894365) (lf 12684894365)) (lf 34638307680279) (lf 8560262138234951729288) (lf 59930430971941)) (node (node (lf 10773348927599370633253) (lf 13422862408) (lf 10773348927599370633253) (lf 10773348927599370633253)) (lf 35738222026805) (lf 12396576851988690042896) (lf 132506789388489)))) (node (node (node (node (lf 1597573) (lf 60480387891242) (lf 1597573) (lf 1597573)) (node (lf 56628003282983) (lf 12482723847) (lf 56628003282983) (lf 56628003282983)) (lf 106115557187757) (lf 5704933395)) (node (node (lf 927837191354318982) (lf 508966138500743216) (lf 927837191354318982) (lf 927837191354318982)) (node (lf 102816082649251) (lf 16107044888) (lf 102816082649251) (lf 102816082649251)) (lf 106115557171377) (lf 123159866687688)) (node (node (lf 31337759301653) (lf 3293443) (lf 31337759301653) (lf 31337759301653)) (node (lf 106114751783081) (lf 138551887888456) (lf 106114751783081) (lf 106114751783081)) (lf 56630687948871) (lf 123710025162959)) (node (node (lf 12819112095) (lf 3195205) (lf 12819112095) (lf 12819112095)) (lf 31339772813337) (lf 6241755211) (lf 61029808365639))) (node (node (node (lf 581639) (lf 68727060930637) (lf 581639) (lf 581639)) (node (lf 127005875298467) (lf 15435874311) (lf 127005875298467) (lf 127005875298467)) (lf 9298023808194401632412) (lf 396363501956268052)) (node (node (lf 3422740499) (lf 9445818464107210014896) (lf 3422740499) (lf 3422740499)) (node (lf 3984766962290204688420) (lf 102266661453876) (lf 3984766962290204688420) (lf 3984766962290204688420)) (lf 4765294659) (lf 14832853195)) (node (node (lf 10404369013426366930962) (lf 3260687) (lf 10404369013426366930962) (lf 10404369013426366930962)) (node (lf 3691405347) (lf 126458467762266) (lf 3691405347) (lf 3691405347)) (lf 8486430125394151096454) (lf 141302345490593)) (node (node (lf 123708011454623) (lf 3244369) (lf 123708011454623) (lf 123708011454623)) (lf 4362543129) (lf 14832738501) (lf 127558852591782))) (node (node (node (lf 630813) (lf 1135037413527748780) (lf 630813) (lf 630813)) (node (lf 3837138962656239321096) (lf 12885426193) (lf 3837138962656239321096) (lf 3837138962656239321096)) (lf 4228341791) (lf 52232641470487)) (node (node (lf 10182836931263069331474) (lf 8389492796) (lf 10182836931263069331474) (lf 10182836931263069331474)) (node (lf 7449485359) (lf 119858981978166) (lf 7449485359) (lf 7449485359)) (lf 55530505150531) (lf 12839492372788972978204)) (node (node (lf 6241361947) (lf 3244321) (lf 6241361947) (lf 6241361947)) (lf 103916265447589) (lf 128106595147973) (lf 827491)) (node (node (lf 93469629776035) (lf 3187075) (lf 93469629776035) (lf 93469629776035)) (lf 34638576115739) (lf 14966989007) (lf 7047258153))) (node (node (node (lf 253959) (lf 7449927727) (lf 253959) (lf 253959)) (node (lf 128105521225897) (lf 16107044881) (lf 128105521225897) (lf 128105521225897)) (lf 35738356260913) (lf 1777753)) (node (node (lf 47832447000599) (lf 7382745150) (lf 47832447000599) (lf 47832447000599)) (node (lf 16040583343) (lf 109964048269376) (lf 16040583343) (lf 16040583343)) (lf 117111747322053) (lf 8265136760400524181660)) (node (node (lf 14832607389) (lf 3211569) (lf 14832607389) (lf 14832607389)) (lf 279253966913945622) (lf 50032947060803) (lf 486445941139456036)) (node (node (lf 99517413499043) (lf 1835141) (lf 99517413499043) (lf 99517413499043)) (lf 33539064504365) (lf 123709085573325) (lf 1080992019110461640)))) (node (node (node (node (lf 1335443) (lf 7584194661) (lf 1335443) (lf 1335443)) (node (lf 56628540203047) (lf 13422362631) (lf 56628540203047) (lf 56628540203047)) (lf 103916399665309) (lf 6107586627)) (node (node (lf 401425) (lf 141303419363561) (lf 401425) (lf 401425)) (node (lf 102266259726498) (lf 102265856147496) (lf 102266259726498) (lf 102266259726498)) (lf 141300197728433) (lf 52233044189259)) (node (node (lf 3246771085906328846344) (lf 3178761) (lf 3246771085906328846344) (lf 3246771085906328846344)) (node (lf 132503030833321) (lf 125358553464916) (lf 132503030833321) (lf 132503030833321)) (lf 98531217821735768159698950) (lf 1008928926708973774)) (node (node (lf 14966579355) (lf 3342661) (lf 14966579355) (lf 14966579355)) (lf 4362543159) (lf 7315529805) (lf 495453140528414790))) (node (node (node (lf 1630343) (lf 110016824881924623227781164) (lf 1630343) (lf 1630343)) (node (lf 8486322021408760414342) (lf 16912449543) (lf 8486322021408760414342) (lf 8486322021408760414342)) (lf 35738356244535) (lf 121510599237781)) (node (node (lf 10403094675) (lf 9445818463007429755056) (lf 10403094675) (lf 10403094675)) (node (lf 15906218155) (lf 117659824472116) (lf 15906218155) (lf 15906218155)) (lf 5033746499) (lf 14698504347)) (node (node (lf 102814874558611) (lf 3195157) (lf 102814874558611) (lf 102814874558611)) (node (lf 92484965266054652776169490) (lf 15436873830) (lf 92484965266054652776169490) (lf 92484965266054652776169490)) (lf 40136939708425) (lf 141302345474257)) (node (node (lf 1335331) (lf 3195229) (lf 1335331) (lf 1335331)) (lf 106115288719529) (lf 1695823) (lf 62129454243941))) (node (node (node (lf 1417361) (lf 7584210991) (lf 1417361) (lf 1417361)) (node (lf 97318121824421) (lf 14227767313) (lf 97318121824421) (lf 97318121824421)) (lf 106115691405495) (lf 423386749323591702)) (node (node (lf 117108525670547) (lf 17249050861) (lf 117108525670547) (lf 117108525670547)) (node (lf 4228243495) (lf 131953610063926) (lf 4228243495) (lf 4228243495)) (lf 55531042054213) (lf 139103322218715)) (node (node (lf 4093878293) (lf 3195173) (lf 4093878293) (lf 4093878293)) (lf 846777897163456660) (lf 119311039013061) (lf 6913024067)) (node (node (lf 55528894275619) (lf 1089553) (lf 55528894275619) (lf 55528894275619)) (lf 279256166205571098) (lf 16040714443) (lf 62129453998121))) (node (node (node (lf 647199) (lf 131957436235950) (lf 647199) (lf 647199)) (node (lf 8560081976655523119240) (lf 11274616856) (lf 8560081976655523119240) (lf 8560081976655523119240)) (lf 292768064666533920) (lf 5973401673)) (node (node (lf 84023517438318590189256710) (lf 141303419248833) (lf 84023517438318590189256710) (lf 84023517438318590189256710)) (node (lf 62125695688745) (lf 15033958464) (lf 62125695688745) (lf 62125695688745)) (lf 7822338331541218279556) (lf 1826911)) (node (node (lf 2214846487) (lf 3227955) (lf 2214846487) (lf 2214846487)) (lf 105015777091751) (lf 12175256455500821782594) (lf 130307766132933)) (node (node (lf 125905692598437) (lf 16912523388) (lf 125905692598437) (lf 125905692598437)) (lf 68723570860061) (lf 132506252353743) (lf 1080992018976014504)))) (node (node (node (node (lf 1122437) (lf 8389501029) (lf 1122437) (lf 1122437)) (node (lf 96218610196643) (lf 14362001415) (lf 96218610196643) (lf 96218610196643)) (lf 139101174472885) (lf 48933972369477)) (node (node (lf 1450129) (lf 141303419347177) (lf 1450129) (lf 1450129)) (node (lf 4094009387) (lf 117659019165736) (lf 4094009387) (lf 4094009387)) (lf 141300197630113) (lf 52232909905995)) (node (node (lf 3246879176145877762056) (lf 3195149) (lf 3246879176145877762056) (lf 3246879176145877762056)) (node (lf 8855234388183685070992) (lf 119861129461846) (lf 8855234388183685070992) (lf 8855234388183685070992)) (lf 118211393167559) (lf 1004422578034032798)) (node (node (lf 8191210140627843104918) (lf 3342663) (lf 8191210140627843104918) (lf 8191210140627843104918)) (lf 35737953542185) (lf 3984911095072614334532) (lf 495452590436827174))) (node (node (node (lf 9740205143287027277830) (lf 139104396091597) (lf 9740205143287027277830) (lf 9740205143287027277830)) (node (lf 26940786663461) (lf 11274616849) (lf 26940786663461) (lf 26940786663461)) (lf 35738356211743) (lf 990910679573102740)) (node (node (lf 29138736029715) (lf 6577340466) (lf 29138736029715) (lf 29138736029715)) (node (lf 12684992677) (lf 126455917625396) (lf 12684992677) (lf 12684992677)) (lf 13356277955) (lf 68725718605909)) (node (node (lf 837756402579759250) (lf 3227927) (lf 837756402579759250) (lf 837756402579759250)) (node (lf 29140480991253) (lf 131956697071716) (lf 29140480991253) (lf 29140480991253)) (lf 3837319128084159971396) (lf 141302345441441)) (node (node (lf 6644080675) (lf 3211615) (lf 6644080675) (lf 6644080675)) (lf 105565532897448) (lf 5302214727) (lf 7584161895))) (node (node (node (lf 1679493) (lf 7584211023) (lf 1679493) (lf 1679493)) (node (lf 101716705222823) (lf 14630469649) (lf 101716705222823) (lf 101716705222823)) (lf 106115691372703) (lf 122610110881943)) (node (node (lf 954848892909928580) (lf 16980484285) (lf 954848892909928580) (lf 954848892909928580)) (node (lf 11879702695) (lf 116560715481146) (lf 11879702695) (lf 11879702695)) (lf 11953940565910847266882) (lf 121510733455517)) (node (node (lf 10537361557) (lf 3211559) (lf 10537361557) (lf 10537361557)) (lf 103366241058964) (lf 128107668971721) (lf 1876069)) (node (node (lf 55528894341157) (lf 12080685108) (lf 55528894341157) (lf 55528894341157)) (lf 12819325099) (lf 8781650092566125297862) (lf 128108608659625))) (node (node (node (lf 1433745) (lf 62129856946281) (lf 1433745) (lf 1433745)) (node (lf 1400875) (lf 12885426200) (lf 1400875) (lf 1400875)) (lf 106115691421857) (lf 5973385241)) (node (node (lf 118209782145171) (lf 141303352131776) (lf 118209782145171) (lf 118209782145171)) (node (lf 62126769446957) (lf 138551351017536) (lf 62126769446957) (lf 62126769446957)) (lf 8412670172896167501956) (lf 6376087631)) (node (node (lf 4228112411) (lf 3277117) (lf 4228112411) (lf 4228112411)) (lf 104465954168998) (lf 120410416439491) (lf 129757943210180)) (node (node (lf 8412490009117514285188) (lf 196615) (lf 8412490009117514285188) (lf 8412490009117514285188)) (lf 68723839311917) (lf 132506252353737) (lf 7315677259))))))
set_option maxRecDepth 524288 in
private def p2438095 : Prog := (q (q (q (q (q (q (ReplayFast.packedGroup 6 0x291429b89010772046c08e890314a2069449a80d292170c9c5dd40c38e9e242c538881710a61edc11e81d10cde27e404f809b01221db43cc8797110e222410281b9095e164c29a85b9054609cc0618389148a07841da895512ae256c51e8a491206241c4888d0f120224644ca80090082136c060811a818708f44fc809f013602443cc8797110e222410284af0b2614d42dc82730712345c4838905123e263c004805309b60cac061860f068e056c3164d17859627e4048892b12be25bc4cd807b04320c0c288843f01e62586192836e921707443a787b91a2e29140eb81df10c608f44fc809f013602443cc8797040a09dc3f68a550a0a142447388e905ae061c03d892b125a241c485890512ce268c4b0800904320cac22588bf050e186468fc813101a16442bb4d1d903e2d9a68bcd1707720ed45288a491a37218c64b4d178e9e027c04d8d169a33031c1a34c258196309268bc273040a345643187989a27038c3364d11948a0ee45284d0f93f2024407380eb16c534361d1832707ce0d12685ca55102e33d2684c7e50f51341e11483869a0b24740294d038dee1d1a680c7690c5d33fe1f288d099fb0fcc4684cfb84f608a45244cf98c1233aa67bc3b1148133d63e68ce099e70b541434b7992062de2678c43519df0f942534ced8a161952675c0cb0c5933a645b8a7099cf0c9c672c0cb068d338e40c88cc99c3135c3b64cdf8fc22ec43d449a1939e2682216c4c10b4613f2215c42d00c210aa66ec34906960e2466dc3e50955319e2fe8c6699b30edc66bc22904f5300e2118c0299ab16b42d4877e99a721cc11687aa99a30edc1bf4ccf83621ba43a24cab8a5632aa666c5b300ce1ba44274ccb826a1ae2664c5af09ed331e2948cc70f5219b443988710202023a663c01b0a521ea43d78873046533162d784fc998721cc45a4cc18f0a27c265fc3a5197b00ec08f4cbb831a06642534cb9883e0d6a65bc5210f5132d63878740976321cc5d84cb38636128a658c229070532be60287b2995b1c3c28f866a995721c43d44ca9902a1dfa653c85111cd329625f863c994708143d94ca18a021eca64fc1fb0f01327637184f30c8d326e102836c993308143d84c97888223a264ac2050f55324e2798642992308141c14c8f888223aa646c30104a9322e03d8455125e272c4c3497d93a225f25c3cb87136d322637d8c87887623aa640c427084a3202642c7550f7e2db2641c7fd07ad312e2dd8c4a985f0ee46174c0d87723032640c83f00cd26f64e789bc98ff0f941ac4c7d881a0d6263dc3b906361282499c9c7122b01ec48a893298f30fcc1ea4c77917a18ba63ac4bf0a5d31ce41d806698e321b44734c6f902a233a636c4f30efd31ae41f884102ca019a634c83f116d319e41d88b698cb06c4623c83f188d318e42c8c618e9a1e5a62fc74d0f35317622b838098b708a43d54c598bb622d262bc5230f51315643788e898a708a46004c5185d6023a627c5010f2d313637f886911dd312e2de88e698931c243334c479082019a3cfc8630f3d31163708c4389de18f2620c32d06d9250e4e78942987f23ac2e488e8987b01ec095892b187727444a24c3989da30de2bc84c4986b10d44754c3390be239a618c6fb11d530be18d84a8985b0ff41a64c2b8fd61e02614c7550f31309e27a8066984b18243174c2387da2342610c4e90c79307e4228066983b072c1484c1b8dee239a60cc3250691305e37b8666982b0ecc1c04c138e2a19b2608c667181f1bdc4754c0d863612aa605c6830ccd302616c88e8980f0f9c1e94c0590a223a2601c42100cd30061da838297ff13b431e4bfd90721e025fdc75510c61e5a5fcc4f30dc618f25fbc5010cd92fd642c88e897e70ee45f8c40d17df07e41ac4bed89ce00725f5c1f917d313cc3c24be78a121e5a5f2c2d711d12f8e4e6896097c301ec2db808e97bf19542e388e697bb148c5e54bdb8fce2f66279856a97af143c32a85c90f2d2f56280865497a7148c3d74bd1925a26764e6899c979f1d5445f4bcd90c623a25e4c3b317912f2e34286689793107c2554bc7864e0fcc1a24bc589ae1dc25e1c74d0edd2f06417883100a52efe27a863906be10745dec41b00cd2eee30588be85930b241434bb9896216342bb84dd1342273c4c64bb78f0a1e042d8883d00cd2ed63c287810b6213da5d5c5db17552ece3a7881710192ec6438808e975f18bc3b880bd03a20d7a5d6c74f103e202a5d5c2ef011d2ea63a78812974f214c59b4ba585e622225d1c8170ed92e8654480cb15752e7e4298886973b02f43164b9b83a20d125ccc1d10f0d2e5e05e8348972b13443b64b9381de0dba5c8c21106d92e3e4828008971b03143164b8b8012077c5ba4b8980a6069c48f8b8793a225325c2c92b1707014c5c0c907123d2dfe11382f096fb214c3cc4b7b920603145bcc90100112dde0048b7580a624045b9c9cf12392dc63e4876e96df24a44e789aa96db142c3cb4b6b889623a25b4c82916cf0ff44674b658a4619925b1c215042e2d86004807b120a27444954b5f925601ea5aec32d117d2d6e11487ae96b307e43c24b57957e1efc5604b55958e0eb454a4b5396321efc58d4b51964219dc5834b4f959219dc5664b4d969a2b1c1d18aac969b0e441cb8ab096972d2c59e87bf167d2d2e3dc87c916852d2658a86731641) (ReplayFast.packedGroup 6 0x129a5e4c09f013a2f226b7cd6b00b2015437a87090de535b63048cec9ad7020403e86ad0e3d35a61d78a3c9acf10342354d6583ba0d326b1c30104a5358633986090cad357e05e80cb06b629126aec67519f1356e07786569ab30c044444d5789ae18aa6aac6bb0e8d354e304862a9aa31d3c6a7c8170edd35363e68bc49a97107c5284d49898e18ba6a3c6090c59350e02985771342247267dc09f01360e241ce8cfa9a7b182445f4d0b845e1eca674c22f0f5d2ebe305862c96eb29c4482c85511cd240e1d984aa920321443cc40c38e9e030c52081dd148a1f3c5d7890512060f941a8890114a2107c53a881f0eda34f44694901818629046858baf120a240c51e81dd148a0f943e7838903aa076c3a78d3914ea10645268ce9120e1d3c33789f901220694532868914aa00ec4804907887611da481ca3d018629040ee8a4503a20d7c3378d0b018629043e7890507122ebc0ee8a4503aa076c3a789f9012202f45ba80ef01d229241d98a51120e047c0d28a650d122954480cd1700122404481891d00a634ee4108d3389aa1db268bc4cb0a061512483c0c31482241c5d74b75871219bc08d8907807629543448a64920b030c52081dd148a07441ac8baf1a16030c52083e51a2e241453a881f11a5241633787cf03a207745228649147a0ec40ea874f13f2024403e89fd083e10645288a4d19d229943448a5500760d7405e80d9023e046c082817701de29245ba85030a0e00244828383120e0814495825305ea01ea5bac03b0f9e19bc2a285470b262dd2698c0ef1a65345e1f280c3148207745228d0b0c922ebc3a786bb1a7610645268ce91a2e349c5388a6501420274040807d11e21d1c695c8c10e3d345e0ee8a4503a216641ae80bd16ea28f2674c6151a452dd61d881dd148a07540ed866f13f2024420f8a5114ca1a2452a803b0996047c00481a516e92ebe68580c314821f3c0ee8a4503aa076c0e8866f00aa276452c86091a6a2ebc68b835d06b202f41f2862d147a037c1d880a31a8e29d420f8d3114a12ebe0618a4103b607540ee8a451a161f3c52c8d350e9e18240e8866f13f2024402a89d91a8e29d451e8d2b19d20d7c5d780df09a2028c00489011206247402986c11a8534ae69a8d2b0c5a13443b44ce983a2030c52081db03aa077452287cf1a161d3c52c86091a6a0e246a38a750832293445f8335083e29441f286490d1a28f43378a650142027c040807f1a62349c3b68a71102a23c467488b30fc221ea698c1d503b627e404884d10c5200244808903123a014c0d28d309a8f19bc52c8d350c121d3c4fc809100aa276440f876d09a228f43b4862d0d92014c48e89031202002405180df06be35061f28d389a470cd445f4d0b94ba1d3c6918a591a1629d440f8cf514aa1a1c5324d0b818629040ee81db03aa29746858d2314b228f43e78a450e9e19bc6a0835114ca1a1c52a8cf509ae205440b8d2b14e21aec6a2c8f111c5350e4608a609a83030c52081d103ba076c0ea8a5d1a16348c52c8a4514ca28f452087cf0e9e1d7c33780a1013e027403f807d0d0e295467a84d7102a205c6958a710d7623c43a3835f19d222cc32f841f08321fcc23483bf1a7f1e8c1c34d239a46297269ec6bb098e191269dca751a73207c4674d0b818629040ee8a4503a2342c53a881f18ff31fc4674d378c1a183c5bb4d33886e0dba685c0c31482348c0ee8a4503a21d3c52c8d111a66299453886871a1534d63a7882109b21db2699c66f0142027453288f10d0e295426b86330c5e1aec30587470e122982698c47b048e047a695c74f0eda18cc31588210c1a1da268bc6090c5e344605e835c99d3028404f8815102e33a23b4c9f9012203040648b768187030c53681d1013e026c3b48d1704ee0814114827d0ebe345c6938a7107122924050809f00b2015c6888d2b14a211041b688e9065a214452688b11186213a695c0e31a4e29c468b874f147a03bc52e8d2b0eda1f3452a85231a5f19b437b88e71a5b21443d44d2b8142027c40a881f116e23cc53a4d1187120dcc1b88441064a3442693c74f102e1f243b64d178e9e1ed43f1876d102e29c23b4c0c314da07443a7866f13f2027c04d80910ed6345c5388769149208a413b82730fca0e241db83b514aa29445228a3d19ea135426581d703be29646918a5d1a4e34a4029891d120624040048615017e196429b811a9a53069406381189a4f27e404880e301d200244808903123a014c0d283fb08ee349621a83869a471a0c53247698ed22992690c9d11209343e42a8886971f03bc51e4b85920e13445c74b73970a01ea4cac8cf14e9244628086588ed319bc3b4876b14da08f43a789f9132a1f9452a8cf509aa132c52c8683147a29741ce80ef12220dc445e83250cb2343c29a82a3111d244607789f9012206e448886590a6a14dc44788870236047415182cf02a2086c0298b7312b924464fc88bd0c2a0dbc00482d7121e086c4888962932b131c0e8866f0142027c04d827704fa08144ca4d1783a2030c53684c70cde028404f809b0fc609dc13e8205045229245328995932a135c52a86870aca28f452e85010c1203bc32c4d0f837a0cb419881e112aa240c4808965001212c44058cf399e620424caca59071219bc4fc86890d06295451e8a5d099603bc1b888bd037a0cc419286590012)) (q (ReplayFast.packedGroup 6 0x2c5c27385611cbf1a1c58a4e59876e0dfc1148b190eaa08143cc83b71cb20dfa72ec6111625396e45c86589c9f0edc1bf8e4f1cb308a472bc8631631395647b85ff1169394e52c89e90952128447983e50822103c58e88cf00ce20542fd88b09ca3212445b4e4f91ce1bec726c8c51625392e5f88ab49c9313c43bf4c7387120e4455a840d0941212641e8c72908f211c03288489c8f273c4cc4e458ede1dd43a884da9c871d345be4e4184520dfa71fc7cb1ab138f6196844b07a938ee5b588e91c7310ec5634e37845e0e1a71ac06300c2212a233c5210f5d1196233808908c938ce285865a9c6303bc32d4e2f88a638b638288ea9c57046c551803b160d38a629685cd0bb622c2713c463175538961f18e2385d20a42710c6ed0dd6019a70fc6e70dd2019a70ec06300ca10a270dc819110d38663dc879a9c2f0d741ac816b01bd2ed65da8e15804a1e12709c5ad0c0138463a68ce09c1f0cb421b836c9c1b07b43c04c51806a3142705c021004a190a704c327064a2b12703c1990cd938164e789289c0713042c04c8193e2320455e4e01804200943224dcd9afa37326fdc5011bf537fe03d80f5125e272c4a04dfd864e0d126fdc0e30cb137de1928b929be70c044474da78142026c280850b1b4d37be3db876c9bdb194c2a34d7f8e9a1ef46bf4cf794ba35f467b4ddf8d0a2d9267bcded1bde29d46ef8a710d7623441f288cd102a0e24050809f013a35a452884a1086a115c4748a4d10a233f44588a451bf629b43f18cf7147937b66f68945147a19fc53286d314b137b653a86bb11a20f946f98def128a015402c8ded0dea23f46fb8a6d1bf6291467e8de89bf7027c04e83b3094237e621a8bcc9bef1aec46883e5119a20546ef8a711ad6028404f809d1bee293467e8a45076612841ad8435017a18dc474866716ca28f442880e314aa046c458803b0fc629026fbc8c5128937b635d8ddf14e2251447b8dec9be729d46ef8a710142027c03f80810d76233440a8df310f622ca6f9c0a1013e20546f988b69bdf292453a8def1bbe251435d88cd1bd2205453880a1013e2dac4288df5916237ce3ed881f14d137be52489451bde112c6f44df18eaa218c6ba4def979a29b26f6ca511bd7308c6f4c8c51499379e192839106dd344e2808d129bcb032c3194de389ae14fa6f0c0190a52040c3364ddf9afa29d435d8ce29bbb37445364d7d918225166b580a1013a015402c89451afa1bbc37988d90e9135f66be86e314c937660ee83489bab028404d89fd010215a42b584e50a61313e62786649ba7088c3d54dd190b21e5a6becd7d1b9b29a453a86bb1b6b207c4664d7d928a373402a80590de21bcc6ea86bb1ad635f26d4c03b04a135f66be80a1013a1d2453a89fd0102199433380e31ba2294447d8d691b5214bc3f38bd89b5312fc28d864314aa02f451e8681119a046c40a803b1b6a1dfa6bec0a1013a1d2453a86650cce1404291852914aa374c5228d7d0f6a1f6c3ef88fb1b5229026e9c0a1013a1d246e78a511ba323dc6e94d7d94ea028404f807f00ae27644fe8d7d11ee294461188cd11a2293440a83e511621e0442881f311d20074148843501720f8a6bec09f013629c447d8dd11b5229041dc8d7c9b5327644fe8dd91b5203fc00e822f03e60dfc24083589bb700ec2a24dd9876636a66d48a3d0c861a046ebc03b098e15126eaca6114ba1bec4738dcd14ea298452e86110df61aec35187fb1199374e6718a709ba31ed43e98bd914a9373e1fe88d09b9b23644a28d6b014202743a48a6497b3028404d8bd89b5b028404f8dac9b8f19ec3154dc38fce31b26b8c5010cc92516530805500b21aec5328733128a2974341868714b21bcc52a860b1b8629a46e38d709b9707e46e4c7df0f09371e050809f00fe020446e887910f61f6c45b4d71947a182c050809f0d76230c47088dd149a22cc5388ceb10aa29146b88a511b8b10ec4744d899b121e1a6e1c66f1aad37061938346928b298437d89449b7f1f9c45b4dbd8e9e1dba6ddc36b0f3924b6496807a9b3b142c32c494594ca298430887330cde27e404886bb0d461a9447388eb0caa195c16d85c7030602b403d892b13a2251448f8dbb14b21b8c53a8d9d119a2344538814d178136ee6a3814b02520f3c40188be9b731f6c3bf4bc9875e0e741d48a5114922f245224db78eba22fa6dac7e9148136ce30886569b6321444594daf90c6239a6d6c839116536ae22588ea99f70ec467d8a409b5301f44fe80d90205369e2b18a549b4b0d6c1af81f9077d368e0e8876e9b43290466c8a6c9b3f1f843f38a6d0e9a29a26cec0a1013e239c4668851102a22ca6cbc815119935ae6cc8a711ad629d437b86bb0142027c040807d11ce2334428881511661c8c6cb4d9b905223326ccc6f71209365e356871a9ad735ac040807d0dba1b8c38d4d9590a6364e3aa87969b230c941a24d8f817a360a6c6c0d906bd362e1df835c9b1307e43fa4d878656361630c88be9b07131c3214d8183ba2f0a6b5c05900aa35ac35686ee9aff07743b84d7d83f209f26bdc8150ed92f465e8807a9af321644734d7781960d226bac2110f3135be0ee83449ad735ac3848a6114b2182c6b78a450d7628f4675c67f19d535ce4618a4c9adf1c8c6b786f711c2230c5268d71190e29426b8c09f013a01fc03e8bc908d6) (q (ReplayFast.packedGroup 6 0x11b411e8a5714362f8458b87eb1a5a19e4077837106de0b5c2298d2f11ce2c5438188f711ea01ec58d8b1d125239ac4e78831105e25b47488303111934be1028d2e9a5b26645418e4f15960ee455a838917c22c5c3f58b111a820c9411e8d2d16323a04299846d1cea23d458a4e759d2e0c9452b8a1b163a3a2447482cd1cd620c473a830313a225ba735cb1d110e39ac4664d2d8fd6148c3d782051a5939d64188e869a8335047404be193320e247278acb07722ad41928a830a662f84742867901de0dc41b78e9b162a23dc47a8e7516353a761818b8180a62e044b74e9b840a03bc697c85111ca196c28087951a5d3a167428e80932327344c84e8596222f847278acb0a6635044618e75963a20a44438d9b1cd716547484d4190a2216462b8b1899bf0b34165836c97c326647278acb07722ad419287e50fda2c6458d874d17c2318c42c88e70c9a22fa5f0c7ed0fca2c645888e79163623d458e8c6310b2140473a49999c9e2b2c7428bf1156a2a0c1c783250fd6266466f8be11a82068474a84a497c314cc11e8a5714362a0c66f8e85133219e47278acb17e22ad41c780ef064a1fac1b8820504f207441a283e5094a068408e8041122e273c494836f05ae39ac1878a1d14b22c5422981af17c1350633c8d409d3302f41a34e7d894639f413e498f93a2263a742cb171332393c5658cdf150603bc735831b163619e41ce8e8516321f9473b88510f561ea4102850106e222f432c4e6b9c9e2b2c66f8a8301de266425184a907ca10340d08ab5064a0e3c33c834506e235040e88e6a9d1b2144472865b16df14043d649999c9e2b2c66f8533047a295c50d899905e60c6c58d8b6f162e1fac5f88ab5064a0e4454180ef162a0dc447a8205163a3a2458c87ab10a22224446882f1d212dbe4cc831b16360bcc7278acb19be14cc52b8a1b162a23d458e88291b36223c4448e2f0b2a312c2f3886116dd39ee4288e6d8a021ea24ccce4f1596337c4cc87eb17e22ad41928e6d093239ea736ce4f159626645f88ab5064a1fac66f86490942068473283911a8239b413d4d2f8f622c624ccce4f1596337c58b8d2f1332103424c8ab5064a39ee6398e7b1cdb08146c3c3711a9f03bc5414999962e34bc7278acb19be192425081a11cca350413e827b03a23a0410281a10a6608f452b8a1b1c862a0c077839d023a0dc402088bb117a245c3b886570cb2273c38184af1332144a697c7ed163634bc1f284131cc22c72697ce4f1596337c3248e650fda2c6c3f28b19094206846978d4180722a0c077839d023934be42c8b1511ea39b44148b1c99bf393c5658b111a9e2c6429187e519be2fc43d787a9156a08144288325072234b61b880e3183619b266fcb111a9e2c6429187e51a5e2c4466f8a59143a353c58c87e51c9e2c5c29189e91a820c6c58d88c3163a34b47414d418a461f9425184a9081a1044207818d020606d400b86870402199413a870f044e023a66fccdf06362c5c5888d4f1632230c58d82f30fca148c58e88f910521a1c444888f10a217843d882610ad1337e58b8b111a9e2c642918a1d14b2361c4618b1d1d1a2c6c6a085230942337c0c8866c9d1b21f458e88f910521a1c467866b07ca1cbc2504d8794b228745888d4f1632148c4618b1d1b0e2c6c7468d4109413a360c68cde9b0f21f458e88f910521a1c46783e509421cbc3324d4f9622393c565823d14ae286c6c38d4f0ebe1fac5f88ab5064a0e447468e9509460bcc18d8b1b150639bc744c39110b23a5c19288e908a611447444e97842a1d643cc4e9594b227a41f284130822103c1a28b1d00ce07442788e93919e20543c14e9194ae286c47388e91896179c0c3845116dd3a3674088c310b221f447c88e70dee3a32747c5f90e853a3634386669a9f29644f48b171a9e3a1458d831b0fda128c745c3e5082610442078b1d00ce17ec4678815116d3a1642c8e779d0639ba6a7cb111cee353c7404b6f96de01ea6a7cb170e9a216472182051a9e0bcc40b88889a9f2c5c13a81d11a9d39de58b87ed1636216463185011ced39e646188f89cef1fb473b4d879c9e2b2c11e8a571436038c73c875f0fd62fc455a83251b0e0e441b7837108a6114410282151506230c58e8e8505e63a2418d8b1a9d132164444888d1062312c03d892b13a23a1e48f89571782078c06383489d0b128c13a8e7d87ca2e6a6c3ce4f15962fc455a832501c62a0c1c7836f06e2114c7408acb064a295c50d8859118a2c4c3aa8797179e24146c385c509722d8a73dc3e5092e39ea73cce4f1596296458b874d1cf22a0c1ce88c3163a3a1458d831b0fda39f4251818d07ca104446781b5102a17fc45b4e8590b23a0e4148889119e0bcc1f284a29cf32c5c5888e791d032c6c73fc8f7162939f63f6831b1c9e2b2c72984a110a20f94206879911d22ad410283651cf70d140e882749cf321f442c8c630a0239de4618b1d1ceb232447c88e71ce71a1c738c6f70cc939be4618b1c9cdb1d343b788890f3207441798e6b840a09ca734c5ff03623942733c18b02ba06d2732cb110cf22a0a5f6c1ed17d9396e72d87969cc70f944674e619052233a72cc70f0cc9393e1db837f04522c647278b010f863962727ce4f1622287452c83b706fe089462e8101011e27a411080ff003a14941148b191cb21ed45a987b90bea) (ReplayFast.packedGroup 6 0x393c565849918e634e458b840d156a0c943da8e948e5f39fc5cd892910fe1a543da8e4f1596287452c89e916361f2458b8e4b118623e439f872f061e0c5443c85f30a42119c11182611c4a15942788bec8e7f0ee455a873f10f214842ee8e691d4b1a1c332473f87722ad41768bd31cd11cbe46188f91c9e2b2c34a8b1b0f922c5c7258b9b10fe2fc42508ab50e5e1cfc5b28e6995062b2c5f0c53308da08f452b8a1b1622399407788e70e0a2f84728c45111d12e6e34a87b514b227a458c8b9b1cd21044207806716a61ee418d85fb1ca22c5a734cb9b16321a543da8a5913d22d4c3dc831b162e129c7348b149737393c5658b1912521a543da8a5913d22d4c3dc8891162e392c75283e5081a10442078ab500ce0c942788b9a9d4b2c6434a87b9162e24a45a988910f6a287452c89e90efe1e0427384f103ee07b400e8067026e3892696c1f704f924a634a87b514b227a44948d2d16021f4c3e68b1b162e0c6c45788490822129c0d88b149cdf1f0c34a4d2d90fe1a543da8a5913d223145898d2d0822103c0338e6f18ae3a065888e778df6239a737cb5306363a92696c6950f6a24a450e8a591a5a0c6c1878b530f561ea458a825f0a4239dc2524d2d9c9e2b2c49486950f6a128c1dc8a83156a39bc3da8b531caa2c52494c6951a5a0c6c58d89291d0234b418d8b1b062a1a543da87c9162e230c3d582570f0a1e04278884c9d0334b418d8b530d2934b634a8d2d1602394e3e98e809c970e241c88e4a9a5b1a543da8d2d07ca104c2498499163a394c7268b1a9d4b1ed452c89e916322d4c3dc85fb162e21244584d2d9cfe34b434a87b51c9e2b2c75283b9150639bc55a4bed80ce213409b877f17da1e02752cd2d0d2a1ed450e8a590942230c3d587a911f2089c2908e77835e023a696c6951cfe2d4a43fc87f06362f0642a8b1a92531f4c580487f8d2a2f0442887b51cee104452c89e9081e019c6968b1b10fe24a273bcbc110a21a543da8a5913d2129c73b8b010f861f4c3e68b1916362c5c69688af116a21240d886011cfb17343d44e779782128c1dc8ab51506214434a87b51c9e2b2c72b8e6f8f561ea4102852313322c425e0c8551d012dfe14582f09257139c262492987ca104c4678b1c923f13c43c1491d8c222c4234ace6f1256247458d891f125229644f488e70dee2c5434a83e50822124420788d100ce1aec492c5fd0e8d1a567278acb0d2a2c0448f838915060ee455a891d16360c6c4958b150d0223a422988e7064a24a450e8a5913d2129c0d081b1035e2f044928b7f1632212458b88c5175a2c4c34f8bce97830c9450e8a57143629645d88b190eaa2f3c3cc879709720dac2848b63017e04625bfc8b3115e17f42fb826d00ce023c14582c4925739bc428891d16360c6c4948a5913d224ac1f28411081e233c0338815116617f458a492b90a2247458d831b1252287452c89e9094e2c540d881af1cae24963f188b51a5a22bc2fb8067011e0adc5bf491d8d2a2c0448f8a8307722ad47278acb071211b411e8a571436215473783251239247e4948e4f15961a5450e8a5913d22c5448f8b1b0636128c1f2840d082610442078ab5163a019c0228325072217f446783451cfa20540e887e90fc622cc1398b171632214410287630f31247e7278acb0d2a2c0452b8a1b1cee2ad442a892505e6223444485e31cde0e4419288e908a2114c03d892b13a2247c7458bc09d070564468492590aa393c5658e77156a0e4419289290d2a08f450e8a5714b227a425183e508262c740228e831cfa233c58b89250fbe3a5c58c4e7792522fc458b88551ced3816702807a9d470adc1484ea18a16396a74fc50b1b2524a64948e809d370aac1a24e798a8e152425784e0974b10144684b8185b60b641b649298d2a2c045d28a831c9e2b2c1dc8ab5064a0e24236823d14ae286c73c88f5163a215448ec8e908a2114c5c088311d0e2f0448e891f139e2744494896f00f60c0c2f1888c9d0f031c20283469cf321f473c4ba59c9e2b2c236823d14ae286c5d28b1110aa2c5447a8b1d1c5e23a447384510e0601ec495892913a2273c48f896d1d0e20a45e08b1717e22ad4748c32507223a2e2028d0911a12e6e5cd87829a1305641a34ba5974a39ba492c83111a20d141a381e302b2256c4928bc09703233c4438d09080a100c2f28b809d13014c492c9c512493a1e4678889054a0c0a742c6fb1ceb184432a4ba590fa232447c8e4f10aa20645d288191cc620644628b13143a1284397873f035e199c08180b919c60f8c13f880f0d2e239a72fc8150f0d393640c88ce9a5b22bc2d688b49a13222446784030605266619280ef071e0dc234ace4f159611b411e8a57143614cc4cc838907722a0c55a83250d2a19e4077836f08a2114c5f08d5b0c2239325f0c70300f624bc49489cb139e254448b80410236047406381a88d2b2c4434a8b190a46342447386f71cbe199234acb111a12393c565899907722ad45f08d2d16360c6c3f683250d2939ae52c89e91d151a5652c89e9162a17fc45b88151cd62c744628b13179e233434a88e69cd7104c6238d418362129a697c74d162d34b65888d091c9e2b2c4cc83b9156a0c9446288c311ce2c4c58e8ce30d2a2f3a684c85110c62c642918d089a4334840044be19c9e2b2c4cc83b9156a0c9454183890a66)))) (q (q (ReplayFast.packedGroup 6 0x6d2765c84900ce13d43c34ec985d20bb40e74ec7845a1eca762c7e10f513b0e01b80330cd13b062ea85869d6b17642984d158eaa345271cce391d693afe21d844b158d38e64758dab1c713af66d5890515ad3aee429880a9d731d3c75bc81f0ed93ad656d8c8f15893ace4db8eb18e9e1db2757c819103e2cfa70ac0231c293ab6044871c8e33008c010835c8e2f1c6404587169d57021c041871c9d53066c0824ea7960e1a045444e7d89de158a735cad3144a2ab26b7ca8701de2b3a6b6cb210cf22a2251aca3515c9318e321816d0c7928e607f8380946b233c1f98aba9443005c5104a3180c604fa516c037006a1eca514c74d042222fc3cd865106e128660e58a18944b07745e34a2181b228761ae835b057e07fa1cfc327073e35ba50cc2b303f92856196843707262e42508c1db178528363388d6c94131edc631401d93ea0072502c9eb141128064f48a0493fb279450049fb93c227f24eac9f713f527464f789d0939f279c4e749cd93be27324e5c9db139527164f989c4936f27c44db49b393ba26ca4d3c9e3134d268e4f689a2811f2764047499393b2264a4c5c9d7131500c600f8030804f274c0134043803e010a022c01f008900fe049803e807b024c01e40418126010201fc029007d00f6014803c808300a4020408f93aa023a00ac015011d004e009808e80230044047401d946a0072504ca210039281650e801c9403285400e49fd941a00724fdca3900392746514801c939f286400e49cd941200724e5ca0100392716518801c936f28b400e49b3940a00724d3ca110039268e512801c932727f400e498b93f60072042c0850039020e041801c806f00dc00e4035806a0072018c0310039009e013801c810f021c00e403380660072029c98b00a500264c5800892a7262c4a9407b938a01ea487c9c5121d26064e289a69247272c49149139396244a486c9cb121925e64e58992925f27344974909939a24224acc9cd12b124fe4e6893e9273273449c491b939a246a19bc9d1066d25de4e889b692eb27444d1496793a2259a4abc9d112ad24de4e8893692cb273c4c0495d939e2592498c9cf12b9186e4d9861a866f25d419b492f92ee0cda493c979066d01ee498807a924724bc03d4053924e014a490c92100a5244e49180528013244c004490f921e0022486c90d00112426484800897d31efc3da87c5155207e43e18be916192ec61ce8bb09ccf1d3c5dd4bbf804a2efa719c6771c6538463dd8e10998f00546634b63805a2d8a714c0371c51378600a8de09c331d3470c4c8190723202694c3a11a5132164298c848f3f1d543cf4e438f6e390a713c0371c4d119e3ee84669b031ef46c04ccf91ea333a07bc02b01ed0c1e04b8306860b025c1824309812e0c220d4c0950351069e04a81a68607025c18140f9805603e207ac02b01e9086e016821a843300b410c421d805a0872288c02f0a21145e01785168a2b00bc28a4513805e144a2f3c0990bcd17a604c85e88bd702642f54e138142384a63ac03718e933260128cc8998b00946624531806e14c2296c0370a5914be01b852e89f7009427d46078142181a300c0a10c01181605086048c07028430140dd8042037206fc02101bd0c7e04f831e863b027c18e4323813e0c8a0d9c09d0365010e0188042808b00c402242c985360b220dac09d03692eae01b8baa820700cc081410580660412084c0330211041e0198106847300d411c4233806a08ca27bc02509ed038601080e08643027c19042038046080a11bc035046d08ee01a823a846b00d411a44fd804a13f227cc02509f113fe01284fe8403008c10041ff804607fa0fec02303f9392e04e8e669c07168c701442d804a10b25d8c67901de0dcc1b78205117a244648887b0973719e46ad426184c2287452c845908b6023c7258e6b17360c6c5d887e31cfa22d274ac68d0e8139fe2858e849cdf06c42554e6b84c210d4734ce5711d1394e2ee85cf1169393e45785d1116d392e73f8b9a99372144639cc9b0f552e6e58d8261125310d443fc85511d11cbe21a88e88d2b1ee458b42618d2a0984580872f06361f4c58d472f84c22c047378b1912521a543da8e4f1596287452c89e90e5e1f4c3e68b1b162e21c45d88e4b10fe0ee455a832517360f94208840f068a212403381d1116e16a43c14b9b94b227a425381ab035e212445b8cd50c0121fe4948261160239bc58c86950fa62c6c52c8a1d17621cbc25481af16291cfe34886668e5f09845808e530d29098639f872f061e0c6c2078a5913d210440338b9b12521a543da887f162e09845f8c5db10f1098627887af04c2095c5f8487f8e5e0c6c58d87c90d291cbe39f872f0d2a1ed443f8b170f9239ac58d487f8e7e103c52c89e90822019c278887e97e31e0c2d6856490ff2c5439f840d156a393c5658391081e29644f4841100ce2e6c43f86950f6a17e47348be18a461a1c2b0473f973624a434a87b517e21cfc18d830f04be119c43c473f92522e6c39784a70d2a1ed47278acb10fe2fc41c48a8307722ad45f0873f16292f8650e8a59176232ec0c88be10a4619b25f8ca590d2a1ed45cd872f10fe393c5658a1d13d2128c252831b061e0c5458d87c9162e392c5f88ab5162a06c40d78067011e13c42fc85210ac21a1c7344bed84b61592397c72f0d2a0f9424b8413163a) (ReplayFast.packedGroup 6 0xfcc67e88cf1ebe37f47c583470b3a074c0628623124224247e1c75b117d3ed67028fb516bd3f065608859157d3efe42a8ac09f7b032408f4fbb89ae15127dccab31f6f1f8462b4fb59a0a13346904b859f6622fc3b8833317093ece3a987511a413be677c88c116753ec62cc862e9f5f215459c4fad8c1a183c6904ee5889e3b9260bc0e3182d3eae06680c51a0a24845bc891b041600fc1284fa99f4e08bc33687131f093e9e117852b1f093e9626b862e9f47024c04b82549f43135c3e8862b11722f127cfc2cf05b209327cec4b5117d3e6e1a480cb14fd2e363078b8c899b1834266862a9dc70dbc5c08ee301ed3e6626387869f2f135c3ba4f9590b22bea7c9c855167d3e4642a8afc9f1f135c3194f8d840a34527c5c32707e23e2606683469f0f06442534f85802a004401a4f838076094a7c0c80d0b22204a7bfcddf16893dee42889f7120a218c7bd8b47168a035c3ed87ab0f0a08bc27680349efb00ec2a44f7b94ea27dc4828863168e2d144248f798fb61e027bbc74f104220327a6c1dd0e9a36044378f4c9e031d3c4358f009eeb07746fe4f7383ba1dd261ec2d518793be677c8aba9e2f135c5594ef99df23c5a7b4c85118353c5e58a8b2b0c163da478b8f730c5a19fc5444f7396562c543058a63144e0c9c0628f719eda22fa7b7c7570eb22d827b6c7010dfe3d047b5c75d1a423daa78bcb1516562a8c7b38b351ed20e9c30583271eda0d240e88bcf166e3c5c3c284c70c613db658a80cb15113bee305862b0d4a1a8c47588e7024a16342e18efa9ed32a8c7af8a63144e1af43608b831ed21bfc3808f6b9eb22d7a7b4ca63144e23ac473844f089a21a45af4f678c163d961938ef09ec721545b54f6185e622327afc3a71e470c9c7914f5d8692189645c86250ee13d6e42c8b6a9eb311347abc86b11d13d560e981d91a6d3d1e306860f16f13cb63e88bc49dff032c53b4ef99df23cb45138a6315462cac59a8abb03ba0c9c1d387cf1bfa0fc41f7874f1dfe363c3b786ff0e021a144108a89160e24846828ecf1e8e0b2c7024f53990e2ac27a8cf41117e3d3e30c89089e9b1dc45af859b17053d2e1a480bd0c82363c35d88b90d493d2625785169e8f1d3c19388bf1e82186448481d7050a071a7a2c44f11d53bfe0ee874f074e1dbc77f8dfc9e8729ac5178b729e671f645844d8f8ee2363c1a44f2d9df23ccc37b8a271676298c5518b2b15761bfc3808f2d1bbe3cf67a18b369e5b0c9c5328a63144e1d7c58387d91e823cec59b8f3d167220e43ed8f2d1e6f1e0479b8af69e7b2c1c3ec8a63144e1874324885511d211347028915131a267c28b8a891d4e00ec79e85450bca1382627c8630eaa313a7a1c7c51e753d063ad8f3f8c2e22fa79ec7d9064e0e9c446888705fa0bdc40d8e05131a341473c83f1048e0d1279dc3270eaa22fc30c86171e721e64433892d12120a140e981c69e73083c1058b609e6f07446864f339df22cec7998f359b5e2cda799cf1714ca23ac47389050876214459c8af718ae3cb2798cdaf16893cbe6ef8bdd18ae17740cd871a9e5b385441c8cab0efe3ca427a88b718060c6471088e29e571e143bf82c103f93ca666a86009e4f0c0423a4f258c7a238c27a8c029e470fbc790c1d906893c7e12a82530372087278ec6190c2e04945b04f1b868e3c661f288e29e27239c4828f0590c62d0a77ccef91e0a2cec5908b491dae3c4c78d88eb1b56239c482843b155a21444318ac115623c6455f4f1b9dae2d2478983271e3a18445e78f1b166d3c761938b130c122f3c78d8b2e9cf739ec4734f1b91ce21445ea4f19907222bc3d58781063208bc0fe4bd597aa1ea2789cabb064e3c4c30888bf0caa239c3c78b371e2f1f6c78ac90516713c4e5898609117e1954473878f165e1f6c4828b309e23112c5c84f0f88960dba784c5db0a593c1677c8b3b1e0a2aea783c2f716e53c1676b8f0711ce21444828863164e3c145924f079dae3c247834f0d89da1312784cf0916553c2e3ed8e6c9e1323ac226844f11ce22e45138a630eb61d7440188690d5624b409389089e0f0c9c7838ef715413c1e19388bf0c22184c30a8a2314be23ac473844f089a2144482886310d22cc4597892d0fb624243d581d3050a08140e34f0590721f6c3bf88ad0f5213cc27a85cd0c013be677c8b349e070bdc4464ef99dae3be454f8a5b143e2adc1d387cf03ba0c9c1a288eb11ce0fc41f7844f089a1d3c4348f018ede2d7c4108b829df32aec76b83270e9e3be45118a5f154207741d387cf0ede0d1477fc8eb11ce21a4410882307e23bf62278efb889a2dca77cc3271def184445f4ef587ca0d12779c6111de31d3c45f42af83b60fa417d8281055d3bbe0938b769ddb16746824eeb85fa2dda5e8c02f089a239c2e38bd10a25298653080150022004c4d1400989ba00244cb4ee7897616e4316862b018a14d42c98ee69dd30c9c45f4edd9dba04a2157c823055d3b9e26e898d1c8e2de43ac85129dcb11346ff4ee3927e24b2770c02f0b7e144c004899e9dbf13643154edd98762d7a76dcedb075a0e8c5494edb95320e9c5584ed99db20e6c1d38aac9db32a4c1c88a94873f0f9c1cf4ed796561bec59045578aae156c4584ed581b610741ad4ed39da62a541d88a7a9da70e741cd8a769da3207c5694ecf876200ec12a4ecd8322)) (q (ReplayFast.packedGroup 6 0x3c8c3ea8a73146e00ec3408d191bda2ca4848908911d2218482c8b1d213b032c65f817b1246426e4a881a8a0b300ec37b86830cca199c28080e30a8e04742f2817b20b1424662585c50a8d37b668c803b1e461c14381908911d221844918b5f12a23f540d485e51bda0472844c8e51dfa1794443859b1ef9421e5878b4714e628dc23688eb1b56239c227844d10be248c5af894112a22a443ea83a7064e00ec3408d191faa06a42f2811d1fe6151c817865103a622fc0e28250993b41a4843908911f60e9c64e90912132425c53f5099887629fa848cc9d212221fa84bc3e71e4d425657d8ddf15e5424e3438bf8a1230e9437b83270876293c50987d51ebe346484a8af3212e2bc4065834903a6424480b90212125424637f9090a12f1a1c3718ddf0cca2bec7ed850114122be284ac43b0df642464608af4993b0c9c5198a6f15fa0e9c21d83e7193a0d1c1ea83d3187e23a423b815103020b5481a4c9d874e2bf41f38f75167e0c9c1a3904d017a2c6c3448c9ca11323d45a39085a11230fc474885110b221845a28a91074e1bdc19390851652377c62b8b1d1682032c6ec5085874e34643ea8a73146e0c9c38286790df624545af89bb1faa42145a090910b323094366508b819618ba844d08915213b9637d8703064e3e2c3399021171a3b92844c8e5089a113c7af87d5074e29d45398a37064e34640219089168a422c80b9021122a3bf44e390851682424479d8706a1273eb467550918cf21bec5998cf9163a4236344908ea1171bfc62587030b8a2ccc4468b2914121e743438b41047e423c1a480cb163942261d38d1911ca3d7c3ea8a73146e1bdc193908b202e408477e908516821f7484486790df62ccc846868919f22c72846d08d110e166c6a98b1d211f1b4c7ed508d8bc2164c2b584f31aa62c72845c6f70e0642265948b658d0e2d92843c8eb0876421c4828afca10f239c42888f5146e29cc5a3885910be2d1480b8a910faa0e9c5398a37064e3f548428b410fba1eac3d482050a02421c62b8b28a10f0e9c19386790caa196c45c902f03a6071c1e38344a10b077441583490ede02fc7d950838f2e22e432a508187ee234283fc3f520fb20c4467507b859e0b64129507990c62afa83bc2ab119d41d61d88a78a0e7094c12882a3060d41c68068efca0df1d641058798a0db13042d184f8a0d7263c5c181db1c8941a66a48abaa0cf1f74636506592362482831c3490c663e660e88f98a0c3182c315504b8a06412a82fc4f320b5417605e8644a0b71a1431e50599faa2d7a82bc2cd04a5415636e8640a0a7264426d50518d0a190281ad035034d413e181888ea09b0e94672504b8c261952824cc750c85411e17e8831111141163048654a04700ec81150439f5a22fa820c4bb0a25408e7be85470992145a7eac3a51a323f527fac5cd0c093fb62e985809f8f348480b4d499a92289c5318aa3074e3fd47e38fc516293f1e30e83a70d263fb279bc3a71fc92ff63ed8bfc9a933f1c6a48b3b1546408c79b8a88a07f140c25e4f3d8bca206c4434f3791823b5c37b88c116561bec38086ff14c6289c79b8f3c9fe700ec65f811d017e03e279bc3a714c6289c19387891bbe2c1c75387d900763d7c68c8f411fe623a48128855166a2ce447988390fb63cda7f9ca63144e113421d9017125a2bdc5c1899d11e6145c7f98b38a047408c7e3503d8d4a163c355503b8a26197281cc8631689409643490249ef702f41a481d103ba3dec5a05037920a2aa281ac92312a140ce3ec803b202940c611887b2a05f03a46908613117e12ec32a502d84560dfa5e8c78f17a140ae0af80b701b93d262a38f490a9140a61088c40a04f23045504d09864e3422812c1dd0f9e3c026a4cd491675408e475843b15ee23cc78a4d4995460e9c58a83271f8e2a24065867f069207440ee8b351182235c59587870c16352262bc7dd18ad30f6193834707aa0f4c06281811879408680b90210b2a2e0a772c44d0896113c80b8ee51f6a24b44918b83000e26744e187070c12196445f862b0eb2134c2894d0987e23422810c8e5202e221c80fc59d170540760e983489a330c9c1f88d18a0370e9c7c5501987ea233c15083d29e0721847815017889e11345af50159896171c2a35013906a2842787c32d1e1d3f1e7e38abaa02321a4473500f87a60f5c19a812aa01b0fd4805c827119d40260718666a00f0fd44685005948a004400a801313993f1e55183a71df32a8c7e38ff51df1400e1f9832719fa40061ea869911d53fd61f98327068e2cac5318a27078628d467e859d0d8a3fd47ffcf411fb105f60be80ad02553ff601d811c9ff7060c0bc811c9ff31d343de87709feb029c05583d9100222fa7e3cfc70d263be47fa8aa29fef30ec0954ff5874e3fb27f9c5e50a8d3fc619383f319fa233c2ce8f231d0e3fbe365891313713fb61f98a63064e33f44678d091fd7167436589bb1e46014a7f4c01313653f9e01d8b009fcb0ea453b40f58cb6195405880f49fc7029430a86569fc30c6445b4fdf89e61e0a7eec09301320d1c05e8645098e13cc52987d90a913f6e279863c9fb337f47918fd783a62dda7eacf2317053a6674c86409fa70c9c1f98fd1919e3f3e1e98fcd8ffa23a27e3cfc71df12f7e3818bde9f97171c32a4fc98e0631c27e3caa3144e298c7e2c3a7064e) (q (ReplayFast.packedGroup 6 0x2c426f88bf0ff2200c2cf421d843a0c1c126493d927a253407c81a9023143c61f883a70876113422783270cf2404480b892312a206a487880bd21da42b2878c3490232074c81750ada15a2c72877c0bd21db1904875c6e30da62cca872c2d521aa439277fc3271dfe0d1a874c7c91549439e0df81e2a1cb436c55450e38196046a870cfef0dfe3bf286fc829111d436615d831ea1ab0b5486a90db21b143764148886a1b70fcc72650d987e60c9c5198a6f1ebe233c7e790d799fa0fcc467859d074e342477e86ff1f8a3faa86ac2d5120a0fcc5198a6f074e3d7c67e88cf11d6239c684859d10d23bf2869c6c90d8e3bf2868c6c30d8a3bf2822c6732089433e35d8640a19b36ac56b50cb874e0fcc1938347017a432632090c78d7633f2838c6110cee33f432a81590d86141c83850c38742339285fc609153942e62e58602a10f153c25f84f8a10b1b4c320503782aa06a27b6c9330e0d3c961f28dfc92f31d143a585cf0c050b5616a8aa912f22a646f6c43b10fd25e616a8aa913ba2904555906911ea37b454d87d3206e1bdc4bc8a9f1e4a2a7433d8a03147e0c9c4608aa110aa1bfc30588e9117e3db40628b8d14ee1b0481083a907de0d1a6f6c2d520d22aa481b86f712f237b454f50279356179a6f6c6870cca14042918aa7193b1efc5fd497995561bec81344bb8e221c3c7c242d5a0d212ec16a84bb193a41a42368979210e41a46f689049e4b1b8c3418f25199e1d04851863d01ba16a400c84f89bdb1bdc1d387d51bda429485c9085217a21544748b6b089e430c5918ad3218e2c2485f8b16a18f1a0c66790a30cce03fc06e50c3874e3dd41e38bb2a17f3d7c1d3867b1f16427462585c5212214fc01d84d7151542f6014802d1456077412850b9874e42947af87d510aa23a45b5844f217a431485f8f3d2186230485c50bf918242fa862c099012e2232861c6ff074e42947af846d218619ec7c5909d170624f44a681a91fe627fa861ca1b16be3f5454150b99ebe0e9c85c8a23162619ec7c58a87213a00ec84850bf942e294c5828b010dfe3e2c305902119d62a0285ec61d217a27ac3418d7ea17b215437b90bd11823c9452d8a1f16062c7c79e86ff1dfa346454250bd813a028467b8746a14b113484fc86111d13c963418f25199e307e4218c1ea133135c69350859f4607745334ded91820e9c37d90b90faa11b45828a230cee37b45435059823625347b5c17703513d660b2874a9e4b1b8c7924d939f6622fa6b5cd6b217935fe010802513d21b8c3234d6b813a02846b5874a92f30c9c5a38b0d074e25e482c8b271afe2cfc0ee83491b261a0c54780cb1635364e1d3832703ba0d2405e87d914de28cc4608b3121462c6c33d8fa1178a1af43a88753214935fe82c8b27074e2c343ec8f5f14de28cc4608b310dfe1c0479d8b431afe19bc3418a8f163634647ac909c9aff230459886f714de28cc19386670cca038c2958d7f1636182c8608f709aff1b8c31e874109ea180a4bcc3a7161a29bc519846d064e23ac6d588e7089e11344bc8a8f1a321a048198e05125a252c49f81a91fe525e647388eb089e2c345378a330cee426432b8655117e140c2e388031ed602b446086ab166112ee83484bb1afe41a4842906912f241a437b83270faa0e9c7af909f1f16364c30590bf0d0e22fc333866501c6148c860875514d628bc7b650c18c160c9c0628127016542fe45f86ff14b6287c42a8f6d11d2049c81090bb9dfa15c43544d93a1761a1c6c950bd813a02843a44d939182215433285010a46364c59750bb91822c7a84fc3a70faa427c85ac1dd1aa142c634490a38dc6190284fd0a3064e1bdc58b8a2b14ce2c8c6ef909f167a1bfc3808f3aa1471bdc85886ff0e022fe458886870cca295c2918b1914363cea4bcc3a7064e1f5429986fb216a182433988bf12f2077485187510ea63e8c8528ee5805e00ac32c4979874e0c9c30488bf1f1619cc37d897921723b944608a229dcb0e9c7af87d51dca21fa85cc8c114bd42de48b803e92f318240658cf90c5e12d42cc84dd0d9e25e44dc50b5874e0c9c858909f215942ce2c98efca13f1a2437188c1213e2cb2858cbf9215b23045894bf98d122fe26bfc6f7168e416459383271afe42b458d50af84aa09441658306a15b1a1c46086651662148c3058bcf168535fe371909320b6377c59f84c71afe2d0a82cc6fb20b112ee8348905097542ae2f390a980a626c2853c6ab0d46049c09186bd16ed42961938f231f160d245bdcb7b1a09428e26c882b1ee5427e0ee8349017a190225dcb4711d62a3c29984bb164e239c1d38d191e46113c5378a33064e21a480b8efd213e2c6c065867f0692074c7d68fb10c59427e5378a332126409459f4bd1835e129a25dc44f14de0c9c33c88e72132195445f84bb17a14266308905991822cc264ed069193a427c16ad0a105aa416484c887ea13b248c5af89c30e0e182c5c1909789a6422635e862aa0b30b541d387d51e4634648448c3f11d2425c4308a4f14262bbc3408ded15e6416484e8af0a1131f5421d8a4f14262bbc01d86812122422216ac3a7064e28cc5378afd08760f9c686834707aa0f4c61f88e903a60604053814b05aa248c5af8d2112923d0409550a1920a428207ac67701e942866438afca13f11b447a8b47210f2c3c8438a91074e) (ReplayFast.packedGroup 6 0x20403f887b1b590f26211842110721e1c01288c1064e0f941a380bf1a32300c765858914ae286c7ff8b12843b19bc21d844d0896113c43e8327079228dc5398a91074e3d7c68c8f71163a032c672821d06920f1c5a081d3127a27dc77d81d114e628dc3378f79126e2d14638886d0e061714594879d0d0e09044f68b0e9df7205477d4f7194e628dc337843b089a112c22786890d062c3c59487d9007627b42858507125a01ec5f18973060e3c7a4f6c5470a8a312c85943c993da0f2277dc86911ce170440749ed887619bc7af901b064e10d47d886bb0e6a1b5c5c689ed15ea293c509860b1ee23bea4f6c6d7128a1aec47884a70632387c4f6860b19d6276a7d8c87d0896113421d8f5f043a406c1d3832711e2238c4608839165a28ac5338a691516182c0658ce5117e18b4878875d0dfe27da2f5c8151b790f26478843b0bd62bc437188c114fe238c40a8839079117ae47884350bd61b8c39a86d7128a27a42538f4b8632387a2f5c5eb11e2238c460881507922a2c2cfc1dd0f9e36f21e4c3a7064e0f247ba8345162e28ac5338b2d18d6074c34188e71ef62c8a1e4c3a71a323d7c19383c9078e167c63581dd0f9e1dd47a58349098e4172635cb17165a1a0c312c6fb1645167e1d38d191ebe113c473859f03ba1f3c7d190bd2049167e58b8a2b14ce2cb4341859f164517ae47884351072238c37186d7128a27a463590ee89bf439483484df064e0e9c2f583e519ca2a4419383a707ca33947ba862515152e162fe874a8c4b238441c8327074e0f9421d88c10c4a2bd43058b848c4b23c441c8d6b07ca0d140e88787004a300c2fe87410e961bdc24a90ec8bd70e9c19385eb1eea33945488a8b11e20c9c1d38ce5087610d441c88e321f2182c3128b85917e0d143aa81d11ef22bea312c8f11072238c35d8d6b0c3a43ec3f3834503a21e1c2638025199218ac87784bf0cf619cc37b8665160517ae1d3843b089a112c227887d064e0fc41f7821d0c4a28dc5a08a910cfe032c1a481d3127a1aec2f549f79dfa405c2cc8fad0c5d24f6065867f171a33e43168fad127917ae21a843b1522032c193834903a6074457f88f714ea27dc2f58f79168a2e1447386f70e821d142ff81a1197e2c3a5c2ca73146e0c9c4368efd202e3eb47d89062926f1ed43c045eb91ee17ac424462590fa112c226843b07de087449b45eb836217aa10ec3a7064e1d7c0ee87cf069242f40628625170a22fc4af896f0ea61d3410e493791e235ac1e483ef07e210ec87886f7126e2be451589f114ce23046678c47165a238c30586ff0d7642ea49bc3a711e220e447186bb07920fbc1f8843b064e43cc87c860b0dfe1aa445f90fd149e284c49b50fd8dfe0fbc1f8844d089e10d487d87db0ae21d547a150fb91e220e44718e151c3e0c642538739116d43e636b8a86a1ef0c6425350f38cfe032c83150f191e20f241f783f1087610d447390f10d761b5c87a8b2d107243ca87ac60b0d4943ce57a89ed21dd43c647188c110722cb45158a670c1621a481e8efc8d9b02d406e44df8876439483483a709be1bdc3668b1d14b227a457888f1199e311c8788f75162e31ac4708c030bfa1d02878cb1d07ca0fc41f783c718d62c5c7a5ca1b14ae23944608b130dfe3ddc77e4c6b91e210ec57889e914b2286c52b844f086a230458988e30dfe387c18c84a70e7222dc3da87db1e762c62366c3a7064e1b347ba8c6b1e962d027f9cddf16513d2e2258a73146e0e9c21d844d089e0c9c1a380bd210a2ccc37f86fb124625044a88643152213cc68c8b0f03521a047f94c6b874e42b2366c3a7087611342278435064e0f941f883ef0d9a31ac0ee87cf06923e8c05e90a3152202fc7a550158d023df27a5c327069202f48428b330dfe405c7d98d8e98d70f9436686f7074e21f46358a7314ea2d04548804317b62c3c3ec803b0d024244491807b12a225cc0d48307023e0d0c7674c6b91e21b8c6bf90a31ad61d1463588e289bf0e9c872832720d2137c5398a5711e21b8c4608a5f215a0e9c19383e50792238c41c8a6703ba1f3c7a544df874e10ec225843521ca41a426f8f75202a2c7452c89e915962bc458b88f1107243bc2108c031c3e17f43a58741092212541bf8c6711661e8c17685dd10f543be47888e31c3e0c64253873921db329c4595015874e43941939069215a2a441d38f75168229d451b843b089a112c227832700862f6c58787d900761a0468c8347068a239c80a80bd03a6248c842894112a22ccc0d48f7b1fe542b63718e98a05f0c644594bdb8bfe2f6a7bdc6790c22195c32a902f0b8e405a26fc43b086a0f9436684de926f15c477e46cd93a627e451b8a1b142623c437188e3188e19040b285eb894e22943a544df89be239c1e483ef07e20e9c19385eb10d2405c77e8937207a186430b80d1203a34822f5c44b07ca137c54188e707de0fc41d3844f064e43ac81290ed0bd63dec56c44df878e0f241f783f109be404477e903d117215c4408859d0d4d167e33c86110caa1aac35285c70b1e3bf226fc8e707de0fc421d844d089e43c48568869202e3bf448a8923131e25dc4d8894112a21b340d490ef215a43ac47383e5074e112c227887d064e0d240ee84df0d02167c2f5c8f111c6230441c8b2c8b3f2ccc5a0908f161d137e1a481dd197e04642f580f9000a))))) (q (q (q (ReplayFast.packedGroup 6 0x278c8b78d7e85ab003c006800b05aa27326bfcd7f13b5410e37d8eed9182268a6bfc00f001a002c4ea844b065a0e747768a0113de45a46bf4eed8016003400789d5073a456c4e6844b065a0094011867f01960db48218eed13e220e47bc8783138a1fa48865043801e003400589cd08960094011801d17ea410c16a89f31b9227c2776c349040a275c4e9801f001e003400580230372077c0ee89dd063609dc3da87ed0fc6279c4e284d70e9a18bc319876d1f163d1c776504381960e74225832d13ae274c1a48dab11d230fc1b7836d037206145c080e716be3ecc821516f93c627848b7917113bd45ce36388cca2e30cb4225802100460d7c1f28fd0a2bb45744f4516f87220fcc225832d13ae274c4678cfd203223a46d58c3f200234242ce8c3d1fdd11f61ae847d06bd45b62588576a2d718445cd51698d062e4c4f551679402459635d8e00a2c7244c4bf840699831ed401280230f9233028b0c0410235457e3e590b4a2bb19fc4e5515b8042008c8acc41f06bd455e337867b1afe27ba8aac71913bd454e1968bcea2a32f3c4e2514f801e003400586bb0dae2ebc4d1514d88f2054c23a514b8b2616546a95149a28e11dc0aa81511a8d451e0ad81571a8d4516066862ca287182c675514185f22e04444513f8e0630ca89ec11b1ed6047a89dc4a70e8e0bcc2f0888ea2730fcc4675137844a11741c25105804a008c882513588a22e0447451339c022802898c6dd0c8944be220836ca25b1d84466512b8c4222fa894cf7303ba449e31483488ec322fc3b0862aa24b23344ea5123803e008c88e51218a4627ca88fc7cf03ba1dba88ec31b04f9446e7a3895503c144663d491178f5e21cc11951158ea21d4c5bc511380ba007c011827904fa0b7c190511190b22222887c01d1fd627127fac5671fea15aa886c2111365442e16d8b72a21320a400e510789b213445bb5105902a20a43c389f0a2071094471910185820d6287fc6830c8143f60ef8dbca1f7018c030884ea1f30f941af50f38a1a143c5b050f1884a109c03350ef8c1219d484550e18bfe15a286bc4bf0a610b4616881c1050d432e0fc8780a1930c043ea888ca0d7179c83589aca1770dbc7a6843f1c0942ae46788cd08020ffc2ca90aaa1671dbc856c8bb068906460c881b2a0e3163426d506394ca004c00889d09717075c5c550258806406e41a88ce9fff1d4c19488be9fd71d343db88591fd61e5a7f8c02f1ffd3fae42c88e70b8a3fc401788e91fd6061c3db874d105243144438e0513561db42e285930bcd3ffe5c18f7e9fe321643db874d1052221c29a876c9fd70b5c7214fdd917e0dbc1b6875701ce03ac5b14fc58326040a7bfc5c51ef7061c5af4f4d86de0b5c1b84f4b8c26140c32c4c65817e0cac1a34c278c82190c0b78c26977b3b545de4b7d8eaa2df25edc7790ef616d22f5c3a5064e17fc5ed85eb0196376447b8d6b168227c447588e90dee21443a08ccf1c3e311c81745eb8bfe23dc6b58c65163a27a458b87cf03ba17ac47588e90dee21443a08f4b11653c8e277905a98cb17fc47b83a5064e3c8c68c8f7b18ca07747a68349146e02f48584c6591ee35ac5a089f10dc6238c632874a9ef70c9c1f28dfd03ba42b45a04f4d83ba17fc1a480bd214629cc3e788eb11d230fc37b874121d61bec3808b291e9a3dfa5edc5ff11ee35ac3f38bdb0ad6131c01284f11ef62c74065867f0c6623ac7d8c6bb0dee1d027bdc8f71072300c4718f4b116d3dc6009801500653cee28185071f8d3a6637f8c7089bf08741f9832709be41344ff8a3b1f8936b61f989ed864e413226fc21d07e6439483484df13da3cec1f98327074a3a643448683144a3c8c1a38a2b14ce2c2459190d720e23fc24f6c3f3064e27b454183a70d121a0c7af89ff14762a0454290d719fa233c1a38d0920e23faa4f6c3f3064e0e946d68a5714363d7c86b89ed0d0e33f44678d19178e239c5888feb03a63dea6d6c66f0d120e941f9844d089e3d7c67e88cf1a322f1c40a859d03a23de46d6803b0fb23dc447390910fb20c9c1f98347017a33f4467859d0d763d7c3228fdd098e3bf401785449ee340cc7aac8631e8536b65298a1716163bf48708c7089bf08741f984df1b5a3cee5458efb874e3dd26d6c21d218e0fcc1d28dad1d333dd458b4dad864e3a6226fc21d09be432c5414cb5804200943234c6b8bee32d226fd0e5074a08741f98327178e3c8c1a381d1017a137c86489ed874a295c50d8b010d02435c4738cfd1fe240cc86844df8fce31bc3c043c9898e18f210ed0e510fa0c9c83484df043a0f941e483a713da2c746728a9093db3d7c1d38a911a323dc249bc4f51b710f261f28327074e3dd41a383c901962a2c1d3832707ca19bc1a383c9019610ec53f83a7064e0f9480d834511e2074441c8f7907ca1e043c389370f6a1f9c2638025180616244fb89ed005e00a42a28a1693ef0264049854914a527b61938347018a3d547e18fd887930f941d38327068a074c7ba83c9162e28ac533868311822c8c5458b2d18d63dec47343c988760f941d383270cde0d140e888f1089e20e47bc88c107921e043c389370f6a00944f684f5180629fa4f6ca5714362c6458988631e7624f637f88e6879320e47bc88c10f021e1c3da87e7098e24dc1e48a4f14262bec57a8aef1e7600ec2848544926f) (ReplayFast.packedGroup 6 0xcac7a849e1838606e41a24885859611d22c5c00f001600344ec89c5047a04441b189d7003e008c442801d1982214c3aa88871112202c406879905e60be417f81c1040a08641398be30b160ed44b489211396273468c82d093b300940118dc8910b003c006800b230220e46bf411193b20084007800d0016008c89989df110a27d408889f106be0f944f089dd230220546408d7f919e27524f0c00f001600348e689c52266277c0108023022227c41af83e5239227848e38d7f13ca275c4e9918308ea11dc17d82f504220db445d83730f361e640bb91e323c2171c0aa859d16e5473608889f1110a27d401280230f231f6c3c24111801e0034005888513ea47244f091c71afe27948ee847505e604444e7879113d6479c8ef820523991e463c891eb8d0e27ba8f4c3310c1e22fa8f3d13313be35fc01080231b15477e00f80230fda09da088d1c71afe27948e491dd08ea22143e6811123c20b2c8f391df09aa1dd43b681b9047e1d3410d830517c625c28f3d1dd0222478410287cd238e35fc4f291c908ea0bcc44289f5003e008c15182fb178627744f987e304ed477e8e38d7f13ca47248ee84750222477c8f0c9e1001e003400591c7239244cc4ef8c41134e233c8f041118f9a35fc4f291c7239227843c8866f23ba11dc23a913313ae274c153811102aa16744908d0512b2479c1b9836d02ee22ec198832f1212132c3b881e1048e0bd42a485450b7238128f3c1110b3a471c6bf89e52392477423a82a723bf477c23b51e58b7217a2088d1c71afe27948e489e1001e003400587910cde477423a82a70f9a11dc89989df23ca13542cb88330a9227548e889e3065a272c088836ea3cb47748f18d7f13ca471c8e4847723be11d28f1c9e1001e003400591c7239244cc4ef8c41134e23448f0d1d113a9477e4eb91df170625bc01080232266277c1ae88851afe0b2c182823d077d477e6bf89e5034a276a8eed133220b277c010802321f12216007800d001622144ea913313be0084011835f220a398a8edce6306bd22164f7800f001a002c6bf89e5239227843c8866f238e44cc4ef80250042008c8e88cc106be278c1f2832d06de11d423b830113ba272c077810b02222814341868713d2279c8ed89f31b9627c426b91d7110a15228edc791238e003c006800b1afe27944f789e12266277c8e889e3065a47241b7802100460d7c1f28475139603bc502868313d211dc085868713ce039c0d282ff188208548ed860b1dd9476e3c8866f13ae274c316862f0b3247662648b76a3af135c67a88b90c5d475607191d3840a0dca681c1a11a051e4689989df0042008c1af83e513c2002c006800f0f220cb44d391d113aa234489989df0042008c1af83e500160034007913313be27843c8832d134e47444ea86bb196a27a436386c91afe279422091c713ae274c46788e9187e23ac23b8475059e05ec1538b72a3a3008401191cf88320d7a8e6c9cb239703bc1b947918f2247264f08d7f088227923c8c791238f35fc4f2839713c1337e35f88d08f2327841b780e32266277c6bf89e50042003c006800b00460d741af83e508ea337c4e583bf01de08f450289ef1c1627a4007800d001631244d1860b0f21471630586bf0c593c861fc8f20a3870fe41a291c1854611d28dfc7e30f5546f64ac81e2a37717143cb5133a266276a3c8c9d713a622fc4748c3f06da465c3c8892d237307145f1821aa36f1afc6e751b587fa11d28d9c325071610fc079836e9faf07647eb4f8987f63e228d8c7030a0e19528d2c6f70bc21d028b3c6bb1b9d44ce4f091a50016003c0068d7f13ca0e2c192913313aa461c8b351af804a0084341863ea26735fc4f289e10716003c006800b234a1aec89983e7234146b64758c3f1ed944ce192800f001a002c6729132a35734847bf51a5801e003400591a513d246ac8a189a2a357002c006800f1afe27944f0838b064a46944f49187235323044ea51a593de003c006800b004a00848d289a3234f1b4c32251a5a34a27846bf8c8f13c946964f7800f001a002c6bf89e500421bec50286832146468e6e789d4a343230c4d3518787fa33928bdc11903421d127c7c67d1f1d35fe6bf8021004645ec4ef840d06bd45fe42a8bb29d6727c4007800d0016207c759517b9afe2784007800d001645fc4d9917b13e2230c8c389d4a33f1aec468519d90d238128cdcc4b0bcd461e1c8832513ae274c012800f001a002c0119197233627cc3c287dd0fb61e1c4f3801d102a462c46688cf0d7610148c3885f17022d7c5c186c72265466e6f89183804a008c3da8784a2f7003c006800b230645ea8ccc98d122e00fc06584daa32f114c1b79195830a23aa8c9c8331ee646462cc88cca307460c6da518f814e04a28c1c39103ba0c941a288cb0b3d45fe8c186bb1c0245fc8c18d7f001e003400589e90d7e463646289a2a317100c83e518988a603ac1b751878fa6275c4e988e711d2221c0c384510bc617945b95185804a007c2ff86870ad5460e8bf9183004a003c006800b004600746cd89f11cbe23328c1cdb513e2365c8c0c02500461fa43c1517f9afe45f6007800d001645ee46189d4a2f327a4065867f00b6017c8a786eea2ef00940109130a2eb032c33f89d719d618bc0ad859922e310248b7c91312fd45a63b288bea21b23cc6594d7f93c2)) (q (ReplayFast.packedGroup 6 0x273430e918300be27c402d811113ae31741c089e3086a346461889a322ee275481283f311a2477c89c512383ba376445d8bc49df3016c02f89f10222007c007800d0016008c77c89dd222709e41149123040a2714721801c9df30084011913313ce444c8c1805f13e21f3402d81dd23da36f402f89f103ba08f44f387cd0222003c006800b102a207c4ea88f323de27cc77c838106fe0814118824d05e6393c254818d011d3be619c811108ae117422f89e3011e21c402e8ef8a3df017c4f8811123de08146fc837ea3df1f3470c853704a147b602f89f123cf07748e6c74f0ee145962f0912185e622c2889c05f13e21f34007800d0016007438c90b513992dee26587510ee113364e9832b06522de202dc0210046016c4f38b7b2265016e4f2800f001a002c266805b003a444c4d9805f13e2473428091651412448450251cd804a007c2b285e12192214442c87a913e545968b289e90c12003c006800b00b6007402f89f102221404504865913e6038c290838123ce473202dc05b13c62794006800b001e1c644e683e7064e45944f4918323c60d1a8e6c9e313ca0034005800f0e3227341f384cd00be27c48c1801f004610d477d89dd04fa0bcc23a405b899a0084007800d0016008c02d8357139a47345028b7b139e46144f751e78222118c230808e96f71334007800d001645944f489e52306017c4f88111003e008c3e684d716f6277413c8229138a1d3467a8bc503ae077c7d591e38196276a8e6c05b001a002c007802300420d5c4e684cd00be27c48b289e913ca460c088801f0c12478c4f387cd16f6277413c8229138a142c8e651e3a2ca27a430484cd0222478c2808659239a038c4f98381070608c42908463011d478e3248025003e15942b385ff0d15473602f89f10222196470c8c9181c6324202dc8c300b53c862808e1888671bec32b405d8bee22b202dc0210046017402d835d0865276662585e8899b008401191332306003c006800b0f6a017c4f8916513d227944e989d913ea3c844ee87ed0fc6279c4e284d70e9a1db45e282ab03ae3eac06280cb019a47342cb859d099a15245bc91e1922e00f28e6c9d713a62e0c682891916f200f48ccc5050a893eae4eb89d30c5e18cc45e8f470b3a3e246824f218f6a017c4f889d713a6003c006800b03ba2dec4e787e1138a36047fc84d909a23c84195832916f224247d5834d07f20fec4904fab80be27c426884d903ba275c4e980cb23323eac15382549e43017c4f881dd13ae274c1a48f2101963eaa5bdc05f13e207744eb89d309ae2f147d08f73117222ec3a987510b3a18bc7c48f2116f52766007800d00161ed402f89f113b242d44d949d990fa003c006800b022247344e289d906fe017c8f089f093b3003c005800d10fa47344e2805f13e2017400f802313b209cc8f0c2051c854736088805d003e008c8ab51c981c647228d1c6bb0dc6468a8b2c00f001600344f291cd22ca27528efc8331fdd4596006800b001e1c644e691651b9d47762228b72a39b27bc01280210dc619128e4c4350701471e02f8d3913e1460e1c48021001e0034005802313960ea4899515d8c1219628abc2291c822764139513386ba277a6bfc17902f623aa4ecc2e10641162e06591c485ab0bac11a405f804a008c4ec89f30f0e1e143ed858b0042017c4f18d7f1192237c1af82d49aff003c006800b13aa35fc01280231cbf31bc3c3405f80ba017c461884c9aff27644f98023004a1e143ee89e7001e003400587db0f0e162c4d99183001a002c007802100460f941af89cd102a00746bf805d00be21348ab8e5f13fa215444482f313de23d439783e50222003c006800b094e272c0d0803b023e04741a180e304a2449610283869cbf0c0470ac8551111276601280231cbe2762640c301222127664ec89e5001e0034005858b1366320400e830123064442640c9d913ca003c006800b004a00840118787102a20e44ea88cf16ce0f941af89de93b3003c006800b0b1626cc8c18e15139a218c83789d913ea009401187870f0a205441c87e713aa279c3aa88cd119e0fcc3cb87991016100c20285050a12163c64049d9801e0034005858b136638544e6887d08da460c012802310b2435489289d91cbe221a892c00f001a002c2c589b32306009401182f71cbe222270ac1110042008c1d9835c9aff0e241d3915493b304441b189d713a623a462588e7030e322a2c5c9d90b15330635d88cc93b3003c005800d004a008c70086bb0f0e205446e91248b17003c005800d13b227142c589fd1b9235fc4e6915d003a330470a87eb13d2279c01280231396032c8995181835e1d0a8aec111076e1fa4891513390b2397c08883b7003e008c8998273040a1e64443879d117214d4317513385e644426e4c00f001a002c3378e0b22b9162e006800b001e35fc4e683a30b1535fe0888021004616fe1da835c8b17003c005800d13b2271401080230b160f941af89cd07fa0fe41fd83e713aa1d546bf801d1982214c2df87989aff20e48c045bf801e002c00689c50eaa275c3cb8be51afe001c0e181c1101a3e0440988bf102a34142df9181134200742bb869f120935fe11e811106c635fc4af82189aff275c4b38b8305a23e022c5c0250046397c2c5488585ae2212640c9d713a62484682895d13420b4440985771212) (q (ReplayFast.packedGroup 6 0xcac8a3876f12120ab44904023801600944db8023047a272c3448a0101961a1c5028609006e00c433785330c5e33e426385990aca17fc00e80cb0752262c02f89d50d9204441fe8403122624844a8891b008244f2088c0cb07520d340e88e9280bf230410e89a2804b272c3448a0101960ea43438a050c1219bc012862f06921d9469e4025847a009202dc3b708ae3902012c3290656032c1d48609004e262c299862f19f213642688b79122e252c020811f023605540bb81a9196a3412011c23d13961a2450080cb07521a1c5028609004e19bc3f587ed0fca26dc00e89c50e9a18bc26880211a7a0c941958d2112be390c5fa82d7043100860eb83290691007e1db8384801f03bc08c400d81961332005cdc913b6016c088801f13be0ecc4f28907034a068c01191d113c644140129183001e0034005805f13e20ed44d987cf13ae274c21d8c3f11d211d41678b5f170634d402d8111003e277c1d989e513de008c8e889e3001e00340058021140245dc37190ff134632244f5490780b6044400f89df0766279401191d113c644148c1890693eb16f42f34023803e277c010802321f227d27d5c9ad1c0300ec7be91e50a8927d6007800d0016471c4ea4025801e0034005805b0222007c4ef805f13e20ecc4f2802513aa27ce41a89e987fe233a012c00f001a002c088805b003e277c1da89b30766279402f89f123a20abc4f1401f804a27a400f89e493d3017c4f8811100b6003c006800b076e26cc7af89a7118640944ea49e78326041210ec6fb1209009610e801f8016003c006801f1402009401089ef22d219124eec8930e8d17ae3f18c5a843b460c007800d0016016c08889fd00be27c41db89b30f9e077400f89d7043a0d2406385eb11721dbc3b8859b09662e0c490896f1322136c01d8ecf04a20b2c85a83068bd722fc02f874f13e10876007800d0016016c08889fd00be27c41db89b30f9e077445d83270ede269c10e917c803f017c4f8805b23060444007800d0016032c00f89fd076e26cc3e781dd06920d3445d88bd064e1dbc31682ad119645d200fc0cb00be27c48c18cb508da0ce402d801f047a0f02266c7d12245007e2f589f323062774065805f13e2009400f800f001a002c26683491f12075c4f384d909ae13444e791610fca281429191eb0acd279e088822900be27c4012801f001e003400580230c5e3eac45c86090eda33d450287b50f92273c29182770aca27d444e87b08bd7002c007800d0222016c2f583b5139a38044f289cb13ce27a402f89f1230608f40658cb5099a33941f389a7230e45f2266c0cb00be27c44eb88bd0c5e136426b84d1099a245c6828041034a047a8b0c9d713a634145c18b79123203a48b04cb587f2077c1a649e793de017c4f8800f001a002c088805b0bd61ee41da89cd139608f470089e50e9a460c1b189d713a645a48d78cb513d61a244f3850b1c321e5c16c8e7f134645dc4ea83fd18ca278410c895f12c634843098f4b17ae33b40c2807aa2d3003c006800b2345456e0718386a2ab0bec0ed824ca25304741218478a20b0f9c88245eb8bd644a28a7c03b233144a64f18e0113ca444e4318dc4a21f100477cc6c511a117ae005800f001a00840118ef90bd6277c8e891db13a93be6005800f001a3be42f589cc9df3002c007800d00be27c48e8881f13a917ae19c85ea9c03016c08883b3076e17aa38cc70111d517ae02f89f1001e0034005874d139a26cc88f821d13aa230c4f184df1799087602f881f13e1023e20280c70699016e02f89f1011e380402d800f001a002c10e8ef90fda1f9488743579fd6007210ec00f001a002c4d9805f13e2087400e87cb011e20a470085332306275c01080231b36233c1f2815b06ae27348129193223e3dcc02988bb0ea2265c89484da843b003c006800b1366023c700805b2306017c4f88111043a1f844e2874d0e322734512911f134e205422b837f046a0bb416f89ef11ee17fc459421d9c02016c8c1805f13e20444007800d001608744d3845718ba0dfc10287cf0bd627340ee824d13de0bcc8c288f7020a06bc25445eb8042008c2068356843b023c02f89f1230628948aa408f9c02016c8c1805f13e2007c007800d001627548ad89cd011e272c46189e3064e3be44d990d520d2077410e85eb06921a2406589e89df3017c4f88111003e003c006800b0046444a047c08f13dd3ace5fa89c4811f016c47a918300be27c4006800b001e456c4e68111011e117c0d7837f094a12a41f2841304c6278c7ba89b2811f003c005800d1396017c4f8805b22b6273470091830222023c344868713d227ac08286090196317431789e3064e45a41a4408f80b623d4007800b001a272c8ad89cd1c02460c08880211d66023c1c080e3214627a4065914f22f5023e47a800d0016003c8ad89cd0222117404785f30e821b8c36b91789d671bdc61a8111004a007c005838106fe0414331870f0ac6023c39682df095138067008ef90f6a017c4f889e713d2135c007800d0016016c75989d522b62734776860b23c618ba759c05f1d65382e35f862a9c033804705868313dd44ce25284a1115223e2700c00f001a002c4f589cb2266038c700843323193806006800b001e1c644e689e3001e00340058433134645dc70090c713a910ce3088432a267003c006800b0e32) (ReplayFast.packedGroup 6 0x45863f182270f5534ce4198d32a2a30fcc201845512ca341289dca490026004400a89fa9e0f221c82388891e7a178c78351238336040a882c8f3063622da881c6d321fd43e64748c3f1afe0b3c5af50f18cf6475a85ac5ff11ee1d2a7d4ca3b1d113e9e3d587a90a3a08bc01b4f85a3d20cbc4844f7b8ec642b27b8c1990205328e2258b6b06da214465149cb947a004c00a801113953d46192838b06d93bae592902915c13b2e2ad8cc8977b0bfc5b9400b80162ef2761c00b21e112ee00584ba9d67002c7b84c1f8016307a613c00b184d3aae0058fa69d27002c7c24e2180163ea270fc00b1d95021600580849c2f002c75540838016020a019c00b0065021e0058086806b002c01a4dc980163b0a01bc00b006d28b60058a2c9b23002c710484980162122666c00b1c3d311e0058e169807002c6664bd78016311a5dbc00b180527be0058bb680cf002c03349eb8b6213e2190c2bb064127460b0813e939b0a5c16249b390522f0a011c02311ea2742164c85116d5051600589b28047002c011801d010a021c0a283b313f6230c43c89a7089627320a2c145083e0b24005899306b20ae44f742c980160514011841f010a238c881831f06b207e41644145801600d401989eb0706002c0a28083010a27d24f5c00b028a020c04283b313e9279620f848513d5051620f84a7028a06c44e841458016008c00e841f0106264c0da8145183e0b2616489b6828b002c46089a3006600dc47187250cda087450240238016107c041808511e623044f2814513460ecc4e58bd700c2210447189f511861aec2538297036a0b1437181fb1402182c33f80230c552f5e00589e507660ee40a288f3083e020c042899317ae238c6238839118607fc235835f1a0705942534bd7801627941d98993028a23cc20f8083010a387c4f889f5094d2e2e0ff835e93eb230c23549f182d206d20a2c9e5076627ec46088f3083e0c6424d88c30016268c0418993134e051419689f1188e20e44db88dd02e2036c7338a0093e3002c4c988e313df387c4e849e58016264c46089a311e6107c0418035006602144f7831b063227c447188c31c42269c4f28a0106b20d6c1c3860b03fe05b44fd8067065a16bc3bf87db22a127c641c81ff06b127be479841f1186279425149eb82ca0d6a4f2c38308d5278e1c88d9093af16ec7bd42c9803a215440a802713161d3c3e4890511d2061c4438c4b0ede1db44058bb3111206ec2c984b105a6245403d8b5f125a26a44b58d210aee0b2419a8f50939b28b475949b390a2216451689c4920f1c1422288ec80bf13642688b8a804b22ec05488e711d21e5c3cc84af03860b5c8d54023801626dc01b8031098e135c4e785ff0ac6159401187ed1365008e00589b7004627343438a050d12280430480831396021c4c5866f0f9e00942638cc509fa16a42d8862f1aa6018c2c480c10192241c3a8876d0ee20aac48989b9103e275436789d70d26238c20f871f03661d1a012c687140a19bc4e58689140226dc3e78023139a18244c580250c5e354c06080c900be241c3a8876d0ee20aac48989b9103e002c40a86bb010e264c4ea86cf0d26275c47190f10b0e17e42da49d791e2205c00e405f8d8e1af402f4907804e262c08887710eea1d4c48488231241017e8d489a2804b1a2450089b709a213643438a050cde272c1d887cf0c12009c4c5805f0c5a03040648111120e27143a689e50049241e00586891402134426c87cf006e00c44d7801d102e262c01381110ede1d4c7758906935f17fc3f08564899b19642e28656804b032406084d109b21824013898b0e9a2f5c2668bc314220092266c0c90182134426c8609004e262c3b584cd0abf03b43828656899b3ce45af824d054e2e0a02fc689140226dc26884d90d0e281433789cb07621f3c3048027131614cc314805f0abe13343f089c50e9a2f5c4eb89e3102a1dac4f28b5f135e082c837824d10a20bcc15388b3170623c436489d4935f1aec013898b135e348441a80e913aa23c44e949e5841e3e7c3cc49e393ae1d345eb802713162f0c50881d5135e2d7c4efc20f13b721bc3cc49d781da195c0bd811893a7195c6818118935f34845c180e902aa0462266c629136e134426c83b10f9e1824013898b003a205c3a784cc920f002c01a8037111221443d944cd8ede076c0ea84cd111e091c08f811b02aa03a45bb44cd899a055408c811f01d2091c4848889135e27d2266c053124226c448485e701d216e432c405f80161a1c502866f13960ec43448a010f9e00d401b8031004e262c2b285e10bfe007402f89d51052223c4438851099a1d343d689c4899b20a431484cd0ede03a4123811a899b134426c88290d921dbc088c1db004b07545bb40238d0e28143448a010c12272c013898b0cde0ea40658023136618b431784c70b3213340128111136d1336005803700621ed43ea85650bfe0072088c00b0a6619bc4c589cb0d0e28143448a01004626cc3af84cd064e269c19289fb065622ec30480cb0c5e131c31686bb006e00c448385650bfe1cec39e8727003a017c4ea811111960ff41f289fd08ae44ea483c02713161f9c3ee801d138a2f5c42c88e70f321e5c382850d1e71133630480cb075218b4317859919ca0d248a381d900a6265c7ce84dc804b182431781dd004213441a4834d1176)))) (q (q (ReplayFast.packedGroup 6 0x28f4076803b125a218417b88ed05ae094a5c7cb8f1b4d2f566be86518d7647d46a38a58821f369c5c78da717ca19443098615117a22e44838a6d13261ed45348dcd1afa2f6452a810f14b223ac47382db030601fc03e808114922f548028ca50b7a217c29f8a71098e1f8c31f8a41017a3752652c9f901222d7c4968d21127e075c07a87710752131c01080bd0c7d2f964838a6d14d237346be8bd914aa369c47588e705b621440c189f9012201fc03e8081236219545af892d0a02140c5f28a4917aa1ecc80282291ffe290448483a703ba0294195834897cb27e41b3c0f106ce364a5eac90714da264c3da8a691b9a35f45ec8a551b4e043c52c88eb086a038c1c38381182a0814114838914a2290451e91f70076094c05e8471023d043e071860909ae46c4315862f20aa05645228a3d021e03bc076810d149215242ca89f9012223ac473843505b60e1c60a8b5f040a08a45288b8322aa29024c9cbd914aa241c5368da717ca1924040899314d237343e68d7d17aa296447388510f5232942964bd593f2024430484d70caa18ac31785010a0605647f18a3d01de043452485490b2a1ebc102822914820444128499397b2241c53689931afa239c4288bd517fe1924040852d0f512f5652c860917a9264e4c98a751b4e27e4050809f01221aec46688d1102a0ab467d88eb11ce060c42882db116229c442f91f5105e2d7c52c9147170533ee4c98a751b4e1aec4668815128a194c53286d314b233ec6b9c4c70efd264e03f807d0102264c41c8a71120a1bec6be8a610dae29924c9cbd9120e29b45f2807f00fa02043bf8781098e07444c9900520aa296473d80bd06920c9c6b950558c1218bc0658a3c93271e040e8877f17ca295402c90cb03e629043ec899309ee12fc51e803b04a208143d7499389da264c06c8e7b8c8241544a24da7a11e39ec52c86091b4e01fc03e808111ce1bec6be8a6114ca1aec6e686d70c5629d42638ca91199423e73d8a591b4e241c428860914da39b432c4e7ba3ea369c4838a6d1afa39ec32d4da7a11e369c52c91f50c79369e4838a6d1b4e1f6c53887df14821ed45ec8a5513f2024403f807d0102182432b84330cb213343828d7d14c2299435d86d70c5629d4269853511a22334156914717063c0c5af508f898e423c8fc8a590c561aec8f951f9a11e47d48f9cd7d0cad423e03f807d010218243088a5914c2423c8f98d7ca11f241c5368da721071f6c5ba4f3b876200ec08d4da78f6a2f644838a6d00fe01f40408dcd1afa239c32d86570866358445c861514c229646d38a410fc621545384da79b9a35f44758da70c7937561d38dd89b4f295453489f90122131c3b881d51e7637a25ecc90717b237546d34e31876228f26eaca6d1b9a35f43f08b749b4f241c5ec8dcd1afa29a453689f90142027c04d80910ad215ac28084c70caa196c45c86150c26038c47388eb10a210d416d8183147a38c45248387045229043e7876d0ee220540ea88b11a4229c442f8b5e9afb028404e86f70e8629925ecc90714da028404d87dd17b215a42b58a590a02131c67dc6090142027432a86f714ca1d0c35d862a97cb33ec51e49078c92028404d8d7d17ca241c8fc8dd514aa369c52c86090caa14042b487e71af229c26eac50b10c6420a6d3c7890c9237543f384f314e2369c42c9082920f1924050809d00fa0204339867714b2299452a890714d2423c38f89450e852f963248be51afb1e24050809b01021ed43e18d7d14a92f96532807d00fe020437d8a61013a1bdc05087430da6296430486730dae29d435d87030e0a27e4048862b098e369c31688cd11a2055c2cd82ad17062d7c4378be50f3947e65348a65120f241c6b551f78c8247d64a291f38da629926f5c77111760d22483d1f314a21ee44838a7523ea1aec6f58944a3eb47cc52886490142027403e80810e861bdc38f90d791d610ec6f44d7d8ad2435c2b54907a3e629443a680a1013a026c6be88f10e8629c437b88591c86282447685010a16369c2208a55098e15a43b881b9120d47ce47a88f714ea3fac53849078f121d7c4fc80a1013a02446be88f10e8629c43f886f710b2390c504823d11da241c2878443183b01ec4b1821885bb115c1d9806123e2057c0b283e309420b7460e8358a3e30ecc1ad51ef87da2b128f6c31b115d47ae40b880aa3c737c456251df87060b541c051db82da33248ebc01901bd468e1ae835902d6468a8e8c359238f105420b8066a35f0d741ac87810f0a05ac2d891a38586019a84fc2cd213d466646688d1105e0fdc682518d85de11ac0458878a30b16cc0b780669e9f185c7a74be18d7223140c5815d027d1ec62ff87e11492148c3438be1231a46648c291a309fa10b42d887b1235644ec3888743031a19aa8d5c8710e1e177a3d8c8730f6246a616f88b0a3472f746ef819b0e1e44ec4398fb6a333463452487e10a461a1c2ff8be1230a16bc66286e517ba377c033819b0e461c3c89d830d1985463652487e10a461a1c2ff91850ad2315c65587af10e644ec388866b01fa010c1118030a30b006c3d486650f5e21cc25d51838d4643d447585c302fe029c0a582db124624b45af894912123ecc094917d866622fa76ec6ab0d4605fc0a78edca2f7238c8bcc6450efa0d7a8bbc5ff0d121d028bac5010a162b348b4c6830cc9) (ReplayFast.packedGroup 6 0x1543048a3d0cea192430e89f901420274048900b149203bc6ad8659099a1bdc3a1868d0a6641f4465910b07fe341449090bb11763e142869129087a30241b95129812227e468290bb065e3a244b18b831fe22d7c1b981a32252086a885c0ef099a27e40488a5111ee29c42af910b054a455449689151246246c4d889510bce06a4447811d0faa01028aac8611ca1442e4fc809100a62e0c4d88b5f0bce218484f888aa0fb030c53a88cf20fa442c528507d812241f41538b8313f2024422090f908ed442e0618a7511ee2064538507d888211d2805c055147a19d43048bdf201541561ff907ca017015451e8675021e294430489f90122157c80581891eae2d7a805c0c314ea043c52880590d8e1b240488b831f970ffc8054cf781960d32087c0c314ea016436386c900aa182451e86750c9218744fc809111ee29c40878bdf0d1a14cc67b8fcb10c2157c5af8e05170626ac418919b119e0a944474fcb818629d447387051baa377641888cf054a22226eac9f90122014c5c189b116be466c84f888c9b430edc7204cf7813e026c3da87bf0faa36823b4c5c91f9506264fc8091088611145af412f83e60d7a02cc05900aa182451e86750c92030c53a861d01221da453888f714a2043c346862d0182032431588d1119a308c263859b055a20544898b83129204bc0c48ca914da1f8440f877f14d132a64fc80911f922d7c646c44318a9062607687051afe11140c44bd98fae265601d83ab19191da602a8609147a19d432480c314ea1874048862d0c56234446680c9098e166c15688151052014c53489970efe1da4299868d021d1da63da8a6914aa13743ee84b5095e377202cc0c314ea015437d8bd880af131c6544055947a0154534867f14ba030c53a89f9012201fc03e808100ae1bdc3848a610d7e182c316862b11ce13448c1405799ee29740618a75014202743a1868714aa015c061881f14e9015e26b87cd19ea43c446788cd0eea1d443a986c705521da202aca3d0cfe33dc52e80c314ea27e4050809d012201fc03e808100aa1a1c3a186f70e12298435f860b0c5a03243158cdf119a43d435188e711d6163402b4055947a015482a899500b229546ea88f714e21f4c52a910b22a9457602989c6a2ab030c53a807d00fe020453089f90122206446788cd02b61b1c4628a4d07ea21544828b8311d234ac80b4dd5947a015482a807d00fe020402c910b14c229440618a750cfe27e404888c5149a308c1f6843b1b8a21ac43486c9119e23ac4138dd52139442e0618a750c161afc33f862d019629143158cdf119a131c26984c9055a1dfc3c387690f6a07440fc8a41007609440e281c3117d265633f8cf714ba030c53a89f901420274048807f00fa02046b587470d0e1bdc3848a5514c21afc305862d019218ac66f88cd21ea1a8c47388eb09a6015e156817f0b86442a02accf714ba030c53a80a1013a01fc03e808107ca45541f280c314ea01fc03e805700aa02044ca8cdf14c2206453888f7118a10ba4cac3e5018626528aac7470e12337c5304059902a33dc52e80c314ea028404e807f00fa020402c87470e12264c5304059902a030c53a807f00fa020402c8a7111ee294446783ed149a233435f908f918a298202cc05700b2030c43e884ca1070fb44675055947a0e241d483b1148a2fbc5204e3187fe11d26eac18502f6046408e80bd019600ec5228a4103f20d7a695c5bb0b92221a061c0c311e223d45388a51118637b45264bc988822e4a061cbc9102a35ac6ea8a691a562974341868714b2295426b87cd01861dd26eacbc9014202746ea87470dee20e45ba4d2b814202746ea8747010201f43248d2a96b71f7c5ad4d93860211ea6a5c7db10f52f266ea88e307ca028404e87470dee35ac03e80811b262304461871f149a1a0c51e8a59179238c44758a450876352a6c9ca691182364a80ec7b30f52099c3fb4d939ad619bc6ea88e307ca028404e87470dee027c03f807d0102298438f86830d0e23ac4738a3d14b2295416d885109ae22cc63b8a71148a364c20f844514a13e663a981e09d07215464b4e7b8f2e1e743ac82189b4f028404e8da70e8538c633f80cb18ee3e641a64dd58dae25126e3c7d51ab1369e384810f14b9364e26b89f90122182c473862f1b8e217c06480c10d7a2d7c7d98b83105a33d26bec35d016a311a63bc3a919ca032c63b4d5f854e11d267dc38704ce0e02652c4051d060d32619c81f0edd2f6630586bf119a2f5635187fb11cd2e3e33b8cec93271afc46649078dee33b2476c0bd023d194635f8cea8c8f19cc8ae410f821e19e451e410f97b22954087904b1afa33ec328410f93261ed46d3890714da043c3ef8a411c622e3c3ed8a7117b229544fc809100fe01f40408bd5017a029451e80ed007633ec61988ed17c632944849005040e031c0658e051e3e296417e91f50c8e341426385e51ef923b65ea88ed19f728f44c9890714da043c5c78a490fb601fc03e80810df635f45308a650d7647d46b586d714b229d447d8cf911a229141f283b31abd2f565ea8993120e29b4841810e994b2f8c52480e313f228f4074803b1212081c78f830114a230d460a420785ee081c1294be586524072476c90714da264c08787df148238c45ec8a55120e29b44c9810f0fb629c461987df14821ed46d389f90122)) (q (ReplayFast.packedGroup 6 0x463e35486a30302463a921c7ed116d490618c84aaa47f06743a3523d8e9e33d291dc025115e22b418c85fd199a2edc471523981fa020a91bc44b065a0dd291ac1af0e8948ce7f58ac0a4630bbc1bf522f833606741c0522d844a3342915c22304f148a621a84a8a44f08c43d552258e0a23ac0c1865ca447142c3dd8c60a4432abc1968aaca43f2b9c0ee8a969cd739ac54a521d95d620a4573521b817204fa90cc7bb0f6e2c3290bc02500223aca6f7c74d1bdd485658a86bf1655484e112837ea4230094009801500222752907c199175548361768e92a2a304043334e93804a3a4a514c7bd1451328e1968ca29dcf22e477350fd87fa454226fc33909bd435611e90d499cb0ea46724d49867235225e4c395179137de1c78df693671edc4d94877904643f243ac875011a21da835c09920d5429e30590a6a2a310148a844df847a137a811c67d204531de33f8c76a4171f146ba50f3805e43ca872c33921c93ce60168f38a3d71d3c8f551878742461a49bc83b126d28463de8a109dc312dc7704ecf8fb23b3a809c7bd2025458643991609a8f19cc6a349d78132275a7bfc02f1efd44de1db9136a4131a0c8515071896241c2040c5d301013f1605c8fc48acf159c2e6856aa40f00940098011002a2712902c0250026004400a89fc996f32dc90149e78172279a901c025002200540098a2c98a300946284e9380263a4a900c1fd0f0d47fe1fe83a119ed47f60e891fb898e1e0a8fcc4f30c8947de10283b30e5e0dfa8fac60b22a547ce2258c40a307005c0f98c46a2df08447a851298fd2432a03ed09f00f9442e01d83ab04a9435e00b80dca1a7311c6be801723bd42ee5c189d6a11f0c9c5e7507d83f20ee41ac505d88823d42810c2a9054a093280dcc35094d402e12385489f0b072c0ff440ba2de102a6eac0bd06c1369e110837e9b4711dc23d82cd0609367e3dc8bc29ad7005c0e48c469ad30c941b84d5181d6047203fc75300fd2e6640b888694eb0f246934a718f923542536c81f223d29a64318b6a94cb21bc47482d7031129761fa901a94b30aa45b94a558e9e205c528c7c91b45293600c80dc94930a9c156847a93f30a941824945888a23aa0c4c74d0f31030e40f874f1a721dbc1f281d106b102860e481fe813b20b4682409b91fa22ca012c02514c90206261852e80ff06e43b7407d90c22232012c02514b201fc52a8689128a02740508743010201f46d3871f1fb629a437b8d6b031229c447b8a5101361404331852314da38641028c8f11d63494524409b831229c40128a5900fe2954344894501423f6c53480c314ea026c2b18569098e1ed46cf8eb68313009452c807f14aa1a244a2809d01423752048c815173101fe4fc8d69018629d403f8a4d07da0094048843b1f0a062452e4f85804a296403f8a4d13f22514050809d0d061d0c37b8c869beb055423b4a3d8dee36aa0c4c477119e28f40d28c23186211d42ce82a71fdd027e34b880a80ff027c4a2802514b2028404e807f14ba1a0c60d874280ff027c03f807d0102239c37d908e813f27e40618a75012201fc03e808110a22314530885510c621a45388a6d013e37d452e86fb031137d60618a7513f225140128a590142027404886830e861bdc0c4c8cf08020ffc46688eb0d862e0c0c4409f8142027c40a8df49bd341741a349f99ad6294447b8a71128a009452c80a1013a27e452e86831bab36643a14b758d8a1b0c5c149f99ad6294447b8a7110fe01f403f80811ad629445ba86fb14c21c1438188f714e21f4c6f480c314ea29c44fc8091089a41fc70291992042056c7264b7594a235ac47b8b749b03005c09f4d6b928a030c53a80a1013e02743a386f71b0229c46b58a5111ce23ac42884351166129c6e6c8151cc535ae050809d128a1d1c6b586f721ad3606050809d128a36643a34d6b804a29646b58683014202744a2874700fa020438f4945804a2964369894499f323ac654c1830cad3026428872e977b1004522c6c911a129061ff88cf054e11ea17cc6c709a618aa087c39706e5016617c8bbc80af20c417f888880ab1dfc3c3826d0fe9009602c8d6b00aa182451e86750c92030c53a861d13f2028404f809d0122043c53880250e8e1bdc47588e710a20b6c45988b5102a1ed434687e11b3e1fb43f38a6d148229a445f8bdf0ede404c6c088cd0abe356c32b81d521a601ec0748926804b187402c8d6b00aa1924346810f14e2182451e8675018629d435d89f90142027c048862d0c56233402b881514da22dc45987b51b3e214401288be821f030c53a805500b235ac3048a3d0cea192430e80a1013a02443468bdf0abe3024522810f14a2415467c86f70e8e1aec02b88cd11a229b44178401170632a267cc55f0a6627e404888eb11ce356c32b86550876110c428885901d21404496807b14da1ea44ce87dd0a2629a40038751124e22fa604ca3d00aa19d430480c314ea157c5ef805913f2028404e809119f2462c35d86c90d8e2e0c3a38b5f0dee2184473410f947a015433a8609018629d42af8bdf0c3a01646b586490d1a14cc050809d021e1bdc3a386bb00ae23344688a6d105e0ab48a388590f7e3752087c09f013a23ac6ad843514920ecc25440578d763734466862b0fba015a02cca3d00b20ebc1ce8a51021e292202cc0c314ea016436386c90d76) (q (ReplayFast.packedGroup 6 0x2d1c5558ad9168a4e8e429920b8eaa482a938d27115454e7e462939b0116023423593a3086a4e7c9d4870b174d4ebe8da93ad87660d629d5cae10c122b7a9d0c01b09ee4a7c9d053a9a746022c00d80170d7221d409f806309ee153c2ac85dea74f006c00b86b9027e018c27b93a58ab6153c33253a38ef6023400d87dd045e13dc9d0c1cf00ca0a4a9cfc8c52736006c3f384f70116005c9cc539d9a2a2d129cdc8c5011610b400b801b09fa4e66031813f272f10d49cacc0f0d714e4e5918b3d16124e462858bfaa71f1bdc61a538d890e120c459538b979a2d129c4c8e91d724e129c3d37d11d21dc49c2c86316794e0e18e809aa70334545a1537f9686142c5864ba3968e2e8c5a0537d8e9e1d5459e4ba796722e9c4745377a6ee2ce29bdcb4714e22d029bccb171a4e2c6a9bbcd2716694dd68af8a9ca6e72c8c6938b26a6e32d1c5948b0f190a2d129b7cabf156e2b046428ab2a6db0c941b6536b96ce2bda9b4cb471a4e2d029b3cac126cb349c55e53638b5213da9b0c889110e233c46685e502b64d7e1528feea6bb2334443935b8b2a3fba7eec6d322ee1a242ff88f7210a495c3a14f6f9fba22fc2288f6ea6b32d8c1b6435786ae26da9aacb4710aa4d529abc6030e8616045f05355918a2bb44748b6b1b8a10d456c8da115fd4d4e5a286bf165d4d46031806508614d3e3dc8188a69b111c2248b5ea69707e41dc8360970b23dc5c2534988ba12a29a3c31b0fc609ea2d0c4e30aca168426253458fd249d29a1c68926694d061119314a67f1ea43d987df04654cf63ef81ed17694cee2638dcaa67307d41b053378fbe1eaa777c1231ddd3c9e1d68f26a59b148c96653358fba4982999c54500762a42998caa30faa2ce2997c0110462497a996c37d0f654cae05e90fea6531a14927532792e6368a992c64318c60372991c22917a54c862948036a63f19fc33d8a80a63b0ff423b531b8a56389c230846324054c661e08382a62f48343d753158fbe1eba989c7b310e221cc00953118202117c1c352f98a56117c22e92f8a61f14a43d9530d8e961c3c301530b876e32c2984c229076e1f8c9078da0a60f0f9c1ea530585c222ca981cf0d0ef635f2980c22f19d21ecc2ee93011c6e066c90b92f31d9207cc3fb53018bba06741778012a5ff470417d82549f7b06947de52fd862a0a4a97dc45f18a20ecc22e921707054be600992e8a5ef0df497987b2a5eb07446d452f390e221cc90b52f1916a22b415e831ca5df256449052ed92c63c7a975c3b51c814ba6294852b002200da973c16703654b9600a801100262812971c81911114b861188eab0cd94b7e2bc85df0b52131296ec7d5154d4b6e05e8118a3cb15148f28548a5b30ed490952d780ce13d431e52d580c605943018742a5a7311c06f806103fd36a61d88da8a5a31eac1188cb6a59f0ae418f52cd8fca1eb2965c5cd0a594b2634786409c530c7471452c783e60d72962c35d06b628745ed91b4a58707ec8d18786a5830b7c18f519d90d6467295fc7e322094af635f86a8a57722a444f82c4a36b107420d8066a03f0ff48da847716ce373c15390f902aa407a95cc3b523454ade95b8a7f072e29ea95bc3af073a2b1a0c8c74b03221d0295ac22100694ace15a8292a56308c41bf52af8faa221a5bbc3db07ae0ccc19a83f707ea2dda956c1ed0f094aae0f583589e131eac78487aea5530fb421d8c23210611dc23a86c30d8a357c5c190f8a1a32a7c26f8ab696eb42945ba90d1254f217c49e50d1889e41fc8688e0523312dd6852907f11d630fc3808e0516be2dd48cc52a58d8a2dca951c8bb07a54a860468ec90f661eac3ee852ca53f08bc11087f4a53b229c3a2529b8822103c03352998fba32da94bc57116e54a561df8358a527115c1bf4b8f8df62e3a6afc2ad1abd470615491c0a5230e4c1978209225d4a3e4288dc4a51b0e241ae8ed8a5174a2c55287c516794a2e3dc87cf154d46165a087cf155500960129184a34700948d151d1804a47428d7c025235d002e012800a9d87009476144bb804a12ea759c0251d65307e0128c1e984f00946134eab804a3aaa710c0251c41387e0128e1e802700940094011804a004200ac025002936460128d90909300944244e27804a389a666c0251999331e0128cc6980700946014bd7804a2f5a5dbc025176d2efe0128bbe93df00944f74043804a010a022c02500892eae0128baa80cf00940335289855a458a943c60d0c1e2d8a942c7e110e214843d6528398622cca940c74d0f721db293fc0250dbe1b6c0334d9d8cee3672619c74f186549f61d08c64a4f70b041af52798bb217746855277804a36444265275804a07e486587850b62468a939c44115f949c65688211166d471e01291c6a4df2f8c49649dd912227727f4c025002a3fa2907c02507061ebc90787aaa4db199c935c0b5020549a61768232a4cf1904322868909f1499601286e10dca019a931c0250026004400a89a6a4c300942798fdb0efe1e1463185b30582019a5e9c7e517a5497e07f8386a4bb07b4764525b8032041292cc7450e8e1a1c301521b8326486a451c74511461d0a8d5c52b0bee46aa92bc165036549563ed87aa9bc719ec3e68de2a4a71f743d552518f722afa927c51f0cc949361ce8aaca49723dc8f6524987da337a923c3ff05fe11d2922c8192105) (ReplayFast.packedGroup 6 0x4849db9319003202e409c8383281a4fe43d983890ef6503c1af93cf036613dc2ad85590fce1d0c5d3540f91d24f9c83c9307141e292c80f8aeca60f0c9c983540d8ef619b42a784f70a5e4f3c3ef835f07814c66234808d1c061ae49db82e105d60bbc3bd84c7010a2f8409f84bf09ce13ac0b087b306be5034234808d086a4c6447d86030e8e2e9a98cc46905d611943f493dd263150363d98465086a1994336866f06f201141398a218f6a28845768b1d15fe2a44561832727eb0f9c6724a219db627dc47490791442407c9f3cbcd15f528860178bfb145d0b5646282d4913323f445987ee85ab230416a93c724f210d49fa8899144211ac60793e694434e3c510540ba43e2aba510c45d278e2884a0394090ab61fdc83686b927ba4c2c3f75409a78e4bdc70185cb0919501e34193fa944310d45d3845d278e10d4263939714421ae497b855b0fee08a498592170172021c25f8cae9443131c70184c120da021c3f29405144241a2a02c3b327e741a49cb52f7a5ee1ae244cd3c711324fcaa01c391068d500656c8ac3165237dc54852f7a76e190244cc435181e0b549fa92f708ba23dc9e38435098e1ed48bb906d008a22643f9831b076e23a49c3885103a222cc13985f71d25226647b88990e8e2f84244801110e24f0244cc8990bee480a9ffc3b314394bde9e392f727e74fcc23552f7a7ea0b5493c8435181e4f1c21a92f727fe19042ad868ea7ff4edc35c8e03098241b404380d927b54ff65738aaf243e473297bc45d098e1ed497b93fb0ab618e43f9804506360edc9be8435270e074413982051d260df4336835d0a02149401b879b01762ba45a28abf02424e7a9fdc6670cca485c07f8525006d4bde97492f70cd94fe62a793eea7ef218c57d53f5a78e11a49f9d38f27cd4fb63f093f2a78f022c9e353e785aa023404482ef05d6380c35c93b70c824f9c9f653f3a7de1eca9f8c3b906b60f945c553ed8ab61fbc9f687b30d064fbe25f852ca7db131c3da93eba6d23abc7588b34a7cf0b5404493b70c82156c17082eb05de023421a84c70f6a4f9c9f58683278216a427c84bf0f664e4c75c938aa7d7156c21a84c70f6a4e54459938d09020d6c9f487e3270e07440228272a7d341a45738aed152e2abc2cfc81f0b3d4f9e16a8089276e19042ad82e105d60bbc0468435098e1ed404d868327d212fc9f353e9811a14b49f3c7b327124e2a04dd39501354d9e9b3939726d23abc89c539795ce349c57553958ab216a43004a31802200722aec21116f90b56462855d27a64f342169279272e065435a93d70ab628c42ef86b50cca0654234846b276e0b5443a87a30fca4e549ee8382a72b4e541d992c5a0d22b92518c015002228c427e42d588d211ac21a87e10fda0b549f385df112e1d049ed83b325894f9e90b887b271a0e0a9cbc42d272d4f965a0874f17454f6e3f093daa7c723cc4595395890e4e529dbc0b7276d4f8619693df8c122f3a9eec0b902094e56242874a97173abc467455da79a0bac17787b305c24f4c21a84c70f6a2e2c3f787f10ab615749ca93dd03a209cc24384850e962e9a9eec435270d4e5617582ef0f66230421a8c0f11f61d045d34b8ba79a0bac17787b305c202249e9843517164e549e08c0f085a1ae49eb93db8fda4eea9cac7b5098e230421693d90fda4f5c9ca53d991d24e1475c8aed15862bfc1cfc39f15554f5e27d84ff003228c25c5d38f17154f4e2ac85a909fd2e2e5c5846527a64f3417582ef0f66022421686b927ae1fb41dc84fb06b600649db53d78f6a131c21a93d326fa0bbc3f98559271a0d649cd93d583a21dc29e9c2e105de46d424085a911652e2e17582ef11820b84044842d24f210d422e93d300c601949e79395027e486c05b8c0117154f4e460842d09fa13fc00c855b0ab222cc47e8c0f27a32f843a153cf80c6019421753cd8a9e12fc27d5279918a49e297ecaf907fa2af293cd279278e004c1738c5125fa1dec0e753cb968a4f265fa8b46a78f06740ca8e030d714e661808af8a5fb4bf404493990ab6005c93c8e03271e1ae49db8640a73349e470180890036005c9cc84f8a77f3abc9df8b40a78b3abc3ba88cf15ce0fcc55e53c3851e073a9dfc817168d4e6e5e68b3ca5fb49e49cd877b1c064bf29cdd279277e153c263842d27364bf400982ef086a004c76381d10f6a4e1a9e0c8f711654efe00d84fb09ee1dec2d192fda5fa4e6e0ce81950d714bf60098c5105ce073a93cc8c527364bf42ad854f09e613bc045808d08d611a421a808b002e19049db9279277a4efc389870b27824eea9dfc641277a19949e093bf0fe14f0600b8221076e04141c153bf8fda4eec47b9176a77b4ebc06d81ef00cd49e668592790bae1ae29dbc15f027d4bf604588c5011a11ac234939b086a4edc3bd84f5275e4ee497e870b253e1fa49dd52fd8116023423593b908d2005c97e929f808a4a7a97ec08d011611a421a87e9277617dc47b874717c212242eb88b2a53f1fd494f83b7039e4bf413953bba0d22f3457453b9811a022c00b822f039e49e41498061027e1ae42e985d71a154ede04588c50036005c21a84f900c6168c09f9394a73f0c9c63c539b918a0234045801b086a4e6c9cf857b0b96175427b855b0fba1f9c23493b5974e12363a0848d0e854ece58d8609164d4ec63aa8b18a753)))))) (q (q (q (q (ReplayFast.packedGroup 6 0x40a467e9443955a41e45b5538b81be11f24e6c435276a1b64033801b00321aec9c594430e6a1cc439989cd113219b40cc837908d20c64255945187ca513e4688aed163a2b0c548832719c9510e00d8665139b121ca2188d107ca501418c845d1399121e56f8add090e19c4570538b886a037c9c5544b99fe510e58e8b0f16524eee3388d52a7170d7c67f938aa76b1bd49dd816f82da05ba242c48101361214a2186d3086a4ed45d354478116512a9dac7df0da618ec3bd8435276a511aa21c09b090a12043bd87e90fb61b4c31d843527764ed636e86d30d760d7c1f29442a7532b840778a7ca69746d49a5448589021dec04d8cc91d96153c2ac87dd0fd61f9c4608484890f2b7c9d5862a890b16bca278465275205b437a8665090a50e48da8358890b12142438748a7534ea435d8435098e19949da544f8b5e513c0b686f528a24ebc070545191f61d240c79256a89f21d421a8ba70db2513c22e845f28a1514e33f867315094f2e9e588e91f8233f4a1454518d5e11f42ef926321ca4012a27c8fb0e92063c0d9416f82de0d7a9dad28d11a20f941af944f1dd619cc9da544f9db23bac6a993b5a76a0fcc56f5449833250260ca80bb010550161f983ed156140a65768ad9168a40a455553db95ce308c57c538d8cca156c2d784ff0c6a1992982d1b506b5120621a8c0f0901226617793048903120404d85af210e502493f863b0da610d4263889909ca4e345d393970fca41a49ed91b5280a11ac8c68199032a11f405d87b303de00d2a02d40506b54f6e2348465011606640ca88791a1602ec516538da81222642ac809b0b5e1ed436e86d3090249fc31d87e10fda51249ea91b527b611ac045887b271a0d6a9edc5af086a4f6c8da91f0a89310d447e94449133026c2d7908728121ed426386dd0da6120493f863b086a41b427c801b11324e54303808b08d211aca2487e3289b2f3459b5449a7fe4f5244cc2970d76512444c8b391676366c59a4899886a0c6460288990bbe480c3f187b308be08caa24c4350f6a11a423288fd011651143f787f710f208a43d95445980a22cc15c82bb062e0d7c9ead06915ce2bb49c3d40b1865120604d85af210e502436e927f0da6131c04682ef05d60b9c1709395090213943d98899886a1ed43f78899270e40bc0e894448903026ca0486d3011a4e542d7908724fe1b7435d84c709f20b9c17582ef0f6a513423294490f6a10d450287e1205e4e6c24093d52575513617082eb05de117447e88b328922812a25c08d08d551263d9937c940b4efc502544391a22ceaa04c8c1281150de18c93e2a86b354c58b5409886a303c263809b0b5e4f3427f855b0cca1aec93c8a0d0fc2233421a93c791d2207c9c25279963a2ca45d1c6090ce618aa506d3bf119928164668ba2938b471c1af448d95a60e74545409b918a026a16aca01140a273c50689c48137230421a8c0f05aa1dec04d848d09ea49e427693c72886502423580851b1a13cc0468e03086a1ae4090942d0fbe50d4a1b5409886a303c3bd84f5001610d4a0493cb11d23f4c7e054098ef613d4005845d09da4f1c21a87df283e021ca2394090c7250b409086b90176175c2e9932ca88f41a443f8aeaa8870b54246809b0ef610d43da87e90fb6510c60794469b1b46d46c65447a78e11ac0468e03086a4bdc35c8639024211f463c5443886a303ca21400b8766002c1ac544589020b12a21c2d50fb6026c9e3877b086a5084a1f544196522d149c88b0ea87f23a483c8bcd168a3f4e5e68fd315d150f63fe83d2a8772b645a28df1155550e6a1c93b5156d50e670490e527564f865e78ae8a76b2abc5568ab527c22afa246c2d501364ed49c793c708d60234701877b086a1ae409093b708fa50cca1c848d286b50ec3f58c75286950ee3fa854f286950e670186b902421ed43f48c7991d241e470491e318f24e2a8f1cae923c62a5aa1acfc50cd9507e43c9202a76b4e3c04d845d278e0b543bd84352842507ca199435276a1ae4090848d891a1faca1bd42b26e1123621a87f5174e156c2ac848ca76b10d470185cb285e156c9da5435a8661f9c3f493bb11ee3a542d485f7002a13daa19c7db0fba1f7ca1786b9024250b2a18c6770ce62c02a16d41b11d23efc9cf942390aa2baaa0fc2d50ef64f1c04d92792842117421a941f28464e94a1681210d7250be2d184c109ed50b69e5942b91d23f049cf942995d22164575542781fe00cc34884bf0cc9508e16a877b278e026c93c942108ba10d43f387e928464eec2fb88f70e8e12240d884852782477c2eb9425a4361ae2a11d21718ea19b2a10d3af0766168c1ae93b70d71507e9e3843525d250763368caf86fa32baa0dcaed155643545614eeb959a3bac54f455d96722cdc568855d154550668da835ea82f036406b842b058a019aa0acae121ca2adaa09c905168d026e9c7809aa63335f41c1409ba78e11a40468e0324f20b8417382eb05de119416a877b086a131c3da86930d72230409093b72632190430e84ed09e613d43378085017204e41c1806707120a6416283e501364fe43d9938b1f9b0f944678cff13ee16747f7815508ee4f9a04dd10301362cec4678fcd282320645754fcd919e3f341eb540d96222c0458c8c8516352e6e9d58ae1173629f298cc46505aa49e421a8469011a0bbc1758e030d72) (ReplayFast.packedGroup 6 0x153c27e84c70f6a525c00b9494a92f01943fb854f0fe2131c3da81ff06be4f3c9ff93d8a92b1ecc9df8a2d03920d7c73193e4a9272b6c2208ac4a9231c34454548f93e2129aa46c1af2169522e1f983d8a91319a405a8dc8a90f0f041bf53eda76e0d7a910ce092441225e1c0837f006608ac90b4237918208da24dc44b159508de04d84c70f6a08dc37b889727da156c2ac87e128fa131ca35870d0e161bdc24d50ed91ee0c4c876449ba66623dc85a90ed09360c4ca41d21707014fb611b88970136131c27c806527da520aa42ca850cee2a02a41c6f70f6a4cbaa39c87306264f029f6c7090e161c349f687f30dee33ec90b8311044a3aa400b8295194e0bc29f6d3ed1d6700447598e93070d4fb6439823127d9225e11b809b0f6a225c3f09472a8ff18bc3048b231d722ca2999c8eb11ce4ccca3354738dee131c47394632071225e26388970fc651caa3ed4811c2e23aaa39c7b527d31bdc473938526673ae481c48978f6a131c37b87f3112e4cbe4758e1726272bb42258ad89c2f4e242259472912f13ec44b868f0e261c5432f932f070e38dc01a48978d5a190444b93d501b23aa471b8e16912f1c4c38a932f1b9208bc71b8663262508de11b84c70f6a225c2d78cc50c7651ac27c945b0fc24df49ea941903a21dc459a4897846e026c263889711ee22a483684f909f64fa435c80630b1216a4090921b28f651d433787b526661f8c9c98eb929014cce99993fd95da2b645948a91065a112c7698b92a6673b4c4fb947c9153156c2ac8740912f131c3da88a9112e1f843f693a526fa3b4c8f1943b27120cb42258dab1e1e22fc3278eea912f22a444b84c70f6a41b427c86b900c6162490d93330fc64ff433789f729020484725947ea9032bb45a28a6915b151fe18d858928fe4d44250838928f951fe9c48c7b07720f940618e3d15cd4ff63da937d0d72018c90d812100ca190497b8667016e02240c5808305264e4c3b881d1039e099c89983e526a2030c5768e3d15b14cce83686b90242131c3da93fd0d1e19bc4fb866d0a023b4ca3e8b0f26662aaaa3ed38928ca51ce75c8ae6a7134e245695465865a112c71e8b6b1e1e465c80c8c3f07ee2e040158b72a7fb1fcc83684c70f6a4bdc333808b27f24f6676993d91d722bb46518ad8a7b32b9c6518ad2a7133b4475848a9912e1ed49f4855b0fda13bc32093d5182a4ef406c8032912f131c3da84fd09f610b403187e10fda1ae490d93d5182a518ca1d423781364e24a3584c70f6a51cc9fe855b0a9e15643f087ed0e861d048148897115208dc7ee93d91d72519a11bc4fd085a019435c8be10bbe062c00b8011046e0a5417853fda8d6131c3da906d09f213ec35c80630b524f3c090921b28ea51ec31c8e6b0fc64e4c75c8aed168a218c71d4e6b877e0d6c76d93fd1d7e39aca328aab23ce2b0a735ce6b280a38f2a3dc6b90e86062c97b54758d063122a39c7b5098e4fa42ad85590fc21fb43a1937d28e63f749ec94670ee23ae4a3a940aa8cf2b9c21d8af89fbb190406c8be128ce3f72a39c4fd085a018c35c944d831606caa22caa715d2137c55f53e9a0da13e435c80630b52486c1c3838104ce1fcc71b87a50f4608c401a85df027a00429c4c7b5288a4e243f087ed23c63afca265389a88a4e243da84c709f213ec03180650b5216bc9e793e90fc64e4c75c8b3aa7d341b435c87b5098e4fa43f9947b0c720d7c0e881ff0392005c09f808b27da51cc602547ba7d24bdc04483bf27060d6460281d128e73afc8e68ae6a88b026ca22945b00c6168c2d794718d72486c67d5445a7121ed447e809b28e2156c2ac87e127aa51cc35d8cc50c7649fca22946128f32bb4a3ac43b15fd51cea39864101b60364a3a947795da2d148898afea8eb131ca3b8e0301160414a3a54778d72486ca3ac387040a3ae468a8b3ca8e7131c27e842d00c61ae490d8387040a518c5a08b4510c64d3aa38c09b20da13e43f9806300ca16a42d786b924360e1c3d1823127054e263da84c701364e9483684f909f6018c2d793cf0d72486c333866d0c721404a3894730fc62cec9be8e392712239475f879715d151ce9f483bf06b551c69d284f900c641b42d786b9243633ec83684f90fe6018c2d786b9243619b43d28386a8df0774561546d802204faa35c6d3198951a600b81fea0532bb45558ad915fe0e6c21b9028a8cf022c701546595ce2be49838abca8c73ae459a54619b6a4f6a782c8551e09517e38585de8137231404d545d90322bf29bcd37917464dcaa2dc7e90fda13e2a2cc74f1645515e5e6882510d63d0a502d37d140951560cc9216a897206456b541d958a2a5c5578ae915c229f41088998a76b2e8ca0a4ecb8c6a3b2a4e6c39b1721119636c806681371194356809a8deb2c743048b28890b1c24240c16f0de91196240809b090a006425f84e709da27342324c4795be439455a446591821dec2638465188e4ed29e5ccfd2777338c56053b591821aec21a93ca988f1aec26387df090e19b40cc8c47231a511c9c5cc510f65311e26386bb188e121e243941521ca2ad49dd8ab2988f10d4a0e44658d7605bc623938b08c9311e7b8944b0cda0de46234f7181be0d7a4e6c48501360064460848109da139c25f877b0b5e1aec21a84c70fd21f6c9da86d9139a11949c594551ee219b2a2aced9090e)) (q (ReplayFast.packedGroup 6 0xe041c481cd040a1dec26387b5114e345459b48a78c3a1f6c3f387b50d261c346658be11c3e0a6489988ab114e0b147e68744a2670a64386861d0f6a1a4c89993d125763f363378d15168a4e847e654c78116380c9b0852f1826022427b80650b520a4ca638239039e020c09e86b90dee535647388631d65531e9b094c729a6305496254d391ee44caa63c08900ca022c43d93830e1a1ae40c594bb8d1a1d0aa52cd1527432ba421d8afa856b022c701936101ba026c9d084f3056a1f7c297947599f6304c9f2cf05294a2daca565361833652ea15ac08b1c06026c06e93a109e613d43bd87f529a64f949b087150d72332c09e819300ce020c33694750f4a23e4a6682b5039d4d8627987f501161dec3da93f926c252d65728ed319462b429b0c08b09e613d4301861d098e1a4ca5a866f177e506c4fb942315ba2bac42a881926c1508e87294c6a7cb1fd400593e526221c5408087a50cd94f963fa808b011221e470193f927ca04f435c86f70e1a239c8349422a9a7037404d93a109e6022c70184f50c06534aa48c44115b54e860458e03274252443ef87eb0a5e13dc2d494d329aa535c5d394a529b3112c57254d5811614bc38694b50d72064ca6a54d78e2a19b4a5dc1930d7152469d0808b1c0602243bd84c7292213dc03285a90526534ca6b94bb0dee1c5475e8b9aa9771ed4044806505261fd435c813d0326020c0e787a50cda3a9c4fb88f90112019418f85890242062c254838927fb52ec9fe54d78fea1c34a5a86b9027a064c04181cf0f4a5356336868ca98f3efca6354d391f644cca68cb39296f2154a6551338e1a44cc35c5491a742022c70180890ef6156c2ac87dd09e208e4a4894b511f252dca6686f720db41b447354cd8d72332c09e818b00ce020c25382b1039d524647d9490a74302243bd94cd0fd64e8404180fb19f55336044877b299a534427b93a100c6020c09e80fb0176305407054d18ef6156c2ac84f1296a4ebc96254cd8116380c044877b299a4e84041813d0d721bdc3868af7190e533e4828aeaa99b23ec3ee9491a92252caa65caf71b8a2b92a63d0e5298d44ce0c5874684df44cc13784a6a9930fcca63cb6b15595316196839b1e21530e0198035003d3e567ca8afca9830e8c80f54bf8c82495c3a554bd876a0d62a5dcae528ca2b42a5ccd091fdd52de3f584f1236a4b12a5ac70d230152ce5d394b195ee52be21d8ae4a95b2b745748ae1190a2baaa55cb251ab62a32a29c88d054e221a732d4531cc9364e57d8d93154d52a6285879ca94f0ff456d54a595922b5c56a8c851599528e13184a09dd72b845668af3086e3baaa50c13f00c6057427b949f8ab615643a1549d96fa2cda681c16b1a05526e58e8b291586309454840dd91820372a4cd2ef03c14e6631781590c553b1e9cc8aa4945b480c7638a2c97372e6c562547b816a00caa36c3bf143951ae1dc835ca8070e441d48a7aa79b2b9c5b58ad2a0db3acc42c8ad71b562baa759cae91b562b521abc0112422481c0098356940b2b5ca018ac08d6707a40e744fb827a020a11bceb3044a4f741c340dd846e026c26387b501ba1acc27d8a0520da1f949e987e526fa15642ad93bf28f615b4782880aa78b07d41ac506d8c3a131c34984f90b5241b433786390b124efc3da89f726d24f3446688cf278a056c1548feea89b23eca268746a0db1fbc836947b0dee1c343858709283e4fe411393f1994e1eca502c4fb098e28142ad87e527e21902a15c289039d4fc65d39397089610ec9f892b515aa4c4c9f9cad31fd62b5a95accfb19a202d495a53f195f6519c57f93d99fd62bf2502c4c7140a1bdc9b487ef277e4e5c75e8da125d64d56a0288ce940b13e403184c70fde41b427d86b92436281431c87ef26aa4d9c9e6d3f1279e0d6c136835e940b1ae432092f70cce02dc045808927f2020c43c82230f6513ee27d87e509fa018c21684c7140a4f349e9c6f71e254f363f2887526fa156c9e6842d27a64efc26387b511521d0c2ef86b927a223ec0d7849d093251b4090921b016e44dc1ad93d90eda2d029ecce17285528165028f158dee3c52502c6b9174e4e5c90d844b19f62b42359c6bb0b5e13e43f28a0481bb08dc04d93d90fee15642a7855b0fe2131c35993f328d6421406e87b3292a51ec37b8709292e0e1c05a8ea881bb1fc43fb84c70f6a526c2ac855b28f622a43a18e0311f606c424e808d01ba005c05a838104654fce9f986b38fee4f6427785590ab61fc4a4c946b210a036c06c80670d661e8ca4a947b0e1621e4174808503de073aa4ac5d71c051ace2ac854f0ab628b4a4a81ef0d6622a43a188fb093a12641ac5499898e4dda9f2cd0b14594f663f893e50f46214427e8cc51836018c21687f70a9e1fc426387b50d72486c1c393d8a7cb13f40318cc50fee153c3f884c70f6a1ecc9f293f3293a1bdc386870b2932480aa4ec42d0fee15642a7855b0fe2131c3da88a90d721d0c47d921b093a0e049ec53f3898e4fca9f2c4fd00ca1fc43fb854f0f6602842168cc50ab2156c26387b527ca124ca4a80b70d72526e37b870d0e16507ca4cc231265d52565168ec727a21c34385801289270d741af93cf092612443a553e58fee153c3f893bf098e1ed4a4a9499016a4f949ec93972106305457b549989fa018c06f54979d7a4e5aa4ac7f10fee) (q (ReplayFast.packedGroup 6 0x124c9db86b90e160c8c1d9948306264f049068ec928f60e12191c6f7056b239c475829590c64e82005c13d01ba026c00582b506460a546c5849d1c434b143ef8d8d9e0a23a4a6c8ad0893b12743bd84f51b1a040c75e86f7177e199a6c5c7090d064bdc70185d30cc9127627a877b11f612743ef929f0e121a0c6c5449d8c3a1ed43498f07077e38e437b835d0c7249b214ac323056a1dec3da942f09ee018c24e82950fbe388438486b902424edc90d946b0cda1404782948125422bac56b94c91c794a865fd881924df2ba489c8abe852b13dc03182951c4349bc39f47a19c9a2b5a39fd42f0d72486c39f42958fea13dc0328063285e1ed438486b9276e486ca50866d002e1e943d092e9052a0bc41798e212836332c42a92e29c430d74247835e893b16a4031942f0ef64f3c24e8e210fbe4a7e7828e3b11d252445684e21a85e4b145a8ce390dee4fb435c449d8e12513435c4323856a2d447108323056a1dec3da87f5093a18743498f0724de2efc97b8e030ba652d224ec2b506461dec3da861d0d263c1c937849c9e0f506c6658855218a229a24ec4f51b1a2efc8da92f71b164d5c2e58743093a0d625a8c2b51c420ad427b8589285e1dec26387b51e0e2d444fb8ebd0dee1ae409093b7251a4ff2783cf0724df1bdc75ecebd299d3c1e3da84c70ef60ad43fa84f70b5250bc35c93b70926311ca0d84871996508ca1988190d92215486288e7141e2b7454b81871e0d124e3468492a17302f41af4323856a1dec3da83231c431f7c9f24d8b8e8242e497b43239c4213d4a688239098e49bc6c58322a4df178430185cb25ee19bc9804d8b91f61d0431c8d8a9c4313dc2d494d111f608e474a4323a836332ca0e881915b62d9c55742b58fba3c1415a8c1b27490ad615a84f109e61f743f59439236a1dec3da855d28723c142ac855b0f6a399476988e70dee22a43a191e316d6068424e8ad715aa2b3453d83611b2a194c96d42b58fba23eca5993d3115108e637b8e38801704f406e877b0136002c11c82b50fea0c8c71083b71472530c816929e9c431fd411e8363098e1ed447d8cfb01fe00cc0db8f051c423a9c47389f711d24e840c38d1517f600b416b82190b8a49ba710d1030e121a0c35ad2570e890c8ea1784f700c61ad43fa42b58ef6026c15a80ff00664ee4701941f1d9228b4331866125ee4e9a15ac2b51c420e1a11cc7dd27a64e92005c13d01ba1dec04d87b504720c8c3ef92a109ea4b2400592b50c82131c3498cd1040a4dc49b78fcd22720fcc413866f0c3a27dc9b8936f11a2233c2ce8fcd29720ea49aec819151d4b2678284c711f633ec11b94cb0e164b249ee86b8a5933c143da856d0b9652fc3a3866f0366051c4fb937111ce23a49d087551a2a2fec40582d71efe20944138b82846f380c11b9394a54350bc27b80630d6b3c14473849f8dee51c2191c239027a03743bd809b093e13d4191800b258a037404d877b027a08e424f84f50646002c66587f52836187426387b50d261ad49e893b928f6190433789f7114d332e57590e51581229e40c8e4d19c62154444888702b616549af46b78dee1ae235ac4c70f6a38dc15a8381070e507c3d287a3006a1c2c35a85e10b964bdc33788a710aa386a35ac70b0bbe1adc05d863919961d02191c0dd01361dec09e8239093e13d43fa935d0c0e0c8c35a93b928f64b2235ace030e3a507c35c8231254202e605c8032864738dc15a8323283e0a5c0438387282e1e943d180bb0d6e1ad42ef535d91f6037404d877b027a08e424f861d0fea131c3da869327064f4438593b9010e51ec05c86410d7219bca4a85d30b961ecc3a3837b03660d740a3941b26020264a0e8aeb155e462c42a881926b95076a0290e5119e4fe640c8ac0a7a31fd470193f9283e08c43d9885127ba4e5660d86b8a707037404d877b027a08e424f84f50fea131c3da8e37056a0c8ca0f82970e16021c1c394170f4a1e8c32080bb0cde1adc2ef85e12603229c42a88e9110e2064a3c48a7961a2aa47be8a8e893f1fd4453849f258a0ecc60a942106ba1c742ec930128f5127e27b85a900c650bc3fa849f24361ae437b870b27f2507c938c23127e1127e15a849f283e1c2c1c0868d199712743a148a789ee23ec9e794d109ee16a4031942f0fea127c90d86b90e164fe4a0f82310f660ba40e7947b06be521a24fc2b5283e1c2c74a42b584620e1a11cc13d01ba1dec2ad855909e61f743f584f110ea08e49d78f0511ce1bdc96285590a9e156c04d82b511521ae43a185df2942057424e8499093e004405c8067070a0b9416242b58ab2156c701808d0baa22a43a181b1093a126424f8067058a0a5c00b81cd020a0e1211cc8fb29664f4c3a0413d81ba1dec04d87b50116022470182b50fce1f6c3f494c709ea229c11c813d199644ce59b92711a29332e38688f7035e534ca6688ab236a0ef4254413d8112037415a87e90fb6022c70193610fce14bc60987b501361deca6388a710f604f435c870d272a4e0c47e88b305764a54834941c827b022411c8121027a020c0e792b3252a31e475f91e2914f022c70184f50fb61fa43f393610ef6026c26387b5070e0814453800b199641a47e6cd1515d1332e38688f7035e534c3a285e10cde34545858aa71efa2a32453c0890fb61fa40458e0326c2026c1c38235002e) (ReplayFast.packedGroup 6 0x2f8425f809b098e1ed43bd84e709da1f6c3f48a21098e026ca1080190036130425f8237118a1dec27384ed09d61f6c3f4823911821ae40908be10f6a1a4c8688089026a4d8414b823500ce0e1ca1d8c791e0e0f9446791e31d7e0f5c3fe8e3a9e0f0b1495d8f0698f31ed423688f71e2a1d148da866f18f223944fb91e316d64b22868c1210f6a27449db8f1506be3b6ca07929f052a4e8474f90d115c108e646086b917c21ed411c8a218cda19949b0866f13a24edc081835f1e2a0f041bf8205294a288278ac8f7094e3c1e455874684731a4c15a87b508da23dc11c8745236a19bca6d4239a84a23dc45584a6846f2304462942101363c1c78a82390dee130400c84c70e161c243868015046e4cbca4b4237898e1fc47828237292d08e637b877b09d608e478987df29a21bdc97b423989d61dec37b84c100321c2c384870d002a3c4c3ef92f704724cbe1188ecb070d4bdea6693af1d793c1e97b9421118a3c1c04d87b5265e131c60793d5a8ce3ae4a3c532f8dee12fc00c84c70f6a4fa43f1932f0e261c54a6b532f8dee4f549978ea918294fa63da84c727d14dc6a429440a667167446752f7a842231478386f70032026c26387b50e161c3400a92f70ab21f84999870d0e121c2c37b88f7062622cc9068105070e51f297bd421118a3c1c25f84c725ee1c3437b87b529b21ed499952f7a8422314783809b0e161c3400a86f7097e131c3da94d90f6a1fcc916947c9e0f1bdc04d84c70f6a1dec27384eb0fb61fa478382b529aa4ebc97b4f078dee0ad4a3f870d002a1bdc18993710e5a3c1a9b8c70d08da1c2437b8693299e46d447394db10c64dc2a6dc8e713ee23ac964886308962ba26c3cd871595536637b870b29af00544399031265d533e47b870b094e0c4c00a54cd920a332aa63cab503ba2a72a5fc8e711d6218ca1154b991d6241493954b58cf62c1a5aacb55072e0e6c54c54b38cee2bcaa53c5cf0bba22caa50c31d116552564318aa6a90b3ae49c9547f8dee1c2c79a5471864a3392a37d1cd1d62207ca1f546ba77208b40095465851a073aa26c325179d511660d8740a87f51bc555543990aa2d1a939d27315ad509647b8e94a8472bec2208ad49a873934671881902b62224406880f054a1d6c6a15421918a002aa0ecad315f211049cd5417903e2be29fec0ef1c654f769c288e6a7a3004c11593b8a7872c5c591867328fd4ee69e18012a6e32c2c33b8b24a6bf4dc47268b389d974d840824ead811a3ab21abc085010e020c1ab4cc988964e6a242c44b15a10376a1286668017230406e848500161f7466486d30c761f7c2d7877b26be1b4c3ed86bb22ea2cea242c00b0b5e03743bd84850fce1fa4664863b0d761b4c76553b58a022fea9d3d35715d93b2e765935fa8324b12242c00b0b5e1aec06e877b090a33243fa863b0da64d7a9cacb4728f22fd29afcecb26962cec980d30111a13b2e59d8cff06be4d5a242cecb0b5e1aec3bd84c70a9e13cc3f5935f090a199437b870920d22ba46bc8aea890b12149d2535fa4f24d7c9c18c2326de4ebca0c80bd1cca18cc58c8b1b1eb62b2a9c1cadf17462b829b7caf117462bca9afd3b5188d4d5e4689405155e373c56d530195760fcc572528da80a529c5575175919a20645758c2315f9002e460800aa24b3c7c6c5c03b034d1cfe56f8af1087639a2191cc8705ab3e54473413d9b8a2ac2005c0dd0ef61ed409e800b0fce1f6c3f4832305aa1cfc6c59175224a2cda8bad06923c5449639f886309ea239c37b91e317f638ec5df94190a0249ac335473fa2663b4c8f1873f18932c9456a8a8d16a303bc787473f97f62f34431844b11ce2b2437b917485ab0c8c06e800b0fd21f6c3f3813d0ef61ed416a84c7285e13dc031858916a2535437b873e96a31c2435c8121276e486c624866d0cde140494689f723c650eca328bfb15a90b5606e800b06461f6c3f487b522661ed406e800b0fb61fa419187e709ee16a4a17813d16a20b548f18ed904723afc35c8121281d2d4606e800b0fce1f6c19184f70b5204f416a84f7285e1dec9e78b508647037400587db0fd21f9c09e877b01360c8c8928d8b258a037400587e70fb61fa4191809b0ef604f48928d8b09ea1dec9d787db25694b6e572911315ed449627b91250dee1c24389852f25b64bde8348daf15d14b6e03190d307661a449e7866901fe3dc2892c4f700c650bc9d386b9243619b41c3852f011a08d2191c0dd0016449419152b58926532a892c7b5098e1f9c3ed87e90d261dec27a92b506c64494950846d13ee50fc964d445130f218c3aa8bfb1a2a239c01782d70b8a061c49189c3130e1c1c22a8b6d1536137c55951258c3a1fa43ed87e7098e1ed43499124a56b18749d79125a24a4a86a4286810cf22c0a892c9f7224a2fec68a8863179a00bc16b929f0a12239c0c389230a16270c383529f95ba10ec577512595d22a9c57d93a1151a0eb45a290ed87da420c61184771abe20940d28fee893b055423d432381ba002c3ed87e701361ed4a1784f700c60c8c79a86f7166e1ae490d849c8927218c59b432381ba002c3f384f70b5250bc3ed87e9027a1dec04d849306460b5647b8e950dee1c2c87682d49e0f329c9e042d58026004416a432389ee018ca178edb06461ed435c81212436503c9d0849d90c61d5489287988927)))) (q (q (ReplayFast.packedGroup 6 0x1c24332850119394d9e623941b282a18244748bcf078a39329afcccb10323c145258ae9152e2abc3aa888711ce23a40c38e4d19c6277c2ca90fc93fb020c4fe80850766520a7b8c0db1ee14aee48a89b125754d2e2dd8546a5930614964532f81c6191a981c3f3064e0f4a83ac3a720e94bde0c38a4b141e19243498a7d0d0200ec82b8f6d189614242a35057841e415a964c17b02394aee2a285470b2617a294ec70511dd49e60d28b72a4b30fd41fb83c71f023bf2899c3ed15f610d42278b3711ee0f941fa83f706b212947a181fb036216240334fd186721a4c8f1913324b229ac5178b0b15aa0cb41cd844b232e2dac1b69019233a08244aa81e51fa22b545b58a2f14d60cb4899839b232e46744b6886b089640641f683071d9e2a3292ccdf110c61d545fd8bcd1416291c5648e9f11ce277c284844f1ed945be3bb809aa2672a9c5348a9492671a4c7e98a73168a2bb4a1d886306c624ca7e9c69322ba0d8c7e98a43155e2afc83c89329fa745741b186931fa644cc8b78a3f10c624ce6e28932a2df137c5e64fd394962b745748a971f9a218c7e98bfb11ce3a7c28085c50a0a1bdc0c38ae10cca3ce4337832b0cda2f3c07180ab1e7629f28aed1e322ba2afc5568df1152545768ae9133a2662a9a8aec8631fa62dac26f8a94a267137c7e94c81919e2d145558aff19022d1a881c43521ef3c1447450ed961e142c594501d8ada204a7b8d27f0c893c566ca8b469e0f14245b144998e8212643a144658daa119209fc459027d39ae369863c8ce319c46764e2195560ec45484e178d1e18f2609ce0512da0c1a5f0d4b51629261e5518df115a1121e76d84869267261c5e646af864a35da356cd5f119d13fe5ef8f42890f4f9c4749079179a29ac517901f168908e65a28aab15fe2b648b78ac2824335fca2b400b9182026c11c81210b5e1aec26387b5118a1abc00584bf090e4e3427f86d31cd5121e00c85af0d76131c3bd87db0fba1f7c2768933090e05bc35680df283124ce25f866d0fb61f7c35d893309da1f7c3ee87db0ef612fc2d786bb23b64c0ca0c83bf06f61ecc428917528f223a2499d41b19c6332a27fc4c709fe1f849bc409b9182026a215cb1917462c9204dc7b5098e026c21581210d7616bc11c84ff274a399493c8eb9286a2c8a04dc8c1013512065748adb1a362b1204dc8c50016139c25f801b00321dec2158239024216bc35d809b098e12043fa893324f24e0c611936f27ca4ebc9e549338cda19945f08933284e3632499c5af0d761b6439a873300ce476c18a934b28a2129a240c42b118a002c3bd82390242026c3f484c70d76304c356801b0b5e120436c80671c2e0f944994e17863223dc25382c50e720a5c174902e982716bc00c84bf0cca2f8435d848118260f948da944e890316bc24092c498271b6439a873321ee019a5f0d4770d764d5c67f816f1ee12dfe54f8b25159a0844614493391a249e2356d2792706308c9b7455b8e72129a186c30d16fd130654e8211159510ae0908635047216bc260842b210e1992260c1210dba1aec3da842b118a002c2729441119a207c9c9442b89da5082137cb0b0cf62c6211cc6ad024108de2ee8878827f0c4c2534121a842026c26387b5046e230411c8121027e139c9f5413f8982230409088c500322f84263813f0fee4efc47c8b39296e09bc7319368827f048426088c10036231435c801917c212fc3bd84ed09d604fc336942726c210ac710413f91f22ce4a5b813f258a1f7c13783e526bd04fe8da842b06be04d406f4121803213045f0949f09821ae446088c5003212fc2638121027e022c04488790fee1fbc3d9825d203a4efc9b488cf07ca0d649b3413f8f6a131c46087ef0fee4edc9eb91031d9633ec09f88510f66407412e835d26cd04fe9b48e1711d1048626088c50d7200645f084bf098e13b4275855b0242022c9b08603182652ea090c7df11821dec09087b50d2604fc215814712661924a0d8c47285a332c42a88191c9a338c8628889110e239c36382a51896061c4e8d15d0e0d24ce46087df2836131c3da8487282a50cc62386090d8e19cc77294cd199627dc47288191c9a2224443909f054a42ea2adc8c10d722f8434987f50ab64d84a3a455b8fea1ed44e88f070c9219b4332866f0206156c47d92590b6e3c144fb8f1311d24e840c38d150e0e00b416b89329e0f3c1c47d868d0e893c1e3fa93e50ab70edca518cd08473508411b809b0472230426387b50ab639aea318b3a98f30ed41ad4a2186360edc250455b8982006c46286b900321ed43bd87db0fd24b14215808926c208d41c39132885727449f64239a8420064260823717c243442ad8237284200642608be121a2230411c86b90242006c46284bf01361a4c63c8089026a4d8414b8c1314421f8c78a868d21a219bc00d84c70f6a1874274863900ce39ac1f2842b143a0e244fb93d511d243b43a7876d1a721ff41eb8aec9cd7434433787b51e0e39ac0e88381071227dc94e91cd21db2b9c5a08af921da2a2a94ed1cd28cd3c56868866f098e1ed4a698f150bc216a48da946f154a2c247be8a8a944323042638a20a1a34a743a14c798d72048446088c517c2131c3da89d1276e04fc9eb8f15220601847658a210fc607fc735835f07820e02510c7b526e108e6a1084c1046e230446286b90032) (ReplayFast.packedGroup 6 0x3bf422284069fbb2cf49be87b50d263f74899c8c116893f7640f86f7145e29ac6198eb91b6a34e415481d50d7616640ad8e8900a634144b589a91eee2eb4408886b233a0a1c38283ed164a2cdc57d86870bfe23dc3a04f778b8245b21e2c3cb00aa1fcc3da88631fba0f1447388c1147e2aac25ccc331d7236d469c8bfb14ca2f34154859902b63fc21e2d37d0a6623045e68bfb10c64d3c1058211041e239c19c83c508da12e45238a731d970ecc06144b9830e1714108820f005a01ec4968989133a115425c915d117d0f163499133030e17140168f7f125a259c4ce84b9117e0f147658051050e3dda25cc5c50c9a12e4288516f87660dfa8aec335079a3ce425b8ba8a267293c6e288c514950f161e183c51a7251e2765c97512ce3b2a7eec8c100aa2a9443183cb0fe61ed4349913311ce1bdc59a85ff0d121b4c3a18fdd0c7944ce2998b171456299c431937d11ce2fec4ef906f179a17147bf8187131e3eb449688bf133a44cc8798f6ca2672c5c5a08005015214443248d4727861b1c26e50c78826238a1e5c8c1079505760c5815d036541c62ff86870e813f4619288be9d970cdc00285771016204c41182d0890f0b4440943cb80aa1ed4243846d079628dc5398b4516822aac81c8ac311ce4d3c10782111fa22fea1e5c48708da01543f987b51d960f2a7e6c6d322ed3b2e9be8fcd1d960d8c30e937d0a661a4c43190c71d7230cc6da8d39175a1664154815b20e226344cb89a100a601b48b650c790c6299c5158aa5157a239c5fd89df1fa32f342e2818709be322a1e5d37d07963f365538abf14da2cf21e5d37d10c623147e883cb1f993f46431937d1fa20f2e40f8eb9186636d469c880d298e502c1e58621179d3f4655e8b3515ce23dc2ff86870e12431c3a04fcd90c6299c5528abd162e2c8c69e86090ce6239c1958bdf0e0a34545fd850d1e713b2e462915c990b0774619448780aa4df43da8693090e32145398b45168251e457f8aab1e6240e45618d1517f650fc1e1844310ee447c2e28f7f0ee220844b38975095e0b442bb8ba89b7734541029486990b015464288631b763714a028af915323bec5584dbb80aa1ed424388c5270e519a642cabf15f6347459e493381c63052483c6830c79127e4839424852b038c08e412181c60e0a02ac8c1118a45bc3da8055024224cc3f58295077207e47e9878706ba0d644268025102a05ac2d38c85118a43dc7898435093d32163498dbb2416520214ac7b5024224cc3f588c1118a4d7c02a83b7052a321264ed31f15061a045804295918243dc21a8295168a2afc86d8b429267015446088c5024232743da92590fea14cc1d98f0521ee10d41bf82051f9a4e045be8b451032466a090c7e70fd221f402a88c1118a45bc3af87b502423f441d98fd3126640e48998ed524fe019c70f863d0c8a4f2c0f991df243651ec2be86b90cbe3b2a899c8c50f6a45bc02a87e90fce04843af88c110fa3f441d98fd312664bdc9b78a6b145e2a9c58c886b10d22cdc47b846527064b0c475913311a2233c36486c7104e3bf2961cb3716162c6433d86f725863a529c1c8f7076617f445585f7236a4bec25152c3945e29ac34986491eda2a341d892c2a6df218c49952f5a5f60e02961c03b25913f4e03292c299032b7433d8ade92671d7c46288c110fa3f441d988e711d21bdc21a8c1506fe24cc76a884924361e1c0fd81f324fe019c11a93cb0d7215f4042493391d210d41bf8205052a2a9c58590d325ea2a3214acf8d06fd048646088c50f6a24ca02ac8c1118a45bc02a81211e0a0a540fc878727064ae49e794bc852b1ed414a46b7875a0ebc53b4295918a230478282950d6e2b6c57f8afb10321d547828c81101a0f1c87b46b7918223143498f05052a241487b8dc528f24dbc54b429595d6371457e412180aa2304462916f0ebe1ed443e87e90fce3f4414a8787107a21247b88120852b07ec0f988c5024249fc7b8864500ce0d4c8ef921b28f615f435b82b482433f4c9fb88c1118a4bdc14a8e69187e218c5a28aa707da420c5de83ad104e048423b52f790c62ba27e9c8c51fa6371454c8afb1426293c5788aef0eaa277c8378bfb11d20ad42828f7f1f5a348c6904fd3918a2ba456d8a9715ba0eb44738e9f11d24bdc5704fd19fa250ea02ac8c1118a1ed47e987e90fd64d7c6428055102a3c146e28ab122722bfa02ac7eb0fd245bc3c3805504ba440c1bf4fd3918223143da8c9d090e1f9c7e99478a797036432253a595be3714578413d827a2aba9c6caeb16d62b5a9c1ce3b09014de675f8480a6e31b243638d04a33741fc86288cf119a221c1fb8595215342a48cd536f95d221645258fcd041e1d5440c8bfb19c6202c7bf8d2b096e163c4ba8576a6cf1d5c3cb52599e0a50ec750920b9e0a3c4c87b8b6b1416291c56b8ad528961d547268d2b24b13a865748a9724162b126ddca0f14962b745748aeb158a216444388e911ce45542f184531a863db2048d13901222f1a6a1c6770a1636ec7504c859e0a1a4c5078a4b15da2b745748aeb190a2064473888711d217942f181871a860b4c7b6535f8d264d7c782948129921e865b587a0a6bf3c145078a4b15da2b745748aeb158a321440c888711ce23a42f1845308a23db264ecf050f6a1fd4665941b22ba0d8c9af90e520d22afc84693670d0e)) (q (ReplayFast.packedGroup 6 0x44a674d1183a23442a3fd47f06b142fe85f8a9e8937126c56f54ef85720afc25354ed8ce62c6a85dc0cd217553ae0fd87869f372bc47cd8ab0a9d307e42df54e795fa29c457c485396462c9c8f58b2510a62c9a9b7c59926dd539655e874d157d538e0fa94bca9c3176c2eb84c5010d537e15b82929d4350a47504ebb8eaa3aeaa6eca4b22c5536e57383ed15f14f6e9ed88cd11a2487441483ed15f944260088013221226da982c3b926095366575908315f9535e58e8b291aba2b0aa6acadf098231045655263a00a0fcc93154d3963a19cc594545194d6514452954cf802600544db54cd90462842a5dc2f31e614f1657c908315cd4e565728b35103e482e8418af6a33706c43a34f7180c23dc2514c8bd145101564608054a177031402f50a99a42275a60ec67f162910ae55783a914f908ee17281cd04750f16a1188e880af2bec1d18abe80ab01541e2805716690f161e280570855229e19f877081374f140334057878a015404d8b3f167a2164473809b00aa0f143f887ef00ae30745918b41167a2cfc42c8a670a661ed434990bb157a2a2c453918b0e06299c58b920b148a357484f86c721522232453c61d114d42ee04d8055078a1fc43f78057183a2cf459f885921761a244629395233642149e693bd09ca03644db50bb967e2d045918703118a2b9c852907f241539ce06080b2983b1a1c3848b3d167e216447484350972199428d83b71472369c1ab4a098cfe2a2a25cc8c52799026e1e2809b097224145a144b9968a2d0c4148a2f14d61ed446688cf1e0a056c444888711d20a9484f85952175026e1e284b928820f1402a87ef01360f14a5a84b9168e21645398a370e9a01543f787f1047a282472185010b8a39cc60e53d580a626ec3674c1da94a1824382850d27aa23a445f82d7038630729ead1e916c5026e3a6809aa72b13bc8cd44b9878a3c4c1e28feb14de1ed425c5133966a10ae59b842b1675015e02b83c500aa2cdc59a842b118a4e52215cfeb1671015e1e288fb00aa1fbc3f8805708561bdc89994cd27aa35e459f53d58c3a08f434993d5288335e45a353d59fd629bc5198afd15820e8c473886d10de464480f89f3288144ce34486d3210a18f406d8559032110ae36988a92335015e1e280550fde14cc3da94bb0dee1c2421593d500ad10ae5a18b3d168a2bec215913280af2cfc5a08af91646216402b53d58e9a52d4a52925927da1d3447388eb1f2a21644378a6f168e20d49ea54cd96862cf45a28abf16d22beaa5dc3c511f601543f785330f6a53345a18b3d168a2c6457d8d9b0d761b1ca5d913390522c645178a6b164a18243398bdf13e6233c8558887111e2184237913311d553361e288fb00aa1fbc3da88c5299a2cfc5a08af915ce216461180570d7652ec59154cd918a0f1447d80550fde52d43a687b524b24e547f5919114ca29bc5758afd064629746e28c2310da1aec89994bb294953260b2816706b552ee34387410aa2199202bcb170c1219cc5ef805711ce23a4221920aa96f1b542fc8740a96b2c6c7f58b1ca94b2c9c7f58b28a94702ac068409b8136466aa4fcdcf0d7618fa691cf471a462de27c3c19d1f0d52163048acaa9072104a40c42111c551fe0e88bc4a0c70054831547da53611642534f5d9eba22faa3bc01701bd51d61dc81f504e50f1646083c4a7bb0edc6d38a3929853cc61f383a308e925fe5708327156d1206572832715750f16240805527ba120479887b500aa0f143f68481118a4df4a3a8a6b145e2c2c574881f1a6620d469c913907ee25faa3ac4811b5d51be30a88bea8c705546d14835906a1dbca2bc2a9119d3d4e7a98aaea8a302640498a5b0a16151aa20c3fd2881513e69988b905f151066e784451fde01ec0aa9326a86b0cfc31754338d9242029bcc31b077223dc8da84a29a6f18cc31580cd1a6d120602a83c50fda08f43da869326fa12045338a2b167a4e145848b411a2a2fec5e682d70b8a3dfc2828187125a259c4ba8be31a3e070410c844b05a2209c14f88ce890301549be83c50fda08f43da8693090228dc5398b45161e40e468a8bfb179a0b5c2e28f7f0a0a061c496896712ea2f8c68f81c10432112c1688823053a1dba240c05509020f12735c66f1cd63a9a937c415278912069be87b5118a120440f926f103e34e443184b9179a20341e38a4a89031ed440f8c331a7207441f294bd01860ee49bc848121064f9a6eac1d11ba950b647b8c0ca84f2ba46118afaa84323dc0d78c0ca81f08149a75405819204629fbd01f22bb110c8ae53ed90da143c3cb53eb86ca22fa9f4c095012e11e27f4c0111fd116e62dc8796a7cb17ec2da53d783aa09529ead19122b93e7e7cf88e9059a0b5c126442b96321364363842aa787038c08c48978766147c28d92fb1472225a9c3c40111a14e0e107886f03114dbe2ce876ca6bf20543b752c38daa16d26fac4011bea23428c8c83323224a0292cc02f005a1e6a718c2fb1c61482e58b8a2b14ce19cc89986c7286a47762cd88cc948b1014522519b8d1239aa04dc7b5098e35ec04d4f8585663e128aecbbd23b944ce382867316be2e0c7eec6c9228e234275cc4d910661db21e5cdc515cd0f161e580550fe61ed41e28aa7167a3f748998a2f14d60ce46198eb91b6a34e40ed859902b625fe489897f1a0a239c4758869233a) (q (ReplayFast.packedGroup 6 0x1fac93a5475a8ea019ab20c5190ac558fe3058609163d58f6113830f04f558ee12b87aeac7314842f68564a67346d499c8066ac6f07ac1108278ac6b14742d056339c8208a4907563187520cac05f8348ac5f30cc0eb88770e9e36d469c936f0676101445f89211e9e3fbab16c7dd0efd58ae2e885dd0e9158a61608066ac4f2b8c89c8ab8ac4b2b1489c8aacac4723c48bb56218e9e3f42b0fc3b924e958760bc817706dd586e1438810ac332bcc3398af0ac2f3e4c9e654138dee2304a0955e1857a0b0c2534a31802a28c281ad2171d2657820bac7df219505260ba81492069585653e9471155d584e41288271241584654c83b114fd45ce4179172a15742ac6f9560f834e11e2b06c301041a40d423c5541aa822c72b05c74f15f158267788af8ac0f20f445856058fb61ea260ecc1d151154f6a9e8b36aad70044ab55371825606ec1ec5199a0fe4dc48cc5603839a08cab00cd0d156957fe3a795f6abfb0a8c411876eabf73b0ca8242b385660a42afcc2ff103a2222afbc3251a7957d61149336abe7207417e8888abe30cb477855ef805e00ac3238a1eabdb1f4c3ea8a9aab7f43a4adf8b3ea1d31f5487455ebab3e2cfc3e68b0cab3f1f24acf55e995ba426457355e7966e1efc59c55e593de07dc03343698cb20da43cd41e192ae0782af1c3e9170557868028c011fd137fe0158dfeabbf420c56f55dd894612a494d91b50586059c21855db95b63ba455855d9966e1f0c58355d7ab4a2c2caeac7cd1679574e3aa95d1890222faae7cb171a722c72ae6c74f1a79502e56e940b0e9e3532ac7c7e52b1d572e5868cf5167d56aead58b0b0fa62d0aae4cb0321322c8aae3c319115d571608e8a3aab871f8402a55c19092370aadfc7cf15515636ac68afaa4f7009493d55bd968231845a2499996522a44561899915b14ab63f592aca49b500c9268a78ab771f74aa455b983e61e1aadbc74f168156d628e84c4ab672b043e48abcab63010c2b255af9582393456155ad847a4a52911cadd15ce488c57055ab8f7e1f0c586552d8a0214eca964d2d862a34b2ad4d5991585569e0f88780ab4b1ee43e18b08ab472d04561911f15555686ab18e030efe548caa7559f8fa62c22acecb470f922d02acdc3e5278b3b6c1a351eba77e47ac5d693c4a3d72d1c8f58b40ab332bb49838afeab2f138429f55958f9a1f3c54d559387fa0d1aac8c227266d563e11387acab1b2a345928ae9072a2b52ac5c52d2ac95626ab184c32ac94b4e9698a1cab0f20543bf93beab0b2bac6208ad6ab0708c43d6558199a6004aabfcaff08822b62abec5d90bba1ea2abdc8d110524bf2171c2e305be1eaaabcc2e505d21eaa6c3cd87162155de42a8b0caaeb152c3a155738f4e22c2ab8d56518a22eac3d5556f85de21e2ab6c85523d500d601a80370f5d55ae00a80132a8955a655e832515a5559e3d787a905da21e298bd317145955963d7920d0f51558e2eb85d30f5155863d585db0f5d557e4318b0aaa9b5534548555d8eaa2032aadcd41109155667688441282d555e15d88b6aaab006c795555395ce2ba45758feb15d90c2e185947caaa30594255554faa921dfc2d38066a90b521456654a5a94a2c92aa6ca8d151e3fac54553d9a7b22beaaa5cd7f08ed55263c282c10efd4fce9f98ad4a4672afc56192331579551e5158a6716e5551601b80330cd9550e1018ec8aa832b0c56c832515862b64548838f871e35daa9fc311044a09eaa9ecae515ee2b4450a8aa28f772d145a0874d0f75261e45b88ad05c60c723e3cb3715461f1c4c3400d963a2a445618b4115560034587553b8202485aa9cc8cf2a6f207c59a47bb8f762f12a9ac31104f554ce065811eaa6308140e88276a9230dbc7879490aa5f05b4070552d852a19b2909c46124250e2e1c58393152553e6a7c8ac092c30e2c4b0552b95a6205c56b552983ee1e02a93c331121152d6a5a8b18aa4b20ec724552380c60184426552180c207ec4f7551f8f0e002c3c053678a1a4d9a21ec43d21e5136e28684daaa3b1334289551b88820e2c80f54a5a94a2c8a9f9d3f315b14f669ec8af8aa332a2c6ad8ad29c2722d470988ae939f004400a8013139d545e2d68604aa2b17242dd888a887310e49834c698bf631a2416c82d03be2f0a8ccd07f2331350e3e18d429e771a0479d55138fb236a295ec60b25790b7620b82dca6b30dbc07980f126b130f62e48c3c9e0321a478050ab813242aa819c681206543e604b90f89dcf00bc7734c13812e304a96ac16d25a954363dc8a64a29f1f1c8a750d586724352a45c7592a19442600a9108a7071ef49c149fd810e27f299ec01b2679277e3aa89dea47723dc91d5475862a51d2a1bc841286d520e193948aa4ef16cc93b4be5874e2f92755c2311d5548b647994829eef1174916458d8b1a3ddaa88c3b3197145b62c6916ca3b718ec8ed402585860092a87c095012e11eaa86c85d04261e62a85c85b16bd54264338217185152aea558ad4aa0f22dc72786009a9f353c588550583f252f2a81c1f3235d54062d7877ea9ff0ae445b4d3183e62ed21cac32d072a34c2a7ec87b116900361d2800ca96b52d458b415f816e057c06f4b9d917a2e741ad54fb81963e3aa7cc817157953de42c8b46a9eb216459f54d7a9ae2a42518c013146153cea3d8a1ca9e30ae415d835ea99f) (ReplayFast.packedGroup 6 0x15d476e50358df638e2802c67715dd305e60b8f0e9fd314bc63a801926493f363f392609e0f3d640c84eeda99206ca749c839225137260e4823286cb2bec3e18ac7149e29fc95b8e9315ea4f9c6e483651a293a4e462949327cd37263e18755117e3d0430c8d1517f646247834d678c22182c579868515e1350e57f899315e128b6afa803504522d6c5d5819907052806015802d1ad2282a4fec8e705b623aa4fdc7eb18d919c630586fb0ce1273e73b8acc9107220c23d498b8b6218f20a2c4d7150100de90c8798806342645694023902e2c2200ac817162d004e0578f3a802300447498013002a485c5009207028a008c90880311fd2262c2cf94cf1402481c0098015002200dc98b87db283d26de4138403119d269e36388251199262e6a18023242228b421a89a700224014009801513fa0f0c500920700623fa401b898b10f244643da87db0fc226dc4e78d391b6a30cc3a78d3302b6076c8b149a780623fa400a80130022269c6a1843509be112c80289fd13f5350e00a8011002628049038037227623a2692c4df11d133de1a4834502ae0ab48b840239a4a00c47f48011002a004c67b92050046401447484df234134964288a2d802200540098a01240e00dc5164cf780223a4c0098015242e28049038145828a21449014145828a23a2500c0150026004490b8e93140227ec6928bcc94c300ec95d4a59842228c6638886d0b8a1e72500c0311fd227563e28df0939722ec194832b12123ce44ed892c936b22f445c87c51aea23944e646af8d1243821b3c21107361f143cc88bb06e20db40c187570f3a41bc6a180ef01e243cc5bc90b720ad0d5e3a79650856326d42ce8d050d960aac67b4031856221fc5e68a310062481a158c01d240a00540098011242e3a4c0a2c43508825a32018c013002a004401b8e930fc630143d64027856209da00ed063002a0074013803125c9007601392e5028a28c418d80150026004400e94cf0fd21abc50086831b91007601392e50e1229840a28a3111ee00744e7823d2d220054009801106ae1a0c39489cb1402135c305908b200a40d4a168d67185d0d5e01392e5002a004c0088dc8828b009c9728015002600440a28c1b2ad500c600980112a8900760098015002200dc01892171d261a1c33586f717a6481c1ab8d7900390d5e2ff87ed0ad1009e00a80130022009c1ab89d506ce481c43d89a3003a410c6bc49a386361fb472a436780260054008835713aa0d9c7764357804e004c00a8011006e00c474988c914b20d5c1b387e50f5a268c42888e70dee21e418d88f70bfe26bc7e688b70b6213f21abc357063623dc2ff87ed29f9296601387eb0026005400880371d265a3c37d89a3211a280435782f30636007443c88550f5a4b8c3df9206804f004c00a8011006e3a4c4e7969d06ce268c460921129861c14381931500260054008898b0062009c74989b70f9a29643f1831b268e1abc1dc962f20092966236823d242e005400980112212233c52c89fb18a6016c9314a59a212233c00a8013002226dc00e8d9b02b61f344c5802722aa2d7c702897712da296436580510bca413a52cd109119e00540098011136e5a4400e8d9b02b6182417c8015002600444db87cd1316009c00e910922aa233c52c8f96a98700440098015006e239c89dc85114590d9e37d86112d22004c00a8011006e262c0138e9317be30c44738433086a060c42882db29861eb45af913b0fbe0d9c4db569d939e481cb4dc50b2d331f0c5fd46af802a004c00880311d2609ec13b838907720edc0e8900522761abc4e5443d86e20dcc198832f08795a5e1928bc8ad2b17e473e56938bfe158ab48c66f0026005400889cb0cf23724972568f9d2636bc473920710a21eb27e1c66f0c79184e3098fc2ad1b0e1c4fd568b8d0e148c33556898b5216bc3a34e8f8dc23a3ab3ecbd701b64822978ce132cfa4bc2b43c66303365592b42d57d2aca066c3345683819218b2b40c3e519bd49a693487aea4bf239c37b8c4ea4bb22f41d48346806b2d6c29482290fbe5584afa925f006a38dc92e953aac9f1d043a4816903654af63e78c328fff0ee4937433d8c16337c466862b055a055c2cd8d051226014c49d89970ffe4af4067833d1f86593a95ec005015244b426e47ff8c1618ac264964f019e02a405388bf0ffe4af2b27cb8d2c9e2de2b3fc6fb1af159f630080650639578e1f595e29c572bdc5518a89075638aa969ca1d016a4b4ab3dc9b123c91f465918a9f160651643e8560b8882582a8f7cac723de2b6272ece5d2c7e2c42a49cebf292559e65738d3915d93b467688ad8acef31049d48372aceb2cb440f8b32ace735bc58f5671a38a18bcb37cb0f09ae2d02b36cacb1a9e0dcab35c5fd130d1f4626b87d10ed959a6567844115e93976b1f8e5ca22f139c28e8dcb222d599e57f86bf15e1599675f8c4099870b8c6615117a22e5812b31c08d0639598620b83e2acbf0844284885b0f3920ae3348665033620aab2ece3b292623a2415d26b0206190400c86eb09f10276415809cacb707ec03356598036595e0e48f08acab20e46e156538a0a14245b05215a42a2ceab28c3251775593e1948db6ac9b153427b852d0c7243fab25d5630b0149e623a847705ea49e2b24cc5b16b6591e22f8baaac8b147427385649c93019c60f8e48ac87))))) (q (q (q (ReplayFast.packedGroup 6 0x7cca81878509ea4b943d487ab0a5608bc111822d0022180c1df8711283206bc31d8742a5cb3b2411b88790bb6199290bc01b09da485a27eca8f0cfe2c6a175cc1d1cca4b9433786690cca1bdc0cd870f05d60044938810285d73274a0f87e51cca19bc972866901fe19940cd8019264a005ca10866901fe010c332819b003202d49928017262e53cc1af83bf03fe019415c84fd0ac6173c302872b0e5a004425382eb05de1ecaa10c6650cd2066c98b86f729e60efc2068ebca83f19bc9728e6527975a1433253258fc24bea98bc7dd25f54c1616081fea5f755f4ab252f38fbe49d2972ce650a463272902d20516594a964678b32a53b088c0e7528384d658ea931c3b906b5497e3d4825d0f65486622d8010a42f4c843d494e12acd463613584aa9b7b107c1dc881511ae485c65c835901aa02d45eb930b118636f48c6921909460c3c12b923f8f56558443c5219831e511cab8518d8956129412b918d0f55485e20f83b906b6235c20f808501be059490b8c0d0fbe38d290bc41f07720d6c93a80df1c6a53246064dbd83f207443da8dbd2c2d484656b839d151d481e33686670a461a42902c7c91661381e0ce8e06a3a71d3cb0b40858772205404385b10b4e16b42d98dcb2796021441f841f06b207ac04195b5098a18f402285272642474cb1e80111c2e23d40d7923f0949474e1dc841f06b207443da826b0d1e230447a84a3086a474a901c6112be1474e8e98b2328b21dba8e9cc3123432cb488eca711661021604385b10b664f2c6e583b9010a088c0f5884722131f8c18d8274810b021404385b11b96169c1dc80832b6a44241aa8045108e1f8c88e409ba5f64baa042c0870b62372c1dc835b06b203640f5808301361f8c42340838106021204dc0870b62372c1dc85a72b6a16cc31e835b01b20d640f584c526420114b1e85270022026c4235171929606a289dcc311ade196204dd4210d1d021e1dc8ed5236a026a042c087010a004288cc8cd25062ca2884c3b906b64c1401285b10c89438694d845b094d42de4398871002142563a387450bfe1a32846c4bb0cd9418e80b929d16bd413e47a8bb70949410e2908ec49d7f16546f94eb7ab1e00426b3cb170f922c6a53acae1065a2b321b2c63d0c8213bc164c0db00cd03f607e8afd06ca2bbc1648adb1186231457f8af519c6359c35d966715ee2be43448a749acf2bfc67186bb2cce2bdc6a1c6891fb50d9607e8afd0fa62b1c5278a1305922b6c46188c51f2252e457f8af510323cf444486ff0e02455446688cf054a4a92164cebf01fa21fc57e40fda56e2b1c07e82c915ea231456d832d179e2becb3282052cba214492a96088593350c579836515fe230ca4982c915de4f9c6028fb685930d9457f88c329264f9c563836515fe230c56d82c9158e0d9457f88c315b60cb4a498d4315e621f495b8a4f142659748cb8e39194630fcb328f0f10d61bdc280820501c6199c3d5866f14fe1ed43f18a6115310d966b388c90d26350c57986bb2cce2bdc341863d098e0d945778fdb09de139457c8585103e3adc9408afa9d6f2f746ef87e123565a1a1b2c8c90d26350c57986bb2cce2bdc46386830c7a131c1b2904315f21d3c3e68eb6a087350c57990ff017a1a0c56387db1956410cb4387110cd20044ab8958122c255e499080d9016e2ac41f183252b35410e6a18af30d062ffc87f80bd0cce038ca3d8a7f24d63cec0c68a99114607b47bc4d679b6a23444668af9104a2054464869301fa350c5798ac7149e231c1e18d6715de370c3f38af10efe131c5ea86f70c622bdc0ab8b652512513457d4e3b95f61f1454c4d679ace1a0453f4d67902a4adc1b287db0efe131c412882701fa350c5798ac7149e284c3158af1126e2bdc3418bd50dee1bfc380866701c6359c474845116be2e0c0a3840500ce54845584d6790a223948e987aa81fb350c5798e3b15b6231457a860b15e203f43418af681fb38ec56d88c3118a2bd46a18aff1ace2bbc1b28af31172185c30c9043195603f4333904f0fb22a648b080110e222bda827cd4315e64adc45c8e3b15b6230c57f88c515ea185c30c8d6715de0d9482180fd0cce1bdc33485010c1622f443e8ac7149e284c473885110d221ac3d59197040a4674491892d06e225ec4c689ab12823d3c07b8681209e2be483188cd102a1ff47bc81d1038d418e36185e92b2d413e6198d391b6a075c154815b080d410e5278a130f6a1f8c3ed8a9915f2207c466876f1a661b1408840fda56e38ec56d88c515ea350c6b38aef06ca2bcc5638a4f142632acb43866501c622f48cb8f4d06e208143d5885125e6239c07e86ff264224b40db8f4e9acf182c5788af31ace410c57d909517ba1f84abe9686a087218c92f87b50f72498457c5005902a370a71dc8bd1a862bcc95b8ac7149e284c75f8e3b1b5630fcb328f0f232e21445c086f7040a038c0588ee3125a19b433385010cde401457783650f561ed43f18a99041200ec48484b30a8940167db93e69a874adc5638d4315ea231456d9005206b36ac3278f0ea00b2b1c6a18af5118a2b6c1969493256e2f3c45f8afb0e9e2be43ed8c9b1c75350e3088ac7149e284c37d90350786230c6188e2f1cee52fc4fe885110d224b482188bf1e82582c3ae87f92c0a242457b8d430a0203c49a190050cb1410e19783311212) (ReplayFast.packedGroup 6 0x19cc5704c038b920b3c702401d863617fc3f689a3116e20e44208bd71806466c0d885dd1f0e129c177801cae3b319c41c8bb71ef2238c0fb8cccae371b24b4157198d7633aab8bc0bd01755c56444888b0fa6179a8eec6c723ba2e8ab89cbbd134e34148ae919d11d12dce8c8950d16e538b62228e2cae232184b87c44311d14fc637b866327e15c363ef96491b410cf619e91c4ae170cac0628348ae1322e445e8f5cae0f258c10d44cf9f661dbc3b681d7099d5c1656987c915ad49fe3c0931703f6036c32086ed24fe231ab81c1ed25395c063429260adff139cada56fd835e1d1ab7dc0bd05d64712b7cc08521955b66291868725ad5996b6c9238ac4700ccb06c1310175507e1db96329cb3180c2e68e588e471404738428b8d0614a45ff8f0d0cca1b84a0f40b78d064f14387871100220c2c31e864109ea035c05b929b00ce0a2c1f1430b8dc24994391872506154f1634186650cce14ac05c947b2472190400886e124ca0a2c94d83e28a6b14d429c862a87270e4cb065279875649e261ecf8b187916e63a685b8a22f006c88b509786724f1201bc74d006d2e661b19664905b1f245cc47b78cf6425a0a0c7b7105903663719622810703640414137826e020a098c131010504ee09d808281ff03fc04140b7816e020a051c0a30105006600c8140802f005c0a04103802e040a082c0170209041e00b8106932b2d1c4ca8aaaadef2aaca898b0e932b265458756f595062a1c66f8a90ade72a8435f8a9cade32a445558f3b161d5bbeb338af4a11719fc84556ed83da09cc13a87eb0089425e3059096a61b1b9487f8165261950a630586bd0b2618aa079c0f31ac10c8e4738323285125e60d88978add75b4455656e983e6073a775cc311dd54d4e9a98b18adbf12acb6f84a4a417482c5724a399472369c04156e78b2a221a09cc13901055b96a8180d506b55b8694688ce9973199c33686870a5d300659490451639212e304867317bd037e36383fd27ee3814524894b0562069a05ac8bb18022b0465c841f06b20744b708b3911ea5a8cb72881505822b5c06f80b5167e212c2d8863d0d1257ac3b756e198022b0459c8cb9017a23d4b734c01864e5b8206fc41f1086307c0fc81b1209e12ac22e92ce816b0d6471a80df002e02d49828cb118022d0c5a58f8cadcf107c1ac86bb0dc6333458d82b903ea07ec0f784ab0e6a1c9496986671a8e2c9ab72c32d2dc15b8e45c88cd0c421db2615c061183e07dc61553418b6612942518169057a019a99fd341267d5b864618aeaadbf0b8496756dd8fbe36f48654e9b88063a6c46756db810a05d2b6cc52922454c8651c9320a5c34be422f87af25f60df497056d7883a1282990d3210cc638dab6ac19d2ae15b4e85b87acada3110455849f18956128c0c789f0ad9f14a43d456cd82d60afc1aa8428a7b34f6457f56cb90624442b64cb35102e2ce2986d30d0e895b1e0e08d1ead8b088c5e952978ae64a5aa34d46901bd3aa61c0837f1d52005c11a56c38e6a4902b60c6e7176d4f8e18993e2ad7f2cb43058b1690571994334882b033649ac32156bd89ae2c2ab5dd37d117d5ae654d8a9f19da2a9ab5bc44b17255ad6045808910f55ace54b832715255ac657a843b15c55abe54d9391153d02ee05d8082ac2b2b14b0a8ade81f71d3c55e403381f600ca312c62516590b7e17682df115d26062e0828712d6260403d87010b1954963f39524ad5b16cc1608849109d125e458849711595aae40f8aa49fcb3f94549534986264d22920c8e124823332b54c759117e070c3cd4145828a2a0ab53caa91bda2a5ab52cb0d253e21fa6a2c6e31a8949a693487a8ad47107cb50c8f511c534c600d8d30aaa3107c5eb88a12aa20d6ab4fc2b906395a764788ccd130e238c2fe8ec2ad230874588568f8372079206ac0d50105327e4228c9ead1b33544c353638a964d8a18fc4a509560b8418f4c598a5a4b2c62c56858bb2066c008563d84521f8c9078e40ac771f8cb05c3b52c6558261da920f25d5566e702896d1b45029608e811f014a034aaaad5610f5e3c249f795549f4f32d41a48021069a0cac1fd910697e3005c6748bf11f4d565e0c7818d070d16e63db885b0b72221aab5c74d0ea6086a267cd21099e2e0a3e5c3b718b9093618087cb04995516045808d08d1035e06b8082871f0c941c75441a8822d12a7ed2c1095106d6a6481b4a3b3182c33e91c50c560be406480c123b14b9e437844d11d1466e47b919a9e7f1d5c79f52ad88fe4b9a359c4f32559009e0f480270d65538628e94cf89ca1582a61ca8f0cf22c9a8c0c7112301513629492d78cca1c3c891521780ca0a348e383e2a24719a4b4386648eef0bac3378777126e1f6ca908067266a4b94753477785d619bc90b87dd1d4e4b943bb8e6ba4ca4b5a3bbc77705d6485c3ee92a11d4e01940fd8787001613b47359209138a231a735c06505d63a9c33780d90c76020c89181cd051239ac2958603002250863888667264b06343a14e6b8cca08dc3d947778cde0bac90b87dd25421ddc3bc93250c7a39ac06c92770b660adc891808326421314332941f8baa160a891c1cf045e1e9433491230cc9485e175866f266a3a9c95092e5262e4c9406c9216a64b190493d9276a62f1e043bf81fb09ea019a972c0db0dca190290bc66f05d64cd475392170106)) (q (ReplayFast.packedGroup 6 0x37d4465859d29e106562a9852b085a3abc464843525f2505c821801108c606543f187a52d56388472082f52e8a232c23a41958aa64be4464852b208600440ca819d020210d4294842d021614cc75792ed045208bcb5580a3017602f49b088fd25e14d8608086670cde05cc32483630d065d24ba88f3b01f224fc8e28c3f11d6270438352ed885a1eaa821c55325f210d421682c7046211843d58e419d5e1f8c4648e21282e10b46fa9745187e232c2ce954b2ea9154e21695370aa619b48188c258e1e1c4400845539d5e10b439396ab02162324a9b8e211a165d2434087d90aa6505c01d80e3020203fc08e87b32062081425d801104a6501c8d584732ea215fc66f96748e4f1f8c11487ac8aa710b4685810b1d5e23242a980e301fe5d24b6785eb0f661ed4b558e21040a0dec1be803b0d02094c08e82f3034212a447b95368aa72054757866d0cd254dc388870f0e4e51cc008442d9d5e42dc2169753020254dc388866d1d5e42dc216975302023902216ceaf0c9242dc428810b103e4bb2085ceaf2e9e042c188c8712085042eba7810b2e922324757851d0fc21ea42a9975310a2559421683111cee010cb3a88e92a6e10d44d786af098e5d4446290ef2cf23054ba5410b9d5e5d3c3f0810b184a42dcac18010984b0c4402197490aa65d4c75787e126c25d2c33c9537135e1abc2638c252ea14d8675787e119d210b44649361076659e409d88c52cea02ec04196fb2ea159e60b985532ea623241888e212d5651842ce88cb282e2324b3c8c8708761c0c6fa94f188ea0bd4baa53619d5e10b41c0843511d22144762410bae9e54dcba4810b0dee140421685532ea6232433c88eb0caa10d430883872cea08c4386801082173abc2ff83112e92140421685532ea6232471087e1102a4d8445688b111ee0bcca0b810b2ea21a24bb184351c6e0e041c383c10462020ca78831caec730c423c967503421b4c3a1410b8cf2182432c90452e3603b438191dd2eaa110c23c84750216232c3165361885a390642887a70e5e0e1a216c5532ea610b428085210a3a5d2407186790cb2196c37b95371d5e17fc3f088c90c121844ba896750d121b4c3a1818d2b0251ec842442d8aa60c4472080431192038cba98eaf0fc254dc35789af1cca5d4421684c7174610cc35d93612ce9390675790b71d89154e75787e10a4633a42a981012ec9154e29186690d0e54da188c31126465d4a188ceaf196223244288815062205cc2a983b7282e0ed4ba597490cf2373c2ce88e911ce10d422187031a0e5d540718d28996317ac75743118aa60edc11492850fc2004485b8311116222bc2ff88fc8aa708a494287e11c8232c40cc8011216e0b84a9f958f0aa622c2976c82714ce28ac1b1975302e61e24757887d119223a447384350c4a1c0c462946715ce11b46d0844d2e925aac710807b18261f6401d92ecad7f2324b3a95370d065d44ba486bf0c1618ac26b96beabab5694aea5761915e393c43d575f903e2cf2b5fd7510cfa2cf49be96bf119259d4412882714ce28ac3e188bf23b247140e1833301921e6448987fb1292463ab47c31924c919d6baf9753102a3abc2ff974f0cee17f42f088f7104a299c8f688af2d560bcc18c87d900ce051cb0989910cea39e46d6c03b2e9119d653381472c26256475785ff2e9e5d24b5587d911923884413867500763b3c57382531b5a5a3a02ec8f7216e0174bb04675aea62324bb183c30cea18242368825104e299cb8d916319be5d9e4629674aec719d43048825104e299c51580cb2e3618b40298d0511961afc42589a919ca31dc67c975522da22ec8ce881305a623a26d6cdad2d555d7e757881511ee5d9c2959761035e5d8c291974f213a19843a485fd2eba1d14baf9265063222bc87088512799427646481af0a465d3c29486490cce19bc3419749213a4be40cf8e372ed304ec27d88c6a13b2324768839d2ea205cc4138a6714565d6c4628ae7279a0cb42258fcf1b5617245c083f721395d9e40a8eaf2ec619b45b286652e9e1a0cbaf810119d25d9685b96cf01fd5d8e47b870f0e225d82bafd74911925d7c7685761a16e004418988aeaebf038c1ce975b118a3c3c573575d8a5214ac080958101fd5d6eba8882714ce28ac46496752d7e1afc8ec8db7865e36da884c1eb22115d662d58600aeaf42dc4585755904e207caa3545f91ee17dca2f870b205e15ecbaa52c391ee4b0c817975580ce11948cd4cf98e0a33e2ba9c81f16455d4640f8b16ae9f207c584574d88ba117c008574b903e2af2710ce212d560ec4ba4c81f15155d1e47b91b5094a128c0d8831900cd07363f085f51159064e20682dd0766115c62e837f03260f8c17281cd056631f20c9d7470326005aba3c0b903260062ba2d17524aa5182ba1c6830a561992ba0cd05013a077c3ba51bb8b5e13e2436cc7110da46eab9fd20f06fd5cf626b87cd0cf622e43b88cf503ba077c0eb8f47122e34142ce85970c661524065803cae7735fc0d4573987220c948cb4be790da2f9a4a2c70112895cde40a88e2ae6b0e7453e51278eca449ab99c5e7111d5cc60c188eaae5f10d401a572d8dee377ab95c19902095ca675583868faf1f5c6f95727839207f2b92c74f28fd1976071865c8f2722ec3c983708d6b180c04585cf0d695c8e0eb97091ffd5c869b78edeae3f) (q (ReplayFast.packedGroup 6 0xb1c17788e711d235d40c38ed12eaa4bb4ba5856d87665d1a25cc4b90ad916162ff92428adb15b40d881af1d5e1894005937d104a16142fe85ff0bee019c9bc974f00220a64ba595d5058e4964436881f1b5e218c5e68bfb14ce2db40c38ff11eda19d63628ba48c4b002cbaf45859d5e0c6c464974911ee002c4128815278222dc42880550fda239cb3a974f0dfe39dc380868111d25d4cb5f87410d7623441f284a3076e0ee4768974b08a21014baa456d9d5e0c6c47b88c90972129c2548c2f07ca0edcba58ed10a92467c3a3454987ca0c9475785fd25362e242258fce897310d4085c00b278d037630586bf104a239c47589fd21ea1a8c0bf85c31b5a5d52005c00b282e23240858ed1072e55646fa80dc88cb0c1423c40dd8016042caac8825187e0374034806b2ea90376005810b2ab2505c4648ed1072e11946af80dc88cb002c085955911d2214475784b92e9e3edcba986792e910376005810b2ab223a443580dc832b1f342a440dd9192042c768800b282e323c37b9559187e54dc1cb8789104a3abc43e97551c5a35fc0c291972ea611e40878331065e03745b2974e81bb00b46828b8312622de44d6821b13b21f641218547095e1522005d5371192065406e800b0216119476844b98d025d22232c1af1d5e23dc4288173104a20544648b6b11ce23a45c486f708a210b43a38749116e1aec337831911a2499423297512cea471437f81572ea910b60d788f7113a17f4870419580163abc40a953711ee22b440f867481bb002c757881500ba54da005c8c902163b443da8eaf0fc21f8cb558e21085a1614412881f001605cc06e975510d212e206ec8c51712112c1968194801715b437b8eaf01ba10b440a800b216e3904008456d9192042c768842d1b5632c2216c62501ba15b40088173119259d475787e32d561f84ba7882513fa239c6d6842d2ea936b636288d1029a1fec353462581ba15b40088173119259d431287b51d5e1f8cb558e210fc25d3c0858ed1104a1bdc37f953711ee06bc2c297550d8a23441f2815302ae129c45587492e9219bc65e458588a236b4474456daa6e3abc2db88c92cea1f84ba7810b1da2209447b858513fa23ac22997550d8a23440a686a70d4a15b430891ab2ea5161675785f701162324b3a810b1da21bdc37d97531bc246ac2c285a50e8219bc34197492ea25d6c4c2c60b09ae382a312ceaf01ba042c40a8435130a116c85b801111d61bdc40f8ffd166a189447b85f71bc246ac4598585091216943a34ffd9d5e03744c2845b002242dc21a88eb0dee20540058e41aa6e17dca2f85d3258536b6ba7820d059e36b24c2ceaf0fc6232471080dd021623247688b89104a0cb421a846b02e63f3c61f913507ee5d5206ec8c91d5e1f8c710810b1da2209416380dd086a116461f8b89065a465cbaa819587ee3f3a06eceaf0626022404688c902163b4440a81952ea6261422997392a6e23acba588f728e61bdc38085fd1bc259d48da8581094e231439e8739036203724c2c9852a6d32c64628b89903e2b9a4c2c1952ea6232475787e31c420c4c16380890fc25d3cb55810b1da2209440a88f728e617f44c29755028e3a44033974b0836129c0d0872d0e7a1ce4ba4926d0d0200ec320811f01925d424c2ceaf11921f8c3f0974f2d56042c61f898511ca1bfcb3a88c5103e4f320cac8c91d5e1f8c7108313058e1f84ba796ab02163b4441288152a6e38bca3985fd032a32c4baa498591ce10b68199748832b3abca9b88f70cee051c74880672e96106c25381a12e9203bc7fe410b9d5e2054464810b085a0654ba98b890cee54dc4c281730e0a23ac67c81830c22196cb3a850128be40c400849859c823abc085842d032a2e242f596ab08da5d4c1b188250cee4594ba592f1130a410cbaa49858a0e1c0c61f80f509be115449f8984a5e31f6433b882500764bb4baa85071896151a976c405018e23440aa8cbea2cb3abc085842d032a2e242f596ab11923884ba987d91c8211b4412887d076632c4baa804d2e9200ec8b281d11d9e09440168c12926710d449984329c832324757810b085a06545c485eb1c425aacba986771c821f647cf81d120865d2c1d9974922cb19dc01d835906ba0f9405e88d1213b055408f5043880a23440aa8159197e5d22720c07100d620943ec8f9f055634148ce88e9059a0b5c6d6cdad04a52e260ca97531192042c41294170aa65aac71087d91c5a390403582f5088611e46fa88e91c620b64129803b171139066588e2d104a39049c397549c8338b433b859d19625d540aa8159197a5d22658c7d90cee141c6258dad0a8d154e2168cb0832b154c0ca8e4102020e1c11496ab0f4a1404216810b02020e1c102838107123abc40a97490fb21a0401d825322ca151a720ce41032a154c295850102163abc7558011070e0dfc16380e32eba0e243da87e32e925aac340803b1e76151c08e8ffb0b2e312c8214e41832a154c295850102163abc7208eab00220e1c1bf82c701c65d741c487b50fc65d24b55868100763cec2a38c3f11d604742cb92c920870544baa4e418aa614a40ca8101070e08a4b558e370146042c47586f71c8204ec05d80bd26c254da720c553032a04041c382292d56042c1c0838911d61bdc61f820502e6390460a97492e96544c0ee921f213a41a2720d41728c2) (ReplayFast.packedGroup 6 0x238c8bd80db183d55663a9917caa9722f419491070c5554de0a98157023d542e5508ab921aa2b8a705c8251c1553de15f816b00cd53c604492ce872b2a3c57e8ad7072a2c9aa67c5f9296f13c42b5545f951e2b5c6ad8b26a8ab48e4b0654178b56158a9c3c5fd270d4f1e0d790e0a70f1b840c85361811a022438f4b6181da03a45b0531d931e1372978c60b179d4bb622281a326394b0e42a8b30a55353dc5a2520195ae365456a51d595a23ebc5b55179ae9a4ac4008421f811a087c9dc5077880641dc85650a98e1e00427e3c41f2dbe0d627dcc4431ead32864a28e05233a24f2648ce9f164d309e1ae81fb184e0d6a5fbc887111e0a8c1678e9c836f06dc357cd91084a1aba0dbc1b7183e036c2139178836f2fdc05e8a7f036e1e1c3bf81d103f20d4c1aa8a9911c603f46058aef17f21f9c47f4c0b9e763244a8941b797ee29fc06d80bd11862b6c5098a4f098e13d427984ed0c723b0c0338aef010623040fd8c9f06b206dc57a87b501fa1a041da8a9900763df479d85451896038c280866915e6140c61880e91f8d2fde4618a130c82191433784c709ea13cc2768ec315de0d7c0e881f903e61dec54c80a30fb229fc01d8f7d2a263b3c2a28205059614043d78afb056a4f9c8a7820b21511abe6c881fb0d5e0d7a50ac4ed0f0d1abe6c881fb0dda307c31d8786887b0194421920087172a4c2b78abf155a29e4558838b142a2abc21e88c5157110f6558821114861abc55b867901de184432c848708791abe55886af0dee323a357c6af01c61f1410896d106da22ec5fb879a8d5f0844b6883728adf29e45568ab107162a4c5218a071f721abc5618bd9156e5bac94892a9191e251461f8df51c621bdc55d8c0b01c60dbc1b988bd066208344918b5f12922e0c69081290d8615bc3544c0b9486281cb458ab30c4a302c55a4bd98cf203bc21946af94f22ac455686af156e0e5496146af95621abc5608a930faa3ee453c8aad0716290c50396eb24864a44428886110be2aec47589450dee01ec4ad8ca1156600ec5ec92ff1ac60794102875f0fee1eaa650c5232d1647543d946af9f72010c53c8aad15620e2c549924315763284340867f15662ad429187e10d5d3286556885115625bac43e8a43140e30fc4a28fb7156600ec3ec92ed040a0b6465092baa5db2e64961c8c3155d3ee65568ab107162a4c55c8fb9155a29e407786792486214455896eb1486281c5e4929106e622ec45e8331040a0b645ef8e2f0cb22d7c70285011a421eb42578f4b0f6a2accae187dd15822af4180876d229a02727dccab715262ab4558838b24862144b758a791f7e3ee45218a0700761a04435886911d64b247b65243add623a28ecc223004d467e0fb8276a2cb293486b9488a2a345fc5a351218d8a248242ec85d2a153abe03392650e8216a431e4dad959e1afc5654cb185de51525c4c82921051bf60d780108c0733543014657865a399a312c6bf23b112e654380cb1625121e30886fd01da195a19ec6bf0679042e06e941709725d3c312800b26fa3abc464810b0f6a01543f6886d2cea5aac4a2910f1b59042e25c974f1d5e54dc2ff80dd282e1894005937d102a232424396ab1c424a2c085886d1b5a11146bf88e908f22144890410b91920374a0b840111a21b14b3a810b087632c2243c0dd282e2e2431280dd282e3234005937d104a45443dc8a67270a209c5e68daf1b8a11148b28d052eaa3fc44ae85c1090e1e7a8b2c0dd282e18948a887b9179a519c464840111a21b14bb35151847a189406e9417191a002c9be88251d5e21f492c886d22a21114baa9749009a011c20081a52b35454631280dd282e32344128eaf10fa4fa46fa8d5f17065d544b784659afe1192840c51b299d410e19481e29ffb1c3c9944ed18e22454273ec5db10f53906465862a89730374a0b84b9088a042a25cc62501ba505c6468533001657549be8be724b2390432488252eaa011c20088d10d8a3db425c4e418a66002caea862527225d4a6c2c79b05b21e5a5d2c4452a952e261d797488a93018c2fe85af0321037606e9536897336bc31240dd902a3abc00588f70a9217fc4648585008612e437b88e710a24f04456902f06260154b3a80dd2ea24994344874b291a06c400880670bb239f22a4ceaf2e9e2e2418d84b90dee5d3c46488eb086a239c4288b891d5e23dc40a93c10bfa1cb49bc84a709525d2c1db85491da1161647b831b0b0912e675788f708da1894005937d102a232425c96ab251649644368b892e9e17fc5d28319205e22dc428805511ce23a43cc8d752cea3ff41078dad008e1b148408c8a974b3abc25c8b892e9e17fc005928b11924df4312886d2d565d2447b8815174a5d4433f8d851b5a3ff447380dd1c813ff640a81870e0223a4720d67510a201544564e0b904e36bc5e68ff117f536b6312882513be5d526c2ceaf174a5d44464814700ce0324b8d8609238a5d4cb3a8687296d2e9693291769713002c94588c91c424df4312886d24b25aacba48eaf11ee11b441288150a661a0401d87f317120bcc18c83131d9e094c0dc8211041e2e94456885111ce23a45b68797030e5d5402396531eda322c19a8d84974b0aac2f085fd0bee3df403380110ed6051c0b9954697135d24340800b26fa2324312886d1d5e23dc4128815116e22bcbb085fd10a2)))) (q (q (ReplayFast.packedGroup 6 0x25c0498115148607ec0f9806701aa34941258659040a038c2cf4d2587120eb41ad841d149d167e28e92552c1a42da08ac52314b6182433985010122074404b8093074e092c32c820501c6495442888e9086a0dac1c38a46812304545218d2514e6167c0488a66a6a31bec52f4091822a290c6928a7326a229bc3ed8f790f0a20549b887d901214e7e6618cb6a6e3131c40a81151486349453993710123294c2798a570122292c46686bf118a297a9b8c099202a28ea9a8c09701321f54ba94d25822a290c9a88a6f1186292c42a8d24a6a30e9c024806d009601ac023806917fa551c0ee87cf1f450456024804b00d201ac036804726e2551c9cf8a7326a2045469c83e506b202f4ba75371a73e29cc9a880bd022a024c04a975526e246babaac09701321ed43ed8a6f2ea72064447574f812602549b8c38926e14e7eba79351017a04549cf574f87120eb41ac841f149d4d4651d83b12e9d0456981974f293e294c9a88a5b017a024c04a8a3b05d62f740718114ae9f5d3c539835f07ca107cba8d50f149d5d3e1af83e51a72233c7268a67102a3de453757498216233286fc0970132437ab7ac0ef02395bce9a88a5aab07294ca4fc6811475520e1f280970132543c527841f21be29ca9cfc093012a4dc608f8a3aa6a319e451d5303876228ea92cc0930132151a890ca231cee287a801c7030dfe2c7a800d09f06053f3e81c95bc9d2b233c5e196e307ee0fd4aac94988b8f41bc1058c5f0b8e14426a4c11b02ee047a63ec3b918f933f667e86c50d863a2267ec8d1119a10044198e8890030c54033469d80ce499462143f38dca27ba1d2c4c70c7d05fe34490b4825704ac1f9805511a20ce476d817f074904ae1f9805511a208f40958d0906970ea41d18a7e8257015489c83f311a2167405582ab01220c9c48989490696113c21d8a130d3a04ac0019370869702ac98181bb025702ac89c82ab07e623442ce80911242256469c81e280ab02ac86d809107e60c9c02a8a33151e435489c88d10d3a0ea46728e87055616747f7405580aa352411e812b1656289c34e412b80aa352489c881501560744ac1878119f901561a5805507e623241e188d102fe04ac1d2cd09074904ae47b83390712500c0958fe4874b0c9c04880ab07e6234489c859d25de22fc15583470c463fbc34e83a5143505fe055913905560fcc468859d01220c9c26f83a7273e0d1c684974f0c4605fa1a5c3f3064e44e41a584df1f9d0d2e1a589ff14ee1a74ac18a868d3b02ac89c82ab07e623442ce8091290644821a5c0ab22720aac1f988d10b3a024419383a919ca3a1c4008fef124201cca414055869616dc055913900aa1a7430e880113fe527c5434801815644e415583f311a216743da8091064e0ea47438fef2002113c26f8efd089a4bbc92c8a030fc63d0a34ec0ab22720aac1f988d10b3a024446483272dea0ea46728e8714362c4c77e900080ab0154085434b8bee022c47b80ab03a20fcc1e1913911a2205435d8e4f115a0c6c18c85dd0bae176c085919b06961e0c03384eb09e23a5434e86b91b0202e4336469d815644e415583f311a2167404888c9064e5bd4b7983a919ca137c74390031fdd0d2e2fb88f70696393c3c1831909ea49948cd8066869720f44249265233505fe34e8fee82570c6cba684a926a206bc2c2801101a30114a9f40ab864e0fcc1a58dfd012244e4468859d02b202ac0688913129224ec1d488bf10020f4c1ec817f014e5d24095574fa2720c9c45f84df10024c0a068c827227102ae19383f3069623440ac91391bfa024431180ab2e9e0a8480c83d902fe1a74095894712720342ba7c0ab0c4605642ce8913127603461d480d0ae93337c068561387522a3aa41c3f311a21b1489c859d01220c9ca419612ae8b337c58d5613a5de22faa4fc09107e644e446886c5293e584a1d2d1390c3a209c1f98d3911a21aec2ce8091064e2f1c1a38d091bd23fbc05e9613098e3d0432089590cde527c000802913fe0e940f1549f8b3a02441f98327293e520c45f549f8eba209ca4f535189464d44aee56fb8f863a7ab68c6bf162d5afe5e78b36ad571fa48f656798fd20c6c1db827ca93f3d04400949ea9071a747a781bb2905527e77783d8a5df0aac9778762a1cf55f4b6a504d8fc647b2048c09119fb042c89c4091a272413452b881519fa1aec53190e701220e8ca4f8a4e8123413452b83f3064e2f1c1a3809103a202f426384f30f0243fc52987b514b619dc4fb549f94de025c036806b00d2012c023809900920e9c1c88a3f148e27ec52987d32e1a3d0ca2dc8591119439e87383a91475439e8268a571b86294c049806d00d601a4025804700920fcc1938bc7068e02440e880bd098e13d427687811ef243fca2d8f4314b628fc28586771f3941361f9832719ca28ea7ecca672e1a29aa3b1c76321cd289627986890c850e961d283f3064e0d1c05e904d18ca289468c8fd51fb2253450d8a2b144e01bc015802f074a04747ce8a1709e606a4344949e9f3b1f642a244b389663e72ae1d18f0c61566e2728a4d0c85552e0228d2c80ab1f6c02a4761874e2e343e781dd204a2334b84954b0ec1560e3f18054aa93377c5ee819b0205547615494991a0a044472380e92a3a1962a0bc68520b6190c63180430106019c28d9416909b1dfcaa4884ca2f7) (ReplayFast.packedGroup 6 0x2f40e883b91486278c06583e514ae129c34186650e4a18fa5e9c06900d60124036804700963d0c5d88a6f022a294c3e18099012621cc2a385011756296c5318091147e02543f49547032a295c34193710cd12ec608a8cfb14a52eae08a8a530cee349214ac6af0c8a13d4761835e822b298c08a8a6f1756214414a8a6b012228fc04b8099105a299c98a8bd30a02296c44588151032419c5398a5711824d448224bab812228fc14a8a6b0fca1eaa08ac091147e0a5453587e5022a42dc3d54115822a23dc5344115852a29ac2ff8873012602545d58851144a293c0d78a3b1762239c08a811d0dee296c071968a976319bc33c87490e22296a5d5c091147e0a5453587e500aa291c4d192cd149e296c2208bb114750a5614a8a69949e289602a8a4708822eaa14ac0970132289414a8a6e944b29a45258a25012228fc51d878910e6024c04a8f55148632b4071811d0cde298c47b89a30b0a17fc4288815119a3ec44734cad94c628ec0488a3f0fda268c2ff8851212619bc33f867914ae296c8408cad1fb1424e51d88730126025408a811f14b6032c3438cad14ae42047ecc8e70dee32e27aac091147e0c6c3f68a69149601b403580690096011c0248bf30772551c13a87b903a203745e14a6980aa29a45234beb8fd62faa00ec585003a20fc5db4e6f812e026414a4d25822a28ea67dc09701321f0ca2d4bab90e64fa214ac8590f7e2232127c7bf111d045602a8a4710e6024c04a96f480ab0154527829510e604545258a43049e28964618a72822b01545278295148621cc1f3950e80ab298c5d58115052a290c4398093012a28ec02a811f017a032c5128a5680ab2eac02a8a5b022a024451f83b714a6011467d8a6b04522d6c9a3850114de349492c4cfb8f86142c92c4babade601565318091147e0edc5d58a7300aa33ec4398093012a4dc41c04cfb812228fc1db8bab14e633ec02ac2951486115c02a8a4a975701a4035804900da011c0258115012228fc1db8a2d1e860a5452188c114be230c5258755064e2eac5dd8a56975704544398093012a424c9048a53017a28ec340811e822b024451f83b714c62eac08a96f319f7024451f838106fe369c51d8101044a12ec33f940714ad04565d58049009601a4035806d008e551c5318295148610d422b974d149633ec7a1874d17ea29bc2fb812b1dd229cc08a870f0e16296c3088a5e822b23dc3378741022a28ea67dc435012228fc984887f14dd2eae024804b00d201ac03680472a8e298c4398091147e024c04a8cfb175629ac9b8930a97570a545218457149604ac53988f5086a024451f83b70f121ee45fa8a6f06362eac41f8bd7176e39ba5d5d74d0bee024451f831b08be16149e094a714a651445d581950cca1a0c52b4cfb8092012c034806b00da011caa38091147e0edc67d8a731eaa5d4447b8a6e99f721cc7ec8091147e0edc0498095221a28ec5db811d0bfa20fc0718cfb22095d46024804b00d201ac03680472a8e024451f8f5514de0c6c25195c587ca520e08588cea6e3038cae248ed876a08a497587e5241d0a5614a8a62832b024c04c84d703290a5651d9753012228fc4398093012a0a5453388ed29d10a5651d975310e6024c04a829514765d4c0488a3f076a21cc049806d00d601a40258095008e01246298f43023e02f41ad88732ea61ee40488a3f076a0f94a418a6f26e25d42b21c3b52c855d4e0488a3f10e619bc51d867f0d0219e45318a5714a6296c7688ffd00224b6421a974d27d2293a86fc1f90cf93d563e490de90e721cc5314c458f72030a439c873188936c66d888e890e721cc1c48097013228ec1d483af1486293c7aa937114de3494446574f90865a8a9b8cf55012228fc9b8958314e55836438809aab0723dc18d88e9086a5d1c25183e5119e03747d1c7e918cd3d560488a3f10a23e8c537831b1346294c0228f550f6a1f0c66c8a6a9eab024451f8fa314de21444d18a53012601b403580690096011c04c80490a8e14043938f54a6e323dc18d867d083e07d44819303999a06c45eb96a29f4734947d14fd994de34948628fa390a2024451f80930132216453582290f66316c28087e50a8e294a692c091147e1f243df8fd890e721cc52783af147521ce4399582988b291c1ce8a3a90e728ec3378091147e0ea433f8a4314ae31140434091a60601a4035804900da011c02580911e86218c51d806900d601240368047009602447a187c510e6239c04980950cf204743298bfa90e701a4035804900da011c02580911e86025c04987c504a608445238a5b11d210d41028095147621cc8ad811c90e701a4035804900da011c02580911e861f1447386f70cde313a33ec41f275915b6065867d197d093e1fe950e8497139431e41158cfe298c3718a568123045404881d10092012c034806b00da011caa387cf0495045608a8a530fb202440e8824ba6063e8a08ac115047a024412587dd0f5e3b1442890b710e607246e4824f14b654942b6459fa9de07f22b6ca6311ce1bec52f88c5149623a46e2843509be293c2b68a42849f04048468a628497074453787dd0faa025c04987af040a093a08ac09103a2148408a8a6f0faa025c0498fa3049e0e241cd83ad040a291c527974d06fd045608a93350d12298a08aca570a46296c30486730122549428e850103a2)) (q (ReplayFast.packedGroup 6 0x285a539c815144e01cc37188c3141e29bc50383271182288c51589078e9e01cc45f8eb10c22131c4838a1e94df295c5018073144e1b8c1278a13097628bc04296a294af093c50988c3141e28ac016802900561f3c4ff83b114ae281c20f825103a24eb491b8a0a94af0ec44fb4a1b889630c24fbca2b0f9e42f2127c24f13ee282a127c073005200ac017824f1406286c50f8a270d0627fc52b8a171e761a0405e8d831f39295e03986831da212ec51785231bbe3ff437b92710021286e513824f14060eb40398029005600bc50d89ff1dca184408d8a23017a1b4c84286450d12131c7ce8a16949f131c3c84a25805a00a43ec8250943719e44ff424f849e286c32484bb145e57d44288dc5224223145074a1b897628bc11487df2ac201cc50f8a2d006a0de4b6a86670d06289a127c4bb145e286c4ff824f140e314c9758435195d286e51584bb145e286c6298a0713fe093e515824f142e1f341d18073097628bc014802b005e1a0451385450236131c05e8a25143e3a145119131146e154c5b34a2580e61a0c904863f22ce28da50dc24f142e1f3425d8a2f08da01cc014802b005e27fc1d78681144e15142a3811b098e178405e8a1b0a56040433186612412593c008916111f5286e50b89ff0d0201cc0178a1f1d0a469c511424f849e27fc50f8073005200ac01783af0cf2289c3448e850236288c05e9084849f12ec9918a2e80e712ec51780290056286c0398a0313fe19fc1278a13075e289caf7811b14ae02f45038a25141608a4a748c5325d628ac0808a4f142e2d94966870f216e55ba512ca25049f29bc1278a2a94df286c4ff867f00e6280c25d8a2f005a00a401595ef149e285c9918a0b073a48dc500811b141e281c05e840d24c5093e0398a03143612ec517824f2bde29ae1db8a2c94cf0c6c3f1971c949f19ec014802f149d093e015802d141648dc50780731406299c5f9824e94cf01cc501802d005648dc1c88a0f17e6281a039c0730f6a1f6450b87d5146608f450d84bb145e010c51385ff2bde298e29186870ad1297e18c8ccc94b742dc9684073943657bc5238a1b00e6281c4ff8a57805200ac33f90e280e7011c52b8a0b005200b412881d104a60a8c50d84bb145e01bc015807314260ecc17589ff0236047406480bd06c246d42c489d19226426a039c073141e00a4016825103a212ec5178a1b005e358c21d8a3311d221447db8a170cf63e7426b8a2b2c0a1f6c02a4073808e295c5058029005a09440e882530546192450d84bb145e01cc037802b05d627fc08d811d019202f48e78a3714b6284c238847311d6233c4688cdf0b3a274252dc40d07664a4c16e845706c20e0411791d701fd295e014802d04a212ec517802b246e35a41b98a0708820bac0e88a0f14261034014802b06be02f408d89fe94a70ea48714a4f8f9a3eea525c7eb24c1291e1d889fe948754948da4a3f87722fbc3f481f9083a27ba51dc83b123d289650989f7805a00ac220810e90e702f44ff8681023512ee017802d0f3d093e5008a06822b3f7c0fb8d9081330cbca934097959619cc5664093a8622c0c33d8b1081231fb48f6406d9c26173445a406b96d62b42034d57b119901563c284bf1769012e3638ede8093011c8328040808f298c024804b00d201ac0368047012e551c04987c914de1ee453587cd14a6024451f805514e628945278095863623dc4d1858510a242dc40a81af195901564618049009601a4035806d008e025caa380930f9229bc4788091147e1f34529801d149e04541028055148e21cc5cf40938092012c034806b00da011c04b954710e6024c04a874f013223144618a5f14e6042c6da876d13261aec2638a570c8a28ec31e80bd0cde047a04cc115040a0154523887323e6292a04bc06d00d601a402580470092299c53780971cde3d0a04bc097022a081402a8a4710e6024451f8227044605d452183250132294c1b880e3049e19bc33b8a6314b612ec333424f94ce29bc04c8a530fa6024451f90c510a21f7c73692588133024451f809702ea290c4398093012a419c4fb8a56812f299c5378097013220541278a6b19e21f4c5298bd31116214462b8d2514b52f4e5338a6f19e21f4c5298bd3147533c640a8a6714de025c04c888e849f20545338a6f012e02641274bd3812228fc3f5866f0cfe498452b4b9f9c1e292a534c7bf173d299e5348a6314ce295c0488a3f0fd223dc18d8c67175629cc08a820500aa291c4398bd3102a21240d888cf07ca50b42538a43086a4db2656c8cf19e223a25e9c8f7012228fc18d811500aa291c8f68e4f116e2144906842d16d6292a5d5c839176e3512533c091147e04541028055148e21cc0498095144a293c8f98a4b17e6290c4fbca3b019619fc08f45418bfa4afa0cac5f71ca61d0208aca3b13ee04545298873012228fc049809501321a040ca811514a61a0453489f71756296c5318055148e21cc049809501321a0c08f811d017a038c3348c110cce14042958711089615040088a4b098e0c2c31f419594ae06545339315023e140406585412676290a5d8c6e1170927de08a8a53293e01a4035804900da011c0258f4317a62ec4537811514a61f0c5128a4f1bf2045443989f7098e294c04c80930a8e14045d58a5b14c601545238091147e025418d88f71476011408f827704f6) (q (ReplayFast.packedGroup 6 0x295e02380011879293e0008047202d291e02380011df928de0238fee946700040238fb4945f00040238ee2921f0004487490d80022432515c0011a41289e00080471e3924260008908944b00045bc4a238002011c5af492d8002011c4964a1f808e000470249158002011c48a49238002011c491407b8002011c03d4913808e244a50bc0471d11014e02380529243011c4904a13808e2e0a507c0471a09282e0238f38940f011c5b14a0389de16d2500c5dd0e3d27feaca8f331549274661989d093ef2744005c00b119927465a08b1d2b6e59bc3b848ed8fc25b62439c9ab23c917261c1972b06fd0b2693282c924cd15062a0863c8a93499434483648a87499487f45418a9213e225dc7ed0ac10a2e570904515bd093e8eb947a829b1f145a140ad808e00041968b6b1b56112c78791970b923b8c05880ad117e20141ed4117a9da2c9a06ec99f0a2502de59886bf163502ae54f87d5164d00ae0238673005501ce7878ae315be19cc219402f87a60f6c0a6817c805b2a743ea8b1a8057451c94440298d765a8a000c0290002282c1ce89fe800300ac0148001097628bc4ff83b111da280a015cbd30053289c0008073097628bc34493350052150451b824f01ba284a014c9ff005e280c5158029005a1f3c12881db03a201cc4fb8a0700021a241278a13097628bc021802b143e148c5ee8ddf2d2a1c448da93af24d60d7a015c0470a8228dc039861d005200ac33c8ee5023a046c45c861102a223349b78fee805f00040398689049e284c25d8a2f005200ac01787e5022e281c1dc89ff25ca02ac50f86790cb6047408d86f7034202f47479338815701cc0008689097628bc038c52325ad01be7c38748800312ec51780ab049e284c03980b7140e02145018a47008e285c25d8a2f0156093c5098073016e281c0428a030fb201bc40a8541146e01c40168029000200ac128825303a20a8c183896f12ae07941458a0b06e222ec6998b83119a056c467428b816e281c50b824f142600a401583b310e60d7205bc541146e093c50984bb145e02dc501854300de28cc1278a13016e280c25d8a2f07224c2450540b793fe285c3ec806f146612ec517802d005e1a046d481d103ba28ac5278dda80df285c05b8a0700de150451b824f142612ec51781170722282c02d90db141d045e2a08a37049e284c25d8543145d02de50b80ab049e284c03984bb145e0214037ca0313fe011c3e9824f005a00a4037802b005e1a041d88f3b2a26094c2a3811d054617940a889d08157285c2a08a3700e612ec5178029005600bc05587d3144e02dc50f86770a8a151c32c84c70bca22f43088a230da627fc08b8a070c8a02f479d811b14060e246e580c31455045e0238541146e093c014806f0056462c1d48e8713a2047205bca17015601cc2a08a37144e1a0c05b8a070fa60a2c35d8d9b022e28aa145c0730fa600a4017863d098e27fc3408544822f01cc97284bb145e00bc0ba8e6b140607ec3c384c713fe1ddc6ed40b7944e295c0398683097628bc43e8117145602dc4288b9f11ce1bdc3338665140214a43d38ed101fe12ec5178a7327721e0450787df21c902de08b8a2b144e12ec5178073144a1c24388828b016d289651380730d0612ec51786650a5202dc7689403140102de0398117145612ec5178a2714ae21f41278a130022564450190e5144a283c0e8946b08b202da08bc541146e093c50984bb145e045c5018b9f0a8704ac507805b140102ae0558a32822f077451240ab849e284c50b80ab144e23dc51587cd00e600a4015802f0a86287c33b85470a8a196432d85e1098e184437b8a230da619143a380bd13fe068408b4543849e284c0558a2711ee01cc25d8a2f0d06150c0d787110e8a2ec4333866524ca1b940cc85290632129c27c9239236a435c3214543944e295c2a1801094af01cc25d8a2f0c6b1c3cba14543897628bc50b80ab144e093c509805d0fc6280c039868314561f34014802f28e617842fe86350e4218f426385428c6b01cc3418a2b0f9a150451b802d005200bc3328a47210e18f435d88cd04a21dac2a140ab944e12ec51787db0c6a01cc3bf84ed1ef2074449b8a170a8228dc1278a1300ba06bc52b806714e629bc8da929b140e02ac5074a7383a207b40f98a7294df035c098817094af093c50981af011623dc25d8a2f0fb60c6415f952103ee53bc255974d077918d603984bb145e1f6c3bf863b0c6a33c47bc81d1142e150451b802d14de283c5e38a0702ea295a537c073097628bc49b824f14264a6c53788f7144d33c60398389184e2f4e5038b9f875227fa539ca07140628961d38a2494df12ec51780731ef207443ed89370a8228dc1278a1314de017493281af0632548425590e1140e0e245e38a0e94df01cc25d8a2f0fb63de40e88937142e093c509802d2a0e0c6c52bca032a2627fa483d50711c60c646c84541944e15041278a1300e612ec517802b11ea23043718a232686295c47188391086307c4bc866f120d295e2a08073049e284c4608a230dc600ac5db8421084613d47358fc3120f1a0c2198a1e8a8301cc5158a2711821b8c51188c3141e29bc5038327173e15045198817120d15061278a1300e6289c37188f5173e29cc4718bb714ae280c25d8541145d2e7e52b8a03049e284c51388f514561f243e68a33003a) (ReplayFast.packedGroup 6 0x3d645eb546b9ada2fe495046ed8dda2f5aa2dc10b16cd27060958ae493374a0459b47f9990e2b9217aca1712e5092629085f50ad1071e17a8077875a01dc2228e2d1afe071c47588e908f211dc465818510a209241b9836f040a0914108823f11762cbc3b79255165909261d684451c622ef47168077038e1b1c489893b1426266c6bf847707da285c23c88e910a223ac0c28e13163e1fe454392c9023200ec1248b05117e3edc3aa8b2e8ff3188c08c8a86838f0eb42228e31177a384c47581851afe11dc1f689a7122624ec507847911d223344e087f9117222f45b18a872592091c12187fd038d1fe6489893b1426266c50b88510c5a09243fc88be84932c7c45d80a9124e033c00381c3037a4b24a898249160a14443cd92919f6e2cba4e0c3ad08f24a441b9836f16c6090c198862d023a033a17ac3ad177a2c7ca2d87071dba271c4e082f5191a110c4a9899d165e38c4474847900a621440d386c71f6e233458285970fb2408aa2dc8eb134e3f2c74740df9c5a2ef4304867317be373c7b68b670886037a9e3d3c10bee17f49e38010a8a3217c5115431840a214492a5003a006287aa04c16d084e0d6aa01c92d17c608621b4c8bd06d1241eb2a8906a7ef595c3c053e98e761cf4b6f50a9a15249b221ec06309ea10f49f2d0d70c8942760ac909ca7ab300c50753cf976e5a829b8cfb71bbe2f743f088712d0d4db6b3e8d44920f20e447989370fb62edc5d58906a6b720fc4715359908235127d9c28305023eca9a8d257031e06341c0534d831a128299dc6f70d723b5a99ac5d924d90a3e008846120564cd406b816b051e0f8a99ad1650d9a5ca429752ef80a6265a96bc0ff23bd40b6230902ca5ab06ec0f252c79342283a95dc81715f104563f586ed183e045294bc1eb0b7d4a260418640a50f0234044958aa4f30d5432252718dd620fc27793e4a4cf2f5c4718d91063227c2931c41f1b7a238c3758086a4b325d451152378a523c328e7c9872a0e598c300437581c60dd2842c4f5210946b642895f4a34f01ec4b98304a33f199c96a86cca33b0af48cf519986f602ea8b3c0612c0e0ae44f751639272248264ac851192945763f49131876a49d2890d65b275d446e0128644a22b499432251078a02376a87ec0db29d6019a813ca1f204d43e663a877ea1e71914b668786a1c732ac85b9227002143163f38fdea17b230c57350bb8582006c0ff4f279e4e2a92853c5b10efa4eba84dcb290d062cea75dc7bf1d76216469588e69d7724143df909b17ea061c51188591d76557446788cd02b60a7c2c78a12a137216444482cb1a29424e559913915b9421e42895f51e0928ee0fc83b514764742842c83b0f05278e0ec840313c507a60f4831504e9309e0f58c7c8f4b2a3433c8b248d632a2c33c8b2288fb16641ef43e185520f7e0ad8a3687bb500c1a242e7904e2094507429382ca0ef418f41618a5614a40b08083210e07cc17387850f0e02243d296e907be537a0b0c52b0a520a4c1ee95710fbe058407f8661184e190c1df84f50ef650620b0c52905260f7405d83e102c219140b186b102850586149852b0a5213d40b0908487bb48e4a0442938a5607cc96382e706be0a5423e808907ba4f3c84282932e065ba411783be852701841495087810618e41738199033a199a173c01118a20b9cb74508580ce07ec1af89c5052a0b0ca8f88c682c302ec0b0813106be1decab8506793e62ef45075065921224b2676cb2f19da2c12831c35506a209f280fc90d129134be6978b1881330844077839901320dc42298451065e0cc45cf8658a02f28945074ff189ae2f143b682ab1e713fbe50f8a0e9d2b4a6c251409981de0e641b9400180020262023c0471d2933f60238cfc9fb3011c97747618002011c3b04fd78002011ca8e4fd58002011cb9e4fc3808e4d6a19ec001008e0cf25b0c001008e2d825fbc04717ed382e0238e0a9f77011cba04fb58002011c8d64ca18002011c650485d8002011c42e40df808e000406f4fb3808e000494b44cf808e00042674c03808e00046014c8b8002011c6454b73808e00045b94fb18002011cb8949818002011c4c04fad808e578a04ec04701393e9e023800120c53e7602380011fad3dfe00080472ca53dbe02380011f4d189600080470c490d9e000804706cd272e023800113953db6023800129813d560008047220d0ac602382b09e9f000402392789e8f011c000962e99ef011c67b4a618002011c53041498002011c0a44f39808e52621c9c04700020e4a799c04723313c7602393589bff011c6ff40098002002274ec0471d393c0602380012a350166000804700b1348e0008d229dfb011c00090ba9ddf011c9ea4ee5808e458a609c00118253b8e000804727ed3b7e000911a9dbb011c0008f6c9d1f0004023915c9d13011c00092ba9a6f011c0008d3696ef011c0008b769cdf011c000934c9cdb00040238eee9c27011c000901e9c0b000488a4db58002011c8ce4d838002011c7b74b75808e00045ba4d25808e4a22690c047250d102e023840a9a0b00040238edc99f700047a74cf1808e43f261ec00121f1044600080470221017e000804700bd275e00089d697a7011c7bf4bc78002011c8534b9f808e43ca5c1c0471fe12de60008fac96c700047a34b5f808e3f52539c04700023c02537c0011f65))))))) (q (q (q (q (q (ReplayFast.packedGroup 6 0x4d0c930855510f220e449b88491122225413d95fb22321914a7b84ab01fa2cec5b3856ea2331aec36f9118abf7540c04195faac231f74b9f84f32b761f743c28c6d045208bcb9380432bf6036c041963500cd57ee88d835aa41f0df490755898fba148c08080ff09ce56242625353886a117c22e88e910a24a62915c1f30f0a1e0426388150c5e233c05e83e5025d07b60f687df24554c36031868326194c966188ab6a5df066c99252df8c7a190427780d700cd4856b7c92b6a37b0a5431c87869b0b0c6c2518c0d23da063c85b4281917e0cd41404c5f8e9a317c6c29402a30f149496f513d85063fba7b5c83917fa1f6c0fd969c8d6f1adcb084dd195462b4455d95fb166936b600292ee9a9335243618a129a932c4c3638a1282f311d40bc847a997f1b24363862f06920d1c89381bf080628668de8920896b2c4c33f80cb0c5e131c1d4862d0d921b1c0958ae30672462c509894d096a35dc1c791ff069a14dc45d8dad15ea0f9426484d1095e2c145968a1917ef012489e4a1988ae232411e87d51ba24d4c3ee8f2b0f0a33a471b8a190a4621764f383e2896b2c4c33f80cb0c5a1b24363918b1242256431784c71192074442e80070992134425784b3096a078c5828b2d06761f5446788150f061f746e8935290bb032c33f862d0d921b1c1d4918b124226444ac8a13129a283c42e834718ca06f4512485d8cfe032c1d4862d0d921b1c31783fd067622fc89381bf10ba137229bc3a9019635dcb18834d065228942018a0e816f2c4c06583a90cf602dc316862f09921b2417c976f0a6e22ec0df9187068e100c5098921129a256442ec1e3197e170e7b58f3a8a6f2c4c36483a9117e06f419d832b144a0ac446740b79626032cbb78b2d075222e445e860d0c1e49747438349080614dc59880b709a6170c7ce87e91541170e0e884c709a61e0c4908053102a24244d481bb101a20442e1916c8a6f2c4c06583a9117a0d240e8925d08063a1c307860d11725dbc596867b0fa645cc05b8f9d1426248426386211542242446681b9102a1e0c3ef8b2f0f361e6429b8d4910b902de1d48b13019619ec464862f0c6622f4306860f24ba1aec90a86c70d92461c1a483e51196100cb778f9d12422a8448481b92cf202dc3e98b130d8e1b24509896f1542283c46496ef02562b8c5fb85e32002222442c886126a6287c02d9739159d59e606583a906920744bb78b2d0a66011447b967906361fa45678c6704ee0db4bb684350bee129caad81af24195dbe33d84d72ede18baa3ac5f70bfa23dc9bc91b5181a063c0d88c5128e95dbe7c786c91fa95db618d80cb02562b8c33d88f72eda5dbc59684d721e218bc465925caedf0c6c47b87e9116e21240d8919b21c251f47298010aedb0ea4065867b1f1e18cc5c6862d165a134c26488b9117a49743f48e870692100c45b88b512422054428890903762032bb5c31b150e0ea425c8b130bfe2c142fb85fd11ee2edcbb393cf0d761ce4253974d159e0c945828b131f1e35dc59681d10fd21e02bb3c815107248f459657658d0e5d92b07ce8f141e284c4748c03129a583a75fc211021d0b6e1d687d506023afc24e82db08ea491c23c88cb142635646f9894d135a16f42f38d7f2ecd0b6e1d68301093a1f5475f82db208e43246ac8a131196253423d8179034e5dac4d689d70b760b5c7c185e6aed70eb4180849d05b6239a24ec40109390b6e3ea8ebf088a0b6a75fc82f1d7d0b6e16d885f143e4154507576786021f540d3888105b23e0a440c8810b7a233c50f83ff141d40864189021119d3e0e1d88f82aecb148c3f08ce9289a03fc33450dba1b62dd455c5763950e2b8c1ce8b5108960cb4bafd1891f693d361928f4ca4e301ec4b94ec18bfe1a2447886e30e9603649168641036229340338ec124e15d76308975b9dd22ba2baac7e709e61a242ff97510ad607dc0215753965e231457457518d1249947ed57438ae21af43515741876617f42fb974d2e8d5cf6a1b8cccae5722e49d8862b0c5a12cc269875d29d9556e47b87e90636556c8f6572983ee3f7ab8ec3fd1b9e233cb8986c505cd130656584c120b95c4e4a28e99143d5bd62208acaade74b4c97a56d595162d4456949a592122692b65c2ff2d955b368e48432acd70194b3556a180221c3cb27567d82da1d2a8a9cac922a62c2a977d2ef09b935ce6b9862aacf72acc0658a80acc7029c0a58128acb728641f156579876288a5f7cbef1b9613c48da5653a14a3ed2b17c0532cf5581e1fb8a469e0f29344f546b59e0e16a435a5603901620342b9857505060a1445f8335079a28ac477870114450a0645f880b101a0ccc2ba85710502405aaf7c2052e7d578e4a289fd1445549ea9381a6ab2b36d4507557b9c0a1dc211bc45d046e4cb2a93c92312a1547e2f3951d80a626c2a8dc70111dd0b961729602a1b34364252550190765402a87c067236a05b41ad5509a5c63cf46718e4d054a0f7aa83c967144553b606280cd202d243e487970680db0c6c3f1806d0f51537ea848b9ea9832bf41cb8ad6a93f49341a6546b89ea37a297dcddf0a461c5497d4f59a8d6527c7ac92a0a93f35b4371866f1a8a230447188c311ea18f42639397293e2c9c57e8c891661527e6938b23043a2cb27acc8d728d635b4371866f0c7a131c7ac94998d62349ca614f598bfe) (ReplayFast.packedGroup 6 0xe240f58c7ea25f44bc5988e611656011c5898cb315ea0e243448a87160a0e743e98acf010e16248d088cd119e0f941ef82a906b20fd40fc8ae3165a2f0c02d8b2ea34344bc40c8b30a25f39845958047162632cc57a8389150e0e741d88acf154245745968f330d1244bc5824f33810e1b84ba088f7170a1d04799847f1b4e30866109288a2830d543204f33810e0c6c251974d1316529a023d1411cc20e247cb8f71008e2cb454383b1154207e41ac8a3f07ca393459849b3a14a287c79940479f2e26cc5718b2b1cc22a1c1d88aa123422cc447b831b2e82011c3da87b9116a5834597404795420c6c59588f713662b8c7308339071249144d188b511662c143f18815289e011c597524590a2560a8d0c75f067221f43e488291b361b1c364907f2dc6556479c91a0936739848fd89b3165a2fcc7cbcaf519670ebc54349b39cc22cac8fd83c306720e2454383af073a2bd4567840d08ae016c59789b3166223dc65949b38e9a1ee475c88291b3626cc46786c905523b9265fc829197e3e5a8fdcaa107622a1a8b8c1f919fe52f28a0cacf073a2a1a897c7cd0185446e3a6886d16e53a6e35d85b49cc32ae471fc3a9150d220616b940286831dbc1a088ce90af0b5c3ce45bd82562b8a21fc7c9105216f442b90dd1b36165421f4857872e01fc197912e8b7b217c42b443f8f9220a45b38ab9119e0ffc1f283971b36056c730914106c6284c4af8e9b178616f410d836d08de10fc4448881111d16f63e488291c7e37cc2de88569d3711b474d4e618f920d8c236882911760c946cd88cf0ede4dbc55c815b07ca0ffc74d48578f924914730840107fe215a88cc07f065e0db242bc82919c630cc758874f10ae1664507895d134245b44088ff783760a1a74dcf3903a256b26f2c7bf10b223344438a338b2a0f7a4a0c1571dc924360dc940290cb0f9c1e183a308da5ac46e28c87187e11dc23a8d7f059e248c4e18707016e1e361d18ae3064e0f9c1a3846d2d621c1423a8477260e054461e80a71fed079e4868950816f321c571407795ea2a1c30e81d100ee02dc1fe8b67160a31dc40a87e723f501de3af8af5134e19245438bbd0f1a0aa45078a1712b6079c0f292d5037e071c03b8db511ce1704409478d8ebe21f40e888d1119e20541558f79141e284c50b8b2f1c8e26b44ad875503ce07943e28007037a06e4837879b117e21943108e010a211e2e3af88c92ce91c5e467881f0556285c4ad81e5037a1d7469e44678eb2242207bcb2f064a3dc474d8325226a5ce4522861d01ee08542338a231a922e34519446781ee1e2c19291352e72291443688b90e2e119c543478b842a5ce41928a450c3a1e343c588e9117e0dac5b184b9150e45c408c40f7864a44d4b9c8a451ad203dc63885c50f3d03de30e8a1f1446248c5078d49128247744668b8d0b36379407b4f718cfe2a1a76cc7b916593b5e5b28b049c831dac7204ead89a21d9400088be997f20a43e496e30cf60be446784d721e233d4154939906861d4c3a88f39022203045434c35830e35825f6c62f2732033a5cbcbdf23ba3fba38bc36b11d630fc50f8a0f23ba3b72359c325226a22fc83b8a4506e20dbc2338a8523ba19645c18d6088cf0c94065838f0c5a046c1208cbe85272b2c5568a7b158e4fd4562425b963a373c5784107820e1acc2798dcb0fba1e140e895bb18da20540e4927723f202f4815829304b6035ca3d8e4908ce341c2e583e5119e527c56145cb97e20f8a233c7dd09e6041c6e595bb18da072493b91f90d66096c06b954f26865c04815933b1869096e3ee84f3020e07243c2851d0b96096c98a4293820e1f7463684f32b76072493b91f90d660a4c23387dd21ce13cc0838dcb18da56ec0e4927723f240acaa78e490d72231a233c1070fba31b427995bb039249dc8fc86b308ce0a4e031952301ae230414995b488cf1f7427981071b9631b4add81c924ee47e481593432e021e1440a954f1c921b342188d07118e23e435c8ae528263ab47669083247e03f412c84a483931f746368107109207242798839126e1accadd8bf122c20ddc23387170a3a035c8fc86df118d1c5e08387dd09e61e146369605262a224c5f64467918a0a4cada80d7026e02ec0cc83e286ef42dc94c4293aac6160a0e4c16b004a47e2083c7dd26865c04279878518da0a4c4248377172e07cc0e581c9020e0ef494292c5118a119cac0871702660f8c0b3819e9a07231476b4b9786ee0a4c3ee970109e63cac636884901b61914012835b077e058c7b888392b762fc488b80bb118e042422d966086ef1f746368293109220e427995bb2c222e5c79580db1ee21914463816317e259841bb8463216e49525f8d57905212e5e3ee8c6d05262124279878503e608bc66983c124aa4a14008974d0356224444a8d032236129a149c7dd008613ccadd878518da172c88c8843183e364432280db01ae53dc0b282932c222fc41e088d705c615be22e84a685271f746369119183e13ccadd8d910c8a036c76c88430f0a0744149856f118648845cb429381b653dc46b8292a2334f9488c45cba68613cc3ee8c6d2c8a56d42e59516a7cb1f74279878503e656ec63692772a461914aa795b5010544663ee84f32b7631b479592772a464f92233c4670fba55c40c7925305de10d43d7851d0a4613cc3c28c6d102a)) (q (ReplayFast.packedGroup 6 0x25ee18d83b909451cf63da840d01da2cc447b87a311922a843ec87c50f9e2c145978b2d0bfe42dc6368043035e54943c095212c8a1d1c37981f306e704dc2e5402b80e61e8c0768b3101322a840158a8681330ee4922402b8f46011c0768b3100e62144474845111ce1bdc5b5837311ee0ce42368099160a17fc05981af0e8e1d2435d86870d12234458f8b1323ba00aa059d0b714510266340803b212211b476e9159054e304a039c37306c603b459888f70f46011c19c846d00e602641b58a8718fe0f0c05985e10bfe2c14022868128ea2a8401d90150a8e14044bd8815278e04fc0d0873d0e5a0474071866b2ce525ee46688cf0b32056c77284078552356a059c7a3008e01cc0768b3106d631fc1e18a8711ee11b445a93c1102a233446780b3165a2fcc3ed812d94522a82059c15b067248ac0e882a91dca101c9b7897b117222ec3a987511286289409680e7217202ca915c15b17861dd459785990fc21f8c7728b051542356e1528ece86d70f948da88cf0bfa20549e040998f46011c0768b3105e60c6c5508099160a356c1b58b1f150e456676780ef18fe074479d840d2171356e0768b31063602645828aa105e601cc4558a871f06081410887ab165d0dae0768b31062630943248099160a0c6c55082f30f46011c039837311ee11b454386811d9e00ec7c18205041a08447da8b2f06d6047479d92550342054459687470352076c35d894d119a20cc509409981da2cc418d8aa100e602647db8a299be22cba04cc7a3008e01cc0768b3118fe0f0c54385ff06362a8447b8b1f0cf2356c45687e10fce2cbc5968a290131356e5438b1f0cf203b4598831b15420c643d1833908da205446688cf0d76056c6ad8067109216245968ee503b630ca6adc5ff0362466c0bf86f71cba356a039c36301da2cc447b87a3008e1ed45f7831b06262a843ec87c50f9e2c145978b2d0bfe041c3bb8c57008622b4a928b13163e59cc72e9645109246d4039922b2dca04dc75184832cc10dce0768b311c5e114c58f88e910a20dcc5f7831b15421f643e2929116092fbe3da80ed166223dc45a8e55160a1f64022947515410dce3d180ed1662114c47581851c5e2c7c023919706e622ec10288e910a22f345978fb724aa2c140c9cb2d02165d24619936f1a7233d41f040ed81da064c56787a3008e0f0c63f40ed8f4603b45978bef067211b443e92c31032393467192e3110e056c15285951dc942766958edc832742740c98ae2a13b1e8c0768b2f10fa427488ed2c311d12fbe43e8bef240942761d98435089e4bac9588c1518862c4c4d985b7227e00440808b1e81db1e8c7f58bf510b21efc59688e7030e447456783b303262b8c226909d13662c4c07696432a122c1284ec703213944763d18bf50f7e216447381871fd62cb48aa8f5b15c62fcc5508367042228c476e4f59ac3a06a25f7c7d50fa62a84582887387722fba3d1cb3325322cb43d188170e9e21544168d272ada203443f89051896164c258857705a625d44eb47a396661e8c33e8acf25322cb43a7841f16622a1c8ac835907722a844ea8b2f223a21cc175936d1eb121ce0ea8b3111862b8c4ea8b2f0f9e0e74af88b5123e62c7c120936d11da2c4c5828b631a6a135c439511d8f9e2a1c1ce88c326062b8a3d1cb3325322cb447a841f03a2447447190eb199a0ae40fa81ef14e22cc49a18acf07665d049699437116e0e0c3d191dea23b4a640e88b2d223a0b0494c88dd11ea4b549a18bd7260a028456781b107665d049a485c9184a466a9a1c1d125322cb43a7841f11862a1c571839d25aa2a843e789d5165e4c0e5a88b1f26da23b45898bc516094b5620f942d03ea4c0a94cc8f5083e230c94c81fb03f2333493b96a3036220e4b6f838907664b1663f8acea533230c20f867d06b22b3c1c48c7ea4ef019c666974ea3f7377c5ee90ff0e2249aa11bc2370d0e1174ba691a1984a493a67fc1eb154108de11b8b2f07660dfc0c9820515c6192467f8bcd1b5e1e7c227912f8b8a3b7284ecbf510b21efc21a844f11ce0dfc80ccedd040a28c211bc3b30d0e5d942918b650cd2309411b92b099ff42949738b312eca2cba63fcae32ec60cb489a43619ee20d8421a803b008e31fc96488ea86c31f641d9837f182a08140718da91e76074405e862319fe0d8263fc03b0fb2183c30688bd08da011c21a8457187e23a457189b320f640644968c1312123b3c0dc8f82988703b45954c398a3230e2090c3b32e9a12840da818d25e903b61d98ed5154231fc8f88359150e010c05e81d101da4ef4890806701064c1459682b90242310c58284e50c7a1aec6cd8b312e824f04b4996472e8d310e1d98c0a82431f3c1d980470cde1a24582803b1b520814090811a81db0744543846d008e1624621866f0d1203b4582803b1d9e046ca9b811f054a05dc0d4891312a1310e37081d1150e0ecc6058c43160931fe55083e5083646d420692650b122b8c5438c7f017a03b431e84ef160a1a042c480ed0c3a011c01d811f03422ec4598907f11a22e1e0aa8a3681db187423680470cde1a0c3448b1f160a00ec08f811b01da23440aa86cb170e06a263fca870b12499430e83b3008e0d742a181d1163e19e43208689160a00ec76788cf11a20a9c84e8a36808f47ec73091a11656011c5898cb315ea021c89786e11842) (q (ReplayFast.packedGroup 6 0x7246aa8a868ec320f4aaa87a92afa5c9c9f787848e5b04345998b2d0e5a1d8404c8b048ec31cb411b8b31021a2ccc0158ab913463214550472d846e2cc43e687cf160a268c5504717821a2ccc11b8b3100562ae438b85fd253616f238bc3e50e2e205408692a48e2f0f9411b8b31021a2ccc02388f700562ae445688b30f6a0c6c24a83131542234409586bb15c61d1c3a5929b119e1bdc612866f0b122c7c38b8b2d03ba40947bd834d194a1dc43148a368e2f23ac3da87e70fb62c145978ced1c66412c638850b117218540c18a0b0f35043611b8b3111ee03b439e872d165a20e491d96ab0fb604345db85fd1166123c1898c25165e2a844ea8ea9159d043641c88f70e2e0432396c0ed046e2cc439e88f70ec21e8c38b872d114a129a3d1c761046e2cc447b80ed00562ae4b9e88e3102a2f5c0d8874f094e0c6c88f8aa08ec308dc59888f700562ae41f28413176e2b8c2fe883f11660c6c77d8aa08e7b23dc39e8bb70dce17f441f8747092a22ca39ec8f707de1c5c5eb88a51a811c5e2fe88f724764f3c455855a87df23dcb9e88e323362f5a11bc2371666230c1f784b5805639821f7cae310fa00ac55c90e5091600ac55c8ae3064e08dc599887d01da11642c486e7258612d45678717165a16b441688e707de0fc42dd8a4710fd1c5e07695f519a22cbc10287bf1a2916b6596874f102e349c1a38b71098e3bf46f48b12896b3d8c571448b87120edc962436191ce23a41b08a13091626b403c909f2e290d8643e86c70b2a2c4c6f28887165e1f4c1b09204846f21f40158ab908da2064961918b1c9a338c43f8905080a097c169848b0d8e165458988870fa62c1435d8689046d122e0c38a0f1426287c4b789d72a2a4abc800425f901a203c3ad858f0b824b1c2bb4237903208dc43e802b15724b0c75d8b2f19c6241437b87430342097c30e8fc3105a221c59687d306c3041c582425f950e011c58984b9096a19fc08c90092c7d08de11b8b330bc221f40158ab908da462c12f8b2f2586206443f8905110e222c95786f7030e1f4c1669001160a2d94801896c84bf08dc59985e110b21efc70d423780562ae42d68acf072203b411b825f082631fa12fc8f50bc221f424584a703621ce403388e3108a4b0c4168b2c846f21f42f0871711ea03b418a8ccd046e122c1b088e308b2205412f933714d22cba11bc87d0e2e0c3c5db848f046d1c5e015861a8b5b21f401585ad0c37230ca8545ad81da0edc22c8f77046d116647a8bb7209e128c0d88800846f23d42f0887d01da17bc2fc8011160a06bc3e984a925863d82076c02b157238fc0158ab9046e2ccc0768459166217dc1b585bc88b310d443e911c81db08dc0768b31166610d40158ab921b62b8c474845710c22b3c192919708b2379a076c237166603b421a802b15724f0440a962711d2115c5678325232e379c5c084599ade3ed211bc0ed086a08dc4948b3127825cf45eb8c0f233508de21a802b157208dcba68acf064a0dac571845907ca2edc2fe8b31068e38f48cb90a5187e379c0a5965702f911660158ab9064a23d4245887f166217fc22c8b050c3a2eac6a28b2d150e20545eb874f0f9a051c7748eb110ee379c5c984d50996014c073861a89171b9c2d688e288b32c4c0158ab9064a23d42ff8b052ece48ec47186bb08b22cbc5c8976b1541116633d87db0fc62cb455081dd1f410dae22c9218846f17dc88e40ed81da08dc170802b157217dc45588a5002248ec22d85bd16650d861798b31240a4b0c44640ed81da08de21a911c821b5cf441c88e281db4e3c07640f791862cca076c31b15420c642448483091600ac55c846d0e921d1c33796c30d7649945998b13025623345228ae3102a1d8422b88ad165a2b3c3ed80f681331d3c0c9402b81da2cc447b87a300562b3cba0810d0636026445a836b0fc625ec6fc8b2e821b1e8c023802b159e1cf40768b312e822a846218b13150e010c7b88717165e31b45968237163e39742af884b1fba356c58287e706c2043431784c7276a1592086c0bd021a47c432391b50a0213c4ad8436188da0d8450f894b0352047c05e8a4323e1356e01d850b14c20d86437905711d108de3d1802b159e310c1d98c6d165a460c38b8b2f16263dc45438aa1008e1cf4236823725ae2c1486991df095a00ec1b081d101c60944b8d8c0b023a082c0608d7f03ce06a2636c717165e1e8c0158acf18862c4c7b88a8715421cf407690132706355411b8c6d160935565898b1f1cba157c5e8cfdd172d1c5e3d1802b159e310c5898f71150e2a8439e80ed06721e245e88b2d18da2c1411b8b1f1cba3f748ee8c330e2e07547208fd70ea22e52636cc4316263dc45438aa109ae0d84a278bef8c5e4e6470080c1135626b47028a1319ea0aac3b84bd180562b3c5438aa10e7a0ecc0768b310fb646bc0e88a29160a57bc6d44a2987664d4ca9297468e7b03b45989741076623dc3da873d15421f643e287cf160a2cbc596952519860ddc22f97468e7b03b4598831b17de58345978a3f1db102ce59687b9165d01ce3ec87c50f9e2c145978107165900ae0768b3111ee01cc42888e711d22dac37b843515c610344bd8aa100561f1439e8b2f112a2f4485b402b81da2cc447b87a300e62144474843516d62b8c206897b1542239c37b802b016623340d7842d1aa9) (ReplayFast.packedGroup 6 0xc560158af516620c5440b8d58884300ac57a87e50452230c57188652c122ae218ac8510f5508de0158af51662041c9028b2d016e377c58f86890a662ccc47d882916d2366c55c86bb06761d143a08b89227e08bc2f98ae32156565c67f93b881eb2c4c0838b2d00562bd456780f50fc22cc421f8237166503d607a8b12846f02dc06c8b31005659a443f40f580562bd456780b71bbe2c7cb3488e910a22a1cb3986791792043c45e820516de44ea05bc02b15ea1bdc7b48237062a02dc07a8385165e108459687e10bfe4d8458f938f13e6323c71689fd159e122c589868929c23b142ec9685002238dc1c383811a0e065c8cc84b981060f02245cb1f2c7e19cc5de8b9688432c7c0838b131e1641121c2c6f71b5d0cee125928881eb02dc023802b15ea08dc58f86f7160a19dc6478e2d13fa412c19d8ab907fa03d45978ced0f86142c63888b90c2a1e6c505836193c2500a07ac02b15ea02dc582833b15722d9c37b8c8f159e3da407a8361154257d42a940f58dee00ac57a8315016e08dc58f8b05191e0cec55c8b6711ce27f47168f6910d224b449f80f50a025814085433b8dee00ac57a8237163e2c146478acf1c5a4e3c19d92eb15422a1c1b0c7d90dee00ac57a8315016e011c11b8b1f0cee323c3c488e713fa38b4475887d1ed200ec8198e89125a14045f196051e3e2cb42378d3886772c1433b904b165e33b471987c30a1631c445c861501c61e6c1028a0b070a0ed455040b7966600ac05b8af4862b366459842cd915e1cac4584237805630949c786f711ce23acb348863165e08c49f88386816f1bdc46180b681db17fc3f388b48167230c55c886515c50266550802b0f6a1f643e787c5160a2cb459785ff10722ff4a7f8986805703b47b48099166200ac5998819016500ae11b8099166200ac55c88f5150e0ea416688e3279e0f942098ae3064e3394589946b0b590b360158ab9059a2a1c1d481a10d761b8c39a8b13097219fc3168e5d20120462166c0990056186c47a80ed10a20b346668421062a1cbc25342cd91ea08dc04c8b3101da214447193cf0e8e104c2f085f9160a1f4c245888d11d20bcc9144237902a02cc5998099166203b4428802b157211b411b81b1183e2cb4902915f120a21fc43b88891a56061c1669271200108de40a80b3166623d404c8b3101da214419d87470bc2221c3df9205046e2cba19dc8f501322cc466689292bc108de04c80ed10a200ac4618ae32a162dacb868ace8167026459880ed10a200ac55c846d119a462c467840506c10266076802b157223dc04c8815112612d459982370d7614dc3a3919b035e02cc42490b7165a4df4467876f165e464443b928107be0cec89545378dee329c07644b59126225447b883f17ae2edc37481b1094e1d1c177819d0bba004211bcd97013102ce04c80ed036206bc42490b70165026625a86bb046e2ccc04c8b050b0a17fc47b802b157214dc9328319119a22dc3f3810a8a6f2c4c55083a70bfe2a1c02184b919d619fc31988bd1cba131c6bb86870ad607743f38b2c896b12d4597872d01322c142ff88f7046e2ccc2c28aa101da203c29b817f22ee06bc5004537950e00ac55c84b90a6d203e04c8b050bfe23dc07688510d0e511229bcb130cfe00ac55c83a701da214458f8e5d26ce351c4e986c70d9203a47ce8536896b026458285ff11ee03b442884b48e5b026458285ff11ee161455080ed10a21f1459784b5a16e06bc60d8746846f00ac55c8099160a161455088f7046e238c1f28413150e3b0457189ed162508de04c8b050b0a2a842ff88f70d761b8c6668b13063222dc3da87e7165a00ac55c81dd074e5c246758a86813308dc04c8b33096a2cb43968b2f0e9a1f3447b80ed10a200ac55c880f11c60f942098ae3064e0d1c5b680bd0972482458f480f80562ae435d86e3162653ec543472d80562ae471f823701322ccc59688f700562ae439688e3279e0f9420985fd15c64afc7ba8aa08e5b1f3435d86e3199a2c4c14c867b09ae5c8c69a8d368ba323dc49293ce81332cb43e680988b7b21b476e423791ee03b40158ab9046e1ed43ec87c315422cbc18d8a67216e22dc599842d0b7908de11b8b3311862b8c39685d1165d200618d8fa28ba31d54076885100562ae474f8c2917f62f9c58f85010a0a38fc102802b15720c9c0768a870d021d84567880101c617446688aa10076046c05e92090971174647b82ef2e9a0de461285d10cca5b0c471847f0e8d2006336838705de30923b0cf0f2312039c503472d80562ae44618ae3064e23dc5338bfd120e2a840e883a709720d2211bc8f701da21440158ab908da08dc59787db00ba05cc0d788e70dee04ac4db8ae3085a1d1c45b86bb06360c6446688d11542499441284051626284c4a681a90ada2a1a38bc325226908de3aa80ed10a23a7c61487970a12239c47481c9830e0b5c76e410d8bfe1f9c45640ed83921d8459780ed046e2cc438b872d2ab62a840868b3300562ae4236812b0f471f144ef875510da37c45e68daf030e322a3b0c0ed046e2cc438b872d2ab6043459988f700562ae43ed805d115a22bc2fe831900ce04ac57181332cb63de20e4c10d166603b411b8b3111ee1c5c39688490362129c45088a506262054aad802b1572233435d874b0e8e26dc33786f7184a27f46d78b2f0ec2)))) (q (q (ReplayFast.packedGroup 6 0x2c7c4258e2d1f963ec206fc7b5011e2cb45988073008e00ac07b8acf00a22bd43e187c5160a2a842a98b1f01be036451d8ab88aa7023c596807300562cc407b8acf00a22bd4543867f01b201dc51d91ff15710366039802b15ea01445de80470c3a2b8cb5883ed01b1023e039802b00a22bd4047855193e6122e4258e2d1f61064e0859082811f1d3c07b8acf16622c7c0478b2f2eca2c143e680730ebe064a047c07300a21d34047848b1609023e3a687b9150e01cc047802b15ea01444d38b31008e2ef429989f320ce21b46468e8f143e071c47580492591122e3c58cf488cb2d8c45f809986563d54453862e80e72ccc039802b013210fe46196b087c317fc343964e813323a44288099163e21ac7da8d7f07c203dc5678b3111e200ac0288af52eca2c1433d976708f211dc17983e5116622bc47185e10f6a1f6c3f186bb165a2a847d084d720150266474886b00562bd40288b3101ee2b3c339914911e238b44748851187e287c21f88c315c6218c59785eb154202647b58b2d055e34d4507443f80562bd44758ab911861e3207bcb3100a200ac57a8363072e110407b8b3311862b8cb2e832d1c1e214468d886b232e08145978fb524aa34f43a78b2c81ef00ac57a8441072e014430e8bbd11d2323c61f80d907fe03dc3248e2f23ba122cb0782d9239503de0158af500a218741cb8b31011e11045de80d907fe30fc64781c7134e283c50989bd12de1c1c03a846481b311dc467847511a2357c6a48c3c811f3dc4028c05100e700ac7cb4051811e21f4961802b15ea03645828073011e1f4c07b830100a21e24b88843f088a43242f1892d17c63c7c29bc03b150d10fe8a688eb187e11e40bd8a1f125a252c5f1912480a3023c597885911ce23a40478b2f10b203dc06c8b050fa600ac57a84450886014486485e30bca275c76e898f0cee142c9b384e11bb62a1a07bc0d9160a023c3e98b1300a22cb40398acf00562bd455080f7157244c4a7483b50fbe036c5978bf508861114b5883e924de2c7c18ac6831cd503de0158af510ca2b8c18a80f687d3216489f850b16da1e743ac9402862b023c0158af5046f0ff4726408f811e2a1a096cfc90a16287c8f08e88811f00ac57a8b3100a22cb40398acf025a2a848ae8ab910ca2b8c4618b3307fa373c467859d011e26dc51b408f87fa01340d2808f1d0e368c194896f12ae078a096cb3100a22cb40158af501b22c1411e812d15722a1c1f48b33046e100418a88d087d300ac4618f6b2d620f865e68b2e862b06940ac824d8d0232f211bc0d9160a1f64028802b15ea08dc46888cd07fe2a1c340803b047e248402989911362276473c423f8fb2165c2cd9014846f036458287d900562bd411b88cf07fe0f7c7e18599202a2a1a11bc8cb0b3a0c5451b86cb088a292417d82ab046d04b606c8b0500a22cb40158af510ca2b8c4618b331b9e2d9c70988150b3a110c222812d146e1b2c0ec8a4905f608de4dd8ecf12a6069a096c3fd0fb212740ac9593069a2f9445d832b03a208fc7bc8b2f1efe1e6a028c0d9160a1f34028875f0499014602880f715c5014606c8b050f9a00ac57a8b1310ca32cc643812d00a20f941f683e9166643ac543868107c208dc4aa8a0f09aa10fc598809d0bca1db43ba87d71f3110fe6a288151d610f860158af51c5a35fc0c28b1f2656046211bc02b15ea36d46e2405188761f3461f8c871b8a11dc23a817b187a0b3c50f896d046e014450791c11abe0a6c951876e80a30b3c02884d51a4e0c1211bc7cd05f6284c3a78d3a825b00ac57a8cb308760fac23b81a5150d01ce039887d00562bd4220911c80e700ac57a839700e62ccc4618c7e80e72cc40158af508820e5c06c8b05162608dc6fa8f6d11d2323c55c885107c210fc4668815025a1f343e18073165a3de4597412d80562bd45898397166208dc2208df5191e3db455c88e910a20f8421f88cd07ca093440a8b3106c600ac6d280db00ce44a449b812c887f00ac57a83ff07ca2c4c93280d9160a232c1ef8fc30b12166403380db21fe0d7c58f81d10cee01cc3ba853f165a14042858653165e043c3ed8c9880e71f340398b2d03f22a821f0c02b15ea11041cb88d1062b1ab41f04237846e0c5414c802b15ea11041cb83e19bea4ccc51b423780562bd41b180d9046e2c1218ac02b15ea0d8c06c8b0511a208de1f283fd157208dc59687cd049908de030884903f644a494a40f5acd22fd206cc0f5165e036459887bf062a2cb43a683e1046e2cca125c24b25bd0f8601588c32d622fd218ac0f5165e03645988b13062a20541f088451d762cca1f0d75116250c56ba884f300562bd418a8aa1075a0f843c34421a8f612e48ef43e18d1200ac57a81d103f62ae45fc8c93166602f461643158fd65ca206ccb130d12036459687e71fb64994baa883d1fbd036605b8b1301b22ccc07a8b2f0f721d3411bc75f2e9230cc69c936f07c103d658980b700562bd408380f5046e03643f08b33062a59d45b3960b15710936596802b049a2bd218ac237016e2c4c06c8b330056041c5968af5154201cc126c9f3165a042cba48d3908fa3ac211bc0f51626041c5968689016e00ac57a8b31240a08dc371842115420eb4180824d062a230c57196b11b8a11e442881a10f6615443a1424d875a041c5968205045e093419d81dd1571) (ReplayFast.packedGroup 6 0x22ec40883d10d5122163aa888513b516b63aa8be6852f1fa418b95a7115e0a5c0fb85ac852f0ba414b4d99aeaa5d4441e90c49b0b1fac3c14d8387fe284a6b7d28d19bd35ae0788a2a9ab70ce41d4842b02562a426acc7e12e7d3556117973e9a9316ec8a594291db934ee4448597111934e6579867914fd33fe3438c25249e0042676c12b118a2b6a65fc7052e6238ca184d0010611171e3de85c699671f8c659436991760da265ec8bb224d324e305967096671f7c649437986f2483a463c8191d751c7eac88b328d271a4c38f46f18d261bc238dc693118d1bce349871a8ddf1a4c37945878d261bba00bc693002d006634980188b071a4c2c144fb8d26161a0a1c693028500ae27d802a827304e4015457f8afe00aa36dc6db00551b7e36f802a826b04d401546dd8dba00aa2bec57d00551c5638a802a8e1b1c34015470b8e1600aa384c70900551b6636c802a8daf1b5c01546d58daa00aa369c6d300551c4e389802a8af715ec01548c5918a00aa65cc01b0a5249a229cc5392a59171e00385c693a31d7c4e8489f913e5542506c8c914191c5e1c8871699670ee46c246b5a3b61ad2653c01b27ed32667538e2a8abb4cc42ae4c93a262485263fc3f52c0d31c61dc8f3298db4bec7974c5580c64e1a1d0c3a125d925e603189788c0f39643034c438cfe5c6a61ac2c3220130b63f09116981f12fcb2647a58f4a52aa5c8c67b1aad1a76344869c97131fa4af24b818c165d0a5b8c7d91f0509361d8824c94771f9c51d4b6f8fb24052599d5f5267d1cce39996c2966323d492047c18f82597a597cc25280d09263f08248965b1f94a0f421f8112087a595c68521012c7e1d992f4839b21c40e64b13876a58da012c0252681007647a801c960b0ee499c4af58fba5912571c6892d292b3e3ef96488f635d943d84ab98dd63c8a3b1c2ab0ec52a8629995d4950f2f5cb564a69897e4d8a528c18f2559292685b85ea86970d2c52446b98d7200aa460c8c10055292655883af14f10e8e56183a315fd290e3df879894030dfc1d983b720d127665748e1915cd274e31e89bd898e4a024c5c04504ed254e04192892376190a1cfcaed073e2d02492cb41168e2c74b378d2691ab4df440648ab8216194a300c5f90ac9155e2d485570c01229e33f862b0c5a03247aa48a191f61ad2445c41f10cb1abc8bd485b87ca2112429d0d9095121164f888e2901f42cc43b8c651a32075c80b402380462c323ebc80d1f66202a1c6c38d064a35a48c48f4d04124192159c1cb05651e6e8c696de8f231a7c429478daa0e0a1a3c5c00112411cb69fb9555250e08ca395c0d728a91ab62d9898a8b47168c3224653919e2aec1fe8af68c37074c515461588822bda2b8c5750ae2405a125cd91049516b618b82c48aa70e0c6b591de8a6f2e7c195946e899b08640e080071a3d10fe11e87c51b7510de1fd8d2924fa03e214dc43b187a11cc61d8a130536403a16dc685192508de3ea8254838f4c7451140f791721d9431740f592423d5449c8bec81bf55642688d22819b0cac48440b785ae322a059c0e71b0501de2288c5480e710341af835b077207fa02cc82728ad01460f98790805700ac59540479b6a239a015c05100562bd40398047046e2ae2026c67b074601341fd8f89019a0d3445e8329065618bc31684d709920554512847b12aa0c040f14051966600ac57a80b3008f00ac57a8047154201cc0288b3305b6338a028c0471542230c571802b15ea0eb4039830100ee1924b5896531afe11e2023c07700a2187405b802b01ee011c02c81f901be0ed4a7494bd1afa05ac20c838123ae551465c40df80e603dc597802b01e901660398b2d102e03dc5978b2d0e9a01dc03980510c3a01645678a51076a4c646be82051ad60894790908c80b32cb402c8ae301ee2cbc3a6823d0672037c0158af500e601441cb8437065a2dc488c91c11dbe22fa02cc8c3008f03dc59780731666011c7f58b2c808f00ac03980f7165e011c58287eb24ea0ed407a404780e62ccc40c80f7165e13340158af500a201cc59980df008e14dc07b8b2f087e19ec4d381f91112016446783e5297a0d7c56780bd038e2a1a29bc6c908022352266c85900e510fe2f1885b110d071e0d180eb023103de06f807700562bd403980510c3a02dc5b28b0501ee2ccc4d381c7165a07e46e587df02ea16c427b881525725b3c6f0885102e622244438bbd0bc601620e3c07300a2037c65f40f780ee02dc5b28b0501ee2cb4028909900e503de039802b10fa07e46e587df0f0216c496192b91186597206fc07700e602dc3df87d31dae2cba06cc335121101de03b887f00e5023e0c18c3480ef01dc599802b087d01de028802b15ea01cc30e807707ca10041ff83fd08de2ae404782db10321b1c6a48aa1135a036442f8e8e81b3014458f86732c7e01cc43e888b111248143e981f90bce52f46b784cc811f338c03940779c9a01ce598802b01ee2b3c57a85ad0c9203640398b052eca2cbc3aa8c8d179a36bc43684451db901ce03b8aa100e603642d68649166200ac0288af50cf6071c625886911ce171429b854680ef03dc5678073166200ac57a80510b5a023c59687e90aa62a1c98f807723fe44c455c40d98b5a023c59680f7159e2cc406f8b2f2eca2c143ec8aa1006a2d6c98d80d88b5b01cc015805115ea)) (q (ReplayFast.packedGroup 6 0x1adc0fc94e7075e2a3c1a7ca71151509ae1c48ec306b60d6406d806703ea1ada046c6e3071223c40468ec306b6238c06d8bd6811b1b8c46088f1256e0e2403180650bfa20fc62a869d11c61a0c75d826b1fda3fac046426b91e2238c1a7808d04d621ec176923084d722b4459826b0fe5483e02287ef04f9481611085c888d315f404142e18442369c1c1827303320b84234465b8e06196a654c187195147e611785c8a3c3349c54751cb81164cd28ddc76d0f2e2cf28ced56f271546363c391db06bd45f64bf83d515c145ee27295b49373244c4dc4017881a0f8c00b88c4a2db036c0ba87df1b9613d427680670106088c8ce51598fba148c934514daa9e018c2c1513b80ce0d6c346967c901b204440688690aed09d613982750fda0112895d2ab0105449e14283daa24b23cc23f944708d6238cbac8898a23b3a5c10b87571211085e74b87990f2e085c7bf5117a2aa239c4eb88e8860725bc4df830300ea444603c8706a2032184a2850eb8df6231286dc993118943664258e2f1445431e3b687750ea60aa479c50c58d7e3e5a32dc5070cb542e64308302934b26948b64d339ec62aba0f0c2a51d3a0c2469984d512de1d4c0f08774a1572314557508186d6128a1bac52b2ac255f410283750cd9419e4178a12881f103c2088e6aa09f49c4184504998622302807c4231c9137463df91108c0b1a1482d85231bbe010c2b185ab0b9e18125f5c6d31a852d665a18819168927ee4fd8beb022a47e427987eb0f0a07445ac80bd020e403c5fc8abb06920c9c7898d0315c927ee5f587eb09e62d644fd884317f208f43af924d06c63744819c3a915112fae083900f17d640cc8fc902b1a861fac27989fb109a169c99d8f12a0671fac93086bb17d6041c80786891e262cec6819300a02b0ea4542500f8fd65c02805d5f52ade00d2804c08325ca5ba41448e6aa0072d6c3ef93ef0efd3c9e360862a98cf182c4604baf8d762ebc36b45d7a56254ec1c0454f83f20ed498c43ab8f664cb4685903121190a3e6cc868321fe3b445ff866524ae14bc2fb8742848b01e43aa85c50b822fec3cf881305a207041f6843b04320eac122847484c71c243878c250e22366434190ff0c7a2ffc63a948904561c6c9dc81f3051d097689485ff0fce54844c342578e1e153a046c5f7011a23c447188c31d861094aa282572cd60c743f994a70bae22ca12bc5f7011a0ed41bf82572ec2529c12e8f2684af0ed42fb826304ae319c793c5bf26a21d1a2a7c8f111c61a0c904863d02d63c9c63a869d0bfe153caab4f27a41205ac34188f10cd23c9c3664fb181160404388866d181e1d1239dc7db1c52022404585eb063a22bc45885ff0e763b447d84e29a16e17ac91380110bee5a7c4584cb78fb642dc2f59605244e32dc9f785271c513c263ed8d99126e3b647bc82bf29ee019c2a196591e124a1cb118229063a004485b85f71161400600890b720613fb61ae93510e8e48bc349434f884a0d3c7f687e3014217240ff4fedac665a727f5c08d0bee21c445988ad05761f8c18e4fdfa2fa348a7edc9fd19413f5e29484c49f971f6c8714fb38a5e31d450a864303f629327d8cdb927de58127d1cd990dca1b8489086830cce45a476886cd1a96412232fc8f7116e393c39c865e9f431b5436c80669153011469680668baf22a42eb85b49b7f06bc85b48e191ee1d1ca1284951b7d197eba684a6891f23dc612845d062623849e788e30bfa123c7cc865f06fe12445c248e18e4a23842534a5f91ee17fc3f39525116e297c9e74c678bee1774456401f8452007a247c5fd11ee0e041c3848f09223e646338746900323dc4004f9986260bb44594d4b8fb60172633c5fd18ce22cca538d4a85d30c4c17488b28733006405c425380760e641294f978bee1c2c3a34f83877a12927bac13b033d3dc62ff8dbe9ec31fa447b831b035e319c8704135826a1ae2261c4c31fd93d361ea83d3024a048c3fe8283141e23bc37f8a1e9e67131c6dc4f2f91ee1fa418d96ab008a5d8417682768f5b37243d64f2798aa3b0a790d2692aca040458f4efd9972331c38a90e29df708a491f498b8636262a76fc4f109ce46d4b72912091b3236496b41cb9ef21f6cad381cb2b02019c09983e2994f1f6c6318b891c1a0dca2e6c107126e1f6c76c85cd0fb61dfc7bc8107194e4fbcb2c9268994f02344388dc90f55173694d8f790fb6115c9438ca705660f8c09d8137216e562c03396050b9a459a109c7551a2a3a5c9f6821309991e36169878c9db313b43bf4c638fbe54a240ec68509e6416cadc8c630d5e505c03286f09037207440d8a0e9daf51dc0974ec18bf652da75dc4f524f2387a46cd52509d6475c2be8bff1c2e24dc262866123bd16be33e81fb03f207cca8883b3083e236435794092a1e21148eb85af28f61dfc2a983830fb64b023deca2312ea1d3c5d48d1f000e12dc5fd879f0f7a500a754d16108c208c4a434e619b6a23a272ec8f3218d396638a871300213906479841f0cfa54444608cb311c605b42c3806528d138fe67d89209c670f4c1ed8fad024a288a715ce2b0aea1a8a715c8bf21ea0ccc7364e1ba5762bf2707ce0f164d3866af68aa90fb22c32707c8191651379640b8b22802b005458d4ddba65a19b26ddd6f7152136a64148f2715f1276e1f688cb15fa366c57c43d1917a) (q (ReplayFast.packedGroup 6 0x1da695093730df639dc2198e850c2227f47c995770ed2140c7ff8b6123c1236e55b821d158122ce7df924290872a4c55f89d515591816b7593248b531b8c2d486890c0a23c436ec5ff03221d2c0b286408c0b16a430288c3292652e4b9690f68497018412546058c2a23022d4c5a91186181447886e3011a48243418c550dba20e4471816b29ee06448b28bfd0dd717dc7f446dd8d061b8c31e88f10a8212fc4154605a9260234910924d11d630fc4608c310a0e1c0455b8af3159a2b8438b8de720ba3d041f3892d01ce278448445a99186524c04688c10c2a482434190f7297218d437b919e884f38d478344198f1a2eca115c3351455034e0de8f38811b230411580d31d86023420c8ab924550236115808d15ed1096411926c811b034c460808d04563b0c37588430b1210641f294af08ea11dc4a288eb11d22a2459a8b07180606943e6874f2bfa283a136c47508ee23ac4748c3f1afe0b3c76e422b81a6109c212869d0456034c76186eb1086109420c83e5011a09b447888c1107e17f462a866f0d0616a43028af915de29fc56d8af3089a18445ef86dc8df30cd41e68ba90aea15cc832460588762b842198e850df639dc0718501056a21446299031294116a6302847508ee0bcc0d088b711661d1c2ee86932d6a06740cd8d3e84db034c20c85a904d91b762198e852ab2140c5b0463788762baa2d4c0d31d861bac421822b084e1064341863d1da2131c2d481b30e861bdc91d460598622bca283cc3115090d9628386f91ce90a566188b2684cf2cfc5758ad724062c9a115c22b01a6106476186eb10860a54460422b81a61064a498ec307ca0234133822b11e220fc2fe80fd08ea0bcc6d84267884e109434e422b81a63b0c375822b24121a0c31e88db0d6908ae069841904d9034e069822b216218dc30286dd1b220d94342864309ca0d7c13381ef01fe2f2c33380bb0a3e065c37946058456034c82880d30456181485888c111861904322854d256a3b1442888659cee2c82302d0b10c6e23fc4718e350c8a0d7c27796288457034c06d83651572019c115863710ca18ec64c94e3008618149b887f191864ad2302c6850c0a1fc47fa4c9990ca18ec069822b06ca32649b888c322ad326606986390c0b1a1429186050fca4f2a432c0d3045618dc1b288c320b6131c9bb9371256908ae06d80d306ca2ae403386850dc60cec0f788c310ca3b447fe8011045650aa432d36d01a61b8c8fd949321ed18de432965511fd0d961b288c32456230230ad22924322bca1b2c6e301a61a241b2935907d7230c136c26d118106de45e86a881a7034c37186af1b2206dca7182990dba18541af81d1118627fc57b8a89166a2a8c5728d130e9e25143b7843b1b8a166c61f8f4f07d629ca30ac0d30dc61b7405e8615036e034c37186af1b22538c4ff86dd118618dc64c8af68c6f034c37194d08c2b230c91541b781a61abc6c881b704cf0d7c0f782668bab3f5c2c1808b0baa37820dbc0d30dc61abc30a81b71b2218dc4619157008a20ac294808303de4a543f191d88c732bdc2498c9715a118567d78ad10c2a23a2133c26706bd0a569078af684cf07d4a3641b781a61b8c36e88c329264852069c2671186230492094d121e6498441c80d30f6a1dfc93f93170f023b6431c81f328aa3f2caec40d39182099c46190f32482534493081b7128a20e4a8283390c3a326405e8295025e19143bd84ed262e515405181471f96034c15a89350dfe287c55189df166d4986550926115ed49b60ed876e95431ed44ff95a5076a582c5508b0aa4c3326405e864506be131c0e88d13a39a2cd264cc7f9128a21f475386f7160e1bfc5448ae51b8a2144249886b0bd62a8c64c8d1314c149165728faf1b89490687988c304ce3fac904868301b63b4431e81b3098e1ad446b92310e861bdc612923b2a0a2ffc93f9009010608bc3fa523ba1424e5a918c5a90c0d43ce46088c321e648aea589214a1e7099c46088c31fd609b61368af3043a2bf2420cf051ced09b61368b271bda2b82136c6fb190e0874575426784ce43cc46080fd04da2194478922a84db099c87988c3118203f49158d4517ae20fc42080db05920d6c322835f097e0efc12c826d0f5e48beb2e88632b1948ae9149218872b0e5457552298df652e290ccacd1d062c9a90acc311641099e87992090d064db431e84c704ce230c41584bf09f216a4a10926d21531bdca4b42678d0618f490480db26da2ffc7358c1f262e13d40fd929506b2181c1339421201242a2879c0fd21e6230c460920fa9262cd45728ad10e9e0cb46d58c97117e1c0437f86a110d60f6c496828519f546f667d892ca2af124cb2e499b93362cd2879c8c310ca23fc41c8e931b4a036c98b87db2a79210e7618419108613d48794fed9842019a7f5c8f11a8a21944208bd7107e036c164835f18f242ea170c1eb05c13aee1c092d9020200446d38c379842020c31c8661186d2a863da963315410d3e54083af15dd050e03192970c8a13a407f8a39017651240a1408d811a0c8654483af15ed09e653e8c89150909ae34792051841023604686b704d607440fc834f075e539a135c26b00c601941c492b70d6e1a740228ebb011a455c13c8843237a39aa13cc0450fde483c13c822506410d3e0468a8f0d6e07440fc834e9d7702341c4835903a2) (ReplayFast.packedGroup 6 0x135c3db8d4d14464e648e08a129c3b2b7c435832d125a22fc67d86a1224d34fe70e935a9937494455e433f8f622b245698acb155a135c3a787cd0c1619ec3178771067e2eea52bc1492296295c5aad24d1d262d5252bcc9b0292452c4619493011a39a4475965d27ce4bdc7758d3f14ae41e2775c8c31d263bac4604c9b8292452c46187db1182473464d4f6b9d263daa64dd493193547361c4924d24ea2d5264dcc312cba2b3453a8c9aa33b1d3c58b4a5787ce295a8becaf115f22bcc56395ff1561452e04688c11186524c8a54a1b95aa2c9450d8ae8a29723ac37d8b1116462b3432b8ae09ea72b243e68ad287d72ba48728abe82930fac46181490d0e3d4c03890cd1e0a43cc3df88e70dee35c46ca50f39e0a2bec6e28ae8a19b2bf431b90f6a1632c6455f8ce5151901c634387dd00e1422647386ff0e022f3c1948d15191a500a828d14b2a3d3fd67fa88eaa0930f3468f40dd8c161bec6bc9045109638b4475971101b940fe49680cd179d14d633f8534816f061c05b50318e1219924fcc6870f6a01c45a5447988f227e423b4def838a086a639cd3b18e502765118a1f1426027426c8dee9aa7166c2ce8d52a04f070c10c40dd922a12dc06e4f538292023446183cb07d5386e2918e1a9a47348c4d54e1bab1e30945b243cb87961a1c70d87b5169656fc3e4944d0a462d94b628aeb0cd21bdc07f90cc9c373d4c5788f9115fa386c56d853310fe42942278f089ea714cc8059027102e21547a9502795d637147828aeb21421bdc5b2500b97824e927faca571b893fa69d98ac11eca2baa1e5caf91f260f2a7edd46710fd3f5e1e68bb29ea723a4b8884451e13221c6938c4b09b2409a20cd723083137966f28b268ecf1d9c1a64f07941e3bbc37d8fda9df73ffc43b84189d871344339832b019a3d54496808f229137a65e08c971595378e45f943517893646386801098e7547c44649c9875e2a2a41bc60b09b24222079c70501e51b3e9cc86ce900f0db445f8c732ad608f43fb43d191ce312c2e28de285f729bc45f414987d6230c6c882fb02910eb63ef95f5006a0bbc77d42fb85f65a9442a808d075a2bc456d867b1e7a21fc473965d1ec642941e88a992be629fc46085358c161bfc52383d78d825a0a1e8c187086a192411e803527421d545f38c291dba500c3058333179d0eb63248855274a19ecafc8f3d10fe239cb2e8dc52e22061c1d696a72192178c4eb8edd1426182c360862d019229f21d6c87f030e10d442a8c970c9200d49d0875517ce30a476e82050a9e14d217dc7d32d49052657e86371bd223a458688511e0a05243da8e1918b61eaca6082052b090526782886b10d2218c4288649011a2c6c33d8aeb15fa1d7c4648ec32bea5a9c1d688c1128a32843db892d1446252c4d589c91f5a17a44ce847508ee408c17d8149034e20dc1eb83d50d82201c1e84ec39e0a21445758afd29822b5cac2832d232e328c10280ad0a024cdc53096a69bd32c9c57e863720913646461808d1b225a9442a887f28ce42649d24d91abd6230c0468afd161a2bac58d8b3f0cf6135c3a78d911a6a3714411886b1182182c6509399141d378626480cc8a6b241437f860b10fe061c42a8f3d2bf25c446f08ca1157e283c6148d95179e1b040e194030a6a43226f3c1871db932465868c9116853786482887f030e21546f04db1899215d481f40239b6222fc0118d4d067e3e926f0d711009a57e47f74db1abd61dbc0ef81d71b221066482887f10aa34ac0c384189b23572c58d4d0595922b5c84c8aca91275a4458d47f995f22cfc7418ad2897f2f5c37190a30c7a05944f5874b097e224c3d4425795d22a5c9d18ac4811b023412b8af6811b230c0468257256916a605f80e70231033619480cc860b470c18245419cfe2c82046c2570a8216a45fe81d1011a230c6868ae4811b023412b8aba8dbb588c85b45a984ae230c9224439824a10e2191cfff0646341225bc005096e34122a0c8c11186023412b85410696120457b8b3515ca2aeca5883e707aa3cc423b81270d4230f45378ee88a831fe457b44e5966a1f3458343238aea28aa12bc5a90dc60c8c47884e524121a0c76886dd0a82495c41c8fcb04ae1d122a0c6e309ca1a0c31e83230b523b4490488c311e2150492b84bf0e961d142fb86f720020ad2272c323118616a436e84e51072351478488c11a7f0ad437d8af31a272b848898b2498ab2acc55b8abf171f18445c746dd91e21b8c34486dc89cb139426388c1011a0c8c46185a90cc6315447588e7253e519c42887cd0e9e47340ee8d130bd60ad2689ca9f2d663bda62ac6fb15e62b84a2c83e708763ba4350917c8cc72adc37d8f5289cb023446186e30c8a315405e88c106964a84308827918621bec2198bdf253e519c82589fd1ea600845b0432387d6482437186830c7a16a4768808d24ae13945fc92310e861bdc612870f1186198c1914c9995661a0453c46638462402c1e0838306fe198c8ce44e587d648242d486831da2495c04686e30c7a230c6898ffd09ca00446c886f719321b3407f80611a7e0c8a6c8d5750cc934fe29196c52a86342a64ccbdd1932199a689c5a907d648243418ed124ae230c371863d24621d0c37b84c7247509e613c8a7e99331bdc1914c5592fe2adc80a8af315c20f9c6f449e1852a23fe6188bf51649))))) (q (q (q (ReplayFast.packedGroup 6 0x3d52009c0130292015c46188c1011a2bc43058a5702462bec3aa95db11820234578860b11862b6c749842915321ed43f38aef02cf218c5e78333066a277c5fd8f7f089e546a009c14911e2015c41c88c114ae048c461808d02ce004c30586f90cf62d54689873b1b8a097237ccd130df21cee3da82b50dee1cec21d8dc510a241e4a5d88ae8e772ba43e18add0bfe043434396b52c9d1be630582b504ba10ec6e2907916aa0d2c1938ee9260e470c34c972a84bb0d8c5748aaf25ee2f3421a843f2111004e0b3814914ae015c09188c3107223c40468e931182097421487b5193a182c15a89450dfe1adc009843b1b8a2d54a4a87b710c62a34435803b14463ef497f8a128027251457492f7152e2b7453e8bcf17f632348378f7f0152004a214ce931072327a0b3c14914ae015c09188c3011a1cfa091c8c3107202345fe87db1ed60744714834b02ce048c56d8ab1064e3e6a1f0cba30d763c9447141678cde3b4473241238fb623c441c8db9118202344618f6b17fa0744091860b098e38a431586bb11c634fc15f84290e76059c4288dc51cee3ec45704123ac022b7a02bc08d02464df446088c300ae2bc456d860b2bb60ce457d808d15e2182c57c937d070a2bcc3dc88630c160abc45f95590dee34d419a8bfb0a0229fc33296030d0e208c57788a7178a141436081111e710e1643186fb055f22fcaac88ef089a113c37c405791862304091808d055e1cfc02b8c9b070a19fc54687b915150e161a5860b26fa3ba45738db115d1015e305937d00ae19fc1c288631b8a29f21c2d75b157d015e02b8863179a04f4719946680af015c77542af918623040918a57029223c4046873f1a260abc94595d7076a17fc3438ed11dda5a843a592d911ba2262157c87d055e19bc33f8ed1263e2a341c283e0855f4df41b182b50dee1bfc79388630f2e0abc2808ea49e4f2a341d78eea855f251430588bf10c634546468bcd1b8a070c6509467253e29f4a0189ab2e420aba775cb3d27421fec5744d13856a1bec6894db190c61ee430588bf2e4621dc6738db1065634542b8895d05a22ea2719c9451b6238cc6da970e9db72c8c3dc8b249c6732846d84dff96464e1473b4db199ce20dc6b0c877141d339e30586c12289320e55b90791ced2fbe35d8ccd175e18ac14c84d129d9289e0498b19162239fc58043d38e1621ea145cab7157e41e45b68ab28247295c0a4808d11862304091828b1c665d9443e8a270c162fbc6418ae7157a519c6e283e7064e3ba440283d29907182ca058dc50e9e21ac7748eea97df0d2c64e8bef15ce2af454583e719cd2fbe3058bef087623a442885ea97df2abc56e8a7d01963e92513cb1715be2ad43a7843b274a21a44358ee91a1a4c1c0eb8a268517295c0a481232eca2304461887d011a58ec4ff82eb05162bc457c8aef153229fc305883709ae2fba191c0c92a390a2e4ff82eb0d6e19243c4894505160c8ca33843b08864a7c41b8a9714fa3284641432393fe25144748c3f064621ac6da892d135626743fd8aa516122a2c3db85e920451fee3058945106e0deeaac8c3f11d21d3c4358db5117e24b4511833512123eb4268847527323ac41538a0e86472b9c54b8add14fa36d469a8c82851727fc1758adf16022a749d28a83190e2144434886b14c21bdc280866d0f66342c1bd92d28247295c46088c3011a048c71988c111860a2c6b08edb0ff6519c21d8323155d358611487fb086a10ec57086fb22b635823fdc60b18622adca2c8ee915c10a2e0468f6e8247052452b88c111860234b1d812315e22be456d8af32c322a6437d828b079f113c22687cf0e9e182c7788333066a0f3c35590f5207a1be43fd85750d8204443b7428b95f2052452b963b153202345788adb0f9e1bec3a7860b1de20cd469a88ef0caa21442808ec515de135c6d88bc51e4e0442091c8c11186048c59194671861048e460808d118658ec7b7860b06c621f4091843b088a110c5708a970ce61bec3e78ef10516358447380af0a0221444348db51d8a37fc4d58d35253e0abe26b8e008247023446188c12c763dbc618860b28b22a7c57087cf117e0abcaac8d35066a37144a28c3f10d636d44968a0f1212048c3608575036d3dbe56f8c8916213bae4ff860b157a03ec5498ab31a6a328445f84d70cf63e9449a89ab273202a470080ce86471d3c19187cf03ba447c41188212e461dc426894ed1edd0c8e3a784430c162a7c69e86fb0656212c19195e29907135c4d58e0094af320c4619493224e320c46088c3011a295c5788adb23ea2bea5aac851021a557a52bc1491f6e2d5452b8c831182230c324808d1dd5327e64f969c9dd7524c77588bb128a597461f949106da44d497b80ad038a24b4073875b12113ede64188c329263edc893cbcd15a93ede641937d118602344608eeba92639a4b2e860b16ba4bda641c8c32926295c0a48c8316aa2ff47b581d1244203f470e8aad1a1a2b1270ed65d28620db2641c8c1011a320c9108e1d15a6399c5654e1dacba21447db8e1d1c672bc457c8adb1ece2ac2641c8c1011a23b407e8e1d15a62b2c5628ac90c161d3c33d8d4d17223e9447581d10d3202f41af83e519ea320cb2e4e1d872e597471c8c3f128a387445d91350e9e201458b8ae716121edc7194e1d872e387430588bf065a2b745738c8110d6) (ReplayFast.packedGroup 6 0x1dae9be8b4b0ed637fc460476b8ed60bec460476b9dd2247239acb3f2766236a2e3c26700463c145a58013118219f40e88e771bfe37945e18b2484cf008c0f388c11e0a2d2c1338dff1cee3a0447f89cf22aa379422990991e11099e58d8ad727662c9c5a18a8f0abe171a011c8c10ed6079c13387351c56230c46082fb004638ca715ce2b167d33161b1846d0df633e461889fd086a322c6d090e491b72c6c56088db0d7633ac54740238f92005466280229c673efc6de8aaf1de23f5c43f4e2b91863fa24bbcda11c551b3e4bb88bb066a5c8451584d10d9e2e8a6decab50c122ada662c013165a230c715491d902e3bea011cef111760c9c01147d199f206ec1e6829d0f19005600a87d11569236e00988f50e9e3bc405a8327076e2bacadf8aa9082607749af88e28ed72cfc10e8b228c9f20543b58ef511c50bee305891c81e342948cb844b1b562dac7878fb5220203c432782fa8e6b1cd413381e711b62e46461961691b71f245c888c111260d5c46d4b91a90a54ac55687d18e9e3ba477d4647a27e0c9407987c91a7a4554b918751125a2674484904101e2191a39ac26703ce2cfc56b93b32c422b02290c0f10865109e45d83250eda3c5c55a426783ce004c47a841f084e099ca88867d07662cb4b6f81b128ee475c021930525a65a8c58f87350e7233142908562884f004c20f81e711ea109c33e83b311821b5cb518ccd0572128c21a87d111d61becae48b108fa357ac58d8b3f2e4a2c3236bc013076619f46de87f70a933554982442783ce109c35d86d71186224cb0b8ebd0c162e4437d8b02884f004c0f388c32d46230440a8dbd11263af437d87d083cf004c47a86e30a922fe40f38683261a39ac60f948083cf004c2a488f511162fe421388c11186079cb868eed18aa3c14a568e771e2642945428b25202a1bfc3808a1f1a321d5440d87d683cf004c2a488f511162fe446088c31e4a38ca08dc03b049a046c0d480e903cd3c9642a88db1cee43945704e3395d62c9c5608a8f161a1bec30883271dee1d6c3ae843323622d84435844d11dd1526213801311ea1b8c2a492090d061da43c88aa115724f3c71a86cd27a6199a550c6830c7a4c3491887410e1e31d48b247918d06482437180132d4619f406d86ad2c511da63418ed124121b8c00986352e9a0044118916f0ed22ae45ee93cf1c6a1b323b4c0130c6a5d343418ed1002208c48b7920911ea4c3436683868a93230437188c30a921da43c886891e0a39dc1e493728f234df462a8f05295a0c9c45f86110f22239a3b4c549084e230400988c315421da45968e2b11b51da65508549084e230400988f50dc6230c46d8e2b1c66238c21187689c6738d43b4c8db0ed2131c32286cd261538ae8728ae7243e29c2550c5491182230c59f8aeb164e38cc5604549884e230400988f50dc65a8c33e881503a20b042a48aa11c564df4776876f164659fc59e4eed964e2c3473f8b429c57004c1d9867d24c61fdc6aa81fe884f1b8c00988f51c561a0c31e842717f213d49868d61983e4f3a213c6e31c561a0c31e84c711863bb46b084269e37131c8548f0a884f004c47a86e311864884341863d098e482405e8b3f084e2d0c9408a05940a3c6640a8f18884f2b0400988f50dc6230c910924d0d0618f490480bd1e161c449358bdd084e3c6a785c6350d06377c8cf4eed8dc638ac341863d098e004c46196a3102a1ab40438eeb9ac2391a749c6830dc6004cb5186ad0c7a47ec27c85291055391eadf8eb1167d38ae460801311ea230c133888b249a48847158ad715d62c9cb5b8a8e9117222c0094e338c223d92133c8c11186099c715cd3f1a4135866938855279934fe42a8f63139d34865628ae1275210ca689c7c31601219e67388dc88cf3cfc23388be8fe353b407b83488df30ed497945c78eaa1fc22bac74f117e556441b862b0c5a1a9435183351cea38ac26b814b024a3b84411828110ce2e7a1cbcb8d0c1618ac2688fff203e15d2190c3e71fe9033e2e381d51a9902368cb8fb48027004c0468c1d0026230ca588ae515ee23040468321072e2c5430586f910724ad46e28945242a2ff43ed8db910a236d40e884c718b61eac62b96cf126a3434315862f154608141178b0701461b04a8980ce8aeb182c2ba43978df20c8400988c3072d3406799862a872f524c8ab8af715a22b941cb8c9f865a38725f6c8511e15295e6bb80cb1a01237646e88770e9e5c8c23241118c1e183450781111c8e2d8c5e285c68817102c50b93268fe322fc1b491e91b6e537a212c74f084915d6316966321e90c860098af70642004c64385148643004c3f888c10026023457b86f90642371428ac8c315c90c8658a860b166a1d3c37d8b2115ee1c0437f887d10a223944358db5122a24b449a89ab133e0c845688fd10a290c8659a8b1515ee295c60e83210ae9295e59a87cf09ca2a8c11492cc8aeb20dc305874f0e76283c3609683151114563c48b15072e182c3a788bf1b6e47a400084d10aea12f428a867b0f9a1edc6a68bed27321cec7008f3891e334849f548dd9a6a358239fcf0f01c6481a39dc82323821dba37cc6f900262bda37cc8c300264912214c8bf286a1dca12ec4d309923f7c50741499a6a21dc7c58b63141d048e40a8bd70eda051c7aa405783ba182c3a78ef106520cac43b877119ce)) (q (ReplayFast.packedGroup 6 0xe6e9e788151c6a459428091ba83cf1b8c00996a30d5a021a018c031002a04940f382eb0736230c13390e51ec62ab21cdc66f167e2b5c58d8ac10e9e19ec1928b0d0a462eec81841e78062049400a866f0dc6230c31e84c71d26079c9cb90e526c9079eadf8b3f1552479c56041259182230c36b94c3002900c600a8031024a079c46188c12442171c30591d3117d099e5738aaf272e2b7c3e4861f1239079e00a8125006219bc37188c111861b5c9048f1b0c79049627e8b3f0e9e00c4337801311ea1b8c31e90a3098e02f4a61826715ae2b041928a050ed902d63a78dc11e321db2018c01311ea498c17540158026005401888751182230c0f3846d1e0a0e6c1b18409016a1dac1f58c470f7e1d546bc860b1e4a1e5c45f86f70dfe1c0428096b30cca277c87b868719164394092476b96362d0c5758ac10c16423a05ac40906c6004c78288c1118608f41db8f770e6a02d4401860b120a1dac87b86f7086a0e0422c888112fe2022440ca390202461c0084809979e1dac59248039e0a2d4c58c93b1156a35e419386ff0e0222fc34f8b7d214a204c1429402816b004c1db8b1b168602d4978476b8df610cc8e488ee8e6b2bac5578ae915be1efc3aa8d790c1622fc37f870106522df444090f68813200c39a439b802a00c478288c11186079c1cd860b08121dac401922127c22dac5e78ad49007004c20f907c8ed73a84355860b120a224c7b186f70faa2b5490081670a023a948a946ab95ae2d0c4ea8aa887372c6c58c849b17e90dd6196860b024e039c73940c5925a288c4848a130d7a2e32018c013002a230446181e708da1dac01883632e1a01c439a8e19018a311c42a88e911ce061c37f812521ca2b746458a9714fa0a8e84f82d716e1049642a8a93155e2acc53c95f30f6e14d2062c46d16362bac5608b0d2c262aa4547860b019633ac01d86bd0d822d7c82c856c80631dac3c480151182230c0f3807107360ce4704924d024a171c75e860b19ce1bfc38088bf018a42944968a1f17c600c456488551e8221fc3ae881b12125c2c3e987b711120a8c52340c59c12182c45f8339249a2b147a0875d226a0312092c339249a382458d8ad715d62c3430581250f6a38643ec933d08961e2477491f306ea1d6c3ae82050d56559a092cb1b0c162c343c48bbb0eb61d7409291f3155208143ef9315267a1aae91f852901460b1c487439b802a1dac03888c11186079c1cd88030d56182c2e348039a662ab2355c0150ed601c446088c303ce202470c85c71d7a1bfc38086ab1006224c7b18ac910aa57cc43f87b7148d224e7b18a9490072b1456e8a9710aa57cc8aa87b71fdd1aae0098147273249dc60f84c729d50e6e46088c316362b5c5758ac1161a182c196880915520e6c45f8e19024b112c6268f0f01c647cc1068205065a192444988ef10a2200c3d986ab0a0204940938a61145d224e37b87010cda14045308a8e90135b74009476b8026005446088c303ce0bec44984092e1a1cd43b58f251011236e3ea8a9690132c9c5758aa9064e1bec774861319ce3d7c5c0875d178e284c73685731012293c1ed476b9e4a2b0239ac01311ea107c33e83b303f65b7c0d892768813079c46082fb0812230446186d79d7a1bec69f8ae08813230459386fb28bd0316511897d018a28aa018d0d51bde47ca011d1f3121e3c3c07380ac802b00c41b180230c92079c009846d002a2c5c59f8f9308122af436b8b4b26fa2cf43cb8d790b8a2df443f82d7030e322c4858edc8daf00c401186d72b7e4c8caf546d7802a102455e8b3f1f26079c58b8031002621fc48288c1086a1bfc6738977120a21fc0c3836308da0f0c02d8c8b154a2a2c84f82d72be62dc46394409802a2cfc7c981e7162e00c401180131182230ca88860b15ce02f42048b4b26fa2cf431788bf0f2e35e419983350b8a12bc5158a4f10fd10260099511017a2ebc48296a30dee2d9436b40158062008c32481e70026102439a801518ce16ee42a8a711a4e55b443f890517663bc40dd82d3053a0f344c040158f922f0400a8b9d105a55b443f890515be16ec34f8187089a3b7239ac0130b73295433e44098062008c0f38b1b0e9e16e45a5840918ce236a204c0132a2219f405e81d1081116e63a78b1b119216e456088db0c161c245b28a8f2bd62c340658d3510ee3e3c078925c8b73004c46083b30c1602d445f44098ede2ebc40a96a281e3056c777403183ce03c45a5937d1e0a16e40188b1715a62cf45e68daf0f2e2df40c385c511e100c60f380f10b72230446185c720da43dc38087350896429401840f181e22e42062c01308da2324062970b068e0aa420440f183ce16e43b5924d004623fc45e88c31d7a171c37b860b16ca341407895e8973b2ad4130937491ff1dac46192211de1201e45f8a23143e24b45378fbb1d5a5c2a3b5c8c32c2e079c46188c10b72008c2e3860b11823af438086ff0f921dac1c4874f0fa3004c20f88bf173a0d6435d81d126be5a8a3b5cebd0dee1cd4852892d0062112c7878b6b17c60cb407188512d16201a018c7c92a5600c442a8f088e6b1f245628855102e42648aa8f088b8f126c43f45b9967e2b5c3a781e71636230430588c316ba2baa133c7b52db257aa011c02303ce3c1413385c70e6a1dac55e94f9157e2adc6de8a711de221fc5d985b90fa1) (q (ReplayFast.packedGroup 6 0x4c18d88f3166a2aec59b8a8909020ea468a820504ea07445e18345102a216a1edc0150736230446182c100da0f6c04888150dda416c263899a87b74934910849315122b448c483da8497092c3f6974d1ca64ca21cdc39b1181109e6648ad28123004c18d87ed11e631a45db80912ec2238cb5a82ef291d0e6e1608b1500da4df4160860b11865742160c06d00260054479801d07361b8c3419209245a18f421382c1199e3aba213c82b239631d21cdc8c107360b0400983b700da005400e95d726fa011418d88f3084e2ad41308b1716321b5c56f832717f6345428082050cca09cc39981d10ee2193c5e14427802623cc18d83b7067e007464e855b1eee109c008873d0bee5cf41f78a510e8d109e00988c3003a575c25a842708560c9c19a8333157a2acc55f8e111042208c3058bfb0a0a289450786c11aad109e3058013076e0074aeb937d084e2cf455e8d151dd208149498ae6884f004c00e831b084e20dc30580132e463ba45f78db11cba2ba22adc60b2d75109e5598abf178a34540e8820504e90e6e036801500260074aeb937d193a23043eb860b0ab622fc40a9569084e0e6a3ebd24d04c2126c5658b1915062b7c9108f4106da31343b0455b8026182c45f95692442397435d8baf0c56135cb3d44bf80260c6c47984b52ec2441417785fd176e156c9e7433f835e117c254406d8026005447987e3067e12fc9b89161195601b4008885102e61f8c009941f118623041edd24d24422cd43a78abb15a22b942728a89089622fc43b8d19189a23bc3eb86a1104244f41ed44bf867e00543f18013063623cc25f852318d22edc39890b7116a563c2fa80108e6332ec7c39206897f0cfc00a87e300260c6c3c8924d097e098456583c915bd12fe19f801500260c6c3f1879111822cd43a78abb2ca22b4219fc0150fc6004c479801d067e1b8c34184bf257e17f49e7433f802a004c18d87e3003a1e4492688f3067e2ad41308b171506126c5808acb064a2b7c3a787cd10ee34648c48f0f23e6038c102898b03a21dc4539876f11de205432786f7257e1cc4333433f802a004c00e831b0fc61e44926833f15a62a2c55e88c315ce112c00a8013003a1cd63f1873518810cfe00a801306361f8c00e8791047a230464e833e90070dac2534735871e081439a47a58c1633ac36086bd071e51c41548a18867f182c3a7833f15663f44564433f8c161f3426b833f1b6e34d431596510d823fc23c8c3b7008a335a39ac1d113151abe56588a714f5164e344856a8a6b475c96b428589da04e2092cacd1ec62b8200ac015167223040928013050a1abca8888c30b2602f486f8015183a2a247d78b1515464cc4572860b0c5a239c35e95f30a6a21fa357c0150d5e145683485148d5f005414281250b26004c84386af2e1a230c58a95e7166e120457287551af22fd469e844f089a44bc3cb46af8b26049411e8015050a0d8c009970d11861cd4401860b2ba62cda142c1250b2600540098285083e437ca88867d0766222c3578ed503e6230446b93172242020c610876b23be1fd440e8c3924b653c4090476b820e1a3c91b85790ed35d342eb4285918204942c9801500262aec14290e50a290a167d7886506c611b411e83b713f60eb4ad58b37254e239c3aa8bf5030e10d4a4e8d9514720b5ca0185011e1a322c142901c8e7f2c2c5648f5b15b916e64968cfb1db9164e00a8b39002a2cd400981250b72164a36bca8307522ad22c9c015166a005446187c915123ebcb648ae515761b5c24083a926ee20b42598593101e1b9e1e3887e8497004c1db86851472369c125959a8daf3ebc5d9461fae720c948aa87c90dfe20dc673860b100d17ce2438c8a88b32b44544916b1641106624d88ea8813205c43b841887d72b9c56f8cf515b90e6e1cd8aca879336ac37b873e87372b4c5568a7b1592032c878430f99ca29ea12bcb250c221e920f3ca6f0ed9049600a88c3006347545724015802a19bc01888c31182049412b840903ce0e6c1878071188e0fac33f860b0eaa29e47748a7c861f32048728c470cf62aca133cb1b0cf62c3212bc1e7002a19bc01881251186399427e8c9d00e243dc12b849b089619fc53d41e78062004c00a866f024a23d47328c9d00e230ac3f590f71c92403c21a81b1199e129c1878c24824b004c47a86e317f218f44bc84f51ac100c600a8031024a079c1cd83c90dd2099c009951107660bac8eb947725ad0f2600a81250062079c133801311ea544433e83b31f8e5a8c98281b128ed099e46184fd188e099c33f90e514f10e6e732801483cf00543378e65193a0b0400983b711ea079c3a086e708b2493cba642c180263ddc61241e780260edc2f985f907910496018801503ce56fc092801311ea1b8c33782c124121da431e8aa126fa3c1426384ef0735171e83a8fe483cf005401881250dc619bc00988f503ce171c9048ed115423ff47bb80108b8f005437182c087935d3422c42c18cde0f24a4c41e780261da459692a0824b1b8c00987910cfa0eccb518ed505821a749504031802a00c427e88c30b8e19fc53e8f6314f500c60188f051696005433788c3024a3a8435590e503ce493491083eb155a3c4454941e78dc6004c47a96a3102a221c8d288e6824b005433781250dc618f4263920900623c149be8b4b002623d40f38aa11572) (ReplayFast.packedGroup 6 0xec0b18ef0855f01b400a8a7911862abc4608323156e18441574323803a2a4c3e780150dc61a0c31e84c71af60b2e37180130d0618f487f922d11ea238c9e7842315722ec4757916509222944387932118e90abe33c86fb070a3bc455f82af0666214443588691cea36cc2808b611d8a140c55940b1802a02c446042038f6a4a2c4ff90b70bfe4e7a0a4c74f2e46052477440b1803a080c0588aa515260d5c54e40b184060d8c92680b1157a2c5c16590bc860f0dac00881af09490b2e009846d01ca2a2a058c0b10405092e45f81dd0e9e10943b88dfd069213541f89163294502c6461836324420074021887d00da1d3c7338a8313aa3bdc0588b19162217fc3f08a62840700741018aa5153a1d3c30588bf11865aca101c8c304062a0c53c8a8b1ece29f2101c8c3003a171c009846d04062af458b8ae701cb0c9c065867f0c1633ac36086bd1e8218bc7af834916be3e744a690c11b5a03940d4856c840700742e3804310fa01b43e780b1040619bc732867f0f62531c58c874f0ee2131c9da9692840701b4299874f0f9e004c00e842504962ad4557860b1a6a3bc4aac83350246229c35d86c1245a24845078f550ae2080c48484ad097a14041838aad05962ada183c74f0df6121c6da82ae859717fc00988f50d0e41c43348c2501fe3b249f142818df60f3c618424b8f9e10943a781dd00ae1dc43b78adf10420c9c68c8f4120a62482058c7cf003a171c64e842501622ad4559860b1a6a135c01d91e5064618ba058c7cf084a1d3c009846d03ba015c12587711602346426a80b084971f3c212874f002611b4464805703ba1dc4580876f2a263b3c26a84cb05960c1c67b80cd12e101b61258281002601b444588f3002901b603688c082c7112c2128c4d074d01b6140824b00da007400a88c302c60e241cd43a78c2e186419683a706da0dbc106820901d646f21d3c449088e39bc60993d714550e6e59a8aa315a22b94544832d089657c462691f32312083410491bc85030a04036824b00260054479841f1072238c35d8c1d1182007458a82010583182c680428180da230c4608ad1166a2c5432b8ae48497007428a420195462b444ea8b36831f2c8459b8e7f160d024600983b30cfa107c479801d22de128c18c80a080db005403680130766058c20f88f3012220e42d788e282c7004c20f88f31daa499a048c01500da024400983b30cfa0074720889f0a91024600a801311e601b44608b150c162cd43a7801d0766230c5729511083e124c2a992d328ee051ca049737050101b600a806d0122004c47988391186230400e8aa316422b9455d8481074e18445e78b37120e2ff46dc8b1503a2131c1f040918026005403688c309022b9400e8aa3118202444838493166e595458381158eaa1f145e786190c2e41bc3cb89df0b5a28ac7bf8a4f2a350246461848111822c5430596bf002623cc00e8fcb17fa117c0808e3703fa167c0308ecd240d01b6461801d0122007479b8b35154612043e781dd0e9e01b47ae8b1480db2cd400e8aa30f9e12045728f3700da005443e801308da1d3c0ee8d8f0ede10946fe868510420fc45838a890163285c01d8973215d02468348aae80db230c4608b3516421204779401d802a00741cd806d0026005400e88390fd2441470688f30636393cb5588c1097e063c6348bb70b06238c04881150b0e54bc85b96ff02c632ec05d406d8026005400e88390fd24414479831b1c9e0edcba684a319aa2eda00ec8c3040200541608013003a0114209924d00da48841ed8b23159a2b84a2c8ab716062a1422587cd117e21dc68c91f31e1e462410280b111823d0417d8c4d0496351450384b5237e2c92209c01311e6107c606897b13ca51d40d78bd7113227d21edc8c10df6184400a80130582007403682012542488445f874f2a310b06461806d16420054100818f11822cd49108ef2831f004c479841f077230344bd89e51186063c5eb912500260c6c47987ed18d22edc42242018026005403683b70402104c1ed937d05820074aeb88c1144e150459e8ae9161614142adc55b00251506100801507b601b400982c1003a230451382fb2bae4df420983b70a822c8c5708b031dd22adc2adc41f28fd1506100801507b601b400982c1003a230451382fb26fa104c3388add070a2c22282ca2718aa0c9c2ad42c1802a0f6c1608b3687b74c2400942c180da35b400a88c107b6150416043db8f1200542098013076e0c6c479806d07b6107c48194c917ae3ddcbb043db8f120f6a209c013076e104c22b910c85831fb4583420180260edc00a831b00da230c460930926fa0b0400e86e3245a193c62a82010a09193e009841f1fd5080690295d704023e3413a42c180260054984937d11820edc461806d05820f6c55f8505aeba2c921edcb2126fa18441ed8abd1dd22b9a1edc611070a2b92160c013063623cc20f8087107e2112036c013002a0c6c160806d10721fa4882839b097e0f6c04844bf802623cc41c8e4f1e510f6e00a82c100da0e6c3f4883900264414479831b1c9e5aac48390b718c63ca480787308737004c47987e910725aac53384be8583004c479841f077225ec60689e5031e2f5c471835903ea33340da424b80260f945db83450b12075c71f406d802600541cd88c311e60b04036831b07b6092c00983b72bae)))) (q (q (ReplayFast.packedGroup 6 0x164507414980262a4458783a901961f340a48aed192623120b1c00d2eca2ad455980e980262af4561810b01f633d2058c411100500360068789002602c40748b17233a2a0c58e8b111596207c88f8a9d22722b7cb4b826122f903a673280e9021649344678403080a5d243638a0f02c62a2c5918ad30c1203bc359416380b22a14aff8a7a80b3032c0108b630c5e32f402c40e980262b64adb86f51fa102c60098e6515862af407d8ab514f22adc6de80b1155a042c07791dd188611b44678d3d0cb20cb4198832f1dca33d414f8ee11021003600680e882473db456d40e9802602c40748af1163a0ff4ae740e981be03a4812810b16ce29fc57990ef0c121d3c02c40e9802639941a580df165256dc54886f515fe535ca4d884b117e032c7ff8cb509b23b0c78384432291037e00980b595f2516c5a040b180262b0c5588abd156a154455b402991ee0c6c1db833f149100760098ac313262ad2006c01308da3994014804500da003400e89ff001602c458b8c85153902c64ff810b0b8e233c20284030d8e23745098aa515162c8c584894d019618242af81a9049901b618d87e319b100a6009846d165a00740148b17153a46745368b1c8053004c596802900da2d0489c899301232314573406d802639943a7911f155642fc4678403085229dc02cc8bf00af310c194832b1ea900a600985ff0fc223dc732881502160734a3988b71682461455580110632015c38681af1f42425200ec01315862af407d8ab5156e36f40858013158629e45498c4323ba233c95e87cf00b2283c77280df1d610056a80950e80270054009801d083e01b4014883914be5a8c66681fb23190076009806d0052024400e8bab00290076036802901221b8c00e843c8123024400a40a18fb61cb2048c01300da23d401488c30142488441c8a5f118200741de80e911c64f3c04880b1016a2b7c30593e0816b004c03688f5005220e4050801d077a03a447183e5249a02d45498eff153903a60148839002601b447a88c32d8233345988319035e1ce4251889908d502d6009806d11ea00a446180a12442493441c8a5f11821d7c00e846d11c64f3c04880b1108609043058bcf01ca2a32058c06d002600a441c93cf0bfa23d447187db28e622dc61284950ba10286014806d002620e452f88c111ea230c00e85c7193a02845578adf152e29f456e860b019633ac35d86c10d7a238c31783e509920d346328f9c814300a40368013107200742e388c111ea02845498a9d14ee182c0658dc107ca5c6447140a1805201b4009883914be028435d96c1199a0a6418c865f0f6a1f6c46080b1117a182c5808b191cae0452058cc9d118202c45598167157d02c61938ee9179e5cac58540a1805201b4009883914be230447a88e3279e0f942fe8091091e174424881af14a212547e5837f0e7a22dc10288510f6a30a455f8b1913da2a32048c5fd0d1a23845c281af092a529c349402980da02c4460801d002a230c05a8029162e2b9c54580a115a60abc04840a1954a0ec4305832d089636dc1ba8f41121231348f99189041a24b2048c0132d4612d4916801d0cfa0ecc04893050142172205ac013083e00743718d45245a2f5c41f80db059242ec1af402980da02c400a88c31182007407480b51da600a454e8a970cae2a5205ac013055e024425a96a28053007403680b1002a03a41ab80131186230405a8adf14fa1d3c305867f0fa210941d98ac51b6e47a44538123005102d600e806d016200540748357002621f4460846d016a1aec66682af0532080c3058a83159609040b188ed1fcd090656589d51631080eaac8ef12be20cd435740b5803a01b4058801501d20d5c009887d118211b4b518815096a024405a88b90c161dbc5418acb02c609048f940b580da02c400a80e917ae051c40a801d06ae02d2048c013083e0244ba0845d184a0fba074c0e900da02c446082fb0026005447a88c3003a2a7454b8a9f0e9e2d7454a809107660e1422f974d154e080c188855b153503a603680b1002a399446188c101d21aec1578d211cca0bec77882fb065a29d456586fb0ae90abe3748013003a0244a8883b32e825d34a3b91d729e65cf443891de81d301b40588013002a39943e788c105f623d446196a317ae06c484a86f701d22b7c5cd874f07661f42074c01500da02c400996a317ae051c40a87cf11820bec05ad5591de2004c45d832d066a1dbc3b681d103b63d5433e8aca816301b405886e3003a005405a8aa515160abc0748683059618f456984c713aa2cf49b88b0910561a0488342af80261b8c47a801d13fe080c344948c81d30074058801300da00542e380b5157a1b8c4618ae7064e230459186110d625aec37d8a8b154a3d047748f5f1a321d7473a8db30a0203a42b889090d4624842c485950b324f3c5b784b51d8a2c2205ac01d0162004c03680150b8e23d437188c3055e0c8c87f8683059602f431e9221098e376454b80b506af1ed494596d913fd0c8e157801d016223044618323153e5acc7794323803a171c19142cb80261b8c47a868305962f5c46f81b1199e1d2c61288a50add0c8e0ee87cf002601b447a86e30e9e1dc43b784c7102a191447180bd07ca3592157c01d0162004c00a85c7118221f4461846d152603ec5578a790f9e0abc556922110863bdc55b93711566) (ReplayFast.packedGroup 6 0x5263398afd164e099c8db82028283012c009800d00420d2cace8b4715fe37b4204404b80262b0c0068ac1105200846cd86bf007b4d548554021802611b4006802100962d2c181814116822c2459f8b3d0cf653d46bc8a450256462c8b988e91242014c50b89131426061c48d89c713122544b9d814908aa2f4c4eb9547223a151c3e0803d072216a20a4c8e9030e19ec03c909f05ae2234521879d0a163b9c35f87068283004c0258021001a05240a04303802600340258b4b004211b429983f102822d0459f8b3d025629148c5917329ea2fd450988e7030e260c209845517a6275caa390d90f3a223474c82110605104e03c909f18e50fc6009800d009600840a4c3a92a9905060098b4b08da027402f867f2a9902760098b4b25522d1c5a2934f11d256f4473874d028229940c385c5013a23c47c58c8a8097004c236800d02922d0402595eb00422c245228b3f231645cc509894d2e7604ac57383f115a64554b9c95472202178c085888687e3016c552856d15150fbe73b88c48293012c0108c9d02910f6e00989248097004c010800d022e012c5a08b3f07b62b4c52280131682462c8b991552e72284c86c954722022c8c47386ff04050f6e5048013167e2d04299812b148a462c573805b154a56fc1cb8b2304064efc4c943978c12212c8288f03055d045e9268b2d1e6d012e006804b0cfe045c10180570d7e366c27e41178026012c339800d29a6045c6cd862726e5012e010800d0096080c1ed839713f2017a1cbc01319ce20dc305959d168e2b6430f92a70e2e5ce41928dab072e287c45f8cbd1f750f6e10193232b7e219a025c00d0a661e241ed83ef00be4094b8287c9009657dc59343ef80262d1c594864715b10f6e00683db00be04acadf87c900b62baa1edc013001a2d1c37a85ba8737455446780f310960abc50f82a513565cca010c01315862af40068ac1105256ccb7185ba801b0164006839b001a2cd4006802117c22aec1ed84e500bf409402f804b9176012a1f0c31b0fc61e42010c021001a0e6e8198aba80af004c548402180b2003459a800d00422aec1ed810b26d500860068abb004230741e7902500ae012c164805e80af22ec45e805705931ee459b4021801a30740068abb07360b241ed8a45204a012c45f83e126465d2456886230041012e45c875300950f8669e8b2087b7004c0068b3a8593003455d83cf05922a8a025c75100961fc21e7c01316750e6e0068abb117a0c9c192832906560e6c1e79025148a3d545d0862e879f004c576805b15b10e6e55d839b074f1f3c551439b802622f445d805716750e3e009974b15850dfe18d89a311ee0edc19f8275044a4684906432391ee161440a8993119a1c2435d907081332fec68a8bcd05ae2e7a02bd723117e40945228098801b003402b8b1700262ad458e8b190f723d1a0b3cb9f18bd015e191805702cd0dd635f88c4868307448ff41679412004c5a0812b15ce2a2c06591c51189015e43e800d0646015caeb834102ce1d34aeb8375193a0dfa1baca452e463ffc1d48fd51501059e585867b09ae059c45c87530ea23e94a27902529d90d0600995d710fa2c3cb378b450e9a059e33d8d4d03ba075c0ef8de3117a3f545b1804f122e26ac69b91e502b6339401e405fae460dfa02bc5330646003402b8341249a017c0b387b9151a2b54065832519ca100c202937d0041059e299805f071e4094522973902ce19fc88d8a8c80bf004c5488b4515b219fc06587b90e9a0c9445f8f5d2e4647a4306925d16c607740ef8909122e0104a9b892100be4dbc319434186ea0d043dc8a8d0cfe032c09591c52ea50d061b1838f0696171c1d48585151a20543a68340871f5c8c8128a450592059c33f8a8d14ee1d3443691912a1a3ea4771896314fe086448089a286eb004c548867f07521a1c0098b450f723f3c28088672061015e7328375071e1ee45468b250752182452b90ef204a015a1c7ca45204a059c1d49015151a18247e48cf916e5059e8128a452e460dfc45c88bb0e9a012c896816715190dfe8128a451d72119450743758026399454886f5168a2ca41d480cb0f721d3445f8d4706520caca4d93ed0abe13444e580cd1456253c4968919191a010481b811e8647003419143579ff623aa069c77125020aac069432380262af455f8ac3193654348c894e5021641e4ba48d9f119e23a447387970d920aa45c142cb8d76431202cc05915690b263e781dd2e46409452291932e16283c7aa957a855f33e45cb41638e12199a078c12b15bd03a635f914280430c948f488bf134e00843069016801b03a4006805980262c740858b17233a447c54e95cf22720ff456f826115e1003600980e902c600345a08a8b15a6042c89c88cf1326100c2029749134e0e3cb9c8717142e283c6da896b11ce3fdc12f400d81d2058c00680f1021601643378c9d0a46264c8184059a49a03c408588cf08061014ba489930d8e1c245078b6500b22a043e688dc81e3004c56c95b715220c9406588bf0c161c245b28b0f0f9a34d443b8f8f01e251c2074c00d156a004c561810b01d2264c55982038e122d920b1c013001a5d9464e816304062c5c58e8b0104831f347a3420380265d940a48b411516042c0659139192602420a4c1490216080c91e8a808407042c1d488cf080610144d3974902cf)) (q (ReplayFast.packedGroup 6 0x48544728458808f409409581d70f9a011c57595eb00b65c1419289f91de62c9a023c675001a4c2408588cd0d761b0c2248ac91426283c38b973914461bfc02341d7836e0032011c04f007a0034181802300262bfc5a381d71652077c3e68b0f085a2cea0efc0131676004c4a286830c6a10b42328b0f0dee1bfc3338a9101c61a0469481df050e288c267832b0c3256dc45f428780260b1c38b801102022b620efc3f903bd075e00986110df639dc6188851086a55fc1148727070e140432e402380262d1c027800d00461f3458783cf0026268c21688511cee2ca2011c013168e013c9848ad9007a0c0c0068b3b00261c5cb9c8325168e08f43c480a70686499414c95b70ede22fc7a081d70c2233ec0118969125a0a1c2b988108687004c5a387e308923bcc594909b289a27ac31e43038026013c01e800d06062cec0098b4708d61f34587842d1652184437d882306862f52235c01315fe2d1c411834307f62ca484d842d161e119437b86650cce140454880e30d0234a4223859b0b2e14fa232c01311ce323c42885eb15b10d0e2ce8342885b1f8c34485ff29c25b142358e1a87f7184437d8bd48687004c57f823d088e0fec0aa84771b46110c650896c8607004c5a3881526122b6459d80a780260c6c3f188f7249622dc42890b7085a2dac576404f802600f4006804f1682029c1818b6715f10c0e59f834313fe2cd4009830316810d0e009846d154a2cfc5a088cd0d761b0c3628b35119e08642018b09142e284c4b9894d2e762a2c01d824d068642ba214c6770c22101c6548c30814f004c0858b40809f00f4006804f014e06dcadf87cf13fe2a8c18183a596ce2a620efc29903be32d493290ad017a0e943b9438f928a0e3a181ccc1043106de30e8f46814f004c02795b72b45013e0858013085200f4006861d230a2aaca1f8aff073e0f0c02788230295013e027859b0b3a16443b88deb11721d4c3a8918f0d52251c053890882972514181844707f63dec6b283450ee202a40a58151117a0ca40db84770d4a12c422186ff20c9111e4a28a0f071f36d4b878ca086070e3c18144298852004c0859184885300f4006810b002650fc59d801315562d1c23688151042092c587842900720a9c7678a908853004c211834d02a6093454844238026031c548424b91ee1f8410c85ff1fc2499201cc013168e187450b89210e9e25cc3b890af098e00e41c88b0f16f600ec066824b19ed0e463f085ff0b250e3e0ac815b06990c0e4dc86d0807b004c3c4800d0c3a2b0c55e8391155a0c0c11e803d05b303ec6cd8829119e1f2421140fb9b3620a4467815b22aa1f2436180fb142610a44a2804a81f71f2421e403d86060b6407d80131586042c01e40fb80262af456180fb0f9a0e3c4668ac11566119400640fb871e004c56188cf119a03ec55e436f886a350216ccac1060608f41c88abd001a111c00996eb15622ab45618789157627cc3028c8f11d233f434186f712c6199c071810f06de0b640e1821a888f004c181823d07222ab455e8ac3001a0e3c22387cd15661194466446b97ba48e485b44658d762aec224c17f1b7e268a223c01308da2b0c3c488cd0d861b144678429087b0aa461940b1836202c2214ca131dca257c196844b23e644d488c821a86072af4006861d0606004c5618d9b152620a446782370f9e108e414841f8e9e0fc2181c30315260e3c0098ac3157a233c3e788cd01f7003430e80fa86070e441c5801315822af454987cf07222ab4561800d0c3a11b41c788cd119e1aec55d86c30d8a08645598303083e0aa41528ecf14f1107e77280ad02831a0401d81408723004c55e8ac3001a18741c888291b36233c0ad84230852107c0f0c013158620a446787c90026016c55790a515860fd4236823d02b620a47e1888f165a0784559442980261f245618b750d862abc02d8ab113e65c444a28a130095108e1c88013001a18745618abd152608dc6cd8829119e1f2407dc0fb07e108de6cd8829119e056c9538b750d8608dc7728a0f2e22251450f42378f920aa417e8775111e08dc29e906a883f231494644098d3620421c8cabb00260e4455e8ac3001a0e3c46688cf251a2314009815b15862ac44f986c3128a283c2038ab70d0618d47688011058e3282203cdb51ced0e465608abd26122a4c3e78abb00262a4c5608abd1586003430e838f119a233c35d815b04322acc1c883f114f2326420387751d9e13541528a36880f056c15487651f863df21f8c15b0ede4dbc1548a368723004c559815b08da2b0c3618a79193200ec2038140860730c473b842510d2291c77242198fc21a24a468043216e092472a814986260042015c02b033d05065098921129a24e4b9d80a480bf0c948cb91550097288c8808c4b21b900863058466801b0034025802100b3004c899404b80b2008459a80211576012c02f834b249a3cdc02d89c080bf012c00680211576307402f87c91671012e0098b3b00430164010804b01be2af204ece8f142621b46258a3112be1d64864821880970034010804b00262d2c919834b013a05045b493d88283409457e8b4323221d344368ee2813b004c5a5923306964aa45a3809d1b8a1022025c00d0042012c1a5814102921f2457e83fd0f922a3c0658767119d0526009834b00be19ec0a48b691b362bbcb0c96670405) (q (ReplayFast.packedGroup 6 0x239a109c6d311ee1a0c25e404f8026052c5a0804f157906de00994791799052e10984d9029600343dc81b68297052c55d44d98046052c59b419599f213fa0a5c01300460034109814b246618745a58f468297084c0a5800d032a136443e823d09ca0bd46768ab085eb1ee453291910e9a20d427c8d7f088a37d417a847889f31ee43a6886d14ca446c03d840112e6518c46844e58f721d345329191106a18742478f47156113660ca821300462afc68e8afa89ab12fc267c3f71df112fe52e87b90e9a21b48c88b73148e1c6225ec709096245dc375874088b32f3c7438e3e84971a0c7bb8458832b084c085800d097a1a0c0ca88cd0d76274a0cac14b0636084c011800d0c3a2afc25f8023157e003425e868302960c6c109861d26fa23dc7a397490f6a575c35d8e55032a214443d8bad058e1a6c12544bd8426042c011937d001a187425e87b9119a2f0c9b788cf05520f7c3dc8f47190512f60a5831b0426008c006861d157e2c9425f86fb13fa12f225fc10b1e8e4094ba488cf0f6a575c1ef8e550b1e21445d644bda6fa1844125c10b02563ffc45f90252e9219d419586c3049512d62ff8585097620544de44b18d0640c2109c01300462d143a687b91586052c11e800d14ca084a248c72311cd084e0098b4520723f3c47388e90a021bdc0c38bd312ea084c594909b0cc9084e436892d17c639dc1098536891f5c4c8878a0e88cb17cc61842bdab8e019a10cc677197e298453c420b8dee45da0a5c14b0046003430e82190415092e507857112ba586a10cd28b1e8d082e0858023157e2a4c83c934f11ce2354107820b250228444678bad11d20f1c4c0414b8026008c5a2874d287e2aac561928b001a1874ad18013168a3fe42cd874d10da299481c8fcf11ce23a46ba906f299a061c26f8c8b0a6e052c76e406f8d121f842ff82190496499416182bd116a42dc0d7806e808f0c9c6034023801a187401e8023008e1194247849110fa3e4c258959f10fe2314a338b2d2c2d12c6009887d277e2334443859523160f7c5c544918f923d1a247c465008e008c01e801321d2462c43e800d0c3a4efc5c59749080a0f7c7e18599110e3ac47c944658046011c02fc013168221f49b491512ada241443f82d30b8216340c39258808f008c01e800d0c3a011c232848f166a2da43e488291b3612043628af7231628d4509805b00be2b42247d0e91e8e2cd2034d1171119011e232802310fa01a4af5803d001a06dc011887d00d257ac232803d008e2c22240c82f08fb1b0c4664047802621f49df8f931716011c482887f1e7a11ae9718701213e33c2232c3430045116661286648847112c60b88ea83bb004c23686fb0cee30c48258433086a077407183c3003e4c4a1a1c013168255b4482869f0b75077630886fb0cee39dc6188fff195227f421991011ad6322a034c023007a003430e85330d1201a43f2834303ba108c1cf92fd15f2008c01e8b2308931bec33a918b119e44fc83395e28847003430e803d004614cc1a181dd00d21f943448a8b165a2b4c1cf83a597b22c8a0eec7c903b90e7e31a852322450d0e006802300ff004c482821d0dee3fca034c533004621f401e800d0c3a43a487292a700fe19d48c581dd06863b1c0348af925fa05e436197112a8d0d0e8c58675254e14cc236801310fa4efc7c9890510fe011c2098701191507768c58675254e2da44148d9b0d86285c509892112e626b44c885e71c8a437444781dd217101fe0098b41004600f48af8aaa807304ac57540238072008c03f88c5251a520a182d493024704ac091430395ee2b442208e12850f52cc577415d8da61d0c0ae86b92ac6380c31e407f80fe08f401c8023007a02d64628090814f004cabf94008123004c57f8aed28f20c9c1f38dc5190e3cc45d282cf180625b4182407f802600e401e80b5004600e401e800d0c3a01fc08580910f9e0e92048c8cd16ce40944678a9923260f7a03fc013007a2bfc462839e8073008c01e80910072008c01e80a700fe042c4628a34814f004c01e802300722cec03fc0a700fe037e09588c515d5029e03f800d02161b4c22481b70f9a2314849407f802600343698b470fc64c242248ad9014e205438b973900fe1c24341944d0cce43ec4f580de80ff004c58787cd15b20c943f1823d0f122ca433b8241040a01fc4c5821b03a2257c4b18b7b069228ac03d87031fc5090600989988073008c01e80390123004c5a0804f8256024201cc039004600f4006861d009e042c1d388cf119a409423e8f731545013e0098b3b00730034011803d0da6013c47b821900721c2434186650cce08fe3a087450a5217f40d884f901bf1b3431f404f804623146654039801a1b4c30e821913fe3d1c00986d3043211b4555943f16522c3c5bd8677009e2a446dd8ecf2c6200e403f8f732166242426a82a5124100e676782a7047e00e2027c01308462a446b2803b2a6d008e01e802301be013c0118b3f007a004c9848ad31682042c023c013168219d446689b70e2e5ce436195470dfe4042011c023009e00f40238287048222aa143cafd07fa2e2a120c00d0c3a0a1c216810b16ce09045774287a04a19d440f8b67119a2bcc69c86c30c2239dc6188ca92b29075e5778f011591011e011803d009e011c59c8047001a075c143937109c90a1e98481df90ca) (ReplayFast.packedGroup 6 0x597427380fe82f71924001804f0f9605ec55f8aaf156641e43aa87c30f2e1424454417b809e000c3e5812306ea14f42a38515029617ac3aa87c3064e3ba4306860f0f322f9c10288ab09ca282c227805711de05ec2b648ab8f961fa418d804500ae09dc0e88d769153239c47492e7089e3b721bac04f00061f2c236812306ea2286095836086eb000c47b804f0636228440a884903620dd2450c31b009e1fa400188f723da5d84176804504f609dc1db81d101e204ac9108d7714f91f2e47b870920e21f2c36c88488f9723dc38490711ee20c647d04123918a048a10bc7c504271f0c54d41238426000c0278d9910fa048c10b854915622abc2e0cab7251a4d5c4678e2d087611dc2ce8df5053611d210bc5210a7a156c28a85050296165404887d125ce38b479887c30cee3f2468682471d11048e10980030da6013c34190ff0e120a3c9109493042e09443958123157e2a4c4e68aac8247048c2e0472b8fd23832128c84902ca228a10bc6d30d062ffc38490ff28f6199a109c04f0006084c6cc8217043314f428a87d12d31085e0018213009e366443e8217118a094455f8aaf156e2acc54992e71f92142c3e1821884a3366429042178006084c0278d9904a2231410b852182562ba456e8ae125ee5bea1bad13925ee32b2128c31b0fd220043698d99076e02d40d888a8816b23dc7cb974d0951000e05a83cf1576000c57b83fd11a23ee43628ca105ce194a05ac0b5035722843e540b5847a000c43e88a1016a1522001c003009e2aec1e788ab03562c541288b49109e2c82128cb150c160f3c35f89930cea0b9c5ea847d0dee0dd456841ab809e000c45581ab15460f3c55d87db020e2c1c3ec8675136e0dcc23e842915a22c841288cab246e13b48a6447d8e2e5ce46da893d143d0dce173847d141d09460838b070fb63f2c54493110076081411782510e5607444f741ab879e2aec0d58b15183a22620d5c3cf1576013c08383e11d4e2b44192812b15ca1c5cb9c81ab164218445ef85210c2636dc83241ab926e4a6c5c4831b0fb632ac8b0858306d6004491b83730356329c44890e091570f3c450cabb0256227e4628ae486e724dc5c480610fb65b3c6e98372908736dc6b547cba0d223140a543759f960404903400390861f2c8348003162a2aec1e7837515c908e63768238908711b43e590691085226635f860b112733ac19e488b819622163d18a7691032c6443bc7a3153921d630588c48f97000c3e58875079e2c5455d837595ee0dd46e7487595760f3ca588e1315ed03c6078854690cf33e452280772bee41dc5cb484f8d7e357419e47cb909e000c1308493079e2aec59b846d1e6a23a40c38c1d148a269c4db8913141e25440d487cb15a20c9403b8bcf17062d8c10a879e8f971f2c5448ba12785213e55d89c1079d21365238bcc8007000c834884d15ca2cdc55d83cf15ee3234b8e88c4909b000c834846d10872cdc3d18aa288b31e8c585436195d20c0e3d18a9680072aec1e7845900060d8418144598006013c1e78af7200a2d9a1b0c363047a2cdc2498f352bb22c1c57b88e91852061c2d683fd110a0d82001c0031575085ea218aae80070f3c426804f1086213c27689c110ce205446688cf0806231410b86c3166e2a24568800306621162433c7e91c1a028c4628217966e124c79a95d9160e2b443808755042d216e35d8d96909f013c3f48843009e1dfc3c2881503a2233435d8645017a3064568484d809e270442387e92e01210e02789c11086211e6818f34908b13d45c4484388ae0edc3f48a392426369c76c8ea3109210445108e4b07c502de5e68daf016e3452125c24b08ae098c29293dc907f0f8c81590fe847f003411f8212907344fc81d423f91ee003434186d30e12080c818823f02c520b642f904e905736d47288a1e84c71f2c7bb953a8027004c131482380265da2410c01316b120760098dba8e37004c38d46f180261bc2377c0130ddd205e0098c009023004c6ad480f8026383a1d1c013074520260099440900f004caa9480380264e9a3f8c0131141096e009825a8faf004c84d47d1802643b23e0c0131f9d1eee009884c8ee7004c4e84767802627da3b2c01322a11d4e0098e208ea3004ca1c473d80264aa2399c0132a991cc600989948e5b004cb78472380264f2237ac0132a811bb6009957e8dd7004c9ec46e98026599a371c01319251b46009966e8d9b004c37a46b1802647ba357c01329491aa60098f148d4b004caee46a3802656da34fc0132b5d1a6e00995bc8cfb004c9ce467180264dea32ec0130f75195e00995988c9f004cad446478026568231fc0132b39189e00991ea8c47004c9f9461f8026561a30cc0132a45185e00994b48be7004ca694239802608e22f5c0132071178e009943a8ba3004c9b445c980264efa2e0c013205116ee00993128b5f004ca004595802651e22c9c0132835163e00991848b0f004c87d4575802623ea2b9c01311f115c600988fc8adf004c56c455b80262bfa2a4c0131585151e0098b1c8a83004c5a3453d80262d1228ac013161d14160098b288863004c218442f802610ba281c013109d13fe0098b4089f3004c42344e580262aaa0a5c01315d9013e009804f02962d04011938526fa042c04f44d99f8a199a04fc8e7013e233225eca07223a23941b6420b8416)))))) (q (q (q (q (ReplayFast.packedGroup 6 0x4d5c09588f708da1aec02785210dca4994468884907ca0a5c45041798006013c6cc83230f3200ac001804f1b320c8c29981150d761d7c0bc8abf155e2adc55a86fb23ba30c45d19045089a113c0e3cfc90a1a071a0bcc3230006013c6cc81150d760d140bc43238006013c01583230a920d040a543238006045435d802b08722afc9ab804f1b322ad455786bb09ba1f141918a9289bb233446883f725ce382a21cc12b08710c3e1878aca8873013c6cc8163068b11b44508d970b0904560158345022a315421c84678a7a14145c78514887304ac147cae915c22e3c56e4115822a0a3c3064349a2262ac2147c11500560a3c29e855b02961654193864f08723a649738c870d42049c233892c851f04541a2802b0abe4a34001804f21fe02f40099221068d004e009828e822b0d140158003009e23dc08a8549157e2abc55987c325ce0d2455a899319be0fdc70543498d0618f46358c752886004c3324115868a00ac001804f09ba14f40a58327060a14f428a87c3064e23dc34190ff18d602f400883130bd6011408a84e5069234543f4953089bb000c1a2802b09ba157e095852195be320444c44dd91ee1a0c6358011058e04ac5748add0f8619d457492f707cf1d54705809e87b314142ca8c30868b0d14001804f1b3200ac641838d871a0c9c095853d0a0a4f7c2a3438d95c24bdc73b43458006013c6cc802b02460d142a48aaf156a49245584345809e000c091802b059e04ac1a0c3271b3214f4182d2f10a8d0b3e0278d9902c7052c6b78ade82471a1c2ff88f7216a1d040d88c2510920c4c7b8402b918a00aa03ac2272a6900ae091800300ea1524557802b02c6170455842a18b3a28da0b1cab7155e013c3ed88f714f219e45a88aad00522a4c0b1810715665554102822f16e2544c79582f303a213b462c89ef01ae1b743d441638a92403455b8ab51b7a477442580919fba33e45cb8a471ead00ae2a48aaf009e192453c80791f9600ac0b98ab1251a04f421d8475059e3ed203ccaaf24422ab422591352ebd01d6091800310fa01d403c81630ab614140a5859501220f9c1938f3108ee30f402b86131bfa319430d416380f2000c0918075009e4a340b192a1119e2054095935715c22b6c56e8a7d1eda3de4716844303a232941a282b1117a46c450f4163a51a013c083812b15be2b8456d91dd119e209c4258ee280f3000c091807510fa01e402b855b029602441f38327047a339484b8547017a1b4c87f40798006048c0278075060a1f6c38482031f963b4408086830cda03c4294812b15b629f41a08bb480eb013c236816300ea14140a580790a8e1b342f983210a2a015c1c684e507c20a821c6c0cb064e33ac3098d0917ca157c08d432191ee1f6c2ff8311198600440d7870d0e8e1b647d088491fc10a862b785bb1bed01e60278057020e145436985050fb62d442b780292aaa1394102822f2a262dc479581d105e613b44f781b101ae04e48cc80b480eb0c840b1804f08da1d7c09580f1148a4eac57089a7136e19cc0298913141e0abc4cb895100ea01e4435973b105623a456282d300522a5c53e90ef0ada0a82190c04f020e058c0958add15c219dc1909221158a184c1ec8a9714fa4ea432d8f3b017e0e321eccae11c5e041c56e8677126e23dc3ed831b1712051c0d88a7d275237dc1b8865b040a20ac74682e719590c860838add11ee1f6c0148a972aaa08141178f2b14fa131c5b8951316de0bcc0e885e11ef227bc45a8815036221446564163809e0c840a5802b0b76058a106cfa10d71058e027802b0ade1f6c47b81630a8e0dd419382030a2a1c2443e8f0f23e6038c102866d24aa22ac2808851216e139402b88ef02e61f6401d820d26963a22015c7db19561c240148fcb2e9a3bf40d781011c6e00aa1bac20319390c8602782030fb623dc0b180f10c9211b409589a7136e291456e891312a25cec1ba8ac52e721c5c7da8435064223dc400831b171206c4677961486eb00a4190ca970ada29f20b1c7090da61a0c87f944d02c61d14a3d81b121ad0a9e1fe8b671b9e26dc7e48c8d1c5a167403d8a3712e605640aa83471b460ca419587c5013105ee0bd8aee85432ee426e875b1025084e1e1846d02fb1e8c10996ae82472314091417b8f861d5443680b68247048c0bd82a70432024c43e8521156a2afc5578ab71b7a2acc7ee92e723ba142c7e48cf91b3a1f0c4918a23122a0abcb54894913620fd40be85e9119e14fc15084c904560f62153c17b0246000c1ba82a70a92156c2a3814b0b2a0c82153d28d02f22ad455f8ab1155e2adc6de843b0ce637d446792e71abe0aba0bcc12b251a2b6c5748ae115be47744018fc9119e1b2477182ab054e29048ff8179191a549a1bac3750f33152429e86cd211e052a1bac04f06ea2ad455f8aaf156e36f433985099fba33e4973900d172d0dd609588f708da4eac5748ae115be19cc4338ac525ee22844748801063616141db84350d4905ee0bd860d024605ec3cc837502564a3456d8ae915ba2b7c97b8803119e1f0c3aa86c7104e1e5c2848ee28f3315242ad85470296183e19383e719ca015a1bac17b06ea183655f8ab122262aba1bac17b251a048c1ba88a101e204ac4678a4515d22a5c64687c51c150dd60bd80030e124a340018687009e1f9c09588cf0cce4bdc40a877f0e56) (ReplayFast.packedGroup 6 0x404231838082271ba4578860b19d629fa004c08f005600240898549157e2ac455987c3191a0d1c55a8cdf0f6e0ffc2474347957e000c83c88e717f60d0637b836e8227023c0158003009e044c29e8afb07fa234435d86bf1c262c6400994228227044c004808f008e00ac1a084e5047217ac4748435087d0d061e18323036f06dc1b1817a8657323424741b795de2a6456387c31be1044e047802b0006013c089853d15f609ec19581b682270024324808f0056000c02781130ab614543e18e99191a2514b89892d127e015c340825b06c60cac21b85470c161edc8458a0f09920fe40668ce484b7156c4a28e990dda15bc4b088eb064a039c79f84bc8227013c3af887d0682327474c889915062bc4580825b07420ff45b38c8d0f861b0c50f848f131a26ac52082ab0bd20d340898e788683013c341832b01fa0ff43f488d1119e1aec40a8bff0c8218f470680d710890cae00986e10dca2e22004c08f008e0f0c0158003009e36640048549157e2ac455a82138d7e182c46888cd07fe10046468e99128a123c511859b0b2230ecae1400980061a1c0278d990fce17fc0478047005609ec00483c1008615a428f851b00220cac11c8003009e366410984c115e10cae81692d6801308f46cc85330ebe0d042ad854700ae182c33f80cb0eaa33ac45f86bd06520cac192862f191a3a644a28009280612bc3cf434186821afc3058ceb236e29fa1a0cd9915e20c8e33a8b67191a5c4c173427b8a7a2c648db8afa84271afc1e18dcf0f462a620fbc53d15f606dea118e1282ef2bc47808aca8247298401d820f20f61e72047c0470056000c027808f0a922afc0bb8ab7171e2acc191812282ef152423683c30006013c08a8ab3036e049c0bb41b78a92013c0018115156611b41e1834102ef2ad453c860b19be264c3db80f198863492047c0470056000c04780f102ee119c0278f61036d05de015808f01e2119c0238177012607dc58c884f164907de2338349042505de015808f01e2119c0238003009e05dc0dbc46d078619d40be8b25161606a621489b706e505de47b8801063606a437281b128fa05da0d4c8011092019c0fb8f2e82ef0c6c3f4880111ee00445c485f71ca6466a078c08f08da011c0158003009e1d7c07881731ec2049c0bb80570a2a13942a380cb0c1633ac84586c109922f940d4856c82ef32740278f6108da0f0c44c8880824f1c440d788f70d062ec43a2968f21c103c6047846d008e00ac001804f0ebe03c429e85150f86049c2a3860b0cf6339c02280570196422c26481b709ca15b401d8be514a605dc0d4c1a9068e03344a741b78fd20c6c5e78d15064a08142b783b704f5049e29e85150f86192447b87d7024e103c0db926506320b3c3928bfb06df14048b440f1811e011c0158341193a03c4546858b163103c664e834908da0f0c078888b23890d2613086bf0c1632744494341800623dc0278683081e049c0db86e524ca212418c82cf0e4a1ce49e0885111d210d425183bd1f46176c8b442cf8956129c22b83bc836f1a0c47b8c6b17fe1904008852f062602c48b241278d0623dc3f4831b036e31ac5ff8641016214bc8b2408f8006011c0158127009e045428286fb1b3217cc2a3860b0a7a17ac16784e50f8a2f3c742850f0a1a272c04788ee859f23dc400858506364a6c42481b10956129c1db84350b5d04560bc8114824f000c0278d99008e00ac1678179024e0c8e001804f1ec223dc1e1832313262054b5a810c864736642368876859f366408a8123024f2c641918b24824704546cc853311ee11b41e180f10246264c40a8b551cee1e8c54f412391ee20042c2831b13464a6c424885106de23a208ac1150086048c3438d990fce17fc47b8569299e147c3778011062602c208ac1230d0e366447b88010636268c37781b12c5602c2078c46d0786098443b4047822a03c40b9802b059e0d042a4853d0ab616541938f3f1a1a011c32b92e71d3206ec093906486830b3c08a834106922afa1a0c12b059f0454078802b0006052c5578adb059e148414786831da2524c709411581e200ac00181150a922afc557838d156a1afc21c8ab7068205e60d788f70bfe05e221cc6bf23ba30c47e48c7f11a10e3655f81af11ee013c6cc8ab3171e2adc38886831da22ec43a28aad0dca53145c48a92822b03c4001846d02e600ac027875f022a0c9c21c812b0a7a151c305838d0a2a19ec5dd875919ce015c1a3c0cb211635dc1a384d30552284c50b894d12b606a42b681e2871b10e447b81af0bfe05e41c64439835e23dc6cc812b0a7a14545c785050fae1c445d88ed10e8a15bc3728b89298a139208ac1af11ee052c08a852115be17fc0bc8ae1064719cc42741798e221a1c3a44115829606bc47b808b009e366414787110d061d1435d86e524ca2344424831907ca32ec7d9866a81e300ac001804f022a05e419180f10a910a5ea62856e836f499418c86e510923b6445b8e4f0e4214bc8b440f18a7a06dc29e8515171e141435d829701e20d163058ceb00ad0a5e47b853d0a2a1f0c0a586830dca4994424834507ca0a5c3f484e509be23a447588510dee40bc8b485f71f650a5e18c88f70cbe0a5c2f143459bfa07441f987e909ca137c2f588e8864705e408a86bb06462afc557834195661f0c26e432382f2045435d802b0006)) (q (ReplayFast.packedGroup 6 0x225492940a18fb642dc96892272c0a1a3400885270bb24b2c3a08749115a05a4424408f803a013c004802b020e023c06b80e1014e051c08387db10923b6405040e181ae023c0278009020e24dc00e802b1712051c053c605014e075c4db8373071e10a457940d7811e013c00e80090fb6000c07280d708c603841e08d5507023cac276803281c3022c08389370fb62e2462d822920061b940d683870336277206bc08f009e0024001801d01ca3aa43ed8107254224dc01590b700221eacafa96050bee08bc29391671e562fc40338cb7026e035c40a80bb01c60de41f183e5119e10cc282408f8012013c49b801d0056000c47b808f035e055c0708f6108b64a6c7c140e1809e000c0158009003a023c0ab8177077a03840ce885102c506760d78089011623dc49b87db033e1b940f68815119e0f9425584a5114a06748cd41ed820e1f6c76c8f790a5a1eb20e3cac502562ab20cfc849057905de02780030056002400e808f02ae05cc49b8b89028e00740709221009e000c00488f70056058c428904d102a589446783e52ab636d421a83730a0e2e4c8068ae082c7273c73b8b6b15c1055e0d7808b11ee041c49b87db0052555438d822f21c21734795889527de1ea2047c00311ee013c0048937003a1f6c04780e52536173442486e5036204fc1678011114a55f48cd40e58e3600aa070c5bb0b5d023e0278009020e0074001802b254242dc47b89370fb60f8418d8b89209a22d437281b10bee004434980b1044e228c91096d31316303c28081d10c8a02f466e8e85156d00760278003001200ac04780e502ae00740b183c10e221f6c663834707162d9464e808901c221443d58dc91769038647486ed113205da00ec04f00060024015808f01ca055c3ed871116ca01140b181f1077607b40e38815109220ec0d6801d10a22254070827d0efa175200ec1332d9e1eac91c8205033e10d400e80fd1ea2384c2b741c7808a07c41dd81ed038e214407085291c0e19b47e28c631ef2388c0e883e30dea0f9466f813b82ee2ad2070d239027602ec07081650e5e067a0f8c4630069071e3ed96cf1ba604ec91c80bb01c2018c27b8db882c7013c00180090056023c07281570fb61c445b2816303e2331c1e081fd038e2054b7085490ab6183c2a341fda4aa2144b2e81010705071e0f883c1040a2e640fe9221038e0e2a0fec101045e0e04a2480e100c6018427b81fd0f0507c60f888512cba5cbc47441f18f56316c102949324420db414941c78d620c3a0abc04f0fb632ac85b80112aca560462b96cf22c20b8c0ab87db116229a46dc4157907613dc79540e58fb624dc341944d01ca022438886670332063491c8157056607c4932854300ce1c6c0b5883e82af1f6c7bc83f3114503963ed8683289a32ac85b80112ae2560438d80e5109220f406b854281cb1f6cabc82e322c21eac16f8f79116207f415f8737107d023e001802b0012013c0e38179011e11b4072854915662ad435f860b0cf618b44688157067a18ac17c88cd1a4a0ab412e875d0c49039602781c70e2206bc044808f11ee1f6c65580e506d63d8466384fb04a60ef418383e508224a6c2fe968904b2212474d425991a20d142a34253820238dc7ba40e5809e071c0bc808f08da1f6c3af855f0296151c129884900ae09642dd856f0e6a039427242598e2206bc014845f0202331c71b8131033d094e02781c702f21f6c047855f0a2a151c33d860b02960c9c02b80cb0c5e47f46bb41f78256226456f41c7811e23dc3ed8cab00225594ac08cc322c229a4795408f91ee1f6c6558937011e42dc0088fcb2ae21eac189916105be0ef4352408f8d0623dc3ed81af0e221d14333926507e60664a7740478eaa233440586971b5d0026015808f0012011c2338c5502260ff40e38b251616373c46786c508520b9a0e3c32302272bec5798b8f15dd011e004808f0056000c027875f0a6636640238549157e2ac455a8ab70d7e1bec8ee8c31174641142218445038d011e6cc80470a7a156c28285470df630c47e4881711ce110c222850d0f1e24b40668d3c808f366408980471b32044c8db8b1110c639da089d61911322bc2004c08f0056044c0fb80090a922afc5588ab3156a1afc3db88d107fe0caa004c1f7011e00ac004827a808f46dc58c400983ee044c0048173011e011c015800304a6156c28a85470c1619ec3db8ce71d323234b89892d141e0fe402b908b1bc2430a129c25304b246dc1b7817684b32bc4577867b1131094e044808b009e1fa464e889902ee2bc4080846316ce0e041c38815044209648468c750f0507de004808f00061a0c76881f704732afcb758bcc83ef000c00486831da2023c0fb800300121a0c7688113011e00ac43e825b04723a64191821702e62bbc5638a9913c6084403b8c1304a629fa12dc00300121a0c76881130e2205cc045808f00560d242ad85150dda015c3e188eb0dfe323412d892c8693013c3f480fd07fa373c46786bb102a2ffc320872b21f251ec3354113811e00ac001804f1b32044c13d8abe8227000c0278d990012023c01581130a92156c2a3860b0d0e05cc76880570ade19fc67583250d82339445f8f3f07f21d6474c8c8d0189044e0018009011e044c1a48ab086df0f041a343498d0e3b4468d8aac8227000c0278d99011e00ac1918112868f) (q (ReplayFast.packedGroup 6 0x2b420a9d2a709023fba05bd18b04f645cc059d10100d100ae33c80568043008401584e50006150429e854900ae1efc39e88e711d2061c05980b70add02ce1d48325042226d451880b31ad102de01080030e7a239c0a985410a7a1efc0fb80b682a7008401580030b2500ae01080570056141433c82590006150429e854907521efc39e872311ce44fc0c380b70ade03bc38b8e971cb61e4c29b40b78786150429e87bf00fb11b41b180b68057096411e80030042150429e854900ae0ea402787bf03ae11b4324873d11ce23a437b818700fa15bc19287171d2e00ac12d88c50a2a3a6479f86811446287c515894b0b5231940a9973a805715bc474854900ae0ea44738187009e1d7c00185410a8e1bd4a3887a505523b740f18c4b12b225c4015407d91d210d41e187bf08da0d8c1db826304960e0466885b70a8e038c1028c8b0cfe294c3ce820f00fa14ec28a42598042152402b83a90006150429e814b1a3208f402787bf03ae11b439e88e711d22dac97381870b7609642828679227e065450f851512da26ac12d802b0a8e35242f3425991d2061c37b823d0f7e11b410785150b5a287c03d894b12da258cb9d802b0a7239ea107c687027619920fbc5c50d5104a629e87bf0d36193447340218252008455f83a9151906563df8cbf25ce0fa201cc687027640c2015d45306122232010c259051600840948b250df6239c145802102522c9437d861100560f0c01c800310c2217c240918b0cea27840298f43032a060c4cf92250cee12dc41c407790b2239c0c38983019a115416b94a90825008601c828b00ee008456a832509024a9c745918b22aa5ce47a1407780560a2c01083c3007211b40fb86752316120442c92a711ce1c0410780771fdd083e54a8a131306083a0fbc04f047a19d48c5848107861d7c236885917ea4a9c473870103ee089e8c5822683ef1efc53d8c8b29160b5c0fb875714850af6482882121390ace5fa87bf10b2239c0c3918b22e6291414984511dba2964113429384f60332010c02b078600e40eb846d00060d8c0108a8d118a03a458c824b154e3c143ea88e710424a9c380888921ee0bdc64540218056075c027836307861d7c01c846d23160084145867509021efc42c8bf51d32239c3808c8b29160b5c5218757141e259410781f714ed0a2e462802a84f7462c8b98a45142503360c38983137e444422a4021a316115c9ee8f770496098c2568c2504c214948b98a450cca19bc49080cd00422312015c02b04b300e44638abe841f1efc42c8bf511ce1c0422a807d041e104c82b853b0f39089e3df885922aa01a2015c02b0253231c01cc00316862b0401c80031582584c1138003158204ac575812904b1096e3448a4a8253000c5478227158204ac0278b4308da04a45938fc904b62f64232886f1ced096e0018b4303ae1b4c6a195ab26fe2fea094c003151e2b04113812b15d6013c5a181d708da092c3418ad714960c9403b97392b562c3474381f1118a3a6479f8923125a288c4a4895114263d6436185a9119a12f409485910d4d096613088991189089e0018b431582089c01cc03907862aa423687a2844f000c1139613158108fe3828f44844f000c02781fd8cde2a3c27e868114962c320ebc1d7079d07de50b892112b6078cb18890883e3100c46782ab07b907b655f88c71581075e0cf88c7166d067e0018b3880431afc5c6802080d3284c74e806882ef1c8c29e40d1974e239c59b818716722c1c59083e90a16215a001c0030696000c068924d2612171a068c177000649341c4819f157e171c1a5831b11ee034440087e903ae2f3421a84a909461a940d884310b0a552a068c00302ee0d2c47b80d1033e2adc55f800d29ca326c6d786f70df61b4c8bb828a833f05dc00183a9151a000c79b834b11ee0c6c9268389033e200440881d788ae3a520cfc00307520034545861d0f720ea47a3805682af2c84aec8b37160e124c74f40d182ee000c9268389069623dc2e3831b01a2152455f81570fd220040eb9079008a54fc696976100ce20540d88cac82af1524001924d0b8e003411f8abd0496135421540d180060e240bb834b11ee49342e3831b067e0ea402b819f0fd220040ab80d10dae075c0228c9d2a7e34b4612801100ce0cf42fb86d92335075e2ff86870b0a04ec1bf877d097503463f48d9901a22cba0cfc00302ee0d2c92685c7001a092c408419d82761a143328f771cb105de55d90330005055e11096ec8277146c28f974d27b903963f3868505b613cc82f816d0ad617ec378408f9092247c033402b82562ba200ec51b1255000e0ab80e50786000c047801d005605a409d86bf0142035c6e796eb186105a628286ed1861055e23680e50786023c00e802b0143399417d80d70df62f7c67c8c3113fa10cc74284b71916210c51140098cea11f41b94003811e0074004802b009e000c0508e6501ae055c1e096cd1861055e17d87db18b603861148b5b1c4e37ec1c340d785f6141455b8a850ca22c42053c5051cee2fb474240a18006023c00e802b1cca198c0fb83d8805330c42824003811e007402780090006029c07288f70142117c0d7808b00521f6caaa822f0b3e3de44f78055016222543d440a7809e000c004801d011e23dc05081af01ca117c04587db2a4a438494d831900ce04cc2e5822f0396) (ReplayFast.packedGroup 6 0x54dc468815502b20932034c0010042008c004800308da031c05f81071cca035c17d824b17be06ac03440bf818e0024000800321ca11b4950867500824a9c240918b017e284c0d58a85153e2c0c01d82f901f101065938a8f052a184437d848717b22f7c02040c78042002400088c5018d01a689f918b1cca14cc3ee8069064a5ce48aa8a23143e09ec4a58a83153a353c6c38df71d0e1f54102973b1d1a04741218c72812f44fc01d82cf012e284c07c40c78006505407892a1000643946659415152e29f456e918b227e00ec04b82cf01f2284c20280c711a2055412640f9a202288c15188e8812f1c141ab4069959a2a5404b8acb0faa01a2078c0031996439454b918b0faa008c2998107188e19cc034ca45072d0006004800308da01a45608ab714f219e489f800118621bec5ba848717b201064fe8c8a8003000c5608ab714f244fc33c802100461f7c11e878908da5c3455691551c5e03bc03d892d122a258c4d4804115663d2c0008b9306e2081410d8e8d01430714b63404180062b048aa913f1c5e287c4a5891701de14cc0838041156a04747ee973a80d300840118009000601a4b8680a1020e02fc059cb27151e2f6456b40a180d211b409580a080d30084011823d08da03c4b8680f9033e5ce4192918b0256000c03487d315022c0cabb80ef1bee3a1c89f8819120a338c12f8d6903821e32034d1552e72462c0018e9100d202cc41785e5110e20b444740b3942602ca034d155000655dc40c8ce32dce01a20cfc46d004208f401187df01e25c3407c819f2316000c56487d3038e098413d9173148a02ca0e3c7d30c3a512c46688cf10aa3cf41ef419fa542462c0959221038e2b7453e8ae1275244d48cb8df70fa644fc7438d6900f6288c102897314263a341848d3a81f30084011970d01e208f42368533020e39948c580f904c209ec8b98a45129a0124b9d953314f6067c54240f99cca04ac0e38adf27524eac35940f18042008c3ef823d0f12000c0fe8b27151e04ac575805b15ae0c9407797391bee1c5c74381f11ad2081474688e70e0624b403d8a2317c625ac509821b05a207147c040bf81f212045668b4f0c22462c33a89cf19f2284c88040b392de0c2405f973922aa02ca05fd44b1c2900260048389249a171c03cc021020629ac00686350ed10026236800900f202fc0788a930faa081a078ca790042008c2368b7509022abc14980f104c10a4e010810300e21f7c00186830c6a103c30193bb0d760afa05fc079001202fc01080f905250afe08180210d0618d41b59181107e55e400840f9864a3a2c8c580f88527008c0018a7b01d22b2c0838ac90fa61204a2588cf10aa2414235887e830720c417e88cf05523b3a05bcd7f1aa101e632480b7017e29e44628078816f008408182df040602fc0048649193a462c095846d00060a4c70c81832e72455474882bf04f602dc4a688c514fa0bb456e42bf993a2a0c54e8b0100760afc50982cf905e1794466859916dd0afe8808a232122239a0c1cacb04f6060a149cc9d231611b411e82930fa62b245408b012cf60c94743827b22e625345fb4293847a04ac23682bf04c209ec52281832e72455405b4183948a2534b9d89bf025629ec065811903060a4c0c28c3f0e0d0afe5628adf2e72455474880b681f34554b9c815281bf4a9c13d91552e72288a004c0bf00062b0456b832501be07c400440df8006037c56040bf8042008c081846d06c629ac15f80bf15261f5407c820796ea120410340f18c16337c0788992840f000c7df93bb0d3e411c3628ee481f31f5453c80230ebe192410182df19322acc55a803b019a4b2484887071dba26fc4308f9f040e255c82381e4819b27f447388eb10be3fec4d98c8a817f008401182bf14d60d8c324846d019a0b3c17180e9153a0a2c2408c9d160200ec8c586751242244c49f89512e76093408e80bf01f20be6380835685c72a0c35f8ce2859f03340108103057e1a0c31a8ed100220b1c8c5867502a61c0448240cd8042040c15f83630c9211b4101812b23160b3c16f8c9d05c6032c522827b0306033443f42ed8196170c2b64183929a5cec47388eb0232060c88042e3800600840118a6b02060b7c15f8a9d178220646718e4d14664aba16fc70900061b4c78590fe859f231453e42bf8042008c535800302062b046658aa908ae2a3c46280e91636041c34186351c322c347688681002208c41c393f11e16199432185011bad040e08183ce8517315c7b481f684c7233412cc6bf1629092e44c8b1a82072aec08181d7a49a008479b805b1021040e55d81031ada000c010802308da075c59c8ad115122c848c5832522aa5ce489f8e871246288c4a8827b14265cec58a882f001e041c46680bd0d1e433a0ebc1031ada000c0958b3915ca2c8489f88c50357008400186111989067e8aa90d88207075c2e38abb02063a9c00181d71c320084011875f033e462c5448b07154600ec0d58675090203a40298a13132e3ebc73c887f25c6241417b89d68357075c0d541038042008c0eb80030ae6041c3ee8c570a4621443d788e911ce0bb421a86f703ee0ef48ac8853240e063408141f78a461f7467495890cd9075e001802103ae0e24926805b145a172451a41d795760084011812b033e462c0eb832522aa5ce45448e8702a6227a0ebc02114d6)))) (q (q (ReplayFast.packedGroup 6 0x1784768964e804300042ad80090006052c2c991ad1b89003600180230042016c03c800c80b700041a5804f0012041c011807900b6008c0108003164e2c346e786c50351016e02d8079004500d6afa8b5b1c4e00d202dc05b004600841fe80032e89016e011805b00f300841fe800106962344362918b174a01deb88815280b7000c00085750696013c004810700420ff446886bb16721a0c87f86b50c79008e462802107fa000c0959411119d008600080fd00020d2c027800900062bf401087d315de041c57887d51532008cafa8b5b26461404579961914fe182432c8ce501c64a347138d06804300040018afd0042016c3748ce28043000407e800300022bf41a5918b00463a2c02d84811426013c004810702562b6c01088b900ee2bcc1438e7719f2440203bc0010696000c027836315fa016c24080091f220eb447488e715323934971818705ee33c202dc00119d9008e000832715b622ec010c8c50006000457e8f911032027a006d1b71635002600080090006016c03c800d0042008c57d8ac71f2a2bc404e836723ba291411340238042002403c805b00ee0ff40008b4d10b21efcb658bf50046239c46884430d8e1b244908a1317062d9c4ac89d70f2e43243b190ac813b000457d8ac715e204ac06f82b2801b008430e800900f2016c006802300ef3c0456a402387fa00045a687bf2d962fd4468844101ae20bc5b34021801200045a680790046016a006c009000201e400180c48013000c0008009001a15242ad853d0a821cf42a387bf17ea239c0c3844300421b342828fc926ce40fa010c64900ae00042ad8549000615041d18bf50886061c3df867f019601dc04e802105fe0fe46e882ab0699027633f81871a9234ec443846f0b3631da03bcf8919ce22ec2de402197063652006c001069600241b1800d000600045ab8abf15622b047e08ab52d962fd42219173177a0272006c00900020084006918b00ee2bec58c8aa71c260ff45d2917304f60c043ea8e8f2202312c4464077a3160d8c42c87bf17ea01dc1fe8dcf16ce167406b8e8f177a312c43690c9017d01de1b18076801b08f40108009001a1d7c000918b018e2bec58c83fd22e62ef48588921151a0ca44ac81e323fd031e8c5823d06c61efc5fa807707fa373c5b3859d01ae3a3c5de886d017f3f64856407797ea1efc000918b02562bc453f8a4504f603a403b40218006000457e83fd00122c6c5a18363177a46dc6e78b67191a2e945478f0523fe0ac447382ab126225741228a1e801300840018001001214f42a0873d17ea1efc47385950dee02fc8758504817f1a0c33285010d51002600181ed0c3a0d8c000834b001202fc06383fd01e2462c6e78b670b3a035c5928d9308922e1a06bc3fd174a5c4442c87bf091e035c51b8301093903c6000834b00062d0c593886311ce1bec15340c780060004062cafb118e2bf205fc00900020d2c027875f0c3a0d8c0108003047a096cad5812b017e0ff46e78b67174a16747098443018a462c06380d7164a44fc5118f4312ae3a2c8218ca481af123c51b8e8b11760ca4521886d2805031e42c910111062a340d28a12818b2d0c593969b161902fe0008363014305ec57d400980020d2c0278021000615d43418ed1017e002405040bf80421a0c76880010696013c001857504b602869868e6b00ca181c0c8964f0d761bdc6e782d480f3000400186ed02ed016e00082388047000400192731c262bf2010c3cf00060004329801f90322ce2004c00120be0b6c0b68a4d21ae1082000c021000600042a4854100120e2492681171e6e01e428a970d0a0a13fc89f81dd00bd002600180010a820024282821d00b5002600180010a8200242728549003e15bc192973922aa008c2a3805b254e182c02b86f50cfe422c0ec81d319ce12cc062405b8002000c00488c50b25008e00180010a820024272801f0ade45542a49739064a19243ea802100461d7c08187890c3a041c28a82df254e015c511892d0d0200ec4c7899d1e9217947a0851709c2151200fc0210006000400484e50a9243942c98023020611b422b805705161454340803b003e151c2b68a530342038c71b838704624234612852904a63aaa00fc363000615043418635118a3b4495380110ea2239c43f82c72592322a004c0210046000400185410a921e2411e970d0ade0c940048505003e151c69e80f31096455403d89630dea09040df821a803f000428280212e1a15bc00f8bd900ad007e00180010a82141401081070a2a19dc89f85492e1a15bcb9c915500f6258c51189750fbe08f43c48057048216bc077820504363a347a580a0801300042a480210206000c2a080232e1a15bc19280710a2a5ce48aa80090a8e19ec00f92a719ce1edc5118a1300ae1bd41548ce4803f0004010802300061504b86856f22aa1524b9c86491f6a23142dd4009800600040108103004601c4b86856f0fbe1a0c31a944d0c06108c0a5836b081e0afc3a888e724ca1bdc63182b72e064f12000c001249a002405f85c7156e008402d800d156a2b3c5ad801f0a024cba02dc0212e1a1874010805b155e000c5608abd16ea07846cd40bf83ae0002034c44f0e310006000802100460024001806915822adc53c8a930cf21f5404b8ab3020e1f7455a8fdd072e411c64a9020812f19e40c1803b012e) (ReplayFast.packedGroup 6 0xd8c52e8039154e03ac5a18d9b16ea42948b986c901ce284c546826f1616012c01d92c9019903ae43e8a8d0cfe03a4073810b1616233401d84d7289e1b24b1740e98cfe182c35f91c52ab2030445340398216000c11e88cd1326233c36386c900725af486340e780021a1c7688897206100fe8c8803f01af135404fc10b00fb1ee43a68835119a233c94083f707be134450796e31fbd00fe3a687b910da01f201ec3cf007a2cdc59a864915ca135457b94b107da09b201ecb3515ca2cdc249803e801b003401e928b013e14f40a584ff09ca0a5c0a5868301ae02b4070c55b0bd6371206bc53d0e7a124463040ad91ee000434192e51da202b4ba6845d0e1e31ac9fd8eaf0dc207bc9d740ad80025d041d9868325ca45bcba380650d5a3abc7cc8c24813f027c01e800d0c9202b4a498e3901ae045c07c80e115aa509c1f686991c79035e94586830c921b4c31e84c701ae2ba454b8ae715b62b1453e950d1d7e03ac7da40ad813e00f40068649020603a403480f9154e2b5475980ad065a47cc78786ff226a08240738a231e8228aa081d28b0d061b4c31e84c701ae4a2c8f1409f801a032c01e8103022e027c070411795d22a5c5738adb23225434809848e8207000400680cb007a4a2c1d980e90206030c59e410380024a2c0348b750d064b9426a92e71d322a945458a1f12da040c21a939a8207000459f83b308da45bcba3820500ca41cc34e803b161103a6236836081971a0c3698641019618f201ec00d007a14f427f874d0f72052c32492e710da03a42b7832d1b5647cc8cb88bf042a16e2074c00109fe1ee43a6886d02964b9c34192e501fa08f4a5e83e501d2156c2ca842f174a2fd423a8299234d03a6000868318e203a402fc05f0a8103f600081f503d649947f640f180020c6c1dc868326f225ec61785fd0dc21ab48a081af18d64f04906827481c32bec06ec4d515f100f6070800d0d06037401e864901e203e626a8e9915a60cb48f980ad1e7e1d82078c68308462b52070c00d0d060374070803c81d300041da86831da23ddc0438c2500221b840a186650bde149424c912a81c32dd4070809f87da308c841843b08ea11dc36286c31abe027a070c00101c2135457c8c71167d03860008afb18e22d0a06ecae915ce037431e80df8d765d2206ec4c702164a0201ec001047a003434192e50da61c24320863d007a032c06e8b4b2bae17fc0278743010e50840d940dd8d061b4c31e84c701af042c9be93890eda3322065c7091da240c49db86b91c0615ec261403d801a1a0c369863d0e12201c0108adb11ee31ac258917718e9003600680c7007a2b9459b8aa3298a2b42063c53d0b762f3201ec23d007a00841f6800d08da524c05fcc231bea420c23a84771abe167404fca13187900f65728af7007a027659a807989aa2cda01ec001007a575c043804f8db63c8a01ec0010772003401e8426809b053c71e400d801a0f3a01fd34f11d2008e102843514010036006819315c900360068af700024a2c1d9803d1669003611e8023001a575c01ac03515ee00041da80870b12042c9be803d119e2cf41fb83f510da213201ec0c3000100d600083b501862b9a006c23d001a2bdc011c1930043201c5748ae710fa0bd2006c0010d0a0ed40438ed5027606742778bcb0cca416c08086f30b9e3b3435d84bb0ac615842b9827119b62342001c339000300041a5800280135c441574003801a00245498003001a2b040008ab10a924fe47df8dc68013000c0068001001200f40108ab71166000400680092bea214473b88c502790086004800d0006000401e87df15822ac4b8885490c920084b7588e91bea491c61f88eb10a2564438f8dd325d205cc0a98edc8043003400480012bea00d4428813c801b00340018541009a1f5427280230a8e00041a5803f0a0a17cc366855b009e00842b7809d2bed008600480790041013600680230a8e00041a58003007e14142a0855b009a15bc19295f723663e2489f8441179241741c9809da36600243c4913f2e2241748dc892c809b0d8c00680230a8e00041a58003007e14142f986cd0a82156c02780090f1238b489f9711004224b44918a2317c6254403c84e506023c7c04e804d0076027c5098d530bca37ca04fce2d07f2069c23d409d80020d2c027800d004600fc2828547000600842a0855b07860374462407981c257d201fc003001a1504000834b009e002401f87d30a2a016e03883ce807f003401f856f0002156c22083250012008c2a380030a820d2c0278f8923865ce4474905d10a244041028c5714261ecc28a84d30bca140433d853e807f00340018541001200fc3ea87d309ca4c8c28a403f86c60034011854700061504000855b0696013c00487892e22008401a84e50602016c95389450c16287c511892d122e2f8c78f807919ce02741fc8a130f6e1af4675803e813b00041a5800300b6003401185470ab625142a09711254e287c48b83630012013c010803509ca0c043c4892d17c63c7c03c8ce7129611ec1458d8b0a2901e633d867f007d016e000800d0696013c462802080470034011856f0002000c2a08e830ab5008e000834b000600342a0804f0012041c28a87d30046141400185410042087446240238c92002400185410002156c2ba8021006a13943a889050602223437b83cf0fae)) (q (ReplayFast.packedGroup 6 0x535203ec07d0c92027c006814f007a064c0bd8111118e2b5a0bdc0010e120ecc073918302f6018c20e86d923e254140af80d50fea1ae43dd857f1c0505ee00083b323061c2489086d521ee10d41c0817b01fd064e04f8649029e00f403e800d0f9605fc0888ac910c616b4454417f800228fc38483b32e82154c869918325ae07ec7d0919b224205ee90d857d0d71053e03e809f001a053c2b98031000219241d9918302f205dc34890f71e0a3c4c21a844f089a1bdc8b78665040a14049c0879d057905e600083b300c21074a649505063d05de00083b3224243dc21a838101fe15f400e414f800201f4006809f029e05b651f820082ab0d64000414f966e00041d98a3f029e460c96b84eb0afa4ed4262414f80024b9c890814709ba218c6d78bcd201a382c12f83c7119d050e00083b3147e1f9ca81804325ae139c28d801d2a4a1dfc2b2857f236a04f6452812080fb1c6c03e412b96ea2d0a007c00109e6417c00782da822f000434192e51cd60194890841b03f623dc4248319142a0b1411d9419201243f461289ef0c7631ac37e90d080fb003403e811702531a0c38480cb0da62ffc3208665239614ba08bc00d00fa027c08b81290fea363400083b31daa540c89092d723be1b6c5ff857d0cc23c32094c129090a43da094c001077207e41ae93af0db6440c75d41178c92038401e8ad08207000c0f290ae81c3000451f83b31daa212489084f50db61914adc88d8813f0034574809f118e2baa06cc0832831033e42c8ddc813f00042368ae9011b28fc181407d800213cc82f82db009e003e42d90fc801b003c006802181c2052a006c00f019e003c006802115d22bec9d08b250097308c025809114ba420c6188833146d0086007800d0e9a1ee441a950d004201f426a808d047e446ca19809115e101f65708adb27562b7c5de8e2d0ce62e5a010d1910042135440f807c812310ec6fa408d95e60fb421d8ba51f69008630e800f0f721d34436950d106a46440068ae115b60084716892d2236264420088d102b212740aa8a7d0cf2047c126824704861dc426d89d8807f0cb481a88be801f003c27f853d0e9a0034282814b007e1b342f9804d917e55643dc833519f2026201fc00f001a141401f85eb1ced00fe006800f09fe14f43dc874d10da0f3c0a592e70a0a08fc496803f0e7a15049b38129117e556406c403f8da623dc2f5820b0431003e006808d001e2b9cb6a8b22801f0234006804d14360134007808d001a1d343dc88352a1a135401f404d801e0234006804d15d22b545928b19065a5732026c00f011a00343a687b9106a5434436803f01f208fc5b983f7286623440268aca807f2b84562803f27562b7c0798bd0801f0234006800f14360034046800f09aa2b8456286fb22d629f2007c08d001a003c6248ae8801f0244369808d0e9a1ee48c8886d013e003a07cc03d1599003e006880715c22b1453e93a90cf203e4344817f0c82068405e800e81f32b8456e922327fa142c7a588e506d23c7206bc0010d120cea048c08d15ca2cdc431806a811b00340468b3d15ce2c8c0488b170ce618242844091801a02346ff800d011a2c8c5738b3d166a4b9c7e4823f122a26ec6fc88c701222cfa054c68918e10246000861d0766042cba388cd119e16241fb86ca811b003404680a9164a035c58c91dd0ce618245ef8a5d0121035e00083b31daa035c94595d7010e019434e8b3681af3b2c00040a981ae023600083b3188a2ba201cc00107721c248388585186a3e82006c039022e040ca49939b0072045c0819493001a04ac04680a915f5023601c8117020604aca49800d0c92543407c808d007a012c563412ba9262ba456d8ac50f7200848098ebf1bea465488d41178072031a081c0390c92040c59e8ae715a603e401ec44b065a00f46d5410380720034324810315d22c6408b811114ba03a419e4117963219fc546411195d22b54225832d1d6600f689a8c3f0079040e8c8810301af464406b408d9596126c196808c8207000c3a687b9106a11b40068adf0216233446786c91dc903ae0018cdf1282471201fcadf0cfe29f201ed1971db900e601c800d0a8e052c01e80e1000213fc29e803f0e7a47dc9a7403f800214f427f874d0f7221b497380570cfe00fc343817901ce225c3058069106e12d451180432d26131c3b8928127320aac509403f80ae19fc43e853d09fe1d343dc886d0a2a1b4432e8cf503a200fc2728f7d229e07542cb8d230bd100fe00083b30a7a0c6c13a85eb281d00e601c803f019f2cf4a338bcc807f00e4006803f15d22bec9d080a99632012e1f68c231bea1b1c52e8c871b8a2e949ea8474807f464406b800300721d343dc886d2a1a20d48c88363001a192456f8adb0042123c7478bbd11d63ed44908a17022229f40d18185133a22fc33f8119019e02a44934039800200f40068649009600e459e8ae7162e4b9c01f8b3f29ea2dd45fa88e7086a113c80c916e807f000459e803f154a21f447b9741151619fc08588cd1326233c35d86c70d921c2407383f50e8e014c58481a11362033612686291c0100fe9738649007e2cfc5ba8bf51af210d4227901919a100fe0008f77076623dc18d833f0216004446688cf0b6e1b1c63f8bcc8073003401e804b007e00e4574404b96964a2caeb8f7702f233fa01ccb1908da) (q (ReplayFast.packedGroup 6 0x3409e817b801a2b941e48ad0827b05ec0e4970d02790726000817b0d161f841d98d55037e010c12496f2837f582c000419f80662c7a0bdc0010fc20ecc6aa8523264605de0008cab1e41055e006937115ca2a245908b51001a2b4408395c5028700043f083b31aaa041cb0593ad062204ae0ff82b9024104a600083b52409048e3058d7282270cf458d411195d62b7c8b980ea81e7055c09e40bfa196000204fd15d000102669a2800081231afc3058db7200e1892023c33d1505008e1fb88d28043000c57388351dc900360068023004100360068091008e04ac5744047813200360488023001a524c0238ae915f62b5419683ed11a2233c80686c31e99011e011809f001b0244011800d008e2ba457d8b37017e492458c40bf95f632246118b250d76004a023c0910046003402380bf222600340118091008e03cc05fc00115b61ba426e87c522e22a62023c001001a457405f911301224bdc54b80470f8a209c41289df091d02fe000800d22ba21f40118a990f8a02fc6cc8af681e702441098ade817f02440118e9915b6044c54c8aef00d24b9c03d8a7f12e61a0401d812320e62bdc28087950d0639c447340918122008c87980910133008c04c8bf521990266463863715f9024604c8023017e04a45748afb16322b540888b25078a4774079886910d602448068f42822304a405f8649022104a6011809f017f008c0948ae915f64e841f680be825304a43e287b5004600340a1814fa2620002094c099004604a415a8fc910c61d545fd8d15179a1c149d293670c960b5c48a89a71fba26a470585771015050e54c8a97292a3712094c023056a1d5468a8bcd10da0722070d129000102660008023013200345f581290c3a21f4070915d245d038601181a701c22ba457d93a1154e509c84180911c620a82070d2a101c24b9c8898af3153229fc5778fc9047e142c53040e1a5422b6c54b8a7d15ba2b847168c8d0076142c7e48e888133026459b409fa9262f3204cc02325b50186b3f850480471c6c030814b0a7a0034011873d0a821efc04c8bf50b7611341e7817b0a0a1b342f98bdf1f4e4d9c4ba875520922f3a04cc061001a02645f581290431026603083ce80470004030814b0a7a003451f84e5052e000400680610296027c011853d2e8205b40d5817f0a2a448404985050d9a0262011c0010a7a28fc27287c5298a15bc29e85eb11d2008c68a409f800214f451f84e500fa0a5a040c0010766460c38480e703f253a47bb854f275e35f40af908d0daa020435c40998daa127a03ec17701c2050a030c09f00fa053c0308099033e112c4f0409980c206fc0a7807d013e003404c8b7516862c9c21c8b1a813300041d98ed52242019434e92a116ea3bb2030c14f013e0184782809907ca1e820ecc4f118de077204cc00d013e053c030800120fa43dc355844b118e2b52030c001037e053c006809903621074a82800100c20ecc87b84352dae4b048b740998002003404f807d029e06fc0ec91210b1202640f041e381161c2c6c086b883c356ac7828c91281a3c4c87b907f2866291c425880f1a55026636a81d91e0a026440a85a71836000435c815f1cc647c204cc0010bf213c436a95b90b6a15ec2be853103ba56c43da800101463c141d990f7089e07848f883e5119e203c7268b43155241bc04c41e1a8f6477a0eec00103f236120ecc0010c3a2fac0e291210b1213d40eb8815119a233c1fa83de83af00046c49316837f053c59b88c71671053e38d814e80c7000403180610362107489d416d80025d041d98a3f0fce010c0b68063083a5b94ba384e72e9a14642b2416d800228fc02187e72e8223dc4249121021a3dc427883131cfa15920a4c00111ee0eccba08ed51092448427a86e12b7219142da80830af21e1cba68355094a128c0d7814882af00041d98ed52b81053e000800d147e01f404f815702da03e40df81d7029e024ca19884b0c12477411f81a9201a21ac5cb41d7800223dc36981c51092071cadc81f309ea387c5df91b506320b1414481d70bee0044386923483af23dc81783d30e81071e0e281c11092071c0e9c00109ea13b43bd80d8838f000436987870c8a43f404185fd0afa2f6a0e2c0010da606c420e80db02e219140978284838300044249316837f000403e8157013e05b407c88f7001a28fc2998d990bfe053ca1991dd109606a44288b5501da20544248313119a06c436c919b059636420d4c8e9201a291a0b6c00102ae05b40064157800201f4006815711ee5d040bb81ab109244840d486d5284a1bdc385870d11ce5d34008885106263e6417482f08357000447b83b300c606c436c97471f2e5d320d4c001147e010c3f3974111ee21248908f71021a1b5427883130c0216d42e9887a82ef0004ba083b31daa1b4c424912109ea56e42da84690c89055e000800d147e01f40a18157027b1f9c34580431d82000402187e7076646d489096e509ce15ac2b3813d0efd050e00083b31daa212489084f50db6370c70b407d8e3601f43da8649013e050cad58177007a04443df8ad6829b05345544177800200341d980e72a0615cc0bc81768287000403e800d147e069c3e582010f96050a0d3c21716161f64553419f96ea2b5a0c9c001076605e4890806522de30540808d7d036a07e4a7e407d8e3601f20a7cb190936) (ReplayFast.packedGroup 6 0x6b48f98c3315a506b66198ae682e71a0c87f87f10c7904f66408add15be261457340ed8006002435f86c50d862c0456f8b17153a29740a0404fa43a000c46688cf02b657ac5758add15be2b9c8b9804b89ae431a004c00d0096041c076804f027a45d40b9800d0096041c076804f027a45d480586c90012428437b86bb0fba07740d686470d71077609e800d0096041c076804f22ea402c3648009119e090ca6c41ad8002205430f878109e2139c0fd81f30272019a09ec00d0096013c07687dd0a46559c62b85dd03ee07b2084cf0f15ad0026006804b020e03b457582130011012e076804f00960424b2e88550729042638d81dc809703b402781090096042c09e83cb035904f6027939480970424076800d03ba07a4adf81f50096013c09e88cd119e056c299800921060fd454c8af3072e2bc2004c04f15b62b7c57093ab20aa0022025c0ed00962baa0fac0ed001a07a40ee804f243a276c025882928ce36a2025c0ed009e2cfc57e8b270c6e012a0eec0ed009e00341018b35241620a459c410981da013c00681e927b61aec08594d10d1218f42638e471a4e3f6a055c065010d013e0068109020e02ac027881501da23340e6c6bf02f5042607684f9009d02ae000804f102a03b4006810909f2186443981cd119e0f94466815b03ba456405541dd9dae00020e6c00109f221cc3ee8619102a0ecc8538d552242191cb7f88cf07ca47c4a3d80432c722c7a055c0ed039a02ac0ee823f042e1f5489f89b31539077646d8aea839b000400682eb119a03b4299821b15d62b7c5628ae127561b1c1cd4109809e03b4006810709f1013e00080ed001a013c175810902f6182c35f97490c56131cb16417b839a2b7a084c001009e03b400681dd02f61f74439962d0f0213c427381fb03e6019c06a81390176456408480891b9248fa0bdc001001a0bac076817b0436082a0bdc00d040605ea0eec001001a0ecc0fa8001001a03b402781dd0766042cba48b8b02b607a40e483f5047708ec121c3f50483056c42a890510fe0f1c12f423b967e2c6c9d98e471de2556419a8f5483d31f940df41dd840615cc09587dd25c2064a095cb8b15ca2cd459c86e722fd013e38d8001001a041c08580ed009e04ac0ee86890da64b9406b863d0d3a07a42638eea83d300041dc87e5044607a2095c0010d0a5524660833a809f00040068107021603b41d9804f23f208ec9ff8b8b119a020c1f286bb22f64eb406b857f025508ee000809b010e15ec27785ed0db616d2027c00107663b540658ddf009e31b42b98ecd236a1e6c9d7423995ca2dd459c42278d120e7a10dc0f9047e085c89f89b315962d445414217951e2d4456b420b81da14cc5758adf243a2b145708ae7275647747ee87c9073507d63ee8edf2c5907365ba8b1a835b05cc466413dac32420c10940ed8e360004076800d03ea0bac0e6820b077e010c09e85ff0fc2080c0d69525042a2bd4a818e3900ce3e8409c86f72c961ae210ad521000106b608581ad1199084eb8f8ade841707d40e680ed027a00341098815119e0f9435888cd0416000435d949300e2372cb3b8173040a23ac94286f71b4a380c0af86b8842700040fa80ed001a05d408594610417082c37486bf2bbd082e00080ed001a07d4175813d040606b20fac00d027a03b40e681f50e36057600085ff0fc21a2436992e501ae18f434e81ef077e0574277929523461c3415d975683eb0004006813d0bfe1f8434494e101da0734b2e8851040e49940fa831711620adc93d929d0105081e3f08dd301ad076e00085ff0fc21a24369815d25ca035c38680fd0d3a088c85b81cf062e0adc16641cd800203b409e85ff001a1f84bb2810d02620bac02181cd2a42549457a8a5b0622019c2c08089063a04d417d8173119a20546dc88b1098e214431593a4826b3e843868134839b0004076800d027a04c41759765021651840b981ad919e056c0d6908307ea2bcc578823f0c122e5c4fe886b0506097a0d6cadb15be2b842a88ae682e71ba435f8f6e82630434344804304921c6c09841718d1217fc3f080d7045e5604acb92ef0e86439c71b41638d1217fc8bb81910e9606b434941318d1217fc3f086d302ba035c3869580821b000411483b51ab103b6000800d027a073447688f700de17fc3f0817310e65484a92804300ce2bd40868815119a1aec8cd86f701da1afc20c40ed80021f84a90952500ce06c447688f700de07fc7cb90b700220c4c076410d80021f84a90952500ce46d4b7281b111ee043402e8f7910a207cc1a9813102e2058c7d04173801a04f40e688f700de23b4236810b2e92233c35d815b07ca07f402181db07ea08040b981ff0d86283c6da816284031f8485b805d1caa161c189831900ce00442d8963883ff23dc0d7870d2129076e0018adf15c22a5c57391dd257a076c77241fd8002268c6df942c80df000403780850b09073609e800d039a07c65148000839b23dc596806f0216233c1f280010fc20ecc6aa92d306b22c7c98281cc8393000454b8ae70f9e030a09ec001001a1f8409e81c92926482c57293952a4254940338af7028e30fc1f682e715a22e9441541ed90a259720e4c001027a15c400687e1241620549ca86f91b7254844c3854b2996055e4289604827b00340ab813d039207765728a8916422d4456841c982ae))))) (q (q (q (ReplayFast.packedGroup 6 0x51ec8738c148123025c00a846d001203340e9817b0d7e337c46682ad02222064a2581790122044a088cc810221074e0008015012e0024005800d02ea386406681d3119a233c0ad846d038a0fd4120810996364e340848ad71d7a1b1c43481851056283a0e9c0cd002a074a0e3c609055d03360008009002a002c00681751c32025c23683b301b2033446788cd07ca056c8f88359017a07440e283f504822c345548c0b151d07160018aeb15be269c42a8ddd29b903360008009002a025c2368825282220645868b1b15520334413943311a2244c1f2895123e25cec9ae80bd049903360bc88251c3211b45868b1b1552209ca198a13129a26b4b9d80cd26b905e640c826681b300040bd8cdf07ca47c405e91c504ce2dd46404091961a024458d4031802a002404b8031102a2b945838b390fa6241443f8b151a56113c4d9403181b2005401840d98002002400a800b001a05d470c857302f244842c4801f119e2b9459c890510fe34ac63f40978e36000406c8009002a002c00696db1c3218740e281c7102a2334467815b012e429c2d8820a812f000400a800900160034b6d8e19038e205446688cf02b60f9406c86d30c3a18f434181f50ef24eb404b83f507be3f0c10b409780122bac56e8a9714fa025c57041f58f0a1eec0e8858907be0fd41528add152e3b3c53e41c780020364369800b001a002400a96db1c32071430e931703ee071c0fa95b9119a233c27a815b277a082e033829907be3f0c10582178472343c10b423b96a200f210bc217007908e654a8a7b15ae0b3c564420b9a1e2baa0fbc0010c8a19043bd8bbe83eb0004006800b01b2071498b80152db6071cadc84f5277a074ea25941116d600f442a8216838f0004369808303a628545ff90fd06a60d542be93e917b5036606c8015047103660008009002a002c006820b119e0f940e380d90ef208ea06cc001038e0054004800b001a082c46688cf07ca1aec122800103ea16c4276877d01b107d600096db03ea191470b8cb90105071e00080150012002c006820b119a233c1f286bb038e07dc122c1f304774eb401841f783a619140fb8e168417000440a81c7041607ccadc84f528324ef4018420b83a607d401841f78002020c87e857d246d07d60008573076605e489086db184219143b58082838f00042b996db0f023b6498b81f3010604e40bc86df01761904347866124d1048e58087d9153901ae40a8122802b1c6c00a405d87f62c4200ac0010016002400687db038e34c400a88cd119e1aec1f2806b11ee067c02e868d03fe352c42481b10e8a1d2c37b88a5203501760ee87db0e1232e402e81f70d7204e4424419f849607d2035c00b00120034572806b15a247cca188b6a80d7000458388cf07ca1f6c0ee83b323e246bc54480bd03a2302c5514015838e0034004800b0fb620543bf942f03ee2b9410588d107ee0054568806b05ce112c787832d0ffa250c017401580021f6c10a83b3002a067a105c8150fb61dfca1781f70d76232c0cf8ad108962dac196943c833f00043ed877f285e34c4105819f23e2057c35c957d0e3a086e0cd8b1e833f00043ed877f236a3354275849710e2067c85b420b80020ecc65592e10bad07de3ed877f042a23dc6a5870d035e04d4b44806683bb00043ed961e838f0034004800b0e3606b60008937236a1f6c10a806701b604bcb6d81c70dbe191432084ed02721a3c05d8cab0cc23c8208dc9ff27122a5453d8ac915a62b3426592bd090e075408d40238d8a008a095c9ff0c8218f405e84c71d622c24552824d1515002e0858009001657ac5c588cd02b604ac0d694d910aa241430e86271bba221c34b8fc28257042c00588cd03ba073400581dd001257ac0958b8b08da00841fa810b119a056c00681f7012608ec025c001047a012c5b588e9041610d4975404b800657ac0858f93178255dca27804a83ef000400686490e1200f410583b303ee1fdc6aa8213a5a600041d98383182a19b422f8eaa84173414b0b41f780024bac21a8c050489077638d861d00160024af58b8b08da00841fa810b119a0f7c2c4820b01f3021c000400b8012002c07c81ad8216233c0d683ed15de2be491e8af0835b2b9c3a783ea83530e3c1ff837281f31c6c005810b0012233cba480f929b6187420f40f983ba0fb4076caef0f9a2be2005c21308da042c004800d035a27fc0058021119e0fdc1fa80ed01f21afc36180691622101c50740f98426002407681ad13fe11b4010810b119e0fd41fb800d00161aec10d81f501f208fc0fb89a7109606a20fac00107665d04a12870d0e1645e2076c00108da06b4006821300160bac0fa80ed008d07d60068009035a11b44ff80210c92002c35d821b0496042c4678009007a07d45648ad309ae4e2202ec8f71972592c2fe85a70e8e06bc02e424b80021c2447b83b32e821d1c0d790b7048a175cba3857b2355091697c8dda8437042c4678b35160e1d3c67a83f084271c6c0d6820b801227fc085861d08da233c01083e503da07de08588cd03ea107cb6a41f58216107c01e8ad28353283c6da81a883db00044ff83b3275a47c40e880bd18662c245528c0b151500860859749119e056c573874f26de00820d6c0010012011400683b90fc60c6c036934704fa08140e88009035a07748f98f5283bb2b743e68ae6835b) (ReplayFast.packedGroup 6 0x9d202dc001147e04ec02d805f04b25d22037c0012a762c7a02fc0010d0a021c2fd84ef0975016e000813b0fda28fc7bb819d1cb219b408080110b6e17d402d88510c922cdc59a8f352a1a379c474405b80020c6c45885df0b0e169c2bf8b0528ee51ea01fc009007b2a241d88aa2805f5cd4562402180022ba4236808d15d211b457387b9004100ae3408056802b00040ba80850175003601585048013002400a8541001a01ba00fc001003e1414950803c803f000437c803f25f210d4474885107560f3a006c009002a1504006859510fd003600f8009002a1504017800d00021be4494803f80020ecc60a916f01c608143968d111039007e00480150a820d0c00f403180020ed41148c53261e011417080fe805f00240a5800d00be00c4006802f001200fc02d83d8807f0004083828b007d00c600480150a8200c4037c5bb10fd017e2b7805716a214142918ca280630004006802f0fba002400a85410c8e1d4447386f710fe10d42ca83cf182a45bc1d9822f235e5bfc0fd80b9041900be00f8009002a052c01785470c1600c201fc5050be600f64998c30806313fc2a086a30eca21fc1e688be805f003400f8009002a01fc2a0401f8012017c00ac71b0012003400a801f029600c42b785bb193e0cb40ee81ad09ca151c61f8b6b226a465c8f98f0f1246288c104894916f200bc40288be806300040068015003e00243ed814b0df200f42ad80311b8a21443d59605040a01540e8881c806300043ed8215126e019c06d86df0c8a13b4018822f025e334c95996e8807b1f6c10a81ad079e3e840cf401f801a0054004814b003e156c2ca803d186214149478c56807b00240a5800d002a007c2ad803d0ade0cb42ca8e1c807b1f6c10a952500ce296c1e781351b8a130c0ab401f80120054006871b06420f3a00ac009029613fc00a855b0b2a007c28a87cd007e151c33d87fb0012052c27f803f0a8e01bc2b7832d2b9a00f2037c00d0012052c00a855b0b2a13fc00f85150f9a00fc2a3867b190e371403785050d9a38b469a837a80df000442885150c92015c022806d09ca1f8c1da872725d6314c03a8b1303324ba2036c03b259241ec7da403f8012005400f83cf0e3600240a584ff0a2a1a8c02b81030012015c340855b02961f346e2886b0b2a30fc643887d001a032c2828e2d144600fc272803b14c2345c3269559045622fa01fd63b0001007e00480150b2a052c006801f079e30c428287b1147a2d9200fc009002a165427f814b001a00fc2a3801f040617cc3668111040614142ad8e2d09fe04342c786a32e420dea01fc009002a00341e7813103b6057200ac00909fe052c00680150a8e01bc01f860b00da0446af8856e80db13fc28a87cd0da219ec30593990dc61edc368851509fe21f402b8045018201b42728e01135626b470281e714260aac796403f89fe151c28a867b0f9a1b441e781110ade00f43a7803e822300041d9819f0d761b543b38633236a3752037c009002a13fc0a5800d00de0f3c08885bb005323b401441118a8e5d94596850505021392037c54709fe0f3c10186a30a0a17cc3668d3d065a0ccc425856f047e2cb42c786cf149e3d5c51140158012052c0068015022201bc61883cf0a0a1f5c05684230add044600084350b7636841d9916f182a08bc0718a1d017a1cb2037c009002a052c006801f00ae01bc081c23b0add01be00080570da623dc28a83b3015a4c248fc84e5143a02f4396824d01c606847cb8b1e803f00241e74015801200341e7800b91ee01ba004c01f001600240bd86bf002a45d2004c009003e002c00a810329b22334467815b20165a9442a887f120a1f4c33d92e31bba061c695909f038e3b72081c01f001600548ba88252822232c805943328ba10ec23a8ba5053611da005c71b0016002400f800d002a044c09c8111119e05e446788cd02b60034004800b002a21f43af819b210640345778a9914fe2bc43ec803b0d8e284c490896f135a256470081030c421d7412e419b82b61f6c43e8adb15ba2b7c54b8a7d07fe1b1c3ec80531362380426386290f0a09340e88473221505e600087db042a1be40ba8dcb03f2524c424942f176a015409a90b72da61ac4b6782052ced04e600a920a822700040058009003e00343ed8d31042a005440a81751b7250bc0848113292600046dc81750fb623a4428926924aa29a48d4823282271f6c10a8fa11ef236e4714870d026a1ae403384eb104504461ba8092821315c4b4691ce8177000437c81751b9618642d8804500ce45b41618da4803f1c6c00f4091800219bc9728d6c803f007c048861d002a00248ba94d9119e056c42a96a50fa6221c6ee8fc2803f024400f8001001a002c0488015001220540ba91750d76232ca0890a102e64d74407823f0e0620644128afd1552209c31b8f4e812f1ddc00040918002003400580090fb6085449b806701b61b7c32284ed006207cc0978dcd1ef100c609c80bb2c961ae4abe96870336562a00ac015012e024440a88cd039a024440a88cd119e00c41218110806304440488815119e0fd4466815b0062025c00a81088223024440a8097002a11b40048aeb15ba233c3e98ce302b60712066c0010fbe587a018c001102a00c404b8015001a002c1d990a71fa63e8446783e523e20d640af91830ef2186432391d70d72)) (q (ReplayFast.packedGroup 6 0x52401087531cc607b2023c001015a011c3b4808b10e214ac3878fcb1a16084a01fc01b261200fa023c7e326460c6c3c8402189ca0ec402b401b8012006c01092b680731d340264023a56e0022010c01b00121adc00d80090046006c00483890072008404e80470f72026403c404780120e2404c8e650012011c1d78adb15f22bcc5788a5d047e0242023ce6514fa2a1453f8a8b1506297402340919fba446a023cfdd1c5a446a010c00907120264004801b013a02a4004801b0042027401c80b50176024402340bb801202e41d78a7d24922a0a05ccaf10cfe29fa05ac00300120274324823d017202d41a780bb075e27246468a7d15061d3426b944f190e10ec1f68bbd17ce034c76e818107a902ee0018adb15f22bc43a68bc5289e2974a198be722363fc45238007037623ac0c08b76816b1a1c05a40b98cde02d69da90308073000400d800922ba027401c80a98f7201e654583af15f100e600080090036008404e83890072457403c827901230ebc06e8ada80f3000400483890072457411e86d300f2017c048834e813b2a341d78afa812321f40048091075e323453e8a85047e04b2048c00100120e240618af880bf0004344833b25ca08840f5805f0d3901e6000866f2542024419d869d01fa088402fc31704e900e600086831da24b9407e8359085e0c5c13a8221044a2cba011c55b075e015a010d2b5003700040048389003614f402b83b1073a13942b78a3f09fe1ee401185150d0200840008a3f0a7a145401c854706363454102827503a2197201cc0ad0a0a39fc00080870dc231c4056831b11ee0cfc05a8729007244dc008857b0d724edc05c4039820a279c92d947b0b461ae2011c001003614f400480570762139451f84ff0e9a1ee41ce856f0636052c1c4802111ee0cfc2c289a3102a214401185470cfe00e428286cd070a1d3403c8703172a017a03cc74d0caa143c286805f917e1db440583350666269201ccf7719fd008e054800080430f3c00dc00900463b4c02f80230072002400d92a100420bec03c83b1153e1becb5c40218002008c00d81a7001200841c481490186039a00dc0090046010c02f803900420e240b6801b1cca011c1d88aa7154a135454b401b80025d04344801b24ca1b8420d9747275e47c4ba681ef0c765904041401b800223dc8bb80d700363ad457191b5277a47c203cc093067a289a02fc02300123b4c00080230072008400483892e8206ac02f81a7013a01e405d884922424f0436a88511836509205dc0012e8223dc3f9810b01750276004814901ce052430e875326fa5d241f888ce80bf00240118389004200e40b6809d1cca01e402f80e7954a0ec45454079800206ac47b8313063201e47d08067212a07fc24a80110af61ae40af835a80bf000c945809d11ee00241c4810b119a233c0ad83e500be128cb7186c7086a23a49be81c9292a20d445f955907620cd407a409d80021b4c34480d70c7a190427793bc80f31c2c6c84023800228fc18d802111ee00241c4810b004617fc3f680ba80d32a341ce8ad4804b00048da9379285a511c17786fc804700040108a3f02160024011831b007223dc1c495d7119e0f94a16897b035e511c628827503a24df43b79392804700e40108025000228fc0858079000228fc08588f718e2021c3448589051e233c011806907ca0fd4507897b086a3982012c021007200040048389147e042cba088f701ce009446688cf0d760f94a1280f112f5009647b89a30b0a214404e872f0049027600088f71cc625ecba6870b013902ee46783e5017503c6385974c81cf000451f810b0c3a021c2c488cd119e0f7c1fa82a915d2367c5734039801200e4769803900421c6c00080ad02fe042c07387f30e1206acba088f700120e2446688cf0d760f943a380bb06260c64244806f00ce45bc2bd81e3046902ee45a8c090945017e69783f0807300040108009071228fc02f80390176032c078931f027a011c1ce84cf15aa12fc56940f191ee268c2c2885111ce23a437b8435004a41c2065cacb073a2a0a05dc001063623dc34192e501fa03c413a944718a206bc5d880868073000402f8a3f00421c2405d803902160004010804528ea28fc18d88f700120e2446688cf0d760f943a3897b035e10d4a2388e918a209d40e8937d1cae4e146a6955e807323dc01c40bb8e1223dc34186d3096241c46358c750c79027600081ab063602d404e857b0d72057c90d80b9a3e211fc60a409d800246d4a71806680bf000401080ad147e042c02f8079919a264c3628adf162e12fc58c405f800202b451f810b11ee039c46783e512f64df421a88e91cd24e1467a955e8043016c010805f013a01e40798d6d031d01e659a807915c90276000802106c6017c51f823d166e2cd45728b210e9a1ee430886fb117e23ac7e49559066a113c226816680bf017c01f408d94ba446a02fc001004200241c48a3f166e2cd45728b210f72297411f911b28662c5400080870db609ac00080870db60c6c3f684ef0c8a18f402f835520c609d42aa8221010601fe2be84c480bf000404386db09de1914895857d1eee131428c8b1f2e9a4d3400840218042016e004803595a20e745444021807e00040108a3f013a000451f800900b6575c7bb806f063611b41c48e59006a1a4433286670a4a28e407f837d03d6) (q (ReplayFast.packedGroup 6 0x5aeba3800081ab03540004083810600020b3d217000105769728000814b000c0524157a62e00020a5cd31000105161758000810b0214000413d82ea000209dc7ff000104e6b308000826b4b4c0004131985a0002096c0031e7104960018ee4822749bc000411198f20002082c16f0001040e4e2800081ff314c00040f7a5d6000207ad183000103c60018d2481d3434c00040e7a38e000206fc2dd000103768e8800081b7000c19b40d9800624ba069ced5000103465f98000819f372c00040cb98f60002063cc150001030e1d980008177036c00040b586a20002056c00303c902ae1af800081530d6c00040a1882a000204dc417000102562068000812707ec000409183de0002046c1f30001022e0fc8000810f07ac00040818772000203fc3b5000101d65808b1110c64ec45b6406f80120f0c0504069adea2bc202dc001238e38949294059953a1f1458c405395461f1459b404f89162b32026c039158d012e54e87cf162d00fe57b8ad10882485201cc0030e9e23340ad800907863ac49b7883500a6285c77289a912d611046478c970b1a4464679403380061b1c467815b218e5b8c61984d709a218a407b82a915921e2c45f4031962e46741f8402f80120f0c22c8a9a80472314004401b8d2a2c62004c00900461adc0008023003600241c492b7005e07e4a7495050df205ac04e842f057600c402295ab1f1a09ca018c0010012008c95b9643005f00040048023256e006c017822925d6314c0f4954519620664018925b0a5a1eca017c6eb075e1cca011c01b0012008c017803300422dd483f88191c9a090467140378f7e4b7201aca9d07622a0a019c00914fa0ec454b402f951e0ec4554402580021b84344810720be17e457180d717fe3ad40f984992759008e236801b001208f40128023006601e4065802f2422033424680351052366c3e48533119e1b2436383f5214a3a745098889111e26b442f85e6806b000c90880cb00f257ac24688291b36233c36486c7218e135c03a81448067000401180250036002430e8b3300f2123401792111052366c46783f707ea2dd451b8589010d008e000802500361be401181e907b60004012801b00460bac0f486f925d608f4027843511d25d245c58bc10d92012a011c001004a4bac22f809b26161be4011801b00120e2431a920524b61724a3d835b0b7e0f940e888cf0ce1009611e846d003600240198035004a00fcad580c700d2032c836802f28664b9c9088859019e45cc4748a131d3a275c446402f805e0022012c033003600940044035800200cc011823d003600241c48069004a2fa412d8f05006a52b46488b6b0e7e06540924035800207e41ae80db0d0602ac7354033800208f400d8363006a00dc019853d0296150428281952c861452019c001006e00cc01a9505236a0f940ec858900360784a564037800200cc01a9505083a53a40fc8023003600241c480811eee4c64a3b8d7d184a423410785012b560364354853c8067000401a9505236a10741f280230036096c27a803303ae1a0c40a88cf043100d6011801b100e1ccc01a86170cfe00dc3578609009a14f401c84fe809b3f745a5884b047e26cc5a1808d167d00de30b8363047a3ddc037808b0b6e33fc026853d09fe145439e88090cba1c8c9738037030e2432026c6170b6e283487b8b8b0d8e31fa01ac0010012006c0118b4b07123b5404380650dc21a743f780451626308434180350002006c5a5808700461b8400483891daa019434e87ef008a2c4c61086830d5e1874782937d0b924e4c5068b8b1cee0fc201ac53d0e7a1f4434d402380b60004011801b25d610d443f8b38804700240118034807f00043f5961e804b188c1ce87328047006c11e8363004a56ac0118f0501a100ce27a86ad03ad008e00080232a0a46d4a7481f9004a006c2b9800907123ddc037808b276e00cc34881931afa10d4608403380de1c6c36d857b1cb21ae2012c0012c86008e02c801b8066008c01980091da6000401f8033003600243f1831b009a23dc03c8095008a51d445a88b7216e009404285b3035e1a345c24075873a2b22026c03300b500fe01980091da6000400d800907121f8c0ee831b007e23dc476804528ea01d413e88b5116e309485b8587150e5bf201fc009006601e400d81dd071200fc3f1804d008a042c9a3807500fe1a4406580930022599404840938a5619944c98e5881231a4475392070cd2396429492e90dc6065cb8b407f81260004042831b03ba1f8c0438063012200443d3923909d21c6c03f40938002021418d81dd0fc6021c04887a70cda1c6c72c40918002018cb6788b10106254c2d585570c89018e43885f111610136019801b26e2000400480cb0a4601e40ee804d0622018c0cc818d18f60f94a9c404d809a481a03cc56f073a015a026c5230216013403189930e29018e85b8eb6809b042c4c98712807f000411191088067006c0048389006658f435b40338002006c0048389007e23dcba08047009a00cc3ed821503e2018c03388492a0222b4a128871043642da019c04d003600241c4803f008e4c248fc80430042039c019809100f204f41d88a5d01d22a72048c0df033d00ce00082010116117c58f97470066138c28e89ae80f3024c09e84cf067a2c445808b17085229741b9404d8036002401f93090016) (ReplayFast.packedGroup 6 0xce00180070a8e182c43e80570cfe13fc197833117b2229c28286c111da3d545098fab0a2900ae00180070a8e23dc3518009012a13fc0fe81950a2a20546704027801202542368007004e00c447b802b0186115c06f816b032e02a4032946901d100ae23680030a7a009c2f58031000e13fc0c485e3040a020418d827503a21dcc5e188150b09009e00184ff0a7a1d34003854700120f0c2a088090e7a1c8c3cb81870b8a390c53288f11915001e0118003000e0d0c2a040078006015c003855b0046009c3c484ff00120f0c4a2802b09ca00cc28286110df619e4618916b1b6639d47788bdf13fa578c21a86ed01c602bc48a84b7070e036c4cf8513040a0754299881c8067000c011800700ae156c013802b09ca00c44a2887d0d0600cc2b786ed26e2325c6478c3f0a2a21ac37b86810cca140453040338c6a1a0c00493711da206a485b801124ca08c4230830c80571f8c00b8c3111d214143eb83cf10a25b3c2168dd3033d005e21a80f70dd9001e01180270006015c03184e50042005c2b78031001614540158007007623dc00480950d06049c31a8011027e068408e824d01c602f4333830b21fd00c600183ce802f00240448016804f008c00185eb11ce1bdc37d85050fae35c43e0400797b21412001c0270006001cba480230d7e00d458b81d31635001e001823d2e92001c0de86bf2339001e0f28003028a009c5c59749009e001c04287f9021608f40189749021600cc29986c71716056c95b8077009a012401c4085801203fc07b812908c6496ca3d8b8b07ca044203bc43d1715001e11e8003004e046c02797490ff2001c37486bf1bd1001e0f28003028a5d240138b8b0216001c10180330061013e004800303ca05140ee40038c3a008c027800300ee005c07d4077809e008c085802700120f0c4668b8b0d8a06ca00bc009012a030c0b6845718ba3e1442e4003809e008c085861d004e079400483c300ee11b40448ed3119a2e2c35d86c50d86049414c80030d0618d48fd863d02ba0dac3fb923100ce50840cc80112af2005a001caa3166a000c59c4077809e008c085802703ca00241e18575119a2e2c35d86c50d8602141ff80770d0605cc31e815d03221564113407780ee2ce2044c09501be030c0b6845718ba0d1c7c283e3002e0e62027c0230216009c0f2804f011218540f2810b009e0224011802700120f0c23680f90b12233cba480b30d8a049442a8ddc8113002403f80ff01ee04a4231925b0106398c054404f847a009c0f280090236022401380230216233436286bb171618740f287892972013c37b83ff1bbe01dc0b98b3881130254040818101f205bc054808309d214a4262928324be15e42d2836b10f2066425080890d06067208dc1e5001201fc07f80f724260d1c21a80110a5632ba07dc02703ca1e2405981e31da6000c07d8a94809f4adc57c8ac7038e2bf2013c11b0216009c467974902b6008c36181ef0dd100e608588cf2e92056c36383ff141e013c2208c3f00722a2c05b882a800f056c0858b3518661d3c154936f141e04b44d0800703762032013c10b023600241e18027119a233c0ad802303671b0c0f780859532021457c41a98d06057431a80091da240048718011036614a475590d108c2067c9f88e36804f042c08d81e50fc6008c0d481e9008a009c4679749037e1b1436181ef14fe2b1c5ec8af2804f1f8c341944d02ba067c07e82231ba6334c0138277184a499444d889d0e8107a600488cd0d76035c467808704460f94055946501761a720d4c0230216046c46797490d8a06a457b411b83ca00241e1846d023605140859749119e056c0f4802301d61b0c58b8085153907a60f28145001207762368261025703ac46240478186011a08dc009012a11b40f283c30216018c0ee800b0256233c0f697490d76056c01186c3024a0aa408d80bd0c8a131c9c4877503d1046e08592a1119e00241e1974902b61b0c09282a91da630cc08d81e9874a2a2a095c1e5001623dc031810b0012025434181270c6a0044466813f0d76068409541dd83ca018c085846d00120f0c467974902b623143618aa3166a0216212812480c7002404a87e3030203e409d831b010a018c0ca836b11ee07742e541e58046042c0f281e9119a233c0f8c6c30d8a07be1ff844683cb008c236937d021600241e188cf2e921b0c36281e483d700241e1888083d32be49be810b00120f0c46688cf106a4dbc0f3c15b024906f60859749037a5b42075c6bf01d623320f2c125106a0a7c59e93852ab903ae30586bf00120f0c468862b055a166c07541bd8d8a1b0c3b78835025a06f40dd8409117d078e5458b2317b22b4a0f0c13b00e5017e932805e83bb392c06541d98e02114c47541d790ea18ba0e9c003153907364638b24829b231c58c4037806e053203bc94500ed000e001823681f7000c07d41c98006102a0e3c00305b10506001814080031be400041c5986e000200bc017000106d687e8000835f541400041ada2da00020d5cda50001067e4a98000833b06d4000419b8aa600020cccc210001065e4bd800080e701cc000419599660002028c0510001064e8b7800082430484000418da5e600020c0cc27000105860b0800082ff4484000417ba3e20002097c12f000105e651d800082eb5b94000416f98fa00020b6d3ad0001)))) (q (q (ReplayFast.packedGroup 6 0xce35b92b7011606bc06e83e509ea397a00ac00f000600240238ed30d6e052401e400f801e00cc01180a300922bc2007c0330046000c00781070082005404f80a3a21e01d204fc009078629fc54c8aef013e2bf2020c7db042a24dc0338147020e0024023804100eb0e3c1b982e713d1010600480e700ce02ec05581d114fe2a64577951315ee0814932815d0f5e558460786448067008c2368041014601d4240800907863934671885502b600ca03ac0751635031e00480950186037c0bd80f5049e3172051c041001e002400180cd012a11b401180970fb603ac10a8b150146004c65c8cab022a0dac0a585cb104604dc4248d4a81471f6c10a8009012a030c22b817b01ea057c2e5409f89023934671818303cd0106001800f020e187400480cd08da008c04b83c3013e006405180b90082120410e8e4d19c621545428a9f1606056c6ee81408173002404a863500da1a0c1b580650126160c0559237010651941168167184a1362051c0230006003c04b80cd15a22a8c5838b391512076401d81831c9a4554a9b81528033033404a80c308ae037c0bd816d009e3174958808d259e51ec14884a107c6062c00c409f8012033404a87db126e085403380df017602ac04485cd03be1df488a4089812a1f6c10a893700ce02ec09780df019a05dc65c8bf102c204dc09c408590a20814488407780121f6c0238937042a0efc0738067017602a2019cddd0249004e5888a8317b22b2a007c00900263c4c00790eb0069003e0198013000600241e190f700fa11b40688023004e003c03b8cdf1326001c41280f0801f000c0048013006643dc03e80d10046157423683c30d0601b40ae829900ca003c3fa8157102a233446786c50d86049203ed423118e49ca03ac4fd01d500ce0098033006a002478283ee806b07345934033802600d4001861d00fa43dc78280c5006601d203ec009012a034406180df02f603d429a40358026000c03b90f7006a10d40374077829a2c6a01ac01321ee3c1406280751e261bdc01a8c4e80eb2d0c726846f25c500d61b180090d0a1a0c01a88c480df0024236809501a2030c06f817b018e064c0aa81eb009e05fc18a92c1011a04840e2857313e100ce7dc8bbd0eaa2f34436844500e900ae66f806f2389004e009802b006501d650f8a2305ce233446786c71b0500ce0048033118901be1f280bd035500ce35f8cdf13260ab40248bbd006619fc830859b088d00ce0198a8c8093187405c80ea802700ac00180090026012458c8af11622395c9d8804d00ea323468a8bfb1f922c547168e7726ce1f9c0bc82050a0217fc48a8043153a15944d48a0b09ce347c051827f011a073a024c0130056000c0048047009201bc00490eb297d01be592886316fd01260048003008e004c0158363004601f46cc92a1009201bc887894500662a9c5928b0b1f720d9401d80768067218c019407d8926219203bc07b1246287c4b1893b1e3e01dc6fa80a505ce11cc467407788de11c4468811f02b20292037ca8d150a4e4454040138056000c0048013009a011c1df804f0c7201b6341815d0629013e032809301b901360348e68809300241e181b715f5011e04587e901c2421442480398176040a009c02b0012004c58c8af11cae2314887803280270d8c01580030012027c46280391b321a0c0094039808600ac00180e5006b01bc8878493166e00ce64683e6802705740098849062a1b84049810323b606d2015c003001211b4068802b004e19fc09540318d7e182c66f833d119a4184621802f8b3603c2015c0030012034423681eb005e231401581df1b3200241e1817d04ae1bec592402b8012000c23680d103d600bc462802b029203cc0c7402f88da000c00480d103d6010c08b8031004603943e3802e8063045c236800901a2009c021809500fa05b4061817b154603940e880bd181600ba015c00901a211b433781eb004e1a047e6802e804f00241e188851519001e305867f07ad000e00184ff00120f0c013855b1f72001c2a086710ea217443b2956d120a57e40154007800613fc003854700ae34d433f887d008e13942128031141e0324019860b006900c643e8049006200e400180270ab6001c2a38fb909fe36d450f88e711d21c0c1e886ed0a0a5d9428a403390fa011c021800309ca00c401c86a3000e151c02b80270ab60ebc33f84ff1f7a0694064803b0232145407187e1040617fc28286cd006645249cc82f3048e10d437684c70ede26bc40a9573070d0126001804709ca00c401c80070a8e015c013855b075e19fc4a284451c5a23a4475850500da080c28a40478072000c013855b000e151c02b8fb909fe34d435183af0cfe00241e1823d002e30fc475873b008e287c4b68a0f034a11e2023c1a3030a50140e440398006009c2ad80070a8e015c7dc84ff1a6a1a8c33f8009078614f43e085eb1a2a21b46d78bcd1a362f4c0c38967007210948378b8305a22de406487bd17521a5c31640398006001c013855b0d4614f44368fb91b5e2f340c3807b12c61f045e989751a3634542f59027060a133201ac6c10c5900ce0d2914708f5009e00184ff00120f0c01385410ce217443b2956d120a21fc169829d005706ec4c040278006009c003854709fe002401880230c1600ac2728ef11a6a1094019856f008e030c62e91f90269) (ReplayFast.packedGroup 6 0x1409e80cf0b62040c05e809701a2000440a823d118a4714131807100490086004808b000a04f406785b10206041c02281ac80370034001801b001e359a00dc00d000657ac00d80230042009c3fc87c90165009e00280030f6a1a1429193ca8037000caf580050f6a002404a813b030202040b780f901a6078434e80830ae614748bd85a10af209a4840400d801a001400187b5011627bc004813d1076040c0b2804702be041404d8815042a006c99e80550b96231487387a913ba098a00dc009001a0344002813d102a0004045883b0206000c3da89ef019e011c11e84e701aa5b14012899300450036006801b0046042cba488cf03e21ba2012d2b7000a1e245418af1162201a45658fb91c5a2f24b368c3f00f60cbcb83401b801200340078260801b5d24011800d00061b14361801b01da042c0f788ce8043001400187b5037d006e35d800d000a000c3da800926e2043401f86890bfe035c10394e1010e088c43884fb28ca058c4488a030072019a006c063000b00140018009001a14f43df87c50f861504272851501a205e42f586ed11d100360028003001a006c010803716a6008c66f83e5035e01f487b402180360034001802100b238ec01186bf11a2100403a402180360034002802300423274012860b0d7e009c31680bd2d0206aa013c0030f6a053c00240258006344c58c40218046001404580030f6a00940558785017a131c01080270c1618c2013c005001205e400d800d0099008600280090116009405581790042008c00680030f6a1aec35f8e571cee2c4434380271c1a087c6128250804f001404580030f6a00943c284e709e202ac06a8b88804b000c3da80090142026c04740218c72006e0068003000a002406881a7006e006c01181151cca016435f860b08da0f0c316802701924184468801d805e233200dc005000600240688052801b0014001800d2b5627ec01b400d800a000c00480470019004605d81c0801b069c6cc8052800b000c00680050036003e004810b21b5003600184ff0f7214f2002c005000600240068edb001e50743dc8a8d003a2b52007c00d0006575c9458b4b001201fc089805f108d003600280032bae4a2c5a587b500121a14006800f0bfe0574595869d01fa0194089810301060a340e7821f1ffa0994008856b0c765082007c00305925072006c68500061ed4004807f068e044c02f9213002215c42fa93290bba22b43568502800b0024001928b1696575c04080d30276060434e80f90bf61ed4039808316560014003c1df1189001600481810276025422b80cb1eee392c14883e28007003c01080050a82000c376887e8007003c02b800d0a8e19fc010856f000a15048aa8003001203442728023254e001c0ec8a1f14461d44482881b2be6221c6a48a12800b003c00680210ade000c00287db004a156c3768c8f11d21bdc428802302d20f3c019cb652d9e49545da820503a2022c40e40258fb608542b780570012025406884e500462f6428283cf195632e447688f706d62ed428a814b03a2172c7678823026e0bcc85b8849115d0086002800f00ae00342a380030012000406384e50ab6007c2a0971106021d4443f8905219257e469d89d71426001c462401f80ae151c33f8009118a0f3c05380158fb608540008fcb2eca118c08083470e22052c1c38cc71046466405a85ca800b003c002856f0a7a005468d855a802b003c0028003001203442f14005801e14f4001800d018e156c2a38057191a0d8c00483c30bd61d5468a8bfb179a21b4222807b122a24b44b1899f0046182c73b8bcf038603648138005018202bc79d8510801b003c001800d002a007c03b86ed10fe150200fc00f002a01e42b78003001a041c28a809700ae002406884e5007600642a09155016e1d4448295f31e7a424450f8923141e270c1e7801f01de141405c8706803f145402b84e5007604740a8872c803b2f6446240198012034404a81070fb624dc10a8067011202ec2e680ab0efa190c32286e50d1d00560078003001a041c28a80570ebe002400088c509ca008401d80150ab63ee46508955003215043a887312bf2358c0dc80ac80330054007800d000600040108097001223142ad8fb9194224d4083851500ae139401d861d0fb624dc10a80e700ce051c05d80a501560f3c0e8806d04aa14142388c30802b003c006800300122314083801e801b003c29e800d0032150400a86ed17e9005600680190aea003c2a0853d000600240118015004a0184004806d0d0601940508093015600743fa86b50f75007603680a1012602ac3418ed1009e01947fe858327a2007425c402580fe044c03680608033008c00780570a7a000c2f58755002a366428a86811cfe14143cb834111cd005600783ce801b003c001800901a2178c001800f002a00240688023079e010c29e861d08ae037c037817f0a0a00340128e7f0a290056007800300120344272853d002a15bc108867c802b003c0018149079d003e001800f0712005400c818d1da6031c35b4019802a003c0018019013a00cc001838901321ada019c0c5118e0ebc5474019871203d4004809501a202a476980df23ae51ec0cd4015801e0e240018009002a008c019818d1da6006435b4033801e0e2400180090066003c01180150c3a000c00480d11da6115c03788410069)) (q (ReplayFast.packedGroup 4 0x4c0078011001a001400380970056008a009c00f00220014003809700120f0c23680310045004600580010246000a007c00f00061ed40038005042a5494033800901ce003400083bf026205d2007c0030f6a001c00282152a4a019c0a3800d08da008c00788ed00160bec0028007012e00241e180130d7e18ac00e8cde801f002c0028007012e098c12c881505822c52006c007000a002c04b8009018e23140068015001e233440a8db9098e418402e400f80161b1403a86e8801b0034003800b018e002400088c500061ed410a8263102a0422006c007000a002c00488c500061ed410a952514b60c44073806708c604cc2e5808d19d201440e58e37020a152c2a6881525de098a005c0070002001400187b50012041c70c89370022039c054800b00320efa005c009000a001c0018001020e386449b80e70f6a004405488c501860102003c0010006001c007804a800f000400189ff2b7e010c00287b50012001c00683bf00161a242ff839129c213bc07380dd015202ec04180910d390036000810b000627fcadf8043000a002c3448249198205c2005c00100060e9c59a40078002000c4ff95bf000a002404a800b02864dc40034001801a001400187b50012006c045813d019e16c4081802100022ed430c91d68003006c01080090116) (q (ReplayFast.packedGroup 3 0xc2c784ff002e1f3428a800b0052002c0008007000a000c2c784ff0f9a1454086856f002e156c02b87b503b6080c0a285050d9a03bc4748085021d002e00083ce800f000400280030f6a002404a800701a2085427287d90a2a041ca9280c700ce0f3c47b81b1027e002c188837706d602c409983e3112a0b94929400b800e000c3da8005042a000400480d109ca1f6428a952500ce02540218107018e0f3c2ff8af502ea23dc0d8813f1ef23dc40468dc9090604dc02d40078002002400280950006163c27f87cd0a2a07f41e74001800a000c3da8007012e000401186bf00d62332000c00d001600040168002801b) (ReplayFast.packedGroup 2 0x480030f6a001400080070a8218fc3ea809709ca02fc04580cf004216c408184c70a8e02f40eb40078002001c2ad800500061ed40058023001a0f3c00f856f0dda05a464788e90dee2144019400d800200140018009020e011c28a87d909c9002e0008007000a))))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok2438095 : (runProg 6 (evenMask 217) (s2438095,get4 s2438095 0) p2438095).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit123444.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H3_R1_H4_R1_H4_R1_H4_R1_H2_R1_H2_R1_H1_R1_H3_R1_H2_R1_H1_R1.H3 := by
  intro z inj adj a b c d e len hb hc hd sh he
  have ord : Good z := ⟨inj,adj⟩
  have witness := physicalSet len ord sh hb hc hd he
  have cut := (bridgeSet z a b c d e len ord sh hb hc hd he).2
  have m := witness.model cut
  let f := assign z
  dsimp only
  have Z1 := (m.pinC 0 0 (by decide))
  have Z2 := (m.pinC 0 1 (by decide))
  have Z10 := (m.upC 0 0 [2, 16] (by decide))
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
  have Z188 := (m.lowC 3 1 [2, 1, 7, 11, 19] (by decide))
  have Z189 := (m.lowC 3 1 [2, 1, 7, 11, 35] (by decide))
  have Z247 := (m.pinC 5 0 (by decide))
  have Z248 := (m.pinC 5 1 (by decide))
  have Z255 := (m.upC 5 0 [7, 13] (by decide))
  have Z256 := (m.upC 5 0 [7, 21] (by decide))
  have Z257 := (m.upC 5 0 [7, 37] (by decide))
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
  have Z292 := (m.upC 6 0 [2, 14] (by decide))
  have Z293 := (m.upC 6 0 [2, 22] (by decide))
  have Z294 := (m.upC 6 0 [2, 38] (by decide))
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
  have Z376 := (m.upC 8 0 [9, 0, 24] (by decide))
  have Z377 := (m.upC 8 0 [9, 0, 40] (by decide))
  have Z379 := (m.upC 8 0 [10, 12, 0] (by decide))
  have Z382 := (m.upC 8 0 [10, 0, 24] (by decide))
  have Z383 := (m.upC 8 0 [10, 0, 40] (by decide))
  have Z391 := (m.lowC 8 0 [9, 10, 12, 24, 40] (by decide))
  have Z396 := (m.upC 8 1 [9, 10, 0] (by decide))
  have Z399 := (m.upC 8 1 [9, 12, 0] (by decide))
  have Z405 := (m.upC 8 1 [10, 12, 0] (by decide))
  have Z417 := (m.lowC 8 1 [9, 10, 12, 24, 40] (by decide))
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
  have Z446 := (m.lowC 9 0 [8, 13, 1, 25, 41] (by decide))
  have Z453 := (m.upC 9 1 [8, 13, 25] (by decide))
  have Z454 := (m.upC 9 1 [8, 13, 41] (by decide))
  have Z457 := (m.upC 9 1 [8, 25, 41] (by decide))
  have Z466 := (m.upC 9 1 [13, 25, 41] (by decide))
  have Z468 := (m.lowC 9 1 [8, 11, 13, 1, 25] (by decide))
  have Z469 := (m.lowC 9 1 [8, 11, 13, 1, 41] (by decide))
  have Z473 := (m.lowC 9 1 [11, 13, 1, 25, 41] (by decide))
  have Z474 := (m.sepC 10 (by decide))
  have Z475 := (m.upC 10 0 [11, 8, 14] (by decide))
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
  have Z512 := (m.upC 10 1 [8, 14, 26] (by decide))
  have Z513 := (m.upC 10 1 [8, 14, 42] (by decide))
  have Z516 := (m.upC 10 1 [8, 26, 42] (by decide))
  have Z519 := (m.upC 10 1 [14, 26, 42] (by decide))
  have Z521 := (m.lowC 10 1 [11, 8, 14, 2, 26] (by decide))
  have Z522 := (m.lowC 10 1 [11, 8, 14, 2, 42] (by decide))
  have Z524 := (m.lowC 10 1 [11, 8, 2, 26, 42] (by decide))
  have Z525 := (m.lowC 10 1 [11, 14, 2, 26, 42] (by decide))
  have Z528 := (m.upC 11 0 [10, 9, 15] (by decide))
  have Z529 := (m.upC 11 0 [10, 9, 3] (by decide))
  have Z530 := (m.upC 11 0 [10, 9, 27] (by decide))
  have Z532 := (m.upC 11 0 [10, 15, 3] (by decide))
  have Z538 := (m.upC 11 0 [9, 15, 3] (by decide))
  have Z548 := (m.lowC 11 0 [10, 9, 15, 3, 27] (by decide))
  have Z549 := (m.lowC 11 0 [10, 9, 15, 3, 43] (by decide))
  have Z550 := (m.lowC 11 0 [10, 9, 15, 27, 43] (by decide))
  have Z551 := (m.lowC 11 0 [10, 9, 3, 27, 43] (by decide))
  have Z552 := (m.lowC 11 0 [10, 15, 3, 27, 43] (by decide))
  have Z553 := (m.lowC 11 0 [9, 15, 3, 27, 43] (by decide))
  have Z580 := (m.sepC 12 (by decide))
  have Z590 := (m.upC 12 0 [13, 28, 44] (by decide))
  have Z596 := (m.upC 12 0 [14, 28, 44] (by decide))
  have Z599 := (m.upC 12 0 [8, 28, 44] (by decide))
  have Z601 := (m.lowC 12 0 [13, 14, 8, 4, 28] (by decide))
  have Z602 := (m.lowC 12 0 [13, 14, 8, 4, 44] (by decide))
  have Z604 := (m.lowC 12 0 [13, 14, 4, 28, 44] (by decide))
  have Z605 := (m.lowC 12 0 [13, 8, 4, 28, 44] (by decide))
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
  have Z751 := (m.upC 15 0 [13, 11, 31] (by decide))
  have Z761 := (m.lowC 15 0 [14, 13, 11, 7, 47] (by decide))
  have Z763 := (m.lowC 15 0 [14, 13, 7, 31, 47] (by decide))
  have Z768 := (m.upC 15 1 [14, 13, 31] (by decide))
  have Z769 := (m.upC 15 1 [14, 13, 47] (by decide))
  have Z775 := (m.upC 15 1 [14, 31, 47] (by decide))
  have Z781 := (m.upC 15 1 [13, 31, 47] (by decide))
  have Z786 := (m.lowC 15 1 [14, 13, 11, 7, 31] (by decide))
  have Z787 := (m.lowC 15 1 [14, 13, 11, 7, 47] (by decide))
  have Z792 := (m.sepC 16 (by decide))
  have Z795 := (m.upC 16 0 [17, 18, 0] (by decide))
  have Z798 := (m.upC 16 0 [17, 20, 0] (by decide))
  have Z800 := (m.upC 16 0 [17, 24, 0] (by decide))
  have Z802 := (m.upC 16 0 [17, 0, 48] (by decide))
  have Z804 := (m.upC 16 0 [18, 20, 0] (by decide))
  have Z806 := (m.upC 16 0 [18, 24, 0] (by decide))
  have Z808 := (m.upC 16 0 [18, 0, 48] (by decide))
  have Z814 := (m.lowC 16 0 [17, 18, 20, 24, 48] (by decide))
  have Z821 := (m.upC 16 1 [17, 18, 0] (by decide))
  have Z824 := (m.upC 16 1 [17, 20, 0] (by decide))
  have Z830 := (m.upC 16 1 [18, 20, 0] (by decide))
  have Z840 := (m.lowC 16 1 [17, 18, 20, 24, 48] (by decide))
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
  have Z870 := (m.lowC 17 0 [16, 21, 25, 1, 49] (by decide))
  have Z871 := (m.lowC 17 0 [19, 21, 25, 1, 49] (by decide))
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
  have Z892 := (m.lowC 17 1 [16, 19, 21, 25, 1] (by decide))
  have Z894 := (m.lowC 17 1 [16, 19, 21, 1, 49] (by decide))
  have Z896 := (m.lowC 17 1 [16, 21, 25, 1, 49] (by decide))
  have Z897 := (m.lowC 17 1 [19, 21, 25, 1, 49] (by decide))
  have Z898 := (m.sepC 18 (by decide))
  have Z899 := (m.upC 18 0 [19, 16, 22] (by decide))
  have Z900 := (m.upC 18 0 [19, 16, 26] (by decide))
  have Z902 := (m.upC 18 0 [19, 16, 50] (by decide))
  have Z903 := (m.upC 18 0 [19, 22, 26] (by decide))
  have Z905 := (m.upC 18 0 [19, 22, 50] (by decide))
  have Z907 := (m.upC 18 0 [19, 26, 50] (by decide))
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
  have Z954 := (m.upC 19 0 [18, 17, 3] (by decide))
  have Z957 := (m.upC 19 0 [18, 23, 3] (by decide))
  have Z958 := (m.upC 19 0 [18, 23, 51] (by decide))
  have Z963 := (m.upC 19 0 [17, 23, 3] (by decide))
  have Z970 := (m.upC 19 0 [23, 3, 51] (by decide))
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
  have Z989 := (m.upC 19 1 [17, 23, 3] (by decide))
  have Z990 := (m.upC 19 1 [17, 23, 51] (by decide))
  have Z992 := (m.upC 19 1 [17, 27, 51] (by decide))
  have Z995 := (m.upC 19 1 [23, 27, 51] (by decide))
  have Z996 := (m.upC 19 1 [23, 3, 51] (by decide))
  have Z998 := (m.lowC 19 1 [18, 17, 23, 27, 3] (by decide))
  have Z999 := (m.lowC 19 1 [18, 17, 23, 27, 51] (by decide))
  have Z1000 := (m.lowC 19 1 [18, 17, 23, 3, 51] (by decide))
  have Z1001 := (m.lowC 19 1 [18, 17, 27, 3, 51] (by decide))
  have Z1002 := (m.lowC 19 1 [18, 23, 27, 3, 51] (by decide))
  have Z1003 := (m.lowC 19 1 [17, 23, 27, 3, 51] (by decide))
  have Z1004 := (m.sepC 20 (by decide))
  have Z1013 := (m.upC 20 0 [21, 28, 52] (by decide))
  have Z1019 := (m.upC 20 0 [22, 28, 52] (by decide))
  have Z1022 := (m.upC 20 0 [16, 28, 52] (by decide))
  have Z1025 := (m.lowC 20 0 [21, 22, 16, 28, 4] (by decide))
  have Z1031 := (m.upC 20 1 [21, 22, 16] (by decide))
  have Z1032 := (m.upC 20 1 [21, 22, 28] (by decide))
  have Z1035 := (m.upC 20 1 [21, 16, 28] (by decide))
  have Z1041 := (m.upC 20 1 [22, 16, 28] (by decide))
  have Z1053 := (m.lowC 20 1 [21, 22, 16, 4, 52] (by decide))
  have Z1054 := (m.lowC 20 1 [21, 22, 28, 4, 52] (by decide))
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
  have Z1187 := (m.lowC 23 0 [22, 21, 31, 7, 55] (by decide))
  have Z1189 := (m.lowC 23 0 [21, 19, 31, 7, 55] (by decide))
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
  have Z1213 := (m.lowC 23 1 [22, 21, 31, 7, 55] (by decide))
  have Z1214 := (m.lowC 23 1 [22, 19, 31, 7, 55] (by decide))
  have Z1220 := (m.upC 24 0 [25, 26, 56] (by decide))
  have Z1223 := (m.upC 24 0 [25, 28, 56] (by decide))
  have Z1225 := (m.upC 24 0 [25, 16, 56] (by decide))
  have Z1226 := (m.upC 24 0 [25, 8, 56] (by decide))
  have Z1229 := (m.upC 24 0 [26, 28, 56] (by decide))
  have Z1231 := (m.upC 24 0 [26, 16, 56] (by decide))
  have Z1232 := (m.upC 24 0 [26, 8, 56] (by decide))
  have Z1234 := (m.upC 24 0 [28, 16, 56] (by decide))
  have Z1235 := (m.upC 24 0 [28, 8, 56] (by decide))
  have Z1237 := (m.lowC 24 0 [25, 26, 28, 16, 8] (by decide))
  have Z1269 := (m.sepC 25 (by decide))
  have Z1274 := (m.upC 25 0 [24, 29, 17] (by decide))
  have Z1275 := (m.upC 25 0 [24, 29, 9] (by decide))
  have Z1277 := (m.upC 25 0 [24, 17, 9] (by decide))
  have Z1280 := (m.upC 25 0 [27, 29, 17] (by decide))
  have Z1286 := (m.upC 25 0 [29, 17, 9] (by decide))
  have Z1291 := (m.lowC 25 0 [24, 27, 29, 17, 57] (by decide))
  have Z1292 := (m.lowC 25 0 [24, 27, 29, 9, 57] (by decide))
  have Z1293 := (m.lowC 25 0 [24, 27, 17, 9, 57] (by decide))
  have Z1294 := (m.lowC 25 0 [24, 29, 17, 9, 57] (by decide))
  have Z1295 := (m.lowC 25 0 [27, 29, 17, 9, 57] (by decide))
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
  have Z1333 := (m.upC 26 0 [24, 30, 18] (by decide))
  have Z1334 := (m.upC 26 0 [24, 30, 10] (by decide))
  have Z1336 := (m.upC 26 0 [24, 18, 10] (by decide))
  have Z1339 := (m.upC 26 0 [30, 18, 10] (by decide))
  have Z1344 := (m.lowC 26 0 [27, 24, 30, 18, 58] (by decide))
  have Z1345 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1346 := (m.lowC 26 0 [27, 24, 18, 10, 58] (by decide))
  have Z1347 := (m.lowC 26 0 [27, 30, 18, 10, 58] (by decide))
  have Z1348 := (m.lowC 26 0 [24, 30, 18, 10, 58] (by decide))
  have Z1353 := (m.upC 26 1 [27, 30, 18] (by decide))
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
  have Z1377 := (m.upC 27 0 [26, 25, 19] (by decide))
  have Z1378 := (m.upC 27 0 [26, 25, 11] (by decide))
  have Z1379 := (m.upC 27 0 [26, 25, 59] (by decide))
  have Z1380 := (m.upC 27 0 [26, 31, 19] (by decide))
  have Z1381 := (m.upC 27 0 [26, 31, 11] (by decide))
  have Z1382 := (m.upC 27 0 [26, 31, 59] (by decide))
  have Z1383 := (m.upC 27 0 [26, 19, 11] (by decide))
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
  have Z1406 := (m.upC 27 1 [26, 31, 19] (by decide))
  have Z1412 := (m.upC 27 1 [25, 31, 19] (by decide))
  have Z1424 := (m.lowC 27 1 [26, 25, 31, 11, 59] (by decide))
  have Z1425 := (m.lowC 27 1 [26, 25, 19, 11, 59] (by decide))
  have Z1426 := (m.lowC 27 1 [26, 31, 19, 11, 59] (by decide))
  have Z1427 := (m.lowC 27 1 [25, 31, 19, 11, 59] (by decide))
  have Z1428 := (m.sepC 28 (by decide))
  have Z1429 := (m.upC 28 0 [29, 30, 24] (by decide))
  have Z1430 := (m.upC 28 0 [29, 30, 20] (by decide))
  have Z1431 := (m.upC 28 0 [29, 30, 12] (by decide))
  have Z1433 := (m.upC 28 0 [29, 24, 20] (by decide))
  have Z1439 := (m.upC 28 0 [30, 24, 20] (by decide))
  have Z1440 := (m.upC 28 0 [30, 24, 12] (by decide))
  have Z1445 := (m.upC 28 0 [24, 20, 12] (by decide))
  have Z1450 := (m.lowC 28 0 [29, 30, 24, 20, 60] (by decide))
  have Z1451 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
  have Z1452 := (m.lowC 28 0 [29, 30, 20, 12, 60] (by decide))
  have Z1453 := (m.lowC 28 0 [29, 24, 20, 12, 60] (by decide))
  have Z1454 := (m.lowC 28 0 [30, 24, 20, 12, 60] (by decide))
  have Z1458 := (m.upC 28 1 [29, 30, 60] (by decide))
  have Z1469 := (m.upC 28 1 [30, 20, 60] (by decide))
  have Z1470 := (m.upC 28 1 [30, 12, 60] (by decide))
  have Z1475 := (m.lowC 28 1 [29, 30, 24, 20, 12] (by decide))
  have Z1481 := (m.sepC 29 (by decide))
  have Z1482 := (m.upC 29 0 [28, 31, 25] (by decide))
  have Z1483 := (m.upC 29 0 [28, 31, 21] (by decide))
  have Z1484 := (m.upC 29 0 [28, 31, 13] (by decide))
  have Z1485 := (m.upC 29 0 [28, 31, 61] (by decide))
  have Z1486 := (m.upC 29 0 [28, 25, 21] (by decide))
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
  have Z1502 := (m.lowC 29 0 [28, 31, 25, 21, 13] (by decide))
  have Z1505 := (m.lowC 29 0 [28, 31, 21, 13, 61] (by decide))
  have Z1506 := (m.lowC 29 0 [28, 25, 21, 13, 61] (by decide))
  have Z1508 := (m.upC 29 1 [28, 31, 25] (by decide))
  have Z1509 := (m.upC 29 1 [28, 31, 21] (by decide))
  have Z1510 := (m.upC 29 1 [28, 31, 13] (by decide))
  have Z1511 := (m.upC 29 1 [28, 31, 61] (by decide))
  have Z1512 := (m.upC 29 1 [28, 25, 21] (by decide))
  have Z1513 := (m.upC 29 1 [28, 25, 13] (by decide))
  have Z1514 := (m.upC 29 1 [28, 25, 61] (by decide))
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
  have Z1537 := (m.upC 30 0 [31, 28, 14] (by decide))
  have Z1538 := (m.upC 30 0 [31, 28, 62] (by decide))
  have Z1539 := (m.upC 30 0 [31, 26, 22] (by decide))
  have Z1540 := (m.upC 30 0 [31, 26, 14] (by decide))
  have Z1541 := (m.upC 30 0 [31, 26, 62] (by decide))
  have Z1543 := (m.upC 30 0 [31, 22, 62] (by decide))
  have Z1544 := (m.upC 30 0 [31, 14, 62] (by decide))
  have Z1545 := (m.upC 30 0 [28, 26, 22] (by decide))
  have Z1546 := (m.upC 30 0 [28, 26, 14] (by decide))
  have Z1547 := (m.upC 30 0 [28, 26, 62] (by decide))
  have Z1549 := (m.upC 30 0 [28, 22, 62] (by decide))
  have Z1550 := (m.upC 30 0 [28, 14, 62] (by decide))
  have Z1552 := (m.upC 30 0 [26, 22, 62] (by decide))
  have Z1553 := (m.upC 30 0 [26, 14, 62] (by decide))
  have Z1555 := (m.lowC 30 0 [31, 28, 26, 22, 14] (by decide))
  have Z1561 := (m.upC 30 1 [31, 28, 26] (by decide))
  have Z1562 := (m.upC 30 1 [31, 28, 22] (by decide))
  have Z1563 := (m.upC 30 1 [31, 28, 14] (by decide))
  have Z1565 := (m.upC 30 1 [31, 26, 22] (by decide))
  have Z1566 := (m.upC 30 1 [31, 26, 14] (by decide))
  have Z1571 := (m.upC 30 1 [28, 26, 22] (by decide))
  have Z1572 := (m.upC 30 1 [28, 26, 14] (by decide))
  have Z1582 := (m.lowC 30 1 [31, 28, 26, 22, 62] (by decide))
  have Z1583 := (m.lowC 30 1 [31, 28, 26, 14, 62] (by decide))
  have Z1584 := (m.lowC 30 1 [31, 28, 22, 14, 62] (by decide))
  have Z1586 := (m.lowC 30 1 [28, 26, 22, 14, 62] (by decide))
  have Z1587 := (m.sepC 31 (by decide))
  have Z1589 := (m.upC 31 0 [30, 29, 23] (by decide))
  have Z1595 := (m.upC 31 0 [30, 23, 15] (by decide))
  have Z1601 := (m.upC 31 0 [29, 23, 15] (by decide))
  have Z1609 := (m.lowC 31 0 [30, 29, 27, 23, 63] (by decide))
  have Z1610 := (m.lowC 31 0 [30, 29, 27, 15, 63] (by decide))
  have Z1612 := (m.lowC 31 0 [30, 27, 23, 15, 63] (by decide))
  have Z1613 := (m.lowC 31 0 [29, 27, 23, 15, 63] (by decide))
  have Z1614 := (m.upC 31 1 [30, 29, 27] (by decide))
  have Z1616 := (m.upC 31 1 [30, 29, 15] (by decide))
  have Z1617 := (m.upC 31 1 [30, 29, 63] (by decide))
  have Z1618 := (m.upC 31 1 [30, 27, 23] (by decide))
  have Z1619 := (m.upC 31 1 [30, 27, 15] (by decide))
  have Z1620 := (m.upC 31 1 [30, 27, 63] (by decide))
  have Z1621 := (m.upC 31 1 [30, 23, 15] (by decide))
  have Z1622 := (m.upC 31 1 [30, 23, 63] (by decide))
  have Z1623 := (m.upC 31 1 [30, 15, 63] (by decide))
  have Z1624 := (m.upC 31 1 [29, 27, 23] (by decide))
  have Z1625 := (m.upC 31 1 [29, 27, 15] (by decide))
  have Z1626 := (m.upC 31 1 [29, 27, 63] (by decide))
  have Z1627 := (m.upC 31 1 [29, 23, 15] (by decide))
  have Z1628 := (m.upC 31 1 [29, 23, 63] (by decide))
  have Z1629 := (m.upC 31 1 [29, 15, 63] (by decide))
  have Z1630 := (m.upC 31 1 [27, 23, 15] (by decide))
  have Z1632 := (m.upC 31 1 [27, 15, 63] (by decide))
  have Z1633 := (m.upC 31 1 [23, 15, 63] (by decide))
  have Z1634 := (m.lowC 31 1 [30, 29, 27, 23, 15] (by decide))
  have Z1635 := (m.lowC 31 1 [30, 29, 27, 23, 63] (by decide))
  have Z1636 := (m.lowC 31 1 [30, 29, 27, 15, 63] (by decide))
  have Z1637 := (m.lowC 31 1 [30, 29, 23, 15, 63] (by decide))
  have Z1638 := (m.lowC 31 1 [30, 27, 23, 15, 63] (by decide))
  have Z1639 := (m.lowC 31 1 [29, 27, 23, 15, 63] (by decide))
  have Z1640 := (m.sepC 32 (by decide))
  have Z1644 := (m.upC 32 0 [33, 34, 0] (by decide))
  have Z1647 := (m.upC 32 0 [33, 36, 0] (by decide))
  have Z1649 := (m.upC 32 0 [33, 40, 0] (by decide))
  have Z1650 := (m.upC 32 0 [33, 48, 0] (by decide))
  have Z1653 := (m.upC 32 0 [34, 36, 0] (by decide))
  have Z1655 := (m.upC 32 0 [34, 40, 0] (by decide))
  have Z1656 := (m.upC 32 0 [34, 48, 0] (by decide))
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
  have Z1715 := (m.lowC 33 0 [32, 35, 37, 41, 1] (by decide))
  have Z1716 := (m.lowC 33 0 [32, 35, 37, 49, 1] (by decide))
  have Z1717 := (m.lowC 33 0 [32, 35, 41, 49, 1] (by decide))
  have Z1718 := (m.lowC 33 0 [32, 37, 41, 49, 1] (by decide))
  have Z1720 := (m.upC 33 1 [32, 35, 37] (by decide))
  have Z1721 := (m.upC 33 1 [32, 35, 41] (by decide))
  have Z1722 := (m.upC 33 1 [32, 35, 49] (by decide))
  have Z1724 := (m.upC 33 1 [32, 37, 41] (by decide))
  have Z1725 := (m.upC 33 1 [32, 37, 49] (by decide))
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
  have Z1760 := (m.upC 34 0 [32, 42, 50] (by decide))
  have Z1763 := (m.upC 34 0 [38, 42, 50] (by decide))
  have Z1768 := (m.lowC 34 0 [35, 32, 38, 42, 2] (by decide))
  have Z1769 := (m.lowC 34 0 [35, 32, 38, 50, 2] (by decide))
  have Z1771 := (m.lowC 34 0 [35, 38, 42, 50, 2] (by decide))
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
  have Z1798 := (m.lowC 34 1 [32, 38, 42, 50, 2] (by decide))
  have Z1799 := (m.sepC 35 (by decide))
  have Z1800 := (m.upC 35 0 [34, 33, 39] (by decide))
  have Z1803 := (m.upC 35 0 [34, 33, 3] (by decide))
  have Z1804 := (m.upC 35 0 [34, 39, 43] (by decide))
  have Z1806 := (m.upC 35 0 [34, 39, 3] (by decide))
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
  have Z1831 := (m.upC 35 1 [34, 39, 51] (by decide))
  have Z1832 := (m.upC 35 1 [34, 39, 3] (by decide))
  have Z1834 := (m.upC 35 1 [34, 43, 3] (by decide))
  have Z1836 := (m.upC 35 1 [33, 39, 43] (by decide))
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
  have Z1857 := (m.upC 36 0 [37, 32, 44] (by decide))
  have Z1860 := (m.upC 36 0 [37, 44, 52] (by decide))
  have Z1866 := (m.upC 36 0 [38, 44, 52] (by decide))
  have Z1869 := (m.upC 36 0 [32, 44, 52] (by decide))
  have Z1874 := (m.lowC 36 0 [37, 38, 32, 44, 4] (by decide))
  have Z1879 := (m.upC 36 1 [37, 38, 32] (by decide))
  have Z1880 := (m.upC 36 1 [37, 38, 44] (by decide))
  have Z1883 := (m.upC 36 1 [37, 32, 44] (by decide))
  have Z1889 := (m.upC 36 1 [38, 32, 44] (by decide))
  have Z1901 := (m.lowC 36 1 [37, 38, 32, 52, 4] (by decide))
  have Z1902 := (m.lowC 36 1 [37, 38, 44, 52, 4] (by decide))
  have Z1903 := (m.lowC 36 1 [37, 32, 44, 52, 4] (by decide))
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
  have Z2017 := (m.upC 39 0 [38, 35, 55] (by decide))
  have Z2023 := (m.upC 39 0 [37, 35, 55] (by decide))
  have Z2033 := (m.lowC 39 0 [38, 37, 35, 47, 7] (by decide))
  have Z2035 := (m.lowC 39 0 [38, 37, 47, 55, 7] (by decide))
  have Z2036 := (m.lowC 39 0 [38, 35, 47, 55, 7] (by decide))
  have Z2038 := (m.upC 39 1 [38, 37, 35] (by decide))
  have Z2039 := (m.upC 39 1 [38, 37, 47] (by decide))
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
  have Z2074 := (m.upC 40 0 [41, 56, 8] (by decide))
  have Z2076 := (m.upC 40 0 [42, 44, 56] (by decide))
  have Z2078 := (m.upC 40 0 [42, 32, 56] (by decide))
  have Z2080 := (m.upC 40 0 [42, 56, 8] (by decide))
  have Z2081 := (m.upC 40 0 [44, 32, 56] (by decide))
  have Z2083 := (m.upC 40 0 [44, 56, 8] (by decide))
  have Z2086 := (m.lowC 40 0 [41, 42, 44, 32, 8] (by decide))
  have Z2117 := (m.sepC 41 (by decide))
  have Z2119 := (m.upC 41 0 [40, 43, 33] (by decide))
  have Z2122 := (m.upC 41 0 [40, 45, 33] (by decide))
  have Z2124 := (m.upC 41 0 [40, 45, 9] (by decide))
  have Z2126 := (m.upC 41 0 [40, 33, 9] (by decide))
  have Z2128 := (m.upC 41 0 [43, 45, 33] (by decide))
  have Z2135 := (m.upC 41 0 [45, 33, 9] (by decide))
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
  have Z2175 := (m.upC 42 0 [43, 46, 34] (by decide))
  have Z2181 := (m.upC 42 0 [40, 46, 34] (by decide))
  have Z2183 := (m.upC 42 0 [40, 46, 10] (by decide))
  have Z2185 := (m.upC 42 0 [40, 34, 10] (by decide))
  have Z2188 := (m.upC 42 0 [46, 34, 10] (by decide))
  have Z2191 := (m.lowC 42 0 [43, 40, 46, 34, 58] (by decide))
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
  have Z2223 := (m.sepC 43 (by decide))
  have Z2225 := (m.upC 43 0 [42, 41, 35] (by decide))
  have Z2226 := (m.upC 43 0 [42, 41, 59] (by decide))
  have Z2227 := (m.upC 43 0 [42, 41, 11] (by decide))
  have Z2231 := (m.upC 43 0 [42, 35, 59] (by decide))
  have Z2233 := (m.upC 43 0 [42, 59, 11] (by decide))
  have Z2237 := (m.upC 43 0 [41, 35, 59] (by decide))
  have Z2238 := (m.upC 43 0 [41, 35, 11] (by decide))
  have Z2239 := (m.upC 43 0 [41, 59, 11] (by decide))
  have Z2243 := (m.upC 43 0 [35, 59, 11] (by decide))
  have Z2250 := (m.upC 43 1 [42, 41, 47] (by decide))
  have Z2251 := (m.upC 43 1 [42, 41, 35] (by decide))
  have Z2254 := (m.upC 43 1 [42, 47, 35] (by decide))
  have Z2260 := (m.upC 43 1 [41, 47, 35] (by decide))
  have Z2272 := (m.lowC 43 1 [42, 41, 47, 59, 11] (by decide))
  have Z2273 := (m.lowC 43 1 [42, 41, 35, 59, 11] (by decide))
  have Z2274 := (m.lowC 43 1 [42, 47, 35, 59, 11] (by decide))
  have Z2275 := (m.lowC 43 1 [41, 47, 35, 59, 11] (by decide))
  have Z2276 := (m.sepC 44 (by decide))
  have Z2277 := (m.upC 44 0 [45, 46, 40] (by decide))
  have Z2278 := (m.upC 44 0 [45, 46, 36] (by decide))
  have Z2280 := (m.upC 44 0 [45, 46, 12] (by decide))
  have Z2281 := (m.upC 44 0 [45, 40, 36] (by decide))
  have Z2283 := (m.upC 44 0 [45, 40, 12] (by decide))
  have Z2287 := (m.upC 44 0 [46, 40, 36] (by decide))
  have Z2289 := (m.upC 44 0 [46, 40, 12] (by decide))
  have Z2297 := (m.lowC 44 0 [45, 46, 40, 36, 60] (by decide))
  have Z2299 := (m.lowC 44 0 [45, 46, 40, 60, 12] (by decide))
  have Z2300 := (m.lowC 44 0 [45, 46, 36, 60, 12] (by decide))
  have Z2301 := (m.lowC 44 0 [45, 40, 36, 60, 12] (by decide))
  have Z2302 := (m.lowC 44 0 [46, 40, 36, 60, 12] (by decide))
  have Z2305 := (m.upC 44 1 [45, 46, 60] (by decide))
  have Z2310 := (m.upC 44 1 [45, 36, 60] (by decide))
  have Z2312 := (m.upC 44 1 [45, 60, 12] (by decide))
  have Z2316 := (m.upC 44 1 [46, 36, 60] (by decide))
  have Z2318 := (m.upC 44 1 [46, 60, 12] (by decide))
  have Z2322 := (m.upC 44 1 [36, 60, 12] (by decide))
  have Z2324 := (m.lowC 44 1 [45, 46, 40, 36, 12] (by decide))
  have Z2329 := (m.sepC 45 (by decide))
  have Z2334 := (m.upC 45 0 [44, 41, 37] (by decide))
  have Z2335 := (m.upC 45 0 [44, 41, 61] (by decide))
  have Z2336 := (m.upC 45 0 [44, 41, 13] (by decide))
  have Z2337 := (m.upC 45 0 [44, 37, 61] (by decide))
  have Z2339 := (m.upC 45 0 [44, 61, 13] (by decide))
  have Z2346 := (m.upC 45 0 [41, 37, 61] (by decide))
  have Z2348 := (m.upC 45 0 [41, 61, 13] (by decide))
  have Z2351 := (m.lowC 45 0 [44, 47, 41, 37, 13] (by decide))
  have Z2352 := (m.lowC 45 0 [44, 47, 41, 61, 13] (by decide))
  have Z2353 := (m.lowC 45 0 [44, 47, 37, 61, 13] (by decide))
  have Z2355 := (m.lowC 45 0 [47, 41, 37, 61, 13] (by decide))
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
  have Z2369 := (m.upC 45 1 [47, 37, 61] (by decide))
  have Z2371 := (m.upC 45 1 [47, 61, 13] (by decide))
  have Z2372 := (m.upC 45 1 [41, 37, 61] (by decide))
  have Z2374 := (m.upC 45 1 [41, 61, 13] (by decide))
  have Z2377 := (m.lowC 45 1 [44, 47, 41, 37, 13] (by decide))
  have Z2379 := (m.lowC 45 1 [44, 47, 37, 61, 13] (by decide))
  have Z2380 := (m.lowC 45 1 [44, 41, 37, 61, 13] (by decide))
  have Z2381 := (m.lowC 45 1 [47, 41, 37, 61, 13] (by decide))
  have Z2382 := (m.sepC 46 (by decide))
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
  have Z2429 := (m.lowC 46 1 [47, 44, 42, 38, 62] (by decide))
  have Z2431 := (m.lowC 46 1 [47, 44, 42, 62, 14] (by decide))
  have Z2432 := (m.lowC 46 1 [47, 44, 38, 62, 14] (by decide))
  have Z2433 := (m.lowC 46 1 [47, 42, 38, 62, 14] (by decide))
  have Z2434 := (m.lowC 46 1 [44, 42, 38, 62, 14] (by decide))
  have Z2463 := (m.upC 47 1 [46, 45, 39] (by decide))
  have Z2464 := (m.upC 47 1 [46, 45, 63] (by decide))
  have Z2465 := (m.upC 47 1 [46, 45, 15] (by decide))
  have Z2466 := (m.upC 47 1 [46, 43, 39] (by decide))
  have Z2468 := (m.upC 47 1 [46, 43, 15] (by decide))
  have Z2469 := (m.upC 47 1 [46, 39, 63] (by decide))
  have Z2470 := (m.upC 47 1 [46, 39, 15] (by decide))
  have Z2471 := (m.upC 47 1 [46, 63, 15] (by decide))
  have Z2472 := (m.upC 47 1 [45, 43, 39] (by decide))
  have Z2473 := (m.upC 47 1 [45, 43, 63] (by decide))
  have Z2474 := (m.upC 47 1 [45, 43, 15] (by decide))
  have Z2475 := (m.upC 47 1 [45, 39, 63] (by decide))
  have Z2476 := (m.upC 47 1 [45, 39, 15] (by decide))
  have Z2478 := (m.upC 47 1 [43, 39, 63] (by decide))
  have Z2479 := (m.upC 47 1 [43, 39, 15] (by decide))
  have Z2480 := (m.upC 47 1 [43, 63, 15] (by decide))
  have Z2482 := (m.lowC 47 1 [46, 45, 43, 39, 63] (by decide))
  have Z2483 := (m.lowC 47 1 [46, 45, 43, 39, 15] (by decide))
  have Z2484 := (m.lowC 47 1 [46, 45, 43, 63, 15] (by decide))
  have Z2485 := (m.lowC 47 1 [46, 45, 39, 63, 15] (by decide))
  have Z2486 := (m.lowC 47 1 [46, 43, 39, 63, 15] (by decide))
  have Z2487 := (m.lowC 47 1 [45, 43, 39, 63, 15] (by decide))
  have Z2490 := (m.upC 48 0 [49, 50, 56] (by decide))
  have Z2493 := (m.upC 48 0 [49, 52, 56] (by decide))
  have Z2496 := (m.upC 48 0 [49, 56, 32] (by decide))
  have Z2497 := (m.upC 48 0 [49, 56, 16] (by decide))
  have Z2499 := (m.upC 48 0 [50, 52, 56] (by decide))
  have Z2502 := (m.upC 48 0 [50, 56, 32] (by decide))
  have Z2503 := (m.upC 48 0 [50, 56, 16] (by decide))
  have Z2505 := (m.upC 48 0 [52, 56, 32] (by decide))
  have Z2506 := (m.upC 48 0 [52, 56, 16] (by decide))
  have Z2541 := (m.sepC 49 (by decide))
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
  have Z2580 := (m.upC 49 1 [51, 53, 17] (by decide))
  have Z2583 := (m.upC 49 1 [51, 33, 17] (by decide))
  have Z2586 := (m.upC 49 1 [53, 33, 17] (by decide))
  have Z2588 := (m.lowC 49 1 [48, 51, 53, 57, 33] (by decide))
  have Z2589 := (m.lowC 49 1 [48, 51, 53, 57, 17] (by decide))
  have Z2590 := (m.lowC 49 1 [48, 51, 53, 33, 17] (by decide))
  have Z2591 := (m.lowC 49 1 [48, 51, 57, 33, 17] (by decide))
  have Z2592 := (m.lowC 49 1 [48, 53, 57, 33, 17] (by decide))
  have Z2594 := (m.sepC 50 (by decide))
  have Z2598 := (m.upC 50 0 [51, 48, 18] (by decide))
  have Z2601 := (m.upC 50 0 [51, 54, 18] (by decide))
  have Z2606 := (m.upC 50 0 [48, 54, 34] (by decide))
  have Z2607 := (m.upC 50 0 [48, 54, 18] (by decide))
  have Z2610 := (m.upC 50 0 [48, 34, 18] (by decide))
  have Z2613 := (m.upC 50 0 [54, 34, 18] (by decide))
  have Z2615 := (m.lowC 50 0 [51, 48, 54, 58, 34] (by decide))
  have Z2616 := (m.lowC 50 0 [51, 48, 54, 58, 18] (by decide))
  have Z2618 := (m.lowC 50 0 [51, 48, 58, 34, 18] (by decide))
  have Z2619 := (m.lowC 50 0 [51, 54, 58, 34, 18] (by decide))
  have Z2620 := (m.lowC 50 0 [48, 54, 58, 34, 18] (by decide))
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
  have Z2651 := (m.upC 51 0 [50, 49, 19] (by decide))
  have Z2652 := (m.upC 51 0 [50, 55, 59] (by decide))
  have Z2654 := (m.upC 51 0 [50, 55, 19] (by decide))
  have Z2655 := (m.upC 51 0 [50, 59, 35] (by decide))
  have Z2656 := (m.upC 51 0 [50, 59, 19] (by decide))
  have Z2657 := (m.upC 51 0 [50, 35, 19] (by decide))
  have Z2658 := (m.upC 51 0 [49, 55, 59] (by decide))
  have Z2660 := (m.upC 51 0 [49, 55, 19] (by decide))
  have Z2661 := (m.upC 51 0 [49, 59, 35] (by decide))
  have Z2662 := (m.upC 51 0 [49, 59, 19] (by decide))
  have Z2663 := (m.upC 51 0 [49, 35, 19] (by decide))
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
  have Z2701 := (m.upC 52 0 [53, 54, 48] (by decide))
  have Z2703 := (m.upC 52 0 [53, 54, 36] (by decide))
  have Z2704 := (m.upC 52 0 [53, 54, 20] (by decide))
  have Z2706 := (m.upC 52 0 [53, 48, 36] (by decide))
  have Z2707 := (m.upC 52 0 [53, 48, 20] (by decide))
  have Z2712 := (m.upC 52 0 [54, 48, 36] (by decide))
  have Z2713 := (m.upC 52 0 [54, 48, 20] (by decide))
  have Z2716 := (m.upC 52 0 [54, 36, 20] (by decide))
  have Z2719 := (m.upC 52 0 [48, 36, 20] (by decide))
  have Z2721 := (m.lowC 52 0 [53, 54, 48, 60, 36] (by decide))
  have Z2722 := (m.lowC 52 0 [53, 54, 48, 60, 20] (by decide))
  have Z2724 := (m.lowC 52 0 [53, 54, 60, 36, 20] (by decide))
  have Z2725 := (m.lowC 52 0 [53, 48, 60, 36, 20] (by decide))
  have Z2726 := (m.lowC 52 0 [54, 48, 60, 36, 20] (by decide))
  have Z2753 := (m.sepC 53 (by decide))
  have Z2754 := (m.upC 53 0 [52, 55, 49] (by decide))
  have Z2755 := (m.upC 53 0 [52, 55, 61] (by decide))
  have Z2756 := (m.upC 53 0 [52, 55, 37] (by decide))
  have Z2757 := (m.upC 53 0 [52, 55, 21] (by decide))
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
  have Z2779 := (m.lowC 53 0 [55, 49, 61, 37, 21] (by decide))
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
  have Z2806 := (m.sepC 54 (by decide))
  have Z2807 := (m.upC 54 0 [55, 52, 50] (by decide))
  have Z2808 := (m.upC 54 0 [55, 52, 62] (by decide))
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
  have Z2838 := (m.upC 54 1 [55, 50, 38] (by decide))
  have Z2839 := (m.upC 54 1 [55, 50, 22] (by decide))
  have Z2853 := (m.lowC 54 1 [55, 52, 50, 62, 38] (by decide))
  have Z2854 := (m.lowC 54 1 [55, 52, 50, 62, 22] (by decide))
  have Z2856 := (m.lowC 54 1 [55, 52, 62, 38, 22] (by decide))
  have Z2858 := (m.lowC 54 1 [52, 50, 62, 38, 22] (by decide))
  have Z2859 := (m.sepC 55 (by decide))
  have Z2860 := (m.upC 55 0 [54, 53, 51] (by decide))
  have Z2862 := (m.upC 55 0 [54, 53, 39] (by decide))
  have Z2863 := (m.upC 55 0 [54, 53, 23] (by decide))
  have Z2875 := (m.upC 55 0 [53, 39, 23] (by decide))
  have Z2880 := (m.lowC 55 0 [54, 53, 51, 63, 39] (by decide))
  have Z2881 := (m.lowC 55 0 [54, 53, 51, 63, 23] (by decide))
  have Z2883 := (m.lowC 55 0 [54, 53, 63, 39, 23] (by decide))
  have Z2884 := (m.lowC 55 0 [54, 51, 63, 39, 23] (by decide))
  have Z2885 := (m.lowC 55 0 [53, 51, 63, 39, 23] (by decide))
  have Z2887 := (m.upC 55 1 [54, 53, 63] (by decide))
  have Z2888 := (m.upC 55 1 [54, 53, 39] (by decide))
  have Z2889 := (m.upC 55 1 [54, 53, 23] (by decide))
  have Z2890 := (m.upC 55 1 [54, 51, 63] (by decide))
  have Z2891 := (m.upC 55 1 [54, 51, 39] (by decide))
  have Z2894 := (m.upC 55 1 [54, 63, 23] (by decide))
  have Z2895 := (m.upC 55 1 [54, 39, 23] (by decide))
  have Z2896 := (m.upC 55 1 [53, 51, 63] (by decide))
  have Z2898 := (m.upC 55 1 [53, 51, 23] (by decide))
  have Z2899 := (m.upC 55 1 [53, 63, 39] (by decide))
  have Z2901 := (m.upC 55 1 [53, 39, 23] (by decide))
  have Z2902 := (m.upC 55 1 [51, 63, 39] (by decide))
  have Z2903 := (m.upC 55 1 [51, 63, 23] (by decide))
  have Z2904 := (m.upC 55 1 [51, 39, 23] (by decide))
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
  have Z2931 := (m.upC 56 1 [57, 60] (by decide))
  have Z2935 := (m.upC 56 1 [58, 60] (by decide))
  have Z2939 := (m.upC 56 1 [60, 48] (by decide))
  have Z2940 := (m.upC 56 1 [60, 40] (by decide))
  have Z2941 := (m.upC 56 1 [60, 24] (by decide))
  have Z3052 := (m.sepC 59 (by decide))
  have Z3105 := (m.sepC 60 (by decide))
  have Z3137 := (m.upC 60 1 [61, 56, 44] (by decide))
  have Z3138 := (m.upC 60 1 [61, 56, 28] (by decide))
  have Z3150 := (m.upC 60 1 [56, 44, 28] (by decide))
  have Z3155 := (m.lowC 60 1 [61, 62, 52, 44, 28] (by decide))
  have Z3158 := (m.sepC 61 (by decide))
  have Z3178 := (m.upC 61 0 [53, 45, 29] (by decide))
  have Z3179 := (m.lowC 61 0 [60, 63, 57, 53, 45] (by decide))
  have Z3180 := (m.lowC 61 0 [60, 63, 57, 53, 29] (by decide))
  have Z3181 := (m.lowC 61 0 [60, 63, 57, 45, 29] (by decide))
  have Z3183 := (m.lowC 61 0 [60, 57, 53, 45, 29] (by decide))
  have Z3184 := (m.lowC 61 0 [63, 57, 53, 45, 29] (by decide))
  have Z3186 := (m.upC 61 1 [60, 63, 53] (by decide))
  have Z3187 := (m.upC 61 1 [60, 63, 45] (by decide))
  have Z3188 := (m.upC 61 1 [60, 63, 29] (by decide))
  have Z3192 := (m.upC 61 1 [60, 53, 45] (by decide))
  have Z3193 := (m.upC 61 1 [60, 53, 29] (by decide))
  have Z3194 := (m.upC 61 1 [60, 45, 29] (by decide))
  have Z3210 := (m.lowC 61 1 [63, 57, 53, 45, 29] (by decide))
  have Z3211 := (m.sepC 62 (by decide))
  have Z3231 := (m.upC 62 0 [54, 46, 30] (by decide))
  have Z3232 := (m.lowC 62 0 [63, 60, 58, 54, 46] (by decide))
  have Z3233 := (m.lowC 62 0 [63, 60, 58, 54, 30] (by decide))
  have Z3234 := (m.lowC 62 0 [63, 60, 58, 46, 30] (by decide))
  have Z3236 := (m.lowC 62 0 [63, 58, 54, 46, 30] (by decide))
  have Z3237 := (m.lowC 62 0 [60, 58, 54, 46, 30] (by decide))
  have Z3304 := (m.upC 63 1 [61, 55, 47] (by decide))
  have Z3305 := (m.upC 63 1 [61, 55, 31] (by decide))
  have Z3306 := (m.upC 63 1 [61, 47, 31] (by decide))
  have Z3310 := (m.upC 63 1 [55, 47, 31] (by decide))
  have Z3311 := (m.lowC 63 1 [62, 61, 59, 55, 47] (by decide))
  have Z3312 := (m.lowC 63 1 [62, 61, 59, 55, 31] (by decide))
  have Z3313 := (m.lowC 63 1 [62, 61, 59, 47, 31] (by decide))
  have Z3315 := (m.lowC 63 1 [62, 59, 55, 47, 31] (by decide))
  have Z3317 := (m.bitC 0 0 (by decide))
  have Z3318 := (m.conC 0 (by decide))
  have Z3319 := (m.bitC 0 1 (by decide))
  have Z3320 := (m.conC 1 (by decide))
  have Z3321 := (m.bitC 0 2 (by decide))
  have Z3322 := (m.conC 2 (by decide))
  have Z3323 := (m.bitC 0 3 (by decide))
  have Z3325 := (m.bitC 0 4 (by decide))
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
  have Z3412 := (m.bitC 9 0 (by decide))
  have Z3413 := (m.bitC 9 1 (by decide))
  have Z3415 := (m.bitC 9 2 (by decide))
  have Z3417 := (m.bitC 9 3 (by decide))
  have Z3424 := (m.bitC 10 1 (by decide))
  have Z3425 := (m.bitC 10 2 (by decide))
  have Z3427 := (m.bitC 10 3 (by decide))
  have Z3437 := (m.bitC 11 4 (by decide))
  have Z3441 := (m.bitC 12 0 (by decide))
  have Z3443 := (m.bitC 12 1 (by decide))
  have Z3445 := (m.bitC 12 2 (by decide))
  have Z3446 := (m.bitC 12 3 (by decide))
  have Z3460 := (m.bitC 14 0 (by decide))
  have Z3469 := (m.bitC 15 0 (by decide))
  have Z3470 := (m.bitC 15 1 (by decide))
  have Z3471 := (m.bitC 15 2 (by decide))
  have Z3472 := (m.bitC 15 3 (by decide))
  have Z3475 := (m.bitC 15 5 (by decide))
  have Z3477 := (m.bitC 16 0 (by decide))
  have Z3488 := (m.bitC 17 0 (by decide))
  have Z3489 := (m.bitC 17 1 (by decide))
  have Z3491 := (m.bitC 17 2 (by decide))
  have Z3495 := (m.bitC 17 4 (by decide))
  have Z3498 := (m.bitC 18 0 (by decide))
  have Z3500 := (m.bitC 18 1 (by decide))
  have Z3501 := (m.bitC 18 2 (by decide))
  have Z3505 := (m.bitC 18 4 (by decide))
  have Z3512 := (m.bitC 19 3 (by decide))
  have Z3517 := (m.bitC 20 0 (by decide))
  have Z3519 := (m.bitC 20 1 (by decide))
  have Z3521 := (m.bitC 20 2 (by decide))
  have Z3524 := (m.bitC 20 4 (by decide))
  have Z3528 := (m.bitC 21 1 (by decide))
  have Z3545 := (m.bitC 23 0 (by decide))
  have Z3546 := (m.bitC 23 1 (by decide))
  have Z3547 := (m.bitC 23 2 (by decide))
  have Z3550 := (m.bitC 23 4 (by decide))
  have Z3555 := (m.bitC 24 1 (by decide))
  have Z3557 := (m.bitC 24 2 (by decide))
  have Z3560 := (m.bitC 24 4 (by decide))
  have Z3564 := (m.bitC 25 1 (by decide))
  have Z3572 := (m.bitC 26 0 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3598 := (m.bitC 29 0 (by decide))
  have Z3599 := (m.bitC 29 1 (by decide))
  have Z3602 := (m.bitC 29 3 (by decide))
  have Z3606 := (m.bitC 30 0 (by decide))
  have Z3608 := (m.bitC 30 1 (by decide))
  have Z3609 := (m.bitC 30 2 (by decide))
  have Z3610 := (m.bitC 30 3 (by decide))
  have Z3611 := (m.bitC 30 4 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3616 := (m.bitC 31 2 (by decide))
  have Z3621 := (m.bitC 32 0 (by decide))
  have Z3632 := (m.bitC 33 0 (by decide))
  have Z3633 := (m.bitC 33 1 (by decide))
  have Z3635 := (m.bitC 33 2 (by decide))
  have Z3637 := (m.bitC 33 3 (by decide))
  have Z3639 := (m.bitC 33 4 (by decide))
  have Z3641 := (m.bitC 33 5 (by decide))
  have Z3642 := (m.bitC 34 0 (by decide))
  have Z3644 := (m.bitC 34 1 (by decide))
  have Z3645 := (m.bitC 34 2 (by decide))
  have Z3651 := (m.bitC 34 5 (by decide))
  have Z3656 := (m.bitC 35 3 (by decide))
  have Z3661 := (m.bitC 36 0 (by decide))
  have Z3663 := (m.bitC 36 1 (by decide))
  have Z3665 := (m.bitC 36 2 (by decide))
  have Z3668 := (m.bitC 36 4 (by decide))
  have Z3670 := (m.bitC 36 5 (by decide))
  have Z3672 := (m.bitC 37 1 (by decide))
  have Z3689 := (m.bitC 39 0 (by decide))
  have Z3690 := (m.bitC 39 1 (by decide))
  have Z3691 := (m.bitC 39 2 (by decide))
  have Z3696 := (m.bitC 39 5 (by decide))
  have Z3706 := (m.bitC 40 5 (by decide))
  have Z3708 := (m.bitC 41 1 (by decide))
  have Z3716 := (m.bitC 42 0 (by decide))
  have Z3733 := (m.bitC 44 0 (by decide))
  have Z3742 := (m.bitC 45 0 (by decide))
  have Z3743 := (m.bitC 45 1 (by decide))
  have Z3746 := (m.bitC 45 3 (by decide))
  have Z3749 := (m.bitC 45 5 (by decide))
  have Z3750 := (m.bitC 46 0 (by decide))
  have Z3752 := (m.bitC 46 1 (by decide))
  have Z3753 := (m.bitC 46 2 (by decide))
  have Z3754 := (m.bitC 46 3 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3757 := (m.bitC 46 5 (by decide))
  have Z3776 := (m.bitC 49 1 (by decide))
  have Z3784 := (m.bitC 50 0 (by decide))
  have Z3801 := (m.bitC 52 0 (by decide))
  have Z3810 := (m.bitC 53 0 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3828 := (m.bitC 55 2 (by decide))
  have Z3833 := (m.bitC 56 0 (by decide))
  have Z3854 := (m.conC 2 (by decide))
  have Z3858 := (m.bitC 59 0 (by decide))
  have Z3859 := (m.bitC 59 1 (by decide))
  have Z3860 := (m.bitC 59 2 (by decide))
  have Z3861 := (m.conC 8 (by decide))
  have Z3862 := (m.bitC 59 3 (by decide))
  have Z3863 := (m.bitC 59 4 (by decide))
  have Z3866 := (m.conC 0 (by decide))
  have Z3868 := (m.conC 1 (by decide))
  have Z3875 := (m.conC 7 (by decide))
  have Z3876 := (m.bitC 61 2 (by decide))
  have Z3881 := (m.conC 6 (by decide))
  have Z3883 := (m.bitC 62 2 (by decide))
  have Z3893 := (m.unitC 4 0 (by decide))
  have Z3894 := (m.unitC 4 1 (by decide))
  have Z3897 := (m.pairC 1 1 2 0 (by decide))
  have Z3898 := (m.pairC 1 1 2 1 (by decide))
  have Z3901 := (m.pairC 1 1 7 0 (by decide))
  have Z3902 := (m.pairC 1 1 7 1 (by decide))
  have Z3904 := (m.pairC 1 1 11 0 (by decide))
  have Z3906 := (m.pairC 1 1 19 0 (by decide))
  have Z3908 := (m.pairC 1 1 25 0 (by decide))
  have Z3910 := (m.pairC 1 1 26 0 (by decide))
  have Z3912 := (m.pairC 1 1 28 0 (by decide))
  have Z3914 := (m.pairC 1 1 31 0 (by decide))
  have Z3916 := (m.pairC 1 1 35 0 (by decide))
  have Z3918 := (m.pairC 1 1 41 0 (by decide))
  have Z3920 := (m.pairC 1 1 42 0 (by decide))
  have Z3922 := (m.pairC 1 1 44 0 (by decide))
  have Z3924 := (m.pairC 1 1 47 0 (by decide))
  have Z3926 := (m.pairC 1 1 49 0 (by decide))
  have Z3928 := (m.pairC 1 1 50 0 (by decide))
  have Z3932 := (m.pairC 1 1 55 0 (by decide))
  have Z3936 := (m.pairC 1 1 61 0 (by decide))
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
  have Z3963 := (m.pairC 2 0 47 0 (by decide))
  have Z3964 := (m.pairC 2 1 47 0 (by decide))
  have Z3965 := (m.pairC 2 0 49 0 (by decide))
  have Z3966 := (m.pairC 2 1 49 0 (by decide))
  have Z3967 := (m.pairC 2 0 50 0 (by decide))
  have Z3968 := (m.pairC 2 1 50 0 (by decide))
  have Z3971 := (m.pairC 2 0 55 0 (by decide))
  have Z3972 := (m.pairC 2 1 55 0 (by decide))
  have Z3975 := (m.pairC 2 0 61 0 (by decide))
  have Z3976 := (m.pairC 2 1 61 0 (by decide))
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
  have Z4007 := (m.pairC 7 0 55 0 (by decide))
  have Z4008 := (m.pairC 7 1 55 0 (by decide))
  have Z4011 := (m.pairC 7 0 61 0 (by decide))
  have Z4012 := (m.pairC 7 1 61 0 (by decide))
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
  have Z4028 := (m.pairC 11 0 55 0 (by decide))
  have Z4030 := (m.pairC 11 0 61 0 (by decide))
  have Z4032 := (m.pairC 19 0 25 0 (by decide))
  have Z4033 := (m.pairC 19 0 26 0 (by decide))
  have Z4034 := (m.pairC 19 0 28 0 (by decide))
  have Z4035 := (m.pairC 19 0 31 0 (by decide))
  have Z4036 := (m.pairC 19 0 35 0 (by decide))
  have Z4037 := (m.pairC 19 0 41 0 (by decide))
  have Z4038 := (m.pairC 19 0 42 0 (by decide))
  have Z4039 := (m.pairC 19 0 44 0 (by decide))
  have Z4040 := (m.pairC 19 0 47 0 (by decide))
  have Z4041 := (m.pairC 19 0 49 0 (by decide))
  have Z4042 := (m.pairC 19 0 50 0 (by decide))
  have Z4044 := (m.pairC 19 0 55 0 (by decide))
  have Z4046 := (m.pairC 19 0 61 0 (by decide))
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
  have Z4059 := (m.pairC 25 0 55 0 (by decide))
  have Z4061 := (m.pairC 25 0 61 0 (by decide))
  have Z4063 := (m.pairC 26 0 28 0 (by decide))
  have Z4064 := (m.pairC 26 0 31 0 (by decide))
  have Z4065 := (m.pairC 26 0 35 0 (by decide))
  have Z4066 := (m.pairC 26 0 41 0 (by decide))
  have Z4067 := (m.pairC 26 0 42 0 (by decide))
  have Z4068 := (m.pairC 26 0 44 0 (by decide))
  have Z4069 := (m.pairC 26 0 47 0 (by decide))
  have Z4070 := (m.pairC 26 0 49 0 (by decide))
  have Z4071 := (m.pairC 26 0 50 0 (by decide))
  have Z4073 := (m.pairC 26 0 55 0 (by decide))
  have Z4075 := (m.pairC 26 0 61 0 (by decide))
  have Z4077 := (m.pairC 28 0 31 0 (by decide))
  have Z4078 := (m.pairC 28 0 35 0 (by decide))
  have Z4079 := (m.pairC 28 0 41 0 (by decide))
  have Z4080 := (m.pairC 28 0 42 0 (by decide))
  have Z4081 := (m.pairC 28 0 44 0 (by decide))
  have Z4082 := (m.pairC 28 0 47 0 (by decide))
  have Z4083 := (m.pairC 28 0 49 0 (by decide))
  have Z4084 := (m.pairC 28 0 50 0 (by decide))
  have Z4086 := (m.pairC 28 0 55 0 (by decide))
  have Z4088 := (m.pairC 28 0 61 0 (by decide))
  have Z4090 := (m.pairC 31 0 35 0 (by decide))
  have Z4091 := (m.pairC 31 0 41 0 (by decide))
  have Z4092 := (m.pairC 31 0 42 0 (by decide))
  have Z4093 := (m.pairC 31 0 44 0 (by decide))
  have Z4094 := (m.pairC 31 0 47 0 (by decide))
  have Z4095 := (m.pairC 31 0 49 0 (by decide))
  have Z4096 := (m.pairC 31 0 50 0 (by decide))
  have Z4098 := (m.pairC 31 0 55 0 (by decide))
  have Z4100 := (m.pairC 31 0 61 0 (by decide))
  have Z4102 := (m.pairC 35 0 41 0 (by decide))
  have Z4103 := (m.pairC 35 0 42 0 (by decide))
  have Z4104 := (m.pairC 35 0 44 0 (by decide))
  have Z4105 := (m.pairC 35 0 47 0 (by decide))
  have Z4106 := (m.pairC 35 0 49 0 (by decide))
  have Z4107 := (m.pairC 35 0 50 0 (by decide))
  have Z4109 := (m.pairC 35 0 55 0 (by decide))
  have Z4111 := (m.pairC 35 0 61 0 (by decide))
  have Z4113 := (m.pairC 41 0 42 0 (by decide))
  have Z4114 := (m.pairC 41 0 44 0 (by decide))
  have Z4115 := (m.pairC 41 0 47 0 (by decide))
  have Z4116 := (m.pairC 41 0 49 0 (by decide))
  have Z4117 := (m.pairC 41 0 50 0 (by decide))
  have Z4119 := (m.pairC 41 0 55 0 (by decide))
  have Z4121 := (m.pairC 41 0 61 0 (by decide))
  have Z4123 := (m.pairC 42 0 44 0 (by decide))
  have Z4124 := (m.pairC 42 0 47 0 (by decide))
  have Z4125 := (m.pairC 42 0 49 0 (by decide))
  have Z4126 := (m.pairC 42 0 50 0 (by decide))
  have Z4128 := (m.pairC 42 0 55 0 (by decide))
  have Z4130 := (m.pairC 42 0 61 0 (by decide))
  have Z4132 := (m.pairC 44 0 47 0 (by decide))
  have Z4133 := (m.pairC 44 0 49 0 (by decide))
  have Z4134 := (m.pairC 44 0 50 0 (by decide))
  have Z4136 := (m.pairC 44 0 55 0 (by decide))
  have Z4138 := (m.pairC 44 0 61 0 (by decide))
  have Z4140 := (m.pairC 47 0 49 0 (by decide))
  have Z4141 := (m.pairC 47 0 50 0 (by decide))
  have Z4143 := (m.pairC 47 0 55 0 (by decide))
  have Z4145 := (m.pairC 47 0 61 0 (by decide))
  have Z4147 := (m.pairC 49 0 50 0 (by decide))
  have Z4149 := (m.pairC 49 0 55 0 (by decide))
  have Z4151 := (m.pairC 49 0 61 0 (by decide))
  have Z4154 := (m.pairC 50 0 55 0 (by decide))
  have Z4156 := (m.pairC 50 0 61 0 (by decide))
  have Z4163 := (m.pairC 55 0 61 0 (by decide))
  intro h2 h48 h53 h58 h59 h60 h63 h64 h76 h125 h188
  have u2 := negOk (f:=f) (i:=2) (fun eq => h2 ((cell (p:=z) (x:=1) (s:=0) (by decide) (by decide)).mp eq))
  have u48 := negOk (f:=f) (i:=48) (fun eq => h48 ((cell (p:=z) (x:=47) (s:=0) (by decide) (by decide)).mp eq))
  have u53 := posOk (f:=f) (i:=53) ((cell (p:=z) (x:=52) (s:=0) (by decide) (by decide)).mpr h53)
  have u58 := negOk (f:=f) (i:=58) (fun eq => h58 ((cell (p:=z) (x:=57) (s:=0) (by decide) (by decide)).mp eq))
  have u59 := negOk (f:=f) (i:=59) (fun eq => h59 ((cell (p:=z) (x:=58) (s:=0) (by decide) (by decide)).mp eq))
  have u60 := posOk (f:=f) (i:=60) ((cell (p:=z) (x:=59) (s:=0) (by decide) (by decide)).mpr h60)
  have u63 := posOk (f:=f) (i:=63) ((cell (p:=z) (x:=62) (s:=0) (by decide) (by decide)).mpr h63)
  have u64 := negOk (f:=f) (i:=64) (fun eq => h64 ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mp eq))
  have u76 := negOk (f:=f) (i:=76) (fun eq => h76 ((cell (p:=z) (x:=11) (s:=1) (by decide) (by decide)).mp eq))
  have u125 := posOk (f:=f) (i:=125) ((cell (p:=z) (x:=60) (s:=1) (by decide) (by decide)).mpr h125)
  have u188 := posOk (f:=f) (i:=188) ((endpointIff z 59 (by decide)).mpr h188)
  have u1 := Z1
  have u65 := Z2
  have u6 := Z247
  have u70 := Z248
  have u7 := Z281
  have u71 := Z282
  have u117 := (R u53 Z2700 53)
  have u57 := Z2912
  have u121 := Z2913
  have u122 := (R u125 (R u121 Z2931 121) 125)
  have u123 := (R u125 (R u121 Z2935 121) 125)
  have u113 := (R u125 (R u121 Z2939 121) 125)
  have u105 := (R u125 (R u121 Z2940 121) 125)
  have u89 := (R u125 (R u121 Z2941 121) 125)
  have u124 := (R u60 Z3052 60)
  have u61 := (R u125 Z3105 125)
  have u127 := (R u63 Z3211 63)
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
  have u143 := (R Z3460 u205 205)
  have u145 := (R Z3477 u205 205)
  have u148 := (R Z3512 u211 211)
  have u150 := (R Z3528 u207 207)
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
  have u181 := (R Z3801 u205 205)
  have u184 := (R Z3828 u210 210)
  have u185 := (R Z3833 u205 205)
  have good : Claims4 f s2438095 := ⟨⟨⟨⟨⟨⟨(R u1 Z10 1),(R u53 Z2707 53),(R u1 Z10 1),(R u1 Z10 1)⟩,⟨Z896,(R Z3944 u76 76),Z896,Z896⟩,Z1497,Z2059⟩,⟨⟨(R u71 Z303 71),Z2862,(R u71 Z303 71),(R u71 Z303 71)⟩,⟨(R u53 Z1013 53),(R Z4020 u76 76),(R u53 Z1013 53),(R u53 Z1013 53)⟩,Z1617,(R u60 Z2243 60)⟩,⟨⟨Z519,Z3317,Z519,Z519⟩,⟨Z1181,Z4102,Z1181,Z1181⟩,Z1746,(R u63 Z2398 63)⟩,⟨⟨(R u7 Z701 7),Z3606,(R u7 Z701 7),(R u7 Z701 7)⟩,(R (R Z1371 u89 89) u123 123),(R (R Z1901 u69 69) u117 117),(R (R Z2589 u113 113) u122 122)⟩⟩,⟨⟨⟨(R u70 (R u65 Z66 65) 70),(R u53 Z2759 53),(R u70 (R u65 Z66 65) 70),(R u70 (R u65 Z66 65) 70)⟩,⟨Z926,Z3960,Z926,Z926⟩,Z1522,Z2122⟩,⟨⟨(R u71 (R u70 Z345 70) 71),Z2898,(R u71 (R u70 Z345 70) 71),(R u71 (R u70 Z345 70) 71)⟩,⟨(R u6 Z1067 6),Z4039,(R u6 Z1067 6),(R u6 Z1067 6)⟩,Z1634,Z2289⟩,⟨⟨Z580,Z3375,Z580,Z580⟩,⟨Z1213,(R Z4124 u48 48),Z1213,Z1213⟩,Z1778,Z2463⟩,⟨⟨Z739,Z3661,Z739,Z739⟩,Z1387,(R u70 Z1935 70),Z2626⟩⟩,⟨⟨⟨(R Z164 u2 2),Z2794,(R Z164 u2 2),(R Z164 u2 2)⟩,⟨Z954,Z3982,Z954,Z954⟩,(R u63 Z1541 63),(R (R Z2166 u105 105) u122 122)⟩,⟨⟨Z425,(R u125 (R u121 Z3137 121) 125),Z425,Z425⟩,⟨(R u70 Z1102 70),Z4059,(R u70 Z1102 70),(R u70 Z1102 70)⟩,(R u65 Z1673 65),Z2336⟩,⟨⟨(R Z628 u69 69),Z3427,(R Z628 u69 69),(R Z628 u69 69)⟩,⟨Z1280,Z4151,Z1280,Z1280⟩,(R Z1821 u164 164),Z2482⟩,⟨⟨(R u1 Z804 1),Z3753,(R u1 Z804 1),(R u1 Z804 1)⟩,(R (R Z1427 u76 76) u124 124),(R u7 Z1973 7),Z2654⟩⟩,⟨⟨⟨(R u70 Z277 70),(R u63 Z2815 63),(R u70 Z277 70),(R u70 Z277 70)⟩,⟨Z983,Z3998,Z983,Z983⟩,Z1571,Z2205⟩,⟨⟨(R Z473 u76 76),(R u125 Z3194 125),(R Z473 u76 76),(R Z473 u76 76)⟩,⟨(R u71 Z1144 71),Z4080,(R u71 Z1144 71),(R u71 Z1144 71)⟩,(R Z1718 u2 2),Z2366⟩,⟨⟨(R u70 Z667 70),Z3501,(R u70 Z667 70),(R u70 Z667 70)⟩,(R Z1321 u122 122),Z1846,Z2547⟩,⟨⟨(R Z866 u2 2),Z3910,(R Z866 u2 2),(R Z866 u2 2)⟩,(R u125 Z1470 125),Z2011,Z2679⟩⟩⟩,⟨⟨⟨⟨(R (R (R u1 Z18 1) u2 2) u5 5),(R u53 Z2719 53),(R (R (R u1 Z18 1) u2 2) u5 5),(R (R (R u1 Z18 1) u2 2) u5 5)⟩,⟨Z900,Z3948,Z900,Z900⟩,Z1505,(R u57 Z2067 57)⟩,⟨⟨(R u71 Z311 71),(R (R Z2881 u64 64) u184 184),(R u71 Z311 71),(R u71 Z311 71)⟩,⟨Z1031,(R (R Z4024 u48 48) u76 76),Z1031,Z1031⟩,Z1621,Z2260⟩,⟨⟨(R Z525 u76 76),Z3321,(R Z525 u76 76),(R Z525 u76 76)⟩,⟨Z1189,Z4106,Z1189,Z1189⟩,Z1752,Z2409⟩,⟨⟨(R Z709 u143 143),Z3611,(R Z709 u143 143),(R Z709 u143 143)⟩,Z1375,Z1905,Z2594⟩⟩,⟨⟨⟨(R u7 (R u1 Z89 1) 7),Z2764,(R u7 (R u1 Z89 1) 7),(R u7 (R u1 Z89 1) 7)⟩,⟨Z933,(R Z3964 u48 48),Z933,Z933⟩,Z1528,Z2135⟩,⟨⟨(R u1 Z376 1),Z2903,(R u1 Z376 1),(R u1 Z376 1)⟩,⟨(R u6 Z1074 6),Z4044,(R u6 Z1074 6),(R u6 Z1074 6)⟩,Z1638,(R (R Z2301 u61 61) u173 173)⟩,⟨⟨(R Z601 u5 5),Z3382,(R Z601 u5 5),(R Z601 u5 5)⟩,⟨(R u57 Z1225 57),Z4130,(R u57 Z1225 57),(R u57 Z1225 57)⟩,Z1786,Z2468⟩,⟨⟨(R Z763 u48 48),Z3670,(R Z763 u48 48),(R Z763 u48 48)⟩,(R u60 Z1391 60),(R u70 Z1944 70),(R (R Z2641 u113 113) u123 123)⟩⟩,⟨⟨⟨(R u6 Z256 6),(R Z2801 u117 117),(R u6 Z256 6),(R u6 Z256 6)⟩,⟨Z970,Z3986,Z970,Z970⟩,Z1546,Z2170⟩,⟨⟨Z434,Z3158,Z434,Z434⟩,⟨(R u7 Z1113 7),Z4065,(R u7 Z1113 7),(R u7 Z1113 7)⟩,Z1695,Z2348⟩,⟨⟨(R u6 Z635 6),Z3446,(R u6 Z635 6),(R u6 Z635 6)⟩,(R (R Z1293 u58 58) u154 154),(R Z1825 u164 164),Z2486⟩,⟨⟨(R u65 Z821 65),Z3810,(R u65 Z821 65),(R u65 Z821 65)⟩,Z1431,(R u7 Z1978 7),(R u60 Z2658 60)⟩⟩,⟨⟨⟨(R u7 Z285 7),(R u63 (R u53 Z2820 53) 63),(R u7 Z285 7),(R u7 Z285 7)⟩,⟨Z989,Z4002,Z989,Z989⟩,(R Z1584 u127 127),(R (R Z2220 u105 105) u123 123)⟩,⟨⟨Z478,(R (R (R u63 (R (R Z3233 u59 59) u61 61) 63) u64 64) u191 191),Z478,Z478⟩,⟨(R u71 Z1152 71),Z4084,(R u71 Z1152 71),(R u71 Z1152 71)⟩,Z1724,Z2371⟩,⟨⟨(R u70 Z674 70),Z3521,(R u70 Z674 70),(R u70 Z674 70)⟩,Z1336,Z1850,Z2557⟩,⟨⟨Z872,Z3918,Z872,Z872⟩,Z1483,(R Z2035 u48 48),Z2686⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),(R (R (R u53 Z2725 53) u61 61) u181 181),(R u65 Z25 65),(R u65 Z25 65)⟩,⟨Z907,Z3952,Z907,Z907⟩,Z1510,(R u57 Z2076 57)⟩,⟨⟨Z315,Z2887,Z315,Z315⟩,⟨(R (R Z1053 u69 69) u117 117),(R Z4030 u76 76),(R (R Z1053 u69 69) u117 117),(R (R Z1053 u69 69) u117 117)⟩,Z1625,(R (R Z2275 u76 76) u124 124)⟩,⟨⟨Z532,Z3326,Z532,Z532⟩,⟨Z1196,Z4113,Z1196,Z1196⟩,Z1768,Z2415⟩,⟨⟨(R u71 Z721 71),Z3635,(R u71 Z721 71),(R u71 Z721 71)⟩,(R u60 Z1379 60),(R u6 Z1915 6),Z2607⟩⟩,⟨⟨⟨(R u71 (R u65 Z115 65) 71),Z2768,(R u71 (R u65 Z115 65) 71),(R u71 (R u65 Z115 65) 71)⟩,⟨Z942,Z3968,Z942,Z942⟩,Z1532,(R (R Z2142 u58 58) u170 170)⟩,⟨⟨(R u1 Z383 1),Z2908,(R u1 Z383 1),(R u1 Z383 1)⟩,⟨(R u70 Z1086 70),Z4050,(R u70 Z1086 70),(R u70 Z1086 70)⟩,(R u1 Z1647 1),(R u125 Z2312 125)⟩,⟨⟨Z607,Z3388,Z607,Z607⟩,⟨(R u57 Z1232 57),Z4136,(R u57 Z1232 57),(R u57 Z1232 57)⟩,Z1798,Z2472⟩,⟨⟨Z781,Z3696,Z781,Z781⟩,(R u60 Z1395 60),(R u70 Z1950 70),(R Z2645 u123 123)⟩⟩,⟨⟨⟨(R u6 Z263 6),Z2806,(R u6 Z263 6),(R u6 Z263 6)⟩,⟨(R Z975 u148 148),Z3990,(R Z975 u148 148),(R Z975 u148 148)⟩,(R u63 Z1552 63),Z2185⟩,⟨⟨(R Z443 u2 2),(R (R (R (R Z3181 u58 58) u61 61) u64 64) u190 190),(R Z443 u2 2),(R Z443 u2 2)⟩,⟨(R u7 Z1122 7),(R Z4069 u48 48),(R u7 Z1122 7),(R u7 Z1122 7)⟩,Z1701,(R Z2355 u48 48)⟩,⟨⟨(R u6 Z644 6),Z3472,(R u6 Z644 6),(R u6 Z644 6)⟩,Z1307,Z1831,(R u57 Z2496 57)⟩,⟨⟨Z845,Z3868,Z845,Z845⟩,Z1445,(R u71 Z1994 71),Z2663⟩⟩,⟨⟨⟨(R u7 Z293 7),Z2838,(R u7 Z293 7),(R u7 Z293 7)⟩,⟨Z996,Z4008,Z996,Z996⟩,Z1595,Z2225⟩,⟨⟨Z490,Z3304,Z490,Z490⟩,⟨Z1158,Z4091,Z1158,Z1158⟩,Z1731,Z2379⟩,⟨⟨Z682,Z3547,Z682,Z682⟩,(R (R Z1346 u59 59) u155 155),(R u53 Z1860 53),(R (R Z2565 u58 58) u178 178)⟩,⟨⟨Z878,Z3926,Z878,Z878⟩,Z1487,Z2040,(R Z2695 u124 124)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z32 65),(R u53 Z2755 53),(R u65 Z32 65),(R u65 Z32 65)⟩,⟨Z919,Z3956,Z919,Z919⟩,Z1514,(R u57 Z2083 57)⟩,⟨⟨(R u7 (R u6 Z319 6) 7),Z2891,(R u7 (R u6 Z319 6) 7),(R u7 (R u6 Z319 6) 7)⟩,⟨Z1057,Z4035,Z1057,Z1057⟩,Z1629,Z2280⟩,⟨⟨(R Z550 u140 140),Z3352,(R Z550 u140 140),(R Z550 u140 140)⟩,⟨Z1204,Z4117,Z1204,Z1204⟩,Z1773,(R Z2431 u127 127)⟩,⟨⟨(R u71 Z729 71),Z3642,(R u71 Z729 71),(R u71 Z729 71)⟩,Z1383,(R u6 Z1923 6),(R (R Z2616 u59 59) u179 179)⟩⟩,⟨⟨⟨Z141,Z2790,Z141,Z141⟩,⟨Z949,Z3976,Z949,Z949⟩,Z1537,Z2158⟩,⟨⟨(R u65 Z405 65),(R u57 Z2926 57),(R u65 Z405 65),(R u65 Z405 65)⟩,⟨(R u70 Z1095 70),Z4054,(R u70 Z1095 70),(R u70 Z1095 70)⟩,(R u1 Z1655 1),(R Z2324 u105 105)⟩,⟨⟨Z613,Z3415,Z613,Z613⟩,⟨Z1269,(R Z4143 u48 48),Z1269,Z1269⟩,Z1804,Z2476⟩,⟨⟨(R u1 Z795 1),Z3746,(R u1 Z795 1),(R u1 Z795 1)⟩,Z1412,(R u7 Z1965 7),(R u60 Z2649 60)⟩⟩,⟨⟨⟨(R u70 Z273 70),(R u63 Z2811 63),(R u70 Z273 70),(R u70 Z273 70)⟩,⟨Z979,Z3994,Z979,Z979⟩,Z1562,(R (R Z2194 u59 59) u171 171)⟩,⟨⟨Z457,(R u125 Z3187 125),Z457,Z457⟩,⟨(R u7 Z1129 7),Z4075,(R u7 Z1129 7),(R u7 Z1129 7)⟩,Z1710,Z2359⟩,⟨⟨(R u6 Z651 6),Z3491,(R u6 Z651 6),(R u6 Z651 6)⟩,(R (R Z1317 u89 89) u122 122),Z1837,(R u57 Z2503 57)⟩,⟨⟨Z856,Z3902,Z856,Z856⟩,(R (R Z1453 u61 61) u157 157),(R u71 Z2002 71),(R u60 Z2667 60)⟩⟩,⟨⟨⟨(R u7 Z297 7),(R (R Z2856 u117 117) u127 127),(R u7 Z297 7),(R u7 Z297 7)⟩,⟨Z1001,(R Z4016 u76 76),Z1001,Z1001⟩,(R (R Z1612 u64 64) u160 160),(R u60 Z2233 60)⟩,⟨⟨Z500,(R (R Z3311 u124 124) u127 127),Z500,Z500⟩,⟨Z1172,Z4095,Z1172,Z1172⟩,Z1742,Z2393⟩,⟨⟨(R u7 Z694 7),Z3560,(R u7 Z694 7),(R u7 Z694 7)⟩,Z1354,Z1879,Z2580⟩,⟨⟨Z886,Z3940,Z886,Z886⟩,Z1492,Z2048,(R u53 Z2701 53)⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z15 1),(R u53 Z2712 53),(R u1 Z15 1),(R u1 Z15 1)⟩,⟨Z897,Z3945,Z897,Z897⟩,Z1499,Z2060⟩,⟨⟨(R u71 Z308 71),Z2863,(R u71 Z308 71),(R u71 Z308 71)⟩,⟨(R u53 Z1019 53),(R Z4021 u76 76),(R u53 Z1019 53),(R u53 Z1019 53)⟩,Z1618,Z2250⟩,⟨⟨(R Z521 u76 76),Z3318,(R Z521 u76 76),(R Z521 u76 76)⟩,⟨Z1184,Z4103,Z1184,Z1184⟩,Z1748,(R u63 Z2399 63)⟩,⟨⟨(R u7 Z703 7),Z3608,(R u7 Z703 7),(R u7 Z703 7)⟩,(R (R Z1372 u89 89) u123 123),(R (R Z1902 u69 69) u117 117),(R Z2590 u113 113)⟩⟩,⟨⟨⟨(R u70 (R u65 Z67 65) 70),(R u53 Z2760 53),(R u70 (R u65 Z67 65) 70),(R u70 (R u65 Z67 65) 70)⟩,⟨Z928,Z3961,Z928,Z928⟩,Z1523,Z2124⟩,⟨⟨Z368,Z2899,Z368,Z368⟩,⟨(R u6 Z1069 6),(R Z4040 u48 48),(R u6 Z1069 6),(R u6 Z1069 6)⟩,Z1635,(R (R Z2297 u61 61) u173 173)⟩,⟨⟨Z590,Z3376,Z590,Z590⟩,⟨Z1214,Z4125,Z1214,Z1214⟩,Z1780,Z2464⟩,⟨⟨Z745,Z3663,Z745,Z745⟩,(R u60 Z1388 60),(R u70 Z1938 70),Z2627⟩⟩,⟨⟨⟨(R Z188 u76 76),Z2796,(R Z188 u76 76),(R Z188 u76 76)⟩,⟨Z957,Z3983,Z957,Z957⟩,(R u63 Z1543 63),(R (R Z2167 u105 105) u122 122)⟩,⟨⟨Z428,(R u125 (R u121 Z3138 121) 125),Z428,Z428⟩,⟨(R u70 Z1103 70),Z4061,(R u70 Z1103 70),(R u70 Z1103 70)⟩,(R u65 Z1679 65),Z2337⟩,⟨⟨(R Z630 u69 69),Z3441,(R Z630 u69 69),(R Z630 u69 69)⟩,⟨Z1286,Z4154,Z1286,Z1286⟩,(R Z1822 u164 164),Z2483⟩,⟨⟨(R u1 Z806 1),Z3754,(R u1 Z806 1),(R u1 Z806 1)⟩,Z1428,(R u7 Z1974 7),(R u60 Z2655 60)⟩⟩,⟨⟨⟨(R u70 Z278 70),(R u63 (R u53 Z2817 53) 63),(R u70 Z278 70),(R u70 Z278 70)⟩,⟨Z984,(R Z3999 u48 48),Z984,Z984⟩,Z1572,Z2214⟩,⟨⟨Z474,(R Z3210 u122 122),Z474,Z474⟩,⟨(R u71 Z1146 71),Z4081,(R u71 Z1146 71),(R u71 Z1146 71)⟩,Z1720,Z2367⟩,⟨⟨(R u70 Z668 70),Z3505,(R u70 Z668 70),(R u70 Z668 70)⟩,Z1322,Z1847,Z2548⟩,⟨⟨(R Z868 u2 2),Z3912,(R Z868 u2 2),(R Z868 u2 2)⟩,(R Z1475 u89 89),Z2017,Z2680⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),(R (R (R u53 Z2721 53) u61 61) u181 181),(R u65 Z21 65),(R u65 Z21 65)⟩,⟨Z902,Z3949,Z902,Z902⟩,Z1506,(R u57 Z2070 57)⟩,⟨⟨(R u71 Z312 71),(R (R Z2883 u64 64) u184 184),(R u71 Z312 71),(R u71 Z312 71)⟩,⟨Z1032,(R Z4025 u76 76),Z1032,Z1032⟩,Z1622,(R (R Z2272 u76 76) u124 124)⟩,⟨⟨Z528,Z3322,Z528,Z528⟩,⟨Z1191,Z4107,Z1191,Z1191⟩,Z1754,Z2410⟩,⟨⟨(R u71 Z714 71),Z3613,(R u71 Z714 71),(R u71 Z714 71)⟩,Z1376,(R u6 Z1909 6),Z2598⟩⟩,⟨⟨⟨(R u7 (R u1 Z99 1) 7),Z2765,(R u7 (R u1 Z99 1) 7),(R u7 (R u1 Z99 1) 7)⟩,⟨Z935,Z3965,Z935,Z935⟩,Z1529,(R (R Z2138 u58 58) u170 170)⟩,⟨⟨(R u1 Z377 1),Z2904,(R u1 Z377 1),(R u1 Z377 1)⟩,⟨(R u6 Z1076 6),Z4046,(R u6 Z1076 6),(R u6 Z1076 6)⟩,Z1639,(R (R Z2302 u61 61) u173 173)⟩,⟨⟨(R Z602 u5 5),Z3384,(R Z602 u5 5),(R Z602 u5 5)⟩,⟨(R u57 Z1226 57),(R Z4132 u48 48),(R u57 Z1226 57),(R u57 Z1226 57)⟩,Z1789,Z2469⟩,⟨⟨Z768,Z3689,Z768,Z768⟩,Z1392,(R u70 Z1946 70),(R (R Z2642 u113 113) u123 123)⟩⟩,⟨⟨⟨(R u6 Z257 6),(R Z2802 u117 117),(R u6 Z257 6),(R u6 Z257 6)⟩,⟨(R Z972 u148 148),Z3987,(R Z972 u148 148),(R Z972 u148 148)⟩,(R u63 Z1547 63),Z2175⟩,⟨⟨Z437,Z3178,Z437,Z437⟩,⟨(R u7 Z1116 7),Z4066,(R u7 Z1116 7),(R u7 Z1116 7)⟩,Z1696,(R Z2351 u48 48)⟩,⟨⟨(R u6 Z638 6),Z3469,(R u6 Z638 6),(R u6 Z638 6)⟩,(R (R Z1294 u58 58) u154 154),Z1826,Z2487⟩,⟨⟨(R u65 Z824 65),Z3823,(R u65 Z824 65),(R u65 Z824 65)⟩,Z1433,(R u71 Z1988 71),Z2660⟩⟩,⟨⟨⟨(R u7 Z286 7),(R u63 (R u53 Z2821 53) 63),(R u7 Z286 7),(R u7 Z286 7)⟩,⟨Z990,Z4003,Z990,Z990⟩,(R Z1586 u127 127),(R Z2221 u123 123)⟩,⟨⟨Z480,(R (R (R u63 (R (R Z3234 u59 59) u61 61) 63) u64 64) u191 191),Z480,Z480⟩,⟨(R u71 Z1153 71),Z4086,(R u71 Z1153 71),(R u71 Z1153 71)⟩,Z1725,Z2372⟩,⟨⟨(R u70 Z676 70),Z3524,(R u70 Z676 70),(R u70 Z676 70)⟩,Z1339,Z1851,Z2560⟩,⟨⟨Z873,Z3920,Z873,Z873⟩,Z1484,(R Z2036 u48 48),Z2689⟩⟩⟩,⟨⟨⟨⟨(R u65 Z26 65),(R (R (R u53 Z2726 53) u61 61) u181 181),(R u65 Z26 65),(R u65 Z26 65)⟩,⟨Z911,Z3953,Z911,Z911⟩,Z1511,(R u57 Z2078 57)⟩,⟨⟨(R u7 (R u6 Z316 6) 7),Z2888,(R u7 (R u6 Z316 6) 7),(R u7 (R u6 Z316 6) 7)⟩,⟨(R (R Z1054 u69 69) u117 117),Z4032,(R (R Z1054 u69 69) u117 117),(R (R Z1054 u69 69) u117 117)⟩,Z1626,Z2276⟩,⟨⟨Z538,Z3327,Z538,Z538⟩,⟨Z1198,Z4114,Z1198,Z1198⟩,Z1769,Z2419⟩,⟨⟨(R u71 Z723 71),Z3637,(R u71 Z723 71),(R u71 Z723 71)⟩,Z1380,(R u6 Z1918 6),Z2610⟩⟩,⟨⟨⟨(R u71 (R u65 Z125 65) 71),Z2770,(R u71 (R u65 Z125 65) 71),(R u71 (R u65 Z125 65) 71)⟩,⟨Z945,Z3971,Z945,Z945⟩,Z1533,(R (R Z2143 u58 58) u170 170)⟩,⟨⟨(R Z391 u137 137),Z2909,(R Z391 u137 137),(R Z391 u137 137)⟩,⟨(R u70 Z1089 70),Z4051,(R u70 Z1089 70),(R u70 Z1089 70)⟩,(R u1 Z1649 1),(R u125 Z2316 125)⟩,⟨⟨Z609,Z3390,Z609,Z609⟩,⟨(R u57 Z1234 57),Z4138,(R u57 Z1234 57),(R u57 Z1234 57)⟩,Z1799,Z2473⟩,⟨⟨(R Z786 u76 76),Z3706,(R Z786 u76 76),(R Z786 u76 76)⟩,Z1402,(R u70 Z1951 70),(R (R Z2646 u113 113) u123 123)⟩⟩,⟨⟨⟨(R u6 (R (R Z264 u2 2) u5 5) 6),(R u53 Z2807 53),(R u6 (R (R Z264 u2 2) u5 5) 6),(R u6 (R (R Z264 u2 2) u5 5) 6)⟩,⟨(R Z976 u148 148),Z3991,(R Z976 u148 148),(R Z976 u148 148)⟩,(R u63 Z1553 63),Z2188⟩,⟨⟨(R Z446 u2 2),(R (R (R Z3183 u58 58) u61 61) u190 190),(R Z446 u2 2),(R Z446 u2 2)⟩,⟨(R u7 Z1124 7),Z4070,(R u7 Z1124 7),(R u7 Z1124 7)⟩,Z1704,Z2356⟩,⟨⟨(R u6 Z647 6),Z3475,(R u6 Z647 6),(R u6 Z647 6)⟩,Z1309,Z1832,(R u57 Z2497 57)⟩,⟨⟨Z847,Z3897,Z847,Z847⟩,(R (R Z1450 u61 61) u157 157),(R u71 Z1997 71),(R u60 Z2664 60)⟩⟩,⟨⟨⟨(R u7 Z294 7),Z2839,(R u7 Z294 7),(R u7 Z294 7)⟩,⟨Z998,Z4011,Z998,Z998⟩,Z1601,(R u60 Z2226 60)⟩,⟨⟨Z493,Z3305,Z493,Z493⟩,⟨Z1163,Z4092,Z1163,Z1163⟩,Z1733,Z2380⟩,⟨⟨Z686,Z3550,Z686,Z686⟩,(R (R Z1347 u59 59) u155 155),(R u53 Z1866 53),(R (R Z2566 u58 58) u178 178)⟩,⟨⟨Z880,Z3928,Z880,Z880⟩,Z1488,Z2042,(R Z2697 u124 124)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z33 65),(R u53 Z2756 53),(R u65 Z33 65),(R u65 Z33 65)⟩,⟨Z921,Z3957,Z921,Z921⟩,Z1518,Z2086⟩,⟨⟨(R u71 (R u70 Z342 70) 71),Z2894,(R u71 (R u70 Z342 70) 71),(R u71 (R u70 Z342 70) 71)⟩,⟨(R u6 Z1060 6),Z4036,(R u6 Z1060 6),(R u6 Z1060 6)⟩,Z1630,Z2281⟩,⟨⟨(R Z551 u140 140),Z3353,(R Z551 u140 140),(R Z551 u140 140)⟩,⟨Z1207,Z4119,Z1207,Z1207⟩,Z1774,(R Z2432 u127 127)⟩,⟨⟨(R u71 Z730 71),Z3644,(R u71 Z730 71),(R u71 Z730 71)⟩,(R u60 Z1384 60),(R u6 Z1924 6),(R (R Z2618 u59 59) u179 179)⟩⟩,⟨⟨⟨Z161,Z2791,Z161,Z161⟩,⟨Z950,(R Z3979 u76 76),Z950,Z950⟩,(R u63 Z1538 63),Z2161⟩,⟨⟨(R (R Z417 u89 89) u105 105),(R u57 Z2927 57),(R (R Z417 u89 89) u105 105),(R (R Z417 u89 89) u105 105)⟩,⟨(R u70 Z1097 70),(R Z4055 u48 48),(R u70 Z1097 70),(R u70 Z1097 70)⟩,(R u1 Z1656 1),Z2329⟩,⟨⟨Z618,Z3417,Z618,Z618⟩,⟨Z1274,(R Z4145 u48 48),Z1274,Z1274⟩,Z1806,Z2478⟩,⟨⟨(R u1 Z798 1),Z3749,(R u1 Z798 1),(R u1 Z798 1)⟩,(R (R Z1424 u76 76) u124 124),(R u7 Z1967 7),Z2650⟩⟩,⟨⟨⟨(R u70 Z274 70),Z2812,(R u70 Z274 70),(R u70 Z274 70)⟩,⟨Z980,Z3995,Z980,Z980⟩,Z1563,(R (R Z2195 u59 59) u171 171)⟩,⟨⟨Z466,(R u125 Z3188 125),Z466,Z466⟩,⟨(R u7 Z1130 7),Z4077,(R u7 Z1130 7),(R u7 Z1130 7)⟩,(R Z1715 u2 2),Z2360⟩,⟨⟨(R u6 Z653 6),Z3495,(R u6 Z653 6),(R u6 Z653 6)⟩,(R (R Z1318 u89 89) u122 122),Z1839,(R u57 (R u53 Z2505 53) 57)⟩,⟨⟨Z858,(R Z3904 u76 76),Z858,Z858⟩,(R (R Z1454 u61 61) u157 157),(R u71 Z2003 71),Z2674⟩⟩,⟨⟨⟨(R u7 (R Z298 u5 5) 7),(R (R Z2858 u117 117) u127 127),(R u7 (R Z298 u5 5) 7),(R u7 (R Z298 u5 5) 7)⟩,⟨Z1002,(R Z4017 u76 76),Z1002,Z1002⟩,(R (R Z1613 u64 64) u160 160),(R u60 Z2237 60)⟩,⟨⟨Z512,(R (R Z3312 u124 124) u127 127),Z512,Z512⟩,⟨Z1174,Z4096,Z1174,Z1174⟩,Z1743,(R u63 Z2394 63)⟩,⟨⟨(R u7 Z695 7),Z3598,(R u7 Z695 7),(R u7 Z695 7)⟩,Z1356,Z1880,Z2583⟩,⟨⟨Z889,Z3941,Z889,Z889⟩,Z1493,Z2049,(R u53 Z2703 53)⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z16 1),(R u53 Z2713 53),(R u1 Z16 1),(R u1 Z16 1)⟩,⟨Z898,Z3946,Z898,Z898⟩,Z1500,Z2061⟩,⟨⟨(R u71 Z309 71),Z2875,(R u71 Z309 71),(R u71 Z309 71)⟩,⟨(R u53 Z1022 53),(R Z4022 u76 76),(R u53 Z1022 53),(R u53 Z1022 53)⟩,Z1619,Z2251⟩,⟨⟨(R Z522 u76 76),Z3319,(R Z522 u76 76),(R Z522 u76 76)⟩,⟨Z1186,Z4104,Z1186,Z1186⟩,Z1749,(R u63 Z2401 63)⟩,⟨⟨(R u7 Z704 7),Z3609,(R u7 Z704 7),(R u7 Z704 7)⟩,(R Z1373 u123 123),(R (R Z1903 u69 69) u117 117),(R (R Z2591 u113 113) u122 122)⟩⟩,⟨⟨⟨(R u70 (R u65 Z68 65) 70),(R u53 Z2761 53),(R u70 (R u65 Z68 65) 70),(R u70 (R u65 Z68 65) 70)⟩,⟨Z929,Z3962,Z929,Z929⟩,Z1525,Z2126⟩,⟨⟨(R u1 Z370 1),Z2901,(R u1 Z370 1),(R u1 Z370 1)⟩,⟨(R u6 Z1071 6),Z4041,(R u6 Z1071 6),(R u6 Z1071 6)⟩,Z1636,(R (R Z2299 u61 61) u173 173)⟩,⟨⟨Z596,Z3378,Z596,Z596⟩,⟨(R u57 Z1220 57),Z4126,(R u57 Z1220 57),(R u57 Z1220 57)⟩,Z1783,Z2465⟩,⟨⟨Z751,Z3665,Z751,Z751⟩,Z1389,(R u70 Z1940 70),Z2630⟩⟩,⟨⟨⟨(R Z189 u76 76),Z2797,(R Z189 u76 76),(R Z189 u76 76)⟩,⟨Z958,Z3984,Z958,Z958⟩,(R u63 Z1544 63),(R (R Z2168 u105 105) u122 122)⟩,⟨⟨Z431,(R u125 (R u121 Z3150 121) 125),Z431,Z431⟩,⟨Z1105,Z4063,Z1105,Z1105⟩,(R (R Z1687 u105 105) u113 113),Z2339⟩,⟨⟨(R Z632 u69 69),Z3443,(R Z632 u69 69),(R Z632 u69 69)⟩,⟨(R (R Z1291 u58 58) u154 154),Z4156,(R (R Z1291 u58 58) u154 154),(R (R Z1291 u58 58) u154 154)⟩,(R Z1823 u164 164),Z2484⟩,⟨⟨(R u1 Z808 1),Z3756,(R u1 Z808 1),(R u1 Z808 1)⟩,Z1429,(R u7 Z1976 7),(R u60 Z2656 60)⟩⟩,⟨⟨⟨(R u70 Z279 70),(R u53 Z2818 53),(R u70 Z279 70),(R u70 Z279 70)⟩,⟨Z985,(R Z4000 u48 48),Z985,Z985⟩,(R Z1582 u127 127),(R (R Z2217 u105 105) u123 123)⟩,⟨⟨Z475,(R u63 Z3231 63),Z475,Z475⟩,⟨(R u71 Z1148 71),(R Z4082 u48 48),(R u71 Z1148 71),(R u71 Z1148 71)⟩,Z1721,Z2368⟩,⟨⟨(R u70 Z670 70),Z3517,(R u70 Z670 70),(R u70 Z670 70)⟩,Z1333,Z1848,Z2551⟩,⟨⟨(R Z870 u2 2),Z3914,(R Z870 u2 2),(R Z870 u2 2)⟩,Z1481,Z2023,Z2683⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),(R (R (R u53 Z2722 53) u61 61) u181 181),(R u65 Z22 65),(R u65 Z22 65)⟩,⟨Z903,Z3950,Z903,Z903⟩,Z1508,(R u57 Z2072 57)⟩,⟨⟨(R u71 Z313 71),(R (R Z2884 u64 64) u184 184),(R u71 Z313 71),(R u71 Z313 71)⟩,⟨Z1035,(R Z4026 u76 76),Z1035,Z1035⟩,Z1623,(R (R Z2273 u76 76) u124 124)⟩,⟨⟨Z529,Z3323,Z529,Z529⟩,⟨Z1193,Z4109,Z1193,Z1193⟩,Z1760,Z2412⟩,⟨⟨(R u71 Z717 71),Z3632,(R u71 Z717 71),(R u71 Z717 71)⟩,Z1377,(R u6 Z1912 6),Z2601⟩⟩,⟨⟨⟨(R u7 (R u1 Z100 1) 7),Z2766,(R u7 (R u1 Z100 1) 7),(R u7 (R u1 Z100 1) 7)⟩,⟨Z937,Z3966,Z937,Z937⟩,Z1530,(R (R Z2140 u58 58) u170 170)⟩,⟨⟨(R u1 Z379 1),Z2906,(R u1 Z379 1),(R u1 Z379 1)⟩,⟨(R u6 Z1077 6),Z4048,(R u6 Z1077 6),(R u6 Z1077 6)⟩,Z1640,(R u125 Z2305 125)⟩,⟨⟨(R Z604 u5 5),Z3385,(R Z604 u5 5),(R Z604 u5 5)⟩,⟨(R u57 Z1229 57),Z4133,(R u57 Z1229 57),(R u57 Z1229 57)⟩,Z1794,Z2470⟩,⟨⟨Z769,Z3690,Z769,Z769⟩,(R u60 Z1393 60),(R u70 Z1947 70),(R Z2643 u113 113)⟩⟩,⟨⟨⟨(R u6 Z261 6),(R Z2803 u117 117),(R u6 Z261 6),(R u6 Z261 6)⟩,⟨(R Z973 u148 148),Z3988,(R Z973 u148 148),(R Z973 u148 148)⟩,(R u63 Z1549 63),Z2181⟩,⟨⟨Z440,(R (R (R (R Z3179 u58 58) u61 61) u64 64) u190 190),Z440,Z440⟩,⟨(R u7 Z1118 7),Z4067,(R u7 Z1118 7),(R u7 Z1118 7)⟩,Z1698,(R Z2352 u48 48)⟩,⟨⟨(R u6 Z641 6),Z3470,(R u6 Z641 6),(R u6 Z641 6)⟩,(R (R Z1295 u58 58) u154 154),Z1827,(R u57 Z2490 57)⟩,⟨⟨(R u65 Z830 65),Z3854,(R u65 Z830 65),(R u65 Z830 65)⟩,Z1439,(R u71 Z1991 71),(R u60 Z2661 60)⟩⟩,⟨⟨⟨(R u7 Z287 7),(R u63 Z2823 63),(R u7 Z287 7),(R u7 Z287 7)⟩,⟨Z992,Z4004,Z992,Z992⟩,Z1587,(R (R Z2222 u105 105) u123 123)⟩,⟨⟨Z481,(R (R (R u63 (R Z3236 u59 59) 63) u64 64) u191 191),Z481,Z481⟩,⟨(R u71 Z1155 71),Z4088,(R u71 Z1155 71),(R u71 Z1155 71)⟩,Z1727,Z2374⟩,⟨⟨(R u70 Z677 70),Z3545,(R u70 Z677 70),(R u70 Z677 70)⟩,(R (R Z1344 u59 59) u155 155),Z1852,(R (R Z2562 u58 58) u178 178)⟩,⟨⟨Z875,Z3922,Z875,Z875⟩,Z1485,Z2038,Z2692⟩⟩⟩,⟨⟨⟨⟨(R u65 Z27 65),Z2753,(R u65 Z27 65),(R u65 Z27 65)⟩,⟨Z913,Z3954,Z913,Z913⟩,Z1512,(R u57 Z2080 57)⟩,⟨⟨(R u7 (R u6 Z317 6) 7),Z2889,(R u7 (R u6 Z317 6) 7),(R u7 (R u6 Z317 6) 7)⟩,⟨(R (R Z1055 u69 69) u117 117),Z4033,(R (R Z1055 u69 69) u117 117),(R (R Z1055 u69 69) u117 117)⟩,Z1627,Z2277⟩,⟨⟨(R Z548 u140 140),Z3328,(R Z548 u140 140),(R Z548 u140 140)⟩,⟨Z1200,(R Z4115 u48 48),Z1200,Z1200⟩,Z1771,Z2421⟩,⟨⟨(R u71 Z726 71),Z3639,(R u71 Z726 71),(R u71 Z726 71)⟩,Z1381,(R u6 Z1920 6),Z2613⟩⟩,⟨⟨⟨(R u71 (R u65 Z126 65) 71),Z2771,(R u71 (R u65 Z126 65) 71),(R u71 (R u65 Z126 65) 71)⟩,⟨Z947,Z3972,Z947,Z947⟩,Z1534,Z2154⟩,⟨⟨(R u65 Z396 65),Z2910,(R u65 Z396 65),(R u65 Z396 65)⟩,⟨(R u70 Z1091 70),Z4052,(R u70 Z1091 70),(R u70 Z1091 70)⟩,(R u1 Z1650 1),(R u125 Z2318 125)⟩,⟨⟨Z610,Z3412,Z610,Z610⟩,⟨(R u57 Z1235 57),(R Z4140 u48 48),(R u57 Z1235 57),(R u57 Z1235 57)⟩,Z1800,Z2474⟩,⟨⟨(R Z787 u76 76),Z3742,(R Z787 u76 76),(R Z787 u76 76)⟩,Z1403,Z1952,Z2647⟩⟩,⟨⟨⟨(R u70 Z271 70),(R u63 (R u53 Z2808 53) 63),(R u70 Z271 70),(R u70 Z271 70)⟩,⟨(R Z977 u148 148),Z3992,(R Z977 u148 148),(R Z977 u148 148)⟩,Z1555,(R (R Z2191 u59 59) u171 171)⟩,⟨⟨Z453,(R (R (R Z3184 u58 58) u64 64) u190 190),Z453,Z453⟩,⟨(R u7 Z1126 7),Z4071,(R u7 Z1126 7),(R u7 Z1126 7)⟩,Z1705,Z2357⟩,⟨⟨(R u6 Z648 6),Z3488,(R u6 Z648 6),(R u6 Z648 6)⟩,Z1312,Z1834,(R u57 (R u53 Z2499 53) 57)⟩,⟨⟨Z849,Z3898,Z849,Z849⟩,(R (R Z1451 u61 61) u157 157),(R u71 Z1999 71),(R u60 Z2665 60)⟩⟩,⟨⟨⟨(R u7 Z295 7),(R (R Z2853 u117 117) u127 127),(R u7 Z295 7),(R u7 Z295 7)⟩,⟨Z999,Z4012,Z999,Z999⟩,(R (R Z1609 u64 64) u160 160),Z2227⟩,⟨⟨Z495,Z3306,Z495,Z495⟩,⟨Z1168,Z4093,Z1168,Z1168⟩,Z1736,Z2381⟩,⟨⟨(R u7 Z688 7),Z3555,(R u7 Z688 7),(R u7 Z688 7)⟩,(R (R Z1348 u59 59) u155 155),(R u53 Z1869 53),(R (R Z2567 u58 58) u178 178)⟩,⟨⟨Z882,Z3932,Z882,Z882⟩,Z1490,Z2043,(R Z2698 u124 124)⟩⟩⟩,⟨⟨⟨⟨(R (R u65 Z34 65) u69 69),(R u53 Z2757 53),(R (R u65 Z34 65) u69 69),(R (R u65 Z34 65) u69 69)⟩,⟨Z924,Z3958,Z924,Z924⟩,Z1519,Z2117⟩,⟨⟨(R u71 (R u70 Z343 70) 71),Z2895,(R u71 (R u70 Z343 70) 71),(R u71 (R u70 Z343 70) 71)⟩,⟨(R u6 Z1063 6),Z4037,(R u6 Z1063 6),(R u6 Z1063 6)⟩,Z1632,Z2283⟩,⟨⟨(R Z552 u140 140),Z3372,(R Z552 u140 140),(R Z552 u140 140)⟩,⟨Z1210,Z4121,Z1210,Z1210⟩,Z1775,(R Z2433 u127 127)⟩,⟨⟨(R u71 Z732 71),Z3645,(R u71 Z732 71),(R u71 Z732 71)⟩,(R u60 Z1385 60),(R u6 Z1925 6),(R (R Z2619 u59 59) u179 179)⟩⟩,⟨⟨⟨(R Z162 u2 2),Z2792,(R Z162 u2 2),(R Z162 u2 2)⟩,⟨Z951,(R Z3980 u76 76),Z951,Z951⟩,Z1539,(R (R Z2164 u105 105) u122 122)⟩,⟨⟨Z421,(R u57 Z2928 57),Z421,Z421⟩,⟨(R u70 Z1099 70),Z4056,(R u70 Z1099 70),(R u70 Z1099 70)⟩,(R Z1661 u161 161),Z2334⟩,⟨⟨Z619,Z3424,Z619,Z619⟩,⟨Z1275,Z4147,Z1275,Z1275⟩,Z1812,Z2479⟩,⟨⟨(R u1 Z800 1),Z3750,(R u1 Z800 1),(R u1 Z800 1)⟩,(R (R Z1425 u76 76) u124 124),(R u7 Z1968 7),Z2651⟩⟩,⟨⟨⟨(R u70 Z275 70),Z2813,(R u70 Z275 70),(R u70 Z275 70)⟩,⟨Z981,Z3996,Z981,Z981⟩,Z1565,(R (R Z2196 u59 59) u171 171)⟩,⟨⟨(R Z468 u76 76),(R u125 Z3192 125),(R Z468 u76 76),(R Z468 u76 76)⟩,⟨(R u71 Z1139 71),Z4078,(R u71 Z1139 71),(R u71 Z1139 71)⟩,(R Z1716 u2 2),Z2361⟩,⟨⟨(R u70 Z661 70),Z3498,(R u70 Z661 70),(R u70 Z661 70)⟩,(R (R Z1319 u89 89) u122 122),Z1841,(R u57 (R u53 Z2506 53) 57)⟩,⟨⟨Z860,Z3906,Z860,Z860⟩,(R u125 Z1458 125),(R u71 Z2004 71),Z2676⟩⟩,⟨⟨⟨(R u71 Z301 71),Z2859,(R u71 Z301 71),(R u71 Z301 71)⟩,⟨Z1003,(R Z4018 u76 76),Z1003,Z1003⟩,Z1614,Z2238⟩,⟨⟨Z513,(R (R Z3313 u124 124) u127 127),Z513,Z513⟩,⟨Z1176,Z4098,Z1176,Z1176⟩,Z1744,Z2395⟩,⟨⟨(R u7 Z697 7),Z3599,(R u7 Z697 7),(R u7 Z697 7)⟩,Z1365,Z1883,Z2586⟩,⟨⟨Z892,Z3942,Z892,Z892⟩,Z1494,Z2051,(R u53 Z2704 53)⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z17 1),(R u53 Z2716 53),(R u1 Z17 1),(R u1 Z17 1)⟩,⟨Z899,Z3947,Z899,Z899⟩,Z1502,Z2063⟩,⟨⟨(R u71 Z310 71),(R (R Z2880 u64 64) u184 184),(R u71 Z310 71),(R u71 Z310 71)⟩,⟨(R Z1025 u5 5),(R Z4023 u76 76),(R Z1025 u5 5),(R Z1025 u5 5)⟩,Z1620,Z2254⟩,⟨⟨(R Z524 u76 76),Z3320,(R Z524 u76 76),(R Z524 u76 76)⟩,⟨Z1187,(R Z4105 u48 48),Z1187,Z1187⟩,Z1751,(R Z2404 u48 48)⟩,⟨⟨(R u7 Z706 7),Z3610,(R u7 Z706 7),(R u7 Z706 7)⟩,(R (R Z1374 u89 89) u123 123),(R (R Z1904 u69 69) u117 117),(R (R Z2592 u113 113) u122 122)⟩⟩,⟨⟨⟨Z88,(R u53 Z2762 53),Z88,Z88⟩,⟨Z931,(R Z3963 u48 48),Z931,Z931⟩,Z1526,Z2128⟩,⟨⟨(R u1 Z373 1),Z2902,(R u1 Z373 1),(R u1 Z373 1)⟩,⟨(R u6 Z1073 6),Z4042,(R u6 Z1073 6),(R u6 Z1073 6)⟩,Z1637,(R (R Z2300 u61 61) u173 173)⟩,⟨⟨Z599,Z3380,Z599,Z599⟩,⟨(R u57 Z1223 57),Z4128,(R u57 Z1223 57),(R u57 Z1223 57)⟩,Z1784,Z2466⟩,⟨⟨(R Z761 u48 48),Z3668,(R Z761 u48 48),(R Z761 u48 48)⟩,(R u60 Z1390 60),(R u70 Z1941 70),Z2639⟩⟩,⟨⟨⟨(R u6 Z255 6),(R Z2800 u117 117),(R u6 Z255 6),(R u6 Z255 6)⟩,⟨Z963,Z3985,Z963,Z963⟩,Z1545,(R Z2169 u122 122)⟩,⟨⟨Z433,(R (R u125 (R Z3155 u117 117) 125) u127 127),Z433,Z433⟩,⟨Z1110,Z4064,Z1110,Z1110⟩,Z1693,Z2346⟩,⟨⟨Z633,Z3445,Z633,Z633⟩,⟨(R (R Z1292 u58 58) u154 154),Z4163,(R (R Z1292 u58 58) u154 154),(R (R Z1292 u58 58) u154 154)⟩,(R Z1824 u164 164),Z2485⟩,⟨⟨(R Z814 u145 145),Z3757,(R Z814 u145 145),(R Z814 u145 145)⟩,Z1430,(R u7 Z1977 7),Z2657⟩⟩,⟨⟨⟨(R u70 (R Z280 u69 69) 70),(R u53 Z2819 53),(R u70 (R Z280 u69 69) 70),(R u70 (R Z280 u69 69) 70)⟩,⟨Z986,Z4001,Z986,Z986⟩,(R Z1583 u127 127),(R (R Z2219 u105 105) u123 123)⟩,⟨⟨Z477,(R (R (R u63 (R (R Z3232 u59 59) u61 61) 63) u64 64) u191 191),Z477,Z477⟩,⟨(R u71 Z1150 71),Z4083,(R u71 Z1150 71),(R u71 Z1150 71)⟩,Z1722,Z2369⟩,⟨⟨(R u70 Z673 70),Z3519,(R u70 Z673 70),(R u70 Z673 70)⟩,Z1334,Z1849,Z2554⟩,⟨⟨(R Z871 u2 2),Z3916,(R Z871 u2 2),(R Z871 u2 2)⟩,Z1482,(R Z2033 u48 48),Z2685⟩⟩⟩,⟨⟨⟨⟨(R u65 Z23 65),(R (R (R u53 Z2724 53) u61 61) u181 181),(R u65 Z23 65),(R u65 Z23 65)⟩,⟨Z905,Z3951,Z905,Z905⟩,Z1509,(R u57 Z2074 57)⟩,⟨⟨(R u71 (R Z314 u69 69) 71),(R (R Z2885 u64 64) u184 184),(R u71 (R Z314 u69 69) 71),(R u71 (R Z314 u69 69) 71)⟩,⟨Z1041,(R Z4028 u76 76),Z1041,Z1041⟩,Z1624,(R (R Z2274 u76 76) u124 124)⟩,⟨⟨Z530,Z3325,Z530,Z530⟩,⟨Z1194,Z4111,Z1194,Z1194⟩,Z1763,Z2413⟩,⟨⟨(R u71 Z720 71),Z3633,(R u71 Z720 71),(R u71 Z720 71)⟩,Z1378,(R u6 Z1914 6),Z2606⟩⟩,⟨⟨⟨(R u7 (R u1 Z101 1) 7),Z2767,(R u7 (R u1 Z101 1) 7),(R u7 (R u1 Z101 1) 7)⟩,⟨Z939,Z3967,Z939,Z939⟩,Z1531,(R (R Z2141 u58 58) u170 170)⟩,⟨⟨(R u1 Z382 1),Z2907,(R u1 Z382 1),(R u1 Z382 1)⟩,⟨(R Z1079 u150 150),Z4049,(R Z1079 u150 150),(R Z1079 u150 150)⟩,(R u1 Z1644 1),(R u125 Z2310 125)⟩,⟨⟨(R Z605 u5 5),Z3386,(R Z605 u5 5),(R Z605 u5 5)⟩,⟨(R u57 Z1231 57),Z4134,(R u57 Z1231 57),(R u57 Z1231 57)⟩,Z1795,Z2471⟩,⟨⟨Z775,Z3691,Z775,Z775⟩,(R u60 Z1394 60),(R u70 Z1949 70),(R (R Z2644 u113 113) u123 123)⟩⟩,⟨⟨⟨(R u6 Z262 6),(R Z2804 u117 117),(R u6 Z262 6),(R u6 Z262 6)⟩,⟨(R Z974 u148 148),Z3989,(R Z974 u148 148),(R Z974 u148 148)⟩,(R u63 Z1550 63),Z2183⟩,⟨⟨(R Z442 u2 2),(R (R (R (R Z3180 u58 58) u61 61) u64 64) u190 190),(R Z442 u2 2),(R Z442 u2 2)⟩,⟨(R u7 Z1120 7),Z4068,(R u7 Z1120 7),(R u7 Z1120 7)⟩,Z1699,(R Z2353 u48 48)⟩,⟨⟨(R u6 Z642 6),Z3471,(R u6 Z642 6),(R u6 Z642 6)⟩,Z1306,Z1828,(R u57 (R u53 Z2493 53) 57)⟩,⟨⟨(R (R Z840 u89 89) u113 113),Z3866,(R (R Z840 u89 89) u113 113),(R (R Z840 u89 89) u113 113)⟩,Z1440,(R u71 Z1993 71),(R u60 Z2662 60)⟩⟩,⟨⟨⟨(R u7 Z292 7),(R u63 Z2824 63),(R u7 Z292 7),(R u7 Z292 7)⟩,⟨Z995,Z4007,Z995,Z995⟩,Z1589,Z2223⟩,⟨⟨Z484,(R (R u63 (R (R Z3237 u59 59) u61 61) 63) u191 191),Z484,Z484⟩,⟨(R u71 Z1156 71),Z4090,(R u71 Z1156 71),(R u71 Z1156 71)⟩,Z1730,Z2377⟩,⟨⟨(R u70 Z679 70),Z3546,(R u70 Z679 70),(R u70 Z679 70)⟩,(R (R Z1345 u59 59) u155 155),Z1857,(R (R Z2563 u58 58) u178 178)⟩,⟨⟨Z876,(R Z3924 u48 48),Z876,Z876⟩,Z1486,Z2039,(R Z2694 u124 124)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z31 65),(R u53 Z2754 53),(R u65 Z31 65),(R u65 Z31 65)⟩,⟨Z916,Z3955,Z916,Z916⟩,Z1513,(R u57 Z2081 57)⟩,⟨⟨(R u7 (R u6 Z318 6) 7),Z2890,(R u7 (R u6 Z318 6) 7),(R u7 (R u6 Z318 6) 7)⟩,⟨(R (R Z1056 u69 69) u117 117),Z4034,(R (R Z1056 u69 69) u117 117),(R (R Z1056 u69 69) u117 117)⟩,Z1628,Z2278⟩,⟨⟨(R Z549 u140 140),Z3351,(R Z549 u140 140),(R Z549 u140 140)⟩,⟨Z1202,Z4116,Z1202,Z1202⟩,Z1772,(R Z2429 u127 127)⟩,⟨⟨(R u71 Z727 71),Z3641,(R u71 Z727 71),(R u71 Z727 71)⟩,(R u60 Z1382 60),(R u6 Z1921 6),(R (R Z2615 u59 59) u179 179)⟩⟩,⟨⟨⟨(R u71 (R u65 Z127 65) 71),Z2779,(R u71 (R u65 Z127 65) 71),(R u71 (R u65 Z127 65) 71)⟩,⟨Z948,Z3975,Z948,Z948⟩,Z1535,Z2156⟩,⟨⟨(R u65 Z399 65),Z2911,(R u65 Z399 65),(R u65 Z399 65)⟩,⟨(R u70 Z1093 70),Z4053,(R u70 Z1093 70),(R u70 Z1093 70)⟩,(R u1 Z1653 1),(R u125 Z2322 125)⟩,⟨⟨Z612,Z3413,Z612,Z612⟩,⟨Z1237,(R Z4141 u48 48),Z1237,Z1237⟩,Z1803,Z2475⟩,⟨⟨Z792,Z3743,Z792,Z792⟩,Z1406,Z1958,Z2648⟩⟩,⟨⟨⟨(R u70 Z272 70),(R u53 Z2810 53),(R u70 Z272 70),(R u70 Z272 70)⟩,⟨Z978,Z3993,Z978,Z978⟩,Z1561,(R (R Z2193 u59 59) u171 171)⟩,⟨⟨Z454,(R u125 Z3186 125),Z454,Z454⟩,⟨(R u7 Z1127 7),Z4073,(R u7 Z1127 7),(R u7 Z1127 7)⟩,Z1707,Z2358⟩,⟨⟨(R u6 Z650 6),Z3489,(R u6 Z650 6),(R u6 Z650 6)⟩,(R Z1316 u89 89),Z1836,(R u57 Z2502 57)⟩,⟨⟨Z854,Z3901,Z854,Z854⟩,(R (R Z1452 u61 61) u157 157),(R u71 Z2000 71),Z2666⟩⟩,⟨⟨⟨(R u7 Z296 7),(R (R Z2854 u117 117) u127 127),(R u7 Z296 7),(R u7 Z296 7)⟩,⟨Z1000,(R Z4015 u76 76),Z1000,Z1000⟩,(R (R Z1610 u64 64) u160 160),(R u60 Z2231 60)⟩,⟨⟨Z496,Z3310,Z496,Z496⟩,⟨Z1170,(R Z4094 u48 48),Z1170,Z1170⟩,Z1741,Z2382⟩,⟨⟨(R u7 Z691 7),Z3557,(R u7 Z691 7),(R u7 Z691 7)⟩,Z1353,(R Z1874 u5 5),Z2579⟩,⟨⟨Z884,Z3936,Z884,Z884⟩,Z1491,Z2045,(R Z2699 u124 124)⟩⟩⟩,⟨⟨⟨⟨(R u70 (R u65 Z62 65) 70),(R u53 Z2758 53),(R u70 (R u65 Z62 65) 70),(R u70 (R u65 Z62 65) 70)⟩,⟨Z925,Z3959,Z925,Z925⟩,Z1520,Z2119⟩,⟨⟨(R u71 (R u70 Z344 70) 71),Z2896,(R u71 (R u70 Z344 70) 71),(R u71 (R u70 Z344 70) 71)⟩,⟨(R u6 Z1065 6),Z4038,(R u6 Z1065 6),(R u6 Z1065 6)⟩,Z1633,Z2287⟩,⟨⟨(R Z553 u140 140),Z3373,(R Z553 u140 140),(R Z553 u140 140)⟩,⟨Z1212,Z4123,Z1212,Z1212⟩,Z1777,(R Z2434 u127 127)⟩,⟨⟨Z735,Z3651,Z735,Z735⟩,Z1386,(R Z1926 u166 166),(R (R Z2620 u59 59) u179 179)⟩⟩,⟨⟨⟨(R Z163 u2 2),Z2793,(R Z163 u2 2),(R Z163 u2 2)⟩,⟨Z952,Z3981,Z952,Z952⟩,Z1540,(R Z2165 u105 105)⟩,⟨⟨Z424,(R (R (R (R (R u57 Z2929 57) u58 58) u59 59) u61 61) u185 185),Z424,Z424⟩,⟨(R u70 Z1100 70),Z4057,(R u70 Z1100 70),(R u70 Z1100 70)⟩,(R u65 Z1670 65),Z2335⟩,⟨⟨(R Z627 u69 69),Z3425,(R Z627 u69 69),(R Z627 u69 69)⟩,⟨Z1277,Z4149,Z1277,Z1277⟩,(R Z1820 u164 164),Z2480⟩,⟨⟨(R u1 Z802 1),Z3752,(R u1 Z802 1),(R u1 Z802 1)⟩,(R (R Z1426 u76 76) u124 124),(R u7 Z1971 7),(R u60 Z2652 60)⟩⟩,⟨⟨⟨(R u70 Z276 70),(R u63 Z2814 63),(R u70 Z276 70),(R u70 Z276 70)⟩,⟨Z982,Z3997,Z982,Z982⟩,Z1566,Z2203⟩,⟨⟨(R Z469 u76 76),(R u125 Z3193 125),(R Z469 u76 76),(R Z469 u76 76)⟩,⟨(R u71 Z1142 71),Z4079,(R u71 Z1142 71),(R u71 Z1142 71)⟩,(R Z1717 u2 2),Z2362⟩,⟨⟨(R u70 Z664 70),Z3500,(R u70 Z664 70),(R u70 Z664 70)⟩,(R (R Z1320 u89 89) u122 122),Z1842,Z2541⟩,⟨⟨Z863,Z3908,Z863,Z863⟩,(R u125 Z1469 125),Z2005,Z2677⟩⟩,⟨⟨⟨(R u71 Z302 71),Z2860,(R u71 Z302 71),(R u71 Z302 71)⟩,⟨Z1004,(R Z4019 u76 76),Z1004,Z1004⟩,Z1616,(R u60 Z2239 60)⟩,⟨⟨Z516,(R (R Z3315 u124 124) u127 127),Z516,Z516⟩,⟨Z1178,Z4100,Z1178,Z1178⟩,Z1745,(R u63 Z2396 63)⟩,⟨⟨(R u7 Z700 7),Z3602,(R u7 Z700 7),(R u7 Z700 7)⟩,(R (R Z1370 u89 89) u123 123),Z1889,(R (R Z2588 u113 113) u122 122)⟩,⟨⟨Z894,(R Z3943 u76 76),Z894,Z894⟩,Z1496,Z2054,(R u53 Z2706 53)⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p2438095 ok2438095)
