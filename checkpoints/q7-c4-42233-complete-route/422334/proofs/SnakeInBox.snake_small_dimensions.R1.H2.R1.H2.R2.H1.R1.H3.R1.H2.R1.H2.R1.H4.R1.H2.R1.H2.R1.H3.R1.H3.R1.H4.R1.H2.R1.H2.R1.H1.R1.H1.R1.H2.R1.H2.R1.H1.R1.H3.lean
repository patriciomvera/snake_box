import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H3_R1_H3_R1_H4_R1_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H2_R1_H1_R1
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
private def s1835598 : Store4 := (node (node (node (node (node (node (lf 286739) (lf 3277145) (lf 286739) (lf 286739)) (lf 1417261) (lf 110514274869385) (lf 61029942616163)) (node (node (lf 30238650343447) (lf 123155503644696) (lf 30238650343447) (lf 30238650343447)) (lf 1532051) (lf 16040845519) (lf 1135037413930401964)) (node (node (lf 10805813397) (lf 131954281152576) (lf 10805813397) (lf 10805813397)) (lf 12550758555) (lf 48934106505241) (lf 139104060407996)) (node (lf 98967322140834) (lf 11806208975238779568176) (lf 121510733455517) (lf 3162407))) (node (node (node (lf 147339658756124) (lf 3408231) (lf 147339658756124) (lf 147339658756124)) (lf 15906218149) (lf 12175328513094859710530) (lf 1908841)) (node (node (lf 963870386017198226) (lf 126455112319016) (lf 963870386017198226) (lf 963870386017198226)) (lf 1396149973103861798) (lf 1080987069898670280) (lf 132507192090799)) (node (node (lf 10805829783) (lf 128657088397396) (lf 10805829783) (lf 10805829783)) (lf 68723839311901) (lf 15101272277) (lf 3187075)) (node (lf 127005338427555) (lf 13356277955) (lf 53332690001999) (lf 3506485))) (node (node (node (lf 1812127763) (lf 3506545) (lf 1812127763) (lf 1812127763)) (lf 12819226795) (lf 7315529805) (lf 59930565173291)) (node (node (lf 7969822190145161576596) (lf 138550545711156) (lf 7969822190145161576596) (lf 7969822190145161576596)) (lf 31339772715033) (lf 102762974708232082422267924) (lf 13577312605488242360368)) (node (node (lf 53330676293661) (lf 1835104) (lf 53330676293661) (lf 53330676293661)) (lf 7084401006900703232156) (lf 122610379350219) (lf 3260685)) (node (lf 97318121824421) (lf 1630279) (lf 122610245099679) (lf 3408193))) (node (node (node (lf 46732801187861) (lf 3359103) (lf 46732801187861) (lf 46732801187861)) (lf 106114751783085) (lf 5436465223) (lf 68727060930667)) (node (node (lf 981886983818403986) (lf 117660227125306) (lf 981886983818403986) (lf 981886983818403986)) (lf 12416622745) (lf 12617996333166656798742) (lf 1908953)) (node (lf 6644129827) (lf 4228309023) (lf 68725718605853) (lf 3375385)) (node (lf 1400875) (lf 118211393151171) (lf 12986944727638820388896) (lf 3195211)))) (node (node (node (node (lf 1597587) (lf 3490139) (lf 1597587) (lf 1597587)) (lf 7315267629) (lf 128107668906181) (lf 13208364209916567371814)) (node (node (lf 47832447049751) (lf 131951596797976) (lf 47832447049751) (lf 47832447049751)) (lf 11363716799950966136868) (lf 62128917192783) (lf 7584211051)) (node (node (lf 14832607389) (lf 119860189937736) (lf 14832607389) (lf 14832607389)) (lf 35738222026797) (lf 53332287234073) (lf 25636356158)) (node (lf 30239724216359) (lf 11806208974138999439392) (lf 139103322218709) (lf 3424553))) (node (node (node (lf 13691617436) (lf 3391851) (lf 13691617436) (lf 13691617436)) (lf 3288719399) (lf 129207314784459) (lf 62129453998121)) (node (node (lf 84628054252200188107210760) (lf 100067638165556) (lf 84628054252200188107210760) (lf 84628054252200188107210760)) (lf 1396149973036613654) (lf 5704933443) (lf 131407411994799)) (node (node (lf 12819095707) (lf 123159664394326) (lf 12819095707) (lf 12819095707)) (lf 106115557187765) (lf 14564368537) (lf 3260675)) (node (lf 1035927981531652258) (lf 1613893) (lf 6510338079) (lf 3424567))) (node (node (node (lf 10403094675) (lf 3506547) (lf 10403094675) (lf 10403094675)) (lf 16040583343) (lf 14027432139) (lf 13355938164705535475754)) (node (node (lf 1269787) (lf 116560447045686) (lf 1269787) (lf 1269787)) (lf 35737953443865) (lf 121510599237781) (lf 16175194321)) (node (node (lf 106113677910173) (lf 138553498501216) (lf 106113677910173) (lf 106113677910173)) (lf 9298023808193998979228) (lf 122060556427466) (lf 3211535)) (node (lf 101716705222823) (lf 56630687899719) (lf 1008928926440472734) (lf 3547567))) (node (node (node (lf 117108257235091) (lf 3473791) (lf 117108257235091) (lf 117108257235091)) (lf 132504104607917) (lf 7449731147) (lf 68726792478765)) (node (node (lf 4093878299) (lf 126456320278586) (lf 4093878299) (lf 4093878299)) (lf 7084382990303170461848) (lf 119311441649815) (lf 15571026104)) (node (lf 1368227) (lf 106115691372703) (lf 68725987057741) (lf 3162395)) (node (lf 58827831894059) (lf 963883583378350274) (lf 15101321377) (lf 3342673)))) (node (node (node (node (lf 145140366901257) (lf 3375457) (lf 145140366901257) (lf 145140366901257)) (lf 11879686315) (lf 8560262138234951729288) (lf 131407277777095)) (node (node (lf 100615985504407) (lf 102265856147496) (lf 100615985504407) (lf 100615985504407)) (lf 12416622741) (lf 62128917192777) (lf 7449960551)) (node (node (lf 4228128799) (lf 128656283091016) (lf 4228128799) (lf 4228128799)) (lf 33539064504349) (lf 14564384981) (lf 2072817)) (node (lf 56628540203047) (lf 7121298999747529801888) (lf 9298167940976811344076) (lf 3195179))) (node (node (node (lf 148439304618014) (lf 3342701) (lf 148439304618014) (lf 148439304618014)) (lf 4228243495) (lf 129207314768067) (lf 15638257833)) (node (node (lf 101715094462613) (lf 116560312827956) (lf 101715094462613) (lf 101715094462613)) (lf 12282290327) (lf 5839151123) (lf 1080995317645164718)) (node (node (lf 14966841503) (lf 131955757547606) (lf 14966841503) (lf 14966841503)) (lf 103916399665309) (lf 8265118743802991411352) (lf 3482023)) (node (lf 31339370061861) (lf 1459208065542299714) (lf 6376054863) (lf 3359035))) (node (node (node (lf 1269907) (lf 3219847) (lf 1269907) (lf 1269907)) (lf 62125695688745) (lf 14027432133) (lf 130307900137643)) (node (node (lf 10404368998033204142098) (lf 1490998) (lf 10404368998033204142098) (lf 10404368998033204142098)) (lf 101717107875993) (lf 120960776315028) (lf 8892402629997261095088)) (node (node (lf 1008911880453079196) (lf 2064508) (lf 1008911880453079196) (lf 1008911880453079196)) (lf 35738356211743) (lf 122060489179290) (lf 3326223)) (node (lf 101716705222793) (lf 12027664488512367419458) (lf 53332690018385) (lf 3342661))) (node (node (node (lf 117108525703317) (lf 98966247473176) (lf 117108525703317) (lf 117108525703317)) (lf 1499317) (lf 14027448519) (lf 13429788191944845393964)) (node (node (lf 6241394717) (lf 109964048269376) (lf 6241394717) (lf 6241394717)) (lf 1414163272302936090) (lf 118761685827734) (lf 68726792364093)) (node (lf 29140078370853) (lf 864796144299327646) (lf 105180088500219139439820828) (lf 3522845)) (node (lf 102815948431523) (lf 1646665) (lf 8302034753247350751392) (lf 3490133)))) (node (node (node (node (lf 13423149193) (lf 3514795) (lf 13423149193) (lf 13423149193)) (lf 11879686309) (lf 58829040083011) (lf 130857454854310)) (node (node (lf 118209782145171) (lf 117659019165736) (lf 118209782145171) (lf 118209782145171)) (lf 846777897163456660) (lf 132505178595529) (lf 7449927727)) (node (node (lf 6375596059) (lf 119860995244116) (lf 6375596059) (lf 6375596059)) (lf 35738221977645) (lf 14564384969) (lf 1974465)) (node (lf 100617059377319) (lf 5033746499) (lf 1826911) (lf 3375413))) (node (node (node (lf 13825851550) (lf 3408241) (lf 13825851550) (lf 13825851550)) (lf 11879702695) (lf 5436448843) (lf 15638012073)) (node (node (lf 119307817394325) (lf 1474612) (lf 119307817394325) (lf 119307817394325)) (lf 31339772813353) (lf 51132995624981) (lf 62129454063665)) (node (node (lf 53328528793625) (lf 126458467762266) (lf 53328528793625) (lf 53328528793625)) (lf 106115557138589) (lf 12765570287955625000986) (lf 3227913)) (node (lf 89464347790445215167578120) (lf 112163609419970) (lf 123710025195679) (lf 3522875))) (node (node (node (lf 46732801122323) (lf 3441021) (lf 46732801122323) (lf 46732801122323)) (lf 62126769446957) (lf 15906611405) (lf 1071986469458493610)) (node (node (lf 120409073901723) (lf 138550679928886) (lf 120409073901723) (lf 120409073901723)) (lf 106115288703129) (lf 47834326425623) (lf 203417436569682)) (node (node (lf 2885984291) (lf 131957099724906) (lf 2885984291) (lf 2885984291)) (lf 4228341815) (lf 68725987057755) (lf 3277077)) (node (lf 8560081976655523119240) (lf 127007083520195) (lf 12986944728738600517712) (lf 3424585))) (node (node (node (lf 954848893111279762) (lf 109961363914776) (lf 954848893111279762) (lf 954848893111279762)) (lf 1532087) (lf 14966972619) (lf 139104127639725)) (node (node (lf 10805813403) (lf 123158187999296) (lf 10805813403) (lf 10805813403)) (lf 103916399583387) (lf 48934106603593) (lf 1711436585126035516)) (node (lf 99517145063587) (lf 1581121) (lf 139103322218715) (lf 3178789)) (node (lf 129205167022243) (lf 99135754527527676485877768) (lf 7181459523) (lf 3473751))))) (node (node (node (node (node (lf 548883) (lf 3359067) (lf 548883) (lf 548883)) (lf 3020251173) (lf 119310502125705) (lf 57731273482279)) (node (node (lf 47830836387863) (lf 1245208) (lf 47830836387863) (lf 47830836387863)) (lf 837769598329962642) (lf 8781650092566125297862) (lf 1135039063399170220)) (node (node (lf 14832378013) (lf 138551351017536) (lf 14832378013) (lf 14832378013)) (lf 855787295844155546) (lf 53332287332425) (lf 7449862207)) (node (lf 98967590576290) (lf 11806208975238779568160) (lf 139103053766861) (lf 3211559))) (node (node (node (lf 1417373) (lf 3424615) (lf 1417373) (lf 1417373)) (lf 15906349229) (lf 12175328519692063703115) (lf 62129454243913)) (node (node (lf 963870386419851410) (lf 128654135607336) (lf 963870386419851410) (lf 963870386419851410)) (lf 1396149973103861782) (lf 1080987069898653896) (lf 132507192058063)) (node (node (lf 12819112095) (lf 131955623329876) (lf 12819112095) (lf 12819112095)) (lf 68723570810925) (lf 123709622493337) (lf 3195139)) (node (lf 127005875364007) (lf 13624713411) (lf 6510338135) (lf 3522869))) (node (node (node (lf 5570256915) (lf 3359091) (lf 5570256915) (lf 5570256915)) (lf 16040452267) (lf 6241755205) (lf 61030076801099)) (node (node (lf 7969822186296669536392) (lf 102266795671606) (lf 7969822186296669536392) (lf 7969822186296669536392)) (lf 35737953542185) (lf 102762974726246480931749908) (lf 13577312604388730732592)) (node (node (lf 53330676293657) (lf 126458870415456) (lf 53330676293657) (lf 53330676293657)) (lf 9298023808194401697964) (lf 122610379350171) (lf 3293453)) (node (lf 101716168335525) (lf 47833655337027) (lf 1008928926708973774) (lf 3440961))) (node (node (node (lf 10182836931263069331474) (lf 3383707) (lf 10182836931263069331474) (lf 10182836931263069331474)) (lf 106114751783081) (lf 6376005711) (lf 62129722712141)) (node (node (lf 1286173) (lf 119859250413626) (lf 1286173) (lf 1286173)) (lf 12953526441) (lf 12617996332616565440534) (lf 1908921)) (node (lf 11476967587) (lf 106115691405487) (lf 53332555767885) (lf 3424537)) (node (lf 32438747504683) (lf 127007486173379) (lf 15101321437) (lf 3260747)))) (node (node (node (node (lf 1597603) (lf 3277149) (lf 1597603) (lf 1597603)) (lf 4094009381) (lf 128106595131529) (lf 13208337187768711561254)) (node (node (lf 10256632915856673923090) (lf 138548666662936) (lf 10256632915856673923090) (lf 10256632915856673923090)) (lf 11363716799950966136852) (lf 53331750395977) (lf 7584211047)) (node (node (lf 8117414157133615939732) (lf 123158724870216) (lf 8117414157133615939732) (lf 8117414157133615939732)) (lf 35738222026781) (lf 12691760790363645214744) (lf 210014103650366)) (node (lf 56628003282983) (lf 12953575601) (lf 123709890928797) (lf 3457321))) (node (node (node (lf 385055) (lf 3457387) (lf 385055) (lf 385055)) (lf 7449485359) (lf 120410416439491) (lf 16175145191)) (node (node (lf 84628054252200188107194376) (lf 102266661453876) (lf 84628054252200188107194376) (lf 84628054252200188107194376)) (lf 12416639127) (lf 5704933395) (lf 1080995317913796814)) (node (node (lf 14966579355) (lf 1753174) (lf 14966579355) (lf 14966579355)) (lf 106115557187757) (lf 15101272265) (lf 3326211)) (node (lf 1384489) (lf 42336097181763) (lf 6376087639) (lf 3473719))) (node (node (node (lf 1220755) (lf 3252619) (lf 1220755) (lf 1220755)) (lf 8781505959783715651750) (lf 13758980293) (lf 13355938164155175485482)) (node (node (lf 50031738724379) (lf 117659958689846) (lf 50031738724379) (lf 50031738724379)) (lf 12416639157) (lf 119311307415701) (lf 16175194289)) (node (node (lf 106113677910169) (lf 1884262) (lf 106113677910169) (lf 106113677910169)) (lf 1564735) (lf 122060556427418) (lf 3244303)) (node (lf 101716168335497) (lf 47834057990211) (lf 1843297) (lf 3178821))) (node (node (node (lf 117108525670547) (lf 3506559) (lf 117108525670547) (lf 117108525670547)) (lf 132504104607913) (lf 7449731143) (lf 68727060930637)) (node (node (lf 6241361947) (lf 128655343566906) (lf 6241361947) (lf 6241361947)) (lf 1531963) (lf 122609976533143) (lf 2072701)) (node (lf 1400995) (lf 105015911309487) (lf 68725987057693) (lf 3195163)) (node (lf 58827831861283) (lf 1035941177416278210) (lf 15101305049) (lf 3375445)))) (node (node (node (node (lf 110512261243017) (lf 3408225) (lf 110512261243017) (lf 110512261243017)) (lf 11611234469) (lf 8560262142083443769480) (lf 128108608413863)) (node (node (lf 118208171548823) (lf 105564391079976) (lf 118208171548823) (lf 118208171548823)) (lf 12685058197) (lf 12396644407632502292552) (lf 7449960527)) (node (node (lf 6375612447) (lf 131954818023496) (lf 6375612447) (lf 6375612447)) (lf 68723570860085) (lf 119311441764505) (lf 2072801)) (node (lf 10847144907794660253730) (lf 1597507) (lf 9298167940976811344028) (lf 3260715))) (node (node (node (lf 1433759) (lf 3285391) (lf 1433759) (lf 1433759)) (lf 7449468967) (lf 981897982156300482) (lf 128108608430249)) (node (node (lf 101715094462601) (lf 117659824472116) (lf 101715094462601) (lf 101715094462601)) (lf 855785096552431766) (lf 6107586627) (lf 1974385)) (node (node (lf 8191210140627843104918) (lf 138552827412566) (lf 8191210140627843104918) (lf 8191210140627843104918)) (lf 139100906021037) (lf 1794139) (lf 3514795)) (node (lf 31338833158153) (lf 117111478853827) (lf 6376054815) (lf 3391803))) (node (node (node (lf 1220629) (lf 3375485) (lf 1220629) (lf 1220629)) (lf 62126769446959) (lf 14832771277) (lf 131407411765419)) (node (node (lf 102815008792731) (lf 126456051843126) (lf 102815008792731) (lf 102815008792731)) (lf 12416639145) (lf 118761551593620) (lf 958563)) (node (node (lf 1008911880453079192) (lf 128658296356966) (lf 1008911880453079192) (lf 1008911880453079192)) (lf 4362592311) (lf 1810525) (lf 3424531)) (node (lf 128104984289417) (lf 12027736546106405347394) (lf 53332555800657) (lf 3162439))) (node (node (node (lf 117110136316053) (lf 100065759117336) (lf 117110136316053) (lf 117110136316053)) (lf 1532085) (lf 14966989007) (lf 132507057873101)) (node (node (lf 4093878293) (lf 116561118134336) (lf 4093878293) (lf 4093878293)) (lf 12819341499) (lf 122060220711062) (lf 1711436585663037532)) (node (lf 1315075283132653602) (lf 864796144299262110) (lf 105181121531399715726917660) (lf 3178785)) (node (lf 129204227498147) (lf 44535120453701) (lf 7181492323) (lf 3359063)))) (node (node (node (node (lf 368669) (lf 3539297) (lf 368669) (lf 368669)) (lf 12685025453) (lf 58829979623499) (lf 127558852591782)) (node (node (lf 118209782210711) (lf 119858042454056) (lf 118209782210711) (lf 118209782210711)) (lf 1499191) (lf 132505178579145) (lf 110620845065368920025317422)) (node (node (lf 4228112407) (lf 123159530176596) (lf 4228112407) (lf 4228112407)) (lf 35738221977629) (lf 119311441666201) (lf 1843393)) (node (lf 127005338443943) (lf 5570617411) (lf 53332690034775) (lf 3391797))) (node (node (node (lf 1543675923) (lf 3441009) (lf 1543675923) (lf 1543675923)) (lf 12819243183) (lf 5167996997) (lf 1080992019110232232)) (node (node (lf 119309428007061) (lf 126455917625396) (lf 119309428007061) (lf 119309428007061)) (lf 31339772813337) (lf 102762974726248130400632900) (lf 13577312605488510992464)) (node (node (lf 53330676293663) (lf 128657491050586) (lf 53330676293663) (lf 53330676293663)) (lf 139101174472861) (lf 12765570287955624935450) (lf 3178765)) (node (lf 89464347826474012186542088) (lf 116561655931074) (lf 123710025162959) (lf 3277117))) (node (node (node (lf 29139004497941) (lf 3473789) (lf 29139004497941) (lf 29139004497941)) (lf 62126769446953) (lf 8707854109071898132676) (lf 129758144315562)) (node (node (lf 120409073868947) (lf 105565599039546) (lf 120409073868947) (lf 120409073868947)) (lf 12953526453) (lf 12617996333166656897094) (lf 8389566549)) (node (node (lf 6644080675) (lf 138554169589866) (lf 6644080675) (lf 6644080675)) (lf 4228341807) (lf 53332555816989) (lf 3211543)) (node (lf 8560118005452542083208) (lf 118211393167559) (lf 12986944728738600517664) (lf 3457353))) (node (node (node (lf 954862087250813074) (lf 116558433779736) (lf 954862087250813074) (lf 954862087250813074)) (lf 1499299) (lf 16040714443) (lf 1135039063399416012)) (node (node (lf 10537361557) (lf 1572928) (lf 10537361557) (lf 10537361557)) (lf 12819325099) (lf 48934106603545) (lf 14020088509751603462204)) (node (lf 99517413499043) (lf 35738356162593) (lf 123709890977949) (lf 3195173)) (node (lf 837765199746654370) (lf 99135754527527676485861384) (lf 7181459491) (lf 3490135))))) (node (node (node (node (node (lf 141841429446674) (lf 3391835) (lf 141841429446674) (lf 141841429446674)) (lf 7315234859) (lf 128106595147913) (lf 61029808365607)) (node (node (lf 47832447000599) (lf 126454038577176) (lf 47832447000599) (lf 47832447000599)) (lf 1482805) (lf 1712209) (lf 1957999)) (node (node (lf 12684861589) (lf 116561655005256) (lf 12684861589) (lf 12684861589)) (lf 1548349) (lf 53332287332377) (lf 25636487262)) (node (lf 1368103) (lf 11806208975238779502624) (lf 139103053766813) (lf 3227943))) (node (node (node (lf 1679517) (lf 3457383) (lf 1679517) (lf 1679517)) (lf 8707709976289488486564) (lf 120410282221763) (lf 62129454243881)) (node (node (lf 1253401) (lf 131952670539816) (lf 1253401) (lf 1253401)) (lf 1396146674501730326) (lf 5839167571) (lf 132507192058031)) (node (node (lf 14966595743) (lf 138552693194836) (lf 14966595743) (lf 14966595743)) (lf 68723570810909) (lf 14564368585) (lf 3219847)) (node (lf 819750800968704162) (lf 13624729795) (lf 53332690001951) (lf 3359031))) (node (node (node (lf 10109185061857406386195) (lf 3391859) (lf 10109185061857406386195) (lf 10109185061857406386195)) (lf 12819226791) (lf 7315497029) (lf 61030076801067)) (node (node (lf 7969822190145161576584) (lf 105565330604086) (lf 7969822190145161576584) (lf 7969822190145161576584)) (lf 35737953542169) (lf 102762974726248130400518164) (lf 16175194349)) (node (node (lf 10625612834976808796184) (lf 128657893703776) (lf 10625612834976808796184) (lf 10625612834976808796184)) (lf 9298023808194401697948) (lf 121510733373595) (lf 3326221)) (node (lf 92919941079177) (lf 47834058006599) (lf 1008928926708973726) (lf 3506497))) (node (node (node (lf 10182981046451145187346) (lf 3408255) (lf 10182981046451145187346) (lf 10182981046451145187346)) (lf 106114751766697) (lf 7449747535) (lf 62129722712109)) (node (node (lf 2214830107) (lf 123157785346106) (lf 2214830107) (lf 2214830107)) (lf 12953526425) (lf 122610110881991) (lf 1777849)) (node (lf 1351843) (lf 106115691405471) (lf 68725987057749) (lf 3490073)) (node (lf 32438613270563) (lf 127008023044291) (lf 15101321433) (lf 3178833)))) (node (node (node (node (lf 13020446866) (lf 3342685) (lf 13020446866) (lf 13020446866)) (lf 7315234853) (lf 8560262142083443769540) (lf 13208364209916567142438)) (node (node (lf 10256777031044749778962) (lf 98967321215016) (lf 10256777031044749778962) (lf 10256777031044749778962)) (lf 11363716797751741415444) (lf 62127843418185) (lf 7584211023)) (node (node (lf 2214846491) (lf 1638472) (lf 2214846491) (lf 2214846491)) (lf 68723839311931) (lf 123709622509781) (lf 210014103650366)) (node (lf 56628540153895) (lf 12953559217) (lf 139103053717709) (lf 3506473))) (node (node (node (lf 647199) (lf 3195245) (lf 647199) (lf 647199)) (lf 3154468903) (lf 129206509461699) (lf 132506789404841)) (node (node (lf 88520954929301) (lf 105565196386356) (lf 88520954929301) (lf 88520954929301)) (lf 12819292327) (lf 6107619411) (lf 1080995317913796782)) (node (node (lf 12819095703) (lf 126458199326806) (lf 12819095703) (lf 12819095703)) (lf 106115557187741) (lf 15101272217) (lf 3350935)) (node (lf 26940786663461) (lf 46734143692867) (lf 6376087631) (lf 3506487))) (node (node (node (lf 10403111059) (lf 3449251) (lf 10403111059) (lf 10403111059)) (lf 1450033) (lf 14832738507) (lf 131407546245323)) (node (node (lf 50031738707987) (lf 119858981978166) (lf 50031738707987) (lf 50031738707987)) (lf 106115288719529) (lf 121510330671253) (lf 16175177961)) (node (node (lf 864779649745649816) (lf 1917034) (lf 864779649745649816) (lf 864779649745649816)) (lf 35738356244535) (lf 999920078253801626) (lf 3260687)) (node (lf 128104447402121) (lf 56630687883331) (lf 53332690051161) (lf 3195205))) (node (node (node (lf 117110136283283) (lf 3539327) (lf 117110136283283) (lf 117110136283283)) (lf 1080969475564880044) (lf 7449862223) (lf 68727060930605)) (node (node (lf 2214830101) (lf 131953878499386) (lf 2214830101) (lf 2214830101)) (lf 1414164371881812010) (lf 122060287959238) (lf 68727329366109)) (node (lf 1351717) (lf 105015911309471) (lf 68725718556749) (lf 3244315)) (node (lf 10994736874783114616866) (lf 1035945575865450695) (lf 15101304993) (lf 3391829)))) (node (node (node (node (lf 11275534473) (lf 3440993) (lf 11275534473) (lf 11275534473)) (lf 12684992683) (lf 8560262142083443753096) (lf 131407143297191)) (node (node (lf 118209782161559) (lf 109962437656616) (lf 118209782161559) (lf 118209782161559)) (lf 12148056213) (lf 12396716465226540220488) (lf 7449960495)) (node (node (lf 2080595991) (lf 138551887888456) (lf 2080595991) (lf 2080595991)) (lf 68723570860077) (lf 15101272279) (lf 2072769)) (node (lf 10847144912193109418018) (lf 4765294659) (lf 9298167940976811278492) (lf 3309867))) (node (node (node (lf 1695903) (lf 3309935) (lf 1695903) (lf 1695903)) (lf 7449600047) (lf 1053955576194228418) (lf 16175145161)) (node (node (lf 119307280507017) (lf 119858847760436) (lf 119307280507017) (lf 119307280507017)) (lf 1515577) (lf 1744981) (lf 62129856946225)) (node (node (lf 1318945) (lf 123159932829786) (lf 1318945) (lf 1318945)) (lf 139100906021021) (lf 52233044189211) (lf 3547567)) (node (lf 57728185999397) (lf 117111747289283) (lf 123710025195735) (lf 3440955))) (node (node (node (lf 29138736029715) (lf 3391869) (lf 29138736029715) (lf 29138736029715)) (lf 35737416605737) (lf 14832738501) (lf 130857723322570)) (node (node (lf 120409073885339) (lf 128655075131446) (lf 120409073885339) (lf 120409073885339)) (lf 12416639129) (lf 120960574849172) (lf 958547)) (node (node (lf 1008911880453062808) (lf 131956831289446) (lf 1008911880453062808) (lf 1008911880453062808)) (lf 4362592303) (lf 53332555817045) (lf 3195157)) (node (lf 6789194545579406164104) (lf 113812943986883) (lf 53332555800609) (lf 3227975))) (node (node (node (lf 117110136348821) (lf 102264782405656) (lf 117110136348821) (lf 117110136348821)) (lf 1482915) (lf 16040730831) (lf 132507057873069)) (node (node (lf 6241361941) (lf 117660629778496) (lf 6241361941) (lf 6241361941)) (lf 12685107371) (lf 1777753) (lf 1711436585663037500)) (node (lf 1315079681447600162) (lf 864796144030826654) (lf 123709890978005) (lf 3211553)) (node (lf 129205167038635) (lf 48933166964805) (lf 6913024067) (lf 3408215)))) (node (node (node (node (lf 630813) (lf 3195235) (lf 630813) (lf 630813)) (lf 15906250925) (lf 58829979639883) (lf 1071984270166769830)) (node (node (lf 819742003801809042) (lf 123156577386536) (lf 819742003801809042) (lf 819742003801809042)) (lf 34638441930775) (lf 1080978823360118984) (lf 132507192090855)) (node (node (lf 6375596055) (lf 1736788) (lf 6375596055) (lf 6375596055)) (lf 68723839311925) (lf 14564384921) (lf 138554573062336)) (node (lf 127005875314855) (lf 6644359235) (lf 53332690034767) (lf 3424565))) (node (node (node (lf 1812111379) (lf 3457393) (lf 1812111379) (lf 1812111379)) (lf 16040468655) (lf 7315497035) (lf 1925227)) (node (node (lf 6789122479188201341064) (lf 128654940913716) (lf 6789122479188201341064) (lf 6789122479188201341064)) (lf 35737953558569) (lf 102762089264516544363790356) (lf 13577312605488510992432)) (node (node (lf 35736342732825) (lf 131956025983066) (lf 35736342732825) (lf 35736342732825)) (lf 139100905971885) (lf 12765561280206010400794) (lf 3195149)) (node (lf 89464347826477860678582280) (lf 116561924366530) (lf 123710025162911) (lf 3350935))) (node (node (node (lf 46731190542357) (lf 3506557) (lf 46731190542357) (lf 46731190542357)) (lf 11216124835161333678124) (lf 1695823) (lf 130857655943338)) (node (node (lf 837756402579759250) (lf 109963645616186) (lf 837756402579759250) (lf 837756402579759250)) (lf 101716973658265) (lf 12617996333166656897046) (lf 8389566517)) (node (node (lf 2886000675) (lf 138554572243056) (lf 2886000675) (lf 2886000675)) (lf 4228341791) (lf 68725718605909) (lf 3227927)) (node (lf 8560118009301034123400) (lf 127007486189767) (lf 12986944728738600452128) (lf 3490121))) (node (node (node (lf 954862087519248530) (lf 117657945423896) (lf 954862087519248530) (lf 954862087519248530)) (lf 1499283) (lf 14966972615) (lf 1135039063399415980)) (node (node (lf 12684861595) (lf 126456722931776) (lf 12684861595) (lf 12684861595)) (lf 12819325083) (lf 53332287348809) (lf 16980484317)) (node (lf 99517413531813) (lf 35738222010401) (lf 121510733455565) (lf 3227941)) (node (lf 1053937981860438178) (lf 114912455614661) (lf 13060772241828601151522) (lf 3539287))))) (node (node (node (node (node (lf 1335443) (lf 3440987) (lf 1335443) (lf 1335443)) (lf 3288703013) (lf 128107132035269) (lf 13208364209916567371846)) (node (node (lf 47832446984211) (lf 128653061865496) (lf 47832446984211) (lf 47832446984211)) (lf 64325524299813) (lf 53331750412361) (lf 62129856929895)) (node (node (lf 14832345237) (lf 117661166649416) (lf 14832345237) (lf 14832345237)) (lf 35738222026805) (lf 48933972287513) (lf 25636487230)) (node (lf 30239321546787) (lf 11806208975238511067168) (lf 123709890928845) (lf 3309863))) (node (node (node (lf 1679533) (lf 3539303) (lf 1679533) (lf 1679533)) (lf 1433647) (lf 129206375243971) (lf 57731273269289)) (node (node (lf 18143619768341) (lf 138549740404776) (lf 18143619768341) (lf 18143619768341)) (lf 11437260579666835849238) (lf 6107603027) (lf 131407411994831)) (node (node (lf 10671579287) (lf 119861129461846) (lf 10671579287) (lf 10671579287)) (lf 95507501207548606221221916) (lf 119311307448473) (lf 3227907)) (node (lf 1035923583082487970) (lf 111063963566275) (lf 6510338127) (lf 3408183))) (node (node (node (lf 10134659219) (lf 3424627) (lf 10134659219) (lf 10134659219)) (lf 16040452263) (lf 7315628109) (lf 13355938164705535475786)) (node (node (lf 7969822190145161560200) (lf 109963377180726) (lf 7969822190145161560200) (lf 7969822190145161560200)) (lf 31339638497305) (lf 121510599237829) (lf 16175194345)) (node (node (lf 88521357631641) (lf 131956428636256) (lf 88521357631641) (lf 88521357631641)) (lf 9298023808194401632412) (lf 122610245001371) (lf 3162383)) (node (lf 128104447402149) (lf 56630151028807) (lf 1008928926708908190) (lf 3522881))) (node (node (node (lf 10182981059645553180693) (lf 3441023) (lf 10182981059645553180693) (lf 10182981059645553180693)) (lf 132503030833321) (lf 5302214727) (lf 68726792478797)) (node (node (lf 1946378261) (lf 1523770) (lf 1946378261) (lf 1946378261)) (lf 12416524441) (lf 122610110881943) (lf 15638143161)) (node (lf 11476983971) (lf 106115691372719) (lf 53332555767837) (lf 3522841)) (node (lf 58827831877675) (lf 127008023109831) (lf 15101321425) (lf 3211601)))) (node (node (node (node (lf 40134926082057) (lf 3318163) (lf 40134926082057) (lf 40134926082057)) (lf 7315365933) (lf 7969930299079227113608) (lf 13208364209366475784230)) (node (node (lf 118207768879251) (lf 100066832859176) (lf 118207768879251) (lf 118207768879251)) (lf 11363716799950764670996) (lf 62128917192781) (lf 7584210991)) (node (node (lf 2214846487) (lf 126457259802696) (lf 2214846487) (lf 2214846487)) (lf 33539064504365) (lf 119311441764553) (lf 210014103650366)) (node (lf 56628540137507) (lf 12953460897) (lf 139103053717661) (lf 3162411))) (node (node (node (lf 647215) (lf 3309933) (lf 647215) (lf 647215)) (lf 7449468971) (lf 129207314800843) (lf 15638257865)) (node (node (lf 84122774184073) (lf 109963242962996) (lf 84122774184073) (lf 84122774184073)) (lf 12819292311) (lf 5839151171) (lf 1080995317913600174)) (node (node (lf 14966579351) (lf 128657222615126) (lf 14966579351) (lf 14966579351)) (lf 103916399665325) (lf 14564270233) (lf 3449251)) (node (lf 31338833174565) (lf 46734412161093) (lf 6376087583) (lf 3522871))) (node (node (node (lf 1237139) (lf 3187075) (lf 1237139) (lf 1237139)) (lf 35737416622121) (lf 15906480331) (lf 131407546245291)) (node (node (lf 10404224882845128286226) (lf 123157516910646) (lf 10404224882845128286226) (lf 10404224882845128286226)) (lf 12953526455) (lf 120960776315076) (lf 16175145169)) (node (node (lf 1008894837821505688) (lf 1966192) (lf 1008894837821505688) (lf 1008894837821505688)) (lf 4362592315) (lf 120960977551514) (lf 3293455)) (node (lf 128104447385737) (lf 56630687948871) (lf 53332690051153) (lf 3227973))) (node (node (node (lf 99516339658901) (lf 92369177608216) (lf 99516339658901) (lf 99516339658901)) (lf 1080969475564880040) (lf 14027448523) (lf 13429734148749316948012)) (node (node (lf 4093911069) (lf 138550948364346) (lf 4093911069) (lf 4093911069)) (lf 1414164371881811994) (lf 122060287959190) (lf 68727329366077)) (node (lf 29139809902627) (lf 864796144299327662) (lf 68725718556701) (lf 3277083)) (node (lf 102816082665643) (lf 1035945575865442498) (lf 15101206689) (lf 3424597)))) (node (node (node (node (lf 13423018121) (lf 3490145) (lf 13423018121) (lf 13423018121)) (lf 15906218155) (lf 1663051) (lf 130857454854342)) (node (node (lf 118208171532435) (lf 116559507521576) (lf 118208171532435) (lf 118208171532435)) (lf 103915996881045) (lf 123709085573321) (lf 7449927759)) (node (node (lf 4228112411) (lf 117661971955796) (lf 4228112411) (lf 4228112411)) (lf 68723570860061) (lf 123709622509721) (lf 1974497)) (node (lf 127004935774371) (lf 6644342851) (lf 9298167940976408625308) (lf 3178801))) (node (node (node (lf 1695919) (lf 3375473) (lf 1695919) (lf 1695919)) (lf 11879702699) (lf 1053962173398221003) (lf 16175145129)) (node (node (lf 119309428007063) (lf 123157382692916) (lf 119309428007063) (lf 119309428007063)) (lf 35737953558581) (lf 48933972369429) (lf 62129856913489)) (node (node (lf 35736342749209) (lf 1785946) (lf 35736342749209) (lf 35736342749209)) (lf 106115557138605) (lf 12765570287955625001034) (lf 3383707)) (node (lf 89464347826477860678582308) (lf 117111747322053) (lf 123710025195727) (lf 3506491))) (node (node (node (lf 46730922074131) (lf 3416479) (lf 46730922074131) (lf 46730922074131)) (lf 62125695672361) (lf 15906480325) (lf 130857723322538)) (node (node (lf 120407194820755) (lf 131953610063926) (lf 120407194820755) (lf 120407194820755)) (lf 106115288703145) (lf 1761367) (lf 811091)) (node (node (lf 2617548835) (lf 138553901154406) (lf 2617548835) (lf 2617548835)) (lf 4362592287) (lf 53332555817037) (lf 3227925)) (node (lf 8560118009301034123428) (lf 118210990497987) (lf 53332555735073) (lf 3342663))) (node (node (node (lf 810733705035423890) (lf 105563317338136) (lf 810733705035423890) (lf 810733705035423890)) (lf 1482899) (lf 13893198023) (lf 139104127639757)) (node (node (lf 85837127663781805736280084) (lf 119859653066816) (lf 85837127663781805736280084) (lf 85837127663781805736280084)) (lf 12685107355) (lf 53332287348821) (lf 1711436585662906428)) (node (lf 95119098552483) (lf 860289795624386718) (lf 123709890977997) (lf 3277089)) (node (lf 129205167055019) (lf 99135754527527676485877828) (lf 6913024035) (lf 3424599)))) (node (node (node (node (lf 630829) (lf 3359079) (lf 630829) (lf 630829)) (lf 12684992677) (lf 12175256455500821782594) (lf 130857387475110)) (node (node (lf 963857191877664914) (lf 1376296) (lf 963857191877664914) (lf 963857191877664914)) (lf 31339772698647) (lf 1080987069898670284) (lf 132507192090831)) (node (node (lf 10805829787) (lf 126458065109076) (lf 10805829787) (lf 10805829787)) (lf 68723839311917) (lf 123709622493385) (lf 3162371)) (node (lf 100617059360931) (lf 6644392003) (lf 6510338139) (lf 3473717))) (node (node (node (lf 5570207763) (lf 3482023) (lf 5570207763) (lf 5570207763)) (lf 11745452199) (lf 5436448837) (lf 59930565173323)) (node (node (lf 7969714099905612644488) (lf 131953475846196) (lf 7969714099905612644488) (lf 7969714099905612644488)) (lf 35737953558553) (lf 102762974726248130400632852) (lf 13577312605488510795824)) (node (node (lf 53328528777241) (lf 138553095848026) (lf 53328528777241) (lf 53328528777241)) (lf 139100905971869) (lf 12765570287405265141786) (lf 3244301)) (node (lf 89464347826477860678565896) (lf 116561924391109) (lf 122610245099727) (lf 3375425))) (node (node (node (lf 46732801155093) (lf 3539325) (lf 46732801155093) (lf 46732801155093)) (lf 97318524526761) (lf 5436465227) (lf 1941613)) (node (node (lf 981871590655615122) (lf 116560715481146) (lf 981871590655615122) (lf 981871590655615122)) (lf 12416622761) (lf 12617969311018801217558) (lf 7852433461)) (node (lf 6644097059) (lf 4228309039) (lf 68725718605901) (lf 3277079)) (node (lf 8560118009301034107016) (lf 127008023060679) (lf 12986944728738332016672) (lf 3162443))) (node (node (node (lf 1237015) (lf 119856968712216) (lf 1237015) (lf 1237015)) (lf 1532067) (lf 16040714439) (lf 1080994218401956012)) (node (node (lf 14832345243) (lf 128655746220096) (lf 14832345243) (lf 14832345243)) (lf 105015911211163) (lf 53332287348761) (lf 16980353213)) (node (lf 94569275629730) (lf 35737953509409) (lf 139103053766869) (lf 3309861)) (node (lf 1053944579064422562) (lf 128106595147973) (lf 1892455) (lf 3178841))))))
set_option maxRecDepth 524288 in
private def p1835598 : Prog := (q (q (q (q (q (ReplayFast.packedGroup 6 0x215c42a86f496431a443824b1f890200e258ec3d709e12c6e126818503b92c661eb84ec8ec31d840544b17823e03e40a74a99802e077a40fca99103d2c5621683a6962712b448c4b118d7a1bd433ec9dd107119ee33d80270cf91f4e42787d2961f0d641774b0d92ee1c1c585c34f11892c2601280230cfd2ade36a8085156e2c021b8c12d026226d21b7c37100660dba583c859102a15ac37b80ef0bb52c161b085b30e112c0e54d89769603021428084de95ff2b3c383482390462134433870695fb0fa4238847f0da12bee2c7858d00512be62d085df08c2136a57bc025004e0d0257ac0c5080b10142784af382620dca578c4910d0e188c33086ba95df13dc52f4aed91d60c3447f4aeb857a2ba61a682a0908b211436c4ae78a221342572c12d09e52b8e004800b05051d1e427874695c30e8c21a4adf8a4a2422534c6d914d2136a56ec8b915b71b7c48e4ad98062022c3a688330ebd2b5e12d86c28fdf21343f74ad589fe29fa3b1c84d0ec52b3e56788688fb321343ec4ad38a1e25ca568c8590f520a8a3d7c7c90f5d2b3e412860694af00240268a56959b014406e4acb80120f9404e84f29593136c3038ac7904a1fe253bc4fd14ed2b16537870495871a1432a4ac1863a1b7437b483d907e20f255fc34f0e0d2af634583c91577284c3824ab9810a0afc3f98353156f29ac1514ab585462684150474b8e9600c2559c9f50bb52ac653882a2902f206440b4aaf8cc21bca556c7c107052aae00480db14ad2aa6218897f06021542553c1430fe62a9654f85da95470bd432d4aa186261bda54fca0f10212a7634587048f47217c3d1828895371aec430c8611533218c41b4a978d62195254ac073018d2a4e50e86f6952328743824a8f8bb61bdc546c9dd10252a2e16a80c4951301fc4e74a5d87822972543c095144d2a161ef862f0a32104a541c5190dd12a062828a7f8286176a53ec05f051929ee0c6860894f3140c53bc4910bb129d61a98a1714e70a84538c8670f5321343d44a6f90ce29b6426882294d71fec40c87ac94d31fd442b88449423284452c4a6784b606f2532c2e1018d298e36f8a3c8fe7021426e47378fd6021439b87f309b9298612d86bc94bf129425d4a5d8d0a181a52dc6890e09296625284be940f050c5034a57886a154252ac86d0f8f0e0c39ac7350f8d294e348860694a3168c3824a4f8286003c16480aa949b124435d4a4b89221b0a524c6910c11291e257871e948b0d341514a438aa60ea426a472390a21c8a4c1c9830061290604284de883f192c324843d083d28fe02d828a8983017c260473b8e76008251ec4a50e43017c25f471f8e421c7a51dc3c909b520d602f828a8d3700c434d874f101e20d251cc34f0e151f7e42787de868b0e8c22583bc86870d140118342946f1bdc429873710c225da51ac04f013928ce0ce81dc94470f9c5114a318c2e186c35281a4945f11541de4a2d929e2434515c629113d263e2c2898e94530f7430b4a278a2613c24d5c6a51355289613281de8fb720fc3ed4a238d46185a2f4c5e9018928861ac89fa943f1bcc50ec9c910a5286e32f86be9433168c50bc3530e1128562d189fb1427270426d47f7909a1fda508c99309b5283e43187f2932326443824a0d84b606fa505c135018911961e4860688c7118c232475184c60e42396c0310e5a1d42504c31305dd281e24885de8fdb1fb442b8812940b0e841f54a038d2e1c12500c2cb0dd11e26426878892d725ac3ce49ff92d61fba4fec19d0c3127ee2d1870893f30f7c30b49f78e0a27d64e4881093e7091401c4991932221824f8c5590bb527be3cd87c088cb1194382479b90ae1e6a4f6c5b509dd1d9640c876493d71a4430747a58f4a218c3df4769909e1da2262c639139511b6384846d0e0d12f625e86d5098927a601880d10e921dae428876a93cf10c42a749e589b611ac38244c1894a13023c5c30d0ded1cc6398878a93c71b643cc8863108527862df842f0aa1277e3b588510eb5277642b885493b7144437449d992f61e624ebc59909dd27562e084f293a71a1430c49d18aea152a3d1c7350f45273e1e084f08fe30a343d0c7f110321e824e6c8570fd9272e16f86e89393218c43049c78ab21bda3c2c84b0f09271617687b18e6e1ec24e1c3df13791f761e089bc8e671ccc3ee49c18fee213443349bf87be186a3eac84b0fa926f628784f08f2720cc3c949bb86260a224dcc1090b2a113422c865a936f0cdc01449b58a2213ba397c86110ce1cdc39787990f7e1ea41458383014e0a8a4d9c47f134d26c623f8038935f07e432e49ad832e18c430d49ab8d4600e24d4c69d0cb9269e124803892eb1b744ba49a585ee152a4d1c1ef0605268604480871339267e3d58825907e20924cec18f032225be4b7800493370554099499981b6152a4cbc085054526560c682a093271fcc4c8c7370fd5263e2c18028866b0cd44bc498d866a262e1998028931309fc4c3c28100192616214802893071d24392c0210e4a1cf24c0c6870c111c7e38f800492ff10c432d497d800a008438f884f0e7525ee43187a492f319e433b802892ef0d643834975863a1bd24b9c3df09d925c621583a692df00c439188510e9125b63a4803092d71cbc42c4969874619524b3c1970c35259604a84f092c7067430d496180e6134a4afc0fb0051) (ReplayFast.packedGroup 6 0x271660b8205138a1e62623c85910a61e743d88c3f05dd311662088f4988701841474c418a3a2f7261fcc07051601640684c3d851e12fc0b78c30987712ac02c84be93cb16c44f24a138b62284c5014c258b4e309261cc8bf0d1622ea61bc8bd0d1222fa61ac5a3181530ce4a38689128930c625484ab0e4530be0b381fa93af1e9c43282a30e1201fc4eb4c2d8b7e30ae1b38038981f0c1c6074c2984f6203a28dc0950a351d763ae84f3184f16fc01c451b8a360f7c278475d87ce00e2119c23300820bba119c2a304661d740464c2588c61762611c30711f5308634588fc983f253c344894c983b23fc344890098370b94167887298330d3c47d4c17861e05c41444c15973a176a609c5190829094635e86bb04a22e1a608c4a90bf21d32607c05f16a627bc1454c0d83e6195a605c4a509b93026042886e980f0c44030828a980b1df40b94c038516039c1774c018ed61e440f682f1007a03425ffc00f07f52ff60a285dc976f21b439a88650f66219c3ce834f060e2eda4f4c22f13d12ed601e8bb497f711e45704bf98d3a185a5fbc9430d16251a5fac5670ac61c925f9c39707612fc627884ef07ca0f842e38033034d1fc602f87f117d12fbe2b18bd297db29e44444beb892214242ec4be98a0a1c825f3c59900fe26d25f2c02110612f8e2cf893697c3124434486ba87eb003c0a180a887e70fd41f985d897bf144c5eec09509dd2f6e25987fa97b305142f04bd7860e0a2a5eac55717a7122c2ec4bd184b60e025e7c1bf037a055c0ca4bcd84b620725e5c18d14912f264ac849112211f7e21087df0e7510fe27b84a510ce21ac3f787f7087e1d325e3c8170bb11d7e34589f714f11ca6394875e978b2a7c53b4bc39786246c27c890a978713dc27e89049783129455e4bbf93821c125dec73510d92eee1e48ac89773096c1618380976f0a2c1778b530706039401e810d176b034403287570ed92ece1ac82a2976317cc3488baf8ff62eb64328704975711fc1f44ba984a21b025d3c35d06b6260a5d2c0cd12f910fe40b84db087e1762404c4f712551f2e12d8808887f0e7423084bf097601641f9843f0f951f4e087804101ca033a19dc33b12f11f2e1d887cb0fa61c7c2fb83d28ebb1d743a54ba384f6069a5d0cb6d173f1fec4324b9d828a2e6e3958776800b119c1e980050fad2e6648d89190b36245a5cbc77302892e563b5896c97271f842104b91971e24d42d58928971f167c2d18926971b134c1d084f0971711cc23e841297130d341868380970f123c2448982970b021427041a18342187a5c1cb4f0ca92e0601b847916ff197410b81fa96fb11f423c83a696f714043f94a498be629225bccb0b16e12dde1a7835911892c2e3848b6d16152dd65b688d714b623525b9c12b01b92dc646d8a1711852d7e5af894e96df00cc2e34b6d86b21c225b5c5c30902171c019812f0d6218442784b6989021ac42e2c0330b91170e2e280350b851b3636386cd0ca92d9e09780a296cb0a6413a817e8817134c26884550b2a040c063840b00312d8e5b0888f057e21ba5b0c2c9057a21ca5afc66112992d7606e854e96b7213c5acc9410ab224da5abc87f010a233242bc9270ab224a2402c85710092d564318595099d218e2698107099d215e42786f5062622dc2ac88b490a30e8c1da884a909f2a8445c484d804a037226cc4d90549212e32a82170d05212646882d51105211e21884290a820ee42674805900a1bca422c525108718bc3744833869a0af41c0482d88620e9a10bc655042e197240ec14305920e2240cc6570caa10c40b5880f84fa0032404c34d057a063415087a507012016472855911c51ef611b8b5480431ef401040058f7a0012018c80f00611d0641987408e5720cc395472990661ca23f1c8330fc51c9e42587268efb212c3be475d90961d723abc84b0ead1ce642587388bfb21442fe480390a220b23f0c8510fc11e4642887908ef721443bd475590a21d523c7c84f0f1d1e0642787808e9b21343a64045909a01123fdc85710891f2642b88048f67215c3d9474590c61d123dcc863100503de3e480f68ee31f243dc47678f921d9a3a9c81910111d3e40c87fa8db3212436c474d908e1b623a2c8430db117f640e85fc81ef1dc407b40458ea60112018c74f00611d063a6803080431d14010473f8e7e0082395c7410041001639580048e531ca400247278e4e0012397c2bb0e5d2d1636e8b44969b1b745a649eb8be627aa595c2e716552a8636e8aa093771b744dd4b3184262cc2570c44b15c12d56108826c96a7050c162838296a304242cb802706912d2e21786a70ca920fe2178482905727d42ef4829907e20aa3cec84d0f391d2642b88288e7b2d3434980310e92214439e8b4b0cd2199c0104b4f8ce619d401447478e8e00c25a6c56b064a1bda5a5c6f50de60c941918569004108ce11a823305412d261b08b478b521c225a2c05b064a0a2a3a1c021101e1d0a5a1c5ab095a136a5a0c6610de92cfe2ac89189537124454d8a50967b021415d82a514d6138259dc9dd0fe92ce650e8aae966f01fc15247238e4600123e7c84b0f9d2cd6029828a8f9b21443e64b33809203ec03e4b3182c6060a597c4850782104a596c8610d792cae009852f01892ca62ac86f290ab197c42a4b278aa6176a592c08510f52c8e4e087f290ab)) (q (ReplayFast.packedGroup 6 0xae43f384d100a60a3c0da81af036205bc1cd868b0c1a182436085f5091212442e9873f0faa1c9c62983d08737154c2688053051e05bc29984b50ee61b042e9873f0e561d5c3b7839b18ad1dce3478c4c81170c4c37a866d0cc22a842a98569169a0d741ad808b0c8213445c3805305160a3c0da81b10d821a343da408b86b60d641ae831301161344029828b051e06c45c381b50ee61b02045c4f50e4a022a42ac4b5056a306c1ac810c8fff1c241ad835d0e0a1c641bc894f14b61a3442a86410f6a2164429885d0f3a1ec440b835b06ba12d4189846b0e8e1e443ff8c6b0ad632cc65bc01b01da03941478cb585e205bc0f64c6b8e8e1ffc25a8c6518d632ce2ee85db0922142a635c5530ad213440298c5f0e49315e2488c6a8f6b0c4c3da485586f22db460d8719129e1c2452d87050ee71a3434586850ee5206653b890c8ee70fec1ad835d06261d1c3b9881909fa243240cc8d1121a25340a2881310aa20623dacaa1169a1ed21fdc8451295010e2998719096a2ff418982c7168a010c43388650f3a27743d989bb0516305c550810d0dea05bc02980550aa615a41ae835b15ce314439d82f10f1e17f40f687fb0cc224c42578c5480872ff438c853319662db4468870500861a3452d8709059e32c462b83ab8a122432021c70516da1c24163831311ae24c4167851119621ba448986210a12003c021879d0fb226ec145846302de0154235872306220eac24583fa99671c2438284ff129e296c3468c578fb61e743dbc2c7137605bc60b831305160d6c1ae8b4508d62e1c1888c010ad22f1c3db47db86b60d741638b450626216455087b58dea1d1c2b4866d0e75010e3da885918ae1e7c3cc87310fb6118c0214cb1908a32be4a78cad8d16252a607c2c5181d2ff644f8bfd12a132ae25284da992318bc4fc4bfd8e2a1c444a788fb069e0c1c161825b07021f0c3e087bf0f3a1ecc4e4828b0512305c17787090e0e11b4073816f0232167c3478689180225b2421c52f10852a2e04a851d15152fd64b6874117ea1ddc5fe41458922177c64881449953195437e854892e714644b94ca780fe282a188c2c70622305c3924ca5869e2ee61838bb899470d3c3844ca18272260a238c471093d324e64988fa993f2dcc2a74c9d99062b9a62fc30f18bd326e38a88fa99330e841ff83b8991f2b9c641854a990f321c2a4455b8ab6323a5cdc5db0bb2043c0a2848f1735325e1a78c95860e2d4a649c2c3176d32462488a7701e2177a647c0cb0a713236032800300760f4c2714c8b88620032644cc830a9d321e095854e97fb2e1c5fe41a38346187a642c39d09b5320e07d804900ed320607d84d498ff1ecc3e04c7d918a21dc5ef88f498f7235c5ef893098f3111c3924a3f8f2207b2188c311147d1d7604a82b304f609f40d1800d0eba0f944ea4c7783c2195a5eccb8717b131d618a86f5040a0bb25d4c68f175111ae1ae835b12d9118e231846b07f131ce1a78c71861a31be0a1838298db029c2ed4bf1812a0acc13d827d17e2003259fc565167d25be25380590e9a14dc0ad896e972f30942ed874701da2e5a259c59f184a17644b687250e4610e4259853698d7220c468892b121a146c4a54c698ab2167c5508c67943a1c22632c1450e8e1dca4b7c469073e25ba4e2c1150082034208bc11718a1202e1898aa10dea111c4e2857101d603d4177828b0f3a1ed22b8c5710e56202a602cc050e7d318e01581ec8fcf13d4320873f0e561d5c3b7839a821b300c1898aa10dea154c2b489c517a61c24433886510d61d8c3ce87b3102e0a2414582ef05da05bc029803d09a213d4392873f0e8631443f387570f2a00ac0168115021a01940f6866118c52f4e5e98c038626300a631c5df0152003c24a439b98a60194068828f022a05bc27084dd07361c9a601cb4d10b2214c3ce87b118053186299831318c21c2443388650f3a1ea44ee87b305462a8417781150ad23142630c5330b462f4c4f4891713ba21ec28e89d6968b2d344b58b4493d3169c2d4831317a62164429879d0f62272414582ef05da1c1c02a89e897a7169c2d4831315421bd42b489c50e4a1d0c4b6882f17a61c1c43388650f3a1ecc62882ee97a71a54347866e8eeb217440b85da8eb715a45e9408b8eb61dd44b6814501152be601d84b109b91806392860112d9022e2ef8af908c212c404584e0807f1d0401f87590002019262fc171051d317624385de98b70e840064c5980a62b9a20cc35b06ba0c4c2d387030e9625b439387251802106433385f90c8d1906288852910f918062d38c2508c615a45ce85de8bfb19040f641b78e8620bc337404386b60d743a0896d0ede2a842b483130dea2d341ad835d0e4a1cf40b8820504120bc406880430002000c3a285fd0c0218140db4645919221ec6208916807f1d044b687591802019401f803d0e9a19141784c5790ce1ed45508569169a0d6c1ae83130512305c628816f0e4a1d0c178896d0f2a169c0f6873d0e0931561448c1702de25f2629c4b100821372628cc1705161cac01e876f01a1313e08885da989b1d0c3ca81ec98972164429879d0e9a1ec417782ed02c219140f6801b02e2034402c828e987f0c4c623846d10ce21943ce89dd0f66301c60b8aa105de15b461f8c498ed21cea623c3130e821d1c3b78c4715421bd42b6856f0e76) (ReplayFast.packedGroup 6 0x15a4330874318a21e54631401186261bac1ae835b069e004438e88f316ee1594550885910a621743f7879d1392205c00d8877003e30942358c3d172e16642d18c44803f0b5427a850311e218d4374401b858e20d2008c3590e3200442cc85a30036007c32283590b32167c2d1811706262a8442c879d10a61ec442d8829107a1fbc38185a706b60d74235874b0ed600fc045805900c2034417881450cda095c0f286bf18621c9c2e8874d072e12ea0a2caa110a61ec4189835d00c2169c235876b0b3e016406882f106b61d043bb885910ba205c42d8829069e10645ec8161096e1d3208bc8d711123104498408b851e06d40d8816f186212fc2e886c1129d00fe189859f13760a2c60b8c0702de016420c401f8aca191200ec96b0515006e1638b450b3e0c4c00d8aa110b2216c429879d10521ec44dd828b182e051200dc2c7168a1c0c2d385690aca173c1cd892280230d64189808b1836043401f80110ab2214c4e4870510b2217440b87b90f620d3c1ad835d0036129c2ad874d0a6e0f441fb839f0c86007c5c9846a80371c143ce834f06b60d744918a5b0d1a142a008c10d10ba205c42989c90e0a1ec442c87f70f3a1e241a7835b06b20d74189801d0036007c0b88c5f022e2e5c0d9805909ee140c231846b0e5a1d2c632876b0fd21ce43c285dd01a2004424a82f10d16095c35b81e5032a06e2231c68d0d2e235c44489131262146c4aa41b3869e0d6c1ac835d06962324491887b12321a34345846b0e5a319448f87550fae17743ae80650922245c2588c8c822f0d6c1ac835d0696159459f88c9124621ec346868b08d61cb448f87550fae1d7403289170962323427e8af8803b043442e881710a62724382831310b21e743ec87ef022e2474259801d00c20a3c0da81b302de118c26183f708d5130e3f787cd18621d345f984c288c7140c23184bf186211aa259c705069e0d6c1ae83d0881731942ed43d187ee2fd44a741178ad6045a01fc10d10a62724382831310b21e743dc87b106b60d744dd828b182e05bc01f855912de247201fc3130f3a0a2c1e8870506260d6c1ae803f00b20fdc2358c0118221c8a1fbc68d129d00fe1ad835d007d0f46030891c807f248c346803e822f15a42b28ba70d1a248a086caa10aca2472045c313058e022c42c879d0516017c48e408b858e2d141ad831315421bd42b485650ab2248c330866d174e1d0c34687950e0a219c432879d0f6626ec08b8cb480032ff418984b50002022c2cc859f0b52168c60c831107a2300c086885910a61e743d8828b176a0bba1e8c2c3057231f2188c2c7168a167c4f4408b896a30646348c930e11015634b83c7159e280a021c4af09b500065fe83130dd61c6402185990b3e00045c8893d0a2201541e8887f0dd22f7c20588cd00a60d6415c828b0f36275a02ac59f0b4e16a41638b4513d20d6438184b308d6233442c885b059e1e7441e83f70622305c33582508003168c2d4859f0e320c4c02a85d30116000415c8bd318062164429879d0f521ec414582a305de00f404689df138900062d385a90b3e0de41898c1b0c022a8442c88530f3a1ec44e482ef05da1c1c347868900621d043ca876f0002034400d80e703da05bc1474001800200f462f81ec8c03168c32083f70b4e16a418985530ad215ac2e685cf09a2014c300870710ce21a43ce883d05160a3c0d886c08c030c4c347896d0f221bd442c885310ba1e744e4881718be18023c8c66d0e49022e2d186410b3e1664498808b05722f4c3b9c9dd13ad174e1ac85a30b32220c4958bdf11a10fee12b866d0d790fde31086e8811731ec44440558b52167c38c8313058e2d1404583f717a62164429879d0f620a2c4dd8c1705de0bb402a816f01a21dbc3c989c90e0e1a3c34481ec87ef0b1c5a2831307ee2a8442c885b10a61e7441487b1051626ec60b805502de167c20c43f78e060b1c5a285a70ad2173c1cdc46b174e0c4412b866d0f3e20f435f414580aa05bc20c408b858e2d1405285a30b4e167c2cc893113d2144427689b506b211ac1e088d7059e02643748c8f0c42154c2be8581154201dc014885909a608043ec83a907fe1c94489848b0a120fda021cbfd00860e6c1d587050d161a34384835b06ba296c5b68bfd0086022c1e88379096a0c4c259885910a621743ce87b10f72205c0a283fb0a171d0423588010f221f842858cb718c9142e2ee85db0922123c28584ad0e9a14dc1cf842087f712cc42e8817069621fc46683fb0a522fc44848a77124d0516259885d102e0d6c1ae834b0ab221fc46683fb0e8214a45f889090eee215c27e814489670bac5508b4d100a15a43368ba687a3306c172835918d221fa1d5c719129d022e38c8313058e2d1404583d10756219c432879d0fee27741458aa100a601542a9856915ce215c62a84ff095e32143a643ab8e121c1452d868d19620eac1ad835d058e2d143ed879d182e2e1c3db855915422a342ec43d1859e06bc1cdc86513ba2d6a0d7cb6d11a1022e1638b45062624f42ac8c6915420d741ac835b10b2214c42e88d70f3a1ee44e48817059e0a2c4dd8c170e0a32c402a816f1226142425940438e320de45fe853300861ffc433886510d221ac3ce87f714da27743d9883d102e253c42a83130dea19b43308aa10ad2154c5a68533096a022c08682ef05da))) (q (q (ReplayFast.packedGroup 6 0xd7c347870c99d3061430d4ce7818e031402380a299cb01cc26847db88261f6c20a4ce384e609c4462830d118506d64b481b498ff230c5e588ea90671cd41c04331869a20cc63f82ec83f307e432d432f865e0cc40144ce18c62272a66fc2df05c20052531c4fb14c533763a9886a99b714045dd4cd98a22133a66bc459021200a266ac19b0c31334e3ad85d90bb6121c077898299a32b4c4e1812f0139333e13a8ccd84ee0032089c70708da044c115896c95d3240c4778ae911b12dfe13b8275001a09c41398b7f089e0e9430b861f034a18b434148019002152a3f6c4f70dbe018466387ed14b11f8e21087e30edd332e15b82a09993123c2b18c8c998f05042b385da998b041403b4cc38da60a22660ccbd05420a8c0c68085110932fe44688bb115222fc45687cb115532f64ca892c9977076437381d4872b09644c14043872a010a65cc10901fe0c0a65bc457077132d62d58704959f08545674cb381fa0372658c21303f532862488b029927129455c4c8d8b46176237dc31d0df5321616682b298fb1aa451f4c7b8b56296a636c4ad0b36136a635c5c109dd318e25685ab09b931861ab898298bf16ac3844c57895a166c26e4c558aca297a3c2c6310f0931462a48c4f89021952089c11102261c22626c6dd04b60c745884c4793ba1f02118c231188d312e0ab8288988f08a41c0497d807625f2622c3ad12f9310e27d87f2987f1b6c2ae86f6987b129c2ae84be9837096c60bc4910d81304618c8289180f081c1c04c038aca2a82600c7c117fb27745604bf583ee19725f9c24906e92fc618e8353056e219c43681ad8f3a1ea439a8289054206b45e94bd98aba16ac6338ac097a70c741c04351856e0d4404482a28b6316c41e284da97a31a243834bb78242028a5dac6310dd128f618e86dd00be1594145879d10b22b0239bc4a70dbe13ec51e85ab0e6d2cf60c683c916792e5e4bd881097271b7400e86f496cf069430f46938d261d1a1e8c32307a102061b0808105452d6e2b686f2968b27641454b01845a1d1a3cfc4a70f3d2be62d28c4e8f77022426e43278e561eec193479f80be1e7a1aec35d168d2b461c380ef07012b3e17a81fa803f16c400f4abb8b3629da546c19906ce0aca51fc1f70cad27a61a982a093bf04c409583029377024c0a849938d162c424c0c6e10be125be12d88328ecf0f242f9876692d7031c061812102a1215e2528a3b153e29e2238c41108e2105242ac7ed0bb5211e31c86e8906b1d14429481f89ee12943f9899317d1202e0a8811f0ff2152a402c6a716fd200623c854e8ffb2d9c05e87f9824a05423b3c6870c0d143628684d08d03009401186808153063404283c90c4e003c58087f90ffa1cc43b387af037a02a41bd82a68fff0cf419f80288fd3115c01447e781aa153a3f2c05309a11f6e1d083ee8f9b0c343e547b786a62b444ba413d864204f41c447b58e7215d4641854b108e153a3d0c81f0d791e7e36f83130aba1e4e14587a1097d1e46093809c8f0b067416981da8eef17cc4c0476b8b5a280a2b8c69d0c31158627884c388fa281218ac5ab125505be25385388233011c03b401b8036227a017c159040607b200fc68d078a2aea00dc01f062215844a7877700360b0c2af402d81d615c200dc119062600b400d8119005e1efc261855e805f2a842ae876a805b00b401785ad187d046618985cb0f0a0c5400dc85910a61e743d889c91376305c17682ef0ba21c1c0b7811900350c5618a880a8f0b16b42368a1d10151dde38d8c188ee302a43b387fc8ac3253c285855f8e3623ea18ac5af0b5a0c4c55083150a6a157c2b082ef0e4a1dc44b6886d0ba11dae18987b113920bbc2e8846d0232311a3aec8530f7214da3aac77110bd007e00f889e8e070b1441a401f86221c0c38d871312ba240c1a783070586007a261c34f09851d061d083b88e7315d426847038d6e253c47d850b8586142a35bc71b062118063828a5b0d16254a249c7e5092517f62de85bb0071007e00f84c28ba720f435d45d186b61a3c38345cf8be61fea28dc49300421fa2285c34f09862ef4384401f8f861f043df879d0f66272460b828905de007c17644c3860e2f4225bc8fd15a623d2259c4fd0792181c36b84da892b18ac374446b859231ca231c31508321cec2b4866b0de510662b583170ded0fde248850917d61d6c2ef856b19410c5618a83d18cda1bd21cdc86710d61fbc3fb881714b231b46054311800222e2117c2c902860e1a0dcc3a3036b112c1dc41b3990613520d8c34f18dd065640b85dc828b0f0c02141178a261342086c57f09a1022e0b085fc807f1e7414540018002250200fc46d0e0e05bc08c822f003725b43448a3e802327743d34001913e2ff41898001002231a400f87190036159455088530f622724177870908da1c1c08c808a8037006c63488f312320b0c5db8c030e1227ec63085990c89006e189801b058e31a44798311176e1c2200fcc69062600fc2d485a7003e1594550885313921c1c045c8530f620bb411782ef10b21e74018874112da1e543b78c4b095630c4068816f1885007e00f803f0b46166463489190c8a0ae46018c60807f1c2443289dd0219007e634801f06221c2200dc565003625ac550401f858e2d14189886710ca1e744ee87b3003626ec60b8aa10dea0bbc176892302de) (ReplayFast.packedGroup 6 0x1f2707c5f30c11383649184a51261382e49085f3123d382647084a511bd381e20483ff09d9381613f8037006a002c003834b077a0d141dd802501ba0dcc31a854d0b3216dc24086550e2a25445af8ddd0e1221944ee8e038de637666ec891c9c03219c3844dff90ce29b46fec94d1256252c48683c914a537ee4a68691129537a648a8de912b937e64a7860110ce29b44a68df79256252c6fac767121937ce49985a3129137c66ef892a9bdf250c2d1892c9bdb24c42d189469bd72ef46d54de99266256c4a489571bcf35ec3b34de592aa29244ac4de3929a17cc4a54de18d122a6a6efc5a31281377636d891c9bb7376c6ee887b09fe246a6eec4f709f622026edc929122e141443e4dd98aca25026ebc2731905375622c8654970700a42148b829ba7049c02680a29ba3160457344d98fea1e9c26c4dcf90022b842a74d5f82f2357a6e6c27704ea36f2289c5131ac601cc268845515f61ffc6e5c17d0531358e0398d9c974b358c1c340cb81962e926d7c3df1b5d37261898d2b0eab1d541774d698aaa2fa2287c50f1ad1371e269886300ed37160cc82b29b8317946e04dc38c660f644b14dc18bc6133a6dfc091056536f61f2800c9b770c741c14db9902e177a5bec3e50c3d10de1d38b7d086d269e2408131134d301e6038255037d30ae04c84f286d30da46154db78d521a9c01c41fb886207ea419c83310bd2c4612d8b109b6b0c3463887c113ba271a6d9c10700f136c60ee81db043209b26d7c6330c39148e2918d8309a1080e00c80c48227055c1168203022531e60b4816503b126de2528a688d271a5434949858aba14f219cc339136d1fa65738cd9020a1fa23bcc54b0a9203544c2411383261de40b940f586a618142fa80f481e30c743e1885910ce2f4c1c189751582082408980f118f136b63d4874d0bea2ad2625c2d505a60052562c51109d925f631c852505a61ba207ac31d0dba0adc383886710ca21b43ce87a913ba1cd415082a3158225d4608828b189603d4223897c94931a445628a489b57096c1174bab8c322eac30d432d865a0cac0144da98836260a67cc20f19f1301e1058c069b4f0af40c389e89b4b1b7445c4da38d3e1a8401c4327841e0c9a6d0c5810afa00a26cfc4ad0b3628ea6cec51309a5366e0398d99820613426cbc45708b213526cac353120125ee4bd82a49b270d4c1514aff8da61a2c3118afe9b231b7400d434782120d1a6c7c22304420a626c6cc471a09362e4bc86569a471b6c691467d8cfa1aea6c4c0ff1a95361e2778487808e02721fcc35904e623ba1e3c3c7090e0fe26c2c61b0c2e091c0d24d838b0e162c0144d8189fa28ea6bfc57d0a9d35f61a9870c83f7196c32a824303f535ee41288690d1629426bcc5a3157935de0c686270c1535d623b83a5086535ce3188618937f18cc4df4d7184fe00326a5c1271a9535be080814c9ad704c46b54d6d8aba1bca6b5c1290a9535a61ed84ec8f031a4445e47798f021de212cc31f04b20e020e8c1d100290aa61ac82a89acf2a443794d658de6287450b4d6382762e1a6b0cabf143a34126afc19703b5357628a84ec9ab734146acca1d19451a6e4e487b90e121c1429b823508d21a6a6abc44d0869355627b859b0bb1291615b8a449aa720d43794d51856e0b0c4474d4f8aa2152407f80dc9a9b008c2cb4d4b809a03726a4c8ad115221c44558d47857e0d346384d45923e22ec4a188fd147a221259fcb3f1236157449a446f849a075a224c46f0892127a6a1c3450aa2152407f84550b2d350609a8b2a90ab14140a1885517d134fe0a881530202004c0614b45968a265a68bc65f0caa2d7a680c2470071336e04d84ee815314040544001850a0002356c2bf1a011aae15d89968b271aac01b86ac8b231644012859281530af4054401b850a006a3f8c6df0fe132c63438cda8f6f0adc3db481f8dbe207a607c6df181d29f636f8a7c87a31b741e846fb8dba1bea5f4c6df17d12fbe2818bee800b0e640024b8189022e02529c5f314a51d9e3118766987b1a443834c3b8db630f2546c6df187508161668a8c811708140454c2f847e30ba567c4771a2d05ae0b58ace82c7058c6584791809a1e42514ca29007134f61ac82a09a770adc144437f86fe177a5f8c6dd17e134e62cf85590bb134de2d18a5a89c313844e089fa9a6b001c03b4be18c522f82699c313172534c602f82bb051534be186896e9a5b0d4c3978a169407169c501496787d2259a695c6dd06261bd2694c3531995136626c87f282ff058c0bf4d27801201da692ca930e0d348e2b286f29a4314a424a4d1f8b4612942b284db1a3b2cec3794d1b8412083c1c44c5d8b4e317251ec2c5147930d627b8c34849f093c3a34d198b3e285a68bc3a507d534563fb88671431344e36e831d0515344625685ab1475046e384811b09b9343e36d83211a1b15bc37b4d0b8db615b41d784ba872b0b54374425384a60e52684c66d04b21af25d1cba30565341e15f86db00be0c745a28d0093cb283c4e489e4941b18a400782c91419341618686f49a070c7c1c04d0186a6265a67fc4310a91336e31185f319b533f64e4870899f704e42ed4cf984120e0235ac65f0d6a1c04182838099ef20944348a5099eb050c5594cf381b6153a678c6db15e2159441c89dd155d33be2568b9f18bd33b60b481a499d7)) (q (ReplayFast.packedGroup 6 0x9e45b384811d2909a61b1871c84770ab431b8e8700d63a4c6d082ad1d0609e458f8e3b04760dd41348e80847718dc11d8e871d013a4e1568e83163e01ac22a83bf0c7218bc3108e929d2f16dc2414e93869609e47164e839d2601ac22a8e91055a0ef41dc8da10c5e3a0a613cc2715893a5617e85509d2701ac22a8e91055a154c1de83b90afe18bc1398ca10696393467989509d0f09cc7434e918c6a0ee2747c24104760892746c66112012c7e1d1865b1c4e25a417f855102622c7a745c1f50cb53a2649785a3128938ee0988e3a9d0f09fc0c04e859266230446c86ab11153a0e71381f50cae196c21786b09d030bec17982249cff150432a84810d6139e652888e09c8300242188e409ceb15ec0144e6d826216fc4f980390492187a70ac8df003622c2709c8bf155e22f26b5ce13117d1d9e4ad89151266255c3b3895c86ef2b342a842ad80d60ab46b581310a8239b41bb8b1f12d10dde156806b1ad61504736813118520dda6b5c2ad00d639e46b585750afe36841d98c290c7239d401a80331c2a303400682771c4139ee1888e1f11dd39d671383769c630c4c18688ac9ad70d1473a8a2e855f239c3c588fa855b01ac22a8c991ad615d473d859902620abc2e4803709020dcc1bb8719055a0ecc61442ad855a187c6fc42af9cf604c40358d6b1b4215fc266857508aa16fc4f9803904920abc718836f1cfe0ecc31c8ccf1c4139fe64c83b90c3e0024005863b05060b8c73ec17d06720a62157c06b08aa32646b584c709e21c64157836e9cf701ac6b58da10afe13342ba84551cf60ecc31a86391c421c7416d833904ee05ee14c817b001939ee0358e7988aa06e41dc8e7580123902739cd2f113d06d665081b49c8306842a84e3b806a04a457085509ad701ac22a83451c7628bc1df8009081206846b585790aa204c473985c9006e3902739c4f1055e1c541b74e198ffe0a0a6b5c06b08aa0efc2a986350c5e25446508ddd069633ce37988531392297e6fd870686cf1fbc52f892a836b27743798950834303fc09480dc80d738646b5806b1cea39e46798367034239cc0dc81b49cf3389c1b34e7797e2285a73ac06b06ce0684717ccff1332003270cce2f00d506d64d381b49c2b18d431786b0836b196417f854e80d701ac0d083671c3235ac73880391002120470d8e15036939ce1d9800c836b06d432a4e718a92152c0dc8e1b1c2901ae0d083671c3235ac01b8249048208ec7368969036a10a4006840907fe134470d806d008e152c4de85c90c72060438d871300d538661a28e191cda00e4737cb810a9139b612486549cd729bc61e4e69933230b42a44cf3807211e46794e6592b623644ab8bcb114d398673089250dbe2302730c6dd0db622c272fc4f309da14743c84c7f91d231fc4484e5b91d21a2c4764cbd919632f444c4e55928e250c4a288cf1c862272035c06d00d60d0c11280289ca723846c888b29c9f23d447888fd0ece2402671c30705dd0d9e1b382fd1b9d30b61d1800c86cf338c6b583671b9e386c370810c86cf338c6b581a11caa39841b383771c9e396c6b5836706ee00dc2e48ae71cca3284310836a86cf1c6c1b385991ad60d2c6168e530812397c3188df89cbf328472f4e539ad6394a72fc70910d2203e41e880e9cbb0c44726cda512a1203e486894d113e25045f0894e86cf1c6c1b38d6b0696188472f8e5d101e1024726480f9cce0e8c4074e5f8c5e397a733ce670a9939762888e5c8f031e0445d4e679c361342732c3ff076626f4731c0470019398638c8e549cbf06e42a44e5d89de13b401c809907c2003272dc5211ca53966036800c9caf02640064e5599c635ac1b98e4f006e39542f28e539ca6134272ac5c915ce394e70d8dce9ca3239c47d889f1282220c712ce251945393e01b8ae10a9139366ff8e289c970e841f44b678c622d9a724c5b70071391e28189289c8b036c0064e43831a1dda671cce31c5f0d1417e854e99c70d1470c8ce31c5e390638a83729c5f0d1470c83771c5e0eec01c85490b6e18e471fc9511c7309c470f4e2f868a153a4dbc3c9136d338e1a2854f19c600cc0288cb30e01338e01983450a9e0eec1a586211c7e338c1b38e2e9c37012470d4ce3868a15246ee859906960dbc14d870910ca27744a8884d19c638e271fc0330c6a0eea04fc04d013e386c063484d96be1bd21ddc3bb077e00244264e3d880e11441df4e3b87fe0e841dd41a184fe068271ccb5f1b4a38de3848e3590ca277437a8e0591f60c7445c41a19c0a35ac0d08038967b2554452891311ae222459e89309c67096c47d4e3186ce1c72712cbbd08d532865af895086d7239c4a788d1129a250448686891941068671380330342002c0038dcf01ba386c0128e15077106867128e0500160d2c3108345077607e41ff81a1026200e41b58e2f8c5e38ba0d0c1f9069618842a680d9007209241b581a11c5f18e4716c89f129625344688c3d1c5729bc5e54e298e121c1c6f6868b1bdd389e12482410cad389600583bd068a3864012800716b937766ee89509c4736ac4394e19826204a42a64e0584fe381470c8409006a001c4008e1b09a138864a88e1f9b4a387618888e69c3703ec06e4e19806a09fc00580070772009406e88009c2f256c52489569c2b10242684e13917622cc45e8767115d384606180c50202) (q (ReplayFast.packedGroup 6 0x241d986e69bc3393465083111ca63b7c77088dd1bc223926e8c4810d5d1b9e2a78c871d4e2c7c5b98cb31ba21b9c0118e6516ca3882796c5b90071393e72788fe9e570e8400583b304f23cb2197cf2b1e160e8c64f859918a20cbc6ee8ca1129e3cbc4a84f31919e15944644f2f929a37643448d669ccb18c42044e038742002c5b386211d4a219c4328a6d13ba39946508ddd1c050cbe7958f0b0746153c06a8c87193e166462883a1001601ac1d9832f04f200e424085bf1e5b2d9c2044f2b9e160e8c64385b700723144035854f01aa327c2cc871b065e3ca66ee859904f209cc78b8f0f90ca27744a8894f129a22e46fc88fa865f0e841d983b500523ca4318825f0b26391c182832f1e1d3ca60f7863b05ee3a1c1128f27847a08e430f4261865a09840144f218b82309a64fcf0b07463c8431a80091e4e0efc0128c9e9e4f1b8478583a318a23c8458f4f25862223ba791cdd90ded3c8678583a304f2314438c862b0c6e18846f44f1f8776153a78ecdff1dc938ee71d89070a0e21f271dc4f909f621e25a9c90d123a141c44149b7921a247449589b712952bb64ad88ff128a221c45e8aed1c762d4a367c6cf0be13b9677287049e370d4c454498b8e020ed44c54f198656098278bc7091e22296c6ca426183de098278ac8fb142e2342789c4a51475391e0f78e4704493c4647f8a1711a931466438c511d7a00e26fec92b129e37f46bd89409e1f393413487051e1b21944ee884d12a13c2e4c4817a9def0c0432d42f98a9e0be432d4ea584d21c12751c8d506a623fa596ca5b0d122cb2733c47d0902187a6bcc2691521244648889591af22512723c1c7049536566ca88d69c5b23f41a988d29bf30c745a04de991a223ec1a98e2c8d0f32846ee894b12a2253c44f88fb129a3764343825b036a391a65fc8c90db62362225c6551d7a1ac20bdc17b1bd21c0437087110e2a0c142258af7077a0ee458f86390c5e3a942cc8c29197e239c5bb8eeb10da253c44f8ef711f5112e0bd8de90e020cfc3ff844b1599303660c8e2c82f730340bd4cf39c9a3c2a606c62f19e52f865f0894c82f705ec31a8e91037230322e2c0370b8931fe63f8e791d462de43488dee82f705ec679c1b9077230360128455159928be0568390881337c46fc43ff9d4e13420bdccf30c7238846068a2f076e0b6c19c827707fe13340bd8da087ff28bc20484d107fe3bea606ccf30e390ffe51783b70812134403a802900da0ffc6798ea5181a09d47564c0d801a2da46064cf3945e33cc29087391cce18bc7824f0b91ce006c45c4e67945e148439c8cf31cce18d47824e67945e148439c8cf31cce3c160dc8ea69ccf1c6c51785210e7233cc77d86391e0a28bc1db852119e63a942cc8c2916f23bfc43387a91cce239a782ca2f0a42396439c4c7f90ce29b47828c7e9e1309d40064f0791ce3c1646883591c593c0e42c885314da2724468897718fd28be5178345077a3c060128acc9dff23bc4ab895d114e230446c8e9d031a1a2c4bb82b914e53bf66c888bf1176223443888a9031a1a2c160835914e625da77dcea71b9e2b8401a8e1a9ccf364445d888d115a2bac4544473893a00d42398e66952f3af46288a968f9b227c47d87cd11a1396613a8e58967b244c4a38931117e13f459e4ef9923a25042b289509c8f20e435e4bc39786241c72389169d7f3afc48f4ec59d8a24ca75fcebf12ad2b362a78c8715993bde39a8bb89ab335643c54ef58f16287455f4ef38d162afa575c18d15d53bc637b8e3111562b0446d4eef9c623b2c4554eed977a2afa775cca318421c12774cabf11593a667328a6f1d31228e475895b128a23fc451846b110d3b9e46e834f11e13b963848e3b0d223b62771c47d07d53aa633086bc96eb2dd475488ea9dc323b400d88be9dbf23ac00d88bc9dbb01340064edb91de23942b288de9db323a41a788fc9daf0d4c46d4ed59d721c12754ca5b11d939e67548abf1cf2239207cc0f915993b4e03884d098a310bc628426184c20892627c42f189d308661089009da303f45664ecf925a1fcc44242098d82082435d4bcd90f6225c5e688f29d9b23847628aa09d970c7446d4cbd91c2232c47a834d19793b264638a3b11a53b1e04288809b03247c48b891b1b022412762c9290aca245a760cec111913b0e35e8e339c66227a760c34d11e53afe2b289429d7b1954121865a9d77239c4bb88d09d733adc34588d716da23b275bc8e916da234a260c933124a2304260888a9d4b152421784d11ce23a9475ac0330d613ace4768aa1117d3a7e69588b6963f2c7c6e78e9f09a13ac623d8ae09c9316e47244eaf91b60d4c4614ead9cc613c2755c1f30cb53aa647a8a5111f13a9e2a48e9f0a9d3a962a5895f009230340064ea3925e251471d89fa9d430d644644e9f8256386a74ec8ef06b2236274dc35911cd2ede0638277176e030a74cc8ef12ae256c46c869112ed3a562a685f1023e399a60ccc1911cd3a4e0dc83b908aa1522741c8ef069e240a71dc8eb069e23fa6f4c57f145d33ce2ba8a2e963f1524738803515c1254e47789491206230464a888a855b352445b426984d21a2c344895284d325543488958847729e4478406b855a3a0c58f8e3b07420e8c005806b0aa60d2c74985750afe0ecc11d8ca104d200e46138e951bd233cc1398da49d2b) (ReplayFast.packedGroup 6 0xcbe5a7832e98ef0c344ee87b31a0a0bb432f8c769ea73d4c4864f55801210d27a9c94b123a3c4c4954f519bb20aba729ce310de931462188c50947f008c51f4d0d922a394c6864f4f85ba031c0e782989e9b24a449988e118e223d27a5c08f00192e6e5cd8c0a9e933a9c26a4f4794aa30f27a2c4a5175d3d0e6418dce9e830d545c34f3f8cf21ef412f8d8b0cb611ec3584f3d9b1e368279dcd631e730ecc667480d89da0f5c6144573804220342b94ef392ba240c77988ee96332c646674f3790ea21dc3c5888a9e6b014c52c4f33894a23224e7c095139d2e9e4c785411d1504fe09f8ba69e5f22ac65188ac83f7066401c41f3801607ea0bbc17703e60892795c431042d3c86474878b11f9343646e878b11e11e5e218832f0f2e0daa410c43110411ffe3ff87009a07169c2d4896d0e4a15ac19086f68a3f15dc22d425584aa340a191c3251a19084e28f832282ff084c0bf4f1f80da13525e4c959128a2f2435d4ee99dd222aa78ec8ed12ee235a787c5b90a953c2e41488689e0f168c47a4b11861a2c42781c52712c128fe03a8a3e9d330c4c17646938d261cea2e9c4910ba53a4638487051b2a1a2c7164af1907a2bc2744cda10a95394e72989149d0f2cec5604e75874e0032729c9050aca242a71ec2fd085615426a6c18d1796267c4f44d4b939233f46f78c3d1d11303621883a70caa11fc2254b1f943e1c1a51fcda109a920861eb83a6901f152c2a480d5084a00a23cbc6a1147d1a7e2bb8e74865f10bc34f8654864715d4267425d86461bda11bc7470f2e097210ac42b007107c60138d4c82f703c44ad40bf8aa2036c0f881ef001a0f841b5406b82f618bc3188019065e11543438581037208dc2a8880f1a96133426383b90012037408f80bf006600d40058c99158a15d42bf8da10c56154c035882112d225fc342821504223c046f88f0e904318ac318862f0d5e2c7c4a8480f82f60cbc22a86870c5e06e411b85510aea15fc318862b0aa63bdc1398ca11c9a3a1a1dec80f10b50dae01c80d90aa106d66f88f14834f13b428b8aca82f7069c38a823702f60cbc22a83bf077a18e41b583450aa215e42c280090c4206d406e8035089630320dac17b065e11541df81a70e2a18e41a2898f0c423a2c13c8de8834f06d40bd832f08aa0efc31c836b1bba0ef40058009068a08dc2a9806b0c42350c2a8857b1a96037401a80330896069c371871b05663a641348f03055d06d60bd832f08aa0dac6ee8e3d068a326411b855300d618846a185510af603640148e8b0b26120c01c81ef0b2632846f181b504d2252c41088390c120614125824d0d7a253a707c899125a24bc465818d1c1d38fe48d849112092cf66f68b3c98ff225c0c688c88d9b22f456088fe82f708dc197845519322b142ba86cd0b02188463f817b00120e8c1d9855101ba00d42258e9098ff08dc197845519322b142ba86cd0afe154c1398e4d18fe06d44328df11d4931fe6d0898903ea25fa366c237065e115464c8ac50c6e15d42bf86210d9a394c38c8e3f18fd1b3631a81b90d993b8643289dd055d38e62a88b6984fe0a0461646878c5e0efa1b5c635077d098610a865a846f0cbc2a1854108aa01ac310826116d216d42df85c106d63b8431c862f0072112c11b8e390b2e3774011810702123c1c73d82cb16c908de11b89a3131d08de31085970206042465c8687046e3c02770c36b065e3b7e22a83be9bcb248c45f86df1dc12996452895511ae06346f2436b86d60ecc785436b865e15fc6d084cd16d216d413085430a8211542a9806b0c4232647908ebd194229943188c9f0e3a39f476f8e4d04e20daa76fcca11d0f253c0da883917c3227c4868be1128139f6196830294cb18ec371871d14ca39f47264a658b322992627ca77129d2da6130832f08aa18845b485790afe17141df86390c5e39fc6278e398e2a303670182711819380e56e8e1c989f188413c87151bd12da6130832f0b3211540358e390b8a313c1de83bf0b2e002c31c862f00462da473f81fd1972380a627ce390b8a0cbc22a8c9904c21884785800b07663a1c3188c4f1ba22d9c7958ede989f38e41978da11e160984035897f189e085410885c9024a3c0438e4f0f9cf221ac40b8e51129224544998a7712b93c0637183909d0f38e41978da11e160ecc130862116d23a1c748cdfd12953a1e197854112d219640fa817a9c73098419785410b3211542a985751c920efc6ee8ebd0c5e299675281b510c90986197854108aa188431a86370c563a4464c83bf003200242638581099a15fc2ba8e390b82309c5c68ebd04c238841388719013a1fe4532426184f23a1c1308de89c7318d431b862b0b32188471c8e530e323c72729c2790e3237a271cc32f0a821b326f0c8dd112a243c4638aeb11e1327e121823f0c3d268e19989a2865f3c2c00483a30dce0cbc2a44b1f8c4218ec6f0827116cd26de2948ce48d9f148436746e78e02153c64382f719650cbe1978c9f1e160e8c62886210dce26dc6ee8b1f0c7218bc78382711cf52c7e78083be936f1b9c4db83a3163e18e43178ddd0b32188438d8de91d4a09c47874b1f80663c7a373c3a300120ecc3738521163d26de2cc8e491ba2394c7328ddd1c0618e43188bc31bc626da701c9511c72380a76fc95104e23782732c5bf0b8200e2729ce490746))))) (q (q (q (ReplayFast.packedGroup 6 0x3dc64a88adb0e323dc415a8ddd05960b7c1708f8d1f1e239a7c8c5190f2213ba7c7c56511f61e2c42c885f0f521cd4639887315d621ba7c6cc7f11bd3e2e3a680f0948b03c43d48a4497830b1402f803f807e03c256dc94117822b6c38c81a11e061ba2607cebf181d2f065e089509f1312945cf8ca297831c6448e856517812b6e56d8f8503421ba428c8f8784e23ce27c2c9511bb21c645e04adb95b625027c1c51d1eef0b9c3744adb83423ddc37487191ee22b6c7bb8b191ed93dee5d9888e9eef239c56d851d0e322e8c38c8adb0a3a09c42a98ddd16ee254415788fb11a2220c42f830d057e050c3e3430b82862ddc3e1881510ce06c41c38c250bc20d745868309061608ac245898295b7239c38c855315b53dce45988c11ce222b27b8c8e71cba3dbe1738ba29e0714745d14ef991d2255c4a188fd1db222147908c4718e131fe4928ec1112e21ec4798c7f0f4a11aa74ac2bf18e139c62d18d58981f23a44ab8def1ab223f25e0c8e715b737747b989508f97397446f460d8c4e227a0d0c1a10c1a15fc37084d10a96133c07d806b12f23bea306c1a10e26183431c87cb15b52e8e47d88e7117224744a08883069e303a580cbbd192d2b6e306863903422f0c4a5890d123a25044958715094a306450a460d9602183435988e711722b6c00d4b01960218dc4a74b01960218d44a74b0183421c4431d4af191722b6c000460d8c1a252a532c6cf0e2627465e1890d1be224745e0892a8c1b183458081a10e2a18e43898bc3121a306448e89411256129450a46cf8e22253a03cc0791b1d18360d087110c1a1c54389827108e723ec44f8df111a2063415e8a74880f11cc74a4079809601e20d0c1a112950a7e15c82c710e5084e18888aa83430a7c0d08e4d080e18e41098e7a880f0a7c7bd81a10d9e18e414f8e21042715d410984071302274408f8e708f4301ac26746cf853e1b3c31087a1129e24344958df11efe25045288d7b10ce1fdc25947a18aea36b473881b9190d0a7e5328639053e3dbc7818a64853f2bc453286390d9e2e8c14f85770f412bc677c81a11c9a1b3c5788ca10e3625444738f711ca52bc677c8a650c722bc47bb87a1877e1e8277cc6cf0342393453286390f9a350c3d08af08f9b3be43e6429f834239343678f390c42253c473891d121a23444958f7f094a0d6427c83c911a23aec433801f053d3ce62a58549159e397a578ccff1851299636781a119e51e863d0855314ca1b3c6508de30342393467986391ede24744a88f671aa529960d08e4d0d9e1f3431c8a648f9b32844a886f310b6253c486894115e225323d0c7a10f9a3c0c36781a10aa61c6c7bf8f389f031a2c4ae4f7f8d16253a79cce4d1e713d6e29685ed01813ad601a8eb49e7325447788f1d90a6272475d4f038c721b3c3e58ba29bfb23bc49289491116240c4608e83181d1f363d086390d9e37f47b7857b0f9a30a2749cf5b111537f60f88de503e630a26f2c4590d052e8e5cd89508f431b8c36781a11c9a2e8c73d871b1bca1e8477f4ba38d9e29942bb827b04fa003472084311b12212c1598247174529960d08e2089bf132414c41a1834218e426f86cf0c42299433d806b1b5a3dec6fe4a6585be18e43678a6503723a4c0358549076a1a0c2668d8e94cb18e47bd8a3f199e1f36416842b07d91e863e688e68343137c367863b0a4a3c7433d806b09a601b4267857d1e0600546d68a3f1942378c13886210e3a0ce413a800d0856127c20783c107ae0e942a88b1703423c041268a6504d21e843034a659bda299278ec6cf0c763ce4367863b0a4a3c0c269806d099e36846d68275001a39042188c0d05220a4c2a8821d162e38ae1c8871c9b5b15d429084ce92b3256445288d71c563c7226fcdad09bd394638d89409b5b2c04367860c960318e43e5c6e11ed9183631d85191631137e4a88e511bba247449584a50d9e253c31087cb0c72243427c83c9157a007c2d9871b16010a7e3fb8a6d1b5a137c14f860c96031a2c47388fb18320c346b08abf1dea19b4335886710ca15bc53687b30e76183458082ec8f971b3c4a788e7113e1c6c47d830d0f963df613888d09eef10a42bb85488cfb19f43794e5192a21b3c18b88e697372f0c486894f123a25046ec8df110ae24aa59cc94f129a25046ec892b167234da18bcddd1eea37741bc8271129e24744a08dd91be224ac468868b09ee12945b68d67146e219c435866d062e1fdc40b87f317351b3e4a886350c6e00647bb86cf1ef61c644738df11cba39441388bb780e60b842948bb69ef714447b64f778e2e3dda7bcc74f0db13dde6ee86350dc21c647b688e71eeb37647b9c8fb1be2356250ac3c914293db67b684ee9ee3214c4e4894d183230f270dc00901391b3e2ba89d10a421b3c70d84d09d433a8446f4f6f8a2a27b47b6c4ed159e36262a48d890aa11d561868d05069a1d5253ec8f3115a29f443b4f6b88f610d27b4c9551202235c57588a49ecf12944954f6596121c02215c035001210ac06e85509ec70d344cb4e75919e23244548be910e5295e23f847b1ce901360268a570aa211342a54f6183e2152a7afc42f042d3d76217884a9eaf048c09680c482f30b5c0bc82989bab10a46ea4e719ce23d5a7adc9251266298c4604e1b823e386a7acc44d0aa131fe63f82a111913d5e2a58e1b09a9) (ReplayFast.packedGroup 6 0x38665cf8eea9c1b12e41454e09858a21ca56dc8e7027e247456d85990e221b7c4818f89126537d640b8b269a631bac7628d5911e929a625783cd14d12b6e36e8adb1ea11df636f8d3080b31b7c39d873f0e3e1df402c828b051e0b0c0b940618dbe01842b384be975f1a2c5d7430b86f20c2a5e0c3591e391cf618e8bc08d2b1a5439e4d1f8db6347a33cc6791d15379e1f28e6c9b3f18947214c5589ee3152289c2dd0a25261625389848fd310543f4443f8dbe10fa5e0c6db17810e6e36f839a948b0d4c5224d7b8dba3afa6b6c98d1c31285627e8a148983398426048578a06215a509c3cf14252d1636f8b449a9b0b0c6a641a787ca069a04fc127013d25ee0c6897a8fdb159c3f64cc989ee3322381c6df0e050c8e36e83229aab133477d4c558db6315266fc6db1ad9335e0058d84999b15546aa4c7389f23c4a625ce4119fd1fa611187e89863129c6b44b2389fa367a488c3791ec520d62bf84ce901b0bdc76840f9823e03e220ac22319ad0d1636f8565106a2a820bbc5a50276176a09fc8e7027e1c540d08c310e2605dc488834504e210544a08b771e72154c7b6851d09ea252c0d0868b1de91056618894e868b146427786e91b12337c2248345082905de0d0813f1862203438989110e2a05dc7818f6c83a3242c47888af192e21e20bbc7130e2a146427784ed0dd236241eb8449068a304c62580b305d21e440e8854b131e1bfc37e8177009e0032214c4290a9124466188911129e27444a549118342244459182e11df12c8e09f89110e2a30c46ed894f04e231cc47488e511c2382446d887511861a2c2d18b231af931ce6ed8b77188238a448f892d1bde234c43384a50fee3b3a620c68b161a219c3d48f6712561a2c58688670fee1ea46208877199a2312620c7a911063acc4684911834231044888e02988331cc09f491185ce3be2406c13f03421c4c620880d075e0b9c1708e02901b310409f87130e2a30c40d0880d05aa1ba427a852f129638346f3892b1c1a24746bd8269157e219c53684a51bea2442706c94711da3834498890112260d3c50a4de791ca23844758de711b935ee47c88f51af6393a406c94b034204fc6208f47027e1c4c40688df11561b7c774480d986204fc38a880c9f1b0c1432f8700999b3acc0428c3511f131066208ccd1f1a152c1388f911e713e366668271027e1c4c38a8c3104d23e3458688670f5223ec46888831d6624aa7c6cddb11ca238470488ed10ea230c47585a3164634da7c3cecf11a53d9e48b88f310f63acc4644ee991d223944708e091ecd310609f81a118823ba417083af12963d1e1708ef914c93ba6620813f0aa61c4c38a8c3103423ba413888e704d22ddc4a7891d12823d1c7c2c50511053d1e4a08ef591f62c34436873510d6205c44181431b561784248889f121a14644e54ee98aa61c4c38a827111ce09a46ed8ee91e8e24ac586886b102e219c3fb87a91f0a23e477a88ce9f0b12942d185db1106050c3f988c49e8f376c48d891711e621ec49085a319ea34da774c947120222246f68cf5157d3106774813f0e2630c46f18add199a3104134891d125612946f88bae9dd304fc3898715186206846668e0305ce0ebc473880d84d22b746f18b0d101a219a666c13f0e2631ce38a8ba292b32554134895898631c4409f4b258ed20342576cb25122d20a63c58c4718e5107e6a281eb11be246c479887b124238c41a781431e8d0d6e1ad86270c4622921adc9130c4a22520f5ce611a8a07ac4728ccd110107ae2b28ef110b6214c42e885f1052272440b8735184a3b9457685a90be61a4477481eb1736236a0f5c9c90e0e1d141ad84a912da1f8461881eb083d3dc6312889c948f12c45234573954227fc5314443888615ca5a2c05f05762d127b3cf6711d53dbe4bb88ce9ecf168c5d843958a5a0e5275fc34f1d7d3d8e63f82bf10e1333671888f9199a22da738c88110ee21f42b28e709e8b325c5de89fa9e43040c0994ef59d66220273dcec1119223cc43d82bf1236245c47988c910f631c43d2c7a51d6504fe4a8813f0e3639ec4738ddd129623ec1868f7f18323bd455f855310ca1ecc2a580c905dd291615b8a449e3b1ea4587874d05da2714045819105513afe1868bc09d670afc7b14e95878212142064e7b8e2e04fa0a6c121029933361a78bc098ff0adc15d8876805b31d401682ee981f23cc7608e9511912e6e51e887495b72164406c74d0f9b3d9c48e413f9bba2b6c09f84bd0f9a3afc60747cd92a2377425e894111ce1f347b78cf28f9b0ad46ee82cb05be0b847c78c7e827f04fc4a044bd85b60b8c73d413f929604fc4a8439b926637cc7a2413f95b61f340d0839b097a2b6c4738ddd123a159409f880d0d163c74427480d917e235c4448eb306260aec02f801c897b06841d7c51d0dd104fe56d891d0aca239c620880d129e1a2c427885910b6214c42e890d11062d4c45c87ef107a272440b84910c46017c38384bd184a178410483af027d203628c880c87372e6c77c891d1bba0e6a3e6c7cd1e4225423e6cadb1bba068437485190f9a3e1c13a8adb03e237940f98ccc9e432b6c6ee891d1e420e6e6ed85651efe24ac4418df107362942790cadb1736068477cc52f0dd12b6e6ee871915b63e1475f8f7112813afe15a89571d7e3b647908ef913ba310428e89d711a5)) (q (ReplayFast.packedGroup 6 0x18ec5d182d5075d0c8e18b81d3027e17042df82d3064607ee27381fb06e70acc13d827d06e609041248af100190c8e18b81d3027e39941918e6b84e22e8a191c095064613c41208249159e19726abc35b12aa2284314890e99e3256c4608957114e353446c47918f2232ee2a88d570a95074e0e9871c974f33c448e41d3974e0a040e982791ab60c5c28c894b0a3a13d465d85991adb23ec4a0894f129a220c486814309223b3265dc3170a320a0479c8583101626341e08cba901709a44a588fb129e234448683530c46202a65dc51d0a32005c72f84f3013a00cc096830304fe09cc59887bd035232ea35cc5490906160c25141d3974e0c5c0e982791ada16642e0809d09e20f046ad82691d46219c435886d14da205c39a8e47139624741348de3129623ec4a0894f1172220c30385050d71391e6f186210c0e252a6b6c4ef1cfe1e4404e85510a9600d46ab4a49929629244a648239cd6294a405c94b129a208c52941d3974e074c13c8d5a8c930adc15e888c83a709cc5d3859303a5097e1a988b904970adc15141d384d20c5c17383af0c7209e43108de304fe00346b685990b823994751886510d21d2441e825f0cbe2c2437e8e47179201f440584170c92031c2a781e103a6073417e824a84bf0b9c3738585131e150c03e81511346097c74081cf018d391e1348ea310ca21a43a4883d0c8e2f226b6c27f001a13b42778e6d074a0f8404980390b06263c6b686fd0aa2097c17e8e469d9b177c4fa8b209d4734c47168d3116423a8a75fc8fd112623fc0c68a488dcf1b9c3808425131939fe27684ef074a39c63c885509cdb13b45678548974f2e9c375871c9c872a4c7484e4188ae0efa5d3c95104fe0a040068431174e25e437e87e6974f31445d38aa8982f305c7454317862e24aa6e2ca730e0d0f3600e86f6862f0c5c38c83cc862f0c5c6e24e199efe2942700c71512a137161e68715128224744a8894b129e168c2b2868b14a210fc45c4d03885e153a3e3c7ef14c51c962a4855101aa165a190c3531692285c4b68d030e4a217c0a083210f8d324e27b88fb11a225446f88c93110533c64a7894b128225444868cf1129935f643387f71ea5356e4a5894f113e18946f44d3184d21c3218bc273062d28462528a10879b0c5c13983cc952f10c454b8c0d1d7a39fc6a14c93894a15945534c418db61fea60bc5450605286e3118c168baf154c1c08387060a175c50d8700956b168c6be40f5856e03d44e84a65806634fa35cc2c50286177c35c8389070e0c6418d83571e810f3645c8a65062e24744a588fb128237c47bf83cd10ce35f441d43cd925613dc252894b0f521fdc26d83cf079a2ad441dc27911a10dee433883b102a177c386837b0d812ad61a982b715692f062978baf8c723dda59dc43106d52bc6218865c95b707c46f24a658e2222e44a8892b123a129447d89411be2376427b88551582220c42c885d0fde1fdc40b8c551ea6136c2ec83a90c6a14bc74a49d186a60adc7c5456f8c6a3be22b6c917123623cc49288c914322874560447391ce252c45c8713125604fc6ee891d0b3214cc25288fb12a20c346ac8d5b069e328c2b6856f10ce21944ee87b318ea1cec3b4878f17823df21a2c1df03b608e40d44317805a0d144a588b911ce1c5438c89510e2a0c5a1a2c94b11ce0d1436b813f005a299445c892b129e30644a08a15121a09c44e8847294cb1b4c09f85990e2224744a888fb128215946ac43459296239c016891d068a24ac532827115e1299609f8271094a22dc456834f142a22bc7208ba2909f219c3fb8c34868b11cc016813f123a0d14427894f14ca27467208c40909f0d1438e477591062344381c7f314d63aca255c1430ee90d1609f8711068a09c42cc870309563904427890311b2229c5858a7115d5213e5bb86db1a6212943a68e0089572ddc2558933129224542528a1489571b6c2558d308e07376c381893312062364649888a8e07376c36d8e711a62129425488c51e623562254cf790fe50d1645b88c11cc215947b9432385a23712016c13f068a12a4473871b0059016636b892b129e243427c8abc805b1c4c36985b70b72172c2cc8533005a016401c88fd12ae089c76c8d591ab61c242b6856f10ca27743d98c751d321d0c3ca808a80b314cc2cc85cb005a1c5c775886710ca1e744ee87b30bee17d4369828512a2306447d884f06260c8c63a856d00b103d607a89e88953239c1a28713095112ae25286d90ff61d3c4328c730e0512a609f83450b321c6c1428e610b9614cc01689d111ea24cc6ac834f060e15b42b78ca310ce21943ce874d13ba1ecc25584a9097231d4176828f0e7e056439349d1894a1c5c70c4703994623c22b9c8fb0e06220a016c2851cc223cc49283071ab20d3c6ad8ca3088e21944ee87b300590d1609f83451296274438a88e713a21c642cc8573126224cc3458a911d9915ce3698285062224742cc85731c822f0c4a88dd91ea60c4c59d86f68ae725446ec85731105274647382850da62b6c1888baf1c8227444a74baf850a2e8a56dc6d30e223dd44a84345868a252a1cdc86519450d1609f8adb1256239c48e87190b321c5425286df07360d145d7894687373e041cd4345894a0d1256dc8e7027e2b6c48e859912561b7c2528e189c8314bc00986391716172409781251655) (ReplayFast.packedGroup 6 0x328414089450c421ba41728efa928b0f6c2b288219af21bca1edc957114e23640c68e16809b0c5c39e85190d4213b427783db07ae01346b847978a3a13b239ec0b30e322bac5d386a1862e2bac350873d0502166413f800d1cca10c40fb8ebd0cba377448e882112811cf628c84ed0e4b0f5c4c446a195d609e418b873d0e4a1a844c44725850209fc39286730f2e003239ecaeb1bba0c5c48e873d0b3216fc2e089448e7b2bac13f873c8e4b0c5c3928f3895d71c54059437381660c5c171871506e609d43e587191bba2e9c575873c96670d941b1803886e70c5c05987151cc20b8c3e583730e322e9c575c317016617042df85990e2a24744a2c27f128200e40fb8281001a10c44bf865d1043197c34289510aca359a1b9c31701660b8c3e5871506e61c645d34373862e02cc38a827905c61f2c79c81f104fe0dcc00b873d0c6e0d123e5c519108d1cf618b8d4304f23ce456d8c0d130d1c962cb85f381aa322c2a84373862e09fc059871504f2147420f84ef1042350c047800d1e722b6c60641eb831a224a0cfc8ef1206229c57588d8816707ac0cf8711016604fc2cc8ddd042707ec5bc41eb84e207aa0fdc86513ba3d444a841eb862e02cc09f8599033e07ac3888e6103f6107c792831104260dcc44888c317e22de220fc6371f0507ee7308dfd0e7a2de4432886d13ba1cd4778856517dd07ae059813f0b32067c18b853315ba07ec392841f1e4a07ac7a884050be6084a20fc63705a63e0c20f86e88e4b1c440cf41fb95ba0c5c059813f033e1c440fd8f250e4a10141b98e8104261f2c72e8b9a8e4b02cc18b80190e4a2e8a0fdc5c10b7e18dc16981fb0dd107ae0598e611e4a0c5c29980190e4a07ac75b8e808e4b1474735441f89ea37f40f5c1eb083e23cc43d82c5116117ce42989c91a8a2c844908945110e28f447f40b384e609e42f9819f062e146431a86e90e223b5c1748b3312a22504059859915ea21944ee891d0937159476c40b38a3218d437487111a8613bc27680b307b60f5c609849b086a1c92599c3170be614640cf86350dd209e476b82e90e2209fc41089870d4310c473286a117e920866a184ef10423d2a4bdccf50e1117ce13985f3033e1c44768891c8be72e0c76b83170a3a09e42f9897b123e248444b88c9120a22c43138d4c8be723f446288f1112623fc45686910be6189c15c818d14f63afc41385990f5e2cdc277497b9dae067c3888b83062e09e4678851d1cc225ec4a188cf116e25142f98e0c92f73b5c0cf8711170609e4678856512f6166457a886710ca29b44ee86cd15820dfc45d888d115e189c5e5497b9dae067c3888b83062e09e467885650a3a398400c84ed09de2b3c03f80930aa203545998151018e0ad46f18e7f11a2383442988bb12f62232678c9571206229c48a862719e12e0e0cf8b83123a1c4413c8ece9707067c3888ed704f225445c185991e223c0c4798897119239dc4584f1191f2233c44e8e77116d3c0e47d856511a2285c43289dd1cfd2e0e18b851d1e7213b427781f1159e024c6d1855101aa2e0a77dc27f163b003404e8b1c9df322a451e88729daf09cc76b4ef593922bd2774cddd1e453b5e13c8ed7033d383618e8353056e275c4ee879b0ff6383437b4ed99cfe23ea76bc91d062e18dc7c187111d9f3b3c39e434583060d12768c9411d9f23ec4a88883147a22e273fcac111712bd657a8e2d0e111e4627684ef1cfe0f6c3c84eb79d6e241428288789d6f140c284887a9ce313b42778acf1ce11cf648d88f91292233c44088b706a61cf257acb211e210dfe46c8ac11151074e36581dc833f0dfc0cf8af503a604fc2cc870d10ce21b43d487351da23b3c75b441188261044228849e9d6f250c47e8ed9114236ac4424af59d6e0c5c28e837f033e074c09f85990e1a219c3d48e0305c21ba457a8ed19ed223b257ac70d10da1cd443387a915ea3b3e75c88e695eb23f476c88a111a623a415e825b17660e1c03f813515e93ae647d88d115d6227a75bc37f03a60c5c31d8e031d430b841d7437f83a60c5c1bf8519098a391e5818ba29b730a8c5d98ed697df3a84479887b1162325446f470d9d722c2c757870c960718e47c1437f86fe1c7250dc8f310f60afc464437f9282074c1bf813f033e166450d88f3124621ec4648e3f120a237c0a18b6d0a1220aa50dca1b11fa3adc4aa890f110a050c4358503092236e250dc94f0d16220c28288fb121a3aec0a1849110550dfe0e9813f033e166418b851d05ce0ebc5818ea311a209a4433894b14da391c1e084f100fe24744a088fb129e09a4751886710d6205c434883d0f52239c5d9890d0a0612441bf8a1a84bf3a8c43387a904be23425f2c8f3049622c212fc25f11f52c0e375894111f6252c48e894f0c7a188434588e7161621a4435883d102e2344486850309222fbc6638b03041219c65f28670833f074c0cf82711c05101628c809505aa0ebc2028e6a9d03246c45b86df1d010dce47988ad0dbe0dca735c271012a0b54191c27d1c21067e18b81d3033e1474735419f85a6074c0cf8317027e16643748de30c4209a44a58ea510ce29b430383c109e20254735419f862e074c09f85c106463994138819f17453a0618888e486e70c4446d419f8a32025416a84f106e609f41eb819f0019139e16988468647074c18b832304e2))) (q (q (ReplayFast.packedGroup 6 0x1a9406a86190b2e08e422c84530da117ce2a4854b01b217bc1d2800c862f0a0418b85f3169d164e38881f1002218ac30d86170d4a34040fe80d904e62d44181421580220a042c98215006a0f9c27684f30a3a09e404e421584fe004410a87150b260a045a28d43128a304a5a2c28100220c5c56d8b448b27004410a8715174e164c5e58bee92e30f8c4b84593981a164c10a41d785c6066c13181d6981b2e9c00882150e2a2b6c18b4ba7842a2e9c2c9c71517dd08560088593182e08541408adb1a86310c5a58c0c988700442c982150502350c60b8adb062e303613f894583e200346de83a7089a165c65c8c9f03f908560088593182e25141f384ed0a3208524a2c583156a09e4555827f131230346de8e39128a091a60bc9991827152c606c27904fe36f472f45938b26154c13c827303692fd648886a0836b247449589411be222e421f81b48d7324746498940842b004401b80350b060efc13f82811312295c1f182150d712f2e5a58ab515b5164e2c98bcb13112fbe6ee8b3a979700dc01a82150a912e9e4cc8b4599fe35c259dcb3912a115b62b688b0862f0c5c63e80388b27164c38e42478c36185c12386ae955318c40cd861a943f0f6466b4945931e2ad41d3854513461de63578b668b27164c55a827904e6154c60f87788d430d4c6e245938022164c31786a08b27164c00c8999002209e42a586a104e61b8406a8dd30dc601f4061891d11f62f0c49584a5143d164e2c980110c622aa455a898907b2251430d819b06d52ad62c1898d131e16144bc81f5182d2aa600886310d41287e4958df111a22ae4441483f8dd2100c0ee46a18a92152c35089888b27004431885930aa6161413c827f050209cc00686cd107e25164c783a50a8a185c4d186ae907f0044318836b03361864342877991f6234445c891d125625046f8843f15691c9648e892b1be232aa366c9791551164e31889990b2615242a586a1874a03642f7c61b1a02185a2c9c3e9135a003225ec47b08ee185a24fc27919d9103e30c847f0c3504fe4888e08805b009c2bb87788023013438d804d002216d409f871704e6013400885b5027e3574392802c817f1df4441402d802201342da813f0e2614547368553005a09e473088d112a21cf424f402d809a00442da813f1aba2b3c2a880db0a2a39b434f80bf0e2609fc13c800d11a225fc32e865f0d0a254439e84bc80230134016804d0e36013438b801087ab1894530401184e60042137c42508b50166389895080230134008834b15ba0164389883e80b3013402c801104f20f541378add06961c4c468891d0d9a24ac25285ef081e25143508c391842164c4ba49458cbe389a207c599094a0dd401a86b1081e154c34f81f5128a1bcc2c9c59310b1251632f865687ab09e4008834b009a172c2998713088638141ea46cd92ae240c46c88a71f021924260c18d1b89127e24f886513ba1b343798e1315823a32221c933124a240c46c88c11116112435584fb06360c643d389cd1d26110c260426f8a56004c1738f5706ea00dc137483f994209a44a886a19c6a1c1a1eac92b11a22474441873d168a22e2008c01104f22b744a2891d11a2254439e892b094a17bc2cc83d50d4117be46889511d22219c2c9c7a911f6252c07a88b887ab07dc140827f001a10c467f8aa90cba154c32f8685163d09be295863900260b9c3ed85ef19cd004613c8add00b2013438988d1002218e44a8873d04de356a008c04d00b220fc13c80110b26287c01c828107aa35c2224c90306a611221eac49707aa085474b4a1f8b72036414080a1026617b47874011809a20fc59d8039050235c4217804d0b6e0164389827915ba14ac67f85530d3e3a2c32f86e9056a2544468892b11061cf43798011132d20fe13c8add00b20134389891d11a22e9c4a8873d1256129413786a19bc62e7c24f426f84de2cec01c828104fe125c2db800d03020f5467f883f0d42154c34f868503ea0894383865f143d2e9e026852b175d2e0e5c18975115222cc5ae8870970723d4462887716bb12946214b3b8b720c5a02cc04d0e2e0162306c90d0c1a252a59bc73d11a12bae110818295431a7c4074473810a21da224c933124a23045a2888a80b3013402c802d805a1c6c2394059809a1c6c224859904f20134389891d1bba3a444958867094a1d3402c894a928b1c4c0264449809a1c6c22447679e66232a350c43119fe1a7c20a8e8a88930134389827911a21a84650873d04e6112239ec35311f51a8613f8281001a10c467f8577077e212c4168a5707d912f6383886513ba22e44ba88fa893f09a4383444984d21c1c433886514da2774727876712ea35aa207c0d90a95101615b83cc815324cc4ab89151116229c05488d8862f2624059c033006a2cea026c317009a04fc2e085bf0b3202cc350873d0a321c64575891d1282328433d8ddd097a1f2c374862100d62514202827d002a09ec00683d7081e112424f8453004a2d7239ec0b30e321a840598715174d1a8605987190e7a02cc38a804d0d42333a39ec0b30e2a1cf4026813f0b3222e44a0891d12a2159459b8aa111cd2cde42989c91da92a5e15d8dc48e7b02cc38a804d0e3209f413d800d0d4310c454b8adb159a0dce01280230d05013618b804d0b82166439e85190d422bac1b9827901661c646ee891d1282) (ReplayFast.packedGroup 6 0x186c4d983a505660efc6c4454780221de4035444387ca1e5c56543bf8bca1ba21b6c6a90cb90d9e170884286c738cc1c042ff8f52092a016c1b50e3200b417f85c1036a0d8c38a85b9006a16641b383bf07820fa41d28c8703e2379432a868506d90efe17f836706c609fc4c38431074e3b7c643436784fe0d9c4c3437f95261c121b6cbc30e0a165c433436786c610c401682ff0b7200440da8715190e07c46f286550d0a154c13985c10b320f641d383a9133624746ed87051cc20d9c4334363805a0bfc2e081b50e2a09cc73085b916750bfe17f80110af60d8c1bf803886c7004401682ff06c615ec01c857b0c620db47334363862e15ec01c42ff836a1c5413f801105fe19ec03581b5005a0efc4c4800912e200e41b18dbd0b910efe38d81b486c70d8c64f83a70a8e109473e42ff84fe00440168317050206d438d845a836b09fc008802d036a18ac18b87110b3209cc1df869d17f218641e08185088616e42e08281001a10c41ec8c870caa2f0c2a9865f04f20bfc2b6449f92060d4c46c42ff9cc20bfc43388650f521fdc4ee85f30de6127a17fce610dce277417f86f3142e240a373c7a70fea17cc50b849f11f2347c47a45f391961d9c26d4443888600e21dfc011036a09cc388802d077e00cc2dc8281001a17cc1d28c8703e22d440fe89de8be7004401681b5077e09e4388862b04e616e42cc86170c361a140c2870510ce21943d489dd05fe127c7028ee8893f23046948902877f261c315831700121c5c22d431788fa120430b41b584fe00441df8281062e00b41398279093e00cc2dc85c101b204c400686e70d5e17cc0da8b668dcf2ad44f345f3877e09e40168317093e17042dc8011050200341398247036b0e9464385530369127e008802d0502127c00680390e2617246de8de7193e1b9c4d18303131e17cc4c646e780220a042a185470dce0e9c3bcc4570d0d17ce212854e893f1c4c22d43bf84fe004418b83bf0be6127c2bd8039050200342188c8715b619540358611105919d64e48f148be7004418b802d093e3cb42bdc6a903ee15de32e851f8862262224fcf290059116e2e48dbd0bdd0efe1df871c8893381437b43bf80220c5c0168f2d077e110e35481f7128a19721dfc011062e00b42dc85ef04e6398401c8243050200341d083a504720efc0c082790cf63284016859908862544379884d0aa60c142a7822501aa00a42f3845a877f09e41df4239847a08e430c444390a6272478b4243847e090c30c43bf805a19ec65080110b720c5c01c85ef04e6066c6b9823d04860a0400683a1074a178c2a780d505ee16d42e585990a6617942f386e90a3e0ad41738029088608940b68f1710ce21943ce87f713ba29f45c1897511610c5e0168011006e399c23e84810c2e18c424f412d862e0032016c12d0e2e00b21b5c8b9125623443558882805b09fc01641ef87ce3572016c011005a04b40f7871306d619ec035897113110dae0968011005a00dc20784bd0a9215442bb80db001a0f8c1d3861708ea0dac1b6c27903490dae1df82158a56104c0e586e883df10bc3538f5f0d3e1522016c12d0e2e00b203ec1f50cea195a016c27f025a1c4c016801100fa19ec3188273062e0604006821515423c64195803901b209e40f74215825a1c4c008802d062e003403e863104e6060433d8ca11bba188410a827912a207bc06c830100720dac2a9869f0de6089442f824d0e6a0db46ca88bf1202229446b82bd17a50db6379885b107a307c35e436b901e152411283a51e4d07be18b800d0c6209cc0c087130cf615442a583a50d3e1de40f78e8f060508560968713002209cc0168ca11bba18c4310830504f226942a989510dee216c41e8c1f042a3b0c6ca407d805a04b43898011048e09cc18b8dbd001a17cc1d283d90af61a7c1b5855100fa0db438d812d0e2619ec0088619047a1a1434f81ef0aa609cc2e58533101a089413c816d0302374c4cc801703ba0ad42248e050887236448183530885112673084490dee349442c879d05123c6c53e4449889223624ccc2e71eb52036019880c86db07bc01982730472066c33d8181101a089210ac8b911f6234410a889e805b09fc008812d0e2600b45d38281001a10c401c86a910950c5e06d8317133104b613f812c848b23e44678ccb116d08565f88706825b0044122862b025a1a8c25e86170aa20f8c722412d848a0854008862b168a0d94096836d01b209cc2a8854b0502154c00683a513aa06d24cdc2e510850dfe21786a7135d091613f8215048a0a0471e800c862f3d64555424584fe091217fc8c511b23cc41bf4245862e004417f82150492091406c80db13e6187c6de8bee848b004410a8bcb05fe09242a8854b089a10d413c83a5048a1de217fc317042a266c06d82ff001a33fc56d897e979708540088b45174e091c06c8551074a26225d3c0d913352d162f789f3136618624cdc551128b10c44c34317842a004413f83168493092435746cd8c8e3c2c383431785020c5c13c82fd0a9615442c286cd001a0e943bc8249048b091430f46cd8d9a003218bc00d0be60bf42c285510d9a0e941234215842a0a04008862b062e1a8c30b83e31ae1165e3fb87248b27245c48d88f31432232218bc71904fe0c5a229c0a113350c5e3888281002218ac18b800d0be6164c1d2836b0aa2)) (q (ReplayFast.packedGroup 6 0x1ba41718f148103144437482e311f6025c28886e9056a0b8c02980811c9a22e400b828b063a252444588d902860d4c146838702da09340ec818513d21ea443382ac81031efc4e48081115a285c45440819c9a014c3e1879d0f8a205c3df89c90f52320c146828b04160ab44818877118a23c447c80810a121c241af8cd30aa6156466c87a511ed0ab618e8a1711b1097e12f87c31a9a1e7445488c517ae230a12fcb7910ce1e7404c8e8312a50266156828b063a0c4c46d40978a221c4c04c86e91f06272c169825f012e2dac2c6857f0a2235c418b85c7025e13c41f283b909c935c62888ac5136a0f9402783b91b8d35363df89c90f861ea45bc8be71b712dae04c8f830a221ba4169871304be025c4e58cd915ce208c1d08887877200940258076904713c4276812f1a991c366b5848684bf144404c89cb1f06097c272c4d30096371a12fc0991f0614444e586e905a6097c38987150e220ecc27289b50b32262447388b911061c3443687351b3223ea141c283119d139628880990dd20b4c4e58f8309ca04342bf8c8f101704bc24344e581323e0c28889cb0dd20b4c12f83b3056a1c54388880b158a100427280230b1e2b9c7318487006609b463c480f961a3abc38344e584be0edc4058ac51aea0ecc014804f00fe1c54288800d00ee134437e8eab04fe09a440787a910ce3a8c58684e4901f36e4468480b80fe1c4c38a8599025e0274140870d10ce21b43fcc7a90e6a144e23c8db9050722a443988c5192e230a12fc51119a235c42b040998e261c5438885110c721b8c31880990a26023c04a8bdf150e158423e8863106a1fe42e38a8b06e20734159408f8e2a023c57d8cd915ce01c4034802908ae0ed4006827f03a32bdc380408f8e261c54288828309e213b403f808f012616640e8825e88f322dc47c88cf06a6092a0e8c02312f20744035883483a3008c4bc85c708f219e40e84283804e1c541e08acf1932203c66c86fd05063a2c4054283804e326466c86fd159e0f04310871503a209a4141800b07d611f44da807f1046378c443482391b623fc41188fc910f221c43387a914da181c71688bb0496234a443c705157e13920e8cae31d56003204cc6310c72188438987150e22144404c8cd919a220d42a986fd04e609c444389b509e216645b583c1159e19546f1888304d20742443c09919b22bec31885110c723344371817d04e2005c13a8273106a218c31087130e2a1c4451a8033025e06a456281d507823cfc6f18d79110a21d4443882396ee208a6bcc55304d207442728b0d10ce29b430389390b3e250a0e8cb7910ce21ac53688170c0e25544a18beb121d026631886390ac235c413886390c6215846b8809903a22b1464c80250b1a01dc57341d18a2218e40dc8c890c6215846b8809b0dc61c4c38a87110b322dac2e380371af213442a9858d0dfa0ee44b4827911f6220c772886b10da205c39a8d9503a2366445f8beb116d366664b89409b2b239446e8beb11d935e604c801700ee009401183b904da002c0c182b103a93226086857f191115862888561136935c62888d4d1ad700d40978a0515893536243809d09a200242c683b899a3134c6e38047001226d477184f09387021427f8c56812f33444e18ad3008e025c08685c7171612040e58dae94bb20b452e8f2a901f14a44074d45923a24dc2aa89409a3f2cfc49f89490aaa2492678c8b9126e2504253855510a917e62fc866e99c719bc2fd87fa807f0c7401f4755919623843aa88f49817307c75d4ad9897a10d23ebc12f0b911cb639687d7094a302c26d8ad900060f4a659c1dd03b609940c14c938f0e00e2600c4a7094a249a3c3c19b04c607722d0cb3f0ded0f2e19c8dcb0051028e00480a2832701d417085291b36031a018c1930f061e1c3918031095e16841e584da97cb2de450e8ef091c70c7412d8c01070106b618e86dd06a62b0407881ad10bd16264618d2b115113962bf858911c6167c47241118b7e1394123410f8222043c1514b1191f62c4444f4b5b8cd62d6a455ce3111552e6e4728b9b1155114e05084530266040c2a54ba5874a0fa2549c9dd0f663d44549430f97ca23220f9c1f11bca07ca0b3c16703490bc648d88f31162325443d41e78e3e1c9c39d876d03ce0c3c06882f095a32b445d242578cca095c35e4c73828621e23ddc197081d16962d287ba84071b841014c438c62165a60bc8df1cf62492609ce3f124530364a1891b121631cc4944bcb82522e0e5c18550974f253c4a08883113e38cc40e88fa970711dc1d28cba96e704e45c34b5187b20e9a0d9c1b30a9529a62fa8a688ef71dec4b64b3b84ce05f40ef4adb803202f2549ca9311812ad6039829880a301446598f6516e52aae06b8cba92cf259c0064aa19d3e2392549c8ef19c6240a4f3c57f09a926be6e784ce828305041c149a58286220a4d1c3a50c2d26661f48616930f22e469988e68df70b0c4374405863a101200ec31d0df60adc00e496182a204046cc4945801a203e03484d2901b14a4672807305c23cf429482e112c201ac37444d990b227743fb84d917091e960dc854e8f2f149426247798f4a351a373c1b90cb90f3636e83cc8be70c5c25e85508b2f1aa466a4215881e0f7424b82148af722ac46f88db1186341c43a456d897a0e942f743bf8c6206741698d73001a) (q (ReplayFast.packedGroup 6 0x1146ee862b00ce1e2c42f8735061a0d3c38b849512823a8428c8017028611ac6a38385049a2344519889e81db1c5c6f880ec864f03b4022802d17c6144a076c717128203b4495862b0e32019c24a8711008a254427a8ea104e637740e9c8fb110612ac15740ed8e22254438c871700ce125427a80450e2237740e98941014a135c2ff832710b2214c42e87ef0fee272440b8c2514a227ec11a80ed04e2164a076caf90bb632ac62a8a5907e603b4396835318c90c9e38c8067008a1c446ee824f84e60aba0e9c5130e3223ec38c871700ce1c4402281d309ae09c46bc887283a7135c14d86b8808b1c5c4a084950a2201142d1892a808b09c424a85111a4213d438880670e2e1c641bb804501df0fe444540458c561c6438b8067092a13d4690851104e20ddc4228017008a0a1412785db0bb211b443388650fee277434986f70de603bc22089a5118a074c17583268d271b5426e8883010a2342236c27316f1093e38c824e86ef23d44658a7f13ea285a022c62b050a1c6438b8067092a1c4469088450a220ddc1388941172212d427a846d008a23d44658a7f08a727d468c4045972212b447d8b630ee2114c3fb84db07821a4c432886b0f92205c29b85390bb6176421c80e50286011443946938e0a1516342861688a7205443385db1432050c4394377892a1444690862b09ea1c4403387170e32114c1bb8685199e09cc1388cd716ee0f04383886710ca1ea43fb89dd1256151447c88cf0d5a22022a2c5a309b61b541578f3707f3240c1fc88d886ef09dc78485110016185c30c83a107c628fc2a285c904e60dda2a2c03304e20692229c4950a2221143158453134612f44cc4453908a06e413b84950a22348438887170e321a1435186a504e209cc1b7869300a613542a2854108a600e2349c51109ea39e4433886d0ec61cd4349894111f6220c44f895388d6239a349c88b114e25244818a4f1229129649489330ab2249a033c2710e2e18ac03389cb094a14446ec86928f6337345fc46938e2e019c16f87110c56272c25285110f62347c0168edb0e322ddc7c18519002e2cec44589491206249415f81430ac6159c4a9870716921a146b98185185e0a843d4869312b6333c21889a892a7240c433886d0f521cd45748b1b070d1a4e3e1886703621c1c1848692894b1c444a8862b00ce272c25285290e2e37623d8cf3111b11296468827309490fe66f983f9142d129631587190e2e019c3888941139613d43d88ec5182e3b6c2b284a51116240c6f987028f6318ac4e584f505be1c643cb801703a6220c3d888e111370fe450c47b1925628645388eb283a721dc47a88db0b46021451088670f521fdc1548b85030a0f040e9861c8ee3222c45389491206236449f89151266050c4e1800f010a1dc23b0c9c91a310fe643387a90d59019e2a9830b00ce18ac26884cf04ea01b43d840678e321c5c185871109ea14a4288852507f22504288852900ce21dc462889311ea0b0404285a304e62de446d88670f522eca033c5110a522d8c03388cb111e21cc2d18e2504e6230a033c5690ad61494288852909ea12d4142892b008b0d4c50c85a310ce21b43d487f70e6a1ab443788791b4e09540a2873f0e761d5c3938a4700ce021c629804487f3222c4538949120623646f98933122a0fe40a182bf001e021467e876088db233443f88f7171a0afc23647b198b628c233ac3a1146111b627a8adf124e21fc47b889b16ae003c67e81430ec10c2e388811c849f19d4408411d8c5635c475087170e32144c08e8d1f06161c6447d862b1d42220c3158ea116c61c5c68f8ddd11a224741a981430a0a093c68c8936849f2194435886d13ba205c39a8d0f0de6176c2f083870882346c2cf85a70b521cec127889a8617222c48188d9124a24fc0a185050b3e08ce5598d18823b144c31587190e2e37746b88ea1005a303c08e885910ce3cdc15788a71206236449288ef16c2285c2828599061625cc686411d92a2239c6ee87a909ae23ec5bb8b63061a1e2c4a98829146e214c5d989c90f62356408e846d0465303e3158719005a144c38b8d711d423b6c4a88565181e23cc3e0830d13ba3ba2607c565181e21ea6b8c717128224ac38c8d71005a1c5c5c887111b2a23ec4688a19110621ac40b88670fee1fbc38b8d1f16260b841b38bc3003213742ed807f026a02f40298937197e24726cacd71005a1c4438b8d1f0e322e4428988fb1af302946ed81430bb620444e48d79142e232a6bcc0a50d7135c638b87190e2224ac4a08ddd16ee07ec4fd4d338b4627ec4e08caa980316ac6554b139626300448b4b7796ee3aba65fcc3b12a12f96383870517af0c545c6c8cd06a623da589cc01162529fe43e892914fe23d25b5c9030aba23ca3aac933122e1b6c3aa49d996ee0a8237cc30d0df1254e46788c511b232fc439882911851fe62de851509dd144e38b894089cb18dc4e542ff8ac2281401a8486855b34cc7658b9284bf1bcc37b843d01d20c9a105ca1706a60bfc4334099841616644da807f04be3bc42a98ae7191e014c04c8d4d119e167c46640998a26276404c425f90b21fe442f420b8a22097c02984d10aa62f92023c511008e020626884d308aa0ee400483a1171a027409784ec808f14440408599158a26d40238dc700ee0e8401283b8810302043cc89c90a22) (ReplayFast.packedGroup 6 0x22dc45a88ad116613dc0bb8d1903f309e4454417790ce21ac3fb881709ba29dc2ed807f1a8222ba030c2e7005a16445c887110aa6018413c8177108607e448d8923122e0d1448241f9805a16445c887111696154c4a081f9011a0ec448087cf12790236493808d0476241a1d8c345078a23c21a2ca771022272452d41f991ae233446588c703f229da0bbc27900c200b42c887111696154c1d88941178218f45898b9102ee0d141e283f91276215c46b43f992721f3c46943c592121f3c46343b185ce2e4447989191246232448b891f056e2d5c31f820b0c72004c297818500fe03145328db0868b18f45c88929120e3a9411dc9f516e107e64fa8c7a82ef23d447c81771201018613c806082ef23c442b88fc82df1a2c65a406185ce00b4589859117221bf43888b4b04e6154c03088f31236246449188c9122e248468c886510d61f2440b853714ee105c48281f90cf2210c31c801306890186016859116262e4437e87111696154c175894100c2235c46288cd1196235402183f90faa18c434286550c2e11346ba404389ee1fb436f886710ca21ac3f787f70f92205c5778a8d008605bc29b8cc902ed01860168937005a154c5a585910e222c4c4a080a5172201843fa881310ca023427b84dd0bb601fc09a8b2b1a3208ec480408d9a3223d2030c6df005a2c4c5c88b4b0aa61f2403088f5056e082c3fd816f0a6e29d40208115011a0e7c0af872880c32d2c47d82eb005a154c58989411722273427b8061151a1b7c57787c90ff605bc29b8397087605dc40a87a90fee0d4426d80cf07620f143f1417782ee1764067845f0fc5207e47a88ad118a207c43b4b8b919a22a443984a710a92dfe4418cf111f52dc653c893092771b7c5d8893b11fe1f3c4974b6b97d22734409885504751f3e21f8d1887631f2436f87fb02de0e5c067876d0f9e0ec249ac8b511ee24d442a887e96af241448c891b122e2c4c5e18abb153e28ea3f8c4910fe12d2e01687150b212cee2cf8d669637337c4ffc9ff18752b9636d84a70a0e30ec25d8d0b00ba015c622475d8ab21d745944a998bea2f6a52bc3d9081b0ecc2064a2587ca13b42dd844589e2111427649e180ea162c268480580720694733469d862e17ba340c59f123518b65f189408bc3304c2ec4457988600e20e3c617038e187a19dcdbd05af185c52b824684d7186420786ae82f304c45724129807215b4402406d85ae09d413b8631001a01b438a812908ae1a041e58073052a0cea094c7150c6201b413b8275001a0b5c33d826b0252113c22c8b5109aa01cc14a8a9882531c54318806d0cf61a0413b8275001a0b5c1e5802900e62cec00b83d90d8a185a036c129052a09d403a897900e601b416b800d067605e4014826503be005c1ec8b510c9a185a19dc457076600a400b8a2482f3165c013844f16fe0e9c5a88615002e076a094c6310b2e04a46cb82d71b1e1a0c34e8b7e825318c416b8d8f12f20cec57d829902f209cc13b800d02c613541d983a10dce186c35381c11a0205240858129072115c65cb85e0865f0674316857081ff278421785bf0a9203fc3538b4b042e0cbc4bc8de495f323a447e88d31d662212578cea71bae153a574c59f169208d46694adf8012371a527cc5f1382318a523c90311e62dac253875d19bd116e2a48c870bca116a518cda11e9126ee538880e846b1c1411a8708935318ac318801a934b12442ac867c8fab32d44654573860e15cc48e4775925623ec3ba88e688c336ac44143d3998e155466681770a7214dc2ed8461019e0e640a1876d11121f5455d83d29333115c26749859ada230e44289551286281c4874875899e134422b895e906314441ef862f15a620a65c584108fe3050c28485e08fa3167c651426d843a09b23d8c9790e01102e612840a8ee3155425387f08eb3318c2d58bbe8d7312b42d58abc8d27021468a8c34807f1b741a982b7007d18fe2d58a748bf3133c2c9c541074d12de6db8af089570b7c022448b8dd218dc38e446d89da13c42e08a3488d7134c22a8ae681df03bc499444589d604bc2f743218b3e29e2185c04505960c2a130c51105c2064c03983210186031c38a89ba81e736345c4406391c20a843d4886713f5008620a810908aa0e8c1308028800727744e684a7187e1bcc25d820f01e6111439d872b00421d643e8883108da000c031846b0bf21fea001c003076111b64e684a7097611143e483ad0cde11ac031803d0ff618fc4c2446b939a12ec2228a8d19c61c7a220cbc710d50fe6469868b0b3e1c121f9c68b0c4613f41c285a30dae2af21c2ccf708c90c862948193101a358c67284550b2908ae2908738823b1bac02282df0596019c38c811d0456144c19082e1056a17fc2cc85a315a612dc43e882904e623821bbc0230b290c86289804505be0b2c375811d05c20ad438b871904e60e14429837713922dc2115c273045509564e188828457011416f82cb0dd6047417082b500ce1c5c38c8b7712820e14429885d10be0ddc4e488170e6a21d446e88db118622442848143045e09542f08c5d0e0e08ac2458320870b019c38c82ae86ef2ddc429885f13ba272439a89fb06ee21f432089d710e50dde5bb86eb18e23d34462851113ad0c9e7708b78808b1c444a8871911f60c9c02288e681db18ac3d840458c5603b475088830e22)))))) (q (q (q (q (ReplayFast.packedGroup 6 0x1444f38ea701b61c0422788350a521c4410f8c8301aa01da10fc71100a220d42928529002e023c370857f01b61c044f38ea7089e19fc11086e5043a077c38a8f1f04ea09c416b8d5a81b7014441a8529011e279c38a8711052615fc7538c8300ee2bdc06ac8011ea902be082821f052e0d02028c08f1aaa0434292857f1b9e1c440dc8c8700a21522047c71511f62534388894f04e615fc388808f0a5202bc4f3828100ef01dc6628f64815f023c29286e10a52144427a87130afe1c543888dcf01b206e42a485990b8a17246e8847d0c2e3a9443588171309023e389857f0e2a09cc38884cf021a373c06a80d91906054406d808f04f2356c04b8b2b037215242cc8ea510ce29b46fb408f84e61c4c2bf84cf1b9e03640868c830e2a03540a880db0e2202c4057808f0356096c4a58d5b0c4a2a2c3748df100d6197c596408f821a09cc2bf84cf1b9e320c05780b100fe1c4c06c871501aa054406d88b904f21c446738097075e023c4478e070b32082a06dc57f099e373c06a80d90e2a1c4c0a8810d04e6320c06d827f1cd200342cc83b313160e8413c865f0d3a188437186310032031403f88b91076082c447483b84b62cb241cc5990a9206e40d942d7801a279c16b83a515e120ce2ef8a9f0fe51a8634586a0835b0b0c0d64823967e1fe64ff8ac08ef70d6463446fb9de6255a09bc137113d0c7e336831f13250b1e16388770df621c2163c77b058e0b14449477b915a0b244464775827638523b7cc95177221ba395c00b00121f2c28c83d705a613b4278812f16391b0e4888c7f11591afe4428939128635a445d46bd9ba21abc01a8aca8d6b09c413b8dbd1b091a4e20e8da88d031a0448c45d789da13c4411812f090e134a28dc92b0eea12b449b44a9926e129c48e448d86b2265a22fcb910ee90d1656d8530862b0c5449b428385420a0a184c13b122e232470584a882eb146431783df12e61204222413d8c62258a09bca2d0c76243402c888311f60b244a7825b13da24dc1848137027624742ae813d02ea06fe1a9883a82eb157444182c911c605c613988b8827b23ec4738c19055e0c34419413791f60b2412d89b50ff213c42cc847d0072089c09b865f18fa239c60c830d07021efc4e48ca2826f23ec164800f04b604dc13888b9189a25d4346885910b6217c3c4883d0e6a06fc361813d17a605c42468c60826f23ec164825b11a23c541a9886710d221b45f887890f5220f439a81bf180e369c35e838702ea1a3409b877a86131bac47d894f04b632844a68c1f1d52313441c8837117227744e48cdf123a09c44da85991e2908be1a787d1177a08ba129c5db16e617620f2c45f0a3504ee6ee8713123a1ad447d813b121a2b7413988e7128207944a58011126e351431687d110ce21ac3d487f7102e094c441852f06123ae431c8b03002624ac27b8c01165e3332184c27115b9094e28288cc83cb247409d890d15ba0d9c35a88fb11aa1acc13888830c5e25044688693125614641ef84c5002a20a209dcddd0e26377448e86bf15ba09cc35a8c1911f623541a2892b0daa13e400f88e7128237c424889fb0882219c432886910d621b42b185670fee1ecc41e88170e6a05142ef813b04a60794184837d13061a3c2eb41e585de0bb462980d10eda1dbc39381e50e551afe56e82730d6a306446a8345125614cc62f886b102e1afc4a08d4515751afe3898ddc8d6b1c546ee43459bba1c546ee83450e2625021a2c8d5123a23ec56e8ddd04e630641f888e70d661244281834514d624dc53b85530ac6159c35f8ca310d221ac436883d102e1cd42ef814311063a8413887e30c42234444f8e3314960af435a88568d7f377446a88fb15ba09cc60c88e70d6616642d385a914de152c12987070192219443487b3107a0bbc7c686be94ef247456e8ddd04e6239c47d88d50922140c53589370d660fc41a28c1908821664537870710d221ac41e881710ae1fc444f87e3110529be3428c1f04ea09dc6458ca8888311046514a6b8fa2167c2aa8440868b172c008862d1a8a0d12532c5a31165296e04282c10fe629ac5d9484f909e34da414c82909d925ee31487ec927b337429b493b98e623c246ac8d5129d24d64808cf5194523563888ddc919b23ec60c897a90af18a460d4855890217223f6cc1b10c22afa3f1c6311f051196369846514de32d23eac6d30d991f3e2678ae10a990b461688dbe8e53002c5d546df8dd218d438e463f9a4a17862ae89368b23267c53d443b9ac223ea219c707143a394a208c85313921c3a1fcc6570cba113c21943ef973e285a084c071021213421e9c3e7062e2b121e2cbc516450ec629780130c72384459580091a7e00d41f78410868b252c4a7823b8ebe24320fcc5e11235010e4a0802d04e62d2c48e804317c62dfa021c91d008600b42c887111696154c1738b030a3a2ed4316817704f23a420bbc94f10d6205c030ca791219010e01685910e222d2c139855317222c4c0308ddb02ee010c479891b122e21ec55382791191010e5c889351282010c47a885510f9010e36f82eb03f2219c432886b0fde1fdc3e4881714c62a3426d888910ee0f4c5d8804283f3317c0fc829b06a6207a0fcc1f904f223120fcc279171505de4588871116e22b4459869303f101860168b130b222e443888b4b04e6154c03088b1117e) (ReplayFast.packedGroup 6 0xf04064817482230b9c08841d780f20b9c0088111002201e40e1809d0c6200b409d805101fa12ac09f8599042505d65bb81750fea1c920bac13b152504fe01a80d515c6259a089c09d00f2004401680510d0a044c38b86a5135604fc0ba41c38a3a024c6354175827607ec407413f8c620674168896315e62f2a089c09d00f20b9c00880fd022314b45da40fd80a21c7204ec07900221f8c04e40f982ea27e204ec0510e321c6c5f7407980f21c6404e40dd8c620b4c3e5827b002e027e3c28a330432060a04ec09f00f200b438b8ba280f301e40288ca1005a04ec4a888fb183e3584473407980f2004431882e301ba1c6c04e80f901fa077c0eb8017007217044b940fd8012001c04f802d00a2060c013802303e210d456640f981ba0b8c03c8007013e004431880510b7e0f9c4b981ef1856397c00b81df1ec2060a06ec2e304c61c6c1c7838b00f20044318805104fa2fbc5da811101ba091c01c84e901ae04ca06ec05111a225446508011005a04ec1f384bd0c2e397c342854d0aa63a6c58f40d5801200d45554079805a004403c80d50016027407c80fd1ae6061404f805101ba256c445895d11b23a744608689152d037601680790016004406a809d01f20144650809f02261c6c09d8b7708660372089c09f00a2328433d80110c6201e403b80d5013a002c07c80fd1ae600b430b83d9033639240ff8113002e04ec61b81c303be093438d8b77183a25d409f8c4717a5070e61b816d03861c6c60e41c392ea0c7409f87a2822700b409d805105c6070c0e4834316ee089434f854d01921d542bd84331b9230da07ec01100f20354005809d01f200b404f8051194218c409d868501fa2aa40cd823907b2005c0ee81d9056a0b8c0b68b77101e219c432879d0f52277453e8e85109a25d445540fd802218c403b802d1c921abc01a8971042a3b7c1dd854c81f30044318802d077e27f401a80330d5d035600586311b7a023c554861b033a1af204ec05117dd01e600880511942027c318802d001a1eec0cb89ad0c321abc11e8033013a03541ef827b00f203e4171883e81f323ec60b8dfd1c622e6a06ac0110c621eec0cb86190d5e08f404f802d01a90276008800d032e18c407c8515137e27b400b809d05a6077207cc0110c6200340cb86190d0a00b409d871b04f62ddc383886710ca1ea44ee8e851ca603762bd88e081ab005c0ee82e31745027e00886310956338416f8277013e035418b8111048e14c420183d91abe003206ac011095618c46678077002209dc667800b013e3384255863100a2350c5a8833b0a61027e16f801119c218c425585e50a5617ac00b8d5f001a152403bc42500ed01e665080791bda04ec6f986f510a6272404f85a318663dbc472409f8276232c49788e11d8a1a2451b407982763c345ba405180a201e44c7809f01aa0cf406e817d05be0a6413b8db281bb014403c87150af21c44008802d01ba18bc10f40dd80a201e406a87150af21c44008802d04ea333c1388d8507b2087a06dc2750d69035638a80790af2035404fc71500f2027c028801104ea15e406d8277199e3b7c06e851d1b7a164c27640dd8e22014403c857901b600b410f805100f2263c04f833d005a16143888011199e154c2bc80db01ba09c407c8299022610ac5e18b770c62091c1e080fd125634cc4a041139786014c388813b0b3217146e881130c62185c1e080fd142224aa089c5c51ba216645e18053027633b407e8f170c3e21ac1e08817142225045b8890681f3027c03c898f04ee09c406e857901b616140be8295003225ac28e87fd01ba01e42bc80db0b061c440288011005a1b8403b8d4f1b12154408f8344813f01e42bc80db0aa61c44028802d013e0a5c07c40fd978623cc48b8c1311be246c2d1844081f3253c5e188fb128224344738df10922110204fc0790af2036c3888051002217fc016809f035625344a788b911ce2ddc46888fb17a2219c3d48ccb10ca1ecc3ce813b060e34ec08982ec81bb01e42bc80db00a200b438882e505ce0b54170809f96ee04ec18882d680f31c4c03c80510022036c06e82d504f6027c00c827d0c6206745da800d027a103c1d2845a813f037413880dd00a2004413d807905aa00b413e809f0e2a1ba407c8549062e116a07cc71101fa01da04fc0dd00a2004413d827d001a01e406d829705aa00b42a389710dc238443eb854b01f2027a14bc2d5002214743f1809503cf09c400c832281bb0144016807901ba1c5438880110fc6036c10f40dd80a21f34028802d11ce1c44028807901b600441d7802d0a661c545bb894d11a218c45e1813b129e23ec4a0891d121a302c4958df1092234cc4278865174211041e083c30112021c3d985fb0ace158c12381e7117200d42f9829704ee03721d7c71500f2036c3888051005a087a16bc8eb11ca23b446d889111ba1a245e8886110ad036e0288011005a0d9c5e08e0280f301e413b80da843f253c473890d145a23ec4a08c1f0fda227a06dc71301b507461698bb481fb113c0e840798e2201e410f8b090e0203f42a74297804a2c243ff421f80f201440168acc80f301e4389871501aa1ffc2128f0880f31c440288011089e01dc33f8b090e261b8c03c80db8e2a0356028802d174501de03b89a315b1023e1f2861680ef11ec3578f6b006615b2028c57f011e)) (q (ReplayFast.packedGroup 6 0x15b65c88f528acf227c47d82bd058623442b1c27111710e161c2892a8a2f01cc29481930e2e25aa093c7191941001e28b8127000d145e76e812701bd13a628b896489c316bc1ab870889b30c7461f44bd85aa210a25bc05f104512ce3188069072a09ec1388017013d128628c83df0e3620a400a82e3176912661b38218892f14a469341e78a3a079a23dce570ac1115e345845686830b144ba8dbb1a360d544c1421b8ab2166c5528b22821b0b4c24540998a221c4420f84e50e32072438b8098815f14a437440138a5209dc1738051047a15fc41a810d07fe25e4057834100d6086c0ef80130371116e406801088af0b0c1a984c0889f14642628015150a18bc1ef88290bce3572221c68f06aa1c1a220c5a919f5000e4e68003187510d60978db68867145c5ee442b85363532208c6dd13a110261bc8572880b04ec2d0433d89ae0cf2201c4ff106504a600581288803168c27043e78586238a1e1c29b13b10efe005867487771b7420243b78db62d6a185c4ab061501ee36e8df880d3370c614400d80d20032024c04900190026004807a81c3002407040df8012037a050c0090141001e00380de875f07fc06ec27101b90e3e31184b2871b1c147758e5a852f21e4440829717d90e2e35f891e86db234c45088fd12de23a21a2c92d0c4a22621a1ca4d14c223c2027c04f014102a60548902867b3e1c76484dd1476021443c433b96c621dc44982c111890c8e47288cf11f22204381892885af04ec492891911be21ec4798db512350ab64aa88e91272228444288fd1286096c11742979102167c43f429591de236449988a714b6222a0cfc957033e29c437d4283993e0db2140c99b0e3909f62cb80390d4e28a20f3c09505aa079a13bc0710b02134210cc01904322eda137c0950ac109960dc826484cf156459d426590a232dc32a4263867e2d9211ec52900a215fc08680710f61087e31780f884330b8428e8ce504c217b454a41c38a3a0b94374871503fe070c140827f131236f42218c270bf2327c03584b70cf506d60da83d313120f942224213958200fc2a98c5883ff14744b2827d04f636f20fdc131168907c600881c300c603fc22b41ef812e066a0eecda1099e13446e783b712bd076e039896a83b3149436f41d78e2e018a095c511083e3344088c51109c9018e03b807900a2328433d80630c4218e40358dad128204444a78e4d04d224345268837139218042cc8273034104460288dad1282328409581c7125633642a986f310b2216c4298a6d107a27246508269121a2f2452689551642044452941c79942378c134890d070a2a6c4aa406380f2071c17382df00c601440e382d311a20b7c45c82e711060b8c03c8ca1033603bc49580850f6e23ea0e3c05100f201dc0e3819b0dd2149420441cb929e0fcc4a541c780f2148437441c18e7a38da0cdc5110dd20b8c38e41758f2e2432095c05112a104462cc83c1158901de03c80510c62027402585250a42005c08884ab05be357c33d871d0f0e04ac0ef827702fa3684006807702ea13541d085491ba2071a0bacda100ea132c0148971094209ba095c265071a368413581c10532333c03b8af0822301e404e804b0a4a005c288863102220b8c0ba819d0c6201e402585110a4a027400b811105c605d40c287190a22148445c8883183e24ac6f888d105761c14042812a82eb1ca4659411180f202740258525002e1484288805102221b94318819b0e39027e31882d3013d04460258079013a06140ce85210a22234408880510a22148407784f5039205d44688e4d039623fc43b88f911ea168c04284d9054a1a543d488671609072e290851113d21ea44338df1142d0726361887311520b14462419b83ba076c3948267030505d646885110a422fd443b88f911ea0214528812b94e20a92089c3531159044645688711166226c45b40d7919e168c4654063845636b42ba8f428097012c34280790c622ed416982e319c20274028806312a21c7435189ab01ae05d4088861b03362eaa088c1110b3204ac54881130aa626ba09fc9c90e09044e72684488223065c08880d581aa15446168dc68223036409f40d7809618c40288bb505c6018c38e86c901ae072c30a841281af18c403c804b00a22ed417180630e3a1b2452b86cb13560274670861b01ae03540068dc7080231e206bc63100f2012c0288bb505c61c743648a5713560b4c4a8868519c239342cc812b135e154c4c48b7708223bc2031c04b00f2338404e822b1b5a15d46418eb10a9d012e03c8bb505a60b8c15a805119c218c404e81130222075c01c80f90c32185c0c2819703920f6400680d7009615d42dc87ce809700340288e4d12a21c7402583fd0da2197c1408b7703b22a8472980630b1107665bb885910be1ea439a82828097003402584d283af0f7430e81cb0826125c24c871c822718c403c817519aa044a0bacbb505a6338404e8631008e16d42ba8c8e822701e43188bb505c60144670809d0226254438e82b50c32185c0cb81c902ea00d41f4819b9c962b7a0bac03907c6003457e82810cbe32dc2698053055a22e2089c22b1b5a15d464181b91c92153204ec52905ce2ed203cc01100f20b9c42180110c62044c08889fd013904460cd8d72813b00b4008863100f202740eb8039022203f4255811300a2288c30b85f31786) (ReplayFast.packedGroup 6 0x2504052859311f6050c20983fd0b3e24dc2cc85250f210ff60a8890d0a4a2d7c31a86e9056a25042c988fb07060ff42ed85530de215645738cd9126e103459b8a5515e910362928a011e850ff62c988fb0ace05444868b5f0c6a0e0c2d08813102227744e4823515ea1034501856d140216ba1a0c151121a126c48e852516be18d420986e9056a164c47d87171282050c2b38383090a0d0445c87971402227c4688b37031a0ff42cc85630bbd0ff62428ac5136a0ff403f8cd9054e154c2b84341890a126c48e841316be1c5c4a08151121a1494052859311f6159c2d08285068216642cf8ac5126e0ff45c18c8309a50d060a185df1026204440d89dd13921cd45a6840d14060d02209c59311f62d7c38b89410286159c495857908261214766894c88272d7c0a8890d0936247438b89410b2623ec495889b11a225f431a8525140222e418e80a5002a227c2bc81430706197c20987db078211fc2cb86d1126e093440e84771bea1f1224dcb5f0e2e0544486849b0a32164c47d8383096a004449b855d16be18d44a084b70b3e050c45c85db1402158e77a88108937164c47d8383096a004449b84a70aba378c5af892b0b561c5c4a081430bb63104409440d86ae2d1a1fac3d7081909be2de8cda82a30fc42c988fb0ae624ac095893702a223440018883057e09bc6d288b9063a126c253891d0a220fd4261449b91a222e42c988fb063a369444183831bc6126c3a6891d10b20fd4560426f82a2234409589370ae624ac2c988fb0706378c13785110a2a24744a084a71882219468c426f96be139413744c391a2164c59b87730ded0fd61c185530ab22b9c66c894105fe15844058d5c84df0e0c1f8860d07ea05462b9892b07e20e0c2b1815104de2f74261896484df2d7c441851304e222e409589370b2623ec2ac81430a122b0442e881704dd158e09589370ae624ac2c988fb09ea144428e8515123a220c25b856284df167c2ed41518ae624ac1f8859316be09bc20f8bdd05aa025400c80c501860494080871702a109be13888b9025624dc2b9892b07e2164c47d83831106334448e805f0aba141c3fc412b8ae624ac1f8838316be004438b826f0b0a09c41c18b5f02561bac2c14585870600442b9892b04de0fc45af812b0c1a0fd62c98de884df2d7c2b9892b07061c5c2c9826f07e20fd459b8a5e87eb0e0c00885110cbe01ac37482ab0ac109be43385850ec615cc4958383002214441f8859311f61bac4a0810d113e049c2c4826f0ac2220c28483f48b13164c2b9892b07060044433858510ca277447d8cd90aa62b042b14585870600442b9892b07e22d7c2c281d7008d16162c986eb166e234453687a90ace15cc4958383002214446f1889f024e06346bb8a89054d011e31b8111083e011a2b9c59311f6159c1c18de3079215cc4688589126e2cdc2d9886714da35dc44f81d71282226c2c245b38af21c222c4c5b30b1225022d9c57311a2159c1e4859311f613f42d18c6d0fee219c50b45738ac62d7c2b985128af32d7c38b8dde80070e0c00145678706252a24dc9e30ef90e0e5af8411070615e403b889f0ace234424d8bf111710e0e2b38b5f07061a143838719166d15e65af89370822159c46883830d0a0d4c383886513ba126c6d288b9063a2fc461f872f113e247404e888289370e0c3428b5f0ace23441a9870710da1cd40228717023a0ad417089410dde31bc44143838ace23445af87190e2e23ec59b89410af2220c0a182bf093624dc2ac8d1910ca21b44ee873515820e0c45c86ef0239126e5af862b09361c5c4a0871911f6159c46885791106226c49585110dd2023c03b8ccf05d115e6375849b16be1c5c4a085670e322cdc47d88d10c560274057889f05c222e472e8bf111ce286468c8709125624dc2cc808f158a09fc7228b8289371bac5af871712821c6447d856711a224741858579093624dc3b088528b5f2d3445c45a18cce253223bc47d08ee15222cdc62b0c2d0fd603f809507ea220a2b3c58912822d7c2b388b90ae715cc2bd4597895a156474384da8b131c5c5af45858006220a2b9c6eb0ae60a142e58e5c8ae71b745af82eb0c6e15cc495859311f6161449b859700f116162c48585058a220a2b9c5cb1bbe166c2ac89370b4223441ac8b6d10ce1ea435585728b43166c2b2891d0ab224dc03b8b5f0c6e0bac16980af0e32220c47d8b011dc9166e5af86dd1ab210422c2cb5f0c6e1b741758585121a162444185090f3e24742cbc5110dd20b4c04c4589883e2d7a2c2c55906261b741758519079a161448e805f175e220a2c2cb5f12fa02622b3c2cb0089145e5388a2088231c6447d4003814a2d7c3598de30ace23442c287190e2e18dc17388fb1282145c09d891d002212a46ec89370822346445c88651d42202400145678ace0b5428b813b123a004449b855d0b2616241388e048b271c645af45899bf60dfc2cc8bdd0629159e6f1852d0a3a14a429780110acd16165af87191296227c37588d1031a049c4a68b3714e630f228bcb5f1a421bac057856f0e2e1c6431086371bd2006428b85839cba15ee13c88e68af30044185802d00f238822b9c88316be197c2a98dd90a52133c2688ce500d6014c45c871911f600fc42486e88adb25343348982823716cc08d456797862c4c09d86d90e9e15b2093c1270acd))) (q (q (ReplayFast.packedGroup 6 0x1941c284b901a200ac04587fa805f05640b98ac101d60d3c4a7807b177200bc3df802b0d1e2724068853514710a3e36e828b051e0b0c0ac8c0489d329b452e44c38766349c26944c19cd22fec2a74489891216742ec44a9990e17242a4402189a2134c01083b8880b15d406c8f0e83cb3bf477f4127824e079438e43298a5e0ea20f2c1e50c5e11b2110c8670fee0c5444188d116ba24aa0f2c5cb024e0fc400888fb123a08844a78cad0e0a219443489dd0f9220f44a8813b1a1e0edc49b894b113e38cc254855d0c4a0c7c36081e50a6d08862cc80110a562c6418a41278e3613a431780110e2a24741108519128209c413a8273199e2c6446888e707ae16645b684f112a2219c432807f025e1ea44ee85c71766348c5c08126844313a43178011129e130c02982710022347c2608b9116260b6c1948b65053209cc110817f1daa196c43284170f9214dc49b4329860a0ca476a895110ca277420244c3923a24ac4a084f71722252c2618a9c89d30b6c54186e909ea14bc236801111062c4c1388b91125623443f987f710ce09cc76a44c39a3e2c4c43387ef027612fc48e44c1972204ec6508d1f1042254225bc8891202235c75989308937224c46288fd184213021d4caef09ee0ea42ec8e95195511b61388a1f199d114626884cf00e225e44c542f98a5215fc13b823d106a25e45b482f8829b144456284f1025e0532113c2270d810d161a28e0e886702ac42044138cc22ca2055c2c9001e18a40a1850909221d94399881701562ffc3f8805314850ff616a80ae87eb0b9405743eb878211b21cac45507710db658087d085ff1fac5078c628557140452d426f8a02318a0edc4ad16f5064e17085290326076a134c3130ef909762488d38849b151c61483e51059090666780db08620f942a383a6842714542888dd883ab1a4c29e8537019e16b45ca41a9945a071a0d3c3c90a022e120d1c085078233a4154419f8ab209720ccc1850785060e3898e4c82fb267c4ca411982f6145409b817d0bc6161c2c589b5158a04643a084d282fb33640be83a10a1a05ec09b888682fb05ec09b850d19b21c4c38d85151aba13c40be85bb0b7a009401181050072121c1dc800b0306066415586e88333014c72680170dc6067c13c819903aa22e444188e7049a23ec183834f058a0a2c4f78380833f320c02982c70c76068c64f86a904920c0c4a88ca1130d05f66938d351d5905362438e1b0772134a09bc51502f604dc6ae84f10b7a178c2868271090d04de38985150e3605ec1e0813714021ba44e582b5029a05f42a9827311a2239c5bb819f11f624344a7830d13ae10ac4ee836d15fe1e2a0beccd905fe14320a6c515026e289466741378a2a05ec09b8dc109a6133c1388dad0b0e35d428a89b500fe360c371871b002e361c01a80331b9a18ec44183eb04e605f400588e7035207540a686b104da1ef432c414d91a209a447d82bf13762eca09bc5150e3605ec64c83a10b0e11440a685bb09d60fac3188136829b14544f0871b136a05344c0417b8a2a05ec75081a719ca358c2f1858719322b120d3c1a704e605ea0d3c8e7034e2474008871b129e23ec02c834f02760c34656863e834f05ec75082e10e3623ec0ff86310032069c46882bd113d069e0ff863111ce1c4c4a785151c6625444688b890f861ea45d9807f07f905ee389871b1172090413c88d10a2a23ec15b835313ae1c6c1ca81a70c6223ec120827911a20d4c45c82b71c9a253c28a89dd042635742778acf00fe024c12587a910ce2f440bd827f1e960f8401c8ebd0cbe25d44a8421391f623444ee85991d22219c3d4895112962b0407a8213007e12e448e424192a2239c1ca871b034e18c445c82e70a2a3934777841311a209bc04a84e908660ff456785990b7607345028039056637041a589b30482345c32e83f510ca34c2209c29b16ee23ec15b89d713ba252c1098f7f002218fc48e41a799e60e5431d81ff0a2a00644a8841307fa024c46888fb0a2a19240d38ca1090a22e20d3c9891b6e0f940d3861f0b32061453a4413872a18ec0ff88d10a2a0e5431d80a50826328424d4413856a07fc28a898904fe0f9427684f10b3216d42de8805016236dc64f8c7d0cba187c32f86e7082e06146ce8a75148e23da1cac5150e361c4c1ca894f1f06104c679449b856a212445c88fb12a212161a9877312e9104e20984779172234447d889f08ae252a209ca2513111036082830287fb17a427743f593ba04ec68288fa870b15743c5429f853e21c416088a88683157457242a78c6227f2113c861196903de2ac84ad0eba190c6a9405b9bc6252c6fd890d070a2502001c05b0006220a02dc05b02a224342c988fb0ace2d7c07b88d1166e0afc113891d0e2e250427f892b068222e43cb889f031a253461e88670f5229b415389eb00fe1f721a0c05b16be1c5c4a084ff1256164c47d80f711a20afc59b84f507061b7418e872f0986173457a422780b6089c5af40f780b62d7c07b891d044f141428940f782a224345af863500b613d45008da512fa1c5c188857a80b702940a8890d16be18d42c988fb0b42126c48e85250e2e25040a1841306820fd41fe85990b52167c2d389b50a1e24dc2068a01013622e46478039063a154c1138cbb158215b4064885f00b603da206cb5f02a2243424d891d0e2e) (ReplayFast.packedGroup 6 0x4ac16f87971396276c057890d09ea14844958883003e1c64146401f92821b544a784910b46007c3f984030fee04e440a88670eb634e469b8ceb08461f844b6412b8352393444f821105b60b84441812b129e28b4312894b089e06d6495894f11f6234472686ad0f521f0c69780ec8257393410882e111060b6c47d82b5113e06a4468862100ce252c0c68717128227a43d487c304e6254a033c2e111060b6c47d889f11a204ec38b8941051a24ac0338ad30b323894076c27311cd019e09d82db05c2220c033871711f62504146892b056a14441a989d713ba050c486850901da24dc316823281db019c47d80ed025606d437c88e68423188409d86e90a4a18340228a2c835309c4726415587922ada0a5cd1914e227a2090c1970e5103be038810a81b304bc51a40d784e609c474e40bb8aea101a059ce450981012e3428657183d007601b82cd06d21d42005c2730166014405980bb1312002c06c8033003a166413c804b01ae21944ee80ef0982133a077ce4d0aa60ec44a840d781ae2bd2025c989001602cc06c8033003a035413c85990176101472680350a4a14a4077804b190e154c26383b1074e214c1f689c901af01dc78b8705034a18ac4e9404b8166262401a854115c213541a480231a4d007601980d90166035405d84051c9a262400580350a9615445c185530b022b8413c812112a2000c1d88853003a14a40aa813306962c7c6a586850b36307a00ece4d0762214c4e4800309a6014c02580d70ae2162c50c801d116d012e57a8f17009618ac6c24121814214a405b80af0916188438e84950ae637cc1ed40d59cca2e0c56240b3931202cc2188c871b4207d4745822313bd02ee4c4800b080a0364139840b017609e42a58b830afe06a40a5812101aa13cc38c85250dc2018c5168d851282071c49541a986ca09cc06c80bb0a9615f473e8e890422102c01a855115c20cac4c4800b02660e4405b86e501a902de05b80b109a502ee205836504e6262400580d9024a06a464384c1084a13542678349065a39f401182111a4e02ec1c841a99312102c13c812506ca03640198273080a15fc6d085810afa0cac73e821107221b940d482e319d906a609283910b8200cc0d48f010e3209aa0d4c2e50e320b8c2618941035224aa205c365131203642188c871afe36840fa8e7c8763000c3794349801600cc6d081fd190e13544ef8425131a0414196834887532c9439d429d902e0ea2146c58711f503d62568085113613fc07a8c56828b1a2c4fb8bea80cb12d4292852910f222042ac86dd09fa01943fa87f713ba205443386f7033e2ba2032c6dd0ab213f41d884ad028a16c462b85a500ca219443589dd102e2d340cf8bd51829019604386dd13f608d4205829d0e961e743ab872702b6330c146832500c9102e40a840a85ff0bfc2568a130dba29a41d885f7087e1c9c58282350e950ec62568cef0ff61d341b087f5102621944e1840a81eb1fdc07a43998732119c3ef430f97223a4443387a90fee2c4c3f7808d049601fc4358817129e0c3c5e18d81181a0ec42aa8abb087e22ba1d8c93914762422187c94f0762165a125c4dd08f213dc4798353061d02365c88929124e24b448b88f5126222cc618855506a6092c22b887d011a01fc44c83b185ce0ec22b5caf91259097e2b5890682830c6c0a04237916612b445a41e583ca239a103c207046d03d6403885910ce14e429b8b6d04bd03c615b80f10f5203d22d0c94f0e2225422cec353010a341c52788b48b2f252c47d889f08ae22e2045c08b0a4d164e04288828b1724cc01f88b28b13243c4968939110a021428087588b0f226c4a04585913621c22bcc2c1113d15ce72680030de606b442989c91bbe2bd22b8cf0711f115b62b388668ad723c444d88788acf1fdc0d388828ac721ac40b8c4e8a7b154c29341ad9166226447a8933035a232a29ac8af122a225447881ad118d149e45c88d111f6227c0d689508a2727245bc427d8c6609f2287c00709e1102e11a8b07081507b6667852703d9143666781ed80e607b207cc63301f11286317899b094113be48b8555125113ae49588831482234225cca65116d0bfe546808705fd118e6ba884a888f000443244358c2e3d745d2884a871325dc06b8704870b022c224431397ca00b440742bb96622bac32b429f9282205440c417582ea22e2147c0190e2a064a144c52917be2a2c092896082cb05940c041fb85860e220f6c3b309a506461f2861f09da10d4278418f88623144745869e82e70c2c38e41598862321c094408b8bc2247203dc31703f5000603d800080570a1414f888f057621ba000c00100561042000c02b11f6250400089dd0dba0c4c37b856b138e154c695865f0f6624dc4a5894f109a3dfc5a083d108c631443b4878f1852022a068c3f31255022e18982eb11a23aec587835910ce271474c87a90552063c0c881ec8003277436e83130dd61bdc2a98d2b0cbe022c1428941138e24dc4268c51185223441ac89a900020fd40cd836b0a2e24aa045c9dd00f62474601894080f71c6c01588fa805f1ba426882b5166900ae01586b313ba2b043d9834f141203ac4ba84470dba31d43a1882f0cde18f4001402b93ba2b043d9834f141203ac4ba84471d321b7463a879b06260a3c01e87430e7e1cec3bf87950eae1da40178289058a)) (q (ReplayFast.packedGroup 6 0x1bac00285a1126e24ac4a08183175e227c45c88fb036a37a20c1c94100a224dc4a686eb0e22168460f801f000a04ec12a897d113e095c45c894b11f629244418ba7031636ac18d83570d2505fe0288b910e22007c0028dff1d4905ae4ef85c6829701cc57d86ff0175035e0c6814a8157009c1bb406d8daa1b4c5dd401f803e1b84036801f0c5e24346d2862b0b4218c444f816b11f6096c7268005082e04ec06b8183128202ac0bf81ff125612441088937044e1a1460f81990ca9084609d857f04f20ffa0dac27911ce30645dc8bbd0fa105fe726813b191222e449b832b110502ae7268183128236942d0889f04b6006409d88d10c9205fc0da8c89126e24344418d19015621aa0dace4d06a6060c4a0813b036a3464383893705f2307a0dac35310ce21b43d487351b26329c1c3417f9c9a0d4c12d88e700ea24dc68c822f10ce21b43d487351b7232941c3807f141621c20b5c06d0e2a3932036c01f0dc201b205dc2dd1b9501d609d857f07fd01b600f8417027618bc318862b00ea01b4138821880db04ec0368271199e0f941d383b5029901b609d86d5125609c40b5871b00da127c19d888b11b2240c48a8273156e02142808ccf0782293c55c83a7127e16641da80ba82d709c4139892b0daa239c441889f11a224346f882aa80eb007c3178631003204ec3898715032605ac138801902761c540c9807482d704ec0b1c2711b9a175a06bc6e3003d01d644188d1051a24aa00fc00500ea089400f86e91402338416d82e101ae25444a7813b1106227c47d806d089e046448689410156124442087c515ae1bbc5d340d799c22804033895080db220c0da889e803f01d41128163008a04ec29285290a2224ac29084f5082e01b42638271003e035c25483170a91035e06b892a803f2434441801f11a1035e44588d9127e021406b8a4e82c70b2c16d813b0a2224ac2948521042101b61128273027614842888417044a05fc2928529002e011403a871d0f0e01b40b18b9104e224ac27a86d5199e0e9c1e084db0fee219c5ba8ac30e09058e022813b00c628fc32d8273159a058c0b584de82ff01d41128045129e04ec28885290a42149427a84170daa09c41c8827304ea239c6c283c10e3a08e451884a9066e132414c8d8f02fe012c1c488670fee13aa11cc92b0daa2e4426d82950fee2d6414f422580ea3932090c9490dba22da03ac13b0e260a1c03a8121027205a6166892a82cb0a344414139812e276c38a82e8824304ec38980750e22105c29483f5015e048410f8165001a16342bf8afb07a611141f283b9128a02dc0b48eab0271003610f813b0a5233642688701016213c41f2800d077209fc57b4165843e04ec29486fd19b2134465b80b107ca13c2090c13b0a52027403a8287000a0e44090816503331bf4769897882cb0014143807502760fd43898711128224ac2d1809d0722105c1b281210c7a24dc4a786eb0daa195475e865b0d0a05ac5f2870110ca21a457d87c9107a08047458ec311ce10f42ad8670824304ec04e81650e26250449585a30e220fd405782b5129e234436a8c1f048e3c5c1e0886710d221b43d487f7107a1cd426d84fd121a0f644c488e7033208e41218ec30cbe048418288fb12de227a090c701044a2bea03ac13b00ea0b840574075824211b409080db0242333c14382751b0a0e8413988e70e2a04ec3898711000a105c36a834907da133c26a84f500ea0a4c38087b10cbe307c5c88b0d064623441ed825e87db04ec1f6829109921ba21f6c13b082e1c4c1a48121199e0a1c13a8d85074209cc38a86d509a613d422f43db90ce21a43d4883d149a12da1c8c03719da103a1a4c273027615fc028854906ca09d45c0412184e61c4420b813b012e1e5c0908391069215fc7378062869304ec38a8273050e272c04b871306910e4609d89cb012e1c5413982870e26105c1a483658afe12a21a4c4f50daa117a196c87d11ea281c483428784e204ec1fe827b06320a1c45c4319813e25f400b428782761c4c4a086eb0b421c5447d83fd11061c4444f83190a4a2434055878d0f8a28341438ba686331c5437585a11c66227c09d83fd0e26250444188fb082e322449b822f0af5095649b825511a107560ea88ac833323440cc826a847b287437c41d5915206a62c288b28313220449488cf010a11e209cc26b16de26d2002c1390dd6188420b813b03521c4438985a1128222e41198a2d113e28ac29286250dd2252c38a82b511f638cc19680a51092001410f892a800b0d4c37585a1082e04ec36a85a31432082c53a886710ca21b40438089030e06243fb87c90e6a00146528141070e0e0426d88e7026a0c1418c85d5047a24dc0ea8539129a032433c8afb01de1ec2196c7110466188409d8a2d0a4a1c5447d86e911721c4c4a0888319120ba449b832b86da15ea119c13b0c421c4c37585a1012e24ac195890d0c46252c04e81211106005c04f823311a10cae09d87130a4a139c5e082cd91a2220c119c715051906a609c86eb0c4204ec13987130e2a239c0d480970a22276c75088fb14020ad41a788d1085616844a08461113d06a631087150e2624ac0d486e914020b84108c883051a23420d4c71511f604ec38989410dd6168413988e709ea1494294890d110612440a185a31056328a09cc6210276254472681a911a2) (q (ReplayFast.packedGroup 6 0x24aa17cc27f1b0906be38c80f981ea250437584b50aca03e4093852681f31bac25a85650616149a07ac0f501f2250425a81af005a24dc2cf86391782088438286850c2e0b761ec898885b31b6c25a8b3881eb03e44a084b5035e00b449b859f01ea159416c837911a224ac27b82ff12950b6607c80f51782089207cc941096a06bc016893701ea03e443387ef18622f0444140f981f2250425a81af005a24dc2cf863905b23a441718a8285b3167c38c8f14835f03d44a086eb096a239c0008865035e0b642cf8937043e004216cc2d90e322de216cc12f1da906be4a080f5180621643f784b50002219440987f5050a18e42b286db1be22db43b38e750652232a07ac4b5178203d4008802d11ce087c6f8892b110623445b689c116b903d65e08639128224dc07a82e3150608840b8859f035e239a07ac937178225042b280f50b3e21c445488ad08a62a0207ac941126e167c5e086390aca1b6c4e5851905b221dc46280f511e90b6646882211a31089614289410aca37c440f8ac1147a3be4429822510f9094e11a8252859b0ebc29881d0858b167c5598b6c85870b0c15f84b502760d346da85a0858724342aa84530fe10aae71986c0853f14546ae84f10b3201fc558870e847b12b4495417d91fe240446288fd02fa224a097c4a10e390476433823d10d501e6016801100f230a40ce8631065e12cc621811d02521c74097807b190909ee4188ad30bce2a1211fc4ed09e204bc14f414f8a2e2eca00fc525108d007628881ef021a09ec11f847b00d6007c1da8c990fd20dcc0a7801d184d08fe288827119a1059e11f8166853f386c66741f380021fd20b2c02d023b07cc67f40678c5612ac022806702390486375816502410a7600287d4852b3754214428f8686293444a428785b22ad2137c3e11629095e40085c8847b1fbc3fb829c813f09ec04f407599b201d4573423984f60c62117c2e7015d08964e48a1884232ea443085d0837f29b43fb838e836b0e9c4c441a98d16188c232418b858226520aac8c710f2241c485877911e105462cc854d172105063d4848c815302143d487f70d5a23c413788f680eb1c342b0402196da2f9c5d9400580ea39347be8075000a393200fcd6b0ac100160a08075000a02a4010801f0276252c44f82df0f2e220c48681510a220464245415191f60afc495835302a9034622a8c99029900160a080a90536008400f80050276227c3cb80d100ea2542068c94b129e1c6c4a0890d01a2243409d871b1282220c2888f7f02a239c42cc8705028a21a437685d282a325043168b590289050638c8021028205420b2c6dd035222b20a8c92b0e2e05920a0c0a900ea04ec2888e4d09ca227a054c0a90822008403a801f1296063472688831efe0b046e280ed86b203b2054c0a900420a6c5b0801f000a252c0c686d31bf616444f440a98282008414d8b61035601d400f8005082e1b4c4a5818d02a21e9c3d587b3104a29ec3058685078219543398e4d04e6239c1bc829b02761b541a98ccf0cba0e9c0f083b305da053418680a882a306344f4414180420a6c5b0801f129e252c0c686a0826f0c34198402180ea007c09d85291c9a0b8403980af02821344269845500420ce40c583ca8043393409d8073028214a45d784d109a6115413988e704e2154c17080af0c6e203414281b51b0604dc0ba80bb062a254474888fb0042054411e41b5815616541a3818b82063d3a0a0ce4d05c204ec0a0894f0e2e1c642b780190325050609d8e4d05c202bc35981ed0c7501d638989410e2201d44a78715003e066447d81b5113e096c00286d3028222e44a58f7f05861c1c433886910da29b441e87350c121b04530818b19f22b420dac01f00ea04ec29486d5012e2ebc495890d0e2625040a08a151295066609d852903da1c4c147814b19c901d637585a100ea050638a88fb037e306203ac7131282050420b801f0e2a066434580050da61c1c4338a6d0c0e0f04436873510d6205c3fb87a9036a01d410888f711ea21dc4e18271118901d6139813b0daa15fc03a854909ea14942cc832d04e20cf2108c88302761c4c0a0801f082e1c540cc868b0e0e219c3d4886d0e6a00143698a6d0c0e0f040da8b9110d6205c3fb86d504221e5c1178271044908be48382278a120cb2112c4ff06790846345870710da1cd46d5889e836b04ec13988e70e2a1c4404b851109e209c403f833b093636e47118f7a833309cc473813b0e261c4447e8943033238a43e8851100ea24e20ccc88512861c44435886d102e1cd46d588a1012e1e5c4968def09fe230a0a0c713003e252c4a0813b0daa050404b892b02d228540bfc97d12190506345870710d220f438a80051d8610f40bf87150c7a1c4400286d3117223ec44182c50e263dfc4a0870710ce21b453687350c0e050467c839882fb05f46cf418383da0a3a0bfc713027605fc0c18715012e007c0028198830704ec389817f012e01443888c1f0dd6007c00285a1129a24dc4a0841d0836167c752886714da060c38a8941129a227c7528869107a095c43687351172252c47d8a4911062e9c0c58dab063631820c1c7110276144404b8c1f0da61c544a58de9139e181a0bfc051003e001409d8b9102fe1c540c18797033309c46f441838e22007c752886d0e6a21a441e88670fee1c5409d852500a2) (ReplayFast.packedGroup 6 0x3d607a892a807700ec15140f5926e157403c86db0b5609cc19340e9817e38ec07489371256234439e8593149d03a608d84b50db600b447380e90006307c21d40e991a223ec25a802d11ce2ddc00880e7023602fc37586db01d21a1463b87a70f82219469787090b3203d419d886f132e226207ac631052a10d2074c4b50626219c3d488830d5a24aa073c11b129d035e5a28243060501e60158717096a1bac03c80d7005a33ca06bc0e7017e12d45a989370aba129c073802b11721c6c36d84b5070a216444187ef0e4101e605f80e701ae00ac25a86eb00f224dc441890d1172157402f8507197e1fbc42c8ac10abd039e06b80bf0dd612d4015852d0e2e253c0bd80e700f2074449b890d125613e435c894a81cf00ac06b87170dd603a206bc02b0e3600ac38b88b9017e12d401586db01ae14b40bd80f5005a24dc1c280e710a60b9c4e48bb5062a3a4207ac0bf005622e406b817b0a5a1bac25a88e719e600041738865176a2de4008831481af12d40e480d7002200b44738b7700021e9c43288d1054225dc0938d9081af12d401586db126e0e1407a80d6824f1a140c28d7282371c5c01540f593ba145447d80ed11a1035e29980d7115a22cc43888a909f6167206bc0d710fa21dc439835317b1035e2ae805f01ae13641dd88590f8e232a06bc8f50e6e231205fc02b0e2e1bac25a802b0a56035c45c86eb096a00ac29580d7017e03d44738cf3175e220c6bd88fa81eb1c6c01540bf80561c6c37584b5005614ac05f871701ae00b449b855d0db603d422488590fde22e45d7811a823b0aec32a826d03bd046e49b892b0aba298c44140f580561bac25a87170a56035c016893704f2039e2ae86eb0a4d035e2628126817f00ac38b86eb096a00ac06b802d126e157429580e70e3622e447d8ac1063a21643ce80be81db0d4c15b89d6817f139c58180bf11a1039e10f86eb096a00ac06b802d126e15741f885cb11721c6c47d894f1582214c4e4885b107a227c12d83e712963dfc1ab83550c4a0f543b587470d8219ac24940d78a56131438b8126819b1fdc048c2551255022e588894e8057022c38c808b00561b6c25a86eb012224dc008802d0616239c03c83108123022c35989410aca1b6c253859f01220bac06b89c90f721c1411a835d0a6e14e423480cd12da1d14321839f0d3617dc39140d7805625042b286db10a609c477840918af600aa045c02b1282022c6f880e7012212d40088b13126e0a6c45c892b01ae13dc1f880ed046a03d442c88530fde1fdc4f2894f1862046c0b7872c81eb300c2bd40ed8aca10fa048c02b0dd612d4073809101d309e467940918dd60b4c5da819d0c621c7407482b300d2103c1668091016a324a074c631033a103c1b440e784e200aa06bc1651c32252a045c02b04e2022c37585830055022e0158941096a0b4c3e5808b01ba004449b859f01ae243c48988af10f21a2c4c88c3081af250425a8011126e167c2538565129e29e440a87ef0ebe1afa045c02b096a25042b281ff129e07c4486862d0ebe252a01ec03d01ce033a015c02b01ea24dc06b88d11282167c25385650db603b4432886b13ba1f2440b86f307621bdc29b8539087a18f4074820f011503b64a0859f094e159436d87050d0a03b43f587ef0f72216429b86f30762105c32f865481db25042cf8705195e25042b2859f0e0a37ec31e8b49046a129c36d86b3121a252c2818d0b140612ec4b683ad0fc2200c21085370eba1d4c337885d041e1bda06bc94101ea24dc06b802b0e3203b42cf81650e0a08d408e894f0aca1b6c37b86f3041e1a341db88d111722d245a68982823b167c2b2811d10b903b62cf84b5061605942cf870901da23420b2c56502ed047640b8061129d03e660f8a91076103d625a802d11ce004401589410dd6159436d890d01f2219443589dd0002205c1d888b90616253c53c859901e903e646884b5005a239c00889410db61bac5b68df101f222e41888c03135221643ce8f8304d2220a07cc02d11ce23445b6859900220c2c60580f582ca333a06bc02b12821bac25a856501ae03e449b8011005a03d44738b7710be27744fd873511a223ec4958d47110614744eb82b702e622e207cc0d70b3e3c5206bc56510ca277407a80d7126d03d636d84b5005a0aba06bc5650db621944ee83b10c7a1bdc379820f10d6205c3e484a70b3e14dc29c843d01d2022e4868a79036d00ae4a085650db612d407c8011126e167c06b802b1ab223ea015c8e701ae022c4a080f501f200ac31a84b5002224dc2cf86eb0aca1b6c0ca852f1e2a047413981ac832b250406b808b044a09cc0ea40d781f2250407a87190055022e4a080f501f200ac25a8011126e1bac06b81950e32022a0cac8830a0a167c2b286db0e3209cc0e940d7805618d425a80110dd61c64750808a805712d400889370b3e1bac2b286db024e234445c802b014a253c44f82b912961a2c0c680d71ace0dfc3828dc50cda19ac192886b06be0d845ce8b87032900ae2cf84a70aca220c015850500be2fa43b88b1b079a1fac4e6820d064a27244098253129d03e637580f9035e1c6409741af8c5e03d437584b51be206bc16c812719e600b417c83dd07b20884382827f0d0a18641fc81f70349088625a894101ea06bc375812719e600b46f8862f0aca1b6c110852f023a))))) (q (q (q (ReplayFast.packedGroup 6 0x2174116c7a9102e27c40c4411d9312001c32881f5074e0ed401483b303ee054401c81e1060209cc072827f00fa09e446887110e2603cc2e18225009e005c099810109a21b94370811d19ae165c59e4169931209cc13c8e4d0e2603cc0b482258a521142110cd6511f50546003865103c20c044c4807d126e09e40fe87110e2603cc33b81510b8608841d384830766128a110c3c107420f8c2678e9109ea219c3fb820f968624aa0fec0070cbe0784139807d04f223444a883151c9a07020f8c58b11e907860038301131209cc072807d126e07dc13c871512a21c6c6f885c3033e13d42928529009e07842658d27020204cc01c842d0caa06d432f83e31c9a24ac5ac81f083c309e4072800703ea01f44c4871b033e14a402785c3060207dc0f084d503fa1954213842d00523c8401c41fd81ca078426a855304f2001c0fa807d131209cc38d819f0a52013c29284f50b861c544a88df1060224dc0fb865f0ca211640da8029020604cc01c83e31c9a24ac0f8c4ad1a3a0cf20f0c1e11311067e38a819f099e2d5422c844d0ca9078638a819f8e322142032c521010a0194438407d83ee07d40058da100720c0440040078aee001c03e80e504e6262432e83a3099e14a46938c830819001e03e805301ca09e44688553197207c40148657044625e45a7830312a21654139800719061974231871b144e0834089819e80fb078403e81f188b2113432c407d81ca078465c80291312362c03e885109aa134c290859481cb0bf407241e189a2135429286e683ab22b44578857111904c6133894081cb078413c81fd13120bec072837117e619741d183a5085a336456285e30b8d039617d82f303fa09cc0f08937069603943898b910e1221943e4813103aa154c37e865b082e08f429b41d584f21c2443387a90f6203bc1b5413182462584294815281cb262417d81fd04e6078449b834b04f225440ea865d0cb61a145f9865f0d8a00d4091813101ca2f9443289dd0f92083c2a984cf07660ed4726849d03e20652107cb1f0daa001436e85370b5622ca0eac95113120bec0fe827303c224dc1a5827911a20e8c07284cf09a6154c029819f882e24dc10688b3046e16ac49e8c5e81cb09e44a888d105d613d429085291be204843848c6710ce21ac0ca87a9102e197c0c486570ab207543428a7f033e0392106c3bb11f507f64c4871512a22ccc13981e1126e10b417d865d0cb61a1432f8da504ce39420fdc51108d507c629085f083c307845998d03085e36842a889a71ebd0786005827917e6078428f854e83d3006c45c41e19b423cac4c441df8f822e9a0e9c09d047103962cf84ad196a21ac3a985370a72205c3ac85db0bb203943e98439189106de4ee87c90ab22ca436a80050a6d06be4a08da5077a2ca20cacb290dea22dc18e88f882f732d443289dd12ea22e20bbc81510221fdc4e48b430e0a0f042a2407980f2317a0b9c4a70b3e1d7c4578b6b10f105be093894e82cb2c4c6c040eb80962542036c28500a224dc25684d70e921f241bc8de30e22307c375805902ca00144a0894d0c8e2e44331864b0cca14fc29b80eb0e761da4036890d02e605bc27f85d511062f0471981fb113d05ce3128233113d05be56483cf130607a411680cf0eee2b1c629406d89fa188c036416580a224dc2568de30ff5055e0df8940826f133c24b84d4824f21a441e828f1281046e18d828a81eb17d4302871f0d76123c39d40f38dfa195c0fa8afa81e3120475a85c681d300ac4a840e78606090c0fe40bf98a2262202ecaf100b9022e31b822e80bb10c467f84d517020e84141803880af006c37588fb063a1b74142802b0916043415a805d00ae022c2cc8df109da334403a83a10729022e01586dd003623ec18e805d0116219c432879d13ba2b042a98b3509a1022e00d802b0dba23ec18e805d050a285c46788c710e6050c2848a8f0aa6156426884cf126e320c3d2405d802221ec46486811a59015e375801b021a23ec142805d1be2015c473808b0aa62b0442c885310ba1ea44e488170312285c4398ad51195022e26783b313110176375801b0e3a043436e80990e56262202bc6eb0dba0a141758311000204344328b78803723ec4a58717003500fe000839a803701740258521007e006c02b88d08037017436e801b0af501e64e08b42807f1b7400d88e70a4209e44688d5106a600fc4eb855317f9017618e804b0a421b7438b805d09ce2f04468888306a61cbc7bf870680bb012c38b811900ba234403c831504f2239c223838c80f315d46d6822b04f23c1202ec1190a42015e02b8575007d015e1a9892b0dba24dc25680f0807f1f9401f404b923a00ae015871b023601e405f84b50056012c28a8057126e00440168ce111ce090460f8003145a1b6c045405780f202fc08d802b009605ec28a86eb096a1b6c253855d01ce216442d885310be1fbc3c4883d13921cd448688fb129e2d4c44184bb197e342c1d6805700ba03a467089cb129618847bf876b09c2110c684898281d3253c47d890d0db628b444f8e330592003c5068a6702ae0d04391831f1a1209643c1868f06a62f3a073c55d00f21b6c127404b809609c403c404b80f212d401580e701d214b417080f500222ed446884b5005a239c08d86db11f6227c71982bd1a5e04dc07987bf03c2197c4e4804b0625) (ReplayFast.packedGroup 6 0x1c01682790e2a25e407183350cbe09cc388864d0c9e00940b58009011a0f944b98e41074d002613c8007005a1c44139871513120e4c012864f0c9a1a1449b86fd04fe0cd44bc867700e20c4c354886700721fdc06983030246042c004803507820f645e1820e806b0e9c720868717823612012c035090211fc353802500e100a64bc80e30cbe09fc003802903ee2624024c71504e61c44016827900fa02341f28048811b18b44688e9110ce2194434886d0f9220f439a891d129e1e7449b813b094e1d3445c894b126e04ec2fb88fb128235141a9820b056e29d429c8c110082180c07a407d872624dc03888d100920f041ec8bc312561cf403c407197222c4c468830f1d22376c0e488670fde1ea43fb838b011a02ac26e8a13134100a6003802d126e09e437e871512f20cd413f82730e220fe40b5865d082e0e9401483030192397c5898b910a7e1f244328f14805300b413c88d105fa00a4019812302f2042c004830f00932d9c30b402991a227cc30f8025061e054c004810a804b13b4279851d1469001e4c4804901ca0c04014865b0746001c65c8c80800f012418080290cb60e8c20b807d04e603240388137126e009400386850aa62e4429d8cdd0e0901c602483010052196c1d1852109a6014c054402980920c041398025000e1a1407282790cbe00a465c89791c9a0244049871b00e1024e4a8855300e208ac6b38bd7163d02460728049060200a465c827312f239344a885530cbe0094003868504f2234402984cd012201c46d6809280e325442a9807081231c6c038cdf11acd00a613980490052135426780fb092d00a632f804905ee09cc13f8025000e03941da809112f22d3c014821d014213440298d2700e20fd438d8f01023e02b406f407184e639344a8827f004a001c342827911a21c740f880711c5e16640e040a180920bdc07285210a522c5c05040ad90aa38ba050c6e51c550246003864d00920c0413980250d0a039413c80230fce03bc06985210a52368c5c886830e2a1c14027c8670f521fdc04881888093001c072898904e6012432783030446105419a804f076a1b14341404f89aa133c0828496809303944c48049016e028426984d5015a1484294804e81430ed40588028809f149427a807d126e00946f88279009e001c34280e50aa6131c2ca84271d7a06d41e080a1026a1c14433886b0fee205c5a185db125102fe26884d3076a165205bc0e5000e262403e804904e600940298d270a5202a405b8df1017e07d40fb865300520ed40da84cf0aa611fc34280c707ea1b1c30886b0818f39344a88e0506fd02fe181865b13720e8c267407d80fa25fa05bc451015b1bfc57d81f5060502a61398025000e1a1413c88d10e26063c38d809383e201c649b85ab00e204fc3cc407184e609e4468855f00e20adc45c40718abe01641398d13117101260728007131209cc012868504f223440248053020a041c0388101060602fc380804f03ee194c4a880930766132c05080a3007204cc2cc871b0e0a0724433879d117224ac68980a910ed02ae4f482a508e623d2051c48108ea17c2050cdf10d0a23442e1813300721a9c3828589125615b4486409381ca001c01281b510c611fc2908233007101260728007131201241d1865319721352024c02504f2039400380490a52013c29084f50cb601f449b82f51d7a09cc34288d10b862e4404987010216254409a80a102921c14433822d10d502864a885290a4213d4342815306f224ac032c0650eb1024e2638103036a04cc4d8404981ca001c4c4865b00fa008c012868510c613441d9855315f6360c0818df10092170c0998da30e0a24ac4a08563121901261398937004a001c13c807f0146028401a8df10d0a012437480c70d8e0064318844a80930b9417387050a6a06b443387590f5213f423c4025800e09e402489890a22218c011802507660e840a684f109da09dc0388523012612042e34049931209fc05580ad005207ec0248511000e09e41da842704e633640da826f1d7a35fc693855315f6360c1eb83e50072024c4da812501e2107c00c80c505ca149a024c049084e3bda056c0ab0a2202b426780b193120e8c74540ad81ca144405580ad066607d401389891d1625fc1d285950bc613b2056c1f506062624745897f074a143a055c511000e039413c88d1023a193c32687e904e6262418180ef005225e45a7821d12a202b42a980b1036a134c1eb80531906046405588b90a8626d410680b7145d02c628883b3074204642768543015502b628884cf15ce0ecc1d08c83023213c405880ad1c5503be0118cb910e9001e13c800703ea07dc03e8273131203bc28880f3023a00a443183b3074213b40a685fd00e2045c0cf855315f6099420f8526823b11644cc40f38caa25a42138863005103be00383011312039403e81f703ea09e4077865512d2109c21680290072218c2908529009e170c099810302021352077c00706022624072807d03ee09e40a8803901de0e840fe871301e625e42e184d5044a0404027813281df001c0fb81510072194432f81e106020bd44c4827301ca01f40fa8279074e0ecc1da802902d204744a8826501de154c6c18df104422342077c22f028e03ba117c937009e08bc38b84d1020208ce2e18132845f13d429084cb1be2042c09a819510b2)) (q (ReplayFast.packedGroup 6 0x9e40038ca10cf6254460f800911a200d449b800b129e0fd4139807d113e188403588b91c9a154c6d082b91b3a2c7c379820100a60d8442d8b93107a0c94128400b8016003413c8273131228d427883d707423342004c009012e00340178027000e018c49b8035800e307c4a88003009d009e01a800d001200bc003809712a2000c2888de304f2234438c808b09ca072472688bd0f02044c0138b1f0d9a24dc2a98417193a153a01ac009012e2544288800d006a1c640458056806b002404b89510dba003401780070006307c0318131126d00be04b89510e2e04641f8871b003605d2014c923123604ec2094027801a09e4288800711a2009c24288fa804f1e0402388b6801b0034013865f04e6001c13c88d105d6000c4a880590e22014438a8701183e22e449b85531282167c38288650f9200a449584ad000a23ea014c009000e009c0018951001a197c380858d0b1e1c5402c802904f2144413f802f09a600d431786e301a200644b540358a22134c10f83b907423612017c0090a220034013865f0e0216340038051099a26241f2843709d90036014800d0c5e001c013800312a218843888c1f00a224dc02c87151282167c3828869107a24344a7802589220aaa006c007004e000c4a8865f001226342c6827911a21c4460f8051126e016401482730e2a25042cf870510da1cd4433879d11720c140068025129e02bc47d82b506a60d8a006c51113b604e4006802e804f09e4013862b00ca00a40048007006a24dc005827f072201c44ed85c9025a002413c8027006a24dc0058065005218ac38c839100e2276c2e4871112a202bc4d582731c9a0efc30c81b3030a154c01e86f280e309e4004802904e6009c38c87110c561b944c483bf0a7a133a01ac0270e2200d4032807706f201c44a0407784e600a413c852680e3009c38c827904e6009c3888e4d12a2099c2cf8071006a18ac0148009000e0ba447f89db01ee06b2038c273004e1c4401a862b0052002413c83f50a4d00d629980270e2225440328b58800b14dc0028034804f01c413c8065000e009c0288b91183e1c1401488d10e2a253c39e8077145a049a03bc007183e002413c88d1108a18bc15a8dc5030a0b7430d402780e2019413980290012001c4a88e4d1be201dc292862f01020774140827f004e008c07c801508e2130c2a980b2810301c403289511be209cc726800716b203e203bc02900e201944a88df1000e19ec1398e4d183e03e4382855310d220f403b8081035e24da040c2730052002413c800b00fa020426a81b31906095a040c1b900d60e44254407d8a521e841fa4071800e0194038893700a204bc03e82730052002413f8181000e014433d800b0a2209e40e180391906121c06a84f11e320f946d080b3099d01f6038893700ca001c07e4077928228b4147894e80e3001c0328273005201c44a8812f035d01c610f8007183e01940148a2d0e2a25042cf816f0e09019600480650e2e087c08c406580ca24dc0038717183e0164139871b125605ec47d406580121c5c38980070aea36b413f8e69016619ec2db83a100d6091a027c941008f167c0db8bac808737c40ed8928805309cc0144033800e25446f88c1f0e0a21944ee8937006624bc4598931094a1b74557403389ea09e403288d080530024014863105c6276c13c80070e2a254438d8df10e32307c382886513ba2ed427a8379013a23446d28077076224dc03284a4805300a4019821f0012010c38b81188087002413c80470e3900e62888080806f17642ed8491127500ce13c8043000e002438b8c1f009e2f9443289dd005225440018da50dea0c141d8855310ce1ea4290809d039218c446884d1099e320c0198d6f006e0e8430b80a30bdd00ce019826b030a02aa01bc631007200dc06b40398e2e18c4003827904d600e41ba8197042a039c01383b8809f001c03b4043800e01dc13c88d1001202740148951000e048449b8003032a013c0c288590fee37c4318892b095a186c1e0804309c5013e003827911a2254409089370006065442c81c90f520a94021c0cd1d8e24a201ec8590f5209e40e480ab11a100a6004809d0e26025c012c279000e1c4460f8051009e2f92004c91d0056254438a88fb123a09e44688273005a24dc253813b05d600242aa859f006a22e2004c91d005601644a0400780120164015800712390026004800701d50026003802504f209fc0048715007a1c04021898900e231f401440718e220126139894f04f211da01ec009131226342138aa2805306941f281910dc23612012c0090e2a09cc3888007005a24dc13c88d1005200f42a98701060a01041a98a17129e21b439a80250c920e0412d889d0aaa225a012c93711a2010450b886d0e6a219c3d4879d06a604ec01288b70312091469d82b7061e0b9c0c2816d070218c42374025835624dc27788d11626010450b88670fee1ea41258087011221b439a879d027615544588aed1a760adc1f78d29178200940ad8231178600c2020c8f30aaa23e201ec1710052001c0168b13126e04ec13c88d105d6326c01ac2b7142e082c1f78a7510ce21940af879d0f9214e429b8041022a0e7c393876d007a046c0674029800e00b45c840258bfe24dc09d807115322194748400984fe25e4071865f000e26240048029006e0122004c9890726) (ReplayFast.packedGroup 6 0x28e447d4059807a011438880970a220194227806d00b209c42eb861301b501b6022803d012e1c44032844f005a014449b859f004a20dc4e482711e2d00965168025121900f601e892a80d7373411f404f92a200ac005800511ce3b0416b40458016011438e403d80da1c444a784d7009e002c0358ddb007a2c4c01685a3000a239c038887b11e61c0c7be407180e218bc01e8937005a155426b804f001601ac6ed85a311f6220c0bb8a8080e3135c027800b00d6376c01e8937005a168c48e8555006e20543fb802d04e20952035c04f0016135c1b38bc30e22253c170803d162624dc09d802d0b460014473827111a22ddc5858ba100f2293c433886510d60e741e0807f010e02243d487b3102e01dc09a80710c36061469e806b048e117447d837d00fa123c2ab8c8c80fb2c3c17681610e4e032c0f1874a80d70d9c01e8937009e002c26b8bc3000a09c45bb8a4f00fe00b42d18711129e239c585886b102e01dc09a807907820dbc2e1827500d501c6318820280d70b840028ccf00d633843188c430c3604a403880bd02660714070833f053101de2ef85db0aaa38fa038c06f01720384099406b86ce0b8400c8d850dc2030c062806f052604d459387b0807b09c402780eb005a168c00288e700162c2c435881710ce1fdc3f7804f00d6014426b836717860c2c09d8275199e10c40388077188600f42a9898f0dfe07e479a80ba80ef135c5e18d8507220f042548cab0aa607e2038c0510862151c41689710c2212a410b898e80d700b42d1800511ce09c40358b0a80db013c185806680d7219c3fb87a909ae013c01685a3000a239c4688f6716ba220a027c045009e002c002806500d609d4667805d0afe1c7202ec431190e0172035c00b01f9019e005871c809f013c032c271013a1262027c02d009e13fc441404f84e200b42d184d7000a146a022c04f008901662888191199d013e38889510596019a025c00b0e22002428c86de8093002c04b8511091500f60028158806b32943458eec805b002c4a040098e222544015891d129600b41388008805f23ec4a0889f110618b4712400980160024468402d8e2200a6005801b800a3882005c00b00960162005c7170015003600288e711a233045d98c091979002e006801b00521484002800b03a62ed404e863111a22ddc15a802d02320f7c4fc8685053d00b602c80051dde1bac47388f5116621f40f88001148a029c55640298f2e0464495401b801a1484002801b0f2e00a400288e700b21484006801b19c223ec1868797121a135c49b8315005a14044a7888300e6252c13881a909a2154c721402d869e317c43387f7121a34444a5401b801a148402c800511ce002c0e98bb5013a23445bb82b50036027429087390aea075c64187b51e1e09f200dc93718be219c43287a90002265c438400d91f6253c00d800d023200144738059005a24dc495830d069e317c436873506c500b6002800d0a4200a639c85751e0a36b200dc8fb113e001402c86eb057a23441388cf2801b003400d88fb113e0af47be401b80b2006c42288fb000a239c4a7830d069e227c12d894b07023dfc776401b929e001400682cb11a20b8447380590052006c4954029800a239c00682cb11a201642158e7311f5006e47d889f1a5e220c0a087c2801b0164375800519e5002e0f4805880131c4414d800511ce0024005833a80131c4400288e705360024005c2191cb90026002842b053601d42a988830d6600144738359001223e447888930a12189c0c6818b001e37143d587ad0d321a5c3988817037606f4220820680131c444a8800511ce351c4a04007853623d443e82bf000a239c47a830d125237c40d88bbd1615001601487190012006c6f88005001a09e40038c1f1d4a219c536894f068a002c4a18f711ca9002e00d802f12a2001c004800d1be23a9443289dd02e22d3401685530ad2156449b802f12a2001c004800d003600a46f88ea510ca27740b883d10016219c3d486dd000a09e44688de30cf6227c3a6807d057212c42578883010a1cfc15281870e4d00b600d802f12a2001c0048df102e21b7407c4005800a23ec0168033923a1c54074402d803605c414280050012001c0168529006a23ec38c8063006500d601685250a52006c0028009001a001c3888051126e1c5447a857111fe23f4480887711e212b4658402d805a2544017c005193500b600d80050012003400386eb11f60b8c38c86e9003e25044958621038d006e0b8800d00b21c6c00d4029800a23ea005c02b000e00b4490802912310016004892b000a00344a5400584f22344003800b12a2014449b800d001201641a987111c5221942568c1f000a253414e85ce800b09cc45c865f000e014449b84ad0012003413c88d106a61c44714886d0e6a21943e488670f52253c5c882eb06a200142a98701060a01b2005c00b000e000a005c27911a20d4c005800d000e297a005c86513ba25d40b84009801a001c13c88d11bc60024005871112a2000c0178511006a23ec6fd8de9113e252c1a982bd0c4204ac0c68b1f0e0e12144ed871710ce22e41708b5914da0fac30740358e32002a017c00b004f1c44075400b801a00240248007183e0024006800b0a22145428c813b005a183438a89511942347c0158923182619f2005c71512a200ac48e871b1282))) (q (q (ReplayFast.packedGroup 6 0x3644688af10e222fc21981d4800f1c4400288e70006002c72e800b0e222544015800511ce000c0168007116223cc000834f0f8221941788c97194627ec2cc8df10c8a14740764007800e000c0e98007013a00143888951000600b446881c9005e026421586dd1a91001e002871112a2000c0168027000e022c00488d1039200bc288842b00ae3522004c00b000600144a88eef11ce00b4086897d09ea14446f88009115a22ec43888af11663cbc1a78143142a0f24432886b04361b54258840113ba1ecc40b8083083231d4177875b0751002600288e7007e23ea003c00b0e22006c001c02d00160014473801700060b8400387110ade2544006802b0276004468f891f120a23cc3c5893710b21fdc5918917083e0022003c003007607b400b80071bc600b400288e70276004449b891d094e167c5d08f7c8077005c0068011000600ec750803c807718844a7802d000e003400b8011126e00ec60f800511ce23ec2cf8a3910d6205c036403b8276307c4a88ca100562694482400d80060b840058193015e14a4039880d0032073c0258299199e042405f4003802e000c00682df0076011401bc049006d011601d800d002e002c00288e70e2213940888951042604ec008802b11e61a046ac403b84e200ea020c509120d00ee001802f12a21c44022402f92560014473802d11a223ec3bc8882801b005c001860d002e001c001800d0012002c02d400d801a019a011c4ff10f10036002827111a20cec0038051126e000c00b87111aae307c016800b16ee25642cf8dc502fa01f4156800d0a26063403a881110de22542a987f08007005c4a58271000e000c49b802f005625443888c1f096a04ec25380171bc6002c00288e70e9a219c01182df0f960e22011c003004624da001c007002e002c00288e7009a01443cb852512a2076400182b5059623445bb806f0856275c45189dd0d220a746e28d0503d500be1388533000e005c005802305be1e5c26287cb10f613d45898b990611008e44f853300461c44017402391a2005c0038de3183e008c53d8625129d008e00288e7104e1ebc75c4007800e2474011802d1f0a005c0038011126e013c0118271008204ec253802d0aaa001447388d116ee167c5d082c50e121b3c433886b0fde1ea440b84bf09760f0c5d9810f091200ec0538397133a2212027c017000e0044027802304e224dc0058005056a286c19d84a70f96376c22f404f91f6005c0118007002224dc1388883009e234400288e7058600b2027c007123901064a8804f0056286a01bc011126e00b4005800511ce00dc2cf8eb70aaa010443d8923069e050c03b89f50e1100de0168011126e167c75b8005071a00dc435400784e2005c00380230f2e0184037c00b1be20032030c0070a4a008c1388060805f00140058951005e239a030cccf16320f5c06c89bc800f008c00b80070e22018404b863b04e200e414889da80c3001c388802304e2011202cc68b071a219c43581bf102e0162022c00511ce005c016800b11a22ddc12f8e2910ce21ac3d48817096e15ac022856700b3089c43e4045801637c2003c023002e002c38e8045000e0124004400792a2008c0058059000e3df202cc00511ce254400b800b1be2008c02c88670f5209c446881550ace15aa02cc00511ce328c47d400d800a2ddc19d800c808b001400b800b056a0b7c165800916ee37c4006c00d14e22de201bc817006e253a011c005002e00b4011845b178224dc2cf827116f2219c43587f7102e0114388894f0096014e48e855500c1012e0a589b6807b00f449b4045805a005c22d89370b3e2f04170800b12a2122c015851d0a52059201ec00b178600b42cf80051afa0e32011c27100460014473800b05c2005c01e8951005637c45bc886513ba019c2b78219027600444798d1f0f1500f60028b77002e008c00582e1005a1c440cc8183129e38a4008886710d624dc5c887ef0f52205c48e892b09ee155453c8a4f14b2176c6f0807f00a604d429780c08047001400582e1002e00b4750851d04e2012c38e863b0306004449b859f16f221943e4802312f224742aa84a70a6e105c225865509022c6200bc0450e2200f400b8685183e0234318805905c207fc0388d8b0047008c037826280e3059c5be8cce80b3011401e8017011a1a1464880810c6201c402c8937005a3adc00288e70b3e24742aa8037102227245b68f7c811b1a140478cce80fb00b449b859f1d6e002c00288e70e0a21ac40b807d0aaa0a5c01b893480fb01f449140818a221c442278162802f01143888017129d01c6367804480b309040284017807a0114016800511ce016400b83670fc607fc468897710d6205c0368241126e01f42aa807080fb23cc482897b112d01c62cf806080db014448e890d126e15541904017807a0114388844f002e01b402889370e2200b400288e7004b23ec1a7859f0e162184012406d808a005c0288937007a1c442278059005a3adc005800511ce037446888fb12ee167c435881700ee00dc0a1855510f5005e01e80450e22113c00b8059005a3adc00288e700da0b7c31880dd188623445bb8db1199e25dc0c283e50252219c4358dc50f52205c50d82a900fe13cc4ea8599126e155401b406d807a0114388844f00b200b475b800511ce090449b859f123a155401b88111392) (ReplayFast.packedGroup 6 0x205c304800d0d8208244a8822907ed007600a86d7014a17fc001871b000e006c00f800d125625444a0801d126e15640a28020803b000c00082db0016276c31080130e3617fc00383f1000a018c00e803900ea3b5472c80d11b4213a4433401f8006004c38d800712820fcc4a74015802a17fc00980030002002c16d800707e224ac4ed863b0006002c2ff8015014a003449580130e36254400d800707e2250400f801d126e1564013401f814a17fc009800b000e0fc403a8553004d006e2cc80030002002c38d82db000a37c44ed81a10c590056000800511ce00541ac8f7c802b001c28084d70026000c38d8015128e37c455e4015942a001a000c0030e2a0004075401180862202000c0150022000c00d809d0c62074c38a871b11a200044a84015800638040088da5000a239c00383f100061c6408c86eb0622000c38c8631033500066f88011000e00144738b6d10ce21943d487f7000222cc45b887109fa068c5c2401180061c6400840138e32000a008c0150052007c00280111282008c0d08e65004a000c38a8951000e0fc447388b9002600044328ed5003a025410240299be200a400381cb125500a6001871512a200144738bf7116e111c3824023803e000c38a85cb002200140114025803e000c38a85cb002200142cc8df10342008e1fa89db03de0b3c0f2401f803e247449b80090b3e008c0038003000a239c38a871912a21564012892b078a2c8c0f988be804b24dc0048559000e001447388bb125a255400088131575008e00485cb126e001c1f88003000a239c288859f00460b3c38a871913b625442ac802511762554000849110262fac2ee8885026a02545438bdf018a11f400c81cd06d20b442e340258012000c01187150e32009449b800912a215642cf80071106009e0a2894e804b000c38a89510e32172c49b800707e22a1c5ef894f159e03c43458d17008d008e00489370006001447388d10e2a25443bd88b8803f00ac0068950802b1c6c0014007800e002e0198002800f001c486892b003e09c400187190016252c00288e711a20d6400f8f3b11060054010889f0d1606341608dc480430eac001401f802a006e0068012802b000c171801e8027393400180050d6e239a006c7150005002e2508002800f001c004ce510005001e2e58007121a000c38a82cf000a239c00f82711cb9001e003890d00060fd438a89510a52172c00286390a1a387a003c00711a200144738883010a15e40a7400780060b8c0034003800623ea003c01f1219000e00488d1005a001c01382b7000a239c183834d001a06ac001800b1256253c6f8828d1442053c53a888310ce21944368089010e1fdc3d9873505da08c40ae8bc1121a13f4018868b02ad00360118003800a004c00185ff002224dc004800d000e00b42cf894f16f221ac40b80528007252c009813b0076004c001800500161f8c5d1401391f6009c009889f0012234415b800511ce0d34288809712a200044eb4013800e253c00488d1056e0014473834d17721f0c3df87a913920082006c00300120034003894f043e11da006c00d000e002c31c81ee801b0014005800311ce04ec72383108013000c005800511ce002400684b50276004c28c84e70621004e006802d096a004c00889370aaa002400180151296079c0b9801a802b0024006802d096a004c00889370aaa001c00a851d129e2f742cc823b1295005600482d30026001c01b4013800622e400481ff1106001447380090006003425a821f03fe0ebc163802d1d6e00ac4a8813b00be004c00a8937094e15546118792802b09340284013801200340158951002624dc0288c2901fe0f942f7809b13a9004e003800d0012087c4a7802d094e15542cf8b6a801b0024001802d000a239c006801b002a22c4479891f060e07fc1d78bcd00261f0a00ac01b001a252c0058009000e000c00288e7005e07fc00a89511dde22e400081de802b002400381ff005e005413d8511005a00144738029006a307c0128936806b144461483e503220ac42784029800632240dc8834801b0034169800900922472006c009000600a41f88007005a002c00288e700321dd4144801b0d1623ec1a7800d157e2ef43b74029923a05fc00180290012025c3758003000a239c2d088fb113e00d445c401b800e253a004c009123a24ac004801b002224dc0168007000a239c01385a30aaa10fc775401b8012002c00d8bc30276001c0018005007a0b5401d8631033a0744153809f016a04f415983c108fe0fa41a5807b0492312c49b8079125500f600d8009001614c40e8813b0077000c00580051c39006e25e80690035004e3ce84088013001c001802d0016008c4be802f0076002445688b3117e12e445784fd0c46124461c81bf06f50026003894f000a239c01d8023005e25f40038003005a002c004871d002624dc5c78eeb10ce1fdc4958b231219002601d8023005e25f40038003005a0014004803d126e15fc01f883900b100fe00288e7005a21e447889071dce3d1201ec00511ce001c016859f00b221e41b688f08077008c4a5802f8006074a013c0031171008e00288e7000e000c016894f1256168c44f88fb0a1622e200dc0050006001c67986eb125600144738003005a168c44f8c190b4223ec28587091bd621c200bc017008221f200bc4fd0045)) (q (ReplayFast.packedGroup 4 0x1c6c4a08013129e00041388007092200040058005001a019400783f1002e002447388d116da21a4435883d102e17642a9801900061c544a880130e36001c1f8800d00c60e0c5f0401980160004002800d00ca09d402e8cce802b09c4000400d801a252a007c00d12960004005851100ca09c403540098016000c00082db000a1664004800f13b62b142cf89371b9a0682007c0030e3637c2006c013000e0fc42ff800d035618ec001800100161c6c16d89db1be217fc0098005001e219c1388ed4801f001c00780030002002c38d82db13b637c400a87f7034e3df2007c0030002002c38d871512a20b6c4ed8df10dd213d40068007002a003c3138013000a239c49889290d161244382821110ce21a443587d9107a205c1e383fb07ed005600a801300060004005871b05b6001c4a7888100320fcc32086e88033004c00383f1001a06ac2ff863a802b00340d585ff0026002c00383f1000618ec1fa400d80060004005871b05b6001c1f8800d002a1904374892b110601cc13081fb0032073c19c8286802b0034009894f00060004005871b000e005449b880d07e6220200ac5ff0036004c4a780030e36001c2568abd09fa2502006c00700061c6c00e889d0026229424883f106b6005436b85ff00361a2c382805510ce21a44358a6d107a) (q (ReplayFast.packedGroup 2 0x24dc0008005001a019400780090e36001c47383590e12219c3fb8011002e0054468801300061c54004800511ce0d64384886b102e254400c8937000e15646274017802a2344009800300161c54000871b0012001447383590e1221ac40b8951003224dc0068065001e001c1f889291262005c12e40198006) (ReplayFast.packedGroup 0 0x2a2344001800b0032)))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok1835598 : (runProg 6 (evenMask 217) (s1835598,get4 s1835598 0) p1835598).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit123444.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H3_R1_H3_R1_H4_R1_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H2_R1_H1_R1.H3 := by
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
  have Z18 := (m.lowC 0 0 [1, 2, 4, 8, 16, 32] (by decide))
  have Z31 := (m.upC 0 1 [8, 16] (by decide))
  have Z32 := (m.upC 0 1 [8, 32] (by decide))
  have Z33 := (m.upC 0 1 [16, 32] (by decide))
  have Z34 := (m.lowC 0 1 [1, 2, 4, 8, 16, 32] (by decide))
  have Z161 := (m.upC 3 0 [11, 19, 35] (by decide))
  have Z163 := (m.lowC 3 0 [2, 1, 7, 11, 35] (by decide))
  have Z187 := (m.upC 3 1 [11, 19, 35] (by decide))
  have Z188 := (m.lowC 3 1 [2, 1, 7, 11, 19] (by decide))
  have Z189 := (m.lowC 3 1 [2, 1, 7, 11, 35] (by decide))
  have Z190 := (m.lowC 3 1 [2, 1, 7, 19, 35] (by decide))
  have Z247 := (m.pinC 5 0 (by decide))
  have Z248 := (m.pinC 5 1 (by decide))
  have Z261 := (m.upC 5 0 [13, 21] (by decide))
  have Z262 := (m.upC 5 0 [13, 37] (by decide))
  have Z263 := (m.upC 5 0 [21, 37] (by decide))
  have Z264 := (m.lowC 5 0 [4, 7, 1, 13, 21, 37] (by decide))
  have Z277 := (m.upC 5 1 [13, 21] (by decide))
  have Z278 := (m.upC 5 1 [13, 37] (by decide))
  have Z279 := (m.upC 5 1 [21, 37] (by decide))
  have Z280 := (m.lowC 5 1 [4, 7, 1, 13, 21, 37] (by decide))
  have Z281 := (m.pinC 6 0 (by decide))
  have Z282 := (m.pinC 6 1 (by decide))
  have Z295 := (m.upC 6 0 [14, 22] (by decide))
  have Z296 := (m.upC 6 0 [14, 38] (by decide))
  have Z297 := (m.upC 6 0 [22, 38] (by decide))
  have Z298 := (m.lowC 6 0 [7, 4, 2, 14, 22, 38] (by decide))
  have Z311 := (m.upC 6 1 [14, 22] (by decide))
  have Z312 := (m.upC 6 1 [14, 38] (by decide))
  have Z313 := (m.upC 6 1 [22, 38] (by decide))
  have Z314 := (m.lowC 6 1 [7, 4, 2, 14, 22, 38] (by decide))
  have Z370 := (m.upC 8 0 [9, 10, 0] (by decide))
  have Z373 := (m.upC 8 0 [9, 12, 0] (by decide))
  have Z377 := (m.upC 8 0 [9, 0, 40] (by decide))
  have Z379 := (m.upC 8 0 [10, 12, 0] (by decide))
  have Z386 := (m.upC 8 0 [12, 0, 40] (by decide))
  have Z391 := (m.lowC 8 0 [9, 10, 12, 24, 40] (by decide))
  have Z396 := (m.upC 8 1 [9, 10, 0] (by decide))
  have Z399 := (m.upC 8 1 [9, 12, 0] (by decide))
  have Z402 := (m.upC 8 1 [9, 0, 24] (by decide))
  have Z405 := (m.upC 8 1 [10, 12, 0] (by decide))
  have Z408 := (m.upC 8 1 [10, 0, 24] (by decide))
  have Z411 := (m.upC 8 1 [12, 0, 24] (by decide))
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
  have Z447 := (m.lowC 9 0 [11, 13, 1, 25, 41] (by decide))
  have Z451 := (m.upC 9 1 [8, 11, 41] (by decide))
  have Z454 := (m.upC 9 1 [8, 13, 41] (by decide))
  have Z457 := (m.upC 9 1 [8, 25, 41] (by decide))
  have Z459 := (m.upC 9 1 [11, 13, 25] (by decide))
  have Z460 := (m.upC 9 1 [11, 13, 41] (by decide))
  have Z463 := (m.upC 9 1 [11, 25, 41] (by decide))
  have Z466 := (m.upC 9 1 [13, 25, 41] (by decide))
  have Z468 := (m.lowC 9 1 [8, 11, 13, 1, 25] (by decide))
  have Z469 := (m.lowC 9 1 [8, 11, 13, 1, 41] (by decide))
  have Z471 := (m.lowC 9 1 [8, 11, 1, 25, 41] (by decide))
  have Z472 := (m.lowC 9 1 [8, 13, 1, 25, 41] (by decide))
  have Z474 := (m.sepC 10 (by decide))
  have Z480 := (m.upC 10 0 [11, 14, 26] (by decide))
  have Z481 := (m.upC 10 0 [11, 14, 42] (by decide))
  have Z484 := (m.upC 10 0 [11, 26, 42] (by decide))
  have Z490 := (m.upC 10 0 [8, 26, 42] (by decide))
  have Z493 := (m.upC 10 0 [14, 26, 42] (by decide))
  have Z495 := (m.lowC 10 0 [11, 8, 14, 2, 26] (by decide))
  have Z496 := (m.lowC 10 0 [11, 8, 14, 2, 42] (by decide))
  have Z504 := (m.upC 10 1 [11, 8, 42] (by decide))
  have Z506 := (m.upC 10 1 [11, 14, 26] (by decide))
  have Z507 := (m.upC 10 1 [11, 14, 42] (by decide))
  have Z510 := (m.upC 10 1 [11, 26, 42] (by decide))
  have Z513 := (m.upC 10 1 [8, 14, 42] (by decide))
  have Z516 := (m.upC 10 1 [8, 26, 42] (by decide))
  have Z519 := (m.upC 10 1 [14, 26, 42] (by decide))
  have Z521 := (m.lowC 10 1 [11, 8, 14, 2, 26] (by decide))
  have Z522 := (m.lowC 10 1 [11, 8, 14, 2, 42] (by decide))
  have Z524 := (m.lowC 10 1 [11, 8, 2, 26, 42] (by decide))
  have Z526 := (m.lowC 10 1 [8, 14, 2, 26, 42] (by decide))
  have Z527 := (m.sepC 11 (by decide))
  have Z528 := (m.upC 11 0 [10, 9, 15] (by decide))
  have Z552 := (m.lowC 11 0 [10, 15, 3, 27, 43] (by decide))
  have Z553 := (m.lowC 11 0 [9, 15, 3, 27, 43] (by decide))
  have Z554 := (m.upC 11 1 [10, 9, 15] (by decide))
  have Z555 := (m.upC 11 1 [10, 9, 3] (by decide))
  have Z556 := (m.upC 11 1 [10, 9, 27] (by decide))
  have Z561 := (m.upC 11 1 [10, 3, 27] (by decide))
  have Z562 := (m.upC 11 1 [10, 3, 43] (by decide))
  have Z563 := (m.upC 11 1 [10, 27, 43] (by decide))
  have Z566 := (m.upC 11 1 [9, 15, 43] (by decide))
  have Z569 := (m.upC 11 1 [9, 27, 43] (by decide))
  have Z574 := (m.lowC 11 1 [10, 9, 15, 3, 27] (by decide))
  have Z575 := (m.lowC 11 1 [10, 9, 15, 3, 43] (by decide))
  have Z576 := (m.lowC 11 1 [10, 9, 15, 27, 43] (by decide))
  have Z577 := (m.lowC 11 1 [10, 9, 3, 27, 43] (by decide))
  have Z578 := (m.lowC 11 1 [10, 15, 3, 27, 43] (by decide))
  have Z579 := (m.lowC 11 1 [9, 15, 3, 27, 43] (by decide))
  have Z580 := (m.sepC 12 (by decide))
  have Z590 := (m.upC 12 0 [13, 28, 44] (by decide))
  have Z599 := (m.upC 12 0 [8, 28, 44] (by decide))
  have Z601 := (m.lowC 12 0 [13, 14, 8, 4, 28] (by decide))
  have Z602 := (m.lowC 12 0 [13, 14, 8, 4, 44] (by decide))
  have Z609 := (m.upC 12 1 [13, 14, 28] (by decide))
  have Z616 := (m.upC 12 1 [13, 28, 44] (by decide))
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
  have Z644 := (m.upC 13 0 [15, 9, 5] (by decide))
  have Z647 := (m.upC 13 0 [15, 5, 29] (by decide))
  have Z648 := (m.upC 13 0 [15, 5, 45] (by decide))
  have Z650 := (m.upC 13 0 [9, 5, 29] (by decide))
  have Z651 := (m.upC 13 0 [9, 5, 45] (by decide))
  have Z656 := (m.lowC 13 0 [12, 15, 9, 29, 45] (by decide))
  have Z661 := (m.upC 13 1 [12, 15, 5] (by decide))
  have Z664 := (m.upC 13 1 [12, 9, 5] (by decide))
  have Z667 := (m.upC 13 1 [12, 5, 29] (by decide))
  have Z668 := (m.upC 13 1 [12, 5, 45] (by decide))
  have Z670 := (m.upC 13 1 [15, 9, 5] (by decide))
  have Z674 := (m.upC 13 1 [15, 5, 45] (by decide))
  have Z676 := (m.upC 13 1 [9, 5, 29] (by decide))
  have Z677 := (m.upC 13 1 [9, 5, 45] (by decide))
  have Z679 := (m.upC 13 1 [5, 29, 45] (by decide))
  have Z682 := (m.lowC 13 1 [12, 15, 9, 29, 45] (by decide))
  have Z688 := (m.upC 14 0 [15, 12, 6] (by decide))
  have Z691 := (m.upC 14 0 [15, 10, 6] (by decide))
  have Z694 := (m.upC 14 0 [15, 6, 30] (by decide))
  have Z695 := (m.upC 14 0 [15, 6, 46] (by decide))
  have Z697 := (m.upC 14 0 [12, 10, 6] (by decide))
  have Z700 := (m.upC 14 0 [12, 6, 30] (by decide))
  have Z701 := (m.upC 14 0 [12, 6, 46] (by decide))
  have Z703 := (m.upC 14 0 [10, 6, 30] (by decide))
  have Z704 := (m.upC 14 0 [10, 6, 46] (by decide))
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
  have Z766 := (m.upC 15 1 [14, 13, 11] (by decide))
  have Z768 := (m.upC 15 1 [14, 13, 31] (by decide))
  have Z771 := (m.upC 15 1 [14, 11, 31] (by decide))
  have Z786 := (m.lowC 15 1 [14, 13, 11, 7, 31] (by decide))
  have Z787 := (m.lowC 15 1 [14, 13, 11, 7, 47] (by decide))
  have Z789 := (m.lowC 15 1 [14, 13, 7, 31, 47] (by decide))
  have Z790 := (m.lowC 15 1 [14, 11, 7, 31, 47] (by decide))
  have Z791 := (m.lowC 15 1 [13, 11, 7, 31, 47] (by decide))
  have Z795 := (m.upC 16 0 [17, 18, 0] (by decide))
  have Z798 := (m.upC 16 0 [17, 20, 0] (by decide))
  have Z802 := (m.upC 16 0 [17, 0, 48] (by decide))
  have Z804 := (m.upC 16 0 [18, 20, 0] (by decide))
  have Z808 := (m.upC 16 0 [18, 0, 48] (by decide))
  have Z811 := (m.upC 16 0 [20, 0, 48] (by decide))
  have Z824 := (m.upC 16 1 [17, 20, 0] (by decide))
  have Z826 := (m.upC 16 1 [17, 24, 0] (by decide))
  have Z830 := (m.upC 16 1 [18, 20, 0] (by decide))
  have Z832 := (m.upC 16 1 [18, 24, 0] (by decide))
  have Z835 := (m.upC 16 1 [20, 24, 0] (by decide))
  have Z845 := (m.sepC 17 (by decide))
  have Z847 := (m.upC 17 0 [16, 19, 25] (by decide))
  have Z856 := (m.upC 17 0 [19, 21, 25] (by decide))
  have Z868 := (m.lowC 17 0 [16, 19, 21, 1, 49] (by decide))
  have Z870 := (m.lowC 17 0 [16, 21, 25, 1, 49] (by decide))
  have Z872 := (m.upC 17 1 [16, 19, 21] (by decide))
  have Z873 := (m.upC 17 1 [16, 19, 25] (by decide))
  have Z876 := (m.upC 17 1 [16, 21, 25] (by decide))
  have Z882 := (m.upC 17 1 [19, 21, 25] (by decide))
  have Z894 := (m.lowC 17 1 [16, 19, 21, 1, 49] (by decide))
  have Z895 := (m.lowC 17 1 [16, 19, 25, 1, 49] (by decide))
  have Z896 := (m.lowC 17 1 [16, 21, 25, 1, 49] (by decide))
  have Z898 := (m.sepC 18 (by decide))
  have Z900 := (m.upC 18 0 [19, 16, 26] (by decide))
  have Z903 := (m.upC 18 0 [19, 22, 26] (by decide))
  have Z905 := (m.upC 18 0 [19, 22, 50] (by decide))
  have Z907 := (m.upC 18 0 [19, 26, 50] (by decide))
  have Z913 := (m.upC 18 0 [16, 26, 50] (by decide))
  have Z916 := (m.upC 18 0 [22, 26, 50] (by decide))
  have Z921 := (m.lowC 18 0 [19, 16, 22, 2, 50] (by decide))
  have Z924 := (m.lowC 18 0 [16, 22, 26, 2, 50] (by decide))
  have Z928 := (m.upC 18 1 [19, 16, 50] (by decide))
  have Z929 := (m.upC 18 1 [19, 22, 26] (by decide))
  have Z931 := (m.upC 18 1 [19, 22, 50] (by decide))
  have Z933 := (m.upC 18 1 [19, 26, 50] (by decide))
  have Z935 := (m.upC 18 1 [16, 22, 26] (by decide))
  have Z937 := (m.upC 18 1 [16, 22, 50] (by decide))
  have Z942 := (m.upC 18 1 [22, 26, 50] (by decide))
  have Z945 := (m.lowC 18 1 [19, 16, 22, 26, 2] (by decide))
  have Z947 := (m.lowC 18 1 [19, 16, 22, 2, 50] (by decide))
  have Z950 := (m.lowC 18 1 [16, 22, 26, 2, 50] (by decide))
  have Z951 := (m.sepC 19 (by decide))
  have Z952 := (m.upC 19 0 [18, 17, 23] (by decide))
  have Z953 := (m.upC 19 0 [18, 17, 27] (by decide))
  have Z962 := (m.upC 19 0 [17, 23, 27] (by decide))
  have Z965 := (m.upC 19 0 [17, 27, 3] (by decide))
  have Z966 := (m.upC 19 0 [17, 27, 51] (by decide))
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
  have Z985 := (m.upC 19 1 [18, 27, 3] (by decide))
  have Z987 := (m.upC 19 1 [18, 3, 51] (by decide))
  have Z993 := (m.upC 19 1 [17, 3, 51] (by decide))
  have Z994 := (m.upC 19 1 [23, 27, 3] (by decide))
  have Z996 := (m.upC 19 1 [23, 3, 51] (by decide))
  have Z998 := (m.lowC 19 1 [18, 17, 23, 27, 3] (by decide))
  have Z999 := (m.lowC 19 1 [18, 17, 23, 27, 51] (by decide))
  have Z1000 := (m.lowC 19 1 [18, 17, 23, 3, 51] (by decide))
  have Z1001 := (m.lowC 19 1 [18, 17, 27, 3, 51] (by decide))
  have Z1002 := (m.lowC 19 1 [18, 23, 27, 3, 51] (by decide))
  have Z1003 := (m.lowC 19 1 [17, 23, 27, 3, 51] (by decide))
  have Z1004 := (m.sepC 20 (by decide))
  have Z1006 := (m.upC 20 0 [21, 22, 28] (by decide))
  have Z1009 := (m.upC 20 0 [21, 16, 28] (by decide))
  have Z1013 := (m.upC 20 0 [21, 28, 52] (by decide))
  have Z1019 := (m.upC 20 0 [22, 28, 52] (by decide))
  have Z1022 := (m.upC 20 0 [16, 28, 52] (by decide))
  have Z1027 := (m.lowC 20 0 [21, 22, 16, 4, 52] (by decide))
  have Z1032 := (m.upC 20 1 [21, 22, 28] (by decide))
  have Z1035 := (m.upC 20 1 [21, 16, 28] (by decide))
  have Z1037 := (m.upC 20 1 [21, 16, 52] (by decide))
  have Z1039 := (m.upC 20 1 [21, 28, 52] (by decide))
  have Z1045 := (m.upC 20 1 [22, 28, 52] (by decide))
  have Z1048 := (m.upC 20 1 [16, 28, 52] (by decide))
  have Z1051 := (m.lowC 20 1 [21, 22, 16, 28, 4] (by decide))
  have Z1053 := (m.lowC 20 1 [21, 22, 16, 4, 52] (by decide))
  have Z1056 := (m.lowC 20 1 [22, 16, 28, 4, 52] (by decide))
  have Z1057 := (m.sepC 21 (by decide))
  have Z1063 := (m.upC 21 0 [20, 17, 5] (by decide))
  have Z1067 := (m.upC 21 0 [20, 5, 53] (by decide))
  have Z1069 := (m.upC 21 0 [23, 17, 5] (by decide))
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
  have Z1120 := (m.upC 22 0 [23, 6, 54] (by decide))
  have Z1122 := (m.upC 22 0 [20, 18, 6] (by decide))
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
  have Z1187 := (m.lowC 23 0 [22, 21, 31, 7, 55] (by decide))
  have Z1190 := (m.upC 23 1 [22, 21, 19] (by decide))
  have Z1191 := (m.upC 23 1 [22, 21, 31] (by decide))
  have Z1194 := (m.upC 23 1 [22, 19, 31] (by decide))
  have Z1200 := (m.upC 23 1 [21, 19, 31] (by decide))
  have Z1202 := (m.upC 23 1 [21, 19, 55] (by decide))
  have Z1204 := (m.upC 23 1 [21, 31, 55] (by decide))
  have Z1207 := (m.upC 23 1 [19, 31, 55] (by decide))
  have Z1213 := (m.lowC 23 1 [22, 21, 31, 7, 55] (by decide))
  have Z1214 := (m.lowC 23 1 [22, 19, 31, 7, 55] (by decide))
  have Z1216 := (m.sepC 24 (by decide))
  have Z1246 := (m.upC 24 1 [25, 26, 56] (by decide))
  have Z1249 := (m.upC 24 1 [25, 28, 56] (by decide))
  have Z1251 := (m.upC 24 1 [25, 16, 56] (by decide))
  have Z1252 := (m.upC 24 1 [25, 8, 56] (by decide))
  have Z1255 := (m.upC 24 1 [26, 28, 56] (by decide))
  have Z1257 := (m.upC 24 1 [26, 16, 56] (by decide))
  have Z1258 := (m.upC 24 1 [26, 8, 56] (by decide))
  have Z1260 := (m.upC 24 1 [28, 16, 56] (by decide))
  have Z1261 := (m.upC 24 1 [28, 8, 56] (by decide))
  have Z1263 := (m.lowC 24 1 [25, 26, 28, 16, 8] (by decide))
  have Z1269 := (m.sepC 25 (by decide))
  have Z1287 := (m.upC 25 0 [29, 17, 57] (by decide))
  have Z1291 := (m.lowC 25 0 [24, 27, 29, 17, 57] (by decide))
  have Z1292 := (m.lowC 25 0 [24, 27, 29, 9, 57] (by decide))
  have Z1293 := (m.lowC 25 0 [24, 27, 17, 9, 57] (by decide))
  have Z1294 := (m.lowC 25 0 [24, 29, 17, 9, 57] (by decide))
  have Z1298 := (m.upC 25 1 [24, 27, 9] (by decide))
  have Z1301 := (m.upC 25 1 [24, 29, 9] (by decide))
  have Z1303 := (m.upC 25 1 [24, 17, 9] (by decide))
  have Z1312 := (m.upC 25 1 [29, 17, 9] (by decide))
  have Z1321 := (m.lowC 25 1 [27, 29, 17, 9, 57] (by decide))
  have Z1322 := (m.sepC 26 (by decide))
  have Z1328 := (m.upC 26 0 [27, 30, 10] (by decide))
  have Z1330 := (m.upC 26 0 [27, 18, 10] (by decide))
  have Z1344 := (m.lowC 26 0 [27, 24, 30, 18, 58] (by decide))
  have Z1345 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1346 := (m.lowC 26 0 [27, 24, 18, 10, 58] (by decide))
  have Z1347 := (m.lowC 26 0 [27, 30, 18, 10, 58] (by decide))
  have Z1348 := (m.lowC 26 0 [24, 30, 18, 10, 58] (by decide))
  have Z1351 := (m.upC 26 1 [27, 24, 10] (by decide))
  have Z1359 := (m.upC 26 1 [24, 30, 18] (by decide))
  have Z1360 := (m.upC 26 1 [24, 30, 10] (by decide))
  have Z1362 := (m.upC 26 1 [24, 18, 10] (by decide))
  have Z1373 := (m.lowC 26 1 [27, 30, 18, 10, 58] (by decide))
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
  have Z1405 := (m.upC 27 1 [26, 25, 59] (by decide))
  have Z1406 := (m.upC 27 1 [26, 31, 19] (by decide))
  have Z1408 := (m.upC 27 1 [26, 31, 59] (by decide))
  have Z1409 := (m.upC 27 1 [26, 19, 11] (by decide))
  have Z1410 := (m.upC 27 1 [26, 19, 59] (by decide))
  have Z1411 := (m.upC 27 1 [26, 11, 59] (by decide))
  have Z1412 := (m.upC 27 1 [25, 31, 19] (by decide))
  have Z1413 := (m.upC 27 1 [25, 31, 11] (by decide))
  have Z1414 := (m.upC 27 1 [25, 31, 59] (by decide))
  have Z1415 := (m.upC 27 1 [25, 19, 11] (by decide))
  have Z1416 := (m.upC 27 1 [25, 19, 59] (by decide))
  have Z1417 := (m.upC 27 1 [25, 11, 59] (by decide))
  have Z1419 := (m.upC 27 1 [31, 19, 59] (by decide))
  have Z1420 := (m.upC 27 1 [31, 11, 59] (by decide))
  have Z1421 := (m.upC 27 1 [19, 11, 59] (by decide))
  have Z1422 := (m.lowC 27 1 [26, 25, 31, 19, 11] (by decide))
  have Z1428 := (m.sepC 28 (by decide))
  have Z1450 := (m.lowC 28 0 [29, 30, 24, 20, 60] (by decide))
  have Z1451 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
  have Z1453 := (m.lowC 28 0 [29, 24, 20, 12, 60] (by decide))
  have Z1455 := (m.upC 28 1 [29, 30, 24] (by decide))
  have Z1459 := (m.upC 28 1 [29, 24, 20] (by decide))
  have Z1460 := (m.upC 28 1 [29, 24, 12] (by decide))
  have Z1462 := (m.upC 28 1 [29, 20, 12] (by decide))
  have Z1465 := (m.upC 28 1 [30, 24, 20] (by decide))
  have Z1466 := (m.upC 28 1 [30, 24, 12] (by decide))
  have Z1468 := (m.upC 28 1 [30, 20, 12] (by decide))
  have Z1471 := (m.upC 28 1 [24, 20, 12] (by decide))
  have Z1478 := (m.lowC 28 1 [29, 30, 20, 12, 60] (by decide))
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
  have Z1508 := (m.upC 29 1 [28, 31, 25] (by decide))
  have Z1509 := (m.upC 29 1 [28, 31, 21] (by decide))
  have Z1510 := (m.upC 29 1 [28, 31, 13] (by decide))
  have Z1512 := (m.upC 29 1 [28, 25, 21] (by decide))
  have Z1513 := (m.upC 29 1 [28, 25, 13] (by decide))
  have Z1516 := (m.upC 29 1 [28, 21, 61] (by decide))
  have Z1517 := (m.upC 29 1 [28, 13, 61] (by decide))
  have Z1518 := (m.upC 29 1 [31, 25, 21] (by decide))
  have Z1519 := (m.upC 29 1 [31, 25, 13] (by decide))
  have Z1523 := (m.upC 29 1 [31, 13, 61] (by decide))
  have Z1525 := (m.upC 29 1 [25, 21, 61] (by decide))
  have Z1526 := (m.upC 29 1 [25, 13, 61] (by decide))
  have Z1528 := (m.lowC 29 1 [28, 31, 25, 21, 13] (by decide))
  have Z1529 := (m.lowC 29 1 [28, 31, 25, 21, 61] (by decide))
  have Z1530 := (m.lowC 29 1 [28, 31, 25, 13, 61] (by decide))
  have Z1531 := (m.lowC 29 1 [28, 31, 21, 13, 61] (by decide))
  have Z1533 := (m.lowC 29 1 [31, 25, 21, 13, 61] (by decide))
  have Z1534 := (m.sepC 30 (by decide))
  have Z1535 := (m.upC 30 0 [31, 28, 26] (by decide))
  have Z1538 := (m.upC 30 0 [31, 28, 62] (by decide))
  have Z1540 := (m.upC 30 0 [31, 26, 14] (by decide))
  have Z1541 := (m.upC 30 0 [31, 26, 62] (by decide))
  have Z1543 := (m.upC 30 0 [31, 22, 62] (by decide))
  have Z1544 := (m.upC 30 0 [31, 14, 62] (by decide))
  have Z1547 := (m.upC 30 0 [28, 26, 62] (by decide))
  have Z1549 := (m.upC 30 0 [28, 22, 62] (by decide))
  have Z1550 := (m.upC 30 0 [28, 14, 62] (by decide))
  have Z1552 := (m.upC 30 0 [26, 22, 62] (by decide))
  have Z1553 := (m.upC 30 0 [26, 14, 62] (by decide))
  have Z1562 := (m.upC 30 1 [31, 28, 22] (by decide))
  have Z1563 := (m.upC 30 1 [31, 28, 14] (by decide))
  have Z1565 := (m.upC 30 1 [31, 26, 22] (by decide))
  have Z1566 := (m.upC 30 1 [31, 26, 14] (by decide))
  have Z1571 := (m.upC 30 1 [28, 26, 22] (by decide))
  have Z1572 := (m.upC 30 1 [28, 26, 14] (by decide))
  have Z1582 := (m.lowC 30 1 [31, 28, 26, 22, 62] (by decide))
  have Z1583 := (m.lowC 30 1 [31, 28, 26, 14, 62] (by decide))
  have Z1584 := (m.lowC 30 1 [31, 28, 22, 14, 62] (by decide))
  have Z1585 := (m.lowC 30 1 [31, 26, 22, 14, 62] (by decide))
  have Z1586 := (m.lowC 30 1 [28, 26, 22, 14, 62] (by decide))
  have Z1587 := (m.sepC 31 (by decide))
  have Z1595 := (m.upC 31 0 [30, 23, 15] (by decide))
  have Z1599 := (m.upC 31 0 [29, 27, 15] (by decide))
  have Z1604 := (m.upC 31 0 [27, 23, 15] (by decide))
  have Z1609 := (m.lowC 31 0 [30, 29, 27, 23, 63] (by decide))
  have Z1610 := (m.lowC 31 0 [30, 29, 27, 15, 63] (by decide))
  have Z1611 := (m.lowC 31 0 [30, 29, 23, 15, 63] (by decide))
  have Z1612 := (m.lowC 31 0 [30, 27, 23, 15, 63] (by decide))
  have Z1613 := (m.lowC 31 0 [29, 27, 23, 15, 63] (by decide))
  have Z1622 := (m.upC 31 1 [30, 23, 63] (by decide))
  have Z1628 := (m.upC 31 1 [29, 23, 63] (by decide))
  have Z1633 := (m.upC 31 1 [23, 15, 63] (by decide))
  have Z1634 := (m.lowC 31 1 [30, 29, 27, 23, 15] (by decide))
  have Z1640 := (m.sepC 32 (by decide))
  have Z1644 := (m.upC 32 0 [33, 34, 0] (by decide))
  have Z1650 := (m.upC 32 0 [33, 48, 0] (by decide))
  have Z1653 := (m.upC 32 0 [34, 36, 0] (by decide))
  have Z1655 := (m.upC 32 0 [34, 40, 0] (by decide))
  have Z1656 := (m.upC 32 0 [34, 48, 0] (by decide))
  have Z1659 := (m.upC 32 0 [36, 48, 0] (by decide))
  have Z1670 := (m.upC 32 1 [33, 34, 0] (by decide))
  have Z1673 := (m.upC 32 1 [33, 36, 0] (by decide))
  have Z1679 := (m.upC 32 1 [34, 36, 0] (by decide))
  have Z1687 := (m.lowC 32 1 [33, 34, 36, 40, 48] (by decide))
  have Z1693 := (m.sepC 33 (by decide))
  have Z1694 := (m.upC 33 0 [32, 35, 37] (by decide))
  have Z1695 := (m.upC 33 0 [32, 35, 41] (by decide))
  have Z1704 := (m.upC 33 0 [35, 37, 41] (by decide))
  have Z1716 := (m.lowC 33 0 [32, 35, 37, 49, 1] (by decide))
  have Z1721 := (m.upC 33 1 [32, 35, 41] (by decide))
  have Z1724 := (m.upC 33 1 [32, 37, 41] (by decide))
  have Z1730 := (m.upC 33 1 [35, 37, 41] (by decide))
  have Z1742 := (m.lowC 33 1 [32, 35, 37, 49, 1] (by decide))
  have Z1743 := (m.lowC 33 1 [32, 35, 41, 49, 1] (by decide))
  have Z1744 := (m.lowC 33 1 [32, 37, 41, 49, 1] (by decide))
  have Z1745 := (m.lowC 33 1 [35, 37, 41, 49, 1] (by decide))
  have Z1746 := (m.sepC 34 (by decide))
  have Z1748 := (m.upC 34 0 [35, 32, 42] (by decide))
  have Z1751 := (m.upC 34 0 [35, 38, 42] (by decide))
  have Z1752 := (m.upC 34 0 [35, 38, 50] (by decide))
  have Z1754 := (m.upC 34 0 [35, 42, 50] (by decide))
  have Z1757 := (m.upC 34 0 [32, 38, 42] (by decide))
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
  have Z1801 := (m.upC 35 0 [34, 33, 43] (by decide))
  have Z1820 := (m.lowC 35 0 [34, 33, 39, 43, 51] (by decide))
  have Z1824 := (m.lowC 35 0 [34, 39, 43, 51, 3] (by decide))
  have Z1825 := (m.lowC 35 0 [33, 39, 43, 51, 3] (by decide))
  have Z1826 := (m.upC 35 1 [34, 33, 39] (by decide))
  have Z1828 := (m.upC 35 1 [34, 33, 51] (by decide))
  have Z1829 := (m.upC 35 1 [34, 33, 3] (by decide))
  have Z1834 := (m.upC 35 1 [34, 43, 3] (by decide))
  have Z1835 := (m.upC 35 1 [34, 51, 3] (by decide))
  have Z1837 := (m.upC 35 1 [33, 39, 51] (by decide))
  have Z1839 := (m.upC 35 1 [33, 43, 51] (by decide))
  have Z1841 := (m.upC 35 1 [33, 51, 3] (by decide))
  have Z1846 := (m.lowC 35 1 [34, 33, 39, 43, 51] (by decide))
  have Z1847 := (m.lowC 35 1 [34, 33, 39, 43, 3] (by decide))
  have Z1849 := (m.lowC 35 1 [34, 33, 43, 51, 3] (by decide))
  have Z1850 := (m.lowC 35 1 [34, 39, 43, 51, 3] (by decide))
  have Z1851 := (m.lowC 35 1 [33, 39, 43, 51, 3] (by decide))
  have Z1852 := (m.sepC 36 (by decide))
  have Z1858 := (m.upC 36 0 [37, 32, 52] (by decide))
  have Z1860 := (m.upC 36 0 [37, 44, 52] (by decide))
  have Z1866 := (m.upC 36 0 [38, 44, 52] (by decide))
  have Z1874 := (m.lowC 36 0 [37, 38, 32, 44, 4] (by decide))
  have Z1875 := (m.lowC 36 0 [37, 38, 32, 52, 4] (by decide))
  have Z1876 := (m.lowC 36 0 [37, 38, 44, 52, 4] (by decide))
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
  have Z1909 := (m.upC 37 0 [36, 39, 5] (by decide))
  have Z1912 := (m.upC 37 0 [36, 33, 5] (by decide))
  have Z1915 := (m.upC 37 0 [36, 53, 5] (by decide))
  have Z1918 := (m.upC 37 0 [39, 33, 5] (by decide))
  have Z1921 := (m.upC 37 0 [39, 53, 5] (by decide))
  have Z1923 := (m.upC 37 0 [33, 45, 5] (by decide))
  have Z1924 := (m.upC 37 0 [33, 53, 5] (by decide))
  have Z1925 := (m.upC 37 0 [45, 53, 5] (by decide))
  have Z1935 := (m.upC 37 1 [36, 39, 5] (by decide))
  have Z1938 := (m.upC 37 1 [36, 33, 5] (by decide))
  have Z1940 := (m.upC 37 1 [36, 45, 5] (by decide))
  have Z1941 := (m.upC 37 1 [36, 53, 5] (by decide))
  have Z1944 := (m.upC 37 1 [39, 33, 5] (by decide))
  have Z1946 := (m.upC 37 1 [39, 45, 5] (by decide))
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
  have Z1974 := (m.upC 38 0 [36, 54, 6] (by decide))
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
  have Z2042 := (m.upC 39 1 [38, 35, 47] (by decide))
  have Z2043 := (m.upC 39 1 [38, 35, 55] (by decide))
  have Z2049 := (m.upC 39 1 [37, 35, 55] (by decide))
  have Z2060 := (m.lowC 39 1 [38, 37, 35, 55, 7] (by decide))
  have Z2061 := (m.lowC 39 1 [38, 37, 47, 55, 7] (by decide))
  have Z2062 := (m.lowC 39 1 [38, 35, 47, 55, 7] (by decide))
  have Z2063 := (m.lowC 39 1 [37, 35, 47, 55, 7] (by decide))
  have Z2067 := (m.upC 40 0 [41, 42, 56] (by decide))
  have Z2070 := (m.upC 40 0 [41, 44, 56] (by decide))
  have Z2072 := (m.upC 40 0 [41, 32, 56] (by decide))
  have Z2074 := (m.upC 40 0 [41, 56, 8] (by decide))
  have Z2076 := (m.upC 40 0 [42, 44, 56] (by decide))
  have Z2078 := (m.upC 40 0 [42, 32, 56] (by decide))
  have Z2080 := (m.upC 40 0 [42, 56, 8] (by decide))
  have Z2081 := (m.upC 40 0 [44, 32, 56] (by decide))
  have Z2117 := (m.sepC 41 (by decide))
  have Z2121 := (m.upC 41 0 [40, 43, 9] (by decide))
  have Z2124 := (m.upC 41 0 [40, 45, 9] (by decide))
  have Z2138 := (m.lowC 41 0 [40, 43, 45, 33, 57] (by decide))
  have Z2139 := (m.lowC 41 0 [40, 43, 45, 33, 9] (by decide))
  have Z2140 := (m.lowC 41 0 [40, 43, 45, 57, 9] (by decide))
  have Z2141 := (m.lowC 41 0 [40, 43, 33, 57, 9] (by decide))
  have Z2142 := (m.lowC 41 0 [40, 45, 33, 57, 9] (by decide))
  have Z2143 := (m.lowC 41 0 [43, 45, 33, 57, 9] (by decide))
  have Z2154 := (m.upC 41 1 [43, 45, 33] (by decide))
  have Z2156 := (m.upC 41 1 [43, 45, 9] (by decide))
  have Z2158 := (m.upC 41 1 [43, 33, 9] (by decide))
  have Z2161 := (m.upC 41 1 [45, 33, 9] (by decide))
  have Z2164 := (m.lowC 41 1 [40, 43, 45, 33, 57] (by decide))
  have Z2166 := (m.lowC 41 1 [40, 43, 45, 57, 9] (by decide))
  have Z2167 := (m.lowC 41 1 [40, 43, 33, 57, 9] (by decide))
  have Z2168 := (m.lowC 41 1 [40, 45, 33, 57, 9] (by decide))
  have Z2170 := (m.sepC 42 (by decide))
  have Z2185 := (m.upC 42 0 [40, 34, 10] (by decide))
  have Z2191 := (m.lowC 42 0 [43, 40, 46, 34, 58] (by decide))
  have Z2193 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
  have Z2194 := (m.lowC 42 0 [43, 40, 34, 58, 10] (by decide))
  have Z2195 := (m.lowC 42 0 [43, 46, 34, 58, 10] (by decide))
  have Z2196 := (m.lowC 42 0 [40, 46, 34, 58, 10] (by decide))
  have Z2201 := (m.upC 42 1 [43, 46, 34] (by decide))
  have Z2203 := (m.upC 42 1 [43, 46, 10] (by decide))
  have Z2205 := (m.upC 42 1 [43, 34, 10] (by decide))
  have Z2214 := (m.upC 42 1 [46, 34, 10] (by decide))
  have Z2217 := (m.lowC 42 1 [43, 40, 46, 34, 58] (by decide))
  have Z2219 := (m.lowC 42 1 [43, 40, 46, 58, 10] (by decide))
  have Z2220 := (m.lowC 42 1 [43, 40, 34, 58, 10] (by decide))
  have Z2222 := (m.lowC 42 1 [40, 46, 34, 58, 10] (by decide))
  have Z2223 := (m.sepC 43 (by decide))
  have Z2224 := (m.upC 43 0 [42, 41, 47] (by decide))
  have Z2225 := (m.upC 43 0 [42, 41, 35] (by decide))
  have Z2227 := (m.upC 43 0 [42, 41, 11] (by decide))
  have Z2228 := (m.upC 43 0 [42, 47, 35] (by decide))
  have Z2230 := (m.upC 43 0 [42, 47, 11] (by decide))
  have Z2232 := (m.upC 43 0 [42, 35, 11] (by decide))
  have Z2234 := (m.upC 43 0 [41, 47, 35] (by decide))
  have Z2236 := (m.upC 43 0 [41, 47, 11] (by decide))
  have Z2238 := (m.upC 43 0 [41, 35, 11] (by decide))
  have Z2241 := (m.upC 43 0 [47, 35, 11] (by decide))
  have Z2247 := (m.lowC 43 0 [42, 41, 35, 59, 11] (by decide))
  have Z2250 := (m.upC 43 1 [42, 41, 47] (by decide))
  have Z2251 := (m.upC 43 1 [42, 41, 35] (by decide))
  have Z2252 := (m.upC 43 1 [42, 41, 59] (by decide))
  have Z2253 := (m.upC 43 1 [42, 41, 11] (by decide))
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
  have Z2268 := (m.upC 43 1 [47, 59, 11] (by decide))
  have Z2269 := (m.upC 43 1 [35, 59, 11] (by decide))
  have Z2271 := (m.lowC 43 1 [42, 41, 47, 35, 11] (by decide))
  have Z2276 := (m.sepC 44 (by decide))
  have Z2280 := (m.upC 44 0 [45, 46, 12] (by decide))
  have Z2297 := (m.lowC 44 0 [45, 46, 40, 36, 60] (by decide))
  have Z2299 := (m.lowC 44 0 [45, 46, 40, 60, 12] (by decide))
  have Z2300 := (m.lowC 44 0 [45, 46, 36, 60, 12] (by decide))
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
  have Z2335 := (m.upC 45 0 [44, 41, 61] (by decide))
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
  have Z2372 := (m.upC 45 1 [41, 37, 61] (by decide))
  have Z2374 := (m.upC 45 1 [41, 61, 13] (by decide))
  have Z2376 := (m.lowC 45 1 [44, 47, 41, 37, 61] (by decide))
  have Z2378 := (m.lowC 45 1 [44, 47, 41, 61, 13] (by decide))
  have Z2379 := (m.lowC 45 1 [44, 47, 37, 61, 13] (by decide))
  have Z2381 := (m.lowC 45 1 [47, 41, 37, 61, 13] (by decide))
  have Z2382 := (m.sepC 46 (by decide))
  have Z2383 := (m.upC 46 0 [47, 44, 42] (by decide))
  have Z2384 := (m.upC 46 0 [47, 44, 38] (by decide))
  have Z2385 := (m.upC 46 0 [47, 44, 62] (by decide))
  have Z2387 := (m.upC 46 0 [47, 42, 38] (by decide))
  have Z2388 := (m.upC 46 0 [47, 42, 62] (by decide))
  have Z2389 := (m.upC 46 0 [47, 42, 14] (by decide))
  have Z2390 := (m.upC 46 0 [47, 38, 62] (by decide))
  have Z2392 := (m.upC 46 0 [47, 62, 14] (by decide))
  have Z2394 := (m.upC 46 0 [44, 42, 62] (by decide))
  have Z2396 := (m.upC 46 0 [44, 38, 62] (by decide))
  have Z2398 := (m.upC 46 0 [44, 62, 14] (by decide))
  have Z2399 := (m.upC 46 0 [42, 38, 62] (by decide))
  have Z2401 := (m.upC 46 0 [42, 62, 14] (by decide))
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
  have Z2435 := (m.sepC 47 (by decide))
  have Z2436 := (m.upC 47 0 [46, 45, 43] (by decide))
  have Z2437 := (m.upC 47 0 [46, 45, 39] (by decide))
  have Z2440 := (m.upC 47 0 [46, 43, 39] (by decide))
  have Z2446 := (m.upC 47 0 [45, 43, 39] (by decide))
  have Z2448 := (m.upC 47 0 [45, 43, 15] (by decide))
  have Z2450 := (m.upC 47 0 [45, 39, 15] (by decide))
  have Z2456 := (m.lowC 47 0 [46, 45, 43, 39, 63] (by decide))
  have Z2458 := (m.lowC 47 0 [46, 45, 43, 63, 15] (by decide))
  have Z2459 := (m.lowC 47 0 [46, 45, 39, 63, 15] (by decide))
  have Z2460 := (m.lowC 47 0 [46, 43, 39, 63, 15] (by decide))
  have Z2461 := (m.lowC 47 0 [45, 43, 39, 63, 15] (by decide))
  have Z2464 := (m.upC 47 1 [46, 45, 63] (by decide))
  have Z2467 := (m.upC 47 1 [46, 43, 63] (by decide))
  have Z2469 := (m.upC 47 1 [46, 39, 63] (by decide))
  have Z2471 := (m.upC 47 1 [46, 63, 15] (by decide))
  have Z2473 := (m.upC 47 1 [45, 43, 63] (by decide))
  have Z2477 := (m.upC 47 1 [45, 63, 15] (by decide))
  have Z2481 := (m.upC 47 1 [39, 63, 15] (by decide))
  have Z2483 := (m.lowC 47 1 [46, 45, 43, 39, 15] (by decide))
  have Z2499 := (m.upC 48 0 [50, 52, 56] (by decide))
  have Z2502 := (m.upC 48 0 [50, 56, 32] (by decide))
  have Z2503 := (m.upC 48 0 [50, 56, 16] (by decide))
  have Z2505 := (m.upC 48 0 [52, 56, 32] (by decide))
  have Z2506 := (m.upC 48 0 [52, 56, 16] (by decide))
  have Z2511 := (m.lowC 48 0 [49, 50, 52, 32, 16] (by decide))
  have Z2594 := (m.sepC 50 (by decide))
  have Z2595 := (m.upC 50 0 [51, 48, 54] (by decide))
  have Z2598 := (m.upC 50 0 [51, 48, 18] (by decide))
  have Z2607 := (m.upC 50 0 [48, 54, 18] (by decide))
  have Z2615 := (m.lowC 50 0 [51, 48, 54, 58, 34] (by decide))
  have Z2616 := (m.lowC 50 0 [51, 48, 54, 58, 18] (by decide))
  have Z2618 := (m.lowC 50 0 [51, 48, 58, 34, 18] (by decide))
  have Z2619 := (m.lowC 50 0 [51, 54, 58, 34, 18] (by decide))
  have Z2620 := (m.lowC 50 0 [48, 54, 58, 34, 18] (by decide))
  have Z2626 := (m.upC 50 1 [51, 54, 34] (by decide))
  have Z2630 := (m.upC 50 1 [51, 34, 18] (by decide))
  have Z2639 := (m.upC 50 1 [54, 34, 18] (by decide))
  have Z2641 := (m.lowC 50 1 [51, 48, 54, 58, 34] (by decide))
  have Z2642 := (m.lowC 50 1 [51, 48, 54, 58, 18] (by decide))
  have Z2644 := (m.lowC 50 1 [51, 48, 58, 34, 18] (by decide))
  have Z2645 := (m.lowC 50 1 [51, 54, 58, 34, 18] (by decide))
  have Z2646 := (m.lowC 50 1 [48, 54, 58, 34, 18] (by decide))
  have Z2647 := (m.sepC 51 (by decide))
  have Z2653 := (m.upC 51 0 [50, 55, 35] (by decide))
  have Z2654 := (m.upC 51 0 [50, 55, 19] (by decide))
  have Z2657 := (m.upC 51 0 [50, 35, 19] (by decide))
  have Z2666 := (m.upC 51 0 [55, 35, 19] (by decide))
  have Z2678 := (m.upC 51 1 [50, 55, 59] (by decide))
  have Z2680 := (m.upC 51 1 [50, 55, 19] (by decide))
  have Z2681 := (m.upC 51 1 [50, 59, 35] (by decide))
  have Z2682 := (m.upC 51 1 [50, 59, 19] (by decide))
  have Z2683 := (m.upC 51 1 [50, 35, 19] (by decide))
  have Z2690 := (m.upC 51 1 [55, 59, 35] (by decide))
  have Z2691 := (m.upC 51 1 [55, 59, 19] (by decide))
  have Z2693 := (m.upC 51 1 [59, 35, 19] (by decide))
  have Z2696 := (m.lowC 51 1 [50, 49, 55, 35, 19] (by decide))
  have Z2700 := (m.sepC 52 (by decide))
  have Z2706 := (m.upC 52 0 [53, 48, 36] (by decide))
  have Z2707 := (m.upC 52 0 [53, 48, 20] (by decide))
  have Z2712 := (m.upC 52 0 [54, 48, 36] (by decide))
  have Z2713 := (m.upC 52 0 [54, 48, 20] (by decide))
  have Z2721 := (m.lowC 52 0 [53, 54, 48, 60, 36] (by decide))
  have Z2722 := (m.lowC 52 0 [53, 54, 48, 60, 20] (by decide))
  have Z2726 := (m.lowC 52 0 [54, 48, 60, 36, 20] (by decide))
  have Z2729 := (m.upC 52 1 [53, 54, 36] (by decide))
  have Z2730 := (m.upC 52 1 [53, 54, 20] (by decide))
  have Z2736 := (m.upC 52 1 [53, 36, 20] (by decide))
  have Z2742 := (m.upC 52 1 [54, 36, 20] (by decide))
  have Z2747 := (m.lowC 52 1 [53, 54, 48, 60, 36] (by decide))
  have Z2748 := (m.lowC 52 1 [53, 54, 48, 60, 20] (by decide))
  have Z2750 := (m.lowC 52 1 [53, 54, 60, 36, 20] (by decide))
  have Z2751 := (m.lowC 52 1 [53, 48, 60, 36, 20] (by decide))
  have Z2752 := (m.lowC 52 1 [54, 48, 60, 36, 20] (by decide))
  have Z2753 := (m.sepC 53 (by decide))
  have Z2755 := (m.upC 53 0 [52, 55, 61] (by decide))
  have Z2756 := (m.upC 53 0 [52, 55, 37] (by decide))
  have Z2757 := (m.upC 53 0 [52, 55, 21] (by decide))
  have Z2761 := (m.upC 53 0 [52, 61, 37] (by decide))
  have Z2762 := (m.upC 53 0 [52, 61, 21] (by decide))
  have Z2767 := (m.upC 53 0 [55, 61, 37] (by decide))
  have Z2768 := (m.upC 53 0 [55, 61, 21] (by decide))
  have Z2776 := (m.lowC 53 0 [52, 55, 49, 37, 21] (by decide))
  have Z2778 := (m.lowC 53 0 [52, 49, 61, 37, 21] (by decide))
  have Z2782 := (m.upC 53 1 [52, 55, 37] (by decide))
  have Z2783 := (m.upC 53 1 [52, 55, 21] (by decide))
  have Z2787 := (m.upC 53 1 [52, 61, 37] (by decide))
  have Z2788 := (m.upC 53 1 [52, 61, 21] (by decide))
  have Z2800 := (m.lowC 53 1 [52, 55, 49, 61, 37] (by decide))
  have Z2801 := (m.lowC 53 1 [52, 55, 49, 61, 21] (by decide))
  have Z2802 := (m.lowC 53 1 [52, 55, 49, 37, 21] (by decide))
  have Z2804 := (m.lowC 53 1 [52, 49, 61, 37, 21] (by decide))
  have Z2805 := (m.lowC 53 1 [55, 49, 61, 37, 21] (by decide))
  have Z2806 := (m.sepC 54 (by decide))
  have Z2807 := (m.upC 54 0 [55, 52, 50] (by decide))
  have Z2808 := (m.upC 54 0 [55, 52, 62] (by decide))
  have Z2811 := (m.upC 54 0 [55, 50, 62] (by decide))
  have Z2814 := (m.upC 54 0 [55, 62, 38] (by decide))
  have Z2815 := (m.upC 54 0 [55, 62, 22] (by decide))
  have Z2817 := (m.upC 54 0 [52, 50, 62] (by decide))
  have Z2820 := (m.upC 54 0 [52, 62, 38] (by decide))
  have Z2821 := (m.upC 54 0 [52, 62, 22] (by decide))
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
  have Z2859 := (m.sepC 55 (by decide))
  have Z2863 := (m.upC 55 0 [54, 53, 23] (by decide))
  have Z2865 := (m.upC 55 0 [54, 51, 39] (by decide))
  have Z2878 := (m.upC 55 0 [51, 39, 23] (by decide))
  have Z2880 := (m.lowC 55 0 [54, 53, 51, 63, 39] (by decide))
  have Z2881 := (m.lowC 55 0 [54, 53, 51, 63, 23] (by decide))
  have Z2883 := (m.lowC 55 0 [54, 53, 63, 39, 23] (by decide))
  have Z2884 := (m.lowC 55 0 [54, 51, 63, 39, 23] (by decide))
  have Z2885 := (m.lowC 55 0 [53, 51, 63, 39, 23] (by decide))
  have Z2887 := (m.upC 55 1 [54, 53, 63] (by decide))
  have Z2890 := (m.upC 55 1 [54, 51, 63] (by decide))
  have Z2893 := (m.upC 55 1 [54, 63, 39] (by decide))
  have Z2894 := (m.upC 55 1 [54, 63, 23] (by decide))
  have Z2896 := (m.upC 55 1 [53, 51, 63] (by decide))
  have Z2902 := (m.upC 55 1 [51, 63, 39] (by decide))
  have Z2908 := (m.lowC 55 1 [54, 53, 51, 39, 23] (by decide))
  have Z2912 := (m.pinC 56 0 (by decide))
  have Z2913 := (m.pinC 56 1 (by decide))
  have Z2916 := (m.upC 56 0 [57, 48] (by decide))
  have Z2917 := (m.upC 56 0 [57, 40] (by decide))
  have Z2926 := (m.upC 56 0 [48, 40] (by decide))
  have Z2929 := (m.lowC 56 0 [57, 58, 60, 48, 40, 24] (by decide))
  have Z2943 := (m.upC 56 1 [48, 24] (by decide))
  have Z2952 := (m.upC 57 0 [56, 61, 41] (by decide))
  have Z2953 := (m.upC 57 0 [56, 61, 25] (by decide))
  have Z2956 := (m.upC 57 0 [56, 41, 25] (by decide))
  have Z3095 := (m.upC 59 1 [63, 51, 43] (by decide))
  have Z3096 := (m.upC 59 1 [63, 51, 27] (by decide))
  have Z3097 := (m.upC 59 1 [63, 43, 27] (by decide))
  have Z3098 := (m.upC 59 1 [51, 43, 27] (by decide))
  have Z3102 := (m.lowC 59 1 [58, 57, 51, 43, 27] (by decide))
  have Z3158 := (m.sepC 61 (by decide))
  have Z3175 := (m.upC 61 0 [57, 53, 45] (by decide))
  have Z3176 := (m.upC 61 0 [57, 53, 29] (by decide))
  have Z3178 := (m.upC 61 0 [53, 45, 29] (by decide))
  have Z3179 := (m.lowC 61 0 [60, 63, 57, 53, 45] (by decide))
  have Z3180 := (m.lowC 61 0 [60, 63, 57, 53, 29] (by decide))
  have Z3181 := (m.lowC 61 0 [60, 63, 57, 45, 29] (by decide))
  have Z3182 := (m.lowC 61 0 [60, 63, 53, 45, 29] (by decide))
  have Z3184 := (m.lowC 61 0 [63, 57, 53, 45, 29] (by decide))
  have Z3198 := (m.upC 61 1 [63, 53, 45] (by decide))
  have Z3200 := (m.upC 61 1 [63, 45, 29] (by decide))
  have Z3209 := (m.lowC 61 1 [60, 57, 53, 45, 29] (by decide))
  have Z3211 := (m.sepC 62 (by decide))
  have Z3231 := (m.upC 62 0 [54, 46, 30] (by decide))
  have Z3232 := (m.lowC 62 0 [63, 60, 58, 54, 46] (by decide))
  have Z3233 := (m.lowC 62 0 [63, 60, 58, 54, 30] (by decide))
  have Z3234 := (m.lowC 62 0 [63, 60, 58, 46, 30] (by decide))
  have Z3235 := (m.lowC 62 0 [63, 60, 54, 46, 30] (by decide))
  have Z3236 := (m.lowC 62 0 [63, 58, 54, 46, 30] (by decide))
  have Z3237 := (m.lowC 62 0 [60, 58, 54, 46, 30] (by decide))
  have Z3264 := (m.sepC 63 (by decide))
  have Z3301 := (m.upC 63 1 [61, 59, 55] (by decide))
  have Z3302 := (m.upC 63 1 [61, 59, 47] (by decide))
  have Z3303 := (m.upC 63 1 [61, 59, 31] (by decide))
  have Z3307 := (m.upC 63 1 [59, 55, 47] (by decide))
  have Z3308 := (m.upC 63 1 [59, 55, 31] (by decide))
  have Z3309 := (m.upC 63 1 [59, 47, 31] (by decide))
  have Z3314 := (m.lowC 63 1 [62, 61, 55, 47, 31] (by decide))
  have Z3317 := (m.bitC 0 0 (by decide))
  have Z3318 := (m.conC 0 (by decide))
  have Z3319 := (m.bitC 0 1 (by decide))
  have Z3320 := (m.conC 1 (by decide))
  have Z3321 := (m.bitC 0 2 (by decide))
  have Z3323 := (m.bitC 0 3 (by decide))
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
  have Z3376 := (m.bitC 5 3 (by decide))
  have Z3378 := (m.bitC 5 4 (by decide))
  have Z3380 := (m.bitC 5 5 (by decide))
  have Z3382 := (m.bitC 6 0 (by decide))
  have Z3384 := (m.bitC 6 1 (by decide))
  have Z3385 := (m.bitC 6 2 (by decide))
  have Z3386 := (m.bitC 6 3 (by decide))
  have Z3388 := (m.bitC 6 4 (by decide))
  have Z3390 := (m.bitC 6 5 (by decide))
  have Z3405 := (m.bitC 8 2 (by decide))
  have Z3413 := (m.bitC 9 1 (by decide))
  have Z3415 := (m.bitC 9 2 (by decide))
  have Z3417 := (m.bitC 9 3 (by decide))
  have Z3424 := (m.bitC 10 1 (by decide))
  have Z3425 := (m.bitC 10 2 (by decide))
  have Z3427 := (m.bitC 10 3 (by decide))
  have Z3432 := (m.bitC 11 0 (by decide))
  have Z3434 := (m.bitC 11 2 (by decide))
  have Z3437 := (m.bitC 11 4 (by decide))
  have Z3439 := (m.bitC 11 5 (by decide))
  have Z3441 := (m.bitC 12 0 (by decide))
  have Z3443 := (m.bitC 12 1 (by decide))
  have Z3445 := (m.bitC 12 2 (by decide))
  have Z3446 := (m.bitC 12 3 (by decide))
  have Z3458 := (m.bitC 13 5 (by decide))
  have Z3469 := (m.bitC 15 0 (by decide))
  have Z3470 := (m.bitC 15 1 (by decide))
  have Z3472 := (m.bitC 15 3 (by decide))
  have Z3488 := (m.bitC 17 0 (by decide))
  have Z3489 := (m.bitC 17 1 (by decide))
  have Z3491 := (m.bitC 17 2 (by decide))
  have Z3495 := (m.bitC 17 4 (by decide))
  have Z3498 := (m.bitC 18 0 (by decide))
  have Z3500 := (m.bitC 18 1 (by decide))
  have Z3501 := (m.bitC 18 2 (by decide))
  have Z3505 := (m.bitC 18 4 (by decide))
  have Z3510 := (m.bitC 19 2 (by decide))
  have Z3512 := (m.bitC 19 3 (by decide))
  have Z3514 := (m.bitC 19 4 (by decide))
  have Z3517 := (m.bitC 20 0 (by decide))
  have Z3519 := (m.bitC 20 1 (by decide))
  have Z3522 := (m.bitC 20 3 (by decide))
  have Z3524 := (m.bitC 20 4 (by decide))
  have Z3545 := (m.bitC 23 0 (by decide))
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
  have Z3602 := (m.bitC 29 3 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3614 := (m.bitC 31 0 (by decide))
  have Z3615 := (m.bitC 31 1 (by decide))
  have Z3616 := (m.bitC 31 2 (by decide))
  have Z3618 := (m.bitC 31 4 (by decide))
  have Z3619 := (m.bitC 31 5 (by decide))
  have Z3620 := (m.conC 11 (by decide))
  have Z3632 := (m.bitC 33 0 (by decide))
  have Z3633 := (m.bitC 33 1 (by decide))
  have Z3635 := (m.bitC 33 2 (by decide))
  have Z3641 := (m.bitC 33 5 (by decide))
  have Z3642 := (m.bitC 34 0 (by decide))
  have Z3645 := (m.bitC 34 2 (by decide))
  have Z3651 := (m.bitC 34 5 (by decide))
  have Z3654 := (m.bitC 35 2 (by decide))
  have Z3656 := (m.bitC 35 3 (by decide))
  have Z3658 := (m.bitC 35 4 (by decide))
  have Z3661 := (m.bitC 36 0 (by decide))
  have Z3663 := (m.bitC 36 1 (by decide))
  have Z3666 := (m.bitC 36 3 (by decide))
  have Z3689 := (m.bitC 39 0 (by decide))
  have Z3690 := (m.bitC 39 1 (by decide))
  have Z3696 := (m.bitC 39 5 (by decide))
  have Z3707 := (m.bitC 41 0 (by decide))
  have Z3708 := (m.bitC 41 1 (by decide))
  have Z3710 := (m.bitC 41 2 (by decide))
  have Z3713 := (m.bitC 41 4 (by decide))
  have Z3716 := (m.bitC 42 0 (by decide))
  have Z3718 := (m.bitC 42 1 (by decide))
  have Z3719 := (m.bitC 42 2 (by decide))
  have Z3721 := (m.bitC 42 3 (by decide))
  have Z3722 := (m.bitC 42 4 (by decide))
  have Z3724 := (m.bitC 42 5 (by decide))
  have Z3725 := (m.bitC 43 0 (by decide))
  have Z3729 := (m.bitC 43 3 (by decide))
  have Z3733 := (m.bitC 44 0 (by decide))
  have Z3735 := (m.bitC 44 1 (by decide))
  have Z3737 := (m.bitC 44 2 (by decide))
  have Z3739 := (m.bitC 44 4 (by decide))
  have Z3746 := (m.bitC 45 3 (by decide))
  have Z3749 := (m.bitC 45 5 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3758 := (m.bitC 47 0 (by decide))
  have Z3759 := (m.bitC 47 1 (by decide))
  have Z3760 := (m.bitC 47 2 (by decide))
  have Z3762 := (m.bitC 47 4 (by decide))
  have Z3763 := (m.conC 10 (by decide))
  have Z3764 := (m.bitC 47 5 (by decide))
  have Z3767 := (m.bitC 48 1 (by decide))
  have Z3784 := (m.bitC 50 0 (by decide))
  have Z3786 := (m.bitC 50 1 (by decide))
  have Z3787 := (m.bitC 50 2 (by decide))
  have Z3789 := (m.bitC 50 3 (by decide))
  have Z3792 := (m.bitC 50 5 (by decide))
  have Z3803 := (m.bitC 52 1 (by decide))
  have Z3806 := (m.bitC 52 3 (by decide))
  have Z3811 := (m.bitC 53 1 (by decide))
  have Z3816 := (m.bitC 53 4 (by decide))
  have Z3817 := (m.bitC 53 5 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3824 := (m.bitC 54 4 (by decide))
  have Z3826 := (m.bitC 55 0 (by decide))
  have Z3827 := (m.bitC 55 1 (by decide))
  have Z3828 := (m.bitC 55 2 (by decide))
  have Z3829 := (m.bitC 55 3 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3831 := (m.bitC 55 4 (by decide))
  have Z3833 := (m.bitC 56 0 (by decide))
  have Z3835 := (m.bitC 56 1 (by decide))
  have Z3837 := (m.bitC 56 2 (by decide))
  have Z3840 := (m.bitC 56 4 (by decide))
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
  have Z3884 := (m.bitC 62 3 (by decide))
  have Z3885 := (m.bitC 62 4 (by decide))
  have Z3886 := (m.bitC 62 5 (by decide))
  have Z3893 := (m.unitC 4 0 (by decide))
  have Z3894 := (m.unitC 4 1 (by decide))
  have Z3925 := (m.pairC 1 0 49 0 (by decide))
  have Z3926 := (m.pairC 1 1 49 0 (by decide))
  have Z3965 := (m.pairC 2 0 49 0 (by decide))
  have Z3966 := (m.pairC 2 1 49 0 (by decide))
  have Z4001 := (m.pairC 7 0 49 0 (by decide))
  have Z4002 := (m.pairC 7 1 49 0 (by decide))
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
  have Z4043 := (m.pairC 19 0 52 0 (by decide))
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
  have Z4058 := (m.pairC 25 0 52 0 (by decide))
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
  have Z4072 := (m.pairC 26 0 52 0 (by decide))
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
  have Z4085 := (m.pairC 28 0 52 0 (by decide))
  have Z4086 := (m.pairC 28 0 55 0 (by decide))
  have Z4088 := (m.pairC 28 0 61 0 (by decide))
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
  have Z4102 := (m.pairC 35 0 41 0 (by decide))
  have Z4103 := (m.pairC 35 0 42 0 (by decide))
  have Z4104 := (m.pairC 35 0 44 0 (by decide))
  have Z4105 := (m.pairC 35 0 47 0 (by decide))
  have Z4106 := (m.pairC 35 0 49 0 (by decide))
  have Z4107 := (m.pairC 35 0 50 0 (by decide))
  have Z4108 := (m.pairC 35 0 52 0 (by decide))
  have Z4109 := (m.pairC 35 0 55 0 (by decide))
  have Z4111 := (m.pairC 35 0 61 0 (by decide))
  have Z4113 := (m.pairC 41 0 42 0 (by decide))
  have Z4114 := (m.pairC 41 0 44 0 (by decide))
  have Z4115 := (m.pairC 41 0 47 0 (by decide))
  have Z4116 := (m.pairC 41 0 49 0 (by decide))
  have Z4117 := (m.pairC 41 0 50 0 (by decide))
  have Z4118 := (m.pairC 41 0 52 0 (by decide))
  have Z4119 := (m.pairC 41 0 55 0 (by decide))
  have Z4121 := (m.pairC 41 0 61 0 (by decide))
  have Z4123 := (m.pairC 42 0 44 0 (by decide))
  have Z4124 := (m.pairC 42 0 47 0 (by decide))
  have Z4125 := (m.pairC 42 0 49 0 (by decide))
  have Z4126 := (m.pairC 42 0 50 0 (by decide))
  have Z4127 := (m.pairC 42 0 52 0 (by decide))
  have Z4128 := (m.pairC 42 0 55 0 (by decide))
  have Z4130 := (m.pairC 42 0 61 0 (by decide))
  have Z4132 := (m.pairC 44 0 47 0 (by decide))
  have Z4133 := (m.pairC 44 0 49 0 (by decide))
  have Z4134 := (m.pairC 44 0 50 0 (by decide))
  have Z4135 := (m.pairC 44 0 52 0 (by decide))
  have Z4136 := (m.pairC 44 0 55 0 (by decide))
  have Z4138 := (m.pairC 44 0 61 0 (by decide))
  have Z4140 := (m.pairC 47 0 49 0 (by decide))
  have Z4141 := (m.pairC 47 0 50 0 (by decide))
  have Z4142 := (m.pairC 47 0 52 0 (by decide))
  have Z4143 := (m.pairC 47 0 55 0 (by decide))
  have Z4145 := (m.pairC 47 0 61 0 (by decide))
  have Z4147 := (m.pairC 49 0 50 0 (by decide))
  have Z4148 := (m.pairC 49 0 52 0 (by decide))
  have Z4149 := (m.pairC 49 0 55 0 (by decide))
  have Z4150 := (m.pairC 49 0 59 0 (by decide))
  have Z4151 := (m.pairC 49 0 61 0 (by decide))
  have Z4153 := (m.pairC 50 0 52 0 (by decide))
  have Z4154 := (m.pairC 50 0 55 0 (by decide))
  have Z4156 := (m.pairC 50 0 61 0 (by decide))
  have Z4158 := (m.pairC 52 0 55 0 (by decide))
  have Z4160 := (m.pairC 52 0 61 0 (by decide))
  have Z4163 := (m.pairC 55 0 61 0 (by decide))
  intro h50 h59 h60 h61 h63 h89 h105 h114 h122 h123 h125 h128
  have u50 := negOk (f:=f) (i:=50) (fun eq => h50 ((cell (p:=z) (x:=49) (s:=0) (by decide) (by decide)).mp eq))
  have u59 := negOk (f:=f) (i:=59) (fun eq => h59 ((cell (p:=z) (x:=58) (s:=0) (by decide) (by decide)).mp eq))
  have u60 := negOk (f:=f) (i:=60) (fun eq => h60 ((cell (p:=z) (x:=59) (s:=0) (by decide) (by decide)).mp eq))
  have u61 := negOk (f:=f) (i:=61) (fun eq => h61 ((cell (p:=z) (x:=60) (s:=0) (by decide) (by decide)).mp eq))
  have u63 := posOk (f:=f) (i:=63) ((cell (p:=z) (x:=62) (s:=0) (by decide) (by decide)).mpr h63)
  have u89 := posOk (f:=f) (i:=89) ((cell (p:=z) (x:=24) (s:=1) (by decide) (by decide)).mpr h89)
  have u105 := negOk (f:=f) (i:=105) (fun eq => h105 ((cell (p:=z) (x:=40) (s:=1) (by decide) (by decide)).mp eq))
  have u114 := negOk (f:=f) (i:=114) (fun eq => h114 ((cell (p:=z) (x:=49) (s:=1) (by decide) (by decide)).mp eq))
  have u122 := negOk (f:=f) (i:=122) (fun eq => h122 ((cell (p:=z) (x:=57) (s:=1) (by decide) (by decide)).mp eq))
  have u123 := negOk (f:=f) (i:=123) (fun eq => h123 ((cell (p:=z) (x:=58) (s:=1) (by decide) (by decide)).mp eq))
  have u125 := negOk (f:=f) (i:=125) (fun eq => h125 ((cell (p:=z) (x:=60) (s:=1) (by decide) (by decide)).mp eq))
  have u128 := posOk (f:=f) (i:=128) ((cell (p:=z) (x:=63) (s:=1) (by decide) (by decide)).mpr h128)
  have u1 := Z1
  have u65 := Z2
  have u6 := Z247
  have u70 := Z248
  have u7 := Z281
  have u71 := Z282
  have u25 := (R u89 Z1216 89)
  have u57 := Z2912
  have u121 := Z2913
  have u113 := (R u121 (R u89 Z2943 89) 121)
  have u127 := (R u63 Z3211 63)
  have u64 := (R u128 Z3264 128)
  have u5 := Z3893
  have u69 := Z3894
  have u2 := (R (R Z3925 u50 50) u114 114)
  have u66 := (R (R Z3926 u50 50) u114 114)
  have u3 := (R (R Z3965 u50 50) u114 114)
  have u67 := (R (R Z3966 u50 50) u114 114)
  have u8 := (R (R Z4001 u50 50) u114 114)
  have u72 := (R (R Z4002 u50 50) u114 114)
  have u124 := (R (R (R Z4150 u50 50) u60 60) u114 114)
  have good : Claims4 f s1835598 := ⟨⟨⟨⟨⟨⟨(R u1 Z15 1),Z3729,(R u1 Z15 1),(R u1 Z15 1)⟩,Z1057,Z1829,Z2595⟩,⟨⟨Z480,Z4024,Z480,Z480⟩,(R u121 (R u89 Z1261 89) 121),(R u71 Z2004 71),(R Z2804 u114 114)⟩,⟨⟨(R u70 Z670 70),Z4098,(R u70 Z670 70),(R u70 Z670 70)⟩,(R u89 Z1471 89),Z2232,(R (R Z3209 u122 122) u125 125)⟩,⟨(R (R Z895 u66 66) u114 114),(R Z1609 u64 64),Z2362,Z3498⟩⟩,⟨⟨⟨(R (R u6 (R (R Z264 u2 2) u5 5) 6) u8 8),Z3786,(R (R u6 (R (R Z264 u2 2) u5 5) 6) u8 8),(R (R u6 (R (R Z264 u2 2) u5 5) 6) u8 8)⟩,(R u70 Z1102 70),(R Z1875 u5 5),Z2647⟩,⟨⟨(R Z524 u67 67),Z4042,(R Z524 u67 67),(R Z524 u67 67)⟩,(R (R Z1344 u25 25) u59 59),(R Z2062 u72 72),Z2836⟩,⟨⟨(R u71 Z717 71),Z4118,(R u71 Z717 71),(R u71 Z717 71)⟩,Z1497,(R u124 Z2261 124),Z3318⟩,⟨Z937,(R u65 Z1670 65),Z2387,Z3569⟩⟩,⟨⟨⟨(R u1 Z379 1),Z3831,(R u1 Z379 1),(R u1 Z379 1)⟩,(R u71 Z1150 71),(R u6 Z1921 6),Z2707⟩,⟨⟨Z576,Z4061,Z576,Z576⟩,Z1383,Z2141,(R Z2884 u64 64)⟩,⟨⟨Z755,(R (R Z4140 u50 50) u114 114),Z755,Z755⟩,Z1528,Z2304,Z3376⟩,⟨Z978,Z1746,Z2421,Z3615⟩⟩,⟨⟨⟨Z440,Z3880,Z440,Z440⟩,Z1191,(R u7 Z1965 7),Z2755⟩,⟨⟨(R Z631 u69 69),Z4080,(R Z631 u69 69),(R Z631 u69 69)⟩,(R u124 Z1417 124),(R Z2195 u59 59),(R u128 (R u124 Z3095 124) 128)⟩,⟨(R u1 Z811 1),(R u63 Z1553 63),Z2339,Z3432⟩,⟨Z1004,Z1783,(R Z2461 u64 64),Z3663⟩⟩⟩,⟨⟨⟨⟨(R u65 Z32 65),Z3739,(R u65 Z32 65),(R u65 Z32 65)⟩,(R u6 Z1073 6),Z1839,(R Z2616 u59 59)⟩,⟨⟨Z493,Z4028,Z493,Z493⟩,(R Z1291 u25 25),Z2019,(R u63 Z2808 63)⟩,⟨⟨(R u70 Z679 70),Z4104,(R u70 Z679 70),(R u70 Z679 70)⟩,Z1483,Z2241,(R (R u63 (R (R Z3234 u59 59) u61 61) 63) u64 64)⟩,⟨Z903,(R Z1613 u64 64),Z2367,Z3510⟩⟩,⟨⟨⟨(R (R u70 (R (R Z280 u66 66) u69 69) 70) u72 72),Z3803,(R (R u70 (R (R Z280 u66 66) u69 69) 70) u72 72),(R (R u70 (R (R Z280 u66 66) u69 69) 70) u72 72)⟩,(R u7 Z1116 7),Z1886,Z2666⟩,⟨⟨Z552,Z4048,Z552,Z552⟩,(R (R Z1348 u25 25) u59 59),(R u57 Z2072 57),Z2845⟩,⟨⟨(R u71 Z726 71),Z4124,(R u71 Z726 71),(R u71 Z726 71)⟩,Z1508,(R u124 Z2265 124),Z3323⟩,⟨(R Z950 u67 67),Z1693,(R u63 Z2392 63),Z3575⟩⟩,⟨⟨⟨(R u65 Z399 65),Z3840,(R u65 Z399 65),(R u65 Z399 65)⟩,(R u71 Z1156 71),(R u70 Z1935 70),(R Z2722 u61 61)⟩,⟨⟨Z580,Z4066,Z580,Z580⟩,Z1392,Z2156,(R u128 Z2893 128)⟩,⟨⟨Z768,Z4145,Z768,Z768⟩,Z1533,(R (R Z2323 u105 105) u125 125),Z3384⟩,⟨Z982,Z1754,(R Z2433 u127 127),Z3620⟩⟩,⟨⟨⟨Z451,Z3884,Z451,Z451⟩,Z1204,(R u7 Z1974 7),Z2762⟩,⟨⟨(R u6 Z641 6),Z4084,(R u6 Z641 6),(R u6 Z641 6)⟩,Z1422,Z2205,(R u124 (R (R Z3102 u122 122) u123 123) 124)⟩,⟨(R u89 (R u65 Z832 65) 89),Z1566,Z2343,Z3441⟩,⟨Z1019,(R Z1794 u67 67),(R u128 Z2471 128),Z3696⟩⟩⟩,⟨⟨⟨⟨(R (R (R Z163 u2 2) u3 3) u8 8),Z3758,(R (R (R Z163 u2 2) u3 3) u8 8),(R (R (R Z163 u2 2) u3 3) u8 8)⟩,(R u70 Z1086 70),Z1849,Z2626⟩,⟨⟨Z506,Z4034,Z506,Z506⟩,(R u89 Z1298 89),Z2028,(R u63 Z2817 63)⟩,⟨⟨(R u7 Z694 7),Z4108,(R u7 Z694 7),(R u7 Z694 7)⟩,Z1487,(R u124 Z2252 124),(R u128 (R u124 Z3301 124) 128)⟩,⟨Z916,Z1634,Z2376,Z3519⟩⟩,⟨⟨⟨(R (R u7 (R (R Z298 u3 3) u5 5) 7) u8 8),Z3817,(R (R u7 (R (R Z298 u3 3) u5 5) 7) u8 8),(R (R u7 (R (R Z298 u3 3) u5 5) 7) u8 8)⟩,(R u7 Z1127 7),Z1895,(R u124 Z2682 124)⟩,⟨⟨Z556,Z4052,Z556,Z556⟩,(R u89 Z1362 89),(R u57 Z2080 57),(R Z2857 u127 127)⟩,⟨⟨(R u71 Z732 71),Z4128,(R u71 Z732 71),(R u71 Z732 71)⟩,Z1513,Z2271,Z3335⟩,⟨Z962,(R (R Z1716 u2 2) u50 50),(R u63 Z2399 63),Z3589⟩⟩,⟨⟨⟨(R u89 (R u65 Z411 65) 89),Z3868,(R u89 (R u65 Z411 65) 89),(R u89 (R u65 Z411 65) 89)⟩,Z1170,(R u70 Z1944 70),Z2736⟩,⟨⟨(R Z602 u5 5),(R (R Z4070 u50 50) u114 114),(R Z602 u5 5),(R Z602 u5 5)⟩,Z1409,(R (R Z2166 u105 105) u122 122),Z2908⟩,⟨⟨(R Z789 u72 72),(R (R Z4151 u50 50) u114 114),(R Z789 u72 72),(R Z789 u72 72)⟩,Z1540,(R (R Z2328 u105 105) u125 125),Z3390⟩,⟨Z994,(R Z1768 u3 3),Z2440,Z3641⟩⟩,⟨⟨⟨Z460,Z4016,Z460,Z460⟩,(R u121 (R u89 Z1246 89) 121),(R u71 Z1991 71),(R Z2778 u50 50)⟩,⟨⟨(R u6 Z648 6),Z4090,(R u6 Z648 6),(R u6 Z648 6)⟩,(R (R Z1453 u25 25) u61 61),(R (R Z2220 u105 105) u123 123),Z3178⟩,⟨Z856,(R Z1583 u127 127),Z2351,Z3458⟩,⟨Z1035,Z1799,Z2483,Z3713⟩⟩⟩,⟨⟨⟨⟨(R (R (R Z190 u66 66) u67 67) u72 72),Z3763,(R (R (R Z190 u66 66) u67 67) u72 72),(R (R (R Z190 u66 66) u67 67) u72 72)⟩,(R u70 Z1095 70),Z1858,(R (R Z2642 u113 113) u123 123)⟩,⟨⟨Z516,Z4038,Z516,Z516⟩,(R Z1321 u122 122),Z2043,(R u63 Z2824 63)⟩,⟨⟨(R u7 Z701 7),Z4114,(R u7 Z701 7),(R u7 Z701 7)⟩,Z1492,(R u124 Z2257 124),(R u128 (R u124 Z3308 124) 128)⟩,⟨Z929,(R u1 Z1653 1),Z2382,Z3563⟩⟩,⟨⟨⟨(R (R u71 (R (R Z314 u67 67) u69 69) 71) u72 72),Z3827,(R (R u71 (R (R Z314 u67 67) u69 69) 71) u72 72),(R (R u71 (R (R Z314 u67 67) u69 69) 71) u72 72)⟩,(R u71 Z1142 71),(R u6 Z1909 6),(R u124 Z2693 124)⟩,⟨⟨Z566,(R (R Z4056 u50 50) u114 114),Z566,Z566⟩,Z1377,Z2124,Z2878⟩,⟨⟨Z746,Z4134,Z746,Z746⟩,Z1519,(R Z2299 u61 61),Z3353⟩,⟨Z974,(R (R Z1742 u66 66) u114 114),Z2412,Z3596⟩⟩,⟨⟨⟨Z431,Z3876,Z431,Z431⟩,Z1178,(R u70 Z1951 70),(R Z2750 u125 125)⟩,⟨⟨Z622,Z4075,Z622,Z622⟩,Z1413,Z2185,(R (R (R u57 (R Z2929 u25 25) 57) u59 59) u61 61)⟩,⟨⟨(R u1 Z798 1),Z4158,(R u1 Z798 1),(R u1 Z798 1)⟩,(R u63 Z1547 63),Z2332,Z3417⟩,⟨Z1000,Z1775,(R Z2456 u64 64),Z3654⟩⟩,⟨⟨⟨(R Z469 u66 66),Z4020,(R Z469 u66 66),(R Z469 u66 66)⟩,(R u121 (R u89 Z1255 89) 121),(R u71 Z1999 71),Z2788⟩,⟨⟨(R u70 Z661 70),Z4094,(R u70 Z661 70),(R u70 Z661 70)⟩,Z1462,Z2225,(R (R Z3182 u61 61) u64 64)⟩,⟨Z873,Z1587,Z2358,Z3488⟩,⟨Z1048,Z1824,(R u57 Z2505 57),Z3721⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z16 1),Z3733,(R u1 Z16 1),(R u1 Z16 1)⟩,(R u6 Z1063 6),Z1834,Z2598⟩,⟨⟨Z481,(R (R Z4025 u50 50) u114 114),Z481,Z481⟩,(R u89 Z1263 89),Z2005,(R Z2805 u114 114)⟩,⟨⟨(R u70 Z674 70),Z4100,(R u70 Z674 70),(R u70 Z674 70)⟩,(R Z1478 u125 125),Z2234,(R u63 Z3231 63)⟩,⟨(R (R Z896 u66 66) u114 114),(R Z1610 u64 64),Z2363,Z3500⟩⟩,⟨⟨⟨(R u70 Z277 70),Z3787,(R u70 Z277 70),(R u70 Z277 70)⟩,(R u70 Z1103 70),(R Z1876 u5 5),Z2653⟩,⟨⟨(R Z526 u67 67),Z4043,(R Z526 u67 67),(R Z526 u67 67)⟩,(R (R Z1345 u25 25) u59 59),(R Z2063 u72 72),Z2838⟩,⟨⟨(R u71 Z720 71),Z4119,(R u71 Z720 71),(R u71 Z720 71)⟩,Z1499,Z2262,Z3319⟩,⟨Z942,(R u65 Z1673 65),(R u63 Z2388 63),Z3570⟩⟩,⟨⟨⟨(R u1 Z386 1),Z3833,(R u1 Z386 1),(R u1 Z386 1)⟩,(R u71 Z1152 71),(R u6 Z1923 6),Z2712⟩,⟨⟨Z577,Z4063,Z577,Z577⟩,Z1386,Z2142,(R Z2885 u64 64)⟩,⟨⟨Z758,Z4141,Z758,Z758⟩,Z1529,Z2306,Z3378⟩,⟨Z979,Z1748,(R Z2429 u127 127),Z3616⟩⟩,⟨⟨⟨(R Z442 u2 2),Z3881,(R Z442 u2 2),(R Z442 u2 2)⟩,Z1194,(R u7 Z1967 7),Z2756⟩,⟨⟨Z633,Z4081,Z633,Z633⟩,(R u124 Z1419 124),(R Z2196 u59 59),(R u128 (R u124 Z3096 124) 128)⟩,⟨(R u65 Z824 65),Z1562,Z2340,Z3434⟩,⟨Z1006,Z1784,(R u128 Z2464 128),Z3666⟩⟩⟩,⟨⟨⟨⟨(R u65 Z33 65),Z3746,(R u65 Z33 65),(R u65 Z33 65)⟩,(R u6 Z1074 6),Z1841,(R Z2618 u59 59)⟩,⟨⟨(R Z495 u3 3),Z4030,(R Z495 u3 3),(R Z495 u3 3)⟩,(R Z1292 u25 25),Z2022,(R u63 Z2811 63)⟩,⟨⟨Z682,Z4105,Z682,Z682⟩,Z1484,(R Z2247 u60 60),(R (R u63 (R Z3235 u61 61) 63) u64 64)⟩,⟨Z905,(R u128 Z1622 128),Z2368,Z3512⟩⟩,⟨⟨⟨(R u7 Z295 7),Z3806,(R u7 Z295 7),(R u7 Z295 7)⟩,(R u7 Z1120 7),Z1889,(R u124 Z2678 124)⟩,⟨⟨Z553,Z4049,Z553,Z553⟩,(R u89 Z1351 89),(R u57 Z2074 57),(R Z2853 u127 127)⟩,⟨⟨(R u71 Z727 71),(R (R Z4125 u50 50) u114 114),(R u71 Z727 71),(R u71 Z727 71)⟩,Z1509,(R u124 Z2266 124),Z3327⟩,⟨Z951,Z1694,(R u63 Z2394 63),Z3577⟩⟩,⟨⟨⟨(R u89 (R u65 Z402 65) 89),Z3854,(R u89 (R u65 Z402 65) 89),(R u89 (R u65 Z402 65) 89)⟩,Z1158,(R u70 Z1938 70),(R Z2726 u61 61)⟩,⟨⟨Z590,Z4067,Z590,Z590⟩,(R u124 Z1405 124),Z2158,(R u128 Z2894 128)⟩,⟨⟨Z771,(R (R Z4147 u50 50) u114 114),Z771,Z771⟩,Z1534,(R (R Z2325 u105 105) u125 125),Z3385⟩,⟨Z985,Z1757,Z2435,Z3632⟩⟩,⟨⟨⟨Z454,Z3885,Z454,Z454⟩,Z1207,(R u7 Z1977 7),Z2767⟩,⟨⟨(R u6 Z642 6),Z4085,(R u6 Z642 6),(R u6 Z642 6)⟩,Z1428,Z2214,Z3158⟩,⟨(R u89 (R u65 Z835 65) 89),Z1571,Z2345,Z3443⟩,⟨Z1022,(R Z1795 u67 67),(R u128 Z2473 128),Z3707⟩⟩⟩,⟨⟨⟨⟨Z187,Z3759,Z187,Z187⟩,(R u70 Z1089 70),Z1850,Z2630⟩,⟨⟨Z507,Z4035,Z507,Z507⟩,(R u89 Z1301 89),(R Z2033 u8 8),(R u63 Z2820 63)⟩,⟨⟨(R u7 Z695 7),Z4109,(R u7 Z695 7),(R u7 Z695 7)⟩,Z1488,Z2253,(R u128 (R u124 Z3302 124) 128)⟩,⟨(R Z921 u3 3),Z1640,Z2378,Z3522⟩⟩,⟨⟨⟨(R u71 Z311 71),Z3823,(R u71 Z311 71),(R u71 Z311 71)⟩,(R u7 Z1129 7),(R Z1900 u69 69),Z2683⟩,⟨⟨Z561,Z4053,Z561,Z561⟩,(R Z1373 u123 123),(R u57 Z2081 57),Z2859⟩,⟨⟨Z735,Z4130,Z735,Z735⟩,Z1516,Z2276,Z3337⟩,⟨Z965,Z1721,(R u63 Z2401 63),Z3591⟩⟩,⟨⟨⟨Z421,Z3873,Z421,Z421⟩,Z1172,(R u70 Z1946 70),Z2742⟩,⟨⟨Z609,Z4071,Z609,Z609⟩,(R u124 Z1410 124),(R (R Z2167 u105 105) u122 122),(R u57 Z2916 57)⟩,⟨⟨(R Z790 u72 72),Z4153,(R Z790 u72 72),(R Z790 u72 72)⟩,(R u63 Z1541 63),Z2329,Z3405⟩,⟨Z996,(R Z1769 u3 3),Z2446,Z3642⟩⟩,⟨⟨⟨Z463,Z4017,Z463,Z463⟩,(R u121 (R u89 Z1249 89) 121),(R u71 Z1993 71),Z2782⟩,⟨⟨(R u6 Z650 6),Z4091,(R u6 Z650 6),(R u6 Z650 6)⟩,(R u89 Z1455 89),(R (R Z2222 u105 105) u123 123),(R (R Z3179 u61 61) u64 64)⟩,⟨(R (R Z868 u2 2) u50 50),(R Z1584 u127 127),Z2353,Z3469⟩,⟨Z1037,Z1800,(R u57 Z2499 57),Z3716⟩⟩⟩,⟨⟨⟨⟨(R u6 Z261 6),Z3764,(R u6 Z261 6),(R u6 Z261 6)⟩,(R u70 Z1097 70),Z1860,(R (R Z2644 u113 113) u123 123)⟩,⟨⟨Z519,Z4039,Z519,Z519⟩,Z1322,Z2049,Z2829⟩,⟨⟨(R u7 Z703 7),Z4115,(R u7 Z703 7),(R u7 Z703 7)⟩,Z1493,Z2258,(R u128 (R u124 Z3309 124) 128)⟩,⟨Z931,(R u1 Z1655 1),Z2383,Z3564⟩⟩,⟨⟨⟨(R u1 Z370 1),Z3828,(R u1 Z370 1),(R u1 Z370 1)⟩,(R u71 Z1144 71),(R u6 Z1912 6),(R Z2696 u114 114)⟩,⟨⟨Z569,Z4057,Z569,Z569⟩,Z1378,Z2138,(R Z2880 u64 64)⟩,⟨⟨Z749,Z4135,Z749,Z749⟩,Z1523,(R Z2300 u61 61),Z3372⟩,⟨Z975,(R (R Z1743 u66 66) u114 114),Z2413,Z3602⟩⟩,⟨⟨⟨Z433,Z3877,Z433,Z433⟩,Z1181,Z1952,(R (R Z2751 u113 113) u125 125)⟩,⟨⟨Z625,Z4077,Z625,Z625⟩,(R u124 Z1414 124),(R Z2191 u59 59),(R u57 Z2952 57)⟩,⟨⟨(R u1 Z802 1),Z4160,(R u1 Z802 1),(R u1 Z802 1)⟩,(R u63 Z1549 63),Z2333,Z3424⟩,⟨Z1001,Z1777,(R Z2458 u64 64),Z3656⟩⟩,⟨⟨⟨(R Z471 u66 66),Z4021,(R Z471 u66 66),(R Z471 u66 66)⟩,(R u121 (R u89 Z1257 89) 121),(R u71 Z2000 71),(R Z2800 u114 114)⟩,⟨⟨(R u70 Z664 70),(R (R Z4095 u50 50) u114 114),(R u70 Z664 70),(R u70 Z664 70)⟩,(R u89 Z1465 89),Z2227,(R Z3184 u64 64)⟩,⟨Z876,Z1595,Z2359,Z3489⟩,⟨(R Z1051 u69 69),Z1825,(R u57 Z2506 57),Z3722⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R (R (R (R u1 Z18 1) u2 2) u3 3) u5 5),Z3735,(R (R (R (R u1 Z18 1) u2 2) u3 3) u5 5),(R (R (R (R u1 Z18 1) u2 2) u3 3) u5 5)⟩,(R u6 Z1067 6),Z1835,Z2607⟩,⟨⟨Z484,Z4026,Z484,Z484⟩,Z1269,Z2011,Z2806⟩,⟨⟨(R u70 Z676 70),Z4102,(R u70 Z676 70),(R u70 Z676 70)⟩,Z1481,Z2236,(R (R u63 (R (R Z3232 u59 59) u61 61) 63) u64 64)⟩,⟨Z898,(R Z1611 u64 64),Z2365,Z3501⟩⟩,⟨⟨⟨(R u70 Z278 70),Z3789,(R u70 Z278 70),(R u70 Z278 70)⟩,Z1105,Z1883,Z2654⟩,⟨⟨Z527,Z4044,Z527,Z527⟩,(R (R Z1346 u25 25) u59 59),(R u57 Z2067 57),Z2839⟩,⟨⟨(R u71 Z721 71),Z4121,(R u71 Z721 71),(R u71 Z721 71)⟩,Z1500,(R u124 Z2263 124),Z3320⟩,⟨(R Z945 u67 67),(R u65 Z1679 65),Z2389,Z3572⟩⟩,⟨⟨⟨(R Z391 u25 25),Z3835,(R Z391 u25 25),(R Z391 u25 25)⟩,(R u71 Z1153 71),(R u6 Z1924 6),Z2713⟩,⟨⟨Z578,Z4064,Z578,Z578⟩,Z1387,Z2143,(R u128 Z2887 128)⟩,⟨⟨(R Z760 u8 8),Z4142,(R Z760 u8 8),(R Z760 u8 8)⟩,Z1530,Z2311,Z3380⟩,⟨Z980,Z1751,(R Z2431 u127 127),Z3618⟩⟩,⟨⟨⟨(R Z443 u2 2),Z3882,(R Z443 u2 2),(R Z443 u2 2)⟩,Z1200,(R u7 Z1968 7),Z2757⟩,⟨⟨(R u6 Z635 6),Z4082,(R u6 Z635 6),(R u6 Z635 6)⟩,(R u124 Z1420 124),Z2201,(R u128 (R u124 Z3097 124) 128)⟩,⟨(R u89 (R u65 Z826 65) 89),Z1563,Z2341,Z3437⟩,⟨Z1009,Z1786,(R u128 Z2467 128),Z3689⟩⟩⟩,⟨⟨⟨⟨(R (R (R (R u65 Z34 65) u66 66) u67 67) u69 69),Z3749,(R (R (R (R u65 Z34 65) u66 66) u67 67) u69 69),(R (R (R (R u65 Z34 65) u66 66) u67 67) u69 69)⟩,(R u6 Z1076 6),Z1846,(R Z2619 u59 59)⟩,⟨⟨(R Z496 u3 3),Z4032,(R Z496 u3 3),(R Z496 u3 3)⟩,(R Z1293 u25 25),Z2023,(R u63 Z2814 63)⟩,⟨⟨(R u7 Z688 7),(R (R Z4106 u50 50) u114 114),(R u7 Z688 7),(R u7 Z688 7)⟩,Z1485,Z2250,(R (R u63 (R Z3236 u59 59) 63) u64 64)⟩,⟨Z907,(R u128 Z1628 128),Z2372,Z3514⟩⟩,⟨⟨⟨(R u7 Z296 7),Z3811,(R u7 Z296 7),(R u7 Z296 7)⟩,(R u7 Z1122 7),Z1890,Z2680⟩,⟨⟨Z554,Z4050,Z554,Z554⟩,(R u89 Z1359 89),(R u57 Z2076 57),(R Z2854 u127 127)⟩,⟨⟨(R u71 Z729 71),Z4126,(R u71 Z729 71),(R u71 Z729 71)⟩,Z1510,(R u124 Z2268 124),Z3328⟩,⟨Z952,Z1695,(R u63 Z2396 63),Z3578⟩⟩,⟨⟨⟨(R u65 Z405 65),Z3861,(R u65 Z405 65),(R u65 Z405 65)⟩,Z1163,(R u70 Z1940 70),Z2729⟩,⟨⟨Z599,Z4068,Z599,Z599⟩,Z1406,Z2161,(R u128 Z2896 128)⟩,⟨⟨(R Z786 u72 72),(R (R Z4148 u50 50) u114 114),(R Z786 u72 72),(R Z786 u72 72)⟩,Z1535,(R Z2326 u125 125),Z3386⟩,⟨Z987,Z1760,Z2436,Z3633⟩⟩,⟨⟨⟨Z457,Z3886,Z457,Z457⟩,(R Z1213 u72 72),(R u7 Z1978 7),Z2768⟩,⟨⟨(R u6 Z644 6),Z4086,(R u6 Z644 6),(R u6 Z644 6)⟩,(R (R Z1450 u25 25) u61 61),(R (R Z2217 u105 105) u123 123),Z3175⟩,⟨Z845,Z1572,Z2346,Z3445⟩,⟨(R Z1027 u5 5),(R Z1797 u67 67),(R u128 Z2477 128),Z3708⟩⟩⟩,⟨⟨⟨⟨(R (R (R Z188 u66 66) u67 67) u72 72),Z3760,(R (R (R Z188 u66 66) u67 67) u72 72),(R (R (R Z188 u66 66) u67 67) u72 72)⟩,(R u70 Z1091 70),Z1851,Z2639⟩,⟨⟨Z510,Z4036,Z510,Z510⟩,(R u89 Z1303 89),(R Z2034 u8 8),(R u63 Z2821 63)⟩,⟨⟨(R u7 Z697 7),Z4111,(R u7 Z697 7),(R u7 Z697 7)⟩,Z1490,(R u124 Z2255 124),(R u128 (R u124 Z3303 124) 128)⟩,⟨(R Z924 u3 3),(R u1 Z1644 1),Z2379,Z3524⟩⟩,⟨⟨⟨(R u71 Z312 71),Z3824,(R u71 Z312 71),(R u71 Z312 71)⟩,(R u7 Z1130 7),(R Z1901 u69 69),(R u124 Z2690 124)⟩,⟨⟨Z562,Z4054,Z562,Z562⟩,Z1375,Z2117,Z2863⟩,⟨⟨Z739,Z4132,Z739,Z739⟩,Z1517,Z2280,Z3339⟩,⟨Z966,Z1724,Z2409,Z3593⟩⟩,⟨⟨⟨Z424,Z3874,Z424,Z424⟩,Z1174,(R u70 Z1949 70),(R (R Z2747 u113 113) u125 125)⟩,⟨⟨Z616,Z4072,Z616,Z616⟩,(R u124 Z1411 124),(R (R Z2168 u105 105) u122 122),(R u57 Z2917 57)⟩,⟨⟨(R Z791 u72 72),Z4154,(R Z791 u72 72),(R Z791 u72 72)⟩,(R u63 Z1543 63),Z2330,Z3413⟩,⟨Z998,Z1773,Z2448,Z3645⟩⟩,⟨⟨⟨Z466,Z4018,Z466,Z466⟩,(R u121 (R u89 Z1251 89) 121),(R u71 Z1994 71),Z2783⟩,⟨⟨(R u6 Z651 6),Z4092,(R u6 Z651 6),(R u6 Z651 6)⟩,(R u89 Z1459 89),Z2223,(R (R Z3180 u61 61) u64 64)⟩,⟨(R (R Z870 u2 2) u50 50),(R Z1585 u127 127),Z2356,Z3470⟩,⟨Z1039,Z1801,(R u57 Z2502 57),Z3718⟩⟩⟩,⟨⟨⟨⟨(R u6 Z262 6),Z3767,(R u6 Z262 6),(R u6 Z262 6)⟩,(R u70 Z1099 70),Z1866,(R Z2645 u123 123)⟩,⟨⟨(R Z521 u67 67),Z4040,(R Z521 u67 67),(R Z521 u67 67)⟩,Z1328,(R Z2060 u72 72),Z2833⟩,⟨⟨(R u7 Z704 7),(R (R Z4116 u50 50) u114 114),(R u7 Z704 7),(R u7 Z704 7)⟩,Z1494,(R u124 Z2259 124),(R u128 (R Z3314 u127 127) 128)⟩,⟨Z933,(R u1 Z1656 1),Z2384,Z3566⟩⟩,⟨⟨⟨(R u1 Z373 1),Z3829,(R u1 Z373 1),(R u1 Z373 1)⟩,(R u71 Z1146 71),(R u6 Z1915 6),Z2700⟩,⟨⟨Z574,Z4058,Z574,Z574⟩,Z1380,Z2139,(R Z2881 u64 64)⟩,⟨⟨Z751,Z4136,Z751,Z751⟩,Z1525,(R Z2301 u61 61),Z3373⟩,⟨Z976,(R (R Z1744 u66 66) u114 114),Z2415,Z3613⟩⟩,⟨⟨⟨Z434,Z3878,Z434,Z434⟩,(R Z1187 u8 8),Z1958,(R (R Z2752 u113 113) u125 125)⟩,⟨⟨(R Z627 u69 69),Z4078,(R Z627 u69 69),(R Z627 u69 69)⟩,Z1415,(R Z2193 u59 59),(R u57 Z2953 57)⟩,⟨⟨(R u1 Z804 1),Z4163,(R u1 Z804 1),(R u1 Z804 1)⟩,(R u63 Z1550 63),Z2335,Z3425⟩,⟨Z1002,Z1778,(R Z2459 u64 64),Z3658⟩⟩,⟨⟨⟨(R Z472 u66 66),Z4022,(R Z472 u66 66),(R Z472 u66 66)⟩,(R u121 (R u89 Z1258 89) 121),(R u71 Z2002 71),(R Z2801 u114 114)⟩,⟨⟨(R u70 Z667 70),Z4096,(R u70 Z667 70),(R u70 Z667 70)⟩,(R u89 Z1466 89),Z2228,(R u128 Z3198 128)⟩,⟨Z882,Z1599,Z2360,Z3491⟩,⟨(R Z1053 u69 69),Z1826,(R Z2511 u50 50),Z3724⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u65 Z31 65),Z3737,(R u65 Z31 65),(R u65 Z31 65)⟩,(R u6 Z1069 6),Z1837,(R Z2615 u59 59)⟩,⟨⟨Z490,Z4027,Z490,Z490⟩,Z1287,Z2016,Z2807⟩,⟨⟨(R u70 Z677 70),Z4103,(R u70 Z677 70),(R u70 Z677 70)⟩,Z1482,Z2238,(R (R u63 (R (R Z3233 u59 59) u61 61) 63) u64 64)⟩,⟨Z900,(R Z1612 u64 64),Z2366,Z3505⟩⟩,⟨⟨⟨(R u70 Z279 70),Z3792,(R u70 Z279 70),(R u70 Z279 70)⟩,Z1110,Z1884,Z2657⟩,⟨⟨Z528,Z4046,Z528,Z528⟩,(R Z1347 u59 59),(R u57 Z2070 57),Z2844⟩,⟨⟨(R u71 Z723 71),Z4123,(R u71 Z723 71),(R u71 Z723 71)⟩,Z1502,Z2264,Z3321⟩,⟨(R Z947 u67 67),(R (R Z1687 u105 105) u113 113),(R u63 Z2390 63),Z3574⟩⟩,⟨⟨⟨(R u65 Z396 65),Z3837,(R u65 Z396 65),(R u65 Z396 65)⟩,(R u71 Z1155 71),(R u6 Z1925 6),(R Z2721 u61 61)⟩,⟨⟨Z579,Z4065,Z579,Z579⟩,Z1389,Z2154,(R u128 Z2890 128)⟩,⟨⟨Z766,Z4143,Z766,Z766⟩,Z1531,Z2317,Z3382⟩,⟨Z981,Z1752,(R Z2432 u127 127),Z3619⟩⟩,⟨⟨⟨(R Z447 u2 2),Z3883,(R Z447 u2 2),(R Z447 u2 2)⟩,Z1202,(R u7 Z1971 7),Z2761⟩,⟨⟨(R u6 Z638 6),(R (R Z4083 u50 50) u114 114),(R u6 Z638 6),(R u6 Z638 6)⟩,(R u124 Z1421 124),Z2203,(R u124 Z3098 124)⟩,⟨(R u65 Z830 65),Z1565,Z2342,Z3439⟩,⟨Z1013,Z1789,(R u128 Z2469 128),Z3690⟩⟩⟩,⟨⟨⟨⟨Z161,Z3756,Z161,Z161⟩,(R u6 Z1077 6),Z1847,(R Z2620 u59 59)⟩,⟨⟨Z504,Z4033,Z504,Z504⟩,(R Z1294 u25 25),Z2025,(R u63 Z2815 63)⟩,⟨⟨(R u7 Z691 7),Z4107,(R u7 Z691 7),(R u7 Z691 7)⟩,Z1486,Z2251,(R u63 (R (R Z3237 u59 59) u61 61) 63)⟩,⟨Z913,(R u128 Z1633 128),Z2374,Z3517⟩⟩,⟨⟨⟨(R u7 Z297 7),Z3816,(R u7 Z297 7),(R u7 Z297 7)⟩,(R u7 Z1126 7),Z1892,(R u124 Z2681 124)⟩,⟨⟨Z555,Z4051,Z555,Z555⟩,(R u89 Z1360 89),(R u57 Z2078 57),(R Z2856 u127 127)⟩,⟨⟨(R u71 Z730 71),Z4127,(R u71 Z730 71),(R u71 Z730 71)⟩,Z1512,(R u124 Z2269 124),Z3333⟩,⟨Z953,Z1704,(R u63 Z2398 63),Z3579⟩⟩,⟨⟨⟨(R u89 (R u65 Z408 65) 89),Z3866,(R u89 (R u65 Z408 65) 89),(R u89 (R u65 Z408 65) 89)⟩,Z1168,(R u70 Z1941 70),Z2730⟩,⟨⟨(R Z601 u5 5),Z4069,(R Z601 u5 5),(R Z601 u5 5)⟩,(R u124 Z1408 124),(R (R Z2164 u105 105) u122 122),(R u128 Z2902 128)⟩,⟨⟨(R Z787 u72 72),(R (R Z4149 u50 50) u114 114),(R Z787 u72 72),(R Z787 u72 72)⟩,(R u63 Z1538 63),(R (R Z2327 u105 105) u125 125),Z3388⟩,⟨Z993,Z1763,Z2437,Z3635⟩⟩,⟨⟨⟨Z459,Z4015,Z459,Z459⟩,(R Z1214 u72 72),(R u71 Z1988 71),(R Z2776 u50 50)⟩,⟨⟨(R u6 Z647 6),Z4088,(R u6 Z647 6),(R u6 Z647 6)⟩,(R (R Z1451 u25 25) u61 61),(R (R Z2219 u105 105) u123 123),Z3176⟩,⟨Z847,(R Z1582 u127 127),Z2348,Z3446⟩,⟨Z1032,(R Z1798 u67 67),(R u128 Z2481 128),Z3710⟩⟩⟩,⟨⟨⟨⟨(R (R (R Z189 u66 66) u67 67) u72 72),Z3762,(R (R (R Z189 u66 66) u67 67) u72 72),(R (R (R Z189 u66 66) u67 67) u72 72)⟩,(R u70 Z1093 70),Z1852,(R (R Z2641 u113 113) u123 123)⟩,⟨⟨Z513,Z4037,Z513,Z513⟩,Z1312,Z2042,(R u63 Z2823 63)⟩,⟨⟨(R u7 Z700 7),Z4113,(R u7 Z700 7),(R u7 Z700 7)⟩,Z1491,Z2256,(R u128 (R u124 Z3307 124) 128)⟩,⟨Z928,(R u1 Z1650 1),Z2381,Z3545⟩⟩,⟨⟨⟨(R u71 Z313 71),Z3826,(R u71 Z313 71),(R u71 Z313 71)⟩,(R u71 Z1139 71),(R Z1902 u69 69),(R u124 Z2691 124)⟩,⟨⟨Z563,Z4055,Z563,Z563⟩,Z1376,Z2121,Z2865⟩,⟨⟨Z745,(R (R Z4133 u50 50) u114 114),Z745,Z745⟩,Z1518,(R Z2297 u61 61),Z3341⟩,⟨Z973,Z1730,Z2410,Z3595⟩⟩,⟨⟨⟨Z425,Z3875,Z425,Z425⟩,Z1176,(R u70 Z1950 70),(R (R Z2748 u113 113) u125 125)⟩,⟨⟨Z619,Z4073,Z619,Z619⟩,Z1412,Z2170,(R u57 Z2926 57)⟩,⟨⟨(R u1 Z795 1),Z4156,(R u1 Z795 1),(R u1 Z795 1)⟩,(R u63 Z1544 63),Z2331,Z3415⟩,⟨Z999,Z1774,Z2450,Z3651⟩⟩,⟨⟨⟨(R Z468 u66 66),Z4019,(R Z468 u66 66),(R Z468 u66 66)⟩,(R u121 (R u89 Z1252 89) 121),(R u71 Z1997 71),Z2787⟩,⟨⟨Z656,Z4093,Z656,Z656⟩,(R u89 Z1460 89),Z2224,(R (R Z3181 u61 61) u64 64)⟩,⟨Z872,(R Z1586 u127 127),Z2357,Z3472⟩,⟨Z1045,Z1820,(R u57 Z2503 57),Z3719⟩⟩⟩,⟨⟨⟨⟨(R u6 Z263 6),Z3784,(R u6 Z263 6),(R u6 Z263 6)⟩,(R u70 Z1100 70),(R Z1874 u5 5),(R (R Z2646 u113 113) u123 123)⟩,⟨⟨(R Z522 u67 67),(R (R Z4041 u50 50) u114 114),(R Z522 u67 67),(R Z522 u67 67)⟩,Z1330,(R Z2061 u72 72),Z2835⟩,⟨⟨(R u71 Z714 71),Z4117,(R u71 Z714 71),(R u71 Z714 71)⟩,Z1496,Z2260,Z3317⟩,⟨Z935,(R u1 Z1659 1),(R u63 Z2385 63),Z3568⟩⟩,⟨⟨⟨(R u1 Z377 1),Z3830,(R u1 Z377 1),(R u1 Z377 1)⟩,(R u71 Z1148 71),(R u6 Z1918 6),Z2706⟩,⟨⟨Z575,Z4059,Z575,Z575⟩,Z1381,Z2140,(R Z2883 u64 64)⟩,⟨⟨Z752,Z4138,Z752,Z752⟩,Z1526,(R Z2302 u61 61),Z3375⟩,⟨Z977,(R (R Z1745 u66 66) u114 114),Z2419,Z3614⟩⟩,⟨⟨⟨Z437,Z3879,Z437,Z437⟩,Z1190,(R u7 Z1962 7),Z2753⟩,⟨⟨(R Z628 u69 69),Z4079,(R Z628 u69 69),(R Z628 u69 69)⟩,(R u124 Z1416 124),(R Z2194 u59 59),(R u57 Z2956 57)⟩,⟨(R u1 Z808 1),(R u63 Z1552 63),Z2337,Z3427⟩,⟨Z1003,Z1780,(R Z2460 u64 64),Z3661⟩⟩,⟨⟨⟨Z474,Z4023,Z474,Z474⟩,(R u121 (R u89 Z1260 89) 121),(R u71 Z2003 71),(R Z2802 u114 114)⟩,⟨⟨(R u70 Z668 70),Z4097,(R u70 Z668 70),(R u70 Z668 70)⟩,Z1468,Z2230,(R u128 Z3200 128)⟩,⟨(R (R Z894 u66 66) u114 114),Z1604,Z2361,Z3495⟩,⟨(R Z1056 u69 69),Z1828,Z2594,Z3725⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p1835598 ok1835598)
