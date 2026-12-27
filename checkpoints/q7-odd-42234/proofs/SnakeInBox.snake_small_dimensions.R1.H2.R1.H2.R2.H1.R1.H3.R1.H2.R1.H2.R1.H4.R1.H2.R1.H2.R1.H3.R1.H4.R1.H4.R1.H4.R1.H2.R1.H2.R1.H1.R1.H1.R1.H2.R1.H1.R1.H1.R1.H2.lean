import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H3_R1_H4_R1_H4_R1_H4_R1_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H1_R1_H1_R1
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
private def s2176902 : Store4 := (node (node (node (node (node (node (lf 155653) (lf 62129856897103) (lf 155653) (lf 155653)) (node (lf 88255274378863047984037892) (lf 12885426181) (lf 88255274378863047984037892) (lf 88255274378863047984037892)) (lf 35738356244535) (lf 9076798001593970114710)) (node (node (lf 927837191354318982) (lf 1859795) (lf 927837191354318982) (lf 927837191354318982)) (node (lf 25841543503907) (lf 1187898) (lf 25841543503907) (lf 25841543503907)) (lf 5033730115) (lf 139103053717709)) (node (node (lf 118207768879251) (lf 141304157569216) (lf 118207768879251) (lf 118207768879251)) (node (lf 132503030849705) (lf 139650057355316) (lf 132503030849705) (lf 132503030849705)) (lf 128106595147913) (lf 1062977070778040484)) (node (node (lf 10805813403) (lf 3277117) (lf 10805813403) (lf 10805813403)) (node (lf 35737953558553) (lf 126459138850916) (lf 35737953558553) (lf 35737953558553)) (lf 5436465229) (lf 1080992019110461640))) (node (node (node (lf 1220741) (lf 140203907735783) (lf 1220741) (lf 1220741)) (node (lf 30239724199971) (lf 16107044869) (lf 30239724199971) (lf 30239724199971)) (lf 96114251522628260181950494) (lf 48933972287513)) (node (node (lf 10403094675) (lf 1040475) (lf 10403094675) (lf 10403094675)) (node (lf 7315234853) (lf 15704662122) (lf 7315234853) (lf 7315234853)) (lf 125908377215173) (lf 8523603999)) (node (node (lf 18143619768329) (lf 3195149) (lf 18143619768329) (lf 18143619768329)) (node (lf 33538661720085) (lf 14362001466) (lf 33538661720085) (lf 33538661720085)) (lf 12175328513094859710530) (lf 131407277777063)) (node (node (lf 2080595991) (lf 3162443) (lf 2080595991) (lf 2080595991)) (lf 101717107974297) (lf 14698586323) (lf 1071986469458690218))) (node (node (node (lf 79791760605864921497911300) (lf 1974385) (lf 79791760605864921497911300) (lf 79791760605864921497911300)) (node (lf 26940786663461) (lf 12214919222) (lf 26940786663461) (lf 26940786663461)) (lf 35738356162593) (lf 423388948615217178)) (node (node (lf 46731190542357) (lf 140754468831420) (lf 46731190542357) (lf 46731190542357)) (node (lf 3288719399) (lf 125354526933016) (lf 3288719399) (lf 3288719399)) (lf 56630687948871) (lf 1144036915530088606)) (node (node (lf 119309428007061) (lf 3162391) (lf 119309428007061) (lf 119309428007061)) (node (lf 846777897163571364) (lf 138551351017536) (lf 846777897163571364) (lf 846777897163571364)) (lf 7315497029) (lf 9076870067985174806694)) (node (node (lf 1318945) (lf 3309933) (lf 1318945) (lf 1318945)) (lf 4228341803) (lf 121510599237781) (lf 68727060930605))) (node (node (node (lf 1417373) (lf 132507057856721) (lf 1417373) (lf 1417373)) (node (lf 128105521160359) (lf 15436144742) (lf 128105521160359) (lf 128105521160359)) (lf 141300197744817) (lf 6241869901)) (node (node (lf 7822230220957683957892) (lf 140204310388959) (lf 7822230220957683957892) (lf 7822230220957683957892)) (node (lf 8781505959783715651750) (lf 128654135607336) (lf 8781505959783715651750) (lf 8781505959783715651750)) (lf 48933703852103) (lf 1876069)) (node (node (lf 10404368998033204142098) (lf 3309861) (lf 10404368998033204142098) (lf 10404368998033204142098)) (node (lf 105015642841255) (lf 131955623329876) (lf 105015642841255) (lf 105015642841255)) (lf 7449747535) (lf 7047258153)) (node (node (lf 864779649611399312) (lf 1089543) (lf 864779649611399312) (lf 864779649611399312)) (lf 95507501207548606221221916) (lf 119311441748119) (lf 132507057823949)))) (node (node (node (node (lf 548883) (lf 69826438324327) (lf 548883) (lf 548883)) (node (lf 125906229502117) (lf 14227767301) (lf 125906229502117) (lf 125906229502117)) (lf 35738356211759) (lf 5973401685)) (node (node (lf 401425) (lf 17114783975) (lf 401425) (lf 401425)) (node (lf 10994736881380318609451) (lf 13422960712) (lf 10994736881380318609451) (lf 10994736881380318609451)) (lf 55530236715075) (lf 1135028616763703452)) (node (node (lf 100615985488019) (lf 3219847) (lf 100615985488019) (lf 100615985488019)) (node (lf 132504104607917) (lf 116560447045686) (lf 132504104607917) (lf 132504104607917)) (lf 119310502109321) (lf 1892455)) (node (node (lf 10805813397) (lf 3277119) (lf 10805813397) (lf 10805813397)) (node (lf 35737953542185) (lf 139653278580836) (lf 35737953542185) (lf 35737953542185)) (lf 62127843418185) (lf 1080992018976014504))) (node (node (node (lf 73735) (lf 140203907735727) (lf 73735) (lf 73735)) (node (lf 88858040197222780681601030) (lf 17046683653) (lf 88858040197222780681601030) (lf 88858040197222780681601030)) (lf 140200686117039) (lf 729113)) (node (node (lf 12013723795) (lf 745531) (lf 12013723795) (lf 12013723795)) (node (lf 11611234469) (lf 16912621692) (lf 11611234469) (lf 11611234469)) (lf 1026937276696404100) (lf 69825364418639)) (node (node (lf 3246879176145877778452) (lf 3326221) (lf 3246879176145877778452) (lf 3246879176145877778452)) (node (lf 32988905898004) (lf 15704342586) (lf 32988905898004) (lf 32988905898004)) (lf 129207314784459) (lf 131407143526599)) (node (node (lf 3468267126628559306774) (lf 3211601) (lf 3468267126628559306774) (lf 3468267126628559306774)) (lf 106115288703145) (lf 14698569875) (lf 1941613))) (node (node (node (lf 7379454313395251101828) (lf 62129722499121) (lf 7379454313395251101828) (lf 7379454313395251101828)) (node (lf 26940786647049) (lf 12886007872) (lf 26940786647049) (lf 26940786647049)) (lf 292768064666533920) (lf 121510733439179)) (node (node (lf 83418980732527781374738436) (lf 2089087) (lf 83418980732527781374738436) (lf 83418980732527781374738436)) (node (lf 7449468967) (lf 138548666662936) (lf 7449468967) (lf 7449468967)) (lf 118211393167559) (lf 6376103969)) (node (node (lf 7969714099905612644488) (lf 3326231) (lf 7969714099905612644488) (lf 7969714099905612644488)) (node (lf 846777897163456660) (lf 119860189937736) (lf 846777897163456660) (lf 846777897163456660)) (lf 14832738507) (lf 57731273498697)) (node (node (lf 4362346527) (lf 3309935) (lf 4362346527) (lf 4362346527)) (lf 35738222026797) (lf 8117540287063797563540) (lf 110016824881924623630434348))) (node (node (node (lf 647199) (lf 141303419314385) (lf 647199) (lf 647199)) (node (lf 128105521160357) (lf 16107233392) (lf 128105521160357) (lf 128105521160357)) (lf 141300197728433) (lf 51133398294557)) (node (node (lf 30238650343447) (lf 1153061708850118878) (lf 30238650343447) (lf 30238650343447)) (node (lf 62126769446959) (lf 100067638165556) (lf 62126769446959) (lf 62126769446959)) (lf 3837319124235667931144) (lf 57181383196708)) (node (node (lf 120407060603027) (lf 3227943) (lf 120407060603027) (lf 120407060603027)) (node (lf 135801968320663) (lf 125358687682646) (lf 135801968320663) (lf 135801968320663)) (lf 14027448523) (lf 62129453998121)) (node (node (lf 1351717) (lf 1089553) (lf 1351717) (lf 1351717)) (lf 106115557138589) (lf 135804250415303) (lf 139104127590605)))) (node (node (node (node (lf 1204359) (lf 69826438291503) (lf 1204359) (lf 1204359)) (node (lf 1026919682631049348) (lf 14630469637) (lf 1026919682631049348) (lf 1026919682631049348)) (lf 69823350956063) (lf 5973401625)) (node (node (lf 1450129) (lf 16577781943) (lf 1450129) (lf 1450129)) (node (lf 15704899755) (lf 14362484822) (lf 15704899755) (lf 15704899755)) (lf 46734412161093) (lf 6376087639)) (node (node (lf 6715326495144419672198) (lf 3326211) (lf 6715326495144419672198) (lf 6715326495144419672198)) (node (lf 8855301943827497320592) (lf 126456051843126) (lf 8855301943827497320592) (lf 8855301943827497320592)) (lf 8560262142083443769540) (lf 57181517430822)) (node (node (lf 14832345237) (lf 3195205) (lf 14832345237) (lf 14832345237)) (node (lf 3825639465) (lf 139653412798566) (lf 3825639465) (lf 3825639465)) (lf 114912858317001) (lf 131407546245347))) (node (node (node (lf 1122439) (lf 140203773485263) (lf 1122439) (lf 1122439)) (node (lf 100617059377319) (lf 1187975) (lf 100617059377319) (lf 100617059377319)) (lf 864796144030826654) (lf 119311441666201)) (node (node (lf 7748434236364146507923) (lf 8389500989) (lf 7748434236364146507923) (lf 7748434236364146507923)) (node (lf 12685025453) (lf 98966247473176) (lf 12685025453) (lf 12685025453)) (lf 47833655337027) (lf 140202699612375)) (node (node (lf 88520954929301) (lf 3260687) (lf 88520954929301) (lf 88520954929301)) (node (lf 101716973740181) (lf 109964048269376) (lf 101716973740181) (lf 101716973740181)) (lf 1679437) (lf 135805726941351)) (node (node (lf 14966595743) (lf 3342685) (lf 14966595743) (lf 14966595743)) (lf 864792845495992488) (lf 50583441154116) (lf 62129722712109))) (node (node (node (lf 630829) (lf 508967238012370992) (lf 630829) (lf 630829)) (node (lf 3837174995301750325256) (lf 14228185172) (lf 3837174995301750325256) (lf 3837174995301750325256)) (lf 106115691421881) (lf 120410684874907)) (node (node (lf 117108525670547) (lf 69826438225983) (lf 117108525670547) (lf 117108525670547)) (node (lf 12819243183) (lf 11274764328) (lf 12819243183) (lf 12819243183)) (lf 963883583378350214) (lf 51683221241888)) (node (node (lf 7969822190145161560200) (lf 3277083) (lf 7969822190145161560200) (lf 7969822190145161560200)) (node (lf 34088619008022) (lf 131954818023496) (lf 34088619008022) (lf 34088619008022)) (lf 15906513101) (lf 62129454243881)) (node (node (lf 4362346521) (lf 3187075) (lf 4362346521) (lf 4362346521)) (lf 33539064504349) (lf 990910679573102740) (lf 132507057873101))) (node (node (node (lf 1433745) (lf 9445818464107210014896) (lf 1433745) (lf 1433745)) (node (lf 128105521160329) (lf 17046757502) (lf 128105521160329) (lf 128105521160329)) (lf 141300197630113) (lf 8389369933)) (node (node (lf 47830836371475) (lf 9445881518900173848766) (lf 47830836371475) (lf 47830836371475)) (node (lf 62126769446953) (lf 116560312827956) (lf 62126769446953) (lf 62126769446953)) (lf 119310502125765) (lf 128108474425541)) (node (node (lf 1286173) (lf 3195179) (lf 1286173) (lf 1286173)) (node (lf 9076626847213796245654) (lf 138552827412566) (lf 9076626847213796245654) (lf 9076626847213796245654)) (lf 13893198023) (lf 128108608659625)) (node (node (lf 29140078338083) (lf 11274616837) (lf 29140078338083) (lf 29140078338083)) (lf 139100905971885) (lf 118211661586583) (lf 9298226494919463764140)))) (node (node (node (node (lf 172037) (lf 132507192090855) (lf 172037) (lf 172037)) (node (lf 56627600613411) (lf 15435874309) (lf 56627600613411) (lf 56627600613411)) (lf 69823216672815) (lf 5973385289)) (node (node (lf 1812111379) (lf 1024107) (lf 1812111379) (lf 1812111379)) (node (lf 3288703013) (lf 15302008932) (lf 3288703013) (lf 3288703013)) (lf 97926090784102505085681668) (lf 6376054863)) (node (node (lf 1253401) (lf 3227913) (lf 1253401) (lf 1253401)) (node (lf 12148170899) (lf 139650191573046) (lf 12148170899) (lf 12148170899)) (lf 8560262142083443769480) (lf 128108608643271)) (node (node (lf 2214846491) (lf 3162439) (lf 2214846491) (lf 2214846491)) (node (lf 4362543129) (lf 138554572243056) (lf 4362543129) (lf 4362543129)) (lf 1080978823360118928) (lf 131407411962059))) (node (node (node (lf 1122313) (lf 8855513644349823500462) (lf 1122313) (lf 1122313)) (node (lf 819750800968704134) (lf 11275395112) (lf 819750800968704134) (lf 819750800968704134)) (lf 1144019320927797406) (lf 119311374549144)) (node (node (lf 29139004465171) (lf 141304224653501) (lf 29139004465171) (lf 29139004465171)) (node (lf 15906349229) (lf 109961363914776) (lf 15906349229) (lf 15906349229)) (lf 56630687899719) (lf 140202699579599)) (node (node (lf 119307280507017) (lf 3195157) (lf 119307280507017) (lf 119307280507017)) (node (lf 103916265447589) (lf 125357211287616) (lf 103916265447589) (lf 103916265447589)) (lf 5436448837) (lf 9076870068535266394278)) (node (node (lf 12819095703) (lf 3318163) (lf 12819095703) (lf 12819095703)) (lf 864792845361676440) (lf 121510599237843) (lf 68727060930661))) (node (node (node (lf 1679505) (lf 132507192107185) (lf 1679505) (lf 1679505)) (node (lf 92919941079177) (lf 14630838362) (lf 92919941079177) (lf 92919941079177)) (lf 106115691389105) (lf 990912328639266970)) (node (node (lf 117110136316053) (lf 141304358953151) (lf 117110136316053) (lf 117110136316053)) (node (lf 16040452267) (lf 117659019165736) (lf 16040452267) (lf 16040452267)) (lf 1646665) (lf 15504023779)) (node (node (lf 32437539397651) (lf 3277089) (lf 32437539397651) (lf 32437539397651)) (node (lf 105015777091763) (lf 119860995244116) (lf 105015777091763) (lf 105015777091763)) (lf 8707854109071898132676) (lf 7584161893)) (node (node (lf 106113677893785) (lf 3309947) (lf 106113677893785) (lf 106113677893785)) (lf 68723839311925) (lf 51682952798230) (lf 130307900350637))) (node (node (node (lf 1695879) (lf 9445818463007429755056) (lf 1695879) (lf 1695879)) (node (lf 8560118005452542083208) (lf 12080783412) (lf 8560118005452542083208) (lf 8560118005452542083208)) (lf 9445602264933595480224) (lf 139103053766869)) (node (node (lf 84023517438318590189256710) (lf 141304358904001) (lf 84023517438318590189256710) (lf 84023517438318590189256710)) (node (lf 97318524526761) (lf 126455917625396) (lf 97318524526761) (lf 97318524526761)) (lf 128107132035271) (lf 130307766132901)) (node (node (lf 6241394717) (lf 3211569) (lf 6241394717) (lf 6241394717)) (node (lf 35737953558581) (lf 128657491050586) (lf 35737953558581) (lf 35737953558581)) (lf 16040714439) (lf 132506789388489)) (node (node (lf 55528357437477) (lf 12214255621) (lf 55528357437477) (lf 55528357437477)) (lf 1135012671898681500) (lf 8191327264458147414166) (lf 69826572574827))))) (node (node (node (node (node (lf 286725) (lf 62129856897071) (lf 286725) (lf 286725)) (node (lf 99517413531813) (lf 12885991488) (lf 99517413531813) (lf 99517413531813)) (lf 35738356244527) (lf 1777753)) (node (node (lf 1187857) (lf 1859763) (lf 1187857) (lf 1187857)) (node (lf 32438613270563) (lf 12885426193) (lf 32438613270563) (lf 32438613270563)) (lf 40686628405315) (lf 139103053717661)) (node (node (lf 100615985504407) (lf 3162371) (lf 100615985504407) (lf 100615985504407)) (node (lf 132504104607919) (lf 12214288438) (lf 132504104607919) (lf 132504104607919)) (lf 119311039013061) (lf 1044961022799544484)) (node (node (lf 10537361557) (lf 3309885) (lf 10537361557) (lf 10537361557)) (node (lf 4362543159) (lf 128658162139236) (lf 4362543159) (lf 4362543159)) (lf 5436465225) (lf 1080992019110461608))) (node (node (node (lf 1351813) (lf 132507192058063) (lf 1351813) (lf 1351813)) (node (lf 56628003266595) (lf 16107217008) (lf 56628003266595) (lf 56628003266595)) (lf 106115691372719) (lf 5973385241)) (node (node (lf 12013707411) (lf 1040443) (lf 12013707411) (lf 12013707411)) (node (lf 7315365933) (lf 16107044881) (lf 7315365933) (lf 7315365933)) (lf 125908377247941) (lf 52232909938767)) (node (node (lf 48930482233367) (lf 3244301) (lf 48930482233367) (lf 48930482233367)) (node (lf 32989107363876) (lf 14630469690) (lf 32989107363876) (lf 32989107363876)) (lf 12175328519692063703115) (lf 135805324288199)) (node (node (lf 4228112407) (lf 3195211) (lf 4228112407) (lf 4228112407)) (lf 106115288719529) (lf 14295916691) (lf 1071986469458493610))) (node (node (node (lf 110512261243017) (lf 62129856946257) (lf 110512261243017) (lf 110512261243017)) (node (lf 22542605918217) (lf 475143) (lf 22542605918217) (lf 22542605918217)) (lf 35738221944865) (lf 122610379350227)) (node (node (lf 46732801155093) (lf 140754468700348) (lf 46732801155093) (lf 46732801155093)) (node (lf 4228259887) (lf 126454038577176) (lf 4228259887) (lf 4228259887)) (lf 98530627489893313900199942) (lf 1144036915530023070)) (node (node (lf 101715631349897) (lf 3211543) (lf 101715631349897) (lf 101715631349897)) (node (lf 846777897163571348) (lf 139650862661696) (lf 846777897163571348) (lf 846777897163571348)) (lf 7315628109) (lf 1908841)) (node (node (lf 2214846493) (lf 3342701) (lf 2214846493) (lf 2214846493)) (lf 279256166205571098) (lf 119311307415701) (lf 68726792429645))) (node (node (node (lf 1679517) (lf 132507057856689) (lf 1679517) (lf 1679517)) (node (lf 128104447402121) (lf 15704342535) (lf 128104447402121) (lf 128104447402121)) (lf 141300197744801) (lf 8389369947)) (node (node (lf 1237015) (lf 140204310388927) (lf 1237015) (lf 1237015)) (node (lf 1450033) (lf 131952670539816) (lf 1450033) (lf 1450033)) (lf 44535120453641) (lf 59930162274341)) (node (node (lf 10404369013426501156891) (lf 3326245) (lf 10404369013426501156891) (lf 10404369013426501156891)) (node (lf 105015642841239) (lf 138552693194836) (lf 105015642841239) (lf 105015642841239)) (lf 6375989319) (lf 57731139051561)) (node (node (lf 2617548835) (lf 1106053) (lf 2617548835) (lf 2617548835)) (lf 95509714830349899919622172) (lf 122610110881991) (lf 132507057823917)))) (node (node (node (node (lf 548899) (lf 61030076833871) (lf 548899) (lf 548899)) (node (lf 810742502202318980) (lf 14228168788) (lf 810742502202318980) (lf 810742502202318980)) (lf 35738356211743) (lf 48934106603545)) (node (node (lf 663569) (lf 17114783959) (lf 663569) (lf 663569)) (node (lf 129204361732267) (lf 14227767313) (lf 129204361732267) (lf 129204361732267)) (lf 46734412128323) (lf 1135028616763637916)) (node (node (lf 118208171532435) (lf 3227907) (lf 118208171532435) (lf 118208171532435)) (node (lf 132504104607913) (lf 117659958689846) (lf 132504104607913) (lf 132504104607913)) (lf 128106595131529) (lf 61029808136231)) (node (node (lf 12684894365) (lf 3309887) (lf 12684894365) (lf 12684894365)) (node (lf 35737953542169) (lf 128658296356966) (lf 35737953542169) (lf 35737953542169)) (lf 7583965261) (lf 1925227))) (node (node (node (lf 188423) (lf 140203773485287) (lf 188423) (lf 188423)) (node (lf 88859811084653856798556166) (lf 17046741118) (lf 88859811084653856798556166) (lf 88859811084653856798556166)) (lf 140200686117023) (lf 5973286937)) (node (node (lf 14161207443) (lf 13946306041454304903226) (lf 14161207443) (lf 14161207443)) (node (lf 12684992683) (lf 17046683665) (lf 12684992683) (lf 12684992683)) (lf 1026937276964839556) (lf 69825364418591)) (node (node (lf 3246879172297385738248) (lf 3162383) (lf 3246879172297385738248) (lf 3246879172297385738248)) (node (lf 270246767524872212) (lf 16107044922) (lf 270246767524872212) (lf 270246767524872212)) (lf 129207314800843) (lf 131407143526567)) (node (node (lf 10805829787) (lf 3342673) (lf 10805829787) (lf 10805829787)) (lf 106115288703129) (lf 981902380739747986) (lf 62129722712165))) (node (node (node (lf 368645) (lf 508967238281003088) (lf 368645) (lf 368645)) (node (lf 57727649128485) (lf 13422362631) (lf 57727649128485) (lf 57727649128485)) (lf 292768064666468384) (lf 121510733373595)) (node (node (lf 99516071190675) (lf 8523735135) (lf 99516071190675) (lf 99516071190675)) (node (lf 7449600047) (lf 139648178307096) (lf 7449600047) (lf 7449600047)) (lf 127007486189767) (lf 6376005665)) (node (node (lf 7969822190145161576596) (lf 3162395) (lf 7969822190145161576596) (lf 7969822190145161576596)) (node (lf 1499191) (lf 125357748158536) (lf 1499191) (lf 1499191)) (lf 15906480331) (lf 57731273498665)) (node (node (lf 35736342732825) (lf 3342703) (lf 35736342732825) (lf 35736342732825)) (lf 35738222026781) (lf 990910679573217428) (lf 110016824868412175078228012))) (node (node (node (lf 647215) (lf 141303419314353) (lf 647215) (lf 647215)) (node (lf 128104447385737) (lf 16912449543) (lf 128104447385737) (lf 128104447385737)) (lf 141300197728417) (lf 6241820749)) (node (node (lf 47830836387863) (lf 1153061708850118846) (lf 47830836387863) (lf 47830836387863)) (node (lf 35737416605737) (lf 12080070708) (lf 35737416605737) (lf 35737416605737)) (lf 3837319128084159971336) (lf 59380406452260)) (node (node (lf 120407194820755) (lf 3309863) (lf 120407194820755) (lf 120407194820755)) (node (lf 7010591510958326464662) (lf 126458199326806) (lf 7010591510958326464662) (lf 7010591510958326464662)) (lf 14027448519) (lf 7047028777)) (node (node (lf 24741763391523) (lf 1187973) (lf 24741763391523) (lf 24741763391523)) (lf 139101174472885) (lf 119311441649815) (lf 139104127590573)))) (node (node (node (node (lf 9798992004) (lf 110620845065368920025317422) (lf 9798992004) (lf 9798992004)) (node (lf 1368103) (lf 14630821978) (lf 1368103) (lf 1368103)) (lf 34638576148527) (lf 5973401673)) (node (node (lf 1712273) (lf 16577650871) (lf 1712273) (lf 1712273)) (node (lf 1417261) (lf 14630469649) (lf 1417261) (lf 1417261)) (lf 55530505183301) (lf 6376087631)) (node (node (lf 7895918115861830975622) (lf 3350935) (lf 7895918115861830975622) (lf 7895918115861830975622)) (node (lf 8855301943827497287824) (lf 128655075131446) (lf 8855301943827497287824) (lf 8855301943827497287824)) (lf 7969930299079227113608) (lf 495453140528185382)) (node (node (lf 14832607389) (lf 3227973) (lf 14832607389) (lf 14832607389)) (node (lf 3825639449) (lf 131957099724906) (lf 3825639449) (lf 3825639449)) (lf 132505178595529) (lf 131407546245323))) (node (node (node (lf 1237127) (lf 140203773485231) (lf 1237127) (lf 1237127)) (node (lf 127005338443943) (lf 10200743943) (lf 127005338443943) (lf 127005338443943)) (lf 1144019871287656622) (lf 119311307448473)) (node (node (lf 1220629) (lf 68726792364093) (lf 1220629) (lf 1220629)) (node (lf 15906250925) (lf 100065759117336) (lf 15906250925) (lf 15906250925)) (lf 56629748359235) (lf 122610245099679)) (node (node (lf 84122774184073) (lf 3293455) (lf 84122774184073) (lf 84122774184073)) (node (lf 103915996995749) (lf 116561118134336) (lf 103915996995749) (lf 103915996995749)) (lf 5436448843) (lf 131407143297191)) (node (node (lf 10671579287) (lf 3211615) (lf 10671579287) (lf 10671579287)) (lf 864792845495992472) (lf 50583441154068) (lf 68726792478821))) (node (node (node (lf 9887797121271134814212) (lf 508966138500743216) (lf 9887797121271134814212) (lf 9887797121271134814212)) (node (lf 3837174995301750308872) (lf 14362001415) (lf 3837174995301750308872) (lf 3837174995301750308872)) (lf 106115691421873) (lf 999920078253867210)) (node (node (lf 117110136283283) (lf 69826371108926) (lf 117110136283283) (lf 117110136283283)) (node (lf 16040468655) (lf 105564391079976) (lf 16040468655) (lf 16040468655)) (lf 1035941177416278150) (lf 51683221176352)) (node (node (lf 1269787) (lf 3178785) (lf 1269787) (lf 1269787)) (node (lf 30790016876566) (lf 138551887888456) (lf 30790016876566) (lf 30790016876566)) (lf 14832738501) (lf 7047274569)) (node (node (lf 87045020344130017658339344) (lf 3195259) (lf 87045020344130017658339344) (lf 87045020344130017658339344)) (lf 68723570860085) (lf 1761367) (lf 132507057873069))) (node (node (node (lf 1695889) (lf 8892402629997261095088) (lf 1695889) (lf 1695889)) (node (lf 6789194545579406164104) (lf 10201735192) (lf 6789194545579406164104) (lf 6789194545579406164104)) (lf 7121298999747529801888) (lf 8389369885)) (node (node (lf 47832446984211) (lf 1148553160883421374) (lf 47832446984211) (lf 47832446984211)) (node (lf 91880723694654925561987088) (lf 117659824472116) (lf 91880723694654925561987088) (lf 91880723694654925561987088)) (lf 128106595147973) (lf 128108474425509)) (node (node (lf 1946378261) (lf 3244331) (lf 1946378261) (lf 1946378261)) (node (lf 9076653869361651826838) (lf 139652339056726) (lf 9076653869361651826838) (lf 9076653869361651826838)) (lf 14966972619) (lf 132506789404873)) (node (node (lf 55528357404707) (lf 11275378728) (lf 55528357404707) (lf 55528357404707)) (lf 139100905971869) (lf 122609976533143) (lf 9298240007367613317292)))) (node (node (node (node (lf 303109) (lf 140203907735787) (lf 303109) (lf 303109)) (node (lf 30239724216359) (lf 15436128358) (lf 30239724216359) (lf 30239724216359)) (lf 69823216672799) (lf 729173)) (node (node (lf 1812127763) (lf 1024091) (lf 1812127763) (lf 1812127763)) (node (lf 4094042157) (lf 15435874321) (lf 4094042157) (lf 4094042157)) (lf 97926681079912863791333380) (lf 8523604055)) (node (node (lf 18143619768341) (lf 3260681) (lf 18143619768341) (lf 18143619768341)) (node (lf 12282388627) (lf 12885426234) (lf 12282388627) (lf 12282388627)) (lf 8560262142083443753096) (lf 128108608643239)) (node (node (lf 2214846487) (lf 3211591) (lf 2214846487) (lf 2214846487)) (node (lf 3825541145) (lf 139654083887216) (lf 3825541145) (lf 3825541145)) (lf 1080978823360086160) (lf 131407411765419))) (node (node (node (lf 40134926082057) (lf 9372026984762365821102) (lf 40134926082057) (lf 40134926082057)) (node (lf 1035923583082487942) (lf 12080021511) (lf 1035923583082487942) (lf 1035923583082487942)) (lf 1581121) (lf 119311240331416)) (node (node (lf 46731190509587) (lf 141304224522429) (lf 46731190509587) (lf 46731190509587)) (node (lf 8707709976289488486564) (lf 116558433779736) (lf 8707709976289488486564) (lf 8707709976289488486564)) (lf 47834057990211) (lf 140202699579551)) (node (node (lf 119309428007063) (lf 3227925) (lf 119309428007063) (lf 119309428007063)) (node (lf 103916265447573) (lf 126456722931776) (lf 103916265447573) (lf 103916265447573)) (lf 6241787981) (lf 8781695141208057757862)) (node (node (lf 14966579351) (lf 3342687) (lf 14966579351) (lf 14966579351)) (lf 34638710399003) (lf 121510330785989) (lf 62129722662989))) (node (node (node (lf 1286277) (lf 141303419363561) (lf 1286277) (lf 1286277)) (node (lf 128104447402149) (lf 15301640199) (lf 128104447402149) (lf 128104447402149)) (lf 106115691389089) (lf 999919527894007962)) (node (node (lf 117110136348821) (lf 141304358887647) (lf 117110136348821) (lf 117110136348821)) (node (lf 12819226791) (lf 119858042454056) (lf 12819226791) (lf 12819226791)) (lf 44535120453701) (lf 15772459235)) (node (node (lf 32437673615379) (lf 3178789) (lf 32437673615379) (lf 32437673615379)) (node (lf 105015777091751) (lf 125358553464916) (lf 105015777091751) (lf 105015777091751)) (lf 1695823) (lf 62129454227529)) (node (node (lf 725166411895472272) (lf 3342715) (lf 725166411895472272) (lf 725166411895472272)) (lf 68723839311917) (lf 48384350666774) (lf 139104127639757))) (node (node (node (lf 1433759) (lf 2023651) (lf 1433759) (lf 1433759)) (node (lf 8560118009301034123400) (lf 12214255633) (lf 8560118009301034123400) (lf 8560118009301034123400)) (lf 9445602264933327044768) (lf 121510733455517)) (node (node (lf 84023517546408279781031942) (lf 141304224686273) (lf 84023517546408279781031942) (lf 84023517546408279781031942)) (node (lf 106114751783085) (lf 128654940913716) (lf 106114751783085) (lf 106114751783085)) (lf 114912455614601) (lf 128108474179749)) (node (node (lf 4093878293) (lf 3260721) (lf 4093878293) (lf 4093878293)) (node (lf 31339772813337) (lf 131956025983066) (lf 31339772813337) (lf 31339772813337)) (lf 16040845519) (lf 132506789388457)) (node (node (lf 55528894308389) (lf 12214902838) (lf 55528894308389) (lf 55528894308389)) (lf 1135012671898615964) (lf 9076798002144061571222) (lf 62129856929871))))) (node (node (node (node (node (lf 548869) (lf 69826572574799) (lf 548869) (lf 548869)) (node (lf 125905692598437) (lf 13422362629) (lf 125905692598437) (lf 125905692598437)) (lf 35738356244511) (lf 5973401685)) (node (node (lf 139273) (lf 1728691) (lf 139273) (lf 139273)) (node (lf 58827831877675) (lf 12886089792) (lf 58827831877675) (lf 58827831877675)) (lf 1613893) (lf 1135028616763703500)) (node (node (lf 118208171548823) (lf 3187075) (lf 118208171548823) (lf 118208171548823)) (node (lf 106114751766697) (lf 105565330604086) (lf 106114751766697) (lf 106114751766697)) (lf 128107132035269) (lf 1062975421309026468)) (node (node (lf 12684861595) (lf 3211583) (lf 12684861595) (lf 12684861595)) (node (lf 3825655849) (lf 131956697071716) (lf 3825655849) (lf 3825655849)) (lf 7583965263) (lf 1049465172316979368))) (node (node (node (lf 1613957) (lf 132507192058031) (lf 1613957) (lf 1613957)) (node (lf 56628540137507) (lf 16912449541) (lf 56628540137507) (lf 56628540137507)) (lf 106115691372703) (lf 729161)) (node (node (lf 14161191059) (lf 876635) (lf 14161191059) (lf 14161191059)) (node (lf 3984766962290204688420) (lf 16107315312) (lf 3984766962290204688420) (lf 3984766962290204688420)) (lf 954875284611965060) (lf 69825364451415)) (node (node (lf 18143619751945) (lf 3260685) (lf 18143619751945) (lf 18143619751945)) (node (lf 32989107363860) (lf 15301640250) (lf 32989107363860) (lf 32989107363860)) (lf 120410416455883) (lf 135805324288167)) (node (node (lf 6375596055) (lf 3342667) (lf 6375596055) (lf 6375596055)) (lf 106115288719513) (lf 14698602707) (lf 1062978719843958954))) (node (node (node (lf 6198790635083801870468) (lf 62129856946225) (lf 6198790635083801870468) (lf 6198790635083801870468)) (node (lf 26940786663433) (lf 1105978) (lf 26940786663433) (lf 26940786663433)) (lf 2398355985748246003744) (lf 122610379350219)) (node (node (lf 46732801187861) (lf 1153060608667254972) (lf 46732801187861) (lf 46732801187861)) (node (lf 7449485359) (lf 128653061865496) (lf 7449485359) (lf 7449485359)) (lf 98531217785703672605851654) (lf 1144036915261587614)) (node (node (lf 119309428007049) (lf 3227927) (lf 119309428007049) (lf 119309428007049)) (node (lf 828761849185206420) (lf 116561655005256) (lf 828761849185206420) (lf 828761849185206420)) (lf 14027432139) (lf 62129454243941)) (node (node (lf 35736342749209) (lf 3211631) (lf 35736342749209) (lf 35736342749209)) (lf 1548349) (lf 121510330671253) (lf 68726792429613))) (node (node (node (lf 1679533) (lf 141303419347153) (lf 1679533) (lf 1679533)) (node (lf 101716705222821) (lf 15704580202) (lf 101716705222821) (lf 101716705222821)) (lf 141300197728441) (lf 6241869853)) (node (node (lf 30238247673875) (lf 140204310257855) (lf 30238247673875) (lf 30238247673875)) (node (lf 35737416622121) (lf 138549740404776) (lf 35737416622121) (lf 35737416622121)) (lf 44535120437257) (lf 59380608049220)) (node (node (lf 87421711769747) (lf 3162407) (lf 87421711769747) (lf 87421711769747)) (node (lf 100617327796375) (lf 139652204838996) (lf 100617327796375) (lf 100617327796375)) (lf 7449731143) (lf 7584161865)) (node (node (lf 2885984291) (lf 139269) (lf 2885984291) (lf 2885984291)) (lf 95509714816837451367415836) (lf 135804653084887) (lf 139104396091597)))) (node (node (node (node (lf 9518817198302440767492) (lf 61030076833839) (lf 9518817198302440767492) (lf 9518817198302440767492)) (node (lf 1026915284316102788) (lf 14362001413) (lf 1026915284316102788) (lf 1026915284316102788)) (lf 69823350956087) (lf 5973401673)) (node (node (lf 1187977) (lf 17114783927) (lf 1187977) (lf 1187977)) (node (lf 11678351531) (lf 14228267092) (lf 11678351531) (lf 11678351531)) (lf 55530505150531) (lf 1135028616360984732)) (node (node (lf 118209782145171) (lf 3252619) (lf 118209782145171) (lf 118209782145171)) (node (lf 7084346957107568115856) (lf 119858981978166) (lf 7084346957107568115856) (lf 7084346957107568115856)) (lf 128107668971721) (lf 60480119693382)) (node (node (lf 14832378013) (lf 3350935) (lf 14832378013) (lf 14832378013)) (node (lf 4362543157) (lf 131956831289446) (lf 4362543157) (lf 4362543157)) (lf 7583965257) (lf 61030211084363))) (node (node (node (lf 319495) (lf 131407411994831) (lf 319495) (lf 319495)) (node (lf 88859811120685952419553286) (lf 1187847) (lf 88859811120685952419553286) (lf 88859811120685952419553286)) (lf 140200551833775) (lf 119311441764553)) (node (node (lf 12013756563) (lf 2072701) (lf 12013756563) (lf 12013756563)) (node (lf 15906218155) (lf 17046839422) (lf 15906218155) (lf 15906218155)) (lf 8412670172896167501956) (lf 105785658223678075989245982)) (node (node (lf 3246879176145877778440) (lf 3211535) (lf 3246879176145877778440) (lf 3246879176145877778440)) (node (lf 103916265447603) (lf 16912449594) (lf 103916265447603) (lf 103916265447603)) (lf 119860593524939) (lf 127008828350631)) (node (node (lf 10805829783) (lf 3178845) (lf 10805829783) (lf 10805829783)) (lf 101716973658265) (lf 1744981) (lf 68727060930667))) (node (node (node (lf 368669) (lf 508967238281003056) (lf 368669) (lf 368669)) (node (lf 3837174995301750325284) (lf 13422878792) (lf 3837174995301750325284) (lf 3837174995301750325284)) (lf 292768064398032928) (lf 122610245066955)) (node (node (lf 117108257235091) (lf 8523735103) (lf 117108257235091) (lf 117108257235091)) (node (lf 11879702699) (lf 98967321215016) (lf 11879702699) (lf 11879702699)) (lf 127008023060679) (lf 6241787937)) (node (node (lf 7969822186296669536392) (lf 3195163) (lf 7969822186296669536392) (lf 7969822186296669536392)) (node (lf 34638307581975) (lf 126457259802696) (lf 34638307581975) (lf 34638307581975)) (lf 14027432133) (lf 7584161895)) (node (node (lf 2214830105) (lf 3252619) (lf 2214830105) (lf 2214830105)) (lf 68723839311931) (lf 972894631594852500) (lf 132507057873125))) (node (node (node (lf 9961593105864873607174) (lf 132506789224625) (lf 9961593105864873607174) (lf 9961593105864873607174)) (node (lf 128105521225897) (lf 16912539772) (lf 128105521225897) (lf 128105521225897)) (lf 141300197695665) (lf 8389369941)) (node (node (lf 47832447000599) (lf 1153061708849987774) (lf 47832447000599) (lf 47832447000599)) (node (lf 62125695672361) (lf 105565196386356) (lf 62125695672361) (lf 62125695672361)) (lf 3837319128084159954952) (lf 486445941139210276)) (node (node (lf 86871888846994) (lf 3326247) (lf 86871888846994) (lf 86871888846994)) (node (lf 9076653869361651925158) (lf 128657222615126) (lf 9076653869361651925158) (lf 9076653869361651925158)) (lf 14966989007) (lf 132506789404901)) (node (node (lf 29139809902627) (lf 10200743941) (lf 29139809902627) (lf 29139809902627)) (lf 139101174472877) (lf 135804250415255) (lf 8855504637150434525356)))) (node (node (node (node (lf 1089541) (lf 110621361578709332567638062) (lf 1089541) (lf 1089541)) (node (lf 25841275035683) (lf 15301640197) (lf 25841275035683) (lf 25841275035683)) (lf 34638576148511) (lf 48934106505241)) (node (node (lf 1204243) (lf 1144050110474928310) (lf 1204243) (lf 1204243)) (node (lf 3288703019) (lf 14630920282) (lf 3288703019) (lf 3288703019)) (lf 55531042054213) (lf 8523604059)) (node (node (lf 7896026205551489900678) (lf 3178761) (lf 7896026205551489900678) (lf 7896026205551489900678)) (node (lf 8855301943827363070096) (lf 131953610063926) (lf 8855301943827363070096) (lf 8855301943827363070096)) (lf 8560226109437932765320) (lf 60480052314150)) (node (node (lf 8117414157133615939732) (lf 3293509) (lf 8117414157133615939732) (lf 8117414157133615939732)) (node (lf 35737953443865) (lf 138554169589866) (lf 35737953443865) (lf 35737953443865)) (lf 132505178579145) (lf 130307900334283))) (node (node (node (lf 1368199) (lf 140203773452495) (lf 1368199) (lf 1368199)) (node (lf 127005875314855) (lf 10201653272) (lf 127005875314855) (lf 127005875314855)) (lf 1144019871287656606) (lf 119311374647496)) (node (node (lf 29138736029715) (lf 68726725247036) (lf 29138736029715) (lf 29138736029715)) (node (lf 12684992677) (lf 10201022488) (lf 12684992677) (lf 12684992677)) (lf 47834058006599) (lf 140202699612367)) (node (node (lf 119307280507029) (lf 3326223) (lf 119307280507029) (lf 119307280507029)) (node (lf 103915996995733) (lf 117660629778496) (lf 103915996995733) (lf 103915996995733)) (lf 5167996997) (lf 135805189808295)) (node (node (lf 12819095707) (lf 3244383) (lf 12819095707) (lf 12819095707)) (lf 833265998702641304) (lf 48384216432660) (lf 59930565189709))) (node (node (node (lf 1286289) (lf 132507192107241) (lf 1286289) (lf 1286289)) (node (lf 97318121824421) (lf 14362402902) (lf 97318121824421) (lf 97318121824421)) (lf 106115691421857) (lf 999920078253867162)) (node (node (lf 99516339658901) (lf 141304358953199) (lf 99516339658901) (lf 99516339658901)) (node (lf 11745452199) (lf 109962437656616) (lf 11745452199) (lf 11745452199)) (lf 1035945575462789254) (lf 51682952740896)) (node (node (lf 17044376608787) (lf 3211553) (lf 17044376608787) (lf 17044376608787)) (node (lf 279253966913847318) (lf 139651399532616) (lf 279253966913847318) (lf 279253966913847318)) (lf 15906480325) (lf 7047274537)) (node (node (lf 106113677910173) (lf 3219847) (lf 106113677910173) (lf 106113677910173)) (lf 35738221977645) (lf 52232641372183) (lf 139104127639781))) (node (node (node (lf 1302663) (lf 9445818464107209818288) (lf 1302663) (lf 1302663)) (node (lf 8560118009301034123428) (lf 11275477032) (lf 8560118009301034123428) (lf 8560118009301034123428)) (lf 9445602264933595545776) (lf 105181121517887267174711324)) (node (node (lf 47832447049751) (lf 141304359002353) (lf 47832447049751) (lf 47832447049751)) (node (lf 91882494582086001678942224) (lf 119858847760436) (lf 91882494582086001678942224) (lf 91882494582086001678942224)) (lf 110514274869385) (lf 130307497681093)) (node (node (lf 2214830101) (lf 3309867) (lf 2214830101) (lf 2214830101)) (node (lf 9076653868811560468630) (lf 125358956118106) (lf 9076653868811560468630) (lf 9076653868811560468630)) (lf 16040714443) (lf 132506789404841)) (node (node (lf 55528894275619) (lf 12080021509) (lf 55528894275619) (lf 55528894275619)) (lf 864795044384964764) (lf 135804116066455) (lf 1957999)))) (node (node (node (node (lf 565253) (lf 132507192090831) (lf 565253) (lf 565253)) (node (lf 56628003282983) (lf 15704342533) (lf 56628003282983) (lf 56628003282983)) (lf 96111964126363120197550110) (lf 5973385241)) (node (node (lf 14295127719955) (lf 1024059) (lf 14295127719955) (lf 14295127719955)) (node (lf 7315267629) (lf 15436226662) (lf 7315267629) (lf 7315267629)) (lf 117111747322053) (lf 6376054815)) (node (node (lf 13745439023113) (lf 3326217) (lf 13745439023113) (lf 13745439023113)) (node (lf 100067639189650) (lf 13422362682) (lf 100067639189650) (lf 100067639189650)) (lf 1663051) (lf 135805726957799)) (node (node (lf 4228128799) (lf 3227975) (lf 4228128799) (lf 4228128799)) (node (lf 106115288719541) (lf 139654889193596) (lf 106115288719541) (lf 106115288719541)) (lf 1080978823225868432) (lf 129207851638955))) (node (node (node (lf 79790579942186610048679940) (lf 9372026984762097385646) (lf 79790579942186610048679940) (lf 79790579942186610048679940)) (node (lf 1035927981531652230) (lf 12080701492) (lf 1035927981531652230) (lf 1035927981531652230)) (lf 35738356260913) (lf 1794139)) (node (node (lf 46732801122323) (lf 139104127525053) (lf 46732801122323) (lf 46732801122323)) (node (lf 1433647) (lf 117657945423896) (lf 1433647) (lf 1433647)) (lf 56630151012419) (lf 1144036915530088654)) (node (node (lf 88520954912905) (lf 3277077) (lf 88520954912905) (lf 88520954912905)) (node (lf 103915996881045) (lf 128655746220096) (lf 103915996881045) (lf 103915996881045)) (lf 7315529805) (lf 9076843046387410583718)) (node (node (lf 14966841503) (lf 3178861) (lf 14966841503) (lf 14966841503)) (lf 4228358203) (lf 121510330785941) (lf 62129722662957))) (node (node (node (lf 1417349) (lf 132507192074449) (lf 1417349) (lf 1417349)) (node (lf 101716705222823) (lf 15301927012) (lf 101716705222823) (lf 101716705222823)) (lf 141300197744825) (lf 1810525)) (node (node (lf 6641530511650192507012) (lf 141304358887615) (lf 6641530511650192507012) (lf 6641530511650192507012)) (node (lf 16040452263) (lf 125355600674856) (lf 16040452263) (lf 16040452263)) (lf 48933166964805) (lf 15772475619)) (node (node (lf 50031738707987) (lf 3195173) (lf 50031738707987) (lf 50031738707987)) (node (lf 105015777091735) (lf 126458065109076) (lf 105015777091735) (lf 105015777091735)) (lf 5436465223) (lf 62129454227497)) (node (node (lf 864779649745649808) (lf 57349) (lf 864779649745649808) (lf 864779649745649808)) (lf 68723839311901) (lf 423386749323493398) (lf 139104127639725))) (node (node (node (lf 1695903) (lf 2023635) (lf 1695903) (lf 1695903)) (node (lf 8560118009301034107016) (lf 12215001142) (lf 8560118009301034107016) (lf 8560118009301034107016)) (lf 9445602263833815416992) (lf 139103053766861)) (node (node (lf 87421443301523) (lf 141304291885296) (lf 87421443301523) (lf 87421443301523)) (node (lf 132503030849709) (lf 131953475846196) (lf 132503030849709) (lf 132503030849709)) (lf 128107668906183) (lf 130307497435301)) (node (node (lf 6241361941) (lf 3309873) (lf 6241361941) (lf 6241361941)) (node (lf 3825655861) (lf 138553095848026) (lf 3825655861) (lf 3825655861)) (lf 8781650092566125297862) (lf 128108474212521)) (node (node (lf 55528894341157) (lf 475141) (lf 55528894341157) (lf 55528894341157)) (lf 1135011022027194524) (lf 9076770979996205891734) (lf 62129856929839))))) (node (node (node (node (node (lf 286739) (lf 69826572574767) (lf 286739) (lf 286739)) (node (lf 125906229469349) (lf 13422862408) (lf 125906229469349) (lf 125906229469349)) (lf 69823350956091) (lf 48934106603593)) (node (node (lf 270353) (lf 135255098540210) (lf 270353) (lf 270353)) (node (lf 10994736874783114616866) (lf 13422362641) (lf 10994736874783114616866) (lf 10994736874783114616866)) (lf 46734143692867) (lf 995415378645057692)) (node (node (lf 118209782161559) (lf 3195139) (lf 118209782161559) (lf 118209782161559)) (node (lf 132503030833321) (lf 109963377180726) (lf 132503030833321) (lf 132503030833321)) (lf 128107668906181) (lf 1062977070777794724)) (node (node (lf 14832345243) (lf 3244351) (lf 14832345243) (lf 14832345243)) (node (lf 3825655833) (lf 138553766936676) (lf 3825655833) (lf 3825655833)) (lf 5436448841) (lf 1080992019110232232))) (node (node (node (lf 1105927) (lf 140203907735759) (lf 1105927) (lf 1105927)) (node (lf 56628540203047) (lf 16912523388) (lf 56628540203047) (lf 56628540203047)) (lf 140200686117047) (lf 5973286937)) (node (node (lf 10403111059) (lf 876603) (lf 10403111059) (lf 10403111059)) (node (lf 11879686315) (lf 16912449553) (lf 11879686315) (lf 11879686315)) (lf 1026932878649892996) (lf 52232909938719)) (node (node (lf 3246771085906328846344) (lf 3293453) (lf 3246771085906328846344) (lf 3246771085906328846344)) (node (lf 30789882642452) (lf 15435874362) (lf 30789882642452) (lf 30789882642452)) (lf 129206509478091) (lf 128108608413863)) (node (node (lf 6375858207) (lf 3178833) (lf 6375858207) (lf 6375858207)) (lf 101717107875993) (lf 14430134419) (lf 1071985919098699946))) (node (node (node (lf 7379382255801213173892) (lf 62129856716849) (lf 7379382255801213173892) (lf 7379382255801213173892)) (node (lf 57727649128487) (lf 12885426183) (lf 57727649128487) (lf 57727649128487)) (lf 292768064666533936) (lf 122610379350171)) (node (node (lf 83417800140907063963435012) (lf 139104060407996) (lf 83417800140907063963435012) (lf 83417800140907063963435012)) (node (lf 4228243495) (lf 131951596797976) (lf 4228243495) (lf 4228243495)) (lf 98531217821735768159698950) (lf 6376104017)) (node (node (lf 6789122479188201341064) (lf 3277079) (lf 6789122479188201341064) (lf 6789122479188201341064)) (node (lf 846776247694688404) (lf 117661166649416) (lf 846776247694688404) (lf 846776247694688404)) (lf 13758980293) (lf 7047274597)) (node (node (lf 2214846489) (lf 3285391) (lf 2214846489) (lf 2214846489)) (lf 35738222026805) (lf 990910679573217476) (lf 110016382146554406048989228))) (node (node (node (lf 918828892453732484) (lf 141303419347121) (lf 918828892453732484) (lf 918828892453732484)) (node (lf 128104984289445) (lf 16107044871) (lf 128104984289445) (lf 128104984289445)) (lf 106115557105825) (lf 51133398294605)) (node (node (lf 47830433718291) (lf 140203773386943) (lf 47830433718291) (lf 47830433718291)) (node (lf 62125695688745) (lf 139649252048936) (lf 62125695688745) (lf 62125695688745)) (lf 3837319128084159971396) (lf 59380608049188)) (node (node (lf 120407194837147) (lf 3211559) (lf 120407194837147) (lf 120407194837147)) (node (lf 105015642742935) (lf 119861129461846) (lf 105015642742935) (lf 105015642742935)) (lf 7449862223) (lf 7584161833)) (node (node (lf 23092294615075) (lf 1187845) (lf 23092294615075) (lf 23092294615075)) (lf 106115557138605) (lf 122610110881943) (lf 139104396091565)))) (node (node (node (node (lf 1204357) (lf 69826438291535) (lf 1204357) (lf 1204357)) (node (lf 1026919682362613892) (lf 14362386518) (lf 1026919682362613892) (lf 1026919682362613892)) (lf 69823350956079) (lf 729175)) (node (node (lf 1319057) (lf 16577781975) (lf 1319057) (lf 1319057)) (node (lf 15704883371) (lf 14362001425) (lf 15704883371) (lf 15704883371)) (lf 55531042021443) (lf 1826911)) (node (node (lf 118209782210711) (lf 3260675) (lf 118209782210711) (lf 118209782210711)) (node (lf 8855234388183685070992) (lf 125356540198966) (lf 8855234388183685070992) (lf 8855234388183685070992)) (lf 128107668906121) (lf 60480119693350)) (node (node (lf 12684861589) (lf 3178821) (lf 12684861589) (lf 12684861589)) (node (lf 31339638497305) (lf 138553901154406) (lf 31339638497305) (lf 31339638497305)) (lf 101553901283135817486237712) (lf 495455339819909162))) (node (node (node (lf 581639) (lf 131407411994799) (lf 581639) (lf 581639)) (node (lf 88859811120685952352403462) (lf 1105937) (lf 88859811120685952352403462) (lf 88859811120685952352403462)) (lf 140200551833759) (lf 119311441764505)) (node (node (lf 14161240211) (lf 8389501021) (lf 14161240211) (lf 14161240211)) (node (lf 11879686309) (lf 92369177608216) (lf 11879686309) (lf 11879686309)) (lf 1630279) (lf 122610245099727)) (node (node (lf 3246879176145877762056) (lf 3244303) (lf 3246879176145877762056) (lf 3246879176145877762056)) (node (lf 101716973740197) (lf 17046683706) (lf 101716973740197) (lf 101716973740197)) (lf 128656686547147) (lf 135805726941383)) (node (node (lf 12819112095) (lf 3277149) (lf 12819112095) (lf 12819112095)) (lf 106115288604825) (lf 51132995510293) (lf 62129722712141))) (node (node (node (lf 630813) (lf 508967238280806448) (lf 630813) (lf 630813)) (node (lf 3837174991453258285064) (lf 14227767303) (lf 3837174991453258285064) (lf 3837174991453258285064)) (lf 292766964886405152) (lf 122610245001371)) (node (node (lf 99516339626131) (lf 8523604031) (lf 99516339626131) (lf 99516339626131)) (node (lf 11879702695) (lf 100066832859176) (lf 11879702695) (lf 11879702695)) (lf 127008023109831) (lf 51683221241936)) (node (node (lf 7969822190145161576584) (lf 3244315) (lf 7969822190145161576584) (lf 7969822190145161576584)) (node (lf 34088619008038) (lf 128656283091016) (lf 34088619008038) (lf 34088619008038)) (lf 14832771277) (lf 62129454243913)) (node (node (lf 4362346525) (lf 3162491) (lf 4362346525) (lf 4362346525)) (lf 33539064504365) (lf 990909030104334484) (lf 139104396091627))) (node (node (node (lf 1302673) (lf 9445818464107210014928) (lf 1302673) (lf 1302673)) (node (lf 128104984289417) (lf 17046683655) (lf 128104984289417) (lf 128104984289417)) (lf 141300197695649) (lf 6241820701)) (node (node (lf 30238650327059) (lf 1153061708313116862) (lf 30238650327059) (lf 30238650327059)) (node (lf 62126769446957) (lf 109963242962996) (lf 62126769446957) (lf 62126769446957)) (lf 114912455614661) (lf 130307766132963)) (node (node (lf 119857371906203) (lf 3162411) (lf 119857371906203) (lf 119857371906203)) (node (lf 9076653869361651925142) (lf 131955757547606) (lf 9076653869361651925142) (lf 9076653869361651925142)) (lf 16040730831) (lf 128108608659657)) (node (node (lf 55528088969251) (lf 10201636888) (lf 55528088969251) (lf 55528088969251)) (lf 139101174472861) (lf 122609976631447) (lf 9298240007368015970476)))) (node (node (node (node (lf 73733) (lf 110621361574202983892762670) (lf 73733) (lf 73733)) (node (lf 30239321546787) (lf 15301910628) (lf 30239321546787) (lf 30239321546787)) (lf 69823216705591) (lf 5973401625)) (node (node (lf 1543675923) (lf 1040509) (lf 1543675923) (lf 1543675923)) (node (lf 3020251173) (lf 15301640209) (lf 3020251173) (lf 3020251173)) (lf 55531042086981) (lf 6376087583)) (node (node (lf 7896026205551422750854) (lf 3211529) (lf 7896026205551422750854) (lf 7896026205551422750854)) (node (lf 12282405043) (lf 138550679928886) (lf 12282405043) (lf 12282405043)) (lf 8560262138234951729288) (lf 131407277777123)) (node (node (lf 1302559) (lf 3342661) (lf 1302559) (lf 1302559)) (node (lf 4362543145) (lf 139653681234026) (lf 4362543145) (lf 4362543145)) (lf 941365585509941392) (lf 130307900137643))) (node (node (node (lf 1630343) (lf 140203773452463) (lf 1630343) (lf 1630343)) (node (lf 127005875364007) (lf 11274616839) (lf 127005875364007) (lf 127005875364007)) (lf 1144019871287591070) (lf 119311374647448)) (node (node (lf 46730922074131) (lf 141304224653533) (lf 46730922074131) (lf 46730922074131)) (node (lf 15906218149) (lf 105563317338136) (lf 15906218149) (lf 15906218149)) (lf 56630151028807) (lf 140202699612319)) (node (node (lf 119307817394327) (lf 3178773) (lf 119307817394327) (lf 119307817394327)) (node (lf 99517816152213) (lf 119859653066816) (lf 99517816152213) (lf 99517816152213)) (lf 7315497035) (lf 9076870068535266394310)) (node (node (lf 14966579355) (lf 3277151) (lf 14966579355) (lf 14966579355)) (lf 864792845495894168) (lf 414379549934518292) (lf 59930565189677))) (node (node (node (lf 1417361) (lf 141303419363565) (lf 1417361) (lf 1417361)) (node (lf 101716168335525) (lf 14630469639) (lf 101716168335525) (lf 101716168335525)) (lf 141300197744829) (lf 999920078253801626)) (node (node (lf 117108525703317) (lf 141304358953183) (lf 117108525703317) (lf 117108525703317)) (node (lf 12819226795) (lf 116559507521576) (lf 12819226795) (lf 12819226795)) (lf 1035945575865442438) (lf 50583441113120)) (node (node (lf 32437673631771) (lf 3244321) (lf 32437673631771) (lf 32437673631771)) (node (lf 34088551759894) (lf 117661971955796) (lf 34088551759894) (lf 34088551759894)) (lf 15906611405) (lf 57731273269289)) (node (node (lf 106113677910169) (lf 3277179) (lf 106113677910169) (lf 106113677910169)) (lf 35738221977629) (lf 51682952798278) (lf 130307900350669))) (node (node (node (lf 1433735) (lf 9445818464106941382832) (lf 1433735) (lf 1433735)) (node (lf 8560081976655523119240) (lf 12080021521) (lf 8560081976655523119240) (lf 8560081976655523119240)) (lf 9445602264933595545760) (lf 121510733455565)) (node (node (lf 84022336846697872777953286) (lf 141304359002305) (lf 84022336846697872777953286) (lf 84022336846697872777953286)) (node (lf 91882494649641645491191824) (lf 125356405981236) (lf 91882494649641645491191824) (lf 91882494649641645491191824)) (lf 119311039013063) (lf 130307766132933)) (node (node (lf 4093911069) (lf 3178801) (lf 4093911069) (lf 4093911069)) (node (lf 1515577) (lf 126458467762266) (lf 1515577) (lf 1515577)) (lf 14966972615) (lf 128108608430249)) (node (node (lf 29140078370853) (lf 12080685108) (lf 29140078370853) (lf 29140078370853)) (lf 1135012671898681516) (lf 9076798002144061571270) (lf 62129856929895)))) (node (node (node (node (lf 1122437) (lf 132507192090799) (lf 1122437) (lf 1122437)) (node (lf 56628540153895) (lf 15704563818) (lf 56628540153895) (lf 56628540153895)) (lf 96114251527134608856825886) (lf 5973385289)) (node (node (lf 10134659219) (lf 1040491) (lf 10134659219) (lf 10134659219)) (node (lf 4094009381) (lf 15704342545) (lf 4094009381) (lf 4094009381)) (lf 125907840344261) (lf 8523604047)) (node (node (lf 31337759301653) (lf 3178765) (lf 31337759301653) (lf 31337759301653)) (node (lf 1482805) (lf 14227767354) (lf 1482805) (lf 1482805)) (lf 12175256455500821782594) (lf 131407277777095)) (node (node (lf 6375612447) (lf 3342663) (lf 6375612447) (lf 6375612447)) (lf 101717107974313) (lf 14430150867) (lf 1071986469458690250))) (node (node (node (lf 79791760533807327459983364) (lf 9372022478413690945710) (lf 79791760533807327459983364) (lf 79791760533807327459983364)) (node (lf 1384489) (lf 12214255623) (lf 1384489) (lf 1384489)) (lf 35738356260897) (lf 6376104027)) (node (node (lf 29139004497941) (lf 140754468831452) (lf 29139004497941) (lf 29139004497941)) (node (lf 3288719403) (lf 119856968712216) (lf 3288719403) (lf 3288719403)) (lf 56630687883331) (lf 1004422578034032798)) (node (node (lf 119307280490633) (lf 3326229) (lf 119307280490633) (lf 119307280490633)) (node (lf 6936804533563976614036) (lf 131954281152576) (lf 6936804533563976614036) (lf 6936804533563976614036)) (lf 6241755205) (lf 9076870068535266164902)) (node (node (lf 8191210140627843104918) (lf 3195245) (lf 8191210140627843104918) (lf 8191210140627843104918)) (lf 4094124075) (lf 121510599237829) (lf 68727060930637))) (node (node (node (lf 1679493) (lf 141303419347177) (lf 1679493) (lf 1679493)) (node (lf 128104984289447) (lf 15435874311) (lf 128104984289447) (lf 128104984289447)) (lf 106115691323553) (lf 6241869909)) (node (node (lf 7822122132367603810436) (lf 141304358756543) (lf 7822122132367603810436) (lf 7822122132367603810436)) (node (lf 16040583343) (lf 126455112319016) (lf 16040583343) (lf 16040583343)) (lf 40136939708425) (lf 128658297356515)) (node (node (lf 10404224882845128286226) (lf 3227941) (lf 10404224882845128286226) (lf 10404224882845128286226)) (node (lf 101717107859607) (lf 128657088397396) (lf 101717107859607) (lf 101717107859607)) (lf 6376005711) (lf 7047258185)) (node (node (lf 864779649745617040) (lf 1105925) (lf 864779649745617040) (lf 864779649745617040)) (lf 68723570810909) (lf 119311441748167) (lf 139104396091621))) (node (node (node (lf 1695919) (lf 2023603) (lf 1695919) (lf 1695919)) (node (lf 1400875) (lf 475153) (lf 1400875) (lf 1400875)) (lf 4765294659) (lf 139103053766813)) (node (node (lf 100615582834835) (lf 141304291786944) (lf 100615582834835) (lf 100615582834835)) (node (lf 106114751783081) (lf 138550545711156) (lf 106114751783081) (lf 106114751783081)) (lf 119310502125705) (lf 1062977070778040516)) (node (node (lf 6241624093) (lf 3326257) (lf 6241624093) (lf 6241624093)) (node (lf 35737953558569) (lf 139652607492186) (lf 35737953558569) (lf 35737953558569)) (lf 1712209) (lf 132506789159081)) (node (node (lf 88253503491431971867082756) (lf 1089594) (lf 88253503491431971867082756) (lf 88253503491431971867082756)) (lf 1564735) (lf 9076798002144061472918) (lf 69826572574823))))))
set_option maxRecDepth 524288 in
private def p2176902 : Prog := (q (q (q (q (q (q (ReplayFast.packedGroup 6 0xeb45008cdd13e132ae6558ced8c362822655ccab19da33ba67fc7430036005c1d083ab075a27e450089f104a6093c178821f14421db450c4cfd8c12322a67dc1c10b9a17442d0865d142233e634886d099c300144f680d901c6279c4ef80150b3e17f42fd85cd0b9613cc2bb855309a6129c3b88cef00920eac0a4818d19c133de109834e99eb007400b875318811cb6300872d110d33ce00289ed01c603642cf814b0b9617ec0e0865d0d1e1b42678c2b500cd33be00289ed01c6279c4ef801501b2167c0a685cd0bfa13d40244ced800a27b407180d9029a010c675c6251409320600e801b190228543b086e899d3084c39c4c8193be00546744c6981c6007400c8c6918b23132634c0e31902084c6344ce989422eec2e64cdd8036005c3b38cdc995700144f683a113f20eb44f880e30036005c2cf8c590bfa18945028cab049d339e36e873699cb084c1b84ce38f52213a670c1b103b93376178825297ff07040a74005800a03b44fc8cdd07322ffc5004cdd800a03b44fc862901c6329c514888d0032005c66e8cd71401337e49889c7131133762138c851905336e6458a0899b3230c1e2832a992b0fcc1f88cd898fb1d345ec4bef8b42221a49ac6db110d00160718a0d000a0e4c1c3839913ea27e45008893190a27f45f78c6c800b2834071862918fa28046538a2917de24d400d8019002e0c9c09789f50336321400289f8926b222c6544005941a31f45008119003a006c00c8017064e16d409789f51412329c5148c951432001449a88f91441325663d8a1513fa227464a8a24994319e44634c7d8032005c66b4c598eaa1dac62c48f187523282002ca0d0b3e07044f389df002a286449a8a2118ae2814002804713e20ea4185877508f609ec21488f0800b1dac61b8c810436001249accd5126a31f263cc3a918f133663f2806699af07440974c5998b2286266ac01d002e1d946674935803a005c25784cd126a2812647c21f191d24d63b284e8922701b4489893499a7113442386d499a3163436a4ccf8b1a13b2666c7e100cd332e1c3812e99931a7c4694cc789421bfa658c7e51961331644684271909330e3ff870c998312e43884cbf846a1ce265ec6b9197720d44744cb9899a1cda65bc2db010132d6257870c9967004c06980b0992b0fac64a4cb18fce019a38ac8090e2932be24e85c6995b25dc4a5c9d1129532ae266821f143125364ea894c97ff2ffc2138ca99452329e45189fc97ff2ffc652ca25113a27f25ffc9e713be27f445188a7115228a450e8a11111a23dc47588ed10662ffa651c3eb11853286185847a993f0cf43824c9d846a286264dc74d0e1d32663578c978a56196a5f7c9e713be222c214842b13fa020444e88a70d72289450e88f717de23a264ac9e7002a23dc46188c10d021a0c649c7eb00cd324641088ea991f1d546404c8d8d0222fa645c01d003216d2644c59f0bf9321e18b8886990b0c5c1ce836e990731c44fa4c818036005c1274c7f8d66180263ecc3d140931ee3a38c6498f30c2c23e48f193ce277c47886b90d760202478c9e713be18042678733010210ac4784c778fea1ce263ac32713e931ce1f6806698e3006c00c832698df0c5c1cf837098db228c5144c6b8752081c13a4c69803a005c6288a0509d212bc39e86d918cf2854632c01d00361ba2631c6b10c01318625b870c98bf277c00a8c5d8636004a4b4c9cd12d1316e47b88be98b3281462bc4cd18793156250851a800b279400e8017000a2774036892f121a267426384e898a71f544604c51911e007400c8c4f899a30f4626c5b51411312e26085d70ace1c32624c4af0bad311e266873c988b24bc621c9cd1339310625c84e8987f1a8c26085d6987b167c31685fc9877208443b4c37803a005c61b4c3987d611f261bc4e90aba13b261ac3d3064530ce2a98066986312543744c2f87ce019a60fc549183d30b608d835098571c0c38085550fc6019a614c7030e0215542524c218af23082613c8370af20202612c8190f4d308e0f4834698430b7c0404c1f8a9622fa60ec82711ea23a260dc0f501e62f3a60cc92b00d9305e3d58c158fee212a609c0b30b6530460f48322981f07a43824c0d8152221a605c0b3064d30260768350980f087c1a74c058aae1e7a601c8c111aa221a600c0b100252ffe35b86b501012ff644486dd110d2fee4758bf990f61e7a5fbc0bd0b652f8e00681fd17c52fd62d4801297e719f40334bf18f421e9c15c854b00cd2fbe419883101012fb64968beb80a62426484892097d31fdc3874be7920600325f2c00d17c7014c4818be193a2247a5efc7590dcd2f7649589d1134d2f6e2a5852e97b312e43864bd78fba1f6c0334bd58a561ad43294bd3910621fc5df4bd1899a17da5e7c225044e2f36006806d120e27544964bcb925a01b25e4c231010202340478a73178f0e9c0a74bc5895e1c425e1c5a700252f0608385fc977f08d439e4bbd8632004a5ddc5a300252ee606c85cc976f2be43a68afc975f2e9c5d48baf040e2ed65828bb3872e2b3a5d8cb5d0e9a2d825d7cba9070a0e0c1038ad2975b180c5d185c709422eae3078625168d2ea61bb8341174f2e9c582838d15d12e9e1be838315d92e965d28b810e9a2e125d2c7470eb22e325d1c61b0c1e2d5a5d0c16d001e019a5cfc0210142060c0b6806f00cd) (ReplayFast.packedGroup 6 0x27c40338bf387de230a5e4c8bf11820fb44f84bc3871e00ec097476396a21d8c5714bbb8b4a196c3298601014e19fc0b64a058bf613dc30049f18cfe2fca4f2c8270b2621da4efc42711d908be0718bc314022eec4f8822f072227d41c289f9198a32a24eec3eb06850bde2658736845f320c4ef8a0d17922eec4f88c4d140a1dac5e1804b13ca006c00b800313ba093c1298cf5186e335416082f712ee2414495896500da03d41174c4d800a27b44ef8a0d19fa282431980d9177632044f84bc99a02277e5e48a05177627c43b589df18992f2600289ed0c622f2450489df19152f265dd89f1179227d41c88c7097932f0c5008bbb000a27b41d58cee93bf33ac5e18a01177627c407189e713be2f241c2839113f227d46428425084602042648c3d19d92f266768c69000a27b40718c57143231ac63889f913ea0e8466d4bc3977627c41cb801700362f0c502876b049e084c0718c4f13ea2f2462889f9062e0dc2628c00513da00544ef89e717762f0c02480e313e228143b58c51141a184c1cb8cfd1412313c4fa80d91792051c0e0801b002e094c1788a21003a13a42578cf51432093c109834d18b211243a083c511060d0a5e4cbc9177627c45e18a0518a228343098c4f13ea006c1cb876b002e094c1788a21003a13a425784ed0afe33d450c82e3049e084c00289ed18b21cfc43a8cff194d31466288bbb13e22f0c502876b189b00144f680e3003a006400b84e9095e3134644c62f191131466758bc3978627d45dd89f1189f0e5c6384bc3977627c400289ed1786322c66e4bc39a0231445dd89f1072e038c00e80191786336c6278a1899b72eec4f8875519b52f0e628800513da18c45dd89f1072e038c4ef801518d2336c50c84cd178617f2670c7730e71336e5dd89f101c6006c00b8c6b13f20c5c66d837098a32eec4f8800513da31445068cfd19bb282431980d9190131664108ca898a300144f683a113f22eec4f8839701c6337462c8c6b18a2286266dc213049d31665dd89f101c6316466d4cdd800a27b41d089f9177627c41cb80e318d231ac50c8c5719d931ae5dd89f10036005c10f824e98d32eec4f880e318b233b25ddc0e319ba0ddc63489f5071a28041be89f913fa31ac5028bbb141a184c6814cdd990631a600289ed075a2eec5068c6b140a33f450480d9003a006c6348a150ebe1ba2634c9df002a081c5de834498bf10042244bbb800a27b45dd86030c5e336a5ddcc6b140a038c3128cdd177627d4670837d13f231a462f85fc99c3320c5ddcbbb141231ac502862519152eee66e800513da038c4f389df002a03645dd814b0b9617342fd818d0aa606c403381dd04060f9c1a44cdd800a27b41bb83ad190531ae00289ed19ba31aa655c30b08e931ae6558a0d193a31ac4fa800513da010c0718ce119f532ae63589f5000a27b402180e313ce277c00a86311a0a053c0a681891a1603842d385fd0bf613240d880811a1a28046838caa9a1b279c071800513da18c40218d05029e05340c4801518d6342c07085a70bf606c421d81dc9a17038c00289ed008618c46828cfb99f60532684c9f91a0f0df46384d0598d627d4670c01b00320ddc1934c6b800a27b46358cdd8c0618cc66d4ca78f521bb450a4c6b98d6283400289ed075a010c071814d01b2327667e8a0898db186c2da4c6b800a27b40718043075a18c40a680d91412186c6454c6993be00545e14c5f895e31a450c823518be0dc25e4cbc91412329c6454c698ea633825e4cc6906ee00144f680e319ba329c6348377000a27b40718bc9141a31ac3198a05193a27d41c6837d19ea28044fc8a19046a31b44fe4c9d800a27b46358633140a2f245068ca701c634144fc8c6f19ea3272682cc690706280400289ed18d618cc5028ca719aa288447c8ca899c3007400b84e898d72f245068ca718d20ddc0718c6b13ea0e341be8a0113f227f46708a051a0733d450c823518db0dcc2138c6c99c331a46358ce113e931ae1bb800513da038c4f389df002a03645dd814b0b9a172c0c6855300ce080c1a4834508d60c5c500838313f12f265e48c6b13e92f26071800513da18bc2cf85fd0bf615dc634837713be0e341be8a0113f22f240a58cfb819a33ce4ef801500252f260d88463179133861be89f9071a28041bb800513da038c021814f18be118c1b74c6b81c600144f6862f0b3e17f42fd857718d20ddc4f389df002a0364670814d029617342e58043036206342a9808103ba134c2538471046631aa653cced194e340266ec9f1070a0e441cb89f913ea280418b8c8501b2115c1a14ca78c0631a41bb8ca713e20e4467789f4995727e42118bc997920dca653c0e30c0631a41bb800513da277c00a8625140a010c0a68c75819a004a634c01b003231a463a4ca590461cda647c7a90dfd31a600289ed003a006463486030b6a28243198a05194e33546478a2898d300144f680e313ce277c00e8019002a32ac2da8a0901b231a45068ca7145232940a6814b038233ec66e8a05009233d45dd8a190b9619742a9818d00ce335436b8203144215fc1a48821060e0ae43ba887299bb00144f684a1008628544f8876118c9329666e8c8f944223d46524c69803a32ac00c85b5141200144f68ce119e60e841d689f913e2323c6348a18995732ac680c60f1419337600289ed0756)) (q (ReplayFast.packedGroup 6 0x121425085c5095e17cc2668a9902922a745d28a730c521c3437288430d9d0ca67098aa50cba24343478e29151218b432e868f1c262a94486805500b21ac434587431c522a2453e859f18ea29cc70d8629150a1b3c36888f70b0a162c0e681c7120a12bc2f984f3099a173405983290efa32cc1da4329953a1d0c51689e70122023c0418a990f060ea43888a79044e0ca403681fd17d9241653e888b0b3e28b44f38093011a020c0378a31187a144c676848509422a646b186e515421ef44218bfd00a62a7448f870f120a089c60c4c758cba1a3c7098aa5121a38a4544888b146227ac63a8c3d1c5704040094c75811e023451889eb0be631d40a44e298b1a18943674e278f52230270bc0b31c2d38961ff884d0fea23aa711c0d3068d38861db8344996732cc4864e1f9ae6221a659c6b10b3e01bc02a8d7302de28c44f58cb29c3b023c046837707060e6453e8a73020e18bc0a74e1b8c52376a70cc3b101b20eda70bc4850b9938560fd86e69a8335045504e138d622a5402a80590d1623d4708cdc1114a2a82486c05900aa243470486b10d0d383e0fd86e89c1b024c0488877116e21ca705c07100ae1f5436d828d0f4938267018aac9c0f1ea43724e05899a2a72701c8a315013116622806c9c0318746ed4dff81860c9a6fec21f0e1d37ee30c8df98b1a1b3a6fbc1fb064520fe3e7883e9beb023c0468107074a053a6f9c6231a0937c636e879e9bdf2a546f6c8a1155930e6048808f06ee0e0c61c8a849bd729cc6f4c107029d379e02c80550d192436039806f121a1b126e7c897155130060ba86d0921b01bc03986bf0c8a18f45468a911b9e28c44f58c010c6a18dc5de8a3113d6243462e8a7c921b0464441808f011a28c44f58013121a02a40518146921b0d2c302868f0cba024c046807100ae2a04146890d0bae16c425784850a2a1d0c4538aa10f4e1fd44158a9d1bcb0894387490d94fa29e43028a2d13ce024c04680830bb2175c2d885b3012e03d4257847f090a031400685151206242c482890d12a6253c4b981611bca10ec0e986d09bcb29f453c837d150a0ec420083c70efe1ddc1a7844707862a9454e8227114e0bbc1434dd380ae27ac1054c019ba601bc03986bf0c8e1a3c32e8c009bc7050409d80b098032a345488605146227ac2ec85b301c602cc6004de1946227ac0094ddf862e1b644434ddd90ee21e441087df153a1d1c54c4dd59502374644e8aa89b9f2a3454886091baa1a3c32e807300de1b146e88a851b9e29cc6e285b314fa030c6628a789b9f1824047808d1b9d3746304808f011a37446edc1d10da1376617882509baf12bc2894dd581c62a34548868f1b95374e02c80550c861a1a6e8ca731b9f304c0a44dcd878e2a02305c60b1a09372e30485d89b93038c2ec4dc7811e02340378a31029205441ae80ab022d371607685d89b8719142964dc18126024440d87cf10e936fe178884c9b7b12542d84dbb895e14526dcc7ab0dcd36de3fa88e89acf359c0974db58ebe30c26d9c4850b6936c61958daf878a231a6d6c1a50da936ae0e386d49a2702440468377070e344a6d4c65f0b65369e32e85b29b4b07446684da39a562ab26d0c52f0cb5367e47a88c098c7222c6314d9d91ea22fa6cdc6df110d366629786589b2f03b45394d958b1a212a6c9c58d10a5364620b8a809b1f20243874d8d873a11f26c5c65d0b9d3626200834f1b0f09042234d8589261b926c1c489096213a26c0c353048604aa6bfc0ed1ad935f6047808d00de28c406c8345028e0c6418b81169af719bc2d94d798cba35de24285ce9aeb1ea44634d73946227ac5de4d71843e1c426b7c0b30b6935b620083508f6b1ed424b86e49ad72a246b4c4950b69359e0e88a849acb0f141a04d638f5635863ac86e48397072c05f81289abf0f5c1924d5d87fe0dd26adc00d12ce241e4ea89069ab307442274155839e03cc0aa869d081606a26abc1cf1aab2fb40364d5386ee0d4a6a8c29910a52f860298be112c9353e049809100b2015c4108c3b0fe221ca6a6c29f0532113a6a5c0ed06a535262058d4781ea0d426a2c1c9081611326a1cd3504e5341e048808f071a0df46838a849a83229454a4d3f817e0c9269ec5b1151934ee06185b49a37346c5504d39878e112269bca2d13ce020c07280e9179d34d6109870e9a670e34698c3c7064534be0f487a90dcd34b660d8a7c9a57227c5504c3b8126024447a8c3a9a531eac6874d278d36175a692c65f0b61348e3bb87369a431a3c32a4d1f923e014a68ec1fb1861346e4538a809a331c3454e4d17913e2ab268ac27714e9344e13d823514f934463bb839b14e9343e3af8cfa97cf24145f34d0d953a342e25c85d69a0f340453e4d05818616ca681c75915493406213847a99ff030c1924cfb892a1b9264cc5a5193126864e889a087f3151c25543f787f201841fb4cf58b421952646c8fb19de31cc3f28c8c99df230c460868319610ca6193832906ee0f1423e4ced81520442675c3a319bb08d413d4c7387de31ca66dc5510a9a1bfa654c3a306d9329e60f852c994b23a4476842b184132062678ca498d7154c2524c698aa612aa3b1c76318d22b543ae8b4a98d31da43ad8adc98b3015c02c80930fe221e23b1c763170930de5e487e90fd630da628ca1b142e313e36c8702989b2f243f387e5186f) (ReplayFast.packedGroup 6 0x38ae4f58a311d0238aa741ccc3153938ae53e8c75155a27ac5188e83070e38ac5394e8394fa038c1a88d9114f9391e0808de098eb197419484e30b4a19e454685bb111638742fd80e318ea041c53e8ded1c0b2a141c183511bdf10045404ded91ee23b472d8e1298eb038c445861b0b4a01bc518807300b229cc6598a7d022233b41c380a70cb614bc63a8a8511ee384c4764c75895e222c0e886d70b1a2a242668a9d110e1e6438688f3108e1a2e1ff844c8b7b1fdc55045bb8eca381454444e380aa016434384e3152a0ca4049808f011a19743458ded154a228455685bb15221a443078e291c8e2a2453985d70bb212bc0718c748b770ca454a84e30b76228455689eb146201642cf888b0bf616f454e8bd1094e37ba2dec32909c62a542dd8a990d1637b455288a1155a167c70e84af111617ec3ac89eb14621c343fa88f311d223dc54285bd1d0304340094bd1911e2f4273fc1fb064d346647a88211a313846049808d146201cc26b85189bdb1a2c54a8ded114238445564ded8d1637b454a4e7d863a221a706c09301221fd440488750f9e2a8241fc093012201c40398e0d107e21e26fcc60d1bf139ee0a48a729cf3024c04887a90f6621cc40c8aa08b7716ec3454e778076093a73ac03b09d1394624284e89a1b1bcc44345bb952a34342dd8aa51bdb23d46f645bb952a16ec5448e511bd93816049808d0e861d3470285189ca3138c54a83290126023402a89eb1462016434384a10a2612bc7288a911cd71a4430785d69ca31284445859f0bf637be2e6809f002516ee68685bb09c62a54194805500b219746f788f70d0e2a143128e6b1116167c47985fb1ca229cc08385bc9a1b16ec2718a950652015402c865d1a1a1a1a62ac093011a3152686cded012602347318a910d22183c6868a89094239ce62485129ce31834737c4b91a83163427345bb9a82302c55287f509c6024c046807100aa01cc02c85bb0f521f5441d88390d0e39c47378a890ede146a738c4a1151239be7248d949ccf0ddc0a88a72981701c403986db0db220e22ddca950b7637b25dec61f0b6116ee271805900aa0ca43438bbd18162a744448a950cba16ec37f876f0e3e2a247338e6a8b77138c02c805506521a1c5de8c0b153a222454a89eb1462197425085bb1512221c73585fb0152004a735ca910d223432605c05500b21a1c0398d4100e21c2441e8aa509c62a541948a310cba39ac5448c0b09a616ec70e8a911cdb1a447144e1d911617da605ca89154a1bfc382878703d2081c53c8e290d222a44445859f1c3a302c2e64e6b8126023402b89eb09421bfc38285130efa082c4f58a3100e6135c009888b0b3e39a618c8886977b27ac518860f0c4a2a44544888b0b3e128444386ff0e0a2ef43be8dd29a832a546a0881b1bd9399e2cf85f69ccb1b6410387710e05398e44588e89cc3180c6de4e5f8ee21bfa72ec35118360d3a72dc3771a0e30e661c8a78925f24bc0364e598972176a72bc75317b139563b686fe9c9b02cc71ec0e3028d1a2e71e8a9489c7180c54a832900aa016432e86870d16138c317863315222a2434888a1155a343671485d7154a12e447a8d0d153a346644488e889c7138c68c4d0d90423432725c7df1b3d377604980910e86377268cc8a1155a29cc2dc83290cba346455286031c8e2a44316888b1512180470e8e490b1a12bc72886d709d623b40e8812107fe2a147228e4c9a3322845568a730b72180c194865d11ea391c548862d11162a2430088e91c9212bc3fa88211a31391e3488dc50da229f40e8888d1c95138e6f6860306521974723862d0c5e17b45448a731c3a394447484e3153a394e4158d1a9ca323d447b8aa5150a16340e886d689c7392453980e311da23a41ff87f51c9e391454281d10e1a1b5c271812c9c9f038c726c35114f938765f68e1d14fa392e7228a849a270e6c6898a749c931d0c3a98765153a30ec5524e4795221a4454880e30c061762722c8f713bd390e048808f07fe100423d8a849c831a442ec4dc78b1a1b5a2deca7d07060ffc19485bd1b8e2a4471c85fa9b8f1974049808f011a183c3488e1b0bb2175c7148a7301c612bc63a8a888b7b19742de859f1b8e2a4453986911c352f462cf8bd09c7f144c5444e3d91362aa271dc4850b6138e6071835097eb28c44f58bf49c6f1ee43724e35911617ea719c1e90dcd365e6cb83509c5f38bc53a4c7598ea0522718c3fd08e538be6758a9c9c5b23843cf432986523752709c3ff06a1382e44e8a80921b087c1a9432986522434039806f0cf21afa6f5c83d0f3d3406049808d0e861d8428d84a115312fb6047808d06ee0df41c38a7914e618bc06c815086530ca45f68aa9185b225c5564bed921a01cc03786790d850ca67098aa500aa0164358868b121a1a3c32e8091011e38a4544862d06522fb453e8d0114e6386c3148387150a23dc23e847b078a0fac1ff8a790da230b41924d01921a18b4049808f011a053c0a885f318eb17142894bed811e02344828a851c3637aa482c091011e23dc6804329921a19743478e13154a015402c86b10d1638a4544888b120a0ca45f68c75187a32ce0868de098eb1d0c552807300b212bc266852d153a1e0c7058aa118331fdc3864bed87460e9c5428e1b14e524167098aa50cba24343478093011e0234316851b0a32))) (q (q (ReplayFast.packedGroup 6 0x16c44818485092a29cc31b8a890a26146c257871f0e461ddc3b985b30bb6175c53a8aa5023603b408f869b14fa2ab472288f3150a0ffc6f64903953a16ec2718679151a174c5d1865d0b62121424b8495091e16cc490869b12062ab2490c0b31512046454e8a2d0126023c046808313ce175c2ec86cf0da212bc07180970aba066c0ba8515028e13143bb83771336267453a89d5139a248449c895700a6031c0e98a3183ee24b61ea832292070ca403880571112346c36e882b11d222dc60542818b76138c33c8a8d0ba62e8c54c8a2d0106279c32e87471d3218dc08c82810b62123c2d9870d18961c442ed85d70592306c04b869d107f01b407b8931138e251a140c5bb095e138c33c85d30cba2e8c74c86350c6e2a645468093011a20fc54285b1090a125c28a85b305022ab4481891f91ea3a72481c65d0b76138c33c85d317462a341948e990c6e18d4257883f150a2a643a385b1092e023404984850a2a16cc1408aad016612fc2608709145a024404189e7154a1e0c48185d90d3a24b43878213146238e413981e90dce1ef4029891f13a224ac03682e910a21b2c6964e39945a020c4f383a7075a29f453c80bd179d34b61098747145a0244046808313ce09cc0f486e70f7a2124029891f13a224ac03682c7044e11342258a7d071a0f1471c8a78946302cc516808f011a020c4f58a3113ce031405d8a79179e0eb453e814701fe004a496c0b30e8e28b4048808f011a020c4f387f5100601b449689d5124234b436b8843108e1b9c0f48e4f00a605ec062844f14f20ddc1c1814704e629f41b283449c9f07a4048808f011a353414f83770706112c0a3827314fa0ffc1b488f29a5b020c4f386cb039e014c3de82ef10a5240e05984e30b7612fc26086790ba62e8c516808f011a020c4f3865d01c6175404b81470da20ddc1d381c914fa2f3c6f7834e850302cc54c84bf098204643a38709145a023c046808313ce1a6c2ec86cf0da2038c04b81c9039e051c1408aa50f061ffc1d38d2d0e1d0a0626c8a2d0106279c420877f0b1e29d44d389a913a22754481892b124224e4006806d00a6031c10c81f50502079a41fc4e30cf216ec2e9865d17463a6431a86370e122a34049808f011a393c556869b0b62176424280e30a2a16cc0598147074a0ebc53e883f0f05393e38480930122023c04688f71d3616cc74f85b10166121428a8783075e11ec0a3890507fe393a74fc8f71d3b370468d4e9b91ee0ddc72d890514f93a6654c8a8d0e12174c049808d146201cc2d88485092a2a2426b85129d2f084c3884e958f523a4e17888529c7f024c04684af097238fa748c7450dc938e618b83429c1b20ac4744ded85e211326f3c74b1c1d2f463168bd09b230ffc71c4c3981a60d0a2ddca910b76382241fcaad09c619e4546861b153a28b404189e70cba23ec6c8883f1c1a30e43a188d30d421a7c386870f0b6616c423f8097179d30e61a8837d187132ce1be835098170a343d045bb8b762a94271832900de01cc02c888b1baa23d46e08ddd1a32398c54e87f50e1a12bc2978bba8e5b0e0c1a84729814e36822ddc4e30b7619e46ea45bb8b76180c516808f011a020c4f3865d151a1cb453e8729111e17b44458a9d155a1d343ff8d9111a61a8434f870d0e1e16c42d9847f01662f3c04b80b706a229cc1bb81468e531cb42718de710820ca4038806f00e601646598c0b1bda2a8444f8aad0a5e10c45dd88f71cc61ca441c4ded9816379c3968cb3108201c403786dd0db62e9421c80710dba2a7427185a5065201bc6f68601095e1c343fa88e91d1f23dc2184ded94fa0ca4038806f01c637b42184c0b89c6379c6598841065201bc7018aad11e61fd46058a990eb2346c36e8799153a32d45dd4cb389c6169465988870652138c2d2860101523782721c20704e5374e20b8e4308022ab447b8a849967138c6f38a8d0b76180c2d2832913d601cc02c84af196613342528a890eca163444384e7092a2a6470f8e8d0cb614bc3ea86ff0e0a1dc46e94e8d80de0154745c0ad02d932ce39684e31bce16ec2d28329110e2a743a684af146201cc269863109fa29f4048808d0e221c34109821f0fea1ffc53a8aad04f609dc73188f7065e0eca396c4e31bce16ec2d283290cba224c3968cb31d093a2606185b69d0b31744434cb3953a1d3444989eb146232cc4418a9d1126180c5188073095e17ac388870d09a6084c3ff863106e20dd45568a7306ee0ffc7228a8503a21b5c709c84708991cb644984e30b4a0ca403980591c26317439688870cb61b742974e83892a139a62ec9eb14623172396c1071126169474188870e5a1b641b88a9906ee0e941d083a715022a1453c8a75078e37da741c06f00aa0c6c0b64e1389c616ec19489eb146218ec2668e129d03229c5504e1391261694659ce810c0116ee27183290b7616944498cb30bf531d62c68bed8fea212a2ddcc751552138c1948e830b762a742d2888f14fa226455086dd17da0df470f8a7897db2264550888f01c629f4616882b1c2516ee53e8e8301c631d455485bb09c616941948e850bee225c5568bed196a1fd4709ce1311e52fb602a805917da1a32743c3af08e53a1663a8e2b9c562aa2741cc751552138c2d283290bf638ae4458c2c98eb16ec27185a5065231d45568e2b0bf217ec257888f1d05) (ReplayFast.packedGroup 6 0x28ba4edca1f13b5276650389d893af27dc4eb49d593de27524e9ca1b13a5274650b89d0939b27cc4e649c793fe271a4dcca13137102064f58080931b27a44c64031803e00c2013c9e1004d29160118ef493c70b347a94049803e0122022c01f0089011e00f8046807f021401f403d810a00f2020c085008100fe014803e807b00a401e404180520102040c9e3010100460088080802729a40094a4194aa004a51eca49002528e65208012946b29b40094a2f94e2004a4edca6500252766526801293af28f400949d5946a004a4e9ca610025274652e8012939b28e400949c7948a004a4dcca5900252636517801280ef01dc009407580ea004a01bc037002500d601a8012806300c40094027804e004a03cc079002500ce019801280a72634029400d931a00324bfc98d12fd258e4c68962929326344a4496d931a25b248ec98d123924fe4c6893e80db26e40364925938e2492488c9c71221243e4e3890e92f7271c4bd491b938e246a485c9cd1215257e4e6895e928b27344a2493b939a24ea48cc9cd1231273e4ea89ce937f27544df49a393aa268a4b8c9d512e125764ea895c9273275449c493393a224ca4b7c9d112dd25964e88964928327444a048ab93ae22aa4e7c9d3115524ce4e788aa9263276c455492993b222aa036c93300d92496498806c80a724a402949239246014a488c92500a50036488800c921f243c006490b921600327afc38718113bde3ff8ef69d7b184c75e4f5d8e9233ea60dc02b18352f3e0168bce9d6f00dc75b4ecd815a3b32394c5a90e51329601b8ca4989b23ec6264f358db63cd24abc7df12ad072e1c581ca98b3024462c4c7d8fee31f27adc7451d8532464448c909d8322447604ea3874a3a8a6efc8911bbd3d663a58e149bbb23d46ee4d0786ee341a66ac62519a9309e01b8c2681f300ac07c4c258dba309217ac08905e9074e04381d28193006406442f381120bca0ffc01b03fd080600d820081f700ac07d40f7805603da115c02d045508a60168228845b00b411644c3805e130a263c02f098d131601784c48937007424d4499803a126201fc017007d00f600b803c8b1f022c2c74041802e0102063c019018d3d4e0488f529d3f024c74f4dc191ea3702635c02518d539164468e4498d300946344ced806633b262bc88f18ad166e049859a89af00dc26b44d1806e134226ac03709a9134e01b84d2895300942544049806201222cec0930b39165e04985968b33024c2cc40dd8042037206fc02101bd038601080e0861f0244187430d81220c32189c09106250c56048831483bf023c0ef4045806201120f0c08f03c1011e018804683b7023c0ed4c21806e3082088c0330221044e0198112822b00cc08a4239806a08e208bc033022d129601284a48623024418841dd811e077211ec035047908ee01a823a8957009425544a7804a129a256c025095908460118210841b008c106420f8046083a105c02304153c1e0108f069eaf151c29743f9804a0fe27aac6171b893d4e15383109ea307441c584489e9f010c0a74f4d8a56194a7a5c4cf0e813d26295879e9e8f21c42b788789e8b33dc39c4f438a561b74416879e9e8314ac2be4f3f8086054279ec4af0e7932064478c809973223c65c4f3b911e221a79cc2050e013cde24f87069e6b1f5c3cf85470dfd3cce3e887d300cd3cc65eb88c0925724ac0364f2f8afe1b52796c70b069d3cae0e086d69e530b2c164834e9e4f05f4192492780a626e44934f258f521c12791c66316b13c86438855110ed3c7e24284e69e3b06c423d4f1b81da0dec1a94f19869a04a278bc2131e2b038c1a94cdf99be01b2483c907001926564dc899492130bcc029890912f1264e4e689929e2706cc32d4f1185860b041a74f0f878a3c360598324932327544c84f0b890a1b92784c7ab16bd3c1e050818301c13c1602181469e0712bc39b4f018cba1b4277fc7b90dcd3bf641588f29df71ea43834ef9913e2d7a767cecf16c93bde400880300da337c20f4bdd8b1e2f740364ef5855208422fcc87d0bf130461e28c109de712143744ef1914a2d7a777c6b111e53bb63878eeb85c63b56109827294a3294476a4ee98b4a221a773c89b16b13b962578eda9dc72f645a24ee196be3b7e44c8b629dbb121476dc57f0a253b6642681e905c609ca76bc25f08f53b5650580129da71a6c2ec4ed1893e1bfa767c89716c53336036892b12291f8e3f18ccc9d9b02bc6cd4ecb85e63b26036892b12ed26664e889989d8f2134762c2410dcd3b0e3ff870e9d8308d41b64ebf8eba36fa21ac06300c21fb2219c6530572061460f806686e710d403d843286d70dcc43f836a997f224465f4ebd8972177275dc0ed0bb9185607686150bb53ae60e881289d6f13442b5857910e53ad6341868100cd3ace34c86d51d6315742eb4eaf88ca115c1b64ead80c601941fa4eab8f5a212a754c6050b613a9e3a387109d4b0d141a0818f01bd3a8e212810306dd30a66148ea1804a1c0a74fc5510b2d3a76200834e9d3312545a44cb7806a32da727c301105221da71cc021004a17326f6c6191b7934b621786bb11d93256297865692572744495499d8042063c6584957942e325457b4921804200942e7490390422a92391c11f1ba90a066e7811f95320a0419484e3153a16ec33c8a8d0ba62e8c049808d0cba)) (q (ReplayFast.packedGroup 6 0x438636c8cc6a1bf06340a841a1820e224c1b7409b8342026c0b050dd8346067409650db834e1a645e550d98e961ba286bc911135d435600889cca1a73fe406450238ce2408a868c94101ed433e04b85d8a19b160c36a50cb9126041c1b7836b063600d2002c019002e001409550c98a52165a863c4a10e0d40de4499036a18b041c0a650c38942171a860c32303ee07b45f250bf8136176285ec1f717d542ee0ce86d0a0cf3e4c83350b99296347a85bc5650bad42d63e18be4a14324ac8508bcaa0cf419c859c8a31601414e33c88bf118616848298432a163125c6aa50af95fa1ffc57c50ad918623043f589f0a157074455850a98c3624ac5e5904d0b6616c424b848f1a3e02ec48350a78ee632e2852c1f92147186c4958bcb209a16cc06080b72143347c8408906a0cf419c84fc8a3173942768268df2a1371b6c380509392562f2c497890b1a3e41348405067a0ce3f9c45188a715ce2e5c8498acb071e030c1928327078a07ec6298b88a133031405e8d1f12462f9c48c90978432425601f824ea127228c4538b9715ce186c8498b4314ca34cc5c481e90faa1b6c45f87050cba38ea849c8a315ce0e4430d81f720d604645568aab14de28a451588a7186e2e247dd81fb1bee1b9c61886e9064e0f141df84970b5e123c05e8d1f00a6248c5f389c31232079c3e4803f042e094c58c82e310920e9436b81c108f942461e38f50a11f2d0c2008b18a11b090c388508b8636284a844c891020e18c426685fca10f0b14164824ca107186c841508592562f2c68f904d092e16da841c92b125e2f2c68f904d21022fdc4855081891616c27f1c3511e523f8c07c5035912640d283fcdc9028d41f636e87a0a0f7125437650798ffe2cea83bca170faa1f7c50f87f9144541d633f8bf28497212c125884ea0e7213442582e71f8d41c63ae86e6a0df0f1c836c1c9089141ae1e89069818a0c92833cfe71146229c5738b9d16ca2e5c33c88c3117e3fd41e287d5071237dc5c45065802200d2831c6db0fb21c12830c03b09d9417e3dd858b109541763ea8d2aa0b707ec376505387de31cc60f85550cb2414c2e7505980a626c433a5057819224ec4974433918622fc21986549fdb3f9433e867f1fd941562b98f56a0a702847cf50518faa314c6088704a09f206439b504d8cde19ac5f5504b872207da824c65f1be5411e3359022a08b163431386cea0871f2402989c29783224c5e050418b1a40fe3fc884aa07b2a6c52f8d54a077074409650398cba1b3a26ec4dd09b61b3a70bc6e91c2e0c9a81bc59f0c5e40d608385faa067074c36b5031843a08645e6502f816640b61e38324a05724ac4c750298c5e171a813c7eb1181409633090238b0e1b3a810c485203f1c0c37f82b7041540763ef886e99b7336c2cb501b85e2111a80cc10706dd07de1e781f70645405e4cc898ea02b0bc452a50118faa404475a88bea0272e4c2c68b4ea0231fac36d88c105561e843d28575194d403e4d08d1ea01b160c6aa500b85e20e242235009882e0d42803cdc5162940163ea86fea0071c0438187a90fbe12845cd8b5520031d9c7ffc2f11b253ff6441836e9ff70f141914ff99276248a7fbc5431a3d3fd65158aad172e3fbc5a14ff38b1a13aa7f8c08b010e1b527f7cfe50d061a047f6cbd718e6230254aca95002226e27f5c49b001a265a7f4c48f09893f9e45188a916fd3f9645f88c307de2f5a7f1c945125d3f860e98fdf922225627eec66b1fb7125c2d84fd995ea1a445794fd796b21a445ab4fd59faa0e5c1c68acc9fab2b4c1c88aec9fa73f4c1c2839115d13f4e566837d159d29961e38a649fa3228c4508b229f9f3f3c34a869b16cd3f3e5b9869116fd3f3614587a29f9715b42bb85189f9310041e684469f8f162c2c28d549f8b140c28388729f8722644ed4fc181b60fa41a14fbf9f7e2b3c1cd8ab29f7f0e1c1c28aae9f7b01cc03786c29f772e243b08ae69f7306c40ed4fb78fc6019c25187049f6b3ccc3cf4fb380fe15cc7d8c7a714b20a327d7c7730e6d3eb644e889916513eae03a80790d7d3ea601b80330bf93e9e0dd81148b3715b42cd4fa5958e3a4c5574fa38aee135a7d0c407082e2c127cfc1b702d93e1e7c38b930f662e12750c0231d413e762c6803b09d53e6e2bd883d1f3301ec36246c1804600841a246bd8d8201f435e4f9780f201d43624f9590b6217c3cf4f93913a3e4644b8b2e9f1f06ec0894f8d8c4a18a455c4f8b8376045a7c4c20d06910126046804886ff0dfc5678381155d0dfe1ca837f15653e1e3d687b917053e16007831c9f070b54146805700213e065878f6115d13dfe55f80ed16193df62e681910b8d3dee18c85a3110d3d4e19486771ea53de6086836e9eef226c7bac89d16453dce307862915793dc63078a389edf198c4dc4ef586323bd27b6c7390e8213f43c44f6b863a00cc01a836a9ed3018c0b64f67804600841a44f65806e00d43a04f638f3e29643f94f6183f630d27a9c6450cf629640334ef581a629c61a28343056a0832536c5a10a521914534c4a70b8d29961c48df694c310041bf844694bb2c1c18d89d894b31e7c15687a694ab07441ca844e949b0aa41054a4988020dfc6034a4183f21b9a303c6071a1528f63a28cc28027288c0094a39941e290251aca03147928be4fd8a38944f289c51a4a139456) (q (ReplayFast.packedGroup 6 0xc92617cfc1185d3ec64418fb0a347206439c51a1872237da8cfc021004a17428cec4850b8d39562518e54a337022c04284ed150d46660fd87610dcd465e04f80dca32b150437451938c5641828c8c30910e9463e0f28297050d46363ac8adca317030c0945189817a242a8c3c2b1061d46161c58cfea30713cc2534d69818635a28c0c57109a145fe0fd8db8a2fb12146b7517b805200b452d917983f6093a8bbc08b01122142649c7e9192545d636d87d50046009438251738b3e172a0aec0bd02ba02728b8c02f0056176a8b7c0531355440636c9100a2db1244333c6670b6145ae1e3901aa2d329945ba5167818639fa8b2c46306d5458e30285d6a2c319746d7515f872a07442264215842a42ca8aec5a522b318c481a514f84321c3a891c6dd0faa1dbc89187a0a28b171c881c547094d43d65208beaa1c7195488385cea1c3101c87550bd8ede438210ac89d042940ce25c84e697ff1eec3de8bad9232248a4acc5850b1607242018d54842b228c5ce8ae7155629bc514906707222eb45b2861b209643d45ff8b891f7607ec6fb8a65064e0efc5a180c3017a30c437386e911f6150424785af1736248c48889191216256401f81e704a6085442490331aef1b3c0cf86d697ff228c5ce8bad20ce35dc5ff4d8982a6196a5ffc8a3173a2eb45ff868f0dc22b9c5b2861b21ea412c1c88aad155629bc5148a2b20ce23fc5cd87671b12197445b88a71fce16cc6f985b1172e27c40598acb090a1b6c83181e9149a0c8c3d087a5077a1fd4845892713821f2c839869d034a2dcc1a890e31631422e2c58541109536265738b9b0ece1a3c37090f520962e745568aab14de28a451588a71fce2e5c3ea86db21fe0f1463985310a52249c3d2879f0cae270413f87f502a61f2c1e181a720e52ffe451906717fe35de47d87df168634cc0f48d89114e3f9c5cb867d1aed362647d8b431a6607a43ef88a7118e2e5c7568d778db61c14380877909492ffe5738b651aee186c87a904b07222ab451588ff17362ffc6c4865d0cbe453c5bf88b907da31cc4538b970db6400e2948dfb8f4a1e7c16c828c9b1310ec5658aab145237ec7ef86d10d9e2d540e0858b0c6224444ac81d3033a0d4458c83a5020e304c0a54bff91fe10ec5cd8ae716ca35dc565861b21ea412c1c88aad155628a45158b730bb2038c7ef865d114e2e5c3ea86db21fe0f14639846506462ffc0f48b55093e1c126bbd145078a37cc32e914e975b228c5738391173a419c6bb88fb16860f1c6fb8b891a662eb4347908b1596400c81b8d891631400e8a1868f11f62d0c1e38391064a02cc69981e90fbe2ab45158fcf0cf2194c32a85cf118e151c0c280670556416c47d8b43155a28ac36d8bf110b6400a845cb43078e2b9c1c88325016634cc08c862903a23d4452a83b907fe10041248b19025a038c85e889321160dba85ed1430d1e3f3c33c91030b9e128431c4bad91462b9c5ce90671aee23ec5a190bd1fce2b2c1c883c7175a18bc786cf0d22912eb62d083c7072219e45658df7171216b45378a2916e62eb4699832503da02cc86791490c662d548ad80c922b224da8adc1cf02fa1b428accbe722af12c42eb50bd87220f1c5558a6f145218a470d81d11a660c9436a844914aa02d429d84010806101412490bd025a250c5e58eb301f5453e87f905b914e2e5a6bbc8a315ce0e4483388ff173a416c6bb88a315962b9c8a78fe6a2ab12848a8514f87222ab4515914f0cf216841e28c73064a128c8a9c0b30b9d453e33c8aad1456231c3f487eb00ce035c0ec819502d2284a82dc8a315ce0e445ce905b1aef2e240fd832701663f9c2d08d76a0b7228c3148ae707222e6c3b38b9d20ce416c8a783c5117622e4191832503d202cc38288810b9d453e4518b9b1152453a8a8c59f0c5a171a8a7cae70ece18a482d8119173a2dfc2d086790b9e43fc46391070fd233d432c85730a5d453604b80f8a2671b643c3505b890a12848998b549aef19e46bb905aa29718bc2e551498b4219e42e551478a86212a8a2c38f19fd450e2cf85a11f9d45060458fc6a27f05340a7818903b944f61098f5aa2770c6c51a51398f3e44de45b8652a17b0e3c69f90bca0170f1c80551358ad61662899c58d20c144c61a88b16a25f3e7c32c512d878a0c92887d10f0ca544ae3e686fea25324ec064512785561e82892c705149a1e92891ca4d0e012ffe26c858d009218d45ff86d4a243162c367511f8b520c6c443511d8eda1b643ef87009fbf1b44367819b03a6162c7ef511b880e424288cc60d222f16346fc81790da944562c487af1095416e1c88df70ec2416c889c3c51ae944460db80b0a21f06dc32c510d83a624944ac510b8daa14ec3685109846e1d02883c18301420372882c02f00523fcc52551038b4219e449085c70b9633d432980b3030602840b68547064a01f403783c50a5e2f5c46351018ede32e287fc7d5118d3c9e1e88f26a1c7169444981070bf6180431885710092438c26950fd895e13aa871c107074a051c23190e2a1f71f543824d3f87a234fa87cc92b122a00f427550e39122438a87bc08b010e1b5a87ac39120d540ce7e39032a1e7160c25a84eaa1e303440ca50ef8a8a165a876c3cd21d7074422450e994f200444eb50e7a0621c3a872c60f16e5438e083836f06363daa791c66d1e45) (ReplayFast.packedGroup 6 0x499e20089c6a4cb27bc3178a38a4bb0ffc0078859002621fc4f080150d1e069c479914117d9496e5f581a517954786012802323c148d6464834b10b223f447f91d1246a0ddc1be8f6713ed48d6464885911fe23f4928800f002622140128021246a294471c85cf2436197471489d90c5a496c2ec8a0ea46b49441a588c910b223f447f91d124c616d42d9865d24ba285c87f9234a4c702f405b926193ee27bc92fc3ab1ecd497642c88c911fe003c24a89d924b60d4420bc417138d496e010801f001e038c07980e5147227bc318814908de053242cc00f10b2271a92cc1fd1259216642c9257914628aa92ac407138d47be007838d070647ba929c897145549460078885004a0084301861b249f1734528485990b2003c47a924d944e492e44e89c6a493003c32e866d248f24845284859801e2164922ca27247722744ff50b5913626e242cc859247621fc8f98a2b11d60d64474868f216a280c442805b00be49143588f85065a230c32e86871c3638e431789eea48b216491d887f23e628ac475835913f60ddc1ff834f04260d44474868f001e220c4f489e1002a283c07980f51ee2175c257874113a6089c11291c2a48722a44ff41238382038c010801f0c06048c0a489eea48310341a7523b801e48ec91fd225145548f619683f4a477206c91cca1f001e48be45389c6a16b2164007887f23e628ac9138829104e206c0408a1f085642d4476522790fe003c47488eb037a0ffc1ac9217085227ec1d5808113aa1ae47af8a0ea44b228c4e352239032429a905c3270dc616da83fc1cd0dad3a867508a1690b3003c83f8a2b2466003c42c8a5120fe28ac0128021110a173c33c91cf914226e283fd20b239e488c912920b239e485c501802500422214007885914a2173c32e8e390c0621fc02d801f104e23a434786b9239a283c70d907f13dd473e007887f11d623b441488271036020450f90b58d6e3c7645289b890b3482c43f91cf245e28ac85a921711d623b4414882710b23c740405217884e3e1285ad1cf245e28ac2d690b510fe016c02f8d9f117e474491384271c8a23ac41486870d6e020285ad239110600940118705142e48bc51591cf001e482c4eb805d00b6289c85a839106fa27cc517830b084e0ff423a50b5a42e003c4f489e1003e00540118323064a07ec0fa81fd017a03144f9830b242a1dfc3ba8273140e274c10984950e221b9425990b4a473003c90589d7078a2304918ca2707a6271a917c00f239e485c441805d003e008c918922f0ef60c2c3bf8775142e09cc50389d3042612546c7870f0dca276c3fa87a90f4248de16a828ca46b227c50f522f801e48ba919c897144d48c68e7800f242a48be464920b20ce271a90ac01f0046485290bc883003e008c3a18ea1142e1d8490b51cf801e482c4eb8a03239e48b61e389c6a457227c5155229899a286a913c05b00be307435a8686a44b02042168f84a44710bc7c251cf801e482c4eb8a03071a473c67f89d4a39f003c90589d7140647cc515838d10fe016c010801f2442488c51c9225028e47348e781dca44b21fc2f38105242623a2911ca0310fe016c010801f2446051c0718dcb0d1e23b41ff836306a227ea911c87f038211241ff91cd11d9488602d8021003e47d290fc0e3243b07040a3521b910a0094010800f0b9e19e434a89b8a417482c90cd1f31455485e4f99215861609f2908c7cd0e0948366e58a0ea417483418b89fb1ece0f1443f805b0042007c90892150d721aec040882911d610a450191cd070643ac4f781470bce482a90ad211001e21fc442888311da23a43fa88211052209c4e98081037217ec30084af09a613f47508a170e8e1c32908d20d001e0c5c4fd887f0042007c507921111da23a44148827010210ac0d781b91406051c1c18c0913a94846507920d062e27ec7b3887f00b6008400f800f1f1648447af89ef028e473422a88eb242720a44138080a4231a3c507800f0042007c0d88f71028e483e6e289d4a41b0c5c4fd89ff10fe0ffc20b8a2b11d6206c4538a1ea417016c010801f02a2053408281dca413017400f802304f209f41678310a40f1a3c902ce451455480e178824ca4030bc48ffc21f049947f647586bb0d7210a404050c58042007c86251fb85e229828fcc8ed145547de25c8c18a3eb05440a681ad03b947ce45189fea3e31f3c3cf5135804a007c02f8517226a146a8f7ca2f062e27da8f6c21f139947ae1b08740a3d306d432d51e78f72004a8f2cbf703fa07d406291e3892e123c5f251e18f521ee48efc705142d47763028dc4a3b722140ee81ab239a19528ecc5730cb1475e010801f03ae040c0a351d58042007c1b5814705ba075c04051d3836a10c28e8c00f07d60c728e7c1af11d947360d881dca39707740a347c58f8a0f6c45a51c983fa1b9a3ebc7d90fae019a3f8c06300c21fc2222c2e50596421c22281e9238f0f141a351c58eae1c4230ac4b90c29470e25f84c1179947061f883f300cd30ce46088bf07e20fcc6194cf1918222fc380819319e146fe34785d6a37b184434c8ebaa377081c38051b985e21d9c42851b7910246768ce86e4a36b0d448d3840b12552f8e0fa8be2a09f1b7482751b3805e2fac8d551b187a60c928d7c88b0d7220d447951ad836604428d5c5632353069c5e551a786a20b1c1a951a5816a))))) (q (q (q (ReplayFast.packedGroup 6 0x3a8442c8013250619748ed88532226111a8edc05b2506197421d800f24fa26e48ed8f8524ca282c4f4801524de41344a19251082e0d3c109835101c6057442c801313c2008400f802305c63c4417889f304ee4a1436a81c903a22f2c4f780f90292174c2eb863509821ddc50d5285a50619740078f8524ca282c4f4801524de413420b835124f23a8442c801313c206943648bcb0892159c1e28d7510954a0e0078f8524ca282c928926f082e0d44071834f02ba3a8442c8013110627a44f080250042007c00a80230dae1b3c0e0819f03a2073c4f78147250a3c44178844313e60eb44eb832303c642842b38699109603e43d4928312854a160078f851d422164009888313d227840128015004621444298f290ace1ea45e592838e0a2fac3dd8a16a4df105c0078f8510b2004c1779283088d49969289279110a0094010800f1c72173c33c865d13721b5c36781d10d22499220bc417145649e4196887f07fe49bc4765281a09a48fe06285b2a47b003c42c801313d2278400a82ef087a41a47e351ed90a2110436b5077a4f2231c3d4800f1d4221640098883004a008c50b90770e0643fc4258a1f0b1a27648f6876f1b1e274a20bc00f082d3c062478bcc865b003c91f8f8524f2003c42c80131106017401280231e021ea43828a170f56276c19688bf1b861e7c3d288330519370e02f8dc2865b49ec1e2834b247a280c7c2800f1106016c010801f00be236c8e6879f0ae614b44ff831d0d6e1ac4200832d022e43ac0a389eea4f749e4441805f1182231c46d879f1b8715cc6e1523da4f24744913c8f711813e161a59279001e0ddc8f7837d146a27dc8e88f669e03003c1a58ea110b2004c4f0801524f63c041ff88e706a2489c5018f8524fe214c2268447033605dc94191409f0b0d2c47392271406003c1ff834f042649e442c801300ba016c00f802305c60bc44f982731f0a197491e88c29f0b007c011800f07fe0d3c10982e310b2004c17889f304e60d2c94089ef075a3e12940c68f06ca376a913d279242e47449138f669e0349ec007868f069649e47508859002621fc47587f5109a212c1719251250e4a0451a91d1250a230c0e08f00a503003c788885900260bbc9405285a50a49e2943d279001e491c0e081cf146a4a168e88478a48f22140079251248d49ee007868f24f2221447b8a0324a249ec0e792478da219743379246a4f7003c42c801324f223dc501927b05de4a0c9338446a507003c1e489c6a4f7003c42c80131d4249e447b8a0324fe494434792810d9e49f493d89b8a5034944007868f10b2004c4f489e1002a16142c591411a3e07248da86d101ea49f451c86b1137149fe1748f29109949f6442800f0cba197c923527ba4a2003c3478ea110b2004c44289e913c2005435b86b50d62020450782bd0bb2175c07a8fc710961b3c2b2865d179624848268a0aa4f3003c926527584660bfc17051f985c615fc429415d801e27fc91a800f02ba216400991f9145e0c5c4eb89ff110a0094010927514060f1c8d2832513de02f45288e390b9e18cc33c862f0cba281c4dc92779cda283a93ac00f24a247e4517831710fe486447b8e45242e1a3c93a88eb141e15ec2ec80e301ce27bc1d291d4a4eb27fc92b800f13fe1ac49355273906e0202935c8a913710d960078885004a00843018623249d05760ae860313d6016c02e805f001e47e4517837723de28d418b89d7072627bc8eb8ba1072227cc43f88850042007c011926b028e038c083836506c6283c13985d905fe1a3c348869b010226e4515865b0aea23ca935c15d0c060ddc00791ef146a47e4517831713ae0e4c4f791d7072227cc42c8013110a009401081c1026e3484040926b14a2173c319865d24e3371c503526b82ba180c4f5805b00ba017c00791f9145e0ddc8f78a35062e275c1c989ef23ae2e844428bf70cba197c4dc91d90ca93486118842306d505764f5805b00ba017c00791f9145e0ddc8f78a35062e275c1c989ef23ae2e844ff8885004a008400f85cd029a431450580e3141e02f47b8809d02ba16cc85f89b90cba34828fcc00f069647e41bb838306fa28d44fb8f6713fe474491ac89d144d47e6442800f23f203cc0728a3913de48d4528862f1c7148d68fc80e513de025c071923524d549b64dc88a1145549ae007834b00b6008400f92510b66197432f866d1372289c46183c523a20c948ed89f7065a051a91ac00f23f203944f780f31472025c071887f110a220c012805f004648d451592510b6616d432e865f0cda26e451386b10bf6180432986310ae214bc503849521f6285a931c89b144d47e6007887f110a4944935835106a60ffc938927313b2498c5288e390c5a283c2ec868f0d3647e2931c00f24d649441a8834b24da16cc4ff8401146a48ec93191d1144d49b6007834b0cba19b451388c323a249b2939c00f10b2004c928858d24e6282c24a8bbd0b6a197433680bd144e27dc651926ca4e70ffc928887f110a009401085cf0cba1b3c34788ed119e28aa938c00f10b2004c44180250046285c38191ed140e163444180250046285c38287a907fe003c7508859002621fc42587f511d6233451551ed801e1dbc3be91ed13a53a8600788590026220c3a187591d4149be47b926d940610044ff526b801e0d4491a8a2b2476289c47b92699406) (ReplayFast.packedGroup 6 0x574010802317430fac1a3495982ba0ddc1be88598d8227da20bc081106248e21b1c899144d0576750800f10b2004c441802500460d8c79289f302ba285c38187050efa1ea46ca8a0682bb003c0ae8a2f13fe0c5c4eb8ba1140634cc1e391ef06c63a8442c8013110a278400a81fd12b20ba420b884b0b1a27647c28449080a48f48a08a511a7e38e431989ee9f0b27a44f08015039e07247e34417801e0574517831713ae49444ff8ba1140634cc0fe895910b2004c20b865d0dc6212493285b114152566007815d145e0c5c4eb89ff1742280c1e391ef06c63a8442c801313d2278400a844f10a2111c0e789589e4b2e845018363001e0574517831713ae27fc75088590026220c012802305e229944268f25142d2e8620b865d24a2003c0ae8a2f062e275c93c8859110601740128023243223dc72292171fe61a3c36881c1174227346e18479078a22f48d091de9b870b4c1874ba1a4a2105c32e800f02ba28bc93c92191c8a1a3c36881c11b860c5c90b88f706c63a8442c8013110601740128023074611dc23d88bd05c60bfc382884d051a285c3d587a513b50d8e007815d145e27fc18b87f506c647bc5d08a3486c71fd4007815d145e0c5c1b18ff324310d8e007815d145e0c5c4eb89ff14060f1c1929257001e49440ae8a2f13fe0c5c4eb8a031a660f1c02e805b07ea1fd420b865d24f22164009887f11062784012801500463e144f7836311e623ac34788b722b61b3c368870524f6072450b8a1f03fa1ff48a04363801e0574517835906c53e167a88e1b07fe36b634788f2882f003c0ae8a2f13fe0c5c6d691ef146a105c5d0cff324ad105e20b89ef1b5a0ddc007815d145e47bc51a91d7062e275c1c889f3110a24845058ba10d1e15ec7b38d2101012e864f5805b00ba017c007815d145e105c4f7837723de28d48eb8ba124f22214722865524d936b620b89ef110a2484505800f02ba28bc18b927923e628ac6d68f671f0a1fd48e583a51c8a485c2bd91d4a397003c0ae8a2f13fe0c5c4eb88851242282c83592791d42216400989e100ba016c00a8a0307ea231c3d4884b109a0ba4177914120ef10148374f85801e057451789ff062e275c4428921141641ac20b89ef24f2017402d8ff307ea35d47c24ff3a4f221fc47b921711d53e16007815d145e27fc18b89d71d42216400989e1002a280c7c283a7139a0bc48b5904b10a6100c20291409f0b21fc02d8021003e0d8c0a391cd11e53d9e071810724190d8e007815d145e016c010801f06c536b68f98a2b001e057451789ff062e275c4428921141641ac20b89ef24f221fc02e805b0042007c3478e4507ea231c3d48dad0fea23cc1ac8363885e0d8c8e54dad801e0574517831713ae27fc93c868f1c8a280c1e38ea110b2004c425884d0d960ba4177925d0891105e44289211416003c0ae8a2f062e275c4ff92790726030c19283c5078e230c51a836591ee495a196c39319fd05760078f85082e0d444f5887f24f20cb48ed8a3501c622147b38a390c023294515815d033617ec30184af06ca0d3c7508859002633249388119024241dc3ff8a1b099a3fcc5034ca591ee32920aec32d001e3e1420b835101c621fc4428f67147217ec3018859002647444f78631140e33242c68dad02b933264028cc8a3a30464196800f1f0a105c1a880e310fe22147b38a390bf6180c300927910b2004c83b87ff14361334503863b0b1a486c36a5077801e3e1420b835101c60cb4442887f1ece28e430084af0bf649e475088d324361c34914863a82bb0cb40078f85082e0d44071887f110a3d9c51c85fb02ba3a8442c801313d227844f780f91fc618c44a38a07124a163478888509ecf0d9493c834b001e476c51a91d11f0a105c1a880e3069e0cb442c80130ba603d407689ef24be3d9c515924724e23dc483b527193de003c51a89e913c2008400f81c1221a051c10d83af13e5491e40286a911a541de196800f23b628d493c834b23a23e1420b835101da27bc92f8f671456275c07a83651d4222144f489e1002a491c32e8921118e282c3d48eb320ee1a6c37286e711a616bc0fe8f292109491e196800f23b628d493c834b23a23e1420b835101da27bc92f8f6714561a6c3684f67a4f221fc47b921711d90d967b3817702fe05ec9238a0b06ca283c930c6090b650d960078f85065a105c1a88f6702ee05fc0bd924706ca038c42c801310fe22142fd86310c0649c21b2c00f141627541b285b29ecf49e41a5800f23b628d48e88f85082e0d44071834f065a21fc4429277248e282c930832513ee3d9c1d483ab139a275410f8a1b01da28e43008365025e133401d8a06a4c303140609260a48f003c93c88590026221401280211c72173c33c86030cba26e492386d70d22163451c862d13b149de0078f85082e0d4493c8859002622140128021024605e40ba85b314a238e42e78679137207344f786330c5e49dc503528b889a05dc223528985d23ca442852878a7214ec2d85283a4fa11240bc81750b6549f60bf926f82f616ca8edd26f0876003c7c2841706a2038c1a7832d10b2004c43f888513c200548ed858d13b249f4941914101ea03a451c89ef250b18c42fd5283882e003c7c281cf08920f2c4e3527d8426017400f8023057a086c113831113e6286c3bb8276a3b7105c0078f8524f2)) (q (ReplayFast.packedGroup 6 0x212422752a593aa03b41aa52678496280c4fd800f24ce4a92955c7ad0f7247868f089db0db6285a952d2a52553092c501838313f54a9e24b8ff9018d4a964fd835101c6048c4fb824b14060574010801f001e008c1a383c5089207040a492a383a22752950c2f1253f16344284123801e048c4e3529d8976356c115529b87aa0c8c94cc299088d0a2619181e707aa0a22938c0bd0139371e02683d7064a113c0be8dc705e9497e1eb891b839e1122091c9fb0246283c92f89ef0496280c1bc89e913c2003c20083c72532294493886030c66281c22481cf03920c8c192834f06a2111c04b8241048e3c440648937127a24ac48d803d21e54a6694c92718496280c1e389fb0802497c4f783790042007c93852998496280c4fd8379078e0c8c0918a0f08020d3c0f182131a9241a430285ad13d2278400f8015001e008c31a844705c60a647888241210627cc34c82770bae1ddc26089d28247092c50189fb13fe10041e38d390382048a94bc81b12014a565d2870ca52718bc2cf85cca5231dd439c528f86f235b2946cbad007949ee31785b8a4f3248c4af82008247174c92f89ef13f6092c501837913d2008400f801506a2038c0a4862f14160c8c1928449088e048c14c8097039241344a180f88247092c50189fb06f211240e484470ba6497c4f7831f0042007c07181230292051c318862f0762281c505823f17ee03e44a18323069e257414c81e31b7a0802939c83524e549de16a87a09a930de46a4506987ae41a2123c2e30426007c0118743048e09dc4f946a98d5212d42eb5271889249c40e081489a730de42008d38a4e327ec1258a0306f2003c071926706a149b632e8920a4bf003c4fd831f049604641d98a0306f2007c011862903a2497c5139269069e113410982e304e627341788245043e288c0978a1b0186294490b926d1372197470d868f0d2a34645155269801e27ec1259268a4db003c90b89211372167c50792658d223d5292fc00f13f6092c50183d924ce3d4228fc00f0a3e3dba866c699219949763dc88b4a4a308e43a051df804a008c3a1875523bd46560bd843b13d2005415183e313064654493524f892614ec2735249804a008c3bd8706a48f030c3118da6a42f0094010920f8cf247f62d085cea3b7030c31189e9002a37cc2da817f0a7e47561f18f8b92222602792cc1b0bb132ae47d8caa92b31dc462745b98b3e38e22d5cf251415147e007866d24921684528424b8496486222dc4810a3d092e007924d13f62564125441798861312125c9fb0496105c8fe8a0f001e3e2c47b868f23aa21f447584290856020435a85ab1ee2483c010801f23b6230c2dc814d08b605228edc021003e11542288146a3ab003c125841723fa283c34789fb23aa27548ed8dc4a3fb23dc44591fca3ab003c75089d713f623dc20b868f0496232492383ff11d6222444591d513a63e8c5078f8b23b6493c90b8081057a10ec4f489e1004a007c00a805f001e17642eb8d0b01ea03cc1a684c113b2470c492806d1bca26244e4841f114e0f0440a81e7108207b40fa859913e6285c3be8514a42f003c75089d711ee1a3c4f489e100b6008400f801500be065c0eb86b70292051c2ec85d71a160ebc07989d9139a18cc34388c3078a0c8c4ff81ed242d493e00786b52485491e00788f7248e23ac214842b13fe020435a926aa48f1a3c4f489e1002a003c444888b13a6283c8ed834f06a2089c11280f501e6470c2eb4417849627ec010801f001e008c20b88ef07fe10a421588e91cc62224507811712b2274c11e834f06a2087c07689f313de0ebc139845f028d48f643e88e8a437130438650bb8d3a42ea906c0f50bb1105e007920c849727ec20b824b13ee003c215923d141e486c92388ed0d6e490e92189b8a48f0574010800f004622244ac834513a60ea41d589cd13aa087c6a5521ba43627da91ec9f70856222c35d921b11d90f86488898107c1486e0ae802100460d1423283468497003c20b842b049628e444586bb11da483647b9244a3e7180431684d2a3df226450f424b801e27ec20b807b003e008c125874318a2288c41089d3047a1d544f9830b04ed31463a1802500461d643a68c50a3bf313c50d51d5801e21ec44491d513a5092e00785d31ee20df421581970fea27a44f0805b002a017c1258a0b23de47cc906865d0d0e37cc5fb86b713de23b40eb888913a6379490d91df037d486e6f281d7032e27a44f08021003e005400781b3028e27fc1d789cd043e1c4c1a792178826470a906c00f00fa48ec51388bf13fe483493586b70ca5483602f87930a5d47ce0ae805b00be003c47b88d511b6289c34688871132276c3cc889b0ca626e28f7c42b001e21f42d586b711da474647b924c8497003c1be85d31ee2065c3fa8021003e47cc2d089b90d223d542ec91d113de038c51381d70292051c47b91ef0b7218cc1d78a1b117e230c50389cd10421ea41e280130646163412551f38fea38e48f78a1b105648e28f7cde523de27bc3198bd9140d47be00785d31ee20df44f489e1002a04640768dc50c72469c1a985db0d32136410f91c3125602d448a80410255477e07191a72386176a8edc0250042003c3018609249d475601280230e861d1c3818a16a3a3003c85a51cb8972281a7f9c75d22fd105e20b883324713c9631189d49d43) (q (ReplayFast.packedGroup 6 0x289c8ba91e0848f003c01280231a86091a87dc3c51406361e1ff90ea9a871b6c91c45e184760dd21b1c3ff13fe0f1c6c38d32848b003c2d589cd10b2477c09180250046091451185e11a8643ec43d86db0e1a1c3c50f83630e0e1de450384b3096e47448f7c42724554746109800f12b2275c091815d13d2278400a836d06ea0e9407189d5007604ac09680b5038e40c21b1c00f0fbe0d8a87dc00f048a288c0128023048f1c1490882469a8709145118123004a008c3fa8d430e0a1c0c908885f143e2024515888d24cd350e3fa812310f61b6c50f88091456314647c92668bc3003c7b88603024616e4505862313de0e948624245848a180c00785ab139a477c012801f12ae47445158d430e1a15fc25784e10a262762122c00f0b5627344ac89d718a2477c091815d12ae28ac21391d11a861c34387857f04260db41ba83a5048a1b6c50f8899114a289c4dc8e450d623e3a122c00f13aa038c2d589cd043a12bc8ef8859229e2104384815d13d22784012801f002a008c3828703110e1ea43c3884d0a2609142f0812b141e044c05a90faa3a3048c4ab8a2b084e003c62887f523a223aa87dc1972385350e00785ab139a21644ac89d723be212c42887a92556289c47b870f118209047fd4c51824622344ab8a2a92b3048c0ae802100460e741a2485982ba0ddc1c8885892af003c44f889713b645d451345ab82460094007802312b2274c4ab8a35074649a40098c5123de1df450385ab1a86283c25c8c7d13b61b6c8ba8705144e1ea487d91cb911a494a87dc1230746007c01192491ddb3a5c1394d43a3de1df4503800f12b2274c091815d1126167c2c68eed110d16ae091800f12ae28d41d19269002631448f7877d02ba282c2d586351126350c083907b86de38f621392189a87048c0078957146a0e8c934801318a247bc3be8a0b0c7616aa2f7ce3d0bb516ae007895913a6255c51a85ab24d2004c62881230746008400f85ef13de43140a68a0f01c643ec8e585da8bdf003c4ab8a3524d2004c62885ab02460e8c83d89d712b2274c87d8a070bde283c6828c7d13b645d428f8a268bdf048c0078957146a0e8c4ac89d324d2004c62890fb140e47bc0ae80250046224c2c68eed0e0a1ea46a187f50ffe28ac213888711e617bc1b74eed803e008c36d8a1f0fee3bb4428526982460e8c3bd92149a87048c1d1801f004649246a15267884e23aa924c12302ba0b8c12f884d19521ffc8fcc427145547be007895913a6009400f80230e0e1c0c13e87a90db60b8c8f0ca1f0fee213287dc025003e008c3be870704fa146c3d491f88b57048c1d1800f0c0643ec86285b90b5543ee0078f70a0f7048c0ae802100460e7c1a24957801e0574010802312ae0f141a389d71fef0f1c00789c69d8b259c1144e21858e3882730c1e306452f865f082289c430b0422349fb873e0db24abc00f12ae004c8f08a2722ea48e24acc025004625624f5c6db21f5255e00792490f9a091e3ef8e20824705744f58021001e008c09189f7255e288c1238a17068e27ec4f9924912ae1f34710d1ef144d27ee0078e2113a649a44fd92a9180d38861238a17255e288c012802304971db46274247801e4abc511926913f64aa409189f70496280c00f8023256e111c22482e31cc227649518a0f048e1dfc83d827d04260eb495242478496280c9549269001e499c30192b7089239844ec92a3141e111c123829d13d2278400a89cd1c420b945058ec503923fdc49789230d3214f42a186ce9fef003c4fd92670c064aa41258a0324d24adc2248247088e0a7473089d924f64a8c50789cd05ca38845058ec51fee1d8409189e1002a246449d803f018e16d4371848f049e085c4854ff7a4d227ec93386032552092c50189e913c2005407681c51eaa0d542ed8563042e24ac7fb90a0a547499c1258a03001e18c4951527ba4d227ec007926725520d4407280f313de18c451c4ec5a4ce180c954926904964a0c5014247801e39844ec92a90496280c93492b7088e0b8c9578a232572084c123907b1d8a2732710d267024627dc125815d0042008c3198e20a0f7007c011877f04ed39863af92bb20f63614730507ba56e4aec3af92a90496280c934844705321b9a730d2a90496280c93492b7088e4aec95c82c10ebe112495789e9002a39840bc8beb12f249ec17a8a0b048241ea95dd2a924d227ec1a789e92576150c00a92a90496280c93492670c064adc223829d089205e45f589790ebe4abc160927b05ea282c12284950d9a13b295dd2a90496280c93489fb001e499c30192b7088e0a743af8449024627dc0ae802100464ae473084930a7a13b412289f3068a0eb44ea812106a1398600792b725721d7c1258a03255249a422484471cc249ec52852b993f64aa4934834ea4f74ae41258a030582072493d52b98496073c501527b82ba0084011812313ee0d1495792670c06092c4f489e1002a347c5f5892b12f20bd411f8245076e49ec8798a0e9cc3398493352b782464ad64fb815d0042008c8e352b38dae157c2c752b1812e2f92957c24b140649a44fd92a9024627dc010801f00464abc1e2844708920b8c17881c103a227cc4f783ad028e09cc071821306a94abe09189f702ba00840118346a42300940119210a3c3147c8f052ab801e4aaa8f0c00f116a497444c91e0a55b) (ReplayFast.packedGroup 6 0x27cc13e82e3088d16ae2d58122a39733fc0078025003e164c28a84af0992132c5078ce513a545d667f800f0bde282c5018245142e048c00f80230ebe125468e89f304f208d413e89d305c630c42da80c3064227bc8ba920499cb091450b812302ba176c75380e319c90cfe2f78a0b001e048c4498a0f1122274c4468a2b00460574010833f13ae33fc012801f112e1a6c8e58a270bae342c32e84af13b2230c46388650a291a9635285d8a133040c0404cff804605740108cff1d4122be45785b099ff25640078743048a285c2f78a0b1406278400a8cff144642644f9877f0eea281c4e984950dca30c415081f50b6a02f406180c523be14f42a1908109da2f9c48a803ca3bf27a44f0801517d6347c48b8be7007a12cc27450998e86091450b800f03f634744ec877313a6436424b8fff891e091450b81fb13d2278400a83271462030c84c4d1d848a347450b4cff801e091450b8a0319fe273453289c699ff21044ac800f0e8617bc5058245024605747ff89d30f0233fc8ef80e3243e0db4446889314563b4c507521f848a285c091800f042608c41b4870f1eb61fd451588f30d1e06ec7b380810d723e3a67fc8411406048c02e8021003e008c1ff898904e60d9c4ff83c719fe11244f781c11e093ffe091815d00ba007c0118ffea43b07444f080151ea211341ea921185d245028e5c021003e1a6c6828ed30da2487c4f745ef801e17bc4ea86c113ae280c091815d004a00840e892112462283c8e58a27242e26e43488e1b0cba173c43e836f07fe48728e5c959024605741ec844907fe472c1b75231801e1b044eb812302ba224c910836ea423003c2f789d50d82275c5019221242148ae1ec8f50a4430ffc007921da122271a908c123001e17bc76d8a390b3e224c4ea8a0303a248ec51392171c7224844dc862d0bce197450386d10dae1a542c68a2b14463bb647a88ec9db7038c0078e41137237de90b92448bdf091450b800f0d82275c501895902460574010801f0bde286c44892210c5e283c76d814701c639044dc9217144e0f647768ec11bed3bb61228a1712b2048c00f800f00460ffc1b3844705c609cc6fbcdf713993b6e091815d00b604dc0ee81af06dd17be02d8021003e47d41228a170042007c319862f140e283c25c8ea7042617bc091805b026e07740d7836a92b3003c1bb86c113ae25641c68a0292b3003c4ac8a5106ee1b044eb839313de0e444f98245142e007c011921d13a61d1c776921104e6084c3888edb0c6618bc50384b9141d3b6e1228a17001e2564528921d13a61d1c1bb86c113ae0e444f9801f00460e4c4f78eed242209cc1098711095e048c012802102a243148cf81c1141e197425c86d71db62762908c021003e0c2c238921102a148761bb800f0d82275c1c889f30246057471e8ec09ddb003c4ac8a5106ee1b044eb839313de0e444f98245142e007c0118747243a18cc3179211140e283c18584b91dd94876007895914a20ddc36089d7072627bc0918021003e0544862919f0382283c32e86d10d1e1a6c51589df911a277a908c245142e1d1c384801f004618cc3178a070f02283c25c8e9704f11b060ae86c0a40b048c0ae836f01c6041c72c8a0ea3f315e44774247a4e6091a8f0c57b0101474633685b09f0b20743cf4cab803e008c13c8213048a285c091800f002648247ad91f892b30ddc0ae802100463e148e889ef06ee048c0ae8021001e008c4ac833f13ae0e444f98e3d001e4934007815d02463b044e98cab0026477c0838f67141e1a3c34d9204a3bf091450b812302ba0dac1b78213111a3d6c5154959a3a227bc1bb800f12b2289c4ff812302ba228c515888d1c8a109c1b7868f1ecd25664ac805d00b622b41fe51d1801e0e641c98d43146945d60918021003e0ffc1b3921d08953ffe11a8ec1131209ca7c2ca03071a3a861a289f69a8727dc750924498eb194c2bd879e989f20c435a88f293130b44188495791e6216c47648599c7a048a2d5c42d085e02021b1c2db0475091e16e823a848b0d8c1ff8247048a286c0118025189e003c3b680130b56273442c812312ae28ac213901b14050d8e4c480250046091450d86d90e0a1ea4627876f140e003c3b680130b5627348ef8c7506c526261228a1b0db2048c448815d110d0d8e0128023048a286c36c8705189e1dbc3b681231122017402f836313120a343f789570f4e28ac4798fb30c9a14b24c4c24514361b640118025189e1dbc4ff87050f52281c007876d0026048c44885ab139a477c92b88eb11ee3ffc5014363824622440ae807f046e1d041ba85f109a1091e1228a1b00460094627876f140e003c3b686d90e0a16ac4e691df02ba00841e2834713ae091c4ed91752461091e00787a90026048c448805d00be1e2c3f78fff146a365409187f50ff228ac21388f711d5091600785ab139a21648ef812302ba0094010801f00461c241228a03048e004c17889890f521c14383887b0db61e1c50f87f70f622144386870f0afe12bc109821d0a26350c1e2834713ae0d8c1b6837502760ee26a1cf85089d262600785ab139a477c42c82451406091c00982f102460d2c4f489e11a86213422784470fee1ffc4008803033a276c49291751312289c44e84209a870914501800f0b562734123801305e2477c0ae802100460f141a389d707b2)))) (q (q (ReplayFast.packedGroup 6 0x283c1228a17001e27343a58c4b13d2278400a85db1d4e1c3407580e7043a40c45e5848f0906268c37285370f1a148a352c74b0972125473a45e1a1b234742a08ffe848f27fc4518a2b12b2020450189ff067e003c02f8123139a091c35289f70742275438486b10246224c00789cd03a2295422482f107fe288c2f0921311e51a960408a0313fe09145328a16867f0f1c95a4247801e490a040c245142e017c4ac8123001e10ec1ce83a50746275c4ea89cd03f646641238a3901020cfc51545e18246224c0ae807b021e17821b2c10f06e9020609184271126091450b800f0102289c3dc87b31446276c47c881b11d5020647b8080848f091450b800f00be048c1ce89d712b20e8c4e6919903f61d1c1d285d306ca28ac12389b911520c8c44d9195064d091e0918427111a091450b800f048e1adc72288ed144e23e48f342478246109c446800f139a057408983750426091c387824d11d6211447c8a2286cb091450b800f00be048c1ce89d7074627348cc81fb074a275421d833f92b2003c44b88a311420c8c51389b90546476c352405f8246017c44692188103091450b81fb1eb21ea47fd88c080bf0cfc091815d06ca3394515842706de0db43608ce700be23ac47681bb048d017e1098123084e091450b8025003e017c00788f90102274c11d8ea700fe12bc67f4081a26a048c012801f00be08dc04088f30e6620d467fc5990a290206071800f0376179c67f808099cf0cfc0918ce51456109c00786c102ba0dbc071836d048a339c47c8783046e1c8447981bb010246bc67fc6b5141e39044dc4ce7867e048c6728a2b084e0d94360815d06da339c511877304760b744754ce782460574213836d048a21043c1872111d51b061228a17001e057419f812319ca28ac2138ec113a60d9467f80130e8a0db4109836f0d8222b475384af19ce1c3a67fc77f2429339e3fa8245142e1d1c091823100ba009400f805f001e210490f87f70fe629444ed88f30376020490286b90a2618cc7c74ce5912e1b0242cc85904751b0619f800f144e4864091815d084e391436081bb06dd1b06091815d084e391447b836d11d60b748f046a5a42e29421b2c33f048a285c0918021003e003c5038365141612543528a0f0b6218d4360866d13de289c0a680e31ece3b4c90349f39f26289a352ca0706ca282c007812302ba1a941b7810713aa1b060ae802100461b04750485985ba49da360c2451ad2285a352c859067d0d961b2833f02461a9471e85b9001e27cc4ea859f0d82281c091815d00b60dbc1b6810f0bce076c6728a2b24a6289c90b89211372197434a904513fe288c10a88fb1dad3396091815d19ca0db24f9cce702451a9619f812302ba1a94071907a8d4b0cfc4f9812323ae003c507836502ba1a94515842706da39044dc8a0719fe048c34786b51d7a020411b8a1a99ff048c2138ce5848a350a352c00f0d4a26e490b923293e7003c1b2833f0246339467f81131f1e0d9c0d689f29a8723b447988f90e421e024f9c00f0d82275c19f8959048a285c091805d00b627fc4518a2b1c8a289c1fe8f6108e6097c4f94cff867e048c0ae907a99cb048c0ae800f06da0dc4655c42502250d96503833f048a285c091815d003e003c011875f06ca27cc13c8231046a485410989d300263d6c7538cab145612e4387836f14721fd408780810d7223ca1b2c33f001e350c503836512b2091450b875f067e07ec67286e7048a285c0fd831f047e281c3af812302ba003c3d48cff143e1ecc51388fb1d6e286c833836f06da084c11b824d05c63d1c23d81ad0101419e18f8123084e419c4ff4eb7848a285c091815d1d6e084c8f7836c9d6f1d7c84c4cff801e091450b8a07092a294411f875f0246057467f89d31d6e0db410990999d4e137c1274eb78246109c10a89fe99ff281c09188190dba413c39c8213049a093c171803b1d6e27bc673c62f218933961228e0f142d16ae2bf82e310e50d964ac8245142e0cfc00780130d82275c0fd85ab0f521eec3dc87bd001e275c1b2832702f60c8a1b2c00f13ae27a400a891113020c8c0078a2708760f141f18365118116ae0078245142e1d7c3608e1513ad0cfe0ae8021001e008c5018cff067e004c90489cd213216ac50391751d4116ae501800f19fe0cfc0099209139a4264091815d19ce28ac8e58a0f245212bc2ed8ce501c6286c1b784cb0b5548a6007801305e2091450b8759004a007c02f85150afe214c8dc87a90f561fd44ed8599240b017403f856923bf0a343d151cb801e004c1788025003e017c8e585150a2e15fc31891b90b3227543fa915f0ada0ffc47951cb848a285c091815d001e12bc26484cd0b56274c1b682131d4d339e501800f19fe0cfc0099209139a091450b909919ce12bc8e58a3d245228e2673c2f1048a285c3ac8025003e003c28a857f10a646e43d587f50ffe276c6738a1aa397003c5018cff067e004c90489cd2132048c0ae84af0bb6038c8ef836ea133091450b8123004a007c007888d112622445158a0f13a61ffc51e84b9237212bc4ec85ef8afe145219fc05d00b61b041fa833f13fe280c00786c113ae0f1c1228a170bde282c4ac812302ba45d44ec91cb23be0dbc1b68a65064a27cc0618231213227ba8efc9ff1406003c36089d7078e33fc1228a1712b2007c01183ff2342) (ReplayFast.packedGroup 6 0x9a42d88515092a2762505c00f140e1f544e887cf00261d646f08bd707e605c43d48027131a33cc4618a1b146a28ac5178a171096213482f858505d20bbc68f8a0b236928ae007803500662234637837506e227341ff83a105e2457c4ea4a238dba22443a04a1f86ee0e641a180d513a9286e47b8a02942f003c50387cf00261f544e88de117ae1ea4501800f07061fd41f9875902e200d401b8027131a33cc50789d30dce20040f483470166035406d89d514a218a40e88d4d100604a40749084941f1b744448740940f003c6f08bd707e61f3c00987d513a21f6c3d489c7140e230c50788a31425283e0078317145e271c43f88830eb201d403b807911ee28d42188401070649fc1a7835114161fd47d88f6511e614b44e9868f0d621c2c51c8f710bad282e007875902e200cc018802719e6212c4268ebf0b1a0bbc4e689d9228203a407a89d514720eb406a86310299281e00789c71bc21f744f8926a9407489450949ff8c063dc4442887f1f5127de36e89ef911e1d024f4c89f13b52786355841111a5256634d86ce92430f6445a485d892e123c5f147b38cf216843c6c8c70d4b3c3c2e745b9801e00d401b87430e8e274c19fc6dd10321cea123cc4b097e148c241415d80be0174091815c848b176c2b185d880bb1b9c520805c82bb40c45e5824d053a2faa091c21d210e1c3a040c0eb0bb2067c094405f83f201760f78be4804b07d41934023884e007e1d1836a802b03b4094400f802a186c007801514a2180c00785b91ee100560078245142e048c02f801513de0e844eb83a7139a07ec1d28a031a66271a00ac12300be00544fb839d1406074400f4021905623aa00fc05f024600544fb839d140627fc19f8959001e0e7c4e68449089e101c1788a2b1446007c00a89f702ba0084011834712b2017c091839d004a286c448882121f6016e47a88ea803f017c091801513ee0e740ae805d00b6008401183fb068d00561228a17001e00540fe801f1406020450f87b7048e2f7c009401f8246017c00783a3139a412c4e34015802a020400f4247801e48b412340818246009450d889102ba3fdc04086a506ea0ffc7a846a5823210ec18f80251436017c091823507710206007808114a2057409180251436224436e88870b3e3b6c50745e18366044a00fc00f002a48b41228a17143e003c08c801508760c7c02f85e100260ee46b18123004a286c11a800f01022944448895902ba007c01181d11ea2113c1ff82e306ea09dc0718edb0eee04b451c8a0709ca167c93686d68bc30054123c11908760c7c09180251436017c4ac801f00460ee411a877504ee0b8c6ac4015801e091450b812300be256451a83a3139a07ec1918959001e017c0918a35048a285c1d189cd03f602045288327017e0f14007805f024628d41228a17074627343b081fb13d200541238a27242e17843748541124e260c3528fe707c51a963d492268bc3091470a8a16848f003c02f8123048a285c1d189cd0ec207ec45886e68103091450b805f12b2048c00780c3010228d41d18e7f139902060618245142e256429b843b063e046402f8081047e0ee2040c95901861782012c00f0246017c123839f13ae020450183a713aa00945058245142e256411f80c30a6e178683485b5048a285c4f48015092e12545f589170082335a29bc3d503fa0caa012c00f0a6e26e40128a070bc2283c25c86910bad17860128a07001e14dc4dc805f0246091c1d389d50102280c0e888930b3e17849368e1b0dae1a3c34a858d1456288c77692628bc3003c091805f048e0e7c4eb83a713aa02049108a02804b003c0128a390b3e18b471c4025801e14dc4dc805f0246091c1d389d50102280c0e8839f13ae25640ae8025003e3b6c720869101d6386c2eb86d50cba1994257857f0a2a09843bf8921002621f46ae921c8a6f003c6fb444589a61802172c2130493038c1ba424785ca091450b800f139a1d2c1238a0f18960204501805f12b205740108023088a1a4434e89b90b42282c2f089d50772074429b83470baa0f14094812d14aa0304124444585ca091450b800f139a1d2c1238a0f1896020402f8959004a008400f85d71a16176425784bf13b2038c3528a510b4226e422289ef0c66467c28981490cba15fc7954445848a285c00789cd0e96280c0ae89e913c2008400a811903a2386c07580e70772199433090310e1e1b042228d548d4b003c1238a0f1a1627642eb84af0102280c012801f0b5a17844ea863703a23cbc28942e5848e283c00789cd0102280c1228a17004a007c17285ad0bc2275431b81d10d4a27643c685d71dca1b523c6c00f048a285c4e68247141e0b942f089d50d4a27642d686370e12048c012801f0d1e1a6c3488a2b0a6e223425785130a2e1e0c434885d11d10b960078a51048e283c4e680811406017c4ac8245142e048c3c689b9242e289c17283a113ae07ec28fc3d906450b9600789cd1406017c4ac8123069605744f489e10042008c4ea83b903a2147c36b83471c3622742af83c50d361a7452a844905ca337c210478d801e280c01280210d22342c4ec8e390c6627546c58e1a8d4f03ac35385d88bc3091450b800f139a1d2c0408a0300be256409183a113ae46640fd85e08d830bac0fc824c8493091450b89e913c2005417582e5049242c43744537848e)) (q (ReplayFast.packedGroup 6 0x1de00780769e67003c7d54f2f801e3e5a78ec00f1f693c2e0078f5280eb003c03a4033801e00ca76bc00f1ed501e60078078806b003c01a4037801e00da75ac00f1ec93a960078fa89c7b003c75a47e3801e1f8a71cc00f1e6533be0078ea49963003c6774c8d801e32c2639c00f191930de0078c36989b003c6394c2b801e31324f8c00f13e12fc60078c2a80cf003c0334bd7801e2fc24b8c00f17ad0a266a48603145a020c4f387430eee1dfc54e8aa51896346c3c58e39097e39742048401179625c44e7865f1c8216c45fb834d10ca0a248e14e3998963524516808313ce1c342ed8ea710060d34112929b2151362e04189e719cb030c0e88537025e427448b8040940707c45f549ff864a0f1446149b990ba1b9a432d1e50b6511b6007887f110a220c01a8037006237844ff87a9140633944e889b90e7a274c23687471b16004c78585cf0a2a267443288c29b17003c67289d1006a00dc43f888313721cf44e9846d0e8e27fc3d480311c7a3c2c28a85511b1511b60078a031c72230c44289ff19ca3fdc2e78035006e21fc44189b90e7a274c4e889d90e921ea403b80310dce07a476b806101b6275c7ac89cd04ee09e4433846d06213b5e0078035006e21fc44189b90e7a274c67289d113b21d244ff87a91bc232c45eb80131dae276a71cc00f110a280c4ff8ce51fee173c4ec8035006e21fc44189b90e7a274c0198de11ece063c19a801317ae03744ed8c8918fa28e24dcc00f1e3a339450189ff110a37844dc88c31e5e141c2e7899d031e2f5c71c4f2f940626e44618ce513fe1ea46f08f671e5d3fde2aa84a69ecf22143f2899d094e173a797c00f13b21d0c43f8883006a00dc79780129373003c3a18ce513fe1ea443f8883006a00cc01b885f002626e451c8c3d13b23cbe3c0858d17da1d024dcc00f1e3a33944e889ff10be004c4dc868f0c061d0c50187a9115a16b443f88851106263467985d31f563e5c31e88db11ee3d9451a87810dce18cc28386e513aa173c0e88e1b073202cc6a681290a7e41640768171145e0c5c06e4f1d801e33944e88a0313fe22146f085c7090a3c746588bd70026358c4ed4f1d801e27fc4428a030b8e155467284a7090a172c4e887a9006e00c40c788c31b1614643a186e49b17003c4ff807910ca1662672c00f00f227fc3ea87e90a5e37846498a0310fe2214019803719ca3cbc6c58c3d09423c742e74f2f801e01e44ff87d50fd214bc6f08c93140621fc4428fa90b963c760c186591f55362e00789d9140627fc3ef80131a3a1f544ed87a910fe22144418035006e362c2e786f70e7a274c76bc7f71b29362e0078a0313fe1fa43ef80130c06339403c87d50a5e3784649888500ea060c06b818f0cb2230c31c86c31b1623dc51a4ce5801e280c4ff87e900f21f5429789db110a194c78e49b9801e1b844428a0313fe378467289b917ae1f6c25385cf0b8e003c019887f110a00dc30080d70c7126e6007888500f2276c45289b917b6194a672ced719c93cae31980dc9daf221468e8a0313fe1ea48ce800f1bc227fc5eb8171140e275c3ed803310fe221401b8601147234744208a030f5200c403c8027131a33cc301863313aa16641c98f0b0b9e1454059818301020094193865503f607f44dc89cd0d2239043bb85d701ce274c25f91c317ce200c75bd05f1a3d38f600786e11082280c4ff8885006a01dc0188de111860f1415c8e39140e3fbc5eb89d7042228d476d818f1dae173c8d0850704ee273271cc2b9110a1fb421a849d0b8e173c319833501b9280e00789ff1bc222dc45e86790d063cc479549ff801e21fc4428033006e38e40098e3d0cba27fc51c8601187a1a3c71489d893ff003c71c80131c7a27fc03c86810b3219e44dc865d006600dc01885d30d223eac71486d113b207046a18e7513aa07446e28a35145e39145014e758c66052271ec00f118e22fc71e8a35110a3adc2e780771dca220c03c8e751e1e1e94795cf1d13b53c3e2a3852c9dcb0aac1464edb85620c4268ec00f10fe220c01a80370e861d3468e4ed7910a3adc2e54e75801e01d44638e75117e38f451a8e3910fe22144418033006e378447f8c6311b6237c7b28eb70b9e172c76b91c107e6151c8974ed7801e0f1451a89d7071a0c8c0f4803500620c747568f6b1dae275431c83b903a2141c22782e304ed3b5e4418633074e129c3c387009d6f0f14059833513ae0e341924e3d801e0fac22b84651ed538e6007887f00ea00cc01b80791bc2323451a8e39118e36741e28a1324aa38f473a86c519122754750c39921d539d644286551c8706140b64e3da39e284a71cc679137222a44e34df785220aea6c5c00f10fe221401980370c02322461e868f13aa36944ec4d5d91ce18024ffc00f13fd350e0c886870b8a17042894cd785520a3250dca1b19ad347639e89d299ff186c2d94ce785520d1a66bc00f07d6378466b8f3119cb48bc4ed4cd787d641d466b89b899bf062423c4cd79182281c45289da97c706340ed4a1f86fa0c8a50bc3a91c85282e2af91a893d327a4503ca03001e281c6f08bd707e6285c4618a1b146a287c5054a2b8dba20ac3a04a17801e281c6f08bd707e606441a183771417003c50387d513a237845eb83f30fb61f743e78037006201e4505865d0d06064452884ab0b320d0c1a3861b041a) (q (ReplayFast.packedGroup 6 0x3d41e783d102923f1c059832703f6090454c88510db231da530c34b19860ddc047808d00de287c19281fb01662a640a486d9022e02ac60644b19e2e29d47018aad17de30ec55282f1096229845404bef8ba60d2c6618f1708760ec4047808d00de34045f780d90632045c0a44bef9c062ab444485d317dd3406554805500b22a34346905c8963174c1a58cc31e2e10ec1d88a751c062ab40498091011a0f1430784b10ed61d9c3b08a89154a2a6428d8d01104230ec43986fd1ae62a3455483470cda304a258c4b115012fbe5548bef20ba35bc546505d8c1e174c047808d00e201bc039866d0b6602cc0a480e3022e176472080ab014e1a3c32a8a949adf023c046806f01b205242e580ab022d2fbe02a80590e46138c34686d917dd12c62e9834b19860ddc78b843b0762183c1e28a75011e02341e6840106a22aa40718149016638641988a8d1b4e183c7018aad0126023402b805918762a9446382f10f52364c54485190a3612bc25887ed095640445fe44b1890a12c437e8a8d1ade0d1a78bc07300e201bc2e9834b19860eb487483af150a0ddc6e68db18122023c0468a1f064a07a405982771e2e0522661c08f011a01bc7394a698c12176a29dc091011a08d41d3827a89631dbc62a428185022a7425886dd1a5512c66938a8905022a7476980e3198636c454c87230ebe1a6c2588a8d00e201bc039805911422a542d08a688963038c516808f011a020c4f384950bae16c42da84af096202cc0be90cf029229cc076811d14fa13b4448853b0e7a084c11a8a7500be093a6d8cdcf20ba349c1408a9d1da6038c661807100de01cc37f8701090a07a487390e91cf62a3491680b30b8a36c2916c07100de01cc8a4922c9cf7023c04685b50166030c73d50e78dfe01642528de10b46034c2e5914909c5330e047808d198539ce0a8814f013e045a39fc87b0e7d384644888869a4f1a6c2ec82811a4e38440718a9d0eee29d43a1869b1532024c047808d21ce29cc0a4922f090a39ca917c0b300e201bc03985b5151a036470790e8a1cf2a7434d8a990126023402c80ed14fa312428984ab1122227c55086dd0eee29d43a184851bc21ba40fd8f7b14f1384634d8093011a312428c4d2785022a74049808d0ede14642578d2699870ddc0a78d1314e50a062e98a2d0126023404189e724621a6c30782811a162a246618a8d1b96175c25784bf098238fc28c84850efa1de42da8a75154a433c3ff88d30346439a140c281245d330e38485d31c221de42508aa51c7e330a918c7090126023403987430ea6489c544522f8d36183c46485d300de01cc3629231245e01c4037807311422a5402b8059173e33d2918c0590bae12ac71f522f8b9601c403780730b4248b64508a94a45303642e5522789ae1462912cea709722a247ad877f154948861858870a43f0fbc4b840219112008284ac35301e603b41a781a30e1e12e479491c3125607bc48a90948f8f226433685b117ee03143e388b4a43b0dc41b1836ea4330d141a0818f0572019a90bc91313954856479887b0f4133ee3d58cfaa42716a4359816b0ca948262d48a2ea40f155c0c98066a40b25c41f988c2a3df08cc39c51e58f8636128f0c8f7106e10a447551db92fa0bca8ecca7d002228ba8ebcb41165a3a7458b51cf81b20d0a8e5c01d00361bb2457c38d07b224845fb8899064622bc83487c7854221742a0805313861f1a8e0c5a123b233d28d4c6052269467e0558f8ea33b29cc00889d4a32b0de41a751758b1619ac4ac5135839e19bc368512f910a21f41b683710372044a06ec18f01b943ee3fb8afaa1972dbc590900b16694316856834f06a2087c0768ac2a1632b3457c8ae915da292457550ad980e2daa84cc50718d511461e283ff012202342284ed58f5222fa228c32308a2109c0f481fb14fa29d476a834ea0f71b8408f839903a237766d784489a07377468150678892113c161906585de3552829c4850c52174c0e881190b5a28b4049808d010601c403789e700e6173c2e380b30c7204a409784d901d6039c8298a950d22175c7598e1b20b212bc29f8665093214544c789970e86266448e84c502ba0102829c4850b8e173c31481d1016604a407385d3023218e426c85ad145a279c829868f1c3614fc82c8499131e2f9c0128a7901a6378282cc47f0bad414e67a85cf01423782808c07100de01cc2d085d70d222a5226fc4850b5a137c05985cf1fff168c6f044df88fe18a40e88a2d13ce04a409785d501ce137c6ed853f0932263c4cb8be7123a07bc0204ffb890a167c2e780b3025e454426f8a889fdf1ea44228fed918e0f1422742898c060ddc11f84d91b1629cc31883a715220a2453e4c338dc20c7c048808d00ae30cc7f68a9d1d4e084c10882769fdb0ddc30188891a361b744158cb90e7232fc548821314fa0d3c1ff91bf11e530ce2578c33153a222468d86dd10561cda619c08d012612bc28a84850dc2047c1bb809100b21d1c37286e90f5207a468d82771b82084c552870f108a12ac4638633078a3564539400f801e30ca617c00f185d3f9600791c09927003c64947d7801e1f5a798c00f1e613ede0078fee99e3003c6784433801e10ca7dac00f21593eae00790ca9f53003c7f64bc9801e2f227cbc00f20c93dae00790529ecf003c7db4f65801e3f927a9c00f2021) (ReplayFast.packedGroup 6 0x310c318891d14e634dc49782270446087453e800d00823abc05b8a8503a2049a69bce0b155248c408f88c7078a22fc0d3819f0d422ab447b8a85073211224dbc2c9136e069c0cf8d370d422ab269bce0b155248c408f87a9118e0f1445f8d9d11ee2a945428845089526de2b387f51c162aa4918811f0f52231c1e288bf0d1e174c3d98a8d10f628b4047808d01062f2c49289b7214a303455686ad1b3a23dc479865f154a2a141ff85b3108a34dc22380b31ccd42967058aa92462047c3d488c7078a22fc3188a731a6e2a946ce88fb155a2a144688ea09a6f1ecc54692311532020c4f388430f7a413483f8bea97df48c454c87470f662a3434780810ba61c24440887b145a020c03980e3034a17ec30084af09a613f438687110c62159c1648a73125e25145f786e9091e34dc07d8dc1812a37825f7c2130f662a349188a99145a0244046808313ce07a40f18277214a29d2040d23115321d1c3d98a8d145a020c4f38a910c12312c0408a891862343c24a84b91a160a842d885b50e1a1c442ed924f02fa0b2492d408180e61c2426b92310f662a34548860900b212ac7058aa9023e2204049808d00e201bc28a85130102038c2ec868f1b822fba7dec0a70ca937063d98a8d0c1239024f4d23115321d1c384887b00e2084c387823b047a1fd43bf8367154a23cc7ad8aac810348c454c87091c162aa4441887b011e0234040837713d20dc41b7821306c61dfc5528f5b155a37844828a8507320e34539924314f127a61bb8e0b155248c408f808f011a29f41c3838306fa29cc5428a79028e3a6c1f580cb155a27a44634081a4622a643a387b3151a2a443048e0b1552047c04189e7010237043d488c7078a3ef453c83eb15022a149249283088e0a7492285b10dd2150c68d892300a61e2c4af89c30f92359c178870f03c607fa922cdc11c162aa4918811f0f52231c1f58a85078a1ecc5468a910c122a049248447053a4a0c9225249910621ec1ff840106ea29f2922c7b3151a48c454c84971c162a04384808f011a020c4f380531386229c3e488411bc21e0c31b83ad2487032c0a34fbd9c162aa4918811f0f52231c1e28fbd0645489614e84469f7b48c454c87470f662a343048a2d0106279c68d86e3054207d43c585b10b6a150c06280bd1246347c48589a10cbe091a6e0d23115321d1c3d98a8d15221824384888310f628b4041807100de279c03986e50dce125c2478de1012a490c1ba8a7d1b8248948744dc1a4622a6468d8de1012a07a43d98a8d152218243848e0b155228b404189e7248a2a147de8a750f06017c6e09283081a2ab2922ce0b155248c408f8091011e0fac651847311f60ea43c15243a4622a6468d8de1012a07a43d98a8d091e125c54886091c162aa408f8a2d0106279c1ff924314f23ef453a878300be1f3c94188bf118e115c5424fbd812202347de8272a4871ecc546860924622a64516808313ce4896432885d0b5e05fc1924fbd8f660eb431b4081a4622a643a387b3151a182462587091c162aa408f888310f628b4041807113ce084c387823b047a1dfc12d8261244a2a941b78aad10060ffc2138a851bc24a0c04a8d670dce0204372885d068a29e2040c09524622a643d98a8d0c124a0c4418a2d0106279c05985b30b6a14fc42e8a7901960d0453983c5010241942234d678f52211446383c5088d1ece9188a991c162aa408f888100e201bc03987b3090a359c2e580b31f7a1b7454e8de10e8e03340698a7321d20e4c37287a9225b44b4463523b86ea09841b7516f842609da7decaa10f6612149188a991c162aa408f8e03155a340c7de8e071b393ef69188a991ac62a926b3cd1b1c12382c5549231023e2a6436e8a9d0e8e1ecc24286e50f52231c1e288bf0dd207a402c84a70c6629cc2838091011a370447b8aa5150a0e640e88fef089e1c3c17882131a291ece7058aa92462047c049808d00e6346c36e8d670f6614548a884d68f671ecc7058aa92462047c44085cf1532171c68d8de1019a29cc039807100de034c87483930c06027c43d8a890c7245bc3478fbd1b822a942c686d503a22a1447b88bf11861e44873c45111d5359e037807100e61ecc54a8e0b155248c408f88810b9e2a642e38d1b1bc2034c87480cd14e60e4c05986030dba2a74012809f012a1d1c516808313ce48ec8b78a910c720204720869109b203b42eb8a7d238612fc5f389151ace370487388111559359e9188e0b15521e0c701823f155a01047228d66a4771ecc9188e0b1552047c68d86dd00de01cc7de86bf1b8245443c047b39c162aa4918811f1102173c68d8de1019a29cc039807100de034c8748393014219643ca87b2a47319e42715233812602342508514a4631b6c68d522f9d522a32916c60f0b7547ce440887b0c620404222516f8dba220443d91f2a1cf220443d8a2d0106279c386870f095e180454884b9187e12fc54480810efe40c453a505d910621ec1d1836e9e2f033431c4d6f82ea34068b7858e998726a42c74c778c3616c261dc6131a153036440887b00e201bc039868f0d362a442fd869517df2a5432a80a71bc1298611e827687a301cc038806f0ba60d2c66184b1150a0eac8748f1714ea0ddc7018aad111228b4048808f011a020c4f38c3b11ee2a943b38a61078a11e41ff834f06a22a04109821b01c6)))))) (q (q (q (q (ReplayFast.packedGroup 6 0x31bc53a52c18102380c556888925893b1e9608e03155a02041098ce1154a22240768a91099a1cf43a087430eee1fd44158a7515421eac76352c1870e4b02962ce530e814b0e25784cd0bb62a42960c2130102380c556888906a20ffc3148d1b105623cc3a0868f095e133475d8a909b731d646dc4ce19112208467052bf81c603b462b8a90a57b37fc54652bb83fa0a6c19152b98a82475295bc34103d24ad66ba86e6932b26544be52af853a0a8c22752ab8a8614f436b52a985360bd2952c17f17d54a8e14f86e6a4f72fac48b803ea4ef168454a52738b4a224c443518b83a20e648c54ed38c0a3b4a936c1e9068149ae10a8a80a4d31ef468f526797ea221a931c40d180d496e108827ca4af01c402b828ca4ab1f3c45f525383c61b9a689c23d04e534466888d12a49305e4224524581660c9406c8a78a487454c1925231834617628f9c08f011a0154870c151029e027c07050b78ee229d2852ca2d0106279c832c2e920c93abe11d836a9d1b1bfc38282690f0d399e1d18ec09c5f024404687430e9a1d9c7174e258ace42da647c485191d38160408dbb8caa3a344434db1910a169c06f83469aa7157c2b3884a9a6f1ea46874cef808204ba5f7c34f14f92efe3b88bbe936f389422347b385e2113a3c8c0c314e5049e6dd85d68103020454e86dd1a3502067058aa92462047c09389b70c06380c55687910f5222fc4638d9d11ee0f145528a85010229cc0e8839913d102064db92310f662a347058aa9023e380c55687910f5236745528de1024e0204384807100de01cc31891f315121ac45f78e2893d34ab436a4791a4622a643a387b3151a26dc3018127010228b404189e70dca343c3738497091e2a2468d863114e6378404a8791150a44d40e883991c3601746a685af124604bc48c80408f23380c55692311532382c554811f10f601c403780731d3623dc45f88c319461e4487390e8936f26dc040923115321d1c38487b3151a382c554811f110221ec047808d00e201bc02a807313d22a242698c311a1e17f40f487a901c622fc46383c519de04040838a7d1a6e43a4070837d03f6054453a835108ca36c45428781081a36745564d379c162aa41f58e0499df0f143d98a8d024e02047058aa9110601c4037807314e60cb453c83eb181a2a04542837721c2386c556865f0d622a52606c345013e33ba4f4c7b324622a643a389b7010201642558e0b1552047c441887b01260244046851b0a2612bc2f9870d0e22084c4f488bf118e0f146068a731a6e0dc453e8387043e29d4139877f03d22a943738a1f108a29e41e28e0b15520fac5408a851ba6111a69bca73078a0ddc2328a8503a211249248a80981b0f14047808d00e201bc039814f02920ddc059833b064a43a24f4d23115321d1c3d98a8d00b212ac049808d0a2612bc388870d136e02042f9851b0e12382c5548a2d011e020c038806f13ce01cc3d486e50dce27a4539814f02920ddc36f8de10f9e0254065878321d20ebc42e9069150927a626c923115321ecc54687470f521b9c0f181e90dca123c16482130c361c247058aa9145a0244046808313ce1b7c6f087cf012a2a943c18907100208fc139891712ce2f2c1bb8041045203a40e3812c936f049c040923115321d1c38480590f6612ac5468e0b1552047c440887b01260234041807100de279c03985f70bf612bc269861b0a361c3438889e90fea303453989b70f521b942478d370f9e1e546f08aa50ca602540868801152a29f45e7865f038e1b4269bc7f5010248c402b805915421fb4404885f1cc62ab2606c87b0102220472385fa936f382c5549231023e1c24440807100e601645398de10dbe029c4db86550a5a335c3d14bef8cbe2a524dbce0b155248c408f88c7117e1ecc546861b024e02044408091011a01c40378073021a029c53e8655043e2a5453a865f04e6376c2328a84824f1ecc546861b0d1e0204384888110f601cc09384d30bee020438487b300e618ec8f98de0824f2fbc9188a990e8e1ecc546868f01020164255888110f6024c048808d09b2049c0f489b70dca123c7338c0d1a6e07bc0f18de114ea1c4425785150c0227a408682731aa629f2606c7f50f6648c434780810e1201642558e0b1552047c440887b01260244046807100de146c60685fb155a27a447488f311ee23d43c1827306ba10c269bc4d91cce159c34780810ba648c454c87471c162aa408f8881145a020c038806f13ce01cc3188d1b14e6378404a89071216266c2618711059224bc34b8d37152a1e543294e678102174c9188a990e8e28b44f3870d0e1e158c26181e3133637066e08906936f049c9188a990e8e1ecc546868f0102220443d8a2d0106279c3d482a1136e1c3438784af0ac6078c30085f70c6229cc69b8de1021a29f411390a2936f48c40938a990dc61ecc54689b70a8616c24dbc567024e48c454c86e30f521d1c3d98a8d0d1e02042e9888110f628b404189b70e2212bc2fb8631214a29cc4d98d37179620442d8865f0d59049e26c923115321d1c3d98a8d0d1e02042e9888110f61ba43738497091e049c388870f095e158c26185f7214a266a093ce0b155248c408f8a990e8e1b9c3d488c7117e1ecc54686e9091e125c26c8bef0d1e02042e98883110221ec516808313ce084c4db870d095e158c26185f7133e) (ReplayFast.packedGroup 6 0x47c04189e7063e240c3d487bd117e231c47b83c5150a07444f48e2120f6113c8d988490cde1b5a481c22d153a1d1438684af0e1e2a3408c8093011a1b9c68786e5109621349298a89090a123c2c28299048207fc289895b0c6e26642e984c28e4f2a341168a9d1c062ab43a281190102024c04680550e4e240c53c8cfb1a221b9c37281e9090a144c31b8d1b111635ac6c38db11c3d361e1e288b907d623ac6c38a849ad7020492b4d11810201c402b87a90f56302c5504cfb845a2a743a2808100e2015c5448cfb1a1e2a843d48c0a92072a3431480c31ad608b454e8629151a030c3938e03155a1d1408c8093011a01c4037807309b2240c7ac86e51b161214542851311ee18dc73186b119df36a454a490389b22a3411686291c062ab4370811f108204640408093011a1ea43d58aa10f3e0fe428a85130f0618dc11f888b1b162a1447b90e711891c9e546822d153a1d14040807100de01cc25787110e1a0b2440087f715421c8c48184d90e4e43a49638bef845a2a7431480c3004a28b404189e71eb21b9c0fe909d2146245c0e38cee920701cc26947279c062ab4040888b1ae64044443472380e6135a116c1190e462a244818ec714f22fbc3bb8e53045a3ccc87a422d8e462a245f7877714ea0e6c11684cd0e4e2a446888d4b14f943d67018aad11120204049808d0e82144c31b8d1b1c062ab40388239062e2ff4808c5a71bc13cce37080590955394e390871f25812fbe48187231512380c55681190dc2394c5f74ec79c062ab468d882b12062a343918a8902321b841c98bef0eee459c53a4bef8102024c0468059197218dc255851a92071c8c5448e03155a2224038806f00e62fbc55089031a2208d453a87611d7643a40fd8e03155a024c048917f0dce2a943d488210ee621ca75dc0811bbb3dec6f049038e462a2411689029b83390454a4bef9c062ab43918a89045a370462e890394fa0e1c95f83528e47240c552858d0ebe08b47018aad11123aec6ee8a851d3623dc391884b0fea23ac1ff842717dd1c8e039807100de380c55686e10e4623dc65190e91d361ea43d588c5154211440104ddd9c062ab475d8903154a163431386e10e4622240e883990daa1a3c76387a90f562a8441588f307fe3772763c903154a16340e886270ebe0e6436a868f1c062ab4116888910961fd447983ff17de240c552858d03a2189c3af83990daa1a3c7018aad1d76222442587f511e60ffc42982e91d2629d436b86e10102015c02c82350e8212bc83d924f254a1fb275dc903154a2aa43dc86e100ae01643f9858d0ebe020442587f51132495c55049039206380c55688f51ba937067ff8bfc9207380c556882111120204049809100e221dc3ba8a751b821d0411c80910126380c556882110ee1dd453a88750f521d7c3738d0f03f62a3453c83171206167c2d085a31e6648f26e0c03b07361d7c313822d095e370453e84e9095e1d7c24a8ebb1519240e701890315593aee7018aad111202041278dc703f6321c53c4dc1895e00ec1cd875f0c4e08b47018aad049e13ac27481fb1d76125453c8a91151a167c6b9890397fa346a116ce03155a222404082131d8e2a2411687430eb6240c39c422d9c062ab41168a7d070e3b1c544862704262224040809301224b0c3a08739095e37043ba8a75042e086c01d84eb09d2160c2c3848921ea04b40e89011150a1ea447c8874a1eb28b404189e701d203945e65011945a020c4f381c7039a43d45e54ebb81da3aec365812c9b8f167c8088a909b83084c0408e03155a22249618741095e1ce41168a7d070e3b1c54486270e121b8404189e7154a16343c4823f09ce124c6e08aa10f5636e4425885324a60a64164822b12ce25944ae8beb12ee07fc0e68dc705e5370604092c31b824b1e3d49257a4ae1e826e0ce03155a3b1c5448627154a1634109808111124b0c3a084af09ce122437087390f1208fc3848a2d13ce212c1649253045637044b352c5a42e205a952c853155a1e2c44487090106279c0e882ef0daa1b5c3478d5311e6205c1ff89c5254a1122961ce03155a3b1c54487f5104220ac5528aa10b1a356e3d5884a845b1b843918e03155a01c40378073258608b46ad8a85258e0c5c96290e8a58f08b4039807100de356c54282131c062ab4444842706da0e7487492c30dc21c8c962ca8103f6380c5568f6106462aa41e288f71185356e7638a89045a00ec7018aad2586189c10986e10e4622240e8812d01c6356c1ba83ff0892113454083c5079a0bc45548aa511ea230a6adc07100de01cc18b90e914ca2a02116cc5d0459261e6ad8228845b29d41098e03155a22241168a8509cb109c654422d80e601c40378a75258a43a47018aad25863b1c544875f0696189c10988890e1228b404189e703a24b241ba80e3025a072c96382c7045a259c4b5896512d225dc4c384e5034e108403683c71a66159c2b1855f089e353427382f521162faa272c75f0106279c36a910b09ca248c0fe86e8a5930ffc963d09115014b167018aad25863b1c544862704262224637839f01c60db41ff8427150a0744094844901660f141a152c386ee0e6c1cc839314ea2a1453c8427062e3b02763c2131d8e29f4688cd110102380c5568ce1154a18a444492c125863174071837507fe109c5408a85212207442268a7905e2)) (q (ReplayFast.packedGroup 6 0x2ffc53e888d01020c5c44380fb14e627ec144808f011a01c40378073067a34540a3411f9baa2ffc53e8317051212c4370811f256d2ffe7018aad0486375447b8a851bde2ffc53a8e03155a090c6ea88f7150a0e0c14480fb14e6023c046807100de01cc67d90e903f60d44726832699f7380c55682431baa23dc5428383096223d45528bff14ea0bc422383c5089a0a24370811f01f629cc02b89fb1f12231c05980d90f522a3474986cd0b652ffe5408e03155a090c6ea88f7150a0e0c14484b10dc2047c07d8a730122023c0468dd3069e0d4410980e304e6051c0f48d3314f20cf495a42898962380c55682431baa23dc54288f5154a1b8408f80fb14e60244047808d00e201bc0398377150233ec53e8401069e0d4410980e31a0629d41d690e91a660f1c69c81e903ea0c9471081cf04ee02cc04b81491a0e0a245ff8a889a0f090c7018aad1baa23d407d8a730dc22a340648633126e1e044b287090455340e53e8377150a28b404189e723f60bc410d83c507920f2c6a288c71f8e3a5267dc0fb14e601c4037807307420e9c8748a6514e932d601f825087cb3e2c1f24c33996a144a25ec4bd0e192ffe30d82431c062ab46ea88f5154a12c407d808313ce12542c684ed1a1e2ffc01e42899c062ab41218dd511ee2a144568289186527fe31985128b7318cc2e544df81b2173a258c24301f629cc7018aad0dc2020c4f387430e8e1d7c3ac8d030ec22a745448aa5155229d44448e790a76353c82788f914fa13345428a910b7212c430780950c662a3433688b50f8a24842d98ea907ba4a9a121ce03155a137c3a187591a06090a26fc4df1ba927ee301861b0c1e48b45468a9101b245ca4dcc0d9068d26de07189458b4a318a29bc091011e015c02a83fd08f9137e4fd8a8900e601c4037894521d2137c53a86e1023e22fc3d48e1489bf01bc4a286e1023e03ec539808f011a26dc1d783a713fe137c54686331cea172c2d1859f022d137e7018aad00e601c403790e91a0e137c54286e1023e22b402b80550a6e0fd44624537a0d21b8402b80590f521fb43c589b9064a0f1c29b49b98c3628b404189e7017a33ec4dc85b099f716bc3724537a0d2186c701808313ce14dc2d9866b0cbe33be493892893ff380c556807300e201bc8748d070dc2047c05989fe936f380c556807300e201bc4a290e91a0e1b8408f89b7016601cc038806f13fe43a24dbc07300e201bc4a290e90dc2047c07d8a73011e0234782815101c6180c3188a91048a1764720868f0d3a2a544db81170b523ef24dbce03155a341c26f8aa50dc2047c446890511d223b454287f507fe3b5482f884d24be42924a2c4df154a380c55686e1023e03ec5398081011e01c4037807308a222fc4618a850f520f14540894514ea0eb44db8bef151a33ec72d8a7d111a0c5c4438cef1e0a34560718d11820e2a445fa8dc099df01c4037807301662fd46774cfb81f629cc5408cfb0196378267dc08f01f629cc4db83ad1c062ab4046807100de01cc782815101c618c454885d91c821a3c54a8cfb1ada29f267dc88d18b32fd47024bef875a18cc06c8f3e936f0eb404786030c363cfc06c8a8c928b380c556839705e226dc8fd894493f7137c5528e03155a1b8408f858d117e1ea44fd8a751c2a29e42288e93150927ee7018aad0dc2047c46183c5117e1ea407d8a7300e201bc03989fb151a2fbc8748d070dca12147ff92450b9d2fbe4fd8a8d0dc2047c45f87a901f629cc047808d075a03640a8862f1c6635f24fdc6e1023e34dc45f424384862a924bfc07100de01cc336866324ee2a324a2c88d14f9247e49584c1237903ee07d8dd49207112422782c305e903ee07d84df15491c9e3a386e689bf380c48f8aac8487380c55686e10126024443b881b18b1030606085b2845b16946dd40fb81f637520e5c2290e2103ee7018aad01f60e6474d8a8481f708b454e8e03155a1b8408f87450e4e03ec2288a8503a2090c387870d0426072c3d488c7078a113c2248a8105e20ffc2008a7514fa223418b89fa83971b9c0e586e488a323dc65142438e4e08b454e86290dc2047c3a28841012202340e88fef0dce1b940f4848503961c446e382130b9e171c82980b3152204bc31682430f0234520e5c1d10c52137a07dce03155a1b8408f807100de01cc87480fb03961ea445f88f7150a07447f741cb80e601c403790e901f61fd4393822d153a18a4370811f0e8a21047ac86e70dca29d40f4848503961c442288a8503a2137e26f8ffb152111467018aad0dc2047c47b88c3078a1144475887d2485072e242807300e201bc874822d153a18a47018aad0dc2047c048808d04261c2c13b8dc70f02173c8a880b31522414c54288f713fd03ee39385ad045a2a743148745145a020c4f3870f0e1a417c07d8f590dce1b94425884d24a607f423f858d0b0a0b0424c898f132e25945f3892b12fe014c11480ef03960bca07dc22d153a1d14314905f0e1a1c3c7018aad0dc2047c516808313ce1ea43de88c7117e0f1447b91a51cc22a140e889e91c423d442b181a7236624bc8e181cb128a0d3407d472780e201bc0398a8d0e4e1fd448190e917de1ea467d4bef845a2a743a2870f1a1e212c426858505822fba67dc6e1023e36bc1964903845a2a743a286290e4e1fd482f870d0e1e2a347018aad0dc2) (ReplayFast.packedGroup 6 0x20463e8a9d11122fb439b4d4f824a016426c84a498b331645564d2b9116167c4434d1781f62a641f590ff1a552fd67058aa917ea382262cc7a90a6e30d45528aa10b1a1d9481f4bf581f62a643128125090a0204724853b18b614dc37b8337154a1fd42c684e7095e30d455087f7177b2a7444487368a7719742dd9239245d147e91c8a8d0cba04942428bbc866f1ea429b8d9515490cbe05a832685030e3428f4125824a03ec54c808100ae016437f87a90a6e30d45528aa10fde1d941978a9d050239946a78a7485030a04548832f153a223c04080fb1532049437f8537154a1d942c687a90e0607a42dd808f011a01c4037807321d2212c3fa87391bc2404480f8887197e095c05480a314fa051c2e7837d257a29ca197c08101f62a6409286ff0a6e2a943b2858d186a2a843d48c148503020407d8a99024a1bfc29b8aa50b1a30d4550832f153a18342e984d90eca0a0468b805700b2020407d8a990dfe14dc61a87ef24721c0c4448fff0b9e221c19b853b203d0a0629b8aa50f52174c04080730c6a0a04556888910961fd453cc4d10e6d0cbe09280fb1532020437f8537186a2a9463e8aa0845b01c403780730d1e1a4462c8a94824b08b43a180fb153204943b8876d154a29e437c832f154238243d6c08100e2015c4158c0a865f29d402b820b15220204047808d00e201bc0398d8b0f621ebc3d68aa9113e2ab44448d8f0d222a546e78bf514fa221c1c28319066e0cbc5408117028e374c6cb4d8f8b1a1834516808313ce38a488b86d50cba347c2288a85039246e43fe87fb1255362e7058d4f155129e63a1822d024a03ec54c877114ea1db45528a910102015c02c87050f5230d455087ef12fe29e46a7c58d10963a4c6a787f5150a2ab422888f711120ca4474497f8b1a183451680830722212c3fa87f90ffa1fec5568e9311122a1447b88eb11d20ffc213868f14fa445c36a8c0906a2066c8864125845a2a443a180fb1532020454e897f154a04948fb8aa10e0a30d607d8a990faa3752092c97f09b21e1c54e822d1522183407d8a99040e09a40928c351b1e2ab261ac07300e201bc874837d14fa0e345428091011e015c02a8e9b0963109c7184125845a2a443068743153a12e44bf8aa50b1a01cc038806f01f62a6426c8787040e43a42758c7d154209a437c81e91b822ab40928a7d150234cc61a8a85120a2aa2092c07300e201bc8748a1f078a0c9c09284b11551049607d8a9921fe197427186790dae362c0928a7292ff08b45488a9d09721d0c07d8a990ef625fc53e8d7114e925fe29b80fb15321dec040897f045a2a4454e8dc1155a01c403780731b9e2a546ebc6911875373e446808117ea321a6e0c60d1b1f1a6c6854d6b8d361772116c0fb153208b4552877b0eda29d46b5837707220e6c1c28a7914e629f46c3c3171126041c90e4d6b845a2a9429b80fb15321db454e877b14ea1d0c0388d6b14f208ec6c38dbb14fa087c6e0888b155a363c550808100e2015c38787f51815370678a80fb1532020429b87052022023c0468887066e0cbc0a34dbb862e224c08383a106e1361e07d8a99010214dc382901103d229cc01d824f043e29f44498081190d35ae1168aa50a6e03ec54c877b1ad535f608383a51d5d35ae18f80fb153202044bfc0570cc7082c382453781f62a643ef8dd4845b21042e985bb1afa1ea429b822d155a23fc45f8dce845b35f429b87a90ba616ec07d8a990102222c11688c70e0a4044199c08100ae0154443833307e908b62c686251afa14dc54288410ba616ec55489010f7e08b471486d50cda25fc0e88a8d205229ca116c88b0ba616ec3a1808100e201bc039868f1cc61fd44288663045a2a52331c6630d261a5c36b81cf214914de6be87a91ad62aa43d68aa109b235ac5548841010201c402b8897155a302c04080fb15321c14048808f00ae015441587871d1a081c29b88dd1c6135ae42085d30b7603ec54c807100e6316c6c390ff1ad60fac41e8a810ee208526c3c5d30b76316c6d14d7d8b1a1d0c705884b15521fd468d8d6b81f62a643ea8d6a9a0b01cc038806f21d2186c7058aa91a0a3aa45398d871afa2ab26c3c4850ba616b407d8a990102015c44f8aa10faa1c146c5820a9afb382c554807300e201bc8748ea91afa2a146c38a809b63186c04189e70ece0bc47498d9304a64a1c93d4d8b81f62a6404086ff0e0a1df4134863523e5361e24280fb1532020469981e90e0a1f547404d7d9d52121447b8a8101f62a6404088a720a22a826a7c769208134de0718ed29a2b03ec54c8091011a1dc46754bff875a0d1229dc07300e201bc07d8a991cca43a404087710e0607a42e385cf0c7202cc29d8bff14f934461038d0787520d025ffc37d064d12c661a8a80853722244434289881a465208fc29f0536093207dce03155a2ffc53e888d01023a14037807100e603ec5398289011e023408f81510c06051c0718bff1a2229f2121c8650dcd047e7018aad0486375447b8a8500e601c4037811f21d20e3405984b09a07183c72044b19b9a0c9208fce03155a2ffc53e888d0512090c6ea80fb14e60204038806f00ae01cc4fd8317110e047c45c84b1068a02cc06c8a8d0b6a16cc24284950cbe2a2454a85a5152233ec1b78d1b11ba302a67dc093011a038c09a8dd70bb512c608f8e03155a))) (q (q (ReplayFast.packedGroup 6 0x494544807300e201bc11690e907221dbc54e823f150a28b4048808f011a020c4f3832914fa0ed410f8353069e038c1ff81a309622aa447b847915020f140fb8413143e0c940f680b3012e052473a86030c622a3454880c52106470c271c6990bad12c607d8a99024a2a243bc8aa500e601c4037822d21d20e443b78a9d150a0ca453e821f06a60d3c0d18743145a020c44e85ba86533754446842701f62a640928a890ede1de403880731c8a23dc19488bf11d630d441c43fd8942173a02aca85045a0244047805700aa138c1fe8a7d120a12c21feca8509c603ec54c8125151201cc038806f045a43a41c8876f153a0244047805700aa087c1a783ff08e611ec47b83fc8b773bdc6fe44e3845a08fc935422d845a17a453a84e3072e2a12271c9fb01c617a453a85df152216ec27185d893f708b42f48a75070a29f45408cc511462ab22f4c22d06ee049454480fb1532024404682070efa09f22efc22d024a2a241c2839b14fa29cc3188df48b7708b434d8aad1d363752116c22d0fea16ec07d8a99024a2a243bc8aa50ede2a743fb8aa1010230d492b422d845a2a142dd874301f62a640928a891c121dbc54e877d14ea177c6fe8a7c8bbf0e7454089051ba116ee70485bb045a2a1407d8a99024a2a2404080930122023c046805700b2177c28d86ff0a6e30d43f7845107d648e447b8637075611f22efc22d150a14ec2288dd48a7703ec54c812515121284242805500b214ec34645bb845a2a140408d730bbe221c4458aad0ba616ec68b8e2a8bbf177c2428249151a138c038806f00e6169463145df824a2a240408093011a177a124c5d30b76049454480fb22aa2a62116c0fb15320494544824914fa08b42dd8e0b155217a43a1877d0ef21dbc53a8aa5153a0bc42de89fa8bd308b4548812515120204049808d18b2177e28d85150bd2177c70f4c59845a2a440928a8901f62a64040848509422a346b98cfb11162ab444f8aa1186a46ec62c8a7499f7138c040807100de01cc7748c639a4a2a5262cc22d1522092453e888b111e2ab49318a9c845b08b46ea4c2d8cda3aa2116c22d049229f407d8a99010231646168a8d18c61214754865d19f61c0461a8d1a99f703ec54c82070dfa29d446383c51502228c8fd8aad1b3a2a92631c0fb1532020437f87030a6e30d41038aa5154229d444f82f10ece2ab42de8889153930b662c822d10fa092453e84e301f62a640928a890942315491c85cf0c6602cc539801583a20052116c22d1d762a32116ce0b1552316427180fb1532049454480810126023461686ff0e0614543d48537186a081c2578aa5154229d42eb889f05e21d9c347822d155a213445b8db6985b0204038806f00e612147548d73185931661248a7d01f62a640928a8901021d0c3be87790ede29d45528a9d05e2087c12685bd03d21c1424284a1151a3aa432e89fb918e0f148fd8a8084930924271c62913f629ca124c24919f63aea124cdd5151a03ec54c81251512020427187430efa1de43b78a75154a2a7417885bd19f631641248c6322fa1c1267dc88d1c1116f63d48c350b7a2132124ca9101f62a640928a890ede2a743be8a750ef22a94178831700e21bec11d82490742487467d8d2684932a44539863722be38fc1ff82490bb5349e18b834306da0f141ff844698c70c5c1a2834707420f1452a8a7298b302048088c8689c72a3418b80fb15320494544808101260234038806f00e6138c54888931dd22a5432f85b1090a1c0c37f8515040e14dc61a84af099a29d45528aa1153a1d9c60c44e3951a04945448093011e02342e984e3111a2ab4693869b1da618dc2eb80e3074212bc69e44e3951a0c5c2718c63074229cc0e88c5898c72a3427181251512024c047808d18c608b42eb8dcb095e038c69ec51522fa051a271c08124ce138a631ca8d0ba604945448093011a29cc31b81d10a363164242853a98b30204038806f00e608b43688c2d8cbe499c54a4bf586f20c8a199c0b30b6d04966ea83330a6e049424286251c062ab46ce865d247234f23d6cd3315010cde6d783228667353c199833717ea1eb491c897f91fe22fa3d6caa9066630b228fc4b717950cce09284d900b20ccc7ff84a48667049426c8059094a0cdc1998aa10f5a2a7455287650c4a163409284850102147c69590331521147e6f08095066e0ccc55087ad153a2a943b2862500e6136409284d317ea2a142c68485010228b4041807100de015c4f380591ae6317405490e914fa2a04146838d08021e943d0852d0fea318c94484e71bca41bc8e18a9086670cdc7058aa90666147c4634333954a0cdc3b283330f5e1ec431280fb15322fd4542858d024a1214040807100de01cc1e2897f153a222462c8a750ee21c048dd81e921d2287c53e82351e7a139a62cca2d0106279c17891b9072e113c3fe87fb17db07246ab497f97ea020402b805518fa2a446a78d2b1ae60fd2199caa50b1a0ccc60a8a9c8667049426c8059094a2a947058aa9066e03ec54c851f118e22242c68bf500e201bc039833315222fb43b88d8b14ea25fc874433381f62a6454280810b3e0ccc3808e93216d0cde552858d024a121407d8a9901021ea461a86f7154218943b28c5917da222c19b87f50fee139c7818a9c97db13640398a9109a22fb26c5c081111237725f6c7650b1a) (ReplayFast.packedGroup 6 0x196c329818702d9345e030868c9a2b2cac3dc8b249a0b029c0b64cfb80aa23b453e88e899b32bb45748ab115d632f61c0840121d932de5a68c638eb6125430c8d4098bb0154008803298b32bf487d8af898ab1c343a5874515c530d608080e102a1153e5de865b0ca6061c2a7868c977b15a42a28598955b0fe432d8653030e154c3464aa984620db2552c1dd03be0624021814c954309fc3d34a9d885a2a4254cc6b9106223a2548c83311d52a3616f8838951301540088a26950b145c28c854d09552a06168827a94fb06e46104a75808609f2539c04304f5298616e8a3180aa3e5a516c0550d7600448ec803500660dd23e3c3210f8d283e3dc8f58871f0e3c8b34a0b86f6302239fc7451dfd1cee3db91c88a6f21ec29b432986360ca2344c73f0e751a1634280630d111f1e00c87c693f73fc47ef49e78eb6365202fc01b00bd217600d885c920b1d546fe484f805e470a3d6c02d20611e46043910c8e47286481e460d8c1a433237ac3891461198e3f08e548bc3186482345df8c1a43ca2dec74b148114ee2bd8fb28a6f220475244b1911632f21e8c08b14150cde01791aa8653224c7bc42f79056283a124c3a31a4108b62b884d2824b1bd47fb40fb814e46b2049c0550022274a047c055002228d2046c2f70101020e05385e0810301540088eb480e70334058407180aa32da037c03f04a5016630d91d080af2d8c5ce8ed316e1015602a843b045a049454480fb1532020404187430efa1de43b78a751faa2a9454e82f10b7a015c53e821f049a07a438284850942141c02c405780aa03ec54c81251512020c3bc8aa50efa29d4178807300e201bc11690e900ae29cc6e68a5480af015407d8a99024a2a2404187430ef22a943b78a9d0efa29d4178822d0b7a020402b808d151a1284331408d81f62a640928a89010601543a18779154a1dbc54e877d14ea0bc411685bd0102015c04685070cc502361248a910b5a03ec54c81251512020c3078e03155a223402a822d0ef22a943be876f153a29d4047808d23e6024c059814901c60d746e585db1b5a38fc3fa848523721b1c2d84093952203ec54c81251512183c3b78093011a16d424287230a25092602a80fb1532049454480830e861de4552876f153a1df453a82f1045a16f4040808f011a015c12481070c622a340a4861b016616d4242866281232234443408380aa01cc038806f045a43a43d680fb15320494544808103d21c0c2508a8d090a186c2d8808101f62a640f4870300e601c403781251512128454687010cbe2a540418c5d186a2a8444f8aad111a499a041ce0b1552015421d807300e201bc11690e9024a2a2407d8a9901020244047808d14fa0de4194860309622a3483483d1023218c45488d490a76121427885b51d5202cc32e866b066e1c043d48537186a2a94550889f155a020c19085df0d921b346e580e3028e0ec413b8213232a1104429884f0e9a1fd45de45df80aa3acc852844e810701cc038806f045a43a402a83791a9241a45168091011a020c4f3832307aa36c48268a7504ee084c8ca8409087e3acc5e5433780e601c4037822d21d203ec54c81e90dfa0cda29dc07300e201bc11690e914fa01541bc83290c06049454484b1151a0f443188a911a9241a407d8a99010228b4049808d0106279c38186ff0a2a07a429b84af0646341455285d707aa19ac82686990d9242945e58409089912c602a807300e201bc11690e914fa0de419486031c162aa40928a8901f62a6404084a1246648e438184af03d2371c8a9832687a301541168a7300e601c403790e914fa0de4194860301f62a6404080c31bfe07a46d98702865301cc038806f045a43a453e8e0b1552049454480fb1532024c046851b0a3231542428a8d0c360ca42668a9107a2045473d432981f62a640928a8918aa024c046851b090a016453e805500e601c4037822d21d20de428c843b0122023c26b85df0766391c0a480b3064e07a4530405980aa01cc038806f045a43a4546861b08760ec42da91f30f210156542807300e201bc11690e9024a2a2407d8a990102015c02c805514ea1df41948a8d09423154919863309621c0c30184af14e614dc61a81e907262a843f79239113e371c55685cf11ee02cc66c432981f62a640928a8900aa29d43be8a8500e601c4037822d21d202440468e0b15520ca4552853b06ee0df474d827b14fa2ab410982351c5e3b0c54e453b950a03ec54c81251512015453a877d1c162aa430d807300e201bc11690e901020244046853b0cba24140f4827d0e060ebc2428d3b14e52416039807100de08b487480fb15320c8c1e288c321fe23dc6d1453b81f62a640928a890efa382c5548329154a0244046853b14fa34541d18e2f153a241413d8aad04263b0a29dc0fb15320494544877d0c3601cc038806f045a43a40408091011a14ec0f4827d0e060ebc2428e8914e514ee039807100de08b4874812515120244047853b064e0c8c53980b3078a0ebc7828d9108e517a624287068bbf03ec54c812515121df4048808d00e216ee11e827a80ab01546ea453b80e601c4037822d1bfe43a2258c125151203ec54c8081198d015602a8a85150208fc258853b186a3a0229dc0fb1532020437f853b18b512c611682148653024c048853711f621e202ac22d047e49ac02a80fb1532)) (q (ReplayFast.packedGroup 6 0x1fb28afc2f122bd481e46188bf240b1f947f251f3808a144a8e2c87d00b5470e1f88346a35b22a459051ab8e821ce43b784d0a2ff20dc475517d8b3e168c51c51738ede02328a9c89b16cd445e4528b6c9c330d0470c8346a2230a8c912510d853e4a62057c9d7015e43ca87dc8eb11da0b642bd8010a1eb207440f8010a1e703342dc50e7a1ce2b743aa8b80a1cf1d1c3b08ade80ab015490f50d580aa481a866c0552431329602a8ca4801f01540074fe580aa3f92649c05519251f5e02a87d69e6301547984fb780aa3eda678c05519e110ce02a84329f6b01547da4fa980aa3ea25e4c05517913dae02a8f6a9ecf01547b34f6580aa3d927a9c0551ea53c7602a8f1c802301540084e3d80aa38f23f1c0550fc538e602a8e38933b01544ce4cb180aa32c2646c055191931ce02a8c72986f015461b4c4d80aa3132615c055185527c602a89f0984f01546134bf180aa2fc2022c0550089011e02a804698430154610406780aa019a5ebc05517ad25c602a8970a16f0c8c19386e902f6150449150a58e8e07f437382a3064542762658688a0f701545188011006e1a22838c7470dc937a61d38de8a0df1f3c3d1505380aa19ec33b8066a0a3168c0194e598c263962617c0d9185d055e4918157125d411e15a8210a0330e9c80c5041856e0d1a81fc6f517d540f6475903194c20dd2808c0551c7a1fba7ffc055040e46ec3818555243130be02a91cf068a30bc15a819307f53fee15c82b706913fbe06a83ab1f113f7e30785b30da2433c0ba811b03a6031c49c89549a031b3c8ad8d009f8f015447588e9096206f421690d49f6701544b887a094fb015444883710e7a29f439c4f978aea3e062d2865b128a194c7bcc1871a093cf616e82389e6712ac03282109e2b19dc32c4ec7881a234a761cec3173a226c5bf4ec3912e22845be4e4980aa00445034bfb80aa39547248971032222f43e787d50f522fec72d8fd1164a2cbc761887f11123b1a761cbfb1caa396c7e88b2f1c921f3c73c87d5164a3b0c03f807b106623ac47482db0d7e3c543a2875b164e2c7426682f69e2b01545fd8e551c9225c43e78e5b1cf23f445978ec3106623ac2148b1b00f601fc47486bf0d1e1f545928191117a1ea432e8e290dce386c58e81e9156a0d1c31888851e070c647524ec380aa2fec72a8e4912e2396c7e88b2f0f9e1f545928191117a1ea476188eb11d206f473d85730a763ec436e8ec7868e2e947194ec380aa2fec72a8e4912e21a0c58f8e5b1fa22cbc30d87cf1cf21f545928b2313fa29fc0c681910fba22f43d4865d0fea20c44158e7b164e065c7ae8745163a3b0c59086bb11da10ac2178b1b16063c0c7638ab50e8a16c470d85b3091e1a4c05b8bcf0e1d3c0e5928e3306913b0e593861b0d223b0c21781b91e053b0e593861b11da06ec7618f039606371455a8ec71e0a3e22761c31706ea0d1c1a182570475392602a8bfb1caa396c32e88c107e23f9471e85491fa22c7c5978ec30c3637ec43d88ed11d6271c2bd88330022304c7244ec787420eb47638b029d8701545fd88c11caa396c7e88b2f07e238f458f8fe50a92197475d82df106239ec0dc81b51d853b1e4828ad09d873a043d288811106271c05880b301962ad430e85b29cf7015400889c697f7015472a8e5b0cba0c7c7f388a91526284452b8e7b078a0fac1f88fe5117a2cdc71e85310a922d6430d8bfb07fe3a147418e791d761fd416f883110562a545bb842f0e9a2c342d883830b661124223870d1bca0d440e782ef08fe4ac275dce810f453a1643d88e30f3d2fee7f38bfb11523f9c0108b770c36295c5088a930fea206c41988311cf22a543a685b10b661c3c386847f1d0a23b4445888d16ce2c3474dcc4b1d2b1004744c3831cb93a160cb8a1115261a3c35d8e1b22b61b3c5b385850bb2433c5e780f7018e24e44a14e8390361e8c4758e8185ae0a3273dc0551152395472d8f310d062d6446087cf1cf206440b88c5316ea1ea432e8e7b161a22a452b8a111526186c3ac86e70b6207a4247849706920ddc2d98e8115b60ea41d68b37157e100493f8e1b03a202dc1a783511aa6353492981a521413a061bb88a914ae2a4c7f3805f012e02dc1a88353157e0ffc200821f0756008459d4e7b862e0d1c1a181e9073e41c456d4e79965622a45bd4e5b80aa19f433f8fe51e61395602a9205117d394e02a84a121861bfc3818f7d0aae0adc0334e4d843e4712724c883110206ec8884e478ae214b271fc1670ca938c65f589070176056404e4c478eee311a717c10d06e938ae41b88f29a0b06cc6824df5837a37d270fc76d0e71385630f875f1d05382e3b787389c1313242fb4a738efe29ca702c0cd0202052a701c38715d137d60da86549bdf010c1394de191522baa6eec8a715f53756217842d21d1374e4538aea9ba3248c4af834f1b9f087c11281fe9b9b227457f43dd87ba492445a45898b12124c2734dc99a3e49fc4954dc78a2214546e0c0430c6d36de41388e89b6737241ba4db191462baa6d1c89f15f5365e3af86e49b23042c03a45698ad243ba6c7c0ed1561362e07e80749ae70a9c1864d57839245026a7c09517cd1d2625c87490e1935062a4852e9a7b181434886ce941f2cac5928ad1141e2c9a693cb2503f62b42692cf81159d0e261bc8389159d34860dc84309a37) (q (ReplayFast.packedGroup 6 0x4f649ed53e5862e27729ecc3f9275a4f947b493d90cad4f9635a93e38ca64f862d480789ed300447b484aaa7bf0fe49e893a30ca64f649edd3db27bb228c44f8b28a7b7416c59753d991be22fa9ebc1e904e54f5605093aea7a7029c01953d18b5201da9e7c5fd0d894f365a7861f16bd4f2e5968aff1682299457253c983d21ba29e3c06300ca0fea9e2c5e309a14f0e7d69362a78306f40da8cf4a77f0bc459c4f879f0e2e1c5ca87ab17314dce5c48b971ac62e6a9b8d37326e14ef67ea832525fe4ee406193bb9612301c56b53b9955e301c55953b7963e0cb455a53b585be0b5c3d053b395ce2c041c88ae71722301c58c53b18c362d929d6c1bd036a195a7c8d3ad042a3e429d7c18302d94eb610a8b2ca757141c2e553a98dca2c929d3cb8d16a231045b753a58b4a224c2fb53a39f5a2cb44538b94a74305340a7818901c14bfe5938b3b25fe2be29cfcb2b167e2bf48488ac6a73b1fdc482539b96c22bf469d8ac6a54f223421392a6a733169470e5397989a231a9cad25727270e741a053919f26228c596538f8a0e13cc2fb538d8cda2d6a9c5c8c708ae22fa9c4c6b50cad116622e845910e94e1e1d591ce9c1f383c5805385912e2e3a9c1c6e9170d4e063748b889c1f2b9c7078b88a6ff2e7434d8b70a6fb1a6c5b4537b97361a6c5b7537989722db29bbcb6f0bae4dd65c684b916a14dbe9b78b72a6e7225c44c8b96a6e32e7444f8b94a6df30b45b2536d95c62e148cc8afca6d72e645ca8db9170d4da61a08347075a037a9b3cb5b16be358c5b0536596d22dbc6b18b6c8c234d94302861115754d965ab861d15794d8e5cc8b7116a62e3c63e8b94a6c32cd459f8b31167631f459e535f95f22bcc57e8afb18fa2bba65dc88919754d765cc8b951ac62e1a9adcafd15f6358c57b535986ee0df41b891d8a6af223c2fe524b8022492a9aacbcf069d4d4e528832d23393c7603385291e394d460d980a7022d4d3e3a3870ea69b1de4663534b882610545e55349840e0ea41a453478e9a1c329a2c21d101a1c3a9a1c2ff084611ea9a0c30b0eea09ea84ac3f10fce2302622c21f0e1e159484a8353069e3ca426181a318894cfe2d091c11eae196299ed277068d4cee33c85a11f6a22fc3ea8c93030a063c8e086591eae173a99cc81d103e317299bc87510de0b34153877b06194cd643d91031e3949ae033925724d54cce4439331863200da997c88306894cb636c87370e821dc411c532b8b4e042c3004cb98dba20ac65c4c8f9096323c2735329a2fa18bc91453278c5e4c7c06c85cb0aa638f47f2932584060d22946c1cf03a24a32991c917007910864c58420a64305d43c8531f81b24a4a6abcd5708994c7632e8d66a6371d0434486d90f114c6636c87710e71406e1cb901aa62f06140b7531585b608e2988c89d16054c3e1fc851497a32f4462b86bb0d723172979c033128948b647a922ca2e71b648b94fc781fe0ee27cec6d90ede394a68ec58d237128b65728ac91f3a2e62399c7330d761ae468e88df11b63dbc516888301013dbe35d86b91ede08dc7e38883006e1d027e3c23725dd3dbe18d8011046e38ba68ec7330d721aec68e810d06360044216903c9a3b1ccc35c86bb1a3a23ac7e3842d084e375473d8081011e1b6476aca6513a1347639986b10d721aec34787f5106e208441588e7184e298451690e9139a004c4418d1d13b61cf47f989d10ede2764714858d0cba3dbc4258ed515111cce39992f31cc620849874733a5be1ccc216842f25991cce96f831b11e61ccc71752f3a62223cc97980370c022214989c03506e94c46216842f11ba01e401992c6a61f12c44ef88ed1faa0ffc216842f1baa39ec008808f139a45ac009530d98b6230c1f78c92a617041c1d2836a80b720a402d4e098c5a3822984c97d12054c1e1188374a60b08c41b55303874e4bda980c77725f14bc696f86bb25e14bfe8488ac2a5fb188c8c552fb885e04241ba52f9906a42726aec777046a13346238bd30d12220497792f31ab94bde21792f582060daa948c82125214bce08792b0a5e34b7c35c8010a5df0dd4717803286cb10bc1b252ed87b21122975c3a7009205225dfc6d9177d4ba66218922a5cf0e8c2ff52e5989a2312971c2d110e94b860088a12a5bf04342d38600a5bb10940388317073a108c62e8370a5b702dc02f52d9905e20b462e48259046209462e52d7816604aa96ac95f12454b4e35d810f0e6618042d38074a5a3208447c88eea59f0c5c1cf8ec0a59b133c0088036a597004451c52c9862e0e7c2ff52c7a0f6020438c88810c014b0e1e59140a583064406f431184f609e41578310a57f20c44794aa9862e0e7c5544e77873639da95ec89d16414ade31c85caa56b08dc216836ca56320d441b8c5ca54f240447452a5899217e26d4c61b1b514a660a392898302077293dc81f060221ca93bc31914250c3e167830ea4cf10ac47548bd917a499a935c0d50685499e1a180d5191917fe11a889106e117e62fc85fea4c721ac42f82baa4af0fa41f38066a49f14a403352498b52274a922d239156e0e0c559523987320e1c5825233958a0e6459e522f914e2294591512f806a44ba916ccb1240a489646088bf0d023f92654c2351122109c0118ca90206220c5e98c27197d487e448842d1c5548661f5887f0682230465182b70aae) (ReplayFast.packedGroup 6 0x10c2070c4ad246a0d743788c6b2132142c3b7877d01c24f6a321c87f1e0503860de86430cba0ffc24286b111be239435a8887290619fc61b8fb5001e47341e280e1063602a405183b12162051c9de40e187fe03849a98117076242c49d093bca6a710b4a0e93531ba9520e3589481974651fea00889d2821474603b91d0a8fb2c7c4518b64a8f70d1c1a083a101bd51d60c88193068d516e03e945aa8a30e7ca05544ba4ae4d22256d23528aa0d7437d86f1246a1d0c63590990a1613cc3b7877d0ef212b49ed542597460854a00c5b1163d4e5618b9394895b19749cc93a3095a2e8c24285b116be2d845ae8ad727ce2c2261bc8f7186d12b65d1867f0aa61974242842f084e10b444681dd095a22142d4940101c2037c7f283a1068150061ff941d0b622d8456b8abb22be2cca9dccb61158e37cc57e4f918742502a256d45128a6221a1aed44b246a4ee432293d9037a31a482986790b8a191c32184ad0aa612143a184a70a161414a0094250d8a10e421b8f2f0af6514c3d180b119ae0a9c1ae8367286209cc7c854258cf206f435a8e3780222a2471b89d0a80306f43a1877f284a1b1421c843728a65004a3a5425837a237c47386b52322509421853b9a46a31a49dc94798cf251de7c9909e9ebf08545908b031ebe2ad2a3ac21527fb4ff45925473862e5002a24c1b9036a01d418d80b0a77348d4a25945918d219e42e285050a16141c2a9918327725124215842928df51bca38c831284551be7a09422a89319e433d85a1289219e42d083ff120251a416f88e3086234840d781b50292196c3cc922b1ef601d2915d22b28db2cb45a08aff21222b22915c89d16362ad49158aeaa8d70f4c1e68aeca8d323a443d887f1d0a4ed432584311a42513e0588074a89310b421792a7289e20c43cc9448a77348d4a2594590a0a142c28384ad0aa6460c242881b0956171433c90531e824ee4a33c8f923214ee63b9877f07fe1d0ca129467086234840d78149076e01d477a8fd528c64bfca3086e9277250246928c092159519e3bf877310360ffc16b82d110ea01dc9f58ef506ee5196a31889d16062c9c6038ad0a8c72c5c5c78c0715c9518644e8b24a84b10bca1254598aa6129a256d2350aa6460c2d2945911161ac42fb850709595166a2592350aa6460ca2c81bd0c8a1abc9ec843918ba224c2558c3d094d51662d2944b246a154c8c184ad0a0e17dc9d285f910f606e49da8438895b16942a984ad220619ec2df9458a8bf495c1a152e385be4b8aa2ec2350e81516e03f8438a8b317e4a2bcd050cb5512e91a944b28ab19e49d15453863601e2a28d4511eae51260089448a8a301f40da8f570cb5513e1ff842f084e22340ee8887283a0c6c89d89d5138e289c1e68ea0a89731a491a5449a716196aa08cb631d522dc29c5c187036a05b271bce37002548d69c594110de24ed4a2593c1094648d4a24941128964f049c586f1276a48d429d9422a46b4ed467a8f4d02da271c0c288c72469512e9c594110de24ed4a2581bd0a7650e424f944f1512512645f93972891513e0de924aa3a3004452886b117464742a25d38b28221bc49da83ff090a50e428384f30efa127c3bc944d1e9a00cc4e680130bf2512c87f9397078a406c51a4f4d8b523d34008544d836a01d42d48654a89729445138c2d147150e6a149433094950de528848500b150469c5943927825044a1b88c7117e511422b944991be10daa1bd411271650e49e085a1288a512400891c10af64f549d59436a89327cca08938b28724f042d0944797aa508aa1bd103286e129aa22c5a10ca6195488193d5275550469c5943927821684242807f276a4f64881887b0a5201dc28384f30b964f5404f8cf5187a50443625443864a2c02a08c2d105ae1d0c21488df117e5044a20c1e9287f1ba4a1ecb25287722745c3543987f24eb49ec943527c2194c2bd84ab286f019475d543587f23da432c84ab110250ce0328dfaa7b30b7c7e68eba9f873f0c544538ba7b24e2c9d15431a4ae388e18c8e22a85f2cbc44e8b9ca85b04e4139542b914639ea41dc83b010150a62a384a4a7f717ec9fd93a4888b3174222509fa13e2cb2856cb0b215a2b62a13d257068d5056358801115124b2c6168a50a7b34f649ed541181a603441fb82bb00cd503e4518b2093db033c0584005800a27b2516ca2d16a54f669ec86f128221684a0788df26764e8aa07d415111a503aa08d41111be22fc9d15425885a508e73d889d151150865908f551569507e8e88a50a83b05241ae8150a8370854597541995fe505e1e3832ca8235044a0a85a927a201d421854158caa194c0da8f57282701fc2185411a7b21bec378842f111a503c44285a9006a00c4019940d06e2195c9ea816d00c606140c084a5068e141c3be81490771503e44386550ca602b4a06c0791ead4f669ec93c10b424e8c99f88bf27aa452428391030ca6237c9ed540b862e0d12a04cd2715d5501e1be8324a80b2c5c57f8b7114162b22a01cb1906fa2c02a00c39d14e14ffe357889300223a929fecaeb1a4e1ba29fdc10d006d4fe627984d0a7ef227459553f5814e044a9f9cb21164e31f458e53f196522c946b18b2aa7df0eb41a153ed8a0a15342cb53eb90d61dfc47c820f07ee0aea8b3d16715894fa60088012a7cf087c5f453dfa0d2410a9ecd3df2746))))) (q (q (q (ReplayFast.packedGroup 6 0x2ad4581924503a2103422453cf965e2d0c58c84010785383e44085a124aa0fe47ca4d73a94a35cc3b984f30a0e038460594a31b3a12143a192551856231c42d93cf093a45247f2946729a2063c1fa852b05563ecc43d888329be1b14797807b0376033411d83751c1e3d7e10a8f5f29cb2c6ca71c40d16054f3ea5184ab07f2018c03286530cb2443c3cf91df1f3e029c43d807f279d302ea528c0b29c322042d0943389560fe4a194c0b981651daa6fc5fd013e3a92a6ec319016153660b580749f8f0dd41b68fc7006553567b08a88a99f019c14680d100ed52cea5994c5821a00caa33c653297e19626b9d1030f0a20646f84c5fa46e0dd2605d4a51036302c2a98c6920a6129c2829467294a302c2a99183094e14149d980e1298a206c6349053284a171462f949d1ae61adc785864511061e8c7e682a905560d1c7b04d73a94a154c8c184a70a0a4ecc07094c5103631a482994250b8a12144ab88ef10f621fc7ca87a10c960a2c15482ab068e3d8403a8d7301613d8600889cd1cf643a44e8946b2341317e40d888d29aa255c35b86451f9a52d2605d4a510360384a67850518be23e4475919110ea21ec1818c0a9ae7038c7e98d25164a2b44a0490d9164d3496692835108022ce45698f6115d9317ea67877f0a0a141ca52881b18be21ec3cf87a107f2172ca6888d710ea0b346b954d18caa5114050807498bf533c28394d10efe0384a5294c5103623ac62f88831f2a0fe42e580a327d7274c51a89cd138e29245174c5f81c252944ab86b70d1e206c47594cf0efe5314a688507293a13cc9cc850b110e53648e68c5f076239cca6e849d0b96019c9ea93eb0f3a1962a6ec89d16422c0c55a91dd163d317ea6e85cb2452034c4ea8a35138e28bc0e89239079a317aa6ec4ab07f201949e38659041a536e9ea8346a9b3018c25585cb01b603447ea94d793a628d44e689c7145e100460354d1a94a533c3bf881b111a3144a6894d5862e0c6c89d89d7144e27344e889c7079a4682a68c0e1294a22344ab86b7103623ac62894cf0a0e13cc9cc877f17aa221ca6894d3093a172c03393d50cb253543ce93eaa9ab48a40698f8f2625534e1fc94350f46196416a8d0506e9534603184ab0b96035c06d80d10772530aa67c0e1294a5314a5494cd8d1e1ac4a65cbab298e532644e8b1d164230ec59354c796e22e3c6858b52a98b1dcc36e802122063e52a52d4a527b5467e442887d06ea0db41d0919ea98700cc1b754c1a67e4524a5fc1b727a952f625f85d6a97752ec3c2839f28a2096c1b554bb9122221c38d8374a973194ca4d83f8a96f08dc1ba54b5802200cc5188374a967224c2fe54b18c4a2c72a57cb53171e52b65ec8b70a9572c942038b38a953440c25385530ca5529e0fd8afea94b4e8c6ce94a38cf231a2a50c30310e9527e008816ca93b2cb45728b1716820e142009462a937194ca22949980fa3d5aa49cb8716a62e3c5b884b91d4d524647a93a29013100459c47f990121ffc3fc8b8a90132e344048b92a9130b5c16882baa6cf4d9c7549364a8f3223c2fb544f961e0df457b54258ef61dfc25353ff9106513a99ccc5d267214ac3d153b38d6a20c47a053a58022024c4e68c0723b14e663589398a46b2dcc44b8b7086bb0d749655045837231721aecea914a10d66358904481c30d64070835d0de24ed491a93a50b421924635879f0ede1de49f0883ca74b48d484c835901c20d7437893b5274a50940de8f0b087215ec9ff86c4a74b48d484c835901c20d7437893b50cba0ffc2428c6b09e61dbc3be877928f24e9421c81b90bf22254a4293b328fa3aa4a0753a5a74a51f4754940f16e551e6322879f0af620f284cc5bf213150961ac80e106ba1bc49da923528f25092a43c03104e5509637d86f10aa619742428c6b213213cc3b7877d0ef2521c21c81b90bf2509444a9484a90f19749d29425062e4e54a3a88ff290d0d66070835d0de248d41ac864511ce1e7aa34cea91471507644e8b1ea8032274a00525186820d2418c80de86b348d4070941d06ba1bc49da94890b42128433d85c50b7e19e4829946906b24944a48922b0856325c44394931d09325e18e8e8b192e0042915c3ff0862348491581af029209c40a5549181c20d7437893b507fe1e1c024881b0f3e1e8429582a727da21d447c922b076234840a652518de222247a1877110564fe49284359a76a0ffc2178427111a0774443945306360d6489d8dd51cf600c40a883c71d424672a34d23501c2522482986790b8a0d7425085a10de24ed42a99483292252643c3944b08622404a4288e328d152661ae86f101c2520c9da86fb10361e7c3d0852b05564fb41a3834910fe1164a428430a923520c444877110564ccc9285489a83a2e8c070835d0de21bec91a85530cba1214635876f0efa1de4a449491292f16a4a475491a76a154c32e9491085630dc3469495830e196ca49c52b284552461ff8485174616c458f8ad716c22ccc8058af0a91f16c4528548987fe5224a4788850c9251d43cf87a50d1a019c46e82ab18a5523ea418887063252364e989cd145e522e1c28c06a91321fc46c9475290f396c3465485910e0c6403a5483911a321aa0ec35d0de248d42d2888b110e41142df85fb26a702a4019504598d6426427993989e07411455d40e1a46a515407044ad80ee) (ReplayFast.packedGroup 6 0x2e8ca4e941d0cda5002a7fc66d16ad53865ea80e111de20cc0089437a86e2a22716ce2d0ca5534e37887792871474635a91d1144d530e378876f111250a425288870cb2018c745538f8d62222c329938f2851528e9db8aeaa84316a403a53bf8dd21b943de92d5a5aa07fa96ccb3f08022c5278ad501161113ce2da817d0b6102be05785a900ea13ca605d3bf15b913ce05785a1095601941fc88811bf613ca282c39f298513ce60584851ae6141405785a107f2528c2d484ab00c605b432b868f0952142c28388c7078a22fc2d2888510fa220460580e1090a316c46d81dd1d5a3ad427980df0676530c73944f38f062e8c9b285d901c6052491d871b25b23714a7040af8a0a528c60584f300fa443c7ab8529118e313445f88ff0a0a528c279910f07f2440c2839149016601f47ab8529118e0f142858fe50d6e19540d581b3220e02bc0a783770649363e079884e98d32dcc5b28b1923ba2b2a38dd421160513ce38d85052946302c07084851e2a1e043c185070a1613cc63488c7093a452445f9445078a4e5c7f280b327aa063c34788ff07ea470435888d711b60ac41558fb3110650d491d94d321e600447b982e10426491496c832506a6363c57954d3946a28bc4eb8383064950d604f803298d3528c24284ab07f2018c03286530cb2519c7458d050d1e31a40a986b50d6250d46fd883310f61e8ca6988c718b609fc1e281dd02922e8c96c94ff284154062008b32a9ff0f0c2009433966a3d5455b52d9a48a2c545888b0f160a2acc8388f4383a227a278ac71b0a0a528c60580e11e8650cc78a8789288a141c27992d929d21b127b4c3b714e11c6e28294a32972302c38d87810a0e530425583f900c619649ed8f6902d953f669d94e1914e2b127b4c8bf11ae3b3238dcc0b090a1c6c6b9cd7326e51c6e28294a32972302c07086b50d6222247ab865928ce1c6c4639149117e316c0c285070c72236c745949f094e1e24443823300ca3ab414783ad05c2099c997471b911212ac2548f6900c601943bb91e1106e3a2c18a828f05c21c6c4434505a746538428254f987520d12a37c2d90a521e8414594ce85b31e7c16c87a4a36f0df41c98ab2a1d7228c5924f3399ce1ffc71bc8a31655339e4518b268a0b302c282946e98d331a425583f900c6019432c910f1a0a37ec43d85fd1f361b1464bc7a300fe0a32282d3a319ce3c5460587810a0e13cc9cc8c970d6e14149d9850b01c212143a18f331c6e220c875905329ea4e32875c743090a302c9d18ce71e2a1e042838c9709e614149d980e10a164e64799849d0d6e172ca7c91b69c6f302c9d18ce71e2a1e043a180e10a0e142c64b84f30a0a4ecc9cc8f330d6e121487590530c8a38dca7dc8331f9943ae3a18c0b2746339c78a87810a0e13cc28293b32732325c35b80e10a163ccc24e90eb090a172c8dbc0b329f6019c07084850e864e3441982f9051653d4170825b04620aec1e294fd29fe46dc58b940715fd53fe587940715ed46de3dc91b6a9fb2c54a038afca71b00449c654fb81a253ba875c48529f219742e290eb20a553e62e580d329df01dc9c6ca890126274400990fb8f7241c2799c6b7090a31a425583f91746018c032865928ce3e7c745949f106637ec3d1887b246e43ec1668901271a3ccc13983af29de53465b18aff1a762b229c6c3a906860d141e281e90dd24e0c9c6943e992f302c64b946f890a1d0ca3750eb84065144875546fa9de427a8dece75029a0ebc0ee4c9798164e8c6738f150f022ab424e850509e6142c28380e1090a1d0c9cc94d10cba19ec2e29053192e21ec43f888d29ea51bc0cb91bd0fea43aca778b87144a2a9c5b88b8f162e2bfc374934f03ea089c386884f29db025403a50eb84060d1c1a29427078a0ddc1d6943f165a2d0458b8ac9080243aaa1fd4ed116946f60cb82930f42536415582a9054e08f403a80b1068e09cc04a80e301fa0ddca1f801b29de2cb45c38a6b154e2e645b88b8f162e2bfc5649071234e07d469f87bb109e347c8de892aa9eb20cc14587a0992f4ecc4798833192e1e6432d9441a9b2527a64bc8ed12020c1447988332766221ca7a8c9700ea53dc05480ad047a06fc237944104e553de18d8074992f3174530801f192d53d6a42946ea9e71c3c5c054f1913a2c9aa68d3a319ce3c5460587810a0e534455654ef9e5e53b644e8d149e5f22749d44f158eee3d0c36e94332206129ca54879f1e2a018c41781b7293d339e9d18c0b01c212143c4878309e650cc79785c520a6339ca74d4ed29d5339e3c186dd0e8653a44f983191ef61c743d082ab19cd53ae4448efc9e5f4e8c60587890f06141c279943325b20384242874329d653b4a7485cb01a63cbaa76c6dd1e86008435b88db05ee22243d082d5010153ae9d18c0b0f121e0c283943329a353442e554e9a13e085468a8b2528121bb296cc6dd1e86223ca3c8c570d66317496c87a10e820a2c91b54338dba50caa5ad4b527eb08c41b68375074e4fd2a73c83704661d02a5dc8f3279e194aa52c2030681526e1a18269068d5096a4d933f297e172a9e7c5751ead383e15583469ae7228c9f84c0b81c2529460594a31b3a383c6b994250efe018c0328547095252a432c9467221e231c63981531f3e029c7459149078a3ab487a94bb23be1e8c03f827f0d8a18bc9e788a31636)) (q (ReplayFast.packedGroup 6 0x538e03a9422a873223418b8c870b5251ea2f3c89d0a0b2b4459389051605016602c93db0bce02bc3b680590a0a22fc46386f111fe4e5c1f685471bf5179e05780590a0a22fc46395290de2179c3bd943909463d9e45f9527118d179e45f88c72a520f1437d86f101c21e1c615885b1f2a1e842a3942905563f942d08f67246e06140c786552292180c10a8b1d164e2cbc5758b1b2a5618bc2f383b9156a0daca718f50aa571a3c6858b20aa53127c3bc9527989a23faa91c6572a4605b2a92ca3118ba0daa683d2571a0d548e2d48652aa43514c1ba53138b524c4aa8fc8a31651423e8478b2e98ff169463f551d965a19b458f550baa162ca2a8dc1b30c0154664518b1eaa2f228c44b8b2caa2b0604745551381ae172a63ac52b18e9544614582fb0575543e34d8b20a7e72c041c68b42a0f341e459f53a7862e0e7c1a0539b963e22745b1538f8d8e21429bbc1851d151416a3b8059815e1bc402c8c37117e231c6ce850526ee4e9c9cd93f9030a3a2c443888b11ae194c2a38fe5111212143a1938f27e5542e58e8b27164231f459553f3a7e653a65959441914e2e4a9f9cbab26f2229c9f9537997162d3c809937909cd4e3e283850b09421df49c753f98caa196435a8f56a71f0f14858818527aa4d440ee938ea7372234443831b281a390c32c53778a0a02bc02c88c7078a22fc6ce8c370df61bc407084850e862f54a20868f0d62235c46d93f9110e1e7c3d094e90a8e278c1558ee51fca019c91b82bd00ee05c40c7818b012a0c6c054939b094a1e1c2d693b702322eac9bb8bab174e466ca0a950b168e294c5b58b3515e6163419284e7019212dc49c8b2120ee2f2aa85d19b277a45c42ec85d7064a03d406489371256130425a8b4ca737141c28584a10efa4e6aa20c50517aa02bc02c88c70de2195432981850a8e019ca7a9440a9fb025c25b84b3179d39be58e8e6f164d50068b8870f1896089c03653bd95de39bc57c53b7808e0ecc139539ba1624e3e0a493b7277a3c5496c832d15662abc8fd8ab68a0b02bc02c88bf1b3a231c61b86fb0de20384242887d110a16842d285a917465084a008e432a161a3c46d8eb5273612943c38ead0a0a4e3c2da8a1701662ffc38d88a72741534e5b58dc515854e865b68dc515894e6e1e284850a0e142c3be849f1fca2e8ca87811721620ec49d0939b0e3653f4a69550f93b64c4c07185d92a1b229c5905313910a21f4989550b91e64f3c32b54018b4221f40578c370de2038462794390ede1df424f8fe528021e7c32688f2a80316a4442887d27a2298473d8093011e27347e39400aa13214414e884aa9a72aec56b90151665016602c942129a5541e59d87b315bd54165b88bd916a554060b38066a9a7016435b9336a8df2e645c78b711cde2d4aa35cb2d16e22d0458b8ac9248a35faa16c89d163a2c9c9f5cbd916414e9e35b807d1eae50843295337a9b219527c1cccf1c5b00440b48de3a9ea019a50bcb07162a2c445898c7d1615183640d88ee80b302bc02c84a10946168437d86f101c24e8c5ea860d142e21fc444888b1c5a1e1c99b93a7002220cca7a946f05fe1e8403385cb1f0605a46f153a78e8602bc02c84a10c1a285c4458889175612140098a3913b239bc4e953378b422f544808ccf002220cca7a946f0f4223bc91b85cb13c6193c6f1c6391bc650b40584ccf80ee508a50bc60d00b216849d18bd5015e128425186fb0de203842428743110e40fc48093370d62236c5d593f90f4253a43c393eb142e028c0088f830b960b3431c83af04e600e49d38ccf171e2dc46208b52999f2eac44e8ccf163950565838b0b0b1a505250bc03500ee00c418e828d060a285a9f5cc8706360e8c76b53378b422f5467a88f329d64f540568a6110661e1c62e944b003e0c7281fc02111da23ac35887f51066408e00892cb01262f644ec460d80b216849d18bd527da02bc37d86f110361e84306902319ea235c43a933706120c0c146502390361e84a1b94d31ecd18369d180af0de2206c02c85a117aa12843bd80490eda1bec07084850e86221c4ab8eef11d61a3c5d588f92a024fac04a80a3063202a400885cb07620af4a7a8639293a051c7b381c102e23f548cd94c328d622744fe8a43163a2b445758b1b204618346a4903f179551ae5838acf160627e451f8ae922ae408ca3590c0aa03540444354e18762051aa6bc37729ad530e5908b0b166a1004856541f960e342c5885415960e40cc58854019492482202cc0e1090a016443e85a50b522e8c9d18c4f27a2507c544538f96ba2d5c61d8b44a3a3176495e4059815e1bc40708485271e2e8ca6193a317aa50e4283850b0efa127ca0a887f111a38b4a70868f11ae238432787a123a20044a7a82cd00ce500448680b101c63e9c0ec8e7306ee016466fc5d916e124360c78cde80b3038c02c8b5d1612243456b5503819e509aa70c6f117aa50e424f865529c223543d0943700ce534ea7a949ea86f01840b480770519505605786f127462f54a1c849f0a16141ca69938f17461214443941512025404a1b868f11b61e7c8e8864f0146004418c80a929ea019ca82950329a154160ec8148aa0754140ca81d92a0554160c581492a07227438d54378de2221c5ea80e10caa23cc0568833286d540618d924ca82b2f54070848511d653844199414a803) (q (ReplayFast.packedGroup 6 0x232cad7914f2b5556fe10e88110e1d56f6465870cab772d8c24b94112b1f150c37254d7805e00b4388537d8d1e49cc3c28b8115ba535c9be85a5164a30ac59c8a49161e224c4e8810d2b1e4b7aadcc5290ab1058e0b19270ab6f310c10c55b58e8612147038058ab672fac1f2906d179556c6154820cab5f44442de55ad872e1a8434f88d1081e453cad5892f0b7a07e414e82a31232094c52a803eab571a8485442198016086426187108f87125c3e186e4a7bf073c36b518987221f244e08927018a0c9a85bc1fb07221ba48cc8541024642dc40789bd082244449ef49bd872224ac4de90a50f9142de0fd83910dd2123c8cc914f0dea42dc8c48326ab5347f43199106ab4f265c24c52dda5ba0dbaad2cb1d0c3e2c7aad1c39707322aba939d27328ee1bdcad193db0db61f543829003283608144f88dfb0a524e5aad1d27328ee1bdc5a193db0db61f543828b2f03d2400c6998b00ab37034c8fe5003a0065692939c6f728ee4f6c3ea86db0e0a566c93982051bf627c4acfc5291ecd49ce37b947727b61f5436d87052b361d0cacf843b2b4e2934ad187a10f4a14a42959397107a19744f88679052638dca3e8077042a0c6c4fe8aeb24e6186c59085b31be61a6c76980c513f5569e1f595a5841227c487f55a38faa1b6c52687a10fea08545938b032b4337f4568559fab3e0ad41059003856a1f5436d90031fc9567e47f8fb4ab270ddcac98fbeab3b2e4c6ca8b4eab3751dc37b87df2b364f6c36d8705041227c46fd90ff0a523f92acdd4770dee4f6c3ef86db0e0a55f445f8fb5056a27c2927c6db0f521f043df870517d608140b8924f1bf52ee63198bb8ab3303fc01955978c062e8c5dc8f72ab2b562c033559381aa0d225dcc5a117715646300958f89fa17eaac6c1870cb5303e3d48c0ea4930bcc4284e69a49239a44e955758b4255d2517d2091cd228baabac0db2ae9562e0b48654ab130e441cd8ab0ab0f2b441c28b028def1bdc02c55858ffe2412ac1c47508f207641da5581a0a633d2abfcb530cda2d126dbc6b51b6d55f636d877b10b655ee52687a0aaf316cc5b25577913e2e2aabad0530b9d55cea1a85cca4d70eac93555718c02041431d556f845a18027c2c52b1f0955b62e385cf01b218e2ab4c89325be55a2ab5c1ed0432079a68bc0651a2d552630d9548a8f751d4a3d556990f6559e0198600aacb4644033556396ba3aa45b54ee39dc62d5aab0cfe528f53e867d0908ea9c30124a70555f95b22dac6fe8b0aaabb01dc41c555b8b1a2d12aaad55516d9556656b821f1611555e5478a53141a2d5c5a38af3166a187c45755559d522d7aaa9c037006617e2781cf031689554615582e0aa9f2c7456a8b4d160e2924598554d8cda2c228b3cae115f6459c5af54db9c86536aaa5c3b906dd55263128b44a2ff22248bf55479612352c55d480990122c92884c8912211551617f847304c20b82aa1caf103f62b5aaa0c78929cf2224a73553fa3ba2adaa9ec23105c14f365a78b8b16da4f346854bb5976a54ee1c1838515a554e62b6857b10e9485640d9214aa6f352c56054a1905223e4a50553597062bec5708b1303f6287aa99c5770af61d02a98c4bf17c954be12d82e0a94f529c572483b80ee01e403a883a81c303845b0552da83e2c2a3d9cb93167a1ecc570552b9ac62cf2a94c9d913a6004c51c8c7d13b553fe3368b5ea9af225c5c3549780ee01e49c6c0752719523e40d8f1ca21f1e7c16c883c9bcf2c945688de7164d3e6603f8f98992f194c32c910f1f363e7c3628c971d9951fe11b836ca8d32c54567900b160950e63ff8712a7db1684a33933f1eae426603e93d4a11b29245744deb967a2c4c5c58a4915c131d616c8c751bd53c4e5978b9115ce2d0c5248b18941f283c5754c7797022b7c59d8a6515f11bc659d840116210d660578b5c852353fc5b840e18cda2e62057c66d171d016602c80e1015e19e432e848518ee51f2057c0af00b2038433c8c6b0efa1dbc37d86f1090a0d645d18c370cfe27c433c865d11c240fc1488fd51e264234a618ea916ba2b5c5848f15180d42364468887063651a45284f138cba525a77ec8a716bd0a461f89439052202cc2db8b5d15ae29245844291a91e0d1a070d47701c2016484c8291211a02bc378876f18d63bf43a1876d0b4217143b8865d1e25423644493990e3e3bba789cbab1f5a2224024848516e22b945cc8b531bf2163434790610dae23cc7158ac9038220d49e78a891e26052277ec8891dfa20ac7854291852251da81fcb1f1d522c82470cb331d522cd2148c0e100b24264057947f094239bc82985c50b421bec37884850e8623843bd908d27da1fd4148903f295d0a46184829105754fb647c919111de15b49f642919052206c148542d874a3ee44ef508da11a527444688870636289a846cbab207e50b444e8b1d15a22c9c5758b1b164212e4140908d09d150b6a41834706924ef618c94d691c3038402c9099015e51fc2508e6f0b8a154c37884850e8623843c34e6f91164e64777857909a523862ce865d17562384a25946f27ee50b495e93bd07a639baa16d42d116a210c44e8b1d164e40cc590503f855650b43fa87a11f5923864808bab09aa4e8c9d9946f2a521adc78588e1207d54a647787f5285951fe242835917461974a3f548f8632523aa93c10318b9) (ReplayFast.packedGroup 6 0x332614e88ff199222fca3b4ec78ffe010c1d38c33114618c458d8b0316421a6c7635605853a38dab00c8ff118556ae59d8af91a662c9a89ec7ff0e86212c2bf8c338e861ffcada8c32a05b0e348164f3392e2231a664d5f328ee49cc14e87810f061d0c33c89f1052656acb0082b11c6e44f41bb83a719063ccc664513d808644f4139560396760e3457c513d9c6e44f46735601853a51dc47f867f1e6133268bb88a314862c9c58d8b1f16061c3c2068de51d8e089c66455ab853a51dc47f89f10cfe0ad47984cc9999256aaaffc8ff1cb557ceaf993daabfb0c6450d55fb87520fac33e89f104060c14af19395047a0b6c16a8475116e0aeaaf9d4772be60fac939829d0f060ea43c087432bee57e692888c70f521b9c0f483eb06920fac4638971019e286a928c3a907d619e44f8867f04064942afbc3a907d6010cafb88c72bea25c418b80d503b206540a88f050c624d42afbce5b07d619f44f888b704060c14af19511272a08f2afac8c727de03544b855f3a8ee0a74af8c8ff1cb64f6aaf7c5990a25396e72d8e54984714a47f295b70f521f743738b9f184557b644f8b92abab176c25f8bcf06a551ee3dc866d0c363bfc2d9832111694926036914112fa49221a6c8d307fe084c071834d003e2c5a897c5a9225d4e460c4818b068548a64518ab49b7b2ad444e8ac88ce721d487787a28ce318a470d81d10ce219cc36a8beb1352163c2b0915c97bb23ec462847d03b2323214ed5ed18560a72405c63324510a7614e9273171257b44058bdd078a36f458093f323420c9457380b32b6a47f43a1877f16aa22b45148aab10822d949ed878b2bde19acaea4dbd901657b414e927317122f749c893da97bb197433c867d1fca57ba405d5ed10161b4e36988c290170a745978b4324e62e245c887430cba19e44f88b650526186caf7947b0f6a36f43a1861b14de28a4555884109b21dfc5738397268a202cad681cf07961b5c5ee8448ab5b347c5f5892b13520724ad655ef96ca2cbc5a18b01078e57baa3dcb650c360a4c32e8b2f115a2d0c5c48b9128f636f66de8b54a8f71d0c5b2861b0cba2e245378a291556210426c877f15ce0e5c5248b1928f6125c86c93810b6e2b2c0f480b31f2151ee32e947b226a073c1e586d70892157c2018bdd880a2f72a3dc3170cba249c4e087c90b621b9c24781e900be0254a3d46d390be231a10ccd1f17d605744cc8be713521b4c34e82189017202c38685632b7957be58093f31bda0c8c5aa81fb0efe2b9aaf6c29d285d57ae24784bf0905267633c8cb124aa22fc646899d030a4cfc8fe55e983d20caaaf3ce39103e3f32af1c3a9040609caaebc38d24850a7614e93daa7231f3c02c95b71caa21a4adc429da7220a7493990eb0efe578c3e780592bae168463988c7117e0f1443495b92b6e36c44519243071a2c6aaebc78b115a1dfc42088a313fa29fcad28b1d2bae2c7aaeacded1a1e30c433795d4abc7197433c95e2abcb342c4ec55e39146578658e8ded163d577e1e3838d088d57763e780590cf2576e67a95d9a3fa53649ea55d7892a36d46f68d0f09e6150caeac2a1208502160458085151e12e427555d38b42171aae8c0790a5d09a60c8947504d20d0aae7c03d09d9573644e8b1cab970c6405083469ebb2e1c5c78b531eba2d8aae4c66d14a157160fa90a8ab7f080c15d55bda26a1b3c5f5855d13521b4a6d5c05317d626ac6d54f5f901e486a6d5cbcb0b1e36aa369cbcb0b1e0724369429da4e61e149ee829d25ca16849c8867918e61f3c02c88c72b6e171c8a891fd0c66441c1dc80dd0caa470404f86c51f3237d411d836b1ebd4ebe575919915a14eae82985a12aea036c9d552e58fa214a42ca849d0cee15628c4c29300cd42de04380890899245667a959b23fa53649d7429d99ce0a7493993dd0f0a4e4487589151fd935be00889cc922b1f3c02c95c509b21d0c4518b1f0f9e1e2c420861b18ca3f749be8915216e19746b786cf101e45762ae870ca16f22b442095b725ca31947ea8aed214a07ec8c491989adf19744f885b30da21b3c1498d6e922b56fca6b861b1fba319445188ad0f160e5c85b913522ba233420895bd0e1a197448a95c78aba1b3aae2c7cf0a52165433e8558a5cb23ec97255c38a5257062ca8558ab7b2bacadbcfe5118d245630d892b122a0e5c32e89f10da2386c1498441007e42a40f78252ab5f31146b85565944a2bfca538f59214a46229c2c9a70b1d4df67f8861b1515457645188d32b5e203cad949bd9c72559214ed27327ba1e149be829d19ce26f47f6c8a315a126f67f68397070a0e6c61589bc9fdb3fb4a8c50d983a218a495586d70a7241c27f6c7cf21b2022c04380890c3630ac36b8a830cba3fb286cc7432b7e535c26c915d03f24364247869b0d3e1a844978c43098656f28aec74309b256da14ed385053a225c572429da6fa1a3c93993dd0f0a0a741c2839b112e4dfc58b915d159156b62c786d6937b1a3c5828ab70d36457459a429d8e8656fca6b8c650f16136442095ad112e2a9c9bf8b6316821a7c350861b2b6e24ac02680510b7a07e414e89150dd2094c126848f007e084c10f89bd02ba2c5c57f80b711260c5c1ce85b306e21b240718128ab6f56fca6b8c650d361a7c35095ab2b6e24baad6c7432b7e535c63284d9112e2a9c5b1869f2b5a)))) (q (q (ReplayFast.packedGroup 6 0x197440d948f0d1a21ec44088830a523aec3d189571dde0a343478647155201dc38d8fa7016202cc930889d16e157de70d808e8bfb0eb42fe8191032606341a4826b02a2051c31a95ed820200ca2fecd17075a206ca47868d07f6220c294834127de1e8c2fe8cd692ff345c02a881b0efe25fca018191032636bc3d0879f041a19141a483b7111a3a044ab54039a2e0154a47868d2806510e43d85291d05500e434877f008a345c02c80551036523c346887b0a521e8c74089571dde3e8c9dec6370a2525fe3bf897f00a949ce5828c0715a547066038b0292ff345c4bf819103263e241d0820d277a0d1a6d7c883041a51d24bfcd171036523c34683fb110614a410687a3068e0a342fec0cb00ed0a7635886312aa60404ac84155a9b210c202ad3db02aa10ec02a927317122e4414e8b9b14de28a45559477115a1e0426c8783047e1d0c31e878b12fe2c042fe87a912e205c433f81cb16ca168449886e703fa2564ada91510b9e441c67a91c10d8a065c8a0884b10a62004765493181ae16e20e5c6e703ea07f4838891d092e123c5f5805312ce25e44cd893112b20bcc4268853100245040ad927101e203bc26181ca92b3200c38782c1109917f60aa947700b217f42d0867912b2173a2fec05512fe2c04a3b8b650bfa2b2c06183931b5e2c04565924716c9438669f8d1e8bfb25fc0aa927300aa51dc14e87810f063ea42fe83af008601649cb88c700c656e4235850d21c136be6d79442848f091c5f350af864e1b8c2da45fd97362e444f88293165e3ea43a18b650c362c0432e8bf7023210ec5c48a6f14522aac85794030b6216cc24780b3018a17f45b98c4b22ca3f7448e8beb1a3e1a746bb8be717964e06111870ea2cb27ec2ec4d779006210c6bb8bca8bfb17f450950af96022d9430d8bf7171229bc5148aab20d624743dd920b1a3e02cc85786e30b6142be58083af16ca2e245378a2927020c8c24783bf17ce079c10982251632284c07f91651e0925fe0aa805524e62e24a3b829d0f061d0c1f583a912fe57e20aac05524e62e245c8829d173629bc55594770f0213643c1823f0e862d0c47f90af172e1eac3fb815516024fcc6b18bdf269e212c24281e903ea07f4109857f0b1616144268c1905c60ba4257847f2bda2d9424c867922a2263c5b995f392ca24ac6a48228abdb29bc5148aab09b208fc30d90a919ca2b2c02182730a260e9c3188b191a922dca0aacb9b172e1fdc5c487ab14de28a4555831f1b462d946dc93730f6a21344258c1917d2123c17482ef0b0a078c0ff895b12c225944cc8be71256249c1148155098542be5a18b8917222e6c5378aab1cb62c049f995b5215e1ea44b88bdf20e205c433f8b2f078e510c059957723fa2d92abbc0bd10b942be72d8b01171228a455584d9047e42bc565862919ca2d9433c88bea15f42bc5b286791d8d42be5c4861b117e396c5808a6f155619745fb8b2f20d634cc42e85b09df307a46dc4da38cf2168446188bf1fca15542a589e1a8ce47f202ad27300aa43aa4bfd47724e60a743c087832bee57fa4acd3970a52519a48ec6e710ba1b922fec5a511260c6c08695910c8e02c202acce70e8649cc14e87830f021364af980550bfa1ea411f89e11b4657b44bf85ad12b2227c0278ac520e228f41c981cd017e18a423f812f0932010448e899692ff08fc4ac897f0cde3be264bd1070b9527863a19273053a1e0c3c084d928ee57cc2fe87a9047e25c40b889e12c0a25663ff8c650dce41c48bb884d1096422ca6b8a3d1eb607d40fe82c10b0a014c493847f132e267c4b584990986256411449e18e862bf48578a7713ea1b9c426905f1eb60a6492992d48bfb17f49ed497f9b4625fc6f98ef892ff227c56245fd80b249cc14e878113c217f44bf806300ca14a4adc8591221e21ec4408c9692ff0a74a3b89e11ecd17f64f0805900aa51dc939829d0f0216944bf93970a5256e463a865909f2143443d85fd296603ea4bfc29d28ee27844bf513d8b4a1954ac880a71c853b665758df31569332630d8aba98672bac1c98ab493c351dc33c865d00aa57cc91488a31b6237cc58f49598dce21740798ed280ab339c9ed960524e60a743c1878128ee25641d780430e860154301850d0c66141c3188f5b042630cc3d489e1189a19f4adc49e18e8631944f088c698671ffc76c86e693c310ec08c865d13e20a4ca0795190d363b4c93086d102ea27ea02ad273053a1e04a3b895913c231341f683ef00aa19f429480590ab213e42c8910f10f6220464b86591a0a17f24f0d60524e60a743c18781008627843d4913c93c32784463947693c35814939829d0f061e04a3b8959075e010caf9867d13e21f741828f5b1866084c5de859904e615bc52287a292b33324abb829d13c249ccaf98cc912b23bae15c843507e9256614e88ff24e61e0c3c095f3199251dc02187f92bda228c45f89590f562ca2763c5a11c6718cc2e349e1999255dc939829d0f061e04af98cc92bda51dc47f88c10f521fe402188c312b3197433c89f10526368c4f0913d269e2f7c3018631005a006c4ac49e1948e2a0c5008b33167a186c6dc88650b61256644f8b5f16da1a6c4ac89e1226a234c20791409993581466487a91c66339a2dcc5a10b7138ce939829d0f021e0c3a18e330ffe010c3a1913d0a1a21347ad8ec71dd5) (ReplayFast.packedGroup 6 0x1e9c32c8e81030a23aca21863886c70154057881b00b20d8c4e985fd11f2116443683a913a6080c1f38c79069203640ed49d380c255d22fec77f00b2168402a85fd0a5219dc4f045fd8b42019c2fe956d0d6224522fec20310361684afc85fd05562f5c3d1924d1106191432580d3016248545ff945101c60ffc9228861a26219c644e8351160517f610185fd068e0c6492645fd81a649321b1c059015e168402a881b0f0a4b945dc85fd00c20d8c47c845924ae0c248c88d0103b6164c286847d08f236342e6837707fe10a48ec80d3218a27322fed3ab00cd0d8e02a95f9015e1e1402c881b0e860a4c2fe867106c623a46db88608ce32ee426c95f910824544acd89152b2e1a3c7f88a3513aa289c679867113a517f643d91270bf90d8e434805500b257e41b18c4f12ae218635b87d18c8a53eca1143638f0a2ee42d0805506c6493477a80d3076e173418c92fb085a13f49d980108bfb21ec43f888d0f420aa470c40af80aa206c057885f10c638e43e987d11a022e8c2fe845907d249cc3bf83a918f211d40c4842910c24e9643f8342a4e7206cafc9273041a0fa422c946318a223ac6db959307fe10a49d2546390fa21fca138183121a239432a527387d2063423e84791b1a0ddc1ff94648bfb0154afc881b015e217c6808e390f5217f43bf863524e6581c7ae8f89078a518c680825b292623a434786b72a06038c85181df032a05a492650a3875a428c0a655039d7a372c5ae549390fe526ca31c0cf2499510e43f80d527dd49ce3e98e3910be206caff91d111d623a432292679d021e9a8e8c19310fe09a2851c26b069121864748db70d1e19ce00892cb2bca024a2fec74300aa57e440d80af10be1f443e98e3910c21ea43c284d90bfa19ca7c4c8b51d072274a8e46739a0219cc02286370956493428985a917aa135a2fec20d0bf934063588e628ce7035492685a9063205a4058865501c604043478ba30ce517f6afc881b0cba06440c9834906ee048c44683a1153a23ac4748db71b7a10bc34795f682475274a78946118ca41c444e94d714fe2c7c5688b03091e56ba057c055103617f405788f902461dfc18588751a02018c2cb93e117a9340640d88f908b221b41f395cb03b631e2436d48f2886019a22cc42b034b1adc477412380aa57e405780590bfa1e14ae19257024621b40228061103608340d287a11d020a34b07807710fe540a0d2c8f910f6220c1a088eb11d236dc22c86b1174615fc0d2486d80c20eac06a81d91f11048e05780590bfa1e14ae1925700aa23e4afc881b137a15fc436859309f214349cc8ba3024606940339257103621ec43f87a129ea0aa493980df284d069647c926718a223ac4748fbf07fe10a43479463002257243674123875611f423a81c103ae10a454480112b921b5a057c5fd00aa57e440d80af02461e840d2877f2a9249340678061051a50dc92693d106321954058868f0d62038c339c5d904b74af45b841a580aa206c09187a1015e0164afc81a5008a1e1403080551d024934b078319019e22347b441a5815e015440d81230f4217f4afc80d500c20a34a1b93d100ee195418c868f0d6202c45d180e301fe4744a4e4123815e17f402c80552bf2206c43d888111062f54091877f249a033c0b486550cb202c435b86b10f3a0044180867311be0b84554825b2c160452091c0550f0a048c022960f2c1a493400880cf085a3da2091c061041a1e1402a80d5053a29c41a38f91174649341bb81850caa02c434780e30bb2530a057c5fd00b20154057948f00ce21ec29495b910d23a0a057c74300aa57e468085fd1036582443d888102462f54926877f04060c1c269863b273202bc4ab868f0d6e004414582e11552084c38d889d292502be926829307fe583400882bd085a52241e280af16663a8455d40afaa9249140029611015e55fc148808529ae12e472c8bd91a1619b438881a50ace2c5c564822521455846b038ded2879582640d95f92c11048e3c284d9008a015440d82930e8657e42fe8059108221ec440888317aa583cb0683ff249a0254008842d1f7e0edc53880a10caa1a3c358871b2986048c5848b5d1666292456b560f80aa255c4758eef1f4621a49de560d8d6e5132680c5fd00aa57e468095cb291e019c1fd8881110614a4a3393eeab9757e440d82032c163e143d094f50556572ab05c3ad265e032c9264d0180aa34045ae8b33163e2b5c5248b09111a0c5c1d0921d01fe2942680c055103601642fe87852b86019c14995f91a0258267c287a129ea0aac15495cba49a49ce2d495cb00221adc32a4daf90fa239444681550ca934063a180552bf21e1426c831f108221ec4408883053a2e8c9268095019629c41bb83a1298633f4091949d07fe19b44ab85b329e2518485d868f18961f0c9be85d91a023f7a091cba322e233f4a31866d290253c4a30812324e61f0c24786e3216e2274941805d15a1048e8b88cfd29e251849398c4b0f8642dc44e92832b5a048c56845fd80aa57e440d85fd1a2e23e4b028193031a31e46d787a10f3e191474088ee9f1323e463c8f88ac0b345ca4794430d1957e647a8e5a8bfb17f49cd497f802229422fecd1700aa206c4bf87850bfa57e4aff96050f41581eae68b52a1db2dc459090ed166958160c9828d00ee0c6413455ff8326220c13455f99a2e)) (q (ReplayFast.packedGroup 6 0x2a22148cf5d1f06581a0d2c8410e8622340d284d90efe34920d2cf5d2c0e337ca3088b5267237b41908af082ab015440d815511f211641488c730b42016405790c9034a2f54338877f10d21f445444869a94214342e347d1802239ec87489cd13a20f4c8d0467180aa23e440d87851d0a0c2c43a45c98b420d8e32a93d50b9d069602a88f92192206c22c8c730cf6414c4de8e850efe164c3e8845913be0d8c4774155852205544ce8055015e0a440aa867110d21adc35a90c910360164435877f29aa083c1fb85a100ee06942e4886c834b0fdc40d81a5291223aa435c7850b2e21d4180942290d31ad4864881b0cf2414c915877f1c3119c602a81552192206c14880af2bba23a4477887b111a4ed43d08daf20a60a9c43a8e850efe449a0aac29100b202bc02a881b11ea21a41fb86710f0a055435a86b711be25b4adc942300ee21ac03380d123f921ae4359273051654ba4b6c6b70d6a1f4482941558522168402c91310e8619c405780550f0a08fc47a83f710d621a414885a100b2210431e9053052634c40aa896d16822cb457f83c7071a34cc19281e9249a53640599263012a09fc620819707fe10bc223844907862c5c78881cf02c232b417a496d8e8601540578059052223d443486710f0a08fc32e90531a62055403e82932c0e21ac2d094f128c222743128c6523ca3b545758b1b03d20f64490838d249a134ca6c86e3064a02cc4b68c4192ae21fc44680b1047a03f49db496d94fe0ffc46c92ed26564a346208b2082ab168440d878b10822324a11855b276614ac7c284af006e196c7d8887b09aa4f540538c4f25260ffc0aa92ff0696535c38687110592205410989c913960dc44b683770452078c76a8aa716822cb457f907700d93b5644e8ed49a630a448298743015e015447a83f724e60a2c0f49215085a2e9c99c8b41165a34c457f5339a8c21b9c44e88b115d6287c581467180aa23d405783f7052201643bf86710d6a1adc107922b29aa4b942d0807724e6019c2e4c16901a217240ca863303bd49ce1459262a4571adc35a90530c8a53eca6a46718522168402c86712263576432a4671815e1dfc02a88f50ce2255c44691268ce30a44829805511ea02bc1fb877f041e498c1458869249a19c489880108ce3168402c93b30a5613f432d80a10b990a4602a881b05221dfc33888f9061621d48648e859d0a1ad42cb50c980c601944364e85903623a4477887b1d0a3e1486451918852508a338c2910efe015440d8671232236346db8d9d13e219f470cc3070b2e21d26c6cd8d1c31464602a881b0ce23404148877f015e552412d960724561a3c8c8522b903634043bf863511d223bc43d888d276a36bcb0281912455337eaab9261283919c6148877f00aa23d4aa496070ce2337c34786b104b646467c190c59a162e3a7c1cc3b29e1337e40d895710f621f443f888b1f0a1e7c12d852919be1954a6c8f8299bf14a4325868d0322337c07180b12499337e4f08e59171d278672c94f08ce3015446f80af05221dfc47a886b11b219c443480592b720ffc1fb960d13c2493403f93d105ae10b42698655174e3c1c0b48d0500ce07744a282bb04b618d413581491b7a30242fe467187fe206c68b924d1d763a042d485290c961e840338883032202c407181b9267210b45d388608bfb4c4458b4291815e01543c285fd1856206c47c84590ce20a446288db721890a4647c886d1036340443d887d10fe22343d08e81051a50dc47794a1060601dc347857f121a02c45d180e319be3f4c36782912a9a372c1a9955916b919c640d88f908b246442c9867118a24316475836387fe10a41b1467190f653d4a1145fd815e01542fe86711c3327c46ce4671815e1d0c3c28055103638643388db711d223ac35b924d002210b489346718e86015405787850ce217f402c95c300ce386426c881b108221ac862924ca26310bc89350c58b5205a45ea86590caa1a3c35b86b111be0044862879d110e0c6c893cf61293943167ea82bd26fa1e2c1708213218a547463b8e83170e2d8c57295bb2ac9431612d8c9d17464df47b08a6b171e2e1c5b18b4115ca56ec57f8ea70dea56f27b0c89d28123b5657582811635386626c8d25911a52747418ed48ce302bc3a185fd0f0a136402a881b0cba3b5470c8d25030e064433888ea9a4b1d0c02a80af0f0a136432e85fd1daa3f5440d924d0b5238640c381910ce2313c4ab8eef0d1e1adc322825b00223e543d182d5110602c47e380e3293a372c6928b1e8ce349342d48fd510360ffc74087a1110602c407181b9267210b4338949c9c33197405787430bfa49342d480550f0a136476a8fd51036523c0339403110614a414e8ebb0f46520491b8fc7293a38640914ed59faa2234445949d0246520470cd4610dc622c444e832315d517f602a881b0bfa23d46c68db711d223ac35b8e190c8a367270cd3d921d2023c0088e7b1daa27326c6c061103621ec7d982ab1b3d17f602a881b041e0fdc68b85fd034a36dc47488eb0d6e5224a1141a5903621ec4468f8529ea52746d781a51ec117f602a8d1707ee083c931828b0bfa278435a86b729a927864ab924d289a3d322fec87b10fa223446b8f85293a1954a6c8f6086c70044a4640af80aa206c05785a106c6217c71c87d31a0219ec06d89d32756172c09291030f0a) (q (ReplayFast.packedGroup 6 0x45028edcaa7144a0ebc56491db012a289a9d5c19700f6414c52c864b0cee183c5538a250b421e845138cd7012a50c457f837d23b62b2407e8072a3b703b41a991a7044a213c2ed49ffa0a60c147658a8929ea0a2c17082b913fe5512765c42908562a220a8c055015e1e0c3c0850b12021d0c99c94f124c63b2c41988d524964ebc7658833249619dc2cc91db0c063dcc1d7804303ae05442e284d70a25476e8298305052619740cb87f5087608fc3a1943f078a4eac9fe87a9113a1c3c5958a7f16422c0c113884d2802476a9fec65d287e0f1482983050b424f5c3cd82bb03d24fdc39f9460a7af536432d53ab874611cc0d694f706dd3b2e479887b10fe22349d58ecb275f536467a4ecb8e86197482986770526065c21d823f287e4ebc3d482b71a0e22749fb89fd148629fc5908aeb0c1e0f7c4ac914118963b2c42953afa87e0a4c0cb807b08761e8403a8cd7012a50c49fb889d164a27f45218a7f16422c0c68a8aeb0c1e0f7c37381f512b2213c8a08c4b0bb61b5c0768790a75723cc43d829109ae4eac44e95b516494eae33b859920a60c1432e943f078a4eac15694232a8a0b844ffcbe304c627fa9d5d4f524954ce648084290856118422e801114622744018801327ae3bfa931c5a1111618b4ac891e91dde20cc62e810b2aa547a6214867118b9142e28593a29c13222c704450b80fa02bc02a88310a56142c93192731ec61fcc44091e8a5db53c45c7527380c6155ca915263815e142c2958055106201fc3cf87a311020a348f4cd1717a93e165b18b710c162bfa692c89d1a2a518453f8aeb163e2c6c1ee891c8a1714ac02a883100fe01f43c087830b422f5432d867b20a63a2c9ea890114b20c1443d88f3254e117422b823d0686349415b82730a1e142c2e64d258b4201643d185cd148a143c1394957905210a4477485b8db63e12057c0af0ef201543a1885b0d6a1adc35889570fbe23d46ce8d9f13e219f415885971a4a21d24abc0af00aa1de4a66885b815e1de437b805510b61f7c47a9045186e36746cf8cdf13e219f433f82b1056a165c382887510f622044148957195a14bc8f4485b80aa498c42d88ef10364e8a42dc85b2745423610490532ad927868468acc90b702bc37b805524c6255c43d885f0e0a216c47c888b111a21fc43e87790ef61e84abe8cd70552523c03b9437019e02c4a4e80e32c0e278412d5263815e1bdc02a922b274549368568ad9070a2c2a1e9d0e907a639ea915c81b0f9a464290ac3971a66412c83b906b03da420a8f2ccf523fa06d49ea51918db64ed4898c7a119ae1c12893c52b204656345ea4d8d8f9e3632864c2d720de191492a504591ea206c3e78d8d11d1408e71c8f84939b222c777415792be055a057c0af185627327c1c8a71cf53d861ff88ee98a322346284ee393be23bc58b87f51bf9021654d8085150d3b566258e8581ea355273fc3d92bad2a7676a8b4a90ab2264a6347b798361c4210cd4ff172906965a08b1716e20054564415582aa2db2057c055034a27344ce80af12da2a7426c877f10aa1a3c3588743133a210410c8e851eba3f549be8b2513fa290c5938b2916362c8458f886b15a22bac9fe91350f6a312c3db93451cfe16bcad64219933a210432e89f1052642547ae82189883299456b42199faa4df459289fd14862c9c5948b1b164240fc58f8ad115d644d424b848f17ee312c9a2821890ab2a743bf8055034a2734057885513e21f9c84a8c41111a367c1e29535114e2c9456891a115d5310602a81a5139a337c54e8c41015e21544f8909505261dfc4ce874312da23a44ab87f510520ffc7718f5d914e2bec59e8ae114ca2e0a771cfd513fa290c5938a7f16522c6c5908e7b163e2b445759283032e312c9a2914f2105337e60e888d19bd31062d2888b1a0256446db89571052411254ec055034a27344ce896d015e2a74620868f1b5f36bc9e64ed59702342c5b44e859b3a48143694e1990ca34ca6d7c8a71a632c9c5908d0b163934963fa88292045310602a81a5139a267405788550cba310267dcee316b9337e03e807f104e10c44774cada93e368242ac85510fa10ca42ac8e910aa3672620cc41114e2e0c5af8ded169d3106af08b24953b1694358888b1a0236dc4ab88290ce211124e6c0af274526f621688ea92db180c5d193990b4a1ac44458cfb0bf5218e2178a888ce31ac40dc81b50246196a0d2c0af292201520aacb3d158a0054589412391165644ab740af80aa206c057815510be218c3e78e390246015422c81711a021ea43a181a50d1e1ad43389423085223ac4b6887d111a2e8c7f889bd078a3e245358b8716c62bfc5b88b170bb203cc48e49bd88ea11e4ac1818104c219643cb82e092db168402a8d01121a47f42e585070c721e140ec8869875e11ea338c18d0326464423c41a588b248f44778429292a511a091c12302aa015440d885f1a021f3c3d480af034a36dc474868f0d6e532c3bf886b113a19c4a4e41a5911a0694a8e889d293a1dfc7ae41238246055471c80551036217c68087cf0f5202bc2d08bd510d21a3c35b94cb0efe21ac44e949d151221b64468a9c90d74ebc59248698b4219540b38291a88a1722091c0551036055442f8d011c721f3c3d480af0e86197433d825b034a36dc474868f0d6e0a4426c877f1faa3d840918671953a) (ReplayFast.packedGroup 6 0x29a407a80f328de43142438699179e1c42741c6db1dfe576a21ec43d274514162828b2716561fdc5944baf91061bcc1a0443d80aa02e40578159087a2ebc3be8e3f17463d04741843b0bce22747468a43164e2cac53f8b2121763bda7a0c0af175e02e43be805502b2240447783ff1d1b22745938ad12b0e470271fc5a51bee13242a78f40975f4e8c05c86f700aa02bc8178df70e8610f45d7944500aa02e437b80af0f0e40bc6fb8743087a2ebc8e8887d0db63a3403d9131270638fc3eb53839a2e3014033818d030e06fc071889d164e2c7472c8b20a2631b6c8984e8d8dee02bc3c38055205e474443e86db24963a3432986550a5247a43eb879703020614aa251e99c5a01da746c78705fe1b6c37b8c050d1a06340c381932a8a11cc32d87971d19474647488f3085610a4230845d232201c400886f9290d2ebeaa4808502b22404b03825b11de23a41ff919110fe1ea47c483c5175e507464e866d1d5253c461d9171090e227434c8e5d160537de02a85a51cc637dc480502f8db601fc2958ec99a4a0a343d3443d80aa02bc05c86f7087a240447788e923ca21ec8e8443d887a02e402a86f71d9223cc43d902f0b92474677f93a2a05f1bdc81793a287c329fc1f0502fa75e3bfe33d90530fae418c15487a09d9316848f2842b085219ec33b822f195937de4458eef23d219c42149591088910f602a80b90dee01f42e490530cf610f4479887b274634962958a58887b4e8c117c7d72321056644692a711e505468318df68173054405787830f0201543a18159173228945358aa7171e2e1c59680b916c608bc3fa905f0e1e1c349fe843d162e3794113826916e2130425f8c1b1b961a74431d3ab179509a6445938311d908be3a18b6312da2cb45538a6b144a340491e88ef11d22dc49538b1718964e8c8e88bd50ca63b2c28e8b412bd63a5205cc159165a02bc5cc81510f0608fc3c08055045e1fd49fe843d162e16b45c78b87154e29ac51284d90e8656d482f870f0e1a12bc1348b71098212fc74a8c1b044e02e420a8e5d19660e1c57f8bb9159102e65c38aa714d602e449587bd131e1264838443d911a23b416f886284d318b49cc422f8b4205645c38b2d02a202bc3c080551a0223bc4748b7107fe4a9c43d8b172b6a479433b822f1d962d041c18c09159218cc5dc85cd205e2bfa117d411274505660a880af00aa1d0c117888d111605644b682690fea3bfc741843c84d302bc0ac874300aa05444b694f1045e21f49d1888d10fe21ec3c188ef04d20ffc5ea86550ca606d49ea852924963bfc9da87f3056e0ae403b834729ae02545d38d2482b34e8c02a80af045e21ec446888b286e0564419924b032e1fd43c194471d9219749d74ec9887608fc3a1943f29e222745928a43165629fc68a89590e7e2134425829f05e61614764544780aa20cc3fa80af0e8610f432e8cf502d6538a21ed461287e53c444e88b129ae3194838870d165629fc58d8b211606130423f884d087a3a220acc055015e08bc43d888d111650dc43f887d02a21e04477944502b24e8aa22c429280505661ff946102b206d467a865d287e227445895b516362c845818921070630245758bb9156905661ff924b05220b5c3d381590c9601dc44e80e316362c845818073070630246de543780fa0a4433b93a3106250462958f62a80710ac925422f80aa02bc3c0815111da23a49c182df0fea0ffc3a193fd249610ac2178159045e53c4387889d0e1a29fc5908b030982500625f8c1aa7fb20c49d1538385be1694338959118423e5c62e43fb97ae0aac1fd472d8a16053c739842d18b9142e0d781b9029d056644e8b1b0e5a2c0a0a8d3a3015e2404285878300aa1d0c0ac87f51066237446a8151171e2a2438793830e194eae71887bd0dce0a644265383895e49bc5b884c1097e084c0cb8aa7144a341c58b94ed179d49be995807482a302bc0a88159120210ec3a194f1113a2c7ca8e861b287e49bc9c151e78022479c4e853838fea2c944fe8b2b14fe2c7c39f905f28f60a7c1f04159815e24040a8850b0f0601543a18159171e2e1c5968b631d96186c4e688f316e221f443f888d2b76312c58b91d10caa194c29494d9165a2a9c5358a2515124f5415e933915fe0df4852906b1a3e2fac495934b01ea32ca99cc3a928bd498e2479262a3a31d0c5b18b710c36312c43d8aa714d6289432e8d17180a5044033848f23a22bfc931c86506fa0c8c1de8e5c82b302bc48081510a1601543a1815911162e8c77fc43b113a2c944fe8b2b14fe2c7ca8e8eff28f61f0c2d9943f053e05ec1f042698e861974a1f83c5180a1a3413493f7113a2c9458f947b15d530162948c0482b31e0c02a874302b1492641c88f282a305449d151dbab2234146d04159a67223ca0a8c50b015e1e043c18055120205440ac8cf513ff536414841599d962e3c5c3874324c656d45968b99087616b426c823f20a619dc149859913fe1fd441988d50e1e2a2410981970172341c58b40b996e22e1c38684bf0982417c3878aa714d628946f2822718362f3c924892b02b2256c4c7809d093202e40ff93829a0f0e8ca7b836c93ff414c18282930cee19747658b710c1e2cb45c78a6b144a1d0c479887b10fe223458b84d713fe065c9d587a905720adc4ac8d0715fe0df48ed84730382075c36b8ac91a7e))))))) (q (q (q (q (q (ReplayFast.packedGroup 6 0x2ba46f98ab2821b02e402a810d039723dc7d4410d80aa02e44ff80af0f021d0c086888110fa16a491e88f31d0a072c503829dab6e14a43cf41cb89b208fc14e8ba71d0a0ffc440878b115a232431e90bb23a21ea44b888b9039547469da93bc9543089c85441579906474485b8447221a2a8457b8af915fa28ec5788af303fe0ba47ee8c4b02ad2a8688690b7064a02640b0894f12a224ec4af891104021944a228a5f16ba55dcab146518a7e563a14ece8507fe2204456842d277a1ea44b888b902e216a426c823f0f16232431e90bb0396275c1c68b3f16722cec5238a8314020a720e5c1710f16232431e8c830ca22cfc59c8b3b148e2a0c59981cb15d919462d489d711020f1c2248325038202cc0ca81530ca22a841e153bd918e3b943d04e85910227c43248a58853b072c5994271811e10048ec410d80aa02e44ff80af0f0208fc086829d1d0a09c432a86530a5256dc4b88169140d09c672d805513e219f433f88b71176080c02c944700fa166426b807506320d1c1a080cb04e24ef2a23c2031daa23cc43d887f29ea349400893689dab52242184e859cb6222cac88eef1a4200cc18c80a71dd2195432d879513e222ec1019488853b015405c89ff015e1e0426c878b115a23243a1863d21762e9c14e8ba31daa21eca2391390a5614a4a31865529b2054c3c5945f15da43a457482bd08023a12a2fc15319061e2c464863d11c23c5496c83bd20d60c9405e94810802202459d8a471506023ca2f81caa9032c3c51f8a7b23b22474a2fc7a923d12386641946516722cec5238a83160a2ccc59a808f11c242941a88c4b057a4134a2f5465878e577c74282bf0785518e5d18ba7190618f432e89f1116e22eca7a9263032e01d404a8dc9a8c62bb457484011b91518e64188e11b9234cc78a840120d216c45878a3f14f62172470cb391676291c5418b0511c22cca931c011012643a496591d913a226340138a5124c60d72a23c43313e219fc79882ab1f653b565d18ba7190618f446488ad0f1642ec47488f307fe3b5421881971bea19744f888b7117601d404a94371b930a4c64190b723a207a4a238af715f22bf451d8af115e62ba47548fdd18964a0c3718dc8a88f42dc14995df078e0b8c2248325057605d413f83c302c2253c4a8893b122251145c08fdd16b95116a6b94450b62420424b890f161e08941a7544596b643640644ed587fe320c15e94450caa054c7428b391676291c5418b0516662bb459a90a506a241ac7ee8ed49d0b320c85b91d1221a511c57b8af914762bc45798ae91fba312c9418e8506a1517e07a8bcaa88f443485b95df078e112419283c302ea0794143897512e625bc493895f12ee080417a87bb0dca125c2468b5d149e2d5c74d8b08a88b0ffc32e89f1116e22eca4481e923a250de59c8b3b148e2a0c5828b3315da238659a88e124c7312c93151d1a16e34cc57b8af914762bc45798ae90dd2308e625848f1d110a7644595911dde038c1ff835115d22c14848829d1565043602a80b913fe02bc3c08743111a23a4479842d085e04348e88317282219543298f4d18462742a08c9f111764ff610193a6a3a32e8c44688f3085e10b41ff878b115a232431e90bb23a219545ea8f4d1baa024ca4f808f25962744009898d004e33cc5288d33071a577c0b88c4b03ea07f483b938385d2420a8e8cba3111a23cc217842d07fe23a432e89f1116e0a4c8e88dd50022023c927cd3323ff0d744e8898d004e33cc8f9c86514a147462ad852b00f2196c3d18095014e02840a9827f078647048e88b3315da37cc55b8043074e4a628e8c3c707962bdc53b8a3b15e227d45798fdd0b66248c5f5893b018e074470d8399089a1a741748bcaa3832cfc1e38afc821b564408690c580f2317285dcb2513fa2c9c53f8b1f15d62c6c455861b071a3f748529069122127fe2d0867913fe1952817cb9315c246e459e4fdf8742044a7cbcf49110e1c14745806104153d264418fc69e832e4c570901b16793b8e6df8b1a9d1b01f403d88389c7f02cc9304d8f90623d22471c3c707851ca62bc8f96817302e49d145e7814e1ca432d85490ca910f6269852f1f0107ae31b91f2817302e421e877d03d601543a185e7171e2b946c7888d11aa238c771949c9b1f07ac3fa85e7171e02e421e877d15ca1d0c8a78055106220cc5448197165a2a9c5128e8d16e23d0458b8385043e301c1a987130826363a2f3c0b9087a1df40f580550fea38fc05c843d0efa07ac02a883310621fd492585e71e83508436d94f7110d3a362d28e83ab2239be6c88c5c9c7f22342f34df795a247fc581443d80aa02e437b80af0f0e2e7c3a181eb106620c43fa8df7295e1bdc02a8831106602bc3c387430fea227421e81971cf537de02a85a51116111433884d32ae239ba5cfc5a10a3e414cac091fd0ca614a45cf451f840a418a21ec89d13fa290c5938b2b14fe2c742c6885110961c3438782c1249e147a0f5d3a301721bdc741843d00aa02bc0ac8b171bee2b941c28b8f043e1e1c5968aa714d628943a18b631c7e5274603861b16e210ec20a841306a603cc62587112696213c1e08e8d03ce07ac8264e8d843e0e141a980f3082610546b883c1109e1754ab58fde9bef10f402a80af02b22c5c05c86f70e861df48178df71d062d4c5c78b71097218945538a2516c6) (ReplayFast.packedGroup 6 0x2bc3c1823f021a1e0405c80550e860c8418f941326d252e432a86531d0637dc28e959702aa0a5ca2b88a728bf2cf41c18b12a8af0a5c4538e9b97062e4c5c58a9f143a2d7c59e8b131d3610042798fdd069e08949df4297964a2c9c5958b290f56358c6dc87f712da0a5c3c74155a97247f440580b3248a05544539436a88f3a84563544596d61fdc5b7543796362c0c59080151569504e47b83a9243223a29b4c321015e1e0c05c89f107e2080c9d382930cf2197408680550e8619c47b0cba31ec24d9a8ffc5b3163d3d864b688a71d3700745c18b8b153e298c5af8b3d16da2c4c2478e9a92db00745928a43164e2cac53f8b1f16522c0c59087ab091e1fdc6f2895917d2312c8548c1b0d3a1762338c9f11116398c7778671116e3b52190c0af0f0608fc0868781017201543a1896d297210cc32a88f702a60d746fb8ba71d062e8c8ff83c5118e1ea49278b2516562bac5818b211ec22f7c19080f3013947fe5d18ba7249e2c7c57593f123fe498e2d78324a49f229c6ee8b3d16261004a3251f3880244f64538b129ec32c945218b2b14fe2c7c5948aeb16361eac8f94e838caa222cac886711a0a44f46c44df7911a42ec7668e4302da362621a88c692db043405780b900aa197433c8d890f5222dc4b68d0126ce39246ee88a71bed39765ae8a4f15162d5c72e8b089bef00745c18b93153e298c5af886517bd372603e94129b1302e402a8d8911ee2f226c4c0b90cfe19f44f886790cba02bc086878100aa1d0c31e8d8900fe42e45d38c8323fe47445d193671bba372459f8b39148e2a0c5998df71679372632e91ff1bba37241e388bb1ec2112485b8d331d060c928e8c88b23b542e644690ab885a23ca6c4c0b90cfe19f433c865d015e1e0c11f810d00aa1d0c6c48cad21762e9c641867117464d9c85c865d0cf247fc4f8863d1b920f1445d88ef1bba229c6998b8303ea47426e4cdc921562bec57c8afd15e6130460c4671911619c477751ff964a290c5958a7f163e2ca45758b1b0f56186c5fb91f3a0d2247285dc88d085e23ca6c4c0b913e219e432e80af021a01543a1863d00fa156c6c48ba7086223bc4e688bb17464d9c00e90ab21732cfc59c8a4715062ccc59e8df715d942ae724801d1b922bdc57c8a7714762bc45748af3091e3a526e4ce49078e0c948558f15080a3722855cd33078e42dc2248e83914e05d45c18a632aee2d7a724c01d164a290c5958a7f163e2ca45758df790ca36e26c4c10d00aa2234a298d9a93c32becaef8b3c930f577c855844c84172c944fe8a43164e2cac58f8b2915d61fdc30d87ab1b7225642d881f5269e2fdc2478986821b02e4057810d0f061f5436d86f70e0a400c52687a513c2192487f82b50415278605c80af021a1e0c3ea86db0dee1c148018a4d0f4a14a44f08c03a1fe195415a818500cd278605c80af021a1e0c02a8c370db61f546c786f70e0a07a48018a4d0f4220cc3a181570fea3f544f882b5180653dc3cd88e116762b4c6fe8b0491c334cc4f08af88f372c9c5958ad116360bc46fb4157a1d2023c6998e7a821b02e402a810d0dee1f5436d851f186e1c144f881e9040e43fc1fa81850caa16a451a89c71a66275a086c0b900aa072c02a810d106620c405c81570b4216942d48ba311c21e6c03a8e49118e56dc1f985292a451e6e3a1805501720434418883302ae16842d28ba311c216a4442887d0fea02bc11f878b115a18f46c48e83174e01d464190e9011e09c48ec879b131a004c4e88a5120d2417c94d928f2172026a741c8311d0625c43c9865702ce0614a5a88dd11853a0e45f88dd006648ea6c4c8c9217523862d085a90b4a2214440865d13e219fc32487dd0f4a335c15589c700ea28d4679936921d23624699479ba1d209c4470415780aa043405c81570866195432988d50f321e4c44388c7015a01d4721435dab52574a0abc055021a20cc41880af0f0202e43a1865d0cf227c414981571cb650441f888d50f363a0c5d1820306ba0ddc1a08349063202cc2d98a5086bb02bc3c08055106220cc74187f50e860d7489dd4851f531e649eb435d8022024c138835d259647644e88a51131a33cc3878351091e312c60d4aa1821631723cdc7f5164a27f45218b27165629fc58f8e7b1606186c0cb934f044a089c38690a90b0a158c3674157817227c433f86790cba0154086883310621fd40578781047e1e2c45688c90e8618f43cd896d04d23cc41e28fa921762e9c64182930f1618f4931819702ae2bdc57c8a7714762bc45798ae90e1e312c6f28aa082af320ca1b8d332276055c78a92d9080216c48bb8b0f147e21920abc3250892055ca3251d1864a0ffc218844928ca065c0abc17502ad44ee73081f529e53ea644688ed085e3754008808f249e39ea3cdc0b9117627c43ee86790cba0154086883310621e2c45680af11921d0c31e8fa9174642ec89d8ba7190650dc3cd8f15080210145748dc997ee37223cdcc8305261fd43cd90b715ee2be457e8a3b15e22bcc8748ae90e1e417c6259283032e089c6aa513b817219e445d805511aa23744f887dd0cfe1974419883123a2300c18d89d7227634cca7b91fe9b130d744e8898d004e47ca3cdd5df078e34cc17181e9057609fc3cd8d8907854746441879928ae48ea7d4c10d00aa23544198831015e3a0c3c049ff9612)) (q (ReplayFast.packedGroup 6 0x97c338898684bf2c9c5958b290fee0c4a121cfd5118e1c141e281e9057e51044c383231a1908062d48881116e1c140f493e127a201d40ab41518246015405780b9021a169443e88f307fe22040aa8c370dee1b8411f877d04be0804377815300c64f8464a412381720154057810d02aa30dc1218e8d0246054421986550ca6237446a857514c237747248da1062e1412724d377030a34141ba85049bbb02bc08682431d1a01540a886530aea298405c81550866235446e865502461bdc3fa8c370e8614147cb87a90626261ca208dbf175f229c59e431396563b8c5684151815e048c02a80b9021a055461b8505017219f44f880af021a090c746815502a20c5c10483f1068e389c9ea865a82a3015405c80af021a055437b82431d1a082c61b81230f0e19f433f89f105261fac8ed8ba30cba1fd43a181510e0a07a418988a70de72bec6998b3c8ce3229c5c98afb22d62cf2189cb1f15d62fdc33841518e86048c02a80b9015e04340aa86f704863a341058c370f0e19f433f89f105261fac8ed8ba3111a19743fa86f31c4e196c0b680950ce2054416f82dd1e910546189823b02a23d241e283ff1bb9261e4538ae08ce327f45218b27165629fc5688b1f16522bac590903f23fe30648a7908b018a54c2287c2f1130d10f658f8aeb1636462c55a412380aa02e4057810d02aa1bdc1218e8d04161fd461b86e10e8608fc3be843d0866195432988dd11aa054c9ea85751072298416981230a1e19c41038baf11061c143d4959d114e23825d7cbaf26c223842008a168a1f52d49bb950b118e1ea4453959c82471df402a8653045a195409193991a0a18ec09d8139030a09cc37c88c6887b015405780b9021a05543be823f0dee090c7468c370dc227c433e867f0fd60814382887b110610f4713865b02a64f5428791c30ce1143ea28850e9c4f15d4297450f847e054c682820107fe48ea21ec7290879090e05c8055015e04340aa82430a1e389a6d0c8c719261be46d04c9fa3fa274c6498c9f118d389e61b85058a0a229c6f54df7971a2cfc58a8a4915c537764538f408ddf324c4638705056a0fd2287c2430172143c32a8055015e04340aa8653186e223485d88f307fe377437788869bbb3a2ca298e828ddf1bbc46383c51e82229c15f4d0da0362bb215fcb2b15a2406c58d424380aa143c05c865502a602bc0868155048610cc61b86f70dc208fc3be82bf0ce2081c68688f310f621fc3828c93117236860c183469a1b1df437b8743015e1b8402a8c3702a608fc338956d0c6a081c9a883ff1bea4f545d793772146491447088a71626308e5b68c0915892ebe5ff8347248a0f149b0844911c2229c4adc1d1158923865938b2b163a2ca48fb8b208ce34d84a858a170802080215fc23f02a630dc370888d217623cc9ea83ff04020a1e10394508403542c9af9361071a0f1c69995df221a0f0c45381e5057e0804143896f12b5143e05780b9021a01540aa8243186e1bdc4f887eb04be19c428783f104121c1443d8883175e23cc1a383b71daa032c03a450f80aa02bc05c810d02aa1bdc121825f0ce227c43f586790cfe19f461b87430a0a143c43d870503d2238459f8b3b15a62c149f38b3c8a1f0ec43c386f700aa23cc6e485990a1e4e2c6d0450f80aa23cc2f3852f09ae196c0f58f07036a4a640ee850f029519c64f887eb0cfe19f461b888d217642e44748cad062622ec0a894531a19097e4f887eb186e1bdc3be82050e0a21ec47488f311760ffca44815105c609b45d7950b26be577c9b0424380aa090c32a865327a6048a121c05511163bbc61b867d0cfe090c3c39591298a37248e842439cc622ec45b89f111163bbc61b86f7040a1c143389489110655a40a893fb04da097c2f58370841719e42e44155815e1e043c1810d017201543a1815510fa16842d28ba3041623dc83a88e911da3a341218a8d0aea548a105c20b13c316a49f0955c92db229c4ed420b8b4216942d48ba310fa08fc47983ff04160c7c134896d114e517c74d496d964a2cac5948b1b16060c846b18383221a25b2134c87d006600d4637420b974609a45d38c8304162c945218b2714fe2c7c58d8b031642308c9f8426997460d2c6fb820b93c237720aac0af0f021e0c08680b900aa1d0c0aa820b11ee3dac1348ba3048610ca14bca8d11d9090e47b8f6b0cba27c49b383ed0486494402195fa8487392471388a715f600745c18a9f14c6090c5af420b815e04340aa8e8d0f0608fc3c080550e86082c7b086550ca6054c9ea851d0aea3b149a8829117460a5c18f945706ee49149448f04852f2e8c5d3924f052d3b164458ec49ec3082c057810d02aa1e0405c80550e86197433c89f10cfa19fc1498f6123b71ca48e8420b815e04340aa8e8d0f061e0405c8055111a082c32a86530aea2a3441c91db27ea4ddc6c48e8aa3b7194c32a888d1d8937de6fb8aea84170d2c0aa80af0f0608fc3c0810d017201543a1865d0cf227c48ed8ba326ce082c70cc3f127f9082e10588a7003a2e0c54f8a6315f62d7c70c8b3ca3b719fc33e888d0e52476a762d5911a0a3a0e031852e93c3229c5c18b9317162a7c5318a1d16be2cf45b689e1071a34cc94d8c4b05d241dcae24df7964a27f45938b2b14fe2c7c594820b0f561cec6dc8be9209a25640fa8ec486432c946dc8b2a82ab) (ReplayFast.packedGroup 6 0x12e46314dab83a2442c6d5558f83a200e4096558d8dbe447aac1ce9310961fdc570557f85d22132abec7450e1a1c3cabb84c12be6263aabbc74517b21c3482f84bf093155d694d8d1eaae305441914ee388a20fac7718340aadf1f5480190072ad31bdc382556593e21952ab1c27d04f20b3c11e55618c8a27c445b94faaabb135c5424d0d95520c5c686836e9d3723d484a89f11d363672895c6db225555662168aa8aaaf306c5f4554d9a9246542eb8225109d54c61d39304a193432402d552f82d20652a91c7d52136545666b87a09d3f21dc74f8870952310a454855038cb23b3472154ff8fee3d1aa79c7d52321276600889d8a9db1fdc5af54d58db61f349da5185878e46145328aaea9a72fdc48e45518aa21662940c305040a524a6bdc0c51af547267ee8c4525022faa622c7bd23911d2e3a58c4480bb1d2c02e542d8c122192a12c5a1284946f602191bc8e67223c3995359862e5582716c16b1c5944be62e93589b4b189c6d24c9f8b4a44ba100c201193d4fee33c942ca6ab224c9fd528d810e4a327b7c42d1edd39de3b58e76a58f223c9634fef87d23fba993c3ad264d1fe642087f8a5f70c6c97d4a9991162a62717c31b1c5d3d4e99d8f52896320ac68086dd004212c444588e90d76020416b87a7276a152c0388e470e8133961a880f501e64d520aec74b02b90e2e1c58ce4a98342dcad951658c0a45926d5cff11b553e5e00b8f9680bb472c02e5073a2ee41ca94cd3d52531219600e88648a1f56242874e5d94123972a12d4250b8d42362d0908ca37b18cc8de4f89915a3e226d0c0311b4138b66c78e2ca6b328c49ac503d911a40f21aec67906b925663a2895887c327f41f053f580f64fd2a16d4c127c94fee9f093fa88df11bca16528d802e4a327b7c8371edd532e3b28d92a58f317496354c7911a4bba7f7c0611fdd45d630291749dff1b6c77f51278d6a449a100c2011da9337e47a8cde9a0f109468354bdab263f4a9f6c5c527d951360de944ca7ff22049ff52d38e624b4a975d2eb02954c9e2cf93268b131d6c2c44d3d8cbe34f27c0c6b11f0152e61c6925e8c87221432149318cf624c2a57c0612bcd528618295e28ff31c243fc547f912251fa978c88b25e14bee44692faa523222494850f38b4643ca6aec88d1ab94ad644692b49c171b64705436591160d929a1c3a326854ca62e9932889cb223427250118aae404280cc893203101ce2d180729c5722247154e2f912638ba702c62f1c09311e4478c4692af23e44ab53e58cf2574a9e2c39d27c94b7e2bb93c4977f224c96f453591222efa22dc53508b5478644491e08cc71b64331549f8356545286ac2b921a952565f58d1f17964e045f35493875e29d2a48cdf30d9e1b5c34e81d2a91f347c8418be70d3a52f2a44d08b093542a63de8007219e16bc34e8d772152100c174948790a21b2c226548185320a846a686cb10a541b6202906ca8cb34cc0f4838d20ee1d341e38325018a02f45298a8f141a4f4c25e8b692136229c5b644bd8e9a429448e81f50f76420c68f8801097a2f9aa31c0c50cde4982a2bc0870112113aa09c7070e06324c440867f2b16276a84dc7d52135502e34e93e783921b429c0c80327014f4e4018e210e1d4e664008bcaa717120c2eb86990a45091e05e8fdd214a07d4abb80531a3e26941235289a512429400380f121052046207881111a54dde3a38fdd214a312c68f892b101b20349b4c2270e1d1f1e3e3828090b71f3442d52898e8e3f7493bd0a520862472928cb3115de446c55c4f798db61f5437f8f790e01493e1e38bf4a00f1b6c3ea90030e0130a6614865328521c0c38388830fd24332614c881185117be25785ee9e6f22e479b8fe48c2318445b78ac726f6401a902d4d31621476e5ab8b3315760e0458451d1a386231c0c283f4a387152c3f64f478f56279a43cc8791e8e165a19cc3390fbe33c28c5c5a50bf61b6c44380a92aa51d5e8c587570e9e2b8a8c5cb510ea22b528b5c20704fa09e417f823ca177134c4a250a38a961bfa81fc207274d321e36d8c869ff749dc7ff4f979d260bbc9464f79a8520b6616c8f6199ae1e927a4cdc911e535fe55b840115650e061c08d7e9e8302840c180de9bef37dc5954f0795b23fcc5b64eef95ee2b3475f8aec9c4f16a4713865a9dc719f44f88fe5056e230276acfb506723f92762d5b92b6d3a0e15b8ffb1d060d0274dd20511853a0e05180de9c932e643ff8b9c9bbb155c3f94da1806e01e4af747f98ff21fdc5cb4d0da86a29c2546c49516a927865b8860516a61254a3749638022274237cc1e90166502a338c5a50bf617dc11681ea8a0b492c76544598b4219e421942439116398c12188ec86731fa433e88be84d310bc047425f9d1a1162121c729151907ae3298f790cb505563d78d1e82a30314abb412392c607fa086c0f306a102e6057810d0246278409185a50b42221443e888101720154057810d02aa30dc37b923d11e6054410082430f0e097c64986f90fd222e46d083470cae325406a8bbd0ae207aa12fc5a9110a21f444088c70e0a0ce4a2693d1006648742184243910248f4100887d11e616a44428c3704d2081c6e487050fd222e46d08c94840327c445b82090e09054602a812310fa23cc1ff923d015e02e4086888102aa30dc37b874302a23f5410082430f52))) (q (q (ReplayFast.packedGroup 6 0x1b642d08887028204943f786530cb619ec05680751d151fbe36c90a31eae1bfc3f796089f2f3f0c36c8141024a22242d08679186e194c7cb90a31ead3f0ea2a8fc2a54f1d945a549ad911223cc2188f4905b626b28cdc88900fa59827e1c1250b42194c881956d1f864e8a806c30508e6095c15d4fc38b42194c88186551a32116447b820b23a201f4032852e9f5b3f541924141a8aa0502656c7171112168447992a70fe208e46568e8b2bb24c6a0a0c1410dee22242d086d9110e049432a80ad00ea17227cbc5a10caa55b42e481670ddd39f62d0865300fe01ec7ab85c882831c840a047f180fa58da390c28327450506a2a81408e2f222441b8e2b0b0f23a4214890082834e8c2d081250ca6440cab68655111211649f2920f11ee479431c80a10282060c8e888f300ca1c5c3908e7c824b04942c3876d2ced161e092828310421adc35a868f0fe241ec7cb865d20a60a4c2c34f97824a1adc35a88210fe241ec2688689059e59e42538ff70a9a21ca3f8c12505061ad435b868f0fe2197482982931f86161e5d582bd1e2e581c7d68ff1144a29ac5b88b410da21b3ca0581cf0b0e403278bc8f92c5d26767d693cb170d1fc6092877505061ad435b85a1133a004454487f12ada1f424ced6831e2d1fc602c933f0fe205b2435c89d10d50a0e47a899c824b0494b3b945505053aae41b8233135b13443444283824a26b414193a2935b1adc35a89d920f600444b1875f0026276c2c68eaa85074fec31c88ad0d6a1344092868f0b5a18f441b807723c21a2404a80cd042608cc11b920f27f201249a88485094e3fdc0b48531118e47341e2814706ee4fc43b18bab26ca0a0c96c962a8507466c88296871c5216342768cd522ae446436a8675135a26c47cb8be700a60a0c15081e69f2f214c7cb952b18155a1e5988b0723f62b52092d455024950967d6912f973238a45a941258e86222435a86b70b42509473d89d90022004c4ed858d1d565a1444181252ada47f44eb9467225e490c44e852f078a289c2a588c69d571ad435b87f511b6356c4b1933b1d562a22a12d6870db2049478bd42500ee3c5c8fe5687ad0e4e8aaa2c8eb2a8a2402b43c8890b42221c23680a3015a4fe2b42c8890d6a1adc04056839fee0162b40cb3f1b262cc2b3fcafd1b262bbab3ec1d71d0d59ee2cb8872acf316848fe85c70c72033403b567791121b64b33567584664c627e1c0111f8559ce59c8b3d15a63fcc57656719696400456e566f9c522d2a6bfcd7f156959aeb358b24acdb299456c566ba8121baab22d645168159a60f5852f1a82018c68256678d6a1adcb16566584661a22b31d1d92596023c8ce83811cf55986b1b88f29e9320d47a44cbd973232f459f565f839e4502b2ec5c10161596e21694b6a5ef574468d521f95b237e456a4721a43e20d439092f7195959660e88ab4acaf135caf54da1819a3682b2ac5a12951594e35a86b711be5494118836b06da0c6c7c75651802200c2b27c1dd031206342e5564d8db6394a138c2711cf5325e2d0958120a6325aaf0c16b063912b636d8f7b0b4212b2ae5d5e114c2572a540cdc9086201c454056478b42591ab25c28b05f20b82b24c0cd0b99591ea3385caac8b2cb458b840128d932f65638b15197a2caab21d09115fd59062d086471e16170444180b100ed58fe490963d913a2c6a256d485095958eeacd8076924322744908aeaac7310c44739637836a3502b1acac1161e2c941c08b68ac672b0c5b58b2707022c4263bcc77164d04960928058a7f316849fc91fcac631ad465d562f885245fa8f7c82f23dd58b6268960caa7f54fc599562b869e2c52b14cad503f62bbab13d39103b958962eb8b0aac4715dc2bd8736ac43459c5af561f8bae2dbab0ecb69161e282c560561b96e62c0458c8a0b15950e3e57e8b61170a2b1c1c78ae2ac3312545a3860b1571551eaa38b56ac2f12ec5f356158b52583ab09d60d00e2308439c561183c206fab07c035006e1cf28b3cb932c1e2e0a1bfcb3d06fe459a4f3cb0713ce2c3ab07cc63169d583639e8a610e6d428e2ba85710e6d325632b8c950a8e428ab05c7511b7d54fe59a953f1609459e8b38b82ac13581437f854b00cd581638182b70dfd540e46183ed2386540aaffca1d14c62a7c6aa4a97942a296c54b8d54aacf00dcab355fb8e7e2e221bdc37b1bfd57e6180823104f5376e3368ddb1b793a962fd81011d4957de33f8c8cabe726ac2c755ef842607a413b55eb8a32145c2a68598abcf1b9c37487a9090a3b12af2c0591d89578e58e92a115a1578651883108eaf1d5c5c68adf0ed22d326a0c65b1a8219521c5ca1915362cec5618af90c3a0e2aaeecb0f16261eac58a55db8cfe27c46358c93040a1c1aaecc5710cb50e265748b0515660e246ff55d38cfe27c46498f38ab970b4c13d55c98316076a1accecf0c0a0d642d955c5967a256c3d955c3819603f405855bd8fc23b423f7c06300c21fba94fc06104122fc290bc5950a291d3e3a7929e99c71974223844d078a1b3467188c68f7f485c40a43d987b2200ca2b8921108a210c3e087bf088e1b3c5f5917121b556ee1ea914093d31ea432e86cd118e0f144f455b988120ba422655b38b1a419442855af897e1c32ad4c66f2b3b07343685593ab261b52acbc1c90da9564e469844110a14f7e9ef8beaab23) (ReplayFast.packedGroup 6 0x32b415e8a871d7b29ac5a98b7117322f6425c8ebd2232163440084eb0daa066c090879097ff12b40928cad25d92a1e68592bc895b12b40928283299929b63d189b1854e21ca256c68f1362581c79386b1150e1684ab68485024a05045d589b125da581c3a9868f095a21ec43f888d24263c7c5ff86392c8e172c53680db0dee1f5c8dd4bff81b24fbc5ff93c7040e129a78fd53b1a16530a256c6b50d6e2404a118141106621b447584ad05ae440c7fb87a297db12e42c68e290cba3c7cab64a8793621a3cb038bed150e3c9e32e912f1c524fda5f6c9b10d622eac09292ed2c0e1d4c3478485299251ba543c1250d6226c434785a1299238124d8c1410b4219e44d8933b117e230c4b88185031e1964881920e936319e4456859b0d622eac09286b70d6a1a3c0a0878b0b4216b4464863d11b62a1cab684851e4e2e9488189b128ce591c31c8bed16a22d2c74895e70f5207a43cf8f9111062ffcaa74bed810a342c5068a53166a4b2c5b78b691c520af42c68e912bce194427386d5054212dc5f6505787420dba4d8ca5f15362cec5a68b6b171a024c15e89b09e4f1bdc80349b18b1a1d9471484e722321b5425a81c9122626c44e58675102e451a543c1410cf21adc35a86b10d1e049454385291e4e18e49f2914914da1b6c87f86f7031e4d7a793c141024a1a3c35886b50d6e235c54386791756168408c8f2720ae121488186db21fe1f5437b8701110e0f140f4846d06364b345838a1f15dd415e33c85a1258e483a793c5ad16762be45939057090a3202543c6791756591c31c85ad0cf21684a33920f090a046482b8f2716a2292c5438b31168e2bbc58e89d90e9a0e341e382bd20da0c948ad90cf019224dc495880124353c9e2d686790b42519c90784850232415c456863d0ea602146858a53166a4b2c5b78b2115e60af42c68e29071a139c2768f2720ee12dc489892f1362246433a803d0a864002966c753010a2e9c64192131a162cd45b78b2115e64a3c2c6907708020f1c273919529fa0c92909d4151629415e52f8a9b16762d345b58b8d15f22c9cb0180930eca16341e382bd1c5241b4192817d09ce433c25a9056a18b1d343a98b50828351540a04e7f860e080c13e45e9841217a20a0c721028138165a08aff19022cb214bc7470ea62d2a0a0c297024a16840a08653045a1954702888b0c02029c0d990c49c0b050473f812527862eac14b85a102821954329812501723814966848527da4f3c7ab914900fa18e49b188f30862514c03c80a726f21d5c1d383710426484c7cbc74d1f2d4de6a8588a726f14d8e2a3887b26be05a4a06535f9926019c46382b50e0138168818e04852f050414b8e7fa746116647b8458852f1c8403f8141024a4f2c4808e7f11160a5c7314e7fa79616840a0865300fe3d5c092956d26c24d8c73f935ea79701fc2d081410ca63d5c32a920f014201da50cc0851432297c5a68b8b16d62e345c0858d0f5638a488c8d5b10a61b5432887fb25ef072483241418e420502966c5a12ada47f42e38639258f03344e38a351902275a915c82911f20c0c74f4141a8aa05049d15033875a3ffa7b5c89d171d050635881252a521ac40a08c3727f618e47b5933f0946121499d88db11be1adc35a812502d200446498067118e0aac15882e10426484c5d5950b114e2e2c5b68b4f20261d348195213971a2dbc5a8937523171d4c3884f978eca2d327b5c5a12ada47f4a3380d7019a324c4638ead2ba10506a2a86b70d6204947b58485267e05046568f9711ae22fc4618da31dd505065d281409f2f3b347218d891f3d3dae09286b127861ac409285a1195a3816ab6950b26be32049b04cad91ee3daa640c3c72bad05067c393650dca2e045c28b4b18fa2e0a092c889024a1ac40a094eb19023814656922b0b7e462a702c125028212c464088f90dba168489386b1208a53ac1ff882b111252a47cb867b20a619dc71c85970f424ed41539567258e21cc7bd842f035e1dd41d88e051faa22c66de8fc310d721ac66c889d1162349c1914fc3965a590c5a04f97a3ca53aa640c12502821ac464089ad195b53ac36e88890b422f5432a91e5036a1bdcb094c818282049435885a129523e5a0a0c1250d6222242d081410db232b4410876d139a32048cd9612995b04940a08cad11121ac4a2a86d90b42221c3298655279e02b42e480372a3532b644481410db2168444381250d6227346808fc30cf619dc33c8cad0e2e24043b8842b259a1cda7e1c9cd11121b642d088870d62195473e81b5015a01e49634bbf8d6222242678f49177e4bda0a0d4551112049435885a10caa194c88185c90366484c01b8c7e824b049441586dd111205047e193f90cf63bfc4d6902327954fe60928fc329d620ac36e88890b422f548f293cb89a21bdc39b4fc3824a16845fe882b0dba222478596771d6a1bdc05191fc8283049441586dd111216840a094eb29523e5c89384d105ee1cdc03882db0eea10bc11c4f97a9d647944d6c82b111223a4a7586dd20a619e4692871712021fbe21580808283049441586dd11121ad435b96850282599c1b0c82b0dba134417b807105aa008442f87a082831ad435b81250dba20acb4284d111125504b0641259112168409281411f861b6444387ef1112208447488f323361ce447c836113591fbe7cb88891f86)) (q (ReplayFast.packedGroup 6 0x21440d8125015e0bec25685a1050201f426a88f310f64cdc33d90530cee38e42cb89b10f4113560a080851036049405782fb050201f4256904507fe10ac0d781b5085e06e42ce8ba7009252341d888b1019a051a17dc6db0f9a216c66d87010f4221cc66b830114990a0617d8bab028212b40429045024a1684339829716a62f54893865d10f613546db93b311f215fcb039461113a2bac5908b1b09720a0449086e309cd2d4e0428125015e050425690450b9219ec8298e392846050440d84ad145a23cc43d94f48b931684a5485c8945b168416894a923ca19ec33b8e392cf519ce17d812529e10bee5d58141095a02148228125015e206c5c78b5316e212e417d807b0ce61b6c3e9c7cd2a2a1c02339c141095a02148228125171e2d4c3a980af0e2219cc109807d028212b48228125171e206c2ce8ae500ea087c97d8b168ce702140a084ad208a206c2d081b502ce23cc4778e39266a21ec47c879f0c9638122cec5a10cb6560487787d3060e21ca17dc141095a02148228125171e2cb4057881b0b420bec5c386db0f9a216c66d87010f422a2493d8a4c85f741145a984b90ea629ac55388410f1623243a4871104260b2417d8a890ab62f5489388150cba21ec4e48db700da23e4a058b4085f72d4c3a98a6b154e289457f8957168234cc0f494a7060209dc13a8039008e0e9c6c185df1d2a2c5a117c20920c50216256812505f608bc042859d00fa19ca3ecc9cd1cc6185621589008b3b050425681250172168444586150ce2111454c8bd5193220c46278079120219ec33b85bf0b823a2c77f845d26723bd2042c125095a02e411781410fb2021486292ec810b08bc0a084ad024a02e43ec82fb0b3a28b49258bff032e2e7c04295cc923f03b41c391a7123d02165d585a1010a1b6c6608485211a1c0a660d21b27ed2ffe25681410b42223489d815897db05ac32d4085975602149fb889d063e290c5908bed1a2a2c9458184b90d32364c4ac86e70e2224bc14c895f1b9d2e7e09294f114592a1e36d9604945b0504256822f024a02e43ec859d17560bec2d08b8f151228945538a6b16a62dc45cc90c5032e163425c950528de13ac3fa8801100612140ac892f125655b458b89190cba414c77f86d705262e1c2c48e4d1a3e073401e47d98b4219e480394a92ad908be17d84ad028204942d087d9111608bc41886730889283e2d090e28ce7222c269926e87b31634a84874f269e417c38682c11a3e12dc495422f8fb2049444584ad0ce218bc023860307b219cc05c82fb028216840ac89cd1cc64bb4215846108ba43142228bd50a5619ec2df8f81045e12bc11e827b145a227450747d98ce61f643fa8a87218a5414ae690c5113a1fd49f54a87824a19cc97647d98b3a0f643398125095a0bec0a0815925da508c3ec95cd113a2eac8628085087627f45908b2b15d612e42c684e7090a4ebc32e90531dfe0a4ca1f8a0f1a2a2c941ef823f1b26256424989088fb32eac97690c5284602145128b5316e22e64a378b17097212149d7865d1dfe38a45c3869909121c4460d8e588b3b050409285a117aa19dc26a859d27650f6633984ad0282049448083d910621f64543888b11da06e42698c7e950f19ccb0381250ce60f6497690c50fea2a1c44e93ea950f049433983d925da43143fa94ac8fb30bec339814128e20f66339890105f612b40a081250b4205644778e63174e0ffc2188bab036a195432e8c832c0e4bb486287d927ee22745908aeb16362f64a5c83d88fb34bb45cf912e8ce7049425680b9028218562d08679266e2a1a17dc4ad0282049403d8833017234045d58673150e185421488f310f62ffc82982fb29ea0a2c3ec82e1174a084cb03807b01722a1c9768e97113a33025ffc4ad028220cc21488f310f601ec03f85a10ca619542e485291e3e47a230ac141106612b403d8125017234043398a8702b22eac15e85a112024bb4b0388e911de431443d93b50f5202148a38bff27ee354c44e8a4316422c6c581858d09721a74800861521f1451e6808bab024a050403d84ad01722a1c48092ed218a20cc47783ff2c0e0564512946f090a2e7c8a385c89a0304942568141017220cc03d8d01139a10a454389008ce712b490984592c0e12b40a08833242610a422c8bab024a19cc8628e9727ee050441984292456414c17d828b05c222741098cc199822c82915cbab00f612b42e484852437163427384b925793a5e03d8b7128de12e424285c920a60bec1458e9705c1484e5d581250ce6431404284ad028202e4419807b150e24040ac960711d223bc5d3887b07fe4ed464187a924262e7c44e8a4316422cac58d8aeb29721a7434c84b90b1a364c49090650a7e139a5cfcbab218a02145a08a6b16e251bca4e8b170d3212145cf8e8909122e1a909c141095a20cc03d812501722a1c5d5960702b219cc96684850b9253248a3c65d225d2a1e2d08679041652a42518c03213519ce09284ad164e19cc22c8f6a8ce704940a08b2715f212b405c807b167634cc0f4889d171e082c84d9654895b12b43588bab024a1adc35a868f150e02bc91586729e4f23dc7db4f1f8aaa3fdc37e943100ed2ffe44e8beda18a2eac5908bed16552a1e5ff90c5095a1adc35a8cad28460af425686b117562ffc656843b0d1e3af4ae6868f0d622eac5ff84ad0876) (q (ReplayFast.packedGroup 6 0x21410080dd07a626b46d085a11c0602e40a08da31c9905062d085c1220e196c2958bbd0281368e10080dd07a626b45d285a1010a3684701867909ca414c149865d0fea20c46d18011005e065c0b5865b0f320f7c72cc88d223d393610080dd07a626b42d080851b42380c33c84e520a60a4c32e81591c86065c0b58e0f82b22e947b98ccf1c1e00b41ff83df11e623bc976887f120202c421d80e31c9a4fdc44e8a7f1ded393638585db16e1390e10080111a4a21ec47983ff1c1f501444e8aeb16422ad45058b029c0718ccb2443dfa5da380c9fb943f113a45dc4fe8aeb16422ad45818b25123e0f7c75b4e03973228945538b87165a2dc45648aff162e247c82f839321c1368e5d289149b430f4c33c80dd09ca16841008be329c5352e1098ccf999e22745908ab5160630cc6a54ccf96e22b2457f8f1b162d2f8e03e852b1a35245638692ec89cb08044d686790cee414c04285a100fe01ec41985990172056427280770b0e21ec43f888b14b2045426b864b2cba14422c3c58711e523961d9827489cb02e404285a10c661734288851b026638d426b43d381ba245406e89b10109050626b851081bb080435a86b701ba050432284e507a6508c100864520a653ec86a82b71c460d72272d0530cf61b6c77f87d720c620cc7b043d382820f4c06e86b5028219dc2cc864520a6197435b86b1040202145f1859d10660a2ca7d8f0b0f52435443d88830dba135c33981a51f4e1394288954507fe10a4b1f946c8b3b1adc35a942289cb20ccb2043d38cee02142d086331b4217320a0c0dd0282566c1aec6b70d6a333a0d2c23110da1394480414181ba1adc35a80850b42171c3198141151243a48ce83d31b4505062d091fd28ce0804294835d10f6069403b80d10282019a0d2c35d11ca223446b887b04021ac40d285a123fa519c7d18bbd0a5202cc04285c70c66180c347867300ee320406882ff1f72019c23c82b929e90d7610085a123fa167436d835d110d37366e68aea8b3b080441986b1034a16848fe94671f462ef429480b3010a171c319868f0ce601dc06880a3013e3ee4033888705161e542ce8d15885a4c1a2cec2f90b8e180c640842905c240341e2859d236e380c558459da4862ac468a8af2834b080436e882b0b3a5a1200acba7002a50dc8d881a48b3b08042d091fd17fa0d760518076841702142d085c70c66167206ec6b70d6a1ac410080850b4219e49f2920f0c0618cca33852906ba03744e989712b6d037679380dd0db61bbc0c790fe81bb3e8c5de80b31e4e1a3c3398c81111a3c9c10588870f321e5446388bf031e03741fa88df002208c4b254c81974e50dc00a8c8128662c1200acab115d22bcc00a8aec86bb2ff4105c0a308d90806042820b094208041ae849d1c1e4e8a719c3190685383e9f685a10cf21954329949917fd082e9d1835d040219e4acd807504153816b1a8b3886bb4e8c042835d09424fb424282010b4219e432a84592292194c73e85b90c5a14242838f5723a201f4030816d1c0a3b3444683b326b608f49f88b53062237dc6b18dea9c0b0d742d082010cf2194c7ab93cf010a4fb48a4850709e216e422c84a1090a222434494bb1e920ffc11a93f1114e2e4c59e850f15c1373e3b786d92c090d76a2a80850b42080432a835d274536de1d78f4e936316847198a0e85032bfc50f8b168403515414089b104024e8a00ac3870029080635880850b42430c31984a12b363e3c35b86b5186e4cec10088df11ae220c03b803506ea598a4d8c9b12745368e1c99242936316841408085094247f48618633220e196435a852f0fd226c268acf5515d134063b786d91c1645cc119901e97ff56dc21a87ed1d162ffa66dc42d06e9135676680768503135404288db05024e8a660c70d171d0a0633c8da3117e230c14082b90fd932b6446842d155223aca39890089ab515435b86b509aa2e7e008896d92da39ea26ac6b70d6a1ac404285a109aa202c03b83192b36034c242849d267e172c0b480a709e2141c0338bff173e3e1c6568ba51e5e4d72656cf870d12084c038823322fe3efc480942703d21bac9b29537161d2ffeadb8fe520812e7e2168cc5120240f2516c53f0a721b3a26ac0850b4213548798a2d090a12749f6933f0b9602b40b4850709e2142403393a30d62020c6568b9f111a10b41b793f507712e7e92283b326b64d945a98b9f0f52577446388bf078a0ac415a82ab11be4684170827d0426352c5574b9f8dca2e943ac868904664db25a9cb0f10125872516c6b50b4247f4a33852f0a964e8c4d8ccad11633ab446344d58d6e135499f8f9f1c8622c226ac08523fa13540c788b1886a231c9d146738f06011428a45c9901616767aa919c89ab16842e38f2b23f912b63bb8274888b1fdc5f4884d0532373a140c5a1093a152c1ae865882831f5ca7a412582d201da042c4ad02820494042881b015e0a0426a84450db61f3442d929f1e6a1c043d0958123d2335a26ac5a100fa4cdc33d90530cee38e42cb887305620abc7118074888b0a040428141103612b42e4867b20a638e45a982fb80fe14ac03c87a31f62034c66b8e0e8503021409280af0282206c17d8281139a135426984450372251226ac81b0b422f54295867b20a63e0471c856b14d911160a084ad10362734092888b0b4228b422242818282) (ReplayFast.packedGroup 6 0x508c1ef86b10d1e05042d0846d10da03742e743df81060a0c35b86b52846237c041828307ee1ac4347808502824b9440d85a108b211b41ef8e3900ce0a2ca7a82bb0db6083c2e7811301bb02cc06e44e582d243c21efc5a107bd11b6763808488b3168417e806707bf01dc06885ce87a71d1c69a827686bb010c73a42fb84660a46021827684031dcc057416d885a05b20f5c14b1cea010c1d841a5874e010cafc416d9a2a552a0a0c7210105044e180953c81bb171c3018c808107080404285a101ba128424e808302820694089831901a605b405c81eb05220bec03e816b08da1954ae180b10cba16fc08596570b82011217dc0111e9a20c417d90528523021406e84a1093a020c0898201028205b40f58833052221ec2c341eb86ba1fca0b6c5a10cf24cdc0b6411381ba020c0a080770402021424e811315420694250848527190506041808501ba127425082010b421ac435a86b702820c640698011106605b465681eb21e63e9c058864f02d2019c7e6835d85720adc71141eba0a619142728fcc82db034c04286791e4e56dc7f290f303be54bc4b841418d6e1ad4041808501ba1274250848504020504a7781138cf2281cadb40838106044c10080850b4205b40f5888b1c1218b42fd810b06ba00420f5c16d0106044c10085a108b207ac0ac8e5910621e645f6801083d7116406e8083034a121404284a102da080408980b9174a12742d081eb0fea20c4008819702d611b432a82930cba16fcb2b83d30086333c01683de83d711640b680dd0106044c10081eb0a123d3472190528a13037404284a101060694089849d0b42065c0b5846d0caa0a4c32e85c51c1d07ae1008085093a1684319893121e60334033850910f623cc4748901085611742318011029614ac0f54509810a127425082011a4a3d8c008864b01fa01cc43f88f30c2a23a222cc0dd090a0214250816d010606941008113093a20cc2c3887b25da2d4c14887a920e250ea148ce2d29ea56020d2c085093a128410085a1111226b4a7586dd10562f549e081a482db020c089808501ba127425084850402168433c865508b24cdc8798291015a02840b48f4d17fa45244b888330c5a1424716816d10f642aa283c76115c50696038961323061d02041c2010d6a044c35b8011010a037425084850106141c5d292ed16a61e7418d81a5287641c43748bb9294e07ec3dc8afc8f3b037424280850942080435a81130d6e004404186b10f3a141c5d292ed16a620cc4eb8429287641c451a87a920a61914a7d4a35890a12844eb92ed0b4256d424290710dd207a46e681fb17720bfc6a5849d2c960b8413b94cf14692ee657287b915c52d4e5958b2d21f62c924ebccbd13ae27543dc96448a0f1ad435b8011106602142d088890dba2ff478580a30a0e172a3cec08501ba128404182010d6a044c35b801110661274242893121e6019c32386451e160a2ca7d887b11061b743d490d505660adc0398ba501c603fc3ce842905c2084c5a986e5289d2d4e3728353161d1e764808ba911d60ffc3728351161d020e10086b502261adc00888330d621a3c06e80850cf23c9c8798b53010612847b98679090a2e9c4eb87a9118e01641e2816d1bce142478640838226396435a86b7002210b418d888d0d62080406e883316a602142508ba50cf243cc7b98f27057a1a3c242878b09b216843ce8fd507723f1c1b7821301c6020c32c8795118e0f1463b94d70e1e2ee460590710dd235646f381fb1a7e2aba605cb8515822b746058a55167135667ea80051fe241c43748de703f62abc6d18ae297732cacb358845192d1e7604280dd0942080408986b50d6e00444198b53174a1ac433c90f31ee63964436842d063622341a58f27057a1a3c04a849d090a1e2c26c85a10b5a08fc68a94b52ca608c4071865906ee592c3ce879500ce0b84463817105c60f145dc8c971b422b046ac8b389b43535c0028ff120e21ba41508de703ea3684387822912ce2fac48387bb2b5e2dba6f3cafd15623d0c5764da1854200141928da11b46356459f4da385421eec4008d1f124625bc4958919231e010409690dd03320f0a6d0cac701921eec7fc4c97956a356458d4bb99586356459d416d87662e9c4eb87a9118e0f14823956302d92d4e04285a111121b745fe80a32292141e27885070e6d2a862d08be2946b14242e5446daa0256021e9d43d0dd2502444e94a68227044c04280dd09420f4c242949686bb20cc2c3411380ea044a0b6d0b11bce0c8c4ea94c303f62b3c557838115a5044e2d0835d0cf2116432a80dd07a602142508485040205b40308931030a325c46387a90c5a044c23689d793aa41c45b58ac315f22c4459d8b2701da4a3a4eacb5315ed0f4e0a0820086bb0d74358820101ba1adc35a8f2707a63e3c550846d9e4e22344e3803513aa275c2368a3506ea0f1c1ff8ea095432e9c03b92cb233a09c460491d88cef58cc59d43d3810a08040a086b50d6218cc498897100b200c4b2b414191121b744158eb481bb080404285a101ba0f4c32e90530cee19e44d681411772368418c80d30b9a18b405c8a8709ca1704550883105f52a862cc84d70ce51706069831904064ce47119451078a50fca3544e5a1aa41020a0c0dd07a6139410089ad20a602142d08da101722a1c0a0888b1c1218b455085fa8283))))) (q (q (q (ReplayFast.packedGroup 6 0x259c079822917d107aea318c451fba33ba054ca4f16ae2ccc5ad8b5d0f563d646dc8d630fee07d4abe4083906e222404180150d622e8c35b86b50d1e07ac3b78e0b0db2084c11b82332c1a2e9c1d893d100ee12bc68088872c4a13d427880a301520d3c0a6871b080254fa0f5c1eb29d21d64153cb83051f229c59241eb83d653a2137c8a7165507ae3478ba326fa20dc0f5826f0507374c57d426f857a09bc50e8a6316da2cf45c18b290de6518c2eb838d078e07d40fe8fdd1a3e2fac83b8325179602f4b0b426f857a09bc3bb82330d1212bc2eb950c84df3f541368a1514b62da45928b3915ba46a483b81f7242a45043fd91b884db36e44538d2683d70af45048a4f16be2ccc5788b5b163e07ac39d838d20ee1b44b2f86ce841f1ddcb32420b8eee08cc2eb84af0d1107ae26c8a09149e2d5c5af8af116b6358c3288db903ea416424c80771a9e263a0a0c5d716ad020e00a86b117461a3c6d780150d621ad434780830cba0504a12865d0d6a1ac400a89f10cfe19f48e681eb0db23aac252901e83d7005435886b70db21fac41b86350d1e1bdc3b88705009207a415a8a4d055e3ed446f82e1046e0ec473993b91e061c6ca9f83890802143c90f414182821d0c755876282832e8c9b3937d0d9e404c042820b03d60502105cb5109ba587a0f5c7ab2cdd05060f58e2902822bba0f5cb511a1e2e120a0d66f1c524414373942d168d0216aad8b6081074e8c35a86b1111220dc041808511be0b6c06e877109a24c6a06ec8c31dd622fa041c8370d6a1ac444480830db229e2041c6b10d6a3aac35b8837002a1a3c024863509a21a24109823707620374739808281bb07740c58d8881070e3c1bf89d50f56020a042c6b511124f4441b80850dee1dc436c86ef110e018c030828f062a0b8411b831d015a3662042c6b50d62222435b93d1106e00543c48233010a03741198077118e3ab4297865902d20fd417c955081bb1e2411988370d1e1ea421a91cd01ba0b84092c2ad051d03763c487430c6a0b8c136826f256a39cc5d3968113aa1c6cb3f86e5078e476c19285af2c31021644184d10e81020e7ea95472a7e59c469496291b7101ce5ab8b61168a47dc5ae40158106050440d80850402049433d90531c72005447c8458802b04940418141103619ec71c801501ba0a0c2d08073041601d4a6c831901a602c40dc88f310f60fec3d08cd71c4501ce09290530106050440d867b1c72005406e808504020a0c2d0820b00ea53641078073111618b408585fa80e701cc47983ff035e10bc6908ba703d651b44308dbd21da03b498841eb8c6603340f5407390f621fc4468cc70f4208f45d38cd7054e01cc1d9827510d65272039c0fd00e5083e40d888929d61b7482781af085e348467087a10472335c153887309f609f41d980cd06b9082e0a080850106080400a81250506206c829867b1c72508c2c9852b14d905b644486dd011904962d0814117aa005406e8083266e0a0ca11401581ba0214041820102824b9440d82830b4201ec4ab90b9059e049432e867b20a638e40ee83df295e0a2c17e887b11061b6c325887300ee23cc2bf83ff02da005406980b101c604545f78c2f293a0ddc04a90e729e251848568c650c1e1b3c36b869d0d32021c44e95d5160500561fb82bb002a083a0b6c62d1c3a17ec2779572802b005431980cd00e63cfc071837710c1005608a8f73016202cc00a4125810a082c04185a101ba19540a0881b00f64f5497285a10b9604940b642cf80f601fc44494eb0dba584a105c07b0b420d8c06ec085010608040a0881b0d1e1ac435a86b701ba23e416792cb041619ec8298e3908b30c24438420b8106021410082cf103631448ec85a104161724874420b810631448ec8085040241ec04988f90416121425089630e8e41c437487a903f648846b742cf810623e404292e510361684181842908b221dc33d890d23fa140c2e540dd8d6e1ad4358868f010a020c100814110360a0c2d080dd059e41ec0088c5d1512023cb288fa31ee211b48ce80d90c66593c0a4446daca241ec04983991c36074436a857f0a2a489c24284a112c641c43d488b31f8a0b8c22742cf8282020c236814101ba0214041820125ca206c14185a110161394436845901b6274c2e584850942140c278886f10ee393c3d482cf05a20edc17b88eb293a21fc86681e9113a1bac59244e58d6e168406e80851016077c358814101060804972881b0506237c46b963b094201dc18c80d31ef6172c281816d09ca05a41e2865901621e547d3927b1f8a34341718377192e22745a08ac914aa2b920b6ce3900ce0bf47e240dd8282020c0b680dd08db414c32294ae82db020c141859c81bb020c042820102824b9440d80dd08b224c4041814110360214972820101ba116414183f70d6e077c0b644599c72019c17e887087bf38e46f142cd90ce0b343d040dd8d6e0214041814108b2077c14183f707be235c06e816d89ca01da06ec6b1010a020c0a080dd08b20a0c1fb84a1090a4b9440d85a11c72019c7e2828b29ea01dc2e582bb11061b7404f81e902da381433b87470dd11166879807687bf4b9417e806700ee24c40ef84e481bb1adc35a8085010608040a0881b0506037433d90531dfe191471c94af0f4628c4544965119ae0a9c13b87d081bb020c14186b70d6a) (ReplayFast.packedGroup 6 0x1d1c3da873b00a62fac4d58bcb0b1e565a175d60718764bb20c0c181002a01cc74d82ea83034e8c0398113015e20a435a88f51d3e0c0416891c500b621ec446833903010bee4538b1e85d7044c34786b1174621549e64113802a1ac45d180730d6e1ad4347888902261db436c96132c1a016c100c4af024b175c12d411380e6044c74d93a28227222403982eb040201dc0898125046e10b418d8fc6824b3d7409242e1acda2bca092caeb164a2c0ca048ad12332287c3d493a3078a367a089c829060208cc10782e105f609dc25683b309f610b4089812510e50b864148a4504220b8415b88df10e10dfe5d185d716410bae44486b100e61ad49e882eb030210b402d899c830300541ef846d07620604453837e8303012435880150c6a1adc35a8e7303ba0604031818d1b3111b65928b1d281236d21efcb33163e2d6c6208af085d71dd475542859fe62ce2039c6b100e60bf2105c09500ed020e89a858d0bc21d3c25b846c80e701cc358820b010600545d1868f050a1d0c1758b8d218a1d54571820707be2c546e282a5158d0bae3a1874d0eca1d9c5a68adf05d60f7e446955885d7081c90282a5875a010cab14285810601cc37086b104160c7c00a8ba3057a1a3c1428b5f143a298c54f8b93167a2e2c2ec85d7187644d407184c1097e0fdc589888d062e10b41b783751a2a01dc1bb83a104262b8404a95c5158a256c08f80eb22165252142c0730dc21ac41058083063e00545d182bd0d1e0f7c5b08aa314ce288459f8b8d189617642eb8c3b226a038c25f83f7162a223418b842d06de0dd468a837707422cac1098ae3158e07446d58285023e4abc1758d4d05490fde6e280f501e62f2c49c8991018e16d4516849a87bf1ac41058083002a2e8c34783df07ee140e2ec80e3057a223418b842d06de0dd468a83770742084c5f48b3b15862b7c89a8e1b03a203ac178824d0cd63acca83829f0e450fde358820b07be00545d1868f26fa322c0398083057a0fdc281850f914e2c0a281c5d70bb2322c28184d9063e2cec90291350a1216143fd91b910a22b7c17182070efa0eb453a45098bb203cc07a8dc522e2175c5e5892f1272310c06384c520b216d21fbcba322e2175c2ec9361142e03d41fb8503989650045f443f7a26a2d342f084b509ba1ec439143df8d62082c04180150d1e2d743fb870d098212fc5458a0917462fa410985d901c6306c1fb8b0880e71ac4105801517461a3c5d2937d00e62dac5068b5716da2dbca228b3516d24d94a7f91351832356c82f87ab091e161442684c305de4ba2039c0150d1e082c5d286b117464df4041831f057a1ad403981231916175c6e59171095e038c1ef8b93167a2e2c5c1913518963f7427a8b13111a0c5c216836f15520e843c18637008a57aa27ac4bf01ea03cca4a884f0f7a07cc37343df84de082c5d280150d622e8c3478083063e048c6e580e30bae322c9be83df1702312c25f8be91836084c58783f7911a0c5c66d43df84162e9400a86b117461a3c041831f0246372c07185d7095e322c15e807326fa358c242848f0712223418b842d06de34541d087830c6e011428b4389914e0a9e5938b031896555a091cb5f16662d845ae8b5b0f5636e46b187f717d255dc6df884d24a6265c177812280e74df49b08a9d14324f3463280730bae372c89a87b518964dd425f87ab0fee2fa46df884d24a6306c1778be08417020c44480150d622e8c35b86b50712082c5b787650eb22d1c1ef8b6884171d0c44486b70d6a1ac434782a704162e141ef8b511d561dac571420b906e1d7c3b08b5104162b8a153c74311121adc35a86b10eca1d9c3ac82a707be3aac56a4389810620dc44480150d622e8c15e86b70d1e0e245af8b9316da2cf459491350bae372c25780e307ee4f44a2f8b13113a10049d080f5172a0d3c1098741110601dc36c80cb170602c47ee864717fe01942778b4f041e2b8410691c723f513be61884b5221a57fa1c4c26f0d6254341c484e5914e2c6a1c4c083071200543588ba30d1e222441b93d126fa0fec36c888706323ad226ec58d096a364c236d2f70da9116658e900115a10fee6e585d7095e45c46458837226a229c1c743f791120c5cb2d438f857a2c9419087ab1a52358c3da8b1d091e083c568805f1d2607e407891408713005434786b117464df431e8b5716662c7c1c4838f16b50f7e36c876f2c1a4f44999438f8db2005444493d1110e0c645284389949e282444487ab1ac622745169059071212644cb85d9071e0f7c2168b0887bf293c50480e3071e2c2418b94b6871f0e0c20080f3069e494c00643899c5244646c9867505de435a041c08329d10d8e8268beb063b4a1c36740838d62020c17ed50d16d9020e04182fd0e9a0c5617c8b8a85fb020c00a86b105761a3c5d18c8b0bae45c49be82830d1e372c15e82fd167a2e2c594838d078e130425f941720da0c9474a80bd107d0bf63478dcb01c60be45f484c1097e229c1098c1b1606223421683750636271a17cc8a7164d0aee77e8b1e855b24cc494806d2816068c335957481532e8c15e8ba529d20a0c9be80a916be28745318b6d167a2e0c5c58b290de6518c1c683c7048f091c19240a9a6fa02a414787ab1b72358c7f9873b23960ab45298b21166a054481642ad83ea45c46e5942d1af6229c826885d164e)) (q (ReplayFast.packedGroup 6 0x38c4c3820b11ae2f2c41f884f1be637fc0f8904c91af372c07194630bae13043038a01148e0af40cd80eb22162adca988ad320962faca47891703da425a42ac0730f3a21b4ab08677002a1a3c358937d057a235c017890d16d6283442a8b6e921b00bc216834b002a4df415e8c8b1b96038c48684c10416261c4988afd238241dc196883e930f0ddc9828fd4926344d41a582bd127241dc4984939979620fc70d81d10cd6413483283c9089d24c607181c9080a41b407586d5089a0f145588849108e43fca988eee90cf219c6e5490d9b96038c017834b057a2e34b018af9078e505c83b83251586433ca98883f15be16142b291b891af4df4b0f85d716d62834529885595e644d41c683c71a6641dc19281e9017a12f45b4837f8faa55a484d42ad80e600543588ba3022608643ce86770d1e4df4456878b057a232431e89fd14862c6c5938b2106fe2bac2ec913509820e34156479d802a1a3c03986b126fa22b4419878b057a232431e86470f3a00bc42a8b3514022cfc5828b3b1b96371407980f5098212fc4278c1b11ae396cab7956116720a747ee897102e213d246bcbcb160a28045d38aed19ca518c1e0879103ce442c50148558f3a18f446480150d1e1ac415e80730f1622b49be864710aa28845b78b8d162a4b6426084bf0706339242ac02f0c7a232400a868f0d620af4039878b115a4df4323883310aa2dac5068b0b226a0e0c2008a49069e0d44a6182250e16020c4598af31cb655bcab08b69053a1ea43b148b3968e0e0c50683c717ea0c9483b9465012e12f43be8b6890ab00bc31e88c9002a1a3c35882bd00e61e2c456937d0c8e322c42a84c1097e3a544358e5b11ae28ba435cdcb174e2ba4433c3c7065a0c9483b8861a19e20fa42ac68f226a372c645802f10660af4588838308020d3c07980f50fa22be472d956f2ac22e0414e8fdd0f52137428485850fe7159442547d1805e0f1c94d900b1cc24a74841479d8c7a232400a868f0d620af4039878b115a4df4323961f0bae58945b58a0d14a62cd41c1840114920d3c89a82250e422bcc72d956f16d21c343b195611acd1d8e3738e91221a28b496a472188020e0c83b929b21062004386464794862c9c5908b030bae176426080f505cb273c5e5421980e61ac400a811317460af435a868f16ae2ccc5ae8bb1163e13e4446842d0432220c36d84d705ca12e43238b45155234343c186ef87421bae31b804515090b962ee82e50e21086600a868f057a1ac45ab8b1f09f22ccc33b8647043119de4369561111a20cc14e911f140d191e25c8b4515162824578838d078e34cc192907703d2433c42781f503da2d6c56b877d213513e65998a8b14122c2478a8383069e0d4411280f301ea213c2eb4113802a1ac45d1811300e613e4257888904021ac4347812489f31b7444488330d6e1ad4358904f1f5e0d82237c0152735080641988f52191044e03980150d622e8c34781131202008416d820105ed07deab08e5a822711bc03986dd002a1ac45d188330d1e044c59f8b2b2c3e12bc17b910904264b6458a83832c55044e03986dd111200543588ba30d6e1ad434781130e861d9cb0691ef095e175c56c411380e61b7400a86b1174620cc15e868f022610b416d82d705ee3ecc25781710cfe175c1bf962509f22cd2089c0730dba222400a86b1174620cc15e86b50d1e0084ab081f7166a2c8489a84f9161608dc5118739022612bc5b48c63168e1ddc170919f290513e63588a53141a1b7444486b5070610041a7821305ee1ce408984af16d2318c5a3877709f20b8456c95e505e2406c3d488531a8a18561e4914083ef01ccab086dd111220cc15e868f1916372c2eb9171095e0bdc88494e727a2084c16a8fb30f421e9c0b880610faa22e4327820d110e3ad4a5e80a3063206540e086d50bc22c6c5828ad315da03d40fb91408bc3178474e8b0f15d2299456745e195a25024901446f802a01cc58f85e1095e11ba2f0cb330dba20cc17b910904262c2478a85c987060d3a237c0150d622e8c00a86b1043346fc5ab41139c161342039c6b105fa1ac40898015174601cc15e868f08de30ac41488f9060602bc62888770afe3b842e482190d9d172621d8dcb22e2175c44c852f971e2c5c26086cf0daa371407a866f0f2111be9d194e900e6044c34782bd002a1ac45d18301186e2e946e580e308de4df42eb9171191614bc5c58b83162617066258fdd09ea16763378c010b6514be039811301c611bc61b8ba50d6200545d1846c88df30dc47b84290d6e1ad444684fb26262984169836b179241d4237950321aa11e2236c8a7164e12fc1534301887600545af8b6116ba2ec40c08c371dbd06063fb8b5b0f5636e46b1884d17d255dc14c8241132a0bca089c07323c24e8a039c0730d62044c057818108da096c00a8b5716422cd45b5882911ea3a6c27d8af316160f1c200832d29162af44c380431a66465418095ee834b2b9456481a5162d0f6e3369135281624ac1ed8d1e88db4e8c08986b1002a01cc5d18829057a1a3c47a8e9b057613ec2368a1d153e2cf45c58b2915f62c4c6e5840101e6553227dc88d137911b600a868f00e620a43588ba3022602bc47a8e9b0576060426c884126fa0be427284fb0bae13048b88c8b057a374c89a88a708da2c9227dd01d0fbe15fc81c88be88db) (q (ReplayFast.packedGroup 6 0x1a3c105834b1cf6008c0098e9b21d200c4615808e806318148d4838d078e41b419683251b96175c05e84c1107e03dc201894325360d8a011c05d0d6a1adc04180930416004401b803118ba28c435892cb002a25fc34788410c0e2764156808f186e109c01195250f060e9431b95ea855b1ad435b8093002a1ad435b897f04160d2c73d888d002226340138c5d14621ac4965868f114e276c15690e91cb60c5c46f8374855b18142eb84c10e9a0e341e393d310cd082e45680150d6a1adc4bf86b125961814008898d19e6009c34791d90416004c74d90e906fa35ec6e585d701e603d426084bf055a023c61b89630e8e3f749bb9276855b476474d90e906fa339421d82708417005435a86b712fe1ac496586050022263467980270d1e372c2eb820b011e30dc50d896321d235ec089420b8d6e1ad4008801512fe263467986b125961a3c30285d7098212fc0138e951cf5044e07984c1097e03d45e7874d0c0a3f7427a88030e1d020e02e86b70d6a0044518803705ee25b2039c02b107d017603986b100ba072c12d82ad0696044c358801501062e8c15e868f041619b444e85b30bae372c8b8937d0da22c9c86784c10336046c41f420b8d1e01cc00a86b1174601740e5808302260ab44198c5108760af45cc8aa7171e28945358b2d0bae372c26084bf01c63314124820b15fe2b946bd839120960bac33590c1291e0efcab542eb944a3e144fd42ad80e61ac402e81cb04b6044c03986b1002a020c02e81cb08762e8c41982bd0d1e0ab447c8303015e21dc2bf85d71b9645c4367866d0a5d0ab621d82bd023e19b444e8a43164e2c0c2d985d71b96371436884c101ea4c8208fcb99154e2e3c5128a6b165a2c5c3a68ebd09b2175c6e58c4b097e306c07980f50a5e213c495858b023e0c7c2ce81a58bae12fc3a68c4b1b9613d41fb411f962e28945538aff06fa35ec1a78d1f077a07c4140408380ba01cc0e586b104b601cc36e80150d622e8c419868f010631248844083822601cc36e805d1e2e222400a81cb08761ac45d18833057a1adc35a868f1916175c6e59171095e0bdcb0694e727a2084c16a87430f421e9c3d4864f1d6a047c44e8dcb01c62e6458b8ae51b8a03d456481a501062bfa0d2d1711af6412c8a090730daa38943c8411f99162cac596951d1606561c5688f890d9e03d493e811f2281044e039805d002a072c9cd40838196537202ec08304321ac4041825b002a1a3c35882bd00e62e8c089808303be02bc100834b08de223421692ed055a210409282eb005e130425f8dcb01c64c4c02e87470eaa22741a58b87034a321ca0c405d802a4df4645842d111a082c89a889d01c61e2c1ed8aa9062e321c5728375170e0e5c1098fdd0d82410c02e43db81c60d2c15e8aff130e505c83b883e855b547470d8a7f1486049426085b31b96502c4304201a736096c10c8841057a0ab49768125005e130425f8c8b26fa0802156ca4314fe2c9c596951d024a130425c8c2d28161b3c4898a2d2be5077e5d182bd120221b4976815d024a00bc12d84c1097e077c10ccb1b113a2d020efcc8b26fa077c100ce9503ef227458b41df99162cac596951d226a30b4a0586cf145a45041ed87c11f1105765ab84f9163d020e03980831b1a0802041c0730d6200540898ba30d6a1a3c10c82ad10f6220444186db09ae2e9403b809526fa020c21681df166a2c6c59d8b390bae372c30384c1097e038c598836f1a2a0ddc569878302ba1bbc576415d9fba2804523946311ae05720efc073002a1ac45d1811304320ab444088830db62e9403b808310da5584216868f26fa025443d82bd0d6a07dc01781df16d628345908b6f16d244d42548af3155234343c183a10c6e2af40228da52aba2d1a254c38d1a6641dc25e41df80e600543588ba30226086415686db174a01dc4408883010610b4436956103ee1a3c9be80950d6a21ec35b8dcb01c60dbc68a837506ee1e0c10991350b8224341d0863703be0114aae859b09523b144b888b902d2033c0ca45c1805e2cac5938b2515a212fc7ee82f100be09320fbc6db1106220443d86b10d1e00542eb8b6b0e22084c1ba80e301fe029c55e865925fa0fe45de87951d8a2bca041c0150d1e1ac49be82bd01062cd45238a01167e2c1459d8b390bae17046e540838c7a232400a868f0d620af4039878b115a4df4323809503ee00bc33b8b6b141a2dbc5858b69226a0e0c2008a4906a23a74a6182250e16020c82f88b3277e1d8c23f87bd17c919de017863d1192005434786b1057a01cc3c588ad26fa191c04a88330d6e322c6e580e3226a19dc72d956110aa130425f8e95283e2c544358377072e4914b138acf01963c12435c9390392101483680eb089a0f1455982f12bea2b3a42ac68f1622481420080cb0162054c327816912e2231c3d183c504fe0f0a33bcdcb005e2e9c33b879d898212fc74a886a8cef2e345888af9080203d43e88e9c83ef18f446480150d1e1ac415e80730f1622b49be86472c3e175cb128b6b141a294c5b48383080229241a88e9d0e1a44d463194c3044a22cc3b18af303ee359a156c07302260ab43a18ba50faa401c84d94f5176e07a44f8807721fe39641e28ba706450ab610c80730d6200540898ba3057a1a3c9be879d069610b433b82ad10aa2cd45238a0116762bb42eb8dcb0982) (ReplayFast.packedGroup 6 0x19745938aeb164a0c84a169070815345dc6dc87ab0f6a078c426824105320bcc484897928c625740ff4089905202bc107408780de008c05c808701160224a74408b80f601fc41986db0faa3cd4a7a91e927a25592044c5d300de021c01180b9087601fc18a874d0112229c04581e90de6081c1048deb15c227c49e8888d217210b41cb82f104a6194c3fa94bb0e9e00e426b8bbd0a2a2d3a045c12300fe008ca0984851eae3aa432e93d10ca5022600a85d3174601bc091917119161d3437082bd14fe238459484d90fee2fa462595af042614bc2ec80e3054e10b44468375063601da043c12300de174c00a8ba3057a008c31e8c8b22e202a441990b9010e2a8c5c68b2b162a0e0c74e85bd07b6175a043c0150ba62e8c0378ba5004602a441990b9054a022c043808922ee29ec53f88530dae0e0c200931c854b18f415e80150ba62e8c0378123004602e45d280a9106642e446488ad0f160e242819171191610ec03d807f054a1a7434c806d125216f45878fdd2b222c1c09f83ff077e0ddc1cb9245159e05160218a80827f005447984a910fe2ef41fc852909ae3f941fd85110c6e04fc0a283428b7b1a642008e9500120e3a2cec48f27150a9631e88c9057a00542e98ba300de048c011883321721e2c8b88c8b017222b42ec85d7226a191c25784bf09823a54587941f1fba0a945e5906517d61ef437285bd10a61214567857f1b8d0a960e4940b01d603c436a865d156615fcaf381e900be0a945674503a2e22a6c5938b8116223f741c1840107023a741a88ac3042603d4079838f0bae0efc2c284b50aca46e44288b4d15be0b8c02183ad04f50efe64583bf17950e26645810d0712140c0438a7714f634e453f45038d321a7421d8ba722e2322c0368bcb1252140c57b859b15d1140e5e5906b1a664724a408b0f2106089474e4389a2e210ec2e98ff10bae1e74323410d88762e9c54d8b2716222be42008e9d1a9241ac086838f0fa2175a054d4e900de00542e98ba302462e948b8843b057a01ec03f80230c7a0c546258389153e2ca45c18fdd2b2202a4281869d1796167444690b92b1a2984216831706da3f7c1ba459d991610eca2f8b130b3710041fb4503863e2a7c8b88c8b057a01ec03f85d9226a06940718b13111a42e42168317206102a62e98ba3174a312c8b88c8b057a12f40544389824600542e98ba300de2e9431e843b062a312c8b882bd0fee2fa48bb859b063e0e2434e806d12c225ac4538b2506421eac9298ebf088a08a21c4c7f722ee306425f8c8b0876176428183888b37174c5d18ba50fee45dc625917119160af4054869d1796229c59291c915d514be34e89131796265ca448ea90d8e542482645099b7e46e43d8914089eb4454ad944ef8dea45048dc44bd953e2e4c5c18afb0d3a47245e5412380de005415e8b5d02462ccc0e58c2b186e2d7c5d8818116c1048e03780230172048c414820f91ea083c91e82d110e257dc219412380de008c05c81230602005458f8833200e426c85c8af103d2493c5844301802a0aea108d5af1d29048e00a806f17622c7c01180b908760c0434c8a8b057a293c34e892f12322d7450485d3174601ec03f8b5b024620cc85c8b0923b63c541c18a4907023a5474e93bb007a360c10984d7168a010c1fd84a905a22a049ec8277075a1f7410844a991de23cc43d887d22710fee5de930e82472d745af8b610fee2ec421d8a4f15162d6c0918db90f563fcc0fa957d20e10c0600a806f057a0fec59981cb18560c021fdc06f002a2d742e98ba3057a008c21d815d217220cc15d43db897e1304792420f905223d4477406f802a174c5d182bd00fe008c4648709111238ac41b8d1923c20b6c16b806f0416083c59c8a83148e280458d8b3f0eb23f741ed84af09a2175c34e869900da2f2c4e488a7102e2cf436e82cf0f423ecc3bb87a902e22b4c42682ed17d50f6e17b8bae841f00542e980231c5601bc68c8ba307b6083a156c5a905590fde7ee83be87b71a6434e807f0ba6222441b82db041610b41ff91e1057a18f403b80950b520e3c58a8b03147e27e453d8b0f17963f741df8377174e491418c80cb17fa0d1477c8b12877f4a0c181438f8d321a741c18c8b22e24a0c85b8925179624ac4a8816105d60d3c14a838106c6347a14ac3c9088e0a541e14363924a24f4028866b0b66428406381e31a650c0e85b906517d60f2422342eb96562c943ac8fdd17d652043de86e6841f01bc2e980231c5610b416d83ff23c2346441b8889002a01fc03b80950416174c5d1820f162a29ec58787590bae12bc17b83fb1625083e41b8c8b0bae3fc425782f70d121d0ca7483830bae12bc6e580f5226a45c438482bd05d60d3c3e888a717063f742778b4f0a12083c2c28565205d0bae1c78b28855b1b743d081139f6622dcac5406f8ba6008c715842d05ae0b6c1ff91e11a3220dc4448709002a2e8c15e807f11922a2c5278b1f16c22ccc584838304162d6c3ac806f02261a7434c892f00da0d3c4b489c924a608ac75f88a7102d082e36c91aa8227175c25782f71df901be3d487ab20fa2d7a02ec2f100dd008e35b86b500ba008ca1140838c0a1d3471485b120b228b42d98dcb0bae371486786d101ea13040ba879102264e047f5402380ba1ad435b8083012600444c68cf3004e1ac4965801512fe)))) (q (q (ReplayFast.packedGroup 6 0x2ef429483f90cee186c44585a5004602e4323864f160a522c56986b5174e0d4407189450bce17ea327c64f174e1ad4043464f9116169432786b10c622acc8af9091159e2ba435acfe52b6e56fc4f846b18bf6146c0718101007240ec55946779116005426986710c7604044a2464f91161694524835101c625142fd84d30bce18c456e9185076e2b3453895b70166369a323c88b0b4a2cec588838306a2038c4a285fb09a6179c3188adf22be2b0a303c02300fe022408881cb106642e415680b901162e9423689cd07fe0b6c16885c11cc6222c2d2801516362c0c30d838300ee044c441859b27b22ef429483f90c0e25142fb80e3014e50d408086550c7619cc21e88bb13e2080c1a3460796062c6c59385a5017212bc2698711043e2b442f385fb0a36038c080803920762ad22f3c63109fe09ec13b83b3040627c4adb45c19116169400a80b916ba2ccc5848b5b0706522c56b835101c625142fd84d30c6213dc27f827b04ee0ecc26ac1e9040627c4af3446da7a2008c044811100de20cc00a82ad0172022c5d28ba316ae2dbc59081cb166a42e45858b6916d60e0c200834f00ee107c109948b15b211b416884d510f623a42cd93d90b3a2d1c2c68c63092a13b46da870b007207a41e9459d87f22ef41fd8dc10a21166e3ca913689ab0b5c419811311b23ecc33f843288db20cc254964b0a5227c4aca4113906623cc47482d702264ed220fc07f09ad0ab60118089022220cc4448e2b11d20b5c1568076877b2cc46318b3882772bbc6318af682472c7c5928c631639022668c8088822301fc03d80230246044421690b914c238bc03b4111a9d2048c01183bd048623dc05c888b0b4a01fc0888b2917162cf4a2f8b130802522c570834f06a2084c07189450bf63504269863109fe2b144ad9091089a2bec1718277040e1352088c123077a044409cc74d05f10446011824311ee04444538b271636107c5814111848623dc44583ff11e6229c3fa80b91116169403d807f164e2c0c60c8905095e2b444a285f70bce044409c813b2b95107e1c18c1906a212bc4db43bd8246222c2d2807b00fe008c00a8e2b106e478421682db2cd235044a285fb27aa12bc266863b077a53a415d82012c410ef636c9319110e4ccca4f94e0854b1d649534201914e04920efcb311a522ce2092cb1d1a522c92091c2fd00df174c091801500de2e8c011863d017208049cd81df1052255c85c92ed024a22746168485113244ac59441258ba60af45538a2514d62cb458b8b41070610041c08e9d06a20514941822501e6213c0928699125624941b189511a3e026e04d829483bf005401185d3174601bc091939b040202e497682a5106642e42c3887f1e6a077c9fb86db057a1d348b8866d185a16cc44e84850166312c53f8b030e062a1c37f814500ce1ea403688b513160f141de837706fa4e9457543bd916a0f1458182bd11920a0458d841f08523024a458ab515a2076417f8e86850307a421d8921040e1e6a0efc6db10661b842e98ba3057a2e645538a2514d62cb458b874d028a077c5a0811f08521a645e583bd07120a04ad78bd90a5d0e261c2837d070e2b9457f903315910a0634c8b1714d6289455386db057a0f6c2ea80ed0e2235c4564821315ca592c819806715fe0a040b8838887b729a43858352877b07a43818701090a1ea475486c71aa241321c4c3bd079e0d3c112908283bf174c5d18b99165a2c5c3a68a6b144a2a9c36d82bd08760e041c1840103be52748eb8ac906a24a0c11290330baa1c8457f42a580de4e8a100c1230046174c00a806f17460af4464863d054a0e24420882912ae42e49d1878b04024bb41ed83e187c21d1ca3043e1a8c258f46168497092a19b42d991710d3a1a64645889d0f8a29fc58195ad12260e0c05d89a5054e57521edcaa7144a29ac5968b87162e2d0434c869d0e8e1efc1084389854a048c01180b90ba600540378ba3057a18f45d28c8b25da4e8c3c588332172161c43e854f155a0d84336943f24fa518433691710f86312c1c493f7079b1f0c39f947b053e22741f04389879a1f14a058a7f1aa90d862e98ba3174a45c49768c8b17322a9c5968b8713c22c5cac88fdd028a312c4898bcb134a0d8408f82a714d212bc25f85150a2218dc0218ae5070a1d2a1b0cc8b0706166a152c01500de4e6a107cc8b24fa347c15192a2834b2fc41028066828b1a74906412380de174c0118717274638ac16d807b00fe1b741678ce106c1021e1c18bb280df008c0378089010e02e40918c37011604fe5d78b1a824701bc0118089010e048c59f8b2b03965102091c0150ba62e8c0378123004602245d29171191602e404382bd00f601fc31e820f0f1620cc0e590b916762c6c5418b39160a56447ee8c4b16620a9418f813f07fe522c56981a50d3a244c4d282a706a20ddc0a29244854f1a742ea80f30e2216745e741a5a2e2322c0d2866f01050a965828a8319162bb45d391c917964d2c6a3420f8046083c1528b3d171610a447b8e4511da23bc58992190fea24141d48ae0854b45c464582bd00460be462587f718fa30645f491772b5e02a42978b390bb23914236420fa2e2322c15e8023041e2a7c5948b83167a2e2c57d91c91c8a312c5e58b1301ea1054659420fa2e2139421488f711da23bc43e87f5179210cc8bb88a70f52) (ReplayFast.packedGroup 6 0x2e8c44482ad0ab620d4479917307fe42dc045858702660a0c1618aeb15de2b3480092a105e21ebc3fe844d03920efa161c2830b0e42dc0ff82f12016406c226928b19160f540e484592bc61ebc3fe8d5483ff229c5684133963e2bc48058ad6811708d498c403f811201bc011803f07320e341cb8133085e022c57d82c315c1022e1bb80151a32022c0ff8317058635bc56e96311b7207a41a08d631a523f9445d88b9090a2b5429285910ab10b0e96482c318b907fe7ea90e915ee07fc6948aee82670ddc44488f3106a54940998317259e0dbc0818aae82673f541688ab081172d6c5788ad71b7207a4099403f802a02240118d1911122e8c037803f173e065c21788f30fea022c77e84ef114e2e0c22d8afb259e0c5c570915f158a1426081905689df0a0c444842f11e61fd40cb8403114e28745c1845b15f64b3c570902f1d7e1ef48a081cf24fa1eca22dca65282e2b8456282d1846a4c0a141c02f0056176c529408b963e27f45218a7f16522c943ac87ab0f6a356c189884d0b0a4b3c8328d7b15d500fe00a8ba30112008c68c88890e12156c41a88f307fe42dc0458efd05060c5c16182d10402229c5708a1d17060bc480d915f25063f7422683c507922b144918d1f03920e8448c892b068207a412990872b6600fa161d6312592504403c93e11f790a0e5d190b70ab6229c50e8a6317062bec379928303ea41dc94d93832bbd07fe11a930082670c5c964823528a24e9c1cf8c0d02663b6c139408b974642dc58f89fd14862c845948b2527e20c847ee9283011634a4247910d00a61a744cf84c50bad02260118d1929d2008c0378d1911123d2404482ad05062e9c0ff8bb485070b0c1418bae87631ec4176884c82ab055483942cf92562f9c079824485070b0c89e801517460224011806f1a3222247a482ad06020b0c8f98e9d04260ec43fa82cf03fe3a740cb8282859f065c1478e9d05074a0c453828285870b0c58d42ad8db2222400880812c1e1fd43b782ac858701bc01188891e9239ec0cb8b0316522c8452189fd002a0c045d18089059e4a0c1a78213058607fc568876704360ec43fa85088763222410542c3869e4a0c0cb8a7f148627f4575828f25362b4410d82170586389484142cf832e2ca452189fd0db222241ff840911e61fd416181ff15a21d9c6df91b92bc61ea43d8876f0dfe450424284f283ff1b643b895d3237607fc64a42c3832e290c4fe8aeb28c60a3c2778ad0851f1b643b895d3192a059c64988b126bd07fe0b38c928113008c68c94e9002a008c4448f491a322e8c037808905762e7c0cb81ff14c62a7c5b68b29167a2c4c5c1945f08021d647ee834f18464a0c109826d059e2d3c14180430eee0eb41884283967a10045318a1d15c240bc80d821b0c2909b62008f291c4a0efa0ffc4e503fe0e0c28741ff80de008c4448f49173e065c044831f0c7a09b43fa828f0eb21eac6dc8d631ab645dc100884d1d7e161414c82e9125e244c4af89a503fe116c0f2878e84db00545d1806f004622247a48b9f11e60a3c1ff819704025434045cdb9221a1d643d591cb0f6a42dc94182c317d61ff47128bca8113005401188891e9201bc5d38c83057609b43fa8089173e065c141808b16522cf41e395350eee142a045c4e520d2022c94d83b08a1704fc5d38c8320d2022c94d83b116522c4c61186f32bbe0d3c02181e905c645ba1d8c3b10eb20a3a1d8c201051e0b0e3d58d5b24222132045c1250eb208040458b2908022c4a100c02f005629a4529412590122c3a045c7ab1ab61cec42682c32281022615d85e7011602240cb820108020494594426d802a0aec444806f004623cc1ff8431032e080430387f1110259cc14183b105a22e9c2f082130e721d047b685010a1627548c2826d1651181e444877723362204b0a420197460aec15285e704022bbc9ad849515ed179e0ef8b3c84032e9c88290b704022db4594916717062d3caef84b51fba0ba41df45878eca1d9c56a4507a506530227bd10d0dcd1356065807881130044044446d892235521eec2d10a0e2e12168c76723190b3e8bb8cd5092a318cad984b526c90ab636c808f13b258b4009858d0ee246e46b74113854a2e143af8b50811757744f3408993b2258c4ed8f47002501be00a82cf05ae022c089883300de0224011825b139a535473182ad05a24bb216bc61b163d0b3e0458113106601bc044825b139a53540118089011620cc089806f04b6273473182ad25da0b3c168c89d1066273473182ad01720b4416d83ff111616944ab90b900fe2c5c5c38b41293a1d1c1c1835101c625142fd84d309fe13dc13b8d2f24f50b3e01188332172255c4e683ff08de398c156801525da02e4445884113fa290c53f8b2d2a3a2c6c5818b2507061d1c3e187c5115e0b3c3d483dd1ba21b9a167c2d10b4a01fc9ec887300ee43bc2bf8a050dae0404b2c42ad8dba0b3c42f93b48227008c0458833011201bc2c3888b04b5044636c8e1e81174e8c044c07f004602240888833039642e415680b901162e9423685a5111627341ff82db05a2044c5c68b3f162a2e14a45838315c60d4407189450bf6134c27f84f70c6209dc26a939e8227181c011807f011204440e5883321720ab405c808b174a11b44e683ff05b60b442e082d71cc6222c2d2801500ee044c441859b27b2)) (q (ReplayFast.packedGroup 6 0x2ccc1c191db1d3a084c3a0873909a213f4280877702921cb41ef833101aa2ff44b88e850539050e01880230396411400a8ba300de53ac47988ef10f621f443f8143004d09b61c18459191609141a78211044e1c2c2de85d684bf50243cd42458802102417240af99162a6c59d8b27171a2c443788b8107064a0c7ee826d015e123c2d8848319c612ec83240af86a203cc48780af12a2058414a41818a3a2e8c5048a8b16662d7458f8b09070610041a793bb06a2089c079815d109e1a6472e8483090a40140b1cb5b0b3a12245a24143832e02e45d1823d00ea4cdc04a816b0cba19fc45d8fb319ae278c5d48c9d028649842d880b301620d1c07180fd14d2091421e89ff06a211fc1a990f7179e1bc20a1cb3316ba2c7c584840123b64eec07e827504ee050c0df402784e2476473d897f0022024c047801319e6009c4c683830e9a4a0c1c08e9d06a211640a2822701e608441b1826c827f3014346403180624e8a057c9231a3e242c16780f3234d02a61928327079e49e2041d46317ee16c45f3895329224a1c2c68fea807f4a0c7ee87c5122224f41a88c0901e6031a018c031007e30aca74403f85fa00540378ba3007e008c0188e45186e23dc420825f174a02bc2ad80b908760c54a6b80a916be287454f8b13170656440a28b4f027e0ffca458ae102c621f443f8bc908661ea432e89f112b2020c93082b7097a02cca7c41639c8a2c4c54f8a1d186e23dc00a8ca511d216743fa95af0e1e2f3c672809506ee0df468d8afb110a3b8a09fc55b11da23bc43e87f50aea346cad7870f012a2f3a054d4d710821fdc5f4813f19161114aee8b0f12b202a209fcb09101a0602057d2cb23b2024c4bf801129ae11144ed4031815e01bc0118031027e058a134c88d167e3bb460e826882c722345c98eed183a10bc00889da827f00fc05780310046223409f8c1d29d104fe011806f111a04fc776842f1f0504fe44681ff2491037e4468b611dda3074217897e806300c417e40a1a516355a018c13f002a2e8c01f80af062a0d2c011806f0172138c2ad83010402223406f8a9f165200c418b81630672028447983ff055a09bc1618ae12c16444c80d42c39daa0e7c17d42ad86ee0e5c9198ae1206601e410380cb265d09be401874d05f2359c298858b2b063f9481f4163815e008c01f806f09c62234ac6807881d7010c18840899fba322c34e906d281602246e5820f04de03c49298be680632a7c5d18c8b0e9a080457d86f3071a0f1c018946320ee07a40759413090a555433586c920cd03ae42093d30979037e2ad8c8b0e9a080401180b91082223445687f718322fa416184af0426229ca8580eb063e037c76a80a108b623cc568831307fe0e5c9a287af0a0d037e420888d002a2c94190958d0f56358c6ad81e9062612142bf93a728a231bc28883f3026a037a075c8a715d6156c3a68be904261fdcad782c322ee322c100888d071a229ca31945302c60ffc075828f0f5e0ab2075c8410d3a502c0448dcb04de038c075831306e20e9c55a4163914e1d345f482130fee322c2ad863d09ca0dd4071816289cb1a746e580e32a410bee103845b1851028676a8317002a0bec4f8867f0cfa22ec1049359068e028471344e39082223441c88f3085e2e7a22dc2071e6e4e9a19cced50cba27c445b85e91d510bee2ba93e285f30efc0e48e130111058e3a694d7058656bc8bb9463051e1ebca4a8d1f1296058a137c6c713d104e610383ad068102be01f88ad002a2e8c0378023027209bc5af8a1d14c62a7c5b68b3d16262e4ca2f8b8b1d3602bc57d946308b22ca419c8e9d251e2e0c113928884df543409c803f002a2e8c287802301720bec03782f908b6322c141814504de3a6c4538a7f15d60ce4272906926ee2c9219cccdf11ea0ce443d88811dda58e4474445b974e0e0c74d8b3e82c7518c0b142fb802a0bea09cc03f002a2e8c09c8b5f143a298c54f8b6d167a2c4ca2f8b8b0e9a051422c8b29080208441c0834f1d2a3ca4941826d00120d8a22cc4c109c50b461138409069d04e601f801517465434168813904020be428784458fee45dc62595af17d231f46458145044e306c5e58dcb12ba14bc3d58db923921112168c84114122a2c5278b5d163e2ccc5848bb10fee0844035869909f10b0e17787b110990ab6832949519c62fda147d17719162134425928720c900fe0378023111200fc47b88ed197610ac5cf403f8046346401f94e883ff10bc9f441eda5160c0a099c3170a1100fe01f813e81131a746e5819b0da900fe044803f03da04cc1cc838d1faa055455841ed81121b6472c80231a3201bc6ef93e100ea0ab2099c03f0112008c68c8015174604cc5af8a1d14c62a7c5b68b2915f61bcca31941720ee2b140aa8ae12016412c0f6840321064504712902e82ab222429a823501164c0c6134133802a2e8c01f86d90112008c68c888900de0b0c03e8197085e0a3c47987f502660b440aa8acd0ece0bc49508ce315de16c43b7902082ab42dc1418197069607fc3b382f1219646e41d8844d2516322c36586cd03a205546e58bf721a10b466e9828303fe1d9c8dc83b105a231c4835840322810b466df87a905e21b644fe8d7b2bc645043b782c70e0207a412641339412293c58f8af115ae04cc1e382f1209646e42018fad089e4504365915a8587) (q (ReplayFast.packedGroup 6 0x9c1c683c72bbe07a41d3832508920b8c13a827d016607041b380430c6a4baa075c031002620c4011852b095202be36e808f9a4a499a013cb3315e2424455d4013802600c4011904516de01bc013806b16d61d34965842f111a23cc3fa870f04264bec51c402780262c8401880231616009c61b86db166a0e0c74e8213011e02e4ab7909b15e6024e0f4924e811f2224415820a804f004c5908b0b00de4b2c0cb801516ae00c4011904516de294c5478a0d17462da401380b916d6024c1ff842b23a6493459a84d707063a740478b4728ca1674579827111ba396a049c01316d2008c018806f25962c2c00a8ba3208a2dbc0138b6b01722c840cb8b5714a62a3c50681cb166a0e0c2008e9d215a135c0478b4728ca167457984a91cb62354049888127ad024ea4285a91471023e3ac8c63092a1c2c27983d8804f41145b787591642294c506888929d620ac36e83ff08562cd41c18e9d04261d0439c84d10eee0b8456c91fb05e2086ca4283c901423a1442987a90539004e018802300de009c0098e4500d61b6cab780b9213607a40758156810f2c7c5998d3315e1004e0188027010e1fd4011806f00d63914822801517462e9405782011916004c1ff81ff11ba10bc8bb8e5b1cf6024c04789631baa11647ee838d20ee518c086d0652bbd004e0188023208a01bc013806b015e021c05c814309ae0434446834b00de008c00a8c5d002228c44b1931306ea594400995911a360fec52e4143804601bc0358093021b03ac4408fa881d7396403a40af802a2e8c0188023208a01bc013806b174a021c3fa80b91c8a22344bf8b5d166610bc3878cfb04261c3425794f706ea0db4071810306ee18dc55d958f1509021e011806f00d602e44469045002a23cc0ff842f09ae0044049808704a200444bf965113a20fecac889d8810f346c44087a714b23a02035c88d29d620ac36e842f0101009e0188023208a00545d1806f010e1fd441580b900d630dc36d87d521363de437f8cd7090a135c24f87a5004e065c05785b10cba508460140af96122d745d88de5030101ae01881cb0062008c822808710562e9403780151746050c10080b90fea1e2c464863d00d62c1453d8b11162a2c0c8ec8b0f08b21d243878197160e084c38684af015e100c4ac938105820874567810d06ee03ac922410dabbe1ef47ee95af08b2322c1fb928319c652549df90a924c102be011801517462c3c7ee8197162a29ec6458201179624ac107810d072e02ba086c015159e167403a920917d902be1788ebf089e1ef40e78bea80d7322c456814502ba01ac5418b3f16762ce422c8de52b5e1c3c1138c1b1fba218a035c8ad191605740a2838308023a7485b928304da2e345c08fdd021a01ac1108163015d04365c685030219058e645828f0a461ef4807415d828a29fc5938b1b08b256bc1228e888287005441587f514122a2c5278b1f16122d7438684c10422072c5994087806201bc011814302ba058c05c84d7010e094636d9522810f008c05c8031039601bc21891d304e2065c1ff9045002a2e8c5d2820104c22c1453d8b11162a2c0c58784592b223f74583859d07f6021c5678039077e0bc410e825084c300540188023208a02e40e5806f0862474c13883ff04c22cfc59d8b392b222cc4a45859d15a5098631e88c9002a2e8c0188023039641145d2806f0862474c69082ad1916080405c82710a3a065c1ff88ad0f160e0c94190b704c20d3c136826f04c50ab644093ff1bea02cc14ac65d24c109be0119045171a322c0378431032e18f446c80af1cb60884086426380de10c40cb8b8d191618f405782211cd20432130cba517462c9c5958b2508b256447ee9065163a16741fd8ad10072087c1284163806201bc36e81630faa548c37b913082c700c436e888902ba008c0a181cb00de10c48e982710a5206bc69083ff208a00545d18163160a2c545818b0f1fba098439b84af0bae1a641318a2f174d098e53d89f9147e065c94190652bbe28bc5744261802a2e8c0ae8031004641140a183ff039601bc2188d21035e474c138852902c62c545878b03160a065c13084d1052a1ddc04342618062072c03784310dba0ffc17b826100620bdc58186dd1112008c0e5904528d209bc5744261911206bc00a877704c2098c31a872d289a28bc32e89fe852b4a0c7ee8a7b13f228fc25784d10bae176c3bb8699159e0fdc832915f1286113407b86c9012e16ca0b1c6dd1112065c0e5816316720ab41a7829519d10ab65d392452a763f94a4288851d0a57d214aca831402291c1a783511812084c0798ab70e8212bc26884fd0a02175c3bb81490d322b4c059821704363c042da41638dba22241c18f4507061b744448023208a18f43a181631d3a0d4410980f30e8212bc26885d70eee0e3c788821b1e52113457186cb10a1058e1c181970c7a058c67b82f684df52142d4803482c70e0c5928fdd16561d0c85b82832506322c25784d10bae176c63187770d3203b40798ad120ca0e3c175821b122e32d20aec0230062050c0e5806f0862474c138851d032e0ffc8228015174628245458b33163e2c241c1826f0172135c5ae8e9d06a24eec113822501e6057442786991836120c24294f302c509c69d68e850cb509be21881af1a421b7413787d523221bdca91426f8dba222400a8b09163e) (ReplayFast.packedGroup 6 0x1b3c4a88567124902a60918b2a811f2c7c5848b3316c22d6c0428b4515e234e41528589251a13aa041c2970e19020603780130046222c2d280312cd235044a2816b006d00c60089566804f55c42d8401380621e2c00a8ba300de008c31e8013004e20c40548c4f11d20204213890128a6216c041811f1102363c05787a904b6023c44e951d12422c6a047cb63154e28945358b41171e2cb45c3808f15fd047e2958831002a2f8c5ea865b1a2e05a471c8eba815f14ac418807d0f4e449c8118cd70b5251d40a1408f8e8e0e341e38162810714ac36e8c251a4a3e5491b87388103004c12d8031004e20c403780a9189e14ac04086db011d020600a8ba30062004c0138023010210ec041806f106202a462788e908ba118447c80af25da047c44e809a823f0054a0e40af804602e403788310152313c1ff852b0ab61e2c00a863d16c62e3c58b948b15ca02bc5c386db1a4a1e9c66b923704e902be58b8b8f173205143a68b2d14d628945538fdd021a047c4898bcb134a0a9c5348357097e1c2c0ae40a98a5621ec7644083804600c4013852b106202bca7540819062372462788ef10f621f48938900804f0054009803100de008c0138081111a01ac041842701d623cc3fa825b17464e6c05c92ed015219b444e8ba31cf647fc0598167156a182c5758c87073a327a0b3c3a50206075c0a58eaf1e0a18d2054cb2d15122e643a6818102ce02a20c0d14f0e1e2b941098d0681532bfc6bd874d032e29ac5128aa70db61b840c0866b29ee3a8c56494d10726030c1968dff090a02a41e781e91df641ca0c0caff0e9a56bc5358a250dc23aa45fb908b1fd6163425c8c8e82cf321c1ce8133193d020e011806f00620604040c01304b600540378ba30062004c040802703ee500c00a8ba30062004c013808103ee008c03786db03d64e6c976889d0cda03ac36d81eb017210ec00a8a4314fe2c0c73d8b2b032e3aa424291ff0166020c3fa8ef711e621fc37f8f350fae522c0b381d515a206fc99c80e319662baa041c66d0e9a3aa42428a4313fa1b846f295af01062bac38182072b4107de011806f0db607ac05c801527364bb421d86e1162e2a2476580eb03fe21fc1c48201173211643a68b17144a2a9cad781f719c908069768b1707b6038c0768ac903ae53640df41ff804602e49768b9908b21d3458b8a25154e1b6c37088f30fea56bc0fb8ce506fa0e2457f8885290907de5cc874d2b5e116458b8b2d14d6289455384131cae14bc08f41eb911253ac41587ee810300c4013801500262e8c011863d04b64e6c0f580b925da07dc5a08b2d162e0e0c04041f7913a4bb436d951d16362c0c1c18c2d090a1bfc89587030f522cac3a6828083d700c400980270db601bc0118889105623a4480876d0fa5009e0098031002a01bc0118027111a01ac0f5842701d623cc3fa825b25da4e6c21d80b9013622745d28a89170e33044f0870f095e084c68394f71d461baa0f5c02300de00c40138181911a004c01f842f284500fe479929711d9009e00a801300621e2c037863d004e00fc0c0842b0a090606009825b004e00540098023006218f4037878b007e03ac976846f0876026c44e80151746004c5d292ed013611646458201004602e4018878b0c7a2a9c5cc8b17170e05147ee810d023e244c5e589a5054e29a425f815d0fea23cc43e8aad0a9e0d820aecde527550436401936881372cb4a8e809b24c103ae47c860c81372c943a3943f165605ec1e6403f9746096c9768219273600fc040838303ed020664581f7050611640a284011d3a42dc9418351044e08945e580f3129a026c849403f93fa290c53f8b2d2a3a2c0c73d8b25032e1d1c2d98ea9092e1f1422c8081007e10245e5892b17d6083c89a925d07c10206a3d87c6804f00540098031174601bc011888929d620ac36e808111d20ffc21589012736096c01387390432084c044831f007e17240fb403f93fa29fc596951d16062c941c1803f0b6502265d391d7069e4c42013c7730eea134411c82f6802700c400980270db61f546c74027804601bc018801302ae20c40e5852b095237248228015174603ac05c8ba5004e02245908b6f166a2bcca328b6a81130804011806f02ae20c40e5852b095237242ad9045115a1e2c464863d191605740448a8304d22cec59c8aed1fba31148e49463021a22045f18bd5012a19747548df322ca123c34e9494821b14ac418855b1a4a363c4f887a92712256448e8153179603c493840899916008c0378157106214ac25483ff0396156c822878b0c7a04340448aa3170a2bf48e0838d02c7518c1238d32811341142ad8831039614ac25483ff02ae043464580b91b9201f431e816314ee2bdcac88aef01120ddc1cc8fd51562010c18893e106ce4a6432d40899fba322c418852b09520ffc2ad928301121ea43de8d8f11022f8c5ea80950cba3aa4a05848f292902267ee895920e20be41df848f01121c3a0b1c38d28c60f1c69990772bbe4a6c85b832505d202f48418bcb03ca25340b083c2821b322c54d8b8d1702580c57c8fdd250641dc086415d991629fc5958b2503d62baa0abc831039614ac2548dc9111a23a4a29807d02ae22042cd8bd50cb61e8c45d93d519ae0d1a0abc52b106201f469287a71cb227c466b8143a9b64e22013cb33163e0ffc57883df010e)))))) (q (q (q (q (ReplayFast.packedGroup 6 0x2e7439f8b9a81fb03f40eb8f0484230e4c197420f8db21dbc37f420b840e4cbc7fd42018c123aa473586cf090a17ba0ffd17d2c9907de6588857118d07b6115896712d6241c03686990976175a0f5c87f110651720eac8db11ba06fa0e5c6db0fae1c141048dfb0a92019a0c1c5c30306441c4b88ec4835f19e434a8b22833b1b6479d41818f524e5a0b5c61b16bd059e0a28b7282af06740cd835082a74664570414383fa2f7a09fd329159504ee36c8771075a3ffc43f960c824700e4276411f80264f6a085cb65151a2e22075c2b3057211e206fc2090e0102e64448e0c811f20cc85c406ba9d610b403540898ee246ea043cad307362ada041cd531d62212a040c6d9266500fe1be90a528c63f7422c81451aa900c60eb8868804720a427d4015a5a60d92009c023002600c439489cd002a00fc2d28159023e4e8a00ac0230062004c394803f0b4a0054040808319322f5436d8be302d204fa040c023002600c43948e63010223e44e6803f0b4a0054041852b17aa345c6ee8eba810700fc9d1406f852e1c4201fc03100261694011803f0e52398c037852b0db644e2037c023002600c4041807d111601bc0438bbb25e21494ae840878046004c018803f010630dc04480b90e52398c2d293550c06222c60e855b00de005425784c90ae217ac085865328a6576c32e88b718d648743ab8707074207a404395ab29ae1c3438882c918b243dc0478c1904d22cac510921515c5023e3798b28811301f444585a5099e2efc2928bba810700fc61b80310026008c040c7291b92273201fc0310026222c0118c1d0b4a01bc00a803f106214ac54c8c9917aa313c0e58f8102a619744f888b707fe474c0ab84af0992133c14987a32a922e9413f80a90102048c471813b15f9020606f8b3316b602145a283df0dae13ac2c4823f251900fe01880131116008c03e85a500de00fc04080830ae24bc403c4083ab1a346a040c03f0062004c4458023183a01f4037872904863a3c4e6403f8062004c03784cf007e4bc4979403f8026008c44580312c6223dc7a440318026222c2d2806f004600c404080830112023c217810f007e53dc1b78375074608ea047c023002601bc2d2888b0062023c0f540af890a16da047c013004601bc2d2888b0062020404180150112023c0b3842b01d627343fa80af08de1b6c257933302d6050c9a38f6a82d7547476c41678102023c36d8089004601bc00985a5111600c4041803f07fe06e40da89450caa134c999865d030211bc6de8fc31be633620b1c6291991023e00980810b4a020c011806f111600c4044808f085603ac4e687f5174a2454257932b2acd050e9fb8b988217222c00a863b0ce102be44585a5020a060485d408f81120204011806f002616944458031010600fc0dc8945095e4bb404787f510364a52047c0150106004c2d2802300de222c0188081007e06d432a865b0a521a340b88089037225142698181248a17ec301846f25da136432e84af0fb221040578b25011e1d1c0b340af8026222c01185a500de00c40408083007e06e4044894509a6060400a81b50caa36f432d85290d1a06440da81b927fe0ffc2d29485113a3f0a047c0051b7a290c53f8b1b164a2cb46ed90d91d4e1f142b382c92b590226040802300de004c2d2888b0062020c00a94eb10561b7403583ff085606e40d781b50fb2429c2fd865b0caa18ec294868d0322521404494e104264a42041c081004601bc00985a5111600c404780b9010606e46fa89450bf627c426984f1150e008c03780130b4a222c0188083085e023c0408df513e208f4057842b0372251426981810bf6180c32e81b50c7a23242e98197208a02e41ff84af052613fc085948518264ffa085d245000a2e941d9939f25fe05ac1888801100643dc12f94d7122626ec35686cf108e02848a0906b15d902be009888b004616940378031010606e42fd8603085610bc040808f128a134c0c09245002a00148228ba5095e37d432e83ff032e2a2c5278b1f16122d745998b6116b602bc2e08abb1e52200486c82e303da2f2a041c02300de004c040808f017216944458031002a273447681cb0286020c36d909b2ade3de437f8ee90302127ca7b8c032ace578433f810b2c21020e00989cd0fea008c04081cb011e411403785a5111600c400a8ba502c6043c4a284af015e020c26c818129ee07541b783750772084c11f871307162e02041c02300de004c040808f139a1fd48228ba50b4a222c0188163021e25142578015015e020c5c68cb71701058e01180130b4a222c037803102c607ae995803318fd058e0478081004641145d28013139a1fd40e5806f0b4a222c01884af02c606040b581d58b4a52143cc8bed2acd0606082928482d7059c38686f125fd059e3868b2682c7023c26941438f2644da057c70d16b9023e011806f0026020482285a5111600c40cb85d3002a18f4a75882b0dba12c403583ff085606e40d78df5128a17ec32e89f10cfe19f445b84af099a180c1498fb3094a3ba4a4291912ace18ec13f8ba7012a028c08c94e1047e023c0548123015e050c0aecb511bda2e120a1d0b719060a4c152813b078e41ac1e181610b622544845891082470ef459f40afa16e02bc5338b1516a22e147f185831c2902be85b82a5027644141e3906b2bbe0f0c174884702c2) (ReplayFast.packedGroup 6 0x153473f8066806f029c02183af029a032c01b425f848e029c952826d047a010c1d780a7029a0364059810104be004c02a8ba304de0c1403385910a3612142da8ece84df09b40538043075e053402a80cb006a09ea136c10100861ddc26585190b22019c131c203060a524a12fc23d014e36dc0e08043075e053406c80b302db2e8c0b68261026e2d5c5ac85d51cd5091e11e80a71b6e070402183af029a0364059868f048e3f2c2bb856d0eee0154289848504be1ae45d18261826e1b447918b6284bf31b47674247814e010c1d7814d019600dc0538db703ae04d411e8043075e029c0a680cb01b214dc01a8a27188e36ec12380552169091e8b58a84847b029c02183af029a06e60658a1a826b1afc00986c4822f080cab14101875e035407fc1d91e7d029eaf6943502020c5c08b813501fe015405380e3075e010c79f93c5038205b60dc8ee716c5045e05380d920a2173499c855310150406053810117de036482881d70b9a202c08b855306324ce2080c13501fe015405380e3075e010c0808e73022e07040988319174627740b681b9974606e48a98b70837329a472084af16fa3c8c6168edd0dad015600980548203029c1d7810082db2d5c7208b58826f09b42d940ff814e0ebc07f810183ae50d479f40ff826a029c07183af008650d479f825f04d207640808c5d09923f2c2bc856b0066146c18c80ff13ba558c11e81e9040609ec033830b08e2117c24e88ef174609c2080c0a704be082c09a83af00860bfc13d8231048e04042f885f32acd04d605383af00861ddc1198d8b18ba132ca1a825e814f362c02183af03721ddc119816d026a082c09b86310c66317426580a724ae09841a482550e7a220c99c4261a4ae1ddc1198c5d09960914675811706322774255847d0a2a164c47e40a783721ddc02180a704a108ce11982ff04f5094626585910a29029e09a81b9048a05b41d78043026e18c431985550aa600cc18c80fd01fe02ac05389dd06860fe43bb8603078a094413d8233087211ec47e88251f890946071830b0cb209ba122c245289505b60dc87770c6218cc09a860301c60ebc009816d0692524c1e283eb24ae0c2c1378245893e39920b6c1b90eee0ebc021863303d2081c13083c507d6495c0b682ff04aa09420b6c0130eee09ec119816d085606ec96894eb048905b60098c5d2562132c2c8816d0a2a15544398245848a4daa130c1b90eee32a409a83af008604dc318826104a20954239842b051d094697c8250837306e41d781350c6618c409b804305020a5c47b83490026098c23982671eee0a965b18b7116fa0a7632f86910401098e009829711ee1a141a4820311be2374214842b084e118462e935104c6065428684fd00ce15f429393a2852f11dc2158427051f38cc08b42818372004c02183af026a09a409b86310c66180c07183c507d60a04137830b11f2279453988f1085601c2140c0130efe09be1228b711c822df2122cf23287d06e61d781350c6218cc07181b906920fac1224269850e1df48b542459f26015a0dcc3af01c6180c09a86330c620a0414781e9040e09bc138925713ba4f1418c8117037259f4133824504d10a3e441932f13ba07a41038270850304dc09a83af00860c2c3bf9493040e098c92b83e904de165401986df01fa38e487a887284df00cc10381e90c6218cc09a860301c60ebc021831901fe2774138877f0b2a09141374271a46a3b3c2ec80571da64decafd8b9084df081c28a848507f215542a98033063202ac4ee826f061621cc13d82dd047909be91a8ecf26e23aa463a826d9e46197c5be42698406081c09a81370c660ebc021925700ce098c18583fb04d212ac28a4269826e18c431983af0b3201f42b6826926a2045c0ca83190156277432d868484d30c5c99c426384c209ec23983670479098603f807b05fe09ec038847284bf0ebc0218f3f0a32145c0ec854d04b7495c9928066848b57b41d78043048a09ecacc8247883e08f2122c4af01c64cc41d789dd246a29a4767938708ce2fba105c3af00864e94105827b08ce051c79f8631048a091cacc8894848f010c1d793a5041609ec233814705fe21fc43d933908a611a479f82451b163174318887d2906045c1238fa323f109161d793a50086082c13d8467028e0bfc43f89dd11120914128cd8b18b9091626582430d11082e1d7887f068a4e9499c89dd0086095410581471e7e0da412d888904661cc439a824501fa10e4518847b0b2223f428a85551f89082e1d7887f068a09549d283e907ce4ce44ee887b1ffe010c0eb845508d6097c0a691bd0c62082c128807f04620b7444a80130d7e23ba128d23710f608f4518888d0b22098428a857904a109861fc85551bf64dc2105c3af10fe277444495170415097e021813704be08cc39a8a310b22146212fc369047a01fc16e8f212bd617d426b425b875e4e941f3923707d221fc4ee887b0086051c1b4823d05ba09465eb93a2848f0ebc07e93a507ce21fc4ee887b1ffe010c18582ff08ce00445f781471e7e16442f685150b3a15546fd93a2848b0ebc0218033006a3c14233827a848720b49b8420b94260ebc3bb820b1712010c18c80fd13ba4ce45ce824304664b842c884cb0a3214543198631090a4dba121cb9d0eee4d0413d8b9b05c60bfc3dc8759109a4b843fa909c8433)) (q (ReplayFast.packedGroup 6 0xfe41ed86d91ffd0fe621a8e830fd90fde3ed88f727b50f6e4418319107501de03c82fb0aaa155c03b8074860f2dd45bc8db916f501de06985a30b9d01d603a807685f70ea47e0925704a101e618c887f110a220ca42807780f201dc00842f98f261cda100c5d10b9e167c31c4127824e1f3ca174127824e0f8458c8775103248844388b4305c60e0c1008b9d07ee2d0a100c8190eea049c438830710de48841f086dd0e121e843cf85450ad2019c85390e5040248dc1ed429180ca48da093c775285e049c1ed821307c22c6447d8b4307063a7459741278dba50bc3e788190f3e23ec1f08775024e15a443982e305220bec17c8b0085f7018c43f8fe52b6e51d40c8826527490be65a18b2f04da577a148d42f0f9e20643ba86dd0f3e049c2b48873060e223c3d080670a4e134491b82f8824f223c8728b7307c22c64a1788fb16860e0c3e786dd10321e843ba870904020bec5658043024e0c1c154826d19ee0a42093d0e516e61f3c3cf80671e3a151c2a28fcf024d0bee1c08b2e84032dcc58c806104022b2c07682fb118e38f44f88b651f9e372a17dc3f304da586a100c06116e62c645a18383047e2aac5378a2900860fe45808d490402231c1e28b2f04c635b47108e6105f508065b9865d1c7a27c45b28b7f1f9e08021fcc0631fca510a1fbcb191f922cba1f3c07b05190f8644882350eea0f6a1efc4cd29ce2f421edc6dd23450f6645188a916e6004c5b343cd852223921dfcebb11e50ef61d081a087733ab4253438f83ea001c012832302f6434a1c5c8a311520e265a18013166d0da60219035020e37a40d88aa486cf1aec35c801086c700ac016836186a628fa1acc60f0da10d5e3be8cc6869b1b6c3ea8345917e1bfc2a98cf0867f10bc0084339966e45a456d4331a9da2d82197cfcb2bd50c860e886270dad0c565a587ab169d0c4e7848b5a85470c9c191817b05464752188c3230dce1ba4193817b05464ae2180c7d50db6449217ec8890ee21b6439e42fb81e607b2008c011138e50ac970801311522a5217cc775067d0bae213836a85cb1f7c6ce42e185b21c1216ec5210c810b3e6a295b92b76113a161cf3d0e790ae643f887b07523ffa156c553068e51d42e28686854f02cc06c9578854b45f42e5429780262c3459b8b7b16f2206c628428f9526004c55542818d361a4458c8013161909c64ad8b3c84df15cc070426da11e3e84a7242699efe2d9a131cfa1069d06ae18c816513d9062e0c581ab03b909865958b25147a2c9a12fcae915662c1488d8b0284ab227c4508b7884a3529403342478b96091634084a684871eec934423d896612dc5e642198cca5672105c47f098505b6373884d24a60a6412092d4827f18a409f90e4826f395446383eb11fd012628080488203435491240fd8df216d2070c1bb0269029e2da8b6481371b6465f8535084a308201bc06719263b4201ac3af0086029c13680350eee08cc0708067006e0c2c9a0809b1462075c0a380cb0201026e2ca8251104615544394037806e18cc04d826d01c2019c053803500860ebc3bb8233026e0c6406580fd0022091478284cb04a20fec2aa816d04f648dc10587a32745082e02180350eee0ebc1198137019603f4008809b106a090a0b6c467068504de04d8035075e010c3bb823300f2538a070c0350eee098a02bc1b900ad00d601a809b83720ebc02bd5fd13b900d601b86310c66180c05383af00ae02cc78281c1006a0c6409b80e1061629cc04d834281c3015c05983af014e00dc30186330c62010c1348f05038204dc07081e9174a05b45c38b63054a004c374937f0b5e1b420b6cf770277004c7c94035814e0ebc02b80b31e0a070401b86330c62180c01a813780aa3ddc5b18b7116fa197c67c4035814e0ebc02b80b31e0a075c021826901c207a401a827b06160bfc5d28a2713a201e48f386e68137015c05980e104aa07a410580a7075e3c140eb826d04b6010c13480370c6618c421d845508d6321411e807f05ba04d479088ef1d9e48d4976809b114608645c440e1814e0ebc782834908ce524a02bc0a7075e010c09d81c1028e032c02b82070efa00d413c4057814e010c1d7813b0382051c06580370c6618c4301813702023b3c91a83590b66038433686c9170e2e747248057069a3d6a09bc0370c66180c009816d026e2d8a0b6c137283904ee01b86310c66180c09d84af02da004c76792350b66175c336937e827709b4130813b09aa09b4130813b00fe00dc31886330c06029c1d7804304d23c14123825f041608f4642831708aa0d0a136c0a7075e03540ec8f0484c3029c1d7804304c21df48b58317084a41747ff4261814e010c1d781d7028e01ec01b86310c66180c123825f292608f419e84252cf9097e12382e3061605b45d280131d9e48d41ac85b5090a16cc28a80e10cda15fc7248850847b0ebc02185ba827700dc31886330c060ebc021813b01960044134825b05fe08f4123c05502d908f6008813504f6298416a823d0b2a21cc2aa8514847b05b41fd93a324e61e8a09dc0370c6218cc301813b02db098409b8fd68277004c4f94101875e0c2c01a8a72806f029c1d78043029a04046db80b301b2032c0e0823d048e097caa98037027605b402a826c827700dc12f80a71b6e075c02183af029a03643bb813b150909b691385172bd6) (q (ReplayFast.packedGroup 6 0xc8c626846903d21274251804704fa5022305c7a90a5e358459246079fa2545c33c85a1165623249ed85f50b9e16e42e58485163a18bc3b2858d16421a6c22c84ed0bb2070401c80e3028e18143d4852f2751181646388bf08ca23fa2fac6790b42035ca3389712b3d17ce33c86030c52591c8a48ab50a52035c4b88f668107389404145f18ace0b14495403d8b2600f22f7c079068d17b64508b2e88eb109c1d1847482871ef40a145eba98a18022f4c0131eed026e3b8809b1ccd179e1d3863106d10c9e05e8326887b1b9c37281f5087917864518b0285f31f5c17c45db8c5a394a270d0590935059601981650161136e26d84e10b6111b6310846c8bab535ca4a403f8c1200fa0b6c05102d917163a291c88b870c6c7e341838cf2060a131c34b04c517061a587328b7b187c8b644598c4a3342169c60508b10b3616982cc8b771874ad445a98e8a3112285c5a10a15117e18b845e821b1d1408645a78b3e38221dec3170779034e4158df080eb034c03a416582ca01d2066c0cd00e902b605680748147028c03a40a5814a01d2055c0ab00e9025604a80748b470e54901459d899218c42fc459b802612222cac8a9157d164e3118d3a8b231a5c32f93e686370c6c03a458989420ae47be45878572221a2bec07f00f604d4047456b80862f1a2b4c0f51b9515665b5875115b1155e7bd80748a9f1ffc6fe454d9122447c03a408da3de0232194c32900e905a60b480748a8b36c4580453791461c6a297c7d502750236008882d01190ace2ab847708ea063415980668a13174c348850926f514961f580711181106620c8f2911a5148e30785d71d520d64367905903a615744a98999098914760098e788a2f21ec441921c89df004c277451181b24f12287c17702fe0d62286cb51171a174c6eb8b7b00264dec61d450b81ae19ec2e5450980262dea283c0d91f21003600695a68a0b230c3418f308a0706f4b09450181b247d227fc1cf0da913f64418c3900e90a061408b0a867b063c15a833d07e9095612a8b97114a2dfa236c2e708da418227dc8072a1113e69148aca89df2dec272c8a51725138e5998df3156d13564188833002110a62148b64898302cc14344bd8dba008405c81bd0a7604d2081c0110206109475744bba0922af2254cb37080e2c8a058c0b100e9097e12f8b18821323ac0de88e8806704240194489a45e2ca44548b7888fb23b4215801083431de4ade405b959a0e4c557837d1faa3f4c1bb81a115a2085447c842700b62b6401187331af9016e44684270ba622745728e4500b611f20d0cacd07262abc7ea8fd306ee068400984bc8343122425481a106523b5a254cadb097621fc56882150952226c57244a9891223dc72288eb0af604d40eb84a889772b6c244889b15ca12ec25ec21515a112ee47b888d1c8a3a8c255c45d11d512a623d847709120ac46e18fed15ce22344754489884e3fb45734483912208ea23ecc511042209c0708eae88e3100c20283c925850dfe36e8e10855b1f5436d89eb06fe0ab2161c2c30e6d11be54c886d1a5a0042233caf31fb21a6c0098b0088c3035486f445f81aa0e841a142ad855a231a0e5c0130d0d003e3ea8e5518a6003c0c981ca819f033c03a40df8fd6037a22ec57b0269116e1f093da88ab0e9c97a44539e1e15d43d04451903a207c008432b856e0672108c62301861ef42da80c3072600943718211065605fc8f144458e8a20048ae884a887b241c2468bea879b1dfc1e644398f4215d43d24437905a3d2a21ac7a10f4e152c296443385e21d74126443180fa01fc21b44298cbe2dfa1fdcbd30bfd05b63a28c450f7a05b21fccb4317360fde2c6832081a3034403a41dba722076a18cc42b0852004217cc7010dfe082425180668573168c03a42b78b4e01d2133c011047254ca12dc2b7041906e61fc8b7483571b742a58e4705f104ee009813b213d064604286ce827b22a458f4131905a20bc0084071835604c403887db0fba01e4935413187d60ea418588fb191a31e40c68bdc80e306ac01a83eb00ee01c447b813126920ae2098c1ab0197032c03a4071875206ac0dc83eb00ee04f40388317046a4b2496793c5274e04c453e826708f904f61f5801308a2155c3438191269210d2038c1ab07d60ea418c8771086a328c2ab825b00ce0c1423e8475027a075ca2d8071294106e644181b913b90c660d58319056e081c1fb87ec86330fac1d4834901aa328c2ab8067060a09f409e847c83570fac1d481ab063206ac1f583a907f64d24651855704b6063463c8bfb08690fee0d580772582328a18cc31913ba0d0406782b700ce0fde2ab8ca2857335cc9ee810a835701dc1d482b90eee18ec0d5888f00ea0c642d389dd110e1c64a6f41ab83564b2496793c5013f027c65541ab91ee01dc0d58fcf07ed06ae0d583fb083f16a403a43fb823e1b741edc079110d06ae47b82b90eee011c3b888b711f60fac03b83a90f5221f443f8725274a0d04a508f4103d206aa15cc8b711f623dc1f5807707521ea41ed887d10fe224444793a505720d047a081e9056e06ae1fd86590caa152c8e18f990ae63e9c03380110356281a1fdcfcf0c222f7c5b48b5b1582477458743f98eb22dea1edc3eb07520f6c1fc83430632281a1fcc3db12e2033c50343f79fa231a21edc3f711f623dc1f580770752) (ReplayFast.packedGroup 6 0x2b2c0e686d1038606a47e78679023d06a631681a8838709d4a1783eb02b62b2c0608b648353190c1a083a9008a144c28d84cd0f05067e0f48aab14de07ec4328ae7063e2d540b884850eb22aac5378b65033e18f40d4859f0c5a45442e68e3d0d0202cc18281c31596465c0e682190726315c34b812f172201044ac8ccc838717cc02184af1a8506a631e804f155629bc5b98fcf1cd641641ac83f90932070c4ac902a833f2dfc33c93e513624544319868f16e62b2c0e68358801b2e6c2c68b5502e2013c2428a2914de197436386650cde2dfc5b2811f22a22c045b981f520b20254006417982e201345cd87590dca12145ef843b155629bc429884b058a067c32e81790cca19bc36a8b7f16ca1a3c9f2811f1602283c0fd862f05e62dcc4bb869d0be1047e1f58f33023d067e3ac884b10a60b140268bdf03d210ec5558a6f0dae1b3c0e681c31aa62b2c036897d05e6466458083eb02b70eac153834880bf2e6c3ac8bdf03d21b9413a843b155628a4537805f00a214c429f848d0a72417c51686d710a6354c0cf82c50f2224bc036897d05e646640f7839b04822c044859395163203941a9405f97361d64372848517be07a4a1788ad04ea10ec5558a2914de017c0fd81f503fa2b9c14c8d1f12462fac2bf858d0b0a266448c8b550082071c5b2848f02a221742d9865f0d8e1b342a58b730986056c5c88777099a14540218acb072604ba0adc96512b23064388892b126608a40ad934b01de06a22a5c5d70bb203c426289592109071e2c68b5514522aac4918993090a1d642d6849908fe152c05981c7159617cc319830527ca38f45bf85c71cd645f22f9c3af0086524c139877704261c445c841c78726071a2a5d20f16fe39ac5b9917d0c5a17320e3c58d16aa28a4537812b025e038c0e386cb228241644ac8b7318ae2e4202fcb9b17be07a4a17827516020fac02f80752679017ea178b0104ea0fac5cd8bdf03d2017c0fc8ae7075210a603c834080bf1d643728b65091e343c370810b16022f7c5558a29124624641f58b650be607a43ac843b155628a42d9933d00be2b9c14c8041006a4e9c3668acb19962c6202fc3eb16ca17cc2d9865d118e1b845558a6f047e017c2148acb1fde25c42444429885219745b281e902320e6c7a0872916e6169432c854b272a2c640728d808e53039c6e586c9025117ce0f48aab14de02cc1a483a907562b9c96d8aca8b731dbc02a427584ea50ba26fc2b90d1a137a13acb2f04ea3f9a2a6c7a9041d0fe62629017093109d6af88b2f168623fc5cd8b0128364fcc1e385f316ca0c9424480b30a0a3d4c7568b8907f23f9c33c920f026e16e424287a904ea3a442a68b9087f32cbc5a18b0117364fcc47f941b0be62d9469984891ea62e240fa81fd078e0c945558a2914de2d5431283f90b4245f48a18b7f2232433c8ab902517c90fe65aa88ff1602506c9f985f316ca2cbc5a18b9b09123d4c5c485051d5a1e2c1e38325016641dc5558a6f0e521cb42e7920f0cba0fe47148acb0c5e3f3a396c58d0c4a1d6424285bf09ce22fc3d48e9129963654174856525891ca625385cc8be72cbc5a183c70b5a34cc19281e9017a17cc5c4905b0e4b1f541a689eb117e1df463545f396862cbc8358d330c362e6c5558a6f0eb221742d8865d0be501760fd8767072212b449389231306246402e83e28e432244a3f952706dd1c6e4518b228e3303342e64717856a063c0334713958e2cfc58a838116dd114e22987a48df31b6c84d87d505b21bfc787849f00fe335c2ba4395890a27aa096c1d1072a04b237bc2ab0f4515d63d087a50aea14b22acc5592abd189e1ca803b0ed20744313858d025e41841fb80b31af11bce441807514e11bc659e8b4f07ee2b1207ec0fd0dd1057632f815c8ddf2e045c187f717091bae9328b068dbf1fe45c843f987f22d52362c8190f411afe3708fbb0e8e049c5c846b78eee337214cc84b10a60a64162890887131a4434d83888d6b1ddc65f46b18d621a3671e83f10d191ac615c86b11926036c1f985cf0dfa17ba358c0750572173c25195b68d1b38f410480750bdd165603a83468b0318a43488e4102360d62256c7bd17bd0ece34986610b021b3a13ac3b3174e16540098d3304da097c10a826303d2577c10982e3276e12b402a82748b2b0f1c5d38c831a660c941b194570b2a2c345598b15017e18a47a8907703a2100c2278d4d22821b5436b86930cc241922cacba7078e0c949478d3902361652342c803273114061d685008cef0e848e746719122220c8f5464f874e193a336c2b72bda4d5a327c107063617fa211c423084a0042323c31725b918d643d8ffc8c3b200442193df1aed186653e836c8c2b2baca038b0286330c641b388ec8c231cdc2578e6a897b12c425e454d8dba1532306c6a12b2d182e3ad858d0c321a6c35485d72b261b5426e8807039224ac121460780ea0a1a080c50502023952302cb1d1bae2c82244c11f091117a62f494768be7381c45f41838ca23f6a02ccfd12a2e19e42d088a3165627f453f88c927b6225c2f9860700b2483c9f280b328ce14a45de818319ea1a3c09b87a90a5e25c43058b2502e2063c4e987590dce14145758c33064a23fc0fe843b07c628b47c541378cf23d9a02cc67916564f6c242860b026e231c45f80590c0a2bac61983c511fe)))) (q (q (ReplayFast.packedGroup 6 0x428230fc0292281185e014828f1fc5184e014828f21b5182601489068c0f00a448545ff80522f9a2a5c029051e2f2a292c029051e24ba28dc28f005224aa288c029051e244a260c029051e2492036c029051e01b21fdc28f12210fa6147892680a70a3c0294389851e248a1c3c28f17d50d8e1478d1e86c30a3c3d6430d851e2f3a185c38916690c2643a92e306190a0e6738b90801b00345c4408d8eee1b74046424b8752152a0ffd0091659015e02b81ff0259052e0eb8105029507fe09d80578756015a0f7c21b044e2b7a096c7350e7d04ae1f58f3321fe3fba03bc7a917bd017e7e8805e80df22a4597402f95b21d9c5b7402b80562c0c4548b0c8057004c2f08b18805300a43cc8a6a805300bc523812d00de297c014802b217a01dc53388fb0cc61db46268879118a0c2471e407780de297c014812d005642f40958a4a805700a43ea8a63005e291c01588f7113e29ba016c7651b2900ae014802f148e1fa4626812d0fd638f44614029805e291c0968029005628dc1cd8391070a28cc51d8511147d00ae0378a5f005628cc016807714760df451f864f050501de096802f148e01bc52f83eb00ee1494650851b14dd00ae0178a4700de297c1c38393147e28ec1f587408053296c0158a3b00520d8a016c06f14be183c0f74029825a01bc52f80290c52183c3128a3314a645f48448a4a805300b401481ff146e1d848bc41ff805e291c096806f14be31cc533812b149607fc141402b805200ac1858a330c524b5c0178a47005a00ac125430b805e291c096802d00560364125d3c506c107be52986250c46292a017c02f147e0e0c1b1402f825a0fec8be8a5300de297c01786250c52292c8448a32805f092c51b8397061604b41fd917d14a6092c51b839700de297c0168029005e0fa484486d914961dac0f784c087f70fec8b841ef83d237640f78a67090a1db438144c1805a00a43b5824e87f7092c51b839700de297c09686030c26185c5258a330c420fa6096802d0052296c3b0917b049e28ec0f4850684970fa4125959914650fa60378a5f063617fc1bb83a706170c2c519424b87320c2a0ffc4cd0eee0e8ca6283fa825b04b453788a3148504b62608a37025a28fc1c281fe825b00b42608a370052181c529862b14760fa4527806f14be092c525861b0c3e296c3b0824f03d20c5c304801314ae16cc059812d0ee6299c44d8dd90cda29aa096c06f14be0c5c014802b1972298c0e18899146629ac096866d9742291a30fc4cd11121b64880876f106a1cf4969960c8497181c52984c1146e18ac51d83e9149e18240378a5f005a00a430f876b049e07a40958a670b6237b4242824b14b50fa61f48397084e291a315c4c1146e181c529806f14be0c7c1c885c106c51306527801314ae197c2608a3b0c0e294c0378a5f1be628cc3278a3f06fa0d8a095c765025513060378a5f0c0e294c2608d5d147e188c51983870eee32e4531830b148e149444c8a6a8a4b23dc2924623899a18c433644c1949e1824525861f098216c2304c0130cbe295a303c609149d13060378a5f090a12547328a5a86d3008c1b3406f80de29bc0098a571152290a0ffc02d03fd0c2e014802b0c5240ea095c4d90c4a4412037c79b025628fc0378a33070e0da2037c12b147e00b4017836906fa0e0c1c28a3b148e28dc01a830b00dd0da6016812b147e07fe0158352825704ac3a88a4a82571d5c52982b702561d5c52986311782132418d878f146e0e9c80c842306d104ae3ca8a330eae00b401784c114763a9c0958a5b0c0618ac3118a4b149e1df40ff875a82570e4c0168029005600bc7538a5b0e921c540958a6714c6030c3bd86db0f9a293c9a68a4b22561d4c72844c18c0e00b4017874914ce13041cc8a4706161d2a260c02d005200ac0178ea70256130452d4607805a00bc3118a4f0c0e1d2a1f4c39b070a1d8a185c3a90a960ea43bd8207061609f492b83e90fc22fc4383932f093e032c023479b8e92299a3ccc799112e29ba3ccc0130f3117c618d85f08f33226c52b4795946e1e3e3aa94d68ec728cc1de8a3e8eaf1d5c52b802f1cd518262e986088ebb431c1028e3c8c131824141475b8e2a298a3abc02b005e004c537860f1ad51d46016802f23151d2e7538a5a8e9300b4017874d28711d1632f8b568e830c5c1cf92c9286a0d0a39fcb2d11362c8a39acf7711522df2375c6eb168d1cce3a186ff17491cc63bf92208e5b1e9c0d587a080830a04b124017851e005c5d680408e530a3c00b80291aa91be63a68c148b1318b42c446c59e5a234a35fc68d0b9e128c7f285ee8c430ae47ce45f380ea173a2a5c20708510a3e2a5828f115229fa2f8c1072032056c81b8577084516e6103857e81370c6c04d457f862e0fac9c9454b914629fa29fc0c30c422f0a29cd09b2006037c3ea86ff05b21be42a394291c7a56da297c0cb2789146e4508a568a271afc3ac8b9a85f701e417d45038dba488a229d2b30da10fe636d852f0b72331a199d6230a050a9e13f845285331b7436241ef8ed613a20e3c49b202e13120e1c2b72111047e30d8bf7023e16c20d4cfe506660d1a0cfc5850d261b3a0bcc21901ce17520adc8931879047e6bd91e280bf3f9c597400d97361d64370942f04ea2f7c37281e9090a017c0b881790afe16342c28b55001a067c58083eb02b6) (ReplayFast.packedGroup 6 0x20ac36e836107be1ddc3088b0a86c32acc0908acf00262c3430189f9160e18e42588361162a1d942c685e30ee22c3c44d8051162e3c9c582923903a20c8436a86650d1e1a4c34b94eb0eae1a2a2f1c6dd1056222400987370bc6133ca7584351d0201947238a5886c323d42fe42e791522c0a090c627161e048440d823f0db61f343d0861505ce2c449a68b0706c22c2c1408c3a86c3235c09042e791120442090c627161e04843ea85fc8243004c5868627161e2c540908b070ece1b6c11f86030b1a0b9c445862f156600ec83084eb090a12bc37f87070f0e07a4415931b042639da173c23f0502004c5858b0d1cd654b42578889105622d498d41218ece1b6c11f860313f218cc250862d15663efc58582810d4e3904735821901ce1cb485e8705162207a461f84bf06c2093412782e705da048446ac61f0da91cb63ea88c48c4f180c4fc88d5162a17f47938b050c4e18cc3168ab3050240540e8915f0daa11c4581462791aa2c5411f85fd1e4e2c143708013161a2c1c3c4872d1622375c8be8b0b0c4e18bc559472d8026222441586dd1eda185439648d78bfa22be445881b11ea2a6445788ea91ab17f4639922d160a2ba45328b02918b226c58b48b58c2a1e82410c31706fd08e6444882102224c5411c886125a121de319887689bf128c26f44ab911a12ac4ef48b38eda0cca458d53919bd22be00987cf103604240088ca727b1126e3ef88eb203a1dec1844087ab46021a000c0090002126a44cc40b02ae112244bc383064a4a6c6598f510712025c89447419586179c5a646cd81d21d02167c6cd089e05fc16743598d220d621d9c8a9164d014602883b320be1eec2c5866110a61b3c36b82c50d2e0744179888580da25f22f3c2b70bcd13de3a3911109ed21ae57d80c31589134685184d090b7025c1a8449b90b6126a0f0cf6f06cd05ce15b8bfc82bf02640b9815e831306240f04667892e199a40ec51b27091c66143921c8c2b0b5411c45f5a30e11da2bac6cb089d14363ab844e851f02f4062828e806310ac01840f1a0e22564516849901e2263a17dcb3f07062c52095cfb700aa143445b87d512e21f6c2ba82fb025515d606d84a70401143602a83eb1e4e328402f40558c2a0152232cabf16460e4c69f424787da11a4232925a80ab091c02385750a163c9c7db8c7300aa04dc00687a919420fb4234846524b6506a123c2471e4e31cc0a5850d0c2a2d545c88b731ce2375c2428b7f0bea483a286c50d16dd185663980588aeb31cc7c6814b1755142e793805e848f31cc3a181370225052e2cf8fb71e4e18bc40e850b048e052ca0d8e370cba085458e81af1c51142e31788851e4e142c2f68b22848f3edc2cf881d1e4e231c2e583c508ae1194059814b1f56085430a414b8b3e21ac2cf82470a161a0c71e8681019a0ebc2cf814b02de57b42ba80b1051621fc008853b0bf5091e36d80cd048e1c62442c885075e010c06695ed02992216793821490f3035c07f450b8cf2142cb238f330a523132038c3eb00e2231a09bcf270db61f5484d86ff0946313409b857521fe0aa471e487789424d34440871881ff0ebc07f4875874e21c6acc83708a03183c1ec446180860eb4230850090d703342e543d987b22c8213dc279055e09ea434c3a71e7d17a62f48b7c90cf20142a548658fea36b2431c2b70c01218603f807b0269217e29289690451217662690fe90b7014c4cb48578636531490e4855a222028237bc6f71d75213e1f489c10f9520fe3d58b3889eb073c0e484f48ebb1df4341875c8b131df48aa85890ebb324c3ae483b84b60d1a2d3c6b90b4d20a62cf914a904f0c5c33b4825875a4c92411c0750b95207645b951312e114262848b6e902f03641d686330086202c828814c901b01b44be82f4901324ec1c4433f885a0cfa383c70522661c1a170c6db05c11fe619e87048fe31de486347ef98b623043408c4c8fd7128436d835706011f863b284590fa2364a3ecc1bb19d91f4e238844e8fa307243ab40f18a3603c42ff47c78c661742395c49d22a118d6a41888d0c6a23cc1ba839f0e5608ea045c89101150ff615c83fc8f8b2e249a78b908f87200cabf47c1a36e0c8a3dfc31b056a080c1d080cb2b324e9490e47b99bca1cfc38647b79a162d223d9c6811c7a3134813428f8bfe0d8a08fc51b06c500a6014828f023d05e614781788f5b0a3c7f0405d851e017230ec28f00521872342c029051e1a12236c28f005211b2305c28f0052182a21ec28f005210f20b6c28f02d911c60148470842300a4147821084870a3c121479d80520a3ca69438f851e0e3a11ec029051e08f2188c28f06211e6e147802925890b3e01482ce8f330a3c3db479580520a3c8f141ed80520a3c0f642a3851e0a8a3c8c28f0052247a3c7c28f25a90c0e0148302804f0a3c0148026814300a405044dd851e00a426e403f80520a3c01f44f580520a3c27a4073851e01ca2e2c28f0b891dce014828f2b65175614785d48ec700a47f54761851e24223adc28f20851d5e014828f20c90546147802902a11d4e147802912391d46014828f24291d2e014828f1c610f9614783e48e9300a4147885c87a300a41e84741851e00a48da4337851e0cda39fc28f109d1cf614791b28e6b0a3c826471580520a3c841466d851e00a4842462b80521e42310c029051e)) (q (ReplayFast.packedGroup 6 0xc5c44481c511e60ffc1208abf074221c2120c09715ea21040e8915f08922b6c1e2808b274e08e60f48306838b025c57a888914221fd441a8837067e0044967813315b62afc8dc915f08e24052074c1c501d204a20d1c1a3047107968ab84b90e1a1774400879883c70bdc24441db96f61d9c3b2874d03722b6c5a48b770db2311a0dec2df037a15ec00841ad8e362dfa0ccc7cf04a905de5b38b0d1eaa2afa0b0c39d062e108c23981db035a01ec323848306d5046e0bb86d6806b00d43198461102d0326079873e8133494c1a740978876025c2548b7f08022c34446889d16fa100c20283ff1a6607a41c683c7064a046c4208a110912032404c844f1a9a0bc456d816116ea07d40cc868f08b207940f18b48833353ac0cc8b7683cb456c46a41e38a0218a42f38abe83332b6c586888d142223cc04792bf0fea0044387821310be08a422a844512ca11941214161908203241ff80b3213627ac3be848516921164312858d0d1e139c36b88f3066e05f43fa81e481931d0c84d81b88133025c220838d078e0c940ba889d16fa10ec2548b7f08022c344468489114e100c20283ff1a6607a408d8a1101322d240648adb06721bd484d89eb0c3e1dbc250885116ee2d644008750819310ec04b8401161a074455f81c1071a0f1c19280b3074e21a42f38f050c062d9c07180c90bb102665088d930b1a0a8442887f511e61a3c714854306c60fec1f4851b135e27042b286751c2a1f2a04bcd3303d222745be838d078e0c9408d929b0892111c8058adb05d2229c244809716ea1b6c84d87d513d61d0c3b8877d16ee2d2404c82a7078502660ba8199013205844a8894d09821a146304097838205d41e38a1103ea1d6404b918f0786066404c8161129e25444a5860707f6090c24686e4812f1d64059838d142225d44b9896f07d2090c3728497091a124c5ac86071692025c05a8d6d157e2c3431988688237017c5bd811b0d1e078a08dcb7b078e0e3418783cd161a100418488991a660c9474e8d6d2536111c7108241012e046c17a43cd88760be41afc89d16f90c3e21d889d16fa34e417c8b0c82ab214442682a10a7a0e1a064c5d30d1e2c8c1e3838d0a023f3c836869906122dec06483ff0802100c5868613111a23cc3fa830f089e074436486cb157e47b48dc874d03722b6c0aa8b76861f2c8c2008b0d08060e341e3832501660c245bd906d0ba6140421d82f105de110456d81e502e2518c0be846516b21b5c1d3858d1692010c31991f483cb2dec508861f070e1b5c2a1865d0e6a00b44258b5916920ff40dc40c9871a0f1c1928d3324be4a6c223909105d201b44ba80c901320f0c453918e819313044a8851b126e284406481610e2a07941e14309964622745be83c7071a10ec42081e30d1e017c17c8d19161a2ddc200889905a2522c34c929b101a111a0f1cb230612078c44e8b7d1146008c5bf43098ba62c8c1e3838d10822274699832516fa228c83b8b7f00462c342008e9d1ada4a6c22390910482388404b82f581f20bd44bd894683c70f1c18f8b0d08020e0c21d8a1116ce14048368d33064a3a7422381e9219e084c0f182411c420b8c56d81ed079a1eda011c8f5111a008c475881b0911008e47a802308760be41b38b67111a0cfc473856d061e2bd49169095062e2d64903849b0cba2dd470d8abf074222f443783090efe3a64754430f88760cfc1ff88f516460e341e3844705c622c43e788a716f10be64468eed19be0cfa16ec1d1157d099621f84528473069c6e541ab85ba22aa08ac4cd10c503463b786d9198e12243eb87d5022a034428683fc822b1dbc36c8cc709120ae41fc811511122ff441581ab2cea3ec20ffc47704ca11e208ac2f90ede1b6466381150fc61f7c15c8e530c66176c250901f00f2036c4e985cf21aa0d0c1bb83b704723ddc58b8b71159203b458b81ff17390be63b786d909420be418b901e85f3224436c8586822b1dbc36c82b90942373c6638115192638f406885ce822b1dbc36c82b91ca618cc02285db0942373c663855100f2178c5fe82f90a2a23f406d85cf21aa06340c3834301620c3c39c843511220f9c08a430f86be4c541878479076d178e3b784a10572373c36c8cc7202217ca2a8c76f0db2128480f44358ede1b6415c84a1198e0fe428a8689099610d228ac82d110e154439785148a1b19ec76144b18572171c2e5849d01a2019a210c2b910450f7e036842086c31ff42a54121914a2c4a04ac0951626004c4528b0c812b180c0908acf012a18cc317828101cf2c1c0098b0d204a4c4458b8f27160a2c2c4fc8e6b2a5a12bc444882b0dba539c39b87430eea2c54736911909ba19743d493bc812b2acc04a8b0701ce18e2190cd2b1116167c3cf822d26a61802073c013161a039c46b8b150b1a226c58b8f27160a18fc19040e780262c340738b15115e2312073c013161a116444d81d107be2c5a04ac36116222acc0908acf0c0618b4585828101ce004c58689f90db62c3c04a8e6b0d4e30fc10c84bf0bfa3c9c582923903a2386c885865d0a19039e140801316162acc58689f91c8239ac3538c3f0432039c25f88c51e4e2c1491c81d106b2442c32e84b1161e14362f188c71b3a0f142868b148bc71d1c4fc87a90f9e1b9c58a8d4d0ba912c6396835687bf3c9c582436182422b3c0098b0d1112) (q (ReplayFast.packedGroup 6 0x48b40cc42778b9e1afc25186fd2b6d09461c38cc2847b18b415240258e8e0e3401281f524a642948ad86e90a821d6a0bdc23d126e216c063817b123508f64a0851b229a0b241aa421b862e3f9422f8250842f57b4644413991021a3425185f2825f223401183a1290602ac065871881d301e45bf8e4b16f603a455f813915b61d9c0188b3705e20e5c508812f16ce140411e8b0d0802351474e8d6d149247ec945821b042e03cc5bb83c90c3e222436c91b910a6221c6b382b90cba38943108b58847b19dc1d0845f16b20d0c64980b3052a231a097cb7f01d22afc09c8adb00622cdc0978b4906562ddc5248b0d03b70ef419f81070d721672097cb7f1116174c7258b7b0ece00c459b839714221894800858d1a3a1ea43fa88c70cba1a3436b86cf16b207240e7868f0ace23cc35683ff136626ec4da83030a22310c84084911006131c27340e99c962dec0188b37142218a41cc81d106122b6c1038347274e0ab40598b0d16f20e042008b671d3a35b409780e92b72113410980e500720b8c0ed82770ee21df45bb8b49044a08f460c430980622cdc0e886291422457c80a83ff080211c458686d52372223443242538ece094a14bc61b1fba00c459b8a1100460e845bb829716ce36ec1de821307fe0cfc9a78449088e44442ad81c9039e0b1408f429780462ddc446861b1fba00c459b8a111896078c14b83ff06de0db407182131b9621949a74297888e444494183630a363884162934e83c707240d18448837b132400841ad81b24fba0bbca2d093102e64448d1911660c2201ec8eb183e2fe2018c5e900622d9c01e8b77035a017c04bd1e106cd00c60d680b9007a2ddc2e986bd11ee22240de83ff192223ac0108b7b0fea11745bc81e3012e2dd43d5803103722132018cadb007a2ddc01182e3006205da04bc1ad0ba61af401e8b77111223dc0de83ff11d611740cb8c9116f6025c57a8023161a02e421d82a705362d6432e91dd28c60a5a0f1c1ad0ba61af447b803d16ee06f41ff802116f2222447587f519222dec04b8af500462c3405c843b14221d9c1d88ff316ea0a9c14d8b590cba477419c41bd812e2bd401e8b77035a174c35e8023161a0df41a78213037a10ac09a857703c506f60de809715ea00f45bb81ad0ba61af40118b0d1416222447b80b90876284464888eb00422dec3fa8b790ece0ec47f98b75054e0a6c5ac865d0673518c8b241bd807a2ddc0d685d30d7a23dc05c8adb037a008424441bd807a2ddc2e986bd00462c3404b8af50c1e0df41a78213196603d450588890876284421581bd026a4c642bb930116ea1a2417b8b490e861dd45bc8b7b1ac61cec88c8459145a1eb2187c1fb06210a5e714852284ab187c3d686d4835b00f45bb81bb035902e601e8b770d1e06ec05c8254837723dc8f08889197611f205cc68f007a2ddc0dd8fcf11ee02e20ddc68f007a2ddc44781ad11ee383202ac88f0dba08d421b84230636399a01ecf7516fa1c2404b830f16ea1d1c0dd84d9007a2d6402a8b7918e62dec2c68c16807b0c3c5ba81bb092a18943a3809715ea284461881fd007a245c39a85b0807b1d1c61881fb092a00f43a38c3103ea07f468784950c4a13b4274853d09660a3c2da41ef892a18943a3858d1b6a41c40fd81fd0b6213b41088735264506ee1878b750e8e025c57a8f7516fa284419c8b590c360d6c5b38fd116fe23dc0f785c5189600fc58684271c8a223425588eb032e06ec3fa854b0e1e0874109801f15b500fe086803e83df3dd45be809715ea2c8c1878b7506722d641ad8fd116fe23dc5b3922f16f22d24384843b14222dec14b87cf10360df401f8731082607bc1a7435ba45e2de47ba8b7d00be23dc18cc88b15322a4418c4339a45e2de47ba850b16f90c3e7ba8b7d00be23dc14d922f16f21f546298c4d183e154c17042f591ee1f546298c4d183e127c17042a791ee1ecc14dc8f72619090631984b0812f04b40d6809716f2071647b8bfa812f1e2c244402396460d7c0118b37084e23dc010922f16f1008e59180230482071444481e10a022d9c347809715ea0c5c6d94023854e22240e281e10a021a3c508823515b60a6c17a83a1157e0744187802316f60bc48af87d30da90c3e14d82f507422afc0e8831f046a2b6c1098241054e22b444481c503c214045b3868f14220c245bd876705e2168c885844f1a9a143c1f2430991ea324214dc29b05eb2bd4175c09716450a6e11a8241111207140f08b670d1e0c5c1b780e31b962d6415c829b1bbe1bca120c2a7038a1a3c1ff833f11ce237c59180230aee12f404b8b7b0ce22bd41208abf07420bac109823515b6406c3b382f1078a49b412642eb911221c2153c889038a07841bb82a715b608d459182df166e025c1cc8af5157e0c5c43a42df884e23dc17581bb09550a9e1cb839107362cdc57a8abf084e23dc25583171d450716153823515b607147bb839716fa391459b41c5854e08d456d8213164622242f48e451a322cdc5bd80970ece0bc457a8317038a23cc12683ff06b607a46b2901a854f2c8c1538b7b1a320d7a153cb23054e2cdc722835e854f2c8c444809715ea0c5c153839707322b6c43a8abe854f2c8c04b8af5108222240e288f3085a0cfc15386dd01720bdc0ac8739099615c406987a70faa22e466b93a70f110a9e591809715ea) (ReplayFast.packedGroup 6 0x7821e4cbfb025909ee021877704f50f0e32980228783195c011438187020e341cdc38b16350e060098db127e5004e0098de100450de632d802286db229459e435f91462c6a13dc23506361adc13d89891d810d6e083953086ab07441cc86d50b56113a158c0db05610ce636e84d2866b3dcc01a8baa862b0ae403a842128b21732184c1630bce5522183c88b0b3e004c1cf8317298a01d4058836f068606d498b42eb89a21cda158c5cb0b9e18b47fb403d825a206c47a87cf24aa367c15883ed007a3132158c8f524aa0bac3e7881b0026064c1fa82b1055622c4653906e85d71f3c47a881b212a230472a8fe5007b00f42a48eba827704343dc412d827604b216ec815059314444e542a59e0e2da2150c5f508f5025e04b81ba852f0c545a842958026008a0eac1d509a90a160e787d084d351e43ec935683f32b4c1428b3c83732cd49328ab68333197c599417d96d22d5c3a28ded168d05260e48411089104be3ab8379089e56e41ea811e825338f425840e983d227aa072c38d24b103561eb925f064a233c8ad40318ebe35ec7ee8d0f092a36d46f682a10b2607ec39a875b122e1634ae7402380462bd401882eb166d017e88586d106c605f46af40498d9e13fc32883628047017c0728adb00462c341838031166e04a45bd82f1072e232406a8f7716fa2c8c24480e91d3a35b420083091492084c071844d157e2ddc0e088890dba20ac17b8f6d0e7201240a4402381ca2b6c0948b7b00be0c5c0118b751646122418486db025e2afa094c05f1eee2df447a8bfb0911008e0118abf01ca2b6c02f83091645008e0728adb00be008c5bb8755062e00c459b819916b20e5c06a83a11f220d0c0f483c5052e1b9a072c05f01aa06645ac8f7716fa00c459b8a1101ca0c5c446802328a20e7c1438b7703d22dd43a386e9092e2c8c244848f17f623d45bd84ad02520ffc1e0840506de0db407182130e1e079c3a58684825300c459b805f01ca008c5bb819916b2186c06a828716ea3ddc5be945103d20c5c1cf834309122fec47a8b7b0e8e36d45a483c50dce28440948399157e179c5b382d30372112c42486d505921b5a0dcc1c12b323c12094c031166e017c072802316ee06645ac80d5050e2dd418b839f06860f143a3945103d21b9c14b82dd0891039602f819916b2186c7bb8b7d063e00c459b8a11161a0e0c09480e50b6216d432e866b0cde216c0dc83c5066a11242238d9d03a22dec06382ef101106e60cc8b590c362c3409480e50b6219747bb8b7d118e12243d487d50f9e0a545ba412980622cdc2008b2281cb06645ac8031166e2c341c1805f01aa186c7bb8b7d14220d4407180e5078a3f9444c8449088e12249178531038207440e78bfb157e23d41d68f05028e2dec5a4803905de1d5c24a858d0eca13ac42787f281cb01e40cc8b5900be23247bb8b7d161a2c8c0748b75092a2d242448bfb11ea2dec0188b3707060d441a780d514220d1ca4d93ef03d22afc13484ad03a2039465c844916ee0f2c112879481ab017c0fc87a900623ddc5be80b3054a19740cc8b590c362cdc0948b0d0b6a121419c8b75066a230c47a8b7b17be06e41c1866f14222c8c2448e9d1ada10047999253221a03543ca80e5157d0cd67f287db091107e60cc8b590166186c0188b3702522c342da8f7716fa0a9432e848506722dd424a8b490706231c59183c506760cd419e8e9d080207e41098449088e07441718def157d0ce619c88c709120cf44f543398faa122211cc58d0df107e60cc8b5900622cdc0948b0d070602cc152865d0c363ddc5be8adb03f20c1c4618341047223d40f480d516f62afc8af87670b46074478c430780622cdc7bb8b7d078a2c8c24491fb17f623d45bd42399eee2df446383411e66324c646823883f32b6c0cc8b5900622cdc0948b0d070602cc152866f0cba3ddc5be8a1106760edc46388c301aa1ea447a8f3319262dec0dc830716ea0bc4749927f03f2351430f4129862e223409480a5110d04a60598031166e032c55f839903a206645ac861b0252038c4468317054a19747bb8b7d06720e7c1b783ff089212241e280cf1e650ce60598031166e032c55f839903a206645ac861b0252038c01182a50cba3ddc5be8adb0a2e0cec46188f516460c245bd43038742361a164c66f0cd61b1c34e875710a621443de87350d090a960cc8cff16b1066603a805f09122c8c3c58f7716fa48b45bd81990d023f9471e8031166e0a945b3850105922afc184838115b64ff458642c980622cdc0cc865d1eee2df4916940b0d1a06e45bd88c91c7a0a4c3408fe516ea0ae4508882515b60e5c16484850b9a18cc5a484931bf2347480086990c3a1b8c843879a85933ddc5be922d03321a047f2868d03720b245ba42a59eee2df40cc868d245a06e43408fe516ea0a9455f931f090a0b2637481e90bdd0a967bb8b7d245a2dec0cc86811fca38f432e8031166e0fdc1848b4915b618b41018643068d066615c8f7716fa00c459b82a516ce4ca455f839903a201d42e785cb04ee12143168b7503322d248818047118e1d7c02f8489078a1b949e4922d01a6113c5bd8b770f020b8c42282f107a62b6a152c07505723ddc5be85cf090a09dc0cc95b700be122424e8547245a2d240698b7b037239c45bb419996ea1ea40cc829583721b920cccf7716fa))))) (q (q (q (ReplayFast.packedGroup 6 0x4e67f282b90fd2128c09c87f90b9d0ac621e83be84f3129c98f418b81a620ac17540878b3e0ac201ac377006a0c5c19a868103160ae4043807504f1021e0c58087006a0c1c218444b88a241ba218c18b09f20e641cd42fb91522ad213cc2fb256d062e19a868100c600d418b83770a0e0364413932904f20ae42e785472b3202c40c5814704b2112c1b5888d289210c40b78135078512c65a1839715cd09f624e87c684f30cd426f8035062e03641bb8a708463011c3c0827d04f208c476d4335806a0c5c1bb8fe5104e0d0c1a080db00ce080c043427d808e1e0413e4091862e0ae404842fb8686173c24e8fe481cf0fc441240358b460e6c9228bb5264e0cd42d080350d620e0c58c8b0713f20a5491680e7204a0beca2f95dd0961168e1af83830bc11686185838305011676452816c8b27200463041a7834e48c2277c53d0a16128c71e9396896f57a4382438d8d2e152a138c38d24be225a0bbc43b052a09c40bb84ee84e32d345a5829720e105de0bb8b8b17021eac6cb41779f1a2e942c684e709da001425984b70fee1bbc401817704e21bc437490710d2e4aac33294810e51163e0338e3d0b96063c463436786ce18b4a7d81288b0f019403189710dba156a120cc4d0d020fb412045778cea0fec4d742c38db21dbc26682c28adb10f43d24565836a0f02295c1d70a5514a63188043186a14a22adc43d1bf51546337866b07c60fec4c045438cd6422c2db453d8db2397a29cc80710cd143636e882d0a1914ce299879e8a6b22842464533887a019a296c8a108e50df6015837d15d6004c859452b820a14a63188db68a4f21f41e14523a1fe0f0c21e8c4c8a4310f41e145158bfe090a287c7f523bd00de1f780368a1b11943cf44fba2ea1a6c30787650b1a446422c8c9d0d5217640cd87ad09f618aa0bcc69102f10e4618f839100b50cfe36f8b9a836706cc1ba401f846a007a045c8c7067a173a00ac237002900ce444808b046a14d441a8c27067e0c6c019450b8db21dc479c44ff8b3e40a2268c48d09a113d615b8ea4833b0e3c0ce44e98b1e1b3a269cddf051d13462388066899f11b423080108987230445f84711899030633780c0885b06dc0b743bf878652fc0114365a0aa3d5c84c8498860718cc65742918892047e0e781c9023d08ee1d083170b66176405980e31f220dc40a38259047509be4528b8a811f023c137801305220c0a05bc0b700390a463d4836500f62234148407b911a10b4554807b00fe0c5c14a8833056e5314147837505aa1e8c24d80630a9205bc463833b01610d96446842d15523e1c2378901073a0a3a181c08f0606004a189c8a517050c0e3d4806109110a4618b82b71b35043e59f883f167901861b3888d062e0a54237810f0b3e01d4a6280b10c6a18040da833f11ba15c40b78061077d043e237888d062e0a4426a88dd06ca043c1b7839f04750a461b382b7111a23cc19f94c50c0238d426485710c761bdc1df830301962092137c2f90259023e047859a846f0cfc44681e1099e531443141cb96da1eac5b4415986262d82019c03306e9005644681e1235e23cc71580150021023e009831702b208dc047842d298e21820acc7a900d71b7441587a101a600f44468317052a12f40ac888702e6072c19f806b09360a448cf41cb8dba20ac3d080d3111a15cc95f85271d0256dc2ab8061039505664808159198a0d9c13744b98eb21ef452040f78aba13144cd899f1346252407b90bf0c8222942998520896318942c684ff0fc21fec01643698cc212e21b0c7b10f5e073c27a838706c10b2e312876508b20724714865d0b1a13fc14a9025119239ac25a84dd0ee61e6c1658d66818f1314063893f133d05de2c6862508b212c427f81c906d1012640188010e8e1a1428d899102ee41c43de8843009107ce73584bf0c1e200c6d48d3d0b2244d486788430c3e1a1430481f317bd02ee3a38da90c36197c2d8848f0b22130c265899f133202ec288824312b1132e261899b133e18249c0851086d3146c1218d9285f323d41b482f8898f1bfc382877d149912ce2c686252372212c42882e9096612dc25886970a4a2464263828503a2422cae744c78dae4aac25cc6650ead12ce2c6885105d254248dc862509d6139c845928d08b21b5c34b86930cca1ca2258c58d0daa409414243bd91520a52176d2610cba56da16dc84d0a7a21420aacdbb05b60ef2026c2ed02a9012e026804a84ef0ae413b44ad91ee1fba237c88b08dd12ae31e86c2895318f4343449b8c7a14b20b7c63d02dd008e32c802289331954011416982d2008a24ac6450045123633f80228907192c011447d8c9a008a23dc649004511ce33c802288e319f4011446d8d66008a232c52b004511863578022887b14a4011441f883e008a1c7c5a5004505b62d0802282ab1da4236404b809605b2001c003071d009e01383248037006c0aa40f5a39610f2064c0f50191117e21384aa82070e940814455ab4a34c2184c309174502064478080834b1dec0d242778d1a09da147c89310ad006600c828e88970c6c43a416586360592222c76b2325007600e8794886f006c3c74435803a1d8a10dc3a104350ff6319887887f31b6c29c42b3a1aa0aca1f3c77d25010f4e32f8dec85f3391417c4335866a2e8a1e6c6810e55049e01e812681131b6404441e19112) (ReplayFast.packedGroup 6 0x2cbc5a183c7064a02cc07282751082506c11f8b7321ca22a483b83c7145216b445684730b9618cc56581d1212234fc06e890308061a644424087810e228405f80d90c5a00141c084730162172c059805911461f3c8968aea81b3228400283810a0202fc2d688ad08e61224066854518e2016445187cf16422c6c59288c70bb2035407283c501c6037419183250382074469380b306ba2ad2066c8a32a1d02fe15c8005019a043c5808b4327e62cbc5c483c7064a03944548b550c4a28a458085ad115a11cc0dc80d915961a3c0e880bf01b9043e45080cd0372001408792511639043e0028381019a11cc06c810f09121a3c236839b0372228c0bb8ab4837311cc41484ff031f440c1df41778c4a224c23981d108b22cac22887cf118e0c6ca6283c506fe11241aa83ff24761e12087c00508e60df424480590a8a1f3c46383b90f190376368910b0aed036606c8499078618bc883910304010336066806f11420336244847301ba00143e788c71d5a129c2e785c7019a18e206ec2750a5a23fc13a80dd0a0a22fc4b888a1021d037600280dc82730e9c13d410f831e06142e79103004504062ce8b9681b305b48a283c2810f22840b640758872126a01ac16d031e061417585ce800b021c7f283f107e61a0409c800501b209f49948075245a044c01a83170a0e0e840f4810101c6043c8be8b691de6173a087cd0305290406446836f06e210bc10681dd04b2051a01ac075052a00d4073c8a91635024631587ad1e52542201ac0871fca1a04002807526520a548d68035010e3f943408139000a09f403a922d02264ca45d584890f160ef4047c2950d2227f45958b03163a07941654075810e3f94340800526520fc4244810111fe0ce43ed868102da10f41e1802310c206dc22891de800b021c7f28681027200d418f8005062e039c14a922d0122167c1e6808f00ea00546958f8d0226043c0bb84850b9e02cc19e833b0462145c0718eb90a8d06b682c80f68123021c7f2868101ce00140fb849d0be6220404840e7873606b40438fe501ce0f347b984d90a620f1401a81b905f6122408088a111fe2cbc5b98841080641b426f81d11d66207436a41ad810e3f94073849d0d0205b42e783bf087a1222073c087000a07dc0738075091105be2c186930da901d6449859f062e0fcc03a816f110d062e1af8b4281cf021c7f283f1000a0c5c07381f70912224c2cf87e50d0210f41e194c508da133c22593d918bd056e340816d01620ac42e540e780b209d204ac8a116aa2dcc25a86a30bad00160438fe5078a00d40738295245a02541e68f7302b606e46bf818b03a2001422781ad05022c2c70d86a71d660da20dcc44903a20bea04ac39b010e039c9168035078a3f943408139091206e40c58d7f1f1a001414a81d1089e108404a840b08022c741fb84590d260da20fbc0871fca1a0431c84208373044c14a85310372222c210809503ee0e6c7c68005088e112480d82e905de07440e481cf050a4a3455c861f0b2613ac1a78ac3095e084c51541f7a88e2cfa0dccf8d000a0cd40ad901b088e112417781d1050a4a3455c85df157906b6200812483174b64595415b83722c12073c08704da0f1401a80e706be228cb2c844881cf2d0c7508aca816305b40c585ca810f039c04380d90c6601e413b8347035a07a4058922d0572173424283dd052a22a43748b248163021c03c81ad0162036413b83472b62209c080815b08e622dc47f829911423c4a0adc0e7010e18cc21040878162040407380871c7a1a0415c868d116e056c18b93fd06fe01140fb922d00f61e0c2ca82a9047a08e433985bf0a3108e626b8571047108f62cc8bbd047320c43d141f7810e056c15c868308e6197407383070471056e2d08086824b2ad49328b20810f02c44638f3321fe036c1cf815b01623ccc06d88c70f9e1ea487f80350572021c21085cf012a121403c834717fa07a45d286ed15822da40928c0882b710c4058c59b01ce02c406c863300f206b44dc86b103d207dc23982b902b617320fbc0b101ce01e44dc81e901b21ac40d68633101617440b6815b890a228412b40b181ce01d435881f708e638f415c823d0c5a01e427c8893298a056c2fd80b1099206dc255423d84f207de03a80e703ee174c11e425797123eec37441f781ce01d4b0086b1118e07dc369839f0572172c2e784f100f20d1c1a183b704ae1a2444a8d9a85d7008c82a849884f31974239823991422d0c56584df1c35062e0b683bf06ca171a073c03505d619742398e3d0d021a3424487dd085a48b418a80d9104e039c13c87890aae220c43f818b0471155e01a82eb0d1a10b491684891c7a1a0418a827901b2039c41382b908e619745fe8238885b0bac2398339914201ba18ac48905d60ae4341847300ea0c542d183171126155c0b7d4c5016210b40b7860100fa0ce22d1c2eb0b4301d43468e3d00f213e218ac68d0c720c5211ccdf7298639b4aa7410f96622cf459f810f0471151e7d28ab90b1a2b1a27cc34704063da226fc6910d2a2dca175c48921fe0bac99484df057255b226fc48921fe3fdc463439f862e096e1a38343073e096a218c8c702021f3c47f423984722cea19ac713165509f606c827c80f70c5c0b9806180f60182183c317112618b403a94c5016210b42fd42eb918e3ccc7fb80db0401)) (q (ReplayFast.packedGroup 6 0x1d6445082770702044c3ac905f04f6186c11c88d3226a104420780a084731d6482f827b0c361a84233822b81aa233c097c757290d044e34f85852b25007612f823d09121b7447f82750fea007411c83c9070243ac40388050c36044c3de87bb1086183429c8c6504f9044e8e588cb119a201c402861b03062f7c886822a803b08f413a8807100a1fd412f861b09121b7447f8279003a2c3c20688a1070609dc57b82892536497c10981f713de044c5a584af0b1a139c275860d09221ca200ec275100e201430d848911fe1d6400e89f9025e0e045748143119623340c1822b823e334a097c48911fe0b9c13b401d900e201420688a1070609dc00e87bd0f762114226811f013334244fa401d870610343ac8807100a1fd430d87092396026411588cb226a060c2e48bdf0dca0d44109910d003a07dc08f80ef025e2bba13cc23d04ea201c402825f0c36122447f8279161e2da420688a1070605148ba928304ee2a5c94d8af684f309ec13a8807100a186c13c87bd0f76210c306853904fb047c39a86d684f733f450642798eb209d4402861b0e12122447f91cb04f22c2c020828122ea44d4305827b15d2050c11886e513323fa213dc8a104ed09e63ac91cb100e201430d840d07060264465913517be1b941a8910d003a08c4077851a84ef395424684711fca3cc212fc27504b30014a8c422b8706201c402858d0c4a4004306806d12d608ac9204257823e1b52122c31b06fd08f671b827484731d0c65f83dc846344d41b1866b224108b630d8b32843319a491f421795d62c746b48ab4841b0c6c20f837e81272cbc1fc909b01262c02100c0b3014d07de26689f683bb11349548448839715742af916283731b744488777046a0c6c30c41af92e200d403295b6830b152c28d83870486125c748416f881e0ba49e9928b05b60f92094cad72a8610ca078c1cb16dd037603c832a81a30e0c74e40b19e521e6a050c51b0eae090c426408f8092503a045c8a3163901263558568806b25c429940098592204a003c1130dce36d414b4005801200141de8b1a800b0014004801311920e0400380350942034402484890faa1b6c4f58357098e1ccc0f487a10fea13540cb8c711a662c9c5958ad105e2582c8dc824d0b0a087410f83df10a901261728e4b0fbe38f415a87f0806b001400480130702001c2448049006a022c1de86db1f2e31c43ea8295164e2c7425987f50f3e0c84116868f08b207440ee8ab481170a54043c8a90c0a2c9a01ac009077a00141c080090912012400387d50db620ac3d080d311120a544fe8b1d2962005c5908015006a38f4340828b093615c499640498912002401e851c806b001c36c80050012004c1c088c7078a0c8c19281e901661c044148771192e0bc456840178eca02c414a400b8a7a55ea004c18b000e001400487df001612849a688770fe22204045865d0eba506c10a81af1c362ad2005c339002e001c004800500162cbca0d8d330ef607a484d848880170014005847302da001c00487df118e00d475688bf0702339c024846d099e1184451848908a253542cb86db0f420b3414582d510e6163c3bd862f0bca170c568825f04da301a024cead078a05b424c83c3030a08b468286010bf221ec449862f034a09b410a8ea1156900d628080cd114634c200bc0050a89002e0038009223a07a400b800b1a6617b200bc0070012001458088a100171db43ef911d0cc61b64068847302da231c9af82b5006a06142c782991032126496f92370d11002600388ff1ea61222003c087052a04941cd8087052a22a40028087052a004c1c0808f09121e2c01e8ba518ce23242d68b271656050c06c8b1d0252140459080090d2202fc61f8049000e002c0fa938120be453c5ef80170392000c2ea90dd1092028206cc62501b900262d688ad0a022c8406c86911c8202fc6eb8c3f001242fc86780f104860c943d487bb13420f1446383fb0cba06aa06ec4b31006037206cc50116421a447358e41017e375c06c41298b3e0a541e6862d0b4e126c09487dd06ce53ec7378e3481bb163406e85930391023e0438295011e04964548b24811f021c24480050702023c1cd801500260a5409288a910560a545908e6b057212bc5fe82f703d6084ca04843315a1049601e829516562dbc5328e6b15c612bc11a82f6811f122400280870dba00f41c08013052a023c69580a326a6315c089816f1f1a0e6c63880e503ca22a45818b1d156a0374092416fa526091441441258b1a0744adc816f0371023e2448005010e0e0400982b90736140401e829503ca1d6436e882b007a1e2c444829511522c84581808f1cd6049431984af1c2e348c69341e591522caa00ac31b0029032608680c90bb102c634880b083bb222c10b41c9823e1b5c36a8665039106e60dc86d503930e1c1c641b98cca41fa0d3c8a5169d017e0bb81d100be1b543868847059d05de36886cf033e162c08f405f83a2086436a805f0c3e157436640498bae12fc02481a70392334a087c2430f76187492f81cf07ae4ab48f640dd8f76361206ccc3f097e145407840b1852a02fc6818e6b187602c205fc1cf0cca0d62058c295204a116416584b509ba066c1b04087817e021c5978b89016222a40b640b1800a4fcc5808b2f16860f1c19280b3016218b42e588a908e502c600293f31602) (q (ReplayFast.packedGroup 6 0x2104456868f003a1974246847100ce0a4c085870d0ac60cdc28d822b137e269c02781cf0f92343c229410b8ace0b7200ec7cf044e00743fa82130f8903f6012801b0912032c258839901fa2b2c34781330435035618b827716ca2e242898b91165e049c27b80d50216197445d8e0115960e8409783431c7e2dca085cb8914521f3c3c58841115a56dc298843d0eb641c424295c1021503565c48513172213dc5978127063e28a43e7878b108222b434780d50f8a1c3410984af0ac600740c4822b043a088c08f41898d1e1a745b9838f112617aa00ec7cf2b6e0074113843d0aca114206ac68f062e09dc2898b910f161fd4113865d091a11c445d806701aa0b1422681d115960e843df834081ab159c5148239102a1a744e28b73070e04bc86c8aca804b006c24480cb06961e2c4208005115a062420394ab081e0b5c4fe8b1f036a0e04575820d164e1d1c6bd80d5119a060c072934f070e1d6c012819281ab1a6c46880d4836b101c58f82d7080e08a459387470822103c1ff87cf036a23349a7870d042606ccadb801d087a018c40f8451099e06dc0d7d19f0045018eadb843d00ca018c18b81af23be21ec9778860836744d432e95c70455007618b87cf2b6e089c21e801d08a20f0443e81b2845712342389189047106d618b83ff11a2543c9a7889304264bba0c4c01b09121f3c3c5884104b206d411583811146186c4568b2515d627f40c4422b836a096400d8489019608ac1cb839911461f3c5928ad1156a1d1c10d8065087a04cc347812f11a62184287422b915a228c11542398a36186c63d874703060d8a115c31f0c362c944fe874709ee060c115881111a644d440783e5052108ae34788cb2a1e1c341c78893095e17aa0dac489019608346734133887a11c43e78227003a0f04228887d036a04ca114c7cf10321b74410879f08fa11ec113d5b700c6007444081ae83bb1f3c40c86dd07c21e7c10a843d104211ecadb41bf803a12640a4c48d00cd032e00280cb2762228c16b40ef8c362c22065c4890f16006c4208005115a03bc5148b4316ca2e2458c85130706032c5c8826d165e13dc1318a49044a049c08f83c70306009c931875b20e1047e7ee811e824f073c1e58448823f10dc3ad87268197122400d81270196506a077c4890f16006c4208005115a047c0a4826d2a320e6c1c0809911462c0c5928aeb164e00241a78351180e1d1c27b8fdd1af60b44112806d0eb600a446990710ea616bc40780ef0cd9064e4b3827a83131d1c7ee84f71af61d6c838879d22c2498a036c69f0d421304036894712fa07740e886c9229a16ca0a4c005023e0e0400d8489115a546413680990f1621044518b03164a2bac00480311642140c58e411f86be006c13680051082032ca8c831f115a228c5818b2513fa2c9c1c1948b0e8e1724113818309ee05244699135101e047c0c941498d3e1a840a440cb803612243e788190dba14348f887a1087a01e47f295b7091a1254241803505520a2c1b983470022032ca1a8189037d0126335831c80131a6c02488d322c6389479486c50011078ea05916103c5055626888c68223223c08840b78cba123423885b10b66019c14980b6820b133c082860081fb00145b2861b17122d0c00d837709620e641c18acb1632116c10d8b910e8e04bc5b980fd0bae121408584af0efe010c90b412f871e04bc0aa84ce83270f941f4930882df197c30d83d309d103563a380d4829301b408f897d03b904be4498dbb020e084c5e28600803b11c4290401b84ea0d7c47f84890036044c3fa834d0e86001400783810faa22fc32e8c5303260f1436d801d04ea0524451951916560b5c4fe8aeb07ea35ec14982ab056a10e4392883d057e0af430f91ec82271f5445f8c5303261b6c3d0879f0556307c033401b803a122447f8275000a22b45d2801b14022ccc59f8b3920f22cec30d88a104ee0e045768f5b0b52028445188d306220b1c6bd85c503ea07ec4b3897905e608a4428841b0c3d02862d48f5b0c361a7c35088a3062235ec0fa818500520b049c7401b803a2e94244878b04ea001445682390702319c11e82572a32186c0508b8115ee35ec08988d32b262044208816f0b0a152c30f8757003624b2089c61b1af61a7c35088cf2536044c17487c305b6213a089c54b02261cd4097416f8cd6162c8f64113952e1d5ca8483d50ae90286456800504ea12243c5801d04720e045d2823d04ae546430d8c6720be044c2e980a120be186c633869f0d4208ac350869f20be186c4518c6715f24d3c51e804b02de06142a5851104fa267c2c6820b09e5095e5d28c6716c22e145c68afd0c364d3c12b85d301aa44d440888d3004a060c20690a507d21d6c4b5827ba33208a206ac61b0e1a1a7c0c1803101aa42941c3875b133609e6105907084af2d842848b6f10223d7c12b423d84ea007411e87ff19cd095e30d850916de30ec89a8fdd214a094412b401d891223fc00286dd003a003c1a687430ede1dc410a825f0fea2cacaf18b1a84bf1f543d0879f149a50a44f5401d803a0d7c13a4239891223fc1e4401d84ea228c00e8b24825f422c2d8401d803a097c30d823d091223fc13a8759114209dc82f8c65025e02864699593226a10442078585014104be3ac905f0702186c46786a10d3e36c46bd812e8227186c24488ff04ea) (ReplayFast.packedGroup 6 0x22a432f8da90b2216c40cf815f091e06ac34794eb046e018a00ec70906960a540ae85910d6a01942e08b6e800f0a540038b3d03322cfc0ef81f90272138a003c2950e120d2ca74865f209236a42c885b102a201946dc800716da070c562401b800a000c5ad8005001e0e04599800900362d8401e82ba80370a5400c801b05ee12bc7358b57046e0784a75401b842608d409440199de20a52001c00f0012001445684890006186c00e4003807a1e2c1c08013052a026400c8ba50006086400d8b39161e2e145c0865f1b5216440cf82d117ee16c4260854b12a222a40af805f152e1c540bb90810b7a089434884cb0e21017e1ea832303e2520430484810c81006e0018219174a199c00d81991b5216c43ce815100a70e2c151401b8cce08645d280e50cbe36a42c8805317ee16c401481511386123c37387c9033e17543918b11081208842e44003974a2ccc5848b5b16ba2d8403580d900060b440e78665017e497c1eb86d7089e067c20588471092149438690711886082a001c2d100d6000c0cf81770d2e006c28d861f021e1b5c42980f50882110c42d8324800701ac06c82d10ca218fc1b1805f1332000c05280ab00d235140e48847109209e438640ab870e187c34288510daa11042218270814b03247354019870200f404c8013052a007410c88a90cbe2fdc2d8801916722cfc3a487590621006614a88a9002620ac01e80191649010632f819f0b621a447358e6d20b201240e340198b22197c2d88bf71b52412410c86dd0e1202643c586670062009c247874901ca0d8c1c38053003225044d489c30082174c07c80a513fe188c58340a5814a0d445ef826480832664333865f0156067c5ef84c5014a0102055c65f0a122dbc0b781cb0d9d02963c587a90f921e840cf827f0a3608840f34093914a197c50e8b3d17062db46f685b31d522fdc34880c5092e123c3a4916306460f5469e83890396105a035c1fd07aa2fd200dc6930719003e0048005001e01ac00d816303b65522035c005001e002411680ef07062e8caa481630c0601ac16b84011ada038c052861b0125029644583ad008644fc35d84f480d700240358005001e03bc1168ba32a9220ac0fb82d704260342049cb5d29162b5a03dcb5d15ae0cc4482406b801e002414a800500c322940b5401b801e00145d1400f8012006c030888d062e122401e87d50db6003c49a807b0afa01ac049885907f21e1c05286fb093e3f9415640a5862e223449a86db045e0a3405587a111ba0dd2049c0a5050d01ae03d857d00d5022659d8b6b0b220192042c30b166a1764368819b00c901b62c8911700cb197c2d885b30d2239ac6818d3d0b02416426d80f680c7197c58d8b21165616443488e6b1a0634f4736858103590186004801b052a122401e87d500c2018c1fc87430cbe16c424289eb03d2081c6fb88a9176a2c6c5818b2724022b42031c0050012006c24487d500c200f414a8a0916662c245b08bb116ba0e0c1fc8b1f1e2a03449dd82070efa27ac0428b45090a139c38584b280c31b6c444882b01a602243d0861505ee382c06e9180804b51142ac401b80360c5c0048489004a013c2d980b300c611bc0b980611172096a031c04f00120a540128489003622342be8063115216cc590869106b216040e0823b1569018e00484bd001215f418b882100d622e44b880ab019e4b2441d404f800a0074004401b80120a54092800909120c7c14a8005004a00740738009052a0b9c0048295007a16c424785910b66322c3338ded0f162324456804f0ba6222c0318ba503ca067c1d9810d0176152c260870d003622a44a689a30fea0ffc0af88f30d1e06aa031c38300120a542c886671bda00f441580630eb2067c36e882b052a22a458e8cb903ee1ddc109861515a20d3c7d98dd90d8210240b8872880c72cac5a880d1042607da027c5911916013c3a381e511522c843488d0301e607cc09d404f8b62123c2d98ded03ca067c1ec92651cd6340c05f80f3018d00960048295000a197c00ec13d0529006e1c1885b0e1a1c440bd830d03a2030424587570899002600488a90bda0026244801b000a0074004802500c6085402740638636018c36d87cf0ef63de484d841f03420b6410281a508ca12340b488c7037e1c5c0b28134809f001400d8489003a002401283810636018c28087cf165e2c6c58f8aeb2a1e2c8410681e3164e20440274063871e224c49a404f963e35ec59389fd1642115402482d30ef2152c84d838703d224b2004c0050036122400e80250012013c4518b42809f001400d8489003a009400482150ef6228c0498b1880130e0413684890f16006c4208005165e2c0c16b89fd16362c7c575929b20d249041a8800904262c840278b2729160b441128ad100da1dec4698f79101e1364024871504a21832027c8190221009636d87cf001e0fe43bc8f95087a50a4adb822f029100760c5801b09121e2c4208005115a00945148b6517124ec45978513003a0e0458080e520d20f1c19280bd0ea63f743ad401d804a00145b284891712144c00d80cb165e07745c893b101fa03541ff84050806013c89a801d0cba06cc11586cf0ac21c3200ec7cf2b6e007421e80630fea207c22887c5099e06dc10981ae80c71f3cadb843d00ca018c8ef82d520dd013e5978403080a2e242898b910f16)))) (q (q (ReplayFast.packedGroup 6 0xdf400b8323078a43fc45084d0803b005c02a86db0faa27ac84d877d0c7650a4887879f0af615e445085f9071e007202ac0030b1204aa027c7d50ee214f4285909b03d236c43e083c521fe154c29a8066809708541c8830e805708541874017802e38da014c00300aa00a40954017891200ac00b804b21d5005e00b852f0005012e4518017000600ac2bf81e9278a02cc1ce83eb0096013c59387270f522284463847308e22c7c176828f1641013e00b802b062e000c9e280b306fe016458f8da9083d012e001857f03d24f141f593fd00962c9c45087270f520552025d2cf2592015404f402b891243ac451802a806b041c025852b049206f2015c059002e00ac3ac8003074a10ec45689fd15d600d41c89409062100d658f82d713fa0d2c01a8261164e12bc3ff81ef1eb62c742e289850096543c59088d303460b1c20e404b8c620adc5e04035963e046432781b9164213ec58e402ba1d6122402c802b042a002ca04947d156a37fc575402b80b21d6400b8003087622b40158c671146528c55a8aeb163e2c9c6f985a90aa100ae1d181630372228c10b8b1e8053000c2cf80290c5a108c26494b28053000c1d18328802f38dc8758003002e015c244802b06fa1d646328003087622b40148215006900a61be801702321d6463280590f16000c21d88ad075e228c57582d7163e00c418881831af62c740fa81fd008600a432e85511eca498c37287a9118e013c1f7846b0eee14a4031808f0832095200bc4891c6e00ac00b83dd009600cc1ee88a315a2228402d854f0505012e7df8003087622b410a8b2513fa00d65758d270621005e9ee8e370066005c02f80590d2a017401a869f0d422e940b195191146319c5928b03156a2c9c3ff810d0e1e012c060818480bf38dc019805902c6005c02e800307d62284a8c831f047e228c0248b2516062ad43ac85bb006a0a0c3ff8de5193602dc02588c7086e01da01ac03500be20bc2674063974a000c21d88ad164a2cac5758b270ffe028202fc88f022a3644046405d80b20df404c8003087622b44518b2516562bac58f8ab529461d641888df3053e154200bc489002e00ca01ac00307520fac36e8071091a01e4a528034802f2284001801707520fac02c804700b61e0402e848d08e2045c033405d918e1ea44518b25163e343c58e405b871e1b7444783da809f000c7b28247118d005e00b8033819a14da00ec0fb06f1005e02c80170132228c1418b2516562bac58f81ef1639005e02c88a1071e18ec36e888f110e09a425788a3015100563ee838f000602b405181bf0046065426787970f26118c93a400f82da171c0c785ca8017562402d400980060fac6884005800610ec45680bd064e0c9414f83e28007000c0048295000a22a416b4003803a002414a800301cd001e304801a80070014007800900260e0400380030dc20a540278da92092197c2c880bd0b621214005834b09121f5436d89eb0e6607a46998323078a314c87f8b2b002a017459082e1156a041c2a484a9030e06340ea91910f4229341ad8cd6802b0024007801300060a54027865f0b62121424489eb03d234cc0038b268017003c004801307020a54027865f0b6212142c890491af6320c00380030dc22324005878b0faa1b6c4f5873303d234cc19183d5002a005c581865f033e0f546d480bd0b220b4430f87151a7a1b5c6f2843f0c2d005e32f819f0b6236a405e904916220104058801b21160e1a00ac009001e004c1c08003052a013c32f85b1090a001c641800b13d607a46998b2a8017197c2d88da9017a16448248d7b09ca067c137874d114a2c4c16888a90a96146c4a6815f00be08c430f95ff0d221b5c84585410c2e110442940078006002436c80b90e12002400186e1052a001c00b801500162cfc0208b348017005c0058009002a0d2c14a80070e1201b2005c003001e002400287d51056002c01980d3224650a200bc00500120a540038017033216c4242800b06d9014e34b81570da1006e4a1854b01f2469a00bc009052a003c0098381000e000c464865f0b62121400581210432229400b400b80061b6400780090faa20ac00589ea802f197c2d885911b52322c38486e1172621ac020819f16da02c400b87650c462d3a00bc48521161d5c3b9884d0a9a2d3a003c0050012001c00c80030db2003c00480050faa20ac0699101285214f412f40078012003c0028b61166628241c080030db2222414a8b570d22005c2eb8b45095e1dbc39b882b1de1000e004800f002600140018007045a0c2430d8b5b2a8634cc16b4007801e0e040048013052a00144568007009e322c10c801b03322ce459d8fdd17ee16c43a3879d0e92014a00dc0090036049414a405d8cbe067c2d886911a0630ec82c804900e64e0421a401b809e003c1c08007000600240098295115a006c00ec009007a122200dc6670432322c1a58ba50cbe41242c883d317ee16c43a4848f1a66229407280270dce1d6c0cf805d0baa2b7c3a08088800f000c1a5800f0012004c14a87090036001c59c8da901862b042c8806516d2193c2e040078036001400480030e12003c1c08013052a22b4003803d05f2024a003c7090696004c14a8007003a066427183d31662070c042401d90561b743c58013052a08643338c8b0e120d2c464801d02860d8c1fd894b1342) (ReplayFast.packedGroup 6 0xd40dc8b73172200343d4802b0cba000c1d284c3118e115c031959920b900ae3ac82d30b523f74a318bf70b624594247869d0ba900a63c58a29115a00c2011c3a5023228a421d83d30432197c5aa803503722dcc26f8b910b52459200ac00f000a00245cd8b891602000c00a8b970f564664573802316aa189400640238be214040064015801e00140048003002a11cc0b6941b048a01bc09540158012000c007814b16e600147358d03095e038ca0d8003002a04ac1fe863304823ccc2b5865d03820d62007c00916022b2c0078b65072618a45cd8b89145200b2007c009159618a45cd8b89001e007e5cb87ab0019003e0048b0115960e4c314800517122e6c001941b0052007c239816d001e00343d488c70f1a1274626400f88e618e4007401f96022b2c1c986290eb228a4001823f005201445b986a71cd6340c25780e3002a2e448528c4b097e05e200ad2e703d6007c2128130800b00245cd8b8916022c641be8015172e4dcc3d5800500464ec4006402397122e5c24281010046180c2e388a508e5008e2428ff30f5628a4001843b114a11cc2e392430c662d542c68493001605fc08d400580122c045c48015172e2e6c3ac87ab17be0df49b98a29159618a40118b651af61ed439d83fb0e92229c4c08004804700245808015172e0df49b9848502022294239878d0b9e441c24c80230ae62f6a00ac00917362e243ac8b0106fa28a4001843b115a00540158ae6802b00245c4801500b24ec45b2803702321e2c5cd875916022c641be8a29000610ec45683af165e41ac0188b55008601c45b98167007e3f745c88777046601cc03a87a90f7a090c28687ad215e004475980b303ae146c78280e3234d01d604180b1109901ce11f82e31e22496c149876080e3010c597906b075e2e6c5c48a29071e18c43118b91001a429408687bb070e42bc0598f3f029a01c40e080e30cba32cc36883d10dad01c602183af023210ec0a680ff01c634146598499082a1a3c12a4059806e00245cd8b0106fa000c0a5816d08e61404a0d823f075e0164037c3fd06063134799405988e62c643ac8a29000610ec5aa812b0b1a161c62688c71e661ea40b881d901ae065400593510926048c0a3403780122c0401b8ae706fa2e6c3ac81fb042a28a4001843b115a0c4201bc00917361d64580837d1452000c21d88ad006e2d949d882191b52197c05e85b10e9222a4188403780060ebc08c878b00122c641be8b9b08763fd40a5850116e6137c68180e3006e0ff43198043029e070423586d10cba3cca01bcb73028a137c5148b55012a16346eb911908b2409405895090f590056004941b00122b2c3148b9b17122c041be8a29002a2d94016c00d01860844905401580122c045cd8b890eb20df45658017165e34fc11f86290f162c64514800308763fd42398015005a2dccb0d80ed082a104c1a9803700b22e4400687910485016600187090b0e07b46268d7524a500de05a91a507760272016c003079a0604006401588e605b4001812b001e1b742c38639189a223c4638f33002a221a00bc00900dd002e2c68759005a214c79492bb0ec10026004800300ae38dc01b800b1142002400b800300b201cc10a947d00e2227c03b951f19ce1f5403a40718d1e01c4a8740778ffe0e9446983ff1936084c985836b1a6e2c8203ac3a50a1a108c18d872080e7005c45080590012000c1f384d100ba1222038c38f22b1016600588a10012005c0388215163e016424440718016228400b848900cf019c02ec0030faa1b6c87f8c4d07da156a01bd3dd1c6e005c45087d506fa002c0048037042a51f45688aeb05ae2c0c02c806d21fe197402e8e3b041d01b600183c5189a0c8c24f80e880b31b6c08c80030876097c58e8f7909f61e1c590882f0e3e1c74098838f020900de36d8003075e01641f3877d006d01ae26890fe80b3000c3ea84c30db655247bc87710116163401c806321fe134410283052a22344a01cc743007209ac1ca84ec8017228400b93dd08e6000c02790ff189a128c21e8300801338dc00480170006016400585b9278a15fc1ce8f410412228420f84d11bbe134c01184990ae6038443084231d5d002e9ee805902c6002400b87d50db62284023800b042a51f45758ab5018601ac036924721fd01b600183c5189a127c25b406b95a21d9c57580c313fa1b6c3c586e1115a097c58e87f50a7e16340168543039a542442740478db6000c1d180470efa426c102803789a200da023c7d50006130c36d804700d3018c87f806789a211c4252851e80c7000c62683ed08d215b421e923705b209ca019c0c3065a0dec1e2803280130024244401d871e0674447808100390026001800907d6005c87f88a100bf134410480790559015603d8b0880130024244401d858618ec13440098012007400b8fbf00a90176ac28ce680ab08540b194a328fa2bac55a83c51bfe030c019d0ff03d2197405789ea803b005c35893dd002e000c3ea86db003a00cc09584a1098e1e847cd88a102da11cc2914033802e000c09b876f0c722284239815b10b9007600b86db0faa000c00e812b22aa12841e687eb08e6131c03a401d802e000c450847321fe161c6264009802e007403c8008803b00740194037806e43fa027c6db0faa000c1ab84ef025500769ee8017009e36c400e81e9040a)) (q (ReplayFast.packedGroup 6 0x3e000801300160e440028007000623dc629834d00da1e1a006c61b033e16c47148049001d002e0008007001a002c244400f8da2014c31581d3234e254c4aa89411322138407c400b86fa000c153801311ee314c60887248013000c00088f706321222002c0010006001c14d865d054e004c47b829523c2025c0dd80050696109c006845f032e06c415083a50c6e011428087090012019425d40098d1e2d5c0c885d70ede12bc19740058002001c004829509ca000c000800723c206ec36c800b001e10ac002400f9112099a002c001052a004c0018007054e0a6c32e809703761a3c00485010d9e162c368809911ee4784444800b000a046438486e1087623ac3fa845d032e3bc410c80410f5a2b645b6802f0761001634785010db20ed471480050da21dbc0e083330541002e001800103761a3c00382a7012e140436c888923c20a6c32e88f70ee20cccb1180110362002c15990d508f207fc12e870305fa121425785b10281002e00188f70689002600188f71056044a003c489000e002c00180010012391444688f7084e23ac2bd87f500260a542378f2710da040c0078b5b20922b02007c00f0c6e01143c18c55095e0cbc043400f96ba4124561400b8006000400488f7084e0084a7480010026001c00180970a020024722888d11ee109c475857b23c200440cb80210e120d2c14a82a500ca006400080030012391444688f7084e23ac2bd91e10022001c0108013072206c425682b901d638f43f688c30aaa1a92004c489001e00040018f2700160022007c0010026001c001829508761c2404b81bb0a021a3c00780150f52577407884ad1eaa32740ac8d7b09ca197c68180410f7a27ea00ac313114a054a007c889000606ec8f088f710561b740848266800f0004003800d8006391444688f7084e23ac2bd800d001e3a3441c845d06b60bfc9a195c908e9003e00188f70746109c722888d11d615ec237886d09aa3d9407081b10566417423b8ee50f4a1524626400d80060e8c7228097046a0b7a003c007001314740004007800e0024005cba500020a54633800b00c200041be8ba518ce002c00982951de2197c6d485b111520c4c001843b115a0544188400b86fa000c00988f7052a10ec18c8501027a0494824865f0cce009c0058b0b00562c42005c65f033e2fdc8248d7b00a6002c1ac8b6b0b8a006a005c62b0f5a04341e78b268013001c11f80010006004c14a843b012e06ec347800900161ddc0908501114a2d7c5b693a100860a72005c37d0a0202640be81a70b1a409488c8d3d16b62c240ac800a8013222400181bb23c223dc41586dd021214ec00840078002000c7938488800b1bac55c4001800600245cd800507d6001c370800d16ca4ec40078ae70ece00549e2857f073a02cc1048da9083e134426990ff118e377c5b980a7172e0cfc6498b91183211fc63e83b10a86453c0b88001086900560048b9b001e2b9c0038003000a0fac58c8015002e2e449ce8b9700be43fa00bc015001200349d88007000a005c244800307560fac87f84d1045e082424282010691005e00386d9002a00240078ae716320e1400693b117362d940028a291596011400e8b7302ce18dc8ee80ed01821a3c34c8a69095e005c5aa876f01be57ac28c84d100fa01fc5de856f0a4e45ca00bc7670b1a00ec222804d090a214c6078252802b00240078ae716320e1400693b117361d9c5b28007000a000c32f8da90b62121400a8b91043e4e745cb89eb03d2093c02b8acb023a0d4a00ac00316ca2b9c3b38da92762197c0cf8b19070a1b84514843b0e1201045b982b7111e0b0c5aa858d0b7a38a436b868f0d2e05d400a8119012100565aa8acb0c7600ec87e85f6801f001c001800507d6092a006c0070d620012003c003000a0fac0048b9b1712001c9e280b3001e2d949d8800d0f52369c463400f800615fc0f4839d278a0fac41380db1b722e5c27e89711e6638f470c82a9055e10e40b0400780122e6c5c48759000600141f58b19000e2b9c1c2800f16ca4ec400b80151722003410f87a9120a231c422865d08e2093403c81e90dc606a200ac4890012000c00280571596005c00793b116ca2e2458c800715ce0e145cd8a2900b62dcc8ee80ed18123f740608a69234e12e439e400f8012000c00283eb002e003a003c009000600141f58017002a4ec400f8007118d007e00183a907d613441018428802b000c1f5800f88e6231c09f80078f520032002c0092836001c002800916022e6c001809b17221d3400b80152762003c597801f07ce134402e905a803f00140038017002a011c244400f96ca2e4411f8b9b1452000c21d8b5500ce16345cb833f10a22fa4160800e802b013c244400f8b1a1d3c88a95091af61d82003c4890012506c0078119000a1b6c3ea800916022c641be80030876013c1d78b652762001c00a83e700da01aa00ac7d50006130c004804f27621b6c5cd8b551ef2163401c8068800f2e6c51482191b52197c2d880bd033e014c242853d0dfe2e44399877d16aa16342438e6d0dae001c9c0862a801f00140048b1916022b2c314803316ca013ca0d400580122e6c5c480152762007c0048b9b17121d645808a29000610ec456800500962b9a002c00917362e2400a8b652762000c002800f074a04645808a290876008c0148b550086) (q (ReplayFast.packedGroup 2 0x13445f940018912001400181c500010016001800111ee0a54003800500160024007800d15c62e3458a88a5120a2e4c3fa8112801f000c47b8427111a117c4758e8d069a0bd43c3400d8002004c0018007000a002c1c880090a020a9c14d865d0dc20a5421d800f00aa08645fb904902420034348802516d9) (ReplayFast.packedGroup 0 0x968489000200f419c8001000623ec26187e7191a))))))))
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
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H3_R1_H4_R1_H4_R1_H4_R1_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H1_R1_H1_R1.H2 := by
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
  have Z7 := (m.upC 0 0 [1, 32] (by decide))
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
  have Z379 := (m.upC 8 0 [10, 12, 0] (by decide))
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
  have Z525 := (m.lowC 10 1 [11, 14, 2, 26, 42] (by decide))
  have Z526 := (m.lowC 10 1 [8, 14, 2, 26, 42] (by decide))
  have Z527 := (m.sepC 11 (by decide))
  have Z528 := (m.upC 11 0 [10, 9, 15] (by decide))
  have Z529 := (m.upC 11 0 [10, 9, 3] (by decide))
  have Z530 := (m.upC 11 0 [10, 9, 27] (by decide))
  have Z532 := (m.upC 11 0 [10, 15, 3] (by decide))
  have Z534 := (m.upC 11 0 [10, 15, 43] (by decide))
  have Z538 := (m.upC 11 0 [9, 15, 3] (by decide))
  have Z549 := (m.lowC 11 0 [10, 9, 15, 3, 43] (by decide))
  have Z550 := (m.lowC 11 0 [10, 9, 15, 27, 43] (by decide))
  have Z551 := (m.lowC 11 0 [10, 9, 3, 27, 43] (by decide))
  have Z552 := (m.lowC 11 0 [10, 15, 3, 27, 43] (by decide))
  have Z553 := (m.lowC 11 0 [9, 15, 3, 27, 43] (by decide))
  have Z554 := (m.upC 11 1 [10, 9, 15] (by decide))
  have Z555 := (m.upC 11 1 [10, 9, 3] (by decide))
  have Z557 := (m.upC 11 1 [10, 9, 43] (by decide))
  have Z560 := (m.upC 11 1 [10, 15, 43] (by decide))
  have Z562 := (m.upC 11 1 [10, 3, 43] (by decide))
  have Z563 := (m.upC 11 1 [10, 27, 43] (by decide))
  have Z564 := (m.upC 11 1 [9, 15, 3] (by decide))
  have Z568 := (m.upC 11 1 [9, 3, 43] (by decide))
  have Z569 := (m.upC 11 1 [9, 27, 43] (by decide))
  have Z570 := (m.upC 11 1 [15, 3, 27] (by decide))
  have Z573 := (m.upC 11 1 [3, 27, 43] (by decide))
  have Z574 := (m.lowC 11 1 [10, 9, 15, 3, 27] (by decide))
  have Z575 := (m.lowC 11 1 [10, 9, 15, 3, 43] (by decide))
  have Z576 := (m.lowC 11 1 [10, 9, 15, 27, 43] (by decide))
  have Z577 := (m.lowC 11 1 [10, 9, 3, 27, 43] (by decide))
  have Z578 := (m.lowC 11 1 [10, 15, 3, 27, 43] (by decide))
  have Z579 := (m.lowC 11 1 [9, 15, 3, 27, 43] (by decide))
  have Z580 := (m.sepC 12 (by decide))
  have Z581 := (m.upC 12 0 [13, 14, 8] (by decide))
  have Z583 := (m.upC 12 0 [13, 14, 28] (by decide))
  have Z586 := (m.upC 12 0 [13, 8, 28] (by decide))
  have Z592 := (m.upC 12 0 [14, 8, 28] (by decide))
  have Z599 := (m.upC 12 0 [8, 28, 44] (by decide))
  have Z601 := (m.lowC 12 0 [13, 14, 8, 4, 28] (by decide))
  have Z602 := (m.lowC 12 0 [13, 14, 8, 4, 44] (by decide))
  have Z604 := (m.lowC 12 0 [13, 14, 4, 28, 44] (by decide))
  have Z607 := (m.upC 12 1 [13, 14, 8] (by decide))
  have Z610 := (m.upC 12 1 [13, 14, 44] (by decide))
  have Z613 := (m.upC 12 1 [13, 8, 44] (by decide))
  have Z619 := (m.upC 12 1 [14, 8, 44] (by decide))
  have Z627 := (m.lowC 12 1 [13, 14, 8, 4, 28] (by decide))
  have Z630 := (m.lowC 12 1 [13, 14, 4, 28, 44] (by decide))
  have Z633 := (m.sepC 13 (by decide))
  have Z638 := (m.upC 13 0 [12, 9, 5] (by decide))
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
  have Z743 := (m.upC 15 0 [14, 13, 47] (by decide))
  have Z745 := (m.upC 15 0 [14, 11, 31] (by decide))
  have Z746 := (m.upC 15 0 [14, 11, 47] (by decide))
  have Z749 := (m.upC 15 0 [14, 31, 47] (by decide))
  have Z751 := (m.upC 15 0 [13, 11, 31] (by decide))
  have Z752 := (m.upC 15 0 [13, 11, 47] (by decide))
  have Z755 := (m.upC 15 0 [13, 31, 47] (by decide))
  have Z758 := (m.upC 15 0 [11, 31, 47] (by decide))
  have Z760 := (m.lowC 15 0 [14, 13, 11, 7, 31] (by decide))
  have Z768 := (m.upC 15 1 [14, 13, 31] (by decide))
  have Z771 := (m.upC 15 1 [14, 11, 31] (by decide))
  have Z777 := (m.upC 15 1 [13, 11, 31] (by decide))
  have Z787 := (m.lowC 15 1 [14, 13, 11, 7, 47] (by decide))
  have Z789 := (m.lowC 15 1 [14, 13, 7, 31, 47] (by decide))
  have Z790 := (m.lowC 15 1 [14, 11, 7, 31, 47] (by decide))
  have Z791 := (m.lowC 15 1 [13, 11, 7, 31, 47] (by decide))
  have Z795 := (m.upC 16 0 [17, 18, 0] (by decide))
  have Z798 := (m.upC 16 0 [17, 20, 0] (by decide))
  have Z814 := (m.lowC 16 0 [17, 18, 20, 24, 48] (by decide))
  have Z845 := (m.sepC 17 (by decide))
  have Z846 := (m.upC 17 0 [16, 19, 21] (by decide))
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
  have Z882 := (m.upC 17 1 [19, 21, 25] (by decide))
  have Z884 := (m.upC 17 1 [19, 21, 49] (by decide))
  have Z886 := (m.upC 17 1 [19, 25, 49] (by decide))
  have Z889 := (m.upC 17 1 [21, 25, 49] (by decide))
  have Z892 := (m.lowC 17 1 [16, 19, 21, 25, 1] (by decide))
  have Z894 := (m.lowC 17 1 [16, 19, 21, 1, 49] (by decide))
  have Z895 := (m.lowC 17 1 [16, 19, 25, 1, 49] (by decide))
  have Z896 := (m.lowC 17 1 [16, 21, 25, 1, 49] (by decide))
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
  have Z923 := (m.lowC 18 0 [19, 22, 26, 2, 50] (by decide))
  have Z924 := (m.lowC 18 0 [16, 22, 26, 2, 50] (by decide))
  have Z929 := (m.upC 18 1 [19, 22, 26] (by decide))
  have Z931 := (m.upC 18 1 [19, 22, 50] (by decide))
  have Z933 := (m.upC 18 1 [19, 26, 50] (by decide))
  have Z942 := (m.upC 18 1 [22, 26, 50] (by decide))
  have Z945 := (m.lowC 18 1 [19, 16, 22, 26, 2] (by decide))
  have Z947 := (m.lowC 18 1 [19, 16, 22, 2, 50] (by decide))
  have Z950 := (m.lowC 18 1 [16, 22, 26, 2, 50] (by decide))
  have Z951 := (m.sepC 19 (by decide))
  have Z952 := (m.upC 19 0 [18, 17, 23] (by decide))
  have Z954 := (m.upC 19 0 [18, 17, 3] (by decide))
  have Z957 := (m.upC 19 0 [18, 23, 3] (by decide))
  have Z958 := (m.upC 19 0 [18, 23, 51] (by decide))
  have Z963 := (m.upC 19 0 [17, 23, 3] (by decide))
  have Z964 := (m.upC 19 0 [17, 23, 51] (by decide))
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
  have Z987 := (m.upC 19 1 [18, 3, 51] (by decide))
  have Z988 := (m.upC 19 1 [17, 23, 27] (by decide))
  have Z990 := (m.upC 19 1 [17, 23, 51] (by decide))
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
  have Z1005 := (m.upC 20 0 [21, 22, 16] (by decide))
  have Z1009 := (m.upC 20 0 [21, 16, 28] (by decide))
  have Z1013 := (m.upC 20 0 [21, 28, 52] (by decide))
  have Z1027 := (m.lowC 20 0 [21, 22, 16, 4, 52] (by decide))
  have Z1028 := (m.lowC 20 0 [21, 22, 28, 4, 52] (by decide))
  have Z1034 := (m.upC 20 1 [21, 22, 52] (by decide))
  have Z1051 := (m.lowC 20 1 [21, 22, 16, 28, 4] (by decide))
  have Z1055 := (m.lowC 20 1 [21, 16, 28, 4, 52] (by decide))
  have Z1056 := (m.lowC 20 1 [22, 16, 28, 4, 52] (by decide))
  have Z1057 := (m.sepC 21 (by decide))
  have Z1060 := (m.upC 21 0 [20, 23, 5] (by decide))
  have Z1063 := (m.upC 21 0 [20, 17, 5] (by decide))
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
  have Z1213 := (m.lowC 23 1 [22, 21, 31, 7, 55] (by decide))
  have Z1214 := (m.lowC 23 1 [22, 19, 31, 7, 55] (by decide))
  have Z1215 := (m.lowC 23 1 [21, 19, 31, 7, 55] (by decide))
  have Z1246 := (m.upC 24 1 [25, 26, 56] (by decide))
  have Z1252 := (m.upC 24 1 [25, 8, 56] (by decide))
  have Z1258 := (m.upC 24 1 [26, 8, 56] (by decide))
  have Z1263 := (m.lowC 24 1 [25, 26, 28, 16, 8] (by decide))
  have Z1269 := (m.sepC 25 (by decide))
  have Z1286 := (m.upC 25 0 [29, 17, 9] (by decide))
  have Z1291 := (m.lowC 25 0 [24, 27, 29, 17, 57] (by decide))
  have Z1292 := (m.lowC 25 0 [24, 27, 29, 9, 57] (by decide))
  have Z1293 := (m.lowC 25 0 [24, 27, 17, 9, 57] (by decide))
  have Z1294 := (m.lowC 25 0 [24, 29, 17, 9, 57] (by decide))
  have Z1295 := (m.lowC 25 0 [27, 29, 17, 9, 57] (by decide))
  have Z1296 := (m.upC 25 1 [24, 27, 29] (by decide))
  have Z1297 := (m.upC 25 1 [24, 27, 17] (by decide))
  have Z1298 := (m.upC 25 1 [24, 27, 9] (by decide))
  have Z1300 := (m.upC 25 1 [24, 29, 17] (by decide))
  have Z1301 := (m.upC 25 1 [24, 29, 9] (by decide))
  have Z1303 := (m.upC 25 1 [24, 17, 9] (by decide))
  have Z1306 := (m.upC 25 1 [27, 29, 17] (by decide))
  have Z1307 := (m.upC 25 1 [27, 29, 9] (by decide))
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
  have Z1353 := (m.upC 26 1 [27, 30, 18] (by decide))
  have Z1354 := (m.upC 26 1 [27, 30, 10] (by decide))
  have Z1356 := (m.upC 26 1 [27, 18, 10] (by decide))
  have Z1359 := (m.upC 26 1 [24, 30, 18] (by decide))
  have Z1360 := (m.upC 26 1 [24, 30, 10] (by decide))
  have Z1362 := (m.upC 26 1 [24, 18, 10] (by decide))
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
  have Z1425 := (m.lowC 27 1 [26, 25, 19, 11, 59] (by decide))
  have Z1426 := (m.lowC 27 1 [26, 31, 19, 11, 59] (by decide))
  have Z1427 := (m.lowC 27 1 [25, 31, 19, 11, 59] (by decide))
  have Z1431 := (m.upC 28 0 [29, 30, 12] (by decide))
  have Z1432 := (m.upC 28 0 [29, 30, 60] (by decide))
  have Z1437 := (m.upC 28 0 [29, 20, 60] (by decide))
  have Z1443 := (m.upC 28 0 [30, 20, 60] (by decide))
  have Z1449 := (m.lowC 28 0 [29, 30, 24, 20, 12] (by decide))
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
  have Z1500 := (m.upC 29 0 [25, 13, 61] (by decide))
  have Z1502 := (m.lowC 29 0 [28, 31, 25, 21, 13] (by decide))
  have Z1505 := (m.lowC 29 0 [28, 31, 21, 13, 61] (by decide))
  have Z1506 := (m.lowC 29 0 [28, 25, 21, 13, 61] (by decide))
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
  have Z1547 := (m.upC 30 0 [28, 26, 62] (by decide))
  have Z1552 := (m.upC 30 0 [26, 22, 62] (by decide))
  have Z1553 := (m.upC 30 0 [26, 14, 62] (by decide))
  have Z1555 := (m.lowC 30 0 [31, 28, 26, 22, 14] (by decide))
  have Z1558 := (m.lowC 30 0 [31, 28, 22, 14, 62] (by decide))
  have Z1560 := (m.lowC 30 0 [28, 26, 22, 14, 62] (by decide))
  have Z1565 := (m.upC 30 1 [31, 26, 22] (by decide))
  have Z1566 := (m.upC 30 1 [31, 26, 14] (by decide))
  have Z1567 := (m.upC 30 1 [31, 26, 62] (by decide))
  have Z1569 := (m.upC 30 1 [31, 22, 62] (by decide))
  have Z1570 := (m.upC 30 1 [31, 14, 62] (by decide))
  have Z1578 := (m.upC 30 1 [26, 22, 62] (by decide))
  have Z1579 := (m.upC 30 1 [26, 14, 62] (by decide))
  have Z1581 := (m.lowC 30 1 [31, 28, 26, 22, 14] (by decide))
  have Z1582 := (m.lowC 30 1 [31, 28, 26, 22, 62] (by decide))
  have Z1583 := (m.lowC 30 1 [31, 28, 26, 14, 62] (by decide))
  have Z1584 := (m.lowC 30 1 [31, 28, 22, 14, 62] (by decide))
  have Z1586 := (m.lowC 30 1 [28, 26, 22, 14, 62] (by decide))
  have Z1587 := (m.sepC 31 (by decide))
  have Z1589 := (m.upC 31 0 [30, 29, 23] (by decide))
  have Z1590 := (m.upC 31 0 [30, 29, 15] (by decide))
  have Z1595 := (m.upC 31 0 [30, 23, 15] (by decide))
  have Z1601 := (m.upC 31 0 [29, 23, 15] (by decide))
  have Z1608 := (m.lowC 31 0 [30, 29, 27, 23, 15] (by decide))
  have Z1609 := (m.lowC 31 0 [30, 29, 27, 23, 63] (by decide))
  have Z1610 := (m.lowC 31 0 [30, 29, 27, 15, 63] (by decide))
  have Z1611 := (m.lowC 31 0 [30, 29, 23, 15, 63] (by decide))
  have Z1612 := (m.lowC 31 0 [30, 27, 23, 15, 63] (by decide))
  have Z1613 := (m.lowC 31 0 [29, 27, 23, 15, 63] (by decide))
  have Z1614 := (m.upC 31 1 [30, 29, 27] (by decide))
  have Z1615 := (m.upC 31 1 [30, 29, 23] (by decide))
  have Z1616 := (m.upC 31 1 [30, 29, 15] (by decide))
  have Z1617 := (m.upC 31 1 [30, 29, 63] (by decide))
  have Z1618 := (m.upC 31 1 [30, 27, 23] (by decide))
  have Z1619 := (m.upC 31 1 [30, 27, 15] (by decide))
  have Z1620 := (m.upC 31 1 [30, 27, 63] (by decide))
  have Z1621 := (m.upC 31 1 [30, 23, 15] (by decide))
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
  have Z1647 := (m.upC 32 0 [33, 36, 0] (by decide))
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
  have Z1803 := (m.upC 35 0 [34, 33, 3] (by decide))
  have Z1804 := (m.upC 35 0 [34, 39, 43] (by decide))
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
  have Z1831 := (m.upC 35 1 [34, 39, 51] (by decide))
  have Z1832 := (m.upC 35 1 [34, 39, 3] (by decide))
  have Z1833 := (m.upC 35 1 [34, 43, 51] (by decide))
  have Z1834 := (m.upC 35 1 [34, 43, 3] (by decide))
  have Z1835 := (m.upC 35 1 [34, 51, 3] (by decide))
  have Z1836 := (m.upC 35 1 [33, 39, 43] (by decide))
  have Z1837 := (m.upC 35 1 [33, 39, 51] (by decide))
  have Z1839 := (m.upC 35 1 [33, 43, 51] (by decide))
  have Z1840 := (m.upC 35 1 [33, 43, 3] (by decide))
  have Z1841 := (m.upC 35 1 [33, 51, 3] (by decide))
  have Z1842 := (m.upC 35 1 [39, 43, 51] (by decide))
  have Z1845 := (m.upC 35 1 [43, 51, 3] (by decide))
  have Z1846 := (m.lowC 35 1 [34, 33, 39, 43, 51] (by decide))
  have Z1847 := (m.lowC 35 1 [34, 33, 39, 43, 3] (by decide))
  have Z1848 := (m.lowC 35 1 [34, 33, 39, 51, 3] (by decide))
  have Z1849 := (m.lowC 35 1 [34, 33, 43, 51, 3] (by decide))
  have Z1850 := (m.lowC 35 1 [34, 39, 43, 51, 3] (by decide))
  have Z1851 := (m.lowC 35 1 [33, 39, 43, 51, 3] (by decide))
  have Z1852 := (m.sepC 36 (by decide))
  have Z1874 := (m.lowC 36 0 [37, 38, 32, 44, 4] (by decide))
  have Z1875 := (m.lowC 36 0 [37, 38, 32, 52, 4] (by decide))
  have Z1876 := (m.lowC 36 0 [37, 38, 44, 52, 4] (by decide))
  have Z1880 := (m.upC 36 1 [37, 38, 44] (by decide))
  have Z1881 := (m.upC 36 1 [37, 38, 52] (by decide))
  have Z1886 := (m.upC 36 1 [37, 44, 52] (by decide))
  have Z1892 := (m.upC 36 1 [38, 44, 52] (by decide))
  have Z1900 := (m.lowC 36 1 [37, 38, 32, 44, 4] (by decide))
  have Z1901 := (m.lowC 36 1 [37, 38, 32, 52, 4] (by decide))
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
  have Z2013 := (m.upC 39 0 [38, 37, 47] (by decide))
  have Z2016 := (m.upC 39 0 [38, 35, 47] (by decide))
  have Z2019 := (m.upC 39 0 [38, 47, 55] (by decide))
  have Z2022 := (m.upC 39 0 [37, 35, 47] (by decide))
  have Z2023 := (m.upC 39 0 [37, 35, 55] (by decide))
  have Z2025 := (m.upC 39 0 [37, 47, 55] (by decide))
  have Z2028 := (m.upC 39 0 [35, 47, 55] (by decide))
  have Z2034 := (m.lowC 39 0 [38, 37, 35, 55, 7] (by decide))
  have Z2038 := (m.upC 39 1 [38, 37, 35] (by decide))
  have Z2043 := (m.upC 39 1 [38, 35, 55] (by decide))
  have Z2049 := (m.upC 39 1 [37, 35, 55] (by decide))
  have Z2059 := (m.lowC 39 1 [38, 37, 35, 47, 7] (by decide))
  have Z2061 := (m.lowC 39 1 [38, 37, 47, 55, 7] (by decide))
  have Z2062 := (m.lowC 39 1 [38, 35, 47, 55, 7] (by decide))
  have Z2063 := (m.lowC 39 1 [37, 35, 47, 55, 7] (by decide))
  have Z2093 := (m.upC 40 1 [41, 42, 56] (by decide))
  have Z2096 := (m.upC 40 1 [41, 44, 56] (by decide))
  have Z2100 := (m.upC 40 1 [41, 56, 8] (by decide))
  have Z2102 := (m.upC 40 1 [42, 44, 56] (by decide))
  have Z2106 := (m.upC 40 1 [42, 56, 8] (by decide))
  have Z2109 := (m.upC 40 1 [44, 56, 8] (by decide))
  have Z2112 := (m.lowC 40 1 [41, 42, 44, 32, 8] (by decide))
  have Z2117 := (m.sepC 41 (by decide))
  have Z2135 := (m.upC 41 0 [45, 33, 9] (by decide))
  have Z2138 := (m.lowC 41 0 [40, 43, 45, 33, 57] (by decide))
  have Z2140 := (m.lowC 41 0 [40, 43, 45, 57, 9] (by decide))
  have Z2141 := (m.lowC 41 0 [40, 43, 33, 57, 9] (by decide))
  have Z2143 := (m.lowC 41 0 [43, 45, 33, 57, 9] (by decide))
  have Z2144 := (m.upC 41 1 [40, 43, 45] (by decide))
  have Z2148 := (m.upC 41 1 [40, 45, 33] (by decide))
  have Z2150 := (m.upC 41 1 [40, 45, 9] (by decide))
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
  have Z2198 := (m.upC 42 1 [43, 40, 34] (by decide))
  have Z2200 := (m.upC 42 1 [43, 40, 10] (by decide))
  have Z2201 := (m.upC 42 1 [43, 46, 34] (by decide))
  have Z2202 := (m.upC 42 1 [43, 46, 58] (by decide))
  have Z2203 := (m.upC 42 1 [43, 46, 10] (by decide))
  have Z2204 := (m.upC 42 1 [43, 34, 58] (by decide))
  have Z2205 := (m.upC 42 1 [43, 34, 10] (by decide))
  have Z2206 := (m.upC 42 1 [43, 58, 10] (by decide))
  have Z2209 := (m.upC 42 1 [40, 46, 10] (by decide))
  have Z2211 := (m.upC 42 1 [40, 34, 10] (by decide))
  have Z2214 := (m.upC 42 1 [46, 34, 10] (by decide))
  have Z2216 := (m.upC 42 1 [34, 58, 10] (by decide))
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
  have Z2251 := (m.upC 43 1 [42, 41, 35] (by decide))
  have Z2253 := (m.upC 43 1 [42, 41, 11] (by decide))
  have Z2258 := (m.upC 43 1 [42, 35, 11] (by decide))
  have Z2264 := (m.upC 43 1 [41, 35, 11] (by decide))
  have Z2270 := (m.lowC 43 1 [42, 41, 47, 35, 59] (by decide))
  have Z2272 := (m.lowC 43 1 [42, 41, 47, 59, 11] (by decide))
  have Z2274 := (m.lowC 43 1 [42, 47, 35, 59, 11] (by decide))
  have Z2275 := (m.lowC 43 1 [41, 47, 35, 59, 11] (by decide))
  have Z2276 := (m.sepC 44 (by decide))
  have Z2279 := (m.upC 44 0 [45, 46, 60] (by decide))
  have Z2298 := (m.lowC 44 0 [45, 46, 40, 36, 12] (by decide))
  have Z2303 := (m.upC 44 1 [45, 46, 40] (by decide))
  have Z2304 := (m.upC 44 1 [45, 46, 36] (by decide))
  have Z2306 := (m.upC 44 1 [45, 46, 12] (by decide))
  have Z2307 := (m.upC 44 1 [45, 40, 36] (by decide))
  have Z2311 := (m.upC 44 1 [45, 36, 12] (by decide))
  have Z2313 := (m.upC 44 1 [46, 40, 36] (by decide))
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
  have Z2332 := (m.upC 45 0 [44, 47, 61] (by decide))
  have Z2333 := (m.upC 45 0 [44, 47, 13] (by decide))
  have Z2334 := (m.upC 45 0 [44, 41, 37] (by decide))
  have Z2336 := (m.upC 45 0 [44, 41, 13] (by decide))
  have Z2340 := (m.upC 45 0 [47, 41, 37] (by decide))
  have Z2341 := (m.upC 45 0 [47, 41, 61] (by decide))
  have Z2342 := (m.upC 45 0 [47, 41, 13] (by decide))
  have Z2343 := (m.upC 45 0 [47, 37, 61] (by decide))
  have Z2345 := (m.upC 45 0 [47, 61, 13] (by decide))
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
  have Z2408 := (m.lowC 46 0 [44, 42, 38, 62, 14] (by decide))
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
  have Z2437 := (m.upC 47 0 [46, 45, 39] (by decide))
  have Z2439 := (m.upC 47 0 [46, 45, 15] (by decide))
  have Z2444 := (m.upC 47 0 [46, 39, 15] (by decide))
  have Z2450 := (m.upC 47 0 [45, 39, 15] (by decide))
  have Z2456 := (m.lowC 47 0 [46, 45, 43, 39, 63] (by decide))
  have Z2458 := (m.lowC 47 0 [46, 45, 43, 63, 15] (by decide))
  have Z2459 := (m.lowC 47 0 [46, 45, 39, 63, 15] (by decide))
  have Z2460 := (m.lowC 47 0 [46, 43, 39, 63, 15] (by decide))
  have Z2461 := (m.lowC 47 0 [45, 43, 39, 63, 15] (by decide))
  have Z2516 := (m.upC 48 1 [49, 50, 56] (by decide))
  have Z2519 := (m.upC 48 1 [49, 52, 56] (by decide))
  have Z2525 := (m.upC 48 1 [50, 52, 56] (by decide))
  have Z2537 := (m.lowC 48 1 [49, 50, 52, 32, 16] (by decide))
  have Z2541 := (m.sepC 49 (by decide))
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
  have Z2613 := (m.upC 50 0 [54, 34, 18] (by decide))
  have Z2615 := (m.lowC 50 0 [51, 48, 54, 58, 34] (by decide))
  have Z2616 := (m.lowC 50 0 [51, 48, 54, 58, 18] (by decide))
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
  have Z2629 := (m.upC 50 1 [51, 58, 18] (by decide))
  have Z2630 := (m.upC 50 1 [51, 34, 18] (by decide))
  have Z2632 := (m.upC 50 1 [48, 54, 34] (by decide))
  have Z2633 := (m.upC 50 1 [48, 54, 18] (by decide))
  have Z2636 := (m.upC 50 1 [48, 34, 18] (by decide))
  have Z2637 := (m.upC 50 1 [54, 58, 34] (by decide))
  have Z2638 := (m.upC 50 1 [54, 58, 18] (by decide))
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
  have Z2703 := (m.upC 52 0 [53, 54, 36] (by decide))
  have Z2723 := (m.lowC 52 0 [53, 54, 48, 36, 20] (by decide))
  have Z2727 := (m.upC 52 1 [53, 54, 48] (by decide))
  have Z2729 := (m.upC 52 1 [53, 54, 36] (by decide))
  have Z2732 := (m.upC 52 1 [53, 48, 36] (by decide))
  have Z2736 := (m.upC 52 1 [53, 36, 20] (by decide))
  have Z2738 := (m.upC 52 1 [54, 48, 36] (by decide))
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
  have Z2829 := (m.lowC 54 0 [55, 52, 50, 38, 22] (by decide))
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
  have Z2883 := (m.lowC 55 0 [54, 53, 63, 39, 23] (by decide))
  have Z2884 := (m.lowC 55 0 [54, 51, 63, 39, 23] (by decide))
  have Z2885 := (m.lowC 55 0 [53, 51, 63, 39, 23] (by decide))
  have Z2886 := (m.upC 55 1 [54, 53, 51] (by decide))
  have Z2887 := (m.upC 55 1 [54, 53, 63] (by decide))
  have Z2889 := (m.upC 55 1 [54, 53, 23] (by decide))
  have Z2890 := (m.upC 55 1 [54, 51, 63] (by decide))
  have Z2891 := (m.upC 55 1 [54, 51, 39] (by decide))
  have Z2896 := (m.upC 55 1 [53, 51, 63] (by decide))
  have Z2897 := (m.upC 55 1 [53, 51, 39] (by decide))
  have Z2898 := (m.upC 55 1 [53, 51, 23] (by decide))
  have Z2899 := (m.upC 55 1 [53, 63, 39] (by decide))
  have Z2900 := (m.upC 55 1 [53, 63, 23] (by decide))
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
  have Z3292 := (m.upC 63 1 [62, 61, 55] (by decide))
  have Z3294 := (m.upC 63 1 [62, 61, 31] (by decide))
  have Z3299 := (m.upC 63 1 [62, 55, 31] (by decide))
  have Z3305 := (m.upC 63 1 [61, 55, 31] (by decide))
  have Z3311 := (m.lowC 63 1 [62, 61, 59, 55, 47] (by decide))
  have Z3315 := (m.lowC 63 1 [62, 59, 55, 47, 31] (by decide))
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
  have Z3355 := (m.bitC 3 3 (by decide))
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
  have Z3401 := (m.bitC 8 0 (by decide))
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
  have Z3477 := (m.bitC 16 0 (by decide))
  have Z3488 := (m.bitC 17 0 (by decide))
  have Z3489 := (m.bitC 17 1 (by decide))
  have Z3491 := (m.bitC 17 2 (by decide))
  have Z3495 := (m.bitC 17 4 (by decide))
  have Z3496 := (m.bitC 17 5 (by decide))
  have Z3498 := (m.bitC 18 0 (by decide))
  have Z3500 := (m.bitC 18 1 (by decide))
  have Z3501 := (m.bitC 18 2 (by decide))
  have Z3505 := (m.bitC 18 4 (by decide))
  have Z3506 := (m.bitC 18 5 (by decide))
  have Z3512 := (m.bitC 19 3 (by decide))
  have Z3517 := (m.bitC 20 0 (by decide))
  have Z3519 := (m.bitC 20 1 (by decide))
  have Z3521 := (m.bitC 20 2 (by decide))
  have Z3524 := (m.bitC 20 4 (by decide))
  have Z3528 := (m.bitC 21 1 (by decide))
  have Z3545 := (m.bitC 23 0 (by decide))
  have Z3546 := (m.bitC 23 1 (by decide))
  have Z3548 := (m.bitC 23 3 (by decide))
  have Z3550 := (m.bitC 23 4 (by decide))
  have Z3551 := (m.bitC 23 5 (by decide))
  have Z3564 := (m.bitC 25 1 (by decide))
  have Z3572 := (m.bitC 26 0 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3602 := (m.bitC 29 3 (by decide))
  have Z3603 := (m.bitC 29 4 (by decide))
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
  have Z3639 := (m.bitC 33 4 (by decide))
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
  have Z3742 := (m.bitC 45 0 (by decide))
  have Z3746 := (m.bitC 45 3 (by decide))
  have Z3749 := (m.bitC 45 5 (by decide))
  have Z3752 := (m.bitC 46 1 (by decide))
  have Z3753 := (m.bitC 46 2 (by decide))
  have Z3754 := (m.bitC 46 3 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3757 := (m.bitC 46 5 (by decide))
  have Z3760 := (m.bitC 47 2 (by decide))
  have Z3776 := (m.bitC 49 1 (by decide))
  have Z3784 := (m.bitC 50 0 (by decide))
  have Z3801 := (m.bitC 52 0 (by decide))
  have Z3810 := (m.bitC 53 0 (by decide))
  have Z3811 := (m.bitC 53 1 (by decide))
  have Z3816 := (m.bitC 53 4 (by decide))
  have Z3817 := (m.bitC 53 5 (by decide))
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
  have Z3865 := (m.bitC 60 0 (by decide))
  have Z3866 := (m.conC 0 (by decide))
  have Z3867 := (m.bitC 60 1 (by decide))
  have Z3868 := (m.conC 1 (by decide))
  have Z3870 := (m.bitC 60 3 (by decide))
  have Z3871 := (m.bitC 60 4 (by decide))
  have Z3872 := (m.bitC 60 5 (by decide))
  have Z3875 := (m.conC 7 (by decide))
  have Z3876 := (m.bitC 61 2 (by decide))
  have Z3881 := (m.conC 6 (by decide))
  have Z3883 := (m.bitC 62 2 (by decide))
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
  intro h48 h58 h59 h60 h61 h64 h81 h93 h97 h112 h122 h125 h188
  have u48 := posOk (f:=f) (i:=48) ((cell (p:=z) (x:=47) (s:=0) (by decide) (by decide)).mpr h48)
  have u58 := negOk (f:=f) (i:=58) (fun eq => h58 ((cell (p:=z) (x:=57) (s:=0) (by decide) (by decide)).mp eq))
  have u59 := negOk (f:=f) (i:=59) (fun eq => h59 ((cell (p:=z) (x:=58) (s:=0) (by decide) (by decide)).mp eq))
  have u60 := posOk (f:=f) (i:=60) ((cell (p:=z) (x:=59) (s:=0) (by decide) (by decide)).mpr h60)
  have u61 := posOk (f:=f) (i:=61) ((cell (p:=z) (x:=60) (s:=0) (by decide) (by decide)).mpr h61)
  have u64 := negOk (f:=f) (i:=64) (fun eq => h64 ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mp eq))
  have u81 := negOk (f:=f) (i:=81) (fun eq => h81 ((cell (p:=z) (x:=16) (s:=1) (by decide) (by decide)).mp eq))
  have u93 := negOk (f:=f) (i:=93) (fun eq => h93 ((cell (p:=z) (x:=28) (s:=1) (by decide) (by decide)).mp eq))
  have u97 := negOk (f:=f) (i:=97) (fun eq => h97 ((cell (p:=z) (x:=32) (s:=1) (by decide) (by decide)).mp eq))
  have u112 := negOk (f:=f) (i:=112) (fun eq => h112 ((cell (p:=z) (x:=47) (s:=1) (by decide) (by decide)).mp eq))
  have u122 := negOk (f:=f) (i:=122) (fun eq => h122 ((cell (p:=z) (x:=57) (s:=1) (by decide) (by decide)).mp eq))
  have u125 := negOk (f:=f) (i:=125) (fun eq => h125 ((cell (p:=z) (x:=60) (s:=1) (by decide) (by decide)).mp eq))
  have u188 := posOk (f:=f) (i:=188) ((endpointIff z 59 (by decide)).mpr h188)
  have u1 := Z1
  have u65 := Z2
  have u6 := Z247
  have u70 := Z248
  have u7 := Z281
  have u71 := Z282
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
  have u170 := (R Z3708 u207 207)
  have u171 := (R Z3716 u205 205)
  have u173 := (R Z3733 u205 205)
  have u176 := (R Z3760 u210 210)
  have u178 := (R Z3776 u207 207)
  have u179 := (R Z3784 u205 205)
  have u181 := (R Z3801 u205 205)
  have u184 := (R Z3828 u210 210)
  have good : Claims4 f s2176902 := ⟨⟨⟨⟨⟨⟨(R u1 Z5 1),Z2812,(R u1 Z5 1),(R u1 Z5 1)⟩,⟨Z868,Z3913,Z868,Z868⟩,Z1535,Z2222⟩,⟨⟨(R u71 (R Z314 u69 69) 71),(R u121 Z2942 121),(R u71 (R Z314 u69 69) 71),(R u71 (R Z314 u69 69) 71)⟩,⟨Z1005,(R Z3988 u93 93),Z1005,Z1005⟩,(R u1 Z1647 1),Z2372⟩,⟨⟨Z504,(R (R Z3316 u112 112) u124 124),Z504,Z504⟩,⟨Z1196,Z4062,Z1196,Z1196⟩,Z1835,(R Z2589 u122 122)⟩,⟨⟨(R u70 Z661 70),Z3602,(R u70 Z661 70),(R u70 Z661 70)⟩,⟨Z1381,Z4147,Z1381,Z1381⟩,(R u48 Z2013 48),(R Z2694 u124 124)⟩⟩,⟨⟨⟨(R u70 (R u65 Z66 65) 70),Z2837,(R u70 (R u65 Z66 65) 70),(R u70 (R u65 Z66 65) 70)⟩,⟨Z909,Z3931,Z909,Z909⟩,Z1560,Z2238⟩,⟨⟨(R u65 Z399 65),(R u61 (R u57 Z3117 57) 61),(R u65 Z399 65),(R u65 Z399 65)⟩,⟨(R u6 Z1076 6),Z4006,(R u6 Z1076 6),(R u6 Z1076 6)⟩,Z1733,(R u48 Z2392 48)⟩,⟨⟨Z532,Z3373,Z532,Z532⟩,⟨Z1286,(R Z4080 u93 93),Z1286,Z1286⟩,(R Z1875 u5 5),Z2627⟩,⟨⟨(R u7 Z697 7),Z3661,(R u7 Z697 7),(R u7 Z697 7)⟩,Z1404,(R u121 Z2096 121),(R Z2748 u125 125)⟩⟩,⟨⟨⟨Z164,Z2859,Z164,Z164⟩,⟨Z952,Z3950,Z952,Z952⟩,Z1595,(R (R Z2298 u41 41) u173 173)⟩,⟨⟨Z434,(R (R Z3206 u122 122) u125 125),Z434,Z434⟩,⟨(R u7 Z1116 7),Z4025,(R u7 Z1116 7),(R u7 Z1116 7)⟩,Z1763,(R Z2431 u112 112)⟩,⟨⟨Z569,Z3422,Z569,Z569⟩,⟨(R Z1317 u122 122),Z4100,(R Z1317 u122 122),(R Z1317 u122 122)⟩,(R u6 Z1924 6),Z2646⟩,⟨⟨Z739,Z3816,Z739,Z739⟩,(R u61 Z1443 61),Z2156,Z2768⟩⟩,⟨⟨⟨(R u70 Z277 70),Z2897,(R u70 Z277 70),(R u70 Z277 70)⟩,⟨Z986,Z3968,Z986,Z986⟩,Z1622,(R u48 Z2331 48)⟩,⟨⟨Z472,Z3254,Z472,Z472⟩,⟨Z1158,Z4043,Z1158,Z1158⟩,Z1804,Z2541⟩,⟨⟨(R Z602 u5 5),Z3495,(R Z602 u5 5),(R Z602 u5 5)⟩,⟨Z1359,Z4119,Z1359,Z1359⟩,(R u7 Z1968 7),(R u60 Z2662 60)⟩,⟨⟨(R Z791 u112 112),Z3897,(R Z791 u112 112),(R Z791 u112 112)⟩,Z1502,Z2200,Z2791⟩⟩⟩,⟨⟨⟨⟨(R u1 Z16 1),Z2817,(R u1 Z16 1),(R u1 Z16 1)⟩,⟨Z889,Z3917,Z889,Z889⟩,Z1539,(R u60 Z2226 60)⟩,⟨⟨(R u7 (R u6 Z318 6) 7),(R u121 Z3036 121),(R u7 (R u6 Z318 6) 7),(R u7 (R u6 Z318 6) 7)⟩,⟨(R Z1028 u5 5),Z3992,(R Z1028 u5 5),(R Z1028 u5 5)⟩,Z1696,(R Z2378 u112 112)⟩,⟨⟨Z512,Z3320,Z512,Z512⟩,⟨Z1204,Z4066,Z1204,Z1204⟩,Z1840,Z2594⟩,⟨⟨(R u70 Z670 70),Z3610,(R u70 Z670 70),(R u70 Z670 70)⟩,⟨Z1386,Z4152,Z1386,Z1386⟩,Z2023,(R Z2699 u124 124)⟩⟩,⟨⟨⟨(R u7 (R u1 Z89 1) 7),Z2841,(R u7 (R u1 Z89 1) 7),(R u7 (R u1 Z89 1) 7)⟩,⟨Z919,Z3937,Z919,Z919⟩,Z1569,(R u60 (R u48 Z2242 48) 60)⟩,⟨⟨(R u65 Z408 65),(R u61 (R u57 Z3124 57) 61),(R u65 Z408 65),(R u65 Z408 65)⟩,⟨(R u70 Z1089 70),Z4012,(R u70 Z1089 70),(R u70 Z1089 70)⟩,(R Z1743 u97 97),Z2399⟩,⟨⟨(R Z550 u140 140),Z3380,(R Z550 u140 140),(R Z550 u140 140)⟩,⟨(R (R (R Z1294 u25 25) u58 58) u154 154),(R Z4085 u93 93),(R (R (R Z1294 u25 25) u58 58) u154 154),(R (R (R Z1294 u25 25) u58 58) u154 154)⟩,Z1886,Z2632⟩,⟨⟨(R Z709 u143 143),Z3690,(R Z709 u143 143),(R Z709 u143 143)⟩,Z1412,(R u121 Z2109 121),Z2753⟩⟩,⟨⟨⟨Z190,Z2875,Z190,Z190⟩,⟨Z963,Z3954,Z963,Z963⟩,(R (R Z1610 u64 64) u160 160),Z2307⟩,⟨⟨Z443,Z3211,Z443,Z443⟩,⟨(R u7 Z1129 7),Z4030,(R u7 Z1129 7),(R u7 Z1129 7)⟩,Z1777,(R u48 Z2439 48)⟩,⟨⟨Z575,Z3430,Z575,Z575⟩,⟨(R Z1321 u122 122),Z4104,(R Z1321 u122 122),(R Z1321 u122 122)⟩,(R u70 Z1940 70),Z2650⟩,⟨⟨(R u48 Z749 48),Z3824,(R u48 Z749 48),(R u48 Z749 48)⟩,Z1483,Z2165,Z2777⟩⟩,⟨⟨⟨(R u7 Z296 7),Z2902,(R u7 Z296 7),(R u7 Z296 7)⟩,⟨Z992,Z3972,Z992,Z992⟩,Z1628,Z2336⟩,⟨⟨Z480,(R Z3258 u125 125),Z480,Z480⟩,⟨Z1172,Z4048,Z1172,Z1172⟩,(R Z1823 u164 164),(R (R (R Z2565 u49 49) u58 58) u178 178)⟩,⟨⟨Z613,Z3501,Z613,Z613⟩,⟨Z1368,Z4125,Z1368,Z1368⟩,(R u71 Z1988 71),Z2666⟩,⟨⟨Z845,Z3901,Z845,Z845⟩,Z1519,Z2204,Z2796⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),Z2824,(R u65 Z25 65),(R u65 Z25 65)⟩,⟨(R Z896 u81 81),Z3921,(R Z896 u81 81),(R Z896 u81 81)⟩,Z1544,(R u48 Z2230 48)⟩,⟨⟨(R u71 (R u70 Z344 70) 71),(R u121 Z3040 121),(R u71 (R u70 Z344 70) 71),(R u71 (R u70 Z344 70) 71)⟩,⟨(R (R (R Z1056 u69 69) u81 81) u93 93),Z3996,(R (R (R Z1056 u69 69) u81 81) u93 93),(R (R (R Z1056 u69 69) u81 81) u93 93)⟩,Z1704,(R u48 Z2383 48)⟩,⟨⟨Z521,Z3327,Z521,Z521⟩,⟨Z1213,Z4071,Z1213,Z1213⟩,Z1846,(R (R (R Z2618 u49 49) u59 59) u179 179)⟩,⟨⟨(R u70 Z677 70),Z3633,(R u70 Z677 70),(R u70 Z677 70)⟩,⟨(R u60 Z1390 60),Z4157,(R u60 Z1390 60),(R u60 Z1390 60)⟩,Z2038,Z2727⟩⟩,⟨⟨⟨(R u71 (R u65 Z115 65) 71),Z2846,(R u71 (R u65 Z115 65) 71),(R u71 (R u65 Z115 65) 71)⟩,⟨Z929,Z3942,Z929,Z929⟩,(R Z1581 u93 93),Z2258⟩,⟨⟨Z417,(R u61 Z3167 61),Z417,Z417⟩,⟨(R u70 Z1097 70),Z4016,(R u70 Z1097 70),(R u70 Z1097 70)⟩,Z1748,Z2420⟩,⟨⟨Z554,Z3386,Z554,Z554⟩,⟨Z1298,Z4090,Z1298,Z1298⟩,Z1905,Z2638⟩,⟨⟨(R u71 Z721 71),Z3749,(R u71 Z721 71),(R u71 Z721 71)⟩,(R Z1423 u124 124),(R (R (R Z2138 u41 41) u58 58) u170 170),Z2757⟩⟩,⟨⟨⟨(R u6 Z263 6),(R (R Z2884 u64 64) u184 184),(R u6 Z263 6),(R u6 Z263 6)⟩,⟨(R Z976 u148 148),Z3958,(R Z976 u148 148),(R Z976 u148 148)⟩,Z1614,Z2320⟩,⟨⟨Z454,Z3231,Z454,Z454⟩,⟨(R u71 Z1144 71),(R Z4034 u93 93),(R u71 Z1144 71),(R u71 Z1144 71)⟩,(R Z1794 u97 97),(R (R (R u48 Z2458 48) u64 64) u176 176)⟩,⟨⟨Z579,Z3446,Z579,Z579⟩,⟨(R (R (R Z1345 u25 25) u59 59) u155 155),Z4109,(R (R (R Z1345 u25 25) u59 59) u155 155),(R (R (R Z1345 u25 25) u59 59) u155 155)⟩,(R u70 Z1947 70),Z2654⟩,⟨⟨(R u48 Z758 48),Z3866,(R u48 Z758 48),(R u48 Z758 48)⟩,Z1487,(R Z2169 u122 122),Z2782⟩⟩,⟨⟨⟨(R u71 Z302 71),Z2907,(R u71 Z302 71),(R u71 Z302 71)⟩,⟨Z997,Z3978,Z997,Z997⟩,Z1633,(R u48 Z2343 48)⟩,⟨⟨Z487,Z3262,Z487,Z487⟩,⟨Z1181,Z4052,Z1181,Z1181⟩,Z1827,Z2570⟩,⟨⟨Z633,Z3519,Z633,Z633⟩,⟨Z1372,Z4130,Z1372,Z1372⟩,(R u71 Z1997 71),Z2677⟩,⟨⟨Z850,Z3905,Z850,Z850⟩,Z1525,Z2211,Z2804⟩⟩⟩,⟨⟨⟨⟨(R u6 (R u1 Z40 1) 6),Z2833,(R u6 (R u1 Z40 1) 6),(R u6 (R u1 Z40 1) 6)⟩,⟨Z902,Z3927,Z902,Z902⟩,Z1552,(R u48 Z2234 48)⟩,⟨⟨(R u1 Z373 1),(R u61 (R u57 Z3110 57) 61),(R u1 Z373 1),(R u1 Z373 1)⟩,⟨(R u6 Z1069 6),Z4002,(R u6 Z1069 6),(R u6 Z1069 6)⟩,Z1715,(R u48 Z2387 48)⟩,⟨⟨Z527,Z3353,Z527,Z527⟩,⟨(R u121 Z1252 121),Z4076,(R u121 Z1252 121),(R u121 Z1252 121)⟩,Z1850,Z2623⟩,⟨⟨(R u7 Z688 7),Z3642,(R u7 Z688 7),(R u7 Z688 7)⟩,⟨(R u60 Z1394 60),Z4163,(R u60 Z1394 60),(R u60 Z1394 60)⟩,(R Z2061 u112 112),Z2738⟩⟩,⟨⟨⟨Z141,Z2855,Z141,Z141⟩,⟨(R Z945 u81 81),Z3946,(R Z945 u81 81),(R Z945 u81 81)⟩,(R Z1586 u93 93),(R (R Z2274 u112 112) u124 124)⟩,⟨⟨Z427,Z3199,Z427,Z427⟩,⟨(R u70 Z1103 70),Z4020,(R u70 Z1103 70),(R u70 Z1103 70)⟩,Z1754,Z2425⟩,⟨⟨Z562,Z3413,Z562,Z562⟩,⟨Z1306,Z4095,Z1306,Z1306⟩,(R u6 Z1918 6),Z2642⟩,⟨⟨(R u71 Z729 71),Z3756,(R u71 Z729 71),(R u71 Z729 71)⟩,(R Z1427 u124 124),Z2144,Z2764⟩⟩,⟨⟨⟨(R u70 Z273 70),Z2889,(R u70 Z273 70),(R u70 Z273 70)⟩,⟨Z980,Z3962,Z980,Z980⟩,Z1618,(R Z2327 u125 125)⟩,⟨⟨Z463,Z3244,Z463,Z463⟩,⟨(R u71 Z1152 71),Z4038,(R u71 Z1152 71),(R u71 Z1152 71)⟩,Z1799,(R u121 Z2516 121)⟩,⟨⟨Z586,Z3472,Z586,Z586⟩,⟨Z1349,Z4114,Z1349,Z1349⟩,Z1952,(R u60 Z2658 60)⟩,⟨⟨Z777,Z3871,Z777,Z777⟩,Z1494,(R (R (R Z2193 u41 41) u59 59) u171 171),Z2786⟩⟩,⟨⟨⟨(R u71 Z310 71),Z2911,(R u71 Z310 71),(R u71 Z310 71)⟩,⟨Z1001,Z3984,Z1001,Z1001⟩,Z1637,Z2361⟩,⟨⟨Z496,Z3299,Z496,Z496⟩,⟨Z1190,Z4057,Z1190,Z1190⟩,Z1831,Z2580⟩,⟨⟨(R u6 Z648 6),Z3546,(R u6 Z648 6),(R u6 Z648 6)⟩,⟨Z1376,Z4135,Z1376,Z1376⟩,(R u71 Z2003 71),Z2685⟩,⟨⟨Z858,Z3909,Z858,Z858⟩,(R Z1530 u93 93),Z2218,Z2808⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z6 1),Z2813,(R u1 Z6 1),(R u1 Z6 1)⟩,⟨Z882,Z3914,Z882,Z882⟩,Z1536,Z2223⟩,⟨⟨Z315,(R u121 Z2943 121),Z315,Z315⟩,⟨Z1009,Z3989,Z1009,Z1009⟩,(R (R (R Z1661 u41 41) u49 49) u161 161),Z2374⟩,⟨⟨Z506,Z3317,Z506,Z506⟩,⟨Z1198,(R Z4063 u93 93),Z1198,Z1198⟩,Z1836,(R Z2591 u122 122)⟩,⟨⟨(R u70 Z664 70),Z3603,(R u70 Z664 70),(R u70 Z664 70)⟩,⟨(R u60 Z1382 60),Z4148,(R u60 Z1382 60),(R u60 Z1382 60)⟩,(R u48 Z2016 48),(R Z2695 u124 124)⟩⟩,⟨⟨⟨(R u70 (R u65 Z67 65) 70),Z2838,(R u70 (R u65 Z67 65) 70),(R u70 (R u65 Z67 65) 70)⟩,⟨Z911,Z3932,Z911,Z911⟩,Z1565,(R u60 Z2239 60)⟩,⟨⟨(R u65 Z402 65),(R u61 (R u57 Z3118 57) 61),(R u65 Z402 65),(R u65 Z402 65)⟩,⟨(R u6 Z1077 6),Z4007,(R u6 Z1077 6),(R u6 Z1077 6)⟩,Z1736,Z2393⟩,⟨⟨Z534,Z3375,Z534,Z534⟩,⟨(R (R (R Z1291 u25 25) u58 58) u154 154),(R Z4081 u93 93),(R (R (R Z1291 u25 25) u58 58) u154 154),(R (R (R Z1291 u25 25) u58 58) u154 154)⟩,(R Z1876 u5 5),Z2628⟩,⟨⟨(R u7 Z703 7),Z3663,(R u7 Z703 7),(R u7 Z703 7)⟩,Z1406,(R u121 Z2100 121),(R Z2750 u125 125)⟩⟩,⟨⟨⟨Z187,Z2862,Z187,Z187⟩,⟨Z954,(R Z3951 u93 93),Z954,Z954⟩,Z1601,Z2303⟩,⟨⟨Z437,(R (R Z3207 u122 122) u125 125),Z437,Z437⟩,⟨(R u7 Z1118 7),Z4026,(R u7 Z1118 7),(R u7 Z1118 7)⟩,Z1768,(R Z2432 u112 112)⟩,⟨⟨Z570,Z3424,Z570,Z570⟩,⟨(R Z1318 u122 122),Z4101,(R Z1318 u122 122),(R Z1318 u122 122)⟩,(R u6 Z1925 6),Z2647⟩,⟨⟨(R u48 Z743 48),Z3817,(R u48 Z743 48),(R u48 Z743 48)⟩,(R (R Z1449 u25 25) u157 157),Z2158,Z2770⟩⟩,⟨⟨⟨(R u70 Z278 70),Z2898,(R u70 Z278 70),(R u70 Z278 70)⟩,⟨Z987,Z3969,Z987,Z987⟩,Z1623,(R u48 Z2332 48)⟩,⟨⟨Z474,Z3255,Z474,Z474⟩,⟨Z1163,Z4044,Z1163,Z1163⟩,Z1806,Z2560⟩,⟨⟨(R Z604 u5 5),Z3496,(R Z604 u5 5),(R Z604 u5 5)⟩,⟨Z1360,Z4121,Z1360,Z1360⟩,(R u7 Z1976 7),Z2663⟩,⟨⟨(R u1 Z795 1),Z3898,(R u1 Z795 1),(R u1 Z795 1)⟩,Z1505,Z2201,Z2792⟩⟩⟩,⟨⟨⟨⟨(R u1 Z17 1),Z2818,(R u1 Z17 1),(R u1 Z17 1)⟩,⟨(R Z892 u81 81),Z3918,(R Z892 u81 81),(R Z892 u81 81)⟩,Z1540,Z2227⟩,⟨⟨(R u7 (R u6 Z319 6) 7),(R u121 Z3037 121),(R u7 (R u6 Z319 6) 7),(R u7 (R u6 Z319 6) 7)⟩,⟨Z1034,Z3993,Z1034,Z1034⟩,Z1698,(R Z2379 u112 112)⟩,⟨⟨Z513,Z3321,Z513,Z513⟩,⟨Z1207,Z4067,Z1207,Z1207⟩,Z1841,Z2613⟩,⟨⟨(R u70 Z673 70),Z3611,(R u70 Z673 70),(R u70 Z673 70)⟩,⟨Z1387,Z4153,Z1387,Z1387⟩,(R u48 Z2025 48),Z2700⟩⟩,⟨⟨⟨(R u7 (R u1 Z99 1) 7),Z2843,(R u7 (R u1 Z99 1) 7),(R u7 (R u1 Z99 1) 7)⟩,⟨Z921,Z3938,Z921,Z921⟩,Z1570,(R u60 Z2243 60)⟩,⟨⟨(R u65 Z409 65),(R u61 Z3129 61),(R u65 Z409 65),(R u65 Z409 65)⟩,⟨(R u70 Z1091 70),Z4013,(R u70 Z1091 70),(R u70 Z1091 70)⟩,(R Z1744 u97 97),Z2401⟩,⟨⟨(R Z551 u140 140),Z3382,(R Z551 u140 140),(R Z551 u140 140)⟩,⟨(R (R Z1295 u58 58) u154 154),(R Z4086 u93 93),(R (R Z1295 u58 58) u154 154),(R (R Z1295 u58 58) u154 154)⟩,Z1892,Z2633⟩,⟨⟨(R u71 Z714 71),Z3696,(R u71 Z714 71),(R u71 Z714 71)⟩,Z1413,(R Z2112 u97 97),Z2754⟩⟩,⟨⟨⟨(R u6 Z259 6),(R (R Z2880 u64 64) u184 184),(R u6 Z259 6),(R u6 Z259 6)⟩,⟨Z964,Z3955,Z964,Z964⟩,(R (R Z1611 u64 64) u160 160),Z2311⟩,⟨⟨Z450,(R u61 Z3225 61),Z450,Z450⟩,⟨(R u7 Z1130 7),Z4031,(R u7 Z1130 7),(R u7 Z1130 7)⟩,Z1778,(R u48 Z2444 48)⟩,⟨⟨Z576,Z3441,Z576,Z576⟩,⟨Z1322,Z4106,Z1322,Z1322⟩,(R u70 Z1941 70),Z2651⟩,⟨⟨Z751,Z3825,Z751,Z751⟩,Z1484,(R Z2166 u122 122),Z2778⟩⟩,⟨⟨⟨(R u7 Z297 7),Z2903,(R u7 Z297 7),(R u7 Z297 7)⟩,⟨Z993,Z3975,Z993,Z993⟩,Z1629,(R u48 Z2340 48)⟩,⟨⟨Z481,(R Z3259 u125 125),Z481,Z481⟩,⟨Z1174,(R Z4049 u93 93),Z1174,Z1174⟩,(R Z1824 u164 164),(R (R (R Z2566 u49 49) u58 58) u178 178)⟩,⟨⟨Z619,Z3505,Z619,Z619⟩,⟨Z1369,Z4126,Z1369,Z1369⟩,(R u71 Z1991 71),(R u60 Z2667 60)⟩,⟨⟨Z846,Z3902,Z846,Z846⟩,Z1520,Z2205,Z2797⟩⟩⟩,⟨⟨⟨⟨(R (R (R (R u65 Z34 65) u69 69) u81 81) u97 97),Z2829,(R (R (R (R u65 Z34 65) u69 69) u81 81) u97 97),(R (R (R (R u65 Z34 65) u69 69) u81 81) u97 97)⟩,⟨Z898,Z3922,Z898,Z898⟩,Z1545,(R u60 Z2231 60)⟩,⟨⟨(R u71 (R u70 Z345 70) 71),(R u121 Z3041 121),(R u71 (R u70 Z345 70) 71),(R u71 (R u70 Z345 70) 71)⟩,⟨Z1057,Z3997,Z1057,Z1057⟩,Z1705,(R u48 Z2384 48)⟩,⟨⟨Z522,Z3328,Z522,Z522⟩,⟨Z1214,Z4072,Z1214,Z1214⟩,Z1847,(R (R Z2619 u59 59) u179 179)⟩,⟨⟨(R u70 Z679 70),Z3635,(R u70 Z679 70),(R u70 Z679 70)⟩,⟨(R u60 Z1391 60),Z4158,(R u60 Z1391 60),(R u60 Z1391 60)⟩,Z2043,Z2729⟩⟩,⟨⟨⟨(R u71 (R u65 Z125 65) 71),Z2847,(R u71 (R u65 Z125 65) 71),(R u71 (R u65 Z125 65) 71)⟩,⟨Z931,Z3943,Z931,Z931⟩,(R Z1582 u93 93),Z2264⟩,⟨⟨Z421,Z3178,Z421,Z421⟩,⟨(R u70 Z1099 70),Z4017,(R u70 Z1099 70),(R u70 Z1099 70)⟩,Z1749,Z2421⟩,⟨⟨Z555,Z3388,Z555,Z555⟩,⟨Z1300,Z4091,Z1300,Z1300⟩,(R u6 Z1909 6),Z2639⟩,⟨⟨(R u71 Z723 71),Z3752,(R u71 Z723 71),(R u71 Z723 71)⟩,(R Z1424 u124 124),(R (R (R Z2140 u41 41) u58 58) u170 170),Z2758⟩⟩,⟨⟨⟨(R u6 (R Z264 u5 5) 6),(R (R Z2885 u64 64) u184 184),(R u6 (R Z264 u5 5) 6),(R u6 (R Z264 u5 5) 6)⟩,⟨(R Z977 u148 148),Z3959,(R Z977 u148 148),(R Z977 u148 148)⟩,Z1615,(R Z2323 u125 125)⟩,⟨⟨Z457,(R (R (R Z3236 u59 59) u64 64) u191 191),Z457,Z457⟩,⟨(R u71 Z1146 71),Z4035,(R u71 Z1146 71),(R u71 Z1146 71)⟩,(R Z1795 u97 97),(R (R (R u48 Z2459 48) u64 64) u176 176)⟩,⟨⟨Z580,Z3469,Z580,Z580⟩,⟨(R (R (R Z1346 u25 25) u59 59) u155 155),Z4111,(R (R (R Z1346 u25 25) u59 59) u155 155),(R (R (R Z1346 u25 25) u59 59) u155 155)⟩,(R u70 Z1949 70),(R u60 Z2655 60)⟩,⟨⟨Z760,Z3867,Z760,Z760⟩,Z1488,Z2170,Z2783⟩⟩,⟨⟨⟨(R u71 Z303 71),Z2908,(R u71 Z303 71),(R u71 Z303 71)⟩,⟨Z998,Z3980,Z998,Z998⟩,Z1634,(R u48 Z2345 48)⟩,⟨⟨Z490,(R Z3263 u125 125),Z490,Z490⟩,⟨Z1184,Z4053,Z1184,Z1184⟩,Z1828,Z2571⟩,⟨⟨(R u6 Z638 6),Z3521,(R u6 Z638 6),(R u6 Z638 6)⟩,⟨Z1373,Z4131,Z1373,Z1373⟩,(R u71 Z1999 71),Z2679⟩,⟨⟨Z852,Z3906,Z852,Z852⟩,Z1526,Z2214,Z2805⟩⟩⟩,⟨⟨⟨⟨(R u6 (R u1 Z41 1) 6),Z2834,(R u6 (R u1 Z41 1) 6),(R u6 (R u1 Z41 1) 6)⟩,⟨Z903,Z3928,Z903,Z903⟩,Z1553,(R u60 (R u48 Z2235 48) 60)⟩,⟨⟨(R u1 Z379 1),(R u61 (R u57 Z3111 57) 61),(R u1 Z379 1),(R u1 Z379 1)⟩,⟨(R u6 Z1071 6),Z4003,(R u6 Z1071 6),(R u6 Z1071 6)⟩,Z1716,(R u48 Z2388 48)⟩,⟨⟨Z528,Z3355,Z528,Z528⟩,⟨(R u121 Z1258 121),(R Z4077 u93 93),(R u121 Z1258 121),(R u121 Z1258 121)⟩,Z1851,Z2624⟩,⟨⟨(R u7 Z691 7),Z3644,(R u7 Z691 7),(R u7 Z691 7)⟩,⟨(R u60 Z1395 60),Z4164,(R u60 Z1395 60),(R u60 Z1395 60)⟩,(R Z2062 u112 112),Z2742⟩⟩,⟨⟨⟨Z161,Z2856,Z161,Z161⟩,⟨(R Z947 u81 81),Z3947,(R Z947 u81 81),(R Z947 u81 81)⟩,Z1587,(R (R Z2275 u112 112) u124 124)⟩,⟨⟨Z428,Z3200,Z428,Z428⟩,⟨Z1105,Z4021,Z1105,Z1105⟩,Z1757,Z2427⟩,⟨⟨Z563,Z3415,Z563,Z563⟩,⟨Z1307,Z4096,Z1307,Z1307⟩,(R u6 Z1920 6),Z2643⟩,⟨⟨(R u71 Z730 71),Z3757,(R u71 Z730 71),(R u71 Z730 71)⟩,Z1431,Z2148,Z2765⟩⟩,⟨⟨⟨(R u70 Z274 70),Z2890,(R u70 Z274 70),(R u70 Z274 70)⟩,⟨Z981,Z3965,Z981,Z981⟩,Z1619,(R Z2328 u125 125)⟩,⟨⟨Z466,Z3245,Z466,Z466⟩,⟨(R u71 Z1153 71),Z4039,(R u71 Z1153 71),(R u71 Z1153 71)⟩,Z1800,(R u121 Z2519 121)⟩,⟨⟨Z592,Z3488,Z592,Z592⟩,⟨Z1353,Z4116,Z1353,Z1353⟩,Z1958,Z2659⟩,⟨⟨(R Z787 u112 112),Z3872,(R Z787 u112 112),(R Z787 u112 112)⟩,Z1496,(R (R (R Z2194 u41 41) u59 59) u171 171),Z2787⟩⟩,⟨⟨⟨(R u71 Z311 71),(R u121 Z2936 121),(R u71 Z311 71),(R u71 Z311 71)⟩,⟨Z1002,Z3985,Z1002,Z1002⟩,Z1638,Z2362⟩,⟨⟨Z500,Z3305,Z500,Z500⟩,⟨Z1191,Z4058,Z1191,Z1191⟩,Z1832,Z2583⟩,⟨⟨(R u6 Z650 6),Z3548,(R u6 Z650 6),(R u6 Z650 6)⟩,⟨Z1378,Z4136,Z1378,Z1378⟩,(R u71 Z2004 71),Z2686⟩,⟨⟨Z860,Z3910,Z860,Z860⟩,(R Z1531 u93 93),Z2219,Z2809⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z7 1),Z2814,(R u1 Z7 1),(R u1 Z7 1)⟩,⟨Z884,Z3915,Z884,Z884⟩,Z1537,(R u48 Z2224 48)⟩,⟨⟨(R u7 (R u6 Z316 6) 7),(R u121 Z2944 121),(R u7 (R u6 Z316 6) 7),(R u7 (R u6 Z316 6) 7)⟩,⟨Z1013,Z3990,Z1013,Z1013⟩,Z1693,(R Z2376 u112 112)⟩,⟨⟨Z507,Z3318,Z507,Z507⟩,⟨Z1200,Z4064,Z1200,Z1200⟩,Z1837,(R Z2592 u122 122)⟩,⟨⟨(R u70 Z667 70),Z3608,(R u70 Z667 70),(R u70 Z667 70)⟩,⟨(R u60 Z1384 60),Z4149,(R u60 Z1384 60),(R u60 Z1384 60)⟩,(R u48 Z2019 48),(R Z2697 u124 124)⟩⟩,⟨⟨⟨(R u70 (R u65 Z68 65) 70),Z2839,(R u70 (R u65 Z68 65) 70),(R u70 (R u65 Z68 65) 70)⟩,⟨Z913,Z3935,Z913,Z913⟩,Z1566,(R u60 (R u48 Z2240 48) 60)⟩,⟨⟨(R u65 Z403 65),(R u61 (R u57 Z3122 57) 61),(R u65 Z403 65),(R u65 Z403 65)⟩,⟨(R Z1079 u150 150),Z4008,(R Z1079 u150 150),(R Z1079 u150 150)⟩,(R Z1741 u97 97),Z2394⟩,⟨⟨Z538,Z3376,Z538,Z538⟩,⟨(R (R (R Z1292 u25 25) u58 58) u154 154),(R Z4083 u93 93),(R (R (R Z1292 u25 25) u58 58) u154 154),(R (R (R Z1292 u25 25) u58 58) u154 154)⟩,Z1880,Z2629⟩,⟨⟨(R u7 Z704 7),Z3670,(R u7 Z704 7),(R u7 Z704 7)⟩,Z1407,(R u121 Z2102 121),(R Z2751 u125 125)⟩⟩,⟨⟨⟨Z188,Z2863,Z188,Z188⟩,⟨Z957,(R Z3952 u93 93),Z957,Z957⟩,(R Z1608 u160 160),Z2304⟩,⟨⟨Z440,(R Z3208 u125 125),Z440,Z440⟩,⟨(R u7 Z1120 7),Z4027,(R u7 Z1120 7),(R u7 Z1120 7)⟩,Z1769,(R Z2433 u112 112)⟩,⟨⟨Z573,Z3425,Z573,Z573⟩,⟨(R Z1319 u122 122),Z4102,(R Z1319 u122 122),(R Z1319 u122 122)⟩,(R u70 Z1935 70),Z2648⟩,⟨⟨Z745,Z3820,Z745,Z745⟩,Z1481,Z2161,Z2771⟩⟩,⟨⟨⟨(R u70 Z279 70),Z2899,(R u70 Z279 70),(R u70 Z279 70)⟩,⟨Z988,Z3970,Z988,Z988⟩,Z1626,(R u48 Z2333 48)⟩,⟨⟨Z477,Z3256,Z477,Z477⟩,⟨Z1168,Z4046,Z1168,Z1168⟩,Z1812,(R (R (R Z2562 u49 49) u58 58) u178 178)⟩,⟨⟨Z607,Z3498,Z607,Z607⟩,⟨Z1362,Z4122,Z1362,Z1362⟩,(R u7 Z1977 7),(R u60 Z2664 60)⟩,⟨⟨(R u1 Z798 1),Z3899,(R u1 Z798 1),(R u1 Z798 1)⟩,Z1506,Z2202,Z2793⟩⟩⟩,⟨⟨⟨⟨(R (R u1 Z18 1) u5 5),Z2819,(R (R u1 Z18 1) u5 5),(R (R u1 Z18 1) u5 5)⟩,⟨(R Z894 u81 81),Z3919,(R Z894 u81 81),(R Z894 u81 81)⟩,Z1541,(R u48 Z2228 48)⟩,⟨⟨(R u71 (R u70 Z342 70) 71),(R u121 Z3038 121),(R u71 (R u70 Z342 70) 71),(R u71 (R u70 Z342 70) 71)⟩,⟨(R (R (R Z1051 u69 69) u81 81) u93 93),Z3994,(R (R (R Z1051 u69 69) u81 81) u93 93),(R (R (R Z1051 u69 69) u81 81) u93 93)⟩,Z1699,(R Z2381 u112 112)⟩,⟨⟨Z516,Z3322,Z516,Z516⟩,⟨Z1210,Z4068,Z1210,Z1210⟩,Z1842,(R (R (R Z2615 u49 49) u59 59) u179 179)⟩,⟨⟨(R u70 Z674 70),Z3613,(R u70 Z674 70),(R u70 Z674 70)⟩,⟨(R u60 Z1388 60),Z4154,(R u60 Z1388 60),(R u60 Z1388 60)⟩,(R u48 Z2028 48),Z2703⟩⟩,⟨⟨⟨(R u7 (R u1 Z100 1) 7),Z2844,(R u7 (R u1 Z100 1) 7),(R u7 (R u1 Z100 1) 7)⟩,⟨Z923,Z3940,Z923,Z923⟩,Z1578,Z2251⟩,⟨⟨(R u65 Z411 65),Z3158,(R u65 Z411 65),(R u65 Z411 65)⟩,⟨(R u70 Z1093 70),Z4014,(R u70 Z1093 70),(R u70 Z1093 70)⟩,Z1745,Z2408⟩,⟨⟨(R Z552 u140 140),Z3384,(R Z552 u140 140),(R Z552 u140 140)⟩,⟨Z1296,(R Z4088 u93 93),Z1296,Z1296⟩,(R (R Z1900 u69 69) u97 97),Z2636⟩,⟨⟨(R u71 Z717 71),Z3742,(R u71 Z717 71),(R u71 Z717 71)⟩,Z1415,Z2117,Z2755⟩⟩,⟨⟨⟨(R u6 Z261 6),(R (R Z2881 u64 64) u184 184),(R u6 Z261 6),(R u6 Z261 6)⟩,⟨(R Z973 u148 148),Z3956,(R Z973 u148 148),(R Z973 u148 148)⟩,(R (R Z1612 u64 64) u160 160),Z2313⟩,⟨⟨Z451,(R u61 Z3226 61),Z451,Z451⟩,⟨(R u71 Z1139 71),Z4032,(R u71 Z1139 71),(R u71 Z1139 71)⟩,Z1780,(R u48 Z2450 48)⟩,⟨⟨Z577,Z3443,Z577,Z577⟩,⟨Z1339,Z4107,Z1339,Z1339⟩,(R u70 Z1944 70),(R u60 Z2652 60)⟩,⟨⟨(R u48 Z752 48),Z3854,(R u48 Z752 48),(R u48 Z752 48)⟩,Z1485,(R Z2167 u122 122),Z2780⟩⟩,⟨⟨⟨(R u7 (R Z298 u5 5) 7),Z2904,(R u7 (R Z298 u5 5) 7),(R u7 (R Z298 u5 5) 7)⟩,⟨Z995,Z3976,Z995,Z995⟩,Z1631,(R u48 Z2341 48)⟩,⟨⟨Z484,(R Z3260 u125 125),Z484,Z484⟩,⟨Z1176,Z4050,Z1176,Z1176⟩,(R Z1825 u164 164),(R (R Z2567 u58 58) u178 178)⟩,⟨⟨(R (R Z627 u69 69) u93 93),Z3506,(R (R Z627 u69 69) u93 93),(R (R Z627 u69 69) u93 93)⟩,⟨Z1370,Z4127,Z1370,Z1370⟩,(R u71 Z1993 71),Z2674⟩,⟨⟨Z847,Z3903,Z847,Z847⟩,Z1522,Z2206,Z2802⟩⟩⟩,⟨⟨⟨⟨Z35,Z2830,Z35,Z35⟩,⟨Z899,Z3925,Z899,Z899⟩,Z1546,Z2232⟩,⟨⟨Z368,(R Z3050 u124 124),Z368,Z368⟩,⟨(R u6 Z1060 6),Z3998,(R u6 Z1060 6),(R u6 Z1060 6)⟩,Z1707,(R u48 Z2385 48)⟩,⟨⟨Z525,Z3351,Z525,Z525⟩,⟨Z1215,Z4073,Z1215,Z1215⟩,Z1848,(R (R (R Z2620 u49 49) u59 59) u179 179)⟩,⟨⟨Z682,Z3639,Z682,Z682⟩,⟨Z1392,Z4160,Z1392,Z1392⟩,Z2049,Z2732⟩⟩,⟨⟨⟨(R u71 (R u65 Z126 65) 71),Z2849,(R u71 (R u65 Z126 65) 71),(R u71 (R u65 Z126 65) 71)⟩,⟨Z933,Z3944,Z933,Z933⟩,(R Z1583 u93 93),(R (R Z2270 u112 112) u124 124)⟩,⟨⟨Z424,(R (R (R Z3184 u58 58) u64 64) u190 190),Z424,Z424⟩,⟨(R u70 Z1100 70),(R Z4018 u93 93),(R u70 Z1100 70),(R u70 Z1100 70)⟩,Z1751,Z2422⟩,⟨⟨Z557,Z3390,Z557,Z557⟩,⟨Z1301,Z4092,Z1301,Z1301⟩,(R u6 Z1912 6),Z2640⟩,⟨⟨(R u71 Z726 71),Z3753,(R u71 Z726 71),(R u71 Z726 71)⟩,(R Z1425 u124 124),(R (R (R Z2141 u41 41) u58 58) u170 170),Z2759⟩⟩,⟨⟨⟨(R u70 Z271 70),Z2886,(R u70 Z271 70),(R u70 Z271 70)⟩,⟨Z978,Z3960,Z978,Z978⟩,Z1616,(R Z2325 u125 125)⟩,⟨⟨Z459,Z3242,Z459,Z459⟩,⟨(R u71 Z1148 71),Z4036,(R u71 Z1148 71),(R u71 Z1148 71)⟩,(R Z1796 u97 97),(R (R (R u48 Z2460 48) u64 64) u176 176)⟩,⟨⟨Z581,Z3470,Z581,Z581⟩,⟨(R (R Z1347 u59 59) u155 155),Z4112,(R (R Z1347 u59 59) u155 155),(R (R Z1347 u59 59) u155 155)⟩,(R u70 Z1950 70),(R u60 Z2656 60)⟩,⟨⟨Z768,Z3868,Z768,Z768⟩,Z1492,Z2188,Z2784⟩⟩,⟨⟨⟨(R u71 Z308 71),Z2909,(R u71 Z308 71),(R u71 Z308 71)⟩,⟨Z999,Z3982,Z999,Z999⟩,Z1635,Z2354⟩,⟨⟨Z493,Z3292,Z493,Z493⟩,⟨Z1186,Z4054,Z1186,Z1186⟩,Z1829,Z2573⟩,⟨⟨(R u6 Z644 6),Z3524,(R u6 Z644 6),(R u6 Z644 6)⟩,⟨Z1374,Z4133,Z1374,Z1374⟩,(R u71 Z2000 71),Z2680⟩,⟨⟨Z854,Z3907,Z854,Z854⟩,(R Z1528 u93 93),Z2216,Z2806⟩⟩⟩,⟨⟨⟨⟨(R u6 (R u1 Z42 1) 6),Z2835,(R u6 (R u1 Z42 1) 6),(R u6 (R u1 Z42 1) 6)⟩,⟨Z905,Z3929,Z905,Z905⟩,Z1555,(R u48 Z2236 48)⟩,⟨⟨(R (R (R Z391 u25 25) u41 41) u137 137),(R u61 (R u57 Z3112 57) 61),(R (R (R Z391 u25 25) u41 41) u137 137),(R (R (R Z391 u25 25) u41 41) u137 137)⟩,⟨(R u6 Z1073 6),Z4004,(R u6 Z1073 6),(R u6 Z1073 6)⟩,Z1730,(R u48 Z2389 48)⟩,⟨⟨Z529,Z3359,Z529,Z529⟩,⟨(R (R Z1263 u81 81) u93 93),(R Z4078 u93 93),(R (R Z1263 u81 81) u93 93),(R (R Z1263 u81 81) u93 93)⟩,Z1852,Z2625⟩,⟨⟨(R u7 Z694 7),Z3645,(R u7 Z694 7),(R u7 Z694 7)⟩,⟨Z1402,Z4167,Z1402,Z1402⟩,(R Z2063 u112 112),Z2745⟩⟩,⟨⟨⟨Z162,Z2857,Z162,Z162⟩,⟨(R Z950 u81 81),Z3948,(R Z950 u81 81),(R Z950 u81 81)⟩,Z1589,Z2276⟩,⟨⟨Z431,Z3204,Z431,Z431⟩,⟨Z1110,Z4022,Z1110,Z1110⟩,Z1758,(R Z2429 u112 112)⟩,⟨⟨Z564,Z3417,Z564,Z564⟩,⟨Z1312,Z4097,Z1312,Z1312⟩,(R u6 Z1921 6),Z2644⟩,⟨⟨(R u71 Z732 71),Z3810,(R u71 Z732 71),(R u71 Z732 71)⟩,(R u61 Z1432 61),Z2150,Z2766⟩⟩,⟨⟨⟨(R u70 Z275 70),Z2891,(R u70 Z275 70),(R u70 Z275 70)⟩,⟨Z982,Z3966,Z982,Z982⟩,Z1620,Z2329⟩,⟨⟨Z468,Z3246,Z468,Z468⟩,⟨(R u71 Z1155 71),Z4041,(R u71 Z1155 71),(R u71 Z1155 71)⟩,Z1801,(R u121 Z2525 121)⟩,⟨⟨Z599,Z3489,Z599,Z599⟩,⟨Z1354,Z4117,Z1354,Z1354⟩,(R u7 Z1965 7),Z2660⟩,⟨⟨(R Z789 u112 112),Z3895,(R Z789 u112 112),(R Z789 u112 112)⟩,Z1497,(R (R Z2195 u59 59) u171 171),Z2788⟩⟩,⟨⟨⟨(R u71 Z312 71),(R u121 Z2937 121),(R u71 Z312 71),(R u71 Z312 71)⟩,⟨Z1003,Z3986,Z1003,Z1003⟩,Z1639,Z2363⟩,⟨⟨Z501,(R (R Z3311 u112 112) u124 124),Z501,Z501⟩,⟨Z1193,Z4059,Z1193,Z1193⟩,Z1833,Z2586⟩,⟨⟨(R u6 Z651 6),Z3550,(R u6 Z651 6),(R u6 Z651 6)⟩,⟨(R u60 Z1379 60),Z4138,(R u60 Z1379 60),(R u60 Z1379 60)⟩,Z2005,Z2689⟩,⟨⟨Z863,(R Z3911 u93 93),Z863,Z863⟩,(R Z1532 u93 93),Z2220,Z2810⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z15 1),Z2815,(R u1 Z15 1),(R u1 Z15 1)⟩,⟨Z886,Z3916,Z886,Z886⟩,Z1538,Z2225⟩,⟨⟨(R u7 (R u6 Z317 6) 7),(R (R (R u121 Z2945 121) u122 122) u125 125),(R u7 (R u6 Z317 6) 7),(R u7 (R u6 Z317 6) 7)⟩,⟨(R Z1027 u5 5),Z3991,(R Z1027 u5 5),(R Z1027 u5 5)⟩,Z1695,(R Z2377 u112 112)⟩,⟨⟨Z510,Z3319,Z510,Z510⟩,⟨Z1202,Z4065,Z1202,Z1202⟩,Z1839,(R Z2593 u122 122)⟩,⟨⟨(R u70 Z668 70),Z3609,(R u70 Z668 70),(R u70 Z668 70)⟩,⟨(R u60 Z1385 60),Z4151,(R u60 Z1385 60),(R u60 Z1385 60)⟩,(R u48 Z2022 48),(R Z2698 u124 124)⟩⟩,⟨⟨⟨Z88,Z2840,Z88,Z88⟩,⟨Z916,Z3936,Z916,Z916⟩,Z1567,(R u48 Z2241 48)⟩,⟨⟨(R u65 Z405 65),(R u61 (R u57 Z3123 57) 61),(R u65 Z405 65),(R u65 Z405 65)⟩,⟨(R u70 Z1086 70),Z4011,(R u70 Z1086 70),(R u70 Z1086 70)⟩,(R Z1742 u97 97),Z2395⟩,⟨⟨(R Z549 u140 140),Z3378,(R Z549 u140 140),(R Z549 u140 140)⟩,⟨(R (R (R Z1293 u25 25) u58 58) u154 154),(R Z4084 u93 93),(R (R (R Z1293 u25 25) u58 58) u154 154),(R (R (R Z1293 u25 25) u58 58) u154 154)⟩,Z1881,Z2630⟩,⟨⟨(R u7 Z706 7),Z3689,(R u7 Z706 7),(R u7 Z706 7)⟩,Z1409,(R u121 Z2106 121),(R Z2752 u125 125)⟩⟩,⟨⟨⟨Z189,Z2869,Z189,Z189⟩,⟨Z958,Z3953,Z958,Z958⟩,(R (R Z1609 u64 64) u160 160),Z2306⟩,⟨⟨Z442,(R (R Z3209 u122 122) u125 125),Z442,Z442⟩,⟨(R u7 Z1127 7),Z4028,(R u7 Z1127 7),(R u7 Z1127 7)⟩,Z1772,(R u48 Z2437 48)⟩,⟨⟨Z574,Z3427,Z574,Z574⟩,⟨(R Z1320 u122 122),Z4103,(R Z1320 u122 122),(R Z1320 u122 122)⟩,(R u70 Z1938 70),(R u60 Z2649 60)⟩,⟨⟨(R u48 Z746 48),Z3823,(R u48 Z746 48),(R u48 Z746 48)⟩,Z1482,(R Z2164 u122 122),Z2776⟩⟩,⟨⟨⟨(R u70 (R Z280 u69 69) 70),Z2900,(R u70 (R Z280 u69 69) 70),(R u70 (R Z280 u69 69) 70)⟩,⟨Z990,Z3971,Z990,Z990⟩,Z1627,Z2334⟩,⟨⟨Z478,Z3257,Z478,Z478⟩,⟨Z1170,Z4047,Z1170,Z1170⟩,(R Z1820 u164 164),(R (R (R Z2563 u49 49) u58 58) u178 178)⟩,⟨⟨Z610,Z3500,Z610,Z610⟩,⟨Z1365,Z4123,Z1365,Z1365⟩,(R u7 Z1978 7),(R u60 Z2665 60)⟩,⟨⟨(R (R (R Z814 u25 25) u49 49) u145 145),Z3900,(R (R (R Z814 u25 25) u49 49) u145 145),(R (R (R Z814 u25 25) u49 49) u145 145)⟩,Z1518,Z2203,Z2794⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),Z2823,(R u65 Z21 65),(R u65 Z21 65)⟩,⟨(R Z895 u81 81),Z3920,(R Z895 u81 81),(R Z895 u81 81)⟩,Z1543,(R u60 (R u48 Z2229 48) 60)⟩,⟨⟨(R u71 (R u70 Z343 70) 71),(R u121 Z3039 121),(R u71 (R u70 Z343 70) 71),(R u71 (R u70 Z343 70) 71)⟩,⟨(R (R (R Z1055 u69 69) u81 81) u93 93),Z3995,(R (R (R Z1055 u69 69) u81 81) u93 93),(R (R (R Z1055 u69 69) u81 81) u93 93)⟩,Z1701,Z2382⟩,⟨⟨Z519,Z3323,Z519,Z519⟩,⟨Z1212,Z4070,Z1212,Z1212⟩,Z1845,(R (R (R Z2616 u49 49) u59 59) u179 179)⟩,⟨⟨(R u70 Z676 70),Z3632,(R u70 Z676 70),(R u70 Z676 70)⟩,⟨Z1389,Z4156,Z1389,Z1389⟩,Z2034,(R (R Z2723 u49 49) u181 181)⟩⟩,⟨⟨⟨(R u7 (R u1 Z101 1) 7),Z2845,(R u7 (R u1 Z101 1) 7),(R u7 (R u1 Z101 1) 7)⟩,⟨Z924,Z3941,Z924,Z924⟩,Z1579,Z2253⟩,⟨⟨(R u65 Z412 65),(R u61 Z3166 61),(R u65 Z412 65),(R u65 Z412 65)⟩,⟨(R u70 Z1095 70),Z4015,(R u70 Z1095 70),(R u70 Z1095 70)⟩,Z1746,Z2419⟩,⟨⟨(R Z553 u140 140),Z3385,(R Z553 u140 140),(R Z553 u140 140)⟩,⟨Z1297,(R Z4089 u93 93),Z1297,Z1297⟩,(R (R Z1901 u69 69) u97 97),Z2637⟩,⟨⟨(R u71 Z720 71),Z3746,(R u71 Z720 71),(R u71 Z720 71)⟩,Z1418,Z2135,Z2756⟩⟩,⟨⟨⟨(R u6 Z262 6),(R (R Z2883 u64 64) u184 184),(R u6 Z262 6),(R u6 Z262 6)⟩,⟨(R Z975 u148 148),Z3957,(R Z975 u148 148),(R Z975 u148 148)⟩,(R (R Z1613 u64 64) u160 160),Z2317⟩,⟨⟨Z453,(R u61 Z3227 61),Z453,Z453⟩,⟨(R u71 Z1142 71),Z4033,(R u71 Z1142 71),(R u71 Z1142 71)⟩,Z1789,(R (R (R u48 Z2456 48) u64 64) u176 176)⟩,⟨⟨Z578,Z3445,Z578,Z578⟩,⟨(R (R (R Z1344 u25 25) u59 59) u155 155),Z4108,(R (R (R Z1344 u25 25) u59 59) u155 155),(R (R (R Z1344 u25 25) u59 59) u155 155)⟩,(R u70 Z1946 70),Z2653⟩,⟨⟨(R u48 Z755 48),Z3865,(R u48 Z755 48),(R u48 Z755 48)⟩,Z1486,(R Z2168 u122 122),Z2781⟩⟩,⟨⟨⟨(R u71 Z301 71),Z2906,(R u71 Z301 71),(R u71 Z301 71)⟩,⟨Z996,Z3977,Z996,Z996⟩,Z1632,(R u48 Z2342 48)⟩,⟨⟨Z486,(R Z3261 u125 125),Z486,Z486⟩,⟨Z1178,Z4051,Z1178,Z1178⟩,Z1826,Z2568⟩,⟨⟨(R (R Z630 u69 69) u93 93),Z3517,(R (R Z630 u69 69) u93 93),(R (R Z630 u69 69) u93 93)⟩,⟨Z1371,Z4128,Z1371,Z1371⟩,(R u71 Z1994 71),Z2676⟩,⟨⟨Z849,Z3904,Z849,Z849⟩,Z1523,Z2209,Z2803⟩⟩⟩,⟨⟨⟨⟨(R u6 (R u1 Z36 1) 6),Z2832,(R u6 (R u1 Z36 1) 6),(R u6 (R u1 Z36 1) 6)⟩,⟨Z900,Z3926,Z900,Z900⟩,Z1547,(R u60 Z2233 60)⟩,⟨⟨(R u1 Z370 1),(R u61 (R u57 Z3106 57) 61),(R u1 Z370 1),(R u1 Z370 1)⟩,⟨(R u6 Z1063 6),Z4001,(R u6 Z1063 6),(R u6 Z1063 6)⟩,Z1710,(R u48 Z2386 48)⟩,⟨⟨Z526,Z3352,Z526,Z526⟩,⟨(R u121 Z1246 121),Z4075,(R u121 Z1246 121),(R u121 Z1246 121)⟩,Z1849,Z2621⟩,⟨⟨Z686,Z3641,Z686,Z686⟩,⟨(R u60 Z1393 60),Z4161,(R u60 Z1393 60),(R u60 Z1393 60)⟩,(R Z2059 u112 112),Z2736⟩⟩,⟨⟨⟨(R u71 (R u65 Z127 65) 71),Z2850,(R u71 (R u65 Z127 65) 71),(R u71 (R u65 Z127 65) 71)⟩,⟨Z942,Z3945,Z942,Z942⟩,(R Z1584 u93 93),(R (R Z2272 u112 112) u124 124)⟩,⟨⟨Z425,Z3198,Z425,Z425⟩,⟨(R u70 Z1102 70),Z4019,(R u70 Z1102 70),(R u70 Z1102 70)⟩,Z1752,Z2424⟩,⟨⟨Z560,Z3412,Z560,Z560⟩,⟨Z1303,Z4093,Z1303,Z1303⟩,(R u6 Z1915 6),Z2641⟩,⟨⟨(R u71 Z727 71),Z3754,(R u71 Z727 71),(R u71 Z727 71)⟩,(R Z1426 u124 124),(R (R Z2143 u58 58) u170 170),Z2760⟩⟩,⟨⟨⟨(R u70 Z272 70),Z2887,(R u70 Z272 70),(R u70 Z272 70)⟩,⟨Z979,Z3961,Z979,Z979⟩,Z1617,(R Z2326 u125 125)⟩,⟨⟨Z460,Z3243,Z460,Z460⟩,⟨(R u71 Z1150 71),Z4037,(R u71 Z1150 71),(R u71 Z1150 71)⟩,(R Z1798 u97 97),(R (R (R u48 Z2461 48) u64 64) u176 176)⟩,⟨⟨Z583,Z3471,Z583,Z583⟩,⟨(R (R (R Z1348 u25 25) u59 59) u155 155),Z4113,(R (R (R Z1348 u25 25) u59 59) u155 155),(R (R (R Z1348 u25 25) u59 59) u155 155)⟩,(R u70 Z1951 70),Z2657⟩,⟨⟨Z771,Z3870,Z771,Z771⟩,Z1493,(R (R (R Z2191 u41 41) u59 59) u171 171),Z2785⟩⟩,⟨⟨⟨(R u71 Z309 71),Z2910,(R u71 Z309 71),(R u71 Z309 71)⟩,⟨Z1000,Z3983,Z1000,Z1000⟩,Z1636,Z2360⟩,⟨⟨Z495,Z3294,Z495,Z495⟩,⟨Z1187,Z4056,Z1187,Z1187⟩,Z1830,Z2579⟩,⟨⟨(R u6 Z647 6),Z3545,(R u6 Z647 6),(R u6 Z647 6)⟩,⟨Z1375,Z4134,Z1375,Z1375⟩,(R u71 Z2002 71),Z2683⟩,⟨⟨Z856,Z3908,Z856,Z856⟩,(R Z1529 u93 93),Z2217,Z2807⟩⟩⟩,⟨⟨⟨⟨(R u70 (R u65 Z62 65) 70),Z2836,(R u70 (R u65 Z62 65) 70),(R u70 (R u65 Z62 65) 70)⟩,⟨Z907,Z3930,Z907,Z907⟩,Z1558,(R u60 Z2237 60)⟩,⟨⟨(R u65 Z396 65),(R u61 (R u57 Z3116 57) 61),(R u65 Z396 65),(R u65 Z396 65)⟩,⟨(R u6 Z1074 6),Z4005,(R u6 Z1074 6),(R u6 Z1074 6)⟩,Z1731,(R u48 Z2390 48)⟩,⟨⟨Z530,Z3372,Z530,Z530⟩,⟨Z1269,(R Z4079 u93 93),Z1269,Z1269⟩,(R Z1874 u5 5),Z2626⟩,⟨⟨(R u7 Z695 7),Z3651,(R u7 Z695 7),(R u7 Z695 7)⟩,Z1403,(R u121 Z2093 121),(R Z2747 u125 125)⟩⟩,⟨⟨⟨Z163,Z2858,Z163,Z163⟩,⟨Z951,Z3949,Z951,Z951⟩,Z1590,(R u61 Z2279 61)⟩,⟨⟨Z433,(R (R Z3205 u122 122) u125 125),Z433,Z433⟩,⟨(R u7 Z1113 7),Z4023,(R u7 Z1113 7),(R u7 Z1113 7)⟩,Z1760,(R Z2430 u112 112)⟩,⟨⟨Z568,Z3420,Z568,Z568⟩,⟨Z1316,Z4098,Z1316,Z1316⟩,(R u6 Z1923 6),Z2645⟩,⟨⟨Z735,Z3811,Z735,Z735⟩,(R u61 Z1437 61),Z2154,Z2767⟩⟩,⟨⟨⟨(R u70 Z276 70),Z2896,(R u70 Z276 70),(R u70 Z276 70)⟩,⟨Z984,Z3967,Z984,Z984⟩,Z1621,(R u48 Z2330 48)⟩,⟨⟨Z469,Z3247,Z469,Z469⟩,⟨(R u71 Z1156 71),Z4042,(R u71 Z1156 71),(R u71 Z1156 71)⟩,Z1803,(R (R Z2537 u81 81) u97 97)⟩,⟨⟨(R Z601 u5 5),Z3491,(R Z601 u5 5),(R Z601 u5 5)⟩,⟨Z1356,Z4118,Z1356,Z1356⟩,(R u7 Z1967 7),(R u60 Z2661 60)⟩,⟨⟨(R Z790 u112 112),Z3896,(R Z790 u112 112),(R Z790 u112 112)⟩,Z1500,Z2198,Z2790⟩⟩,⟨⟨⟨(R u71 Z313 71),(R u121 Z2938 121),(R u71 Z313 71),(R u71 Z313 71)⟩,⟨Z1004,(R Z3987 u93 93),Z1004,Z1004⟩,(R u1 Z1644 1),Z2365⟩,⟨⟨Z503,(R (R Z3315 u112 112) u124 124),Z503,Z503⟩,⟨Z1194,Z4061,Z1194,Z1194⟩,Z1834,(R Z2588 u122 122)⟩,⟨⟨(R u6 Z653 6),Z3551,(R u6 Z653 6),(R u6 Z653 6)⟩,⟨Z1380,Z4139,Z1380,Z1380⟩,Z2011,Z2692⟩,⟨⟨Z866,(R Z3912 u93 93),Z866,Z866⟩,Z1534,Z2221,Z2811⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p2176902 ok2176902)
