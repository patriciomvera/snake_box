import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H3_R1_H4_R1_H4_R1_H2_R1_H2_R1_H1_R1_H1_R1_H3_R1_H2_R1_H3_R1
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
private def s2471401 : Store4 := (node (node (node (node (node (node (lf 155653) (lf 1117024664621220008) (lf 155653) (lf 155653)) (node (lf 123708011454617) (lf 3457325) (lf 123708011454617) (lf 123708011454617)) (node (lf 136902151184567) (lf 131952670539816) (lf 136902151184567) (lf 136902151184567)) (lf 15906611405)) (node (node (lf 385055) (lf 62129856946281) (lf 385055) (lf 385055)) (node (lf 8486322021408760414342) (lf 3424597) (lf 8486322021408760414342) (lf 8486322021408760414342)) (node (lf 139101174472877) (lf 16644833376) (lf 139101174472877) (lf 139101174472877)) (lf 1531274456747098132)) (node (node (lf 12282175639) (lf 17249050861) (lf 12282175639) (lf 12282175639)) (node (lf 7315267629) (lf 3473791) (lf 7315267629) (lf 7315267629)) (lf 106115691389105) (lf 8389369933)) (node (node (lf 2214830107) (lf 3449251) (lf 2214830107) (lf 2214830107)) (node (lf 3691421747) (lf 15436144742) (lf 3691421747) (lf 3691421747)) (lf 99135754527527676485877828) (lf 9445746397716005191840))) (node (node (node (lf 73733) (lf 8389501005) (lf 73733) (lf 73733)) (node (lf 87650737709102135901454371) (lf 3506487) (lf 87650737709102135901454371) (lf 87650737709102135901454371)) (node (lf 1531963) (lf 102266795671606) (lf 1531963) (lf 1531963)) (lf 14966989007)) (node (node (lf 270353) (lf 132507192107217) (lf 270353) (lf 270353)) (node (lf 89464347790445215167578120) (lf 3473761) (lf 89464347790445215167578120) (lf 89464347790445215167578120)) (node (lf 34638576148527) (lf 17047683198) (lf 34638576148527) (lf 34638576148527)) (lf 5973286937)) (node (node (lf 84626873552489231146975240) (lf 14093884494345342271550) (lf 84626873552489231146975240) (lf 84626873552489231146975240)) (node (lf 1433647) (lf 12080685108) (lf 1433647) (lf 1433647)) (lf 4765294659) (lf 69825498701915)) (node (node (lf 12684894365) (lf 3211535) (lf 12684894365) (lf 12684894365)) (node (lf 33538930286613) (lf 12080783412) (lf 33538930286613) (lf 33538930286613)) (lf 128106595131529) (lf 1603340847951921188))) (node (node (node (lf 1630343) (lf 69826572574823) (lf 1630343) (lf 1630343)) (node (lf 99517145063587) (lf 3309887) (lf 99517145063587) (lf 99517145063587)) (node (lf 855787295844155546) (lf 15704997946) (lf 855787295844155546) (lf 855787295844155546)) (lf 62128917192777)) (node (node (lf 10134659219) (lf 9445818463007429755056) (lf 10134659219) (lf 10134659219)) (node (lf 128105521160357) (lf 3342701) (lf 128105521160357) (lf 128105521160357)) (lf 140200686117047) (lf 51133398278171)) (node (node (lf 101715631349897) (lf 141304358969569) (lf 101715631349897) (lf 101715631349897)) (node (lf 12819226795) (lf 1917061) (lf 12819226795) (lf 12819226795)) (lf 565315) (lf 14967070927)) (node (node (lf 6375858207) (lf 3162395) (lf 6375858207) (lf 6375858207)) (node (lf 93696104730989123407855654) (lf 1917073) (lf 93696104730989123407855654) (lf 93696104730989123407855654)) (lf 129206509478091) (lf 131407143297191))) (node (node (node (lf 630829) (lf 140203907735759) (lf 630829) (lf 630829)) (node (lf 56628540203047) (lf 3457353) (lf 56628540203047) (lf 56628540203047)) (node (lf 68723839311917) (lf 126457259802696) (lf 68723839311917) (lf 68723839311917)) (lf 8855446076609906966672)) (node (node (lf 99516339626131) (lf 17249018073) (lf 99516339626131) (lf 99516339626131)) (node (lf 102815948431523) (lf 3539315) (lf 102815948431523) (lf 102815948431523)) (lf 1581121) (lf 122060489179290)) (node (node (lf 10404368998033204142098) (lf 9482770506747171569856) (lf 10404368998033204142098) (lf 10404368998033204142098)) (node (lf 91882494582086001678942224) (lf 11275395112) (lf 91882494582086001678942224) (lf 91882494582086001678942224)) (lf 12027736546106338197510) (lf 12986944728738600517712)) (node (node (lf 53330676293663) (lf 3227941) (lf 53330676293663) (lf 53330676293663)) (node (lf 31339772813337) (lf 123155503644696) (lf 31339772813337) (lf 31339772813337)) (lf 5436448837) (lf 7047028777)))) (node (node (node (node (lf 9518817198302440767492) (lf 131407411765419) (lf 9518817198302440767492) (lf 9518817198302440767492)) (node (lf 8265006124671624741008) (lf 3309873) (lf 8265006124671624741008) (lf 8265006124671624741008)) (node (lf 106115288703145) (lf 100067638165556) (lf 106115288703145) (lf 106115288703145)) (lf 5436465223)) (node (node (lf 1302673) (lf 62129856913457) (lf 1302673) (lf 1302673)) (node (lf 26940786663461) (lf 3227993) (lf 26940786663461) (lf 26940786663461)) (node (lf 9298010295745849426076) (lf 131956831289446) (lf 9298010295745849426076) (lf 9298010295745849426076)) (lf 14967054535)) (node (node (lf 12282224791) (lf 16980484317) (lf 12282224791) (lf 12282224791)) (node (lf 90673421238059478307651620) (lf 1105925) (lf 90673421238059478307651620) (lf 90673421238059478307651620)) (lf 106115557171377) (lf 123709890977949)) (node (node (lf 2214830101) (lf 3383707) (lf 2214830101) (lf 2214830101)) (node (lf 3959873587) (lf 16107233392) (lf 3959873587) (lf 3959873587)) (lf 99135754527527676485877768) (lf 843875))) (node (node (node (lf 1122437) (lf 132507057873101) (lf 1122437) (lf 1122437)) (node (lf 93469629776035) (lf 3309881) (lf 93469629776035) (lf 93469629776035)) (node (lf 34638576050203) (lf 123157516910646) (lf 34638576050203) (lf 34638576050203)) (lf 16040714443)) (node (node (lf 1319057) (lf 141303419363537) (lf 1319057) (lf 1319057)) (node (lf 97318121824421) (lf 3391845) (lf 97318121824421) (lf 97318121824421)) (lf 69823216705567) (lf 16711950553)) (node (node (lf 84628054252200188107210760) (lf 141304358756543) (lf 84628054252200188107210760) (lf 84628054252200188107210760)) (node (lf 7449485359) (lf 12483338298) (lf 7449485359) (lf 7449485359)) (lf 5570617411) (lf 69825364451407)) (node (node (lf 14832607389) (lf 3326223) (lf 14832607389) (lf 14832607389)) (node (lf 11363464596172608782356) (lf 12483436602) (lf 11363464596172608782356) (lf 11363464596172608782356)) (lf 7969930299079227113608) (lf 1892455))) (node (node (node (lf 79791760533807327459983364) (lf 69826572574767) (lf 79791760533807327459983364) (lf 79791760533807327459983364)) (node (lf 774711505958748292) (lf 3440961) (lf 774711505958748292) (lf 774711505958748292)) (node (lf 35738222026805) (lf 139650460008506) (lf 35738222026805) (lf 35738222026805)) (lf 114912858317001)) (node (node (lf 1220629) (lf 811091) (lf 1220629) (lf 1220629)) (node (lf 8560118009301034123428) (lf 3342703) (lf 8560118009301034123428) (lf 8560118009301034123428)) (lf 105015911309471) (lf 12765570287955625000986)) (node (node (lf 7969822186296669536392) (lf 141304358772929) (lf 7969822186296669536392) (lf 7969822186296669536392)) (node (lf 16040583343) (lf 2031749) (lf 16040583343) (lf 16040583343)) (lf 630853) (lf 140202699612319)) (node (node (lf 14966595743) (lf 3440925) (lf 14966595743) (lf 14966595743)) (node (lf 93696104730988573316399126) (lf 2031761) (lf 93696104730988573316399126) (lf 93696104730988573316399126)) (lf 120410416439491) (lf 127558852591782))) (node (node (node (lf 1679505) (lf 131407411994799) (lf 1679505) (lf 1679505)) (node (lf 96218610196643) (lf 3195211) (lf 96218610196643) (lf 96218610196643)) (node (lf 95507501207548606221221916) (lf 138551887888456) (lf 95507501207548606221221916) (lf 95507501207548606221221916)) (lf 679955)) (node (node (lf 810733705035423876) (lf 16711884985) (lf 810733705035423876) (lf 810733705035423876)) (node (lf 129204361715875) (lf 3219847) (lf 129204361715875) (lf 129204361715875)) (lf 35738356162593) (lf 68725987057755)) (node (node (lf 102814874558611) (lf 3162371) (lf 102814874558611) (lf 102814874558611)) (node (lf 106114751783085) (lf 12214919222) (lf 106114751783085) (lf 106114751783085)) (lf 13893181639) (lf 12986944727638820388896)) (node (node (lf 53330676293657) (lf 3309863) (lf 53330676293657) (lf 53330676293657)) (node (lf 35737953542185) (lf 16644243480) (lf 35737953542185) (lf 35737953542185)) (lf 7315497029) (lf 132506789404841)))) (node (node (node (node (lf 1204359) (lf 129758144315562) (lf 1204359) (lf 1204359)) (node (lf 2885984291) (lf 3424565) (lf 2885984291) (lf 2885984291)) (node (lf 136901614280873) (lf 119858847760436) (lf 136901614280873) (lf 136901614280873)) (lf 6375989323)) (node (node (lf 1433735) (lf 13577312605488510992464) (lf 1433735) (lf 1433735)) (node (lf 26940786663433) (lf 3490139) (lf 26940786663433) (lf 26940786663433)) (node (lf 35738356244527) (lf 16108044400) (lf 35738356244527) (lf 35738356244527)) (lf 14899937478)) (node (node (lf 31337759301653) (lf 2089087) (lf 31337759301653) (lf 31337759301653)) (node (lf 15906218155) (lf 1187845) (lf 15906218155) (lf 15906218155)) (lf 141300197630113) (lf 139103322218653)) (node (node (lf 6241361941) (lf 3293449) (lf 6241361941) (lf 6241361941)) (node (lf 3959840787) (lf 16912539772) (lf 3959840787) (lf 3959840787)) (lf 119311039013063) (lf 6913024035))) (node (node (node (lf 1105927) (lf 139104396091597) (lf 1105927) (lf 1105927)) (node (lf 3020202019) (lf 3506491) (lf 3020202019) (lf 3020202019)) (node (lf 11584834534455803985946) (lf 16644489270) (lf 11584834534455803985946) (lf 11584834534455803985946)) (lf 8781650092566125297862)) (node (node (lf 1543675923) (lf 132507057856689) (lf 1543675923) (lf 1543675923)) (node (lf 97318121824393) (lf 3539301) (lf 97318121824393) (lf 97318121824393)) (lf 96114251527134608856825886) (lf 16711884953)) (node (node (lf 119307817394327) (lf 1153061708313116862) (lf 119307817394327) (lf 119307817394327)) (node (lf 4228243495) (lf 13422862408) (lf 4228243495) (lf 4228243495)) (lf 13624713411) (lf 123710025195727)) (node (node (lf 2214846487) (lf 3227927) (lf 2214846487) (lf 2214846487)) (node (lf 12148056213) (lf 13422960712) (lf 12148056213) (lf 12148056213)) (lf 8560262142083443753096) (lf 108203214782563847118798886))) (node (node (node (lf 7379382255801213173892) (lf 13503584176538181550126) (lf 7379382255801213173892) (lf 7379382255801213173892)) (node (lf 1368103) (lf 3391811) (lf 1368103) (lf 1368103)) (node (lf 33539064504365) (lf 126456722931776) (lf 33539064504365) (lf 33539064504365)) (lf 132505178595529)) (node (node (lf 3556941843) (lf 2072825) (lf 3556941843) (lf 3556941843)) (node (lf 8560118009301034107016) (lf 3457393) (lf 8560118009301034107016) (lf 8560118009301034107016)) (lf 140200551833775) (lf 122610379350171)) (node (node (lf 32437673631771) (lf 141304224686305) (lf 32437673631771) (lf 32437673631771)) (node (lf 35737416622121) (lf 17046741118) (lf 35737416622121) (lf 35737416622121)) (lf 112163408068740) (lf 1843297)) (node (node (lf 12819095703) (lf 3244321) (lf 12819095703) (lf 12819095703)) (node (lf 104465954168998) (lf 17046839422) (lf 104465954168998) (lf 104465954168998)) (lf 981897982156300482) (lf 7584161895))) (node (node (node (lf 1417373) (lf 140203773452463) (lf 1417373) (lf 1417373)) (node (lf 127005338443943) (lf 3440973) (lf 127005338443943) (lf 127005338443943)) (node (lf 106115557187741) (lf 15705260122) (lf 106115557187741) (lf 106115557187741)) (lf 5973368901)) (node (node (lf 30238650327059) (lf 1153058409375531192) (lf 30238650327059) (lf 30238650327059)) (node (lf 1053937981860438178) (lf 3441021) (lf 1053937981860438178) (lf 1053937981860438178)) (lf 11806208975238779568176) (lf 6241869853)) (node (node (lf 120407194820755) (lf 3227907) (lf 120407194820755) (lf 120407194820755)) (node (lf 106114751766697) (lf 12886007872) (lf 106114751766697) (lf 106114751766697)) (lf 127007486173379) (lf 123709890961617)) (node (node (lf 106113677910173) (lf 3457321) (lf 106113677910173) (lf 106113677910173)) (node (lf 11511056563710617616408) (lf 100066832859176) (lf 11511056563710617616408) (lf 11511056563710617616408)) (lf 13758980293) (lf 136905372803273)))) (node (node (node (node (lf 1597587) (lf 7584194637) (lf 1597587) (lf 1597587)) (node (lf 3422871587) (lf 3359031) (lf 3422871587) (lf 3422871587)) (node (lf 136902151184537) (lf 131953475846196) (lf 136902151184537) (lf 136902151184537)) (lf 7449862223)) (node (node (lf 1695919) (lf 13577312605488242360368) (lf 1695919) (lf 1695919)) (node (lf 57728185999397) (lf 3342687) (lf 57728185999397) (lf 57728185999397)) (node (lf 35738356211743) (lf 16644964464) (lf 35738356211743) (lf 35738356211743)) (lf 14899789974)) (node (node (lf 48932092846103) (lf 1720444884563640414) (lf 48932092846103) (lf 48932092846103)) (node (lf 12684992677) (lf 10201636888) (lf 12684992677) (lf 12684992677)) (lf 9445602264933595480224) (lf 1135028616763637916)) (node (node (lf 10537361557) (lf 3260685) (lf 10537361557) (lf 10537361557)) (node (lf 33538661834789) (lf 10201735192) (lf 33538661834789) (lf 33538661834789)) (lf 119310502125705) (lf 7315677221))) (node (node (node (lf 581639) (lf 1080994218401956012) (lf 581639) (lf 581639)) (node (lf 3557105701) (lf 3277117) (lf 3557105701) (lf 3557105701)) (node (lf 103916399583387) (lf 109963645616186) (lf 103916399583387) (lf 103916399583387)) (lf 62128917192783)) (node (node (lf 1812127763) (lf 9445818464107210014896) (lf 1812127763) (lf 1812127763)) (node (lf 101716705222821) (lf 3457383) (lf 101716705222821) (lf 101716705222821)) (lf 106115691405471) (lf 136903761928345)) (node (node (lf 88520954912905) (lf 141304359002353) (lf 88520954912905) (lf 88520954912905)) (node (lf 11879702695) (lf 15033475168) (lf 11879702695) (lf 11879702695)) (lf 4899512387) (lf 17114603743)) (node (node (lf 4228112411) (lf 3424537) (lf 4228112411) (lf 4228112411)) (node (lf 65424767508503) (lf 15033573472) (lf 65424767508503) (lf 65424767508503)) (lf 1486237360290627659) (lf 108203214782563297027211302))) (node (node (node (lf 630801) (lf 132507192090799) (lf 630801) (lf 630801)) (node (lf 56628003282983) (lf 3342663) (lf 56628003282983) (lf 56628003282983)) (node (lf 68723570860061) (lf 138551351017536) (lf 68723570860061) (lf 68723570860061)) (lf 132506252353741)) (node (node (lf 3557007381) (lf 8523800679) (lf 3557007381) (lf 3557007381)) (node (lf 1342097980676988962) (lf 3391859) (lf 1342097980676988962) (lf 1342097980676988962)) (lf 9371810785588751548574) (lf 999920078253801626)) (node (node (lf 50031738724379) (lf 141303956250817) (lf 50031738724379) (lf 50031738724379)) (node (lf 62125695672361) (lf 1187975) (lf 62125695672361) (lf 62125695672361)) (lf 56630151028807) (lf 53332690018385)) (node (node (lf 1318945) (lf 3424547) (lf 1318945) (lf 1318945)) (node (lf 104465886920854) (lf 102264782405656) (lf 104465886920854) (lf 104465886920854)) (lf 1679437) (lf 62129454243881))) (node (node (node (lf 253969) (lf 9372026984762365821102) (lf 253969) (lf 253969)) (node (lf 127005875298467) (lf 3244369) (lf 127005875298467) (lf 127005875298467)) (node (lf 139100906021037) (lf 139652607492186) (lf 139100906021037) (lf 139100906021037)) (lf 5570600981)) (node (node (lf 100615582834835) (lf 208915598639164) (lf 100615582834835) (lf 100615582834835)) (node (lf 3020251173) (lf 3359103) (lf 3020251173) (lf 3020251173)) (lf 11806208974138999439392) (lf 8389402717)) (node (node (lf 981871590655615122) (lf 3293443) (lf 981871590655615122) (lf 981871590655615122)) (node (lf 7084346957107568115856) (lf 14630838362) (lf 7084346957107568115856) (lf 7084346957107568115856)) (lf 1646665) (lf 141302345474209)) (node (node (lf 123708011454623) (lf 3195179) (lf 123708011454623) (lf 123708011454623)) (node (lf 101717107974297) (lf 119858042454056) (lf 101717107974297) (lf 101717107974297)) (lf 14832771277) (lf 1117024664621465800))))) (node (node (node (node (node (lf 286739) (lf 131407546245323) (lf 286739) (lf 286739)) (node (lf 7084274890716363292816) (lf 3178801) (lf 7084274890716363292816) (lf 7084274890716363292816)) (node (lf 101717107875993) (lf 16644374568) (lf 101717107875993) (lf 101717107875993)) (lf 8707854109071898132676)) (node (node (lf 647199) (lf 62129856946257) (lf 647199) (lf 647199)) (node (lf 8486322024707362447494) (lf 3473749) (lf 8486322024707362447494) (lf 8486322024707362447494)) (node (lf 139101174472861) (lf 138553498501216) (lf 139101174472861) (lf 139101174472861)) (lf 1531272257321074708)) (node (node (lf 100615985488019) (lf 17249050845) (lf 100615985488019) (lf 100615985488019)) (node (lf 4094009381) (lf 3506559) (lf 4094009381) (lf 4094009381)) (lf 141300197744825) (lf 8389369885)) (node (node (lf 1946378261) (lf 3482023) (lf 1946378261) (lf 1946378261)) (node (lf 3959857203) (lf 1916935) (lf 3959857203) (lf 3959857203)) (lf 99135164195684672269221896) (lf 9445746397716005126304))) (node (node (node (lf 172037) (lf 8389500973) (lf 172037) (lf 172037)) (node (lf 11208532131) (lf 3522871) (lf 11208532131) (lf 11208532131)) (node (lf 34638710399003) (lf 105565330604086) (lf 34638710399003) (lf 34638710399003)) (lf 16040730831)) (node (node (lf 401425) (lf 141303419363561) (lf 401425) (lf 401425)) (node (lf 89464347826474012186542088) (lf 3490145) (lf 89464347826474012186542088) (lf 89464347826474012186542088)) (node (lf 34638576148511) (lf 139654889193596) (lf 34638576148511) (lf 34638576148511)) (lf 53332287234073)) (node (node (lf 84628054144109948558278664) (lf 14093884494345342271550) (lf 84628054144109948558278664) (lf 84628054144109948558278664)) (node (lf 3288719403) (lf 12214255621) (lf 3288719403) (lf 3288719403)) (lf 5570601027) (lf 53332690034719)) (node (node (lf 14832378013) (lf 3244303) (lf 14832378013) (lf 14832378013)) (node (lf 31339638464533) (lf 12214255633) (lf 31339638464533) (lf 31339638464533)) (lf 128107668971721) (lf 1603338648525766692))) (node (node (node (lf 1122313) (lf 62129856897103) (lf 1122313) (lf 1122313)) (node (lf 99517413499043) (lf 3350935) (lf 99517413499043) (lf 99517413499043)) (node (lf 103366643761306) (lf 131953878499386) (lf 103366643761306) (lf 103366643761306)) (lf 101553310987325458780586000)) (node (node (lf 10403094675) (lf 974947) (lf 10403094675) (lf 10403094675)) (node (lf 101716705222793) (lf 3162479) (lf 101716705222793) (lf 101716705222793)) (lf 140200686117039) (lf 52232909905947)) (node (node (lf 6789122479188201341064) (lf 141304358969537) (lf 6789122479188201341064) (lf 6789122479188201341064)) (node (lf 16040452267) (lf 16107044869) (lf 16040452267) (lf 16040452267)) (lf 5167980613) (lf 17114587355)) (node (node (lf 10805829787) (lf 3195163) (lf 10805829787) (lf 10805829787)) (node (lf 93696104730989123407855638) (lf 16107044881) (lf 93696104730989123407855638) (lf 93696104730989123407855638)) (lf 120410282221763) (lf 130857454854342))) (node (node (node (lf 9887797121271134814212) (lf 140203907735727) (lf 9887797121271134814212) (lf 9887797121271134814212)) (node (lf 88858040197222780681601030) (lf 3490121) (lf 88858040197222780681601030) (lf 88858040197222780681601030)) (node (lf 68723839311901) (lf 15705112648) (lf 68723839311901) (lf 68723839311901)) (lf 8855446076609906933904)) (node (node (lf 99516339658901) (lf 17249018041) (lf 99516339658901) (lf 99516339658901)) (node (lf 129204227498147) (lf 3252619) (lf 129204227498147) (lf 129204227498147)) (lf 35738356260913) (lf 1810525)) (node (node (lf 87421711769747) (lf 9482770506746634698944) (lf 87421711769747) (lf 87421711769747)) (node (lf 91882494649641645491191824) (lf 12080021511) (lf 91882494649641645491191824) (lf 91882494649641645491191824)) (lf 113812943986883) (lf 12986944728738600517664)) (node (node (lf 35736342732825) (lf 3309861) (lf 35736342732825) (lf 35736342732825)) (node (lf 35737953558569) (lf 126454038577176) (lf 35737953558569) (lf 35737953558569)) (lf 6241787981) (lf 62129453998121)))) (node (node (node (node (lf 1204357) (lf 130857723322570) (lf 1204357) (lf 1204357)) (node (lf 8265006124671490523280) (lf 3227955) (lf 8265006124671490523280) (lf 8265006124671490523280)) (node (lf 106115288703129) (lf 102266661453876) (lf 106115288703129) (lf 106115288703129)) (lf 6376005711)) (node (node (lf 1433745) (lf 62129856716849) (lf 1433745) (lf 1433745)) (node (lf 31338833174565) (lf 3359067) (lf 31338833174565) (lf 31338833174565)) (node (lf 9298023808193998979228) (lf 16644882534) (lf 9298023808193998979228) (lf 9298023808193998979228)) (lf 14967054487)) (node (node (lf 6715326495144419672198) (lf 16980484285) (lf 6715326495144419672198) (lf 6715326495144419672198)) (node (lf 11879686315) (lf 1089543) (lf 11879686315) (lf 11879686315)) (lf 106115557105825) (lf 139103053766861)) (node (node (lf 4093911069) (lf 3178761) (lf 4093911069) (lf 4093911069)) (node (lf 3691405347) (lf 2031623) (lf 3691405347) (lf 3691405347)) (lf 99135754527527676485861384) (lf 811075))) (node (node (node (lf 1220741) (lf 132507057873069) (lf 1220741) (lf 1220741)) (node (lf 1351717) (lf 3359035) (lf 1351717) (lf 1351717)) (node (lf 94902964506261946789871642) (lf 126456051843126) (lf 94902964506261946789871642) (lf 94902964506261946789871642)) (lf 14966972615)) (node (node (lf 1450129) (lf 141303419363505) (lf 1450129) (lf 1450129)) (node (lf 101716168335525) (lf 3424613) (lf 101716168335525) (lf 101716168335525)) (lf 69823216672815) (lf 15101272217)) (node (node (lf 84628054252200188107194376) (lf 140754603065566) (lf 84628054252200188107194376) (lf 84628054252200188107194376)) (node (lf 3154468903) (lf 12885426181) (lf 3154468903) (lf 3154468903)) (lf 6644392003) (lf 69825364451359)) (node (node (lf 8117414157133615939732) (lf 3227925) (lf 8117414157133615939732) (lf 8117414157133615939732)) (node (lf 11363446580124630417428) (lf 12885426193) (lf 11363446580124630417428) (lf 11363446580124630417428)) (lf 8560226109437932765320) (lf 61029942616103))) (node (node (node (lf 79791760605864921497911300) (lf 69826438291535) (lf 79791760605864921497911300) (lf 79791760605864921497911300)) (node (lf 810740302977712260) (lf 3473729) (lf 810740302977712260) (lf 810740302977712260)) (node (lf 35738222026797) (lf 109964048269376) (lf 35738222026797) (lf 35738222026797)) (lf 123709085573325)) (node (node (lf 29138736029715) (lf 811059) (lf 29138736029715) (lf 29138736029715)) (node (lf 8560081976655523119240) (lf 3375473) (lf 8560081976655523119240) (lf 8560081976655523119240)) (lf 140200551866551) (lf 12765570287955624935450)) (node (node (lf 7969822190145161576584) (lf 141304224751857) (lf 7969822190145161576584) (lf 7969822190145161576584)) (node (lf 8781505959783715651750) (lf 16912449541) (lf 8781505959783715651750) (lf 8781505959783715651750)) (lf 112713432342723) (lf 17114587343)) (node (node (lf 10671579287) (lf 3522845) (lf 10671579287) (lf 10671579287)) (node (lf 105015777091735) (lf 16912449553) (lf 105015777091735) (lf 105015777091735)) (lf 129206509461699) (lf 1071984270166769830))) (node (node (node (lf 1286277) (lf 140203773485263) (lf 1286277) (lf 1286277)) (node (lf 100616656707747) (lf 3244363) (lf 100616656707747) (lf 100616656707747)) (node (lf 95509714830349899919622172) (lf 139651399532616) (lf 95509714830349899919622172) (lf 95509714830349899919622172)) (lf 6107586627)) (node (node (lf 1237015) (lf 141303956185305) (lf 1237015) (lf 1237015)) (node (lf 129205167055019) (lf 3375485) (lf 129205167055019) (lf 129205167055019)) (lf 35738222010401) (lf 53332555816989)) (node (node (lf 120407060603027) (lf 3187075) (lf 120407060603027) (lf 120407060603027)) (node (lf 106114751783081) (lf 12482723847) (lf 106114751783081) (lf 106114751783081)) (lf 127007486189767) (lf 141302345490641)) (node (node (lf 87045020344130017658339344) (lf 3375401) (lf 87045020344130017658339344) (lf 87045020344130017658339344)) (node (lf 35737953542169) (lf 138548666662936) (lf 35737953542169) (lf 35737953542169)) (lf 7315628109) (lf 136904835915977)))) (node (node (node (node (lf 1335431) (lf 130857655943338) (lf 1335431) (lf 1335431)) (node (lf 3422855203) (lf 3473717) (lf 3422855203) (lf 3422855203)) (node (lf 136901614280857) (lf 123157382692916) (lf 136901614280857) (lf 136901614280857)) (lf 7449731147)) (node (node (lf 1695879) (lf 13577312605488510992432) (lf 1695879) (lf 1695879)) (node (lf 31338833174537) (lf 3211615) (lf 31338833174537) (lf 31338833174537)) (node (lf 35738356244511) (lf 2031850) (lf 35738356244511) (lf 35738356244511)) (lf 14899937430)) (node (node (lf 48929945346069) (lf 69826975227999) (lf 48929945346069) (lf 48929945346069)) (node (lf 11879686309) (lf 1089553) (lf 11879686309) (lf 11879686309)) (lf 7121298999747529801888) (lf 1135030266232520908)) (node (node (lf 6241624093) (lf 3178765) (lf 6241624093) (lf 6241624093)) (node (lf 92484965266054652776169490) (lf 17046683655) (lf 92484965266054652776169490) (lf 92484965266054652776169490)) (lf 128107132035271) (lf 7047241797))) (node (node (node (lf 73735) (lf 139104396091565) (lf 73735) (lf 73735)) (node (lf 3557072931) (lf 3522875) (lf 3557072931) (lf 3557072931)) (node (lf 11584825526706189451290) (lf 138550679928886) (lf 11584825526706189451290) (lf 11584825526706189451290)) (lf 1712209)) (node (node (lf 1812111379) (lf 141303419347153) (lf 1812111379) (lf 1812111379)) (node (lf 128104984289447) (lf 3359079) (lf 128104984289447) (lf 128104984289447)) (lf 96114251522628260181950494) (lf 136904298930377)) (node (node (lf 101715094462601) (lf 1153061708313116862) (lf 101715094462601) (lf 101715094462601)) (node (lf 7449468967) (lf 14630469637) (lf 7449468967) (lf 7449468967)) (lf 13624729795) (lf 140202833862875)) (node (node (lf 4228128799) (lf 3277079) (lf 4228128799) (lf 4228128799)) (node (lf 846777897163456660) (lf 14630469649) (lf 846777897163456660) (lf 846777897163456660)) (lf 1663051) (lf 108202919607636519910162470))) (node (node (node (lf 7379454313395251101828) (lf 132507192090855) (lf 7379454313395251101828) (lf 7379454313395251101828)) (node (lf 30239321546787) (lf 3162439) (lf 30239321546787) (lf 30239321546787)) (node (lf 33539064504349) (lf 15705047104) (lf 33539064504349) (lf 33539064504349)) (lf 132506252353743)) (node (node (lf 29139004497941) (lf 2039989) (lf 29139004497941) (lf 29139004497941)) (node (lf 1400875) (lf 3482023) (lf 1400875) (lf 1400875)) (lf 140200551833759) (lf 121510733373595)) (node (node (lf 50029859676187) (lf 141304224686273) (lf 50029859676187) (lf 50029859676187)) (node (lf 62125695688745) (lf 139271) (lf 62125695688745) (lf 62125695688745)) (lf 112163609419908) (lf 53332690051161)) (node (node (lf 14966579351) (lf 3277089) (lf 14966579351) (lf 14966579351)) (node (lf 104465954168982) (lf 92369177608216) (lf 104465954168982) (lf 104465954168982)) (lf 1053955576194228418) (lf 7047274569))) (node (node (node (lf 1679517) (lf 9372026984762366017742) (lf 1679517) (lf 1679517)) (node (lf 127005875314855) (lf 3539279) (lf 127005875314855) (lf 127005875314855)) (node (lf 139101174472891) (lf 131956025983066) (lf 139101174472891) (lf 139101174472891)) (lf 5973368853)) (node (node (lf 10256524826167014998022) (lf 2072701) (lf 10256524826167014998022) (lf 10256524826167014998022)) (node (lf 1053944579064430763) (lf 3473789) (lf 1053944579064430763) (lf 1053944579064430763)) (lf 11806208975238779568160) (lf 68725718605901)) (node (node (lf 120409073901723) (lf 3252619) (lf 120409073901723) (lf 120409073901723)) (node (lf 132503030833321) (lf 13422362631) (lf 132503030833321) (lf 132503030833321)) (lf 15503777987) (lf 141302345474265)) (node (node (lf 123705863954589) (lf 3506473) (lf 123705863954589) (lf 123705863954589)) (node (lf 11511056563710617518104) (lf 102265856147496) (lf 11511056563710617518104) (lf 11511056563710617518104)) (lf 14832738507) (lf 136905372803241)))) (node (node (node (node (lf 1597603) (lf 7584194605) (lf 1597603) (lf 1597603)) (node (lf 6644097059) (lf 3408183) (lf 6644097059) (lf 6644097059)) (node (lf 136901614182553) (lf 16644472884) (lf 136901614182553) (lf 136901614182553)) (lf 100949364644900102929465414)) (node (node (lf 927837191354318982) (lf 13577312604388730732592) (lf 927837191354318982) (lf 927837191354318982)) (node (lf 57728186064937) (lf 3375457) (lf 57728186064937) (lf 57728186064937)) (node (lf 69823350956087) (lf 138554572243056) (lf 69823350956087) (lf 69823350956087)) (lf 1777753)) (node (node (lf 31338296188949) (lf 1720444884563640382) (lf 31338296188949) (lf 31338296188949)) (node (lf 15906218149) (lf 11274616837) (lf 15906218149) (lf 15906218149)) (lf 9445602264933327044768) (lf 1135030266232406172)) (node (node (lf 12684861595) (lf 3293453) (lf 12684861595) (lf 12684861595)) (node (lf 33538661834773) (lf 11274616849) (lf 33538661834773) (lf 33538661834773)) (lf 128106595147913) (lf 7315726405))) (node (node (node (lf 1122439) (lf 1135037413930401964) (lf 1122439) (lf 1122439)) (node (lf 3557138469) (lf 3309885) (lf 3557138469) (lf 3557138469)) (node (lf 105015911211163) (lf 119859250413626) (lf 105015911211163) (lf 105015911211163)) (lf 53331750395977)) (node (node (lf 5570224147) (lf 8892402629997261095088) (lf 5570224147) (lf 5570224147)) (node (lf 97318121808009) (lf 3506535) (lf 97318121808009) (lf 97318121808009)) (lf 140200686117051) (lf 1117015867454455960)) (node (node (lf 119307817394325) (lf 141304359002337) (lf 119307817394325) (lf 119307817394325)) (node (lf 12819243183) (lf 15435874309) (lf 12819243183) (lf 12819243183)) (lf 4899512387) (lf 15101321375)) (node (node (lf 6375596059) (lf 3473689) (lf 6375596059) (lf 6375596059)) (node (lf 34638307680295) (lf 15435874321) (lf 34638307680295) (lf 34638307680295)) (lf 1486237360156401730) (lf 131407277777095))) (node (node (node (lf 368645) (lf 140203907735783) (lf 368645) (lf 368645)) (node (lf 56628540153895) (lf 3375433) (lf 56628540153895) (lf 56628540153895)) (node (lf 35738221977645) (lf 139650862661696) (lf 35738221977645) (lf 35738221977645)) (lf 132506252353737)) (node (node (lf 83417800140907063963435012) (lf 8523800631) (lf 83417800140907063963435012) (lf 83417800140907063963435012)) (node (lf 1342104577880981547) (lf 3424627) (lf 1342104577880981547) (lf 1342104577880981547)) (lf 9371810785588751483038) (lf 122060556427418)) (node (node (lf 50031738740763) (lf 141303956119745) (lf 50031738740763) (lf 50031738740763)) (node (lf 62126769446957) (lf 10200743943) (lf 62126769446957) (lf 62126769446957)) (lf 56630151012419) (lf 53332690018337)) (node (node (lf 53328528793629) (lf 3457315) (lf 53328528793629) (lf 53328528793629)) (node (lf 1515577) (lf 105563317338136) (lf 1515577) (lf 1515577)) (lf 5436448843) (lf 57731273269289))) (node (node (node (lf 385041) (lf 9372026984762097385646) (lf 385041) (lf 385041)) (node (lf 127005875364007) (lf 3342673) (lf 127005875364007) (lf 127005875364007)) (node (lf 139100906021021) (lf 126458870415456) (lf 139100906021021) (lf 139100906021021)) (lf 5973254165)) (node (node (lf 10268893331) (lf 1711436585126035516) (lf 10268893331) (lf 10268893331)) (node (lf 7315234859) (lf 3383707) (lf 7315234859) (lf 7315234859)) (lf 106115691421881) (lf 6510321693)) (node (node (lf 981886983952629915) (lf 3326211) (lf 981886983952629915) (lf 981886983952629915)) (node (lf 8855234388183685070992) (lf 15033171975) (lf 8855234388183685070992) (lf 8855234388183685070992)) (lf 44535120453701) (lf 123709622460577)) (node (node (lf 106113677893785) (lf 3244331) (lf 106113677893785) (lf 106113677893785)) (node (lf 136901614297269) (lf 123156577386536) (lf 136901614297269) (lf 136901614297269)) (lf 15906513101) (lf 1117024664621465768))))) (node (node (node (node (node (lf 548883) (lf 131407546245291) (lf 548883) (lf 548883)) (node (lf 8264866511433774596240) (lf 3211569) (lf 8264866511433774596240) (lf 8264866511433774596240)) (node (lf 136901614297257) (lf 138549740404776) (lf 136901614297257) (lf 136901614297257)) (lf 1695823)) (node (node (lf 647215) (lf 62129856946225) (lf 647215) (lf 647215)) (node (lf 8486322024707295297670) (lf 3490133) (lf 8486322024707295297670) (lf 8486322024707295297670)) (node (lf 7084401006900703232156) (lf 139653010145376) (lf 7084401006900703232156) (lf 7084401006900703232156)) (lf 1531274456344330260)) (node (node (lf 10671546515) (lf 17249050813) (lf 10671546515) (lf 10671546515)) (node (lf 7315234853) (lf 3539327) (lf 7315234853) (lf 7315234853)) (lf 141300197744817) (lf 123709890977997)) (node (node (lf 4093878299) (lf 3514795) (lf 4093878299) (lf 4093878299)) (node (lf 3557187619) (lf 1917063) (lf 3557187619) (lf 3557187619)) (lf 99135754491495030974873608) (lf 9445746397715736690848))) (node (node (node (lf 303109) (lf 13429788193594314162220) (lf 303109) (lf 303109)) (node (lf 11476967587) (lf 3178809) (lf 11476967587) (lf 11476967587)) (node (lf 33539064487963) (lf 109963377180726) (lf 33539064487963) (lf 33539064487963)) (lf 13893198023)) (node (node (lf 663569) (lf 132507192074449) (lf 663569) (lf 663569)) (node (lf 89464347826477860678582280) (lf 3514795) (lf 89464347826477860678582280) (lf 89464347826477860678582280)) (lf 69823216705591) (lf 1549291054346862616)) (node (node (lf 84628054252200188107210772) (lf 141304358887647) (lf 84628054252200188107210772) (lf 84628054252200188107210772)) (node (lf 3288719399) (lf 12214902838) (lf 3288719399) (lf 3288719399)) (lf 6644342851) (lf 69825498701903)) (node (node (lf 12684861589) (lf 3260687) (lf 12684861589) (lf 12684861589)) (node (lf 33538661720085) (lf 12215001142) (lf 33538661720085) (lf 33538661720085)) (lf 128107132035209) (lf 1603340847549022244))) (node (node (node (lf 40134926082057) (lf 62129856897071) (lf 40134926082057) (lf 40134926082057)) (node (lf 99517413531813) (lf 3375425) (lf 99517413531813) (lf 99517413531813)) (node (lf 104466155389082) (lf 16644522042) (lf 104466155389082) (lf 104466155389082)) (lf 101553901283135817486237712)) (node (node (lf 10403111059) (lf 974931) (lf 10403111059) (lf 10403111059)) (node (lf 128104984289417) (lf 3285391) (lf 128104984289417) (lf 128104984289417)) (lf 140200686117023) (lf 12765570287955625001034)) (node (node (lf 7969714099905612644488) (lf 141304358904033) (lf 7969714099905612644488) (lf 7969714099905612644488)) (node (lf 12819226791) (lf 16107217008) (lf 12819226791) (lf 12819226791)) (lf 5167980613) (lf 14967070879)) (node (node (lf 10805829783) (lf 3244315) (lf 10805829783) (lf 10805829783)) (node (lf 93696104703966975552176150) (lf 16107315312) (lf 93696104703966975552176150) (lf 93696104703966975552176150)) (lf 129206375243971) (lf 130857454854310))) (node (node (node (lf 1286289) (lf 140203773485287) (lf 1286289) (lf 1286289)) (node (lf 88859811084653856798556166) (lf 3539273) (lf 88859811084653856798556166) (lf 88859811084653856798556166)) (node (lf 68723570810925) (lf 131954818023496) (lf 68723570810925) (lf 68723570810925)) (lf 745555)) (node (node (lf 702645114753925252) (lf 16712016089) (lf 702645114753925252) (lf 702645114753925252)) (node (lf 129205167038635) (lf 3449251) (lf 129205167038635) (lf 129205167038635)) (lf 35738356260897) (lf 6510321755)) (node (node (lf 102815008792731) (lf 9482770504547611443392) (lf 102815008792731) (lf 102815008792731)) (node (lf 91882494649641645356941328) (lf 12080701492) (lf 91882494649641645356941328) (lf 91882494649641645356941328)) (lf 13490512067) (lf 12986944728738600452128)) (node (node (lf 53328528777241) (lf 3211559) (lf 53328528777241) (lf 53328528777241)) (node (lf 35737953558553) (lf 15704719384) (lf 35737953558553) (lf 35737953558553)) (lf 7315529805) (lf 136905372803303)))) (node (node (node (node (lf 1335429) (lf 130857723322538) (lf 1335429) (lf 1335429)) (node (lf 1335331) (lf 3375413) (lf 1335331) (lf 1335331)) (node (lf 136902151184565) (lf 105565196386356) (lf 136902151184565) (lf 136902151184565)) (lf 7449747535)) (node (node (lf 1695889) (lf 62129722499121) (lf 1695889) (lf 1695889)) (node (lf 57727112241189) (lf 3391835) (lf 57727112241189) (lf 57727112241189)) (node (lf 1564735) (lf 138553901154406) (lf 1564735) (lf 1564735)) (lf 14564253847)) (node (node (lf 1253401) (lf 16980353213) (lf 1253401) (lf 1253401)) (node (lf 11611234469) (lf 1106053) (lf 11611234469) (lf 11611234469)) (lf 141300197728433) (lf 139103053766813)) (node (node (lf 6241394717) (lf 3211529) (lf 6241394717) (lf 6241394717)) (node (lf 3691405331) (lf 2031751) (lf 3691405331) (lf 3691405331)) (lf 128106595147973) (lf 811043))) (node (node (node (lf 1351813) (lf 139104127639757) (lf 1351813) (lf 1351813)) (node (lf 29139809902627) (lf 3391803) (lf 29139809902627) (lf 29139809902627)) (node (lf 11584834534455804051498) (lf 15704965174) (lf 11584834534455804051498) (lf 11584834534455804051498)) (lf 16040714439)) (node (node (lf 1712273) (lf 141303419347177) (lf 1712273) (lf 1712273)) (node (lf 128104447402149) (lf 3457381) (lf 128104447402149) (lf 128104447402149)) (lf 69823216672799) (lf 16711885001)) (node (node (lf 88520954929301) (lf 140754603065534) (lf 88520954929301) (lf 88520954929301)) (node (lf 4228243499) (lf 12885991488) (lf 4228243499) (lf 4228243499)) (lf 97322144410151951708749891) (lf 12913153249393756454942)) (node (node (lf 1302559) (lf 3277077) (lf 1302559) (lf 1302559)) (node (lf 11363464594523139899412) (lf 12886089792) (lf 11363464594523139899412) (lf 11363464594523139899412)) (lf 8560262138234951729288) (lf 61029808365607))) (node (node (node (lf 110512261243017) (lf 69826438291503) (lf 110512261243017) (lf 110512261243017)) (node (lf 810742502000967812) (lf 3522881) (lf 810742502000967812) (lf 810742502000967812)) (node (lf 35738222026781) (lf 119859653066816) (lf 35738222026781) (lf 35738222026781)) (lf 132505178595533)) (node (node (lf 1677893651) (lf 679987) (lf 1677893651) (lf 1677893651)) (node (lf 8560118005452542083208) (lf 3408241) (lf 8560118005452542083208) (lf 8560118005452542083208)) (lf 140200551866543) (lf 12765561280206010400794)) (node (node (lf 7969822190145161560200) (lf 141304224751841) (lf 7969822190145161560200) (lf 7969822190145161560200)) (node (lf 1450033) (lf 16912523388) (lf 1450033) (lf 1450033)) (lf 918844288368394372) (lf 17114587295)) (node (node (lf 12819095707) (lf 3178785) (lf 12819095707) (lf 12819095707)) (node (lf 101717107859607) (lf 16912621692) (lf 101717107859607) (lf 101717107859607)) (lf 129207314800843) (lf 130857387475110))) (node (node (node (lf 1417349) (lf 140203773485231) (lf 1417349) (lf 1417349)) (node (lf 127004935774371) (lf 3260747) (lf 127004935774371) (lf 127004935774371)) (node (lf 106115557187765) (lf 123159932829786) (lf 106115557187765) (lf 106115557187765)) (lf 6107586579)) (node (node (lf 30238247673875) (lf 141303956185273) (lf 30238247673875) (lf 30238247673875)) (node (lf 129205167022243) (lf 3391869) (lf 129205167022243) (lf 129205167022243)) (lf 35738221944865) (lf 6241869901)) (node (node (lf 120409073885339) (lf 3195139) (lf 120409073885339) (lf 120409073885339)) (node (lf 132503030849705) (lf 12483354682) (lf 132503030849705) (lf 132503030849705)) (lf 15503794375) (lf 123710025113761)) (node (node (lf 87046200935750735069642768) (lf 3408169) (lf 87046200935750735069642768) (lf 87046200935750735069642768)) (node (lf 31339638497305) (lf 139648178307096) (lf 31339638497305) (lf 31339638497305)) (lf 100344827939109294114947140) (lf 136904835915945)))) (node (node (node (node (lf 1597575) (lf 1941613) (lf 1597575) (lf 1597575)) (node (lf 6644080675) (lf 3506485) (lf 6644080675) (lf 6644080675)) (node (lf 106115288604825) (lf 126455917625396) (lf 106115288604825) (lf 106115288604825)) (lf 6375989319)) (node (node (lf 1433759) (lf 111225344864161882050265136) (lf 1433759) (lf 1433759)) (node (lf 26940786647049) (lf 3277151) (lf 26940786647049) (lf 26940786647049)) (node (lf 69823350956091) (lf 16913350780) (lf 69823350956091) (lf 69823350956091)) (lf 14497136790)) (node (node (lf 31338296188951) (lf 69826975096895) (lf 31338296188951) (lf 31338296188951)) (node (lf 12685025453) (lf 1187973) (lf 12685025453) (lf 12685025453)) (lf 9445602264933595545776) (lf 1008927827197264028)) (node (node (lf 85837127663781805736280084) (lf 3195149) (lf 85837127663781805736280084) (lf 85837127663781805736280084)) (node (lf 1482805) (lf 17046757502) (lf 1482805) (lf 1482805)) (lf 114912455614601) (lf 7047241765))) (node (node (node (lf 188423) (lf 1135039063399416012) (lf 188423) (lf 188423)) (node (lf 29140078370853) (lf 3178813) (lf 29140078370853) (lf 29140078370853)) (node (lf 11584834533905444192282) (lf 139650191573046) (lf 11584834533905444192282) (lf 11584834533905444192282)) (lf 53331750412361)) (node (node (lf 3422724115) (lf 141303419314385) (lf 3422724115) (lf 3422724115)) (node (lf 128105521160359) (lf 3408231) (lf 128105521160359) (lf 128105521160359)) (lf 106115691405495) (lf 123709622395033)) (node (node (lf 119307280507017) (lf 140203706269886) (lf 119307280507017) (lf 119307280507017)) (node (lf 7449600047) (lf 14630821978) (lf 7449600047) (lf 7449600047)) (lf 111063963566275) (lf 123710025195679)) (node (node (lf 6375612447) (lf 3375385) (lf 6375612447) (lf 6375612447)) (node (lf 1499191) (lf 14630920282) (lf 1499191) (lf 1499191)) (lf 50032947060803) (lf 108203214755541699262988326))) (node (node (node (lf 237585) (lf 140203907735787) (lf 237585) (lf 237585)) (node (lf 56627600613411) (lf 3211591) (lf 56627600613411) (lf 56627600613411)) (node (lf 68723570860085) (lf 131954281152576) (lf 68723570860085) (lf 68723570860085)) (lf 123709085556937)) (node (node (lf 1946361877) (lf 2072757) (lf 1946361877) (lf 1946361877)) (node (lf 32438747504683) (lf 3506545) (lf 32438747504683) (lf 32438747504683)) (lf 7084410014100092207262) (lf 122610245001371)) (node (node (lf 32437539397651) (lf 141304224555201) (lf 32437539397651) (lf 32437539397651)) (node (lf 62126769446959) (lf 1187847) (lf 62126769446959) (lf 62126769446959)) (lf 1630279) (lf 53332690051153)) (node (node (lf 14966841503) (lf 3359011) (lf 14966841503) (lf 14966841503)) (node (lf 101167352037526) (lf 98966247473176) (lf 101167352037526) (lf 101167352037526)) (lf 1053962173398221003) (lf 7047274537))) (node (node (node (lf 1679533) (lf 9372026984762366017710) (lf 1679533) (lf 1679533)) (node (lf 100617059360931) (lf 3178833) (lf 100617059360931) (lf 100617059360931)) (node (lf 103916399665325) (lf 16644784218) (lf 103916399665325) (lf 103916399665325)) (lf 6241804357)) (node (node (lf 10256632915856606773254) (lf 208915598770268) (lf 10256632915856606773254) (lf 10256632915856606773254)) (node (lf 1417261) (lf 3506557) (lf 1417261) (lf 1417261)) (lf 11806208975238779502624) (lf 68725718605853)) (node (node (lf 120409073868947) (lf 3260675) (lf 120409073868947) (lf 120409073868947)) (node (lf 132504104607917) (lf 13422878792) (lf 132504104607917) (lf 132504104607917)) (lf 15503843527) (lf 123709890961569)) (node (node (lf 106113677910169) (lf 3522857) (lf 106113677910169) (lf 106113677910169)) (node (lf 106115288719541) (lf 105564391079976) (lf 106115288719541) (lf 106115288719541)) (lf 15906480331) (lf 132506789159081)))) (node (node (node (node (lf 873787397950718084) (lf 68727060930637) (lf 873787397950718084) (lf 873787397950718084)) (node (lf 3422904355) (lf 3424567) (lf 3422904355) (lf 3422904355)) (node (lf 9150418326558640242840) (lf 138550545711156) (lf 9150418326558640242840) (lf 9150418326558640242840)) (lf 14027448523)) (node (node (lf 1187857) (lf 132507192107241) (lf 1187857) (lf 1187857)) (node (lf 89462576903014139050622984) (lf 3408225) (lf 89462576903014139050622984) (lf 89462576903014139050622984)) (node (lf 69823350956079) (lf 139654083887216) (lf 69823350956079) (lf 69823350956079)) (lf 6510288969)) (node (node (lf 48930482233365) (lf 1720444884563509310) (lf 48930482233365) (lf 48930482233365)) (node (lf 15906349229) (lf 11275378728) (lf 15906349229) (lf 15906349229)) (lf 9445602263833815416992) (lf 1826911)) (node (node (lf 14832345243) (lf 3326221) (lf 14832345243) (lf 14832345243)) (node (lf 29140480991253) (lf 11275477032) (lf 29140480991253) (lf 29140480991253)) (lf 128107132035269) (lf 7315431461))) (node (node (node (lf 1237127) (lf 1135039063399170220) (lf 1237127) (lf 1237127)) (node (lf 88253503491431971867082756) (lf 3162431) (lf 88253503491431971867082756) (lf 88253503491431971867082756)) (node (lf 104466222637226) (lf 123157785346106) (lf 104466222637226) (lf 104466222637226)) (lf 62127843418185)) (node (node (lf 3422773267) (lf 9445818464107209818288) (lf 3422773267) (lf 3422773267)) (node (lf 128104984289445) (lf 3539303) (lf 128104984289445) (lf 128104984289445)) (lf 106115691372719) (lf 1794139)) (node (node (lf 101715094446217) (lf 141304359002305) (lf 101715094446217) (lf 101715094446217)) (node (lf 16040468655) (lf 15436128358) (lf 16040468655) (lf 16040468655)) (lf 5167947843) (lf 140202833862863)) (node (node (lf 4228112407) (lf 3490073) (lf 4228112407) (lf 4228112407)) (node (lf 34638307581975) (lf 15436226662) (lf 34638307581975) (lf 34638307581975)) (lf 113813212455107) (lf 131407277777063))) (node (node (node (lf 368669) (lf 132507192058063) (lf 368669) (lf 368669)) (node (lf 56628003266595) (lf 3408201) (lf 56628003266595) (lf 56628003266595)) (node (lf 35738221977629) (lf 119860189937736) (lf 35738221977629) (lf 35738221977629)) (lf 8265082710607389065360)) (node (node (lf 86321931657363) (lf 7986798647) (lf 86321931657363) (lf 86321931657363)) (node (lf 102816082665643) (lf 3473779) (lf 102816082665643) (lf 102816082665643)) (lf 9371810785588483047582) (lf 999920078253801626)) (node (node (lf 50031738707987) (lf 141303419248833) (lf 50031738707987) (lf 50031738707987)) (node (lf 62126769446953) (lf 10201653272) (lf 62126769446953) (lf 62126769446953)) (lf 12027628456416746422278) (lf 53332555800609)) (node (node (lf 35736342749209) (lf 3178789) (lf 35736342749209) (lf 35736342749209)) (node (lf 35737953558581) (lf 109961363914776) (lf 35737953558581) (lf 35737953558581)) (lf 5167996997) (lf 7584161865))) (node (node (node (lf 647185) (lf 9372022478413690945710) (lf 647185) (lf 647185)) (node (lf 6715398561535624495238) (lf 3375445) (lf 6715398561535624495238) (lf 6715398561535624495238)) (node (lf 106115557138605) (lf 15705309280) (lf 106115557138605) (lf 106115557138605)) (lf 6241689621)) (node (node (lf 100615985504407) (lf 1711436585126035516) (lf 100615985504407) (lf 100615985504407)) (node (lf 3288703013) (lf 3408255) (lf 3288703013) (lf 3288703013)) (lf 106115691421873) (lf 68725987057741)) (node (node (lf 981886983818403986) (lf 3350935) (lf 981886983818403986) (lf 981886983818403986)) (node (lf 8855301943827497320592) (lf 15033491552) (lf 8855301943827497320592) (lf 8855301943827497320592)) (lf 40136939708425) (lf 9445746397716005191888)) (node (node (lf 123705863938201) (lf 3260715) (lf 123705863938201) (lf 123705863938201)) (node (lf 106115288719529) (lf 126455112319016) (lf 106115288719529) (lf 106115288719529)) (lf 14832738501) (lf 1080992019110232232))))) (node (node (node (node (node (lf 548899) (lf 130307900137643) (lf 548899) (lf 548899)) (node (lf 8265006124671624773776) (lf 3244337) (lf 8265006124671624773776) (lf 8265006124671624773776)) (node (lf 136901614297241) (lf 139649252048936) (lf 136901614297241) (lf 136901614297241)) (lf 5436465227)) (node (node (lf 9961593105864873607174) (lf 62129856913489) (lf 9961593105864873607174) (lf 9961593105864873607174)) (node (lf 1384489) (lf 3539285) (lf 1384489) (lf 1384489)) (node (lf 9298023808194401632412) (lf 15705358438) (lf 9298023808194401632412) (lf 9298023808194401632412)) (lf 1531274456746983444)) (node (node (lf 12282159251) (lf 141304224653533) (lf 12282159251) (lf 12282159251)) (node (lf 7315365933) (lf 57349) (lf 7315365933) (lf 7315365933)) (lf 141300197744801) (lf 139103322218715)) (node (node (lf 6241361947) (lf 3547567) (lf 6241361947) (lf 6241361947)) (node (lf 3557187603) (lf 16107044871) (lf 3557187603) (lf 3557187603)) (lf 99135754527523827993837576) (lf 9445746396616225063072))) (node (node (node (lf 565253) (lf 139104396091627) (lf 565253) (lf 565253)) (node (lf 11476983971) (lf 3211577) (lf 11476983971) (lf 11476983971)) (node (lf 34638576115739) (lf 119858981978166) (lf 34638576115739) (lf 34638576115739)) (lf 14966972619)) (node (node (lf 1187977) (lf 132507192074417) (lf 1187977) (lf 1187977)) (node (lf 89464347826477860678565896) (lf 3375461) (lf 89464347826477860678565896) (lf 89464347826477860678565896)) (lf 69823216705583) (lf 15101272265)) (node (node (lf 84628054252196339615170568) (lf 141304358887615) (lf 84628054252196339615170568) (lf 84628054252196339615170568)) (node (lf 4228259887) (lf 12482723845) (lf 4228259887) (lf 4228259887)) (lf 5033746499) (lf 69825498701855)) (node (node (lf 14832345237) (lf 3293455) (lf 14832345237) (lf 14832345237)) (node (lf 11363464596172608782372) (lf 12482723857) (lf 11363464596172608782372) (lf 11363464596172608782372)) (lf 8560262142083443769540) (lf 1603340847951675428))) (node (node (node (lf 79790579942186610048679940) (lf 69826572574799) (lf 79790579942186610048679940) (lf 79790579942186610048679940)) (node (lf 6641602578041397330052) (lf 3408193) (lf 6641602578041397330052) (lf 6641602578041397330052)) (node (lf 1548349) (lf 138550948364346) (lf 1548349) (lf 1548349)) (lf 101553901350691461298487312)) (node (node (lf 84672462880915) (lf 974899) (lf 84672462880915) (lf 84672462880915)) (node (lf 6789194545579406164104) (lf 3309935) (lf 6789194545579406164104) (lf 6789194545579406164104)) (lf 105015911309487) (lf 104575551798932480008470554)) (node (node (lf 7969822190145161576596) (lf 141304358904001) (lf 7969822190145161576596) (lf 7969822190145161576596)) (node (lf 16040452263) (lf 2031621) (lf 16040452263) (lf 16040452263)) (lf 598085) (lf 140202699612367)) (node (node (lf 12819112095) (lf 3277083) (lf 12819112095) (lf 12819112095)) (node (lf 93696104730989123407757334) (lf 2031633) (lf 93696104730989123407757334) (lf 93696104730989123407757334)) (lf 129207314784459) (lf 1071984270166769830))) (node (node (node (lf 1417361) (lf 131407411994831) (lf 1417361) (lf 1417361)) (node (lf 88859811120685952352403462) (lf 3162443) (lf 88859811120685952352403462) (lf 88859811120685952352403462)) (node (lf 68723570810909) (lf 16644636744) (lf 68723570810909) (lf 68723570810909)) (lf 680003)) (node (node (lf 810733704834072708) (lf 16712016057) (lf 810733704834072708) (lf 810733704834072708)) (node (lf 102816082649251) (lf 3187075) (lf 102816082649251) (lf 102816082649251)) (lf 35738356228129) (lf 53332555817037)) (node (node (lf 120407194837147) (lf 9482761497348356702400) (lf 120407194837147) (lf 120407194837147)) (node (lf 97318524526761) (lf 12214255623) (lf 97318524526761) (lf 97318524526761)) (lf 127007083520195) (lf 12986944728738332016672)) (node (node (lf 53330676293661) (lf 3227943) (lf 53330676293661) (lf 53330676293661)) (node (lf 31339772715033) (lf 131951596797976) (lf 31339772715033) (lf 31339772715033)) (lf 6241755205) (lf 132506789404873)))) (node (node (node (node (lf 1597573) (lf 1071986469458493610) (lf 1597573) (lf 1597573)) (node (lf 2617548835) (lf 3391797) (lf 2617548835) (lf 2617548835)) (node (lf 101716973658265) (lf 109963242962996) (lf 101716973658265) (lf 101716973658265)) (lf 5302214727)) (node (node (lf 1302663) (lf 62129454063665) (lf 1302663) (lf 1302663)) (node (lf 31339370061863) (lf 3440987) (lf 31339370061863) (lf 31339370061863)) (node (lf 35738356244535) (lf 139653412798566) (lf 35738356244535) (lf 35738356244535)) (lf 14966907031)) (node (node (lf 18143619768341) (lf 1153060608667254972) (lf 18143619768341) (lf 18143619768341)) (node (lf 12684992683) (lf 139269) (lf 12684992683) (lf 12684992683)) (lf 141300197728417) (lf 139103322218701)) (node (node (lf 4093878293) (lf 3227913) (lf 4093878293) (lf 4093878293)) (node (lf 3959840803) (lf 16912449543) (lf 3959840803) (lf 3959840803)) (lf 110514274869385) (lf 6913024067))) (node (node (node (lf 1613957) (lf 139104127639725) (lf 1613957) (lf 1613957)) (node (lf 2751766563) (lf 3440955) (lf 2751766563) (lf 2751766563)) (node (lf 11584834534455804051482) (lf 131953610063926) (lf 11584834534455804051482) (lf 11584834534455804051482)) (lf 16040845519)) (node (node (lf 1204243) (lf 132507057856721) (lf 1204243) (lf 1204243)) (node (lf 101716705222823) (lf 3506533) (lf 101716705222823) (lf 101716705222823)) (lf 96111964126363120197550110) (lf 14564270233)) (node (node (lf 101715631349911) (lf 140754602934462) (lf 101715631349911) (lf 101715631349911)) (node (lf 7449468971) (lf 13422362629) (lf 7449468971) (lf 7449468971)) (lf 13356277955) (lf 15101321435)) (node (node (lf 2214846491) (lf 3211543) (lf 2214846491) (lf 2214846491)) (node (lf 11363464596172608667668) (lf 13422362641) (lf 11363464596172608667668) (lf 11363464596172608667668)) (lf 8560262142083443769480) (lf 108203214782563847118798918))) (node (node (node (lf 6198790635083801870468) (lf 13503521126143398363182) (lf 6198790635083801870468) (lf 6198790635083801870468)) (node (lf 810742502202318980) (lf 3547567) (lf 810742502202318980) (lf 810742502202318980)) (node (lf 68723839311931) (lf 123158187999296) (lf 68723839311931) (lf 68723839311931)) (lf 123709085573321)) (node (node (lf 1946329107) (lf 1666396739890462770) (lf 1946329107) (lf 1946329107)) (node (lf 8560118009301034123400) (lf 3441009) (lf 8560118009301034123400) (lf 8560118009301034123400)) (lf 140200551866527) (lf 122610379350219)) (node (node (lf 1269787) (lf 141304224751809) (lf 1269787) (lf 1269787)) (node (lf 35737416622125) (lf 17046683653) (lf 35737416622125) (lf 35737416622125)) (lf 109964384813188) (lf 9371954918371161129118)) (node (node (lf 14966579355) (lf 3211553) (lf 14966579355) (lf 14966579355)) (node (lf 105015642742935) (lf 17046683665) (lf 105015642742935) (lf 105015642742935)) (lf 129207314768067) (lf 1908841))) (node (node (node (lf 1679493) (lf 140203773452495) (lf 1679493) (lf 1679493)) (node (lf 100617059377319) (lf 3342667) (lf 100617059377319) (lf 100617059377319)) (node (lf 106115557187757) (lf 126458467762266) (lf 106115557187757) (lf 106115557187757)) (lf 6241853523)) (node (node (lf 30238650343447) (lf 141303956054201) (lf 30238650343447) (lf 30238650343447)) (node (lf 837765199746654370) (lf 3416479) (lf 837765199746654370) (lf 837765199746654370)) (lf 96716463925156082222497824) (lf 8389369947)) (node (node (lf 102815008776339) (lf 3219847) (lf 102815008776339) (lf 102815008776339)) (node (lf 132504104607919) (lf 12885426183) (lf 132504104607919) (lf 132504104607919)) (lf 13893165251) (lf 141302345490593)) (node (node (lf 87046201075363972919820304) (lf 3424553) (lf 87046201075363972919820304) (lf 87046201075363972919820304)) (node (lf 35737953443865) (lf 98967321215016) (lf 35737953443865) (lf 35737953443865)) (lf 14027432139) (lf 128108608430249)))) (node (node (node (node (lf 1335443) (lf 8389533805) (lf 1335443) (lf 1335443)) (node (lf 2886000675) (lf 3522869) (lf 2886000675) (lf 2886000675)) (node (lf 136902151184553) (lf 15704948788) (lf 136902151184553) (lf 136902151184553)) (lf 7449731143)) (node (node (lf 1695903) (lf 13577312605488510795824) (lf 1695903) (lf 1695903)) (node (lf 31338833158153) (lf 3318163) (lf 31338833158153) (lf 31338833158153)) (node (lf 35738356211759) (lf 17047568510) (lf 35738356211759) (lf 35738356211759)) (lf 122060287819926)) (node (node (lf 48930482233367) (lf 69826438225983) (lf 48930482233367) (lf 48930482233367)) (node (lf 15906250925) (lf 10200743941) (lf 15906250925) (lf 15906250925)) (lf 9445602264933595545760) (lf 1135030266232520860)) (node (node (lf 10805813403) (lf 3244301) (lf 10805813403) (lf 10805813403)) (node (lf 31339638579237) (lf 10200743953) (lf 31339638579237) (lf 31339638579237)) (lf 128107668906183) (lf 7315677253))) (node (node (node (lf 319495) (lf 1135039063399415980) (lf 319495) (lf 319495)) (node (lf 3020234789) (lf 3195197) (lf 3020234789) (lf 3020234789)) (node (lf 105016045559963) (lf 105565599039546) (lf 105016045559963) (lf 105016045559963)) (lf 62127843434569)) (node (node (lf 5570207763) (lf 9445818464107210014928) (lf 5570207763) (lf 5570207763)) (node (lf 128104447402121) (lf 3424615) (lf 128104447402121) (lf 128104447402121)) (lf 106115691405487) (lf 136904298930329)) (node (node (lf 119309428007063) (lf 141304359002361) (lf 119309428007063) (lf 119309428007063)) (node (lf 11879702699) (lf 15033171973) (lf 11879702699) (lf 11879702699)) (lf 1613893) (lf 15101321423)) (node (node (lf 2080595991) (lf 3408153) (lf 2080595991) (lf 2080595991)) (node (lf 34638441930775) (lf 15033171985) (lf 34638441930775) (lf 34638441930775)) (lf 1486230763086635074) (lf 108203214782563847118569510))) (node (node (node (lf 368657) (lf 132507192090831) (lf 368657) (lf 368657)) (node (lf 30239724216359) (lf 3227975) (lf 30239724216359) (lf 30239724216359)) (node (lf 68723570860077) (lf 16644571200) (lf 68723570860077) (lf 68723570860077)) (lf 132505178579145)) (node (node (lf 3556974613) (lf 16913465524) (lf 3556974613) (lf 3556974613)) (node (lf 32438613270563) (lf 3359091) (lf 32438613270563) (lf 32438613270563)) (lf 9371810785588751548590) (lf 122060556427466)) (node (node (lf 50029725442067) (lf 141303956250849) (lf 50029725442067) (lf 50029725442067)) (node (lf 35737416605737) (lf 1105937) (lf 35737416605737) (lf 35737416605737)) (lf 56629748359235) (lf 53332690051105)) (node (node (lf 8191210140627843104918) (lf 3391779) (lf 8191210140627843104918) (lf 8191210140627843104918)) (node (lf 855785096552431766) (lf 100065759117336) (lf 855785096552431766) (lf 855785096552431766)) (lf 1053962173398212802) (lf 62129454243913))) (node (node (node (lf 918828892453732484) (lf 8855513644349823500462) (lf 918828892453732484) (lf 918828892453732484)) (node (lf 127005338427555) (lf 3211601) (lf 127005338427555) (lf 127005338427555)) (node (lf 103916399665309) (lf 138553095848026) (lf 103916399665309) (lf 103916399665309)) (lf 6241804309)) (node (node (lf 87421443301523) (lf 208915598770236) (lf 87421443301523) (lf 87421443301523)) (node (lf 3288703019) (lf 3539325) (lf 3288703019) (lf 3288703019)) (lf 11806208975238511067168) (lf 6510321741)) (node (node (lf 837756402579759250) (lf 3285391) (lf 837756402579759250) (lf 837756402579759250)) (node (lf 132504104607913) (lf 14630469639) (lf 132504104607913) (lf 132504104607913)) (lf 8486430125394151096454) (lf 123709890896033)) (node (node (lf 123705863954585) (lf 3162411) (lf 123705863954585) (lf 123705863954585)) (node (lf 101717107974313) (lf 109962437656616) (lf 101717107974313) (lf 101717107974313)) (lf 14027432133) (lf 136904835670185)))) (node (node (node (node (lf 1089541) (lf 68727060930605) (lf 1089541) (lf 1089541)) (node (lf 6644129827) (lf 3473719) (lf 6644129827) (lf 6644129827)) (node (lf 9150449853405299277976) (lf 139650057355316) (lf 9150449853405299277976) (lf 9150449853405299277976)) (lf 14027448519)) (node (node (lf 139273) (lf 141303419363565) (lf 139273) (lf 139273)) (node (lf 89464347826477860678582308) (lf 3440993) (lf 89464347826477860678582308) (lf 89464347826477860678582308)) (node (lf 69823350956063) (lf 16913465468) (lf 69823350956063) (lf 69823350956063)) (lf 6510288921)) (node (node (lf 48932092846101) (lf 1720444884026638398) (lf 48932092846101) (lf 48932092846101)) (node (lf 8707709976289488486564) (lf 12080021509) (lf 8707709976289488486564) (lf 8707709976289488486564)) (lf 1597507) (lf 53332690034767)) (node (node (lf 10805813397) (lf 3162383) (lf 10805813397) (lf 10805813397)) (node (lf 33538930286629) (lf 12080021521) (lf 33538930286629) (lf 33538930286629)) (lf 128107668906181) (lf 1603340847951921220))) (node (node (node (lf 1368199) (lf 1957999) (lf 1368199) (lf 1368199)) (node (lf 95119098552483) (lf 3277119) (lf 95119098552483) (lf 95119098552483)) (node (lf 104466222637210) (lf 126456320278586) (lf 104466222637210) (lf 104466222637210)) (lf 62128917192781)) (node (node (lf 5570256915) (lf 9445818464106941382832) (lf 5570256915) (lf 5570256915)) (node (lf 101716168319113) (lf 3178861) (lf 101716168319113) (lf 101716168319113)) (lf 106115691372703) (lf 52233044189211)) (node (node (lf 119309428007061) (lf 141304358969585) (lf 119309428007061) (lf 119309428007061)) (node (lf 11745452199) (lf 1916933) (lf 11745452199) (lf 11745452199)) (lf 5167947843) (lf 140202833862815)) (node (node (lf 6375596055) (lf 3522841) (lf 6375596055) (lf 6375596055)) (node (lf 93694038668630720082395158) (lf 1916945) (lf 93694038668630720082395158) (lf 93694038668630720082395158)) (lf 120410416455883) (lf 128108608413863))) (node (node (node (lf 630813) (lf 132507192058031) (lf 630813) (lf 630813)) (node (lf 56628540137507) (lf 3424585) (lf 56628540137507) (lf 56628540137507)) (node (lf 68723839311925) (lf 123158724870216) (lf 68723839311925) (lf 68723839311925)) (lf 8855378520966094717072)) (node (node (lf 99516071190675) (lf 17249018089) (lf 99516071190675) (lf 99516071190675)) (node (lf 129204361732267) (lf 3506547) (lf 129204361732267) (lf 129204361732267)) (lf 9371806279240076607646) (lf 120960977551514)) (node (node (lf 10404224882845128286226) (lf 9482770506747171700960) (lf 10404224882845128286226) (lf 10404224882845128286226)) (node (lf 91880723694654925561987088) (lf 11274616839) (lf 91880723694654925561987088) (lf 91880723694654925561987088)) (lf 12027736542807803314182) (lf 53332555735073)) (node (node (lf 53328528793625) (lf 3195173) (lf 53328528793625) (lf 53328528793625)) (node (lf 31339772813353) (lf 119856968712216) (lf 31339772813353) (lf 31339772813353)) (lf 7315497035) (lf 7584161833))) (node (node (node (lf 647175) (lf 1974385) (lf 647175) (lf 647175)) (node (lf 8486285992611741450374) (lf 3391829) (lf 8486285992611741450374) (lf 8486285992611741450374)) (node (lf 106115557138589) (lf 131956428636256) (lf 106115557138589) (lf 106115557138589)) (lf 1531274456747098180)) (node (node (lf 10671562903) (lf 1711436585126035516) (lf 10671562903) (lf 10671562903)) (node (lf 4094042157) (lf 3441023) (lf 4094042157) (lf 4094042157)) (lf 106115691421857) (lf 68725987057693)) (node (node (lf 1286173) (lf 3416479) (lf 1286173) (lf 1286173)) (node (lf 8855301943827363070096) (lf 15435874311) (lf 8855301943827363070096) (lf 8855301943827363070096)) (lf 48933166964745) (lf 8302034753247350751392)) (node (node (lf 123708011454621) (lf 3309867) (lf 123708011454621) (lf 123708011454621)) (node (lf 106115288719513) (lf 15704850472) (lf 106115288719513) (lf 106115288719513)) (lf 15906480325) (lf 1117020816129196200))))))
set_option maxRecDepth 524288 in
private def p2471401 : Prog := (q (q (q (q (q (q (ReplayFast.packedGroup 6 0x2c8c1c08117077a28d24b9c4011c01045e08c8deb022e350c69a8d988003046434d80eb161e00045838ce3164638044698405163e2c6c34f8b371bb62d3c6dd848d037a127407a89b112e60f644d18251010e27ac3028d9313122be46918b3b1ba7236442589189a472c44584827b1a4536ee6e98b3b11b236ea6e9c69b0d2a15b46eb49ef95ca27ba6ddc69b1c02101458d86930e3a1f546a8891d1b37356c5534d239b36026a4f5c025004600844f58a0d053a138c1d74ce396222c246dd8d23091a126c6718b4e9a4703ac6e981190d3603ac46d88d311a21a4c58f8d23169536ee08c81171b76126c6f14de5875e373671388f89b7700940118dbb169e37345a588d3163e117c2798dbd075d36ee6f288d3163e1a7c59b894d12ae2d2c6dd8b429c5b2be44c48aa70f4527f61f089fc9c5715b434a4d51804e00946a84def906237ba714c4c11b21389e6588a109c4b32c45404e23908238863c487ae9c3f1e243da4e1d902e1e9a70dc4b507a5386613987c49c2f132c21f4e15955227b2709c74b1c2321bc4954e0f8ada1f0a6bbc2731aed383648c8e0b9ab62a6a704c0250046008409583af1c0f37d44db4e0584a20f62701c6070b6d38065888b091bff1a4c34a83d507a607543158dfd868a026a6fdca810ed2260454f4cf399e62be26fcc4bf07a537de2aa87ae9b7b37d45234d798c1a246251ac0250046234c58f8dbd1af227b2235ca3508d536f634d8dd7004a00846de88f1082e1a5458d856d05461f5459d4dbd804a00843e787f71b7937d65778a0e9be71a9c3494de99a722ccc6eac72f0d25350601280231a81374e6ed8b4e9a6b2d1c34d82510d422cbc6ea8d3511e22cec20b8dd29a8703ac01280230042231c46e83b911b62cec5a38b4f1bd204ac4db897f1a8537a634d8de89be32974554caef155137be41980769bdb33444f549bd954a26f26e7cdcf163d34fe69f8b029bd71a7c59b895b168d37a634f86a1166e2cbc39c8de09bcf1ce44974de591b62d1c6f1cb4f12821a7c59b4d9d9b3a247459d871d1bc315b434b4ddf888e10fa6eeca1915f62912691c71d08be348c48e4ddb8d361a7c6c68b369bab094469a8dd49bb313cc22f89fc93832b9c4e04dd78d422cba6eacb3b0fee374e12d8b1a9ba3262457c8d931239373e4698b469b9b24dc5a34dcb83aa13726e4c91d0c32246a6e3c7430db5371646686829343021c0b089a113872ba44e14ce3925a24bc3a68ce29b87205c3e88d249b8328344c48af9123936fe1bb851a8dbb1cc42e686dc9b7b0a8c58d4dbb804a008c22f83af141a283c508898912fe260457c8a4715e2246c278888511ed36e632988bc9b6f113c47c4db594260a8c4f8c98313e1338e6718b3e9b67233c5068afb15ad36c63a085cd0dc136be239843e9b5b009c0118dab91a22d2c6d4c6f90d0d369e1fe83d69b4b216c4964da384e60f626d0c5730d312bb65778aec9b3f101413983d49a73009c0118d389b3b255c48d88411685366e39d86929b3327f4012802307020eac1e08d9799a228326cac97f1569364e38e86929b230fd41e94d8f8cb61e126c6c7390d25362e3a286989b130ddc28e4d87880a0f526c2c5cf0dc1285e4c38a169b07105c1bb82ce9b0328346bfc98915f2246a6bec48100ed35ee46c891c9af32bbc50783aa9aef0fdc1ea4d75930a2a126b9c97f15521e8a6b8c6831adf2ab45698a829adb0eac6b5ca851ad32a9450a4d6794ba35965778a7e9ac721042c5891b1ac3356c52d4d5f9a0a284a6aec5550d31356e57d8af89ab31d0c34c4d5792ee05826aac6e911f1354e2ac87ae9aa31e243d14d4f940625ac4fb82d89a9b28546a5c985150a1a0a4f3cae313cd35264688b4a9a8f10b4515c9891455351601280230755350e5078d41875627f269fc58714c726145314d3d8ada1f2252bcae314ad34ee04389a112de27e416c4d398cca1a0a4fec8d3163d25de4e3897713fa0b6269bc3fb07a934d62b687eb0f9134ce4e38d31958a27f2697c38308aa0e9a696c38107be096c1d587b51a572834694cafb1565349e2a387a29a4b1e243d04d2387022be457f8989130228345228a1d075213cc08783c29a3318b468c4d2190e218b404d4d1f85da204a68ec26d0fda1f2268dc853102534661a4809a9a2f24fc4954d158bea1b7a689c2dd088134465f080d71825343e50f8ab995a62ae2686c4cf0e9a24d2685c1a9087d34260ba86da9a0f12e421f4d0593062ab2681c23917f5340612d83c099ff18044054cfd920624aa67dc69b0d2132f665e8c8299f321544964cf792da002267ac97f14fe1a02679c98914f9334e004823b19a533c6385807699df13342224ced88f63332675c80d10260c742fa807699d31abc34a4ce7868a08a2672c8d11905338e436886b013533864d08cdf80c626564b7899499bb25ac068896992d2002266dc5cf102133660688cd781b233560048cd380c625a4573899299a32bec50c4ccf810e190c4cf8ae714e93336417882d00ed332e2e68cc98e8e1b5a663c46d087d331646d84a51235330e40b8cc188be23da65fc56d0d2132f64688c809977151c62f4cb98b9214d265bc25f04c232d6004808712da2ba44d04cb39342021a658c98115e132be298880a995b15543da4cab82021a52654c04d0599329e64587d1193132960bb800b00ed) (ReplayFast.packedGroup 6 0x123c1e14e878df63a16333866919a93a0e50c8afb136925b6574896c99ef0794092496f92de150467b4ce199c2021a740c30305fa13e273fc381078539f60f0849909ed39ee06983a89cf311242794e778fde1f0a4c9c99300c539d61398e509ce7035c3404e718a8e1e7a737c48d087925ae6b8879e92d325ac4b44e6d88be23e2735c0d7075139a62a3879f1ade19fa733c087109e269c54b8ac69ccb230c11c8e611abe1e82731c495123d398646380d704720fb41d54a6795ce299a72fc5310be2154272ec7891916214c649498991f22bac4c48af91989396e1d583ad07b6111c28e4e5987fa395e13982ce9afb120c6be4e5590be394e13b87c49ca30ff41e84e4f8ada319a726c1ff0e221e02725c92b125e131468c4e498fc61f64633856d191536362ba8d8c9c8f15cc72387c30d32217c42e81090135391e00d85730f861f2442f827c9c8b1ab43548c5e9c8717f42a84e379c6e1f743ef8bf69c83217c45f4e3f815202b45dc86a90f0938f60338069015a20ec4604e3b8fc231aa71cc3ed008a04aa71bcc650fc2300271ace3318c21f845fe4e338fa61f545fb4e318e4231d2717c6e10dae1a64062870d02ed380634985910d3137fe0e281d10a3133c63868cf09267130c43189329bf713044974deb8402052a6f4c6b50f09283e2b587c2930b26145074de58e6e1df26f1c7e70f89376e12882a29bb30ddc28a4dd791820cf445b497f92fe2a743b14dd184d20b326e7c5690d2936ee13583d494c32b4c5304dad8e6e366e2b486969b1b21743e14b0784a21f32556c27907a9260e12883c093030b4419c82cc877309443e24001968e26045838000876f09441ea400181d6366c0008b170d620f6c4c18b371a922a9c4c48af91c021a4c6c68b230e3a2d3c1dc83b71239260e6a48aad13062a0c4698b1f07b636b434e8b2f1c021fdc59183df1635366e1ed88f100021ac458b4b0793022d1c6e78d9b1656256c4a7894312b22cdc5a58b4f16860f6c0008b1701d61ac45838b2307720edc349871d1b57205c37c891d1b3f366447a4d9b87b60f745838b229b33356c5754b0780022c5c0758b1116121ac46ff4981968e26045834d4991a22d2c3e78027004a35226bcc8551a2d2c1e4698b1f00022c5c0758027004a008c3588b071c0223c459188d10f9e0e045a583ab1426260c5568d499af21e9c40b8b42960f000458b86b111a62c7c07580250046101c20c8b2316560e041d58a0d13122be43498b070e3a2cdc6c68d89169d2c1e6d58d48930b2bbc4f64981968e234c58f8001162e03ac01280230d6226046cd8985166e256c4a68de9160e2caa4c2c025004623445a589a90df236ac5428d991656261422a8a15164e0eac70d8d9e9b57117c37c8d989b3f0e045914d9b968e26040008b170d62234c58f80eb11a21a4c34a8b4b0e3a366c59b895b0e5e2cac599845f0dde36626cdc027004a1a7437c8b2f0ada2cec3c48d9908be11545958b271286256470d8b4f16862c8c46d8841102e24646cd87a49b3b2bec5534d99804a008c6f2498180022c5c35888d3163e03ac0128023080e106420d8b2316562c6c1c083ab141a283c508898912fe260457c8a4715e2366459b894d12ae25045a58b43169e117c1ae849b09e13666349871d1b122d3c49b874316962ccc22f8d549b13236c24d891c9af734a45534d798f9e1f946a88b3a9ac7021c2578d5d934a2b1451f4a3795d228da000c001168d350e42d892a9a83182c6bc4d35881236224d4c027004636a24bec08712fa26a24fec455085d160e5598afb14b5000600080eb0b0627f435486ad166e2cbc4698dad163e2a0c1f083ed13062c8c58d8aad1b3e2cec3e98d5093fb0f6c70089fd1645348e6fd868699c729fc5778a9c92e7236401380210c821f5c6b145838002160c4b986a9166e0094011802119c62cac46988d111d236b458f8b4b14fe2a144bf8985136e28540958d41075e34bc0ec844707022c9c28b84b516452c3e508842f130228ba4b9c00101d600940118b0f1656234c4b98b1f16460e041d58a15130a2a146f48dad166d2c3e0758001004a008c5878ce3804e008c01081e9025626dc4bf8a7f1b552c3e59b88d311a237a458f8b0796962a1422f8985142a0eba4fac52f0aed160e00080270046160c595895b129e256459b8b4b13ea2d0a2c1c001004e008c0108583169e250449b8b37169607a409589b712fe29fc6d445838b061234075849b164628d647183d28b0700042c18b2b12b6253c4ac8b3716962d0c013802313eb1be434389eb9502260457889bb902e23d22c1c00101d6009c011802113d61aa43568b37165e07a409589b7137226ec4bf8981130629fc54f8a610d0e1be45a5894b168619043b385830e3a35724f5c001004600844f58b4f128224dc59b8b4b03d204ac4dc8981149237624f5c00101d6009401089eb165e27d459b8957168637a453f897f13da28d446d88d916462cec6cf8b1b06ba1f8c1534a359ba229f24fac027004600840f4812b136e26e44bf898114fe2a7c34386f91696252c5a186930c821c743b349eb93d62cdc6f48a7d150a26244c28af9142a36744638d4093d7008c01081e9025626d44c48af90d2a1a4c2b6871d1af62cea08cc175088900060008b46822f261c4fa400182321a6c0758001165637ac4698b1f12e6)) (q (ReplayFast.packedGroup 6 0x3ec60548fb09fab00ac7ea4f5f8be23d7a72fc02f1cbd40ce3548690a063232c1c5823d0f4140be185837ca05b07a41f584f2a05706a438d902980ea122a813c04d0295409632485a8a04715d43e64af995f2246a810c5cd1015407e0fd851ca03b18bc31088bea03722e431188c0a03315ec44850178b9a1b5a80ac5cd10ce202a809c5cd0c6140463538690a01f01340a6500d900e1b7a805c173087d40261d38a1195ca2842803c1970a2d40160e7843ea007032c0925001905220ac03b4fff85ca10f24cfc99f010d3ff6399892e9ff71c7431987669ff31bfc7fbc46711f13fd619a833307813fce2568ff18e4e24727f7c1910751266e0318a9713353fb6464879e8ef71dec4604feb917217ec45f4ad195a22b4c55043bd877a04927f4cf9f11213f9e0ff85189fcb1cbc3484fe38ada39da4b6c96d00113f863db80eb0aaa1a5a7efc35f132b018c4ca8a049fbb09c43e44fdb85d610f27ecc44708793f5e3fb86b911e13f56061819901cd3f4e112824c9fa3089c21e4fcf95f2224a7e6c04d0d72052a7e5c6e911e93f266cb83c49f8f0f14115825105913f1643289349f8720fc49a4fc1867e11126aec8dd04be1e443d844b1908621140438d5d09613efe3fb8fbd8d5a23c27ddc2ed08793ee62b286949f6f17ec2d44fb58e3a1a427d9c74312693ec60e1819704093ebe0ec87669f5b065c21f4efd902e3e82559cefd15653eae4ad8fa98fee23c27d3c5cb0a693e964ae865b117d3e8e31985ae9f43224c7cfc8f71f3b2bb45664f9b888a10f40cd8cea906f226c40a880c906b20d403a883694a72b9c5294f998f12236442087b09f2f09cc1e84ab795ca2adc3d84f958fbe3aa27c9c389094a10ba7c8ccc512363e3e24a8c2289b309e41ec44d789b2025426b4f8d95e22a7c37f88f903161d8a77fceff19893e2e4658f3f12353e265fd8c7f190a30f41ae849509e13e1e2648d189f0b1c3c3888076857f0b0415f85b0890b01cc03a84849f07075426d4f81897e03f41e94f7f9882113c6294f7d8bf61972734c7891cd13dee1f18f798712123c1e04ad995b2233a6b3c0450cfe359c2c34df19be2161a7aac8dd04b63d543d74dfd807e37f27bbc863099a24b27bac54718c53dce1b68863117d3dc634e86651d4d3dbe1c1838118413db62698f6b8e9a24ba7b4c2391ec236727b3cb8d01353d960e886989ec71e246434e159c2a0a8a4cfcae7133d3d866af83a69ebf14c42e94d7b8f5e35ec3cf4f5d90b62f12561cae715853d6e1c183a69eb319fc6b787a29eaf132c1ec4f559a1e0f027a9c7d10a8e16047a8cd670cfd3d3e49b892a9e9b0d7444d4f4b8fa21e7a7a4c8170a8e23d4712867e95032b945404f478fba3d1647a8f4399621e82555cae5155538fe5e488d11c7d26e657289b89e7f3cfc5804e3f9c7e2f2403280690d521c6a79dc49b1d213ade2798ddd078538fe75d8bc90d2603ac71f8ba5179a02b4054806500d21b8c38d87851282256c5e88bad11b6126c7598e91870239b41ee8f409c7f2f345e48ebb0dc63cec3a886a91c7e3bc44ad8b99175a237c4698ba108be035c1f58e6d15e22b9450883af1d6e08ac7488b9c9dcb1e243ea8ee49e0b205c7118f0511e9297e5728a5e9e832bc450e83c29447293c5114f3f95721eba79ec019018a293279dc06500d21c6a79cc0190ae6042c34c4f3790ca24aa738c789102e39c279ac83f10193cce2a386869e6310542894f2f84720eaa6a1c9391a8529fe3e787f314fd3afe05680ab1d7d3cb63e888d91c463b2c48e4f1d815a02ac40a8f1d11753cae13687c49e5320fc4054f27891a0f42792cb0111323c8e5698ad094ff29fc3d84d698c821602542ca851ad20ea2790c4951235268e4d180869e3f17742db4ebf907e3afc45e4f1d90a62f0278dc83f11793c6670587629e2f21945e04f15927a37ea551caa515453c4e00c817514993c464a180ab01521304787c4010a353c3622a88f89e17132c4964f09844e0bc2783c815117a21545e04f059a522baa781c8f904723c0657b8a17074d3bfe4488af995f23bf657d8aca9df721ec4054ef99b3223e277bcd9912313bd63b188f91de72bb454e4ef18152029c0808eef880e052a776c7ed17393bae1c083a69d4715547514ee79dce224a774c0eb0d293b9e41f892c9d5724e47554d9d8472349250ccd9d14313b9611c87a29dc71f9445f4ee1907e246276fc28911253b7640a879e9db702b40538ed98ada1fac35685ae9d631a7c7584ed781ae0eaa76ac25b0f613b4e34e86410ec13aee7578eba9b2b096c46787b11b2a2b62768c49b1b123b3e1e08ecd95fe28765728a1c9d972bfc764cae5156d3b1e11c83a71abe349a762cb031aea19fa761c10107fe052a760c83f10162f0275fc82717813af6080814a9d7701a4032871b0e5e1c6253fc25b173925fe4bf8a7e9d573aac5e04eb9888e23e275bc8d1179a117c11c83ae9d6b15542d44eb391a62e82758c1e90ec53abe4688bc89d5b234c5e44eab815a02ac42a882711793aa61ae88929d4f151c33f4ea5907e22ea751c83f0f5d3a860ef87669d3f09e43e64e9d84f21f2274dc5d30dad29362e986e0930f261c5264e998ba61b7a74bc389078532c66588aaa9d2b19044484e938c82226a748c0ab014e10141684e8f87ea1472746c28909e13a2e2a2879e9d13) (ReplayFast.packedGroup 6 0x27ec16c509782ba335284ac6410b11424e05280a10ecd2ed65da80150022004c5444b5786ba2d5a848c383149d423e0c0815ea11b2344651508b9362268a844c8d11809421e8189085949e2bf2841c1eb12f6274a536c1eb0b6e29b44e9508191a231da83fc3831aca37d452783ab1eb61e2c3c680d901a211444b4899320fb1bdc83dc5490cfd41e62db897114d541be3c5906ea0ef27340f550758cca1b943b087631a8226644e981eb03020624364868120e72a045474dc1892a37045b65071938632ca837c78d196941b652885b696db11245b6506b87120f0281bcf8f206d41a664086e918e9419e3a5874d00294196310862b0b5d418e247844f09e141861768f9aa0bf2d1c6408b8b178e32645f487630ec207940ef905d8c7e18e4670505b990a1ba463c50598392081282bc343068e08a282ac2770f99414e6188c4520623282828c2ed20022032827d0011015413604c862710262d74177504b8fce1f0a824c041007a1a52823cbd920622f5a822c1e90ec9410e63e86e918e141060858694a07f40dc7c7903111b230aa81ec495094a308a7c7c91d20623e3a81dd031185940e60e78176a06f30dc6c48c20a06b205c648503191b6129448e502f99022fa43518c6680a7029c0294fd39fa62fc41f28bd29fa70fbc1f18bd69b5f205c6d74f69802e0cfc177806700212e565ba8c08961b2c345ca88f49c47041c1e94daf93762e5647b845518261ba46084b9186f60c5c5c6c30b10192e2622a881716ea389c47b4b8580e605da5c0c041007e1f325bec80b16ba20f2123c225048d2de65ea840718112dd611c8d2e96e31f445fe4b0d961a23d25b6c38316d30fa411c83a696cb123c1f184f096c3173c29a4b5d90160c444094b5791ba2d5a5acc1e907de13e2123c30d048d2d5e1c4848f07c6096c1e08b359bba13c2586cc3d0dd230ea584c2371a492bee1c0903095df1f547b44ae98fa2388a00ecb4500392b865968ae095bf2c9456f4add969a2b7256dcb3915b52b665a48ad895af2d4456b4ad396822b4a562cb3115892a965908aa4952f2c6454b4a91967a2a42546cb1d15192a2e5948a8a95132cd45444ae7896a36ba04dcb15013529ce58a8a7294e32c4c538403b805200ea018cb0b0061290e00f8a4295cb00b47e94ae3866e40ba029c02900a5013e014804e80a300a40284049813e0122023c09f008d012e04f804a809300cc02440478066011a025c0330095026e586809a802b005404d40138026026a008c011013500765c4801c95c32dc400e4adf96d2007256ecb9100392b6e5be801c95b32e3400e4ad7972a0072569cb8500392b165ba801c954b2d9400e4a9796ba0072548cb8100392a365b0801c95172db400e4a8996f20072539cb59003929c65ab801c8123024400e408f811e0072020c041003900fe01f801c807700ec00e403180620072521cb090039024e049801c807b00f400e40639486018a004ca430011021e54b808692f32a5c4bc4991952e26424cccac5133125ee562897a92eb2b144ba4a6d958a29b21c9cae3072525c6571897094d32b8c54449e195c627824d8cae3136126ae57189aa931f2b8c4c74a5195d229a24fccae913f1277e57489de947b2b9c51e49f795ce27da4ebcae513ad269e57289a6949f2bbc56c452d95de14b24e4caef139128ce5778a8c945b2bbc51649d595f627524d2cafb1349282e57d8a8a832b293c0ca4a01949e28ca4dfca4f137d276e5528a9086132b4c184422195a60882467cae1119d276656f88ce93af2b6c46749d595ae233a4e5cadd119d186e539861a8bdb29c42f6452d94a214b21c9ca0b07250c2650083088443276c11049c993ae08824d3c9d9044126964ea8220832b272c0ca499d93920652043c9a7010d26664d2808680c726740314997932e018a4bdc99900c500264bd800892f325e4004497592ea00224b8c97100113c163e88f049a5b237469644b1908212c2763c7e11d8d3d1e40b8f469da3236c7684a7f91ba29fa6bdc7891af539a63e98e689c8f00547234cb7806e32da7c5c8c71f1539c63eb8e709e73005479c4e4b8082392a7f9c8db1fe5388e46c8e229c7b02ac71e4fd788363f5a7ccc7d11f313e1e0208f869f9b106c7e64f8187fe3e026cec7d51b3924ce4a389329c9b25547264d2180823482079c03501e50d8e051836286c3028c1b0436581460d920f5c0a103d507be05081ee83db02840f6435f81460d7a11ec025047903d601a80f484cb00dc1324263806e098a133c03704cd157601c855c8ac300e42b0455f8072157a321c0a50c8501260108048808f00840234647814a191a322c0a50c89012e010804a81b7008c06d4fd3861a3f4a817c0ab205d3df60568f7c9de31ac477849f5808227d2721c02f1c85198e05686628aef01042bb454f805e153a029c03b00a51976056865c8cc302b4330465f815a197a072c02b01c9039e01580e686f702ac1bd437981560de21bfc0ab06fd080e0548202841302a4104404f8076013a105c0a90415014601d8050840b02a41024d1980823462085c03d02150a0e01f828284fb00fc13e40e9805603a21bec0ab06f9093e016824e840f02a41034281807e0a02142c03f050909fe01f827e8aa300bc2a8454d805e15322a9c02f0aa50936016824c849300b4124424b805a092a123c02d048d))) (q (q (ReplayFast.packedGroup 6 0x5844b8916785ae10ca3c9c68313aa1e343c4879304ce213c1ac829ea2cb267c53a898b19664434526916522c21d8402f80490c8a1f7c44582a6a2c7458c618515798622f1c5c58bc916922d1c1c1871d0e4a021c4f491631426283450a8d0513e228ac6ba89bd21822fa48b282f508a233c436d86d7029e10cc17b82d705f6324c6ce85c704ce35f414f890f0fbe455a8b2c0d7134626c4659910d149a43d40f2866901ea04928b1c3830756456e06b90f8844308e41c186bd04421a6c34e869f18ce2fa48ad891d12361c7439387250d261a4408085550ada30c4645914d0faa1e2422984511a5a2f1c5c58b470d22458c2b68a1b19162aa43ea90d8a2b71a6c57f8afd142228741d58673149e1e24645856d0d2a03ac0809159878630c2110c23922aa247448d871d0e4a1c9c5e48b49070645648ad8a0d1456088417a845119e210bc67bc14f0db508868ad8a131a0a28546ba916118ce26f45068a2b19a22f1c5c58b4707061af48b288151b3a322c2b691630d221a6434086af01d62324333866917d233dc1105165907e2f1c5c58b4707061af48b186811192199c334822108a610b4169880d19250886526832f066608848a95163978e2e2c06880d717d2422c357914ea2c3151c3f0867f22bf2324693515b907e2f1c5c58b47070644bc85e83ab01a2035c5f4915b13da286c52e908b1862040434986990d5e155463385470fc2160431d8cdf196645761948333053d456e5e38b8b168e2aa483f88c90cf21e8c3e787e10faa319c7078c8aa2b32f1c5c58b4707061b8c37d86f70db6053c8ac8a0d145610bc21a8451065e33828acc6e3178e2e2c5a390bd1eb644342238cb3121e21246499157904e32628aacbc717162f245a48b4707062bfc57e8aab142241fc1d588c90cf2035c3d18be90f9e1f7c3f087d51932319c8aa8c8aa2a725d44b889c7134605848a951558d5e15b482587c90d22363442f87450026449a8a9c32f0869452e34390eb0a92264a526c99f1966264c88685490d0d20c6468883118ad14f6333853d0cfd20c64688c0322961c94393871d0d7a45141c184950892246c89b9153102a2db45778be9229a30c45068df5191604045158a470d3210bc86285730aea053c41388311499454e1c18495089244dc35e88d11806451448d883f22961c94393871d22a63d6c5068df51456291c217842d09e613c40a78181065e02841a6835d06ae32645a38b8b17d2453445e899f1862264c37081010bb21874700865ca2a723448a8c239180545361c18b8b178e45345068cd114560f0c84580b9085d45361c1912f075203445c58bc72116453450d508b87863fd484580f2a29f433c618514d945a10bc4d0842ca2971af48a2891d2293125462b51479a821d828a2cc5722572bfc50890bd225e0e0c582898715fa28b424a8449226213c4217842d1eb60ea41a8912a9de32e947788b98a287151c3d351419082314289fc41908022f5a89ec63f0ec944ee35685b0a273224c448835320b944de06b902d226b36f41d4513385c62032898c44903c213ca897c38308a644b606c83a8a25703441088d56a0e32c144c38afd145a2bfc5088383092a1124217842d075213c40598161064641c2894c1c90a31449e00a8011007d44964e189f905b210cc0598160a24701142c55121903218fc44850d984721e246ce884d21b1447e4848cf11016203436985cd0b9e0c2c16f82e3170200446ff80c6a23b08e43d349a1865e268288dc6271ebd4466888842e99cb339488bcc1d11a2306a870c67f0a8e303a672d0e119ca320288ac56d0fce444e42987c299cb4384672511194022c12870d0e11946443e4688ca0a0ff08e483f50f38dca19941c1869f1ada39cc116823514fa359450589d5153a1b24362876102b2057429585db19a9438687990e0a21b1bec37b8cdea17b0e0c85e510b875643ee46486790f4543ce8798c77193e1c8487d891d2062123424a90f7186631645f59109880242fa87dc7210dca19945a58b8f070643c657f8afd16062a044eb8a33154643c2879d0f321f61c8487f510790823312882c22d046a3a12881cd9716d944062aa8ae8a1f743ec87fc8d118e943f61d58d6b0d0d43ee48e8495091a1084468905318ae43dc87cd0c117d143de372866507060fb406b8e7314fa2a1c5058a170d92108c1d450f587da35b606b8d6d1ce543ce1c18aff15fa2c0c5408a33154623445a38b8b18ea1994372872113ae43c673990ef8d921b140ac90ed82ba056c701c52b1b821e344b68009139e29bc0f587650bb6380a875c6670cd225a2874c6f7218d439e3d18679075543967698be6a1c719043518760a1c330144688c02a1bf04040a34e738d3e39ca86ec0d717a5436e3368970a1b31e8c65985e919bd435e4128063158143562908560a1a72eec5bf8ce0a1a318ac7c0874ea19f040434950cd8cd6293a865c1eb0ed1432612c825519691b9e37390c78c761d82862cc0321563262861c35d09e143061ff90bf82020f4a85ec451217708d41d350b98802313a85bc66d0cd6056c65a50b5880e2f92859c8411c1a3b4a858c6330b0142be4c38b04a15b40c425283df04b63b3483550ab86ba0fa427850a993562712853c4a50785429652790a395fa2462850c61f0cb9427e1a98898a13b12a42538ce0a1370e24842509992e2) (ReplayFast.packedGroup 6 0x46b64cc8cb3138e46b28dcc6b1219d46de8a98b6ea36b2474393891b065e284435e89779eb642f48d8822d12ed46ce39287270e3a300c8d7c6f91e1a2bc450886bd08aa46bc34d869f17162f1c5f48cb3138646c41ef914ea3630e0c89783a901a205828d7c6f91e1a2bc45088a81070611544d48b8b178e32cc4e19155235b058406c83ad0d02462e1169178a2ab19a406886809c3b088425484a5092a455470e8bb917f630a4627918b07da46ae8a98be0a3532ae44e5518b989e10045fd838308aa462c34d88f1171231fc3f887e518be31ec8d3c7891d8d462e6278bfb070611548c58be101ae0ea450b8af71e1a23dc380870308aa0e0c1d48a15137a313c2008bb7166e2e244118c7f19be273c0f78e3918be39148cfc7f111e1462e5dc91529c3b125425384a50952115437c8f0d15e22bac57a8a811422356c5518e1d173a2fc45fa919f234a1a7c8c551a596be2c6c5cd8383228e267c6598a2507e6035c73983ad234308cc8bc519f892a2fd42528bf1173a0e0c1d480d72317454c5e94e1d8df23c3457a8aa315d6356c5788a11092a129c254838308aa46741ed83ed1c3a2f6c11c83ad01a2462c339869b0d3a27544788c4b0f121fac628518b96562dbc5d58a811556451c6599161233e312a70ed19d07da0f6c37c8f0d15e2284455584a7094a12a41c1845523421a6c34e807f17ba08e447883ad0f9e1fc433d8e1d17cd01fe778869b15e228445558aeb0706115411c88f1075a1f3c6a480d901a219cc33d918b13aa1e9c03e807f0f1a1e2c8d1c823104233528d0d19d07da0f6c37c8f0d15ea2a8c5758d5b15e228445408aab094e12a41c184551352451c8d08b9716b632cc11c9161075a2f740688cbd13ae43ec3e78fbca3432bac6ad8af51546451c5788a11094e1294254838304720eb40688ef12315467e35c8cbd11e2275c3e790faa3172bc45558aeb0d62454c4788b6717461f3c8c58cb2a33b1be48cdcf0d15e246665088b74a32f1ac4478515598064554640519585b210ca8aac4a523220f6c1f69154a32720c45f451918df23c345788a11092a1294246838308aa0ea406b8c3117d2430462b5181a22e451e3929146a22f267c8c08cb28443088488b518f9832210460a518d81aa04aa8c5d0fb1f5d462612d8c08a30f151c2c351858fce383a8b5d16b07a9460e06a80cd2303264c29e896ca2ff15b434c507f8ada1f327d7ccbd13aa1e8c1c7896e997b1e343c5896c8443088465e4ce5889212541c18a0d1456356c217842d123624740dd832f0c322a664be8a990e5908861c18ce504423014651907f17d60fb47d78c59092a45b27d7c2391f5d45f68868e7322f3199c334896c9f5f035c1c183ed0d7a327c7d783a9142a26f45068d5b1456284c4f8869f17962e3c8bc842f085a247448d81bb065e1c743928cb3138645f471c812518d203ac3568692a2fb06ec0f2875702c219a487a517b817203d28bcc3ed179a2d34210848d094a30cc20083d107a60944075812503b2145c28d834d062a0ce414f84890faa06a40cd8c8d0dbe1b6c13c81d30c4e449a8bbca15137a35d45098a611a0a035c34f80450a8e458471c875f0b153ebe11c845108a6111c06b83ed0d3e2d2c5e58b8f07060eac5098a0d142a27c46ad8d7515463ebc48e891b0e4e1c9441f8a4d109a21241948333191a326c14e87e5008a383c6344faf96962f2c5c7848d095212942538c33149a10043928d411f5e145a8bac7c522e7089c177507f980a41fc64f83df18660fa462c8bcd22a541fe6028383193e41fc62c849516da439e5068df51ab6247438e86b10d2645c40808c32a0ff301411c90e720fe3d6a873cc9f070637d420c8bcd0d62443c8a99171186541fe6028c9f08322f345a58bcb171e0e0c873910f0d62454c4788c3322e241fc527869d0f1231a43f58c8ca2e3286c57e83c3123a364e0758d92a2a71064358916f11e1439e35e8c05193e114c20c8bcd16962f2c5c783831192199c33486b111e21f3c887916f1866454c5538a0d21cd454e6688a2b1ab60f0448e891b1fe6094c3929152a2df3e0408086930d2a0f4c1ea87410f7e12f4009827ea21f123425290bf186508866728221221d45b62249136a2d3316c2478c34a2cb275455387a0a2c70584217422191a20884601515b820238aa110c22107b623441ef83e907da30c45e48c5717d245548ad869b0d3a42fc0808c67097a12fc34986950e8215940099168a2b730c45f4823922c6247457f8bc9169204048609165097a12fc41f83d522b645ae8ab82790d321d04893516980222b628b2cec915022aac08090c122ca014c63385470fc2349c8b087a711921b8c40a8683121e032427f8142a2cb1abc7158695191615543ea8e209c571abc715516397922d2438e90bf097a12fc08086991a320f548ab915b84fe004c1138c930b9a204a8abc2790aea449a8aacbe9223f30c4418c48d217d088646888310442300a87cc09f01460a9a110c221091a12a425284a71862447c34f90f8a23f30c45e48b49047245548ab8919107e456c6e988471916326464988271016171c6be890f0e1a33c488f837501d20ffc28a515b847245548ab89190d7a458c5098a0d142a34144f88d75137a2a8c5158bc7171632cc4e18087158e27a44d18c31168e0e0c8ad916500ba11443c986670cd2)) (q (ReplayFast.packedGroup 6 0x47dc34d869d181e23c44dd87f1183147de5ea86f923ea36dc606841911f2116422b88f5173e2d8c5d08b1f17de454c3588c0911e20e244dd917118322aa46b287f1144a303a8fac6f9173e2d8c5f7848d09521294253849518123034200900315e22bcc5758af515ee2aac54089b913de356c5518e030d3e451c4d1899f13ce29d48fa876312321d840ec85170a36111c1a6917500c208dc41191610612191416b87df108246aa8bac6f90d3e1d8c0f28b63173e451c8ba8cb2a3eb2d8c25384a9173e268c4d8869f092a30342528c090df21c748f2918323e7116406a81e5032a45ec09251e588021be48e9c2371046458460786ad0d2223c42b687cf1a4a30528c1cb63173e32cc37c9175963e337c410905b9966337c4cf869f149a15240669183197a08bc3d24e039c063032801c495181a12946048401094e12a424686f9173e2d8c58f842111f223d4223845708b2205428b851503b2400c34f882119be32cc39287631536356c48c8dd3107e211c60a8c1718321f94406837506de45d2801c495181a12946048e039742454c5ea4d49901622dc6c68e0f200529b68a3899f23a627342f290ca944b45842a38821045e3a1433f407f844211541c1807f144a301c63c905b1e1a2bac5158e03085e10b40ac815b05a6416c7868af515462bac5058af1150231e46428383233a19946a483db07be0fa41f689d7186a328462d8bed097a47c436285b314da325c34d869d11e231ac080915b0fe2204c34a862d10f5380e603848d1a9332148ce83db07be0fb461a90bf17d929b629587610c0e29b2512c07f044247946a48bfb17362d7c5fc86e923da3c3425484a5094e12545788aeb1502282c6ad87211232199473986c50c26267c51283f29a93479403f822107be0fb46a491f318da30a46408be123e224743778e02a3e747b46138c7517be47c48f5c6f923d5380e6cc8f0c9a9347941f683df00fe0e0c11084a9094e35245bd8b37176e31b46148c8117c247c437786651e1a2bc457589d71416356c36286c91232184c0ae906e9a9347941f683e907be0f6c03f8221091a47bc37c8f0d15e22bac57a8a0b1ab62a8c8f9872112321c845408aab09520e0c33289d70d8a1b24309852b02b20574536869b0d3a23c46a487891c062dfc3f58b7294db19fc3b187610bc229b28f9cc27217e2f7a8f8c71d237147be25384a9070631d48348b8b178e19943908f0d15e22bac57a89d71416356c55186c50d922464309852b02b225f44cc8a6f13a616dc0f585db0ec9479603f8383044211548f78bfb17362c6c5af8bf90dd21c848f68f0d0952129c5788aeb1422282c6ad8f5b0752246433280d113ae1b1410a91e4a3df01fc11091ef18da1bbc8cd51efa33a088283bd093228e1d8c4cf818920ed47b6374872123d73c348f4cd991239479e37c8f0d15d6356c718891c96a716dc537806316a600228f2c6130a5632d28f1c1b7017205828f0c7890faa1e8a196c32d05b1261611a90bd0602261415351df80262a328eed0bf0e8a1d0425e8f66a3b7004c56c51d98d6245c26a3c3831a8d475e5518762a18f1bf486342f984220be416c51d5996223da8e9ccdf239232ca8e8c3751181473e11a83aca39b273c65981eb239718d43b351c98e4a451c6a086fd21061d9a801c5c70cb9382625384a509520e0c3928757133232cc70489c71366337c17d843302c245ec80151c782020522892c4a709520e0c22a87252249470e1ff8830a24b449465951c1942a26f4093421b8436099a8d5c267053d3ebe1c190bd075225ec0598e1d938e058203fc22100fe32145e88c07233a0f7c1f483ed186a328462d915317d901fe1108e1d00fe2ee45fd8c811f5e46ac8e0891d23322bfa8e0c38308aa06ec8e1842e9f5f32045fd8bb9176e2cdc35e838308aa47041908faf07be0fa41f68c29189e2f848e3891b15fa2bb45168f0d11ee10bc21687010e06205416982d512f631f466d89c7101a058440880af0c522b6c7c08012a38f0c845dc8b390706115441f8849109a0cbc63f8c7b085a1f943e187c5140209e457b88f71f022054893861f116d3ebe5db8b37070611548e28faf123547161c18455065e10b48e1d199145d47066408bfb17722edc59b8b7b0d7a46b48d5c3df07d20fb461491ab189d46fe1c18af115d628444eb8a2b085e10b410f82d900ba08d40b091b581a20eb28d6c38308aa25dc6e48faf95fe2bf45088aed145a44bc85e8f0d085e1c048d889c1132525de1c184551332267c4e389771e1a23dc38087031326351e85e82fb1a8e28324bbc38315e22bac5088a2b236210ba03fc6bd0706115437c8f0d15e22bac5088a2b1ab610bc216891b123a0cbc38e87270e4a46cc8d6869b0d3a1a7c03f8b9b16be2fdc4cc89c70d2246c42b683db17fa23c442087f1180101fe34d832f15e228445558aeb0d7a0e0c22a897707b60f7c1f4807f172e2d6c58b8cb3047223c41d687cf01a219cc7d7407f80fe46e46114977865e28444bb51ad8df23c345758d5b123a1c94393891b08aa0e0c515842d065e10bc5788a1115021af44d49155235a2e6c5af89991966271c0b080d9075a1a041089178a35b2a048aa891d0e4a1c9c38e891b065e284435e8383236a0f7c1f691bf172e2d6c8d651bfa2aa1af48dc8b67174626644e38161237b08e48ddc0d90759) (q (ReplayFast.packedGroup 6 0x1a7c06b8e2f0522246c64f8b471716392462b89531932212414a8a811422455485e912f075608b488b4e49870645b214ac71d07da1a7c06b8e2f168e2d245e48b8b145e1c9c3928cb3052a20fc1c18c931c9205fc2298ccd1bf337e42164e4997160fb434f80d71c5e2d1c1c18239075628546ba8a4c9c5f0294050809f0ed204ac4dc8a9e8523125406b83ed0e4a0e0c64f8b471716315c214895319320a444ceca81142239cc8c583aa85231c9439384a71716268c4d880d70d3e0fb41da829108a60794897899d142a45ec4de812485231c743938725094e2d1c5a48bc9171610a45178295159e2a7c48b80d70d3e0fb41c18421200626dc55a8290852b0e0c17a8451046a33c487a86db22f2053c8b3429197162d1c06b869f07da337c82e905b01d60424093804518ce0a447178e49113244e414a85e921f939265e48b490f9e1f6464587c31d3a1f241a38629224d0a462aa8e490ada226464582910f6d416e34c8e492241400e1c18d651bea455485e83ab045a460214ccc030532352448e4e03886637e6169880c85331c7403f82971a92246c087cbc7021d0a5e34d8220821f1c741c18df91422297c64f8be902021a4c34c86af0aaa319c087845301b244bc1d683e905320a5c62b858912a6190464c410f9bf228445b68df917d21c7408086930d5e319c34c855517162d1c64f8a8122aa297c39287270d7a0e0c0878c57153a254c5168c99109239243208cb30b02270c2a1816119be11442174df9907e1c741c18a2f1bf2114c216842f193e2fa4169814f02021b6c3708699120e1c2c2998625101a174a6fccbe9153e292451787250e4e1af41c1810f08920fa4278842f06a22e2c65989c302c246c46b59154821f1c94393871d02021a4c3578c9f1716315c633895319322124320899f021d36be62b91c317d135265f48b0d891a42fc1ff9148944f417486542218d2604045f4410f939a432a03fc22100fe043c60f4a2590963572295c849213d10a625484a71965108e4118b0887e30e248534293892a4802091c91d094e12a447c88f50ec2451c22b85e519c1043e5cf8b1f1826108437c810f18221c843328c1b02462bfc57e8b0315da28cc5518b0d11f236dc36486c5060e177c22c815b084a018c4bd89d714de274c29585b70c0e1d843b2869f03d5048e608866518261c8437c8b9f16c62c7c2109031123a2464604848d0952129c24a8c0d05162c3447c8123060e208422c842317aa337c364869f1966282c54d914685172bc45758a0b0d921b140ae84270c2641bc4eb412388022e7c5b18b1f08422c3447c8daf060e208422384591832145c28a8cdf06de07d4659860523fd043e60986f917de043c60d828b0d3e0f9c604812315fe2bf45818aab15022bb455188f911ea400c8fd844708ae1164512412398362fbc087828b07ce30241f78c0d18261a7c1ed86f9173e2d8c58f83f115e22bcc57a8af715562a0455191470246246c48e871d0e4e37e48e98cb3133e416c53a805f01aa079434086870ed223248bc8547045e19143ef88170f41048e37c869f228e2a0455583ef181a0f6c5cf8b63163e123425484a71966048c8ba876308ae076408d82371046146c340834d22f20b5c184412396c612a45cf84a7134626c465989b915022aac1f38c0907de303434f86f9163e1c748f2918308b203540f28681032a23244669179085245ec09182970526269a1f8cbef021e0a2c1f38c0918261a7c60d900323f62472145cc1b021e0f6c60986f917de2f541458aff15fa2aac5408aed11f223d422b84590df21ac447889bb23f2306434e87f1181d0a2e0878bef18260fc460484a507122f5460d83db0df2246c48e871d0d621a4c47880eb144e2bc45558a81143a0f24145825b182a1fac607869d22c1289e47c88f508ae11646a443f197aa306c37c8b9f163e0ed4701920315fa2bb447c88f51b6e115c22c83f11042337c5135203a3e22472701c4951c0547d645b880b23e717bc32e410f98261be45cf8b63163e2fbc60d91f5021e2bc45758af715da2aac54089b9143a356c4c3891b123a372438e872723ee2f5434f9201181a47cc6048389078641ac8b88ff501da094c3568cb3134645e44b88c0f0a7219fa8f9cc130d3e1c9c38e86f9173e2d8c5f783b5080237e44d189b123a647cc82dcc130e4e1be45f78d4920b5480622791fd83d213ca82dcb9f16c62c7c82d8df9880220fc190884d1092305460c87e511e21f0c6c6868d1bf247fa8fbd1b90d6230241c49170821f304c5f78c1b23ea1be45cf8b63163e23e447a844708ae11648fb869f23fa247457f8b0315562a0450e8aa30ec61d842f28993144a30241c483c320d6043c12990eb0d01289658f8b9f0df21d842f28cdf14ee1d8c0ec8db7181a2d8c2008517097a12fc8ff86051376289432251ff9742004400a8013154947f66098bef183647dc34f86f911f2116422b88f523ea2e7c5b18b1f0e4e1c948fd8c090712352448d8aff150228741e1906b01da094c12b91169a93304c3928727102a2e7c5b18b1f1a9232cc4108cdea3f7304c39287270df236dc60688f5102a23e422c8457173e2d8c58f84011042337c6598d4912362bfc5558a8123f32e7c5b18b1f1376289460c8c0f0d5a467a6a4c83f109a212460a8c1718321f946a451f78df236dc6068bd50832) (ReplayFast.packedGroup 6 0x3cb42aa8caa9e5f0e0c8ad8e2b21e630ca228cbeb16962f2c5c78383107e211c4248841192a3234797914d00a631a434e86411da643a43b386fb03b2417c0d7842f086a114416986b11336204c0a589ff0b9e03ec16c820d15b93cbe8878bea930b2bfc5088f2e8533256464d84e116962f2c5c78383130a1c74393872520062fac8f886b118661a4425283df198a439c4248841217a44bc6598c8d20ba443482f856d0532459e34e8c68a0071c94393895919362f2c5c7869f2006246c41f8849108225f46468a59229a31a432087e3139a29746fa8f2ea29b1fac70750038d3e035c1f687250e4e1c744ac8c9b16962f2c5c78383094e245c214914d18d219043f19002a29b1ab434882390aaa15b41d58c8d228b284c55c8ae8930b256464d8b4b17962e3c48e9031123212346198291107e2104646913918d2261485f8beaa2732f345a687eb0f861f142b3856b04f209ec56e912ba24e040c1e950f381d643be1ef83c2a14f29542ae4eef82021ac47774f2f81ae0fb41c18f2ea007429c3f186410d3e035c1f68a9f159e22641ac910d0ed207948018cdf14ba43ba4c2c7e30c82011434f83ed1232211c2148985214f284452f90a721df150c89149858fc6190454f8acf1da644341ac8985113543b63568cbea157282c54d50a787da39ec85e8cdea0df1254718c449215536be24a891c9a93187c330499d870611448e743b7a0de1b5a148c401129e30ca087c07f021e23cc4b084e11806320414883db07da0f7c61883b718ea47bc8f643b799021be47868aeb1ab628ac22a83832326247448d842f085a372438e8727065e46ba148cc8108aa0e0c8c891e70df23c345758a2b1ab610bc216891b123a0cbc8d9410f99020a4457f8ec900fe300c64f8d4907b60f7c1f483ed1862315c5f48953214e1c747188831133a0a5c0878daf076d429e8538be918ae3264645884115fe3b241db50a797162d1c6018b0315462bf45198383214e31d433286e521de293a853cbe918ae36be5e491dd229935261488bc717162d1c6018b0315462bf45198aff14220e0c8978d491c6231d433286e521e6293c36290ed0d9135261488aff00fe300c64f8a1d070644e438e90fd17d236bc34e829718ce30c485384a51a920f026d7c07f05220e0c6018c9f15fe1af48a28953227243f45f4871d22562f1c5c58b471d92445c618899d1b5e043c1db914d82020ffc5e48b49217e1a647c083d5097a455a88bc7250e4e284489790bd143a2a041c184a50782094c12b8cb3221a455488b513998061af48a2895319322bfc76483832272322c8568841186243f45f483b787fe32646018c8b0fb204043c483b70f6144e660186bd228a254c64c8aff143a0e0c87e8be922721a748538c66a2732fa460186bd2256451457f8a11225e42f45e38bc916922d1c5818aa3143a0e0c89c8c671da619048868767139e07ac0d684a903620f0c61883ff217e040425e916aa2732fa457f8a1d0706429a87ecaff142243d606b8f2ea14f38ac8ad90a6a13f1bac84f50a781d6429c61850d5892a40b6224902ca19718ac3a7509f82b21b2284ac58921aa448a83ac0450b0d41be0e786dea0bf07ac82dc99913a53fbe3b385e30ec53c7e13d87cc9c9f16cc4054e2f84ea0f42704ca2d148d352612d8c8a961f224444c830106bd2736022858921aa162a4d0c039006642545b9488187062c3a148c29119011d4e1c183a9085e10b406881bb13410a4603f82911c62300c3a9891d21ee31d23a9c7530f271b9463a4753923a125425384a9123240c41c18c9f18ea2e2c5e38c3117d2315c4a98c99108e21042148c8b14a20c2434e915b18cd0c263329075153e2a7454089d7146619fc36285251e3d0a4603f82910ea6300c4e683ed123a125425384a9123240c435e83830d3e1bec06b8c9f168e2e2c5e38c5712a6326442388411966268c04389c3221a279c5638451046a0d6485e8a13141a28544f88a2b1aea1e4c219830902c2220400191aa8f272e2c5a382d722f21e4a587c4531fdd273648e90311a9230c23a9cc030ea62732586c5eb19bd1d4e5e383ed0e4a1c9c38e86e30d7a0e0c64f8b4717161b6c0a787531236392462b895319322124659910d08a22c3c85e475397162d1c37b86fb07da1d4c3aa8725122e10a48a4910d12a6114485e8c991426283450a83591e4628ac4de8e09112d273635e899d178e1c943938c9f168e2e2c61884a507be33148a6844908a2315c88689531966212464c499d8eae1c74371838317d2040436d8693029e3f543578053161a267462b8449085e28ac52283e909e5267608083ff02860a5628390be852301fc210829120a6300c4e683ed0e4a1c9c1c1869f01ae38bc64f8b47171630c42528cc51c92315c4a98c9910920a544ce8cb2939b2f1c39287270e3a1af41c18c9f168e2e2c61884a507be33148a6844908a6114462b8953193221044248c8b133e41744e681eb05321a6c34e8e4f0d210a663b48a9f150228748aa908a85231af403f82990522300c1f6891d092a129c254891907061a7c06b8e2f193e2d1c5c58c5712a6326442384291386416c2288235217a43d4506866922f228ac16b843300ba058282dcb8b168e0fb434f80d71c5e043482f8a9f150228448be822d07550a461488c029cf70e0c2298e7a85230fb439287270706))))) (q (q (q (ReplayFast.packedGroup 6 0x211c32087e3173e2d8c58f91231376151437f909ca37f2a7c7c690c7132546f622b912b903e23da6d5cc0f225636aa76fcf99102e3b7c692512b891a129460484012256246457e8aed236b1be44dd512b97422c8441f8841182a1fac3e287c304f209ec2b3856b225600fa8d9c363060246c622b88f6a35f42fc5ea51ab9592213a8d2d10f183a23448c14f259e4a246a84aca5f2129464e48d919195fe3b24574518b87de07a427b5183a21e306a8c0c6af219d45ee12d906aa2eb1e4412a87b084370d6440d8237053e086c3d05167892a47f2887c07f0706043c5a78b93179e301c88784551942459c1f483ed18b6256464e82390fbe205c47b8af115e62aac4f78a111e46367488e87a1075a323c3c5878d0a8e152487880d901a231ac4c689710fd601244cb8e4906b220fc1dc82a0a2d73bcc3b25167980e467464251398cca1b12892caa30ec9443e0878ca311a2443a88bc98f132d443e0878ca0a1e718fc2f48890a1cf199433f4f8983ce06443b14759816203ca0d8c789191d043e1c1807f021e06c45bd8b37176e2fec3ac8c8308aa3e244ac8c4f092a0fa4873891d1b92246c8e2910f21e62bc45758af7142228ac4c3912f085e13cc0dd905ba0b607b2879cbb716f63c343778ce516d9439e1f4845507062bfc57e8b0514222bb45168987225e3c3421784f30dde1c040d78fae9f1306c403f810f0eb2320c22a8bfb176e2cdc5bd838318fe3e24882891d1b92246c42490ef15e22bac5088a2b085e06ec65990e70cca43ca887c45507060fb42288a0d142e28ac57b842f1e1a06ec3778976a20b1154856cafd15da42b210fc21f05b143de50883a89f1301fc08781b10eb2258c63f8c8317f6129461484011f1243dc5f0871d094a46e461450f787da2e227c4c1b1021e1294614848d00fe1d64641845517f62edc59b8b7b07063e2422890bf17c143ce4eb90f1847246d465e50ef88aa42b640b88f69f1311545068a171ab62bdc48c8f0d11ee211c3808703103e42723accbfb176e2dec1c18421129e252c627849508920fa47c48a49148e29145088a2d1ab642f47ad842f085a247416bcdc9123608b40dd832f1a7506c6087838300fe06c4479845505ae2e6c5af86f91e1a2bc45758af5150228445158d5b15461d648f6842f085a24746e4891b03760cbc38e8cb3138646c48568c0112b22fd414883dd17a646e45f850ad97f220fc0a7884117fa453436d86e117ee17cc38d869d02fe45540b04759870612a425284a7092a2fc45fa895918021d6438e91b917a6035c34f91a507511d6648c8ed3107e21045fb914d17f914965768a1a85af06c4087807f05ae47b422a8383215a47ac38e87270e4a1be47868af115d62bb450e8d5b12361d648738b970a4a1ac41ef91708eb300d401b8b5b07921d62873c38315d628ac216832f085e2bc45088985010e266465989ff138e46fc334917902c208b48dd4a279c4e3c3216bc4550706123424a82d7207a1be47868af1142211445ed8407217d11461f68e6a85af12944ac84510e3a42b437c852505ae2d6c3acd1b916cd14965cb91b917450b5e252871d0e4226741c184551e1a2bc4508898515d628ac5798f231502245c39284a7095210a44d189c321de034406c81610866289c40f835905ae225c8bc89710eb2275c292867e944f0e0c7868aeb1456115425480d90e4a10a44e1872101a2058421984a71332274c5788a11130a2bd45518495224a289c10f867313ad267661791b917cd221e71383a888a3129422a90ad227e3cfc5788aeb15ea3b246ad8aa3123220fc22888870dd2267401c8b8715d23b4c83bcb7f229a2dca4cecaeb1ab624641c18af11422261425384a90cca0a2a443c4a5091a221c5ad90bf16cd221e79f8af5154611445758d5b123228ac5788a1113de125425384a5095211541c190e700ba018411a899d0df241dc068869d21e210a44be89a320be270c53d898f13ce1d940b080490c8a10cc4208359110e0b5c13382a0a1e3211c4258c2f17ce31948ad8c88a1cf3cfc57a8aa308a22bac6ad838308aa2bc450886f9237a439a877c2390759439e48c838308aa28444c28495094e12a48738239075a034433989d7197a273c21481eb0c1a1d92873d1c920be1d8a228c6f908a142b622a838307da3cfc838caf1200728447354f3f8df23c32797c84b0ab23cfc6e94e4986b2207c4494985804600941d64451814a02843b243099e1a3bcc3b04299814a4172148c3eb1c9106c60879089021e0e0c03f88d1171e2f2c0d88c59092a11241f48e4917d6370439087270e4a439c8f886b1225e30cc8388cc522e228b43a941b196962e3c1c181b118ee1c8433286e521e21b943908959193613845e58b8f070624748188919091a12a425390f718660a4441f8847108225f46468a6f2272459c18441b192b2326c5a58bcb171e0a6457f8a811372284452f8ec903621c742288c690d3a19043f1898517d647c461983df222d261634e838307da035c73d91231c720eac2a18757220a39ca228c95919361ab434885550ada2ba464641b196062a8c5808f2315fa28b457f8a1d09c22d2c5e58b8f070626145f5841908a23cbc0298c690d3a19043f18ed321d222643b386fb06a60d640ec8cdf239a12a40d886b1029604048778c329e5f106450e86b9221e3cbc64690ad1866) (ReplayFast.packedGroup 6 0xf4219820d05b108862528c310e3a11541c184510441380e0aa807f238647bc7018c98a3e30fb48f84e039c0611541c191f788a247c63558be8a3df055422a838300fe32648f7891d15fa2bb45168f0d085e1b8c0a786ef18ea1cbc36d51ef891a12948f783db07da30c485f8be8a3df129422a83831c060ea40648c3108a22fa4100828ea3d71bcc37a909ca32b2bb43778f0ca1bf2bac50586c4a113280457b4e0388aa0e0c5068a171456356c57b891d12323c3447b91bd107e211c6498815103a2d1c5c58bc7213a061c701428f87fe437a0aac155051e42228c3c68322df35d44ec50fd86aa13c25a6c3eb1cd50a3e0aa838300fe2d3487e88d1171e2f2c64d8c59092a11241f4828ea293187432f50fd8e3a0e0c4688c9b0d5208e43ef86910aaa43145f583ed01ae0eac5098a6115722ba4646856d18d201143509186a18b256c10084190f021e1447885f90b26187c32f454d8b1a14bc2a64b4d82aa2d344688c9b215e3162861c7810f0e188432f50af87d242ba5a6c15500fe23443548f250fbe08e45a58bcb171e256c1c18b4d15fe2bf45558a11043643143c5878d218643f402983ed07be2fac8878c32a18b08e45e68a4f0f46199433c8c7707560f6c1f683df11e22fac8b78c32a18708e45a58bcb171e1e243c5878d191a43f43f583db11e12d365e68b4d12b6108448e903112321234619883f108232542008c8d07a209ec84acb910a3614540ff8489061e33aa829c41917c93c964688c9a82ab05546014ebb8e761cdc893415582aa460c1c190c4851f430c84a415582aa0a3c64c8c9f00a601fc75d90531002324c633854707061f8c5e38b8b17922d245a3871d229231d4395866523de1ca47928a13141a34145158d5b13aa086c88e91cf12361e3440d8cb3213a27e4229815923293c9611c8bc717162d1c1c183ab23d6035c659842917d23c9410086ab0c661e128f7c239178e2e2c5a3883f0c3221044248c8b0f8a094465991eb142634144f8911d110a0a7a8f5c239070642f489783ab19be034410d8cbd23cf34144e551498e0e452436b87830b8e07fc6be8ccd121d45268a486d6a3cb00cc01b91dd84720a8a8e9c0a5014622628e7c4a7234b212448d50f9847243e275dc07f00a6414c63382390fc62f1c5c58b470a8e3aec57f8aab1422086c8e78d26a0a70fb41ef8be9221e30c275dcc670fc6014c1c1807f08422464829883f1082443c6458be9234a0fb402280d70d4215541d5858714c62852133c267015202b475d8786a39f1e2c3c690fca21f08043558ec282ab443c147838300fe10840aa871d1932327c35389e518ea199434885550ada322c3c491a915d147362e88b7c93cb39343838e5b0db607e40bb80c51ba9099e05480ad0f0905561478c99193e15e41c1807f084205545f482010d6a279457f8b01155627bc5088f231cb631d4332826713ad396e383872f0f0127965e48b49123a2464829848d107e324c1ff85170a36120c675833717210d660318a7a84cf2fa41008bc717162f245a48b4707061d443ef82390f161e243c6821b21fa0f6c1ef91bb06b2337c4c9898d13ca29dc4b4804901a2396c1d6834d088e0a8428b8267091a02143218f2486b30bd41ac881b1f0a226c3198786a3770e0c22991baa1fb0e0c85e912f0756337666e89928437152440c911c82ab0e0c1f6815521fa24720aac3ed0706055487e891882ab129425384a9178e2e2c5a383ed070620fc4208847191610a44d189f913ce035c3ef82390756284c5068d0513e228ac10d856d0f9a094414f8885223a1e842a4878d197a427416c815508a610ca862d1c317162f1c62b849521894726376867ea38b1aac86751c3a30632648578c56a34b20043e150af892a4254857891ca29317342e3865e851f01fc147910fa292443c6fa8a47106d460e1f48c56a21f2db462b50c5906e1124861ca49148e29145088a2d1ab642f47ad82d7885e0b5c21650958892430a6d5c6a7197d20de62b844921890a3e4aa8c9e80ff01fc8878c1f17de304c8d29183051e25646068495106e1c7437c8db715ee2bb44c389cd17aa46e48fb83e3181120de4ac8c0d092a304c41b891c939b0fbc149483795fa2bb437c8db6851f460c8d288f3221e307c5cf8b63163e304c5f7807f12c630646d5871d0e4e1c9484a8c0f0fc619048e28f25133e25f48e18a5915e22bcc5758aed143a297c7918d5b123620fc4208c17182a27345ea920323ee1ac460486910d260e242b9857501d603fc07d83c923fe2a9414782e9106d273635189cc9e4b21241a98f24a38b19043f187250e4e1c745cf8b63163e12942538c09133e46e45ea86a3008a470c5788a5f0b1215544708690a38746f48d789930dfa207447a51af8dfe464e22c88f8a12b1ab434886930aaa15b42b48565182a21048c9848d094a30242008109020e47fc7178aa49b5701fc8d288f312c6443c8c18c1f212a306448e8b031546304c6d586410d3a442637c8760a12b443c60f8c13234a460c03f88f312c630646d5848d094a3024200909512322c0c55191af0df2438a84ad10f183e129460484a7095212345f78c13234a460c03f88f312c630646d586410fc62e7c5b18841108e25f452c910917aa1a8c02291c3212a2bc28e1d1bd094e2d8c5cf84a9108e267c58f86a32386297c8df51c3a37a)) (q (ReplayFast.packedGroup 6 0x160c2c451e78fe216c28e0d159078546de33291b38dca39ca542ca850d0546b632d85aea333196c3c35159949e286a88cc43f061e1112258c3810fa21e246ce8aef04b62a9c22f8d2919a21ec41e283c1037a12c2882c44f16ad43c622f83e9047242b27a0c49b07023d0466050c59f2a42be5548acca15b2aac50887a12033232c1d34f278392080a782c4cb08793b7e2a386651c0f479c3cf4cd39772004c0088ada95671b6c37081a90be601da2bdc78d070a275a290c23319a5129e46c8f991236094479343bb88ca208c47b41c18f1a0e145274193902e1e243e888d9108215ec48c81c10f5e35ec7828ab51d92009c2f38aa915da2b3c69288f723a622440c9830300c635043aa8a7b0a8e190a0e0c84111b215ec48d8ab312321f443c488170072129c30a81c1159e2b345558ec915da34943cf8d511f3223d447b85210bce064c18185e3214e0944107848d12da19a44eb8bc707760e645d18b9f07f60f422f1c0391c0d070642088d90af6246430a84a70072246c55981c10fa21e2440b91d31122267c4be8a7514b23b7c3cf8d0515e623d42f187550c853b7e30a85210ab915ee42087d10f12205c57f8afd16022aac7648aed1e4634943cf8d511f323b7c47a88f723a6224c181820f0bce0c940c98cdf133628144f1835f198208f2253c84111b21f443c48817094e246457f8b0115563c8c80c879e894f21043e884a723a62b3c5558e70894f1c7442088d90fa2205c8568891112615ec31986411aa22cdc5538d051ab62bcc48d88f511ee138c5a386e316561aa425350ad8072210446c87d10f12205c5678acd15962aac5768d5b1a4a1e7c6a888f511ee246c181854503262acc703ccdf1c0d15ee01c884111b21f443c488171122224c31e857b0f3e2a9c6828d5b15e6246c47a88f71566381c0c982ff19bd2ace42087d1102e0cc41938f991566224a84ace4b0d2141de22a86ef1ad70ea46b586809f5f1d2c43789349f3f25246f34e498396042a703c6151c0707046594de587860cc41e24d4784e6101416640cb81960e1c1d44d4588be0fac5088aab075e0e9c06980cb11960e143d087a31042208c29d8cd49a77004c00a803c963708040a649e58e52374a4cac8530f8926163298de492ef029404f858b175d225e4138c92906f19643c347bd84020ffc0a642d78cca1b2214dc37511790a2e39789e482ab01fc0aa822118020a2c5af8b1b173611541c19105123a473c6e490ef15e22bac5088a2b085a10bc0dd8999010e32cc4e389ff05f20eb48dd80d102c2199465e89d685171154210848d094a12545f88bf518061aa44ad840118022c745ce88f311e20f44128881711ee2bc47648f9917fa09ec3de909517fd08860aa807f04420a2c16b829b08aa0e0c44b8837014a028c3ef88171f3e226a44bc985142e205c57b88f6906f11541c182390fbe205c47b8af115d62aac5088a2b1ab634943d387a1085e473c48d8dc90a8e06ec41f907721e232ca14dc28b122e0b5c22a83830ea22e248778af115e62bac5558a111e46356c4c282390fbe205c8dd91d30436392414d911d19be35042a38a770c85129e4ad877c85af0a2c5c38b431786129c41b86b717ce0fb416b483797862d0c5c3871d05ae0fa41f68c5517ce431434842d788aa0e0c16b845507063c3447b87010e06351c66f8b75141a28ac6ad842d085e246c6e481bb065e32ca16bcaf115d628445158d5b1a5e42f416b44a78d5220da145c6a9051500060118021000235148e08b168517115444b828b215a2472145c89721de2bcc791828b014a028c3ef881711350a2e44b90ef070611545788a11130a2e241f684a5215e25dc377866505162dbc5b38b5b047208041d680c9051d0a2e5758d5b1232129c254828a92ef2e241f684a5215e25dc5aa8b6f16ee2d9c5ad895b236d25de8778aeb1ab62464423838308aa2bc450889851556129c2548cb304721f7c40b90f10f41225e5e28837123a2bfc57e8aed1e1a46641f483ed07be31545f38c2f12b61bbc8a98c72906f2f0c5a1848d094a129c24a8c2f18aa10044ad88f10f9e0f44128883707da2f9c100851b0a2e0ce418a837a906f08e422a8b751426285c4f88af7053e3c3447b830123661c0c38089948443055403f8e031932088441b91f1112d20de41b8bc717162d1c22a83831a7625da44bc837178e2e2c5a384550706225c50691f6906f11541c188371a772bc450891f6906f1254254869b178e2d1c22a83830ea23c3447b91bd103a1c0c4bd89d30d4e1aac0f78c6717d2035c2288e071c71088611083df18620fb48e18be88443088464c8bc717162d1c22a8383106e1ca4395897715e22bac5088a2b1ab634bc85e842d239e08b469d49778e561ca422a83831e1a46f435f86f30dea10bc66f8a0119662c148e7483799322f1c5c58b47106e225c575483799322f1c5c58b4708aa0e0c78688f7103a1c0c44b8a45141a20dc1d4845101922fa41008977037606fc2178a2f051e28748ac497788aa0e0c8d68faf2232473a44bc455070628ac6ad842f239e37240dd89768537224414d8896a3d7205c44851c38e3a433a110cc99178e2e2c5a38455070608845068a1714562bdc78688f7237a20748e18c750e5247aa8e1c6e3094a30c42538bc716922d1c38e8703132627dc6ea86910dae1b6c0838533029e) (ReplayFast.packedGroup 6 0x117c24d838107ba2bfc5828a11143a261c1d383c124fb0a2493dc45f09e149d622f921aa4e30bc4221512d88ba44b273cc3dd091e39e2932c343013621ac1785239805e00a43fa9238a44315044b8521d923a372454c4f33801600340078ad9164a0e041de8b2d07ba003c006800b1e662ce44688add23b3117c06b86f9075228448d1caf11cd93cce086800f001a002c3548f330dc6234456e86ef24422a22799c3bd165a002c006800f11a22b7422f8b2507020f7406b83a9142a28446ba8af1001e00340058b41158a3ccc5a291778fe24992799c81711fd2d063508f32877b003c006800b16920ef490d4b1b81ae45da1decb4916822d441de800f0016003458d8ac50d3600bc014919f152e1a7c59c914b0b5a49942b69218a297003c006800b0fe21fac90c4b1b8d361a743508b3916362c62741c6a90d2529b60938e8307890ef6006800b001e2d244698aa516822d44592838111b613845898b0b003e0ef45538aaf156234145548d5b1546285c579914b151a0f7c11c83ab074e036406b84651632484459c86f91fe623d453684ab23b1452e007800d0016105c91d801d102e064c47a8b3d0df2452c59c921116310ef6006800b001e2d244698aa516822d4459283bd163210648cf8b310a8e468c58e923b003a205c3ee879f11923d2437c8b3924231adc58d51a38a8e0e045898b0b003e0f7c11c87e11a4e353488e878d0f16036406891a2a33f1064007800d00161ae458d8675003a35240c9921c8ceb25648cf43bd964a0034005800f24222d244698aa507022d045a884e107c2035c33a8b3d22962a346a68ac50fd60ef440a8817168a2b4c42992711019353611c87e11a990ef61c083e101ae08e41d58a0d19a2499c5088af1142a26f46ad88db16262c2c00f9275077649cc47a825708ce1be4380897b19be274c65981ef077a37228a5c0d707c20e0446d8b13161600a4007800d003e002c01684170fda0b3491a8251003a205c939846708ca49d41d5823324f623d45788a8122961a0293dc6f9167249e64ad92778d5223c293ac00f001a002c5068a1119a22bc41e288f501d61be43778b3915121aa46ea5273910e23da33ac193168a19d458e841724771fcc91a467583262d143c480d707c20e0446d802f0052003c006800b0472096c3ea8d9d1a5a349c1d58823104215545628a13141a285450887f1157233444ea8aa30b5a1ec41e086751c8a212c91d527185d6214c13e87c4a4df09f43e6526d91b612b41e181bf123949ae410911d0bce23d2934c0b302bd44ae232912aa4cf236c25680ef0785499601780290cb61a9c2d852638e422474364848d029e10fa6ecc9531bb14846007800d00162b64005800d001e484490dc8d115b92c6e20c8b1aa4232ca45a08b252422486c7b5cf6b1641498638088f4a437003c006800b15b21aa44ad9261072a2d44252838911b6003c006800b2436105c5468221001e00340058417151a49841c488e716ea283466883c3078203ac128825b167a1a4c6c687c50e76217c04d521b88aa23c4903839516a2003c006800b2436007258dc02b00522c6a930c02b00520f6c1f08b191692497635b8b1aa4232d045a88b29164a003c006800b1ed62a94005800f001a129459c88db23da2a2422a88f31e7e12941c4806b00de2bac6ad8a2b206210bc38e814f0e361b6a7b5c00f001a002c4698ad896832d0492e8f6b0976130c262809b001a48427b5c00b001a003c5a08f6b1259497e75c843ea4bb2d0492e50778cca41da92ec00d0016003c4958f6b92862b625a0cb41001e00340058f6b15b128e64bd8a3908d1483e0b986e1101211127b5c4c512863daa83bc0d720ed2d065a0920ea4b711cc21e525988da10f2898c4932261495e2548ff0a4ab24f4725525389ee062c2785251927624aa927c6af0d2549361a686331135452610087810f061ad48a4524b90e2026a924c26f097a0f5a923c807088148ee5898b0b003e245c19a8f8d24761d8a922c2eb1019490e24d83c0a4832bb491f88f48ceb23245898b0b003e1c0438186750f3e1e8c411822f1d0948fe6b28a4f0f2e19fa91ec3ab0f3a1a1a91dc1b319c148d6014802d246948e632d85b0a46f1cfc04d4eb7805600a40a6814903b203ac75b523586ee0b42919c86310c2026a918d0eb13ba08f278dc78904b623748358a1b143e2aa44f88a6115721e7c152858b0f6220541a686331e3548be035802b00524852916c23916262c2c00f821b243e349a915c78b0f1a25a28bbc23922ee0eaa914c06d005200b416682d106720df26a6c5471a4e0eac4648d4ca44f003c006800b0fca1fcc5488ee5151948963e7800f001a002c4ad894112ae2cb45a8801d0326205c6608b3d15e21fb4911d0f11519471e0158029238d486690c801ca4431cbc36d8e491ba9487e3c5878d19a9486e90d815496cb0d745b2521d8fd62cf290dc7ed2433064c548521784721f7c1ae90ad149213c290ac14d029207141034d49805e00a403785ad1a9216c2909c54704723d625a0c86d168148468268b40a41f026c4358b40a41b12ec905c943125d482640b801ca40f003c006800b0fca1fcc3f88a91151a469c598520581b2480e2a4854119a947f64ea8aeaa3f700ac01481f501fa050a8fcc1cd09a947de0e48206a3e3208c23088fea3df01cc038883a8b07))) (q (q (ReplayFast.packedGroup 6 0xef4007800d001603ac08092c3152d04960f481248c8f350432352078aae161a8cfc00f001a002c90d919f16720034005800f11a62a94596802b246a2d449038957244a007491492230fbe2a32903c02b165a467c59c923516a2003c006800b240e2b14359914b11e1481e0158b2d233e2ce491a8b510d52151c006800b001e234c552845f11e21f3c9118b45244e481c55788cd1aea1a0c06b92e2a447003c006800b0326205c6618b3d15e24b7c9115235801a002c00788d3154a117c4a0923716520e0c35488f1240e00745c48cc3163a2bc496f8aab152239c491a5237877a132c49683d1125e0d1c91b52e3a3f62c62905d21b129f1be44a7519f801a002c007921b001a002c00788d3154a2cb401586f91cda2bc454091fb152e253e8ec88cd1ce51b7624f8ce0894f003c006800b129e250c56e819316a100ae5a4920b001a002c00783db00562bc45a488d3154a0ef45758d5b1d922a5c1f683eb163a2b8496f923b233e2a4400e84a716a100ae1ed83bd001e00340058b4911a62a9436e8ab515fa00ac5a892e3152e0fb41f58b1d15c24b7c91d8a91003a129e42084a6a5c72d24905c3db23f70ef435891c680570034005800f07b62d244698aa523f62cb41f483eb163a2c64015920aa46b1fdc562402b877a01ac015802909a64b8c1e78143246a0522971c06d005200b416382cd0fe64b428fdc3db16920ef426083d30202467e1de84c1001a002c00788d3154a2a5c1f6920b16391b76006800b001e0f6c5a488d3154a0ef436e8b51233e2b84260894307a647ec54b83ed163a4b8c0e9892ea3f70ef41ed800d001e002c8cf8ae109820f444a191fb25c624b4925c00d24964b02971c3bd07b60034007800b233e2b8426083d1128609bc497892d0c5e026a8cfc00d0016003c1ed88d3154a0fa41f58b1d16324b8c95e91968dbb0034005800f07b62d244698aa5077a01ac0158029005a467c36e8b2d07d20fac58e8b1925c60b341e781430292071c91ac6b7040d1b768cf800d0016003c5a488d3154a0ef403584b5097a12fc59481770136234456e8f0d0dc61be43778ad316721b74544519f801a002c0078b4911a62a9491a8a8d07d20fb411c8ae11632486c9088b391aca2aa48cf86f922c22cc291ac3bd16920f6c1e883d3001e00340058f9725c609bc5489235003a064c90d5235801a002c00783db11a62a941de9235165a0fac58c88d101fa2b7404d8cc11cda20543778ad315124b962e6885710154af649f92bca4170ef41ed83d104de0f4c006800b001e234c552810102122a5c04d83eb0e96482c57052e3801e002c00692df15222aa43f987f7003a2cc4970ce7124354b7e1de8029005a351e3f68d46a5bb1b5c317880aa5b721ac3a38934836b06cc0da891ca5b31f0434c52d78aea1d2c96ac7cd25a70f3c34c52d186760df2967c935114624ba966c3ff0202386a965c1010d563752964c4cb12694b1e46c807ea58b0d1413f52c383d2035c092413182621aa410252c1868e09fa95fc35d08be3e8295ec94324514aee27892b991ee4ade5768a46a56b09fc1ec52b3877a0f441ec8101083d4ac64a384c112594ab619892aca55f086410783a6a55b0c9427852ab871a19a452752a993ce281a953c6090c8d4a963b4860b0c894a8e0588cd4a543235456e43bd801e003400583bd15b148de39e9236877b0ef44698b20a53f1bbc47c52938cca1bbc340529186ba48be3208898a177116c85d4f3388b60e9c75bc2fd09e11f2e13887ca877b3ccc58c800f001a002c94983bc964b21544b343bd877a3ccc58c8eb7164a03fc035802b005205148fb8692964b003c006800b164a2b62746c6f91cd92c961de8b2d164a3a345a8849b11b63adc03582071e662c641c083dd005600a4007800d00161ac4468814515ba03ac94883c29d1b3ccc58c83bd1d6e3a34005800f001a1d0c5448b39164a0e0459683dd0dca2d2435888d1245e2b7420d845f1e062a3294ec38107ba470624791c0a5370bac22252998d1e16a2941d117008d3a369418e8ca4cb18543d74e8d877a3adc03582071e662c641ca806d001e00340058add0916499474692938d622b62746c3bd1d6e3ccc58c802b0052003c006800b245e05140758ad9077a2cb422f8eb716723ccc58c8b25001e0034005841b151a1be4736838107ba2bc457b8a11143a261c1d38e8d077d3ade036806b072a0ef4941848b25262d4439c8f3316324a649328b251d6e23745a48b3d128224ac925c86f249549961de8b2d164a01b4007800d001612342478a8b087a499449a52998d5600ac01481f701fe051294bc94116913ade5928381077a2cb41ee800b001a003c9418add08be3ccc58c86ab1d6e4a4c5a88739252e03ac0978e910dc61e044a08ad8a52f117c355802b0052003c006800b028a37540ec8a8909e61bbc94aca4715da39b2949c3bd165a002c006800f25062b7422f8f3316321aac592838107ba2c4c585802b0052236c24d9291078603ac0a281d909e629245228a111ab60ea448d8dc924da02c4845529188be2c4c585801f143628745768df514922bfc6608e6d074e49ec279891d1236372418285eb031a0ca40da8ce0a51f0cfc406528d8d561a4a945c9e704c94a261758812a50f18b4348528586921372941c00b001e0034940c8d115b133be1758ceea4ff) (ReplayFast.packedGroup 6 0x2c8622d823b075d2a263a28692813715dc34c406f86ae08dc14f406d84721f543c4802f0052003c006800b11a223a456e845f075e284c6828d9d1a4e205c5628b450cb6479a035c00f001a002c01683bd00564864544806d16a201ac59c872f25964acc007800b001a2a5c5468b2d154a107c35486930d22035c075855500de26dc55a812715d201145a29177158901ae0368b51077a003c006800b151a4864596802d005600bc014806b10822d1495e8aa51692101c54b81e901ae01bc4db8a9d244a38e456286ad0d263fec8f3406b805a0ef4007800d00164acc0358a8916421d0491a921900da2d4446c800f001a002c016802b077a026c594c40715b12c860368b5100d60ef4007800d00162a343ea802d00562c84246923507961a642aa85691f162cc45a483fb080e2a9458d8a96964301b45a888d9077a003c006800b24321ea4016802b1642026413f83d902022ca2590c7a900da2d4446c83bd001e00340059219005a00ac5908b29a566026a590c3bd001e040486786990d5e15da04dc00d0016003c55283bd151a1f545968789152e035c03789b7156a489470287b080df08e45548df51b3a47841d783ab060e1174947406d951201ac1de800f001a002c5469219165a1ea4015806d09961d0c7de892f126a20fc919924b003a0f640808a97252e2ce4590806f088e3c141a1809b25b60bc2590c00f001a002c5258f231f2a2d2440b893715b901ae54483bd001e00340058a8d005a01ac58ad2b316412c2e3b986da80df003c006800b151a07a45ac84f306ba12345a28fbd246624d2035d219165a2ca495083bd0f1200b40158b1500da01ac007800d00de002c5b68383142a35d45a48407152e035c7638ac50d5a2c2c46288d90d022d4437187430db61a4c0e58ca4961700ac3ea9219165a2db46fa8b49001e002c00683830f124a847638ac50d5a0ef40168407152e291c5098ab90d7a2c4c5858fc116a2459c6724fc1877a1e243a186910d2615541e58fc30f5d2a26007800d001600b40158a891f824b8c97052a188924a8459052e396520ef4007800d0016231c5a483fb080e2a9454b907724354b86007800d00162a345448fc125c1481e0229206a5c32ca490c8b2d0f124b8495e8b20a5c32db41c192c3941a19944ea52a1801e0034005844f25414b060f180d5032948b6224838315dd3f06005800f001a2a2454687d524322cb41de806d1f8212342659235098e2d441bc92bd154a08e49168d251a0a2d245798cc1243548b6006800b001e2a9446c8a8d24322cb4016802b077a20549608407152e035c9168afd123a246c390883f10822ce45a289571b7148b633282390f122c4c00f8aa91aca37d452791e10d020ebc2f485410de2116c91652c1801a002c0078ad89f83002c03587a91f7a05e4007800d151200b41de92bd154a3f0450a8d751692101c54b80d72526486a95ec00b001e003401683bd25670fec56c4fc1801e00340058a8d005a00ac1de839504723f042038a9701ae377c1d7528f9626007c2f4923b8a8248b696189929f8348643d4800d25663f0413f5219805a0ef4007800d0016467e2008ad89f7b0ef4006809502124ad2098c10907b1034e23380d3075d00b68cf800f001a002c016813116a2486456c800d077a13041e889431f7a1fac13f834712593ef64a18fbca43304c45a8802d16921fdc95e8fbe826348b48cf800f001a002c0988ad9001e003400592df247648626a4c193003904c6916802d233e00ac1de806d001e00340058a8d251e00740c98b3d1692234c8a58aa517122a2c25a8e1b07a209ec1bd813112b61ab46a44f479e8e09fa947c02d233e2d24940c6ad0ce948b6007800d00164a0456e402d801e0034005802d15b1489e0bb86daa4230bbc4064f47868e4a3a016c02d1662467c0158f4716720034005800f11a62a942a392e1151a4b049138aaf1aea484433f52278a8e1f3c007800d0016489c773911d003a0364068881b24594b8659c800d0016003c96f923b152200749708547001a002c00788d3154a2abc6ba91fb152e035c34392118df2486a7a3c00d0016003c4698aa5166248444ad8a970a8e035c7a38aaf156235d450b86870d061b8c466866507562a2411c872f0d522c74348877d25be187c2bb4f47801e002c0069211152e234c55280d70a8e1f3c913801d1dce2c7496f92e115213b9e11c8d4d1196349a016cb31233e2d24773895911e200b43548b38805b467c77385470016003400788d115ba234c552802d151a08e43f0802b0df24b047a38f58a5831f84006800b001e234c55288cd16364b8a7a3c5470fc200ac46188c91196490433f89ed14ba2a0c68292e89dcf002c006800f233e234456e88d3154a00b4546823900560ef4036801d1dce2cf45c48a8b096a386c1e8827b06f604c44ad8b390df23d244648f46826301ac478851b038a04c2773c00f001a002c54688d3154a0ef43d484a711a22b745c4819315162d4425a892d25820f42016c3bd0052003c006800b005a4b7c91d82d1152200741a687d3094e234456e8817032639c45a88aa909822b3477352e98472003c006800b223a478440a8b3d15a6214c88987c50aaa09442c0829f0c660d3445d52e78a761e2c3d152c39616007c1c3838512d1467e007800d0016467c56c5235877a1324263809aa44b)) (q (ReplayFast.packedGroup 6 0x99c5dc869f021a38fc0448a5f1a9a19043ee85470b02155434c810b018a1b6a6a6ca1113722a041338bb90d3e0a1c6a68eb2911f0f941338bb903d21a7c143849b013a2c446c48aff16062c145558a1d1546261c7e1876709e613dc31f863905fe2234992888f132e499c4f08afaa66b23445e65333a21a2632998c38107514c8e0bc843ea5c7005c0bb4267a5c6099c35b8bc884cf4c8c5d6826712b62f22997c463265b1c0c47c532b8e02150c33f5323979202a497186b71d5e2f349918bd11c7e02b43bf871d11a6022c044808d23fe4c9c203841b174a2e74994c8db24fe3622993c0a9014e01940a6814b0182039a992cb55013a2c44559c35515654c8e97186ab015a02a471f87390efd4c8636288f5263b16cc98e4ee3815a02ac42d8ee2a63f035c1d752e397323abc5e680ad0152022c044808d1c7e2f24354877f0e5e2ed4377866525c54c7640a880aa5f7389494952e39d5e2f349718957178a4bec5de8edb17621a847a4531b889e23da98cc46109e1182e305861911214c5e2e786d6856b1f343e182b510014c5611c91fea627077c3b15311860213c2987c3d9056a0f4a986c1dd09e54c2e0ba8442a613151c5d85307902e2f121acc3590c894c1653b8644a607205c97753019d921eba97fd2b709e54bf60f48f18a5f725344a08bcd03262f4297cc1750dbd4bde3208547112242bc3cf4a7f94fe4bd6765891aa5e71be49784f07815a02ac78352f18a8e4bbe3cf92ed9a0a2bcc47a44b191ba12c2975c3df15dd4ba61c183ed15dd4b8e3548266a5c302ac053825104b62e7420b87f3059d4b7e7e8827ca58b1e8c46583aaa57b12d495e8199198d4af603884b507ea0ecc1e8843d087e089c0cb82490552144a959c37711714a9e2418ccca5430f5496283d2a52f0bb4408528f88ea11dc03b4ac992fa2b22673c8030636339c7025275899a21b449a524b85d610f41a4880ca48b0c9c8d2523b91ea23e440e8459132548e62088413009d48de4ed8b02a46b0d2426f809710f148ce30081a900ed436e33590daa453065c0bc5225832e05da911caab142240643d152198fd2482e13887c4947b208474541f192b228f428b81f100ed28f64ac83750a2912be22a8465095e28f44c951fba18e1d843b18635031633828e3c74d233f13144975177927a459e438915d898624b28abcba50026004400a8adea297254c1bb88c0a24f246c6e481b5065232ca830c65b12ba1e1a828c027004a1e9a827c799203141262528cc507822c1e41f8b06a0032e64009801500222a5a7fdc38107ba0f027e1c1e70df61d8a7e0cbef182a302460c8c0d16ae302a4b5c54712d52ace1ad8ce08017002c5594ebb80163aea69dc00b1a753ef600591569f57002c8934f9b801641427c5c00b20c1024600580909f0b002c827408f8016023a01ec00b0079024e0058092807f002c01f4f6b80164122020c00b00812e060058b809eaf002c7c24e0580163e6a701c00b200137be0058dee9afb002c6be4cf1801633c203bc00b00ed33ae0058cea999b002c6664ced801633b26a6cb55013a2c44672c0d703d20ef4590812b22fa26340254ca58352067422044b187be12c25a8c83f0f992d2640b8d24967b0c341774b398c16380a596c45f11fd14862a485410a412c663c48b1d16122ca45964b099a4a2c2458c4b2da19232cc14f830119bd2ca612c915d0f612c7611b8b19845e3352589c3fd096a3e5a253c00b007e00f41c0838315be3d5c54543bd84660e141d5406d81ae2d1200fc6b30ce9003e08483d2801b1fcc478400b9ed6007c0368b4907b61a6c007800d001647ec54b8b2916260fb41f58ac516722c747d58ae080db003c006800b15b2007c34d83bd001e00340058b13167201b458e92df080a2a445948ac524721fdc00e9229094e23c2589c3bd0d3e2c6420391fa80db007c34d800f001a002c03688d115ba2c4c4788b29158a1fc48a5801d16a22e2491b8a8a96531a6c1de86a1238e2c62589c00f001a002c4ad894112ae2cb45a8801d0fbe488a036c01f077a003c006800b080e100454b8b2d0d42035c5628b1300da2a42513ca271a5d00b64349244803f002c007800d077a00b400f8b2916312cc6432892c962b24e449648a194ee0ee60229123254e161a00fc00f001a002c01683bd003e2c52035c853101500be450878280571f7c87840298fd2386200fc02d077a003c006800b003e467c570401f81ae0e54086806b167a00b4015802f0052003c006800b09c2007c22d8b21142637d479189f1148e3294546841f06ae2cc45ac8b4516722b1435987eb0b6218cc32d83b90039007e27080d7072a0434016802b001e00340058ce5050e08e420f801f150e285c93a83ae803f00ac0358b3d01ae3394270802d072a0434143841f1662007c3414b458fc2151c6b88ee6966308e446683ab14262c4c6828d4d1661007e67284e1005a0e540868287083e23a406b802b19ca08e40358b3d09c200b41ca810d050e107c007800b001a151c56287eb003e2b344f6802f005216c431983b9168a196c9058b38877308e40358b3d00560d743ef8899053e20fc1dc4b138fd600bc014856d0d5a16b200fcb13003e35946fa83ab075e233422e86830a9248ea672cb1d194b003c006800b077a3294016406b805a0ef4007800d001601ac652c40515b1) (q (ReplayFast.packedGroup 6 0x3b8c5de87891d5e02ac3f88bb10fe638d45e689f304ce4bcc5dc4d4d9d5e2f345e28bc91782023404580891d5a47fc4f980671732099c5dc93270df20f6c20c841b175a2e7422f8b2d04721f7c8568af097832f2403386b1173127ce5e48bc113e64cd25e0cbc900ca2f4449b893f260e2f325d4c22504912e966fb85a88ab725c42ad87ae97430bb44064b5984e604041ea4b499aca2aa40544b1184d60f4255bc01701cd26f62478e9680cf26f47578bcd13e6099c5dc806714e734145798f1c93e701945e888171e0e2f124dec06517a226f449b8bc8937b019c6828af300ca2f440458089011a2f345e4893f12862f145d688d3198647fa193c6d5087d02b627984f9064e0d82053c4bb1259019e0538bc500ca2f4475580a7178a019c5de878900ca2f445e4893f1e0e02ac3e787f126121e7a055c06517a202b405588bf10aa38f2053ceaf179a019c5de87d1169208ac40b826717721e2405580a70116022404692f3176227cc5e488d311d226f48ff82d11b3a2e724f9c26717723abc5e68067177a1f4440b878925e62ec43cf8537169202b405385b1179226f60458089011a1fdc46993151739178e3fb85b0854b1be440b80a99fda19fa04ec01b0aa1019e0338bb11db62f22034c3810789019e7768e3f00ca2f4403380691eba472c5e28bc901522eb404e8b9d0fda3abc41e82a5178116262a385458df24c0a152c08b00ce02340348865101a202c3e287c30a6609b48b98a730ba205d46e3409d84ce2ee40f486410d46027458883ef008a0d7455082a513e627c44f789bd14c6292c567812b224616245ac918b113622640c78545060e0cd42f140a997922e8455b80a8974301945e8894316622f02054cbc91a9a2e740328bd11e222e9497089431eba02ac05484bb17523abc5e693411742103428e844711ee2bc452f8f172689353605580a700ce1fb420b933b1a9a0b429a2ceaf00ce472c034883d04ce2ee45e286411eba1a8c04580450b1215543e68bc122e620329a1c0ef0251472e0328bd11dc62f227aec06517a21f745e48bc51dc724fc7714eed80ca2f4412891cb17623bb43e787dd1eba1f12776c25126861f1477687e517913bb67768bc895931e3410787a090a32b244284eed978a3bb456782671772472c5d8864104a24d0c3e685550f8a1a8c3f68b9d008a162452e8aa9268a2ade55b9334a68b09443e287ed173a099c5dc8bb10c82226c14491429ddb099c5dc91cb1762190412893430f9a15543e286a314be16240228eed17914d0e0328f1717a14d061338bb907062c6a99fc4c11ca1472e12891cb17914b861f08ead1741472e0328bd10fd63c5c3e24de390b6378a032c065179137b61e28ded05451d7e765892080cb01945d6826717721d7c5de88d1179a2adc37c88f515e22aac54091cb1db62ec28e5c267177202ac053869d0a8e19fc46487a50f3e08ac3e787e1173a105c168475fa66a1d7c46c8065175a099c5dc808b011202340c986f9178a25648e583db081a100420b841923fe2e945ce8b99070208e497087d51dae34ac57c51cb815602a428d851d091a111c82ecef912351d7e3c48065175a099c5dc80ad015620fc420875f178a2f344ac88bd117e20543e787f125e62ec278ec6f911e93c063f287c295431f8402283ef03d20d743208767153e2a844f78a5f1e460a9c891879d1d253bc677988f49d8317ac2f287689d7f0bfc1b04eb38e4a472a6a6c8d3049901960328bc895f31e243d8406580ca0ed457c4b55849e08a257cc2671772022c044808d11a2234c57c8bcd23fe2bc45408ef1129f0fac4a74af984ce2ee40458089011a23444698bcd1d1a47fa55bc817178a1f9478e4a7f844609224a5c81b1325223e46d849b0f121f5412d92f50f611d7e4208bc512963afa032ceaf174a223c5ce83e30936099c5dc84e1122202b4055808b011202345e68eb300ca205c5e28bc1156e22ec45e87cf12c223ac71f87e511da1fc45de8bb10f12096c3af884b109a29fc57f93371b122ed438e86d7264a1a4253fc8db09362d5405480a7013a2c4450e8ec924860f1c3da838b071a03ac2ab814b12e22e6407789a28ebf1f945de88db14fd01965e08089011602341338bb9174a2f3499e8bb51d66223c5ce83e311b6126c6a68bc50fbe38fc57c883f1d8220342e780650ebe362438e86da8ebf0d7457e8b01160a2bb4791898711ea3d343af84f695f32be47ca4d4d84ce2e945e6888f173a35345d08eb30936138448880ad01562adc45e88d312c13ace5e68bc9174a223c5ce88151d6635361f182390702117c7808cc0956f236c41f885312362ef457f87890faa096c55b488f974a02b4055888f178a417441f8bc90fe622fc45d894b102a2f346a68eb2a67b1ba46cf93369a9b236c24d8d4d15e2330299dc0ab014e0b4411182cea6730b4416782230499019604480652672005c1768176a673022c0338a7302ea0bba99bc7211b114c962998576a0bb2f245d288db0936246c4478bc50fe62e9446d849b15fe3acc6a6ca1d142202ac05383dd07023fec12882cb059e08ac20d8ed71731223e5e4888f1732106c35888d3264d223e5d2849b04ce2ee45aa809d01160224588808d0d3e07a41f2888f0e3a1c943938721176a35345248a9f09e613dc17f8355196644343b4905d08ba3aca6a6cba507ca) (ReplayFast.packedGroup 6 0x199494e52f38fa21e242c08a5d14b629945548d29130e1e7c3d7888509e14bc620c8516a5c3234464a5287869221da93fc74b249315a434852438056004c00a801115b9434e2d685af0bee154284ac94121a6379a4c0c8d11302123484a8c8d11ba30cc26084cb20ee3164623922d19062504869522d8e96234c4688c1d245a433c85a522d91a6234490bcc1d0d6242d61488beaa12b260446388c511a642d43a5909511ba485c869892b10d621843168629206a1a4434d86b10d5a48b481a86f91cd230946078bdd09823bb4625522d8d36391473486e30dde1b5c63652178e96234c4a08943127e249c47086910c4a15a490c92171826313c63f8c5f198232c4738521780ca485a90cc815101640d290bcc4b184a303c77690cf17b9425685a874b118642544a0893f11c231ec64486910b1215a46305095a12a31444698c15216a1d2c4c088c721a624ac63d862d1dda1a448e5c6b117c5425601590b50e9626044618943212a434c49586ad18f621846308589191142d64c090b52396314426284c31bf9472e4c090b511a6305424688c71186117c8e58941127e24a446f88e311c231ec64486931dda205c826858903a22f8c5fe8c61179a37f402691d986760b3a8e5c8d3130242d460a907718560f7422f8bbb16fe231c46290d318f61be47768e6d17c62bc45408a1117620ea4896823901a22ff4290841b1f7e19fc34e8c60a1a700ac35487390d2624ac34890b983a2346285ad077118e234c46e8c0921722f348ab84c306920cec2668c23184242d46148739128224aa85ac8d3181242d47768f3f17ae2bc45558a1116da2fc420d90d3127e237c61782c90456370a869c8f11f7e1fcc6128e71185d42e626281d10e9a308c34990b58d521ac485c8c28a0ef00ac26984d1179a004c00a80111ed634ec47483d493032604654c74b125e24d447092869303231c46288d111a6260446e90771282250c49f88df11c6434c49a8ca92396320c60e8c3318b21d0c85a90bf18ee09bc5f586e5180a0fbc11c8d6ca39700ac469898120ee25044a1893f11be238c65490d3126a238446191cb07a6074c5e4827504de48648ec8c19182642fc34787d10b121be40279303181e14dc2d651d9a17e47645fa8bdb18aa1f4473251d9918e485c8ec5219902a3d1c81a521799822bc45558d9ca3b32fec7768bd2a397237446388c3181230a46178c23216a1be43e888170b123bb45968339184a2f5c5788aab21e2370c5f8822b231701341684ca991ba231c46183d1181230a46178d4d18461be43e888170b123bb45968c2517ae2bc455590f11b862fc41158ca8a1a741dc47088e311be24fc4a1894111ba231c46188d111a620fc49290d321d20f446048c29185e35348ab8c230fa2205c2c492bf067a3bb46128bf117ae45ce02682cea1d30d1c5e450d3a17630cc864c1090d2542ee349810901fe30246148c2321733bb45eb4bc980562f2283bc92f125a237446890b510da3254496834710c621b446e88d320ee40d460c8c2f07a210142038c0117ce1f5473250b580561d3483380130022455c01f803d07b141de43f8de7125a2374469886d068e40d483b8f1d1852304c1e88cc3217141de43f903511ba2bc4555907711a630a460983d11b3a10145fd507795e22a0446e88c50df2234c60b8c2d1ce642d41e84a919b3a2fe24c0c981152224bc3a68dfd10da321a548c98111a232344698c15118e230c4a08943127e2384492907718f6314464486930d2230ac2c48cc308be3bb46308af117c6159450880ff01f62a445d88dfd0456415a4c0c8d1191a234c60a88c7118624b449a8941128624fc46f88e30e9a31ec6288c891bfa1624661845f1dda31845788be3142242fc6158bb1045608e45fe804d130141de4698c151282250c4718c7b18a20f441e98eed068e2f8c07e8dfca0930e2482444af88be12ba258c81709613d063e9907684430a1c11040658fa6019258dc3ed163505564888154821f0e54087487591b649fa439c8db1e811c5e439809910e91c4e38980730e2d412646d9048895f119c25750778f124bc282fc7dd25ed41361f492168443244411045898fba1622773c7e11dcd2c6e3f08b1a963b009458e4521804a14820aac39502a9043e488810e852f1a7c14b4fed806e43227d5c38320ed3d061ee8f409ebb028482f4f179676434a788c8db24853c1e1f4922c9ddb0fac8ec4eeb87d242ea10dc7df04353b8e34e90e89db718bc82644238faa108a757c85f24312ce60528b389d5b21943e642fb87fa492210fc2fb043d3aae19f91729d2f18949924b3d844a2cf2724c0c51c9138fe2d6861f0b6138f66fe886b190d37f60158013002200545484df79e9230926e3c02b0026004400a8ae0941f283c6dac02b002200540098b809a9b30cc4688c3097a3300c1398c8a979b00ac6fe4bc980263eaa5e2c9bf150d2f06246891a977b12948354bb988be2ec61ee8eea975b1c843748760973b132c1e84b9982020fe41ea4b65808a36d476b49f3803205da133c45524e502ae06b83e1075102362278b6481171c946e9408988aa23da033c49b1ff500ae5e488d3005501963c492f2805701945e88bc9015624dc5e6826717721be449f8bc51782250c5d689f300ce2e640458089011a47fc9938b2d08362bc40158b9c815701945e88bc91a9a)))))) (q (q (q (q (ReplayFast.packedGroup 6 0x3152548c693124a40d45488f2901fe2054075935293eb249493a93590d26238c46f89430aaa260446888d311ea2bc45558a5f1d9227d441a8a9126b63ca4316927f10262b94571936126c631ec9b5cc8918c235a63ee85470d3a35a29b1cd9d26c64da63e987d118c94d8e3c4879f0f6a0944164854717ed4d8660c8c151ce2303a9adcec90d2603ac0e8810901fe072c49a883f100a4d74222935718324d6c60a535794222a049ac8f6f21764d5c5ed8c4d0cca39ca9abc45f1d220f7424783a901ae2f62794c02b002234ea548c86d126a0d0440949f593ea234c492894324ea4d6447a8af111be15544c08f290ad2159433085510b6200ac4698981124a250c9ac8f290d2603ac5558a111d924d4c86780ff01f6013469d88f515d62a4460a8c5118562ff422f823917612a463c4935f107e24d440584cd15214d4e7648a81124a4d644a1898111a64d8c9b287890fa21ebc41f89351016123483b8c1718a63a4461649f5924a49d49ac88d10e261a4c47189430aaa2604469807300ea122c9a989f50aca163c9ab809503a203fc0e5837d126a10fc41f8877102223d45728eab15e20b1c5408ec926ca4d7e3c4935ea6af00ac03988d311a2250c03a892526b21c4c34988e3040e4d5c9aa8017020e004412693610c66180c29b88f515e22aac540936326ca4d9e3c48f4aa6cb305463d8c51129e2f8a9b1cc1918fe31544a78be6a6c324949ac88e3128626044699361124e13349688bcd10160b1c47a8af115d62aac7b18a91982e3dbc4ea8665152231ba9b0c92526b2238c4c08935107e21b419e8347058e23d45788af31d923c8c7b1935f19122ff43ef8890a6bf1ebc3ea87d118014d7663d8c7f26b71e243e887aea6b31be43778c6ca6ab00ac69d8f6b26aa042a9abc0fb01ce05322c7c58f0b2a180a9aad0771c5d27d633189f50c054d4e93f861f0ade153c301527580561a4c46f8943124a23444699347269a1b8436b81cb018a0674371902b0e3605dc300927526aa16c42b4856526a634ea9aac9430aaa24944c088d31e533ca4644935198fe01946325275805640d490c929724ea18b400a8f6a9e53205c7948c1518f631446308b2d253b1a7432087dd0a8e2bc452f85809e53205c3c487d11e523dce3e887891ea7151c9814f29981e312c5968af11d921ebc7948c62924b260446888d3191a30745a58b8f17961e2484a8c831ee6250c49f88e118b2326c3e88925253a31dc9a88c690d3a151c32086910aaa3a5c2c086d714ba1b8c5548d6516923d4c69391550d0e206c40c8cd78cce08cc66b535191a242547b9893f130232344928c8311be23844a18c5919364a7463b934d268e234c2d385b126aa1894299869326b21b6c0e580c5248600ec9ab807300ea05dc2459350a6af072c92180c50ba621b449a9357099a20f40388176a6b3238434988d11286316449f8c8311a630742f9871b0ba601c441e9357124e21b44048ca52486311c08480ff08920e0c6a68beb07ba123c89b5357926a20340e8834124854d5637086d72056067438d860126aa18b44058c94a6ab1a4c2b281cb018a490c0bb935380764d46266934f85ce10f29a6d3490dc21b5c0ce85f90e354d2630e85ef0cc14d1e72f86e10dae06742fe871aa53b23444698c1d0d224a7461986650dca1a4c86780eb26914a762aa86650dca1f443c48b8f16960e041ee8c95268e24d4246934d269e1c8c34980eb253a0f0c6238a1b143e28742668df515722924921912d0f5e3ccc93f8845053231a434e8f52a69f1e241c0934d091a0f7433286e50d2603ac94e83c3188e28842668aa324863b4c93f8c68a69b074434953478aaa1994372883f0c5a21b43d79243156a35947398beb01fe1a4a492c8d1127e326c4a18c5911c6320c3c488d3183a1c7449489250e961d0c3a6924318ee1b94332934707a635341c0934b17d6275454d8a45141a3b4c6348c952676311c5b68e79180a07647e6534b8d3e07a44bf8e72a68f199437280eb268e4d265f5869f1ce62f1409253478cca1e2485f8d4d253a311c99d8c94a68b09bc1e8412581ae0fac0925341840e08240cf804d02914cee01582eb1c094cd60d2848aa5e718ac31086270b4e2df42ff880a9ee7234484a8c8d13024bcc7b9892d264f215464a52c3880a1114113827e9ee723444698c1d1ee64c9c99a8c5909864b0a99ad3270892311c26692c3a48648b6430874b12553dce4688c9511a2320c9168d4d11a630746bc81d5264a490c7bb84c318b235e40ea885507021e2427083dd09aa02641a0880d102a2bbc60287f31ee63df47eb8beb0e86035c63b92c3075148b624688d109a6130426884cb248631649168c46a60f074c87452f391a24b844c08c8d212a320c64d92f3260e30ca984c4d125ed4c1e9929077125a21b498452f391a21f443c488d3183a0e0498392f3180a096c1ef823915de0e9c50989f115720a7c44287b0a60f4c9446988d1183a4c1c9849243264f13142678c590892311a983c86d260e24b462384c308923162979c8d111a63074992932710da4c1c4968c4709864bcc62c532791a6234460e9309248613142678c5925e6311a992c74b262b21ac495530991a224bc654874d24854c1e26692f790da24b2979c3dd0f12123c1488beb0d623f5c634869d0a8e190497985550d221a543a180eb18ee) (ReplayFast.packedGroup 6 0x20544058627271e47fc0e785b326f220344688c1d1612307c9d1871d087e0b9422388f915d6356c5058d89181a11c403b85c7227230429c9c8d3182e423c40a880b0c4e4e3c8ff81cf03a6234460e881718324de45848c1f27461c74471895907a63034604938d9b122bf457688f91b6e111c9c6538f91a6305c8478815101a2b944688c1d102e30645848d67067e0cdc1758c0b271e01fc3f988b911c60b229c7c8d311a230748478817183220549bc8b09183e359c38e8c1712ae4e543978afd18222bb49c9537180561db40ff8e031179423e46988d1183a2c2460f8d6727461c7460b88f515d6356c48e848d211e304c9d7933b272a302c4ad84951819423e46988d1183a2c2460f871d1ace4e8c47a8aeb1ab624742468c170ea2423c3328c110e821d148ff933b18161254818807f181a3024979c26f1ca1423e3a88d6711a62c2460f871d11a230749d188f515d6356c48c891d066a2bd45518a0b15e22a045558b9f16c64bcc34d869f0d3a2f54607914d182a1e244208dd326b630643f89371211e1d94319938f23fe06b43a2899f182229d436285db0c894e3e3c4862b20ca169c0268537271d423e015871d1ace234c5848c1f1232453460a884118324dc43f88dd3123a0cd49d18c17173e2d8c0da8cb31386423c8ff86270e8241947c28c11009a05fc16b807f273b02f40af508f83b21c740e987451f9a304403f82d7017a423a9b8c8d3123a123460b933b272a302c4718959217e3e3a979cd6711a62c2460f871d11a2307448c891d066a4e8c5cf8b630ec2451c3b1867f0bc206d42a3899f181e29d48a6864503263052584cd6711a62c2449f892d26e230543c49379102a234c97986650e8630429bcc1d511a6305c405880d0c4e0d048ff53718fca4e82584c8d3212a304c9d1871d11a2307460c88171612303c2a3869d0fba3b4c5a48a9c96132c249b887eb27414dc658488d31832234460e8817212a359c60a93710f124bce0ea93a311a6234460e874b20ee47fc60484cd26f12c264698c1911a2307440b90951826359c9d1871d182e2e7c58f8b63125a250c46f88e311c24bcc8a68c1526e21e243e887430e9a30449a991ff15e22bac99d935b26062aac5058c0b07120e442a48541213e302458483d104de2fba7a9c1e10531359e46988d1183a230c7a98d67183e42544c0892d182624fc60c85892739359e7a988c52746234c4688c1d11b2236c60a8c09229a303c2a393b918321f949d687c31c324ebc2aa868f17de304c1e987e10d3a359c5bc53b991861f749814f5391864e8c46988d1183a4ee460f88d9182a4e848a687cf0fca303c7a98c18a773230c46988d1183a42544c08c1327421f943f58c190b12303a9dbc6ad1d2d363e4ab8d8ea76b3c846cc931aa76709b416653b1820a05c4063537d8a8e4df29d7c8d30e761cdc8ff53ad91a6236446d8c1518121f949d5c27b0f894ea625293a7949e2bf449153a391a6234460e86f927454e961a488d311a2307437186ef2736304431486db039a47fa9b9c6ad26e54e8e60986ef0e5e30429d0c1d50f8a1f0c9cfc62b17994e768a68c0ea737234c4688c1d0dc61bbc36b8c10a73300ac0ba816d02e617342e385cf23fe01dc55282e9272e20341a49057063210f210ec21d05b14e5e01585cf0b8e05b40ba807719ce02429cac02b11a64cec60590311b5e3024606840107a20cfc19c85150a360684675539391a6234460e86ef11ea4a7c40a8817182e111c60c933b101a302c19b8db7117230344738514a72316cc409538f8f3e1f545f7538d887e302a9c5d31b271336646d7538791a6305a9c2caed2635399e6ad8a0b123a246436283350c26399a9c1c277045137ae20c8deaa70300ac3f8865b0d6619d43be8419082e013c9bfd1e70b5e14bc721537d8fa635ea9bdc7f10d66169a9bccc0b07124d6a9bbcc0b071230229bac5f30ba54dce65f85d6a6e3234c3328c110d5a1d0c2eb536f87ba3a229add1fd11e94d5e6218bf3187e2e9c6108b6b09614d5611c8bf2972b2e545f8527587ba0fa45f84fc1981a302c2278fc0a433074426a4fc78dc21b5c0ce81768baf234446986910d2627d446f85d7268e4d3493a86251d2e14cc2d88fc7126a07445e690771e520d0419d921901f601347b58229049e01d418d935b0ba5486601586910a66189434989f511c6237c46888d326aa013c724801705921b6c12685f3217701c438d4fc780562344348869313ea175c9a388df269a49d474b85b1008614cc31288e3128603ac2aa89251302234c41f89272432025408480ff039621dc02786db0b8e2024371871b088a01c41be93571f8e205c60c4fc7a6ba234c7b790bb1e1a2bc47e3881718a94d7640b8c42a6af4d5c57888f4a6af26e4764935d26ae30346048bd50d3e07a41f28128a6af3dbc85d8fc717b630dc1f080d704cd3f1e50e8a1108be0f747e38bb0a4333ca443683430ba601cc03a85f309161b6c21e8a91818a05da4fac02b125e42e449545d7924a4d64348855513022344469894326a62bc42eb89f5243218b454845d7a6b24d4c57b898715e23b2434980eb0d22155431285330bae174403980750bea122c9ad883f124e2024436935d087a3ca408480ff26ae4db66068c0917aa302c9b1c3e5091e48029adc935101a07441a08f28a6a723d440b8c191cda)) (q (ReplayFast.packedGroup 6 0x304c5758af70e4e1c940f48a2b130e021c21884f514124e0e17b83609b1f234c9c186db1faa065c9a98d8f00fd4e0e38481a3034e01fc9a9c41b201d489607588d3182e2c248478c191af2307c46c878911a230745cf8b1f015e031436d86e30e1223d49ad8c1315e22bac3338a1d1ab60f246e48ff3196d4626584869311a6305c8478c191af2307c46c8ae523124d4c8ff82eb05d20cfc19b8c0b154a041c0628c090712489440388b911c6255c9dd535396121a4c07588d3182e423c60c8d79183e23643c488d1183a2e7c58f8b63035a04240e5810518123dac10682ed18160cce252838906661b8c37786db18210cce47a935b15e22bac3348667143a356c4b883c91236372419989a2a44b234c60b8b09211e30646bc8c1f11b21e244688c1d27361b849c1935aa3132c2434988d3182e423c60c8d79183e234460e883f26a620248ff939b0212041447a8c091ed62bac1768d5b198a302a84dcb090d5a1a442b285690d26234c60b908f183235e460f88d90f12234460e88152312202c408883f26a647fc08481cb020a30243708f6b18220bb43328c0b213633128c4c81516121ab434885650ad2234c8478c190fe2305c6bc8c1f11b24e14406918915ca489433a88f112ae304c9d191ff05d60cfc19b8c0b27770b2403f53a391a6234460e86f9181a2c243498c17021204147b582ed18164db495b8db6a70b2c2435686910ad21a4c07588d3182e423c60c8d79183e234460e883f26a620248ff80ff0212072c0e88bd51812111460584a50712331457f8a1d07860f6c1f286751819489658486ad0d2215942b4869311a6305c07f80fb23fe0ba47b551898056234c60b8815101a234460e882310422c2435686910aca15a4349908f18321fc46bc8c1f11b21e245cf8b1f16c60f6c47188b71172195c19b830b0ba201dc8ff817f02ce042408281d11326002c6048f6b087e083460590eb094a0e245279170a16300ac4698c15211e306458488d1183a303c2a387d3244a205441088232162304c34e938511ca238447486b117aa01448c48e970d324e8c9d7c8b723e718748f953a391a61a743e98547182e2c248478c191af2307c46c878911a230745cf8b1f107e4d4c42b93a3101247fc3d78af9035a04240e581d10ab2155c6048445196e302c95593a595fa33128c4c8d3182e2c248478c191af2307c46c878911a230744058811107e4d4c42b8ae523fe4e8c3d78af90aaa094434c82cd021246245f753a391a6234460e8c1726a6423c60c885723fe20fc37c8b091af2307c5cf8b1f16c62ad455d8ab91aca2a8c580867f0d0e451c48d866501aa123484e8c11241e302a9c2c8d3181e42c4609869d11a2307437c8c150fa6151c60b8b09211e30646bc8c1f11b21e2434986910aaa3a5c405883f26a6215c3d791ff156a072c6b286e10cfe4e0e3328c10a163234c60a8c0f0fa6151c60b8b09211e30646bc8c1f11b21e244688c1d12ae1aa434986910aaa3a5c405883f26a6215c3d791ff157603fc0e28a6317aa1e1435090b0a44b234c60a8c0f0fa6151c3c48b0911a23074032879f182634143548af30d2223d474b939aa11f2c2446988d1183a21fc40b908f182a064c60f909518264dcc0328c0ea11f489446988d1183a205c5849385197e423c9c18c0ea70b234c4688c1d0d521ab46098c0f0df24e0a912d22511a621fc58488d1183a30540c98c1f212a24ac47085d6a44b234c43f8b09182e234460e914d181e4e0c37186ef2736489460893990db54e0e01588d30fba151c4688c1d102e2c2460b88f526062bc44648aab1e92450c34d86a104561a4c3488bd501f603fc2ba85731a763dac1749382a44b2c244698c1711a2307437186f90dde4e6c6098c110b9a171c912508f91a64e8c60f8b092736234460e86ef1822305c37186db2732302c2e686f9182620fc9a993a523fe423c0e18c090f0233144ad8afd270a30329d1c8d311a2307437c8c131612250449593a5125d4e4e25283890791489636d865f0d5237543bf81cb018a48929c7c8e511be1df29c6c65f0ef9423e58488d3182e234460e86e30dde4e6c60886db0b9e072c0b884d9011d2c264698c1711a2307438e93a3161220fc317935323fe423c9c68c19102e4e4c604938f272b23d446d8ef6a727100489c538da11e234c584862f11a2307460b935323fe073c0e481d5275e20fc9d1871d10aa214c4ac8c1f182a236448c8afd15da23e42238519087e0ddc03f8c0aa11f234c584862f11a2307460b935323fe073c0ea93a30e3a30348478c092726306442a938d183d4e4e4698c0d11a2307460b8b0926a6423c604862f23fe4e8c38e881726f24e3e3a68c1ea6f323d46cc8d88a6a721a44368859182a307c8ebc1931831423e4698c0d161218bc41f93a311a230748478c19102e4d4c5798f231f2a2fbc202913921d247fc1a483d0a273074c0ea83d2a11f0ed4584862f107e4e8c38e88d3182e216442a8853275e47fc60f8c151826074c0ea88d907a624645bc8b030d3e07a48eb4b0991a6305c4688c1d211e205440b880b101a4de460c8627271e47fc0e99393161230241e988e70802101445c8d6786160de2584d393271e4ebc46988d1183a423c40b8c19102a2c2460f8d6727461c7489c8c0b00fe40c43f98afd25662bb46db8c0ca27300ac4698c17211e) (ReplayFast.packedGroup 6 0x1e246d953fb85d2004a9fcc87112594fde46c810ea7eb11c42378076a7e711ec23c8076a7e312d41e85311860e4c4275bc3031d6d4fbe5168f92a7db0b8421e53eb88764f0a953c85710b200423c9c793190100ae01592a699cf00ac6735233805648ca91cc02b247149560159254801700ac0054ebb80563aea69dc02b1a75454e01591529f7b00ac7de4f9b80563e6a7c5c02b1f153e160158f84802700ac00940118056004200ac02b0029419e01590669f0f00ac7c34f5780563d5a702c02b1c09380e0158e029c8f00ac7234def805637ba725c02b1c9535f60158d7c99e300ac6784d2180563482027c02b009d014601580509a3300ac68c4077805601da675c02b19d533360158ccc99db00ac67653e9860e28e29f3c6670cd232da9f2c02b087a10fc172816d00ed4f8e0158bc90022005400980410f8d3af62018ebca7c30c641264b69918e2da29efc403217d4f761f580caa3b700ac00a91da9ecf00ac3a387491ecd4f6e01593db0e9a1d2c00853db80561d343a5801320ce2b629ecc92d21d20f629ebcc9d093631529eacc2904b631ea9e9c7810f0a17e432f528f80564a3a9e8c31d06360eca7c4d2b726350d663b08f8906b1169e01587eb0b56169c35c804ea3bf00ac666880c913f1a4434c86af021500be44f802ea17300ac00a91dea00b00ac1ea87c921721f1270acf9d11212ca631484e38dc2356436b846b833a2a421e2c1d520090bfe70a91e0837b0f7c12d88dd0faa1e2411c87a3154e2ac46948cd1022e285c57c87b507820f14594829f074e0eac30b81bd05fe138c0c7899f08d54f3e1a3827ca79b006400b855100ea09329e5cecb15f11d7e46c88410ebe3e629e4c49b12414f1e408880b06860bba9e2c02b0026004400a8a8aa7870d0417753c184b61f6c3da400d882e256400653bf8c4a14cc2e853bd8036172c17853bb8e12059c36d53ad8fda1f1269ec7ef1a794e8e08383d8a73721c449a4a9183962a429ccc78111661dfa9c2c727196549a637788f4a44b05b422151f583e2306a6e7c1011b9d462639b9248a1c31fd48b950b183aa073436d509b92ba4aca847c46106b613c2778c2010f0938662ba92d496131b3436281bb24d10cce430892a83e71fd446041f191a6423c60c83330fca305c42987c522262c240f888e11b1a15cc34981f3102a203419f822723fe363e082808e83e7234c8478c19182e0ccc4298b091af2307c0f8895718264614607854711c21a4c0758d8f11a2307437c8959181a1f943e2825111ea2bc45558a81143a19fc46488c5119a1e7c3f08bef1c32302424d83c883e3234c8478c1906661f9460b88530f8a3bc445f833903e236348ff41f18056234c8478c19182e0ccc42987e51de222dc701882b102a07c43e29113161235e460f88d1183a07cc60881670dc21b6c0058533100e1b8c38481a7088623d46058af1230a2a046078d8f2762151c047867f04da231403f41f38e42304c35481f30f093bc601588d3211e306419987e5182e214c3e291131612234460e861f1de220544158e0321364e6c68d88f5067e3aac57891ff02ca2a043708c110cca46146c790e0a13700ac4698c17211e30644148e0306661f94889861f161214cc2e8909b0db6059c0b591ff1caa2a9284dc02b11a6423c60c8c171c060ccc3f291130c3e214c38491851ef93bc601588d3211e306419987e5182e444c30f88530f8a2c24405880d117214cc2f7833f044e0c2c75585d123fe023c03b93990db6002c0d3843f1a7f074406341f191a6423c60c83330fca305c4298d8d230a34fc35488e123ea00ac46988d1183a423c60c8c17161235e460f833310a61f946c78d3f11c21aa460986f921361ac45ea88e91de246146078547102a20ac701882911ea2bc457a8a81154619fc3b188c50cca07a448e8c11181a12340b3800b03e1426e57e8b0315da2a8c47a8761102a18cc45b4d3f80563bc44698d8f211e306460b833310a6461460785470fca444c2b985550f8a2c246bc8c1f0d2603fc084810503a22f546048f6b1f1609b46058bef20621f840228d3e9de30ccc469908f18321f946c68c1710a61f141288b091af2307c5e691ff275a3abc99d827b18163024818807f094a2bfc4ab86a9143a23c41ed906a9b1f234c8478c19182e0ccc4299185181e1f9488985731b1a1f14584869b0d421a4c5ea80fb01fe3dac13b91fe92df22fc45c8633102a3bc43b0433391a6305c584908f183235e460f8c1511b21e244688c1d173e2c7c5b190b10d5a1fc4349869101d615a42b2909b231225bc8ff81ad0212072c08281d1181211147b58c0b041a0cca4b7c02b0d5a234c8478c190fe22c2434885690aca426c8c48c1710b22034409882b105217444b78c0b2732002c221496f8056234c60b86ad211e30643f88b090d2215a42b2909b23122164409880d1052174470183210d2635e460f88d90f12234460e8b9f163e2d8c6c78bd5270a1b6c371870911ea304c5788aeb15ea1a7c5408d5b1546495c8a38cb312de08341c78aa5020e3024252922492df45e49ad867f072225ba9c2c02b11a62c248478c19182e35e43568859101a380c40986910ad2159441485d11b1e2f5441583210d261fc44688c1d183e2e7c5b1814f018a39247b582750452093c14384050cea23c41e88c0d12ae123498d844f2716))) (q (q (ReplayFast.packedGroup 6 0x2104621550795221b62a82cc451942055460d5503988a306c1c1842eaa03311c6518155183953fe1c18449085d53f603f8c48a9f7328c46c8c8ca9f3026426a4f5f9ebe14c404954f7a6aa302aa72c74129a700540088f6aa99b041ca64c56f0081528e7bf94f0886f10dc487526f8fda49ba2d0c741002912165aa84851cbe532c2d086d6890b121472f848d06920d1425b84cd0676131c36b94a3298b234464954c198620f7462b54a38b3a539429b87cf29461c743e694d2a94722f446f94cc890b1214a514b85970a1b7aa51ce5f29965304a518b84a983397c36f4b85802a00445c285508b431d04280c01509f7004456944858b3a539472f8b55012a0d241a2833b0dbe53a42cf85a10a02121425e8e0911a21f343fd94c111aa243c9f084fb058d530628194f69c13254c45e44858a02234404a8e5f16aa1b7c28086d7090a135ca74859f06760d242ce94e51c121cbc4b28695121e4fde0cd8a909c13030c45e87e70fea254434a83cb152201c40cd8249076653024f9cc8b11b23282242c095098624a448788d5090a066c4f985508a03025472f86df29d21b5c38e848d0a6e1f3c28087431c1212f464987eb29a5030e06194c49c13397c36f86d70e860254a74859f029e539464987eb0fee325c39784d7091a234c34a81f10202382462393f719193826a6488c711b23822a7ac9fd1402233a280c09529d216842cf833b06921674a7288bd0fe253d425e850129ef141c34a94f3818a53cc72454f592525332a79d4c5029953c681a88f6a9df32c498d54ed918e23645fe8c61182a31ec58d8be2a9d7064c64c54e98a9e154c00c8b848b3b16742fb8552a9cf17dc45e54e58b1a14bc2a754e3a9a230d446e8c8ea05b090c18f4e09987e40b470489fca9c3236464354df91b630c2a5cc2e70451529626684cf00252d56a5c94a50036123429b87cf0aa2397c2a78075252e163436b81d52882004c5e682e7099a131c82a94d90fee1fc4a6f88d516a9537e38e94d3a9a653767b18c97123a2bfc555879f29b740d464a4437886e1b7aa6cd2971925535e1a494d586822032a5cc01b0aa2397c03994b8a9a7325ca68c8d911b630aaa67c95d117953363978960a97352e4a65c1d5039a1b62a5cc0172971530ea6194c980fe312461f94c78326310aa62c19902ed530e03f8c46a983322c62292c7194152fe1c189fca97b05240a5819f01cd40b663d8c3f18a230548168be2a977310c62a8c1918fe0a445f353d5a7aa2feaa05c4c1281552e60bb86dea96f2aaca5acf6329671e8c60b823917fd14062818501117952c63f8854ea95f0de44b088bca95b2e3c5e58c8d180a30cc60e81bd870206f2a55cbcf1726301c6478c1f096230d2a54caab0f3d529e1b8831ea94b397ca51c7410dad528666088f50df2313aa4fc47b00ed52760b681a50885526e2fe8534a93301dc2e38f84a92f20344148e03292b4a3c912549383a2072c2225491868a13729c9c8db2725523e03980750911523611c83e905453bc64ae8ef0894312842518cb2a91710241d9548983be1d8c0df8128a90f1cec39b8ad780262b5a41bc95d106d52162fb85fd0f0d520e1bb87e9059d335e69391550d0e335c33f548190ae2164794547f8bde14d29d9c241276537a632d8de8a8fb0e444ea547b820a1a62a3cc245076551de34886930aea03fc794528383ce07a49415475867e204a520ca4109653d4e7a984f6a8e72404406509782b2425aa08c56d282151c61a2827ca8471d34a114ea7918a3a9aa37c8c304721e82a36c4d30e7e24d2a35c1cf088a0f1418782f0a8d309ec1ec94510d1e4152a33c3cf0f99519622a808928c74224217546182020ffc1eb4b1590c62c5299fc26f267d517e13783d6a8bb1cf4928545b86d60b1aa2cc2731a79515e2e7880aa8ab035c93954538ae60102a06c1092819514609883d927465034a25803c8263134c098544f88be13ca7c3c5751f0e131c2648db4a89b43a43e454398aea12fc25e9438a89715cc3e65449896a10faa22c27307fa1fa4a2254479afa243aa22d0051ce9510e19d88bc95af004400a8ad6a88318bc0ea8349002546360f1918ca87f041c34c543d897e2f341fa84bd28773ca41ea54398026509aa1bc86910ce3ca2a1ac85d10be3ca218bc8bf116e0c5c1bc543393c2265a96cc74d02124b62a18c5cf278d50be2698934a85b0fdc7cb542b90ca2b4aa14c35d1f41509e2b9857500220102a12c1a10405508e3a58bc8a84309ec7de86988b7b16f431885f70a69507e4cf898b009550766db842f0dc633da9ffc44f24024ffc523541b859e0b34189837ca8330fdc9a25417890e01cc0d081a90cbe1dfaa0acaed1f95504e3e2827b141d50463f787c6a81f09ec26883d0a81b21bc4388f28a817259c4955067a0ce1a62a04c85906da22ea706ce0d0ec9501e19c837aa80b0ffc70d54039eee24b44308f28a5471bbc366447d88fe11f403b51278db61b5c0b685c700ed1eb624d88db0f5a1e3c9514b0d88be29245788aff24f613cc6608e6d0602449c0c68b0c9b7b13c46de83a6a803101c202804e9fff11e47ff52af9276379a793c7871e4e1df2951c45f07ba0e0448d8aff15fa2c145088a1d15da261c1e083c31cda330479983a9255e06442f592a299ab10d4218838f0722116422b8cd4a7ff2bb46aa53fd96da) (ReplayFast.packedGroup 6 0x57f464b87f30b3a3d8c38e84850a6e1f3c4ac88d30e8200541b788e7117a20fc87483d129c6246457f8aab296557f63a394e1002957c6a7486deabc7122c21e559587fa565472855df85e2572e19f83430f99555e60b8c5318fa04945f2436988de0b741b455159862126c62b54e784de0d2a88dc3372235536619385311ebe324aa58c2dd0879446e16e834329ce01da7afc3b725ba561c00a4327864e397c36b4327a9b22344aab8f5f064e446c1db94d92bc61214a8a94b10e8e004ca7095cb11be57c418c854f0fee093aa70c93f1eed52c6a6c8f5f064e111cae5871d29624fb664b951327da538448c53ed95fa2bb4aef4f5f864e555c24296011ebe4fb4afe5601a2360edcb009514864f0c9caab8e5f2c050c9ea6c9557090a234419396050dad0c9e3a194b1090a555c7dd94d9064e4be4ae595d6a96352c4a6c4cf9927e33e2b03d2970daa57a2b02c5f127c9580e36f84391021580621e82e70e82004aaffd513123157f636b86db0be205b403b5515a2365452afdc173088957e6315862f0f9957dea5c8277002557d61708228abe7544c77b55f1925e24b43a3905710ed552eaa58c04abdf0244049808f2a1557b69eb8c2eabd7314424d8c2aabd30bb422255e7985a126c62955e5985a362462955e39c86234ca6c55e19ec6536c3cf8d0515e6577ea788c94a9b3555c72f92f929b22b62aeec01304ea52e6a5c8012abb72154a4c55d99016561c43d55d78122024c0478d48abab323464d8c0518b230ccae9c841111d44168828ca2aba309ec1e855c3980e307cae18c5aab9f4ddcae895cf26ad15166518c8f193a32143c485449c6330bc5f88e31184557469bb8c47191a326c6028c1d1866554412d8841198a0f7c76755cf82aa306460a8bef17aa302412d884107ce12947678cc496af30545f78c0d16ae302277dd58725ba3bea882cc49191e32746038c5b220a30d2ae6c45508a1541ea838692ab971fac2a75357a6ae302aae4cbfd18a22db460a55c79ef657162928db6ab87205c78355c198fa1be464a54c5a98a3162adfcc9b0df231faac4d58919193ff64a08ffca7134e246db55bd9b6e36647904f7b84b63deaaddc8f92a4e302c7368c36ab73549cacb8c0aab6f03f479455b58e5e1b5a8a0cdaf22822462765cecb198956ce61c849518950f5e5e48f2907ad56c60ff8a910db556be6218155183156b6062803cab57298c56a5169a2d23122ad4cc470df230f2ad3cc3f092a3142ad2c49b186d568eac28918a5bb173496e55a185be0da61b4831eab3f4fec1144da7807a00fc6d35141a2823152acecdc7278a36bc56b559b862a1222abfc0972afe1d1436d559988661cd4abf86da8867173439886d6885710ac5158a5a860322641808890865b10cc196842eab2f117c61b50078336401aacac2b30a25564e8498bb6ab23145428c84151f6150cea19823cab1f31542478c2eab1b0e24618558b9b6a41545c040c1818200f281dd03b1881562637c8c7aab0f202c1a18810ab0b560c4208c2f2062310aac1cc3f206230aa6a4c011248637f40098d4915ad560611f8228aaff025443d9562aafb310c7868c18aaf70b7c406557982e2023aa92cc9f1916549464c557799620222abac193185d55ce0c98c54aae30dac28d556f986e126c610517ba2f62bfaab6c1f920c155ae888842caad311542195567a7f62032ab1c16702e2558c03b55659d963c82aaec6d72aba1b7aab1d133011d4dde7b79376aac30f4c1e8803d04ea3ca2aafc23917e155760e780c2aab7235403f4ee19ab63b82aacc27b07b1555e2a7859f0b1a390c2a88e5f0dbe01cc5488694aaab320434f8be8aaa712946185551988e1294619554f894a3102aa6cc47092a3162aa5c239183954761b788bca9d700440bb52efa6da304a657cb03154653ac7698c4a890b54742428caf25dd55263988630aa5b0d0419d831ea4e3131c9384caf8a622044a6b8caf08761b840ea952caa8f0b94408554580265392aa1c7432a86346449555438e861a42242ce4309095506a6b82e52a7f203440885cd10f554f621d86e0aa7707447944edb8036546c76d81d5002954e6367880b0c5e21eaa94d5272a523c327e0cfc1183954de6228f0d1835546e00c85cf2a3554d63848076aa672bac6ad891b1941548e04b9522aa63305c7868c40aa5f0d24495552d8c5e0052a8ed2ef090a5474367951903aa390c00d8edb002954ae0e881cd018e023aa62c449298954a6844842caa4f11542278c0caa4b1e24981517b943a31146018c8b22f630c2a21c3492885548e04c84dea98b311c6198c59191a326c5ab8c0489f7005400984faa5df5314977552186ea3822977c4850bfa154c29b86e30f9e324c3f887eb25dd547e7bf88f8aa3b12147218e5f0032546ea8d86e0a5df3254a6d8f6325dd52a6a548af0aa3706740e68176a9d730bc6008c5510ea30625aad4ab193912165aa84851cbe204421d86dea02f1fc43f5887a970b405c0084b5596aa2e1424254cb9942327ca758c8a970b397ca659519170a3b6c36b4b859cbe2e12a8cc34910153d7e6848f5f0dad545e008862725f1545697c8ad2aa27321c4208c90aa23538c64b891d15fa2bb463e8c950df223e27aac3df1ea951961c19464aa1f1a6434886b11c915436a6f8ca0aa1721e46da54cd8d2653343485509987e)) (q (ReplayFast.packedGroup 6 0x1cc4b2749cd993e0c9c38e89cd0b8e195c30186e32d5e1b840a79181188a12542278db72b7a2bac41f8a2b101e0b4c2185181a52e05d456c49cd8e3a327cb4c83270f122f1c5c58b470f9e5ac464086f90e4a1c9cb5796b32d725adc6228db715e22bdc50e89871ef62734618918117d15adeb4a96b717815ae6b4c8aff15fa3b2457682592d2d5ade5e38b8b168e20fc4268cb319be05fc03b871b2266342456c56b3904229ccb4256b18e3a476c62296b50e061c0410e96b315fd087622784950e3a2f1c5c58b471b92246c426821d14365ac2b4cc42319625a6210ecaa9145a108c4cd8cdf13fe32cc0dd8431043a10bab5acc45089e1c7447c8af12d672874b58cf7b2cee30c28edd28f2d62342498b86d715b21734176962f088605cc8ed56b1aa6a0b9466d930b08862b643699296a05b0b8c81656af8b9e5922b56d3f527c95aae05080a309ed42e600890b8ad5318243d756a7904e171c32b870b0c055a963b18761036a267c53a86450a9217943cf549fa7ca3ffca4f56a3a35e4272b50ca750c8952bea5788bd066e203ab10ce032c415a7e42c836f096e4dc428c569d9ffe33c2b4dc829064e5a32b4cc82308c223dab3bc65b0d4e375408494812d3220ac4569676acd30fd42b48565287a59a2b4cc6910d2615a42b281072ace14c2b4bc7250e4e32cc66f86ff08c623e212cc259109a2be2b4ad28f27c95a4e32d895d2bea5a46415829aabeb01dc0ff95f4ad1f0b9403b568d9052171c3828602ad1700e401b87b4ad1333c4893563f904e1c1c4a8865b121e58fc3be81a10d6a1b6c36b81c30b8e35f410153198b8e180a1abc35726314cb6233932c9dbb1f3c29b8edd064d2ea61868ba88dbb4cbc36e5687800e09542ae87b4ad0b1524410879ead0744340f38768ad031854294855cacff25741008de8acfb070cb3dc197040559e632d86a70ef959dea9a877ca1b3212c86c5675820e59ce2b28040ace350f41e9566f8c8231aab36c789149d59ae38187011325400e8018b0cacd3388cab05429889e50a2b31c0f9007954fe7a3966304ea54fa2cbc6990b2e1a4ab33c69b0d22433c3498e97205e1b5c3708709152159960b586da9e6b28bc57f842d12360b4c79a5663844e3d1ab30c455070610b2b2fc1e319c134ae69583a8acbb11544c4565b923a2464af688412bd5596623783110879582e6ad960aaa2b54546505655acaa31a2b2bc6d50a6a0242b2ac6f918bd545ea8b8d0886671d1c19956538992131c0095651888a0d2c0b98012ac9f535c0ea963cac9b173c29a880b0c5a5762b25d29705da08a42e6880d068e21ea6cfcd9f123559262b28534ac8f1b6c36b816d0b8601dab22c1751a12446421f86e12a6a06a42f9871aac8705ccb20d1192c8157d6a9a963e9fa311bc7e895f4ac83002c21f563f8f06168c3c0563d8022476ab1dc83f226558e6a9a9126ac6f4b9466d85770d2158d6255899eaa6b1c14a9a56338d563bc2b18d2e52c5e026c0b986e11d2e1a4434c80ff0d7558bea6b962aac5b3a5c34c562b90b24cea04dc0151e52026aaf1c4b72bc558a623288f8ac4f21344cf4363933e280c1b1422d845a0e1412a89a4ac4b172400a50bb80ea42eab11c97113f52d961ef838104b62d92b10c29b00ed587e18c848aac3b05d4663561b95e21512170c6e102ea0b8416e80410ade40e600a81730dc115365c58bc7191640e4601448598ae117c60d4327864e17f424285530b3e15343485619a07a45a2a6ccca1188a56f462b4d13991623746184d0baa26325a2c6caed0a8b305c7368c528a63010401e869684974fd41728fbb04960dd49fa831e890b14c419386d10d9e1c742fe84850a6e1f3ca6c872f0e861d043a296190b3e16343fb87eb0d2a3ca4aec8d0b11a21512685cd0b1a2633c2685cd0b0e35586619385fd0aa557c69fa8440aa23117c62954d98a620c9c2fe87f10aa54fb611c9222a237320c61e9389189d344e23c8d12a07306f461845318a62324a2d0d0f115e114c629883270d9e561cb0945319c860c9e193853129b223442d086d69fb33f6460e45a18e86168488d871d064e14c47af94d90a6e1f3cb0990392be21fdc3f585458a8a4fb446994c32bfa236461f845518293dfe64b8c95188240f47bf9510a073584c29880190b3a57c42cf86df2072065c46f8786abe30254af854a395da528c64a56138e821d1400a55e18c5e21e2a6ec7310e6a00522d0c7430b413f666348c0519062c6c5f545a1ac261cbc19385310dbe05b41db911b0e3a3d7ca6c84850a6e1f3c2d08fd90fda53742029344a9bb325ca7194dd2bda57ac0c98c949fb347dc29780190a6e1f3cb0c854b0fd601dcaf082dd1fb158662a9805300ea239447388d30d2a039c245814d087a042c19f83d08b4314c41db85a0ac2f1fac02956138e860c9c29883b722361c747af94d9090a1684b0987ed082e0dac9f684472c2b237c28a56138a6e1f3c46f88e711a6580422394db192a53c4b08ccb12c09583e37c8c28ac1b1be463e560babca325ab04d4db15fe2aacb02cc17223a2ffab00c43d066e1452af1c36f0a31446e1938531223653643f880192bc557f662394fb00fd578e2a9807320721b7a88dd4d911a253643f8855300ea0c9c29883b70dbe05b424295fd0e82005446f88d32236578aafed4d90fca0c9c2988f5f076e) (q (ReplayFast.packedGroup 6 0x2a0466b56bf8f120eec9968993133e2134b1b8ab515fa2be4198891aac6f151c5548d6519ad58c644e8c1b021e1fd4633854719161e245e38b8b168e1f3c17a837305ca4eec2378c572c6239b45788aab150228f469382332c6e5996343867f01b23a12b1bc69b2c6d58c644e86e30df234246408ad922665ad445188a502e61e0c0e391188ab7327c08787f518ce322c38e821d0ab6205403296391901156e08787f50e3a156cb18421d90560872b13c7250e4e46bcb5189932c4e246a9ddc2e52616497c56c424b849601dc9dd966515b159de3718eb91b6e59dc62b51b1904646c2b5ec0930ba55aee47a80892b515ae6a9a8783032e1b6a9ddd3bb2d69387646686692462083c1088af9122e213421a842d1332061470e56b5a5ca5ac6b588012a863006ca1856b190b2559ab53c95d1a6959de204895d1a6a58fc1d9967701c93a8e2e785351d463e12b52cc3d1e1a304ab49c6db0dae2a44b16525f847e0b8c18f4b85848a0dcc03880750812257423e925f2c7e56841d98b8501c95a3636d843302e20044953957aad0f011c2c5567783f21ddc95394ceac7f1054100851caa7b173c5ae54af8a6203ec349549583762a62974cc3f1b6e314292fc95d03f234d28c0cc391b6e312a8bdc5c7252d404e2e381a700ed3a3e37c8ada9b8312342224d3fac8a34fc008489d8b9e4b94b179038912f069c1d9467d82da1b82322d49500ed156e10e963884971964b46421d88ea0dcc1728245063d043e08788971926092c6228c9f021e227445888ad102a300c6458bc7168e1ffc2bc887f13e61f3c4158e03105205fc10e938b18ae19f4640807f0ab607643c48f1d0df25acc5398aeb15ea337c6ad8aa314ee1d946e986448cfb31149c58c571806322ca9a81ff20c21ad45f4855b18361154974455b988a11fc747851d0a3230c41ed848d22f640c210ec17f18061c746228c9f0f122f1c5c58b470af21f3c10e8c810e4a1c9cb598a73213a460210ec71d188a5a4c62b931b2d6a2bac3808d5b0439092e649810f10fe20ac70189f30ffe322c6018c9f049605fc40a8789178e2e2c5a385790f9e0d646408f1d0df25acc5398af115d62bd466f8ec91ab62a8c53b82591ba6497a1acc72f2c71092e0bf88150f122f1c5c58b470f9e1c74b1c8c810e4a1c9c78e96b314e62bc466f8ec904b232ca087cc930ffe156c19396a713e60d644a98d7d11aa243c9728c1b19e21c1c087824a86b327cc3ff855b2026300c62b8359188a37042a6c8d518350d664f987ff0ab6404c19396a711e615e443f842111aa306c2a6867d19020d64a4f81d5098e4b94b1e467d8e6a1cc4a57454d8ab61ffc19396a711aa306c21089f3202623cc2bc887f2c7e32041ac953d293d0d6660191830472315c6458bc7168e27cc61895150a9a096c1c0888f1ff615244258a1b144237d455183ab1dd619f433d8358a0271c74b1f9013064e5a9cb3b89531afa2354487807f19e2092e1258c44acef1c74b1f83272d5e57d4aad8c44abeb5a2423c82e526162b647dd91332a7a110c0b992848ab7156c64954579f16515c56c553d8992131cb1e85cd10ae54f440754afac5e58f2a1ec1752c8a36c4222874505d6004292fccb30c8a06d43b2455b8ab6235a765d2971f76171c9fa424ba3b6092a663c49d0db927360318cdf14f632cc3228ea08ab7327c1938c8b0f12300c3ff89f30f9e27347658c81198e311492f943d14e61e24b5986f9072a2f1c5c58b470af221fcb5787450e8258f442c956715b202bca578aff15fa2c0c5408ec915da2a8c8d7806312f6265c4c98a5914f626b4afa884b22ea156aafac7892d0e19144b890eb0ec2150434f80db0d0952be48e9031091a30c41fa8e22a87b320453987892d6615e443f9013287a52bc4258dd315fe3b2476a8af918620944a8ec3f507a152be6408a730f125acc37c8bc7168e547457f8afd16062bb455191af00c6264c52c8a7b295d54763c48c812d661be45e38b8b168e246448e9031109a5a8c6188af115ea0a5c5558aa32d4950f664086f9178e2d1c246891d15fe2bf45818ec915da2a8c8d780631326296453d94af10963b54a1e8c30a95f3b246408b8b168e5a1c32290eb0ec2275c14b958ca4bf322c6018c9f13e61ffc3c489cd1d9632045398cc7188a1f3cb598bc717162d1c2bc871d0e4a1c9c92f918100e6171c3708a910b2d497e3928bc717162d1c24689172d4612945788c311d920fd457c825107a146063c49181109a4bd412c51819966268c52b918094e7108c4118a72a30327e466f817f235e116438d8af115d61b6c7648a2b029e5a1c16c8430998f11b492f9695198e10f42e3918102e60bac9728014a4bf4b948edc4b7097258f2809c8570ca215a48094ecb8cb6476c4ae8c451d961cd4398963d10b25472765c65b2d3611f44ae87cf2bea5a4c1ba883f10ae2164b1e81f91d1e30c47658ed4939b327c6018c57139a497c6228daf27122bfc37c8a1d19023dec618872f2ced497e6018c9f18ae5a643c4857910fe1f3c8ed8c810df25accb58969500ea171c32b94af107e215c42c89192c7a2bf40b98aed24bd52be4b094aead631be45e38b8b168e123448e8aff15fa2c0c7648aed15460964997806319be29ecb5886051096223c61896b78992131cb1e56b1996619140f08764a3b7196cb4d969523b6) (ReplayFast.packedGroup 6 0x561c24194ea8953209c2e39446886f20cc240890e874b00546694359a7ea12dc28c4151955237d48858a4e81cb005c072410f8812091416340038006324a02fc383046658dc7438a4e80070544479810f0fea21fc4f987cf0006322c633878900be0e9462284a906b22bfc5818aa311aa306c55585471a4e1e7c1828b8b168e0e0c11989d721d62afc412872f1dc632021acc3a5188a209c6d79031123a0d6462b8c31091a254c1bb83fd121e146c85f848320b10e964138327074a14b42e3931925f222d4452843728ad14b641393f327ca4b94b27405f821e1fd4633800302a227cc3e7852d188a12a43378afd145a1b6c36b814f1d2e235402f8c1b12a6315c24a94fe8cdf4c5c62288271b5e40c448c891d18ae30c441f848d12a60ddc1fe8b110a360f44972880d0db62b640e18f688953151c5e38b4711e621fc3718cf10e1a1c1c17a8c810d3a12a457f8afd16062a045a48aa30d0e3b8c3b1818921ad12a66d784a918ad14b64f19688874b33c43679546816f4fcc48740039916054438e8827021e1fd44f98003262e1b6c36b85c71d2e017c45195632d6a2b64062869880bf1b5c2e386db262e209c4878d7d03361a64afa8a9080071fd4633871d0a8e2f1c5c58b47050e1f3c35e86e30e1633c438382f519021c94393869d13c63114001805f091a12542528c570a5a30c202fc78912362bfc57e8aab15023b2451687a30d0e19fc57c80b7119a199c70e820f12ea0e9406c89c722c5000e38e8cf10fea319c3838c810d3a1c9c39282f50dc61e242a38bc717162d1c479828710fe1f3c41f8917109a26644be80871966271c4d68ac113fe28241b0866f18ae000c5178a3115562a0455187a30f3e1a1c33f8825016e45e402f8ec1046607a406d400393c6311417a87f518ce151c5c58b470f9e1af446a8c1b07061124549842d148e0b640018cf68cdf1c1c678870b104e19ba67bc44929fe13d40f3816095272aa452791a10f45278e1b98827113a11e49dd46dd829e53fa337d52125ca1972323cc3d0706304a2dcc0a501421da2296cd7d07fa37620a8c151192512a64158919123a40c441f848d186244cc1fe8e2315b2173c7c24359923224746d79031107e123462b85b91861092eada8e971fc905460a8810f0fea27cc3e786bd168e2e2c5e38c8b18ce327c3c485471e5e092c60d835915fa246448e883f091a14b46228daf206212a462b8c310b72320434e96b30df20194786882315e2191c54080d90d0d16e61fe83770fea2a4c4ae851b0a2a07fc0fc820100ee588402883190ca60b1c1378bc88a5b123464f8c670a5a320403288150db914b6246943d0e5e5ae4a2b43598a8e1e245548aed1a4e5a141dd932d0466264c4cb8a6721d616e4527838712e2155c296424b993e1fd46338359188a092c57e891d1b5e40c42468c57186233dc9878e5119025064084806517922054972424b8f12311433787cf0fea319c2a38aa91aca2bb4693879f045620541258c810df24e2447c868718ae111c064948a84971cbc4f1824a8cdf1fd463386a10d3a2fa464092cb186240c41c48afd149e2bb433793891d72315c10096a686b3327c1ac8afd1232247441f848d2d2a20a436ed43d28ad0d6610e8421072a1f3c3fa8c670f123cbc2a38bc7168e2aa46b28aed1a4e5a143cf822b060a205436e8b03154648c41ac8c810df223e43b18687088e062c06493e9076607a42078be8a4631a741ac8c808dbb2f1c5c58b471232247441f884d091a1b74a2b961d18ad3a8e51e88c9265538b61ce868299ef2a4c5c24cd5a3625a8a5c2c3770812257423e851495271964b4d415182a2324a323c993213a267c42695328ab71bf441088f482a3327c6458789021e1fd4633828710fe27cc3e785470ab62e1460d81510776208ca544151968e2e2c5e38cd7188a0e0c22a85470f121af466a8af115d62aac5408a5f13ae356c5158a3d1a4e19a4333823312da25e44b8898d14ee2a4c4ff89970c8e0cb438180d902a22d0439680470ab2161266acc45070611542a3878911f21b8c3808cd50f462a9c55889d5142e19dc1d64cd5978e4cb45a3899313ee0e0c22a878917161c7411990eb13ae28bc67b832c970b156c6228c9f021e1fd46338c8b178e2e2c5a3871d050e27cc3e786bd072a335464096b90d7a1f3c4f9810f050e2d1c5c58bc719161fd46338c9f0ab631141ca8cd519021c745c2824ba862092a66ac5470f121a74b5986f900ca208c716962715e22bac5558a811d9228ac66a4e2d8a8e1e2457f8afd15562a047648a2d19ab349c66a867e84970c9ca9a824a970b156c64f871d021e1fd40388b8521765a4a5c2c2f5064e0e54622810f0fea319c2a38c8b0f122f1c5c58b470e3a0a1c4f987cf0d7a278c5788aeb15562a047648d5b145628f46938b8519aa19fc4eb8703071e50ca66ad2310cce083c1088af9122e186466a81bb1c392e160388c4518ce322c34d86a12cce2fa46188ea3295e58ec66249e3848a0dcc03882f5072a31143fa8c670a8e2f1c5a382870f9e59dc98b8b8518ae5a3498d932f15b220844cd820d2266278c41f823d1c5a3c822adcc9f021e1fd46338c8b178e2e2c5a3871d13e61f3c2ad8c1b19ae3204b1896b9915a22bc41596b91c0558c6b18963899af151c3c487250e4e1a74b5986f900ca5afc4118af11556))))) (q (q (q (ReplayFast.packedGroup 6 0x134449652478e8607440e692110dc148f6b06951ea423165cb16517b882a146a851c4cd1f16024284cd52711ed403642a892a9ebf173c7af4f699a5e4bba79acc692caa4602747c74312552b7656e8e8f151636dc5704e8781f600f2571cc4f1b6e30f22d1c7430d5e14c407d85968a532ae4791884515f20c94449436790320d9c4c944338b4605321b3c3bd075643ac3ce868285eb034429042c190325992001cca10006324a145c69f07d62aa46b28df51692349473991550a420666466912c8007322c0018c9903322fa4a2d8c1b1ed21fec14389f30f9e0a2c64082c1199a1c3417a802b02fe20544208789178e2e2c1b38c450866199c3348505154e356c48c871d262e14a2282c7890a0914a65e38b8b168e1c7439287270dae1b6c2e6816702d658f456c8321041a32d2219c3830ed642444ea8acd14fa22443aa8e7286cf05b46d886df23b6491a17acc1b1932315c17a900d18890bd6666870d1d0d0b0600187fb1ed2516c145832705ea10cc1b38c4519163264420878918362f1c5c581990ff227cc3e796af0a520b04039817f090655fc79a871d0ed624643348aff1556141669285210f3d0d9e1b385cf0a0914a60018c991036206421982f509c20c9c1458c8b10821e24a2d8c1b178e2d1c0cc8f690ff215e43fd828713e61f3cb578505188a0b04039817f090655fc031899b1e6a296450492dd0e3a58f43b589190642199c57f8b0106be3b247918ae9113218242ae42c19ed2000c16090991af90b0600187f9064e5abc3fd8efb25ba171cabf8077040a3cd4b1e83712c9e568416085128a0b0d9c2e38504886706645f4828b19021a7c17a83271916000c64c88410f12516c60d8f690ff21fec4f9870b19e21c348518ae31afa0dc40748c4524be0e0c3718bc717161f3cb57917b15b230c405783e1198a2bfc57e8a1102a22d2473d852085eb0a2c0018c991916516c7b487fb050e1fe44f9896518ae0bd422384330a51428e0cc8be90516320434f83271916000c64c884128b6306c7b487f90ff61b8c3858cf10e1a03a48518d7d06e22b8c92f8c45242230c48bdd6af22f62b62908c38301ae0f846628aff1502284491e517b820e165c36880c6a1470a2c0018c991916516c7b487fb050e27cc4b28c5705ea522c22385288517322c0018c9928b63da43fd82870ff227cc1458ccd105e306c39786a72d1239346228c57201b1124294428b9ed21c1c001819905161fe2743cced20190a2e193828b1d0d141696e8d7d27ca12e428250998b8e3bea79ad2dd0db6165c7d88e491e52535caca45059afa243c9f2924b0a062f34aa080132a2e00ec282428b92aa511c353890f27e60a2a743c3272d5e511c39786a72b321b6cb3d8e869d6b233476b4e5b85ca4c2a0ccc19919252e9619f822705092b8e2398cf106e259349dd476ba122428a1b3d2f9252e593456c419980061fec3fc8f6906ce1dac20a804d0d5e066400187f90d5e326464587fb1ed20d9c3b58415009a516c1938e5b174a2b8c5538efb1a524d2475a8ae895c7000c3fd87f91ed2516c1b3876b19160c9c72d96af0d5e32644208415009a27cc77d92dd2692171c571957f157258f4580924b29ae311485f947c9cb75abc3578c9910821054026870b19e235f41b8925f27762b6462280fb0292052c7ea81f51b62004433082fb0b5230c42aa9191198906664168ccd0e1a06625d2c4731afa120c2e386df2aba2a440a44505849a0b1c1b5850510f6527c908419983f605340a581991b62198436f86db1cbe4a62419c17501251dae4aa82010d6a396a1b3cc9328b63da400187fb050e1fe44f98c8b1932315c1b384470a5233b4219452990821e2460d8b8b168e311424a83831e422bfc57e8a111d92275c5168f9915d214a4a81842d017e085c195897913d227fc13182f9176110ce19393f30e16171c8bd931925f2164c29a8ad886cf000c64c8c8b10821e2462b945b18362f1c5c58f6913e61f3c219896505ea2054666817f0e1a403462283831e422bfc55589d71a4a20cc3cf42f58006326464588410f12315ca2d8c1b17162d1c7b487fb13e60c9c4878cf10e1a522c17a83672c9a311492f849508920e0c7908f3515b22bf476489d7015e28b47cc8ae90a5210b410b832b213110ce0018c99191621043fc87fb009a3da44f987cf0e0e1ad42198815199a20bc3b58c451e422bfc5808aab1d923c8c5d2476b82da449c39887352c7a0bac22144339ed21c1c645945b1836000c64c87f913e60c9c48794472c9a10ccacc963d2496311479a8aab1d922ba457185550ed64042806c16d201a48925d2c8910c662b8e3e7878910823b745d24367905e2b8c1b391df102218a443d548b99e220bc3859541293d3cd624a844907063cd2a3eccc51861516e46a8f68a8af1ad420780e303fa403aa23c65526314dc68678b99217e1d043a28bcc9d0f3a1c3bf5231832631fa8d0c6910aca0ff48b1ce231622575a899c26928b544a657282c6a2173a14527505985da08a27b4c00329953b0618c924a9d0f164c3484e51a50a2df270ec7050caa1df267bc473096e564421f400380063282669c99321d651f44b44ac1905245ea55fc2e5088528c63d18d5f1761278e0ea9128906719a42904825a44a05b4337c341087d14b61b7885926e112a641392e50952243c36f83b72c06) (ReplayFast.packedGroup 6 0x1b5c74b950eab9f538cae78c07186a307c1ef8b88ab875b6446c94fb193a570c62456d9adae5404a6381932b855b5ead78c9cad8f530cb6394e2a6a3536c9a88c94adab326c4208ca2ada7311c6518c8317d6316460e954d05215b46300883cad9f30046178be718325b3611c96cb81ae34b2b64c81725d5466e37194e32b9e307ca7195cf194631248cd8c06ad8f4be490884a10f9e530cafe88d9193a301c60f91b9102e39945f656c58942494447585a2ad87096c5ff45838b061ebab5fc61d0bde197a923d25111d624bc2d1892b248e4c941a4809aa6a3325c0c99350ad73151c63554ef902e064c63594ef18b5385670a88f4a98f531c6245677902e0192a77d4ef1ce1599e4a1892f1256130c262886b2789580e4a18dfaa423580c25092111af2323c61f87f30fe24be4943925100fe1ac4a76560389421fc494384a1242235e4b0187f118d61e246518c490fe6301c64292f9183e0e0c22a8b1b1d8e2fb41ef91b91869580e25087f1250e580c2508c47242235e446c87f32b693b3676683c6ab9b0e0cae6560389421fc49439602ac4f0fb47635623844600fab01c4a111b248446bc87f30fe21f3cb0192510d62234c03f8b27174e2dac61c95a9186e302ca7b8bd92b7635145785251a4a21a4ab01c4a1242235e446c87f30fe21f3c27088d300fe2c9c5d38bf316d630f4ad48c0b29ee30e40d9ca730f125acc46c85470d3a335cb1b8d271eb23cbc54e8ab515fa2aac466876304b224747c68b1b03663d72accd62702454be646984a0a423321c25087f324224be4acc88d9188256d6469807e9e37011425283e71e3556669088c96aa4b2bc447b54038a8e52d297cc4a10fe24a1e3548dd524a31a4474b846aa423128449f92f88b4724ac2d1892ea3530f7c60d4b29a3524f022d1cb29250d148eada960308d71b5c23586e08943324c29185a3000621ac436963d098a12847cfc93d125d128600185a310d621b4b1e92111146326464f8817188a168c001886b10da58f4291883f0ff21fec3e786e311ea2bcc7918893069a128460d8409098a3e7c2cb90bb03960714005851289431f3c4518c99102e23d45798f231126322c5788aab1b860bf44488a1d1502000c2628bc717162d1c1c182331f3e165c07f8c8101d604245f486391a2630c41f0917d09420f0a291cc930a46235492852afaaf21b6a928c5230b46000c436886b2c7a315c60d85a311461fe462280032b32165c07f92af02122fa46408c311dbb123c14845238b46315c645878911461fe43fd8c4519321f3c64f88172636113c5788aeb2d722aac5158dc30f3e148c001886d10d658f42698c8b0f122aac76e88d707ee2c44b3345a38b46324a67ec68105eb036417a45a380065494b1d952511aa000c67e8ccb2a4a1b6c62b8c4511464944a018c31091e0e2468993171902322c3fc8bc71716306ca60844905222fa43c487cf2cee165c2d1956701d62a4440a83c302fe286c5548df50f3e349417a83a8a85f28bc2175403a85e500a67ed52519fa000aa92c8a31932327c40b8c4500061f3c49a952519961b6cb11814f039a30c4a31963d0986315aa92c9351932327c40b8c4519161e243718cff11ea5494ad08af115e62bacb118aab1456344c6e185292d7e315cb60c4c3098a58f2b5fc44f0a45518e1c4844f2636123ca315623a81651b4a01d4031269148e5c58b471a2630c41c4848f085e10b44eb821105f2148c05f9622ad730d544228efcad47303476b8bdaad275a4c620569b8c52174ab49c48f185953e604b94f8ad1b134449a5677a48e3eca0bbc097003217240bb86e0accf165cb3381051e51355e27884f3064606bc6ab4d339a660582b33d6af007a165ab27cc29181239cc5eb563b927a24aab18cc5508923062b10c62d0c5214d40494877812e025443b561d9292467ab01c7731ba92ca63168b289e7b031479e86e10be61b6a908c6d70db6072c90855f58b9a2d72a05d40b126956862e68b7cab330d2492385971a322ca4794448799d60c3c2435595838e07440a552098022004c9045591881209041d95533991256244dd4cff8b8e33faa90c4c3098a490aa75c3710a25522e30086d6a8b7322c689945aa88f133cb22808ea5bb314461f8c2b089e4b72967c5f30dc12c565f7825b1829228e4518003162a3d9c649962f1c0605b46774b1580062c549675301a6022bc258ac00311461334267963d0666000c45184cd099e58f445692e51925228e00188a32916511c58a8f66a917000c451948b1ece324c41394d6a917000ca23cc93201b24e48065021898a130ca2348a38006228c4a3948b20423d9c0018947293f218c49652eb87121154975548b9146000c26284c32c7a251c199547d9c064b92810c93110aa324a451c00311462514399900d1925228e00188a31a261d0c96792f91926134c268963d115a4b92451cc8b00064be44518fb3114622b43e78c9f188a315c2278c810df223e45788a1d178e2e2c5a3848d19a6319c3fa8c031ef630c426984d12c7a40846494cd38f121be447c8af115565a145758a2b15021a742a38d2700ca19fc3438823119a199c217842d03060844669545b9ef630c2a23c3332c79500e268963ca777132ca0193d8a5f31d0c97c8e8f0b2e0ccc96788632a754be63a18e8f06664b3c431924701354b761c4842ea533)) (q (ReplayFast.packedGroup 6 0x191c7488be123721ac4614869307ba03ac801cb0d1f8328749b74e9187d6400a722d0f716191b7657188d30dba30fc6468c8f2b123144ad392e9182a0e0c7768aed17c646e435894e318560f748b846dd91a62b8c36e88c729f6538c46c91b913fb316c7228c1e8dbb234c57187fd13fa311c6518c592a9a30741c1829117d646e43588c3307ba45c436d8a2d0db927f64698ae313fa312462d8c1f07061be47768bed23721ac461a91690d2603ac74849fd91a62b8c3fe82a50df256ec5788aab15023e4447886930d2207c436d93470dae49447ea80c51522072c29986250a6201cc0bf81970ba65ad44fe8815116630dc6ce85b1129e2fcc0268bd89f231be4add8af115021a6c35686b113525b345b18b9f181a302c60784952401365e3c491fc95c71ff44698ae307b6105c200841929c6491c7c88c83187a32146098bfb18524f545ba84a51b2e41aa7c8d3771f221a4c72486da9f231a6c3568fd90df23f02571c7fd054a256447886ad0db61b5cb6c8e970d320424548807300e2401c25e8f290b9a18a430e883b116d1ff637187fd12b22b8c46294fb29c646e446995bb15e22a049b288d9190a2fb47398c1e95c71ff44ac86e30d7a42d47c88c8316f62edc61e8c85189e446c571844f092a56f430c8aeb109a28ac9aa88d30c8d4d56a4a842ea16b1b8c6468c8f18a2569c9748af11502234c47081f126ca1a4c8dc80eb1d2230aa7c8c7fd12b21b8c15288d311c2238c0f892510d221a4c924856508d617cc2e9871b02fe069c0d189fd188e30dcadd845f15e22a04508894f17b246e48078c2129ee2ec24fec07f0706403c4fe8ca31c8a316a4fec7892d4a40f485a903d0f120e0c35e95bb2a522bc457582d313ae356c515866924ae3e444fe8161107e21344e3880d1a62205417c9354ad4b1a4c08381090a62558426d8bcd2d6a12341b682c9102a08ac9aa90b5a16a31629aac3832b76549c9ad8af1155628443d28679075948062278cd38fa6334a8e5c3831dd91ff637188d303e248043fe88c729f6538cadd91b915e22a049b288d918b63214722ceed17d91ff690081f111a61b8c15287fd11e20f6c722924708363da2722c2a511e20f6c37186bd0d2603ac23585f30e3605fc6998c8316f62edc61e8c85189e5a9488d9527092a56f45788aeb0c32284451587529a670f6c35e8d33188e30dcadd845f15e22a04508894f17b246e420d937726aa0e9a699c3db00fe106c20287891a66328c62d8c3522d23a423fec1f10ffa30fc6478c7b18a2569c14891ca8ffb1a6c0f888d30dc61ab435896cd19063914b528be10a8e1ff2b66d6cd188e30dc5ec96e5ab765b8e712894ead9b5b346518c592a9a42d2b66c3832b762bc454089a92d963bb45ad8bdd172e1f4c5f68cd727115b2e6258bdb2d8b035c5a0520183e2234c1529201118e538c8dc840111e25b7c356837729da5b14642520183e2234c1529201082e100420c88e9248e1a442aa807f26aa2fcc5ec8c210f121f54b65536d8f121f54b66520191a623c4b6f8377248e1a6c46986e30d5a1ac47e04f69987e32346478c7b18a2569c5f192e9256e4802699d03d1a662fac62c8291183934ce81e93772b76549c5788aeb15ee28444eb8d5b1456261c3349257123610b4217936d1ed2213417c912f1a655b863c4854724215b7eb6e96df0e355b7630096dcadbf06a40d1851cadbb17e44604fc19c663f02250cbef1f2a3032152c4a111a20a92b6dc10725415b5eaf694baa6fb574c9be56cf983e5b166358c0716362fb297ccc1f18d6316c6428bed0a8e190406b81e91a45491e03f8c3ea42345bc33f4fc18f1201fc7e08bf3187253dc61e8bd90a8e2c6c4668f589c7b151c7ac459398d6417c64242a5854a12849089247054a1284b628ffd128224ac1a4883f0b2632349088c89102e4be460a87cf17fa4afc628961d1c795b162c992f9182a0a946468c3f2422322425095891e1a2bc45088b89248f1fdc9234b89982a2ff4ae48b892c060f7c61542a58b264be460a82a50b26323c2c98c8d187e484425087cf2d8a1fdc94356c781a2487ab62cc89102e02245788aab17fa51bc0aa42a58b2630fc64692f9182a484464484a12b123c345788aab15020a92ae7d1b917c50a9663d87cf102e0a9460a8bfd28de01fa152c7f718c2151c34e82a4a98b0f7c1f68bd6966b2cd47fd53ef9e520044a5e537d993a2364b6b4fc198164b1c60f4a278466355a476c14f27dd164e97c92110942164c47692470fee165c35680eb0d2227d44a089431f82289ca628c46944f3f049bb9357144e205c84c8af1155628746ce8bf117ea23749b75247a48e1282476c593242212849be85970d5a041c08486910ad215944fa8f290a6223b42688e2ea6fb1284b62925111d624bc984932509a6026a513cc43180256fc60c8c5504720fa45134f559eaa064c685937d18d53d5664e8c652a264df22c9c4a10b261fdc47292509a771e240c98c6b0b1232124cecc652b7e31fc4ce8c192afa151c34e87fd81ae2bc454086868b274be490884a10f9e1ff4ae196c70d66256c69d9377206615542c98785040207c4b6795cf180a328c61995512daa1e247aa55cfab9e531ab67c7892d9d34ee25092110ffa5b1c35992f92b86100480892491baa159408381091a7612f4ab056c7a5f24844b6356d98db6) (ReplayFast.packedGroup 6 0x24bc1998863133945f662d8c1f1946312464291cb17d9446e87482cea1ef1ae49a950718d6e3f02801c6b7082623c27e0c41b11e12e2624a8b889d0b168c1f28bd49a5b287c4f8829e967b561c59e881096f353e449a43fb8346075a149c2a505260fec646878920661aa42aa8b7912b63e4446988f117d607c4200841701ae30cc602954b172b1f546964b798b2a53ec81985550d521a4c6468c47054a2de4571928696f331646518c9b2daa55945744ae392ae196c57188f08ffb234c60e43fb85260a943fe86a90d2616541fd895b1f22234c47883db0802105c724919b0db50fee14987fd20661aa434983fb16f1165635486930b2a40ca5bccc3f298e16564a089f487f70a4c94382930d521a4c07587fd0ea20a9435e83fb1912314440b844f26362bc45758a11143a356c51585951282323cad38b7923722f8c5ca88c7169a07c25cacbbb16fe2cec5ca4b79991e569c6448bbb16fe538cb2d92dd239e3724a4a459598a21aa45bc88d303e2425461594e326ee4dba1fdc293206615942b486a90d2603ac3fe82a51d0a25047e091b907f6041c08485311a925584469827506760d04ae182cf2b021654a9a877f2cf61b6a7e0d4e32006064c40b8c3518b64c6c469838915e23f0460f5003993a2d0c5c38bc318aa30bcac781f107120f748014e8585261aa434987fd054a23c446981f1212a0f6c1fd94e32b863f5c72486db0dc63a127c8c95b0d6e10644784b9583e22e2622783831d212de647888d3080a57221fdc40507f6570a3fec29312ae1ff49c092868ffb1ff41498957054a1aa434992870cb62b8e57187850efa068c0e2820295c7255c32d8de90efa05049bf47fd8526255c152927680db0fb4036477b86ee0b3c168822327c2093428e831b0ef5168e1ee83e117b50a4e149892505262de44a1892f091a580c3fe85a307b6103420b841926ae2b8cadf95890df2583c40b8c1325d62fea571d35726ee2b8c4dd8af1142228745c48b9511ba41ac12d8bef17a6115473545a385262de44a187fd1f22599c2d14f9185262de40f887fd08aa3e4457588f911ee205cadf4f9192860a940f888f1125e130c246892b145652fc0a786e10c5226725bccb79124a0a4a5bcc8d316f13a169bb87892a4e3c345718af1102e1f444eb92730cf24c0a5bcc7fd05264dcc92886b116f234ce61f8c7b18a230548e58be296f30a4c3fe937324a21ac45bc8c3d18fe313c3238c1317c2549c40b83eb28a92de637c8b7915e255f4b3b918096f31be45558a8126c25b2c4a78be71ce22f72510c38922b23dea4cec6ad013607340e8962d0dc11ff61498d1710c635e449f8333125e1ff40e681d10dc21b6c2f9969b0a6635623fec011002a3f1cb4d80730be6489a149c2930ffa27ac5bc89eb178226746238ca318b2553451095c31a663072510c3fb082257524cec9eb1782531c4ce95c3080a106c9bb96d7032627f24cec3db07f6104420994e314411ff61498bc1054a1ff44b188f11d0a3224646899d0d5a230c2c48c609d0b0a941498bc10ffa258c47888d31d0a311c6518c592a9a485a742c8d3054a0a4c5e087fd12c623c434d94c70d5a1ac40f894ef2b7e327446c96cc9783320c63d9231190927ae20684170802538ca6147fd85261ff464695892a662bc454088d3182a267446294e31ce6573a4cec293191a5624644953315e22a045758d5b15ea2a8c4698c15187e0e0c22a8a11191e2eec5bf8b3b248e495c8e7899d17c61a7c06b9147075a32cc11d823322f923b62c488c91e911ff614987fd118a53eca7188d911a646e464e8c1f17da1be44f58e728ffb0a4c46994c311da311c5a58b8f1796328c64d96d5183a1e243e88383133a2fac06b87fd18660f846628aff15fa2c0450889d702a23c8c1de8e7b0476448474247fd852626745f5869f1936328c5e58b8f16961ff464a8c6920be4d1c9a68815103620645e093170dae4c648b185cd2afe12f49214bc18dc642ecb1b943115fa2f048b148ed8526234ca6194c7133a23b45f68c9d183e035c40b8d3b0706099c3fe83e1186923b614994c70df223b40c98ae3a6ee30646178be72afa11541f09070933b0a9435886dd24a123b614994c3076a1ff469d899c8ffb1ab43498691234204242b48565097a352236ec6b9009a4d1c9a685b085271ff457186dd16f20a4c6418b3716f62edc61e8c85189e236424a844f11da304c323807f1d22106c5f048ed990a236462783fb082230a45fd8f7b143623b436d4b7987b6323464795892b4e4ba47b48aed23721ac420994e326ee45c461542938dba2b8c14988c729f6538c46c91b907f627f2149c6dd15c61ff41498c4719463164aa68b79183a57f4699c29108362faa5bcc789188e0fec2088c33180a1f547bd825b143e2ae436d87b50aaa543a149c6dd15c61ff487b86f92b762bc4540829318b6307ca7e894f08362fb2149c6f92b762bdc4c38af1143a0f6c7c8869301d634cc6068c0b05260fc45bc50f787f6104cb6c86db0d5a39243494a218df2288462d8c352b8e301a510c6f9144236dc5788af7143a261c1498bd71ef62f4a510d03d0df22cac5d58b6f18462f6c5fa87890d3e29cc3ea825b2d6641ac50d8a21143a2bb45518aff235e566285ac9d716191b7657186dd19062cdc5bd8bb7187a31ec6428c4f089e236424a88d31826))) (q (q (ReplayFast.packedGroup 6 0xd24b0386909b7704046dd55d58b9e54e4b5293170dbe0edcb098fd5040e051c3478b61283f17fc2a95397ae1a575a691c6b1237242fc2639396837f06fc4688bc129f631646468c1d1696328c5e58b8f1936575460287890fa25b541f4828b102a4c445f580d70d3e07a46918c691d8354e4a0f82ed2c964a5c406824f0b9a3b0443d541f8d5a575c9139397098e50f2988d1b90202101c85f87412ca64a820dfc2872e1e23445e0896329f631646468c1d1696328c5e58b8f19362fac3c487d12daa035c1f5869f03d2348c63496eb1f7e292454f8acf15fe1014890965b1a9a1c9c392838109365bdc65981bf20a24c44b7e4d238a8e190482f8d231032206c37d941f150228446e28366ae272f341ea5711807a00fc1ea570f850e043420d88d112c653ec62c8c8d183a2d2c6518bcb171e326c7df87890fa25b546348bc12667151c34e864120be206440d941f15562a0452f8d270b1608cc02393332cc95c3607d81750d2a36c42bb570b8a3614540d082049d9f3b3c48d5709910e23e28b7d16f1ce5488654089d70cfe0e341c592209343126c48d8dc91fe6362442696971966021c57b8cdf1412261c0f3846313415c0e1c68970a92f544c4904ac185da5c0ca4b8857002605cc2218ac1251d545e0ba84dd0022545c21f923325c95c1e06f80f7018d5c162238ef8ae0721641759496abab5754651570199fe01da68ac83d2da23452a9cc5cf1df65934ac39539268d5bfe19f82c8a45f1f5c91756fd88ba337ab7dd11905e15be67468ca2adef125c1aa84f6adeb19045598898ade705b422247ad87020f743d690b4ade3133c49756ef8702275ab76c6fb2d0707943b1541f953e2b3c44c8355218a1c9c3928cb32d062aca862caff159e2a7c3b3892109d222620dfc3eb0fa22244449875506aa06fa7f7c1e91fde2732145d0c51b3906fe0f480d705161d8c4db8125025606fca0f56eb950226e45088ce4add30d5444956e7899e511a851d0a302ea33baa23c1732bd202543a494472db7173c81c50a390da0bac85196cd8b9e204a3a3c74725b617344358cc90dc242ecb68843b101d5a9685d96d0ad371334436933aacf70f1488c9335018d4b0e1e992c307b102ee1c0849b07ba42d47f983c31236372405d908aacef247448c848d107e3e2a85ac38109360f7485a567585ea0e9a8f4d1e9294119f62e6867d28f9599e1c0935a904b58bc4158e03224e40ac4125575aaea0192103c20703422092b1bcc5b186a0f741c0845f191e301c64b8aef2aeb2054b17549f812a05cc36d86e10be640ac85d871b0886069c69f949f0ba6006c178549f8b9e0bb40475087aaea30ca810c8991032190a7b3c389210d0cce4a3902106663d9cb60949ea043251c810892eac3b0b441668339050955fe268957eac33085c9c9545f8806517a7d4c4171f511eb63d68f10ac231fcc7e051998d6646623bdc4170ef60032b00cc5b169a2fb26ebc9570fe2196c6eb55cf91a256a2ae3c8bf1efb3df445c52f789864bdaadec4190d7219d2ad9cd9920615666261957f927e527aab4c67707515596008801500262b12aabcf33250554a64688c46aa370c5445e54f3a2aa1412a72c0d90df61a02a5dc0d90d01525640d823b1a4943663ea90d89d23117c748523ba37a48ea550c6a31541521e00b96daa72f1d14a72528381424a0a9c0c4d1272d4af60ea938084b3236412c52a38cca4a8a685c87f1a1511de23b92bca12721947478b311c2624ac3a69092a8d721944a0892b0e661cf449681d521272f343e68db50682204ca6b85f5277d2c663ea8b188247424c091436790360d9a672c3eb19c91d4e30c8752939b424c4e651fba12647ea8b8ce372c2144de46d91708ef725743bd4d3f82ea34fa3d6c0370f5941461f59136966b0f7459a4cf786d633da17fc7d505fd3cbe46c8f2e95f7414457d45298fa214a21b1c0a306c551a625b9600a8ab072ca794d49802a3522941c02125054e5e4389468a7030254a355319900e4e5a904c9592701175e84a85d699cf0bb467352078fb6481a110c39504411e463c893189d672364759476f802a4822296c76f0a593b5646e8ed484b31f5412c406d8d4201b29e0c8dd2781049634f8124a6e742549b944e38e86138a133c38304cd4f2646d93c8a6df0e049b7537187f24dc2254c9530951428e43690a2a8631cfcb0e410f86e2043a685c7a91a1508b63c8822ca77b0e0cab453b7aa364c5a7bdc8dd1ef5373e3578dcea6f7196c9bd43f191b60fc27dec27b1f794e1621096189d0b138474245958e5e165221bc953086d4dfe39c9486a6c302649de5229838648a2919c31d24654d5e1c186f923fa3c328c5c41523154d5605080a309f14d4e0f08762a633211412e87b0a5f3211495687b0a5d3210c6594eb3893a213449049a186c213d2149c8d1052525ce420878920be206c32087d111b2246c4b9805f16022c0c5b18b9f181a2f547918aa303d222643b487671d660d54886938480bf21043c4905f1032206c2a387d111b2246c4b98aff15fa2aac52f8d2712ee268402f52ddab66317c6258c0f05222f7290bd2171885444624a8f21222253fa943c9b92aad48c634993b70d31489e35686932cea1a4290bcc55092a52ea8e5d2f9193946865f68c1f0522316a8cdc8c1203619728b6cc09185245b45eb51819256) (ReplayFast.packedGroup 6 0x19861c08eec8b3730cc5eb894f181109d63e891d31aa244843c48641245e3b4c34e85471a4e0c042c58767064a1bec14492831fbd06fe2d785ad0bee198202fc05f0b3606fc13a805f0b3606fc46994e319ca01fc9238bf326fa308213ac8d12209017e2cd94e3037e0a4c38e805f0d5a234c9bb8f352dae468481e8aff1372284450e8ec925ba09d41ed8a931f7d09d69bb827515d2155434a80eb2dfa0f0c1f895a4a34331248b491a119094b7661e8c4f17c2304c2248b4c8ce719cc1d4503dab0a3e3cab789209e6b3f5c549c8d112c5017e0df88d1207a234435e81bf05261c742cd8a9317820a1ca71965b15fa2bb479a88d300bd4316a998c8c80bf1a74a7196d704ea1f7402f4a9392c60a1ca71810d0d62106c46988f117821f3c549903d9892323c64e94ef194525ce96e8c3884eb09d4628405f92e630dc6258c0d207a017a4b9d0c525ba12544b950c5908230e4610869d0a8e19043c493c9218a417c5818a5f1032206c55193710b1544c6224869d14922a7c89884f11dc63f0c5594a93952630dc6288c551896303481e8aa18d3a017a549d3771526560cad38c891856318460a8aff16062c141ee869d0a8e19045088a5f1546261c3b3858b1dc6555a549d3771542310cac7963117862e1c5a18c2f18ca30647c7878907ba151c7978aff15fa2c145498a1d130e3fec89892ad19652a869bb884126663e3c57f8afd16022c0c5828a11143a297c7648a2d1e462a8c4c391d31542303c34e85470c823b8c2c5830126e34a0c3b34aa1892a21042249111085a2a8473c936f176235741ee81e701723adc6ab4aa190822d9c5918aa118494cce4208b2716d62e9c61c8c0b15431e24999459b837e23444b195391542234cafe859b2b8634ca2cdc6ad0202101c9b886950b3623c2550d70d0d6254e40df82930e3a234c550570daa72014c0df82930e3a234c9b88aa0aa7323444b181bf05261d143a084052e3235249a8826f07aa040402883d106820cec1a494d710260b1c18d86d51a294dc69b88101080e521ca5e5217987a4b1c63d4ce5986e4b1c6284aa1954231246428c1f07065b3a550d21729da01fc61e8c3718722fcc5508bd884eb569c5f18c15052230fa0dfc1bf11a209d43569350962b2c0c5518c7d1922325437c953884eb23440df827529b62f046728c95162a1c74b868c96a92f39249bac6e126ea1b6a58ad4e311a62c52672c1bf11a24d442bc8bc104ea258c1438fd711a607c41bf871d19ca00e4a4b8ca3186a27f61c089fca92f536ca71970d292e31645a58bcb17d64d9657f869f2dd50dfe34992491e7a5c6a13ac1bf11a2258c38b88d317824d44b8c931104ea1c7464b94db2a26325437c88f515e22bac5408d5b26ca236448c42758d221a4c91385690212594c00982e704ea10f41bf834aae3310147df5351a6a2321ab8ac7410e8a1a2c5e48d86a6bf544ca4b8aff1d924d7a672d4e3192e0a1ca4b8aff150226e45088ec911a6544c7b197150af25c643dc8ae9006e315463f8bc3168630646728be6ae332cec5bf8bbb18f631445f18c1519cb1a7c6725715990e4da43d7437f862a0dfaaa2c7410e8a55129a2c4c726892c5664b8b15185a314cb87c3dd07c62fba58acc2d18a6126c34886930aaa03acb878e7f162a0f1ab87d513143e2ae49afd35f190d39fe1ee8e7eadfb30246118c29024a2f5aa4bd5e7292d54e67698c629d831a443498533195f392437041bf91a606fa15fc4c7099235220dfc2bf037e23cc5e08421195e1ab4b87971f2bae3b045aa95390e3a1d043a2970d00262054b8e5539ae1e1a4c924971b01fe3ca49cb96a50dae4c6436d5397ac96492c820c319049d3b063568ec12d4a5c9434992490dae1b6c08493191e5132be15f81bf11e62f04b7e9539195e575c47493970e821d14009971d102a5a9482096532ac14e5ea9f964b272e093c85d96d8aa7f5a9436d86d702e6173498c809aa72f0bb4a9f9297101a0f442e6834910f532be0df96fd2a720afc4798bc10df21084a1e81751b6207c447485772e32538c5aa93970e3a472cb2d845f195d4e5e0ba8db12db21a64a3d9396adfb0afc0df88f317825c7cb8a96fd102a5a9482097212e4b1d043a295dd2e470c6c12757218d223a5c36b504188422d5482096d8ae3f54e40df50418e3a5c3215fc1bf11e6258c82086ad1fae3efc20295392e1e3dac176971b0e821d1400982692b0208a4b8e883d0bf617fc15f571da9ae581ab8dc6932492527c085570fa87a05d46d8971b0e8a5c3c008571b82ea36c43498d09293e4e5e81596a524963ca28e5d4e31df2596a820c1bf11e62f0437c939700a254e4b8d90410d3623a4472971d2e3e2054b5296d90e3a5c348e5571f85da005cb259297101a588c2e6887b067a0b3ab8ed16304d6131ca0d5041802e5bf4b52971d2db21d043a2857720815c76176840522c609acb2995810e82449ab8dd5d72e2a50f40ba8db111d22394b8c961d15ca4f849855719820e131c2648bc907a954e647985cf2a725a9498b86df2c2605b41758813069210f4b8bc31d09155c56aeb943d02ea36c42bb86910d2a1d14794970f85d6535c98595d5863a34529cbc1bf11e62f04358841b2baa4e5c6dd96fd102a5a94b6c871d2e1a323c0328c6aae1b538c78e8aeb1ab6596ab7ec2ed252e20342e68e9710f6)) (q (ReplayFast.packedGroup 6 0x230202fc0bb05261c7446881f111a60dfca7189a10d62017cafe807f248e53f461b8c210f12198202fc0bb05261c7446988d106fe26840f887450e82017c20d8f7f26ee538c35e8add19ca323256ec9a129c62b7450d8afd206e56748b48c5b186a348c1b68ffb04a2438256ecaed145a5284add88150dc656a4b5a8f5f270a598456e82d3254e2032672cca32a9a311c62c8c33206e1e2422483dd1ece2bfc57e8b050cd228445168987225e3d6c7998ae1a9fe289c216437f91a2234c0f880bb05261d143a08d332bfa3da48be8ae119ca485c46c837e9ed304042038f689a67234446981f101760a4c3a287410e3a1014912826f07a234cc1ea81012da64fbc91e4d33891a48947bd917d2da6535c40a8d3311b247a2912c4db07ad48061b6826f059d3dee0808f69ae2642fa748cc3d189e30a47bd8bfa9d1b311c62c8c051ef630ca691d4e3189245a46478c5b190a2d3c5c98bcf18d648046514cd7991a1e246914ae198a22ff45f1958907de3da24d0d4e322fa5b4c748903f15fa2bb4412c6f92b750dfe03f852517b102ee02f80bb11a207c4469931129c6209438e87410e8a26841bf8c9526ca31f21bfc7450e821c74944837e93434dc4651437f884221fca6489a106fe1be4746922518462fd4570838104720f7c3c487d52cee054457e49a198b249d466b4825a622538c46888d303e22684356805f104a325464b8c531ec61984616531191a2234c0f8805f13421ab405d9311265232549f795112a654fbe5788a8118fa2f944a78c52a6534ca4aa28824a7933664a995365abca2bf457685448cdf19bc22152898b9e584c42c9288a44b50f4008848d05d62474b82930aa0a34d1c34996af1d0d335e6468b4b183a31646028bcb186652b41c0825b0a923c4450d8aa91bea36748968eeb21ad268605d842100be23440f888d3244a538c08289a118fa325c66b86b120a12686210810529c6268438e87410e8a4d949b8d63715ad4d96210810506fe4dc4a6452258176017c988936518a6234c4688fcd244a07c29b2c8d311a226843a0874526525514b098013002223a4b885329898e58aa972c8c1116e0cf41bc505198a6414460b522598fa41462928be49fb30e0458d45258df214927e6cbeb1fb230746028c690b372334036437f989e30a45fd9329182506ce11c81b2820b31a42a394ac8177017c05d88d3020a32142cd88d11fde328c61a837f13fa1d043a28fcc8b370414642805f0176234c4688fef25ca54e4651410580be02ec35688d30af20a1c08288d103e23fbca71837f0e3a1d043a28fcd1d22166c5a58beb18b22f2c5c793652bc93f3635688d3083601349f7836d040e43847e6814d067e03eca4e80e686ff234435688d306fe492434886930836527c2b280fb1e523dac1b6826921c1166e7b18c531242198460b410580be1fcc05d86ad11a615e414388d103e23fbca7192e51d22209438e87410e8a04142cd8dc72c5658bc24693c8820b2fac62c8c33020a126c1c082ed2d6a414470184472449209641292490d26527c79452e591a21ab4469841b009a4b944129249293e4fba972c04d0e821d149f7962b06da2f348704fef8d5a10149be9497268a3ee69248eb382123ca23b3cf6b02163ee22cdc9211b122bf4581876715da2a8c2cd49218df230242928bd6820b538c43f8c8d16962fac60e8c5918662f2c5c7869f0702126cb759051153e2bfc223845b08ba041438e8eb31242212c7f741058d263b042988105287a545c1a0930a8177234c02f88d10176328c6428c8f18d6019440a8c97134258bc972874515ad54e64fe8c348177234c05d5533ab8223e2a04d50f0dc1348e3e98d268b371be478e87610ec6205431981e92812400205dcd2329c6017c468859b01761ac466b81f0a9df2bb489b4cd79ec632546168c530cc30e0422f849b07ba44dc5768df5149e55a447c40bba9c63a4405d8c5118562f8c60a8661191902eea718e91207a017c143887f2b82538c64a80bb0b1b163457e459b8fe623440f889a10e3a1d043a294c919ae106c74893710b3553266288c8d2b123a3266bccd726e2313c61483a5093658bc9e4c81523d14dc637c8e8d189655d46e34e8d9cda2bac6ad8d89123a455c246962a99af31646198c6924861e243e985472c560bac1b6962f179a380c16492250456111c51849a1904a4f222cdd03d00a22fac60e8c5918660fac2cd8d88817702ec5958b6f1756308c6258c0d1fe61f4c7a096cb19ae208c540891d1ba658d48df40bb8f1202ec74687d31e825acc4118525173e2d8c58f89a118111496b718e6c81772f5458b8b9716b62f5c73685250175348ea4b80eb00be10149a288d111a64df49e48d2318fa40f49b85497a6fa10146c3869924620f4c13586e109922f340ba94c8a6fb10149a2937d2a894f2633e949f0135151637c8544a6fb10149a29714a6e3325437c8545250f4a1c5784e8d8df22dcc5d78b2f181e5bac8d14d23880a36ec69149fd93fa307a3b3cafd15da1a7c5ea8e8d17d5166e5818aa315fa2bb457f8a810b36126c9b887670ec54dc650e8a110df22fac60e924307023fec1b68ed704a24cce11582caa3a71a443498ec10ad2525a81ec69d0d3e2f72657c6910d263a5c6574e91966e2dec5db8c4f190630a45f08c1309362a4e1c08e908ecf07a45ea8e6d17d5) (q (ReplayFast.packedGroup 6 0x2a3464d836715d201342aa81be951b1be44dd957c86cf2d2c6238bcb171e326c5f587890d3e035c1f08e7b25560d9c28246dd8d5a3da425e83d307a21a3c1378339009e06fc46f970a8367234c0f888d100160a4c3a2874100be138436e837f29c623fc9238e33248e57f4a7e807f242e2c9c5b58ba72b5230e40d98bf291ff256420b800d06ee1fcc35895c700a2446a1bfc95908023da41bf8767979250ea36ec1f111a2002c14987450e821c7402f89eb1a922f049a888ff0ece1b7434e8c611a76319247fc4bd1c460f44ab0833f068e5b3244ecc15183e475c60e476797821b7437c8767218a3c34a634767a9c62bac57a8d5b1546568c3b0966f19391b766468ca3188e326c63495511541164e06b83ac86ff0dbc25e970a850301cc038883c84d34f1456b92c71bf902ee1a388128017017c05d826911a20dfc00586ad05021c743a0874511a6164c4ac95bd0fe2013c44e876700260b9c25b836f087a4fd423786dd1fd522763a28741003205d400890d30cde1a3c7a3459398fa538c21094db192a1be42c98b548f733b2476a4593abe623d2140c00b0d5a23441bf82690176538c210805f23a61a4434995bd01fe15542b485651e7a3ca47b194db2bae12dc173843d088e11b4237824f2972094464a8b5511ee544c5788ec90f72321a005c37f11a209a405d842100be014c005871d0e821d142c9895911a60414546828111fe0064b0984b706de22741a595c711ca239ca34851b27ea11c421c82050b86039c0a486df0d1e526a44ed4e3107e0d0c44e843c91ff15dc47f8ad2951b10840828593002612dc1b782e7087a111c237824f20ae571c3e78f632a662bc45558f75296523fe4ac8175002219bc25b836f08e211141a195c711ca239c34a851b01f6081244ec447192e4f2448c4593a9c6325c58a95fe8017234413480bb00be5b6485d88d3049e002c00b8593097212dc141822908761b849188e9702161ac434845938016006c1bf842104d202ec46888d3020a017c2c989592db21b8c270964102da543c38d85770c5a187c30088b70f9e227464345c9967e2e0c5df8ce08017234405d96d921760dfc02f85c9097212dc04d82f10016143cb12856f2811002e0ba800b261517261bf82690176234c21088d1020a017c2c989592db242ecb2289a12c82143c0b6950f0e3615542b7801506de5b743e788e728d2111c2e4489d98fa325c59f8b83177e305c5ff81b318c517266438f6329c654cc6168af11d925b0c3da459391a20dfc9a8450f808200f434c437f91a202ec02f837f0d5a2274ade850f0e821d1494485930b923daa287c69324923b04724850f2c82005c25c810a913b0dfc35688d104d2017c44e87410e8a164c4698d49096e0bac99d96ad21d201d42e3824f102252e42ff96af1ed5227635686910d2615a42b2850f05da524c4698d49096e4e5c99d96590dbb093c82b450f8a620304a1e84b71a7d0dfe46882690176017c287837f0e821d14944859311a60f5c2e4c013096e58aa1ebcf6b0d620f5a2c9c7450e8250f425b801087af2a345628adf15b62a5c7ec8aa486ff5b6485d83d706fe006c1768ac10cfa093c2bb82292a1e0a0c005866e86ff0dfc2e3882928122274020450f91a202ec02f859311a217221bfc37f2db109a6469805f11a2105c05d86dd0e821d142878add0d5a1fdc33a87171a9212dc1b588ff195a0b9c1349650995b1d9c0ba9119088a0934b7f48ff809a462c1678ae5044623fa56ec41726a200341bb87f30d62014416782d1179a2f2419f826911ff4f8421e450f8dba1d143a0871d00be234420b80bb15ba1ab43fb8fbf0cea2f046a484b706d60bac99d843d2d5a111441f90e9088e143c2e38fd5059243dcaec822b1c92205434a8555195a1be447f8af1155633946479395185533966918dc3193932b66468ca3193645146d34add8dba1d143a0805f11a2105c05d8593001a0ddc3f992890d62014416782d1179a50f4b1145938e8a1d0438e8bc11a92339425b933b0b26581a36ec05f11a2105c05d86dd2db22b7465646dd80be234420b80bb0d5a1fdc92486750d261b747249641097212dc6a44add80be234420b80bb2db22b742e4c05f0b9254fc17692971d9620342e684b710f53d1e063847101d1369e60e8c33070230746198beb1a670f8476b4ce59782352425b82eb287a575c2e78cdb1026164e40a883f0b26323c6158c8d2b124e522c9cce50df2348c64e87890b25348e9ca908699cb326c634878920bd32b69a88add92b20ddc3f996de9343025c04a8173011e40e417885f32be117269a380bb00be5b64b52964d2bae0f5ea1e8175097212dc6d8809a86ff1c6c0b686e12462173c01e40bb91a6017c25a88d10802386c0848e2307a242fc05d87410d1e0f5c874956106720cfc99d843d088a4fd436a8fb10a6a146c2a5895926a102ee05d805f096a234420090bf1c3604242e48fcd07a20dfc7b196411f6209449a88c9712b253b428d851706de111c9fa8bc92a6616fc3268af115563b244d08c611c6a500a4d0c9a10d1a18c441f8e330f61268647886910f9e32b22e4c6ad244e4924717801286ff5ab403a85c7224e180494b8f468177017c2008e1b021212d471183d126fa4d145888bc91b4e17242b786e10dae05b4468871b0bf217f4300863116c21c5c4ac83770fe6) (ReplayFast.packedGroup 6 0x234c6a495f7049e01d485d8e9a9e8f026c76587ed04d2234404d88d31a92004cafb972300593b2e16e88d10136387668c84b91a93234ca4f426985ba026c13484b9096e3524a8542698136352416e89a104d205cc0ba8bcd06d3514c3e642698136234c16e82691a92268446886e10db617cc85d902b0ba649c429985f906d1352646882dd1a9205d421d850f262e5a9466d4d4991a20b7437086db0be6173cb52871b29ae069c69f850e84d3234416e809b1a32234c1344d1985262f3468c87c493430d2443c45f9868a1f3216ec09b05ba1f946c685f91a922564468964501361f9470e8f451d9642ec4d08293002a159c1b7885f2b8d17e604d87e50bf2352672a9643002517e6468964501361f9470e8f451d96352429990390dc2217c0b687c50e360ce430085f911753d1601f80410f913b2e36b86db02e60a4c29980409c3b591454688531c062e040b68d849a93234485d809b0fca1f243e1885f21d20bc40b988d32056110216ec09b05ba2344b228d49012e15d434886990d62042c20083d111ca09e49a396210f85352604d82dd11a2234c6a48e1d2c8205cca8595f705ce09dc21e844708de093c69e8d1d0aaa325415fd53315e2297c63e82bf1921387604d88d12c8a38746a4d64501363524b5286d7262e200c7c5850e8b4f15ac2d34ec1813657bc9a38cb98ae232e2652cc95194a23d2728c41704e20dac1644ca59eea45c216ec09b05ba2344b2296a5268e394404b8575202a1a4434c8ca50d62042c4728e9c9ca3026c4689645268e0b74b528d49194a234ca4f902b269e542a652d0bb2bde514c29a85f30e36577c6524d49ac8a0dfc0168ae3802a004c28742dd9a121b5c36d82dd0aea2b8c314950f1d3e143a16ecd090db6234c468816d02e63524a8582dd087a587cafb8e1da8a61a4447287169a931b6c0b681730dae342498b85c70a1e4f94670d61f2bed32be8a18c6295c7026404b96250dad2b766358c1f180e01b45f64a8dac8a0dfc01680150026010425047178f921f0c1a388788ac71fb47ee45019f1621a400944a1a89a562a1b4c87924dd0b863e28277044e57ec9f142bf9ad2318a149c7c921d21f0a145c6290c4a1f0a101c7c50c5a1f2204dc09b0b2a002a082d4a50a01026e005809b0e5e0a4a04dc8d311a2002c39786a920661a4c15f810512b6026c92492091c3a3ca425b836881371cbc34982bf2e423a5c382953527ea0b8421e84b5096e32bc04d82010c3e1e12082c00b0e5e1aa4349810504061fc4571420380161aa4397810524921a4c15f8f290406538c46981f111a212842469491250a0cec2b191d305161fdc20d91728ac727acb1c954116fa01c4b8b8d4889431b7439794e3151a3d8c64a8c970cc2267215fc17303a25902101c8d311a2489c7f781092ca657741238ce108790416005872f2066155435486930842234c46897211d2e1b8c38287092a6a1b841708173040632bc15f8e8f0ac62b7408242bf8dc205cc2508e511519080e005872f20663a5c37081730d525c84a9a82e10e121b8c34988d311a246e410182bf12ae158c3c28653154a2b7464a42bf80161cbc8198e970dc205cc35497212a6a0b84371869311a21c5c15f8d19079e53345ae82292b023d8ca6d822b1c6a3d1464a471791a21cbc8198e970dc205cc35497212a6a0b8437188d303e210f4546844729b6325447d8af115561c5c71a8c97133a500c8788bf68e2f1014552856f22c50da69fa96412c8a3b0421e817302da1c5c41a83689d8327acb564aa59c662a9256ece3515ba318a552cf2915493a3e4ab87f320e139ee41f905c9c6710149a24d49a63219ba546c9eb2c8259140b693e5151a5c5cb0f964b2bad27ae03a8705224d158ea408e03101d1286a6d94e3192a12847aa8c8e8943538c4f584a086d32b9403b8fd106d2575c2b18d489b0f2a5c5f54ac5a50a2b1426e496f8fb23aa22c6cc8d194631646198c1d180a5b54b87838104b63b3a250c58d12dd0a2e64b94db2a260a2c48d8afd16022bb479188f7133a117c2508c188517323464d8c59183a0a2c6024d3b870242122b1c64f0ac65894aa44d238f1235bc7a54ce58e6a0dfa670c247195b5bccb0f4b1585a60d2a3bdc9570fe61dec838805095bf24746cc88f695bb151ca5b961a95b70de4185831508792b4e18d824c958b0cec45f42dd9a120b9c16e964701212a962028d87179a0f4a550ca0d176102ae1c080aa952f2f8c0c98be6951b173c98b95352466551a4f5d5eb032657b24ced57318a125bea89891a90ef06d427946dd986a421c61545d787020f74b84437f836605ccb2295e9011d06ce04a80972db5002e00587430526483446888d3036609a449f91812a8624ba1b3c4bb125d06ce3a188d10bae0d9c4708e8f125e13342658d19036626721b3c0971a1a133ca23887684d3025ca4f41b38c525022005c05f00160a4c38e87410e8a234446981b30d5a0d9c4ac95bd0fe20dfc00694e304d257f4a7e807f06de485cad48bd90d3e310442c896e86cf1ab446981f111a21c744f58d490dba538ca6187f706d60d9c64790c51b32560a1b3d4e329862f0454b95a306ce2bf45768a8d0fa2326a54bcf6f189232746518c3508aa1be44dd8af1155628446e180ab0456462c5f64367a9c6530c7b78bc12b46421c57f8afd15562a045088ec915da))))))) (q (q (q (q (q (ReplayFast.packedGroup 6 0x219cad043b784e610148028f9686b321a440941778dc21b5c0ce8176820b04640828749099e590a134c85b27c5041608c8743020a046404d832706b209a41db801311be38421dbc10506b2026c08c8327076e0054a158db4876f046404d886f012632e47a7934686b3026c08c8327002e05d468480110dc221bc2e685bf1e9e3b02193c4cd273509a613480130136046443785750f8509a608c809b1e8a09a468c939b002909a643785710f85041608c809b28d625043998ffd1c2213340824207943a39fa08cc2690e8a026c13481190fca0b8410382e79caa004a103c207013604643f2895904d20b8414982e70d1223c4200856d11fe15cc68c88d31eea0edc1eb42e785c20b9c0098f4685cf217c1b78e411fd61db41ac411984d21d1408c42bf9df2246208cc11911a209a404d8fef057e169c00942bf813609a4103811911a21cbc15f8fef0fd61f3c17383a51b6a490c00a80112aca20fc37c876f003a190470a42e791a23fbc3f695f90c4e18bc80a95f504fa204c5c88d15096a100421c9614857f0b8468c82930ae61a24a1e8f6b1fde004a08cc8d101360b9c3f587ed040e09a4469811911be239c15f873119490afea8595f7208251a208cc09b05ce20d419387eb040e09a47898c950b1e57bc0ba87412a1604643378555088e0afa08cc5f90231163e00c8cb9002a514c2c74119ab9604622c7c4b72b9614d436a85c32be10b9e04d826905c23464a858d3f1cb60a4c10388d305ce006cafb8277088a10f436886d527ea20d48208417059e163c2a7872f0cc6180a173c09b04d20b8468c950b1a7e04647d8420784d2026c10387e511a20b84173801b1caa004c39a817303aa0f14af488d32056387474c42e7813609a410387e505c2234446982e710a6444c2cc949902da1eec39a8f8a9343316424d8c328f7734647a593e285cf026c1348207257a1f941708d1905ce3d1400883b79a7e0462173c7e505c200647d842e18c5618bc3e1420791a2081a112cc9d0fba31aa103cce504d21c7404d88d3040e08943e787ed0fd6239c170817303aa44e4af48d4885c3026c1348ce511a6081c11287eb0fda1f3c0f8871d002657dc1738fef208210f4b298ce0844b089404a817303aa57a443c82e0844b346400995f705ce3fbc6568224840f026c4698ce504d23d543e787ed1fa2081c7f789a102e63dec04785cf076e5a9440583270f762d824d0c011002a3f62103cfd11eaa09a441a8327257a026c3f587ed00a6234c67282692a16268434494530d1e05d406388e7040e19bc0d2814b01d126864d0809a9fa3026c7aa87ed0f9e234c67282691fa23f747f7c02d10d20bac40986d52baa19ba7eec73529ba00447eccdc723fe36d492190b9003a20fc3b792be9fa309a439a809b1eaa1fac3f687cf11a6339438e950b1fa21efc6a488e7098e0f426a4cc1719c332546a494db1982316c67095e49fa33d5404d8835064e268667282692b9617e408c9657088917e64d085f89f63514c1494f5599ca026c7aa8fb105263464a1e94529f633d54789809b11a609a40b98f8b83aa3dec7a285cf076e3dfe815843e9ef7074c0ea967a9eeb509c1494f5599ca026c38b8f55012a34fc68c811928a53d5604d8ce504d2542c0b981d52df611127a5c86905d6204c08c85cf00813d1e39a94dd00223d12789c72f04d1396e19e83390f893526b058aea9a7f0cfc1a187c499cb1d041344ce1a9b62bf4b048aed0a8e33046254caf8282013a16ecbe7180201b46324269813609a416e8b818aea40ca546cf9112b61acc2d78fa9009d140655587a5073a275a16ec269013614043f28a8d05ba006c72a801302e64dd216ec09b0a0209a416e8a8d90a658e42ccc2e510562032112c223044a1f144d0843c8a032a3400d826911a2140404d88d329b64dd40b995f7045616643e787ed0fd6093c03a865f271e1b8c64a88f515e22aac657459980364dd40b9801304ee0b9cafb88d311a21c5c68c82e1067a10f45c0831912b63e441278417059e23c42cc80509703006c70e85d30dae1b84384817319c12a36134850101360b7616e89eba8a640ca280c269013627ac54687eb11a21404b1c88df11ca4f4c0e380132bee0c6c016450186fe1402546c9eb05da09a4468809b2c7201c45468d1902e6110c675831904521f048194a8d86fe2a3418d95f693d7026c6a487eb04d223444f596390cbe339469f8b810f7640ca69fcd091cb60044919802c97032e042e78b7c99cb58e403888d311a202540d98ce5011e34fc0e380e911be1adc3c24d4984d2234404d89eb2c72234c0388d49012a06cc672808f1a7e074407486b11ba9352668c96451e8a173c00a886916f90b760ba8d491a1109a604d82690fca363416e4e1d80e640a216ec26911a20b7404d87e51c393b0685d871b05e206a498545a78b9a3d1a134c8d11d8209a404d88d31e26169c3f687eb194b570465245a7a68e4d3404d8203051609b436b86e30b4e3296a6d8ca49e8f219c68f4ecb8c52189474f4ec184d2026416e809b1d9612d47608629051618949374ec184d2234478986e102ea3b02789ce9b01353b2e04d82dd04d223444698099012e137474d8ec102ea342485d902b24e13a6e80a85cd2d4a1b5a6a4d2cf1e2509a616e82691a9212e425b80129a93234404d8ecb0fda09a47a3801b0136) (ReplayFast.packedGroup 6 0x173480a948b07ad0efe14b809b0e8610ac91d843b24620ccc14b809b0e8610ac21d885b0b8604142df829701361d0c215843b10b60ccc8768c2d247624bc2e181051882314c271848f0712053c81c8d590d2203ac07f869b11d6528c3e48a1b04a20f241df88c507ca2fac5ee8f4917cd1ece943923c8cf31fb41db45bf8dc656a436d814f09c7314ca6d8c2d28c6325221dc93509a6025c04d8cb919c110ae14b8105013604dc215843b1286249c2df8db488770a5c04d81370e86384427d442b852e026c09b874322e624d2199c8d1052f1d0c2158c93026e10ec199963d052e35640e88fb310aa4d3464c81cb0db6138c2e3871b034e06a40848fc51a26322c6228c3107122c9434880ff0d762fa42e7947b15b2320464f86f9268e3dac6538789102e5644981935b183619e422a854d87c25c22199c86b1fb10a5e640842b193e1be421d8333026e58f408487431926134c5928e292a6e2bc45408aab18363ecc42a8c99052e15346458bc717161ecc7f58dc3118a33f2199c1372c7a15346498c810856327c37c843b188a1d0c6188d130f660ccc42a8f3118ae2c9476d8db70aee2bdc923898726c62fa23d9c54d0aaa32042158c9f0df21d0c789883f0f65241e06b97088f6732646458ca71fb915366498c810856327c37c843b188a04dc3a186bd1f8a219484985750ada1234b608db5241e319c62b8967035a0744618869d1b6e113c798869307122bc457590bb0d762a0450e8a2b2bb60434217842d02fe0b4c40688ad063e1f14753868704a202cc7fd81612152036a215c43b188a32043a18c93201a32642a692db10d617349928db119962354246963b09c6053c4838c1b18ae15542b4880f08920e0c63382d3085635a22a6cc930876320409b87432c7a153490784d31f6620fc0848d590aaa322c78a8c57201a3114653878916f2491c5f488d502620f4c60d825107b6112406b83831a561eca5bcc4d31df11536b1e8c45186215346ac80ff03a22fa47cf88d518ae3b7460d454d9862311492a8c57091e15545bc8d13191658f48068c99194e1e24664883f0f5e2aec5318d6918ce491c2a64cc9ac7a42c47d94b79a05658f23a3d2d9026110ee5bc813719263d1443585cd1b624b6c3a38d1f02da05d421d8cdb15b12de609b87431992324a2dfc0970aea2de42df84e29fb336c46658fd902d6485a66dce0319b53be677c892ea48f03fc9274ef992063be2748ce9118f540ae7e2902b21254516627914518a9446e88d8c42a47707440e690391ab148c6a0692d91ab213649d1945295c7004457152279aca37d4b3a867ea37b46f4b35923a964b24d4592892ea3b321148ec5225844e09f2907cfc510ca134c6da50b1925640ae48190b099933324b1e84cf241e40aa90bccff0e353326435892b0b9a3324b44890705ca203a906d18b04460a127a9d2531ea5482e37b8992a3d3116c27851d984c22be28b9c86f09f5458e941858aa0a309b41014fc799321f7c6014fb1993234563ee8c66863f151c6334137826e026c3a18105012a21c49cd892b09a2130c46f831e826f1d0c09b84c3126a21b46494137a2c61d0c8ec84d118ae458c6408c9f0df21d0c8ec84cd188a36dc57b898715d628ac5788a1d089e0d2468a892b091a2f1c5c58b47012a30c41c4842f26c6053c5f486db026e4edc8b98e43054a322c689945b1806334c63386af009a41442d888b32d6904de37084cd188a0d141a48c57012a02649ba8fb11f8e356434882a528b604d409b86d518054766497893510c6259a2a6cbe9052215328b1c743192621b48b18fb2a3af2404a6b489f8032227a8e9c5551ad146065768a2d22e145ce84388ad29ad45c6227941ca2c724ac1a09472a28b35a4625511b987a35a461c489f8aca227a225d6ab1566337c22584f09f8f00643e685331f8d12263f684388343145428d93f508fa0c740d08488a18b09c49d64b15869a2c52847ca530ab91f2e3f787caa10f025404c8d191f8940e67d886e0a057133c49a48a38fce228a814c403009a4802813cb9f21f22e6a7fec36d29cd3fbe8f08c049fd7326464f88171932306c6228c9f191655dc9b34fdd902e1e2498088f49fb3025c2e68fc69a2b345449a4fd1a982306a7d8c6250a664dd27c5c415204d3dee64d8c1908aa310a2f3c1df053117862f385e10ec13dae3fd804f0b553d565b68c029e9f130c43689309e970f7c6184f47902e51927a2d6e72c793cc698b86d70db6171c0b38e032ac53c4e7d9892b098a259a77cd3170db615dc0e58d589d8346f495b908e9d370dcc12282d09d330dcc168831b1175395628b959b0a353776268945e994b4fd421f4b798e8602642ba8b79287e32920b8c17126e935267248698863f24d45bc8d1885570dc428982ab063d345649584c312cd2a460fa8f308ba711ac2e9937500e62a42672c1e709e51dbe612876f181d338649a81cd26ea1b8429987c29973025449a81cd26ea1b8400d853324dd2de64378b78995b216c68b476f8702117c3b74ca59f8e589476596bc91ff117c2eb488788be2cb41c083dd110d1eee5558dc28edf221c59647498fbe4c0a36ad4f909aa2f348ec45f9a6ee2bc457b8a11130e17e497746d187863774a2745f988be0e9a134c7e504d1170e4a18749233d169e04d82e11d35163e170828b0dc110e6434920a87af)) (q (ReplayFast.packedGroup 6 0x2fb434e8c850d3615e4b5c8c9d1ce2205c647911d0daa301a6accd5908be42326acc5792d7213845088aab1ab23a3c60383e9047238ec80c8d269ab328445408bed2c02035c3508dc49a572a0455587a90f121f4c04d8d2718f208e43328c071d1e2fb467ec0d70d421a0a14ac2951ddd336e11c87df102e42b2664c7eb191e08e46e14cb994222a041f580ab169a035c61a8383075e312408c8c79236e321465c8239180d32e63598e3326fe3ee43494ac98aae156465a46eb8dd65a0a17ecd2511262b2417e828928652e369ac8c770dca320a585d03d18be1a845f045aba19e0f541e9873b0e6e2f322c8cdf5149e07041d7838712d211744c9450f88be39121a8c4f109e60d44b2f40bb9d5602ea186c2cf059a0dc412642ab809a105465c80f706ee520c8c58bc903ea143c038831b061a0c64155851d2b2a07440a180e7279a16ac3e085911d3116ae2d588a92095143e02680f706ee1054a41918b04da093207bc6af01ed043e20a804d241a0b3a07bc0f7082a01340a48f8b01be07d42878b0b021e1a5c2b285309617143c07b8d9a8a1f2354026850f20ca1fd43f787f70e96532a2cec19318e5143e07b8f8b03ea013420a814901be043cb3980f70d29043e1209133002503de46a8b0b0b3a03fc07d80f70a1e1fdc00186af199205e40808415009a2e3466d836b068a0b1c087824100ee00f42a585c52c91336e79484df0ad211b422182e505da01dc01e854b20492e36261927f1e51167658586af0a1e1fdc07b80ff01f61fd420a804d106a16745c6803c8b3b1abc664810101ee143c3fb8003009a006c2b2859d0b52152c23e8077048a043ca9682849993105407185d583f6403a2cec59d0a6a17bc30e85d4961703fc07d86af082a01345858cdb0aca16a4a3f86af082a332480781fb15c5332620a80e3025a332266dc03d048244cc79485690b5218849244b0b81fe03ec07b850f0fee1fd43578415009a336c09681fb16163ca4571854b007a09048994ce1821e01da66dc50f0fee03dc07f87f50d5e1054026900f01c633242a580c1171b09048998f29161749fca654003826a000a287c0ff0d5e2e34585850f0ad23ca2287c6af16160dac8c5824101f61594347850e971b03dc3578415009a038c0968ccb01822e342b285ac9997006c1208dd1002615a48694b8d8182152c23e807706e22e3207bc6af082a01343f78cb901ee3ca42b585af0c46383a07bc7ef082a01349d986af01ee07440fa808f201e159c07185af0b5a17dc664c47d29d601da65cc27106d60b3a656d35911f12e365bc82cf0a260f3c1424b79813202541b582cf179a144a585c415009a403c2d785ad03f617dc571c47d28f201da56cc39503e123ae1bc8337067610f2419c66518f11dce5418d6514c22a742c592830ed11cce11c8f59168a034406c921e86d303ec1b446d5992e12249bf8b810b4f1a4c07f8ae28b2b148c47886bd0136046462488d103e20edc6518c3508aa16544ad895718b645a464e83dd1d82330c40b826715e22bac57b946301a203645088a2b130e2ec451396608b2b148c478809b0232312446881f1076e30d42ca800d193a328c22a8c850df23c345788a1101562fb452f85a70daa03fc7948489192d1b56715869523a631aa2d3c8d10b4e325a2cacca308aa321437c8f0d15e228440558bed15ee261c62d89630bae39e475780c903b236340a380ff15ad148e20d8417080a10442ca81192342101420b85950232316c2088c1f186a0e0420d8bed189211245a68523118a28546ba809b01ae1cbc6d58c6b0d425ae434145958822307c2028c3508362fb406b841718b631e44688ca308be1bbc2eb4523983e30d41c08c5b17da04646248449169a2834668936f01d637548d04325841e0c9417e826525520d7a271d0371b3256ea1f2c45f06ba4a5427843bf88be126c7368b0d15ee284450e8987074e49f4788421589c20e54add4137992e04d609b8595026e1ccc649813510d617344198523125504d609a81370e660efc6494135992623ac09b893b193e2b64622894918ae324c618848f071204d4b1e82151a261dcc27180eb01fe286c74482a587ca2fa210ac135026e24ec56c894919261ccc7e291f924322c2c6ea4135826e24ec56c8c4518620e244a48c57091e327c4a28c9919261ccc04a886d126a138c50d8a47011a300c10a82a51a261dcc0758e8907b60f9436a8be9009a04d49284215826e24ec56c8c451292315c64f89451932324c1c4848f10da138c523808d18061ccc49a8321089e2e2c5a3908729ae1f3c3f7831f102a518c47b814f15e22bac36d8aab150228ac37187a70f3e10b410a88c90f160be434289ff016625e256ccc9321463d12493c82b171a22e21dfcf37026e1ccc6f383bf15c607440e68dd51ab21b843538e968a4704dc39985229067173443581370e66347cb1c86e12a7a20ca475c1370e66249c475877302122b8a493c86d2d1923ae7e284d1241d1dce09b87331baa35643538773262e15da3a1c1af0302416a2e1c6331e9916fe5ec80ab1815138e09b8733230110ee265892e8857207493043d786ba095c82d84f6877f54bc6f3433390e224aa14bc1f522f504de14b874301360efc432892b12863f146568333020a04dc1eb91f924321b6c349842b11d61f12215d0bb2d4a3aac40643d7a41e) (ReplayFast.packedGroup 6 0x459e4a49166a4330c2c1bd521787f242fa907c2511d9d48363908ff3066a47ea905c9450e7224c26c9cd9307e1010635a804d008147fe332935a9997159466551f99d56204a8e3ca0b15d53af602690cf02023af40e49340a35b075492351a18e9a1d2c00e518b806a00dc0348b66866b246419a891ca3031f943f681549b7f10546df517b93f225b40ae832ca2e719043748e14a2d3007439e9314a2af1034899c95b11e1434e578929ea17330bc3e88c2aa0032ffc2028c2c9fdb31945f38fd718013e964968ca09eeb2d340558c229e53134c00e4efb989a2db45fc4ec5813213726fec54717b9371e9318c9c9b5f338c3404d83a6d21ec269bcbc91da5178e02685e29a5f1b948718bc999c63dc25dac94325ee4c9458cd1c700212a2e40b8fca94e307a4351876894871c846d747b79ba6212c30a87b68f73232c1c2838712e23fb44d1884d0f611d9e6c8807e89f7280c0f180ac89430c2c16543a58b8e20b438584a91df509a637286651ad9010632d87f50b5d00c61bb87f51f490076008963c802b096c48d8ecf15fe232c3dc401387064ff2008d13311ca44cc35483a50d5a55940098015002200c400e91351eea026c5da86650dca23447a4924280772a048db4031806255943f88013002a0044020803b151500c63b39157226a00540098011148600c42a384a10f9e1f943f98dfd013642e446e8789176a19941348a710dde39a47ac867f2dc220841098a7d071a13ec6948a0b1af24f0438e85590aae41e43624a71802a004c008921a84d3004c00a801109421f9404d8bb51bfa1d9c8ab87f3217209a490d8ad70cca371c1f1878911ba151c89a8015002600445388a4300621bbc4478e690cfe5b84425882114fa2a0c540838d1ab634a468289f115e236249e0932f0e56155c58c44a78cca3b1499b44a18a8e1d9c8ab913509422ed43328f751bfa23743c488d323fe0e0446892430dde4842250c013002a00440208bc90f92026a134c76722ae44d400980150022010401d84a1026a09a45da8dfd11ba129c46991ff0702234492186650dde2a2cb70956495171ab486944a7894209a46fe8015002600443c487f12aca1d9c8ab88dd026a2ed489a88d12486199437785472422129c46991fe89432f2400a8013002200ec29884a103e114c63f98d82894314c4ab28013002a00442508119176a199485c839500763ca4036900108321ac4a5e45318942046400980150022010401d915f0e9e1ab429844a18ece455c56b80150022004c54584a521720f7c46d804111a2490c11c8d2f141a3344835825b094237f23b3c015002600443b384012e211d9e0098015002245cc3b384051e522f2469b91ff22d2400406b8dc707d6010401d917b013646048af86ad0e9e1a428c0cbb50cca42e47948bc91a6e47fc89a8b452ac945ee0098015002201045e487e50f9112863f284a0a2bf1acc8af51739e522f2469b91ff1b8e45a480083eb226a00540098011026a09a449f93bb176a2a2c7d58924a2d300540098011080e5c42287c49b07ba0e04287515f8fe246b289ac69b2267004ca6950d58cb616a27bac0131ee942c603882e523bd2d465a889189e33320c5c68f189bc31a9c6f050ad83521c62665c6af009a103c07f80fb19960102854c6f91945428e76d90e718ed3eceae38fb3062d421e07f80fb05ce00f282dcc4b181e1d445ee8973026a24dc62e8c692caa46dc7128e6c9efb390472d885f1ef940e634781d3052540ae35690258ada1fac80cc69105c20a4c0e9869499bb0fa41ae823911b6126c6c483811da22bfc6de8253155628444eb845b08ba086c1d5878b19b925ce6358c0f18961d445ee89730232317433286e50e424d2a806c447253d3fee6368c77171a23b27c4cf8920c53fae9e787c89c5738ac8c280ff28693f764ad86b31f5118465d98135179d02d65768d650cca4a7c47a867f060e063c2f4899312f626b405a80db073648ac52740b5816a4902002c00501664a8c16b86110b6d3f6647a8cb122393ee685695249f67197403a83789f3f328c3908c769ed72a3c5788aff0d8a1b240918db49c17382c99b4f459ab64cda78ccbeb18b230cc6518c7703d21a7c3908f19266d3c4e65d8b0b0cfd3be6221843d039a4a12777d169270a55ba76dc54718d13b0632c92e49d47309c24d8c4c9d331bbc62c4e89a70a41aa720ce5b1c8123ee22788fa9d071cec7414e79978a04aa695c3811a55391665196d51231379e133959724e5371688c9335087d36d647a88f90bbe06149f44d9b9b12126c1038afe9ab330a43908c269a57112489a8e7899b330a4604894b97ae308c86a8c20844b089465046d59032252a112c5792d722a0436a822519b232146ac8239046608ec60387f31a562f3c5c98b4f0cca43ac63c85950d622fb406b8b410df6482a6acca810af25ae436a8cd9190a35645088aab1a4e1f3c71d8c071a5623343328c79020a165462486b117da164c22a908c9ab32324695c67f0df2423266cc2250af25ae41ca8aab1ab234ac62d8c8f0ef61f946038f91047238ec8af8adc844b1b542bc96b915022aac5e78b93169e327411288d119463a8c40b879f0f4e23243c6878b047633643414d99902e423236ac5791556366446882250daa328a6ccc6a117da1a7464285792d7235646958c5b191e1f947c846d58d42))) (q (q (ReplayFast.packedGroup 6 0x46ce5f18c6f18f646cc60a544d84da34f279cd42310f2025c79c544798762f648db8c0aa847508caf0482598b22094627543d87062762a1dc4a5269933f65e9854719f95076a0e8c60a86b1c3c6be542b8a8e37f462e91b7181d507e247934ca83b30545fe806d17c550363328bf8886f01d40388715086d500e28581f526d238229e0c69d094d15f650f8ab913e2286c554878904b64f0411c948d0afa47829fecc0917e22f5c0368c24a7f34fac61353ef86ea466a253c6e5094d4fae62e8bf9182249845ef53d1989a125461d53cf97e61f8461c40c7818e023a8b6d377184645b46104cd999b230d22dfc5bf18414f365ed8bf500da312a9e4cc3f1cd230e2081cc490706307a01ec10300794f0eb678c84a76f0d1c19c88b8a7671ab43f5856d21da4e3631782bc814f250c05341a3a7a601cc0d1938ca74724bc262801ca72f08044ae851ca71f2bb451988f90d92111c0a784409a6718049198d329bf70e8c341473d9bf650c439e538584024df635a87869fd73fac3e145e78ec6179c3b0537595ce30c29b8c955121d1cf639e801c9edb4c949848f6d003948de91b86c8a6df0de445d40e181c2023a39fc73d0e7d4a463f1929086f7145c28e833b06f51cfe39f801ca6d3215c42c801c8bd32c841d583bd075e0e1c22e92028b230fa411c87d50f122aa46fa8d9d0f462c841d585e90a8223344638590a6cb071c0e283d8a6a3437c47a534f8fa2210cb5488909d8b025c7624a1987be286229fc96d0a7e337a50cc3811b3a2864680534d871245648355341901a18a4408502390ce408a99ac80d102617d42e84d3b9a763622994c92b125a3ddc0ea801ca63f117c98f529b898e4a6a991c35d0fbe0a7a98cc0970132136a98bc6e518f141e63c485410a92009c764866511b23e644208ae913ae5a2c48c821915fa28cc16b86c5017a183c83c52f984321f443c486ed0de20bf44cb920313ce1e8ca19839925f10bf63e8949510360bf297cc21928660e041cb92f904c54c56464866518da31cc63b858918b9476646e91d8a6033fec34e930117923b4c77195931686326c6978a8115e23e3447a93e9253d4c465408f709ff71c846398c5d0d3a3fea985cc6518d2064c63053019ff631ca977caab1502275c693839d0d0934be7b88c6492ff110c21e81cd09b925ce4b992ef12fe30646978c1092ff151c977897f189a34bc62a52ef97ce34dc5ef497f81ae07a44bf8686a5b72aa46b294f29c27384c96792d9899e133400e52cf9c2624bc9fc874d003929c63208a70a58f32ec33f52bf870245ba953c721272934ce21f9659033a01da684c3811a6503f698b8d09011d03e64ab95ff11a6026c48e89192cee123441f83d3267603e407e801d011e172c5be80731c3a4c8a722ce45191937167ea8dc4a50f4bec93451f985da110a8e6c6e921be3f2a866c78f2199415e26284c3003913fe27f9424894308fc2509580a05f536464f427784ee415c3e24fb78ae63aee3488737057b1a5481c8690855b5554156869b0d2a1a440e9872f0e6e1ce415e801d02163c7c4348c92857b05ec7db87ef0d360ab4348869503a63aec15e810701d62fa463a8c3118061a7c1f38c810e6e007446a8ca11932327c40b926915e2287464983f1005a311280cc01d04fa57e27dbc69b055a406275dc7e705890af634d82ad0d2a1a440bd82bd009e3aec2ff8fb69d7700640e9855111aa16a441a8621286e4732188c31b04910b161708292857b005c46a88350d360ab434a869103a650dc3e187cd0fde09c475d902e856f21948fc8eac855b15b40bdcbe90d42319a09cc5f5277e4a1a07dc7212b6500fe46a80f7081203ec06f803f055a023c469826d048208a4188880705da20143e296d12aba15d49fd81390d361aac0bd866518e63fec62e413981fe07d4349814b03aa0b1409c42ad8ae600fa0bdd2d9193d00fe07d80df01ee507c0bd88670f9a09b47d3803e82f72354204817b0f861f343f6827105660adc953801d2b2a07d4262851d0d56257a0bdc0fb01ee507c401880501be0ec429a808f04da08a207dc409076603ec0fa817b055a0aee4338869003905ee07d81f50402102446a828115c617d49e885752b22102400e92cf10d20dac138848906b20bac28a895f026a05eca298369018d03ee20488d505022b8c2fa83b327a203dca0f80fb057a0aa415d87c902861a340a640fb8812564428992bf258e4b3c433881327d603ec06342ad8f860ab43e652d9993249447a48c66a59f4af41ac801ca58f0734b8352bfab22023ca298534a57b4f0c1a092a98972007238bd4530f86588438b41398a2604e416352a784e20acc548801ca52b01dc38a83712c7d48d691a92950a2a0dac15487c5040621e294ac1c72a46346291ac51d0a2e0aa491a87c49ecb1a64349856d0d75024e0ea8f6481231fa41bb82c8811f023c049809100394a1e40187c2a4ff214c41488bb24fb17bc40552759b1a0072939c8290cb222da938d3f509721462937c2730fd2265275acc0717da307c56e83ed1d69498606b86a104720f7c1c08ed71abe3b9a92ac419232d434635881010d2a434434952518dde31d2927c85f10ba0072924cebb0d31490e6d885cd0e821b5c0ce8867202a2d74a3e8ccd2da1412e2b5904aa4771fa413e5231993e0afc650521f8fbe2fe290dc7df1809) (ReplayFast.packedGroup 6 0x383c3e4883f241d17e664c8c9d11b2236c6448c2f0bf2174e20386b1219e32ac3bc8e230ba51de63588cab0aea433c0ea8f688e2f50e425f87c9058a0f3ca1045f99932234c64c8c9d0a9e306446d8c2f11b23224462867905b9174ea29868f09b1163e0ea8d188a9f163c2a78c9c8b1f32642c789808b471ba422f8e6d1c4e2da22c7d02b1931153e64c88d92056322214acc9d072a0a545f3854f0d3e1fb43fb809b18ca31cc372897311a2163c64d4295872a32743a8841b0ac631cc39086e50cca168c3fb8f351f7e013414a8205185e538c64483810f12293c7b389d919222bf462189db2cee498c9f0961c8b47158c63986650dca327435887511a5e29f46ba85a319121e2446c89d5287a0e046218c2f27be32ac86784c92195168e6ad86650dca1c845e18b870f5219e44688c2f241a3fcc733456381360bcc0619243091200722a7c395193a1d445f380d70a9e234464d95bf0ac63194028858f18e6026c08c8c431ef655f41c18af12e1228441f08593185e08ac6a3458f8d3e0e545c38b430e4246dc53e8d651502356c54e8af10ec64a7cabe81df08ca47ec19a88d911b632245898c2e8ac71d4446895bf19362f9c64e82051912026c3c488d918e646dc3328a7d15024d5c6ad8a0b15e2531c80692628a9f2f9c62a85251e490ede3a88ebc867b1fdc64e889d1992301a165d1d50f4d0936569824d00ea466a154c5a317ae30241f58c228517303424d8c1e82e31fb410240c381360b2c86281350232026c3f6810b083605c419e801d0186363415440c38fda106c35b90710e620a2c2c786d708d6030c3bc8146867b0bcc08542cb8216026c165924f05e71ac407f8a88859705c4085841b01361fb409a811905521adc15cc72f1f6e37545c085d2855304d44688963232d05c6085809b0fda04d408c88d11f221ac42ca81f1001a19e4a6d8c95185a05c441f82a90e3a1a4434983b70ae6174a154d03b272a2bf4ad48aed011105c604d87ed0216081433c86b1001a04d4a6c87c50a9e09b413881710e2d08169d98e0e82172344085820501363abc33c837712b2105c00687ed0d521ab46c696df00a20074ae385310e8a1f04a8786da840b042c04d8563040a43b4a088745249d081604d88d30cf2042c3f6820506da0cf4102805105520ae4085836d026a04641b982f30ac608a2102c0510ac6234c04d867902161fb416782cb040a006c82882e70e8a04d408c88e90ba61a4a102c09b049a2b4c03a85f90d521cbc6ea820513d517e61ed813502323bbc9bb88d122fa5b4c91e919b22da2bb447791368ac7026c469867902161fb4136827106790aa604d88d30cf2042c3f6836d05520b34136833d813604d408c88d102e23634a29801d1b160af4075869b0d521eccb6942a9821604d408c809b11a619e477787ed11a20aa49d6883f115623c40f886a922fa5b4c91e8aeb15ee31f46ad89871296236c48d410b91a6026c09a811911a2042c33c94db17ca32549bb8c1701ae314c1f58de6840b2e0479e410b8216005c469809b0fda04d408c84170ac60cf42fc820505a23944028801d0e8a43b2102c417002e234c04d87ed27c2093403880e9276234641028512867b105c3f6895b1fba014433c833d05a117e6085809b0fda1d042ba943f076d158e1b5810b01361fb433c8170876f04d44688c97185a236c64a94db013604642ba828b0f86543c41f86d90dc6553c6cf4171802e05c400e942705c20eda0b8c74502e10ede145940882e3006404b8170867b4f8491a410b8136042c09a801b0fda514ca6c85630f9209cc79c410b81361fb409a808f20a209b468e87c510f20cf404a810b0ada234409a809b0fda414413687c510f20cf4469811900a2325416782cb076e0f6c20b822b2c1a17e2085c09b011e09b43f686a91a7a3754028810b080a0b3aa6ec8c511b64ff2a6cc5730f85366e46d8d9a866724bc70883332603133c00e4283868a0a0a906c8c311b630946178589186534e63a88ffb171a1a749808d3919362d0c5c38c2f180234bc1c083df14fa2a1c6b28a810472356c50b8a9d15e20e9c1dd920c9a731a747698a9f153a2a6c5408aed1466356c69c867f29ca4554851842b22561b1448c8539108e2d4aa69cc9d194631ac34e8f48a31f1ea43a88b8d2616422e34e96e0802b23743d48c0d17de307c8c7849b00293f663f185471fb10a3624d835d11b60f7c1c0845f10ea49eca648b351b92246c5248037051a27bc5088a1d21f20ea493680d12115533639c892a877f0e041f488db077d53261c0849b1b79336e1f48cc308be336c5784fd9902e3f624b9c6e50e4225caa5cd35925f74bec73654b795024a4aa59cbed18b65be47128e72a94b0e046b654a3990a31e45f694731869527e0368bfaa93b2f6461c806d17e547b625291eca93740f47398dfd0cfd278e1ba830f13c5520e5f5948318d1525e04b81f90e764f4a4cec99d18b1361e6c38bec99eb46343788cf5136d522ea4583ed07d62fd2a45cc0d07de2fbaa41cc1d00da3012779cef3253d52065f58e73190551fe6278e7317b551ee64d8c5917d6320c5388c689dbb31645f58c33183a320c76e8c46a8f321ac436801c8bf3314c64a85f92a3d51ce1c0826896cb2f7c6378c5d1822309c5b28bf89d0b338c53845a39d0a168c606545f98fa2f9463891b7182d)) (q (ReplayFast.packedGroup 6 0x247419a8821153a2bc447c917d095d05de084809b04f609e49e281070e8258940bb51cb891a247438e87211876026c38b943911ca1a428e1c4070ba61ac408090bf01361a54867862b03aa1d3a5a8c71d0d1e2d428cbc1090d3213642b99578a31f0b6c4e4517d8e4e4c4a05acd65016a4a4a8b6c227101945a620186af1d7945961c380d10755450646488cd02a1442e49d8d9726121cfc49749e9988e2344622426593d2099229fccbd0f421e7c119853ea1134224b3050ed8d4e3aea872cc61191a162463d50cb9cf21a02861cc830c82326a1ebc3e307ad0d461f783508ea744bc3a942fd80c20bf23dcc8c70f713c6e3e98f1a8f6f174c3db477991b61de2854d4d126bd41c648891ca99eb035467a505191b634ea368c3810da12a4e2fc8a92a09f0f74a64503b8f124d3a1d2c1350749143e46d850ea0135344ad14ecf91b63b3a2bec7e10af90f961f483e49a570f746954d838f12360a744c3b51d113fb632392dc9ecf236c7b342b790ca0ada7e7c8db23d9286646e8a189ef70fac98f4d0191ba34022cac1350b293d7e34f96ec82fb1f44a4a41758fa2476202fc13500bd05a6432880a811f05a4047416382c6023a0b7c16f011d041e083808e81bb037404740df81be023a073c175011d02be057808e803300640734179803205e200bc01702f93cf600b81789e73134c5e64f3597be4a7c5f54e999d323132792c5690d5e1a5a754cca32daa268448d4e518dca4d4a39ec94926121cf2722d4fb1f3e3912711c919228254226f3c0ad17cd34f65ee8be11a7a43926e6c1ff218526864d08ca285170a2c6044a9396862e1c5e18c9b193a02b460c8be7185e4f5c5498c549b8f19946264011a3425bc4008486b92864bdc495892f10d613140084dad9d2a3aa46254d97a612134c8b44d478fb23d3269ecbe10e422f7a69cd0a91909332637c8e729627236c6194a078872175a4a0ce231622023a1a9d1cf06a63f3a0b5c16b011d22ae34986990d4e15da3d6c66f0039175e00e8867141d0bc63538dac818b12d492d8ae708e651a428a8517200e486418580771c362c44062808f05e248a4416969d1ebd0ade5ae82b6815b1ac44688119015a26042fc40ad91a630642eb8119013631cc64d86ef0cca02b46328c890fa61e242a396e125de3d645788399253d175e3d680ad18ca1a7463f8f9111a6306484a85d68f5b1eb408c809b18e6326c3778665015a319464488ab185e237484a8c7f0d3a07c41c096e091571eb484a87ad076e315408c809b18e6326c37780ad115631fa3dbc101080e014ca4388d329791eb608c809b0f5a1edc86885ab820210642d54831820216aa3dbc7ad0f9e234c6178c1907021edc2468c9d0bf2046404d8c730cca02b46448831231e31fa418c4191936046404d8c730cca32244ad82010a2e111c6cb929e8f6f30bc64e85f91936046404d8c730cca02b46328c8911a630641c0878913ae27545278af1154e44dc94f839f1a4d1eb60f885d798aa32742fc8119013631cc64d86ef0cca32245e18b87168639b45788a1d0f5a30bc203883116862f0c64d8b8718aa327408c809b18e619942fc8c890dde39b45788a1d0f5a30bc5758d5b238624722a7c0eb00d10a5637492a6815b046458980ad023232240868295185e153c0f843638faa096c4f68a1b156a2bf414f926d04b21edc1b1454f87020e542a7857917862d0c4688c9b0f1219943778a4f13ae4d6c4f68afd151e2bc44108823253e4cb4abe8447132e263c02485d718023fb47ee89431b8e31fa2ebc25b07be1f548ee4295815a0edc14a81f0876f10644a184c107a224bc4968f810c5e43a214ac119052a0e5435c80ad0a9e106446881011c3616aca614295815a3f5c7ee894301f30a5463f40ad8a9e1ae408c8c8918aa3c944798cc908363f5c0568c2f03e2026c22f878918e60edc332929f18fe2bc4575894113ae356c64e8383298e470c07c40ad83e234e408c8c890f123c9469e8c7319920a1c62a854f170e2d0c22f838107ba39b42eb897315e22bdc064823b0466275c4c390f721b6076450380ac9a7b046404d4d3982322c4c3778f248f670f8c3d949eb87c60e044f54cc998023c9462a854f023232245e18b8716861f544698c1908be0fa411c9699013631cc332929f0dde2bc44b98a110af6488c1c38b69a40a0eba589c09b18e52a860408083109d2a262fc95ae93d708e443c494b870208e44ea8aa091df0e0411c9164915734bc4698a81234630623d9c45f07023c0a08cc8d1205604643d988d31832326c8158119026a31cc4a1894118aa31fc3748e6d15e22a04697411991a6174c6178c191156252c60083df11a232742fc95af11de123408c49739b9a0e9a08ccc9b0bf232740aa8c2f18020f7c029841909c20e04632811918e61bbc4b98c7f12b6080492e85170192111cb8449738cca151c69c869d0f1a48424a5c7ed052a3e4463f48ef8d62234464d85d3185e30641c08c65193a44dc47784671ef62bb41dd8d650bf22f0c5c38b430232151c63986ef0cca49a43428a4f10425b1a477caed077637d42fc8bc3170e2d0c1d388f711f20ea411985eb209e064488548ab8ba630bc60c8381193a17e43588bc3170e2d0c62a93d707ba234464d8b0d08be44dc5088aed11ee413c3304879961a117c80447b3a12632423bcc7eb0ada) (q (ReplayFast.packedGroup 6 0x333e0f88c929993257423e85170a2a07fc1ba807692631cfc498417982f2072c79e4179ab5a072c0bc4cbf8aea1a42654c9930daa08ec3d34c499ba6212c9324c43a00a0f425e2c6ab178931060bb8c4484971c1c1254c3f84661e8a61dc84b1aa530e64a38855125a24ac405862720ad30de4298c21932a249c7554c0b8fd20ddc95988bb12ba47ca5f9c72b093e24725ecc20112ba36fa5e2c3ff10612dae22f929e964f415c8d0892e961b383c2b6938d197d12be2b690ec842b196c4ae8e41249e283a0d1c0d7297105de2578c210f66310c10a8177187a19e45f981a30fd61acc46888d3188e302c66d8c3713d3100489941a3842a12bc610867917e61ecc62181a313d230e20bbc4af0ea205da257c4af042a1fac61c87ed17e61ecc62181a313d3234c6058fd913d112be10a902b161a2f643d981a31872234c60580d716822a0457888d1095e311a586c1f12a521ecc62188f326ba2c3461b8cc319b62bb45f98c3707ba0e041ca83b5042a1ac4815911b188230f4a358c491dde44da586c7b31886068c10a8f91187a40ac61c88ed8d3a23b23d9d2a7178a08543f28b0d17b241dc61b88d1188e068c1ca87b31cda2fcc7478c3d040a483a586cbc5186e2dac4688c47042a1f940d18b2711a6255c60588f11876308420294f720562c347364c3b978a30dc4698c0b01ae234462381a311fd2f165b582150fca234c4ac800d181623c45f9841908022f64610926119512dae35686b10d522f6461c869b164e30dc5b58af1042a1f944698c0b01ae25644688c472d7620545e28a831a0a310442992b317e60fb47734bc583462d025b5c8d31816035c0d18a8116812c9e61e88d1188e068c27088d32dca302a586caf1164e2e9c5b58c39279e35120d1c1a30ea2573a0d1c8d30345081e3418bc5024d068e10a82070fd61f9462187ed187a1b8c3548b0d12b6234462386ef18761cbc5c0877d0346197c2f79506961b2fcc6058c3719b654a2103cc0b187a1b8c10a8b27174e2dac354909511a23edc6248c470dde30ec6ea80eb138a30dc61f8c211dde236c1ee8207161930fe10a8107021209e43e294371881271639786a912b656c43c048e98ada3f922dfc6b10f6d085610a85bf02ed08562df8c21246a085404d8c3b187e23a44e2866511a623446058c47293a1deca6348e991d248d404d8c3b17b2234462388d30dde56ec6058af101ae52da474c5bf184248d45ec8215187e1a8434f8c39187a271446988e8938b1004468801f237123a691a8bd91816035c34f8c3d0d4230e42df8c21013608546248c3f11b230ec3328b27174e2dac61b88e917e653dc3ea8591156a2b3457e825913ca27146218e2310820d747ca872b1132206466749c5981630dc1f588d11992311c98f8e272b7523a6b8c895711d116fe91a8bd9013608546248c3f11b230ec3328789076a27147b586a11872234c605937713aa283468485bf29ee3f74adc95289ed7026c61d8215189248d45ec88d3076a30fc46c86650f1248a4605937701ae275453e8680938b0ed461e86e50e421a7c91e84e1187e23643328789164e2e9c5b589c51fe6279419a89a311a248846238a9f1f1a234c7b5937722dd271634f87210dca199457f8afd1606488451992ab1546271416b8f5f22fa057a91ecc3d186e4bf481f5235813608546248c3b0cca30fc91a923d20ed4a9e4698c0aa47b30dc61f88d90f122c9c5d38b6b11a2311c46990b5181541de3588c21080e30844188176842b026c61d8665187e1e2483b8981124a1bbc91e8bd9212a07c461e81770702275c5788a8b042a310cade8c36a47b07c484a8c3d257e05da83bc09b187641dc91e89250cca4d7437793c8a47b48f461c5077987241dc91ec69d212a30f283bc09b1876234462386ef127e30e42a38665187e39a433f881514fa31045058d7910aa1c7449686c50b66546483b5235987619943c484191892236491a8c390fa6151c35888d1188e531c377800d11a653dc6938f59154e1a744ea8c3d10624dda91ad5bd298e54a2914c6ef2a51446e61c8c0b188e33045788c4514be117c3a887ed241e310c32087dd1fd220fc3e185552235483e61c8af1188a2874914920f187548a63f68c0b026a030c624926f132a30849bb825107ba3c42907caf115021ba47b845a18b423302902c233228207028f6c20107fe146a8eec6190652267a8ecc69d0fba151c40d835b16922b3474951cb8fba206c11b9142a373531c62350778e961d349e24e619092127448d4cc99842234462386ef1876026c33c86e302ee255c3f28cc9080e1adc4784cc98fca255c0f8804f293a457c359865b233215ac3be8e4103924f12474c8d1188e07c462194c719b630fc33c8bf2895f4d7447a4177984227a462288e902ee2bfc54081f111e656a461e88d3095e470c5ec944701ae026c5a08ca9a05630e2474c8f32b5207c461e88c5095e31248e188d917b230fc6648679150e2fcc50b8e6082ef27a44798c452b5230f46108177095f04d40f888d3095e130483b8c370e9639b45788a812372511a257c8d3195212bc1e988e911c61a4c3a693d8895f04d461d81010212511c9e28a812afe2bc45458c4282ef27a44798c452b5207c44698c3d18422c9c5d38c4923862f6434f80d70a4a30dc20091cb07a60f440bb8c3b288e1c849438d651502) (ReplayFast.packedGroup 6 0xedc01d87d30d620ccc616830918e23d8c81a8a3104722ffc747961118fa24fc34e84a7192d0cce1b38332873701cc32c85fd1e4d0d9e1848c7105ce314c34d86b10d522f940d181f0866715e481a8333200a1eda199c8d3182e0c2463882e718a62f9406b86ef0d424bea184c03b01350b9e64988d319260c2464b903512b20b9a184cc17192600ec04d8c710cca1bbc1b383b71ec640d440a891111b20ccc63e830917fe0e6c3e787f118c61ece34e921287370edc46c8c930076026c6388367206a25647b18b3f102a0e6c41f88b717062efc31987b30d361a7c82988f08f671bbc5d68a9f153a2a048db80b4873719943778919057e2bfc54089d7236e0e041cd913f25261a6c4784309922225643f9841706ee0c2495988c103b220fc3198e0c8667305c649903506661ecc7ee877a8667324c01d809b18e21bbc81a95bd0666318a3d9cbff192600ec04d8c710cca40d44ac881517ca013c0368c630fe2196c6eb86b3241222dc832887c86cf40d4649803b0e3a0d9c64b809b18e21c84377866518fa48244698c63182e1dec1998bff00da2f921b3d03519261c744ac83670f662c645f2813518e21bbc3328b3518fa482463186a10a8e19fc5408af11e1a07c259ad03519261c744ac836722a52c6609a8c71192640d401d95bd18c61bbc469833321da305a56cc6af009a40a476181f5219e419400e430986ee4acc18483490a3521d64ae837703e7196c0f945458dea3fda1dbc03b190d0cce64387d30a8e56f420c86651d1e014c92e80c90d0a2a0c68288d329690b9eacc922d16310ae646e83811b6602aa01dc2e7185a40d401d885b192e236c64987e506660ae462983b717ca3e447f243b791e60b9c6168c9311a6305c1c0854515fe284419980c3076e43d45ff42b98a8a324c19980c317fe40d401d885b192e0b9c61682b910ea305a2a2c33305ce30b481a803b10b6325c41f8c93198a04140bb433385ce30b481a803b10b6325c46d924f035a20fc649882118e2234c60b833317ca15145788aff1232246c39484ab265a2b622a2ca111502324c4698c1705ce30b41f0838101ae1bbc3328ed70f3a1a12199cc93206a1f946388333210e314a199c2e7185a40d401d885b192e236c41f849b12362bf457682b916d6305a15cc8d3192500ee64990350076255c63e895918a60b9c6168333192e236c4698fe50a8a31c402fcf4515d500ee1738c2d0666325c46d903519261f9440a88b9116e0d34319805f02ee0ae401d88d3182e1f141288e5b11e2106462995e708be2cd272dc6b1192500ee64b8c93270e2f9463e8c931cb6318c351803b1e01396e8158c9280772eb401d8a9e8573324c02f8177206a1f9440a88b9069a22dc1738c2d0666325c46d88d30cb6041460b8c6318e20e0433282b917ca1a841f080d7252629f454389d5142e1e6476b42b9992640d44698c1705ce30b41998c9711b61f947c88c532bce1f1422f8e5a80bf40d464987e5102a22e41a688b705ce30b41998c9711b6129402f8c7d11a6196c60b8c6308aa0ae45f28f9118a61f1472dc25116690ae6649903511a6305c21087e505ce30b435083e11f561aa415c8c7080bf017c6494333a06a324c3f28815127e22dc72d8c7d0666454a02fc05f03e10cce49f83330c424ca272dd03519261f9440a893f1172396c8dc520f928a3ddc8dcc73f1255402e25c900aa23718ac31286d69ed705dc780c10518e10b9e9078f01206a3dac7de83d923720b9a7b5cf01241e04241ec87bf04e60f4c04a857522363dac2bc90351926100474188e31f65483e9078f01287223cc2ba9229003a134c264911b1ed615e481a923504e648f463e8fb322a6258291ec1091d06324a91ad11b0f8948a688d827b0f8a483e81a91b98fca324a8a9c8d30f66017c60b51338e6e1cec00e510f9d3e5364083910e9e0340d488d8f0119251f1e3f482730f8d446e6499035249e04242e988d317ca305c7418c7d00be05dc26483d308021494629510f8f8e09ec924504b90ba412a7b5cf6b18c543b602f8c7c9ed740d43f3856d1d3a43b40848f6aa1db15b434a86ad192541de0d3871a920f1d143a0801c861322e480d887c80bf40d402f87e51ec61fc463188f306120edc83b8bfe80bf0c2402f8c5321da2f9447983b708aa0e0c37c8906a1db40d4843c95924a9017e4798309076e2ffc22a838300be31c43748f0280bf0c241c183950ea204d464b807f11b630b4270875100be3bb42e98be486130c246299087018631c2184d0ed192e40d43f9881506ee2564006925511821a6c319810b0df231c43908308a1db04d46389035127e1fcc40a90ed18a64acc42d8f63130219949ab50ed826a31c4843d0ed210e0fac5f25087a10e318c8768be50d463eaa876d0350d624014b088c2d127e3f3c64b5087a06a1fcc374845507061ab48438c532e12035c5f28fd7200a2c3449f8c2d29c63d8c3308c96a10f40d4ade8be50d3e3eaa83bc38308aa3b1a802ce8f2c2224fc8e14fe5826a234c08280c300fe05da7b5d24f29b2041a173c5730aea0424173810696b3100c5ac4e238d2a1a4407f82c49b7f15cc2ba90869aa7493c45d4ad9904617221dbcc9315b2354c6df94db17fe305c649895907be30b4ade8053221e454c1db90d09ba712f425f801c9b7f2ffc62983e9199d354e5f28bff07da))))) (q (q (q (ReplayFast.packedGroup 6 0x275259fd4e32ccd29c61128c1e941f0894635496b8d722c348e194e32dde30d21f2c6a107c9162628e851706f60cec03a80710e324dfc3c0440d826e4eac50788e309a644e449a4271928604de49693a1125500ee4b58b8304e2162420c902b082e103401d883f026e2c2c64b88d1014e3f3459a817692d72e0c1388589083210048158417081a00ec84a8c6b17da30d460f9261180d16262c48b8304e220fc01d8c97128623c43e186891c950c9e57a8aa318a6318c63e8a7117c909c601d8c97064e162459f8b8311a2234c41f87c30aea45343e28135212a2efc8d0903904e2014c4b5913502952efe3e185750d2624d40e88d18967f2e0c41f85890f8600ec34488e11256325a4b5d4db171a517c209cd6515022a7457888f528f50f9606b896a864f2e0c648803b192e314c09a909518e231f459f85d30836104c5ff8c1711a2325482183272d260f9259fcc910076325c84a88d325c22f9463e813520862cfa5c1cc910076342c492803b1922342c09a8c71212a31f45df866502ee07c44c08b82977f20fc01d8c911a16029c629909518fa04d482188d3182e39b45788b3f17ca31c4876866508362efc63186b913023d8c4eb83811d7a30b25dfc03b1922342c09a909518fa410c4764b839ec64d5a47dc08d256e23ea193c83f0b121f0c41f8d0d170630642ba856d003a0c9c26686890d1e162441f87c511c609c46e2805302922f925c1c6e919222cfe60b8c531cda0fac57a8af71546261c41f845f03d2513c27c848d111624d4146c71d0ec900ee6488b8317fe00ec08688d1192a544c2c4883f11a6174c8a68c17185a318c1468c531f222cfa5c1c03b11a23254a898589107e5364358914d1c46158c8628c630aea31c43e2801d0dde09b46c788ed1d0631f259fcc7d2b8223b201dc8d317ca234464a8c1701ae00ec3778c71020a05dca6d80c304ce0fb45ff403b982e234464a8b3f0076336c629403b982e2cfc01d8c7d17ca234464a858912b62e0c478840129b630b447a823915e228446844b8380761aa463e4b3f97ca035c01d8c7d11a23254a89858917fe3dac59f927918a52cfe06b8bbf167e2e0c287867918593dae5ff88d1192a2efc59f8b83082e40042878c529a5f127c0ee944e807723443a888d300762a7c54e8a8115da3254ae0945f020a54c201dc8d1192a234c60b8be50ea2211c42495132b821a7c06b917d007619e4616838107c25c24697846708ca20742e4403baa26234464a8be50d3e234c60b80d717fe0fb401d8d2fa50e099c7b54c878dca34ba2c4c8d10b124abca6d8c870fda1f3c96e8c7d020a05dc8198be5026a325c9658c2d11a63fda819cc630a8e2ffc02286a10e5e40cc2aa858714ba2aa44699604a5bb32546438c630ea258344768c90a55f16243f68c87192a31c46488bff18c6234c60b90e58dde3f62685cd0b191d16266438c911ec6318c64a90e51a1642542c48c7ca1cb544c7b18c8f212a4392643cc9129b61fac64a95130fee325c6438bff026a42546388c7d15162bc45558d9d03e14a9eb6a8c8c977731445bf8bbb1676534461595eb13d5499608090bf25420bb4b298f252882189c409523d88aa02aa8cbc8f315e22a0498a868080171aa4b0688f30d521ac40859359020a05dc69c86e30016583c46d95b480171aa400588e5247a219c4348907003a1b6c0e69196a47b1f14a6c87c304f21a249578fbc9e8f236c03f410ba6b2002c371810b1e8d48d63f6848910a636344838f310039042e3f68eaf1b1a042c483801d10a63cc27a3c8f30dc64d6408281771a72002c33c960f094a56fcb068489120e1b6c0f8814f1e8d48a6429880ca3ef15043d14e578fde395a8a9cd3f1ace22ea89fc6e92c5144d60a4819f23ed3066495892d099a46825f7c73f10f9005660a8bef122230643ec8014a1eb31cc6f391b7183143b666d8bfea193064c844ccdb17f9414e6518c5b193a336c60350359946323cb5c8c790f1240a637793029fef3fdc8fa50058702126ca778cc09fef236c0aa4ff191b6367a00acc0d182a3024b8780148b1b26842c64b57a9c605dc882950102aa549c5ab4fab908a4ba27a2c44708aa10f40bb4f01869254ea761c8172635396e496892b099a1cfa6e8c3df03e1352e0fc801c999f1e242a38d4b28792eb6a628bd507ce302259acc7117ca305c5ff83ed1f552a264888a8896334224786487da60224ba1b3cbf71896168460742e785ce314c58c8c97076e236401d8c93177e2e0c7b18b3f013631c43328367216a4e1a1b3cc93163221f45f2836718c61ae481a87f1185a101c478895723852c66649836718c621f45f286b9007640d43f882e718a63d8c09a893f18e2584447881f1130219945ff840708be252c616487d99262c6443e8c970d3e425463e487d90fa30b41738c53076e236458c869b192600ec7b1866103e121f64888b190d360d9c631903519261fc401d88150d3e31f44ab865b1bae23c445b940110fa18b48af4b19992600ec04d8c710dde0b9c6298ccf01ae4bea05ac6ef016928c624f8ff090ef15942b4804d0d36332c0a4814b01be07dc1208dd122691ede39d90c886cf0c246494333893e21da184c30918e20ccc1b388d30cca30b460b82e718a6117c5f283b700763d8c15c44a7a5fe23e2008c93f29c248b40084367a70e151c1738c5308be) (ReplayFast.packedGroup 6 0xb4c75e82e709c237d4576845507063cfc5a6929f1d8e48a404d4ec79bea2bb422a88f31df631b47478f349d7b2bb41c18df508aa330c5a68de693f727ec1964eb5a8624da497b91b89a572bb47868df50df21bbc5db8bb3178e026c69580c901ae2e5c35b8df515da0e5408c8b9b16ea2db41ed83df17562e8c92e961713d104663f68e8f1f22046440b90989a57026c050845507060ea41d68eb5172e08e45cd87ed0cf23e445d18d2b17553ad604d83ed247a2e6c33c8ba29ca30dbc4ae8201272e146c9199442820704d40818c9d002a1b8c04d87ed0b2a234465186a9190a23b43568c6a820704d47288c35002a1b8c3f988d30b2a1ac409a8c1f11a2328c082810317da035c1f081289ca304d400a8e4b8cf2026a71dce871ba9389e016801c9be31fa40014d0b8c721c7c3b04caf8d5e16a42d8856d0005324674380c6982f1c8c7284c078f1a0e3c4ea42c19aca0b045a44b8382020f6413d8b8300392ffeae895b707a52e0e35587b68257062c0c7812a96d3006c12743198632069403b4b5790b2203416f949896ab0964426849d25e92d3e41092ed2d092b7640b88f515d6356c5788a811232247419a8847037232cc5288add0bbb17742a085b695bb1d2434280b31979044e5e081130e423e7c1e3c19318dd044e639872118fd03d61e381130d09005660388d3183e2b7400a80f5211a321404d931718f2323c3ea8239179e2d3c5c98b1b18b61eec64e8b552b7a0f6c20094a28f771eec5454b5597262d3c5e78c8f0faa321404d931716364a0462d4b1b84720fa422f8e6d0b4225cc5788823070e0e145088b6924452b7681580f48f771eec57849fd8fca2652399d153101918ee5788aab28dd18561f4833081eb301c71d801511a234e46428c6b0d3a03d4647809b0f1220cc90981f081eb301c71d801511a234e4b5c8ca3190a31ac34e80f5179e2d3c5c985d3186a185463c88331ee22a0c54088d31a0a2bc460f926b07760f7c3994615820a234c0bb8c1f1e1a0894578433191863b1a07ac8d103e20e5400a80f5186a0e049e14129825205da07ad6b901e904a622a9708824f166c58d40f5802a34e465180f5180e31ac5f68045190a1a8c09489b703e210041f680d7024e1a1c0758a811c362bc478681768253359434380d703e103d600a8c8518d62fb46038bcf169e2e4c62d88d1194634e409483b51c765ae407a8d65129e07c2094c01511a2328c6428c3511a627f207ac3ef03d2011435189b713da291c52e8a9d231a04a409594890b0e448c3b180b101ea185431d89af1366337c4cc806f06620d5a094c1e907de04a22d2c7db1be2478200ac5a5193a23446518957002a31ac60386a916aa1f944698e3b03e208e456e8d271562285c75a85d31f2230d45dc8c5a95bb3aec6c68fb711922b7464b8dbf10a626549398dd50d261744a3a937e96ab234c60f809b1066323c3548015180e5ae456e82390f12478455387ad14e3101c41847ad986a538c5c145a5a11a205c2d28177002a31ac46981f114e22bc4044477d91a6307a2d2c01518d6205c0828c790dde23d457888d314e1162607f8e82867b07e49384015802a25344ad895720a607c200ac1f1002a1fc419e88d120a50cf61ca80150fe2327481586b311a2328c19e85a5102e34142008af3013631e437788fd088e11542c4817703fe386c0bc94488b4b30d464e902b191e301c65196c90ef900568158c8f0d6600548ab8f9113d2169460f42158fd61acc05d865b2b7a2a3402782150ace16c4721956c8b4b2fb40278c35180e1ea42d2842111a21df48af855526d91df6651839516a9169684687a911e6169405d91048b4b05dc61a8c0725d65b2440a8c9d1bae4dfc904458d9f221064100851b0a2e523c18a8077035206943c3925d0b4a014a2a8c95b00fd093e40688110c52174200ac0150c661acc05d9095049e2c3446881f10136361c06b9053133a154464d8b4b171e2f2c60292a7191a486c1ae88990b222b322a8c45f219230046398239253e389c7bd439b887a3be44bf83450f89050621e81338992131c00e40158d6600540a08601049e013c099424f8d662c3405d80ad0d6623c42039003212a538c468858d113a2d5c21094ab219226720a0c6b311e21e1c65785b10bfe04f200ac6b311e200540a08785195e04ca0a0c0150d6623c409e804f247205043c39401161a234405d9095015a1cdc5ab809b215a1c641e2819d0f5904f635981338b6204f42d740158d6623c405d9095026616c402792392802050405687870f0a1b8c387871d049e538c5ab858d084252ac838801508be2672127c6b3161904ce03986b311e202ec84a85fd0be252143be8f27028207dc38e9065080e16bc00e85552b0e325c25790a881771fc44ab865b017604cc03a85ff25c904ce05d839b0d661fc44ab88f1026646640a0915f027b14bc2a8413381761acc3f8895711e20e6c721852f22be04cc34a40bb87361acc3f8895711e2196c468937b23ce05043c387850c562ffc05d8e41062e007442987350e3201c48f792e481771fc44ab865b0d6623c41cd91e702821e1c5ff937b0f0a18ac099813d080e400c468909501364efc38c8071033a4b9412791ef0aca1cec063801d158a57a405d959e97ff01d430092e48737196c4ab87f10d66013c8af85b10a5e0e6c2a84b838702)) (q (ReplayFast.packedGroup 6 0x2ac45548a63022e2b342c282a1112a15545834211821250da0fbd24506bd06c68ba82551c3e185c2ae41a1a54a1d8a0c8c1f90eee4da4a674187802a328208cc2eb096e10f205fc0bf0dea1bcc4cd40bf91f223d42318821133500560c38015017e3f7462d88d1194607c422f86b30232064463c929f15e232e45f6804d15e63c8c5558c9d0fee148c40b81a1191e1f449b38dc30a6e08ac2f1924d05a1068605f81870d6600547ee8c5b11a2328c0f8845f032231e494f8af119722fb43fb86ef192e122433c85d7186a07dc47f80c921ed061e05f88d1030e32743548118830f234c60f8c6b194602fc00a81a10fda08945788cc318b6256c3548186834331ac05f8c8f01361f4c3c488330d52046464e81a111a207c465188171ce20f945538bed10621eb20d0cc6b002a104420d8c1f17da36641f2418795ae005208cc0bf002a255c5d640bf91a2046464e81a1191e02fc00a81870fa21e240c8883318f23214651903515161fdc578896b03e1068600a80bf032220cc642931702321fb4468820529a5061e0c38bec8323026c3f68594830f061c3be8119193a02fc64280150b2a31e48db88d11502328c5788a8a830f1df408c8c9d190a00543fb87ed18d6026c1128c7915e22a2c8464119817e321400a88d1001a1fcc2ca8d39106604643be80bf002a1fcc2ca883311a234e40068c5b194639b4578822518d625ac10281b0817f1ab405f4119a96607c205fc6b111a2014405f8d39194631ac6428015019623b464e40cb882e25641bb87f30a62234c1688223049902fe0f88c5b141e2bc44688ca31a7239b2048c6a711d102160818ec719422bb408180910112115447c8191145a0e0c62b84952cc252fc10881870f32021452786c1017d02160818aed13f6040c763950d08aa02445168c57092a52fc6fa8383010a056c63a92cb034102163a88103023206440128aed0122022422a88f90bd60c146958a2d18ae1254a5f818712f6274c54a89c7133627fcb3080850206209464c8ec713e6493ca8681871bea11541f580cb02c23cc48878fbd0f890466081809108aa315c6fa8383023206865a68be882332bb408189fb021a06b40c88aed02060244044845511f217ac5168c57092a59841828d2b004a52fc0c3899b12f6274c54a89ff0ea202160f682f9092a0214191832f09ea29146ad891f0d7e1cb2048c1a1032228b4576845511f20cb44409661042208e4576808908aa23e42f58191060a009469589970206209464c8b8b04563b1c1c18c030f32024408c80bf149d22060d08103094a30c41ff84a5223d0cb60818825193228b46fa845511e60e0c1ca842102fe1bfc0c38881190210bc1ed895d0402123472a40bf83222bb4044830508aa23e42f58d2b004a266c4ff897b138e28b41c1832d017e058404081b91e4d0686412810319322bb408181a113f73cfc6404091aa1a27cc1fe8273012106860818df508aa0e0c5f4845102062fa44fd8ef911e60e542108c03034230c41f08df0834325741fe81a09be3040c5f48df508aa0e0c73549fb8f9e06440128ec7020634ac5168aa908aa0e0c5c58be91be231d47a78c030fea1fa463389f3191608ec11990cd0f12293c51e90db212e27ea7a7cdf52b9937c66f891509e63040c0c88ec707061b0411c8c030fd227ccb368c8a9df325743298103012e06445768089102a324c9b48239117a0ddc6014677840219dc9cb41a186ee374c28d81a103f221d400e8051240119de329901b117e4074919802e843f041c06341919bea0e0c22a83ad15da23e410f86770321087e576808905ce3be476381031552230ca8689f324de44546018c670fc2349a0c8c3831bea11541d68aed08aa23e40c880890bd6008c6958a2d07060eec0e0897b1336271c4ff832d0dde087a77cc82502063262412caed21dd087e576932d08aa23e40448a2d070619dc0688a4f02c206e4b3094bf104a087a08ccaed08aa23e40448a2d0706046477c4f2785f2598277cc799149d3b1e5768455020623e409a92509d6b1ce44a48f4f1d693af64a4886519813ad64a49325286200720d0c515291e068265acb8b168e32d2660c92d1256130c39f4689928a3ad208cc6c121b608449de41038206046457684550d124a7c63c4bad8fe62b5e29188f08d13040c57688f3212a3b1a081c11915da04d400a809b0fda16545d68135002a030c24487ed0206214c889911b15ae1a247984bada1de32725bac395175a2fc41f08bd2904b02040b04119904a046457690ef19822564576882521de2dd4660c8f32b7e3c325bac38308aa37d475e809b15da43bc5ba882508aa23cc21080892a662054610c85318422032412c11912b63af404d8df515da11541c1882521de49dc5bac7e50fda379c2288c00904b0f6c20b84191df5046675e809b198237d4576845511e60e0c1ca8421104a43bc62a87e512ae1aa447883db07522dd406b8bf502322f6a75eccc115da23cc75e8e991e193af65768ebd1df13bee22a838307522dd486e4ebd9d7a46546fa8aed1df63e443f290ef18e53bee22a838317be48f42288c270cf22fe277cc8f31d8f2e347864ebd95da115475e929f18dd3af6660891115da11541c1819311b21e245278dc70cca31cc75e940d001a002c7864ebd9bea2aa411c87d521f60eb2660ca2d15da330424a88152cc2) (ReplayFast.packedGroup 6 0x3e40f84223888e2e34389949327ea4c5440288090c0614dc33f8a871aca2a0450b8a9d15e234f447c80ab186507265c6817702c62bc457a8a1d15464e4c5eb8c251852356487141639ede3cd46569551186604a61f08ece8147362c3a28e491b0a363a04fc8d100f219e446981f1002a12243f6809f22261f0c5498867003a081415e86a90d62058c0948745268e2d8204fc09f09121fb42b98575040a007402880a302521cec3548e831b1e071413693d311c6506a094c67900f223444698a930fda081402882a903e200542448163020a04a47b78edd2b7209b4250810b12e60df4999416396162e3478c89bb15ea465c55180d71a7904a66c782a9020a55e47b78edd2b72031c08580c92e11028e244801d0cf2234403c87ed10a626541368d8f1d06028c0828745246a55e426b8cff07f61c6a051c8d11b1e3a0c429820511a60aa40f88b8d1e32028c34988e10252058c7c28e03275d04a6ae3834d018e03a4039819f0cba075c45b848d102a52845788af71502261c93d8dc728fd028e46981f111a24e840e780c7019237147b78128813f01e424487ed0836028c3e2826d013e5364a1386b105e603fc34981cf0392031c0a580dd05623e1493f93be814b07c457681031cda05dc0829358813f027ca1340a390a6219c04f801c814326ec6618e98813f234435880ff11e23a0c4b1407989121fb403c407d95ca2b4c406407b91a6304203cc8652342424c4708bbe80b34684a3b405798da199446d8c8325264a1c53e8a8713aa285c3cc8d0880971c0483d402180aa008488b804a80ab2f1c15080a317362f1c02a8411173e10145d1838108362e5c1ed824d1756117c1118a4914222d3202ac055176e09345d5809f178e026c5d9805704aa2eba02bcbc7013e026c5d98055176e1b942e4824d1756028405288d103e22f2c22f8e6d065a2bd45e78aa3127e0a349b940558b922f1c03c807b00ae01f402a8059013e3c5c84a894d12ae0a745e745c9849a2eac5e3807900f6015c03e805500b2027c78b80a317363efc5d7809b176609545db90950d522f3c47887f311a20a765e18193179509562a3807900f6015c03e805500b2027c78b87d301460294372869d0ee63dc2126c07900f6015c03e805500b2027c78b8bc701462e6c20b824d179e184484a8943176e3efc5d787d30a8e1b94332869d1ea225da126cbc700f201ec02b807d00aa016404f8f1701462e6c12a8bcb049a1aa400681931785093612a8bcb01462e6c5e3824d17861fcc006895924aa1ab402880ca849b01e403d805700fa015402c809f03263c5a04fc5c9178e028c5cd824d176e1aa433c8ba311b6234c5cf825517962444050809f0dc61bbc5d98dd5020a03ac4e28eef17560f74368409f978e028c5cd87ed049a2edc4698b9f0cf22e8c12a8bcb053a12bc5cb809f175d0a765e380a317363a3c7c88bc31756205c22f83dd0539027e04f80a101ae0f843508e790bd509362e48255179624445e387510df2178c12686b10d5a2a7c5cb8baf150217ae5e396c503e1178e12a8bcb178e028c5cd87ed0bc62eac37c800d17862c344768bae8bc7172412a8bcb01462e6c5e380a10cf2234c5d18b9f09360f7422f86f9094d17265e382a1179e2f1c0518b9b0fda172449f813790b604da2e4cbc7179e028c5cd87ed0b92178c7078bae8bc718445e38bcf212a2edc37488ed1785172603e807b00f2016402a805710ca17222ebc945241e3ddc4308bee8b730ddc20a90e08b2b023c03b458587fa03142398dd887cb08f43d1432d8142029439086e922d623e2051cbc701460a864688bca8147028c0f8422388be4d52051c2a1178601e403d805700fa015402c82231e2e1f6405180a50472205c6e190af11350a8603c807b00ae01f402a805904463c5c143809f01420a845d581f111a6026c11c87d517661994377832d175e56f45cb83ed01ae409c86589ed0d3637d433a8d0908022e8a196c07900f6015c03e805500b2088c78b87890faa08e414385790a8e01b4693921300a62e5c557869d083235d45db868501924972150c1f100f201ec02b807d00aa01641118f17050e0e541f4845f26aa29244f787d5204d088e03e807b00f2016402a80570446172214ed2b926a9093634d8bb7001616e2111cbc711a609545e580a3014a09345e188170fbe226c12a8bcb173e09345e182390fbe205c11180a3013e2b3c4f790f121f20a845d583db07be09445d182031ba60f42126c32d049a2e7c12a8bcb04460a1c4ca8d3f04a2089c13e829d0b0a2eac22f83e48b0b09545e58223132a094414e89ed1a562e9c25a9449178e041420089591c36148e803817887cb27c452583e926a90cb61268b9f061e088c4ca8eab044609545e58447132a094414e89ed15da2f1c082929f176509364298b9f04aa2f2c111832d07ca093414e43e5888e028c05089ed13e234ac5258ba71c0a33ac246847117560fa4277432d8446214c5cf825517960cb4128829d13da34ac5d384431a362034701816d02710a7611c80a3013e0a7415083e907da1f845d58bc7172e56f45d7432d8446265212ac8d1178d09361288994844b214c413880d101622e445b8927066e18742f78379003a35f403b890f033a341c61b4223978e1f3c051809f014a07c43f287eb11a208e45e18baf1796205c2a3911d155e))) (q (q (ReplayFast.packedGroup 6 0x2bc8f2948d07da2dbc92a8b5a849b092cb458abd14462aec5318ab515522e2c0e48033007209347df8b730a8e161c468869b171e23c473887f3170d09361ed84052315092e0f88b8a844b100c6dd4223a8c20ce48f641c99716088c5c9822503922e1a112c1f104462e4c46c878911a225644ab8b8f16de2dec47085250cc22d6c8e18b6684471ea401b8039026a24dc84a893f16ee2e3c5bd8b870fa22a2c5788ec91302387a107c8d316c507260c981c8815f02bc5c38b5f1b3a205c0e4c8d1171d02be3c487cf0fe21fcc5b98b5f0472349a051c38b2e05027e0b580c680af133c21f843d002e3eec0b78165199a202c1e2892f1276215417280770396025404b890300ae14bc83340578c063804331401785da0b940b781650b8a01da001c82711a2254c46a8c1b00ae322c0018789013e243c61c86e3194227cc051807300ea0e942f9870f0bfa43fc40588112b0e3204332883f10ae4da4390801705da476c21f964902dd005e62282ef0706005c9d380af2aa5028e4a9882711a2235460d80570006027c48780a3101620449b481c919e2083c80589e308d638020e4c953104e234446a8c1b00ae000c04f80a310164da441f8811191630e44f98ca1121e1e2487f81c906ea10dc4f181910a3a146443a8de9097e10720e4c6650dc63d5c03b8c81033a1c840578c3107024e9c24684a5087e3112057cae71f0231145f4838322dd028e02b88d11916209c4a988d51836000c04f8c3913e6328448786e30f1216cc05190ff277e19940578f5700ee32040ce87210d8a2a3c4ed89d7287a0e049ba8c44815f254c41388d111aa306c02b8003013e243c1ba84370322196ca67851901264da2051c953104e234446a8c1b00ae000c04f890f19e21c34a3e8b57041e1b3c1ba801d1bfe380202bc953104e015c429880b0146243c2f980af202a33c4383865d053502be41388531016254c051890f0be6234402b8c0b1806203463388d5183643fc9df86650f9a01b4113833f17d209f47c0963d0b961874b31829b280a3aaa051c05710a6209c4058c0b00a62344601880d18ce254c46a8c1b08e635f42408483015e17042f790ff117a19941b785090a1601b4177801d17d22adc07f8142800723446338953104e028c48781c900061c2c678870727dd0726468882712a6319c0518c3913e6243c46a8c1b21fe19940e48381070630c462294492c5e12d40ce8fbb0b0a05e495a420f92a6234400191d119e107263718c6719161f4c2a3878913aa4844553869b02f61a743d18c810472092c3878711252a300a051c8d10a8e322c3c488d5183611cc6be8c45015e0e0c87f8665041e028c0e489f306ee27546018aa71dc9083e4688473188a35f405790ff0cca209c46a8c1b0706151c64587890cb232043c9869d187227cc90841c980aa23442398c451afa02bc87f8665104e235460d83830bb2111c64587d30a8e1e245a38b8b0146382465089f3107e42444ea88cf156a2a9c5008c3b0f5e1ec43d18557041e08ec84b917b085210ba04fcd7d104e234432b80571916027c60187f52295015e4298056813f2344051809f1941028e4138c38813f08e404f88d11afa02bc87f866508e631141c1844711b2275450683a701463d2a057c70b0951028e6be865711a211cc6228383088e209c22883ad17d203243579403051d015e4a98056813f254c4688e5d0f12322c64980578fce209c95982248003027c20b88d100f219e40f8801509121fb4102800124aa3e44358895901f2388c2b185550ae615d45c6801d01fe07d4349814b028e1c742c780c900ae4c540518447078a05dc1118455241a31a41468918814707243428cbb1db6483415f405780aa03240d68b8d107e212442387c504da0ac405780dd152233ac223830f00ee176498a805711f22bc457591971502282c3428cbb0d3a31745b986c512fa150453785b680af01545a58b8f1866320c6348edb1966236c1c0869d197a4842000c7ed040a027c33c88d311a201e400a848900a2028c2aa85730aea00740b18001020a1d1402b824d04aa20fc3e2826d2af21b8436d80c70b8e41da12ac0f911a205dc12a8c33190631a4662828d9ac235a212ac0f911a205dc0f8810b08aa088c4c488ed1849093603c88d3013e1fb4102805102c6028c2ba8489003a005433c80010e8a015c07c88d103e204147b781770ae6105c7248d8f0db609b437193ad059a20fc1158223241a095422a824d13122f5a12ad5511b02369a126cf0d08aa2bc45088592844730a464188db094a205c6cf405783f2015a0b1c77b0195000600081f90e76015e354895b27a5000646881f101f2088c4248b8d16164c540948a7d150e35946688a17153a34f406b8163049a236c1c083e10156342402b800123160c0c7af85e6849b37dc619422391a22e3458581f1025229f46b28d5b153a34f40b1891911b64834614416381ae35647fd838100ad04a65c6931529363c4a051c7ed040a027c46880790cf2234c0f880150912347488987c90f86094441f8867003a0af4049869b0d52198c0518b8d01f204a498a8163088e088c34c871d0392526c96341c994fa2a046ad8af1123223e45894163878a543c21f412982ee3dbc0b184552aa230cc0948bea82c705dc5c681c902c603ac5788aeb0d322a046ad871d198a2464462964e81f3) (ReplayFast.packedGroup 6 0x2d84223845502ee2d9c578841718ee23d45368815102e31cc3f9837712b24acc28a84b926d12d9e4688c7716c2119c5b1841701ae2aac54091550d0e2d042908c5d0fee08147df8fdd18de250c4ac8dc301f12d864688c7716c6035c5b083e1184e19e463788f915e22a045a08c5d2e323f744a18959002a064c07c4b6191a231dc06b8b6115e223e25b1c0d7189a0fac22f91a316c32a045088681119a0ea25afc4ab23492ce62998b3896b723646374235846a0e925abc4cb125a18bcabf93bb03a6073c9614b398ade57624f3cf37166212ecb6086270c560ada131c4a913ce098a58ec3e71a011bae84f90ab0dd52c6e6be9370962735f4a534b07812e02542bb801b05092b7608392a095af096c6808f11091a33e400a4861813221849b74ad390ce204a564cac90fbe2dc2564cc010faa322255ec07919290f361e680c695773fd44284ab389a23ca23a1c74309e52a666c6924f2756007254ac6910aea4f4a549c03b19252a46947866e94db0b9c47a4a4d8702557a525c1011bba4f6a422c8452dd128e61548d1313a9288660191a91861283e1718076940f249c8f445e38bc6271a500c45d19c925e65478af115fe1b24362903112f127ee2c383a4817f12841d240a383262ff2019c0330145015602a80be93d7015465a49e380aa420a160c05500660b0205ac03300aa02d24e6c0551951271601980552439268e02a80331635267e01980551f5514fe02a80330a7d266e02a803323b90d8e0198362933300cc02a8d62932f015401989ea90f301540198878877f00cc02a83be85fb015417e49938066015497c46d580aa1b524c4c03300aa4b6a2c8c03300aa16424bec03300aa2b222f4c055006617a23dcc05500661ee2428c055006621424bdc03300aa480a287c03300aa143a1a8c03300aa0d424bcc0551b6925de02a803319b91d0e01980550e8525d602a9432889700cc22543d780aa00cc1eb497180aa00cc913496d80663d4a4b5c055237925a601980552261258e01980552de9253602a8fde926f015486b493380664882498c055006642d2493c03300aa2aca474c03300aa2e22440c0550066335217ac05500660bd2282c05500661412439c055147120ce02a803319a5209601989cc8fb301540198a988f9300cc02a8cc68f5b015401996968f27015401996648efb00cc91541bd80aa00cc0de477780aa4fa23b9c05527cd1d4e01980551ccd1cb601990da8e3700cc8fd47118066015458e452180660154290470f80662ce237ac03300aa3512379c055237d12c6019805509611b4601991788d9f00cc87546bf80aa443232ec0331979195e02a80330ea5185e02a803321b1184602a8033149917ce02a8033213917ae0198f5c853300cc14c41238066048a2f3c03312f1002601980088bc700cc4ba45c9806625b22c9c03300aa42da2c7c03312e1161e01989688b0b00cc02a8cb2895300cc02a89a289430154019899e891300cc02a897c88d700cc02a8998810f00cc02a8086886f01544bd442980aa266a031c05500c50fee02a8996876f015466f43a580aa264a1bec055196d0de620c814886973a3cade80ba866f01540198c0f18d22cbc5fb8c4b077e3092196cc1517fa2eec646430f917a510c1bc42b199161e241588c8a85e722c41a542bd90aa4c246cb89308563311462b8c03144230c2154d58d18890a866508c45191630c43c48f66853b204c313933485371fbc503428f8e3a1cec39b95ff123a00741758e6e815f080435780ae851b07d407f8146849312dc2204039928e48b401c409d813a092212ac0df1d0e051a126c6af0d21081e19b92188393015401986ef0cca205c9a888f515d6282c56e86c8815f02bc83040c392921ce43c040af8cb63bc47289132807324cc00e403380662e2a01bd24f282500d63f7856d0d5e388a019c8d300722dbc0e48b5b006a2d7c1f780af16fe40ac5b987e1006e00cc5b1824d291900d601c81c916b602bc5bf902b16e600dc019803511a619e45b18b6705520e04350854701ae29b44628206807302bc5bf8039205607240288b7304aa234c3f6841702c6234400088f1170e2e3c1db80c300761aa43ee8b7722e62dea12acb5f015e2dfc8158b730fc207245ad88d316c60fb48f2824d93da2aa4125c6a101ae3b9a0e4c0af16fe00e48158b73006e00cc01a85d30d62234c5b38b63070202945af83df0fc2479411c89ed1bda2aa44618d26814b1fb47e0403991a223845c780af16fe00d401c8b87127e25644698b9316de2d8c1268b77014a2d7c33c80c316ce48d446d86e31e7502960578b7f0fca02943f0824a814b25645b788d316c6072401b8033291a02944f6424d83922dec0578b7f006e00cc01a86e90e4239b46cd8af115ea2d9c4f78aa30ba619e45ad804f16be4114a4686330fc23b645b9424b961a2dca107c001018500e60578b7f204a2dcc0e48b7b00724a745c7881703923c745bd41c9a12a255c4a6895b17262e1c5c78b6f102e083c0e48b5e841f02bc5bf80350cf2234c5b3887316c5072666d820e815f1ea45c580af11b226045c940af971607243d480af01362ddc33287890fa61f545b98b5f2e323f5c3568fa91f7e10440f88b670552462c1c09158815f1e240574117925a24aca6b91a0815f2e2c0e4803700665a2c55a8abd1552045c125824d16be)) (q (ReplayFast.packedGroup 6 0x3644fd42658bce0992187cdad1d2a2fda184d5ab0b150b3e2bb862d1015092e2b78fa6839710542ea41c38386072c0a54215859a0c4c167400ba102007c6388bb50015046631382b68017007c84a88f3171a002c626819b18e6205c5788b2d03e1002e626819b18e6205c08c800b17f243c40f8419b98e2002c5fc88d31822066c62683e90472234463b801f127e425463688551af224b410a81771eee4ca42658621184e0c5c1c08bb90fca28346378cd115ad08561f4919c8337007c5da8c708233002c90f8c73003e2fe449f87cf0faa04dc637401f801601ec636801f243e12c4639401f823205dc03d8c6d002a002c5fc8b33033631cc87f895718ee007c62693d10176113c62e88d3182208e41c185a107d236f440a830910f20d343c98b5a803f07c40cd8c7300f631b40058bf9003e31bc3f2850f042a3e445098c5d17be34141f6824a803f04640bb819b21fe31dc22a838300162fe42708c7300f631b400a859d184e100400f8c5d234e0fb45ef86b70b55066e4698c110336420217ac84906a5066e08c8177002a002c5fc887f243e205c877863b02a9046603d8c6d002a002c5fc88d118ee31c44698c1102320bd462683c719b631cc4ab84b10b4220540cd84c9098e4da400e86532a360c3a0cdc2f5189a01ec63688d118ee00544698c1100162fe466d8c730962168440a8957078e046470e8c71062a1e4c0cd807705ca44646758b6902f2216495a419b91a231dc00a82f5189a31c40058bf900f631b44698c1119b631cc4ab84b10b42205408c83c7062a1e4c63788d916aa208441180bb18ba0fa411c8b3302fe066c1db95e9253609fc1e8840717be011437a8a491a5e16142ac85470d42169218ac31515b6122c27ec19b25350bd608c844700162fe44698c110472234463b807b18da256c23782f518e6487c40b8fb907b60fb41ef8bdf184e4fc425a940723d90bd608c847127ea01ec636895b09c2111c4698c1118e2234463b801500162fe443f82f509fa142428c92731f361f94637859d06de09fc9f88c268b3b236411c838107be0e9c5778df510460d8a28cc95b114e49da27ec8290cb212c44ad800b17f2304411c94cf0f2623049b487f103f23c3c28d841916c90bd69fa8829097212dc27e9369067904664698c1111a231dc03d8c6d002a002c5fc859d110e309c1e38119102a0bd42468a1918de1f9410a8f9127d50bd600a88d118ee234c6088887078e167403d8c6d12ae31c408c8e0303fe578c00592df0a320d3445888eb132a31ba08cc01511a231dc4698c11110e0f1c638899702320bd24cbc01511a231dc4698c11110e0f1c03d8c6d0b3a255c638936910a612e40fc8c6f0a320d3447542f591a6167400a88d118ee304444383c700f631b44ab833d069a23ac17a8c6e91d7234c608800b17f2221c61383df0702005446d807b18da167425882390f12096c14f815113d90cf6a6786530cb20cf400e488780f631b42ce84b112ae002c5fc88d3182231c44688c770a4631342d08815110e13242639369003a194c2cc830e910f255c7dd843d087e0b9417588eb0f2609fc1ec81cb26d236e400e47938fca214c45c459d91a630444688c7700f631b40058bf918e6336c626895b0b3a148e2008e1b096a148ca24459d80f631b40058bf911a231dc4698c1118e6336c6268c71002a064c6378817243e08e461383df1f7216742468fbb0f26221c3f58feb1e8a10fc2b585671a7e05bc00e488791a6002c9fc479392b60804978459d91a231dc4698c1100162fe411c801518e6205c90f8c2707be0e040c98c6f00f631b4354877918ba44dc55491428b37205c1ae92ba8a1f002c5fc8239042a1f9462e8f9117be0fb42cd8ed68963002c5fc87e10faa317410a8c6e878f31340058bf91666309c75188db132d0efe423858480f743fc03d40a5a3a6412203dc75100f631dc5c68015184e236c0058bf91666234c0f8838104720f7c1df8973189a1194052887f05ea31bc3c487d502a20d8a17ac959001640ac3f2925527f1029663b8b8d002a002c5fc81f111b6234c03f8c731fb212c462e902b18dd01ee3a8801500162fe44688c77171a470c5ef869f03e2049c5b18c5d08021ab433a8c73204a0f1a005c8d100162dcc637400b80f62e3484a801518ee2ccc0c98c730fe6255c74788d317be304406b800b001a23c462684050a1e309a03dc59d17be01ec7eb8c5d21fe31dc3589611014a2d8203dc59d17be01ec63782f5006a317217ad0ff18ee0bd46398959189a24fc00a807b18de234c6088e6d15e22a045b88c6d0b3a2f7c34e85471d4e19fc35885d31192221a03dc2f518e6256462690ff18ee2dc46368b330f122ddc62e869d1e821f4c411882100f6151c7368af115562a0469382330f252dde17a8c73127e005446c878921fe256463b8b710b3a2f7c35c81f1189a45a4443c661184d0bd687f8c7716e231b42ce8bdf102e2dcc637819300ca005462e8943189a07c45968af11556370c9b382f5110e45a46134b73800231c25b8c8d10b3a2f7c7478c73212a005435b8c770326205c63780a50cf2256c0008c271d4600ec7f8459d8b3a07c25b7d3cb12352d9e426891a96c331cc7b98c6e8b3b2ccc06b8b610d421a7c62e8c6d212a3f744688015189a31dc2878c272e3219e44ab859d18dd2d864688c7716c6) (q (ReplayFast.packedGroup 6 0x1994646878929f6044c0b18ca30d5a07c428c800d18b24d2c69d840d17d5146660281f1072a026c08c8c831f3e2e3400f8665191a1e24a7d811302c6328cafe851913ae45bc57f8beb192a2474ade89a1080e499228cc1f1047232343ea809b0232320c7cf8b8d003e1994a7d8ca31696146453e8a831ab634a45058d050116247436491e1037215043dc4519823252041c0840da38630ca089c1630232328c64d840d190640ac646809b1c8a044c28c87d1003e2e3457f8c0511a6552c555907923c114664698c1d0a3230cc1c081191946236c2068c83191a026c7228789003e2bfc2a8c66513ad14664698c1d023210346418e4b0cf2007c5c68e45238619946799480881b058c3568c9b0232328c048801f0cca10341438fdd11a6316460e8519076a19e420294fb191a20c43db8beb01ae0fac2a88383188e462455245518fa21e2452789d5156a2bf45068c491f3239845f983bd04c514660b1840d11a630747ee8c590232024400f8665194630cc4d0838107ba14643bc8c8c8a33328c61988db0f124214754440d8232058c048801f0cca326c6518c0511a6486c60e840d1866236c1c084ef191a4a9c3c48d9489df40ac0b1440d82c640ac1da81630232234c60e954b1936486c6028091003e19943a886ad0af2328c5a594fb191a4a9c0aa878904b22aa40e08fef02fa086c2a083130b2231644ad85ab081a0fb45f542598f122ad45668afd1892096448c891b0e5626642508f9506ba29d4810440d8232007c3328df521220ebc62384470a450e5e000807e86f3478433d859084af05bc21f41bd97e60cd42c24163837a058c203825700a61ac408090bf1956433c1ea9595273d095e0de8163080e04641bc801f18d20e5c12b86b710610e5e0b181bd02323a3c8e1416382320de400f8665037a3b6c6348ca316962fac02886a111a63074a41806d01ae1a0c53e8a83150e34a468289870cf253ec646859d19ae1e243e98ccf070a0e1c115823b07320e5c623840d04a23e6470f87b11936155c42681630b9225f462c8a0503ba127c1b084ee881b10141e882c727e212341a684f118b10de664a8c69023206f47258c050fc2234caa5810502ee30741c1809b1db6328c1bc8c592a9a0fa42248b6d2446284c5178a491a0a10b4837911d05a6326c40a922886f30de420681bd0802026c472872f0f6e490c3488dd31f7a0f42206c1bd0d5227a21bcc09b037a392c46985d31f9906f60de86b10b01095e2068c9a837b06f412b85a11809095e0de85810232328c6198edb18d22d2c14387e100a61ff41c083df04720de428c8105003e154462c89a12782320c64a85a519360d744bb8257209e1cac394845b08ba44dc2c28aa904360eda2d2c9570fca2654128823907be0e0408c8ca31e22286c50f8aa913e2447464a829f102a0d343c94551837a160420c855112b21f94478455182321464082801f18661604634828700a61ff411c83df070206f465188db19361544128840d08320e0492e82010192052c1d580eb1f91154664d8119003e31a4206895b083208e414380530232328c92e82010192052c1d58a0d1ab62d4454a45198ffa0a1c0de85810232328c61988db02ee146462c841902ee0e542a8918111e1146611c83df18d21f8408c8ca311b63b6c2248b6d2446283464a8a4919a241bc5de8c9b04a227f21bcc23907be0e0408c8ca311b6232433291410f4631dc50d8ab1020a285c0bb83ab16da0fc40648c5901d60de20f6c51903d910366418b8d179210320decc331db604646518c8d0136007c33285a5180a07c412d878911b60f7ca1d81bc8b4b31a42d2869d1906046404d801f0cca32343c48581194630cc46d841b1d1e326c95381f10702275c5278aff156a3aa4574895b04021554a4b86910e3a1cdc491801d091a55c22d2c5811866169460281f10232026c00f8665191a1e2465188db1db631a45a583810b3a293cb7089d5156a2e343768aa71d1e335c64d823b04662ba42ab83128b4b046404d801f0cca32343c48ca31866236c76d828704b6234c60e94ad07be50ea12bc84904ae3b3a2c0cc3317d631a435081191946236c76d858103e2035c1c0859d0b43000464a459d8232323404d8789003e19948c3458198d2234c6029261183915be6a0856e8afb1df43d1456f89425a8228cc46b13a5143e321806314f514268678cab0e3a15548c88918896318ac1ea81d5179910366418b8d1f3e3b4a048c0910135046608c8924862f23743e88ab5159a38846ae903b0b92429a08ccabd02320c5c64a8865081a04d443287c50f8615ac2b39335078f0cfc912431782321fac492411982324c9c08c8317026e323462c893f18d2425468b922d125a30648d08ab3067630ccae387f3180a3a342be87fc86a736343e28f7d2b8e0abc7d94137927e1f9409b41198962323464d8c6902321f7484a8c8317d61a8c8618135171a428c76d8a8314c2448c1e34119993631a484a8c83026a0d4c62c8943171a1a742588c8d21462a0c5308d69192a155443588651662029c08c952089631ea44924353924a0d4c1e3cabd18090d4e634909519061a7409a8b8d1936430c14387e306a61d8438e85d321463b6c5418f2314c23d349488581192a205441f85551d5a3f148b6947086a72a7c54090a2862f2ed464a43158a8e35c48a1431381a2) (ReplayFast.packedGroup 6 0x1b243b188f511f2032c0d7830729c6247419a84e516561c6a142cc25266e312a065c7a9002a1be454580cb0e42199446d8ff3266e1d4c6258a7d1ee1042e37c8afd15da068c085800a8197234c06541a391f2041446995b882171be457e8aed11f22bfc5408f711896117c0f840f98ec607a405a40cb981239b4611405f9ab6282c931400d8156003481580f90136002c33286f900be2ff46158be303e201f61f382392949017e055800d205603e446987890d5a02ac006902b00fa21fc00a809b00161c8433294e30af21be402f84e10cea07c41ed80cb16462fc4b278bd70faa29cc53e8d6515021a7c5a78d5b153a3e348a383351049032e3c486f90702293c9ad916f10462f4c11c836280bf1be402f80ca81f301f443f80150136002c390866529c623cc37c95bd11a60cb427180f9109a212c085802316562c8c47f8b1e82171e2437c872109c61994085891d051605c494f8af113ae0e045f88c230faa268a0b8c78908be11946118bf507020f7c11c8a4f06c5042e39086650df22bf45768a3311ea4a7c2ad86c9060e111c0a78185087e19bc1db84dd035a161207cc721057e24642238afd14661b240a7843f0cde46b426e407d802a026c005872129c623cc469889d00fa02b405181931676072203ec8f30dba0e0433294e30df2361c5ba869f01ae45bc1348799250d003605580150216041400587210cca07c41ca86f90d5a05c4a71807d15fe2bf45408aed146646dc73688f514da4a7c3628815088e16cc94b80f9001a314461187892ddd03e63fb88f3152e267420d804d061a492c142407d82e2538c35680ab002a042c082800b0e4219940f883950fee246441f81a32cee0bfcb2d841701f201f4420961d009a2a2c71291b285ff005439086ad29c6068c48c883f123a0e543fb800d2bd61e2402f841b009a01f4b0e405f8cca1be402f8bdb257e308a0d1d5ff001a5792085c1f1072a02ac00a81770206291c57e810b0e4201ec815809a82171ab40bb80152062042c006903f006a3362085c01520564022065c72117aa30246068e0b1d61017e1ca86f91cda017c49040ab819631fc40b80ab11e6042c04d8c7b1782002c9ac87890fa219940d18c2911ba0bfc4698943182623bc5fd86ad1f510bfe46e80cb18fe1f443c48817015615e459b8c4f11ea4c0c9ad8af115e615042a4838b071a00cc5558ec91e46161c53c903b13ba190c6a3889b06b62bea0d1d35911a6032c63f88170156304c17f8af1198623f4627845503450bfe6098aab142236745fd971926e6250c8b491a11c663fb2178c789102e29f45418a8113aa34145788dc3073223f20d1c0a702ed042e81580aa819702ac35687f103e22c3404d8c7b0f12002c33280cb17c2042c614838111ba0ae44ea845f141a313c68489591f52340a085c8d301561fc43568b0d0136002c33280cb1a222f849ac81f110fe2cdc0858959189e117c1f58e6d2e122bc457b8385070e2a0450889870d0a3dec5908541047214840cdc58709f5042e05587f10d5a2c3404d935918f607c459b971911e22fec20087d51346313a065c7f10d5a2c3463d81f12b7a313c0658c29080e470c49f88f08197117c3c48b3711ba24c44a58c8517f624fcb0840ab834602ac06589590216026c3f292548217042c00a81a30196256465d80ab18be002c9ac86650d62434492a800d03e230a43f28bfb11b637441c08c7b27aa08e417f8789033e15fc594410b98fa2ed40d140cb98fa068c63f80cb001613bc5da8c84819702ac0828177026a005404d85630ba6234c7a38c28815707c40288b0b17c2068c62f83950216103400a82f10336026c08281770c8e115408189b7143602ac614867901962fec464962681570e540cd81050c8e05dc06b84e111b60f84055926707e212948358a0d04a228ac2988f9317f638e40c091e303de270c4e742f183460bc4085440d8346042c09a800b05e31994065410b98fe103408540a7814e250c200843b27e2386c31793068217042c63f839517c2317c00a84ef05e2002c08281770c8e040c50d8afd0a3230a433c949e8a330f84252926711b6473c4e2410b97c2035c46288cd0cca002c09a809b020a00540bb815508aa19e4085854d1851032e0288be118be032ca4f41a3966e313c4698c130a322f845858d11034600542c0810502ee3fb44748a15118a35d465d86828b0352e400541a3826a068a28cc8d31826146463f8581127e04dc35896110b7e00440bb8e910206286a2c0c0150d6216048e18c288b03234c6098c4f166e236c24d838107ba198443c87992009068e0d1800a8a33313c43f88f31826336c6618bfb15e22aac28c8c7d00022f0228ccc5f18fa336c7388bfb00f231ea277c8d312221bbc43f8c5f11e6304c5e08fd917f6000463e42f198be026c0058b0b05e1103609a8c6d0cca2c2c9ac8f4918bd0bc633286ef1e91082e22c85f2833f2374b7041638dca3a147b84119833e082a00fc8d1003d044e67e8bf6803f13bc0b181130fe232343c4840d0696196c3598beb11a607c406b801f001a27a45468c052a9630cc2aa8b94803f1034089816312ae07c435987f111e20d2c5f5865b0232026c00f8665191a1e24a7d8c590176101461989a107020ae452784491436311c73f80eb05e23a0c00e8ac52c563252206c09b0232320c7cf8b8d003e)))))) (q (q (q (q (ReplayFast.packedGroup 6 0x468460c8117125a0d04adc8815102623f42d990de8253003409a800b0cca02ac37c89d715e200440bb845511fa24fc40a82e700f3215408b405991ba199437c8a8b102e1f443dd8af115e64d6c98182131d923c8c294838d0a82152400485c9207629bc2c287230b6e473201dc059001a04d40058665015600ec3f6807905ce40ac0948271026e234c0df412982520164006803b2056014403c82e70fda04d400586650156216c4388d210f820c3ca0d8411037d0c3e4a184c5259d04a6006803b205601e41738059026a002c33280ab0252216c4378871003a024c46981bf12864b3a0dfd03d0df223cc209942b0cfd04a601d87ed00b202ac006902b00f20b9c09a800b11e61be41388137082629b41938c868077003409a803b1286384c0bb8bb500b202ac815903d11a62cd201dc00d00b240ac09b8135001602ac0df9093007604a20dfc00d00b240ac09b81350016199405586f911a607c482d88ed05b904a647986f905ce38dc536841315e6321c791830e80b301643f586b9161901660f888d3037e003409a800b01561ac49678faf00b204dc4a188df10e243149cd8d3f015a38dca6c871d266a3d1409482e706cd06fe006813501561be481586b100b2026404a887109860d141a08d19026e512c99a80ad0fda00ec5368f9d0f9e0b9c18740a7814e00340df82ffa70246820dfc00d014e06e60df81b9126906fe43788710e8e00720dcce191565068e38887a082531be47798ed28207260400640f988be314407c88170f120e649ad40f998aa1eec62840a78206003409a800b0cca02ac37c88f303e2260409488e10d5a3db4a4d8f6305ce29f44ea838302ee029c07c8412825307c4006813501561be447981a30372580c348855513ea24fc9b9812915062a045308af11cda45120dcc1b9001a068c08481f1026a002c479874b23421a3c559957f07a209bc19f90e9009e3d1494c88df253e06fc5788a81025106e600681a303e204d405586f911e6238c473840128020f2c7b6892f05ce1d2c8d0868f2afe06fc209812883471a4c3a5874d156628d49ec4103801a101c3588101219e42fc1ea874b1e7103e649f8b57087501ee37c8aff15fa2c0c5408aa3135203e2006c1a3001a0ed405580150df207c403d8177020a002c332872102060bfc1b183531ab6282c48e81b912310d8e39086650df239b422f8af115d60afc5408d5b14160cd45f986c50d92184c2c289c314a2032c2ee868486a729f48e1947e85ff05dc082800b0cca0ed427089590a46111c94f82bf15d6356c505891d03730cd436286c90372184c4cc410380f605dc082800b03e2068c00680ab002a1be446c810306c614948db8c51150225645788eb90a45040e00691c3020508163f087b28207068c3f2807b02ee0414005866503e2003405586f91532081408484c929360f4c54088e308022bc41a9885314d901ee0f881a310fe003405586f902063cfc57e8af115d62a0403d8e7305fe0d8c3f28397040a526a1cbd1c300190d8e00a88d923862f8a17fc1f10706234c00a807f24ae2754725800b0e421e243a9407b91a601ea0d1c00d0156234c0d1817705fe01ee462866500fe392c03d42ff815600341b18af1150207c437c88f31ce6470c2068d86834702ac006836315d6282c5788a81002a23cc46981f105fe0ed437c8421020a002c87a86650e4246dc36286c90b660e5c20b81a3123a246419a81b9107e211c5be899909c2387220bc0ab001a0d8c08286f915e22a0446981f12386005446c800b0cca46cc206d02b29350e5e00a810500161c84364814f03e2234c931944911b20e5c2d191c3236619e45e94397a3862f6a1b1c01511a607c417f86f911f23cfc2238177020a002c33291b50bf243d4839926285ff1be457f8afd15022bb40818177020a26ec87a428b981e035c5ee4285902e51ba085c8d92165032e059818302bd003600680ab002a1be4065810b00161994390828529c60a2c5918c2518560d6c34e87891e821f4c53e8a811f1a3cbc41088231ab6282c1db891d066a1b240dc8584851702ac00a87210cca138437c828b15fe2bf45408aed146623d447c86c50d92177c0c283071ee22cbc63084290f1228ec4eb8f67070211a2145c0ab002a1c8433286f9123220fc1458a7d1502282c57886c511ea4c74536428b802a02ac3908919107e199437c828b05fe2a3c578932085ff02ac37c86651ee231843c489d7070207c2145cf7118c50a1605580150216002c39086650196003437c87a9050a21fc1458af115d62a046ad835b11b60bfa1adcf7118490a2e4ac87e511ea29b440a800110a6265445b93b723e609f4113880e850b1ea400a87210cca23cc37c920d050a0a2c5458c87185e29f417fcff30ea50a2e00a872111e6483437c81a315e22bd45408aa3190e3b4c59781c900022fda142caff15fa2a045768a8b190d068e01d8ef714d9042e469809b0196003405588f3041e04140bb809b002a01fc90694dd0fca421a065c00d01561be4065807b03462bdc5768987021604147778177002a3094625838926c62f74358913707ba234c607410b81561be400680cb00f6068c5788a810d3a3a9c08541af82c2270c2c2410b81560034065807b020a05dc04d88d3072e3f92065c10b002a1be43328721050a1a747b88a7d1aca2a045058a9d15e2) (ReplayFast.packedGroup 6 0x3442bd878b047620c429f83131856281431e80a703ee226a000c00d212a0054048800b00d63a3c056881724d22bb435b81f1000219e43f68f91015730b40538c5280d701ac048800b00fa23cc0069095002a02ac05d80d3250e1a8407c930b0002318a07cc0910016003494386a10d361bbc0f8807d12ae1dec3f98c4b11e20fac202876e81a7024400586ef0cca07c403e800d102e034c5788a8114222d043428c650f3a1dec7bd8c4a81a70b9c00088170122002c377866503e201f400688f916d6034c2a38c4b0ef63192069d095002a03e43bd8c4b18a21a8446c80d281f317e46328c890d42034e3e987891eb20e64b7040bb815601ac048800b0dde19940f8807d001a37f43428a8115e22dac9348bdb102e1dec5f340ab80d60244005866503e201f40069095002a0a2c06b8547015649a457880bb0a02236c46c8bd70cf22f8a05dc78917ca00045f140ab80fa0a2c2a381f101a2035c06c802300d6024400586ef0cca003484a801505ce205c411882100022f9c1d28be30ef61df446c87d317b64bbc05d406b83e201f40069095002a040c00586650dde034c5478af1265a0eec786926914da205440b882105ba255c07c8b7529ba4ff41c08117162e2f4c1d282391382044c0688b090efa16cc03580aa8227044c1d5411781ae044c76b82390f321e745fb86a12421044e5068a1513aa35d43cb868481a72aac5408a1100b2044c11c811701ae0fb434283bd075e4594069846512f5045e11c805917ba37f43f0911d0d0a349c9738120820707c403e810502ee0e0c22a811715e22aac5088103162e2f745e98dfd0fc208e488e8d2725ce0eb4090c82310421e341894103822e040c5784117820a05dc04d81f1001a425400a90ef01122a2440a82e712ae1f94610410383e204140bb84550706026c03e800d212a00545408a111df611445ba948b02262314354918113d103e600586ef0cca01f47868e6d253e05dc2238523279902ee5788b6a8157537499693fd0702275c4ea89cb119e2bfc5538a7d1572288c93681131c6a50746a886171da90246107809a80fb003403e80bb012202ac00540bb8fe2196c1a58fdd2412013c39b873b017644ea03ec07d02ee003484a801511a6024400580f91fba40ac0f88455253e05545448af101462aac3ef828481f30034048800b212a234c03e8177002a56e494f8af1142207c407c815511b240acae440f980fa05dc0f88383001a024400588f3212a1acc46995b9002a4a7c5758d5b15e2284457680f9133a2d3454b80a7083620c436e40f982ee0e0c84a80151b5600d433c871d1eea411a03ec10500160034359807d0696196c4ab87f1231202ac7d49209009e1cec8f380bb827a00742ff8dd6815700344ab902b212a02aca7186b30fe223c41ed81f1069621fc46986ef0cca15e400a875101760a1c07c8c5118462cac5ed83810f12035c15c89d5149e11942338a7d141a26d450d86852d46499c2a48521076e008407689cf03de048207cc6ef0cca39b422f8af115ee2bb45408a11130e029c02c8bd70af6035c7bd93dd0d0a2c842908541033502ae35987f112ae23c4b8c8401017501f6479800d11a6041400586ef0d66425400a807d1fba40ac44e899d1cda2bb48c480a70dba1edc55240a78702126c1ee913680fb0034359902503e2041400586ef11e6003484a801500fa26748648b4318022b244d1407d801a1acc8c481f1020a002c377866511e6425400a895b014e02ac36e94e3070201f405183df020603e420c81171c9247e421f844305ca4af208bc10500161bbc332800d212a00543498e830e3a0a3c00e8afd096e0bac9c740f992b61acc84a88f128d203e4741801c8207111c78140f9a8d2405c00e8b911bfd02ae20084b50a460f4c1e8847102f257a494d827e814f00344ad81f1020a002c3778665212a029c20084b50a460f4c1e8846f08e205e4222833f1e11029e7b182e711e62cfc36e407d870232240568be7180208e43c48db31a11016601380230d0900ee3c480588023181c3098e14801b234c01d800d130202ac00681350016029c01d81f10022040c4a186650df201f46158b3b191231441c08a8b11da205c07c8cdb07ba23fc77681bf15e22bd4630897317fa032406c80d117c61e343c58aab143a2a8c3ca823b21ee14fc18981d9022e44f203ec0ab001a04d400580a7007607c400881031286199437c878900fa09c43fb86ad037e0e041c390b9185e1eec17893030456593c290841b009a05fcb0e8ab7242906fe00681350016199405586f922de4d6c40b8de6822f26bc38f87230b0a03cc6f24103802207c4053800d026a002c0558103022e06fc138c6650df21e241388af1151630bc6328381211509c63328a8113ae0e041ad41bf822e07c40088103001a04d4005866501561be49b9871d23421e249ab817718325a6c266834314da1114575814f0253282c16b407d814e003409a800b0cca02ac37c8129185e02b4600807d17cd04a63c488170f7629349ad411783e20044081803b014e003409a800b0cca02ac37c8c2b19120e0454588ed102e2bc4630935b15023d8c8d98bb51fae422462841038076040a008c1f10076029c00681350016199405586f9022e00444c08128826f3ddc91691a110f900460088f6e822f24fc09a800b1ec62ed46bc88550e3a)) (q (ReplayFast.packedGroup 6 0xbc60008855026a11c417887891916343409b88ad080f101c93a4471826a199400542f188e200047018855026a343409b82f1115a344c6c6840727c511c60008079193e04d4005881506ae32047e58aeb14162bc454090691052380c42a935b026e22cc1788c310702306c947846b126a4b6423888070c6215a407c44718886053c9c886cc88d746844948fda85e34b2417884fd23410d66000803918ad01e6413893900f10d0609a8f3703aa1cfc5e683411d5a0d64299933486af21544a294cc854b000461882a518ad093e0d5824e857b000401c8c5710aa04d40058c6719023db449c8c9f20d20af49648c45089e23e43328af115020c7c33f42bd80023db449c8c9f076a00e462b8911168e1c748d0892914960c8490b8c031836121447c8ef507d211c457881e703c2291c54e8a11218e1d8431a84a108d60e9451f90bd09660d5a14ec001057a320414e869d18cd0a7634d8855026a040434a85690aca2acc49a83d923420cfc14e448b8002306c1c1893910aa4ac464f82bd18ae32047768be8857b251415e4471800204d457680851882175c83488f884ff09fc406446f81ba031a0bcc001166205e47e2445faa7a5c02228c573167111060ea81d10dc2404c063443b8002327a20dc9070cf90e2617584c71ff90d4e0008c92864b0e248e0428985120c921a5c35306951066260892f05fe0f441a391a085ff24ac94c91a083730bfc0dc4417826a002a0f6ca4915fe494c27b8dc917e607b220ac5550b05104e3928f2e882345f438d440d878e204a203c2eb005a04e41ac4405878e51c422044018c5e188c3bf41a98352122a0dec8d913ca06f21efc38302b6275ca1743dd924e0f7427c96f708b602fa1e6d24b102220344bf862902810f2e89083a48783111c9f984f90bb2079c1d24235876e4c120b7c49d14621d8c8a384e9094208d414f413f8202433c34c85731f0e42fc1ec84d9027e0f340b78fbc875f485c55981010e963c921d6c56900390e6607589bc860f3594554867f0d0e232433480db135a10dc18183070f490e5e8b081a1009213b41534367a8f2202a1b0c3870b1d0d6e25d8fc486a745dc8d0434b927a45dc70893a2866f09cc811832d9ba639d2193c93d264a4bdc593430f913e3a1a034c37d00d100e64a380392342218c8ae4039928e467c01c42f19e0a4b2417591a085bb042434c428f808e17244c6428b891246aa142c23926450a0e1c4844f1ef2418c21682511629093eb47824e84ff202c00bc2eb05ca005c00e85c126c21652138c5fb24f9099e4aa890f0f0607fc6664247896e4aa2107c81d017d07c641083b683df408c74f9467249106fe4a4916728623304437801c835f473c250896a834b0e7c47b419b86ee4e5a0bcc73f12cd05de94584a882e3063c439400b801631d20a2c449070629245238a11145a0ea421694ff065e06ec0598183035d04f6501836082470d5400f412190a622ea08bc2eb0039007e0438a408003000400f41138a921504554859102fa0c4a082ca9f15e22bfc7c6876111ea23e409185e50eed040e881945a81f33dc463340d39a86216c6d287c70c562aca061c261092e0f0205dc6530cb225745c2847d1a6a071c0ff8bcd19c1028e35380a281571aac10080c2814715b43f38e9d1f6e041c34a40a190da468204dc0871411024656080fc80fb105480f406b87ea19643298dd31991016646c8bf313ca1282000c8d30001005603a8ec0801b20346b388bc8003003402c895710fe01f4000805300d607c484a80150b12024404d800b01460404a7180a10832497405580ad803a194c39b963281570804080836f272e146c82081a505060d04114801980323a1a051c0910136002c006806b0b12016443f807d0002014c35b81f1212a005434987371ed2538c6f580a18dde199471a88f3065a0cdc3c4854702e24bbc8694091801a01ac2c4805912ae01f400080530d6e07c447987e51b1a493c7c888f11d76346400e87c507b636fc72093b70d261db440a814501923714133817680b3003403586b703e2425400a80ad00b202442c480f9003a028420c88e71f6e346469f8f45102e02ec0558e531c764cd2050c00d00d6162402c80f9003a024403e800100a61adc0f8909511e6028c05080d305a60cfc1a1810306d205246ea8dc5001605dc77786ef1631040e006806b0b12016407c801d01a60cfc000824711e601f405195f72b3e56e417380aa81f31cdc5c040d383e202847a288f3001a01f4035800100b2028c04886b7212a005405d80d3102a203417340d3801a425400a88f300fa07c403586b70002016404880a30176028447b8af7130e02ac99d81771dde055446d8e308157003484a88f715da024403586b703e202ac00a40bb90d202eca7840a191e6003403e806b000201640518091015a014c35b81f1212a0054aca8ec5250a524426b84dd289604141a080a1266a02ee57680aa8147014c35b895b0402525c92e8a9502963f5439b868f003a572c0518f01179a1f32051c95b0d6e11142c6409180d6003435b8a7080b301ac056800103e201f4479800d212a005404d80a3261643940054001801a01ac35b81f100fa23cc84a8015050e0244747841b001602b433286ef0326205c9348af115e62bac5768aab15023c8c6ad805900024c2c2a387dd0d0a4ee4977914301b2) (ReplayFast.packedGroup 6 0x125464f84e11b621b846c286db0b8e42ec03b80e1013e363c7438107003a30c415284d7050505be0008c9f188a113c0258187092a3204390800b0e3a138460d807f2a06253c32b814f17d23f443708d85044a49bc08391692c5903f610481a901fa06cc0b78f7e83532e847cd82ed0b3205b42219233224d05be07e81b3217606a40b7420981222b0485d81b30dc2171cb4a928f02dd06ce0b6845f01cd05be6d8866f1b0a110400e41398002320402581870e42002c38e8c9f0df22d1c7368db711f2306c620846101222b0485d855b0f5a0c8420d801d026b0dfc0b981b308810306000804b030e1c84005871d0df2231c4f9950d122a214c88a8c671d4e29f45408a2b15e245c473688f51882306c40a867d158209fcb5b964080f7000437c804b00f627cc88a8c67018223e45788a811d4d0306000804b2a1a27cc9378c03222a319c42988c30df213842278c410a8e1f847538a831aca341454e879f0ec22054319802d001901ee00086f90096061c43f9389188201ec6c48a311232247419a9677186220fc2468135010e04dc2c289ff158e213c06080610bb20b6c09c844727ca002c33280928273000437c8b4711f23bd45788aeb15ea07a45408aa317d217849ef92170cfe300c60d822d0da103060008d89186224742468335146203045a383a508c223e477a8af115ea07a427389ef15462fa43b0810127be485c2b783d91806306c3ed825102dd04d68a38a9d15da23d447c8815026901ee00086f90096061c9c48c4101822d1c43f8aff15fa2c0c03d8aab150227bc5768aa3001639b447a88f91d621d8c3b08c1b102a11845f481d909d618cc2f28ac1076e0c1c4c68a770f3a14dc3cd831f072e228cb5786af195e300c46080df0586403a09bca31066a128209ac27f1bbd03e636286cd03764e72060c46303ce3bd2049c821282a473454e85db0ec101e68f88cb10845012e0008093044e01e41ab8359026a002c43f8c9f20d2030409b8f6d01f23114245804b053a0af209bc00109c2121447c8af11836322c3c48d1318620e042a840f981262154964838923410306000813506ae01e464f90691902024c1138359001621fc0608c451b6e2bc454080f90002327c834804b800215e46408c451b6e2bd45518af115022bac6458789168e13843328a3922d255545f48c17009619fc94981e91d62150406a80cd03421da438f8a75046a12842c382d5071e08c412e89a481830004049813906b2138403c835710aa04d45d08d0d043a04dc38e893525924b641788c670ad2194444f824d0d321c4c3188209018256b42e08077251e06aa178c00110aa04dc38e92c91862089c1ca813506ae01e464f9069191632045a38093050e0d6400582f108c61184332806510420d3a178c2f111f104de000885500f20d5c1ac8139193e04d48348137049e4b2461882271a2624d496c83951916024c143800b10fe0c2c47c88f523e2118c4108001168e0fec3028789190219941a78c67046a15a467d876112662a7a1a7c7890fa61a740cf8e3d071625d2185c001026a41a4640800b15e22bd45408aa31ee23ac46338be9049b15a4126424f826a002c8d0846b05d633bc223880f029e23e42d991c70d95024e42a8093049e4cec000835719020004127813510aa0d5c03c8359044e24d438e830b069e101c90b8c9f188a36dc57a8aa30989101e0008c1b0002138421d95bb15e228447aa8c44869f0d5c03c813517190c2e0008c9f20d200046228c032b8a516a127c0930272535a049c001044e21548d089350126093c00e81d10616165c3ff42b18002344c158430b90aa024c09c835909c204d418593bf00ea17bc9b7430b90aa04e4405424f8002089c09c835909c221542b486250c3e1ffc40788bb06162182049c855234224d4127809325b204e41ac84e110aa202c2cc8406812721548d0893506b213840498855126a01e41ab8359026a002c1a78698880f1874430434f891a101a127c00110aa468449a848d1256089c09c807906ae0d642708135001622d43ff824f17420d3c2cb8407820200046018be907de12ca1a7d1a1126a024e04984d4849f00043ff91a1126a123427081350b2e1a4404986af041200745c687130c62172c08395ad018213540008fd30b9617046408c9f17d207a42538447049d089e09c8855026a089c5d0802d1a1a4684a138407259248ec7564227827205a442a880d026a0d3c755833f044e01d49df91130fd209f4238d1a125a624d21a7c00100f20d5c1ac81350016378c6408c9f188a41a46338db705e34c445784139826a20ac178834f212622b409c89951d56346a1a7c00105e2205403c835706b204d4005834f193e322c238878915d613643328a3889b300041788c45105620a440a835909c20d5c42a84d9053a306c15e8f0722d2300a276c56915660f62272c00111ad13660808f6d026a485c5cc89291d56204c9df8698869f000403c8c9f000204d4005835706b2205417884e309b2380c0bf887f08e21ba45788af515ee2a045518987168e31146458be9089e07a427a95550ec61da43328065182e012c38f81a1046a29d41a784a089c7000464044d98002123403c8815193e215449a871d026a002c3749415153a131600083591d622fa2261c00101c2235a259c0011902327c62293ff17d111c698d8fcb1879))) (q (q (ReplayFast.packedGroup 6 0x5cc2ee85fe8d73194c2ed878283132a040c486848d6f11f432c96328d671a64359869087c30f840b046b38d5603ac0b083e1078514fe0a785fe85ff24f478a84c105fe14fca3046b189c63ac411846ad8d8a42ac3b142939fd60a4c084854c84f709ec33f430fa19e1a4c923830e820b1c8408246a9918e23343909237123104a60948a7c8d431a6c86745958df603642ca86848cfb04fc08095590c8d19e6462820506b119de0b9843e8ceb035c1f5912d1dae0ef41d2879d0d9e1a0a330c4e308461a7471581a8824b138c0b0846101d6049232bc25d0b0a117c1db82332375191e2ef85c70039191633286e51b5e3ac231dc10908c108165ac8283040a456c0d4463589c608c41488b6d0c5b05845ac82828207089425284210462040c2c0462ba3ea089426293308c531cb41fd462583ce078405f4029a3ea0d5c1618029050511c60668562872f15a434c42e9956621bc96b4169a3ea23540b4427b99c63ac20b4c16905ce32520b4c81523ea2194406816904f61344174945082d305a4432804b11aa46841cb4169902a21940b4946d003a189423887cc8683219449d945d06822cc22e4c4a10da915762ae8a5514b217243c884888c4f1bbc3328aed14664c82276c4ed0d29188e33291fd253d0f8e11283e3050518863f38c428bcb09e462143659126179444c434589fe0072089cb99068a485a013c027022507de0fb836480b7017402d41b18faa06c207cc8cd01f109fe5d0827e81a724e406946178d7a1c62304c6bd0e29181e35e8f3c8ba31af42e8400b8dbe002a2ffc6db001517e6abc800a81cf039c005416b82d6002a2f4c70d0015179e369800a82cf059c005416d82da002a0b9c17300151786385800a8bbf1d1400545dd8e6a002a2edc7310015175e397800a8bab1c2400545d38e0e002a2e7c705001517362e6800a8b8f1d0400545c18b9e002a2dfc5c70015006e00d85731fd516ae43f809e85fb1f4483c40938dfa024a02dc05b05f9169646e8d948363001c0d845a3881e21da2d0c9711ad516763f092128b2f199467a4595804e17a2002c6ef000916462ad88808417115c105458d92ba19da2c4c8d916a9160e0398dcc8b030d8c81b40c391ba030a189c0751625008e01183128aff236461d457b8fea2b62155c7ef0555158e013897a804b00944ba44bd897a4bca126c74b0499019e46d80668aa3236c5de454d87ea59c229fc347284514ce2048ae28a631aac41845258dca3dc227fc6a72311005e1768016838f071c27f4215809a1fbc10a45238dae002a28cc6d900151406370800a89fb13241e944fbac72002a10ac2731cae08549688f9689df4714899826f0202100c1ea44eb843a138c09c922f0351085e0c381391082097415082750cce1b445028a550aba182458740b9a6ee131462084e323ea08c41128f8f0892366c7688afd160a28b44c38307085a280427880b905ee085c6ab44dd843a061c09c8d4d094a3cb226cc6f911d913567438ce888df3a1c2374103889255aa000c001020513160008fd089670004510448b80023f1a242c001147111ae00089e685530004154446180023d9222fc00113d50a8600082a0888300048174431800248c2217c0011f610ab600082ac82f700040bd44238002555220fc0011f490c7e000831e883b000468a441b80022c92203c00128b50e5e000940a87130004689437f800254521b1c00129bd0d66000950c86af0004a60434f800227ca185c00129950c1e000950285e30004a8242d580022f4215ac00105690b0e0009182857b000472e429d8002107a141c001180509760008b468463000462b422d80022592113c001083908960008c30843b000464c42098002257a0d9c00112cd06a60008c6682df000435d416180022fa209cc001191504d600087f881fb000440040e180021fea060c0010ffd027e0008ca681230bec25e876680f70004270804b10fe320464f81870df201ec34d95550d3a319c88a89f319160244622902f271212542278db70c32213438e875b0e4e2bc45758af70942433c50e8a2b130e280c154945b09ea4e0c21640918002320403d869d18ce4454645804b13e6555434d8c9f0df2061c270809100161994390809f01822bf45768a3311f21b24223814f087e0f14337874f09ba18ac65540c180023204005872108424cdc48e8c31091a485c1b18c1a813f00040c3809f266e453a04fc001030e1c8433284210df22d1c2708aff15fa2bb451988f9265e1b2422384610ab61e240a7843f074a275c33789c1017a433c0af81ad09b902460008c81193e1be402581870122121447c8aeb1ab6027c86780fd2a2a39ea04fc71d120e4a24b3b891d05d6039c6e040919582024494480e701be3242048cac101fa02449b490bb026901ee0008c81193e1be4025818709c2258403d871d0e42002c060809f107e4da4817837f02e6123437086db20ba171c40490bb0c8a121204fc001009613844b08c81193e01ec06081870e42002c39387250e3a1be45a3813915e22bac57b8a8114222874515898701fa31148178495089e05bc070814f1b621b8436d809f0b8e42ec106807702fe05842c28321109a0ca4197801d191613c421683db05520424556416193861b440b080b30d0103860008c45085e10c44668391071e0cbc33f854113d5027e0008187188a) (ReplayFast.packedGroup 6 0x1aac18e409b885e13141ac8187087606a410e822523ea12cc14384e1102e026c7f48891073e2b3c5559142813710ec40b81a904ba18dc31e84650136119c1db81f7063e06920fbcb5f12321c3c48d409b91ee3e845758d5b16be246c0fb84ad0135119621d881708ca08ec18f82ca879309b482c418d8d5644cc0c642b38e3a1aac0c6c711295d06061ac8187087606a410e822523ea0e0401580dd098a12cc1ed84e30c8206040c6871d0e421c9c39282b30ca216142558b5f15fe2bf45818a1d1d9202145518c410df21da41a9869b0bd604e43eb82611fc20f22328c43b09c61be4262802b23ea10ec0c384e30966089406e835909c20f6c0c0818d0e420acc38e821d0352190412e82870ca21f5c09c965d188217ac1a946519c2a207440f83b708ce3fe482e8af315d63c8c6ad870c8bd700b41df8867048e00740fa80ff02e6075a1dfc02d1742202c2e685c10b7e091c00e93f504ad0ace39387210e3a087441f8a93122e083c405880d0b9a16fc16982b31632310413f824719490ace12e86e30dfe1bf42ff83b7029e09fc40f94651881063610e81a909c6190421d825d0df20632107c849077d076e5af8ff3077e24620c6c18d0eca383454e8a9b1092211c5768d5b225623d47f9820e831b3fe437f916a83030824271843b050e13840ec82b300ba119c7fc81db031a06045798aeb1e46356c5158a0b1f2631042f58431123a20fc549848d0a2e202c9fa85b30d9616fa2f5c21d1ab62d7c0d48725010e28240fb8817085e3a4a159c4e30876087412e810d09c20acc3ab87270e4a17ac42484ab1b3e207440f89e285670824271843b0352087408684e1056619445818aa3043a06a42718641221119465af8ff31232211c2f542b383b210ec08684e10d361d741a9865102720acc47c843115d621244238d5b1fe617aa159c44708aa145c28e8c41048e15d481182b31c45194642084311232111c580851d1e460d34917461d90ce1c12155c3e11015025e15580970ca1169e4aa963f121e0dc47ab453f901616641f0c5bf00ed0e8e0dd8585138a0574361865d13ad0c7689985a6860705cc9b4827e84e309c437642d18a7e3e4a04ac79f0f4e1e34181802480570254271861d098a12cc06e802b07c210ec1ed837705a206a48fa88150d3a1be478e8af115562a0433f868711920e8c3d2409581ba0f6c26284b3005608948fa83810c3a1aac1bb93972466257418e8bd904020b440d483e1102a20dc9cc878710764fd40ea88af0d12137c1ac80950bae04e433287890fa6381a30ec3db0966037401584c506ee0b4418f43e186ee37bc4a9871a85a301343fa933906360b4206ec22507c247d2015c02b01ba06a430e869d09c5069657f8afd15562bb40d287a68c3b037425984c50b0613922fdc737197d00ae3b7818701ba10bc0d4821d021a20542598287098a00ac464861d0b06138c320831f0cce417c3cf8841108e2abc5318d690b1615840238a531315160e10086ab0b0617ea30ec02b01ba06a421d87790d56131410088c901ba10bc10e831f0cca4c0c2eb86e30efe148c30e87308ef310ec3a7821c80571dbc06e81a9043a12cc262877b09c600ac26c843a805703740d4821d098a12cc112876f030e0d643bd84e30c8210bc0868815050e00ac3bc8a5d159a2bf474a8ff3108e12844c5831f2d0d1de606e842f035247d440a831f0ef11dee10086ab0bf61dec2c1c82f0b051dee0d4821d08760c2c7a486e30dde175c348877f0aea1cc23bccaa91aca37ec8a1402b902a21245af8b011e463a5444984e3069a2554b1f802b06a51dbe06e81a9098a1dbc3bbc32706a51dbe10e843b106a3ad43a7c4d909c503761a984c501ba0c9c26284b301ba1d3c112876f0439006635780188edf10ec20b84e304ba1db601a803b0271006680780191f151d9e3c481388e9f1ad475a85fa81bb12cc26280dd0d6a17ec3a38955199a00ac03e8e4d06d644ca2fdc2010bf620d206ec353098a12cc112818706b21d1c10e91f507b63334015874f0bd203723a7c4e307021d3633287210e8200d409c47418f12210485240dd83f6013406e86af0e821c1ca2a874b8d1e17fa3a3c035061517ee4aa831d107217ec37640dd82da47e40d580dd0b82002a2c1cf5712aa1bb42c185fb00ed19de33b801c8e8b03fc3a0c6af1f151cd63c187318bf6197a18ec371063a58fa397c5cd0a451c6e241807c8e3305b42ff47158d7a1c4e2e685db0a4510063bf865f0c3a100440747118d563eda386c7270e4a245c44c8301248a026c0fb470b80960d4a384c5bf0a45025604a80991a3117de2c386d4838703fc0fa95950386177c0eb4019956e0062087c6af1f1603fc0268b79021e00741b88e3f0ad201dc2fb85ae8e0f1abc0a68fd50016397c9a485a88e0b173440546f58d5e403a1a3c5b90fea0ddc1a3810f10ba0aaa328c7f506ee02643288d53021d1bb64aa8f570f0d1b8634086870cca14dc20b85a92202061a36fc55d15d11b760b6800a8db74fcc21f46d98b1e29e2094c6f102b204a433f43d18ba6148a1b6d5d11d660f4a19cc0e70bfd07ce8e287b7284a1e02097c9510cb6510c19c81f3117a0d1c097433992a2196ca21836d067204be32d895111aa0f641e8829d025e4df236bc07500e2185a369c7e120e91b462b985348d7b173c2ea80768d77)) (q (ReplayFast.packedGroup 6 0x43c40881490b823a1a0e1c4e3009a1c7439085230bfe1abc0e185cd1faa0c3c00e81cb24964b8a085c075098a12cc06e802b01120f6c0e6810b030d073604d84170c1207ec0d386f48217131403a84b301ba00ac044809b009a087411291f507020f6c1b1810b0bd201dc1b880350d5e006409681d9062608fc0e6871d061d073625980750bd201dc01584c507b60374044804d06e200d40968313045604e43c4821d108216ac35781c306c61b8c04d84e3039a24647068aff0c662aac5408ec90f4643ec33886e0839b00ac262891106a60a840e693410039074e9a081da839b17a403b809903b5042e3a684e280eb037404484b3006a0734262810b127a061c25980dd0056022404d84e300ea1c7439085230b7e0d4a03ac4c5021624f40c380dd09660224112802b07b601d43e781d2842f19943a041d3827224f4039809b09c623cc026821d050e138400c85070a2204b492d8c412062129426e8aff16022c0c3af8aab14be3c8c551826104be085a096cba52251043e7ea812d087e1a54620855509b901d6262810b00ea01cc25980dd011201341ed93390a1a144408741cd9206042e25980dd011200d408585e10cca13141a9832702720e2426284b301ba00ac044809b09c6087411291f50702061c390874082171314015890f08e601d403984b301ba022402683db039a17c40858353167a20449e38ba5156e0b34163859f0a16403a085c4b301ba00ac08541cd8966037404480350056073430184c5121e11cc62084b301ba022404d91f5071204e41a985b309c616fc33286e50f1250f44ed86c50e420c9c0c341cd898a12cc06e802b0112026c9a48649039a07d400e958706a5073604484c509660374015809b269201d41ed81cd06a6243c239807500e6013459e8811278e2e9455b84330599073626284b301ba00ac044809b2692243c239810b809a0f6c3f78353167a204475582cc813725542d39435270a19546be40898112026c27180dd0d56037401584c50402255425985a7286a35f4239848109060f6c3c086ed0bde192c1a99587278e007455b81d3028d026e04d8187043a042c1ac8089035208940e781cd06a6131425982250352073c2f485e100ee0dc46be86e3005603741ed861d03b6310414782df003a07d4481851c851f06a434e8641044a47d41c0802b0966131418991df045620fc20e831f198a3bfc57f8afd15562a0491f90fb0d0d076e1729547048e179caf841cf8d3a1c8433286e51da62a7c54e8a9b150228cc6ad867f0d8a24640ed85430a72184c83641cd8ea2042c044802b01ba12cc26283db06a6067c30e81cd0cc6243c6be85bf0016148c30181cf29d10736482861d039a0dac43491d72af6561c28985bf03f601da0e6c01d03ea073432385fe839b073c0b381cd0a4653ac1f0419f88e604d61df802d10ce091c33b410b81360d640c38089035208748fa825d00560374086822509660a1c26283db027204d44aa84e3033e3104239828f06a6492c08586e50c8e148c2ff85cd10f609fa085c69d0c82210427082c1021648bc54f834d1da61da438e872103b2148c28985cd048d0a3e32088410fae47d412e80dd021a08942598287098a138437182c102162a7c57f8ed303031c3448d410b90821f5c32082c1060248bc34e8a8114be3b2408591551aba03640c090f30a7a0a3c2c542c18d3a190442087d7159e2b545408ec902162a8c8aa80d91da61da4393843913a207aa085cec915021a7442087d722aa1a04464810b0e4e0e7a0cfc1a90c8204e442087d7044a47d41c0825d09660a1c26284e1094a441c57f8afd16022a047648a2d1e4635749178301033e10d4216869d030a0e840c0824f8dee43cc343418182ea253209ac13901360d640c380890352089401580dd098a04d42238d7d090211cc6208181049e17bc32595d906a5093e10086ab0dd9067e44c83010646353c1af41818bb2087442087d704ba138c320910715fe2bf458083531d9228b47918f930602053c0c085e10b7e002a09ac09b030e087409c884103521f5c04491f504ba00ac06e8225096613142d3890f09c61b8c09a8c41220e2bfc57e8aab1d920c7c0be8d5d0d3a0b0209ac21d0352131425980dd005602242d384e30c82243c371809b030e04e442087d707b604d418f869d06a6067c1239341174a0bb457282c9061a0d34021830909d5067e10e81a909c6190428b851503b20d343b48ad109d5026e044819f013604e20cfc34b0989026e20b80890136138c37281a90d3a199411291f50702067a04dc02b098a037425985a7286a02aa044c09b0876087401584c5011212ec20e881706a63ad420b843b0352087427186e922e620fc60c89350e3a093a21ccd5d073e1e3c2c7439f9aba1ec43d7826112f906063eb815b02b205741db83fb133e35742c7878f0aae1eba044c43b23ea31040428acd156a026c20b81a9043a097411288170fba02245788aeb155606041c4813902ea40ec3c48d2526ce1214119853b0cda164c22f84a328c9060604d84c506a647d4620843b043a205c0448af1150206a420b8ebd0a4a138a04dc43b043a08948fa838104ba00ac06e818706b206043a8809b1526210442488470272205c35585fb03ee3104252808508aa43bca328afd15be0e8c57841f78d5600b418e418d88721f14136818c834b) (q (ReplayFast.packedGroup 6 0x1f2cad6810706864a1422240a794ea0b32047c21d030e06a4118825d06a610bc18f80a7091a0dfc24f8495093a31047ff82c111aa47d4047834f0272210405881770d3614240bd4177908219940bb87412dc21ca437885c882ef1e241c2838712fa388455a8aa91aca0c32058c7891af63b7c2ac8557070a0e1c22f40a7863e10bc10e8187035208c412e8353014e0d3c09c884111aa47d40bb85d30bae17fc0a79111188202c407441778f122104332891b15fe2c045828aab15023b244eb8f23130e349c6c18387073a08e44c9868481d3174c14a82c10bae17fc39785c108f20b940b9801d01ce10f41a495668163210440a93671afe2a9a053c31f085e08740c381a904620d4c3d480e9188223548fa8383089205dc0cb81ef01621a6c0bd85fb09de08942248383063a029c434828e83df31048fa844907060bc430a8282832f11241c185d30bae17fc0a794ff145e28b45088b6d169a0a0c0b086ab09de029c112417781d2310411888d523ea11241c181870f520c7c217821d035209741a98815105e33348268f570506065c058869b02f617ec0fe84ef0e620d6411280190efe3b7c38e91330f1a1e2c768832102ee099450680d10c55065e1a9882f1eae33342eb85ff0e5e24040cb8734816347d43a88665016213bc0b080d707d62a12074c3530f520c7c217821d035208c43a8829711aa023c058869b02f603a40e5c5fb03ed03a666681fd105e3d5c2fd873112021e1a047c1ed011e0a740168ba104fe44cc21f813f27e611ec07481cb043d07b6263813310ce15d40f740b1a3ea19940c3825d06b2089400c83810162381c82888cf13b2275c908881b10321cac3948a171aea2bfc3788675124e39840f640b1870219943c6878b061e356c66881771b9239845f98e7f168a02c422f430f8f161e343328a7d148a283434182d51e66008a0bbcd5b19a237247308bf302ee019a186ce2d1a4d023e6668ced1f7610fc21e8165011e2014175801d0ae21f0c15a8f9701f90a5e2eb8296853b21a4433836d003a2e0c14e81091b450c2649386d511250c062ee801c85bf143c44c42978ba60b7c858829685bf21a443382db803a05cc2ff42cd8daa0b3216ac6650a924722166c643124e226a164c8d500310aae66682aa8583175c14bc5d307a216fc2e093f300ee0ce40b691f8852b175c1e8428f945a37e2135c38506c105d624890fc818705d468780c2847f1d8c3b08d0b0c7e189210ad1f507b600641f482d5173907d640c8e8a839b05b421f41cb8b8a202a0e1c5bf0606002a0c8c403042905fe7658ad2826b2334366412d848209ac58883d5058e074419d84da81bb0f8c11840bf919a109c364409b844a24441ac8c4105524ea204bc56d0d4e217c3f3865b29b21f2c82a85af09aa013a044c161044a0374a3991f4810b173c35e847d06ea20ac0c8851c80eb0af4406405d8dde47fa015c46d0269006600c870b011212cc262801906ee08948fa8381005603741ed818706b20d4c001843b012e04e402e819b17b2111c2468075299e196432993f51882021450d809b0242175c2bb86b2813706a43e9878923ea31040428ab50afe286c246838104ba043404d80bf145e275c0968081109a0e7a096c66b021a04b40d694d5003904b61be84a9272626c407940bfa3ea31040428ab50afe286c12e83072cc2056c169839f101e21342e884a90a3e26c41be80f32725026e336815d29e901d63558bd903360ddc9b488571e021cec25c828d0d2e58cca478319160e2294164405d87b6131425980dd005600640448353012e04e4001843b06b2061c0d4837723ea097411284e300ea026c3e787890826043c02e80bf021604b47f98585076e0eec411823b1e8504b60158121098a0064001843b011206a48fa80dd15fe2bf4540808518822e8474380e7018e032418f869d1b5104862e0880a821712ac426826116dd02fe7fc8aeb1ab602fc2558b66817f3fe45758d5b1fe61e245788aab0dfe05fc20985851a4e27e417c853f1882129458c405d8f12104c21d838104ba1ba43908fcf017e0174233854508622bc4575884d13ae356c336866b1fe6117c2c2837d046626944fc82da817f1c843c4810f0826042c5788aff227e3fcc19a80be82171e240878aab0216208c11d87a082170e043c489d71f9e10a41fd810b13fe1cb442682db0466097c4d3410f8ab632c451e410b8e420a5448c810b15fd026e1bb809b1175042e76487890fa620844eb8d5d0c5101d600184e3087620fc9b4885700ea07d407f8c41048e144c223810b03ae05cc37487210861042e271843b0e3a177c37484308137000c21d837723ea47cc04d80730c9a042c6208075107e3e12085c377048e3e149b488a9052d026e8f9919b1152202a04bc3770fd2025c889927f2142048204bc7e906ee2f6484d858d249e3c0439d928c811312cc26280190056037404b83470b722e94406835280eb02149d24019844a097406e84b3098a0f6c10e808900ea10ec04d8187082e00643b684e2815707d43a240198d6a080480780ab034e006204dc0751222022406e8747096501d606e84b3011208948fa8381005613141ed88f3013601d46be810b121e24f40c3835303860d6410e80350272085c357804d021e07ec0e58f8b0e0e3f543a5410f8d5e00d4026807700320dc4283812d24be) (ReplayFast.packedGroup 6 0x18d40a94015816e2bfc52f89b911aa47d41a9821d001a138c118871d024a029c15d8014814f03fc923869923a606a200ac00d09c6061c3908015016e2c144c38afd145a2bfc50888d523ea1ea41188353028a004c5008c41014e0e0c22494ff0c563ccc1d3842d01a2289a05bc8d523ea0d4c0338231001a061c09a891f1cc612341bf8c411232138c46188c5016e004c43488670c8e007433e863a826b23541a98067001a08c40c38015026904be0978076802b003427181870e421c74118835306fe125400a8c40826b138c390871d12360d8c00a80a7a3ea3104148816116b2456c0f781a880cf087400684e304620d4c0c3883f1082211c09c88d523ea0514033813515fe2bf45408a33014e12341bf8495188204fc29291b7035205768ad8160814f2a040068353027247d427180a70dca199429291b70d8a06a40b085b30ada41fc73b915b0819029e8fa8353001a061c053801302a70d6405c4145a3ea04e4118801905860fac3164135801a061c1a991f50462019c1a9821d001a061c4208139108e20fc27182311b12089409a848d092a310409f86e50cca4d2c0b0915b1a6e06a209fd0b1055611ec0e64135846200340c38d89044a138c48e88c3118a029c05bc6e5269608140b040a7843a0034271823104ba0d4c0098c41052218d40b08a1122b625a40d44067a3ea087442081391092211c41f84e304ba1c844898727122e004c10784a118820bc44c58449052208840a2804709e213cc0b08a010896222444588850eb61d5c01a854903522d2452e858a804f0664a724015802604fc43488671d661182009d0b1055617a423d816d0bfe19bc323400d804e25440338231030e0d4c41388d523ea00341a781390f12005462083830892029c3328013119e0a0c50b84ef169a0582053c5d302a60a542eb890f0d4e3a5c2ff93f70d310056013818706a6003441380672c5e029c4a8890f27e6196405b9133238a00543c19425038e4d940e2930f07a60abc46040a7804e0d4c4138134805308ec49b400d91aa47d41188853001a00a462084950706029a0a9c5d30bae07cc48741359eae2434097c2e5079903ce6fa8673149d03a636783a4816f1a9c3db89510cb613fc00e84c7016e1e1c0978def12163eb205bcf57121a52c2047c6650de252ea00ac0c10029019e013835906fe0d4c11288d523ea0e0400c8231014e04e43c4806718821124047866513ae233ca0f832505720f7c5178a1704c20c1c2168f5b02ba03cc17c8d311365019e3c488d523ea0e04413825d00ce58bc33288cf13aa285c5118aa714fa0f0c07591331be61a4c0d4831f0d361aac3e98edf0f460b540b083050ce9029e46a91f5104e08c44a88853001a203462082d3186e112421687cf0fce1fa4517831f27da0a0a047c9510ba6175c14a85ff2cf23a5c10886990d563922033c82712a2174c0e180b6801b214c4138951005a16647ab890f27e6196493987e90019009e013806705be08c41f582c302c213bc14140678592009e10e818704620974047835306261a9c2bc875100ce0ed40cb834f027221043c4802718823c8457f8afd16022aac7648f2315d23e642aa825100b60844332909113ae47d45cc80a7050e0d74070804f1f462262053c3910cca21047908aff1d923e645748b05130e2c047918afd14662aac4c98134804f065c09c8789043a097418985790ea21084074866511aa47d401389d70e8227545678aff0e521cac5538a0d1cc244b405340278f1221041da8751070a054c12c8027047235ca0a9c387070a19941da825d0ea20a0c277816101ae054c7cc8ab515723b245548d6516022b3c5f989e51cc2029c22f86f10631054e1c383850cca21040a98aff15fa2c045828aab15023b245198f23130e05f45748993053a1a1418682630e560bf20a9cbf313ca39841314067843a061c118808f0d4e0d4c1ac837f044a019c62082a902a604e43c4910715fe287476489d7137a2ba433280eb0aaa175c34b4153855231040c3822506b2054c48d8ecf15fe094450e83990685054e1ac883f03ee0b32033c22506fe0d6410e8187046209740478353062615e407486650676246c57f8afd16022c145558ec914663c8c4c3806702721e24ae9810b15d23e646ae89d72556264c02d8381053a0d1c39586c505ae0bf429381530bee1e7a1a3c789094215744ee854107c9019e1bf818706b20d4c074808f06260874112833b12362c144c38aff143a2844332823104ba1d4405888d5050647d411c8977070244b40338d090e521cac1eb433b830e08c441f8841027202c446a907f050647d4128835d047234b40334135853a04d4395815b05ad0a76394860f0d8904d61c8838f04c615741aa8527053a056409a42118bae1a420cbc197067608421a1cde120fe0cee43491328647175c3494211832e08446f0431d9dd20f0a18cc5410d09065e2b68f1f032d0c4e35387cf013e15b475d42c184720de2074c2c1105e03a2187c4f71d7e13ca053c4a1052e0184053430d86aa4ab422e829c85bf23548fa42cd91aa0bc2147c23107d60d5c161828f02c10a761b282de852f161425083b70daa15249b3428f83220a0a132c25d155237d40e091650cba47dc22f41fd8b7e180a0fbc56d0f96065e8998daa82ef1c746d540b18ada1a9c6d5944d0fde1cec8998fb70d2a))))) (q (q (q (ReplayFast.packedGroup 6 0xb548aa867f07f62624290854104d620541a983a7088e11246208e171e0a015c00b8366805304e4372866504ba089400c8381018601fc0148a9d182e342c2508027074a0a5c6b782d4804f05f46af8026805319941c0807f01861e2412e8aa91aca16844c4817d22aa19fc22486d50ac614844fb825f231d0036000801509c608c446a91f50f5200a410a801905860fac141816101a6064400683528053000400a88d523ea00a43858000805300a44db89ed1436291c52e8a9d159a06e410e841709c61b943328231044a0e0403f805b083a122c01a8161024a1c74358407f81b211746b5405b844a138c10e84170dca342c60b87a90cca244402d88c306a6219403f863f1032448444d832910a101fe12e83dd03d2058403a81a920fe00d41288285050501d62a3859d0c8247648b1405b87021ea412e891106a6219455d912112c60c240d484a120fe125c4c14029882e138c372866504623594047852522aa19fc0d481b90a4237d455482250702009c5d88563088e1124106878d188200a43d087cf09160d4c432829b0f86133c2b38256805320541a98865101a0b4c4e4825104a61f143f78282802b000400a910b06a5005600084170cca08c412e88d523ea089400c838106a6012c1a08015043a027c09c83891882030c3c489d513ae123c2248aa7141a28bc1d48f5b085a44b406882f90a0a27dc36a40278476116c5d8401592765a6c72d873f2de251e2006c04b043a105c37281a9063e10bc292864123b22a0c6b28a8114c22a746b4858b0ed2155494182b7103216cc2f64001801a00541a98001004e235411884e3030e47d439086650dca4d2c0b080290d3a04040d4911522d20d3c09c82830586097411c805b15fe2bf4555837880b71f5411c85890cca2fcc48e89e5037a0164246826513160f644f680491bb500a68fa818709c61c8433286e52696058401488c30cf20d3a014c665030e47d4271825d10fe016c0148c4100fe290c1c1926f15fa1d9c52740298dca1c84210807515fa2c0c053802880eb108437286650e422fcc19a891d0052291c54e91470ec61d8409b84e90ade018416a8a7d00be139c1e040299aca4554014405b8dca1994390852514fa2a0c6b28d5b1a0a2a745f98335228e1d8c37387530c4a1e243e9823b1a4d00a66b286650cfe15040e085e300b5009e000801506a6209c00688d50462138c0c3822523ea4cdc39086e50cca2bf48288a33057a393c362400186a6005443f800d11e6097411884e3030e00040978c41092a23548fa829102c202e401382c3050649bc1a78139123a1e2457f8b0315562a8c8b481a9063e1a7477187d31f861e8c014879e804f04bc62084490706061c24a84e300ea0d3c09c891d0f122bfc57e8b0501e62a0450889d7145a261c0138f33074e19a4570407580ea032e88a81a8817300342718187046200541a98001025e310424a88d523ea0a440b083830e3a1c9439381010d42433c34c86af03520c7c05c82c3050649bc1a781391d2e1e243e985230a021b8c0a796e1222253fc3338669109a28bc22f8aab187d02e60d4812f188211241c18187092a01d41a781391d2e1f4c29185010dc6053cb70911129fe199c334884d145e117c119922280eb04bc620838324de04fc19882828003061c118801506a6209c1ac837f044a23548fa80190702000405c8c41089224740818aff15fa2c141698a11145a261c03a8bb1225a3ccc7c992ab144d02e600a8353104e04d41a98015104e0c0c06586db29ae372a000c22511aa47d41c0801906fe0d640c3800d09c608c412e8353002a21fc38e87250e4e054c05c81390f12032c6208001089205145178a4915fe10b42788f21065e0bdc4cd813c8197209c18193f3157e032a05cc359002a0d4c413800d10a602e488a880d101631048f9807f0fd23abc79588bb06e60bba0a9c71d016d051650e89d70ee63a2209fd26f2ab504be4138303025e04d62f081c2825f4a6c9f9843f08861324172801d00ee17342f486dc819702dc2ff85e900ed02e61a98015104e214c40585bf02420c0c0168ba10a7e4fcc21f8dcb0bd20ce2053caa3182d016e3328d6500b5019e27186e50cca08c40f486450d6209ec35680c9153a14dc18f85b314661b443f3856d05ae3a740a7821e80b728cc34080cb05ad005600a8139069e019c10e800d09c609740c3809f014e02e4372866512321d0457f8afd16021aa405e8aab15023b2417e8a331e463e6457486850d8a448402d8219053a060c2938b528173029c00a8139069e019c10e800d09c608c40c388d523ea04bc62082f1092a3c84148875f01722bfc5808b0302c22aac52f8f23154645a413a81a8825f00541a9800d045a004c09a93f3025e17a436e8803121d04d641685bf016e171caec40a7802a027c09c834f00ce087400684e304620d4c0c3871d0e421c9439388d523ea029c62080b7025e17a438c412fa7e60d4c666812e816f178438440a78f121254790838308922bfc57e8b0113ae2aac5088ec9145a3c8c333866902fa3e6421691210656195a00ac015016e2bfc54088d523ea087400684e3046209740c380a70cca14948db81a902c200d4141897722b60892053c015016e2bfc52f8a11137223548fa821d001a138c1188353026a004c43482bb0c8e029c0924135a3ea08c40c38c41092a) (ReplayFast.packedGroup 6 0x34147918d5b1aea2a8c52a8a670f4615042af85bb008e1c9c39287550a561842023c047123e17cc31c861a808f220c750820e8087061c8fa800105e211cc966801700be058453e91b6802747d400a82830472122c0c3821d06b200641128381002604e412d87891f32054455a4013830e00541ac82f1044a00648fa82830472138c10e80130e42073c33286e5011206a4357856d00860aec07f8694808715b4245907f04a20f1c40985b32692397c36285a9151e010c4f782a2802b08740c38001002a0cdc09c8841069e0ed414384e323ea138404f87890092005c62080e9014a043405581010a120fcc0d480910d3628a4320864713221a640238414814b47d400a84e3030e000419b834f0272012400b8c4107061e2404f821d07fa0a1c12e84e102c2108c052812f0af219a43338131154e29f454d8a0d01e2141436a88150d9e083411984bd0f46191c29b80d31282041c1cb8dd281e3035c37d91bb1ebe1a1c8be82330e4a1e7422f91cf0a522c02074c187002a47d42718001066e0d3c09c8049002e31043c4809f043a210412e80e9015604040d4809120be104c3238819103603c45098b01225e17cc48d40e9a3ea0054271818700020cdc1a781390092005c6208383013e0874420828704ba13840b0842301ae02942bc812f0cd2199c0988aa714fa2b2c506817d049e44bc1de80e88263356c694808b24ae1b7a097c78910821d044eb916f0eaa2b3c57f8180814b47d42718187002a000419b834f027201243c4821d108206a40b7905f102a12f432386911d2e114416740498f12087442080010e42199437280a50ed61aa4620814f15cd00568fa835900320894024821d030e04e4420838109c6097404f8789014a005462084a5220e3b3c57f8b0104be2aac50889d71e4605f489786cf079502963908216809300648fa822507020d640c384e3043a0974097803503520c7c21781cf0d3a005462080a5155237d49028049225e232436786d50f3d029650d8a5d15fa0292024caa91aca293c83e94e5009104be112838106b2061c271821d04ba058421180d7025e030c00a81a9063e10bc0b78c41094a44dc5548d651bea48149628b410d0644bc11d86f701d104be39081cf236e06a453e8ee11fc50496000893d07fa1062091c3270001045e75a80008207102c0fd80e30299030e06187ef0ada177c16240f39ba60db205bc0b71ba62ffa05bcba9268205fc18840ab820202dc05582fb075903c60808ab914c2433c34c86af0aaa03c205bc6af1955005e00084b515ce3ffc92d82eb002e05cc0b6801d199a01dc405862f016d03c6574936a802b0004239801480bf1994372805e818751348bf829b1c92363c2e08500802b030c00a924b01b3191c39782da81a717042288534802b030c0008901199a33dc00a86dd0b9a0072068c6911d2e148a061c0010bd21784666807705ca074a009c001002617a42f0890900ee18740ed40138002067c48080150576004a05cc65d0f3d029e34d817b011f1edc1a2407f800201d4433864f21621bb203ac00112aa091c7ff925b1eae01d2024c0490d05007e000895508e612d4062925b121e0ff4103801e80eb005408b4069800225542e982950bae00842ff85bf0b82452402dce491155015e3f784ae80932734068877c80530c4c21740278002174c14a85d7004216fc6d5865f1afa099a010c5d30e25007e7f38ccc801b00340004015800211cc25c890f087e0594666400d8bba02dc2ff8b1b02ce3332000c00111aa0054006870b09c61a740d4869f08461a6c11891f5043a007c04f802113da009c8b4810105060b0c11c835d053e0944276402782721e2420b866523ea089400c83890702009c6d9912c804f009c1c080c3159a2ad454e8a1b082e1b9412e8049053200a438f88430eca388444c84e90aaa0c72024c381156a2a745238a1b0dca199439181e1093239f43b283c3111622340db80f11c420c5c2828527154e282c36340298dca199414b82990b0a12842548aaf15560edc36a89b11aea15242f686850b6a03443ac8068804304e4271869d0352108c118825d23ea2aa4010916905820a0a010c13923ea1e2420b8665044a0e241c08a4e803f087434e81a9082e1994118825d03720a3c01a856d044a0a0c245838104720d7400f89ed053e09447568352803f08e45548d651bea086c2ca8eeb075645941d2867b0af90036000870b001a04e43c48001082e005427186e50cca08c446a91f5043a027c014808f003e0b0c1f5828302c2008452e8a9d22d206a432080750ed1008600088d523ea08c400f83eb02c20b0c1418417002a138c006821d013e00a46b2852522d206a200fc001082e23548fa8231002a138c006821d013e00a41da86e50cca244402b89ed148e2a7455a8acd182e342c00f81e71402117403f84f90706048a00fc4e3043a105c3728d0b0462305c09c808f04ba007c493805b00420fec1db8161131e267c4b184eb009245a41418239054d023e40c85491a460b5202dc17d0476116c7b040218dca19940f480d704d2058c8658e810472008200fc4171a160ed412e89110706310402d92c90e3a46843b083210c7e007c503823e80b7231c41f8af904a204c4a3c835280af000420b88d523ea08c400a84e3001a087404f802902721b94332825d155235946fa817d011e)) (q (ReplayFast.packedGroup 6 0x3ef20d5d43925a9059e00b83f50bca1c5c6c8836d020e219ca6c4123802e102c355820128aa052a03ec61d00fa175c0d286ab040217fc38488690276100203ec017082e048c33181fd08fa055403e81fb01c60dac0d581670039055600b847d00ee14cc1b8902d01bd04ee090813b00ee55ec17185f9003904ee09081672ace05aa08cc017242e2e6413c8bcd01be54aa063c7e910a61f0ca6c8eaf1e56509c3238d8f0bf21a4c0eb80c70bfe04ec3ba8118828b005c23e840b0766037c0718a0e8187214c3f48eaf1e56444ca6c8647284e363c2fc80c70a0205140aa4035806a030a0f8c01707ea18740794097802e09cc1fb8620807b36ac04b9132806f005c3f383f50bca444c82580370ace00f42a641ef802e1f9c1fa85e50ada516400b8d8d052507a60ac86f1089a4b020f3c3af002d0786249930c8297005c100840b0d56052a039c01712ba0fd403981ff0baa332435c8dd2820b070408241df8e06464a0b8c1c1253e05c494941db845e481c36c83b8839b005c2eb895d0402102c35580850f01071e00b81cd07ea071a0e9c19903a600842ea8e0283a71a9c3db821106464da42b485652ace041a0e7c33306a101ae00b806b12ba0fd4021881505ce4da445e41cd802e1a9c3db96690421071e042816c838b173431841c38c320ca43ec41058dd204120e0c395002d028608b80a0837b3db41a941b7903a18f470a41b58bae13ea0a9c15305d609220d9c1b52685067e6e990c08333175c8e24191a67638140c6c18305ca1af20c1c6bb0e2600720c0c6ef11ea2bac50586c882ff042427e417d92ba59fc10095e3226505e60fc895d0cb61cec353878482e71b8c0b6c5d70e26148c74b85c10d320424b58810682cb05cc6ef4163846201ec1a940998132215c19e40118dd2182c00891cc826b06ec36240a1a64a306496c80a10269020e04181df046a1d920aace031815054ea2484050f9a408ca259427048e095a000c0010dad0546000861680f7000403d41458002130a09fc00102f104f60008280826f000422041358002106a098c0012d4904be0008486824f000418541258002505a091c0010411046e000843a822f00040d940f1800220f2076c82303e103a6013843f0cde091c32385cd0a0102464ae9369116e22e4329809081a3175c06840d799a2356c2528d931239034e30e8e26818b170440940ab8fd2205417388532135029e4ae969f22650296429865b0fce1cca048c36f003901fe32d87e7116d01d62c2820f1a8247aa036d11506a501a62bd84228093000421d91d50f4900a63808b4e804f05b470183028043175c353865b2cf21dfc2ff895d2cf9007e353865b2cf21e1c29691328033214c3f4818c802f000427240158a46170419c40138b821b42006c5d71b55000e1bb87e91cb1000646a800d02c2004c014800300020d3c1c4812305fd004e000834b005200540018359003e003600191f5002e0a0c11c88c500da06a41a98013022e00341a74013800647d400b828307da00a446384e304d2105c009400d8006045c0cb8358800723540018017050647d4006801907da007e0b08bc5000100361a9802923ea005c2458003003e00340138068801b000c010807518820e0c2e9800d003a000400b8283047225546e9822302c2012476b88c91426341414a87a10b7e205458d40498006008403a8c410706005c141823902c23b5c50689d50f12009c09c401f80060d4c01486650122310403a801f1eae24241729340803f00042398117030e47d400b8283091608744aa801f121e0894666882f070201240ff837b0272089c05286b500fd029603a886700022554239890f199a07fc00b882f06f603f415a82e10c3e099a048c02900060d4c08b818723ea005c0aa408f90d255ea014c02900010226123801d03f2145a001c8d50005012642087890b49000e000877700020d4c0018012808f1a6c21186a1195604041ff84b1218100a60018352802f005c000804700520d3a023c017000204941a5838880530d6419b8352802f0d4c0148016808707e425f851a8053000c000401791aa005a011c11b0aa1005e00b91f500020d4c0148023004e0cdc3328019044a0e0402b831f008e05840bd804301ae1a0c53e8a83150e27546828a170f324b12023c00100ae255410085830d56169ca4b8d7d09020aec13840438002005c1a980290046015c0d48043030e47d419b82250702009c76f831f003219943d4821d04ba13840b0817b01ae2a14341831514fa2a0c6688d051e46499c024807518820fc402380ed0172083a024c099204615d4128826d0a9e4922023c23b08a615441f8828901da22543be863d0749008e000801706a625548fa813900460ff427784bd018a05840538c4101ae011c0d48ccf0cca174c00680210039011e353808e804704e43c4821d002e010c0c3884100020d4c01491f50032089403483810cca293c4ec89cb119e2ad46ba8d05142e2ba46ae817d0aaa011c0d4831f1dbe07d42ab881500461a0c1d4817b088e169a023d01109fe1c7403a809a8087045c1a9401780021ddc00ac3530027005427191f50026010c1a78283091600043d4801722b603f438b90c0802f231c46288c30472061c271821d04ba05842118e6501ae0fb409382691dae35b440c881b002e284c5068a15142e1bec35f83a51882) (q (ReplayFast.packedGroup 6 0x22200fc23b048605fc70180908003088c0be804f06a61a9c0bc865b0446257413680a7003e00743c280010ad207fc03b85fd21a901ae04c8352806300c414180230cca310402d81390f12061c1a7806b044a0aa4252825b149e4d3450d83db07ce4e4c0b080eb015e014c0a5406b8236097409c82830faa199437787510f1221fc11d809d178a06a418f817b02c2020c71e90e71cd20e445418821008729840ed40318046016c09c834f0236086c33286ef12ba061c02182a903aa01ac38e8083006221d4b3c860102a1020e0d4817b2dc101ae08d825d0cca1e2415489d7151e1bbc620809b05ae20fc425884d02b2056c0188585035203b43e98ede8087046c1bb821b12ba01ac0218bc5097a0d14034c1a902f639a202dc11b04ba008c2708187069e04e443f84e30dd21c8402d842104461994039805f14fa2bac54d8f1d0ab64a7c411825702e2062c0c7818508461d9434282d7259a1e6c519822502162bf47f9856e80b7008c27181870e42138409c834f10fe310433282a100e606a403482830106097408d86651882138c39086e90f120584211805b020a0afc4eb84250d51020e6e7819e80d3097408d818709c2138c03981a90cca1c84374878900d203dc082809302c22a044eb86eb2526439c1c8838f0a8211c42c784bd104629ac10291cd0c0a16da039c11b04ba149434e8a810209016e12e811b18821c84374884b109a01cc411882100b61a8c041891d15fa2c0c5768aa308223552041c25d023617cc10581e51de901ce08d825d109a212c3ea87210dd21e247e5941515e22bac57e8aab1416495c48e8d25017e0a04254405b82360974411882100b62bf45818aed154646bc041827680b7046c12e88211046495c48e856f0b2217cc57a81e52249008e01180650046061c6208073044a0aa402d828302720d4c3ea84a512ba1e240e68161163a287c55c8ed5107e02140d4831f02f63c6a042c95d0cb6007cb4886bc80b70d4c039802312ba086c04281d50bae048c10685ff0b82016a039c02306a601cc4ae8e03038d019600583528047008c07483528047138c09c8789030e0d3c43f8c410412089415480650af2008c14187d504b6091c57f8afd1d92275c5768ed50f6a199c142884b211d019608d825d0df212943c481a9063e1f4c03284130d3a043cb7088330216208c3348459076e0fec2c289ab1fe62bfc5818a8115461a1c8be80da8047046c12e84e30df21e242bc80f702c2108c13a808b15fe2bf45818a81143a275c5768aa303be3c742ad91b1050a018c3cd86cf14f61a1c12f80230341022e08d86f9094a495c045891b109a1eac24484a114f60a145788af51502287455185512726044408a86870a920682142c11b0ab6089a13ac11b04ba1be43c4810b0052091c57f8afd16063b244eb8aed1546089c8be86cf144a1282123c11b04ba1e24014810b094a495c045891d0942122452c822715e23b244eb87732d02387a113c11b04ba077c8d883a48413089c1a9823b041208146e9885904ea38bc19f80c515b9089e1a984bd040a082642b820882834cec09f403f801a06d407e822705ca00fc0a0839a804f089c1728b5d0bce110a005c00b044e009a0c1c26d0056060c69986bd007e091a04cc95d04da088c10d8098850308bc39689d4843f087c1e44153844609fc5d0815284f708ec0d54279907e347a13bc0ed0b09026611e8377011207fc701809884db12dc175826c8143012c05041c18e5612b448e4103a52e037a00bc103002d02560e08094805700ac00b4085810a005a096c12d002d05a60e08168817702ec00b4275aa3a005a138c1c112f109b692c801684ab095400b426ba05a005a06fc0df002d09a690b801684cf0ab400b40f781ee005a132cccb002d00960e0802484c73a6c00b4259a8ae005a12bc1c110e5094ea0c8016849f35dc00b424988fa005a122d42d002d090e23b8016848307041c9423f9c52005a11ecd35002d08ee1fa8016847311fc00b40e381c6005a11ac1c108d108ce0e0823c845b0ecc00b40db8382036a113c475002d088e23680168443091400b421f8482005a10dc409002d08661fb801683af0fe400b41a7881e005a0cec40b002d06361d8801680171af40054155802e0fe4298400b8016005a052c815014a0b9a013c0270cde0634221400b804e002c0c185bf1521048e2eb852281d3005c23680e88227044c00b4119802e1aac09182110d7a15d41218277034901f638a803f90ce17345ae40138bae005c07b80130b9e1c22009c01708fa154c01f801300fa05540d3819d2b2211ba089d0bf02264c647c181011b4204620d5c01701e621742ba87371d3e075c0d581070b7a332210bc01700821fd42d142158bb60c020a8c01708fa2e14b5395230692352a04ec017178a013c35381792cd2435410a80010bfa11f40a8809d112d085600b86a702f259a45e2804f21aa2574b3c89852266374c7178cc90a962b720eac0170d5608045ec819b042a075426f847d0cb2394441b4215802e1adc0cd420d802e25740428712840f140410385228413171c2e685010e5e081e0ce8f84840b005c759854c83fb059c19b80fc83ef005c1fb82731aee2d64a258051025a041a0fac56d0bbe0b72091c2010bae1aac091877f2d7e14620f9c85b05d2482a0ebc01707ea0f546c88699097e) (ReplayFast.packedGroup 6 0x36fc74381a50f7e0d4c000924f082e002cab393fb09ae0bca00bc1630007005c000803d00060c7c1a98025050600040108267007a06a42eb875110a6060c10385cd0b8216fc124802f0bfe1af41ba882b011e09aca67801d0ee2363c191402f882e061c1128c41094a0aa40b0804507ce0d640a78e490d3215543698a5d14b629945168d5b19a226fc21a81b3138a0cac2a84025800200f401080510bae25743f4821b06ee02ec13188c1117e1af492781f9005d00862eb895d033a080435596330f02196435e824906ea4e5a00bc11b04ba007c00b816f02c2138c0d4869d0df2105c0018359044a061c010828307ce0d4c0748c410552129406b9137154e29f4575924122c20a143338669045e161a00bc19d003e0004010805306a6214c01287cd289600c4019801703f61a340a140338002214c7018f85101a16fc5d481448063000442980e3031a037c7c282290b7e0512012c00110a6067400183c7102620342df8e03105609240718a7f0459008600f800101860d4a00fc06d0001000e000823b0356046c00084e30df2007c0d4831f0d3a0084028800305061f841a981f1102a3c745788aab150202a2010c23b000251141a981f11c0602dc07182390459007e0f780018e160002003c11b12ba0674100814b01d603fc9c980ad14360dbc576900d0a39000608d825d00421084000823102721e240c3834f00620584020801f05061f54b4c858907de19943778029004a001c24d825b00460edc1d2858500b203bc766400784ba046c3c487d50cca1bbc012802907de1624b4c803300460edc1d283fb0b0a270453380590e562bfc57e89d714660b5c07c80bd0482001c2db403384ba046cb4c8789093e1f242c284a915e22bdc1db8a5715023b244eb846303c603540ca8b41017a06c4120402593ca212c57f8afd1d9228cc14e87ae803f010400f80310042000409c834f10fe046c12e828702c210841188789030e1994377802500920894152837f00aa1cac39480230066042c42682611b3e246c41188210f362bfc1fd8a81143a03d449940338236097437780230cca12a40438585141203b402e926900662bc457b8541150224cc4c38685023a0c3a011c11b08c6008a02ac11b04ba1bbc3328d8926f22bfc57e8b051046208454089d715da28cc95589870716015499782d71412158c21b90e70d0a271c08e815f01020c3a024c6a704321edc9a28344804b046c37786650f1206a418f817b00d2020c3e990e71c7a208c4108a8104262bc499780248063097408d8001046204e43c48187069e007c3a8803105061f54b4c85890052010433286ef02aa089406e837f111e20fc1a9884b00b60c7c024872b0b0a0edc997846315e206242534049823601240c3405b8236097437786650f1200a40868579009a1cac254858514d20edc352932f12662bc2026c11b009336243138afc8083007c03280208063007c0108001046204e40c3834f050e13bc112806500621cac394804900820d4a024c11b0f1206a418f87d3021612a42c289e1009252a4934404984ba046c41180ed265e118c578862315560e2c1198d268083069c355865b0fea010402682590b6209942b28e031cbe040c0a4403184ba046c377866509de0894143810d0f1236249bc8aff15fa208c4108aab13ae2bb405a92ab07164cbc10b80250ac606a43e987a28043046c0108283000208c4018816107de061c09c8589003e1d446208495089e0d3c0248225080e0ac450d8a1d15da28b45248aff1b6e3e4c0f086c11389012608d825d006205840c38139000208c401082832d321f546208495089e1e241a7802900921bbc94f813727122bdc425872b130e0d42024c11b02720d3c000823118820d4c00f8021050600c40b083ef030e16243ea8751092a113c3c481d3063e010c40a816d0dc604dc04493888087046ca54931a8063008400f8751188200040c3810d02aa046c11881390506162424a844f044a0374203888f143628744258a2d14921d0c7c9402182360004018805b054a08941188c4106a604e41a7828702c2012400f8751030e125422785d7008600840d487d3021601ac37181370113129c42581dd0fb101ae2eb81230bfe3a5c6a440218cb600843fa86e30d7a04dc41583731d49016e10c803102720d3c000828702c2012400f875106a6061c0e98051025a016c03586e30d7a04dc415822106e620fc425884d058e04843ec826f128206b426d406b83a6175c091816d0bfe17040b58e0280b7046c00f8139069e0004143803102c201241188c4106a6074c0c3938b271220540b94049823609740c382311882125422787890c461bbc332929f07220e3c09b938915e22bdc425884d0e562a044c381e90952161422f89e101da1504024867f0d0a08cc08f8eb68063046c00f8751000208c4620844f02721e240c3834f09de1aac11282a90c46175c01881a90fa6042c021805b0dc604dc6db884b15d61f6451581bb1f25016e35580d08087046c11282311882113c2c0938915fa1b8c51682d08063196c3fa8041009a16c42978e5f1c86148a011c1e3094d007e0b180018046016c018806b069e00041a9811b04ba030418f81a90cca1bbc09c82830faa1d443c4887f003e0894042816102f601a40418e3d21ce20841c680431505021611180a704da25740ce96330ca6)))) (q (q (ReplayFast.packedGroup 6 0x87c41f85d7036a009c00a4025800e04cc122402180fa001a009c0010006046c00f842f0352061c00c8c41004208941ac82a9063e13640128849108e004c118938b28c606ec3ec40258236129400c82871b3e3314011c7010e062bfc57e8aab15da025447b4013800e0004001811b043606a426c84e3063e10bc00c8849108e175c009816102f6008c5558a8122861e7c11588c91e921a0c37180c90e12092411640238006046c12e84a500320a1c5178af115fe10ac11381df236223dc0d7903113ee025407781bb154e10d4668961905b10086001811b000e007c0d4824f048a074426c82bb09c607dc003807d0659007e00394590069006600188170235003e3d480078002097408d8003000e08941c48139024e027c40b8789082e1bbc02e930311ea0e341c585410a922bc45798aeb00123b247918529141629bc81d845f0b6e046c3778665026a4a8a003c001013e04e43c48127082e001c005c11b00060c7c81440078002046c001800b0506003c0708127082e04e43c48817013e001c11881e70d4e013c37788f526062bcc29b8f230b8616c2007c0010006097408d800704620d7409384170272064c40b809f09c6045c3748a8b00f22bcc57b8f23130e25bc4228f4d107e210c31f841f1e1618942468c41089e13d2005c001024e002c00c8219068a134c007401989a2094a005c001000e045c0de8126800f0d4c09c800b000e097408d8003044a105c75a803b09c5002e00180010236001c20b873d09c61ba4260823f0272027c545878915ea4c0c55185370016038408d8003082e1ba4080810902c2013ca3c89350e3a1a3c34590e30b5a06a2005c0030236000404f8007082e1cf427186e902721e249818537047e130411d933f1622041c1258204800f00040934003843a0006385811b000e002c1bf8359030e006400186ef0002007c47a8d9f15e220fc8c28a81063e439a00fc11b04ba0004003800b06fe0d640c38019003e08c411280030dde1ea443f881506a6208c4108853222a013418f87290e56439c53e8a811ab633445058af1123636dc47c932f0516310422383a5064209fc4e0880b087e16cc76280f9034a0a947fa40198e16046c003800b06fe0d640c3800104ce08c411280030dde00849bc88f51b3e1ca43958af1155628741a9801f000238ac18f81a9000e002c11287a910fe0064145828301ba3fd43f088cb0f3d00860058007030e0004133869b003e08c41128003102a0d4c429801901ba0134394872b0396046c0058359000e08c411280030dde00043d4887f18820aa409b8db705162bc450e8ff4803f058c003c001003e06fc08d802100061bbc000801f007a0c7c8738a831a0a001c0d48a8115e223f4223802305061f843cf878b057a1e9c11b8353150e26fc5308a7d14163344270800b044a19943d48187004a05841f380450da604ac2aa829d0f9a15841288a550aa228dc11a4025800200f4011805312ba06749cb8201029602141b7851701fe137a011c95d00021fa410d8377033608f402881f90176493c45f401f8236001c00184e3003e00940d440218236001c00580030dde1994000869b04ce0674010895d007a00e4100831f004603243428a8115e223f422393970a2e066c1b780532b2a02b2011c201000200f40ce814d051a014c0568bd9096e0752010c6610001001e12e811b00020d4c429881509c200844ae807f035202ac14187e1063e002c0258359030e208411280030dde19940a98c410552001c0b0826707ce0114873921124822a043cc89ed14362bf45788271054e499c662899b044d001e08d83530002138401080ab10a620540a98c4112ba01fc029804b030e002c11280030296001c07f82512046559c1b4402180160d4c0258359030e000c00084e300e6032a005c11b0006002c0108023035200c418f86ef000207cc47a8af11502439c1a9801704cd00c608d84e3004b49a471285248047002c00080970fce000c8ad80a30ada05841338e9d00ce1c742308e47020d008608d800b046200041a9816924de01ec14180a503520c7c00b811b04ba1f841a9807b0ea2208400186ef000221fc0b0826707de01148738597150603b453088a0802f075c13481ed0225002e08d800b00061bbc47a8af115020d4c08d80030dde1994000926f006e014c0d4831f0a4a439c34284e30d36099c06487bc8017046c12e800106a600dc18f81a924de0a0c0b4818710a6208441188150476138400186ef0cca1ea443f827b01e6054c271860518821494390869d14fa2a0c6b28a8102521bcc6ad8a0b14c22a7407685f314ce2b0c48f86c50ec6273c55085b703d6149c36940038002008400b8417000608c4006831f004a0dfc152803106a6046c141841706b20894000800d0352175c13381610ea2002c620844f004600ca018c003004a005c01883528067046c20b818728c63e249c593b50376070a018c4170002002c26b80c6804b005c000800d063e06a42eb802104ce0584001823106a6046c12e8751082e061c000926f00160a0c62083ef0fc2113c24a80232636010c1658af115d62bdc46188c9046e2a046ad8987265637240e74023823609743f083ef0002214c10385bf0b9a21fc40a8821101a04ec2ff86e311f2008c57880ed14be2282010c017000600040cc86ab04220c8c2ba857301fe) (ReplayFast.packedGroup 5 0xa0c00d82310032007c246802101ba166c2238023042a25fc17282ed0d7a0052011c00710d2001c000802d05d619bc062881301ce16fc67380f08043001c2638133042a15ac433864f0389007e00080070006046c009828306ba122c0c8883f0576059477e40198002046c003825d0006004c141801b04620d740068187102e122c2718f1d15e22bcc57b89ef1e46261c7ca8f4d107e212483f825100320dfc06e806f12d9006600380010ada07d478f801901a5006e0038001001a060c136802b003304c406c400d8002097408d8003030e205c009848b0506310400681a9063e006433286ef24d2002c9dc8af115d6232c3c5878d03920bd45558a8114561ca439591cb22861a14250808708be02cc06783a513fe06dc17c89170869006600681870006046c0d484d909c6004c6208283003208c424a844f0b360f6c06e83ef0a62058200cc001000e000c08d81a909b2138c2eb801301fa014c18f828303fa006c00c817b005e17fc3718f4911921d2200cc00700021aac100819d02320952006c0030236001c0c38817003200349348aeb1ab631040108225003e40c40bb84e280430004003800304ba046c40b926915e22a0455586ef0cca004c2458283032e456c271804702c21c8494390e701261bac0e480cd0a82230c0d140198006001c08d8c41030e004c1418231092a113c2cd80dd07de0572006cc41030e000c08d8007102e004c141800d0ada138c78e8af115d628746ad8019044a40c48248fb507ce1abc0b04019800e000411d81f101e604c42e3872e8027046c00180070026105c00c86650dde00840d484d91e92138c34d85fb0e724b647e240198236000c00380010026219420b80190cca1bbc47a8af115562a0401081a9085e0c7c26c8f4922861a14271869b04ce08ac0648ebd0bf6069c39c822d025e01c40924021800e004c4328fe280270004001825d0236061c00c828700260084011822506b21994377926915e22bcc5758aab15023c8c6ad8a0b16be070401281a9085e0c7c8a1800b00ea1a143c689df14a202e411980610009009608d8007030e004c00c802100460d64112802504624cf405884e2804b046c003801924d22bac111805f00ae138a011c00704e6408c01240218006097408d8013030e006462086650dde49a45788aeb1ab628ac010822506b20aa4252801f16be33148188c070382372410783a313f23e4c21a845705b10086001811b000e51640d48f4916b2099a00fc003023603ec54540138002000c003811b030e0064143801f035210bc009831f09b2138c0c18021004a0d641bf80271b3e008c48d4027800e046c00184d909c6)) (q (ReplayFast.packedGroup 4 0x2340dc8224801b000c00a811a80170004003811b0006003c62080051222205c009848b0506002c75e82311d86113ca148af315ee3c8c4c38f4d011a18cc3068225001a05841f781e102ea2142006c0030002001c432946d00260a0c75e823106ba1ad40eb940f027e1cfc00e848d0ad618c42e584f51d5a3a7c0ec83cf01be051a005c003023600040038005102e105c27186e91882004c1418009044a23ec118846b0cca21942b6907f056e0f1c2d9880d239a04f42fa871d00ee33ac7e2831b20ae140ca38822d049a0392004c1b9000d0016000825d000e046c00188170026122c1418187001a108400881a901fa006400484e3002e08941ac831f00161994377926903921e2c3c68f4915e22bcc57587290e56099c5408f231ab6282c159868516be01d422f89c314a2033c58480050b6609e40db40178006046c0008007003200242718013002203f40d486650dde3d241338167002d00660008007001a004c00c8183007d0066001811b002200563a781a88023000c12e811b000e005400484e3030e004c141801106b205dc0e44011832e001a004c0010006046c12e8187102e004c245828315161ba4390941515e22b345558665039206048e6801111861d2401487a10a8216dc117823714de00240ab8062802b000c08d800d0026) (q (ReplayFast.packedGroup 2 0x400280091d7a08c40098283001a123400584cb01ba166c22384cf099a219420b83c704fa2034221813d0c0d00360008007000a002475e800b10ca0502004c00500160024050800700160014009822304da12ec1ad83c51f764062005c0030236001c002801305063104005800d1d7a08c47618af7130e) (ReplayFast.packedGroup 1 0x6a6001c0008013000a002c00692d900063ab4101856b01f9000e08d8003000e))))))))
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
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H3_R1_H4_R1_H4_R1_H2_R1_H2_R1_H1_R1_H1_R1_H3_R1_H2_R1_H3_R1.H2 := by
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
  have Z428 := (m.upC 9 0 [8, 13, 41] (by decide))
  have Z431 := (m.upC 9 0 [8, 25, 41] (by decide))
  have Z433 := (m.upC 9 0 [11, 13, 25] (by decide))
  have Z434 := (m.upC 9 0 [11, 13, 41] (by decide))
  have Z437 := (m.upC 9 0 [11, 25, 41] (by decide))
  have Z440 := (m.upC 9 0 [13, 25, 41] (by decide))
  have Z442 := (m.lowC 9 0 [8, 11, 13, 1, 25] (by decide))
  have Z448 := (m.upC 9 1 [8, 11, 13] (by decide))
  have Z450 := (m.upC 9 1 [8, 11, 25] (by decide))
  have Z453 := (m.upC 9 1 [8, 13, 25] (by decide))
  have Z459 := (m.upC 9 1 [11, 13, 25] (by decide))
  have Z469 := (m.lowC 9 1 [8, 11, 13, 1, 41] (by decide))
  have Z472 := (m.lowC 9 1 [8, 13, 1, 25, 41] (by decide))
  have Z473 := (m.lowC 9 1 [11, 13, 1, 25, 41] (by decide))
  have Z474 := (m.sepC 10 (by decide))
  have Z477 := (m.upC 10 0 [11, 8, 26] (by decide))
  have Z480 := (m.upC 10 0 [11, 14, 26] (by decide))
  have Z486 := (m.upC 10 0 [8, 14, 26] (by decide))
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
  have Z527 := (m.sepC 11 (by decide))
  have Z528 := (m.upC 11 0 [10, 9, 15] (by decide))
  have Z530 := (m.upC 11 0 [10, 9, 27] (by decide))
  have Z531 := (m.upC 11 0 [10, 9, 43] (by decide))
  have Z533 := (m.upC 11 0 [10, 15, 27] (by decide))
  have Z534 := (m.upC 11 0 [10, 15, 43] (by decide))
  have Z537 := (m.upC 11 0 [10, 27, 43] (by decide))
  have Z539 := (m.upC 11 0 [9, 15, 27] (by decide))
  have Z540 := (m.upC 11 0 [9, 15, 43] (by decide))
  have Z543 := (m.upC 11 0 [9, 27, 43] (by decide))
  have Z548 := (m.lowC 11 0 [10, 9, 15, 3, 27] (by decide))
  have Z549 := (m.lowC 11 0 [10, 9, 15, 3, 43] (by decide))
  have Z550 := (m.lowC 11 0 [10, 9, 15, 27, 43] (by decide))
  have Z551 := (m.lowC 11 0 [10, 9, 3, 27, 43] (by decide))
  have Z552 := (m.lowC 11 0 [10, 15, 3, 27, 43] (by decide))
  have Z553 := (m.lowC 11 0 [9, 15, 3, 27, 43] (by decide))
  have Z554 := (m.upC 11 1 [10, 9, 15] (by decide))
  have Z559 := (m.upC 11 1 [10, 15, 27] (by decide))
  have Z560 := (m.upC 11 1 [10, 15, 43] (by decide))
  have Z561 := (m.upC 11 1 [10, 3, 27] (by decide))
  have Z562 := (m.upC 11 1 [10, 3, 43] (by decide))
  have Z563 := (m.upC 11 1 [10, 27, 43] (by decide))
  have Z564 := (m.upC 11 1 [9, 15, 3] (by decide))
  have Z566 := (m.upC 11 1 [9, 15, 43] (by decide))
  have Z567 := (m.upC 11 1 [9, 3, 27] (by decide))
  have Z569 := (m.upC 11 1 [9, 27, 43] (by decide))
  have Z570 := (m.upC 11 1 [15, 3, 27] (by decide))
  have Z574 := (m.lowC 11 1 [10, 9, 15, 3, 27] (by decide))
  have Z575 := (m.lowC 11 1 [10, 9, 15, 3, 43] (by decide))
  have Z576 := (m.lowC 11 1 [10, 9, 15, 27, 43] (by decide))
  have Z577 := (m.lowC 11 1 [10, 9, 3, 27, 43] (by decide))
  have Z578 := (m.lowC 11 1 [10, 15, 3, 27, 43] (by decide))
  have Z579 := (m.lowC 11 1 [9, 15, 3, 27, 43] (by decide))
  have Z580 := (m.sepC 12 (by decide))
  have Z583 := (m.upC 12 0 [13, 14, 28] (by decide))
  have Z584 := (m.upC 12 0 [13, 14, 44] (by decide))
  have Z586 := (m.upC 12 0 [13, 8, 28] (by decide))
  have Z587 := (m.upC 12 0 [13, 8, 44] (by decide))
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
  have Z616 := (m.upC 12 1 [13, 28, 44] (by decide))
  have Z618 := (m.upC 12 1 [14, 8, 28] (by decide))
  have Z619 := (m.upC 12 1 [14, 8, 44] (by decide))
  have Z622 := (m.upC 12 1 [14, 28, 44] (by decide))
  have Z625 := (m.upC 12 1 [8, 28, 44] (by decide))
  have Z627 := (m.lowC 12 1 [13, 14, 8, 4, 28] (by decide))
  have Z628 := (m.lowC 12 1 [13, 14, 8, 4, 44] (by decide))
  have Z630 := (m.lowC 12 1 [13, 14, 4, 28, 44] (by decide))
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
  have Z743 := (m.upC 15 0 [14, 13, 47] (by decide))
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
  have Z769 := (m.upC 15 1 [14, 13, 47] (by decide))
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
  have Z790 := (m.lowC 15 1 [14, 11, 7, 31, 47] (by decide))
  have Z791 := (m.lowC 15 1 [13, 11, 7, 31, 47] (by decide))
  have Z792 := (m.sepC 16 (by decide))
  have Z795 := (m.upC 16 0 [17, 18, 0] (by decide))
  have Z798 := (m.upC 16 0 [17, 20, 0] (by decide))
  have Z800 := (m.upC 16 0 [17, 24, 0] (by decide))
  have Z802 := (m.upC 16 0 [17, 0, 48] (by decide))
  have Z804 := (m.upC 16 0 [18, 20, 0] (by decide))
  have Z806 := (m.upC 16 0 [18, 24, 0] (by decide))
  have Z808 := (m.upC 16 0 [18, 0, 48] (by decide))
  have Z809 := (m.upC 16 0 [20, 24, 0] (by decide))
  have Z811 := (m.upC 16 0 [20, 0, 48] (by decide))
  have Z814 := (m.lowC 16 0 [17, 18, 20, 24, 48] (by decide))
  have Z821 := (m.upC 16 1 [17, 18, 0] (by decide))
  have Z824 := (m.upC 16 1 [17, 20, 0] (by decide))
  have Z830 := (m.upC 16 1 [18, 20, 0] (by decide))
  have Z840 := (m.lowC 16 1 [17, 18, 20, 24, 48] (by decide))
  have Z845 := (m.sepC 17 (by decide))
  have Z847 := (m.upC 17 0 [16, 19, 25] (by decide))
  have Z849 := (m.upC 17 0 [16, 19, 49] (by decide))
  have Z852 := (m.upC 17 0 [16, 21, 49] (by decide))
  have Z854 := (m.upC 17 0 [16, 25, 49] (by decide))
  have Z856 := (m.upC 17 0 [19, 21, 25] (by decide))
  have Z858 := (m.upC 17 0 [19, 21, 49] (by decide))
  have Z860 := (m.upC 17 0 [19, 25, 49] (by decide))
  have Z863 := (m.upC 17 0 [21, 25, 49] (by decide))
  have Z866 := (m.lowC 17 0 [16, 19, 21, 25, 1] (by decide))
  have Z872 := (m.upC 17 1 [16, 19, 21] (by decide))
  have Z873 := (m.upC 17 1 [16, 19, 25] (by decide))
  have Z876 := (m.upC 17 1 [16, 21, 25] (by decide))
  have Z882 := (m.upC 17 1 [19, 21, 25] (by decide))
  have Z892 := (m.lowC 17 1 [16, 19, 21, 25, 1] (by decide))
  have Z894 := (m.lowC 17 1 [16, 19, 21, 1, 49] (by decide))
  have Z895 := (m.lowC 17 1 [16, 19, 25, 1, 49] (by decide))
  have Z896 := (m.lowC 17 1 [16, 21, 25, 1, 49] (by decide))
  have Z897 := (m.lowC 17 1 [19, 21, 25, 1, 49] (by decide))
  have Z898 := (m.sepC 18 (by decide))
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
  have Z953 := (m.upC 19 0 [18, 17, 27] (by decide))
  have Z955 := (m.upC 19 0 [18, 17, 51] (by decide))
  have Z956 := (m.upC 19 0 [18, 23, 27] (by decide))
  have Z957 := (m.upC 19 0 [18, 23, 3] (by decide))
  have Z959 := (m.upC 19 0 [18, 27, 3] (by decide))
  have Z963 := (m.upC 19 0 [17, 23, 3] (by decide))
  have Z965 := (m.upC 19 0 [17, 27, 3] (by decide))
  have Z966 := (m.upC 19 0 [17, 27, 51] (by decide))
  have Z969 := (m.upC 19 0 [23, 27, 51] (by decide))
  have Z972 := (m.lowC 19 0 [18, 17, 23, 27, 3] (by decide))
  have Z973 := (m.lowC 19 0 [18, 17, 23, 27, 51] (by decide))
  have Z974 := (m.lowC 19 0 [18, 17, 23, 3, 51] (by decide))
  have Z975 := (m.lowC 19 0 [18, 17, 27, 3, 51] (by decide))
  have Z976 := (m.lowC 19 0 [18, 23, 27, 3, 51] (by decide))
  have Z977 := (m.lowC 19 0 [17, 23, 27, 3, 51] (by decide))
  have Z978 := (m.upC 19 1 [18, 17, 23] (by decide))
  have Z979 := (m.upC 19 1 [18, 17, 27] (by decide))
  have Z981 := (m.upC 19 1 [18, 17, 51] (by decide))
  have Z982 := (m.upC 19 1 [18, 23, 27] (by decide))
  have Z983 := (m.upC 19 1 [18, 23, 3] (by decide))
  have Z984 := (m.upC 19 1 [18, 23, 51] (by decide))
  have Z986 := (m.upC 19 1 [18, 27, 51] (by decide))
  have Z987 := (m.upC 19 1 [18, 3, 51] (by decide))
  have Z988 := (m.upC 19 1 [17, 23, 27] (by decide))
  have Z989 := (m.upC 19 1 [17, 23, 3] (by decide))
  have Z990 := (m.upC 19 1 [17, 23, 51] (by decide))
  have Z991 := (m.upC 19 1 [17, 27, 3] (by decide))
  have Z992 := (m.upC 19 1 [17, 27, 51] (by decide))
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
  have Z1057 := (m.sepC 21 (by decide))
  have Z1060 := (m.upC 21 0 [20, 23, 5] (by decide))
  have Z1063 := (m.upC 21 0 [20, 17, 5] (by decide))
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
  have Z1165 := (m.upC 23 0 [22, 21, 31] (by decide))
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
  have Z1190 := (m.upC 23 1 [22, 21, 19] (by decide))
  have Z1191 := (m.upC 23 1 [22, 21, 31] (by decide))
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
  have Z1215 := (m.lowC 23 1 [21, 19, 31, 7, 55] (by decide))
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
  have Z1271 := (m.upC 25 0 [24, 27, 17] (by decide))
  have Z1274 := (m.upC 25 0 [24, 29, 17] (by decide))
  have Z1275 := (m.upC 25 0 [24, 29, 9] (by decide))
  have Z1277 := (m.upC 25 0 [24, 17, 9] (by decide))
  have Z1280 := (m.upC 25 0 [27, 29, 17] (by decide))
  have Z1281 := (m.upC 25 0 [27, 29, 9] (by decide))
  have Z1283 := (m.upC 25 0 [27, 17, 9] (by decide))
  have Z1286 := (m.upC 25 0 [29, 17, 9] (by decide))
  have Z1291 := (m.lowC 25 0 [24, 27, 29, 17, 57] (by decide))
  have Z1292 := (m.lowC 25 0 [24, 27, 29, 9, 57] (by decide))
  have Z1293 := (m.lowC 25 0 [24, 27, 17, 9, 57] (by decide))
  have Z1294 := (m.lowC 25 0 [24, 29, 17, 9, 57] (by decide))
  have Z1295 := (m.lowC 25 0 [27, 29, 17, 9, 57] (by decide))
  have Z1315 := (m.upC 25 1 [17, 9, 57] (by decide))
  have Z1316 := (m.lowC 25 1 [24, 27, 29, 17, 9] (by decide))
  have Z1322 := (m.sepC 26 (by decide))
  have Z1328 := (m.upC 26 0 [27, 30, 10] (by decide))
  have Z1332 := (m.upC 26 0 [27, 10, 58] (by decide))
  have Z1333 := (m.upC 26 0 [24, 30, 18] (by decide))
  have Z1339 := (m.upC 26 0 [30, 18, 10] (by decide))
  have Z1343 := (m.lowC 26 0 [27, 24, 30, 18, 10] (by decide))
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
  have Z1377 := (m.upC 27 0 [26, 25, 19] (by decide))
  have Z1378 := (m.upC 27 0 [26, 25, 11] (by decide))
  have Z1380 := (m.upC 27 0 [26, 31, 19] (by decide))
  have Z1381 := (m.upC 27 0 [26, 31, 11] (by decide))
  have Z1383 := (m.upC 27 0 [26, 19, 11] (by decide))
  have Z1386 := (m.upC 27 0 [25, 31, 19] (by decide))
  have Z1387 := (m.upC 27 0 [25, 31, 11] (by decide))
  have Z1389 := (m.upC 27 0 [25, 19, 11] (by decide))
  have Z1392 := (m.upC 27 0 [31, 19, 11] (by decide))
  have Z1398 := (m.lowC 27 0 [26, 25, 31, 11, 59] (by decide))
  have Z1400 := (m.lowC 27 0 [26, 31, 19, 11, 59] (by decide))
  have Z1402 := (m.upC 27 1 [26, 25, 31] (by decide))
  have Z1403 := (m.upC 27 1 [26, 25, 19] (by decide))
  have Z1404 := (m.upC 27 1 [26, 25, 11] (by decide))
  have Z1405 := (m.upC 27 1 [26, 25, 59] (by decide))
  have Z1406 := (m.upC 27 1 [26, 31, 19] (by decide))
  have Z1407 := (m.upC 27 1 [26, 31, 11] (by decide))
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
  have Z1418 := (m.upC 27 1 [31, 19, 11] (by decide))
  have Z1419 := (m.upC 27 1 [31, 19, 59] (by decide))
  have Z1420 := (m.upC 27 1 [31, 11, 59] (by decide))
  have Z1421 := (m.upC 27 1 [19, 11, 59] (by decide))
  have Z1425 := (m.lowC 27 1 [26, 25, 19, 11, 59] (by decide))
  have Z1427 := (m.lowC 27 1 [25, 31, 19, 11, 59] (by decide))
  have Z1428 := (m.sepC 28 (by decide))
  have Z1431 := (m.upC 28 0 [29, 30, 12] (by decide))
  have Z1434 := (m.upC 28 0 [29, 24, 12] (by decide))
  have Z1440 := (m.upC 28 0 [30, 24, 12] (by decide))
  have Z1442 := (m.upC 28 0 [30, 20, 12] (by decide))
  have Z1449 := (m.lowC 28 0 [29, 30, 24, 20, 12] (by decide))
  have Z1450 := (m.lowC 28 0 [29, 30, 24, 20, 60] (by decide))
  have Z1451 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
  have Z1452 := (m.lowC 28 0 [29, 30, 20, 12, 60] (by decide))
  have Z1453 := (m.lowC 28 0 [29, 24, 20, 12, 60] (by decide))
  have Z1454 := (m.lowC 28 0 [30, 24, 20, 12, 60] (by decide))
  have Z1457 := (m.upC 28 1 [29, 30, 12] (by decide))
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
  have Z1508 := (m.upC 29 1 [28, 31, 25] (by decide))
  have Z1509 := (m.upC 29 1 [28, 31, 21] (by decide))
  have Z1510 := (m.upC 29 1 [28, 31, 13] (by decide))
  have Z1511 := (m.upC 29 1 [28, 31, 61] (by decide))
  have Z1512 := (m.upC 29 1 [28, 25, 21] (by decide))
  have Z1513 := (m.upC 29 1 [28, 25, 13] (by decide))
  have Z1516 := (m.upC 29 1 [28, 21, 61] (by decide))
  have Z1517 := (m.upC 29 1 [28, 13, 61] (by decide))
  have Z1518 := (m.upC 29 1 [31, 25, 21] (by decide))
  have Z1519 := (m.upC 29 1 [31, 25, 13] (by decide))
  have Z1522 := (m.upC 29 1 [31, 21, 61] (by decide))
  have Z1523 := (m.upC 29 1 [31, 13, 61] (by decide))
  have Z1528 := (m.lowC 29 1 [28, 31, 25, 21, 13] (by decide))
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
  have Z1547 := (m.upC 30 0 [28, 26, 62] (by decide))
  have Z1549 := (m.upC 30 0 [28, 22, 62] (by decide))
  have Z1550 := (m.upC 30 0 [28, 14, 62] (by decide))
  have Z1552 := (m.upC 30 0 [26, 22, 62] (by decide))
  have Z1553 := (m.upC 30 0 [26, 14, 62] (by decide))
  have Z1555 := (m.lowC 30 0 [31, 28, 26, 22, 14] (by decide))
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
  have Z1614 := (m.upC 31 1 [30, 29, 27] (by decide))
  have Z1615 := (m.upC 31 1 [30, 29, 23] (by decide))
  have Z1616 := (m.upC 31 1 [30, 29, 15] (by decide))
  have Z1618 := (m.upC 31 1 [30, 27, 23] (by decide))
  have Z1620 := (m.upC 31 1 [30, 27, 63] (by decide))
  have Z1622 := (m.upC 31 1 [30, 23, 63] (by decide))
  have Z1623 := (m.upC 31 1 [30, 15, 63] (by decide))
  have Z1624 := (m.upC 31 1 [29, 27, 23] (by decide))
  have Z1627 := (m.upC 31 1 [29, 23, 15] (by decide))
  have Z1628 := (m.upC 31 1 [29, 23, 63] (by decide))
  have Z1629 := (m.upC 31 1 [29, 15, 63] (by decide))
  have Z1633 := (m.upC 31 1 [23, 15, 63] (by decide))
  have Z1634 := (m.lowC 31 1 [30, 29, 27, 23, 15] (by decide))
  have Z1635 := (m.lowC 31 1 [30, 29, 27, 23, 63] (by decide))
  have Z1636 := (m.lowC 31 1 [30, 29, 27, 15, 63] (by decide))
  have Z1637 := (m.lowC 31 1 [30, 29, 23, 15, 63] (by decide))
  have Z1638 := (m.lowC 31 1 [30, 27, 23, 15, 63] (by decide))
  have Z1639 := (m.lowC 31 1 [29, 27, 23, 15, 63] (by decide))
  have Z1640 := (m.sepC 32 (by decide))
  have Z1644 := (m.upC 32 0 [33, 34, 0] (by decide))
  have Z1649 := (m.upC 32 0 [33, 40, 0] (by decide))
  have Z1650 := (m.upC 32 0 [33, 48, 0] (by decide))
  have Z1653 := (m.upC 32 0 [34, 36, 0] (by decide))
  have Z1655 := (m.upC 32 0 [34, 40, 0] (by decide))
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
  have Z1720 := (m.upC 33 1 [32, 35, 37] (by decide))
  have Z1742 := (m.lowC 33 1 [32, 35, 37, 49, 1] (by decide))
  have Z1743 := (m.lowC 33 1 [32, 35, 41, 49, 1] (by decide))
  have Z1744 := (m.lowC 33 1 [32, 37, 41, 49, 1] (by decide))
  have Z1745 := (m.lowC 33 1 [35, 37, 41, 49, 1] (by decide))
  have Z1746 := (m.sepC 34 (by decide))
  have Z1749 := (m.upC 34 0 [35, 32, 50] (by decide))
  have Z1752 := (m.upC 34 0 [35, 38, 50] (by decide))
  have Z1758 := (m.upC 34 0 [32, 38, 50] (by decide))
  have Z1768 := (m.lowC 34 0 [35, 32, 38, 42, 2] (by decide))
  have Z1770 := (m.lowC 34 0 [35, 32, 42, 50, 2] (by decide))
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
  have Z1795 := (m.lowC 34 1 [35, 32, 38, 50, 2] (by decide))
  have Z1799 := (m.sepC 35 (by decide))
  have Z1800 := (m.upC 35 0 [34, 33, 39] (by decide))
  have Z1803 := (m.upC 35 0 [34, 33, 3] (by decide))
  have Z1808 := (m.upC 35 0 [34, 43, 3] (by decide))
  have Z1820 := (m.lowC 35 0 [34, 33, 39, 43, 51] (by decide))
  have Z1821 := (m.lowC 35 0 [34, 33, 39, 43, 3] (by decide))
  have Z1822 := (m.lowC 35 0 [34, 33, 39, 51, 3] (by decide))
  have Z1823 := (m.lowC 35 0 [34, 33, 43, 51, 3] (by decide))
  have Z1824 := (m.lowC 35 0 [34, 39, 43, 51, 3] (by decide))
  have Z1825 := (m.lowC 35 0 [33, 39, 43, 51, 3] (by decide))
  have Z1828 := (m.upC 35 1 [34, 33, 51] (by decide))
  have Z1829 := (m.upC 35 1 [34, 33, 3] (by decide))
  have Z1830 := (m.upC 35 1 [34, 39, 43] (by decide))
  have Z1831 := (m.upC 35 1 [34, 39, 51] (by decide))
  have Z1832 := (m.upC 35 1 [34, 39, 3] (by decide))
  have Z1833 := (m.upC 35 1 [34, 43, 51] (by decide))
  have Z1834 := (m.upC 35 1 [34, 43, 3] (by decide))
  have Z1835 := (m.upC 35 1 [34, 51, 3] (by decide))
  have Z1837 := (m.upC 35 1 [33, 39, 51] (by decide))
  have Z1839 := (m.upC 35 1 [33, 43, 51] (by decide))
  have Z1841 := (m.upC 35 1 [33, 51, 3] (by decide))
  have Z1842 := (m.upC 35 1 [39, 43, 51] (by decide))
  have Z1844 := (m.upC 35 1 [39, 51, 3] (by decide))
  have Z1846 := (m.lowC 35 1 [34, 33, 39, 43, 51] (by decide))
  have Z1847 := (m.lowC 35 1 [34, 33, 39, 43, 3] (by decide))
  have Z1848 := (m.lowC 35 1 [34, 33, 39, 51, 3] (by decide))
  have Z1849 := (m.lowC 35 1 [34, 33, 43, 51, 3] (by decide))
  have Z1850 := (m.lowC 35 1 [34, 39, 43, 51, 3] (by decide))
  have Z1851 := (m.lowC 35 1 [33, 39, 43, 51, 3] (by decide))
  have Z1852 := (m.sepC 36 (by decide))
  have Z1857 := (m.upC 36 0 [37, 32, 44] (by decide))
  have Z1875 := (m.lowC 36 0 [37, 38, 32, 52, 4] (by decide))
  have Z1876 := (m.lowC 36 0 [37, 38, 44, 52, 4] (by decide))
  have Z1877 := (m.lowC 36 0 [37, 32, 44, 52, 4] (by decide))
  have Z1879 := (m.upC 36 1 [37, 38, 32] (by decide))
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
  have Z2062 := (m.lowC 39 1 [38, 35, 47, 55, 7] (by decide))
  have Z2070 := (m.upC 40 0 [41, 44, 56] (by decide))
  have Z2072 := (m.upC 40 0 [41, 32, 56] (by decide))
  have Z2074 := (m.upC 40 0 [41, 56, 8] (by decide))
  have Z2081 := (m.upC 40 0 [44, 32, 56] (by decide))
  have Z2083 := (m.upC 40 0 [44, 56, 8] (by decide))
  have Z2118 := (m.upC 41 0 [40, 43, 45] (by decide))
  have Z2119 := (m.upC 41 0 [40, 43, 33] (by decide))
  have Z2121 := (m.upC 41 0 [40, 43, 9] (by decide))
  have Z2122 := (m.upC 41 0 [40, 45, 33] (by decide))
  have Z2124 := (m.upC 41 0 [40, 45, 9] (by decide))
  have Z2126 := (m.upC 41 0 [40, 33, 9] (by decide))
  have Z2132 := (m.upC 41 0 [43, 33, 9] (by decide))
  have Z2135 := (m.upC 41 0 [45, 33, 9] (by decide))
  have Z2138 := (m.lowC 41 0 [40, 43, 45, 33, 57] (by decide))
  have Z2140 := (m.lowC 41 0 [40, 43, 45, 57, 9] (by decide))
  have Z2141 := (m.lowC 41 0 [40, 43, 33, 57, 9] (by decide))
  have Z2142 := (m.lowC 41 0 [40, 45, 33, 57, 9] (by decide))
  have Z2143 := (m.lowC 41 0 [43, 45, 33, 57, 9] (by decide))
  have Z2170 := (m.sepC 42 (by decide))
  have Z2201 := (m.upC 42 1 [43, 46, 34] (by decide))
  have Z2203 := (m.upC 42 1 [43, 46, 10] (by decide))
  have Z2205 := (m.upC 42 1 [43, 34, 10] (by decide))
  have Z2214 := (m.upC 42 1 [46, 34, 10] (by decide))
  have Z2217 := (m.lowC 42 1 [43, 40, 46, 34, 58] (by decide))
  have Z2219 := (m.lowC 42 1 [43, 40, 46, 58, 10] (by decide))
  have Z2220 := (m.lowC 42 1 [43, 40, 34, 58, 10] (by decide))
  have Z2221 := (m.lowC 42 1 [43, 46, 34, 58, 10] (by decide))
  have Z2222 := (m.lowC 42 1 [40, 46, 34, 58, 10] (by decide))
  have Z2223 := (m.sepC 43 (by decide))
  have Z2234 := (m.upC 43 0 [41, 47, 35] (by decide))
  have Z2236 := (m.upC 43 0 [41, 47, 11] (by decide))
  have Z2238 := (m.upC 43 0 [41, 35, 11] (by decide))
  have Z2241 := (m.upC 43 0 [47, 35, 11] (by decide))
  have Z2248 := (m.lowC 43 0 [42, 47, 35, 59, 11] (by decide))
  have Z2254 := (m.upC 43 1 [42, 47, 35] (by decide))
  have Z2255 := (m.upC 43 1 [42, 47, 59] (by decide))
  have Z2256 := (m.upC 43 1 [42, 47, 11] (by decide))
  have Z2257 := (m.upC 43 1 [42, 35, 59] (by decide))
  have Z2258 := (m.upC 43 1 [42, 35, 11] (by decide))
  have Z2259 := (m.upC 43 1 [42, 59, 11] (by decide))
  have Z2266 := (m.upC 43 1 [47, 35, 59] (by decide))
  have Z2267 := (m.upC 43 1 [47, 35, 11] (by decide))
  have Z2268 := (m.upC 43 1 [47, 59, 11] (by decide))
  have Z2269 := (m.upC 43 1 [35, 59, 11] (by decide))
  have Z2275 := (m.lowC 43 1 [41, 47, 35, 59, 11] (by decide))
  have Z2276 := (m.sepC 44 (by decide))
  have Z2280 := (m.upC 44 0 [45, 46, 12] (by decide))
  have Z2283 := (m.upC 44 0 [45, 40, 12] (by decide))
  have Z2289 := (m.upC 44 0 [46, 40, 12] (by decide))
  have Z2297 := (m.lowC 44 0 [45, 46, 40, 36, 60] (by decide))
  have Z2298 := (m.lowC 44 0 [45, 46, 40, 36, 12] (by decide))
  have Z2299 := (m.lowC 44 0 [45, 46, 40, 60, 12] (by decide))
  have Z2300 := (m.lowC 44 0 [45, 46, 36, 60, 12] (by decide))
  have Z2301 := (m.lowC 44 0 [45, 40, 36, 60, 12] (by decide))
  have Z2304 := (m.upC 44 1 [45, 46, 36] (by decide))
  have Z2306 := (m.upC 44 1 [45, 46, 12] (by decide))
  have Z2311 := (m.upC 44 1 [45, 36, 12] (by decide))
  have Z2317 := (m.upC 44 1 [46, 36, 12] (by decide))
  have Z2323 := (m.lowC 44 1 [45, 46, 40, 36, 60] (by decide))
  have Z2324 := (m.lowC 44 1 [45, 46, 40, 36, 12] (by decide))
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
  have Z2357 := (m.upC 45 1 [44, 47, 37] (by decide))
  have Z2358 := (m.upC 45 1 [44, 47, 61] (by decide))
  have Z2359 := (m.upC 45 1 [44, 47, 13] (by decide))
  have Z2363 := (m.upC 45 1 [44, 37, 61] (by decide))
  have Z2365 := (m.upC 45 1 [44, 61, 13] (by decide))
  have Z2369 := (m.upC 45 1 [47, 37, 61] (by decide))
  have Z2371 := (m.upC 45 1 [47, 61, 13] (by decide))
  have Z2376 := (m.lowC 45 1 [44, 47, 41, 37, 61] (by decide))
  have Z2377 := (m.lowC 45 1 [44, 47, 41, 37, 13] (by decide))
  have Z2378 := (m.lowC 45 1 [44, 47, 41, 61, 13] (by decide))
  have Z2380 := (m.lowC 45 1 [44, 41, 37, 61, 13] (by decide))
  have Z2381 := (m.lowC 45 1 [47, 41, 37, 61, 13] (by decide))
  have Z2382 := (m.sepC 46 (by decide))
  have Z2384 := (m.upC 46 0 [47, 44, 38] (by decide))
  have Z2385 := (m.upC 46 0 [47, 44, 62] (by decide))
  have Z2386 := (m.upC 46 0 [47, 44, 14] (by decide))
  have Z2390 := (m.upC 46 0 [47, 38, 62] (by decide))
  have Z2392 := (m.upC 46 0 [47, 62, 14] (by decide))
  have Z2396 := (m.upC 46 0 [44, 38, 62] (by decide))
  have Z2398 := (m.upC 46 0 [44, 62, 14] (by decide))
  have Z2404 := (m.lowC 46 0 [47, 44, 42, 38, 14] (by decide))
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
  have Z2432 := (m.lowC 46 1 [47, 44, 38, 62, 14] (by decide))
  have Z2435 := (m.sepC 47 (by decide))
  have Z2436 := (m.upC 47 0 [46, 45, 43] (by decide))
  have Z2437 := (m.upC 47 0 [46, 45, 39] (by decide))
  have Z2439 := (m.upC 47 0 [46, 45, 15] (by decide))
  have Z2440 := (m.upC 47 0 [46, 43, 39] (by decide))
  have Z2442 := (m.upC 47 0 [46, 43, 15] (by decide))
  have Z2448 := (m.upC 47 0 [45, 43, 15] (by decide))
  have Z2450 := (m.upC 47 0 [45, 39, 15] (by decide))
  have Z2456 := (m.lowC 47 0 [46, 45, 43, 39, 63] (by decide))
  have Z2458 := (m.lowC 47 0 [46, 45, 43, 63, 15] (by decide))
  have Z2459 := (m.lowC 47 0 [46, 45, 39, 63, 15] (by decide))
  have Z2460 := (m.lowC 47 0 [46, 43, 39, 63, 15] (by decide))
  have Z2461 := (m.lowC 47 0 [45, 43, 39, 63, 15] (by decide))
  have Z2469 := (m.upC 47 1 [46, 39, 63] (by decide))
  have Z2470 := (m.upC 47 1 [46, 39, 15] (by decide))
  have Z2471 := (m.upC 47 1 [46, 63, 15] (by decide))
  have Z2472 := (m.upC 47 1 [45, 43, 39] (by decide))
  have Z2473 := (m.upC 47 1 [45, 43, 63] (by decide))
  have Z2474 := (m.upC 47 1 [45, 43, 15] (by decide))
  have Z2476 := (m.upC 47 1 [45, 39, 15] (by decide))
  have Z2477 := (m.upC 47 1 [45, 63, 15] (by decide))
  have Z2479 := (m.upC 47 1 [43, 39, 15] (by decide))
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
  have Z2544 := (m.upC 49 0 [48, 51, 33] (by decide))
  have Z2545 := (m.upC 49 0 [48, 51, 17] (by decide))
  have Z2547 := (m.upC 49 0 [48, 53, 33] (by decide))
  have Z2548 := (m.upC 49 0 [48, 53, 17] (by decide))
  have Z2553 := (m.upC 49 0 [51, 53, 33] (by decide))
  have Z2560 := (m.upC 49 0 [53, 33, 17] (by decide))
  have Z2562 := (m.lowC 49 0 [48, 51, 53, 57, 33] (by decide))
  have Z2563 := (m.lowC 49 0 [48, 51, 53, 57, 17] (by decide))
  have Z2565 := (m.lowC 49 0 [48, 51, 57, 33, 17] (by decide))
  have Z2566 := (m.lowC 49 0 [48, 53, 57, 33, 17] (by decide))
  have Z2567 := (m.lowC 49 0 [51, 53, 57, 33, 17] (by decide))
  have Z2594 := (m.sepC 50 (by decide))
  have Z2601 := (m.upC 50 0 [51, 54, 18] (by decide))
  have Z2607 := (m.upC 50 0 [48, 54, 18] (by decide))
  have Z2615 := (m.lowC 50 0 [51, 48, 54, 58, 34] (by decide))
  have Z2616 := (m.lowC 50 0 [51, 48, 54, 58, 18] (by decide))
  have Z2617 := (m.lowC 50 0 [51, 48, 54, 34, 18] (by decide))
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
  have Z2650 := (m.upC 51 0 [50, 49, 35] (by decide))
  have Z2651 := (m.upC 51 0 [50, 49, 19] (by decide))
  have Z2653 := (m.upC 51 0 [50, 55, 35] (by decide))
  have Z2654 := (m.upC 51 0 [50, 55, 19] (by decide))
  have Z2657 := (m.upC 51 0 [50, 35, 19] (by decide))
  have Z2659 := (m.upC 51 0 [49, 55, 35] (by decide))
  have Z2660 := (m.upC 51 0 [49, 55, 19] (by decide))
  have Z2663 := (m.upC 51 0 [49, 35, 19] (by decide))
  have Z2666 := (m.upC 51 0 [55, 35, 19] (by decide))
  have Z2678 := (m.upC 51 1 [50, 55, 59] (by decide))
  have Z2679 := (m.upC 51 1 [50, 55, 35] (by decide))
  have Z2680 := (m.upC 51 1 [50, 55, 19] (by decide))
  have Z2681 := (m.upC 51 1 [50, 59, 35] (by decide))
  have Z2682 := (m.upC 51 1 [50, 59, 19] (by decide))
  have Z2683 := (m.upC 51 1 [50, 35, 19] (by decide))
  have Z2690 := (m.upC 51 1 [55, 59, 35] (by decide))
  have Z2691 := (m.upC 51 1 [55, 59, 19] (by decide))
  have Z2692 := (m.upC 51 1 [55, 35, 19] (by decide))
  have Z2693 := (m.upC 51 1 [59, 35, 19] (by decide))
  have Z2694 := (m.lowC 51 1 [50, 49, 55, 59, 35] (by decide))
  have Z2695 := (m.lowC 51 1 [50, 49, 55, 59, 19] (by decide))
  have Z2696 := (m.lowC 51 1 [50, 49, 55, 35, 19] (by decide))
  have Z2697 := (m.lowC 51 1 [50, 49, 59, 35, 19] (by decide))
  have Z2699 := (m.lowC 51 1 [49, 55, 59, 35, 19] (by decide))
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
  have Z2764 := (m.upC 53 0 [55, 49, 61] (by decide))
  have Z2765 := (m.upC 53 0 [55, 49, 37] (by decide))
  have Z2766 := (m.upC 53 0 [55, 49, 21] (by decide))
  have Z2767 := (m.upC 53 0 [55, 61, 37] (by decide))
  have Z2768 := (m.upC 53 0 [55, 61, 21] (by decide))
  have Z2770 := (m.upC 53 0 [49, 61, 37] (by decide))
  have Z2771 := (m.upC 53 0 [49, 61, 21] (by decide))
  have Z2777 := (m.lowC 53 0 [52, 55, 61, 37, 21] (by decide))
  have Z2781 := (m.upC 53 1 [52, 55, 61] (by decide))
  have Z2782 := (m.upC 53 1 [52, 55, 37] (by decide))
  have Z2783 := (m.upC 53 1 [52, 55, 21] (by decide))
  have Z2787 := (m.upC 53 1 [52, 61, 37] (by decide))
  have Z2788 := (m.upC 53 1 [52, 61, 21] (by decide))
  have Z2793 := (m.upC 53 1 [55, 61, 37] (by decide))
  have Z2794 := (m.upC 53 1 [55, 61, 21] (by decide))
  have Z2800 := (m.lowC 53 1 [52, 55, 49, 61, 37] (by decide))
  have Z2801 := (m.lowC 53 1 [52, 55, 49, 61, 21] (by decide))
  have Z2802 := (m.lowC 53 1 [52, 55, 49, 37, 21] (by decide))
  have Z2804 := (m.lowC 53 1 [52, 49, 61, 37, 21] (by decide))
  have Z2805 := (m.lowC 53 1 [55, 49, 61, 37, 21] (by decide))
  have Z2806 := (m.sepC 54 (by decide))
  have Z2811 := (m.upC 54 0 [55, 50, 62] (by decide))
  have Z2812 := (m.upC 54 0 [55, 50, 38] (by decide))
  have Z2813 := (m.upC 54 0 [55, 50, 22] (by decide))
  have Z2814 := (m.upC 54 0 [55, 62, 38] (by decide))
  have Z2815 := (m.upC 54 0 [55, 62, 22] (by decide))
  have Z2823 := (m.upC 54 0 [50, 62, 38] (by decide))
  have Z2824 := (m.upC 54 0 [50, 62, 22] (by decide))
  have Z2829 := (m.lowC 54 0 [55, 52, 50, 38, 22] (by decide))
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
  have Z2860 := (m.upC 55 0 [54, 53, 51] (by decide))
  have Z2862 := (m.upC 55 0 [54, 53, 39] (by decide))
  have Z2863 := (m.upC 55 0 [54, 53, 23] (by decide))
  have Z2865 := (m.upC 55 0 [54, 51, 39] (by decide))
  have Z2866 := (m.upC 55 0 [54, 51, 23] (by decide))
  have Z2869 := (m.upC 55 0 [54, 39, 23] (by decide))
  have Z2875 := (m.upC 55 0 [53, 39, 23] (by decide))
  have Z2878 := (m.upC 55 0 [51, 39, 23] (by decide))
  have Z2880 := (m.lowC 55 0 [54, 53, 51, 63, 39] (by decide))
  have Z2881 := (m.lowC 55 0 [54, 53, 51, 63, 23] (by decide))
  have Z2882 := (m.lowC 55 0 [54, 53, 51, 39, 23] (by decide))
  have Z2883 := (m.lowC 55 0 [54, 53, 63, 39, 23] (by decide))
  have Z2884 := (m.lowC 55 0 [54, 51, 63, 39, 23] (by decide))
  have Z2885 := (m.lowC 55 0 [53, 51, 63, 39, 23] (by decide))
  have Z2886 := (m.upC 55 1 [54, 53, 51] (by decide))
  have Z2887 := (m.upC 55 1 [54, 53, 63] (by decide))
  have Z2888 := (m.upC 55 1 [54, 53, 39] (by decide))
  have Z2890 := (m.upC 55 1 [54, 51, 63] (by decide))
  have Z2891 := (m.upC 55 1 [54, 51, 39] (by decide))
  have Z2892 := (m.upC 55 1 [54, 51, 23] (by decide))
  have Z2893 := (m.upC 55 1 [54, 63, 39] (by decide))
  have Z2894 := (m.upC 55 1 [54, 63, 23] (by decide))
  have Z2896 := (m.upC 55 1 [53, 51, 63] (by decide))
  have Z2897 := (m.upC 55 1 [53, 51, 39] (by decide))
  have Z2898 := (m.upC 55 1 [53, 51, 23] (by decide))
  have Z2899 := (m.upC 55 1 [53, 63, 39] (by decide))
  have Z2902 := (m.upC 55 1 [51, 63, 39] (by decide))
  have Z2906 := (m.lowC 55 1 [54, 53, 51, 63, 39] (by decide))
  have Z2907 := (m.lowC 55 1 [54, 53, 51, 63, 23] (by decide))
  have Z2908 := (m.lowC 55 1 [54, 53, 51, 39, 23] (by decide))
  have Z2909 := (m.lowC 55 1 [54, 53, 63, 39, 23] (by decide))
  have Z2910 := (m.lowC 55 1 [54, 51, 63, 39, 23] (by decide))
  have Z2911 := (m.lowC 55 1 [53, 51, 63, 39, 23] (by decide))
  have Z2912 := (m.pinC 56 0 (by decide))
  have Z2913 := (m.pinC 56 1 (by decide))
  have Z2920 := (m.upC 56 0 [58, 48] (by decide))
  have Z2921 := (m.upC 56 0 [58, 40] (by decide))
  have Z2922 := (m.upC 56 0 [58, 24] (by decide))
  have Z2926 := (m.upC 56 0 [48, 40] (by decide))
  have Z2927 := (m.upC 56 0 [48, 24] (by decide))
  have Z2928 := (m.upC 56 0 [40, 24] (by decide))
  have Z2929 := (m.lowC 56 0 [57, 58, 60, 48, 40, 24] (by decide))
  have Z2930 := (m.upC 56 1 [57, 58] (by decide))
  have Z2931 := (m.upC 56 1 [57, 60] (by decide))
  have Z2932 := (m.upC 56 1 [57, 48] (by decide))
  have Z2933 := (m.upC 56 1 [57, 40] (by decide))
  have Z2934 := (m.upC 56 1 [57, 24] (by decide))
  have Z2973 := (m.upC 57 1 [56, 59, 61] (by decide))
  have Z2976 := (m.upC 57 1 [56, 59, 25] (by decide))
  have Z2979 := (m.upC 57 1 [56, 61, 25] (by decide))
  have Z2998 := (m.lowC 57 1 [59, 61, 49, 41, 25] (by decide))
  have Z3010 := (m.upC 58 0 [56, 62, 50] (by decide))
  have Z3012 := (m.upC 58 0 [56, 62, 26] (by decide))
  have Z3014 := (m.upC 58 0 [56, 50, 26] (by decide))
  have Z3089 := (m.upC 59 1 [57, 63, 51] (by decide))
  have Z3090 := (m.upC 59 1 [57, 63, 43] (by decide))
  have Z3091 := (m.upC 59 1 [57, 63, 27] (by decide))
  have Z3092 := (m.upC 59 1 [57, 51, 43] (by decide))
  have Z3093 := (m.upC 59 1 [57, 51, 27] (by decide))
  have Z3094 := (m.upC 59 1 [57, 43, 27] (by decide))
  have Z3095 := (m.upC 59 1 [63, 51, 43] (by decide))
  have Z3096 := (m.upC 59 1 [63, 51, 27] (by decide))
  have Z3097 := (m.upC 59 1 [63, 43, 27] (by decide))
  have Z3103 := (m.lowC 59 1 [58, 63, 51, 43, 27] (by decide))
  have Z3158 := (m.sepC 61 (by decide))
  have Z3179 := (m.lowC 61 0 [60, 63, 57, 53, 45] (by decide))
  have Z3180 := (m.lowC 61 0 [60, 63, 57, 53, 29] (by decide))
  have Z3181 := (m.lowC 61 0 [60, 63, 57, 45, 29] (by decide))
  have Z3182 := (m.lowC 61 0 [60, 63, 53, 45, 29] (by decide))
  have Z3183 := (m.lowC 61 0 [60, 57, 53, 45, 29] (by decide))
  have Z3184 := (m.lowC 61 0 [63, 57, 53, 45, 29] (by decide))
  have Z3195 := (m.upC 61 1 [63, 57, 53] (by decide))
  have Z3196 := (m.upC 61 1 [63, 57, 45] (by decide))
  have Z3197 := (m.upC 61 1 [63, 57, 29] (by decide))
  have Z3198 := (m.upC 61 1 [63, 53, 45] (by decide))
  have Z3201 := (m.upC 61 1 [57, 53, 45] (by decide))
  have Z3202 := (m.upC 61 1 [57, 53, 29] (by decide))
  have Z3203 := (m.upC 61 1 [57, 45, 29] (by decide))
  have Z3208 := (m.lowC 61 1 [60, 63, 53, 45, 29] (by decide))
  have Z3211 := (m.sepC 62 (by decide))
  have Z3228 := (m.upC 62 0 [58, 54, 46] (by decide))
  have Z3230 := (m.upC 62 0 [58, 46, 30] (by decide))
  have Z3231 := (m.upC 62 0 [54, 46, 30] (by decide))
  have Z3232 := (m.lowC 62 0 [63, 60, 58, 54, 46] (by decide))
  have Z3233 := (m.lowC 62 0 [63, 60, 58, 54, 30] (by decide))
  have Z3234 := (m.lowC 62 0 [63, 60, 58, 46, 30] (by decide))
  have Z3235 := (m.lowC 62 0 [63, 60, 54, 46, 30] (by decide))
  have Z3236 := (m.lowC 62 0 [63, 58, 54, 46, 30] (by decide))
  have Z3237 := (m.lowC 62 0 [60, 58, 54, 46, 30] (by decide))
  have Z3245 := (m.upC 62 1 [63, 54, 46] (by decide))
  have Z3246 := (m.upC 62 1 [63, 54, 30] (by decide))
  have Z3247 := (m.upC 62 1 [63, 46, 30] (by decide))
  have Z3258 := (m.lowC 62 1 [63, 60, 58, 54, 46] (by decide))
  have Z3259 := (m.lowC 62 1 [63, 60, 58, 54, 30] (by decide))
  have Z3260 := (m.lowC 62 1 [63, 60, 58, 46, 30] (by decide))
  have Z3261 := (m.lowC 62 1 [63, 60, 54, 46, 30] (by decide))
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
  have Z3306 := (m.upC 63 1 [61, 47, 31] (by decide))
  have Z3307 := (m.upC 63 1 [59, 55, 47] (by decide))
  have Z3308 := (m.upC 63 1 [59, 55, 31] (by decide))
  have Z3309 := (m.upC 63 1 [59, 47, 31] (by decide))
  have Z3310 := (m.upC 63 1 [55, 47, 31] (by decide))
  have Z3311 := (m.lowC 63 1 [62, 61, 59, 55, 47] (by decide))
  have Z3313 := (m.lowC 63 1 [62, 61, 59, 47, 31] (by decide))
  have Z3314 := (m.lowC 63 1 [62, 61, 55, 47, 31] (by decide))
  have Z3315 := (m.lowC 63 1 [62, 59, 55, 47, 31] (by decide))
  have Z3316 := (m.lowC 63 1 [61, 59, 55, 47, 31] (by decide))
  have Z3317 := (m.bitC 0 0 (by decide))
  have Z3318 := (m.conC 0 (by decide))
  have Z3319 := (m.bitC 0 1 (by decide))
  have Z3320 := (m.conC 1 (by decide))
  have Z3321 := (m.bitC 0 2 (by decide))
  have Z3322 := (m.conC 2 (by decide))
  have Z3323 := (m.bitC 0 3 (by decide))
  have Z3324 := (m.conC 3 (by decide))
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
  have Z3417 := (m.bitC 9 3 (by decide))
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
  have Z3458 := (m.bitC 13 5 (by decide))
  have Z3469 := (m.bitC 15 0 (by decide))
  have Z3470 := (m.bitC 15 1 (by decide))
  have Z3471 := (m.bitC 15 2 (by decide))
  have Z3472 := (m.bitC 15 3 (by decide))
  have Z3477 := (m.bitC 16 0 (by decide))
  have Z3479 := (m.bitC 16 1 (by decide))
  have Z3481 := (m.bitC 16 2 (by decide))
  have Z3483 := (m.bitC 16 3 (by decide))
  have Z3488 := (m.bitC 17 0 (by decide))
  have Z3489 := (m.bitC 17 1 (by decide))
  have Z3491 := (m.bitC 17 2 (by decide))
  have Z3495 := (m.bitC 17 4 (by decide))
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
  have Z3531 := (m.bitC 21 3 (by decide))
  have Z3545 := (m.bitC 23 0 (by decide))
  have Z3546 := (m.bitC 23 1 (by decide))
  have Z3547 := (m.bitC 23 2 (by decide))
  have Z3550 := (m.bitC 23 4 (by decide))
  have Z3557 := (m.bitC 24 2 (by decide))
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
  have Z3581 := (m.bitC 27 0 (by decide))
  have Z3582 := (m.bitC 27 1 (by decide))
  have Z3586 := (m.bitC 27 4 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3591 := (m.bitC 28 1 (by decide))
  have Z3593 := (m.bitC 28 2 (by decide))
  have Z3595 := (m.bitC 28 4 (by decide))
  have Z3596 := (m.bitC 28 5 (by decide))
  have Z3598 := (m.bitC 29 0 (by decide))
  have Z3599 := (m.bitC 29 1 (by decide))
  have Z3602 := (m.bitC 29 3 (by decide))
  have Z3603 := (m.bitC 29 4 (by decide))
  have Z3606 := (m.bitC 30 0 (by decide))
  have Z3610 := (m.bitC 30 3 (by decide))
  have Z3611 := (m.bitC 30 4 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3614 := (m.bitC 31 0 (by decide))
  have Z3615 := (m.bitC 31 1 (by decide))
  have Z3616 := (m.bitC 31 2 (by decide))
  have Z3617 := (m.bitC 31 3 (by decide))
  have Z3619 := (m.bitC 31 5 (by decide))
  have Z3620 := (m.conC 11 (by decide))
  have Z3623 := (m.bitC 32 1 (by decide))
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
  have Z3674 := (m.bitC 37 2 (by decide))
  have Z3688 := (m.bitC 38 5 (by decide))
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
  have Z3727 := (m.bitC 43 2 (by decide))
  have Z3733 := (m.bitC 44 0 (by decide))
  have Z3735 := (m.bitC 44 1 (by decide))
  have Z3737 := (m.bitC 44 2 (by decide))
  have Z3739 := (m.bitC 44 4 (by decide))
  have Z3752 := (m.bitC 46 1 (by decide))
  have Z3754 := (m.bitC 46 3 (by decide))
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
  have Z3782 := (m.bitC 49 4 (by decide))
  have Z3783 := (m.bitC 49 5 (by decide))
  have Z3784 := (m.bitC 50 0 (by decide))
  have Z3786 := (m.bitC 50 1 (by decide))
  have Z3787 := (m.bitC 50 2 (by decide))
  have Z3789 := (m.bitC 50 3 (by decide))
  have Z3791 := (m.bitC 50 4 (by decide))
  have Z3792 := (m.bitC 50 5 (by decide))
  have Z3810 := (m.bitC 53 0 (by decide))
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
  have Z3921 := (m.pairC 1 0 44 0 (by decide))
  have Z3922 := (m.pairC 1 1 44 0 (by decide))
  have Z3923 := (m.pairC 1 0 47 0 (by decide))
  have Z3924 := (m.pairC 1 1 47 0 (by decide))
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
  have Z3961 := (m.pairC 2 0 44 0 (by decide))
  have Z3962 := (m.pairC 2 1 44 0 (by decide))
  have Z3963 := (m.pairC 2 0 47 0 (by decide))
  have Z3964 := (m.pairC 2 1 47 0 (by decide))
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
  have Z3997 := (m.pairC 7 0 44 0 (by decide))
  have Z3998 := (m.pairC 7 1 44 0 (by decide))
  have Z3999 := (m.pairC 7 0 47 0 (by decide))
  have Z4000 := (m.pairC 7 1 47 0 (by decide))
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
  have Z4016 := (m.pairC 11 0 25 0 (by decide))
  have Z4017 := (m.pairC 11 0 26 0 (by decide))
  have Z4018 := (m.pairC 11 0 28 0 (by decide))
  have Z4019 := (m.pairC 11 0 31 0 (by decide))
  have Z4020 := (m.pairC 11 0 35 0 (by decide))
  have Z4023 := (m.pairC 11 0 44 0 (by decide))
  have Z4024 := (m.pairC 11 0 47 0 (by decide))
  have Z4026 := (m.pairC 11 0 50 0 (by decide))
  have Z4027 := (m.pairC 11 0 52 0 (by decide))
  have Z4028 := (m.pairC 11 0 55 0 (by decide))
  have Z4029 := (m.pairC 11 0 59 0 (by decide))
  have Z4030 := (m.pairC 11 0 61 0 (by decide))
  have Z4031 := (m.pairC 11 0 62 0 (by decide))
  have Z4032 := (m.pairC 19 0 25 0 (by decide))
  have Z4033 := (m.pairC 19 0 26 0 (by decide))
  have Z4034 := (m.pairC 19 0 28 0 (by decide))
  have Z4035 := (m.pairC 19 0 31 0 (by decide))
  have Z4036 := (m.pairC 19 0 35 0 (by decide))
  have Z4039 := (m.pairC 19 0 44 0 (by decide))
  have Z4040 := (m.pairC 19 0 47 0 (by decide))
  have Z4042 := (m.pairC 19 0 50 0 (by decide))
  have Z4043 := (m.pairC 19 0 52 0 (by decide))
  have Z4044 := (m.pairC 19 0 55 0 (by decide))
  have Z4045 := (m.pairC 19 0 59 0 (by decide))
  have Z4046 := (m.pairC 19 0 61 0 (by decide))
  have Z4047 := (m.pairC 19 0 62 0 (by decide))
  have Z4048 := (m.pairC 25 0 26 0 (by decide))
  have Z4049 := (m.pairC 25 0 28 0 (by decide))
  have Z4050 := (m.pairC 25 0 31 0 (by decide))
  have Z4051 := (m.pairC 25 0 35 0 (by decide))
  have Z4054 := (m.pairC 25 0 44 0 (by decide))
  have Z4055 := (m.pairC 25 0 47 0 (by decide))
  have Z4057 := (m.pairC 25 0 50 0 (by decide))
  have Z4058 := (m.pairC 25 0 52 0 (by decide))
  have Z4059 := (m.pairC 25 0 55 0 (by decide))
  have Z4060 := (m.pairC 25 0 59 0 (by decide))
  have Z4061 := (m.pairC 25 0 61 0 (by decide))
  have Z4062 := (m.pairC 25 0 62 0 (by decide))
  have Z4063 := (m.pairC 26 0 28 0 (by decide))
  have Z4064 := (m.pairC 26 0 31 0 (by decide))
  have Z4065 := (m.pairC 26 0 35 0 (by decide))
  have Z4068 := (m.pairC 26 0 44 0 (by decide))
  have Z4069 := (m.pairC 26 0 47 0 (by decide))
  have Z4071 := (m.pairC 26 0 50 0 (by decide))
  have Z4072 := (m.pairC 26 0 52 0 (by decide))
  have Z4073 := (m.pairC 26 0 55 0 (by decide))
  have Z4074 := (m.pairC 26 0 59 0 (by decide))
  have Z4075 := (m.pairC 26 0 61 0 (by decide))
  have Z4076 := (m.pairC 26 0 62 0 (by decide))
  have Z4077 := (m.pairC 28 0 31 0 (by decide))
  have Z4078 := (m.pairC 28 0 35 0 (by decide))
  have Z4081 := (m.pairC 28 0 44 0 (by decide))
  have Z4082 := (m.pairC 28 0 47 0 (by decide))
  have Z4084 := (m.pairC 28 0 50 0 (by decide))
  have Z4085 := (m.pairC 28 0 52 0 (by decide))
  have Z4086 := (m.pairC 28 0 55 0 (by decide))
  have Z4087 := (m.pairC 28 0 59 0 (by decide))
  have Z4088 := (m.pairC 28 0 61 0 (by decide))
  have Z4089 := (m.pairC 28 0 62 0 (by decide))
  have Z4090 := (m.pairC 31 0 35 0 (by decide))
  have Z4093 := (m.pairC 31 0 44 0 (by decide))
  have Z4094 := (m.pairC 31 0 47 0 (by decide))
  have Z4096 := (m.pairC 31 0 50 0 (by decide))
  have Z4097 := (m.pairC 31 0 52 0 (by decide))
  have Z4098 := (m.pairC 31 0 55 0 (by decide))
  have Z4099 := (m.pairC 31 0 59 0 (by decide))
  have Z4100 := (m.pairC 31 0 61 0 (by decide))
  have Z4101 := (m.pairC 31 0 62 0 (by decide))
  have Z4104 := (m.pairC 35 0 44 0 (by decide))
  have Z4105 := (m.pairC 35 0 47 0 (by decide))
  have Z4107 := (m.pairC 35 0 50 0 (by decide))
  have Z4108 := (m.pairC 35 0 52 0 (by decide))
  have Z4109 := (m.pairC 35 0 55 0 (by decide))
  have Z4110 := (m.pairC 35 0 59 0 (by decide))
  have Z4111 := (m.pairC 35 0 61 0 (by decide))
  have Z4112 := (m.pairC 35 0 62 0 (by decide))
  have Z4132 := (m.pairC 44 0 47 0 (by decide))
  have Z4134 := (m.pairC 44 0 50 0 (by decide))
  have Z4135 := (m.pairC 44 0 52 0 (by decide))
  have Z4136 := (m.pairC 44 0 55 0 (by decide))
  have Z4137 := (m.pairC 44 0 59 0 (by decide))
  have Z4138 := (m.pairC 44 0 61 0 (by decide))
  have Z4139 := (m.pairC 44 0 62 0 (by decide))
  have Z4141 := (m.pairC 47 0 50 0 (by decide))
  have Z4142 := (m.pairC 47 0 52 0 (by decide))
  have Z4143 := (m.pairC 47 0 55 0 (by decide))
  have Z4144 := (m.pairC 47 0 59 0 (by decide))
  have Z4145 := (m.pairC 47 0 61 0 (by decide))
  have Z4146 := (m.pairC 47 0 62 0 (by decide))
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
  intro h42 h50 h53 h58 h60 h61 h64 h106 h107 h122 h188
  have u42 := posOk (f:=f) (i:=42) ((cell (p:=z) (x:=41) (s:=0) (by decide) (by decide)).mpr h42)
  have u50 := posOk (f:=f) (i:=50) ((cell (p:=z) (x:=49) (s:=0) (by decide) (by decide)).mpr h50)
  have u53 := negOk (f:=f) (i:=53) (fun eq => h53 ((cell (p:=z) (x:=52) (s:=0) (by decide) (by decide)).mp eq))
  have u58 := negOk (f:=f) (i:=58) (fun eq => h58 ((cell (p:=z) (x:=57) (s:=0) (by decide) (by decide)).mp eq))
  have u60 := negOk (f:=f) (i:=60) (fun eq => h60 ((cell (p:=z) (x:=59) (s:=0) (by decide) (by decide)).mp eq))
  have u61 := negOk (f:=f) (i:=61) (fun eq => h61 ((cell (p:=z) (x:=60) (s:=0) (by decide) (by decide)).mp eq))
  have u64 := negOk (f:=f) (i:=64) (fun eq => h64 ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mp eq))
  have u106 := negOk (f:=f) (i:=106) (fun eq => h106 ((cell (p:=z) (x:=41) (s:=1) (by decide) (by decide)).mp eq))
  have u107 := posOk (f:=f) (i:=107) ((cell (p:=z) (x:=42) (s:=1) (by decide) (by decide)).mpr h107)
  have u122 := posOk (f:=f) (i:=122) ((cell (p:=z) (x:=57) (s:=1) (by decide) (by decide)).mpr h122)
  have u1 := Z1
  have u65 := Z2
  have u6 := Z247
  have u70 := Z248
  have u7 := Z281
  have u71 := Z282
  have u43 := (R u107 Z2170 107)
  have u114 := (R u50 Z2541 50)
  have u57 := Z2912
  have u121 := Z2913
  have u123 := (R u122 (R u121 Z2930 121) 122)
  have u125 := (R u122 (R u121 Z2931 121) 122)
  have u113 := (R u122 (R u121 Z2932 121) 122)
  have u105 := (R u122 (R u121 Z2933 121) 122)
  have u89 := (R u122 (R u121 Z2934 121) 122)
  have u5 := Z3893
  have u69 := Z3894
  have good : Claims4 f s2471401 := ⟨⟨⟨⟨⟨⟨(R u1 Z5 1),(R Z2699 u114 114),(R u1 Z5 1),(R u1 Z5 1)⟩,⟨Z784,Z3531,Z784,Z784⟩,⟨Z1408,Z4044,Z1408,Z1408⟩,(R u70 Z1951 70)⟩,⟨⟨(R u7 Z295 7),Z2860,(R u7 Z295 7),(R u7 Z295 7)⟩,⟨Z948,Z3710,Z948,Z948⟩,⟨Z1522,(R Z4144 u60 60),Z1522,Z1522⟩,(R (R u42 Z2140 42) u58 58)⟩,⟨⟨(R u107 Z510 107),(R u122 Z3195 122),(R u107 Z510 107),(R u107 Z510 107)⟩,⟨(R u6 Z1073 6),Z3884,(R u6 Z1073 6),(R u6 Z1073 6)⟩,Z1618,(R u42 Z2346 42)⟩,⟨⟨(R u6 Z635 6),Z3333,(R u6 Z635 6),(R u6 Z635 6)⟩,⟨(R u57 Z1220 57),Z3968,(R u57 Z1220 57),(R u57 Z1220 57)⟩,Z1820,Z2484⟩⟩,⟨⟨⟨(R u6 (R u1 Z36 1) 6),(R u50 Z2770 50),(R u6 (R u1 Z36 1) 6),(R u6 (R u1 Z36 1) 6)⟩,⟨Z814,Z3578,Z814,Z814⟩,⟨Z1428,Z4063,Z1428,Z1428⟩,(R u71 Z1993 71)⟩,⟨⟨(R u7 (R u6 Z317 6) 7),Z2888,(R u7 (R u6 Z317 6) 7),(R u7 (R u6 Z317 6) 7)⟩,⟨Z974,Z3761,Z974,Z974⟩,⟨Z1545,(R Z4166 u60 60),Z1545,Z1545⟩,(R u42 Z2238 42)⟩,⟨⟨Z548,(R Z3236 u64 64),Z548,Z548⟩,⟨Z1110,Z3908,Z1110,Z1110⟩,(R u1 Z1644 1),Z2385⟩,⟨⟨(R u70 Z673 70),Z3384,(R u70 Z673 70),(R u70 Z673 70)⟩,⟨Z1281,Z3984,Z1281,Z1281⟩,Z1841,(R (R u50 Z2563 50) u58 58)⟩⟩,⟨⟨⟨(R u71 (R u65 Z127 65) 71),Z2811,(R u71 (R u65 Z127 65) 71),(R u71 (R u65 Z127 65) 71)⟩,⟨Z873,Z3611,Z873,Z873⟩,⟨(R Z1478 u125 125),(R Z4085 u53 53),(R Z1478 u125 125),(R Z1478 u125 125)⟩,Z2028⟩,⟨⟨(R u65 Z396 65),Z2911,(R u65 Z396 65),(R u65 Z396 65)⟩,⟨Z992,Z3817,Z992,Z992⟩,Z1567,Z2283⟩,⟨⟨Z570,Z3296,Z570,Z570⟩,⟨(R u71 Z1150 71),(R Z3930 u53 53),(R u71 Z1150 71),(R u71 Z1150 71)⟩,(R u50 (R u42 Z1701 42) 50),(R u107 Z2419 107)⟩,⟨⟨(R u7 Z706 7),Z3441,(R u7 Z706 7),(R u7 Z706 7)⟩,⟨Z1344,(R Z4006 u53 53),Z1344,Z1344⟩,Z1881,Z2639⟩⟩,⟨⟨⟨(R u6 Z263 6),Z2840,(R u6 Z263 6),(R u6 Z263 6)⟩,⟨Z916,Z3656,Z916,Z916⟩,⟨Z1496,Z4107,Z1496,Z1496⟩,Z2061⟩,⟨⟨Z453,(R u122 Z3090 122),Z453,Z453⟩,⟨Z1035,Z3841,Z1035,Z1035⟩,Z1587,(R (R Z2328 u105 105) u125 125)⟩,⟨⟨(R Z602 u5 5),Z3313,(R Z602 u5 5),(R Z602 u5 5)⟩,⟨Z1186,Z3946,Z1186,Z1186⟩,(R Z1772 u43 43),(R Z2456 u64 64)⟩,⟨⟨Z749,Z3491,Z749,Z749⟩,⟨Z1378,Z4024,Z1378,Z1378⟩,(R u6 Z1918 6),(R u50 Z2663 50)⟩⟩⟩,⟨⟨⟨⟨(R (R u1 Z18 1) u5 5),Z2742,(R (R u1 Z18 1) u5 5),(R (R u1 Z18 1) u5 5)⟩,⟨Z790,Z3550,Z790,Z790⟩,⟨Z1412,Z4048,Z1412,Z1412⟩,(R u7 Z1965 7)⟩,⟨⟨(R u71 Z301 71),Z2866,(R u71 Z301 71),(R u71 Z301 71)⟩,⟨Z952,Z3727,Z952,Z952⟩,⟨Z1532,Z4154,Z1532,Z1532⟩,(R u107 Z2201 107)⟩,⟨⟨(R u107 Z519 107),(R u122 Z3201 122),(R u107 Z519 107),(R u107 Z519 107)⟩,⟨Z1079,Z3896,Z1079,Z1079⟩,Z1624,Z2359⟩,⟨⟨(R u6 Z644 6),Z3341,(R u6 Z644 6),(R u6 Z644 6)⟩,⟨(R u57 Z1229 57),Z3972,(R u57 Z1229 57),(R u57 Z1229 57)⟩,Z1824,(R u57 (R u50 Z2490 50) 57)⟩⟩,⟨⟨⟨(R u70 (R u65 Z62 65) 70),Z2782,(R u70 (R u65 Z62 65) 70),(R u70 (R u65 Z62 65) 70)⟩,⟨(R (R Z840 u89 89) u113 113),Z3586,(R (R Z840 u89 89) u113 113),(R (R Z840 u89 89) u113 113)⟩,⟨Z1442,Z4069,Z1442,Z1442⟩,(R u71 Z2000 71)⟩,⟨⟨(R u71 (R u70 Z343 70) 71),Z2893,(R u71 (R u70 Z343 70) 71),(R u71 (R u70 Z343 70) 71)⟩,⟨Z978,Z3776,Z978,Z978⟩,Z1550,(R u107 Z2255 107)⟩,⟨⟨Z552,Z3247,Z552,Z552⟩,⟨(R u7 Z1120 7),Z3912,(R u7 Z1120 7),(R u7 Z1120 7)⟩,(R u1 Z1655 1),Z2396⟩,⟨⟨(R u70 Z679 70),Z3390,(R u70 Z679 70),(R u70 Z679 70)⟩,⟨(R Z1292 u58 58),Z3988,(R Z1292 u58 58),(R Z1292 u58 58)⟩,Z1847,Z2594⟩⟩,⟨⟨⟨Z163,Z2815,Z163,Z163⟩,⟨(R Z894 u114 114),Z3616,(R Z894 u114 114),(R Z894 u114 114)⟩,⟨Z1482,Z4089,Z1482,Z1482⟩,Z2038⟩,⟨⟨Z421,(R u57 Z2926 57),Z421,Z421⟩,⟨Z999,Z3825,Z999,Z999⟩,Z1572,(R Z2299 u61 61)⟩,⟨⟨Z577,Z3300,Z577,Z577⟩,⟨(R u71 Z1156 71),(R Z3934 u60 60),(R u71 Z1156 71),(R u71 Z1156 71)⟩,(R u50 (R u42 Z1710 42) 50),Z2424⟩,⟨⟨(R u71 Z721 71),Z3454,(R u71 Z721 71),(R u71 Z721 71)⟩,⟨Z1348,(R Z4010 u60 60),Z1348,Z1348⟩,Z1889,(R (R Z2644 u113 113) u123 123)⟩⟩,⟨⟨⟨(R u70 Z273 70),Z2845,(R u70 Z273 70),(R u70 Z273 70)⟩,⟨Z925,Z3663,Z925,Z925⟩,⟨Z1502,Z4111,Z1502,Z1502⟩,(R u57 (R u42 Z2074 42) 57)⟩,⟨⟨(R Z473 u106 106),(R u122 Z3094 122),(R Z473 u106 106),(R Z473 u106 106)⟩,⟨Z1043,Z3868,Z1043,Z1043⟩,Z1595,Z2332⟩,⟨⟨Z612,Z3317,Z612,Z612⟩,⟨Z1191,Z3950,Z1191,Z1191⟩,(R u107 Z1777 107),(R Z2461 u64 64)⟩,⟨⟨Z758,Z3505,Z758,Z758⟩,⟨Z1386,(R Z4029 u60 60),Z1386,Z1386⟩,(R u6 Z1924 6),Z2680⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),(R (R Z2751 u113 113) u125 125),(R u65 Z25 65),(R u65 Z25 65)⟩,⟨(R u1 Z798 1),Z3566,(R u1 Z798 1),(R u1 Z798 1)⟩,⟨Z1416,Z4054,Z1416,Z1416⟩,(R u7 Z1973 7)⟩,⟨⟨(R u71 Z309 71),(R Z2880 u64 64),(R u71 Z309 71),(R u71 Z309 71)⟩,⟨Z957,Z3739,Z957,Z957⟩,⟨Z1536,(R Z4158 u53 53),Z1536,Z1536⟩,(R (R u107 (R Z2217 u105 105) 107) u123 123)⟩,⟨⟨Z530,Z3211,Z530,Z530⟩,⟨(R u70 Z1093 70),Z3900,(R u70 Z1093 70),(R u70 Z1093 70)⟩,Z1633,Z2371⟩,⟨⟨(R u6 Z651 6),Z3357,(R u6 Z651 6),(R u6 Z651 6)⟩,⟨(R u57 Z1235 57),Z3976,(R u57 Z1235 57),(R u57 Z1235 57)⟩,Z1830,(R u57 Z2503 57)⟩⟩,⟨⟨⟨Z88,Z2793,Z88,Z88⟩,⟨(R u50 Z852 50),Z3595,(R u50 Z852 50),(R u50 Z852 50)⟩,⟨(R Z1452 u61 61),(R Z4074 u60 60),(R Z1452 u61 61),(R Z1452 u61 61)⟩,Z2005⟩,⟨⟨(R u1 Z370 1),Z2898,(R u1 Z370 1),(R u1 Z370 1)⟩,⟨Z983,Z3783,Z983,Z983⟩,Z1558,(R u107 Z2259 107)⟩,⟨⟨Z560,(R Z3261 u125 125),Z560,Z560⟩,⟨(R u7 Z1127 7),Z3916,(R u7 Z1127 7),(R u7 Z1127 7)⟩,(R u65 Z1673 65),Z2410⟩,⟨⟨(R u7 Z691 7),Z3425,(R u7 Z691 7),(R u7 Z691 7)⟩,⟨(R u122 Z1315 122),Z3992,(R u122 Z1315 122),(R u122 Z1315 122)⟩,Z1851,Z2616⟩⟩,⟨⟨⟨Z189,(R Z2832 u53 53),Z189,Z189⟩,⟨Z898,Z3623,Z898,Z898⟩,⟨Z1486,Z4096,Z1486,Z1486⟩,Z2043⟩,⟨⟨(R u42 Z431 42),(R u122 (R u121 Z2973 121) 122),(R u42 Z431 42),(R u42 Z431 42)⟩,⟨Z1003,Z3829,Z1003,Z1003⟩,Z1578,Z2306⟩,⟨⟨Z583,Z3304,Z583,Z583⟩,⟨Z1168,Z3938,Z1168,Z1168⟩,(R (R Z1744 u106 106) u114 114),Z2435⟩,⟨⟨(R u71 Z729 71),Z3471,(R u71 Z729 71),(R u71 Z729 71)⟩,⟨(R (R Z1370 u89 89) u123 123),Z4014,(R (R Z1370 u89 89) u123 123),(R (R Z1370 u89 89) u123 123)⟩,(R Z1900 u69 69),(R u50 Z2648 50)⟩⟩,⟨⟨⟨(R u70 Z277 70),Z2850,(R u70 Z277 70),(R u70 Z277 70)⟩,⟨Z931,Z3674,Z931,Z931⟩,⟨Z1510,(R Z4135 u53 53),Z1510,Z1510⟩,(R u42 Z2119 42)⟩,⟨⟨Z486,(R Z3103 u123 123),Z486,Z486⟩,⟨(R Z1053 u69 69),Z3876,(R Z1053 u69 69),(R Z1053 u69 69)⟩,(R Z1609 u64 64),(R u42 Z2336 42)⟩,⟨⟨Z619,Z3321,Z619,Z619⟩,⟨Z1200,Z3954,Z1200,Z1200⟩,Z1784,Z2472⟩,⟨⟨Z768,Z3512,Z768,Z768⟩,⟨(R Z1398 u60 60),Z4033,(R Z1398 u60 60),(R Z1398 u60 60)⟩,(R u70 Z1938 70),Z2690⟩⟩⟩,⟨⟨⟨⟨(R u65 Z32 65),(R u50 Z2765 50),(R u65 Z32 65),(R u65 Z32 65)⟩,⟨(R u1 Z806 1),Z3572,(R u1 Z806 1),(R u1 Z806 1)⟩,⟨Z1420,Z4059,Z1420,Z1420⟩,(R u7 Z1978 7)⟩,⟨⟨(R u71 Z313 71),(R Z2884 u64 64),(R u71 Z313 71),(R u71 Z313 71)⟩,⟨Z966,Z3757,Z966,Z966⟩,⟨Z1540,(R Z4162 u60 60),Z1540,Z1540⟩,(R (R u107 (R Z2222 u105 105) 107) u123 123)⟩,⟨⟨Z537,(R (R Z3232 u61 61) u64 64),Z537,Z537⟩,⟨(R u70 Z1100 70),Z3904,(R u70 Z1100 70),(R u70 Z1100 70)⟩,Z1637,(R Z2380 u106 106)⟩,⟨⟨(R u70 Z664 70),Z3376,(R u70 Z664 70),(R u70 Z664 70)⟩,⟨Z1274,Z3980,Z1274,Z1274⟩,Z1834,(R u50 Z2548 50)⟩⟩,⟨⟨⟨(R u7 (R u1 Z101 1) 7),(R Z2802 u114 114),(R u7 (R u1 Z101 1) 7),(R u7 (R u1 Z101 1) 7)⟩,⟨(R u50 Z860 50),Z3602,(R u50 Z860 50),(R u50 Z860 50)⟩,⟨Z1462,Z4078,Z1462,Z1462⟩,Z2019⟩,⟨⟨(R u1 Z379 1),Z2907,(R u1 Z379 1),(R u1 Z379 1)⟩,⟨Z988,Z3789,Z988,Z988⟩,Z1563,Z2269⟩,⟨⟨Z564,Z3292,Z564,Z564⟩,⟨(R u71 Z1142 71),Z3924,(R u71 Z1142 71),(R u71 Z1142 71)⟩,(R u42 Z1695 42),(R u107 Z2414 107)⟩,⟨⟨(R u7 Z700 7),Z3434,(R u7 Z700 7),(R u7 Z700 7)⟩,⟨Z1332,Z4000,Z1332,Z1332⟩,(R (R Z1876 u5 5) u53 53),Z2620⟩⟩,⟨⟨⟨(R u6 Z257 6),Z2836,(R u6 Z257 6),(R u6 Z257 6)⟩,⟨Z905,Z3651,Z905,Z905⟩,⟨Z1491,Z4100,Z1491,Z1491⟩,Z2051⟩,⟨⟨(R u42 Z440 42),(R u57 Z3010 57),(R u42 Z440 42),(R u42 Z440 42)⟩,⟨(R (R Z1027 u5 5) u53 53),Z3835,(R (R Z1027 u5 5) u53 53),(R (R Z1027 u5 5) u53 53)⟩,Z1583,(R Z2324 u105 105)⟩,⟨⟨Z590,Z3308,Z590,Z590⟩,⟨Z1176,Z3942,Z1176,Z1176⟩,Z1752,Z2440⟩,⟨⟨Z739,Z3481,Z739,Z739⟩,⟨(R (R Z1374 u89 89) u123 123),Z4018,(R (R Z1374 u89 89) u123 123),(R (R Z1374 u89 89) u123 123)⟩,Z1905,Z2654⟩⟩,⟨⟨⟨(R u7 Z285 7),Z2856,(R u7 Z285 7),(R u7 Z285 7)⟩,⟨Z939,Z3691,Z939,Z939⟩,⟨Z1516,Z4139,Z1516,Z1516⟩,(R u42 Z2126 42)⟩,⟨⟨Z503,(R (R (R Z3181 u58 58) u61 61) u64 64),Z503,Z503⟩,⟨(R u6 Z1063 6),Z3880,(R u6 Z1063 6),(R u6 Z1063 6)⟩,(R Z1613 u64 64),(R u42 Z2341 42)⟩,⟨⟨(R Z628 u69 69),Z3325,(R Z628 u69 69),(R Z628 u69 69)⟩,⟨Z1210,Z3962,Z1210,Z1210⟩,Z1799,Z2477⟩,⟨⟨Z775,Z3519,Z775,Z775⟩,⟨Z1404,Z4039,Z1404,Z1404⟩,(R u70 Z1946 70),(R Z2694 u114 114)⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z15 1),Z2729,(R u1 Z15 1),(R u1 Z15 1)⟩,⟨Z786,Z3545,Z786,Z786⟩,⟨Z1409,(R Z4045 u60 60),Z1409,Z1409⟩,Z1952⟩,⟨⟨(R u7 Z296 7),Z2862,(R u7 Z296 7),(R u7 Z296 7)⟩,⟨Z949,Z3712,Z949,Z949⟩,⟨Z1523,Z4145,Z1523,Z1523⟩,(R (R u42 Z2141 42) u58 58)⟩,⟨⟨Z512,(R u122 Z3196 122),Z512,Z512⟩,⟨(R u6 Z1074 6),Z3885,(R u6 Z1074 6),(R u6 Z1074 6)⟩,Z1620,(R u42 Z2348 42)⟩,⟨⟨(R u6 Z638 6),Z3335,(R u6 Z638 6),(R u6 Z638 6)⟩,⟨(R u57 Z1223 57),(R Z3969 u53 53),(R u57 Z1223 57),(R u57 Z1223 57)⟩,Z1821,Z2485⟩⟩,⟨⟨⟨(R u6 (R u1 Z40 1) 6),(R u50 Z2771 50),(R u6 (R u1 Z40 1) 6),(R u6 (R u1 Z40 1) 6)⟩,⟨(R u65 Z821 65),Z3579,(R u65 Z821 65),(R u65 Z821 65)⟩,⟨Z1431,Z4064,Z1431,Z1431⟩,(R u71 Z1994 71)⟩,⟨⟨(R u7 (R u6 Z318 6) 7),Z2890,(R u7 (R u6 Z318 6) 7),(R u7 (R u6 Z318 6) 7)⟩,⟨Z975,Z3762,Z975,Z975⟩,⟨Z1546,Z4167,Z1546,Z1546⟩,Z2241⟩,⟨⟨Z549,(R Z3237 u61 61),Z549,Z549⟩,⟨(R u7 Z1113 7),Z3909,(R u7 Z1113 7),(R u7 Z1113 7)⟩,(R u1 Z1649 1),Z2386⟩,⟨⟨(R u70 Z674 70),Z3385,(R u70 Z674 70),(R u70 Z674 70)⟩,⟨Z1283,Z3985,Z1283,Z1283⟩,Z1842,(R (R u50 Z2565 50) u58 58)⟩⟩,⟨⟨⟨Z141,Z2812,Z141,Z141⟩,⟨Z876,Z3613,Z876,Z876⟩,⟨(R (R Z1479 u89 89) u125 125),Z4086,(R (R Z1479 u89 89) u125 125),(R (R Z1479 u89 89) u125 125)⟩,Z2033⟩,⟨⟨(R u65 Z399 65),(R u57 Z2920 57),(R u65 Z399 65),(R u65 Z399 65)⟩,⟨Z994,Z3818,Z994,Z994⟩,Z1569,Z2289⟩,⟨⟨Z574,Z3297,Z574,Z574⟩,⟨(R u71 Z1152 71),Z3931,(R u71 Z1152 71),(R u71 Z1152 71)⟩,(R u42 Z1704 42),(R u107 Z2420 107)⟩,⟨⟨(R u71 Z714 71),Z3443,(R u71 Z714 71),(R u71 Z714 71)⟩,⟨Z1345,Z4007,Z1345,Z1345⟩,Z1883,(R (R Z2641 u113 113) u123 123)⟩⟩,⟨⟨⟨(R u6 (R Z264 u5 5) 6),Z2841,(R u6 (R Z264 u5 5) 6),(R u6 (R Z264 u5 5) 6)⟩,⟨Z919,Z3658,Z919,Z919⟩,⟨Z1497,(R Z4108 u53 53),Z1497,Z1497⟩,Z2062⟩,⟨⟨Z459,(R u122 Z3091 122),Z459,Z459⟩,⟨Z1037,Z3854,Z1037,Z1037⟩,Z1589,Z2329⟩,⟨⟨Z607,Z3314,Z607,Z607⟩,⟨Z1187,Z3947,Z1187,Z1187⟩,Z1773,(R Z2458 u64 64)⟩,⟨⟨Z751,Z3495,Z751,Z751⟩,⟨Z1380,Z4026,Z1380,Z1380⟩,(R u6 Z1920 6),Z2666⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),(R (R Z2747 u113 113) u125 125),(R u65 Z21 65),(R u65 Z21 65)⟩,⟨Z791,Z3557,Z791,Z791⟩,⟨Z1413,Z4049,Z1413,Z1413⟩,(R u7 Z1967 7)⟩,⟨⟨(R u71 Z302 71),Z2869,(R u71 Z302 71),(R u71 Z302 71)⟩,⟨Z953,Z3733,Z953,Z953⟩,⟨Z1533,(R Z4155 u60 60),Z1533,Z1533⟩,(R u107 Z2203 107)⟩,⟨⟨Z521,(R u122 Z3202 122),Z521,Z521⟩,⟨(R u70 Z1086 70),Z3897,(R u70 Z1086 70),(R u70 Z1086 70)⟩,Z1627,Z2363⟩,⟨⟨(R u6 Z647 6),Z3351,(R u6 Z647 6),(R u6 Z647 6)⟩,⟨(R u57 Z1231 57),(R Z3973 u60 60),(R u57 Z1231 57),(R u57 Z1231 57)⟩,Z1825,(R u57 (R u50 Z2496 50) 57)⟩⟩,⟨⟨⟨(R u70 (R u65 Z66 65) 70),Z2783,(R u70 (R u65 Z66 65) 70),(R u70 (R u65 Z66 65) 70)⟩,⟨Z845,Z3589,Z845,Z845⟩,⟨Z1449,Z4071,Z1449,Z1449⟩,(R u71 Z2002 71)⟩,⟨⟨(R u71 (R u70 Z344 70) 71),Z2894,(R u71 (R u70 Z344 70) 71),(R u71 (R u70 Z344 70) 71)⟩,⟨Z979,Z3778,Z979,Z979⟩,Z1552,(R u107 Z2256 107)⟩,⟨⟨Z553,(R (R Z3258 u123 123) u125 125),Z553,Z553⟩,⟨(R u7 Z1122 7),Z3913,(R u7 Z1122 7),(R u7 Z1122 7)⟩,(R u1 Z1659 1),Z2398⟩,⟨⟨Z682,Z3415,Z682,Z682⟩,⟨(R Z1293 u58 58),Z3989,(R Z1293 u58 58),(R Z1293 u58 58)⟩,Z1848,Z2601⟩⟩,⟨⟨⟨Z164,Z2823,Z164,Z164⟩,⟨(R Z895 u114 114),Z3617,(R Z895 u114 114),(R Z895 u114 114)⟩,⟨Z1483,Z4090,Z1483,Z1483⟩,Z2039⟩,⟨⟨Z424,(R u57 Z2927 57),Z424,Z424⟩,⟨Z1000,Z3826,Z1000,Z1000⟩,Z1573,(R Z2300 u61 61)⟩,⟨⟨Z578,Z3301,Z578,Z578⟩,⟨Z1158,Z3935,Z1158,Z1158⟩,Z1720,(R u107 Z2425 107)⟩,⟨⟨(R u71 Z723 71),Z3458,(R u71 Z723 71),(R u71 Z723 71)⟩,⟨Z1354,Z4011,Z1354,Z1354⟩,Z1890,(R Z2645 u123 123)⟩⟩,⟨⟨⟨(R u70 Z274 70),Z2846,(R u70 Z274 70),(R u70 Z274 70)⟩,⟨Z926,Z3665,Z926,Z926⟩,⟨Z1505,Z4112,Z1505,Z1505⟩,(R u57 Z2081 57)⟩,⟨⟨Z474,Z3095,Z474,Z474⟩,⟨Z1045,Z3873,Z1045,Z1045⟩,Z1599,Z2333⟩,⟨⟨Z613,Z3318,Z613,Z613⟩,⟨Z1194,Z3951,Z1194,Z1194⟩,Z1778,Z2469⟩,⟨⟨Z760,Z3508,Z760,Z760⟩,⟨Z1387,Z4030,Z1387,Z1387⟩,(R u6 Z1925 6),Z2681⟩⟩⟩,⟨⟨⟨⟨(R u65 Z26 65),(R (R Z2752 u113 113) u125 125),(R u65 Z26 65),(R u65 Z26 65)⟩,⟨(R u1 Z800 1),Z3568,(R u1 Z800 1),(R u1 Z800 1)⟩,⟨Z1417,Z4055,Z1417,Z1417⟩,(R u7 Z1974 7)⟩,⟨⟨(R u71 Z310 71),(R Z2881 u64 64),(R u71 Z310 71),(R u71 Z310 71)⟩,⟨Z959,Z3752,Z959,Z959⟩,⟨Z1537,(R (R Z4159 u53 53) u60 60),Z1537,Z1537⟩,(R (R u107 (R Z2219 u105 105) 107) u123 123)⟩,⟨⟨Z531,Z3228,Z531,Z531⟩,⟨(R u70 Z1095 70),Z3901,(R u70 Z1095 70),(R u70 Z1095 70)⟩,Z1634,(R Z2376 u106 106)⟩,⟨⟨(R u6 Z653 6),Z3372,(R u6 Z653 6),(R u6 Z653 6)⟩,⟨Z1237,Z3977,Z1237,Z1237⟩,Z1831,(R u50 Z2544 50)⟩⟩,⟨⟨⟨(R u7 (R u1 Z89 1) 7),Z2794,(R u7 (R u1 Z89 1) 7),(R u7 (R u1 Z89 1) 7)⟩,⟨(R u50 Z854 50),Z3596,(R u50 Z854 50),(R u50 Z854 50)⟩,⟨(R Z1453 u61 61),Z4075,(R Z1453 u61 61),(R Z1453 u61 61)⟩,Z2011⟩,⟨⟨(R u1 Z373 1),Z2899,(R u1 Z373 1),(R u1 Z373 1)⟩,⟨Z984,Z3784,Z984,Z984⟩,Z1560,Z2266⟩,⟨⟨Z561,(R Z3262 u123 123),Z561,Z561⟩,⟨(R u7 Z1129 7),Z3921,(R u7 Z1129 7),(R u7 Z1129 7)⟩,(R u65 Z1679 65),Z2411⟩,⟨⟨(R u7 Z694 7),Z3427,(R u7 Z694 7),(R u7 Z694 7)⟩,⟨(R Z1316 u89 89),Z3997,(R Z1316 u89 89),(R Z1316 u89 89)⟩,Z1852,Z2617⟩⟩,⟨⟨⟨Z190,Z2833,Z190,Z190⟩,⟨Z900,Z3642,Z900,Z900⟩,⟨Z1487,(R Z4097 u53 53),Z1487,Z1487⟩,Z2045⟩,⟨⟨Z433,(R u122 (R u121 Z2976 121) 122),Z433,Z433⟩,⟨Z1004,Z3830,Z1004,Z1004⟩,Z1579,Z2311⟩,⟨⟨Z584,Z3305,Z584,Z584⟩,⟨Z1170,Z3939,Z1170,Z1170⟩,(R (R Z1745 u106 106) u114 114),Z2436⟩,⟨⟨(R u71 Z730 71),Z3472,(R u71 Z730 71),(R u71 Z730 71)⟩,⟨(R (R Z1371 u89 89) u123 123),Z4015,(R (R Z1371 u89 89) u123 123),(R (R Z1371 u89 89) u123 123)⟩,(R Z1901 u69 69),(R u50 Z2650 50)⟩⟩,⟨⟨⟨(R u70 Z278 70),Z2853,(R u70 Z278 70),(R u70 Z278 70)⟩,⟨Z933,Z3688,Z933,Z933⟩,⟨Z1511,Z4136,Z1511,Z1511⟩,(R u42 Z2121 42)⟩,⟨⟨(R Z496 u43 43),Z3158,(R Z496 u43 43),(R Z496 u43 43)⟩,⟨(R Z1054 u69 69),Z3877,(R Z1054 u69 69),(R Z1054 u69 69)⟩,(R Z1610 u64 64),Z2337⟩,⟨⟨Z622,Z3322,Z622,Z622⟩,⟨Z1202,Z3955,Z1202,Z1202⟩,(R u107 Z1786 107),Z2473⟩,⟨⟨Z769,Z3514,Z769,Z769⟩,⟨(R Z1400 u60 60),Z4034,(R Z1400 u60 60),(R Z1400 u60 60)⟩,(R u70 Z1940 70),Z2691⟩⟩⟩,⟨⟨⟨⟨(R u65 Z33 65),(R u50 Z2766 50),(R u65 Z33 65),(R u65 Z33 65)⟩,⟨(R u1 Z808 1),Z3574,(R u1 Z808 1),(R u1 Z808 1)⟩,⟨Z1421,(R Z4060 u60 60),Z1421,Z1421⟩,Z1979⟩,⟨⟨(R u71 (R Z314 u69 69) 71),(R Z2885 u64 64),(R u71 (R Z314 u69 69) 71),(R u71 (R Z314 u69 69) 71)⟩,⟨Z969,Z3758,Z969,Z969⟩,⟨Z1541,Z4163,Z1541,Z1541⟩,Z2223⟩,⟨⟨Z539,(R (R Z3233 u61 61) u64 64),Z539,Z539⟩,⟨(R u70 Z1102 70),Z3905,(R u70 Z1102 70),(R u70 Z1102 70)⟩,Z1638,(R Z2381 u106 106)⟩,⟨⟨(R u70 Z667 70),Z3378,(R u70 Z667 70),(R u70 Z667 70)⟩,⟨Z1275,Z3981,Z1275,Z1275⟩,Z1835,(R u50 Z2553 50)⟩⟩,⟨⟨⟨(R u71 (R u65 Z115 65) 71),(R Z2804 u114 114),(R u71 (R u65 Z115 65) 71),(R u71 (R u65 Z115 65) 71)⟩,⟨(R u50 Z863 50),Z3603,(R u50 Z863 50),(R u50 Z863 50)⟩,⟨Z1468,Z4081,Z1468,Z1468⟩,Z2022⟩,⟨⟨(R u1 Z383 1),Z2908,(R u1 Z383 1),(R u1 Z383 1)⟩,⟨Z989,Z3791,Z989,Z989⟩,Z1564,(R Z2275 u106 106)⟩,⟨⟨Z566,Z3293,Z566,Z566⟩,⟨(R u71 Z1144 71),Z3927,(R u71 Z1144 71),(R u71 Z1144 71)⟩,(R u50 Z1696 50),(R u107 Z2415 107)⟩,⟨⟨(R u7 Z701 7),Z3436,(R u7 Z701 7),(R u7 Z701 7)⟩,⟨Z1333,Z4003,Z1333,Z1333⟩,(R (R Z1877 u5 5) u53 53),Z2626⟩⟩,⟨⟨⟨(R u6 Z259 6),Z2837,(R u6 Z259 6),(R u6 Z259 6)⟩,⟨Z907,Z3652,Z907,Z907⟩,⟨Z1492,Z4101,Z1492,Z1492⟩,Z2054⟩,⟨⟨Z442,(R u57 Z3012 57),Z442,Z442⟩,⟨(R (R Z1028 u5 5) u53 53),Z3837,(R (R Z1028 u5 5) u53 53),(R (R Z1028 u5 5) u53 53)⟩,Z1584,(R (R Z2325 u105 105) u125 125)⟩,⟨⟨Z596,Z3309,Z596,Z596⟩,⟨Z1178,Z3943,Z1178,Z1178⟩,Z1758,Z2442⟩,⟨⟨Z743,Z3483,Z743,Z743⟩,⟨Z1375,Z4019,Z1375,Z1375⟩,(R u6 Z1909 6),Z2657⟩⟩,⟨⟨⟨(R u7 Z286 7),Z2857,(R u7 Z286 7),(R u7 Z286 7)⟩,⟨Z942,Z3696,Z942,Z942⟩,⟨Z1517,Z4141,Z1517,Z1517⟩,(R u42 Z2132 42)⟩,⟨⟨(R u107 Z504 107),(R (R Z3182 u61 61) u64 64),(R u107 Z504 107),(R u107 Z504 107)⟩,⟨(R u6 Z1067 6),Z3881,(R u6 Z1067 6),(R u6 Z1067 6)⟩,Z1614,(R u42 Z2342 42)⟩,⟨⟨(R Z630 u69 69),Z3327,(R Z630 u69 69),(R Z630 u69 69)⟩,⟨Z1212,Z3963,Z1212,Z1212⟩,Z1800,Z2479⟩,⟨⟨Z777,Z3521,Z777,Z777⟩,⟨Z1405,Z4040,Z1405,Z1405⟩,(R u70 Z1947 70),(R Z2695 u114 114)⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z16 1),Z2730,(R u1 Z16 1),(R u1 Z16 1)⟩,⟨Z787,Z3546,Z787,Z787⟩,⟨Z1410,Z4046,Z1410,Z1410⟩,Z1958⟩,⟨⟨(R u7 Z297 7),Z2863,(R u7 Z297 7),(R u7 Z297 7)⟩,⟨Z950,Z3713,Z950,Z950⟩,⟨Z1528,Z4146,Z1528,Z1528⟩,(R (R u42 Z2142 42) u58 58)⟩,⟨⟨(R u107 Z513 107),(R u122 Z3197 122),(R u107 Z513 107),(R u107 Z513 107)⟩,⟨(R u6 Z1076 6),Z3886,(R u6 Z1076 6),(R u6 Z1076 6)⟩,Z1622,Z2357⟩,⟨⟨(R u6 Z641 6),Z3337,(R u6 Z641 6),(R u6 Z641 6)⟩,⟨(R u57 Z1225 57),(R Z3970 u53 53),(R u57 Z1225 57),(R u57 Z1225 57)⟩,Z1822,Z2486⟩⟩,⟨⟨⟨(R u6 (R u1 Z41 1) 6),(R Z2777 u53 53),(R u6 (R u1 Z41 1) 6),(R u6 (R u1 Z41 1) 6)⟩,⟨(R u65 Z824 65),Z3581,(R u65 Z824 65),(R u65 Z824 65)⟩,⟨Z1434,Z4065,Z1434,Z1434⟩,(R u71 Z1997 71)⟩,⟨⟨(R u7 (R u6 Z319 6) 7),Z2891,(R u7 (R u6 Z319 6) 7),(R u7 (R u6 Z319 6) 7)⟩,⟨Z976,Z3763,Z976,Z976⟩,Z1547,(R (R Z2248 u43 43) u60 60)⟩,⟨⟨Z550,Z3245,Z550,Z550⟩,⟨(R u7 Z1116 7),Z3910,(R u7 Z1116 7),(R u7 Z1116 7)⟩,(R u1 Z1650 1),Z2390⟩,⟨⟨(R u70 Z676 70),Z3386,(R u70 Z676 70),(R u70 Z676 70)⟩,⟨Z1286,Z3986,Z1286,Z1286⟩,Z1844,(R (R u50 Z2566 50) u58 58)⟩⟩,⟨⟨⟨Z161,Z2813,Z161,Z161⟩,⟨Z882,Z3614,Z882,Z882⟩,⟨(R (R Z1480 u89 89) u125 125),(R Z4087 u60 60),(R (R Z1480 u89 89) u125 125),(R (R Z1480 u89 89) u125 125)⟩,Z2034⟩,⟨⟨(R u65 Z405 65),(R u57 Z2921 57),(R u65 Z405 65),(R u65 Z405 65)⟩,⟨Z996,Z3823,Z996,Z996⟩,Z1570,(R Z2297 u61 61)⟩,⟨⟨Z575,Z3298,Z575,Z575⟩,⟨(R u71 Z1153 71),Z3932,(R u71 Z1153 71),(R u71 Z1153 71)⟩,(R u50 Z1705 50),(R u107 Z2421 107)⟩,⟨⟨(R u71 Z717 71),Z3445,(R u71 Z717 71),(R u71 Z717 71)⟩,⟨Z1346,Z4008,Z1346,Z1346⟩,Z1884,(R (R Z2642 u113 113) u123 123)⟩⟩,⟨⟨⟨(R u70 Z271 70),Z2843,(R u70 Z271 70),(R u70 Z271 70)⟩,⟨Z921,Z3660,Z921,Z921⟩,⟨Z1499,Z4109,Z1499,Z1499⟩,(R u57 (R u42 Z2070 42) 57)⟩,⟨⟨(R Z469 u106 106),(R u122 Z3092 122),(R Z469 u106 106),(R Z469 u106 106)⟩,⟨Z1039,Z3861,Z1039,Z1039⟩,Z1590,(R u42 Z2330 42)⟩,⟨⟨Z609,Z3315,Z609,Z609⟩,⟨Z1189,Z3948,Z1189,Z1189⟩,(R u107 Z1774 107),(R Z2459 u64 64)⟩,⟨⟨Z752,Z3500,Z752,Z752⟩,⟨Z1381,(R Z4027 u53 53),Z1381,Z1381⟩,(R u6 Z1921 6),Z2678⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),(R (R Z2748 u113 113) u125 125),(R u65 Z22 65),(R u65 Z22 65)⟩,⟨Z792,Z3563,Z792,Z792⟩,⟨Z1414,Z4050,Z1414,Z1414⟩,(R u7 Z1968 7)⟩,⟨⟨(R u71 Z303 71),Z2875,(R u71 Z303 71),(R u71 Z303 71)⟩,⟨Z955,Z3735,Z955,Z955⟩,⟨Z1534,Z4156,Z1534,Z1534⟩,(R u107 Z2205 107)⟩,⟨⟨Z527,(R u122 Z3203 122),Z527,Z527⟩,⟨(R u70 Z1089 70),Z3898,(R u70 Z1089 70),(R u70 Z1089 70)⟩,Z1628,Z2365⟩,⟨⟨(R u6 Z648 6),Z3352,(R u6 Z648 6),(R u6 Z648 6)⟩,⟨(R u57 Z1232 57),(R Z3974 u60 60),(R u57 Z1232 57),(R u57 Z1232 57)⟩,Z1828,(R u57 (R u50 Z2497 50) 57)⟩⟩,⟨⟨⟨(R u70 (R u65 Z67 65) 70),Z2787,(R u70 (R u65 Z67 65) 70),(R u70 (R u65 Z67 65) 70)⟩,⟨Z847,Z3591,Z847,Z847⟩,⟨(R Z1450 u61 61),(R Z4072 u53 53),(R Z1450 u61 61),(R Z1450 u61 61)⟩,(R u71 Z2003 71)⟩,⟨⟨(R u71 (R u70 Z345 70) 71),Z2896,(R u71 (R u70 Z345 70) 71),(R u71 (R u70 Z345 70) 71)⟩,⟨Z981,Z3780,Z981,Z981⟩,Z1553,(R u107 Z2257 107)⟩,⟨⟨Z554,(R (R Z3259 u123 123) u125 125),Z554,Z554⟩,⟨(R u7 Z1124 7),Z3914,(R u7 Z1124 7),(R u7 Z1124 7)⟩,Z1661,(R Z2404 u43 43)⟩,⟨⟨Z686,Z3417,Z686,Z686⟩,⟨(R Z1294 u58 58),Z3990,(R Z1294 u58 58),(R Z1294 u58 58)⟩,Z1849,Z2607⟩⟩,⟨⟨⟨Z187,Z2824,Z187,Z187⟩,⟨(R Z896 u114 114),Z3619,(R Z896 u114 114),(R Z896 u114 114)⟩,⟨Z1484,Z4093,Z1484,Z1484⟩,Z2040⟩,⟨⟨(R u42 Z425 42),(R u57 Z2928 57),(R u42 Z425 42),(R u42 Z425 42)⟩,⟨Z1001,Z3827,Z1001,Z1001⟩,Z1575,(R Z2301 u61 61)⟩,⟨⟨Z579,Z3302,Z579,Z579⟩,⟨Z1163,Z3936,Z1163,Z1163⟩,(R Z1742 u114 114),(R u107 Z2427 107)⟩,⟨⟨(R u71 Z726 71),Z3469,(R u71 Z726 71),(R u71 Z726 71)⟩,⟨Z1356,Z4012,Z1356,Z1356⟩,Z1892,(R (R Z2646 u113 113) u123 123)⟩⟩,⟨⟨⟨(R u70 Z275 70),Z2847,(R u70 Z275 70),(R u70 Z275 70)⟩,⟨Z928,Z3666,Z928,Z928⟩,⟨Z1508,Z4132,Z1508,Z1508⟩,(R u57 Z2083 57)⟩,⟨⟨Z477,Z3096,Z477,Z477⟩,⟨Z1048,Z3874,Z1048,Z1048⟩,Z1601,(R u42 Z2334 42)⟩,⟨⟨Z616,Z3319,Z616,Z616⟩,⟨Z1196,Z3952,Z1196,Z1196⟩,(R u107 Z1780 107),Z2470⟩,⟨⟨Z761,Z3509,Z761,Z761⟩,⟨Z1389,Z4031,Z1389,Z1389⟩,Z1926,Z2682⟩⟩⟩,⟨⟨⟨⟨(R u65 Z27 65),Z2753,(R u65 Z27 65),(R u65 Z27 65)⟩,⟨(R u1 Z802 1),Z3569,(R u1 Z802 1),(R u1 Z802 1)⟩,⟨Z1418,Z4057,Z1418,Z1418⟩,(R u7 Z1976 7)⟩,⟨⟨(R u71 Z311 71),Z2882,(R u71 Z311 71),(R u71 Z311 71)⟩,⟨Z963,Z3754,Z963,Z963⟩,⟨Z1538,(R Z4160 u53 53),Z1538,Z1538⟩,(R (R u107 (R Z2220 u105 105) 107) u123 123)⟩,⟨⟨Z533,Z3230,Z533,Z533⟩,⟨(R u70 Z1097 70),Z3902,(R u70 Z1097 70),(R u70 Z1097 70)⟩,Z1635,(R Z2377 u106 106)⟩,⟨⟨Z656,Z3373,Z656,Z656⟩,⟨Z1269,Z3978,Z1269,Z1269⟩,Z1832,(R u50 Z2545 50)⟩⟩,⟨⟨⟨(R u7 (R u1 Z99 1) 7),(R Z2800 u114 114),(R u7 (R u1 Z99 1) 7),(R u7 (R u1 Z99 1) 7)⟩,⟨Z856,Z3598,Z856,Z856⟩,⟨(R Z1454 u61 61),Z4076,(R Z1454 u61 61),(R Z1454 u61 61)⟩,Z2016⟩,⟨⟨(R u1 Z376 1),Z2902,(R u1 Z376 1),(R u1 Z376 1)⟩,⟨Z986,Z3786,Z986,Z986⟩,Z1561,Z2267⟩,⟨⟨Z562,(R (R Z3263 u123 123) u125 125),Z562,Z562⟩,⟨(R u7 Z1130 7),Z3922,(R u7 Z1130 7),(R u7 Z1130 7)⟩,(R (R Z1687 u105 105) u113 113),Z2412⟩,⟨⟨(R u7 Z695 7),Z3432,(R u7 Z695 7),(R u7 Z695 7)⟩,⟨Z1322,Z3998,Z1322,Z1322⟩,Z1857,Z2618⟩⟩,⟨⟨⟨(R u6 Z255 6),Z2834,(R u6 Z255 6),(R u6 Z255 6)⟩,⟨Z902,Z3644,Z902,Z902⟩,⟨Z1488,Z4098,Z1488,Z1488⟩,Z2048⟩,⟨⟨(R u42 Z434 42),(R u122 (R u121 Z2979 121) 122),(R u42 Z434 42),(R u42 Z434 42)⟩,⟨Z1006,Z3831,Z1006,Z1006⟩,Z1581,Z2317⟩,⟨⟨Z586,Z3306,Z586,Z586⟩,⟨Z1172,Z3940,Z1172,Z1172⟩,Z1746,Z2437⟩,⟨⟨(R u71 Z732 71),Z3477,(R u71 Z732 71),(R u71 Z732 71)⟩,⟨(R (R Z1372 u89 89) u123 123),Z4016,(R (R Z1372 u89 89) u123 123),(R (R Z1372 u89 89) u123 123)⟩,(R Z1902 u69 69),(R u50 Z2651 50)⟩⟩,⟨⟨⟨(R u70 Z279 70),Z2854,(R u70 Z279 70),(R u70 Z279 70)⟩,⟨Z935,Z3689,Z935,Z935⟩,⟨Z1512,(R Z4137 u60 60),Z1512,Z1512⟩,(R u42 Z2122 42)⟩,⟨⟨(R Z500 u43 43),(R (R (R Z3179 u58 58) u61 61) u64 64),(R Z500 u43 43),(R Z500 u43 43)⟩,⟨Z1057,Z3878,Z1057,Z1057⟩,(R Z1611 u64 64),Z2339⟩,⟨⟨Z625,Z3323,Z625,Z625⟩,⟨Z1204,Z3956,Z1204,Z1204⟩,(R u107 Z1789 107),Z2474⟩,⟨⟨Z771,Z3515,Z771,Z771⟩,⟨Z1402,Z4035,Z1402,Z1402⟩,(R u70 Z1941 70),Z2692⟩⟩⟩,⟨⟨⟨⟨(R (R u65 Z34 65) u69 69),Z2767,(R (R u65 Z34 65) u69 69),(R (R u65 Z34 65) u69 69)⟩,⟨(R u1 Z809 1),Z3575,(R u1 Z809 1),(R u1 Z809 1)⟩,⟨Z1425,Z4061,Z1425,Z1425⟩,(R u71 Z1988 71)⟩,⟨⟨Z315,Z2886,Z315,Z315⟩,⟨Z972,Z3759,Z972,Z972⟩,⟨Z1543,Z4164,Z1543,Z1543⟩,(R u42 Z2234 42)⟩,⟨⟨Z540,(R (R Z3234 u61 61) u64 64),Z540,Z540⟩,⟨(R u70 Z1103 70),Z3906,(R u70 Z1103 70),(R u70 Z1103 70)⟩,Z1639,Z2382⟩,⟨⟨(R u70 Z668 70),Z3380,(R u70 Z668 70),(R u70 Z668 70)⟩,⟨Z1277,Z3982,Z1277,Z1277⟩,Z1837,(R u50 Z2560 50)⟩⟩,⟨⟨⟨(R u71 (R u65 Z125 65) 71),(R Z2805 u114 114),(R u71 (R u65 Z125 65) 71),(R u71 (R u65 Z125 65) 71)⟩,⟨Z866,Z3606,Z866,Z866⟩,⟨(R (R Z1476 u89 89) u125 125),Z4082,(R (R Z1476 u89 89) u125 125),(R (R Z1476 u89 89) u125 125)⟩,Z2023⟩,⟨⟨(R u1 Z385 1),Z2909,(R u1 Z385 1),(R u1 Z385 1)⟩,⟨Z990,Z3792,Z990,Z990⟩,Z1565,Z2276⟩,⟨⟨Z567,Z3294,Z567,Z567⟩,⟨(R u71 Z1146 71),Z3928,(R u71 Z1146 71),(R u71 Z1146 71)⟩,(R u42 Z1698 42),Z2416⟩,⟨⟨(R u7 Z703 7),Z3437,(R u7 Z703 7),(R u7 Z703 7)⟩,⟨Z1339,Z4004,Z1339,Z1339⟩,Z1879,Z2627⟩⟩,⟨⟨⟨(R u6 Z261 6),Z2838,(R u6 Z261 6),(R u6 Z261 6)⟩,⟨Z911,Z3653,Z911,Z911⟩,⟨Z1493,Z4104,Z1493,Z1493⟩,Z2059⟩,⟨⟨Z448,(R u57 Z3014 57),Z448,Z448⟩,⟨Z1032,Z3839,Z1032,Z1032⟩,Z1585,(R Z2326 u125 125)⟩,⟨⟨Z599,Z3310,Z599,Z599⟩,⟨Z1181,Z3944,Z1181,Z1181⟩,(R Z1768 u43 43),Z2448⟩,⟨⟨Z745,Z3488,Z745,Z745⟩,⟨Z1376,Z4020,Z1376,Z1376⟩,(R u6 Z1912 6),(R u50 Z2659 50)⟩⟩,⟨⟨⟨(R u7 Z287 7),Z2858,(R u7 Z287 7),(R u7 Z287 7)⟩,⟨Z945,Z3707,Z945,Z945⟩,⟨Z1518,(R Z4142 u53 53),Z1518,Z1518⟩,(R u42 Z2135 42)⟩,⟨⟨Z506,(R (R Z3183 u58 58) u61 61),Z506,Z506⟩,⟨(R u6 Z1069 6),Z3882,(R u6 Z1069 6),(R u6 Z1069 6)⟩,Z1615,Z2343⟩,⟨⟨(R Z631 u69 69),Z3328,(R Z631 u69 69),(R Z631 u69 69)⟩,⟨Z1213,Z3964,Z1213,Z1213⟩,Z1803,Z2482⟩,⟨⟨Z778,Z3522,Z778,Z778⟩,⟨Z1406,Z4042,Z1406,Z1406⟩,(R u70 Z1949 70),(R Z2696 u114 114)⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z17 1),Z2736,(R u1 Z17 1),(R u1 Z17 1)⟩,⟨Z789,Z3547,Z789,Z789⟩,⟨Z1411,Z4047,Z1411,Z1411⟩,(R u7 Z1962 7)⟩,⟨⟨(R u7 (R Z298 u5 5) 7),Z2865,(R u7 (R Z298 u5 5) 7),(R u7 (R Z298 u5 5) 7)⟩,⟨Z951,Z3715,Z951,Z951⟩,⟨Z1531,(R Z4153 u53 53),Z1531,Z1531⟩,(R (R u42 Z2143 42) u58 58)⟩,⟨⟨(R u107 Z516 107),Z3198,(R u107 Z516 107),(R u107 Z516 107)⟩,⟨(R u6 Z1077 6),Z3895,(R u6 Z1077 6),(R u6 Z1077 6)⟩,Z1623,Z2358⟩,⟨⟨(R u6 Z642 6),Z3339,(R u6 Z642 6),(R u6 Z642 6)⟩,⟨(R u57 Z1226 57),Z3971,(R u57 Z1226 57),(R u57 Z1226 57)⟩,Z1823,Z2487⟩⟩,⟨⟨⟨(R u6 (R u1 Z42 1) 6),Z2781,(R u6 (R u1 Z42 1) 6),(R u6 (R u1 Z42 1) 6)⟩,⟨(R u65 Z830 65),Z3582,(R u65 Z830 65),(R u65 Z830 65)⟩,⟨Z1440,Z4068,Z1440,Z1440⟩,(R u71 Z1999 71)⟩,⟨⟨(R u71 (R u70 Z342 70) 71),Z2892,(R u71 (R u70 Z342 70) 71),(R u71 (R u70 Z342 70) 71)⟩,⟨Z977,Z3775,Z977,Z977⟩,Z1549,(R u107 Z2254 107)⟩,⟨⟨Z551,Z3246,Z551,Z551⟩,⟨(R u7 Z1118 7),Z3911,(R u7 Z1118 7),(R u7 Z1118 7)⟩,(R u1 Z1653 1),Z2392⟩,⟨⟨(R u70 Z677 70),Z3388,(R u70 Z677 70),(R u70 Z677 70)⟩,⟨(R Z1291 u58 58),Z3987,(R Z1291 u58 58),(R Z1291 u58 58)⟩,Z1846,(R (R u50 Z2567 50) u58 58)⟩⟩,⟨⟨⟨Z162,Z2814,Z162,Z162⟩,⟨Z892,Z3615,Z892,Z892⟩,⟨Z1481,Z4088,Z1481,Z1481⟩,Z2035⟩,⟨⟨(R (R Z417 u89 89) u105 105),(R u57 Z2922 57),(R (R Z417 u89 89) u105 105),(R (R Z417 u89 89) u105 105)⟩,⟨Z998,Z3824,Z998,Z998⟩,Z1571,Z2298⟩,⟨⟨Z576,Z3299,Z576,Z576⟩,⟨(R u71 Z1155 71),(R Z3933 u60 60),(R u71 Z1155 71),(R u71 Z1155 71)⟩,(R u50 (R u42 Z1707 42) 50),Z2422⟩,⟨⟨(R u71 Z720 71),Z3446,(R u71 Z720 71),(R u71 Z720 71)⟩,⟨Z1347,(R Z4009 u60 60),Z1347,Z1347⟩,Z1886,(R Z2643 u113 113)⟩⟩,⟨⟨⟨(R u70 Z272 70),Z2844,(R u70 Z272 70),(R u70 Z272 70)⟩,⟨Z924,Z3661,Z924,Z924⟩,⟨Z1500,(R Z4110 u60 60),Z1500,Z1500⟩,(R u57 (R u42 Z2072 42) 57)⟩,⟨⟨(R Z472 u106 106),(R u122 Z3093 122),(R Z472 u106 106),(R Z472 u106 106)⟩,⟨Z1041,Z3866,Z1041,Z1041⟩,Z1593,Z2331⟩,⟨⟨Z610,Z3316,Z610,Z610⟩,⟨Z1190,Z3949,Z1190,Z1190⟩,Z1775,(R Z2460 u64 64)⟩,⟨⟨Z755,Z3501,Z755,Z755⟩,⟨Z1383,Z4028,Z1383,Z1383⟩,(R u6 Z1923 6),Z2679⟩⟩⟩,⟨⟨⟨⟨(R u65 Z23 65),(R Z2750 u125 125),(R u65 Z23 65),(R u65 Z23 65)⟩,⟨(R u1 Z795 1),Z3564,(R u1 Z795 1),(R u1 Z795 1)⟩,⟨Z1415,Z4051,Z1415,Z1415⟩,(R u7 Z1971 7)⟩,⟨⟨(R u71 Z308 71),Z2878,(R u71 Z308 71),(R u71 Z308 71)⟩,⟨Z956,Z3737,Z956,Z956⟩,⟨Z1535,Z4157,Z1535,Z1535⟩,(R u107 Z2214 107)⟩,⟨⟨Z528,(R Z3208 u125 125),Z528,Z528⟩,⟨(R u70 Z1091 70),Z3899,(R u70 Z1091 70),(R u70 Z1091 70)⟩,Z1629,Z2369⟩,⟨⟨(R u6 Z650 6),Z3353,(R u6 Z650 6),(R u6 Z650 6)⟩,⟨(R u57 Z1234 57),Z3975,(R u57 Z1234 57),(R u57 Z1234 57)⟩,Z1829,(R u57 Z2502 57)⟩⟩,⟨⟨⟨(R u70 (R u65 Z68 65) 70),Z2788,(R u70 (R u65 Z68 65) 70),(R u70 (R u65 Z68 65) 70)⟩,⟨(R u50 Z849 50),Z3593,(R u50 Z849 50),(R u50 Z849 50)⟩,⟨(R Z1451 u61 61),Z4073,(R Z1451 u61 61),(R Z1451 u61 61)⟩,(R u71 Z2004 71)⟩,⟨⟨Z368,Z2897,Z368,Z368⟩,⟨Z982,Z3782,Z982,Z982⟩,Z1555,(R u107 Z2258 107)⟩,⟨⟨Z559,(R (R Z3260 u123 123) u125 125),Z559,Z559⟩,⟨(R u7 Z1126 7),Z3915,(R u7 Z1126 7),(R u7 Z1126 7)⟩,(R u65 Z1670 65),(R u107 Z2409 107)⟩,⟨⟨(R u7 Z688 7),Z3424,(R u7 Z688 7),(R u7 Z688 7)⟩,⟨(R Z1295 u58 58),Z3991,(R Z1295 u58 58),(R Z1295 u58 58)⟩,Z1850,Z2615⟩⟩,⟨⟨⟨Z188,(R Z2829 u53 53),Z188,Z188⟩,⟨(R Z897 u114 114),Z3620,(R Z897 u114 114),(R Z897 u114 114)⟩,⟨Z1485,Z4094,Z1485,Z1485⟩,Z2042⟩,⟨⟨(R u42 Z428 42),(R (R (R u57 Z2929 57) u58 58) u61 61),(R u42 Z428 42),(R u42 Z428 42)⟩,⟨Z1002,Z3828,Z1002,Z1002⟩,Z1576,Z2304⟩,⟨⟨Z580,Z3303,Z580,Z580⟩,⟨Z1165,Z3937,Z1165,Z1165⟩,(R (R Z1743 u106 106) u114 114),Z2432⟩,⟨⟨(R u71 Z727 71),Z3470,(R u71 Z727 71),(R u71 Z727 71)⟩,⟨Z1365,Z4013,Z1365,Z1365⟩,Z1895,Z2647⟩⟩,⟨⟨⟨(R u70 Z276 70),Z2849,(R u70 Z276 70),(R u70 Z276 70)⟩,⟨Z929,Z3670,Z929,Z929⟩,⟨Z1509,Z4134,Z1509,Z1509⟩,(R u42 Z2118 42)⟩,⟨⟨Z480,Z3097,Z480,Z480⟩,⟨(R Z1051 u69 69),Z3875,(R Z1051 u69 69),(R Z1051 u69 69)⟩,Z1608,(R u42 Z2335 42)⟩,⟨⟨Z618,Z3320,Z618,Z618⟩,⟨Z1198,Z3953,Z1198,Z1198⟩,(R u107 Z1783 107),Z2471⟩,⟨⟨Z763,Z3510,Z763,Z763⟩,⟨Z1392,Z4032,Z1392,Z1392⟩,(R u70 Z1935 70),Z2683⟩⟩⟩,⟨⟨⟨⟨(R u65 Z31 65),(R u50 Z2764 50),(R u65 Z31 65),(R u65 Z31 65)⟩,⟨(R u1 Z804 1),Z3570,(R u1 Z804 1),(R u1 Z804 1)⟩,⟨Z1419,(R Z4058 u53 53),Z1419,Z1419⟩,(R u7 Z1977 7)⟩,⟨⟨(R u71 Z312 71),(R Z2883 u64 64),(R u71 Z312 71),(R u71 Z312 71)⟩,⟨Z965,Z3756,Z965,Z965⟩,⟨Z1539,(R Z4161 u53 53),Z1539,Z1539⟩,(R (R u107 Z2221 107) u123 123)⟩,⟨⟨Z534,Z3231,Z534,Z534⟩,⟨(R u70 Z1099 70),Z3903,(R u70 Z1099 70),(R u70 Z1099 70)⟩,Z1636,(R Z2378 u106 106)⟩,⟨⟨(R u70 Z661 70),Z3375,(R u70 Z661 70),(R u70 Z661 70)⟩,⟨Z1271,Z3979,Z1271,Z1271⟩,Z1833,(R u50 Z2547 50)⟩⟩,⟨⟨⟨(R u7 (R u1 Z100 1) 7),(R Z2801 u114 114),(R u7 (R u1 Z100 1) 7),(R u7 (R u1 Z100 1) 7)⟩,⟨(R u50 Z858 50),Z3599,(R u50 Z858 50),(R u50 Z858 50)⟩,⟨Z1457,Z4077,Z1457,Z1457⟩,Z2017⟩,⟨⟨(R u1 Z377 1),Z2906,(R u1 Z377 1),(R u1 Z377 1)⟩,⟨Z987,Z3787,Z987,Z987⟩,Z1562,Z2268⟩,⟨⟨Z563,Z3291,Z563,Z563⟩,⟨(R u71 Z1139 71),Z3923,(R u71 Z1139 71),(R u71 Z1139 71)⟩,Z1693,(R u107 Z2413 107)⟩,⟨⟨(R u7 Z697 7),Z3433,(R u7 Z697 7),(R u7 Z697 7)⟩,⟨Z1328,Z3999,Z1328,Z1328⟩,(R (R Z1875 u5 5) u53 53),Z2619⟩⟩,⟨⟨⟨(R u6 Z256 6),Z2835,(R u6 Z256 6),(R u6 Z256 6)⟩,⟨Z903,Z3645,Z903,Z903⟩,⟨Z1490,(R Z4099 u60 60),Z1490,Z1490⟩,Z2049⟩,⟨⟨(R u42 Z437 42),(R u122 (R (R Z2998 u106 106) u114 114) 122),(R u42 Z437 42),(R u42 Z437 42)⟩,⟨Z1009,Z3833,Z1009,Z1009⟩,Z1582,(R (R Z2323 u105 105) u125 125)⟩,⟨⟨Z587,Z3307,Z587,Z587⟩,⟨Z1174,Z3941,Z1174,Z1174⟩,Z1749,Z2439⟩,⟨⟨Z735,Z3479,Z735,Z735⟩,⟨(R Z1373 u123 123),Z4017,(R Z1373 u123 123),(R Z1373 u123 123)⟩,(R Z1904 u69 69),Z2653⟩⟩,⟨⟨⟨(R u70 (R Z280 u69 69) 70),Z2855,(R u70 (R Z280 u69 69) 70),(R u70 (R Z280 u69 69) 70)⟩,⟨Z937,Z3690,Z937,Z937⟩,⟨Z1513,Z4138,Z1513,Z1513⟩,(R u42 Z2124 42)⟩,⟨⟨Z501,(R (R (R Z3180 u58 58) u61 61) u64 64),Z501,Z501⟩,⟨(R u6 Z1060 6),Z3879,(R u6 Z1060 6),(R u6 Z1060 6)⟩,(R Z1612 u64 64),(R u42 Z2340 42)⟩,⟨⟨(R Z627 u69 69),Z3324,(R Z627 u69 69),(R Z627 u69 69)⟩,⟨Z1207,Z3961,Z1207,Z1207⟩,Z1795,Z2476⟩,⟨⟨Z772,Z3517,Z772,Z772⟩,⟨Z1403,Z4036,Z1403,Z1403⟩,(R u70 Z1944 70),Z2693⟩⟩⟩,⟨⟨⟨⟨Z35,Z2768,Z35,Z35⟩,⟨(R u1 Z811 1),Z3577,(R u1 Z811 1),(R u1 Z811 1)⟩,⟨Z1427,Z4062,Z1427,Z1427⟩,(R u71 Z1991 71)⟩,⟨⟨(R u7 (R u6 Z316 6) 7),Z2887,(R u7 (R u6 Z316 6) 7),(R u7 (R u6 Z316 6) 7)⟩,⟨Z973,Z3760,Z973,Z973⟩,⟨Z1544,(R Z4165 u60 60),Z1544,Z1544⟩,(R u42 Z2236 42)⟩,⟨⟨Z543,(R (R Z3235 u61 61) u64 64),Z543,Z543⟩,⟨Z1105,Z3907,Z1105,Z1105⟩,Z1640,Z2384⟩,⟨⟨(R u70 Z670 70),Z3382,(R u70 Z670 70),(R u70 Z670 70)⟩,⟨Z1280,Z3983,Z1280,Z1280⟩,Z1839,(R (R u50 Z2562 50) u58 58)⟩⟩,⟨⟨⟨(R u71 (R u65 Z126 65) 71),Z2806,(R u71 (R u65 Z126 65) 71),(R u71 (R u65 Z126 65) 71)⟩,⟨Z872,Z3610,Z872,Z872⟩,⟨(R (R Z1477 u89 89) u125 125),Z4084,(R (R Z1477 u89 89) u125 125),(R (R Z1477 u89 89) u125 125)⟩,Z2025⟩,⟨⟨(R u1 Z386 1),Z2910,(R u1 Z386 1),(R u1 Z386 1)⟩,⟨Z991,Z3810,Z991,Z991⟩,Z1566,Z2280⟩,⟨⟨Z569,Z3295,Z569,Z569⟩,⟨(R u71 Z1148 71),(R Z3929 u53 53),(R u71 Z1148 71),(R u71 Z1148 71)⟩,(R u50 Z1699 50),Z2418⟩,⟨⟨(R u7 Z704 7),Z3439,(R u7 Z704 7),(R u7 Z704 7)⟩,⟨Z1343,(R Z4005 u53 53),Z1343,Z1343⟩,Z1880,Z2630⟩⟩,⟨⟨⟨(R u6 Z262 6),Z2839,(R u6 Z262 6),(R u6 Z262 6)⟩,⟨Z913,Z3654,Z913,Z913⟩,⟨Z1494,Z4105,Z1494,Z1494⟩,Z2060⟩,⟨⟨Z450,(R u122 Z3089 122),Z450,Z450⟩,⟨Z1034,Z3840,Z1034,Z1034⟩,Z1586,(R (R Z2327 u105 105) u125 125)⟩,⟨⟨(R Z601 u5 5),Z3311,(R Z601 u5 5),(R Z601 u5 5)⟩,⟨Z1184,Z3945,Z1184,Z1184⟩,(R Z1770 u43 43),Z2450⟩,⟨⟨Z746,Z3489,Z746,Z746⟩,⟨Z1377,Z4023,Z1377,Z1377⟩,(R u6 Z1915 6),(R u50 Z2660 50)⟩⟩,⟨⟨⟨(R u7 Z294 7),Z2859,(R u7 Z294 7),(R u7 Z294 7)⟩,⟨Z947,Z3708,Z947,Z947⟩,⟨Z1519,Z4143,Z1519,Z1519⟩,(R (R u42 Z2138 42) u58 58)⟩,⟨⟨(R u107 Z507 107),(R (R Z3184 u58 58) u64 64),(R u107 Z507 107),(R u107 Z507 107)⟩,⟨(R u6 Z1071 6),Z3883,(R u6 Z1071 6),(R u6 Z1071 6)⟩,Z1616,Z2345⟩,⟨⟨Z633,Z3331,Z633,Z633⟩,⟨Z1215,Z3967,Z1215,Z1215⟩,Z1808,Z2483⟩,⟨⟨Z781,Z3524,Z781,Z781⟩,⟨Z1407,(R Z4043 u53 53),Z1407,Z1407⟩,(R u70 Z1950 70),(R Z2697 u114 114)⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p2471401 ok2471401)
