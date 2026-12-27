import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H3_R1_H4_R1_H4_R1_H1_R1_H2_R1_H1_R1_H1_R1_H2_R1_H2_R1_H1_R1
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
private def s2172507 : Store4 := (node (node (node (node (node (lf 286739) (lf 12953559213) (lf 1941739) (lf 286739)) (node (lf 102814874558611) (lf 127008023060679) (lf 3244301) (lf 102814874558611)) (node (lf 100617059377319) (lf 51682885648406) (lf 109964048269376) (lf 100617059377319)) (node (lf 864788446912544936) (lf 140202699579551) (lf 864788446912544936) (lf 864788446912544936))) (node (node (lf 1679533) (lf 69823216672799) (lf 140753327947984) (lf 1679533)) (node (lf 14832345243) (lf 12175328513094859710530) (lf 3277083) (lf 14832345243)) (node (lf 1400875) (lf 52232909905947) (lf 123159664394326) (lf 1400875)) (node (lf 279253966913945622) (lf 843875) (lf 279253966913945622) (lf 279253966913945622))) (node (node (lf 1677893651) (lf 140200551833775) (lf 70377267773502) (lf 1677893651)) (node (lf 12819095703) (lf 7315628109) (lf 3178833) (lf 12819095703)) (node (lf 3288703013) (lf 15101305051) (lf 3288703013) (lf 3288703013)) (node (lf 35737953443865) (lf 495453140528414758) (lf 35737953443865) (lf 35737953443865))) (node (node (lf 963857191877664914) (lf 9445602264933327044768) (lf 17249067233) (lf 963857191877664914)) (node (lf 11476967587) (lf 53331750395977) (lf 126455112319016) (lf 11476967587)) (node (lf 11879702699) (lf 69825364418591) (lf 11879702699) (lf 11879702699)) (node (lf 105015911211163) (lf 128108608430249) (lf 105015911211163) (lf 105015911211163)))) (node (node (node (lf 1335443) (lf 35738356244535) (lf 15906726061) (lf 1335443)) (node (lf 120409073901723) (lf 1035941177416278210) (lf 3162383) (lf 120409073901723)) (node (lf 127005338427555) (lf 122060287959190) (lf 126456722931776) (lf 127005338427555)) (node (lf 417811) (lf 576514084926357584) (lf 417811) (lf 417811))) (node (node (lf 1695903) (lf 106115691405471) (lf 1153051262549885104) (lf 1695903)) (node (lf 2214846491) (lf 129207314784459) (lf 3178801) (lf 2214846491)) (node (lf 10994736874783114616866) (lf 414381199000682522) (lf 126458870415456) (lf 10994736874783114616866)) (node (lf 104465954168982) (lf 7181492323) (lf 104465954168982) (lf 104465954168982))) (node (node (lf 30238247673875) (lf 9371806279240076607646) (lf 17181958334) (lf 30238247673875)) (node (lf 35736342732825) (lf 8707854109071898132676) (lf 3342685) (lf 35736342732825)) (node (lf 11879686315) (lf 15101304989) (lf 11879686315) (lf 11879686315)) (node (lf 101717107875993) (lf 15571148998) (lf 101717107875993) (lf 101717107875993))) (node (node (lf 252219172996694024) (lf 13356277955) (lf 2105537) (lf 252219172996694024)) (node (lf 303139) (lf 14027432137) (lf 1490998) (lf 303139)) (node (lf 12819226791) (lf 123710025195679) (lf 12819226791) (lf 12819226791)) (node (lf 104466155389082) (lf 61030211084363) (lf 104466155389082) (lf 104466155389082)))) (node (node (node (lf 40134926082057) (lf 69823350956079) (lf 69826438324303) (lf 40134926082057)) (node (lf 2214830107) (lf 468418346611163144) (lf 3293455) (lf 2214830107)) (node (lf 3837174995301750325284) (lf 123709622509721) (lf 123158724870216) (lf 3837174995301750325284)) (node (lf 3959840787) (lf 123709890961617) (lf 3959840787) (lf 3959840787))) (node (node (lf 1812111379) (lf 140200686117047) (lf 2105581) (lf 1812111379)) (node (lf 4228112407) (lf 981897982156300482) (lf 3277119) (lf 4228112407)) (node (lf 129204227498147) (lf 122060556427418) (lf 139653412798566) (lf 129204227498147)) (node (lf 4362543159) (lf 59380608024644) (lf 4362543159) (lf 4362543159))) (node (node (lf 10256777031044749778962) (lf 4722659250934311747632) (lf 2105473) (lf 10256777031044749778962)) (node (lf 123708011454623) (lf 7449731143) (lf 3252619) (lf 123708011454623)) (node (lf 15906218149) (lf 69825498701915) (lf 15906218149) (lf 15906218149)) (node (lf 1531963) (lf 860263) (lf 1531963) (lf 1531963))) (node (node (lf 119309428072601) (lf 1459208065542299714) (lf 3187075) (lf 119309428072601)) (node (lf 11544076450) (lf 6107619411) (lf 139650191573046) (lf 11544076450)) (node (lf 1369121227842879528) (lf 140202833862863) (lf 1369121227842879528) (lf 1369121227842879528)) (node (lf 4094124061) (lf 495454789460115498) (lf 4094124061) (lf 4094124061)))) (node (node (node (lf 630813) (lf 69823216705591) (lf 13503516619794991923246) (lf 630813)) (node (lf 6241361941) (lf 1663051) (lf 3227925) (lf 6241361941)) (node (lf 6789194545579406164104) (lf 123159866572952) (lf 1835104) (lf 6789194545579406164104)) (node (lf 32989107224596) (lf 9445746397716005191888) (lf 32989107224596) (lf 32989107224596))) (node (node (lf 5570224147) (lf 105015911309471) (lf 2089087) (lf 5570224147)) (node (lf 12819112095) (lf 5436448837) (lf 3342661) (lf 12819112095)) (node (lf 129205167022243) (lf 53332555817037) (lf 129205167022243) (lf 129205167022243)) (node (lf 4362543129) (lf 61029942616103) (lf 4362543129) (lf 4362543129))) (node (node (lf 118209782161559) (lf 106115691389089) (lf 8657838145) (lf 118209782161559)) (node (lf 864779649745649816) (lf 14966989007) (lf 128653061865496) (lf 864779649745649816)) (node (lf 4228259887) (lf 69825364451415) (lf 4228259887) (lf 4228259887)) (node (lf 279256166205636650) (lf 860201) (lf 279256166205636650) (lf 279256166205636650))) (node (node (lf 10404224882845128286226) (lf 56630687899719) (lf 3326211) (lf 10404224882845128286226)) (node (lf 56628540137507) (lf 6107586579) (lf 123157785346106) (lf 56628540137507)) (node (lf 12953460911) (lf 122610245099679) (lf 12953460911) (lf 12953460911)) (node (lf 106115557187741) (lf 15772237994) (lf 106115557187741) (lf 106115557187741))))) (node (node (node (node (lf 548883) (lf 12953559197) (lf 15906726093) (lf 548883)) (node (lf 120407060603027) (lf 118211393151171) (lf 3260685) (lf 120407060603027)) (node (lf 127005338443943) (lf 51682885550102) (lf 1572928) (lf 127005338443943)) (node (lf 450611) (lf 8265145767599913156766) (lf 450611) (lf 450611))) (node (node (lf 13691617436) (lf 96111964126363120197550110) (lf 140753327947952) (lf 13691617436)) (node (lf 12684894365) (lf 129206509478091) (lf 3227943) (lf 12684894365)) (node (lf 58827831894059) (lf 423388948615282762) (lf 128657222615126) (lf 58827831894059)) (node (lf 101717107859607) (lf 876643) (lf 101717107859607) (lf 101717107859607))) (node (node (lf 1946361877) (lf 140200551833759) (lf 69826371108926) (lf 1946361877)) (node (lf 14966841503) (lf 14027432139) (lf 3342673) (lf 14966841503)) (node (lf 7315267629) (lf 14832853197) (lf 7315267629) (lf 7315267629)) (node (lf 3825541145) (lf 468430992672604198) (lf 3825541145) (lf 3825541145))) (node (node (lf 1253401) (lf 9445602263833815416992) (lf 17249067201) (lf 1253401)) (node (lf 11476983971) (lf 1513254010252525640) (lf 139649252048936) (lf 11476983971)) (node (lf 11879702695) (lf 123710025195735) (lf 11879702695) (lf 11879702695)) (node (lf 104466222637226) (lf 15638012073) (lf 104466222637226) (lf 104466222637226)))) (node (node (node (lf 1597587) (lf 69823350956091) (lf 1941709) (lf 1597587)) (node (lf 120409073868947) (lf 1646665) (lf 3211535) (lf 120409073868947)) (node (lf 127005875298467) (lf 118761685827734) (lf 128655746220096) (lf 127005875298467)) (node (lf 3959873587) (lf 576514084926357536) (lf 3959873587) (lf 3959873587))) (node (node (lf 1695919) (lf 140200686117051) (lf 811059) (lf 1695919)) (node (lf 2214846487) (lf 129206509461699) (lf 3244337) (lf 2214846487)) (node (lf 102816082665643) (lf 423388398255423514) (lf 128657893703776) (lf 102816082665643)) (node (lf 101167352037526) (lf 7181459523) (lf 101167352037526) (lf 101167352037526))) (node (node (lf 30238650343447) (lf 1581121) (lf 140754602934462) (lf 30238650343447)) (node (lf 53330676293661) (lf 1695823) (lf 3318163) (lf 53330676293661)) (node (lf 11611234469) (lf 1826911) (lf 11611234469) (lf 11611234469)) (node (lf 106115288604825) (lf 15571148966) (lf 106115288604825) (lf 106115288604825))) (node (node (lf 101715631349911) (lf 13624729795) (lf 17248821441) (lf 101715631349911)) (node (lf 3020234789) (lf 15101206733) (lf 117659958689846) (lf 3020234789)) (node (lf 1450033) (lf 123710025162959) (lf 1450033) (lf 1450033)) (node (lf 1548349) (lf 61030076801067) (lf 1548349) (lf 1548349)))) (node (node (node (lf 11275534473) (lf 69823350956063) (lf 69826438324271) (lf 11275534473)) (node (lf 1946378261) (lf 128106595147973) (lf 3326223) (lf 1946378261)) (node (lf 3837174991453258285064) (lf 119311441666201) (lf 126457259802696) (lf 3837174991453258285064)) (node (lf 32989107339300) (lf 141302345474265) (lf 32989107339300) (lf 32989107339300))) (node (node (lf 3422724115) (lf 140200686117039) (lf 1941725) (lf 3422724115)) (node (lf 6375596055) (lf 1053955576194228418) (lf 3350935) (lf 6375596055)) (node (lf 129205167038635) (lf 120960977551514) (lf 139653681234026) (lf 129205167038635)) (node (lf 466999) (lf 59380608024612) (lf 466999) (lf 466999))) (node (node (lf 10256777044239291965458) (lf 4722659250934311747616) (lf 8658083937) (lf 10256777044239291965458)) (node (lf 106113677893785) (lf 7449862223) (lf 3187075) (lf 106113677893785)) (node (lf 8707709976289488486564) (lf 69825498701911) (lf 8707709976289488486564) (lf 8707709976289488486564)) (node (lf 34638710399019) (lf 7047274537) (lf 34638710399019) (lf 34638710399019))) (node (node (lf 7969714099905612644488) (lf 13423386818) (lf 3195139) (lf 7969714099905612644488)) (node (lf 11544101029) (lf 5839151171) (lf 105565599039546) (lf 11544101029)) (node (lf 1369129474381430828) (lf 140202833862815) (lf 1369129474381430828) (lf 1369129474381430828)) (node (lf 4362575917) (lf 130307900137643) (lf 4362575917) (lf 4362575917)))) (node (node (node (lf 147339658756124) (lf 69823216705583) (lf 15906709713) (lf 147339658756124)) (node (lf 6241624093) (lf 58829979639883) (lf 3227927) (lf 6241624093)) (node (lf 8560118009301034123428) (lf 1794139) (lf 1884262) (lf 8560118009301034123428)) (node (lf 1499191) (lf 9445746397716005126304) (lf 1499191) (lf 1499191))) (node (node (lf 10403111059) (lf 140200551866551) (lf 69826438225983) (lf 10403111059)) (node (lf 10671579287) (lf 6241787981) (lf 3162439) (lf 10671579287)) (node (lf 1053937981860438178) (lf 53332555816989) (lf 1053937981860438178) (lf 1053937981860438178)) (node (lf 532537) (lf 61029808365607) (lf 532537) (lf 532537))) (node (node (lf 118209782145171) (lf 7121298999747529801888) (lf 2105599) (lf 118209782145171)) (node (lf 1008894837821505688) (lf 13893198023) (lf 109962437656616) (lf 1008894837821505688)) (node (lf 3154468903) (lf 69825364451407) (lf 3154468903) (lf 3154468903)) (node (lf 279256166205636634) (lf 7047028777) (lf 279256166205636634) (lf 279256166205636634))) (node (node (lf 10404368998033204142098) (lf 12027736546106405347394) (lf 3350935) (lf 10404368998033204142098)) (node (lf 56628540203047) (lf 1761367) (lf 126456320278586) (lf 56628540203047)) (node (lf 106114751766697) (lf 140202699612367) (lf 106114751766697) (lf 106114751766697)) (node (lf 12953559227) (lf 1941613) (lf 12953559227) (lf 12953559227))))) (node (node (node (node (lf 548899) (lf 864795044787617948) (lf 15906726061) (lf 548899)) (node (lf 120409073885339) (lf 127008023044291) (lf 3293453) (lf 120409073885339)) (node (lf 127005875314855) (lf 122609976533143) (lf 117660629778496) (lf 127005875314855)) (node (lf 483379) (lf 9371954918370892693662) (lf 483379) (lf 483379))) (node (node (lf 148439304618014) (lf 106115691405495) (lf 140753327751344) (lf 148439304618014)) (node (lf 14832378013) (lf 120410282221763) (lf 3260715) (lf 14832378013)) (node (lf 58827831861283) (lf 423388948615282714) (lf 139652339056726) (lf 58827831861283)) (node (lf 105015642742935) (lf 811075) (lf 105015642742935) (lf 105015642742935))) (node (node (lf 1243008891927830546) (lf 7084410014100092207262) (lf 141304358756543) (lf 1243008891927830546)) (node (lf 1318945) (lf 15906480331) (lf 3178845) (lf 1318945)) (node (lf 4094009381) (lf 14832853149) (lf 4094009381) (lf 4094009381)) (node (lf 106115288719529) (lf 495452590436827174) (lf 106115288719529) (lf 106115288719529))) (node (node (lf 13745439023113) (lf 4765294659) (lf 141304358772929) (lf 13745439023113)) (node (lf 93469629776035) (lf 1513262256791076940) (lf 102266795671606) (lf 93469629776035)) (node (lf 12819243183) (lf 123710025195727) (lf 12819243183) (lf 12819243183)) (node (lf 104466222637210) (lf 128108541313192) (lf 104466222637210) (lf 104466222637210)))) (node (node (node (lf 1597603) (lf 35738356211743) (lf 1941677) (lf 1597603)) (node (lf 837756402579759250) (lf 44535120453701) (lf 3244303) (lf 837756402579759250)) (node (lf 127005875364007) (lf 122060220711062) (lf 139650862661696) (lf 127005875364007)) (node (lf 3691405347) (lf 576514084926259232) (lf 3691405347) (lf 3691405347))) (node (node (lf 13825851550) (lf 106115691372719) (lf 679987) (lf 13825851550)) (node (lf 4228128799) (lf 129207314800843) (lf 3309873) (lf 4228128799)) (node (lf 129204361732267) (lf 121510733373595) (lf 139653010145376) (lf 129204361732267)) (node (lf 855785096552431766) (lf 7181459491) (lf 855785096552431766) (lf 855785096552431766))) (node (node (lf 47832447000599) (lf 35738356260897) (lf 140754602934462) (lf 47832447000599)) (node (lf 53330676293657) (lf 6376005711) (lf 3285391) (lf 53330676293657)) (node (lf 12685025453) (lf 53332690034775) (lf 12685025453) (lf 12685025453)) (node (lf 101717040758936) (lf 127558852591782) (lf 101717040758936) (lf 101717040758936))) (node (node (lf 119307817394327) (lf 4899512387) (lf 17248821441) (lf 119307817394327)) (node (lf 335909) (lf 15101206729) (lf 126456051843126) (lf 335909)) (node (lf 35737416622121) (lf 140202833862871) (lf 35737416622121) (lf 35737416622121)) (node (lf 4362575931) (lf 495455339820105802) (lf 4362575931) (lf 4362575931)))) (node (node (node (lf 13423018121) (lf 34638576148527) (lf 69826438291535) (lf 13423018121)) (node (lf 6241361947) (lf 119311039013063) (lf 3178773) (lf 6241361947)) (node (lf 3837174995301750308872) (lf 123709622395033) (lf 1753174) (lf 3837174995301750308872)) (node (lf 32989107339284) (lf 123709890961569) (lf 32989107339284) (lf 32989107339284))) (node (node (lf 5570207763) (lf 140200686117023) (lf 1941693) (lf 5570207763)) (node (lf 10805829787) (lf 1679437) (lf 3178821) (lf 10805829787)) (node (lf 102816082649251) (lf 122060489179290) (lf 102816082649251) (lf 102816082649251)) (node (lf 4362543159) (lf 57181181870116) (lf 4362543159) (lf 4362543159))) (node (node (lf 100615582834835) (lf 4722659249834531618848) (lf 8658083905) (lf 100615582834835)) (node (lf 123708011454621) (lf 14027448523) (lf 3219847) (lf 123708011454621)) (node (lf 3288719403) (lf 69825498701903) (lf 3288719403) (lf 3288719403)) (node (lf 34638710399003) (lf 7047274537) (lf 34638710399003) (lf 34638710399003))) (node (node (lf 1269787) (lf 1630279) (lf 3219847) (lf 1269787)) (node (lf 1368103) (lf 5839151123) (lf 1523770) (lf 1368103)) (node (lf 106114751783081) (lf 122610245099727) (lf 106114751783081) (lf 106114751783081)) (node (lf 4362575901) (lf 15839617226) (lf 4362575901) (lf 4362575901)))) (node (node (node (lf 1417373) (lf 69823216705567) (lf 15906709681) (lf 1417373)) (node (lf 10805813403) (lf 58829979607107) (lf 3277079) (lf 10805813403)) (node (lf 8560081976655523119240) (lf 51133398278219) (lf 1917034) (lf 8560081976655523119240)) (node (lf 30239992635415) (lf 9445746397715736690848) (lf 30239992635415) (lf 30239992635415))) (node (node (lf 84672462880915) (lf 140200551866543) (lf 70377267904606) (lf 84672462880915)) (node (lf 12819095707) (lf 6241755205) (lf 3227975) (lf 12819095707)) (node (lf 3020251173) (lf 12839366271999406604316) (lf 3020251173) (lf 3020251173)) (node (lf 466985) (lf 61029808136231) (lf 466985) (lf 466985))) (node (node (lf 118209782210711) (lf 9445602264933595545776) (lf 17249067233) (lf 118209782210711)) (node (lf 2885984291) (lf 14966972619) (lf 1376296) (lf 2885984291)) (node (lf 7449468967) (lf 69825364451359) (lf 7449468967) (lf 7449468967)) (node (lf 279255615845777434) (lf 15638257865) (lf 279255615845777434) (lf 279255615845777434))) (node (node (lf 102815008792731) (lf 12027736550504854511682) (lf 3178765) (lf 102815008792731)) (node (lf 10846928735012546469922) (lf 52232641470487) (lf 128655343566906) (lf 10846928735012546469922)) (node (lf 12953460909) (lf 140202699612319) (lf 12953460909) (lf 12953460909)) (node (lf 12685107373) (lf 7315742797) (lf 12685107373) (lf 12685107373))))) (node (node (node (node (lf 141841429446674) (lf 1564735) (lf 15906726093) (lf 141841429446674)) (node (lf 102815008776339) (lf 127008023109831) (lf 3326221) (lf 102815008776339)) (node (lf 100617059360931) (lf 122060287959238) (lf 123158187999296) (lf 100617059360931)) (node (lf 417827) (lf 1843297) (lf 417827) (lf 417827))) (node (node (lf 1433759) (lf 106115691405487) (lf 140753059315888) (lf 1433759)) (node (lf 14832607389) (lf 129206375243971) (lf 3309867) (lf 14832607389)) (node (lf 10994520702001000833058) (lf 423388948615217178) (lf 126458467762266) (lf 10994520702001000833058)) (node (lf 104465954168998) (lf 811043) (lf 104465954168998) (lf 104465954168998))) (node (node (lf 1237015) (lf 9371810785588483047582) (lf 17181958366) (lf 1237015)) (node (lf 53330676293663) (lf 14832771277) (lf 3277149) (lf 53330676293663)) (node (lf 7315365933) (lf 15101305037) (lf 7315365933) (lf 7315365933)) (node (lf 106115288719513) (lf 128108608413863) (lf 106115288719513) (lf 106115288719513))) (node (node (lf 252219172996694036) (lf 5033746499) (lf 2105569) (lf 252219172996694036)) (node (lf 1351717) (lf 15101206735) (lf 105565330604086) (lf 1351717)) (node (lf 12819226795) (lf 140202833862875) (lf 12819226795) (lf 12819226795)) (node (lf 103366643761306) (lf 1925227) (lf 103366643761306) (lf 103366643761306)))) (node (node (node (lf 13020446866) (lf 69823350956087) (lf 69826438324327) (lf 13020446866)) (node (lf 981871590655615122) (lf 468414498119122952) (lf 3260687) (lf 981871590655615122)) (node (lf 1384489) (lf 123709622509769) (lf 1638472) (lf 1384489)) (node (lf 3959840803) (lf 123710025212113) (lf 3959840803) (lf 3959840803))) (node (node (lf 1543675923) (lf 106115691372703) (lf 6577340466) (lf 1543675923)) (node (lf 4228112411) (lf 129207314768067) (lf 3277117) (lf 4228112411)) (node (lf 102815948431523) (lf 122060556427466) (lf 128658296356966) (lf 102815948431523)) (node (lf 104465886920854) (lf 7315431461) (lf 104465886920854) (lf 104465886920854))) (node (node (lf 10256632915856673923090) (lf 35738356162593) (lf 17114579134) (lf 10256632915856673923090)) (node (lf 106113677910169) (lf 7449747535) (lf 3309935) (lf 106113677910169)) (node (lf 12684992677) (lf 53332690034767) (lf 12684992677) (lf 12684992677)) (node (lf 105565532782744) (lf 15503769766) (lf 105565532782744) (lf 105565532782744))) (node (node (lf 119309428007061) (lf 5167980613) (lf 3162371) (lf 119309428007061)) (node (lf 368677) (lf 1008921229322191048) (lf 128655075131446) (lf 368677)) (node (lf 35737416605737) (lf 123710025162911) (lf 35737416605737) (lf 35737416605737)) (node (lf 4094124077) (lf 495455339820105770) (lf 4094124077) (lf 4094124077)))) (node (node (node (lf 13423149193) (lf 34638576148511) (lf 69826438291503) (lf 13423149193)) (node (lf 4093878293) (lf 8560262142083443769480) (lf 3195157) (lf 4093878293)) (node (lf 128105521160357) (lf 119311374549144) (lf 1785946) (lf 128105521160357)) (node (lf 30789681315860) (lf 123709890896033) (lf 30789681315860) (lf 30789681315860))) (node (node (lf 1812127763) (lf 105015911309487) (lf 140753327849660) (lf 1812127763)) (node (lf 10805829783) (lf 7315497035) (lf 3227973) (lf 10805829783)) (node (lf 129205167055019) (lf 1810525) (lf 129205167055019) (lf 129205167055019)) (node (lf 4362543145) (lf 1892455) (lf 4362543145) (lf 4362543145))) (node (node (lf 118208171548823) (lf 106115691421857) (lf 70927023611969) (lf 118208171548823)) (node (lf 123708011454617) (lf 14027448519) (lf 1245208) (lf 123708011454617)) (node (lf 3288719399) (lf 69825498701855) (lf 3288719399) (lf 3288719399)) (node (lf 34638576115755) (lf 860233) (lf 34638576115755) (lf 34638576115755))) (node (node (lf 50029725442067) (lf 56630151028807) (lf 3227907) (lf 50029725442067)) (node (lf 56628540153895) (lf 6107586627) (lf 117660227125306) (lf 56628540153895)) (node (lf 11879702697) (lf 140202699612375) (lf 11879702697) (lf 11879702697)) (node (lf 11658630518499585654812) (lf 15839617194) (lf 11658630518499585654812) (lf 11658630518499585654812)))) (node (node (node (lf 1679517) (lf 69823216672815) (lf 15906513073) (lf 1679517)) (node (lf 12684861595) (lf 12175256455500821782594) (lf 3195163) (lf 12684861595)) (node (lf 8560118009301034123400) (lf 51133398278171) (lf 2080894) (lf 8560118009301034123400)) (node (lf 279253966913945638) (lf 9445746396616225063072) (lf 279253966913945638) (lf 279253966913945638))) (node (node (lf 1220629) (lf 140200551866527) (lf 70377267904574) (lf 1220629)) (node (lf 14966579355) (lf 7315497029) (lf 3195211) (lf 14966579355)) (node (lf 4094009387) (lf 1567303803656044572) (lf 4094009387) (lf 4094009387)) (node (lf 466969) (lf 495453140528414790) (lf 466969) (lf 466969))) (node (node (lf 819742003801809042) (lf 9445602264933595480224) (lf 17249067201) (lf 819742003801809042)) (node (lf 2886000675) (lf 53331750412365) (lf 123156577386536) (lf 2886000675)) (node (lf 7449600047) (lf 69825364418639) (lf 7449600047) (lf 7449600047)) (node (lf 105016045559963) (lf 15638257833) (lf 105016045559963) (lf 105016045559963))) (node (node (lf 120407194837147) (lf 118211393167559) (lf 3195149) (lf 120407194837147)) (node (lf 100616656707747) (lf 51682885648454) (lf 139650460008506) (lf 100616656707747)) (node (lf 12953460905) (lf 140202699579599) (lf 12953460905) (lf 12953460905)) (node (lf 12685107357) (lf 7315742765) (lf 12685107357) (lf 12685107357))))))
set_option maxRecDepth 524288 in
private def p2172507 : Prog := (q (q (q (ReplayFast.packedGroup 6 0x42401642bf81da0e8413c8417057d0cb61d184130b5105b60de80ed030a0f640cb803f012207b428181eb0b4614740988401086d04c6219848b07ea0fdc19682ad055e05240968131001e00b405b803c8063061410581ed00610246076859c806306540ed8251022e094c018809102da0114240848c83ab146428f81d506a2145a0eac4dd037a145c22080ed07b216742d181eb03aa147420083f50b8e10da2e5c2f90789172610584408b8f0a642e342bf876a14dc15f84748b4703b41d181bd0766168c2ce45c7866e0c9a2dec05906110eae1d582f7085d0b8619c82e1071112ee02c81a8896b12ec25a45b5843206822d4c3b30a6e0ff423a45a3888210f420883fd07fe07c410e821b08fd162e240844c8b13061421744e789ce01e22a9c4830919139e24f853689ab06f426e41b783da06da269c18b033d13461bf84cd870200b2265c1c30022045225fc109079d126e20383f481930ea4064449989361262259c20b0432139a24dc441092e168a24cc4f30926139224bc2190881124602d81a8836f06140db8588891f03340e08254890f08942a8401b8966006a003c4b3000d0096265802488e313342384427899a109a1e2c4d10789120e268849a8903134424c447989aa12fa23bc4d5092d0096248802488e3123c012401b890e006a226c4810035109e241801a800f11e400343c588ee001a021c1b900850d261d483c484f30f4c2c5414b88c61132070c14b01c1045e06681b904a503ee08b8227045200b42a980fb02fe0f7c2da842684b30a1c1e741f987360e6406b831681f7154c08b822b0a3e089c114802d040e146c0bf80fb03f20964229851905ce09e42298519084a14f41a4847084f3103c21284010a3907e607d817f0aa6045c115851f044e08a401684530a320b9c0fc853d0849078613c85c081f7146c2a98117044a13a4115851f044e08a401682cb040e078428c82e709a6171c0e584d7087e060c0bf851b0b5216f4212850f07f60e841d88441033e068413680b30093012407d45c7822e089c114802d05ce05fc115851f040e07e42e3843e89a7134c08b45c7881e1094203851c83f307e406a826283c3045c115851f040e078421f45bf81a6098a0f0c51b022e08ac28f8227045200b4207851d040e1594220851506a2078216cc2d9084d154e08b822b0a3e11b428c855307be08a42288227005a081c2be85650a29154e08b851b08a208ac28f8227045200b4103846d0a3210fc2b28441081e14541a8851d03c3145c156855303c20fe22dac2d7079116a61e8851a817f02fc0f2415385e2145208bc4690b52072c0bf81fb04be16d42df80d501a2045a095c2eb0735045e212842305d60b9c08b8023005a04ac0a945c58266078a2d4c4690b51122624480248b1b09e42c645c382be05740cf44858036132c24245c186b20bc417f4087810e003a2dfc1fb0a7a035412f45bd881e14742ddc17f07c61004211447388e6001a2dac5b504bd12de26884b68b7304dc0f140e181c203c22dbc0e303c5013602684d687c30a041f045b58b5e07922d9c40f087916c61a885948b5f02d404e80da8b5b0bc428b45ab88da0bb421345a982fe07ec12e43c187420f02269c1bb0366140c11284e88977134c25d45a7831608640ed45a58a7610fc2d1c20b09cd0a5608581ae840b0d842204021868e0a5200fc01f004208122d0c23d0891167e0c2818309c914be1d083a30a5d122626984888b3b06140c940f78752103c07b459b830606cc0d04599808e0c322cbc00b050a017c186459588a610f22c9c20b087d16461d183b2891b123401243ad875a10ba2c7c0cd08b20e2a11dc23b089116361d483be8b1703b42a340f781ee0f022c4c0ed0325161e07681988b0b0134180458383d6064a1e6c10b07990bce20783be8193103c1e0406785e611ba021c0c90086019a239c4d508e511fe23f802487e305140a08254856f060c0d0429f87e20fbc15b829e8b03010c0ca44cf837606140f6819287c30f841e4447d88fa006a238c39b0696110a237c47108dd106601284190922132c267411f820a047a25ec203097915fe0e281a68afb0a1c1e442958692008a060c309052a0c3205bc0b70182097a245c345091515ee16a8426889b08cc226457985020c2a2bbc17f04b908c611884488207040c1e544b1841e10fa249c20f0881088e0128223091e133425842cf84f20efa166c2cd059d11ee012847b092515d620a843c8ae703d40d74571881610a229ec40b0a7915be1d0842e8adb0e841df456b87420f0a2b4c2250351159e08283ca8acb0d4c220456386fe111a0b4c169005915861ad84110885157e2298355071a0b3e167843c8abb0c3c18443c5881e0f122adc0c3048d156622082d3087d127e26a849e85a30bfc168843c8aaf0d64220455586e2150a2a9c375055a0cd22a8c1fb03c9153e0bf8260835704140d5454d88a60d44220454b85020f2211ac235089915260f681d8897b0804011411b82fe046a13bc277077d128e26884a2894b134425e44a189421334252454787420eca2a2c3a307e103ee07c80fb0a7314e4003454388b6111a2a0c40107e914fe22d844889170d0c011447f891611d600d847508fd11be23780068a7b103401144078812101c011453b843210fa29cc02508e6135424545378916009229ac1050799) (ReplayFast.packedGroup 6 0x52409d4405825e079a0a8c133080a0fda078c15101e1028e0bc822d014502a6054851a899317d40f344bf83420fbc26642b7829e140a0d8c2370bb9053e0d882b681e7053c07940a384c2097405180da87b7132429f42e985d215c2089c3db02250cb6208832c82eb05d425f4511850a14b20b0c22702c10456236811483ab04340ea44b383a212ca27dc4690be5138601585e085eb0bd426781ed030a11640dd8091037203a403384950952144402244458a5e10ba026c04d0a29019e17a80668583167c217405f89c213ea005c00b00bd0af622284f482ab1494207852281531474207851e80f709441298155015201ea12dc2bd058105ee0bd825a847b08f429f44c988020a0a19ec37d0bb200b20cec3c3033a10ba06ac0d50735006e00d84c9067912fe0fd8227097e07922fbc195006a0112069c469086e098c069853c89c714c413c84e287db103c1f645f582ce07922f9c40d040210da2efc1ff086d170e0c284f68b27061427c44c38bbe008a247c1cb01ae098a1d8c48f00890b0616083b0897304cc01140b5862a027605a809d01b111ee176830f07310b9625c8270857313ec20784fc852313d42c98502836706cc274428f88f6130c147829105720b922dcc2830b71165e11385c28a5b0c1c18885968a1b141c1b644b389660afa0b0c1e302c209721c0c3810879141e286845508a6141a286c52d08b214322f8c51f0bd3115428145e781da1372288c0cb02b107e623681f889db142410784ec820f00b408380e581ca00b2270c4e1036e1422279c43d09cb1474207851a870311041c0840f09c90afe15f84fe89cb13ec1058508899b083c27942cf859e144225fc25d04be072c2d7444f89e6083c2724055835e069c02a800e888b08642744409821a06ba1c0c4fd0416142a1bfc51d0a3e174c28d429380520a4a1b6c03109e90a4e015824884e70614204426988d2109209ac29304d209ca072c13501c908fe11f802c8507059c1fb425988da1092120c3a30769085e1e883c0842b085410b8536825311b4094410b86da150a02ac055039d02ee085837f04821114266810d035e02ec18284be8483042c0d2c37f07021124120802c8217042c12c844f0482090c0ea410b889e0904121810b03aa003c14181a5079d0a0e01682830bcd02ee05d85e9001d17be14385ed846e08e401645eb80ba08bc0d745e9850a0f3a0b2c1650849096602d830c8217042c12c802c8387028c06c41138386004408945e789a20c32110c413044110a61ef84288b8b07f42e241ff83fe07f401145e5844a069a0a2c43f0ab210620a1c147028505060a2814083730f440778547028e064a020c1b90081178e20383f6817f030c05f45e1801a0aac09d40bb80b606ba01dc0bb0075177e09983f6886711b427342d582fa098a08ac433022a0082161c2d5058515fe0a48180879704042bf408d821a0f2a01dc03b0119177608081a689970904224427f84fe0c1a1d4c36d088d049e1ff812685e70f6c26542db87520bca058c2db016115d601d857480c300ec03042558432134a0b8c13907ed03fe07f81a682b3094c12a815902e108ae11584488bb707ec23484368b97084c220430188ae0d4424940b184d60a22039c44101620c0201fc03f008e01ca0a1c14304a10c8e19183e90879139e0bf8422831f0bdc2e540af831e10ba04ac32b064602bc04a84e682070f7c08145d988be08ce1198448885311a40bf84288baf0d6421e40a5814a036a2d5c0e9030e065a030c0bb00c1159e1ef8566833307cc077819886cf0d9c2d545d580ba06ba2e8c2f10ba1174e207843e874b09b41d283b48ba30d641804569838e01642b445cf831210ba118c463046117360f981930283050412845c783ea032c12941e9826e07a22d5c461088d08862088488816708840d080b30881012e110804b034112be1f185aa83ef07dc21384ae8aef11a42bb45c382f2097a2dac3a3085d16a623184468b470ecc0c983fb03d610da2c8c1fb03c5162e07781f30325087e10f85c3087d160609b83f688df0f6407683b282b70e941d3846e824f03bc2c840df82b6037c0934579874e061c21745758176017a020c041031206522a9c35b0ae906f6178842e812306f4048413d86b610f2094c2eb073d04560be842481bb076406e813d0251020e08a811302ae05ca018c03109c6020c0db84690a1912de25b82708a970b6c159448189020112245c41109150aee1c682bb0715128608683ce891703b41ec832c806300c428c440983da076a1f9c18503e21602018c4dd010600c4220820b07e500c6041835706aa06f401883f388d2140a1f7c18b0b690b0e16182ee87d7162c022430386060bfc01c804e86bf0fac09442d186be0b42098c35502610c4e1ee854a8107020c28c42cd83da045a15fc50d041213c20f7c059062615e20eac2870059074e0f5807503b505b60d085c30aa60142098c2cd071101ee03d84a1025102de1d185228107075428f818509ba06f407683d9012207ac0f681f103de140c0cb803f02da0d2c1ab8355010610fc29d82070436074c2748537091211d425481310a3a100421b8345091605f40b9825f04ba04440e380f501b602dc0d74131874604261fe83ee81071374076832d0a3a0afc28d8131086e0cc41978409080e01fc04182ad07e60abc079800f01ca)) (q (ReplayFast.packedGroup 6 0xe1409e432788da10dc1c781148637022415682d684d70b9c154839a83a709ac2a5409f852a075416b809f00761574186826b01620a1c159416783a60b5a08dc17f02ce046a14fc27b05ad042615a829f021103f616980fc853f04840ff81e282c3116c11d4149844a078c2f2816104ba16dc0a440fd858a008a002c53708f20e8c2a2829f000a099c16d834907a603f211bc03700b2102413d410d820608dc08681cf034d0abe18c830684f70abc13d802c818f032c063847e861f161c0ac406788ba15540338448834b116c0d28542812f061c04b40d582e20352004c31b00110ac618d82b085bb0ccc28b42d78662145a045c08b0a2d0b4e1a2851680ff01fc28b4085810a145a044c0890a2d0a961528516858b0d0c28b42af86f2145a156c3690a2d0aa61b28516852b0d8c28b42898682145a142c2ad0a2d09ee1ba851684cb0abc28b41178552145a053c459022d028605380a0838309940e04027889e009a12dc455082d09161c98346840311ac100422d845a0f2a09cc30f04f5003e09c800e847b116c11e41d5865e145a0dcc3350a2d06860dd850281830c3416b80c1051105a60d381c50061059e08e81cb0029030e200845b0186150c1a782dc81870f2423083d50489019e033844701860dc40b48167079e0fe413582c481ab03541fb40a5814a10da0b6c0670a2d03be1698339064d037e25380de8173155c28a40878aa60b92037c1bb0b15014e1c480b904b611f2021c3d1074206ec0dc814101de062421d83b508e609942b6404185c60e2405c833e807b07d4021804100a500de02c85bd061a0a142f784bb035e0a54037803d010e0752019c033034100062ac818b006e00040b643c583120f1211ac17f07be0b62119c5990b3508ae22f822a8167118c059823309a102ce231823501650a8e2298496826f087c0a2412b88da04ac1d3404987de012c02440d5801e0fd205ec46d022a10dc06a853c801f04dc09980bd005a0a8c270800e844f089c20143058a62019c2934281826e00b2129c3a3037908361d081bc82bb0e842b5815d01f902ae10680ab04a5016e187828107ba0f34182805b0615045e0da8183032a17342cd8117089a00bc240440b839616fa0a1c17f091d05061e881430282151a03cc18900f10f0e10784e8834300bc0d043bf87ee15fc212423f8b42158c268823e85cb0d741c2853680d3004403440078856061c0c483b5000e0b9216ec44905ba0fd207ec48d094603f21d3c4bd0a45068e2058436807b068c01e408d8afa02340164397807201421afc3fd028d0b4e1958327031e0cec226414b8742146a09fc42502ca0602059c4630ac6052a01bc18b0a76125c10c83ef043e02cc169816d004a00e401b84a7085e169c0ee813f06bd052e0a5802c852f0a041878296869f1124223828309a102f609c8133010e01f41538022804f009c014834f01790dae1f184e684ff0b9c16c8398801f003c01141c9834e07240d7427b86d609fa12cc39704b104b6096802c84e30f7c27341c9839201820e0c27b096a09c2057c3a7015d01a606681c100d10d3e2f681e2827b0d74244822102790b7e1a7833905be0e2211fc23f089505ae0b5842482bb0f0c0ae83be87ab11842d083d488af128401643ad86d60dbc016436187be14d2177c047008506360c683ac835707240d542c7858e0bba0d5c059035501ce1b08072882b08b4117802c84ef105413b435d86ba172a1c1c0d708da0e0a1e4c46507920f5216ec2dd06e50e7e0c185b4848b08f4200853f05060e7c1224417882e115a102c2130409115e108843e87ab0dc42234215819a157a091c18b078a11cc2468215024507de18885bc81ef1154258408f87aa03da040c45703ed003e040800e80b7016c007408b8116003a004c009011d124624880ff001d0e5602385d08173032c1c640a584c6097405c80a4868f0e5410041ad868e12f20bcc17904d101b603681ac857b0af428f423d8aaa14fc265823c807b00f4007439f8892030c223437d830a0df2050c0a103c90b560c284fe8147009c05142018042080416a4315862a0e7a291c46b086d0dce06180ac86e30dc41b9802c86f700a41bd44b386a210f2162c3f707f20b141584247818600b20f4c23703d102f60f381e3017a091a257c13903cd035623680d4860b0a141858305060d11461a88518889f08a40f14403845200b21f5c30d06120a0418c411b87be046a1edc40306790f262328232812f03a400085ab0326025c1f54385887a057c22043838396153a1bec367085d0dee015824683ef0d442e44147832e064c04b814703ed0bfe008828e85430bc41ac809505fe099c150437782fe12ba17ec2fd08850c1618283c88247048c0ec43678a3e019c2d68514857f0afc259844e867b0bac21042f58b4a113c21f40ad8706019c1c240578612015c01640ab815a02ac0d0406786ce019a15bc12503b1019e0338451088e0adc03382cd8a32116428142b786f60cf2121c2b709d108f6121802c836f146428182cd09ad019e2a1806706f60df4016406787b617641bb85150a4608f428c851d0a5e140c28d84f5030a10bc0c281bb03da065426783d1036e049c03382f5095203340ac451387a20f5c2894523820608f428184f5036e137226dc3a30b11019e1d180670b1113361eb83d909b5019e07480668293) (ReplayFast.packedGroup 6 0xf640934065808600ac1ab835506a60d2c006843b0a0e14741d1841308e21274032806909ea14340d581b680d3019401b84d707d60c4c2b380470a1e01a426e4065848613a4023818307d610bc031839680030fbc000804700c60faa021c02b06a61452015c00d0a31007e16281a6801b147c00f802b001900d60c281ed01ba133a001c48d0a6e11542bc83d100de010c0ae8003029d00ae0d0850308aa0f9c015851b0296019427a820b030a07b426785c90b12050413981d9032a03a401a8321012601ea032c1a10a061154015851b07a2052c20083e708ce0744106858106ba154c12d8065091214dc2468207095211e42e28021086e07ac0ff806b085e076c0c9406b85d60ad42818189029e0a8428a83ad08f60e6c287806d018a0e9408783f102b100ae28181e30055003628f800d0a05006e2078359085e02bc221821b043a0642006c00d0036115402fc0a905210036281805f08aa007c006801b0a5e147428d80a907a210f41a581f709ae049c16d837f04b609d4103813d061a0424177847c80bf006c00684550152175c28a405b8a3614540f0850e801b006c297801f08ce0a2402d8295014e0b5c23d81f7053202c400a809d061a09ac1cd805d005a0bac159800d00ee027c21b83fb01e2106c20f810100be01ac1f6850a80ef0a2423380270bbd016e281805b003601ae22a828907020d2c16b84f500ea082c139405b8512006c00f8467004e06a421b81ff00d6016c28585090a0a140420783d10b19016e175845500b501b61f2833c80d70a242338027086e07fc17581a9016a0aa4035802c80b7146c0548217087a03d41a582d703be01b200dc01b003d00e614e82228037140c00d802b89ea07b4048856709b9006e01581d1070e147428183a308aa068401c82070426084400d805b0a1e0f5c093813d00aa13742f3846f074a0ff423e81f50326161c216814f013212341ad832280ab0f7c08285d50119006e108820708aa0e8c28a82f106b2015426e846f087a0ffc1fe832307d2104400d809500ee0caa02ac105072a06ba01cc455076e0e1c01c82fb00b6143c1eb835d087e15642208413091a0d2c2b384a503ee13742f383a504fa0bfc26b403988aa02e2015c467051206a42b38027086e07f40ff802b01e60bac19e810708ae04fc1e3813500aa0a94164402783520a2429e8435010a13240a682d6803f147c28180ab0072014400f81b307ce022c15f859f09d2115401382f50ab20d7412d84bf033e123407c83bd07760ee40c7819c811713a40d9820f00cb1154200846702a200840b5403984a2007a013c45506ba04da00fc51f003e009c2818455057e0dfa00fc027057e02ac28f801f09d2140c0da8455076e0bd424c855906ba00e4215821f0746051201cc51d09ea104c0c5848d085e063c1908124803f119c1448295014e0b5c00f81d300720c1a00fc01f0345009e28f80270bd2140c274820f06fd01462338289052a029c16b847b0162061c01cc30d062215d2013c0ab004e17a41c384e90a06083c21f855908820d741a5831303660bec28e850f0486104c1eb83a3030608cc246842f04ea120c0c7803900a216ac032828e804f119c144829503520b5c28880850116009c175839907360c4406c40ab8be202dc055851f0b3e0afc220834b017210042338289086e059c27a40ab8156147a106c40108ce0a2408e85de815702dc200846704ca02ac10384ed0b8a008421b81ff023a13a41078183041a1412055c0b708820d2c0a880b90155099605b825188020fdc09081e304130afc281859f0a9213d20f1c40108ce16040a88021086e07fc17583db07be0efa05ac399073602d416b41cf874614720d4c289063502de2f880b6831b13c41cf8532816f147c281818d057e12641a580b7051213d416b807504e5063628183c30366140c220834b0172119c14482d7010a14f40b5c43703d607fc12882eb02d5061e14a8306829b0aa4016401b88fa006c1ac832e8247101c18a40ab8512053408b826503fe008c0388085095d029e14a814c805f08240f6802f0156029c17c82f705be0adc091414f830e0f12017c1ed0156029c0c683ab05be06540a7802f0245013e2e085d104ea011c02783610352018c0e740038006099c04a40c7870a10f41978127082211f4063833b0715076e074818e83af0e2c15d82c6825f0a9c1fa411d822e035416e41018202047205bc3590a0a13dc05b81ed0416162419081da804f008c0ff812f004e078c14a837b056607520c8c19103ae151414e829b0a710aae2eb843d06a21482013c12f080a009c0044223885a0ca2096c49b0bc60aac09641c9869a0d4429241bb85aa06f2053c1bb0b8e029a0afc1c903c901ce220841102be01cc11141db8b86076c27b42c7867e109c26341dd850a0752092c12503b9095e13283f484930f7c219418183020e0a0b2c46904ae0a4c1248437058e059202bc31100ad0c5618a83f486630fd40a88315822e008a02bc3ad00ad091e2358289086d070e0bf853d08d2080c20541a7822e07520c0c46d097a080c0fd853d035a0bac1498165048e04aa0bbc08505b9058e11381e4829b0a240ea407181160b5a035c46705da109423382ed02ca05dc0b182ed08ce06bc0d381cf00d60c52036c39b0732070c038806c805700ac1738425084205341ef8180865f))) (q (q (ReplayFast.packedGroup 6 0x10e400a852102aa16c200ac52f05e200542c482b8802b012c17885b1003613e2005c0d70302050a000c00d0a3e000c234801503860dac00f800b0002003427285130a3203ec28e851b09ea114c1e085d301ea081c0b482bc803f003428f80010016005400f80030396070c006817f08d2146407d845306a2110410382bd0922097409784bc803f00ec00181cb038600340bf8469000a010413d801f097a034c20582630aee03f40678165025a01640608268802b003428f800d0002002c00a803b009e14f4206800302fe0f8c23482e9097a012407e805500be010c28c405f838a08b4131827b0b5e0b5a02ac003010a05d414f404f800611a41b54049802a012401dc00308d216ea00ac00d0a3e002c18c8001001a000c00a804f0076146407d80438a3a146c15e84530ba500ee0018469038a010c051827b06120c1c05881d503720b4c01d404f802a01260058001001a146405485b0802b002c18c8001002a010413d830701621502020c40100060fd41618178802b000c200800b001a05fc234804f038a029425e851908a60d442208207025e1242005c00b0006035c0e181cb0622080409483a680170034005851e801b02cc001400b8092010400181c500020ddc00585130a5e00540bf846901f6147428d800d09ea061416d80c904ea03d41838119048a039c1da802f0a8d014600181fb029101260008003001601440d9843901f6147415e84e90a36135c27a859f0756067c2b080488017000c1bb800102fe0f2402380510016147a023c003080205fc23481c5045a00a401682e704d100a6068822f04c1002e00185130802052c014826907ea0bac17382b101620e9c0058391061500a600181b3080211a401480d106de00d4095859f09ea06b4217825f05ee081c28784e90a36135c2698277009100061f0804707be000c059817f00aa06cc28c851f01f613a422984f5092e0d5c000404b8b6214aa023c05f000605fc1ef837700aa06cc02980b308d2147c07d851d09ae0af428784e9030613d41d183d7024e0fcc02583ef04aa011c07a811b01ce0ed419683b308860fec017834b08520e44184405f8006070c124405d8006034414482d7025601fc29e4055838a06ac00a811e80a7000c234840104e1010e00181c503f6089424381b101fe16442d7817b0275007600182250b2100360df84d6800b000c0fd8053001a16e400e827b000a0544091401d83ba0b5c044802c80030bec24b853b04320d2c0004005800607ec00e808502ee010c1428004801b014c0018431080e05d40068177050a00b2029c2d3058a101c261404f8a3203ec15e854c8083000c11683ac806b000c23582270b8a1644010800d050100be1fd83af004b160c21b400d800607ec114843703ca01f42034003801a000c21c8025034a0d9a012c0250296003400181610b1213d2012c003001a009421c80bb06cd0096001845b018608ec28e84db09e9003600180c3006a00940d0800302da147428c850309d20b340c1802f001a13d201ac00308720d9c28e839f09d10096001823d0006030c012402b829610ba012c00308ba0ea4012852f000610e41b383d50581009600183d50b3e10e4012810b06cd00960018067004716d428e400d88b608fa002c0bf0159000e28f8005001a141c2008023004a068428c850306a210f41c2854d07ce0d7404080030262163c1c582e50832032c126849f08ee0e84015842d0bed00ae1928079085d000e1a8833b0672000c216831f063a01bc0778475012e0854172400386720cec04084f506ba0d4421e83850a9a066c015851b0296154c043842f08ee11d40c4819903e6000c0b783b08057081c1f383b70ace160420c84dd0bce0b2c168855f07b200b428a824f00ba15cc088402580460034015851e8047140c28f800500820094011820b09e90096002804100460034283851909ea013c28d83e708820d541ab825b004a129c01a404f8ace00c2011c40101aa008c162811c804707a40ff81e503ce08e4099802d00460a1416981768087007c16b82d300450106002840107ee0484104800508020fd408b825701aa16040b8833103fe07942ad82d300e100f60f382d3058a12e201bc519015212ca015c5190a060c042744005800a147a00cc3a307fe00aa002c5030032001428e800d0a0e0d741c2843d082211c424e85b30746124c22082070a32146c2748037007a033426b81ab03de143c26682e1018d00f61c2813d098210f4208838d05760b8c1eb80c6806f13a428a82f10b9e013a00cc00d000a006428384f280330064281402b81d60eca00cc02b000a0034283851d092613a400c800d0a0e172422084f5040e00f401b40198a2a0034283849309d2172421e8385040a159427a8411044211c410384c1098a127402081a1003101061eb83d90082137415a810503fe057a00cc2210952104427483a3076e049c0298043060609d41b084dd0bce122c1208019051a0702021c0cd0b1e075c04d8099061d00f611b810d04f5001600684510a0600f4015835706aa0034283851d0a3602a402f821707a2074407b843f0422049c01280df000900f6281804300560d5c1aa83530696019401e4037806e0fac086805d005a0c4c14382ae807b0034283851d074610fc14882070422083c238848909d2127401b84d70212015401e847d09ba) (ReplayFast.packedGroup 5 0xed428783b302260bcc137826d02ae05cc0a3814f09550016000800d02da001428c800f0802000c0fd80d5007a176a002c00d02da147c0008005001a05b428c81b30006092c229803109ba002428e400f89ea00c4229851e801b0014001800d02a6003c11580c30b3e008a007c51f001e1462006c00d0a3e1464006800f80060014000845300621534103801b080215041fb84f5001e154200dc51d03660004001824b09ba002627481cf0306179c1af846e800b000c2348001004e069400f801b03f60894243801d0ad200142d780e10b2e097c0be813b0b6e17ac07280090142176c1fd841d0afa00ac2718453006d00ae26f82790a5100462428011095a020a00dc027034a006a013c00308d2007c01381fb044a121c00e8051038e01842d781af0b2e097c071817d0275009e013801f0006066c118802d0056149429982d504a500b629585210b26094a015c0010006092c22981c9006213f427b82f100e60aaa013c01f000205b400284f50062061428c84530a660d9c2da401f8006030c00d8487003a003c2a0401b8a3e000400f84f9003600c200fc00108a60db200dc4530a310016001846903f608942438051010a02240e3853d01b6176c12f817d01f900060008005002b000c1e4851e8003000428a8005002a007c00d82f1000611a400080270456167c22285a90a7e08d41b94027802a001400f801b05e2063200fc00502da147a00ac0050002009c2928005004e159c00a801b0a5e007c0dd40278462000a00dc0c30a3d00562b3801f000a00040b6830509fe0e841be4005800603ec002400b800607ec0138246800b005400d8439001606cc000800509d613dc02683ee800b00ac1ac82f1000a006c21c80150016167c21783a309de161426c402b800a10e400a801b0016000c1bb817f08d2000414481b30b3e13d418b802b07be040c13f802d055a0172005c00308d2002a015c4390a5e10bc27483ef043202a417e401b802a000c00080fb00350016029851b002a000c029840100020014014802b006b00d42ed82e7022900ae0a9859f005500a600184010512091c27d8203024500160018015000200140a980fb0b3e15ba002c001002a001400dc4f50a2a14642748353054500562b38001000600541bb805b000611a40bf81c500520ddc0008289045a00b417382a903f100562b3851b0076159c21c80a90076006c01d801f00020edc00a401b8002010428a83b70a2614bc00d82ce8083000c0e2817f08d20f8c1748423097a070c2bb8263082a16bc16c857b037100ee0238401000605fc234842506d60b0c2a0401f800607140fd82250aed006e1a98594802b)) (q (ReplayFast.packedGroup 4 0x65c0f88033008a12540ad85888013000c010817d035a11ac200825904be002419383910179003e001800d09ea0614076840108d60092006c003080200d2004c00308d60c9c1ce82e70829001e00084dd000e0024005c00109a9002628e800507b2002c27a8289000611ac00083a30bce06142d14007800e00540024007800213740068003000a11ac00380d7001207ec2cb800f02a60e7c28e400f8006015c1d682e701790026006851d0336167c0028003000e035c0d9800109ea023c28d80ed0b6a054c1888313032e0fbc00b803e800f066c0d980050a3a003c0c184d700120a2c00181fb08d616d4003815300ea04e40b1400f8336167c0008013000a0e8c26b808f037a002428d851505da0f7414b400d800213740028003001a11ac00781fb09d2071c0a4400f8a3a003400084d5000a0e8c1ec800301ae11ac07683b5076613a427a81c7030a0804017400d8002137428e84d7000a003400084d500120a2c1ec8019074603b41da83b309ea0ff40c283f3075612dc2264009800213541ec80190746000c12580ed00120ed428783f304de0042006c51d09ae13a400084d5001a0a2c001848700ea11ac003c3a307b2000c0fd81d1049603b41d983fb07fa10dc0a383370072001a006c1d100021354004c3d900320e8c001824b01da) (ReplayFast.packedGroup 1 0x426e800b000e000c002800d09ea00a420083c908d60004076800f035a00840be825904c6097c1038283001213a414981cd00ae018c0a981850b3a))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok2172507 : (runProg 5 (evenMask 217) (s2172507,get4 s2172507 0) p2172507).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit123444.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H3_R1_H4_R1_H4_R1_H1_R1_H2_R1_H1_R1_H1_R1_H2_R1_H2_R1_H1_R1.H3 := by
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
  have Z31 := (m.upC 0 1 [8, 16] (by decide))
  have Z32 := (m.upC 0 1 [8, 32] (by decide))
  have Z33 := (m.upC 0 1 [16, 32] (by decide))
  have Z34 := (m.lowC 0 1 [1, 2, 4, 8, 16, 32] (by decide))
  have Z161 := (m.upC 3 0 [11, 19, 35] (by decide))
  have Z188 := (m.lowC 3 1 [2, 1, 7, 11, 19] (by decide))
  have Z189 := (m.lowC 3 1 [2, 1, 7, 11, 35] (by decide))
  have Z190 := (m.lowC 3 1 [2, 1, 7, 19, 35] (by decide))
  have Z247 := (m.pinC 5 0 (by decide))
  have Z248 := (m.pinC 5 1 (by decide))
  have Z262 := (m.upC 5 0 [13, 37] (by decide))
  have Z264 := (m.lowC 5 0 [4, 7, 1, 13, 21, 37] (by decide))
  have Z277 := (m.upC 5 1 [13, 21] (by decide))
  have Z278 := (m.upC 5 1 [13, 37] (by decide))
  have Z279 := (m.upC 5 1 [21, 37] (by decide))
  have Z280 := (m.lowC 5 1 [4, 7, 1, 13, 21, 37] (by decide))
  have Z281 := (m.pinC 6 0 (by decide))
  have Z282 := (m.pinC 6 1 (by decide))
  have Z298 := (m.lowC 6 0 [7, 4, 2, 14, 22, 38] (by decide))
  have Z311 := (m.upC 6 1 [14, 22] (by decide))
  have Z312 := (m.upC 6 1 [14, 38] (by decide))
  have Z313 := (m.upC 6 1 [22, 38] (by decide))
  have Z314 := (m.lowC 6 1 [7, 4, 2, 14, 22, 38] (by decide))
  have Z370 := (m.upC 8 0 [9, 10, 0] (by decide))
  have Z373 := (m.upC 8 0 [9, 12, 0] (by decide))
  have Z376 := (m.upC 8 0 [9, 0, 24] (by decide))
  have Z377 := (m.upC 8 0 [9, 0, 40] (by decide))
  have Z379 := (m.upC 8 0 [10, 12, 0] (by decide))
  have Z383 := (m.upC 8 0 [10, 0, 40] (by decide))
  have Z405 := (m.upC 8 1 [10, 12, 0] (by decide))
  have Z417 := (m.lowC 8 1 [9, 10, 12, 24, 40] (by decide))
  have Z421 := (m.sepC 9 (by decide))
  have Z424 := (m.upC 9 0 [8, 11, 25] (by decide))
  have Z433 := (m.upC 9 0 [11, 13, 25] (by decide))
  have Z443 := (m.lowC 9 0 [8, 11, 13, 1, 41] (by decide))
  have Z474 := (m.sepC 10 (by decide))
  have Z477 := (m.upC 10 0 [11, 8, 26] (by decide))
  have Z480 := (m.upC 10 0 [11, 14, 26] (by decide))
  have Z484 := (m.upC 10 0 [11, 26, 42] (by decide))
  have Z495 := (m.lowC 10 0 [11, 8, 14, 2, 26] (by decide))
  have Z496 := (m.lowC 10 0 [11, 8, 14, 2, 42] (by decide))
  have Z500 := (m.lowC 10 0 [8, 14, 2, 26, 42] (by decide))
  have Z503 := (m.upC 10 1 [11, 8, 26] (by decide))
  have Z507 := (m.upC 10 1 [11, 14, 42] (by decide))
  have Z510 := (m.upC 10 1 [11, 26, 42] (by decide))
  have Z516 := (m.upC 10 1 [8, 26, 42] (by decide))
  have Z519 := (m.upC 10 1 [14, 26, 42] (by decide))
  have Z521 := (m.lowC 10 1 [11, 8, 14, 2, 26] (by decide))
  have Z522 := (m.lowC 10 1 [11, 8, 14, 2, 42] (by decide))
  have Z527 := (m.sepC 11 (by decide))
  have Z529 := (m.upC 11 0 [10, 9, 3] (by decide))
  have Z550 := (m.lowC 11 0 [10, 9, 15, 27, 43] (by decide))
  have Z552 := (m.lowC 11 0 [10, 15, 3, 27, 43] (by decide))
  have Z559 := (m.upC 11 1 [10, 15, 27] (by decide))
  have Z560 := (m.upC 11 1 [10, 15, 43] (by decide))
  have Z569 := (m.upC 11 1 [9, 27, 43] (by decide))
  have Z572 := (m.upC 11 1 [15, 27, 43] (by decide))
  have Z575 := (m.lowC 11 1 [10, 9, 15, 3, 43] (by decide))
  have Z580 := (m.sepC 12 (by decide))
  have Z587 := (m.upC 12 0 [13, 8, 44] (by decide))
  have Z601 := (m.lowC 12 0 [13, 14, 8, 4, 28] (by decide))
  have Z602 := (m.lowC 12 0 [13, 14, 8, 4, 44] (by decide))
  have Z609 := (m.upC 12 1 [13, 14, 28] (by decide))
  have Z610 := (m.upC 12 1 [13, 14, 44] (by decide))
  have Z612 := (m.upC 12 1 [13, 8, 28] (by decide))
  have Z613 := (m.upC 12 1 [13, 8, 44] (by decide))
  have Z616 := (m.upC 12 1 [13, 28, 44] (by decide))
  have Z618 := (m.upC 12 1 [14, 8, 28] (by decide))
  have Z622 := (m.upC 12 1 [14, 28, 44] (by decide))
  have Z625 := (m.upC 12 1 [8, 28, 44] (by decide))
  have Z627 := (m.lowC 12 1 [13, 14, 8, 4, 28] (by decide))
  have Z628 := (m.lowC 12 1 [13, 14, 8, 4, 44] (by decide))
  have Z635 := (m.upC 13 0 [12, 15, 5] (by decide))
  have Z638 := (m.upC 13 0 [12, 9, 5] (by decide))
  have Z642 := (m.upC 13 0 [12, 5, 45] (by decide))
  have Z650 := (m.upC 13 0 [9, 5, 29] (by decide))
  have Z651 := (m.upC 13 0 [9, 5, 45] (by decide))
  have Z653 := (m.upC 13 0 [5, 29, 45] (by decide))
  have Z661 := (m.upC 13 1 [12, 15, 5] (by decide))
  have Z667 := (m.upC 13 1 [12, 5, 29] (by decide))
  have Z668 := (m.upC 13 1 [12, 5, 45] (by decide))
  have Z673 := (m.upC 13 1 [15, 5, 29] (by decide))
  have Z674 := (m.upC 13 1 [15, 5, 45] (by decide))
  have Z679 := (m.upC 13 1 [5, 29, 45] (by decide))
  have Z688 := (m.upC 14 0 [15, 12, 6] (by decide))
  have Z691 := (m.upC 14 0 [15, 10, 6] (by decide))
  have Z694 := (m.upC 14 0 [15, 6, 30] (by decide))
  have Z700 := (m.upC 14 0 [12, 6, 30] (by decide))
  have Z703 := (m.upC 14 0 [10, 6, 30] (by decide))
  have Z704 := (m.upC 14 0 [10, 6, 46] (by decide))
  have Z714 := (m.upC 14 1 [15, 12, 6] (by decide))
  have Z717 := (m.upC 14 1 [15, 10, 6] (by decide))
  have Z720 := (m.upC 14 1 [15, 6, 30] (by decide))
  have Z723 := (m.upC 14 1 [12, 10, 6] (by decide))
  have Z726 := (m.upC 14 1 [12, 6, 30] (by decide))
  have Z727 := (m.upC 14 1 [12, 6, 46] (by decide))
  have Z729 := (m.upC 14 1 [10, 6, 30] (by decide))
  have Z732 := (m.upC 14 1 [6, 30, 46] (by decide))
  have Z739 := (m.sepC 15 (by decide))
  have Z749 := (m.upC 15 0 [14, 31, 47] (by decide))
  have Z751 := (m.upC 15 0 [13, 11, 31] (by decide))
  have Z755 := (m.upC 15 0 [13, 31, 47] (by decide))
  have Z758 := (m.upC 15 0 [11, 31, 47] (by decide))
  have Z771 := (m.upC 15 1 [14, 11, 31] (by decide))
  have Z775 := (m.upC 15 1 [14, 31, 47] (by decide))
  have Z777 := (m.upC 15 1 [13, 11, 31] (by decide))
  have Z781 := (m.upC 15 1 [13, 31, 47] (by decide))
  have Z784 := (m.upC 15 1 [11, 31, 47] (by decide))
  have Z786 := (m.lowC 15 1 [14, 13, 11, 7, 31] (by decide))
  have Z787 := (m.lowC 15 1 [14, 13, 11, 7, 47] (by decide))
  have Z798 := (m.upC 16 0 [17, 20, 0] (by decide))
  have Z804 := (m.upC 16 0 [18, 20, 0] (by decide))
  have Z824 := (m.upC 16 1 [17, 20, 0] (by decide))
  have Z830 := (m.upC 16 1 [18, 20, 0] (by decide))
  have Z840 := (m.lowC 16 1 [17, 18, 20, 24, 48] (by decide))
  have Z845 := (m.sepC 17 (by decide))
  have Z854 := (m.upC 17 0 [16, 25, 49] (by decide))
  have Z858 := (m.upC 17 0 [19, 21, 49] (by decide))
  have Z860 := (m.upC 17 0 [19, 25, 49] (by decide))
  have Z863 := (m.upC 17 0 [21, 25, 49] (by decide))
  have Z896 := (m.lowC 17 1 [16, 21, 25, 1, 49] (by decide))
  have Z897 := (m.lowC 17 1 [19, 21, 25, 1, 49] (by decide))
  have Z898 := (m.sepC 18 (by decide))
  have Z907 := (m.upC 18 0 [19, 26, 50] (by decide))
  have Z913 := (m.upC 18 0 [16, 26, 50] (by decide))
  have Z916 := (m.upC 18 0 [22, 26, 50] (by decide))
  have Z919 := (m.lowC 18 0 [19, 16, 22, 26, 2] (by decide))
  have Z926 := (m.upC 18 1 [19, 16, 26] (by decide))
  have Z929 := (m.upC 18 1 [19, 22, 26] (by decide))
  have Z931 := (m.upC 18 1 [19, 22, 50] (by decide))
  have Z933 := (m.upC 18 1 [19, 26, 50] (by decide))
  have Z935 := (m.upC 18 1 [16, 22, 26] (by decide))
  have Z937 := (m.upC 18 1 [16, 22, 50] (by decide))
  have Z939 := (m.upC 18 1 [16, 26, 50] (by decide))
  have Z942 := (m.upC 18 1 [22, 26, 50] (by decide))
  have Z951 := (m.sepC 19 (by decide))
  have Z973 := (m.lowC 19 0 [18, 17, 23, 27, 51] (by decide))
  have Z975 := (m.lowC 19 0 [18, 17, 27, 3, 51] (by decide))
  have Z977 := (m.lowC 19 0 [17, 23, 27, 3, 51] (by decide))
  have Z992 := (m.upC 19 1 [17, 27, 51] (by decide))
  have Z998 := (m.lowC 19 1 [18, 17, 23, 27, 3] (by decide))
  have Z999 := (m.lowC 19 1 [18, 17, 23, 27, 51] (by decide))
  have Z1000 := (m.lowC 19 1 [18, 17, 23, 3, 51] (by decide))
  have Z1002 := (m.lowC 19 1 [18, 23, 27, 3, 51] (by decide))
  have Z1004 := (m.sepC 20 (by decide))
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
  have Z1053 := (m.lowC 20 1 [21, 22, 16, 4, 52] (by decide))
  have Z1063 := (m.upC 21 0 [20, 17, 5] (by decide))
  have Z1065 := (m.upC 21 0 [20, 29, 5] (by decide))
  have Z1069 := (m.upC 21 0 [23, 17, 5] (by decide))
  have Z1073 := (m.upC 21 0 [23, 5, 53] (by decide))
  have Z1074 := (m.upC 21 0 [17, 29, 5] (by decide))
  have Z1077 := (m.upC 21 0 [29, 5, 53] (by decide))
  have Z1086 := (m.upC 21 1 [20, 23, 5] (by decide))
  have Z1089 := (m.upC 21 1 [20, 17, 5] (by decide))
  have Z1097 := (m.upC 21 1 [23, 29, 5] (by decide))
  have Z1100 := (m.upC 21 1 [17, 29, 5] (by decide))
  have Z1102 := (m.upC 21 1 [17, 5, 53] (by decide))
  have Z1105 := (m.lowC 21 1 [20, 23, 17, 29, 53] (by decide))
  have Z1113 := (m.upC 22 0 [23, 20, 6] (by decide))
  have Z1116 := (m.upC 22 0 [23, 18, 6] (by decide))
  have Z1118 := (m.upC 22 0 [23, 30, 6] (by decide))
  have Z1122 := (m.upC 22 0 [20, 18, 6] (by decide))
  have Z1129 := (m.upC 22 0 [18, 6, 54] (by decide))
  have Z1130 := (m.upC 22 0 [30, 6, 54] (by decide))
  have Z1139 := (m.upC 22 1 [23, 20, 6] (by decide))
  have Z1142 := (m.upC 22 1 [23, 18, 6] (by decide))
  have Z1144 := (m.upC 22 1 [23, 30, 6] (by decide))
  have Z1150 := (m.upC 22 1 [20, 30, 6] (by decide))
  have Z1153 := (m.upC 22 1 [18, 30, 6] (by decide))
  have Z1163 := (m.sepC 23 (by decide))
  have Z1168 := (m.upC 23 0 [22, 19, 31] (by decide))
  have Z1174 := (m.upC 23 0 [21, 19, 31] (by decide))
  have Z1186 := (m.lowC 23 0 [22, 21, 19, 7, 55] (by decide))
  have Z1187 := (m.lowC 23 0 [22, 21, 31, 7, 55] (by decide))
  have Z1194 := (m.upC 23 1 [22, 19, 31] (by decide))
  have Z1196 := (m.upC 23 1 [22, 19, 55] (by decide))
  have Z1198 := (m.upC 23 1 [22, 31, 55] (by decide))
  have Z1200 := (m.upC 23 1 [21, 19, 31] (by decide))
  have Z1204 := (m.upC 23 1 [21, 31, 55] (by decide))
  have Z1207 := (m.upC 23 1 [19, 31, 55] (by decide))
  have Z1210 := (m.lowC 23 1 [22, 21, 19, 31, 7] (by decide))
  have Z1220 := (m.upC 24 0 [25, 26, 56] (by decide))
  have Z1223 := (m.upC 24 0 [25, 28, 56] (by decide))
  have Z1225 := (m.upC 24 0 [25, 16, 56] (by decide))
  have Z1226 := (m.upC 24 0 [25, 8, 56] (by decide))
  have Z1229 := (m.upC 24 0 [26, 28, 56] (by decide))
  have Z1231 := (m.upC 24 0 [26, 16, 56] (by decide))
  have Z1234 := (m.upC 24 0 [28, 16, 56] (by decide))
  have Z1235 := (m.upC 24 0 [28, 8, 56] (by decide))
  have Z1291 := (m.lowC 25 0 [24, 27, 29, 17, 57] (by decide))
  have Z1292 := (m.lowC 25 0 [24, 27, 29, 9, 57] (by decide))
  have Z1293 := (m.lowC 25 0 [24, 27, 17, 9, 57] (by decide))
  have Z1295 := (m.lowC 25 0 [27, 29, 17, 9, 57] (by decide))
  have Z1322 := (m.sepC 26 (by decide))
  have Z1336 := (m.upC 26 0 [24, 18, 10] (by decide))
  have Z1344 := (m.lowC 26 0 [27, 24, 30, 18, 58] (by decide))
  have Z1345 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1356 := (m.upC 26 1 [27, 18, 10] (by decide))
  have Z1365 := (m.upC 26 1 [30, 18, 10] (by decide))
  have Z1370 := (m.lowC 26 1 [27, 24, 30, 18, 58] (by decide))
  have Z1371 := (m.lowC 26 1 [27, 24, 30, 10, 58] (by decide))
  have Z1372 := (m.lowC 26 1 [27, 24, 18, 10, 58] (by decide))
  have Z1373 := (m.lowC 26 1 [27, 30, 18, 10, 58] (by decide))
  have Z1374 := (m.lowC 26 1 [24, 30, 18, 10, 58] (by decide))
  have Z1376 := (m.upC 27 0 [26, 25, 31] (by decide))
  have Z1379 := (m.upC 27 0 [26, 25, 59] (by decide))
  have Z1382 := (m.upC 27 0 [26, 31, 59] (by decide))
  have Z1386 := (m.upC 27 0 [25, 31, 19] (by decide))
  have Z1387 := (m.upC 27 0 [25, 31, 11] (by decide))
  have Z1388 := (m.upC 27 0 [25, 31, 59] (by decide))
  have Z1390 := (m.upC 27 0 [25, 19, 59] (by decide))
  have Z1391 := (m.upC 27 0 [25, 11, 59] (by decide))
  have Z1392 := (m.upC 27 0 [31, 19, 11] (by decide))
  have Z1395 := (m.upC 27 0 [19, 11, 59] (by decide))
  have Z1406 := (m.upC 27 1 [26, 31, 19] (by decide))
  have Z1407 := (m.upC 27 1 [26, 31, 11] (by decide))
  have Z1409 := (m.upC 27 1 [26, 19, 11] (by decide))
  have Z1418 := (m.upC 27 1 [31, 19, 11] (by decide))
  have Z1425 := (m.lowC 27 1 [26, 25, 19, 11, 59] (by decide))
  have Z1427 := (m.lowC 27 1 [25, 31, 19, 11, 59] (by decide))
  have Z1428 := (m.sepC 28 (by decide))
  have Z1430 := (m.upC 28 0 [29, 30, 20] (by decide))
  have Z1431 := (m.upC 28 0 [29, 30, 12] (by decide))
  have Z1439 := (m.upC 28 0 [30, 24, 20] (by decide))
  have Z1450 := (m.lowC 28 0 [29, 30, 24, 20, 60] (by decide))
  have Z1451 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
  have Z1454 := (m.lowC 28 0 [30, 24, 20, 12, 60] (by decide))
  have Z1457 := (m.upC 28 1 [29, 30, 12] (by decide))
  have Z1468 := (m.upC 28 1 [30, 20, 12] (by decide))
  have Z1476 := (m.lowC 28 1 [29, 30, 24, 20, 60] (by decide))
  have Z1477 := (m.lowC 28 1 [29, 30, 24, 12, 60] (by decide))
  have Z1479 := (m.lowC 28 1 [29, 24, 20, 12, 60] (by decide))
  have Z1480 := (m.lowC 28 1 [30, 24, 20, 12, 60] (by decide))
  have Z1481 := (m.sepC 29 (by decide))
  have Z1482 := (m.upC 29 0 [28, 31, 25] (by decide))
  have Z1486 := (m.upC 29 0 [28, 25, 21] (by decide))
  have Z1487 := (m.upC 29 0 [28, 25, 13] (by decide))
  have Z1492 := (m.upC 29 0 [31, 25, 21] (by decide))
  have Z1493 := (m.upC 29 0 [31, 25, 13] (by decide))
  have Z1505 := (m.lowC 29 0 [28, 31, 21, 13, 61] (by decide))
  have Z1510 := (m.upC 29 1 [28, 31, 13] (by decide))
  have Z1511 := (m.upC 29 1 [28, 31, 61] (by decide))
  have Z1516 := (m.upC 29 1 [28, 21, 61] (by decide))
  have Z1517 := (m.upC 29 1 [28, 13, 61] (by decide))
  have Z1522 := (m.upC 29 1 [31, 21, 61] (by decide))
  have Z1523 := (m.upC 29 1 [31, 13, 61] (by decide))
  have Z1528 := (m.lowC 29 1 [28, 31, 25, 21, 13] (by decide))
  have Z1534 := (m.sepC 30 (by decide))
  have Z1535 := (m.upC 30 0 [31, 28, 26] (by decide))
  have Z1538 := (m.upC 30 0 [31, 28, 62] (by decide))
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
  have Z1590 := (m.upC 31 0 [30, 29, 15] (by decide))
  have Z1595 := (m.upC 31 0 [30, 23, 15] (by decide))
  have Z1609 := (m.lowC 31 0 [30, 29, 27, 23, 63] (by decide))
  have Z1610 := (m.lowC 31 0 [30, 29, 27, 15, 63] (by decide))
  have Z1613 := (m.lowC 31 0 [29, 27, 23, 15, 63] (by decide))
  have Z1616 := (m.upC 31 1 [30, 29, 15] (by decide))
  have Z1619 := (m.upC 31 1 [30, 27, 15] (by decide))
  have Z1634 := (m.lowC 31 1 [30, 29, 27, 23, 15] (by decide))
  have Z1635 := (m.lowC 31 1 [30, 29, 27, 23, 63] (by decide))
  have Z1637 := (m.lowC 31 1 [30, 29, 23, 15, 63] (by decide))
  have Z1638 := (m.lowC 31 1 [30, 27, 23, 15, 63] (by decide))
  have Z1639 := (m.lowC 31 1 [29, 27, 23, 15, 63] (by decide))
  have Z1644 := (m.upC 32 0 [33, 34, 0] (by decide))
  have Z1653 := (m.upC 32 0 [34, 36, 0] (by decide))
  have Z1670 := (m.upC 32 1 [33, 34, 0] (by decide))
  have Z1679 := (m.upC 32 1 [34, 36, 0] (by decide))
  have Z1696 := (m.upC 33 0 [32, 35, 49] (by decide))
  have Z1705 := (m.upC 33 0 [35, 37, 49] (by decide))
  have Z1715 := (m.lowC 33 0 [32, 35, 37, 41, 1] (by decide))
  have Z1743 := (m.lowC 33 1 [32, 35, 41, 49, 1] (by decide))
  have Z1746 := (m.sepC 34 (by decide))
  have Z1752 := (m.upC 34 0 [35, 38, 50] (by decide))
  have Z1754 := (m.upC 34 0 [35, 42, 50] (by decide))
  have Z1769 := (m.lowC 34 0 [35, 32, 38, 50, 2] (by decide))
  have Z1772 := (m.lowC 34 0 [32, 38, 42, 50, 2] (by decide))
  have Z1777 := (m.upC 34 1 [35, 38, 42] (by decide))
  have Z1780 := (m.upC 34 1 [35, 42, 50] (by decide))
  have Z1783 := (m.upC 34 1 [32, 38, 42] (by decide))
  have Z1786 := (m.upC 34 1 [32, 42, 50] (by decide))
  have Z1789 := (m.upC 34 1 [38, 42, 50] (by decide))
  have Z1795 := (m.lowC 34 1 [35, 32, 38, 50, 2] (by decide))
  have Z1799 := (m.sepC 35 (by decide))
  have Z1800 := (m.upC 35 0 [34, 33, 39] (by decide))
  have Z1823 := (m.lowC 35 0 [34, 33, 43, 51, 3] (by decide))
  have Z1824 := (m.lowC 35 0 [34, 39, 43, 51, 3] (by decide))
  have Z1828 := (m.upC 35 1 [34, 33, 51] (by decide))
  have Z1830 := (m.upC 35 1 [34, 39, 43] (by decide))
  have Z1850 := (m.lowC 35 1 [34, 39, 43, 51, 3] (by decide))
  have Z1852 := (m.sepC 36 (by decide))
  have Z1866 := (m.upC 36 0 [38, 44, 52] (by decide))
  have Z1869 := (m.upC 36 0 [32, 44, 52] (by decide))
  have Z1874 := (m.lowC 36 0 [37, 38, 32, 44, 4] (by decide))
  have Z1875 := (m.lowC 36 0 [37, 38, 32, 52, 4] (by decide))
  have Z1881 := (m.upC 36 1 [37, 38, 52] (by decide))
  have Z1883 := (m.upC 36 1 [37, 32, 44] (by decide))
  have Z1884 := (m.upC 36 1 [37, 32, 52] (by decide))
  have Z1886 := (m.upC 36 1 [37, 44, 52] (by decide))
  have Z1890 := (m.upC 36 1 [38, 32, 52] (by decide))
  have Z1892 := (m.upC 36 1 [38, 44, 52] (by decide))
  have Z1895 := (m.upC 36 1 [32, 44, 52] (by decide))
  have Z1900 := (m.lowC 36 1 [37, 38, 32, 44, 4] (by decide))
  have Z1901 := (m.lowC 36 1 [37, 38, 32, 52, 4] (by decide))
  have Z1905 := (m.sepC 37 (by decide))
  have Z1915 := (m.upC 37 0 [36, 53, 5] (by decide))
  have Z1918 := (m.upC 37 0 [39, 33, 5] (by decide))
  have Z1920 := (m.upC 37 0 [39, 45, 5] (by decide))
  have Z1923 := (m.upC 37 0 [33, 45, 5] (by decide))
  have Z1924 := (m.upC 37 0 [33, 53, 5] (by decide))
  have Z1925 := (m.upC 37 0 [45, 53, 5] (by decide))
  have Z1935 := (m.upC 37 1 [36, 39, 5] (by decide))
  have Z1941 := (m.upC 37 1 [36, 53, 5] (by decide))
  have Z1946 := (m.upC 37 1 [39, 45, 5] (by decide))
  have Z1952 := (m.lowC 37 1 [36, 39, 33, 45, 53] (by decide))
  have Z1958 := (m.sepC 38 (by decide))
  have Z1967 := (m.upC 38 0 [39, 46, 6] (by decide))
  have Z1968 := (m.upC 38 0 [39, 54, 6] (by decide))
  have Z1977 := (m.upC 38 0 [34, 54, 6] (by decide))
  have Z1978 := (m.upC 38 0 [46, 54, 6] (by decide))
  have Z1988 := (m.upC 38 1 [39, 36, 6] (by decide))
  have Z1991 := (m.upC 38 1 [39, 34, 6] (by decide))
  have Z1993 := (m.upC 38 1 [39, 46, 6] (by decide))
  have Z1997 := (m.upC 38 1 [36, 34, 6] (by decide))
  have Z1999 := (m.upC 38 1 [36, 46, 6] (by decide))
  have Z2013 := (m.upC 39 0 [38, 37, 47] (by decide))
  have Z2022 := (m.upC 39 0 [37, 35, 47] (by decide))
  have Z2034 := (m.lowC 39 0 [38, 37, 35, 55, 7] (by decide))
  have Z2035 := (m.lowC 39 0 [38, 37, 47, 55, 7] (by decide))
  have Z2045 := (m.upC 39 1 [38, 47, 55] (by decide))
  have Z2049 := (m.upC 39 1 [37, 35, 55] (by decide))
  have Z2051 := (m.upC 39 1 [37, 47, 55] (by decide))
  have Z2054 := (m.upC 39 1 [35, 47, 55] (by decide))
  have Z2059 := (m.lowC 39 1 [38, 37, 35, 47, 7] (by decide))
  have Z2076 := (m.upC 40 0 [42, 44, 56] (by decide))
  have Z2078 := (m.upC 40 0 [42, 32, 56] (by decide))
  have Z2080 := (m.upC 40 0 [42, 56, 8] (by decide))
  have Z2081 := (m.upC 40 0 [44, 32, 56] (by decide))
  have Z2083 := (m.upC 40 0 [44, 56, 8] (by decide))
  have Z2170 := (m.sepC 42 (by decide))
  have Z2183 := (m.upC 42 0 [40, 46, 10] (by decide))
  have Z2191 := (m.lowC 42 0 [43, 40, 46, 34, 58] (by decide))
  have Z2193 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
  have Z2195 := (m.lowC 42 0 [43, 46, 34, 58, 10] (by decide))
  have Z2214 := (m.upC 42 1 [46, 34, 10] (by decide))
  have Z2217 := (m.lowC 42 1 [43, 40, 46, 34, 58] (by decide))
  have Z2219 := (m.lowC 42 1 [43, 40, 46, 58, 10] (by decide))
  have Z2220 := (m.lowC 42 1 [43, 40, 34, 58, 10] (by decide))
  have Z2222 := (m.lowC 42 1 [40, 46, 34, 58, 10] (by decide))
  have Z2254 := (m.upC 43 1 [42, 47, 35] (by decide))
  have Z2256 := (m.upC 43 1 [42, 47, 11] (by decide))
  have Z2258 := (m.upC 43 1 [42, 35, 11] (by decide))
  have Z2267 := (m.upC 43 1 [47, 35, 11] (by decide))
  have Z2273 := (m.lowC 43 1 [42, 41, 35, 59, 11] (by decide))
  have Z2275 := (m.lowC 43 1 [41, 47, 35, 59, 11] (by decide))
  have Z2276 := (m.sepC 44 (by decide))
  have Z2281 := (m.upC 44 0 [45, 40, 36] (by decide))
  have Z2283 := (m.upC 44 0 [45, 40, 12] (by decide))
  have Z2289 := (m.upC 44 0 [46, 40, 12] (by decide))
  have Z2297 := (m.lowC 44 0 [45, 46, 40, 36, 60] (by decide))
  have Z2299 := (m.lowC 44 0 [45, 46, 40, 60, 12] (by decide))
  have Z2300 := (m.lowC 44 0 [45, 46, 36, 60, 12] (by decide))
  have Z2301 := (m.lowC 44 0 [45, 40, 36, 60, 12] (by decide))
  have Z2302 := (m.lowC 44 0 [46, 40, 36, 60, 12] (by decide))
  have Z2311 := (m.upC 44 1 [45, 36, 12] (by decide))
  have Z2323 := (m.lowC 44 1 [45, 46, 40, 36, 60] (by decide))
  have Z2325 := (m.lowC 44 1 [45, 46, 40, 60, 12] (by decide))
  have Z2327 := (m.lowC 44 1 [45, 40, 36, 60, 12] (by decide))
  have Z2328 := (m.lowC 44 1 [46, 40, 36, 60, 12] (by decide))
  have Z2329 := (m.sepC 45 (by decide))
  have Z2331 := (m.upC 45 0 [44, 47, 37] (by decide))
  have Z2333 := (m.upC 45 0 [44, 47, 13] (by decide))
  have Z2353 := (m.lowC 45 0 [44, 47, 37, 61, 13] (by decide))
  have Z2354 := (m.lowC 45 0 [44, 41, 37, 61, 13] (by decide))
  have Z2358 := (m.upC 45 1 [44, 47, 61] (by decide))
  have Z2363 := (m.upC 45 1 [44, 37, 61] (by decide))
  have Z2365 := (m.upC 45 1 [44, 61, 13] (by decide))
  have Z2369 := (m.upC 45 1 [47, 37, 61] (by decide))
  have Z2371 := (m.upC 45 1 [47, 61, 13] (by decide))
  have Z2382 := (m.sepC 46 (by decide))
  have Z2383 := (m.upC 46 0 [47, 44, 42] (by decide))
  have Z2384 := (m.upC 46 0 [47, 44, 38] (by decide))
  have Z2385 := (m.upC 46 0 [47, 44, 62] (by decide))
  have Z2388 := (m.upC 46 0 [47, 42, 62] (by decide))
  have Z2390 := (m.upC 46 0 [47, 38, 62] (by decide))
  have Z2392 := (m.upC 46 0 [47, 62, 14] (by decide))
  have Z2394 := (m.upC 46 0 [44, 42, 62] (by decide))
  have Z2396 := (m.upC 46 0 [44, 38, 62] (by decide))
  have Z2398 := (m.upC 46 0 [44, 62, 14] (by decide))
  have Z2399 := (m.upC 46 0 [42, 38, 62] (by decide))
  have Z2401 := (m.upC 46 0 [42, 62, 14] (by decide))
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
  have Z2433 := (m.lowC 46 1 [47, 42, 38, 62, 14] (by decide))
  have Z2435 := (m.sepC 47 (by decide))
  have Z2456 := (m.lowC 47 0 [46, 45, 43, 39, 63] (by decide))
  have Z2458 := (m.lowC 47 0 [46, 45, 43, 63, 15] (by decide))
  have Z2460 := (m.lowC 47 0 [46, 43, 39, 63, 15] (by decide))
  have Z2463 := (m.upC 47 1 [46, 45, 39] (by decide))
  have Z2472 := (m.upC 47 1 [45, 43, 39] (by decide))
  have Z2473 := (m.upC 47 1 [45, 43, 63] (by decide))
  have Z2474 := (m.upC 47 1 [45, 43, 15] (by decide))
  have Z2476 := (m.upC 47 1 [45, 39, 15] (by decide))
  have Z2482 := (m.lowC 47 1 [46, 45, 43, 39, 63] (by decide))
  have Z2485 := (m.lowC 47 1 [46, 45, 39, 63, 15] (by decide))
  have Z2486 := (m.lowC 47 1 [46, 43, 39, 63, 15] (by decide))
  have Z2487 := (m.lowC 47 1 [45, 43, 39, 63, 15] (by decide))
  have Z2490 := (m.upC 48 0 [49, 50, 56] (by decide))
  have Z2493 := (m.upC 48 0 [49, 52, 56] (by decide))
  have Z2496 := (m.upC 48 0 [49, 56, 32] (by decide))
  have Z2497 := (m.upC 48 0 [49, 56, 16] (by decide))
  have Z2499 := (m.upC 48 0 [50, 52, 56] (by decide))
  have Z2505 := (m.upC 48 0 [52, 56, 32] (by decide))
  have Z2506 := (m.upC 48 0 [52, 56, 16] (by decide))
  have Z2560 := (m.upC 49 0 [53, 33, 17] (by decide))
  have Z2562 := (m.lowC 49 0 [48, 51, 53, 57, 33] (by decide))
  have Z2563 := (m.lowC 49 0 [48, 51, 53, 57, 17] (by decide))
  have Z2565 := (m.lowC 49 0 [48, 51, 57, 33, 17] (by decide))
  have Z2594 := (m.sepC 50 (by decide))
  have Z2601 := (m.upC 50 0 [51, 54, 18] (by decide))
  have Z2607 := (m.upC 50 0 [48, 54, 18] (by decide))
  have Z2613 := (m.upC 50 0 [54, 34, 18] (by decide))
  have Z2615 := (m.lowC 50 0 [51, 48, 54, 58, 34] (by decide))
  have Z2616 := (m.lowC 50 0 [51, 48, 54, 58, 18] (by decide))
  have Z2618 := (m.lowC 50 0 [51, 48, 58, 34, 18] (by decide))
  have Z2620 := (m.lowC 50 0 [48, 54, 58, 34, 18] (by decide))
  have Z2630 := (m.upC 50 1 [51, 34, 18] (by decide))
  have Z2641 := (m.lowC 50 1 [51, 48, 54, 58, 34] (by decide))
  have Z2642 := (m.lowC 50 1 [51, 48, 54, 58, 18] (by decide))
  have Z2644 := (m.lowC 50 1 [51, 48, 58, 34, 18] (by decide))
  have Z2646 := (m.lowC 50 1 [48, 54, 58, 34, 18] (by decide))
  have Z2649 := (m.upC 51 0 [50, 49, 59] (by decide))
  have Z2651 := (m.upC 51 0 [50, 49, 19] (by decide))
  have Z2656 := (m.upC 51 0 [50, 59, 19] (by decide))
  have Z2661 := (m.upC 51 0 [49, 59, 35] (by decide))
  have Z2662 := (m.upC 51 0 [49, 59, 19] (by decide))
  have Z2667 := (m.upC 51 0 [59, 35, 19] (by decide))
  have Z2679 := (m.upC 51 1 [50, 55, 35] (by decide))
  have Z2680 := (m.upC 51 1 [50, 55, 19] (by decide))
  have Z2683 := (m.upC 51 1 [50, 35, 19] (by decide))
  have Z2692 := (m.upC 51 1 [55, 35, 19] (by decide))
  have Z2697 := (m.lowC 51 1 [50, 49, 59, 35, 19] (by decide))
  have Z2700 := (m.sepC 52 (by decide))
  have Z2703 := (m.upC 52 0 [53, 54, 36] (by decide))
  have Z2713 := (m.upC 52 0 [54, 48, 20] (by decide))
  have Z2721 := (m.lowC 52 0 [53, 54, 48, 60, 36] (by decide))
  have Z2722 := (m.lowC 52 0 [53, 54, 48, 60, 20] (by decide))
  have Z2726 := (m.lowC 52 0 [54, 48, 60, 36, 20] (by decide))
  have Z2736 := (m.upC 52 1 [53, 36, 20] (by decide))
  have Z2747 := (m.lowC 52 1 [53, 54, 48, 60, 36] (by decide))
  have Z2748 := (m.lowC 52 1 [53, 54, 48, 60, 20] (by decide))
  have Z2752 := (m.lowC 52 1 [54, 48, 60, 36, 20] (by decide))
  have Z2753 := (m.sepC 53 (by decide))
  have Z2759 := (m.upC 53 0 [52, 49, 37] (by decide))
  have Z2760 := (m.upC 53 0 [52, 49, 21] (by decide))
  have Z2781 := (m.upC 53 1 [52, 55, 61] (by decide))
  have Z2782 := (m.upC 53 1 [52, 55, 37] (by decide))
  have Z2783 := (m.upC 53 1 [52, 55, 21] (by decide))
  have Z2787 := (m.upC 53 1 [52, 61, 37] (by decide))
  have Z2788 := (m.upC 53 1 [52, 61, 21] (by decide))
  have Z2793 := (m.upC 53 1 [55, 61, 37] (by decide))
  have Z2794 := (m.upC 53 1 [55, 61, 21] (by decide))
  have Z2817 := (m.upC 54 0 [52, 50, 62] (by decide))
  have Z2820 := (m.upC 54 0 [52, 62, 38] (by decide))
  have Z2821 := (m.upC 54 0 [52, 62, 22] (by decide))
  have Z2823 := (m.upC 54 0 [50, 62, 38] (by decide))
  have Z2824 := (m.upC 54 0 [50, 62, 22] (by decide))
  have Z2829 := (m.lowC 54 0 [55, 52, 50, 38, 22] (by decide))
  have Z2859 := (m.sepC 55 (by decide))
  have Z2897 := (m.upC 55 1 [53, 51, 39] (by decide))
  have Z2898 := (m.upC 55 1 [53, 51, 23] (by decide))
  have Z2901 := (m.upC 55 1 [53, 39, 23] (by decide))
  have Z2906 := (m.lowC 55 1 [54, 53, 51, 63, 39] (by decide))
  have Z2907 := (m.lowC 55 1 [54, 53, 51, 63, 23] (by decide))
  have Z2909 := (m.lowC 55 1 [54, 53, 63, 39, 23] (by decide))
  have Z2910 := (m.lowC 55 1 [54, 51, 63, 39, 23] (by decide))
  have Z2911 := (m.lowC 55 1 [53, 51, 63, 39, 23] (by decide))
  have Z2912 := (m.pinC 56 0 (by decide))
  have Z2913 := (m.pinC 56 1 (by decide))
  have Z2927 := (m.upC 56 0 [48, 24] (by decide))
  have Z2928 := (m.upC 56 0 [40, 24] (by decide))
  have Z2929 := (m.lowC 56 0 [57, 58, 60, 48, 40, 24] (by decide))
  have Z2930 := (m.upC 56 1 [57, 58] (by decide))
  have Z2931 := (m.upC 56 1 [57, 60] (by decide))
  have Z2932 := (m.upC 56 1 [57, 48] (by decide))
  have Z2933 := (m.upC 56 1 [57, 40] (by decide))
  have Z2934 := (m.upC 56 1 [57, 24] (by decide))
  have Z2973 := (m.upC 57 1 [56, 59, 61] (by decide))
  have Z2977 := (m.upC 57 1 [56, 61, 49] (by decide))
  have Z2978 := (m.upC 57 1 [56, 61, 41] (by decide))
  have Z2979 := (m.upC 57 1 [56, 61, 25] (by decide))
  have Z3158 := (m.sepC 61 (by decide))
  have Z3195 := (m.upC 61 1 [63, 57, 53] (by decide))
  have Z3201 := (m.upC 61 1 [57, 53, 45] (by decide))
  have Z3202 := (m.upC 61 1 [57, 53, 29] (by decide))
  have Z3208 := (m.lowC 61 1 [60, 63, 53, 45, 29] (by decide))
  have Z3211 := (m.sepC 62 (by decide))
  have Z3231 := (m.upC 62 0 [54, 46, 30] (by decide))
  have Z3232 := (m.lowC 62 0 [63, 60, 58, 54, 46] (by decide))
  have Z3233 := (m.lowC 62 0 [63, 60, 58, 54, 30] (by decide))
  have Z3234 := (m.lowC 62 0 [63, 60, 58, 46, 30] (by decide))
  have Z3237 := (m.lowC 62 0 [60, 58, 54, 46, 30] (by decide))
  have Z3247 := (m.upC 62 1 [63, 46, 30] (by decide))
  have Z3258 := (m.lowC 62 1 [63, 60, 58, 54, 46] (by decide))
  have Z3259 := (m.lowC 62 1 [63, 60, 58, 54, 30] (by decide))
  have Z3260 := (m.lowC 62 1 [63, 60, 58, 46, 30] (by decide))
  have Z3262 := (m.lowC 62 1 [63, 58, 54, 46, 30] (by decide))
  have Z3263 := (m.lowC 62 1 [60, 58, 54, 46, 30] (by decide))
  have Z3264 := (m.sepC 63 (by decide))
  have Z3270 := (m.upC 63 0 [62, 59, 47] (by decide))
  have Z3271 := (m.upC 63 0 [62, 59, 31] (by decide))
  have Z3274 := (m.upC 63 0 [62, 47, 31] (by decide))
  have Z3283 := (m.upC 63 0 [59, 47, 31] (by decide))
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
  have Z3317 := (m.bitC 0 0 (by decide))
  have Z3318 := (m.conC 0 (by decide))
  have Z3319 := (m.bitC 0 1 (by decide))
  have Z3320 := (m.conC 1 (by decide))
  have Z3321 := (m.bitC 0 2 (by decide))
  have Z3327 := (m.bitC 0 5 (by decide))
  have Z3328 := (m.conC 5 (by decide))
  have Z3335 := (m.conC 9 (by decide))
  have Z3337 := (m.conC 10 (by decide))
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
  have Z3425 := (m.bitC 10 2 (by decide))
  have Z3427 := (m.bitC 10 3 (by decide))
  have Z3437 := (m.bitC 11 4 (by decide))
  have Z3443 := (m.bitC 12 1 (by decide))
  have Z3446 := (m.bitC 12 3 (by decide))
  have Z3501 := (m.bitC 18 2 (by decide))
  have Z3512 := (m.bitC 19 3 (by decide))
  have Z3522 := (m.bitC 20 3 (by decide))
  have Z3524 := (m.bitC 20 4 (by decide))
  have Z3545 := (m.bitC 23 0 (by decide))
  have Z3547 := (m.bitC 23 2 (by decide))
  have Z3550 := (m.bitC 23 4 (by decide))
  have Z3564 := (m.bitC 25 1 (by decide))
  have Z3572 := (m.bitC 26 0 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3602 := (m.bitC 29 3 (by decide))
  have Z3610 := (m.bitC 30 3 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3616 := (m.bitC 31 2 (by decide))
  have Z3632 := (m.bitC 33 0 (by decide))
  have Z3635 := (m.bitC 33 2 (by decide))
  have Z3641 := (m.bitC 33 5 (by decide))
  have Z3642 := (m.bitC 34 0 (by decide))
  have Z3645 := (m.bitC 34 2 (by decide))
  have Z3656 := (m.bitC 35 3 (by decide))
  have Z3663 := (m.bitC 36 1 (by decide))
  have Z3689 := (m.bitC 39 0 (by decide))
  have Z3696 := (m.bitC 39 5 (by decide))
  have Z3716 := (m.bitC 42 0 (by decide))
  have Z3733 := (m.bitC 44 0 (by decide))
  have Z3742 := (m.bitC 45 0 (by decide))
  have Z3746 := (m.bitC 45 3 (by decide))
  have Z3749 := (m.bitC 45 5 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3760 := (m.bitC 47 2 (by decide))
  have Z3776 := (m.bitC 49 1 (by decide))
  have Z3784 := (m.bitC 50 0 (by decide))
  have Z3801 := (m.bitC 52 0 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3824 := (m.bitC 54 4 (by decide))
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
  have Z3881 := (m.conC 6 (by decide))
  have Z3883 := (m.bitC 62 2 (by decide))
  have Z3893 := (m.unitC 4 0 (by decide))
  have Z3894 := (m.unitC 4 1 (by decide))
  have Z3917 := (m.pairC 1 0 41 0 (by decide))
  have Z3918 := (m.pairC 1 1 41 0 (by decide))
  have Z3957 := (m.pairC 2 0 41 0 (by decide))
  have Z3958 := (m.pairC 2 1 41 0 (by decide))
  have Z3993 := (m.pairC 7 0 41 0 (by decide))
  have Z3994 := (m.pairC 7 1 41 0 (by decide))
  have Z4021 := (m.pairC 11 0 41 0 (by decide))
  have Z4027 := (m.pairC 11 0 52 0 (by decide))
  have Z4036 := (m.pairC 19 0 35 0 (by decide))
  have Z4037 := (m.pairC 19 0 41 0 (by decide))
  have Z4040 := (m.pairC 19 0 47 0 (by decide))
  have Z4042 := (m.pairC 19 0 50 0 (by decide))
  have Z4047 := (m.pairC 19 0 62 0 (by decide))
  have Z4052 := (m.pairC 25 0 41 0 (by decide))
  have Z4063 := (m.pairC 26 0 28 0 (by decide))
  have Z4064 := (m.pairC 26 0 31 0 (by decide))
  have Z4066 := (m.pairC 26 0 41 0 (by decide))
  have Z4067 := (m.pairC 26 0 42 0 (by decide))
  have Z4071 := (m.pairC 26 0 50 0 (by decide))
  have Z4072 := (m.pairC 26 0 52 0 (by decide))
  have Z4076 := (m.pairC 26 0 62 0 (by decide))
  have Z4077 := (m.pairC 28 0 31 0 (by decide))
  have Z4079 := (m.pairC 28 0 41 0 (by decide))
  have Z4080 := (m.pairC 28 0 42 0 (by decide))
  have Z4082 := (m.pairC 28 0 47 0 (by decide))
  have Z4084 := (m.pairC 28 0 50 0 (by decide))
  have Z4085 := (m.pairC 28 0 52 0 (by decide))
  have Z4089 := (m.pairC 28 0 62 0 (by decide))
  have Z4090 := (m.pairC 31 0 35 0 (by decide))
  have Z4091 := (m.pairC 31 0 41 0 (by decide))
  have Z4092 := (m.pairC 31 0 42 0 (by decide))
  have Z4094 := (m.pairC 31 0 47 0 (by decide))
  have Z4096 := (m.pairC 31 0 50 0 (by decide))
  have Z4097 := (m.pairC 31 0 52 0 (by decide))
  have Z4101 := (m.pairC 31 0 62 0 (by decide))
  have Z4102 := (m.pairC 35 0 41 0 (by decide))
  have Z4105 := (m.pairC 35 0 47 0 (by decide))
  have Z4107 := (m.pairC 35 0 50 0 (by decide))
  have Z4113 := (m.pairC 41 0 42 0 (by decide))
  have Z4114 := (m.pairC 41 0 44 0 (by decide))
  have Z4115 := (m.pairC 41 0 47 0 (by decide))
  have Z4116 := (m.pairC 41 0 49 0 (by decide))
  have Z4117 := (m.pairC 41 0 50 0 (by decide))
  have Z4118 := (m.pairC 41 0 52 0 (by decide))
  have Z4120 := (m.pairC 41 0 59 0 (by decide))
  have Z4122 := (m.pairC 41 0 62 0 (by decide))
  have Z4124 := (m.pairC 42 0 47 0 (by decide))
  have Z4127 := (m.pairC 42 0 52 0 (by decide))
  have Z4131 := (m.pairC 42 0 62 0 (by decide))
  have Z4134 := (m.pairC 44 0 50 0 (by decide))
  have Z4141 := (m.pairC 47 0 50 0 (by decide))
  have Z4142 := (m.pairC 47 0 52 0 (by decide))
  have Z4146 := (m.pairC 47 0 62 0 (by decide))
  have Z4153 := (m.pairC 50 0 52 0 (by decide))
  have Z4157 := (m.pairC 50 0 62 0 (by decide))
  have Z4161 := (m.pairC 52 0 62 0 (by decide))
  intro h42 h44 h58 h59 h61 h119 h120 h122 h126 h188
  have u42 := negOk (f:=f) (i:=42) (fun eq => h42 ((cell (p:=z) (x:=41) (s:=0) (by decide) (by decide)).mp eq))
  have u44 := negOk (f:=f) (i:=44) (fun eq => h44 ((cell (p:=z) (x:=43) (s:=0) (by decide) (by decide)).mp eq))
  have u58 := negOk (f:=f) (i:=58) (fun eq => h58 ((cell (p:=z) (x:=57) (s:=0) (by decide) (by decide)).mp eq))
  have u59 := negOk (f:=f) (i:=59) (fun eq => h59 ((cell (p:=z) (x:=58) (s:=0) (by decide) (by decide)).mp eq))
  have u61 := negOk (f:=f) (i:=61) (fun eq => h61 ((cell (p:=z) (x:=60) (s:=0) (by decide) (by decide)).mp eq))
  have u119 := negOk (f:=f) (i:=119) (fun eq => h119 ((cell (p:=z) (x:=54) (s:=1) (by decide) (by decide)).mp eq))
  have u120 := posOk (f:=f) (i:=120) ((cell (p:=z) (x:=55) (s:=1) (by decide) (by decide)).mpr h120)
  have u122 := posOk (f:=f) (i:=122) ((cell (p:=z) (x:=57) (s:=1) (by decide) (by decide)).mpr h122)
  have u126 := posOk (f:=f) (i:=126) ((cell (p:=z) (x:=61) (s:=1) (by decide) (by decide)).mpr h126)
  have u188 := posOk (f:=f) (i:=188) ((endpointIff z 59 (by decide)).mpr h188)
  have u1 := Z1
  have u65 := Z2
  have u6 := Z247
  have u70 := Z248
  have u7 := Z281
  have u71 := Z282
  have u56 := (R u120 Z2859 120)
  have u57 := Z2912
  have u121 := Z2913
  have u123 := (R u122 (R u121 Z2930 121) 122)
  have u125 := (R u122 (R u121 Z2931 121) 122)
  have u113 := (R u122 (R u121 Z2932 121) 122)
  have u105 := (R u122 (R u121 Z2933 121) 122)
  have u89 := (R u122 (R u121 Z2934 121) 122)
  have u124 := (R u126 (R u122 (R u121 Z2973 121) 122) 126)
  have u114 := (R u126 (R u122 (R u121 Z2977 121) 122) 126)
  have u106 := (R u126 (R u122 (R u121 Z2978 121) 122) 126)
  have u90 := (R u126 (R u122 (R u121 Z2979 121) 122) 126)
  have u62 := (R u126 Z3158 126)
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
  have u2 := (R (R Z3917 u42 42) u106 106)
  have u66 := (R (R Z3918 u42 42) u106 106)
  have u3 := (R (R Z3957 u42 42) u106 106)
  have u67 := (R (R Z3958 u42 42) u106 106)
  have u8 := (R (R Z3993 u42 42) u106 106)
  have u72 := (R (R Z3994 u42 42) u106 106)
  have u26 := (R (R (R Z4052 u42 42) u90 90) u106 106)
  have u50 := (R (R (R Z4116 u42 42) u106 106) u114 114)
  have u60 := (R (R (R Z4120 u42 42) u106 106) u124 124)
  have u211 := (R u212 Z3335 212)
  have u213 := (R u214 Z3337 214)
  have u140 := (R Z3437 u213 213)
  have u148 := (R Z3512 u211 211)
  have u154 := (R Z3564 u207 207)
  have u155 := (R Z3572 u205 205)
  have u157 := (R Z3589 u205 205)
  have u160 := (R Z3616 u210 210)
  have u164 := (R Z3656 u211 211)
  have u171 := (R Z3716 u205 205)
  have u173 := (R Z3733 u205 205)
  have u176 := (R Z3760 u210 210)
  have u178 := (R Z3776 u207 207)
  have u179 := (R Z3784 u205 205)
  have u181 := (R Z3801 u205 205)
  have u185 := (R Z3833 u205 205)
  have good : Claims4 f s2172507 := ⟨⟨⟨⟨⟨(R u1 Z15 1),(R u126 Z1522 126),(R u126 (R u120 Z2781 120) 126),(R u1 Z15 1)⟩,⟨Z612,Z1780,Z3375,Z612⟩,⟨Z929,(R (R (R Z2193 u44 44) u59 59) u171 171),Z4090,Z929⟩,⟨(R Z1210 u72 72),Z2427,(R Z1210 u72 72),(R Z1210 u72 72)⟩⟩,⟨⟨(R u70 Z279 70),Z1553,(R u120 (R Z2906 u119 119) 120),(R u70 Z279 70)⟩,⟨(R u70 Z668 70),(R Z1875 u5 5),Z3446,(R u70 Z668 70)⟩,⟨Z1004,Z2289,Z4124,Z1004⟩,⟨(R (R Z1345 u59 59) u155 155),(R u57 (R u50 Z2490 50) 57),(R (R Z1345 u59 59) u155 155),(R (R Z1345 u59 59) u155 155)⟩⟩,⟨⟨(R u26 Z424 26),Z1578,(R (R (R Z3234 u59 59) u61 61) u191 191),(R u26 Z424 26)⟩,⟨(R u71 Z729 71),(R u6 Z1925 6),Z3689,(R u71 Z729 71)⟩,⟨(R u6 Z1069 6),(R u126 Z2358 126),(R u6 Z1069 6),(R u6 Z1069 6)⟩,⟨Z1392,(R (R Z2616 u59 59) u179 179),Z1392,Z1392⟩⟩,⟨⟨(R Z522 u67 67),Z1638,(R u120 Z3298 120),(R Z522 u67 67)⟩,⟨(R u65 Z824 65),Z2022,Z4042,(R u65 Z824 65)⟩,⟨(R u71 Z1139 71),Z2401,(R u71 Z1139 71),(R u71 Z1139 71)⟩,⟨Z1468,Z2683,Z1468,Z1468⟩⟩⟩,⟨⟨⟨(R u65 Z31 65),Z1535,(R u126 Z2788 126),(R u65 Z31 65)⟩,⟨Z622,(R Z1795 u67 67),Z3382,Z622⟩,⟨Z937,(R (R Z2219 u105 105) u123 123),Z4096,Z937⟩,⟨(R u57 (R u26 Z1226 26) 57),(R (R Z2456 u44 44) u176 176),(R u57 (R u26 Z1226 26) 57),(R u57 (R u26 Z1226 26) 57)⟩⟩,⟨⟨(R u71 Z312 71),Z1563,(R u120 Z2911 120),(R u71 Z312 71)⟩,⟨(R u7 Z688 7),Z1886,Z3545,(R u7 Z688 7)⟩,⟨(R Z1027 u5 5),(R (R Z2301 u61 61) u173 173),Z4141,(R Z1027 u5 5)⟩,⟨(R (R Z1371 u89 89) u123 123),(R u57 Z2499 57),(R (R Z1371 u89 89) u123 123),(R (R Z1371 u89 89) u123 123)⟩⟩,⟨⟨Z477,Z1586,(R (R (R Z3259 u119 119) u123 123) u125 125),Z477⟩,⟨Z751,Z1952,Z3749,Z751⟩,⟨(R u70 Z1086 70),(R u126 Z2371 126),(R u70 Z1086 70),(R u70 Z1086 70)⟩,⟨Z1409,(R (R (R Z2641 u113 113) u119 119) u123 123),Z1409,Z1409⟩⟩,⟨⟨(R (R Z552 u44 44) u140 140),(R u65 Z1670 65),(R u126 (R u120 Z3305 120) 126),(R (R Z552 u44 44) u140 140)⟩,⟨(R u50 (R u26 Z854 26) 50),(R u120 Z2049 120),(R (R Z4066 u42 42) u106 106),(R u50 (R u26 Z854 26) 50)⟩,⟨(R u71 Z1153 71),Z2412,(R u71 Z1153 71),(R u71 Z1153 71)⟩,⟨(R (R Z1480 u89 89) u125 125),Z2703,(R (R Z1480 u89 89) u125 125),(R (R Z1480 u89 89) u125 125)⟩⟩⟩,⟨⟨⟨Z161,Z1543,Z2820,Z161⟩,⟨(R u6 Z635 6),(R (R Z1824 u44 44) u164 164),Z3388,(R u6 Z635 6)⟩,⟨(R Z973 u148 148),Z2256,Z4105,(R Z973 u148 148)⟩,⟨(R u57 Z1235 57),Z2472,(R u57 Z1235 57),(R u57 Z1235 57)⟩⟩,⟨⟨(R u1 Z373 1),Z1567,(R u126 (R u122 Z3195 122) 126),(R u1 Z373 1)⟩,⟨(R u7 Z703 7),(R Z1900 u69 69),Z3610,(R u7 Z703 7)⟩,⟨Z1037,(R (R Z2325 u105 105) u125 125),Z4157,Z1037⟩,⟨(R u26 Z1376 26),(R (R (R u50 Z2562 50) u58 58) u178 178),(R u26 Z1376 26),(R u26 Z1376 26)⟩⟩,⟨⟨(R Z496 u3 3),(R Z1609 u160 160),Z3264,(R Z496 u3 3)⟩,⟨Z775,(R u7 Z1977 7),Z3854,Z775⟩,⟨(R u70 Z1102 70),Z2385,(R u70 Z1102 70),(R u70 Z1102 70)⟩,⟨Z1428,(R u60 (R u50 Z2649 50) 60),Z1428,Z1428⟩⟩,⟨⟨Z572,(R (R Z1715 u2 2) u42 42),Z3318,Z572⟩,⟨(R (R (R Z896 u66 66) u90 90) u114 114),(R u57 Z2076 57),Z4076,(R (R (R Z896 u66 66) u90 90) u114 114)⟩,⟨(R (R Z1186 u8 8) u56 56),Z2416,(R (R Z1186 u8 8) u56 56),(R (R Z1186 u8 8) u56 56)⟩,⟨(R u26 Z1487 26),(R (R Z2726 u61 61) u181 181),(R u26 Z1487 26),(R u26 Z1487 26)⟩⟩⟩,⟨⟨⟨(R u6 Z262 6),Z1547,(R Z2829 u56 56),(R u6 Z262 6)⟩,⟨(R u6 Z651 6),Z1852,Z3415,(R u6 Z651 6)⟩,⟨Z998,(R (R Z2275 u106 106) u124 124),(R (R Z4115 u42 42) u106 106),Z998⟩,⟨(R (R (R u26 Z1295 26) u58 58) u154 154),Z2482,(R (R (R u26 Z1295 26) u58 58) u154 154),(R (R (R u26 Z1295 26) u58 58) u154 154)⟩⟩,⟨⟨(R u1 Z383 1),Z1572,Z3211,(R u1 Z383 1)⟩,⟨(R u71 Z720 71),(R u6 Z1918 6),Z3641,(R u71 Z720 71)⟩,⟨Z1048,Z2331,Z1048,Z1048⟩,⟨(R u26 Z1387 26),Z2601,(R u26 Z1387 26),(R u26 Z1387 26)⟩⟩,⟨⟨Z510,Z1619,(R u60 Z3283 60),Z510⟩,⟨(R Z786 u72 72),(R u71 Z1993 71),Z4027,(R Z786 u72 72)⟩,⟨(R u7 Z1118 7),Z2394,(R u7 Z1118 7),(R u7 Z1118 7)⟩,⟨(R (R Z1450 u61 61) u157 157),(R u60 (R u50 Z2662 50) 60),(R (R Z1450 u61 61) u157 157),(R (R Z1450 u61 61) u157 157)⟩⟩,⟨⟨(R Z601 u5 5),Z1754,Z3327,(R Z601 u5 5)⟩,⟨Z913,(R u57 Z2083 57),Z4082,Z913⟩,⟨(R u120 Z1198 120),Z2421,(R u120 Z1198 120),(R u120 Z1198 120)⟩,⟨Z1510,(R (R (R Z2752 u113 113) u119 119) u125 125),Z1510,Z1510⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z16 1),(R u126 Z1523 126),(R u120 Z2782 120),(R u1 Z16 1)⟩,⟨Z613,Z1783,Z3376,Z613⟩,⟨Z931,(R (R (R Z2195 u44 44) u59 59) u171 171),(R (R Z4091 u42 42) u106 106),Z931⟩,⟨(R u57 (R u26 Z1220 26) 57),Z2430,(R u57 (R u26 Z1220 26) 57),(R u57 (R u26 Z1220 26) 57)⟩⟩,⟨⟨(R (R u70 (R (R Z280 u66 66) u69 69) 70) u72 72),Z1555,(R u120 (R Z2907 u119 119) 120),(R (R u70 (R (R Z280 u66 66) u69 69) 70) u72 72)⟩,⟨(R u70 Z673 70),Z1881,Z3501,(R u70 Z673 70)⟩,⟨Z1019,(R (R Z2297 u61 61) u173 173),Z4127,Z1019⟩,⟨Z1356,(R u57 (R u50 Z2493 50) 57),Z1356,Z1356⟩⟩,⟨⟨(R u26 Z433 26),Z1579,(R (R (R Z3237 u59 59) u61 61) u191 191),(R u26 Z433 26)⟩,⟨(R u71 Z732 71),(R u70 Z1935 70),Z3696,(R u71 Z732 71)⟩,⟨(R u6 Z1073 6),(R u126 Z2363 126),(R u6 Z1073 6),(R u6 Z1073 6)⟩,⟨(R u60 Z1395 60),(R (R Z2618 u59 59) u179 179),(R u60 Z1395 60),(R u60 Z1395 60)⟩⟩,⟨⟨Z527,Z1639,(R u120 Z3299 120),Z527⟩,⟨(R u65 Z830 65),(R (R Z2034 u8 8) u56 56),Z4047,(R u65 Z830 65)⟩,⟨(R u71 Z1142 71),Z2409,(R u71 Z1142 71),(R u71 Z1142 71)⟩,⟨(R (R Z1476 u89 89) u125 125),(R u120 Z2692 120),(R (R Z1476 u89 89) u125 125),(R (R Z1476 u89 89) u125 125)⟩⟩⟩,⟨⟨⟨(R u65 Z32 65),Z1538,(R u126 (R u120 Z2793 120) 126),(R u65 Z32 65)⟩,⟨Z625,Z1799,Z3384,Z625⟩,⟨Z939,(R (R Z2220 u105 105) u123 123),Z4097,Z939⟩,⟨(R u57 Z1229 57),(R (R Z2458 u44 44) u176 176),(R u57 Z1229 57),(R u57 Z1229 57)⟩⟩,⟨⟨(R u71 Z313 71),Z1564,(R u57 Z2927 57),(R u71 Z313 71)⟩,⟨(R u7 Z691 7),Z1890,Z3547,(R u7 Z691 7)⟩,⟨Z1032,(R (R Z2302 u61 61) u173 173),Z4142,Z1032⟩,⟨(R (R Z1372 u89 89) u123 123),(R u57 Z2505 57),(R (R Z1372 u89 89) u123 123),(R (R Z1372 u89 89) u123 123)⟩⟩,⟨⟨Z480,Z1587,(R (R Z3260 u123 123) u125 125),Z480⟩,⟨Z755,Z1958,Z3756,Z755⟩,⟨(R u70 Z1089 70),Z2382,(R u70 Z1089 70),(R u70 Z1089 70)⟩,⟨Z1418,(R (R (R Z2642 u113 113) u119 119) u123 123),Z1418,Z1418⟩⟩,⟨⟨Z559,(R u65 Z1679 65),(R u126 Z3306 126),Z559⟩,⟨(R u50 Z858 50),(R u120 Z2051 120),Z4067,(R u50 Z858 50)⟩,⟨Z1163,Z2413,Z1163,Z1163⟩,⟨Z1481,Z2713,Z1481,Z1481⟩⟩⟩,⟨⟨⟨(R (R (R Z188 u66 66) u67 67) u72 72),Z1544,Z2821,(R (R (R Z188 u66 66) u67 67) u72 72)⟩,⟨(R u6 Z638 6),Z1828,Z3390,(R u6 Z638 6)⟩,⟨(R Z975 u148 148),Z2258,Z4107,(R Z975 u148 148)⟩,⟨(R (R (R u26 Z1291 26) u58 58) u154 154),Z2473,(R (R (R u26 Z1291 26) u58 58) u154 154),(R (R (R u26 Z1291 26) u58 58) u154 154)⟩⟩,⟨⟨(R u1 Z376 1),Z1569,(R u126 (R u122 Z3201 122) 126),(R u1 Z376 1)⟩,⟨(R u7 Z704 7),(R Z1901 u69 69),Z3613,(R u7 Z704 7)⟩,⟨Z1039,(R (R Z2327 u105 105) u125 125),Z4161,Z1039⟩,⟨(R u60 (R u26 Z1379 26) 60),(R (R (R u50 Z2563 50) u58 58) u178 178),(R u60 (R u26 Z1379 26) 60),(R u60 (R u26 Z1379 26) 60)⟩⟩,⟨⟨(R Z500 u3 3),(R Z1610 u160 160),(R u60 Z3270 60),(R Z500 u3 3)⟩,⟨Z777,(R u7 Z1978 7),Z3866,Z777⟩,⟨Z1105,Z2388,Z1105,Z1105⟩,⟨Z1430,(R u50 Z2651 50),Z1430,Z1430⟩⟩,⟨⟨Z575,(R (R (R Z1743 u66 66) u106 106) u114 114),Z3319,Z575⟩,⟨(R (R (R Z897 u66 66) u90 90) u114 114),(R u57 Z2078 57),Z4077,(R (R (R Z897 u66 66) u90 90) u114 114)⟩,⟨(R (R Z1187 u8 8) u56 56),Z2418,(R (R Z1187 u8 8) u56 56),(R (R Z1187 u8 8) u56 56)⟩,⟨(R u26 Z1492 26),Z2736,(R u26 Z1492 26),(R u26 Z1492 26)⟩⟩⟩,⟨⟨⟨(R (R u6 (R (R Z264 u2 2) u5 5) 6) u8 8),Z1549,(R u120 Z2897 120),(R (R u6 (R (R Z264 u2 2) u5 5) 6) u8 8)⟩,⟨(R u6 Z653 6),Z1866,Z3425,(R u6 Z653 6)⟩,⟨Z999,Z2276,(R (R Z4117 u42 42) u106 106),Z999⟩,⟨Z1322,Z2485,Z1322,Z1322⟩⟩,⟨⟨(R u65 Z405 65),Z1573,Z3231,(R u65 Z405 65)⟩,⟨(R u71 Z723 71),(R u6 Z1920 6),Z3642,(R u71 Z723 71)⟩,⟨(R Z1053 u69 69),Z2333,(R Z1053 u69 69),(R Z1053 u69 69)⟩,⟨(R u60 (R u26 Z1388 26) 60),Z2607,(R u60 (R u26 Z1388 26) 60),(R u60 (R u26 Z1388 26) 60)⟩⟩,⟨⟨Z516,Z1634,(R u126 (R u120 Z3292 120) 126),Z516⟩,⟨(R Z787 u72 72),(R u71 Z1997 71),Z4036,(R Z787 u72 72)⟩,⟨(R u7 Z1122 7),Z2396,(R u7 Z1122 7),(R u7 Z1122 7)⟩,⟨(R (R Z1451 u61 61) u157 157),(R u60 Z2667 60),(R (R Z1451 u61 61) u157 157),(R (R Z1451 u61 61) u157 157)⟩⟩,⟨⟨(R Z602 u5 5),(R Z1769 u3 3),Z3328,(R Z602 u5 5)⟩,⟨Z916,Z2170,Z4084,Z916⟩,⟨Z1200,Z2422,Z1200,Z1200⟩,⟨(R u126 Z1511 126),Z2753,(R u126 Z1511 126),(R u126 Z1511 126)⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z17 1),(R Z1528 u90 90),(R u120 Z2783 120),(R u1 Z17 1)⟩,⟨Z616,Z1786,Z3378,Z616⟩,⟨Z933,Z2214,Z4092,Z933⟩,⟨(R u57 (R u26 Z1223 26) 57),Z2433,(R u57 (R u26 Z1223 26) 57),(R u57 (R u26 Z1223 26) 57)⟩⟩,⟨⟨(R (R u7 (R (R Z298 u3 3) u5 5) 7) u8 8),Z1561,(R u120 (R Z2909 u119 119) 120),(R (R u7 (R (R Z298 u3 3) u5 5) 7) u8 8)⟩,⟨(R u70 Z674 70),Z1883,Z3522,(R u70 Z674 70)⟩,⟨Z1022,(R (R Z2299 u61 61) u173 173),Z4131,Z1022⟩,⟨Z1365,(R u57 (R u50 Z2496 50) 57),Z1365,Z1365⟩⟩,⟨⟨(R (R Z443 u2 2) u42 42),Z1581,Z3247,(R (R Z443 u2 2) u42 42)⟩,⟨Z739,(R u70 Z1941 70),Z3742,Z739⟩,⟨(R u6 Z1074 6),(R u126 Z2365 126),(R u6 Z1074 6),(R u6 Z1074 6)⟩,⟨Z1406,(R (R Z2620 u59 59) u179 179),Z1406,Z1406⟩⟩,⟨⟨Z529,(R u1 Z1644 1),Z3300,Z529⟩,⟨(R (R Z840 u89 89) u113 113),(R (R Z2035 u8 8) u56 56),Z4063,(R (R Z840 u89 89) u113 113)⟩,⟨(R u71 Z1144 71),Z2410,(R u71 Z1144 71),(R u71 Z1144 71)⟩,⟨(R (R Z1477 u89 89) u125 125),(R (R Z2697 u114 114) u124 124),(R (R Z1477 u89 89) u125 125),(R (R Z1477 u89 89) u125 125)⟩⟩⟩,⟨⟨⟨(R u65 Z33 65),Z1540,(R u126 (R u120 Z2794 120) 126),(R u65 Z33 65)⟩,⟨(R Z627 u69 69),Z1800,Z3385,(R Z627 u69 69)⟩,⟨Z942,(R (R Z2222 u105 105) u123 123),Z4101,Z942⟩,⟨(R u57 Z1231 57),(R (R Z2460 u44 44) u176 176),(R u57 Z1231 57),(R u57 Z1231 57)⟩⟩,⟨⟨(R (R u71 (R (R Z314 u67 67) u69 69) 71) u72 72),Z1565,(R u57 Z2928 57),(R (R u71 (R (R Z314 u67 67) u69 69) 71) u72 72)⟩,⟨(R u7 Z694 7),Z1892,Z3550,(R u7 Z694 7)⟩,⟨Z1034,Z2311,Z4146,Z1034⟩,⟨(R Z1373 u123 123),(R u57 Z2506 57),(R Z1373 u123 123),(R Z1373 u123 123)⟩⟩,⟨⟨Z484,Z1590,(R (R Z3262 u119 119) u123 123),Z484⟩,⟨Z758,(R u7 Z1967 7),Z3823,Z758⟩,⟨(R u70 Z1097 70),Z2383,(R u70 Z1097 70),(R u70 Z1097 70)⟩,⟨(R (R Z1425 u90 90) u124 124),(R (R Z2644 u113 113) u123 123),(R (R Z1425 u90 90) u124 124),(R (R Z1425 u90 90) u124 124)⟩⟩,⟨⟨Z560,(R u50 Z1696 50),(R u120 Z3310 120),Z560⟩,⟨(R u50 (R u26 Z860 26) 50),(R u120 Z2054 120),Z4071,(R u50 (R u26 Z860 26) 50)⟩,⟨Z1168,Z2414,Z1168,Z1168⟩,⟨(R u26 Z1482 26),(R (R Z2721 u61 61) u181 181),(R u26 Z1482 26),(R u26 Z1482 26)⟩⟩⟩,⟨⟨⟨(R (R (R Z189 u66 66) u67 67) u72 72),Z1545,Z2823,(R (R (R Z189 u66 66) u67 67) u72 72)⟩,⟨(R u6 Z642 6),Z1830,Z3412,(R u6 Z642 6)⟩,⟨(R Z977 u148 148),Z2267,(R (R Z4113 u42 42) u106 106),(R Z977 u148 148)⟩,⟨(R (R (R u26 Z1292 26) u58 58) u154 154),Z2474,(R (R (R u26 Z1292 26) u58 58) u154 154),(R (R (R u26 Z1292 26) u58 58) u154 154)⟩⟩,⟨⟨(R u1 Z377 1),Z1570,(R u126 (R u122 Z3202 122) 126),(R u1 Z377 1)⟩,⟨(R u71 Z714 71),Z1905,Z3632,(R u71 Z714 71)⟩,⟨Z1041,(R (R Z2328 u105 105) u125 125),Z1041,Z1041⟩,⟨(R u60 Z1382 60),(R (R (R u50 Z2565 50) u58 58) u178 178),(R u60 Z1382 60),(R u60 Z1382 60)⟩⟩,⟨⟨Z503,(R Z1613 u160 160),(R u60 Z3271 60),Z503⟩,⟨Z781,(R u71 Z1988 71),Z3868,Z781⟩,⟨(R u7 Z1113 7),Z2390,(R u7 Z1113 7),(R u7 Z1113 7)⟩,⟨Z1431,(R u60 Z2656 60),Z1431,Z1431⟩⟩,⟨⟨Z580,Z1746,Z3320,Z580⟩,⟨Z898,(R u57 Z2080 57),(R (R Z4079 u42 42) u106 106),Z898⟩,⟨Z1194,Z2419,Z1194,Z1194⟩,⟨(R u26 Z1493 26),(R (R (R Z2747 u113 113) u119 119) u125 125),(R u26 Z1493 26),(R u26 Z1493 26)⟩⟩⟩,⟨⟨⟨(R u70 Z277 70),Z1550,(R u120 Z2898 120),(R u70 Z277 70)⟩,⟨(R u70 Z661 70),Z1869,Z3427,(R u70 Z661 70)⟩,⟨Z1000,Z2281,(R (R Z4118 u42 42) u106 106),Z1000⟩,⟨Z1336,Z2486,Z1336,Z1336⟩⟩,⟨⟨(R (R Z417 u89 89) u105 105),Z1575,(R (R (R Z3232 u59 59) u61 61) u191 191),(R (R Z417 u89 89) u105 105)⟩,⟨(R u71 Z726 71),(R u6 Z1923 6),Z3645,(R u71 Z726 71)⟩,⟨(R u6 Z1063 6),(R Z2353 u62 62),(R u6 Z1063 6),(R u6 Z1063 6)⟩,⟨(R u60 (R u26 Z1390 26) 60),Z2613,(R u60 (R u26 Z1390 26) 60),(R u60 (R u26 Z1390 26) 60)⟩⟩,⟨⟨Z519,Z1635,(R u126 Z3293 126),Z519⟩,⟨(R u1 Z798 1),(R u71 Z1999 71),(R (R Z4037 u42 42) u106 106),(R u1 Z798 1)⟩,⟨(R u7 Z1129 7),Z2398,(R u7 Z1129 7),(R u7 Z1129 7)⟩,⟨(R (R Z1454 u61 61) u157 157),(R u120 Z2679 120),(R (R Z1454 u61 61) u157 157),(R (R Z1454 u61 61) u157 157)⟩⟩,⟨⟨Z609,(R Z1772 u3 3),Z3372,Z609⟩,⟨(R Z919 u3 3),Z2183,Z4085,(R Z919 u3 3)⟩,⟨(R u120 Z1204 120),Z2424,(R u120 Z1204 120),(R u120 Z1204 120)⟩,⟨(R u126 Z1516 126),(R u50 Z2759 50),(R u126 Z1516 126),(R u126 Z1516 126)⟩⟩⟩⟩,⟨⟨⟨⟨(R (R (R (R u1 Z18 1) u2 2) u3 3) u5 5),Z1534,(R u126 Z2787 126),(R (R (R (R u1 Z18 1) u2 2) u3 3) u5 5)⟩,⟨Z618,Z1789,Z3380,Z618⟩,⟨Z935,(R (R Z2217 u105 105) u123 123),Z4094,Z935⟩,⟨(R u57 (R u26 Z1225 26) 57),Z2435,(R u57 (R u26 Z1225 26) 57),(R u57 (R u26 Z1225 26) 57)⟩⟩,⟨⟨(R u71 Z311 71),Z1562,(R u120 (R Z2910 u119 119) 120),(R u71 Z311 71)⟩,⟨(R u70 Z679 70),Z1884,Z3524,(R u70 Z679 70)⟩,⟨(R Z1025 u5 5),(R (R Z2300 u61 61) u173 173),Z4134,(R Z1025 u5 5)⟩,⟨(R (R Z1370 u89 89) u123 123),(R u57 (R u50 Z2497 50) 57),(R (R Z1370 u89 89) u123 123),(R (R Z1370 u89 89) u123 123)⟩⟩,⟨⟨Z474,Z1585,(R (R (R Z3258 u119 119) u123 123) u125 125),Z474⟩,⟨Z749,(R u70 Z1946 70),Z3746,Z749⟩,⟨(R u6 Z1077 6),(R u126 Z2369 126),(R u6 Z1077 6),(R u6 Z1077 6)⟩,⟨Z1407,Z2630,Z1407,Z1407⟩⟩,⟨⟨(R (R Z550 u44 44) u140 140),(R u1 Z1653 1),(R u126 (R u120 Z3304 120) 126),(R (R Z550 u44 44) u140 140)⟩,⟨Z845,(R u120 Z2045 120),Z4064,Z845⟩,⟨(R u71 Z1150 71),Z2411,(R u71 Z1150 71),(R u71 Z1150 71)⟩,⟨(R (R Z1479 u89 89) u125 125),Z2700,(R (R Z1479 u89 89) u125 125),(R (R Z1479 u89 89) u125 125)⟩⟩⟩,⟨⟨⟨(R (R (R (R u65 Z34 65) u66 66) u67 67) u69 69),Z1541,Z2817,(R (R (R (R u65 Z34 65) u66 66) u67 67) u69 69)⟩,⟨(R Z628 u69 69),(R (R Z1823 u44 44) u164 164),Z3386,(R Z628 u69 69)⟩,⟨Z951,Z2254,(R (R Z4102 u42 42) u106 106),Z951⟩,⟨(R u57 Z1234 57),Z2463,(R u57 Z1234 57),(R u57 Z1234 57)⟩⟩,⟨⟨(R u1 Z370 1),Z1566,(R (R (R (R (R u57 Z2929 57) u58 58) u59 59) u61 61) u185 185),(R u1 Z370 1)⟩,⟨(R u7 Z700 7),Z1895,Z3602,(R u7 Z700 7)⟩,⟨Z1035,(R (R Z2323 u105 105) u125 125),Z4153,Z1035⟩,⟨(R (R Z1374 u89 89) u123 123),(R u50 Z2560 50),(R (R Z1374 u89 89) u123 123),(R (R Z1374 u89 89) u123 123)⟩⟩,⟨⟨(R Z495 u3 3),Z1595,(R (R (R Z3263 u119 119) u123 123) u125 125),(R Z495 u3 3)⟩,⟨Z771,(R u7 Z1968 7),Z3824,Z771⟩,⟨(R u70 Z1100 70),Z2384,(R u70 Z1100 70),(R u70 Z1100 70)⟩,⟨(R (R Z1427 u90 90) u124 124),(R (R (R Z2646 u113 113) u119 119) u123 123),(R (R Z1427 u90 90) u124 124),(R (R Z1427 u90 90) u124 124)⟩⟩,⟨⟨Z569,(R u50 Z1705 50),Z3317,Z569⟩,⟨(R u50 (R u26 Z863 26) 50),(R Z2059 u72 72),Z4072,(R u50 (R u26 Z863 26) 50)⟩,⟨Z1174,Z2415,Z1174,Z1174⟩,⟨(R u26 Z1486 26),(R (R Z2722 u61 61) u181 181),(R u26 Z1486 26),(R u26 Z1486 26)⟩⟩⟩,⟨⟨⟨(R (R (R Z190 u66 66) u67 67) u72 72),Z1546,Z2824,(R (R (R Z190 u66 66) u67 67) u72 72)⟩,⟨(R u6 Z650 6),Z1850,Z3413,(R u6 Z650 6)⟩,⟨Z992,(R (R Z2273 u106 106) u124 124),(R (R Z4114 u42 42) u106 106),Z992⟩,⟨(R (R (R u26 Z1293 26) u58 58) u154 154),Z2476,(R (R (R u26 Z1293 26) u58 58) u154 154),(R (R (R u26 Z1293 26) u58 58) u154 154)⟩⟩,⟨⟨(R u1 Z379 1),Z1571,(R u126 (R Z3208 u125 125) 126),(R u1 Z379 1)⟩,⟨(R u71 Z717 71),(R u6 Z1915 6),Z3635,(R u71 Z717 71)⟩,⟨Z1045,Z2329,Z1045,Z1045⟩,⟨(R u26 Z1386 26),Z2594,(R u26 Z1386 26),(R u26 Z1386 26)⟩⟩,⟨⟨Z507,Z1616,Z3274,Z507⟩,⟨Z784,(R u71 Z1991 71),(R (R Z4021 u42 42) u106 106),Z784⟩,⟨(R u7 Z1116 7),Z2392,(R u7 Z1116 7),(R u7 Z1116 7)⟩,⟨Z1439,(R u60 (R u50 Z2661 50) 60),Z1439,Z1439⟩⟩,⟨⟨Z587,Z1752,Z3321,Z587⟩,⟨Z907,(R u57 Z2081 57),Z4080,Z907⟩,⟨(R u120 Z1196 120),Z2420,(R u120 Z1196 120),(R u120 Z1196 120)⟩,⟨(R Z1505 u62 62),(R (R (R Z2748 u113 113) u119 119) u125 125),(R Z1505 u62 62),(R Z1505 u62 62)⟩⟩⟩,⟨⟨⟨(R u70 Z278 70),Z1552,(R u120 Z2901 120),(R u70 Z278 70)⟩,⟨(R u70 Z667 70),(R Z1874 u5 5),Z3443,(R u70 Z667 70)⟩,⟨Z1002,Z2283,(R (R Z4122 u42 42) u106 106),Z1002⟩,⟨(R (R Z1344 u59 59) u155 155),Z2487,(R (R Z1344 u59 59) u155 155),(R (R Z1344 u59 59) u155 155)⟩⟩,⟨⟨Z421,Z1576,(R (R (R Z3233 u59 59) u61 61) u191 191),Z421⟩,⟨(R u71 Z727 71),(R u6 Z1924 6),Z3663,(R u71 Z727 71)⟩,⟨(R u6 Z1065 6),(R (R Z2354 u42 42) u62 62),(R u6 Z1065 6),(R u6 Z1065 6)⟩,⟨(R u60 (R u26 Z1391 26) 60),(R (R Z2615 u59 59) u179 179),(R u60 (R u26 Z1391 26) 60),(R u60 (R u26 Z1391 26) 60)⟩⟩,⟨⟨(R Z521 u67 67),Z1637,(R u126 Z3294 126),(R Z521 u67 67)⟩,⟨(R u1 Z804 1),Z2013,Z4040,(R u1 Z804 1)⟩,⟨(R u7 Z1130 7),Z2399,(R u7 Z1130 7),(R u7 Z1130 7)⟩,⟨Z1457,(R u120 Z2680 120),Z1457,Z1457⟩⟩,⟨⟨Z610,Z1777,Z3373,Z610⟩,⟨Z926,(R (R (R Z2191 u44 44) u59 59) u171 171),Z4089,Z926⟩,⟨(R u120 Z1207 120),Z2425,(R u120 Z1207 120),(R u120 Z1207 120)⟩,⟨(R u126 Z1517 126),(R u50 Z2760 50),(R u126 Z1517 126),(R u126 Z1517 126)⟩⟩⟩⟩⟩
  exact refute (finish_target 5 217 (init4 good) p2172507 ok2172507)
