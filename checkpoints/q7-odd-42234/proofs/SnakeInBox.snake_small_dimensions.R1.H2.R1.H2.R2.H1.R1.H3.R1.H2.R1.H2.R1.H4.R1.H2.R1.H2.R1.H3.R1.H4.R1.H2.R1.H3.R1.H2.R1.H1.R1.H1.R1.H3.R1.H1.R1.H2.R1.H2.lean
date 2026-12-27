import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H3_R1_H4_R1_H2_R1_H3_R1_H2_R1_H1_R1_H1_R1_H3_R1_H1_R1_H2_R1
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
private def s2477710 : Store4 := (node (node (node (node (node (node (lf 1204357) (lf 3457387) (lf 1204357) (lf 1204357)) (lf 132503030849705) (lf 16040845519) (lf 132507192058031)) (node (node (lf 12013756563) (lf 15301927012) (lf 12013756563) (lf 12013756563)) (lf 12416639157) (lf 66526426865737) (lf 140754200232120)) (node (node (lf 7969822186296669536392) (lf 125356405981236) (lf 7969822186296669536392) (lf 7969822186296669536392)) (lf 17114325175) (lf 1826911) (lf 141304358969585)) (node (lf 725166411895472272) (lf 127007486173379) (lf 131407143526599) (lf 3473719))) (node (node (node (lf 1188972293469110281) (lf 3375481) (lf 1188972293469110281) (lf 1188972293469110281)) (lf 169328817668149) (lf 6107603027) (lf 13577312605488510795824)) (node (node (lf 117108525703317) (lf 589841) (lf 117108525703317) (lf 117108525703317)) (lf 12416524441) (lf 104576584825608357357961242) (lf 16846119099)) (node (node (lf 981871590655615122) (lf 1523784) (lf 981871590655615122) (lf 981871590655615122)) (lf 12819308705) (lf 6376104025) (lf 3178761)) (node (lf 8486322024707362447494) (lf 6107553867) (lf 132506789388457) (lf 3227975))) (node (node (node (lf 1679517) (lf 3383707) (lf 1679517) (lf 1679517)) (lf 828761849185206420) (lf 12544200349672429731860) (lf 8892402629997261095088)) (node (node (lf 12282175639) (lf 17046683665) (lf 12282175639) (lf 12282175639)) (lf 68723570810909) (lf 9224362949183415074970) (lf 139104127525053)) (node (node (lf 12684894365) (lf 17046683720) (lf 12684894365) (lf 12684894365)) (lf 1153025970560958624) (lf 195720318328900) (lf 3227927)) (node (lf 97318121808009) (lf 7315497029) (lf 8389501005) (lf 3342675))) (node (node (node (lf 927837191354318982) (lf 15301910628) (lf 927837191354318982) (lf 927837191354318982)) (lf 855785096552530086) (lf 14564352151) (lf 8121147495)) (node (node (lf 84122774184073) (lf 100066832859176) (lf 84122774184073) (lf 84122774184073)) (lf 16980091053) (lf 8389369885) (lf 141304358985919)) (node (node (lf 12819112095) (lf 136354743648356) (lf 12819112095) (lf 12819112095)) (lf 1459212463857270853) (lf 1062977070778040484) (lf 3457321)) (node (lf 15906349229) (lf 7449747535) (lf 1135039063399170220) (lf 3490145)))) (node (node (node (node (lf 1597587) (lf 3408241) (lf 1597587) (lf 1597587)) (lf 16174686381) (lf 5436465225) (lf 140203773452463)) (node (node (lf 29139004497941) (lf 16912539772) (lf 29139004497941) (lf 29139004497941)) (lf 12416639145) (lf 5973286937) (lf 2056315)) (node (node (lf 50029859676187) (lf 138550545711156) (lf 50029859676187) (lf 50029859676187)) (lf 105015911309471) (lf 8523604047) (lf 17249050873)) (node (lf 125906229502117) (lf 44535120453701) (lf 1071984270166999238) (lf 3309885))) (node (node (node (lf 756683911430455428) (lf 3473785) (lf 756683911430455428) (lf 756683911430455428)) (lf 1387141674337476628) (lf 14295916739) (lf 141303419363565)) (node (node (lf 7822122132367603810436) (lf 14630469649) (lf 7822122132367603810436) (lf 7822122132367603810436)) (lf 9150418326558640242840) (lf 138003676373211) (lf 1711436586065690716)) (node (node (lf 4093878299) (lf 15436562534) (lf 4093878299) (lf 4093878299)) (lf 17248542881) (lf 6241853521) (lf 3195149)) (node (lf 162730942472200) (lf 120410282221763) (lf 1080992019110461608) (lf 3424585))) (node (node (node (lf 647185) (lf 3506559) (lf 647185) (lf 647185)) (lf 1396180759832100919) (lf 121510330785989) (lf 1007735)) (node (node (lf 6715326495144419672198) (lf 100065759117336) (lf 6715326495144419672198) (lf 6715326495144419672198)) (lf 12685107381) (lf 6241869901) (lf 1139548160517701820)) (node (node (lf 14832607389) (lf 131955623329876) (lf 14832607389) (lf 14832607389)) (lf 14161584323) (lf 195720318328900) (lf 3473689)) (node (lf 128105521225897) (lf 14832738507) (lf 68726792429645) (lf 3473749))) (node (node (node (lf 401425) (lf 16912523388) (lf 401425) (lf 401425)) (lf 855784546461073558) (lf 14161600663) (lf 7986798647)) (node (node (lf 119307817394327) (lf 119858042454056) (lf 119307817394327) (lf 119307817394327)) (lf 9298010295745849426076) (lf 121510733455565) (lf 140204578824415)) (node (node (lf 14966579355) (lf 136354877866086) (lf 14966579355) (lf 14966579355)) (lf 125908377182403) (lf 1892455) (lf 3211569)) (node (lf 16040468655) (lf 6375989319) (lf 7584211047) (lf 3424613)))) (node (node (node (node (lf 1351813) (lf 3506545) (lf 1351813) (lf 1351813)) (lf 12550840499) (lf 62127843418185) (lf 1144046262788145326)) (node (node (lf 1243039678521868309) (lf 11274616849) (lf 1243039678521868309) (lf 1243039678521868309)) (lf 136901614297257) (lf 14564368537) (lf 1040507)) (node (node (lf 102814874558611) (lf 116560447045686) (lf 102814874558611) (lf 102814874558611)) (lf 140200551833775) (lf 14967070927) (lf 3219847)) (node (lf 1026919682631049348) (lf 48933703852101) (lf 1071983720075411622) (lf 3309887))) (node (node (node (lf 147339658625040) (lf 3375485) (lf 147339658625040) (lf 147339658625040)) (lf 103915996995733) (lf 1728659) (lf 141303419347177)) (node (node (lf 1237015) (lf 15435874321) (lf 1237015) (lf 1237015)) (lf 138001528610971) (lf 121510733373595) (lf 141304224768237)) (node (node (lf 4093878293) (lf 17047175294) (lf 4093878293) (lf 4093878293)) (lf 17248526497) (lf 1585318752055590944) (lf 3326221)) (node (lf 97318121824421) (lf 119860459299010) (lf 7449976907) (lf 3162443))) (node (node (node (lf 1433745) (lf 10201636888) (lf 1433745) (lf 1433745)) (lf 101717107957911) (lf 119311307415701) (lf 2056419)) (node (node (lf 18143619751945) (lf 119856968712216) (lf 18143619751945) (lf 18143619751945)) (lf 103916399665325) (lf 68725718605909) (lf 14093884496544902529118)) (node (node (lf 4228128799) (lf 125358956118106) (lf 4228128799) (lf 4228128799)) (lf 14161633475) (lf 130307497681093) (lf 3195163)) (node (lf 8560118005452542083208) (lf 15906513101) (lf 132507057823917) (lf 3391835))) (node (node (node (lf 1450129) (lf 10201653272) (lf 1450129) (lf 1450129)) (lf 66524279136309) (lf 122060287918230) (lf 1693419988264353848)) (node (node (lf 101715631349909) (lf 136350717116456) (lf 101715631349909) (lf 101715631349909)) (lf 1432213954964668446) (lf 139103053766813) (lf 1153061709118554334)) (node (node (lf 8191210140627843104918) (lf 138554572243056) (lf 8191210140627843104918) (lf 8191210140627843104918)) (lf 1026937276495052932) (lf 1612353545167495238) (lf 3391797)) (node (lf 1071961176731410598) (lf 14027448519) (lf 62129856897103) (lf 3359079)))) (node (node (node (node (lf 1368199) (lf 3424627) (lf 1368199) (lf 1368199)) (lf 12550824083) (lf 132505178595533) (lf 62129856946257)) (node (node (lf 99516339626131) (lf 12214255633) (lf 99516339626131) (lf 99516339626131)) (lf 16711622837) (lf 1794139) (lf 16980599003)) (node (node (lf 120407194820755) (lf 131953610063926) (lf 120407194820755) (lf 120407194820755)) (lf 12819341489) (lf 140202699612319) (lf 3482023)) (node (lf 127005875364007) (lf 12101460473106039095304) (lf 136905372803303) (lf 3195205))) (node (node (node (lf 1286277) (lf 3473789) (lf 1286277) (lf 1286277)) (lf 103915996881045) (lf 48933972369429) (lf 132507057660081)) (node (node (lf 100615582834835) (lf 16643981329) (lf 100615582834835) (lf 100615582834835)) (lf 1126004373065261210) (lf 9224371956933029675210) (lf 139105067049149)) (node (node (lf 10537361557) (lf 15435874376) (lf 10537361557) (lf 10537361557)) (lf 855787295642878112) (lf 15369789635) (lf 3260687)) (node (lf 128104984289447) (lf 5436448837) (lf 8389533805) (lf 3342673))) (node (node (node (lf 1695879) (lf 1523845) (lf 1695879) (lf 1695879)) (lf 105015642841255) (lf 990910679573217428) (lf 1859763)) (node (node (lf 84628054252196339615170568) (lf 136349643374616) (lf 84628054252196339615170568) (lf 84628054252196339615170568)) (lf 139100906021021) (lf 6241820749) (lf 14093884494345342271550)) (node (node (lf 6375596055) (lf 138553095848026) (lf 6375596055) (lf 6375596055)) (lf 46734412161093) (lf 130307766132901) (lf 3293473)) (node (lf 12685025453) (lf 8707854109071898132676) (lf 139104127590573) (lf 3375457))) (node (node (node (lf 12013707411) (lf 1523847) (lf 12013707411) (lf 12013707411)) (lf 31339638497305) (lf 1777753) (lf 141303956185273)) (node (node (lf 119307817394313) (lf 12483723316) (lf 119307817394313) (lf 119307817394313)) (lf 12819325087) (lf 995415378645057692) (lf 1148555359906676926)) (node (node (lf 10625473221738958618640) (lf 139654889193596) (lf 10625473221738958618640) (lf 10625473221738958618640)) (lf 56630151028807) (lf 128108608643239) (lf 3522869)) (node (lf 97318524526761) (lf 14966972619) (lf 8523735119) (lf 3539303))))) (node (node (node (node (node (lf 1597573) (lf 3342701) (lf 1597573) (lf 1597573)) (lf 16174686383) (lf 8781650092566125297862) (lf 140203907735759)) (node (node (lf 14161240211) (lf 15436144742) (lf 14161240211) (lf 14161240211)) (lf 101717107974313) (lf 48933972287513) (lf 136904768684216)) (node (node (lf 7969822190145161576584) (lf 126455917625396) (lf 7969822190145161576584) (lf 7969822190145161576584)) (lf 17114325167) (lf 6376087631) (lf 17249067257)) (node (lf 99517413531813) (lf 15503777987) (lf 131407143526567) (lf 3522871))) (node (node (node (lf 1188989885655154697) (lf 3408249) (lf 1188989885655154697) (lf 1188989885655154697)) (lf 1387141674337476628) (lf 185823505580115) (lf 1657386792661942320)) (node (node (lf 117110136316053) (lf 1187912) (lf 117110136316053) (lf 117110136316053)) (lf 16711622825) (lf 104576584825608357357895706) (lf 1144052860663316666)) (node (node (lf 981886983952629915) (lf 14228602964) (lf 981886983952629915) (lf 981886983952629915)) (lf 17248542905) (lf 6376103969) (lf 3211529)) (node (lf 1035927981531652230) (lf 1486237360290627659) (lf 136904835899561) (lf 3342663))) (node (node (node (lf 1679533) (lf 3408255) (lf 1679533) (lf 1679533)) (lf 846776247694688404) (lf 12544182333624451366932) (lf 9445818464107209818288)) (node (node (lf 10671546515) (lf 17046839422) (lf 10671546515) (lf 10671546515)) (lf 173726931255324) (lf 9224371956382669815962) (lf 1153060609606910172)) (node (node (lf 14832378013) (lf 119860995244116) (lf 14832378013) (lf 14832378013)) (lf 1153024871049330848) (lf 23891640421) (lf 3326231)) (node (lf 128104984289445) (lf 7315628109) (lf 68727060930661) (lf 3375445))) (node (node (node (lf 1187857) (lf 15436128358) (lf 1187857) (lf 1187857)) (lf 855785096552530070) (lf 14967054535) (lf 8121147447)) (node (node (lf 101715094462613) (lf 12483625000) (lf 101715094462613) (lf 101715094462613)) (lf 16980091037) (lf 68725718556749) (lf 141304358887647)) (node (node (lf 14966595743) (lf 138553766936676) (lf 14966595743) (lf 14966595743)) (lf 1459221260487196741) (lf 1044961022799544484) (lf 3506473)) (node (lf 1062952877965025444) (lf 5302214727) (lf 1135037413527748780) (lf 3514795)))) (node (node (node (node (lf 106662426886276) (lf 3441009) (lf 106662426886276) (lf 106662426886276)) (lf 16174686377) (lf 62127843434569) (lf 1144046262788341966)) (node (node (lf 46731190542357) (lf 17046757502) (lf 46731190542357) (lf 46731190542357)) (lf 12416639129) (lf 8120901657) (lf 8523849851)) (node (node (lf 155033153011739) (lf 139650057355316) (lf 155033153011739) (lf 155033153011739)) (lf 140200551866551) (lf 8523603999) (lf 17249050865)) (node (lf 810742502202318980) (lf 48933166964805) (lf 1071984270166999206) (lf 3162431))) (node (node (node (lf 237585) (lf 3506553) (lf 237585) (lf 237585)) (lf 103916265447603) (lf 14295916691) (lf 132507192107185)) (node (node (lf 7822230218758660702340) (lf 14630920282) (lf 7822230218758660702340) (lf 7822230218758660702340)) (lf 105016045559963) (lf 122610379350171) (lf 1711436586065690684)) (node (node (lf 2214830101) (lf 16107651184) (lf 2214830101) (lf 2214830101)) (lf 12685090993) (lf 6241853473) (lf 3244301)) (node (lf 162731479343112) (lf 120410416439491) (lf 1117020816129425576) (lf 3457353))) (node (node (node (lf 647199) (lf 1106053) (lf 647199) (lf 647199)) (lf 11437512784544570728470) (lf 117112149942421) (lf 974931)) (node (node (lf 1253401) (lf 12483493912) (lf 1253401) (lf 1253401)) (lf 12685107373) (lf 8389369947) (lf 1153060608667254972)) (node (node (lf 8117414157133615939732) (lf 136353669906516) (lf 8117414157133615939732) (lf 8117414157133615939732)) (lf 15235326147) (lf 130307766132963) (lf 3490073)) (node (lf 6789194545579406164104) (lf 15906480331) (lf 13429788193594314358860) (lf 3490133))) (node (node (node (lf 663569) (lf 17046741118) (lf 663569) (lf 663569)) (lf 1515577) (lf 14966907031) (lf 2039929)) (node (node (lf 119307280507017) (lf 125355600674856) (lf 119307280507017) (lf 119307280507017)) (lf 1564735) (lf 139103053766869) (lf 140204578824383)) (node (node (lf 12819095703) (lf 138553901154406) (lf 12819095703) (lf 12819095703)) (lf 125908377247941) (lf 1612353545167495238) (lf 3260721)) (node (lf 12819226791) (lf 7449731143) (lf 8523751535) (lf 3457381)))) (node (node (node (node (lf 1613957) (lf 3539313) (lf 1613957) (lf 1613957)) (lf 12148170899) (lf 7583965261) (lf 9372026984762097385646)) (node (node (lf 86321931657363) (lf 11275477032) (lf 86321931657363) (lf 86321931657363)) (lf 136901614297241) (lf 16711884953) (lf 8523833435)) (node (node (lf 120407060603027) (lf 119858981978166) (lf 120407060603027) (lf 120407060603027)) (lf 140200551833759) (lf 17114587355) (lf 3350935)) (node (lf 100617059377319) (lf 44535120437257) (lf 132506789404901) (lf 3350935))) (node (node (node (lf 1286289) (lf 3391869) (lf 1286289) (lf 1286289)) (lf 99517816152213) (lf 14698569923) (lf 132507057856689)) (node (node (lf 30238650343447) (lf 15436226662) (lf 30238650343447) (lf 30238650343447)) (lf 855787295844221082) (lf 138003542139035) (lf 141304224768221)) (node (node (lf 6241361941) (lf 14227767368) (lf 6241361941) (lf 6241361941)) (lf 17248493745) (lf 1585318751787155488) (lf 3162383)) (node (lf 101716168335525) (lf 1679437) (lf 1630370142700273738) (lf 3195211))) (node (node (node (lf 1695889) (lf 11275378728) (lf 1695889) (lf 1695889)) (lf 105015777091751) (lf 121510330671253) (lf 2056403)) (node (node (lf 31338296188949) (lf 125354526933016) (lf 31338296188949) (lf 31338296188949)) (lf 103916399665309) (lf 51133398294557) (lf 14093884496544902529086)) (node (node (lf 6375612447) (lf 126458467762266) (lf 6375612447) (lf 6375612447)) (lf 15235375299) (lf 130307497681061) (lf 3178785)) (node (lf 8560118009301034123400) (lf 14832738501) (lf 139104396091597) (lf 3342685))) (node (node (node (lf 1712273) (lf 11275395112) (lf 1712273) (lf 1712273)) (lf 31339772715033) (lf 118761350283414) (lf 1693419988264353848)) (node (node (lf 119307817394325) (lf 138549740404776) (lf 119307817394325) (lf 119307817394325)) (lf 174830805049374) (lf 139103053717709) (lf 1153061709118554302)) (node (node (lf 1318945) (lf 139654083887216) (lf 1318945) (lf 1318945)) (lf 8412670172895966150788) (lf 1612353545167495238) (lf 3424565)) (node (lf 1450033) (lf 14966989007) (lf 69826572574799) (lf 3408231)))) (node (node (node (node (lf 1630343) (lf 3473779) (lf 1630343) (lf 1630343)) (lf 837769598330101906) (lf 114912791199888) (lf 1657386792662171728)) (node (node (lf 117108525670547) (lf 12215001142) (lf 117108525670547) (lf 117108525670547)) (lf 101716973658265) (lf 52233044189267) (lf 16980598971)) (node (node (lf 120409073901723) (lf 136351656640566) (lf 120409073901723) (lf 120409073901723)) (lf 12819341473) (lf 17114587343) (lf 3514795)) (node (lf 819750800968704134) (lf 12101460473106039078920) (lf 132506789404841) (lf 3227973))) (node (node (node (lf 1417349) (lf 3506557) (lf 1417349) (lf 1417349)) (lf 6936804533563976614036) (lf 51132995625029) (lf 141303419314353)) (node (node (lf 10268893331) (lf 16644186232) (lf 10268893331) (lf 10268893331)) (lf 1126003273486450842) (lf 8191345281055680184474) (lf 141304224653533)) (node (node (lf 12684861595) (lf 16107044936) (lf 12684861595) (lf 12684861595)) (lf 1153025970829459632) (lf 15504007363) (lf 3293455)) (node (lf 128105521160359) (lf 6241787981) (lf 7584194637) (lf 3195219))) (node (node (node (lf 1433759) (lf 1089608) (lf 1433759) (lf 1433759)) (lf 105015642841239) (lf 972894631594852500) (lf 1728691)) (node (node (lf 84628054252200188107210760) (lf 138548666662936) (lf 84628054252200188107210760) (lf 84628054252200188107210760)) (lf 12685058221) (lf 8389369941) (lf 115457101795695841518534718)) (node (node (lf 6375858207) (lf 139652607492186) (lf 6375858207) (lf 6375858207)) (lf 55530505183301) (lf 128108474179749) (lf 3375401)) (node (lf 15906250925) (lf 1695823) (lf 1135039063399366860) (lf 3408225))) (node (node (node (lf 14161191059) (lf 1105992) (lf 14161191059) (lf 14161191059)) (lf 66524279119913) (lf 5973385289) (lf 136904835801273)) (node (node (lf 6789122479188201341064) (lf 12080185396) (lf 6789122479188201341064) (lf 6789122479188201341064)) (lf 17114325179) (lf 1135028616763703452) (lf 141304359002361)) (node (lf 10805829789) (lf 179225630408775) (lf 131407277777095) (lf 3359031)) (node (lf 11879702701) (lf 16040714443) (lf 69826438291535) (lf 3359083))))) (node (node (node (node (node (lf 1204359) (lf 3285391) (lf 1204359) (lf 1204359)) (lf 11879686313) (lf 1712209) (lf 140203907735727)) (node (node (lf 7748434236364146507923) (lf 16107233392) (lf 7748434236364146507923) (lf 7748434236364146507923)) (lf 101717107974297) (lf 66526426865689) (lf 1153058409375531192)) (node (node (lf 7969822190145161560200) (lf 131953475846196) (lf 7969822190145161560200) (lf 7969822190145161560200)) (lf 17114325151) (lf 8523604059) (lf 17249067249)) (node (lf 125905692598437) (lf 15503843527) (lf 127008828350631) (lf 3178813))) (node (node (node (lf 6198790635083801870468) (lf 3424633) (lf 6198790635083801870468) (lf 6198790635083801870468)) (lf 169328549208084) (lf 1745107) (lf 1657386792527724592)) (node (node (lf 117110136348821) (lf 14227767313) (lf 117110136348821) (lf 117110136348821)) (lf 16711622809) (lf 122610379350227) (lf 2072701)) (node (node (lf 1286173) (lf 14631256154) (lf 1286173) (lf 1286173)) (lf 12819243169) (lf 6376071249) (lf 3227913)) (node (lf 1384489) (lf 113813212455107) (lf 136905372803241) (lf 3375433))) (node (node (node (lf 918828892453732484) (lf 3441023) (lf 918828892453732484) (lf 918828892453732484)) (lf 846777897163456660) (lf 12544200349672429617172) (lf 9445818464106941382832)) (node (node (lf 12282159251) (lf 92369177608216) (lf 12282159251) (lf 12282159251)) (lf 173731159187508) (lf 1810525) (lf 1153060609606910140)) (node (node (lf 12684861589) (lf 125358553464916) (lf 12684861589) (lf 12684861589)) (lf 13356277955) (lf 195720318328900) (lf 3408153)) (node (lf 128105521160357) (lf 14027432139) (lf 62129722662989) (lf 3391829))) (node (node (node (lf 139273) (lf 16107217008) (lf 139273) (lf 139273)) (lf 828762948696850582) (lf 14967054487) (lf 8523800679)) (node (node (lf 119307280507029) (lf 11274879016) (lf 119307280507029) (lf 119307280507029)) (lf 139100905971885) (lf 68725718556701) (lf 141304358887615)) (node (node (lf 10671579287) (lf 139653278580836) (lf 10671579287) (lf 10671579287)) (lf 117111747289283) (lf 1062975421309026468) (lf 3522857)) (node (lf 11879702695) (lf 6375989323) (lf 9298240007367613317292) (lf 3375461)))) (node (node (node (node (lf 1122437) (lf 3457393) (lf 1122437) (lf 1122437)) (lf 8855234388183685070992) (lf 7583965263) (lf 1144046262788341934)) (node (node (lf 46732801155093) (lf 10200743953) (lf 46732801155093) (lf 46732801155093)) (lf 16711622839) (lf 66526426767385) (lf 1024123)) (node (node (lf 87421711769747) (lf 12483739702) (lf 87421711769747) (lf 87421711769747)) (lf 140200551866543) (lf 69825364451407) (lf 17249018097)) (node (lf 1026915284316102788) (lf 40136939708425) (lf 1044962122311188646) (lf 3211583))) (node (node (node (lf 630801) (lf 3187075) (lf 630801) (lf 630801)) (lf 101716973740197) (lf 1794259) (lf 141303419363561)) (node (node (lf 7822230220957683957892) (lf 15301640209) (lf 7822230220957683957892) (lf 7822230220957683957892)) (lf 103916399648923) (lf 121510733439131) (lf 1711436586065559612)) (node (node (lf 4093911069) (lf 16644522104) (lf 4093911069) (lf 4093911069)) (lf 17248526521) (lf 1585318752055656528) (lf 3260685)) (node (lf 1333096279248805896) (lf 113263389532354) (lf 1117024664621465768) (lf 3490121))) (node (node (node (lf 148439304486928) (lf 1089553) (lf 148439304486928) (lf 148439304486928)) (lf 1396180759429439510) (lf 121510599237829) (lf 1007699)) (node (node (lf 13745439023113) (lf 10201137176) (lf 13745439023113) (lf 13745439023113)) (lf 12685107357) (lf 6241869853) (lf 2089087)) (node (node (lf 1302559) (lf 138552693194836) (lf 1302559) (lf 1302559)) (lf 13624729795) (lf 128108474425541) (lf 3522841)) (node (lf 8560118009301034123428) (lf 14027432133) (lf 139104396091621) (lf 3539285))) (node (node (node (lf 1187977) (lf 1105937) (lf 1187977) (lf 1187977)) (lf 31339772813353) (lf 122060287918278) (lf 206716307161176)) (node (node (lf 119309428007063) (lf 126455112319016) (lf 119309428007063) (lf 119309428007063)) (lf 69823216672799) (lf 121510733455517) (lf 140204578693311)) (node (node (lf 14966579351) (lf 139653412798566) (lf 14966579351) (lf 14966579351)) (lf 954875284410613892) (lf 196820501119079) (lf 3309873)) (node (lf 16040452263) (lf 7449862223) (lf 7584211023) (lf 3506533)))) (node (node (node (node (lf 1122439) (lf 3359091) (lf 1122439) (lf 1122439)) (lf 12550856883) (lf 7583965257) (lf 1144045712428351662)) (node (node (lf 99516071190675) (lf 12080021521) (lf 99516071190675) (lf 99516071190675)) (lf 12416622761) (lf 136903762026649) (lf 1007707)) (node (node (lf 120409073885339) (lf 125356540198966) (lf 120409073885339) (lf 120409073885339)) (lf 9371806279240076607646) (lf 14967070879) (lf 3416479)) (node (lf 127005338443943) (lf 12101460473106039095364) (lf 136904835916005) (lf 3547567))) (node (node (node (lf 1417361) (lf 3416479) (lf 1417361) (lf 1417361)) (lf 103916265447589) (lf 14698569875) (lf 141303419347153)) (node (node (lf 152834129723415) (lf 16107044881) (lf 152834129723415) (lf 152834129723415)) (lf 1126004373065261234) (lf 138003676356811) (lf 141304224768189)) (node (node (lf 6241624093) (lf 14630469704) (lf 6241624093) (lf 6241624093)) (lf 17248493729) (lf 1585317652275527712) (lf 3211535)) (node (lf 92919941079177) (lf 5167996997) (lf 1941613) (lf 3342667))) (node (node (node (lf 1302663) (lf 12080685108) (lf 1302663) (lf 1302663)) (lf 105015777091735) (lf 990910679573217476) (lf 2056371)) (node (node (lf 31338296188937) (lf 126454038577176) (lf 31338296188937) (lf 31338296188937)) (lf 139100906021045) (lf 68725718605901) (lf 14093884496544902398014)) (node (node (lf 4228112411) (lf 131956025983066) (lf 4228112411) (lf 4228112411)) (lf 8338874188302428700867) (lf 125909316706469) (lf 3211553)) (node (lf 8560118009301034107016) (lf 15906480325) (lf 139104396091565) (lf 3277151))) (node (node (node (lf 10134659219) (lf 12080701492) (lf 10134659219) (lf 10134659219)) (lf 66524279136297) (lf 122060287819926) (lf 206716306915384)) (node (node (lf 119307280490633) (lf 139649252048936) (lf 119307280490633) (lf 119307280490633)) (lf 12819325111) (lf 139103053717661) (lf 1153061709118423230)) (node (node (lf 2214846489) (lf 138555109113976) (lf 2214846489) (lf 2214846489)) (lf 1026937276964839556) (lf 131407277777123) (lf 3473717)) (node (lf 167129056083984) (lf 16040730831) (lf 8523735143) (lf 3424615)))) (node (node (node (node (lf 1122313) (lf 3506547) (lf 1122313) (lf 1122313)) (lf 1482805) (lf 131955422757008) (lf 1657386792662171696)) (node (node (lf 117110136283283) (lf 1523729) (lf 117110136283283) (lf 117110136283283)) (lf 136901614280873) (lf 52232909905995) (lf 17114816731)) (node (node (lf 120409073868947) (lf 138550679928886) (lf 120409073868947) (lf 120409073868947)) (lf 17248542909) (lf 17114587295) (lf 3547567)) (node (lf 1035923583082487942) (lf 1663051) (lf 136904835915945) (lf 3342661))) (node (node (node (lf 1679493) (lf 3539325) (lf 1679493) (lf 1679493)) (lf 846777897163571364) (lf 46734814781461) (lf 9445818464107210014928)) (node (node (lf 100615985504407) (lf 16912449553) (lf 100615985504407) (lf 100615985504407)) (lf 1126004372998078618) (lf 9224371956933029675162) (lf 141304224653501)) (node (node (lf 14832345243) (lf 16643981384) (lf 14832345243) (lf 14832345243)) (lf 1153025970829459616) (lf 126459139875010) (lf 3326223)) (node (lf 128104447402121) (lf 7315529805) (lf 8389501029) (lf 3227987))) (node (node (node (lf 1695903) (lf 14228168788) (lf 1695903) (lf 1695903)) (lf 100617327796375) (lf 990909030104334484) (lf 137454121795762)) (node (node (lf 84628054252200188107194376) (lf 139648178307096) (lf 84628054252200188107194376) (lf 84628054252200188107194376)) (lf 12685058205) (lf 6241820701) (lf 141304358985967)) (node (node (lf 10805829787) (lf 126459138850916) (lf 10805829787) (lf 10805829787)) (lf 55531042054213) (lf 130307497435301) (lf 3408169)) (node (lf 12684992677) (lf 5436465223) (lf 1135039063399366828) (lf 3440993))) (node (node (node (lf 10403111059) (lf 14228185172) (lf 10403111059) (lf 10403111059)) (lf 66524279119897) (lf 8120901717) (lf 140754200363224)) (node (node (lf 7969714099905612644488) (lf 116560312827956) (lf 7969714099905612644488) (lf 7969714099905612644488)) (lf 12819292335) (lf 1135028616763637916) (lf 141304359002353)) (node (lf 10805829785) (lf 179227241070663) (lf 131407277777063) (lf 3408183)) (node (lf 132503030849709) (lf 14966972615) (lf 140203907735783) (lf 3391851))))) (node (node (node (node (node (lf 1597575) (lf 3375473) (lf 1597575) (lf 1597575)) (lf 132503030833321) (lf 5436465229) (lf 140203773452495)) (node (node (lf 1220629) (lf 16644104312) (lf 1220629) (lf 1220629)) (lf 136901614297269) (lf 8120901705) (lf 1153058409375531192)) (node (node (lf 1269787) (lf 136351522422836) (lf 1269787) (lf 1269787)) (lf 105015911309487) (lf 6376087583) (lf 141304224751857)) (node (lf 125906229469349) (lf 1035941177349128326) (lf 131407143297191) (lf 3277117))) (node (node (node (lf 684626317392527492) (lf 3449251) (lf 684626317392527492) (lf 684626317392527492)) (lf 169328817643540) (lf 14698586323) (lf 132507192107241)) (node (node (lf 6641530511650192507012) (lf 14228267092) (lf 6641530511650192507012) (lf 6641530511650192507012)) (lf 136901614182553) (lf 122610379350219) (lf 68726792364093)) (node (node (lf 1946378261) (lf 15302344804) (lf 1946378261) (lf 1946378261)) (lf 17248542897) (lf 6376005665) (lf 3178765)) (node (lf 162731479400489) (lf 120410416455883) (lf 1117024664621465828) (lf 3408201))) (node (node (node (lf 253969) (lf 3473791) (lf 253969) (lf 253969)) (lf 1499191) (lf 119311307530437) (lf 9445818463007429755056)) (node (node (lf 12282224791) (lf 98966247473176) (lf 12282224791) (lf 12282224791)) (lf 173731159187484) (lf 6241869909) (lf 1153060609606779068)) (node (node (lf 14832345237) (lf 126458065109076) (lf 14832345237) (lf 14832345237)) (lf 13624713411) (lf 23891583044) (lf 3424537)) (node (lf 128104447385737) (lf 13758980293) (lf 68727060930637) (lf 3424597))) (node (node (node (lf 270353) (lf 16644087928) (lf 270353) (lf 270353)) (lf 855785096552431766) (lf 14564253847) (lf 8523800631)) (node (node (lf 101715631349911) (lf 116559507521576) (lf 101715631349911) (lf 101715631349911)) (lf 139100905971869) (lf 105181121517887267174711324) (lf 141304358756543)) (node (node (lf 12819095707) (lf 131956831289446) (lf 12819095707) (lf 12819095707)) (lf 125907840311491) (lf 1062977070777794724) (lf 3178801)) (node (lf 12819243183) (lf 7449731147) (lf 1957999) (lf 3391845)))) (node (node (node (node (lf 1220741) (lf 3482023) (lf 1220741) (lf 1220741)) (lf 12282405043) (lf 5436448841) (lf 1080995317645164718)) (node (node (lf 46732801187861) (lf 10201735192) (lf 46732801187861) (lf 46732801187861)) (lf 101717107875993) (lf 16711885013) (lf 8389615707)) (node (node (lf 120407194837147) (lf 12214403126) (lf 120407194837147) (lf 120407194837147)) (lf 140200551866527) (lf 12913288357382577569822) (lf 1157564759124410608)) (node (lf 1026919682362613892) (lf 48933703852103) (lf 1071984270166769830) (lf 3277119))) (node (node (node (lf 630813) (lf 3219847) (lf 630813) (lf 630813)) (lf 103915996995749) (lf 1728707) (lf 132507192074417)) (node (node (lf 7822230220957885309060) (lf 15302008932) (lf 7822230220957885309060) (lf 7822230220957885309060)) (lf 105015911276699) (lf 138003542139083) (lf 1711436585126035516)) (node (node (lf 6241394717) (lf 16912957564) (lf 6241394717) (lf 6241394717)) (lf 17248526513) (lf 1585318752055656480) (lf 3293453)) (node (lf 1333096279248805896) (lf 119860593524939) (lf 1117024664621449384) (lf 3539273))) (node (node (node (lf 1302673) (lf 1187973) (lf 1302673) (lf 1302673)) (lf 105015777091763) (lf 121510599237781) (lf 203417839386706)) (node (node (lf 18143619768329) (lf 116558433779736) (lf 18143619768329) (lf 18143619768329)) (lf 16980091067) (lf 51133398294605) (lf 69826438225983)) (node (node (lf 2214846491) (lf 139652204838996) (lf 2214846491) (lf 2214846491)) (lf 15235342531) (lf 128108474425509) (lf 3162395)) (node (lf 8560081976655523119240) (lf 14832771277) (lf 132507057823949) (lf 3359067))) (node (node (node (lf 1319057) (lf 1187975) (lf 1319057) (lf 1319057)) (lf 31339772813337) (lf 999917878626533526) (lf 206716307161144)) (node (node (lf 88520954912905) (lf 131952670539816) (lf 88520954912905) (lf 88520954912905)) (lf 174826577117214) (lf 139103053766861) (lf 140203773386943)) (node (node (lf 14966841503) (lf 136355548954736) (lf 14966841503) (lf 14966841503)) (lf 1026932878448541828) (lf 196820501061702) (lf 3375413)) (node (lf 16040583343) (lf 14027448523) (lf 69826572574823) (lf 3539301)))) (node (node (node (node (lf 1237127) (lf 3391859) (lf 1237127) (lf 1237127)) (lf 12282388627) (lf 101553901283135817486237712) (lf 1974385)) (node (node (lf 117108257235091) (lf 12080783412) (lf 117108257235091) (lf 117108257235091)) (lf 12416622745) (lf 136354006204568) (lf 17114833147)) (node (node (lf 102815008776339) (lf 126456051843126) (lf 102815008776339) (lf 102815008776339)) (lf 12819341497) (lf 140202699612367) (lf 3449251)) (node (lf 127005875314855) (lf 12101460469257547055112) (lf 128108608659625) (lf 3178821))) (node (node (node (lf 1679505) (lf 3441021) (lf 1679505) (lf 1679505)) (lf 101716973625493) (lf 1744981) (lf 141303419347121)) (node (node (lf 152835740385303) (lf 16107315312) (lf 152835740385303) (lf 152835740385303)) (lf 9224227824150620029082) (lf 122610245001371) (lf 139105067180253)) (node (node (lf 10805813403) (lf 15301640264) (lf 10805813403) (lf 10805813403)) (lf 17248428193) (lf 15504023779) (lf 3244303)) (node (lf 128104447402149) (lf 6241755211) (lf 7584194661) (lf 3178833))) (node (node (node (lf 1433735) (lf 12214902838) (lf 1433735) (lf 1433735)) (lf 101717107859607) (lf 8117540287063797563540) (lf 1859795)) (node (node (lf 84628054144109948558278664) (lf 131951596797976) (lf 84628054144109948558278664) (lf 84628054144109948558278664)) (lf 139100906021037) (lf 68725718605853) (lf 14093884496544365527102)) (node (node (lf 4228112407) (lf 136354072559706) (lf 4228112407) (lf 4228112407)) (lf 1613893) (lf 130307766132933) (lf 3277089)) (node (lf 11879686309) (lf 15906611405) (lf 139104127590605) (lf 3318163))) (node (node (node (lf 10403094675) (lf 12214919222) (lf 10403094675) (lf 10403094675)) (lf 66524279136281) (lf 122059885166742) (lf 141303956185305)) (node (node (lf 119309428007061) (lf 100067638165556) (lf 119309428007061) (lf 119309428007061)) (lf 12819325103) (lf 1135028616763703500) (lf 1153061708313116862)) (node (node (lf 2214830105) (lf 139654620758136) (lf 2214830105) (lf 2214830105)) (lf 1630279) (lf 128108608643271) (lf 3506485)) (node (lf 167133284016144) (lf 13893198023) (lf 7449927759) (lf 3457383)))) (node (node (node (node (lf 40134926082057) (lf 3252619) (lf 40134926082057) (lf 40134926082057)) (lf 1387141674337476628) (lf 1728595) (lf 13577312605488510795824)) (node (node (lf 99516339658901) (lf 1523857) (lf 99516339658901) (lf 99516339658901)) (lf 136901614280857) (lf 104576584825608357357961290) (lf 17114816699)) (node (node (lf 837756402579759250) (lf 139650191573046) (lf 837756402579759250) (lf 837756402579759250)) (lf 12819308721) (lf 1144036915530023070) (lf 3383707)) (node (lf 1035927981128999046) (lf 6107537483) (lf 136905372803301) (lf 3211591))) (node (node (node (lf 1417373) (lf 3359103) (lf 1417373) (lf 1417373)) (lf 846777897163571348) (lf 12544200349672429731908) (lf 9445818464107210014896)) (node (node (lf 10671562903) (lf 16912621692) (lf 10671562903) (lf 10671562903)) (lf 1548349) (lf 9224371956933029609626) (lf 141304224522429)) (node (node (lf 10805813397) (lf 16912449608) (lf 10805813397) (lf 10805813397)) (lf 1153025970829394080) (lf 1876069) (lf 3227925)) (node (lf 101716705222821) (lf 6241755205) (lf 7315693645) (lf 3277139))) (node (node (node (lf 1695919) (lf 14630821978) (lf 1695919) (lf 1695919)) (lf 105015642742935) (lf 990910679573102740) (lf 8523817079)) (node (node (lf 88520954929301) (lf 98967321215016) (lf 88520954929301) (lf 88520954929301)) (lf 16980091061) (lf 8389369933) (lf 141304358985951)) (node (node (lf 10805829783) (lf 131956697071716) (lf 10805829783) (lf 10805829783)) (lf 55531042086981) (lf 1062977070778040516) (lf 3424553)) (node (lf 15906218149) (lf 6376005711) (lf 1080994217999302828) (lf 3473761))) (node (node (node (lf 12013723795) (lf 14630838362) (lf 12013723795) (lf 12013723795)) (lf 66524279021593) (lf 5973385241) (lf 140754200363192)) (node (node (lf 7969822190145161576596) (lf 119858847760436) (lf 7969822190145161576596) (lf 7969822190145161576596)) (lf 12819292319) (lf 1135028616360984732) (lf 17249067261)) (node (lf 10805813401) (lf 13893165251) (lf 128108608413863) (lf 3424567)) (node (lf 11879702697) (lf 16040714439) (lf 132507192058063) (lf 3441003))))))
set_option maxRecDepth 524288 in
private def p2477710 : Prog := (q (q (q (q (q (q (ReplayFast.packedGroup 6 0x2e96038806f04d609c419c82f511352e8e41b87170ee6088a5d0c5b9131b26344124b9f85f60cfa5cec50900992e6e0e9819711352e660468440972f0d742a0499193221ca25cac27d0ce12e4e25c88aa97230bac15a4b8f948a15025c6c6731717208c5c4c715170f1f9c2a14b858b7a150a5c1c66d10422e0638f8b7f902a193a5becb7511352dde5bb882a96f716d42dc8b798c8e22da5bbca4b08812dd6180834096e70bec44f4b71933a19ca5b7c08d04452db62a08b6b931a1fa25b4c35d16cf1504521843e96cb2d845b1ca350a852d86046827904490dce1a383c706e52d7e21384bc94fb1c2c5ae8a530ba629f25aec6c70d8a13d456b4b5b80fe03225acc28916af065c0e94a5385c6294a5aac3d1079a157a5a9c28904c12d4637886f5060a277a58bc385162d2d3e1e9836c969b10bc1c18b4b0b1211dc30085ff018e01825a5c3830b121634300819a96930f4c1b94b478c0219125a2c017003611da59fcb3b0bae176459f4b438a6e158a5a0cb3b0baa174c59fc9af008a2cf617186c696771b0c36282e1135d2ce613c8b37803e037259ac48f129d2cce34b869912ee14144ab4b31885a130c25c847700fa13c408f4b2f82be05ac19f49af89e226ba596c37f06a92cae1fd83ef0c892ca618186050ded2c9e18086970de92c9616f823e94db124453649e78c02279a556c14307ae2ab2591c20b06752c864e7866c963f08140ea4b1d908a2c6e553866c9633203c3d54b178bfe162258ac5b50abd2c4e51d8822962307740224b0f853e1a02586c29f0cfd2c2e51d844496131aa4583ca2d10612c164da86d0960727e43f24b01809a0bbc3c7c739100a1e3a57fc1870b42158257ec11d01092bee20f8476956f0f7c55b4af9852a2a6252ec29514b92bde10882c904791cf614a820b06711c4e02687130e792bd620a853295e71fc442087a495e304742614aef95620e6a576c7c5106a1f6a575cabf0f512ba61a2838695cf19942fd86d095cb10541cd4ae3850e1a0a570c11d05792b7e2e780448ecb0b7c363471d8e3a1d923afc8270ebd2b4e51687e4845308a456986ac95bb29144fb4adb8a121b6256cc2df04792b5e2e98aac95ab0c045304ad393161dca568c98b0f8d2b3e2f7856a952b0bd454a4acd832e162a550c21506162a82565caaf0eb92b2628d8ac78c0e1bc2562c6d1158728b43ec4a578de6295c37a4ac183d6018255fc7170fb926d64da883e957b166433e4abb850e1a0255cc5090a662ade1f086d08f0b1e141634ab585321a02559c8350ee12ac63d38aaf906a1f9a556c5d500892aae4cf875a955320ac3a5c7e30e9515ce2fa8572954f1c5c412474f905a1d3a552c6630ce12a8e36a83ed0da52a8634f82b68ea320bc3a84a9f842a0b3c15b4a1194220e6a54ec3a506a92a6e2f986d09533082c1a04a9785aa0ada54ac21504c52a4e11c85649523271c2b74a8f86d60112546c20f050e098a545c77503561d8638c876095131dbc4208814950f0d9422a4a858bb20112541c59d15030a8c33f4a7f8bfa1bca53ec4f30d8529ee3568a79904629de41a883294eb123c3414a73891e1a02538c5950d0529be14c867e94db10942394a6b8d3e0bec4cb4a698d3212f2533c7150fe5299628286d494c714042384a61841e0a041314a1d943a1d8252fc51508ed2976105834294b71c743bc4a598546082c0e94a578a3a18140304a558b9a191a529c2e1008929464118a4f906a1dc41124a4d841e0a0c1324a4b8e361f2a524c7090d01291e1bb8472948b110c521c7eb101e1f22520c225147f1f2c3f18776947b1e9c51dc8350f8928e651687a4946f0a743414a35937e1dd2519c5ef0cea28c63698a2f904228b6420883e945715ac4fc882094532094413880a944f144c23b4a2589961ab2511c8290ce928861bc856a943f1eac50ec80f1051286e10b800a94331c2450bc28d0cfd2856140826494271bfc3614a1194161d8a507c5950cf92836415839714171c6c3d64a098532281e386867e940b1cdc3d0c81f0f41280e14089fe940317f432249cd939a1dc24ffc2df068527f6107828704c927ee34b86ff05be1b124fcc8410fe127de1ae854693eb171c01849f386d6114412182dd05b601124f8c6950842193a4ebc3c913ad27be212848f08e11ec63d8882d0f2d27b62b1856107aa174402249eb8ac615841ea836c93bf0ffc4ef49e98c120ffc03049e78bfe01824f2c65f0da5278e2de85b28ff721043fd49e187f6277e0f7806093bb1c0437849db8a72002a4ecc9b10971275e1e586c293ab196c15684bc93a70c3c186806093a3180c37e86f0939f1f9c4e6c8351045272e124856d13931e044e3c80f0fed2716187851d0df1270e04382249383047425e49bf8e321faa4dec43f137711e423649b98a32145c03049b78e2a1f1422049b58e3e1f0a4d9c5650abe168c0c549b1886a10cc00549af89de01124d6c219001526ae39a89a980621c463888728934f17a42b649a590461c543b88220934709244d0c821133f21043bd499d9042266e38f87f10ad9266628984b8932f084416482b6932b19644c0499387560d524c8c711131f1cd4026498d8d52262e38b883693130ddc2b74987885e10c40054985818211ca4c1c6610cdd26060cb858c92ff084c119800b06d2116a4bec0a308b525ee08f80010089) (ReplayFast.packedGroup 6 0x1054243852c8e371094029886f0066213c37d848f0d0219f438d8893054e168c14e82910b3a1eb42398ae9070e116c00480a68f5b013c4378037109e0324004807506de116a38dc6fb091e1a0413588b7084a228c20a828d054a226c4478489003e06ac3ad87630e3e1c6c3bd87ad049a0e64523c0b1148d327637d848f0cfa1a0413588b7084a00cc42785951146105455a82a5112e223c244801f193a1dc438a87a707360e641ab837708b611cc03a80a6993b1a5c01b803504420afc2ef86c4986f021c61b4c9b8b6e189264cc5e90c45325e04e8242992b084415a4c93818229b2648c4871145323e4ce866e991b26743364c8b8bfa322618086f2990f2e2c3374c85891e320e1468680986f0d5c22d425598721972127c05310de095412784730cba2f8e1a7838694ab00dc289803309fa1bf434b8c370a2600cc01b84fd0dfa01c403786ef17c51f1601b80330f8a144c27c47c59882229c28087c514aa22da640c493111d2ea62498b0e94ab230c52a8b6580e601c432f86670cca22ec44d88b30e0e166433e867f0c8e306c24982870b6a1734449888f112e2d944574a5591861a4452a86d10bce17d44598c77117631d441187150fce31f42c98ba9115d31f603980710c8a1aec3204c7780e601c43838b798b32191252ac07300e220fc38f87e5104231d445d870716f222bc2cf8a5496f301cc038805300a22de42cc88a30c2a0d7463e864296f32de433e8bc70a911f1601b803309f212a421688c31882229c28084c518ee226c3e288a298ff208463dc71f107e30663488c188f8b11ec63987d90fb61c7c38a883f0f8a31ec63f88ba98f7197c63d4c7f8d2217ac368864b0cca10fc459835706ba22bc29b85950cba306c5a1820f187d31de46188a70a021a4463b4c7d8b6a1502502ca05009931de3338c771176228c63dc47d18e631e655f866c98ef199c038806f114631cc3ec871f107e1b54175870917c531d623e866c98e711ec20a852c94cf193c2b68a67102d31c64cd87c298df0924636c84518d7209c3bf4c698eba06aa633c6d718cb15b4631c84518c3209c3fa4c5f8442317651a89f698b702342208c5997021f0a62bc06f00da3156060828b0205314e242808d18a32ddc3394c4580de01b4135827d1889313e060888e989b01c40378051009e280c18a833e989719cc40ac8210e3e20544f84c4980e201bc13589fe988f12044514c45911e03040814c438066213c06080c50151280e038806f1405310601b803309fd30fe01a884f031530f644d8c3b842a227a61cc0090a7930de5b986f2986b1f6c2974c3390de213c29d800a98630afc1114c2f868230b617a889e98571b0419f4abf957e2092614c2bf0d59309e019884f00f602b2612c5b716f222da611c35d087d30865ff89f6983f179c3204c1d857e088260dc07100da0a445ab4c198bd61b4260bc4eb097130565698542981b150c5ffcb810fc92ff628086970bce1bc25ecc29104c92de62de8b790e0e22fa38ccbd9111e124c45d8bd9111e1244453808708f2228c1ae89f70fce1fac38a871910461f242218bfb8c9619b25ecc08708f22f645fe8bfb117e2ffc60688ba98270a7433f4c0d88f2123c5e388a70a92136c6064c1189b6303e24788a697ff2ffc4618c0b8cbe30265908542973701c4036826b04ee2e6a5ffc07100de150c3f38715104619b433a866304d6226c180833897f72fec37f8bfe980b2e2c33a4bff81962f645fd86970066213c60486c697f72f646058c0517f62ffc3634bfb806e00cc5fd4c0597b22ff4605808708f21a6436384c5089e229c60288bb178e1524606ca430889302e5ff8bd9019614fc01b80350066213c60288bb0e0e177c3648c09889e02bc054821300ee301e15d889e980b230c23c865f16422ff42a14c03875a12e25fec5bd0b6e22fc45b870b17f930061d684c297ff1a6c44f4bfd97b216d42de88bf006e00cc36286cb0d322fee22784f897b71a5c37e86c497b32f6c2de88bf179a2f625fcc6970dfa1b0a5eccbd911760afc0438479112e09f410fc21f0ee21c545fbc8230ce92fd634b86c297b72f6445d82bf010e2f6c44b827d16c6087a5edc2bf0a861fa438b883705be2f6a5ecc0cb010e11e402980370066213c2478bc7114e02bc0548231001201ec03b83ad17ea15243f587190f92110c2228421098a136c4558bd9117d2fd629f807300e216d42de85b7117e22dc3838647179e166435c8bf38a7a19725f8c6150c892fbe34f86f295cb0d74572498b93161fa25f6c287041e08f25f5c4150c352fa620a862497cf19843364be585d62f8e5d7833e97c30a041a14bdf898a11725eec35b0a812f6e45f8bd78d1a2f5a5ecc69909812f5e2de86aa97ab15bc4594bd38426002a5e8c5bf06be15025bcc07300e216d42db8b78979f01cc038805300a21c1c36186470c861a5c2cc8614979b0b5444f4bcb8422227a5e4c6fb0d852f1e24788a306ba229a5e2c69909712f0e34d82b4978309ac1264bbf8b6e15024d5c9ab009928060398071006e00d42fe8a01177b178c3204bbb853a07525bec07100de09c45be4bb98cc219ca5dbc8210e3e1fc45dac5f50ad9280603980710dfa28025d9c8230e2a1f9c5d44bb18bce15b25d7c2cf113d2eb64d2867297571c9c0184ba993ee228a5d3c08d04492e4e28085051725)) (q (ReplayFast.packedGroup 6 0x186c4058827104a343a699c05100a614dc3074d319a4a22dc2f388ab1a6234cc4614d358cda2c4c21f4d338cbe1a4c26285050da220fc42087d9193e228a698cd0d006e00cc12784f91a6222cc699855f0af6349a699cd0d0d2e00dc019824f09f2213c437836908921974238807f001534c60298d2500a215a43074d2f8b9a01cc03887071a5b167c3234d258b9a01cc0388d250b261c2c3234d258b9a179c686824f00e601c4028803300a600dc45986150dfa191c27c859f0b4222ec45188930cc2121c692889704f619cc695c829101e1fdc694c56b06ee349e212846c9a4b173416f8bda9a471fdc2b64d21803e06ba68fc537030e165c2b14d1d8c2a164c3234d1b80e201bc14c89fe9a33165c2af4c4984d62df462488968e6f1cdc0264817906a205c4f8498d931a19b268bca2b0cd9345665d8d1394f219b2093c127021534462c9855e940709dc13e889b1406225a686c8ab006600dc27c84fd1a1a123c45d47e18fc21f8c4248c1899ff198c67f4d0d9a1a33f44614d0f9a0219d2686c4791146197c282869318572c6c32f807300e201bc26287dd108a327c36886d5116e179c175870b1855342e32f807100de1c2c45b8c9f0fba1f8441387e3104a212433a86d504d60bac19c4c2b9856190a684c5f50da22114683c827104a2f9a682c5cd0c8533f667e889e9a072afc33a4d01996e33fe593889a973709fc5cd8892964f1bfc5934cfd8d2e093c17d8ce599ca1bd267dc841104219ca4d0c24b134219c267cc2d5057533de29a8cf58fc61f82679c04f10de028c04e80c88e2b1c544198cba99e30afc15d4cbb8d1a32ea5d0c68d174133be17d8ce499db002408e8c0093b7276c4574ceb882a228a672c7030e0a3392673c5b70a853396672869f056a22ec34f824f0df2339437f8ce699d302c41254ce78d3e00dc01984ff09fa22fc1088897042a226c138866310de213c4d6865b0cb222dc262805300a200dc01a860f0bc21a3415c8cd3096222bc1b4855f0af60d52672c69f049e1314029805110de00dc01a8033109e1afc45f8ce50cb2196c10a89ad04220ab437c889b112e1c1438188b7117613f4331827109860d1c30785e10d1a334c45785650abe165c0c54ce58d7e1a7c127803700661c1427f84fd084e33924d8c86f109e26c2672c6f90cba2b8402980511866183a671c6610ad9338610a830b19bf1a7c15a4cdd80de01b414f849518ad1c7e38f877b0499336e381807100de0c041468340995b01c403783390dce0d0a63dc88f01460a5c0824c2d90461c5441987c58d1a1aa23d6c68d0d591c6e10a82bc8e2f1c5440b864e849f1f1463d8717049e29cc45d424f98f630b444d8cad049e1c6c45f88c30f8a14042628cb70f591c5e63d8c2d195a093c38d88bf11861f1428084c504d61c5c3d688ba99b317bc3684cd78bce16d43214cd38cde170c4c647ad8d1601c403787ad0e3e20fc36a82eb067e0afc35688330e2a333e411866e8f5b208433747178d161094247867d0f5a11cc1bb8717115e167c2ca88b7116617bc3688bd598c615c238bc68b0e2e333c14c88968e2f20fc422871f0e2e20c43fa86a90b8622dc2cc8bd48f5b123c33e826b11361a2c21280b119a60a943d64cd593f220c2669c59f0b2a22dc45985ef0da2211438b877f04993346027886f01c601d40644ccf84d61a2c038806f0daa0bac19f82bf19871ab441e8a5b044131ee127871b195a14042628cc318f622ea666c61b199720fc664c841100d31ee38688b7118622fc3458cc70d5231ec4184cc78b7222da661c24f00a6013c28f84a90956330c191832d0572227a661c7c5185a226c65b824f0e3622fc65688c30a0213146618cc5992219c2661c68b00e201bc41088230e3e1c5441f88330daa1ab417582bf067132de037806d04d609c413b8897111e124462bc0a3020930b612788c30e3622fc3458cad0a021314038806f196e09ac62b8c2d048e22fc3458063106220cc38f8715107e1f6c36a852d0a5e2adc0a88b0099732c1c3564cb7996e32e445d8cad0cdd330658386d098af11e465c88bb18ae32fe245888e996f093c38d88bf11861a2c6568501098a014c027882110461c7c38a883f10661b5435682eb057e32da65ecc7f0cdd32ee2dc86a89973093c461871b195a1f1428084c5091e0a34340870d116e22fc345807100de306441f871f106230b635682bf185a0ce265bc89f042a147c25584a9056d32b6127871b11861f1428084c50c92197c33386651176226c459848f1146329c4478489195a32d62cc8cb38e1a19f2658c52f0d5a32be53b87da995b22fc45b84150a5a1f6c38a88330d52170c457859519570a343414ca780de01b40608a558526040a38dc7c500a6013c275851e849f1f1421284c500de01b443780370066213c28984fd14aa1c6c653889b049e223c24880c101fa025c2398103052622ec3308ca9916632761c1800a849f329c44d88b70a02093c45d848b1146327c3ee8717104a19d41358b74849f1a5c212805300a21bec24786810522224c64e824f0c1e1bca127c6fb0d021a5c1274b878e2a16d45c34ca78cc619a445d88b30df6123c64e867d0b3a224a38dca55116e00cc01b851309fa1f1428084c50e3622ec652cc7911452dd6038806f0dfe2dd2651c5e90ad531e62438c79193d32861758248993f) (ReplayFast.packedGroup 6 0x213c4378053006e0e0c2c08d8c98fb112434c89db116e10b41278d9308ee36641c18a1b0cba16062bb858118f936661bb8d3f1186112427588a70cbe22cc515c5f5145631d26c9cd3f13b622dc06280c1111e364c1bb8d990e1622cc22484eb114e11f4461865f0bea280c51586709b33112434c842d18660e0c50d865c9b27030422484eb0cd610b41278d7d892e11b269fc9db116e1124127869d1a7e13ac37e8d71114e1bc445985e70cc2267463a4d3f917e112434e89db116e10b4127804f006621bc0298037098a13fc6be8823105220d440788330fee34fc2f385fd116619842b5868d06ee1aa469384770b6a16f42268491115e33fc0648d890a7215942af8ca50b4230fa69fc24f08921a7469f86f09afb35f43318661113622cc2fe8d8186021be26bec66d0cde11e42458cb708e2223c615c0c11135276e224842d098a30ac23c89db09d6124445f888f1976345441b865f0cc6198441388c3113622cc3f488250d3a339c33a88af04fa14dc652889693b735f444d86630892310434c8c2b08f2185c216824f00a2013c02980371b02364c3368823104a20d441387e7108a365c46189db001233b41d68b310dfe1bc42c0860e93b7213c43789da9b2f17ac6cac6910da5364e32c84490d320bac44f8d91859e0ad26adc2eb00e201bc44f82cf067203b46ad4d818892310434c842d1b0219741278449085a11dc0588d7d1136198c62088a7185601c4037804f10de2d6c0768c75104221043bd889f0422225c138824b05d60b3c19c4ce5849e33926c7c187039536062248c410d3210b4127884f10de014c01b8d810706363632e89ad1802362e02780331b0b020408f4d819afa226c33188a718ea20a440787f711660ddc44d86630add35f61278449085a229c6208d811166198463a8823106a1f9c414880f0fee361434c8d7c9b13213c437800a9b0b22cc330884f10de361423b80c513b7339c4ed4d85931222ca6c0c44918821a64216824f00a600dc6c080c108ee0e0c6c28c009b0f287c1ca4a1b909e21bc50d4d85885a360c32e8c33023a227a6c1c04f0066085410b811e9b0330ac6bfc66b092d35f661d865c9af71a2c4c64d798a6e32926bbc0090706032423b4ca5841e197264ec5c3172d30ae224842d049e30ac45f8ca508e203044478c9d11661984262848b1a2935d65d08982993b32941278449085a11c4062846d109e21bc64e4d73803e224a682c84f10de2f4c32e4ca5985622fc2628ca499fb0bac1254ca591362e846524ca985420ce2652c6630cda19bc65b8c47114d30ae224842d049e11c467e88c3049e112421684eb114e32946158829101e1fdc427886f1a0a03142368377159e32a2682c89b19fa093c224842d09d6229c6528c2b104221043bd869900e201bc028804f109e21bc2368d7304d609dc138888f112e0b7c05d8339062a08446824d7391363586058824c9ab7013c4378d2981922d6c686c07d056d341632e834f001534060648cff801201f46004ca598ea30ae32f8cff11851126019803709f2093c6868449109e21bc01b842508da11c46158d05116530ae1278d0d098a22ac6ad8d61117630ac45b8ca51186109423683771a0219844c18829101e1fdc6514ca58a0a197c6524c2b9ac222ec6ad88ab049e34a46b888c30d26197c28288a3090e30aa6b8c6fd0bfa34ea695c6931add34a66958d289adf19b46b5ca2f0da134ae3858d5a9a17342c36a4d299ac222ec4598d5b1a1a22ac1278d29118634ec2f38d2a9ad30e1c004834f19f7086c32e4b7f99f62dfa695cd61117619846ad8d0d049e34ac680866e9a53198434985050bea1b4442288270fea34a26b1c5f50da135866ad84491a1a093c6b08d6311861a5c37a86810cfa34ec6b586271ad135ae34b86f51ad61a026b6c6690ad935ae34b8035006e177c6b4c3170d89358e6ad8d611a1a093c6b14d678bce31dc6b2c5f51165358e45585050d261a04135828d1136199c5f286d5108a209c3bf824b016227ba5f2c07100de2f926b0c7091ab5357e2828c189abb318c3684d5b806600dc27e4d59954e19d26abc6a91aab20dc6a9c8270fd2150a682c38306de34126a8ca790ce9353e4118835106635362de86a8889300cc01b844909f9352e00f81aa9a9306ac00f888e988b32dc622889a9a8f01f41594d4586ee0144027886f00a622cc1c385ef001215ac06487f5050e083c4138683108a168c369819d05d609826a1c5950b15350624686749a7f33bc44f4d39906a16d441986a8889311244514d0b945e19ba682c45b00ea002a224cd050dfe112468286bf115613146854d0f80fa11c2685c8c30d2622ec24385051a15341622488bb1a1e22ac12784c51a72341445b88a31a76230c2828c789a7b17ac6668c189a0b01cc0388d049a73197c69d88c28893343c455824f1a5e22dc34a84490b2a22cc2f487091a76230c3328d389a771a5c3784d398b2a22cc46185051a6f31943684d318c4625fe407880c8893343c686824f006a00cc427886f006e1a0c33e86b30d7613e469884491a6e14dc2c585610cba06cc4bf818a9a6f21bc0298ae908d934c643780530abe195c29b8539070e11b2692c4150729343e6868d251a1e22ec02880530c22183c37d8a0e9a1f349469988b70bce093c028803300a600dc69885b50c2213e44518487082a))) (q (q (ReplayFast.packedGroup 6 0x17f46b88abd0b321bcc28e84630b1e1f8e00c8ac08c4f1c046e486970fc6123c6eb82cf0c4d1f8e3f585b517b60b3c3bc47cb8f9627c43f1881c8fd737343808dc90d2e1fac6ec8dc11ba6005c00c830b17a53766302830d0de5374e4418dc08fd71c0434b86270ef211e424986c7098a1faa6e6c6970a3627423f5c9230fd60d7449047eb8a821fac40787c9087e1114210808d11a1220e441887b10fe21f46e988768c4f1c043bc8bdb0b9a16d434b86c7098a372433e86270de2144c6eb8dcd124d375e2128b5d1bab003c009845a9b9b150c3f5880f0f92248c49089251b7b11ec4bdc42118451de66e686050c06372434b87010ef225ec289842d09de1bd45a2806102ce05ac2618d0108ed25ee17087790d8213146ea8dcd0c0a180c10e8dc90d2e25ec28e8061109621ec43f818b14a629f41e9887d08f6108454488811b570d745214a898b3e159a4bdc7010d2e37243018605057e1bd45938317060a1a0433f8061091e167c43d887710e621f4440826d18bd1de638086971b92373430186050d4a19ac5fc81e10b9a174c3138dab0cfe19f4135849312f62a243bc88811b7925ee289842d0dea12f40b3813b12f5375638085a515012a2633586a51b5617f415f8dd50ef225744a888d30cd202344f88a890445375633586a51b561de448a4dcd9b921a5c38086f10de6146c28e8dcc9ba719a46e74dd1884a123c22c4dcf86ba27c42a089bf1035373634b830305c20b8c18c806110962b5c02286c31b970f3c3214dc9913e1c046e3c69708920b3c3634dc180c2274c6dd4dbd80c20c4c6ddc51d0de91de637e8bf90c4e19fc135867d0b6a0afc3bc835d1b6615023bcc47917f2174c15f86050c061a5c42d887b119a2b5c046813b044636ec3bc89350f2a108426387cd088136ae2fe86030c0a36ac34b8dbd17f236b46e086271b8b123c33e4dc1910e01842128dc108b9370e44380609b83015428e8ae90dea36fe0b584769ad335a423b4dbd90ba2fe456b82d9124536ee4dc8351897a12fc1a883ac9b7304ec2604db79106218c0054acb959606aa6dac82d0e6536ce51a82209b630d1c1d64daf8ad62c0c2a04dad801e051456b4dab8dfa1c044ba4da9801e004c22e4da785f61be2548ca91105136962f7856c9b47105c3db8d8b905a1ccc0264c498dfe31225bacb751135290e21f8a430a8d360e1858268947b28f421f4cff8df634ea65fc7f3106a20cc620c68d1a992f8e34586a89337266c3f247e9904e0d5c3f4854097a70854134486f909e21bc5e94bc78b860d74598c6a915a210fa3e3c8270f8d268610a865c8b03209c3f4444990de013c127844917c61a644d088bb085a2cc432e858108ee31042498c3b16b52cc612789a111761124216858108ee3104249888f08f22f8c27588a70d32013c019884f10de014c01b84c50cb233fc65f80c9015214e41a988af178e2cc265fc42d0d3211dc029803719fe36225e3cbc70a8e1fac40787c9088a023444b828705aa08fa2c0c9a111763104451847917c621bc0298377197e0d3c1c385810a6e22dc4578415178e16dc1ca8ce59562150265fc37717c6112434c842d049e213c437865d197e226c6c184c31b160abc4d6821119ca0e0c44b88b31186199c4d088bb1882124c447826f08922f8c27588a7011a230c2fa856b1b27293c3f94d8380a600dc680c34d075931064d088bb1882320c4d088bb0e122f8a3a3c8270e8d32fe6c18cbf143531061278449134222ec5f1842d188211c265fc34d0985310634c804f10de014c01b8709197d2f8e6208be2997f1a041528d009883268445d8033006e123c27f4be3997e31045f18d93113d368638186809b271124127842d08e2367c236807100de213c43789ad069a0d14261845b055a0abc668833897c7112465f824f085a11c46cf846d10de014c6c980bb0cba30cc5f14d9f8d42227a6c9c42d08e2013c4378053006e364c0644d9d8e1a2ad26c9c89f0d4233b26c6c6d31a8b1c544214cbf917e268445d8449085a093c0198037098a13fc24789ef08da123c653888f06ee336c14688c30d021a0c345870d116e35143328cbf11653516247828d0d021c3445b8cdb11861a2c3418ca7111e0ddc062842d1a8a32fe65f84891145351645b868b06ee22cc6c688af0b4635126c6c68b0b862b3c66a86a89a8b22dc019884f10de014c2d48ae908b635140534cbf8b2a167445188af112610542e1801f0d52276e1cc88370f53209c3d449a19a7e230c32f89a113b632fc6c6866c997f1124216824f197d363645f84c51a7e230c3458823106a20cc35682bf13b6112444f86a11ab7085417a82b4997f11e423880c1197d331603980710b6a191c2c98d9a93b7226c45f8033006e356c6c684ff1a7e230c32f89db198a112434588b7098a208c41a88330d52227c35085b5089210b46c98d9b8b7a22ba6ccc2eb19d1364e427886f0a6e164c32e855f06d226b26c6c89b1ab634fc461865f11662edc3374d5b806600dc65b84fe98fb209441388450bea2792515c09d047d27fe038806f13fd268622484eb114e11f434c8d3f1186276c45b842d049e01c40378c7d113628ac23684770162356c4d089ff84d609c444b870b13fd268632f89a08f071e543c14a2b9a7e276c45b8581118622cc1bb844909d6229c32f8a2a8b03112434c842d049e) (ReplayFast.packedGroup 6 0x39844a285a10c82101429985350d9e137c3538e630496088c06680209cc70d8c1cd4e618b9200c272fc4e11cbb0b043564e5b8d561aa41608e5789be00c25b3c2ed0a161b524c8ce07128a16f410882c90d161aa426589430d420ad22eec99113e90cce2ee877f12662d9c15088cf0d0a244414a88fd065a0ccc72b471193ca0bb43888e5913ea1c9c394882d105e1ccc3b4804d03ea102c3114e5981120b041114e578d9a252c2468663172a20a4407880d0c2e229c42e870f082a1a6c2f58d2b0c36250c2da85b7128a1b244d7818503c517762ee894e9a4704cc1114b678bba253c3bf894b0d0a244433189331a462d9a72ac8270feb1fd46f34e53904a209c41b8e4c9a47177430b877f0d4a1c3a5b3c94d0d360b3c24384150cda20a4412880f104e20343ee85eb0c36188c2da81f3067205cc29a84c50d911c46355861b1c1e0b0420887108e5f00c43eb872e9373196c15b45dd8efe252c34289110cc624cc37f894d090e19b4414880f101a177420a8b668bbb1a14488877f1296198c49984870cda209441387dd082a1a7c0d2887d114e1be42808c790a66132c0b98943137207fc69185dd03e139463468e4d8b721aaa5b3c5e716cd392e265894287a318fc1e886449c87381c47e4e0f83ea1872706c80d101e1f7a694c16306811dfe151877f1a522524702c5a50cfd34a6453885d1266390c3bf82a31a5225346f78d45128937de1bb846c9a8b10547254d298d360b3c36286c706760cf40ed83d7028601124d6c4930d011dfe72182a312661a1448887030e1a1c244a78949129a199c34584151c9a23f44c389ad092619dc467826f1bee1dfc4a349ad9c0a1a0c2ce8946930f1a844a18505099620fe6a28c188eff21f4453885d004e23f449984150efe0afc16682cb065e01140ea8191130e088429b87750cba203c4d6880d06ce2c5430d477f90fa229c42e80271266105434289110cce34a40f986231016201c41388410efe20fc36885010a0a250c21682b5135a0e0c7184d2983a6383419c81950cb2196c4d68d290706162423b81631c1d37de488893317a6199c6fb4e059c0a2514727c5a30d05381634585c30c36202c403882710821fd440c883f159e0ddc7024e4d8e12253438689490546381c4a28e4b8b86392630d8e479aa6202a721c2a3114e21742f38e431c8e25242d2820b0c7e0cec32282cd05960f440224e478bce2fbc722c5eb129d390e3818e418e1a253c71fc5eb1291382e705846c9c7b1a2c3554e3b8cc61fdc3374e058c9e38143684e398bce2fba3fbc829101e1fdc6b64e37899632ea71ac9471c6717d44a7471180621c443b44e319ac211da3cdc81f0f351f9e41188350fce339a717c0310e5220bc3b481f49c1338243394e2d810e088a715c94d1c530b3c3624e2780ee04e40564e258ca2196415a4e238d1e388626586a88e571cac0184e1f898a14ba6a3c2191a8d387615f8e1b906a20cc3554e198bce1be270bc5c31811385632984708f1f17c4026878f05e5384e1e585e09c23170c2a14d2b8a0a34aa707c40100c1383615b8dfd0671382e28086d09c131c7c4104e07830e2bda694c15f066234a2686c2191a19381620f850108d9380e1678bc29c03144c37c4dff885a19726fec15d026e06025dbcbb70cd937ee5c487f29beb1a8415e4def8b4619fa6f6c2bf0d551a1643e88a710ba0a2454a80c1042a09840cb89471bda252c0c98def129e261c0638061018a002c499837f0d0a37d433f86650e1a1c244a4894d0bde37e65e98df78fe215b2664c61b0fe333243f84df58cee06e41a0833b02820602342c66508da140428889430d2637dc342870d1be937de33285a51beb25246aec5ef1aba379a6f7c69f0e0637ba6f6c289152a37b40608df38916233a6f8c37f08d937b6144821504c2065c4a386610cda20a440787f7051208541308197128e198454a80c710fa229c0c980611bda253c2b68289042a09840cb85f5128d37b634f851b1bd937be37986f5080205b40304ded97621be26f5ca771011348e135827111fa2b7e16483388bbb239c0ca89470cea20a440786630bd2348a2edc5d115bd09562ed80430bb9020e04182549bd31a343554db583ea01346da87669bcf19946d24de599aa15b26f1c19704c1378660a8c189bbf010401f85de9bbb109c27586c716be376e25c81e10276275c0224dd782d605bc4f74dd3906e1f7427086ad025a14ba6e6c4f509e601126e4c32d063a09826b4c7010cf92f4e20a85e916cf16e430d4a918cc22a443374b45848208f40a280a894af0bfc05e826293d71a74350893093a7256c34f8924910727ac3f5c0130ac51de61e8841a8c4f1c0434b8dc90fd6189c3bc89d3002e0064425887513fa0b7c5ed8b5d0b6a1734441888093a737346e486970e02274c52b4ac186ba108423d8b6693a70c0c4e949f187160e2429649d39b92373418280608ef337346e486970e02144c21686f51a762d14302806102ce05ac25e84c308ee13bc68046278fd637343808dc90d2e08743138513085a1bd469d8b4513a61814030831302d635a2313c21d0fd61c0434b862713e2001c42588810b3e173433f867d0d862f6c2478149169e1de416b84f915120f3c0c581bf0c8d27c66e68dc90d2e1c0452b87eb0c4e37346e489d30ef22f6c2e689268fd737346e486970e02)) (q (ReplayFast.packedGroup 6 0xdb2057c00f015d067e00c819e834700640d1419d803206721b7c01306dd0dd60098374832300440c8418d802206320c7c011031d062e008818a93b301bc6fe49d3801e389a400c3c71b611fd64f589d286e7004c1b94729842a378a068c0d110fa229c17b82f900c2217440087f50e52082c4f3859b0c8a0fc41f985890cae14ec541800b08ee11b4412c0bb092d1ca64a480d105ea244417d894f0cce1ca413582a3129617ac4128827108a2032412c8250cdd1cd62f5880c8e53386c4a589491002034417a891105f6253c33388a705d62174394894d0bd61cd447e827118de20361758d948e6b0b3c34d8e070d8a1b1c57b8ddf07ae060c02247299296034417a891105f6253c17589d90e52251439a880c9c371fd44008a82999b332c36947f581a20bd448882fb129e199c17587f504d60a8c150894b119e122c3388825104e21146668d948feb1fd41058801114e217470d894d1c731a6c16787710685386e4a380d105ea244417d894f0cce0bac3458e1b199a1b4c4228827104a38e2720c17f068538e64a58be71c57121c4994e1b8fea20047024e0f88020fcc32243f58c7e0fd43234ccd81a2251c17d8e3298fb07cc30e4c6d9caa21124f0c3890c3520ce34d8e28900320044198944900303444f088010b3621f445382f705f201844c3c537162d20ce4f0870b129a261c4a580d105f6253c17a89110cce16f4499880f890e3022406c667049231b46ca47298b861a2c0d288a50bd627944218847106a203c419880d0d521ca41dd861a93c3261c4a5894901a20bd448882fb129e199c1758933090e17ac63e866c93b3034417d8e44930f200406882f512220bec4a7866710fa229c17b82f900c20bac3868709129225343458987199a14dc70786d3108620d441983850b3a21f4453885d0b1227842008cbb098a132c4ec89429c1f034417d8e40999b034417d894f0e1a2524384894d05ea2444333868b05d625142e18933082a38fc66686d29b8317ac30d47298b861aa4355813500621ca441787691c1d31f66e0882490030344400894b128e0bd448882fb129e199c17587f50e1625343458933090e31f433647f5928e034417d894f129217bc17a89110cce0bac3fa8dc1904e21146ca4aad885a11b24c8c7e70cd920064a380d105ea244417d894f0cce0bac3868709129225342f7868b0da6211c407880d17a624ca3fec05d0c211dfe40788008bbb17743384773830a075239ac26b04e2390a399c8270ee51c9e41a87fc8e2304dc19e46858d16397c2fc804d0e6a20bc39487331cb5177670d8822866705a415b40d18666229c42e87111292082c4c887111292082c3bf894b1266177415088cf052a23f4342891104d603443934991929a1a6c167833f0ee31b1455686c68e231dfc4a589330bba0a84467848d052a23f434289110cc62e544128827108a20a4407880d04d61c9c19981a5114a2644388894d0d360b3c3b84db58b6a18723b8c8a5183236540ad87710b6a1b123b8c61d0c36102c6da4711891a198c5ca8825104e2114414880f101a208c41a877110661a2c38849a5934a19ba4fac69b0d891dee1c284028bbb1dfc4a583330d0a24443318933090e19b441188350ee217744a4820b06760afc16488fd04e208822eec68512221dfc4a586631266121c3368825104e21143ee8829101e2034411883510661c9c19988a5082a1dec47e89910c36188c0f9833b06820b3c0b9894d0a6614242ee49918bd61c9a2eec68b16ce397c2ee477b8e4e0ccc164833b03e617ac31147278efe252c499894f0e4e0a84467848d052a23f434289110cc62e54414880f101a208c41a877104d60ccc71c887d114e1a7c0d2877b12921a7c37a8dd90a3637023bdc8cf114a105430d86230b6a07d43b4882f0e5238ac72c89f48e4f24cc3bf894b0d0a244433183330e4e1dec47e82710cde1eae41188350ee230723bdc77f12960ccc34289110cc624cc164872786760cf40f9820b02e6252424384150cda20a4412880f104e20343ee86230a66179c28086f686671a14488877f129624cc199894904161c14385894f129a264413582a1052a233c47e80d18e4e1a2c33184870cda208c41a88331cbe2094413884516ce2084420877b0fba20a440787ab114a03443688509009a1cd441787291cae00c41de83c10a6a0e6c3ccc0cf04990346331868b090e19b44128827108a2d9c3ee8829101e1eac41188350ee220cc4a487991cc214241f083eb0a5a0e6435380d1044539863458e5f114a2e760268735105e1ca4399c5c100611c9e331868b090e19b44128827108a2d9c41188351066229472d8727105a1ccc7308b9d0da13986452868b0cc6121c3368823106a20cc72d8727105a1ccc4128827108a2d9c2fc804c93231a14488877f1296198c19989490e0a253c385894d0d1624cc243866d104a209c4228b670fba208c41a88330416229473086d10a12013439a882f0e52264447e8e5f1cb6395c3568031057e0ef419c8e6582e614d2730c68512221dfc4a5866306662524382894f0e16253449984870cda208c41a87711066082c4c888fd04e21e640b98c1d06711e663458663090e19b441188351066397c41088410ef609c42f38825104e21145b387dd1052203c3d58771034a229455c804d0e6a1ccc417882d0e521e643908e5b0b6a) (ReplayFast.packedGroup 6 0x92c36a80b114c53cbe01181aa9d6f124c75b4f2d842e207a795c42d1e5211dc2888f0c9e530e1478641af80ca01a40d74f27956e14b2792c47d0ce12cee34c8b3a9837226c60d888e9e4721842e685eb10c93c862f5895e9e3f0a9414688c89e3b0d742224f1b8d3213c459e4f199e2a214278bc8d31e2b0a944d64f139d3a186a788c59f0cfd3c3e0b1833e9e1b001c00280189bbb007c1cd47d38b8a104c30d44e780621f4c2734ddb8d321b1c3618ddb097936e634c84eb0d8e1b0c0f084271b5237746dc85d7008a04ec0a284c108ba3c2e1fc88009b731a6427586c70d8607842138da91bba36e40a2804513ae130403b8e7a9b73078421384eb1b521a6422e83d506de01141a38db89e1307740c54f0789ba13644d4443d887a151a51aca3504493c1651f84449e0702345208b989e0316545a14eff89b2103a77ecc7311ad3bee20a84890a592e6623f8b989df3122400f873707321e841be4d3d8b6e105469e4ef7882a370277ac8b1135530de5578ab30a8e30dc1124ef3884a1244778c0c108e13bbe0bc85349ddb05d46c587969dd7124422a4d6b9ad619ba774c4c9081d3b9e06080a6881f103c2964ee584f619c2771c5630abe077c0c54ee196aa106a76fc6551dbb0a2c76dc0c104c53b4e2ca859f1da610544b34ed9905633d42964ed78bde2b146394ed5829213e2769c59512713b4615286869d9f17d4766c7171d97210c3684ec98a6e16542c44ec78bd634aa762c42906d20d52761c5370abd3b061f8841a9d7f150c4c785bf13513af632c82629d77166433f4eb9892a3ade14986809d6312547584eb580d6019c29948ab9156001c00287ce9d671e0c1244eb1854a1a02757c71710853ab62da86c29d5705e439687569d5313641af843e9d4f3a9c13a827b11ed3a9e46f827111c13a9634989249d47116c1a284729d43146c28e80069d3f3a0c1a784729d3b104c20689aa9d3729e45eb4e99814a0b7411f4e979d2e238413f88c89d2f09dc13a88c49d2b16f448a4e93890e2392748c66d0cbe198c48f4e8f82d20482690c27f1a413a36265895a9d17014c027851e9d13058c0c04e8787fa0fe41aa4e85807a00e427e8da89d07006c00b8472976b19945da4e799cf23a062de89649cff25cc4b68e7d8bd216ca73dc169023d39e62a089649cef1c644574e758b7a1502739c541100939c62dc85bd12bd1fae00887ea9cdf105400f83989cdb25b448f86690add184e200851f00b605b4309857b08e539ae008800f048139a634589309cc33984733c48709162332730c8d9091224f272dc53b0b11395e0c68244805301b40144e398002086a6bbc48b11a533b622d814708a92f3e109842b0cb92d36062826296971a3c4924b41814603fa54fc4cb0f9d22161098884952f086c00b801904cd222e020811e911300440078244910f006c00c8590910b0274440c241047e07740c6487f86de115243ec9250d1e1aa243dc90f042e207243cc70b1c7121de29d8b4c90eb14ec5a54873885e35da438c6a119d921b634c8b4090d3198463a485f88922f3a2b9c6650ae5002e432800a906b217441a482f90ae20ba416c8691059209e4338826903f21ac40f481d90b6207240dc855103520664288818900b218440247d790a61f5a3e8c8590fa11f3e42f87ce90971a6c54b484185ea2a7a030c84f00c11e4e4268792802b003400a4029801a00a2012c00d0049009e006802680470194011402180ca0082030c84b00c1001e0038060800b0014030400b910a002a41ac87d001520be43b800a905b22240054827910e002a40fc88b0015207643d800a903721d4005481990e2002a402c88100151f5e439800a8fa321e400547cf90fe002a3c9c86d0015015e02b800a80ab0154005401b8036002a00cc0190015005600a800a80b301640054017802e002a018c79300611d0e3c98742809b1f5c02647598fae1d62398c8050e611cb6402872c8ed720143b54739903e1ce23a0c81f0e811cfe40f873e8e4b207c39247bb905e1eea3d9c82f0f651e2e416878a8f7f209c3df47c1906a1f423cac8410f9d1d363ca874c8c9f207432747bf9032193a3dec81b0c9d108e3df84228f771eec211473b8f82108a39cc7bd0845013639d804c8e631ce402640318e6200c2396c72d00613956334824893e7004c4f9478f8bde1e3a722c5c31aad2d360038b4c9697001c5a54ab98cbe2ae2519c65f14651dc60378770810702040414d2b8cbe34aa629c27d18a535de0038d7699db10d46764b5180362d425a0c70b16812f063338bc096cf199c5b34c4d85be3132567c665159d390e32f866e9c4f1a6c3634e1b8b462a0252bc28b14ad2a5e1088a9696531c145944b7d84d62df254fc69b153d27a600d89e883ef01a40fb417980ce05e20fac06903e9274634b89d0882f01ac20b49d58caa2752703c68b13c9278e34689e29bfb1c244194db185322bda68dc2951c0d329e3848d1a8ef301cc3bc4c1b8926329a574c01b15d12d3e0098b4e96b7167460d4b4980262d224f3c01716b50e1e00d838686e3004c1b84029802a00a24e2c69f13891076039841c883701cc20d40a7801e029a055c00f015502a600780a8815b003c056420d80e20832012c0150049009e00a8026830301bc0c049df8036277a064c0170191068600c81a0833700640cd436d8026)))) (q (q (q (ReplayFast.packedGroup 6 0x405e18783131c71404e001800101aa209c805c48110393cce32d8013001e000c000845d09d614143e74d938416075206ac0d5202d31762c4858d0c02066a520c7a9073503560018001148220b438480d48fd7317411240d581aa19fc805885d0cb21fac430867d08f209ac0018001092620640468a41105a216c1ae8f3320690356001800101aa21842d187d72036167c00585951b6e402c2f4885d1e32404c04688570cd2364c2b6501b84f23c6206ac85b0002000c520882d2016217432a835d1e32023480d827910a6169400580d5098a1b0c36385b5057e15043f78a5b044d035620a8483088a1f2451d8b190fb60e6c06a8534a037216c805885d1e32120c046835d0002000c520882d13ee3cce32a87ed0fde292c52d82231e66111280cc4931f1b0a9c3404a418006000440e901b205640cc805885d001e003400180012046218480c867909b611ec520808d10a204140b987030e1a21ac005868b0b8610547c686a8a033402c42e902310c20d7481590191e3202342418a410d4e28d42a25019a0162174811886120564062811c003000240cc2cf800b0b2a36dc32c8011007a402c7c085b5082a408c30d90370bde1c0c435502380060004819859f0016402c42e84db0cb2004401e8f810b6a20244088a7719ea1aa4639868b0fa21404811886aa03740ac819900b10ba1964001803d0002004423c86770926216c40c808d09b629044308f810b2a167c2da8db70016105481b880b10121f1c53b901b088140de32c8003002200f48058f810b6a195430d85e70bde21ac817c6f1205b1bcc28e851b06060182520c35d14821112815d02b04d640cc00180010d0240b44288f3f10ae09b44298fdf0e1a168c2ce886b205e002a816c279205a214c2d188609e7f003c0068f3ea05b000c000827910a61c0c386859d10d640b4005502b80060004815503380060004819826b0d0640ae249902b103140ce8198775137e19643f588612016217481ac9f710b540ce805885d044a0234428903189260a943414f3d9e7a0892817c861205b27846db502b84de407a814c35d171d096612c8590a04f0174307502585f62162811c65520430bec38186f4a03f404c417501d8e2a1f6a80dc64d0d51406662f885aa02f215480ac21110b1404e10a8858a0230fe4260500f84221f42806c00105be0b3c10d500b8cb640262478dd4a00f0b9436386cb0caa077c11e5005853e400e051823ea003010401f85e29fff0b94173804496231b14361856102922c427fec4211ff7131c5cc4ff98fe615b27fbc13d05753fd67b182bc8f1f150c3f289f9133e15b4126824902ae1e3a7f9c61b145219ba7f8c1870ac13fbe55788089fdb2ffc6734feb876a0d827f4c6551c513f9e1ae842117fe15024f0c5c30cca17bc4f08dfb0ad527862e18e4713c13276143826093c31a2c2f78665193a1b441f489e10da6056c7d487130f460fa41bd4c9d8b8630524f0c5ef0cca1a2c2e18c9d0da22114423858112fe27842a04c9d86ee17bc33285c30a023f9c7d4880b0a0a160455388a90a823274216838b114a19b445c848f08d93f9e7f385c31c8d3f6e4d48fda9fcf17bc332868b0b86186c20883890a821f944df8a2d10721b4c35486ab1fb604d44d44fe596a211b27f1c29715ed3f8628d86070df13f7e3818f149fbb05940644fdb87d23f660ad898e9faf065c14881d09fab1c347a74a8f88b2116c0a48a8e9fa7269c4b64fd1800e005a7e7c50d15cd3f36007801308bd3f2e23983fd15d13f261ff8ae89f8f0dac6884fc580d601941cd88a09f8716d42a14fc197021dbc1124fbf884212827dec075014d3eee10486429f7307dc0d34fb7890a02345ca89cd939a088a7dac27d11893ece4f3865c9f630d141b74a3f947e110a7d7cbbf1f5b2b4c60c4fab92fe186a7d4c06b00d2188a542c5d715093e9e34c8b3e9f4b210c60c4fa387d20e627d0c1f306713e7e2448f609f3b137c2e386a89f3710542448efb081e14cc2708f7886c70d8c3cd872a9f331f746e98f97881e2eaa7cac0cf03593e4e22a8f91868e0f1c1b74f8f9ec61172657ccaf0a613e3665785349f17108421f4f898a6e16b27c3c49108b13e1621384eb08b13e0e2e3861a9f030db42b24b6f84f22dba5eac5fb06f22f545734e9d80d63a727bfc48f14e13df6249868294ab03042498a549ef71e543ec4f7982ea26aa7bbc3f707593dbe7b784b89eeb10546ee4f738b2614dc2e685609ee310442dd861a872f007c1cb4ebf8bf23afa7b7c16909811d5e0bc87310ead3db629983bb0a5d3dae00f8f569ed306642c84f6786ae37727b2cef111a93d8e09c8077014d3d8600f8f5f86fa0e627aec70b12313d6e1bb83989eb310b47784f57956e0fac1cc43c5878a106a777c897000a001c40d47539e4e362c7a08753077a3bba725c4db1c953d56212845a9ea7055c0a880da9ea3122c5ca440f89be103a7a4c4911e913d064d48f41131d3d3e2cf8a169e9b17d44b44f4b881214ca7a4c0c104c629b4133821708aa0d1400c4f4782fa03ea7a2c5011de53d0e0438dd09e8314247938ab709be3aac2994f3f8182040279ec7770e96036279dc36908a93ce60a8852e9e6f10b42498ef09e4f14247934f35920a17bc4814f33898a0afc3634f318d321b1c36285d9135d298e29b8ec90706220a3bec77d1086) (ReplayFast.packedGroup 6 0x1bd437f882d1e66334c354826b04ea20e4429897f18fa072a799c0030002131425c8a9e9d0b107c00180010d2e1a743e784211d0a20d2427c41f109e000c00084c30f9e108441a8fe508ee387e24880c8983b19a45d6c5e914cd2e360f4820c81ab000400180d5203d2b6e210844091131bfc5a8422b8be62b6a06ac00300020354413866311122eb4410899f049208ac4359015183a195417585c58dfe1bd2115c00300020354413866311122eb44158cf5202a08ac00582ed0fa2084440d86911c3e13142e288351e661f4e64f881c8b8b000c00080d5104e198c4448bad10462acc55790150456002c32c884d002600443e985f31b1617144308f230ac9171600180010456002c42685430b8a408a3e9ce1f098a000c00080d5104e198c4448bad105633d44108a2d105225fc4118ab30456002c32c884d00260044806856510c22e3479387d31b16408e112808f17554036001800101aa209c3318889175a20a44bf822b001616d430d841510b5387e80a8247201a000c00080d5104e198c4448bad10462abc32a86c90b6a150c80a86550d9216d4001800101aa209c3318889175a20a44bf822b00163c8c30d841510393076001800101aa209c3318889175a2084516822b0016140460e8c1910d530764448003000208ac00586590026004460e85b50aca16dc4304889848e4054001800101aa209c135827110aa40344444c1d9c3e000c00080d5104e198c5d68c1d1041387e8118003000203544138663175a20ac67a882912fe140412390150456002c32a86f30bce18740f98b8d201a40bc36381731c3d40be80a900d067d408e37f9014a037144c3e750158002000c41680d5104e08ac00587d10422206c10a885704e2198c5d6882314ee406c65d4fb7832a38e60ff81f09917064c17e8266845708ac000800319161c2c4164c8b9916000c00080d5104e2e3433688591f6e21ac645901b171a2a9c4108a2d105633d4345882314ee1aa480a88610b9238e42858f270006000442682111036397c4d54e398d163c9c36886d50d1621343678dd31c7214ba80dc65b2017000c00084c509b636a441a4fb78e0a08aa645c22b0006000406a88270cbe1c144354c1d85d6267c1244bad971a307221dc661191d10e61828dba8457000c00080d5104e08ac4358c8b171a2eb413586550ce620a44e3902f000600042f385fd0ada36da115cb8d175a000c000865b0cb2004c0088691045636a442e8439105a3edc2b2800300020354413865f04d619c4411886114ee2abc00180010b7a1aa4739843b0e2d3ede001800101aa209c32f826b0ce220a44e38659002600447db88610ac6164c81c4fb7807600f429f85e28873196c1158da910ba1a44001800101aa209c32f8bad0caa1d9436186c7103616d42e6900d10c20a2421c87d684571a441158b8d8006000406a88270cb6004c007847908b6402c42e422b898a000c00080d5104e197c5d6826b183a208c53b901510c208ac6a6882c8457000c00080d5104e2eb4135865f183a20845c6885d0caa406c36282bf0456403440d828b1f6e206280dc4c504d6000c00080d5104e197c60e882314ee40544308aaf0b6a40ca80bc1770a69405632c80130006000400885650b6a1734354882c983b000c00080d50ce2209a5c6c00300020354413865f175a09ac5168c1d105a3ccc36890150b6a2e3479150159fd2216260ec4c50006000406a88270cbe2eb413586590026004460e4e3982a226aa60ed0150ce12eb6001800101aa209c32d86590026003c0088bad106a375422e8479098a3074435865f1c7220b4345866d202b208c53b86a90b6a1594809c5bd10c138e60018001175a20d460e886b01aa209c32f8013001e196c22e84c51baa11e42758f330f9e1a4c3368821105628b467a86d50a5e0bac0b9833d059e216260ed0150caa307480b901b0caa34a6301851b0de1307632a86f30dea1814301851d00c12eb680a8655183a21ac5d68e390de61bd430286030c5634a40304e3985f60c0471c4bad983a21ac645843720262eb2645c0030002035441386550cc619844178c8b10c5404e32a8039007a2f6c361900d20460c0459386f30c0a13e428c8060975b40f460e886b20260004001901510360354413803b00722eb413d827110a620bc105821506020ba419d4bad8006000406a8bad104d40f660e886b0002000c32a82bf0fa20bec6ec86f30dea0cf4301816300c110e613d85430fca1fbc4df8b8114b620a411284390ce540ee4149037938e2ed260ec00300020354413865f202a206c81b8829138e307413d88531b26166c81ccbb51b6d30760008003202a206c06a88270cbe40dc4118ab3183a0004001901510360354413865f206e208c81d903d06760bac410899f207140f65598aaf0006000406a88270cbe195432c8013002218cc2b288610442089415f843d0d8a20b43458716a0770004001901510360354413865f206e20844cf88290ec2208c5598d930fae088415f903b03e6069a81dc00300020354413865f06760bac81cc7d1042a092442b4d93801a00446c950378006000406a8827206e000c00080d5104e003c006801104f609c413e8853105e214410581cb04ba19b423c8100a06f402c3385033972e2072815c16f02d20ae2811c039007a274428b84f8a03701846ec83111c71)) (q (ReplayFast.packedGroup 6 0x14d41ef8416a097216406a800f00220b541215049857e2f5a823c68d0e2d410e42b88349f9b134434786ac9eab108426884409e4710543114f1d89223d5278cc3e90ad53a3e6ea88349b631a6c3644cc98b3a1a0a22bc42508ad2d8e00180011d1e2a7a42bc48f1ba9213e2418f1c8ea71b1434d87d08817216400080030ea620b4167869b0816219c38486c71bfa00446d8881b109e21ac42b8013001e332478a88191eaa09bc2da80d5007200f442e84f9011a10b433e865d0a9621845b1822499930b3c34d87090d8e37f42da8001000600446d8881b0cce035401c803d1e32123c137885d09f2216c216865d0fd6218479185370b9a36dc005856d082a33223f5c08d0fd51d4e00080030816219c3528753106a123c01c8013001e00f422d8fcd084e13f23a9c753000600045d1c47b10391d4e000800310b2102c4338ba310ae1d4c43084370d4a213c4358039007a13fc82390431039411e42c884f10d6000c01e80010a0214143e786a1085a12e425e83ad1fba0fdc23b504389b6000400180111b62206c3458667109a410c5168b670da21b542f382eb208e1f6c53b8684a08f10dc001801118e614b443284050e1a167c32288830cfe0cac712504389b6004c00888310fb21aa463985b5151221925d1c75310c2102c43384db0926102c43382a510ae0004001801110b236c440d884f10d6199c007800d0202041478a80b102e61c340058e4f10b61f5c20a826d0a6a09344cf87d88ea70004001801110b2102c4338db11036213c435868b10ae199c42690350fca1fb43f789bf145a33d452d883917461f5c1368225011e023426d8b670ea61aa25d1c68b00060004151873b0016170c26d86a88f132e8c355473b8b4a364a205c85901aa003c008840b10aa0b24121449d83361642205c857109e21ac42c800300021cec3c48861093a102c4164da98bf2362a205c68b04e2213400980030002004472188231052208453b897f145a267c80f904310c62d0c29b85930aca216c00585b50d521aac26282c1081617cc4c789a909aa138c3e78da91069410e1389009a076390a24ec2710f122184167869b0cd6199c3378823104228b424e85b520121b1224ec861059e1a6c3339043093a40263859008893b1c9c348849d0e2d402600980111f13159c7c48564893b107c00180011e461aec2d986d1073a12742809008a0871a6c06a86c51e46353e5c88d948f13353c13886670cde208c5578ab3044a08846438131109a0b1e16387890e5e0f042a3501f8cce0bb412581590da9353e6a782711c86208c55982210cce1a9c643473b90ae09c4427886b0cce407c821885b090e19c4411884d09c2137c34584db0062132c333873b0e2d104633382ed0166092a205c68b0cce21343688e070c36056c20584111355410e80f884f10d6215c8218271000600040058ba11c8541162f08566a0871a2c0098003000200446a788610b42410c5a185b51b6e1aa466accd51769353e34582711a9e390a21ec43d0e2d410e00980110b42159a80fc0030002407c4165041884a117281fc013001e40f62759039884e1172819c5050d261b5425082eb020e0ada817c82315662e9a816c2c70e5a1e1a80fc85704e2213c4358e4310ae09c4410899f10b20b3c34d8857109e21ac33380d517220922591c70b1645402e2cb8b429bab10946ea4f2589c61aa2747c0030002136c80584271069213e812884e98fb090418b8242985329e4792484f8002000c816882d18fa213c42b80d5007240cc4138663203e40bc36f866f104629dc3e890390f9e3a3c54f868f18520ada81cc51318f940be427902ea0671c0c817cbef10b140b64278c7d0dfe1a5c8164c7d909e215c63e90250ded405632986f098fb00040018703104e198c80f866f1042267c63e87d11e671a7c37c4da9884e36a263ec00300021c0c41386631941213e427901518fa3cca813c2c910b13cce42a83050a3a3ccc37a42c38e5a1e1c1614f3381aa003c0088241065a090a63ec85700060004427901518fa209c331830500ba09c428e86f50dfe1c14416800b0cde208c53b8003007a00041d68cbb153e10b4799501b8a3212e2804c4b90f9d36ee26d8cba98fb0c143818dba975b121c68a4b7180b6409a427c5e710ae31f402f86050606182480a8bad000600046db88572012209c334803d075a407c5b8884f06ee15ac4e3882913052dc680f841f0cd2000c000901b106a375423c8b70a013107c00180010e061bd480d90091069406e00180010842406a714c66904ea323a63ec5e710ae00ec0098003007a000400880610c0610041ff83fb0c0e36dc63e884f175a194434b8fe4975b000c000800b1b6e035401d803d175a38a42f088591b230bec6c8502385be090a80fc0d504d609c4742ce6b10a92eb633480030002002c37f882d0d1a2eb2427c8570cd2000c000800b083e3a1442786ff105a3ccc6f28cba909f3a1401c8001109d403617d86f49fcb17842b24c7d80c2100463e8fe510cd213e37a884f05f6047a7f2c703202a409437a4c7d80c2000c0008603001621842db86071b6e00f401d85df10ae19a40d183fb0802179c8128c7d1fca403480ac69f10b1403642b8e298006000460e868d105a38a43e84fe58006000437f882d0d1a3072669c2c9056931f6006800300020044326841f1d0a) (ReplayFast.packedGroup 6 0x2a2410582090ea6000456b85cd031a395c11e81470caa1b1a544c0010e160b7c43c833b06862a243b88ad70caa04fc11f4a8997b61b1432a82650629269613886631349293e14a8d8e940f0f7c7ec4391801617ac32f85b50a7e09541c88a0700021a442f589e505d6197c00c801704d6099c41782710fa2206c10882cf0d36353a1c8c845108e1604553897f0a8219b430d8391103921ae80780010d820f5c2da8d8910d62a14022880503be08f41358a079716390a435c6b70d8204f415d87d090c708fc121829d0319218623c88598cb63a0a394c28905ea1ca242ac30110a30a24133440b9626110a163c08d10b100360638262800716943434001801a000c0008ba30002000c006883508f23752007c43d149d0036205800d001e0a2c42840d58fce19d2007c2c710aa412c00740138dfa1bca007c0d5058e21540008003001a102c0078287104e004c602886081ab000400180d5105921762cd8acc858f0004001840b001a003c14688270cea208c5598221001e000c000800d08160a34413867510462acc1128089058d2136395879b1a960d82163c00f00060004006840b051a209c00988610cea208c557884d10ba0b1c4314867878240b2431c0130a86218242ec00f00060004006840b051a209c00988610cea208c55780d50a85216e528867490b30d7456e48578a2a11c2429c38708ed08ee210871681ab004c8094061818e09a201ec2f51c0500e60f2834080232abc2a3400d90b6003442e8003000200448318826801b003c0068003000200444138675104629dc205803d1baa000c00088570816035401c8263018e11940c08061047620b481f81211082216211dc86b00060004352868b0e760afc356823b153d1cee19e83390c761c3a030c40b01aa0984009806110b108ee0008003207e20b4009904910c1018634f86f50df21c142be85a68023216c007800300020184821400d801a219c503801080c3004c4308001000639ac40d87eb047500ee26d8e44802300040018f4f105a102c009886100c2002c3e88a9505ea00ec008886301aa09840cc820d0e761c0c435868b16c6391239dc0390d0e0d040af8e1c80c3000c00090590e7636dc0058011a06a19fa006c00f081600340018001002219d441489c700c2214c81381d1032e364c8278db680c34194007801310c219d4414876110462abc83485430026218442d840b01aa000c00085b50b7a20b43858a9110c62a2413182610332069c0f983f50682057c0304a9195220e340d550698026151c4305067880a07cc3205065801e004c430867510462abc001800119ce002a831c00f00262184830c67520bf417c411423b8476214282fcaaf13ed416e3af81aa9e7f1a5c37e86f490af124479f400f80060004007883510ae209c1358e6b103609f4428849100060004007883510ae209c1358e6b103609f44288f3f9e7e102a81ac01310c2000c00087090e0620b44f0886a8477417c205400f84d6000c000800f10ce39ac40d90350fe6416c435823b103209e442990590e7636dc6f3800aa0bf124c79f505b84d6003c433840b01aa0c0413180c1081609ac06a830104c2098c3818001000639ac40d8039103209e4429905b03720d040af8180a0bb1c0c33f505b8e062a02735c0d51cd540d60098861155e40d282cc40b001a00447ebc59d1fad003e0078851047709ac205803d0475409e20580d50cc2197c431886b0602378a11dc40b01aa3b6a007c26b01aa003c008827d10aa409c11d504582a2054c36a4f0187f60eb2742c6f90c5a1bd2544c03d08152196145874981822a5201ec2f510b1004e00980111d0a219c01e874910ca173454447499d0a219c01e87491e023d3e384867e9e033a14433828d08151d26742886708160a3474288671e023d3c2d1900b10b6000c000803d1b6e102c06a82650e1217a482d868108f2124c20a80b1000600043eb881b103209e400f885710ba023406c874912fe186c2da8dfd10b1409634886650da5402e0f5819c9e03004c0088f009fcb1a5c3794f4f807a102c742886701aa00e4146870904c2098c6f786810cfe16540ce805b03ca0d0470ec0e9030100f600080031d0a219c20580d50076004c01e8011105a3d3c43586912016002c82285b90b2a36dc33285ef0fa20bd47f286510ada0ad470e87f2a0173a144338fd508153d3e2058e8510ce402c43287011e9d402e8128e8510ce185c82285952016102c06a8013002241642b28651051a1c0c13086f303da067282dc40b01aa003c00882870481416601d803d0bc1411601d8013007a0044822500b88160a44747c7031bdd3a1680588630022004c5a1885b000600042c985370aca3a3c3eb8001000616d40058e85007600f42f084870cea20a44bf8beb0816179c2f5886b06021a5c37f86f2a0ab41544144ce39052271c671500b8cc2000c0008e8f0fae3a143378829138e15b480588650002000c20580130022179c82c85650ac618c42fa886b0fa20c045f750598bce102c32885f510d6414e3828c88a01717a4330800300023a3c3eb8c8f1d0b0354135827b1d093a3e0018001201636dc3308e8f20a6002c82bc66d20a320a44e39050a0ab271c4d3505388160a242d08d92a0a317a46714e8f88160a24001800108f23cfc40c84851d1d413e4d3800aa017004c008900aa09b))) (q (q (ReplayFast.packedGroup 6 0xa647778cdb0546226c449878f8cd21e3a3f8c7f11ad9427e18b8680a13b185c33e84490ca200d401b86c30a96177a5edc34b17b536462ef86c2995b364444f49cb80e201bc4e5889705320d0c5b9c2c9113d272e4598cdb11361a94038806f006a00cc10e8fdf111e09bc4e58b73195a3d0e1a082fb05d12dce7ef888f19b6226c137866908921944038806f0546224c5b9833f0de60afc2f3856d0fe62acc5b782231e86229a4e5ccdb113619a432886f10dea179c17589caa13300d429b8449115e30cc32882bf006e426445f86c721371b2438585dea133196432882bf00a2013c029868d0b7a227c15a82bb023a0bac17d82f51156230c44d866714ca210c53b8e20a12f3a7430d509588563622849cd1b0335424613d8224a11f2d7c4554bc5978a22aa846c42b08523622845c0a308b1422645f89e1116d2b7e038806f15bd421e17a908502720aca842c281047d420e105863ea1030b5464a507f8b6e16ca83ec64d0902308a83dcbb5126141e6132900b04c541de0a38b4f20eb0024054506f848208f40a2906ea0e7084411e907185a20b4c022506f83c20112836c219105d41ae2ce8a36a0d30b3408a814a8ffb07bc3fe8314a0cb16dc5cb5059884a4162831c4350a2a046425e5059891e1152827c3d702920112825c2112005410e09b81209b471a4c2828c7508fa208c410882b1a6a1f045168cf506be0d747df86d51e4e14b40aa8da2a07f0b5c36250358d361b1c36182d914f9409e210848116fd404e36386cb0ca6195422e855d048540462c08546a01f166c0ca858a97bb17245ee500785de1e2c5d54409881e14b42978409025a26aa7ffc6970dfe2b247e884391e613f6618286f49fa31bfc34b8fab8c123e9e18186f29e931c0c5414f3191360014003882e9e571c2c10586469e5341144c74f0d8cde273c5df4e9f884e40445af4e83911e001c00288189cd70514053407b848201ec56b400180023ffa70ec0011fa12a160008a84962300045884a8f80022a3a6edc0011bb537560008f309b9b00047a44b3b80022cea6c9c0011e51353e0008f0c980b000479540578002015a02ac00100a9005e0008016952f000454b40598002016200cc00100312f0e0008e828037000400d48878002221a5aec0011d3d1dc6000877090f3000443c4b45800237322edc0010bb52cfe0008fa695af00045a24a8980022d7253ec00115ad294e0008a7c93db000459f49b38002294a436c00110d926be00089ae90c300044f64859800226ca022c0010089212e04682bf044d1f4e0a4813d05711e3e136878e84632f0c00087d31512006400d8659046216346db880510b211e42da8b8b17cd08c642c8a8910961f4c32a865b10c2125433b8bdb0d8e11740a2823097b70f541b74b879f5620a2430c859104e2a2440287d308f221845c3882295132a245e1cbc3104d2a2642c8001103a212c3e985cd001616d432d86590032006c23c8861105225fc544845d0aae16346db8ba38bd22faa544c00110961f4c2eb8a8900b20eb46c48a850caa196c02a8139028a130436386ff0a3d2a2600080170cb6006c23b42318462029a425c81d00021f4c6c486bb0caa1b045ae800b098a000432d8017003611dc7418bc30a0211e44138c9f157e21823e9c0010cb6005c00d8a8900162e8c2628bc3104e212c430882b19ea11dc28087d29787000432d8bc2974719543618ba30d91216600088589787123c7414ba380020b7c18e832d059e2a5a544c0010caa362453e486b8276047a430c67504d619b4000865b0cb2006400b801b0cc6197c330882f103e36dc13385910dde11da425c00110c11d4e17a87d087231f44000884b0ea61bfc40f8709104e197c544800b05be3624108869b047e21ac4228aa717461b2415d8139150a0e425d1c0010d36084402a81471746048415d4ba389d631d441a486b8422197c34d85eb1a9d212e3a982df06461f441088bc28ea7000454482df00ae212c4358295041a076c3a9486b8002212c54482df00ae36244358ba30caa1b140ed83d7041a01142ef8147030e09125d1c001098a006400b80571b1208f40eb820d135e37340e181870f9e20d4402842104ca19fc40e882f104e0d7423d86631a6921ae000884b15120b7c02b86cb0d8e401c32a8697041a08f440f81c31502061c413839187222012425c00105be015400c801700ae212c43586c70caa28545d1486b8002006400b886b17b6083c1324bdb80020b7c43583431b122f6c4258a8900aa015c5d186c5150a0f5c2ef81df047a091432d818101e63a0a435c00105be212c02a805705320a044138ba310d52f6e000884b05be015402b832106860a64140882717461d94435c6c510d6207c17d87d097471a5c5d1432185be0c840a1813f0d8e2c4e32a823e90970b7c19d833f052e2c4c09b884b0fa12c4e000805503012a2600082df00aa015c3858a8916260a5c1408c05007e17545ed8181067d30160008a8905020a54589870b05be015402b8d89180a1b2c3638ad70b9a195434b869b031a0c541218d8f827e0cfa602c00115120a044178299104e198c14b881904d6362443687cf1b9a20d42458c4a97b72f6c3628ba38d360c525b1c14303012c4e0008a891b1221b43858055063e1f4434d884b0eca2a4609e8120951300046c4870b05be015400c801700ae) (ReplayFast.packedGroup 6 0xc5c45d865716ca301c5b98bfb08fa122c453888f08da025c8564bfb980e2d9432b803717f6229c22a90a10cae11541a580530a6e0e1c6934bfb96e6301c5b2865717f614e46c4807508e12fee26d8b73010e0c5c45d88af17f620dc6cd84411476208c33686491a99366e18b88bb16e6021c26d88af17f620dc3268d4c97f71f1c5538bb197f611025b9c31711761964857888f176209ac13e889716e608fa5d8c31711762d94603865708b2229c23e84711762208c3388aa50cc2226c45980c518652ec65b28c070cae11b41a78471215e223c22c88a709b60c5c45d847d0ca20144027805314ee362403e84bd11561a3c5d88d9b0d5142be5b2806f180e195c03680fd017611b4856c34f1b11429e038806f00da014413580fb0172226c0d1827504e2224c5278896985731647aa4c07809e014402986510cae2d9401b8c2b0a720eb425c88ab0d1a0c5c45d8537116619846c484790cb2429c44790ad0ce2208c53b8387099611dc356807d057e301a856c5391b1214dc18b88bb0cae014c13b889b018a214a5d8c42109a21a3418b88bb0a6e22cc330865900e601c43388c51104620a4043808d14ee271c44b8fcd0d5232ec15f85b5116e090c2a78bb10c81429e32b80bb10a534be07b80ae985722bc23c8317117616f460485430cc226fc459883921322f5a5b2c31711762d94461865f0d1630ac23c8d2f115e35be2de8c089acf196414482629a5f0c5c45d88c30cbe14046b28d6e985730ac45b88a3062e22ec5b288c30d16197c28086571a5e208c4108aaf145a1b442f38d6708aa229c6b289f7115d359629b8d649acf01cc0388037214215342a886409a67228c18b88bb0cae120424688a7111e115422c809706963622697c3171176197c63bc4870cd930ae451831711762d94461865f0a0201bc0368c19108a2a9c3368e430902123413588a7111e040c65b8c2a984b197c7d74bc9893e16c43684b658d4a2d9461288b31792228a612c035006e14dc2f14bc996ca16d4346831711761984243866d104629dc5b686a896cb0c5c45d8b65116e228c5b684870e0a2f22608cd510d512f2618b88bb00e601c432185fd0dde22cc34686610cda208c53b86ad057e389444f4bbda14e11525b2c8a316ca2db6028804f00a6144c26588aa96cb0c5c45d8501197620ec67a8c9e9663034c29749cb8b862db24cdc01110450c5e18b88a290bf16e45984317806e014c42f88af0a720eb429b88b30892195c3288051009e272c45b8d3316ca230c18b850119fe12e445f88ab17a6132c6b3431796ca230c4e588b710be22bc29b88b31a66266c2248651177a22fc37d86c30de61b1c2a583170cfd2ef620a847917a6204467a8c110a592d964e588b710be22bc29b88b30bd200dc0298539075a11243328691172634da500c84518c22ed24e5c85f115e14dc2cf8a010b6a34bc45f868d1336123c45384db0d5220c45168b6511861c044e54b65806e014c42f88af0a720eb429b88b3089219942fa8b930da12806039807100a2014c32086470e02185242fc99b089200dc29f885f1cee42ba42fc8a711462f2445b89f70fca28b43fd8a0110be429445f4a01940222cc5e488b70a7e112401a80370b6a178c31388c30cca1a442fa86d10b660e745c94a01979222dc29f899b08f2112402980370a76166473b8a01177a0eb461290af1186179c45386911146150c1ae87e5145a2e4c368864b16ca290c26d88be977b01cc0388035006e31dc5de50a79cee11725e4d0a7112e185c29f899b089219643288035006e123c45188a70bbe39dc67385b710c626fc55e82bf107217ac5eb88c3179222fa853cce71146266c64080370892266c29f90a7215e229c1ae87ef14b61fb45258479011a111426d88bf215a426411350ad8c2e14fc2248651006a00dc45985df0b6e42b436150af8cae428422e50a78a7e39dc4cdc4490cae00dc4cd88a708aa0d2c1b786570892266c4538455069611640298537070e3624705c07508e5266e4cd8e0b115e429c45b8707117e429445150a79c1622bc4cd90a711460d742a089bf10722af42f588c30df636ec45f50ada1462af445f85ef0df6230a855c65700a600dc280846d17260d3c1d650a79c1616dc4574b938cae19445c94e0b8a6e22cc29c899b0cae01cc038805100a6429c45b87070e02167c45f88c30c2a190434686650bea16d426d8be3070e382c41850a9823a1302853d0a9214e22fa854c7091335429e4518537213a22ca4cdc4490cae194433e899b0a6e167c2a5854d116622dc36188a308aa22fc453909d97a6136c6b3c7151011266e2248651006a00dc4cd8d671b2222fa55ec4151579359e84e88c3133622dc2f588af0892195c01b85c313c222cc29d836f1146115420a88a7157b186c7f79064933722bc84e88c30892195c0398071006e2af445988a321421154453835d1ace22fc85185b50c86179c2a386651335359e84e88c3157a22cc33284490cae19443618d670b6a36bc2a083770fca1a44705ca2d1c15427633e84490cae00dc84e88b70b3e22bc45190a108aa229c8528627117d42962de90a389b611ec5b5c35d16d215043268b6aa13f021c06e509da13a427a850c34b06dd427e44f8b9f80e201bc5cf509da13a22fc30b86810cfa19440318051009e014c84f86f30aea34cc45988af0b86)) (q (ReplayFast.packedGroup 6 0x29dc5d788bf0d16397c4158cf50e9620844cf8a2d0cbe018c63d8c550b9200c44d487b9131e05d428585330daa105c7a9839317f531563458e5f04fa122c32f80630bba31545f14c7b88be22ec0298051009e1c64777848b04fa2d944118a77117e1a2c72f8821133e197c03185c31aba177462ac4df057e26a4433889b0822263a5d7c43d111e14fc038806f006a00dc22482cf0d36219c44d8baf21360cfa605c65f081a17cc7f94baf96ca20844cf805300a2013c38c8eef08be22ec13e865f1941219e038806f05120bd419c443d80a6014402787191dde117c45d843d113e1a2c45f82cf174a302c5d788a716ca208c559865f00c6321c110822517f6023c433443d80a6014402787191dde2ebc4538b6510462acc557845f1176197c62a889b04e210f41124c5585160304622ca95113d2ebe2488bae981f01c4037806d134a089415f80870672366407d4baf96ca208c559805300a2013c38c8eef08be22ec2248bae98172d944118ab300a6014402787191dde117c45d847908fa11244538baf884a3114112808708b12d960298051009e1c64777845f1176197c43fc66d18ea19bc23c8c45114d1c6638c88bf0b7a21fc453845f1176302c51ac06f00da11e42458c7a90ff117c45d847d0e3222fc26d845f1176197c6898c408e33117c45d8719114e11f432f887f0b6a302243fc45f11761c64453847d05be112432f86cb0e162d9238cc2df0d9a01c40378051009e1c6414b900320960ce410783148e330b7c224887f175e1b2451a865306ae1c6422e4baf8a7e11243668035006e2ebc65685de975f1a6c3588c4c946b112422f88bb00a2013c02986c90d961a6438588ab116e1414612487f8a7e112422f88bb084a11541ab888f09160b7c32f86cd006e0dbc1a2866d10462abc2a085b50d921a64745846c88bf2ebc45384490a7e00cc01b8c0f10fe117c87b870919ca22fc2de8a3488bf117c22c842906dd28d60298051009e3bbc01b853f089221fc037806d0066374482c8087014e0d5c0658c55183633cc449854504da28d2672c8a30e1a22dc20a90890e1222fc2de8449175e229c607829919ba1a0c447859d0912224c82c835719ca377287acaaf0a892aae1268aab0355303e5d78c0ea1132ebc453853f1166422487a50f79d622ad4053487f801210ac43f50f5889200cc01b8dd1091e416478a8ab506de43ce00480a6a1131c243869088a1df320c78a80c8975f2ebc45f85bd09b62f8c41b8581172e228a5d7c70900a601440278ca71dde01c403790ef175d43c613c8c1aa1df09ac152888f0fd6228a5d7cbaf068543b6345807100de0d041a182eb057e43ae65c86d2a1d3136c5f150e787860ef429a4f4b8a123d2a872c4271155438e1078c9ca1c31a6c4d050df885a268286ec18d0479436e2658c40936326c432e50d98322075286bc34d070d43562db8abc99d333a423b4cf3889201c40368051006a00dc82c8425091e37441b7834508e633446798683032216740d181caa1a7208c868caaf1ce9433e03980710b6a16f43208593115d433608e8b5ea197197c63f50c98a023062863c4e50d5943162718359087d430e037806d006604140818075015943060ce8266838b157c2b281c50b5942fe41190bd8b7a2e2285dc3010de92de603980710bfa2de285cc5950cfd42d63508c94a15716e445f50998512378a73bc435023a1a8425e4d5d8b862632623c3570abd30ce3328d5c985f211442187c714ee10fc3548b1586ae2c525fccad11ea92ece350865c87db02a412143df87be0fb430d4b938cbe19b24c0c59713012dd61108eee96cb264445b49ff8cbe306218bcbf9114e2e4c45788a306ba0c5c45d8b65117e1124328847d16ea22dc4ff867510462abc2a085b50e161b0a4ffc31711762dd445b8b65117e27fc44d826b00e201bc3858c2e96eb0c5c45d8bf9114e11f45c988af11460d745d98b65117e16dc5cb89bf105219b433a8c250cc609ac5ba88c297672ecc01b8c4711662d9445f8b930892194401a85012156230c6b885df14252ece5c98c47116639dc5fc88a7115e0c5c45d806f00da01440278053216a223c85c88b7217630cc07d8bb30cc6226c1428eef1146426462f4bb388f242d44478b931cee42e445b90bb115e2fe4453831711762ecc3384c33988e22cc05d8c32a177311c4598c3316ca22fc18b88bb00de01b413589ff01f602e444d50b9972622bc73b8479062e22ec037806d19ce16dc4df8c091052198c33a889b04d642de06080faa16b2fe418b80cb092d417e82f866ca167090403a8ad6a16305d429750af898e22aa623cbf9114e0c5c45d8c47172622bc18b88bb0cc22fe44538bb30cd942b61a783869b3701f45344d659f861b0a656c70b0ec9301e13481bb04c52fe601b8b9321422fe25fdc99b0cd92fe65c98449115e195c22e871908a92e4e60388450a6e2d9445f86590ca22fe45fd88b708922e4c65688c29a9b0e1c2364b93862e22ec29b88b30cc200dc0298539075a2e4c60c4bfb80e601c402880530b9a190432386fd0c292fe660388450a962fec45b8449062e22ec29b88b30cc200dc0298539075a2d9445f8bf911862e4c6b28d338d221b425fdc53711660c5c45d866117f6415a603caa7062e22ec29b88b30cc219b45fdc479089234ca5b2c44916c92dce08e82ba96cb) (q (ReplayFast.packedGroup 6 0x121c13886709eaf21fc038806f00662f8c262833908ba0a840534e8b809622bc461898d10fe33446758369001219540198e8b1e262f8c2628f4388aa117424880a69e27199c345804b115e165c18b8831145a1b442f383830b113a2e028804f00a614042828449211d33ae44f82191b11334602588af10de0da468f498d931a227a5ddc187177532460c38a37852a08f251ac04b115e112451a845d06d2362251ac04b115e00cc51a849508a2347c0534a35809622bc2cb803314e228dc15380a6931b230c451887f009622bc2cb831700a2013c02984490cba1a844558e8b0996263445d8b5b1469263634584870cbe263261dcdd100ea27ba601c6a121992ee634f865c96db11242808a359ba2123c3418cd113dd286e03185fb131d21fe43f88bb143622cc3308893146a226c13a866f1042267c41489c7104629dc3468bb90d5209241758bb50ada230c2f38b6d0df128d62128661062e1a3461d865d1806225c5dc8a350cd92ee6028804f00a62ee2601c051009e014c13d866f1773208c53b86a90996227c35088aa943721fc02588af0d4a0c5c01a8037177210946018a1b041e0da40c58ee30aca164c2f04c0391760c5c32e889f00a2013c029869f0d42230c455865f09962f8c41b8aa7192219b25dcc87f1176224c44d866304ea19bc4118a770f8a21fc45d889b0cc6224c13a8bb91186300c605c5e70bfa22dc6758ff29807014418b804b115e066c43f88bb1126226c13a86630cde20844cf858b0b2622dc601824d02ae0922601c89310fe22ec44d82750cc619bc414897f00c6138478984df135217b44c74bb990fe22ec449889b04ea198c3378821145a208c53b80630d162f8c5b384df09c22ee445b8c0b13552ee6027805100a6132c455909b09c2137c26288bb1126226c13a86630cde2084516868b16ce018c5dc85f913552ee602588af0b261a2c02980370da2140444f88750d42300a43fc48f009622bc4498bb914e222cc43f88b70b3e1a0a43fc8a310fe223c2448449082a33746c84bb9912621fc447804b115e228c1358bb90b3e165445b88b31ad236464058bd29ad3007c82d4bb997721c0c33e4bb991262ee445b88c30bd6228c20a887f111e1224224861b101633763d48bf19ece41625dcc04b115e01cc038805100a635a43868a0f17e121fe02588af092a21fc45b859f0e1a3b4243fc05300a2013c66e8eef092a032c02588af114601bc036841501120a94461810301621a0c2ca88b30cca17bc30d880b183631ac136824c81131c0c758404b90fe012c461870301112e2e4df88391881022643f8089111e3ac443f8bb917160224667c88f054a430a5dcc87f011232025c5c87f01122ea44474a0385aa1b2243fc04b1186280c37f88bb0112223c45f8bb90b8621fc135828b1136198c643487f977222fc2e188bb0112223c44f8ccf171621fa667c6630e92226a43fc05300a2013c6678eef10fe22ea667c089111e012c4618297113e0bec56f4bb9916e012c4618705140722ec02588c314062ee4656cf57113d31ee2168a26979b42fc33a4bbd905219ba5dcc04b1186014c028804f1dde2df445f8089111e2dd4145889b217a198c6674b7580e201bc01a80331e860d0a501c04b11861a5c29f8449117600d450180371b21280e50188b30096230c451848700e201cc2fe86430b6a1a5c379844917162f04028804f00a63bbc1808b7d154a226a501cc9111462f9c4118aaf0096230c34b853f08921b0c2da8541172e0d5c45384251779022644f80890096230c8728b9e811332b44df8089117e20e48244089a1ca32b44df8829011222cc5ba88bb0916280c5dc4b758096230c34b844921ca32b43f78a5b00a2013c02986c7057e31ec5ba804b1186439434b84491799439665689bf10520224459804b1186412c38188baa1370144027805309b6132c87288a6a097122c5f34cad995a412a844c48b0cc235ba825cb85117d3d5e1648b9e9b330bec3794d65913e014c028804f1dde021c7b18223057e33ce17d82b699cb177444f82bf0e0a2e7a656cce7116e012c46186fd0d2e11246b24bcd979a1b1a63dc051009e014c66d82df113609bc7774bc18d2e1bfc3b240898112228a5d7c431085e36225bcc357177d2ae6107828711011c664df8a2281132ae445d8719116e012c4618cdb113602245bc8893003e2de44498b9b9596339a5bcc04b1e92230a55cc53f0cd61c6455c85af0096230c038806d006a2de444d819706020a2484c81cb041e06425bcc719116e1224331899096cb02cc06d4ab98e3222dc5cd87e71a811c6638c804b0e0a230a38cc04b11861c6445d85fd00e601c4322859b112609fc00f8acb00e201cc02588c30bfa21367e186428e331c045bc445f86022d4a21ec26b04fe09f444988970602083c6f1408984e609dc4498f491175012e5b288290ec2208c559805300a2013c38c8eef08be22ec32f8063087a223c245827d0096224c6438bfb044a2e9c1e0808910991ee65d388a68097014c028804f0e323bbc22f88bb087a223c13e848b16ca20ac67a8821133e28b44148b19104629dc32f807100de018c44f8baf117e1a2c72f87b9009614245518ab91e4e1b4417584df0e5e1e4417785bd0bba0afc19c88a31eae033c5e047b988be22ec0298051009e1c64777843d111e122c13e8b651046) (ReplayFast.packedGroup 6 0x13c029848715fa2a9c33a843d1dde09ec33688930cc2165c459443d890e19d41358449009622bc18b843d114e109465b845511361244107888f04fe224c0c38565047a16d416f8b9f8d5e22fa21ec4870cea19b44348b930cc622cc461889b087a313c56a4afd95fa16d44228b9f21552e96422868b1536197c3ee80631ba614cc4d48f289537197c2848a9a973f112450988c316df197c5b6c4491426230c028804f0066014c01b8c190a0a14044558699085a29a425c86c9075a0b3c004811e94271a5c5094afd90161054357861b117e17ac461889f146b1bfc6e349b1906e1f124c6c4db17c6197c6144867906e32ea425c70519591abe3578867114e136c02588af00de01b403189b11176263414c8893114611ec51a8baf109620dc41c883b0f5225fc67a8aa5116e105463985350a020f7c0a9898f15fa007c447849302092bf623d806307320e6c1bb8359135211b40bb8c80954b167c5044a3590ce229c02588af136222ec451847b09b61a9418b8035006e021c51a884b106e1f1c22283570ac615942cf85e0946b26c445d86af0532228c038806f04720d0c381870d1096230c45b8839144f10544bf8dc093631abc5138867114e136c23e884b106e1f1c553887f1362021c5d849b184d6012c457806f00da09040c3889304fe09d444790b7113521fe23e86749097289c43388a709b60c5c028804f00a61aa47118689136222aa357ca350d5e09ac43388a709b61a944258be311861c0c5ba484b8d5e2a94135805300a2013c7778867114e212c44d826f10fe223a425c26b00a601440278eef048e212c87888929097336c461868b009622bc7ea88b7048e20c451688370e6601c40378b5b116617bc36982eb1836212c19c46af954a014c028804f1dde219c45388bb08fa344c43388a709b61abc44f82bf17492a960298051009e3bbc02588af00e201b455288bb04f609c43308893113622cc2cb8b58954b192c0298051009e3bbc43388a709b62a944478b9904de1f1c44d883716d92a96135887e946b2a9445d889f146a219c4538afd08f211fc6674a3580a601440278eef10ce229c26d86a50f9a1f1c52d883717c6230c51a870311262e7c5ba82bf054a2dbc4474b6d90ce229c26d8cdb17c6230a57ec89f00a601440278eef144e219c45384db062e2bf40468b991eaa107c5d988aa95fb2a9445d886716da223a552c867114e11f426d868d1821289e43388a709b601440278053144e22ec23e8bcb1dde227c10a889b04e230b45524a279796289c43388a709b6012c457831700a2013c0298eef187e2eec447847f011a300c605856306ae3c145dd888f10ce229c0298051009e2bf47774c0b809622bc2cf8595116e228c6c888b298071ccc57e4bbb90ce2db6152887e944f219c45384db00a2013c029898d1dde1a3435488370e662bf4513888e95fb2e9c1378c3c946b263438182a316e9289e4c682a710ff124c861486790fe219c45d82a310fe219c45d804b115e286e2478e4e931b012c45785a300e201b45dd4867931a22cc028804f0066014c3308c0b1dde2db4447848b172a28d413e8823104229dc5598a2d1c4622ac43380a71ec601e450d86ab057e227c3508c03056e140417582fb0daa230a50dc033014e01e4344868b1aca230a433c04f00a2014c4c688b30cc22db4447848b18163bbc5ca882314ee388c4558427146a0c5c22e8ae915fa219c344868b1186227c51389a11f65219e5b6888f00a601440278c0b1dde2634459866109162e544118ab304fa29dc72c8821133e28b443f807100de018c35486ab09be0afc44f89a90672219c17582fb1136092c46180b314361b4a57ec87f05122db44c688b30cc2014c028804f18163bbc4478a3509162e544118a771c4622ac213845d15d220844cf8a2d10fe226c57e80c9144e230c345889f18aa303e2848ae695fb013c0288053131a22cc3308b6d111e122c6058eef172a208c53b8e23115620844cf827d146a10ac57e868b1186227c2898c0295fb013c02880531c4622ac35582bf113e086457e80b119fa351a5b6c87f0542012c4578b6d1b12263404b90a700a601440278c0b1dde22cc330806f00da041407d8479017219c444d882310422acc4cf8c0e98172db443f804b115e061c4378c0b01460a6c1204c0b96da263445984250cc2223c245866d104629dc18b8051009e014c60586a9099622ac44f86a11a09302e18b86891a092db643f804b115e1a9418b8035006600dc00483690852112422a845d0922029c0c385630aca16842f04a35946a20dc5538f50946b13145f186af1186227c15f8cef173d263643f804b115e26345b6800906d210a468f8a35117600cc69f8f4296db21fc4c68b6d032e226c6c49095009622bc2cb8317089230ec45d8cb70cc633446058588987730ec6e28dd10dbe01e432e4cd190fe26345b68377032e226c451804b115e165c3528317006a00dc2438cb70cc62a944148b1919a222dc20a839506ae17842af4cd18d1a33925b6cd891146012c45785970d4a0c5c038806d006a00dc0e9858b0b1a09ac2fe8377116e178420a855f08920d5c5b688bb090e361c33a4b6d98761b8c6e2498da11a227c02588af118626340298051009e21fc6688eef19d60da400488a30b2e085444d86671d160ab41578f57106e3c4c5538b6d1176)))))) (q (q (q (q (ReplayFast.packedGroup 6 0xdc2da8afd116e178430884151d922d6c459423580c608d43868709049d08d60318235116e105402588af00da0da4453847b068a00cc1ab805100a6184476488b3062e0e6c78a8e1b1ae6223a18bc0331186199445b87a50f5228b44058b6d17a622fa11ac04b115e01cc0388d2c8067012c457806300da0c5c03980710e0600cc0048349071a197434b88bf0d5e16d411a438d99b6112401a8037071a2bf42f08bc1146a086a1c6c703009622bc224807300e2284c45f86af046b16e469688b68067018c02588af0e0611240368033006e0db411a838d0cb6111c2ab8a1316ea19ec22c807921ed111e03680371b8a0db21c6c06d006e0db40318703062e01cc038838d0cfa111c32e8697117e2dec357438d80c601b402588af0892155c2cf8a13049f302c45b42358e06012c4578299156a21bc33f84510ab60902031c235117e1abc0318cc680df109432e406380c6225c425806e846b01bc11a88ba80df22ec461824f1186018c44b838d116e01bc16f870b13ea3132037c8c3071a22dc45d865f090e01b4028804f00a622fc345866d104228b440084490f721b442808505115610b403747b98d5e179c2fa90cf11651dbe8228408887b1414265852c871b22ec32f8487172620845168b6d1815018e45d848700c622fc11a88c3049e10f445b838d172510f645f804b115e01cc038805100a61c2c68e8642871b208451688bf046a230c5b7824f890e16d457e88b7082a2e4c2f58b86846b012c457848700da0d5c18b8c490892284c57e8557046a22dc2f384150cea20a458c839506ee17a42c488b2846b121c2da8afd116e105430d8a290ce9018e45d848700e601c435785b500c62ecc45b870516fa190c66286750bce338c459406391761abc24380631186197c345866d104620845538a77145a397c11a88b7082a171c54d8ba51756142c6c542359176230c243865f0cda2084516889f049e22ec461889f0d5e16d4243806d009622bc03980710c82164c45984490bea1a2c32f8051009e014c3688d2b0469093e345865f090e01b4028804f00a6179c3688d2b089208d628088ab085a1a8440084b880df367c25c406d871a012c4578317006a00dc2af85b515fa22dc2f08235117601b421e882912fe093a036c76f11660c5c02588af071a157c57e88b7046a22ec20a8035006e17842da8563089201bc0368051009e014c7778b1b104620a4559897f0c36179c2f585890b16230c1c186971b122ebc771865d159a06cc03f8079113603ec22e82710f72223a58dc4870cea2e4c62488c28edf0c5c02588af071a157c57e88b7046a22ec24384150b6a19842f48b1b0c3508d618b804b115e0e342af8afd116e105401a80370bc216d42b184490ede22cc5e28235175e2d6a11ac6970df61b1c33f8235187d2f16224804b115e2ebc5ad86fb1c352d6e45b85e900a2013c02988c30cca1a4430d8809100e1c9c51685b318320e74280850517891dbe2249059114e00d401b8317009622bc1c6855f15fa178445b856300a2013c0298c3b1dde30f45ad8c2711360e0c6c48f49118618442c581b30d06199c028804f00a600dc2498463111e023413782250ede28b460c8505113e21c44554c3d862e012c77188ae987700d401b8317009622bc1c6855f15fa329c2f04c2989260a7c3414c27809622bc18b805100a6163476481b30c221bec6f74c1b905219b258dcb1b1015093e20a861b1dee179c4618bc10dfe1a5c12786f0981722fc5d9c5b90d5d2b7e10a830b04c10e3602588af15be22dc2cf85a10b2622ec449838d04d609ec13f8275112e223c44d8a23841e030483c438d95be22dc02588af0b3e22ec2c988b3090e168444980511766225c0ce8c0b1822226c5118661090e0e340588e08871b012c457831715fa15945d7806f00da0e3432e8233045a03ea1c6c06f00da0e3414b80fa871b0c5c5d78661090e01440278053010e028c04a88a71b1219cc41188291476271c2b78377071a0d5423b8445096a42ba608c20f01820a141324c0b9176121c4478c03803e288e0d5876114452ece56f88b715fa012c45785a117652f2e060828b21812ece10e804b115e0c5c01a8bb1831615925cfc4251386117257ec04b115e16d42e68b9e95bf012c4578afd1176168c2ca8bb10fba202c4228adf116610545d985b50bd2186a5d9c04b115e0c5c01a88589517007c5458ba695bf112482c88a71166224c0288adf1136083c1438bca95bf112482c88a708f610540318adf111e09cc00f8ca7117e1abc2e384db18e614d40a98177135206ac3b18a0b07320de44c74adf853e19a46538fdf117e230c34585ef0da60bac56f889e9763112457e88bb20b2012c45785951166168c4498c6117622ecc601866904e6223c7ef8da51185300e13588a71166014444d820f1797329c66d819d20f222fc4618c4309b619942f7823f1b9243b25d9cafd1176012c45785a30b2a112482c8bb118d61d7c4498bb31a96306a5ddc20f216641e25d9c04b115e168c4498d49009622bc2ca88b30cd201bc036829f092635840814bb198d61d1c45388b3112601bc0368051009e00cc0298eef17622ecc3348d69049a223c058849301fa309c056847300120e1a5d9c89300a601440278eef176211ec44d8c1b011a007c06c80b1051a31125d8c26d21e12bf602588af00a2) (ReplayFast.packedGroup 6 0x15928a5cea1085e11da8a4d147182245242178018a29319848a08285041e3b6c18983110d5e146c0608c11228e11dc1bf8018a28f450405c8ad4a28345048a2c65f1261450e0bf8122a2830a1410782f51db53cce1858f32a27f248c48889470e52239a89ecac50a6144ee109881ea273079410651378d6e1c2489b833f06760a944ec82b8a26f0f5c35b81db226b1f4c022513385460cec19e820502860112898c28b152944be2cd8f2aa25b0c14379512b91361bcc3018c42a253027c11f5127832e0992892c4851729448e31d863103c5448616e82db0089447e6e89059028a0f54022511d84e209d448188ed030e3f8a88dc47d084a251a586c5a9161944662478d26a22f19843318916a22b1a54492510b9512442c889c6c50d8613cc00051118d361972887c3110332371c32a82609a6f17d469b510d8d8e1b0c885c5d3000144262da8beaa20f18243795105859a0b2c022510385b20b5c02251018d8e1b0c16c8a84a1ff0e7c4d550fd85ea098287dc26b04823a9a512c49916962892827c4c712ad00ce019904ea0df00cc8375073806641ca81ac033206922260198888800300cc0004e1d80663872542c03315092c460198b10951f00cc5474ddb8066376a6eac0331ba936e60198db8967700cc59d4d938066364a602c033180900160198004800f00cc0034ea180663a8243cc03310f12d160198b448bb700cc2ed4b3f80662cfa6d6c0331b5921de0198876951300cc5444a7d806629f2529c03314a527b601989ec96a300cc5a849b3806626ca436c03310d926be01989ae93e700cc4f949e9806627a2430c03310c100960198024804f00cc01349df8066277a022c03300892a4615d82b502ce2a424d1c661134619ba87cc69b0dfe0bec7f482b4a1ef0884112854702620f0439550f180662db400280070036163a876c03309da13a402250e58922116a86bc0a30282050c801865b08b1433e34b869912b543360ee8190a1870a3c76d50b78a72209a857c03300021b140ef8242a15700cc00388269b8700cc28b85191b85429e01990a70a3a146c00250a780663a84413509b8de62dbc134509580662d142f0508f8cae0f541eb845ca11b00cc0c38ff10ac60f548375081890219b2838c66913f215ba82fc03320e1416e0f081df0489412604f82971cad409626d8c40a01f00cc2198045135e0ea425c4fdd8066001c3eb4b7d806609942c68b7d0b153f3e10a89289f8f1a7c4944fb38b723d9e65d8f619bd6186a7abc3fb1e8710b42618c7b09723d0609e8c4c9e533c4c2388425086202a2789c07501910cce0b783329ddb398c77685328f0b09b433485470fca1fbc4fc899f14b615b42b78249049a088411283eb02ae04c46c587849e0b19642c68e5b1dff07b40cd4ecf842e27f4143807511013b1627484c09d473a2c4bc868f12b53a2e345869312b1389e4b8868b12e538260198005000e1f42001c2a30e1a000a6ecc0c504d1373610c881a9b8f182437c4da38cc211f469584c7084217bc6d14c4d82ca3132680c4bd079234026b9c16f1ae537062dc89049b4b164c2c54d9f89a22f8a6c8c48106ba0e526c4c5011b0f1a4436a4d7382ce29a26b4c27711ed359634a87169a9f121c47d4d49823a016211dc68d0475351e30186f09a7f07f43214d2d982a1b6a692c0c300a90f161f783c49a3b046402a4d138d162f8c3338cc09a0b27844824cfd83262d4a677c83719d716042a44ce5818604640424cdb8332162a668c71710861b6a667c68d19823102663c8370b022e12662c3fd069132de83288fa995b24142f5890a994f0664146826099173abc60c4c81898612e409e811e98ab00fc27f4c4f9256170c4934c4d80fa047a624c0330dea2df43784c4586ba11ec6924c438066001470e4c3fa13a24da61ec3c9075930ee1b984c3097204f4613c3d309fd302e05f847097cb064c1304bdb82da2dba5e2cabd127d2ece0f7860e975f1a545334ba58066001c002882c96fb05ac4ef4b7b861a24325bac5811c212dbe0f68b6d8066353a5aec0330a3a3a840028f310032005c134478f8b861e3a5a6c2790fd52bf63328afc94c71654531460d842e2d32305c0330272011227dc60b00be183227bc4f7008213ea5adc68b1e812c6e2418f6090bf1a3442f4afd8d223b3a51cc48120bd28d613d8c868eaf019c3ab4a0788523a8a461c65f0da122fe2e78fc6917710946e648b788f63bfa459c65716b922be2fa9024914f180480748a380d6281a44fc6931f9d226e34f8dd8912f1a6c84048938512322a447c5391d8921be1fb90d6909715445ed47e380fa3f723dcc30b12511abe0198005000e36da224c033000a001c443444791e2065c4b4438d812e02121a4c0330fc50c5e3a687cc846b0b3c713407389b63c0a038c1a303a501b6140830104c100ce01988a280c70afc043823e80a71a646ff40518d422682025c087088900de1a4842506d900d65538b92806701b402588af006a00dc031823506da00cc57e85570bc2013e3848dc48067018c02588af00e601c4019859f0e1a191a019c06d006e08d41b680331186018c2248357009622bc028804f00a622dc20a86910bd62ecc45f870917ca093c34c8e1b1d6222ac449888f0a0a122436b8a391bb9093e38486c2846b08d40368345069200cc0318449009622bc028803500a6)) (q (ReplayFast.packedGroup 6 0x462606391468e33065c21b884d0cd60184506831122fe216c8b1902f0b1a16442cd8607228e1bbc0038475103a201400584790e3241928b1d1950a360012817c53b0cae065c8ad8bc304ca0a3c24b4a4580c22834188917f06163824303851b0b22465429d87d0941b01841348dd9228e458a4fbc48509022332030c31300c1213632f9193109926065b7858c90b714dc4c0484d84a6197c330896d0cd6216c522884d0332065c8178a0d23122c5c5b68a57018e11cc23b847902d227dc771849706d21144042881e93ef197c47a896513ee25028c4c65f0cc225b4426819711ea216c5228593128225944fb8479091a11cc06088dc93ef094c32f890b04f619d4601882311ba2abc0608a6d13ee253a506c2530cbe242c330896d109a065c47a827b10b6291429d85370b0615e440f8965018a11cc23c8675104620a455787610a862e140d385b512f207cc385863e909b216c52282530cbe242c330896d0cd6213432c86550b1a16442cd85930c5e17fc300862d11ea25948cb827b018e0bfc239847704ce11e40b1828b0cea125c19f882314a60afc53b8bd712f12136522865f0cc225b4796884d232e0bf430091a7141a09a2426c65f0cc225b452291a10516237413585ff0b1e16444a085930a7635044b28059104637648ca8aaf063e0c8c1f9884c9e5b031c17f8268948b197c330896d07063cb48d1909911ea464432f866112da25041c18f2d033246646c9485b8cbe19844b6885b148a031410b91a7234a250447a918922fe466652b8eed11b9462632f88f5018a2504536847323122372522c65f233629128a2c01f1cc5450661b8822948b197c330896d10b6291446e9141228a11cc8d2894108f2300c47a5145a282094c32f890b0cc225b442d8a4511ba09f440f8b79032e450e8cc88f496f3456c0588a4511ba25cc2c6859116f223d433589410b5e12345548369111e021c32e845d079212bc1fd83ae96f3031c8ad85910b1a42642cb82fd1282259470e8b791a81450632f8661228225b2522c0c1228229b242dc65f12e6253c42d9143148a40be32f919a948b094c32f890b0cc225b48a280c122b62374242902f11ea065c144909916fa25042cb8a4512c9451632f866112da469447a902f228a2372817c2530cbe242c13d902ea287197c129890b0cc225b40628217234a23d413d914311ba40be242902f0ce9450e0628217234a469c0428009051644c452b8029233e03ec602914290b7197c4a78253121619844b6808708fa46ac0628217234a23d413d885aa357094c055865f018245128d4c3830b21469e10b819905fa37628d2c289224d468e17f82fd22fd46861328261018e0bf48c583851885467e7968265018a207a8cec0c522b529161ae864b018223740468a4520c9466e10a8930a2ab131c7815145a26224c28a0c383103d11a60f3864284a7198432f915512da11a4129914102de45fc1839144a28311ac5304253a2aa197c330896d2326094c8c088f5228223748ccc9411ddb12346014a15827e0602442c88f0ab642ca129c65f22824554234816f142a0d2412f866112da0664602895b032e094c8cc820f0cd611cc7768e5b0b12207c29b8885092d3bb632f88dd091623d413f83db0a0219844b6866b0af2466c33a882910562c6467a897311ea230446e89410b5e125c00f84151dd214fc21b8eeca337164c24b88851102207c2288e86942b197c8aa8469233219844b6820f0b2214ec40f80c5142946660b7840103de465e0028007103d2de61fd882306aa2abc5bc5195818a10c423b4469a2aa197c23482f51261463e17f8349041e0a0417e8c4304c9462e062825f231a28368ad859088d3197c330915512da450446e918111ea462c2349195141a11b423c91550cbe45048c788dc941b0314506519588ee464e2188a0d885e207a234d18111ea09fc107837707062504246801f08d209a42c2881f08622f3c6bc894f141a2592234c20f018a11a48ad865c941b0d745068d40a323376440f518d8bfe1804621518b8cbe45548a0866112da083c8c5828104c1462e46e918d0ca6460447a81991b26462c236518f980625028c6d18111ea031c70a918b9282462623c8c02a2ab45540638ad4a30f1d840d651858a3a031c02d8587229611dc2188054a30717f438286f6a303083c1418de2a2ff0e0c1c28005003545f68a58477086236da8bdc20f0506449a8bcd0f1089215dc32b8476a2ef1bc480a865108ee0e142245155a2aa2b528bac51b16d945be0cc8d9308ed45568b791550d3e083c66951558cc245544945173874a100c1e68354a2e30b740c04e018d3a38028b7c66122aa1ee28b6c147015145ae30286031c3945a67998928a2cf0dfc02c5165841e0a0c5f25155818a451c8aa9163a2b616448b0c383002d457e49b8bd7127d456e29d8016a2ab451c0629141041e095c12f8199032e38746c980170a36396c37b915522b5457656b80a9007e06328adc66b0e0a16ba8acca771c45455e6a88e22955309fc00f86751552036241ec74d1079455628d842f08da14ec33584971d32223c1b483a5229a0112601c27f1805454e400845ca2a3075c106514f83320c446e386510b2145060609140a29306641888260a28f181c3048c42a28345248a39141050a083c132826303320c4c00c83490702452a8a6c18920de) (ReplayFast.packedGroup 6 0x2dec700891309963ab44878029082a121c7b2867504d609fc74b8ea71f6a24442dc8cbb106e20e441d87c712fe33d47aa861b193e14d42f6815302561d5a7dac4250922028c376810508b20dac0bf84fc9ecb004c331865f123e445c3048b7b1c02244c26586eb17422462756c6630026197c48f91171ffe24743758919122a39be2e18e539aaa388a611c9150b6e24625bdc65f0cc6004c5bd891e97ef16442c785370b5d213605d84768e3714dc2cb858a8e332444376c42501464392375c65f0cc6004c48f91170bfa1c14375865115921bcc89683031e611bae33180130cbe247c88b85fd0dd6460c59483051e620e1458b85910b36066a375c6630026197c48f87050a3a146c798889b12191ba60f5819a8dcf14748ba46e38c96308a36ec0bb01090d8634f890c84a7085c118407382d21c6a009c01300e6213412986630dc61944329865506c20f0436e831106261bac8bb825f0e311b7637b918904d246148b743c18ca2147428d86ed0dd228342244361909a198c129807300261b8c34f86970caa197c33586e10dbe1b741e083610332453c887826906ee09ac06091831cc219d44908823105229dc58c86e70dde23ca373c69f0dcd1bbe46d8e6f12e10f06426866304a601cc00986e30d3e1a5c4978253109a01cc00986630dc61b8436f80c71c2a11e432a826304d63544129884d00e6004c33186e30d3e1b8436f865f0fea132c65d918312550d863318253109a01cc00986e30dba1b7c34f86530ca245fc23b846d0b12030447c807306c209ec7da4361909a198c129807300261b8c34f88e3109a198c129807300261b8c23c867510462acc414876114ee2abc426869f0d2e004c32f83610b2624841e086e78fea1b9671b892a8783300c46d4361835e249c0d585470a860f0487b879b11962d8400f83608dc71b9428e851b0dde1b9c3718a0d16ba19642244a0d8a3a146c5228199141a19644ca8590941b06645064a45842e00140cc8dd88ddf1b9428d851d0dde031410b80050622426a377c6e50a36147437786f306160c4470446ef8dca144c28d851d0a02179c30485fd0dde3a845ae8eef1fba002c32d827b178611e433a8829105625fc67a881d193e10542628a9f0c363ab45d246e597ee1b945224bf7a32a2fdc188831322fd2fde8ca82170df2161c6ec46e58dca1be46e39189132a11dc8a5865b15bf006413446e586220c4c372917f15be016429d919b04be164256fce1d22f1291656486f50f730c2c188866186263822009c84d0cc22b7c5fb896b00261a742658952802719843dc8967002621345228aa18e0a1bd2522c66114891ee63308bf712d62b7c262801304a6240c03988ed04f6213432487b91542132c33a895310461a7421684b91c0229dc393839d0bce394c35385b29ca719247264bf78026467a56fc01304a61984481807311da09ec5508bf70cc221340098adf14ee24a434f90bb0e0a32ec4b34adf8cc221340098b2712d52a8623c848b22363d92009c2530cc2240c03988ed04f62134280851312a6004c4b584cb1542208c56f88d5018244c44944adf891619d2550c64b0c9229dc3e086ad09420afc49481071541004e42686610a36147435783110a26254c2808253120601cc476827b0d2e004c4b386ff0de62dbc42a88d5091619d44118aaf0f82339c4ae8adf098a350650986c705c62a1256fc64b0c921284083884112512156060828b04cd004e34b8605002501ce426866110aa01cc56f851d0a361abc8cc8db695bf01cc3308855109a2b7c02e805b018e0e1c8be4adf8cc221540398adf070e46546db4adf8cc22154426805f00e624a479983ff22c636da522c7b9109901ce3308855109a1ee43308855109a3f1c426866110aa01cc4a38a4505122b7c4b586ff164e455428e8ea105c607fc0c0834095bf198442a884d05123504750819315be24a26a0c661109a2154129890300e6251c8b48a4511aa09f47e78009084a192423b86f9018e45ac4b389391ca635028b4c2bf19c224a28aac6ff164e1b1c19e851d16c540be0c982689f9f198442a884d00e6251c1a784251f9e3f1c32e4fcf8cc221547e74b5188b633b40534a4581823bcc1478ea113a7064c133485590aa213243dc6970cb921560cb8a45042e265432c81970b22462442a471980c2283418886eb13a501ce335884d086e094c0398661120621ec5a8826b0e312d460cb8061224e378c8a49189205e274e8bf859090f7094c0398663109a1984481821710360e0c43d4073909a094c331807304d6274c0cb8adf06022d4c306887b07062a5a4e9c07304fa09ac21b884d04a6198432488d506020304898860d2186099c4498d670caa2a5c8cd914b068a3a840be8b51164e05c4382896b13a6259c01d80fb12ba06d40de856280e72134330871922d2030446a9155233e25ac3258072a2ab192c289915512a5467e593884ca2d3198438c884d233e00248cc9169232a14748b15169870e146c1ff9168a33f198438c8437109a19ac8cf83130a3a36dc21784712342430c24b51a18cc23f3a8cfc7190cc221346db88932337001c1bf914aa333085c18881931bb140be189831122fe458c32c902ea32702f41334719909a198c38c821710f626561c1801a90f7085c32c819710b626542c8859b0bce18248c4914b10f620148c8d0d50015))) (q (q (ReplayFast.packedGroup 6 0x49264118aaf236e485a51ad1b523fa249c497892d11c628d447c52478bea25aa921c51324853c36493892d1e1a24aa922c3cd0835490e8fc869d2483109c7c884b8a47b01140c781e2a45f167424e51f9a3f248f41b991e1245e1a841b9923f885a12e291ed1f90d420dcc90884c1023a0abc8f18056a47731ac553866f0496246a8f1c34b0cb947068f691e3242e1b544228aa70cde470291cc20f164948de28b84b9246310cc21a8058a3f347e40b3888aa3f347e41b99231097548d62888006a46725944a78979007625ca918c16f245f14440038370a3f30dcc02d91f92422222c260522d8e16190a915c691126148a64b28bbf12e5489e00989690cca25da8e8c6d5108a16048e851db80ee476a8eed1dd125d48663328928a42b1a344975211886610d402b51f983d607bc02d921105d6194434e86990b22485417e920f06ae486428091f8a44b258c5df8970a43f39c43555215a43e07bc0f392150e1a190a911c665128e23b44ae893912062d3446a522192ca253c4a089791d02428a90fc6990ca248440f581ef0b221a74344805b05d60d5c8dd8013243214044f586d5108a1604553921b243b004c63a894ca43739d4493521986e6222c25d52179cf225e2445c37106ea00244455215879a0dd2909c1e703de448418e83cd0c8548461a28370a41f47ac48f866912d948364b089770daa482e5698b84a413208451686d51261481e8f891fd240b1b5451791f4a40705bc0b38801097540468dd801324061b548db8845202235da901d1b5091623728f2c01305d625948f28546a3ff39c48ff8962a403102c3f28aaf145a202436a8667121e3bdc48c4aef92ca25044bc88f511ba25cc5c28415003e122457751fd8026199c48d51f9a3da47e48fe86d5108a16042a08e7123ff16dc4b851fd92ba47ee50088aea3f325e44b689731cf21f944fc89a6a3db1a348f651f79d4e19d28fac92d23e73a9c33751f191ea25dc485827b12da25dc4d1891ea3a721142c091d2a3df39a48f6c69112f147ae3328667122d47a660e891ea3cf11f44a751bba37625da8f2c6890fca28b436a89eaa3c71f944df8a2d10521b543378976a3c305bc0b384bb8976194c25f51df925e238c51a8926a3bb24c4493892913c224aa8edc139023d47661fd8642a3af24b4009866d13d620844948a2d115d47564bc8d3712d5474e2a38926a3a339c4205c545124d040e205866c82030404081813f0159473e4ba897111e624744b591cd8bd238a28e5c699239326cc36451c7a2424716140823ca387136c4a251c192c239d44ba51bf86460c7c32151bd852e400a51ac5bd146946ee4b0896912ea22bc5698e74a36f46dc8dc8bfb1e9946e62fa895ca36f1b4c4228581154e151c3368960a36b25dc4b291b380262fea8d8c01314693fbe4a0896d1cf23fbc5e9478592c622f44b588f3123a1e1448451af92e634dc4b3519992de46644a551ad840a078a8d5cb1d0da9469e36a8ad30a81468616786c8a33f25c44bc8975184a258a8ccc4db10bd45f6487891917a6245a8bbc909120e241447e88fb22eb136c5d6516b879a0db28b4c0131b29458e135827104ca3cc28b0c6a1125d45562768dd0a2a725ac2688952a29f010402182e8a27704147278028a25309ac13e82771216247c1078e98a22f086415e49c1886a270280dc187052a09125cac01317293ece32b853708e611c41fe90ac82b305d4297815901b5385e0098e169aff07fc17e834096f7082c2cd81d296eb0cec19f828b03011bae17285d50d89198e2138e9f1002130232fd13b0485007627584271baa1b0c542813b028a3a7c8a984c08027004c331801c86c301148909128803b197c48f83610dd624648aa891d0cbe247c5bd8d7f16ea0c142dc801d1222243c2128649222e3ecc37c8e23197620242f38913098a1c9c2d9839d203544b61088bb8a22f2dd4375891916f6197c48f8d7f121e20e44bf8fb3882a0c1470c861a96eb1bac48c865f123e445c5bd8d7f003a244479883851ffe247421284771a4e124489689150b861f8c5ba88371882388c26289130d3a3a7a5bac6eb1232197c48f911716f635fc00e89111e620e147ff891d084a11dc8968b75122935fe28d851d1e61007632f891f222e2dec6bf83851e620074187890c978f1974109801a803b453c88b8d7f121e1204375891916f60e147988377086e197c48f864b0c9219ac8aa891d178e11c47d9869d122616e426886a9106e1f1c3d48aa71eaa19d4043826b121e125c20a817d01f600741cc4fb38df2179c26d84151f652f1e4878377086e195c329842d0df2392c2f3857b178e105448a8cbb162a20e28aac65f123e3ffc88b514f96f6445c6bf83851e62030c8b04d7f9afe11b423a842f0862005a6bfc6eb1232197c48f91171ffe24743248d7f229700ec48a511b8cb209026bfd11b229610dc6bf50e58a6e4392896c5372259452e88b85370cbe247c5bd80bf225b451c872511b8cbe247c5bd8477229610c441750f78426265258ac97f1632186c58a8394a1cb16442c4859703353f3e0c182449f8f11b42388385017e310a756c4250922422a5bdc013222e3ab40ca865f0cc6247c30486eb12321c6c48a8fff123a2dec70089130c923ed62658e449d5b197c3318013123e445c3758ead12313d962c08ce69d5b3ffc48e88e10c12) (ReplayFast.packedGroup 6 0x2bbc17a91d123da10b485485010a22465c00380050daa209c41a8845154e31d2854c6a11382273c25c42ab8d42017c0f392111002382c2608057055604541b392629c171a8421a90a89a1f1a8486f4b798d4227044e7923e95df144c5bc440b8816480c1c692651a1e0da42138aef0b2a44a418a805f00ae0e1c6e8848f1c1544a621382fd091e492492a4aef871a343c1b5842706d24994901855b05d6481c577831523a207ac0f38057252a44a42809167241224b4748866f08f209ac22c81cb012e009a733ce9108f2399c04b8458a49747444bb91a70cdd44a61c68d0f24ca480c9038aef062a017c400842705d61264925926d09712bbe90192590a9a0bac93a8427242a12647798aef1cc244a293ac2fd06d2480c2a6927124ea0162936c47924d94a4e2f5926aa4eb45fc8ca5207871a343c1b5836924ca4854901855b05d616842c99275062a017c02b8387252614049039295a242325e1098c96a527480c18a805f1002109c25d807d08ed49d6901925924e94a4618e81e2a4eb0e342c98d0f084e49d2687c38d24c2343a947cbb512d54a3635684db1c9a2522942c979129e25044b9909d12d9484e23b846d09261f8a904d1d123e9459e90a92089a1f49948b39215071a0bac687850124264a14902928ba3a248548bb91750daa21144238aa712fe4a24921c94b248625d2944d21d0cde09c48be5175a2ea25e2902c50123a2165c90252858a0248542d08593240d48169028930a4270e3493291671a1e480c18a805f100207ac0f79285242648440f381eb0ab616b414a8a4f250e009c890836700ae084c04a8c7ca42749949019167062a017c400921103de0e342ad9213250e49148df5287847a091432a91db09814a1628092150ab6153417585930b2226541098c7d012a398449791d122ea1b544228847154e25fc748893d250725bc8ebc5b91ded45d64a78977128245d44b94d0fa4060c5402f8801242207ac0f7854d05d62bbc25d8d0f15d2475a940d1f324cf20a44e3907ba0f624a28ebc46d08f2475a687c54d15de12642c9859124da265423c8d0ea3a3004c8fe8976a2cf0bf49329203071a499c2cf859524fe459c17e851123a22e928b3c5950b46167c27d828d0a9a459a939c65515dd459e25d842d24e62bbc8b3865520f231342338041083a100a933d20324b2499a938c6110891499e9339270a4db485493687f50bd624aa938c38d05fa49949389274a4ff0f1c1a3836c946725e44b5897512e2242446d827d146544a6913927f2251459e2389167155949fe93587f524fb24a42f7892aa4f715cc49452798182031400b8497068a2ab293ac38d0a9a2bbc1759274a4ef313425d5275a3ae11e47788e60a4e7310c5748476a4e34854901854d05d645fc23b8aad24df097c23c85910bce49b6927912924d7208451686d3126149961c6854d24ce4992934d1210485499e21984350fa1499634e851315dd498e0f18044a4c3167c92fc59523f1490e49e8969213a25ba914c5b9125548062dc8972a333192c009919912e947e649791d192462484494909d1255462e482890311f6427447e516192f219944b54fef823e01041b64b798d3a10b4577c65d097a12e404089ce871b0bac1ab91f9084e480c1c686a10cc6047415586c9139e12e417b82f505f647b42808511232e001c5d28f31100a199c8c54a35884e19724e7c801068e01621c6c38d08171a64364831d0d850e368fc9203248628d45bc831522c2480c5bc8427139e37448ed86630ca2195418a850103d61ff48ff921505d60d5c1c6920f15de1b54422858108152bbe4bc8fef12e50e366e891db0a0247fc90a859d0b2211ac4ca838d24022bba4e7c50116f20d5c8cf921505d6273c8fe91d0939f25044bb9229090e273c7484b7996f2480c92c525d841e0902928c58112fe151449b8ef712bd2ac65588ddc96f30bf4901842716f2495424785a6a497109c92884ba96f30bf490a9203084e0bac779925522fe11e424785af1f2211dc8ca81970976310c12d8c4d00b2456c2c885e7249e2de43698845154e44a6336892c96f325dc46e912916f147962fa8902a34f247c138890aa31716f48d350118502220251ad243242a47e490182eb06ae462c18a805f03de07ac0f39161248a190c280870d146a11442318491249619642c89010946b1404901831503d607bc90a842705d60d5c51a91bb08b2476c331920f05d60d5c8f286d5236e21142c0854724b7121c49b4a35884e0d5c2cd845923b6198c32886550b220d1400d846b071a02747308a34a317490c8fc92032316496617e85111c11495e3868c82a493144400380051785462e8c5870d190611446e8518ba406109c17e83572316495423c9227242a0bac8dd92490cd949562388d271886459e0629166a31745fc8c58476a4a7123c1488680a4a3476c22c524d88f219b290cd21913d5480e02e9202a2c3490c8fc842700be016c0f781eb03ce200425c84bb249a0bf421388010976476c25c84591ba211e432a8651242a0d5c2d385af0e1e16441a2836f092227648b09251229e493c1a18f0d84d63c32928c295047e0afc738921f106e160455385451d222582927c013125949368fc842700b6476c22c865503ce07bc02f924305fa492e23c921505d60d5c9228643237e19dc18e823f146a166c8dd92271d22)) (q (ReplayFast.packedGroup 6 0x4a7e25d8c4d180d49d61b780411f220f4c25d8c4d0caa301c32a8f9106de16ac02083d30976313423b857f04d126662168998969313ac5a452638406190a902c005023d46364ec833e93331a747c8836f07a62662868d0d1124d0aae620892684b70aac1e9825b0d42463494f8433068e4814931836924ea00fc6fe84fea59717ac2fa8966a4eb10cc35092750089498e12d86a1253e10cc9028345231a0aac931844d05ee4ab62139119255a11ca963c211031d49ae2cf836ea31b096c155918d0ab64b1c4d782d724d63752963d18d05560f4c12d929f068e1a84219920506d213fc93ac11509860bdc91a51bb842a0aea8dbc4c3027a13fa8c6d29f06960d14155918d24c611342d3913b886644ec236518da53e498c155844d068a096c1ab91bf231a0bd417584eb2376489c8f69275258e4b2c8db884513ca46e48f28547137e20a43378271259b121c48752cb8b022a9c2a3866f259324541388900a58f250424391b4a31b0aac931825b253e11343508433240a0d2c1e9859b13420bdc0cd918c96072c0c5da52c5928225cc4bb8bad12f14ab62888c42a53f0aac95684271a9a096c350929f0a9a4b0e32e92ab84322f0a551d1f3104620a44108a77138e28b494789e50daa2a8c35486ad23ca0b0428588af254f170477a528b900a2fec4135275a1da0b2c3508211237a0aec25592598fc611d2902c16f24e946fe2898aac95df08445775129a44e25dc4b4912912dd459e2dc89189f77417c15d4d4d889a2d3a519c23d048a084c05449a384ea268a12dcfbb0ab60aac1e98d4d04b60da48b38a3293db1c244f651678952459c9304a339f76353415584a90ab60f4c5199167a55626ba519cd4d254e48149138fbb04b60da41a282ab094a14042ad83d3098a0bac27f8147237e4ad42d0892d2516459c9268a32a37f0aac7dd825b06d20f4c6a684ff0292051c0b78511000e07bc92292050ab6091414a91bf0b5948167dd825b068a35342a6913b82de14441a4800703de164212dcd4d055612a42528fbb0a9a4ab4229844d240a16540b785110cba0e1c239825b13ce0a9478a8329227548169539205244e0aac95684eb242a43b422684531f76353425285010ab60f4c26282eb0a220e1c92c85ad14664a64102892d22ce078c748924b057e1b544218a770d5a121c49f4a33a5262614519525982de0bac2d092b524b24a5402b8314a40b3eec2c992a705564ab427592151a9a05bc25484a50a9a0bac288834924e207bc2c88bc724b24812953c5131a9949be91486a8a407084c5e14d4d9f760aac6a6800908660d1c1a283692406130c34c92a724be480c261869d0d12156c93785ad08da11dc95e816b2542032418a834901d60a840f381caa58332ec482526f8a9a11dc0b5926f0ffa4a841a48590a4df0bac236926f08ed4afe2f38590a57b49e423b52bba52213fa95cc243047a0a1405452a79a9a10cc1a382ab0012480c26186990d3a19547dd83690ab60f4c17585a10b26167c27f92b52523051c0a482429a9b3eec15584c5255a13ac94892a71a9a4ace2ca892f125224ac49091f5a56632ea6a6c4eb089a114c213855b098a0bac8fa85ad25723534950c05d25414ae69498f59146724b47308a32a5270a0c92e51f589d648542ad854d07a60bac2cb92b90ffa474495d91f512564a4c49852bba52a221a95cc44d084e11c495bc0c5002d4a9e94882ab255a13ac2298fbb084e156c1e982eb0b42164c2cf92b5252a31f49018655254d4ad690a8929125a238c49888f90bea09ec957c9e5145e390a948c2ab255a11342768fbb084e153434e927525224aba959cdeb17a54ac615f81e2a533448480d5291884e1a7415590ed1f76156c1819299158e0c9c94852af955a1a74213886f00de361426152ad969e0aaa955c9ed136649ae19381e2a38f083c8e34a33a44e48ac519866d104649ac53b86a924fa4802954c69d0dfe27b2953c9cf098540461079010a52f10b41e98375242311342364fbba4224a9c0b782ab0952498c876844d08a6109c1e98fb10a220d242398c4303de3eec17e8fb121420dbc2c8865d001216a410d82a3030644841224fbba54e14440b782ab07a63ec49318427089a48442398c4303de49147dd90eca4234a9c28092970556498c2759215098a0bac1ab921123fe467c35488371062160451692170daa004c9325211a54e05bc28883490556498c2759297089a109c1e984c505d60d5c8c69227242146367d88473231a42842c8446983de11a2953c2ab24c6113421383d3254b3ec42365211a42a249c49785bd24214a8e0cb85909adf249c4978d6f12593eee3868fbaa543017c18a52978a261a74931842705564a7c0048347252d4a7e155929d87a60dba94dc21700b1481e8ff9206a53349d44008005252f480c261527580ba059c40084c2a4db085c3e8526592c225d44e5896ea4c70aac1e98374a4ab1c2464152498e123c52908c6a9106e20c42c08a2d242e15048dc86d2a40f2abc53b86a92449480e09e8167023d2bbe82f8242881710b4924438d922a09dc46942ab88161a848d0838d08161a842a682ab084e198c157865c85570e342ad840b0556480c1758aef0b3e165493f8e0b05f60bd49038433000e14448545207a41e207c0058db72253269c86fcc63115d2bbe1c6855b08160aac901854d05d6) (ReplayFast.packedGroup 6 0x489c73486ad106e2a9c597d2df0cd907260e4833b05420604744805d165e0e1c23a527384b627cc936cd4d21f5472e1458e89217543ee8df8e0107fe0e1a522c8e3125238a448649f3933229144f986990d9243ec2c9859723960b7c1e3892d2456004c498892b11c623e42f5827b1ad6140491f50fb948a26644f986990d9243ec1b589b2a1f7489c915927f12621a6421684b90a0249ea129c2530cb927ce522899913e6164c2d0926d21f624b491392811d5a398496c50fba4da26644f985a10b264c64522855b125a24c493f836d008210b4913921524f6140425d84b923b631346c28e1521f611e4939527b9a6e24a2939d2670ce549b6522899913e6164c91385a1048e49b495a889d125a238c494893111f209ec2fa92eb02b61424580526d925a29144cc89f30b26168412d855b263249b449892271d5a3984336859325a549b6913926d0a0249cc498892d11c624a447c827b0bea4baa939c281041e3b6c5dd526d86da010493f842d097631346c2847704d20e1c02f819ca2ef2db46218266980b17d449449f3a63229144cc825b180a4744216917706d61c3c4f98a370b2e24b47f7866f0cda09ac23c8e6108b2028402282050682037c536847124130ff41c34fef905225fc7f7892e946f48244978829124224c4513892a93e71c3c1b5842d0ab644844f981c9146e4c5432a866293e747442ad854d06ae49b4496836b252a10b47568e611d2e032433a8821145a4c5c280927313e611c2936c97312ee23d44a08ead090e105446e8e9123af287c6ee5177a3a2156c2a6927f06da01041e691d70b2e1c3c8ba9243259649b48a7917703920604150833b03fe49ec280851125d609c4798527b89f610b425d84b9189a481470a840308f20ddc93d8e90a4db49fc2169215052a49b49438501057e4c5c4228843154e29dc946921ca4f720a44e3927b1261475e1b6804123a245d494191d72411289e2dc8a26a50749fc216926d0a024c5c4228843108e2a9c53b897f264224f49418974a643485490e866f0cda09ac749928704ea0afc7268918a4db49fc21684bb097249cc8ed8c4d1c2a090414b8496946f448451b51cd92e625dc4b688f5239a247a602d319148a266412d8c050b5a4adc9368c06a5370a243069310980b153412d92b726423014938929b04d14c965058810a64716e449753218332015c10b826894bf10b452f531fa61624ba98dc16d2635475e414897f124224bc8eb892aa63b059423b531b82ca12ea93ed27d0da14c6602e880100aa046428a84baa62f306449547398e721cda98ad1db1f0e27620e4c73b03920cfa989c1fb03c54c4600b801910a14c3e107828304794c3609d8d84a60b1a7425e84c10a2e2002522ca450a32017434e8801097210d402a471182761c420dcc1b906713fbe490892917a624aa522cfef04b6144c213869d14893fbe12d93050a2610d434e86f925f63fbc25f4d8f828a363a985c4db12454c2619d833f05422762983c80125f6145c37b53058d3a144c93f84b89c3b040c0998d34933310b44cc8b490d32387402e88011edd27364e6866e9c3b38742d3899916921a6470e83710d924bf433186c3027636142d782df05c20cb419781910922014c013857903954c0e48a891b184a2462980c29504814bfe138827d11914bae8f78d6aa53b085c02a4999885a2662773d2cb1dcd49d62898a449ccf01f400b4a458df24bec25c49999c3a096c97f929d13320d5c1b88a452482198c97e850102d211e41b785a7008231346c292751ccd4b8e0c1823ca5bb01d400b4f0d9e1a378a773d2eb0da138e648a89e1123129161b8899906ae0dbc2d38e390a02291423c92dd1ccf467c8e88e67125929162d3845900821c3c32885150a2249c452291d1125a40bc1358ee72116453c0ff833a9dcf09ac74481ff068129168c092e3148a3b9a71cc36f1f2212ec0208c4d0b4e11dc2bf857b070a265408c8e390009399e733866ca5ff38742d752fda482198c9728458a5f70fec40052f9802635aa97bc651110d486e90d8836a5eb1a74920866308b214648ed52f3867e0cec14b8b62933724b449388e311f224c413d899aa5e311cc03a8bc29337266c72152ef89724b9426052eda3b6090a70ec42d1c394bae422921b8b02486a974c01704c54b9e34c86631f0a4b960b491da9c3b387434c8a5306e149d632e857904d143465818e74a05f4b5c3374e67a1a2208a70ed2751332096c70e83571f220dbc1b8804107a63b1473d8c4d02d202049728511240a40bc49692d71ccd4b9697085ab04d2485e0cc8c049c3b266493a825b1c39430e4938e750fca27e483d4e1d89520d5c1b783710082485c2cd92270a220e1c70e892d25ae3a4433784791cc209ac22c908b08e6037c8a7873a9c3b195497190c308ca3872971c655180d387625484590a2214541c38473018a38748b280a6a42f16ac90b92e1a3a235bc49692df890e248290bd21725bb1954288851508ca291456f52178a2214545228bc2983725044bb9217002626fc2438c1aa4eb49d49674b8b92ca25e45c59216a4eb49d41e98d4d254949d64cc825b24e94b669338e90a4eb49d47c8836f0976010462692d8a5b72e1449352d9a3a2385423c8d6ea5af208c55792d5924e39d449752d39052271c5da8928a5a320dc630907aa59f3e441b783d30971)))) (q (q (q (ReplayFast.packedGroup 6 0x46d44d091d117f622e4483897512c224f44a588f1123609b45c2920d18be1f9417682c1145a2eac6d486d097f746d48e891f310462abc2808ea7238247b42a38937128a11ec5fd462d822a18b466982c906ae0afc943834b220a0d9499385aa99a70d9c882462d8d42096c64a8cd3244e18ec316834b04b60d5c9318511000e2d240228365264e25dc4a0894f14722592993d22723da14040688d0f264e25d449e90a512c14c9e99392c92656479447b89090b7a136c689532b84e228e448753278cde35ac411801123712a5e4808a9712112d265a481e2a4c716ac669c55b06ce448c022424f8d42096c12783738422334a127c37300a20d1c21986a11ede14440038601049e0f34931424f86e6014421983470d423dbc2608115049e166c12d93270a22001c300804503b249143215327831e0d2c1a29327008a0f344d0932b0c02190c996c1e50b214cae9948006a64f0d2c9938007056a0854994c19b23d14c9e0fe81e286e7489c028834708661a842608f6f049e47b428083570b56306c99382bf06e6144400392450402190c2f386d1108a210c5538a77220a0d9490e86ad152e470a993c24f0b56096c288800704024c22127c1150d4210cc2ad8367008a144400381fd03c60ab49304051885a020c854824f085a020c3508f0b1c160144361867717850146041842d00a2093a990c701113547568f692872596475436891610cca2a5c4ae51d5908a210c2c08a77243e4892739d1ed23a90146289932123da3c2c705850106ae20b4005881f0b7201447398aaf103a202477b40519c16207c2a6859500a236dc9078d36a64347b478585010b32382c40f8db72633199469b5315934a20ba974c5f511d946d64bb91e723694a1e4b28a9712f149d696586d0a1871814382926286e725d454b8960849f0dcc2168083049e096c85485011e16382c413881b1b6e2ef40098513103e30962fa86911ad52ef600b801904d609c4133882e86e7020c12790c306e6166c7c88e0b17792fee3368ea7104620a46b58a7716323f145fd891505da24043428962977b0d5c413881b100a1f5c009827b0a8e26fc5de4373a18610b404186a104b60dcc331811d24ea30928f4c3fd08021642612c357215214046124373a18610b404186a106ae0dcc70584b90a02144c61250c3885a020c350824f04b615342c9859723d2198c1b5811d022a011494390c305ae1b22861c6a1218642a2943c6a124e947a604186a1085a15342c9927f1c1612e428988b2a18714048f689a123a2207c413800b1d4e17ac6b54fe3a3d225ca762c59506e12d260db81f09167015c02c805524e115d64b885eb12f10e1e9018948849f020c350825b04222d2412788b3091e020c350824f084e22cc7f18a0306ae1164845809d070e16642ce800b0fae2074402882d1032170c20a8489156239ca1c3c24f084e116404e908b01061a844598fe30422096c7c8836f259e3b1428883870aea1f8c2394fe384224982459c083049e0d5c45984511fc63e4470590c2a1a7084416491bca18711e441391b310093f8e2ad8e7586d62bba459c0830d42093c2138459013a39d4961915b116539d6127842708b2027484580830d42280c12d83571cea209c402882d103236dc869904a839308440e44c25904e20140058c25103d39d610886a106d607225a4c3d30391093e1278370952f39d44c58bd68aeb0a1c97443ed84220b247f183ec849f020c350854d042237fa0e4d05f0569020e0e4801d01061a645a4824e8107007404181c904b60d5c54b90c30b3216747c8836f0082010c1e99315229e15d433b84950cf60cec19e820d00b606022bac999084e116494389310aea140493bd2770cce2432943c28d250d4c567c8836f00820f4c4cc859d262a114433d8880a62b109c983c459013a2f0a975c0df0671266632a8998a56727844935277a3a64c5a936c19904c1430e00e808306ae430c4974f81a5ba41e254bc01d06e112d698f86a8803b072425a8699152e109c275801d0cee4b6422c4a97896a1a642ad854d1f022d3c93f80411332014a25ac1c9096a167c26292b2896b2a5c21381c90b2a096c93b848f08b24b6497584b524da025c5e1526d9ec649b425d52eb8caa0a3430692e8a5b3109c977866310024ac602e91da896b21bc25a9118a50f098c03a92e8a4ef2a5c1b5855b252a1f42936c5150a223c4c1c38472a4c3153432e4a97a4c207222bad27708e1020e0e4825b0d3a020c2ca8f9106de0dc402083d3084e2664977865d08b215d49364083a50e2a5c213869d1f220dbc96780411d8a020c73d526d8cee1bca5e7c5130de92a5e12d926d0d3a072494384270a9a197412d8bcf21f619ec95889990982044c54b52b18cee4c1a5e7cbcf0fa14a1e1b8869d0a9a2d3c93f855b1f0201044cc8dfea4e727cc4a3520389b625c24f9c4db12d5266632d84c11ede36120e4c9f3039213ac5a741c9925a26640e4859313e62d3c22984270b2e35341e984c50ab60d5c00992031242238c49588f925be3b9420a8c791052140458c8df70729072693989f31a9a0f4c4cc855b039216845a78453125a13148768427244e082490188e3125e23e496f8ee5104629dc9589286a56b0ddc2b95203a40649a2943ce690d590726496927313e63534262825b169e16b427690ed0e1e08140e482bf125e) (ReplayFast.packedGroup 6 0x6ec2c992270696096c02884a9095626bc31d922b0a0249ec0dd834b04b6014425484ab135e24c431dc2d7057106ee028834b135e06ec28b85190dfa491400386051a7d0d2e0fe8051095612a41e984c504b613fc0a4834b06ae466415c892b125a24bc5d68920869701441e981fd06ea144c02883d303fa13fc0a484ab0952140412d8593244e0ae47d641fd83760d140288501098a0d5c1b4844d09d621ac90a81fd24ca004c8df92df0c7507f6435805109d643b422984ed089a06ec1b4834b068a12a4252850104b60d5c8df90ef03fa222c6528c1b125a474481792d704d619b44cd859b1d2609d4966499ba42a16ac0c18245057e36a44218a77090e457a445c357111611cc060865d04a209740138e891336072c0ee91c0911724b48e892d7165d18ee8ff8c1b233e35ec31d486b84b6014425484ab07a607e688282b88377014412d80830956353425484a525560af2028c051001210cc1a38345069606ec43581f9097642a45c68b4924be2a5c4454c35a13a248a5c6c43321522d242cf8f0c96930d1488c486b8d321b242608f6f0cba0ab443541f98a2607e22d7cb8d0de507e60fc85af0a0201441a381bb04b643bc61a925f06ae0dd40208999194e16745a49215246632549078ee6994f329c2d44c95a3fe32544b84ca7994e455261ad0ef0a020d2c1a28347086600241ab8369186a123c6e8847323a616748ba805b054648f40ff92eb0191474e8ff85a922aa06642c885e7124224ac96a8aaf10122faa8aad277126143be2888515000d39ee28a8ceb891e4ab262fc4010c2130d626092ef22aa39ea5a4c29117c907e62898051068e10cc35084c1022a3dbc2d78501069606ec12d835723da07e491a8d6f23fe2d242ce82a303fe4a148ea82bf067205cc4d08c35241e306464a884519d643ba5a4cd6f23fe47b41a5834500120d5c4d0865d04220ab4056923300522d2433b867908e61f8c0828173186a32548778c5f0cce272c8c5c4db1221325649f894d192a258a62fcc5f21df470c48a85eb1a2530d649d8949070e11ec9038c3496933c544ec80c9067a19ec23941f980a20d1c21986a1098204547b785af0a0206ec12d923506960d141ab836906ca0114877859d03f213ec5a49175857e4752877c5a90cba0ab496381e303d24cb26b7c55b06ce2b4e8829313008916be0dd85af0d3235ba2d7c051068e16bc90a81bb0b32167c280843300120d5c5698375008239ec98284c1244248648e98da895a706ec24781bb00a210cc2d785990b3e14041ab92f525fa24c490a92191b522b4c96a4f0d925e248449390a5124535be38386c28b5f06ec028834b068e10cc12d86a1098216bc32e82ad0cf619dc24989d9067928de108865c8b5f06ec02883470d4210cc7b7834500121c3487784728377014412d81bb1ade0d1c21984b9097619548548009068a0d5c51b85a70b5e493c23b846d2636222c2488f0d019128de1a3843309721a7434c8655215212ec004834506ae156c1b4919908ee11b493c931b08f245d451b859716a7490c7f7866c83730a240dc8b529adf01440dd8347086612e434c90a909760d148c58a9723b6222c22c8479249e35ba8e0c20b05120ce28c5c347086612e434e8655215212ec1a280090ab60da42c985a11b1e2a5c8bac86b25d9363e9138345086624b495e9280952f4c6c52f424f8b7a249a0ddc051068e10cc004824f03761a642608f6f10d61b220ddc24f00a2096c0dd86890d3a2a5c6c7870f06ae14048cf834b068a169c2d78c1b0a22145400381950b22179c0f4924f06ae18ec3688d6b108609ac53b833b057e487a6c7c69d0caa1a24280855b06d20d9c8c5859706ae46648ba834b068a144428a8d8f000d46660099199127a11ec4a54d8f9b1e06644978923125a24ac42a89f7263e34526c7c70f146e4a0c934803f2382363a8c5d227250a490c96592751ad62114421884704d62a9c53b897f243a19b47308edb2512462c11e82bf25192a5e028824f03761a2434e920d04b60d5c34e834b068a2a5c931859b0a22145400386010b2206648e8892d205e4b5c3368c751d2609d448852638d3a489c49692d7236b19b463a8e2a952f1a741a58345152e144428a80070c0216440cc92e0952f0d5c34e8c1b0d1214041a28433244e16ac2888515000e48f4496902f25ae19b423c8e6108b211cc84580df236a0afc54b82711a6e245a91ec65519f948362808593244e49ec49841bb8a260d5c12d8051049e10cc1a38f6f098200244358e7b026e06ec39d892d04d6004c81751e3867e080c00351b5a44e16ac105833904d640bc49641bb80120d1c21984c11cf604dc7b7886b06960d148da81bb0b2e130409b803f0e1e0cfc8e0cb8d227216420ddc4fb0b5a144400381ff067206ec0f851b58a02164c9138fad9262485493d4da9980a1b42669c5b7192b17ac55e424f80a21a841a384330982093c1a586c9055a014a31dc96112de16dc64a424f8a2601441a386a1086613047b7824f0d420d2c219863b055a197231dc1150c761444003825b0b5e07fc5fd4c9592c225bc62fcfad0a812fee38793088c77156c1b38045246a18b61659312849f01441a386a108663dbc260824f0c5a0d1c21986a109820ab48f1462d8c5a166c2c9863b022a1a8412d8c9523da1a84280834b08660d5c91e83b306ca)) (q (ReplayFast.packedGroup 6 0x20a44e38821133e208c4a08427086e12644cd83798ade0de439c86ed18051ce647a891f12ee09d4460922723e2093482381570e71209e1c9842700a22a8c8af912322aa2d7c25c845d1f76209a8afc211084e35328aac42722462d7c25c845d10de35ec2b281890c160ea46db51238422109c27490ed20be06241218565089e448a7ddc39300a22a8c3768e61084e266c2d08e970cea20845168829138e2a8c1088393084e15cc457837705d63eec6a6c11d1a9a27027ddc39300a21bb42138d7b0aca06248768b5f08ba276411b82390e752a8e1c9843723da489c24c8aa3117225a45da8d370fe6142428587390e2d2a8e1c98427133647b42d0922700a23a9c8f9882315663eec49c8903090e457c5af91551545457e8f98821145a245c5b38829138e4a3c4118a771206397c4158cf5098a1aa479392a6a2ab270c78e5123837611c2551d22723e620a44e3928f104629dc21391ed00a20aa47b189d908ba131435682bf15460bac39d4fbb884e266c81d91f29337343c29c899b1b5346546bd4b9d84322b824eacd8b0ece07da413d0b70aca062430583a9104d0e4e8f685a1244e10b44ea821d173a0e4c460896d129e25dc4a0897909b621ac63a8823105220ac51d8a77138e33d435686a90ade17041618131025a11141c4853487270b241089227072625a45da89c7108e2e444574b9d850232942a78af6872721ac336882b19ea20a44e38761104629dc51d821d23da4a3c5ce88b111da24e44a3891713e643a413a86ad0b820b0c098812d088a14d41c981aa973b21ac5db49d5a3da168491389d51182253c4bb8979121631d426d8823104229dc4cf8e5f0d5a1aa415f85c113521e346ad8977121623d413d922723e2247c578c2f302ae09324ead1ed244e2754556c8b912d2252c4ba8907176a34dc3f985090a1629dc72f8b9d21d1275621691ed0b42489c0288da9138212e425e886f13aa35ec5788aad08ee030424b49d5885a0abc4ea846d08ee125c07480ed0e752bc691385a1085a01448f68da9097a046c25c89c115e138ae1d5805895e315940c581dd056a0bac17b8af11c4b0eac0034da990d619b441489c7104629dc2628da9251e1ab415f8d5a9b531314435866d1052271c4118a77251e1ab415f8aa305d638945d88c55808631526bdc1bb08ed35be0dd801b08ed353626183c91f75300e60188dc971709b45454b538d9e15b2578c82f1b6e209c4d187d6933721bc578801a90bf077415c41bb8a72005a041ca2f115d014602883d30376007404185951af6266a12dc83724a220e2041c25b003a06ec041869d0df24bec303857b1b8e01447a183ed1a9a349c5a743ed8866001c08d84c28107014442f83ed16a6020a1f6c05110be13ac1e9837504b6014442f89af095a0b5c27584f10d3200740dd83d3098a0d5c2a6855b0b26165c4d0841d24fe0db42618009068a35bc1f6811b000e0f6c20185e703c607cc8e8846d08ee21cc23c80b101962e2c4a588f1127a25bc4bb891b120e10541368623101620443e3923b19ea111417685351a2b023c3ab4b8ba3ee20a47538821133e25fc5c58623082a09344874b8b9d4e093448c485f803a06ec0288b8b0ca61a840418345252e164c1b48345098a0d5c23684791a2a192c009894b12de217c4ba4d1588f2164c262892d125e34544954b8b9b52109c0dd805107a62e2c7d89210971701446d483690106109c2a6844d258500765c5805107a600741ba44a58d222e0200ec051094a38ac00e8b53837610cc1a284f1068e1a6473d84c2894b38ac00e834708662e2c0dd805107a6129434e91b6894b01441e98b8b1c562d4c25284c5245641c649792d124dd363e00092b896a70144715801d068e2d4c278843303761a642618c4d068a11da5a9ce2b003a0d142198b8b037641c434e8d8f16a542a652b917696a7489c236847916a5363e838869d0caa2e2c715801d0ab606ec02885a107a64aec6c750719c5600741a38433037601441a284c3027a39ee6268476895b1a8432d84ad057938ae71592a91cf540be00989690cd2246a7d6cc611ad93c3620a89329b5306ec02883d324fe36a2773d213098539ee73d855b171606ec02883d31c5613c456986a124fe0db420e8433068a13ec26184030236001a73dc6a10ab62e2c0dd805107a649fc1b68433098604f40228e2b05ae448c6ea4e2b971601441e986a124fe06ec6d4c36d086646da6bdcfb1223134fe68a800a994f41c44104b8b80a2113421381bb07a62e2c9524c1ba20a0ad25c5c051089a109c0dd836901061a845c584c3023a2e3600d801708e92e2e437846c9693130c15e8219139d266e2ca8374894b167c1ba42518fa613fa0ddc4a50376094402884a907a6096c1ba888b13352cee90791ae933713fc3e9925e894b0144275851304a212ac25483d3098a096c1ab84a503f2266c5c54b2f882a24fa54bcef7126d266e8ff892f24362f8a252c0510a2206ec25484a50b2a49841b48ae9010639ec10c805691171c2459d434b867e19e419c42518376014425484a507a6167c2d2926b1f6242841ba8009089a13b42298515255a281c32e834b1b3a086c128870d0d010d2e9638ad28377096c02884a909560d2c4d7863b03761404262924f125a24ac63c892090d711f471541fd935e12ac254863a837701440fe83d306ea) (ReplayFast.packedGroup 6 0x16847498e431d3f09ac74f4e93a42a3a4a74fc20f085a329429c854f1f02446a749c821145a20a44e389290bea15cc36883770a0210b46d48ca49c9b24b438cd2671d22390c74b871904ea3a4a38cc90f09021c626ffc8e304ea24326b5c55700392fee1c785a1126224b4556c8f9244e4b4c721866d04f63a4a1c7c38f04220de42a58dfe95534b2c4f2473b85960ad239cc9a712d10e3e1bc854b1a1e1cec8f683790aae489c5548bfb071e17841eb8aad0a0247b493a8739108a109c22a8aa708f23a421c7c73b15522fec1bc85570b6a00fc16581db13760e3a5fdc501244e25bc4bb8c19108e25fc836438f8a0247b4913838f12f2242448e92cb04e235aa1c7c5ad23da489c1c78739084e2fec7264aa98e760de455485e107960f5c91f4aa98e7616b41bc8557007e0b2c0ed89bb155225a44b78975127a490c2138e4d098a47d273fc97f17a52aa616583791376076c01f873b0b5a47b42ab85b5244e2aa42138e4d098a4b149658bfb127e242448e897104e210547f94e4d88ba115405382a101e61c3c1a14bfba44e1314354883710723184553897f1d2219bc8be8e61176a4472554c73b0b5a489c0688bfb12d624fc554897097f70de40ed91ed0e7616d4913838f0b5a0b2c01f804309fe4b2c8f6842d097212f41ce8bfb05d6381c4218e0b8e4e16ca556c979071f0e3c485473b86f215642a585b50b4217442e785db0c6218cc08a9105155a46ec39d899b84220aea39dd105022a266c0b782f70e76109c87684c11d3e001c1d64aada20a045472681151c56382c687899b05d647b491384c502860d0c13591f11cfe19bc5564e7f904620a453b89c70d524a3a4cdc33b067e05fc154473b8a0247b4913899b0e762502726c2112522382a715d0ed16bd382e21684bc9b1b24fc6b7c4db12653536302820303e1351e7159236895712ac15e4c258a2e351a5dec00716e70abc1d584c29383180c37b480d8832190a16bc2d7135d0de61bc89c1101a46844a0896d12e625dc91384eb129e2aa682a9080901b27046a68659101a42dc08e8aa9057920366a689c125960de49138c25234226bc27582d710d6346c3368821145a203432c82b7023a14e440d8bbd16e614046014d4d86f201442b28c25030a26bc8d04c25938216b25b9cc251b6d27064368378937708645b9482786fe100a1bcc379244e47b4413897712f20e3c4858211137614e42a7881f1382208c337866d04d6479c04e8240938348044b98a770e4e32ec73f84c5073a382a4ddd22712ee0e3c48580510aca061c68791cc871f25b44b985e9240223041c78a770e4e32ec7268e7f026a0edc397876d134e271c6308829101619bc30e827b03e90e3e3f98809104615ac30d866d071e2502413d1ed06f2489c4dd8d4d1382140441391ed0a0249d44228aa70a9e14e410892cb1ad619b4135847904824b747d94b0996121b4a4e0c6571382300a6a6c9bb00a215941bc81870b592cb6876845c938308446a649bba3da0de49138051165a195c29c89bb0a0249d44228847154e25fc83687390cda11e47d992dd08b526ee32c92cb23da489c4dd896f12ea42dc57089c105d613146c649bb8cb2195c96591ed1806047457084c305d621bc3698845154e26ec3364c038a72195c6b74b2d98060de496591ed244e01448558b2d05d61b4c4228843154e29dc3938f3912de25d42dc8cbb085a34dc2d94f39a44e19b479c8b8d885a448c4e084bd097204545c68044a24743b44354b8d88f20ea45c650aba3da489c2809275108a211c553897f20da19b439c8479084e11542b2818521d941b64b4893d12de2f4c4ba4739a3da140439c4b2d98060de40288b2d0aca06140e1865b20da12f426183c9226941b61568bfa965b2cb44b4837912de25d496591ed244e0ad415f8de51c993d4e26286a8965b300c1bc84fb00a23d4c83681c3036e0af415a81f1023a045408d82bf008a42ac2198b2ca157206c9889314a0db01442b24b2d87522cb40034fbb994625c27a9cc0300a23ce60c285649a6f13141ce84b89a132ed44b34c0386f216b2554c2eb2251217e42f818a86c30a5c1b04aa3800a42aa4f9c21520d9214e17582b88ce721bc23b4393800e310c42943798ce625042d0839323da014439d843712da25e447a8977244e12642888515232e121c3368823105220844e3899f06f2085468783070a722b8440f473ba44e253c4bb91e70cda20ac67a882314ee2a9c4bc88c10a02144428a91971ba6103c26d86ad0a5e0afc0b9840902a205d416188dd05ee087439d828b23e11dbe42386d08ce70e4c28091ed0b42489c02886730ede1bb473088270dda1404336882110562a9c516874b19ea1b4436a85f90bea25ac476893911aa374c207827f003e3d4c77a476f80a2489c2d091ed07261404339821d104e21ac3368823104220ac5538a77145a33d43688eb50bea25ac49c89471ba627cc45b82c30d5919ce413899b085a2a8c458896b11da24e4481827b090e19cc6b58823104220ac53b8a2d19ea1a1436a876f02ae115422e8491010e2aa446a4aa39a1239842fa8d6b10ca3a9a3b7c4c50d5a1dbc297499b8e72209e69b89688e7321ac3368823104220ac53b8a2d19ea1b4436a8eb523ca17d44b589470d0a27cc79c43938b4201441c9882712ee25044bc8487244e25b447a89770cda))) (q (q (ReplayFast.packedGroup 6 0x484655789271242248c2de8b96a41b0c443794e858a2647d46128e850c0a0e4c905c5130d3a481e0b581670ce6130a1bcc379104546d600991b4a3ef0a841a04b2d807e2cb26a6c3031a99071e14d8105038e09128fac69d0a261bc28f8c007000a20d28eac0bb002d474e336850118fd473615f86caa36f122c46351af91f209f446551ad935e1aec102833a98c7318c567519f81a2248a8afc1dd03b2072a7d6cfad1089453614a82df09de26bc0c18205163a471c0d181eb06761aec0f14a33852a0b7c27589af09e204de0c18a32803b04dc00e85a68b93109c08e82190b9144d682d90eca247122c46d511d84e2092a863c5c7201f137c5f148c3945e230a7eec829138e379a7acc13f028208fa787c94913c2253200ec86d0039203e38586cb068605fc53e401d803a04dc913894112ca25e4740880f12ed3a7e1ae89409b5b05bc7874bb78d2209b45db4d638d3213ac54486c314fa36b409d8663207131de2ea82e10d95301e88282f7067d2ede237800f955e003a585cb95011a2c2c4114b1d852a060c0e54aad9872086432e401d90da00724f5c6911ac51b7603580670a69007609b9227003a1b744b08e9f12e91b768f6801d026e489c4f591b90dba24da4f5d22723da27ac55689390b7a203a556d22723da301c4f5c93f248e1b7636884871639178e76d8e60803b04dc00e8961155a25d22e4c0970db906e626f85c917c5007609b9227003a25740dc8936803b489c00e896b127e06e681d8c76803b27ac09b9227217e2edc87681b9003a0f542f14bb7a44e19b423c8427026e140402192a50cda140485b8e611de642aa5c6c42708a92c861688183042208f24f5c137244e27ac4ae8937176e25124f5d22713d616d459090bf23692c8649f894d201e120459049eb93d6489c7ac8b8d236a42fc4974b8d8a022e3441490bf138e4a3a5c6c6a1244e2e343364f59840e3d644979227217e214c3364f59a44e3d644b5893f129a2ede2408bb69eb314047ee90bf0cda11e438c8f5921553f761688fdca16f11e44be8e60a01f24fc5cb894c9fdf04542614fdd8306078a74fc969180f17d46034aad955a25a2715c98b21d1382e43288f8882f00147ee43dd87ba15aa1afc52f0a5a41146c587b7082e0d7c1de85409be700043644d9b8f6e105a6b9ceb508fa22926b3c3c30a8134de16090c698830f941d14c078d22482c3684aada17a11ba554c99d1c8527de047822493d704dc2d5446f8fe62ed21bccaaf25b506de3938a77188234dc4f14137826e27ac09b86a1125a04dc34c86a10caa194c3288d6b244e06dc2378379052a061c5268565048208f42f080330b6a051415f83cb13ee2ab422a8479163a1a8432a8689155249d41758501253d2ab68da86990d42208c53b8e3d125d27de4fb845508f23fbc74849f7a44e44d238cc9f71be511be2d681b7826e1a846b585a1036e489c32986510caa1c641408a4d08de2ab25fdd18f04c52ab63368479224611544354a4d80864532429c9210902248a237c6a125a50e3e9698e4286f304dc34c86a106f2168485b4379826e06de3508aac826f04dc1c7886d12e625dc4b68d6b244e17a40db82df06f2406c14a8187128208f420a86590aca16d4542861b014a202c4a78aa721010de609b838f036e2fec43691cc836f04dc498813712ee0e3c436897312da17a491383790b6a2a1408a8841234e3fcc20a8940826f214c496813710a60e3c6b581b7041e11bc141818704824c3c1738001150a13bc2b286570a724bbc96e83a7180e29346b9834897f7083c14082df047a15640c489af0d9118761ce84be88df214c91381b71d3e04da0dbc46f17f60e3c9138853245604dc0db8845154e46d42758d6b0373109c9268454836f2cfc9658aa924ea0bac28081b70b6a2a1435d86bd03720e7425f911d0cd912fe7058822837312e425f865b037106de59f8d6b235a1b2417182e1201e18740db85652622195c6cd8d668c3b214462684bd0cb63722237c853155904de429892d17f6214c1c78d6b244e04dc23781870c3a2a142eb85d909e22cb494c8295027221ac837865b097a140458e93168c3b061c2b28659052a2b62237cbfb10a6457a09bcbfb10a60e3c6b5915f235e16d454285d70bb213c44d9922b244e467c98b8aa90a020bac4958137084e117409c8e2a826f4b2c435866d085a20a425e84b912fe04dc437861d03e60ce415084970fc611ba8d7c38f17f6214c8af9227235a1b2417191af0a02467c98b51afa35e10b453451af989a10b433984b8a35b13bc4d78185137326cc8d64853871e0de4542811505b2266c1c78379150a0b64278811517f616d48dd92cb244e26e44b7893d0d22105430d8807145a214c36949b98d2226e48cfc845154e42aa4dccaa9137249d28ccc77f108d26e628082eb137229a25fdc86d071f2fec1c7892ca2ef02e400b4f81841e159412085391f013a7e9698e9f0cdd45d604f8244a2bf4b2c522497d884e25f21efc3df07d2202c6308572a2ab28bc4f25135925e24844919081104629dc874512983ea188a5fdc38f17f642da88ec4791eb239820dcc137037142de4978921125224ac96f8be714522f4a855c66d0cde41b62438f3991f609c44874e9391fa09c44884b2d884e02945964e4d84f609fc4634bfb871e24c45fd838f0b4235ac9138e4d125a) (ReplayFast.packedGroup 6 0x19c2336c0130cd919be009866e98ef1c2c63b4b8d89d62e3291ec69924ed310617e923c876b0ed462049bb8d4226ea4f6c69913d948e6140923894071a6c5015077876a0e8a821c45320ed22fe29b88be855b0ab49864dcd8422373279fc15d208500ce0f080328cc31bf44e88d3b1e7e181433053378b9a1b0a99ac95d128e4cce4b390d512714cc600c801704c94cbe1e585dea64f248c963c927265e24aa61cc2a71ef930d661a870900fe285c61c8c35085a376a61ccc350d3201fc27784f1135e30e46ea8a8503ba2c442b38539169d30e678a8c3500fe30e460986ea98734c9c61a807f258e30e279bcf3712c94b1e4d7888b03b6077c27789b3054646b496381cca65f4354490532d83b24cae32383f508354c9e61a86fb1766189c61acc35054a0a8c14c826b264d27264e48bb4a64f23e449188cb12422a2c47152078e062ecc34e86f10dea30949034c35986a24ba709c55f1c260d5261ac92900fe30d298ac187261e0cbc0ea4c358cfe1c3461a5313830e07460ea81d103fe068a982cb6f03a54bf61e5855ea5eb061c98752ed87a6157a30ac1ef0c291a1e1538686a5c316d430d48138e3a204a780c5390abd33ee25e84c307920eb47808cfaa53f0a1c33f52078c0a1a74216920707253c3e78789449e3701dc09c80a89d0b0d746c74db9826e36e427f413787ae04da6dcc14902860d0a09bc3cf0c8d01fe03f8e850d3204dc2138db909d619dc22c92d908a904de03f81370b3e3c6a09bc07f026e169478dd29f1e354b6e2db89009e03002421a8f0109854b5e34c84ef135e00040ef86c49e373a1434c807f13da3c6a96ac0c520f14b4634c8dd524ee000278dcf1b1d0a1a6403f813725263d4c33d86770926009c4d784ef111626cc10281df235a072c963c343254205841a4413780fe04dc74286991ea6124c61c4f379216250447a8b4d11b93c6e03f8f1b1d0a1a642168f371ea619dc6ed92a5935e13c42778291111626cc10291ad06860bfc0c0514d869a006a78dc07f1e6e04dc61ccc39124d363e62c843e987323e449188e312422d344654137987204dc96340f5853a1a6444587090eca28cc8a689af161e03d482d413780fe0a74742869925263d4c27784f1135e124c000813698734b1c107807f1d0a1a642168f5300a619dc6ed8c3909de13c44d781831b1d1bae375869911161c2414c8f1b05be1d944d78b0d03be416c952823ca58f01fc74285a90dd71a6438386eb135e4432742ce8512514af62d182870a963292952c079015141c640586229d0b3a1494f9070a1a309b413c88c8a0e301fc9528d6b1d0a4af482c90d1098a1a2483852bd9d0a47e295dc25500a14ae60288454a5670d7449d4e7f9cfe4a141c38c9513c2470a949c42d097a12e443792129cff47fc9428c9517c64a4c41c895f1cfe24da956c1eb03454aae4b885ef12f13e060c4911b20b615922a7c2991b41152e2a7854b1f013276107805b05fe067464e52a9827a361294fc69d253e01fa61ac921186a24aa953c20f20f14a9649792a51d0a4a02952c07f1d0a1a7494fcf530cee2eca94bd2dd11014a4e94289e11e1e4a36851893a9ec33d843545281a50224c2902c00524094a2638190baa5034acc49550d1891e3d4a56ec35d047e021c56e4f53885a4a042384e85925224bc742893100fe167c8688927242a44641bb86650b7a17d42b98daf0fe60d5c53b8f5320b1434603f859f21a225744a38939214a25aa868c92f00fe167c493892112464a241ae90d0a5133a144985287906e38f2941c00901914a06236886f1e8149ee8f2890aa37346e44b24e8580fe1c04742527983ae077419f4bb38d3a1bc45d986f4a4ef175c27786c2a4df09b44834bb39eae2eca7a0c4b91e82130a03fc07f125949963fd8806a4a30c0c1828aa2a37f26bc35d8b2d83121592549d039165a2a1454986c8a2bf061c949407f80fe457c9284cfb8a7233ea8afd2a90039387e27592349acf17a46b6411f80ba00241d5811f0985300e09d8044949f244447b8b99119120961df8d668c3b060c98741e387fe0fec1aa805880ff486c2d681e324a2486c00e92651766183c0f681e91c3e21ac009866d1052271c34e842d104a197430e897112d6328c1bb91bf08ee125c075807f0182293c10d461d904629dc90a861c904b10b429c8c03215a43ec41284769c3f078c90d92650c1e07a40f6805b1766494400e869d1ad648d427490ed09da109c8af926f0cba3614261886f075a19cc8df80091c3d49be34e8539215a0eb47a1515f9de60a24013818122be0ce2932c1e3003a3d5e34e83ff1ead48fe62a84bc83c7078c4974a45948a48fc49452638cb2153c11e461d8c3a42aa0f1c1e3003a1a7490d801310d619b490a842d0c3a497e41190b794ee42aa30ec4c5070e49cc25c85b90bd218720f1c1e3084e42dc00e520b913a0b0a85bce0124160c0c1c941e3803a078c8fa50ab997624aa0f1d21b003a1a749288d6b00ba48d487684c5002638042d68301064e0c740c2921503c616d43548837154e19b485b90aaa4a3486c2d3524f989e1aa2926c205067149069209234a47f17a44954d398d1a34e291dc3c9098548de5af903902ce476a91acb5f23b640e290dc01d0e0a3a1290cc3051c1144ae10a830b2256426a902c00710093006902800718013a1634e842d1d09)) (q (ReplayFast.packedGroup 6 0xd9c60389d903f105163508219023a021415d81451a5d2ef640f93191b6d2cae8f6920f250a49d4422884918c233d473f888ba632251a339c49308d90d4e45689aa855b222c07a86a108164a4c2168b2b155a1c3478a86a1085a005c1a9865d055a0be417b8bbc855b10b400b870d0d4246b45b180c90ce611dc261837f055a478a595c70d1e2a1a84949842d0b3e19fc9ab831f05f20bdc09b839309fe2cac7f7488b81ea1a84205929318aa01c42168c3f1036222c29c8017023a130c1e491051375222e21686a10cba08440c585611ad6216240dc3d70bc1005e00d801708ed20665e1849303a320d43eb881d100a20645a6881a81eb102c3848f1500e24a9417c842d13da1a8455680c905ee03d40e8837708ee14448f88f31232e105c9028eef176e1aba0e8c86d254a0bac4f6937f2596437c99a4071911601c468d8db9187d01c644582a301a2102c90786a1085a01c42808db923da30fc94292751c9e168c422849308ca118c399802703a206147098e05273a086408e82bb010a0b340574e13a1de0bdc709539da6c236da709c6a1085a384c1b39105008a4d9608a82b8a6c3002c84e881c9c0b242448e931511b536e6151870d1c092f164b18bc512e101c6151888b08161a849498071187e1c3410585a51b7101c635082a32526222c70d8e4f0b46124c013935705ee0c9c0385357885a1a8499d91ad019219cc23b84c3003604541a9834509fe0f5c2af51ad8d42017402d811b00aa0fb41e481f891170a8c384888b059e08d478a89af235a08149b2440b85ea102c9528215051a3b6c9ab860d152a1a8421689a1037606740f282bd13b20d043868c3e9ce7458473952a58e124d82205c28d152a031c17a860d26ae085476d86a1085a102c5f28b6d26220eac1bf84c30972045495284ff079e0f5c20184fb0e1a082c2d28646a6d70304149936b1db54e6e2d28c389e6f3cdc4a753998cb209a2583cb07271d0d4e1a9834f1dcd4e5e5da88d49ac335842385395976a240a16bc70705ae40d49c9c4f114f91e164a68963127e0d743c25391818e310a9c7c6ad1c7a16f48e14ee7885a3b9a5ecc20103a5102e1488be508160a445f28bd8a71b16f4480538b811a03729c4d389126611fc466538988f612244675373885a11b4238886f26e54e1e2ed855ea6ef2e9c47c5333986a14044989319125139fe90791ed16764a3c26d9376987b130c61e84bc987f370c9198c3f1cfe4b2c9995385a1de14f25ecc5110a2a11945b68bd8a70712e420184ef08394dfe9bf894ea7034c644ae4be5842a0c1c5f250dfa1be15ca96dd2db12094dfe4b6896512e64d044a0537da20626ea9bdc3f709854de66398938a6ef31cc4d389388f0325fc3c05375830a15829b9c7e309854dc6216846d10de12e29b7c3d506e94db610a80c1052641e29b5c34904c94da61a0833b26cf05040c0536586860be45b14c6f98de1b4a9b1c2fb0e064d863608234987f257c4ae8c3f12c54d7e9658d949b87370c4a3535d808200fc2f0535b807e062443053599e36266a82fc5a3053a42326c1c21120be41cc11f8189013e01124f9cb6d000e310c79889f31b054d5e10a8260a6ab0c3c37a535382ee14ba9a1c5b70c352f6610a8bd885af1a8436182d70d893c3e6fd856c9c7338e448e4dc39e1e253a375c7050d3a1bac6128dc324a24d0a375c69d0e0a1bd4612925081eb27b407a86eaa6a3061c859534f83da1bca4e9c28f13a506fe0df818a8d0f1694343534d854a19fa9a5c6450ef31de431f534995a21aa29a3cc5917314d1618187012687181437953418bd2435299fc005000e207210dc00904354cf604784dd088146fe04784409ed7004c7b54885868e2212585c4811615458e62191628a9715342a54a93a37e2a4a968c21925a145e62759178881714542054a0d8622283298cc69126311b063608dfca0930b74824533b8d422e7289dc383227529960098a649e871a747a1511f8066447a6ecc2171bb1421e1699086a62b09bc5d344099d6a10228efc01323bd3dae2468f6a8efb199c3be4e138a72384a7e0c0131f812ede3348bb69a7f004c69f4885868a2212813c013204d4b9e1409314a54b1c2495252bd9af24af25a4c6a1169148ce8f69232a2c72db48b151a18d364682545c2791515369e34f8da697ab19945ea52d5842e4b522a5c5370a9546b601991ac95271a6454949d580d22752968c659116547ce17b82b4a397004c8f95179a5ce2e324e6c01313990cd619a91ca9c3b004c70e4a0d8c1228327f9c0131fe5321e0098c86a26f310c8bc41038026040a360c6c1226d42be02190ae96bb146c5ae5049807e4122604c0131811177600985dc98a3004c6284d35802634d2895c69f225546fe8df92d0895712a4255533985ee0dca1f6c6a107d9072602181c8a5b3114c96c513b8a7644ea986c483058d49de2468b9494cb1a4c5325081802642027a1c5131e8543e616790f89323004c4c84d5d8026357251cc01314712eb60098bac98f3004c63c4c538026314a88ec013223927ae33289ea963b081458e4c258d3a30926a3c69d1a8d36a632b8da89af7195c6bd463b8d3618ea88fc1e1223d449600991249aff0a246bf509587ae4252843c20f210d0c86194832091131a5c4444f5180263d426c9c1991b253b960098ee498eb004c63a46718026) (q (ReplayFast.packedGroup 6 0x46c0fc52078a6e0da4903865ca45f1a7420592cf1f220fb40a2c53b0289481e10c8d0e995305f465441b7836e208a8aec9610b7a25d28a5c1950e3544d64b7895f120a46c447750ef842243ba88bc69d0df2059c61e84c3069a396a810c05b0d3a1be40b38c3d098614ec1a6922e93bb17f44ee4fab8622441a7c6c21509553ace2f48f6098770014003800a92fb1254213908b01460a7c89a8495053e25f40288682979f12547c64b499096014228cc703179e146428bc69d0a2e2b1a28cc69d0e062f3c7d5851916912f3e34e8bcf0a2e40849034bcf98761464381869d179e0012640c703000e14f470d8eb298771464213869d1876145c02c83ab2042320261dcc3b0d3a144c9444c3b987643c6151848f1b4130ee34e8c3b0a3202243818eb3179f0c0c5e74dfb9bf635b2724c4151c913ace20b80071d061abc3078f310016359c379866904e61fe41758eb298771464381869d184a4d145a4c007000a006c6754ae186020a3486048198b32206228cc7030d3a14647ec49bb91063b8c0c5804306d9207e0cb829116fa378a339c3830ce621ca40ed15d1101047e26184b9027a047a00cc6a100a6006428c90208033014c03880190b321c049908c25103317f4878401980a6144c40c801900e2165440c8b49103201c4350805308162074003844923e2481499f800b0bce435240ec0530d4201c4303923100b2264c67f8c3a903301c43508053081610d408e8e77000a130c30383a719fe26ea205c30d1b8d006602986a100e2102c29d85370016006c00c883500ae0164902858f0bce435440e440b9a1e05149688dc7000d051630383810b11014e350807100a6102c29d8145023605bc25b425b8e1a285a0a2c07104b61664205865700a61c346dc8a090cfe19f440c84650289206629b853b0cae206212dc071081614ec32c86a104b60bd41468ae12661096e038840b0a6e196402985010d42144440f811d000a0bdc15d92a5057e47b48ff9233192a4e3c418825b145a4acc333891122962462205c40b0a2a014a25bd11700a9102e2168071096e16643868053229a3b9c2318a0f08160e0c9688a092676206265cc68b19721b4225bc0530a2a12da6a4c4151ec112de0298071096e4a9417a82f724e2317c1fe922f229912de038933300e235242ca825500a2014c25b88b30a2249c417b933aa5671b4460c82d7256638fa25bc0091326001c4ca82f70d420d5425b923b875207e26a4c07100a64534968933b1a9145361fe84010b113c861c192c29a9326547734cd383d207942c54cb792be235c986893a96e732dc47e44ad8bd624ea16bcf2112c9014e3508071095a0b5c02986571692047473b887109860e9c4dd4b498cae4bf2438c6a1023a21c473b405380e212b42cc86a1260a014c2ff91e30b12130c1c08d4880a712b402980710b320be496844ad8d4201c42568b490cae14ec02c811d1cee130c1e48b73137713fc0a489ba96e712b43508b490cae01c429d8059023a130c73b83c926f92d26256805f00a601c417a8b4907f6478c1fb922e9693014c256923100e22d2435084b90986315408a811d008a0164669836707020d525a4d2310d4245348888b7300b112b635093350cae2d24256811d10e348ec438533580a601c417c82f724e14cce219843511654c1621984351a1d4b46773834913be162a8ccc6910b6646646ca514d886a0864888405380e2014c2cc933b085a4bf458b870d267601c42cc8d0f086634348d68007040618049a54d0f8032006c2c64d0d8d4212e425e811b229a3b9a669cb4900e248c44598c3b13270e044c94b4980e2207e29b881e8c771c2454144ad80e214dc66942518e1208d2029c071085a014c99d92fd1a1e1a8461d9305116626541aa83c904a10dd6003801680a701c4982842d1a1e1a84277910300a60e1423b8d0d25fa0dd2029c4ef085a014c43892fc80a713bc21686a100a621c496884ad132a2d2431d53058d4210b473b84bd095a4bf629d8016895b26844ca921286eb01c402f805d0d4213bc1ba84ad0cba086496881e3070238949c15293929e250448588dd261a2592910c58d0b1207b43084f058b3a06542c649819302221a669c0711cee207a31dc9af095a18ec1aa481f8a76207c0058835100a334c40e463b896218ea773c58d16de1622687c6a100e214dc2ca842d1a1e197410c8017132a16342c48ee71e0a06541fd8610a3c70fec1fb8588a31b162c1ff858c86a312ec1a883c725f9341668288daa1df0b4415d50eb833a098286fc53900ad3fbe29c80589cff1a2c8754e13847e0114702c13f068536de01381d49a5f30d42af83cb00892c263458b089a0b235446b89e111a52dae2e18b6a987f4b2c3694adf842a268429c81bb15bd30d62b181df0abd2ef648f8e39122d2cae1538e4e80e301c4289869d204230d2583cb7113891e16238837f23a9102e38682a30006082c2d284932696009c982407180e24cca156c90312162424682890081eb080c17e936880e30ab4350842d187e01c41089339270a1972038c40b00e203d4156850116561c3478a842d0d4230fc556920f0f0a067c5de90ef05ee080c0f882f70bce2c1c15f918d05712c1e8f69221160e1b4261fc40b00e203d4156850116561c3478a86a1085a167c552867f0cfa11940a28bbd21de14e417b82031dc6) (ReplayFast.packedGroup 6 0x418e52f846d017e125a1bac00506e921c621681b70a261a7443890631c021bd482387050c1d411e28981b7085a21c48318e010d3a411c08d91ad0979418e1878374a08f310c4f48c7aa07b47fc99886a8a02b246413889049a73001c69c4feb8bfa1c143784f81812a457a7a9c013208d3d0e37f869d20193d060c3829b04793c364d389029b9304545424da58dea2b1c17d92188e37065c38d4d8d904619b26b4c005185934361ac89aa99f724f41ae8960970f252c7868b87128930b68f88007267e464490241b7836e144c00b80710d3a4cd20dbc513002e1a740db8c2d06061bac6e39242985b06dc6e4892c836f144c59481b6978b14dc6d241b7802e06dc5e2869d0a264cd4491892f1256343453c8dba978b144c6168bc4988b248c4938c45124130b66b88d68978b144c0db8fd117671bfc5d949a5802e21aa434c92318ea208c55787f79242419449341b7861a06dc3028e00836f0c3402d805f0a261a7470086f516de33ec18680171b923d0470085e7085a1a742898b9d10d225244b8891908fa06dc86f8a37120a09c43fb887e836f1a744af81b70cd921a66e48513061a1a7400b8f411c0207a402d85e708163d0c5e280171c02179c7a188691052271c4118a77085a1a745ce80131b76328c8e783771a3631ec23680c9054203a419c82bf13492f16434882912fe11f48ff861b082a2f146c68c2c9e8724440688e2911cd3d0634e830d0a26372400b840b12d649cc700860512ce2eb449c4dc98a26372270fc9671b7625aa6edc861030a01126e4c30d0d3a17126b4c60524361bf46b4901503ce18fc9c98dda9ad3181437e86f69a7f165429b8ee69a73001430b8d3e9a1b21a449442e986760d04882912103c205041744d01a0aa21a2612c5b518112ee64a4899112892e5e49d8b9712bd2c1e78689489543036c44643f787ee130a528c8290cdd273e97f8d69118d1ec64b88e7d12d51dce0c281cc87ef0fdc680451996e2059c37c43bf94a219ba1dcc53717710e4e7f587b120ed07ee3468d5c838b0efc1dc852c828b3b8432040178a26051428c84270d3a005c49e8969038a25d434686eb12de10542f485b917a620243938e7d073a12e42628f60838b144c0a284270d3a13ac53484b910de4dc423b84910fc6059403e81c5139e387a0e2c69d084e13ac25c8a691e660c2c44b92fb1ec640f200bcd0d09d613142898145084e1a7400b8f5308f224bc9828b290e0a1bd461283050725038e1028772802f146468684eb09d243b427684c50a260514213869d05f60b2c5508e01173a2c1c2f381c5002e11e4730846d08e243ec1ff8345072607ec22d80e325d5005e61680170a720da40f18c35072616b43368185104634e456941c592d624fc4b88487082a2f9c5c388291056258c4bf8cf51e46186c29a801703e616d40b9853906d2071419c4d47906e2a9c3374207840e060c0ea4c1f880a307a616d1ff185a19b2550c2fb0d3a2a82686c513028a109c34e84b9097a21bc686847700fa05946a38c429b0b2a1402286c903ba1582686c1450d3a109c28984b910de12f402f805b10020c0c9b884770922380437a87e316de48d467dc2151b92338225fc0a30489127610381d503be19021f6c95d134e257a0a2c513084e051429b83ed0bfa164c7008b1726fa4b421f6c1450a6e144c213869d093a181c30483ed1a1a43b427584bf26fe30d47a0844d08e112fe0a2849d0c0e18241f6869d0a26343427592150a3243b42f38537084e4da42bd8f4308ee11b41ce84b1231211e42278cfb03123e042b2826b0b6a12fc33a893d12de10542d992650c35343629b84270cba12e425e92fb010248d44ca931c87db1a7429b84270cba144c10c801707da0ea4944449d8d3a051429b84270cba144c7008e251a1a13b4274849d266a165c182917f0b113436700869d0a6e109c32e8513097a4d5c0b380811a8e44da0a2c1450bfa1c148fa4c0192c624248d888f297ef046461e41459a1a361427592150a3247fc21381450c12144c34e860709da13a460084c50bce2fdc2138e77870630f408c801a9b0b343428984270d3a12e425e8f91246a418c0b2899514bd05166868d850a26109c34e8e0126fa39dc1c2814508da4b3c23c92371c3e13149bd4e77884e144c9be869d266a44da686cd850a26109c34e840b245e3894303887125fa343427492310c0e264c4f489809c4b144c6d34d858a2614642138e25098a13ac8ff8e77242a36142f3857b17ef3d0c236839d08f22fda6c2c4eb242a146434e8513266a13142138e01060a44dc1c2846d08f2361273bce250d3a144c99a84e9084e369c303857b08ee48c46214e258a26109c34e84b9097a3e447128e770af64c749204e778a264cca712c4270d3a144c25e84b9081639dc08d8e25002d4dfe29b91e31002157c9ae8d2ea6fb017488b537b8a324dea6c2cd8512de25847228974a6f724b46c2d30526713526553866c97ef12fc336893d12de35244ba449d8d3a146499a84270df20c0424e819b180236149bd8bf6a6d3155c0285357884e12e402f805b100248d224ec69d00ba059c1898c3d098614ec1a6849ca67325c44c88962a66b0c0c6e353338d3a48dc37c533194f219b2982d25f0cd92e1e2db8b870cd94ace1ad89aa934b24744d28908932714ec4c98006a5131a740039231861e))))))) (q (q (q (q (q (ReplayFast.packedGroup 6 0x10844ad4cff85be1c243624c97929e2cd482c868314e235aa5c6c65925452a4e248898489cf005c49243638d324b620fec5370cb900d600b91d1006a07f44ba83631296005c8e880170a0225dc4b785eb1832211c4bf884919ea24f44b7841518e6186c26285b5234224b21b1c96f0a0225d41b184e68cc7005c288846324410d8e23c836289cf13ac34c8b8d1f0a45e433191a102722a121b1c437002e25dc60c884919ea211c4bf85eb117212641b1841512790d8e273852c83fb00d41b189711526252423e81fd104219b20fec01712e61a4428091d1145a4c5c36a82cf05d61a640fe8c9723412a4e1b1803512e2005c4b98691123214042758a93120a09c467f8845154e0d7c3384cff8d32005c8e893170daa0b3c8d082eb192f4d9454243638a02005c8e88363192e25e44a68c19108a2a9c840893e992f0d8c01a8501002e474464b891f1a2e244264bc01723a2325c43591d2992f140464b80171281325e34c801723a221ac3368821145a325c60c82df10d619b44158cf51ae620844cf882912fe253c63c8415116e131426e85330d9216d4542861b0bda3de446e8cff013e09d480d88f499ff197c3ab4c9790d619b44108a2d23a23064435866d105633d4410899f105225fc4118ab323a2253c8d3890b18f2105426284dd0a66325c30d8cfb8b6a46844984c978cbe17b45d3875686c7140400b91d106c625e460c8847109225fc67a801712f217ac45e8437093233fc49f4363806a33ec1b14a9389d61a6416f8a930d9214e42a98c97072133fe2438415193e139e30d8533025e139a67dc50119f633fa6a7c2770ce133fe96584eb002e474467f8c7f0cda19bc24588cd1d5a3ce267fd1d1090e10545c98829104225fc516861b262e16d48d04cfb8a0214dc549801723a233ec60c8845154e4b343364a9389d61a6416f8a930d920dac1b4855d252a0e4267dc01723a21a442f58c1925f221141388aa70c17353c3364363802e47441b1860b002e415c4b6460b802e121c4a04363802e247c01a85370c16469c46084370a7e14048e88499249620a4410882b12fe2c644cf8cf51282121c63c84150a6604bc273861b0bda121c299856906c60e541be87a30e26197e0a882488c1713ac34c8427002e0b7c54986c906d23c2c3318a850aba197c08a92ee89cf16ec2734363886e07141b14035806a005c4bb896f0bd62584305894b21aa24f2305c961002e25dc4b791d10a02126421b86910bd63064421872720fe211c4bf88450b0216dc30d840d082a0e4c2a240358a02005c8e8803512f225c467d896286bf121c49d4035802e474401a860b12be252423e801712e6246445a850118ea208c410882b145a33d434886d10bf22d9c4c78aaf00223c1c1ae835e8c17140400b91d10c1633fc4a28d179a2e306267dcc190b6e3052305c01719f6259201ac0350c16257a65ecd591089182e48c84eb0a02182c337827704e2235c75689048c17005c4b984eb23a2208c4108aaf145a4c5c7e191a0806b140400b91d11ae2182c981835718322e3442284790069182e2808d71002e474465e826b04e230644228aa709d61a64280866d08f22e347c2917906ae198c8d083d50c16077c57b8faf1201369e6a48844997b005c8e88cbc9ae313ac00b891f12ca35a48d382771d5a23726b4c5b7190d345e5178c7499ff005c8e885010b6e378400b8cfba3ce264263dc69125f130f64a78e9f12c9304e67d894a978f076c0f0833e9767165c7f84bad8b821caa5cec30b0de91bae2e38f248d3b004c38b45138c121bc21fdc537178d0d460be91f6836f181490640178d3a144c1fd801700e227741a88019036e165429b937f085a197425c84c32552005c1fd807106a206dc2ca937f0a6e144c34e84b90986315440d810f25da01120dbc351002e0fec00c931f002e0fec0388513036e10b437585fd06a247fc2f38019242a4b1c4e849e98b3a304a4e8c94d10e325245838f608dd71a7437c831300ba005c0389021222d06de1fd870307f6005c03881b70a261a7456386f11032179c6b44351802e0fec03885130d3a1bec37a8ac70dd6059c43885950a6e375491e835100662c42438c51307f6005c0388cff0bce35c400c93268dd71bac00b83fb00e2144c67f85e70d3a1bec5638d71036e001469f8c2c8dd7005c1fd80710a2633fc34e86fb0dea31ec4f443fb87f61bac4964061a30a0182375c3fb0dd6345c1fd8513002e369c4388607248521c62898da7036e411c30745d1823630f228bc5d10c810fee1fd85170a261a744388f570de21c1400b90de87f7274400b851710e210b4289869d05f638045ce83fb1fde12e4261811509fe0f4c0f14b87929a25245d68932965f14dc2c9858893a3144c2168bb308da11e44e8851710e2005c71285e70c062cbc5c34bb390e20ffc71249d18d3a21c417d8fe08a2f145c438851313a22ecc68bc5131e852e1e4a389490bd22e1a28bc8710dfe145a622c35708892696622892a90e3144c0db842d06ea005c8318513036e10b41ba8c7b1c0239dc43889a50bce0ddc68b50ada15a2ba42af4d179252004c68b4e77885a144c00b81b706ea418c28981b7085a0dd434e8e76a1bf24ac497931f175a2482597d1ff165e25c4946895e965f47fc3368823105229dc4bf861b1b762cba63dc42d0d3a05ac0b383f718f5) (ReplayFast.packedGroup 6 0x1e4c74182a1113e20b41678b230bd6002a44fc5050d2620ac67a8821145a208c53b84cb1cbe1f5e79387570a5d1e4e0808aa3246e19c44108a2d133e1a4c80f850500261b442f3882b19ea001c002879322f244dc357933f113e3ba44d541d1898e1084781401582022a8c91b866d267e208c5598a3b002e22ac0808aa3246e001c002801b002a310c3eb8e8314da0a8441a84c70842110421f808706ba03ec9028f3f17860dd42808c791876082c2d081d097870404551865b17863bbc8b18221057e382432d865319e52f0e32d818726011f5e00b88ab104628ec0809237000e001406587d7106a125c2638ffd08422f0c220843f1dde196c043835d27824c023ebc0cb002e20ac67a8007000a10941ba85010fae002c77d84c5153e20b434b83910dfe08c450986c700de26cc735908e8faf005c455842506ea14044158cf5104629dc91b8007000a1f5c52c8ba509961ab469fc52f190305d42044a598d2e294a3ebc6890d1e4efa0e9c5370b1907460038005002a2db40e9826b052a0a847778ba71d05040600280070202002c00d923d106a2964249933f1d0607443eb8d3f0b3a201455884168faf074400280070202002c99f923d106a1abc64087d70b464d044024c8194b2001c002923d106a01c445584c708424f1479884931d0609cc640882d07223c0c7774c81800e001491e883502023732616c505158a10f20e8c1d1000e001491e8835020230b43578f4f26c22e92616c005000e48f4080801b16da34fc2c785e71859074652c867b278a124c0028007247a040400d82a3053207449d689bb00e219446bd8c810a3d4f1e14693c38602099a6e6d3610d5d29660038005178610b4455923d106a2964263841f0e063c5455a8da11d063bbc1358f0294b3001c0028bc3085a006c621851f08e90db61b6855e82034f147988007000a1c340808017103222ac357866914b228247778dc50c4e20d45d2842109a21a3c78a93471d05296608088190d5e001c002859f100a4cfc9e28f310cd2005c45592370c4e48f45d288350d1e10842688e8482032db40038005002a296438681011dde0a649e1859f175248f47048dcd10394f0e5b68007000a005452c810114123bba52cc5a514b1040699f8007000a4f1c41a8e0900a622ac210821d002a310c9e18805261a3a0c152849302014f0e003800500364f0a9e3c007000a48f29e2cc43000e00141468a950fa14f0e2cf89bb0a3e35ea91bc005000e11e491b8007000a20d423d933ea783061c90253bf94a620b29ded0bf0cd93dae207868b1ba6004c7cc8b5b1ed6362a9ddca7720494ee622a84a706a94ede029892ea5fb11b423985150fc6279c15d4b4788b60f4c6e842b98e1a3712159c2b90caa0aca58dc94f09b625e2426c20f21191e8e9718f8b12b11e7e2c48657109a4bf23bccb4719a618043bc474388d605b47734109a29a3b9c0b68472816f1a5400f8415098e108477d849f1f7e1f741cf83a10e8e1ea458d879f0f461d0c4d481770116042406e80d704e602da9dac20f05324d4a558c35d08fe10545589064a4cb083c4f3899524c94ece3848dd4a763250c4ac8ea300754ebe2ce820f22f6467440f53ad8a6e3b2477fceff0b194eae42d8383032e165c29b8dd91a1d4ea62f788c317cd4e9e16f85cd0e161b129d2ca7b0cdd4e8e214836908ba00cc2b24b21852a2c829d0c8a9002e23029cfc68f273b247c00b8912a01b1a7c8065393884a374422d836b09f94e162438674a707245c48f920f0bde4a1e28286930da1459e8b38f609bab109424a8dd512fa1bb484583d309f9354e6a99286a6fb3b241c185370b2a298c0d989baa6f7006448653718d3e0aea9b2c9790a0a25629abc50525fd4d4e306881ca6871084497801912b14cd67468978a667220403a881ca64f1c046e2531d8e9a036a62ec53b068a3172982c7a91bb94c0e0cd858e9d2b3a5448e4e819d0225e297fc9510b7a2562975cf5508864b8e49f835d12c54b6605481470d954b3e1c18ec8a59b066c8c64b4799a62d1a169c2d305654b1e2cc8a08a5530c5c06e52a387a6011294acfcb15d20174789445f9d4625e495586d08327064c22f528d82520b0a944c6a116bd49ce2828912a4cb05b4236524b891e0a8c341429d8e120a728fbc42508e611b40b691f6a4834834789523d891e48de2128bc2a433123c8fa92191f9548d62629058a46310549a1522fa5c6011290dc9211df624aa7e5c48f084a3f2a14ec48f084a37143408bcf0b46167414e829123ea48647e5cfcb13dd4866247842523ee483602e816d24132ba488c51f79e26032422c800909e60dba8fac42508b62d4403a800923e327bc9048472a3a71c3478a51cf94aa0ca476d51ad923e483c1265191831201128c2c7e50fde267c38e8a5b049a06ac0668224a2f313349a95117884a1152827d04f129543ee7258959098e253286fc271204d33e634d8cf8a1af478c1d650638a6e2b3442d82ff13bd415e32c865b06a9411e04a8390a0430f5c27c4fcf8a3611b239cc73912dd3e16150809f01be3de200ec01700393de6890924d00893d5e0ca81ff03a53d0e0d8858c9e4b017c02d81ff03a60d2419c4e9fa2423f3c0224e778caa19446f1819716f9389621b8b349c030a6474c4dd5814a0a7c24a90d7020935ce1fa8ee10c8d35c62f4896c9a2f)) (q (ReplayFast.packedGroup 6 0x61c09f85df07ae08d202cc2df006a0a542da80590152084c592823d0132077c02283d7046a08c209fc13f110e0cec0ff81b1209f162c8c68610910f058495092d0827f0d0c19e81b10ffa162a054c05905be0a54054901b16261d941eb8e9f028629746ef40a980b20b7c01a80a922da04fc4438a5d0b2e377a443c2df052a1d943288655162642340548ddf1eb22972118c231030e24b438c8c09124d01661188035052a1ac4443849700b2413c004821308622c9432e857725e1413e8278055132a10bc239504f85be0a54064816b02be0ce40e1823d0cb6499202cc20f22f6015c062805922b620127a9c4350866015256dc4c71225221e38586ff006a221c56d8659041e084c4598995244201748a6887295b70b7c14a86b10d761c2c37f8231006a16d4592823d0cba07f40438f1b03be14ec4cd932f25ba4bbc8d2902d0a02423c42285810f8e2a9c7a988d9209e255c4a5847f15b53d4e2a18d771ea5423e8e88927262e25dc46e891f04ee321a816c49708e1221e14a86570cb610c484688871649409e75286d09b7f05bc6df4f53871a19c258fc537211922ce32c8213116508c62ce8e7a806b00d410383d507960f5c58f823100a939ee3848a6e9a1f17ac4b74b5f8b36082c0e64b1f813a10ac22e4057a31e460202ac05500ad08c629d84291465081e14a8e99224248ba01ac2950cb2084c01a8d0f0462081c1b483d520023a7c05182331ea5081e11880350cb60a5468f82550416081c1eb845d014608cc6db4207846200d468f825520020a5474f80450146009c1034231806a084c32c8d0f0caa0a545298b5f1a3e377c11885df1d3e077c0518b1e84630f2c1184b1f963e177a5afc29506d20f546ef85df1d3e077c0518f52806b083c14a859b0b2e00d41ea8fb116be377c74f80a308a247da5afc5970b36095201ac5970b3600d41e5823104a9015e02c8057000908c6109865b0cb208c4519c99506a900d62cb859d0b36084c10782110caa196c14a912104aa377c2ef86a504623a7c10280a3004e2c742bf857d20ae409c81683af006a28cc73d8b5ea05b017495081810671409e32d8659002e1bfc1d78e871a753d4e1ea8045163f009c58f4f3fa20a0be419f4b61929e23d446e8b6112151fae13687ea9e6314fc4ad84c7084210dc4a08c3d08f62da46c785b51bfa3a8a78cc6010bfe0012777c703142d3a0e07580269817194c6054e6b850a3b6a6b2cd65108537363298d271af711c469cc0bb13292f264108a2d10461f045e44cffa29a1d0a67cca7919e5216e38d93ab032e216c4ef816b04ca0e0c94e4cf3890e19b23c9c51d0a361e4a54cc2a1153130ee20a84cb1ec12f3600d8a6e96230f4c5884ba58bd22522586c29914912a8e1ea8454953f0d7446648638cca1b6443186d49523084467c49818d360aea3a9c7090ea525ee143823e910f377c05448638d2617bc4aa483583be0632402c42f0cb91d4e16a869b0d8e20143a98017105b13ac029480585aa1a6c36286c707ae0dd41088805008a266c03b90ae900b00fc0a388628ea70b5434d86c704222a4236cc6d90c921b5a357c2eb1db515662638efb07232bb46de437585aa1a6c36286c7150a0b8609e899a80371bec34b829919fe0b7c5e0801b05be1a5c67f82990df62c3406aca850ab245d200dc01b067a1bd40a18e8880370c141818b630686076c10640158b86388a005c2e50d89001e2db8936800b03549028007000a11244168375232e1a5c3c986af0a6e4cfc44385e70036002c3a9801502022a8c1c886ff082a3fcc2da86c30d8a26cc17083d3176111260038375232e001400d800b002e04045519237153e34e206ac375232e0014003801b00161d4c0808aa3246e035200dc375232e005c4558007000a006c3c986af0d2a1d4c0808aa3246e17f499f8449165e19444028671104628ec5598981105a1bf45d28eef221a442c262897b10692e9637e9027044220d415f8a88930304045518375232e001c002801b0f261abc3a992370bfa2cbc5e6880486eb0404551923706ea2e943368823155e1b345c292050f261abc29b8007000a006c4c0859324e12db627187cf8b822f8a20bc225044204c4816437596da005420b8101154648dc002800707223bbc7728821145a004c34886d10a0214141ba87ce96db001400387930d5e04045518013246e006c5b685e70b1e17ac61d8593267e2014945835d106a4bdc5294ae7811a42422fdcae70bf63c62621cd6d0d9e268a3c9c101154648dc3368829138e1e4c5da9196978714f443d4753802a105c0808aa31886001c5b680050ea527ce41180131ac920be021818a8fa319b441184211ea51e4e0808aa3246e001c002866d1052271c70489f30fa21c143c947d18d3e040455192370cda20a44e380130ada179c6cc47939ace002a3a9c26b04ea4f0c41741d38b2e074a00ac007000a00543e88d1b100a0404551923707224ef45d2401582022a8c00380051dde00541388753105d00567778bc3000e001400a91970f26040455192370ce2208451687cf00261a44368850106eb10b41ba4bc3802a465c003800500362db42f385f50bd61abc61d859b0b1d1d4e00380050ea64c4244fc69116cd1e4e0808aa3002a465c91b86711042267c5168013000e001424c86930a0a299428f86d105d64c44798901f0fa2) (ReplayFast.packedGroup 6 0x18549a540c9867e0bac6038f3f000a383c526841f155a032423b83f113be1912526d20f149934b63838a16949b4a4c3488717108630348dc85e50db526d63838a1714121c1c33f826b026e29f40a185d5168a26bc0df8033098a16d49a6833f05d6189c52685e71e320be488a8d171e6e35f44da8943128a141469649b5936a108447f895111a224d43f588e8936b3c0c48085e51e2e1b6c4da8b989e073c0c47f8fe711f53c0e78188d11fce23326bec64b0cce4a4a68bc8f7122a238478f890f169a2442526d34b00be0e14981432b9a2e253a09bc7070d861b140a48137265a011209bc7070cfe0cac09b41bf8e0e167c2e68a4d037e194433f832b0d892c4658886c2837f29342cf85cd0ac2075c3838aa5037e19fa526c5cd0b3e1c1c6b985cd0b3e1c1c32886c3026e4caa442c1ed03ca18fa2bec69f0e063662118c0c701820314107825f0332364c002843100aa08c42c48b2f110a29341aa9139074a44840228f59067108c62188055000a3c648a3857d080208c46be5217841e30440608a57242d03d602d80f4865f1904197863c972716f44754abf97262afc57a53b791be09f44628ea704d64edc9e088e28173085419c93c5007e0acc15a86a114ae44c405c8120a78b085489c8260a783085476d53b785ea238a54fca9f119d3bfe77f8588a2eb15842b386510a722d3c364505f853645d27d2c7c11f49408636390210d893cc61738f3094c7005c9db411f8532417402985371852009c21881871a3e417c7ab888314c649fc32a8c5f023e18429dfd0fb26ca3b5a9d8c38307f54de62828ed6a5b308e496c536f8ea6249272bc0430319381616f8a7d0baa18cc7028e569dab1b0c76a86c49a2314dc68853618426015299fc09f050a08fa994c27903554c466fe8922a60b332c60c53018e12386a97bd1910479083619e834303ce0832977c59d18714af698287dc8433086402a519d87fa05b40024b7d832e166c6f19127233a2df28c9c28f23254a769038ee28be310c40fe43dd8be20f7430d528d8de21bcc44d816f00094a2e1448a94a4e302840a48458a4cb440c38384f3206948f61c2914d223148de4df9064a40b131c4ad40638fba1f6c3e38a7725d6018c7e651638dae0064151825122c6168c68d8e4f1efa225447f8905121223ec23c88c70842141463987dd0fb61f1c53b8441218a3f3404582c2a2c71b5c12882a3003222dc49d8935127e23ec49b916d084208441648015199208fc41b8479010e1f1c97548b7a40a3a2c366847b22c648bc63988b71d6a25c489987c7106e374c1618fcca45f108423d8e8b0fba1f6c3e38a770f821e8c6de90c51f9a1284456928ca40b1b3428285e5276225528b6c93b127e24dc4f08938a2c725549d88950a26f31cc47d5133927636f44af51078f8228b48194f319bbe1b12186cac91bde0c3c18680049bdf2b2437a910710c7147400246d7803213dc26280d105460b3c6fe87090b6a0f5c8998a8309f20bac17a82fb0286483c1a181f3041644dc36b895b12aa17bc43189351bde2af42f2486392aa17bc431884712fe3c8c49a46d7803213dc0688709150637f41eb82cf22660bec17a920f05461b5c2828f311bde179236bc0d122da006426284f70ea61c245418dfd07ae0b3c89982eb05f60bd490782a309f2050c1a1820b0dae21148b18f311bde25928b1d20f22c51b5e3e38ffd1216241479a86930dae212447d919799ea3bea8b6c0d10842006426284f70e122a0c6fe83d7059e44cc17582fb05ea483c15184f902860d0c105913722da23742828afca2db006492484f6a2c71a4c96586daa26f254c4b689670a0a1a4c36a884919ea4de2689c5051a25026e04d8054a21747b493a445f88be25aa837c94f12862c1c21e4bf997f2367a709c537168615841ea906e993b124c33d848f0b2a01c433b820f0a964b545dd8c9d20f201540c4855b08c2119c1aa92bd211e442c1808e12a217438c857d1390681423e7ac81809c27083c17a918f05fa0e948a886a30002384a5c1c0131705411e0af814a8e8711cc3a1846c9f0b027402a4f798ac2157c0c4836b008908c629b8369046110ae215842900a910c6217843100a93d0e9948004963f47fc6434b1da29a3b9a519c597163d01ee32d807a91671aa44bc48878a0a25022f2c9650a0a25420e1c1c31e8508ce17c82b481530be40024099808200fc16e809f2036179202cc05901320b7c14a820b0e1629f452e8143101d026614a82df006a026437f80a920b6406c11f932f26de084c459899520ad08c64ca858903c64882054c03500b2027c542936f012a015404c86b10dfe0a5405482df04622654217835507963de47c280f308e508c604a805504620a541198af7047a1ff4950865b100b26542c88dbf069108ce1198804846303048bd4099852a016405482df006a08c404c820f032e45ec8c09239261e037c5be81c3068508c616f801717820f5c27c813f828e406c6ef409980b20b7c14a80990b2e377c09f865504221d941eb8e9f008a08141a1833b01de05f49508349163904fe04c8597052a016405482df164a08f404a81df00aa177c99783d507ae1d943298a328153196429d90471649026602c80a903be061c2ef83d7013219443b240a985be0a54122823d013e19543b283d7008a08140ea80ef0685026616f829503be))) (q (q (ReplayFast.packedGroup 6 0x25fc1ee83928f630d8c4b8896b002e25e49239161086e1264416850107be44641bb8acf1b5e1fcc630872710160e4e3d8861b082a0e4a42bc50106ee446240fc65914562e2a3c0cb57064e4602331c781049906462ce81908ba31a842e84435815e0eb62ce924a854f12541538cc8866f10b424980bf10ad02be05792ef00e102be6dc80ae8233167414880270231064614881199fae2d5c0eb8190815f358c038859d0546046419b8db7054610d40048d2d00e2167400b805306c60644021803f18aa0eb40578999004e3d5c6728004866f04641518d63086a34b4038859d06c614441c291952426009c4e881d50ca248fc0c841198546358c21a8071002e014c1b181ff1afa0cdc19381190ca219646f18bf724663254002917f0a22484c25e84c51a1a42aa08ccd63086a01c42ce8017103e332433189d124420014233811902e1274600b8363246632548ff807100a620b41c291e30b12484c2f384bb098a42ac4e888370b0234125fbc51517ed207e2ce8217103d35f6541807097ef10d4004805d17ed358e00b807100aa2e2c2ce8995158e3c142c681970c2134b603892c7002e014c1b1882d1a2f24ac493892f263e3912686c8370b02248c682c7f712553216143820f103a19742bc8ece842719641094c5986860cec0b08b6286c749241b149ed929e27b44b94c3b852233224f6c8dd1282259455888f486c7030c1b18071002e014c4f687091506301e49188cb1256249c4718ab112412e2e29d8054958f0e0c72d436389d6416456384eb06c63742563c4eb04a120b6563801723da48ac416825096c31a444854ac796c22722289c6f5158e144c5b9c30f0009272634689c896c344549b18b6085b318bc5a285d9207d01f610a830b173a1bcc2008b712136338415e82d900fa04825b0c6910d2a256a556c1eb03412a7e3f98d6c9513237454188f504f22932540cd0d1bb9299e2828558949b253c4ad81d111b9292e9c48b99087e2a7c46949d791b625344eb893e9487341446e49d792124c344b149c98d2a25624dac68f18751dee4688943126a23fc4898b8b11d11c1e4828b7312011b063348a668c9f48144a746398d2225542828b3a8c6714144f5462f8d364402315c8d512a63fec48146118742184402e88728c4f4ddc4654615924a248c4658ffd11f10e863738c5e863f199476b4213841e084c4ca8efe858f210c3d3841504563be2064c3a121fd030e06187071906123c06480c30e0e0bd43609034837f122446540c3a4921dec061875301930c7c49140c3863e0b1c30a80c30b3216940df80c91266250c47389471222233c47e866904f2007c0d5875d15661c5c313869316c106fe18f8923018616640df9218880746e42b6431fa49206fc06185a50c5610dc2018615063e131c0df80c3058e18ac31385a5086e4a4c2018615063e1a4c9c48599241e193c6c78a4b150218e2315c0c3086e18542d281bf0e0e0a6416f8e050d8a195411e8a430319100e21b8615018616940df828d08061954521862b05be4372315c0c30b3206fc201869b0e0e189c16386150b4a3adc31784372526488c602862b0ad918be4ae89b51271100e38380c3051a18cc3618c83086e18542cc85a51d6e03d476a89d7079e27248608465018e119c0028b63080618bc1a049c9837e030c16387071d6e189c2d28437051a166496a89c9252618543198dfd1d4a488c36184c5190611e41758a4d0bce2a242f2864f1b1e292c5404a899d4a3342540c43706ba2a7c49a8ffd11f518ce2e9863313661dc41a14a4d886e185438386c50d863b5418c8dca817b001405e82ff218126d6481930d11a90b1e9248a4d08420b1c0618615136a16940df936f063d29364da80c30b4a166430a8ad7058e24445568a810c4e1c1c78a8a4d04e6007c0d5875b13f238cc6b642c78c2a26d43838eb7149a030c2d28a81155a16640df8a89051a4b544e482c7169a301c30a89b5037e2a245578fc32621301e13c801f18d12ede282894295af254c2108946955b24d42108932951325442108944950323a421088e6949b233c21088d09487010c01f84f918ed272691c820f1c0a4b6456b49b58ef61c1c64249af88da11cc8fb816d0fd73c4c22d477b8e0e3ac40618599037e123c6ce92188c7306fc48089150c72189c4b24639837e030c2cc895d0cd21694475826d0c72092417592a5124d18e60df80c30b3227244ae462b938e44543de4615818616643838d6300e10c7e18f891281931c1c34d92651511030e383867d091e1c1c33e84930e0e19fc14c8707018619f423c867f0d361a640df8a8101920b1c30a8951126a23a44688b4d12851856210892281930a3468b8923063e03244698a9f098e290a1d8c4c71d090c7e4a8893511d223fc46887eb12850b1e47f842111f904de62c8ffc819323e44918927058e2482061c707026e29f40618b3c810b021402a40c38c4e04dc06486390c5629f40a1813d0baa2d144d781bf098a174c2da87070cfe19f45048493051a36e4101831f254a345c79b8d7d0762030c23193028763445449183b1120223fc6e788fa87630ec42109347181a234a1d8c95112a62edc47440c390ee0ec43bd800502e2119c061915b0b1103266dc8627026e06fc4da8a090e0e19f42ea8b4514fa050c4d780330ba616d46968493067e185406492a08c2b) (ReplayFast.packedGroup 6 0x16436249df8d2e2f041eb86c49333196483c41e783ce4542402c69701462f0414b911320b62d1231cc5370b2e01647f841bd806a2eca029cfdf054a014c060880480a725cc02981bd00e218e240ec0b11f9506f678a81bd00a6207424a90310cf202244b980750c71265601488b7a7662ea240ec0c10526201654a892a8eeb03047e541bda49240c40de808912e6014c4b8843523fe4b2c4aa86e38996344a0dec919153e246475c80530b520a9406091cf037a0992339c26d186d172634d892a861b0bec19e405380a61c0c029892b01771a7c186409d8176456a029c49300a62c3c835802927661c244a480531852165410e893b12e6480c04e88b680a7241497788ef09260a945388029149210c449580530eea0cde24982a50d061b8c5388a4903c60cdc2e486a12586265433992bb27711dd62498a7112be078c48c826d12e21dd411280871ba23c7408283d3028613f23bac775137e2e12029c97100fe257c713893b1292014c4aa84d108420d7423d8d8e8dc72e2c2bb80bb08e519ee1c1874289530e0c9d6407f802625bc4b986650cce259c48c807f03c710c414984931de226141c2846102de078c32c936a88c318344ca41e3892626141c28ef102de4dac4ef8217100901fe4b98667123219944b3801312de01fc0f18431133214dc2ca8371061224aa1b8d2d1231a45341b8425da3460bfc2c68b1d06e1078e03f825d129224ec46b848312e6199c48c866512ce004c4b7864b050e083c9d781e30ca2195c29b8c8512be4a7c18e8adc83c725cc333891900fe0bfc33289672346004c4b7825d129224ec46b848303c616542c68b1d08620dc612f916e83c7004c4b789730cce2464107828704ba252449d864b12be2b7415f82df12e20e1c0f18ad10dc5078e324921e80ff09744b98667123219944b3801312de0dc4254807f050e083c9d78a8d0c1a42cc9368461018e2e2c02a9151000a423c40e8ec90312078c1b3804505ba0ce203fc973002625bc1b8825d129224ec46b84830cce246433289670c9624142188999011a01fc29b8ec90b2a23bc2c6801f04f23b8c0cc835708861f343a680d90162317c23b44a986e209744b98667123219944b3801312de12a4218899908da11cc29b859519fd12a68358ae3050e083c2ca935286e325cc33389190cca259c009896f09520dc4571857f21c50dc646b837112e619944b3801312de26642ca867a9333241412e89490c9632da33dc667123219944b3853727563b8a254c9730cca259c1c1825d1292199c48c801312de192c2338a8d132a24143068dd900fe19ec2c289bb196d0dc64b9866512ce0e0c12e86671232004c4b7835706e23b1429b93ab0952119c54689ba895309744a4893b090625cc33389190cca259c009896f0c9629c4571826b120a023451f8ba684bb25cc3328967002625bc12e9119133228ac4ca425d92e619944b3899914562e2c009896f0b2a257c2ce88ef084a123c3338919127612a402e805f23d20e141fc84731526015412f825704ba235c1aa8365003e2b04482908f2242471c8a8834a958309e461b8c68895325cc4cc8a2b002625bc3328967084a123c3338919132a11cc06389730cce24642548a9f842a24aa254c01312de25cc3328967133216544af859d11de199c48c8a2b153e00140cc90e3120a10944ca8a9311ae09e42478b5106ae151c3f78a5b044a021c6e88b8b0cba12a428f4a9f971610940b7800503de2012515c01312de19944b38425091e199c48c80c508e615fc8d18dd8933325cc009896f091e199c65589188f6305bc96840a7898e2b0203fc94912e61ec446b80a7011a11fc2ce85a300e224ec4af895506ba131c2108b8f0b6a24ac6fe807f12e11ec64a482cb12aa108426389730d26124c59591330f864bbc4b3866517010b2e2498b2b015d029e151894912e6235c7a78971070e24ec03f8955013b014c495407f88fe14147fe8a3b0f8e1f6c41b852f19023f3203ac0710d06109c1b18017105a167c9b48455098a01d44bc896d128225cc2dc84151d6501d603884270d064da422a84c508b60d8c00b859f1c9e00a404e80a700ea01fc28091f514aa05cc16590ab1ce50b2e2cf882d106220ec5168cf524ea14c43328ed280eb109c35082f5152a01d456f40a780e2109c9b4845508b633b400b920f0b3e4b2c03890ed098a0d8c4168a2b0f620b2c4e381dd03ae211c93a86d30a020bac03f933b069626640534a2b8b3e25ac4b38ed313a316e47b042cb802e483c2cf92cb26d201c441687b1138e211c93a86d30a020bac03f933b0596029c02a85390aca076c1a5899981be27ba3d8c017241e4b2c2b6409d80e2109c341936908aa43b422d80170b3e1ec404e82db03124b2c9318bed15ee1594907807f125616d402a850127724c5c1bb8845108e31844bf861b0ae63b4a3d8c68300e210dc1b1801712f225b44a08d9d12e62f4c4058c61086a325c87684e91ace06248e3891e886b02bc2d443dda17a2a7a057c435015e0d8c12a87b100a2005c1b191ff105a0f7482c84c50d5220dc41c883118c225fc516899912e625b45d18940933347fc965916d17d6259c42bc9eb10ae15ca3d8d24b015d0f761b18393a3fe0e4c4b1407780ee01521c9c363002e25e48b08437093220b43d8897112d6491c60c8faf108a210c4238c610e4e)) (q (ReplayFast.packedGroup 6 0x83c15384951d724014014833118ad12be247842b08b63e1401c8abb222e2b8c215845b116e1acc3288ced0c2615fc1aa84af079213f2309c65115762b8c14392c7041e09843708383227644643098590916f083c3d2c65d0a9f14ec7c245238a9e248c247852312561a0665a80388a471a0449887a50a46137c26481788f4b138426681788d03153c49184c5002e2494265892f0d2e1bec361911f0d8d18565cd89268a47153c4918523125e1c2475888cb06c6131430a88e3124206fc20a8bf10bd62494282889d0f4a2c6451687df204e1b64299866702ea401a291c6170a9e248c26280390d4a132c49284270a461254152868108a9148e465854f12461b34734861511c6227449081bf116e24341398667003e10542628dd120b2021c1ab8ddd0f4a1ebc58c8a2d0e9a1f7c06e85230da217cc7cd48b78a9e248c26589250d4a185c2628039051a123c82c868194e24aec34146158a9e248c1d680388a9f10dc2638eb7263d05e675b892e807324a4340803912563f5448686690a9e01c44928923018624bc26892151242108423d817911962a9445b4039924224a42a7892300e224942108dcb0bd200e414686c1121900e6494854f124642744978071124a30b449887030d0205e4465847b098e185c2108e8f11c6007c5e688f90c2a09e404687c30f9a33944fc874d02e6359c06c890d01620c049e1803915c130b626386651d4a4de22a7c6811252153c1468fd5125605e449081bf082a123c5a88a49126224bc90a86650bde01d4616892497474adc7e5454f891e1a04767829912423b4c49584151daa06fc2a78931149201d44979215124a141421e8ac317453b3e4948ecf11c62434769892b11f23b54465826d0cd224840df8415091e47d41ab8fcb0e3f3774058871f0f492aae00f91f51f9602c45554ed582f21a02769c70d0d02167c6e24ecf8546286c3404ab5909a457c3aac5391f091a0655a868121e21d52762cfcb08b52ad649487550d022ad43818eb38b52371255ac08911961c0c49388e3018624bc2478b51156a243447c85bd0cd232ac2a14c5b86ae47d2340cc5b0eaa123c92b8c5b1b72238c494890d0eaa123c2128c5b126219944938681016211cc1bb856f0fe619cc6ce88f88d03316c494875512622434490848f0cca1c3478a8681119609ac00f8aaa98b724a4940892f1d6e24ac49489310a0a1a4c61948b798b623e23aac8b7125201c43aa8922916f01c44928923124e248445b892b1d66131c49184210b6e2da2759c47b124122de03889251246030c49784d1124e248421088b71196120c2de8b68916f1c0478a4755924a108449389310cca3a94610892082f30a940bc859f1ef905e6494892b02f2248c03887551fbe24c23aac925098e199475285051dae24820bcc92b054a032c494889d01121254759893111c6248401486650bde105492488b7125e485447c8075124a141426589b50da244f465c85c7108a05cc09689a918d629543aa890d02f209b432f4eb786c62492759c9290112125415280031c9e4a04924892e9d4312543414e858d9a48aa73bc3632645139e284850309ce24c2735d36104852be6105870506022b5472d8af902be45c272dc30105120cea719c0870109389e734924e9c3f140423592bf0da1381682281789bd7142c822852e9bc7142c8584dd9974e232a6e5d115002e48aa6dbc53b25b936be1ea85e09b1f3e1422e4d7d851239da6b1c4591a5b044404b4d1392de24b434d89750d3e25dc3508957127a34362dc85eb136934167b182b2955b35ec23641a1955a4d3c0d04cff8df63f92672d2a90881332e20a89709503120c540407d802e01f25e4c691179132ae1399184992f10b497e4c858d224e3a637c6cd221517ee33285fa886710cc9dc4ba3a3d649f257ac66718dd2afe2438abe8037030c00d451982d214624c9d361252d133e24084ce8e3310bc5d14435886a0072373c48715e912de08b84b68dbf10c4978460d841e4cfa169c21105a510a62198992842f083c735411188523cea02ac11100a904360868054822f045c02a40938126015204bc09700a9025604a8054823b047402a40818102015203cc07900a902ae10b80548013002405540ad801202b2090c009024108c60f181bba75e0a3442d8118818b32141078431018a147428d86e7211e0d240f282630c1a06ec65286df0681031610780c50462098c063800516de443c0f286f70e0a1c625c3c8f31dda24fa38ccc850862083c131860d0376329434b8689018e1c642188ca50d2e1c0c9214719802e19ac00987190cda208c4148a77138e423c24b90fb067211b45c382bf06ee387c3568fba84630c4c1a440c580be0174642820f15aa031485980551fde061c1bf819d228e3b241184c9589a2248a642c20f086239ac0608c1106260c448cd86e722de06747c08054899f108426783591a6932066658bea98d302345fc4b0f961e237222fd16126ca117a617cc2f0da12fde02988d6961f23345878efc97a718ac4a34ba39d4211b25c7c79326aa04025c5cdeb17d12d463818c82961f141446841e78686079c19e4adf92f24aac8aa8be695a3136c5cc4acf9ea223520dfc1bf12412a7e30680548227044c02a476585be1d94362814725ae077c1eb909509f12a4e1eb833d0676050c0ed8044947f004c5bf4a2b85be) (ReplayFast.packedGroup 6 0x1124101863e8dc30e0c95b4579886211ca04ec43108e611b405f809d16390f661e7841a864f02fc78c8ac723a90c66105864085b716f41a9410385b60f645c986e11396457413a8e95042e47fc51782db07b22e4c4e5915d04ea3a54370820f14ae3c6413585b505d60c048c78e8102061fdc18c900310f6120490b866d0c2a4bfa18cd12106322032081c3d905b61b841358b931396457413a8e95041e0c74801887b064e0ca4517918f23fe295c78c85b51822030490b91a325fe10c4210847322de11e401483f301f619040438095020615e41ab8e86945f1b841ec8b931396457413a8e9505b627a610b900b1821272e16d91d323fd1b861ec82db23fe2e4c370938c90f716f44a247f78b7a24da1ecc2db23fe23cc1ec89090dc309ec8e9915c87b323cc16d91ff0dc23a5413a83d922b91f8617e82ff00091e061078bfa8eef463c10b46eb8602085a370c2db23fe0f6449f86e122ba004c10b91a3242e0c0464992ff21f64d947408cf3129a10845e446e1927e47fc16d83d922ba25ac10b82eb06023a040418cf287b31c345d442db87b22e4c35a827f22ba47fc13c86e11d2a1c341358ebb271a16d437582fd05fe00143868ebb24ae083c16d43d98dc23a5413591ff0b6a23cc46d827904fe24248ae820f258e1c3455d8777231e0bfc16dc2db031a2fb463e91c717760c6420c844f08a247641ec42db8e1a083c16d8209211e2f823bbc6e11d2a23cc46d827f22ba09e448491ff0e1a09ac96386eb841e03d487546e18dc223cc13988da8dc32e4c13986b58b7a234a340c7050bfa18f41f983f11fd619442c446498e0a17f417d8bee8c2b28bc53241658592421c14082f5152a0acc0a7ce6702ca0482085c14f0215184e01c91b3125918462cb801c8a4719b453c8d36896b09c480f444b84e20b0469193a4858f166c10583c50c81070e7b592f8837f14242fc92f8823f16d43654119802619c411d8822816f42fc33740398072047c48681e3016e06fc9d78118837f06fc05b81dd023e00e448681e3180d02de0ee892b058e24c449081bf124600e408f890d03c6232c24185230ad2227425a88e3038624bc1b189250a0a02dc7bd8c72838707740e18649124224ac20a82c71262148c22544b58522216a0e1c92103ba24ac20a82c71262148c0e1892f242a112e2f589d0858f047c48681dd125606fc4918039058e24bc90a803b124e165477742c7823e243401c86fb0d2e3eac1638e09062637ba163cac90071070e0ee892b124206fc491852306c6249428281798fc231ca08fc11f038624840df892302f20b1c2418f15119505e60df8923007224842ca892706ba077449585230c9a10844e58178858f06fc4918039023e24842ca892706ba07744958523058e10fa0e1c1bf124600e44908595124e0d740ee892b0a461c2449792151395047e08f89272062232c0ee892b037e248c2918921038623e4046884f058f1f244df87f68387077449581bf124639ec49792150075047e1238039023e24bc73d930109520b1a08fc03903ba14dc0df844b05463a3c49884b50b12179c0e1811f176624942da86e2838700e429b84b50b1a16242f3844b05463a3c498903103ba009c7ab86a5242a24ac49084151196091c0df89230a4623e4046826f15ea08a417582bf0386184444141c388fe070c98a83390eee05cc67b44b58072112c81881dd0d4a485429b88cb125606fc49183831106061c47c826f262a07443998925106e39dc25a444b8d4a48540ee892b007240c44908415037e248c465847f048e148c44e88e30952007c163821d275a0ddc1cc87a7163229dc3ef86eb0d5a14d40bb82c2858f00e429b81bf1375077634084931196248423c82c7106e06fc49180390b32282447c808d0186485449784b50b6a112c3e68a5b03ba409449341dd8072166450488f9037e0774491444b837e248c2918039088a213c1ab8ec3124d0b1e0df89230072166450488f9011a148c3e38733109e249c0eecfd5262a24320dfc2c71196077447c8039037e030c384892b15062484471801f04f2185401c81bf0e1216546e241bf8072112c2ca924b0c26112c49789211256105416381bf1196238c00f80390a6e16542918425091e48f43a18377073242dc3d346138072112c2a2c5950571112e01c844b125612be2cc82b88897249c49785c3242a148c6ab42c78072078c4908039054e238c0ee88f9121a09b424a8523113a022475882a512621c343848a71125624bc90a8927189e10547b08e27198617cc41b8831058216046358a2d0a8a407c95941dd80720774153899483bb0a64539803903ba238c247906a83bb06fc465870303ba24341398039258e24c433387091efe24c4490801f1256105429180390ad222744979215189e389c7b08837107629dc3a38cf502b2486c36782c683bb148c01c8287258e24ac257835703ba114422588b7157629c434489270c262fb435a89cb125d184e01c8287095e07742288a71124e4b1c83588e3089622dc3288ae30c26232c1ab89211256083c29186e103be014449281bf0f0210546ee89310f4e21ec5578b85125d1b8625781dd08a200e414386e08f03232c49081bf082a14146ee8aeb1df5077601c82870c26009c257820f047e49740ee859d0f0227a20eec1dd031a0dac89046e1a0d629c40c64613850e)))) (q (q (q (ReplayFast.packedGroup 6 0x4a63fb84810d4a272497f8421170504069a28d290872040206dc0db0d4a39c4094915d0b3200e415c801881b71a9406d8e951ce2070c2fe8e810cce3c640a685e7025245742cc882d0b824bfc504870d271a0aac35a8313106e2114368850d05b6371469b887a86271a94094915d1ce21c342cc8dc50e661a94094915d1ce21664504938d01b63a541378ba710f50aae352812922ba39c42cc825f8e1a4d320e1c6a502524574738870d0d4a070c738812922ba16642da863d080a00e412f8ed10d4a04a4249915c84bf1a947408e710252457412f92c72719097e35a8e710d4a04a48ae85990fee122412f92ff1b8a006212fce710d4a04a48ae8599087a1f743e38ffd1b8a21ea0e1ce710d4a04a48ae85990b6a1c0431e81dd0e021a7c28983f3251904a618c86a51ce204a42fe8e810d1a179c0e180db1d2a19b40a680130b821a944118821062629dc51692ff0da2381c127850905d60aac16d8e5f271904a60e181291ce216d4352831907823a0400b870513964bfc841863d0a02132c081840504bd0f060e186a507824bfc1f784c509b621ec213824f00b61a8408d89dd09790fbe35283c125fe1a2c18c81c302520fbc338882314ee1ab412782bf05f21a8408d82b7158e08621f7c1c300ba04a435280db1d2a39c42da810304ee082c35a864102fa0f1420d83cf2636478428a8ac71a3a05c21e0c3190386017409480130d4a036c74a8e710b6a0c4c338810304ee09c410586b5271a1904202841b087a0f343ed86ed047621ea189c50509961a2c009882110562a9c5168cf51ba63c9c1e041c387de11241ed8e710b6a04a435283131d02070c97f89c90b822baa1f7ce711e3216d409483190d4a0c4c740824f03864bfc28284cb01b63a541018641080a10f43ee8aa70ce209dc13886b5271a434c3fb922f10f50c6624387f686271c14340880c8387093c2da8e710252036c0e182f708921a8478c842d033227741c284c30b1e0fbc18c819a83871a842da8e7102523c642168ac70332086415b9105065e0f141e784c083333c64563811c8253066435280db1d2a39c42cd81030cde04a400b8e810626208c55985c103860534214850905b510a6346844b271a093c155c6a10236265a0e1c6a501b63a54738859b0206070c3378821145a04a400b868d1d0216d4028831310462acc2e0844908520f6c15582db08964e3412782c904221a8408e82b683331a9406d8e951ce2166c081866f104228b409480170d1a3a0418988231566004c2e092f90daa0bb412786a10b7a17e41a9844b06e64e32094ce710d4a184c37081c30c2a00140a686a525fe2724738859b020619bc41187c10b824be40cc84d7274a04a42d884a28dc31a9497f83130dc239c230ac6a525fe0c4c73886150dc3140428291831d0118563528e710b36040c3fb866f090e0f6c4e48821145a2a9c06d8e951ba60f04309ce810c92093a1e0c5c116ce0b6a189ce710b361a94081866f104228b400982eb049e1924740868d0daa16f42f28e710b361a9408181c30cde093c324868d01b63a5474082f90892208451682eb00261b54280899f070a10b467442ab8d4a036c5b38e948387070c17b824e83871a9415581c31d010aae73887f70d4a166c08185b5002e460c86192ff0a02101424384cb04bf3b6433741c39ce21a942cd810301b63a543458e43104228b45b386a51ce2166c0818e4310462acc553868b0fee2e4c06d8e950b82121c0e182db0896374c270938d0a0a4e9497f82bf216a093a0e1c4871c8620ac67a8821145a20a458c8aa70d16012428481c281b7297c3fb8e710b6a1a9406d83830156097c3098e81002e4bfc265831322ba121c1e086f91e661944155885d106e040c6ac43c1848e28345ae431386261c041e086f68c27036c1c180ab04be184c0638269032e2e4c2bf826306ee297c3fb828d0156031c131826b1ce216d4352915d1c8620a43b08b190c2a295c35a4615891a007c0d690670731184e12f80db070602ac6c986e104d1097e8d180da84b34adc12f853b0b2106662fc82da81b7297c3fb8e710d4a066405880c701824adc35a853b158e21742c88f690b322e4c081825704be11248ae801f07b61234338882910561d843a581ad01b2036c0f9817302560ce415f868d274a05d41e182da8333297c2188e710b6a1a9423b819905d61f8418083f30a223a0497f8259234a040c309915d0b321c3431e46138c2a390a12cc65904b106667388a5f0d4a29849c681990c2600145f68659171a08542c4859917912fb63fb86a5234a295c1318b930d6a0a34776915c8c2710c423b84730d4a11e43fb8613234a098c5c9828d0516457477686b48c27196405582151d0e0d5c3098926833306649cc8f6897c310c423b4a5f8d4a39c42fe8e8117c2457478c85e70fee2fb406380ab0706297c5d492fe97db1fdc3528be122ba121c7388f19018e17f474085e71e5a161c52f8d2b25fd2f867388f19018e00e410a8309051a098a5e6c1170565024604890909793477c8ae4ba9890e34aa575c0130fee132c28284870cda20844158aa7145a33d46e9852f208a0b6a570c20f040e3104329865114c2031c95b800506fe0d9454e49dd8a2a144400248198b7a2572189c5990e023eac2fe89dd14fe18f418983f3103128be00c803893970c148c1480d9e32) (ReplayFast.packedGroup 6 0x25e458d88dd129e17b420a8cbb106e20ec3e38cf518e614d40a981771b161cc43ea850f084243145d54ac185324df255cc5370b161c247a78e7b1b8a4df2214c425091e3744214845a940302348144997940200e2433c411180d1df611d8948895b0a6482e44118d9a17ac2088971070e4b2c1b18ce9095a38fc21085e7158e24ac3a9869b043232b421881fd196d12b62f5841112e20e1c0274411882238fc2f58bf70d9a1df4656808d00fe20b401c801919d21084256848318551df62f392cb070e219c29b8d430bd61df40298299132e4d84846819b00b6334c0f5908f17920ce2433c6cd05ae104471f84ad06ba1a948ff8e2b0a811df696586cd070e2b8c9d7886688231b341c385eb0bf22fdc45a882d14ea123c212826b051a0a6448c8cad0c2a12b43998c6b0912396420886851b1620ec53b8cf50efa1b3c7cb4387957217ac55c92cb15820e1c1b18ce90d9a165416b882d00fe141460687bf0b6a21146fe931699bb0bd49524ac195720e1c1b18ce9084238fc20f92cb095a1b342ca82d70b3a17ac5fb88ef003e123c66e8ac1195933a62f5895499bb2fb41c34cb780a632da661c4c722652ae61c385e715721bec34b8cb99b3200e264ecb450066076c62c4ab9957225cc6b8859505ae16dc4a0838706c6256c0538b3524a931f62628cdc98af0bfc8474bed8ea600e255cc9731ae2165416b85b7128216741c3836312b6029c4a78941082a23d4212848f19ce1fb4505924911ba26bc00f84891eb50e1e627859513162ae462785951316005c16b8575170a17ac62785951316005c2ba825500a247fc4df883917c6131482c8386940b132c5f18505232e20ea4c5c5e713162fec2ba498b8bce2fec4c5437d803e10542658cbb106e20ec3d48cf507323bec36e8a0506f9262e627859517da17ac4aa82d70996262a5f6cc4f0b2a0b5c4168bed12e52e2e5c58cba940b141c5024c4f989e4b2c2f385e917f625b22a6c54d08b5313e9658c0792e6179c5fdc57d00712fc64b585e912e12fb67468e44974f05943514ab99572005c1b1825500a228bc2138e2508a92ae600b82d7098a005c4b9836312f220b4722498ba3fe25cc4b88b8513162f8a45bc8b71571289e955896a8953165425449978bce4b3c9654867932e034a0d5c5951d85034e5c980d312aa32ec069893512b62554513883881a72e4c247849308f2219c06988dd1a1a235a069c479091e124c5c988670d4a3a8c5f6897311de2524282801f174e1f1c3af8f5510ba021c4bd82bf1f9a20ec67a852f01a606aa5d3c7dd106e2e9c3564bed88f2123c2498b9310ce2ec41ab86a51d462fb461e8bf10a022fec41b92010d512fee47a801f091e253c20a84790f8e1ea47fe8f550732242c043837712f636a42188477256e0d5464e82dd1a5d2fc680e8efa97db105480e843c90cf24ec49988cd10ce1f1c7fe8f5511f6021c4bd8bc9859200e25d8cbb1119e2c1c47392bd20dd290652087dc97631a947518421087e1f2451d87c716321f6c41b8b0f0d5a2e9c47a8f7512e52e9e6f1850508112e4e2478a2f1c952e3e15f897a971b1a442f5907e96e70304898892a96bb0b7c0f3823c968309fc3384aeb852e2d02565c48f0b2a47d2547c45303122a3c22d823f06d24d82229c24108a6091251ac6a1146a0062286c6930be6143497c4aab850e2b8c03a85a8877308641dc497b841e25ea53dca7b0cd9114e32c93a326c10b965a282e509ea2d14542818908a6090c32c936109930da42b24453968a062427a8a8508a61d542b244078a061324203852c94bf010c2eb8bb094031a7c9614997891e28ba43dca010da5218e2b185670ca214e42ed82cd00aa0aea42ec95517ee3ff448248198a724ada1b7cf1325060dbc22d480d87063e123fbc2eb05651b8609082188d6b4d8c01c46818d3e00e231ed0d1118e09cc47b4615906e21145b386848c270774247925683bb474c06d89150e1a23240ee8a831d762384135890f003e2b2c5c241dd922e2e240ee45bd90861fcc42b45ab8c06144e5b986f483bb1fcc421885703ba247a251c501223111265578a770a821aa41ab9234887313849d2442987a6428218cc285200507760ee870126421a7c6948b8e8387179c65c4129891e0a4c14391f48207123c3418ae3052647d206dc6a50252457418c848f0fee10a4352812922ba0c64738870d0386036c0018c831726040c74a86691e2a2aac35a44299ce21a94094915d06320fbe2478d9c86331a94094915d06323a0473883c18e1a00e434f81008633070c33286a50252457406d807125fe21ec18c882d0bea108476643198d4a04a48ae80db06323a041e0807126ad0f06352812922ba0c647408e710e1a036c2da850525fe3c546e2848f00a2093e6ce91f4825339c4094850107de179c1e087050dee0bec12743ef8386004c3fb8487191904a61f786b503861fdc243866d1052271c0098e710782005c21481290bce181443d856b062610942488df687831a943fb83c11d0110a635287f7090e19b44158cf50cd6036c73885b5002e1c1497f84cb0a5a101431e8643041616aa1f7c68d0d4a1fdc243866d104629dc1e08e81002e4bfc26586ad105633d469f86a50fee0f0474083199ce21c1428083188783121c336903b03850c66806824e8627146c43142ab89ae39720e1c0db1031)) (q (ReplayFast.packedGroup 6 0xa2c1808b2921761bdc32a8603215130a620a8e6298430dac99547b1a29a1ec22a6c6570a9923161518e4e8c7b087431e88e104de2312606cfd51225301e341845904d638b25e4c59b21052ec64148b191f890336066824c8957351c35441818d4212ac15e87e313dd040e0818db903012e865d0866e96f33d4c3508b791e1613025cdc59b0039103620685030a592e3e10791c4936311f460440f792f225cc07b89771282121c70b40f792f2480407b4999947629dc69b864d267903de07b897700264b1207bc0f71281184633685e19452189207bc965163626c42629335084e115423c903912f2137c27084db0e1e25dc4b988c1082a19b4411882914ee25fc58c8be913322e6c2f0804323da1aac15f8e2f0e5606943cd8e63003e237407b80f3041917864b9897712f21314213845508f219b4414897f17d2105481c84df09c2136c0f9847912ee19b44148b19104629dc4b28979118217848f686110d5623d415f872b0f36398c00f88dd01ee03cc1a145e18abe30d42f049b192ee25cc1ab89b1266a4da44a08487082a19b4414897f163226641ca8b8f173714dc6b84b8f86ee179c2c48d70936325e44bb89b1154e33cc4a048b392f21a344594b8b8a72025259ac6cb20262ae60528a84955749b48544a8f825a04c406e4a89812e116a526c0ab0cb928664f085c322a62f8a40ec5e5103a14149b289e112a5276e798902091033a8c00c91ee903b14144aa474592e2307448e464f82d20aca195c5c30fda150a0f3c0a3151d06060c08f150e1a040a0c0c1810c9e0cac0f3891f11ba23d4139803900322932195c1e70c9e253c485881d06563a8c081829912822a943868ebb12ca483c61041e78c9e079c61e8fd50205079e3278b1b12f2253c47a894111ba007c24481e70e8a276c440890a93b70a3413c808d01b202c454a80389103193c58d8979129e250446e8489103a256c1958bb1087e3f543e48965137e151a40ec071258e22020f3ca3b14ee111421f8087011a19340f3890a8c9f193c24792570205193e212848f0c9e20744ed845b19da47d43aa81030b3e4e1a40ec48f1039276e327836b06d2123c081926b1965193e212848f0c9e276c88c847302da3c4c5a349db8c9e23d44b288dd1282007c24483771432416427984e912f2256c4ed8973049f123c65a824e93b710544ed80149433123c1e98dd1252a207665a81028c9f0dbc32784c51f6241621b7c425091e4464239816d06dd193e081837711ea259448f8425091e193c4858cb51cda19cc3f9464f818625e44b292c7197e39b20f3cb8f0d590606061810392822a241b18103106e16044b98ce712ca06042ca864e8303060447a8973020620dc630896d1ace247c2c0888119ce25945448a192492079c40e418195562a2408188370b0225cc4b2906503012aae9808a8992e625e42dc8103107225fc0a989991281220608188370b0222044b28bed170a25e2440c103107225fc0a9894111022a240f38e7a951325cc4bc85b913332fac4b9488192e62504081883912fe054c0c08979103716e45f5464f95120602081c64f129e060444088dd13322ae45c5894112e623d420a801f0912054c4bc85b917d6202c3d4839906ee0e6c1ab8c61129e040c2ca896d1ada2cd448f8425050e152c5558ba71949040e0a9894112e625e42dc8beb1016318440d896d1ada040c48f481b8a6e4dfc0d58c35111e206c2158d8e9573193c4a78181110226644a0853f11ba25cc4bc85b91182054c416890b1cbe1aa426f80310f3a2ae447a8b8b8b46492a55cc489082a007c5f593251cc526664b9864f030225e40a989651a8a2502440c9730c9e06044bc85b902a625045f5880b0b022204673896491030a94327894f092a25cc0c08979105a29c403a850f12b506069248181129e25cc14e88f5166a2c3440ec8dd121609e4384896d129e2cd46e2842524aa247c6b387f30ff219cc3c18965235a20745654181929e25cc0a9804f0b3a165447a894112ca10542db87091d62237400f88811016187c0f98181121609e45cd41818e120a6416f833b06860584190818091033d944b9464f8c9e22044cc8a89951225b421b832b105a28647f14a89886e25cc0a98ab912ca2e2c3848a6f1512242a5c5c537086e4bbc61481e3158312a44dd4ab9a1aa25024ccc9731b7625e2440c9731b762202327c43703ce193c1b192328c9f079c4b289730b6e256c053894083cf10dc4b9882d0b2a168c4b6928500e223d44a0832b0c9e105423d8ab912163f8c3848f15051a237400f8279173202343e487cd19ca2c643a68a5b02e60e6c06c8c3103ce08341ab80b10bb226642b24ab98b2a2fb49424a01890628024f6c7f50df1220600b836312f1219e87d8cba8fab16e45c5450f8b723882208c5371fe10e1e1528ea086fb196429d8f851101054e627856910ce10441c3882d02a6143c14682a505461f546e2848f0e061c2419682d7128225e446e88f523fe17b42248489082a007c1be87a700721fd44ad839906ee325a3eac50f054a054c15184110bce2fec4f6450f870e29d47a78153082241749194153870e40c42f38387189e2ae429b8ac70ad2219c20881531b8a29d438182a3128225e446e88f50bda12241be895b1262086451a41538bce0e1c6278ab90a6e162c433841127122b0482e88c11282) (ReplayFast.packedGroup 6 0x1a0e01288910092011c016802b030e26441a9467f84d619fc446827d112a0b7c107833b18ae0d0a33fc025112219fc460861f06c222d40338abf114119fe1808697164e1bcc1a8840116de215230fc049008e00b4015806b0a022c9c46085051e8a22a445280c1085a2cfc23b835306ee22846c88a1f19e50d861b0889504e2226413e888d04d61d2444e4361804a2244105826b06c2223413b88990c3e22c42cd8625804e2d5a30fc025112209ac1b0888d04ee226430f88bd19ee19ac0248047005a00ac31284cb09b622a44528b9b156a42241a946258dba341c3ee461f841648e416f870b16460d0c17f8a1486c322740128891114233dc0248047005a00ac68d90d306a6229401bc03719e509062f5806900d6188c6a4880a806f0d745d84025804a22e4120827f111a09d444c827b006e225218bc21521f90b6e10782df238909060128a1d1171035e4158cf50db901b6107806c804b035c45e80c3116a011c024802b005a009477a82db118217bc12042db81ae22f49b1889c8483035c45e80c3116a01a403582db0482225418b90708483011c024802b005a009477a824100e222a445288a101ae22f406188b50ea630b216dc0d7117a495444c8025048201c44548693008e0124015802d1dea229421080d7117a030c60e88b48483035c45e8241091e2c32120c89505b6223413c824085b7035c92488bc84832284012806500ce2234244848f23ea0d847e587af01624c720d7c50524e9035e16d87a90482225406b88b5008e0124015802d004a3bd435281a500ca01ac0d788c10cca1a2c2f78fa9100e20445168cf51142187c368843d073214044548377223201c20d7c241112a035c45a86a5034a01a403586cd2742132c30f86dd0fbe25fc0d7461f914200a465b42db81ae22d4034806b05b5090606b88b500d201ac16d81a5005200943af824111320c5c30f862500e210c47788a55130a0ff40b18b510a3d189601280d7116a1d7c12088990c3e0c5c450806908621dd422a84c50fa9187e01283170f521d1c450821d00ce223419788a509120d8662d8fc4865f02342418b38862f1d1c032806708f2124c247888d114a09e49c542db901606be0a9862281af1c34012806701ae22540d788a105b63f141ab8f15049e22344528071011a22a459c83171ea90b6e3d7871d19a50906034806504da06b20d7c047009200ac01680251dea11e492b88990cd22254136806900ca06b43ad89f9133e09340588431131211ca06bcaa5008e0124015802d004a0d4c45083ef114a01c445480db014d018e2108062806f09ac01281a51445009601288b901ae2872012c0d7004a22d40a98036804b00940d2859904b621d410c889c806f01a40328037035906a63868eba81af00940d48895041e226406b82731119035e01281a9112a035c45c92c7116a06944508995114a3c540348709117a136c3ea41a9804a035c12088b881af09ec13a8895041e2262012c049005a00ac023806900d6035c1a98025116a16dc2a18aaf10121892012c0d7004a06940c781af117a06a445c8a1d04ea09fc44c888d247221b404380a3196622a4452866d098e10845bb41af805a011c024802b01ae0d4c0348065197e2e120d4c02d008e012401580d706a606a4034806b035e1d743af8aaf10162e1445e80c3116a054c2db861e83530124016802b008e035c1a9806900d606a42cc88b502a616dc723861e835309ac0168047009200ac06b83530cfe1a0c23c8cd30eba1d8c5578cf51d6a2e1445e83630df622a428288c081af01a403281a911720b6c45a815301ad0b6e0d488b9065e0b6c0d7432f84d61c3485c42db818622f43b18cf5172632d20d4ca1d0352230413d827504fe225444c86eb111906a60348065035222d42f580d6835328742c980250a6e09ac13d827504fe225444c888d0312295c1b08f1916aa173c2c4832f0abe08fc1a2809481bb49e40c540d7835200de4098fa8804b00dc45c8025112a09ec52880371172009444a827b00d201948c3403781ae22f406188b517ae202c2c087a919ce22b429b8595168615842eb85950a6e0d5c01b865d1f8a1ac423c867c81af20b4012889500ca019c06b824105b61664386934d1b8a22344529389011a136c06e883d0d510b6e416806900d622d40a98621101620242c08a7719ce143c44e88ad115214dc51a424184da09e444c81e31119035e0248047005a00ac2da82db0a6e16542b0402595b222e401282990481009656c88b9034a350c01280d71a8a32dc4504d4595b222e43a9889c81af2b6445c80d717ae4b1c45a4bd78c2e054c7d440d79a8622340438ad911720124016802b008e0194033880b10121d1c53b80dd01ae09ac13980b1047a226453082bf05be0c7445e90b917ae0d4a6a1cad9117201a4035829f01464b1c45088a5116a054c311880b0b02419445685951c252b660168047009200ac6a1835315b222f467b93bc9a872b6445e8cf71a86384c1358a1c9a8701a40358593116a34fe2dc861095b328741358ad89a473a6c3364cb3914212042468cb299ef121c4504b9388f22e4c36e4cd380d201940d44a1d8cde28740d74cbf8fde1c740d44cb788f612244528dd5111932ce45280a31119325e6a487dc989f083c8424c35a09a14ba57bc29515ed2d0624691d7168130c632886f49857))) (q (q (ReplayFast.packedGroup 6 0xbe408d84e903f116fe2df8416943b036c35445d18432046c02e84270ba205bc6fa46f78cca287413144b38e0a0c0437b42b18b82228209ecea711e249bc48d410d87063e141c283830caa194c3288a3d25a20434233845b06d6156c934410d870628f432a8653010a0ac4086845d027a12cc091410d870a0e0c1b5810d146128f632a86531a4a059c0424a31808a062432a9268821b19543298651010a04ec08682430ab64b42515c5ef158a3bea3aec7dd0eb9219e53b8866943f13cc5a289b30bb21b1250ec2eb18cd285647689e111d5000e0018eaa8c2b000c30a40c9800603224edc003150127060018b00882f000c20b49ab80062eb24d4c0031c5d0b0e00182c2931f000c6d1498980063e623c7c0030f1d23060018fda917b000c7cd48b980063c1a45ac00316b522c60018ebe915b000c4c7473780061cda454c0031b151c4e00187128e63000c398404d80060132396c0030e591cbe001872e8063000c018472b80061caa452c003135122860018baa8d0b000c342489da6161aa244ccb8512c625349718546912b329c338489185aa3fdc810488d884228fa442c01705be1a5c37f89da8dd31ba4159486d8a76349242dcd2b12491f5e9b087d6907b05f405f80fe8bc31c1469485e09027475407f471182de302a322c0950a720632005c2df16ba0834322865500150c363828017052e0b241088a6b05f60c34388817d02421f5e04a823e8fab0b2410882fb19bd1ebe5a586ac861b0b24186475f816a09323aecdd30fad1d6e345939e8cff1084263847d18a119161a181db04191786594800482f705ec04d810d0295146e99586cb04122d121e8c28910b508c66d38a6483a70a2c615830106263b6c32a81b6839b146c4e041cb8d3e0b24108900d23e60c4a077c187052a082c2d081d5039a066480d930f255a009c077873c83330a542d081870416075416e88610a72446c04a802681af14e4652406b8a722a22034d33320f101264aa80c312ad011e9a583f10c8900b62b18345110500ae00a8936804b0c4c7e3401d9356000e0238049005600b400e88b9004a2244151800311824e84747870306a6228453988a506ba131c210847b147a3f12001c06b117a0094448801d11720a8c0018db91169000e00e88b9008e0124015802d00063bd4012889100d227842f788ad1c9e22845c98e0d1e4501ae0128891003a22e40248047005a00ac0619301053a0d8c92488b506a62294454888d14ce2282001c06b01ae22f434580251122007445c859d054608c453a8899114a000c5c984930fba1f6c446873314ee43a42da8db9116a00ec4568411262a2252001c0d7117a007445c8025112216741518a75114a01ac3458049008e00b401588c500060d4c01d88b481af007445c80d7004a22442ce8f4e81af0094448801d054622e2035c8c1003a22e40128f49112100760168047009200ac00e8353039619bc4118a77113a01ac350869b1152436c45e406b839619bc410899f0eba22640098ca1004a224403588b50416227406b88bd0e160b3c3b8833e81af072c0168047009200ac00e80b706a501ae0e5802d008e0124015801d06a619bc414897f00d201ac64d401d803a22d40238049005600b406b87af1de9035e450848703960094448853701ae19bc4148b190b2e311c7e240d78b6a007445a81cb00d201ac2f0866e80cf17a47f94065997a1b4200ec01d0e0a1c2c46088bd01ae22944508025112216843ae88990396004c0248047005a019c015806b090e19c433f8829104220ac2808505138e267c67a88a90a6a131444e9289023606641248b531de900760128891041616840e58065117a00740e985b50bb61a3406b88a51142121c338867f0bba208c41082bf14ee28b471186a911524e8426283d10a0219142f389e505d62274984928887a30094448820b0b42106c707889d022a4a2206bc1cb08fa136c06b887e83a70094448820b003a1684995401d804a22442d0801d0eba22640e580130b9e0f4444288a1090e19c433f8431034620842808587133e38c2032c025112216842e68f2b00ca0f3c5aa86510d850196012889104164caa01bc2e508ba0dac1b480011cd50076450848703960194035867110522c647ad88a1090e19fc28081cb0ce220a458c882b0e9600dc456806b00ce33d429a84c50cd600944488049008e00b401581d31dea3f141ab875b114a131c26d88a9274222f400e842d0ebe29a423b88b51cce1734780475b839601940338d27084a124422e909f111900de45081cb00ca019c0358037073222941bb8d27084a12443ad84768f5f072c034806b130620a44bf8c988eeb1d542b14763816244723afc1cb00d201ac33a88290bde34c23aeccf7004a224414481cb00ca019c338889d10562a543a4874b0eb702c4550461f802617bc518898286c30ff43f04241a06e1b720e5c361116a187c45e81cb0dfe230467b82408dbb20a43364683830e0b6a30fc361116a01a40358cf71a7d072e1b088b504d6072c30f889519ee0b7c341823c8397072c16f88950c3f09f4138888d1132187c67b867f80ce01ac64b8532839719540128891039608141b088b500d201ac36286c70b6a2d14452847d0c21072e1b088b504d60094448867f113209c413b8895111a33dc16f833b06861a0c122823d01de19540e58a2b2559) (ReplayFast.packedGroup 6 0x1a7c5ce40478416166c0238588860b0c141a846f1882a2fac992839a897f0a5c25f46b592ee250446e8eed11e91a1e52691d080b30b7c02c86c88b5f13d453e406b8cae01aa26cd1410cdd0dee5ae837a88cb137c27088a483971b146ef9020820300e4039c7030395006e039815312aa006c4a88ac9126901ce080801b12a2030c4ac803b0e022e143f289f900721194324857d00e6254c2f38d6d12250406080803a88932ed44a943efa62a234201dc82d0075012626f84e1003900ee2248955095a250c01d83ef11fd00ee25689430892040c4aa870d1d62234401d88e900362544335804912b2184c5c286671955112626c8959095a250c2248934894717cc45643eb8912007c20a87a70fb620241cc8beb06ee0fac25188bc8893006c4a885c30c2e1ad42248808895b12b426cc9250cd616ba256c9590036254449a80db214500ee49a866b0d0e012406184ad128600ec262801b12a2136437d871f02a62af226cc6f10b3a006c61c802709b24ebc0c844d9820612b44a1803b09b213743bd85090fd3142c00e477b8206244c3338687095a250c3358049003625441ae8fae8de3254c49a86870cd6006c4a884ad12864d040244687895a43ec01d44ad895a234461c85a512aa0a9c4a9801b12a21bc408189e10d0d1bc625688d1187216944aa801b12a224d45e7803b098a1bec4ac85c30de22fac40587e920b11bc625688d1187216940a944ad895a494c378471f803625442da85c317ea2562378c6f1019600ec26285aa8de312b42ce8dc48b5741645c98dd0895b0a7424789590b56254c256871e8b570a8c664403b8076250c2d582a314e516ae386803b128616ac343c29d12b116ae01d89430b560eb44a945ab92aa12b600d895113c21c0c081403b895a234401d893508f616ac4ac801b12a2124c34386f0807700ec38fc70d12a900ee2d5895900362544416803a8b571c24256901911a112b625688ff0b562fb44ac45ab926a16ac6dc89548b57006c4a885ab16d51bc65b589548b57120c49a44ad803625440468935109e1f244df8db920ca255200dc01b0e1212b487d870d12aa25643818ea3126a10540a989d088230a6438687090b46061c61c802725ce075498982051a3e36bc20844ad80361c34384870312b212b42ca8953126a040c42b86b4895b123c00d87090e1a1c0c49a838711a212244aa841512b23a8c46288e902a61ad42dc880b18fa3d82232c6cd00721fd499085ab0de1040636687f480e70c2c5f7840100e644aa00dca1712a624d438f801b12263034641846512aa256484e848f1285006e49a8e1b142e254c38f81010cd223fc2568aa50036262c4aa8df912b11ad64aa81531035040638f86cd0fea1ad44a9821d12b2091c0808eb10862123c6e28b3f23e9040649a871f1286427408089548d6b1c7c33586b48e3f1c7c4aa859f0cd637143bd471f8cd61dec38f829914e51c7e335877b1d62185c70d866b1746256438f8ac112251c7e3358e1b02062eac47f88e911a209e450b89350ef637145658fcb082a12241ab871e942f19ac50b477b8ef6285c4a9477b928624d44ab8f150ef600e44ab8aa512aa16bc84e89588ef7255c01c89571c3616bc4ac877b1faa2b060698c82942f255c2ca8dc51c3616545378a170a6e2b025d5c6650cce254c489828d21712e8e2d789248d6b1ad44ab446586022c9c6418cff062611940f693c6959316dc72445af92ae01249b18dfd020616d495282eb05ea244c3338d97108e25fc77b8934866b1a5c37f83351fa22b2485392510de90cd637f86970d8e1b1419a82fb12590cd637f8a93002e255c34a83d70d2e25bc19a8961150a176427a814312960cfc2108ba3051216ba5d1c969183a246a19ac96f12d217a42da853f1bbe177c5e383351bf6246a370c697002e07e415a85190dc10b9e0a382e7047d146e2e6870b117e164c4d9851a97370a8c7474b93a4823f2a5bccf9f16bb1e8439b4a8d803e12241cc87a9101647fc0a9861a8f3b00c43ce49fd8ca638544fe8a8d08e605bc6624b5b98da117a42bc80b100e3184516885696af02ac95b907896ab48347e54b5387a621667d8836e853f0a7c04b853910b10a7e24a829f03cd2d4628f92089697123c21291f5009e2cfe9308fcb241a279a094cb3f06d204a259fcba302512ce66408632966710947c34b2d884a329218cc20f0631079e21581e6961b10ac9034b0180be4b32012c4910049082653e86cb168a082462c4ad98a0214145998c1712ad28c63d988ac88a70e0c447429b81460a6c0c3845290c30dac51842578156095c0424517807e145c0eb8860958b14dc7714ab58b420a0c55a4aa1a322471a540c0a50eaa2cb40224a698d36481a533cb171e32336c0024a559e6a15b2509ca130d8a13cc4d9487b82da279a3ffcc9f090e340a294c8ff07c7225c49243b7876e0f7e34885ef0cca0f7c368884510863184393856b07c639f21dbc6910bde19942948c19076e1ffc3938aa7101219b4292861a876f21ec0ad88ad0d2239f466a8e3d0d5204d41db88a48a5321144218847154e29dc4bf866d0d5214a430d487b8d2217bc332887a94a304745bc4a3f82a6343a51ec5e70e364b2a518c5cf0acd277639b824d0e8202d2201c40312b90fde21389dd07ee44622e8c2f90ba2046c21386a1146248ec7b74a318d42)) (q (ReplayFast.packedGroup 6 0x2572256c103107633d425681e300a6124c1658b2b22da207463944ad907633d441b87c7020610dc0dd807105a3006c42e8b0f0a0a3ff489b4101886e0404221404b86ae012a080c2d1108a1f1c2568589020112b6907810185a22114352843711020402168c1030a0a108424c84ad0d4a10dc2be86030cd62a9416882a513d62f4a335c103241e31ba301c4ad0afa108421b84db0b2a162430185b503560d5c21f90312711180e3528437110216c67118101106d162625685370b2a040c282842109b610dc333890f08f610fc1ab855f0b6a388c41d8cf518e624649638a4f27362b122bec1030a0a108435284371102136c3e187c70f2a20dc24f84a117c61ab408382bf0b621b643fb8038895b040c187801b08421a9421b888109b6287441b87c70906199c3df4483921e36f448a402b89b6211442188490f8e29dc67a8cc318e600aa22fc15319822872221ca2f095910ce516879520650eb653b8a1c86df0a9c01c430f886e28ba168c70d1e210a9e2be8703051a162418b8a9508022f6a139c595051a3bbc5388a2f01a5097e268843709321a94282825f127231cc43387da84bf14143478c3283231084500410188421efa008c273129a0404187803b08420dbc12f893f12c624bc10a801103220a9c46d89d709060a1c56e8bbb05a20632153c01103220dbc9b6892e832309cc4a68101061e00ec210836f04be0a9c0f189d680230dbc497821504be0a4400883ad1876449c7418190875b0dbc148892f042a0404139888112f225ac9238431075a124c0608ef10a021bda1d6c93f04be25ac0808979248e4584008890904e62534187803b08424b8c46d8483011a31c4221401184be09cc4a6810125c6258c4bc82a722c225ac92380111ff10a9e080830f007624fc139825f12c64b1c1534393a0ea2fca1c8c94d21f636f2153c2a712e10dbe0808979123a199c12f827311020dbc4b18bff11310a9e153894c86df09cc9a1894c861f09cc51742a7a1f60e44301427384be0a9c1b78273061e093e2d58b53049d0dbe247925704e50d2e55b88a91b350c3e2578273861e0eb41878273051a29d41a58383234615fc05582608697040412f82a7061e09cc1a5828d14ea123c46d893f0912332c2128d2708e605b495b853b06de147c95d843286df14ec479801f1d0e0d5c508874486970a34212848f116e083c1be89fd018e423c1b78d2706960bf462f82588697123c063836f1a4e083c700828d14ea10949368005256e3a1c1b291c7224201140eb834a86df468c6c990e284e7097c153893f199625c4479848f11b609cc14c845f084a349c239816d0e9909ce47982a711b62474139825f127e10942478963121224bc1c985d10cd60dbc23984e91e263742335c8db091210941bb86ef186e1e9a1c9c90904be23cc15388db04e624fc2448ccb12e210942478393016211cc22fc37715190e4e4b888f3084a123c15388db020224fc00f8ccb1e7a4d940438dd108b613141ab8a411df50c3e080830f12e225ac5ad8978861f097c1c942a784be0c3c61c82a70b4a19ac48e80af12d604045138fad08bd19ae18782a7020230e42d28a2712e225ac8b0849512f219ac32d821523de3bc44c2850106ee318c368430f861e24bc10a830f0cd70a4c24a84251de22614060854d9db610461fe826502de0d22187c8f3092a097c4b1810112f22474187896b1d621c344b88de70fe6271c423845f084e25f43398908861f10ac48e8995121223cc136825f12c6125461b810112f22474333892f070e16643358843066e3a8c9b28a3f0da1097e187859f04be24fc20888f3061e167c46d870d141237144848a8b129910466dc830f861e28bc49f8971061e1a042ca854d1872236c080894d095a180c3ee8a8308221f1c7fe89088d030404440894d12f245844b58071277d15362ca903112e224fc479830f129a11ec66588db003e15344bf8b190dde0e6c1bb83571d9206ac2f391088a9b1f7c080893f12e20c3c2a68603929a43ec9b28c728a9b298c187c30f0a9a24bc08086a126ca39ca2a6c30f0caa1944344893f199604044b8848f084a25e42ca8f7f247a1d0c1c3828d06ee236c48e80390912199c51a815326ca2c543b7430f891e2314212830f14ea37141c38299065a0c8c2a6865d00721dec10c836923e9153632c85391f6624bc73382b6861f123c18785391f664b742a6430f925e109432e85950202123c51b821906d247d41528e7300ea4d920ecd15f20f10406080870103b2180c302800506261a0437a830f0071076634081d88e9b4a0c4c941d982021c0465c4101927e005c00d8fdf11b60404244896303b215a438191ff0af643ec4a6842116d115ee5398dc5054616a20ecc96b03b21c0c5fd86091b8a0c4c2bd91188e8b23cc994890883b325c449f8fdf0202258c46d8489002e43ec4a687a3246e1f22080c1d9020224220ecc703127e236c2448b9b11e6007c4b88ccb043a262c4b581d91b8a29cc565828d06ae24746ee8af31acd076641688f304f21c0c00b801b21f625342108ffd011a1d143e68ce506020a343a6817301b20d0419e80b103b244e4133498b973623cc13c80170036262c2ca8537091e109491e87430706265a4c5c1d1129910be29c842f2259215e2e792ec90370114890814716251dee29b859525391c7e45482b08b13) (q (ReplayFast.packedGroup 6 0x12a600d895704fa2344138891304d61d2449244938036255c0f384790cd904c609882c28913006c4ab8483890e24d223fc9a90c45113629b8efe87d70a54249432b88564c1a177c82b19ea0dbc79389c083bb0bbc4e087911e961d647024159954e0dbc3ae411f8b6a176c5f18e23121a02840bf84c520d2244a05dc20b0676297484181611e3102260ac871e80e3132c63c403b80e2247401d811f123e005c4898915017639bc0ee891880e3030c08f891f0df600ec05d808900e23aca08fc089023e247406189190d9a0cac4899383108a160401d8ce712290cae2f2811f807602ec04489170d4a077471c403b8656247408f859f1232022405d803b07d616ac2628917123e1c542de411f811202ec01d832b07d616ac262848f121e483c48f891d0eb6245c464867d14ea11347e58b5513ce1c3419180391232060408f444d94ea109424791f508b608dc3ba43eb921e0cac05d83eb0b3e4c9a1f5c91d002e244c265875b123210540a99166865702ec044803b06561a5c2d582e516950cae04480bb0076243c41685ab0186246448f8089241e02ec48b803b11921314275811fa4e628aa05dc0890176162448740bb922200ac2d4891c8113022403888e100762324487801f091202ec38487030e1a247448f891900561054488848f084a0fac08f839b07320d5c1bb845b19da3ef4239411f96321f7c01c843d0ba2006a05dc0bb0186166448e8dc5090502ee03880bb122a165429b84a91b8a29bc4dd40bb9232243c03888e10076232405d83eb1562244205dc089121e01c4470803b119223dc5a6891112321054244811f065600e467a85d10176244c21e891e8113022448c803b11921134488802b123a1c241b1891315b611fc2108fff121e247c20a92730a5a15643ee89150f8e16545378a4e889b022448784af023e01c4470803b1232113448a88c9003e122420a832b141637741cc835706ee123c21287eb08e51136044890f095e047c48c807111c200ec464801f0b2a14dc2448415091e10946e284a9247a1d0c3818377123e0e6458c87df007210f410c8a350035047e48c807111c2243c01d88c9003e2474384815309122b2448a85950a6e283c7718357089a0dac37889b3023d12be044891907d70a6403888e1007623242478f7f1492245448e85c3217a0faa044c0c3123a00ac257891080e301c42ce924b122200ac31d891c80e30a8c038848f011229d2038c91100762324015847f00e22b6c48e80c3122610849808915121e308c5b4448380562442044c5a50b460a8c6d08a49177900ee30c803b0b2a245448786030e1a24640a98ac88077180c30c867909060224386849514922ef44878919123e247403a8d0d007518661c384828c073ac4241c2a5090626b22d4d3631219120e488802b123a1bec48f85a901862464487841508f64dec4898adb24e614b457684828bcb0d8c48e45a9854a2444015891d121e3c5437d85890b2a3df22c4c91f122200ac48e80c31232245c038920f12262b6c93986931dad0ef634587dd106e374c29686a90d5a0ef4161457d92ea24746a788da8a970dfc8b9451384222242256c82314ee37a2249c1871fe22134846856307aa19549b0929906d241d401390432626075402c820b26b9110e5c5911a809b07d4026876c87cf25ac7118837154e3d421e0c2a11c810dbe4158cf5104228b46f5425fa5960f041b7825f0e1627d460243c18bea4b2c63b80c31e9a1c2c36683e725d20f044d980450d9616d42e691b92362412448143c1a5961c2c1e043e7a596082c150836f101d0f062e986cb06df0b3c602430f867218dc19e425f8d9a4b2c53e84f1018616bc2fa89530a0a2b5c35b8691244e30143e982eb1d5e361a069c4df0f9d00ae18780d306de246412f89670cd200ac00b801b0842054c5d7436f861e054c12f80d30056005c00d85b91b7620e44bf917d06de26d449c436f9b7620dc6308d66863f1c94395430f878200aa165c70104e71a7c44d8d290626144a12fc02b0e0600ac05d803884b7283418941e3988e10fa0ddc5b91369034e1b7802b89b6040c080802b01a61994325925704b63f5423c859912ba36ac49c40d38056040412381030d4a10dc44084db04b63f542cc807100361084282806310622872031ca2d0f2a1b54368849f094205541f389c080570404081843709b606ec10e802b00c6458c01c406380e20a1c10786a501a62b8c2d4854b08622e9c32e402b820206ec143820f02061a9421b888109b64ebc0f1938904be0c3c00d80d304e62aec01580630a5a4ed4175831d0daa1b644bd807f0c32021c5fc425f886e040c28284428377040426d8437037620dc41d87c719ea097c0f18a2f05950b4647d808d11990b2e168810284bf06ec4188a2d106e1f1c08081030d4a10dc4408071003621742108505059618ac3328cd8837704040dd825f0597219401c41bb8376040435284371102136c1398a1c84bf10dc038801b02064e2412f831f127506ee08081030d4a10dc44084db095a0b2c9c481bb00e2006c282831f127224ec47d88cd0cca17bc5828ffc863f040c21b80710036141421086a51102136c18f896717ee21743e18a3b0f8e28b43ed8989181e378c454431f98e61f743e3831f0c550b2e08086a5086e220408184db03c6014c24982cb14322cac49b85e5063e) (ReplayFast.packedGroup 6 0x255c24486711042267c41185090a161cdc3a08ab30a16006c4ab801307de032c3af43ef9286068c1f788fe8a4f250c00d86b712ad144e410899f1046004c88e871701622bea11bc6970dfe3f446d240838036255c0d188ff124a144c4a1847d046e0bac17d82f512b6244c13880830ce108de00d89570a26250c00982371a02255211bc23712b2144c49282358e160b3c34d90210fa608d2289c23712b2249434d8a5312aa006c4ab801320aa1bda254c69b14a60b3c37f82fb046a13cc27a86e088d71a5c37f8a1f08931a5c37f8d40846f249411b895b0892142c2418821145a1a947518c0f034623fc4118a771cbe22b406988a4889b137c3ab8534889308dc2418821145a27ac4ad4237846e2554209c69f07750fee2098f82846f006c4ab804b20a2260a0c6c2c90422090c11f8295031907ae26f85c10955068e22487f5089208dc4ac84a9048e07ac0d186cd0c320fec35185931a361132224c23712b207ac0d184a9048e0eec4ad861907f614dc2c984890036255c59785e70c021634849885a87f708dc4ac84831052271c22443bb8e0a0eec18986051f4d0eee3828fd90bc108de0f589250e161a6c11a8a530a2507ae00d895712aa087400981eb0776122411b895503d60eec16f84890036255c4ad90cf06261bfc3628d3b0b6a19b42f3882912fe0f8e5f589348777006c4ab81a30952091c10e89591392012c2dc83bb0956256c26290fb06263ab421284770fc629ac49241eb8036255c4aa821d03d625644e4804b0b72120c255882309c2137c53b82c31ca107ae00d895712aa0874009848903d608de2358821145a365c175852883d7016c4ad90cf06060fea0d1c21d046e256c1f1895903460eec4aa41a387c6256411b895b03d6120c41489c703460ddc2b989530c022f1433243e383d60f8c17b892488d7006c3368956846f07ac02d86cd060608dc86783fb8dfe1d340f486f2846f08dc0f581a3126a35344ac801b12ae012c2438671105633d4414897f08c611ac28089550dce31e42dc8beb02e643ec2f68aeb117a234211bc1eb06061b341bb8889165225644aa84831052271c38089ec83d70ddc49a823712a607ac1fd895483d7006c4ab84a906ee24d4243823712a6149c47480ef03d5149e13a889483d708dc4a9893506ee006c4ab8cf31052271c2b9895b0f2622240f543fb8036255c24380131946271c36e4237870a22ac1c189350952006c4ab8d250ade23a40148275046e0a5c04a8f46846f006c4ab83770706121c33a88290ec22c6411b89591392208c53b8d2508624d84468801f072e0e641ab841512aa149c042816902ce045c81691830d4611741fd84c51439149e468801b12ae2564243867510561d2c5538d25086208740438f850d0240b487d85270a3a0ef44ad42378036255c692843126c2121c16f857f052e234400f8397073210544aa870b046e408c7b98f8512a216161ae8942846f4d8411b8d21010a07cc0b3815d067d15fe16f8d2508624d8400d8957164a3e1404a902d11a234840b781631f4115be9b08295146625443ac81eb8036255c24389590096180c33841a38036255c0d183830b0a15fc9b0893503d615bc4748295211a254467988230eb242f44ac4759a6c2006c4ab8b251f0a28e44a1456f8952091c0d2819a83d724d40ca81eb11d2249400d895706e60b24159807716260a5c77688d083470ddc10e801b12ae004c4a9856f138e20a40d181eb090614a44ac474d85be2f0437f92f2834712a412381a28e93083c140821714c20ce4063908e8e8b03d418947158502083c13047018036255c00986091946254a37bc01b12ae33cc49a44838096006c4ab84830ce1102e12d8925042a3ccc34f840b0c0e1bc603080048ddf43dc23646b7947224d2340c48d166d19f64ab804b016d19e600d895700263a2c68542f38f220bca339c28b042a2aaa335d0f31ec601e415b466983de05bc20080048ccb18644ac4637859e2492054c2f7015118ae2e3801c8c33006c4ab804b0cde180e4118aaf0c0512a625489128c072e144a845e584160a5419d45bd80aa0aca1ddc01b12ae012c721882314ee185c67485b91ca232ec7f9813507760b0a254c165124910e6245867110561d2c547843889270a0410787e10672423c0af8780865710ac543832a8097124c4a884a90096006c4ab88e904fe09d448985bd1286036c4d845bd91a2028c80844938036255c02588e904fe2344254826b0b7a0afc89082c90bca250c24980a306d6208c53b842b17be1eba2f2c47d09b6180a2dec4a90036255c02588e904ea244c107827f11a209ac11f860d17162a843eb8367095f288c0608777042e468c2188e8708ed012e00d84a904d6255c35284af128643ec23e85bd12a2061c2f2891304ee234468d84430c32208c51d8a770f5e21f415f85b52036012c2b24619803631d44ab4603a6621eba2f2c4a90b7a25440c3801b12ae12bc4a1847d0d4a43ec8af930f010e0afc3368a7b104619344db45bd8036255c257894308fa19b49dd88228ab304b429a44af803612a44ab84af122609dc46890d3124912be49a801b12ae16f44aa8cf310462abc25788d10ab22492257c4a9053612ba2dec4a90036255c49a8ab512a216a685f8cf28b1327648e045598952006c4ab848b1a36385c4a844a9895223fa257ce1112a1)))))) (q (q (q (q (ReplayFast.packedGroup 6 0x498434d9392809f123c02793928353063c8ea842525ba123c22c845b0432018c02d8d6b00ea06041918dc4831f123c212806323e101fe247842500c601dc7338ec480c7018c03f85b5031e14dc143859503560da414982b304321094888828d00aa06a2149d23d1bae4b420d4c48f00ee4e4a0c7c07f01b600442da8dfc80c701fc2da8287031e036c008869b220613cc36181a90cee109482c806306ca1b7c2bb92c2835301fc0c780db00221a6c2da8287220613cc361805b00761bec0818667105a030c0a98363003606a428286d1108a1ccc96d82bf084a123c603418f80fe16d40d482930a6e1654784856080ff20b402d803b00fe0a3400d818f02a60a6434d869f0022040c3338306853301fc14381a9052610ac3bd428d83520a4c14386a1084e1dea0c7c07f0a8a0a1a03fc07f0b320ae41434165884e125495c838680ff01fc00d81a905260a1c21286a1031e0d8c12a85d1091e016c19b828d1ec63c4c1fb84730c5a0e0c8768a5108a901fe0b2829900fe004214cc287084a123c02d92a52492375c17b917f135d06a63a9801100b60a1c108882d0076380403982c90532040c0d4881f0cce054c51a801b054e0c1e28291591d950a9e2da80db0b2a3de2149c59d24960a1a146c48f084a018c42c845a850f0a1c01580110d36030c00c805b051a4a9438482cf0152072c29b859516010a4610c81fc851b0a1c015863b00210a1e0b282870186004400c90fb02062edc02d8599258e23f40688875007620b414689450a6e26ea146c667199e2e142c08614850f05940a7c10312662c1c0a741658d3e0bec3818dee829f25240a98019003620b402d803b0cce2edc68686d10022211c6fe897f25c104a61eb8aa280c7123c5a3405b80b608543508063084e1974094814f05260a1c0b28ff5085105960a7828700b604a414982150d42018c213865d060e0fdc7b184288253053c02d82150d42018c213865d0a6e04a20a7c14f042a016c3508063084e197453a8b4920b205941a7857716ad0596031805b0ba233ac88c83071f19053e02d8063052229d42d185a50b3a10d209dc14f0276338202dc2a700b63374008405b851a018c244845f062e286c0b2819d00be016c432848f16a247d2244c063048e184c22f86a50036040c349881d09962874663938088bf117c031828d1efd117e00d80db051a06a403fc1030d26132c2828e2308be20dc41c807f0b0225fc6738a9680c70a9c66e8011020600ac244801900360a34432816521f62edc031864b107e25240d4888a80c700ac467893300c625242dc8a0480c70a340318fd50352488a031c68f048e018c4188fd51439122666e8011005603421f7c449046a141400d869b0a020b3c21686c91b9212f21f1c039125908d60818976806f117401b836b0aba37ca0eccdd31eda22820d1d0e7201d0006142820f0002183497b412f8eaa155473a40838a6e2e2c8bb828503b1012e29c84c88037006c4ab808312a608d44ac804b025e1224338882912fe24940d1895b0fea3fac17d86f912aa179c2dc83e28347006c11a895912ae012c0418953091219c44118a77034623fc3468e5f01a61b341f78955114a20845168aaf0026120c0a68b6712262e144a885478a6e164c53344838666102e28488ac87df08d475189590036255c02584890ce2208c53b8f9d07de256c285823512b2068c47f801b12ae012c2448671104629dc7518821145a2a6c72f801c87df08d44ac801b12ae012c24486711d46256c4158cf5104228b400983ef208a1b9c49a43ef803608d44ac89571d46012c2448671034623fc4118a771cbe20ac67a83ef1d3a229426f852c87df08d44ac801b12ae012c2448671104228b44ad8ea3153622b2097c12f07de256a097c2351d1604bc0a68501003625640d188ff12ae004c24183339046208453b8a2d0d0a1b42097c33307de147c200808312a60e141ed823512b6140400d89590096255c597893512aa2afc63c8679025e054426f801c87df020c4a98501003608d44ac804b12ae004c205831312261824199853f229623a449a84870cea20a4410882b1632267c67a8925081e19244aa8c79082a1b9c26d84e10cbe1cac001879b22890cce4a8801b046a19f44ac4235846a0ccc1f789250d360b3c81543ef8106254c11a857f12b60fbc00d89570026147c1c28401165e255449a8c7f19e50cce0418953046a15fc00d8957034623fc4a885e112aa1c2c199851f0c0623a413d866f124a208c34d8aaf14a6151c2c289348c07082c2cd8e0e86671c2c11a8333041618dc6d64333846a006c4ab81a311fe23a48d889250b6a1a6c1678fe9066517860418953046a15fc4ad83ef0036255c0098c19108a2a9c37b457f9fa20c4a294ce9d000614ca11ac08312a608dc4ad848907de006c4ab80130a5219c44108a2d124a1a6c60c8d8712aa0bac52982348adf0bd410a8e0287df14041f785298106254c0d188ff0036255c138827b04fa244c47488d1032e030442a8431234611da1f7c9250a52254404189530a0208dc1f789350036255c2448671105225fc4ad869b14a633a491889548a53020c4a98501046e0fbc49a801b12ae068c47f84890ce220a44bf88231566256c352851b12aa33a4293cf71082d0fbe04189530a0208dc4ad852712a20fbc48989250d3608542f843ef8036) (ReplayFast.packedGroup 6 0xde2158036876f16e41db45e38a76180a2d2d14b0bc5014e37f8052810714e404144fd8dfe169216cc69b05b1126624c84fc8a3f126435144f98932147a27bc49909f1048624c81208983126427b43af89320eba091c4990245006e260801a897312e400d44bd897a006a33ecd1d0035047608e801a8227044c00d44a7894e006a1d5c3ab003513a6274801a89db13b400d44f189e2006a258c4b10035043e087801a822b045400d411b8236006a275c4eb00350ea61d4801a89df13bc00d45158a2a006a288c51100350e9e1d3801a885b10b400d4427884e006a2f4c699003506ee350801a809316e430b86a50bd203cc20a861b0376013c07b85690532201c51686d10a16303c0248f608cf31a940798e5e8cef14ec1c18efe80b7108402d44af850a12ba339c5e9167119a629f88988ccf2b7c12546658d4a40f205dc29501751856345861480fb1a7c03e4661886e292a05cc28b0171195e02f8778860f1a3c183439189320e420f5c68d03d518f635d8c9c8c772e1c12540bd851602f231bc4911b9918b699c824a8c3330041254613853e4c5a057c431015d04ee240813a8c1b16846ed403785ca00da302c0431371180e32b8a888bc71c6c87245e1959e063a2e8d21d04950bf617e8cfc81074d8404145ad8fc219ca0dec537037916ae29d91a883a71c140e945a785021e021bec53706f9169616f89de8b4700cc54943a183da0e822cfc6ff1009167614a8e9e8b33131c6de448f8b2e418a147c28f091d1656891824a8b0b17f45e2457f8a6e2eca2bed1af07c515ee8db81aa8aef3ce411c4555a59205922a2ce930395143e6ff83e289eb214c1f144c9a34e08d2261d2df07c512ee6bb8164892f0d148b54495a76e0a1a214cf190851123e060843104cd12260098cf318f22afc410882b09c2137c5168cf5208a22d222fc4bb0035099e0cb912704ce19640558383235219a423b44478986006a21ac6fd0d2e2e74330442f920a37041db44298b362b3432c8b7c87ef03044e943dd81e625c412593a912d5080e101864087af03cc48e918b0d5102be8ea80ae802300447a643bf802215f209ec01102790e1e008868686c7004456c433580220cd21a7c0111f110cde00886b481ef004407b432d802240b2185c0111a250b2e00887388573004460942ad802244d2154c01122b90a9e00885e2854b004492842a3802240ba14fc01123f90a7600891d08533004491342938022111a146c0111cc10a1e00888f084db004415442698022246a128c01112dd093e008870e849700444ba4239802224f20e7c011092d072e008894a8357004448341a9802223620cec0110b59063e0088968830300442d34165802225820a9c1cf0542009a0a7c4cb1211052624880a1140d024e008809b0126125a09dc35d1a69040e00880171259018600880f312ea3ed44b0401799c2005c9458413002e0854185869f057a09a4030810300be3f840ce4061842a1a7c28c80611389040e10a830b04c61a7c196909a802f0c2c10a869f002d0406046867e802f0af400b813a81e7272400b91ec81870d5c87a40af8126021203fc605000901ce4bc807312e61a6c529407391ba25e434d8425046a004c43290d31216469c039896500fe3c744a0836919e6086441481fd138e3f4a03fc087077d01ce6b4823480c70b7c1728b3480b714142638c730fba1f1c6de8a4b1201014e34b8a1280a3316436540398afe08da008c0110071001e003893a809f005c00d403b88da21ec239402b8a122f5200cc0f3211d004600880190e1a0142008c04f0032030c008802b00c6016c165803b1c6a251c1ee894480a30064027806300b63c54127401982a6013c4168051091e0064029801123fe43ec015887080a7006434d82cf0e12072a028c04f00c601441b1869b059e1c242bd81ca80a301fc027806300b600ec008802b00a225246e1894711ce2514039878f11f90146031804f0202016c907810323fe0954008815300fe20b401d80af00360524029838721a6059450a8051055a13141368f1d16122f8c04382ed10721e244bf82c1212d05262e881490d42018c02d85ab26e6060428880a882931094031805b042208644f38473068a47d2080c04f00c61c0c2bd40af82a6004406d8063105a016c081920f060d01fe6dc807f053a004402780db091e016c01d8153015e006c1518da10dc6040a03fc0d10056004436b8250809f013c00c806300b601fc02780190036018c416805b02a60404210802b00224d8c9528103241e0bac2828d650db5040602780190036018c416805b0076251c4a48d670fe629dc080801126c6053a080c50f129101fe06182cb0022040c0808bb7111501d68ea8fb2809f1094247804f06d20444676807f029201d45428dfc8293116c0218129053d01d603184fd054a01d203fc48f009e10941b4845b19da14e402d90f3146e10bc350807f1e523a1c28f407f809e0da429c8425091e33b422d90f3146e1a843a981111bae05244f7816900fd052651b86a119da1d4c22d805b0fc601fe27e81290aca08e4159404f80fe08642478425031e02c48ea92dd08b2013c27684f50292006c008937105660bac70088c5035237141918a748353018c02d920f020620b401d859f02a61b4c4228c6b060e370431e824a809f10940c792dd0352123c22d8219009e)) (q (ReplayFast.packedGroup 6 0x14dc21690e103fa0a74134813d043219dc1c18239082a05542ad927f15a61d1423b844708da02c43f180ed01d20abc19c81f30cc6188a0aac219069e415c1d584b10152217a064c4c503961a442108505047211ec63987dd0fb61f643e387c1145a4cf47df849f0db2055406441518552059436683e3015a0a1c05a853705b2072c2c98151053a0854218865d036606ea0a8c0b5055205942c9853705b202b41f181cb02a2107c21081bb038606d2247c0a9091d125e22384bd0792435a247c21903761b5a1b6c5010a2a1d142968f19080a080a0e1c67710ee1454533415182ca164c29b81510a02141443b81bb085a06d610c865c82a31a4475784a50fb21f0c0b285930a6e072c34886d10daa179c2fc8ac7047206d423d933d03862e6429781510ead070e30b84db0b9506d60b285b507660db20d9c6530caa097476e873903a206a2056c0b50d9a0aa40b280ad07a20a72056c2a902ca02d42cb85370b6a02b434c855f06ae1e4c125825105b2072c07d8d97108a1f1c1f1869b234213141e9843103fa011410c87d309e20d143d88421137905160cb904e81f705943c985370b2e157c17583e30d3646843e992a2815b0aa40b286cd016a0e4c2da82d9028a0bac10582010b2e14dc0e58b17000a0f8c2478561036621e412584db0b2e10c41008537162e00143668393041615fc0d981b503860e0c3a181cf195205f405f82cd015a03ea0e1c4b7022e06ec1598ee10a0a0afc0e18640891f1b341c985970a6e1a442c5858d0bce08e43ac838308f6092c26d84b7037610842828c2e82a7082c0a98b5e8727165c29b829d091e065c24b8a66828b16d40b282010b2e14dc0e58393162e05140028269091e065c24bc0c710a1051626d820b02ca16d42bf81ab0b2e14dc58b8005092e179c0a244979b2a39fc42282bf0e660f8c17c8ca9262a06a21c9c20b02ca165c29b824b0e1635ca100c5970a6e18040ca82010b1e190424b855e816b16d4154816505b202d41c983e30b820b3c6d884f109de01143a0c1850c091706154816505b202d41c981cb031e10b41f18d1b035606ec008824b0b8209a410a82f50512098c5f28819018e4adc3a282bd000a0eac08a837f0972309c1aa45c18d2217044218c0f16ce22a41588d370582023c360c8370e66089a2e0c5c10d2229dc69b88a51f5a303c5b388ac8727063c1c981ca8c6706ec31786c509de440a05ac18f016a4c64123850b0a1227048fd40b587c6063c00886cd05320b640e5869104d21b7417582ed0d824c645da84210a121fcc3fc81bb0e6e2acc3c1874106e606ac09e824d262a02d216cc2d907c50b9e1738b5685b30b641258699055205942da86330a6e22fc2c991050b762c5c0548ee10f461ebe3d78bcd14cd1ebe77f8bcd0f4f3c64101917e8f4714dc2de860c8c67004431986cd05321e8c0c7472d8e5a108a3d1c691176a271c3de84370f76102e98c850b081518ce0c786cd0532319431945bb8a720da42af42d98552059434886cd0b6a0f8c16782d91b621c2c26282e5168a13ac1288a3f0a0a10ac2dd87a3053249d44228c6105951e8e28281ab0d361b3429b8793134208e414e8269027a1054368913d108a21243998c6b19ea197c77d8003025a0882230c29d0516324c8d184608f2714dc2cb93748f231094775478fa3420f8a097c5a1025d159e21389a0825f061c57f812f0acd1d76278875c8f1310b40fe47818b7622822e5c0311006172a3bdc5050779035e6bc80d716ad1de61408e9915420dac22e87758eaa2cb23b7c4271ec611741b4811c8ebf0e7425c46b385ea13a460d42e78ca2194c1b390750752044445f835508ce41e2028c65105b606240c3923905020b7c35982e505ce206c028907507a64b742af92a704ca164c89c475d89de0112384c4791de11b768fd818e872714142108afc855314fc154870907261b742638421046a14141f186910eba1f0c3ca8b811f7e0a7408388408ebb166411c46dd8a7e0aa436e85b50e161b0a3adc42d0d36280c108865d09e213bc29d8045023a43ba3acc70b059e1c3c89786cb0bfe0f623a9c47b04711d360e7846c8e8b1454288800481771c2c16f82db24721b0c05d86cb028e395c27b473984d609e476d81a88d8717a436286c309de26ca387c70b17911c3613c81a88e1314fc36e82a90e07072c380ca530dfb1a6c1f146fb8fc22dd237bc49108ee20347b146f189724b9400d46e19e16200495884bc8daf047415e43938a7e0aa436e86fd04e60f8a188c6d7029e0e4c18891ff112e24ac2db892687271b5c8ff8313164d060e141820f0d924c3c11f82e7030610c45a283928daf06dc36b46df83a612cc14087050e89181e3dc860704b60e1412c8be08dbb09442db81648db71bf453f46d781b61ade00b892e8d6b096c7f086f91b8e1bc2354c63b11b51a8e64a90aa8d3316e4128449b8f4200847af4435890e1054373849b0a6906de37e8697086a06dc189413b898e04ea347c5f71441053e0d5860b029e1c1434c414f904629dc02789050d1e053a350c69707751a6613988f8829f24240a792c08d1f20a44e381ab002600e4786468d8626031c95b846d06fe0012343c21d0af9104632a8653018226142088ef08d03004c8d5405b886e016a333c0f30ccd02ee2cd80ba81730bd405c467f88424baa301c0f31a2d) (ReplayFast.packedGroup 6 0x93c12580f300be16d413583d7108629dc35583e3057e127a1ebc15103ba093c1258251053a132403885b504d61cd419e8d9707c644141e58a3f18321b8c280842d099d054602f82af03ba132403881ab04de06a4542817f147e0b8c128829d04d60ce40f98151082a08e2185c6910da20fbc1f141518d2216d43108151199907760ee85cd07ad077602f82a5027a09ac0ee820b0b9e1c1417441dd849604f412881dd0b820c4a0eec5b504a2017c152824b009e388c41c897f03ba07cc11c84150c420c2c70c41dd84a204f402f8071035609bc0d482a5049607740f080050b8301fc1edc18f009208e20f0c17d195202fc0f08c0302e10776128813d00be01c40d5826f03520a9412583cb07aa08e4024818f00fe162c0028ca9229e1a7c25b407f8c12452a02fc5b500e201fc0ee814f04e20f5c038814f04e2092c13781a904a2013c1ed805f04720c4c22681cb084a12443c28fce889b10542658e23107633d441b87c708f61084639933d0a6a141c3ab43d7950a0b8c19a41dd87ae08e403f83d704a2105403881ab04de0a7426485b5027a06941358a3f073e092c1278049031e077441f84e10899077629b813d0b2e16d403884c90dc60f5c0d5826f03520a74135850103ba10b48f184910a8a136c58484cf85d6168c2e083e2889b306441f884709be25fc4d48620873f1a44128841503520a7402f805d0b6a069454285d705c605fc0a886d3108a211c4bf8621061607cc1a183390d760c540928691089a0e743df841f13520e7c36b4151950a0b8c2eb85b505d6054419e83e303e61aec31083ef2609113634891990b66054439381f3101218821ebc07f0b6a01c41389015078315dc65682f0860b105424380f31212093c6798611104607cc53b8ded06850bc66798a2917d507762cb83850139047e17183c080ff16d4038813d041617342ed85cf00fe0a74264812501e604f42d0820b00e2047c1388277121215dc2438cf3104620844158a77145a33d40698b671169047e13581ab049609bc0d4817f023e0544288898700222c248cc84c5073a117c08a83e282a30bac0a88338823f1b8c4c3801080ff09ac0a7870504e20ba417d83e280e304f41358269139e1b6403889190416168408f891f0e0a0c1403f85cd0b9e1d3c174407f8e0a082c84183f500fd047e09e86d900e224642d0820b023e07742f3864107ae245c29b82f11dc10f5e2fa81dc85e304f436c8071123216844c341dd8aee09a4178891d03ba0f5c7034203800a168478c8201040622fc20d41dd8aee09a424382f1123a03cc47b827d002633cc4118821105629dc5168cf50cf21b440ad81dc87af0f5c422411f80e2246436c826905e215dc4e78cf9023d0f5e5538cf2823f16d448e811f07ad0bc609e86d900e224642d0820b0aee3d742e6863f0d86179c5d4826880e315dc134801305e233cc4108a2d00e2365c264422b84d233cc4108a2d002608ac4158cf5104629dc20a84870d161b3c33c850b089a22d2038c2690aee23dc679882b19ea208c53b8415090e09f402784cf123a132c03886791c4614d428385c70005133e02782690aee23dc679882b19ea208c51d8415090e1b6413e844908d613142a28c9f0a6a133c2108507267a000a178c6d905e215dc1348013027a06946798415105220844bf8a2d0b8a31e42628449183213222e2c2eb0a02013448f86970b890bc62bb826911ee09f409e81a501e624746798415104620a453b897f0cf21b3c0ad804d123e0bc4027878d1c46171c45246cf84d2121c03884892739013628585090d9e013431146d984d21b6480a85770aaa1ce624389908db31b6409e826b04161ce448f870506761d3e17d890c82b3208451685050996056239cc55504d215dc4e7826b0db204f41058cf310461ce440790bd12391ce62aa82690aee09ac36c813d19e620ac67a8821145a208c53b8a3b090e13143a781730a5e14d428284050f062c8c39c478384d2273c0bf84c5027a082c2bb82eb06521e0c53e84eb245a15142f3907d13c91e0e134801301e624743698cd717c51d3e134857704d61b6409e820b19e6208c53b83430e161ce60798a1d12391b662aa86d90e711d0e28086128e73247415f857704d2121c69146d9859e24322e9c70b04163cac2e98a7d13660f0236bc115003509ee10e827b09291afe6b889728d6b17a425c4663a1c20f8a2e5d26d2722098a2e0c1bb09710ad60dd82b48b1f06ec08e84bc822f19f408b851e8b1b1f047df83e3020e26022c5c53b070610c41aa44a5856604847334077824201da24fc0a9067910fe15b865b09790e8613781a8869b0d347bb42d98d420a72157c0a907c5054688283e2815b054434c824b015a06d411a42a98dfe1a5c593830119120e8442a41b5866a0b3c1f141b38b42082c610855e82a302b411a810b88260f8a074c6070d6902b605683e2819314dc2c98c5d0abd02d677f8ee7018e169a056c2a9015a059405a81ab042217c41548165016a16d406485370b26157c16c81cb0d221a6c0dd824b0a0a03a2076c753039503a6263842106ae08e423d843f0f8628ec3e387950fb6374c4c48fbf0a5e1d3c08540c9815a06ac10882a902ca02d434c824b0d3617c2056c0ad016a0b6436682a902ca16d41f181510d32094451f824b2342032431986bf09e213bc34d8251043a))) (q (q (ReplayFast.packedGroup 6 0x19040acc3f30f3d03ae075807104e215dc0a78255121209ac80a8dc1060903ae038827111f2049405482af0aee121c09e814f1216095448480f30026017c0a880cb034a05cc194832504de4054679841501d605642aa842d0b2e14dc8f182c484df166c1fa41258aee01c4138848711f204f40a7890b04aa242407982af024a0afc009805f02a2032c135826f06760ce4654824f02e63c642cd8641058e10c4202866d058b20ac0ac8cf5037614d429984c50a0212e2137c57700e209c4243813d029e09544848125057e09ac0f9820b202a093c6798415067a20ac308817319ea1a9c29a425580e209c409e812504aa40540a7826f105225fc35281a50aee10546568623058a1e1c3b581f484ab04f4038827104d60952157c07104e2053c481801324f62674137412580e209c40a7890b055e4794157807104e2053c65681250aaa01c4138813d00be0abc2bb84870bce1c3c691890881d703cc48485c301d50496157813d00e209c40a7890b024a16842cb8f34824b0abc0388271029e32b40a8812500be16ec09e8097055e179c0388271041618fc385906d01e62424336882314ee1ab42628b32869312f4785801a85d3109c2dd858e855f09bc4108a2d024a01c4138814f1216004c02f88f9055e242434d82cf0d924a1c27542af80e209c41378821145a053c485882b19ea208c53b801302a2032c34586ab0d5a1b445b383c309c2148445a426f99e615da113c42509221e4c5a28d62824b1514137807104e204940a78cad05d201c4138822712122084516814f1216049480a88f90d36151423e82af104628ec009805f1a5610b418f8349022a13c41add0c909790d260388271027a23e4167869b00be09ac1a480450aaa01c4138813d029e242c47c82cf0d36017c135924d05d615dc4f286c9098a41f21a4c6c909de0114102924d0f264ab43b942e98a8a01c4138847d029e242c695815100be01c41388125044e242447c817f055e208c55782e9008a0c7e27791a085d30b3c02f813d05d206148ba42e980e209c438342af824a15141578071202a04f4138814f1216004c4108a2d1052271c58c81510196069423e8a9b16ce1cdc392802105d2295448142e9827a165c2aa8ae50aed0abe80a807104e2053c485864d055e3cd40388271055e338c48142af88fa20a458c8823147604f40a880cb034a165c2aa857706ba3aa420a839b1c3a0c7c01041258a8a04f4038827104d611f412a80f3024a242212ac20b10f223e2113c54500e209c423e814f12161a2c092c4db14f503863688c1f0a59017e070813d00e209c40a88125023e242402f85550b5215da070c13d02a2049408f805f0aaa16d412580e1044e013c6778e22844f04f40a88125023e0a7426480e10496017c0d580f30aaa16d406580710a921f943f689bf0b0228b467a88390c2a1b445f181b90cf2148436981dd85da22d2070c05f027a054409282b906ae047c07090010922013c21282ae81c304f40a8805f024a01c415c81dd047215541ad8357023e092c07985b50196132424882e901c22e2412a8843071227c45b3853309c2000a070c05f04d604f40a881250572124411386310c6a18a41ab850101c20ddc12a40e18922109423a8ced02523c7402280e109390c3e6bd809c85d3017c09e8151024a0a742648071035608e42aa835b023e092c07985b50fb61f6453b8727145a19e47118b6700621ed434286d1076a16ca113c4c905d204f40a8805f024a06ac15c84c90b6a047c12582bf1c7a20dc399803306ae124422b8087044d0ba6135813d02a2017c092820b05720d5c2aa85b506860cec0be82eb05d2063c60a88ae85d312442cd85e3162e4b4208fc20b14fa1c2c08f41dd88f20d5c0a8812500be08e415c838b084a07748008255009e0abe094849908a909560a8812500be15542da813d04d613245c487f30ae6063c2cd85e3013a2c5c4538383000a025c41e41dd8b5e1e420a8c071139e0e840d54125824a08e4128805f0aaa054426485b5147e39220a8c04f00be049411c85550b6a05442a2825500720a8c6e74151884a124412a8335025226ca0a6c42118ea11f42638b76824b01c4138814f202a16d41e040eb882a121c3088d5d09c2137c4d4405f84d604f4038805f02a2273c138814f01d632b45b0890b23ca173448481dd0bb605fc09285cf0bf209dc1578005029a1d5c17485770a8a120409e820b139e09ac19c82bf09b607842808cb085d302a447c42af82a204f40388271029e03ac48591e50bce452a0eec4910bb60284215817f01fe49c4676830f0aba05ac1a48b5e81d715dc0ee854500e2054413889cf00be04f413582af029e242c2e689090bb602842d0820b0b6a1b8c21584ed08ba11642ae880106d207540758113010a195400d41dd83ba15dc0a8807104e209ac4e782eb11f20abc2ed817f059a0c3a157c1510b6a0bc480a41dd80e20544138814f1216004c0ee90151b2e2114553826fa10215da0eec14f1216004c2da85cd1212136c584415182a206ac02f813d00e209bc2ed826b03520abc0bf820b06720b341f1415183ba0a742648071035609bc0d4805f0b6a04f4135825102a2092c12783d702fa00140ff8a3f0dc60fbc4188a2d18321cd41f1850105d2168c0dd842d079612e21f7c24b01e61aac1f182bf01520cea1ebc15103ba) (ReplayFast.packedGroup 6 0x28b42d784eb0b8317ac17c45af802616a634d84251832140428283708b1b0084338882b19ea20844cf8a2d10462abc009895f1232241446b893b0d2212d409c82eb1256163426284eb1e4e141445691791dd222922c6c2cf0d3646842da8ddf0a820d5c33590408a4316347488013104620843938a2d0a42184c49385050bd2163e275852a8a432084516829505be1a6c5908211168a266c119818d1f0a3a648d081210a41163649d8cf3104228b409c82eb112e24aa2c5c28b08223b722bbd07516ad15ce726849480170a5c005456b99ce2512240c949090224ea2abca9f018e152c002455585be32422a2d2cb002632344a345338ade24c2298c56f125514ae60c8b8d0a021d7a290cc191b2e140417584b90e764cba289c5070cbe14ba12dc42116fd03a612d865b01d111ee48886950a25029e053823885d3140c17442e1928e239c5d28e288507083c1418a3285ab443416a847b05c229f2269c823220e2082093c4211476049a267ce351a5511064a7896514722502093c7c10882049c7df44c9928e38d421d44b79fba31d20d7c693035d128e3938aaf177e41dc5c6449f85e224da24ec013001d1016202882288f71a6c16a86c488eb18bc31984f1150911a68e6822288cb1a544464285842e0a1420844578842134c8df444d890219d221fd2cb255d103e4e1814a86c320a44e38360880b1a4400743f98b1a210a1f9c65b0ddd07be29b85970e364eac0f7814487df17a43c443d98d362a1435e8115087d0f5e21689a08787165c586802484b703a412d860701561be41c1918908ed0f0600385428743133480b437186e212f425c84911ec63e44820438b822a2a121c4c45d1f22006a1b8c4271f2612e21b0cd0912e50d76213835d08b101ce039893086bb17a421386f10dc211521a3c58b07060ebc1fc8d26867b162c1d7805d07f221ca01bcab9006d0cc6280847706531f8c82389e6864b11c4624846c863710ac107826322ca031c002831586563e14228846715390c16282868085274c6414942f98d26141497c42f7804a1e4c1b58b4523910ba628388ac858f004c337882310522abc4e385410ad62572138c0791785080e27985d70f1d059e77988bb06c2324a09cc01314ca109c2f484eb027226cc16782e31d0a1b543698501097212f41e38c4d08aa117437b92ca8273004c6c38a6509d617a436484270026140425c84bd07960d340b38a85022a04e4742845d187e0d1c425880125f6155c2d282531601059e2f484eb084e12f425c80131bbe3e4422a845d092205447b188971d0a313437b8c3e82a313ac2f4842705d61b3400981091d0a1b5428084b9097a059c8ed845d078e3e444d986c9187e2004425855706e24a82084c0a905ee13ac2f484270e8a12e41d5858e81f3042423640eb829a092a05fc4d1269219fa04bc17d0416191c9958a99079e05bc0b3845e80bf1d641f14021804203ac085805e80e3168404b405f853a132401080eb00be054409e826b015a01c41638759049603e410185e71e32180418380bf05f21d14138420384d604f40a8805f004201c416380f90eb203ac125859b015a132411c820b0c822b1c20281590152106c1018339079e0f3415f8e3d107633d425b87910376151423d843c82b30e140ac42038416080c0548005067243340ca8b5e81f3166c105817d1e322f243208ac706620ca410c80f907e613e408e81bb056d03e62cd8f190c8210c43cf830f070a3b0407c820300864362038c0eb00e20f8a12ac70b06364a8418a86cb07b211a2038c0eb004204f4105826b00e221e41254071899203ac008818f004202b414e81ab00be04f478781650b423c3c0b28691060e01c442288430f7e29dc33c80d321d21cb2038c30713d614040388de517c501c626284db05d2072a024c11d05750086075802100be1e3c01080eb04aa072c128823900921324038829d00be04f45a284eb0f26141469e855484ab012426480eb04a201c414e80210472017c09e817904aa13c42778045147e43543c9816482f31414263817884ab0084075805f0f1d01c602484c901d608e4128818f01d601c403fc5ef015a1fc45f540498042017c87c82c6804b14dc68c402181d6092c12880250aaa008402780f31f690096075824b047209440128049031d009607580ad0042013c075824b099604f403f823904a206ac0a880cb1c46009441d854501da33d412a42c781d60f8a12ac40d08990096215802483eb1b4445186d280430a7426480eb00e206ac0a8813d004209542858509115a03ac125846501d606ac12584c9027a01c40a8829d0042095451f85090a16094411c8415034a02b465d883912fe22a4310876703e90b164bf804c84e3046c0b8425584a208e420a824b01e6095413884df114a094411c841501e60abc423897f147e02b430d42af96ce128c368427184aa14c489e87db0fb217cc53b8a2d17c62d9c31542558cf21384657402184960084160867902561b02010c0cb0042142c28487568043092c0798251019609541378845108e21243d4897f19ea094411c841501960694010852c84df2d9c36885f30ead0956125852b107d025e2dd80971025049696183e28043103c452872b09b61c8c3b4879b004207d473185c317d103ae038827111f20abc02f8151027a049417c80a9070a03ac105859b1e32)) (q (ReplayFast.packedGroup 6 0x14040048013004219c44108a2d035e20a44bf81a5000e060c6e5843f0443013420a892083cb17a425c86c9078e26ca0c1c42d08ea04e435d86050eb904e616785e9097a0e2c6d840938042432c3384057801200840d28013051a19c4414882112fe271c51681390d22306454d850b009a105449c837b194500260108057271219c44108a2d0a42015c01093890ce2208451680070b2e0fbc2168093030a1d740c188f9059e468410c89ff150a00241c183308307001c9c48671104228b41f7842d0bd2208c55985370442089415f80870d922a142eb8329065a140428a8b1d0c260d3436b4093885a17a429b856116861764542875d06921f8c08a87430659016625b867080af001c2cb8021002610941468671104228b409c82eb00ae357c0c28b45084a17a41f782f7150a1574171845508ba3d8c04982b30435015e29b8561168617642eb909506d2435c53486130a02141435a400780ae001c5b98057000e0164107803d1255016602b88d712be1a944828f5104fa208c55982ad00ae235c4828f5106c2015c34888d7120a09f420f82671291015e003801300b20b7c107828100ae0c640c1894518ea208451686af1b2d060e02c82df000e015c18c852a80af001c02c828105b6083c16f801300ae060c25d88d311d609fc33a8821145a365c175874904c207948a84183800e0164107803d055d015e00380592472152c25d82d700ae257410782df05b60bf401e8431247234ac1ae85e90e8a031c3b2818323b61aec25e454b800e016491c805709f610c42db854b271226422a5c651041e081c7c28ae106ca1f84743854a8b6f10c416f861d2472083c0c1865d0b6a377c2ef853d181241d423c8128855f232c245899080af1ca48c0917b00ae065c6e582eb1b6e4b741c085910bce0a346d389e480b3001c02c82af0b572194493435d8cda34ac4148745138e4ad423b42af800e0abc2b788f90b6e09ec64342af800e016414792cb055e16dc178892080b3001c123801306ba01644698901128a44944108a2d0d22101660c8d9715360be202cc35d2712001c3368823156601642b785aa80b30d7400384050ade0162202c1a5271219b412380130ad21ca42be913f080a23e22d5c5730b1f189c49143c1919e09f447e405980b2248a1b8c5010a0a10b4236435d80260d7425d88d312022e544108a2d1832140428284250b9d0d761ae85731ad10d761ae82af1d0a10949658013051a19b469588210bd213ac51683710a0249d21aec2af1d0a099e003819705121094133828d0cda2084516813905d6426454f86590caa004c70f85ab0bce34ac2e242f98a162702157c56f000d07ce17a82cf05121ca4926833925962d140f98db52341001e157892b055e249c1578869000e0abc17c88450b022a9c67983c085f3184c28284eb09220d72157c007055e257c17c90d3127628e44a442f9855e1a440038021120a0be44a4841f92be11f4338849d10450be6482895f0d22004c33788230e2e107c2488c36855f0b3c0038013055e0b5c17c829721a621ac336893710522084415841505e225fc5168cf50c4616d46ca81f314060bac19c84c51cc90be6157891505ae001c065801300420be48e58c7b1042142c284899f13b90be616b8013034a0be42c780d108fa19c4414882112fe28b46ca8c19126e17ce20a804c8b1f0b3c34d84eb0d9216d424f42af800e0abc2c787e723950abe00382af0b1f434c295c86b13210abe00980210cde208c4108727145a170429580d1055e101447b42af8b821a443378823104228b454d8b67055d14ae34d80130a5512de4108a2d0a41128e25b88de824f004c23e8821145a208c2828126800f163c493892b0b1e001c74b866f104228b4309850b0a0a372c54d8823055f1c4c3da84a2824f1a4c2638b67055e1d44093458f800e004c34d82cf0b1e084430385af0cda20a441089c7176a259c2f989490bf218022f9c66d104228b434d85f28c0f163c34d80071d2e004c3378821145a178a300c211059e1a6c3ad9359106a408a2fcc421098e10ca2f1c5e31b2d17ce09c85e385d60dca2d4c4250f49163e0038e970d4a472c4118ab30b1e257c48282ad8b7e0ab22c7c0072396208c5578ab31d2e163c2b585a911a6240457388ea8b53004c20292db190d163e00391cb1046208451687270b1d14ae27584270a55163e009858f05ae12ec69584eb0b51163e212869b0026163c290c0131abd12de79a8e291205016649584b71251001e29093890cda073c4108a2d000e0a5402d86130a021414216805909e213bc2ce907525ba0cb202cc5e900b2178a02dc2df0d3608449ac8b24800f14849c4866d104228b40e7805b000e184c280842d0cda20a458c846d06ee2692003c52100b603442f493890cda208c5578707104228b451d81cf085a17cc26284ef0cc2001c280832d08da1f8c1a68446800f193400980070da2150c16b45f3885a4e243368823155e2084516882912fe1c9c2f980070a0212f43f1832c800f001c4ff8a3912bd17ce0098b970a562a5a2ccc9271246166449045e3885a12e425e886f24b1016e8cf93890cda208c51d85e31ffa235c02d88cc8bc7241402d88fa8a430a3429045af8916235a2c6c5050c2514862128521004219c44108a2d0b1a16bc30985010a0a173e2f485c589d60dc22d7c6711042) (ReplayFast.packedGroup 6 0x145458e4001800e002402c804101061a0c91c8001012a0d9c2574041800e002402c8139025621ac3368829104225fc516804100ee24ac02080770c2614042f4813905be03540ce92cb12422fac2da86c9030645d206ac42d0bd20a5c16f81fd27620fcc109847701aa03943648245030706243ae4077852e360c2eb831e80830a5c16f858d0d3608446c1899b164a08cc020807682730a5c16f80a3162600da095c00900b20b7c0038c910c72061c80d829b0cb2195482f808710d619b4542854510461b242b28a3b0271016602c8531030604ac4228aa7236904ae02c8247002615bc6e58404805f3c9c296852f069600bc3ab40598256001c00481831292246423e8691004219c44118821145a2d9c0098059156620ac67a899f019624ac0eb84c51e4e27720ebc90500420b3c8d08a85033f05fc08a840e8257060c0108009019621ac3388821145a04ac4918dcb121a248447c8a9b16ce1054456812d917204b2095c021030621ac3388821145a07cc02c85e9000e004c167847503ca1d7427786bb083a27fc2808d9705d604ac27d819d22ea067c0eb885f03e2046c258811d104e0012095c1f30042060c4358671105225fc4108a2d105633d40f284c513fe208c285850900b2001c23a86bb147617a411088fd11f60fbc20a8ef71152086429a8781070604ac62281548443004c0f98021030621ac338882912fe208451681e5098a27fc00480cb10462acc28585091b2e088c110812d1d3a023c848412d905633d44118ab30a6a04b43ab42238be62392110c5eb10d619c4414897f10462acc3528527126504b6047812d044507ce0d28021030601642f4800710d619c4414882112fe28b40f986130a02094c110875d0bb21e4a129c6131b96004c49085f3187d088629b8597085a12f425c927f1a5e044c10d85f083e70164003847503ca1d7435d874083cb060c010886b0ce220845168059000e004c0e4d1a100af11d460c8d970a020bac02b418380b2001c004814589d6109c2488d6280b3001c0098059028a24144a4850508fa1084263818315fa259c0f788ef12563b9434d82cf042a134a0c1c42108fa1a4c009802116fd051602c81450ade13d4763414580b20084349850510d617ac461867080b3002402c892b16e6001c00484910a0a1a4c59d85370d3610949618d6306d213cc1a340598012051402c85c102a309ec70541458012001c02c8a3d02a2004c0a28845154e33cc4904151947a0a8417a8215054e34aa0a2c6931e8a1b4202cc0210b81002602c8531001101660048007028a1a0c14080590bd210b406b405980b24e24763414580b24e240a285730ce220ac3a58821145a20a458c8013001215bc6e5892311f2232c471892118322a6c19784150a1605dc4ed4145800e00240d280592712004c01381450cda20a4410897f145a15bc6e58c3f0442306202cc009000e0164107868324720a0403180371d321d543588f7915423e140ce809388a60e943f085ca80b30024003801300b2054474280930ae6060c96581c90a020ab436841c989d6109c2f484bd1ec611741b481e50156154432e4183812615cc003800900b213ac14684270bd2004c29b82530ce20da4410845d145a3d8c1ad4093800e002402c815101262114553857d04cd0546275876f1081024e02c800702a2002414484eb084e17a40098c190a022a7c25e83691f1d0166049857300b1024e28286930012001c0098a3d0da221144238aa712fe099c049857c828b0a2429b85971eae0512049c009108227640f94009800e004c004891911ae16bc13b8093129219c44108183120a072402d892a83930b7c516858d0842131c34d82110865060e13b867110462acc98a89488273131462240938012001c04985c9006d024e004800711ae1a4400989051ea22084516892b0d360b3c049842709d61b2409c8a850bae140408a86d724ea1b441a685370bce1694374859081271a6c46b89051ea220845168691002606bc28284250a6e1b440fe85e704322b1c1b485970077297c19e4009800e004c0048e9703064e243388821145a024c172805b0076291202dc5e905be0dd402d821106460adc08a81c9150a1d748d0403b8bd210b41f793b100750b962c6869b042217c40d740938306002404992cb05c20b9425188f685cb4e2474b86711052271c4118ab300260b942b6891685cb4c546b388d485c30b844884093812610b40c1800927123a5c33888231566001c1f7858f055f08641c1803b839e00ea0c1c0091d2e001c0c1828d006e1a6c2f48cbd0b1900de17282df006e1b22130c69b146d060e0048e97000e004c212818304c213ac1468671105220844e38a2d1832140409c907a84c3060c0048e9704c20ab64228aa704cf0a343384261802606ba0c1c42500123a5c0038013051a19c44108a2d012617a427581830c26140425e84b91ec61f8c8208477070a20020c1d0c90271024e0048e9700b30a3402c4009800e002416f86390aaa061c80d8d1b0caa4d84965809320ea01040a38df3124216d41784093806e012a02bc6bb07b1002601080070026002402b93890ce2208451681af012614040c1826111f1060e2168139030606143ae426180ae4e2404985010012004c0108671104228b40d7842d10462acc0038261030a1d7409c8dd91245098602b93890126)))) (q (q (q (ReplayFast.packedGroup 6 0x6c350806700ca133a033c165035608e40e580ad032206a2032c0651202263c4814065884203944c7808280bf2abc5598fc308d1011e00d820b0e1600e42cd805f14a619444538b17008e00142f380650c6e05bc1a840658b36294c6be869b0bd21a2437e893100420a34282806480bf467c02f801b0416166c019802100721c2c033811f0ba61d6438783c51b96179c78c809706a20bac040890b1282437c48f40819b96108438b8cd11046113444340678416166c019803900fe019c4858941123e1a5486f407f8e160202033c02100ce234c080890080cf1084033813b11f5019e349802100ce040446440678842437c03f405f803606ac033811f00bd019e01c823500361a440e5870b0352019c040c5e90d86175453e875d167901fe1688fc080670a2414786248037000400d80331a360f8a019c01b00020b7c19a8235015a28fc019842500020594128823900fe2fac1b18809073a1c9c5c6407f82ca094469e82388067000400d80ad05be0cd41288165046a28fc0e58abd0471006e00081b5000208d4019801b053e07bc14c401b8082006a03cc86507c50106000807c803700cc0008235004209a4020801b031e08e4016c00100fe094200dc5370b2e00040e5823504a208e40bc84310bd20fbc06a80cb0542039c1c1802d00f202048ea8185092e1d74231801b069203fc0bf8d2e81cf14dc2cb800104d214fc11a8691147e48841cf80fb15e9035629b81cf01f20e0c0924041800200cc11a8a3f015a094411c8041031e19cc5f584eb100e28b41854041884a00cc0208491044e358c2ec9094808300cc29b85970002109410180410bd213ac1f78d8501aa086c04090d7003503562f48109022a07e2020c00100820f8a03ec56f07c5019e2108136806700040b28235004b28fc05682510017392411c4001801200cc00086ff178213f4027802509ee050c005814724720b7c01f820d13f61a5c442843100fa19740339361068a073c19284730a3a279a03ec6590aa64a42033c0010d2e00e401980090cba08b40ce8562804b00cc0008009004a0a0403384a91489019e012828113f62f045a281df03b60b7c37f8fd1046e36b47a186590a9e090a019c001001213f45e0804f052a009427b800100122f044fd82df027d00964fd8bc10b3e18f2004c0010d2e1bfc0a7803304f60024224846b004a0c0459382a919120c4c28e938916c607a433887ab067d0096000814f006609ec012800908d6013c06a82e080a7144c3ab403380020024066802108d6013c00980530066312c4a4405388d621aa019c0010d2e1bfc00480cd004211ac0a7804f0ce2208c01988890dea40341758dcb0d3a108423d40338002002406684490a02008401284c508d6013c0098829104220ac4e3899f19ea27cc2108911128e31e42898ca3081a0dea004c0010dfe0094033807d1b9600240a7804f055200cc13d93890ce2208c5dc8421093a020a019c6970dfe0c043798b71164e0aa4200860f03d2014c2128ddf0df626cc01983d5208243cc1384083928a020c46940e5928e2354041c4c718a5019e000814f001209ec027802500ce0354041894881ab11f423240678002009403380530b6a053c004827b0dfe1a5c21281a101aa11e409483251366177c18986c703b60c0c0f885a3067e179c13680e701e229b478e837706ae0b1a06ac0250002053c004827b002619c441489c707da00040338c2500a500260008009019b2c9c34b86ff06021bcc200803916e2183c1fb81ff1afe4d9c72d40098002013c009802100121a5406689490902096a066c00900020094041c4a9125500260048067804219bc4118aaf00ce11f42b54067800200843378823009e004c40b8bb8801300940d280010952130c00080530b6a00244c8893680131bfc02782f117fa0022012c039000100260108671105633d420a8c9f1dd2184426689a88003004c00080250012020c4a791e70cda20a44e380672472021c0a6842d0bd235e402c409f852e05fc04f810480cf000448f808323ce25cc3368829138e002401280670a6e10c41308930810700240128001006e04e432a88dd0aaa450a033cd6712d9009601280010a6501667e98972804b0004004802500b224c44b9891f0042242c3378829028a479c4a7882b19ea20844cf8b1910462acc51d82cf0bd2032c0098941082a019c36484c5193e14d432f807306b227dc0014073872a11141f48d1480cf19bc4118ab308ea0b3c54286bb033d016601280cb00020084352807300771a54009894f23ce096a012c001123e242c4b988dd1ea2208c5598025007623d44988941082a2d041ab8059059e13ac21381091a0a117201dc001121623747a888231566247c01d8059a62a253a01dc025000200844b984eb1282105401d896d19f6019a01dc0090bd2016417b40258002242c46e8f511052271c4118a3b123e00244b98ffd129e109401289311ace1a6c4b681fd0a6e08641b4803a804b00044858f51123e20a44e3802512da1afc6b64025800225cc004890b1ea2208c51d8ffd129e250420a891f1042004c4cf882916322acc245802100b200941ab839b019a089202cc0090b2e00044a089730b6a1764542909505e20b8c2f385a522962b1c0bd917e8083165c212869b14d20bdc0fe85d7067a0862004c00112e6259439c8940800f) (ReplayFast.packedGroup 6 0x4c0e581ab03520234005828704f200dc1288235271202b40e78239082a3bdc00f880b0f8e1d1c3d48ffd01b20e642168a46804b0004009803b0352009401b800105320aa4151402580720004009802502c900ee000801303560594005828704f200ec012c235006e009201dc001002600dc1288335057e36cc673403780021c2c16c8051006e0b7c16d828100764e9c2e685370b2606243658857103500ee00082d9006e0a0410780510176020a01bc00100a2010416c8013006e118403e803a80a3000435082988083000416c869706021b6a01bc001002606a401b81650082296428d82988083000400981a900fe06ac005828704f207440e540378002004c3818001002606ac325930d047100b60648b4f1a21002613d88f880030024028802d00c600dc385869b00020f8a016c00900a2010401685e900fe000412880ad02ca035411a404194b2006a016c02d02ca02b411a850500d23784128402d80a2002416f80410002294c52c802d0d12195405d91bd04d624c44868505119619bc24581bf10560c1467a82ed115245e44908ee91141014602883e300a2029c0e58009012e015c12882351522041c066807700b5033634884c70a0a3e947df40a780a2011c02880ad02ca002411a80a704a203342f480d587c630542f140cd80a2029c12886910396002416f84c70a0a0f8c60c821107f1029e0288069801200b41f1405180021a840048001005a002c4718001001200b44988041001221ac000802d00fe01a413a805080d30004486802d8e161a6c16a4009801200b4023c05707c500b60348009046a00b4056804704a228fc0398c19061614142754073908e25fc77b823880d300240b28235005a1c04012402d8012072c3a9802c808f025c1f1402d8012072c016804f084201a4224804104d2002c34a86a104a20cd460e89b3031e0f4c0234057859e104c19a402d80120f8c0208009035601a411a8021005a010400482690356072c0348235012e0944053842d00160084348869b015a0fbc157821901960e0c11c8ef7082a202c40388110f8e31ac3d48a2d19ea407c60c81c900ae13140aa853506ae01ca016c1cb04d2002c143809704a202b40c782cb0dba0f7c01687f30ff20bb439b8ab30e3a1c9498a8f2e814f1a4421085051915025e38585cd106501a600481cb00d2013c210804f0012059434a8fed02160942034c009039606ac0208269004201a411a8691015a05941288a3f19ce30540078b670fde202452d8225011e425a034c00900770594056807f014e072a004c00900761c2c2e6883300d211ac28d809700fd01a6004870b0076173441984f500121a84034800900761c2c2e68833126101a6004870b00761734419807f00820084028c067124500ee00480410076294c34d805108f223e4493800914a6194c01084d880a30104004803b14a61a6c49388f90012294c34d807f14b224c401086a50a0a19c4411882b23662acc67a8050807700ec03f8008807721ac00486a10082008401d8041004219c44118ab300161a9403388fd128a239c2df91b080cf1a4c12d4051838a105a020c04100ce083c14080bb05be1c2c00580690b9a4e9c365805113d2295c2a340bb85be1c2c8de8e99041101a60208067041e0a04005808313d201a2041c2db001620d405d406780821c2c03385cd10660f8c020870b00ce173441988f9008206dc38580670b9a20cc03f80830a36025e04b8930810312440404097980a130c6954083836e1c2c2e6883300fe002c03e827b007613d46028d2a80fb1734385800b0a8e3dcc2c985371a220bfc0638b110ca619540c580dd14ae00fc744832c80cf15bc47c806700f9020632a858a80cf002c13d86a5124e238c33788232362019655985be80bf11e49c48709130a0304145854c808f14dc52f401b80020b7c19a400b8036011c0058299019a0a8a005c0470016006c01c81ef0539011e00d820b05b21a8414c859b0065002e00d801302ca09440238235147e02b400540478036033401c82a28037006c105805f008e17342d08f2b0e1617341fa932b1dc20f3c328933680bf1a84105870b05be0a542f28a5d10f20c840b0877114fa1954589908f00320a1412a404780361a84023805f14a61a6c03380651261019e529820b023e124415080670822294c24880670e2217a434d86a10e164a8427c82551a4e0d0c57486b90f21019e529870b06760d044d986b90f222ccc1e680df0c863f24536406580ca006c02f8a530bd219543288689084a019c620828904161c2c14685051a561a042f382eb06760d0413189b305c63a242ab406780ca006c02f8a530bd21a6c0238021051a19c44108a2d0a0a27ac494406580361c0402fc01b0d421c2c02f811f00ca08d44b28941129e21ac03388651b961b0c21083b080cf08d4010906080cb006c02f811f00ca011c435870b04be34ac3614065808e019a02fc01b0d421c2c0328235121625944a0894f187a237493b8b0b04fa023441184c500bd01960e79389008e006c0328067010602048cf4083885a17a438582890ade03d43a2847108da21bc25c844709e23132040c047004219c441489c7010223dc48191e51ad90206010867110462acc0408915262a234a040c0210ce2208c557801b0e163f0c361406782ca0ae4056818f16061502032d389008e)) (q (ReplayFast.packedGroup 6 0x124403a80a102fe2ccc03884c50b6a07fa03ac0750c190616030826f00561684035828d0ce2208c4148821105629dc4e3899f19ea09c44b68941123e19e434781eb0512194432c853910c6061410f84cb0a260072144c28d0ce2208c5598a770abe16d42ed8e2309da2e7a138c0610b4201ac14686710056082c13886510cb214e44318185014e087e08e821f050b13b42748044843f0a34820808719e2087a138c28d0ce2208c5598a7700c2157c2da87c5098a2e7a035c425092201ac6769386805724a44988921180a31ec015804103d61fa2137c061021609b617a82890b42219454f85bb0bb60b348e089d9056506fe3b782bc8217499c33740618106042c128803100c2013a085c083021600c604180f502ca00c412885c3046a06ac1f18d53057e0b040308a3f19ce30540dd8aaf1ab62024134889f212d06e644f86851a661424454408f842a4a2c17e93908063020c11a816501ea023c0c780ad037e00c414e8b850fde1c7413682388063020c0b280f5198e020c0b281ab01ea06e433c8e2300621ed45c287e50fde160451687fb0e3a08e413682690c2a34cc4f18509074509b6041802510ca0a1c6a581a8837f020c1f1400b801606fa017c00b005d07d600581f484c7002c2d8402b801600aa05fc00b04dd0006000800b017d038600580e0822f000408b426180161b3a075c00101d5097e00582aa84b7000428f425580021262127c0010981092e0058488848b00041ee424380161a0211bc00123b908b6000859480c3000403041d980160762114c00b0665089e005836e844b00041df4223801610e2110c0010721086e00582ee841300041f34203801628720ffc00b095503de00080f683f3002c44e41f78016187a0f9c0010cd107c6005852283df002c25a41e98016303a0f2c0010ae9077e0008a2683b700045f841d78016112a0e8c0010c7507260008a42838b000433341b78002332a0dac0011165069e0058b828133000404c41a1801617ea0cfc00b2749065e00593a883230004971418380022c6a0bdc0011f7505e6000860282df00048fc4161801619920aac0010c59054e000937e829b00045de4147800231520a2c001248d050e00085d0827f0004912413b80024c7a09cc001229d04de0058a9a8267002c822412b80024002092c00b1e4d047e00587be8213002c55b410580161282080c001049d03ee000891c81eb000412540f380022422078c00111b5039e000894c81cb00044b840df800225aa06ec00112f10366000893e81ab000427f40cd8002258a064c00b0b6502ee00088f2811f000411a81ab049602b46aa81b90cf2229420540838002020c4b18051011e013c4ae8983104629dc06d80b78002388c4b140a78a0a029a047c08300a20004005896312ca46e406d92f90a16023a041c08300022c7a041c001010619bc41190bd082624ba011c4870045025e000928e810702dc028800112d640244bc407f92da247c8d68e551ada055c0d385f713a90146000800b00a2013c03f89630996287441b8aa724b619c203fc07f016e000402889710c9224ba028c0510002185c8ff807f05ae127a03fc0010c2e2c7a03ec82310422abc3938a2d0002258c30b9225171a30646cb83e5076a056c51840698016171c26a84aa80a30004028807f12c9019600086a880a300040058051002601a4032896312be009448a893701b6121c2ee86710582208c4108a77145a2f8c5b384df012d0196034808300a2019405d866f0016004c411882114ee28b40dc867912562294394807d123102ee00784270b3642fc3388479051a0c3c04e87450706065445384c302a6194432c811d219a0aea04bc8a5090501f65b3848280cb01f44118065171101f60008cf3127d0196032805080d3014403e88eb124e0004005896301b619bc25588291042137c2708761145a267c397876d126e023c25a81f7122a3484034408f8002002c4b184ab09c2137c0df835281070004047808312be166c4b289630026082c2828937090e029c3384083810619bc85f8096814f002c4158cf5104228b44118a771c46132c2da80e0812f014400085050cde208c4158ab319ea24fc2438ee9082d023e03e808f0002002c4b184cb0955023e00080db12c5020e000807f816e25e203ec0b70002186402880db0cde0196032882280a319bc4118aaf120201442a1407787c61ca4143406990ca234a031c0171255016e00086b680af142c28489c0801f000400781cb0572092c26d80010016059412580ad19de2872012c289004900de2c491ba801f003c01b88fc801f003c0108057120209f42d588d280af003c010805704fa28e44908865119900960128027032e10a417f919280af000448490a511f5003e000800b10d6003c4b191c300b619c2007c86b0ce2208c53b902510d619c441180570026003a02dc3ad1045015e000814f1212242c06d898c80a300049c68908808f002c16084e5011e08a2020c00b05824e9409989cc807b208c55780db0a8500ee411800b0e2d003e000800b001e258a01cc001125d00de000894d01b625148d8919f11cd0096105859b16b1006e10a82f50569002e07980018002004c01b800b00360a74107803d07c5002e0008013004a002c2358299053a14dc212866280170004009800b008e0a62005c001002600e414e80790002) (ReplayFast.packedGroup 6 0xec009800702060a8a01dc0070e0a09cc1f18089000e013c04b80e7084200ec22680d88143195c0cd4097800e1c141398089009e13d408c89228113001c382827301120f8a048c657054a0c4c8c140898112001c38282730071022603080070776194438280890b262c5c32b831313960012044c061000e0eec0a786510e0a09cc0278091051a455c33885b5104620a441581b314ee271c3a58cf511c6097c494892111961a3c00f80888123194406584370986455c33880410b6a26ac41181b30e7e2acc04888e2811b4564411400d8612003203acd510f5901ae04680f50f963d52019c19517b1006e2378a770e4e1f1406484c50ebd001e0038013046a006c14e81ab01ea00cc0e5875307c621940568c69035100ce003829d053201842a3805d0fc210c400983930036164c29b81ab01ea3b8c05683691c4602ac1c388371e5a172c08b87331386095a00dc007053a0a640308547018e14dc009842d0a2a11dc1c180ab085a00ac32e4007800e006c0e5803301ea02b4131401b800e00cc030801b117e08d428280f507c602b4882830722b2179c4218d8705d622fc2c98537162e2b1c20d85170b7a0112019c00700d6018400d85930a6e00cc04b83e2806701842c9853700660f8a035c061000e006c035807507c501ae03088bf0a6e183427684270b262c5c4538745000a043c25e802b83760f8a003c00701ba00ac03580e708fa019a035c00701ba00ac28280610036036424386711052208458c8a2d14ca34cc2f3806b005202ec06c88bf0b2614dc58b8b2f1dc20ddc28b804503162d0c1ab839701e212440bf80a11a7203f2035c2eb117e00e488288bf0a6e18342c98ac70b7900ae00380610036164c29b802b00d6025c01c406b8b2614dc01c8033914e1d14019402b800e006c030802b00ea00e2015c42700c222fc2c985370c1a13b458b88a70e8a001408784bd037600e2003c02b000e21ac3388823013608ec4a7400780c2006c003806b0b2614dc04bcb170386123a035c02b000e018400d85930a6e24c447c84f5124604ec338898d1056026c2da809719ea070c216836d0a8e02ac0638a57065900ae00380610036164c29b88bf005619c44118a7700d6441403a8e230b6a16ec58b80a91dc21eba04dc4cb154e14141138229077901d621381bb0b2614dc0e1829080d7018400d8007005619c449888f9012e091c0718593085614dc2a381c3018e145405584711dc619f42288084805722fc2c9853708f20a342618425162e01ac88280f90152481c69c81bb1c2a193c27c400780c2006c2c98537000e21ac3388823105629dc67a802b129e060c3e289310b6a080408c836d006500ae030886b0ce220ac67a8821145a082c2c98537014e00ac06884db131a16d410080e10a0200ce0dd8b17085a02a4002811b088e12f43e983c901a900ae33888f90066025a003c20b00c2006c2c98537117e18342158025005619c4411882114ee267c003890b123e24c488280751c4616d42dd821901361e8c02a82eb0ec6021203ac5930a6e01d40358288800f19c403088bf0b2614dc05384ed01a606ec08a86d7097a0d3400340d38ce223e404bc07f121900ae2158479051a03e4150817f014234e407f401b8056051c069802b0c2e006c4a780dd121623d48f3887f03e220a43b081eb114a1da47dc401b8056061423e86711052271c04b802b030a11f43388829138e06d49ca811f104629dc26d87ad057e11f412380e3003506d623e92d30ce10616804894681a700ac0698147846a072c07a818f07c602b400890e9060e20e441881bb0efe28b406481e913d60e74280850b115a10b422384b90f6604540a3804507660e8a069c02b01a6253c06e81831216479c43f89311046208453b8999133e06d43d682bf05621e2c40b87f5006e247c578824881a700ac06980d100c2168423e86711052271c0c28096837306ec216928b011e00dc94d8819220a0eac1bf836706a9061641489c7104629dc23e820b014e136c0dd87ad057e00dc9ca811f904629dc26d847d104228b44158cf5024a089c10d88af00fe270201bc2f510ca00da069c02b11f2248c09d803909ea21fc1138823045229dc28488a901a500ae0158235031e02b40088c6507c603d418381ab00c210dc08f807104d1047e18381e9113e22a439880d3106e108c08f40d38cf2034c450407f9046208453b8a2d0cf206e2015c02b1216240c8f28c8e805700ac30b818512da037447a89310cde25044118829104220ac2438a770ec2271c4cf874b19ea19e4347807f01ba018443288dd003e01c4044c4cb0112388a0c2c1852012037a0c2c66f071e06144108a2d104629dc81d821b8cf2245c0dcc0d3037222820dfcbb512710616030824710ca0a34338807101c7208451684cb04362992038c86505ea08540dd86b3037d012606e80d919e620a44e38096805700ac481890b11f640ec679402b8056037c06e80d919e605144ce402b80c209bc015820b0b4210940c2836b06d201c4013828d0ce2208c4148821105629dc4e3899f19ea01244b68941123e19e4347821f00ea176c071932a843f388c26585130e3d038e1b4821906d644140dd8075023a0adc022832301c50126146867106d20dac024802a80eb045403a40498432441410585a1014e06ec0244075837613b41a440718542))) (q (q (ReplayFast.packedGroup 6 0x273c00380f7004602f42458f510bde065c414850b0a1225fc02088ad07f62292031c9cf000e004c4b3891911de235c2d7866f134620a4410882b154e01043b089c7133e33d412680b300c607ac39782f280c7004c4cf824d016628b40d088a913aa310c7ca81d8806f018c01b804f029e003c038805700c600dc02784cb001e273c6ba4063806e013c0a7800f00ae273c003801312ce24641af8671104620a4410882b14ee271c4cf8cf50cf224ec347821e806f003c02b89cf000e004c07b80371e6a2aa44814037800e03dc0d2800f00ae273c01b86711046208453b8a2d0cf201ac09b8063122e227c8638ef480c719c44108a2d105225fc00985ef00c501ae003800f00ae273c01b8671007b004c01e406387f601fa02bc05700c6053c00780170d0d018e0318057029e013c007806b00e323542dc820880d7015c031804f099635d2031c057000e018a02bc00701ee015c217890280af01ac053800f0ae6020c009800701ee091c02b892911aa178424580e30376356c15f807509b601c44a340578ae617bc0fb805718f5029e0078573000e03dc8048966811f001c49581bb07ad01ae00380f7001e01ac13e88d7076e2352035c00701ee023c0418247001e004c1db88d50bc2122c071806b1251023e0418247001e001c00988d70b5e3d44071892b00d70bd4047842d253614441d5837f111e1d32007c007001e01ac079827b0cde20a44e380e50026269c06f406b801e01ac09e80cb0046053c02784cb1742032c011813d000e004c4b3891911de19bc4d18829104220ac02089c7133e33d412680b102ae013c26580cb00260d7c3e88949084a1244536847106ee14042b8852f0a5a0f843ab4023800e03dc009800700463cd4481899d2395008e09e8023014e02f648b866f00822084516889f026e3bd42e384df03fd029e09e9008804704f40038967123223bc33789a3104620a4410882b00820bb453b8761138e28b467a81a10e6e1d5c45689d50e4a22940d68023034501ae0358017001e01ac003892b009e132c180828b1796215476d81ed0caa1be42808c79124101ae007815110ca001c07b8247125624a42f781f718f6139c17c400f800e004c0078021010601ac02780a701be260c4118829138e00e405e80e50026109424880ab01b213143ff850108da0ddc0bd40bd902e0342055cd2d1665029e035800f0156029a057c671104629dc71b40ab809e132c0108ba0814f01ac02784cb029e003c01080cb000e004c48c835f0ce2208c410882b14ee267c67a825f1c461eb4289893b012f132c204850305d21d5c87388a48113208c53b86e480d7003c010800700d6077c06f8e3b01f501ae007800701ee00840d2806b1e6a240c4828c7b1c8607dc414897f0be623ea03fc8a5135207d4311406b801e001c07b8021006e0694065806b0ce2208c53b8679105633d44108a2d026e01fc48b889f0eae068c77a407f8ce220ac67a8821145a20a44bf80130bde07dc0cb83fb0be60774487406b8042001c338882314ee19e44158cf5104228b4065801312ce24640f4889f00bf1d5c0d188b4807b01fc48c4037834a001c24389391276390c2f781f7105231ec4bf85250099003e01b800e807713443e288310f2a041201bc3010542001c0608edb07ee4a6c8cd8655062605f428c8170801f00dc432800e806f069406c80df000e039407b848719e606dc0e28245058a20a2007c00f000e03dc0608893147a001c01b8d2b0e8a3bcc0b74037890e24e41db893a801f001c43282368013393438681aa800f001c0108037020600dc00380090042009424a81ab04f206a400783e30b5a44c42ff917707022cba007c00f006f001c0048021004a00be13d8e0b0ae5002601780070042002400b814f006e09ec1f14037800e008413587050602005c1058e5b068204e40a0860d03a63a24618402f800e0084004801707c6002400380210e0a053c13e827b0416396c15f81d301e2234c1468d2280130a640038021001206ac0178037035209e41438431007600f410a826d01a2017c035403d806e022201dc007004206ac0d48279050e025c2be40378012001c03c8020805f0024007c2350356001c010826b001e01e40d48279005e14142be8293062d00be0d58007035209e4143842500420f8c0dd82f5011e00dc94d85110756441427484b880130a64003803d001215cc2d0820b015600bc48580f30af6029c305402f8156001c0048573041600f42d082990c2e09f446e80f10a0a132c01d93890782029c11d8cf30fb6210c017852e8157001c010803d001215cc044809785ea06e2044c57d000d00ee0038573004209b43434009800e008443288f9000e008443280c1001200ec01e826b04f6022404b80dd01be03642fa8ba8812f21ac00382990042091c04b402f826600ba04bc9311242038c67940898862082c2d080c10e8a11dc04487e107fe0dfc1f880ab0c82176c08980ae811310c4060874508ee21bc10585a11db64a6c75e865506fe12e400290ad10ae078201ec00f007600f44858903118e40ec825403d801e00ec003827d11a603c446a828d007a2f9a01dc007004209ac0608ef310ca059c64983fd0fc23b6c055814900121d1405e800504aa082c09c8ca8801300844498008800f0224030803b000e164c009853701232c5c38280908113) (ReplayFast.packedGroup 6 0xda42ad805080c3000c1078281007e2a8402187151dba298406390b3211e061c857403f80060a04107803f05ba3d6497a820c80bf000c212828100be096c06b405f8006457c12d877480830084020405b8006083c1408e9915422d5c83c84e902220ea4233888e80af000c077804d084a083c1408e9915420dac274845d05ce1de2029cca5000501469b08f8524d1013600182970922079a025c0211f9a04c47aa40478006028c75684ed09d21672020c4cb0ef500de4f4800280630de43374021843a000a007c815009d002629b842d03761972001c00f006e000c0108031001201da018c0030042003c03c400786024262001c031009e001c0078251035603d434c8e23106e20ec3e38cf50082072c0768239099610845cc8047082a31cc86285350a0e000a020c00f07c600c4027800700c200dc21282fb0d3e0ee47f0836908a6054c1d7859700860f2c0c5834e8063001c0078235035603d401880370082192c14e83e310ca06a402581cb15a21f1c41b869921d1012e003825101ea00f411c869914090106007804b039608d4026800f01ea136c003825104721054020404d801e001c51f404b800e003c12880310472012c143841501ea013402881a9051a007c0208007046a094411c841501ea137c270869917d601cc4058d331b2a1ea4460839880a3001c1288239082a03d40208491098a02aa025c00f000e00c40258036809b003c0038a3f0469012e1288239082a08d407a804b051a28fc1f1804d0a0a10f45618d32809b165c21581bb02a607f422982188097165c2158537046a03d4248809d07060f8c9618699147e0c1c0dd40418d323d9a01bc00f01ea001c1ed8250805f04cc5b2400f8096013c00780410042014429f802f01e603ec00380e50ad2013411680f1044a208c4148821105628ec4bf8b19133e33d47fe803701b206dc1d080530176007c02b840716f1015e3ce8c2880a7004c02780d9006e15a402985030e6e1e847af8799086a069a029c0d9009e0e8477481a5003a17b423f404d8096013c01780f3008203ec010800701ca004c06580d9090e33cc0db8823104220ac51d899f19ea013407384c708ae10340298534809b03646798821133e013c0098425092201342808d60809b33cc4158cf51042267c24380cb00263ba463c86e7099a197c294404b800e03dc017804101f6003c01080e50ad2004c025822d01e20894414882112fe2c64516899f026e227c39b87a101b206dc7cf8f5f049a092406785f3157d012e00380f7001e01040108051005e03ec07280f30026032c06c848719e606dc410882b145a33d4025850518f21b9c26680be80972084516889f026e22b4065804b025a039a025c42d0a6e124401c81bb25862ab405584a708a5010601780f3001e0104078827d00a203c41e881d0808300bc4328038805f001c02b80210082003c017828d0ce2208c53b8051009e004c025804d0ef9012e003804f1c4616d426590ab084a013c34f83b907860da4025882f0679015e01783010082053c0278007001e03a432a869f213209ec04482668083003c020802100a200bc0a7805700b60136010804c80b7001c027802100a2015c338882314ee097c4158cf51042267c0658013123224ec2658e230f5a144c04b4057809e11e4435842509860ee42298369022233b41e482548083003c020802e809b02bc027404186023b7c074403d837614dc2b3402f808200f40178020807b010400380f7007a241447c88df0cde208c410882b14ee28b467a8137009a231c47d801f044622f4285805a809b001c482866f105633d44108a2d104629dc43288f711f6227c243841500b613842ac819e807b0134133804d000e03dc4118821105629dc516899f19ea015c01e8063026e232402f890e807b015c003803d01ed015e0268821145a0a3402b82471056001c67a882314ee003c0288537002603dc071842d00d606ec4d0406b826e232c490805f80be142c45e4057801e014429b800701ee004c04d808e809b001c07b866f0196208c410882b14ee28b44cf8cf5009a015c031890f04c208ac0ad805e80af001c009891906be19e444f88b509be068c0928756809b2084516882314ee032c003886512562484261824b0a16017a020c00f00820084394828f0af901060d2800f000e03dc02883d10082241447b804d0af619c4414882112fe28b444f813711521d9c47d8415195a44a2026c007120a06942b480cb11f6121c67984151052208458c8a2d113e04dc45487370e42126a020c00701ee0134133800f00a2208c4108a77145a267c020805700c707bc02fc67900b704dc45690c71149015e4158cf5104228b4414897f001e0f4400988c9026e243c0d288bd0be6365a026c00701ee19bc007805107a2208c4148821105629dc559897f145a267c67a80410196069402681ef03ae015c28680690039015e0eb80cb00ae004c09b805e80af10b42cb853708f2130c04e81bb1e410136487841504c201341154041801e01441e880070079008e0848fa2801f008c02080fb000e037c007822d17ce20a44e38056806f141c0ba803680af037c0ed8d6c8083008c02d80070046037c007822d17ce20a44e38bb501ed00de37380d8804700dc02b80070046053c47b84a31215008e0078057006e008c02784cb00c6273c5d0402380c6)) (q (ReplayFast.packedGroup 6 0x208c4148a77138e025c2b680de804b000c3758001804a000403c403391ce09fc4674001804a00a4287802904d600dc019800101ee000c1078edb01820bac4358243086214040624037804a00da01fc8d704fe23ba019c04d0052009401980c90002000c1358e97041e3a64550836b01d20a34336809b007e016a026c025005200cc074828d01a900ce0268003004a00a4051850f2022000a018c4ad0cd900960018001005209ac08080250066017c29b81bd0b2e15fc68f8187110600c404c83d5068a011489085a5040a1ff419d405f806600a402f828d00a60de4336405f80020094014826b02f2000c21280a309223ab4376808f107a0f4c32c936107e644842ce8383163a05fc0e340338006009400080f7041e46048d282eb00660a343368821145a45a42f391a304b100ce1478025800203dc0198025051a19b44108a2d105225fc0d28253125501760a682770391011e001915f08561d541b5812900c50096001802525ea44848af818700660a34000820f020203dc014826b00260bf403b805d23b6011c0e7866d00c201ec859882105d611c45168d88808f01dc02f84e9074e1d1422f403380060004012829b02dd009611b800180520094000850e800b02ec13a80fa8003000c0148025008e014c03280cf04d610c4105859b004e036c5bd803303aa02040e780bd01060014042857921ee0002042c4311a4a21b433d408380260e1423682630e8900060e7828d08620cb42bc8745070645fc00081691c6502060018083010208bc4f3816b02be1cf2040c003006a10c4105859b040e01d404080050b06161c692865d06ca096c1d483548107000c218859b010619649b0822f162e0e0c00284771b7e058c39e4083800600d4218820b0b36081c04085830b0e197423b825b0e890206001807508622b1c3208f85079e491422e40758bfe1064320405381f609dc078404780ca033c02384410006166c19380cf0416014c218801300ea19649b088a707062b1c0028dbf08ee179c65485010a2a0afc699884510861f1c53b8c850106033203ac0390006033c105859b01b6014c014826b00ea3c640028ac72696025411f831d1f6d01d6218801300ea0e0c56384770bce0c1c28a407580060254042867d1c4620dc3e3859880a7000c2cd805d0bfe0e1458b815908622b1c3cf86590c82475404a80850a2204ac0914047819e02cc023402592620194014826b004a01d407480650052014c13580752712073c336809b01020bac8d1837104850206001820f0b96298404992b680eb000c1078edb14ae3044060807505d6090c218850122dd014e001826b084a01d4012837d00a6034c040859301aa03a605d827f01e1035633680d5104503869088d8c81ab42f4065c8eb04fe234a064c8f504fe237205ec91104ee233a057c029119609dc486409b954e0102049c42d0a2237c2047c0030922081c84583d30dd901de00193910b4d01d6001828d10d603043bb8ef307fa29b2032c931098609044944029805200e2028c003052a28ca018c0030b2e0faa016c0030506036406e802d00622114553938480630bac532402d8006085c0324029805a00a4337882314ee00c4351804e806319bc4118a77005a00c46f487c5026a0084498892316da482a018c029245100b6337882314ee00b4057800300ea00c40de802d011e10ac028809308b6124403b4093800601d401881bd005a028c03b408f800600b40188075037a14dc2dd8f7926c20b748de8076805b00a401880750cde208c53b802d03fe37a409a84df00d500b62da802d000616d4213853700a215940c4808f050a1172047c0031f0a2a041d48452807f000c0278101084e083c140803f154213a422e80931f0900b6001804f0202109c0de85370b763de49b08f85022600fc276808508b2119c77f402980ea00c42c98029014214dc009886b0ce2208c51d802d099602f404d85b5011d00b6014886b0ce2208c53b81f9005201d401880a10b6a00b2014c075006222fc2c980b1008a028406780290192031c338882314ee032c057c5b51c45028606785930a6e1c142c280af014102d600180cf0b2614dc21893b1016900b600180d50b2614dc2af927f085a033c58b80b50cee4ec40168ee10f4e045c28a845e81ab164c29b842d01a7000c140820f162e09742e540cf8006164c29b857f07d6061c0cc905f0bb5032e00180c704b6164c2dd93610be103260018479013e0a32063c003117e164c0588045014a10ac0de853709da117422c836926c2044c0428b1708ce02d2062c0030502083c1328a6108ee0bfc6c940bf987a39e205ec86b22ad02ce001859b08560a543768ead0922028c1e9830f107a42848a684f88137026c4a740b1800614dc9ad40af8006083c2fe905305022b542598651229205b48ce8b1c8157000c29b8987016902262408088814f0314036409d89ae01aa03ac03900ea042c02784cb24be19ba04bc021009e0c44711408f8842078a044c7d1129101d603a80388107088406c407f86ae04ec7c5892280eb000c03a803101de01e646589211dda238a03bc021051a19c44118a771196248447181eb144a007c11182c280eb00c4026810b009e248c27a87d080e7000c382830100da2b5436f80c7039a2dba038ca771bd201ae01082c280c7000c7bc8565030e0672028c00306d6) (q (ReplayFast.packedGroup 6 0x5c00283370cde003c000806d104228b480488ed122e007c0f5800b113e088c00e4025800201b400b8aa700ae010477680068033005c2468006802f20a44e38005272e2372007c005003203c401480e7090a0004012801700a619c4009800e804b006400280f10052039c24281550032037400280f10052039c2428013028620ac67a802501d6141403384c71661009600c80cd0052039c0a18823155e2f444158cf5104228b451d861701ba00140788485000206ec01280fb00a6227c00588a90f6e228426e81770116213c61a40258002012c0124029800200e4014801901ba01740f2804680bb0064014804f01ba03940028013045a01f4336403185d60292014c05d0052006400280010c9200c4074806f01f6006406e80cd000a03c411680470ce21414118882310562abc67a917900c901be006800080cb0bb4458405d80ba00a600084130052006406e8145008f0064002822d1a5500a600c804f01ba051406f8005005203a421d40298002012c026802900b6019404640259ab60002006c04d009601ec03082f5152a00342524019800a00649c480248033006406d8005051a011a00cc01900bb000c0004035800206ec0524003809a06ec06b80030a76047404040318002012c002804d0b360224105803500ea02a407082b2803300c406d8019000a000400b8e970cde208c53b8aaf00ee013a018c03100de017406d801923ce00cc8da8a791b3d01be037803180ba036c3368031104629dc10184d5013901be23c80db00320014212806f12ca0324061406f80ba036c002848b1c46335446a405d803201bc435805d0067001401984c880df01bc00081bb0032001400980271d2e19c441489c7080619c44118aaf01b607fc018882500d704d4035406f884e00040dd80db003200140138e9708f2001406184ba8083010447a405d81b619b4018882314ee080c27284e300d5006606d8019000a01743e28837154e4e24336405d8002136c06840278096356a00cc0010032013434f806f009e00a41dd8073012614f428c81208033030421280db000a0004026804b00520224042808d013e01740ff80b7098a06ec1d480c50466009c0c084b900323c943a2409f813e0bd405e81b1017d030e0ff866f098a208c06184548183036c0028001009a082c0448085011a02f403280b7071a30242a18479137e031441c84c50f8902de3378823155e29dc03bc543016d0196000804d0112012c2128005037613a41d4807713b212e40328511015102f602582f50179021604280c081c3276403240818376020414284270711035e02681bb084e1972001c5a90005035618a800281a704bc00140cb81ae000a00cc0190005031619580028183063400140bf8e2a000a05ec749000502e62498002816728cc00140af821a000a053caa1000502961b980028147313c001409f95ee000a04ccb8f0005025e3aa8002812b44b4001409394d6000a047c213000502367c28002806b00d40014089840e000a042cb210005020e1698002810343bc001407f95de000a03dd087000501e6839800280ef266c00140739d32000a036cd1b0005019639e800280c7298400140618502000a02fc0a50005016e11f8002809b0844001404b8592000a01fc189000500de0c3800280530a5400140258cda208c53b8203217a470a002c00300021f5400180250002434c073829704220b2411f808701d60012012c0030002434c01480050cda00865538036800b000c0028001059208447a082971b0608fc04a8367008608f432281bb085a0ea41aa837f01520dca003c829138e06fc4a04005800600fc0008005004200e400380dd21a6039c0728143024e009407d403f800600040028039000e037486980e5002601f40a140398faa000a012c003052e0b2417a9087017205f46ad82b303762c4c09080948043000c00090d301a2008406c8191000a42044118aaf027d0086001800121a603440028007009e21ac8da80470112208c2e38a3b14ee012a003c00300420002002c0010072001c0128865000900960018001061a0082003c0030002434c00380cd01b200946794007800600040038021a1a621ac010866c8073000c00090d30072033407380d9004a113201cc00300020c3486980290ce200864118a77155e008201bc7d10082253a010c021017e080c64291c31ade04d45ee82c28053000c00090d310d500964118aaf03e5001e001820b059229ac17d87052611000600180370002001c01480251d2e01b4180820f01d2013c135807300723a64550828d008619b489c882314ee289415f87488073000c014826b0002001c0128e97014e00de0148007004a032c74b80e90002013c14684cb00e607ec01f40258052001c012850e800f001c057803900060004027803710d60134014826b030e110c023866d0b6a208c2b28a3b00fd013601c803710d60382023c08d0cd900de00380af000610ac0518001005209ac2488ead0dda023c1e99361224216741a284bf02fe027c38c81c106060ce2003c003000200a4135820f15aa009400393510072000c000820f03262b54218868d08f2009457c804f09960582003c0030002009457c802904d60c0410780071d32081c01b915f008e1d54227831a806f000c000820f000e10ac180819315aa004c57083130d1a360423c866d0bce) (ReplayFast.packedGroup 5 0x580030002002429b8004800300040038165198e00040098007001a00540b2400d809e000e0038011002e0004006829d046a28fc183800b001206ec001804d0f11000e0088001002e0f8c0258235001a0a740dd8a3f001e002c000800307c5003600680088027004400082508023000400580130b2614dc0488001000e08d400881cb09b6002c00980cf0b26023c00d8421049e141400c801717f243a401d9159010e20dc08387db0f8e14bc7c5817306ae34442f885db04b60b340a5401b8002002c00980cf0b26023c01587888033000400880ec802f00040564013800e00040b280110396136c0568203106e160415c85488023002c00885930142031c4c380b5003a096a008c007000200240b2800b015a394c001400d804e00340dd400b801600e4004400b800e000411a800b015a0a640088306801f0004003804d0396136c5c88b08801710b40008007046a0a640c78009037602b4008800b00622c22005c00709c2137c00580711085002e00381bb13d6140400d400980020f8a003c00101e9001621880948003000401c8007002e0064007800b000a014c07880e7090a03740098067001100660198017800e001400b805301f6003c00580d9051a10dc06e80f10a7e0004009806d0176007c01280e50cea20a4410882b12fe2c64516874b005e079460c8f71004622a43cb8c28802f001c002800b001e0f440748001005a00f2005c049000f003c0028001009a001c135800b002e02cc0198e96802f002c003800f04d60014000804d009601b402d8e9700f615da005c00704d6003c0028001009a002c00c8017016600a474b4017800e002c21b800f000a00040368e9705ea005a00cc00f000206ec002804b00da356c74b400b800e003c00280010026002c0648e97048e01ec05388bf00ae0a34071866c800f001c00c8005051a008433740338002012c00282f501463c6c1594007800e003c00c866f104629dc019802512e601a4728806b197500ce00c80050cde0a3404d4029809a0144025806105ea01ec0518099152a49b48a892dd06720acc0ae8120804b000400ec593016222fc022807b009a01442f880ab0cee02bc02a80828033003c00380098002013400440078032001c3378829138e004c02c4019800e19bc4108a2d00264d7c17581af0069005e0028001009601b4030807b0146018c05f8033002e029c04b91390172109406a810118b1005e021803f00f1002e01b85a101a621842ed805f00fd001e007800100da002c3378017090a1f440dd842d000e0184065400b8cde003c000806d006600640128007801e0004036866f000e))))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok2477710 : (runProg 6 (evenMask 217) (s2477710,get4 s2477710 0) p2477710).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit123444.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H3_R1_H4_R1_H2_R1_H3_R1_H2_R1_H1_R1_H1_R1_H3_R1_H1_R1_H2_R1.H2 := by
  intro z inj adj a b c d e len hb hc hd sh he
  have ord : Good z := ⟨inj,adj⟩
  have witness := physicalSet len ord sh hb hc hd he
  have cut := (bridgeSet z a b c d e len ord sh hb hc hd he).2
  have m := witness.model cut
  let f := assign z
  dsimp only
  have Z1 := (m.pinC 0 0 (by decide))
  have Z2 := (m.pinC 0 1 (by decide))
  have Z6 := (m.upC 0 0 [1, 16] (by decide))
  have Z10 := (m.upC 0 0 [2, 16] (by decide))
  have Z15 := (m.upC 0 0 [8, 16] (by decide))
  have Z17 := (m.upC 0 0 [16, 32] (by decide))
  have Z21 := (m.upC 0 1 [1, 8] (by decide))
  have Z23 := (m.upC 0 1 [1, 32] (by decide))
  have Z25 := (m.upC 0 1 [2, 8] (by decide))
  have Z27 := (m.upC 0 1 [2, 32] (by decide))
  have Z32 := (m.upC 0 1 [8, 32] (by decide))
  have Z34 := (m.lowC 0 1 [1, 2, 4, 8, 16, 32] (by decide))
  have Z62 := (m.upC 1 1 [0, 3, 5] (by decide))
  have Z66 := (m.upC 1 1 [0, 5, 9] (by decide))
  have Z67 := (m.upC 1 1 [0, 5, 17] (by decide))
  have Z68 := (m.upC 1 1 [0, 5, 33] (by decide))
  have Z115 := (m.upC 2 1 [3, 0, 6] (by decide))
  have Z125 := (m.upC 2 1 [0, 6, 10] (by decide))
  have Z126 := (m.upC 2 1 [0, 6, 18] (by decide))
  have Z127 := (m.upC 2 1 [0, 6, 34] (by decide))
  have Z141 := (m.sepC 3 (by decide))
  have Z161 := (m.upC 3 0 [11, 19, 35] (by decide))
  have Z162 := (m.lowC 3 0 [2, 1, 7, 11, 19] (by decide))
  have Z163 := (m.lowC 3 0 [2, 1, 7, 11, 35] (by decide))
  have Z188 := (m.lowC 3 1 [2, 1, 7, 11, 19] (by decide))
  have Z189 := (m.lowC 3 1 [2, 1, 7, 11, 35] (by decide))
  have Z190 := (m.lowC 3 1 [2, 1, 7, 19, 35] (by decide))
  have Z247 := (m.pinC 5 0 (by decide))
  have Z248 := (m.pinC 5 1 (by decide))
  have Z255 := (m.upC 5 0 [7, 13] (by decide))
  have Z257 := (m.upC 5 0 [7, 37] (by decide))
  have Z262 := (m.upC 5 0 [13, 37] (by decide))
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
  have Z287 := (m.upC 6 0 [7, 38] (by decide))
  have Z296 := (m.upC 6 0 [14, 38] (by decide))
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
  have Z396 := (m.upC 8 1 [9, 10, 0] (by decide))
  have Z399 := (m.upC 8 1 [9, 12, 0] (by decide))
  have Z402 := (m.upC 8 1 [9, 0, 24] (by decide))
  have Z403 := (m.upC 8 1 [9, 0, 40] (by decide))
  have Z405 := (m.upC 8 1 [10, 12, 0] (by decide))
  have Z408 := (m.upC 8 1 [10, 0, 24] (by decide))
  have Z411 := (m.upC 8 1 [12, 0, 24] (by decide))
  have Z412 := (m.upC 8 1 [12, 0, 40] (by decide))
  have Z417 := (m.lowC 8 1 [9, 10, 12, 24, 40] (by decide))
  have Z421 := (m.sepC 9 (by decide))
  have Z433 := (m.upC 9 0 [11, 13, 25] (by decide))
  have Z434 := (m.upC 9 0 [11, 13, 41] (by decide))
  have Z437 := (m.upC 9 0 [11, 25, 41] (by decide))
  have Z440 := (m.upC 9 0 [13, 25, 41] (by decide))
  have Z443 := (m.lowC 9 0 [8, 11, 13, 1, 41] (by decide))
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
  have Z471 := (m.lowC 9 1 [8, 11, 1, 25, 41] (by decide))
  have Z472 := (m.lowC 9 1 [8, 13, 1, 25, 41] (by decide))
  have Z473 := (m.lowC 9 1 [11, 13, 1, 25, 41] (by decide))
  have Z474 := (m.sepC 10 (by decide))
  have Z480 := (m.upC 10 0 [11, 14, 26] (by decide))
  have Z496 := (m.lowC 10 0 [11, 8, 14, 2, 42] (by decide))
  have Z500 := (m.lowC 10 0 [8, 14, 2, 26, 42] (by decide))
  have Z503 := (m.upC 10 1 [11, 8, 26] (by decide))
  have Z504 := (m.upC 10 1 [11, 8, 42] (by decide))
  have Z506 := (m.upC 10 1 [11, 14, 26] (by decide))
  have Z507 := (m.upC 10 1 [11, 14, 42] (by decide))
  have Z510 := (m.upC 10 1 [11, 26, 42] (by decide))
  have Z513 := (m.upC 10 1 [8, 14, 42] (by decide))
  have Z516 := (m.upC 10 1 [8, 26, 42] (by decide))
  have Z519 := (m.upC 10 1 [14, 26, 42] (by decide))
  have Z521 := (m.lowC 10 1 [11, 8, 14, 2, 26] (by decide))
  have Z527 := (m.sepC 11 (by decide))
  have Z529 := (m.upC 11 0 [10, 9, 3] (by decide))
  have Z532 := (m.upC 11 0 [10, 15, 3] (by decide))
  have Z538 := (m.upC 11 0 [9, 15, 3] (by decide))
  have Z539 := (m.upC 11 0 [9, 15, 27] (by decide))
  have Z544 := (m.upC 11 0 [15, 3, 27] (by decide))
  have Z549 := (m.lowC 11 0 [10, 9, 15, 3, 43] (by decide))
  have Z551 := (m.lowC 11 0 [10, 9, 3, 27, 43] (by decide))
  have Z552 := (m.lowC 11 0 [10, 15, 3, 27, 43] (by decide))
  have Z553 := (m.lowC 11 0 [9, 15, 3, 27, 43] (by decide))
  have Z554 := (m.upC 11 1 [10, 9, 15] (by decide))
  have Z555 := (m.upC 11 1 [10, 9, 3] (by decide))
  have Z556 := (m.upC 11 1 [10, 9, 27] (by decide))
  have Z557 := (m.upC 11 1 [10, 9, 43] (by decide))
  have Z559 := (m.upC 11 1 [10, 15, 27] (by decide))
  have Z560 := (m.upC 11 1 [10, 15, 43] (by decide))
  have Z562 := (m.upC 11 1 [10, 3, 43] (by decide))
  have Z563 := (m.upC 11 1 [10, 27, 43] (by decide))
  have Z564 := (m.upC 11 1 [9, 15, 3] (by decide))
  have Z565 := (m.upC 11 1 [9, 15, 27] (by decide))
  have Z566 := (m.upC 11 1 [9, 15, 43] (by decide))
  have Z568 := (m.upC 11 1 [9, 3, 43] (by decide))
  have Z569 := (m.upC 11 1 [9, 27, 43] (by decide))
  have Z571 := (m.upC 11 1 [15, 3, 43] (by decide))
  have Z574 := (m.lowC 11 1 [10, 9, 15, 3, 27] (by decide))
  have Z575 := (m.lowC 11 1 [10, 9, 15, 3, 43] (by decide))
  have Z576 := (m.lowC 11 1 [10, 9, 15, 27, 43] (by decide))
  have Z577 := (m.lowC 11 1 [10, 9, 3, 27, 43] (by decide))
  have Z578 := (m.lowC 11 1 [10, 15, 3, 27, 43] (by decide))
  have Z579 := (m.lowC 11 1 [9, 15, 3, 27, 43] (by decide))
  have Z580 := (m.sepC 12 (by decide))
  have Z584 := (m.upC 12 0 [13, 14, 44] (by decide))
  have Z601 := (m.lowC 12 0 [13, 14, 8, 4, 28] (by decide))
  have Z607 := (m.upC 12 1 [13, 14, 8] (by decide))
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
  have Z633 := (m.sepC 13 (by decide))
  have Z638 := (m.upC 13 0 [12, 9, 5] (by decide))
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
  have Z694 := (m.upC 14 0 [15, 6, 30] (by decide))
  have Z695 := (m.upC 14 0 [15, 6, 46] (by decide))
  have Z700 := (m.upC 14 0 [12, 6, 30] (by decide))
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
  have Z746 := (m.upC 15 0 [14, 11, 47] (by decide))
  have Z752 := (m.upC 15 0 [13, 11, 47] (by decide))
  have Z760 := (m.lowC 15 0 [14, 13, 11, 7, 31] (by decide))
  have Z768 := (m.upC 15 1 [14, 13, 31] (by decide))
  have Z771 := (m.upC 15 1 [14, 11, 31] (by decide))
  have Z777 := (m.upC 15 1 [13, 11, 31] (by decide))
  have Z787 := (m.lowC 15 1 [14, 13, 11, 7, 47] (by decide))
  have Z792 := (m.sepC 16 (by decide))
  have Z798 := (m.upC 16 0 [17, 20, 0] (by decide))
  have Z804 := (m.upC 16 0 [18, 20, 0] (by decide))
  have Z809 := (m.upC 16 0 [20, 24, 0] (by decide))
  have Z811 := (m.upC 16 0 [20, 0, 48] (by decide))
  have Z882 := (m.upC 17 1 [19, 21, 25] (by decide))
  have Z884 := (m.upC 17 1 [19, 21, 49] (by decide))
  have Z886 := (m.upC 17 1 [19, 25, 49] (by decide))
  have Z889 := (m.upC 17 1 [21, 25, 49] (by decide))
  have Z892 := (m.lowC 17 1 [16, 19, 21, 25, 1] (by decide))
  have Z894 := (m.lowC 17 1 [16, 19, 21, 1, 49] (by decide))
  have Z895 := (m.lowC 17 1 [16, 19, 25, 1, 49] (by decide))
  have Z896 := (m.lowC 17 1 [16, 21, 25, 1, 49] (by decide))
  have Z929 := (m.upC 18 1 [19, 22, 26] (by decide))
  have Z931 := (m.upC 18 1 [19, 22, 50] (by decide))
  have Z933 := (m.upC 18 1 [19, 26, 50] (by decide))
  have Z942 := (m.upC 18 1 [22, 26, 50] (by decide))
  have Z945 := (m.lowC 18 1 [19, 16, 22, 26, 2] (by decide))
  have Z947 := (m.lowC 18 1 [19, 16, 22, 2, 50] (by decide))
  have Z948 := (m.lowC 18 1 [19, 16, 26, 2, 50] (by decide))
  have Z949 := (m.lowC 18 1 [19, 22, 26, 2, 50] (by decide))
  have Z950 := (m.lowC 18 1 [16, 22, 26, 2, 50] (by decide))
  have Z951 := (m.sepC 19 (by decide))
  have Z973 := (m.lowC 19 0 [18, 17, 23, 27, 51] (by decide))
  have Z974 := (m.lowC 19 0 [18, 17, 23, 3, 51] (by decide))
  have Z975 := (m.lowC 19 0 [18, 17, 27, 3, 51] (by decide))
  have Z976 := (m.lowC 19 0 [18, 23, 27, 3, 51] (by decide))
  have Z977 := (m.lowC 19 0 [17, 23, 27, 3, 51] (by decide))
  have Z978 := (m.upC 19 1 [18, 17, 23] (by decide))
  have Z979 := (m.upC 19 1 [18, 17, 27] (by decide))
  have Z980 := (m.upC 19 1 [18, 17, 3] (by decide))
  have Z981 := (m.upC 19 1 [18, 17, 51] (by decide))
  have Z984 := (m.upC 19 1 [18, 23, 51] (by decide))
  have Z986 := (m.upC 19 1 [18, 27, 51] (by decide))
  have Z987 := (m.upC 19 1 [18, 3, 51] (by decide))
  have Z988 := (m.upC 19 1 [17, 23, 27] (by decide))
  have Z989 := (m.upC 19 1 [17, 23, 3] (by decide))
  have Z990 := (m.upC 19 1 [17, 23, 51] (by decide))
  have Z992 := (m.upC 19 1 [17, 27, 51] (by decide))
  have Z993 := (m.upC 19 1 [17, 3, 51] (by decide))
  have Z995 := (m.upC 19 1 [23, 27, 51] (by decide))
  have Z998 := (m.lowC 19 1 [18, 17, 23, 27, 3] (by decide))
  have Z999 := (m.lowC 19 1 [18, 17, 23, 27, 51] (by decide))
  have Z1000 := (m.lowC 19 1 [18, 17, 23, 3, 51] (by decide))
  have Z1001 := (m.lowC 19 1 [18, 17, 27, 3, 51] (by decide))
  have Z1002 := (m.lowC 19 1 [18, 23, 27, 3, 51] (by decide))
  have Z1003 := (m.lowC 19 1 [17, 23, 27, 3, 51] (by decide))
  have Z1004 := (m.sepC 20 (by decide))
  have Z1011 := (m.upC 20 0 [21, 16, 52] (by decide))
  have Z1017 := (m.upC 20 0 [22, 16, 52] (by decide))
  have Z1022 := (m.upC 20 0 [16, 28, 52] (by decide))
  have Z1095 := (m.upC 21 1 [23, 17, 5] (by decide))
  have Z1097 := (m.upC 21 1 [23, 29, 5] (by decide))
  have Z1099 := (m.upC 21 1 [23, 5, 53] (by decide))
  have Z1100 := (m.upC 21 1 [17, 29, 5] (by decide))
  have Z1102 := (m.upC 21 1 [17, 5, 53] (by decide))
  have Z1103 := (m.upC 21 1 [29, 5, 53] (by decide))
  have Z1105 := (m.lowC 21 1 [20, 23, 17, 29, 53] (by decide))
  have Z1142 := (m.upC 22 1 [23, 18, 6] (by decide))
  have Z1144 := (m.upC 22 1 [23, 30, 6] (by decide))
  have Z1146 := (m.upC 22 1 [23, 6, 54] (by decide))
  have Z1153 := (m.upC 22 1 [18, 30, 6] (by decide))
  have Z1155 := (m.upC 22 1 [18, 6, 54] (by decide))
  have Z1156 := (m.upC 22 1 [30, 6, 54] (by decide))
  have Z1158 := (m.lowC 22 1 [23, 20, 18, 30, 54] (by decide))
  have Z1163 := (m.sepC 23 (by decide))
  have Z1184 := (m.lowC 23 0 [22, 21, 19, 31, 7] (by decide))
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
  have Z1212 := (m.lowC 23 1 [22, 21, 19, 7, 55] (by decide))
  have Z1246 := (m.upC 24 1 [25, 26, 56] (by decide))
  have Z1249 := (m.upC 24 1 [25, 28, 56] (by decide))
  have Z1252 := (m.upC 24 1 [25, 8, 56] (by decide))
  have Z1255 := (m.upC 24 1 [26, 28, 56] (by decide))
  have Z1258 := (m.upC 24 1 [26, 8, 56] (by decide))
  have Z1261 := (m.upC 24 1 [28, 8, 56] (by decide))
  have Z1263 := (m.lowC 24 1 [25, 26, 28, 16, 8] (by decide))
  have Z1269 := (m.sepC 25 (by decide))
  have Z1290 := (m.lowC 25 0 [24, 27, 29, 17, 9] (by decide))
  have Z1291 := (m.lowC 25 0 [24, 27, 29, 17, 57] (by decide))
  have Z1292 := (m.lowC 25 0 [24, 27, 29, 9, 57] (by decide))
  have Z1293 := (m.lowC 25 0 [24, 27, 17, 9, 57] (by decide))
  have Z1294 := (m.lowC 25 0 [24, 29, 17, 9, 57] (by decide))
  have Z1295 := (m.lowC 25 0 [27, 29, 17, 9, 57] (by decide))
  have Z1296 := (m.upC 25 1 [24, 27, 29] (by decide))
  have Z1297 := (m.upC 25 1 [24, 27, 17] (by decide))
  have Z1300 := (m.upC 25 1 [24, 29, 17] (by decide))
  have Z1301 := (m.upC 25 1 [24, 29, 9] (by decide))
  have Z1303 := (m.upC 25 1 [24, 17, 9] (by decide))
  have Z1306 := (m.upC 25 1 [27, 29, 17] (by decide))
  have Z1309 := (m.upC 25 1 [27, 17, 9] (by decide))
  have Z1312 := (m.upC 25 1 [29, 17, 9] (by decide))
  have Z1316 := (m.lowC 25 1 [24, 27, 29, 17, 9] (by decide))
  have Z1317 := (m.lowC 25 1 [24, 27, 29, 17, 57] (by decide))
  have Z1318 := (m.lowC 25 1 [24, 27, 29, 9, 57] (by decide))
  have Z1319 := (m.lowC 25 1 [24, 27, 17, 9, 57] (by decide))
  have Z1320 := (m.lowC 25 1 [24, 29, 17, 9, 57] (by decide))
  have Z1321 := (m.lowC 25 1 [27, 29, 17, 9, 57] (by decide))
  have Z1322 := (m.sepC 26 (by decide))
  have Z1344 := (m.lowC 26 0 [27, 24, 30, 18, 58] (by decide))
  have Z1345 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1346 := (m.lowC 26 0 [27, 24, 18, 10, 58] (by decide))
  have Z1349 := (m.upC 26 1 [27, 24, 30] (by decide))
  have Z1351 := (m.upC 26 1 [27, 24, 10] (by decide))
  have Z1353 := (m.upC 26 1 [27, 30, 18] (by decide))
  have Z1354 := (m.upC 26 1 [27, 30, 10] (by decide))
  have Z1356 := (m.upC 26 1 [27, 18, 10] (by decide))
  have Z1359 := (m.upC 26 1 [24, 30, 18] (by decide))
  have Z1360 := (m.upC 26 1 [24, 30, 10] (by decide))
  have Z1362 := (m.upC 26 1 [24, 18, 10] (by decide))
  have Z1365 := (m.upC 26 1 [30, 18, 10] (by decide))
  have Z1370 := (m.lowC 26 1 [27, 24, 30, 18, 58] (by decide))
  have Z1371 := (m.lowC 26 1 [27, 24, 30, 10, 58] (by decide))
  have Z1372 := (m.lowC 26 1 [27, 24, 18, 10, 58] (by decide))
  have Z1373 := (m.lowC 26 1 [27, 30, 18, 10, 58] (by decide))
  have Z1374 := (m.lowC 26 1 [24, 30, 18, 10, 58] (by decide))
  have Z1375 := (m.sepC 27 (by decide))
  have Z1377 := (m.upC 27 0 [26, 25, 19] (by decide))
  have Z1378 := (m.upC 27 0 [26, 25, 11] (by decide))
  have Z1379 := (m.upC 27 0 [26, 25, 59] (by decide))
  have Z1383 := (m.upC 27 0 [26, 19, 11] (by decide))
  have Z1384 := (m.upC 27 0 [26, 19, 59] (by decide))
  have Z1385 := (m.upC 27 0 [26, 11, 59] (by decide))
  have Z1389 := (m.upC 27 0 [25, 19, 11] (by decide))
  have Z1390 := (m.upC 27 0 [25, 19, 59] (by decide))
  have Z1391 := (m.upC 27 0 [25, 11, 59] (by decide))
  have Z1395 := (m.upC 27 0 [19, 11, 59] (by decide))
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
  have Z1457 := (m.upC 28 1 [29, 30, 12] (by decide))
  have Z1460 := (m.upC 28 1 [29, 24, 12] (by decide))
  have Z1466 := (m.upC 28 1 [30, 24, 12] (by decide))
  have Z1470 := (m.upC 28 1 [30, 12, 60] (by decide))
  have Z1475 := (m.lowC 28 1 [29, 30, 24, 20, 12] (by decide))
  have Z1476 := (m.lowC 28 1 [29, 30, 24, 20, 60] (by decide))
  have Z1477 := (m.lowC 28 1 [29, 30, 24, 12, 60] (by decide))
  have Z1478 := (m.lowC 28 1 [29, 30, 20, 12, 60] (by decide))
  have Z1479 := (m.lowC 28 1 [29, 24, 20, 12, 60] (by decide))
  have Z1480 := (m.lowC 28 1 [30, 24, 20, 12, 60] (by decide))
  have Z1481 := (m.sepC 29 (by decide))
  have Z1500 := (m.upC 29 0 [25, 13, 61] (by decide))
  have Z1502 := (m.lowC 29 0 [28, 31, 25, 21, 13] (by decide))
  have Z1503 := (m.lowC 29 0 [28, 31, 25, 21, 61] (by decide))
  have Z1505 := (m.lowC 29 0 [28, 31, 21, 13, 61] (by decide))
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
  have Z1532 := (m.lowC 29 1 [28, 25, 21, 13, 61] (by decide))
  have Z1534 := (m.sepC 30 (by decide))
  have Z1553 := (m.upC 30 0 [26, 14, 62] (by decide))
  have Z1555 := (m.lowC 30 0 [31, 28, 26, 22, 14] (by decide))
  have Z1557 := (m.lowC 30 0 [31, 28, 26, 14, 62] (by decide))
  have Z1558 := (m.lowC 30 0 [31, 28, 22, 14, 62] (by decide))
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
  have Z1586 := (m.lowC 30 1 [28, 26, 22, 14, 62] (by decide))
  have Z1587 := (m.sepC 31 (by decide))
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
  have Z1624 := (m.upC 31 1 [29, 27, 23] (by decide))
  have Z1626 := (m.upC 31 1 [29, 27, 63] (by decide))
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
  have Z1670 := (m.upC 32 1 [33, 34, 0] (by decide))
  have Z1673 := (m.upC 32 1 [33, 36, 0] (by decide))
  have Z1675 := (m.upC 32 1 [33, 40, 0] (by decide))
  have Z1676 := (m.upC 32 1 [33, 48, 0] (by decide))
  have Z1679 := (m.upC 32 1 [34, 36, 0] (by decide))
  have Z1682 := (m.upC 32 1 [34, 48, 0] (by decide))
  have Z1684 := (m.upC 32 1 [36, 40, 0] (by decide))
  have Z1685 := (m.upC 32 1 [36, 48, 0] (by decide))
  have Z1687 := (m.lowC 32 1 [33, 34, 36, 40, 48] (by decide))
  have Z1693 := (m.sepC 33 (by decide))
  have Z1704 := (m.upC 33 0 [35, 37, 41] (by decide))
  have Z1705 := (m.upC 33 0 [35, 37, 49] (by decide))
  have Z1707 := (m.upC 33 0 [35, 41, 49] (by decide))
  have Z1710 := (m.upC 33 0 [37, 41, 49] (by decide))
  have Z1715 := (m.lowC 33 0 [32, 35, 37, 41, 1] (by decide))
  have Z1718 := (m.lowC 33 0 [32, 37, 41, 49, 1] (by decide))
  have Z1724 := (m.upC 33 1 [32, 37, 41] (by decide))
  have Z1725 := (m.upC 33 1 [32, 37, 49] (by decide))
  have Z1727 := (m.upC 33 1 [32, 41, 49] (by decide))
  have Z1736 := (m.upC 33 1 [37, 41, 49] (by decide))
  have Z1741 := (m.lowC 33 1 [32, 35, 37, 41, 1] (by decide))
  have Z1742 := (m.lowC 33 1 [32, 35, 37, 49, 1] (by decide))
  have Z1743 := (m.lowC 33 1 [32, 35, 41, 49, 1] (by decide))
  have Z1744 := (m.lowC 33 1 [32, 37, 41, 49, 1] (by decide))
  have Z1745 := (m.lowC 33 1 [35, 37, 41, 49, 1] (by decide))
  have Z1746 := (m.sepC 34 (by decide))
  have Z1752 := (m.upC 34 0 [35, 38, 50] (by decide))
  have Z1768 := (m.lowC 34 0 [35, 32, 38, 42, 2] (by decide))
  have Z1772 := (m.lowC 34 0 [32, 38, 42, 50, 2] (by decide))
  have Z1783 := (m.upC 34 1 [32, 38, 42] (by decide))
  have Z1784 := (m.upC 34 1 [32, 38, 50] (by decide))
  have Z1786 := (m.upC 34 1 [32, 42, 50] (by decide))
  have Z1789 := (m.upC 34 1 [38, 42, 50] (by decide))
  have Z1795 := (m.lowC 34 1 [35, 32, 38, 50, 2] (by decide))
  have Z1800 := (m.upC 35 0 [34, 33, 39] (by decide))
  have Z1801 := (m.upC 35 0 [34, 33, 43] (by decide))
  have Z1803 := (m.upC 35 0 [34, 33, 3] (by decide))
  have Z1804 := (m.upC 35 0 [34, 39, 43] (by decide))
  have Z1810 := (m.upC 35 0 [33, 39, 43] (by decide))
  have Z1812 := (m.upC 35 0 [33, 39, 3] (by decide))
  have Z1820 := (m.lowC 35 0 [34, 33, 39, 43, 51] (by decide))
  have Z1823 := (m.lowC 35 0 [34, 33, 43, 51, 3] (by decide))
  have Z1824 := (m.lowC 35 0 [34, 39, 43, 51, 3] (by decide))
  have Z1825 := (m.lowC 35 0 [33, 39, 43, 51, 3] (by decide))
  have Z1852 := (m.sepC 36 (by decide))
  have Z1860 := (m.upC 36 0 [37, 44, 52] (by decide))
  have Z1866 := (m.upC 36 0 [38, 44, 52] (by decide))
  have Z1874 := (m.lowC 36 0 [37, 38, 32, 44, 4] (by decide))
  have Z1879 := (m.upC 36 1 [37, 38, 32] (by decide))
  have Z1880 := (m.upC 36 1 [37, 38, 44] (by decide))
  have Z1883 := (m.upC 36 1 [37, 32, 44] (by decide))
  have Z1889 := (m.upC 36 1 [38, 32, 44] (by decide))
  have Z1901 := (m.lowC 36 1 [37, 38, 32, 52, 4] (by decide))
  have Z1902 := (m.lowC 36 1 [37, 38, 44, 52, 4] (by decide))
  have Z1903 := (m.lowC 36 1 [37, 32, 44, 52, 4] (by decide))
  have Z1905 := (m.sepC 37 (by decide))
  have Z1912 := (m.upC 37 0 [36, 33, 5] (by decide))
  have Z1914 := (m.upC 37 0 [36, 45, 5] (by decide))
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
  have Z2013 := (m.upC 39 0 [38, 37, 47] (by decide))
  have Z2016 := (m.upC 39 0 [38, 35, 47] (by decide))
  have Z2017 := (m.upC 39 0 [38, 35, 55] (by decide))
  have Z2019 := (m.upC 39 0 [38, 47, 55] (by decide))
  have Z2022 := (m.upC 39 0 [37, 35, 47] (by decide))
  have Z2023 := (m.upC 39 0 [37, 35, 55] (by decide))
  have Z2025 := (m.upC 39 0 [37, 47, 55] (by decide))
  have Z2028 := (m.upC 39 0 [35, 47, 55] (by decide))
  have Z2034 := (m.lowC 39 0 [38, 37, 35, 55, 7] (by decide))
  have Z2040 := (m.upC 39 1 [38, 37, 55] (by decide))
  have Z2059 := (m.lowC 39 1 [38, 37, 35, 47, 7] (by decide))
  have Z2063 := (m.lowC 39 1 [37, 35, 47, 55, 7] (by decide))
  have Z2064 := (m.sepC 40 (by decide))
  have Z2070 := (m.upC 40 0 [41, 44, 56] (by decide))
  have Z2086 := (m.lowC 40 0 [41, 42, 44, 32, 8] (by decide))
  have Z2093 := (m.upC 40 1 [41, 42, 56] (by decide))
  have Z2096 := (m.upC 40 1 [41, 44, 56] (by decide))
  have Z2098 := (m.upC 40 1 [41, 32, 56] (by decide))
  have Z2100 := (m.upC 40 1 [41, 56, 8] (by decide))
  have Z2102 := (m.upC 40 1 [42, 44, 56] (by decide))
  have Z2104 := (m.upC 40 1 [42, 32, 56] (by decide))
  have Z2106 := (m.upC 40 1 [42, 56, 8] (by decide))
  have Z2107 := (m.upC 40 1 [44, 32, 56] (by decide))
  have Z2109 := (m.upC 40 1 [44, 56, 8] (by decide))
  have Z2117 := (m.sepC 41 (by decide))
  have Z2121 := (m.upC 41 0 [40, 43, 9] (by decide))
  have Z2122 := (m.upC 41 0 [40, 45, 33] (by decide))
  have Z2126 := (m.upC 41 0 [40, 33, 9] (by decide))
  have Z2138 := (m.lowC 41 0 [40, 43, 45, 33, 57] (by decide))
  have Z2140 := (m.lowC 41 0 [40, 43, 45, 57, 9] (by decide))
  have Z2141 := (m.lowC 41 0 [40, 43, 33, 57, 9] (by decide))
  have Z2143 := (m.lowC 41 0 [43, 45, 33, 57, 9] (by decide))
  have Z2145 := (m.upC 41 1 [40, 43, 33] (by decide))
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
  have Z2200 := (m.upC 42 1 [43, 40, 10] (by decide))
  have Z2201 := (m.upC 42 1 [43, 46, 34] (by decide))
  have Z2203 := (m.upC 42 1 [43, 46, 10] (by decide))
  have Z2205 := (m.upC 42 1 [43, 34, 10] (by decide))
  have Z2211 := (m.upC 42 1 [40, 34, 10] (by decide))
  have Z2214 := (m.upC 42 1 [46, 34, 10] (by decide))
  have Z2217 := (m.lowC 42 1 [43, 40, 46, 34, 58] (by decide))
  have Z2218 := (m.lowC 42 1 [43, 40, 46, 34, 10] (by decide))
  have Z2219 := (m.lowC 42 1 [43, 40, 46, 58, 10] (by decide))
  have Z2220 := (m.lowC 42 1 [43, 40, 34, 58, 10] (by decide))
  have Z2221 := (m.lowC 42 1 [43, 46, 34, 58, 10] (by decide))
  have Z2222 := (m.lowC 42 1 [40, 46, 34, 58, 10] (by decide))
  have Z2223 := (m.sepC 43 (by decide))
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
  have Z2252 := (m.upC 43 1 [42, 41, 59] (by decide))
  have Z2253 := (m.upC 43 1 [42, 41, 11] (by decide))
  have Z2259 := (m.upC 43 1 [42, 59, 11] (by decide))
  have Z2265 := (m.upC 43 1 [41, 59, 11] (by decide))
  have Z2275 := (m.lowC 43 1 [41, 47, 35, 59, 11] (by decide))
  have Z2276 := (m.sepC 44 (by decide))
  have Z2277 := (m.upC 44 0 [45, 46, 40] (by decide))
  have Z2287 := (m.upC 44 0 [46, 40, 36] (by decide))
  have Z2297 := (m.lowC 44 0 [45, 46, 40, 36, 60] (by decide))
  have Z2299 := (m.lowC 44 0 [45, 46, 40, 60, 12] (by decide))
  have Z2300 := (m.lowC 44 0 [45, 46, 36, 60, 12] (by decide))
  have Z2303 := (m.upC 44 1 [45, 46, 40] (by decide))
  have Z2304 := (m.upC 44 1 [45, 46, 36] (by decide))
  have Z2305 := (m.upC 44 1 [45, 46, 60] (by decide))
  have Z2306 := (m.upC 44 1 [45, 46, 12] (by decide))
  have Z2309 := (m.upC 44 1 [45, 40, 12] (by decide))
  have Z2310 := (m.upC 44 1 [45, 36, 60] (by decide))
  have Z2311 := (m.upC 44 1 [45, 36, 12] (by decide))
  have Z2312 := (m.upC 44 1 [45, 60, 12] (by decide))
  have Z2316 := (m.upC 44 1 [46, 36, 60] (by decide))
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
  have Z2384 := (m.upC 46 0 [47, 44, 38] (by decide))
  have Z2385 := (m.upC 46 0 [47, 44, 62] (by decide))
  have Z2386 := (m.upC 46 0 [47, 44, 14] (by decide))
  have Z2390 := (m.upC 46 0 [47, 38, 62] (by decide))
  have Z2392 := (m.upC 46 0 [47, 62, 14] (by decide))
  have Z2396 := (m.upC 46 0 [44, 38, 62] (by decide))
  have Z2408 := (m.lowC 46 0 [44, 42, 38, 62, 14] (by decide))
  have Z2419 := (m.upC 46 1 [44, 42, 38] (by decide))
  have Z2420 := (m.upC 46 1 [44, 42, 62] (by decide))
  have Z2421 := (m.upC 46 1 [44, 42, 14] (by decide))
  have Z2422 := (m.upC 46 1 [44, 38, 62] (by decide))
  have Z2424 := (m.upC 46 1 [44, 62, 14] (by decide))
  have Z2425 := (m.upC 46 1 [42, 38, 62] (by decide))
  have Z2427 := (m.upC 46 1 [42, 62, 14] (by decide))
  have Z2432 := (m.lowC 46 1 [47, 44, 38, 62, 14] (by decide))
  have Z2436 := (m.upC 47 0 [46, 45, 43] (by decide))
  have Z2439 := (m.upC 47 0 [46, 45, 15] (by decide))
  have Z2440 := (m.upC 47 0 [46, 43, 39] (by decide))
  have Z2444 := (m.upC 47 0 [46, 39, 15] (by decide))
  have Z2446 := (m.upC 47 0 [45, 43, 39] (by decide))
  have Z2448 := (m.upC 47 0 [45, 43, 15] (by decide))
  have Z2456 := (m.lowC 47 0 [46, 45, 43, 39, 63] (by decide))
  have Z2458 := (m.lowC 47 0 [46, 45, 43, 63, 15] (by decide))
  have Z2459 := (m.lowC 47 0 [46, 45, 39, 63, 15] (by decide))
  have Z2460 := (m.lowC 47 0 [46, 43, 39, 63, 15] (by decide))
  have Z2461 := (m.lowC 47 0 [45, 43, 39, 63, 15] (by decide))
  have Z2516 := (m.upC 48 1 [49, 50, 56] (by decide))
  have Z2522 := (m.upC 48 1 [49, 56, 32] (by decide))
  have Z2528 := (m.upC 48 1 [50, 56, 32] (by decide))
  have Z2537 := (m.lowC 48 1 [49, 50, 52, 32, 16] (by decide))
  have Z2541 := (m.sepC 49 (by decide))
  have Z2562 := (m.lowC 49 0 [48, 51, 53, 57, 33] (by decide))
  have Z2563 := (m.lowC 49 0 [48, 51, 53, 57, 17] (by decide))
  have Z2564 := (m.lowC 49 0 [48, 51, 53, 33, 17] (by decide))
  have Z2565 := (m.lowC 49 0 [48, 51, 57, 33, 17] (by decide))
  have Z2566 := (m.lowC 49 0 [48, 53, 57, 33, 17] (by decide))
  have Z2568 := (m.upC 49 1 [48, 51, 53] (by decide))
  have Z2570 := (m.upC 49 1 [48, 51, 33] (by decide))
  have Z2571 := (m.upC 49 1 [48, 51, 17] (by decide))
  have Z2573 := (m.upC 49 1 [48, 53, 33] (by decide))
  have Z2574 := (m.upC 49 1 [48, 53, 17] (by decide))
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
  have Z2615 := (m.lowC 50 0 [51, 48, 54, 58, 34] (by decide))
  have Z2616 := (m.lowC 50 0 [51, 48, 54, 58, 18] (by decide))
  have Z2618 := (m.lowC 50 0 [51, 48, 58, 34, 18] (by decide))
  have Z2619 := (m.lowC 50 0 [51, 54, 58, 34, 18] (by decide))
  have Z2620 := (m.lowC 50 0 [48, 54, 58, 34, 18] (by decide))
  have Z2621 := (m.upC 50 1 [51, 48, 54] (by decide))
  have Z2623 := (m.upC 50 1 [51, 48, 34] (by decide))
  have Z2624 := (m.upC 50 1 [51, 48, 18] (by decide))
  have Z2626 := (m.upC 50 1 [51, 54, 34] (by decide))
  have Z2627 := (m.upC 50 1 [51, 54, 18] (by decide))
  have Z2630 := (m.upC 50 1 [51, 34, 18] (by decide))
  have Z2632 := (m.upC 50 1 [48, 54, 34] (by decide))
  have Z2633 := (m.upC 50 1 [48, 54, 18] (by decide))
  have Z2636 := (m.upC 50 1 [48, 34, 18] (by decide))
  have Z2639 := (m.upC 50 1 [54, 34, 18] (by decide))
  have Z2641 := (m.lowC 50 1 [51, 48, 54, 58, 34] (by decide))
  have Z2642 := (m.lowC 50 1 [51, 48, 54, 58, 18] (by decide))
  have Z2644 := (m.lowC 50 1 [51, 48, 58, 34, 18] (by decide))
  have Z2645 := (m.lowC 50 1 [51, 54, 58, 34, 18] (by decide))
  have Z2646 := (m.lowC 50 1 [48, 54, 58, 34, 18] (by decide))
  have Z2674 := (m.upC 51 1 [50, 49, 55] (by decide))
  have Z2675 := (m.upC 51 1 [50, 49, 59] (by decide))
  have Z2677 := (m.upC 51 1 [50, 49, 19] (by decide))
  have Z2678 := (m.upC 51 1 [50, 55, 59] (by decide))
  have Z2680 := (m.upC 51 1 [50, 55, 19] (by decide))
  have Z2682 := (m.upC 51 1 [50, 59, 19] (by decide))
  have Z2684 := (m.upC 51 1 [49, 55, 59] (by decide))
  have Z2686 := (m.upC 51 1 [49, 55, 19] (by decide))
  have Z2688 := (m.upC 51 1 [49, 59, 19] (by decide))
  have Z2691 := (m.upC 51 1 [55, 59, 19] (by decide))
  have Z2694 := (m.lowC 51 1 [50, 49, 55, 59, 35] (by decide))
  have Z2696 := (m.lowC 51 1 [50, 49, 55, 35, 19] (by decide))
  have Z2697 := (m.lowC 51 1 [50, 49, 59, 35, 19] (by decide))
  have Z2698 := (m.lowC 51 1 [50, 55, 59, 35, 19] (by decide))
  have Z2699 := (m.lowC 51 1 [49, 55, 59, 35, 19] (by decide))
  have Z2700 := (m.sepC 52 (by decide))
  have Z2703 := (m.upC 52 0 [53, 54, 36] (by decide))
  have Z2721 := (m.lowC 52 0 [53, 54, 48, 60, 36] (by decide))
  have Z2753 := (m.sepC 53 (by decide))
  have Z2754 := (m.upC 53 0 [52, 55, 49] (by decide))
  have Z2755 := (m.upC 53 0 [52, 55, 61] (by decide))
  have Z2756 := (m.upC 53 0 [52, 55, 37] (by decide))
  have Z2758 := (m.upC 53 0 [52, 49, 61] (by decide))
  have Z2759 := (m.upC 53 0 [52, 49, 37] (by decide))
  have Z2761 := (m.upC 53 0 [52, 61, 37] (by decide))
  have Z2764 := (m.upC 53 0 [55, 49, 61] (by decide))
  have Z2765 := (m.upC 53 0 [55, 49, 37] (by decide))
  have Z2767 := (m.upC 53 0 [55, 61, 37] (by decide))
  have Z2770 := (m.upC 53 0 [49, 61, 37] (by decide))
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
  have Z2805 := (m.lowC 53 1 [55, 49, 61, 37, 21] (by decide))
  have Z2806 := (m.sepC 54 (by decide))
  have Z2807 := (m.upC 54 0 [55, 52, 50] (by decide))
  have Z2808 := (m.upC 54 0 [55, 52, 62] (by decide))
  have Z2809 := (m.upC 54 0 [55, 52, 38] (by decide))
  have Z2811 := (m.upC 54 0 [55, 50, 62] (by decide))
  have Z2812 := (m.upC 54 0 [55, 50, 38] (by decide))
  have Z2814 := (m.upC 54 0 [55, 62, 38] (by decide))
  have Z2817 := (m.upC 54 0 [52, 50, 62] (by decide))
  have Z2818 := (m.upC 54 0 [52, 50, 38] (by decide))
  have Z2820 := (m.upC 54 0 [52, 62, 38] (by decide))
  have Z2823 := (m.upC 54 0 [50, 62, 38] (by decide))
  have Z2837 := (m.upC 54 1 [55, 50, 62] (by decide))
  have Z2838 := (m.upC 54 1 [55, 50, 38] (by decide))
  have Z2839 := (m.upC 54 1 [55, 50, 22] (by decide))
  have Z2840 := (m.upC 54 1 [55, 62, 38] (by decide))
  have Z2841 := (m.upC 54 1 [55, 62, 22] (by decide))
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
  have Z2880 := (m.lowC 55 0 [54, 53, 51, 63, 39] (by decide))
  have Z2881 := (m.lowC 55 0 [54, 53, 51, 63, 23] (by decide))
  have Z2882 := (m.lowC 55 0 [54, 53, 51, 39, 23] (by decide))
  have Z2883 := (m.lowC 55 0 [54, 53, 63, 39, 23] (by decide))
  have Z2884 := (m.lowC 55 0 [54, 51, 63, 39, 23] (by decide))
  have Z2885 := (m.lowC 55 0 [53, 51, 63, 39, 23] (by decide))
  have Z2886 := (m.upC 55 1 [54, 53, 51] (by decide))
  have Z2887 := (m.upC 55 1 [54, 53, 63] (by decide))
  have Z2889 := (m.upC 55 1 [54, 53, 23] (by decide))
  have Z2890 := (m.upC 55 1 [54, 51, 63] (by decide))
  have Z2892 := (m.upC 55 1 [54, 51, 23] (by decide))
  have Z2896 := (m.upC 55 1 [53, 51, 63] (by decide))
  have Z2898 := (m.upC 55 1 [53, 51, 23] (by decide))
  have Z2899 := (m.upC 55 1 [53, 63, 39] (by decide))
  have Z2900 := (m.upC 55 1 [53, 63, 23] (by decide))
  have Z2901 := (m.upC 55 1 [53, 39, 23] (by decide))
  have Z2903 := (m.upC 55 1 [51, 63, 23] (by decide))
  have Z2906 := (m.lowC 55 1 [54, 53, 51, 63, 39] (by decide))
  have Z2907 := (m.lowC 55 1 [54, 53, 51, 63, 23] (by decide))
  have Z2908 := (m.lowC 55 1 [54, 53, 51, 39, 23] (by decide))
  have Z2909 := (m.lowC 55 1 [54, 53, 63, 39, 23] (by decide))
  have Z2910 := (m.lowC 55 1 [54, 51, 63, 39, 23] (by decide))
  have Z2911 := (m.lowC 55 1 [53, 51, 63, 39, 23] (by decide))
  have Z2912 := (m.pinC 56 0 (by decide))
  have Z2913 := (m.pinC 56 1 (by decide))
  have Z2919 := (m.upC 56 0 [58, 60] (by decide))
  have Z2921 := (m.upC 56 0 [58, 40] (by decide))
  have Z2924 := (m.upC 56 0 [60, 40] (by decide))
  have Z2929 := (m.lowC 56 0 [57, 58, 60, 48, 40, 24] (by decide))
  have Z2939 := (m.upC 56 1 [60, 48] (by decide))
  have Z2940 := (m.upC 56 1 [60, 40] (by decide))
  have Z2941 := (m.upC 56 1 [60, 24] (by decide))
  have Z2942 := (m.upC 56 1 [48, 40] (by decide))
  have Z2943 := (m.upC 56 1 [48, 24] (by decide))
  have Z2944 := (m.upC 56 1 [40, 24] (by decide))
  have Z2945 := (m.lowC 56 1 [57, 58, 60, 48, 40, 24] (by decide))
  have Z3000 := (m.upC 58 0 [59, 56, 62] (by decide))
  have Z3001 := (m.upC 58 0 [59, 56, 50] (by decide))
  have Z3003 := (m.upC 58 0 [59, 56, 26] (by decide))
  have Z3010 := (m.upC 58 0 [56, 62, 50] (by decide))
  have Z3012 := (m.upC 58 0 [56, 62, 26] (by decide))
  have Z3014 := (m.upC 58 0 [56, 50, 26] (by decide))
  have Z3052 := (m.sepC 59 (by decide))
  have Z3073 := (m.lowC 59 0 [58, 57, 63, 51, 43] (by decide))
  have Z3074 := (m.lowC 59 0 [58, 57, 63, 51, 27] (by decide))
  have Z3075 := (m.lowC 59 0 [58, 57, 63, 43, 27] (by decide))
  have Z3076 := (m.lowC 59 0 [58, 57, 51, 43, 27] (by decide))
  have Z3078 := (m.lowC 59 0 [57, 63, 51, 43, 27] (by decide))
  have Z3095 := (m.upC 59 1 [63, 51, 43] (by decide))
  have Z3096 := (m.upC 59 1 [63, 51, 27] (by decide))
  have Z3098 := (m.upC 59 1 [51, 43, 27] (by decide))
  have Z3099 := (m.lowC 59 1 [58, 57, 63, 51, 43] (by decide))
  have Z3100 := (m.lowC 59 1 [58, 57, 63, 51, 27] (by decide))
  have Z3101 := (m.lowC 59 1 [58, 57, 63, 43, 27] (by decide))
  have Z3102 := (m.lowC 59 1 [58, 57, 51, 43, 27] (by decide))
  have Z3103 := (m.lowC 59 1 [58, 63, 51, 43, 27] (by decide))
  have Z3104 := (m.lowC 59 1 [57, 63, 51, 43, 27] (by decide))
  have Z3105 := (m.sepC 60 (by decide))
  have Z3106 := (m.upC 60 0 [61, 62, 56] (by decide))
  have Z3110 := (m.upC 60 0 [61, 56, 52] (by decide))
  have Z3111 := (m.upC 60 0 [61, 56, 44] (by decide))
  have Z3116 := (m.upC 60 0 [62, 56, 52] (by decide))
  have Z3117 := (m.upC 60 0 [62, 56, 44] (by decide))
  have Z3122 := (m.upC 60 0 [56, 52, 44] (by decide))
  have Z3132 := (m.upC 60 1 [61, 62, 56] (by decide))
  have Z3137 := (m.upC 60 1 [61, 56, 44] (by decide))
  have Z3138 := (m.upC 60 1 [61, 56, 28] (by decide))
  have Z3143 := (m.upC 60 1 [62, 56, 44] (by decide))
  have Z3144 := (m.upC 60 1 [62, 56, 28] (by decide))
  have Z3150 := (m.upC 60 1 [56, 44, 28] (by decide))
  have Z3155 := (m.lowC 60 1 [61, 62, 52, 44, 28] (by decide))
  have Z3158 := (m.sepC 61 (by decide))
  have Z3178 := (m.upC 61 0 [53, 45, 29] (by decide))
  have Z3179 := (m.lowC 61 0 [60, 63, 57, 53, 45] (by decide))
  have Z3180 := (m.lowC 61 0 [60, 63, 57, 53, 29] (by decide))
  have Z3181 := (m.lowC 61 0 [60, 63, 57, 45, 29] (by decide))
  have Z3184 := (m.lowC 61 0 [63, 57, 53, 45, 29] (by decide))
  have Z3186 := (m.upC 61 1 [60, 63, 53] (by decide))
  have Z3187 := (m.upC 61 1 [60, 63, 45] (by decide))
  have Z3188 := (m.upC 61 1 [60, 63, 29] (by decide))
  have Z3192 := (m.upC 61 1 [60, 53, 45] (by decide))
  have Z3194 := (m.upC 61 1 [60, 45, 29] (by decide))
  have Z3198 := (m.upC 61 1 [63, 53, 45] (by decide))
  have Z3199 := (m.upC 61 1 [63, 53, 29] (by decide))
  have Z3200 := (m.upC 61 1 [63, 45, 29] (by decide))
  have Z3204 := (m.upC 61 1 [53, 45, 29] (by decide))
  have Z3205 := (m.lowC 61 1 [60, 63, 57, 53, 45] (by decide))
  have Z3206 := (m.lowC 61 1 [60, 63, 57, 53, 29] (by decide))
  have Z3207 := (m.lowC 61 1 [60, 63, 57, 45, 29] (by decide))
  have Z3209 := (m.lowC 61 1 [60, 57, 53, 45, 29] (by decide))
  have Z3210 := (m.lowC 61 1 [63, 57, 53, 45, 29] (by decide))
  have Z3211 := (m.sepC 62 (by decide))
  have Z3231 := (m.upC 62 0 [54, 46, 30] (by decide))
  have Z3232 := (m.lowC 62 0 [63, 60, 58, 54, 46] (by decide))
  have Z3233 := (m.lowC 62 0 [63, 60, 58, 54, 30] (by decide))
  have Z3234 := (m.lowC 62 0 [63, 60, 58, 46, 30] (by decide))
  have Z3235 := (m.lowC 62 0 [63, 60, 54, 46, 30] (by decide))
  have Z3236 := (m.lowC 62 0 [63, 58, 54, 46, 30] (by decide))
  have Z3237 := (m.lowC 62 0 [60, 58, 54, 46, 30] (by decide))
  have Z3239 := (m.upC 62 1 [63, 60, 54] (by decide))
  have Z3240 := (m.upC 62 1 [63, 60, 46] (by decide))
  have Z3241 := (m.upC 62 1 [63, 60, 30] (by decide))
  have Z3245 := (m.upC 62 1 [63, 54, 46] (by decide))
  have Z3246 := (m.upC 62 1 [63, 54, 30] (by decide))
  have Z3247 := (m.upC 62 1 [63, 46, 30] (by decide))
  have Z3251 := (m.upC 62 1 [60, 54, 46] (by decide))
  have Z3252 := (m.upC 62 1 [60, 54, 30] (by decide))
  have Z3253 := (m.upC 62 1 [60, 46, 30] (by decide))
  have Z3257 := (m.upC 62 1 [54, 46, 30] (by decide))
  have Z3258 := (m.lowC 62 1 [63, 60, 58, 54, 46] (by decide))
  have Z3259 := (m.lowC 62 1 [63, 60, 58, 54, 30] (by decide))
  have Z3260 := (m.lowC 62 1 [63, 60, 58, 46, 30] (by decide))
  have Z3262 := (m.lowC 62 1 [63, 58, 54, 46, 30] (by decide))
  have Z3263 := (m.lowC 62 1 [60, 58, 54, 46, 30] (by decide))
  have Z3291 := (m.upC 63 1 [62, 61, 59] (by decide))
  have Z3292 := (m.upC 63 1 [62, 61, 55] (by decide))
  have Z3294 := (m.upC 63 1 [62, 61, 31] (by decide))
  have Z3295 := (m.upC 63 1 [62, 59, 55] (by decide))
  have Z3297 := (m.upC 63 1 [62, 59, 31] (by decide))
  have Z3299 := (m.upC 63 1 [62, 55, 31] (by decide))
  have Z3301 := (m.upC 63 1 [61, 59, 55] (by decide))
  have Z3303 := (m.upC 63 1 [61, 59, 31] (by decide))
  have Z3305 := (m.upC 63 1 [61, 55, 31] (by decide))
  have Z3308 := (m.upC 63 1 [59, 55, 31] (by decide))
  have Z3311 := (m.lowC 63 1 [62, 61, 59, 55, 47] (by decide))
  have Z3320 := (m.conC 1 (by decide))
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
  have Z3425 := (m.bitC 10 2 (by decide))
  have Z3430 := (m.bitC 10 5 (by decide))
  have Z3433 := (m.bitC 11 1 (by decide))
  have Z3434 := (m.bitC 11 2 (by decide))
  have Z3436 := (m.bitC 11 3 (by decide))
  have Z3437 := (m.bitC 11 4 (by decide))
  have Z3439 := (m.bitC 11 5 (by decide))
  have Z3441 := (m.bitC 12 0 (by decide))
  have Z3443 := (m.bitC 12 1 (by decide))
  have Z3469 := (m.bitC 15 0 (by decide))
  have Z3470 := (m.bitC 15 1 (by decide))
  have Z3472 := (m.bitC 15 3 (by decide))
  have Z3473 := (m.bitC 15 4 (by decide))
  have Z3508 := (m.bitC 19 0 (by decide))
  have Z3509 := (m.bitC 19 1 (by decide))
  have Z3510 := (m.bitC 19 2 (by decide))
  have Z3512 := (m.bitC 19 3 (by decide))
  have Z3514 := (m.bitC 19 4 (by decide))
  have Z3515 := (m.bitC 19 5 (by decide))
  have Z3545 := (m.bitC 23 0 (by decide))
  have Z3546 := (m.bitC 23 1 (by decide))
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
  have Z3579 := (m.bitC 26 5 (by decide))
  have Z3598 := (m.bitC 29 0 (by decide))
  have Z3602 := (m.bitC 29 3 (by decide))
  have Z3603 := (m.bitC 29 4 (by decide))
  have Z3606 := (m.bitC 30 0 (by decide))
  have Z3608 := (m.bitC 30 1 (by decide))
  have Z3610 := (m.bitC 30 3 (by decide))
  have Z3611 := (m.bitC 30 4 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3620 := (m.conC 11 (by decide))
  have Z3632 := (m.bitC 33 0 (by decide))
  have Z3633 := (m.bitC 33 1 (by decide))
  have Z3635 := (m.bitC 33 2 (by decide))
  have Z3641 := (m.bitC 33 5 (by decide))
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
  have Z3670 := (m.bitC 36 5 (by decide))
  have Z3689 := (m.bitC 39 0 (by decide))
  have Z3696 := (m.bitC 39 5 (by decide))
  have Z3699 := (m.bitC 40 1 (by decide))
  have Z3701 := (m.bitC 40 2 (by decide))
  have Z3703 := (m.bitC 40 3 (by decide))
  have Z3706 := (m.bitC 40 5 (by decide))
  have Z3707 := (m.bitC 41 0 (by decide))
  have Z3708 := (m.bitC 41 1 (by decide))
  have Z3710 := (m.bitC 41 2 (by decide))
  have Z3712 := (m.bitC 41 3 (by decide))
  have Z3713 := (m.bitC 41 4 (by decide))
  have Z3715 := (m.bitC 41 5 (by decide))
  have Z3733 := (m.bitC 44 0 (by decide))
  have Z3735 := (m.bitC 44 1 (by decide))
  have Z3749 := (m.bitC 45 5 (by decide))
  have Z3754 := (m.bitC 46 3 (by decide))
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
  have Z3783 := (m.bitC 49 5 (by decide))
  have Z3784 := (m.bitC 50 0 (by decide))
  have Z3786 := (m.bitC 50 1 (by decide))
  have Z3787 := (m.bitC 50 2 (by decide))
  have Z3789 := (m.bitC 50 3 (by decide))
  have Z3792 := (m.bitC 50 5 (by decide))
  have Z3801 := (m.bitC 52 0 (by decide))
  have Z3803 := (m.bitC 52 1 (by decide))
  have Z3805 := (m.bitC 52 2 (by decide))
  have Z3806 := (m.bitC 52 3 (by decide))
  have Z3817 := (m.bitC 53 5 (by decide))
  have Z3823 := (m.conC 3 (by decide))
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
  have Z3854 := (m.conC 2 (by decide))
  have Z3858 := (m.bitC 59 0 (by decide))
  have Z3859 := (m.bitC 59 1 (by decide))
  have Z3860 := (m.bitC 59 2 (by decide))
  have Z3861 := (m.conC 8 (by decide))
  have Z3862 := (m.bitC 59 3 (by decide))
  have Z3863 := (m.bitC 59 4 (by decide))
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
  have Z3893 := (m.unitC 4 0 (by decide))
  have Z3894 := (m.unitC 4 1 (by decide))
  have Z3898 := (m.pairC 1 1 2 1 (by decide))
  have Z3901 := (m.pairC 1 1 7 0 (by decide))
  have Z3902 := (m.pairC 1 1 7 1 (by decide))
  have Z3904 := (m.pairC 1 1 11 0 (by decide))
  have Z3906 := (m.pairC 1 1 19 0 (by decide))
  have Z3908 := (m.pairC 1 1 25 0 (by decide))
  have Z3910 := (m.pairC 1 1 26 0 (by decide))
  have Z3912 := (m.pairC 1 1 28 0 (by decide))
  have Z3916 := (m.pairC 1 1 35 0 (by decide))
  have Z3918 := (m.pairC 1 1 41 0 (by decide))
  have Z3922 := (m.pairC 1 1 44 0 (by decide))
  have Z3926 := (m.pairC 1 1 49 0 (by decide))
  have Z3928 := (m.pairC 1 1 50 0 (by decide))
  have Z3932 := (m.pairC 1 1 55 0 (by decide))
  have Z3934 := (m.pairC 1 1 59 0 (by decide))
  have Z3936 := (m.pairC 1 1 61 0 (by decide))
  have Z3938 := (m.pairC 1 1 62 0 (by decide))
  have Z3941 := (m.pairC 2 1 7 0 (by decide))
  have Z3942 := (m.pairC 2 1 7 1 (by decide))
  have Z3944 := (m.pairC 2 1 11 0 (by decide))
  have Z3946 := (m.pairC 2 1 19 0 (by decide))
  have Z3948 := (m.pairC 2 1 25 0 (by decide))
  have Z3950 := (m.pairC 2 1 26 0 (by decide))
  have Z3952 := (m.pairC 2 1 28 0 (by decide))
  have Z3956 := (m.pairC 2 1 35 0 (by decide))
  have Z3958 := (m.pairC 2 1 41 0 (by decide))
  have Z3962 := (m.pairC 2 1 44 0 (by decide))
  have Z3966 := (m.pairC 2 1 49 0 (by decide))
  have Z3968 := (m.pairC 2 1 50 0 (by decide))
  have Z3972 := (m.pairC 2 1 55 0 (by decide))
  have Z3974 := (m.pairC 2 1 59 0 (by decide))
  have Z3976 := (m.pairC 2 1 61 0 (by decide))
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
  have Z3991 := (m.pairC 7 0 35 0 (by decide))
  have Z3992 := (m.pairC 7 1 35 0 (by decide))
  have Z3993 := (m.pairC 7 0 41 0 (by decide))
  have Z3994 := (m.pairC 7 1 41 0 (by decide))
  have Z3997 := (m.pairC 7 0 44 0 (by decide))
  have Z3998 := (m.pairC 7 1 44 0 (by decide))
  have Z4001 := (m.pairC 7 0 49 0 (by decide))
  have Z4002 := (m.pairC 7 1 49 0 (by decide))
  have Z4003 := (m.pairC 7 0 50 0 (by decide))
  have Z4004 := (m.pairC 7 1 50 0 (by decide))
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
  have Z4020 := (m.pairC 11 0 35 0 (by decide))
  have Z4021 := (m.pairC 11 0 41 0 (by decide))
  have Z4023 := (m.pairC 11 0 44 0 (by decide))
  have Z4025 := (m.pairC 11 0 49 0 (by decide))
  have Z4026 := (m.pairC 11 0 50 0 (by decide))
  have Z4028 := (m.pairC 11 0 55 0 (by decide))
  have Z4029 := (m.pairC 11 0 59 0 (by decide))
  have Z4030 := (m.pairC 11 0 61 0 (by decide))
  have Z4031 := (m.pairC 11 0 62 0 (by decide))
  have Z4032 := (m.pairC 19 0 25 0 (by decide))
  have Z4033 := (m.pairC 19 0 26 0 (by decide))
  have Z4034 := (m.pairC 19 0 28 0 (by decide))
  have Z4036 := (m.pairC 19 0 35 0 (by decide))
  have Z4037 := (m.pairC 19 0 41 0 (by decide))
  have Z4039 := (m.pairC 19 0 44 0 (by decide))
  have Z4041 := (m.pairC 19 0 49 0 (by decide))
  have Z4042 := (m.pairC 19 0 50 0 (by decide))
  have Z4044 := (m.pairC 19 0 55 0 (by decide))
  have Z4045 := (m.pairC 19 0 59 0 (by decide))
  have Z4046 := (m.pairC 19 0 61 0 (by decide))
  have Z4047 := (m.pairC 19 0 62 0 (by decide))
  have Z4048 := (m.pairC 25 0 26 0 (by decide))
  have Z4049 := (m.pairC 25 0 28 0 (by decide))
  have Z4051 := (m.pairC 25 0 35 0 (by decide))
  have Z4052 := (m.pairC 25 0 41 0 (by decide))
  have Z4054 := (m.pairC 25 0 44 0 (by decide))
  have Z4056 := (m.pairC 25 0 49 0 (by decide))
  have Z4057 := (m.pairC 25 0 50 0 (by decide))
  have Z4059 := (m.pairC 25 0 55 0 (by decide))
  have Z4060 := (m.pairC 25 0 59 0 (by decide))
  have Z4061 := (m.pairC 25 0 61 0 (by decide))
  have Z4062 := (m.pairC 25 0 62 0 (by decide))
  have Z4063 := (m.pairC 26 0 28 0 (by decide))
  have Z4065 := (m.pairC 26 0 35 0 (by decide))
  have Z4066 := (m.pairC 26 0 41 0 (by decide))
  have Z4068 := (m.pairC 26 0 44 0 (by decide))
  have Z4070 := (m.pairC 26 0 49 0 (by decide))
  have Z4071 := (m.pairC 26 0 50 0 (by decide))
  have Z4073 := (m.pairC 26 0 55 0 (by decide))
  have Z4074 := (m.pairC 26 0 59 0 (by decide))
  have Z4075 := (m.pairC 26 0 61 0 (by decide))
  have Z4076 := (m.pairC 26 0 62 0 (by decide))
  have Z4078 := (m.pairC 28 0 35 0 (by decide))
  have Z4079 := (m.pairC 28 0 41 0 (by decide))
  have Z4081 := (m.pairC 28 0 44 0 (by decide))
  have Z4083 := (m.pairC 28 0 49 0 (by decide))
  have Z4084 := (m.pairC 28 0 50 0 (by decide))
  have Z4086 := (m.pairC 28 0 55 0 (by decide))
  have Z4087 := (m.pairC 28 0 59 0 (by decide))
  have Z4088 := (m.pairC 28 0 61 0 (by decide))
  have Z4089 := (m.pairC 28 0 62 0 (by decide))
  have Z4102 := (m.pairC 35 0 41 0 (by decide))
  have Z4104 := (m.pairC 35 0 44 0 (by decide))
  have Z4106 := (m.pairC 35 0 49 0 (by decide))
  have Z4107 := (m.pairC 35 0 50 0 (by decide))
  have Z4109 := (m.pairC 35 0 55 0 (by decide))
  have Z4110 := (m.pairC 35 0 59 0 (by decide))
  have Z4111 := (m.pairC 35 0 61 0 (by decide))
  have Z4112 := (m.pairC 35 0 62 0 (by decide))
  have Z4114 := (m.pairC 41 0 44 0 (by decide))
  have Z4116 := (m.pairC 41 0 49 0 (by decide))
  have Z4117 := (m.pairC 41 0 50 0 (by decide))
  have Z4119 := (m.pairC 41 0 55 0 (by decide))
  have Z4120 := (m.pairC 41 0 59 0 (by decide))
  have Z4121 := (m.pairC 41 0 61 0 (by decide))
  have Z4122 := (m.pairC 41 0 62 0 (by decide))
  have Z4133 := (m.pairC 44 0 49 0 (by decide))
  have Z4134 := (m.pairC 44 0 50 0 (by decide))
  have Z4136 := (m.pairC 44 0 55 0 (by decide))
  have Z4137 := (m.pairC 44 0 59 0 (by decide))
  have Z4138 := (m.pairC 44 0 61 0 (by decide))
  have Z4139 := (m.pairC 44 0 62 0 (by decide))
  have Z4147 := (m.pairC 49 0 50 0 (by decide))
  have Z4149 := (m.pairC 49 0 55 0 (by decide))
  have Z4150 := (m.pairC 49 0 59 0 (by decide))
  have Z4151 := (m.pairC 49 0 61 0 (by decide))
  have Z4152 := (m.pairC 49 0 62 0 (by decide))
  have Z4154 := (m.pairC 50 0 55 0 (by decide))
  have Z4155 := (m.pairC 50 0 59 0 (by decide))
  have Z4156 := (m.pairC 50 0 61 0 (by decide))
  have Z4157 := (m.pairC 50 0 62 0 (by decide))
  have Z4162 := (m.pairC 55 0 59 0 (by decide))
  have Z4163 := (m.pairC 55 0 61 0 (by decide))
  have Z4164 := (m.pairC 55 0 62 0 (by decide))
  have Z4165 := (m.pairC 59 0 61 0 (by decide))
  have Z4166 := (m.pairC 59 0 62 0 (by decide))
  have Z4167 := (m.pairC 61 0 62 0 (by decide))
  intro h17 h21 h48 h52 h53 h58 h64 h96 h100 h107 h112 h122 h123
  have u17 := posOk (f:=f) (i:=17) ((cell (p:=z) (x:=16) (s:=0) (by decide) (by decide)).mpr h17)
  have u21 := posOk (f:=f) (i:=21) ((cell (p:=z) (x:=20) (s:=0) (by decide) (by decide)).mpr h21)
  have u48 := posOk (f:=f) (i:=48) ((cell (p:=z) (x:=47) (s:=0) (by decide) (by decide)).mpr h48)
  have u52 := negOk (f:=f) (i:=52) (fun eq => h52 ((cell (p:=z) (x:=51) (s:=0) (by decide) (by decide)).mp eq))
  have u53 := posOk (f:=f) (i:=53) ((cell (p:=z) (x:=52) (s:=0) (by decide) (by decide)).mpr h53)
  have u58 := negOk (f:=f) (i:=58) (fun eq => h58 ((cell (p:=z) (x:=57) (s:=0) (by decide) (by decide)).mp eq))
  have u64 := negOk (f:=f) (i:=64) (fun eq => h64 ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mp eq))
  have u96 := posOk (f:=f) (i:=96) ((cell (p:=z) (x:=31) (s:=1) (by decide) (by decide)).mpr h96)
  have u100 := negOk (f:=f) (i:=100) (fun eq => h100 ((cell (p:=z) (x:=35) (s:=1) (by decide) (by decide)).mp eq))
  have u107 := posOk (f:=f) (i:=107) ((cell (p:=z) (x:=42) (s:=1) (by decide) (by decide)).mpr h107)
  have u112 := negOk (f:=f) (i:=112) (fun eq => h112 ((cell (p:=z) (x:=47) (s:=1) (by decide) (by decide)).mp eq))
  have u122 := negOk (f:=f) (i:=122) (fun eq => h122 ((cell (p:=z) (x:=57) (s:=1) (by decide) (by decide)).mp eq))
  have u123 := negOk (f:=f) (i:=123) (fun eq => h123 ((cell (p:=z) (x:=58) (s:=1) (by decide) (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u2 := (R u17 (R u1 Z6 1) 17)
  have u3 := (R u17 (R u1 Z10 1) 17)
  have u9 := (R u17 (R u1 Z15 1) 17)
  have u33 := (R u17 (R u1 Z17 1) 17)
  have u6 := Z247
  have u70 := Z248
  have u7 := Z281
  have u71 := Z282
  have u81 := (R u17 Z792 17)
  have u18 := (R u21 (R u17 (R u1 Z798 1) 17) 21)
  have u19 := (R u21 (R u17 (R u1 Z804 1) 17) 21)
  have u25 := (R u21 (R u17 (R u1 Z809 1) 17) 21)
  have u49 := (R u21 (R u17 (R u1 Z811 1) 17) 21)
  have u85 := (R u21 Z1004 21)
  have u22 := (R u53 (R u21 (R u17 Z1011 17) 21) 53)
  have u23 := (R u53 (R u21 (R u17 Z1017 17) 21) 53)
  have u29 := (R u53 (R u21 (R u17 Z1022 17) 21) 53)
  have u32 := (R u96 Z1587 96)
  have u43 := (R u107 Z2170 107)
  have u117 := (R u53 Z2700 53)
  have u57 := Z2912
  have u121 := Z2913
  have u5 := Z3893
  have u69 := Z3894
  have good : Claims4 f s2477710 := ⟨⟨⟨⟨⟨⟨(R u65 Z21 65),Z3806,(R u65 Z21 65),(R u65 Z21 65)⟩,Z1196,(R u71 Z2004 71),Z2839⟩,⟨⟨(R u65 Z411 65),Z3966,(R u65 Z411 65),(R u65 Z411 65)⟩,(R u96 Z1402 96),Z2237,(R (R Z3101 u122 122) u123 123)⟩,⟨⟨Z577,Z4056,Z577,Z577⟩,(R u96 Z1567 96),Z2382,Z3295⟩,⟨(R Z787 u112 112),Z1784,Z2632,Z3577⟩⟩,⟨⟨⟨(R (R Z162 u2 2) u3 3),Z3858,(R (R Z162 u2 2) u3 3),(R (R Z162 u2 2) u3 3)⟩,(R (R (R Z1291 u18 18) u25 25) u58 58),(R u57 Z2070 57),(R Z2883 u64 64)⟩,⟨⟨Z460,(R Z3991 u100 100),Z460,Z460⟩,(R u96 Z1418 96),Z2299,(R u121 Z3150 121)⟩,⟨⟨(R Z628 u69 69),(R (R Z4078 u29 29) u100 100),(R Z628 u69 69),(R Z628 u69 69)⟩,(R u96 Z1619 96),(R u48 Z2436 48),Z3351⟩,⟨Z949,(R u53 Z1866 53),Z2686,Z3645⟩⟩,⟨⟨⟨(R u70 Z278 70),Z3881,(R u70 Z278 70),(R u70 Z278 70)⟩,(R Z1319 u122 122),(R Z2140 u58 58),Z2908⟩,⟨⟨(R u107 Z510 107),Z4013,(R u107 Z510 107),(R u107 Z510 107)⟩,Z1500,Z2327,Z3204⟩,⟨⟨(R u70 Z673 70),(R Z4112 u100 100),(R u70 Z673 70),(R u70 Z673 70)⟩,(R u96 Z1638 96),(R (R (R Z2562 u49 49) u52 52) u58 58),Z3425⟩,⟨Z989,(R u6 Z1924 6),(R u53 Z2761 53),Z3706⟩⟩,⟨⟨⟨(R u71 (R Z314 u69 69) 71),Z3926,(R u71 (R Z314 u69 69) 71),(R u71 (R Z314 u69 69) 71)⟩,(R Z1370 u123 123),(R u107 Z2200 107),(R u57 Z3001 57)⟩,⟨⟨Z555,Z4033,Z555,Z555⟩,(R u96 Z1522 96),(R u48 Z2345 48),Z3241⟩,⟨⟨(R u71 Z720 71),Z4150,(R u71 Z720 71),(R u71 Z720 71)⟩,(R (R Z1715 u2 2) u33 33),(R Z2589 u122 122),Z3512⟩,⟨(R u70 Z1103 70),(R u7 Z1968 7),(R Z2803 u117 117),Z3762⟩⟩⟩,⟨⟨⟨⟨(R u65 Z32 65),Z3827,(R u65 Z32 65),(R u65 Z32 65)⟩,(R u96 Z1204 96),(R u48 Z2016 48),Z2850⟩,⟨⟨Z433,Z3976,Z433,Z433⟩,(R u96 Z1406 96),(R u48 Z2241 48),Z3105⟩,⟨⟨Z584,Z4061,Z584,Z584⟩,Z1572,(R u48 Z2390 48),(R u96 Z3303 96)⟩,⟨Z889,Z1800,(R Z2641 u123 123),Z3603⟩⟩,⟨⟨⟨(R Z190 u100 100),Z3862,(R Z190 u100 100),(R Z190 u100 100)⟩,(R (R Z1295 u18 18) u58 58),(R u121 Z2098 121),Z2887⟩,⟨⟨Z469,Z3997,Z469,Z469⟩,Z1425,Z2305,(R (R Z3179 u58 58) u64 64)⟩,⟨⟨(R u6 Z641 6),(R Z4084 u29 29),(R u6 Z641 6),(R u6 Z641 6)⟩,(R u96 Z1623 96),(R u48 Z2446 48),Z3373⟩,⟨(R (R (R Z974 u18 18) u19 19) u52 52),Z1883,(R Z2696 u100 100),Z3654⟩⟩,⟨⟨⟨(R u7 Z287 7),Z3885,(R u7 Z287 7),(R u7 Z287 7)⟩,(R (R Z1344 u19 19) u25 25),Z2148,(R u57 Z2919 57)⟩,⟨⟨Z521,Z4017,Z521,Z521⟩,(R u96 Z1508 96),(R u48 Z2331 48),(R Z3209 u122 122)⟩,⟨⟨(R u70 Z679 70),Z4119,(R u70 Z679 70),(R u70 Z679 70)⟩,(R u65 Z1675 65),(R (R (R Z2566 u18 18) u49 49) u58 58),Z3436⟩,⟨Z995,(R u70 Z1940 70),Z2770,Z3712⟩⟩,⟨⟨⟨(R u7 (R u6 Z318 6) 7),Z3936,(R u7 (R u6 Z318 6) 7),(R u7 (R u6 Z318 6) 7)⟩,(R Z1374 u123 123),(R u107 Z2211 107),(R u57 Z3014 57)⟩,⟨⟨Z560,Z4039,Z560,Z560⟩,Z1532,Z2360,Z3251⟩,⟨⟨(R u71 Z727 71),Z4155,(R u71 Z727 71),(R u71 Z727 71)⟩,Z1727,Z2594,Z3546⟩,⟨(R u71 Z1146 71),(R u7 Z1976 7),(R u53 Z2807 53),Z3778⟩⟩⟩,⟨⟨⟨⟨(R u70 (R u65 Z67 65) 70),Z3831,(R u70 (R u65 Z67 65) 70),(R u70 (R u65 Z67 65) 70)⟩,(R u121 Z1249 121),Z2023,(R Z2856 u117 117)⟩,⟨⟨(R (R Z443 u2 2) u9 9),Z3981,(R (R Z443 u2 2) u9 9),(R (R Z443 u2 2) u9 9)⟩,Z1410,(R u107 Z2253 107),(R u57 (R u53 Z3116 53) 57)⟩,⟨⟨Z612,Z4066,Z612,Z612⟩,Z1578,(R u107 Z2419 107),Z3320⟩,⟨(R Z896 u81 81),Z1810,(R Z2646 u123 123),Z3611⟩⟩,⟨⟨⟨(R (R u6 (R (R Z264 u2 2) u5 5) 6) u22 22),Z3873,(R (R u6 (R (R Z264 u2 2) u5 5) 6) u22 22),(R (R u6 (R (R Z264 u2 2) u5 5) 6) u22 22)⟩,Z1301,(R u121 (R u107 Z2106 107) 121),Z2896⟩,⟨⟨Z474,Z4003,Z474,Z474⟩,Z1470,Z2311,Z3186⟩,⟨⟨(R u6 Z650 6),(R Z4089 u29 29),(R u6 Z650 6),(R u6 Z650 6)⟩,(R u96 Z1629 96),(R (R u48 Z2459 48) u64 64),Z3380⟩,⟨Z978,(R (R Z1903 u69 69) u117 117),(R u53 Z2703 53),Z3661⟩⟩,⟨⟨⟨(R u71 Z302 71),Z3904,(R u71 Z302 71),(R u71 Z302 71)⟩,Z1351,Z2158,(R u121 Z2939 121)⟩,⟨⟨Z538,Z4023,Z538,Z538⟩,Z1512,Z2335,(R Z3232 u64 64)⟩,⟨⟨(R u7 Z694 7),Z4133,(R u7 Z694 7),(R u7 Z694 7)⟩,(R u65 Z1684 65),Z2573,Z3443⟩,⟨Z1001,(R u70 Z1947 70),Z2792,Z3735⟩⟩,⟨⟨⟨(R u71 (R u70 Z344 70) 71),Z3944,(R u71 (R u70 Z344 70) 71),(R u71 (R u70 Z344 70) 71)⟩,Z1379,(R (R u107 Z2219 107) u123 123),(R (R Z3075 u58 58) u64 64)⟩,⟨⟨Z565,Z4045,Z565,Z565⟩,(R (R Z1557 u29 29) u32 32),Z2365,(R Z3258 u123 123)⟩,⟨⟨Z735,Z4163,Z735,Z735⟩,(R Z1743 u100 100),(R (R Z2619 u19 19) u52 52),Z3564⟩,⟨(R Z1158 u85 85),(R u71 Z1991 71),Z2812,Z3784⟩⟩⟩,⟨⟨⟨⟨(R u71 (R u65 Z126 65) 71),Z3837,(R u71 (R u65 Z126 65) 71),(R u71 (R u65 Z126 65) 71)⟩,(R u121 Z1261 121),Z2040,Z2862⟩,⟨⟨Z453,Z3985,Z453,Z453⟩,(R u96 Z1414 96),Z2276,(R u121 Z3137 121)⟩,⟨⟨Z619,Z4073,Z619,Z619⟩,(R u96 Z1615 96),Z2424,Z3335⟩,⟨Z942,(R Z1824 u52 52),Z2678,Z3633⟩⟩,⟨⟨⟨(R u70 Z274 70),Z3877,(R u70 Z274 70),(R u70 Z274 70)⟩,Z1312,Z2121,Z2901⟩,⟨⟨Z503,Z4009,Z503,Z503⟩,(R Z1478 u85 85),Z2323,Z3194⟩,⟨⟨(R u70 Z664 70),(R Z4107 u100 100),(R u70 Z664 70),(R u70 Z664 70)⟩,(R u96 Z1634 96),(R u121 Z2522 121),Z3386⟩,⟨Z984,(R u6 Z1918 6),(R u53 Z2755 53),Z3696⟩⟩,⟨⟨⟨(R u71 Z310 71),(R Z3912 u29 29),(R u71 Z310 71),(R u71 Z310 71)⟩,Z1359,(R Z2166 u122 122),(R u121 Z2943 121)⟩,⟨⟨Z551,Z4029,Z551,Z551⟩,Z1517,(R u48 Z2340 48),(R Z3236 u64 64)⟩,⟨⟨(R u7 Z704 7),Z4138,(R u7 Z704 7),(R u7 Z704 7)⟩,Z1704,Z2580,Z3473⟩,⟨(R u70 Z1097 70),Z1952,Z2797,Z3758⟩⟩,⟨⟨⟨(R u65 Z402 65),(R Z3952 u29 29),(R u65 Z402 65),(R u65 Z402 65)⟩,Z1389,Z2223,Z3096⟩,⟨⟨Z571,(R Z4049 u29 29),Z571,Z571⟩,(R u96 Z1563 96),(R Z2377 u112 112),(R Z3263 u123 123)⟩,⟨⟨(R Z760 u32 32),Z4167,(R Z760 u32 32),(R Z760 u32 32)⟩,Z1752,Z2624,Z3570⟩,⟨Z1190,(R u71 Z1999 71),(R u53 Z2820 53),Z3792⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u65 Z23 65),Z3817,(R u65 Z23 65),(R u65 Z23 65)⟩,(R u96 Z1198 96),Z2005,Z2840⟩,⟨⟨(R u65 Z412 65),Z3968,(R u65 Z412 65),(R u65 Z412 65)⟩,Z1403,Z2238,(R (R Z3102 u122 122) u123 123)⟩,⟨⟨Z578,Z4057,Z578,Z578⟩,(R u96 Z1569 96),(R u48 Z2384 48),(R u96 Z3297 96)⟩,⟨Z882,(R u107 Z1786 107),Z2633,Z3579⟩⟩,⟨⟨⟨(R (R Z163 u2 2) u3 3),Z3859,(R (R Z163 u2 2) u3 3),(R (R Z163 u2 2) u3 3)⟩,(R (R Z1292 u25 25) u58 58),(R (R (R Z2086 u9 9) u33 33) u43 43),(R (R Z2884 u52 52) u64 64)⟩,⟨⟨Z463,(R Z3992 u100 100),Z463,Z463⟩,(R u96 Z1419 96),Z2300,(R Z3155 u117 117)⟩,⟨⟨(R Z630 u69 69),(R Z4079 u29 29),(R Z630 u69 69),(R Z630 u69 69)⟩,(R u96 Z1620 96),(R u48 Z2439 48),Z3352⟩,⟨(R Z950 u81 81),(R (R Z1874 u5 5) u33 33),Z2688,Z3651⟩⟩,⟨⟨⟨(R u70 Z279 70),Z3882,(R u70 Z279 70),(R u70 Z279 70)⟩,(R Z1320 u122 122),(R Z2141 u58 58),Z2909⟩,⟨⟨(R u107 Z513 107),Z4014,(R u107 Z513 107),(R u107 Z513 107)⟩,(R (R (R Z1502 u22 22) u29 29) u32 32),Z2328,(R Z3205 u122 122)⟩,⟨⟨(R u70 Z674 70),Z4114,(R u70 Z674 70),(R u70 Z674 70)⟩,(R u96 Z1639 96),(R (R (R (R Z2563 u18 18) u49 49) u52 52) u58 58),Z3430⟩,⟨Z990,(R u6 Z1925 6),Z2764,Z3707⟩⟩,⟨⟨⟨Z315,Z3928,Z315,Z315⟩,(R Z1371 u123 123),(R u107 Z2201 107),(R u57 Z3003 57)⟩,⟨⟨Z556,(R Z4034 u29 29),Z556,Z556⟩,(R u96 Z1523 96),Z2346,Z3245⟩,⟨⟨(R u71 Z721 71),Z4151,(R u71 Z721 71),(R u71 Z721 71)⟩,(R (R Z1718 u2 2) u33 33),(R Z2591 u122 122),Z3514⟩,⟨(R Z1105 u85 85),(R u7 Z1971 7),(R Z2804 u117 117),Z3763⟩⟩⟩,⟨⟨⟨⟨(R (R (R u65 Z34 65) u69 69) u81 81),Z3828,(R (R (R u65 Z34 65) u69 69) u81 81),(R (R (R u65 Z34 65) u69 69) u81 81)⟩,(R u96 Z1207 96),Z2017,(R Z2853 u117 117)⟩,⟨⟨Z434,Z3978,Z434,Z434⟩,(R u96 Z1407 96),(R u48 Z2242 48),(R u57 Z3106 57)⟩,⟨⟨(R (R (R Z601 u5 5) u9 9) u29 29),Z4062,(R (R (R Z601 u5 5) u9 9) u29 29),(R (R (R Z601 u5 5) u9 9) u29 29)⟩,Z1573,(R u48 Z2392 48),(R u96 Z3305 96)⟩,⟨(R Z892 u81 81),Z1801,(R Z2642 u123 123),Z3606⟩⟩,⟨⟨⟨(R u6 Z255 6),Z3863,(R u6 Z255 6),(R u6 Z255 6)⟩,Z1296,(R u121 Z2100 121),Z2889⟩,⟨⟨Z471,Z3998,Z471,Z471⟩,Z1457,Z2306,(R (R Z3180 u58 58) u64 64)⟩,⟨⟨(R u6 Z644 6),(R Z4086 u29 29),(R u6 Z644 6),(R u6 Z644 6)⟩,(R u96 Z1624 96),(R u48 Z2448 48),Z3375⟩,⟨(R (R (R Z975 u18 18) u19 19) u52 52),Z1889,(R Z2697 u100 100),Z3656⟩⟩,⟨⟨⟨(R u7 Z296 7),Z3898,(R u7 Z296 7),(R u7 Z296 7)⟩,(R Z1345 u25 25),Z2152,(R u57 Z2921 57)⟩,⟨⟨Z527,(R Z4018 u29 29),Z527,Z527⟩,(R u96 Z1509 96),(R u48 Z2332 48),(R Z3210 u122 122)⟩,⟨⟨Z682,Z4120,Z682,Z682⟩,(R u65 Z1676 65),Z2568,Z3437⟩,⟨Z998,(R u70 Z1941 70),(R Z2779 u22 22),Z3713⟩⟩,⟨⟨⟨(R u7 (R u6 Z319 6) 7),Z3938,(R u7 (R u6 Z319 6) 7),(R u7 (R u6 Z319 6) 7)⟩,Z1375,(R u107 Z2214 107),Z3052⟩,⟨⟨Z562,Z4041,Z562,Z562⟩,Z1534,Z2361,Z3252⟩,⟨⟨(R u71 Z729 71),Z4156,(R u71 Z729 71),(R u71 Z729 71)⟩,Z1736,(R (R Z2615 u49 49) u52 52),Z3548⟩,⟨(R u71 Z1153 71),(R u7 Z1977 7),(R u53 Z2808 53),Z3780⟩⟩⟩,⟨⟨⟨⟨(R u70 (R u65 Z68 65) 70),Z3832,(R u70 (R u65 Z68 65) 70),(R u70 (R u65 Z68 65) 70)⟩,(R u121 Z1252 121),(R u48 Z2025 48),Z2857⟩,⟨⟨Z448,Z3982,Z448,Z448⟩,Z1411,(R u107 Z2259 107),(R u57 Z3117 57)⟩,⟨⟨Z613,Z4068,Z613,Z613⟩,Z1579,(R u107 Z2420 107),Z3328⟩,⟨Z929,Z1812,Z2674,Z3613⟩⟩,⟨⟨⟨(R u70 Z271 70),Z3874,(R u70 Z271 70),(R u70 Z271 70)⟩,Z1303,(R u121 Z2107 121),Z2898⟩,⟨⟨Z480,Z4004,Z480,Z480⟩,(R Z1475 u85 85),Z2312,Z3187⟩,⟨⟨(R u6 Z651 6),(R Z4102 u100 100),(R u6 Z651 6),(R u6 Z651 6)⟩,(R u96 Z1631 96),(R (R u48 Z2460 48) u64 64),Z3382⟩,⟨Z979,Z1905,(R u53 (R Z2721 u49 49) 53),Z3663⟩⟩,⟨⟨⟨(R u71 Z303 71),Z3906,(R u71 Z303 71),(R u71 Z303 71)⟩,Z1353,Z2161,(R u121 Z2940 121)⟩,⟨⟨Z539,Z4025,Z539,Z539⟩,Z1513,Z2336,(R Z3233 u64 64)⟩,⟨⟨(R u7 Z695 7),Z4134,(R u7 Z695 7),(R u7 Z695 7)⟩,(R u65 Z1685 65),Z2574,Z3469⟩,⟨Z1002,(R u70 Z1949 70),Z2793,Z3749⟩⟩,⟨⟨⟨(R u71 (R u70 Z345 70) 71),Z3946,(R u71 (R u70 Z345 70) 71),(R u71 (R u70 Z345 70) 71)⟩,Z1383,(R (R u107 Z2220 107) u123 123),(R (R Z3076 u52 52) u58 58)⟩,⟨⟨Z566,Z4046,Z566,Z566⟩,(R (R (R Z1558 u23 23) u29 29) u32 32),Z2372,(R Z3259 u123 123)⟩,⟨⟨Z739,Z4164,Z739,Z739⟩,Z1744,(R (R Z2620 u19 19) u49 49),Z3566⟩,⟨Z1163,(R u71 Z1993 71),Z2814,Z3786⟩⟩⟩,⟨⟨⟨⟨(R u71 (R u65 Z127 65) 71),Z3839,(R u71 (R u65 Z127 65) 71),(R u71 (R u65 Z127 65) 71)⟩,(R Z1263 u81 81),(R (R Z2059 u100 100) u112 112),(R (R Z2880 u52 52) u64 64)⟩,⟨⟨Z454,Z3986,Z454,Z454⟩,Z1415,Z2277,(R u121 Z3138 121)⟩,⟨⟨Z622,Z4074,Z622,Z622⟩,(R u96 Z1616 96),(R u107 Z2425 107),Z3337⟩,⟨(R Z945 u81 81),(R Z1825 u52 52),Z2680,Z3635⟩⟩,⟨⟨⟨(R u70 Z275 70),Z3878,(R u70 Z275 70),(R u70 Z275 70)⟩,Z1316,Z2122,Z2903⟩,⟨⟨(R u107 Z504 107),Z4010,(R u107 Z504 107),(R u107 Z504 107)⟩,(R Z1479 u85 85),Z2324,Z3198⟩,⟨⟨(R u70 Z667 70),(R Z4109 u100 100),(R u70 Z667 70),(R u70 Z667 70)⟩,(R u96 Z1635 96),(R u121 Z2528 121),Z3388⟩,⟨Z986,(R u6 Z1920 6),(R u53 Z2756 53),Z3699⟩⟩,⟨⟨⟨(R u71 Z311 71),(R Z3916 u100 100),(R u71 Z311 71),(R u71 Z311 71)⟩,Z1360,(R Z2167 u122 122),(R u121 Z2944 121)⟩,⟨⟨Z552,Z4030,Z552,Z552⟩,(R u96 Z1518 96),(R u48 Z2341 48),Z3237⟩,⟨⟨(R u7 Z706 7),Z4139,(R u7 Z706 7),(R u7 Z706 7)⟩,Z1705,Z2583,Z3508⟩,⟨(R u70 Z1099 70),Z1958,(R Z2800 u117 117),Z3759⟩⟩,⟨⟨⟨(R u65 Z403 65),(R Z3956 u100 100),(R u65 Z403 65),(R u65 Z403 65)⟩,Z1390,(R u48 Z2234 48),Z3098⟩,⟨⟨Z574,(R Z4051 u100 100),Z574,Z574⟩,(R u96 Z1564 96),(R Z2378 u112 112),Z3291⟩,⟨(R u96 Z768 96),(R (R (R Z1768 u3 3) u33 33) u43 43),Z2626,Z3572⟩,⟨(R u96 Z1191 96),(R u71 Z2000 71),Z2823,Z3801⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u65 Z25 65),Z3823,(R u65 Z25 65),(R u65 Z25 65)⟩,(R u96 Z1200 96),Z2011,Z2841⟩,⟨⟨Z417,Z3972,Z417,Z417⟩,Z1404,Z2239,(R Z3103 u123 123)⟩,⟨⟨Z579,Z4059,Z579,Z579⟩,(R u96 Z1570 96),(R u48 Z2385 48),(R u96 Z3299 96)⟩,⟨Z884,(R u107 Z1789 107),Z2636,Z3598⟩⟩,⟨⟨⟨Z188,Z3860,Z188,Z188⟩,(R (R (R Z1293 u18 18) u25 25) u58 58),(R u121 (R u107 Z2093 107) 121),(R (R Z2885 u52 52) u64 64)⟩,⟨⟨Z466,Z3993,Z466,Z466⟩,(R u96 Z1420 96),Z2303,Z3158⟩,⟨⟨Z633,(R Z4081 u29 29),Z633,Z633⟩,(R u96 Z1621 96),(R u48 Z2440 48),Z3353⟩,⟨Z951,Z1879,Z2691,Z3652⟩⟩,⟨⟨⟨(R u70 (R Z280 u69 69) 70),Z3883,(R u70 (R Z280 u69 69) 70),(R u70 (R Z280 u69 69) 70)⟩,(R Z1321 u122 122),(R Z2143 u58 58),Z2910⟩,⟨⟨(R u107 Z516 107),Z4015,(R u107 Z516 107),(R u107 Z516 107)⟩,(R (R (R Z1503 u22 22) u29 29) u32 32),Z2329,(R Z3206 u122 122)⟩,⟨⟨(R u70 Z676 70),Z4116,(R u70 Z676 70),(R u70 Z676 70)⟩,(R u65 Z1670 65),(R (R (R Z2564 u18 18) u49 49) u52 52),Z3433⟩,⟨Z992,(R u70 Z1935 70),Z2765,Z3708⟩⟩,⟨⟨⟨(R u7 (R u6 Z316 6) 7),Z3932,(R u7 (R u6 Z316 6) 7),(R u7 (R u6 Z316 6) 7)⟩,(R Z1372 u123 123),(R u107 Z2203 107),(R u57 Z3010 57)⟩,⟨⟨Z557,(R Z4036 u100 100),Z557,Z557⟩,Z1525,Z2348,Z3246⟩,⟨⟨(R u71 Z723 71),Z4152,(R u71 Z723 71),(R u71 Z723 71)⟩,Z1724,(R Z2592 u122 122),Z3515⟩,⟨(R u71 Z1142 71),(R u7 Z1973 7),Z2805,Z3775⟩⟩⟩,⟨⟨⟨⟨(R u70 (R u65 Z62 65) 70),Z3829,(R u70 (R u65 Z62 65) 70),(R u70 (R u65 Z62 65) 70)⟩,Z1212,(R u48 Z2019 48),(R Z2854 u117 117)⟩,⟨⟨Z437,Z3979,Z437,Z437⟩,(R u96 Z1408 96),Z2243,(R u57 (R u53 Z3110 53) 57)⟩,⟨⟨Z607,(R Z4063 u29 29),Z607,Z607⟩,Z1575,Z2396,(R u96 Z3308 96)⟩,⟨(R Z894 u81 81),Z1803,(R Z2644 u123 123),Z3608⟩⟩,⟨⟨⟨(R u6 Z257 6),Z3866,(R u6 Z257 6),(R u6 Z257 6)⟩,Z1297,(R u121 (R u107 Z2102 107) 121),Z2890⟩,⟨⟨Z472,Z4001,Z472,Z472⟩,Z1460,Z2309,(R (R Z3181 u58 58) u64 64)⟩,⟨⟨(R u6 Z647 6),(R Z4087 u29 29),(R u6 Z647 6),(R u6 Z647 6)⟩,(R u96 Z1626 96),(R (R u48 Z2456 48) u64 64),Z3376⟩,⟨(R (R Z976 u19 19) u52 52),(R (R Z1901 u69 69) u117 117),(R Z2698 u100 100),Z3658⟩⟩,⟨⟨⟨(R (R u7 (R (R Z298 u3 3) u5 5) 7) u23 23),Z3901,(R (R u7 (R (R Z298 u3 3) u5 5) 7) u23 23),(R (R u7 (R (R Z298 u3 3) u5 5) 7) u23 23)⟩,(R (R Z1346 u19 19) u25 25),Z2154,(R u57 Z2924 57)⟩,⟨⟨Z529,(R Z4020 u100 100),Z529,Z529⟩,(R u96 Z1510 96),(R u48 Z2333 48),Z3211⟩,⟨⟨Z686,Z4121,Z686,Z686⟩,(R u65 Z1679 65),Z2570,Z3439⟩,⟨Z999,(R u70 Z1944 70),Z2790,Z3715⟩⟩,⟨⟨⟨(R u71 (R u70 Z342 70) 71),Z3941,(R u71 (R u70 Z342 70) 71),(R u71 (R u70 Z342 70) 71)⟩,Z1377,(R (R u107 Z2217 107) u123 123),(R (R (R Z3073 u52 52) u58 58) u64 64)⟩,⟨⟨Z563,Z4042,Z563,Z563⟩,Z1553,Z2362,Z3253⟩,⟨⟨(R u71 Z730 71),Z4157,(R u71 Z730 71),(R u71 Z730 71)⟩,(R Z1741 u100 100),(R (R (R Z2616 u19 19) u49 49) u52 52),Z3550⟩,⟨(R u71 Z1155 71),(R u7 Z1978 7),(R u53 Z2809 53),Z3782⟩⟩⟩,⟨⟨⟨⟨(R u71 (R u65 Z115 65) 71),Z3833,(R u71 (R u65 Z115 65) 71),(R u71 (R u65 Z115 65) 71)⟩,(R u121 Z1255 121),(R u48 Z2028 48),(R Z2858 u117 117)⟩,⟨⟨Z450,Z3983,Z450,Z450⟩,(R u96 Z1412 96),Z2265,(R u57 (R u53 Z3122 53) 57)⟩,⟨⟨Z616,Z4070,Z616,Z616⟩,Z1586,(R u107 Z2421 107),Z3331⟩,⟨Z931,(R Z1820 u52 52),Z2675,Z3620⟩⟩,⟨⟨⟨(R u70 Z272 70),Z3875,(R u70 Z272 70),(R u70 Z272 70)⟩,Z1306,(R u121 Z2109 121),Z2899⟩,⟨⟨(R (R (R Z496 u3 3) u9 9) u43 43),Z4007,(R (R (R Z496 u3 3) u9 9) u43 43),(R (R (R Z496 u3 3) u9 9) u43 43)⟩,(R Z1476 u85 85),Z2316,Z3188⟩,⟨⟨(R u6 Z653 6),(R Z4104 u100 100),(R u6 Z653 6),(R u6 Z653 6)⟩,(R u96 Z1632 96),(R (R u48 Z2461 48) u64 64),Z3384⟩,⟨Z980,(R u6 Z1912 6),Z2753,Z3670⟩⟩,⟨⟨⟨(R u71 Z308 71),Z3908,(R u71 Z308 71),(R u71 Z308 71)⟩,Z1354,(R Z2164 u122 122),(R u121 Z2941 121)⟩,⟨⟨Z544,Z4026,Z544,Z544⟩,Z1514,Z2337,(R Z3234 u64 64)⟩,⟨⟨(R u7 Z700 7),Z4136,(R u7 Z700 7),(R u7 Z700 7)⟩,Z1687,Z2577,Z3470⟩,⟨Z1003,(R u70 Z1950 70),Z2794,Z3754⟩⟩,⟨⟨⟨(R u65 Z396 65),Z3948,(R u65 Z396 65),(R u65 Z396 65)⟩,Z1384,(R (R u107 Z2221 107) u123 123),(R (R (R Z3078 u52 52) u58 58) u64 64)⟩,⟨⟨Z568,Z4047,Z568,Z568⟩,(R u96 Z1561 96),Z2374,(R Z3260 u123 123)⟩,⟨⟨(R u48 Z746 48),Z4165,(R u48 Z746 48),(R u48 Z746 48)⟩,(R Z1745 u100 100),Z2621,Z3568⟩,⟨(R (R (R Z1184 u22 22) u23 23) u32 32),(R u71 Z1994 71),(R u53 Z2817 53),Z3787⟩⟩⟩,⟨⟨⟨⟨Z141,Z3840,Z141,Z141⟩,Z1269,(R (R Z2063 u100 100) u112 112),(R (R Z2881 u52 52) u64 64)⟩,⟨⟨Z457,(R Z3987 u29 29),Z457,Z457⟩,Z1416,Z2287,(R u121 Z3143 121)⟩,⟨⟨Z625,Z4075,Z625,Z625⟩,(R u96 Z1617 96),(R u107 Z2427 107),Z3339⟩,⟨(R Z947 u81 81),Z1852,Z2682,Z3641⟩⟩,⟨⟨⟨(R u70 Z276 70),Z3879,(R u70 Z276 70),(R u70 Z276 70)⟩,(R Z1317 u122 122),Z2126,Z2906⟩,⟨⟨Z506,Z4011,Z506,Z506⟩,(R Z1480 u85 85),Z2325,Z3199⟩,⟨⟨(R u70 Z668 70),(R Z4110 u100 100),(R u70 Z668 70),(R u70 Z668 70)⟩,(R u96 Z1636 96),(R (R Z2537 u81 81) u117 117),Z3390⟩,⟨Z987,(R u6 Z1921 6),(R u53 Z2758 53),Z3701⟩⟩,⟨⟨⟨(R u71 Z312 71),Z3918,(R u71 Z312 71),(R u71 Z312 71)⟩,Z1362,(R Z2168 u122 122),(R (R (R u121 Z2945 121) u122 122) u123 123)⟩,⟨⟨Z553,Z4031,Z553,Z553⟩,(R u96 Z1519 96),(R u48 Z2342 48),Z3239⟩,⟨⟨(R u71 Z714 71),Z4147,(R u71 Z714 71),(R u71 Z714 71)⟩,Z1707,Z2586,Z3509⟩,⟨(R u70 Z1100 70),(R u7 Z1965 7),(R Z2801 u117 117),Z3760⟩⟩,⟨⟨⟨(R u65 Z405 65),Z3958,(R u65 Z405 65),(R u65 Z405 65)⟩,Z1391,(R u48 Z2235 48),(R (R Z3099 u122 122) u123 123)⟩,⟨⟨Z575,Z4052,Z575,Z575⟩,(R u96 Z1565 96),(R Z2379 u112 112),Z3292⟩,⟨(R u96 Z771 96),(R (R (R Z1772 u3 3) u33 33) u43 43),Z2627,Z3574⟩,⟨Z1193,(R u71 Z2002 71),Z2837,Z3803⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u65 Z27 65),Z3826,(R u65 Z27 65),(R u65 Z27 65)⟩,Z1202,(R u48 Z2013 48),Z2849⟩,⟨⟨Z421,Z3974,Z421,Z421⟩,Z1405,(R u48 Z2240 48),(R Z3104 u122 122)⟩,⟨⟨Z580,Z4060,Z580,Z580⟩,Z1571,(R u48 Z2386 48),Z3301⟩,⟨Z886,(R Z1795 u100 100),Z2639,Z3602⟩⟩,⟨⟨⟨(R Z189 u100 100),Z3861,(R Z189 u100 100),(R Z189 u100 100)⟩,(R (R (R Z1294 u18 18) u25 25) u58 58),(R u121 Z2096 121),Z2886⟩,⟨⟨Z468,Z3994,Z468,Z468⟩,Z1421,Z2304,Z3178⟩,⟨⟨(R u6 Z638 6),(R Z4083 u29 29),(R u6 Z638 6),(R u6 Z638 6)⟩,(R u96 Z1622 96),(R u48 Z2444 48),Z3372⟩,⟨(R (R (R Z973 u18 18) u19 19) u52 52),Z1880,(R Z2694 u100 100),Z3653⟩⟩,⟨⟨⟨(R u7 Z285 7),Z3884,(R u7 Z285 7),(R u7 Z285 7)⟩,Z1322,Z2145,Z2911⟩,⟨⟨(R u107 Z519 107),Z4016,(R u107 Z519 107),(R u107 Z519 107)⟩,(R (R (R Z1505 u22 22) u29 29) u32 32),(R u48 Z2330 48),(R Z3207 u122 122)⟩,⟨⟨(R u70 Z677 70),Z4117,(R u70 Z677 70),(R u70 Z677 70)⟩,(R u65 Z1673 65),(R (R (R (R Z2565 u18 18) u49 49) u52 52) u58 58),Z3434⟩,⟨Z993,(R u70 Z1938 70),Z2767,Z3710⟩⟩,⟨⟨⟨(R u7 (R u6 Z317 6) 7),Z3934,(R u7 (R u6 Z317 6) 7),(R u7 (R u6 Z317 6) 7)⟩,(R Z1373 u123 123),(R u107 Z2205 107),(R u57 Z3012 57)⟩,⟨⟨Z559,Z4037,Z559,Z559⟩,Z1526,Z2354,Z3247⟩,⟨⟨(R u71 Z726 71),Z4154,(R u71 Z726 71),(R u71 Z726 71)⟩,Z1725,(R Z2593 u122 122),Z3545⟩,⟨(R u71 Z1144 71),(R u7 Z1974 7),Z2806,Z3776⟩⟩⟩,⟨⟨⟨⟨(R u70 (R u65 Z66 65) 70),Z3830,(R u70 (R u65 Z66 65) 70),(R u70 (R u65 Z66 65) 70)⟩,(R u121 Z1246 121),(R u48 Z2022 48),(R Z2855 u117 117)⟩,⟨⟨Z440,Z3980,Z440,Z440⟩,Z1409,(R u107 Z2252 107),(R u57 Z3111 57)⟩,⟨⟨Z610,(R Z4065 u100 100),Z610,Z610⟩,Z1576,(R Z2408 u43 43),(R Z3311 u112 112)⟩,⟨(R Z895 u81 81),Z1804,(R Z2645 u123 123),Z3610⟩⟩,⟨⟨⟨(R u6 Z262 6),Z3868,(R u6 Z262 6),(R u6 Z262 6)⟩,Z1300,(R u121 (R u107 Z2104 107) 121),Z2892⟩,⟨⟨Z473,Z4002,Z473,Z473⟩,Z1466,Z2310,(R (R Z3184 u58 58) u64 64)⟩,⟨⟨(R u6 Z648 6),(R Z4088 u29 29),(R u6 Z648 6),(R u6 Z648 6)⟩,(R u96 Z1628 96),(R (R u48 Z2458 48) u64 64),Z3378⟩,⟨(R (R Z977 u18 18) u52 52),(R (R Z1902 u69 69) u117 117),(R Z2699 u100 100),Z3660⟩⟩,⟨⟨⟨(R u71 Z301 71),Z3902,(R u71 Z301 71),(R u71 Z301 71)⟩,Z1349,Z2156,(R (R u57 (R (R Z2929 u25 25) u49 49) 57) u58 58)⟩,⟨⟨Z532,Z4021,Z532,Z532⟩,(R u96 Z1511 96),Z2334,Z3231⟩,⟨⟨(R u7 Z688 7),Z4122,(R u7 Z688 7),(R u7 Z688 7)⟩,(R u65 Z1682 65),Z2571,Z3441⟩,⟨Z1000,(R u70 Z1946 70),Z2791,Z3733⟩⟩,⟨⟨⟨(R u71 (R u70 Z343 70) 71),Z3942,(R u71 (R u70 Z343 70) 71),(R u71 (R u70 Z343 70) 71)⟩,Z1378,(R u107 Z2218 107),(R (R (R Z3074 u52 52) u58 58) u64 64)⟩,⟨⟨Z564,Z4044,Z564,Z564⟩,(R (R (R Z1555 u23 23) u29 29) u32 32),Z2363,Z3257⟩,⟨⟨(R u71 Z732 71),Z4162,(R u71 Z732 71),(R u71 Z732 71)⟩,(R Z1742 u100 100),(R (R (R Z2618 u19 19) u49 49) u52 52),Z3563⟩,⟨(R u71 Z1156 71),(R u71 Z1988 71),Z2811,Z3783⟩⟩⟩,⟨⟨⟨⟨(R u71 (R u65 Z125 65) 71),Z3835,(R u71 (R u65 Z125 65) 71),(R u71 (R u65 Z125 65) 71)⟩,(R u121 Z1258 121),Z2034,Z2859⟩,⟨⟨Z451,Z3984,Z451,Z451⟩,(R u96 Z1413 96),(R (R Z2275 u100 100) u112 112),(R u121 Z3132 121)⟩,⟨⟨Z618,Z4071,Z618,Z618⟩,(R u96 Z1614 96),Z2422,Z3333⟩,⟨Z933,(R Z1823 u52 52),Z2677,Z3632⟩⟩,⟨⟨⟨(R u70 Z273 70),Z3876,(R u70 Z273 70),(R u70 Z273 70)⟩,Z1309,Z2117,Z2900⟩,⟨⟨(R (R (R Z500 u3 3) u9 9) u43 43),Z4008,(R (R (R Z500 u3 3) u9 9) u43 43),(R (R (R Z500 u3 3) u9 9) u43 43)⟩,Z1477,Z2317,Z3192⟩,⟨⟨(R u70 Z661 70),(R Z4106 u100 100),(R u70 Z661 70),(R u70 Z661 70)⟩,(R u96 Z1633 96),(R u121 Z2516 121),Z3385⟩,⟨Z981,(R u6 Z1914 6),(R u53 Z2754 53),Z3689⟩⟩,⟨⟨⟨(R u71 Z309 71),Z3910,(R u71 Z309 71),(R u71 Z309 71)⟩,Z1356,Z2165,(R u121 Z2942 121)⟩,⟨⟨Z549,Z4028,Z549,Z549⟩,Z1516,Z2339,(R Z3235 u64 64)⟩,⟨⟨(R u7 Z703 7),Z4137,(R u7 Z703 7),(R u7 Z703 7)⟩,Z1693,Z2579,Z3472⟩,⟨(R u70 Z1095 70),(R u70 Z1951 70),Z2796,Z3756⟩⟩,⟨⟨⟨(R u65 Z399 65),Z3950,(R u65 Z399 65),(R u65 Z399 65)⟩,Z1385,(R (R u107 Z2222 107) u123 123),Z3095⟩,⟨⟨Z569,Z4048,Z569,Z569⟩,(R u96 Z1562 96),(R Z2376 u112 112),(R Z3262 u123 123)⟩,⟨⟨(R u48 Z752 48),Z4166,(R u48 Z752 48),(R u48 Z752 48)⟩,Z1746,Z2623,Z3569⟩,⟨(R (R (R Z1187 u22 22) u23 23) u32 32),(R u71 Z1997 71),(R u53 Z2818 53),Z3789⟩⟩⟩,⟨⟨⟨⟨Z161,Z3854,Z161,Z161⟩,(R (R Z1290 u18 18) u25 25),Z2064,(R Z2882 u52 52)⟩,⟨⟨Z459,(R Z3988 u29 29),Z459,Z459⟩,Z1417,Z2297,(R u121 Z3144 121)⟩,⟨⟨(R Z627 u69 69),Z4076,(R Z627 u69 69),(R Z627 u69 69)⟩,(R u96 Z1618 96),(R Z2432 u112 112),Z3341⟩,⟨(R Z948 u81 81),(R u53 Z1860 53),Z2684,Z3644⟩⟩,⟨⟨⟨(R u70 Z277 70),Z3880,(R u70 Z277 70),(R u70 Z277 70)⟩,(R Z1318 u122 122),(R Z2138 u58 58),Z2907⟩,⟨⟨(R u107 Z507 107),Z4012,(R u107 Z507 107),(R u107 Z507 107)⟩,Z1481,Z2326,Z3200⟩,⟨⟨(R u70 Z670 70),(R Z4111 u100 100),(R u70 Z670 70),(R u70 Z670 70)⟩,(R u96 Z1637 96),Z2541,Z3415⟩,⟨Z988,(R u6 Z1923 6),(R u53 Z2759 53),Z3703⟩⟩,⟨⟨⟨(R u71 Z313 71),Z3922,(R u71 Z313 71),(R u71 Z313 71)⟩,Z1365,(R Z2169 u122 122),(R u57 Z3000 57)⟩,⟨⟨Z554,Z4032,Z554,Z554⟩,(R u96 Z1520 96),(R u48 Z2343 48),Z3240⟩,⟨⟨(R u71 Z717 71),Z4149,(R u71 Z717 71),(R u71 Z717 71)⟩,Z1710,(R Z2588 u122 122),Z3510⟩,⟨(R u70 Z1102 70),(R u7 Z1967 7),(R Z2802 u117 117),Z3761⟩⟩,⟨⟨⟨(R u65 Z408 65),Z3962,(R u65 Z408 65),(R u65 Z408 65)⟩,Z1395,(R u48 Z2236 48),(R (R Z3100 u122 122) u123 123)⟩,⟨⟨Z576,Z4054,Z576,Z576⟩,(R u96 Z1566 96),(R Z2381 u112 112),(R u96 Z3294 96)⟩,⟨(R u96 Z777 96),(R u107 Z1783 107),Z2630,Z3575⟩,⟨(R u96 Z1194 96),(R u71 Z2003 71),Z2838,Z3805⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p2477710 ok2477710)
