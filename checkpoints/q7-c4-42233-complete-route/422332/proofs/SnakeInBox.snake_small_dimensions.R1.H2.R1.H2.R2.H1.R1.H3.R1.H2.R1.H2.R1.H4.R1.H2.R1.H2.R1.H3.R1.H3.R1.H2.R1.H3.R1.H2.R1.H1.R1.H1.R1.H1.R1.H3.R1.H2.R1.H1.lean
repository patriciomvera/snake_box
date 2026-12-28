import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H3_R1_H3_R1_H2_R1_H3_R1_H2_R1_H1_R1_H1_R1_H1_R1_H3_R1_H2_R1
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
private def s2454486 : Store4 := (node (node (node (node (node (lf 286739) (lf 846777897163571364) (lf 1603340847750594596) (lf 3309861)) (node (lf 7969822190145161576584) (lf 4228309023) (lf 132507057873101) (lf 3309935)) (node (lf 11476983971) (lf 7315497029) (lf 679987) (lf 1490998)) (node (lf 4094009387) (lf 104576584825607806998102042) (lf 14093884496544902398014) (lf 4094009387))) (node (node (lf 385055) (lf 855785096552530070) (lf 130857454813382) (lf 3522869)) (node (lf 4093911069) (lf 175926021685296) (lf 9298240007367613317292) (lf 3473785)) (node (lf 125906229436579) (lf 14027448523) (lf 3080313) (lf 136354072559706)) (node (lf 15906349229) (lf 6241869853) (lf 141304359002361) (lf 15906349229))) (node (node (lf 12013756563) (lf 1116994424494424216) (lf 1925227) (lf 3522881)) (node (lf 2214846491) (lf 6778626117) (lf 16175194287) (lf 3473791)) (node (lf 11745419427) (lf 925777) (lf 1040507) (lf 139654620758136)) (node (lf 16040452267) (lf 69825364451407) (lf 3449251) (lf 16040452267))) (node (node (lf 10268893331) (lf 8389107757) (lf 1941613) (lf 3490145)) (node (lf 8191210140627843104918) (lf 180325276221448) (lf 1657386792527724592) (lf 1376296)) (node (lf 8560118005452542083208) (lf 122060287918278) (lf 1711436585126035516) (lf 8560118005452542083208)) (node (lf 3557187619) (lf 6778806307) (lf 3293455) (lf 3557187619)))) (node (node (node (lf 1597603) (lf 846777897163456660) (lf 1062977070778040516) (lf 3457321)) (node (lf 6107127827) (lf 8523341879) (lf 130307900350637) (lf 3441009)) (node (lf 1351717) (lf 13758980293) (lf 2056371) (lf 136351656640566)) (node (lf 4094009381) (lf 121510733439179) (lf 141304358985919) (lf 4094009381))) (node (node (lf 1695919) (lf 101717107974313) (lf 130857051930790) (lf 3473719)) (node (lf 6241624093) (lf 175925887369248) (lf 62129856929839) (lf 3219847)) (node (lf 125906229502117) (lf 13893198023) (lf 136904835801273) (lf 131956697071716)) (node (lf 3154468903) (lf 8389369885) (lf 141304291885304) (lf 3154468903))) (node (node (lf 29139004497941) (lf 11585104751533025017882) (lf 61030076604459) (lf 3162439)) (node (lf 2080595991) (lf 15302435010) (lf 16040943823) (lf 98966247473176)) (node (lf 1384489) (lf 6107586579) (lf 17114833147) (lf 1384489)) (node (lf 8781505959783715651750) (lf 14967070879) (lf 3383707) (lf 8781505959783715651750))) (node (node (lf 12282159251) (lf 8389107765) (lf 68726792478821) (lf 3391845)) (node (lf 270361) (lf 58829979607107) (lf 8892402629997261095088) (lf 136350717116456)) (node (lf 7181017131) (lf 16711884953) (lf 141304224653533) (lf 7181017131)) (node (lf 417827) (lf 15772459235) (lf 3227927) (lf 417827)))) (node (node (node (lf 145138219417609) (lf 11437512784544503578646) (lf 1062977070777794724) (lf 3244331)) (node (lf 120407060603027) (lf 69823216672799) (lf 132507057823949) (lf 3391859)) (node (lf 55528357437477) (lf 14832771277) (lf 137454121795762) (lf 1867876)) (node (lf 11879686315) (lf 8191345281055680184474) (lf 140204578824415) (lf 11879686315))) (node (node (lf 1812127763) (lf 136901614297257) (lf 16712081641) (lf 3440955)) (node (lf 14832345243) (lf 6644342851) (lf 13503521126143666798638) (lf 3441021)) (node (lf 1368103) (lf 16040714439) (lf 136904768684216) (lf 131957099724906)) (node (lf 7449468967) (lf 121510666272924) (lf 3162371) (lf 7449468967))) (node (node (lf 99516339658901) (lf 1548349) (lf 109412288176133265261412394) (lf 3457357)) (node (lf 12819112095) (lf 179225630400578) (lf 17114718415) (lf 125354526933016)) (node (lf 1333091880732491784) (lf 14698569923) (lf 17114816731) (lf 1333091880732491784)) (node (lf 3288703017) (lf 1144036915530023070) (lf 3244301) (lf 3288703017))) (node (node (lf 18143619768341) (lf 139100905971869) (lf 62129722662989) (lf 3359083)) (node (lf 2885984291) (lf 120410416439491) (lf 1007735) (lf 1474612)) (node (lf 129204361732267) (lf 52233044189259) (lf 1153060609606779068) (lf 129204361732267)) (node (lf 12282388643) (lf 1859779) (lf 3522841) (lf 12282388643)))) (node (node (node (lf 1417373) (lf 105015777091735) (lf 15637995687) (lf 3375413)) (node (lf 2214830107) (lf 139650796011694) (lf 139104127590605) (lf 3375481)) (node (lf 10773348923201055662114) (lf 15906611405) (lf 2039929) (lf 2064508)) (node (lf 12685025453) (lf 9224371956382669815962) (lf 1153061709118554302) (lf 12685025453))) (node (node (lf 10403094675) (lf 136901614280857) (lf 132506789388457) (lf 3408193)) (node (lf 12684861589) (lf 13624729795) (lf 140203907735787) (lf 3359103)) (node (lf 100616656707747) (lf 7583965263) (lf 8389615707) (lf 136355548954736)) (node (lf 12819243183) (lf 8523604059) (lf 3227907) (lf 12819243183))) (node (node (lf 1237015) (lf 1024061) (lf 9224444023324234498218) (lf 3375457)) (node (lf 14966579355) (lf 1695943) (lf 62129856946225) (lf 138548666662936)) (node (lf 128104447402121) (lf 14967054487) (lf 1711436586065690716) (lf 128104447402121)) (node (lf 131953275027628) (lf 193520355377184) (lf 3162383) (lf 131953275027628))) (node (node (lf 119307817394325) (lf 516151) (lf 110016382146554406048989228) (lf 3309933)) (node (lf 11208532131) (lf 1053955576194228418) (lf 1007715) (lf 131953475846196)) (node (lf 128654538801323) (lf 104576584825608357357961290) (lf 69827243663455) (lf 128654538801323)) (node (lf 1387141674136125476) (lf 1876069) (lf 3277083) (lf 1387141674136125476))))) (node (node (node (node (lf 141841429446674) (lf 846777897163571348) (lf 1603340847750348836) (lf 3211559)) (node (lf 1269787) (lf 8523341879) (lf 132507057873069) (lf 3342703)) (node (lf 12013854883) (lf 7315628109) (lf 13651140118577370775602) (lf 125356540198966)) (node (lf 7315234859) (lf 122610379350227) (lf 14093884496544365527102) (lf 7315234859))) (node (node (lf 148439304618014) (lf 828762948696850582) (lf 130857454813350) (lf 3359031)) (node (lf 6241394717) (lf 175926021685280) (lf 1957999) (lf 3506553)) (node (lf 99517413531813) (lf 14027448519) (lf 141303956185305) (lf 138553095848026)) (node (lf 3288719399) (lf 68725718605901) (lf 141304359002353) (lf 3288719399))) (node (node (lf 7748434236364146507923) (lf 4093992987) (lf 61030211084331) (lf 3547567)) (node (lf 2214846487) (lf 1459221259950268482) (lf 140203907735759) (lf 3506559)) (node (lf 12282290339) (lf 14027440332) (lf 8255266907) (lf 139654889193596)) (node (lf 12819226791) (lf 69825364451359) (lf 3482023) (lf 12819226791))) (node (node (lf 10671562903) (lf 8389107741) (lf 62129722712165) (lf 3514795)) (node (lf 270367) (lf 1663051) (lf 141303419363565) (lf 119858042454056)) (node (lf 8560118009301034123400) (lf 122060287918230) (lf 141304224768237) (lf 8560118009301034123400)) (node (lf 3557187603) (lf 7181459523) (lf 3326223) (lf 3557187603)))) (node (node (node (lf 13020446866) (lf 1499191) (lf 1062977070778040484) (lf 3522857)) (node (lf 10404368998033204142098) (lf 8523341871) (lf 139104127639757) (lf 3457393)) (node (lf 29139809902627) (lf 14832738507) (lf 1859795) (lf 138550679928886)) (node (lf 7315234853) (lf 121510733373595) (lf 141304358887647) (lf 7315234853))) (node (node (lf 13825851550) (lf 101717107974297) (lf 16175145189) (lf 3522871)) (node (lf 10805813403) (lf 4765294659) (lf 69826572574799) (lf 3375485)) (node (lf 810742502202319010) (lf 14966972619) (lf 140754200363224) (lf 136354743648356)) (node (lf 4228243499) (lf 12839492372788972978204) (lf 141304291885296) (lf 4228243499))) (node (node (lf 1243008891927830546) (lf 11585104751533024952346) (lf 58830516477995) (lf 3424585)) (node (lf 4228112411) (lf 125358017388738) (lf 16040943791) (lf 100065759117336)) (node (lf 26940786663461) (lf 1794259) (lf 16980599019) (lf 26940786663461)) (node (lf 1450033) (lf 140202699612367) (lf 3227913) (lf 1450033))) (node (node (lf 12282224791) (lf 68723570810925) (lf 59930565189709) (lf 3424613)) (node (lf 10805821596) (lf 120410416455883) (lf 9445818464107209818288) (lf 138549740404776)) (node (lf 7181033515) (lf 16644776088) (lf 141304224522429) (lf 7181033515)) (node (lf 12282405043) (lf 15369789635) (lf 3277079) (lf 12282405043)))) (node (node (node (lf 1245321) (lf 11437512780695877238806) (lf 15638225095) (lf 3309867)) (node (lf 120407194820755) (lf 140200551833775) (lf 132507057823917) (lf 3424627)) (node (lf 55528894308389) (lf 15906513101) (lf 8523817079) (lf 1917034)) (node (lf 11611234469) (lf 9224371956933029675162) (lf 140204578824383) (lf 11611234469))) (node (node (lf 5570224147) (lf 136901614297241) (lf 16175145129) (lf 3522875)) (node (lf 10805813397) (lf 13356277955) (lf 13503584177088541343790) (lf 3473789)) (node (lf 30239724216359) (lf 16040845519) (lf 2056315) (lf 136355146301546)) (node (lf 7449600047) (lf 138553297830044) (lf 3187075) (lf 7449600047))) (node (node (lf 85772108734610) (lf 499765) (lf 109412288167125515646877738) (lf 3391835)) (node (lf 14966595743) (lf 13893165251) (lf 17114718383) (lf 128653061865496)) (node (lf 97318121824421) (lf 14698569875) (lf 16846250203) (lf 97318121824421)) (node (lf 7583703085) (lf 6376103969) (lf 3260685) (lf 7583703085))) (node (node (lf 1261025489527685140) (lf 103915929829532) (lf 62129722662957) (lf 3391851)) (node (lf 6644080675) (lf 129207314800843) (lf 974947) (lf 119858847760436)) (node (lf 129204227498147) (lf 52233044189211) (lf 1139548160517701820) (lf 129204227498147)) (node (lf 12282388627) (lf 1859747) (lf 3162395) (lf 12282388627)))) (node (node (node (lf 1679517) (lf 101717107859607) (lf 16040878279) (lf 3391797)) (node (lf 1946378261) (lf 139650796011678) (lf 139104127590573) (lf 3408249)) (node (lf 125905424130211) (lf 6376005711) (lf 25233924214) (lf 2080894)) (node (lf 15906250925) (lf 1810525) (lf 1153061709118423230) (lf 15906250925))) (node (node (lf 12013707411) (lf 136901614182553) (lf 136904835899561) (lf 3440961)) (node (lf 14832345237) (lf 8338874188302428700867) (lf 132507192090831) (lf 3383707)) (node (lf 11342766243) (lf 663629) (lf 1024123) (lf 138554572243056)) (node (lf 16040468655) (lf 6376087583) (lf 3293443) (lf 16040468655))) (node (node (lf 30238650343447) (lf 4094074925) (lf 9224444023324234301610) (lf 3408225)) (node (lf 12819095703) (lf 180325276237892) (lf 1657386792662171728) (lf 139648178307096)) (node (lf 101716705222821) (lf 14564253847) (lf 1711436586065690684) (lf 101716705222821)) (node (lf 1466419) (lf 193520221159456) (lf 3211535) (lf 1466419))) (node (node (lf 6789122479188201341064) (lf 516143) (lf 110016824881924623630434348) (lf 3342701)) (node (lf 11476967587) (lf 1679437) (lf 1007699) (lf 136351522422836)) (node (lf 1417261) (lf 104576584825608357357961242) (lf 69826438225983) (lf 1417261)) (node (lf 1387141674136125460) (lf 59930162520101) (lf 3359011) (lf 1387141674136125460))))) (node (node (node (node (lf 1335443) (lf 828761849185206420) (lf 128108474425541) (lf 3309863)) (node (lf 6107144219) (lf 4228309039) (lf 139104127639781) (lf 3375473)) (node (lf 12013887651) (lf 100344827939109294114947140) (lf 2056419) (lf 128655075131446)) (node (lf 3288703013) (lf 122610379350219) (lf 141304358985967) (lf 3288703013))) (node (node (lf 1433759) (lf 855785096552431766) (lf 127558517047462) (lf 3408183)) (node (lf 4093878293) (lf 1441185969645944864) (lf 69826572574827) (lf 3539321)) (node (lf 125905692598437) (lf 14966989007) (lf 141303956185273) (lf 139652607492186)) (node (lf 4228259887) (lf 68725718605853) (lf 141304358969585) (lf 4228259887))) (node (node (lf 1220629) (lf 11584834534455200006170) (lf 59930565173291) (lf 3178821)) (node (lf 4228128799) (lf 13691822274) (lf 140203907735727) (lf 3539327)) (node (lf 12282355879) (lf 1728595) (lf 1007723) (lf 12282355879)) (node (lf 16040452263) (lf 14967070927) (lf 3514795) (lf 16040452263))) (node (node (lf 12282175639) (lf 4094074925) (lf 68727060930667) (lf 3539297)) (node (lf 2214830105) (lf 58829979623499) (lf 9445818464107210014928) (lf 125355600674856)) (node (lf 8560118009301034107016) (lf 118761350283414) (lf 141304224768221) (lf 8560118009301034107016)) (node (lf 450611) (lf 7181459491) (lf 3227925) (lf 450611)))) (node (node (node (lf 1122313) (lf 11437260579116744491030) (lf 1044961022799544484) (lf 3162411)) (node (lf 87421711769747) (lf 8523341855) (lf 139104127639725) (lf 3482023)) (node (lf 55528894275619) (lf 15906480331) (lf 1859763) (lf 139650191573046)) (node (lf 7315365933) (lf 138003676356763) (lf 141304358887615) (lf 7315365933))) (node (node (lf 1543675923) (lf 136901614297269) (lf 16712016101) (lf 3359035)) (node (lf 10537361557) (lf 5033730115) (lf 69826572574767) (lf 3391869)) (node (lf 1026915284316102818) (lf 16040714443) (lf 140754200363192) (lf 138553766936676)) (node (lf 7449468971) (lf 139103053766861) (lf 141304291852528) (lf 7449468971))) (node (node (lf 99516071190675) (lf 11585104750432842235930) (lf 109412288176133265261609034) (lf 3457353)) (node (lf 6375596059) (lf 15302492357) (lf 140203773485263) (lf 1245208)) (node (lf 1333088032240467976) (lf 1728707) (lf 16980599003) (lf 1333088032240467976)) (node (lf 3288719401) (lf 17114587343) (lf 3178765) (lf 3288719401))) (node (node (lf 819742003801809042) (lf 68723570810909) (lf 59930565189677) (lf 3457381)) (node (lf 10805805208) (lf 120410282221763) (lf 9445818464106941382832) (lf 139649252048936)) (node (lf 7181000739) (lf 1794139) (lf 1153060609606910172) (lf 7181000739)) (node (lf 12148170915) (lf 15369789603) (lf 3424537) (lf 12148170915)))) (node (node (node (lf 1376393) (lf 11437512784544503480342) (lf 15638225063) (lf 3457325)) (node (lf 86871888846994) (lf 140200551833759) (lf 139104396091597) (lf 3539315)) (node (lf 55528894341157) (lf 14832738501) (lf 8121147447) (lf 1966192)) (node (lf 15906218155) (lf 9224371956933029609626) (lf 140204578693311) (lf 15906218155))) (node (node (lf 5570256915) (lf 101716973658265) (lf 16712016041) (lf 3350935)) (node (lf 12684894365) (lf 13624713411) (lf 13503584176538449985582) (lf 3506557)) (node (lf 30239724199971) (lf 5436465229) (lf 8523849851) (lf 138554169589866)) (node (lf 11879702699) (lf 1826911) (lf 3195139) (lf 11879702699))) (node (node (lf 98966516703378) (lf 499757) (lf 131407546245323) (lf 3195229)) (node (lf 10671579287) (lf 13893165251) (lf 9372026984762365821102) (lf 131951596797976)) (node (lf 101716168335525) (lf 14564352199) (lf 1144052860663447770) (lf 101716168335525)) (node (lf 7583703081) (lf 193520355475536) (lf 3293453) (lf 7583703081))) (node (node (lf 1261021641035644936) (lf 138551150084252) (lf 68727060930637) (lf 3457387)) (node (lf 2886000675) (lf 129207314768067) (lf 974931) (lf 125356405981236)) (node (lf 129204361715875) (lf 51133398278219) (lf 1153060608667254972) (lf 129204361715875)) (node (lf 819754100241744018) (lf 15772442819) (lf 3195163) (lf 819754100241744018)))) (node (node (node (lf 1679533) (lf 105015642742935) (lf 15235342503) (lf 3424565)) (node (lf 4093878299) (lf 139650795946142) (lf 8855504637150434525356) (lf 3424633)) (node (lf 99517413499043) (lf 7449747535) (lf 25233924214) (lf 128657491050586)) (node (lf 12684992677) (lf 6241869901) (lf 1153061708313116862) (lf 12684992677))) (node (node (lf 10403111059) (lf 833265998702641304) (lf 136905372803241) (lf 3473729)) (node (lf 14832607389) (lf 1613893) (lf 17114734831) (lf 3408255)) (node (lf 11745435815) (lf 7583965261) (lf 8523833451) (lf 139654083887216)) (node (lf 11745452199) (lf 8523604047) (lf 3350935) (lf 11745452199))) (node (node (lf 1252017190694215698) (lf 4094074909) (lf 9224435015574619766954) (lf 3440993)) (node (lf 14966579351) (lf 180324605132808) (lf 1657386792662171696) (lf 98967321215016)) (node (lf 6789194545579406164104) (lf 14967005335) (lf 1711436586065559612) (lf 6789194545579406164104)) (node (lf 3691421747) (lf 7181475939) (lf 3244303) (lf 3691421747))) (node (node (lf 7969714099905612644488) (lf 1040447) (lf 132507057873125) (lf 3244399)) (node (lf 12013838499) (lf 6241787981) (lf 811091) (lf 138550545711156)) (node (lf 3288703019) (lf 104576584825608357357895706) (lf 14093884496544902529118) (lf 3288703019)) (node (lf 1387137825643986964) (lf 59930162274341) (lf 3195173) (lf 1387137825643986964))))) (node (node (node (node (lf 1597587) (lf 846776247694688404) (lf 128108474179749) (lf 3424553)) (node (lf 6107160603) (lf 4228309023) (lf 130307900350669) (lf 3408241)) (node (lf 8338730055520019054755) (lf 14027432139) (lf 2056403) (lf 131953610063926)) (node (lf 7315267629) (lf 138003676373211) (lf 141304358985951) (lf 7315267629))) (node (node (lf 1695903) (lf 855784546461073558) (lf 130857454583974) (lf 3424567)) (node (lf 6241361941) (lf 175926021586976) (lf 62129856929871) (lf 3187075)) (node (lf 125906229469349) (lf 16040730831) (lf 141303956054201) (lf 128658162139236)) (node (lf 7449485359) (lf 8389369933) (lf 141304224751857) (lf 7449485359))) (node (node (lf 29138736029715) (lf 11585104751533025017898) (lf 61030076801067) (lf 3227973)) (node (lf 6375612447) (lf 125358017388738) (lf 17114718443) (lf 92369177608216)) (node (lf 819750800968704162) (lf 6107586627) (lf 1007707) (lf 819750800968704162)) (node (lf 16040583343) (lf 17114587355) (lf 3547567) (lf 16040583343))) (node (node (lf 10671546515) (lf 4094074909) (lf 62129722712141) (lf 3375461)) (node (lf 270365) (lf 58829979639883) (lf 9445818464107210014896) (lf 128654135607336)) (node (lf 1400875) (lf 122059885166742) (lf 141304224768189) (lf 1400875)) (node (lf 3691405347) (lf 1876195) (lf 3211543) (lf 3691405347)))) (node (node (node (lf 2751668233) (lf 11437512784544503578662) (lf 1062975421309026468) (lf 3195179)) (node (lf 120407194837147) (lf 69823216672815) (lf 139104396091621) (lf 3359091)) (node (lf 29140078370853) (lf 14027432133) (lf 1728691) (lf 1785946)) (node (lf 90673421238059478307651620) (lf 9224371956933029675210) (lf 141304358756543) (lf 90673421238059478307651620))) (node (node (lf 1812111379) (lf 101717107875993) (lf 15638241449) (lf 3391803)) (node (lf 12684861595) (lf 5570601027) (lf 69826438324271) (lf 3416479)) (node (lf 1026919682631049378) (lf 14966972615) (lf 140754200232120) (lf 139653278580836)) (node (lf 4228243495) (lf 139103053766813) (lf 141304157634800) (lf 4228243495))) (node (node (lf 99516339626131) (lf 11585104751532353863706) (lf 109411845445267746617638954) (lf 3490121)) (node (lf 6375596055) (lf 1630279) (lf 140203773485231) (lf 119856968712216)) (node (lf 1333091880732508168) (lf 1728659) (lf 17114816747) (lf 1333091880732508168)) (node (lf 7583703087) (lf 17114587295) (lf 3195149) (lf 7583703087))) (node (node (lf 1253401) (lf 139100905971885) (lf 68727060930661) (lf 3539301)) (node (lf 2617548835) (lf 129207314784459) (lf 9445818463007429755056) (lf 100067638165556)) (node (lf 10994736874783114616866) (lf 52233044189267) (lf 1153060609606910140) (lf 10994736874783114616866)) (node (lf 12148170899) (lf 1925347) (lf 3490073) (lf 12148170899)))) (node (node (node (lf 147339658756124) (lf 105015777091763) (lf 16040927431) (lf 3522861)) (node (lf 1286173) (lf 105015575691422) (lf 139104396091565) (lf 3252619)) (node (lf 10773132750418941878306) (lf 15906480325) (lf 8523800631) (lf 2031736)) (node (lf 11879686309) (lf 9224362949183415074970) (lf 1153061709118554334) (lf 11879686309))) (node (node (lf 10134659219) (lf 136901614280873) (lf 136905372803301) (lf 3375425)) (node (lf 14832378013) (lf 15235326147) (lf 16175194347) (lf 3539325)) (node (lf 1324083581899038754) (lf 663631) (lf 8389615723) (lf 139653681234026)) (node (lf 11879702695) (lf 6376087631) (lf 3219847) (lf 11879702695))) (node (node (lf 98966516727957) (lf 499741) (lf 9224444023324234498250) (lf 3318163)) (node (lf 12819095707) (lf 1630403) (lf 1974385) (lf 136349643374616)) (node (lf 101716705222823) (lf 14967054535) (lf 2072701) (lf 101716705222823)) (node (lf 97318457409704) (lf 193520355475488) (lf 3326221) (lf 97318457409704))) (node (node (lf 1261025489527685128) (lf 1564735) (lf 68727060930605) (lf 3539307)) (node (lf 87650737709102135901454371) (lf 981897982156300482) (lf 974899) (lf 128654940913716)) (node (lf 95669055742114) (lf 51133398278171) (lf 2089087) (lf 95669055742114)) (node (lf 1482805) (lf 15772442787) (lf 3244315) (lf 1482805)))) (node (node (node (lf 13691617436) (lf 855785096552530086) (lf 16040648871) (lf 3473717)) (node (lf 6241361947) (lf 1144019320927797406) (lf 9298240007368015970476) (lf 3449251)) (node (lf 125905692565667) (lf 7449862223) (lf 25233924214) (lf 131956025983066)) (node (lf 15906218149) (lf 8389369947) (lf 1148555359906676926) (lf 15906218149))) (node (node (lf 12013723795) (lf 1116994424628740264) (lf 1117024664621449384) (lf 3506497)) (node (lf 1302559) (lf 5167947843) (lf 16175194319) (lf 3441023)) (node (lf 12282306727) (lf 7583965261) (lf 8523833435) (lf 138555109113976)) (node (lf 12819226795) (lf 8523603999) (lf 3416479) (lf 12819226795))) (node (node (lf 100615582834835) (lf 8389107765) (lf 9224444022773874507946) (lf 3473761)) (node (lf 14966841503) (lf 180325276237832) (lf 1657386792661942320) (lf 100066832859176)) (node (lf 8560081976655523119240) (lf 14966907031) (lf 14020088513050138345532) (lf 8560081976655523119240)) (node (lf 434227) (lf 6778806339) (lf 3260687) (lf 434227))) (node (node (lf 7969822186296669536392) (lf 4228309039) (lf 139104396091627) (lf 3285391)) (node (lf 15235063971) (lf 6241755205) (lf 811059) (lf 139650057355316)) (node (lf 3020251173) (lf 104576584816600607743361050) (lf 14093884496544902529086) (lf 3020251173)) (node (lf 101716973625493) (lf 1603340847750594628) (lf 3227941) (lf 101716973625493))))))
set_option maxRecDepth 524288 in
private def p2454486 : Prog := (q (q (q (q (ReplayFast.packedGroup 6 0xfcc40347538a821d4a3b4c3f30ed123062a7875c917f14d43a747598aa61d62444c309111122f621d8530822f13fc0f38117080122ee16c842891731ae42bf432789ce0c9c27748b785e60fbc2648456916b0fbc214467586960d8228fc68d0ce9120e241851e8d5b04c416784248c3b1a7c30e46738d5e19ca2ecc48708ae0c2420444838d5a1a6a240c4810906007a1d4c5d9004509b61d4826d0ab906ce0d981b1041d22ce1df85808093012413681fa814f029c0fd45d5802e195c2ea48b18a6e22be232855a915b0e7c38748a19142136a455c5350ab516d62da80028c8f1a5c32341a5834a068c10748a988c61c4a453c539073e1562356c6af0d5a156a452c3c70b3d228e1a585109143156c305c7970d0d124e249860a8c931a9c324489f8aa6116244ec13f043d226e0f28289049122660a182268ec3006c00c849c85370e3c0d080af0ec2007a14cc29b004a0a62423c8470ea501ce0748072912f006c00e8272912b081410080b900a50c4e18983428b9b07942e64893887a20ba348c6910a051d7e3af85490b4a12f443587b7086216641e7889186ae223e3de84268ebf15241e6875e911b10dc208488b81b60d9a434c007001221a22ecc6a70bb1222615a82f8910f077c0fc48858b422172441c1d509c122061c485108cd71a7c33545ed8d3e17b243fc289042121f607481d5054d21ee074860904b209f43dcc7b90d59192e34f864a8c57190c31548798a7a15fa43bc041012921d628c836a90e70f9c4374871800e0b5c036836690df07ac288486d83ca207a435c5a3097a2172434c1f50a21219e345863c90cb04ec21148638f321482430c6af0d5a182242fc42d084521762a485968d171a34345485b89b61704344485984fa15fa42bc4631051215621784088bbb1774011484d909a1e6428d485388561022428c341109f03a41ed46638f7e0f5a330c6630cc1213629b884b88ca1562424c53b0f3d182629d8608908f136c35cc6b90d761a12422c7970cb5210e21685ab0a551a7611980808b83170434e8520908307740fc483f87ce14423f0c3690fc120f63c188358a7a20d23f3c34107a9189e34f86268b931f9c2e486b9107120ee1f78456907309f42c047bb8f761a720a7c1d5029d20de0ea84dc906b12942be483386a60252418c231044520be11b852c905b1414415c143085120a61ee84008f1f09f43c7482784fa19a607482a28c8315242d1856c8b7f16fc33445c78b8e19023a4c7490cd520961a084da90470754410c34109c1207e13c8210903b14dc234855a903710c42d3852c9033083c31385c10d7e15fa40bc3dd08c60ffa2dac6a90b69173e2e78022902b0774108481381c60a04153481184a60a8a407c1df04a607e22e6c279041d16ce2e680168b6316cc2d8479f84d215723a5c3ff0e9619aa340c55306961e7a258c0230962178432b8680901b187c200458384fa160a165c2b506120b2a405c13f02c52026189830f0811201e2608141084520163b082f68fdf0b643f74803811e0e42400c31505891ffe1a682d70ffa10841b384c1097e01ac01547fd80120b5c3fdc421084a13040a347f9898213b23fbc3e708191d6e1d7875a8feb12f421047f38a26146a3f8c53f0bc504e609c82228c9b1a3432647ef897e10823f6c46108111fae25187e98f0615f23f3c6990a391f960a182228fc7067400f47e1847214ba3efc3ef08411f763c086aa8fb70da429845e38a2e178a2dfc5bf063b1a6c290431b86360c722f1c2890b0116f601185bd0bc51f6612f82488faf0d041ec47d583da1f4e1f985108fa3154c28847cf83aa05423e6c22d0a61182e248801e829b1a940a685c70c15181e34f86068f971e0433347c983860a723e3c4350f091ebe24a87ae8f8b1d2430e47c3879a1f0626885968f0f04fc3c347bf8f0219623dec1c300551eee2e0865c8f7316fc31c82a28f6f10c429547b5845a14ba3d9c61b0c710c7618e857c8c371abc30d47a38f4618623d8c6af0cd11ebe24b801e8f5b1a8c2f7c6630bdd1eae2e0869c8be71a9c2f947a98a2a147a3d3c581063e15fa3d2c50706c5176e011808b0bb617d635485f48f47172435c85808f4307ac11682208c1309642ae45c38b8618223cfc3c505e60e623cec4bd0b311e6e16b83668f331a6c3cbc6af0d591e561f3842d08411e4e21685308f2315341c9478f877216023c6c3b506c51e2e0f2820e8f130f241b34623841e188c2e486990a4118862e386208f071e0c28f478783d608a41114785846e14c230fc66d0c3d1e0e34c87818d761ae23bfc3c706cd1df61cf855c8ef7091c316c5c90c59193e216852a8b8b17143274779890a152c2b7477783d608b4111477583be1dce12f81f88ee30c5400f476186161d82038c1dd0d721afc2e485c10c3218dc31381fb054601c4108476f881a102c18b8493003d1db6206840b062e0b123b5c3310ec91da609d843508491d9e289857e8ce31aec3384765838e00aa3b1c5a50b2d1d86186856c8ebf130c2d185968cdb170c336475d87de14423adc3ad003d173e2ed85b7802e16dc2e745b18b62000a3acc3f505ea11723abc003002e16c435385cc891b1aec311448b891a122c00f47558a1a1d123a9c517051215fa3a8c46f0e9f09a42ad474d8bb6008a3a5c5590e931704358474780ca0d923a2c13f0849) (ReplayFast.packedGroup 6 0x250e1298668928307c41fb8510927f0364021493d81b20e5a17ec3d905fa0f5a49dc14508510b8630a86388557003c16f82ab05c1029e0ef80a684bb12142b940a784ba029a49bc3030b6d2456129824892230fbc242840e90ff0dac1b140998dc2150404c883890c3059c44f40998a820efc1de80990e2d052e0a586f0830709842ad8183048d1e3e0f2887e8ef709f410546198f1e218435e420b84b219a20a5c71b0416052c29d827d0e1e17b61cf83b910921f742c0420b84161c6a064c0c90062022a105c14b04fa1b8429d820a84db077c12f826c841724dc0ef825f04161c041d3826d84da1ac4355861d0c5a24521d3c36d03be097c2f685810d7e1af430e86270f2e18541088849049203241d3877a8bdb0db40ef86190d1e1e5c366834b06d21e32105c36d03be097c10580490d1e160435f86bd0bda18743cb8615109209241d3877b019203040078076809309b43e280488d1f0ef41df81df04be186435886ab0c3a18b43c081fb0492091c2bf8047122118661de83bf03be097c424855b074e18642db85d50e9a19e4347857f0d7e1af430e86150ef60922347c1df04be12bc0d684ad048e11e4318861d0d1d18660ef861891d723ac025420b84160db449783b5127317dc2c0493786da1c5c3f981df04be1a6c34c87970c3618543c0884904da09242c083a7077e1dea49ac6b50cc20f5a499c33707b10c1e1838342925f1c0449786cc8ef7077c08781fb0b7600bc2fc808a8c33043c0c1877b0c3124c6223816e925f0d2c1b4890486370ef418d414b82961bc2496c327068524ae2a685710ade126c3ad492987d2102a493c3e70f2a0b5c3b64925820205da3c6c6250d7a08442c080590f19248e13c870c924307c40f9800a923f0d2c48d8367123b0f14015491b85b200aa48cc08307250ac6158862e8bd308440d985e900b9245e15e840e86370c6c1ea468987ce102a14dc3f702e6227a0a5c14b0a821c6a0a5c14b05361a2248ac1fb01360922307c5f50c1e05bc126802f0115244e00782e091eb0f9c215840a91e70b5c21446898e361a2438b482988e20cfc26d46898dc223d41df83bd0133147434d86a50c3618542e381df04fa094c04c44038226100a14dc14b05361c622fbc6c50b8e1af430a86bf0c3a077c13e82530bed0a6e38d854d03be0db437088f5076a0efc1de834b05360eb43ad86890e22126c13e8253105223cc2bf863b0c72187430a81fb0492091c017809b122306b42ed482984a6077c35f86bd0d8a187430a85c7013307ec12482a10cd20a8c0178099039a012c2f285dc8d1323d41da834b05361d6c1d783ad0a9a20a431d86890d7e23cc230848b0f5e1c4c38a84a5106d23ce2b78251033209f415086690afe075436684a30e2a0da427588f306c10a6e2a685710ada0a6c1c9482982261534335861d110e09442b7857108c20ebc24588290e2523d60ef836d04fa094c47a85808f470cac444414b82961bc22e4c4b70841052e38d88e70dc2052c34685c8821f077c087414b91ce052c34688e71071052e38b814b0d1b0ee4387414b8f461b142e386bf0c4e18740ef827d04a619a415088870296083c34683690d991a36295852f085a1a32487c3490b710b461dc85c885570aac168490d88c6242e1a084a509b524260ea84de920f003c0748076920b01941b1490387c60d1c3174901881a10240cf812a901320241a1425b80ca0882087c25b021e07e2154c1d5055123fe1a0873091fb0af408487f691f702f41d848f98b8e1b1247bc1d5054123d635f86bd0d8a187430a85c70bef07ec12486690546026401780c10116012c2f285f691e70c8c1a148f1851a0a2c2e748ef886214b22ebc11104aa07440b485d691db02243ab48eb8bca1742474c3dd098e1c4a2ebc46d0bad239e2a085470e4917a62f485dc8f4709f43d1865784a6195a472c5411071238e0b8845a91c30e7c39048df879a23761e7802a91b709e412c82a091b30cfc19c85ce91af1c14234870291ab003c0a848d38382071408348d1828210a2467c0290656117c0ca8176919b0e7c38e48c7918e1cdc234872e9197178c38388350e09232606c8094918f1cdc3ff872e918b11a41ff487184b220723ffc3dd07fd1a7e34f873108d21ca23fec3f70d7707b428846af87e21082354c1ed0a2203fc10046a7840608240f6812c8d3f119423787268d2f01a4110469580360252349c457032a1282329c0fb0ca51a4636482330ddd1a3e08987748d1b1c0c11986d08cff0814101819d0259195e0ef811303f1195613c82a0832b115c0ca845e855303a41544653832604aa08bc1dd022d19461f887fe8c870fc43fe4635869a21c200bc635002d008e32b80228007195c00145d38cfe174a2ddc67f0b7516e634b85b88bff1a5c2ff45e98d2e17a22f2c6970bc9172e34b85ca8c671aa432a460f8d52183a2fec6a90bf91836353860c8bc31a7c2f0462f8d5e1a4230bc6af0ca51856357862e8bbf1aec2ef40f78d7603da0c7c643031d17ee32186328be3190c2f843058d1a0c122ebc68d0bad140e34a85028bc31a4c28145df8d1e140a182c6510609063e30b818e8baf18540c740f78bf603da011c5e10045174e2ef8022802f175c00b45d18ba2005a2ddc5d3002d000e2dd80028b7316e400145d987d21762461c5410b0522660f88898900f)) (q (ReplayFast.packedGroup 6 0x98a0d1c279034505d60ba802a8ecf134c2cc41898a261d9c3d384b081a70624069477d8a761df250dc9550ade067c103482d865e0ccc4164a198aa6115a50bc12712a6103405cc31701712856141873c834714540d1851c942706840cf82088ef71dec508c98313650cf62cc85970f86037c19e4a0f891611624efc223084a277c2114a0d8c16136a505c34b07321dfc1c78a098162278a190c3210415281e0e281468e4b07cc0028777045a00dc33f453f8a7e1d0c29c87248a7f14d429f872282ef117422b81c102ed116e22b845b07ee06fc0bb49a5934a15b2502c32905720bda501c43508452806034822693ff134c2cf49e381aa278a4fec42f074d27e606f89f893f710ac21149f981ae1e423c5c1430015183614a833d852600aa160c33d05820b6a0d1c6a50b8e1a64246869b0c2a1e5c29d825903ca18244d982610f1609241238303013e11942d981a301ea18324fbc06700150c864c18608860f0c8418341918322075a46cc0e311b127d625e876293e7051421149f1936627be3ee88e4918b0f7446249ed83ca1bba4f5c30b05f127a606d829693cf0e641c780b10129279600c83b293c700f404a46c98dde1b2413c820a899b0f34266859693c306e40b149df81b61daa4eec1c50055276e456855893af05244eb404983ee012234bc1f30d2d27660a483a693af15dc1d341838a76060a2f6c53b0bd901262bb804893ab150446549a38a2615f2341c3dd0d0525a628b896884c314ec13049038a86240a467c333119d266626089a291a30fcc468489b8a82226a45bc553116d24960de892481f703ec4cc406d807a01b2451c54d1145274e002812111290b4628982d093a30ee41cf83d4939f07ac032822b04451d3e29d88630e9d273612c8654939708e43ed49c984b2120a4e3c517074d187e08984030c3e221a4e2c0fb02591dfe1a5877e93871a6c3cb89b2938310d429645bd800a03e444a40ef87c203bc20044b58b7a12d24dfc2b3085126f613b894282a3003c07481d506820f6432e865f0c0e192c345815112260ff44104933877a24ca49cc1eb1271259e4b3851c937711a41ee881d080209440848200937303e4096457f88e616ca2adc57f0d7a1e5c2ad48b9894a22e441b47f187721fc24dbc47f0ad90e8e1d283a30b6d267e0e7899e936b10b429647cf801e1f3a3f6c2bd0fd926ce29d855b84b2156a4d8c2f5071d1d162178744907b144c41e49af840a00dc44a468f8a261a3a3a5c46f0e9526b60748662829709a40a5480d8226203432b49ab887a08c429649938a9e264a341c463089902e610282010172068400f45bd8b7a1a0a131c5590aba11d413185b29353071c14f802709a9269e1f6840e921f0d1c48749a58a96122c1388570934710cc4d0c13d0845031e2bf87a7018e069c3a6499f83a6173a4cec30905ed266e05780949333064c0bb499787de131c21449958406081c11b812c8ac309a42b041fd821a07840fe4993898e16624c8c53b0e9d263e1e48362931b01ac11345c18cd2170431d498b8a92168c2cd41e3886a078a4c4c13f0445261e1c7833308ad031e06280c70b01261610e836693071e5c31c41af8a421a843458822834706bc0d182a0826704cc2e7493d83aa24f20c2c26503f2034e0c282a080fb01f406983628b9710cc21140118b9600424c0c5ff023125fe31c87970f3d25f613482a0902309e44084477894a21e20a5c14b0ab50a460a38428819f145c1488211019e1602135c26b08ed25ee28b829100b608424bcc4350a6125de283859692eb1504459c28d1165028615380a1054125ce0738257054525c612a82a092df15042f1496d90c615624b5c53b0ab10a3e14781b30ecd25a6141820e92cf1a643c088598a822162072c0e507b5259629a879e92c7130c1e6859692c323944afc5c10d7d17162e2863e92bb05840b281b703b114be1b4823b0a5d19560ea865492b711fc22b495981ae0a5a4abc3e30545034e06980ea890f1224243801e92ab09bc138801e8ee315bc2b6826f04e21dc23f1c56f0ada102c05e87e292a7049c20549518f621a1a109c21104260a041d444ff8cd6187420084ff03f117261f785c8929f0f840f0862e927308b410f492f879a13442cf406d81aa01b2109c211035e084a0f1c13f04620582023c04703c607ea478c8f10ee9245e25b842291e3042447a417f81e205fc0b740f381e6046242bc3a3074a23c22fdc5fb0d6d205e0e782a08f97068413947c58226215a347c8170d131f2c41a428b8a820a2c256857e8c8f0b0c32385d084c3098423bc4770ab5199607482a6874f0e9c37845f7908a0f6a2e5c5cb0ba10f8e2e38664874f012438d4301867e0c0426d426d8212245a12ec3e30b71042e2a5825c813310dc34440498dc2042c04c827d009215042f6870f0bee09b42c083a7076a183a024c5410bda24e42a081df009217b4347460f925e1c3a0a5c7c503f5043e218853082171b8404c814b0e3215040ef85a70e2a09f412981d5054218ec31c86370c3a18543c081fb110e043c12485810afe1e9c04d810b019a0ee425684a50c1e1d3234ec06506d21a7249ec34109bd249e216892691ef094c47b45e5927a0e3a025c5e50095026604c87830e2d253616b800a92970d4c0f985108c1b18340b7494988560f9c247840a928f1b142e3894584fa) (ReplayFast.packedGroup 6 0x2312165c2cb01ae1a52165ca1f05960e4406f891c947f15042a28736943f287c0408a3e8c3f00e430f4a3f946e00941658695072d28f629d85450e6928ee0ef8a20946f0d441a9800a943f070c0e38a37143d28e6039851a918f231c3a1469585920b34003869484eb006c00e8274946f0acc1644a238e5e1bfc39e88c70e921d42416c46513211a7e34f882d0e5923b603985170e1120b639a84630e75041e476882c8103020408349f1838e06fc22c49b186960e5a416c9b10e8519b623289f08ccf199c33687810d42160428e8740820f002416482c507da101c00d8309020e1f6606f80d707230e442838394820f00ac3de87d9037e142408347d9800a00ac3de8095037e0e5c28781068c3f02b404a43cb83e200a40138005116e050c2888107105a05e400c809507220ca4196882a85d7077c3ec42c784be187a040c009058e0bac162407f80fe02040598054858f0b1c01480270796288c14f4a3380120014518c34b0722025400d82c4944707c420383ed0052002445b8143058a041c00e8178879715441e5834b071d0b1e01480270596001400482c700360254511829f14620f141ca4a318a0e20b41c84a238aa20f2c1ca48c58e661cac462873e936314d429e8734934708dc10048ed8a6a14dc39b468f8e761d0c39f87350d1e1cb220cc419020d1fd628284310fe90a1e2a9835113610a1614282870e99236613784970add162e263858a914b144443ac1ed10c707bc00547ed869e019c1b3459587ce10bc08dc11b0ed9164e345864d09b61fb416d401181ce03a400845918b3a288c2cf458b8a9e167a28cc8d9054d1456214842707ce10fa278c3e7085e108a10dc08511d901ce28a80730e01031e084876c80e7031c19e85050a0e1424039821b079a0a4c14a8593114a1e2c10e89a2879b167451a8227144a241a10dc3cf079a16542c88a01005501ce063807304360cf428485190b12161c278858b028a0e8c1138065048113c6063807304360cf42c385510a921424283850500d626341b3841905ae13c443185210d36186c40786eb0212044c3b6872c90c7218c03980c7067a15242a884f10de722b4424458b818e0cf42c3850712360d9c1b0806510e913c637987990df90cf627883cd067a163c2c588dd14030f3c1e68a01028a28cc28681f1146128ce0a2822714660d7c4684a0183e600ac0a28a00867b0cf4278885789a6237a278c85709e228da42bca2d10ae0a4c14a891a90af28b40f9859f083e2802278c4f10b3e27fc51a8899129a215a278c293052a16343c5891b00160fc4278821d085128de3e1860d0b35288612f89910bf609222e5c2950055086e063813f0a3228844c6821b07e61e2c2e5829309a62264214835f13fe1674511c5490b5d086e09f8a21131a28cc149891b1446086c2144a238526288a510c13f0a1a07cc0f8894d0852134c0f881f30a1a04fc2148a3510af215c00549c3938614824d1c98d14660a4c2c9891b085113de51683cf144113c64d1802a829713dc27884650295086e14a82930f16246c510821a8b9712f42e54a3580d62872510ca21145928ce4c68a01143a1b44518c8f30015263614a898c8e8b0f9c3a24a2f80d21b423b2c33301be1d92516c069069e0d9a289c6d1085101ce28980730e3528a61a7834d0015289e25f84c100550f0e27684e50336075a039c1eb00e60a5403582270786289c5144a2b8bfe1742514c295079e146451285af0b39289e0f5829500d6089c1e785490b3e28961e7806b052a009444c841f10ae0d9c1a7800a8f4b124c27443c380e60f0c14a83cf00d6146425e859f06d61e923ccc2590f3125de17a81768f3314843cc877c923307ac114889c8f17050c1f9802b09a222ea039c919052601cc4bb858d0b1e00ac16c885706ce142c1a7878b085125de0398919052625dc4528a2389a200aa4bbc91905262882452c977114924660f58073044e24640a28a21879a00aa48cc1eb00e6089c0a2802b09a2167c2838907828a229648d8366912b154445247ad8c1209241cd89188be3096410586390f2e1df20ecc0bb00a505860b18161032e0762039c06900b20f0c28c8a1d00e61b44211842905b20d7c01583a3052627fc114859d0a92288c2a785510a92148435185ef0dc2241c2f846d187e6086e1f8800a80e728740348059078607ac10d821d028a04fc0a1802b1236002c49783cd0a9215442a7859d144a19fc022807280eb22540298019025901ce03980750be31b4436c86cf0da611a45104075801e14843d6807480e71b1c37286e70dd61b8c23488a700e617c435b4a258d5e1464511c42b0b5d0536007814d0a412886290869b0f2e229a50fc50508510f0e03283c2843f0514149821e943b1344269802a87870f0c063822b03d6088c110814502860a5400587bd13470b5442b49378b5e165a42bc8df069a0d9a1e1c22b03d6017c1118221018e0a543de8293078502ae03d80ab01d50f0e1a7891b079a0d9a063c5130e35028e13485350c761ac435f897d054622fc3cf8187018e028c49b43c185421ecc0fc43a3852605144ff8509043d0a362b8856d051712544aa4263904e23e43f842618a26151c34d86990f2e1e0414583a304c212ac1e089a284c30a34130854710ae0ea413143a38d321e04145869b0f2e09842a385810f4e0f0c1d4874d0746))) (q (q (ReplayFast.packedGroup 6 0x85e2a683970bca266c2b941a3812601140d185330aa2154c10b830f057a0ed415b82b3087e16fc1e283c9005604f421484a3064a1a7c279807304521cac48c83ff0e920e32187c5530aa214cc1da82b3085e291c38d83c5079200ac187873f0e6619b439c430f8e360c3c0a287eb0a290c3e38d87830b01085e04981a308560af42a985510b7e0ed415b82b3078a0f2401584c10852051428d41a3878e024c15a8351072e0adc48f80830bca011420c830f057a0ed43478a3d056e0acc21f81a3078a00ac09e842909460c9403982291232085a192c2bd0fd21a220d1ca3d106a068a187c09306a20ad42f282b7072e001c4648019056610cc2d483250052130418788f88833001c15a8351072e28f42f2899b01060adc203842b085e272420c8873148a057410bc27d042d26e637881130dc123e627581b708511a26399872b0e72118c34448359232288a344c7330e561ce434487fe8b0316044c3883511f10c9601581d7064a0ccc27549878bc61c1248fc3510bca261c5184405880a144248ec2830e09097612e85dc91f3285438348af84d222ba46bc8f90a2e287c38588d70ddd234628488d091f327543c486bf0cd61ffc02486f4858f1cbc3a1873d0dda0b1c37f48c5937209d410042c98e0e23dc36f4093812610b416442c788de0b1a07fc1eb045a231428880ff0cfd234e10382010472014a468c50f072e179443b40939002024a1e5c9ef0c11024e164842b1442024c2a6891c81270b2421580931492288416483cb11a1068e0d1874091a30b141a58407080a09d42178419843208a451e841913920e9c28e86990f0220e41da8391107a14240f68a42883308a439986e90e7e1d0439c8709094a216447c89cc83471cf40d187428797024c52482c90696101c2028045083201a400581f10796222401588d311a20d7c51944198832247a4e4ca3d0e821d0c52580731391293e02486f88f13012437b44199132051400581f3044d03761a5878881ab037406a40938592292404941798e86292c4d940d581aa0e42049c0271112101c20282c5004a00740bc834b0bca14241e4839101260354005841906cd29261648405116e2922424c0a71091261e2a982f3130d29262a9821914920d2c2f241a383461c32526c247118f032c045418789be061c26d42a98d9a0aa4370416f849a09240d5816e847f14ec463407b847e01ea510c34b1441292610c8a3191da00aa510c551078e08641c749ed84f21c1a4dfc2790e011b960ea86e491a300ac468800a935300dc005491d8b5a15b2476c45703821172471c0930015235e3a489908a3708a428d48cf865a2222463c25f04990a6e04780930536007a06cc38f01b20e5a14dc29b001520f630f82068fb3077c4f6474b85121c0206cc0d90c3d199e0a2891e8a37146c38482890ccd146e114851b0d36199c3d8874b05121c2a3a5c2890e9516fe3a085bf118d1d2e381870511ae1ffa33ac72b0e660f743a540818e6e1cf43a0884d0e8501160228675080a02042a989f1119e154c00487d9038d17ee29d82590bf621220e3c351038d0a7e28887fd10c5071e2a9800705ea20f2040c675119e0acc0408405038d020633a8045119e001c0048351056a0acc471842d01020e642a8840506ce036c47689a9053e1ef421448ed83720d9a1d9c3b3017702ec05e8206853f009c14f48e3885619d2467c801008917ee2fd824690fb16ac3da429f80520a7a41ec08107311d2e395873f0e961ce20e3c0df123a070c0e384288ceb0114165c3150599020605880d7012901160228553059610144f880810cea1f6606f88cf005519d602285530596101404082870ce91bee06b800b06a60e4a33ac219058a00740bb445b838e238c22d438d8e661cfc39c882d0df50c261b3836106d201b2120c9fd045301cc476874084330c2415a82c4842f1ccc39c86fb03be119451041b980ca01a4005836b056619d20aec7430e7e1bac03989d682971d0402486fa808b1f641658405010228c414c829d005228dc44480450a9a15cc1cb80af012a07cc4514045859610b41148a3110fa0ed404087d9053a06e40e3802905960c3c2d484eb008a1cd43a1873f107a1cea022c7d9053a28dc0dc81c3038e0a642038405008a052c032822303e626fa0a5c01302ba2922022c299080a085c10c8511071a09041178429129a010c0228a450e661bec39c814b074d291603983a6848310bc1204229946221f404087d9053a28dc0dc81c3038e00a4165840704511716027804284530ed414c89cf061e16a4275822903d626bc1114229853209dc15e8219045228fc1b58365148e0b3c2e285210d321e042c0871a90fb1f64518829d005222240408a37071e153452245c58dd21ce436b800f10fa171416e4a4b8e6e119439e4a31878e28c23ecc02711121f62522c50914620a641658081053a00a40e188890722187c5228007007a292c111491583be2452525c509080e0d8c29482c504ea10bc1038a49874e291e0398716948b0a740e181c7080a26fe4df800a946302042a88a31146e0e4c1c780d711122906014829694631544165840501020a54521835106a629045184a438a220e4c1c7804114830ad40054a1f89e6145c1ff8702918b07ac102448380e611a4241430f861e0d0a148c4350521199e0838667118e160435f87ab0a3a) (ReplayFast.packedGroup 6 0x1cce231885a85ab0fc416a44698e661cac234873e8a2b145417c88610036278a4b6c13d084d24ee07382a2926b15442cf80d710c20e64496c2b90d5d0a4601285510b3e035c430839900120fc415c82908677134419d48ef8b4a23ba495c3f10a2123660f887d28127024c4f3480d87ba2032049c09311b2002a494c2930b3d213601589dd10990a5e17882970f7a27823b9c7d90d621adc30e85c70ee61b2248fc1ef0a21240626589a0880f154c264840682571db4480812b003a0b1247fc13f0462277c44e41a3881a0ae446340458346011203ac0750cfd23e6265845e81d71b8438881510d9902d605a80ea91db182c441480785521c5216ac4d105aa1082199c62710290cbe403802a862f0cbc199842083470c5c0d141b7837606dc21141c1837a070421148c991921c5246cc32d06521e2243cc8c70f7a1dac21142178a7a113410b887891af0fcc00541c5884a10840e284d4919f10d409e84249193129438948c7884a2774210440d865a0ca4210433188460cc4212419f833e1024186801e833f10340cf8408917308ec45e449f8632127a425c0650466212c12d48af89de13940dd81d686cb01841b248ab9156220638984690e210c261a58309073121de2d389aa90e708ec3ed4871902a1bc2430c39913d60e4a17fc2ff11fe0f62398c7310da60544373484d8376058a09cc0650271212e3de82228fff1c4438a871b0e261ffc37048478036006424f483d803204a43b742a7887608dc50b427f84fe073c15345f78682267c26f45618bee158241ac0e307b113760e784dc90670204335482b8a7615043a1428b8516190233ac0e9126913b627684e78626139a21ec5a7087a19d20fac007001207d2051c51701451ffe23187fe8fd30a4c3f4424185ea090240fc54b13490e1e263838707de153c4c987c30b2e0f3c3de8429005606fc22f89f1061a281218dc541063502ae30f80aa8f1b145c3c640a38506028a3ffc53d117117ee0ef85fa8fd7150442347e989a62802024c07300911f9e00e8a1a8f7f07dc4eb46fb81be1bea2cac0090b291eae039881484830fd4120423f83be08fa0e3c1c7050d0bae29d82ea8f1f152c4db478987e620aa266c54f09991e0e2a58a0e8eb3145c3c74749828a246a15ac2b513391ca6242892888bb0fa4242840908ba102a085c54d07d21214085840a8e4f0c3424e46f5925a13ba35dc55307d221ba34ac31508111a4e02682028d1f220c0e980108d1304843b6445d843203ee47680fb08b919d611d852c86770bc42cf427584f21b2a051c1e50145082e116852c840b26fc10540a38146189c40f419d815a080c1028275033902b601c80ad00a50c6e074827d0c76197435f8827054e0c6c1ed897510b2095412b81a70676173a24cc54d125612644aa466d833e284c33682008ce315342d388d90eb60a32145c28b0ae119b601d80528cd70c6425045bf87da1aea2c1c0b110ed16060f689d28a3f28342ac451d81f2002a28dc7b10f2e26ea24cc499075a15b228ac38f14120e62279c6710d0912ee19682f885ff03a436942f1804e290204ac027000e0bc404a8398833b0674057801e857b0bfc15e443f83261d620aec2f5050e0574166440785e61a4a202c53b14750c9600d83190649041e29d810687ff0fa44f8845901f6103a1fbc5a30972217206ac48101a90ece12c853b0f2e18544d9824708c221821c1c54507050e5638888710e2504161fb889f1432041444043878aa20f1c2cb40b5816602d4101424d918e09320dac1b509d50e0e0ef85de864b0e3c4198394861f094c15042cd8aa600241fa8976858f25542b942bd86060ffa15bc1931389042e15b81290eb6042a15bc19d090a0fa4090895505de05da10bc51f0d8105761cc80b1090d017e02f800a829702441c9410784be077c12340d585e612ec50c409385e200aa040c01d13c9011606a83150346011408380810b1615442cf88cf082e282a040c0d50102024c15983af0a9a0d4408382b50732278c00382168103035415b85090aa60b2c523842b085e101c18a839b01020ecc0a5815d149e21343c442b7820e035418a8219058a001c1a882b3073202c44f1821781ba02520dcc27d124501ee00a807a820f041c06a8315034710b41664107878e03541c38107012610640d18383076a0c541cd82cd056e0acc0048007085e10140dc81f51276128c1d380730e721d043f387bf118506e62d68770825b07040de8428820f04b406a838707060ed41cd82bd03460f1c08381b90d3e19d44b6868e8373041c523871b085e0e9c43989d50d7e1af43d587970a3a1cfc399884b0e71068e06a831508560b32096c093056e03541c281a308310356049800706a20ad415980d5042e04b41c8842d061e1a52096c3c703720ed404982b5056e090406a82b30012001c20c842d057a0b3400d88d1086a28f438d801d003604b413a88d3058e0c940a284290946160a163c69f11ae0b1a20cc3c5079200aa201c33309a90c9634f86bf0d7a19ac3cb83250e5a100c3944325864a1ffc37b44038e4e22bc37a43258ffe100c37342418aa6247a0dcc43101a9068e2a988ec81ab024c0d182b506a20e4415981b906ce035434a41b9856a0d441c785510a1200241c880070566101c1b381b901aa09044cd883c861f035406e41a381260ad41a880070346)) (q (ReplayFast.packedGroup 6 0x1b32046c3e70862023409080090ed90236046810f05ae1e52087c10f011a138c250410f811a10c4105882f0c8502460db87f8811b10c41f3800b03de1fbc1a7891f021e0234463802b13ba06dc3e58461091e124c23e8491009e0c6427685a50122149c1ad8203015e010a048c431009e1d240988533139607bc048805906be1554192839b03fe0a9c28b8283042a1894313879706420c6c36c432184b2157a153c7430db6248c19041ff8e1a1c2c43d86ca81230d3c021836301220f42046c34f08620f9c3f781ef054e20f4012806703ae107c04688090f49043e21883e700160d3c2118425097a130448d80670eee02342498299021d02360f7808d0b89043e1f3843108121fbc4e581ef054e20f440488af0b4e10fc0ff810e887f019c0f7852706ae0b1400d80ed033a038220fc067083e051c21f87ec89430f9c2188409098212fc4a982b3005610940a3865100d610fe06f87a083ff21d41f388f50fde04840ff800b087e00ac260849f836e1f2a21fc34f00ce24fc1b143338bc60a0c19986be885f1f6420d86bf0d8a189c2e38969082d106e46589870a2e1c1c25288c2882f1bbc4a286ca881f11c42bf44078812148c2ba43ff822611bc27f43e5915a1c621e3c3e50c5d0ec621a88fe86771ae442c43278e361d2c3ff43258722141c4018091005605040054319881a0be215dc50d0a1e0aea185c31907610b362848505113a04fc4ef41bb852200a40dd880909c90a46193880909dd071e13481d512fe0a820bbc9910ddd040e08185090a1e14341988423099611542f2802a82530fa4243840f025204840bb830b003d037621f82cc818b00341e283570389030e06280c30421035e094840a812710bc4a9408187ce229203dc16d048d00362a883c7001a01ec06b80930b16131c1f781c7010210b42ec80dd098a27a41a58927114a0d8c162810906d2102423087190ee626ca040c07b0aa20f1c04984c70b2e0fbc2c589f501ae0034148895913d20d2c1c983630102148c2114081810220cc492889e85230fbc2c58551098a0a5417988b7064a101a049c551078e01ec4fa80d7012610b41f38847069614441c783990522160a16ac7190e021c543708259139a260c2af40dd87ce10b416a833101ba1db44ba851c852301ec06b8093085a211c1f383c70aa20e3c1cc8081093e023c34a801e8127035c03d83c701260d2c14884bd0d3e128c2a8833b07361794171836a867701ec1e3809306960a4425e80d70d3e128c51e833a87ef10d441740bb8176234a19dc7190e2a264c28f42918aa2167c14a8027052224d2049c00d012600aa06bc07b078e15442d088850b36131c06b833a86d71c4c38a8711132615142798682867701ec1e385510b421f04006802a80f701ec38b4297944a26320dfc3e708561082049c0270696024a03dc07b001a154449782d909a21dfc0df84f7043a144a0dfc3c700f603762a8833a815721c4380407b81ba0f1c006834b00f6162c2628277015505ee14b874c820b26fc267407b878e003406e83f7069600ac2a8858b098e0fbc1c384c5038e036c06889f90efe0d8c3ad83ad0ad20414167817b058a228c14f83ff00160dac01d8a3900f61a8435281490c9a171c38087150e22264c37888110582004416f40dd878e003401580d701ba154425040d78696154406d80d7126e1dfa06ec00d112a0f1c4c5855109460d2c015871501ba14543bf82cf082e106c4c98521037e164c35040dd86960b5c06e836100c60daa269c101028d133e37889430d9913162e5858a8943167c2cd84bd0b5d120e1f9867e8887028428c4297814225c2122c13f09e108d613c8704837f1c5c38983410e661c42006c3c70aa200344ff84d3037e1d8c4428597069608d41f7897713e2117c216852310660c342508363072600644f14235801a0f1c1a58551004a134c4ff81c31202165c442829304ee00a428a886106c6020c30f852306d2149c43c80130a1a0f9c1f982970cfe1c641ca86ab0d6e18b42e382eb0d91003600687168157154438c87010a761ea40f2869b0f2e185412c87ac801b15441e3800d0156131444a81c304ee24a4122814b87ce27ea055c3c70aa2216c006c551078e21ac00684cf125227fc1f7885d038606fc0e38429113e052c00582cf08c212141a587fd0e2a28e435285c70d42193434587010e220d04378882105820b7c3478810801b0d2c0128029078e15444ff84d304ee0a4c0e189010a2a21843bf8363059e0dac38a80830e261c041a0854503ca148434d86a10c2a1a2c3268915049e0b7c378800d015608d437089090886220a092c76f024a007a122c7190e0209643d481e509061a6c1f783b282970d4c0a5417d84aa0a840be824492e3267c4b885b6933b09542db4901800e0fc4480842882970fbc22c87830ad2052a480c3510572279a29bc3ef086a2402241c7170e261c4438c8537090525464a88820933708b40f5821e87070f741c1499386821c5227cc57109f215b24bbc0250052162c1f78878926f24dc1cc49758aa2252a49bc32905722182228c121134d113e22784508903225c2b94287850e0e3c1c982ef011e120414d47cb901213a208fc3ed023e102a27cc7610f9513ce27984da81270f1c2a8802905b20cec5168092889f13e4227484787ce10344448409108e067a42dc4d3126d) (ReplayFast.packedGroup 6 0x135425d80250da2068a139c517066506ee0dd800d147d09a60ea846312a21f12101c75104d20ffc35841d794521da41aa897880af10ec02b4175908a1e7a0aac1090781050e287850b0761046e4a188f70d8d041629c8492817b183416c878880cf13e40a180bc80af0fb408d404387ce10ec439809700861e5446787450ed228a4009845d02ca075c033876d0212015a033c1f50c6a144401385490389010e04b843b10e60f9c16b876d0212049c02182d910be004c0ba823100af1bc412981050f66221a021c3e708760b5c3b681270b2a28a400582d910e604c409f813d02aa246c4e088bd00ce16841ab84f304e614cc28485670aca158c0dc87d9080e080c16286150036015c0218083122a1bc2139c5a1012e14440208a3f10c21c6c346842e8407189431c831112d21c6a0ebc8df0805056e0f581ef129a0bc204bc431012d02f62b7889703ad025e2d3852b06d2025c2a4808d0b4e025c2a6854902b6080c05e82178e22084637886e10d9a195c3d98944840726ac3788253042d02f63af871a812f169c04b80bd04060a3423f846102b61c4437086f1101a1c4a04bc5a704060a3405e87af0ae226ac21e875f012e11fc24a80af068a03d415341a98086002a07ac39707260cac17c83f110d1025e05e87af0b4e080c2b889ab0ebe11fc51f843d051a0524128809702b61c6c380851701ea09cc38840f583721f642f085030c6218ec31583110422083c124824701ea06a409b86030bea03241b682168623105c3864203817a125c3ad839b0b4e080c3af84e30d1a1c6a148c59901be2172101c4f70406077c3784203817a13dc0ad847f08c21c44370827304061bc2139c3dd0e25080e08984010cde188421241bb8a8a151c38e4199846e080a05ec5a70ada15bc05e81bb003e066437a41bb8b4e02f400e8311115e224c139415b8b4e10dc247829103761414296856d0ade02f40cc801f062a0c44446815b115d06ee1488437091e102c2d3852d02b606ea148c3e7091e169c21b829083770a440dd840a8a3b0d2c3e844118fe61eec3eb42f185e210821f5c40b082214141f588010ae513c607484f086170b5c452417b84f218a4313868b0c762084409846702f5066e2b8830b0add05961f38237024e024c0b2819b024e2572206c2d701010ad600483ed0d1103ee07d840d056911762a5845c83af15b447d856e837706ec0cb81d68a330a440dd81d68a270f9c42944ff83ae13a2094c54b090a207c3bc8771017a04a2027c04f0015035e24d80d689ef1d7c046433b8dc20cec49e44f38a9610b422e44f192ae2142131c2630cb9067e216819e89df28a441f445f899222ea1a6c50b069a0d2c17bc45908be0c3417b44e7878a0f241ab884d12da00aa14ec02700520a72136c1d51106118413644e58eaa26221e1c66d0785138e43b852f0ebe1c3c38086cd0e3626b43f844cb8f86166c3b388dc83931c6c387899313a102e60f583e70fee02e4205417582c200944264141805605040ba84cb0391131618b88c6850f10d4439425b929a10a43de80df111506562a9828681ab04fc219825a81631a041798553078a0d2c1c780b109920fbc45b819501aa122c335425b87de245a0fec22b04b507e607c8146814b043400081fd03f2029447544c1924a117a25fc43b0e8a0f9c47f84a183e607c44a6449386820e7c28f414f8b8619340a786ad05b910fe1f484850a9615b420483150fc510960fb825303f226e4388441f845a080a1e8c46f114d09b646a826d122505664e580b5139e056400a43cb877223921e1c26f0add0d3e45487108687123c320429f846e0812048c091036e130427341438ec20c2a068c14304290236102808d045a0a7a05ac23903d61a7412d80d101690cbe21a81eb0f0e28bc47f43259422236a190c3e70f2a0bc6503842483ff1e5416b83e7085a249c07c81550255043e08783b503fe081411b822d0862169425e89f50b3a14141788879004a0c4e1e184ed068600740eb41ff8aae081411681fe821f023408783128637153c41d4313840a08e4366420588620234477881b13960812173c16b048d095e12b899c840b081438c422390f61b32087c6750c11023608784310f9a0da4087822d10360f940f584310f9a02341ac83c90cce088a046c4310736043c3e6822d03d6206c1f2819d069604cc0468393072214142a9840d05ce088c0a18075000e0c6400e88c485cf07ac116808d08620854197814301b624e210ac67f006e01d2099c2cd13120d641c9410f811a10c40998237103621cc1f2834b05ce043c1ca85c905ae0852087c6b70b8e043a173c133046e206c38c428b87e20acc3fd413387360234218828b03fe272c33885a70f1e1c4414685050fde04cc2ba82a784a2085a131c64b1225085e38086cd0e36098c3874133947e06e423087af0626025c04883c309461c04370871b0e1e1c4c01587530a2e07941ce83dd017e1b0410b88190bae0b9c099428b873600342d283e50a920a2a14fc1ff0ce210c44e586cd01d21c0438d829f0e1d07fe21889cb03fe0f94153871b07ca10c44e5831b0d961b3c28b83b907950c6e1f2887a854f1b6438587430e4603a414fc3b90cc61fc210ac3ef0aa60a7a102c6cd10f61c6a0ffc431037202344e587190e02043c38d81e50c7209643cb88ab07de12dc1d9410f840a)))) (q (q (q (ReplayFast.packedGroup 6 0x1a44d7800b0212049c1698a1d0f2a1c5c366814d0dc101f6013807d120d037e0f5807d03fa01944e782950526237c483407d8a1e01f4035835d0a0e037c50e859e81bf28a4149878a81b3182c41040d781d21b6205dc2790be102de38c853b05a902c639d86d513da17c438f408f8e321c3c2f886cc807700ec244834b0aa60fa404782f502ba0b5c20c812d11f1023e2a983e90a3a16fc43140638aa6252c4a0800a807702c438b84850e32118401d803f93221bc201dc6f10d6e171c23e803f0076097c403403f88c2121400683e9091210b405d882b0aa6121c29b802b011e16541a5851d0792076c0ae83990726002c4908455073602dc01f8a0301c204c413b87190e021c6c2ac86b10c4e00f4107403b81621c5c031855309120fa4216803b017621e401581c1036e23e40a082f5025502ee2a982f30992130419840638162018c38b40b18de2121438c84610e9d025613886a681071684295407f80120b5c190406d84660194036850f00fb1f94514406d84660da4482874705b201b406f807d0a1a212a036c69700d901f61b4874705b2241406f884b0ed607c40f9825a80db25341af889880c70da445c803b000e02c429b802a80c3039c1ec403b86960da4031898e800f0a1c0068007069600940dc80050076072c38c83950d6e171c4be86c88077004c01d80070696009421a800502be042438c8773072900ee0068007069600940dc87d9000a04c438d8719072a1ac435b86270b8e105c28b820e804b10d411882cd11b2004c0f1880b032e04ba00ec0050d3e003438a871b0e320e54359868b0682232426d401b853e10d42d5882e800f10d4417829f000a00342d54005800a1d6c00e802504de001c0918237134608240f781d8800f00143ad8061004a09bc01d801d075e15340038075003601f41b1836100da24da03ec26f0a52148c1e14075845a07ac46c80750a2210543924007804a001c01cc50d006f07b40ad4007800e006c002875b004a09bc01d854d0fa600dc01482d9028e0c241968426806f025c45186d107e2001c00d80050eb60184012826f0076003400e854d0a2a218401b80390fce149c2414007803600143ad8061004a09bc01d801d001a153411681eb01fe236403a8697015a001c14e8860803700143ad8061004a09bc01d801d0736025c006854d03760ed41e483c50056006c11681450e4a07ac46c807480371c6c20d86c30cc20f5c00d80e90da9018600283ad075e1d6c04b800d0a9a10b41f3849b0812047c51b851100c20c5c0e282b31001018651b800d00c20acc04a81c480c328dc18c800b00820e62012c02500ab003438d4025800a007404b839b04fa264c36684cf07c6213a00ec01d000a1d6c012826f00aa143434986d080ab00143ad802504de00742a6803b0d52144448f887500aa0b2c1b4894d06c20e1415d4055885a035a01dc50f06a20d4c05d811d00150096012801d012e003414383a706d21e4c01d803d8a2e1c0201dc01b0e790076002806f001a025c11d8233047206e43ec83a706d200742b585690a4a00ec39e86ed0dfe006c0ea825302aa0faa01dc5170e0e1c1434886df094a0b24433893c803b08e4119823b000a0ebc04b81bb0c9e14ac1a5801d0da2104c1b2401d869600542a688a3003a018401d807c803b00341a5801500aa01f44f1801d126e0d8200ec059076a006c39e870704e61be2002c01d000a0096119854d06960da414380650e8e05643ed801500fe104c4a5401d800a15341a58287003a10b41f3883f139607d43b680fd0255007600680970e2a006e1a78052800b025c07a80050f8e08dc21a801d001a1534012801b000e21d409981b906a6247c00984e7071e1e441b382e3010600e420e819902c609440e5803d0e7a1b5438380e9113602be17082a4807b025c38d834f11920daa002c01d0a9a025c01280af003603d4006800710ea04cc1a98005037600f4293867f01b202b43c883b506560be4186857304a2067a01ec00d012e00de38a871b064e145c1b187030dbe1b2c1da8150803b153404b8025003603d4006800710ea04cc1a98005037600f401b83970f220ed4195835905f200744ca82510f8e067e38d841b0d8a171c403413386a6001c002822d033e085401e843502661e120cfc00d0f421ddc37d87c881eb006c0128353001a153438880f5072e17941c78041007a067c33388310421067e1da8097001a1c6c38a87110376106c36086c30d16198448682fe81eb00941a980070a9a03d417c832b06521e4401e836681eb0c34240401b804a0d4c2a683e71296247c2888041072e1e4407a87a30036067a057c0250a9a02bc21683e7093214b44a58043047902be04b800d004a153427c83f706a615b42b881a10e4e036407f846100a71c5438d89930e0223243f54025804a014c05780090da210b445180fd0ed902be21686d10a9a002c51b85e5071e0b5c2624053812e00942a680530ec215cc05789b080a700942a688d100a6002c1a8892a80a7009446883f31145009604b800d00a60094176800b07e615341538573112e21d445140538a9a0a9c2b68525085a10d42b9828d058e09c4176805310ea120c45142a7812e1534006830d004a10d4216849d0ec206842b885250cda0a3600687110423084438d4025804a24b446b831883470b5c3574025865a) (ReplayFast.packedGroup 6 0x3663cb899108de14ec12f855d060609ac458861503be16ec2ea80990bf21804309862f0232030401a80f1149903160bf8106818314ec12f81df049208fc0d5817e815b1e5c29d800d04be22b42ae4099831628ac0464055815a026402a40ad8f2e1bca04cc79703be22fc4b280ad01320fe4440827d0aae0fbc25b83b307c9026605684d70f2e259430a827d05d6027c45f830308c2077c0c1861b0eea1754084867908f2110404c8880815b1e5c4b2861504fa0bac04f88bf0606041c0ef81830c3614ec12f81fb005e17542d986010c2617cc38a8751110e03c408c8965013e09f438a882d11ee05fc31b8021095a1e040458373118502361fd80f2810b0abc158408186720edc1ea407f83d61d7202bc3e103d2177a029c339094e1cca01fca290a2100764648057094602b438c80570946068c01f801d136a16ac00683e507ce108c49380f902121f6c00987150c121ad4330805308ca02040958875004e01fa040c24502ca1dca03fc6b30d160f9c3b98a17018a208c363405390a21b4a00ec057007e00743ed852d011a00342d0871500a61bc438983e50a1a1c6436687110a36196c42840538d3e0f94040401d80ae00fc00e8530809f108416c83630b3e036c43c401d80ae0da401f87150a5a013c00e808d0b421a7c1f280d8809f00fc02b852d094610841ad81a306ae0da4211805310ea14442de808d0a9206740d4804f01da00342a4858907ca1a7c11080e1123604f405b40538a1610841aa8530807f1c5402b84a30182023400680530a1628a4211813b01f2249c01f405380ae128c03f808500fe0234060800d07ca014c38a869f01b31bc4040c7190d9a0d04074856080ff023406080530e2a01fc25384a900ae128c0818237045a00341f281a307ce1e544938081084607e40e180d90b0e0d5c29540d987ce108c0988237045a167429380c506c6016406c4103846e023400680c1007e1c5206cc6cb0d8e09d40f281d502f60832062c0c5025e1baa062c46512d61ad433088508183232402b84a3015b1c6c04ec0830a921684442811d05221f0c448408d91921c6a029c07f00ae128c38a88c9047608e41b4805301061bfc3768269010a1cba029c369047208ec46481bb00a61bfc421815c80a7128c11d823900fe015c38a80530dfa1bac134872d010b0f9c0ff842280a701fc38a8465001a08e411d806d094e06ec12c8053011a1b8c36f86dd073e0d0441685fb080a056419286b30d5611240b680c1011202144cf862d023e0afc182408d88ca075415088671045014e13c86df00a605da03fc7151192015c0dd8737001a01fc036823b04720da437386f701061cd44668235038d01fe38a88c90e6e128c0dd86d3011a1bdc04e8735023a01fc4de409d801a23340ba408d8da61c5411682370dce075403f82350cc901fe36988c90e6e003438a863f0cc201fc39a88cd10a101fe4648737094622141da82fe80eb251c1e540579192015c251871b110a01d42168435076a1c542d087e101d501d602b871b085a16842a4800500cd015e02b88c900a9015e38a842d086a00fe370869f037600fc38c4053868223b201fc1d501b2276a01dc42d00fd006e38783690d9a1c541b480070036155c29f871b06820ee44e8865d0cb6196432587970c2e1e042ae855907a2063423a803b09ea0d1c370857d058612ac3228649055500ee1bd8379013a0ab4323401b8d9a264c37082630391001e1b4803b00a622b41a585570e360e6c21a80250e020a2400d803f00ea001c1f380570fde202404684a30ea61b142e384ce811b01d400383e7133210d43f7802b0832052c0d1892711c6054c1c884e909220c6203ac43506960fbc29b84b70fde10640ca802a807f155c456801b0e360d2c01287010512145c38a80750e26119423b87dd007d01d645687010512145c21a834b0a6a0e6c1f785370aa6147420c8393071e07d417982ef008200ac2ca810305361c44251846f0ab5014e38d87010a2e22b41d3808d0e2a0114389846500a501161f7851d10ea00dc17a82d7008a0aea01dc5570e3622b41a58369004a00ec0f5814f045a1c54056871108de031403a85530e26146c343890a818b053c2d5820a815b0da4456834b029e1c544c985350736155c1f386bb085a03143898847119211941c888a1015a09440b1403b8d9a1c6c45685350de2085c12f83e7085a00ec38981990e2a264c4648465114106664a2877b0c76118430e88f0804b12fc01241758da61bdc0ba8850832f186c3ba416383d6107a0afc3b7073a0cd41ea415d8e861cbc39e82030dd9056e4c189cc82b31ee42ae41558f12002c10e83f108510546513888e829f08b4102414d83ce0f1a0a0c22f00ca1394250898881bb01cc1474025865e009201dc03b00c60374205412f90a204bc32f406387de018a09cc3bf106904ce1a0899f0bee138425683a9081d04be00783e70b86053c47e87ce825b181409b412783aa204c05084430752103c4414123889e114c25484a704b9047e0f285b90b6a177414282e6823b16842a4859881ff145c40c400980120a2a02bc00900ad03d60f8813880fb07ac0fe4069898e0c6a005c06900150136026800a80830104005402783d6009c10f88de804f07ac013807d044201ac1d1802a81bf0534375407d852a1ef2013c0270262037c2c081eb00fa)) (q (ReplayFast.packedGroup 6 0x1c04b8005094600741f78013086a009421682390fc201b42d0801b0e0206e438d870f11ce145c1dc88e50d7a185401b87830032014404a40378e0207940b380cf056e091c4798251013900960038005002610d404b801d09e6027c01240138946025c00e83ef0a9603640d1842305b221d445180db007d001600380970026010c21683e71396012401b80050e1e0ad427785490e360ee402287150a2e1c0402a8109014e1afc46140a78c0e1b843e786cc808b0cec38a4027814e0e741be4013800e025c0098714804b001c04b8714803701140024013800e004c3f0828700da1684380871b0a2e0cea009c007012e004c0dd80050e1e009400d80270e36152426580cb04ee09444aa82fb01d60ed442e80af09e21b32057c70f07760edc1d0871106e60dc41e986e111d202bc389401b800a1c3c04b85a100361c6a012c00700260014387823707ee075c01285a10e021c6c3a983b90d8619843eb80e90d99004e003809700260fbc2a580b1046e10d40eb8025009e14dc288870103721c6c0b081db0a8204c407f40b1800e027e022870f0162168404f40b1808a1c3c1c3809f8e36009e1dc80ea80370ee400d86850f02230a00dc8250682137c37284630e61005607485e30d7e1b0c36286270cc2171c4bd83d905fa09fc41383390181001e0588435002a02dc05a8027020602c421a80b70e3214ec00d85ab0f6a001c38a8045013d02de058842d086a040c38c80b70e3602ec08380450729041e38085170d561e0442c8045003902ee380871b0a2e14ec387839f0c3102de0588435085a040c38c800d0e1e0e7c38a871108de02da058c1030e32272c05d80b107ee16ac36689bf001a17c438740bb9396040c10580270b5502c64e58103020e00343878719073e1c0405880bb02b61822047c9bf011d041e38c871b0b5614ac003822281f3143407c4103821e1c62080c9c70e35006e00d8718815f02bc3a685b708da05a408881d1031e19dc22940af84f605ac0e680af049503ee17482e50ead01761ee86a30cc21a6c339867d0ba2057c23582e509661132010c1e50d361a6435289030c5e12342e38349041e21b42da85e70c0604dc01081a50cca0172018c4a909b9000603987a703ca00c400085e881df0fbc039845f0262188a066c07312c1026e07781e7041d00be12981df0c7618e430e861503f6091c48a81ad019a00bc04d85da813312e42a785a3099a1664006847f09720a4404c802b07ea201422d40c38d4a171c34c848d0502030c151404b83ba1a6c30d81fb0d4a171c34c848d030a1eac33485d1005a012a07cc3f307e2013424140f588b2064427540d183ba0a0c3c640bb81761b1a04fc42d003a027c305842d11022092013c99b11be009c30684d101e9009e11681eb01ba1e8449c802701a103d630680f3817a0b6451480f182aa0d9a076c4c71182162c05e8a2881bb050c036802481b7040417b40b3816603b206cc4a30fbe0072067c1bd09a502462d28431097a23bc3db80cf012214143b18963079e0d5c0a840918fde108c04884ed02ae0c4a067c5a5097a1edc3ce859d06ae1fd2001c0030259032e2b7876103350326255874c8037006c43e40298052130c27f40c588260c2a060c2570e9902fe25e814a81731fbc51389f3005502b63f488de806700cc02e40a787020df448783a10ba1028e133893a813f22042ac409d90ea0802018c61500e607943a9896f05121d6406e80cf063e17a401180330062184c317889b049e060449840998a9e16642cb89f111bd023611780f4809f0fbc29b8435098e108c09d804e81170ed413b858a809f0fbc263854f001a027451488df0b16013c13b8369011d018e03985cc80ab08b405c4049890a1024394854b021603ea023c31d006b01540fb80ad008e1d0403983a7009205240568055008e1d0403981970c2a1e5c29d825f03be1df44c8855d03160c0c2dd80990bf218bc0318035000203c412640498c361e5c424404781160124023408b8f2e14ec12f855d0c360524053804700e61e5c4c8853b04be1574181819703be0264317827d00c71e5c29d825f0aba065c30a810705d603c41bb8034808f1e5c4c8853b04be157418181970316018c30a81df04fa041c17580f1013e175433c80c5008e18bc1bb87bf0069011e023805500c61ce43cb80ad132211840cb85570452289c06086e9048a03542344047832e1e5c02a89910a76097c2ae83030c2a09f40c582eb013e16ec2fc861b017e023436b804701160db4470408d80c6065c3cb8055132214ec12f855d0606185413e818b05d6027c2dd85f90e721184470836d011a032405180c10e12050437440c583160fec2228478806b065c3cb8991031614ec12f855d0606175430985d10bfe16ec2fc861503be046440e816f006a022c01080cb01890306084811311ea1caa046c08d08661ba2046c11308561caa031c61b04be221c031836d0f2e14ec12f80550aba023403988e0811b018c30a879704be02b4458853b04d615744c88303074a175430980c106ee18040ef81f70c5e276404640638f2e14ec12f8055015a155c26b855d0736264423081f700c627640cb81f70aae1e5c02a80ad09ae2644230846f0a76097c2ae839b00c609ac458861501b1018e03982290e420e341a5824100c5036606c809f047e030407889810c21) (ReplayFast.packedGroup 6 0x28e435285c70d321234350868b0d361ec40398713069e1c041ee8053006209e4012809b024e0082001c1e5018e195400182488003005438d80bd002a0064000800500e611fc2a584b707de035422b83a700ea01fc04a82c6800b1c6c0028a390d4a171c34c848d0f020064000844109ae06e42a087d900e6012445981890366069c18786ee800b0064000847f0a9612dc1f7808f008a020c22c807510ea25541638099013a025c00f8173032605c414c8207005601344d480b301c1000600a871b03760b4400080050e6e01cc00c84d7123a1c1429086990f0212340dd80490f4e22cc0f281b309610016002800180320004038805500fa2484048806b0f35001600485210d36186c00c8001091e25242158109000a012a004c53d00320004247842b0a2628e434c878100e20154046888900120ed401e4009929203f41f3806d091e029c01b8099012601040288008800b00fc01c80548003005438d80cd07721c44039896700e20efc1de83b50af215ec00080730e260f7425785d30bd628e435280050b8e0e9c01d84ce800b1a64246869b0de202ac380805903ba0014317806f00650006038806d00161c0451c869b0d321e042468759000201640378004804b11b4069840080171f540f5800b0a21006600a80730192009400c812913fa10fa011c4850a96116422b86530432244200cc95f00e61c6c42c87110e2a032438d80230e0228e425684ab0aae1a8435186a50d1619842e38993014204e4239847109b204cc00c806107b615ec05482a481431a8c33086a10c9a1a2c25684ab09460d040d7882102721b840e980b1027e00ec31988b50d9a0b3c07488510582104405c83ab0af602a42e040238e3612b42558073050628e434d86a10d321a8c35287b10d16123433085c7132604e41d480a109b2026c25684ab068206bc410813903a602c401185fd0c0a045c09b89688193032400a40cb91922162064c71b00e623244b340c3906e04da032c87508a213ba00fc54b0916007a025c80f0dfd00b613c825300e628e4016869b0d46030c0258349068e1854330815f00f60192063c27b102d03061a080e904fe030405c402d84a601cc51c869b0d321a8c061804b0c3618540a68903091a19840af81fb102a00b4032405f80be02b405789210b3e0b5c51a83668173031c1ec85b70171031e1d080e48007022400140c1866e0edc1ec40bd8a421a643c08073079502ee0f5805e81730eec3a6404b8d4a171c051804a8107019c04183f508ad02de1f98864816b0f9c42a40b1895a0322047c3ef0992023a00fc45700ea007a047c08f08ad02361f387ee80fb0f9c21580b880ef152402fc0af016900a601f83e7085623d405f84bd0242051c014849e80130f9c21580090811006e0b6801a80ab01b401ac071107d00be048808d0055002e1f8805f0016001200cc0e701c6173a009c247049e095c043874c801f1bc40f580b1002614142838549015a02bc48c805500fa1614017803511021cb451c86eb0db2035c35086a3001e19342f7807700b2089c1b38131059e00641fe82dc805f02bc48c8461005e02fc2158029028a20f440484fe805f02bc056802e805313440df8323005102be30684d1015a03ca009c6f103d6004c05a87c30c19004e05b858d015e004a014c03f085620f401440138526183416c80bd002502be2c6858f0c1a142c16c80f080bf0fcc1f881eb0456017c4c480ae816f1bc40f580b5815a24bc2cf89ff052e00aa00cc0190db102c6378804f83d6013a009c01308510286050840f104100461a084df039e061c48482df05b60c0400887d707b60eec1db83a10b9d02be1f380f8814b078405240a7871e1c3a04fc8e30e1d02761c2870e81330ebc387409787161c3a04ac3890e1d024e1d6870e81230f24387408f85e61c3a046c3c50e1d020e17a870e80eb0bbc387407186961c3a036c54d0e1d019e2a9870e80cb151408f401981be006202ac0ad079900f601e883880a310e4092404f815a03b2024c03d10b101162a5895a8087141c1a6403b845e00ea01fc3e7012500ee032808d145204fc4c482250a1a248416b88f30eca0d9a01bc3990e1d0016002887e806b0014234402f800a1642012c0050b59007600285a88033001439f4015800a1c5a009c8df145226142cf400d800a026438b800d0e1e1e6438c40058032005401783690e2a0014006870f002610b40418024800b007438080050201004e00a800d0e1e004c1c385a1004b009438c4013801a1c3c00c8005006a004a017c005002a007437887d90e02006413c82530e2a046c31d861d084a210421683e70076031a00ac005003a1c043ec80370e3606e414380190e2a145c2a086f1099e1b34129863f01d2005403a80710cc224cc0178858806f0074006804f006e0a1c0474037801a00640028043006b16842a48066804b007438082790a8e0064002839f0e2a1bc40e386e0803b0064002801d0de2077c129806d01ba1b3415486e1132618ec31e86070c3a192c345842507ce09b200ec0190e29006e10d8026803302440028019074e1c6c04b8719000a145c38086f1006a09f40368639099d006638d80190a2e037438040198e36025c38c853b000a1bc401a827d0c721af42f684cf128a239438783b50696183c1b480d08027007438c869f0209001e006870e800b))) (q (q (ReplayFast.packedGroup 5 0x27dc04f836301c206a403c80b280371c444d9846f0e29006638d82610e29005e00183e71079004e03883e900ce21bc001401183ee000a000c00102f10036000801c8013000438c400588c222041f78067096e116422b8307036a03d2001c01500021bc40238718800300540008549067a0014000801100060f9c0028001090a131c0348219016a008a001c01500021524001800d00121c42006c34500bd0026002800114721a6400480af015a162a004c0730de20e0c3894003800a00042a485570026003451c86a50b8e1a8c33086a10d161a6c30b861b0f621a6403986f1000e15dc26383ef00061c0438887150012039c1d080a301160f5a004c3470692140427e848d0882007c0408009067e20a41ea83bb00310026004848d0b6616dc00b85b104260a1433d80a5021a016c00d809a803f002427e84fb06de0ddc1ba82bd004e0304052401b8882118423d84590102059c1d4813501ed00660d984b48007001c38087110a8e1bc40ee800d0e2a28e435285c70d32123434d861500e6001c317894f07be000a009c0050002004637880070e261c042a181dd0059002608a82651081000e129827900061732002c015000a07ac03b8000800b0004002854900121214005c3e9098e01a401f8459019e265c15c821900c90026004800500e61c4c51c869b0d321a9424685c700021c042a4800707ce26fc2e6886d12e604c402c80bf0e2a002c1a2840d06ce215c214400b83ca240c33986170c2a150c0a6862f000609540058089010e086c12180fb08ce048a005c54306fe112c1274009800a1c4c51c869b0d421a64352868b091a171c30b86150002001c380839d0a860e6c1a1871500e626fc0f285cd120600241b7837706ea05f400d824e80130004003807303ca240c30a85430a920534317800304a2095412b85730436180c230824f02d6111c0614005800200140278711000200142a48009001a01cc00387150e0228e413c81e50a8e1a6c35086990d461854345864d091a19840318081098e0fbc098899708460b3c07780c50086059c00882c10366004a004c001000a15240068073000e1c041ce8a3904f207942a3869b0d421a6430a864d091a018c26383ef0262265c21182cf01de03140218993068a059c16d8057048e093c042825504350016000854901761c4400287130002001c2a183dd0b46135c03985490aee1c0451c869b0d321a943d88615091a171c4df806303ca25cc317802500121184235856f0ba2094403d890e8013150c51c869b07ba01cc31783490d4a171c34c848d0ce61ec4012809b01f6243c22681b100b900163888001000e151c00080070e2a) (ReplayFast.packedGroup 2 0x1c6c00980490946020c00d400d9386000c002842b002e0f9c230803f001a146200dc8750069002e38a84650e25001e001854f001500160028881138500163cc800514721a6c3cb801a800b007451c869b0f2e001c00680051365007600380d50532000c21984b707de01c43ef81a3133202dc48d8875005e)) (q (ReplayFast.packedGroup 1 0xe0028001138600440018461001e00a2000c00d147200644e1800d14721a643c0869b0f2e01cc00980cb0001004e0018067000a118451c86990f02) (ReplayFast.packedGroup 0 0x15001200440028001000628e434d87971366118400780070015)))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok2454486 : (runProg 6 (evenMask 217) (s2454486,get4 s2454486 0) p2454486).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit123444.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H3_R1_H3_R1_H2_R1_H3_R1_H2_R1_H1_R1_H1_R1_H1_R1_H3_R1_H2_R1.H1 := by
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
  have Z18 := (m.lowC 0 0 [1, 2, 4, 8, 16, 32] (by decide))
  have Z31 := (m.upC 0 1 [8, 16] (by decide))
  have Z32 := (m.upC 0 1 [8, 32] (by decide))
  have Z33 := (m.upC 0 1 [16, 32] (by decide))
  have Z34 := (m.lowC 0 1 [1, 2, 4, 8, 16, 32] (by decide))
  have Z141 := (m.sepC 3 (by decide))
  have Z161 := (m.upC 3 0 [11, 19, 35] (by decide))
  have Z162 := (m.lowC 3 0 [2, 1, 7, 11, 19] (by decide))
  have Z189 := (m.lowC 3 1 [2, 1, 7, 11, 35] (by decide))
  have Z190 := (m.lowC 3 1 [2, 1, 7, 19, 35] (by decide))
  have Z247 := (m.pinC 5 0 (by decide))
  have Z248 := (m.pinC 5 1 (by decide))
  have Z264 := (m.lowC 5 0 [4, 7, 1, 13, 21, 37] (by decide))
  have Z277 := (m.upC 5 1 [13, 21] (by decide))
  have Z278 := (m.upC 5 1 [13, 37] (by decide))
  have Z279 := (m.upC 5 1 [21, 37] (by decide))
  have Z280 := (m.lowC 5 1 [4, 7, 1, 13, 21, 37] (by decide))
  have Z281 := (m.pinC 6 0 (by decide))
  have Z282 := (m.pinC 6 1 (by decide))
  have Z295 := (m.upC 6 0 [14, 22] (by decide))
  have Z298 := (m.lowC 6 0 [7, 4, 2, 14, 22, 38] (by decide))
  have Z311 := (m.upC 6 1 [14, 22] (by decide))
  have Z312 := (m.upC 6 1 [14, 38] (by decide))
  have Z313 := (m.upC 6 1 [22, 38] (by decide))
  have Z314 := (m.lowC 6 1 [7, 4, 2, 14, 22, 38] (by decide))
  have Z370 := (m.upC 8 0 [9, 10, 0] (by decide))
  have Z373 := (m.upC 8 0 [9, 12, 0] (by decide))
  have Z379 := (m.upC 8 0 [10, 12, 0] (by decide))
  have Z383 := (m.upC 8 0 [10, 0, 40] (by decide))
  have Z386 := (m.upC 8 0 [12, 0, 40] (by decide))
  have Z396 := (m.upC 8 1 [9, 10, 0] (by decide))
  have Z399 := (m.upC 8 1 [9, 12, 0] (by decide))
  have Z402 := (m.upC 8 1 [9, 0, 24] (by decide))
  have Z405 := (m.upC 8 1 [10, 12, 0] (by decide))
  have Z408 := (m.upC 8 1 [10, 0, 24] (by decide))
  have Z411 := (m.upC 8 1 [12, 0, 24] (by decide))
  have Z417 := (m.lowC 8 1 [9, 10, 12, 24, 40] (by decide))
  have Z421 := (m.sepC 9 (by decide))
  have Z424 := (m.upC 9 0 [8, 11, 25] (by decide))
  have Z433 := (m.upC 9 0 [11, 13, 25] (by decide))
  have Z443 := (m.lowC 9 0 [8, 11, 13, 1, 41] (by decide))
  have Z450 := (m.upC 9 1 [8, 11, 25] (by decide))
  have Z453 := (m.upC 9 1 [8, 13, 25] (by decide))
  have Z459 := (m.upC 9 1 [11, 13, 25] (by decide))
  have Z469 := (m.lowC 9 1 [8, 11, 13, 1, 41] (by decide))
  have Z472 := (m.lowC 9 1 [8, 13, 1, 25, 41] (by decide))
  have Z473 := (m.lowC 9 1 [11, 13, 1, 25, 41] (by decide))
  have Z474 := (m.sepC 10 (by decide))
  have Z480 := (m.upC 10 0 [11, 14, 26] (by decide))
  have Z496 := (m.lowC 10 0 [11, 8, 14, 2, 42] (by decide))
  have Z503 := (m.upC 10 1 [11, 8, 26] (by decide))
  have Z504 := (m.upC 10 1 [11, 8, 42] (by decide))
  have Z507 := (m.upC 10 1 [11, 14, 42] (by decide))
  have Z510 := (m.upC 10 1 [11, 26, 42] (by decide))
  have Z513 := (m.upC 10 1 [8, 14, 42] (by decide))
  have Z516 := (m.upC 10 1 [8, 26, 42] (by decide))
  have Z519 := (m.upC 10 1 [14, 26, 42] (by decide))
  have Z521 := (m.lowC 10 1 [11, 8, 14, 2, 26] (by decide))
  have Z527 := (m.sepC 11 (by decide))
  have Z528 := (m.upC 11 0 [10, 9, 15] (by decide))
  have Z550 := (m.lowC 11 0 [10, 9, 15, 27, 43] (by decide))
  have Z551 := (m.lowC 11 0 [10, 9, 3, 27, 43] (by decide))
  have Z552 := (m.lowC 11 0 [10, 15, 3, 27, 43] (by decide))
  have Z566 := (m.upC 11 1 [9, 15, 43] (by decide))
  have Z574 := (m.lowC 11 1 [10, 9, 15, 3, 27] (by decide))
  have Z575 := (m.lowC 11 1 [10, 9, 15, 3, 43] (by decide))
  have Z577 := (m.lowC 11 1 [10, 9, 3, 27, 43] (by decide))
  have Z578 := (m.lowC 11 1 [10, 15, 3, 27, 43] (by decide))
  have Z580 := (m.sepC 12 (by decide))
  have Z590 := (m.upC 12 0 [13, 28, 44] (by decide))
  have Z596 := (m.upC 12 0 [14, 28, 44] (by decide))
  have Z599 := (m.upC 12 0 [8, 28, 44] (by decide))
  have Z602 := (m.lowC 12 0 [13, 14, 8, 4, 44] (by decide))
  have Z607 := (m.upC 12 1 [13, 14, 8] (by decide))
  have Z610 := (m.upC 12 1 [13, 14, 44] (by decide))
  have Z613 := (m.upC 12 1 [13, 8, 44] (by decide))
  have Z619 := (m.upC 12 1 [14, 8, 44] (by decide))
  have Z627 := (m.lowC 12 1 [13, 14, 8, 4, 28] (by decide))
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
  have Z686 := (m.sepC 14 (by decide))
  have Z688 := (m.upC 14 0 [15, 12, 6] (by decide))
  have Z691 := (m.upC 14 0 [15, 10, 6] (by decide))
  have Z694 := (m.upC 14 0 [15, 6, 30] (by decide))
  have Z695 := (m.upC 14 0 [15, 6, 46] (by decide))
  have Z697 := (m.upC 14 0 [12, 10, 6] (by decide))
  have Z700 := (m.upC 14 0 [12, 6, 30] (by decide))
  have Z701 := (m.upC 14 0 [12, 6, 46] (by decide))
  have Z704 := (m.upC 14 0 [10, 6, 46] (by decide))
  have Z720 := (m.upC 14 1 [15, 6, 30] (by decide))
  have Z721 := (m.upC 14 1 [15, 6, 46] (by decide))
  have Z723 := (m.upC 14 1 [12, 10, 6] (by decide))
  have Z726 := (m.upC 14 1 [12, 6, 30] (by decide))
  have Z727 := (m.upC 14 1 [12, 6, 46] (by decide))
  have Z729 := (m.upC 14 1 [10, 6, 30] (by decide))
  have Z730 := (m.upC 14 1 [10, 6, 46] (by decide))
  have Z732 := (m.upC 14 1 [6, 30, 46] (by decide))
  have Z735 := (m.lowC 14 1 [15, 12, 10, 30, 46] (by decide))
  have Z749 := (m.upC 15 0 [14, 31, 47] (by decide))
  have Z752 := (m.upC 15 0 [13, 11, 47] (by decide))
  have Z755 := (m.upC 15 0 [13, 31, 47] (by decide))
  have Z758 := (m.upC 15 0 [11, 31, 47] (by decide))
  have Z789 := (m.lowC 15 1 [14, 13, 7, 31, 47] (by decide))
  have Z791 := (m.lowC 15 1 [13, 11, 7, 31, 47] (by decide))
  have Z795 := (m.upC 16 0 [17, 18, 0] (by decide))
  have Z798 := (m.upC 16 0 [17, 20, 0] (by decide))
  have Z802 := (m.upC 16 0 [17, 0, 48] (by decide))
  have Z804 := (m.upC 16 0 [18, 20, 0] (by decide))
  have Z814 := (m.lowC 16 0 [17, 18, 20, 24, 48] (by decide))
  have Z821 := (m.upC 16 1 [17, 18, 0] (by decide))
  have Z824 := (m.upC 16 1 [17, 20, 0] (by decide))
  have Z826 := (m.upC 16 1 [17, 24, 0] (by decide))
  have Z828 := (m.upC 16 1 [17, 0, 48] (by decide))
  have Z830 := (m.upC 16 1 [18, 20, 0] (by decide))
  have Z832 := (m.upC 16 1 [18, 24, 0] (by decide))
  have Z835 := (m.upC 16 1 [20, 24, 0] (by decide))
  have Z840 := (m.lowC 16 1 [17, 18, 20, 24, 48] (by decide))
  have Z845 := (m.sepC 17 (by decide))
  have Z847 := (m.upC 17 0 [16, 19, 25] (by decide))
  have Z854 := (m.upC 17 0 [16, 25, 49] (by decide))
  have Z856 := (m.upC 17 0 [19, 21, 25] (by decide))
  have Z858 := (m.upC 17 0 [19, 21, 49] (by decide))
  have Z860 := (m.upC 17 0 [19, 25, 49] (by decide))
  have Z863 := (m.upC 17 0 [21, 25, 49] (by decide))
  have Z866 := (m.lowC 17 0 [16, 19, 21, 25, 1] (by decide))
  have Z868 := (m.lowC 17 0 [16, 19, 21, 1, 49] (by decide))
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
  have Z898 := (m.sepC 18 (by decide))
  have Z903 := (m.upC 18 0 [19, 22, 26] (by decide))
  have Z909 := (m.upC 18 0 [16, 22, 26] (by decide))
  have Z921 := (m.lowC 18 0 [19, 16, 22, 2, 50] (by decide))
  have Z926 := (m.upC 18 1 [19, 16, 26] (by decide))
  have Z928 := (m.upC 18 1 [19, 16, 50] (by decide))
  have Z931 := (m.upC 18 1 [19, 22, 50] (by decide))
  have Z933 := (m.upC 18 1 [19, 26, 50] (by decide))
  have Z937 := (m.upC 18 1 [16, 22, 50] (by decide))
  have Z939 := (m.upC 18 1 [16, 26, 50] (by decide))
  have Z942 := (m.upC 18 1 [22, 26, 50] (by decide))
  have Z945 := (m.lowC 18 1 [19, 16, 22, 26, 2] (by decide))
  have Z951 := (m.sepC 19 (by decide))
  have Z952 := (m.upC 19 0 [18, 17, 23] (by decide))
  have Z975 := (m.lowC 19 0 [18, 17, 27, 3, 51] (by decide))
  have Z976 := (m.lowC 19 0 [18, 23, 27, 3, 51] (by decide))
  have Z977 := (m.lowC 19 0 [17, 23, 27, 3, 51] (by decide))
  have Z978 := (m.upC 19 1 [18, 17, 23] (by decide))
  have Z979 := (m.upC 19 1 [18, 17, 27] (by decide))
  have Z982 := (m.upC 19 1 [18, 23, 27] (by decide))
  have Z987 := (m.upC 19 1 [18, 3, 51] (by decide))
  have Z988 := (m.upC 19 1 [17, 23, 27] (by decide))
  have Z998 := (m.lowC 19 1 [18, 17, 23, 27, 3] (by decide))
  have Z1000 := (m.lowC 19 1 [18, 17, 23, 3, 51] (by decide))
  have Z1001 := (m.lowC 19 1 [18, 17, 27, 3, 51] (by decide))
  have Z1002 := (m.lowC 19 1 [18, 23, 27, 3, 51] (by decide))
  have Z1003 := (m.lowC 19 1 [17, 23, 27, 3, 51] (by decide))
  have Z1004 := (m.sepC 20 (by decide))
  have Z1013 := (m.upC 20 0 [21, 28, 52] (by decide))
  have Z1019 := (m.upC 20 0 [22, 28, 52] (by decide))
  have Z1022 := (m.upC 20 0 [16, 28, 52] (by decide))
  have Z1027 := (m.lowC 20 0 [21, 22, 16, 4, 52] (by decide))
  have Z1034 := (m.upC 20 1 [21, 22, 52] (by decide))
  have Z1037 := (m.upC 20 1 [21, 16, 52] (by decide))
  have Z1043 := (m.upC 20 1 [22, 16, 52] (by decide))
  have Z1051 := (m.lowC 20 1 [21, 22, 16, 28, 4] (by decide))
  have Z1054 := (m.lowC 20 1 [21, 22, 28, 4, 52] (by decide))
  have Z1057 := (m.sepC 21 (by decide))
  have Z1060 := (m.upC 21 0 [20, 23, 5] (by decide))
  have Z1063 := (m.upC 21 0 [20, 17, 5] (by decide))
  have Z1065 := (m.upC 21 0 [20, 29, 5] (by decide))
  have Z1067 := (m.upC 21 0 [20, 5, 53] (by decide))
  have Z1069 := (m.upC 21 0 [23, 17, 5] (by decide))
  have Z1073 := (m.upC 21 0 [23, 5, 53] (by decide))
  have Z1074 := (m.upC 21 0 [17, 29, 5] (by decide))
  have Z1076 := (m.upC 21 0 [17, 5, 53] (by decide))
  have Z1077 := (m.upC 21 0 [29, 5, 53] (by decide))
  have Z1079 := (m.lowC 21 0 [20, 23, 17, 29, 53] (by decide))
  have Z1086 := (m.upC 21 1 [20, 23, 5] (by decide))
  have Z1089 := (m.upC 21 1 [20, 17, 5] (by decide))
  have Z1093 := (m.upC 21 1 [20, 5, 53] (by decide))
  have Z1095 := (m.upC 21 1 [23, 17, 5] (by decide))
  have Z1097 := (m.upC 21 1 [23, 29, 5] (by decide))
  have Z1099 := (m.upC 21 1 [23, 5, 53] (by decide))
  have Z1100 := (m.upC 21 1 [17, 29, 5] (by decide))
  have Z1102 := (m.upC 21 1 [17, 5, 53] (by decide))
  have Z1103 := (m.upC 21 1 [29, 5, 53] (by decide))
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
  have Z1172 := (m.upC 23 0 [22, 31, 55] (by decide))
  have Z1174 := (m.upC 23 0 [21, 19, 31] (by decide))
  have Z1178 := (m.upC 23 0 [21, 31, 55] (by decide))
  have Z1181 := (m.upC 23 0 [19, 31, 55] (by decide))
  have Z1210 := (m.lowC 23 1 [22, 21, 19, 31, 7] (by decide))
  have Z1213 := (m.lowC 23 1 [22, 21, 31, 7, 55] (by decide))
  have Z1216 := (m.sepC 24 (by decide))
  have Z1220 := (m.upC 24 0 [25, 26, 56] (by decide))
  have Z1223 := (m.upC 24 0 [25, 28, 56] (by decide))
  have Z1225 := (m.upC 24 0 [25, 16, 56] (by decide))
  have Z1226 := (m.upC 24 0 [25, 8, 56] (by decide))
  have Z1229 := (m.upC 24 0 [26, 28, 56] (by decide))
  have Z1231 := (m.upC 24 0 [26, 16, 56] (by decide))
  have Z1234 := (m.upC 24 0 [28, 16, 56] (by decide))
  have Z1246 := (m.upC 24 1 [25, 26, 56] (by decide))
  have Z1251 := (m.upC 24 1 [25, 16, 56] (by decide))
  have Z1252 := (m.upC 24 1 [25, 8, 56] (by decide))
  have Z1257 := (m.upC 24 1 [26, 16, 56] (by decide))
  have Z1258 := (m.upC 24 1 [26, 8, 56] (by decide))
  have Z1263 := (m.lowC 24 1 [25, 26, 28, 16, 8] (by decide))
  have Z1269 := (m.sepC 25 (by decide))
  have Z1291 := (m.lowC 25 0 [24, 27, 29, 17, 57] (by decide))
  have Z1292 := (m.lowC 25 0 [24, 27, 29, 9, 57] (by decide))
  have Z1293 := (m.lowC 25 0 [24, 27, 17, 9, 57] (by decide))
  have Z1309 := (m.upC 25 1 [27, 17, 9] (by decide))
  have Z1317 := (m.lowC 25 1 [24, 27, 29, 17, 57] (by decide))
  have Z1318 := (m.lowC 25 1 [24, 27, 29, 9, 57] (by decide))
  have Z1319 := (m.lowC 25 1 [24, 27, 17, 9, 57] (by decide))
  have Z1320 := (m.lowC 25 1 [24, 29, 17, 9, 57] (by decide))
  have Z1321 := (m.lowC 25 1 [27, 29, 17, 9, 57] (by decide))
  have Z1322 := (m.sepC 26 (by decide))
  have Z1343 := (m.lowC 26 0 [27, 24, 30, 18, 10] (by decide))
  have Z1344 := (m.lowC 26 0 [27, 24, 30, 18, 58] (by decide))
  have Z1345 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1346 := (m.lowC 26 0 [27, 24, 18, 10, 58] (by decide))
  have Z1347 := (m.lowC 26 0 [27, 30, 18, 10, 58] (by decide))
  have Z1349 := (m.upC 26 1 [27, 24, 30] (by decide))
  have Z1354 := (m.upC 26 1 [27, 30, 10] (by decide))
  have Z1356 := (m.upC 26 1 [27, 18, 10] (by decide))
  have Z1365 := (m.upC 26 1 [30, 18, 10] (by decide))
  have Z1370 := (m.lowC 26 1 [27, 24, 30, 18, 58] (by decide))
  have Z1371 := (m.lowC 26 1 [27, 24, 30, 10, 58] (by decide))
  have Z1372 := (m.lowC 26 1 [27, 24, 18, 10, 58] (by decide))
  have Z1373 := (m.lowC 26 1 [27, 30, 18, 10, 58] (by decide))
  have Z1374 := (m.lowC 26 1 [24, 30, 18, 10, 58] (by decide))
  have Z1403 := (m.upC 27 1 [26, 25, 19] (by decide))
  have Z1404 := (m.upC 27 1 [26, 25, 11] (by decide))
  have Z1405 := (m.upC 27 1 [26, 25, 59] (by decide))
  have Z1409 := (m.upC 27 1 [26, 19, 11] (by decide))
  have Z1410 := (m.upC 27 1 [26, 19, 59] (by decide))
  have Z1411 := (m.upC 27 1 [26, 11, 59] (by decide))
  have Z1415 := (m.upC 27 1 [25, 19, 11] (by decide))
  have Z1416 := (m.upC 27 1 [25, 19, 59] (by decide))
  have Z1417 := (m.upC 27 1 [25, 11, 59] (by decide))
  have Z1421 := (m.upC 27 1 [19, 11, 59] (by decide))
  have Z1422 := (m.lowC 27 1 [26, 25, 31, 19, 11] (by decide))
  have Z1423 := (m.lowC 27 1 [26, 25, 31, 19, 59] (by decide))
  have Z1427 := (m.lowC 27 1 [25, 31, 19, 11, 59] (by decide))
  have Z1428 := (m.sepC 28 (by decide))
  have Z1436 := (m.upC 28 0 [29, 20, 12] (by decide))
  have Z1449 := (m.lowC 28 0 [29, 30, 24, 20, 12] (by decide))
  have Z1450 := (m.lowC 28 0 [29, 30, 24, 20, 60] (by decide))
  have Z1451 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
  have Z1452 := (m.lowC 28 0 [29, 30, 20, 12, 60] (by decide))
  have Z1453 := (m.lowC 28 0 [29, 24, 20, 12, 60] (by decide))
  have Z1454 := (m.lowC 28 0 [30, 24, 20, 12, 60] (by decide))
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
  have Z1499 := (m.upC 29 0 [25, 21, 61] (by decide))
  have Z1500 := (m.upC 29 0 [25, 13, 61] (by decide))
  have Z1525 := (m.upC 29 1 [25, 21, 61] (by decide))
  have Z1526 := (m.upC 29 1 [25, 13, 61] (by decide))
  have Z1528 := (m.lowC 29 1 [28, 31, 25, 21, 13] (by decide))
  have Z1531 := (m.lowC 29 1 [28, 31, 21, 13, 61] (by decide))
  have Z1534 := (m.sepC 30 (by decide))
  have Z1535 := (m.upC 30 0 [31, 28, 26] (by decide))
  have Z1536 := (m.upC 30 0 [31, 28, 22] (by decide))
  have Z1538 := (m.upC 30 0 [31, 28, 62] (by decide))
  have Z1539 := (m.upC 30 0 [31, 26, 22] (by decide))
  have Z1540 := (m.upC 30 0 [31, 26, 14] (by decide))
  have Z1541 := (m.upC 30 0 [31, 26, 62] (by decide))
  have Z1545 := (m.upC 30 0 [28, 26, 22] (by decide))
  have Z1546 := (m.upC 30 0 [28, 26, 14] (by decide))
  have Z1547 := (m.upC 30 0 [28, 26, 62] (by decide))
  have Z1549 := (m.upC 30 0 [28, 22, 62] (by decide))
  have Z1550 := (m.upC 30 0 [28, 14, 62] (by decide))
  have Z1552 := (m.upC 30 0 [26, 22, 62] (by decide))
  have Z1553 := (m.upC 30 0 [26, 14, 62] (by decide))
  have Z1578 := (m.upC 30 1 [26, 22, 62] (by decide))
  have Z1579 := (m.upC 30 1 [26, 14, 62] (by decide))
  have Z1581 := (m.lowC 30 1 [31, 28, 26, 22, 14] (by decide))
  have Z1582 := (m.lowC 30 1 [31, 28, 26, 22, 62] (by decide))
  have Z1583 := (m.lowC 30 1 [31, 28, 26, 14, 62] (by decide))
  have Z1584 := (m.lowC 30 1 [31, 28, 22, 14, 62] (by decide))
  have Z1586 := (m.lowC 30 1 [28, 26, 22, 14, 62] (by decide))
  have Z1587 := (m.sepC 31 (by decide))
  have Z1609 := (m.lowC 31 0 [30, 29, 27, 23, 63] (by decide))
  have Z1610 := (m.lowC 31 0 [30, 29, 27, 15, 63] (by decide))
  have Z1611 := (m.lowC 31 0 [30, 29, 23, 15, 63] (by decide))
  have Z1612 := (m.lowC 31 0 [30, 27, 23, 15, 63] (by decide))
  have Z1613 := (m.lowC 31 0 [29, 27, 23, 15, 63] (by decide))
  have Z1644 := (m.upC 32 0 [33, 34, 0] (by decide))
  have Z1647 := (m.upC 32 0 [33, 36, 0] (by decide))
  have Z1649 := (m.upC 32 0 [33, 40, 0] (by decide))
  have Z1650 := (m.upC 32 0 [33, 48, 0] (by decide))
  have Z1670 := (m.upC 32 1 [33, 34, 0] (by decide))
  have Z1673 := (m.upC 32 1 [33, 36, 0] (by decide))
  have Z1676 := (m.upC 32 1 [33, 48, 0] (by decide))
  have Z1679 := (m.upC 32 1 [34, 36, 0] (by decide))
  have Z1687 := (m.lowC 32 1 [33, 34, 36, 40, 48] (by decide))
  have Z1693 := (m.sepC 33 (by decide))
  have Z1694 := (m.upC 33 0 [32, 35, 37] (by decide))
  have Z1705 := (m.upC 33 0 [35, 37, 49] (by decide))
  have Z1718 := (m.lowC 33 0 [32, 37, 41, 49, 1] (by decide))
  have Z1741 := (m.lowC 33 1 [32, 35, 37, 41, 1] (by decide))
  have Z1742 := (m.lowC 33 1 [32, 35, 37, 49, 1] (by decide))
  have Z1743 := (m.lowC 33 1 [32, 35, 41, 49, 1] (by decide))
  have Z1744 := (m.lowC 33 1 [32, 37, 41, 49, 1] (by decide))
  have Z1745 := (m.lowC 33 1 [35, 37, 41, 49, 1] (by decide))
  have Z1746 := (m.sepC 34 (by decide))
  have Z1772 := (m.lowC 34 0 [32, 38, 42, 50, 2] (by decide))
  have Z1783 := (m.upC 34 1 [32, 38, 42] (by decide))
  have Z1784 := (m.upC 34 1 [32, 38, 50] (by decide))
  have Z1786 := (m.upC 34 1 [32, 42, 50] (by decide))
  have Z1789 := (m.upC 34 1 [38, 42, 50] (by decide))
  have Z1820 := (m.lowC 35 0 [34, 33, 39, 43, 51] (by decide))
  have Z1823 := (m.lowC 35 0 [34, 33, 43, 51, 3] (by decide))
  have Z1824 := (m.lowC 35 0 [34, 39, 43, 51, 3] (by decide))
  have Z1825 := (m.lowC 35 0 [33, 39, 43, 51, 3] (by decide))
  have Z1852 := (m.sepC 36 (by decide))
  have Z1860 := (m.upC 36 0 [37, 44, 52] (by decide))
  have Z1866 := (m.upC 36 0 [38, 44, 52] (by decide))
  have Z1869 := (m.upC 36 0 [32, 44, 52] (by decide))
  have Z1880 := (m.upC 36 1 [37, 38, 44] (by decide))
  have Z1883 := (m.upC 36 1 [37, 32, 44] (by decide))
  have Z1886 := (m.upC 36 1 [37, 44, 52] (by decide))
  have Z1889 := (m.upC 36 1 [38, 32, 44] (by decide))
  have Z1892 := (m.upC 36 1 [38, 44, 52] (by decide))
  have Z1895 := (m.upC 36 1 [32, 44, 52] (by decide))
  have Z1900 := (m.lowC 36 1 [37, 38, 32, 44, 4] (by decide))
  have Z1901 := (m.lowC 36 1 [37, 38, 32, 52, 4] (by decide))
  have Z1905 := (m.sepC 37 (by decide))
  have Z1920 := (m.upC 37 0 [39, 45, 5] (by decide))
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
  have Z1967 := (m.upC 38 0 [39, 46, 6] (by decide))
  have Z1968 := (m.upC 38 0 [39, 54, 6] (by decide))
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
  have Z2013 := (m.upC 39 0 [38, 37, 47] (by decide))
  have Z2016 := (m.upC 39 0 [38, 35, 47] (by decide))
  have Z2019 := (m.upC 39 0 [38, 47, 55] (by decide))
  have Z2022 := (m.upC 39 0 [37, 35, 47] (by decide))
  have Z2023 := (m.upC 39 0 [37, 35, 55] (by decide))
  have Z2025 := (m.upC 39 0 [37, 47, 55] (by decide))
  have Z2028 := (m.upC 39 0 [35, 47, 55] (by decide))
  have Z2059 := (m.lowC 39 1 [38, 37, 35, 47, 7] (by decide))
  have Z2064 := (m.sepC 40 (by decide))
  have Z2081 := (m.upC 40 0 [44, 32, 56] (by decide))
  have Z2083 := (m.upC 40 0 [44, 56, 8] (by decide))
  have Z2102 := (m.upC 40 1 [42, 44, 56] (by decide))
  have Z2104 := (m.upC 40 1 [42, 32, 56] (by decide))
  have Z2106 := (m.upC 40 1 [42, 56, 8] (by decide))
  have Z2107 := (m.upC 40 1 [44, 32, 56] (by decide))
  have Z2109 := (m.upC 40 1 [44, 56, 8] (by decide))
  have Z2170 := (m.sepC 42 (by decide))
  have Z2198 := (m.upC 42 1 [43, 40, 34] (by decide))
  have Z2201 := (m.upC 42 1 [43, 46, 34] (by decide))
  have Z2203 := (m.upC 42 1 [43, 46, 10] (by decide))
  have Z2205 := (m.upC 42 1 [43, 34, 10] (by decide))
  have Z2209 := (m.upC 42 1 [40, 46, 10] (by decide))
  have Z2214 := (m.upC 42 1 [46, 34, 10] (by decide))
  have Z2217 := (m.lowC 42 1 [43, 40, 46, 34, 58] (by decide))
  have Z2219 := (m.lowC 42 1 [43, 40, 46, 58, 10] (by decide))
  have Z2220 := (m.lowC 42 1 [43, 40, 34, 58, 10] (by decide))
  have Z2222 := (m.lowC 42 1 [40, 46, 34, 58, 10] (by decide))
  have Z2259 := (m.upC 43 1 [42, 59, 11] (by decide))
  have Z2275 := (m.lowC 43 1 [41, 47, 35, 59, 11] (by decide))
  have Z2276 := (m.sepC 44 (by decide))
  have Z2277 := (m.upC 44 0 [45, 46, 40] (by decide))
  have Z2278 := (m.upC 44 0 [45, 46, 36] (by decide))
  have Z2280 := (m.upC 44 0 [45, 46, 12] (by decide))
  have Z2281 := (m.upC 44 0 [45, 40, 36] (by decide))
  have Z2283 := (m.upC 44 0 [45, 40, 12] (by decide))
  have Z2297 := (m.lowC 44 0 [45, 46, 40, 36, 60] (by decide))
  have Z2299 := (m.lowC 44 0 [45, 46, 40, 60, 12] (by decide))
  have Z2300 := (m.lowC 44 0 [45, 46, 36, 60, 12] (by decide))
  have Z2301 := (m.lowC 44 0 [45, 40, 36, 60, 12] (by decide))
  have Z2302 := (m.lowC 44 0 [46, 40, 36, 60, 12] (by decide))
  have Z2303 := (m.upC 44 1 [45, 46, 40] (by decide))
  have Z2304 := (m.upC 44 1 [45, 46, 36] (by decide))
  have Z2305 := (m.upC 44 1 [45, 46, 60] (by decide))
  have Z2307 := (m.upC 44 1 [45, 40, 36] (by decide))
  have Z2311 := (m.upC 44 1 [45, 36, 12] (by decide))
  have Z2318 := (m.upC 44 1 [46, 60, 12] (by decide))
  have Z2323 := (m.lowC 44 1 [45, 46, 40, 36, 60] (by decide))
  have Z2324 := (m.lowC 44 1 [45, 46, 40, 36, 12] (by decide))
  have Z2325 := (m.lowC 44 1 [45, 46, 40, 60, 12] (by decide))
  have Z2326 := (m.lowC 44 1 [45, 46, 36, 60, 12] (by decide))
  have Z2327 := (m.lowC 44 1 [45, 40, 36, 60, 12] (by decide))
  have Z2328 := (m.lowC 44 1 [46, 40, 36, 60, 12] (by decide))
  have Z2329 := (m.sepC 45 (by decide))
  have Z2331 := (m.upC 45 0 [44, 47, 37] (by decide))
  have Z2332 := (m.upC 45 0 [44, 47, 61] (by decide))
  have Z2333 := (m.upC 45 0 [44, 47, 13] (by decide))
  have Z2337 := (m.upC 45 0 [44, 37, 61] (by decide))
  have Z2339 := (m.upC 45 0 [44, 61, 13] (by decide))
  have Z2343 := (m.upC 45 0 [47, 37, 61] (by decide))
  have Z2345 := (m.upC 45 0 [47, 61, 13] (by decide))
  have Z2354 := (m.lowC 45 0 [44, 41, 37, 61, 13] (by decide))
  have Z2363 := (m.upC 45 1 [44, 37, 61] (by decide))
  have Z2365 := (m.upC 45 1 [44, 61, 13] (by decide))
  have Z2377 := (m.lowC 45 1 [44, 47, 41, 37, 13] (by decide))
  have Z2381 := (m.lowC 45 1 [47, 41, 37, 61, 13] (by decide))
  have Z2382 := (m.sepC 46 (by decide))
  have Z2384 := (m.upC 46 0 [47, 44, 38] (by decide))
  have Z2385 := (m.upC 46 0 [47, 44, 62] (by decide))
  have Z2386 := (m.upC 46 0 [47, 44, 14] (by decide))
  have Z2390 := (m.upC 46 0 [47, 38, 62] (by decide))
  have Z2392 := (m.upC 46 0 [47, 62, 14] (by decide))
  have Z2396 := (m.upC 46 0 [44, 38, 62] (by decide))
  have Z2398 := (m.upC 46 0 [44, 62, 14] (by decide))
  have Z2419 := (m.upC 46 1 [44, 42, 38] (by decide))
  have Z2420 := (m.upC 46 1 [44, 42, 62] (by decide))
  have Z2421 := (m.upC 46 1 [44, 42, 14] (by decide))
  have Z2422 := (m.upC 46 1 [44, 38, 62] (by decide))
  have Z2425 := (m.upC 46 1 [42, 38, 62] (by decide))
  have Z2427 := (m.upC 46 1 [42, 62, 14] (by decide))
  have Z2432 := (m.lowC 46 1 [47, 44, 38, 62, 14] (by decide))
  have Z2439 := (m.upC 47 0 [46, 45, 15] (by decide))
  have Z2456 := (m.lowC 47 0 [46, 45, 43, 39, 63] (by decide))
  have Z2458 := (m.lowC 47 0 [46, 45, 43, 63, 15] (by decide))
  have Z2460 := (m.lowC 47 0 [46, 43, 39, 63, 15] (by decide))
  have Z2461 := (m.lowC 47 0 [45, 43, 39, 63, 15] (by decide))
  have Z2493 := (m.upC 48 0 [49, 52, 56] (by decide))
  have Z2496 := (m.upC 48 0 [49, 56, 32] (by decide))
  have Z2497 := (m.upC 48 0 [49, 56, 16] (by decide))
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
  have Z2541 := (m.sepC 49 (by decide))
  have Z2548 := (m.upC 49 0 [48, 53, 17] (by decide))
  have Z2560 := (m.upC 49 0 [53, 33, 17] (by decide))
  have Z2562 := (m.lowC 49 0 [48, 51, 53, 57, 33] (by decide))
  have Z2563 := (m.lowC 49 0 [48, 51, 53, 57, 17] (by decide))
  have Z2567 := (m.lowC 49 0 [51, 53, 57, 33, 17] (by decide))
  have Z2570 := (m.upC 49 1 [48, 51, 33] (by decide))
  have Z2583 := (m.upC 49 1 [51, 33, 17] (by decide))
  have Z2588 := (m.lowC 49 1 [48, 51, 53, 57, 33] (by decide))
  have Z2589 := (m.lowC 49 1 [48, 51, 53, 57, 17] (by decide))
  have Z2591 := (m.lowC 49 1 [48, 51, 57, 33, 17] (by decide))
  have Z2592 := (m.lowC 49 1 [48, 53, 57, 33, 17] (by decide))
  have Z2593 := (m.lowC 49 1 [51, 53, 57, 33, 17] (by decide))
  have Z2594 := (m.sepC 50 (by decide))
  have Z2623 := (m.upC 50 1 [51, 48, 34] (by decide))
  have Z2624 := (m.upC 50 1 [51, 48, 18] (by decide))
  have Z2626 := (m.upC 50 1 [51, 54, 34] (by decide))
  have Z2630 := (m.upC 50 1 [51, 34, 18] (by decide))
  have Z2632 := (m.upC 50 1 [48, 54, 34] (by decide))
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
  have Z2699 := (m.lowC 51 1 [49, 55, 59, 35, 19] (by decide))
  have Z2700 := (m.sepC 52 (by decide))
  have Z2704 := (m.upC 52 0 [53, 54, 20] (by decide))
  have Z2707 := (m.upC 52 0 [53, 48, 20] (by decide))
  have Z2713 := (m.upC 52 0 [54, 48, 20] (by decide))
  have Z2716 := (m.upC 52 0 [54, 36, 20] (by decide))
  have Z2719 := (m.upC 52 0 [48, 36, 20] (by decide))
  have Z2721 := (m.lowC 52 0 [53, 54, 48, 60, 36] (by decide))
  have Z2723 := (m.lowC 52 0 [53, 54, 48, 36, 20] (by decide))
  have Z2724 := (m.lowC 52 0 [53, 54, 60, 36, 20] (by decide))
  have Z2725 := (m.lowC 52 0 [53, 48, 60, 36, 20] (by decide))
  have Z2729 := (m.upC 52 1 [53, 54, 36] (by decide))
  have Z2747 := (m.lowC 52 1 [53, 54, 48, 60, 36] (by decide))
  have Z2748 := (m.lowC 52 1 [53, 54, 48, 60, 20] (by decide))
  have Z2750 := (m.lowC 52 1 [53, 54, 60, 36, 20] (by decide))
  have Z2751 := (m.lowC 52 1 [53, 48, 60, 36, 20] (by decide))
  have Z2752 := (m.lowC 52 1 [54, 48, 60, 36, 20] (by decide))
  have Z2753 := (m.sepC 53 (by decide))
  have Z2754 := (m.upC 53 0 [52, 55, 49] (by decide))
  have Z2755 := (m.upC 53 0 [52, 55, 61] (by decide))
  have Z2756 := (m.upC 53 0 [52, 55, 37] (by decide))
  have Z2758 := (m.upC 53 0 [52, 49, 61] (by decide))
  have Z2759 := (m.upC 53 0 [52, 49, 37] (by decide))
  have Z2760 := (m.upC 53 0 [52, 49, 21] (by decide))
  have Z2764 := (m.upC 53 0 [55, 49, 61] (by decide))
  have Z2765 := (m.upC 53 0 [55, 49, 37] (by decide))
  have Z2766 := (m.upC 53 0 [55, 49, 21] (by decide))
  have Z2767 := (m.upC 53 0 [55, 61, 37] (by decide))
  have Z2768 := (m.upC 53 0 [55, 61, 21] (by decide))
  have Z2776 := (m.lowC 53 0 [52, 55, 49, 37, 21] (by decide))
  have Z2777 := (m.lowC 53 0 [52, 55, 61, 37, 21] (by decide))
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
  have Z2805 := (m.lowC 53 1 [55, 49, 61, 37, 21] (by decide))
  have Z2806 := (m.sepC 54 (by decide))
  have Z2808 := (m.upC 54 0 [55, 52, 62] (by decide))
  have Z2809 := (m.upC 54 0 [55, 52, 38] (by decide))
  have Z2810 := (m.upC 54 0 [55, 52, 22] (by decide))
  have Z2814 := (m.upC 54 0 [55, 62, 38] (by decide))
  have Z2815 := (m.upC 54 0 [55, 62, 22] (by decide))
  have Z2821 := (m.upC 54 0 [52, 62, 22] (by decide))
  have Z2829 := (m.lowC 54 0 [55, 52, 50, 38, 22] (by decide))
  have Z2831 := (m.lowC 54 0 [55, 50, 62, 38, 22] (by decide))
  have Z2832 := (m.lowC 54 0 [52, 50, 62, 38, 22] (by decide))
  have Z2833 := (m.upC 54 1 [55, 52, 50] (by decide))
  have Z2834 := (m.upC 54 1 [55, 52, 62] (by decide))
  have Z2835 := (m.upC 54 1 [55, 52, 38] (by decide))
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
  have Z2856 := (m.lowC 54 1 [55, 52, 62, 38, 22] (by decide))
  have Z2859 := (m.sepC 55 (by decide))
  have Z2863 := (m.upC 55 0 [54, 53, 23] (by decide))
  have Z2880 := (m.lowC 55 0 [54, 53, 51, 63, 39] (by decide))
  have Z2881 := (m.lowC 55 0 [54, 53, 51, 63, 23] (by decide))
  have Z2884 := (m.lowC 55 0 [54, 51, 63, 39, 23] (by decide))
  have Z2885 := (m.lowC 55 0 [53, 51, 63, 39, 23] (by decide))
  have Z2887 := (m.upC 55 1 [54, 53, 63] (by decide))
  have Z2906 := (m.lowC 55 1 [54, 53, 51, 63, 39] (by decide))
  have Z2907 := (m.lowC 55 1 [54, 53, 51, 63, 23] (by decide))
  have Z2908 := (m.lowC 55 1 [54, 53, 51, 39, 23] (by decide))
  have Z2909 := (m.lowC 55 1 [54, 53, 63, 39, 23] (by decide))
  have Z2910 := (m.lowC 55 1 [54, 51, 63, 39, 23] (by decide))
  have Z2911 := (m.lowC 55 1 [53, 51, 63, 39, 23] (by decide))
  have Z2912 := (m.pinC 56 0 (by decide))
  have Z2913 := (m.pinC 56 1 (by decide))
  have Z2919 := (m.upC 56 0 [58, 60] (by decide))
  have Z2920 := (m.upC 56 0 [58, 48] (by decide))
  have Z2921 := (m.upC 56 0 [58, 40] (by decide))
  have Z2922 := (m.upC 56 0 [58, 24] (by decide))
  have Z2923 := (m.upC 56 0 [60, 48] (by decide))
  have Z2924 := (m.upC 56 0 [60, 40] (by decide))
  have Z2926 := (m.upC 56 0 [48, 40] (by decide))
  have Z2927 := (m.upC 56 0 [48, 24] (by decide))
  have Z2928 := (m.upC 56 0 [40, 24] (by decide))
  have Z2929 := (m.lowC 56 0 [57, 58, 60, 48, 40, 24] (by decide))
  have Z2939 := (m.upC 56 1 [60, 48] (by decide))
  have Z2940 := (m.upC 56 1 [60, 40] (by decide))
  have Z2941 := (m.upC 56 1 [60, 24] (by decide))
  have Z2942 := (m.upC 56 1 [48, 40] (by decide))
  have Z2943 := (m.upC 56 1 [48, 24] (by decide))
  have Z2944 := (m.upC 56 1 [40, 24] (by decide))
  have Z2945 := (m.lowC 56 1 [57, 58, 60, 48, 40, 24] (by decide))
  have Z3000 := (m.upC 58 0 [59, 56, 62] (by decide))
  have Z3003 := (m.upC 58 0 [59, 56, 26] (by decide))
  have Z3012 := (m.upC 58 0 [56, 62, 26] (by decide))
  have Z3039 := (m.upC 58 1 [56, 50, 42] (by decide))
  have Z3052 := (m.sepC 59 (by decide))
  have Z3073 := (m.lowC 59 0 [58, 57, 63, 51, 43] (by decide))
  have Z3074 := (m.lowC 59 0 [58, 57, 63, 51, 27] (by decide))
  have Z3075 := (m.lowC 59 0 [58, 57, 63, 43, 27] (by decide))
  have Z3078 := (m.lowC 59 0 [57, 63, 51, 43, 27] (by decide))
  have Z3095 := (m.upC 59 1 [63, 51, 43] (by decide))
  have Z3096 := (m.upC 59 1 [63, 51, 27] (by decide))
  have Z3097 := (m.upC 59 1 [63, 43, 27] (by decide))
  have Z3098 := (m.upC 59 1 [51, 43, 27] (by decide))
  have Z3099 := (m.lowC 59 1 [58, 57, 63, 51, 43] (by decide))
  have Z3100 := (m.lowC 59 1 [58, 57, 63, 51, 27] (by decide))
  have Z3101 := (m.lowC 59 1 [58, 57, 63, 43, 27] (by decide))
  have Z3102 := (m.lowC 59 1 [58, 57, 51, 43, 27] (by decide))
  have Z3105 := (m.sepC 60 (by decide))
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
  have Z3132 := (m.upC 60 1 [61, 62, 56] (by decide))
  have Z3136 := (m.upC 60 1 [61, 56, 52] (by decide))
  have Z3137 := (m.upC 60 1 [61, 56, 44] (by decide))
  have Z3142 := (m.upC 60 1 [62, 56, 52] (by decide))
  have Z3143 := (m.upC 60 1 [62, 56, 44] (by decide))
  have Z3148 := (m.upC 60 1 [56, 52, 44] (by decide))
  have Z3155 := (m.lowC 60 1 [61, 62, 52, 44, 28] (by decide))
  have Z3158 := (m.sepC 61 (by decide))
  have Z3179 := (m.lowC 61 0 [60, 63, 57, 53, 45] (by decide))
  have Z3180 := (m.lowC 61 0 [60, 63, 57, 53, 29] (by decide))
  have Z3181 := (m.lowC 61 0 [60, 63, 57, 45, 29] (by decide))
  have Z3182 := (m.lowC 61 0 [60, 63, 53, 45, 29] (by decide))
  have Z3184 := (m.lowC 61 0 [63, 57, 53, 45, 29] (by decide))
  have Z3186 := (m.upC 61 1 [60, 63, 53] (by decide))
  have Z3187 := (m.upC 61 1 [60, 63, 45] (by decide))
  have Z3188 := (m.upC 61 1 [60, 63, 29] (by decide))
  have Z3198 := (m.upC 61 1 [63, 53, 45] (by decide))
  have Z3200 := (m.upC 61 1 [63, 45, 29] (by decide))
  have Z3205 := (m.lowC 61 1 [60, 63, 57, 53, 45] (by decide))
  have Z3206 := (m.lowC 61 1 [60, 63, 57, 53, 29] (by decide))
  have Z3207 := (m.lowC 61 1 [60, 63, 57, 45, 29] (by decide))
  have Z3209 := (m.lowC 61 1 [60, 57, 53, 45, 29] (by decide))
  have Z3210 := (m.lowC 61 1 [63, 57, 53, 45, 29] (by decide))
  have Z3211 := (m.sepC 62 (by decide))
  have Z3225 := (m.upC 62 0 [60, 54, 46] (by decide))
  have Z3231 := (m.upC 62 0 [54, 46, 30] (by decide))
  have Z3232 := (m.lowC 62 0 [63, 60, 58, 54, 46] (by decide))
  have Z3233 := (m.lowC 62 0 [63, 60, 58, 54, 30] (by decide))
  have Z3234 := (m.lowC 62 0 [63, 60, 58, 46, 30] (by decide))
  have Z3235 := (m.lowC 62 0 [63, 60, 54, 46, 30] (by decide))
  have Z3239 := (m.upC 62 1 [63, 60, 54] (by decide))
  have Z3240 := (m.upC 62 1 [63, 60, 46] (by decide))
  have Z3241 := (m.upC 62 1 [63, 60, 30] (by decide))
  have Z3245 := (m.upC 62 1 [63, 54, 46] (by decide))
  have Z3246 := (m.upC 62 1 [63, 54, 30] (by decide))
  have Z3247 := (m.upC 62 1 [63, 46, 30] (by decide))
  have Z3251 := (m.upC 62 1 [60, 54, 46] (by decide))
  have Z3252 := (m.upC 62 1 [60, 54, 30] (by decide))
  have Z3253 := (m.upC 62 1 [60, 46, 30] (by decide))
  have Z3258 := (m.lowC 62 1 [63, 60, 58, 54, 46] (by decide))
  have Z3259 := (m.lowC 62 1 [63, 60, 58, 54, 30] (by decide))
  have Z3260 := (m.lowC 62 1 [63, 60, 58, 46, 30] (by decide))
  have Z3262 := (m.lowC 62 1 [63, 58, 54, 46, 30] (by decide))
  have Z3263 := (m.lowC 62 1 [60, 58, 54, 46, 30] (by decide))
  have Z3291 := (m.upC 63 1 [62, 61, 59] (by decide))
  have Z3292 := (m.upC 63 1 [62, 61, 55] (by decide))
  have Z3295 := (m.upC 63 1 [62, 59, 55] (by decide))
  have Z3301 := (m.upC 63 1 [61, 59, 55] (by decide))
  have Z3313 := (m.lowC 63 1 [62, 61, 59, 47, 31] (by decide))
  have Z3314 := (m.lowC 63 1 [62, 61, 55, 47, 31] (by decide))
  have Z3315 := (m.lowC 63 1 [62, 59, 55, 47, 31] (by decide))
  have Z3316 := (m.lowC 63 1 [61, 59, 55, 47, 31] (by decide))
  have Z3317 := (m.bitC 0 0 (by decide))
  have Z3318 := (m.conC 0 (by decide))
  have Z3319 := (m.bitC 0 1 (by decide))
  have Z3320 := (m.conC 1 (by decide))
  have Z3321 := (m.bitC 0 2 (by decide))
  have Z3325 := (m.bitC 0 4 (by decide))
  have Z3328 := (m.conC 5 (by decide))
  have Z3331 := (m.conC 7 (by decide))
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
  have Z3415 := (m.bitC 9 2 (by decide))
  have Z3424 := (m.bitC 10 1 (by decide))
  have Z3425 := (m.bitC 10 2 (by decide))
  have Z3427 := (m.bitC 10 3 (by decide))
  have Z3434 := (m.bitC 11 2 (by decide))
  have Z3437 := (m.bitC 11 4 (by decide))
  have Z3439 := (m.bitC 11 5 (by decide))
  have Z3441 := (m.bitC 12 0 (by decide))
  have Z3443 := (m.bitC 12 1 (by decide))
  have Z3445 := (m.bitC 12 2 (by decide))
  have Z3446 := (m.bitC 12 3 (by decide))
  have Z3477 := (m.bitC 16 0 (by decide))
  have Z3489 := (m.bitC 17 1 (by decide))
  have Z3491 := (m.bitC 17 2 (by decide))
  have Z3495 := (m.bitC 17 4 (by decide))
  have Z3500 := (m.bitC 18 1 (by decide))
  have Z3505 := (m.bitC 18 4 (by decide))
  have Z3510 := (m.bitC 19 2 (by decide))
  have Z3512 := (m.bitC 19 3 (by decide))
  have Z3515 := (m.bitC 19 5 (by decide))
  have Z3517 := (m.bitC 20 0 (by decide))
  have Z3519 := (m.bitC 20 1 (by decide))
  have Z3521 := (m.bitC 20 2 (by decide))
  have Z3524 := (m.bitC 20 4 (by decide))
  have Z3531 := (m.bitC 21 3 (by decide))
  have Z3534 := (m.bitC 21 5 (by decide))
  have Z3563 := (m.bitC 25 0 (by decide))
  have Z3564 := (m.bitC 25 1 (by decide))
  have Z3566 := (m.bitC 25 2 (by decide))
  have Z3568 := (m.bitC 25 3 (by decide))
  have Z3570 := (m.bitC 25 5 (by decide))
  have Z3572 := (m.bitC 26 0 (by decide))
  have Z3574 := (m.bitC 26 1 (by decide))
  have Z3575 := (m.bitC 26 2 (by decide))
  have Z3577 := (m.bitC 26 3 (by decide))
  have Z3579 := (m.bitC 26 5 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3591 := (m.bitC 28 1 (by decide))
  have Z3593 := (m.bitC 28 2 (by decide))
  have Z3596 := (m.bitC 28 5 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3614 := (m.bitC 31 0 (by decide))
  have Z3615 := (m.bitC 31 1 (by decide))
  have Z3616 := (m.bitC 31 2 (by decide))
  have Z3617 := (m.bitC 31 3 (by decide))
  have Z3618 := (m.bitC 31 4 (by decide))
  have Z3619 := (m.bitC 31 5 (by decide))
  have Z3620 := (m.conC 11 (by decide))
  have Z3632 := (m.bitC 33 0 (by decide))
  have Z3635 := (m.bitC 33 2 (by decide))
  have Z3642 := (m.bitC 34 0 (by decide))
  have Z3654 := (m.bitC 35 2 (by decide))
  have Z3656 := (m.bitC 35 3 (by decide))
  have Z3658 := (m.bitC 35 4 (by decide))
  have Z3675 := (m.bitC 37 3 (by decide))
  have Z3735 := (m.bitC 44 1 (by decide))
  have Z3743 := (m.bitC 45 1 (by decide))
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
  have Z3783 := (m.bitC 49 5 (by decide))
  have Z3801 := (m.bitC 52 0 (by decide))
  have Z3803 := (m.bitC 52 1 (by decide))
  have Z3806 := (m.bitC 52 3 (by decide))
  have Z3809 := (m.bitC 52 5 (by decide))
  have Z3816 := (m.bitC 53 4 (by decide))
  have Z3817 := (m.bitC 53 5 (by decide))
  have Z3821 := (m.bitC 54 2 (by decide))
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
  have Z3917 := (m.pairC 1 0 41 0 (by decide))
  have Z3918 := (m.pairC 1 1 41 0 (by decide))
  have Z3957 := (m.pairC 2 0 41 0 (by decide))
  have Z3958 := (m.pairC 2 1 41 0 (by decide))
  have Z3993 := (m.pairC 7 0 41 0 (by decide))
  have Z3994 := (m.pairC 7 1 41 0 (by decide))
  have Z4015 := (m.pairC 11 0 19 0 (by decide))
  have Z4016 := (m.pairC 11 0 25 0 (by decide))
  have Z4017 := (m.pairC 11 0 26 0 (by decide))
  have Z4021 := (m.pairC 11 0 41 0 (by decide))
  have Z4023 := (m.pairC 11 0 44 0 (by decide))
  have Z4025 := (m.pairC 11 0 49 0 (by decide))
  have Z4027 := (m.pairC 11 0 52 0 (by decide))
  have Z4028 := (m.pairC 11 0 55 0 (by decide))
  have Z4029 := (m.pairC 11 0 59 0 (by decide))
  have Z4030 := (m.pairC 11 0 61 0 (by decide))
  have Z4031 := (m.pairC 11 0 62 0 (by decide))
  have Z4032 := (m.pairC 19 0 25 0 (by decide))
  have Z4033 := (m.pairC 19 0 26 0 (by decide))
  have Z4037 := (m.pairC 19 0 41 0 (by decide))
  have Z4039 := (m.pairC 19 0 44 0 (by decide))
  have Z4041 := (m.pairC 19 0 49 0 (by decide))
  have Z4043 := (m.pairC 19 0 52 0 (by decide))
  have Z4045 := (m.pairC 19 0 59 0 (by decide))
  have Z4046 := (m.pairC 19 0 61 0 (by decide))
  have Z4047 := (m.pairC 19 0 62 0 (by decide))
  have Z4048 := (m.pairC 25 0 26 0 (by decide))
  have Z4052 := (m.pairC 25 0 41 0 (by decide))
  have Z4054 := (m.pairC 25 0 44 0 (by decide))
  have Z4056 := (m.pairC 25 0 49 0 (by decide))
  have Z4058 := (m.pairC 25 0 52 0 (by decide))
  have Z4059 := (m.pairC 25 0 55 0 (by decide))
  have Z4060 := (m.pairC 25 0 59 0 (by decide))
  have Z4061 := (m.pairC 25 0 61 0 (by decide))
  have Z4062 := (m.pairC 25 0 62 0 (by decide))
  have Z4066 := (m.pairC 26 0 41 0 (by decide))
  have Z4070 := (m.pairC 26 0 49 0 (by decide))
  have Z4072 := (m.pairC 26 0 52 0 (by decide))
  have Z4073 := (m.pairC 26 0 55 0 (by decide))
  have Z4074 := (m.pairC 26 0 59 0 (by decide))
  have Z4075 := (m.pairC 26 0 61 0 (by decide))
  have Z4076 := (m.pairC 26 0 62 0 (by decide))
  have Z4102 := (m.pairC 35 0 41 0 (by decide))
  have Z4114 := (m.pairC 41 0 44 0 (by decide))
  have Z4116 := (m.pairC 41 0 49 0 (by decide))
  have Z4118 := (m.pairC 41 0 52 0 (by decide))
  have Z4119 := (m.pairC 41 0 55 0 (by decide))
  have Z4120 := (m.pairC 41 0 59 0 (by decide))
  have Z4121 := (m.pairC 41 0 61 0 (by decide))
  have Z4122 := (m.pairC 41 0 62 0 (by decide))
  have Z4135 := (m.pairC 44 0 52 0 (by decide))
  have Z4136 := (m.pairC 44 0 55 0 (by decide))
  have Z4137 := (m.pairC 44 0 59 0 (by decide))
  have Z4138 := (m.pairC 44 0 61 0 (by decide))
  have Z4139 := (m.pairC 44 0 62 0 (by decide))
  have Z4148 := (m.pairC 49 0 52 0 (by decide))
  have Z4149 := (m.pairC 49 0 55 0 (by decide))
  have Z4150 := (m.pairC 49 0 59 0 (by decide))
  have Z4151 := (m.pairC 49 0 61 0 (by decide))
  have Z4152 := (m.pairC 49 0 62 0 (by decide))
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
  intro h28 h29 h32 h42 h44 h48 h52 h58 h64 h100 h106 h107 h112 h115 h122
  have u28 := negOk (f:=f) (i:=28) (fun eq => h28 ((cell (p:=z) (x:=27) (s:=0) (by decide) (by decide)).mp eq))
  have u29 := posOk (f:=f) (i:=29) ((cell (p:=z) (x:=28) (s:=0) (by decide) (by decide)).mpr h29)
  have u32 := posOk (f:=f) (i:=32) ((cell (p:=z) (x:=31) (s:=0) (by decide) (by decide)).mpr h32)
  have u42 := negOk (f:=f) (i:=42) (fun eq => h42 ((cell (p:=z) (x:=41) (s:=0) (by decide) (by decide)).mp eq))
  have u44 := negOk (f:=f) (i:=44) (fun eq => h44 ((cell (p:=z) (x:=43) (s:=0) (by decide) (by decide)).mp eq))
  have u48 := posOk (f:=f) (i:=48) ((cell (p:=z) (x:=47) (s:=0) (by decide) (by decide)).mpr h48)
  have u52 := negOk (f:=f) (i:=52) (fun eq => h52 ((cell (p:=z) (x:=51) (s:=0) (by decide) (by decide)).mp eq))
  have u58 := negOk (f:=f) (i:=58) (fun eq => h58 ((cell (p:=z) (x:=57) (s:=0) (by decide) (by decide)).mp eq))
  have u64 := negOk (f:=f) (i:=64) (fun eq => h64 ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mp eq))
  have u100 := negOk (f:=f) (i:=100) (fun eq => h100 ((cell (p:=z) (x:=35) (s:=1) (by decide) (by decide)).mp eq))
  have u106 := negOk (f:=f) (i:=106) (fun eq => h106 ((cell (p:=z) (x:=41) (s:=1) (by decide) (by decide)).mp eq))
  have u107 := posOk (f:=f) (i:=107) ((cell (p:=z) (x:=42) (s:=1) (by decide) (by decide)).mpr h107)
  have u112 := negOk (f:=f) (i:=112) (fun eq => h112 ((cell (p:=z) (x:=47) (s:=1) (by decide) (by decide)).mp eq))
  have u115 := posOk (f:=f) (i:=115) ((cell (p:=z) (x:=50) (s:=1) (by decide) (by decide)).mpr h115)
  have u122 := negOk (f:=f) (i:=122) (fun eq => h122 ((cell (p:=z) (x:=57) (s:=1) (by decide) (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u6 := Z247
  have u70 := Z248
  have u7 := Z281
  have u71 := Z282
  have u93 := (R u29 Z1428 29)
  have u96 := (R u32 Z1587 32)
  have u43 := (R u107 Z2170 107)
  have u51 := (R u115 Z2594 115)
  have u57 := Z2912
  have u121 := Z2913
  have u123 := (R u121 (R u115 (R u107 Z3039 107) 115) 121)
  have u5 := Z3893
  have u69 := Z3894
  have u2 := (R (R Z3917 u42 42) u106 106)
  have u66 := (R (R Z3918 u42 42) u106 106)
  have u3 := (R (R Z3957 u42 42) u106 106)
  have u67 := (R (R Z3958 u42 42) u106 106)
  have u8 := (R (R Z3993 u42 42) u106 106)
  have u72 := (R (R Z3994 u42 42) u106 106)
  have u36 := (R (R (R Z4102 u42 42) u100 100) u106 106)
  have good : Claims4 f s2454486 := ⟨⟨⟨⟨⟨(R u1 Z15 1),(R Z1317 u122 122),(R (R Z2563 u52 52) u58 58),Z3495⟩,⟨Z578,(R u32 Z1540 32),Z2782,Z3824⟩,⟨(R u65 Z830 65),(R u6 Z1924 6),(R u57 Z2928 57),(R (R Z4066 u42 42) u106 106)⟩,⟨(R u6 Z1065 6),Z2302,(R Z3234 u64 64),(R u6 Z1065 6)⟩⟩,⟨⟨(R u7 Z295 7),(R Z1371 u123 123),(R (R u115 Z2641 115) u123 123),Z3570⟩,⟨(R u6 Z647 6),(R (R u32 (R Z1609 u28 28) 32) u64 64),Z2805,Z3862⟩,⟨Z880,(R u71 Z1988 71),(R (R (R (R (R Z3078 u28 28) u44 44) u52 52) u58 58) u64 64),Z4137⟩,⟨(R u70 Z1103 70),(R u48 Z2333 48),Z3291,(R u70 Z1103 70)⟩⟩,⟨⟨(R u65 Z411 65),(R Z1427 u96 96),Z2700,Z3619⟩,⟨(R u7 Z688 7),(R u36 Z1705 36),(R u115 Z2839 115),Z3884⟩,⟨(R u115 Z937 115),(R u48 (R u36 Z2028 36) 48),(R u57 (R u29 Z3118 29) 57),Z4166⟩,⟨(R u71 Z1152 71),Z2396,Z3333,(R u71 Z1152 71)⟩⟩,⟨⟨(R u107 Z504 107),(R u29 Z1490 29),Z2753,Z3762⟩,⟨Z735,(R (R (R u36 Z1825 36) u44 44) u52 52),(R (R Z2885 u52 52) u64 64),(R (R Z4037 u42 42) u106 106)⟩,⟨Z1001,(R (R u107 Z2217 107) u123 123),(R (R Z3184 u58 58) u64 64),Z1001⟩,⟨(R u57 Z1225 57),(R u57 Z2497 57),Z3388,(R u57 Z1225 57)⟩⟩⟩,⟨⟨⟨(R u65 Z33 65),(R Z1321 u122 122),(R Z2588 u122 122),Z3512⟩,⟨(R u29 Z599 29),(R u29 Z1547 29),Z2786,Z3828⟩,⟨Z845,(R u70 Z1938 70),(R u121 Z2941 121),Z4074⟩,⟨(R u6 Z1074 6),Z2307,Z3241,(R u6 Z1074 6)⟩⟩,⟨⟨(R u71 Z313 71),Z1403,(R (R u115 Z2646 115) u123 123),Z3577⟩,⟨(R u6 Z653 6),(R (R u32 (R Z1613 u28 28) 32) u64 64),Z2810,Z3868⟩,⟨Z889,(R u71 Z1997 71),Z3098,Z4149⟩,⟨(R u7 Z1122 7),(R u48 Z2345 48),(R (R Z3313 u96 96) u112 112),(R u7 Z1122 7)⟩⟩,⟨⟨Z433,(R u29 Z1451 29),Z2716,Z3642⟩,⟨(R u7 Z697 7),(R (R (R Z1743 u66 66) u100 100) u106 106),(R u115 Z2844 115),Z4016⟩,⟨Z951,(R u57 Z2083 57),(R u121 Z3132 121),Z951⟩,⟨Z1158,(R u107 Z2421 107),Z3341,Z1158⟩⟩,⟨⟨(R u107 Z516 107),(R u32 Z1494 32),Z2758,Z3776⟩,⟨(R u48 (R u32 Z758 32) 48),Z1869,Z2908,Z4045⟩,⟨(R u29 Z1013 29),(R u107 Z2259 107),Z3198,(R u29 Z1013 29)⟩,⟨(R u57 (R u29 Z1234 29) 57),(R u121 Z2519 121),Z3425,(R u57 (R u29 Z1234 29) 57)⟩⟩⟩,⟨⟨⟨(R (R (R Z162 u2 2) u3 3) u8 8),(R Z1345 u28 28),(R Z2593 u122 122),Z3521⟩,⟨Z613,Z1553,Z2791,Z3835⟩,⟨Z858,(R u70 Z1946 70),(R (R (R u121 Z2945 121) u122 122) u123 123),(R (R Z4116 u42 42) u106 106)⟩,⟨(R u70 Z1086 70),Z2324,Z3251,(R u70 Z1086 70)⟩⟩,⟨⟨(R u1 Z379 1),Z1410,(R u115 Z2678 115),Z3593⟩,⟨(R u70 Z668 70),(R u1 Z1650 1),(R Z2829 u51 51),Z3876⟩,⟨Z898,(R u71 Z2003 71),(R (R Z3102 u122 122) u123 123),Z4158⟩,⟨(R u7 Z1129 7),(R (R Z2377 u106 106) u112 112),Z3317,(R u7 Z1129 7)⟩⟩,⟨⟨Z459,Z1481,Z2724,Z3675⟩,⟨(R u71 Z720 71),(R (R (R Z1772 u3 3) u43 43) u51 51),(R u115 Z2849 115),Z4025⟩,⟨(R (R Z977 u28 28) u52 52),(R u121 Z2107 121),(R u121 Z3143 121),(R (R Z977 u28 28) u52 52)⟩,⟨(R u32 Z1174 32),(R Z2432 u112 112),Z3375,(R u32 Z1174 32)⟩⟩,⟨⟨Z528,Z1526,Z2765,Z3801⟩,⟨(R u1 Z798 1),Z1889,(R u57 Z2919 57),(R (R Z4052 u42 42) u106 106)⟩,⟨Z1034,Z2278,(R Z3207 u122 122),Z1034⟩,⟨(R u121 Z1257 121),(R u121 (R u115 Z2528 115) 121),Z3439,(R u121 Z1257 121)⟩⟩⟩,⟨⟨⟨(R u70 Z277 70),Z1354,(R u115 Z2630 115),Z3563⟩,⟨(R u6 Z635 6),(R (R Z1582 u93 93) u96 96),Z2796,Z3858⟩,⟨(R Z868 u2 2),(R u70 Z1951 70),Z3052,(R (R Z4121 u42 42) u106 106)⟩,⟨(R u70 Z1097 70),Z2328,(R Z3259 u123 123),(R u70 Z1097 70)⟩⟩,⟨⟨(R u65 Z399 65),Z1417,Z2686,Z3615⟩,⟨(R u70 Z676 70),(R u65 Z1679 65),Z2834,Z3880⟩,⟨Z926,(R u48 Z2019 48),(R u57 Z3111 57),Z4162⟩,⟨(R u71 Z1144 71),(R u48 Z2385 48),Z3321,(R u71 Z1144 71)⟩⟩,⟨⟨Z474,(R u32 (R u29 Z1485 29) 32),Z2748,Z3758⟩,⟨(R u71 Z727 71),(R u115 (R u107 Z1789 107) 115),Z2863,Z4030⟩,⟨Z987,(R u107 Z2203 107),(R (R Z3179 u58 58) u64 64),Z987⟩,⟨(R (R Z1213 u72 72) u96 96),(R (R u48 (R Z2460 u44 44) 48) u64 64),Z3382,(R (R Z1213 u72 72) u96 96)⟩⟩,⟨⟨Z566,(R u32 (R u29 Z1535 29) 32),Z2776,Z3816⟩,⟨(R u65 Z821 65),(R Z1901 u69 69),(R u57 Z2923 57),Z4059⟩,⟨(R (R Z1054 u69 69) u93 93),Z2297,Z3225,(R (R Z1054 u69 69) u93 93)⟩,⟨(R (R Z1291 u28 28) u58 58),Z2541,Z3446,(R (R Z1291 u28 28) u58 58)⟩⟩⟩⟩,⟨⟨⟨⟨(R (R (R (R u1 Z18 1) u2 2) u3 3) u5 5),(R Z1318 u122 122),(R (R Z2567 u52 52) u58 58),Z3500⟩,⟨Z580,(R u32 Z1541 32),Z2783,Z3825⟩,⟨(R u65 Z832 65),(R u6 Z1925 6),(R (R u57 Z2929 57) u58 58),Z4070⟩,⟨(R u6 Z1067 6),Z2303,(R Z3235 u64 64),(R u6 Z1067 6)⟩⟩,⟨⟨(R (R u7 (R (R Z298 u3 3) u5 5) 7) u8 8),(R Z1372 u123 123),(R (R u115 Z2642 115) u123 123),Z3572⟩,⟨(R u6 Z648 6),(R (R u32 (R Z1610 u28 28) 32) u64 64),Z2806,Z3863⟩,⟨Z882,(R u71 Z1991 71),Z3095,Z4138⟩,⟨(R u7 Z1116 7),Z2337,Z3292,(R u7 Z1116 7)⟩⟩,⟨⟨Z417,(R u29 Z1436 29),Z2704,Z3620⟩,⟨(R u7 Z691 7),(R (R Z1718 u2 2) u42 42),Z2840,Z3885⟩,⟨(R u115 Z939 115),(R (R (R Z2059 u72 72) u100 100) u112 112),(R u57 Z3122 57),Z4167⟩,⟨(R u71 Z1153 71),Z2398,Z3335,(R u71 Z1153 71)⟩⟩,⟨⟨(R u107 Z507 107),(R u29 Z1491 29),Z2754,Z3763⟩,⟨(R u48 (R u32 Z749 32) 48),Z1852,Z2887,Z4039⟩,⟨Z1002,(R (R u107 Z2219 107) u123 123),Z3186,Z1002⟩,⟨(R u57 Z1226 57),(R u57 Z2505 57),Z3390,(R u57 Z1226 57)⟩⟩⟩,⟨⟨⟨(R (R (R (R u65 Z34 65) u66 66) u67 67) u69 69),Z1322,(R Z2589 u122 122),Z3515⟩,⟨(R Z602 u5 5),(R u29 Z1549 29),Z2787,Z3829⟩,⟨Z847,(R u70 Z1940 70),(R u121 Z2942 121),Z4075⟩,⟨(R u6 Z1076 6),Z2311,Z3245,(R u6 Z1076 6)⟩⟩,⟨⟨(R (R u71 (R (R Z314 u67 67) u69 69) 71) u72 72),Z1404,(R u115 Z2674 115),Z3579⟩,⟨(R u70 Z661 70),(R u1 Z1644 1),Z2814,Z3873⟩,⟨(R Z892 u66 66),(R u71 Z1999 71),(R (R Z3099 u122 122) u123 123),Z4150⟩,⟨(R u7 Z1124 7),(R Z2354 u42 42),(R (R Z3314 u96 96) u112 112),(R u7 Z1124 7)⟩⟩,⟨⟨(R (R Z443 u2 2) u42 42),(R u29 Z1452 29),Z2719,Z3654⟩,⟨(R u7 Z700 7),(R (R Z1744 u66 66) u106 106),(R u115 Z2845 115),Z4017⟩,⟨Z952,(R u121 (R u107 Z2102 107) 121),(R u121 Z3136 121),Z952⟩,⟨Z1163,Z2422,Z3353,Z1163⟩⟩,⟨⟨(R u107 Z519 107),Z1499,Z2759,Z3778⟩,⟨(R (R (R Z789 u72 72) u96 96) u112 112),Z1880,Z2909,Z4046⟩,⟨(R u29 Z1019 29),(R (R (R Z2275 u100 100) u106 106) u112 112),Z3200,(R u29 Z1019 29)⟩,⟨(R u121 Z1246 121),(R u121 Z2522 121),Z3427,(R u121 Z1246 121)⟩⟩⟩,⟨⟨⟨(R (R (R (R Z189 u66 66) u67 67) u72 72) u100 100),(R Z1346 u28 28),(R u115 Z2623 115),Z3524⟩,⟨Z619,Z1578,Z2792,Z3837⟩,⟨Z860,(R u70 Z1947 70),(R u57 Z3000 57),(R (R Z4118 u42 42) u106 106)⟩,⟨(R u70 Z1089 70),Z2325,Z3252,(R u70 Z1089 70)⟩⟩,⟨⟨(R u1 Z383 1),Z1411,(R u115 Z2680 115),Z3596⟩,⟨(R u70 Z670 70),(R u65 Z1670 65),(R Z2831 u51 51),Z3877⟩,⟨Z903,(R u71 Z2004 71),Z3105,Z4159⟩,⟨(R u7 Z1130 7),(R (R Z2381 u106 106) u112 112),Z3318,(R u7 Z1130 7)⟩⟩,⟨⟨(R (R Z469 u66 66) u106 106),(R u32 (R u29 Z1482 29) 32),Z2725,Z3735⟩,⟨(R u71 Z721 71),(R u107 Z1783 107),(R u115 Z2850 115),Z4027⟩,⟨Z978,(R u121 Z2109 121),(R u121 Z3148 121),Z978⟩,⟨(R u32 Z1178 32),(R u48 Z2439 48),Z3376,(R u32 Z1178 32)⟩⟩,⟨⟨(R (R Z550 u28 28) u44 44),(R (R Z1528 u93 93) u96 96),Z2766,Z3803⟩,⟨(R u1 Z802 1),Z1892,(R u57 Z2920 57),Z4054⟩,⟨Z1037,Z2280,(R Z3209 u122 122),Z1037⟩,⟨(R u121 Z1258 121),(R u121 (R u115 Z2529 115) 121),Z3441,(R u121 Z1258 121)⟩⟩⟩,⟨⟨⟨(R u70 Z278 70),Z1356,(R u115 Z2632 115),Z3564⟩,⟨(R u6 Z638 6),(R (R Z1583 u93 93) u96 96),Z2797,Z3859⟩,⟨Z875,(R u7 Z1967 7),(R (R (R (R Z3073 u44 44) u52 52) u58 58) u64 64),(R (R Z4122 u42 42) u106 106)⟩,⟨(R u70 Z1099 70),Z2329,(R Z3260 u123 123),(R u70 Z1099 70)⟩⟩,⟨⟨(R u65 Z402 65),Z1421,Z2688,Z3616⟩,⟨(R u70 Z677 70),Z1687,Z2835,Z3881⟩,⟨(R u115 Z928 115),(R u48 (R u36 Z2022 36) 48),(R u57 (R u29 Z3112 29) 57),Z4163⟩,⟨(R u71 Z1146 71),(R u48 Z2386 48),Z3325,(R u71 Z1146 71)⟩⟩,⟨⟨Z480,(R u29 Z1486 29),Z2750,Z3759⟩,⟨(R u71 Z729 71),(R (R (R u36 Z1820 36) u44 44) u52 52),(R (R Z2880 u52 52) u64 64),Z4031⟩,⟨Z988,(R u107 Z2205 107),(R (R Z3180 u58 58) u64 64),Z988⟩,⟨Z1216,(R (R u48 (R Z2461 u44 44) 48) u64 64),Z3384,Z1216⟩⟩,⟨⟨Z574,(R u32 (R u29 Z1536 29) 32),Z2777,Z3817⟩,⟨(R u65 Z824 65),Z1905,(R u57 Z2924 57),Z4060⟩,⟨Z1057,Z2299,Z3231,Z1057⟩,⟨(R (R Z1292 u28 28) u58 58),Z2548,Z3477,(R (R Z1292 u28 28) u58 58)⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z31 65),(R Z1319 u122 122),Z2570,Z3505⟩,⟨(R u29 Z590 29),(R u29 Z1545 29),Z2784,Z3826⟩,⟨(R u65 Z835 65),Z1926,(R u121 Z2939 121),Z4072⟩,⟨(R u6 Z1069 6),Z2304,Z3239,(R u6 Z1069 6)⟩⟩,⟨⟨(R u71 Z311 71),(R Z1373 u123 123),(R (R u115 Z2644 115) u123 123),Z3574⟩,⟨(R u6 Z650 6),(R (R u32 Z1611 32) u64 64),Z2808,Z3864⟩,⟨Z884,(R u71 Z1993 71),Z3096,Z4139⟩,⟨(R u7 Z1118 7),Z2339,Z3295,(R u7 Z1118 7)⟩⟩,⟨⟨Z421,(R u29 Z1449 29),Z2707,Z3632⟩,⟨(R u7 Z694 7),(R (R (R Z1741 u66 66) u100 100) u106 106),Z2841,Z3886⟩,⟨(R u115 Z942 115),Z2064,(R u57 (R u29 Z3123 29) 57),(R u115 Z942 115)⟩,⟨(R u71 Z1155 71),(R u107 Z2419 107),Z3337,(R u71 Z1155 71)⟩⟩,⟨⟨(R u107 Z510 107),(R u32 Z1492 32),Z2755,Z3764⟩,⟨(R u48 Z752 48),Z1860,Z2906,Z4041⟩,⟨Z1003,(R (R u107 Z2220 107) u123 123),Z3187,Z1003⟩,⟨(R u57 (R u29 Z1229 29) 57),(R u57 Z2506 57),Z3415,(R u57 (R u29 Z1229 29) 57)⟩⟩⟩,⟨⟨⟨Z141,(R Z1343 u28 28),(R Z2591 u122 122),Z3517⟩,⟨Z607,(R u29 Z1550 29),Z2788,Z3830⟩,⟨Z854,(R u70 Z1941 70),(R u121 Z2943 121),Z4076⟩,⟨(R u6 Z1077 6),Z2318,Z3246,(R u6 Z1077 6)⟩⟩,⟨⟨(R u1 Z370 1),Z1405,(R u115 Z2675 115),Z3589⟩,⟨(R u70 Z664 70),(R u1 Z1647 1),Z2815,Z3874⟩,⟨(R Z894 u66 66),(R u71 Z2000 71),(R (R Z3100 u122 122) u123 123),Z4151⟩,⟨(R u7 Z1126 7),Z2363,(R (R Z3315 u96 96) u112 112),(R u7 Z1126 7)⟩⟩,⟨⟨Z450,(R u29 Z1453 29),Z2721,Z3656⟩,⟨(R u7 Z701 7),(R (R (R Z1745 u66 66) u100 100) u106 106),Z2846,(R (R Z4021 u42 42) u106 106)⟩,⟨(R (R Z975 u28 28) u52 52),(R u121 (R u107 Z2104 107) 121),(R u121 Z3137 121),(R (R Z975 u28 28) u52 52)⟩,⟨(R u32 Z1168 32),(R u107 Z2425 107),Z3372,(R u32 Z1168 32)⟩⟩,⟨⟨(R Z521 u67 67),Z1500,Z2760,Z3780⟩,⟨(R (R (R Z791 u72 72) u96 96) u112 112),Z1883,Z2910,Z4047⟩,⟨(R u29 Z1022 29),Z2276,(R Z3205 u122 122),(R u29 Z1022 29)⟩,⟨(R u121 Z1251 121),(R u121 Z2523 121),Z3434,(R u121 Z1251 121)⟩⟩⟩,⟨⟨⟨(R (R (R (R Z190 u66 66) u67 67) u72 72) u100 100),(R Z1347 u28 28),(R u115 Z2624 115),Z3531⟩,⟨(R (R Z627 u69 69) u93 93),Z1579,Z2793,Z3841⟩,⟨Z863,(R u70 Z1949 70),(R u57 Z3003 57),(R (R Z4119 u42 42) u106 106)⟩,⟨(R u70 Z1093 70),Z2326,Z3253,(R u70 Z1093 70)⟩⟩,⟨⟨(R u1 Z386 1),Z1415,(R u115 Z2682 115),Z3613⟩,⟨(R u70 Z673 70),(R u65 Z1673 65),(R Z2832 u51 51),Z3878⟩,⟨Z909,(R u48 Z2013 48),(R u57 Z3106 57),Z4160⟩,⟨(R u71 Z1139 71),Z2382,Z3319,(R u71 Z1139 71)⟩⟩,⟨⟨(R (R Z472 u66 66) u106 106),(R u32 (R u29 Z1483 29) 32),Z2729,Z3743⟩,⟨(R u71 Z723 71),(R u115 Z1784 115),Z2856,Z4028⟩,⟨Z979,(R u107 Z2198 107),(R Z3155 u93 93),Z979⟩,⟨(R u32 Z1181 32),(R (R u48 (R Z2456 u44 44) 48) u64 64),Z3378,(R u32 Z1181 32)⟩⟩,⟨⟨(R (R Z551 u28 28) u44 44),(R (R Z1531 u93 93) u96 96),Z2767,Z3806⟩,⟨(R u1 Z804 1),Z1895,(R u57 Z2921 57),Z4056⟩,⟨Z1043,Z2281,(R Z3210 u122 122),Z1043⟩,⟨(R Z1263 u93 93),(R u121 Z2531 121),Z3443,(R Z1263 u93 93)⟩⟩⟩,⟨⟨⟨(R u70 Z279 70),Z1365,(R u115 Z2636 115),Z3566⟩,⟨(R u6 Z641 6),(R (R Z1584 u93 93) u96 96),Z2802,Z3860⟩,⟨Z876,(R u7 Z1968 7),(R (R (R (R Z3074 u28 28) u52 52) u58 58) u64 64),Z4135⟩,⟨(R u70 Z1100 70),(R u48 Z2331 48),(R Z3262 u123 123),(R u70 Z1100 70)⟩⟩,⟨⟨(R u65 Z405 65),(R Z1422 u96 96),Z2691,Z3617⟩,⟨(R u70 Z679 70),Z1693,(R u115 Z2837 115),Z3882⟩,⟨(R u115 Z931 115),(R u36 Z2023 36),(R u57 Z3116 57),Z4164⟩,⟨(R u71 Z1148 71),(R u48 Z2390 48),Z3328,(R u71 Z1148 71)⟩⟩,⟨⟨(R (R Z496 u3 3) u43 43),(R u29 Z1487 29),Z2751,Z3760⟩,⟨(R u71 Z730 71),(R (R (R u36 Z1823 36) u44 44) u52 52),(R (R Z2881 u52 52) u64 64),Z4032⟩,⟨Z998,(R u107 Z2209 107),(R (R Z3181 u58 58) u64 64),Z998⟩,⟨(R u57 Z1220 57),(R u57 Z2493 57),Z3385,(R u57 Z1220 57)⟩⟩,⟨⟨Z575,(R u32 (R u29 Z1538 29) 32),Z2780,Z3821⟩,⟨(R u65 Z826 65),(R u6 Z1920 6),(R u57 Z2926 57),Z4061⟩,⟨(R u6 Z1060 6),Z2300,(R Z3232 u64 64),(R u6 Z1060 6)⟩,⟨(R (R Z1293 u28 28) u58 58),Z2560,Z3489,(R (R Z1293 u28 28) u58 58)⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z32 65),(R Z1320 u122 122),Z2583,Z3510⟩,⟨(R u29 Z596 29),(R u29 Z1546 29),Z2785,Z3827⟩,⟨Z840,(R u70 Z1935 70),(R u121 Z2940 121),Z4073⟩,⟨(R u6 Z1073 6),Z2305,Z3240,(R u6 Z1073 6)⟩⟩,⟨⟨(R u71 Z312 71),(R Z1374 u123 123),(R (R u115 Z2645 115) u123 123),Z3575⟩,⟨(R u6 Z651 6),(R (R u32 (R Z1612 u28 28) 32) u64 64),Z2809,Z3866⟩,⟨Z886,(R u71 Z1994 71),Z3097,Z4148⟩,⟨(R u7 Z1120 7),(R u48 Z2343 48),Z3301,(R u7 Z1120 7)⟩⟩,⟨⟨Z424,(R u29 Z1450 29),Z2713,Z3635⟩,⟨(R u7 Z695 7),(R (R Z1742 u66 66) u100 100),(R u115 Z2843 115),Z4015⟩,⟨(R Z945 u67 67),(R u57 Z2081 57),(R u57 (R u29 Z3124 29) 57),(R Z945 u67 67)⟩,⟨(R u71 Z1156 71),(R u107 Z2420 107),Z3339,(R u71 Z1156 71)⟩⟩,⟨⟨(R u107 Z513 107),(R u32 Z1493 32),Z2756,Z3775⟩,⟨(R u48 (R u32 Z755 32) 48),Z1866,Z2907,Z4043⟩,⟨Z1004,(R (R u107 Z2222 107) u123 123),Z3188,Z1004⟩,⟨(R u57 Z1231 57),(R u121 (R u115 Z2516 115) 121),Z3424,(R u57 Z1231 57)⟩⟩⟩,⟨⟨⟨(R u36 Z161 36),(R Z1344 u28 28),(R Z2592 u122 122),Z3519⟩,⟨Z610,Z1552,Z2790,Z3833⟩,⟨Z856,(R u70 Z1944 70),(R u121 Z2944 121),(R (R Z4114 u42 42) u106 106)⟩,⟨Z1079,Z2323,Z3247,Z1079⟩⟩,⟨⟨(R u1 Z373 1),Z1409,(R u115 Z2677 115),Z3591⟩,⟨(R u70 Z667 70),(R u1 Z1649 1),Z2821,Z3875⟩,⟨(R Z896 u66 66),(R u71 Z2002 71),(R (R Z3101 u122 122) u123 123),Z4152⟩,⟨(R u7 Z1127 7),Z2365,(R (R Z3316 u96 96) u112 112),(R u7 Z1127 7)⟩⟩,⟨⟨Z453,(R u29 Z1454 29),Z2723,Z3658⟩,⟨(R u7 Z704 7),Z1746,Z2847,Z4023⟩,⟨(R (R Z976 u28 28) u52 52),(R u121 (R u107 Z2106 107) 121),(R u121 Z3142 121),(R (R Z976 u28 28) u52 52)⟩,⟨(R u32 Z1172 32),(R u107 Z2427 107),Z3373,(R u32 Z1172 32)⟩⟩,⟨⟨Z527,Z1525,Z2764,Z3783⟩,⟨(R u1 Z795 1),Z1886,Z2911,Z4048⟩,⟨(R Z1027 u5 5),Z2277,(R Z3206 u122 122),(R Z1027 u5 5)⟩,⟨(R u121 Z1252 121),(R u121 (R u115 Z2525 115) 121),Z3437,(R u121 Z1252 121)⟩⟩⟩,⟨⟨⟨(R (R u6 (R (R Z264 u2 2) u5 5) 6) u8 8),Z1349,(R u115 Z2626 115),Z3534⟩,⟨Z633,(R (R Z1581 u93 93) u96 96),Z2794,Z3854⟩,⟨(R Z866 u2 2),(R u70 Z1950 70),(R u57 Z3012 57),(R (R Z4120 u42 42) u106 106)⟩,⟨(R u70 Z1095 70),Z2327,(R Z3258 u123 123),(R u70 Z1095 70)⟩⟩,⟨⟨(R u65 Z396 65),Z1416,Z2684,Z3614⟩,⟨(R u70 Z674 70),(R u65 Z1676 65),(R u115 Z2833 115),Z3879⟩,⟨(R (R Z921 u3 3) u51 51),(R u48 (R u36 Z2016 36) 48),(R u57 Z3110 57),Z4161⟩,⟨(R u71 Z1142 71),(R u48 Z2384 48),Z3320,(R u71 Z1142 71)⟩⟩,⟨⟨(R (R Z473 u66 66) u106 106),(R u32 (R u29 Z1484 29) 32),Z2747,Z3756⟩,⟨(R u71 Z726 71),(R u115 (R u107 Z1786 107) 115),Z2859,Z4029⟩,⟨Z982,(R u107 Z2201 107),Z3158,Z982⟩,⟨(R (R Z1210 u72 72) u96 96),(R (R u48 (R Z2458 u44 44) 48) u64 64),Z3380,(R (R Z1210 u72 72) u96 96)⟩⟩,⟨⟨(R (R Z552 u28 28) u44 44),Z1534,Z2768,Z3809⟩,⟨Z814,(R Z1900 u69 69),(R u57 Z2922 57),Z4058⟩,⟨(R (R Z1051 u69 69) u93 93),Z2283,Z3211,(R (R Z1051 u69 69) u93 93)⟩,⟨Z1269,(R u121 Z2532 121),Z3445,Z1269⟩⟩⟩,⟨⟨⟨(R (R u70 (R (R Z280 u66 66) u69 69) 70) u72 72),(R Z1370 u123 123),(R u115 Z2639 115),Z3568⟩,⟨(R u6 Z642 6),(R Z1586 u93 93),Z2803,Z3861⟩,⟨Z878,(R u7 Z1978 7),(R (R (R (R Z3075 u28 28) u44 44) u58 58) u64 64),Z4136⟩,⟨(R u70 Z1102 70),(R u48 Z2332 48),(R Z3263 u123 123),(R u70 Z1102 70)⟩⟩,⟨⟨(R u65 Z408 65),(R Z1423 u96 96),(R Z2699 u100 100),Z3618⟩,⟨Z686,(R u36 Z1694 36),(R u115 Z2838 115),Z3883⟩,⟨(R u115 Z933 115),(R u48 Z2025 48),(R u57 Z3117 57),Z4165⟩,⟨(R u71 Z1150 71),(R u48 Z2392 48),Z3331,(R u71 Z1150 71)⟩⟩,⟨⟨Z503,(R u29 Z1488 29),Z2752,Z3761⟩,⟨(R u71 Z732 71),(R (R (R u36 Z1824 36) u44 44) u52 52),(R (R Z2884 u52 52) u64 64),Z4033⟩,⟨Z1000,(R u107 Z2214 107),(R Z3182 u64 64),Z1000⟩,⟨(R u57 (R u29 Z1223 29) 57),(R u57 Z2496 57),Z3386,(R u57 (R u29 Z1223 29) 57)⟩⟩,⟨⟨Z577,(R u32 Z1539 32),Z2781,Z3823⟩,⟨(R u65 Z828 65),(R u6 Z1923 6),(R u57 Z2927 57),Z4062⟩,⟨(R u6 Z1063 6),Z2301,(R Z3233 u64 64),(R u6 Z1063 6)⟩,⟨Z1309,(R (R Z2562 u52 52) u58 58),Z3491,Z1309⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p2454486 ok2454486)
