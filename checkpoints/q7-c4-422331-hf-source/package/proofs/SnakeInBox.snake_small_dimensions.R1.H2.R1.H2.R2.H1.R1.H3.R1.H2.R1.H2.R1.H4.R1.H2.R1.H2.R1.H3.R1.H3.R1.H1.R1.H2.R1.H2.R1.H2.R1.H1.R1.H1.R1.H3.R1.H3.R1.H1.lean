import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H3_R1_H3_R1_H1_R1_H2_R1_H2_R1_H2_R1_H1_R1_H1_R1_H3_R1_H3_R1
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
private def s2398605 : Store4 := (node (node (node (node (node (node (lf 286725) (lf 3350935) (lf 286725) (lf 286725)) (node (lf 129205167022243) (lf 139653278580836) (lf 129205167022243) (lf 129205167022243)) (lf 15101206735) (lf 129207851638955)) (node (node (lf 1695879) (lf 3252619) (lf 1695879) (lf 1695879)) (lf 12349513876) (lf 16711885015) (lf 132507192058063)) (node (node (lf 84628054252200188107210760) (lf 1105960) (lf 84628054252200188107210760) (lf 84628054252200188107210760)) (lf 516155) (lf 53332690034719) (lf 68726792364093)) (node (node (lf 14966579351) (lf 138548666662936) (lf 14966579351) (lf 14966579351)) (lf 118761216065732) (lf 106993846205060452603936802) (lf 3244301))) (node (node (node (lf 1089541) (lf 3359063) (lf 1089541) (lf 1089541)) (lf 129754184655018) (lf 1728659) (lf 68727060930605)) (node (node (lf 1812111379) (lf 3359103) (lf 1812111379) (lf 1812111379)) (lf 991289) (lf 52232909905947) (lf 62129856946225)) (node (node (lf 10404224882845128286226) (lf 15704580202) (lf 10404224882845128286226) (lf 10404224882845128286226)) (lf 140200551866543) (lf 123710025195679) (lf 210015244632126)) (node (node (lf 2617548835) (lf 119858847760436) (lf 2617548835) (lf 2617548835)) (lf 120410416439491) (lf 130307497681093) (lf 3375385))) (node (node (node (lf 1630343) (lf 3375457) (lf 1630343) (lf 1630343)) (lf 11745452199) (lf 120960776175764) (lf 139104396091597)) (node (node (lf 10268876947) (lf 1089576) (lf 10268876947) (lf 10268876947)) (lf 16644513972) (lf 999919527894007962) (lf 958515)) (node (node (lf 6241361947) (lf 12483436602) (lf 6241361947) (lf 6241361947)) (lf 6644359235) (lf 9371950412022486253726) (lf 141304359002361)) (node (node (lf 88255274378863047984037892) (lf 136351925076026) (lf 88255274378863047984037892) (lf 88255274378863047984037892)) (lf 14027432133) (lf 1108016365720846502) (lf 3227941))) (node (node (node (lf 1679533) (lf 3309933) (lf 1679533) (lf 1679533)) (lf 434227) (lf 9076770979996205891734) (lf 69826572574799)) (node (node (lf 118207768879251) (lf 15704563818) (lf 118207768879251) (lf 118207768879251)) (lf 4094124061) (lf 16980353243) (lf 16712130775)) (node (node (lf 4228128799) (lf 16644186232) (lf 4228128799) (lf 4228128799)) (lf 1630279) (lf 9445746397716005191888) (lf 3162371)) (node (node (lf 3288670245) (lf 131956025983066) (lf 3288670245) (lf 3288670245)) (lf 100949364644900102929465414) (lf 61030211084363) (lf 3375413)))) (node (node (node (node (lf 548883) (lf 3473729) (lf 548883) (lf 548883)) (node (lf 3288703019) (lf 138553901154406) (lf 3288703019) (lf 3288703019)) (lf 16175079633) (lf 1062978719843958954)) (node (node (lf 927837191354318982) (lf 3449251) (lf 927837191354318982) (lf 927837191354318982)) (lf 1396149973103820838) (lf 16711950553) (lf 140203773485287)) (node (node (lf 101715094462613) (lf 12483354682) (lf 101715094462613) (lf 101715094462613)) (lf 516143) (lf 69825498701903) (lf 1711436585126035516)) (node (node (lf 53328528793625) (lf 14362001448) (lf 53328528793625) (lf 53328528793625)) (lf 118761216065672) (lf 15369789603) (lf 3162383))) (node (node (node (lf 565253) (lf 3490135) (lf 565253) (lf 565253)) (lf 4228259887) (lf 14698569923) (lf 132507057873125)) (node (node (lf 5570224147) (lf 3473791) (lf 5570224147) (lf 5570224147)) (lf 3825639465) (lf 12765570287955624935450) (lf 132507192107185)) (node (node (lf 120407060603027) (lf 16644104312) (lf 120407060603027) (lf 120407060603027)) (lf 139650796044446) (lf 140202833862863) (lf 141304358953151)) (node (node (lf 3422871587) (lf 128654940913716) (lf 3422871587) (lf 3422871587)) (lf 981897982156300482) (lf 129757741859012) (lf 3522841))) (node (node (node (lf 368657) (lf 3514795) (lf 368657) (lf 368657)) (lf 16040452263) (lf 52232641470487) (lf 9298240007368016167116)) (node (node (lf 10537345173) (lf 12483338298) (lf 10537345173) (lf 10537345173)) (lf 11584834534455804051482) (lf 53332555816989) (lf 2023651)) (node (node (lf 6241361941) (lf 14630920282) (lf 6241361941) (lf 6241361941)) (lf 15235326147) (lf 53332555800609) (lf 141304358969569)) (node (node (lf 6912548903) (lf 123159664394326) (lf 6912548903) (lf 6912548903)) (lf 15906480325) (lf 9076870067985174806694) (lf 3309863))) (node (node (node (lf 647185) (lf 3309935) (lf 647185) (lf 647185)) (lf 483379) (lf 66526963769431) (lf 61030076833839)) (node (node (lf 963857191877664902) (lf 16644087928) (lf 963857191877664902) (lf 963857191877664902)) (lf 68723570860085) (lf 15101305037) (lf 1144050661371723990)) (node (node (lf 6375596059) (lf 17046839422) (lf 6375596059) (lf 6375596059)) (lf 12027736546106338197510) (lf 9445746397715736690848) (lf 3227907)) (node (node (lf 58827831894059) (lf 125359358771296) (lf 58827831894059) (lf 58827831894059)) (lf 16040730831) (lf 61030076801099) (lf 3359031)))) (node (node (node (node (lf 1597573) (lf 3342663) (lf 1597573) (lf 1597573)) (node (lf 4094042157) (lf 138554169589866) (lf 4094042157) (lf 4094042157)) (lf 5839151171) (lf 68727060930667)) (node (node (lf 401425) (lf 3219847) (lf 401425) (lf 401425)) (lf 1396149972701069334) (lf 16711884953) (lf 140203773452495)) (node (node (lf 7969714099905612644488) (lf 14630838362) (lf 7969714099905612644488) (lf 7969714099905612644488)) (lf 8523341855) (lf 52232909938719) (lf 140754468831452)) (node (node (lf 6509830173) (lf 15435874344) (lf 6509830173) (lf 6509830173)) (lf 50032947060803) (lf 15772442819) (lf 3293455))) (node (node (node (lf 1105927) (lf 3359067) (lf 1105927) (lf 1105927)) (lf 7449468971) (lf 14832836757) (lf 139104127639781)) (node (node (lf 10403111059) (lf 1105925) (lf 10403111059) (lf 10403111059)) (lf 66524279119913) (lf 122610379350171) (lf 1153054011731837136)) (node (node (lf 120409073868947) (lf 17046757502) (lf 120409073868947) (lf 120409073868947)) (lf 1441185969646010416) (lf 122610245099679) (lf 140204310388959)) (node (node (lf 15235113123) (lf 139650057355316) (lf 15235113123) (lf 15235113123)) (lf 7315497035) (lf 7449927751) (lf 3277083))) (node (node (node (lf 1286289) (lf 3424613) (lf 1286289) (lf 1286289)) (lf 3288719401) (lf 12617969311018801217558) (lf 9298226494919463764140)) (node (node (lf 1237015) (lf 14630821978) (lf 1237015) (lf 1237015)) (lf 105015911211163) (lf 68725987057693) (lf 8389599349)) (node (node (lf 14832345243) (lf 15302008932) (lf 14832345243) (lf 14832345243)) (lf 15235375299) (lf 12986944728738600452128) (lf 141304224686305)) (node (node (lf 127005338427555) (lf 131955757547606) (lf 127005338427555) (lf 127005338427555)) (lf 5436465227) (lf 8121098343) (lf 3195179))) (node (node (node (lf 647199) (lf 3457393) (lf 647199) (lf 647199)) (lf 1482805) (lf 1549291054346977304) (lf 69826438291503)) (node (node (lf 31337759301653) (lf 17046741118) (lf 31337759301653) (lf 31337759301653)) (lf 4094074909) (lf 139103322218653) (lf 141303956054201)) (node (node (lf 10805829787) (lf 117657945423896) (lf 10805829787) (lf 10805829787)) (lf 14430101703) (lf 7181475939) (lf 3416479)) (node (node (lf 102816082665643) (lf 136354475212896) (lf 102816082665643) (lf 102816082665643)) (lf 14966972615) (lf 13355938164705535475754) (lf 3506487)))) (node (node (node (node (lf 1335443) (lf 3211601) (lf 1335443) (lf 1335443)) (node (lf 7315365933) (lf 139654083887216) (lf 7315365933) (lf 7315365933)) (lf 12470404365078690807826) (lf 68726792478797)) (node (node (lf 1450129) (lf 3441021) (lf 1450129) (lf 1450129)) (lf 3825639449) (lf 16711884953) (lf 9372026984762097385646)) (node (node (lf 50029859676187) (lf 15301927012) (lf 50029859676187) (lf 50029859676187)) (lf 69823216705583) (lf 69825364418591) (lf 140754468831452)) (node (node (lf 725166411895472272) (lf 16912449576) (lf 725166411895472272) (lf 725166411895472272)) (lf 58829979607107) (lf 7315693667) (lf 3277077))) (node (node (node (lf 581639) (lf 3178845) (lf 581639) (lf 581639)) (lf 11879702699) (lf 990910679371776148) (lf 139104127639725)) (node (node (lf 29138736029715) (lf 1187973) (lf 29138736029715) (lf 29138736029715)) (lf 8120639513) (lf 999920078253867210) (lf 1153054011731607728)) (node (node (lf 1286173) (lf 1187880) (lf 1286173) (lf 1286173)) (lf 1441184869865881632) (lf 140202699579551) (lf 1153061708850118846)) (node (node (lf 29140078370853) (lf 125356808634426) (lf 29140078370853) (lf 29140078370853)) (lf 14027432139) (lf 56631493189671) (lf 3211553))) (node (node (node (lf 1417349) (lf 3359083) (lf 1417349) (lf 1417349)) (lf 7583703081) (lf 122609976533143) (lf 69826572574827)) (node (node (lf 5838659603) (lf 15301910628) (lf 5838659603) (lf 5838659603)) (lf 12550750362) (lf 123709890977997) (lf 8389566517)) (node (node (lf 990879889489084564) (lf 15704662122) (lf 990879889489084564) (lf 990879889489084564)) (lf 15369543875) (lf 123710025179345) (lf 1157564759124410592)) (node (node (lf 2751782949) (lf 123159932829786) (lf 2751782949) (lf 2751782949)) (lf 7449731147) (lf 7584129065) (lf 3178801))) (node (node (node (lf 1433745) (lf 3391859) (lf 1433745) (lf 1433745)) (lf 93091568007182266614972436) (lf 16711885015) (lf 140203907735787)) (node (node (lf 48930482233365) (lf 1187975) (lf 48930482233365) (lf 48930482233365)) (lf 68723570810925) (lf 1826911) (lf 136905708208312)) (node (node (lf 10671579287) (lf 126454038577176) (lf 10671579287) (lf 10671579287)) (lf 127008023109831) (lf 6913024067) (lf 3383707)) (node (node (lf 129205167038635) (lf 128658162139236) (lf 129205167038635) (lf 129205167038635)) (lf 1712209) (lf 130307900334251) (lf 3440955))))) (node (node (node (node (node (lf 155655) (lf 3375425) (lf 155655) (lf 155655)) (node (lf 837765199746654370) (lf 128658296356966) (lf 837765199746654370) (lf 837765199746654370)) (lf 16174948559) (lf 1071986469458690250)) (node (node (lf 1433759) (lf 3375481) (lf 1433759) (lf 1433759)) (lf 12349513876) (lf 14564384921) (lf 132507192058031)) (node (node (lf 84628054252200188107194376) (lf 12080021511) (lf 84628054252200188107194376) (lf 84628054252200188107194376)) (lf 4228341807) (lf 53332690001999) (lf 1711436585663037532)) (node (node (lf 14966841503) (lf 139648178307096) (lf 14966841503) (lf 14966841503)) (lf 972891882010476680) (lf 15504023779) (lf 3260685))) (node (node (node (lf 73733) (lf 3408215) (lf 73733) (lf 73733)) (lf 1433647) (lf 14698602707) (lf 68726792429645)) (node (node (lf 5570207763) (lf 3383707) (lf 5570207763) (lf 5570207763)) (lf 3825541145) (lf 50033349713947) (lf 7583965233)) (node (node (lf 10404368998033204142098) (lf 16107044871) (lf 10404368998033204142098) (lf 10404368998033204142098)) (lf 140200551866527) (lf 123710025162959) (lf 210015244501054)) (node (node (lf 2885984291) (lf 123157382692916) (lf 2885984291) (lf 2885984291)) (lf 129206509461699) (lf 129757741859012) (lf 3408153))) (node (node (node (lf 9740061023700435124228) (lf 3408225) (lf 9740061023700435124228) (lf 9740061023700435124228)) (lf 12819226795) (lf 1761367) (lf 139104396091565)) (node (node (lf 99516339626131) (lf 12080021509) (lf 99516339626131) (lf 99516339626131)) (lf 16644513944) (lf 1810525) (lf 811059)) (node (node (lf 4093911069) (lf 14362001425) (lf 4093911069) (lf 4093911069)) (lf 6644392003) (lf 1843297) (lf 141304359002353)) (node (node (lf 1368103) (lf 138550948364346) (lf 1368103) (lf 1368103)) (lf 14832771277) (lf 1071983720075411622) (lf 3309861))) (node (node (node (lf 918828892453732484) (lf 3342701) (lf 918828892453732484) (lf 918828892453732484)) (lf 3959857203) (lf 9076798002144061472918) (lf 69826572574767)) (node (node (lf 118208171548823) (lf 16107044869) (lf 118208171548823) (lf 118208171548823)) (lf 8389107771) (lf 14832853149) (lf 17114783975)) (node (node (lf 6375612447) (lf 16912449553) (lf 6375612447) (lf 6375612447)) (lf 47834057990211) (lf 8302034753247350751392) (lf 3187075)) (node (node (lf 89462576903014139050622984) (lf 136354072559706) (lf 89462576903014139050622984) (lf 89462576903014139050622984)) (lf 14027448523) (lf 61030211084331) (lf 3391797)))) (node (node (node (node (lf 9518817198302440767492) (lf 3522881) (lf 9518817198302440767492) (lf 9518817198302440767492)) (node (lf 3020251173) (lf 139653412798566) (lf 3020251173) (lf 3020251173)) (lf 8855446076609906966672) (lf 1071985919098699946)) (node (node (lf 1187857) (lf 3506553) (lf 1187857) (lf 1187857)) (lf 1396149973103820822) (lf 15101272217) (lf 131407411994799)) (node (node (lf 88520954912905) (lf 14362001415) (lf 88520954912905) (lf 88520954912905)) (lf 516127) (lf 69825498701855) (lf 14020088509751603462204)) (node (node (lf 6509830175) (lf 14630469672) (lf 6509830175) (lf 6509830175)) (lf 118761216049288) (lf 15772475619) (lf 3211535))) (node (node (node (lf 1122437) (lf 3539287) (lf 1122437) (lf 1122437)) (lf 7449485359) (lf 14698569875) (lf 139104396091627)) (node (node (lf 5570256915) (lf 3506559) (lf 5570256915) (lf 5570256915)) (lf 3825639449) (lf 12765561280206010400794) (lf 141303419363537)) (node (node (lf 120409073885339) (lf 16912449543) (lf 120409073885339) (lf 120409073885339)) (lf 139650795946142) (lf 140202833862815) (lf 141304358887647)) (node (node (lf 6644097059) (lf 131953475846196) (lf 6644097059) (lf 6644097059)) (lf 1053955576194228418) (lf 15839568068) (lf 3162395))) (node (node (node (lf 630801) (lf 3539297) (lf 630801) (lf 630801)) (lf 16040583343) (lf 47834326425623) (lf 9298240007368016167084)) (node (node (lf 12147957909) (lf 14362001413) (lf 12147957909) (lf 12147957909)) (lf 11584834534455803985946) (lf 68725718605901) (lf 2023635)) (node (node (lf 6241624093) (lf 15033171985) (lf 6241624093) (lf 6241624093)) (lf 13624729795) (lf 53332287299617) (lf 141304358904033)) (node (node (lf 6912532515) (lf 125358687682646) (lf 6912532515) (lf 6912532515)) (lf 15906611405) (lf 7584145509) (lf 3375401))) (node (node (node (lf 385031) (lf 3375473) (lf 385031) (lf 385031)) (lf 417827) (lf 53332287348761) (lf 69826438324303)) (node (node (lf 963857191810515078) (lf 16912449541) (lf 963857191810515078) (lf 963857191810515078)) (lf 68723570860077) (lf 16980386013) (lf 2039929)) (node (node (lf 4228112407) (lf 10200875032) (lf 4228112407) (lf 4228112407)) (lf 13893165251) (lf 9445746396616225063072) (lf 3260675)) (node (node (lf 58827831861283) (lf 126458870415456) (lf 58827831861283) (lf 58827831861283)) (lf 13893198023) (lf 61030076801067) (lf 3408183)))) (node (node (node (node (lf 1204359) (lf 3342667) (lf 1204359) (lf 1204359)) (node (lf 7315267629) (lf 139653681234026) (lf 7315267629) (lf 7315267629)) (lf 5839151123) (lf 68726792478821)) (node (node (lf 663569) (lf 3375485) (lf 663569) (lf 663569)) (lf 1515577) (lf 16711950553) (lf 140203773452463)) (node (node (lf 7969822190145161576596) (lf 15033171975) (lf 7969822190145161576596) (lf 7969822190145161576596)) (lf 4228341807) (lf 69825364451407) (lf 17181941996)) (node (node (lf 6509830169) (lf 15704342568) (lf 6509830169) (lf 6509830169)) (lf 58829979623499) (lf 15772442787) (lf 3326223))) (node (node (node (lf 73735) (lf 3391835) (lf 73735) (lf 73735)) (lf 4228243495) (lf 14564237461) (lf 130307900350669)) (node (node (lf 14161240211) (lf 1089543) (lf 14161240211) (lf 14161240211)) (lf 66524279119897) (lf 121510733439131) (lf 1153054011731837104)) (node (node (lf 837756402579759250) (lf 10200743953) (lf 837756402579759250) (lf 837756402579759250)) (lf 1441185969646010400) (lf 140202699612367) (lf 140204310257855)) (node (node (lf 124256223805603) (lf 117660227125306) (lf 124256223805603) (lf 124256223805603)) (lf 7315529805) (lf 7449927719) (lf 3490079))) (node (node (node (lf 1417361) (lf 3424615) (lf 1417361) (lf 1417361)) (lf 7583703087) (lf 12617996333166656798742) (lf 9298240007367613317292)) (node (node (lf 1677910035) (lf 15033171973) (lf 1677910035) (lf 1677910035)) (lf 12752216234) (lf 12839366271999406604316) (lf 8121131109)) (node (node (lf 10805813397) (lf 15435874321) (lf 10805813397) (lf 10805813397)) (lf 8338874188302428700867) (lf 12986944728738332016672) (lf 141303956250849)) (node (node (lf 95668720124038) (lf 136353804124246) (lf 95668720124038) (lf 95668720124038)) (lf 6376005711) (lf 7584145449) (lf 3244331))) (node (node (node (lf 647215) (lf 3482023) (lf 647215) (lf 647215)) (lf 93089501971846011145191444) (lf 1549304248486510616) (lf 110620845065368920025317422)) (node (node (lf 48929945346069) (lf 139271) (lf 48929945346069) (lf 48929945346069)) (lf 8389107765) (lf 16980353229) (lf 140754200477912)) (node (node (lf 10805829783) (lf 119856968712216) (lf 10805829783) (lf 10805829783)) (lf 15503843527) (lf 6778806339) (lf 3449251)) (node (node (lf 129204361732267) (lf 138553498501216) (lf 129204361732267) (lf 129204361732267)) (lf 16040714439) (lf 13355938164155175485482) (lf 3522871)))) (node (node (node (node (lf 1597587) (lf 3244369) (lf 1597587) (lf 1597587)) (node (lf 11879686315) (lf 138555109113976) (lf 11879686315) (lf 11879686315)) (lf 1761491) (lf 68726792478765)) (node (node (lf 1712273) (lf 3473789) (lf 1712273) (lf 1712273)) (lf 8120639541) (lf 1794139) (lf 9372022478413690945710)) (node (node (lf 50031738724379) (lf 15435874311) (lf 50031738724379) (lf 50031738724379)) (lf 69823216705567) (lf 123710025195735) (lf 2089087)) (node (node (lf 1008894837821505680) (lf 17046683688) (lf 1008894837821505680) (lf 1008894837821505680)) (lf 12175328513094859710530) (lf 59930162520101) (lf 3293461))) (node (node (node (lf 1122439) (lf 3277149) (lf 1122439) (lf 1122439)) (lf 11879702695) (lf 120960776290452) (lf 139104396091621)) (node (node (lf 29139004497941) (lf 10200743941) (lf 29139004497941) (lf 29139004497941)) (lf 66524279021593) (lf 999920078253867162) (lf 1153054011597390000)) (node (node (lf 2214830107) (lf 12080021521) (lf 2214830107) (lf 2214830107)) (lf 1597507) (lf 8265145767599913156766) (lf 1153061708849987774)) (node (node (lf 55528894308389) (lf 126456320278586) (lf 55528894308389) (lf 55528894308389)) (lf 13758980293) (lf 13208364209366475784230) (lf 3277089))) (node (node (node (lf 1679493) (lf 3391851) (lf 1679493) (lf 1679493)) (lf 91882494582086001678942224) (lf 9076798002144061571270) (lf 62129856929871)) (node (node (lf 5838725143) (lf 15435874309) (lf 5838725143) (lf 5838725143)) (lf 104466155389082) (lf 139103322218715) (lf 7852564533)) (node (node (lf 1302559) (lf 16107044881) (lf 1302559) (lf 1302559)) (lf 1679557) (lf 141302345490649) (lf 1157564759124345056)) (node (node (lf 26940786663433) (lf 125358956118106) (lf 26940786663433) (lf 26940786663433)) (lf 6375989319) (lf 8120999977) (lf 3211569))) (node (node (node (lf 1695889) (lf 3424627) (lf 1695889) (lf 1695889)) (lf 93091568025196665124454420) (lf 14564384921) (lf 132507192090831)) (node (node (lf 48932092846101) (lf 10200743943) (lf 48932092846101) (lf 48932092846101)) (lf 68723570810909) (lf 53332690034775) (lf 140754200232120)) (node (node (lf 12819095707) (lf 128653061865496) (lf 12819095707) (lf 12819095707)) (lf 8486466157489704943750) (lf 6913024035) (lf 3178761)) (node (node (lf 102816082649251) (lf 131956697071716) (lf 102816082649251) (lf 102816082649251)) (lf 62128917192783) (lf 130307900137643) (lf 3506491))))) (node (node (node (node (node (lf 548871) (lf 3408193) (lf 548871) (lf 548871)) (node (lf 1053937981860438178) (lf 131956831289446) (lf 1053937981860438178) (lf 1053937981860438178)) (lf 132506252353743) (lf 1071986469458690218)) (node (node (lf 1695903) (lf 3408249) (lf 1695903) (lf 1695903)) (lf 1482900) (lf 136903762043033) (lf 140203907735759)) (node (node (lf 88520954929301) (lf 12080701492) (lf 88520954929301) (lf 88520954929301)) (lf 4228341791) (lf 69825498701911) (lf 1711436585663037500)) (node (node (lf 1318945) (lf 12080021544) (lf 1318945) (lf 1318945)) (lf 114362498449544) (lf 15772459235) (lf 3293453))) (node (node (node (lf 172037) (lf 3424599) (lf 172037) (lf 172037)) (lf 3288719403) (lf 14430134467) (lf 68726792429613)) (node (node (lf 1812127763) (lf 3408255) (lf 1812127763) (lf 1812127763)) (lf 8120639529) (lf 12765570287955625001034) (lf 13577312605488510795824)) (node (node (lf 120407194837147) (lf 16107233392) (lf 120407194837147) (lf 120407194837147)) (lf 105015844126878) (lf 140202833862871) (lf 1720444884026638398)) (node (node (lf 6644080675) (lf 125356405981236) (lf 6644080675) (lf 6644080675)) (lf 129207314800843) (lf 15839568098) (lf 3424537))) (node (node (node (lf 684626317392527492) (lf 3440993) (lf 684626317392527492) (lf 684626317392527492)) (lf 16040452267) (lf 48934106587159) (lf 139104127590605)) (node (node (lf 10537312403) (lf 12080685108) (lf 10537312403) (lf 10537312403)) (lf 1531963) (lf 53332555817037) (lf 679987)) (node (node (lf 6241394717) (lf 14362484822) (lf 6241394717) (lf 6241394717)) (lf 13356277955) (lf 53332690051161) (lf 141304359002337)) (node (node (lf 2751782947) (lf 139650460008506) (lf 2751782947) (lf 2751782947)) (lf 15906513101) (lf 1108012517094375590) (lf 3162407))) (node (node (node (lf 253969) (lf 3162479) (lf 253969) (lf 253969)) (lf 3557187619) (lf 9076798001593970114710) (lf 69826438324327)) (node (node (lf 118208171532435) (lf 16107217008) (lf 118208171532435) (lf 118208171532435)) (lf 33539064504365) (lf 139103053766861) (lf 17114783959)) (node (node (lf 2080595991) (lf 16912621692) (lf 2080595991) (lf 2080595991)) (lf 56630687883331) (lf 9445746397716005191840) (lf 3195139)) (node (node (lf 1400875) (lf 138553095848026) (lf 1400875) (lf 1400875)) (lf 14027448519) (lf 59930565173291) (lf 3424565)))) (node (node (node (node (lf 1204357) (lf 3547567) (lf 1204357) (lf 1204357)) (node (lf 7315234859) (lf 131957099724906) (lf 7315234859) (lf 7315234859)) (lf 1728595) (lf 1941613)) (node (node (lf 139273) (lf 3539321) (lf 139273) (lf 139273)) (lf 1396146674166186006) (lf 2040025) (lf 140203773485263)) (node (node (lf 101715094446217) (lf 14362402902) (lf 101715094446217) (lf 101715094446217)) (lf 1040447) (lf 52232909938767) (lf 14020088509751603462204)) (node (node (lf 2214830105) (lf 15033172008) (lf 2214830105) (lf 2214830105)) (lf 1663051) (lf 15504007363) (lf 3244303))) (node (node (node (lf 1220741) (lf 3178841) (lf 1220741) (lf 1220741)) (lf 3154468903) (lf 14832787605) (lf 132507057873101)) (node (node (lf 10134659219) (lf 3539327) (lf 10134659219) (lf 10134659219)) (lf 8120639541) (lf 12765570287405265141786) (lf 141303419347153)) (node (node (lf 120407194820755) (lf 16912539772) (lf 120407194820755) (lf 120407194820755)) (lf 4228358177) (lf 122610245099727) (lf 141304358887615)) (node (node (lf 6644129827) (lf 136351522422836) (lf 6644129827) (lf 6644129827)) (lf 5436448843) (lf 1892455) (lf 3195163))) (node (node (node (lf 630813) (lf 3260771) (lf 630813) (lf 630813)) (lf 8781505959783715651750) (lf 12617996333166656897094) (lf 8855504637150434525356)) (node (node (lf 12147990677) (lf 14362386518) (lf 12147990677) (lf 12147990677)) (lf 11584825526706189451290) (lf 68725718605853) (lf 1859795)) (node (node (lf 10805813403) (lf 15033573472) (lf 10805813403) (lf 10805813403)) (lf 14161600707) (lf 12986944728738600517712) (lf 141304224751857)) (node (node (lf 6912598055) (lf 126458199326806) (lf 6912598055) (lf 6912598055)) (lf 8707854109071898132676) (lf 8121016421) (lf 3408169))) (node (node (node (lf 647175) (lf 3408241) (lf 647175) (lf 647175)) (lf 417811) (lf 66526426882073) (lf 69826438324271)) (node (node (lf 1253401) (lf 16912523388) (lf 1253401) (lf 1253401)) (lf 68723570860061) (lf 15101304989) (lf 1693419988130136120)) (node (node (lf 6375858207) (lf 98966247473176) (lf 6375858207) (lf 6375858207)) (lf 14430036163) (lf 1859683) (lf 3326211)) (node (node (lf 10994520702001000833058) (lf 128657893703776) (lf 10994520702001000833058) (lf 10994520702001000833058)) (lf 14966972619) (lf 61030076604459) (lf 3424567)))) (node (node (node (node (lf 1335431) (lf 3490127) (lf 1335431) (lf 1335431)) (node (lf 4094009381) (lf 136355548954736) (lf 4094009381) (lf 4094009381)) (lf 6107586627) (lf 59930565189709)) (node (node (lf 1187977) (lf 3391869) (lf 1187977) (lf 1187977)) (lf 466997) (lf 15101272217) (lf 8855513644349823500462)) (node (node (lf 7969822190145161560200) (lf 15033491552) (lf 7969822190145161560200) (lf 7969822190145161560200)) (lf 4228341791) (lf 69825364451359) (lf 17181941980)) (node (node (lf 87046200935750735069642768) (lf 16107044904) (lf 87046200935750735069642768) (lf 87046200935750735069642768)) (lf 58829174300739) (lf 8634112179769926238370) (lf 3178773))) (node (node (node (lf 188423) (lf 3440987) (lf 188423) (lf 188423)) (lf 7449468967) (lf 14832672917) (lf 130307900350637)) (node (node (lf 945840594210685075) (lf 1187845) (lf 945840594210685075) (lf 945840594210685075)) (lf 3825541145) (lf 121510733373595) (lf 1085498367919390896)) (node (node (lf 981871590655615122) (lf 10201735192) (lf 981871590655615122) (lf 981871590655615122)) (lf 1441185969645944864) (lf 140202699612319) (lf 140203773386943)) (node (node (lf 29139809902627) (lf 119859250413626) (lf 29139809902627) (lf 29139809902627)) (lf 6241755205) (lf 61029808365639) (lf 3522847))) (node (node (node (lf 1679505) (lf 3457383) (lf 1679505) (lf 1679505)) (lf 3288703017) (lf 12617996332616565440534) (lf 1957999)) (node (node (lf 2080579607) (lf 15033475168) (lf 2080579607) (lf 2080579607)) (lf 12752216218) (lf 12839492372788972978204) (lf 8121131061)) (node (node (lf 14832378013) (lf 15436226662) (lf 14832378013) (lf 14832378013)) (lf 1613893) (lf 12986944727638820388896) (lf 9482770506747171700960)) (node (node (lf 126455515504774) (lf 138552827412566) (lf 126455515504774) (lf 126455515504774)) (lf 7449747535) (lf 8121016361) (lf 3260715))) (node (node (node (lf 9961593105864873607174) (lf 3539313) (lf 9961593105864873607174) (lf 9961593105864873607174)) (lf 93091568025198314593337380) (lf 15101272279) (lf 110621361578709332299202606)) (node (node (lf 48930482233367) (lf 1187847) (lf 48930482233367) (lf 48930482233367)) (lf 8389107757) (lf 16980353181) (lf 140754200477880)) (node (node (lf 12819112095) (lf 123155503644696) (lf 12819112095) (lf 12819112095)) (lf 15503909063) (lf 6778806307) (lf 3514795)) (node (node (lf 102815948431523) (lf 139653010145376) (lf 102815948431523) (lf 102815948431523)) (lf 16040845519) (lf 131407546245323) (lf 3359035)))) (node (node (node (node (lf 1597603) (lf 3342673) (lf 1597603) (lf 1597603)) (node (lf 15906218155) (lf 139654620758136) (lf 15906218155) (lf 15906218155)) (lf 1794259) (lf 68727060930661)) (node (node (lf 1204243) (lf 3506557) (lf 1204243) (lf 1204243)) (lf 466985) (lf 52233044189211) (lf 1974385)) (node (node (lf 50031738740763) (lf 15436144742) (lf 50031738740763) (lf 50031738740763)) (lf 8523341871) (lf 123710025195727) (lf 69826438225983)) (node (node (lf 1008894837821472912) (lf 102266661453876) (lf 1008894837821472912) (lf 1008894837821472912)) (lf 129206509478091) (lf 7315693605) (lf 3227927))) (node (node (node (lf 1237127) (lf 3342685) (lf 1237127) (lf 1237127)) (lf 12819243183) (lf 118761350267028) (lf 132507057823949)) (node (node (lf 10182728842672787832836) (lf 10201636888) (lf 10182728842672787832836) (lf 10182728842672787832836)) (lf 136901614280857) (lf 999920078253801626) (lf 958563)) (node (node (lf 1946378261) (lf 12080783412) (lf 1946378261) (lf 1946378261)) (lf 5033730115) (lf 9371954918371161129118) (lf 1153061708313116862)) (node (node (lf 55528894341157) (lf 128655343566906) (lf 55528894341157) (lf 55528894341157)) (lf 14832738507) (lf 131407143526599) (lf 3293473))) (node (node (node (lf 1417373) (lf 3457387) (lf 1417373) (lf 1417373)) (lf 132503030849709) (lf 8191327264458147414166) (lf 62129856929839)) (node (node (lf 84023517438318590189256710) (lf 15436128358) (lf 84023517438318590189256710) (lf 84023517438318590189256710)) (lf 4094124085) (lf 123709890977949) (lf 17114800375)) (node (node (lf 2214846491) (lf 16107315312) (lf 2214846491) (lf 2214846491)) (lf 1876165) (lf 141302345490641) (lf 1157564758855909600)) (node (node (lf 3288670247) (lf 126458467762266) (lf 3288670247) (lf 3288670247)) (lf 7449731143) (lf 8121098281) (lf 3244337))) (node (node (node (lf 1302663) (lf 3506547) (lf 1302663) (lf 1302663)) (lf 93091568025198314593222676) (lf 15101272279) (lf 132507192090799)) (node (node (lf 84626873552489231146975240) (lf 10201653272) (lf 84626873552489231146975240) (lf 84626873552489231146975240)) (lf 95509714816837451367415836) (lf 53332690034767) (lf 2072701)) (node (node (lf 14966579355) (lf 131951596797976) (lf 14966579355) (lf 14966579355)) (lf 14564335815) (lf 7181459523) (lf 3178765)) (node (node (lf 129204361715875) (lf 136354743648356) (lf 129204361715875) (lf 129204361715875)) (lf 62128917192781) (lf 131407411962059) (lf 3522875))))) (node (node (node (node (node (lf 286739) (lf 3440961) (lf 286739) (lf 286739)) (node (lf 1417261) (lf 136354877866086) (lf 1417261) (lf 1417261)) (lf 16174948557) (lf 1071986469458493610)) (node (node (lf 1695919) (lf 3424633) (lf 1695919) (lf 1695919)) (lf 4228177943) (lf 1843417) (lf 140203907735727)) (node (node (lf 84122774184073) (lf 12482723847) (lf 84122774184073) (lf 84122774184073)) (lf 8523341883) (lf 53332690001951) (lf 1711436585662906428)) (node (node (lf 2214846489) (lf 12482723880) (lf 2214846489) (lf 2214846489)) (lf 118760544960648) (lf 15369789635) (lf 3326221))) (node (node (node (lf 303109) (lf 3473751) (lf 303109) (lf 303109)) (lf 3288719399) (lf 14430134419) (lf 110016382146554406048989228)) (node (node (lf 3422740499) (lf 3441023) (lf 3422740499) (lf 3422740499)) (lf 8120639513) (lf 12765570287955625000986) (lf 141303419363565)) (node (node (lf 102814874558611) (lf 16643981319) (lf 102814874558611) (lf 102814874558611)) (lf 139650796044462) (lf 123710025162911) (lf 141304358953183)) (node (node (lf 2886000675) (lf 126455917625396) (lf 2886000675) (lf 2886000675)) (lf 129207314768067) (lf 15369781444) (lf 3490073))) (node (node (node (lf 237585) (lf 3490145) (lf 237585) (lf 237585)) (lf 12819226791) (lf 52232775720983) (lf 139104127590573)) (node (node (lf 12147925139) (lf 12482723845) (lf 12147925139) (lf 12147925139)) (lf 11584834534455804051498) (lf 68725987057755) (lf 1666395640378834994)) (node (node (lf 4093878293) (lf 14630469649) (lf 4093878293) (lf 4093878293)) (lf 13624713411) (lf 53332690051105) (lf 141304358969585)) (node (node (lf 3154452519) (lf 119861129461846) (lf 3154452519) (lf 3154452519)) (lf 14832738501) (lf 1108016365720617126) (lf 3211559))) (node (node (node (lf 385041) (lf 3285391) (lf 385041) (lf 385041)) (lf 3557187603) (lf 1777753) (lf 61030076833871)) (node (node (lf 711652314142883974) (lf 16643981317) (lf 711652314142883974) (lf 711652314142883974)) (lf 33539064504349) (lf 139103053766813) (lf 16577781975)) (node (node (lf 4228112411) (lf 17046683665) (lf 4228112411) (lf 4228112411)) (lf 56630687948871) (lf 9445746397716005126304) (lf 3219847)) (node (node (lf 58827831877675) (lf 139652607492186) (lf 58827831877675) (lf 58827831877675)) (lf 14966989007) (lf 59930564976683) (lf 3522869)))) (node (node (node (node (lf 1335429) (lf 3227975) (lf 1335429) (lf 1335429)) (node (lf 3288703013) (lf 136355146301546) (lf 3288703013) (lf 3288703013)) (lf 6107619411) (lf 62129722712165)) (node (node (lf 270353) (lf 3187075) (lf 270353) (lf 270353)) (lf 1396149973103722518) (lf 1777817) (lf 140203773485231)) (node (node (lf 101715631349897) (lf 14630469639) (lf 101715631349897) (lf 101715631349897)) (lf 8523341871) (lf 69825364451415) (lf 141304224653533)) (node (node (lf 53328528777241) (lf 15301640232) (lf 53328528777241) (lf 53328528777241)) (lf 50033081294923) (lf 15504007331) (lf 3260687))) (node (node (node (lf 1613957) (lf 3227993) (lf 1613957) (lf 1613957)) (lf 4228243499) (lf 14832836805) (lf 132507057873069)) (node (node (lf 10403094675) (lf 57349) (lf 10403094675) (lf 10403094675)) (lf 31339638497305) (lf 122610379350219) (lf 141303419347121)) (node (node (lf 120409073901723) (lf 17046683655) (lf 120409073901723) (lf 120409073901723)) (lf 4094042145) (lf 140202699612375) (lf 141304358756543)) (node (node (lf 11476983971) (lf 138550545711156) (lf 11476983971) (lf 11476983971)) (lf 6241755211) (lf 6913024039) (lf 3244315))) (node (node (node (lf 9887797121271134814212) (lf 3375461) (lf 9887797121271134814212) (lf 9887797121271134814212)) (lf 1450033) (lf 12617996333166656897046) (lf 9298240007368015970476)) (node (node (lf 6641530511650192507012) (lf 14630469637) (lf 6641530511650192507012) (lf 6641530511650192507012)) (lf 11584834533905444192282) (lf 68725987057741) (lf 16510632146)) (node (node (lf 10537361557) (lf 15301640209) (lf 10537361557) (lf 10537361557)) (lf 15235342531) (lf 12986944728738600517664) (lf 141304224751841)) (node (node (lf 88859811084653856798556166) (lf 128657222615126) (lf 88859811084653856798556166) (lf 88859811084653856798556166)) (lf 1695823) (lf 6913040425) (lf 3162411))) (node (node (node (lf 385055) (lf 3441009) (lf 385055) (lf 385055)) (lf 3959840787) (lf 66526963769369) (lf 69826438291535)) (node (node (lf 18143619768341) (lf 17046683653) (lf 18143619768341) (lf 18143619768341)) (lf 4094074925) (lf 139103322218701) (lf 141303956299961)) (node (node (lf 86441664369572614550798358) (lf 102264782405656) (lf 86441664369572614550798358) (lf 86441664369572614550798358)) (lf 15503777987) (lf 6913040483) (lf 3350935)) (node (node (lf 10994736874783114616866) (lf 131956428636256) (lf 10994736874783114616866) (lf 10994736874783114616866)) (lf 16040714443) (lf 13355938164705535475786) (lf 3473719)))) (node (node (node (node (lf 1597575) (lf 3178833) (lf 1597575) (lf 1597575)) (node (lf 7315234853) (lf 138554572243056) (lf 7315234853) (lf 7315234853)) (lf 6107586579) (lf 59930565189677)) (node (node (lf 1319057) (lf 3416479) (lf 1319057) (lf 1319057)) (lf 3825639465) (lf 136904298930329) (lf 9372026984762365821102)) (node (node (lf 1269787) (lf 15301640199) (lf 1269787) (lf 1269787)) (lf 8523341883) (lf 69825364418639) (lf 16980476124)) (node (node (lf 123705863938201) (lf 16643981352) (lf 123705863938201) (lf 123705863938201)) (lf 58829979639883) (lf 1876069) (lf 3227925))) (node (node (node (lf 319495) (lf 3490139) (lf 319495) (lf 319495)) (lf 7449600047) (lf 120960776290500) (lf 139104127639757)) (node (node (lf 1220629) (lf 1089553) (lf 1220629) (lf 1220629)) (lf 8120639529) (lf 122610245001371) (lf 9445818464107209818288)) (node (node (lf 981886983818403986) (lf 327697) (lf 981886983818403986) (lf 981886983818403986)) (lf 1441185969377509408) (lf 140202699579599) (lf 1153061708850118878)) (node (node (lf 55528894275619) (lf 123157785346106) (lf 55528894275619) (lf 55528894275619)) (lf 7315628109) (lf 61029808365607) (lf 3178785))) (node (node (node (lf 1286277) (lf 3539303) (lf 1286277) (lf 1286277)) (lf 7583703085) (lf 122610110881991) (lf 62129856929895)) (node (node (lf 5838675991) (lf 15301640197) (lf 5838675991) (lf 5838675991)) (lf 104466155389082) (lf 15101305051) (lf 8389566565)) (node (node (lf 14832345237) (lf 15704342545) (lf 14832345237) (lf 14832345237)) (lf 1614019) (lf 141302345490653) (lf 1157564759124410608)) (node (node (lf 26940786663461) (lf 139652339056726) (lf 26940786663461) (lf 26940786663461)) (lf 5302214727) (lf 8121098341) (lf 3309867))) (node (node (node (lf 1302673) (lf 3359091) (lf 1302673) (lf 1302673)) (lf 93091568025198314593337364) (lf 1777879) (lf 132507192090855)) (node (node (lf 48932092846103) (lf 1105937) (lf 48932092846103) (lf 48932092846103)) (lf 8389107741) (lf 9298167940976811278492) (lf 1153058410315055288)) (node (node (lf 14966595743) (lf 125354526933016) (lf 14966595743) (lf 14966595743)) (lf 127008023044291) (lf 7181492323) (lf 3547567)) (node (node (lf 129204227498147) (lf 126459138850916) (lf 129204227498147) (lf 129204227498147)) (lf 8781650092566125297862) (lf 131407546245291) (lf 3391803)))) (node (node (node (node (lf 873787397950718084) (lf 3227987) (lf 873787397950718084) (lf 873787397950718084)) (node (lf 15906250925) (lf 139654889193596) (lf 15906250925) (lf 15906250925)) (lf 1728707) (lf 68727060930637)) (node (node (lf 1543675923) (lf 3539325) (lf 1543675923) (lf 1543675923)) (lf 466969) (lf 51133398278171) (lf 7584211053)) (node (node (lf 50031738707987) (lf 15704342535) (lf 50031738707987) (lf 50031738707987)) (lf 8523341855) (lf 140202833862875) (lf 210015244632158)) (node (node (lf 1335331) (lf 117659824472116) (lf 1335331) (lf 1335331)) (lf 129207314784459) (lf 107598678076771388835266596) (lf 3277079))) (node (node (node (lf 1368199) (lf 3318163) (lf 1368199) (lf 1368199)) (lf 16040468655) (lf 120960373522580) (lf 132507057823917)) (node (node (lf 10182836931262867980292) (lf 327685) (lf 10182836931262867980292) (lf 10182836931262867980292)) (lf 12416614552) (lf 990912328639266970) (lf 958547)) (node (node (lf 4093878299) (lf 12482723857) (lf 4093878299) (lf 4093878299)) (lf 5033746499) (lf 9371954918370892693662) (lf 1148553160883421374)) (node (node (lf 88253503491431971867082756) (lf 131953878499386) (lf 88253503491431971867082756) (lf 88253503491431971867082756)) (lf 15906480331) (lf 1108016365720846534) (lf 3178789))) (node (node (node (lf 1679517) (lf 3178861) (lf 1679517) (lf 1679517)) (lf 97318457409680) (lf 9076798002144061571222) (lf 69826572574823)) (node (node (lf 87421443301523) (lf 15704342533) (lf 87421443301523) (lf 87421443301523)) (lf 4094124077) (lf 14832853197) (lf 16712130791)) (node (node (lf 2214846487) (lf 16643981329) (lf 2214846487) (lf 2214846487)) (lf 15369609413) (lf 141302345474257) (lf 1157563659344281824)) (node (node (lf 2751782921) (lf 128657491050586) (lf 2751782921) (lf 2751782921)) (lf 7449862223) (lf 1925227) (lf 3309873))) (node (node (node (lf 1433735) (lf 3539315) (lf 1433735) (lf 1433735)) (lf 1507509) (lf 136904298930391) (lf 140203907735783)) (node (node (lf 84628054252200188107210772) (lf 327687) (lf 84628054252200188107210772) (lf 84628054252200188107210772)) (lf 1564735) (lf 69825498701915) (lf 68727329366077)) (node (node (lf 12819095703) (lf 136349643374616) (lf 12819095703) (lf 12819095703)) (lf 14564335813) (lf 7181459491) (lf 3195149)) (node (node (lf 129205167055019) (lf 138553766936676) (lf 129205167055019) (lf 129205167055019)) (lf 12396716465226540220432) (lf 131407411962027) (lf 3277117))))))
set_option maxRecDepth 524288 in
private def p2398605 : Prog := (q (q (q (q (q (ReplayFast.packedGroup 6 0x1c8439181030cbe13e40c2819311c6234c23a84090ad11e4e15388cb004a008c3c988eb154e16cc4778aef11a6064c08187a70eea222c57545b38da6235c55b82a70b652a9e15388cb004a008c55f88ef16822a9c0814abf854e232c0128023061a1bb4441888b0ef21dd445087a71596040a3c9c2a7119600940118aff11161dd43d381030326234c3c98abf11dd1e4e0118025054e2bfc44587750f4e040c0c988d311960c3456140f78052239c46580f501a203dc47587930da6235c56a8ab783262adc4694ad58052239c15380f501a216cc57e88ee8b67008c01281030f421de4450830d16061c840e185b30caa236c3738a9d8b0617023c9c8eb054e009401186ed1106222c3bc877511421e9c081819311a61d143a888ef11c60c34390865f11b61b9c565476f80ea1dbc3c940f78046009447382a715fe222c3ba87a70206064c46988830ef222844658ae711de0c3407b8aca8053035c014484f85d20b22014c29f119611e40148b09119500a646586e101ea03440128023005223bc3a4874111a623ac0c981030f4a1dcc4228a9109f214bc2a784c7119d00a618688cb08f203d40128023005223bc3a4874711a6238c0c981030f4a1dcc4038af7066d00a646586e101ea034420d8a9108c213e420d8029004e0094011837511b61c8c45087790f42213c081819311a61d3c3a9855711d6238c21b835d11ae15bc36b861d0b3d03d606b80f48d5b18f403140f581ea239c46580d10d5a03de37380f68d5b2a741ba80f79632236a07ac8cb01ea119c58440f591961b8407b80f501a21ab41868ad495af28d438346ad8dc21ab456ac8ef164a236c56a88be8d5b1b8456380ed116222d40108045117e1c6c23381c9160e2b5c3ad85cf11ae0d741c586ad0b552b5e56b87531142238c3bc825910060cda5a0c7a70eea222c3764b3f8a121c9259ec63b16770d742d14b218c761c4a320c641164128d651a87e4967314143914b378a6e2cd6348873695b3009c01286d515b12cce1ba85be96631c7c5598840965f091c0444b2d8ee62112595cb2710092ca6284855307ab0f5438f4b27912e1f8a55bc6d3156e235a592c46708362c8e1ba84609643190c0314b1f91162c7642487a69607009401181030f421e9c3bc87750fd2228444582890e461b0427c86ed16052c6e23386f29633175445f4b1786ba169a58ac6650b752c1e3708b070e9a23bc4718a9d15220d841ba84f911b61c8c32f88a70ee61fb442982890d8616ea589c4e916230d6c21b4b0f8fd2228c4014b0d8ee6221a3d5c88f0f552c2e4438889100d2c2637086f2960f1d143a088d308de239a582c72307be1c82575c8b500421bb436987130e2a2bac46b4b0391ce2c063708a9095ff1b443764afd8e821d0c47388e30bba22fa57dc07502461e2c3d6c8910f592be636a86ec95ef096445f4af5889a0f7438f4af38ef2228439146a1804e009417982730fc21f8c3f287790ee21dcc450880511321c8419886a10e092bc6171870695df1b444758aed89d61d1438a4aeb89e613d4574c64700c52b9e3728abe95cb19fc39c4ae3910a2b8644b889495bf2acc3f04add88f21be256dc4790ded2b66131827895af1d4c390865f11c52a9e55f8aa695ab1b842e988e30e8e2b4e24086f295a3009c012826104f20a24567ca4d0fc12b3627f87229597106c0c988d30e4611d4564c4f908bd2b1e54f88da958b14c42324ac391061de4450841b08ea117c27c85250e4623ba560c6550b812afe292841b08ea117a55dc41d15752af61d384c09577135c25d47e78eee1f9a55cc885112e1f8c13c4ab788fa1b44475841b156b0d7427584369567228c4504ab18a5e119213ec4c70e0d09ce13986c104f92abe16387f58ef21fd2556c36115392aae1ae838a955312343794aa78326234a552c8251112229a407c881101d2a8e3738a9e954311341b085c50ada160c36386db11ad2a7e1ba8a9d883611dc2304a9b8cfe1ae2535ca6b0fc52a663a986f2952f1b9c1ba84810b8a1b3423047d590ce1f5254ac26305d209d2549c0cb057a0a02548c41b151f11e422f4a8d84c2228445387790ee61f8440187ed04ee0ccc077828a83db08940f64a8b8b4e16941e4863f00c529f61f98a7c95131a4c1f98088950f08043054a858ae2183c2f84a838cee182a540c6df0d9d29fe2b886130bdd216644988a310b129f6125808894f71b743a3873694f3163c00f4a778db228fa537c58714dd29d619082d494e7195c4f54a71877e12fa537c589003d29b62c486ce94d7225c442485590e62152534c1cb039a28e651c800a94cf1b9419185390e7d299616a81830975298e06b828a94c307241444a5f89e6018a399c2d50e661b3a52ec7710fc609da52dc6e314b3162c36744e589ca018a52bc247036529563c58767809e1d9c3bf4a538ec2002a528c5910b26007a527c00b009e1d84447877c949b228c3f44a4b8e2e292631c863700c5291e1d285330971291636a827494870c5c3904a418c3a28fe1798704947b0dd422d4a3b86d60e841a94a3980ea1d94448878a946f1e2c03a4a358ee62262519c2a10dd928c60638284945f031c21e4a2d819610f2515c46714530d7421b4a27944a27f450385cb1429289651289f70ba227ea512c5cd0bae2812511c9cb08d227a2510c02d015e053c099807700c5) (ReplayFast.packedGroup 6 0x24d44a68b4583262e745f1854e955718342d2473585d21c1a398c731112a1dc44428bdb12ca1b44555895d0e67175c5a289508e632f6c4b286d1155625745e784c300f601dc02a805115e22504381860d0c3a18444a889590b0a2fdc39886030752006c20f81350e651cc639887350d9e02cc16a4bf7883a12bc36787310c052fd62c28b3a95572f6c4b28bcf0fda2514261807b00ee2aac2ab872f0e8e253429d896108d212c436882a115fe22143b8889517d92d1604d809506ba0e2c233848f0dda0ae449a4aab89862f3c5ed809b01322fcc4b086b90cf2259415086d10136026404a86bb168a183438188950ee2221457f846715552fce36e8aa897c72adc4204bdb8fda01ec03b84e109d614ea5e7c7ed00f601dc29f84d70a812b6e3708ada8fdb1fb45e78bdb12ca25a427c84c315a6258423b8be312ba175c5f7895097c71b4404d809917c52fbe04d809515552b4e3708ad297d71c1c0dd8a9f913e1f9c13a47ed979e25a45ed84f9098601ec03b85570a7a12c45f589610dc211e45f786c10df20a4c3708939061a2b0c45387730fda0a2414581c901a22a7c4aa4bef97de25925f8c6990c052fbe4b4807900ee0cac56188a10ef2224c5f6c70705c62f225e2cbc512a92fae5e7855717b61bac3ac4be9813602542ed838b06ba25425f3c097012a0a4c14d82a7127a24d423d8115819604525f2c6a10e0d2f8e35d86b90c1a19543818be18d421c7a5efc09b012a0e2a5eecae110852f6e03d807709c213ac29e4bcf8a4a2f3c02880550a5e13dc5e689610136025423b838b07120d741ba8a2497b3164c3674bcd8e822f325ebc26104e92f5607682be97a70b0c1414bcf80a20154292852f09ee2f3c5c54bad88de2eb25e7c05100aa149429784f70c7625445e78961153617344aa4bd18582032c1614bcf80a20154292852f09ee1d0c5e6c6e515a52f2e04d80990d721c3c35a4bc985aa25025e3c37512a92f1604d809517870dd424083889783064c2a74bbf861a2b0c5dec2891777229c5dcc8890fd9214e4448852976f18ac34d4bb58b16180a414c82910921fc253cc8f91172163453c4bb38d721aec33f863b176325545d7c5cd12a12eb615c81930dda153c596cb2d110d2eae186828e816701dc02880b302692ea632a86b4974f2b3c1454ba58cb21c7a5d1c4e10e292e863bc882117392e7e5c0895c973b035c2274b9b89b61c525ccc5d712c12e5e15c8b958dda220c5c9c77911422b0a5c8c2b90dd92e3e1d584c0971b0c1c5664b8b8e861c4a558c6e515612e26456880b86661dde3bb880a970f141438f4b85837624e25c1c26905152e062ec893896ff1b4c5b94b7d8512075c1984b7b891a2de64b08b778bb624e25bac4110ec52dce309870496e31fa445187a096df11e44a2476591221d925b6c19114ab295403a4b6b86c211425b4c09b01320154029867f1536194435a4215842a083c19c4b6784c20a2a5b2c66515a12d8e0c5830b066d2d8605d827696bf064c2a94b5d85ba0cca5adc2ad04c60b745224a9b813602643a18a9a8efb1df40274a3f910a1dc444a8a3e96b31ad44ae4a538ee2225453b47638ec6294a5abc5d712b92d56179870696a701d43398791107e21a20f3c1e703d6129c252811b023e0e641c98a4e96a3107425d4b4f8e2a1c4c27a8640969b15bc2b88a070cee283a5a5c1d10b812c1e1bc8b06969300741bb85bf0b8a1a0c0e94b478d061ae25a2c05300aa026c32886ba89cb139c2724b43892a15a25a0c3730b7d2c96366843c96431b5415686ec963310d41c54b078d0216fa55cc6d5004e00941308ab90dd92a860148aa1117d2c0e2c185a695fb032c1424af786ba1102577c31716712bae46f861311ad2b461868720959715b4563c1c30b812a862ed85d511ae236c435c583162d1f8e24886f68f9712443794103857a1bd2014c029052a040a3d3c7030d432acc449410391ce1e9c461402991ce1e9c46181030d421b6c36c88d711d600a445d8491117e1bcc36f88db0ba62c8447146a1805222ec3d388c3117e124437986df0dba236c47781c9061a2b422a5c67914f5040e47387a7118600a445d81030d7e1b0436d86d911ae23ac248874d0e821d3c47188ef11a61a84465854b0df21b24365835d0b461c3c21b454b8a0a009c01186ef117e2b5418682591142229445387790ee21dcc3e5880310d621e441285d303c60cdc46d81c30b062a842e0835d0a9619542d1860d0d491a8606886e1117e174c563410391ce1e9c4618acb0206234c3a787530e9223ac47188ef061a1a82143c77911422ce2081c7a71186009c012826104f21f843f187790ee222843e6880515aa23bc45f802700461d1c471825903c60a1c3a0810306612b562828ac29597239c46587a7118603440138025117e098413c87e10fc61f943bc87710ee6228440288991596234c3a787530e9223ac47188ef05e60964186833095971b8454884f9158623bc3a0852f11d6233c179827c95870c343914aa5954a113255fc88910492ade4518820954f124437c47a780522a4c45d402981ae00a23c9c4eb0e290f56270871682070bcc47540f785c60b2207ac3d307a900a601488e701ea034407b81028eeb16a42d9c4350509040e15388cb0f261b9c37288db11de0c342d988cb004a008c376888311161de43ba88a10f4e)) (q (ReplayFast.packedGroup 6 0x1dd2059c48d0dbe0144261882512ca1bcc05987530e8e25344b485050ee222944508897114622544208bf7127a045449a846b17811dc63a9894d0e8e2b544b440b38dbe2564246882512ca2574308872d0986135c37c875b016625041718709112a225c40283010ee11e96423884911562b0a300c88910a1014639684e100a112ce44487a480a301444438b6f12c10146396888712c21cc44a286e10846117c300845b0136026403c807700a6014445c88f900f601545f380e10d9e2da453c8a5102662fbc3288bfb0d3612cc5ac4bfb928a221c4b086e101661bca5b4cb690d9d2f9e3708bc7857e1be2300c72d09ae253444389610e622514370842308be01e403b88f900f6015408a893501ce02c430089690d9e2e9426085fd0e7e2c6c05983248c031b84211845f016201ec02a8bc705fe0c5c3008940978f1b84211845f016203444b2871b00f201dc03d80550656064c14f860112820b8c1348333161e0a2a300c77905b61b3c30084c0976309845fb829517fd2da6528834f171d221e4a28825110d2c6623b8bfa910f2f9c4438bc712a9221e4b284c30da22c644ae8b6918061c0c44c8889110e1cc45d84c038136026430686ba97632ec43764c018b061b3a5b4cb690dd61cb426b875897ff22645f1cbb905150a0606382808fe720343f94bdf81a211925e5c4d70e592e9600d80b1171d2da63728b1912ba2f1c4aa867f16d2162c5994b6996d2160c5d24bc78b9a254423b8bee9763119c5fd4ba58e5a1b945abc4230d9d2c6623b8bc695371b9c367482589c21cb65f18951163225845ab872d0e622ec44128bfb1289209658c8961174a13ac4a68469129213ec2078bb10e5a026c04a8bcb153619544b4871f114e2224412844d06c20e225d8cb1912c22f8c5d84bb78136025447c807b07120e2c1ab837a96331cb458c8bb712d21b74379480990e220225dbcba50e362c645f1872d17be25745e2809b013201e403d8bcb176e1aea3b8c2930ee12f7e4a88bc50b9625525e2c6df0de52c665d28be312a21d344ae8bc5174a13ac4a689490e8225a427f872d0136025c04a840f15aa229c444882517be0d8422a844d01a211ac49a8b1902212f7e04d809507112e96398809b0e5a025c028805509ee15a45f1894909862e945ef8960974b25443a98ba512ba2f164a285cb17892f7e398809b0e5a025c028805509ee15a44a4896517c6254436b809509862f7c2eb85cd086a25744aa83890e960d841ba8969128a143c2078bb50e0622644448825089a115423680d1022224d25dac09b0132183430986b50cee25625d2c40f12ca254436b805300aa1d4c3a4895d0ca625a430e850f0e06224c45188311142129438f8ba5071a195432f8959176a25523b8c77106612ff644b889517ed2fee20d86e714792fe62c286ce97ef0bcc36c8706978f026c04a85d1178e0e22438c87310e12fb63a086f297c71cb45f74bdb8dca116a5e7c6e51793106c3674bb38b062cea5c2c41b08b52d5631d8b8a96371b9439b4af981ae0a7c5ce830d10520a2a537c2dd04c609da3c6c78d00e91cb6243872c904316142d4477184b224e2396c949091e1cb2399c09b01322eca396c935085e253423384c308ee251420784fb0e5a22244228bc08e5b026c04a8825089a0d841c2472985662be20d8c849108d02ce059872d0e52130c03d805500a225940d884f70e921d2c4b0895d0da2175c4a88733110a1dc444a87ed0e06256430685850c060ea420f86ce8363135c0d847ed8c221c0a0d8c0b30e521074367841d129a2594059872d0e521cc404d8095104229ec4b082a10da206c4376846708d2251422d8375071625541ae8bae83632594368841d129a130c47c88b9110a1dc444a87ed12b21c0c3098951036216242c382d90262007a3f6c41d0e6223e445c87ec9043107439888f91172257425987ed94a204c426087e98c020b62259c41d0e6201ec02a84b30ef3006c0988b8e896723e445c8a7912aa172c537895081671cc402a805101661d043a386dd0e921cfc27b84b305a91dd620e86ce8ee70b4c2ff86ce81671cc402a805112c202cc3a1874b12ca253427b841d0ee619e439f86c90dc60b544aa84b50c0618a45d7477385a606c64ac86d1098601e4029820503621b3c3728945054211a457f88850ee222543818b550c1a184c49e877512a102ce4b0895d01661b8c2e8895481671cc403c807700a6014439f82d305aa12cc09a80b300321dcc36744b3896604c4367807b00f223e445c8a7914a21a523b9c5ff04091cc6398896117b625945e787ed128a13e4261807b00ee1fa42ab872f129a14ec20e84b10ef2119c2358935022a24f436c82f304c20a545f688990ee61f9413a8277016e10f41ae8b8512a11de64b28b1b1792210442187790ee2208444a8115126a2e7435f8bec822b025c04a81149793025c04a854f032624d408ac48d057a045258dc9650136025c04a893d0db20bcc130829517da224c44a88990ef21dc43b9882110861f942a78277032602dc49a848d071204441b080d108a51fa63f68945179e1cc44b086dd17b6259427c84c300f601dc5fb8b1b0de61bd4248848917c60a4c49a894d0a761b1406b81930962153c42088430ef21dc43f4889505162bc417f8bc896371cc44b08bcf0dba2c6a5fbc6bf16361bcc5f1c4910912) (ReplayFast.packedGroup 6 0x2622646c3fd07f629521bfc37f0d69322e43e884910f22a545718b7e9913035c22942a5854e0a944b54c878d9610d41a384be990b05f409a4c8393ea131c4f34c81940231fe2ed899a98fb0d7c2d44c7b848a09240d94c799382317450e4c778402311c3024c75988e180a639c041007a1182638c18101d131be0c9855098db0fc41bd4c6b93da131c4ef4c699426184c5004c678cae17ba632c17d0265318e03d80770a7d31865bd895098bf284c50082e316e524a64948a0d0c2627ea62ec3170e45316e041853e98b3020403e853e98af107c2c886ce92130d6c1c148fd921223f262ac18101d52d262c685be94e729cc4f649318bb217744fe492d853a0a7c4b549298c2218744fc492588d6153a490c9e908de25da48ec9e9098e276a488c0d712e5242648489c908da25d2448c89112221c0a48cc43d02ae10da48ac4210d9d238639884df11c1244638282e91346131c4d0490d84361812484c46908de25c2482c87f08d22222480c833098e21fa47ec9f113a611ac4bf48f99346267c23489ac91ef0ba430e88e5146a1c12476c041007e1722474c6031162194a472c1bb1511238625784e31162018a448c8910e05237613182a9037609d2468c301053a0cc2464c3a706a522e624686f89163180c10e860a9147064c15a8338912f09a4180829d03920a245878330912326dc26389b4911f16345a4401f91ca007a444c8cd111d2206476888890ff2354440487d91d221fa43dc8f110f921e6470887a90ef231443c4867917a21da426c8dd10cd212646c884c907f23044244837919220fa419c8d1106d20c645c8832900322dc418403b805600ea018c8b3006102260108800808b00ac0224023811a00cc0114017802e022200ac0150111004e0098088803f249400f488f921a007a444c92d003d220648a801e90ff24a400f487d9262007a43dc921003d21e6482801e90ef23f400f4867923a007a426c919003d2126480801e907f242400f48379222007a419c8f9003d20c647b801e80ff01fc00f407d80fa007a020c041003d00fe01f801e807700ec00f40318062007a400c8b1003d0206040801e807b00f400f404f9002013a005c801001501d641f80748f7b20fc3de479b907e1e6a2c0c8670b011e0e43387828edb219c3b6476b90ce1daa20cc88108311da64408768905f220441747c191021f023cec8810f391e5e44087968fa322443e847cf911e1f3a3e2c88f0f891e464448790903f225c43c4815912e20ca3fbc8970fed1e3e451878e901b228c418416f901a05ba3fec80d0ff91ea640687a887c321241f0478790921e1a3dac849106d1b1e43f86c68f6721f4363479190f61b1a3c7c8770d8d160642685808833207c20c43e1902a0f820b7c7b502dd1e1e3d9816e80eb1e4403a47838f1e01d2027c787009d1e063c0804e8edb1e0c027400b8eda002a3b5c76b00151da63b4800a98a717442ea8994950f164c5434a8d85322a325a4c017169129a601b8a68974b10ac5d2477988561de2520c6d714811d86013876081771b6405d4c3f8db230fa5b9c6d716e52c562bb8b148e6b1b6439a47338e861cca55cc29b15712c862348b20952b0a8457f4a898db22a52541c0411511037601a80dc87ff162c541425b8122096a0cac08f032902f601280bc817f009405f41bf804e06fa0e0c0270381073e01b81ce86d300e41b4404381260ffa011c02300850ca6370832886f701041bd440b8136102a067c02d019d097e04c825e8333025c0cc419d812e0672022c03b008907b610481ec94fb010453e40e7807a039a074c03d01d1075601f81d483a700fc0e940eb807a03aa0cdc097033530261dd8c0896d70a3c14581c30d8a2dac2e347618ade15e42bd800b03821d8444787be98a311b45ce4c4f83260aac1994873874a12e242ec87310b9312e62586ec989b2c343764b078dce2c1a599c6e7166530f62fd84be90b709d43f2c8890fc91e2e44b885a8eff30fc33580750f1622443bf8c3d0c3618640274c4b912a2212624c17d05a9311e316862f00c531160fc82d28f131e2403a4c43843a0812620c6e50a4a1cea61fc4d105f70bec3834c3d8e0a1c0c17d82f9099e013a61dc237046a0a2261cc31f0a161c8a05dc0bb05f609da61bc14904ed1e16027883f0f0930d62878c33881e1132618c6110e091d963b2800a985f08a41138288985b1b145ce4c2b898e1c0a614c4c30a9d225644b88950e09309e332871e984b0804169445d8d961172611c6e115b91ab6297873e8c9718fc35646498c9201843254c2184d20c5c1644a91898613842a784fb13410ca60bf818315210c9e1948083064d307e44c884509a21c1c0a1854e983b14643914c1b931a27bc4fa89b704b20c1c1984a5f89ea297a277c4ef09e2018a60cc2e31379305e14e826906020a2243cc8790d8d2cbe01f8b2e982b1a1c1908738982700b4017843c9823106c23c843a981f24a40444c0d8dba1b944e94c0b8ade15c45014789911e1e22604c3470755301e24689e2980b00b4017843e98071d7c39b4bfb92a202cc5bc4865911e21925f3c26304e92ede3a086dd0e6d2dbe1308a6296d31b743a386f296b31944528c69b0d69228630987028167014422180b3110f12345db48518c1a16a2423c20105b120962468bee8ee31a2439b40b38166162c39681158dbe))) (q (q (ReplayFast.packedGroup 6 0x340440f8cf9882e1da2676c10701e633b44c7893915a6265c2e6899108ee2c645518cfb030216342c7853d19f220fa676cced020e03cc6818d0709fe2b4c4f14d079a062b4c56f89fc9a0b254c48d8a549a0711dc2ed85d517d227dc58c8aa319f606042c6858f0a7a212467ccc9901c20112676c10701e632045698a1c820f03cc676810709f233e44c689f119df2c646774cf9820e13e467680f319f213fc4c589e3163217544ee4cf9820e13e467680f3143a266c58c8cf89a0315f467ec415103d041e67680f3020e28744cd8cd319f317545054cd38b0633ea59ec5831679041e676810713e626344f88cd319df17544f54cd38b06334a083cced01e6041c4d78999143633bc2c185dd142e2c645518b0719f1041e67e8985135a041c2ea89a6820f106c62e88a7161a28cc233846f12da0d745518375087a041c1c34cfd98ba229c45687e5161a1ddc67e8997060e0b74154833103c22f9a67ec41b1466119c609835d17de33f267fcb5b03c20cc267ec43714be191c2d54cfb96322a8c59983f519f3060429e4cf785621bb267ac99719922852679c259066133c617281b9148933b656980f296fb09644514a91804a009c13c41e78ff220d40f382c6850f0a4c1318ac3060e0b7445388ad0fca2ee43bb8a9081e703cc650828716fa27944d789d51332287c2078ced08ce2f14677cce5141133b662e8ce5114e282455f86df173a1bcc248898099d71ddc4564ce598ba0c5c14b81c919c92df65be899b13ae279c4d88263081e0b741548ce3141633a450985770f1e1f8413b848d06ba02dc37986cb087933a62c28ce78c621692671c6df15512df65be89851346338c4cf4ce59776327a671c3071672229c5dc8aa90dbe269c0e4826919c30a741444cdd84a229525becca1058a098c5be898d13b22724207830705ba0aa439188a7115a1e443bb856d167a306a5beccdd16f9337e18b8a6099bb119c1ae86f319b71b242d34cc984b20aa41984b7d84c632846648b7d131133261318cc913160c1c15482dd1672229c45288ad0fca1fdc3bb8cd984ee0b246278333027602840ae8cd7824602f43cb87ae99ab0c5c1454cc984c6103c66488bf11fe0c1c16e8b39114e229445687e5157e1e443fb8777089a0b1c1648c4f068206b408d811f0ec61e5405e829504ed3346452871e9993103c131830705520b7459c88a7114a22b43f28abf0f221fdc3bb8be704ee113422782c9189e009c0da809f00720d0408d8cb898f31e5405e45a38b061b7c2df428781e6328414389f3135e286c4ea89991992287a143c5a31362268c4d688f9133e0a8418382870dd9168e13185a3143a27d44cd89d713ce0ac4234840f0dda221440f856d0b4a18ec2ee8a188b4731e44e989890bba17541ae89d10b46273263ccca118f226344cb8c5d1997229c5868b2098f33284665856d18ba229c5868cd518f233444f14cd593e2334e2ee8b3d13dd31e64538b0d18f2334615884690dd931e6456877718f21fdc593826311ce249c18382a905ba313c13b82c9058e2f9c198811b023e068c0dc8251017a1e543e78763199f15f40f74ccd883e0d641a94ccb84c6332c4c68997131611a4207881f110a28ca665c26318f2207c20789d913c6332623482b10dda220c5598c5c98f30b1444288a518f20ac437685dd08d21754663c9ef06ba27ac2d1c63b0b06168a079cca101e6263c4d28a01196b098c5becc5d114e22b43f28bb90eee0c1c15482dd15232df45f340f3952232840798cb5130a33162ed89ac99830c6c18c8a5499270ac46494cb5996a32846608a1d133623745358b2099832b7c4cb82a119260c1c143c287110532d66508cb49523328454880f393ae262456f899e81df03bc079854e95232a444f3898b15be268265cc0bd0ed61e62548ca9108ce103c65c8bc5134e15bc4d88cbd9982317265cc467081e098c65a8cbd04c62b7c46e87e10f1e15bc5e28a0a996b27d456f898c952332d42078cb9136226bc54883171672330645382690f212a4649d8903127a230c462840f0ae615d41838b39114a22ac40a81b10e2a130c5488a5f094a15342538191040e0eb465fc11f149d32e62078263197232f64cd8cbd103e229462e4cbd91fe22fc131856f0ae615d44c886df060e0b7459c88a7114a22b43f287f70eee0b24627811b023e25ac3b184910f2a1bdc05e829304ed32e6131840f0dd60c0465c8cbd143e2ce44538cc10f2132f6131840f197e1bac2b88cbd09ea02cc660872311e2284c661ca490e2533062ba85730ade103c45388a5157e2054226844f094e1294014811f102132e6131840f197232fe3c787e111b932e62618cb9197b15c456f8a1311ba0aa416e8b270e222014315833104b2286265dc7970f0132e656f8a1e996f024c0478552996b27d44c68adf134532ce4f489cb09f6276a4a4c949002e004c00a88329963096444b4caf994a0482656c15f014a04ec090479d8f3a1e32655c81f1149204601c83d706d2002c4084ca98ade207a653c9a109f6267a56fc30711ba2b7c3914ca58f5a28da651c40f089d237616e88dc9943328465189d90a1e2722651c4ff0a0a271a650c9f513ae13ec4f34c9f84d20a2264ec1f30c0d326e4f884c713c532661f383f10711325e639834f08c1325618082e30661324e3768a231923176c647c98d08d2) (ReplayFast.packedGroup 6 0x1f9c559889f1ad61c8a143c39b128e243c4678d2104c60ba41628be705ca06d414389731ade1c8c45388a515c21fdc448873500060b2416383b7081a1e146a787910fae01bc6ae428787360a1c4498ab31672041c4e3428789220e6c4a3890f119e34840018d6b0d960a1c37b48f38bb61bb44ed84690baa271c66989dc9027106c21e439b898e13fc39a86a10e45002e1cd8813009e23cc0054005800a266c14b8005083a266c4b388ef13ea126c13180f305d20c046908adb0fc21f9c52687f5113e0b2416387350e0a0834267876d0f620a2c686c165014a048a56dcadb143a348413182e904ee343444c8893113e2ee43fa87770592313c05080bd0f2a1eac145816502453436174826304ee02dc39a84c3190f123421d416d82da140c51b4adb84c60ba42ed8a0115b622643f28b0d04ee1bb405b846715f70d7421e4adb8bb6280439a84c315b61f9c4468a2b0dd92b6e17485db1402098c6ab4005893603cc002898d060e0a5c55cc94b11a6244c13182e9155e226444987e50fea2acc13b82c90e421c8c582813d0142352c0b48afa955f098c17487350e0a0edc5578a5d0282052416487f984ee1f943fc4a5d89a61db441d4581876e098c17484d3107220f441d87ab009e0b94106861b0fc20b340918007001202ac2ea85810f1d001624d826301e60ba4183800515720a4c56d8723114a2b843fb873505920b1c261811703ca0a844cb8a5d055625aa52ec41d09221bdc21d84370d921b7c3708c8701822d4425f8a5d107d32de00a883e95b70a4c282898905422b6c4cb4ab9917e24dc13182e91a422ae439188a7114a1f9457087f717ce09dc39a82c9058e082c0d180a1099e1e043c2876d0f821f5c3d881c102462dcc03781ee9573348447f893704c60ba428585091572226444987e50fea2acc13b82c9058e1c840508d0c957314144c485090a16348447f88bf126e0ba439a8705099e151455c86ed15a6265a55cc263110a220c59387f715662f9c1638721042e34d2002c2a9000929761f6853f0366020c0ea47d5814202f220cc01510f9001620e849b04c60ba46908ab90006226444987e50fea2acc5488be705ca09dc16482c716721c8439181b5014208c428581230f5e1ec43cb87d5017a07bc2f58791083200146b78ad31285000e690826305d21cd438284c3099e2abc0018723114e229445587e50fee06c45488be704ee0b2416381b5016e10ec2338cb70ece1e146a788190fae01bc038815d03de18446b940038e6a130c375826305d214145d3800312861b8423c8c11159202dc52e4ba780522e9c54840038a160ba43828aaf0e6a133c69082631ad61db400180350f620a2c09187eb0fee0b22690c26305d2348255cc49b04c60ba455c889911261f9458687f515662a445f382e504ee0b241638b390e421c8c0da80a10462142c09187af0f621e5c3ea80bd03de17ac3c88419000a35bc4af8d5988de1ca255cc49b04c60ba439a84c3099e356455c8723114e22943f28bb90fee2a441648d4f02ca0a2a55cc7351ae2151455c88e69ae7010c2a94d718e6a15146b48d6b0dda249a690cc3f1132224c3f287f51a4135be284850b04c60ba46b5889911261f943fa8ab304ee0b2416387211adb02e46864d6b8a12142c13182e90e6a1c142678aaf0ece1e1451b88611ad61c8445388a50fca1fdc6a782c89ad7098c174866d0462198c16386270ff21f944724aaf84c62aba65dccbb017935a613182e9110a220c5708b270fee2acc39a8c3f05921c8c267850b1a9d359e44e81b10a9d359604f8413089d358e3328a069ac302dc6084d5f88f212444b84d5d8bca07ba6adc35d0b55356613182e912be176c20e894f14562bfc4428b271aaf09dc05b8d5586ba10fa6a9cbe705ca06d45274d5186b210da6a7c26305ca09dc3b680a10f62048a6a6ccf114d729ac3764d4b84c60ba43368671046227b44f582c70b161fe43fe87e5113e23943828aab13d135263d5877c955f0b941068aaf0fc12bd628b8af49a1f0f7422640f58a1203d2079c0f31a1e2e8c4d74d478dbe17226a2c9a90cb226aa6a1c4c30e29350638a87130c8e139269fc5750ae61d92687c0f31a1e2e8c4f94d3d8b0616144f5866513d934ee4f7865913d9080e0d782029a731f845938ab31672275421186e1090a2b263f588a505161c8c0688ac89647120c5914d37822e12ea69ac23114a934ce58687f88f3b0a2c61d879d01b903d607a854c9a6312045e24d2f93f619644fc42e585ca06e45f34d2d89322f12695c57d0f2134a65248d278b2607dc3024d2585ba062c1994d1f81ae25aa687c0f31a1e2e8c68f8a1e9a47005c009803e9a4309dc09e82c89a3f266450d849b1a2934763d687d103de0b3405081229a37160c68cc6290b49345e2c286350b513456158830719b22ce439189d509f2344e2ea8b1914113446442888d164e1fdc3bb8d0b84c60c1c16e8d0a9a1f03cc24d8ba3143e343c2828ad313a9343e4cc829718ba33664568777114a1fdc45387e504c60c1c16e8cd89a1b08c457d4d0b84ee0b241988c4f0666028409d8251017a1e5c3c64cd78142335a684c3ed1811341e33b85be99e30ac41318cf0998b197c52141078dc2121437940f381e6041c662898d13d22b4c2ed89f099db13e40688b00998b041c0798ced130a26945698cc49a07)) (q (ReplayFast.packedGroup 6 0xb1432a8b3d0bd610742708c050e462ce427c8d5f09722d4421d843707760d1c52580c9018228840998053010a01f46948c08967b138424d85eb16c21c8c08b84f916a11f462468a2881e730dc25c40a9800a02a437e8758815302a44f9898d13e2176c2ea85dd198e27a2054c0a9167a13fc07987d0967b03cc4cb8a1b167a33945034b3d932e33bc56f8b3d13f933be3ae800499bf132466f4ccf941e15c44fe479b860e1d5616e8c4e81e702a44538b0d01e635640028ccf13161d544568777114a1fdc45387e504c60a8418382dd16b60b24163833104ee083c08d811f044a096c05e879b0fbd333e05488a7115a1ddc3f282b1060e324e16e8cfe81e7126c05480f30fa3265c2f5c2a919b103ce24d82a119b102a605489f3131a27c462e84f91a2233bc4ba84f913e60b14079841d09f227cc27084bb022e2634158894b11a6244c13189c90a32145c2f580d319ee221444187f7149a0c5c5218c3b05160a241678a3701b211240e287d10eca333c40f45eb89c2107424d82b108ce28ac2f58c929a2313e44f88d1119df33bc6504d1181da27c420e84e10976292c21f8d0d8bb60d744f44cdf8236129a66ac4a7075e12b261bc17d097d02a60548c5c9497053c05780ce81530b1427c84ff0152286c4f184e116a2045c18b8a4b16c3098c16e8c4f05922cb63fb8804949713fc4f1850513a613e44bf80f388f603ca054c0a9133213fc68a40a981520acc23786ed110a1fdc27f84f904c6292c4c584e116a2045c18b879c949702a4159846f0dda2214284850b09fe0c1c525890f128e3442525c7f709f2098c2708b51022e1e7616e82c88eab1a743ae40a98a0a13e405487551332344c4ea475588ce13fc27c82c50eaa03cc4c5475589f217543aa8ca1163227723aac2c501e517ae27c8263058a220c52680f319422c6466f89dc81e710742708c05086e10ec5a884b9029e02bc09983470776021403b8a4b075502a628285090a16098c00280f31256258c4cc8755056233dc34e888511061fdc5268317148630ec3ce828b051201d405480a5039221a440f82cf0bd619ca079c0f30a12142c27f8b2d121e251c61b4b2d8986141427c8263058a10745a884b916c20ac467b8b2d110a24cc4a18b2708f610dc21d83bb016e288413c87170376191c4a74b6189f22d4420e84b9180a14141628939131225ac23d843708760d1c1dd80c9018204cc38b808514920eaa173c26305cd03ce284850b09fe03cc5b0890f186f262c1588d1119ed2d8628284f904c610745b08999130227541588cf708f6220c5268317193e0a2c0e480d114121b9c22f4b6189f213845a8811716c103ce049808f01e624da5b0c2a10dda22143fb82dd18412cb613182b119ee220c5268b2d006a00dc1464b2d856233dc284850b1a210b9e1738c36872b0edc3b342bb8fa207ba07bc26305ce2d82079c555165a33da069c2b11a99001607980051362034c4d189a1098e03dc6ab88a481ef268c5c689a081a7001407989b11276240c46189a3130a126c15d8cd5114e22945dc8ae10fee1e2c6ab84cf09a209a418b8ce10ece1df43d587cf01ee0a8c1458c9f01aa034c68681c5038e0b241678763146e1c040f7857d0cd60e542f740f784d20c5c670896d092203da670c2eb0e0a083416340f7862e1344267893b11861df43d58ce104d20a4c1458d0d01ed338618b82690dee1b7c4d381c919c1335600289b10576268c62e850515a6267a2a2c26919a90b2e18388768577001407989a3130a26b416588a7114a2c345708af1098615144b682bb1abb11bc3764545935a10744c285db1ab90b2e00289ad01e626c44d18545059631726b5c0c502b135a61d98a548597261415d846f15fe22143fb8ae1093624ec48188c309f2142c2848505133e35a426784d1062e1c846b58a370f5a1d9c1758705041a09be16382cb04de048a6b5c6711632269a6b4c985057611bc57f88851aaf2b845784545935a10744d1896d0a8a2b846ab8c5c9abb26942478a289aaf2614282899f08f60a841348317159217546ab454592da26b420e89a315e231744c284f90a0a15144cf847b054209a418b86ed110629341458c9f01a2072422f8d578dce269a669c5db0baa26945d989a690ef0b8c1c8c19306650a1e3708423090a09a456440ef927a004c00b801510ed00160798005050e266c14b899b05d2320c39a88930fea098c18089e70592046c08f889d0362203444c8bb90fca27d45f382e504ee23940da8a011a9e2874669839101de0a2a1c8c967125e23bc4c180bd020e1e543cc89d70ec61db420783910949353e2ea8d3d90d6282a479c46913ad0a1e00280f311e60a5c00280f3050e23ce4c6898b062e0e6a143c00504c603cc174828713b20c1c47987e10fce1fd4559889f05921c8c24e873491e70c1c479826305d209dc47280b713d222444498ab30e46334e5698ca09123276413182c511221cd430684c3182232844e48723081e229c3c88adb8ada1692479c9d904c60ba44f885db13d223cc39a8cd30fc21fd456d48f391262acc39087230baa195469e88f31941334e174826304ee02dc16288910e6a18342618cd30dda119c6a5c43b1a6b1b342d24cd3910a220c3fb8adb95660b2424e872291e72ccc4f54287800a03cc1838d210736233c48789471ad223cc4f182870fc2) (q (ReplayFast.packedGroup 6 0xc1c27c82630baa28142c18a2113a21b9c59983750caa118c39080d117c6229a510c50f144227822d1ca150baa28142d18cf708da2c644e845a3942a0ac4442888d164e1ddc2d14a3d890e288626b841d1451230e23e8a3c90130c1c39188a7115a1f943bb8671056217742d1467185ba33d22d1cc9314290a1e50d85dd142d00162d189b1130a268c4048ce7000a345427c84ff0a16142428289a1133e1b8421183071276240c67784810e42116c1ba89a70cca19c44d48a371186227c57087771a1625b414e82869187108c49d88c3058a2bc417684c3099e12e425d8767073e081c5108c109a2b0c1c4d1898519de1c8a689c6df0df1342e15a82ca99df22945708af1098e268420e84c305c6229c5dc83070fa226945b989a91a1619dc6774d0b8b9e269a677c6df186e162c2e082930386327a002c8090dfa1d6c00242ed89a20bb438342eb85d61886310870499cf202437e875900092ae610b87049013168c4d889a3130a00144d788090e9a26ac55c84f909fe14144d0899f08461b84240845b06ea174c4d34ab9930a268c14e8ab8991b130c38b4ab9860e1c8c4568777130a096419b818b06620b7c17088a910e22ae412c893b1206230c2e985d9134e26945d9860d04d22efc35281c719192ae64c28ab918bf17644d24c4d856a064c19b48098b4620244d74aef8392327a55cc6590cbe26a44d388f98b16339a404c5a3135a261440485db134920262d189ad0542168c4d88985000a26b4404870f19a520264d689a306ba20241cd88a711f23132404c35d07362bbc4cf45a38006266c2d182971336202450e8ab9140223943f3889f0e6a317c641841d0b9e282c66cc6df14b12ae64cd8809143a2ae43f3889f0e6a130c6418b25883a1f4256fc5890b492ae6174826304ee02dc4cd880910962872451cd670e69212e246884186ba2c942d348098bb6353c50045a38006266c0028a1f15721d3450c82dd04b221044cd874d1432096416e880913360aa416e826304ee02dc4fa85a31a2235542708ca108f22bea2d1c99b0e9a286412c82dd0b462106500880911b9168e4cd874d1432096416e88090b46266c3a68a1904b20aa416e826304ee02dc420870f1146200c15482dd04c609dc4258ade914723444cd4891832602f2425c0b708ce103457d484188ce2bda2d1c99b0e9a286412c82dd0b462026593880511a1168e4cd874d1432096415482dd12ce24bc477826304ee02dc2d18809098613844f388410322224419c87771095210615482e504b20b744518adf1082200c2a6854f06620fec1fe818b0606295256fc26315b61e3a451c2a905ba2f9c0da826304ee096420b84151aa61dac1fe87990a9a02f442587771145202669a8d548b470b74131899b055209dc05b874d143209644b488f10c1a1c3c32286310c8e3044509806313ae04e46aa840d0b46200c46845a385ba098c1548277156e35945f381b504b2259c49788ef0f1e11342be857706c2354c3b58a0b07fa1e642d180bd0caa228c40486a49573000c4cd8a1d143e33bc2ed8a010c7617545d98a0a912306440a4854e8737106c23b843681531074270843a800700140548003131a0e6c4f982a9060e0ba444884f91572126c6508b010ff203445d8489185520c1c174894b11a6098c3918adf114e22944f487e515c209dc55780b7093622423fcc2630986127460882c9016e1fe260dc7e504ed0e6e4c6894b1226098c162874d13de0c1c16e82a91836201c40288030fca1fdc55982e517ce0b24163872305772c1439081b502d208c407bca370cb20aea001c00301ee0ba40548263062e0e6c66c8723167213e44c48b0101a20a541458bb1149a151c401833299af2b843f54a35946a1cd22f5ca3504ed000e07b82e90152098c2f584ff0a160c1c6888d0b05523484001889911261f943fa827719ae0b22685c4ff055e342c0014d11883610746504d0b855e227c3bb88768bd70c1c1cd85eb0e452f7639a8bdd0a9933962638734998f024c64640f7815203dc4cc82c5198e13e427f85051316262420e84e108f22c0425d843b02f202c452580c90265331e07b830711fe22fc39188a7114a22b43f287770f3633944c5826305ba0c1c3fb82c9023e046c1638295177e2f9c13b822d034e082c6634ce58936336614a8cd8967b120451e40f784c62cf407b892b11d6279427f830705ba0aa439188a7114a22b43f287f70eee2f9c13b82e5058e0b243cd8331036a046c08f8251198d30de36f88b881ef02a4002874d01ee30dc45388a5115a1f943bb8ce519ff0c1c664c2dd199133963fb826313c2248c471830705ba0aa4199833104ee2f9c16482c705ca064412880a1036a331e05e87950f9e1d8c68081ee986f0014054874d04c630dc18382dd05520964391833109f232844038b01177203441454c37971a278207bc005015203dc45687770f352d861f2840a81ef0abc3a6830704c61c8c3908b0509fe142c487894713c20b743cd8b610cc6201c3c187e50f6203dc13b80b902452cf6054849b060e2cf42f5896312561074131872316722c1427c850b13aa1b8423c8b0101a230dc4c0829705162b2469c8a4d0fee200c6854c378e46142c582872112c624ac24d8263055e0b743cd8b61100e20143f287f701ee09dc6b682c6967b0c1c24d8b3d0bd61c8259ec0a90936) (ReplayFast.packedGroup 6 0xbfc180830d106e23c416a8749190a1cea6c8c47f1b1d1bde15f86f69b1f00bc016881280b7015c017802d00b610f4175841d09ed363636c85eb0e09362e32c8a849b1319ac3c4462185f2188218fc31f01aa0a2a6c3c02f005a36162708d83883a10fa6c0c11705a91ffe3b687fe9aff122c5f14d7d89122f8a6bac41d1ae935ee36e87389af3036c22748d98b4e2362692c4f90e7d0c161828d24967f198459f4143866e050c1984c3b85d2312a18ec31d18761c826bbc1ff0c0935d62618c049ae70c341444d718cee2cca6b7c1831adb05f416b4d2982ee34a40cd4d658b7e171434181d29aaf15cc2ba87629aa709644684b61870e2d841c54d4f95c21c0a6a6c61d003d34e63c788929a570fb425f4d2982ea1cea0bbc1770335168e23a85a29a4318d43198062869b0d341f2837a9a3b0d941b38a389a0f1fcc3634d039432174c4cd4cf7825612fa5ffccf714020d745ff4cf78dbe324a677c4090711339e1a2837a998310242b54cb5881e1e42649ca0b0b9e266a5ffc6df14161b244cd85a70b9e28025d3c21d05b12c261718cb0955f0b5416c824318852886186826117fe29da47bc2f7031a0ce2404c28b08a60c2c3c446c38d8609d23fcc17703311fd64a68015002621fa3f3c58b1a0d1dd636b82f90c4a1c1234fc57504ca207a30fc17901cd12762c6858f10f1114e145823305190d0600a801700790c6633b85c085d700b4017844085cb144c38f420b8a1e272a0aec0ad019d03ee3a8871481e300140ae80d3132a0c5c47f88bf126e0ba4131854305ca265c07887e7114a0c643908b050cb2197c4c9899101f6226444987e50fea0b1c16481690f0601d43cc87d7035a2a2413d80a1027a0aac05e41ad8346082c0f740fb8dbe162c47f88bf126e12743ba898a81e323fc45f893705d2098c39188a7114a1f9455f8ae10fee1cd438282eb058e0b2426181410c3e187452e876d0f0a1e0424f811f0f321f0c3c881ad03821da4544827b068202dc15d8c1101e203ec229898885cb23fc45f893705d2098c2a182e50e460c643908b050d3e226444987e50fea0b1c16481690f1a1f0415085d7148a068c10581c08d3f0ba434f870485cb0ba413188a7114a1f9457087f70e6a1c1417582c70592187c30e81410eda1e1452e87990f86127c3c881ad0382291413d82b3057508c62eb898e81ef06940e040d382ba001406980f704620c1c15482e48fcf0ba41318ae10fee1cd438282eb093a0b2430f814114b90b963fc87e705c91fe63758263174d1f9e47b82e9129e174c4a98ce7100a160c5708aab0e090b962a182e519de227a172c2e90e6a2abc287849d0ff2242a118c0f7062e1224154895b11c6248c17482630a861f9c44c88930fca1fd45598a8904ee0b9416382c90e422c140da80b7014205a4118878d00ea1da433187d713c207bc2508d2a8fcf256c47182e90e6a2abc28787f913a116063d4882a81ef0a1c17482630a86248c471895b062e1c8c45388a515c21fdc39a870519c20b1c16482a902820edc3c288610f021f9413188e51512189c0da85e51a062972069c15d000a202424382a9062e034c2ee895f124e239c17482630b02144c28a849d1132224c3f287f515662a2417282c706321c840da80f6893b145428982e904c61cd4175849d0996133416487670ffa28dc45683188b03034c2ee82e904c6278c2c088990fca09dc05b86628b03034c2ee895f11ce150c55740d385d2098c2a18a151246238c4ad82b10bb61f9c2338cf701a622144418ae1164e1fdc55987350e0a0b9c1db878510c2189c2c082c70bc61c822c0c88515c21cd41748705076e2c9c15882e70fee176c18d8cc10a2616023f3ca150562256c47182e904c6150c18b8a210fc21f9c3fa889f05921cd424e8aae9443285415882e90bb627ec1318277016e198c4f0850f13a2106c57d48f99126203425247bd8ffa227a15dc11f023602f20aec00502ba0aec4cc87bd091213e43a78b9b1316143c51089888f7b122414a82dd060e098c39188a70fca09dc05b874f09d610ec36586f2857705741318005196a1ef44958963142e0c1c16e82a905751ef624487bd0e9e2e6c47c4a218e9e13ac3388b01144204142b24a218e9e13ac3388b010aca02b40a980ce91f323e43a78bc51442174c4e64a218e9e2b4a47cc2630a32145c287890f128e0c1c16e82a91442201c40288030fca1fdc5598be704ee0b9416483190e4206d409e8a370cb234723dec4890e9e2e6c4f0850f13a21d3c5844663883a135c21d42878552324a0aec0050a860a1c4cc8997132a0a84183815d0e42196432f89931322175c47c898e82bb0b7413188a7114a22b43f28b0d0fee1ddc5ad82770bae1bb416382c90666068c105813d02ba03e40e081950f7a1f0a15dc2bb14410c6618c86630e412ba63228ae88e631cc46904be3805a00bc27584408e63025c04d87310ad519c627585a3883610ea143c005050e20242d18be3060e19c2690c097013615a268ac577103d33d61da8a4e99e7160c5994cef8eee339e1838a2099270c1c5108ceb0e4519c659388050ce12f8e2d1830717c61c8445687770ce317743384be38cb2197c2ee8a0f140e237447c89fc8577201c40288030fca1fdc55982e517ce0b2415d82c694430b7467945a389f20c1c2d1897d092a285415885db13f6))))) (q (q (q (ReplayFast.packedGroup 6 0x2cc21b8dad0136026403c807b0e8e0d244a885830b0a168452843499b5a1d4c4a6874712d21d344b286cd016610ec36486f905260d2453c8bb51b650d2636480550d9a02cc21b83490b2e1be41498dad0ea625343a389690e9a259421d809b013201e4029807b110e17f46d988310b262d626d9c96500f201dc03d80c1018e24d4077819305e629dc1868db181760cca2fec6cd0d92026c04c807700f6183430986b512b217f42c98831015e02b425f853d08bd36be09884be9b5b1b243794dab903e1fac5314da9881e32ac3884be997d224e26d3c26b038a35ca6a8c41f1aa1171e36485c69b4b032c21d4da38712339c1c548218dc620826d0c60f0bdd0f76282871f089a0f741b44d9f8b26295e52b82d29b3b0af40224d9b883611e421b4cf9882a33e26ccc6e706ea2a8c59985c7169203842c7803e995f12b42528167028232ba6cbc409090e15826cacb19154606040734d938e422c140b0822b146d364602788630c4d363e2cd86c29b0f031c06681349a5710746958b509aff24d400a80170026219a6bec261052a0a221a6c38b069a0e1a361c6bd0d8535de32b89a89aeb0d04144828b0392035c4bc4aef930a269c4d58cb113390d064e68aef13650036006834095d300345744d21801a3482661c00d198535060068d409a4700346914c77801a31da03fc00d00fd31660068c5898eb003463a48e1801a238203ec00d00f900f6006803c81030034040403f801a00fa639c00d18e50106006804091db00344764c97801a325a52fc00d14bd192e006864a89df00342774c47801a311a5a7c00d169d1906006864089cb00342724a8b801a2a2a031c00d00c529260068a4885af054416b4d698a1e1c7a694c48f019d3216247811098770eec1d44c1382a204d25f1c58b0dc617225b5c0cd050928d6282854c8e1b0bcc3864451801a00fc02085cd109a162c33b85c287b711441ed844e91e306dc132827891ab035c07f48cd89261bca462c493178922f651a8a889167162c3458d7690431a2439c427385de06f413947118a1e1c8a119c40f09f6113a113c4b902c70fd4301416182c2058c39141a98662068638280bb95c2201202dc6d51875015e119805680b306a40d0827480af089c198402f813e293a016c1c3051d00ae314882080432ee455f8b6a80231d345e2400d801a23140168284801f1d4c5e2400d801a23c41868c13001e0044456877700b100465f188cd001a23c40178ad511a9003e5f188cd005e235400688f11772229c56a400d801a008445e849100b500360068011001e1c4441b8be3119a00bc46a8021117a0a5402b802d005621f436a84690dda220c4468a4d0eee304c02c82ff017622cc08840bb801a0044007802f11aa21f45f188cd08d21b5414a86ed1106293405d4059805e008445e8261052a015c016802b0516034402c811098a3071c1444c2985de06e413a420f85de09d410783309827008424788bc9167066c0b882d480b306140cd817502e20162388c021117a0a54008800f001a0c0416e871108ce124443e86d50dda220c4468a4d0eee327c45983308e230034008800f17c6233401788d500b621f436a84690e21016e5f1802f004222f402b802d0056003436e805b0e8234a408880eb18aa05fc39d471185ba0c045f188cd004222f414a802d00561bb43888883030a293405d811080b30044007800d07a60162409c47b102530163e081c097c7008445e847b1b1d2d765fe88049617092c1954a4583fe0c8416d490185e60c341308295114e22b43f28bb90eee09d414488d983ae23061798330916f098414a830b01b60a2a459c1dd11811c463768b0b06650f4e14a830116b90bae32c87208177110c13082950022003c00680d101d605e4145817f0602016616a8836805f008445e8011001e00342458d7f1102304c17584c305e61b641308295005e0044007800d0d9a2b5c13a883f03762362010c02111aa0164261848705d5016601088d50022003c006802f005a0164419841d09ae10fa02cc02111aa0044007800d00b221f405d83d3061a23c40068011001e0c0441b82ff01da11b44448ae70c3e0b521e9c0bb061a23c40068011001e008446a805910fa2bb4440830997ee08565718a948177085418480bb11e10c2601088d50022003c006805910fa1b5414a8ac3114e2a3458682f30dda22042338be2842b008446a8011001e003405d88f10a1e222423a8d8e8177008446a8011001e003457688811762034406b8ae711110086006800f00220084440805910fa1b5405d8bad1b0e20cc27d8889083611dc60940bb801a003c00880211102016443e846f0e52220c55b84c30022003c0068d87180a20cc206841b119a13ec62840218022003c006805910fa11bc394888d0eee222c0d88885164e2b840c985430daa098414a82f301762914627821506120c2c388819308de22dc4598021175a1c342aa83d31ad1016602c8d7d091a016a388c011001e00346ba890080b30044007800d00b2222423c8d8e80b335f446a819304c20a5402c80570022003c006844308d6035c6c38833081e13ec57c844f11e220ac55f86dd0e821fcc422828b05fe0c0439d8739106e0fd4642853b05b6020c10285f718521c426becd7d0912003400780111102015c6c888cd01ae00bc01682eb098610f433186cb1762) (ReplayFast.packedGroup 6 0x2c5a6f1c42701cd37863a98ad285970b2c6efc0bb170137760288a490c0932de0288017196d376e2338a949bb305446144dd786420b4c122873e9893060c62444e980a213a427680629bab014400a8013002e20da6e9c0510e2a13d466144e780a2139c6614dd187d60d2c1d44dcf80a20e7c03184dd024a12ea6e6c6930e7d372e23e8564985305e46144105820a37260a981989b8f18444d44dc582560b626e1c37108b537060428087065536fe33289a89b7b0a844d647c58f8a1efa6ddc2f504ae0cc26dcc5d5130936de29486850e6d011602880449b6b0c5c13482909b671c0c6d6c6a1158536862e589aa9b3f086c12f4d7783ca17c26aac47f08b534961d381311b3e01fa691c6a118b93476559880d0e461c7c252823707b22d4a687c1d103653416134899c99bb0ef41d54ccd9a721c0a64bc9b9130e173c4dd4c7d937206ec4c34aef933a0b8c5774c6382fe0c92630c4c1097205440994c4b937e18744dc4c29816204ca5ffc96d133a2fee14f830110ed0036028801300192fbe4d58d77134d2fa62e785cb13292f8e0fd82d287730f8c1dc840a97af07fc1694bcb8a6e1a3439b4ba984961a525d0c051002a005c0098880973f272c5ccc5cf13112e5e124805380a2014a078c71b01e1000e13880028e670a7c3994b6f85322dba5a0c6c91681171e028814f00c5170e2e385c281a71c6c0694b918da2312a5c1c0391a3903c613880f080071c6c0014a21852a28825bdc8db1a092de62b88da08c431b64310470d8db21c325b6c2a9185118f631e8c7c8d3f1b6c34f4811867e20425a0c6cd192d223e373888e966f1b9459b48a18dae2282597c6650e4123c636d88f096471b9c59148dd8db62372560c68917c519c623a867095631b745ff49698b0e3332101c2410405187e058861e893b162c24e484d80a200540098017109925965a0896180a2004c00b801511d9257606080b492a301445974053802a348a028c05312a20d7402885a692b31b641798955852a2f5a4a6c4c715e1240636c89009293107452d494583162db24a0c4ff098e153249ec7410e2924e61748d8c926b0b8c6a948f585e62a7a45ac6d905d21c12443c6e30d9d20c61868d7c8fff070c560405380a625a45bc87ff0e8e2e7a3ffc05312d22de436e8b7b0de50bf63ff82fc8ca3123c21d437b84021812140c423156108a61808b82835f0bfc692854e81670ccc19c822904b5026e130828c8133181404bc1af03a5022e371867f0b8101ee00d80ce80f32f9439040778922344a02ac21304320ce2029c9390b9e255402985db12c1014e02989390bb22574246801080a724e404d809912ca014c03b861d0c26257402a895880ef014c4b286d712720c3403c871b00ee0cac03d89590ae217644ae808b0e422294570878b0e0a17c417181e505a62502045c09b01322ea203dc93900f617644ae407b9272014c04d809900ab0a0435a405392ca1b5c49c829d061a025c4a6859711ea022c02988b500aa18343298651050201ec4b0837b110a220c4468ae115661ddc381870518722b0c582814b099e151c17a8cdd066d01ee49c860d016624f4140807700f21b5c38d832b0136026403d86b881671b5c14e81bb04c20bcc54f8a7680f701dc03c807b012e2534306882512921c6c05988310e0a224c5598ad5128a1b842118b9890630b8c6128940850319dc2e789548167221c02880b305021bbc36740b38166025c02883a70972318c37086ce85030a044184887885610a44184825898e1e9c398c4ff15850dee3698097129a014437685cd08d225545998944812f025c1bd89610ea62094443895c88af0514199444f8db20bcc1308276812f115c4b2809b012e2f2c2b3844f0a3e25a4398848912c21b44245893509f2119c5cb444f8e6211d44a2848912c2115c4b286d1091624d404d80971796159c27c846700f201dc03d8949081e2e445d0888282d71c8c0b5844e976b0a8414743df87be343a57acab715662bd25d7c42b026212ea5ccc0510d9d2e06171870494a30bd4198445788ae1d3c1bd89608e670c34531472d874e12e222bc4570e29136e12c833888af136c396437b890e2fa21a4c34f06f50256109833080a301441a48be912c10146630858312aa161402889650692258404d809900f201ec2e8895d0e6618ec528405188ae01442c18bfa80a3115c028844300f625545c089510b0e0dec04d809506ba0e125c0c3490b9a25822dec13105b1115e22b834912c21bf45f789510b9a175c4aa895d170216f22fec6cd0875115e36685fd0b0e16244188457126a03046aa44578692258415c807700f201ec366845700aa17f42c28587075612e44a48477128a103c1a489610b0625542c4883112b2119c36886ed110a34541ae843f018e09840774b7785d209da2fec95106922de222bc34912c217f422b8b7712a1115e1a489610136026403c807b0b0616144aa869b0ba2257422b86b48b7b0d244b0809b013202542e686b5071216f44aa45fd8692258437e85fd170225545d78457813602542c385a1070a0e2c22b8c6c9703014c02a858b0b0619425acc2f304ed29e640c80428bfb29e44a88b590bfa25725acc349173129e61a489610b0625542fe85d112b917f604d80990d6a1cac35d4349891a0d244ae85fd110f2e044a845fd8d9a02cc3e843498d9a)) (q (ReplayFast.packedGroup 6 0x30643088af1137d39ee4e28e7b13613c7606b85449e3726f450889ed1326342c4bd4f198916369278bc9bf01e226aa6e3cdc713553c5618089c4958b108c5624e5b9cb62872113c3a5044d058e1d281629e2726dc28289b29e230e9428e84b89e1f0b34786c2c702ce048a26dc4db132107be16682c9045e07ba1a0c9b306020d020dfc7c1037d3c2e12c898e839b073406c8b82815b02b401e4f098c0609143044f079df201fa39ac9bf0e6a26aa722c6e31c893c1639f84b91e070fbc6044f0194021b4c50e4eff93fa1b6c4d64efd85d20b3277dc461015a31ca77cc59303fa1812779c125025a3bcc0314ef7897205f425f4ef58bb62122779cd2700f934161308d049ddb273c4f68eed16713bc669580a902fb05f473e4eef860e26e25e8cbd104fd3bb618389bc9dd706ec4d74ee9802604ca763cec70e0e228460c4bff97fe268a773cee70cbe19645014ee7940a19945064ee58dce116a771c29b13493b060c18ec09dc301fc1954ecd8b263b3276fc9d5135e2dbc4c04edd81ae2ec23dec2e30f7a1cd276dcaef135d3b664e087351359137626e80629daf1cd44d587ed13513b560ab82849da71fb44de4ed19366035c4b74ecf84961cda761c2dd1d851ef63de82c69d9b02d403e4ecb9412286c764c5d513313b1e57889b88d6f092c35b4ec5848608f41104ec39386282450b8cb1133139ce73989fd0dae286a760c08502f630242604ebf93223a144fb4ebd932a24044d54873885621cc0094ebb9836229a75cc6d50da6269275bcbaf1d6b3aac25c4daf80260fb40ebc42b1b5d016602c81d69d6730443708479015a1182749c9c1141e286c50a8e9313593ac62f182c69c73098c71c4e7f9382287473f89969a8b35144d84eaf9386287c4cc80d3135d0d061a089889d5b27044d6826305911e76131879c95b32b644634eab98120d1c0404ea9800a3a9e7038ea698fb31f44ce44bd883a3aa425e4dbf9b7e269a754ce7d08753a9e4ff86db135d3a467488c5c9d4b28443328a089d4726e44e085d7137d3a8629984b91d3f10a421580809cfb02bc73e4e9d938626bc46e89989d370bcc4d24e979d2e3a6636886d913593a5e50d86d5135d3a560c1817b16a13a4e30888b49d2333ac6854e8992523a244ff4e8f848e3a360fd81b29d170c8419180149d1328443078a169d0f28042eb8a189d0b17645024e838e461c84732865f1cd13a0612582430c0939fe06989ac9cfb053c0994e7b8daa001273cc087010a0c9273bc9ff0bae285a427c263109d39d64c889bb1992269a6f5cdeb131939ce36886d313fd358e6b18a0e9ce327e433289f69cdf27fc5048e6d8b9e2662735ca1f13aa14144f94e559caa272a734c9eb0a0a2732733c99b1402173c5054e659432274428289ee9cc7163c5404e6199d6387272fc1d50365397660589f90aee27da72dc9d30a0a27c272cc99513f6176c50a4e57944627f2479c9f511e6287272ac50513d1394e72889ac966b1b8c59a4e519356175c4d24e4f9c1a28a2726c6e708c129a653482889c970cac16a472d80c60e7c63a417982f202c4075431588521cb2189c313062a28da716c0151c59392632187129a5710746958c09097d29ae36a843f086e02dc2338a6b04ed2d0e2048b429c8f103c27d846908993916344873e9c87383423d8da49c8303842324cbf823632fa71fc0e1016938f606481589c7726342ee89ee9c730ba445a8e378f7a0b2271ac0b70b45370e23b8dc29c67156c2ab84369bf71a446fd4e31874e180a717c2f306651ade11e86b69c5b004c00b887a9c571a04341800c843f1ae4358821f04bd1f063e087809aef35dc1694e29802e004c00a88889b9f1d7c39d4d3795e20b242618d369b130b8c43b880515c209f2598c58f0b1a00f2460c48b09d210ea3e2c5211b9d16de598855088c719b46c4445d88ba118a1cac41d16a212e4095839f00c5075e179805706621b6413a820f03ae073c3e281c0805f0c342db8579005d084e17988071132229c460833314ee2fdc1098d93028a0e52713c331165609d2712c6e108f22e123fcc56b0ff21582711c48d16d100be17986d9052a098439088a7114a22b43f28bb915c21ddc144828b17ee29dc107827700b205241db802e9c4307943024e1f952625c270ec259189907f60fe80149c37272c2ed89889c331a4c39c4e1795d21c5a70ac2d902f604d2709c39314a938463a18b4e9c1f09fc5e882849c1b106c36689890bb62c5c4e54b538e422c145a94095843202526d3c29d1b4d382e09a806302f638260fa82d29c0f1b5c36c89a49c0b1b3436488c29c0703043284e019bfe263c2ea89f69bff17342ed89909b3b27fc2ed899880a301446ce4ae980a22ba2690c0511a41330e0288cc29a8301446a04c7780a231da63ac05118e90056028801480270144009401780a2005a52fc05114bd192e028864a89df01442774c4780a2311a5a7c051169d1906028864089cb01442724a8380a22a0a545c051151529f60288a7c80c701440314a4980a22922609c2d905a605ec6094dfd8d0237ee1b985c29bf301440298013002e00546fbc0410b8537d602884e309be018a6f9c5870b1221f220cc051002e1062607c0510a6614d46074df180a2297c3274def8d9a0f241e5843e9bdb0c3450c4deb839227aa6f4c6c11bcf0c341454de58d92) (ReplayFast.packedGroup 6 0x31da7b0c2c51ec13ea62c49016987713847d4463d8b0618f21a3c3471875417604780910671416e2828c2683df02840f74ae395c62c8269ccd391e45416637084850df12dd63aa8b0f16dd16e62098b74852316e41485057939a274482ac5d31311414e14a829f12d941465dc88071c3a2662827c2bd154d413673c873ea00f401c1d5504b961e3b4a824c2bd0df13b4e134829f1da51aee35d86b90c5e1a6a823c2691a0e305a7e2c9e91f8a27aa822c7910425306e60d8212a08701cc12d504193d2173c4c64e759cea40be5958f28a01f26544df8a0513f626ac817900ea07f272c2ec8988a07b269430789a8a077269481cc5d91309405600d842b202a130281bc2dd15192e6e3a78b9aa06b09647135033800a2672818c9af1d873b0c4e1502f959e2372816c013109122f60dd82a9117940ae4fd865f140140a61e58652a04f01f4040807f171d3c9e79389b8a04b01040408fcaa0473b9c32b8a12a043107426b901f891210da80ec0e901693ff60098ffca0372eec147501993ae19944e74dbf9b7e26c2738ce711401376625c8dd9098138de13482e317020c0471b50178c8e16a280ac3ef0755404e7bb8e16a0232814807cc171329403602f83aaa017273c531897aa01327b40c9897aa00f161c3674f91936e26cc7f7896e9daf3e447d44ed38602298a5d2c9a50ade269a34ac08501061a52058c0b1174a13041de84ba98cf15dc6334d179a2e37d239aced71da61cd2625c7030e0e0b8c6254d4d802600546a6884898332b843c58705183217bc32b8b81137d370e3728dc2a00b192c2d4500386463dac03e4f7d8c7e3df43254fe5877a13027b7cb511b0605ec73e4daf9fca2d4267bcc0f0d0e0c8467b8f571b5d05461d28f6f02a2291a800c2611c1e26b27e4c3a51f912e2e3158b8a9edf311c7b746ad8dca1ab27ffc7eb1382281c60b899691cb0ac44724ffd802a005c4244ffb8c821c627fcc9e913963fbc4bb4ff193e627547f789809dd33fc44e74325810a021c34283250e792e3e7748017171d3fde4c78c1713713fd63098b809fe7305c4c74ff193da25ec7f7c19311a93fb64e189af1fd70b74156826314d53a7674e89fe9fd30c84612807e9f3f3bd45c08eca9deb3e7c4dc4cb780263bd465b4fe7897639f421f4fe18026005c7f04fe59cfa360a113c591074e089a7bbc05d1eed3f867f088809fc714bc58d48c9885223227f0caf1106d3f7e070803c9fbb2bc44db4fdb819219420afc15f03293f6677b8d829faf10ec7d48a4b1a553f560fc85bc9fa704c40404fd1891e10da328c41d0ca13f3e06486629f9b0ab44d34c3d825630f46e24fcb88160e0a273c4e70e293f2645883949c7f10740988e3e9f8f27ac23489cc9f8b172c4f74fc385362d9a7e0ca17198a270a7dfc96f15e226027dec5cb13a13eee2478da49f73080461282d902f604ac7dbcc471df13ed612182d48feb005c3fa4c9d988e19f464e4fb383f20b627d8c1170f393ebe16e82ad06613eb64db8263134538c6049808f0aa933de612841d1c6221f43178c47074e37d467b4fab98ba267271fc0c11c7d3ea620e84369f4f1dd43be4ef98b263dbc00a867d1df13e962c883a711613e8e6e2839f0c1137166e280629f4320647d04e31984a21f42c88e309f4328dc021818b0aa10e566fa83949f3f176c4c34f9d8c5a0e7c203835b09be0f327cdc08f01220cda7ccc013196d3e5616a82d302563e527cbc62505ea1c12464c59111913e560fc806288af22343bb888515c20bdc22b870694a309545284f6d883a121c7b64f938ea21c620b8c171029a06627c8cd83091e292a6cbc4d71b2d3dd63c58ae111423dd453f4b7f934e27dc1798b7e9f1f031c6c14f8d90ba22a2516c48f14593e2e23388fd145b1074516415182a21302428cae110a222d27bbc41d019a3dda7c4c2e904c60b1a7c3c18d14a93e1620e84d71e313e0e1db8a5c9f033b9c3904f7f861a28727bec12b1d4337d45a8441986460c840098321064610621d0c3a11d41106642684190baa32da7bdc12f00293de65188df28f4f1e9c3904f779bea10fa7bac4c3071a12e27b9c41d1bea10fc6948436947728ec04044dd8026106226cc4d909b93dc67408bd69edf0e9433d86029edb135c21b4f6b82620b521d0c3a101013da61d080169ecf0b5416c824304093d962148017025e13027b1c2f313593d861838f149aab1b846aa4f5f83e20b4a7aec041007a11727adca170dae27ea7acc7270d9d3d5e25882d49eab07d416d4f53892236927a8c25d044138663718e189e9f0c044dc4227885203cc1138f09002d3d3636e873a9e971b743a38c1498b331cc62c4daf8a6a04c45228dae9e9326443328992877712e425d83bb0256018a7a3c1f51cbd3d1625b82d49e870fc41fa85c8836707d40d94eeb9dd626627a0c2f318613cfe10082da9d1b163c00a81d11d193cf650785db13253cee5cc89cc9d1b3a3400a4f39800a3c5c4dc85d9130d316e0438c5a9cdb39b44ff4f2b9e56287a79bcbbb1af93cce7998a1e9e6b2eec1484f33938a3cb44d84f31883a3bdc6958c091e5f021473e4f2d8db200125f8cf09044e2fc2795c9c514162864584899a9e5327dc4c888dd134d3c9e584898e9a47348c5784f25850a3a5a60bc1c9182d3c8e38382e317ee2672790c2e305e6267278fc7070e06))) (q (q (ReplayFast.packedGroup 6 0x14cc29a8016821304245f987470dba1074807852f08f22c047128f3f20a20dc46e1836d1c7e00347ae832117c5414636e841d148a2f64761800c8e1b0bcc83e45eb85e61c3413082950bd5403e0848bf30e8e1d2420e900f091a0d7458b90e90a66427c09884c10772429a761c41d1d85403e5f987471e4d3f2605b84c308753c9e7938fc921dd3f4e17a8cc69f93172c7ea4f27940a405c4fd4ec38a661a341d28fc9098216447e94e758026005c01d4b0f8336054c0aa843a82132fcc3a387410dba403c587849115261be476d8ec31e4e2c04084881306ba39d2793cb0f17e61d1c3a08a931db63b0c86e8e74961f403c5f987470e821d2436e8f2708f22c0437c80d106e20a4c5ff8b0f1386285c4f9898104d20c04828828a97ff161458b4b0f961e2ffc877c9910bb227da793cf2721bb12348078bf30e8e1d2436e841d0fa20d748748b1709be10f40428e790b0a427c73e90150e7d40c61808dd49e4f2fcc3a387410e923c9a807cbf30e8e1d043a4852f0a6643748078a93206143ae20e90eaa01f2a4c8748e75a01e325c1808bff1ce943b6060843ca1d73bdc21d4895939226dc4f489751da60b8c36b88950fd5439636b89caa1bb14cc2978bf30e8e1d2486e90e4a1d3107424687d106ba2c5c26f834908160e02873c0d721b143965f987490e821d1c2978f26a1c7270c1808b74a1c3335c76950dd808a107424687d11b46137c20550db92fa27bc4e889bf2097412c5fd4f279e4e436c5044f27961e2ffc4bc8991139a26ec825893497ff172c7934b0f92fa27bc4df9011161e2fea5bac9c313e626044d78b7513a92d6686e8d051132227c3f2877716b22ffa464c8c91f1e01fa86fc5cf12d543765c0870d1339436e50b85cb13fd43661458b0f1c5d40364f4897713722dc44e540cf883a10fc77b80cf06a24032794cf291375435e24683c0967b1b7c59e50b98e9e1bca345c68b0c1500fe020803f00fe42e42e1858b0d2d435633f8df8a1a70af403b50d18d2601fc867c36f169143361908dcca1972ee45b34be597ca1c7a1f8c3f107ea16fa864c23f047617022acc5590aba1bca122c241048a1702863c9a5218b272c5b78976a187275c4d88b6f130540fe81f89d0a1832864858899aa17f07e43178604a17b34bc500477982621de45d750bb92021c82552caa513d13f960fa82d88ef33f943bc4a7d972e254453e85c09f1b17bc7c68720a17300fc02085c4a16f0d2c02050b58b1a163c01e50b384c22692858c5d9140109262e285bf04921a5a69dcd3b13e942be1868bbc954b272c5008505154a2e1a5cbc5c5172e16fa856c429003a0c5475b50ab87de0fac2df50a98b820fcc2e250a787d60e02846d08d13fd42965048a170ba62662851c017002a004c00f8f4110f132ae1308caaa143161c2c4807ea13f161c2c480808d431c8c35087049ebf3d7c031509d8fc225527decfbd1399426e4bc897d0b9625da83ec261052a41f2834c083010a41a279fc08514ce0c8c79f86949b43269c6d089a4a133017c02e865294ab237c48f895714a9193e46b8917129e2952232c3cb0c9d00f6020803d08c9425e5dd8ac2a12b270c60b89989f6b3ed416c508f8c2626a2840cae115910dc6211845b08be42041b8908ea127090412382d287830e241c383c10815404680889bea1230af482c508f8c3e33762608cdd0975423650b908b8bb226625f4cbe921132814843c5d91321421650185cf1325420e14a829d130940f681e89aa96cf0a545b350818846116c22f834b0c3e130283fcbe515852ef65de8720a0fb17ac383507b9faa27da83cc26d0ed1340e6818a0aa0ef27dc814c9fb1fab174c4c74c3d948a00547458f3e89cb13947ea8c4500fe01f419544e589ca1c5c31b8c3c94e3194c8148a70a0eb017c02e864ea0e701745454f6780c604ac7b34dc58c663712838c2f316f941be06c809a805f098414a802f208941b629a906b86461cea534c261061a0a54534502d86463cfa7f4d02d1e7e3ff4522cfe90262291279fc12f1e7e41aa816c3211d160c8c00b902ca0d7020c29a900320d30e9c7b24fe98d1e07fc7f48591074e182a0e6c29517722afc45b8d7d0516073422650678e460bfc612504584c20c3414a90449f7b3ef44e54b7183260a7c7698b7111a941964bb9063973a20a4769402f805e35ca830cab10de533062498cc0a04b20a45b750178b9e265265cc29512aa09dc0db8cb89fc70f14205477f8cda1dfa79cc71b1e713a0e38d8e82826f006409b4ef189c23bc2766c5911d99392634e901697971b945e545c98d123f8c2c58821166e1b9439b853912c2090c3058e81077e25446e885c889df1d4472484ef0e29351e34486dd0e921cdc28f858b0a521ce40c189511a8e2584121860b1d020efc6e84a698516036c06c8a6887bb11a41ee4c3d987a018a017c037005d364e0488d929c1700ec81247bd84c61ef209bce0b026d3b5e2708ed69de33bc461d505f9d2e0012757ce971d5d3e5e2c788869a4b17ec69240d384e2034a6a6c0171a99054629981509d3f1b5c7cb4a3b9d3e28ea798c4351e613b363668ecc9273098c49c4fcf89163f3a811c4e31fb5327602e8c9ca02f16b48114eb388423aca77ec2631df9380e2108e0291871b9c4614e438886390a6f8c3cb1be12576210895c9b9b1b8c6e64c778b26) (ReplayFast.packedGroup 6 0x37cc2d340cf8212283c50a835d0a6610746c18ef7071a033c00d83ab077e063c5d98a1b1d26281c308889b10ba319a067c41d06ba28a42478533019e331c7ac8d4090f30424297883713a627c450a8c0f141e3d7c1ae841d064228ac7c58a2d10f225fc6c18ddb1fd602dc50d8a070c2215dc32b87a3163f064c14f88d48f471e8c3c58d769457042441b8c0f06423d5c88e48379ebe0d7429a8533106e169c51885870b12160c8508e5e90f312c426f828514623ed42188a32906f21e4084883709c23a5c25884c31ebe14d4299852f09f2107451588fd163e25a415090e31832221444580b715c22c7439a8ff0983331c405a4b1f8fea2e840778dd51afe064c4514a2b906e137c7af835d083a123c21e80c1145628ce29a853317c600547054a2b86ba123c21e80c112d3428458b4879906e14d4299852f1bb221e43fa84691c5121e6084883709c23a5c29a853305421bb44428ae11bb22e8485180ee906f3d7c1ae841d145228ac2478c191f1e376c4b4883690cf3b245044837962e16242c38867110220dc00f8ead10f125a620e8f5f18323fac2978a2b1bb628a4247835d1f1e360c05b85350a6613e415383211e8a25a2153c7f51c522e846bf86d1054e064c5198b1f11a925a688386d1054a438c441888b156e2c744b489ef13a23fbc4be496983f601fc4b483610ba2273464489789fd7160c4434ddb86ba404a60ccf5f06ba360c20e8a29091e042452584bf071a401c74b90ab223a3062663c41d06ba28a42478d29019e41d42d44c199fda19146638feb0c22376c2bb8c19110944767af841d06ba360c514848f149612fc88e85350a662f8c009910f075544761ae8d83083a28a42478a4b14e942ae37190aaa00f10747af835d1b0628a42478a4b097e14cc6a08727031e401a7f5c9a91fd626f2663c9ab1fd626fa322c9a71fd626ea0c7c6450e2d06260c78189198d44561dc91149ebf04247af911993fa28542ec89969ebf3d7c270852f021244325a5c6e31ee62d2a886c4c3218b39cc88690c51cad443674482a10dda221457087031b393d7e29a8533221a3d7c5189118a2373cc414251198212289c20e910aa22b4444889c34b18d90dbe508857113fd0d4e1b783529ebf3d7c29781092226380c47e9114a22f15b44438e5c9d473a2473b8e510536016c75151158a5e042475c90e31ca6220c5268f4f218b175c72c4f4f9e9e431271fc88515c238fa889c109083a444c1ab807f1f2f3e5c51351138a66443c2058f5f083a10dc6c1848f1dee0eac1a59111808a0e12887c05f06b634a27afc5350a663d7c886cbe3002600547fe8f678bae007a7afc5350a660c847af910d03f60b4c0f88f66a21b042420e835b1f1e289c885c8871ee716342c7807e8873030424784389ebf0c847b982d502563d7a694c41d086e34a46c14f7380be01841ad82d502623dca884d0bf0729441e50b90f98ba2282272fd0f9109907de0fb85931cbd4416518807ca20717344265101862a12e425d839f024a311c7794d198b0a346220cc6c908321cfa87fc5850b4d3b0e34683a5150e3b0a87ec41d0976292c6c150fb8b72207a87cc5d1003d43de52487168c73138431c87169e1f079478750f5941238dc4dd50158c0e086c35a4f7d9baa3fac07746378e5e13847ca86370e2d3ab6171861105722e4231fc63f0b552cb64d68ead165a313a2dec58706b2169a1f1c1310ef2405426083e30d6a086c2de4dfb9efa16aa699c9af13860c044f989d51bf634cc590412d802a04b2879c5cd1ff92dfe5bf8a02a1df192c2d54e8b941217344ff41fb802a07ec74582d2a1d3032470b506d8212289a63ec6e318f91d7e3af906c9b9b1a24371873702123732855c583215630242d350e3854a1bb286dc6e3010a436a762ced313a91d163a28ba29d3b2c9c5708ec71d3938fe5c08ef49bf71e744e149618dc614cc29a89609bb30c847ab4dcd89c21d7a645c081026213041f581d30b850e8637183a098fb107460043a1a156163c1d04b59941e27f43098a1a8e57286c4d690831ec63632096cba101de0bcc6454109821204b42978b18825b042420e8a5b1bb2042436e872b209a1cac084841d091a21ac36e86f30e82388c7448dd90e9230dc5ac83571e62337421d8df518fa04b40098dcd0c923b1263ec48d083a398c877472b82121074246886b0dba1bcc3a08e231d1237643a48c370a6614d43958df916b20d5c63e8e6300fd31f6246841d186e21ac7448b591e6210ec258848d0876130c1aa886b1d1230dc14986cf0ada02d40688c7121a63a9c63e8a1713860c0471f4c7d8e6a22643008bb91a0a0a2c1808f4f18fa167a5acc293091a107421b843d0986137c05b840b071601440868ea716b2438a6ecc6dd091a042437987491c46107473190e91bb2433487881d31bf543c620e877921df43bc1ab803b00820f02877c41d086e137c705840b06de0e026ecd0e9083a042473186dd091a1bcc29985350e5e1cac6fc90d102623d5c6958436985337641d58cdd00be30a2874c949021143760c88332a1b71cfc0bd8cdd09820d2c5a4504d8d224132828c6dd0e8e1bd249cc2991271403e86d8a16a00719fc53d4f3f883a006c098900301d22ebc21880b49c7f3a9c4cc89ff138626bc12c81bb05ba098c7134bf3883a10dc21e84df11c203042c88e0a97c7)) (q (ReplayFast.packedGroup 6 0xee20e8c13114e905de29a853300b604240e8835d06ae05dc6078053002a3ff402085cd0c8b1914426417783a20d5c0bb85350a6601fc0fd911a8c7f23f42d841d182ee14d4299805b1eee07445f18053002a010473a8645070a101c031863f0a6614d4426810921e6303a322c67f0b8507460bb8f7700b607448508a8a83a305dc516852f02123e2c27c805b1c2207442618dd90b6339cc2d889c11436274c4bf90e11d8d16c6871888515c23efc7638bad13e50a96739838321c60a94442888b15c22c747638ff083a305dc6c180b7145a14bc0848f8b09f2016c708841d03a20ee6739900d0706438c152888511162b8458e8ee91fe23fd47c841d1816e0c8488b910b1ce6074450789f113a62d644bf8a07163e1e843d18ab70b6232220e8d0e3054a222c58e8dff1ff105de29a853300b604240e8835d02ee303c7fe85cd21aa21320bbc1d106ae0d74084805b1c2214bc03f83b90986138c6fa84b1086a228c74b81770ebe23f474e87eb110a438c4e0864513a5228e1908f5487730744695811706ae01fc02d868706ba04247088e970a5e228c47e83b9169623b647689399382286c5ac8e3691db34cc871888511062b845268b7f0b9a21e2451c1d11a560d5c03f81090a5e0ee47988c65029a1d7e2478c550e690ee629a853303f5074629a85330a5e13e402d8109083a07446078be30fea00540778905008239d41c38385091e0fe42038d7f07561ca444581b10a9a130c25f8d29029e360a0e8c969083a016c1dc84af03a204243af888793fa281c2e789968ebf074470047459d3a221239ac2c1022507467b981d08c8b3b4c4bf41d186a6022c0e8807e8773016c299852f1c22042420e84371a52443c6c1848f016e053c25f83ab06a23ed444380cf135a270450d8b590ebd033e322843708ce1734806405b80b6147c55d8487019e02bc33140cf819e107402d851f09ae042451e874515760c5452383b91d2a391451343b987723ff426e80151ecd0ee6041868f077201fc2c9873481bf037c4ae489b933218744ca405b819e016c084894906ba289a43ccf4f134918e631c806290bb14d42998593002a1a3c47046378dc6162c3448961169623b2153cec5138507de761902d0025042e24790ec80b7016c08580cf1b9a04245ff8a268217016c067841d148e0c5425c84bb073e042c7dd8f771f1e10dc1cd8d8300c6119c05b83b9054e36bc7b7807d1c8a07da153c0cf021204bc31c82a709b90ee60418a450265042e348805b819e14cc29a83b909be102c68b805b145a042c5f1801500260104888410b945a033c299852f10f1016e1dc885d0212042c29983b909be102c31b852f019e23f402d88798d1e23842c583492221219e14a8dbc80b714d42998c0f174237540778d7f1a9a0acc02d485d89be033c20e848f087a0304519868f11c2164c5f9473580be01744748653074e3c1a1dcc52f0e6a18dc20e8d831dee444c1dc841d086e123c888475f927225fa0c4cd05054206247c88b771fe11cd64a480ce8c6f14d429980cf0212291461e8c0f17c6014c0098041003e2b042e8884c821714bc067841d09c230ec6c2848f02163bdc52d9114870727c44e089d316e225fa0c4c9a312da2c7c4cf410b8c6e139a067c41d019e135c28f8487157612e40c48c09010a10041f58563071205340cc810b0cc506267b680cf87060424067873506ba4462067c73506ba042451380cf163204243af87350312130c1ae90c483131cd41ae8109144e107406784b90e6a30246e181090ebe0d740c483a11c0623f4751475f8e6a0d740848a270e6a107406784e1097230240c486e320991cd60c480cf021210743af869109c23a5c58185a70ada1cd45038a0f142a286c74986570c22226c42e85ef071a130408b88788e6b033c3af869109be06242d3858909c610742c3902709c2042439a84c110b233741dc8381010a370c247843120391cd65818e97098602bc21e846705421bb44428ae10e6a219a3afc1090ebe446243cce3713811d7e084875f144d21661f5834b19b91d7e0678b1902121d7c270910c8ebf033c348c41d1fa243f21c1c1091c1d06260848e0f03110a6e50a8a070ba6265a0c4c0cf031231f41ae875f1bea107442c843d05361a4409880c109820ee41f5804507052166067818918fa0d743af8df5106e1a4414d483788ee123c00c8f3e8d23021c1ae909f1e8e28ea14dc0cf03120d743af810909c231f466d8c031752373a0c4c0cf02120a6c50789fd135a1b6c0c48691144d1d7e20e84bb175e04ac69446918212286c50a841d0dc6433460186550d22137409784bb0982130c1c687ed10b229fa0c4c109083a138425d81891dad0a6e08480cf106e138414d842f144e042420e86e3219a300c781869109823dec878429b82121d7c513883709c23a242618eb9019e042458c88fd10f2394414d8aff1a9e221243cc83709c236723afc837019e1d7c83644b5896a04bc7b28015120907c66fa81f106420b4a3afc48f09c2137c08486e318061a44205875f219a2a0c00a8e75070520de0678109083a2ebc25d812b1a5206267cb8eb6819f04247af835d106e033c7bc85a6819f042441b88791382303c11189f1142a249c4738f5f0a5e13e420e89ad019e130c6fa84e1040e286c51588fd12fe2f740c488a294570d74247843d0182) (q (ReplayFast.packedGroup 6 0xd74879410b8162016c08980b1019e042402d8f9d0cf210747dd810b02d203345e9410b8a6a10740678fbb033a02c402d8f9d0cf21c9c5ec810b06ae01fc063843b03a205de623806304ba0dfa085c41d17b22914297843f1f1e232477b90d12225033e058805b019e042c089cdf5095e3272067c0cf06ae0d74084805b0a6a14cc0588c0f002600542288ffc8217016c0588f9d0cf2044c0b4902300b602c433c8f9d0212044c0b48e110216033c1ab835d0a6a14bc47e819d03a218dc03f8ef90c1a3a5c31f888682d3311c031825d0d65056635782390c09044e02d810b019e0d5c1ae85350a5e02c40848113025a23f40ce815913e227044e9816903a218dc443416980b60d5c096810912fe19e420e8c4706fe10ec05b8b7082b314d402d80b1019e0d5c096819d1c22042c089835d0a5e04240b481d10c6e01fc2c9815882d3016c0588f9d02d104b670190231f6e01fa089cf9d0d5e097477c806300fe408c0ce81d08217033c1ae85350a66042402d80b10cf233dc5228fe91bf2440a067c5350a66042402d80b10cf2033c6fa885d1a2e12bc7d28c9d196e303a067c10b021214d4299841d0312044c02d810b0a5e04240588679083a04b40678247047a1ae43598629087e10dc05b837d158205da067c8fd104200ac067843e8227042c08485350a66107408981899efa303a089c05b0a6a02c47ce8113033605a6623806303e60882067c0b7019e0e0a0acc8fd1d2e05a4442888b15c22c9c58e8189016e056425b8f090c1a3e7a0e8c1291ad5066e058812d021614bc084805b0cf21074015843f016e3bdc06283a700fe2d2c0bbc0cf110d04b620e8fd082271074357825d1df2089c031807f018a10fa085c5350a6614bc27c810900b602c47088cf7148a30f40fb8be30fea2e8473a890500820a8457f8385070e222c1fc848f03622d7c6bf40eb808a0e2a058c1091c1e02c41ae817700b63844084841d01d6042c33f8f030972130c21c410b81d602c41ae81130986042c058811309c603ac798835702ee042420e812d0e7e3b0420e8e7918521a42096c0b1098603ac1ae810900b6384437184388227044c096417986e627c2096c10902ee107405884b91812370c47e84bb022e03ac1ae805b1c223a5c73c8f050dc623b2089c0b101d63cc432840eb81620d5c1ae817700b63844084841d01d63c0c3438685097213043bc842f025e0b0409640eb81620d6c1ab835d0212016c7088e9702ee044c26184e31bea10d40cd80eb0d221d1447e817905fe0c840e881f1077226b20e8c41d0dc625946fc858f191505e6084835d0e7e1b8c45140eb80b610740e88321001a370c0bc80eb174e0f8a0e8cf6b0d5a03aa089c17701620d74084805b1c223a5c20e84b909762ebc60483a1025e04ac6e18179022623f40e882ff03e227c44d68a1b13a625fc14a84b483e3438c442888315c229348638edf0b9a2dfa0e8c41d0776382475b41138d2202dc70089ad16b2098439540b180b6074427190ef016207442618113021505a63768fcd03e217344d2413393e226b44e08a1b12fe3b6405d87548217016c70881091d2e05dc24d8d050e8a23f43d182a50b620a9c050813d02d2048c493895f141e27c44d689c113fa286c4e987ad0ae2140c1898d3908922ec2058c1d109be138c089817700b61074058864b15be169c0858587204d02c60e884c30226042402d8e11016219fc21c40b183a2137c27184c3022602c40bb810900b6384420e813321b610e21d5c859098104ce247805b083a2e3c099810b18c10dce7b18b2d12fd07c62e6872912ed044e0bb81131bf6016a089c10900b605dc0f881130e8a02c4708819b06e507c602d841d106e07c21b9c8fd0756100c022838506e6228e7008886896b064c13090e68773286c4e98edd12fd044e0bb805b083a123c0f8819b022507c63bc813102661302089c17700b60424058848f03e2138c2618e11083a044c16084031b860e0407583730d2202dc1dc42c1802e137400a8cdd1eba12d20cdc12f06460b52089c48f03360eac201838106e60ee46e182c1016e03ac08943b99c020ee21d5c017025907c620e84b909762ebc0978f69026600541d580411cea101c48441338806429a058c10900b6384474b8177083a021c04181d10986138c0f88133003602c466e81171cfa1a443a288fd21de1e8e15389388e8b1b9423b83708d23066c2478734826707c40e884df0106021c0bb841d18c20eac1a885a70212016c343808703a2137c0418177083a07c463083ab09c604cc42c86910986384421c42a7a1c622144418ae1149a3efc76382a68d231b8c5a441f183e207421dcce97135a286c5ac85ea83a31a440bbc1771462074402d8e1102ee14cc29a80131bb20ee4261835d0a5e04243a2475f9cae17347e347458e8a265c4d689c113fa22f450d47459ce60a843a28c911cad1d163a286ec83a3016c299853502ee004c1dc835b1a5604a4031825d022e07440848e1106ba39cc68486870a5e380c87588fd06fe183431f89ad1382286c1808e388c7f438c71f8d9c877305dc1dc805b0c7e138c877463f80b6360c06290ee887339cc74e8e011ffd0ee602d85330a6a05dc00983b91bb2130c29784f91c22042420e810b0c7d0ee629981770a6a004c0e881090a5e10740bb843911fa016c7088d83016e) (ReplayFast.packedGroup 6 0x11ac06b8b3910061e84453833702022ee40ed828e8a77130c24685351a260af425b84c70a76160465089e7138e25cc2d8c30d0e4611ac297c8a717722afc29745818986123436f84b7083a10ec21b80c706ae336473184bc8a7f1aac1c444bd883a3aac62c807d1d6e12f228fc58d0a3d14ee261848d1a260af429945359a260af41f180110a6730440638d9481ff03fc142452f985a1cca28fc3451ac9141e3a687190a072dac32040999fba1c0c450860d13da162c33b88b30132170225bc6df096b1d4c46644af85b20b4c0bd8b0a88a70bfc1698451861a3c52224cc9f1da20a3a21ccc69143d10be4ed89e50c26277a20cc911138d0f8e2c190730c7a0ed65b58062867b25c45e089c886773d8464f41d985c61c2201ec75308fe1bca008c0110dbe433c01e40118dbe1bcc3a9801113e61be415e89751392035c5b489f5061a26344a5891311a60a4c32a86a70cee1c844f688a7114a22b45dc8ae10eee369c5318a5104da2ecc4f4803d03b222845b9833b029633d201ec6df0de61d4c00889f30df20af44ba89c901ae2da44fa830d131a252c48988d3052627a436b803d0caa19dc0ec872113da229c45286130ae22ee457087a71f1a369c5318e9f16e6052c1da833d04da293a01ec6df0de61d4c00886f916d2014415e829308321b342c7887f018e10f401e898d13e627d418689751392035c4f4835503b20f8c20cc9751392035c4fa830d0dbe17040e1828f1772229c5618d111501076636b86550cee1c844f688a70c2615c43008bb90b3e076414743e38b1e28c4020403d93d227cc3f3838913da1aac30985bf0b8600f42c7909303a50f6e122809687872b0c18690cb114d0eee4018ab3100e2ee45618ced1bcd0ee67da8e4a87433ed4195437f86fe268a1c1cded16ce26aa1bfc30d16cd0dce06b846b04650d8e65a89e6862b122485c43038fa20b7e36685a685830f0c36687d0856f0bcc60d42a78dae2e02152c331066609447c3429b8a7600c429f428184a20c0c626423187d20fd42b4422184be08e411e82d283ef150c22189e71942131c5a240ff816e07dc07f8581046507de4f3841d018e2a04731858d10f507ce5a786a70e2d073e0e787c70f921d9403a84110a060d8c22641f185e609645ae833083a30bcc36c830d17ee084c44f87e517721ddc13a88d91ae5067601889b483370aac186873303132ee410941798b062a6a0bbc65915a105b60e185c282d305a414d817902ee05e40b4816d21f105e60b48a2682ef05b450b416990d605a20b6c031083a3504270875d0ab638cc7788d2b0256385a0b4c16902da00c47788ba30ab61d720b4c16902da135c38a85210a3a135c20e80311c66156c6848d2b0cc6075c1ab835b0b8e1c5c10e82d31d1a3b820b4c16902db39dc50d416980621d745d141518c5e243435941338dc61dc2096c6190c361e02089c81f15960a22088c6e30d261cda085c12f19b904262c185be81df1e043be876901de036422940ef8f121d8c06c83da81cb396406fc9310462265a067c2e31a6d02c618089b680b7141c6bc405585be1d9a01ec89513e500c602d80310a3e1d2c6cb4031806237d402d80b10cf2138c6238d271f4a00f4882805500b602c433c8109006237d42718c470226349c7d284c30216384426e8013001a2e846ea80410da22bc41408899120a2c34044caff056e3e6202ac03d00b602c433c80311bea138c62381131a4e3e94085902d03ee0a1473a8041086a10c41c3403d806237d402d80b10cf2138c6238d271f4a130c08580cf02123e74708841d00aa00f403e8ef30112037c07786e508ee039422f40df9382037c180813281df3a5c077873f05fe05d4631811111fa2dd4871888515c23c8a088c48f01821cd2077ce970d922cec1508111110a2b847918eca8113162c0e9808a807b02c4084805b019e042c01880551c223a5c33c8df509c6311c0898d271f4a130c20e808909ba004c01e80ee8227100c1d2901481df03bc3fa8fe115c638a2044c05b0cf2384420e86c902a2181481880ef1baa2e840f287bc80ab016c33c81091d8644248168df9083100c620e80b1019e016c33c91010216291c0b48fbb1afe21cc00a8315021213740068041050224147148e1117421b44400803101121fd415c811303261bb4442888d15c21ddc0968dd51fc22e041768877099e01543b3830302d905a620e80b1148e042c067805b0cf24404077800d10e60c5400a8041050238a47088ba10fea042426e84bb022e2c8444287f7025a3754818884e825b10740588a470212042c067805b0cf244046fc84192211042e02d80b10216138c6fa8c4703e63d42088c75f0dd9042e06780b1148a020c20e84bb1cfa0a140588a450106107406784bb1cfa044408584770875044620e80cf0976045c058831500b629140418e110212270450d8301025a05e2085c10b0212016c708841d019e12ec05883150cf20444522835d1d2e020c73e81171f3a1074096843b11fa438c0bb88830252293403f88791df218342e690f48223020c04386e31c8a162c53e410b81622914041841d1fce033e29a85330a5e13e4084805b016219e4708841d019e042c6078be31bf2004c00687f51742005473a8c6d120a044c6bf80cb091e2c3c08841138da2005473a8df9109a0ae40c986ed111606c42a983f9070a)))))) (q (q (q (q (ReplayFast.packedGroup 6 0xc0e39a835d1bca2aa4028838b0abe0c0a3a2c71b0e924182377c46d15fd11fe23f90b889e31c542788cc28c8b262c46e89da8b8b2ee43c8856f1fed13964e590651371137673c873907ea1cea0ebc5ad1e4d00ee518803a811300ec00d801901121d0420e84e1175e075c7c784e51a110f162358b44876b38744bb438592f6277c235840f168901065b58ae8807700ec0208717070a0ed454983c9078a03aa216c0cd14910e1604486f104fd063e21b843b0792171a01dc0410e2e02243a6874100ba0874323827f05a60b6401d86ef025e107419586cf1ee63c9a020c0890e9a1d043a78a9309c2304c52f84f509e607d4022827f050a16cc02086f10dde10b402986cf010a0d3c7e540898e2a063c2708088831f1c4c38a80191daa330c55780af0509022638987151826087452f4053826a0ee2020c08100fe01f4006403b9c2a0b4a00fc47906ea2c6400bcc990781004e0448e2d002a004c00b80410076007a020c053011238b400a8017002601041c486448113003426e8385031e2e8404488831566004c0298015002e0e244268ad10caa37da0c7cf99001a137400b80150026176c0c78ffc8713003426e85d51f3100fe0db8cf9103d00ee00684dd002a005c009804100a6175c2e88ffd109a160c37185c4801b00ec3fa8489002e0054009883f002a004c00b800d003e00fc2e9884c807f003401f403b8a86003400a80170026010401d90d6801b005c00a80130e8a005400b8013008200ec3af87f51c520a6c2468e23070e38b4195835b071220cc20e8b0f001a1e8c75a400d802e0054009803b001a10d464285b11afd1e8e20e8b5108763e5473e4389802e0054009803b008212343af87f51c4638b41c483f91c520e1439888ab0362250451a888109861d3438a47798e9a2d3a3a2c6e10e89066e130819a8b6314142d8477189f62d123a2c4790e891d7e2498cee8eab1b64186829504c20ada3a2c41b18e51cd66f288b88a7f13ac21d4385802a005c009853f070a213442485cf107d14fe2338015002e004c020803b0e690e162338015002e004c020803b00a6170c1c2887d0dbe1bcc29f803f8dbe005c009801500821bcc01d803f0e920f021c2c01300a6005400680170082119c3a2803b070a0e1c00f85d706ba3ff23a2cb410dce171239ac35d070d0e1600a80170026010401d8cef1209063e1ae80410076063c2438386831f0d740c7863b0b55063e040835d008200ec0c784f30709063e1ae8041010200ec0c7838588160e12393c48715691c6602e81f91bb91ab64f9852f08361c9c3958d130e321ab421d472b8eb62b4a394c45b08c214c4296861f1f6a0032393c9f30a5e11e43708bc713e614bc737847908362c5c2c3858906ba28bc440471993e614bc4c084c3143e011458c8bc309f20fe43d28c6e8d5b1ab406382be8d5b388c25b89f31b2a14be2a189d5130211ac297447d88fa0dd422e46ab8c82033433846a7900e200c5868ab321c61c8c78046878dce16fc3668e4121691166373845903022e5a2e4cddf192916065918b3301c638aa224c9b308922ee44538b3882ab368c0428c990ac215a40aa81988a0f383421d437d872e199c2f7433d928e00c44b340ff8836304421e835f09ed02662448662802309fc15e81db096e0f8c36f801101fe27a44fa897501321d1c5b490031126227423384f90362141c19e40ff802209fc15e829306fa13e480189830b02064c23580d701fd16061be84f900222c644eb437d802209fc02881db07c60df434385811402275c20d81930b92210c57088a119b2284a2e4c55107f22f0a2c0c37d04fe0af40ed84b707c600c43a386a70b02271c4ed85c91142277a2c0c6df07c612dc0ed827f057a0df4353867f0e8e30ac30686b30b02152c2c585c910420fc486481831c51160637e8ad30b02273a353cb6908ce1d1c44e81b1067b2b4c19e4687802209fc15e898312e219463a38ad286fb004413f82bd03b619444c180310e8e2da433f897308ce103c1be8899113a2afc0d8844d0a9a0d841fc85c3043e08ec35c437d84fe0af40088983006225cc33f8b690e8e0f8c4bb81db0dbe2284615897b0c1a1f9c1be86b08ca311ac00881db07c61b7c0c9854f10862b844228abf08d61bf4644837306c21c0c3f3849d887200c4217401184fe0af425b83e300221a1c328849d139616c44bb46878e3613e4688850516322a04731858d1462222224ec71b04fe194400882bd0526076c25b86df1b5a228456188a7115612cc5dc81b10d0e162c33b85c1038612742288448893b09fc15e8293096e1b7c518849c8d0f40244e7892512f518f602e84f6893b127414280b7019a18f4343465184fe1c6c2468bc500a20af425b841b17862c641ba8aa31b2a100c35585c303023acc4a8853d1eae36b43284011891a076c25b83e30dbe27a400880990d272c6444984f917251a461b989768d0f273c4bd846b1dd119460ed83e319b23b1a31fcbb90c6d0b860f482c680ab0b8402a463d8fce19dc63b90b718e914be297898083ef103c0fb463792ea3b4c4db4581939622844ea453b9a1626e229acc83143d14ce4e489d5098e271a297ca1f1cd614bc56141db9c46076a283c03113b2103c55b8b9d09f2400a0edc4c30a0e12dc2468d1305260af429a853b130226642998a1f03260c3473589d515e6) (ReplayFast.packedGroup 6 0x296e083899501fe28140e4829d152626ac36c82f304c235f43f58b2712aa2b2c13b48f5932a03fc50281c9053a041c4ad892311c628646f68485031306246be4821853a09844104107890a098450b81070e9e27bc3a08a1901fe2b8c4f084ff132a0aa450c8a051bda2b0c387cbbb14c1041e387810713a11c3e50b848508861c3c4fd80ff14891c3e24c80ff140a379422d90b9132a37b450c8e6503923cdc391467397660d743878ae9019211020eec4470d4103fe07f88f480e301bc038867281ff03fc43589fa81ff03fc52d8d2d15ae285c3a78e6513de265415481bb0db628644e880ed1246238c1308ded03ba0bc457189e10e6236a41e188a70ae615d406c87e50ec631e413c4ae38922022427080a9019243da0eec261055206ec36d89551c4e1f8452681dd1af92b5e6968a5b143209c407f89d10dfa1d6c56b89e10a1e3af45614ad78922296c50c895b1246238c3318931816e1d52410c1bb10b51a2613081bb0f1e42720e9c6df0b161a244108d47026624c4478832103a60a6c1f68a8694b734b401887410e92124452d8a170db226ac15e8d1294b7278450b89ef098e265452d88990fca434c4d582f320fa2554565c0b70376212c4fd4a5b97ee1212518c2f304c22faa47ad0d31355121654989aa81ff28c438d848501fe1d0483040ff95a642444d58261142e106c518803113c21b6414a874913de131c1798a9b20fa02dc47a8485132a06ec4fd85a501fe296c83a48f5a12226ac1308a310062278424286df0b061be4379874513f62654149874113de1b6c0dd8a17098e23d2070cb2307ea03845984a31952628c254dcad704e928c64d582951bda098450c841b090a1b7c4ad892311c6265454d858b0b0628c44fd80e103761b6c22f846110b60de450b90b901123ce4624853c957b060c16a4a9b88362a6a42dc21305e6216a55acce901112abe5fb87550986358247ac8f517ed29f60c18a7c945f28642a18a2e8b8f10746fa8437087634ac1ad85c6953f3a9436b8e70951f43944ea4a8394021b5c50f4a51811229444ff4a81861a0bcc3504a518112294450b4a7593fe29462e58a088a5f14bc4f94a4f861a26c2523c9b1087229da1fac3f5166528ee53b82f320a62a7a519c2eb1dd928c62c6858f00f912f61bb8b48811302242468c3a81130224798848d0151022604484bd091a28ca25ec4bd0ef228c44fd8031143202244d584e1083a124421b80a9018228ec3708995148e01f475b834509f2118406883c2948f398c2e78a04947712f43bc8a3113f6107451d8e63148b405c5024a3b80622e8c3a784e1083a124421b8eb70e2e316c62188bc94631384518849121d202a2518c0890ef226ac5d1874f006225f45188a3389c210747eb4a31943211e4517c9d11cca035c1e144bd891a138420e8779086e34ac0958e17097a41dc2e58ebe897b138420e84371a5604bc5d1874f026200c436f8e631d6e12f42c683450d2d28b62ec899a82233d3459a811114570c8c00949e78ba6264a323c71514be191c38949698a4a2c6a4b2c26103a30aa40e849619f8228224aec5370d0a2c6a347c68d0d1e004a4a4c4ff184d25063718ae492730e5c7094931904204cc0c184dd053524964c289870db60012488c9d7081e279a486c9c520c6260a272c9cb09ca103c4ed479b91ba2cac3cd4909810a020c34d4905931a2ce44c440b5816a01f20b6c36102d923c639c81830e6d23b64f6873113bd21ce4e6850f13b9082e10589da8b8b34143f285c51e510fd62408375167a0fd443948d99326184c4c7482989d63e4a3fdc307171a33ac62646f5933e329c282803113610a8e06b82a3173a20a42a2445b8dba1d043e543c1802e0f0422d845d010a378a1f4c48117860dd467983e90781030e061807c8a5714a42954497857a125c68946958e823d3439c86950cfb0fd414d452b8a56004a33dc6c10d7e0b2425687b50ff50fae35e8f8c83ef279c23581f6877f19ec33e8012865723e438142018dbe1bd2029c20100a60a120a7c6050c160efc1d440539f6a07fc169861f0642020c37080af029e014c20d847918ae2c0428d8bd918b1080613f86e107d6080414284250d9e164403e80ad015e0b54195801303062a3a195c6e1010a0cac29b8bcb0de2117a1f5c6e105a60b6445e817b0c3e004c29b868d17961bc422f845d0d9a0fac305442799562b0a212c427084a01f2464c7370e7230540c18012917b0b64169817b0655228e6a48cac91132cdc444889586460c840094889966e3d3470c85398a72004a443c0c500f910a62148abc9103131c47c8c2a90ff15e467e487d8e961b2c6db487b86ae0e0243bc97d08da2742439ce4d08b23b9242ec0cd09da10ea42cc9830cb225ea0e9c01303a63d0a34bc3f1172d16fe2c583bf1ba216fa2faca0113d213fc4ed40818b8242a434b407f885610a403ec07d010201fc00945bf8bea16fa426c33b19ae2e02424c125097d1a0e34186810025211628789e48633162c18c483f93763b4c4bc483797ee02ec838483392ee20062ec896a8feb27a42ec898c8fcf276c2ec898a8f93422c4ff47c793c227444d5897d13de285c23584fb0326131c6b38bf68f7b1bac7074147836e1b6c00388f104ea051c65d47a381c62a8a1c4c5390a6e0e223a6cdf51fb1026e01a80370135157e38f82370e45)) (q (ReplayFast.packedGroup 6 0x2c7e48f8b52963b188c30c89f8961313e437e80130a6e1c8c21c45318abe24f2296c5310a5a004a4cec54304e2267254bcad3120d26d64fb8613140526764948779133a12445b48ea8933b267415f9050933b1de4754496f896e412c28c40778dd6236437e8b5913ee24a403b81c9057a23144b789879c4610e24b7c94f11ae245c4a2c30d0311231e2f084a480ef1bf45ac8929092201dc3a986fa80ef2a9c370890700ee1b7473886fd087214645c388a7115a2ee44298777120e1bf44fb894f11ae245c4fc88c711b2072458a830d06ce0d946b98da7051e09b43b280db0ed228dc09682510285146628c89e8927b24c44fc862514a924c630d86130c9d146630989ec82d714640b54907939e184c4e548c7918e0a744cc48c7853a2362462d08f134922464bd861312ed1cf6295873c90af1b2c80f4839930e26e40ce85db13810ece2a6854f07662512339c0a31121135628a83110e45112627c8b18833b13540ce84490b570afc61b44d5930e06744ce84d50b56270c4b0837d109626e22d5c4490b56198667184910ce516ae4c387790b55067654984490cc206723a4c9870b5716ac4df46358616061c19b419d84fe0144224819d137e1de41f189c313721b5c008419d92de26dc26a84490d3a067400f89b2833b16c40ce8547881e18d226ac4d50986231c49f89070a8e1d3c3a489c3138a114441c899d0eaa02dc04c85a3136a26cc3888901130d003e244800f078120e622484d50cc312244c3800f137e0c0c2d5c5d91371151e22488c509ab11244db84d5137e1de40ed89c3098e26d401885ab08f2151a2d5c9b709aa26fc3bc89c3098e26d401889c5083a11240ed899d0986231c49f8907126210ea2a3c9b3138a26743bc89c3118e24fc4838491033625ba26ac4490dbe26dc2a389c50b56135426789c3098a26d420e8a59011116ae261813909a213244e189b521ee02222a3c9b7098600c44da84c7127a270a26ac71b0d3a26dc22486df091a1bcc3ad84d5136e25bc34e8449008a007c2d889b289ab112461b82930e36434c4c3899d1a0a114412c85ab09aa0fec3308b3f115221c435285d90c1a2ecc4dc44d5930e096437e88c7127e241c26a83370662151c1778767146e071c5df44d5900e200c5dc8ab31ae61cc40e384d48b5711245b18807177235cc6f388b70386034454b89b288170d747f185aa85830e2c1c383e51fc6102c1608b3a8893261c4dd88571c46261c584899d163a0a743a989b708a2271464b89bb0392123439a835d00a20af40158387089226f41b0883916292c765878c9696131de44e189bb130e07245844b0f9bca2aa2584c9c5118e24fc483845103112c0e2c3807c8e8b12243a248578ba626fa41cc85710aa1fcc454828f0abb33b456144d58f1220e426a419d833a27121e0c4810dc201146988bc306ea0f042ae841b1aa92bde1888c1c95e70c3c39041618a1605842a743138b1a163c05642e184d21da43b2878d06260b82572c7411af52b5e06386ce854b0ad41524acb8db632e242dc6d910b50ade36c82b683130a540c44a3b84e228ea54dc6d920891dfe36c877e8e53108c3944a3184c243624b0c6db1461245636c8a9a8d2b1de434a470d80622fc20fbc5b103ed07c615481f08bd71b642f5451f803a147a1bec6d90e1908fe2bb837c82b308fc0ac4425884a3bea424c07f1d6d1a2620e86888843106c6e141358db23d02063c41f026901f6063807c824f049c03e40c1818201f2098c13100f904d6210807c815f02bc03e409d813a01f200dc01b0269006600c813481cf006407344ed819213b457b47c581fe1f1a0a6c14d108d1dc607f897c8eaf0c3450f43898dba0e24835800c8e9b27cc0c989808dd341544e6463588d61dc2319c3011b1117ee50b89ef137e25f41808d8913c113664ea89cd13662c244c4442b922a315c03e40c5941242545dd8960802b031400a41298dce2d5a00ac0150b0a045409440158062058c3188e970c5200547998e7f20be3c5c2ee898683fb1d6c69641298c6218a400a81630c6a348430681291bea07f421586eb00623aba215c42b0ba226ea215c42b0ba2269a215c8b511322c347ed85d113d635644bc41fd942e27bc4df89ab116a22645868d591fb625f2094c0310c6218a40b186351bea2c9474b8e7e802b10742c280150d9d03165b58d20802b03142148031002a1ba2062c4290c6a13640188d210c6218a4211851b097605343ab8dca802b031431a84d91a42161420e8f11025221240fe8014825318d426c841d1e2203142c287c50bf6343c00a40c58c6a13640b18d21083a3f3c215807d0252031455d85a3183110ae20e83a706b21d32214c41d085107f60fe868a885318d426c87d082c7348409586350c66211c2fd8163098210a4215807c82c734840958fb51892058c00946338b0a37147d141638b0a00c40b186331b823e52242c4430a8613ec2428e6494b700c450c895b1246238c33180b70eaa2e6c50b48f5898e2fda344c0c909c610ea242c03113c1041e3ee80b281ff041c37e849901fe28144ca88f500621b744f08a5b05fe2b2c4fd8f5b0ade121426389ef0e92412462089ab13a20bcc2078688890b265456589fb020e1bf47ad848514630a745184acb820e23d401889e10dba12648278745135627bc36c82f3098e41f4425c0b71095) (ReplayFast.packedGroup 6 0x172c843425d817624d212dc261061a420453b42519772298211dc6d70c3a2e02119c2e31132227c5dc877720220cc412c823312d508d62ec89d0846709a45314221898e103c44085e9199901de5158f4c80db1d4c24486fa80d71bf41108b59046610e4035806d112201dc3098957123e1b5c575830d046a231441088d8846b1bf41108b5900da2a4c44842338dfa08845ac8e23125101b649486fd04422d644c382350dfa08845ac806d12520c3414f82330ea6146423589070dc223640e4823b165e229c5dc8853051e2c540688aac847701ac84289f8846b1bf41108b591252388c21c82330ea614640768193046a08ec27f842f09f21234370837084771bf41108b59091a24a437086f90526146471184390f4a153c380830d17122b0a11ac6fd04422d6449482330ea6146471184390b62241a119c6fd04422d644948e23087203b40358ad30466241c2d8851884671024249804502a908860358e0084330db443d42019b621c1a0a1c7471e9625741c4411387f216da081c5370a7101e626682fa80db26d4035c6fd125201b433f84390caa0c34390806b118a240446c406b80da195437e89290cfe10e40358b59061a1c84456877704fe12dc0088293057a146437f8391112101b649486fd00d62d6436f806d0ea6146403c8439020622442d8890708f21be414f8193061a0afc00886c10dfe0eec1994111826202d2081c6fd00d62d64494806d0ea6146403c8439061a1b7c55388d9057a23147548901033a2b543988723120e10bc27c8d11097a38947318131075501b637e807900d62d640368d2d0dfa10e428c892900d62d644488103118a004456985b1151d040e37e806b16b209c415f820080f324a437e806b16b21b7c30687470d6201b428c80f5033a2674462810300f2224207ac7470dbe04441f388c880f324a437e806b16b225bc54b406d92521bf403584b716b101ae37e892901ea146403584390cfe1b8c03789bd060224a407a85190dfa01ac21c867f0dc601bc4de82e304d200c421782a10da201b4403880517722b843fb8ec70592127c089406d8a320a84036406f8e963054295873680db24a43a5860d0d661ac41278405192a23244de406b81ea146437e82a10da224a4306830d00d6115c54a840900da2244037890700f2195435a824f0286201c4018bb915662b0c3888447085e2d9c7c288c480f30bdc368872100f222b40a2880a80df08641ba86810a461a1a036c30d05421b44035845701ea1464494860d044101ae18680f50a320a84494860d00d6229c4568b0d0eee01b403782218dde241c10c8523163101be03780f515d60a847cd8b1d012a1d9c3dc819504a101b6494806d02b61a0c575830d054201ac45687771f362c7404a87670f72229c5dc80f50a32183420486b5049e18d419b8c9502be26f45da81c31bfa004c12e822080db2bac18686fd054201ac45687771f362c7404a87670fb61ee43be88a7161a2a544528815177203d428c89290d3a183449e83cf00da0864483846d0a2e22440ca8337066638bc12d8701118a176c6d38f8513f216e421789390949086620483751632149c34180130d6a08ec2e1406b861a2c74582806b00ca019c49e406b861a0a840358a95043222343bb809480d70c343908655158613e458280f50a322c74035893d15ee08cc483406b861a1c8432a86fd158613e407a851915d601ac11a8189118a08cc483846d0e2222447c2842e846738145994219963a03d457587670f722b0c27c830d0e4214641508a95110622345268777043201bc11a822b176a0cdc068819501ae11f448342198dfa2b0c27c830d160a03d428c8b1d127a2bdc28a8907085e108c46140f58dfa0a843688b1d063a2a544418ab3149a0bb41bb821908720c3456a80f518722b0c22b8721160a241c21784f9127a1b9c2118223046a004c5da837917bd086617682c50dfa0c7454a888b0362220c55b8885102a2b843688b1d006210bc26387071c62086417b832d120e13ec20782330a9e129c55088a2865b1b4437e8031063a2a544428ae1085e131c38382f705da1b8c49483770d0622343bb82a1163a0cb427c84fd0a021cfc49e82ff093a064c128c33704a2236224ec32d12520bb41bb86830dc613e46eb8df906f21a1c448432d85da1bf4018831d085e131c3688a95110a2b8438382f712520ddc341888b0362220c5268ab3102a0a8458e854d0a9e0fe40c5832d093a004c58483cf06f20fdc49e838d094a23643628c50893b2c741118fb5127a045c1e884a885db1bf418e8a9511062acc4428ae10a860a843688ec705da131c24e43778dfa0c7428589070f46224407186e7010a2a544418ab3125214c421c80f5158610bc27c8423158a0ddc08547a38dfa0c74285890702b62a544468777111606c44418ab305421b4458e892917f6064c4de853108720c345948457066e1c84115893c8a6319fc533450b952a220c5598885102a2b8436886fd15aa10e4018842f098e13ec2078ec7094e0c8c6c0431d925211bc234831d1122241c3d1868281eb13fc26386d11106222c5868ab30362307c07a850a863b11bc23488911b32241a176c9bd04d20c5c28c85ad15fe22144418ae1149a0c74176450b963a30e429842ed960a1c8c3688b1d12521a74285893d008e0bb45918b1e937b26f4591c6131371))) (q (q (ReplayFast.packedGroup 6 0x27244ec89e913460a644ba42838b1e163403e828283b30d8439441b583b206d404e81fb8e8a18b20ecc1d9013a195439581fb15a508ae14282fa83f72ccc5518b190626155c2d141d9836a027436f847f0c5906d604e8655093902760b680750a62027429386dd01771d04554409d813a01d432b89e6813b01d40b685310e8a29cc01884fd1406277405d8979013a151c4e640bb817601d40b685310dba413c5f740bb932201d4501865b0cba246c4a9816d0a621d14539803109fa1b7432a86d905e62fdc0f882a91132224c44f82ff0fca20343bb84db0322062c3c689911236254c46d803113ba09844aa8b6d036a1cfc49c8cf909f2129204ec09d0dc22f2204ec6cd00ea195c48d895311b605b4298803113ba184432d865d0e8a29cc27e86e11322096405d909120b22fbc14986d905e62fdc2ec81f104c21724449889f0aba0c2c48a880d0eee29b42c3878d036a06e419c809d19f2064412840bb80ea195c4c8816d0a621d14539803109fa25e461180bb106e2fba05dc0750c2205b42988745006213f40fd819d126a02ec0ec41fb82da01d429886550872299c32b8979056a096436686e10de207ec5ed845f069e039c115859483f701d40b685310e8a29cc0c986571236236c32e803109fa13e40fd889d113e06c43bb8c6f06722d8c47b8fd283f701d4308816d0a621d1401884fd03f61c2227eca7318d6131c32b89dc89572fdc09a8c6a83f7195421c872f0e82149c533803105e60b545f78d87050901d60b68a1900ea07ec36e80ff057e2b720fdc6550a9a00c43a287c480eb05b450c8655141a153450b803113c21d144f784c70dba1dc432c89bf0a8e2744533807505fe1cfc27c853703f6210c57088a113f608ae0f78bce83f71dc43a289ef03261b742a78c6f08ce0fe437c821900a22f3c00f81fb03de165203ac77102da286401889e10e8a27bc32a8a0d0a9a285c263854713a2196414f819312b6238c49180750d821b14136822b0c32186c74485e104020bdc3be899502f22814333866903921e2406a8501051e12943da87f08457064c2638703113e1ddc199833705ea0bdc11584ab09fa0e5c19544ab898e1c0c44e81b111262034128850106560e4c3b38fa084a31e0c49c87b1024212aa03ac77102da286401889e10e8a27bc32a854d142e131c2a389d1053e1b7403a86bf081a1b3c56e81ef00a23a244ca8703003e22641288a0480eb05b450c87710e8a27bc0c98655141a153450b829f0d0e0cdc115833305ee0bd401889e1098e151c4e886dd12b6238c49186e509fa14043c480750efa21a430c86750aee333420d87a30d9d1b963b8816d143219542a68a170e8a27bc01889e1098e151c4e8841b02da286401889e10e8a27bc32a8a0d0a9a285c26386dd0d9e15b437287a383de3d6a372c791199a20d446346878ee228340b68a190e8a27bc32a854d142e00c44f084c7053e201c4028bb915c2298c45089d113f626545308a0502f3106c0bc465984d20c041718bfb100a2b843fb8eb10e11153636e87450e822edc478854d00761374569829a8a9b2b9417f8745006226ac5e685c282db1c6c77386df0cb21dc40b68a170d0e274418a854c8d0f19640b68a171dce1b7c23f80ff0c5b011400f416d8dfa196407f8ee70dbe1c6c37286f30eb605b400789d082db196438d86e51bda3b9c36f86f905261dc432a80d70d0e18b4207850f0e22229c5dc8abf051e05b422a46878e361bf477386df0dca1bcc3ad86871a8a0264380c6ef02291b9638d86590ee211e4244854d13a11a1e37e865901fe09c4343847909120e0c3e346878cb23b9c36f86f904e203fc15f46599dce1b7c38d86590d0e1b9424886f313261d6c2ec8d2f0dca19643438a1112ae237c48f8ee70dbe1c6c32a8583092e17046a281c312891b9632c8ee70dbe1b944f684890df20afc32c89930e361c042ec90bc8e03196437289ed0dff122418146ef8b1a163c03e46e58e3621642a186590d0e3b9c36f871b0eb61bcc2d88479139d1a1e32c8ee70dbe1c6c04483151a761a1c42c88ed061a22b43bb8e1d13251a1e044862d0e363b9c36f83151a7613fc32c8655154e0a4c15e89931a8a17641308d2f177e160c563462d93c219644ef45c38ee227844f785c313a117a63b889e113de27444d585c3a04a0dca14cc6db081e0a641308daa8abb27dc4fc865713f515362d88d3a8a732a4c4bc45319c92282a293ca09142e195c50845238dae246c4a988db061a208228cc9f51a76290a28bc5171f6a12ec25f83ed0025145e0978a648a2b19645bc42f985f22ae436142e589aa1e2423182e48a2724e425584a50242144c65243838a2e14545dc803114320bcc36c82710ee227bc1c18ded145e2a342ae45178912296a28ac03114321dc4155895b11c6248c6f6821283df11f41424007817a001c0f7440b86ba12341c5838707ca102a285c41d1f2a3ee41cf862d09be12fc1138130897b026420e84d720422aec73190ad015d127659986cd01c111f62c48b02888f0a1452f84f515d210d42d48fa9160510e63728b1b0e720c84081442f8a5641ac00943898bba334c31d89aa86db0e244d6836d13090e462c58b5687130afc61b8985134e0afc39a85cf13490dde80d873086db17544d385db10d62692196c779063b269c4c285d313550bee15f8c2285db) (ReplayFast.packedGroup 6 0x183419a87f7164e098c54482170f0214d456d881e8a031fdc68085e50a0114d624f8cf903463bf226dc03101a62c9c57084db13c622d42ce8b5a8a0332fc16644db8062034c5938ae105d21b64383827d193623944c6403f964e0ba436c8263055a2d6c6c7803e8557221c21f40d381a61d1426d82ab15c222d471185010c3a27a467289da8a63085c3e080f681a7034c03a44db81a6136a293c3f114f90aae24682aa8a0327bc67289e085572c9c57082e90db2098c15586f9052622d438382770c1a130c05b8d4a89a71e143b687d70f32001a155cab101a7098c36c8ae117ee29dc3fb830705562c9c46e884f02820edc670871b066a09c416280d3093622fc52e85431249034e5708bf714ee18343fb83071f12079406982ab0b2e01ac1f9884f0b2e2c9c36c826304e20b143228f29093e32a21f9c58b0cee1812155cae114ee034c34e86d904c61fdc1838ce117ee0edc19a884f02822c9c14a8a910f0a21843138f890bca013c41e800395c22fdc3fb8307109e050453b83b70db2098c001881f0a86127c26940d395c229dc5fb83b70fee0c1c42781410db2098c670833505d22c9c7c483f3004a1e043cb87850f861df405080b70986304405e82ab1512068c06981c101ee187449190fb13a10fce36c827704f60aa4155802703461dc43c28a4107e50cd65938ae105d21b64131808f012214044af8531060e2fdc19a84c310062acc29380b704ee0aa449b453192ce0cf43a28ce51295149e608894316721c444a58099128d1406593804b008e019c034804900ca140432788e5126d140636c8501067a000c2808a3d128d140657082e90db209f44a58501081e250c5938ae105d21b6413182ad17ee09dc2618e348a032b8445a86d904c6207c2b68aaa81ef166c07b407b86ae01ec21e44fd82620b6226dc03100e9127603a899b0562287223fc075143901fe03f88491a1212fa229c6c5094d039e58c8aa30302039a20ccfdf01690fd6079829b09710fce3e181c087df135c097852116a10e3e060843c86c715cc08f8cbf1a7e0e3c51b43398416172c43942a39f8a17d415184ff0b962772151c9e109fe27ba123c97d1da627420dac99512fa0a8c4e8407582da01d40da89b106ba2dac87741b580ea091c3bc81b5143d01d65008c9300ea26c40b68779143e266c50081bb0672291c44c87e512b10ce6123816d0ef2287c03a89b11402266c66c841d0a6a2582169c41b07e901d6733807521a60f043bc83ef143d01d673390d3048e0b4c1b1807501120ce41f7ca8300210d8e12390d305a6162c08a42d39306275c4fa8ca1122207dc23f803b143d0946060843a803305ec00c4247821e05b2119c6050c120fbc1d4423198f61a6210ec98b0ba627720aac2ed131d031616984af117a091c2e0401b8c1a19243298fbd00ba08741428453018a0b4c25788bd05b23a3c4588083015e349400d40c5833a3cac062823317020a9c83d8f5a821f055424987530df6102446686cb021e10f4086838a821f1d4c46686cb0d922b4c25b815509261bec204874506ae0d6c128875f021a043c04c88c10ad208c41a7c08701061502118c21f04620ea435d869b0d52086c304425199ce021c1f9821e82ab10243a98493008a12dc569815484431c6c4d3899f1342293c4c2870f0e2106d60da84c3164a14d20dac84b06f906be435831c82db28644cd90c10ba634f203aca19133601d485841358e9e1e4a03ac6ff00e902fe0d9807c80eb01d4860875b161d01d603a8d0281770d74611810d102501d636f808900ea02ec48840758dbe286403a80bb95ba02ec028801e8177106c04ec6df15ba038415f4075933627d44eb8ca100ea17645008c370cc20afa03ac03b152611fa010c07d0509005e0b680170e8a195403a809d036a284c32e865b017600844d88489133617641818a0080431d144eb861112ce23bc49786df0db204d41798261052a22646c68bb9016e22dc51b809906c615b42be857f0b821d940e1906e802f06d400b8075013a262443585d91395005e05d809d00ea05b400b899313362634018898b098e13ec308854712d6434c4c286d904c2088200bc075013a005c2ec886b13d1005e00b834f006202ec03a86fd036a027443590d31d12176470389db196642cc11089f8802f0d3c01880bb0dfa06d404e86df00ea05b44968045186e123415f827110d63a2405f8021002e1b5c4ed854712ed008632a8c6b098e197432d89db0dae008205fc09d10d61fd403a402184b2131c26884cf067a233c4878973083211ac05f870505ea1df43c4830b16c6008440340bf88d6226444f84b317721ddc05f82f516f9005e03a82590176027436f849d058a005c0188655035e24cc4bd88bb11f625cc32e865b0c221fb420784fb1102227c11083990eee09b41358b63147106be018846b01ae064c2a389df0fda226444e8021036206ba00bc0310caa252c469891313da27644ba865d0cb61fb420780d71132224c44f8bb9157e20343bb863511ee094417f873f09f2005c1b0845484a3103c6dd8a6304da094224ec259033a3c7c44f877719290ce60188089143d02ee04e86df067202ec1a7c34f00ea05b451690bc88ff260c235890c869f21ac04e4339813a21ac3e48074817f035c14f87810efa1e5c3c48809030e09b405f88d485f7272c36d899e8533)) (q (ReplayFast.packedGroup 6 0x24404986a50c1a183c5d9894e825b03445514123825a257c091894f0bba346c4ad4123824604b609689630282059c0f1c95b0bb205ce435894e82cf01a403380650096011c024801107c61b5c32741519296258c34e85d90eb6253c38d83e9067a250c0a4c4c70a8d0506034806700ca012c02380490282256c0a485d90c9d05260a4814112b61b7c2ee895e829305240a0895b025a258c49d858b0122024c0a885a50caa18343528a5310d905462c585a5002a16fc30541498b1609140a480970b8105262c585f70b4905060a08d1b129d05060a081490b160f6c18c41418092012c032806700d2011c0a0864f0cee24ec09689630b1605440e181670f9a205419a893f05b20ffc08b838d0c0a311c0b9812b0dc61b9c4a389671286103c28784ac82e7311c09585be82cf06ec048808d0552078a0a8c049009601940338069008e0504327831902931b7c09141418c520fca096c12d19d2253a096c12d0bb2256a096c7790247176c4af41058c0a1acc0a8823904bd03de4878d691215034e2c58d70817300547d98a708147028c26684cb0f09028e383870305ee188c3c2404f890e1b2c589403f8256145a003c4e900c60d6c42b400381a600fc0018a1d164e0ba436c8263093a09dc027899b19e223944978027000e0cd457088b50e0e0edc0a480a31b2102ae1aa844080072b8445a86d905d21c1c1db804f042e009c00383350fee0c1c7c4884f02821e143b688611076000c10b859b0bca189a051c04f004e2b8445a86d905d21c1c1db8217066a00fc06986fd04e204b40b9905e809f2c9c13182e90db209ec0128be7000e0cd43fb8ae1116a1c1c1db8149009e165c05180ab0eda36443cc80b90566207c2f287d5059902e619a800715c21b641748707116a0edc593826304f600940278597029202ac6c880a3007e034c3fb8a1d103e0c5c2f28f8881572c9c17486d917ce0a8413186d90fee2b84670803f01a60c5c50e40a3964e098c17486d904f62b843838149116a2f9c06983350fee028c055820d19c20b340b3849f02461ebc3cb80b88157028c0a483b7004a1db43cc80b8809f2c9c13182e90db209ec5708707029200945f380d3009e028c05580b981ee02f2055cae10db20ba438388b5076e00fc19a87f704c61e543cc87ab0eda1dd41068ce114020b3418d849f0245013e593826305d21b6413d8ae10e0e052445a83b7004a2f9c0698335103e013c15980b9124e27f46ab8fa6809f1b641318ae1116a01ac2ef8b2705d209ec5f380d304e2013c77189fc809f2b8436c82e90e0e052445a83b7004a0cd43fb82630eea134a003c0d3066a1fdc5938ae105d21b6413188b50e0e30c431083b7009e13340558be704f600943b687850f321f5c00380f785660abc4cb40ab809e1fdc57086d905d2034c01f869d1862188438388b5076e0cd426680270f0a1f5c117849f0f86098c13882c5103e03dc2ee8e7e809f2b8436c82e901a600fc37e8707116a0edc3108335164e09c4082804f004e02ac158905f05ce05ce2a18a5c815704140278ae1116a187436c82e90e0e188461887f701550416162827101a600fc34e86d91cfd02ae05581411dfa08bc0d18c050fa502ae0138ae1116a187436c82e90e0e0edc3108c31066a1fdc131876d0f0a14c43d887c30fae207c0e0822f0156068c786404f8db20ba459382a117cd00fe59386d904c62b841af810502e60a8454882e90e0e0b9c19a88b5076e2a2410b804f10c61e042a18a5d047e248c096803f0c4d08fe36c8ae105d21c1c593817305420b9c19a8263152222d41db8a89042e1e143eb87f7186208fc117c2e904c60b2477e822f035908fe57088b5164e0d7c0b982a11512085c36c82e90e0e0b9c1318a91076e0cd42a18a5d093e207c1748b2715c205cc15088b51512085c36c870705ce098c54883b7066a1e143e185dd01ed05ce1808ae1020a1bf40698031116a285430e89fd04e20b1474985850c1a1fdc7c481e50c0a1824346834710a104b619a8ae105d21b6445a8707099a04b41db83350fee0ba436c826302e614d440f410595c222d4306803101a60be4082806b141e186c06983350fee0ba436c826306023e244278bb303d608fa082c10515c222d4306867909b50be60828ae10db20ba438388b5076e1a7419a87f7164e098c156881f15220b9c17c8d8f1b22179418082c682e715fc30d8500820b2b8436c82e90e0e130c1af874b0a82149423a8ae70aca05cc08285a28a830d7c2a1803101a6150457086d905d21c1c45a83b7066a1fdc5938263055a2d6c54882e7042e29743c0840f121614d22a0c9e3081e274a170c56d103d08fe3c587f7124e239c4f18a071a02047408f8cbf05c2186411f44db8fee1b64131881f060215b47108f8886bf136c01880d315c20ba436c8263116a1c1c30684c3123a326c2a0835f05422ecc4ee8d15081a0d74535435f95c200c42a089d9187e034c36c82e90e0e326c26d891d13be15341508585119e2b8436c82e90e0e22d41db860d066a1fdc5938263151209dc428821701460d7c1ac877d04661eac787454d89b600c457086d905d21c1c2a089d9187e233c0698c9b116a0edc19a8b2704c6207c1508a8905f214c42ee8d908a8300c40698ae10db20ba43838c9b09b6247415082e90db22b8413e88d312261c1c26688b5076e) (q (ReplayFast.packedGroup 6 0x54401f810f0dbe135c3658f110912408404c8b9b0dba1b2405c885d1f0a006c113870d00fa0e7c03182311a4d006e36e86e10dbe1b241e4827f0526006a05cc151007e043c36f84d70d963c448108b9b0dba01d43648ea71b4203c40ce83ef002605e41e480b91f2a349412588e882f3135c3658f1107de004c3648f7082a3054401fc6df0dc2379401f8b9f139900fe36f803f1bca2a4c0bc897721be25e20bcc6df0dba01d46f285b102e741044f540a989c21c5c21680a882cf16c44b6403f8dbe379436e8075007e130c27080f702ce39bc6d082ed0705059e01f8df502e6379436e84e11d5206740fc86c9095e42fa01fc6e10dbe12340bc81731bca1b7403a86eb0d9610ec05b803f03aa059c2288e83033a1b7436f88a70fca2ee47948ff30b9e24920b3c1670c71075602380331f7a3f146d08e6f0a0a0f0c0148754807f05cc6f286dd0ef23aa40ce803f077e04bc74a82d483a3195439241798d96137c58841738dbe05cc54986e11bca074404486dd00ea054c261806b125a05e445388a517722b8438186d7151e25dc06b8de882f32b0c7348e5520822b5479d4153891a171c3658437087634ac1ab8f31015e07d40a941738dc21b7c6f281d102e612342e380890dba01d43658ea7000a20e40ea81e3098605e421b41e39d4e01ac381814311262acc5618e690a0a41020eac6df091a1b743648087080637040ea82d5041a0e041ab81e2841b0dac0f1c1b30261074604481a18dbe379473741738dbe379452886dd00ea1b7c37080891bca3f147de85051d1205cc7538a811b4105ce36e80750dbe1b846f28fbd152605ca0bccc0907e900fe36586c9221242fc470803f0e5905ce2d8909a82cf1b2c270803e82a71b743648a57117905462148bf48287011c01988cb133e26244b289d481ef011c01989a52166235c4c781d113fd026e4d389910a46282204aca071382411c4cb406d84d22702025c60b07da053a01cc4830b020dd44478e4d0b1e3f7a01bc6eb0dda176c72b40358c1a0e34303403391fe00cc493806d1236176c4358916806700cc55b809b121600d401c8037125e00c4487840f0286115201bc06d123630dc149804b122600cc55b8a4d0136242c01b80350072141422a86c50519012e0198a4d00da246c01b80350e8a24bc61b8293175500ce3d088930136242c036891b006e00d40258913006623ec869890304c20a541468bb9114e338c04a8ad5125d02560188741121e23d44954033806600d40c9829f08d60402025c06d1236026c36f85430e8a124c85c892f1256012c48184b7124623fc18181528097011c186890b1006224c01a88af07862fdc53b82950096143c0a280951f05026e04d806d1a62246a04dc06d12361b7c04d80f7121e0e4404440f781361de4036891b0782026c3a0892f02a2244c27f806d123600d486980f6813724ac0b389230e8e24bc04d89170dae01b448d8011120605cc4878423013905ce0a88913006a13fc1e1416791fe026c0a9c5d9122d054604d89170ea6248c2ec88fe81ef0f0c481409b80da05e448d406d813603dc0368ad3121503de04d80f702a100865ec86cf0b22008207bc8ff01ee24bc3a3815281ef23fc07b89130ea6054e2e9892281ef01b448580f7121e108c036890b0dc200dc01a803918460a4c186828f0fde215458a8bf9123d03de036890b006e00d46118293061a0dda036c09b00da24bc47f85d31c46248a036c03900da243c20780350a1e115455f88a7088603dc01c803700da243c20780350a1e11544138855162a247c32f89231a32054648b85cf11fd050e28784fb00ea1d14489414181fa2c5a036c06d0137249c2ea88fe80db10740a0848909ae01b449185cb1452245a036c099016e135c20e877900da24ac14981431e32240c04d8acf089d050e3a984d7013212242048cc102a61fe20a0c031125e00dc01c89130a0a0504413882b157e21543f988a7162a247c0a1892316720bfc018892f006e00d46da850b0339050e32f871e828300c449789130a0a00d401c84550d8a24bc01b803515860c3479a41238d9a03f62c48587071d024e1359078809f1b2c24384e9009e10ec2b5806301923722048cb47047a2502046c6f5134501be52f871680d3020c45e406793c21de44f14065908a2752023c047126d012e14a8a3080931d2c0378c150d0a10ba023c06500ce01240348047009602345bd80910baa257a048c09112c602340328067009201a4023804b16f61de4049409180ca019c0248069008e012c0468b7b0122024e2e9895a81230a740328067009201a4023804b011a2dec048905d1f360b8c17f893f061a259c36e81430e8a1d1c39d8739189219f2048c06500ce01240348047009602345bd88031566173c4a7848d16d2259c0328067009201a4023804b011a2dec68c8b6514a9023e1ab8436811b02344af85db02e5023604689630ef2078a046c123011a24ec02480690096019c023806514aa023c36c82f30552068482e408f80d2019c032804b008e18345d98930811b0a143de895f016e032c49980450126048c4b1816712b6024443a877710de12cc046808f056a03f482e8f9b05c624fc18680d712ce250c3a281511111024e3de895f02461de401d895b127e024415a88750eee0c047cd4091809201a40258067008e019452a869d002e) (ReplayFast.packedGroup 6 0x2bfc01b890511e508164d7875713aa287c4f98ccb0e4507de45388a5161a2b8457f810b08ce130c04741b39d4e28740168a1b16b23dfc7b186a0821701ac3814069825e00c408581b31d4207e403441b3830606ca085c41d010a312408540dd81ba06ce09782d48343007404182051add058e20e8bf91a5503760c1841d03420374097817f083a3b041ac816315be02d20d0c12f03062d4420e843501bb02142d390ff0b0e042a066cfb903f213f205cc06d0f1d00b64f889d31cb613ec01889e2801712b425482a9099205e2003c0b903420374003803f0dba01d436f800b11a627644f5840f061a00b44d186d90671002e06e86dd00ea1b7c56a88a515c200b400584c717ee269c6f289a50b9e2612005c02d0016124436e803f00ea1b2c46789a117ee3f2418d402d9526002e00386dd0dc202e429780dd007e01d4016800b03ee234c0cd89a2805b001c36e86e1017214bc06e803f194201d436f86c912e625e44ba88bb081e0c3456a84c7114a2b8440a8de5094e129484d8977071a1b5c2b78e9f114220946d48d230e0e0e14306862304da0bdc3018151077e1eac0ad81208017037436e803f000e09ac20780d70dc2328403a86df0d961b246f2848d05221b5c00584c3098e10ec21b89eb019a0d5c1ad856f061a2b0c14f807d00c632f4453819d177200b40d942918b6227a2135c1f713b1002e06b840f03ee234c4f589e9061a2b0c6d9856f0c26188c31288a7114a36a455f8ae1102a09ac13684550e0e12941b3836505ee002a06ec0070dba02e401f86e1194201d436f88cb1392271c4e6853313aa0c3456188a5115622b457081b10eee0a444b880dd053e064c637869d066e0ccc10882f71bca2a3c4e58703008e188c3ef81531032010c2e7904285231b8405c89d50dba00fc0038533194201d456188a515c22fdc549899e83af08bc10640b9817209a40ce803b04c21b7c19640b98dba1b8401f8007194201d436f8ac3114e2ee405c803b1526075c145c83f1399075e3bc8de503ad02e636e8075061a02e43bc86df1bca0c74370803f000e17a436f82398db641ea06ec6e10dbe415a05cc7790dba1b8401f8007194201d436f8ac3114e2ee406e8791017227344cf85af106102e636e8075061a1b74370803f000e328403a86df1586229c06e8791115a1ddc5dc87e5114a17a411c88d313d6268c1bf829116de0a542e980d90f2a083c05c895504f20bc405e42398f221b7400386e1007e328403a86eb051608e401483c284731e445dc87e50dba001c370803f19421b7c11c829116ce03641668de513ed0a4655f8bb90af615e411380d905221152145c6df1bca2e9211cc29516de2054144828b0356036c06c8795041e0e7c0a880bd04ee09e416e83b313ba131466a84a502420d0c11c87b08767298405c40dd958622b43bb88ab0362229c5dc87e5114a0e4406e840f082610444ec88cf13ba0c344f0883116ce0a5417c865f0396112c222820f073e0fec1138151146a0ebc1f040dd919627244e389cd13a221fc20b830d10622d9c14a865f0396083c11382390f3e0e7c0a883fd098a16dc637818b01b90e7e17890dc8723267c20789a086730a541098bb9005d0ade1138150817f27ec3bc89fe813707d40a8401b813627da003c10f091200fc36e80750dc21b7c37586cb1bca04d47de809315860c344528ae1000e3684753839104c20f0c14a84c3005210ec05b82b70671001e00d86dd0dbe01d4370803f1bca024c56188a717720c347de84890d961b2442e839f08763d4c84d80d71da60a7c147819d0386001c1ab80be873f16cc00dc01b0dba04d436f80750dc200fc6f280931586229457088a717723ef424486cb0d92215c21e84c309d20e44065909b01ae3b4c14f8de9033a39bc6d9806b03f23dc445e4391861a3684753826117ee0ce650489ff13ca15bc6d4401b8dba04d436f80750dc200fc6f280931586229c5dc8fbd09121b2c306801b09860e4421e833900ea032c496909b1cde035c6f48db28723183436f86e10dba01d401f80931f7a10d41428338803712246f281350c1a1b7c37086dd00ea00fc0498fbd0d9610dc19c8f5300350ce603a8ac3114e2ee41868da11d4e2dbc5408a750ee1028e186899113ba240438840939f7a143c19c89e0806700cc0494047808e028a1c7c0471b210d8e019804706c50e0e02380330a250e06019804707650b96019804705c90dde023803312710d7e023803310410626019804703110cf6023803310b50cd60198047155d01560238054828f011c0a341cf8066011c0e7431b8066011c3aa42b78066011c15b42a58066011c152419b808e00cc0cd41bf808e06fa077c033008e03ba18bc0330b71073602381cc85fb00cc56542f9808e29a2176c04700662a6a017c033008e00ba174c033008e3e82173c033008e32fa109c0470066084a166c0331aad0b26019804708c50ace01980471a390ac602382fc855f00cc0238cae855300cc67c427b8066364a125c0470066202211fc047170508f60198d3e847300cc3b5423180661d920f3c0470066079a117c0330ed1089e0198762842f00cc0238a36841b00cc023878c83eb011c019878883c700cc023876e83ab011c3b64179808e1e020a9c0470ecd0546023877c817300cc3b04099808e00cc3bf403f813200fc26b81528133))))) (q (q (q (ReplayFast.packedGroup 6 0x161c2c485a10555059e6ad8014825f059c4cf40db92ea272406b837e81b3001c14d80131d9e3d3205dc9ab0602170a041c0bb0815005601586fd002a020c77f8007062a04bc05f89e9134a263c24685d317da1be44fb807505263c2c0c780d91396106c07040d9861a1bf405f88d70d821afc2828ad507862efc45388a5115a036406d81c5038e2afc40a8777102233fc1cf8337066211340ce818505de152457189db0706129c4fc81171f66297c71e90f6831f001c2468bc6825f1de436d90391355020e0158015010604bc50e8e11223104be0158083002a063c4e989fd11ce1afc4cb80df0b9e281c0d984c309c2297c27589e3040e27c401681b503ae270462e88a5115622b440a81b10eee337c0978afd12fd04be140812e83af00544f1838d0d7e075c08b84a7102a229456a41d79fca0a14063807d0b1a0d4a0dac5b3036700ac00a808301be28542818716831f00ac0418015031e28544fe89970b9e281c58c837515461b9c0c086830d2e36641618282831f037c041c6fd0d82001c3bc803b062a06740418ad315ba42443a0829300ea0f0418383bb17d202fc4f483b5131d020e24680830076067400383150ef21afc5f686f900ea0af40d0818f10661dc20d0c2351311063e0c789ef090a11ac0da418f8b621fd2041c007062a1bf405f89cb091a2fb437c8a01057a0a44419402b8056020c029416982d21d6c018891c80a71b5c73980071d4e263c13f82bd12ee014c4fd85d3091a27dc37983c1151e039c0188745123a05a2073ca8f0dae27ec73986c114021d6c3998bb9100e229c49a8ac3033a13e425e820a80a71b5c7538e7304fe0af44bb8293131e1b0401b89f70392043c71189e914020a441868d73177a272c5dc8a9f100e014c29d40378dae0af44bb8051131e001c0ed84b713d205a44e58ad308f2223c3a38a0116320dd455180e709f2060464c84251d2214f46088037033905a64f482910a8e01d401889da8107020c0158e0f1d3105262d883c51362131c01889a0825f31bc1d683d102a60ba2041c48d0105044e4be89d102922782080c97902922772079c10d0089020e041802a81bb1cc45dd8d7281071b6404180dd10d6269a06ec6d90106261400386f905261b042d685d313562da44d880dd025e106c11040dd86ba1074080402b802a0e3450d800701ba282473680f30de626642e98a1706ba388c3a9802b143e27cc7528169083a28a458b843d0986161c2c480af0982030427c80450e9a044c1c5416986ba00ac50880151436001c379875313e6388c50f8083135e282447589e507320e5c4a488a7177204bc20d82f913a904be1ae81019232192c6ad40cb800e1bcc3a980ca81e700542468a1a81bb005450d886b091a3a9c00386f90f920af47ad84b701972da43564015802a1bac74b8bd1002a1bac792408386ba0b7c21e847d162d015636685a880830d741cd4015802a015422380410e2d015600a86d507122612011cfab1361005602a86d3004613ac26180150936384450085f515861b4c4f48eb9115606c414280cb12ee24845e040238046015636989fb0bba263a011c6d301063ae40118e4312ee0ae438b88d7002a1b5436886eb0c8218ac3558e11027227e44f4892114020e4c0c98055061a0b143538333066e08441584083802a126c369871501061d0c27785f4810713e40118b191449008e00a849b0da61bac011820b19662bb478040239d721b4c4e587170c1a005437580dd13f603cc7808aed13d2288c0418afd12ee064c36082a101ae0dcc41587a90fe60404125828d0ef6077c01140f39d722bf436989cb0d821afc4bb803f15f103762818eb881071b4c35f83d907ae0f44226882710e23c2c3524055802a0e4c1cb86d31372235c77782b903262e3445588ad03621ddc2a98333066e01543518a7880b70d6c1cd4015810600541ea80830daa268400a86d313b6111c38b401581061b543698015134201044ed40158da21bac1c6841d09c212e402d80150c7605a202dc41d071a138425f8117097213e407980310da61b0435f88d714022e8c06e86430c821d4431581f30d5e063c09589e913f2119c4dc8eef18ba229c4528bb9157e1fdc16781e50bda07a40f58327054235cc6f481c3049a14b400989cb154a0f3c02d80d9067e075a06eceb9174600c41c686eb0eba2e8c20e84e109721b44375855b015205a2041c6d10da627fc3758e9703de2c5a03fc13100fd01a64bc846d139900fe4bb846d139500de6fa84b1050a3f9403e401d883a00c409783ef01ba01a40fb801d05aa0bfc0c1817f16a213041d584c309c20d4414286cf0862032c003827f08ba39cc149852f00d600dc50e802d1b6500760fb8069025e007437e84e101122d440b481a10c861c5a00ec12f157a04bc041803f00d2007420e84c106a22b5a071c0751d4e39ac4d7852f0eae27fc39182950922229c21e87e5016e3bac13c4083806207dc1f780dd00d200740978083083a1d640d9852d16a23a841d584c301c61b9c48482d91886086c3598a2681c7020c29680311d4e2b145c280d101c6119c10290e3110a220c5708a4d021626bc3ab8fc2840b286c4d68f7f176107de034841d20d20e9c0798df503f235ba0d9c03107de03747538069025e107443381b305aa0bfc0c18b51098600dc7358204806f07dc0858899161a) (ReplayFast.packedGroup 6 0x220c559816082c715ac0cb8ffa81e311dc72740a3802614f422f861f1f69024e3a2807504e21bf4051801b021e1d1403a80a3091203c414a824109ae024a078c74500ea1224003841b052a098418682411592130c5fe409380ea0c347de86d90dd6019c049840f078600a419c40a3821e1d1403a86d901e206740b1819b140a236c4c8830d063607c405180b70986168c4e641638912001c26b9021083a058c6a88a6d0261066e3a28075021e1b64179848904e2001c37e819b0536130c5fb907f15c2143c0a1841b02690a6e03a829504830bcc36c8261061a07ec01388e3206a22fa0fdc30d0db20c6c19c80b7081a10ea0f4c9cb13120b8c14e81a8828306740788074826b0984186829515910446319896a820703fc5ff826117ee22643c8857713cd01de3a38007182a25740818076805700ac4e540e3814204f409040d7802e2f840854033873200ca067c9eb13de174c4c640cb826a019603280cf091a032a00fc007003e2c642ac8bc280cb019484640cf933201944ff80cf13aa106c2e780e11411033e032899913fe033c2e78a08819f001c55382bd0922033c50f80651d4e1bcc14980d7142e1d4c00289c313321d5c4d7826113e605044f2841d088639ac73180e30786147c06880c1022105060f48da901ba28241b781c30631035e3e48065819e0194569848101ae1d6c20d835d162e10f471985870b1202b458040d780ca1204065841b028101964358a09019e287c00380650932413c5538999214a26bc14981c9021e09844f980dd13ca1a24325828c80cb27544c080d7019e287c2978493060628f44d780650785033e06782ab0e8e4292086c007154e12643a2803106ba08d40798bff021a077c21e8df11a6903ce24680f2831f0ea430340978482025a067cce30e8e21ac84640cd8e8e07ea01bc19d0e363aa2012c2ab004a32843a380cd058200dc2ec8cb2819b063c4f740378582174c43582c2804b00940ce8269006201d418382e305561bf43ad82c1053a00dc0088e691526072460b8bbd0fd62ee457087f7100e308408b80cd0cca3c6a066c41d060e13e406786d71d4239543178bf4806f3cb4046402585561bf4018875b00ea00dc20e80cd1cd200440468075000e0b04600829504c20bcc36c830d1caa01ac1af80251b190046008827e819b00c403a830d000e0aac37e875b006e0a6c20e801d09f2199459788a51eea395453680cd15261b3c074858708fa0442066c08d12020b0201bc01d09f20e541df8fa5019900461f1803700210b365c08e37113212843c842c393d60a3c4e642c1931a0a3c4c442b1802a0faa155c00715510a6e4f689cf051f141427d80750062019a141ceb91dfd0a0616e8eba807f00fc2eb8876844308842348e3b0dd6323c110846911fa119c141828d05010a0e141841f06ae119c48c8c8f044211a414d4283991e1bac110846911fa119c141828f0537192c140428f81922104140413789e6297c27081371fc90a361ae812316750a0e647822108d2119c1418d0d087a1b3459d828085071bac647822108d223f406480c10506176c54589e8850716242c78e008503176c4f442218dd623f42338e1b1c1a05061ae8140812319fc048821e843b2f5c39e406783361f9c4f08e2300cd06a636b861d04b206a2033c0750dd6087403389e5044226840cd89db0dae262c467830d06bd0886375821d00ce27940cd89db0dae278400889dd1316066c2e789da843b1f9c0cdcb0f000e1bac0cd80750e8a1d1c10e89a1209e0114603835d05810876587819b00ea1d044f2822111321f9414a821c84432c3c0cd80750e8227943a389e10e8a0882135cc25018d08862558a770b0a2aaa10ec84b089d066e00388cf044227944c5821d13c20c340cd83e3134224040c487210386195454e419b93ba066c4c5822113ca2a4c140421d843a2c3c110871b0d3a1d6c0cd89e5000e233c32a80170cbe16144ee84970b8226840e1830d0311087658782210e361a743ad821d0336262c11089e5092e268418690ba83372c3c0cd875313c208740cd84891a260c0c15f419b8442279438d8b0f0eb609ac1f1819b134109ae1358972850326844678279861a07240c4426b93ba088438d89e5061a09ac4e3841b08f2262c0e482b5000e09e45dc8853051e03445fc846113be0d8458a4279800e229c5978278833725cc14f830d000e233c130819b138e106c23c90810669088611089dd161e1d3c3bc840b0cc2011213ccbf913bd08864c586eb0ba6019a10dcb3316322a8c340845882d31b5c547821b04421b040b480e70e8a084403a902b039242ba136ca0913d625e47488990849b2ee478e424b901e083210dc21b130108e64f986d713d108d61ae838707160f941a48b168443266436b898e84371b5c4bb421193ee1b5c504420584720c720fbc307033903ce1ae87350fa20d34079844083e71de409a840b0106011206cc4dd000e1d1434a87410ef203645d488f083df14dc21041e9839203720efc0610c79076e4d486db13f101f603e843a81cf1b5c4bb8a8f01ce1d140b440e78dae25dc073898e83af27cc36c89a2838f266436c8984838b26ac36d80be836b263c36d898483670bec0b3874100ea04bc36d829112ed063e24289d082cf27a436d89a280571a444ed4015802a0d7400a802b02ce2ba427a85a70d9a)) (q (ReplayFast.packedGroup 6 0x340328ea7004a12340258031083a171c03a81fd1cc6018402e80d7008a2d8403d84c300fd012e0338c37052600cc0158065004a003c75382c50f8a0adc81f82f9098e0c5c20788991126201444087e5101a40ec253826115221e4417985eb00962562023c0e1019900ce20d800f013900ae0198583001e1b3404e802a806721ac169802b8056019c3a28075001a12dc00b80cb0912003c00386f9057e40fc17b80fe805712dc0038745001a107426b90211cc6212403f851d0b1a0d14124400f801a00ec032802b091200cc00780670e02198a019c60d176601aa007c00d0076001c01584b70e8a01d4090849b152624b424480650606003c671816901ae130c03e858f00660d3c29383f10102004c04b8d6c806700ec032802b096e1d1403a800d09120c0c0908a93125a003c671816901ae13342658ac3114a2b84382878b114e2ee400b82f5008e283447189d10ee227ec0bc8733006629fa023c03b00ca003401584b70e8a01d40908ac3114a2b84549892d001e338c244830302d21c1417a830d01ae130c03e819f115a1ddc45488710f16005c162812704b23c2c45f89931b16011c3eb81ec824f1a9419b83f9030a0cd2090c49b00561d1403a84b709122a4c2878303001e0684105411389fe0c5c668402b80760194015801101c71d6c671402b81c600ec050800d0062019c0328a9310d60f040358025062e208c01580f50bb2044a07ac96b06e62622071c0a113de21ac3fa40bd957e02f2051d0530e8201d40068779002e022456888a71772036c09782611ae622b43bb88a50f162afc3f28067036600ac05180bd881e0dcc3c8857112f5028e1308a91139e27444b88a850a2a0c34107839f063e08b41bb40a18cfe1d1c7a580f5043d018e306838d0655017e2c581ff116616fc345404b827a02840d28343045e089c3d7879501c602f41858c4e8033098414a8ac30786109c5df88a7114a00a40d587e5102a129c25280a502ca0d0c11787af01c609bc090400d801a09ac00c800d000e1dca00cc00d05aa0064003800d184a031c62b81f9024e02bc031804b078e123421e404b800e00346128ad718ae02bc0254019801a3094003801918ae02bc16d401980be00641e583bd0c0d0066006805f05ae006202fc00d184a031c6434019801a3114031400d800e028c168817b18ae006409880af15ae049c196804b001a05fc52484f31b82063a006c0a305a200640038c57015e2b5c0bd832d0096049c098800d1b821d1427b839d1bde181a025c48d0bf9003605182d1000e315c00c80c7026202bc093817b065a012c0328ad70b162fe4006807500be181c306828506923a9c6d082a31501012e62386070096017e1d48347077a10fa025cdc107da29ea00cc0a305a2001c5ec841d18ae164c00c805f046605ec196814f009637042a5817f0291028e42380a282932ffc84c40a3800e315c051400d86460c8400640a3818e001c36787e9000e031c367858b0ada2fe4197832700ce0bfc051874506460c84009817f00ca0b7c3a3872f0292130c263825103de0a620a4c0650e8a15b419480b7015a03041be8b010532267c0468391029225b2194c0650e8a031c05a80d103de1f145d889a70b96269216fc0a306460c840098339000e031c367832f08721cdc1f382d903f217e416f8329016a1f2c0744329800e030421886f685bf031c003825101d202d44438063079a10cc37b417f8e82374a051c007018e1b3c6e080a31f66297c7da801302fe3b3444390f68147370400380c70d9e162c2b68bf9065e0c9c17f806506920d3416f84790652028a16fc06700ea009414c82df098e2fdc097434d818e030405a817f07410d260328093021e368219cc007018e1b3c2ff82d8865f0cbc42380c6866b12242b1432f800e0082196c68f16150c9e00e803107410946063849104a102fe032877917d241ec05f431795c220542638c2b062b1afc00a84a485f330ac38282f313450bde6b488a515c229dc81d42f18b2217e409382d8856f1fd44f742ad833a270213dc39907260ada047ca5f011d09be17882768427054c53c409985e60ab436a83090dda2e4426884cf11062c3430d8ab30426054c61c830f0131099e2c9837a847f08fc13382f684130c1c13d832f0f5a054c104826e853711dc57d40998132142410b4099910a220c5708ab301321c7a0eac3170f7d04de27a813682bf07540af408f818e023c14d4189a17e13a2048c4090e96024203ec0c7011e01f2033c06713150166179818904c2016217bc413103d019e03382f713c507560ea87ba85ef176c2ea89db10d62772177ca0b0062277216fc89911262ee4559872321850aae33b86b48537031c21b843b06b6221c031407d818e01f2146c6e3153909c602280071172123411a82bf08361b3c23e8afa8433123c14641e78f22079a01ac6c70f661e443fe87b511320b1c252870b03ca00d20efc21912f2077c3a08b0e83bf1d144f5803113ba282426381de8433116c3a280830219077e3a289eb0062282410c846b139a106c3e88bff03be11946ad42198e8a27ac0c982710a9e155427c802507f211e420d8b0104322bec58b8589015909c6502884315c21e2c5ff8a03002e1fb430886bd002a17ba120c9f7000e1f8c15e899112c2269a0cdc5dd132103ae1ae8487081203aa0b0c88b0362) (q (ReplayFast.packedGroup 6 0x9401788a71c4600ca01dc02717aa007a019c00d033a317403a402f802e00344e4801f01da18fa013c0071171003e3a08dd3001d007e00b8975152600340ce801713460b744ba8491131a007c3bc8771000e009c0b38ce917da14646758d52804f005c00f800d033a001c5f68004803f005c4ba8065003e201454981d7131a1244006819d126a27bc5b48004803f005c4ba800d033a000c54989a2803b27a44c789770bea3a4200bc00709122a6400b401b801a06741348d750a8a347c1a040199772305a00bc01700320a4c61b801b053a055200dc771056a265200cc01904fe00340ce80cb003a0b8c00d401d8032014415e8017132a27ec00e801f14890076006819d01960b8c37e8f5b13f6238c3a2807508a2274412387eb17722b843fb8807114e0a9c62588d106662bdc38883b7028a082200dc745001a006422882bd002e06740658075003a006c0f4401d801a067400c826900a2005c065874500ea007c1dd893502a9006e00d896b131e3c7466b823a803706a449a8977049a201a00cc01701961bf43a28075001a06747538f211e2e006461b8293028226144d283070351006606580931b41005e24480cb060621ac049831c801f0034003874101b1003600b801b00322e6400d801d0ef201940178025001a005c2cb806b0dae00640078c0b1c4601d4820830d15aa36cc41286a1114e123426184cf09a2019c17982f50c02107421b835506ae01fc2cf819f004e173c0df402f821e00760078be9002d006600b800f2112001c25a800d001e280c00b877900ca184c2cb82110036273416189eb003201d418686a10b620bcc4bc8a93134d00663bc80650036003c4e680170b2e00c403387470202131c12040178036003c375801708fe00c43a2801913ee27344f581df16d21de4248810100c9006600c86eb002e388c23f40198036003c82b86eb002e11fc01880670e8a00640329029001e033c26385470ee2174c00e402b891a08d200ec01b001e04344b540198e8a00c400d800f001a001c01d86950e820bfc3238fd50bd1005e00d800f001a0074065830d00ca1de401d80890bd21ba400e8065019600bc00d800f001a0c343bc8e83114a2054044871b1942019c16286eb081e006426180170036003c07989f6802f1bac162800d003a01940448067001e006c065830d0ef23a0c45288150e363284207802f0032130c1308017005600cc07989f880670ac468a402f80761de4007831c805700ec3bc800f063a1834006808900ce103c00d800f061a1de474188a5102a1c6c65082c50dd6323400c401d861a00ac45388a5115a1f945dc8ae10eee0074019803d04c21b645fb829505e624046be8a9112b2083c02c84c3151a072c01781c103f607546af403d801a01ac306801b1b8e043c4d18219025d00ce00e800d00d6003c5498270803b0c3400e802b801e006c0068f811586043c012401d861a1c6c007801b001a229c4528bb915c229dc00e86bd0d820054019802b01da0a7c399900b139a406415840338e3636fc7c689a880570c34007800d00560ac4332853880572a4c4bd401d914a2b8438184c314ee00ac2468007003a1bca015c4c3001e006c07989a4803b006c0078a9301e6006c00789cb20ee25dc3a982908037003c0068007003a3974015877900ee019403a806b083611e400d8e71131e27dc186829d00a607243d3872104b62b7401e88a7134a0af448e885303b216ea00dc479001a0074015877900ca01ac03b8075001e001c36b80330096280c00d830d0cda19ac01e909102e625e4412819300ce171c1b8820709f214b45618db31f6a22ac26884cf022e2dec06a878680970034015807700ea003c01985cf1e9100ce019802b0ef2019436b8479001a0074035800f00ee01d472e830d0b9e42143d387211f1a22fc26188a7114a0ebc6cd81fb0c022b843c583550e0a3a7c2f8859f0296068c0df403380561de403286d708f2106c006801d00d6003c03b80751cba006c4c8830d0f4e1c8426188a7115a366c6d286010eee0d544bc859f1bc2078462681728057003c793801d8b7a106c0038a6d003a3f7c056822a803b007420d800f016a0304138401d88360074057829a803b106c0038a6c801f00743068bb3003a1834007800d058a1bac035806501961de404487170e26005c81e806709861d0415b807509fe1c7c4528815006640fc2078018803b21ac0158067009600742c68114803b007400380a1083a398c030801302623ed2030c0870d9e16340988e4a805701f4007804b0ef23a9c03280610e062264050807500562ee40078ea7001a001c15f836d01ee2b7413080db017a050a03ec00f00961de4753806500c21c0c4498ab3005612445b4807501ee0c3439888d313460d7c4c640618936012c3bc80650056003c48e84c711a6268c4c6826103760a5c030849116d201d4186833c80c3126c015804b0ef2019448e800f098e268c4c681bb04c23a9c51d404b8096018403dc74119c50186006804b0112019c01980170056003c16286eb00ea328438f88a5102a16ac07f903f2076103c186801900c20ac40ed4019894a005400c4061806600ac006804b0112328400b80750e3e229c033800f1a8640fc051840f01fe40ec13087910ada0c3403a800d002e001c61b8293177a070c04082450189012e019802b001e) (ReplayFast.packedGroup 6 0x282446d8e7305fe0b8c15080070a56004c0ad817500422a545c888851106115c3128623149a2adc40f85730aea03ba010c003140e2d0c03440078006007c33c874b1cf2009c4dd82691a3227dc4b489cd1412236c739803100ce088c00384f90a1a144439b82170d923a0430690f5059a047c11e40078006007c33c874b1cf2009c50382a113762824171803100ce25a44e6840f04d2236c68c8e7305fe150c012856d05c21b1c3c78035000e36ac40287fd112613342658020804b000c121803100ce007c33c874b12d227342078a07141234647398e810c1618341c68b91065601a42618024804f00c42c58133030614ac4a8824315821a2c1a5814e803f000c33c874b12d2346401880670b5a007c44a84f11ce6009c014c9d313fa103c2b78094804f000c33c8d190e96007c44a84f1081239cc2e686b10d7227fc4dc860d049e0a842e4402588121d2c24a856b0ac2065c2958c470d6d0086171833319c2057a00fc6790e9625a4294887d080a0c9400f85610ace021424a80e9033205c46e4814d016a0e8c1b583f6803f19e43a58529064a1cdc3648188803b01ac17c40199b3a286a00bc74b043900460018e0e801f1004027400d940231fc23f400784d2341c1144003800e00440068019003e06740018075004a003c00e82fb036a03fc147828718bd003e0088019035e000c01280070032004400b800d033a1b640328ab500ce02ec006819d05ba00448418003004a005435f8075000e1144682801f0dd613fc5c680dd07860a1c33d88a7114a22b401480a51312047455f87f7102a1ddc16384a507a6015c0d38549039a073a001c00f10d600640088007001a067400b8031017640ec00c8011000e00340ce8017006202ec00f90830602019c68282dd00060c146a9833113120b040da898f117e095c129840f0042019444d84c71a7238dc195857506c500860188067000e262420788bf131e00440da80170582003c0068d05033a1d040e987151326130c2b881e68007003c006819d100a000c03d8064801f003c00c8011000e00340ce8017006202ec4d38301132233240ef902e801f00640088007001a067400b80310176019c00f85ad001e019476d84d90db2131c207904b005e040c010400f8b5a001c00740258022005c00680050339001e0038ad28043007c0089083001a06741808d0500321bac79084c704fa2bbc5d8820119620df444c8029013e06444c787e50b8a105417e400780220084012800d033a0c04003803100ce006400f80170e8201940178edb098e03fc04181f117d2263a012c41b008e338a003c021090200640088017000e2b745f682bf01063a9a010c00d033a005c0088005083600640038ad315ba1d6c15f81f301fe0384102400b85ce002a00ec00d002e004403a80370dfa007c0ce801d133e25c44c4879b13950076006819d00ea005c00c8011003e0a3c00281b503ee071414387231cc225b200cc019003a1d1c671401d80321de4006819d0022005c4358ea88033005c71180750ef20194008801f001a06740028ea90db2071c4d3801909f213fc0128d111602019c23c87d1162e0a6c1ae84e301fa057200cc011001a06740118019114d00465498010803700c4033401180360044138401b8036004400f800d033a00744fb8979053e2644742877900ca084403582cb0c660bba00ec021003a019a010c01b0022005c006819d000e00c4044841d00ea123403288b900d60a4c228802704d20eec5648f1b15c219941588b80803b126c0088021131e00745f44021893600440158021003b1de4711801c8043004401085d31eb500ae006819d060224b4006819d04d2004400f8a610fd62b84010894d00c9008637e80be803700445498045004200ac0138a93125a00840088017001a1de46e9874100ea114400d8e82804f007c00b800d00ca0094013803100ce388c263900f09b2103c01988351132129400a8c4a8067007c006819d17722afc1458c1701e9009e00b8025004d00760068451002e01d4032819d04d224b400f8067003a13fc36b826d15861c3c0884021800e106c010402780ea0034228892d004d006e5dd801a804f425c00d400b801613142544011804e00443bc8a930781009e00886eb004e01ec23f4027804e00444c48e1f003e1de44e8800d033a0a7418382590e36001c70e87fb100e200c0338bb91566022419d8a430b161ffa017c065003e131c4968017001a06742fd811104ba2bc2008d0d3005e00441e0402fa1a60194013801f002e00340ce8971186e338c435801105261d6c07380310c66019a013c011004e10740038a59002e00c404480e2804f2a4c00f802708d625ac008886b0ee217644bb4027801a21ac00f828f08861394033819d0022009c4008770804f103c831401f802e00340ce801f01da263401789ef0066272431b8bb9100e24d403280270e82338c0074027804e00ec00b802f13de00340ce898d003e03b401989c90c6e2ee4403893500ca229c058807518ba28cc65084e70de202a2019c017131a00bc4f780330ba627aa019c02f003e03b41e0402f803e005c4c682b501da234c006819d0ef20194171802f0ca201d4183803313d609c46f58269112e0eec4f48239177a0954199884d0cde061c31182a48067009c00f80ed057e00463bc801100c900be00b877900ca)))) (q (q (ReplayFast.packedGroup 6 0x3c9a037c01100fe01a402d90831d0e012401f8d0508a21d241408067958611247c0403f80de2e9c38b40138106004c393835d0c620152009c00d002201a401f8883002629345598083090e13ac03380bf0bae21e2033c05d0876141c063850f20cd017652590f7108e01740474013949a2acc041848709d60044044853f1496019c051809309f2025c0098fb51586030a041c4870022032c05d8045010502ee034803f11062acc05d8e86807f00fc87140cb89d6022421b853f014b292c05240c593ea0c1c4db40c38186260a00ac089002a10ea061c9c51da6275a060cd690e3e13fc4e440a580ce342405140438e2a029438b40158112010c00a8436817702f405d40bf848e26fa05ec50f158502ee4e7817713a102a6566871113910296320803480df1934037409b881e11a46b4855f02d60f741ef824a80bf143c5f240018002183404d805f105202f204dc0010c1a02c405d802b1a6a1c9a039c0310ba600f2005c2dd0559000600080190c1a356a000c59700be1834000800a808702940be8066802b34246048f2f0145002e04e87168003165c02f8033017e11fc30b86150c1e00ec01b860d09fe00540058073061e1c9445388a5115622b45dc881503621ddc646804308fe13fc1878725114a20546468315115a1ddc45387e5006615c40128afd09fe00dc0139083084e00041cf82a902f1010e076819318de084c4968333066e04fc2298c2e801700542cb805f001600ec05f847f006615c43068043191a0ab4019839709fe1c7c45288150f1612a42f9811703ca0b62021c015007602fc23f84ff0b2e017c01986170c2a183c01b860d0152007c61388a5115622b440a81b1191a0e0404d85b70426010c40b881b03ea20bc08c84a7081e11cc18880d502dd026e0c8818b013502a62cb805f007602fc23f80330c2e1854307860d191a030402b803b032211fc27f80370e4a229445588ad102a06c41c0855108ce02a40f1881d008502a601d847f09fe056c08c816f094e0344206840f00521b9c22f80a908c103063068c8d09fe00dc0a9821706221c9445581b105d1005601985e1017e11fc33680030cd6165c02f80bd0c2e18543078057007611fc27f860d0e46229445588ad102a06c43bb80150e2e130c2528285081e1bbc10d8028802b13fc01b8027002a0e7c0a9871709860ba200ac295004d002e01d80bf08fe030405f847f060e00ec27f80330ae21fdc00580150189002e05f847f060e00ec27f80370066185430b80c30f1620542cb805f0ae21834646800a818720543fb84ff0cd619b42f185e1018613240a98217023a12b436282ce818b179c65e86c509460b3a005c5f3094a07ac20a800a818719ac33685e10952047408d809a81530de405440c1914a2e3205fc597017a384402f40bd806600c43078018817700cc3088030817302e44d240af815e269401380b98bb6261205ac9ab20722694057c86b015d02c6075807d0c960862057c9a71b72009a000c265000102b624d84f68153126c29e4067897e019a052c4b900cd028e25d806681430494033409f8256019a04ec4e100cd025e2908066812b146c0334093874a019a045c42300cd022620e8066810f1b641af40018002051a042c12919f5020e4358234810339ec23f407f888603c203ec48f09d901ee20d829a80ef19fc146405b89e6016a03acad9006d01b649080188007000c6b1406980060a0a032c00301c900b6001802c80c7000c66740618006037a02fc00316b1015e0018f7e80a7000c7b14051800639ca027c0031e79012e0018e968093000c729404780062d3201ec003132d00ee00189f0806f000c473403580061d72019c003141d00c60018a14805f000c3ac402b8006286a014c00313a5009e00189ac804b000c4bf401f8006281a00cc00313f9003e2e689ea800f000c0078b8b000e346401880111c02286c4fe8997135a326c4b0401780060062007c00f0cf2162c30280970b16022a007c0310c5e003c00b86e30b7e0c6410183fe802f003c3068b8b000e34640188067003e000c73980250442005c7454025800639cc50d89fd140e326c4e9806d0ade103c666401f803e2f3a00bc215002d008615c8d5c803f000c5c58ecb001e311c5c580071a321a74001803100ce39cc3068017113e1ddc44c87e5112616442c986cd0ada04e470089f113fa270405c8c9b003e38dc5fd80c3022e10644bf4017970230ac4db400f801e2f3c623859305e1003e00780070442311c3068b8b1a3200c403380171d16000c7398a95110a2b845b582f8802f19e401886e30b7e2a1c0638a58801f000c6238d1913fa008400b856d0ade281c01280030062019c33c8b8b1a3239cc50d8007193600b400786e3085500960018d1913fa19e462380310042005c2b78a070dc615b4533805f160e004a010c03100ce10342078c0d17b20bc4367401f8006105420b86c511ce3d8c4d6886712c2256417e81b7037a064c1548106802f000c5c58a1b1a3239cc30680070062326c8008ccc801f2a1c0318266800f008400186791a321d2c4b4800f000e005c4a0801f1ce600c40148066804334643a5800f000e2504700401f80063804503400f8e9613c2003c6790e96001c0248323112a1b2485f800e800f000c0188067003e19e43a589691cf2009c4e6840f137609a45038d1913ee) (ReplayFast.packedGroup 6 0x2b0a025c47f08922b0a023c8a515c201343824003800602b2021c0031cd501060018050807f000c025403980062842017c003005d00ae001802a8063000c504401d800627ca00bc00313a9002e700801700160074001800b0036005c4ff803113d2131c028810b11322c34376822100da106c01c8064803b001c03089fa802f000c00b800b015e014401880650bb619fc00e898d008e226200ec00300360144003801c8063002c0488064801b00fc442400b80c2320400180b90b5a014400588d713fe27ec0068a771132227c3f28777061a0162006c00313fe0034017804c801b000c02089fe80170194001800d01720144005802f002e0134021869300610136306806b0b1619dc082400b8016000c05c8051002e01042ed898905e62e4418681dd14410106306806b0b1619dc302840900821ad40ac8d9e8087088451f86ec8063000c221805101a6086c23b8aa302160c4c2618506801b000c05c800d13fe28040188e9b000627fc53b889315662e442338ae1017a272c70686e7026900c600189fb13fe235c2d680510c1a01ac2ef80d31396103c287804308123a6c018804d076e0ec447c8bf68063000c155898f00a2081c0dc825f006222cc4dc404d8a1e103c1c7862700f2133442f889300be219403882b28087000c4e5850f081e27fc02889e90442131c37681610566220a006c00d000602e40288043002e01942ed88bf00aa150c24382f314ee2e4444c8893113e18043f28ab3101a1ddc26a804f0f6e1f6402b80b300b601340ca80f90635015e10381bd04e613a436180b70156167a027c057009e034c05e898880b71f644168151016613340c6813b08e2103c28784a680af135417282c915e501564c68c2b0226226432a8047961a1bb46ac82211b3225aa021c0b9002e01ac03285db0b3222fc0698989081e0bb200bc003002d010620486b0806b000c23f802b006e015c043400b812a002a010c9eb1a2a27b2005c08b1185000e001802100162d544358073003d00c618382dd04c609d471387e1049e2acc0e886b48043000c0058b55004221ac012c5d103350086435801598a62812009c9eb0baa2632005c003001618ec6ad400b8016000c01a8646801f064433940098032001601885d90079000e0018e1100c9000e00180050022002c040400580060044034800b0012016c688800500a90026008800900060ab4005806900090026008800b00060024009800f004a0a8403480150082229c45288ad0fca2c343fb877700ea008477a8263060e0b745ad879d1f5e09dc16381a3023e089415d87950f9e089c68081ac8083002c0048013001e2b0a012c0692065005615080691f5a27a44db89a3018a0b7462e88a7115a1f94586877704ee1bb42eb83330b9a27bc07c89eb007225d2007c4f909fe003a009c013001211dc04e843b0092229c3f2801100d20a8405b809d000611dc00a802514de3bd2012c9a5016a173406989a68027002404e84770876000c00580a31cfa028402140098022002c150800300d20884376888511062c9c5598ab7004a004c05480c100ea3bbc06282370e3a205462e84d51366391c20783df0d3e0024037809a804b0044034800b0542088437688850006220c55987f7013a2b0c27c808d1e26028c1838fb080070044034800b0006022420d80c7026e00944d8847f02da27d44eb8b21110a011c0208a12804b000c20d800b1a221034162801100d201540138019007600a402e8dd3004a00d202ec011001601a416280031a220154013840d00c6109a02ac089018e067c20d840d0542383411086ed110a220c40a8ab3156e2bd42af87230e3e05ac61a8ca3042e08340048aa10462203c05383690b6a207a001c0030019011e2078a010ae200fe130881e8007002c01f8019008e000c6e9803501a6008e00f85cf0079000e023800b007e00ec008806900c6008c27f8ac3114e22b43f28bb90eee13fc0198001004e00dc8418057073e09841e18831084e083c06884171546007c00181cb04f63e32011c477002202740118066808f002c01f803b003200440138069005200b402e8dd300aa00d420780258c5616c421380250ada011c247871904ce023a02ec03f002201a40318011004e00a402e840f001600b4213405d801600a401d809d004616c4012403f801600fc700808515462c642c6858f03023f7c30f83b8801f2c6400789e8807f00fc02e400980120cfc157403f8016004403482a1044200fa037c56f047d01760058011013a0154011805d08ee019e1cd80a5087501760058011054201a4110805d1729008e247802280bb027427c80a3013e010a02dc0050559015604e8dd3008200d2011c0230875012627c8ac2808318ac38b403f8dda220c55980a901821c7456140238192010a009c99f0a1e008a005caed09d6002c24580130ea210240b1401380160194393835d00fa2ba402a400b89d603ec2438011210613ac009805708fe00940188027001600a43388041149601a401f805d055a0b745468ac3198a13e458c801e807f0044020806900b600fc03390370e91002e0138261004a121c27587330fd62ee459388a705d61c4401980890e4e14fc03480b700ba002c13b4013890e004427580130ce201fc05b8a4b00de01742288049114e020c006404997720124793812d1f85020e56184f91632)) (q (ReplayFast.packedGroup 4 0xfc00f8577001a00a4207878f11261c12006c013000e000c00080af04c2001401580531b1a02dc03d40038032004c057801b000a00fc006867f0dc601dc08481c306c2000c11086ed11062adc00780171c8e0072007c03f04421bb44418ab7149a006c130828905fe1cfc27c8c3300462722006c013015e001c00d803f000608843768885001a098418484c71392103c010400d8036005c01c8031081e15dc0064003801e004c00d8005008a11dc03d835d00fe055c1c584070005003e00780048047131c184400f86ba003a009c013003302c40024013800a21ac009802b006e009c23f801f04f200f2009c013141617544cd4013807e001401682210dda220c0098ab30442346400c802f0baa008a017c8db134e0264501402d802600fc002802d0dda11bc1ae800f12d617544bc402d91062acc20d835d08ee01ec0078de512320574024845e8047264c82d8988803300c40218c270071003e20d847b024624648024005800a003c048800b00460062007c00b004e006401a803c800b0194005803b0056001400d84c7004e006401b80410d3a001c000806304c2042c666889f082e10543bb80531b1a24540dd81bd036e0aa411387dd0f2a003c059400580160064002802f001600ac02980190082008c023800b003211fc011804b005a) (q (ReplayFast.packedGroup 1 0x21ac00280010011001600182a110d6002a001c003003e000403940038002009400a4001a106001443580030056014c0098007000200cc05782610036) (ReplayFast.packedGroup 0 0x110006)))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok2398605 : (runProg 6 (evenMask 217) (s2398605,get4 s2398605 0) p2398605).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit123444.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H3_R1_H3_R1_H1_R1_H2_R1_H2_R1_H2_R1_H1_R1_H1_R1_H3_R1_H3_R1.H1 := by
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
  have Z9 := (m.upC 0 0 [2, 8] (by decide))
  have Z11 := (m.upC 0 0 [2, 32] (by decide))
  have Z15 := (m.upC 0 0 [8, 16] (by decide))
  have Z16 := (m.upC 0 0 [8, 32] (by decide))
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
  have Z164 := (m.lowC 3 0 [2, 1, 7, 19, 35] (by decide))
  have Z188 := (m.lowC 3 1 [2, 1, 7, 11, 19] (by decide))
  have Z247 := (m.pinC 5 0 (by decide))
  have Z248 := (m.pinC 5 1 (by decide))
  have Z255 := (m.upC 5 0 [7, 13] (by decide))
  have Z256 := (m.upC 5 0 [7, 21] (by decide))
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
  have Z286 := (m.upC 6 0 [7, 22] (by decide))
  have Z287 := (m.upC 6 0 [7, 38] (by decide))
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
  have Z377 := (m.upC 8 0 [9, 0, 40] (by decide))
  have Z379 := (m.upC 8 0 [10, 12, 0] (by decide))
  have Z382 := (m.upC 8 0 [10, 0, 24] (by decide))
  have Z383 := (m.upC 8 0 [10, 0, 40] (by decide))
  have Z386 := (m.upC 8 0 [12, 0, 40] (by decide))
  have Z396 := (m.upC 8 1 [9, 10, 0] (by decide))
  have Z399 := (m.upC 8 1 [9, 12, 0] (by decide))
  have Z405 := (m.upC 8 1 [10, 12, 0] (by decide))
  have Z412 := (m.upC 8 1 [12, 0, 40] (by decide))
  have Z417 := (m.lowC 8 1 [9, 10, 12, 24, 40] (by decide))
  have Z421 := (m.sepC 9 (by decide))
  have Z424 := (m.upC 9 0 [8, 11, 25] (by decide))
  have Z433 := (m.upC 9 0 [11, 13, 25] (by decide))
  have Z443 := (m.lowC 9 0 [8, 11, 13, 1, 41] (by decide))
  have Z446 := (m.lowC 9 0 [8, 13, 1, 25, 41] (by decide))
  have Z451 := (m.upC 9 1 [8, 11, 41] (by decide))
  have Z453 := (m.upC 9 1 [8, 13, 25] (by decide))
  have Z454 := (m.upC 9 1 [8, 13, 41] (by decide))
  have Z457 := (m.upC 9 1 [8, 25, 41] (by decide))
  have Z460 := (m.upC 9 1 [11, 13, 41] (by decide))
  have Z463 := (m.upC 9 1 [11, 25, 41] (by decide))
  have Z466 := (m.upC 9 1 [13, 25, 41] (by decide))
  have Z468 := (m.lowC 9 1 [8, 11, 13, 1, 25] (by decide))
  have Z474 := (m.sepC 10 (by decide))
  have Z477 := (m.upC 10 0 [11, 8, 26] (by decide))
  have Z480 := (m.upC 10 0 [11, 14, 26] (by decide))
  have Z484 := (m.upC 10 0 [11, 26, 42] (by decide))
  have Z490 := (m.upC 10 0 [8, 26, 42] (by decide))
  have Z493 := (m.upC 10 0 [14, 26, 42] (by decide))
  have Z496 := (m.lowC 10 0 [11, 8, 14, 2, 42] (by decide))
  have Z501 := (m.upC 10 1 [11, 8, 14] (by decide))
  have Z504 := (m.upC 10 1 [11, 8, 42] (by decide))
  have Z507 := (m.upC 10 1 [11, 14, 42] (by decide))
  have Z513 := (m.upC 10 1 [8, 14, 42] (by decide))
  have Z521 := (m.lowC 10 1 [11, 8, 14, 2, 26] (by decide))
  have Z525 := (m.lowC 10 1 [11, 14, 2, 26, 42] (by decide))
  have Z526 := (m.lowC 10 1 [8, 14, 2, 26, 42] (by decide))
  have Z527 := (m.sepC 11 (by decide))
  have Z528 := (m.upC 11 0 [10, 9, 15] (by decide))
  have Z530 := (m.upC 11 0 [10, 9, 27] (by decide))
  have Z531 := (m.upC 11 0 [10, 9, 43] (by decide))
  have Z534 := (m.upC 11 0 [10, 15, 43] (by decide))
  have Z537 := (m.upC 11 0 [10, 27, 43] (by decide))
  have Z540 := (m.upC 11 0 [9, 15, 43] (by decide))
  have Z543 := (m.upC 11 0 [9, 27, 43] (by decide))
  have Z548 := (m.lowC 11 0 [10, 9, 15, 3, 27] (by decide))
  have Z550 := (m.lowC 11 0 [10, 9, 15, 27, 43] (by decide))
  have Z552 := (m.lowC 11 0 [10, 15, 3, 27, 43] (by decide))
  have Z553 := (m.lowC 11 0 [9, 15, 3, 27, 43] (by decide))
  have Z554 := (m.upC 11 1 [10, 9, 15] (by decide))
  have Z555 := (m.upC 11 1 [10, 9, 3] (by decide))
  have Z556 := (m.upC 11 1 [10, 9, 27] (by decide))
  have Z564 := (m.upC 11 1 [9, 15, 3] (by decide))
  have Z567 := (m.upC 11 1 [9, 3, 27] (by decide))
  have Z570 := (m.upC 11 1 [15, 3, 27] (by decide))
  have Z575 := (m.lowC 11 1 [10, 9, 15, 3, 43] (by decide))
  have Z576 := (m.lowC 11 1 [10, 9, 15, 27, 43] (by decide))
  have Z579 := (m.lowC 11 1 [9, 15, 3, 27, 43] (by decide))
  have Z580 := (m.sepC 12 (by decide))
  have Z584 := (m.upC 12 0 [13, 14, 44] (by decide))
  have Z590 := (m.upC 12 0 [13, 28, 44] (by decide))
  have Z596 := (m.upC 12 0 [14, 28, 44] (by decide))
  have Z599 := (m.upC 12 0 [8, 28, 44] (by decide))
  have Z601 := (m.lowC 12 0 [13, 14, 8, 4, 28] (by decide))
  have Z602 := (m.lowC 12 0 [13, 14, 8, 4, 44] (by decide))
  have Z610 := (m.upC 12 1 [13, 14, 44] (by decide))
  have Z612 := (m.upC 12 1 [13, 8, 28] (by decide))
  have Z613 := (m.upC 12 1 [13, 8, 44] (by decide))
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
  have Z647 := (m.upC 13 0 [15, 5, 29] (by decide))
  have Z648 := (m.upC 13 0 [15, 5, 45] (by decide))
  have Z650 := (m.upC 13 0 [9, 5, 29] (by decide))
  have Z651 := (m.upC 13 0 [9, 5, 45] (by decide))
  have Z653 := (m.upC 13 0 [5, 29, 45] (by decide))
  have Z661 := (m.upC 13 1 [12, 15, 5] (by decide))
  have Z664 := (m.upC 13 1 [12, 9, 5] (by decide))
  have Z668 := (m.upC 13 1 [12, 5, 45] (by decide))
  have Z670 := (m.upC 13 1 [15, 9, 5] (by decide))
  have Z674 := (m.upC 13 1 [15, 5, 45] (by decide))
  have Z677 := (m.upC 13 1 [9, 5, 45] (by decide))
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
  have Z739 := (m.sepC 15 (by decide))
  have Z745 := (m.upC 15 0 [14, 11, 31] (by decide))
  have Z746 := (m.upC 15 0 [14, 11, 47] (by decide))
  have Z749 := (m.upC 15 0 [14, 31, 47] (by decide))
  have Z751 := (m.upC 15 0 [13, 11, 31] (by decide))
  have Z752 := (m.upC 15 0 [13, 11, 47] (by decide))
  have Z755 := (m.upC 15 0 [13, 31, 47] (by decide))
  have Z758 := (m.upC 15 0 [11, 31, 47] (by decide))
  have Z761 := (m.lowC 15 0 [14, 13, 11, 7, 47] (by decide))
  have Z778 := (m.upC 15 1 [13, 11, 47] (by decide))
  have Z786 := (m.lowC 15 1 [14, 13, 11, 7, 31] (by decide))
  have Z789 := (m.lowC 15 1 [14, 13, 7, 31, 47] (by decide))
  have Z790 := (m.lowC 15 1 [14, 11, 7, 31, 47] (by decide))
  have Z792 := (m.sepC 16 (by decide))
  have Z795 := (m.upC 16 0 [17, 18, 0] (by decide))
  have Z798 := (m.upC 16 0 [17, 20, 0] (by decide))
  have Z802 := (m.upC 16 0 [17, 0, 48] (by decide))
  have Z804 := (m.upC 16 0 [18, 20, 0] (by decide))
  have Z806 := (m.upC 16 0 [18, 24, 0] (by decide))
  have Z808 := (m.upC 16 0 [18, 0, 48] (by decide))
  have Z811 := (m.upC 16 0 [20, 0, 48] (by decide))
  have Z830 := (m.upC 16 1 [18, 20, 0] (by decide))
  have Z837 := (m.upC 16 1 [20, 0, 48] (by decide))
  have Z840 := (m.lowC 16 1 [17, 18, 20, 24, 48] (by decide))
  have Z847 := (m.upC 17 0 [16, 19, 25] (by decide))
  have Z854 := (m.upC 17 0 [16, 25, 49] (by decide))
  have Z856 := (m.upC 17 0 [19, 21, 25] (by decide))
  have Z860 := (m.upC 17 0 [19, 25, 49] (by decide))
  have Z863 := (m.upC 17 0 [21, 25, 49] (by decide))
  have Z866 := (m.lowC 17 0 [16, 19, 21, 25, 1] (by decide))
  have Z868 := (m.lowC 17 0 [16, 19, 21, 1, 49] (by decide))
  have Z898 := (m.sepC 18 (by decide))
  have Z900 := (m.upC 18 0 [19, 16, 26] (by decide))
  have Z903 := (m.upC 18 0 [19, 22, 26] (by decide))
  have Z907 := (m.upC 18 0 [19, 26, 50] (by decide))
  have Z913 := (m.upC 18 0 [16, 26, 50] (by decide))
  have Z916 := (m.upC 18 0 [22, 26, 50] (by decide))
  have Z921 := (m.lowC 18 0 [19, 16, 22, 2, 50] (by decide))
  have Z937 := (m.upC 18 1 [16, 22, 50] (by decide))
  have Z945 := (m.lowC 18 1 [19, 16, 22, 26, 2] (by decide))
  have Z949 := (m.lowC 18 1 [19, 22, 26, 2, 50] (by decide))
  have Z952 := (m.upC 19 0 [18, 17, 23] (by decide))
  have Z955 := (m.upC 19 0 [18, 17, 51] (by decide))
  have Z957 := (m.upC 19 0 [18, 23, 3] (by decide))
  have Z958 := (m.upC 19 0 [18, 23, 51] (by decide))
  have Z961 := (m.upC 19 0 [18, 3, 51] (by decide))
  have Z964 := (m.upC 19 0 [17, 23, 51] (by decide))
  have Z972 := (m.lowC 19 0 [18, 17, 23, 27, 3] (by decide))
  have Z1004 := (m.sepC 20 (by decide))
  have Z1013 := (m.upC 20 0 [21, 28, 52] (by decide))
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
  have Z1043 := (m.upC 20 1 [22, 16, 52] (by decide))
  have Z1045 := (m.upC 20 1 [22, 28, 52] (by decide))
  have Z1048 := (m.upC 20 1 [16, 28, 52] (by decide))
  have Z1051 := (m.lowC 20 1 [21, 22, 16, 28, 4] (by decide))
  have Z1053 := (m.lowC 20 1 [21, 22, 16, 4, 52] (by decide))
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
  have Z1086 := (m.upC 21 1 [20, 23, 5] (by decide))
  have Z1093 := (m.upC 21 1 [20, 5, 53] (by decide))
  have Z1099 := (m.upC 21 1 [23, 5, 53] (by decide))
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
  have Z1172 := (m.upC 23 0 [22, 31, 55] (by decide))
  have Z1174 := (m.upC 23 0 [21, 19, 31] (by decide))
  have Z1178 := (m.upC 23 0 [21, 31, 55] (by decide))
  have Z1181 := (m.upC 23 0 [19, 31, 55] (by decide))
  have Z1186 := (m.lowC 23 0 [22, 21, 19, 7, 55] (by decide))
  have Z1193 := (m.upC 23 1 [22, 21, 55] (by decide))
  have Z1210 := (m.lowC 23 1 [22, 21, 19, 31, 7] (by decide))
  have Z1220 := (m.upC 24 0 [25, 26, 56] (by decide))
  have Z1223 := (m.upC 24 0 [25, 28, 56] (by decide))
  have Z1225 := (m.upC 24 0 [25, 16, 56] (by decide))
  have Z1226 := (m.upC 24 0 [25, 8, 56] (by decide))
  have Z1229 := (m.upC 24 0 [26, 28, 56] (by decide))
  have Z1231 := (m.upC 24 0 [26, 16, 56] (by decide))
  have Z1232 := (m.upC 24 0 [26, 8, 56] (by decide))
  have Z1235 := (m.upC 24 0 [28, 8, 56] (by decide))
  have Z1269 := (m.sepC 25 (by decide))
  have Z1290 := (m.lowC 25 0 [24, 27, 29, 17, 9] (by decide))
  have Z1291 := (m.lowC 25 0 [24, 27, 29, 17, 57] (by decide))
  have Z1292 := (m.lowC 25 0 [24, 27, 29, 9, 57] (by decide))
  have Z1293 := (m.lowC 25 0 [24, 27, 17, 9, 57] (by decide))
  have Z1294 := (m.lowC 25 0 [24, 29, 17, 9, 57] (by decide))
  have Z1295 := (m.lowC 25 0 [27, 29, 17, 9, 57] (by decide))
  have Z1317 := (m.lowC 25 1 [24, 27, 29, 17, 57] (by decide))
  have Z1318 := (m.lowC 25 1 [24, 27, 29, 9, 57] (by decide))
  have Z1319 := (m.lowC 25 1 [24, 27, 17, 9, 57] (by decide))
  have Z1320 := (m.lowC 25 1 [24, 29, 17, 9, 57] (by decide))
  have Z1339 := (m.upC 26 0 [30, 18, 10] (by decide))
  have Z1344 := (m.lowC 26 0 [27, 24, 30, 18, 58] (by decide))
  have Z1345 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1346 := (m.lowC 26 0 [27, 24, 18, 10, 58] (by decide))
  have Z1347 := (m.lowC 26 0 [27, 30, 18, 10, 58] (by decide))
  have Z1348 := (m.lowC 26 0 [24, 30, 18, 10, 58] (by decide))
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
  have Z1417 := (m.upC 27 1 [25, 11, 59] (by decide))
  have Z1422 := (m.lowC 27 1 [26, 25, 31, 19, 11] (by decide))
  have Z1423 := (m.lowC 27 1 [26, 25, 31, 19, 59] (by decide))
  have Z1426 := (m.lowC 27 1 [26, 31, 19, 11, 59] (by decide))
  have Z1428 := (m.sepC 28 (by decide))
  have Z1450 := (m.lowC 28 0 [29, 30, 24, 20, 60] (by decide))
  have Z1451 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
  have Z1452 := (m.lowC 28 0 [29, 30, 20, 12, 60] (by decide))
  have Z1453 := (m.lowC 28 0 [29, 24, 20, 12, 60] (by decide))
  have Z1454 := (m.lowC 28 0 [30, 24, 20, 12, 60] (by decide))
  have Z1468 := (m.upC 28 1 [30, 20, 12] (by decide))
  have Z1476 := (m.lowC 28 1 [29, 30, 24, 20, 60] (by decide))
  have Z1477 := (m.lowC 28 1 [29, 30, 24, 12, 60] (by decide))
  have Z1478 := (m.lowC 28 1 [29, 30, 20, 12, 60] (by decide))
  have Z1479 := (m.lowC 28 1 [29, 24, 20, 12, 60] (by decide))
  have Z1480 := (m.lowC 28 1 [30, 24, 20, 12, 60] (by decide))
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
  have Z1506 := (m.lowC 29 0 [28, 25, 21, 13, 61] (by decide))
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
  have Z1575 := (m.upC 30 1 [28, 22, 62] (by decide))
  have Z1576 := (m.upC 30 1 [28, 14, 62] (by decide))
  have Z1581 := (m.lowC 30 1 [31, 28, 26, 22, 14] (by decide))
  have Z1582 := (m.lowC 30 1 [31, 28, 26, 22, 62] (by decide))
  have Z1583 := (m.lowC 30 1 [31, 28, 26, 14, 62] (by decide))
  have Z1585 := (m.lowC 30 1 [31, 26, 22, 14, 62] (by decide))
  have Z1590 := (m.upC 31 0 [30, 29, 15] (by decide))
  have Z1601 := (m.upC 31 0 [29, 23, 15] (by decide))
  have Z1609 := (m.lowC 31 0 [30, 29, 27, 23, 63] (by decide))
  have Z1610 := (m.lowC 31 0 [30, 29, 27, 15, 63] (by decide))
  have Z1611 := (m.lowC 31 0 [30, 29, 23, 15, 63] (by decide))
  have Z1612 := (m.lowC 31 0 [30, 27, 23, 15, 63] (by decide))
  have Z1613 := (m.lowC 31 0 [29, 27, 23, 15, 63] (by decide))
  have Z1640 := (m.sepC 32 (by decide))
  have Z1647 := (m.upC 32 0 [33, 36, 0] (by decide))
  have Z1653 := (m.upC 32 0 [34, 36, 0] (by decide))
  have Z1656 := (m.upC 32 0 [34, 48, 0] (by decide))
  have Z1659 := (m.upC 32 0 [36, 48, 0] (by decide))
  have Z1670 := (m.upC 32 1 [33, 34, 0] (by decide))
  have Z1673 := (m.upC 32 1 [33, 36, 0] (by decide))
  have Z1676 := (m.upC 32 1 [33, 48, 0] (by decide))
  have Z1679 := (m.upC 32 1 [34, 36, 0] (by decide))
  have Z1681 := (m.upC 32 1 [34, 40, 0] (by decide))
  have Z1682 := (m.upC 32 1 [34, 48, 0] (by decide))
  have Z1685 := (m.upC 32 1 [36, 48, 0] (by decide))
  have Z1687 := (m.lowC 32 1 [33, 34, 36, 40, 48] (by decide))
  have Z1693 := (m.sepC 33 (by decide))
  have Z1721 := (m.upC 33 1 [32, 35, 41] (by decide))
  have Z1727 := (m.upC 33 1 [32, 41, 49] (by decide))
  have Z1730 := (m.upC 33 1 [35, 37, 41] (by decide))
  have Z1733 := (m.upC 33 1 [35, 41, 49] (by decide))
  have Z1736 := (m.upC 33 1 [37, 41, 49] (by decide))
  have Z1746 := (m.sepC 34 (by decide))
  have Z1757 := (m.upC 34 0 [32, 38, 42] (by decide))
  have Z1760 := (m.upC 34 0 [32, 42, 50] (by decide))
  have Z1763 := (m.upC 34 0 [38, 42, 50] (by decide))
  have Z1769 := (m.lowC 34 0 [35, 32, 38, 50, 2] (by decide))
  have Z1773 := (m.upC 34 1 [35, 32, 38] (by decide))
  have Z1774 := (m.upC 34 1 [35, 32, 42] (by decide))
  have Z1775 := (m.upC 34 1 [35, 32, 50] (by decide))
  have Z1777 := (m.upC 34 1 [35, 38, 42] (by decide))
  have Z1778 := (m.upC 34 1 [35, 38, 50] (by decide))
  have Z1780 := (m.upC 34 1 [35, 42, 50] (by decide))
  have Z1786 := (m.upC 34 1 [32, 42, 50] (by decide))
  have Z1789 := (m.upC 34 1 [38, 42, 50] (by decide))
  have Z1798 := (m.lowC 34 1 [32, 38, 42, 50, 2] (by decide))
  have Z1799 := (m.sepC 35 (by decide))
  have Z1830 := (m.upC 35 1 [34, 39, 43] (by decide))
  have Z1836 := (m.upC 35 1 [33, 39, 43] (by decide))
  have Z1846 := (m.lowC 35 1 [34, 33, 39, 43, 51] (by decide))
  have Z1847 := (m.lowC 35 1 [34, 33, 39, 43, 3] (by decide))
  have Z1848 := (m.lowC 35 1 [34, 33, 39, 51, 3] (by decide))
  have Z1849 := (m.lowC 35 1 [34, 33, 43, 51, 3] (by decide))
  have Z1850 := (m.lowC 35 1 [34, 39, 43, 51, 3] (by decide))
  have Z1851 := (m.lowC 35 1 [33, 39, 43, 51, 3] (by decide))
  have Z1852 := (m.sepC 36 (by decide))
  have Z1854 := (m.upC 36 0 [37, 38, 44] (by decide))
  have Z1857 := (m.upC 36 0 [37, 32, 44] (by decide))
  have Z1860 := (m.upC 36 0 [37, 44, 52] (by decide))
  have Z1864 := (m.upC 36 0 [38, 32, 52] (by decide))
  have Z1866 := (m.upC 36 0 [38, 44, 52] (by decide))
  have Z1869 := (m.upC 36 0 [32, 44, 52] (by decide))
  have Z1875 := (m.lowC 36 0 [37, 38, 32, 52, 4] (by decide))
  have Z1881 := (m.upC 36 1 [37, 38, 52] (by decide))
  have Z1886 := (m.upC 36 1 [37, 44, 52] (by decide))
  have Z1889 := (m.upC 36 1 [38, 32, 44] (by decide))
  have Z1890 := (m.upC 36 1 [38, 32, 52] (by decide))
  have Z1892 := (m.upC 36 1 [38, 44, 52] (by decide))
  have Z1895 := (m.upC 36 1 [32, 44, 52] (by decide))
  have Z1900 := (m.lowC 36 1 [37, 38, 32, 44, 4] (by decide))
  have Z1901 := (m.lowC 36 1 [37, 38, 32, 52, 4] (by decide))
  have Z1909 := (m.upC 37 0 [36, 39, 5] (by decide))
  have Z1914 := (m.upC 37 0 [36, 45, 5] (by decide))
  have Z1915 := (m.upC 37 0 [36, 53, 5] (by decide))
  have Z1921 := (m.upC 37 0 [39, 53, 5] (by decide))
  have Z1923 := (m.upC 37 0 [33, 45, 5] (by decide))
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
  have Z1962 := (m.upC 38 0 [39, 36, 6] (by decide))
  have Z1967 := (m.upC 38 0 [39, 46, 6] (by decide))
  have Z1968 := (m.upC 38 0 [39, 54, 6] (by decide))
  have Z1971 := (m.upC 38 0 [36, 34, 6] (by decide))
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
  have Z2019 := (m.upC 39 0 [38, 47, 55] (by decide))
  have Z2025 := (m.upC 39 0 [37, 47, 55] (by decide))
  have Z2034 := (m.lowC 39 0 [38, 37, 35, 55, 7] (by decide))
  have Z2042 := (m.upC 39 1 [38, 35, 47] (by decide))
  have Z2043 := (m.upC 39 1 [38, 35, 55] (by decide))
  have Z2045 := (m.upC 39 1 [38, 47, 55] (by decide))
  have Z2049 := (m.upC 39 1 [37, 35, 55] (by decide))
  have Z2054 := (m.upC 39 1 [35, 47, 55] (by decide))
  have Z2061 := (m.lowC 39 1 [38, 37, 47, 55, 7] (by decide))
  have Z2064 := (m.sepC 40 (by decide))
  have Z2076 := (m.upC 40 0 [42, 44, 56] (by decide))
  have Z2078 := (m.upC 40 0 [42, 32, 56] (by decide))
  have Z2080 := (m.upC 40 0 [42, 56, 8] (by decide))
  have Z2081 := (m.upC 40 0 [44, 32, 56] (by decide))
  have Z2083 := (m.upC 40 0 [44, 56, 8] (by decide))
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
  have Z2174 := (m.upC 42 0 [43, 40, 10] (by decide))
  have Z2177 := (m.upC 42 0 [43, 46, 10] (by decide))
  have Z2183 := (m.upC 42 0 [40, 46, 10] (by decide))
  have Z2185 := (m.upC 42 0 [40, 34, 10] (by decide))
  have Z2191 := (m.lowC 42 0 [43, 40, 46, 34, 58] (by decide))
  have Z2193 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
  have Z2194 := (m.lowC 42 0 [43, 40, 34, 58, 10] (by decide))
  have Z2195 := (m.lowC 42 0 [43, 46, 34, 58, 10] (by decide))
  have Z2196 := (m.lowC 42 0 [40, 46, 34, 58, 10] (by decide))
  have Z2201 := (m.upC 42 1 [43, 46, 34] (by decide))
  have Z2214 := (m.upC 42 1 [46, 34, 10] (by decide))
  have Z2217 := (m.lowC 42 1 [43, 40, 46, 34, 58] (by decide))
  have Z2218 := (m.lowC 42 1 [43, 40, 46, 34, 10] (by decide))
  have Z2219 := (m.lowC 42 1 [43, 40, 46, 58, 10] (by decide))
  have Z2220 := (m.lowC 42 1 [43, 40, 34, 58, 10] (by decide))
  have Z2221 := (m.lowC 42 1 [43, 46, 34, 58, 10] (by decide))
  have Z2222 := (m.lowC 42 1 [40, 46, 34, 58, 10] (by decide))
  have Z2223 := (m.sepC 43 (by decide))
  have Z2229 := (m.upC 43 0 [42, 47, 59] (by decide))
  have Z2230 := (m.upC 43 0 [42, 47, 11] (by decide))
  have Z2233 := (m.upC 43 0 [42, 59, 11] (by decide))
  have Z2242 := (m.upC 43 0 [47, 59, 11] (by decide))
  have Z2245 := (m.lowC 43 0 [42, 41, 47, 35, 11] (by decide))
  have Z2247 := (m.lowC 43 0 [42, 41, 35, 59, 11] (by decide))
  have Z2250 := (m.upC 43 1 [42, 41, 47] (by decide))
  have Z2251 := (m.upC 43 1 [42, 41, 35] (by decide))
  have Z2252 := (m.upC 43 1 [42, 41, 59] (by decide))
  have Z2253 := (m.upC 43 1 [42, 41, 11] (by decide))
  have Z2254 := (m.upC 43 1 [42, 47, 35] (by decide))
  have Z2255 := (m.upC 43 1 [42, 47, 59] (by decide))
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
  have Z2267 := (m.upC 43 1 [47, 35, 11] (by decide))
  have Z2268 := (m.upC 43 1 [47, 59, 11] (by decide))
  have Z2269 := (m.upC 43 1 [35, 59, 11] (by decide))
  have Z2276 := (m.sepC 44 (by decide))
  have Z2280 := (m.upC 44 0 [45, 46, 12] (by decide))
  have Z2283 := (m.upC 44 0 [45, 40, 12] (by decide))
  have Z2289 := (m.upC 44 0 [46, 40, 12] (by decide))
  have Z2294 := (m.upC 44 0 [40, 36, 12] (by decide))
  have Z2297 := (m.lowC 44 0 [45, 46, 40, 36, 60] (by decide))
  have Z2299 := (m.lowC 44 0 [45, 46, 40, 60, 12] (by decide))
  have Z2300 := (m.lowC 44 0 [45, 46, 36, 60, 12] (by decide))
  have Z2301 := (m.lowC 44 0 [45, 40, 36, 60, 12] (by decide))
  have Z2302 := (m.lowC 44 0 [46, 40, 36, 60, 12] (by decide))
  have Z2304 := (m.upC 44 1 [45, 46, 36] (by decide))
  have Z2306 := (m.upC 44 1 [45, 46, 12] (by decide))
  have Z2309 := (m.upC 44 1 [45, 40, 12] (by decide))
  have Z2311 := (m.upC 44 1 [45, 36, 12] (by decide))
  have Z2317 := (m.upC 44 1 [46, 36, 12] (by decide))
  have Z2323 := (m.lowC 44 1 [45, 46, 40, 36, 60] (by decide))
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
  have Z2351 := (m.lowC 45 0 [44, 47, 41, 37, 13] (by decide))
  have Z2354 := (m.lowC 45 0 [44, 41, 37, 61, 13] (by decide))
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
  have Z2379 := (m.lowC 45 1 [44, 47, 37, 61, 13] (by decide))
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
  have Z2432 := (m.lowC 46 1 [47, 44, 38, 62, 14] (by decide))
  have Z2433 := (m.lowC 46 1 [47, 42, 38, 62, 14] (by decide))
  have Z2434 := (m.lowC 46 1 [44, 42, 38, 62, 14] (by decide))
  have Z2435 := (m.sepC 47 (by decide))
  have Z2436 := (m.upC 47 0 [46, 45, 43] (by decide))
  have Z2439 := (m.upC 47 0 [46, 45, 15] (by decide))
  have Z2448 := (m.upC 47 0 [45, 43, 15] (by decide))
  have Z2453 := (m.upC 47 0 [43, 39, 15] (by decide))
  have Z2456 := (m.lowC 47 0 [46, 45, 43, 39, 63] (by decide))
  have Z2458 := (m.lowC 47 0 [46, 45, 43, 63, 15] (by decide))
  have Z2459 := (m.lowC 47 0 [46, 45, 39, 63, 15] (by decide))
  have Z2460 := (m.lowC 47 0 [46, 43, 39, 63, 15] (by decide))
  have Z2461 := (m.lowC 47 0 [45, 43, 39, 63, 15] (by decide))
  have Z2464 := (m.upC 47 1 [46, 45, 63] (by decide))
  have Z2466 := (m.upC 47 1 [46, 43, 39] (by decide))
  have Z2467 := (m.upC 47 1 [46, 43, 63] (by decide))
  have Z2469 := (m.upC 47 1 [46, 39, 63] (by decide))
  have Z2475 := (m.upC 47 1 [45, 39, 63] (by decide))
  have Z2482 := (m.lowC 47 1 [46, 45, 43, 39, 63] (by decide))
  have Z2483 := (m.lowC 47 1 [46, 45, 43, 39, 15] (by decide))
  have Z2484 := (m.lowC 47 1 [46, 45, 43, 63, 15] (by decide))
  have Z2485 := (m.lowC 47 1 [46, 45, 39, 63, 15] (by decide))
  have Z2486 := (m.lowC 47 1 [46, 43, 39, 63, 15] (by decide))
  have Z2487 := (m.lowC 47 1 [45, 43, 39, 63, 15] (by decide))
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
  have Z2511 := (m.lowC 48 0 [49, 50, 52, 32, 16] (by decide))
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
  have Z2542 := (m.upC 49 0 [48, 51, 53] (by decide))
  have Z2548 := (m.upC 49 0 [48, 53, 17] (by decide))
  have Z2554 := (m.upC 49 0 [51, 53, 17] (by decide))
  have Z2566 := (m.lowC 49 0 [48, 53, 57, 33, 17] (by decide))
  have Z2573 := (m.upC 49 1 [48, 53, 33] (by decide))
  have Z2588 := (m.lowC 49 1 [48, 51, 53, 57, 33] (by decide))
  have Z2589 := (m.lowC 49 1 [48, 51, 53, 57, 17] (by decide))
  have Z2591 := (m.lowC 49 1 [48, 51, 57, 33, 17] (by decide))
  have Z2592 := (m.lowC 49 1 [48, 53, 57, 33, 17] (by decide))
  have Z2593 := (m.lowC 49 1 [51, 53, 57, 33, 17] (by decide))
  have Z2594 := (m.sepC 50 (by decide))
  have Z2598 := (m.upC 50 0 [51, 48, 18] (by decide))
  have Z2600 := (m.upC 50 0 [51, 54, 34] (by decide))
  have Z2601 := (m.upC 50 0 [51, 54, 18] (by decide))
  have Z2606 := (m.upC 50 0 [48, 54, 34] (by decide))
  have Z2607 := (m.upC 50 0 [48, 54, 18] (by decide))
  have Z2610 := (m.upC 50 0 [48, 34, 18] (by decide))
  have Z2620 := (m.lowC 50 0 [48, 54, 58, 34, 18] (by decide))
  have Z2632 := (m.upC 50 1 [48, 54, 34] (by decide))
  have Z2641 := (m.lowC 50 1 [51, 48, 54, 58, 34] (by decide))
  have Z2642 := (m.lowC 50 1 [51, 48, 54, 58, 18] (by decide))
  have Z2643 := (m.lowC 50 1 [51, 48, 54, 34, 18] (by decide))
  have Z2644 := (m.lowC 50 1 [51, 48, 58, 34, 18] (by decide))
  have Z2645 := (m.lowC 50 1 [51, 54, 58, 34, 18] (by decide))
  have Z2646 := (m.lowC 50 1 [48, 54, 58, 34, 18] (by decide))
  have Z2647 := (m.sepC 51 (by decide))
  have Z2648 := (m.upC 51 0 [50, 49, 55] (by decide))
  have Z2649 := (m.upC 51 0 [50, 49, 59] (by decide))
  have Z2651 := (m.upC 51 0 [50, 49, 19] (by decide))
  have Z2652 := (m.upC 51 0 [50, 55, 59] (by decide))
  have Z2654 := (m.upC 51 0 [50, 55, 19] (by decide))
  have Z2656 := (m.upC 51 0 [50, 59, 19] (by decide))
  have Z2658 := (m.upC 51 0 [49, 55, 59] (by decide))
  have Z2660 := (m.upC 51 0 [49, 55, 19] (by decide))
  have Z2662 := (m.upC 51 0 [49, 59, 19] (by decide))
  have Z2665 := (m.upC 51 0 [55, 59, 19] (by decide))
  have Z2700 := (m.sepC 52 (by decide))
  have Z2703 := (m.upC 52 0 [53, 54, 36] (by decide))
  have Z2704 := (m.upC 52 0 [53, 54, 20] (by decide))
  have Z2707 := (m.upC 52 0 [53, 48, 20] (by decide))
  have Z2710 := (m.upC 52 0 [53, 36, 20] (by decide))
  have Z2712 := (m.upC 52 0 [54, 48, 36] (by decide))
  have Z2713 := (m.upC 52 0 [54, 48, 20] (by decide))
  have Z2716 := (m.upC 52 0 [54, 36, 20] (by decide))
  have Z2721 := (m.lowC 52 0 [53, 54, 48, 60, 36] (by decide))
  have Z2722 := (m.lowC 52 0 [53, 54, 48, 60, 20] (by decide))
  have Z2726 := (m.lowC 52 0 [54, 48, 60, 36, 20] (by decide))
  have Z2729 := (m.upC 52 1 [53, 54, 36] (by decide))
  have Z2730 := (m.upC 52 1 [53, 54, 20] (by decide))
  have Z2733 := (m.upC 52 1 [53, 48, 20] (by decide))
  have Z2736 := (m.upC 52 1 [53, 36, 20] (by decide))
  have Z2738 := (m.upC 52 1 [54, 48, 36] (by decide))
  have Z2739 := (m.upC 52 1 [54, 48, 20] (by decide))
  have Z2745 := (m.upC 52 1 [48, 36, 20] (by decide))
  have Z2747 := (m.lowC 52 1 [53, 54, 48, 60, 36] (by decide))
  have Z2748 := (m.lowC 52 1 [53, 54, 48, 60, 20] (by decide))
  have Z2750 := (m.lowC 52 1 [53, 54, 60, 36, 20] (by decide))
  have Z2751 := (m.lowC 52 1 [53, 48, 60, 36, 20] (by decide))
  have Z2752 := (m.lowC 52 1 [54, 48, 60, 36, 20] (by decide))
  have Z2753 := (m.sepC 53 (by decide))
  have Z2754 := (m.upC 53 0 [52, 55, 49] (by decide))
  have Z2755 := (m.upC 53 0 [52, 55, 61] (by decide))
  have Z2758 := (m.upC 53 0 [52, 49, 61] (by decide))
  have Z2759 := (m.upC 53 0 [52, 49, 37] (by decide))
  have Z2760 := (m.upC 53 0 [52, 49, 21] (by decide))
  have Z2761 := (m.upC 53 0 [52, 61, 37] (by decide))
  have Z2762 := (m.upC 53 0 [52, 61, 21] (by decide))
  have Z2764 := (m.upC 53 0 [55, 49, 61] (by decide))
  have Z2767 := (m.upC 53 0 [55, 61, 37] (by decide))
  have Z2768 := (m.upC 53 0 [55, 61, 21] (by decide))
  have Z2770 := (m.upC 53 0 [49, 61, 37] (by decide))
  have Z2771 := (m.upC 53 0 [49, 61, 21] (by decide))
  have Z2776 := (m.lowC 53 0 [52, 55, 49, 37, 21] (by decide))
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
  have Z2814 := (m.upC 54 0 [55, 62, 38] (by decide))
  have Z2815 := (m.upC 54 0 [55, 62, 22] (by decide))
  have Z2817 := (m.upC 54 0 [52, 50, 62] (by decide))
  have Z2818 := (m.upC 54 0 [52, 50, 38] (by decide))
  have Z2819 := (m.upC 54 0 [52, 50, 22] (by decide))
  have Z2820 := (m.upC 54 0 [52, 62, 38] (by decide))
  have Z2821 := (m.upC 54 0 [52, 62, 22] (by decide))
  have Z2823 := (m.upC 54 0 [50, 62, 38] (by decide))
  have Z2824 := (m.upC 54 0 [50, 62, 22] (by decide))
  have Z2829 := (m.lowC 54 0 [55, 52, 50, 38, 22] (by decide))
  have Z2831 := (m.lowC 54 0 [55, 50, 62, 38, 22] (by decide))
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
  have Z2860 := (m.upC 55 0 [54, 53, 51] (by decide))
  have Z2863 := (m.upC 55 0 [54, 53, 23] (by decide))
  have Z2878 := (m.upC 55 0 [51, 39, 23] (by decide))
  have Z2883 := (m.lowC 55 0 [54, 53, 63, 39, 23] (by decide))
  have Z2887 := (m.upC 55 1 [54, 53, 63] (by decide))
  have Z2889 := (m.upC 55 1 [54, 53, 23] (by decide))
  have Z2893 := (m.upC 55 1 [54, 63, 39] (by decide))
  have Z2899 := (m.upC 55 1 [53, 63, 39] (by decide))
  have Z2900 := (m.upC 55 1 [53, 63, 23] (by decide))
  have Z2906 := (m.lowC 55 1 [54, 53, 51, 63, 39] (by decide))
  have Z2907 := (m.lowC 55 1 [54, 53, 51, 63, 23] (by decide))
  have Z2908 := (m.lowC 55 1 [54, 53, 51, 39, 23] (by decide))
  have Z2909 := (m.lowC 55 1 [54, 53, 63, 39, 23] (by decide))
  have Z2910 := (m.lowC 55 1 [54, 51, 63, 39, 23] (by decide))
  have Z2911 := (m.lowC 55 1 [53, 51, 63, 39, 23] (by decide))
  have Z2912 := (m.pinC 56 0 (by decide))
  have Z2913 := (m.pinC 56 1 (by decide))
  have Z2916 := (m.upC 56 0 [57, 48] (by decide))
  have Z2917 := (m.upC 56 0 [57, 40] (by decide))
  have Z2918 := (m.upC 56 0 [57, 24] (by decide))
  have Z2927 := (m.upC 56 0 [48, 24] (by decide))
  have Z2928 := (m.upC 56 0 [40, 24] (by decide))
  have Z2929 := (m.lowC 56 0 [57, 58, 60, 48, 40, 24] (by decide))
  have Z2936 := (m.upC 56 1 [58, 48] (by decide))
  have Z2937 := (m.upC 56 1 [58, 40] (by decide))
  have Z2942 := (m.upC 56 1 [48, 40] (by decide))
  have Z2945 := (m.lowC 56 1 [57, 58, 60, 48, 40, 24] (by decide))
  have Z2947 := (m.upC 57 0 [56, 59, 61] (by decide))
  have Z2948 := (m.upC 57 0 [56, 59, 49] (by decide))
  have Z2950 := (m.upC 57 0 [56, 59, 25] (by decide))
  have Z2951 := (m.upC 57 0 [56, 61, 49] (by decide))
  have Z2953 := (m.upC 57 0 [56, 61, 25] (by decide))
  have Z2955 := (m.upC 57 0 [56, 49, 25] (by decide))
  have Z3026 := (m.upC 58 1 [59, 56, 62] (by decide))
  have Z3027 := (m.upC 58 1 [59, 56, 50] (by decide))
  have Z3028 := (m.upC 58 1 [59, 56, 42] (by decide))
  have Z3036 := (m.upC 58 1 [56, 62, 50] (by decide))
  have Z3037 := (m.upC 58 1 [56, 62, 42] (by decide))
  have Z3039 := (m.upC 58 1 [56, 50, 42] (by decide))
  have Z3050 := (m.lowC 58 1 [59, 62, 50, 42, 26] (by decide))
  have Z3052 := (m.sepC 59 (by decide))
  have Z3075 := (m.lowC 59 0 [58, 57, 63, 43, 27] (by decide))
  have Z3085 := (m.upC 59 1 [58, 63, 27] (by decide))
  have Z3097 := (m.upC 59 1 [63, 43, 27] (by decide))
  have Z3099 := (m.lowC 59 1 [58, 57, 63, 51, 43] (by decide))
  have Z3100 := (m.lowC 59 1 [58, 57, 63, 51, 27] (by decide))
  have Z3101 := (m.lowC 59 1 [58, 57, 63, 43, 27] (by decide))
  have Z3102 := (m.lowC 59 1 [58, 57, 51, 43, 27] (by decide))
  have Z3104 := (m.lowC 59 1 [57, 63, 51, 43, 27] (by decide))
  have Z3158 := (m.sepC 61 (by decide))
  have Z3176 := (m.upC 61 0 [57, 53, 29] (by decide))
  have Z3178 := (m.upC 61 0 [53, 45, 29] (by decide))
  have Z3179 := (m.lowC 61 0 [60, 63, 57, 53, 45] (by decide))
  have Z3180 := (m.lowC 61 0 [60, 63, 57, 53, 29] (by decide))
  have Z3181 := (m.lowC 61 0 [60, 63, 57, 45, 29] (by decide))
  have Z3182 := (m.lowC 61 0 [60, 63, 53, 45, 29] (by decide))
  have Z3183 := (m.lowC 61 0 [60, 57, 53, 45, 29] (by decide))
  have Z3184 := (m.lowC 61 0 [63, 57, 53, 45, 29] (by decide))
  have Z3198 := (m.upC 61 1 [63, 53, 45] (by decide))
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
  have Z3236 := (m.lowC 62 0 [63, 58, 54, 46, 30] (by decide))
  have Z3243 := (m.upC 62 1 [63, 58, 46] (by decide))
  have Z3244 := (m.upC 62 1 [63, 58, 30] (by decide))
  have Z3245 := (m.upC 62 1 [63, 54, 46] (by decide))
  have Z3246 := (m.upC 62 1 [63, 54, 30] (by decide))
  have Z3247 := (m.upC 62 1 [63, 46, 30] (by decide))
  have Z3254 := (m.upC 62 1 [58, 54, 46] (by decide))
  have Z3256 := (m.upC 62 1 [58, 46, 30] (by decide))
  have Z3257 := (m.upC 62 1 [54, 46, 30] (by decide))
  have Z3258 := (m.lowC 62 1 [63, 60, 58, 54, 46] (by decide))
  have Z3259 := (m.lowC 62 1 [63, 60, 58, 54, 30] (by decide))
  have Z3260 := (m.lowC 62 1 [63, 60, 58, 46, 30] (by decide))
  have Z3261 := (m.lowC 62 1 [63, 60, 54, 46, 30] (by decide))
  have Z3263 := (m.lowC 62 1 [60, 58, 54, 46, 30] (by decide))
  have Z3291 := (m.upC 63 1 [62, 61, 59] (by decide))
  have Z3292 := (m.upC 63 1 [62, 61, 55] (by decide))
  have Z3293 := (m.upC 63 1 [62, 61, 47] (by decide))
  have Z3295 := (m.upC 63 1 [62, 59, 55] (by decide))
  have Z3296 := (m.upC 63 1 [62, 59, 47] (by decide))
  have Z3298 := (m.upC 63 1 [62, 55, 47] (by decide))
  have Z3301 := (m.upC 63 1 [61, 59, 55] (by decide))
  have Z3302 := (m.upC 63 1 [61, 59, 47] (by decide))
  have Z3304 := (m.upC 63 1 [61, 55, 47] (by decide))
  have Z3307 := (m.upC 63 1 [59, 55, 47] (by decide))
  have Z3311 := (m.lowC 63 1 [62, 61, 59, 55, 47] (by decide))
  have Z3312 := (m.lowC 63 1 [62, 61, 59, 55, 31] (by decide))
  have Z3313 := (m.lowC 63 1 [62, 61, 59, 47, 31] (by decide))
  have Z3314 := (m.lowC 63 1 [62, 61, 55, 47, 31] (by decide))
  have Z3315 := (m.lowC 63 1 [62, 59, 55, 47, 31] (by decide))
  have Z3316 := (m.lowC 63 1 [61, 59, 55, 47, 31] (by decide))
  have Z3317 := (m.bitC 0 0 (by decide))
  have Z3318 := (m.conC 0 (by decide))
  have Z3319 := (m.bitC 0 1 (by decide))
  have Z3320 := (m.conC 1 (by decide))
  have Z3321 := (m.bitC 0 2 (by decide))
  have Z3323 := (m.bitC 0 3 (by decide))
  have Z3327 := (m.bitC 0 5 (by decide))
  have Z3328 := (m.conC 5 (by decide))
  have Z3331 := (m.conC 7 (by decide))
  have Z3333 := (m.conC 8 (by decide))
  have Z3337 := (m.conC 10 (by decide))
  have Z3339 := (m.conC 11 (by decide))
  have Z3341 := (m.conC 6 (by decide))
  have Z3351 := (m.bitC 3 0 (by decide))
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
  have Z3415 := (m.bitC 9 2 (by decide))
  have Z3417 := (m.bitC 9 3 (by decide))
  have Z3418 := (m.bitC 9 4 (by decide))
  have Z3425 := (m.bitC 10 2 (by decide))
  have Z3427 := (m.bitC 10 3 (by decide))
  have Z3432 := (m.bitC 11 0 (by decide))
  have Z3433 := (m.bitC 11 1 (by decide))
  have Z3434 := (m.bitC 11 2 (by decide))
  have Z3437 := (m.bitC 11 4 (by decide))
  have Z3439 := (m.bitC 11 5 (by decide))
  have Z3441 := (m.bitC 12 0 (by decide))
  have Z3443 := (m.bitC 12 1 (by decide))
  have Z3445 := (m.bitC 12 2 (by decide))
  have Z3446 := (m.bitC 12 3 (by decide))
  have Z3465 := (m.bitC 14 4 (by decide))
  have Z3467 := (m.bitC 14 5 (by decide))
  have Z3469 := (m.bitC 15 0 (by decide))
  have Z3470 := (m.bitC 15 1 (by decide))
  have Z3472 := (m.bitC 15 3 (by decide))
  have Z3473 := (m.bitC 15 4 (by decide))
  have Z3488 := (m.bitC 17 0 (by decide))
  have Z3491 := (m.bitC 17 2 (by decide))
  have Z3495 := (m.bitC 17 4 (by decide))
  have Z3498 := (m.bitC 18 0 (by decide))
  have Z3500 := (m.bitC 18 1 (by decide))
  have Z3505 := (m.bitC 18 4 (by decide))
  have Z3508 := (m.bitC 19 0 (by decide))
  have Z3509 := (m.bitC 19 1 (by decide))
  have Z3517 := (m.bitC 20 0 (by decide))
  have Z3519 := (m.bitC 20 1 (by decide))
  have Z3521 := (m.bitC 20 2 (by decide))
  have Z3522 := (m.bitC 20 3 (by decide))
  have Z3524 := (m.bitC 20 4 (by decide))
  have Z3545 := (m.bitC 23 0 (by decide))
  have Z3546 := (m.bitC 23 1 (by decide))
  have Z3547 := (m.bitC 23 2 (by decide))
  have Z3550 := (m.bitC 23 4 (by decide))
  have Z3563 := (m.bitC 25 0 (by decide))
  have Z3564 := (m.bitC 25 1 (by decide))
  have Z3566 := (m.bitC 25 2 (by decide))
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
  have Z3617 := (m.bitC 31 3 (by decide))
  have Z3619 := (m.bitC 31 5 (by decide))
  have Z3620 := (m.conC 11 (by decide))
  have Z3645 := (m.bitC 34 2 (by decide))
  have Z3651 := (m.bitC 34 5 (by decide))
  have Z3670 := (m.bitC 36 5 (by decide))
  have Z3686 := (m.bitC 38 4 (by decide))
  have Z3689 := (m.bitC 39 0 (by decide))
  have Z3690 := (m.bitC 39 1 (by decide))
  have Z3691 := (m.bitC 39 2 (by decide))
  have Z3696 := (m.bitC 39 5 (by decide))
  have Z3701 := (m.bitC 40 2 (by decide))
  have Z3716 := (m.bitC 42 0 (by decide))
  have Z3718 := (m.bitC 42 1 (by decide))
  have Z3719 := (m.bitC 42 2 (by decide))
  have Z3721 := (m.bitC 42 3 (by decide))
  have Z3722 := (m.bitC 42 4 (by decide))
  have Z3724 := (m.bitC 42 5 (by decide))
  have Z3725 := (m.bitC 43 0 (by decide))
  have Z3727 := (m.bitC 43 2 (by decide))
  have Z3733 := (m.bitC 44 0 (by decide))
  have Z3735 := (m.bitC 44 1 (by decide))
  have Z3737 := (m.bitC 44 2 (by decide))
  have Z3739 := (m.bitC 44 4 (by decide))
  have Z3742 := (m.bitC 45 0 (by decide))
  have Z3746 := (m.bitC 45 3 (by decide))
  have Z3749 := (m.bitC 45 5 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3758 := (m.bitC 47 0 (by decide))
  have Z3759 := (m.bitC 47 1 (by decide))
  have Z3760 := (m.bitC 47 2 (by decide))
  have Z3762 := (m.bitC 47 4 (by decide))
  have Z3763 := (m.conC 10 (by decide))
  have Z3764 := (m.bitC 47 5 (by decide))
  have Z3771 := (m.bitC 48 3 (by decide))
  have Z3775 := (m.bitC 49 0 (by decide))
  have Z3778 := (m.bitC 49 2 (by decide))
  have Z3787 := (m.bitC 50 2 (by decide))
  have Z3789 := (m.bitC 50 3 (by decide))
  have Z3792 := (m.bitC 50 5 (by decide))
  have Z3801 := (m.bitC 52 0 (by decide))
  have Z3803 := (m.bitC 52 1 (by decide))
  have Z3806 := (m.bitC 52 3 (by decide))
  have Z3810 := (m.bitC 53 0 (by decide))
  have Z3816 := (m.bitC 53 4 (by decide))
  have Z3817 := (m.bitC 53 5 (by decide))
  have Z3818 := (m.bitC 54 0 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3824 := (m.bitC 54 4 (by decide))
  have Z3826 := (m.bitC 55 0 (by decide))
  have Z3827 := (m.bitC 55 1 (by decide))
  have Z3828 := (m.bitC 55 2 (by decide))
  have Z3829 := (m.bitC 55 3 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3832 := (m.bitC 55 5 (by decide))
  have Z3833 := (m.bitC 56 0 (by decide))
  have Z3835 := (m.bitC 56 1 (by decide))
  have Z3837 := (m.bitC 56 2 (by decide))
  have Z3840 := (m.bitC 56 4 (by decide))
  have Z3841 := (m.bitC 56 5 (by decide))
  have Z3854 := (m.conC 2 (by decide))
  have Z3858 := (m.bitC 59 0 (by decide))
  have Z3859 := (m.bitC 59 1 (by decide))
  have Z3860 := (m.bitC 59 2 (by decide))
  have Z3861 := (m.conC 8 (by decide))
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
  have Z3895 := (m.pairC 1 0 2 0 (by decide))
  have Z3896 := (m.pairC 1 0 2 1 (by decide))
  have Z3897 := (m.pairC 1 1 2 0 (by decide))
  have Z3900 := (m.pairC 1 0 7 1 (by decide))
  have Z3901 := (m.pairC 1 1 7 0 (by decide))
  have Z3902 := (m.pairC 1 1 7 1 (by decide))
  have Z3903 := (m.pairC 1 0 11 0 (by decide))
  have Z3904 := (m.pairC 1 1 11 0 (by decide))
  have Z3905 := (m.pairC 1 0 19 0 (by decide))
  have Z3906 := (m.pairC 1 1 19 0 (by decide))
  have Z3907 := (m.pairC 1 0 25 0 (by decide))
  have Z3908 := (m.pairC 1 1 25 0 (by decide))
  have Z3911 := (m.pairC 1 0 28 0 (by decide))
  have Z3912 := (m.pairC 1 1 28 0 (by decide))
  have Z3919 := (m.pairC 1 0 42 0 (by decide))
  have Z3920 := (m.pairC 1 1 42 0 (by decide))
  have Z3921 := (m.pairC 1 0 44 0 (by decide))
  have Z3922 := (m.pairC 1 1 44 0 (by decide))
  have Z3923 := (m.pairC 1 0 47 0 (by decide))
  have Z3924 := (m.pairC 1 1 47 0 (by decide))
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
  have Z3947 := (m.pairC 2 0 25 0 (by decide))
  have Z3948 := (m.pairC 2 1 25 0 (by decide))
  have Z3951 := (m.pairC 2 0 28 0 (by decide))
  have Z3952 := (m.pairC 2 1 28 0 (by decide))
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
  have Z3987 := (m.pairC 7 0 28 0 (by decide))
  have Z3988 := (m.pairC 7 1 28 0 (by decide))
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
  have Z4011 := (m.pairC 7 0 61 0 (by decide))
  have Z4012 := (m.pairC 7 1 61 0 (by decide))
  have Z4013 := (m.pairC 7 0 62 0 (by decide))
  have Z4014 := (m.pairC 7 1 62 0 (by decide))
  have Z4015 := (m.pairC 11 0 19 0 (by decide))
  have Z4016 := (m.pairC 11 0 25 0 (by decide))
  have Z4018 := (m.pairC 11 0 28 0 (by decide))
  have Z4022 := (m.pairC 11 0 42 0 (by decide))
  have Z4023 := (m.pairC 11 0 44 0 (by decide))
  have Z4024 := (m.pairC 11 0 47 0 (by decide))
  have Z4025 := (m.pairC 11 0 49 0 (by decide))
  have Z4026 := (m.pairC 11 0 50 0 (by decide))
  have Z4027 := (m.pairC 11 0 52 0 (by decide))
  have Z4028 := (m.pairC 11 0 55 0 (by decide))
  have Z4029 := (m.pairC 11 0 59 0 (by decide))
  have Z4030 := (m.pairC 11 0 61 0 (by decide))
  have Z4031 := (m.pairC 11 0 62 0 (by decide))
  have Z4032 := (m.pairC 19 0 25 0 (by decide))
  have Z4034 := (m.pairC 19 0 28 0 (by decide))
  have Z4038 := (m.pairC 19 0 42 0 (by decide))
  have Z4039 := (m.pairC 19 0 44 0 (by decide))
  have Z4040 := (m.pairC 19 0 47 0 (by decide))
  have Z4041 := (m.pairC 19 0 49 0 (by decide))
  have Z4042 := (m.pairC 19 0 50 0 (by decide))
  have Z4043 := (m.pairC 19 0 52 0 (by decide))
  have Z4044 := (m.pairC 19 0 55 0 (by decide))
  have Z4045 := (m.pairC 19 0 59 0 (by decide))
  have Z4046 := (m.pairC 19 0 61 0 (by decide))
  have Z4047 := (m.pairC 19 0 62 0 (by decide))
  have Z4049 := (m.pairC 25 0 28 0 (by decide))
  have Z4053 := (m.pairC 25 0 42 0 (by decide))
  have Z4054 := (m.pairC 25 0 44 0 (by decide))
  have Z4055 := (m.pairC 25 0 47 0 (by decide))
  have Z4056 := (m.pairC 25 0 49 0 (by decide))
  have Z4057 := (m.pairC 25 0 50 0 (by decide))
  have Z4058 := (m.pairC 25 0 52 0 (by decide))
  have Z4059 := (m.pairC 25 0 55 0 (by decide))
  have Z4060 := (m.pairC 25 0 59 0 (by decide))
  have Z4061 := (m.pairC 25 0 61 0 (by decide))
  have Z4062 := (m.pairC 25 0 62 0 (by decide))
  have Z4080 := (m.pairC 28 0 42 0 (by decide))
  have Z4081 := (m.pairC 28 0 44 0 (by decide))
  have Z4082 := (m.pairC 28 0 47 0 (by decide))
  have Z4083 := (m.pairC 28 0 49 0 (by decide))
  have Z4084 := (m.pairC 28 0 50 0 (by decide))
  have Z4085 := (m.pairC 28 0 52 0 (by decide))
  have Z4086 := (m.pairC 28 0 55 0 (by decide))
  have Z4087 := (m.pairC 28 0 59 0 (by decide))
  have Z4088 := (m.pairC 28 0 61 0 (by decide))
  have Z4089 := (m.pairC 28 0 62 0 (by decide))
  have Z4123 := (m.pairC 42 0 44 0 (by decide))
  have Z4124 := (m.pairC 42 0 47 0 (by decide))
  have Z4125 := (m.pairC 42 0 49 0 (by decide))
  have Z4126 := (m.pairC 42 0 50 0 (by decide))
  have Z4127 := (m.pairC 42 0 52 0 (by decide))
  have Z4128 := (m.pairC 42 0 55 0 (by decide))
  have Z4129 := (m.pairC 42 0 59 0 (by decide))
  have Z4130 := (m.pairC 42 0 61 0 (by decide))
  have Z4131 := (m.pairC 42 0 62 0 (by decide))
  have Z4132 := (m.pairC 44 0 47 0 (by decide))
  have Z4133 := (m.pairC 44 0 49 0 (by decide))
  have Z4134 := (m.pairC 44 0 50 0 (by decide))
  have Z4135 := (m.pairC 44 0 52 0 (by decide))
  have Z4136 := (m.pairC 44 0 55 0 (by decide))
  have Z4137 := (m.pairC 44 0 59 0 (by decide))
  have Z4138 := (m.pairC 44 0 61 0 (by decide))
  have Z4139 := (m.pairC 44 0 62 0 (by decide))
  have Z4140 := (m.pairC 47 0 49 0 (by decide))
  have Z4141 := (m.pairC 47 0 50 0 (by decide))
  have Z4142 := (m.pairC 47 0 52 0 (by decide))
  have Z4143 := (m.pairC 47 0 55 0 (by decide))
  have Z4144 := (m.pairC 47 0 59 0 (by decide))
  have Z4145 := (m.pairC 47 0 61 0 (by decide))
  have Z4146 := (m.pairC 47 0 62 0 (by decide))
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
  intro h27 h32 h52 h59 h61 h64 h82 h84 h89 h91 h94 h96 h100 h106 h122 h125
  have u27 := posOk (f:=f) (i:=27) ((cell (p:=z) (x:=26) (s:=0) (by decide) (by decide)).mpr h27)
  have u32 := posOk (f:=f) (i:=32) ((cell (p:=z) (x:=31) (s:=0) (by decide) (by decide)).mpr h32)
  have u52 := posOk (f:=f) (i:=52) ((cell (p:=z) (x:=51) (s:=0) (by decide) (by decide)).mpr h52)
  have u59 := negOk (f:=f) (i:=59) (fun eq => h59 ((cell (p:=z) (x:=58) (s:=0) (by decide) (by decide)).mp eq))
  have u61 := negOk (f:=f) (i:=61) (fun eq => h61 ((cell (p:=z) (x:=60) (s:=0) (by decide) (by decide)).mp eq))
  have u64 := negOk (f:=f) (i:=64) (fun eq => h64 ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mp eq))
  have u82 := negOk (f:=f) (i:=82) (fun eq => h82 ((cell (p:=z) (x:=17) (s:=1) (by decide) (by decide)).mp eq))
  have u84 := negOk (f:=f) (i:=84) (fun eq => h84 ((cell (p:=z) (x:=19) (s:=1) (by decide) (by decide)).mp eq))
  have u89 := negOk (f:=f) (i:=89) (fun eq => h89 ((cell (p:=z) (x:=24) (s:=1) (by decide) (by decide)).mp eq))
  have u91 := negOk (f:=f) (i:=91) (fun eq => h91 ((cell (p:=z) (x:=26) (s:=1) (by decide) (by decide)).mp eq))
  have u94 := negOk (f:=f) (i:=94) (fun eq => h94 ((cell (p:=z) (x:=29) (s:=1) (by decide) (by decide)).mp eq))
  have u96 := negOk (f:=f) (i:=96) (fun eq => h96 ((cell (p:=z) (x:=31) (s:=1) (by decide) (by decide)).mp eq))
  have u100 := posOk (f:=f) (i:=100) ((cell (p:=z) (x:=35) (s:=1) (by decide) (by decide)).mpr h100)
  have u106 := posOk (f:=f) (i:=106) ((cell (p:=z) (x:=41) (s:=1) (by decide) (by decide)).mpr h106)
  have u122 := negOk (f:=f) (i:=122) (fun eq => h122 ((cell (p:=z) (x:=57) (s:=1) (by decide) (by decide)).mp eq))
  have u125 := negOk (f:=f) (i:=125) (fun eq => h125 ((cell (p:=z) (x:=60) (s:=1) (by decide) (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u6 := Z247
  have u70 := Z248
  have u7 := Z281
  have u71 := Z282
  have u36 := (R u100 Z1799 100)
  have u42 := (R u106 Z2117 106)
  have u116 := (R u52 Z2647 52)
  have u57 := Z2912
  have u121 := Z2913
  have u5 := Z3893
  have u69 := Z3894
  have good : Claims4 f s2398605 := ⟨⟨⟨⟨⟨⟨(R u1 Z6 1),Z3613,(R u1 Z6 1),(R u1 Z6 1)⟩,⟨Z1048,Z4152,Z1048,Z1048⟩,(R u100 Z2042 100),Z2745⟩,⟨⟨(R u71 Z310 71),Z3854,(R u71 Z310 71),(R u71 Z310 71)⟩,(R (R (R Z1318 u89 89) u94 94) u122 122),(R u100 Z2257 100),Z2838⟩,⟨⟨Z552,(R Z3946 u84 84),Z552,Z552⟩,(R u32 (R u27 Z1535 27) 32),Z2386,Z3178⟩,⟨⟨(R u71 Z730 71),Z4030,(R u71 Z730 71),(R u71 Z730 71)⟩,(R (R u100 Z1846 100) u116 116),Z2511,Z3375⟩⟩,⟨⟨⟨Z35,Z3716,Z35,Z35⟩,(R (R Z1105 u82 82) u94 94),(R u121 (R u106 Z2100 106) 121),Z2768⟩,⟨⟨(R u1 Z373 1),Z3880,(R u1 Z373 1),(R u1 Z373 1)⟩,(R u32 (R u27 Z1382 27) 32),Z2289,Z2863⟩,⟨⟨(R Z601 u5 5),Z3970,(R Z601 u5 5),(R Z601 u5 5)⟩,Z1575,Z2412,(R (R (R Z3233 u59 59) u61 61) u64 64)⟩,⟨⟨(R u1 Z795 1),Z4054,(R u1 Z795 1),(R u1 Z795 1)⟩,Z1889,Z2573,Z3432⟩⟩,⟨⟨⟨(R u71 (R u65 Z127 65) 71),Z3758,(R u71 (R u65 Z127 65) 71),(R u71 (R u65 Z127 65) 71)⟩,(R u71 Z1148 71),(R (R u106 Z2169 106) u122 122),Z2793⟩,⟨⟨(R u106 Z451 106),(R Z3906 u84 84),(R u106 Z451 106),(R u106 Z451 106)⟩,(R (R (R Z1423 u84 84) u91 91) u96 96),(R Z2328 u125 125),(R u57 Z2918 57)⟩,⟨⟨(R u6 Z642 6),Z3988,(R u6 Z642 6),(R u6 Z642 6)⟩,(R u1 Z1656 1),Z2434,Z3291⟩,⟨⟨Z868,Z4087,Z868,Z868⟩,(R u70 Z1944 70),(R Z2642 u116 116),Z3491⟩⟩,⟨⟨⟨(R u70 Z279 70),Z3816,(R u70 Z279 70),(R u70 Z279 70)⟩,(R u57 (R u27 Z1220 27) 57),Z2220,Z2814⟩,⟨⟨Z504,Z3930,Z504,Z504⟩,(R u32 Z1484 32),(R u106 Z2361 106),(R u121 Z3028 121)⟩,⟨⟨(R u7 Z694 7),Z4010,(R u7 Z694 7),(R u7 Z694 7)⟩,Z1746,Z2482,Z3317⟩,⟨⟨(R u52 Z964 52),Z4136,(R u52 Z964 52),(R u52 Z964 52)⟩,Z1979,Z2703,Z3563⟩⟩⟩,⟨⟨⟨⟨(R u1 Z16 1),Z3617,(R u1 Z16 1),(R u1 Z16 1)⟩,⟨(R u6 Z1060 6),Z4156,(R u6 Z1060 6),(R u6 Z1060 6)⟩,(R u100 Z2054 100),(R Z2751 u125 125)⟩,⟨⟨(R u71 (R Z314 u69 69) 71),Z3861,(R u71 (R Z314 u69 69) 71),(R u71 (R Z314 u69 69) 71)⟩,(R (R u27 Z1344 27) u59 59),(R u106 Z2261 106),Z2843⟩,⟨⟨Z556,Z3952,Z556,Z556⟩,(R u32 (R u27 Z1539 27) 32),Z2390,(R (R Z3182 u61 61) u64 64)⟩,⟨⟨Z746,(R Z4038 u84 84),Z746,Z746⟩,(R (R u100 Z1850 100) u116 116),(R u121 Z2523 121),Z3382⟩⟩,⟨⟨⟨(R u6 (R u1 Z42 1) 6),Z3722,(R u6 (R u1 Z42 1) 6),(R u6 (R u1 Z42 1) 6)⟩,(R u7 Z1118 7),(R u121 Z2107 121),Z2780⟩,⟨⟨(R u1 Z383 1),Z3884,(R u1 Z383 1),(R u1 Z383 1)⟩,(R u32 Z1386 32),(R Z2300 u61 61),Z2889⟩,⟨⟨Z613,Z3974,Z613,Z613⟩,(R (R Z1583 u91 91) u96 96),Z2416,Z3244⟩,⟨⟨(R u1 Z806 1),Z4058,(R u1 Z806 1),(R u1 Z806 1)⟩,(R Z1900 u69 69),(R (R Z2592 u82 82) u122 122),Z3439⟩⟩,⟨⟨⟨(R u6 Z256 6),Z3763,(R u6 Z256 6),(R u6 Z256 6)⟩,(R u71 Z1155 71),Z2183,Z2800⟩,⟨⟨(R u106 Z460 106),Z3912,(R u106 Z460 106),(R u106 Z460 106)⟩,(R Z1451 u61 61),Z2333,(R u121 Z2936 121)⟩,⟨⟨(R u6 Z651 6),Z3998,(R u6 Z651 6),(R u6 Z651 6)⟩,(R u65 Z1676 65),Z2448,Z3296⟩,⟨⟨(R u27 Z907 27),Z4124,(R u27 Z907 27),(R u27 Z907 27)⟩,(R u70 Z1950 70),Z2646,Z3505⟩⟩,⟨⟨⟨(R u7 Z287 7),Z3824,(R u7 Z287 7),(R u7 Z287 7)⟩,(R u57 (R u27 Z1229 27) 57),Z2229,Z2819⟩,⟨⟨(R Z525 u91 91),Z3934,(R Z525 u91 91),(R Z525 u91 91)⟩,Z1488,(R u106 Z2366 106),(R Z3050 u91 91)⟩,⟨⟨(R u7 Z701 7),Z4014,(R u7 Z701 7),(R u7 Z701 7)⟩,(R Z1769 u36 36),Z2486,Z3321⟩,⟨⟨Z1019,Z4140,Z1019,Z1019⟩,(R u71 Z1994 71),Z2712,Z3572⟩⟩⟩,⟨⟨⟨⟨(R u65 Z23 65),Z3651,(R u65 Z23 65),(R u65 Z23 65)⟩,⟨(R u6 Z1071 6),Z4160,(R u6 Z1071 6),(R u6 Z1071 6)⟩,(R u57 Z2078 57),Z2755⟩,⟨⟨(R u7 (R u6 Z318 6) 7),Z3868,(R u7 (R u6 Z318 6) 7),(R u7 (R u6 Z318 6) 7)⟩,(R (R u27 Z1348 27) u59 59),(R u106 Z2265 106),Z2849⟩,⟨⟨Z575,Z3962,Z575,Z575⟩,(R u32 Z1544 32),Z2395,(R (R Z3205 u122 122) u125 125)⟩,⟨⟨(R u32 Z755 32),(R Z4042 u84 84),(R u32 Z755 32),(R u32 Z755 32)⟩,Z1857,(R u121 Z2531 121),Z3388⟩⟩,⟨⟨⟨Z88,Z3733,Z88,Z88⟩,(R u7 Z1126 7),(R u106 Z2156 106),Z2784⟩,⟨⟨(R u65 Z405 65),Z3896,(R u65 Z405 65),(R u65 Z405 65)⟩,Z1390,Z2306,(R Z2906 u116 116)⟩,⟨⟨Z625,Z3978,Z625,Z625⟩,(R (R u32 Z1609 32) u64 64),Z2421,Z3254⟩,⟨⟨(R u65 Z837 65),Z4062,(R u65 Z837 65),(R u65 Z837 65)⟩,(R u6 Z1915 6),(R u52 Z2600 52),Z3446⟩⟩,⟨⟨⟨(R u70 Z271 70),Z3778,(R u70 Z271 70),(R u70 Z271 70)⟩,(R u32 Z1168 32),(R Z2194 u59 59),Z2804⟩,⟨⟨Z474,Z3922,Z474,Z474⟩,Z1468,Z2345,(R u57 Z2947 57)⟩,⟨⟨(R u70 Z668 70),Z4002,(R u70 Z668 70),(R u70 Z668 70)⟩,(R u65 Z1685 65),(R Z2459 u64 64),Z3304⟩,⟨⟨Z937,Z4128,Z937,Z937⟩,(R u7 Z1962 7),(R u52 Z2652 52),Z3519⟩⟩,⟨⟨⟨(R u7 Z296 7),Z3829,(R u7 Z296 7),(R u7 Z296 7)⟩,Z1269,(R (R Z2245 u36 36) u42 42),Z2824⟩,⟨⟨Z530,Z3938,Z530,Z530⟩,(R u32 Z1493 32),Z2371,Z3097⟩,⟨⟨(R u71 Z714 71),Z4022,(R u71 Z714 71),(R u71 Z714 71)⟩,(R u100 Z1777 100),(R u57 Z2493 57),Z3331⟩,⟨⟨Z1032,Z4144,Z1032,Z1032⟩,(R u71 Z2002 71),(R Z2722 u61 61),Z3578⟩⟩⟩,⟨⟨⟨⟨(R u65 Z31 65),Z3690,(R u65 Z31 65),(R u65 Z31 65)⟩,⟨(R u6 Z1077 6),Z4164,(R u6 Z1077 6),(R u6 Z1077 6)⟩,(R Z2086 u42 42),Z2761⟩,⟨⟨(R u71 (R u70 Z344 70) 71),Z3876,(R u71 (R u70 Z344 70) 71),(R u71 (R u70 Z344 70) 71)⟩,(R u27 Z1378 27),(R u100 Z2269 100),Z2857⟩,⟨⟨Z584,Z3966,Z584,Z584⟩,Z1549,Z2401,(R (R Z3210 u94 94) u122 122)⟩,⟨⟨(R Z786 u96 96),(R Z4046 u84 84),(R Z786 u96 96),(R Z786 u96 96)⟩,Z1869,(R u52 Z2542 52),Z3417⟩⟩,⟨⟨⟨(R u7 (R u1 Z101 1) 7),Z3742,(R u7 (R u1 Z101 1) 7),(R u7 (R u1 Z101 1) 7)⟩,(R u71 Z1139 71),(R u106 Z2165 106),Z2788⟩,⟨⟨Z424,Z3902,Z424,Z424⟩,(R u32 Z1394 32),(R Z2323 u125 125),(R Z2910 u116 116)⟩,⟨⟨Z633,(R Z3982 u84 84),Z633,Z633⟩,(R (R u32 Z1613 32) u64 64),Z2427,(R Z3259 u125 125)⟩,⟨⟨Z856,Z4083,Z856,Z856⟩,(R u70 Z1935 70),Z2610,Z3470⟩⟩,⟨⟨⟨(R u70 Z275 70),Z3801,(R u70 Z275 70),(R u70 Z275 70)⟩,(R u32 Z1181 32),Z2214,Z2808⟩,⟨⟨(R u27 Z490 27),Z3926,(R u27 Z490 27),(R u27 Z490 27)⟩,(R (R (R Z1479 u89 89) u94 94) u125 125),Z2357,(R u57 Z2953 57)⟩,⟨⟨(R Z682 u94 94),Z4006,(R Z682 u94 94),(R Z682 u94 94)⟩,(R u106 Z1727 106),Z2466,(R Z3313 u96 96)⟩,⟨⟨(R u52 Z955 52),Z4132,(R u52 Z955 52),(R u52 Z955 52)⟩,(R u7 Z1974 7),(R u52 Z2660 52),Z3545⟩⟩,⟨⟨⟨(R u71 Z302 71),Z3835,(R u71 Z302 71),(R u71 Z302 71)⟩,Z1293,(R u106 Z2252 106),Z2834⟩,⟨⟨Z540,Z3942,Z540,Z540⟩,Z1499,Z2382,(R (R Z3102 u116 116) u122 122)⟩,⟨⟨(R u71 Z723 71),Z4026,(R u71 Z723 71),(R u71 Z723 71)⟩,Z1789,(R u57 Z2502 57),Z3341⟩,⟨⟨Z1039,Z4148,Z1039,Z1039⟩,Z2011,Z2733,Z3593⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z9 1),Z3614,(R u1 Z9 1),(R u1 Z9 1)⟩,⟨(R Z1051 u69 69),Z4153,(R Z1051 u69 69),(R Z1051 u69 69)⟩,(R u100 Z2043 100),(R Z2747 u125 125)⟩,⟨⟨(R u71 Z311 71),Z3858,(R u71 Z311 71),(R u71 Z311 71)⟩,(R (R (R Z1319 u82 82) u89 89) u122 122),(R u100 Z2258 100),Z2839⟩,⟨⟨Z553,Z3947,Z553,Z553⟩,(R u32 Z1536 32),Z2387,(R (R Z3179 u61 61) u64 64)⟩,⟨⟨(R u71 Z732 71),Z4031,(R u71 Z732 71),(R u71 Z732 71)⟩,(R u100 Z1847 100),(R u121 Z2516 121),Z3376⟩⟩,⟨⟨⟨(R u6 (R u1 Z36 1) 6),Z3718,(R u6 (R u1 Z36 1) 6),(R u6 (R u1 Z36 1) 6)⟩,Z1110,(R u121 Z2102 121),Z2770⟩,⟨⟨(R u1 Z377 1),Z3881,(R u1 Z377 1),(R u1 Z377 1)⟩,(R u27 Z1383 27),Z2294,(R u52 Z2878 52)⟩,⟨⟨(R Z602 u5 5),Z3971,(R Z602 u5 5),(R Z602 u5 5)⟩,Z1576,Z2413,(R (R (R Z3234 u59 59) u61 61) u64 64)⟩,⟨⟨(R u1 Z798 1),Z4055,(R u1 Z798 1),(R u1 Z798 1)⟩,Z1890,(R (R Z2588 u116 116) u122 122),Z3433⟩⟩,⟨⟨⟨(R Z164 u36 36),Z3759,(R Z164 u36 36),(R Z164 u36 36)⟩,(R u71 Z1150 71),Z2170,Z2794⟩,⟨⟨Z453,Z3907,Z453,Z453⟩,(R (R (R Z1426 u84 84) u91 91) u96 96),Z2329,(R u57 Z2927 57)⟩,⟨⟨(R u6 Z647 6),Z3995,(R u6 Z647 6),(R u6 Z647 6)⟩,(R u1 Z1659 1),Z2435,Z3292⟩,⟨⟨Z898,Z4088,Z898,Z898⟩,(R u70 Z1946 70),(R Z2643 u116 116),Z3495⟩⟩,⟨⟨⟨(R u70 (R Z280 u69 69) 70),Z3817,(R u70 (R Z280 u69 69) 70),(R u70 (R Z280 u69 69) 70)⟩,(R u57 Z1223 57),Z2221,Z2815⟩,⟨⟨Z507,Z3931,Z507,Z507⟩,(R u32 Z1485 32),(R u106 Z2362 106),(R u121 Z3036 121)⟩,⟨⟨(R u7 Z695 7),Z4011,(R u7 Z695 7),(R u7 Z695 7)⟩,Z1757,Z2483,Z3318⟩,⟨⟨Z972,Z4137,Z972,Z972⟩,(R u71 Z1988 71),Z2704,Z3564⟩⟩⟩,⟨⟨⟨⟨(R (R u1 Z18 1) u5 5),Z3619,(R (R u1 Z18 1) u5 5),(R (R u1 Z18 1) u5 5)⟩,⟨(R u6 Z1063 6),Z4157,(R u6 Z1063 6),(R u6 Z1063 6)⟩,Z2061,(R Z2752 u125 125)⟩,⟨⟨Z315,Z3863,Z315,Z315⟩,(R (R u27 Z1345 27) u59 59),(R u106 Z2262 106),Z2845⟩,⟨⟨Z564,Z3959,Z564,Z564⟩,(R u32 (R u27 Z1540 27) 32),Z2392,(R Z3183 u61 61)⟩,⟨⟨(R u32 Z749 32),(R Z4039 u84 84),(R u32 Z749 32),(R u32 Z749 32)⟩,(R (R u100 Z1851 100) u116 116),(R u121 Z2525 121),Z3384⟩⟩,⟨⟨⟨(R u70 (R u65 Z62 65) 70),Z3724,(R u70 (R u65 Z62 65) 70),(R u70 (R u65 Z62 65) 70)⟩,(R u7 Z1120 7),(R u121 Z2109 121),Z2781⟩,⟨⟨(R u1 Z386 1),Z3885,(R u1 Z386 1),(R u1 Z386 1)⟩,(R u32 Z1387 32),(R Z2301 u61 61),Z2893⟩,⟨⟨Z616,Z3975,Z616,Z616⟩,(R (R Z1585 u91 91) u96 96),Z2418,Z3245⟩,⟨⟨(R u1 Z808 1),Z4059,(R u1 Z808 1),(R u1 Z808 1)⟩,(R Z1901 u69 69),(R (R (R Z2593 u82 82) u116 116) u122 122),Z3441⟩⟩,⟨⟨⟨(R u6 Z257 6),Z3764,(R u6 Z257 6),(R u6 Z257 6)⟩,(R u71 Z1156 71),Z2185,Z2801⟩,⟨⟨(R u106 Z463 106),Z3919,(R u106 Z463 106),(R u106 Z463 106)⟩,(R Z1452 u61 61),Z2337,(R u121 Z2937 121)⟩,⟨⟨(R u6 Z653 6),Z3999,(R u6 Z653 6),(R u6 Z653 6)⟩,(R u65 Z1679 65),Z2453,Z3298⟩,⟨⟨(R u27 Z913 27),Z4125,(R u27 Z913 27),(R u27 Z913 27)⟩,(R u70 Z1951 70),(R u52 Z2648 52),Z3508⟩⟩,⟨⟨⟨(R u7 Z293 7),Z3826,(R u7 Z293 7),(R u7 Z293 7)⟩,(R u57 (R u27 Z1231 27) 57),Z2230,Z2820⟩,⟨⟨(R Z526 u91 91),Z3935,(R Z526 u91 91),(R Z526 u91 91)⟩,Z1490,(R u106 Z2367 106),Z3052⟩,⟨⟨(R u7 Z703 7),(R Z4015 u84 84),(R u7 Z703 7),(R u7 Z703 7)⟩,(R u100 Z1773 100),Z2487,Z3323⟩,⟨⟨Z1022,Z4141,Z1022,Z1022⟩,(R u71 Z1997 71),Z2713,Z3574⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),Z3670,(R u65 Z25 65),(R u65 Z25 65)⟩,⟨(R u6 Z1073 6),Z4161,(R u6 Z1073 6),(R u6 Z1073 6)⟩,(R u57 Z2080 57),Z2758⟩,⟨⟨(R u7 (R u6 Z319 6) 7),Z3873,(R u7 (R u6 Z319 6) 7),(R u7 (R u6 Z319 6) 7)⟩,Z1375,(R u100 Z2266 100),Z2850⟩,⟨⟨Z576,Z3963,Z576,Z576⟩,(R u27 Z1545 27),Z2396,(R (R (R Z3206 u94 94) u122 122) u125 125)⟩,⟨⟨(R u32 Z758 32),(R Z4043 u84 84),(R u32 Z758 32),(R u32 Z758 32)⟩,Z1860,(R u121 Z2532 121),Z3390⟩⟩,⟨⟨⟨(R u7 (R u1 Z89 1) 7),Z3735,(R u7 (R u1 Z89 1) 7),(R u7 (R u1 Z89 1) 7)⟩,(R u7 Z1127 7),(R u106 Z2158 106),Z2785⟩,⟨⟨(R u65 Z412 65),Z3897,(R u65 Z412 65),(R u65 Z412 65)⟩,Z1391,Z2309,(R Z2907 u116 116)⟩,⟨⟨(R Z627 u69 69),Z3979,(R Z627 u69 69),(R Z627 u69 69)⟩,(R (R u32 Z1610 32) u64 64),Z2422,Z3256⟩,⟨⟨(R (R Z840 u82 82) u89 89),Z4080,(R (R Z840 u82 82) u89 89),(R (R Z840 u82 82) u89 89)⟩,(R u6 Z1921 6),(R u52 Z2601 52),Z3465⟩⟩,⟨⟨⟨(R u70 Z272 70),Z3787,(R u70 Z272 70),(R u70 Z272 70)⟩,(R u32 Z1172 32),(R Z2195 u59 59),Z2805⟩,⟨⟨(R u27 Z477 27),Z3923,(R u27 Z477 27),(R u27 Z477 27)⟩,(R (R (R Z1476 u89 89) u94 94) u125 125),(R Z2351 u42 42),(R u57 Z2948 57)⟩,⟨⟨(R u70 Z670 70),Z4003,(R u70 Z670 70),(R u70 Z670 70)⟩,Z1687,(R Z2460 u64 64),Z3307⟩,⟨⟨(R (R Z945 u84 84) u91 91),Z4129,(R (R Z945 u84 84) u91 91),(R (R Z945 u84 84) u91 91)⟩,(R u7 Z1967 7),(R u52 Z2654 52),Z3521⟩⟩,⟨⟨⟨(R u7 Z297 7),Z3830,(R u7 Z297 7),(R u7 Z297 7)⟩,Z1290,(R (R Z2247 u36 36) u42 42),Z2829⟩,⟨⟨Z531,Z3939,Z531,Z531⟩,(R u32 Z1494 32),(R u106 Z2372 106),(R (R Z3099 u116 116) u122 122)⟩,⟨⟨(R u71 Z717 71),Z4023,(R u71 Z717 71),(R u71 Z717 71)⟩,(R u100 Z1778 100),(R u57 Z2496 57),Z3333⟩,⟨⟨Z1034,Z4145,Z1034,Z1034⟩,(R u71 Z2003 71),(R Z2726 u61 61),Z3579⟩⟩⟩,⟨⟨⟨⟨(R u65 Z32 65),Z3691,(R u65 Z32 65),(R u65 Z32 65)⟩,⟨(R u70 Z1086 70),Z4165,(R u70 Z1086 70),(R u70 Z1086 70)⟩,(R u121 (R u106 Z2093 106) 121),Z2762⟩,⟨⟨(R u71 (R u70 Z345 70) 71),Z3877,(R u71 (R u70 Z345 70) 71),(R u71 (R u70 Z345 70) 71)⟩,(R u27 Z1379 27),Z2276,Z2858⟩,⟨⟨Z590,Z3967,Z590,Z590⟩,Z1550,Z2409,Z3211⟩,⟨⟨(R Z789 u96 96),(R Z4047 u84 84),(R Z789 u96 96),(R Z789 u96 96)⟩,(R Z1875 u5 5),Z2548,Z3418⟩⟩,⟨⟨⟨(R u71 (R u65 Z115 65) 71),Z3746,(R u71 (R u65 Z115 65) 71),(R u71 (R u65 Z115 65) 71)⟩,(R u71 Z1142 71),(R (R u106 Z2166 106) u122 122),Z2790⟩,⟨⟨Z433,Z3903,Z433,Z433⟩,Z1395,(R Z2325 u125 125),(R Z2911 u116 116)⟩,⟨⟨(R u6 Z635 6),Z3983,(R u6 Z635 6),(R u6 Z635 6)⟩,Z1640,Z2430,(R Z3260 u125 125)⟩,⟨⟨Z860,Z4084,Z860,Z860⟩,(R u70 Z1938 70),(R Z2620 u59 59),Z3472⟩⟩,⟨⟨⟨(R u70 Z276 70),Z3803,(R u70 Z276 70),(R u70 Z276 70)⟩,Z1186,Z2217,Z2809⟩,⟨⟨(R u27 Z493 27),Z3927,(R u27 Z493 27),(R u27 Z493 27)⟩,(R (R Z1480 u89 89) u125 125),Z2358,(R u57 Z2955 57)⟩,⟨⟨Z686,Z4007,Z686,Z686⟩,(R u106 (R u100 Z1730 100) 106),Z2467,(R Z3314 u96 96)⟩,⟨⟨Z957,Z4133,Z957,Z957⟩,(R u7 Z1976 7),(R u52 Z2662 52),Z3546⟩⟩,⟨⟨⟨(R u71 Z303 71),Z3837,(R u71 Z303 71),(R u71 Z303 71)⟩,Z1294,(R u106 Z2253 106),Z2835⟩,⟨⟨Z543,Z3943,Z543,Z543⟩,Z1500,Z2383,(R (R Z3104 u116 116) u122 122)⟩,⟨⟨(R u71 Z726 71),Z4027,(R u71 Z726 71),(R u71 Z726 71)⟩,Z1798,(R u57 Z2503 57),Z3351⟩,⟨⟨Z1041,Z4149,Z1041,Z1041⟩,Z2019,Z2736,Z3595⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z11 1),Z3615,(R u1 Z11 1),(R u1 Z11 1)⟩,⟨(R Z1053 u69 69),Z4154,(R Z1053 u69 69),(R Z1053 u69 69)⟩,Z2045,(R Z2748 u125 125)⟩,⟨⟨(R u71 Z312 71),Z3859,(R u71 Z312 71),(R u71 Z312 71)⟩,(R (R (R (R Z1320 u82 82) u89 89) u94 94) u122 122),Z2259,Z2840⟩,⟨⟨Z554,Z3948,Z554,Z554⟩,(R u32 Z1537 32),Z2388,(R (R Z3180 u61 61) u64 64)⟩,⟨⟨Z739,(R Z4032 u84 84),Z739,Z739⟩,(R (R u100 Z1848 100) u116 116),(R u121 Z2519 121),Z3378⟩⟩,⟨⟨⟨(R u6 (R u1 Z40 1) 6),Z3719,(R u6 (R u1 Z40 1) 6),(R u6 (R u1 Z40 1) 6)⟩,(R u7 Z1113 7),(R u121 Z2104 121),Z2771⟩,⟨⟨(R u1 Z379 1),Z3882,(R u1 Z379 1),(R u1 Z379 1)⟩,(R u27 Z1384 27),(R Z2297 u61 61),(R Z2883 u64 64)⟩,⟨⟨Z610,Z3972,Z610,Z610⟩,(R (R Z1581 u91 91) u96 96),Z2414,(R (R Z3236 u59 59) u64 64)⟩,⟨⟨(R u1 Z802 1),Z4056,(R u1 Z802 1),(R u1 Z802 1)⟩,Z1892,(R (R (R Z2589 u82 82) u116 116) u122 122),Z3434⟩⟩,⟨⟨⟨(R Z188 u84 84),Z3760,(R Z188 u84 84),(R Z188 u84 84)⟩,(R u71 Z1152 71),Z2174,Z2796⟩,⟨⟨(R u106 Z454 106),Z3908,(R u106 Z454 106),(R u106 Z454 106)⟩,Z1428,Z2331,(R u57 Z2928 57)⟩,⟨⟨(R u6 Z648 6),Z3996,(R u6 Z648 6),(R u6 Z648 6)⟩,(R u65 Z1670 65),Z2436,Z3293⟩,⟨⟨(R u27 Z900 27),Z4089,(R u27 Z900 27),(R u27 Z900 27)⟩,(R u70 Z1947 70),(R Z2644 u116 116),Z3498⟩⟩,⟨⟨⟨(R u7 Z285 7),Z3818,(R u7 Z285 7),(R u7 Z285 7)⟩,(R u57 Z1225 57),Z2222,Z2817⟩,⟨⟨Z513,Z3932,Z513,Z513⟩,Z1486,Z2363,(R u121 Z3037 121)⟩,⟨⟨(R u7 Z697 7),Z4012,(R u7 Z697 7),(R u7 Z697 7)⟩,Z1760,Z2484,Z3319⟩,⟨⟨Z1004,Z4138,Z1004,Z1004⟩,(R u71 Z1991 71),Z2707,Z3566⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),Z3620,(R u65 Z21 65),(R u65 Z21 65)⟩,⟨(R u6 Z1067 6),Z4158,(R u6 Z1067 6),(R u6 Z1067 6)⟩,Z2064,Z2753⟩,⟨⟨(R u7 (R u6 Z316 6) 7),Z3864,(R u7 (R u6 Z316 6) 7),(R u7 (R u6 Z316 6) 7)⟩,(R (R u27 Z1346 27) u59 59),(R u106 (R u100 Z2263 100) 106),Z2846⟩,⟨⟨Z567,Z3960,Z567,Z567⟩,(R u32 (R u27 Z1541 27) 32),Z2393,(R Z3184 u64 64)⟩,⟨⟨(R u32 Z751 32),(R Z4040 u84 84),(R u32 Z751 32),(R u32 Z751 32)⟩,Z1852,(R u121 Z2528 121),Z3385⟩⟩,⟨⟨⟨(R u70 (R u65 Z66 65) 70),Z3725,(R u70 (R u65 Z66 65) 70),(R u70 (R u65 Z66 65) 70)⟩,(R u7 Z1122 7),(R u106 Z2150 106),Z2782⟩,⟨⟨(R u65 Z396 65),Z3886,(R u65 Z396 65),(R u65 Z396 65)⟩,(R u32 Z1388 32),(R Z2302 u61 61),Z2899⟩,⟨⟨Z619,Z3976,Z619,Z619⟩,(R u32 Z1590 32),Z2419,Z3246⟩,⟨⟨(R u1 Z811 1),Z4060,(R u1 Z811 1),(R u1 Z811 1)⟩,(R u6 Z1909 6),Z2594,Z3443⟩⟩,⟨⟨⟨(R u6 Z262 6),Z3771,(R u6 Z262 6),(R u6 Z262 6)⟩,Z1158,(R Z2191 u59 59),Z2802⟩,⟨⟨(R u106 Z466 106),Z3920,(R u106 Z466 106),(R u106 Z466 106)⟩,(R Z1453 u61 61),Z2339,(R u121 Z2942 121)⟩,⟨⟨(R u70 Z661 70),Z4000,(R u70 Z661 70),(R u70 Z661 70)⟩,(R u65 Z1681 65),(R Z2456 u64 64),Z3301⟩,⟨⟨(R u27 Z916 27),Z4126,(R u27 Z916 27),(R u27 Z916 27)⟩,Z1952,(R u52 Z2649 52),Z3509⟩⟩,⟨⟨⟨(R u7 Z294 7),Z3827,(R u7 Z294 7),(R u7 Z294 7)⟩,(R u57 (R u27 Z1232 27) 57),Z2233,Z2821⟩,⟨⟨Z527,Z3936,Z527,Z527⟩,Z1491,(R u106 Z2368 106),(R (R Z3075 u59 59) u64 64)⟩,⟨⟨(R u7 Z706 7),Z4016,(R u7 Z706 7),(R u7 Z706 7)⟩,(R u100 Z1774 100),Z2488,Z3327⟩,⟨⟨(R Z1025 u5 5),Z4142,(R Z1025 u5 5),(R Z1025 u5 5)⟩,(R u71 Z1999 71),Z2716,Z3575⟩⟩⟩,⟨⟨⟨⟨(R u65 Z26 65),Z3686,(R u65 Z26 65),(R u65 Z26 65)⟩,⟨(R u6 Z1074 6),Z4162,(R u6 Z1074 6),(R u6 Z1074 6)⟩,(R u57 Z2081 57),Z2759⟩,⟨⟨(R u71 (R u70 Z342 70) 71),Z3874,(R u71 (R u70 Z342 70) 71),(R u71 (R u70 Z342 70) 71)⟩,(R u32 (R u27 Z1376 27) 32),(R u100 Z2267 100),Z2855⟩,⟨⟨Z579,Z3964,Z579,Z579⟩,(R u27 Z1546 27),Z2398,(R (R (R Z3207 u94 94) u122 122) u125 125)⟩,⟨⟨Z761,(R Z4044 u84 84),Z761,Z761⟩,Z1864,Z2537,Z3412⟩⟩,⟨⟨⟨(R u7 (R u1 Z99 1) 7),Z3737,(R u7 (R u1 Z99 1) 7),(R u7 (R u1 Z99 1) 7)⟩,(R u7 Z1129 7),(R u106 Z2161 106),Z2786⟩,⟨⟨(R Z417 u89 89),Z3900,(R Z417 u89 89),(R Z417 u89 89)⟩,(R u32 Z1392 32),Z2311,(R Z2908 u116 116)⟩,⟨⟨(R Z628 u69 69),Z3980,(R Z628 u69 69),(R Z628 u69 69)⟩,(R (R u32 Z1611 32) u64 64),Z2424,Z3257⟩,⟨⟨Z847,Z4081,Z847,Z847⟩,(R u6 Z1923 6),Z2606,Z3467⟩⟩,⟨⟨⟨(R u70 Z273 70),Z3789,(R u70 Z273 70),(R u70 Z273 70)⟩,(R u32 Z1174 32),(R Z2196 u59 59),Z2806⟩,⟨⟨(R u27 Z480 27),Z3924,(R u27 Z480 27),(R u27 Z480 27)⟩,(R (R (R Z1477 u89 89) u94 94) u125 125),(R Z2354 u42 42),(R u57 Z2950 57)⟩,⟨⟨(R u70 Z674 70),Z4004,(R u70 Z674 70),(R u70 Z674 70)⟩,Z1693,(R Z2461 u64 64),Z3311⟩,⟨⟨(R (R Z949 u84 84) u91 91),Z4130,(R (R Z949 u84 84) u91 91),(R (R Z949 u84 84) u91 91)⟩,(R u7 Z1968 7),(R u52 Z2656 52),Z3522⟩⟩,⟨⟨⟨(R u7 (R Z298 u5 5) 7),Z3832,(R u7 (R Z298 u5 5) 7),(R u7 (R Z298 u5 5) 7)⟩,Z1291,(R u106 Z2250 106),Z2831⟩,⟨⟨Z534,Z3940,Z534,Z534⟩,(R u32 Z1496 32),(R u106 Z2374 106),(R (R Z3100 u116 116) u122 122)⟩,⟨⟨(R u71 Z720 71),Z4024,(R u71 Z720 71),(R u71 Z720 71)⟩,(R u100 Z1780 100),(R u57 Z2497 57),Z3337⟩,⟨⟨Z1035,Z4146,Z1035,Z1035⟩,(R u71 Z2004 71),Z2729,Z3589⟩⟩⟩,⟨⟨⟨⟨(R u65 Z33 65),Z3696,(R u65 Z33 65),(R u65 Z33 65)⟩,⟨(R u70 Z1093 70),Z4166,(R u70 Z1093 70),(R u70 Z1093 70)⟩,(R u121 (R u106 Z2096 106) 121),Z2764⟩,⟨⟨Z368,Z3878,Z368,Z368⟩,(R u32 (R u27 Z1380 27) 32),Z2280,Z2859⟩,⟨⟨Z596,Z3968,Z596,Z596⟩,(R u27 Z1552 27),Z2410,Z3231⟩,⟨⟨(R Z790 u96 96),Z4049,(R Z790 u96 96),(R Z790 u96 96)⟩,Z1881,(R u52 Z2554 52),Z3425⟩⟩,⟨⟨⟨(R u71 (R u65 Z125 65) 71),Z3749,(R u71 (R u65 Z125 65) 71),(R u71 (R u65 Z125 65) 71)⟩,(R u71 Z1144 71),(R (R u106 Z2167 106) u122 122),Z2791⟩,⟨⟨(R Z443 u42 42),Z3904,(R Z443 u42 42),(R Z443 u42 42)⟩,Z1417,(R Z2326 u125 125),(R u57 Z2916 57)⟩,⟨⟨(R u6 Z638 6),Z3984,(R u6 Z638 6),(R u6 Z638 6)⟩,(R u1 Z1647 1),Z2432,(R Z3261 u125 125)⟩,⟨⟨Z863,Z4085,Z863,Z863⟩,(R u70 Z1940 70),Z2632,Z3473⟩⟩,⟨⟨⟨(R u70 Z277 70),Z3806,(R u70 Z277 70),(R u70 Z277 70)⟩,Z1193,Z2218,Z2810⟩,⟨⟨Z496,Z3928,Z496,Z496⟩,(R u32 Z1482 32),Z2359,(R u121 Z3026 121)⟩,⟨⟨(R u7 Z688 7),Z4008,(R u7 Z688 7),(R u7 Z688 7)⟩,(R u106 (R u100 Z1733 100) 106),Z2469,(R Z3315 u96 96)⟩,⟨⟨(R u52 Z958 52),Z4134,(R u52 Z958 52),(R u52 Z958 52)⟩,(R u7 Z1977 7),(R u52 Z2665 52),Z3547⟩⟩,⟨⟨⟨(R u71 Z308 71),Z3840,(R u71 Z308 71),(R u71 Z308 71)⟩,Z1295,(R u100 Z2254 100),Z2836⟩,⟨⟨Z548,Z3944,Z548,Z548⟩,Z1506,Z2384,Z3158⟩,⟨⟨(R u71 Z727 71),Z4028,(R u71 Z727 71),(R u71 Z727 71)⟩,(R u100 Z1830 100),(R u57 Z2505 57),Z3372⟩,⟨⟨Z1043,Z4150,Z1043,Z1043⟩,Z2025,Z2738,Z3596⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z15 1),Z3616,(R u1 Z15 1),(R u1 Z15 1)⟩,⟨Z1057,Z4155,Z1057,Z1057⟩,(R u100 Z2049 100),(R Z2750 u125 125)⟩,⟨⟨(R u71 Z313 71),Z3860,(R u71 Z313 71),(R u71 Z313 71)⟩,(R u27 Z1339 27),(R u106 (R u100 Z2260 100) 106),Z2841⟩,⟨⟨Z555,Z3951,Z555,Z555⟩,(R u32 Z1538 32),Z2389,(R (R Z3181 u61 61) u64 64)⟩,⟨⟨(R u32 Z745 32),(R Z4034 u84 84),(R u32 Z745 32),(R u32 Z745 32)⟩,(R (R u100 Z1849 100) u116 116),(R u121 Z2522 121),Z3380⟩⟩,⟨⟨⟨(R u6 (R u1 Z41 1) 6),Z3721,(R u6 (R u1 Z41 1) 6),(R u6 (R u1 Z41 1) 6)⟩,(R u7 Z1116 7),(R u121 Z2106 121),Z2776⟩,⟨⟨(R u1 Z382 1),Z3883,(R u1 Z382 1),(R u1 Z382 1)⟩,(R u27 Z1385 27),(R Z2299 u61 61),Z2887⟩,⟨⟨Z612,Z3973,Z612,Z612⟩,(R (R Z1582 u91 91) u96 96),Z2415,Z3243⟩,⟨⟨(R u1 Z804 1),Z4057,(R u1 Z804 1),(R u1 Z804 1)⟩,Z1895,(R (R (R Z2591 u82 82) u116 116) u122 122),Z3437⟩⟩,⟨⟨⟨(R u6 Z255 6),Z3762,(R u6 Z255 6),(R u6 Z255 6)⟩,(R u71 Z1153 71),Z2177,Z2797⟩,⟨⟨(R u106 Z457 106),Z3911,(R u106 Z457 106),(R u106 Z457 106)⟩,(R Z1450 u61 61),Z2332,(R (R (R u57 Z2929 57) u59 59) u61 61)⟩,⟨⟨(R u6 Z650 6),Z3997,(R u6 Z650 6),(R u6 Z650 6)⟩,(R u65 Z1673 65),Z2439,Z3295⟩,⟨⟨(R u27 Z903 27),Z4123,(R u27 Z903 27),(R u27 Z903 27)⟩,(R u70 Z1949 70),(R Z2645 u116 116),Z3500⟩⟩,⟨⟨⟨(R u7 Z286 7),Z3823,(R u7 Z286 7),(R u7 Z286 7)⟩,(R u57 Z1226 57),Z2223,Z2818⟩,⟨⟨(R Z521 u91 91),Z3933,(R Z521 u91 91),(R Z521 u91 91)⟩,Z1487,Z2365,(R u121 Z3039 121)⟩,⟨⟨(R u7 Z700 7),Z4013,(R u7 Z700 7),(R u7 Z700 7)⟩,Z1763,Z2485,Z3320⟩,⟨⟨Z1013,Z4139,Z1013,Z1013⟩,(R u71 Z1993 71),Z2710,Z3570⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),Z3645,(R u65 Z22 65),(R u65 Z22 65)⟩,⟨(R u6 Z1069 6),Z4159,(R u6 Z1069 6),(R u6 Z1069 6)⟩,(R u57 Z2076 57),Z2754⟩,⟨⟨(R u7 (R u6 Z317 6) 7),Z3866,(R u7 (R u6 Z317 6) 7),(R u7 (R u6 Z317 6) 7)⟩,(R (R u27 Z1347 27) u59 59),(R u106 (R u100 Z2264 100) 106),Z2847⟩,⟨⟨Z570,Z3961,Z570,Z570⟩,(R u32 Z1543 32),Z2394,Z3198⟩,⟨⟨Z752,(R Z4041 u84 84),Z752,Z752⟩,Z1854,(R u121 Z2529 121),Z3386⟩⟩,⟨⟨⟨(R u70 (R u65 Z68 65) 70),Z3727,(R u70 (R u65 Z68 65) 70),(R u70 (R u65 Z68 65) 70)⟩,(R u7 Z1124 7),(R u106 Z2154 106),Z2783⟩,⟨⟨(R u65 Z399 65),Z3895,(R u65 Z399 65),(R u65 Z399 65)⟩,Z1389,Z2304,Z2900⟩,⟨⟨Z622,Z3977,Z622,Z622⟩,(R u32 Z1601 32),Z2420,Z3247⟩,⟨⟨(R u65 Z830 65),Z4061,(R u65 Z830 65),(R u65 Z830 65)⟩,(R u6 Z1914 6),(R u52 Z2598 52),Z3445⟩⟩,⟨⟨⟨(R u6 (R Z264 u5 5) 6),Z3775,(R u6 (R Z264 u5 5) 6),(R u6 (R Z264 u5 5) 6)⟩,Z1163,(R Z2193 u59 59),Z2803⟩,⟨⟨Z468,Z3921,Z468,Z468⟩,(R Z1454 u61 61),Z2343,(R (R (R u121 (R Z2945 u89 89) 121) u122 122) u125 125)⟩,⟨⟨(R u70 Z664 70),Z4001,(R u70 Z664 70),(R u70 Z664 70)⟩,(R u65 Z1682 65),(R Z2458 u64 64),Z3302⟩,⟨⟨Z921,Z4127,Z921,Z921⟩,Z1958,(R u52 Z2651 52),Z3517⟩⟩,⟨⟨⟨(R u7 Z295 7),Z3828,(R u7 Z295 7),(R u7 Z295 7)⟩,(R u57 Z1235 57),Z2242,Z2823⟩,⟨⟨Z528,Z3937,Z528,Z528⟩,(R u32 Z1492 32),Z2369,Z3085⟩,⟨⟨Z709,Z4018,Z709,Z709⟩,(R u100 Z1775 100),(R u57 Z2490 57),Z3328⟩,⟨⟨(R Z1027 u5 5),Z4143,(R Z1027 u5 5),(R Z1027 u5 5)⟩,(R u71 Z2000 71),(R Z2721 u61 61),Z3577⟩⟩⟩,⟨⟨⟨⟨(R u65 Z27 65),Z3689,(R u65 Z27 65),(R u65 Z27 65)⟩,⟨(R u6 Z1076 6),Z4163,(R u6 Z1076 6),(R u6 Z1076 6)⟩,(R u57 Z2083 57),Z2760⟩,⟨⟨(R u71 (R u70 Z343 70) 71),Z3875,(R u71 (R u70 Z343 70) 71),(R u71 (R u70 Z343 70) 71)⟩,(R u27 Z1377 27),Z2268,Z2856⟩,⟨⟨Z580,Z3965,Z580,Z580⟩,(R u27 Z1547 27),Z2399,(R (R (R Z3209 u94 94) u122 122) u125 125)⟩,⟨⟨Z778,(R Z4045 u84 84),Z778,Z778⟩,Z1866,Z2541,Z3415⟩⟩,⟨⟨⟨(R u7 (R u1 Z100 1) 7),Z3739,(R u7 (R u1 Z100 1) 7),(R u7 (R u1 Z100 1) 7)⟩,(R u7 Z1130 7),(R (R u106 Z2164 106) u122 122),Z2787⟩,⟨⟨Z421,Z3901,Z421,Z421⟩,(R u32 Z1393 32),Z2317,Z2909⟩,⟨⟨(R Z631 u69 69),(R Z3981 u84 84),(R Z631 u69 69),(R Z631 u69 69)⟩,(R (R u32 Z1612 32) u64 64),Z2425,(R Z3258 u125 125)⟩,⟨⟨Z854,Z4082,Z854,Z854⟩,(R u6 Z1925 6),Z2607,Z3469⟩⟩,⟨⟨⟨(R u70 Z274 70),Z3792,(R u70 Z274 70),(R u70 Z274 70)⟩,(R u32 Z1178 32),Z2201,Z2807⟩,⟨⟨(R u27 Z484 27),Z3925,(R u27 Z484 27),(R u27 Z484 27)⟩,(R (R Z1478 u94 94) u125 125),(R u106 Z2356 106),(R u57 Z2951 57)⟩,⟨⟨(R u70 Z677 70),Z4005,(R u70 Z677 70),(R u70 Z677 70)⟩,(R u106 (R u100 Z1721 100) 106),Z2464,(R Z3312 u96 96)⟩,⟨⟨Z952,Z4131,Z952,Z952⟩,(R u7 Z1971 7),(R u52 Z2658 52),Z3524⟩⟩,⟨⟨⟨(R u71 Z301 71),Z3833,(R u71 Z301 71),(R u71 Z301 71)⟩,Z1292,(R u106 (R u100 Z2251 100) 106),Z2833⟩,⟨⟨Z537,Z3941,Z537,Z537⟩,(R u32 Z1497 32),Z2379,(R Z3101 u122 122)⟩,⟨⟨(R u71 Z721 71),Z4025,(R u71 Z721 71),(R u71 Z721 71)⟩,Z1786,(R u57 Z2499 57),Z3339⟩,⟨⟨Z1037,Z4147,Z1037,Z1037⟩,Z2005,Z2730,Z3591⟩⟩⟩,⟨⟨⟨⟨(R (R u65 Z34 65) u69 69),Z3701,(R (R u65 Z34 65) u69 69),(R (R u65 Z34 65) u69 69)⟩,⟨(R u70 Z1099 70),Z4167,(R u70 Z1099 70),(R u70 Z1099 70)⟩,(R u121 (R u106 Z2098 106) 121),Z2767⟩,⟨⟨(R u1 Z370 1),Z3879,(R u1 Z370 1),(R u1 Z370 1)⟩,(R u32 (R u27 Z1381 27) 32),Z2283,(R u52 Z2860 52)⟩,⟨⟨Z599,Z3969,Z599,Z599⟩,(R u27 Z1553 27),Z2411,(R (R (R Z3232 u59 59) u61 61) u64 64)⟩,⟨⟨Z792,Z4053,Z792,Z792⟩,Z1886,Z2566,Z3427⟩⟩,⟨⟨⟨(R u71 (R u65 Z126 65) 71),Z3756,(R u71 (R u65 Z126 65) 71),(R u71 (R u65 Z126 65) 71)⟩,(R u71 Z1146 71),(R (R u106 Z2168 106) u122 122),Z2792⟩,⟨⟨(R Z446 u42 42),(R Z3905 u84 84),(R Z446 u42 42),(R Z446 u42 42)⟩,(R (R (R Z1422 u84 84) u91 91) u96 96),(R Z2327 u125 125),(R u57 Z2917 57)⟩,⟨⟨(R u6 Z641 6),Z3987,(R u6 Z641 6),(R u6 Z641 6)⟩,(R u1 Z1653 1),Z2433,(R Z3263 u125 125)⟩,⟨⟨Z866,Z4086,Z866,Z866⟩,(R u70 Z1941 70),(R Z2641 u116 116),Z3488⟩⟩,⟨⟨⟨(R u70 Z278 70),Z3810,(R u70 Z278 70),(R u70 Z278 70)⟩,(R (R Z1210 u84 84) u96 96),Z2219,Z2811⟩,⟨⟨Z501,Z3929,Z501,Z501⟩,(R u32 Z1483 32),(R u106 Z2360 106),(R u121 Z3027 121)⟩,⟨⟨(R u7 Z691 7),Z4009,(R u7 Z691 7),(R u7 Z691 7)⟩,(R u106 Z1736 106),Z2475,(R Z3316 u96 96)⟩,⟨⟨(R u52 Z961 52),Z4135,(R u52 Z961 52),(R u52 Z961 52)⟩,(R u7 Z1978 7),Z2700,Z3550⟩⟩,⟨⟨⟨(R u71 Z309 71),Z3841,(R u71 Z309 71),(R u71 Z309 71)⟩,(R (R (R (R Z1317 u82 82) u89 89) u94 94) u122 122),Z2255,Z2837⟩,⟨⟨Z550,(R Z3945 u84 84),Z550,Z550⟩,Z1534,Z2385,Z3176⟩,⟨⟨(R u71 Z729 71),Z4029,(R u71 Z729 71),(R u71 Z729 71)⟩,(R u100 Z1836 100),(R u57 Z2506 57),Z3373⟩,⟨⟨Z1045,Z4151,Z1045,Z1045⟩,(R Z2034 u36 36),Z2739,Z3602⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p2398605 ok2398605)
