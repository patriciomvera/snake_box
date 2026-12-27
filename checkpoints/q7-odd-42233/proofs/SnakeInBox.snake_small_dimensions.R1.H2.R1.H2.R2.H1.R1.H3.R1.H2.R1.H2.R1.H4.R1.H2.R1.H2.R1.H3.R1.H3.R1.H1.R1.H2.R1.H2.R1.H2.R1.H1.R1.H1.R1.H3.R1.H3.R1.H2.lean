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
private def s2398605 : Store4 := (node (node (node (node (node (lf 155655) (lf 8120639513) (lf 59930162520101) (lf 3424613)) (node (lf 663569) (lf 6644392003) (lf 69826572574827) (lf 15704342533)) (node (lf 14832378013) (lf 12470404365078690807826) (lf 1711436585662906428) (lf 10200875032)) (node (lf 4094009381) (lf 68725987057741) (lf 3277089) (lf 126458870415456))) (node (node (lf 565253) (lf 33539064422427) (lf 8121016421) (lf 3359091)) (node (lf 12147925139) (lf 14564335815) (lf 132507192058031) (lf 12483354682)) (node (lf 2214846489) (lf 122060287959238) (lf 141304359002353) (lf 14630469672)) (node (lf 16040468655) (lf 69825498701911) (lf 3244337) (lf 139653412798566))) (node (node (lf 630813) (lf 4094074925) (lf 13355938164705535475786) (lf 3506557)) (node (lf 18143619768341) (lf 7315628109) (lf 958515) (lf 16912449543)) (node (lf 11476983971) (lf 16711885015) (lf 3227907) (lf 131953475846196)) (node (lf 3557187619) (lf 9371954918370892693662) (lf 3277117) (lf 3557187619))) (node (node (lf 385055) (lf 8523341855) (lf 68726792429613) (lf 327685)) (node (lf 50031738724379) (lf 16040714443) (lf 140754200232120) (lf 15033171985)) (node (lf 26940786663433) (lf 51133398212635) (lf 3260687) (lf 125358687682646)) (node (lf 4228177943) (lf 9445746397716005191888) (lf 3539287) (lf 4228177943)))) (node (node (node (lf 9518817198302440767492) (lf 31339638497305) (lf 1876164) (lf 3391851)) (node (lf 1712273) (lf 1613893) (lf 69826572574799) (lf 16644087928)) (node (lf 4228128799) (lf 14765719700) (lf 17249050845) (lf 119856968712216)) (node (lf 15906250925) (lf 15101305051) (lf 3309861) (lf 138553498501216))) (node (node (lf 73735) (lf 11584825526706189451290) (lf 8121016361) (lf 3375481)) (node (lf 6641530511650192507012) (lf 118761216049288) (lf 62129856946225) (lf 14630838362)) (node (lf 6509830169) (lf 1777753) (lf 141304358904033) (lf 15704342568)) (node (lf 16040452263) (lf 69825364451407) (lf 3424565) (lf 139653681234026))) (node (node (lf 1679505) (lf 8389107741) (lf 1941613) (lf 3408255)) (node (lf 48930482233365) (lf 15906480325) (lf 8389599349) (lf 10200743953)) (node (lf 55528357437477) (lf 16711950553) (lf 3514795) (lf 117660227125306)) (node (lf 417811) (lf 53332690051105) (lf 3440961) (lf 417811))) (node (node (lf 1433745) (lf 8523341871) (lf 139104127639781) (lf 12482723845)) (node (lf 10404368998033204142098) (lf 1712209) (lf 2072763) (lf 15435874321)) (node (lf 58827831877675) (lf 12765570287955625000986) (lf 3277077) (lf 136353804124246)) (node (lf 1396149973103722518) (lf 9445746397715736690848) (lf 3440987) (lf 1396149973103722518)))) (node (node (node (lf 1204359) (lf 8120639529) (lf 7449927719) (lf 3342701)) (node (lf 5570256915) (lf 15369609413) (lf 69826438324271) (lf 17046741118)) (node (lf 6375596059) (lf 1761367) (lf 69826438225983) (lf 128653061865496)) (node (lf 7449485359) (lf 16980386013) (lf 3162411) (lf 131956697071716))) (node (node (lf 1122439) (lf 4094124077) (lf 8121098281) (lf 3506553)) (node (lf 47830836387863) (lf 58829979639883) (lf 141303419347153) (lf 15301927012)) (node (lf 1008894837821505680) (lf 66526963769369) (lf 141303956250849) (lf 17046683688)) (node (lf 7583703087) (lf 123710025195735) (lf 3424567) (lf 138555109113976))) (node (node (lf 1679517) (lf 516155) (lf 59930565189709) (lf 3539327)) (node (lf 84628054252200188107194376) (lf 7449747535) (lf 8389566517) (lf 12080021521)) (node (lf 1368103) (lf 16711884953) (lf 3195149) (lf 126456320278586)) (node (lf 93091568025198314593337380) (lf 12986944728738600517664) (lf 3227975) (lf 93091568025198314593337380))) (node (node (lf 1695879) (lf 1441185969646010416) (lf 139104396091597) (lf 14630469637)) (node (lf 1946378261) (lf 16174948559) (lf 1925339) (lf 16107044881)) (node (lf 10994736874783114616866) (lf 14967087323) (lf 3490073) (lf 125358956118106)) (node (lf 3825639465) (lf 6778806339) (lf 3318163) (lf 3825639465)))) (node (node (node (lf 1089541) (lf 12416614552) (lf 130857387475110) (lf 3375473)) (node (lf 29138736029715) (lf 12027736546106338197510) (lf 132507192090855) (lf 1105960)) (node (lf 14966579355) (lf 12617969311018801217558) (lf 1720444884026638398) (lf 139648178307096)) (node (lf 4228243495) (lf 9298167940976811278492) (lf 3309867) (lf 128658296356966))) (node (node (lf 684626317392527492) (lf 33539064504349) (lf 59930565173291) (lf 3375485)) (node (lf 118208171548823) (lf 5436448843) (lf 1153054011731607728) (lf 16107044871)) (node (lf 6644080675) (lf 16711885015) (lf 3162371) (lf 123157382692916)) (node (lf 91882494582086001678942224) (lf 123710025162911) (lf 3359035) (lf 91882494582086001678942224))) (node (node (lf 647185) (lf 516143) (lf 68727060930661) (lf 1187845)) (node (lf 7969714099905612644488) (lf 7449862223) (lf 17181909208) (lf 14362001425)) (node (lf 88859811084653856798556166) (lf 16711884953) (lf 3326221) (lf 138550948364346)) (node (lf 93091568025198314593222676) (lf 141302345490653) (lf 3359063) (lf 93091568025198314593222676))) (node (node (lf 927837191354318982) (lf 1441184869865881632) (lf 9298240007368015970476) (lf 15301640197)) (node (lf 6241361941) (lf 5839151171) (lf 68727329366077) (lf 16912449553)) (node (lf 7315234859) (lf 68725987057755) (lf 3244315) (lf 136354072559706)) (node (lf 466969) (lf 7181459491) (lf 3490145) (lf 466969))))) (node (node (node (node (lf 548871) (lf 3825639465) (lf 107598678076771388835266596) (lf 3424615)) (node (lf 1187977) (lf 13356277955) (lf 62129856929871) (lf 16107044869)) (node (lf 1302559) (lf 14832836805) (lf 1711436585126035516) (lf 98966247473176)) (node (lf 7315234853) (lf 68725987057693) (lf 3293473) (lf 128657893703776))) (node (node (lf 1122437) (lf 11584834534455804051498) (lf 6913040425) (lf 3391859)) (node (lf 10537345173) (lf 114362498449544) (lf 9372026984762365821102) (lf 14362001415)) (node (lf 6509830175) (lf 122060287959190) (lf 141304359002337) (lf 15033172008)) (node (lf 11745452199) (lf 69825498701903) (lf 3309873) (lf 131957099724906))) (node (node (lf 9887797121271134814212) (lf 4094074909) (lf 13355938164705535475754) (lf 3539325)) (node (lf 31337759301653) (lf 13758980293) (lf 811059) (lf 16912539772)) (node (lf 29139809902627) (lf 14564384921) (lf 3326211) (lf 136351522422836)) (node (lf 3557187603) (lf 9371950412022486253726) (lf 3350935) (lf 3557187603))) (node (node (lf 647199) (lf 8523341883) (lf 110016382146554406048989228) (lf 1089576)) (node (lf 50031738740763) (lf 14966972615) (lf 2089213) (lf 15033573472)) (node (lf 3288670247) (lf 52232909905947) (lf 3293455) (lf 126458199326806)) (node (lf 1396149973103820838) (lf 8302034753247350751392) (lf 3178841) (lf 1396149973103820838)))) (node (node (node (lf 1204357) (lf 66524279119913) (lf 15839568068) (lf 3457387)) (node (lf 1812111379) (lf 1614019) (lf 69826572574767) (lf 16912449541)) (node (lf 6375612447) (lf 14497120404) (lf 141304224653533) (lf 123155503644696)) (node (lf 3288719403) (lf 139103322218715) (lf 3162407) (lf 139653010145376))) (node (node (lf 188423) (lf 11584834533905444192282) (lf 8121098341) (lf 3408249)) (node (lf 1237015) (lf 50033081294923) (lf 7583965233) (lf 15033171975)) (node (lf 87046200935750735069642768) (lf 66526963769431) (lf 141304224751857) (lf 16107044904)) (node (lf 16040583343) (lf 69825364451359) (lf 3522869) (lf 136355548954736))) (node (node (lf 1286277) (lf 68723570810925) (lf 62129722712165) (lf 3441023)) (node (lf 48932092846101) (lf 1695823) (lf 8121131109) (lf 10201735192)) (node (lf 55528894308389) (lf 15101272217) (lf 3547567) (lf 119859250413626)) (node (lf 3959840787) (lf 53332555800609) (lf 3522881) (lf 3959840787))) (node (node (lf 1695889) (lf 8523341855) (lf 139104396091621) (lf 12483338298)) (node (lf 837756402579759250) (lf 62128917192783) (lf 2089195) (lf 15436226662)) (node (lf 58827831894059) (lf 12765570287955624935450) (lf 3293461) (lf 138552827412566)) (node (lf 1396149972701069334) (lf 9445746396616225063072) (lf 3178845) (lf 1396149972701069334)))) (node (node (node (lf 1335431) (lf 8120639513) (lf 13208364209366475784230) (lf 3162479)) (node (lf 10134659219) (lf 1630279) (lf 69826438291535) (lf 10200743943)) (node (lf 4228112407) (lf 52232775720983) (lf 210015244632158) (lf 131951596797976)) (node (lf 3154468903) (lf 15101304989) (lf 3195179) (lf 136354743648356))) (node (node (lf 1237127) (lf 4094124061) (lf 1925227) (lf 3539321)) (node (lf 5838675991) (lf 58829979607107) (lf 1153054011731837136) (lf 15435874311)) (node (lf 1335331) (lf 1549291054346977304) (lf 1157564759124410592) (lf 102266661453876)) (node (lf 3288703017) (lf 140202833862875) (lf 3473719) (lf 139654620758136))) (node (node (lf 918828892453732484) (lf 4228341807) (lf 59930565189677) (lf 57349)) (node (lf 88520954929301) (lf 5302214727) (lf 7852564533) (lf 12080783412)) (node (lf 2751782947) (lf 16711950553) (lf 3244301) (lf 128655343566906)) (node (lf 93091568025198314593337364) (lf 12986944728738600452128) (lf 3342663) (lf 93091568025198314593337364))) (node (node (lf 1433759) (lf 1441185969646010400) (lf 139104396091565) (lf 14630821978)) (node (lf 6241361947) (lf 16175079633) (lf 1925307) (lf 16107315312)) (node (lf 1417261) (lf 999920078253801626) (lf 3522841) (lf 126458467762266)) (node (lf 3825639449) (lf 6778806307) (lf 3375457) (lf 3825639449)))) (node (node (node (lf 73733) (lf 16644513972) (lf 15503769766) (lf 3457393)) (node (lf 29139004497941) (lf 15503909063) (lf 140203907735787) (lf 12080021511)) (node (lf 14966579351) (lf 12617996333166656798742) (lf 17249067231) (lf 12080021544)) (node (lf 7449468967) (lf 1826911) (lf 3457325) (lf 131956831289446))) (node (node (lf 237585) (lf 68723570860085) (lf 59930564976683) (lf 3391869)) (node (lf 711652314142883974) (lf 7315497035) (lf 1153054011597390000) (lf 16107233392)) (node (lf 2886000675) (lf 14564384921) (lf 3187075) (lf 125356405981236)) (node (lf 97318457409680) (lf 140202699612375) (lf 3391803) (lf 97318457409680))) (node (node (lf 253959) (lf 516127) (lf 68727060930637) (lf 1089553)) (node (lf 7969822186296669536392) (lf 14027448519) (lf 17181909176) (lf 14362484822)) (node (lf 95668720124038) (lf 1794139) (lf 3162383) (lf 139650460008506)) (node (lf 1507509) (lf 123710025179345) (lf 3424599) (lf 1507509))) (node (node (lf 139273) (lf 5033730115) (lf 9298226494919463764140) (lf 15301910628)) (node (lf 6241624093) (lf 5839151123) (lf 68726792364093) (lf 16912621692)) (node (lf 3288703013) (lf 53332555816989) (lf 3277083) (lf 138553095848026)) (node (lf 991289) (lf 106993846205060452603936802) (lf 3514795) (lf 991289))))) (node (node (node (node (lf 286739) (lf 3825639449) (lf 15839568068) (lf 3457383)) (node (lf 1319057) (lf 13624713411) (lf 62129856929839) (lf 16107217008)) (node (lf 2214846491) (lf 14832672917) (lf 14020088509751603462204) (lf 102264782405656)) (node (lf 7315365933) (lf 12839366271999406604316) (lf 3178789) (lf 131956428636256))) (node (node (lf 1220741) (lf 11584834534455804051482) (lf 8121098343) (lf 3424627)) (node (lf 12147957909) (lf 118760544960648) (lf 1974385) (lf 14362402902)) (node (lf 2214830105) (lf 118761685827734) (lf 141304358969585) (lf 15301640232)) (node (lf 16040452267) (lf 69825498701855) (lf 3375413) (lf 136355146301546))) (node (node (lf 1286289) (lf 8389107765) (lf 13355938164155175485482) (lf 3359103)) (node (lf 48930482233367) (lf 14027432133) (lf 679987) (lf 17046683655)) (node (lf 55528894275619) (lf 136903762043033) (lf 3416479) (lf 138550545711156)) (node (lf 483379) (lf 1843297) (lf 3375425) (lf 483379))) (node (node (lf 9961593105864873607174) (lf 69823216705583) (lf 132507057873125) (lf 12080021509)) (node (lf 50031738707987) (lf 16040714439) (lf 2072811) (lf 15301640209)) (node (lf 3288670245) (lf 50033349713947) (lf 3178773) (lf 128657222615126)) (node (lf 1396149973103820822) (lf 9445746397716005191840) (lf 3359067) (lf 1396149973103820822)))) (node (node (node (lf 1335429) (lf 66524279119897) (lf 15839568068) (lf 3178861)) (node (lf 5570207763) (lf 1679557) (lf 69826438324327) (lf 16912523388)) (node (lf 2080595991) (lf 14765555860) (lf 140754468831452) (lf 125354526933016)) (node (lf 3288719399) (lf 16980353243) (lf 3375401) (lf 126459138850916))) (node (node (lf 319495) (lf 104466155389082) (lf 7584129065) (lf 3424633)) (node (lf 1677910035) (lf 58829979623499) (lf 13577312605488510795824) (lf 15033491552)) (node (lf 123705863938201) (lf 53332287348761) (lf 141304224751841) (lf 16643981352)) (node (lf 1450033) (lf 69825364418639) (lf 3359031) (lf 138554572243056))) (node (node (lf 1679493) (lf 68723570810909) (lf 68727060930667) (lf 3473791)) (node (lf 84628054252200188107210772) (lf 5436465227) (lf 8121131061) (lf 327697)) (node (lf 55528894341157) (lf 2040025) (lf 3383707) (lf 123157785346106)) (node (lf 1482805) (lf 53332287299617) (lf 3547567) (lf 1482805))) (node (node (lf 1302663) (lf 105015844126878) (lf 132507057823949) (lf 14362001413)) (node (lf 1286173) (lf 62128917192781) (lf 2089179) (lf 15704342545)) (node (lf 58827831861283) (lf 12765561280206010400794) (lf 3375385) (lf 139652339056726)) (node (lf 1515577) (lf 6913040483) (lf 3277149) (lf 1515577)))) (node (node (node (lf 1597575) (lf 66524279021593) (lf 15973802182) (lf 3285391)) (node (lf 10403094675) (lf 56630687883331) (lf 69826438291503) (lf 10201653272)) (node (lf 10805829783) (lf 12617996333166656897094) (lf 210015244632126) (lf 136349643374616)) (node (lf 4228243499) (lf 16980353229) (lf 3244331) (lf 138553766936676))) (node (node (lf 1368199) (lf 8389107771) (lf 61030211084363) (lf 3187075)) (node (lf 5838659603) (lf 981897982156300482) (lf 1153054011731837104) (lf 15436144742)) (node (lf 2617548835) (lf 15101272279) (lf 1157564759124345056) (lf 117659824472116)) (node (lf 7583703085) (lf 123710025162959) (lf 3506487) (lf 139654889193596))) (node (node (lf 253969) (lf 4228341791) (lf 68726792478797) (lf 1105925)) (node (lf 84122774184073) (lf 7449731147) (lf 2039929) (lf 12482723857)) (node (lf 3154452519) (lf 15101272217) (lf 3260685) (lf 131953878499386)) (node (lf 93091568007182266614972436) (lf 12986944728738332016672) (lf 3211601) (lf 93091568007182266614972436))) (node (node (lf 1695903) (lf 1441185969645944864) (lf 139104127590605) (lf 15033171973)) (node (lf 4093911069) (lf 8855446076609906966672) (lf 1794235) (lf 16643981329)) (node (lf 3288703019) (lf 1810525) (lf 3162395) (lf 128657491050586)) (node (lf 8120639541) (lf 7181492323) (lf 3408225) (lf 8120639541)))) (node (node (node (lf 172037) (lf 16644513944) (lf 130857387475110) (lf 3482023)) (node (lf 10182728842672787832836) (lf 127008023109831) (lf 140203907735783) (lf 12080701492)) (node (lf 14966841503) (lf 12617996332616565440534) (lf 1153061708313116862) (lf 12482723880)) (node (lf 7449600047) (lf 53332690034775) (lf 3178801) (lf 136354877866086))) (node (node (lf 368657) (lf 68723570860077) (lf 61030076801099) (lf 3416479)) (node (lf 963857191810515078) (lf 7315529805) (lf 958563) (lf 16643981319)) (node (lf 3422871587) (lf 15101272279) (lf 3195139) (lf 126455917625396)) (node (lf 434227) (lf 8265145767599913156766) (lf 3440955) (lf 434227))) (node (node (lf 385031) (lf 1040447) (lf 68727060930605) (lf 10200743941)) (node (lf 7969822190145161560200) (lf 14966989007) (lf 140754200232120) (lf 14630469649)) (node (lf 26940786663461) (lf 52233044189211) (lf 3211535) (lf 119861129461846)) (node (lf 12349513876) (lf 141302345490641) (lf 3473751) (lf 12349513876))) (node (node (lf 270353) (lf 5033746499) (lf 1957999) (lf 15435874309)) (node (lf 10537361557) (lf 6107586627) (lf 1711436585663037532) (lf 17046683665)) (node (lf 4094042157) (lf 68725718605901) (lf 3178785) (lf 139652607492186)) (node (lf 3825541145) (lf 1876069) (lf 3260771) (lf 3825541145))))) (node (node (node (node (lf 548883) (lf 8120639541) (lf 1933541) (lf 3539303)) (node (lf 1450129) (lf 13624729795) (lf 69826572574823) (lf 16643981317)) (node (lf 2214846487) (lf 14765719748) (lf 17249050861) (lf 117657945423896)) (node (lf 90673421238059478307651620) (lf 12839492372788972978204) (lf 3227941) (lf 136354475212896))) (node (node (lf 1613957) (lf 11584834534455803985946) (lf 7584145449) (lf 3252619)) (node (lf 12147990677) (lf 118761216065672) (lf 7584211053) (lf 14630469639)) (node (lf 6509830173) (lf 999917878962077846) (lf 141304358969569) (lf 15435874344)) (node (lf 12819226791) (lf 69825364451415) (lf 3391797) (lf 138554169589866))) (node (node (lf 1417361) (lf 8389107757) (lf 1071986469458493610) (lf 3383707)) (node (lf 48932092846103) (lf 15906513101) (lf 1666395640378834994) (lf 17046757502)) (node (lf 29140078370853) (lf 1843417) (lf 3449251) (lf 139650057355316)) (node (lf 417827) (lf 53332690051161) (lf 3408193) (lf 417827))) (node (node (lf 1302673) (lf 69823216705567) (lf 139104396091627) (lf 12080685108)) (node (lf 10404224882845128286226) (lf 16040845519) (lf 2072795) (lf 15302008932)) (node (lf 89462576903014139050622984) (lf 12765570287955625001034) (lf 3227925) (lf 131955757547606)) (node (lf 1396146674166186006) (lf 9445746397716005126304) (lf 3391835) (lf 1396146674166186006)))) (node (node (node (lf 1597573) (lf 3825541145) (lf 1892455) (lf 3309933)) (node (lf 1812127763) (lf 1876165) (lf 69826438324303) (lf 17046683653)) (node (lf 4228112411) (lf 120960776175764) (lf 2089087) (lf 126454038577176)) (node (lf 4228259887) (lf 15101305037) (lf 3408169) (lf 128658162139236))) (node (node (lf 581639) (lf 4094124085) (lf 8120999977) (lf 3449251)) (node (lf 2080579607) (lf 58829174300739) (lf 141303419363537) (lf 15301640199)) (node (lf 725166411895472272) (lf 66526426882073) (lf 141304224686305) (lf 16912449576)) (node (lf 3288719401) (lf 69825364418591) (lf 3408183) (lf 139654083887216))) (node (node (lf 1417373) (lf 95509714816837451367415836) (lf 68726792478821) (lf 3506559)) (node (lf 84628054252200188107210760) (lf 6376005711) (lf 8389566565) (lf 1187880)) (node (lf 88255274378863047984037892) (lf 1777817) (lf 3178765) (lf 125356808634426)) (node (lf 93089501971846011145191444) (lf 12986944728738600517712) (lf 3211591) (lf 93089501971846011145191444))) (node (node (lf 1433735) (lf 4094042145) (lf 132507057823917) (lf 14362386518)) (node (lf 2214830107) (lf 12396716465226540220432) (lf 2089147) (lf 15704662122)) (node (lf 10994520702001000833058) (lf 12765570287405265141786) (lf 3424537) (lf 123159932829786)) (node (lf 466997) (lf 7181475939) (lf 3342685) (lf 466997)))) (node (node (node (lf 873787397950718084) (lf 136901614280857) (lf 15973802150) (lf 3309935)) (node (lf 1220629) (lf 56630687948871) (lf 110620845065368920025317422) (lf 327687)) (node (lf 14966595743) (lf 12617996333166656897046) (lf 210015244501054) (lf 138548666662936)) (node (lf 7449468971) (lf 16980353181) (lf 3260715) (lf 139653278580836))) (node (node (lf 1630343) (lf 33539064504365) (lf 61030211084331) (lf 3219847)) (node (lf 5838725143) (lf 1053955576194228418) (lf 1085498367919390896) (lf 15704342535)) (node (lf 2885984291) (lf 1777879) (lf 1157564758855909600) (lf 119858847760436)) (node (lf 7583703081) (lf 140202833862871) (lf 3522871) (lf 7583703081))) (node (node (lf 385041) (lf 8523341883) (lf 68726792478765) (lf 1089543)) (node (lf 101715094446217) (lf 7449731143) (lf 1693419988130136120) (lf 12483436602)) (node (lf 6912548903) (lf 136904298930329) (lf 3293453) (lf 136351925076026)) (node (lf 93091568025196665124454420) (lf 12986944727638820388896) (lf 3227987) (lf 93091568025196665124454420))) (node (node (lf 1695919) (lf 1441185969377509408) (lf 139104127590573) (lf 15033475168)) (node (lf 6241394717) (lf 6107619411) (lf 2072701) (lf 16644186232)) (node (lf 3020251173) (lf 53332555817037) (lf 3195163) (lf 131956025983066)) (node (lf 466985) (lf 7181459523) (lf 3440993) (lf 466985)))) (node (node (node (lf 303109) (lf 1531963) (lf 7584145509) (lf 3539313)) (node (lf 10182836931262867980292) (lf 8486466157489704943750) (lf 132507192058063) (lf 12482723847)) (node (lf 1318945) (lf 122609976533143) (lf 141304359002361) (lf 14362001448)) (node (lf 11879702695) (lf 69825498701915) (lf 3211569) (lf 138553901154406))) (node (node (lf 630801) (lf 68723570860061) (lf 61030076801067) (lf 3441021)) (node (lf 1253401) (lf 6241755205) (lf 958547) (lf 16644104312)) (node (lf 6644129827) (lf 136904298930391) (lf 3219847) (lf 128654940913716)) (node (lf 3959857203) (lf 9371954918371161129118) (lf 3522875) (lf 3959857203))) (node (node (lf 647175) (lf 8523341871) (lf 68726792429645) (lf 10201636888)) (node (lf 1269787) (lf 13893198023) (lf 16711876792) (lf 14630920282)) (node (lf 2751782949) (lf 51133398278171) (lf 3244303) (lf 123159664394326)) (node (lf 1482900) (lf 141302345474257) (lf 3490135) (lf 1482900))) (node (node (lf 401425) (lf 6644359235) (lf 62129856929895) (lf 15436128358)) (node (lf 10805813397) (lf 6107586579) (lf 1711436585663037500) (lf 17046839422)) (node (lf 7315267629) (lf 68725718605853) (lf 3211553) (lf 125359358771296)) (node (lf 8120639529) (lf 7315693667) (lf 3375461) (lf 8120639529))))))
set_option maxRecDepth 524288 in
private def p2398605 : Prog := (q (q (q (q (ReplayFast.packedGroup 6 0x1b3a17cc2f90a71214622784fe8b5b16b4323856c8a7b18dc29e45518aa2019218cc293063106060c0817b04f121060de81e4907b12342c6483b8246096c13b48318136074a415c22f04e51fa610381bf045e1f32290c089010e14843f4454f8a9e010a3e4c62b0a8a18ec3e4453b866a1b6a29cc53b0a71206e21586f28c2f019424b85630be2185a40cc16902da0da41b380e101ca0acc15687d08fdf0a743f7480f894212e2405c0470092022423d84ba9013138c27387b3073e1de2401c49d08292006266820709ad1fce18282a88fdf127c20a47eb899a007c00e81bd1006135a32ec0a503bd1866147830e8bff098c42545a78d02113c33c458d84ba14522a3c151082d12a61a884dc8043085c26d401b803607bc010441189fa0f363fe863880431a1c208866480371a1c00d80210cba07861a884d880371a1c208866503c212fc26984d10cf21a2c295851f0a5a1a0c3478675095219b41d0801f0036198432c825d036e1914325854d0a8e16342e286190bb6109c0b382770cfa05443f78417051e0f3423e8405089212b2254c0ab0cc2109c40541e18d0e104433285ff03c219d429685310a4e1a2c341868f04ba12a2168c54d0c8a212a0f0c4110cca007c00e81bd03aa16942d3854d0a8a19142c785c70cb21a3c330801f0036149434181b702ce078428f82d104e119661d085708bff1a1c33684110cca02ac00f801d0cc206f40ea85a50b4e16a42a685450a8e19142e3863f0bfe19d429685310a4e1a2c341868f048a06dc12e82708bff11bc1cd85710d1e147c1dd868b0ce209140ec457184ba145a2a4c62f0bb5148e32385d889630d4426f441180421f8432e402181660082168c2450d15034611a8224818b0b3c168402180421a1c06280ab0cda148c34580d10822138c34744118962080420840d1840219b400e801b0a921a3c42887f301a11526100866d003a006c12e84d70c5218c42a685490c8a15c440780d08a470804336801d003620bc31885490ae2034409486750a462014347452380360074100882f0c6215242b880d1025219d4336825d101112c609488010ce9104600d801d01a215b42a6864504ba20c428a8151082211f420b867c804302cc01040c784760892010c1f90cda0ce426c866d018a02ac00e801b00421a3c293851f0cea1a2c09480d10ade151c2fb846f07360eec1e883790ce1008612e866d0672031400e801b00421a3c29385250cea1a0c09480d10ade151c2e4882b04ed008633680c5015611bc192839b0042007c00e801b053619f428b86450a9a15b42ff80d1025219d4296853107b21a2c3418307051e19e41f684cf08b2100a062c0b3018a1a1c33680ab0fd60a6c41d867c818b20f433680c7018a02ac258825d0a4519563e08500896312c4291c68f108219f440c86608963202c05f86550cb2006401c86610a1e0ca40ab8523103614d42118679051e0aa4258840c9037206c29886450d0615340db85c504ed21462b885490c62135a427c3a30a3121362358473851e1012238c47108e51f063e085a890970e8428b481d803e0074266881c90930a6c20a41a7834e01e2423c5470bed211642185c685a30b4428948438c7a169a400c4cb100219e2420c329107f0a6c192447388e6014a418c01d003603442b685710a9a15242d686450c62078c28b84c10736135c418483d8652136241dc4290cc120e614784088827123420945238a4614ac34786830fd611bc149829b073619f428b84870c96151c2d8860303c6130c20948378b5a191c2e248358a8e18b22bac6350ae9148e291851f0cea0cc434348338a2e0b6428a483188de1a1a417c4c909ad157603280e90aba15de31b8576905b133426b482b836e1982414c54d0c8a145a254c01f003a09140e785a50b4e16a42a685450a8e19142e3863f0a2a09c425484fe904f08d4280482588ee014a411c63d0c7520863fe85a4903f0ce426f481d837e075240dc5310a2a121c34147f3900a1fca40cc4270d06205e292881586821362409c7cf0b4920461cf8516901f04a433a8517066a20361cd832290171fb433e48098c521534322833506460e6c1db85170d1d201e23e8416900b0edc19a83228b57152c2d548038c5618f42d381d490030cf4264868b0fff0a3c1c883068ffb191c32241d986f214020e7c1cf098207623fdc2230b7315342dc47f985261faa3fbc28f05511fd61a684d88fe704a433a47f18bb618bc32545d18c4e17423f7c3150526106a3f6c29b0fd70cdc19247e9893a12e23ecc7d90b4d1f9e29884d88fcb0a6c20d45978c2a165a3f1c1bf047607423f0c0a5042e0772237c339064503060de86450c9615342a385a50b8a16c40e98273018207920b7c18b02dd0b262048407059211bc02941ab85ca06aa221c3ef0896110a3efc3ef089e11020d5c1ab00f11f7626887c88fb711fc3c047d98c7a18aa302c61d0c091f163e280088faf02cc0f247d582ae078a1cac39500a51f4e2a285a703a515462ae853f808614fc2a845398a7200223e8c009008614e431a854e8f9f191c2d647cd899a07423e5c2630a291f2612284fe8f8f0a6c19047c580ca14f431b855c8f87157403247c18a8e18fa3dfc1fb09ad1ef619487bb851e0c1a3dcc7b90f261e7420f87aa8f731ee43c684250f211ee6210842b0f351ede3b0832b0efd) (ReplayFast.packedGroup 6 0x1a34311461d8cee188230ac6890c3917f634886148be3199c2fe45e78cbe17c22f2c67f0bcd175e33d85e48b9b198c2eb45c38cd6173203cc6730b8500c601180308073008c01c4015802a01e2009c01300f100460088078802f1aec00b46258d4a005a311c6c3002d188635680168c3b1afc00b46158d8e005a2fec69d002d17c634a80168bcf1ad400b45e58d62005a2ebc699002d173635080168b871aa400b406f80de005a036c06d002d00de01b8016806b00d400b40318062005a038c071002d00ce01980168087170c02140098b860022032c5f100c9160e2f885828ad717c42b543fb8c2a0fea2aac6150aa9150e30a85428603189c18045418c4e15022c3c6270b0d159e31385668b2718dc2c945918c6a16422c5c6350b15131e31784c68b7f18f431145bb8c7a179a2cdc63d0b75156632385588ae7191c2f245638b9a16fa2b0c5cd0ae5061e30e8186898f189426345598c42131a1fdc5fd07f50c062eb8300830f166c0c340658ac601922aac56100c9010e2ac80428aa7154c02145438aaa010a004c543001115062a08008818307cc060409b89a2026a428c4d1113d104e267885087eb0fd420944bb89a212ea3f5c1f50fd520061958800911707ec41747e389a21f8a0dcc07f037104ae03e812a813b007404e409f803a027a0a7c01f029d05660168158853300bc14c42ef81020bba14fc037053d0bd604482f48153009405441bb810e06ea097c085025d00e6018803882df05d40b741ab806e06aa05dc0330175056e01a815a817b00cc05e4131810a04c2423c2c3108d1076446888a863307a40f28151098a0c6420e48a782520814139460b8c3a182a450c8a109ad229641a84d6914707442d4c62f0b51182631e8608914318ec315455b8ab6019244fc383049b0934280489d833a066c0f1426b84d60e9428b409b813609340e9489b81f2074a2abc0430be2155a44cc3a705ee0c5244bc44d09fd14f629e8008912b1314432489386f213f231dc63d0c7613fa448c63f0bee0e0c28080f507a1223e1d78516872f1c8c3c2878b0e9a06dc12b8270872b0e5c1ca488d89da13d43ad488b8efa13bc3a5487f846a1d4a43dc1f7038a09440f146238c46131a0d3c035034d21e60128027061521de19c83088ab718d42ad4847850a0ada416c025004e0c32309c6350c25206e0df81d08fe706f43eb46d78a4a1362322c44f09f917ee1a688888bf317e42fd864f0ae1180631786008adf18bc2b745db89ea1b5a2ecc1bd0fee07bc2af45b7866e1f1a2afc63f0a4316c40f241dd81420772181c5cd0b6d020e1c480458abe1b9c2ec86f710360c0c1db8645008a1f1c36d40458bb21bdc02283910dc60cac36f839d05ee19141818089010621e4290847d0dfe144c325862f0bb60c5414982a68c8b176437b855f108d17662ec830309b11766022855f0dce14ac379882d008a0e4437186df0a3e1bfc1cf83030112021404182f70cb2192c31785db0bb20a4c18e831501560cb436587f301b117660448083054d01161db808906060214022804907320fa42af86df06ea176432286f68bb31b9c29885d90de620b636d841f10ed19161db808906060214022804907320fa436f86fb0abe1b9c267808306ea21ec2158421060a1bcc37582a70a520a4c14d86ff0db60e9c17b864509fa18fc31785db062a0c7419780ab01b21b2a322c089010e112422784b709321bba2ecc6fb0dce133c29885270de61bfc22c83a709fa18e432386450a2e176412b86ef09e61b5a405c63d0c761fde12284d10a01186e30e861a8c5b147c26c455f8606222228dc0b303f2219412e85b503c9126e2af806486070d1c36f834f0d960c0c371832906ea0cdc36d82f7073a126c31785f710e5126e04480830bb60c5414982a287b3083441643bd8bf617e21dbc3d90a360edc1ec849b0dee01ac03384d9069213b41de45f3825221942f983d08a8b112420344bb8476140224dc7f70c761514315862d0df6132424d86f3085612ec37347f78c5a1bec26483d906ea209c27786d689370f6428d849a89770224041828f05520ca41a784d704261b2a24dc37507b218b404480870fea1bdc25c849b0df607ec2648089010e020c25d880b089213f431d85450c5620bc19487f68be7148c2f9462d876e01ac033838d07220ef21ecc3b700d6019c1e0838907850ede1ec83b70c5a1bec37f839b06ea205437b833710fe1bcc21588890dcd21fe2648089010e21fa444c08901061fda443c5010296221632185ab03a10f661db806b00ce0f641b8c371077d21de43b86ea91070224041842f05520a3c3734881879a140243fc4bb0972112423e84fd10fb0f34289487b8112020c154462d80d6019c1c68391077d0eee0de81d0876f011402483b70776138c1cc421d866218b210dc21b014a087243cc089010e12e428584b690ef0224041887585360d04153487382520f42438c25d0ae221be0f186038c9616c631785b08bbf18bc30145b58bbe17ec2da48478dd61084373462d842604a426b83d1108e18b2436c25d03d121ae23e84b690d3204c0f245d98902144a2a6c54d0bb22192433c8590de52196059831690c7084c26b862910c31534322857090bf084c26b485d84ae204242dc6510b9709cc2a5c54b0b95216621686ce90af078c0ae827090ab0d34429c6f7085e)) (q (ReplayFast.packedGroup 6 0x10bc37287bd105e18ac42188f783a6025c47ac28f061923ce0df823703a6150c045857b01d11f6620687d909ad23c60df823b032e088c2de85630b52190c32384ff0a8a1dfa3fdc23702f21fec2d248d585ae0c52062c3a30189013602688d509ce1d12477c73f09021d02476c3f307e214f246ac04d11aa23ae273878891d31e142408782907f169442187fd10961dac1a2880d8b5e19240f28517015620321a1c343107d239e0cb8550818b03141e748e58f2212043c74237846e051c40d48e387ee131a470c22f024609ca46dc0b30e01235602688d509ce236c3da4035802a004401a48df83a603c411248db8e5e1ec41ad88da91bb119420348db8416095c45f884b0a2e1dac1cd88d9885216dc3cf48cb837e095c11788ca91ab01341ad84e70f6a23541d088150ed5235639781f10cfe22fe328854b0c92166c32585a9037e095c11788be919b065c2ae48cb83a6089413888a704e6022c07781af013a159c24d48b9811622e2462c4990829230e2b18650881b082c0df88cc81ab0d1426c404d809a035420687230efe20542178786917b0e6c055846e881b0354026840d0e361cec40a88bc91131efc2df87ef85fe1502206c0d5009a103439288150e5a108446b8726881b103406a804d0fde22241cf88150ef122263f7881510421e4a374c6e90d6615423f7c42f0852235c3c6440d81aa013436388150f65035602688cb01aa0e6c20687230f0e05962db8164881b03541cd88cb009a10341cf87210ef216dc2148772881b03541cd88cb009a1ecc39885b708191efe1fb82fd0b7d0356465804d01aa1ecc39888d7081b10a43d040d5919603543c488c30e450596214878081ab232c02680d50e8a1cbc3d888c508621eb42db87ed0fde235206ac1650e361d0c06a84290e79035633f864b106a1efc19483310e060a3c3f6829b0616035415241658cfe192c32885a9106a152c206872d04ae08bc101827102ca206a206c7bf065221e41478889081911de3f4816504e11036183839508ee103246bc5b70fda212417388d582360efa469c20b09ad234639688c10f55233e0db8270919b08dc0a387cc91972054026462f836e18ba464c01d003e0752026c7f500992316462879e918f152c32848c58cfe098c0f88157118911a62348406918b180c45448c1836e080c13848bf83a60894453827301de022c08288b981d202742b385789003098c0f242d18c92144a0b4c565013901360b488ab009a1e243a287b10ed61cbc45c87b4809b01343a387390e8619cc39a81fb04ae0b4426b404d809a1ecc398840708d610c43d7404d809a1da438f8431051e10143b3404d91560134391872d0cfe192c41a8800809b22ac45f867f0c9620d4461804d11821de2461c7870862215a026c64b106a0134460c20b0656135a026c6510a9601342cd8843037e1a1c35e8257040608bc45381d3044a088c40d827101c2039409b8147035e02742b285910a720fdc0b848bf837e22fc391872d0e420cac17b85bf0c561efa45fc1bf009a16fc17b876f0ef222e6195820b09ae18a43fe867e809b087c3158649009a082c26b84310656215e4268784880b11ac2024169915605a4392873b0f2e061e0df867f0c9619442d485b10a96095c101822f10ae206a0b4c169115622e40c3871b117b10bc3a147b784ce09942a84187830e22ac3db87b30e6218f43ec88008f6f208439681fb0f6e095c168c2d10c51061e455818682d322ac0b488b98eda1c7c410873482d305a43be872110421cda45ac8bf0cfd061e3c588210e4505a645c88b48293052411881b302d2061a45cc2f711721d1c3a288bd04c6212c45fc64b038a131a45ec3ef09ca1cfa45dc0e50fa122e617b81bf11721cc445d85bf0c9219fa45dc6970cc206fc1f883f304ae08bc425864b0c9219442d4859b0a96089445380e101ca1c0429c83510aca137404e81ed03a522e60df82f7117215642d2863c917322e41f7882109ca1ea245cc8210f6922de040807d07a922d63c5872310421ce2459c77f0ec20e743b846df8dbe0054008801300f122c60db86268ba722b4073418788a6061a169c5bf0c91002601782d3053200242e948af8e6e0e7439a482184ae18f44108516915b15dc3e1463d845e18f2455c8ab115a1dbc1d3875e915b0e7c1d0875c91571e2c3b6839d0ef920264048786915307140f142dd85ba0b8c153489f84a208d413847b789ae1edc217888d8e460cac38f42ed85da0bac2a8420181660c6a0ffc20103fe1c023edc78b06f21df2363c7970d8710bc39846bf8522102a026c7570cfe1eca025c04d00960e6441646bb806e00cc19246b582520f4a358c78306f21dd2356c7a9089e1e5a354c7a90f2e08d420946998d321e8c22787908cff098c28b43c180e201b41e0467b8cfe19ea352c7db0f051a8621684310f251a760fb81f90e011a6622684590f1d1a5619683d08d1b1dfc198870c8d131dfc1bc87708d0b02cc384467f8cfe1d7c197870a8c4b189427e84ff04761ce41bc87368cff0cac19887068cf71e1c3b4832d0e2919ce39c873506561d0a335c23b08b2191c3e084fe8c8f052c3f146258c4a13f231ec1bf0406052c0e8463784a207dc1384635869a137a317c129041e09e2313c1c504a207dc0ab81e3106e09c2312c74d06f21d2a00bc685002d188e33786248c43) (ReplayFast.packedGroup 6 0xd6c0fd88be82cb085439187870cfe0e6c4758165115520c6217828f0efd200607083688b0315542c042158cfe085440487b08fb306fc11788a7044a166c2e34593845e0892157c4a50a6d08561d0839b042a1cbc46c876a842b0e7c10a823989ce1c8210ac39b0852139c45585b70ee503460df8239113502be160853e815b164c0b8408f837e08e4418404d84161f62001c04d00061d1c04787390e6e0de405688690c9102b639c885d0e6d023e001804d0e8e1b4434d86650e721c6c1ad82151002192c32485b11046166c304886907020e0c0e2826309ba14fc2a785750b2203440fe81e5115202bc056808f02a60554112822b0a721f0c27d817107ee123c157844081a3071413184dd0e060d4406844dd847a13fc0bc822281a3098c1c183810da219942a7857509ba07140f681e5011e0342400c0030e8e085439c867f0742205439a43a3838a2002113c2570edd0856001804d0e721c6c3a182270c96192441a8823104e0dd41d18703042a1fee19884d687471d0c38d842f116d089e0018743009a1d1c39c87fb044e19fa15ec2bd0aa1089e38d8215066220bc315859b10460d6c368869b0cca0e6c1d283a307421cd446683810706098c28a88d70f8615dc29f823d09fe05e40e5c223044e072c07448d7892a16dc39e48cd8e360854198882f0c5621a641188268ff71d0c39c87030ff6208c434867e916f1cec1a787ba90d30e8439a833b03f60714131880c8ff71c0c3a18739104e19fc1cd83a1078e1cd419d81fb038a098c26b86290f9e079405583228f7b10bc239873a8edf08d4369c12904e517c63698011002a004c2f84003809a000c3b7873103e21cc43ed84bb0c7e16a432388390f2d1dbe001804d0f7a07c4001804d0ede1ef6391872104c604323b7c003037e013411d87bd0ede095c3fd85a50b5616e43fe8643044a145c1ae84ba8ff7095c3fd86470efe189431c87fd0a2e20544554625843e151431247fb8ede06fc11d87870ff612ec45b85a50b7221a23fdc6390ffa145428b842908fa1fec45548b7847606fc0e9809709760dd445b84d706520c2245bc62b0c52166c434c7fd044a0d7428b47fb90921e023dec003009a095c08686710dba23fc3de8779021a1b74353867110a21fec38489050a2e192441180008ff704343fd86390ffa212c06a875c8ff7043400047bd89ae0cac214875d11ae1dca086c379073e12ec1e685168007000c39881f100061cc437e868f0f160d6c0df804d0476094442887bd0b4a16ac3e785b90c86089411184bb09fe05e41c085430af60794047c10d011e03a23dec7bd0f6621440df823b03a61fec31f86390c8616c42dc854b044a229c045809d0aca15d40f2810d01d11fee11d81bf03a6025c25d8375069a0c223dec1bf047610bc3cb87bd0c7e16a441a81d309ae025c19487eb851e0c2a3dec42f0f2e12ec1ba87eb0b5618cc3de84d68fd708ec2178797037e23da001c35b009a000c391825703e2157637086750d5606fc11d85ef0c7e18e42d485b90ffa074c11285150a2e20cc078808b11e204442ae45ef837e08ec25d84ff05821fec2cb80f301f208942dec1d30b5216f22cbc3850a8617b21fdc2c1037e08ec1c285eb0bde17b42ba8043046e05e422b85a5045203a40028007012210a41fd855880070d6c02682570006165c0f681fb0e5a12a410287008fa7004c2e645978cc21b340df823b10a2165c28b864b0c9216a4411859b1036074c25d8225044605dc09b808b0702154c2ab85430b0e16642bd814f01d2104c03081708b2f214434b86cd037e08ec1d283a30b2e18fc31c85a90b721ff40e982250446145404588cc8b2f0e8438f83a3074a214434b86610d9a08ec25d84ff07020f1c2cb84d7102a1cb22cbc1bf0c5618a4421859b0ffa206c11185150306239a001c203000510fe045809c8603004c30a400386b606fc11d88510fd6000431f86390b5216e43fe88c9103608dc0e982250446212c28a85170286022c0cb83a501d215e42bd85670b2e02740b8843f098e0c040018905102a1b62000c851037e08ec25d84ff06ea0e043fd80010a2e192c324864f0b52166c1de88c91036074c11282230286025c1848329116e14fc2ab88f30baa16640308063020a05c42268906800312ec1ba84d5037e08ec1d0801b00021b6419c8877101a025c3e9401b803621a44644001874a08ec27f87fb09760e0442881bf1202150c000802b0af6079407485af0b360892428c1bf047621423f5c35b037e08ec3f5863f0c7216a441a85b90ffa232440d823703a60894111884b0a2a145c0a1808b032e0e9407485790af6159c2cb809d02e210fc26383010006241437a88df86620f623f5c35b037e08ec25d8375070223e43f585170c9619242d485b10b36232411288f3021a07923f5c4bb11be0f1c3f58686920f0bbc1ea48df89760f1c47f890109ae1af2428c8510c7e18e42d485b911bd24161d183a5037e08ec480863f0c7216a42dc87fd03a60894111851512070264466490187460e940df823b097613fc1c087fb0a7e155c3e1860f1202145432586490b52166c4798224920306fc11d8491032e122c11184630b7a16a432347fb837e1fea47fc1bf047618ac31488231086166c3fe84bb10a2089428b8381074a23ca47ec641077a0f4247dc09710ed23e60df823b0dea))) (q (q (ReplayFast.packedGroup 6 0x10bc13387b707520fea0c3c7ab04161bc4341823b037e0f1413181870b4a16ac2dc8643044a12ec1ae85ee830f1eac105823b085e1e440df81d3012e1faa0b2c6390ae60d9a069c5630c8502b607280e1013902a60018165015a1cbc06983490736139c39083a701521c7a069c34903de08bc12b81bf0a2e192c2d481d3012e0bb2056c165037e000c0c386650d821be43d68257045e080c05640a98a5a0e44176846f0152034c1f240a98a5a0e44176846f07ca024c07f80a88fb314b440a46658692160e29684d889170e241844355840619920b2c003078a0594397872d0e5607ec12b83550a2a1204394842b08d21c921aac22f037e192c32486510b5220d42cd854b0fd2074c21584d704460894139813702ee03c408280c9029e04ac2c18588815b02b41aa426584ca122c28a452188ea20921dbc3b70fb111de012802707220c3a1dbc08501120edc1f542ed87220c220b2c00302ca14cc176852104ae11da3ecc08501120fa23e3c54b0f83095c1aa466584ae0d54463851688ef210c2e384768a430bb412b85210a2a19442a58477886211da290c48108621e9431e84690f2502b62e485c70b8a16a42cd87fd046e206c11280ad04450d5611788ce85db0e6c12b82ed0e260d543d5820b085e1e4412b839b037e10a43cd86650ece212414d847d064e145405585210c9519961d386650eed0bb63d584290f360bb4469832f0b6e1d9a176c7ab041618ac31988430a960bb2332c3890f7514de19e87c68a67095c28b864b0ca216a42a58477041610c41764477845e2342176c4770f5505963d884310f59000e0b287470e361ce41768533000619941cd839f07421cdc39a82570a6e0d0428a832105361cf424684f10e7d199612b871b0a6e145a2ffc20f044d14de3248823104e0dd411a864b0b62095c10a873b08261cfc2ff84990a6d17fe211873c8a6f18d420b81ed02a222a2001c2ed09ee14d4001423f870608fc280423d847a117622e84fe8a670bb427b853300050bb60b287470e721c6c00187450a6e14ac3a082ed07360e8439a834106420a6c213873c85db1c6c39c81f704ae145c328854b0e3606dc13b812304e208c4119864d0c3617fc0db86d10d361994216873b08e611240e28871095a055417645ff8e3617fc369c42d0e751aa6107812904ed14de0b285370e8919ce0ab88a88bff1204234873e8a6f05943a1871b0a6e10bc39d453782ca1d0c0fd81650e8e1c6c00187430a6e142c3de45378e861ce41478537021a192c33988a48abb095c3694537851e04342ff873482cb0004398816503e21cc441c87970c8e16ac32184bb0d5213c43ed41658002000c3da81650e6214ac3d781b7045e14dc3cb855d0c791896094809c8a6f1cc429587af036e08bc29b855d9086171c31b4537880e08bc0df87310406074c04b850b11e9059600087310f661ed429b842f109a1e5a086c337060d0006001816500021c8c086855d0f1116062c0812a8abb080c12b823b0c4a0e6c2ae835b115611bc2de80ab0bb1189610182570dc219d428b88210c921dfc41185ef06b618922dec1bf06ea0d7443b8225012e16f21cbc5a903a5043639186e10d5606fc10f852b0f0a095c1178203072e17242e385c50b52166c3fe8237103608941118517015b20cc28a81430222065c047c7c3090202b2000c001011e08ec0b281bf04c604343ec851710960e6c38f846f015607bc0f285d90f9e0f242e282728473208c2d741938f82074a000c08f047605940df8193073e0e9412b823904062144000863f0c7216a42dc81d31172089211cc39f0412000410486430a961dba0c9c257021a21a428b413b86f212ea047c08f0e5e04ec1cf82388277023c12b86970cc2145c32586490ca216a42a582af107e1c840df822f04ae166c11280e501c2088c0f788711036074c0c9813b02ee215a41fc35b0fb307bc45f468b86821f1a047c1bf107e023c360868b0ef60e7c12b822f0406145c32586490ca216a42cd854b1036074c11b8223044a0abc138814301c203940d78856811f0594001852b011e1f6432586490ca216a42a5889b116f095c11788c09137166c0df87770d721a0c12b822f040609cc13881d3103608941118237024e06bc045814310af02742b285910a721efc0b847d98006059429581bf0fb2095c1178203036e145c138839b1156172423785b1015607923ecc85d0eed023e0018165011e19442a582ae811f08242958257037e145c28a8833073e0e9435386dd0eee08bc15787d9091617242aa85a90af6023c0e9809901d120fe0b2835b04ae139c43486f90d8206fc28b884b10660e6c1d2876b067211bc05588570e2e07c40f2880d107e1f3c2cd85c51195215e28b83a51066145437c86c106b606fc104822f055e1f642e485c70b52166c04781d31206088a10ac34d0f750596001816509ee14ca0b2c1650f121c8c3c3842f0862215c3bf416582ca22dc1cf8215113522de10a87b10e5a14dc410884d0f2514de29b800290030dec400456b8f4a0fbc3c942af84ae08bc453421582ca192c41a821511be000c45b8721055e19442a586490b36192c2d481bf03f6095c11787e9044a088c13881d302f60384072818b037202742b585a2916f059432586510a9616a4105825708ef08bc23b421586b6059410a889b8e5a21a610188be842b) (ReplayFast.packedGroup 6 0x224042804507ce138c03580670622139c1e14045871601122f7c3470bdd18760bf82708c2b1754177461190b21b9a169c2f705a606022f7c8830d9d179e0e38153094d1766052830885070a9c14182a885af0e84289831505ae0a622e9c2170071170617e87ee8b7b0dbc1b3810f01e6174a2dcc5b70fda046c05d45ab8a2a20cc09a81910f85010e021861108c5158e3658013002a00442f34561837a07bc0f14237897a08da2afc03303c607940ab80b30e1d155638d873d0e8222c439940338ec619cc3a4400b801600ca290c00b0a4100d6005803480df002c03743c180160f02036c00b00d901c600580708a0b002c35d4037801600da1cac00b072911c600584708593002c16440538016014a25dc3a70a2503661a780d887af029c0ef4319848a14120e7c0b3019906661a984d8831b09040a681ce83030e9c28b413d85ee0e7418b41358212042c28b40cb84e2026e27f804b9046171a011c1990045009609e813503a1008e0c6827080331194205400f8b62152418c400d8a561362005c00b0cce00940ef400b804a008c007800d001607bc0de80190cbe026c0c0869104ba12ec2aa81e50156036408f83d70ca2152c065804b0b850f5e1eb866f03021a4404d86590ced15561eb866f013619dc0c08691043b16c43258658809713a427a804a8303002c007800d043a06020bdc24103a205ec13844bb80320d3c32f421d8032197c0f7800f001a002c128822f10f20ca41a88615099a135c31486330f9e152c454821d04e111de19d830a87b3161c0a743d78032197c19d8878866f202c2e3430d848a09740de81ef0c9619442d485b10a9607440f182cf82ba0af6122827084b306f40f7825b016e079210ec1630cc5032e0f78251105502f624085148137006432f834b10f1009e08a80bc8033006433b802706ea0d1c0654027803219dc007800d0016009c012809b00f20e24186409b81360974348800b001e0034128818189de170a04dc181043a026c348421d803219dc007800d0016157c30a84cd03de15c432580c1106a091426b8621065211da0c0c0190cee003c006800b01361a441d38623066a21e204dc0190cee003c006800b09c618842ec80ab0166201431140198016003400780190c42157c30a84cd097608742aa8079073a188c19b88788033003c006800b0abe185419883d90c66152c31883bd0c56210c4118129099a06f40f7824501361f34453818104b2096c25d81290662196c32b8019043a14141eb82cf0579157e1a688788ab313440c984fe88871204221445d891e156a125c24b08b915560138025071a0c32299c5430b81095612a88e08987122442740f584ee03d4138426984d2227428a44bb86ea20b2253c25d03c511be24c884888b70fc41f9853887f706dc31b43638ab218e214bc33506110a5614a82970f890d763d784270e610a7e17982a685070a0c14f431b85e60faa13fc2f7098d099611a88b0847b09740de855f0fb9050e0f2814304b6156a11bc4c303a1045e08b812e83831b8c00980110c39065e267824b08c213fa0bbc3f3038216fa0a1c1e50332079a019c013002a00ca088c499082d032e0128027061d030e1d4851281530e9c3b04065800602a400d872b04c61a5c33086cd047606fc1e281430e5a030c0cb864904ca145441984810e52032c31f86390b5216e411182250222155403285690b3204fc3f181d7011603c4102809c827f04dc0bb817081971a5c33086cd06ba13c439040c38d2e1984366823b037e145c32586490b521524411859b097613fc11e8223044a0dd4079845b08b2165c2a185570aa60d7c07285690b12131c09f814f0a821f8c0eb827f012e02b443b80c301960c6c38f41438d2e1984366823b037e0f140a1851704ca145441982370c7e18e42d485b904460894088849b0b0e07ec21587cd026e05dc0a742378476129c27f4143847606fc32586490b52208c2cd84bb09fe08f4111822508b6116407985430aae165c2b4858906be131c09f814f0f9a075c10680ac811f10ac392404d8272053a00dc0a900060134047814304ae080c00d4197847606fc411859b097613fc11e835d044a116c07985968037006c11b8196803713540df801a846f19ac11d86e50f82171c411854509fd065e1e281970f8e190a0cbc23b097617bc1d3835d0b7a1a8a0a1c08f04c60d2410186f10d061ae411d81bf078a0fec31f86390b5216e43fe87e303a608dc11182250a2a20cc0a18097011604440cb849b00ca150424585990eee05c41b188e287f71bc4341823b097617bc1d385bd0ecd061e2b085e0811f0d5411d81bf078a1ae434186f104c6145c32586491046166c25d84ff09ba088c112820301e60b042ab860f0aa616a40df86470fc6118c0a184391112165a026c0a9000614cc1a3820304c6013421886f50d7a1a1c11d81bf030e0ea41d5835d0c7e18e42d485b90ffa1f8c11b822304ca14540a1808e86bb0eac1d4823b037e12ec11e835d06fa0dfc112853f0ac61f0c3288264830f0134218823b037e1de40c3863f0b52074c04b848a830f013421886f50d0e0f142f7404d847606fc1e287ab0d721a0c378820b085e061c19488d3009a18ac31488231086166c3fe84bb09fe034416085570c1e118c1fd8223086e14521fdc62b104612ec11d84ff0582210c10580d10b36)) (q (ReplayFast.packedGroup 6 0x1e0c094871091d709443eb464589fa140411a86448c8f082c32348e7802600542eb48e388e21432470c7650f061c4409481ce91ab23543a748df904e1d3246cc34f0bb1070600a81c0840f08bc103827091af1d340df87388bab19fc39942ef832e153a091c5d50f860bbc09183d291ab10bc38e48d380fa01fc13b45c38022170a468c461048e13fa042c6330a9618ac4118249010a1402467c52f0a19182e305864c919b08ec0df8222919704942a848c18712216245fc2c10b2d22ee4238514917309743d9441188221452180c011060122c61228742914b095c42a48a18f5a133c3c843c18a0a0f0244ec245112d226e3d2842f0e512226301856083d7180c0f548838eb61d1c43fc4d1000521ee0ef87ee90f3055c43d486b8a0208d43fb873290d308d4122873290cf140427e887f089a209c3aa47d38eb61f4c3a3486381660e8a42fc7530f4e1e0c39485ff0e2121661a585d890af1d54032874090ab09443ad46f38de61eca429c223021e03a20b8c229044a06540b840338e9209440194851836e1c92426c79709961eca331c79309a61d0a0eec23b045103760de866281b71d943c1884d1095009e06e81dd004e036a427c2570e9d086e10d81da909b095c3a9482d905a14042ed887e908f211c24384810f31211e3cd848d0f4507d60fa873a8aab15543a2483f8e9202cc382482d904e1d3a3e6c7cd0f26133c3d8482b8e56093c3a04825872e192a012c4cd09961cea011c0250045024e43b833901260c92410c4370445006e3ab87b300361cb240ec8ef0e8d00ce019871e8b2706fc2c9480b903a19a2142c847050a01c2403c003100b1b3c4024095812a0dca2c5c58b0e79025604a8308900b1e5426987448fd71fac33f40eb8f4e12343cf4095812a03aa3f9c2450e751fbe3f784c909a21d0a3f7c7b1099a1d123f5c8c70bfd1f8e34c87950f4e112c3d647db8f2e10ac3d740fd885a1e6a00dc01b0e8503ae07e80ea8fa71334001426d80ee01d413640c7837e031a348c6910e451f3626484cb0f291f1e3c7848d0f191f163ca879f08461cba3e0c7b50ed60e843c447b78f020e843b146ff8e621e5c21187a08df71ebc3b383a10f091bde46386e28de71da41d087868c471cac3c8842f0f5517f63a1874108561cea0ecc01303b1161e17b839d06560c5219dc33b0bb1161607088ba88bb1c8c218878481a7034c11242bd848a09ca0ecc011002a17f20ddc49f0942002a0c4c4b9096606240dd417f8b0e154a0bdc0150022004c311415d846a1dbc2e3882303b10566248845c80470914011827109a207440bd815d02b216140a740af848a172431f864b057a09cc3ee87f702fe16ac07b80ae8ddf09c442281d08dd70ce4190411787d6045c1f046e9869a1b5a373c7e10e0d1b8e0db86a88dbf1d84217871e8db70ab42a8461d83b6086c0ef46178a2a20cc30b4185830a18722f3c1f70bcd1b3e26784d10e751b2e365872508521e32365c421085e1c9a2e9c795085e1cba022c0450ba514860228520802701140094011808a004200ac04500290e56022839488e3011423842c9808a0b220d5c0450355014e02280528d7f00dc20c4301808a005418046bb84ba1eba348c1570f0119f612e81e48cef134403246738a622052337c227009614ea2e1c045002a1f4a05dc323012602ea1c7c045071e0e4c02942b5808a004c00880150b850a1e16f82870569162e246873e8b0b162c2c24039808a00e2335c263038a07aa333c3cd0ae10cfe19f832085ab1ff42b985170a260d9c0ce82d50c2d198e0e287328cbf0d8c27e465b8e9e1c7421187508aab1ccc11a85548c8b1d5422c874e8c7b07e4128876e80170114008800a8c23108c20f872a8bf701140098015002218820d4c1a9006b011401a40658a1e0192000c1cd00010e2e0fc838a83e707cc3f9401b8a1e006a2f7c4c911410a56017829480cb073403240018a1e000211ec1ef0479179633e86e884971344125431989a20c62236c46d0d7d05de2698176801309f400445db899e19122a6c48d0a2914ce269863c88f70cd417643e7808a004c00880150bc9069e02281a6806b004c01a4045808a20e437343bb89a209141dbc1ef07750c361bc8826849f1344186418f873e0de41e7415b846a0fea0a0c4d1047613fa044c151100d011602286ff10a6022429288668113214c42a84d8810f14cc127406b84e609e40c781b880d306f40f340678282056a024c8810a2901163678045085e1bda022c0450d9e10b43798047869a0032022c6cf0112021c37d8047008a116422786f300921bba022c0470df6133c367825d00d2019c02286e300d60ecc36f842d0de60edc28a8649104613fc11a85da876f0224043886a80930edc25b40478df60ff4023804908f6133c033806900d601143718449076613c436f43b78932108c37543b386f2104418bc39f0ae1011602285ef0dee14c42fd86110de5021607b82728107134412281bd03a5011602286fb0112021404183e7062e0ecc37f83b706921bdc264834b0d960e6c1948862862f0edc19a86db06921bdc02286fb09920d2c3658089010a020c1f3839b065201a4033806b0dbe0bdc42f854d0c51044e28b8113062d195e0fd81e8816302c41d7831685b30b6446a453b846a13fa022c0450a5a17bc37b438b84ba1f5a022c3b70a76) (q (ReplayFast.packedGroup 6 0x112446282a109650806196800d01be014c09483d10bea208c2fb8549065a13dc100813d052613f446280938c7613b4236400d83b6085c06f8053001a0dc404982f10ec20a343864371842e07b41cd839f074216dc3ae8707121e13d43a442f18a1e076c049800d042e07b406f87d10cce176c2b8864b0c9e15bc2d883bd06e2126420b815105e21ab434242f183b6085c0f687d105e10dc647787650d2a1c42178c1df012e13cc1e3409383b6143c02282170fa221d42db829b0fda16e4178811b06e2024a006c34d01be1f44029877f001a1f5c2db8639073621821e3c7650e220cb447042338b620f02118c23304610a161428716830f0bdc0c343c18e1623ac3a643738ec2176c3b542df8d5a1e2c3da876d0e321d6c34e876e856f17fc3a742858f6a1f04142857081bf1ba406f41618f9e23ac277874c81bf0dd429587d1069a137c0f682171152037c38b872f114a1ed4094825d0f821dac414832d0166212c2e2856d0c9609dc06785b102c207a206fc375069a22a426f82170fa20de446880df11561df43ae8709051b097428b832d050b192c2d885491129037e1ba834d11520de446884df008a085c26c87d10a56014c1848307012e0a2c14684f1056e13d4356828505260f0416f80df06e60e6c20a83c7065a12bc2d6841c895f15c4325854904010f1e38c83c70e0910563b68749078f08d441f42df8782133c356885505be0e8441f83c7082a08d438242df899e1d9422782de882b212c325856f12950f1e26783c7107e13ec11a82df065a1c121e0c70d0ec20cb449f4285882a12bc1534095850a0f0403684f5012923461ba834d09be085c45248a989be085c029800d114b21dc05085b8819b03340ef4895912a0e2a42ac63b12b120fe2678517079a1944227854b10bd14ae295850d101f0f5c23847d791be176c27987828fa314c40cc46ad84ba2152342c8a9107e07a231dc6ad0f6911b63b8877b089e1dd215fc6850eb9014e48e846d07ae014a13dc70710e61d7a0d0c8a51151057e0d0880e81f708d4281400d89b214c4006878909be085c385875f01661b5c3c5825d0e461b84355867503da1dfc267863b08fa12640af85150f06192c324844f07de16c441184110882179c3eb88d1082603ec15f827b03921f4231dc4d90a62003426f86d7042e07b4385875f01661e2c12e841702a207a42d8864b0ae222ac3bf878909e213d43c1844f0c75057e267847d093214543c1864b089e0fbc30085b10806057c0f441a5834a019a49ec57104ba24f4325467d8b8a1ff42e485b10ae222f433e495d92ba1ce24afc6bb10821d024aec25d108104f6059832d027909fe13f877c872f09141cb495b899e14ea4acc0d30eb50b7e0698748856f0b7c15b48cb84e209cc0d788ca84a706bc12986a8830f0f14188877d11560de42f940cd812e1074066818702790cde12281b7066e09c2167c24509a209743fb80af0c8616a42d8854b03a20b3c253495789da1d2a4aac20504ba0e2c2c0c5b1015d0796240858c8213054420c41078212041c0f24105820a03bc2c046a188aa115c2a941e38a8e078a311c623011f1a84047872c92a709443a64231846214fa31dc63b0f11084641782110b85254601c82a8929f0f9c24e8418929b1cbc22c872a929704a40fc81ce92931e9c1f7879483ff07fc26b49478f4a1e4c22787b0928b049c13949418a4a136a18cc9410f59064e1228319037a07bc0c94051928e251420f8050928f1e6c48a8790826304c407f810106112516393842d0f1918ee3af874d0efe1c2c4758235099e18ec2d74943899e1d824a0c7130f0a1d9c3aa890b921618f241bc1e5106e0af23b7c7d7106e1dba49fc77f0e1a1d3c2d68760927b16c442048819102144a171c2e305ce10520d0c1a1033e105a1edc3db07ba13620d2c1a3034a105a482c9050ecd182e3d788e90e6106ae4728796834f06a40d381ab082d1106220860b0a2924ee01b841a927306f439d48e9885a1e5a170c8e90f1506a620d81a908290b7e17082df08290b9620b82e5083524c64988794879b145c1e684fe924b06f40f78924856b000c15a45518d021adc3768550926f19e435786e50aa124d630185709267113c39f42c5854e0a9416282f491e723cc3aa4911842e2442498c7ad125f10b439746118c2224b63cd892b885a1c9a494c79908461ca2493c1ef03ee1c6a420c1ef108121be4378514924b064c280492380a21e32490c1c90a810d761ae87a0923f1e3423cc79100a3109c392404f80a2013c23c491d809e0b2248dc0b500d124260de825d03de24222d6c12903f223ac2d681ce92331c3448bc8650b6a23aa18dc353063507ce2da81f2922b108c39542c7858e0bd247bc4a511ed0b5e19582d68b5701fc2d549138fde000a468c4cf11a123de20788f683bb06fc0ee48a5843e229213cc07d00fe09e2435c1b904e905c6045817086c70d8c4354911868a137a487c8270096089a17cc2fb05f124360f781f90e05242e41b88eb838a07e44754909898e02ba1cbc397015d241e3bf84230e4524163b0842d0e3d240e39d8901885a1c6a47fc22f018123e6001873291ef211c23f87a891cf00444734027814a085c1a8802691eb1db424687648b17162c3a347c78f8e1e5a069c1c5046a14ec12880d291e71e6c43c872a91e31d943eb871091df) (ReplayFast.packedGroup 6 0x1ae447981c503ee055c43785af0b62124c24a859b0b920894082827281ab05840de87ad01aa14b43c2851f0f5e013c2738777073e1cac10187af0f361aec2b883018c061f5206ac30101aa1d9a180c7ad02c20c441ac804f0f360c042c1872b0d761ebc37d81571112145a0eac473051e142c29080a3061d05a618983cc809f013c0b0416380c2018c24b404f880a013c1a281e108361eb429686fb0f0a1cac101814b09a61ebc3b380bf0d721a0c0de86bb02c6090c2738777062e0b4c49e864b07e20fcc05a85a90a7205a40ea4163837a080c0a584d3076e1bbc2d287cf02c6158220dc1e1068a1ebc0e6804f0ece13dc29a841b0eee0e9c415857088370d441a287af0de21ae4341848b082b025c16f440b82960f4a1a2c1e109da147c2938351068a1eb42688741042e137a1a2c7770f5a1e141bc872b068a18fc2d487e10e8209141db814b080b20e43c843458fee05820d3c245037a221a0b0c7e10e81013e0d383450c5a20544888741037a1eb40d384ed0eee13440f785270f0a0de412283e9124a025c1a2872b02961e44203816109d6013a0d3c7e1034d0fa632a81d0834f0d140d380d487a702bc12288a2834f1d043d781a70eee13d43aa8677053b139c3d641a78e561d040f786bb037a1ebc40688231086069c3c8814b09a60edc42b824509d21eb20d3c7af06b61d040f781bd0de21ae4341829d034e1eb429684690f0a0e7c18b83d30c9602ac2d88323094e0efc0a8807300dd069e3fb82df06ea23ea08ec11d034d0f1e3d783c5078d03ae07584cf0f8d0f9e4a1876a87c31e5c26787b487bf1d1c31d87dc85470a8c42443d78fba0914486888487a71ebc49e874081b702f406d43cf922a1e6a1e3c7670df602cc49e4399885a1cc21cbc4270e510dce0de82cf84060b3a1b8c2b10db50d5e3b682f70ef90d0e3ad89170e31009e3b0802705ee1dc2157c533108a0aba084c29302110b9e3c183170ee902a6054877085470d0414d868b05ce0a8a193c729089e1c92192c391119d0c8612b885d118e1aa2182c735115e0e84276874683fb02cc0fe88650b6a0e8a180c51f03c10046008832085e3085c1ab84de85db12f422041878efa0cb40c342e582ca13f214ec29d05c61baa162c37902ca224a15ac713065e1d9a153c321076a0a8e19281bb06410a8638c84810e2106a617181a880e31e5c3bf839f0ee101be20b82e5094501b6036807100de002a0d0c1a1047214ea14fc4a1093e002a148c75111d61c3a108c70d03b310b438041c18efe10b4391418f8ee210b4390417b925e1e52098c7770ece1d0438987850f5a0cb41ce812906f223f43fb40d989aa187205cc0a506960bb204ac0b90fd901a6015802d00d101e6289819d0a2d00de31a828f0fea011415483df042900d629384d880630cbc41740278ec224643a740178dc61c3200ac3d70a41004e19c829b0b6e004616e82c48017004c00880150016009c00b400b806a002c0ec8013002a004401b8031129d002e0058301054201e42fd82110c521ff400880350026005401883e70b1a11f435f40798b86002c180801500260044217829111cd00c600583010852170a013c00b0602004c00a8011006e00d4212841b07cd002e00a8013002217340098011002a002c00b82a3084e0f9a005c015002600441788013002a004401b8031053e07040bd834d0dd20a940ec802700f204c400584f10129002e00a8013002200c4005830501b20a342b14027802a004c0088031006e0d34152828f0bae0a7c0e086e903b20a9c174817b05420c5c325864f0a920ef409e818f0ac6188401384e90be2134c15a431f837a2552146c3a105190bd61ce85f285e30ce4282429f86a60a7a16fc4d104ba07bc0de83968543004c00a801105420a8c1f385d708461732150c32900260054008803700620a82151c011006a004c00a893a85430a3c1524291851e00dc0188291068e0a92148c28f080a0a3c148847508150a46038828f006e00c417a82a2850b0d1c3ff42838f120a0c15082df09be0a44142830885bf14d440a42a190721f12148c78905061c5c1ba87b5007216dc43a839b05d217e435a4285850a028410c42858dd21f443c485b905070f143b58717065a0a1213dc33d05360c9a053c471014e11ea136c5c90b8a20d43fe81ff0a2e21320ddc31f023606a2097c343109202e40dd41018e921a142d8864b109501d6141807505ba0f841f48101025d080636e84ed0df9058643b830b05220e62066c349091500360ed821701be1f44029800d019a1dfc3c5870b0fae149436b826d0c721904194839b077a058413d40cd801a13dc0ed821703da1f44100839b04da1c641788129065a02cc18882a1043e0332150c75b038a0b7a136c5250dae127428e880309de09b40d3807305420622178c201073600342db876c840300340ed804501be014c10082f106e21e5c3b6812906e617d441188270bb61d6c27987a886e70f4c174887486e3014c3e880df03b6085c10083710a4a13ac27b881506e61d921b8c6d70652149432083bd04f7205413d42f1801a076c10b8719102e1c1a100c00d03b6085c06f82010e3213b429286d7093a1c2419482f705e218fc3208549077a0c541e7829305d210640c4819f09710bc60ed8217001a1c642768709093a1b5c29280530e1a037c2ed88930e22))))) (q (q (q (ReplayFast.packedGroup 6 0xcfc010831f0d3213dc018894709121282024c69909ee00c43e88946806313dc018863b09de12e41288699012613dc018863b093a13bc25c81c503f601242e485b103c501261d581fb0d3214a422484b5035a227c27784b88063024c1d584f703f6132434c844904ba016c042888b05e600c418f8061070e012423e84b7035a03d42e485c50b621ff42b88181062611b442088c1067d012612484c90a2a012432880f70b9500c612e81fb0992016c042809307561a64224803080b7097404983ab03f61a64224805d0c96194441a854b00b6017c018c031070e018606283b50b6d017e03080930b4e07ec4698455030a14fc2bf812b0129016e34c805f02060a7c031805b04ba13dc0fd805d0ca2152c469864b0c9216ec2d880930756112417984b7035a0b6c13b889f04e2042c0828107097213ec262836904d5017e2d3825d09ee07ec02e86510a96234c22a81850a7e167c2bf854f0c9620d444586490b7616c404983ab0d32129422483c90596017c0628387065e0eb418f812b04ee09cc15e81b909f60cfc21785e711821e3c17c846d06e20d9a062c2f3053616dc1dc829f001612dc0cf841880bb097422a883300ba015402b83c880bb09740fd805d11160314319854b0309017612e851508fa20cc22a805d07920cf4134405d84ba145423e84f701260eac2d3805d03360d6419f8849070e0cbc0c0831f118211b2062c4550126169c29f857f0ae20e6c12e8515075607ec44586290c661f3c2a580c500c2066c0c8865704ee02ac09580b304f60e1a062c571073609744198093075611541e4833d0a6e0e1a049c0c50125025613b81af064d024e27b8095111618a43fe862b10460f140fd84c9105a08fc1bc8092818b13dc04a888b09de18ec062826b89ea11b204ac69906620cac1d2831f070e025414f40c5873e0de426486290c6220d43fe83bd1122031413543a5865609a64248386847f12e40e282630756103c417862b0c52208c3e78269047d09ae22a826b094508fe41985170992115434c84a5074a0f2401d823f096612ba25cc7530967113c3a744af8d6e185a22ac45f08aa1e3a251c079079112561e281cd0929128640a8386892f1e342278798892b1a64023849506a21b5c4034495892a08644a04495808e201a244c7d112160eaa20ac4d5064e13dc4a3878d0d3210540ab8217067e1224245c6e90c75122637286790d5e118612e8358882b13dc258894687570eac3bf43c9875e1e3c2308550875f115c22789368757113c3c14113875e044a1c3c765089e1d8219fc9330e750c7e388844f0e190b1e046862484c30eac130851683330e6c2db410183320404154c2190c69066638e81010e660664154875901aa20e43a742a9855207563fa835103a90aa638e8047055104063f082c702010bd638e82a985521d5216dc25b024209da080c1db008a040416d8755008e014c3ac874f099e003216dc7050e9a066408084a505b6004c3a442db851a0cfc152c2f705e9066615283750cd21b5434f81990a5a149c3ac875b0d5a0b6c39982df012e033414b874b0e920604127871c85d70d243f3801085b70a94163c3490e3a1f9c3aa8037055310b43a7419983320a96080874d054a1d5402380df0eb20de43a584ed058e0ce415442c78e9a0a943aa80470eb20de43a584ed0eb6040406f873306ea19a436a869f082a0c22154c7490eb61ccc02387590cd21b5434f8351063e1c12152c74d05521d6c16d82a507021d641bb82c685b70e0c1bd8759058f139c3a542a98e9a13b43a5837909c61d62152c50f094a1d341a684d90a6a0a943a68705094a040401c8013051a1d22152c63503da143c3f0871d0e66037435681b7054a0aa417584890986193430d84ad085a1124239874e85531c740db84f70cd21b5434f82a904ee09c41e482410a7e1f0c0aa8870855317242e285b10ffa129c18b8155070d0a96080883b0b9216c4253825902a21f943a4429385520a9416d82c708e5040638e8751092a1ba438e84970e661fd40fb85310e9a1ab43ad865b0ea2055c1a68635051e011410b8019054a04043a9829309160fd224bc0470eb21d4438e81570eb619a436a869f0d5a0d6201ac3490069125621387548917181c30283030c9a07a41eec8bd0ae10e1e2ad85eb070d0cfe4ab875a80230d0401c881510ea0a6c00883dd067d0cf6130888e84bf097c28a4135874a04d41e840898c7e18e42d887fd0f96022433542a785360cf41534475841e232a1e9c4d107a50d660f7835887af07341eb441d89a2242220dc1bd106d035626980d487d313441f44187851a061a19bc203066d064e26881928143134444e406d814201b21c9c0a307261862205c04f026110160278712876f09743da42f5865a0bd20aec25102b90a763d687850eaa1c4c128815d0eed09963b587630e92099438f416186220f141ce81610df5087627687af0de21ae4341848b012e0b7c14e41a786f21fda0b0c4ed0eed013e10e84ef009d03560fb81a6809f1cac027879b02ae07dc06a86f10d721a0c3d786bb02c20d662c08560868b07dc0de840a843b08743d78359068a00d43c24345809e23cc2d78823043a1ebc276877701aa1d5427b813b0fc2155210ec0d50eaa08d402780bf076e1d9c479821d06890ede06a87550cee24443a043458eaa095c395879b0de2) (ReplayFast.packedGroup 6 0x14040e98375012e0c22083c5570a8616642b480048003208c3fb859b04ae031c07987dd058213440df80010b7e0f141af838480fb210c411823b09a206fc03e807f020e1bd408582570fee09d41ba85c50ffa042404b81d304061b32085c6fd040200d409d86e0821321dc36c884b03021b8406686dc820f210c01f803b00ae016401e8055020e24dc32386cc820f208c2a28140809b100402640d780b61cc410587b2818b016c3d940c387e203942c288ed05561f0a050c6670c89027e38988eb0ecd01de395871303fa1d9a02dc83900b61d1c04f80470f6a1cc43cb814b00ee0f7c31f85a9077501de04f8077008e1ed402d84f31105016e37f805b0fc2004402380c30f69016e37f87e100ee028402d84e70262030e1f0800c81431c643b6878b11560d5c0c3810909d21ed203bc7d1013d0186030872480e701dc03983c2813f20e4305405b8f5e1cc4474819100b6025629a87f480b7016c1ae4089851e207c06b847680b7139c02d82a306ad016e3d782a30e621e2c3b688ab00b610b43cb863503aa086202dc4e90fc20422007c089001e00d423e8095018603143d484850906041c02d874706921cc421680370f2d016e01a876d089a1bf434786c509a2028412281bd03de18fc2ac85b1012e09643e180cd04fe0fdc1fc84170a7a054448d400f818a003c04a871f107210b43b0400f820e0254044800f0e521cc439184ed0e420de41ce844d054a1c043f0871b09a206f402d400f812a003c21688390efd003e007810b09da041c04a84f7018a20e43f087e3085a1b3c3b888b31272016c3c7400f821613b408384f7018a030c04a80890d3a18d410c81cd10721f8c04f800f0286133c3b882a50e19003e23e86b106f212142418771099e003a04fc83903820252007c1b706f20e0c1c082010ce21a9c38482bf065a027c27f82470a9e156c12d883b001e172204fc32d0c7e190c2b785b10a96027c123862e8287025408384ef036e040443386430a96227a098c4ed09ce1ed2083c1070206042e41c809501120e640d541098e320cb41a14107907205ec04a409f816607e42a9854f0ace156c0a181210392027c0e740fb8ec2134c39a40c5818611f442440c38112025406280fb0186040e28f87f481f703ec04a847f072d03ee3cc8089012a0314276847f089a00d40818727021203ec0834109812a022406286430a96056c083c4ef0ea1040e35286b106f211fc3b9409581121ebc3d184e30f5a13b43bb80350f0a0de4202809509de1d5204ac1c504a208d431e85c71046166c41085028113143c085840501121eb404a87670cca040a04ac10b01121eb442387d9009e00e4009408989ee042c02788470a1e04c426c853501120bac3b340898216143c09886bb108e137c0f6840508fa02cc044810705ee0e9c0c0864b0b6215240f481090639022627a850f09ee211c09884d90a6a042c04a881d0f46040411a8089082600dc47241318a1e042c20283390692040c3b3409589ee042c02781cd02e20ce41a48095026105c608584df039a013c10c410b8a1e042c0b8835109b214d40b8848102161e9c37686810d6e211c287847d05e2105c40e815108c102c619e87f1016105c624081710f060d2426f821909021ca4287819b085a06aa0cdc48102e21e0c0c8c349006d05c628782a1078a1204085850f0a6a136414683390ec9042e240850f09ce1994170810b05420b9c12e86510a961b8c394410b89ce041c28788470cca0b841cf847d096207b410b881d037a151c43841078eee12043ba4105880a1ddc3c2876703e604f2081c28d05c103d63f0870e818b23dc3d040c38f3e1eb423f87a681831e2c17087ca815f09842ad8159018502ae1b8836d06ce039c1d488ac812b02ac04a85b109da1ebc12284d1039a10143c2895f0d760f1c06083dc81570d2410e409589da1ebc20282050de21a0c35c86bb015d001604e800502e1024e147834d0525021621887bd08d61d0203ac2a90e861c6c21788390e75018e39e871b084e1d02030c41f1255012e025815a80bf133c22c853a80bb10b43b3405b86f20bdc162843d0cbd00c6298834909c1008627b805b128e017431d802100620c7c20a844f0dda1adc26785a704ba017c19f8345064d017e27b805b128e00c43f0831e80bb13dc02d89470dd21a62018c69909ee016c4a3848b00be13dc02d894700621a6412e81f900ba14c41d5832d070e0c9c0ab80610a9a192c2d885df03d20fd405587f880c30084494878e80bf13dc02d89470d321ba431d805d0a620eac094805f00c20e7c236834d09be07b427a8101038a19f431e406189ee016c4a3834d0d32137c0f683ab0dd218ec2fc83d109f6097442d857080bf13dc02d89470d32017429883ab0dd218ec146838680bb13dc02d89470d321ba431d80bf0042205402e8387051a0eaa02ec2f306a600e403a405b80421b2a024c37f049900c624b80218d3213dc0188947009214c41d580210c76016c18f828d070e0ce426f81f90252097410c800d098213e433e827280b713dc01889470d32012429883ab004218ec2588327042e0cfc403824f02020c5c135404989ee008401889470092078427b863b07561a640188947063e016c19f800d102a0a341f3405b89ee00c44a381cd0432136a010c69909ee00c44a3852500920eac2778101092a)) (q (ReplayFast.packedGroup 6 0xb4015802f07420c7426281e6805300743e7802d005600d4362863503da21b200ec56d0c72006c351802d0056007435580290d261f8434d81bd03de079c2d8864b0fea00c432c86c4806313b428f86a7034e1b02014c029005604a40fc832d019d007600d83c5006a0d4c2c186c50d82007434d87d10d721a5c01b8030803b006412e86a30b8a18e40158653127a1fdc3ee81ef003a0e9c07b8185117d006e00d82a30d6500c621686ae80370154018801b102a1a8a018c05500fa1a5c04080310d2e00b401784270d7201a41fa88dd0d6d01a634b869b0406181c181806880631a5c01886c1008e01fa018c69700620206362852500fd00c634b80310d5614c403fc4270d7100c63f0869300361a8c016802b005e207c0f6825d03d216cc2d886050b920fd411386b709e6040200dc05500361b1434b84270dd21ae200dc02f00621a9c17b802b074e0c742a4864b0622006c017802d00621a9c17b802b074e0c742ee860507ea1adc24386b911ba01f635784230d2d01661d3839d00b600d435540318062015635e84290d2d00c602a8349071200c435c841f0f761aba018c0cd012e0e2402380310d8207b402c88590d3601a4409808280b314c41c480cd06920bcc18d80ff022d015602a85e1060613b4362802d005619ac02bc4f50201015627686c50d560e84015802f063a1314362802d005615c412e81ea807f071c490403d860a1ce201dc777008e1de200cc0190d9900760f7841a8033015402b803d00b200ec01f80190bca007421486f4803b007402a8057007a016401d803f0032179403e84270de101f60fb807f00aa015c01e8059007600fc00c85e50b8a1ff421186e5069a1b5c37e805500ae00f402c803b007e00642f288dd107a154200fc28b060d006600c86f5085e023200cc019003b1be402380908033006400e86d1007a016401f8057007601542a8801f09a20914101809b04f1007e02c805700aa00fc01d844908e60eba00ec1df01b21bd405286c9003e006437c807d0de2007430f854b041e01fe13c88d3046a1b5412e84ef0df9007e06c86f50032011c27486f10daa0074107861f0a960944469401d807a016401f8057007601542a884a5001e01fc04084ad0892112c23986e48033006437a801d0dca10c446e86f0803b007400cc01f0df2006403e80918de210b4046c8390dc901f602c805700aa00fc01d803d001a014c267893680f70de4152401980321b4400f86f909d613cc37e86770da9006600c81a50221006601e803f00aa015c02c803b003224dc368801f0df204440a8807b0b1e01f427986d480f7052c03f807b0406059a00cc46500321264278844705860a1c462401f803e11a4372401f803e10b4378401f808e007621786f480371a9c25d86a2800b00141bf837d0aad001628084fd0492117c2ab4001821205c400087b3108608ec26881bf01ae074c00d8731081a191c362801f000a01f441181410a020b0407c801d00850136144830e8003208c0a084d104761404160801b0306007c002807d0b36095c46680c701e6155c2a1860f0bda00040c184010872118a00ec01b003e208c0a084d104761404160818300fa05c408484f7039a04c40a789128037210c0df823b09a2075c00e881b000a01f42cd88230282140416080f900360ff4026808d0a86010c2b48091041a16fc21c843f0451024603e80051046134411d850102820b0442181bf03ae007400d83fd01f20234021804d02e204242cd87b30b7e098c21c88cc811b210c11d84d1103607ec0df84d10b36208c26e81710212098c3d9404d908606fc11d84d103ae208c28080f90282206c084807d0b360234048817909ba08a4087835f01d215e42b3804c8123023407c82c1003a150c2b4804c8037210c0df823b09a2075c411850101f2007440d810900360234048804d809a0272048c82309a208ec2808141058205c403e859b037e15942b485750a86065c0bc84dd0f2e08a4133835f01d1006e42181bf047613440eb88230a0203e40a082c1003a206c084807d0b7e006c10680990d7a1e4c22d82ee803713440df88230282008421988430476075c40d8109039a006c0fa87928037208c268823b0a0203e40a082c1003a01f42cd81bf032e041a002c10900fa166c4218823047613440df81410a02225c12582c101220dfc00d881b03ae00742a185570ad21664002804d841a0824396401b8122166c41184d1047604240b884a5112e092c2808141058201f41bf801f0aae166409d835f0b1206fc0e6821f0b7e0134218801a8123208c268823b021205c427b850102820b04125807d1086073408e817f003e0244105891301a2053e1e28596812304740bf882302821164268823b0a02092c44b859b0121047610f81cd021205c425284d10035024604880f303ba04ec09b83d90b29024600f882302821164268823b0a020b04125889700fa166c0df85430aae04742bd85890b3216fc0a7813b012204dc429417f89a208ec42181fb103504ee11d81bf044a07740ca813e826301f4411823b09a20504280837f0d420b0403e859b047613440df8131027616fa0b8c82302821124275814388e60082098c3f908ae166c3df8439026104ee1af85c1026e0772098c585045104760c1817f0099042e171811c82130d344218823047613440df84df03da) (ReplayFast.packedGroup 6 0x21e443785b10b9213c4246885e807b21fc01e400d83b6014c02b800c82371e040848762822b1c8c084871e821b0024176410987420e7402d84ed007500960128662820b08bc41240ed82e210ac15a40a381da0cac22e888d01da0cac19480a310620c2a051c4d5111a03b4195867b014610bc164877e81db20e436f40eb893a057c0c4403b9072063c3bb86e90075032e2678459036e032a01dc05b09aa03ac01d877b01da1cdc41c8771099e1c84338825d023903b626a80eb00761dec41c8771099e1ddc00687730e4220e4211877081d720e40c740e9909216dc3f6849f037502ee3cf87810e1e1fac39340b98b62218a041c5d1010502de3c484cf0efd02d63c684cf0f3d018e09880628127095c0804039808e19940498015007102ce0ab80a680db01b418440b1899e1c341f380b1006a02ea058c4cf0e1a03a439240ab8f12134439c40a58e82134c01f40898e4a134c38d408182c21d9a03bc77f09a61ce2004c009051e102400440298e161d7c059895c802f1d041288104802b02240494009814a13dc00a80170cc61994014803f0efe1cec392834d084e18b426f878d00b607b4428800905461d82004c25d09ee00fc33c84c1097e0e8432c893d10e2192c3248651016a02dc0a981550a9216ec2a58009116e020413b8271062a09041e584e70ee202ac272878e8053011c26989010e81005e0528015002e00a427187b28053029400b801500ee1a1c25f872d011e00a41ba838d072a0e443bc81730f0e056427487570cfe192432786510b760ef42a588010162197438a40b184a602e2014c0a5002a005c04787ab0f261cb403b87690d0e12fc40784e7064a13a43bc878702b213943ab885d11b200a43d286490c9a194438a80b10b7605242a5880104a6048a03bc0a5002e00543c9872d08461e742db829b0fda046c0d4401789ee130402384e90cca040403b8815103e244428f81ed00b6004412b867d0c2200fc3bf80170e4901de1a680eb09d204043328047097e18b426f805b042e017403b82110809017602e871e80ef03b43c28161065a01da076c28d038103ae33284f7007e1d841a6862d09be1e5c10b814104210296052883901bd02ee05d853509da1a2206fc4cf0f9a201439281db042e1c3406f8791084e1e3400883e701d213b401a8689017503a61f384cf0f221f342608797071616c42e4864b02b615c408084f50151037e26788050f9a076c10b870d03da1c9426080570f1a055c3e886e90efe1e5c12e84a710de16c407585c909e60ada02bc4cf042e1c34022872501be1f443bf80bb0ec2205419c85250f2e16dc3f6839b02360b743f58057077d02ee3bf8141054a016c276877081731ad415c82cd00d203a203dc70f00f61dca053c3170c06129a052c0150f6220e41a6880509be05ec10b88a1010b1f4436b8282802b005426a87ef0436005426a887a80ab0a3c086401580aa021400a8406810b015426680850e35021e2ea874680ab132c02a839106ea05fc1ad84e30f2e01c42b884cb0efe009432783bd03be0294386868d10e5015602a84cb0f2210c43924055899602ec01280b906761c3410980550cf205fc26684c909aa11c423380a709c603b43c7877f0d1a1e5c1568129030a097410f826d04e609dc0be8086817705fc1cd84cb0172009419d831100aa0d6c271850700e205e414b832307ca045405d40b982fe0d6c26584d5017202a408440b989aa02e4084c4e3109902e6012865d09961d8426084bf0e1a05c428d4055804a015446c818680ab05fc1ad84cb09c61e5c0c180a90ec213943c782ad05620acc01284e90e9e19e405c805502e219fc084864b064a173c2a487911132109414c4183804a0cec0c384d5064a0a9c3dc405589961d3c33f86490b76166c427867902fe130425f80550305061e265870d02fe13943c784e30f2e13a41ad877f00e21a340c2405584460d8402a418582fe0ab415884cb0e9e19e44278213025221743278651077a152c1ea827304ee0424255861483071d3c260818482ff05fc2738182830b213c11288c30cfd060e0c184cb080e1dc20c1c17f099a132c2738737002a1dc20bfc4c9099620e43ca417980e20cd43b041718e1a0cbc3b04167804213f20acc7870ed21bcc1ce84ed0ef1053e1b7836b019a0dec03e4141851a1dfa09dc2910ec504c626989228103090c4a2403f8f22011c3ca401b8102016200cc01b007d001600c80048087006402140c38036006406140ab8032006c05540af8036006405741238032006c1b8411d8032006c1a24119803600641ac410f8032006c1e94109803208c2083c01b00320b7a07cc01b003211d2079c01900361072074c01b0032048a06cc01b0032161206bc01b00320562068c01b00320b52043c019010d033e00d80190b79033600d85c0818f006c2d5409b80320a5204cc01b0a81024600d8538811b006c00c87c28107006c00c849a8103006400d855a80ff00642ab407d8032154a034c0190a7d016600c854e80ab006c00c88188063241c3c0402f88fa1462016c019003619b439a871f06e61daa015c01900361cec49c86790e4a0b3c3ca40298652176433d401d823208b200dc69700361af421788390d5d006e00e852300361a8c015802f00521b1427686a705ee016418e40298c6a07b401486ab003a148c3e7801b0d46))) (q (q (ReplayFast.packedGroup 6 0x424188802700760404006801d03b2101200ec2f7122d006600580050202006405f8723003a1e1400f875f078216c42e4815b00ae138c005801d0f0a00140808723003202fc00f875f078216c42e4815b00ae192c4a9805b09ca036a00fc00b0e4600743c2801f084e1e0200fc01d003202fc008401d8032002c391820f0cea0014080804700ae08d400e881700b6095c00f878110721a440e286270cfa1dfc05b886f036609cc0d084930242117c07c401f8c6a006405f8219001b011c0068056803b002c0238057007a007432586e9000a040433f805a803b002c002875f003202fc119401980161c2c3f080050202002c39c822f0e160d443918019008e101400e807708d218b406088c707f500760058019000a040431680028033002c38580570032171c3f080ab0e460d44002810102b61e1436b80028033002c3858005020200043f0873880271dfc392870d00e21faa005c3490fce002a007c005020207142af83a311b600ca005c00b03da18d2005c00b03b600140808081002608d400740138016011410b88390e561e4400c8013079d00660028101010208d427b88a10f221a0c01a805b0d5a1d9c04f85af0b62208c2cd85c90c96256c322863704e60cf40c082c101ee031a007c035000a002c356821710720404040805b0032003c0884019800a040400581c5008a20e4040803500b6004c33e815b00c1003e00787010e4a218c11c805e801f032c0ad870d01721722005c839010213dc01a805b000a0404402886910ae18d40f680650e361cec12b80ca800b00740238057001e13cc00583fd0042133c00286e900b60064483400f8fa20072002c00b000a24b43e884f3000a1e64005804700ae113c1fe80b5003e1d8c08d8781001e016c12e83cd051a091438787e10e79003e0238057003e00143b1800b07fa13b401d852500f60de406a400b800a002c41c878c8017003c26a800b0dd20312007c83908f1002e007802909e6002a014c25d0052001400f84f3117615c43e8803c805309742878005003e13cc32586490b62208c3ee8029097a1304004802d005602fc0fc838b11e21d8c47a810c805b143c2c584410e7d00ae12e800509e600ac086848d01e900ae3f087108053192441184fd06ea1f74015834d00521362015c375042a1cea014c7e1042a007c0028761123e1c342988140803f00142798839003a011c277805700b6008400f87c704ba037c208867309ea1a2200fc4f3107200740238057004213bc02d8005099e19cc01880198766006200ec00510720142002c005089211cc00284f30042003e2748056800b20e400c8037000a0074023880500ae007c27e863f09de016c00785b1000a2014279821900ea00ac40f81bd005202640164037800a0074023880500ae007c27e86390ffa003c1a886d700b600ac12e83170cea1ce408e8722803f0d6c00e804700ae003c002868906f219d439c8723037a052c0f8801f06a21b5c02d825d021d007e1ad800f003a011c02b8689000a0de439c8723029606f440283d6803b13a427a803b0c6a07b4151800f00ae00f40028805043e102c08c890502a20de40aa82f70c7e18e42e382c50b5215cc4818369037a232426382450326022c1dd400f90720a8c27a803b006a016c27987d1001e02041a4800509be08644828149009d001627984e900ae002c002801989ea00ea005c4490285001627980a70fa200d41ad87e105d60014039810b05c601bc0058067003900162748057014e1f4401a805b09e60d2401b805d0fc20bac3fa80b1010a0dfc1be85710c92208c27f86090c9616c40078247000a1e8c3418767080a1e4403e838b00321f7a002c4e900ae13cc05387d1006a016c02e85710c92208c3f0869d05d61fd41a48037016213fc123825d010a0dd400f81330ca2152c326861b0c12003c10f80a9036e21443308729088600142cc816e815312b413b82e9023e055a02ec35b014e00d402d87d106921f841d3803705d6017405440f1873e055416840a789d2015c277800d01290276380813d0e3d02662a482f7027a131c1f78710811703c404581390502026404885790aca029c04e825b114d055e1a483e2807f015c0238611124600fa0aac8230b760de44498153897e00241b34151912613fc1228738829312ec32488230fba240a08cc1c10f0903ae08087568137026c0e18148818f095c063826f0aee01a40ba81ca80db0bcc29480ea803f007c036403b80761c82011c245023206f4011414985f616fa01dc03b0ef210bc41c8770826b1e84276877281ab1e3425482170e4e035439e4131851e0d1c1798950825b18c41de86290ffa04d2091c3eb025a238a088c7610e3e08d40fb80ca80cb0404032805a81cf06f412e81ef101902ce0ae8700814f022c07880e6810b003c43e816680330acc00c40818cca015e02b8081069a0212009c0130b6e0f6c43a40818e5e20e43ca80810ed6108c151879e810312c410b835101021ed441c880509b207b409187ad0a62000c3ac872f076e1d140de8789014e13d43bd40a781660b4c053879f129205440884123907205ea033c1a300cd02063fa852500af20e449840538202143c403403d8fea00f4455852500a6045441c842d1165014e0408784807b13d408081c509da016c12b87f509ee14d408a81f7007a00343db87e102ae) (ReplayFast.packedGroup 6 0x6fc0e886ef0b4a06b43fe802f096d000641c84e30001001e09382c680070064019842d0079000627480010016007c03140018016001c27480eb003e000400140078016007c27480070052005c01381fb0002006c016864b0c9219442d488350b36152c012801511aa06fc12b822f0fd2164c10381d3044604dc072818b015a15942c880910f7e04fa016c01f000e00a400b8570804f000447c401b83f6000446b877f0e9a1ce4034822f0cfe192c32885a9106a152c0e984d7085609cc210878501921e04097870a802f0e6c1cf8016800f002c00f81fb09d2000405184d70c5618a442187fd0a4600a4016802700c200944278069033a14442dd867f04c21d242c382f705b205dc00380350035007600e84230079005e2db80170efd001e003827d019d00d61f6809a805b1cd41d38086803f138c1c8801f069600b429782f3024500b6142805e803f0e441a3801f0a5e0bcc08b83eb01fe0c2200fc00b072200fc02880c5003e00cc0158035005a13940058055000213a403888ff05e900d601581bd003e0e2c2d8864b017a139401a403f872200fc23d809709ca002c02a8001124e1f6c02284e901ba1ab417a810500e315c40cc88ba807f139400580291072000403886290ffa00fc3ed407181da07fa034c78b04ae1d32030c4bb0a260e7c3af403f807e014e1d38570807f1d940f28766804f20440c0875e80370bdc19584bb00f2044c16b82d9010500461d3888080130024224801100a60c940394011801201840388285006100260048545003100261fe805300520ff4029800909d203aa004c03900ea031403b8075018a095c01c8037006a114422980090b76166c1cf848f092210dc21a801b06f601a404680e306de13141154009807e0ff402985090c1216ec03a80c504ae087c01c839f006a114c228844b07de00dc28c86510a960024222802702d605b41bd801100fe08842d1807d11b2007c2ae8129041e21aa004c075006a0fbc21d8009007203141cf82570b36020201fc03500ea03141fe805308a611441f78039006e1124274803f005203ac12b850d06ea01ec2cd85bb0c12054c00d80270876020645a84c506ca08aa013c44506ce05b417e80268037123c248843506d6038c070801a80fb03ac015807b108614cc01e407b818a19242b840778c92217203ac3fd09c6014a039c0350066112c00c4071806a1134019406f8e7610bc38d406182620184164403b876200ea033c4f100750196268811c80c71f4c0624061869e0e4a012c80b006d0006000802480bf0004311405d8002056202dc0010ad5015e000808e80a700044a34051800222e2027c0011161012e00087cc808f000444d4045800217f201fc001101100f6000872c807300043c3403780021a1a01ac0010f4900ce00087aa806300043d8402d80021da2015c0010e85007e0008714803b00043ce401980021e4a00bc4210f010036000800c802b084c3fd401380420542006c5d30f61002e000861c800b1e5c36180c480030054006800500260064080800100b6007c41c801d01f60224027810906aa1b4a000c8390026003400a80050202002c27680171206004c0068015000a040400584ed002e0064493825100760374117800104aa0fec138871f022a02243928661036a06c417b84e300ae25341bc836301a60b941f980c28003001408085c70002040c02b401f801a002c00280030201005640a800d00560a8c002810104a200b4276803b00260064005851f00ae007c2aa8379009e005419b86110e4900b6015834100260034005881f0c5a086400a880480570014080800b001a000c0098815103e14d410c8039009e0a8c031402781b2004200ec0050016003402d805309ee0064080801d0e6a1c1c38f82af0ec10076002810100b6002c009800d003204240018089012602941aa85170dee1c0a009c00b0dd2011c0068005020220e4403400d8fc20032007c4ed0075003641c801d001a00640028101001e1e3438781f90e4e03f40238057016a0084337815d0269003e00780130075003e00e800d0016001408084ed09ce016c1a680570c6a00840f686ad001e071433e880d10be208c246810d0a75004e1ad800d004e1c940098610804f0d6c006802b004e004e02386e90025009e0068027084e2282015c0050202094434e80050202071400680190faa16bc4118027061a015a013c4f7007d007600687e1003a20e4272800f8032002c0028057007a003c276803b0dd20de418c826505ee009c2f4863f06ce002432240278032001408085b10a9204ec43c809c801f002c01e800e803b1f840068839003a011c40b84f100270014356800b00b6015c08081c50d3a006401d8013073e133c05d8571060202ca00ec7e109d61394278802700ad003e02d80050d5a1a7449a800e8023053c1bb836a801b007400680470fc2004200ec00d09aa007408180c4803b0074006871f0dce00640238767000a04040db83210053139c01d402780b600140808019001600ec0098379073e133c050401f80ae00641bc869d00160014080829d0166012c413400d8fc2007c0068010803f1f8402b801d0032002c00281010e0e18d43fa8839001a07b429a80b109da057401d401d801a007400584ed09ce025200ec7e1003200741968701001a20e4202842d0e19007600288390032)) (q (ReplayFast.packedGroup 4 0x14025801100be127400980250c7d004e000800f009613ac0094011800a01b402f400580ae1b1c000800500de103c02580110cf21e5400b87dd0c7e190c2d4854b04ba008a00bc001002a1e52008c05f00020014037804b002e003400a80e90021005e00b800100de012c0068015085e1c7c12285ef04ba05a411e401580ce0082008c0a30f92135a002c00100de00143ca879700221fcc00087950fba18e43fe85ef0652208c02980e70ec1004600087910f2a19e4207804b08920084219846f0ec20bdc1d3801f05e61fcc00a801105820aec0b287f6802b0004392804b028e0054279874e80230e9c17b804308c601241bf860d0c720044309816301a1007e0008761074e0bdc3ca804b0efe028c1bc84d7025a03443144005800a0004037804b003e003402f842f0cc2009c1e28347048a1f742f7863f0c72190c30085a90ffa15cc2a58261005215f42ce802f00d600b4020812b0192041a017c173029a06341c78237012e013420140298052011c23780530e3d00b62ce85e300b201ac1bf812501de0ccc17b83a706d100a613080af01ae097a013c723112603c431f847d004b20d426b88490145007e037800d0042017c21783ff0cc211bc38f82f701e50036000800c803700040628031006e01440324017807614da00ac257045e) (q (ReplayFast.packedGroup 2 0xde40158019006e000425284eb0012016c0de81670cbe190c17f82fd0a96013c2ac83e9029605340a280cd012216842b2800700d50046002800d009e00e401580010022001400c80c5003a004c02e8570802703140cc85708023192441184ff0fee0de400a40018002012a006c001006100163658001001a) (ReplayFast.packedGroup 1 0x58839000a0004001400583f620e40024001924e20e4000800700da001400e8018800f00140158019003600f2000c05f000a00e40068011001e))))))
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
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H3_R1_H3_R1_H1_R1_H2_R1_H2_R1_H2_R1_H1_R1_H1_R1_H3_R1_H3_R1.H2 := by
  intro z inj adj a b c d e len hb hc hd sh he
  have ord : Good z := ⟨inj,adj⟩
  have witness := physicalSet len ord sh hb hc hd he
  have cut := (bridgeSet z a b c d e len ord sh hb hc hd he).2
  have m := witness.model cut
  let f := assign z
  dsimp only
  have Z1 := (m.pinC 0 0 (by decide))
  have Z2 := (m.pinC 0 1 (by decide))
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
  have Z34 := (m.lowC 0 1 [1, 2, 4, 8, 16, 32] (by decide))
  have Z35 := (m.sepC 1 (by decide))
  have Z36 := (m.upC 1 0 [0, 3, 5] (by decide))
  have Z40 := (m.upC 1 0 [0, 5, 9] (by decide))
  have Z41 := (m.upC 1 0 [0, 5, 17] (by decide))
  have Z42 := (m.upC 1 0 [0, 5, 33] (by decide))
  have Z62 := (m.upC 1 1 [0, 3, 5] (by decide))
  have Z66 := (m.upC 1 1 [0, 5, 9] (by decide))
  have Z68 := (m.upC 1 1 [0, 5, 33] (by decide))
  have Z89 := (m.upC 2 0 [3, 0, 6] (by decide))
  have Z99 := (m.upC 2 0 [0, 6, 10] (by decide))
  have Z100 := (m.upC 2 0 [0, 6, 18] (by decide))
  have Z101 := (m.upC 2 0 [0, 6, 34] (by decide))
  have Z115 := (m.upC 2 1 [3, 0, 6] (by decide))
  have Z125 := (m.upC 2 1 [0, 6, 10] (by decide))
  have Z126 := (m.upC 2 1 [0, 6, 18] (by decide))
  have Z127 := (m.upC 2 1 [0, 6, 34] (by decide))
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
  have Z276 := (m.upC 5 1 [1, 37] (by decide))
  have Z277 := (m.upC 5 1 [13, 21] (by decide))
  have Z278 := (m.upC 5 1 [13, 37] (by decide))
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
  have Z316 := (m.upC 7 0 [6, 5, 3] (by decide))
  have Z317 := (m.upC 7 0 [6, 5, 15] (by decide))
  have Z318 := (m.upC 7 0 [6, 5, 23] (by decide))
  have Z319 := (m.upC 7 0 [6, 5, 39] (by decide))
  have Z342 := (m.upC 7 1 [6, 5, 3] (by decide))
  have Z343 := (m.upC 7 1 [6, 5, 15] (by decide))
  have Z344 := (m.upC 7 1 [6, 5, 23] (by decide))
  have Z345 := (m.upC 7 1 [6, 5, 39] (by decide))
  have Z373 := (m.upC 8 0 [9, 12, 0] (by decide))
  have Z377 := (m.upC 8 0 [9, 0, 40] (by decide))
  have Z379 := (m.upC 8 0 [10, 12, 0] (by decide))
  have Z386 := (m.upC 8 0 [12, 0, 40] (by decide))
  have Z396 := (m.upC 8 1 [9, 10, 0] (by decide))
  have Z399 := (m.upC 8 1 [9, 12, 0] (by decide))
  have Z421 := (m.sepC 9 (by decide))
  have Z424 := (m.upC 9 0 [8, 11, 25] (by decide))
  have Z433 := (m.upC 9 0 [11, 13, 25] (by decide))
  have Z443 := (m.lowC 9 0 [8, 11, 13, 1, 41] (by decide))
  have Z446 := (m.lowC 9 0 [8, 13, 1, 25, 41] (by decide))
  have Z457 := (m.upC 9 1 [8, 25, 41] (by decide))
  have Z460 := (m.upC 9 1 [11, 13, 41] (by decide))
  have Z463 := (m.upC 9 1 [11, 25, 41] (by decide))
  have Z466 := (m.upC 9 1 [13, 25, 41] (by decide))
  have Z468 := (m.lowC 9 1 [8, 11, 13, 1, 25] (by decide))
  have Z474 := (m.sepC 10 (by decide))
  have Z477 := (m.upC 10 0 [11, 8, 26] (by decide))
  have Z480 := (m.upC 10 0 [11, 14, 26] (by decide))
  have Z481 := (m.upC 10 0 [11, 14, 42] (by decide))
  have Z484 := (m.upC 10 0 [11, 26, 42] (by decide))
  have Z490 := (m.upC 10 0 [8, 26, 42] (by decide))
  have Z493 := (m.upC 10 0 [14, 26, 42] (by decide))
  have Z507 := (m.upC 10 1 [11, 14, 42] (by decide))
  have Z521 := (m.lowC 10 1 [11, 8, 14, 2, 26] (by decide))
  have Z526 := (m.lowC 10 1 [8, 14, 2, 26, 42] (by decide))
  have Z527 := (m.sepC 11 (by decide))
  have Z528 := (m.upC 11 0 [10, 9, 15] (by decide))
  have Z530 := (m.upC 11 0 [10, 9, 27] (by decide))
  have Z534 := (m.upC 11 0 [10, 15, 43] (by decide))
  have Z537 := (m.upC 11 0 [10, 27, 43] (by decide))
  have Z540 := (m.upC 11 0 [9, 15, 43] (by decide))
  have Z543 := (m.upC 11 0 [9, 27, 43] (by decide))
  have Z550 := (m.lowC 11 0 [10, 9, 15, 27, 43] (by decide))
  have Z552 := (m.lowC 11 0 [10, 15, 3, 27, 43] (by decide))
  have Z553 := (m.lowC 11 0 [9, 15, 3, 27, 43] (by decide))
  have Z554 := (m.upC 11 1 [10, 9, 15] (by decide))
  have Z555 := (m.upC 11 1 [10, 9, 3] (by decide))
  have Z567 := (m.upC 11 1 [9, 3, 27] (by decide))
  have Z575 := (m.lowC 11 1 [10, 9, 15, 3, 43] (by decide))
  have Z577 := (m.lowC 11 1 [10, 9, 3, 27, 43] (by decide))
  have Z579 := (m.lowC 11 1 [9, 15, 3, 27, 43] (by decide))
  have Z580 := (m.sepC 12 (by decide))
  have Z590 := (m.upC 12 0 [13, 28, 44] (by decide))
  have Z596 := (m.upC 12 0 [14, 28, 44] (by decide))
  have Z599 := (m.upC 12 0 [8, 28, 44] (by decide))
  have Z601 := (m.lowC 12 0 [13, 14, 8, 4, 28] (by decide))
  have Z602 := (m.lowC 12 0 [13, 14, 8, 4, 44] (by decide))
  have Z627 := (m.lowC 12 1 [13, 14, 8, 4, 28] (by decide))
  have Z633 := (m.sepC 13 (by decide))
  have Z635 := (m.upC 13 0 [12, 15, 5] (by decide))
  have Z638 := (m.upC 13 0 [12, 9, 5] (by decide))
  have Z642 := (m.upC 13 0 [12, 5, 45] (by decide))
  have Z647 := (m.upC 13 0 [15, 5, 29] (by decide))
  have Z648 := (m.upC 13 0 [15, 5, 45] (by decide))
  have Z651 := (m.upC 13 0 [9, 5, 45] (by decide))
  have Z653 := (m.upC 13 0 [5, 29, 45] (by decide))
  have Z664 := (m.upC 13 1 [12, 9, 5] (by decide))
  have Z670 := (m.upC 13 1 [15, 9, 5] (by decide))
  have Z674 := (m.upC 13 1 [15, 5, 45] (by decide))
  have Z686 := (m.sepC 14 (by decide))
  have Z688 := (m.upC 14 0 [15, 12, 6] (by decide))
  have Z691 := (m.upC 14 0 [15, 10, 6] (by decide))
  have Z694 := (m.upC 14 0 [15, 6, 30] (by decide))
  have Z695 := (m.upC 14 0 [15, 6, 46] (by decide))
  have Z697 := (m.upC 14 0 [12, 10, 6] (by decide))
  have Z700 := (m.upC 14 0 [12, 6, 30] (by decide))
  have Z701 := (m.upC 14 0 [12, 6, 46] (by decide))
  have Z703 := (m.upC 14 0 [10, 6, 30] (by decide))
  have Z717 := (m.upC 14 1 [15, 10, 6] (by decide))
  have Z721 := (m.upC 14 1 [15, 6, 46] (by decide))
  have Z727 := (m.upC 14 1 [12, 6, 46] (by decide))
  have Z730 := (m.upC 14 1 [10, 6, 46] (by decide))
  have Z732 := (m.upC 14 1 [6, 30, 46] (by decide))
  have Z739 := (m.sepC 15 (by decide))
  have Z745 := (m.upC 15 0 [14, 11, 31] (by decide))
  have Z749 := (m.upC 15 0 [14, 31, 47] (by decide))
  have Z751 := (m.upC 15 0 [13, 11, 31] (by decide))
  have Z755 := (m.upC 15 0 [13, 31, 47] (by decide))
  have Z758 := (m.upC 15 0 [11, 31, 47] (by decide))
  have Z761 := (m.lowC 15 0 [14, 13, 11, 7, 47] (by decide))
  have Z778 := (m.upC 15 1 [13, 11, 47] (by decide))
  have Z786 := (m.lowC 15 1 [14, 13, 11, 7, 31] (by decide))
  have Z789 := (m.lowC 15 1 [14, 13, 7, 31, 47] (by decide))
  have Z792 := (m.sepC 16 (by decide))
  have Z795 := (m.upC 16 0 [17, 18, 0] (by decide))
  have Z798 := (m.upC 16 0 [17, 20, 0] (by decide))
  have Z802 := (m.upC 16 0 [17, 0, 48] (by decide))
  have Z804 := (m.upC 16 0 [18, 20, 0] (by decide))
  have Z806 := (m.upC 16 0 [18, 24, 0] (by decide))
  have Z811 := (m.upC 16 0 [20, 0, 48] (by decide))
  have Z830 := (m.upC 16 1 [18, 20, 0] (by decide))
  have Z847 := (m.upC 17 0 [16, 19, 25] (by decide))
  have Z854 := (m.upC 17 0 [16, 25, 49] (by decide))
  have Z856 := (m.upC 17 0 [19, 21, 25] (by decide))
  have Z858 := (m.upC 17 0 [19, 21, 49] (by decide))
  have Z860 := (m.upC 17 0 [19, 25, 49] (by decide))
  have Z863 := (m.upC 17 0 [21, 25, 49] (by decide))
  have Z868 := (m.lowC 17 0 [16, 19, 21, 1, 49] (by decide))
  have Z898 := (m.sepC 18 (by decide))
  have Z900 := (m.upC 18 0 [19, 16, 26] (by decide))
  have Z903 := (m.upC 18 0 [19, 22, 26] (by decide))
  have Z907 := (m.upC 18 0 [19, 26, 50] (by decide))
  have Z921 := (m.lowC 18 0 [19, 16, 22, 2, 50] (by decide))
  have Z945 := (m.lowC 18 1 [19, 16, 22, 26, 2] (by decide))
  have Z952 := (m.upC 19 0 [18, 17, 23] (by decide))
  have Z955 := (m.upC 19 0 [18, 17, 51] (by decide))
  have Z957 := (m.upC 19 0 [18, 23, 3] (by decide))
  have Z958 := (m.upC 19 0 [18, 23, 51] (by decide))
  have Z964 := (m.upC 19 0 [17, 23, 51] (by decide))
  have Z972 := (m.lowC 19 0 [18, 17, 23, 27, 3] (by decide))
  have Z1013 := (m.upC 20 0 [21, 28, 52] (by decide))
  have Z1019 := (m.upC 20 0 [22, 28, 52] (by decide))
  have Z1022 := (m.upC 20 0 [16, 28, 52] (by decide))
  have Z1025 := (m.lowC 20 0 [21, 22, 16, 28, 4] (by decide))
  have Z1027 := (m.lowC 20 0 [21, 22, 16, 4, 52] (by decide))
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
  have Z1099 := (m.upC 21 1 [23, 5, 53] (by decide))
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
  have Z1142 := (m.upC 22 1 [23, 18, 6] (by decide))
  have Z1146 := (m.upC 22 1 [23, 6, 54] (by decide))
  have Z1148 := (m.upC 22 1 [20, 18, 6] (by decide))
  have Z1152 := (m.upC 22 1 [20, 6, 54] (by decide))
  have Z1153 := (m.upC 22 1 [18, 30, 6] (by decide))
  have Z1155 := (m.upC 22 1 [18, 6, 54] (by decide))
  have Z1156 := (m.upC 22 1 [30, 6, 54] (by decide))
  have Z1163 := (m.sepC 23 (by decide))
  have Z1168 := (m.upC 23 0 [22, 19, 31] (by decide))
  have Z1172 := (m.upC 23 0 [22, 31, 55] (by decide))
  have Z1174 := (m.upC 23 0 [21, 19, 31] (by decide))
  have Z1178 := (m.upC 23 0 [21, 31, 55] (by decide))
  have Z1181 := (m.upC 23 0 [19, 31, 55] (by decide))
  have Z1186 := (m.lowC 23 0 [22, 21, 19, 7, 55] (by decide))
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
  have Z1436 := (m.upC 28 0 [29, 20, 12] (by decide))
  have Z1450 := (m.lowC 28 0 [29, 30, 24, 20, 60] (by decide))
  have Z1451 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
  have Z1452 := (m.lowC 28 0 [29, 30, 20, 12, 60] (by decide))
  have Z1453 := (m.lowC 28 0 [29, 24, 20, 12, 60] (by decide))
  have Z1454 := (m.lowC 28 0 [30, 24, 20, 12, 60] (by decide))
  have Z1475 := (m.lowC 28 1 [29, 30, 24, 20, 12] (by decide))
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
  have Z1549 := (m.upC 30 0 [28, 22, 62] (by decide))
  have Z1550 := (m.upC 30 0 [28, 14, 62] (by decide))
  have Z1552 := (m.upC 30 0 [26, 22, 62] (by decide))
  have Z1553 := (m.upC 30 0 [26, 14, 62] (by decide))
  have Z1581 := (m.lowC 30 1 [31, 28, 26, 22, 14] (by decide))
  have Z1601 := (m.upC 31 0 [29, 23, 15] (by decide))
  have Z1609 := (m.lowC 31 0 [30, 29, 27, 23, 63] (by decide))
  have Z1610 := (m.lowC 31 0 [30, 29, 27, 15, 63] (by decide))
  have Z1611 := (m.lowC 31 0 [30, 29, 23, 15, 63] (by decide))
  have Z1612 := (m.lowC 31 0 [30, 27, 23, 15, 63] (by decide))
  have Z1613 := (m.lowC 31 0 [29, 27, 23, 15, 63] (by decide))
  have Z1647 := (m.upC 32 0 [33, 36, 0] (by decide))
  have Z1653 := (m.upC 32 0 [34, 36, 0] (by decide))
  have Z1656 := (m.upC 32 0 [34, 48, 0] (by decide))
  have Z1659 := (m.upC 32 0 [36, 48, 0] (by decide))
  have Z1670 := (m.upC 32 1 [33, 34, 0] (by decide))
  have Z1673 := (m.upC 32 1 [33, 36, 0] (by decide))
  have Z1679 := (m.upC 32 1 [34, 36, 0] (by decide))
  have Z1693 := (m.sepC 33 (by decide))
  have Z1721 := (m.upC 33 1 [32, 35, 41] (by decide))
  have Z1730 := (m.upC 33 1 [35, 37, 41] (by decide))
  have Z1733 := (m.upC 33 1 [35, 41, 49] (by decide))
  have Z1736 := (m.upC 33 1 [37, 41, 49] (by decide))
  have Z1746 := (m.sepC 34 (by decide))
  have Z1760 := (m.upC 34 0 [32, 42, 50] (by decide))
  have Z1763 := (m.upC 34 0 [38, 42, 50] (by decide))
  have Z1769 := (m.lowC 34 0 [35, 32, 38, 50, 2] (by decide))
  have Z1780 := (m.upC 34 1 [35, 42, 50] (by decide))
  have Z1789 := (m.upC 34 1 [38, 42, 50] (by decide))
  have Z1798 := (m.lowC 34 1 [32, 38, 42, 50, 2] (by decide))
  have Z1799 := (m.sepC 35 (by decide))
  have Z1830 := (m.upC 35 1 [34, 39, 43] (by decide))
  have Z1848 := (m.lowC 35 1 [34, 33, 39, 51, 3] (by decide))
  have Z1849 := (m.lowC 35 1 [34, 33, 43, 51, 3] (by decide))
  have Z1850 := (m.lowC 35 1 [34, 39, 43, 51, 3] (by decide))
  have Z1851 := (m.lowC 35 1 [33, 39, 43, 51, 3] (by decide))
  have Z1854 := (m.upC 36 0 [37, 38, 44] (by decide))
  have Z1860 := (m.upC 36 0 [37, 44, 52] (by decide))
  have Z1864 := (m.upC 36 0 [38, 32, 52] (by decide))
  have Z1866 := (m.upC 36 0 [38, 44, 52] (by decide))
  have Z1869 := (m.upC 36 0 [32, 44, 52] (by decide))
  have Z1900 := (m.lowC 36 1 [37, 38, 32, 44, 4] (by decide))
  have Z1901 := (m.lowC 36 1 [37, 38, 32, 52, 4] (by decide))
  have Z1909 := (m.upC 37 0 [36, 39, 5] (by decide))
  have Z1915 := (m.upC 37 0 [36, 53, 5] (by decide))
  have Z1921 := (m.upC 37 0 [39, 53, 5] (by decide))
  have Z1923 := (m.upC 37 0 [33, 45, 5] (by decide))
  have Z1925 := (m.upC 37 0 [45, 53, 5] (by decide))
  have Z1938 := (m.upC 37 1 [36, 33, 5] (by decide))
  have Z1944 := (m.upC 37 1 [39, 33, 5] (by decide))
  have Z1947 := (m.upC 37 1 [39, 53, 5] (by decide))
  have Z1950 := (m.upC 37 1 [33, 53, 5] (by decide))
  have Z1958 := (m.sepC 38 (by decide))
  have Z1962 := (m.upC 38 0 [39, 36, 6] (by decide))
  have Z1967 := (m.upC 38 0 [39, 46, 6] (by decide))
  have Z1968 := (m.upC 38 0 [39, 54, 6] (by decide))
  have Z1971 := (m.upC 38 0 [36, 34, 6] (by decide))
  have Z1974 := (m.upC 38 0 [36, 54, 6] (by decide))
  have Z1977 := (m.upC 38 0 [34, 54, 6] (by decide))
  have Z1978 := (m.upC 38 0 [46, 54, 6] (by decide))
  have Z1991 := (m.upC 38 1 [39, 34, 6] (by decide))
  have Z1993 := (m.upC 38 1 [39, 46, 6] (by decide))
  have Z1997 := (m.upC 38 1 [36, 34, 6] (by decide))
  have Z2000 := (m.upC 38 1 [36, 54, 6] (by decide))
  have Z2002 := (m.upC 38 1 [34, 46, 6] (by decide))
  have Z2003 := (m.upC 38 1 [34, 54, 6] (by decide))
  have Z2004 := (m.upC 38 1 [46, 54, 6] (by decide))
  have Z2011 := (m.sepC 39 (by decide))
  have Z2019 := (m.upC 39 0 [38, 47, 55] (by decide))
  have Z2025 := (m.upC 39 0 [37, 47, 55] (by decide))
  have Z2034 := (m.lowC 39 0 [38, 37, 35, 55, 7] (by decide))
  have Z2043 := (m.upC 39 1 [38, 35, 55] (by decide))
  have Z2054 := (m.upC 39 1 [35, 47, 55] (by decide))
  have Z2061 := (m.lowC 39 1 [38, 37, 47, 55, 7] (by decide))
  have Z2076 := (m.upC 40 0 [42, 44, 56] (by decide))
  have Z2078 := (m.upC 40 0 [42, 32, 56] (by decide))
  have Z2080 := (m.upC 40 0 [42, 56, 8] (by decide))
  have Z2081 := (m.upC 40 0 [44, 32, 56] (by decide))
  have Z2083 := (m.upC 40 0 [44, 56, 8] (by decide))
  have Z2086 := (m.lowC 40 0 [41, 42, 44, 32, 8] (by decide))
  have Z2117 := (m.sepC 41 (by decide))
  have Z2154 := (m.upC 41 1 [43, 45, 33] (by decide))
  have Z2161 := (m.upC 41 1 [45, 33, 9] (by decide))
  have Z2164 := (m.lowC 41 1 [40, 43, 45, 33, 57] (by decide))
  have Z2166 := (m.lowC 41 1 [40, 43, 45, 57, 9] (by decide))
  have Z2167 := (m.lowC 41 1 [40, 43, 33, 57, 9] (by decide))
  have Z2168 := (m.lowC 41 1 [40, 45, 33, 57, 9] (by decide))
  have Z2169 := (m.lowC 41 1 [43, 45, 33, 57, 9] (by decide))
  have Z2170 := (m.sepC 42 (by decide))
  have Z2177 := (m.upC 42 0 [43, 46, 10] (by decide))
  have Z2191 := (m.lowC 42 0 [43, 40, 46, 34, 58] (by decide))
  have Z2193 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
  have Z2194 := (m.lowC 42 0 [43, 40, 34, 58, 10] (by decide))
  have Z2195 := (m.lowC 42 0 [43, 46, 34, 58, 10] (by decide))
  have Z2196 := (m.lowC 42 0 [40, 46, 34, 58, 10] (by decide))
  have Z2214 := (m.upC 42 1 [46, 34, 10] (by decide))
  have Z2217 := (m.lowC 42 1 [43, 40, 46, 34, 58] (by decide))
  have Z2219 := (m.lowC 42 1 [43, 40, 46, 58, 10] (by decide))
  have Z2220 := (m.lowC 42 1 [43, 40, 34, 58, 10] (by decide))
  have Z2221 := (m.lowC 42 1 [43, 46, 34, 58, 10] (by decide))
  have Z2223 := (m.sepC 43 (by decide))
  have Z2229 := (m.upC 43 0 [42, 47, 59] (by decide))
  have Z2230 := (m.upC 43 0 [42, 47, 11] (by decide))
  have Z2233 := (m.upC 43 0 [42, 59, 11] (by decide))
  have Z2242 := (m.upC 43 0 [47, 59, 11] (by decide))
  have Z2245 := (m.lowC 43 0 [42, 41, 47, 35, 11] (by decide))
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
  have Z2285 := (m.upC 44 0 [45, 36, 12] (by decide))
  have Z2289 := (m.upC 44 0 [46, 40, 12] (by decide))
  have Z2294 := (m.upC 44 0 [40, 36, 12] (by decide))
  have Z2297 := (m.lowC 44 0 [45, 46, 40, 36, 60] (by decide))
  have Z2299 := (m.lowC 44 0 [45, 46, 40, 60, 12] (by decide))
  have Z2300 := (m.lowC 44 0 [45, 46, 36, 60, 12] (by decide))
  have Z2301 := (m.lowC 44 0 [45, 40, 36, 60, 12] (by decide))
  have Z2302 := (m.lowC 44 0 [46, 40, 36, 60, 12] (by decide))
  have Z2305 := (m.upC 44 1 [45, 46, 60] (by decide))
  have Z2324 := (m.lowC 44 1 [45, 46, 40, 36, 12] (by decide))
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
  have Z2358 := (m.upC 45 1 [44, 47, 61] (by decide))
  have Z2361 := (m.upC 45 1 [44, 41, 61] (by decide))
  have Z2366 := (m.upC 45 1 [47, 41, 37] (by decide))
  have Z2367 := (m.upC 45 1 [47, 41, 61] (by decide))
  have Z2368 := (m.upC 45 1 [47, 41, 13] (by decide))
  have Z2372 := (m.upC 45 1 [41, 37, 61] (by decide))
  have Z2374 := (m.upC 45 1 [41, 61, 13] (by decide))
  have Z2379 := (m.lowC 45 1 [44, 47, 37, 61, 13] (by decide))
  have Z2382 := (m.sepC 46 (by decide))
  have Z2383 := (m.upC 46 0 [47, 44, 42] (by decide))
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
  have Z2411 := (m.upC 46 1 [47, 44, 62] (by decide))
  have Z2413 := (m.upC 46 1 [47, 42, 38] (by decide))
  have Z2414 := (m.upC 46 1 [47, 42, 62] (by decide))
  have Z2415 := (m.upC 46 1 [47, 42, 14] (by decide))
  have Z2420 := (m.upC 46 1 [44, 42, 62] (by decide))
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
  have Z2469 := (m.upC 47 1 [46, 39, 63] (by decide))
  have Z2475 := (m.upC 47 1 [45, 39, 63] (by decide))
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
  have Z2505 := (m.upC 48 0 [52, 56, 32] (by decide))
  have Z2506 := (m.upC 48 0 [52, 56, 16] (by decide))
  have Z2511 := (m.lowC 48 0 [49, 50, 52, 32, 16] (by decide))
  have Z2541 := (m.sepC 49 (by decide))
  have Z2542 := (m.upC 49 0 [48, 51, 53] (by decide))
  have Z2548 := (m.upC 49 0 [48, 53, 17] (by decide))
  have Z2566 := (m.lowC 49 0 [48, 53, 57, 33, 17] (by decide))
  have Z2588 := (m.lowC 49 1 [48, 51, 53, 57, 33] (by decide))
  have Z2589 := (m.lowC 49 1 [48, 51, 53, 57, 17] (by decide))
  have Z2591 := (m.lowC 49 1 [48, 51, 57, 33, 17] (by decide))
  have Z2592 := (m.lowC 49 1 [48, 53, 57, 33, 17] (by decide))
  have Z2593 := (m.lowC 49 1 [51, 53, 57, 33, 17] (by decide))
  have Z2594 := (m.sepC 50 (by decide))
  have Z2601 := (m.upC 50 0 [51, 54, 18] (by decide))
  have Z2620 := (m.lowC 50 0 [48, 54, 58, 34, 18] (by decide))
  have Z2641 := (m.lowC 50 1 [51, 48, 54, 58, 34] (by decide))
  have Z2642 := (m.lowC 50 1 [51, 48, 54, 58, 18] (by decide))
  have Z2643 := (m.lowC 50 1 [51, 48, 54, 34, 18] (by decide))
  have Z2644 := (m.lowC 50 1 [51, 48, 58, 34, 18] (by decide))
  have Z2645 := (m.lowC 50 1 [51, 54, 58, 34, 18] (by decide))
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
  have Z2721 := (m.lowC 52 0 [53, 54, 48, 60, 36] (by decide))
  have Z2722 := (m.lowC 52 0 [53, 54, 48, 60, 20] (by decide))
  have Z2726 := (m.lowC 52 0 [54, 48, 60, 36, 20] (by decide))
  have Z2749 := (m.lowC 52 1 [53, 54, 48, 36, 20] (by decide))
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
  have Z2784 := (m.upC 53 1 [52, 49, 61] (by decide))
  have Z2790 := (m.upC 53 1 [55, 49, 61] (by decide))
  have Z2791 := (m.upC 53 1 [55, 49, 37] (by decide))
  have Z2792 := (m.upC 53 1 [55, 49, 21] (by decide))
  have Z2793 := (m.upC 53 1 [55, 61, 37] (by decide))
  have Z2794 := (m.upC 53 1 [55, 61, 21] (by decide))
  have Z2796 := (m.upC 53 1 [49, 61, 37] (by decide))
  have Z2797 := (m.upC 53 1 [49, 61, 21] (by decide))
  have Z2803 := (m.lowC 53 1 [52, 55, 61, 37, 21] (by decide))
  have Z2804 := (m.lowC 53 1 [52, 49, 61, 37, 21] (by decide))
  have Z2806 := (m.sepC 54 (by decide))
  have Z2807 := (m.upC 54 0 [55, 52, 50] (by decide))
  have Z2808 := (m.upC 54 0 [55, 52, 62] (by decide))
  have Z2809 := (m.upC 54 0 [55, 52, 38] (by decide))
  have Z2810 := (m.upC 54 0 [55, 52, 22] (by decide))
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
  have Z2834 := (m.upC 54 1 [55, 52, 62] (by decide))
  have Z2837 := (m.upC 54 1 [55, 50, 62] (by decide))
  have Z2838 := (m.upC 54 1 [55, 50, 38] (by decide))
  have Z2839 := (m.upC 54 1 [55, 50, 22] (by decide))
  have Z2856 := (m.lowC 54 1 [55, 52, 62, 38, 22] (by decide))
  have Z2859 := (m.sepC 55 (by decide))
  have Z2860 := (m.upC 55 0 [54, 53, 51] (by decide))
  have Z2863 := (m.upC 55 0 [54, 53, 23] (by decide))
  have Z2878 := (m.upC 55 0 [51, 39, 23] (by decide))
  have Z2883 := (m.lowC 55 0 [54, 53, 63, 39, 23] (by decide))
  have Z2893 := (m.upC 55 1 [54, 63, 39] (by decide))
  have Z2899 := (m.upC 55 1 [53, 63, 39] (by decide))
  have Z2906 := (m.lowC 55 1 [54, 53, 51, 63, 39] (by decide))
  have Z2907 := (m.lowC 55 1 [54, 53, 51, 63, 23] (by decide))
  have Z2908 := (m.lowC 55 1 [54, 53, 51, 39, 23] (by decide))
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
  have Z2935 := (m.upC 56 1 [58, 60] (by decide))
  have Z2939 := (m.upC 56 1 [60, 48] (by decide))
  have Z2940 := (m.upC 56 1 [60, 40] (by decide))
  have Z2947 := (m.upC 57 0 [56, 59, 61] (by decide))
  have Z2948 := (m.upC 57 0 [56, 59, 49] (by decide))
  have Z2950 := (m.upC 57 0 [56, 59, 25] (by decide))
  have Z2951 := (m.upC 57 0 [56, 61, 49] (by decide))
  have Z2953 := (m.upC 57 0 [56, 61, 25] (by decide))
  have Z2955 := (m.upC 57 0 [56, 49, 25] (by decide))
  have Z3052 := (m.sepC 59 (by decide))
  have Z3075 := (m.lowC 59 0 [58, 57, 63, 43, 27] (by decide))
  have Z3099 := (m.lowC 59 1 [58, 57, 63, 51, 43] (by decide))
  have Z3100 := (m.lowC 59 1 [58, 57, 63, 51, 27] (by decide))
  have Z3101 := (m.lowC 59 1 [58, 57, 63, 43, 27] (by decide))
  have Z3102 := (m.lowC 59 1 [58, 57, 51, 43, 27] (by decide))
  have Z3104 := (m.lowC 59 1 [57, 63, 51, 43, 27] (by decide))
  have Z3132 := (m.upC 60 1 [61, 62, 56] (by decide))
  have Z3136 := (m.upC 60 1 [61, 56, 52] (by decide))
  have Z3137 := (m.upC 60 1 [61, 56, 44] (by decide))
  have Z3138 := (m.upC 60 1 [61, 56, 28] (by decide))
  have Z3142 := (m.upC 60 1 [62, 56, 52] (by decide))
  have Z3143 := (m.upC 60 1 [62, 56, 44] (by decide))
  have Z3144 := (m.upC 60 1 [62, 56, 28] (by decide))
  have Z3148 := (m.upC 60 1 [56, 52, 44] (by decide))
  have Z3149 := (m.upC 60 1 [56, 52, 28] (by decide))
  have Z3150 := (m.upC 60 1 [56, 44, 28] (by decide))
  have Z3158 := (m.sepC 61 (by decide))
  have Z3176 := (m.upC 61 0 [57, 53, 29] (by decide))
  have Z3178 := (m.upC 61 0 [53, 45, 29] (by decide))
  have Z3179 := (m.lowC 61 0 [60, 63, 57, 53, 45] (by decide))
  have Z3180 := (m.lowC 61 0 [60, 63, 57, 53, 29] (by decide))
  have Z3181 := (m.lowC 61 0 [60, 63, 57, 45, 29] (by decide))
  have Z3182 := (m.lowC 61 0 [60, 63, 53, 45, 29] (by decide))
  have Z3184 := (m.lowC 61 0 [63, 57, 53, 45, 29] (by decide))
  have Z3186 := (m.upC 61 1 [60, 63, 53] (by decide))
  have Z3187 := (m.upC 61 1 [60, 63, 45] (by decide))
  have Z3198 := (m.upC 61 1 [63, 53, 45] (by decide))
  have Z3210 := (m.lowC 61 1 [63, 57, 53, 45, 29] (by decide))
  have Z3211 := (m.sepC 62 (by decide))
  have Z3231 := (m.upC 62 0 [54, 46, 30] (by decide))
  have Z3232 := (m.lowC 62 0 [63, 60, 58, 54, 46] (by decide))
  have Z3233 := (m.lowC 62 0 [63, 60, 58, 54, 30] (by decide))
  have Z3234 := (m.lowC 62 0 [63, 60, 58, 46, 30] (by decide))
  have Z3236 := (m.lowC 62 0 [63, 58, 54, 46, 30] (by decide))
  have Z3240 := (m.upC 62 1 [63, 60, 46] (by decide))
  have Z3262 := (m.lowC 62 1 [63, 58, 54, 46, 30] (by decide))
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
  have Z3313 := (m.lowC 63 1 [62, 61, 59, 47, 31] (by decide))
  have Z3314 := (m.lowC 63 1 [62, 61, 55, 47, 31] (by decide))
  have Z3315 := (m.lowC 63 1 [62, 59, 55, 47, 31] (by decide))
  have Z3317 := (m.bitC 0 0 (by decide))
  have Z3318 := (m.conC 0 (by decide))
  have Z3319 := (m.bitC 0 1 (by decide))
  have Z3320 := (m.conC 1 (by decide))
  have Z3321 := (m.bitC 0 2 (by decide))
  have Z3327 := (m.bitC 0 5 (by decide))
  have Z3331 := (m.conC 7 (by decide))
  have Z3333 := (m.conC 8 (by decide))
  have Z3337 := (m.conC 10 (by decide))
  have Z3339 := (m.conC 11 (by decide))
  have Z3341 := (m.conC 6 (by decide))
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
  have Z3412 := (m.bitC 9 0 (by decide))
  have Z3415 := (m.bitC 9 2 (by decide))
  have Z3417 := (m.bitC 9 3 (by decide))
  have Z3418 := (m.bitC 9 4 (by decide))
  have Z3432 := (m.bitC 11 0 (by decide))
  have Z3434 := (m.bitC 11 2 (by decide))
  have Z3437 := (m.bitC 11 4 (by decide))
  have Z3439 := (m.bitC 11 5 (by decide))
  have Z3441 := (m.bitC 12 0 (by decide))
  have Z3443 := (m.bitC 12 1 (by decide))
  have Z3445 := (m.bitC 12 2 (by decide))
  have Z3446 := (m.bitC 12 3 (by decide))
  have Z3469 := (m.bitC 15 0 (by decide))
  have Z3470 := (m.bitC 15 1 (by decide))
  have Z3472 := (m.bitC 15 3 (by decide))
  have Z3473 := (m.bitC 15 4 (by decide))
  have Z3488 := (m.bitC 17 0 (by decide))
  have Z3491 := (m.bitC 17 2 (by decide))
  have Z3495 := (m.bitC 17 4 (by decide))
  have Z3498 := (m.bitC 18 0 (by decide))
  have Z3508 := (m.bitC 19 0 (by decide))
  have Z3509 := (m.bitC 19 1 (by decide))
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
  have Z3596 := (m.bitC 28 5 (by decide))
  have Z3602 := (m.bitC 29 3 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3614 := (m.bitC 31 0 (by decide))
  have Z3615 := (m.bitC 31 1 (by decide))
  have Z3616 := (m.bitC 31 2 (by decide))
  have Z3619 := (m.bitC 31 5 (by decide))
  have Z3620 := (m.conC 11 (by decide))
  have Z3644 := (m.bitC 34 1 (by decide))
  have Z3645 := (m.bitC 34 2 (by decide))
  have Z3651 := (m.bitC 34 5 (by decide))
  have Z3690 := (m.bitC 39 1 (by decide))
  have Z3701 := (m.bitC 40 2 (by decide))
  have Z3716 := (m.bitC 42 0 (by decide))
  have Z3719 := (m.bitC 42 2 (by decide))
  have Z3721 := (m.bitC 42 3 (by decide))
  have Z3722 := (m.bitC 42 4 (by decide))
  have Z3724 := (m.bitC 42 5 (by decide))
  have Z3725 := (m.bitC 43 0 (by decide))
  have Z3733 := (m.bitC 44 0 (by decide))
  have Z3735 := (m.bitC 44 1 (by decide))
  have Z3737 := (m.bitC 44 2 (by decide))
  have Z3742 := (m.bitC 45 0 (by decide))
  have Z3746 := (m.bitC 45 3 (by decide))
  have Z3749 := (m.bitC 45 5 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3758 := (m.bitC 47 0 (by decide))
  have Z3759 := (m.bitC 47 1 (by decide))
  have Z3760 := (m.bitC 47 2 (by decide))
  have Z3762 := (m.bitC 47 4 (by decide))
  have Z3763 := (m.conC 10 (by decide))
  have Z3771 := (m.bitC 48 3 (by decide))
  have Z3775 := (m.bitC 49 0 (by decide))
  have Z3778 := (m.bitC 49 2 (by decide))
  have Z3787 := (m.bitC 50 2 (by decide))
  have Z3789 := (m.bitC 50 3 (by decide))
  have Z3792 := (m.bitC 50 5 (by decide))
  have Z3803 := (m.bitC 52 1 (by decide))
  have Z3806 := (m.bitC 52 3 (by decide))
  have Z3810 := (m.bitC 53 0 (by decide))
  have Z3816 := (m.bitC 53 4 (by decide))
  have Z3817 := (m.bitC 53 5 (by decide))
  have Z3818 := (m.bitC 54 0 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3824 := (m.bitC 54 4 (by decide))
  have Z3826 := (m.bitC 55 0 (by decide))
  have Z3829 := (m.bitC 55 3 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3832 := (m.bitC 55 5 (by decide))
  have Z3833 := (m.bitC 56 0 (by decide))
  have Z3835 := (m.bitC 56 1 (by decide))
  have Z3837 := (m.bitC 56 2 (by decide))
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
  have Z3931 := (m.pairC 1 0 55 0 (by decide))
  have Z3932 := (m.pairC 1 1 55 0 (by decide))
  have Z3933 := (m.pairC 1 0 59 0 (by decide))
  have Z3934 := (m.pairC 1 1 59 0 (by decide))
  have Z3935 := (m.pairC 1 0 61 0 (by decide))
  have Z3936 := (m.pairC 1 1 61 0 (by decide))
  have Z3937 := (m.pairC 1 0 62 0 (by decide))
  have Z3938 := (m.pairC 1 1 62 0 (by decide))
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
  have u125 := posOk (f:=f) (i:=125) ((cell (p:=z) (x:=60) (s:=1) (by decide) (by decide)).mpr h125)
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
  have u123 := (R u125 (R u121 Z2935 121) 125)
  have u113 := (R u125 (R u121 Z2939 121) 125)
  have u105 := (R u125 (R u121 Z2940 121) 125)
  have u5 := Z3893
  have u69 := Z3894
  have good : Claims4 f s2398605 := ⟨⟨⟨⟨⟨(R u1 Z9 1),(R u27 Z1385 27),Z2548,Z3778⟩,⟨(R u7 (R u6 Z319 6) 7),(R u1 Z1659 1),Z2808,Z3929⟩,⟨(R u70 Z674 70),(R Z2086 u42 42),(R (R Z3181 u61 61) u64 64),(R Z4015 u84 84)⟩,⟨(R u6 Z1074 6),Z2343,Z3472,Z4141⟩⟩,⟨⟨(R u6 (R u1 Z42 1) 6),Z1436,(R u52 Z2649 52),Z3833⟩,⟨(R u106 Z457 106),(R u100 Z1830 100),Z2839,Z3952⟩,⟨(R u32 Z745 32),(R (R Z2217 u105 105) u123 123),Z3292,(R Z4039 u84 84)⟩,⟨(R u71 Z1146 71),Z2388,Z3547,Z4157⟩⟩,⟨⟨(R u6 Z262 6),(R u32 Z1492 32),(R Z2721 u61 61),Z3878⟩,⟨Z528,(R u6 Z1925 6),(R u57 Z2918 57),Z3975⟩,⟨(R u65 Z830 65),(R u100 Z2257 100),Z3321,Z4059⟩,⟨(R u57 Z1225 57),Z2433,Z3602,(R u57 Z1225 57)⟩⟩,⟨⟨(R u7 Z295 7),(R u32 Z1544 32),Z2771,(R Z3905 u84 84)⟩,⟨Z590,(R u71 Z2000 71),(R (R Z3104 u116 116) u122 122),Z3999⟩,⟨Z957,Z2285,Z3386,Z4125⟩,⟨(R u27 Z1339 27),Z2482,Z3724,(R u27 Z1339 27)⟩⟩⟩,⟨⟨⟨(R (R u1 Z18 1) u5 5),Z1389,(R (R (R (R Z2591 u82 82) u113 113) u116 116) u122 122),Z3803⟩,⟨(R u71 (R u70 Z345 70) 71),Z1693,Z2814,Z3934⟩,⟨(R u7 Z694 7),(R (R u106 (R Z2166 u105 105) 106) u122 122),(R u125 Z3187 125),Z4023⟩,⟨(R u70 Z1099 70),(R u106 Z2356 106),Z3495,Z4145⟩⟩,⟨⟨(R u7 (R u1 Z89 1) 7),(R Z1453 u61 61),(R u52 Z2656 52),Z3858⟩,⟨Z468,(R (R u100 Z1851 100) u116 116),Z2863,Z3962⟩,⟨(R u32 Z758 32),Z2223,Z3298,(R Z4043 u84 84)⟩,⟨(R u71 Z1155 71),Z2396,Z3566,Z4161⟩⟩,⟨⟨(R u70 Z273 70),(R u32 Z1497 32),Z2753,Z3882⟩,⟨Z540,(R u70 Z1950 70),(R u57 Z2947 57),Z3979⟩,⟨Z858,(R u106 Z2261 106),Z3337,Z4080⟩,⟨(R u57 (R u27 Z1232 27) 57),Z2439,Z3616,(R u57 (R u27 Z1232 27) 57)⟩⟩,⟨⟨(R u71 Z302 71),(R u27 Z1552 27),Z2784,Z3911⟩,⟨(R Z602 u5 5),Z2011,(R u125 (R u121 Z3138 121) 125),Z4003⟩,⟨Z1013,(R Z2299 u61 61),Z3417,Z4129⟩,⟨(R (R u27 Z1347 27) u59 59),Z2486,Z3737,(R (R u27 Z1347 27) u59 59)⟩⟩⟩,⟨⟨⟨(R u65 Z25 65),(R u32 Z1393 32),(R u52 Z2601 52),Z3817⟩,⟨(R u1 Z386 1),(R u106 Z1736 106),Z2821,Z3938⟩,⟨(R u7 Z701 7),Z2170,Z3231,Z4027⟩,⟨(R u7 Z1120 7),(R u106 Z2367 106),Z3517,Z4149⟩⟩,⟨⟨(R u71 (R u65 Z115 65) 71),(R u32 Z1483 32),(R u52 Z2665 52),Z3863⟩,⟨Z481,Z1866,Z2899,Z3966⟩,⟨(R Z789 u96 96),Z2242,Z3307,(R Z4047 u84 84)⟩,⟨(R u32 Z1172 32),Z2409,Z3575,Z4165⟩⟩,⟨⟨(R u70 Z278 70),(R u32 (R u27 Z1535 27) 32),Z2759,Z3886⟩,⟨Z553,(R u7 Z1968 7),(R u57 Z2953 57),Z3983⟩,⟨Z898,(R u106 Z2265 106),Z3373,Z4084⟩,⟨Z1291,(R Z2458 u64 64),Z3645,Z1291⟩⟩,⟨⟨(R u71 Z310 71),(R (R u32 Z1609 32) u64 64),Z2793,Z3921⟩,⟨(R u6 Z638 6),(R u100 Z2043 100),(R u125 (R u121 Z3148 121) 125),Z4007⟩,⟨(R Z1027 u5 5),(R u125 Z2305 125),Z3437,Z4133⟩,⟨(R u27 Z1377 27),(R u57 Z2496 57),Z3756,(R u27 Z1377 27)⟩⟩⟩,⟨⟨⟨Z35,(R (R (R Z1422 u84 84) u91 91) u96 96),(R (R Z2643 u113 113) u116 116),Z3826⟩,⟨Z424,(R Z1769 u36 36),Z2833,(R Z3946 u84 84)⟩,⟨(R u71 Z727 71),(R Z2194 u59 59),(R (R Z3236 u59 59) u64 64),Z4031⟩,⟨(R u7 Z1127 7),Z2379,Z3524,Z4153⟩⟩,⟨⟨(R Z188 u84 84),Z1487,Z2707,Z3873⟩,⟨Z507,(R u6 Z1909 6),(R Z2910 u116 116),Z3971⟩,⟨(R u1 Z802 1),(R u106 Z2252 106),Z3317,Z4055⟩,⟨Z1186,Z2415,Z3589,Z1186⟩⟩,⟨⟨(R u7 Z287 7),(R u32 (R u27 Z1539 27) 32),Z2764,Z3900⟩,⟨Z575,(R u7 Z1978 7),(R (R (R Z3099 u116 116) u122 122) u123 123),Z3995⟩,⟨Z921,(R u100 Z2269 100),Z3380,Z4088⟩,⟨Z1295,Z2464,Z3716,Z1295⟩⟩,⟨⟨(R u71 (R Z314 u69 69) 71),(R (R u32 Z1613 32) u64 64),Z2803,Z3925⟩,⟨(R u6 Z651 6),(R u57 Z2078 57),Z3176,Z4011⟩,⟨(R u6 Z1067 6),Z2332,Z3445,Z4137⟩,⟨(R u32 (R u27 Z1381 27) 32),(R u57 Z2506 57),Z3762,(R u32 (R u27 Z1381 27) 32)⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z11 1),(R u32 Z1386 32),Z2566,Z3787⟩,⟨(R u71 (R u70 Z342 70) 71),(R u65 Z1670 65),Z2809,Z3931⟩,⟨Z686,(R u106 Z2154 106),(R (R Z3182 u61 61) u64 64),Z4016⟩,⟨(R u6 Z1076 6),Z2345,Z3473,Z4142⟩⟩,⟨⟨(R u70 (R u65 Z62 65) 70),(R Z1450 u61 61),(R u52 Z2651 52),Z3835⟩,⟨(R u106 Z460 106),(R (R u100 Z1848 100) u116 116),Z2856,Z3959⟩,⟨(R u32 Z749 32),(R (R Z2219 u105 105) u123 123),Z3293,(R Z4040 u84 84)⟩,⟨(R u71 Z1148 71),Z2390,Z3550,Z4158⟩⟩,⟨⟨(R u6 (R Z264 u5 5) 6),(R u32 Z1493 32),(R Z2722 u61 61),Z3879⟩,⟨Z530,(R u70 Z1938 70),(R u57 Z2927 57),Z3976⟩,⟨Z847,(R u100 Z2258 100),Z3327,Z4060⟩,⟨(R u57 Z1226 57),Z2434,Z3613,(R u57 Z1226 57)⟩⟩,⟨⟨(R u7 Z296 7),(R u27 Z1547 27),Z2776,(R Z3906 u84 84)⟩,⟨Z596,(R u71 Z2002 71),(R u125 (R u121 Z3132 121) 125),Z4000⟩,⟨(R u52 Z958 52),Z2289,Z3388,Z4126⟩,⟨(R (R u27 Z1344 27) u59 59),Z2483,Z3725,(R (R u27 Z1344 27) u59 59)⟩⟩⟩,⟨⟨⟨(R u65 Z21 65),Z1390,(R (R (R Z2592 u82 82) u113 113) u122 122),Z3806⟩,⟨(R u1 Z373 1),(R u106 (R u100 Z1721 100) 106),Z2815,Z3935⟩,⟨(R u7 Z695 7),(R (R u106 (R Z2167 u105 105) 106) u122 122),Z3198,Z4024⟩,⟨(R u7 Z1113 7),Z2358,Z3498,Z4146⟩⟩,⟨⟨(R u7 (R u1 Z99 1) 7),(R Z1454 u61 61),(R u52 Z2658 52),Z3859⟩,⟨Z474,Z1854,(R u52 Z2878 52),Z3963⟩,⟨Z761,Z2229,Z3301,(R Z4044 u84 84)⟩,⟨(R u71 Z1156 71),Z2398,Z3570,Z4162⟩⟩,⟨⟨(R u70 Z274 70),Z1499,Z2754,Z3883⟩,⟨Z543,Z1958,(R u57 Z2948 57),Z3980⟩,⟨Z860,(R u106 Z2262 106),Z3339,Z4081⟩,⟨(R u57 Z1235 57),Z2448,Z3619,(R u57 Z1235 57)⟩⟩,⟨⟨(R u71 Z303 71),(R u27 Z1553 27),Z2790,Z3912⟩,⟨(R Z627 u69 69),Z2019,(R u125 (R u121 Z3142 121) 125),Z4004⟩,⟨Z1019,(R Z2300 u61 61),Z3418,Z4130⟩,⟨(R (R u27 Z1348 27) u59 59),Z2487,Z3742,(R (R u27 Z1348 27) u59 59)⟩⟩⟩,⟨⟨⟨(R u65 Z26 65),(R u32 Z1394 32),(R Z2620 u59 59),Z3818⟩,⟨(R u65 Z396 65),Z1746,Z2823,Z3943⟩,⟨(R u7 Z703 7),Z2177,(R (R (R Z3232 u59 59) u61 61) u64 64),Z4028⟩,⟨(R u7 Z1122 7),(R u106 Z2368 106),Z3519,Z4150⟩⟩,⟨⟨(R u71 (R u65 Z125 65) 71),(R u32 Z1484 32),Z2700,Z3864⟩,⟨(R u27 Z484 27),Z1869,(R Z2906 u116 116),Z3967⟩,⟨Z792,(R (R Z2245 u36 36) u42 42),(R Z3313 u96 96),Z4049⟩,⟨(R u32 Z1174 32),Z2411,Z3577,Z4166⟩⟩,⟨⟨(R u70 (R Z280 u69 69) 70),(R u32 Z1536 32),Z2760,Z3895⟩,⟨Z554,(R u7 Z1971 7),(R u57 Z2955 57),Z3984⟩,⟨(R u27 Z900 27),(R u100 Z2266 100),Z3375,Z4085⟩,⟨Z1292,(R Z2459 u64 64),Z3651,Z1292⟩⟩,⟨⟨(R u71 Z311 71),(R (R u32 Z1610 32) u64 64),Z2794,Z3922⟩,⟨(R u6 Z642 6),(R u100 Z2054 100),(R u125 (R u121 Z3149 121) 125),Z4008⟩,⟨Z1057,(R Z2324 u105 105),Z3439,Z4134⟩,⟨(R u27 Z1378 27),(R u57 Z2497 57),Z3758,(R u27 Z1378 27)⟩⟩⟩,⟨⟨⟨(R u6 (R u1 Z36 1) 6),(R (R (R Z1423 u84 84) u91 91) u96 96),(R (R (R Z2644 u113 113) u116 116) u123 123),Z3829⟩,⟨Z433,(R u100 Z1780 100),Z2834,Z3947⟩,⟨(R u71 Z730 71),(R Z2195 u59 59),(R u125 Z3240 125),(R Z4032 u84 84)⟩,⟨(R u7 Z1129 7),Z2382,Z3531,Z4154⟩⟩,⟨⟨(R u6 Z255 6),Z1488,Z2710,Z3874⟩,⟨(R Z521 u91 91),(R u6 Z1915 6),(R Z2911 u116 116),Z3972⟩,⟨(R u1 Z804 1),(R u106 Z2253 106),Z3318,Z4056⟩,⟨(R (R Z1210 u84 84) u96 96),Z2420,Z3591,(R (R Z1210 u84 84) u96 96)⟩⟩,⟨⟨(R u7 Z292 7),(R u32 (R u27 Z1540 27) 32),Z2767,Z3901⟩,⟨Z577,(R u71 Z1991 71),(R (R (R Z3100 u116 116) u122 122) u123 123),Z3996⟩,⟨(R (R Z945 u84 84) u91 91),Z2276,Z3382,Z4089⟩,⟨(R (R (R (R Z1317 u82 82) u89 89) u94 94) u122 122),Z2466,Z3719,(R (R (R (R Z1317 u82 82) u89 89) u94 94) u122 122)⟩⟩,⟨⟨(R u7 (R u6 Z316 6) 7),(R u1 Z1647 1),Z2804,Z3926⟩,⟨(R u6 Z653 6),(R u57 Z2080 57),Z3178,Z4012⟩,⟨(R u6 Z1069 6),Z2333,Z3446,Z4138⟩,⟨(R u32 (R u27 Z1382 27) 32),Z2511,Z3763,(R u32 (R u27 Z1382 27) 32)⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z15 1),(R u32 Z1387 32),(R (R (R Z2588 u113 113) u116 116) u122 122),Z3789⟩,⟨(R u71 (R u70 Z343 70) 71),(R u65 Z1673 65),Z2810,Z3932⟩,⟨(R u7 Z688 7),(R u106 Z2161 106),(R Z3184 u64 64),Z4018⟩,⟨(R u6 Z1077 6),(R Z2351 u42 42),Z3488,Z4143⟩⟩,⟨⟨(R u70 (R u65 Z66 65) 70),(R Z1451 u61 61),(R u52 Z2652 52),Z3837⟩,⟨(R u106 Z463 106),(R (R u100 Z1849 100) u116 116),Z2859,Z3960⟩,⟨(R u32 Z751 32),(R (R Z2220 u105 105) u123 123),Z3295,(R Z4041 u84 84)⟩,⟨(R u71 Z1152 71),Z2392,Z3563,Z4159⟩⟩,⟨⟨(R u70 Z271 70),(R u32 Z1494 32),(R Z2726 u61 61),Z3880⟩,⟨Z534,(R u70 Z1944 70),(R u57 Z2928 57),Z3977⟩,⟨Z854,Z2259,Z3331,Z4061⟩,⟨(R u57 (R u27 Z1229 27) 57),Z2435,Z3614,(R u57 (R u27 Z1229 27) 57)⟩⟩,⟨⟨(R u7 (R Z298 u5 5) 7),Z1549,Z2780,Z3907⟩,⟨Z599,(R u71 Z2003 71),(R u125 (R u121 Z3136 121) 125),Z4001⟩,⟨(R u52 Z964 52),Z2294,Z3412,Z4127⟩,⟨(R (R u27 Z1345 27) u59 59),Z2484,Z3733,(R (R u27 Z1345 27) u59 59)⟩⟩⟩,⟨⟨⟨(R u65 Z22 65),Z1391,(R (R (R Z2593 u82 82) u116 116) u122 122),Z3810⟩,⟨(R u1 Z377 1),(R u106 (R u100 Z1730 100) 106),Z2817,Z3936⟩,⟨(R u7 Z697 7),(R (R u106 (R Z2168 u105 105) 106) u122 122),(R (R Z3210 u94 94) u122 122),Z4025⟩,⟨(R u7 Z1116 7),(R u106 Z2361 106),Z3508,Z4147⟩⟩,⟨⟨(R u7 (R u1 Z100 1) 7),(R (R Z1475 u89 89) u94 94),(R u52 Z2660 52),Z3860⟩,⟨(R u27 Z477 27),Z1860,(R Z2883 u64 64),Z3964⟩,⟨Z778,Z2230,Z3302,(R Z4045 u84 84)⟩,⟨Z1163,Z2399,Z3572,Z4163⟩⟩,⟨⟨(R u70 Z276 70),Z1500,Z2755,Z3884⟩,⟨Z550,(R u7 Z1962 7),(R u57 Z2950 57),(R Z3981 u84 84)⟩,⟨Z863,(R u106 (R u100 Z2263 100) 106),Z3341,Z4082⟩,⟨Z1269,Z2453,Z3620,Z1269⟩⟩,⟨⟨(R u71 Z308 71),(R (R Z1581 u91 91) u96 96),Z2791,Z3919⟩,⟨Z633,Z2025,(R u125 (R u121 Z3143 121) 125),Z4005⟩,⟨Z1022,(R Z2301 u61 61),Z3432,Z4131⟩,⟨Z1375,(R u57 Z2490 57),Z3746,Z1375⟩⟩⟩,⟨⟨⟨(R u65 Z27 65),Z1395,(R (R (R Z2641 u113 113) u116 116) u123 123),Z3823⟩,⟨(R u65 Z399 65),Z1760,Z2824,Z3944⟩,⟨(R u71 Z717 71),(R Z2191 u59 59),(R (R (R Z3233 u59 59) u61 61) u64 64),Z4029⟩,⟨(R u7 Z1124 7),(R u106 Z2372 106),Z3521,Z4151⟩⟩,⟨⟨(R u71 (R u65 Z126 65) 71),(R u32 Z1485 32),Z2703,Z3866⟩,⟨(R u27 Z490 27),(R Z1900 u69 69),(R Z2907 u116 116),Z3968⟩,⟨(R u1 Z795 1),(R u106 Z2250 106),(R Z3314 u96 96),Z4053⟩,⟨(R u32 Z1178 32),Z2413,Z3578,Z4167⟩⟩,⟨⟨(R u7 Z285 7),(R u32 Z1537 32),Z2761,Z3896⟩,⟨Z555,(R u7 Z1974 7),Z3052,Z3987⟩,⟨(R u27 Z903 27),(R u100 Z2267 100),Z3376,Z4086⟩,⟨Z1293,(R Z2460 u64 64),Z3690,Z1293⟩⟩,⟨⟨(R u71 Z312 71),(R (R u32 Z1611 32) u64 64),Z2796,Z3923⟩,⟨(R u6 Z647 6),Z2061,(R u125 (R u121 Z3150 121) 125),Z4009⟩,⟨(R u6 Z1060 6),Z2329,Z3441,Z4135⟩,⟨(R u27 Z1379 27),(R u57 Z2499 57),Z3759,(R u27 Z1379 27)⟩⟩⟩,⟨⟨⟨(R u6 (R u1 Z40 1) 6),(R (R (R Z1426 u84 84) u91 91) u96 96),(R (R Z2645 u116 116) u123 123),Z3830⟩,⟨(R Z443 u42 42),Z1789,Z2837,Z3948⟩,⟨(R u71 Z732 71),(R Z2196 u59 59),(R Z3262 u123 123),(R Z4034 u84 84)⟩,⟨(R u7 Z1130 7),Z2383,Z3545,Z4155⟩⟩,⟨⟨(R u6 Z256 6),Z1490,Z2712,Z3875⟩,⟨(R Z526 u91 91),(R u6 Z1921 6),(R u57 Z2916 57),Z3973⟩,⟨(R u1 Z806 1),(R u100 Z2254 100),Z3319,Z4057⟩,⟨(R u57 (R u27 Z1220 27) 57),Z2430,Z3593,(R u57 (R u27 Z1220 27) 57)⟩⟩,⟨⟨(R u7 Z293 7),(R u32 (R u27 Z1541 27) 32),Z2768,Z3903⟩,⟨Z579,(R u71 Z1993 71),(R (R Z3101 u122 122) u123 123),Z3997⟩,⟨Z952,Z2280,Z3384,Z4123⟩,⟨(R (R (R Z1318 u89 89) u94 94) u122 122),Z2469,Z3721,(R (R (R Z1318 u89 89) u94 94) u122 122)⟩⟩,⟨⟨(R u7 (R u6 Z317 6) 7),(R u1 Z1653 1),Z2806,Z3927⟩,⟨(R u70 Z664 70),(R u57 Z2081 57),(R (R Z3179 u61 61) u64 64),Z4013⟩,⟨(R u6 Z1071 6),Z2337,Z3469,Z4139⟩,⟨(R u27 Z1383 27),Z2541,Z3771,(R u27 Z1383 27)⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z16 1),(R u32 Z1388 32),(R (R (R (R Z2589 u82 82) u113 113) u116 116) u122 122),Z3792⟩,⟨(R u71 (R u70 Z344 70) 71),(R u65 Z1679 65),Z2811,Z3933⟩,⟨(R u7 Z691 7),(R (R u106 (R Z2164 u105 105) 106) u122 122),(R u125 Z3186 125),Z4022⟩,⟨Z1079,(R Z2354 u42 42),Z3491,Z4144⟩⟩,⟨⟨(R u70 (R u65 Z68 65) 70),(R Z1452 u61 61),(R u52 Z2654 52),Z3854⟩,⟨(R u106 Z466 106),(R (R u100 Z1850 100) u116 116),(R u52 Z2860 52),Z3961⟩,⟨(R u32 Z755 32),(R Z2221 u123 123),Z3296,(R Z4042 u84 84)⟩,⟨(R u71 Z1153 71),Z2394,Z3564,Z4160⟩⟩,⟨⟨(R u70 Z272 70),(R u32 Z1496 32),(R Z2749 u113 113),Z3881⟩,⟨Z537,(R u70 Z1947 70),(R (R (R u57 Z2929 57) u59 59) u61 61),Z3978⟩,⟨Z856,(R u106 (R u100 Z2260 100) 106),Z3333,Z4062⟩,⟨(R u57 (R u27 Z1231 27) 57),Z2436,Z3615,(R u57 (R u27 Z1231 27) 57)⟩⟩,⟨⟨(R u71 Z301 71),Z1550,Z2781,Z3908⟩,⟨(R Z601 u5 5),(R u71 Z2004 71),(R u125 (R u121 Z3137 121) 125),Z4002⟩,⟨Z972,(R Z2297 u61 61),Z3415,Z4128⟩,⟨(R (R u27 Z1346 27) u59 59),Z2485,Z3735,(R (R u27 Z1346 27) u59 59)⟩⟩⟩,⟨⟨⟨(R u65 Z23 65),(R u32 Z1392 32),Z2594,Z3816⟩,⟨(R u1 Z379 1),(R u106 (R u100 Z1733 100) 106),Z2820,Z3937⟩,⟨(R u7 Z700 7),(R (R u106 Z2169 106) u122 122),Z3211,Z4026⟩,⟨(R u7 Z1118 7),(R u106 Z2366 106),Z3509,Z4148⟩⟩,⟨⟨(R u7 (R u1 Z101 1) 7),(R u32 Z1482 32),(R u52 Z2662 52),Z3861⟩,⟨(R u27 Z480 27),Z1864,Z2893,Z3965⟩,⟨(R Z786 u96 96),Z2233,Z3304,(R Z4046 u84 84)⟩,⟨(R u32 Z1168 32),Z2401,Z3574,Z4164⟩⟩,⟨⟨(R u70 Z277 70),Z1506,Z2758,Z3885⟩,⟨Z552,(R u7 Z1967 7),(R u57 Z2951 57),(R Z3982 u84 84)⟩,⟨Z868,(R u106 (R u100 Z2264 100) 106),Z3372,Z4083⟩,⟨Z1290,(R Z2456 u64 64),Z3644,Z1290⟩⟩,⟨⟨(R u71 Z309 71),(R u32 Z1601 32),Z2792,Z3920⟩,⟨(R u6 Z635 6),(R Z2034 u36 36),(R u125 (R u121 Z3144 121) 125),Z4006⟩,⟨(R Z1025 u5 5),(R Z2302 u61 61),Z3434,Z4132⟩,⟨(R u32 (R u27 Z1376 27) 32),(R u57 Z2493 57),Z3749,(R u32 (R u27 Z1376 27) 32)⟩⟩⟩,⟨⟨⟨(R (R u65 Z34 65) u69 69),Z1417,(R (R (R Z2642 u113 113) u116 116) u123 123),Z3824⟩,⟨Z421,Z1763,Z2829,(R Z3945 u84 84)⟩,⟨(R u71 Z721 71),(R Z2193 u59 59),(R (R (R Z3234 u59 59) u61 61) u64 64),Z4030⟩,⟨(R u7 Z1126 7),(R u106 Z2374 106),Z3522,Z4152⟩⟩,⟨⟨(R u71 (R u65 Z127 65) 71),Z1486,Z2704,Z3868⟩,⟨(R u27 Z493 27),(R Z1901 u69 69),(R Z2908 u116 116),Z3969⟩,⟨(R u1 Z798 1),(R u106 (R u100 Z2251 100) 106),(R Z3315 u96 96),Z4054⟩,⟨(R u32 Z1181 32),Z2414,Z3579,(R u32 Z1181 32)⟩⟩,⟨⟨(R u7 Z286 7),(R u32 Z1538 32),Z2762,Z3897⟩,⟨Z567,(R u7 Z1977 7),(R (R Z3075 u59 59) u64 64),Z3988⟩,⟨(R u27 Z907 27),Z2268,Z3378,Z4087⟩,⟨Z1294,(R Z2461 u64 64),Z3701,Z1294⟩⟩,⟨⟨(R u71 Z313 71),(R (R u32 Z1612 32) u64 64),Z2797,Z3924⟩,⟨(R u6 Z648 6),(R u57 Z2076 57),Z3158,Z4010⟩,⟨(R u6 Z1063 6),Z2331,Z3443,Z4136⟩,⟨(R u32 (R u27 Z1380 27) 32),(R u57 Z2505 57),Z3760,(R u32 (R u27 Z1380 27) 32)⟩⟩⟩,⟨⟨⟨(R u6 (R u1 Z41 1) 6),Z1428,(R u52 Z2648 52),Z3832⟩,⟨(R Z446 u42 42),Z1798,Z2838,Z3951⟩,⟨Z739,Z2214,Z3291,(R Z4038 u84 84)⟩,⟨(R u71 Z1142 71),Z2385,Z3546,Z4156⟩⟩,⟨⟨(R u6 Z257 6),Z1491,Z2713,Z3876⟩,⟨Z527,(R u6 Z1923 6),(R u57 Z2917 57),Z3974⟩,⟨(R u1 Z811 1),Z2255,Z3320,Z4058⟩,⟨(R u57 Z1223 57),Z2432,Z3596,(R u57 Z1223 57)⟩⟩,⟨⟨(R u7 Z294 7),(R u32 Z1543 32),Z2770,Z3904⟩,⟨Z580,(R u71 Z1997 71),(R (R (R Z3102 u116 116) u122 122) u123 123),Z3998⟩,⟨(R u52 Z955 52),Z2283,Z3385,Z4124⟩,⟨(R (R (R (R Z1320 u82 82) u89 89) u94 94) u122 122),Z2475,Z3722,(R (R (R (R Z1320 u82 82) u89 89) u94 94) u122 122)⟩⟩,⟨⟨(R u7 (R u6 Z318 6) 7),(R u1 Z1656 1),Z2807,Z3928⟩,⟨(R u70 Z670 70),(R u57 Z2083 57),(R (R Z3180 u61 61) u64 64),Z4014⟩,⟨(R u6 Z1073 6),Z2339,Z3470,Z4140⟩,⟨(R u27 Z1384 27),(R u52 Z2542 52),Z3775,(R u27 Z1384 27)⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p2398605 ok2398605)
