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
private def s2474535 : Store4 := (node (node (node (node (node (lf 286725) (lf 7583703087) (lf 6376103969) (lf 3457357)) (node (lf 270353) (lf 499741) (lf 69826438324271) (lf 3539327)) (node (lf 120407194820755) (lf 1468216364241534982) (lf 140754468700348) (lf 12215001142)) (node (lf 98967590576260) (lf 14765719700) (lf 3473689) (lf 131956025983066))) (node (node (lf 1351813) (lf 417811) (lf 1958087) (lf 3440993)) (node (lf 10403111059) (lf 103915929829532) (lf 9445818464107210014928) (lf 14630469637)) (node (lf 14832378013) (lf 6241787981) (lf 140754602934462) (lf 17046839422)) (node (lf 101716705222821) (lf 52233044189259) (lf 3457321) (lf 138555109113976))) (node (node (lf 237585) (lf 11437512784544503480342) (lf 13355992209000575352874) (lf 3408241)) (node (lf 30238247673875) (lf 8523341879) (lf 25233924214) (lf 1187975)) (node (lf 12819095707) (lf 6376005711) (lf 3260675) (lf 11275108392)) (node (lf 3288703013) (lf 122060489179290) (lf 3473717) (lf 3288703013))) (node (node (lf 385041) (lf 833265998702641304) (lf 68726792429645) (lf 3539321)) (node (lf 1261021641035644936) (lf 175925887369248) (lf 8523833451) (lf 1106026)) (node (lf 3422855203) (lf 5436465225) (lf 3326221) (lf 119858981978166)) (node (lf 4228259887) (lf 1826911) (lf 3506497) (lf 4228259887)))) (node (node (node (lf 548899) (lf 91882494582086001678942224) (lf 193520355475488) (lf 3227987)) (node (lf 1319057) (lf 8389107765) (lf 16175194287) (lf 1089553)) (node (lf 6241361947) (lf 1477220814650114056) (lf 69826975227967) (lf 14630920282)) (node (lf 10846928735012546469894) (lf 14967054487) (lf 3195163) (lf 868452))) (node (node (lf 188423) (lf 1387137825643986964) (lf 16712081641) (lf 3539297)) (node (lf 29139004465171) (lf 1564735) (lf 9445818464106941382832) (lf 868357)) (node (lf 2214846491) (lf 100344827939109294114947140) (lf 141304358969585) (lf 10201137176)) (node (lf 8560118005452542083208) (lf 51133398212635) (lf 3260715) (lf 8560118005452542083208))) (node (node (lf 630829) (lf 101167352037526) (lf 62129722712141) (lf 3506545)) (node (lf 100615582834835) (lf 69823216672799) (lf 3080313) (lf 11275395112)) (node (lf 14966841503) (lf 6375989319) (lf 3449251) (lf 138549740404776)) (node (lf 7315365933) (lf 6241869853) (lf 3408183) (lf 7315365933))) (node (node (lf 9961593105864873607174) (lf 1116994424494424216) (lf 139104396091565) (lf 3391869)) (node (lf 119309428007063) (lf 5570617411) (lf 1007723) (lf 16644104312)) (node (lf 29139809902627) (lf 62127843418185) (lf 3260687) (lf 136351656640566)) (node (lf 4228243495) (lf 8523604047) (lf 3178821) (lf 4228243495)))) (node (node (node (lf 9798992004) (lf 3691421747) (lf 59930162274341) (lf 3440987)) (node (lf 1543675923) (lf 4094074909) (lf 17114718383) (lf 11274616837)) (node (lf 4093878293) (lf 58829979623499) (lf 14093884496544902398014) (lf 1187946)) (node (lf 1384489) (lf 14497136790) (lf 3178789) (lf 17046683748))) (node (node (lf 1237127) (lf 101167217803412) (lf 136355549880488) (lf 3457381)) (node (lf 99516071190675) (lf 1040447) (lf 1007699) (lf 16643981317)) (node (lf 2080595991) (lf 15906480331) (lf 141304291852528) (lf 131951596797976)) (node (lf 7181033515) (lf 104576584825608357357961290) (lf 3178801) (lf 7181033515))) (node (node (lf 1679505) (lf 136901614297269) (lf 59930565189677) (lf 3424627)) (node (lf 12282175639) (lf 139650796011694) (lf 140754200363224) (lf 12214919222)) (node (lf 270367) (lf 14966989007) (lf 3383707) (lf 119858847760436)) (node (lf 15906250925) (lf 8389369885) (lf 3440955) (lf 15906250925))) (node (node (lf 1433735) (lf 11585104751533025017898) (lf 138554371571884) (lf 3506557)) (node (lf 7969822186296669536392) (lf 55530236715075) (lf 1711436586065690716) (lf 17046757502)) (node (lf 55528357437477) (lf 114912791199888) (lf 3227925) (lf 819272)) (node (lf 12819243183) (lf 12913288357382577569822) (lf 3408201) (lf 12819243183)))) (node (node (node (lf 303109) (lf 450611) (lf 1603340847750348836) (lf 3318163)) (node (lf 1812127763) (lf 68723570810925) (lf 1657386792662171696) (lf 12214255621)) (node (lf 12684861595) (lf 13826097355) (lf 141304358756543) (lf 16644186232)) (node (lf 1333091880732508196) (lf 16711884953) (lf 3227943) (lf 17046683754))) (node (node (lf 40134926082057) (lf 34638307581975) (lf 61030076604459) (lf 3309933)) (node (lf 12147957909) (lf 8523341871) (lf 8523817079) (lf 17046683653)) (node (lf 6375858207) (lf 15906480325) (lf 3195139) (lf 98967321215016)) (node (lf 1417261) (lf 104576584825607806998102042) (lf 3309873) (lf 1417261))) (node (node (lf 1679517) (lf 101716973658265) (lf 62129722662989) (lf 3424633)) (node (lf 1253401) (lf 4094042145) (lf 8523849851) (lf 14630838362)) (node (lf 270361) (lf 16040845519) (lf 3195149) (lf 136351522422836)) (node (lf 8707709976289488486564) (lf 14832853149) (lf 3375425) (lf 8707709976289488486564))) (node (node (lf 1695919) (lf 11585104751532353863706) (lf 62129856929839) (lf 3408255)) (node (lf 6107144219) (lf 11953940561512599404548) (lf 1711436585126035516) (lf 11275477032)) (node (lf 88255274378863047984037892) (lf 14832836757) (lf 3227927) (lf 16912449608)) (node (lf 16040583343) (lf 17114587343) (lf 3539273) (lf 16040583343))))) (node (node (node (node (lf 155655) (lf 3288703017) (lf 6376005665) (lf 3490125)) (node (lf 401425) (lf 1024061) (lf 13503584177088541343790) (lf 1105925)) (node (lf 86871888846994) (lf 1695943) (lf 139104060407996) (lf 589841)) (node (lf 1368103) (lf 14497120404) (lf 3490073) (lf 136354072559706))) (node (node (lf 1613957) (lf 1482805) (lf 1630375) (lf 3473761)) (node (lf 84672462880915) (lf 138551150149804) (lf 9445818464107210014896) (lf 14630821978)) (node (lf 12684861589) (lf 7315529805) (lf 140203706269886) (lf 92369177608216)) (node (lf 128105521160357) (lf 52233044189211) (lf 3506473) (lf 139654620758136))) (node (node (lf 368657) (lf 105015777091751) (lf 1941613) (lf 3441009)) (node (lf 30238650343447) (lf 8523341871) (lf 25233924214) (lf 10200743943)) (node (lf 14966579355) (lf 7449747535) (lf 3326211) (lf 11275157544)) (node (lf 7315267629) (lf 1810525) (lf 3506485) (lf 7315267629))) (node (node (lf 647185) (lf 1116994424628740264) (lf 68726792429613) (lf 3187075)) (node (lf 1261025489527685128) (lf 4765294659) (lf 8523833435) (lf 16107044871)) (node (lf 2886000675) (lf 62127843434569) (lf 3162383) (lf 12214632502)) (node (lf 7449485359) (lf 6376087631) (lf 3522881) (lf 7449485359)))) (node (node (node (lf 9518817198302440767492) (lf 132503030849705) (lf 1585318752055590944) (lf 3342675)) (node (lf 1450129) (lf 8389107757) (lf 140203907735759) (lf 1187973)) (node (lf 2214830101) (lf 1477224663142154248) (lf 69826438225983) (lf 819217)) (node (lf 11745435815) (lf 14564253847) (lf 3244315) (lf 16107044964))) (node (node (lf 319495) (lf 1387141674136010772) (lf 16175145129) (lf 3375461)) (node (lf 29139004497941) (lf 516151) (lf 1007735) (lf 1089642)) (node (lf 2214846487) (lf 14027432139) (lf 141304224751857) (lf 119856968712216)) (node (lf 8560118009301034123400) (lf 52232909905947) (lf 3309867) (lf 8560118009301034123400))) (node (node (lf 9887797121271134814212) (lf 104465886920854) (lf 62129722712109) (lf 3539313)) (node (lf 10268893331) (lf 140200551833775) (lf 141303956185305) (lf 12080021511)) (node (lf 1318945) (lf 7449862223) (lf 3482023) (lf 139649252048936)) (node (lf 90673421238059478307651620) (lf 68725718605901) (lf 3424567) (lf 90673421238059478307651620))) (node (node (lf 1302673) (lf 4094058539) (lf 138554573168844) (lf 3416479)) (node (lf 6789122479188201341064) (lf 11880072519325024026691) (lf 1007707) (lf 16912449543)) (node (lf 55528088969251) (lf 7583965261) (lf 3326223) (lf 138550679928886)) (node (lf 7449468967) (lf 8523603999) (lf 3342661) (lf 7449468967)))) (node (node (node (lf 1089541) (lf 434227) (lf 195720318328900) (lf 3490139)) (node (lf 1812111379) (lf 8389107765) (lf 1974385) (lf 11275378728)) (node (lf 6241361941) (lf 58829979639883) (lf 14093884496544365527102) (lf 16107044881)) (node (lf 26940786663461) (lf 14899789974) (lf 3227941) (lf 16107044970))) (node (node (lf 1368199) (lf 103366241058964) (lf 61030211084363) (lf 3359083)) (node (lf 10268876947) (lf 4228309039) (lf 1007667) (lf 16644087928)) (node (lf 6375596059) (lf 14027432133) (lf 141304157634800) (lf 136349643374616)) (node (lf 7181000739) (lf 104576584825608357357961242) (lf 3211569) (lf 7181000739))) (node (node (lf 1286277) (lf 101717107875993) (lf 68726792478797) (lf 3252619)) (node (lf 12282159251) (lf 139650796011678) (lf 140754200363192) (lf 589831)) (node (lf 2214830105) (lf 13893198023) (lf 3178761) (lf 12080414772)) (node (lf 12684992677) (lf 12839492372788972978204) (lf 3506491) (lf 12684992677))) (node (node (lf 1695879) (lf 11585104751533025017882) (lf 1957999) (lf 3539325)) (node (lf 7969822190145161576584) (lf 55530505150531) (lf 1711436586065690684) (lf 10200743953)) (node (lf 55528894308389) (lf 6107586627) (lf 3277077) (lf 868424)) (node (lf 12819226795) (lf 14967070927) (lf 3424585) (lf 12819226795)))) (node (node (node (lf 565253) (lf 3691405347) (lf 1908935) (lf 3342687)) (node (lf 5570224147) (lf 68723570810909) (lf 13577312605488510795824) (lf 12214902838)) (node (lf 14832345243) (lf 1679437) (lf 140203773386943) (lf 16912449553)) (node (lf 1333088032240467976) (lf 16711884953) (lf 3375401) (lf 136355548954736))) (node (node (lf 79790579942186610048679940) (lf 11437512784544503578662) (lf 13355992209000642732106) (lf 3244399)) (node (lf 12147990677) (lf 8523341855) (lf 8121147447) (lf 17046741118)) (node (lf 10805829783) (lf 1695823) (lf 3219847) (lf 100066832859176)) (node (lf 3288703019) (lf 122060556427466) (lf 3375413) (lf 3288703019))) (node (node (lf 1679533) (lf 136901614280873) (lf 62129722662957) (lf 3449251)) (node (lf 18143619768341) (lf 175926021685296) (lf 8389615723) (lf 819207)) (node (lf 88521290514576) (lf 1712209) (lf 3244301) (lf 138550545711156)) (node (lf 1433647) (lf 16980353229) (lf 3408193) (lf 1433647))) (node (node (lf 927837191354318982) (lf 1548349) (lf 69826572574799) (lf 3441023)) (node (lf 6107160603) (lf 13691822212) (lf 141304224653533) (lf 12080021521)) (node (lf 99517413531813) (lf 14564237461) (lf 3277079) (lf 17046683720)) (node (lf 8781505959783715651750) (lf 17114587295) (lf 3162443) (lf 8781505959783715651750))))) (node (node (node (node (lf 548871) (lf 7583703085) (lf 6241787937) (lf 3211601)) (node (lf 663569) (lf 4094074925) (lf 17114734831) (lf 1089543)) (node (lf 2214830107) (lf 44535120437257) (lf 2089087) (lf 1187912)) (node (lf 30239321546787) (lf 14765555860) (lf 3522841) (lf 138553095848026))) (node (node (lf 1105927) (lf 1387141674136125476) (lf 16040648871) (lf 3490145)) (node (lf 1220629) (lf 138551150149788) (lf 8892402629997261095088) (lf 819205)) (node (lf 14832345237) (lf 6241755205) (lf 141304359002361) (lf 98966247473176)) (node (lf 6789194545579406164104) (lf 51133398278219) (lf 3522857) (lf 139654889193596))) (node (node (lf 630801) (lf 104465954168998) (lf 62129722712165) (lf 3457393)) (node (lf 10256524826167014998022) (lf 8523341855) (lf 25233924214) (lf 10201653272)) (node (lf 12819095703) (lf 6375989323) (lf 3350935) (lf 131952670539816)) (node (lf 4094009381) (lf 6241869901) (lf 3522869) (lf 4094009381))) (node (node (lf 385055) (lf 1116994424628740248) (lf 110016382146554406048989228) (lf 3219847)) (node (lf 1261025489527668744) (lf 5033730115) (lf 1040507) (lf 16107233392)) (node (lf 10699336765825203077155) (lf 7583965263) (lf 3211535) (lf 12214681654)) (node (lf 4228243499) (lf 8523604059) (lf 3547567) (lf 4228243499)))) (node (node (node (lf 1204357) (lf 132503030833321) (lf 193520355377184) (lf 3359067)) (node (lf 1712273) (lf 8389107741) (lf 140203907735727) (lf 10200743941)) (node (lf 4093911069) (lf 1477224663142137864) (lf 14093884496544902529118) (lf 1187940)) (node (lf 12282306727) (lf 14899937478) (lf 3277083) (lf 16643981412))) (node (node (lf 581639) (lf 103366442524836) (lf 16712016041) (lf 3391845)) (node (lf 10182728842672787832836) (lf 516143) (lf 974931) (lf 16107044869)) (node (lf 4228128799) (lf 13758980293) (lf 141304291885304) (lf 10201366552)) (node (lf 1400875) (lf 52232909840411) (lf 3457325) (lf 1400875))) (node (node (lf 1286289) (lf 101717107974313) (lf 68726792478821) (lf 3359091)) (node (lf 100615985504407) (lf 140200551833759) (lf 141303956185273) (lf 12080701492)) (node (lf 2214846493) (lf 14027448523) (lf 3514795) (lf 100067638165556)) (node (lf 11879686309) (lf 68725718605853) (lf 3359035) (lf 11879686309))) (node (node (lf 1695889) (lf 4093992987) (lf 138554573168812) (lf 3441021)) (node (lf 7969714099905612644488) (lf 1613893) (lf 2072701) (lf 16912539772)) (node (lf 55528894275619) (lf 7583965257) (lf 3178773) (lf 139650191573046)) (node (lf 7449600047) (lf 69825364451407) (lf 3227975) (lf 7449600047)))) (node (node (node (lf 73733) (lf 3557187619) (lf 195720318328868) (lf 3277149)) (node (lf 3422724115) (lf 8389107757) (lf 62129856946257) (lf 12080021509)) (node (lf 6241624093) (lf 58829979607107) (lf 14093884494345342271550) (lf 16107315312)) (node (lf 26940786663433) (lf 2040025) (lf 3162407) (lf 16643981418))) (node (node (lf 1630343) (lf 846777897163456660) (lf 61030211084331) (lf 3391851)) (node (lf 12147925139) (lf 4228309023) (lf 679987) (lf 16912449541)) (node (lf 4228112407) (lf 15906513101) (lf 3162371) (lf 138548666662936)) (node (lf 10994736874783114616866) (lf 104576584825608357357895706) (lf 3244337) (lf 10994736874783114616866))) (node (node (lf 1417349) (lf 136901614297257) (lf 68726792478765) (lf 3375481)) (node (lf 12282224791) (lf 139650795946142) (lf 140754200232120) (lf 1105992)) (node (lf 2214830105) (lf 14966972619) (lf 3211529) (lf 12080463924)) (node (lf 15906218149) (lf 14832853197) (lf 3522875) (lf 15906218149))) (node (node (lf 1433759) (lf 11585104751533024952346) (lf 69826572574827) (lf 3359103)) (node (lf 7969822190145161560200) (lf 55530505183301) (lf 1711436586065559612) (lf 10201735192)) (node (lf 55528894341157) (lf 6107586579) (lf 3162391) (lf 16107044936)) (node (lf 12819226791) (lf 17114587355) (lf 3457353) (lf 12819226791)))) (node (node (node (lf 1122437) (lf 3691405331) (lf 1908903) (lf 3375457)) (node (lf 10134659219) (lf 139100905971885) (lf 1657386792661942320) (lf 589829)) (node (lf 10805813397) (lf 5167996997) (lf 140754603065566) (lf 16912621692)) (node (lf 1333091880732508168) (lf 1794139) (lf 3408169) (lf 138554572243056))) (node (node (lf 684626317392527492) (lf 11437512784544503578646) (lf 13355992209000642732074) (lf 3285391)) (node (lf 6641530511650192507012) (lf 4228309039) (lf 8523800631) (lf 1187847)) (node (lf 14966595743) (lf 5436465227) (lf 3227907) (lf 11274879016)) (node (lf 3020251173) (lf 122060556427418) (lf 3391797) (lf 3020251173))) (node (node (lf 918828892453732484) (lf 136901614280857) (lf 68727060930637) (lf 3473785)) (node (lf 18143619768329) (lf 175926021685280) (lf 8389615707) (lf 1106020)) (node (lf 2617548835) (lf 5436465229) (lf 3260685) (lf 139650057355316)) (node (lf 3288719403) (lf 16980353181) (lf 3440961) (lf 3288719403))) (node (node (lf 1187857) (lf 499765) (lf 69826572574767) (lf 3473791)) (node (lf 6107127827) (lf 1630279) (lf 140754468831452) (lf 12080783412)) (node (lf 94569275629700) (lf 14832672917) (lf 3408153) (lf 14630551642)) (node (lf 1450033) (lf 1144036915530023070) (lf 3195211) (lf 1450033))))) (node (node (node (node (lf 286739) (lf 7583703081) (lf 193520355475536) (lf 3162451)) (node (lf 1187977) (lf 4094074909) (lf 16175194319) (lf 1187845)) (node (lf 1946378261) (lf 1477224663142154308) (lf 69826975227999) (lf 14630469649)) (node (lf 10846892702916925472774) (lf 14967054535) (lf 3162395) (lf 139652607492186))) (node (node (lf 73735) (lf 1387141674136125460) (lf 130857454583974) (lf 3514795)) (node (lf 29138736029715) (lf 138551150084252) (lf 9445818464107209818288) (lf 1089636)) (node (lf 1302559) (lf 7315628109) (lf 141304359002353) (lf 100065759117336)) (node (lf 8560081976655523119240) (lf 51133398278171) (lf 3162411) (lf 8560081976655523119240))) (node (node (lf 368669) (lf 104465954168982) (lf 68727060930667) (lf 3482023)) (node (lf 10256632915856606773254) (lf 69823216672815) (lf 25233924214) (lf 11274616839)) (node (lf 14966579351) (lf 7449731147) (lf 3416479) (lf 136350717116456)) (node (lf 7315234853) (lf 8389369947) (lf 3359031) (lf 7315234853))) (node (node (lf 647199) (lf 1116994424628641944) (lf 139104396091597) (lf 3375485)) (node (lf 101715094462613) (lf 5570601027) (lf 8255266907) (lf 16643981319)) (node (lf 1351717) (lf 5436448841) (lf 3244303) (lf 131953610063926)) (node (lf 7449468971) (lf 6376087583) (lf 3424579) (lf 7449468971)))) (node (node (node (lf 1204359) (lf 1080961229026328720) (lf 193520221159456) (lf 3391835)) (node (lf 1204243) (lf 4094074925) (lf 17114718415) (lf 10201636888)) (node (lf 6241394717) (lf 1663051) (lf 14093884496544902529086) (lf 868369)) (node (lf 12282355879) (lf 14899937430) (lf 3391779) (lf 16912449636))) (node (node (lf 1122439) (lf 103366442524820) (lf 136905372803241) (lf 3424613)) (node (lf 10182836931262867980292) (lf 516127) (lf 974899) (lf 16107217008)) (node (lf 6375612447) (lf 14832738507) (lf 141304291885296) (lf 10201415704)) (node (lf 7181017131) (lf 50033349713947) (lf 3440943) (lf 7181017131))) (node (node (lf 1417361) (lf 101717107974297) (lf 59930565189709) (lf 3391859)) (node (lf 10671562903) (lf 105015575691422) (lf 141303956054201) (lf 12214255623)) (node (lf 2214846489) (lf 14027448519) (lf 3547567) (lf 12080185396)) (node (lf 12685025453) (lf 8389369933) (lf 3391803) (lf 12685025453))) (node (node (lf 1302663) (lf 3422904347) (lf 131957301805228) (lf 3473789)) (node (lf 7969822190145161576596) (lf 42336097181763) (lf 68726792364093) (lf 17046683655)) (node (lf 29140078370853) (lf 101553901283135817486237712) (lf 3195157) (lf 14630469704)) (node (lf 91277957943850287122169894) (lf 69825364451359) (lf 3342663) (lf 91277957943850287122169894)))) (node (node (node (lf 172037) (lf 3557187603) (lf 195719848296484) (lf 3342685)) (node (lf 5570207763) (lf 8389107741) (lf 1657386792662171728) (lf 12080685108)) (node (lf 10537361557) (lf 12175256455500821782594) (lf 141304358887615) (lf 16643981329)) (node (lf 26940786647049) (lf 1777817) (lf 3211559) (lf 16912449642))) (node (node (lf 1122313) (lf 1499191) (lf 59930564976683) (lf 3457387)) (node (lf 10537345173) (lf 8523341879) (lf 1666398940255895602) (lf 16912523388)) (node (lf 6375596055) (lf 14832738501) (lf 3187075) (lf 139648178307096)) (node (lf 1409195) (lf 104576584816600607743361050) (lf 3260721) (lf 1409195))) (node (node (lf 1417373) (lf 136901614297241) (lf 68727060930661) (lf 3408249)) (node (lf 6715326495144419672198) (lf 4228259873) (lf 136904768684216) (lf 14630469639)) (node (lf 270365) (lf 14966972615) (lf 3178765) (lf 131953475846196)) (node (lf 15906349229) (lf 16980353243) (lf 3350935) (lf 15906349229))) (node (node (lf 1695903) (lf 11585104750432842235930) (lf 62129856929871) (lf 3383707)) (node (lf 1269787) (lf 11953832472922519257092) (lf 14020088513050138345532) (lf 11274616849)) (node (lf 88253503491431971867082756) (lf 1522266157645053970) (lf 3211543) (lf 16643981384)) (node (lf 16040452263) (lf 14967070879) (lf 3490121) (lf 16040452263)))) (node (node (node (lf 1220741) (lf 417827) (lf 15637995687) (lf 3408225)) (node (lf 10403094675) (lf 139100905971869) (lf 1657386792527724592) (lf 1089608)) (node (lf 12684894365) (lf 5436448837) (lf 140754603065534) (lf 17046683665)) (node (lf 1333091880732491784) (lf 52233044189267) (lf 3424553) (lf 139654083887216))) (node (node (lf 756683911430455428) (lf 11437512780695877238806) (lf 13355992207901063725098) (lf 3375473)) (node (lf 1237015) (lf 4228309023) (lf 2039929) (lf 1105937)) (node (lf 10671579287) (lf 5436465223) (lf 3252619) (lf 119858042454056)) (node (lf 7315234859) (lf 120960977551514) (lf 3424565) (lf 7315234859))) (node (node (lf 253969) (lf 136901614182553) (lf 68727060930605) (lf 3506553)) (node (lf 1261025489527685140) (lf 175926021586976) (lf 1024123) (lf 868359)) (node (lf 2885984291) (lf 62127843434573) (lf 3293453) (lf 12214403126)) (node (lf 3288719399) (lf 1135028616763637916) (lf 3473729) (lf 3288719399))) (node (node (lf 139273) (lf 499757) (lf 69826438324303) (lf 3506559)) (node (lf 10404368998033204142098) (lf 43435608825923) (lf 140754468831420) (lf 12214255633)) (node (lf 98967322140804) (lf 14765719748) (lf 3424537) (lf 14630600794)) (node (lf 3288719401) (lf 6376104017) (lf 3391821) (lf 3288719401))))))
set_option maxRecDepth 524288 in
private def p2474535 : Prog := (q (q (q (q (ReplayFast.packedGroup 6 0x1c44046808b04f60e5438c888f08861134222871d0e2a132432c85490bba22543908527112f121425348958562224e0ac82dc9123149c27e488f872a1c64446c04f10bb10542f1c85d0c59153e2a785e28f571eac317488b84a208b2444c42d0df121861b68496902f081c35ec36d093d013e10e885d009d1a1e11d819305b5171e227858385ea104a03ec2ab0479013e1cb85c7072a013c37c817302ce1bd437c87190e0a132432c865f0a9215342ee86210b0601f41334575882614fe1e1853785da0e1209ac4db089a13ca03ec0390dfa1af4343807d046e056407280e3014a0244119827b05ba0b8409a81ff018e15d42bc85370a7e15b42b380af00d2044c1b0840e8b8f171c3f2c3970de9171e02786f9072a1c640b986fd02ce08b42e380a50461171e13d81590992196432f85490a9a17742c182e1032e03922cac27b045909063f2857e809f013c10ec3950e31013e31681670e22022c043821d0482069c0c1818d0e2218b412085570e2a013c39087010976131432a85510b8e205a2abc445082509062158413088a1c5210ec1670e22022c04382ed0822090438a821d0e0206340d2824d04a61c1426486fd05e2196432f816d0a92153431086430b06155a2c8c2a90495155e37a86bd0d0e01f4026868b06da056424f8497081e1034100847707860e1405280bd01be023c09b87b2843b10440c886bd0d0e12ec26086590a92190c2ab870505e20db424b8397043a11e437a815d030e030400585970a73199429c421d8976130432c85490c8619542a885c708220bc41b68497072e11dc23c86f5055608722abc4bb0982197c2a685830cb2152432186550aa2171c2ab8219047d155e20881910d7a1a1c03e815d0e0a0bd41b6849f092e0e5c0e081e30dea061c2ca85370aae164402581770156055406f453b8a7601a2120c1670116021c21581a7031a1c0426484bb0caa15442e386750e22013c39084e103060adc2cf824107c202fc430404f811a022c028804f090a1f5c23884a4910f07140e082e0910b084411e488382a20ad416f48818156089a43fc27d05b9087635e868700fa08ec1208161043a030c3d9487d842609f411247d7811a022c29387d690f70aac11d48798aae012a29ac5370a6921de14984f48f5b104c3d6862e90eb06bc0d983b3076203e407e831506221ef22fdc7ed08290a9615885128547198c2fd4057854a015c15148738a0213fc1ee846890e306340d5486f80720392436c4b9098121ae1cb839090d302fc41d47f38fe61a62433c4e30b3d17d632385f490cb1fd428648638caa130a430c4230725217e12e84d489a7097426948478fd2199a402c39909ad03be35880ef0d2a20e434680bf0732006c00a839105fa1a7418488050be1167e25e856a81df20e434680bf0d0e167c07786b88b3f20e4346825d0732135c05f859f0d32211c3e940ef84ba0e6405c87cd01de0e041fd812102b5167e15b88390d1a0e6405f86870d06006400a8013085a1a4421486ad040e067c2cf85490bba0b7c01f814b01e516f62de885d8a8e213632b84c88fe7006400b84bb04221fca41cc84d10721ac21a1c341068515ae16085108a8b01a42a2856a90b70db420648599092143242bc405061921361ca884c90ab081c0cf485386da0f84206485184a2135a426c0bf002e00541c882fd0d3a2134427c15901c9213600d80150b02152c2fa83088b4b19840cd854f0b49212e32d859e90931fa43154847883e0e42422c83f09e9210e21687ee90830fa428a446988ce11a241fc7ab0b7d20f61fc848f0a3920e60ac8838907706343f84839802e005407285830a9a197c264422b8032005c00a80e5045620de414857c906b07d403d48338a921882418c5470bb60b72417c42909a120b612884d4905720a42ed434386861432414c66b0b79204e40985ba904f19ac316446988d20172412c6270b05208e2a486588b0f198c2c348218cb2196c2ee481f8a921964261481d8976131240dc5110696143a40cc2ab05b9205e15b87fa8acb01a407f85650b1319942c44815898a1fac28848138aa219d4288481184a2091a407c28309e916862a585a0901b121428f480b89ea202632b88078cd619a2402c5470b7a1f6a401c39509ad166e2cd867490031eec2dd47ff87ca14423fec3e1071d1fee10c823a8fbf1f7c2d047f987ee0e4a3fbc5c70aa2195426445c58a9e17123fac7eb09891fce26386570cd616f411447f1849a09223f7c25b09ad1fb631885c08fd719543f4c6770ce91f9e20b87c1098d1f9632d86428fc70fd41c947e1878e13d23efc6470cb9166632985988fbb09c42e6c5510b991f6e10987d98032005c11445f78a9a17da2f6c6530bd91f5e24284a88fab131c3dfc7bf0b791f4e1288248867f0c2419f830c8fa316342d4c63d0b511f3e109828904491f1619787c48f9b0e541c747cb888a10f23e4c4b90a1d18ce33b86328f8f14a428e459b8cee166a3e2c33109f91f0e24585270a391f0631687bf8cd6195a3d9c7b3001518c62a586308ab3151c2de82268a7715940fdc04b0a7615620c5c18b03f514d629a800a8f7b002c02585350cc6155a3ddc6770b8d1ee625e82c10a1d1ede22b87b5852613ca3d9c0690a7219942b247b18aca01a23d7c0f7014a028a3d6c4f10f57152433647a981a20e423d3c0b90705) (ReplayFast.packedGroup 6 0x169a25bc65b096d0bae32d82ea8bff19ac32745618cd615820b2c66b02c9179e335860e8b9f19ac2e745ad8cee16b22f2c6770c1917562f285d48b0b17942c2455d8c4e15722d7c6270c250ca632383288397191c0e544b78ca212da2d6c64d096d0dde30383768b1f182c1bb45698c120dda194c601065115862ff83288abb180c19442eb8bce0baa0f7c5af03dd072e2d681ca82cb163c0b240698ad201a2025c5610095156e2ad804a8a871574025400b8a86002a2a0c541001514f629e800a90eb13a443a47e589c21f92457c4bd115d1ee625c88d886e312f448842a589ca0a92062c029018908260418208815b005c05640af802e02ba1b7c4e50f7105de00c817682f300640bc40c78052031a0c3c02b030d06260158188860300b418042f780360bda01dc01500750cd6042836e841f13643da408d811a0cd201fc02f007d056e0468370817b007c05e403d805e00f206bc03101ad022e045820e811302240ad42fb80460bea0c0c021030105f6010817c82ff00840bf4919865a0c6230ec61d0a1d18de3238636922f08942dfc65b0b7d18d633586348ac7158c03442f986160c3417182f8922b0f4414dc29b09e9244e0f681eb04752446164890f87d6144230cc113044d157e02586190abd243626c84f28a7314e4005490b878e22b2484c1e103be08ea483c0a5044d24161e18502920713741e384f091b30f9446c490187ea148a236c8070c8111ae235805b08d923fe0c6824491fb0864160827291f70f5c28088f9877a0eec0eb81190f8a0172169c14502921f32168c2d300ea0b4247bc66d0c420f4427a810d081119d633a87b891eb056406f48f3898a1efc11248f187ba0f6c02e48ef80b2016c15048ed82920b52475c52909a10cd619a837091d3086443d464f8c9e12da41ac0331069239e00f8023070520de41b822691cb0e541c048e1828a0e4a2b1c6630ac522a600f812308d1226e00f802307091c7610982248d83149428e462f89b61134278457f89b213c22a3c207093d087632d862e80db196c2bf404d809a1c7410e406b858208f2026c04d11c2151c1c7806b019622a2035c38f00d61b0403680511136035a334c66b0cd2204244dc89b071d238e0ac820705bd237610888dd10ed238638e87190a8e1f3406988a891bf05643168283056220c6418866891b70c2c33685f38cb617ca38ec8db0e39237633685cb0479236e1eb804c9137028444d471d8e3a132432b866b0cd20f0c316468b89c2143a03ec21900f901362a3804d0d1601441c782fb0706027445448d989c6219244bc897071d235e32285de91ab02fc3e648d38c5a202640484c891a30f7c40848cf8cd619a431648cd88ea19d444f48cb8cfa1274322c6470c89230e24b87159172190a382c2b10a1d196622284148acf159c03443df90121302026c709009a01441ef8397043a1bd41e188c30e2a132432c865b0c421c14464c36d118f056420748c391861c842a388c58a4e121428e48c38dea12e41f283c3114d23060ac88bd081122d620786258c4e1892456c4db088e13c244bc0bf0479222611981670829204626f88768c5b137c407455189ea05cc2a5c6730b8a08922a3c5470a9618b41f083c30aa119d624b861d8cea19dc31f45518e3a1c0439084d90b3e19d42a88667101d152605c80f48a8f151c2a48719116a130a2a3c61d0e2a152c316871d0a921c8426c88b507c20f0c046808b0caa195c2a885470cea19a428684f108e6110c29684a68c3b152438c88b507c20f0c44b45498a961c84316871d116a0f841e1839511121bd445684d709aa14bc26c842f0df21c1401c81590812187430f86210aa2151c2a486750cd215fc28884f501c60aa414980bf10221bf2456c54b0e4218b438e84d9116a0f841e182510dfa0a4c27a88ad0ccd22d62a5862d0e420f841e184ab097212f438c8701072a1c1444486f50e3a22d421484d704a21bf40ac8293081213d445fc8070c3d22d638e871506da101c30f85470cd213c422b870c9113022404380d104ae03ca316c06d00d60f5c1fe454b8786014402683f507be18b445a88890e021c541f0854b0e321c1445888bd8c4222e62a486590991152e292839509aa09542a586f8911312ec4448718916b18b438a804d00a20fd41ef83e10786222438c8897916a1c12444c525072a13442a58888911b0844112454b8e2a0f842a54711814a22e22a5c70506da1c3410387110c8a152c31184068e23127c22287108a9b153431247d7816a08ca316c04d00a20fd41ef808d0116149c44b804d00a20fd41ef83e10786110c38688bd0e3222343eb842b0df2132432b86590a8e15243168621082a104c204817305da056437e838301721bd245ec04d00a20fd41ef852711770e5441748b985da0e0a45bc39910bd227e270889e8ad713042b58654916b22c441984c08ad7154433a856a9167056420448b186da101a457c2b70b3e08ec33d85cb8cb6172a431c863115b154433a88ab856214422a6c6bd0a9a1922454c6c10d160042453c159098a1024419c8330cb12296103819c9147081c24c48a1900208f244fc4750a1921661eb83ba8fcb111423a88590829013e02787e4911f09ec281404f809e223c42e821c913b131432b85470c5a1052447c88f0e22110c226871d06f2140a44dc3190781226615887fe911f)) (q (ReplayFast.packedGroup 6 0xd0e1a184068fa303fc3e881b492d71e2c23a878892c705cc20a493d91261c8641582268df309f40a882dc8543074c15084e50e42048c3d242a183a60a8437c893d0f492586007803291f31d2447c87a0929b089c0838272927b1e843a4839d11f124b604980fe91f700e418648f98e361bac158893b0f9214441a583eb11f11be637c874b0f460f5c280827b125a1e4247cc4c30e33195c33088290b9e153c082c213056209f408246f98df20f5c28084fd04f6226c47c88ab07c223ec38c870d125b05cc3ea871c91f30e7449d46f98e8e1fd41eb889b0df223e41f088aa8543074c15087490f4a24b41f083950f9a02fc3c784d504260ac4329827d0b7620a43dd85db047a224c3b582570e6924b6496878e92771a042a786790b9e19ec2df8213056209f449e492d90261d2230bc04b0c2e0f4a2b2c1e70ac90416113827305b6224c16e8093020a07fc05685710acd23e628088f909f924ae049893a85430f5c28082a109f91b461aa891882470f5c28084fd03ae226c47d892b024601743e283bf013e1b42495c3d711ab0e14466c33905f50a860eb88e502460a823f2c8990ea10a1610982848b0317d42c0456b87c223520e9c92312c6074c3a987510eaa0f9439c856b129916a61ba853c8ad70f941ca84d512de15ac4b787e5125515ae1f2892d0cfa072c15886810a9e19ec33c856b0432198c0ac82df040e24aa2b5c16b0b961bec3658695096e255c1ba853d0ad60b6c16e819302b208ec331456b8c6a179c140855b089e0f14188843f04da0ed20e9c96302cb248c0b281d312c21df41f2886283a7248c2b5877d0f1a0f941ca88ab09aa19ec34085bf0b96153c158827d11260b6c38e81d303261fea2b5c96d04260f841f28783072a13543e680bf0562194c13e85bb10521eec2ed823d11261d8412b872a86ef00e42b3830b061a17b40c4c2e3060105960b2821312c6248c3a0873f07ca0ac413e85110cf619e434085bf0b96208c2e7854f04e609c444980f901fa1c8c1cb818909861d1a0c4c72304fa084c26a825705b61c74113873b038224240b680ad036a16a42b9416592c6248c1bb87410e7e0f940b28747072a20bc39e8745088a0db4466416587ca1b1c34886f70ad608dc3dc84c112d612042cc81890cae084c2ff895706ea14f40b681b302c915ae2b5873a92d70f943dc84c1090211fc32a85670fd20b14288437792c6084c1bb896b07ca1df43c18173072a1c44320882f0ede1e04222836d08ea125a4b7c39509a125b6491881292d7248c1bb88130f1a0e54455867d0c8a1dc4417878b06da11d44a7c20709390dde1098923129e0f943be86a10e0e05cc2618657104e20a42ff8415082e08941148097089e1144173828706ee21e24b4c03912cf056407149638eba1d2c3c889630f460e5426a865304fa20a42ed8965040e20bc3cf49658c9a193c39b82570ed91c464138829082e1c4411449638f221d2c4b0c4c312bf195c4aec8290ca5256e1cb895981a20e3a4abc3730bfd2556052895384fa089a4a8c39706fd253e4918862929b218c3ac494b878a25261b38406928f0344123494591261cca142c28502de08924a1c2070c9921d63c9836d0ee518462e8861110ea09c24a0c54f0d0124fe10382da927b089c139889305ba04140498129127703fc05685710b1524e607c8932926f0d3c0ad4935858a0b0c29d4933815a15042b941cb82e209fc10181af039524c61cd892f84ae1352496c89f125710a43ab492981fa1ef2493c5710ab52496042808108191c26384800f0c01072e22881ca924713942758786924315e42b3491f8b3e17fc33c491d888613f22f7c00b0bdd204e15888130ca709f4329491b89ca22aa488c2ab05060b6a46cc36b06ca14ea40cc765089a1d8a378c4c1097212ec3b646ed8072067a374c3c70f0d1b9601a803107211b8626e84db0efd1b761e3877e8d9b1b3436cc799089a1e4236ac59f0ece227c3b246d18286040a366c4130f211b2622684128d8b1e643c8828302691afe20986068d671acc3c9844d0f151ade1b680390615021e010801f046100fe043803e8d67111c22b8788824b0e0c092837e8d47034c1234685878e1802341c4df102213c422b87528cef0a2426f84570cb620fc279466b84ba094439887670ccb056440c46638e4a095c3a6465b82e61f3a0e9c76304ae1cb20bec231045e074c0be4653842619460b982248c9f0aac16d464d82b20b82008c6af0021191e34d864c8c7b1adc32346278d6618f2309c6bb0c4d183e35586128c1b1a7c307460b8d2e1832304c68f0c15181e35386088c071a4c30346018d46180a2ebc6890c0100be00e802e804b1a14012407b8026175a01fc01d007d00f600e803c807701fc013803a801f003c03d40118dca0042326c6d10021191e37680108c7b1ba400846278de20042309c6e10021183e36a80108c1b1b34008460b8d8a0042304c6dd0021181e36480108c071b6400846018d7e0042038c071002101be0378010806b00d4008403380660042017c02f0021009601280108baf1a0c008407380e60042018c0310021012e2eb804a8017175c00540698c7a01a22a1c63d0a85150631e85408b6f18f42db45698ca615a229ec6530a79164e32985928af3194c2bc45718ca615c22fec6650bf915be332856e86ef198c1bb45a78cc6) (ReplayFast.packedGroup 6 0xa0c11e8587013223f22c0c54f12620b0c39243ff851613cc2318752860f201c1ca882f05d31a0c3ab42a1800a048c26f875d02ca0a8445583c307c210041ff83950f9a23941c684d506fe02fc05282fd01ce0bb4392874f01be160418342a18542237c392406b843201aa161c2b10ab10a86498874d0582167c1b783e105d2201c1504165800a1d740b2867b104621b43ac4165800a1d6409184df0eba170c0b288aa838f144416182c509ea13c420381d305160c8c29d41658e72131432e85a10cae173c403839d0df61b2c34a83eb07d205941e783d1038e143c0f587b10b1207ec14584f3037e1bf61388275044203fa0e3c6fb0d961a5416187b103f60a2c27981c3038e1bb43a745c38e4a1d6445583e1072e256c3a682190582131432a87bb112d16ae467867885d313d4278828b051a0ba22b4c2a10e4a1566141889285430a841cc874d043225e2232c6fd001e182a174c3e907d61bec365869505d21ec40fd84610ea50ba6240875482cb13044678656800b048c00281650e961ba4232881082cb00140b24131878e0f9440888470a210016002874b0e3e1ae41ce821302460a2426f82e90c0a15643d185690b76170c2e287bb0b9a2094339827304e2204427981bf079e150c2c68099047a1db449887370ef600e407180e1029e24b204cc131013203fa2b4c5590f46137c30282130512089c2b4866d0cce19cc2e585cd0a9e09cc44980930e6e02b41cd892f0ada1db42c3823d026203fa2b4c2890426089c05288110acb0f0c47245598faa23441448213044e0a1426f86050e3e1ae41e7881f0ab617442b88273098a1dec43780930cbe04c409480ad104a00e407142e9800a1d2c09182e908cb19b42df865b0f210ba63a582e90f460a2440884650b82170c2fa88250ab21cdc1ca83c307020dfc05282ed0ef600e442b4559873624bc4bb44658786084c00bc017044d0ba61ef84df102224541e183cf0faa0a24109871f0dde1ae426f8285044e156c0528571070a0bb4262877b0cae19742fa8465015a25f401c830905d217fa232c0970bfd0d0e2df85d08457208c4364005873a048c26f82b1000a08aa19ac00f0c0508ae34886f704260a24302822b0a2219ec33c85bf100e173c38e8227102209cc13881bd02be024c1e7855b0abe150c2c985ab0b1a05e407f813500ca06d2115c6050d8e1bdc109828907d60fa4115866d0cce16fc2e687e9044e09cc138850f01261592115c3e907d60f8430286c70d221bdc1098289102213cc1e183cf07fe08ac2628747072a23941bf838d014a0bb417e82270e7a17042fa83068457084c32b86551052173c3f4871d04e2143c0e3896c800b137c00240ef812602b2033c76910721cca002c39d04260a243028335000619b433385bf0b9a1fa43ec82270cb609cc288809307d603fc2c58571015a12dc2b480050e162622001c60504260a2440884f3079e0d0c00185110cf619e433f806d0b7e173c31287d90e3a089c139827102d2024c49281fb0ab6157c033400390220f0c25f8213051208ac07780030dfe0e544728979014a1562077c0ef0fb2228434c400387d60a24279834310220f3c302821308ca150c00180290d9e163411e80ff0b921c0e2e782728457204420083e10786084c144822b0e0601fc4ad88e50f9a1bcc05280bf106e038a381c81108020fac1f0828909e60d0c1e78605042611942a180030052009c2c6895b01fe1b0c13980e300da1742302c2130512253219ac39d04260a244c583350cda199c2df88230b9a1fa43ec822704e6144404983eb01fe162c2b880ad096e15a40028989098e1c5a19ac39d04260a2440884f307860f3c1a187030fe60cd2033c86f0c0a15c42d580668fe7260c3f986b093170e741098289046e262c336866700da16fc2e687e90fb2089c139851101260fac07f858b0ae215e405680c7096e15a40028989010201fc071498b873a084c144881109e60f0c1e783430e06262c19ac5110cf619e433f806d0b7e173c31287d90e3a089c139827103f621e42a18169012621bc30285a70ae6019e0328067026204a405681b5088e103407180390669262e408828907c210044c1822b8456256c34649839306119426286e6929b245433686670b7e17344a6498987d20fac109828908ca19b433385bf0b9a1fa4113827304e2143c31cc0a70ac911961f483eb04260a2440884f3079e0d0c0fd855f0f6218e4232850f0cf619e42df85cf10de09ca232c213051212040f3847d04e211942e885bf0cb50d0e1098342930f249c0564985927614424c1c2130512195c32a88071052173c3f48811122a09cc28883cf07d621ba4c0c6710c4a10224a4c3cf129125fe1b0840c90730f844ad4017814a239200ac017002a20e4070432b8656056a381c21305121c5c03f8085098a195c32e88290bea089c052838505da0c34381497d8e3a0a140b487bc90df084c14282270a86024c2c680fe8fbb241c1c04343850a06fc3ee85ba85430e644ac41d387d20d0a091c1d305421bf4091875a83d7078c0f5819d00721d3a42bc85710dd25ee2dd88290fd214441f08399071e25e4068876a92f3172433c823d0a221ff605f87fc92ef0aac3b6497592e60e4c1f9896092e70c0c4b0497180fe020c0cf496d83ce14ea343c6550cc21eec2a78686924308f448989210189))) (q (q (ReplayFast.packedGroup 6 0x122c1fc851c91f316f411348df8786226a46ec8b90cf52366029801f003a04ea468c3991197097c26a48af8526089a327c2070c9d04ee07a80f102760222450c355077d22661ca88e6912f0a1416e413d827a0222447c1750829220605c822e853f0a7414f805c90c705cc343483988ea104c3ecc8a30f7f209c32046c5852e054c1704687843a10521a4c29908c613ca016c02d03f60d22334c13f01ad0d261a481390f6108fe11e81e9047d196e0c68255035119660538217044d18a626387bf044d179622b84968bab199c2f283b08ad31754339456582e61962202c5571092227a0e3c02700561b6c073c173033500de0428564800b00dc3ae84e5038e18a400282b1080a0f841f2875101ce18b433988070a9e15a2073c3c3072a23943e687f301ce204a202c2b10506139439c85110cf619e434085cb0be6201c2a7862d07861d3c161872507360dfc17688130cc60b7416d87fb080a0654186428d87a20a3427a4005800a071c276852e85170a2c22fc45f09e518a60e384ed0a5a00120e3c0370eba139439c80050eb6071c29587570562081c3a7836d0c52232c28746298a560ffe3ab83ff0eb917161e1888e87ff11d43aa41eb82b20b7a0e3c0370eb600dc3ac8739038e1304330854f0cbe209432a87e90cba16843ae84e50562218c40d87c907c20f941f5875107ae0eec0f58725072e0cb61bf8321865a0bea0f5c6fb0d9600e40ac889503d6039407182810f6202442b780ae838f1d3c01bc003006e1d2c3c8865b0b8a19cc36240f39302204201bc003000a1e940e3874b0a561e7c103827d0f2205cc32985c1105216842ed819f0c9e19341708965006e1db40798736850b153c314426386020c2a0e3c0030e961e8c109827d0986195c32f8661105220942a7887d038e0f84131873712b61db4155868684c709f43a5887d01b20564449864d04d20aa415581970eda038c05f8246838f000c3a587a30986195c41481c70e6e0e5c3d1827d0426089c05284c30702197c1e18625007e10240a580f501da034413141c784fa1c7c35c8213098e229c0ac86570cbe198441488250c4a153c43e8227081a0b7432680a706420aac1578197050a038c2bb80c682630e5c1c040b787ae0e02001c003016e0a241ff84e504260ac4098873f0fb214441f087cd017e19a439188390e7608f446e87bb0802071a334c0d90ab21fcc2ed83c30cd121be41f88108fcb2044302c83f044d000e05b828907fe139410987e507ca0fac158886f0c0a000c33686670b7e1734113892b04e521be1f284e5000619cc2a78558908f0e6c12b88138852135a3f2c4e5056204c44c246398852200a2e1c5bf044d1596041849c86af021446c4105814a159205bc3ff020a1d241ab83e107ca1cfc1eb83950f9a0ef41c0813f0142160405b810286af04141ff82b10d8e1a4427285110cf619e434085bf0a9e207c391839b0fca1cfc2e1873b04ae256c4a380d107220b4c1ab45c38426139413e82b10b9e09cc07e80f904e222bc1138163102503ce0a580d1073203ca0b4c36d093904162728213020a170c37586b50f0a0f94158827d0a2219ec33c86810b7e173c2a7871d044e09cc40f816901f203f4409428582460a140fd45c387fe001429585c30c7219ec33c86810b7e153c42382b110af09f449f48478b9e139410987810dc61ab4158827d05ba089c38e827302ae024c0b48813815a15b44ab85348c73170c00283ff0a5613941098639056209f4103851105b60f841f285dd0e561f342e5895b017e08f43b0463989ca22643c045c3800a0ffc419852b0562139410985110a1e206c1f283eb0dae1c1c3c0827d103e170c23e85dd00d216fc2c68123044e029c07f410587fe0e7415888130fb21c6c37584e50426144440d83e107d60e543e680bf0c721cd44ad876b047a25e44bd87bb0b9e1764082463989ca14441f5881b0a1e1c6c375839d042609f440f85c30bba176c2df85cf0246089c31c827090270ac41ff839d09ca1f641eb889b0a220f841ca83bd0702160405b80b300de040a3f9c8e50b020ef21ffc00507fe13b429643ff87fe1fcc1f287d88fe71fcc40948378b4e06d2409c74709ca204c3c647d587921f52419c6810a9e207e15887f584fa224a1abc35707f91fce3fa83fe8fcb0e743ecc4e512750da61b48449092d1f5607c83b28e3316041df4683881a0c84204461985da23ea1ffc4e507fe22aa2c0c117013e02f21ffc4e507c20f942c087a10f060f5c1de80f705620ffc2e1c21304fa224c13985878b9e176a1ffc3e50f060f84399839707fd16061f284e511f2131432b85cf07ca0f8427282130b021cfc1eb83bd01ee0ac40b24581898a195c1f483eb07ca139415885810dae1c1c38c4189807206222c0c5cf07c2139410983d7077a03dc0b241898616062418643ff87ae0dfc1c083bd07760f7e08b809f02060cb403b8318860f084c150c2870c3108ae19381fa838f176416e416584fa09ca091c213050e220204cc06d0c41001609184df000a1d7404c8751078e05943f283070cf105963ac8165045619ea0b2c75907be1d441f28759078e1bec365869509ea0a344368833038d0266002812309be1d741ce8165054219ec33c86810b96201c2e783070b021d341e883cf013106fe14584f3037e09c204cc2c104321bec34a83ff10f2) (ReplayFast.packedGroup 6 0xd5a4dbc4850f8d26d610c874c865f0cbc18c49b387820eec08d81028143028408149b18e9a1c944d7c2ab0ab126b6026800f006126ae026800f0c7907de0fb84f9809a13e24d4c04d07f6003c35580330062092a4d3c191134d20e622288388007088c001488f88a2223a4d3c5050009007e00c801e837f137c0df40038a0a000a495c4bd12550a3626f828c8517137c14547d589d61f524abc4e712ad23f627288fc8cd302843344835809a20d24d2c3c70c59268e068824f0491202640487b48f7b137c3de49a184ba20124cfc0b904b208c22a5c2930a952676472809d0f99266e1cd825f09ad266625e80048c3317cc30c86ba932f137c3db497f8cae201c0a741e185ba0b840f0820892eb221c20a49738a8615cc057496182ba1052492c2a90fe92276222889c882300e40ac820706da10343108623109617cc322819f11f6104435e48f38736204a0e4c1c303920b82191c3270646103a478c3e912fd116e22d88788c3b11d430e88a291bf129c214852c90cf0f9443348a1885e0e543f7489985f61aea43dc10f05b921ce14988558422089a14fc201053d1c3601c885486832024279414f89be0a0c279405186820d2c24b404f829e1022026c05105f601343868385009e0dfa437c44d0829101625c84048f5b115c3d647cf816a0e123dec29313151c0605c83808bf705cc2fd86528deb111421d46e587ee04041de46bb872a0dfa2d4c3730b511abe23085828d571c0400786468a1f143c40d868903c61ec2353c87b0ed5106600d801908311a7e26187c10aad1a6e45083bc8d2f1bd40078608853f081429d400d801a0a7a347c00d12e513e6006896088d300344ba4071801a01c2037c00d00dd00c6006803080e700340394033801a00ca01ac00d00690c1600688f08453003443940e9801a11a202ec00d00b9014e006805281bb00343724053872a1b92011c4bb042223ca010c29309f1007e0b8816b0f7900760b682150451004e43787ce801b0034353801300460074347824f0c16094c301817304ae189c2648657105221f200ec1590046004c00e869701d200341288627049a180c26486610a9e0b7417082b1040e1aec3578053003a1a5c00f802104660034011801304a2189c26486610a9e121406e85270a3d014e00e80530d2d0076006801d1046249200ec27d0d4e1aac2ee800d01b2088c011801d00221a6c31382690992195c32f8827104a155c009818d0c4217740ac88930552092c05f80e30d3e0c1446f840e8d37003434d89430c05007644c85dd01b2088c0098023003a0084134818d0856069c0fe864c932b137c3da48d981aa092a44dc35b03fa1292011c8990045021e05f82a9048d008e006862711b21824011800d010e182c009889b048d008e00688d90c12021c305889b0045260e44988e79172177244dc2a90c031324330854f0fe9008e006808711b218240ac84c90cbe18944c1863d0046239c44d860107120f0c34f8409081e0f941b686bb0d5e263629385209307003430582930d4e003432b8807026a183a46cc39711b11a6e009801d0042196e216865a8d2706341244689825a04bc2884599884a0e4a263c1f10115131616d830d89e607a640385da832b1324330854f127d04f6264865d0c8a205a074c00d003e008413d823304fa182a06ec27b0552224a02ac1e903be0b6a009c6a7001a18344c6869b001a226431384bb098a19842a7805505b6195c413899501ba03a40ef813d00260bd420c815d0326061c10485990b6904f600688990c4e01540748183131a1a6c25d84c50cc2153c16d81fd132a1abc00e80210406260c34940dd931a1a6c00688990c4e12ec26286610a9e015416d81c305ba19543dd865d0bea131c34b801f004203a400982f506460c340ca86930462096410c860901ba08f2009c00d1132189c02a80e9131a1a6c25d84c50cc2153c16e801305b503a634d800d1132189c25d84c50caa1eec4c687fa80271a24009815703f616cc00f8021098e1a5c11889951132239c0ef82090322099c074801f0042131c34b8231132a2264344801303f616cc1048191027a099a02ac4c70d2e007c010827b0465014e02a8053003e00841538232932b003444c8627131a131c34b801f004208c411984c904f619842a782db05ba081c0ac869304b21a3a0b4c20702d1264e1478225125b070416d413d80a6007c00e839701da04f41c744c7898e24b24c8c5db100e21da4c7c29305b5229e41082dc90ff0aac43f466588ea1a2a263c00d1132189c34d84bb044603641328211003a00840ac84c70caa19843dd854f0cca18f44c6823b05be060c0fe81a50c06081c3578023113618041e188a707c20f9446286ba8ccb003444c86270d3612ec26386610a9e0a4c332498d85561a6a4c5c60509e5117e23f8562859312f4164823d026e144214cc29908bd262625e82c90187030c11e40238046007c4c2c3d70709260e21581a692fb10b426b42e585ca0c5a487c4c30b5a195237cc2af0df10b1627282c5121d210623d884092f70b7c08682da92db055c14082dc92cb09fc16d494d8cbe189432e8645093a0b5c207493b89ca167a498c4e50a2124be40484f0922705d41478224858f0b1c48987c8925b239c1cb868e92570adc11d470589ca1c120aac155081d249644c84c90c4d245626c88768917)) (q (ReplayFast.packedGroup 6 0x12fc27685328b7b03e4494457585da0e2e05c89c2860f12ec06484b90eda0aa424886470a3a1d943b183e107ea1d8425d80c9066a1d9c04784c90cae0c1c41385e70e9a155c1c582ed07861f3a290c7150d79145e1fd89e4866b12ec06483350e9a12e43b684850a2e1dac293851f0c8e231415483f50ec20f8404787650ec61324183c27d0976032436786ff0d3212bc25684ab0cae198441188271052153c308888f044e0c1c3fa83c5130d145e06484bb066a1d34255881910110cd619a80c90976191a19ac4bb019212e43b6833507c20fd43b084c90cae179c1c583c70ed60e7629389ca8717032425d84ad095623041d9872701ee02c406580a2866b032425d84b90eda23143b584c90cae209c40380c909761d8c05a8765103215d431741f78aca11143ec419f83d2215a064c5bd0716067c25d80c8827f1d2439a86b70f39032606483f9027e14644d48163831e169209fc0c907f20fec09f80d3001e0b2c0fb413f81920fe409f851f066a058c1ce8606827f03241fa83f907f60f842398491090a0044264865d0cbe1914312860d11620db41e18685092e24744d540c9827e032428e84850a4104fe4f8813f05960b344f1413f93e2148c212813e8193145c29180c9006a0e4a28bc2cb059a145c03980310a35148641e852105520b2c1668163001e180c00888e710ad174614489950ad209ca092c383024a02f22dec38b0ba2063421085a505520b2c4f185bd006221ac13e89830c1117460cf838b031a1742300c97f0991174621085a50c160b2c4f189f107f616f2064c0d5019116f64f883f9001d1696125813f0061108616688d8871727642de84b90716092c0cf875d0c26108445c85d088430aa425784ab04fa089c3d78272871712e41c58391071e067c25f818f031a1a3c30981490286091c05180b304d10e2e0cf84b90eba12fc210838b0b4a132432b88290c2e063c347861312aa18041234955895e05044aa80a28c2f0e2c25f82490c030e5c13445a5897210841c5819f0eba0634349824b04a60aa430087368843276425c877b09721e44210874b07261694215879f031a067c3ae84c90cc2153c32b8829104e0f84377871f0d7212bc124824b04a60aa439b89930f3211142ab8613082a0bc417a808f02da14d443c88c1022a224a2d2c18d084e27cc1254421833e12e43ae839d92be13220e0c1f1094d067e25c842113da0f840198223033e23fc3a58613038204fa0a9c15310f107060c1873702b2132432e865f0b4220943bd80390b4a067407280e3038202441ce419f897210844f682a907c200cc39b82230c26023c069883b0e961dec26480390cba19842d0854f033e0e7639b84c90cbe1894412871f0d72056446080e50d06044c4b941cb8e961e441f0871f0d721cdc3bd80390992197432f866103962094312854f07fa05642ac88c1073a039434181130c2d27ce0a4835903f2080e0078612833f0714101819e93db12e401984210e6e27b44f9877b05fa0aa430980d310761d2c01c84c90cba197c33085f5104a18942a7830906160bb418f80390dde1c7c35c80b5070a05640f583610786038c072840905ba080c0ff8137022214ea4f9c4b90842184c4f8c0d3072527b64f689ef93b20e4a4f6c9d90846092a4f4c4c90cbe20944b3442193d210824f5c5930ab527a616680d504960fec291859987f603542cc49e7890a240247fc24d11fd278e181800f006910864f182cb13b2108428b85190a360c0c1c9451b938a106c1c9442193b2278c16582a9006610843f8851b0a3a123c242800f0c061a5c4ee80108a3727644f184210fe20b2c15480330a360fe41fa8335001e1a5c38489dd13b600444e5863c93c7276412589e3031e27961fc84f893c7276412589e1831e1a3c1c940c78122031a4efc28106ad277647388e293b70a0c2ac85db100e01324ecc0d30061275e2c286728b4b00e42d284c893ab111c4e9c4c90cae2746403890280670344019498f831e0b2c12240c9891e12444d640338192093c019824888bf14cc28e422b8c8a127a064c24f01920924123822b059a108641a82cb0d1e0fe41c9422b849e251c4d180d1031e00cc05880a302820b52107c4210721070e240845e821f0a4c26c85dd0cda19ec4c782dd041e21dc0e1850f021e08aa4e7c2db105608924e6c3950719272e11489cb09fe13f41ed800c9397119c0064109855604224e4c4910a3d24b6188853a838b071449649c78436061449547e18cf2173c47e404d89be1f82006c04d00191a3e026868e88d30134234400f809a003a182c04d060922a602688a88453013411440e9809a03a201ec04d00790176026805c938b013427c800f006a109a1ecc04d07b20f5402e49c3872e0e0a4e0c0b9024304841c04651895e19420fbc51f03ee092a084c4bb0212130a4dfc1d703aa08d2161c2c3137b07a40a74335809a147c28e883d02920b2c19a49bb88da125a3f1c3c10fc60eec08dc11b0141035e04e80d68fa71f4c128809d02f924c61ea83be906f20dc3d284dd0f0d20de26c84e30f0915be3ce84d90f3d0d362b78576827f034c12540a1827e0282145c3e11261058e16682cb08c90426330854f0caa1eec32b85cf100e137c14182190c5a053c14587fb04e609c41938109088e21e402a8163106d06b60d681d886570d3419549b982a2) (q (ReplayFast.packedGroup 6 0xc1a3ffc4e30ffd1f8e1fa87e28f7b084c3de489d8166227234fc0b30d3d01ae25e806a8d1f063c34742e5863a0b92498c08101060b82494c74f103e1ca248ec0790a45243610c85590e4d170e2e1810e920f056415885dd0c4219ec44a82df03a6103c162870504fe0a040f183670a7523f63a984450ea9237e4dd84f091b3003c303411b8776046c1e046338c6618fa45cc1590e5d04661eb810280f301dc03c405d823201723e8c2db05ba077409487d08fb30c943ec41fd85561aaa0d6c21310fa09f43d5816704e207f40d6487b82f60992432c27d0ead1a6e26f869a82070ef408183848f5f13a443243398596147a198c3d70a0213f4006833906621ebc1c2422f937e0f6208fc11d023e08ba3f6c4170fda2232432c2130b5903261eb822909fa03a4454811901911eae13e82da8693223c3d5834890c701cc18c48498d12102a404c08101060b7a301c00f0c051fc6231829512191f661938412852f19842a78657100e0a5c43d84f485cb0d1417247cf82e621ba38ac6370cf9189e00786268de30a4c3ac4629856225da253c8630cd90d661a88359094d178e2cf87648a67055c0f044c1856e1d92234c6f10e9110c63ce84750f49045e08b832105f60cdc1ca83df8f5e0e02183c7af07be0c1a202c07702050dee128817c8007000c3ab433380061d5213bc91b04050996126822c834b00f413281a4836b09dc13981e5036905de4f58176857f0aac3b3426784321da20e5c09d0061068e133817c822f068c1eb8117039614c427e41cb83460f5c38a4101820201ba0d1c117039610c432387d905da101418387cf07c20dec17d8059014218a429982bf0c16178c0d184c10cae11a419941a3854e08bc0d182328fb3191c38a4431822e10c23e7c405060e050c1c047c1816621923d7c3bb02860efa2b4c2ab0ed5130e10989b483eb250444a41438286040a08bc11707ae10141f085690d92072c19082fb077e016428180f7014209ec314860b03ea22ac33d86791046173c26488fd0ed107d630587a30eda130c10c82ab03e918a620e824a8bc71e343ca87a10ed2113449d8849082511a64138628822f1c0c2b481cb07c20bb419082fb00b224c40508143022e092c0c78468822f182c2f187af0ed20b0408b47af8c16130432b8117104e18a4160876a8c530b043d745e38f46178c31447af8f5e1d8a299c7a30a6618a23d7c81908251c0e19082fb066e0eea378c1730eb515a60e589e683e71d6c3fa873483b307cc0f881d883f3137c14181f910210ba640882e8846309341184145849e08c2051c1450282028c03741f98ad209c20e0c1f90381072e32381ca8d1b14bc4164647866e0bea30bc43504e10cce35b86570caa201c3f485110f4a1d7419989948c1702cc2a287a28ba31d641098272899702cc0024015802a1a3209fc13f0ef10cce3cc84470f3d07d6381865682cb084c0b2407980f20b3a0e5c61705520ccc281830709fa09ec07b8103023202dc05084cb06420bec1dd88ef07c2146436482d505a201e40fa83970fe2072c2c385110cf61a04411854f099225122c3c4af01661ccc13985871129072e3cc81cb0f4514ce3e086f086671c5430b82a905aa0b440fc81f50f5e0ccc29786b705da14cc4728395105a10b405285d10f1e1e5c3d2874910721e722e8c0050d6612bc2e884130f7a1d4a2e8c6310cde0a0c323453387c21adc17682bf0d661f3c1c383890a6620ec305830701ee17423e7c30702060e02199c6170e2a0b540f881f900f20ccc46f47af80f224641dd45d1895e02cc2e887588e2b0fd420246cd84b208ba199c33302b5101619083ba822f0fc408b86290a2219ec41184c308091b2627284e90f31155e3c887990aae1e7a081c09f02051ade26f84e90f2d1a6e10985d08c8f1acc279462b81661302314c6cd0f49186e3ad86530e910a9e02c805b054d182e359861b0a2219ec33c821d100e104c305461b8f221d743cf86cd0f561eda30bc14902820ef2309c447132912ee35984bb0f1d182e27982890ea5151605984bd0ed112ee3cb84450f390fc619a83f10f49045e31586310fd2197428884c30f45040e08b810289731e3c3ce85570f2d10163ca878d0d921e821f8c4d909c21e5a19ac4d909b61e6215fc79d0f4a1e843cb84050f1d0af615e82bf0f610c1e34d8919077d08d60598385014a18a2064c69b077e24641c240b3897603243af80c9097602cc3b14137872e0e2c05c8381066e0c1400680cf82f608d2059c4bb01920cd43b3836d016612e4264865d0cbe191441286250c160bb417a81371162103c1f081590e4e0e5c1c6838f0606033c4d6413786da0c1c35e820504020f0c36786ff0d320dfc1c28397014a1c9c0ac80df081a04dc02885630a8a21e430d83c907e10c1e2228764816712ec06483350ece12e43b68491060e1d7c1b6852307c2132432f8625080e10341e181590e4e0e5c1c080b30c8d18261cb87008aeb26e416f45338862109a183c4bb01921d7c06484bb060e0aa43b18533066a1d9c0ed86cf0dfe1a641b6860b05ea1824264828104fa09fc32f88790a861d3431286150aea1c9c0ac840f081a0f4c1f383e30ac5182e2f1860a8c23032c1c9460b8976032419a87670aae1d92304c4bb019212bc17684c90cae1984414854f05ba056439385751386241c3a64533866a) (ReplayFast.packedGroup 6 0x26b427c824b03f909de27282770cf6208c02984c90c4d09de02986270a0a02cc13b44e587c20f02029c00f00a50fa615b821103fd062627187c08183139445587fd00f902f63b580bd018210a440985ef03120e02060c7490e6a1e9415b86eb0d6a1e7447185dd0ef226cc1b683e9018102f64be842d04be134405e852e90330e0c19b88e48bdf0e5426b85ef013902f621480bc8bdf10a40c480bd84b60e5447587a509ca02f20c4c5ef0ed61e9425e87490e6a029438d86eb0d6a09840c481590ef200e4072806d120d1a9e35382190ed51846308803082770e5412e80df017204ea405c9d9107520064de8910814720a413e8213044e029405147f3901618aa3f1c70700ee1c7a374c4dd0eda01dc3b045598dd20f844db87e30dd20f842ac863904b606243a581590f9a1dec05f803901c6233c2be46e983121ba43f1c5590c72097421485ef0e6d1f5e2e180770b55156631c825104ba15640c4862c8ab3141431484d90ce6201c2a7890d0ab20e544a287268ab3141431485588e4306c413842478502091a374c9330c591b961ca88508db31ba43d245ef8a5225ba171c7e910cd06261e1839511ca02d406e40c18072056403685cb0be6038c4e3830b11f6062406082e30bdd191e40c876a8b871b643d245ab8efa1e14226877e8b3f0adc3b042398c521fea0f9c42f0fdd0496108827d120102de2cf82b7110a19ea04cc4d9016e0f843e680bf024a18b41e188e50fe6029404c890f07ca1d8204cc7e310020262092c66d123a19ca05bc4d9072a02dc05283810786203c2d58673097a153c3eb40bd8f4a1cd43b5875b121e207a02cc39500b20e0404ec647070501661ca81f307c21f3404e8125017a016417d41f380ea029426180b70e6e1d744bb87a505261c842ac40b78986139405b85dd121e16fc4a9874c816f13943eb84bd115619ec2df8099056207ca04cc4c3115e26c203ac3950dca1efc292842d09ae266c3f7825500ea0f0c1ed83d705f60e0c05281cb0f9a0f8426180b70d9224f449585e301321f5c11c867b0cfe16fc31285c312a61c922e1c92911621d5c43285c2927b13942f08625121e1d843af876707ca22c2487c5d90fd217742e584bd11560a162b5806a816f1e7c3bd87370eba1db40ac836d050a21fa03ac42d13361efc292839509ae095401e87ef0dca1aec4728321016e243c3d3830305f6016402d80bd133a0ff403a808b0846069a495c4c30bc619ec34085cb0a9e24ac3eb40998132178c33d8681123b172c2a787e28bc71b542f184bd0ece11d415247a787220e340a387a6921f0bec02d818092031c8443f47e380d61f5e3a6881f0e4d1c661e186ba81331e7c3bd873706da056404c40b7816e0f5c38c47bf885a25ba3d3c0d707021c0e1ed82fa8dcb10bc295c52b12dd116e22c845a8c1f05cc22b86868b87084449e41ff8526170a07ac1ff055a07aa06fc0bb04ba0e6c4e080f48133037c04c840c8b5716ac45545998526081c4c882da8aeb26543a8451b932a1d3224ec7bd0eb104ae096812b04791236007860e88bf06cc1384421891a0ce21fac59908410f06007803086d302cc487435392f615d204fc0cd013d0cbe1558764864b0aac3b1431f86d2127218cc809053e25940fd424784fe07ea0eac519049504663df86bc82070f041a9832e81930c9418f8406814312d4139409f849e091a03bc3f50232121403b83f50232121448081030c8e0f541ec83c30192028422f851b106a056c18c82cb03e200c4252832f013e07540eb89c30fae06944df445f87ea0c0c48e89f10f4d0c661ea841b06321f8a08cc10307ae1adc05084bb02320f0c4f9410387ea0eec19081030dca00c208cc3f500ee1c0c08c845e93e711cc4f949bf93fe2804426407780ee26fa4f9ca050c561ddc3cd89f30f41281632b865d100e1914502445f8142117a502c4f10f3a21843bc4a038f3a1e5c44e878e940320a4403862d0c37186c3c749ff8f1a1d1c08d85fb0eb1032629380c893fb111446149fb8d7a1d3a08dc7950f1a11343d040a187ea1f344e6830302360c641978059014127e60ab82dc9393056439649bf8a460504197491d891e24724d9c9f70f1d218e16589c88f4f218c4d9470182e609f410989ce82430a4c4df411d81120474090422f87361c0405c825d045e0e6c12e87a7022e135a4e2c429090a27124fbc7490ef2104439a411f823e02224fac46d0a8d22162e5888493e70db446f49ed88ea1f2a4f5c77508ea1dca4f3c96b0f211c5623a84e1088a10ec38a868a93cb07540c049e38d120b724dfc2110c0914ee35486df0e1e14ea4ddc6a50db61c2c29d4031806a00c41c9497981a2095c4bc8946937310bc4cd40cb81960e424dac44d0ea90cbe1e0832f077921d645c8875081926a63c987730e5e10443a149a7888a228a4c0c8fd0ead25fe3b18765088a1d9a4bcc8350491181630284f492eb07a43264285850a103a24ec36d053e12724b9c2010931247e2728219123d24ce0ac8980811b12a404684a28c1b003c306488d911a089c0b689328c3b111430e495f8596058a3ffc0b30ffd04de12c8136920f1394483495588c625d24a2c4bd12f1161e25585868a1f020c287461d89c218720fcc21303f119d627286748a3726b428d47e787f226a226dc0b30fcd0df611189a68693136c1a4430786fa))))) (q (q (q (ReplayFast.packedGroup 6 0xc0c211824b05a623b41fe81f103b212941ec832b07bd1c86214852910c612144db880d09420b341a889c48a93094431c446384a6034434941d3917a074a22ac44d0f12118c29d444d88aa11344dd42c78ee611343b841f3936a1d4a078c72f089a1cb206fc0b3058d033640581cc811309440d6839b017200fc07880df0a9203340444099872a13944dc81f30131129e25387b48e130d2c384471186da218424f80510e13078c2b146e187d61a24204404f87d6013a364c415082605b41744353840e220c4bd83530ac6116c2a346bf843214f429c8567057a1c8228fc5250a3d1aae1b6879c87d312f41f4431d88ea0c7211cc237047102d625e891e80df02d403740b1816201ba047c08f00dd13fe27f873083d307a44d846a38a961cc234bc73b102e1d7a236c46d0d791a160ac87348ceb0aac4ed465b8f3a1cc415f89db0f0115be3ce84dd0ade01dc3c0414581720512087c21102e6043a2a8c293042215422a5c54b0732032a31ec52509a1152e01a876713421d5c108863d00ee1e041cc81ad09a211bc3c587450a4a05cc3ce83c70a9518f61cc863d1086194601f813a8c7f2114112463d8f3e034c0d68002821f043c14989168c4f034c001454b8a9621da01ac257073225643d48303006a05244bc40358d4600d2069c79f0c7a01bc059879b0f1610b43a28395097a1d9c25780d30722107c3e982490eae095c0b987110c4e1cc231ec79f01661e6c1ca84bd0ece12bc42884d70eae095412b87450e621e2c0b987110c4f176c40f460f878e12ae255829310ee20fc328460d80ea17ba303c5e90bd6158c29a804b07ce0dd43ea460382ae10322f7c52f12dd01661ca8058830310b412a81808baf1d742e187b480b325f412a8843035a01dc02c41cd885a095401e81818cb621c40e681808bab01dc297457582b21cc22a6c8d702d1032e037841b019514ae3a588170ef5147612a897c860f0f5c28e830711c914761eb86ba816f12f405b446f88de01dc3644119840e111408c856489f71b8427d87968a2b084415b89ce8a271edc307866c8a1b22fc43b44ff90ae1c8a27dc4e70f0913e63ce873511921de2045c4dd01150dde33c85f106da21041bb44e9862624b2272c4290a55133e1ca838d871a0e443d3814701ae0e0a246c6531056207a244c51f02921472243c2130eb911be27484eb0efd11963b288670efd0fbe39c81690e9d0eb610389fa863b11144518643043a187420a816709c2190431a86f510720c7425e84af0c7e1fa401783450f96208c31584190b9e07dc1f783ad036209cc13d846508de222c37d86cb078111be38b86e70781119637f86cf0783091c3d843ab8e8611343a04379855a0abc13f89de85ab11d433a41a78a9a2322051c15901450686464815907421032051c8971191016e0c685a510160de412a87a30eba18ac32b80a310160de4129803d031a10ac08f842700b6069c10582d480b710ac0c089e50342016c49b84a486f327643494363885e0bce12a8802815f038c0728091015d0ba629c82f303f509de267838e84070fec00741fd91921e7a0f6c3c70baa240a0eac73708ea1cba0c4c73703121caa0e8c36d0edd06b6216899a834b0524470407388ea1e6a038c77d0efe22743c0406f80de01cc038800e829713243d1411f8912121c00740eb89760ba41e385748187093c4a3401d8432125c24c836312120af406187b0800f05b4003801d044a04444c340dd8a1a07b4288408b86da0f1c46f407b859a003a017c5150956144a012c457120500461f2891a801f23640178603001e12340458011088a014c313862b0cae209c20a81710cc2153c32e864500f6009410388a30a8e11e40fe8352811709dc101800f005e180c02986270c0e18ac32b8829006218f4293808b13961192045c527042605cc112827b045100c602983c10c4d00be46c8277040601dc384802f1356014c313862b0cae201c481802f13561134246402f89ca03740758223005e140428189e50116003c13b820300a600d44d684f9006221ac0ea81a481170744045402f81d6084c02986270c5619842a78657105207f413d822705ba029401788930d2d00be0a5800f005e26b42f740eb80a6189c007862b0cc2153c01789ad08ca06b413d83790d2e096405c811f01d50de60fe8892835b139423281ad01ba014c313800f002218ac330854f0caa1eec32b882703fa064405985d700f6140c221848d08de227418d8167133e099434b86ab02b207143fd82dd12c20a040bb41ad80a6189c00784e5002218ac32f862502f6267c34b81590062214c30640dd801e0c140d6846502f60a74119837901b906b618280530c4e09dc101862b0cc2153c32b85cf105207f403b87090d0a0eac27d84eb03590eae34282770406003c10983050372014c31384e5002218ac32f86250cae173c41381fd00ee1c2405985d700f6009427f8443091a1afc2738957113a0da40b6827d04e616f41d580c88d0b003c10980530c4e0f74044862b0cc2153c32b882903fa00bc4d6827b044e224c05286970bdf0e5c07644e584ee080c00785271396119410980530c4e08a413d81fd00ee1c24059807b004a1234275862b0cae198441485cf0bfe255c2a78227044a09cc1ba889302da24e21e0c277040601dc0078035135a21ac34283c10d2e0f8446041fd8552) (ReplayFast.packedGroup 6 0xe428280d3005a0c1c0a9846f07ca056400186d50cf619fc036862501ca041420440038196045c23a8505085a034c0cb8002822f032c28289e7085a045c25e85070eca00d44d44117819610b401683070a0a279c01f811702760cca0d2c173040e1c3c35486df08ca1d94260867d0d021454322854f051e0d4a0a9c78108ea1dfa08bc77f07ca26a2065c02d022e14940a980cb116e106c26740cb805a045c292842d02a60e5426a80cb04c1054e2398117005a1494360833901bd04fe13e89ce822f1e643cf89e7088a1dec216874b007e0db408b87370a56081c0d386430786186208bc13b022d013e3bd84450e96013c08bc1190eb9013e1ca877b06da1d2c01f813b0e6e0e3401c82fd061617cc321852a805b00b4169802d00ee279c027843108d6045c25d842d08de11d4240847f0dc61ab438986a30eea1d1401c813f0f9e21bc357875702e20e541c181fd03e602943b3857d0cf20dc4072856302a504fe027802d00ee10c42358117097618c433787190afd013e016807713ce1e5c216877308d6045c25d87190f2601dc3cc847d0e861c3c36f846f09e219c44038625027e0754458804f0a16141c1bb413f88de13c4336821d0e8608bc4b18754805b12ec216802d0f261e5c3c487730e860cd43bf402d897610b4237813f005a06943a4873f0e7a1d0439c83c712061eb4337867105da191431288c90e4600d44e18697014a04820d2c37b072606941e3877d02321d421bdc20706f60e4e3c7877902321d6a1bdc1a508da22b209fc6a30f3a1dd43a2878102b200e448183c70cda19c4036862501c615ac204402d885a11e401f802d0e921cfc39e8741078e0094338813b0c4a2324391402d897600fc1bd86b50e361e143c7877906da151c32186490c9604ec42585f30c4a153c4fb87350e1a13e4471817107920f14016813e86f7088c01f837b078e0f441e7813b0e0e1a843b7877d0e560db42a381590072190c325821d00da153c4aa8927015d0dee103865106f6069c369876f0d3a1dc4012866d0cde19cc10e86450a9e21bc2a388e30c9a1b140b3817104f60d5c44582b50d2d0dee396872b0e520cd6012832b86da27d2026c04d04a21d5a193c3e708150b4e169830708d6045c35d42d380ee1e7c4f3879900b20c1c3d284bb078618bc33786450a5507f603b83070d19065e037837a82df07f43bd40f389c211d437a404d8d46084c0ac829309da15bc38986ad0a961e0432d804d078e276c12a866d0ce219cc0098605055a1d141ca85f30c4a153c0b780a5015619341c181970eea0bb4463830901e60d9c01642cd8e5e1dcc3aa850d11910b1e271847b07da1f0214dc3e3078a0d7420342978f4a1e443cf85130e9509de3ce89ed0f2d080e06b82fb0705076e39d85130e99067e0cf86128207115c0a740d981b218e40ed810283e7209c403841309e207c6176871883b718e406c87270d9e1a6437f87650ec6124c23780310322096c3a6829302b20d243da866d0ce608742df854f0cb207842d981230d910366423876301b200c4479825f04ba1cec2fd8662834b1dc439e84a70e9d067615d89e28283093c44040f1906213d206fc3f90405015e1e6829a806313b406f811b08de00c432386b300ae170c07885ab078e219c33c880710ee15640f940f18d6613b406f811b085200c4078839509ae0164081c55904c103c627680df02361acc02b85c30062191c25e8429035a201412e800480af1acc27680df023610a403b85290b56015c0f984d301e213b401886750c8d037e27680310c8e207432a87e90cae201c237862d01be0f1c3eb40df89da00c43238219058218ac32b8655100e1eec06f846f0166206c288810307d60a3422a410388c2114c3c440318d66110c27680310b8601dc2d583c70e42234c08d40dd846e257c3f3403181ba00c408180d5049606341d5841f05fa0cac16386b305a6035412581830d66110c276811b016621b432e85a10bea050407880c306fa07ca0a0c039033a226c18541038062037434785a480630374276830303b600c416685c3066a05040a482a9020616ac1f281a483b70aa419586b3088613b40ed818f059607c42e1833507260a5c4ec84a3049209dc29642978d6613b414b842902350a5e059886d0cae19543308297100e1fa42a7862d103613bc19389e308a90e4e27682cb0b860cd415483e1034b1acc27683d902ff02cc40a40dd86561acc27680dd055206944ec839307c20f7c2138429023602cc31586550fd205fc165891b0b8505fe1f084ed006205fc1fc84fb0a22170a1efc4430d660cac06e89d907220e4c0d284ed031e107441a851706a212841ca852c81bb1acc27680dd07b30b4c08d40dd89da1acc19581d301ba18ac2e1865700ee201c4d285aa83a710ac0c6842681bb0b1c05984d909da0eac43686550cbe208c3f488250c4a0f7c1c983d907c205fc47b80dd129214442d582bb078e074c22a43df817e03444b480f087b3063c125432b89da1acc24285c30656046c08f80d5066a11cc43687b90caa16ac3f487f90f9210942c8432b8d660b4e2a4805703e5083e08f81d9906a109a0bfc3f707e6003a02bc17f0446015a0bfc6b3085e13b41ca88eb09ae170c12a809880af1acc0bf84e5117614a400285c3097a191c4ec84e51176015c294844308520e543e68391041e)) (q (ReplayFast.packedGroup 6 0x212c413864310de1c6c27287130006111424d4017802e16720a3c1d9006f051c37d80370e2e010c031804500c2010402f89bb02e6075201bc14b0e36139438981470df6010c031804500c2010402f853b006e190c10e85650e15052e23781470df6010c031804500c2010402f853b02960a4c18689308297018c030805f008a01042264147828e1c5c0a5823304f624c40d585df0e3619142ac80370e2506ae0a3871709ca1c4c01b864b0a9e20240f481ca8297051c38b814b006e1c4c27285590e3500de2498003006d052e05c86f3014a01fc04081aa828f051c052807f010218ac32f8825029507a613d8930828f08cc13d814683b3059c0eac62b0fbe25c20e5c2ab11161bfa0d5c24101c9052e07280b90de5051e3158821126104de06981368223034c0a540eb833e2132069c0d302de034c0d680d3072a210c3ae814701a61cdc1b1876d042213943d28395052605643cc83f10926064435c86ef0e3e1e1c36c81ab01d60444078863f015619c433982b3056a153c17088870706082427482ed0b6216cc2b181fb06ba114c2ae41ab814a03ae27286d9106e034c3d280eb0eba0d8c090876c835300642a1855b0b1a14f42ff837301fd069637386b10f65067e40380311329005e41488070512084c48a83c3002d060617385fe82df10b4306414780ee016406941378f221e8c09b879f0c56195c40381030f4904de3d1877b0f3e14c40c087910992197c312865d0c8a195c41383310f0e1e642ab844505ea14ac09b879f0ef61af4102871f0d721bbc0ac816f028e0f241f3871110f104de09b8736832f0d940c4c47713f906063ae87a30c56195c414887d0f3211bc3ae87a3090e09f4059879f0e3e1ae437787910c5605b434f844511f2195c32e865f0cc2060417685ff014a1914312854f046a025c17389850df20f0c1c185390f620e5c0b7847700a206220c0c6610a9e208c1008055055a11e40d881ee822320dc36c84f50f490436086811101c9054e39f837d0ea103864ae859c81af00f42d140d381ae00d407087a509ca034a070c03f01ae04ec3ae876d0e960a4c002879102e612ac0f887ec81af1d2c3bd873700720e5406b80e10722273405f83e102b2259c2be806d100e18840a384e50f4a152423785d6828f216c3cf40e181ae038417682fd0e961dec39b803901a615243ae879102e60c242f88827082d038606983950706029435d83c301ae1d2c3bd8737007213942a487a507e21d740ac80e513ae21da06bc39501c2054c4e68391028e035c40c415381c21d2c3c887370eda1dec01c82fd0302054c35d83db07aa1e9441b8787032e1e7c2a885590eb9065e1b688db0049054e17e877b0e6e0bb419b830911ca17e4052815283030bf43bd873707861aec47282ed014a0c242fc81538b0a213a070c15301c20f0c44c4153872a27341c88147040503863a58737072a1dec01c82fd02a61e7c1b6830b0bf217d42c2862305f60e0c05280e1017e0e3c1f088b082a703ac130863881d713942ac87a481a71e7c069877b0f2210b401f874b0f32000c08c875d027603aa069c799000618343a580d3005a03ae39b879f0ef605a406ec03d0c91034e3a5879f01a62684314873711c61dec01e85e081a71d2c3ae81f70f2100f601c815906da20942fb862501ca23ec46480a50a7d00b612b88048007000c401802d007a01dc0c0800312de013c05281cb00de1f3428c80dd01a61a143ad81250ed5034e25d87bd03d203aa027c395013a239201ec03d005b054c069802d000611cc0cb825104b6067c02789e6833f18f429286c10a3e122441e838703b1065e00180cb000600b40a980d30eba279c3bd81190c1a1d2a0c0c1530006034c016825f04ba0e640c0863d0eba1dec3a581190f21060612e825f005a11bc0c082970eb9060612f825d02a6034c0c087790eb61d2408c878e8303054c069844700ee097412f803508ee11bc1418181032e1a4437b86c70e7e1cf439d8739078e0db430981f90d3603c4400866f0cce10e40d9812901fa03e414f85cd0d7e0bbc1944197888e081c0cf82db11ae0eb20c0c2ab0e76146c195875e82a7034c016800308de1e6403b8153006a097c12e83990e861d5431e87970dba0cbc2cc415381a600b43cc847308de1cbc0c08755032e1e5c28f81531249065e03b86dd0599060639780d304a2096c3a1820702a60cbc0f541538e5e00b43cc807701a6178431281530f2e1b74464877282a700b43cc84730d820f8443a410590ee184c36e40d3805a000c3cf807701961e74069804d1005034e001802d0f3e11bc3c980cb0f3a01dc3c083c70d461d9c10c82bf050626bc2ed88070b9e185c27b40cb8a4a25ba016c02d01961e7418381530a0a000c1f281050ece1e4c23f848101a61a8c2a587130d5a1b8c23788030c1a098436a867b0cfe1a044f585cb0c4a153c4a582190cd626241e04105805a032c3ce830702a6141406986a3020a0ffc08bc8330021041600186e4819713b4282803c805b1414016803d8a5e000c4b7402d88ea14140018307005a0754065810504aa063401e81a9035609140c0817b098d0416183802d02a60f9423a89a912d5032e282846509821a042a788e30c1a1d0a016c3070a0a000c23d847d08ea20140d6825704ba1d0c1ff81a512d5000e065842d022e11d43a286a313d6) (q (ReplayFast.packedGroup 6 0x1e403d83590f8501e60e480790592003c0a488c48593056c0e042b58cc2153c32a87bb056a04ac16e412d85b604b417042c186ce100c0fd82dc84a31004128423f842208fa14ac36b078a231a149c65f0c4a19543f486e0805319543dd87e90052195a11ec09104790a3e19e834711bd0a16247849107ea003a12dc07b041f0c0c4f740cd806a033207ac0ff0b12021206bc315062206bc0d440bd817a03d43a440bd817a083c45081cd01ad03d605e820f0e6a1e3c07a87a504b61dac2a4848d0eb5096e11b80d7817a10a4107825a817b03d405e842d0bdd02f61ca820f01ea02f43ce8749072a083c39a878f01ea1de429780d7105a11a2107c1ad006a1dac328820e84b70e54147420f81ea26643d240f581ea054e2948429090a20bc0a987c709160fec1c3820e82a714a440640f580ee13ec3ce877901ea1e3c39a86ab00ee00843cb80030976125c09dc6410c9218d431281a10de903d63ce8779035a1d2401f878f02761d6c08c8796818f00e407a8153018d07be45188610e7907261ee80e880d701ac2dc41538af2020a087c3e507c21cac4ad8760811302cc48d4041852a07241a04021821e1e143bf80890f021df4010873f0082000c0fb8751088a081c24c864b0a9e14940a987610556238c328872a82a70e54416410f89da13ec010873f0efa02243c085130ea21944010873f0efa02243c0820708ae1cac141897509e50226010873f0efa13943c280890ea211bc2d584a6811313942ac878480bf115c10384c48083034c010873f0efa12fc04480410f0a054c3a8810f091a017a0a9c4bf011201043c285590f01043e3be80210e7e1a843b0859f097a043a082c47b0109035e10380d70dd90226082876101a60ac4010873f040e1df404487010ea10226010873f01121cac16088e2820b0084069873f097a0adc08288e30e5619440a941058bba17642e587e90509017e01a872a80431efc010805f0ea1008601083c300ea0e544728785014a1a8428e876103de21cc06985bf0a5219b43c0846f02090086216896f00be1d4401084e5085e14a43c280d305262454339854f13361cac44982f30b3d008601080750f09008602f8751004219c431281ad0e560b243c0405f84b6017a010c77d0f02115c01042c991921dba160c5e1007a1dba063c15912ce031c07242bd836206bc1014285850a24ea0eac15702a207520d0c36d034109663b8854d0c9d033e12c80ce856701bc1c0429f8562207c27f429787c20f9442c8782852317f4042428f91d602f203dc2cb00f50986008874a84af190c310885b04a61af212ac95f01bd094e0a881c6832b06543a04251914e1322039c00300e61e52123c3b9076a052c1e48058848b0a444fc41a9811600aa01bc0810055005e00b80370351069601b81a48483005c01b8606845f005c01b87108457005c01b86be840700dc00b84e883ff00dc00b86c883fb00dc00b8708821f00dc00b810e83f700dc12341f9802e0de20f9c03708b507c601b801705d1001e01b8006803b00dc00b801c83df005c01b83e883d3005c01b81fe82ef00dc0bb41d9802e0c620eac017006e0c7a0e5c0171119071e00b8037053d070e01b8017057906ae00b80370b79066e00b80370385042601b81088297005c2d44147802e143a00fc017006e007a078c037002e24d2073c01706ad038e00b80371241002e00b800a81c3005c2a040d1802e14e2065c0170a79022e00b8534810b005c01b87b08107005c01b8566810300dc00b856280d3005c01b806880ff00dc2a1406b806e157a025c0370095016601b855a808b00dc0fd402b806e21e2014c037002e02cc10c836f12760b0403582c90696248404d85fe804f1364374401780b2005c37380270d9e02cc014807c804f005c3738027005200ac4f486c28057011436380170dce00ac013862b0cba16840e3819b0d96059c0a2404580fe011436182530d25011600b80450dcd01fe00b86e701a201143614059802e1fdc373401780b21b0c03f86c7002e1b4c0158027072a20bc37180d7114901fe00b87be80b3005c1cc88cb002e22dc36586db0d8e03840e34017802e016418386d680b31b4c00b85250dde1394371802b004e01643618035035a1b3c36388670b36229202cc0170a4a1bbc1f284e50dc61b6c20880750d8d005e1ca86eb00fe1b8c29485590dde1b2c04086d7002e016436340178a521bbc36d85590d9600ac013801701cd020626c86db0056009c01483c707ca245405b866d0d9e212c28e80e70d8d01fe24985d50dae1b4c37586db00c7115c249800301150116013802913d101063c084e50f0500de031807f0e36136401b86f700821c5c2168081010614743f786ff0df6084415b80450526177407885bf07861f72041c041072a1c5a03fc0410e2e13940318505006e1bdc020816f0e2d018e01b86f700821c5c216871f00c6032c38d40638fc60f1c26e8081010a103c30f8807101d017e2168802808708ac2ef40418082010c03184c901060204330854f00be0b7a031c6f3006e1bdc03f80810992197c412886901c50186270851080bf0aa40614045852624c2021c6fb0c5619842a7827d1261010637f808301020aac47382de806f00dc0a38716806f010c022805f00c2018c02089bb006e059c0218063008a0184020805f0a76020c04289710b3a) (ReplayFast.packedGroup 6 0x17ea049c0e10126034c27280990179042631980ec820f01dc00b40ff82ae094a077c247078a0ed2076c43d057a10ea070c06f009d036e03b8675002d02be26f87390ea60ac402f409b8422072a04ac34d0189024e0d681cc810f054415d82dc80fb034c3d14071862a0c440d440698cbe189432b86350c76016414d844f0622120c21d403f81660014111865f104a19543dd86570e96086403e89570bfe0dd406880e10aee15cc3bd803f00d200e40ac8983050202ba034c0bf0e6e031405c839701da049c08e40658432195c32a866112ae17fc3dd854f06ea08ec03e80d10aee165c0c38065121207ac062405b8c5619842a7865f0c4a19543f486570b9e0064059817502da05cc130805b0c521ffc3b6827d02ca1e6437c80fd12ae08ac14d81aa80b719543f4818d00b61ffc15485a480c711e44b940418d061024150802a802f11bc00b4029812a08f2010c2b1028e0b642c4804503761bf200bc04100421e0c00b82b1016618ac32a82930fd2246c40d80630052043a031c0210f0602cc32a87e912361c14330854f0cbe189415886a102b20b7c20781e3010a0b043b7404180421e0c00b82b101662054010878300820a0413f82b101661a841f584010c56195c32a8661104e1fa42a7870505be07f401587d90ef9010615880b311ba094448d40178efa01c43c28283002e1d4402080210f0601c43c280930fe50106010878300e21e14031873f0c5619842a7865f104a005c350872b02b2010403487f307a20f3c02c8571015e00e43b7406980e20a0c3c24063832201c43c280210f061e1c05986a100c61d8403484c90cae195433088070b9e1eec2a782ab04320a3448881bf0c5a242410483cf00d501c601087830f0e005c3a8839d0f0218ac32b865d0cbe19844138645104a18942a7809b0ec203bc12680ff0e560564038822d046209ec06d808705b901c601080710f0503fe0a280b902ce05ec20b83050a6d03be01087830d421cfc077872b01eb02e4127817c81df081c0ac89dd128609ec0fc849f081e110c482409b8432026a06dc0a5017223d4395409b8f0e005c3a8839d0f02026c222877e813700843c180b30c56195c2ff86550f76209c350841303020aac03e80550136002c2c740c981920bda04fc2170195025e1b684c90a42197c16c88b480c7095404f818d0e7e060c06d88c50f02005c103875100c6197433080970b42153c29181990552090c0b38595127d027e04f8781118a036e3c2877d0506018c32b8807026a1dfa04fc063002e1d44330854f012e148c154809f13461caa04fc0210f06005c3a8849302b2238c16e873f04f60994038c16700e1025e330854f0cba19140108783002e1d443508473091e124403d800f11fe027c39f872b129e27740fc894281270f0c304406980421e0c350810880ab258410d823a802f084c13e805500d20ac43c382a900c6195c41482270cbe18940cf801705ae081404983e10a4611cc0e880210f06230c350840f0646044c03f401784fa015403482b10f0e0aa403186610a9e0b8400b83e10802100c29184731299024e16b8092802f11bc03482ad055e00843c1821304fa018c32b8829044e21f432f86250cba19142e7805501661a843be816d02ea024c08582d701ce127c0f984590b4e17fc22281b5012e005a049c85b0edd01fe03f861507a501a6237827d00421e0c03186610a9e0b7410986571052089c085805510ae0b6c4c9887d0b9e1a84138816502be04a404981dd0fa203fc2c5858d0b2601fc034817906be062202ac27d042600843c180b300aa1e1c49182b111ba1c1448d881b01b20b7416d868903fa15b403186571052173c113816502ae056407740d984fa084c2ee85db0b7e173c113827102ca079c0998093020e03d202ac78100aa0f840b740558f0209f410980210f0602cc0e780d90ec20aac03186570caa198415a88290f76153c43e822711d201f44c982db00aa064c04880db027d0366010878301b203ac3c241cf80421e0c31586570cc2067c2a7878510fe03643b0416f80421e0c31580210f0609f410984930166195c32a86611052067c3f487bb0a9e21f4113878512361be43c381190ec20aac474807d13260b6c3fa819300aa024409fc0c5041216dc2bd41198a4e108406f80d9931a1f0c03d4063804218ac3c1403d88f20212013c39d0985004e06c8767004e1cec00987270ebe25fc01e4027804e1db40a9876700ea1dac0318762804f009c3b384e501321daa013c505085a124c30640138026009c3a640138ca2046400984cd073625f2013c119002613341cd897d0e76004c3b1813f0ed6009c214876680270e6c00984d6827f1cec08c84e50ec6088c3b382070a4a04fa013c0270a2504663af839b10be1d34468873b02de1dac27287670ec604643b2416f804e0e6c42f874d11a21cec268842903b6152a09fc1730e9a18a4261813e802705bc12f873b04ba1d340e7876b004e004c3b381db8a261d8a0e7c39b09ca12fc12e874d04be1cec31e876d0ec61d9c3b2807303ed05be1cd84d100ee0c1c06c852e802713943b589b90e761d84402825d0e9a0f1c00981730ec5036627280d90ed5018e3af84570926018c0108077039e1c9c01e816f0e7500f61b6803d0c92151a0e7c027035a19440ed414985f60e1203cc80d060a073c0e489cb11de)))) (q (q (ReplayFast.packedGroup 6 0xac40c4850304f603541c283810642005c07b8033072e0472019c189002e03dc00182b109c202d403080d30cf21a042e7854f024200cc05040b58312005c00180f70fc2018203dc09310aa034a01bc15702a200da016c05f00fa0f9406a84e108a2113c08482b1005a19e4008802f095a12bc23f8481086a10cc08c804b84e209e40fd80ca805b017c03e82b107ca046c06a84e108a2113c08484430b9e179c016807b086e04f406e83b3009609c413d80b481bb0f0c1d4850304f609d203dc05f00fa0ac41f2810901aa113c228802d005e19ec31a85e70b9e138403d402d8bce173c1f284e108fe120421a8433025a0f24022808501f600b425a827880f7110406e81b3079203bc137826d00f6027205ac07d07ca035427082b10b9e04f405a80d3005e19fc31285e70766012c138827d012605040a4c8b300ed04f625a83af04f1037622083b103660dcc06e412d89c211fc2408433076a03ec07c80368233174c2d787d5005a0114065c0fb0109028644a8076812f179c2e787d501f2028203dc44f08a20164022827104e610dc0d881b301f606ac0a5808505e20bfc175405f8076046c2218527045201e4448404b843e004a01ec07b04aa083a01dc0d5019a111403a40358062053a013c4e706d1002e3a780270886041c3aa80930d2a18ac32b865d0cbe208c40386450c4a240c3ad800b129600d43ab852708ce08a40e488a9029100d61b68603012d002e0498107004e110c3158657100e240c3ad865f0c4a19742fa86450eaa02cc00589570d2a0f841f383e3118a1d5c1b68521027a018c11780cb0106154c46485ed0076098a013c093004e1d5c01e83e1118a00d201ec093117a009c3ab803d0126101c1ad804b006b1d6c31580350cad012e0138757118a149c40681c101bd00f608383c31122017a013c75501261a54083836d0992197432f88230c8a17d4312803d1296216c301815102b2025c222844b004e011402584770aaa17ac0b4803b05f1025e12b847710c100f604984c90cbe189432e85f50c8a0db434a83e707c600f4290813d045e018c2a980830bda032c464809700760c442ae830b05de0c02065c3c5035100f61f183e701261324330854f0cbe189432e864513aa1d6c1b68695004e103c0d685c505c1009e225844902ae0754022803c8017066432b8027029a041c31a88270eaa1d5c25980930d2a1d4c47e862b082a197432f86610c8a18942a7806300160f141e480cb087e0e84097874e819705840de804502ce0214103826b0259002e049862b0cba19140318827082a058434a800a812f0db40d28520801718ac330854f0d3e179c2e7822102320c5418880cb0016020c2f58071012e0bda08cc6350bce12d4259843f04de0eda013c1990cae009c01a875a804f0464013414d896a12cc083833b07c605343ab87550626066432b85e70762017c293880d00f6009a0a6c75306ca041c1f184b50966024c31586570cba209c2f3864511fa217424f8547092e0584102834707621f641e48166825f0db442d81a30c06054404081f30d7901c615780fb09ce09d413982db05ba06ec0d984b5044205340978071077106b6207832303530f240e341a581fe103a0d1c36d081a252c07f41998c56024a076c1dd01d9000610a8000802f0efc00b41938776005a0c6c3bd002d0406080801683130f5c00b418787ee005a0c1c3f3002d03b60dd8240800f139c07640018002001a0c0c41903fd05f626e81ec82f31adc13b4177940602ba0b9c129115505be00d81f082cf00640bb416582521c1205dc0bb11a9000e001829682a7000c0d141478006099a0a2c003034904fe001849c8237000c08d413380061bc2094c0030a890496001860a8243000c2e8411d8006161a033c00300cd044e0018268821f000c3a3410980061ac2070c0030a610356001879481a7000c3b440cd80061e6a05ec0030a5902be00187a0813b000c3bb409380061d6203bc0030e6501d6001878c80bf0f1c3ad405380de0274159402386ea0844011816d029616d40f0815702b2072a027c8290c3600d64038077134a005a016c4e30771004e00186b10f2a03f407c8070800700d4009802d01c2013c0018075085a06b405e860d01b61c92001c0e10ea61d3c0168757006a004c1558739040e014c05e805f110625ec183801709d6038401687570d2a000c3aa8981021205a202fc02d0bbe1914001816880a700d400982ab09be0a0c02f404f81c200d4261827d00a6024c0578741019a013c11340cd805a170432280030e8611140f740af806a004c155839501c2130c25f8075017a137c0cf894500fa01dc00b83c70242013e052804e812700d4009802d0125014e01a8013005a014c049c6a3009e0564052812480a700d4009827d055600b442b85dd0b7e194c0018258806b00d4026c255050a096c2914035809a034c01680e1019a00d402980bd050602bc0cf85db053d014e0168035019a038418380030126034c00b83e501a600b414f89410549013601680e1019a013431380d2809b00b403b8255050a27343e686c10606035405e8053009a263a06ec1ab01dd024e39c874f0e4a1d5c06e83ee805b054c0708093000a034c25e80130852139405e80e1005a043c39280310585043e04980d3097a004c27280bd085200b40cf85db103e1c8c39680998062) (ReplayFast.packedGroup 6 0x48403a80f901fa03ec31a8109005a035400981b101ae039c23b808502de01141e28560802f270c3818130802b000c05980050016041c237804d0986005c00a86a5064a1e243b1878b04fa18ac0ca86570322173c22f8064802f000c002804d0986002c293880d090a08a441e8489059e09ec47782fb02b608d40e481c0802b002c083862b098600541b983750cae20a43ed86610a9e197c312865d0c8a00bc01b8765065e09f400b403786e60dd444e81970d3e11140b680630296022c04185e907ce04bc064402f8cae20a43ed86610a9e1d9c15f8865002f0914449809a802b18ac32b846f016617fa008c3c902a9003622c8582800b000c002875d00fa121c3c8813704fa044432b865f11f220a4312887d12260034275805a801b1ae43ae84ed0312005c006873707c205640558014800b00dc01f80750006004404980050cf61a042df854f0ca6207c01d40058006004400283e50562024c01783e50562084c13e8109005a03542fd810f08c601dc08e8159103e03ec2ee85e1033608742df8625111e0102002c093022e017c002401187ca0ac4049827d09c604940b980d30022045c33d86790d0202dc2e580970a9e024405686f9012900fe0218037800613b40c4800d07c2005c01b80770212024c03a815904fa207c2ee85e10b7e1894091871d02ea005201bc0030c5619543f48189001a0f840444017831204c44a8832101950056204868300fd0036006818d03260e5c2c083210709004603d80d305c616ea007c47302c9003619681928007004400683db0c12005c0268011002e003c00184c90cbe209400a86610a9e19543f4865d0bea195c2f385cf04f600dc15482b10e6e1dec3cc8071007d012e1b083e3081900fe0018011001a0f6c059823711fe01bc13083850072031c176833e806f195433087e90a9e0b743ff803e801f0044006801708de000c264831b04f600dc154800d07b601bc0b18385001e0c840c940378cae195432f86610b9e1fa4412854f002a0b6c16e8037007f056439b403781661a240ab8020802f005c1ce8011001a0f6c001831b04f600dc19282bf065e1a7c17680ce806f132432f8825002a19842a782dd0aea0b6c16e8205040222e44e48197006d005e008846f0c5209ec0018017130604f200bc003002200341ed8629007e0b4414e81b700de0e141908017032604040a9800f023e082c0c5403f826e015426487eb0235005e00b86d10319004607683db00220bec1c5401180220134025401181da0c140c48003002202e40a0812d07160bb4315846f0c5202cc32a87e90f761ffc35c87990f221db411c803f02ba136a008c0ed00060c14025887b099208dc0c483c30cc2153c32f88250caa1fa4059826100221dec39b88c107ce0f8c063404b81da0c14037804a80ab04dc26484e30caa1fa41f285e2809708cc0bd815280871324008c6550fd202cc008403383be19543dd8657104e01a40a58055030a113c03582088007000c026803300060c1414e8043019a21ec08780750312035403e82b10639010e001802d00660f0c0c48305053a01d40a0887b021e01dc0ac839d00fa0f9403b809d00721024310821d00da039405288888067182401980770006010c025804d00f9012e13d8073112a17643f482a507ca0172021c003009a00cc0708500806703541ce807d09c201dc0ac8109013a02ec13d800d0636119c15888950bb617642f085cf0fd21894478803307ca025c008802f095e0474240827101f602040d7802a8007000c1cb8052800701dc030830503720f0c001807d073a033406a8107005a01d40698109013a0db446480b5034e188430f862308f211dc10e85cf0bce051c15580a300860a041f38203038e0bd4194404388ee11e4273841305ea012c0218439076901863048060808703ec07c8085038e010c0ec406180ee0564001807d073a033406a810709ce0184076827b05ba051c2ed85e1013a173c312836d0142028a076c503119a033e0378384816b139c09d886080c30aac0694003800601cc03a80cd01aa138406982b70252199433c86350f961a042a7867f0c4a179c33d85cb043a18740878715061e00b4282810901c201842808189060a02d403b80b9019d02d618a8313062205640d082df0826015407682f680c30adc084827b05ba021c0ab80070169000e001818901a6219c33d821d005a01d4030838b01d30bb4209406181a6000c0c488670cfe18941f283c30291000e0a1860901a60adc09480d501d201844338003031a19a41c7832101ed050e06982b7025203541f0806101d31a042a7860900ee056416e827b0177140c05d80e8827b1cdc1f2817e825b0a7406740ad805202b206bc4e7005a042421d80d7087901760c4850507c2038402e40f781ee0e1208dc1890a0a02cc070828b00bb13f428081d7032606343e2805c823310fc21e847f062d041623e810482270d441a7861081bb0db416a40a9821202040a280a90055028620683a304e500b6016807480bf118c03b400f830e060c007403b80ee118c087402d8236017c01d8443005a00ce03e81890a0603542708033019602841bf80dd031a03de1cb806f0b01037613d807d07c20d540c3811f001e0e5c1c4838700ee03740fa817281bb063c0e9824900de044a065c1930286005a050c6d1123210140c6403380fa)) (q (ReplayFast.packedGroup 6 0xc06a40078062002a002c00100060332000c003000201dc002800701a6036c0054007809a0016005800300fa000403b802d058500060058003000200b40838075120619b410e80e900110006005800300020494069807d0062053c00286668003000400580070cf2201c01a4007800601f401b8029001e001a005c0030049000607a800080130e2c0004007800202c4003805b0d99001e2158007095212841068010800f044c0ad40038002001c009800b002a0084315865f104a19543dd865d0c8a195c2e78827003600ac0138219020e010c0598003001201141ba8373001a00ec02e806100be005c0b5801f05da03440d5838b004600e400e810d08ee070c0204003800e006c00a800b0c56195c41386550f7600ac0138107008602cc0c88055000600ec02e896100c90056003801b005602cc3158001020e009c10c8657008a19842a786550f76209c01d849300161414021805500a6000c00a839712da00cc03482de805718ac32f8661104a18942a78013020e095401e800111fe00240618023007208dc0348967009602fc063824b024e2782014c80b0001006e00380b30036004c31586550fd219842a78657104e0ac400d80490016010c162896d007600542e3802b01e2066c345400780621802002c397007d00060028001004a00a404980750266009408383c7102219b410e802d08260354339854f0ce218943378645095e01ac0b681750c1e1f942568109013a1abc178802f019a001c031836d0d7a03fc19380a8805f124c047808b0b6214cc0154007878e0144036817c800b00040128029020e0f1c03a862d0cda0874016841305da0094049802f020e042409f80a5138601dc04e8007000900a6000809300ea0094084807d0266011c0668457132e19dc336866f0ce6043c2df86450a9e021c01484af024a013c112846302ea01dc44980ab0a120ae407385e48053000403a804701260334012807d132e199c3f48028808f124c00080250266024c03a80590bb619e402384af024a019c0c88463005a035403b8995009e0d240ac80a70cda02ac0f0821d030216ca033c075004a02640874059833e0092023c00100fa024c014c2c5004a0424109819f0e0a0ac448d85c90bb60d2c3fa81e900ce00a40714005843a1abc20a841300b205b4178814b000a011a019c46f0065000e001856880cb11bc032406d88de0a3a035c46f0c7d01a6001868480c3000c0bb405f800612e202ec0030975016e00182a680af11bc3d6405580061a9a027c46f13150126237881a808f11bc25b404588de17fa021c0030d69010623782728077000c3cb4037800602f2013c0030ed5009600180ae8047000c39a402180061e7200dc0030f49004e00187788023000c238400b80061e3a004c0030e91001e237828904260f4405586048003000c0008009004e002a000c009001618ac32b819f000e18ac32b8827002600240058021000618ac32f86250caa1eec32b88270926041c05984bb0f2e12e420a801b111e05b425a80110e6a118c000876a8043000c003862b0cae209c004800b0e9215943cb401b8006006c3cb4007800e0024075800a800f002400580210006008c3cb80b30c56195c32a8661104e20a42a78413082a223c0b6800303221e5c35a81070f5e052c2da877905ea09f402c800703c1008e001862b0cc2153c32b88290caa1e5c22881910d6a041c05982130f5e09f44ab8023009a1daa010c009000618ac02786568013000c004803b006e009401080b30c56195c32a88270c6a1fa4001878f09261e5c25c817901e6227c33281e5068a0b9409c8290804b0084004804308de18ac32b880700ae0a64012846f0c56197c31286550fd2195c02080b30d4a01141e383e50f72274408284951091010e00180210d6a1e3c31587b9058e0f9432e865f08fa1914312812f0ef10106237845d079624ba01fc7bb0fd20302010c003004200dc3d24021804200de07580088043132c0c8803f0012000c23786b501660ac4109827d11ba1c1448d881b01b21eac01b82dd03c607f42d88209008e01244c98343004100fe00180430f4a00c400189d30f4900ee07587a48013000c237875d0ea61a543ad80b30c56195c32a8827100e18d43f884cb03221d54018880f10de04d43ec81150056059c151800902c2057c2d68119074a10fa01bc46f033900be0ba8686804f03ac3c7401981ba0272000c197104e111420a816d111e179c41482110166255c013837500020062008c0b312ae0a5401383750296022c02c85e900220db417b401b8f5e195200cc0d100320f9c0958408803315dc04280c5047d0006258839f074e0e943ec800101dd005e22881710829005622881c50829004e00d8019082d001e10982870216089a002c215013d000e00985db000a000c005801504fa001c293880d04520aa403c8893112201dc4548130800f005400280cd009a005400180050016004c2ed86f904fa041c06982ab11260b6c12280770402081406982ab04fa13ac03a8109005a035400b85c10b7618c431b85cd000e048423b80fd0302021200bc27d0426089c0528016802700140268003000a002c00a8075042609f4414822502da05d4329810f005e004c066402f8a4e2314242842b107a037c105808c8027173c00180050016005413e810709d6084c06982ab04e2) (q (ReplayFast.packedGroup 1 0x15c31282ed1192002403b4001820e000c0068005000e01f4000801901a50006005800d000a000c000807500fa01cc081866f0c8a269c014810e801b) (ReplayFast.packedGroup 0 0x1809d001a00040058005000601d448583c70ce2))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok2474535 : (runProg 6 (evenMask 217) (s2474535,get4 s2474535 0) p2474535).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit123444.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H3_R1_H3_R1_H2_R1_H3_R1_H2_R1_H1_R1_H1_R1_H1_R1_H3_R1_H2_R1.H4 := by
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
  have Z189 := (m.lowC 3 1 [2, 1, 7, 11, 35] (by decide))
  have Z190 := (m.lowC 3 1 [2, 1, 7, 19, 35] (by decide))
  have Z247 := (m.pinC 5 0 (by decide))
  have Z248 := (m.pinC 5 1 (by decide))
  have Z255 := (m.upC 5 0 [7, 13] (by decide))
  have Z256 := (m.upC 5 0 [7, 21] (by decide))
  have Z257 := (m.upC 5 0 [7, 37] (by decide))
  have Z261 := (m.upC 5 0 [13, 21] (by decide))
  have Z263 := (m.upC 5 0 [21, 37] (by decide))
  have Z264 := (m.lowC 5 0 [4, 7, 1, 13, 21, 37] (by decide))
  have Z271 := (m.upC 5 1 [7, 13] (by decide))
  have Z272 := (m.upC 5 1 [7, 21] (by decide))
  have Z273 := (m.upC 5 1 [7, 37] (by decide))
  have Z274 := (m.upC 5 1 [1, 13] (by decide))
  have Z275 := (m.upC 5 1 [1, 21] (by decide))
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
  have Z296 := (m.upC 6 0 [14, 38] (by decide))
  have Z298 := (m.lowC 6 0 [7, 4, 2, 14, 22, 38] (by decide))
  have Z301 := (m.upC 6 1 [7, 14] (by decide))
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
  have Z396 := (m.upC 8 1 [9, 10, 0] (by decide))
  have Z399 := (m.upC 8 1 [9, 12, 0] (by decide))
  have Z405 := (m.upC 8 1 [10, 12, 0] (by decide))
  have Z417 := (m.lowC 8 1 [9, 10, 12, 24, 40] (by decide))
  have Z421 := (m.sepC 9 (by decide))
  have Z424 := (m.upC 9 0 [8, 11, 25] (by decide))
  have Z427 := (m.upC 9 0 [8, 13, 25] (by decide))
  have Z433 := (m.upC 9 0 [11, 13, 25] (by decide))
  have Z443 := (m.lowC 9 0 [8, 11, 13, 1, 41] (by decide))
  have Z446 := (m.lowC 9 0 [8, 13, 1, 25, 41] (by decide))
  have Z450 := (m.upC 9 1 [8, 11, 25] (by decide))
  have Z451 := (m.upC 9 1 [8, 11, 41] (by decide))
  have Z457 := (m.upC 9 1 [8, 25, 41] (by decide))
  have Z460 := (m.upC 9 1 [11, 13, 41] (by decide))
  have Z463 := (m.upC 9 1 [11, 25, 41] (by decide))
  have Z466 := (m.upC 9 1 [13, 25, 41] (by decide))
  have Z468 := (m.lowC 9 1 [8, 11, 13, 1, 25] (by decide))
  have Z474 := (m.sepC 10 (by decide))
  have Z477 := (m.upC 10 0 [11, 8, 26] (by decide))
  have Z480 := (m.upC 10 0 [11, 14, 26] (by decide))
  have Z496 := (m.lowC 10 0 [11, 8, 14, 2, 42] (by decide))
  have Z500 := (m.lowC 10 0 [8, 14, 2, 26, 42] (by decide))
  have Z503 := (m.upC 10 1 [11, 8, 26] (by decide))
  have Z504 := (m.upC 10 1 [11, 8, 42] (by decide))
  have Z506 := (m.upC 10 1 [11, 14, 26] (by decide))
  have Z507 := (m.upC 10 1 [11, 14, 42] (by decide))
  have Z510 := (m.upC 10 1 [11, 26, 42] (by decide))
  have Z516 := (m.upC 10 1 [8, 26, 42] (by decide))
  have Z519 := (m.upC 10 1 [14, 26, 42] (by decide))
  have Z521 := (m.lowC 10 1 [11, 8, 14, 2, 26] (by decide))
  have Z527 := (m.sepC 11 (by decide))
  have Z528 := (m.upC 11 0 [10, 9, 15] (by decide))
  have Z532 := (m.upC 11 0 [10, 15, 3] (by decide))
  have Z550 := (m.lowC 11 0 [10, 9, 15, 27, 43] (by decide))
  have Z551 := (m.lowC 11 0 [10, 9, 3, 27, 43] (by decide))
  have Z552 := (m.lowC 11 0 [10, 15, 3, 27, 43] (by decide))
  have Z553 := (m.lowC 11 0 [9, 15, 3, 27, 43] (by decide))
  have Z556 := (m.upC 11 1 [10, 9, 27] (by decide))
  have Z563 := (m.upC 11 1 [10, 27, 43] (by decide))
  have Z574 := (m.lowC 11 1 [10, 9, 15, 3, 27] (by decide))
  have Z575 := (m.lowC 11 1 [10, 9, 15, 3, 43] (by decide))
  have Z576 := (m.lowC 11 1 [10, 9, 15, 27, 43] (by decide))
  have Z577 := (m.lowC 11 1 [10, 9, 3, 27, 43] (by decide))
  have Z578 := (m.lowC 11 1 [10, 15, 3, 27, 43] (by decide))
  have Z579 := (m.lowC 11 1 [9, 15, 3, 27, 43] (by decide))
  have Z580 := (m.sepC 12 (by decide))
  have Z590 := (m.upC 12 0 [13, 28, 44] (by decide))
  have Z596 := (m.upC 12 0 [14, 28, 44] (by decide))
  have Z599 := (m.upC 12 0 [8, 28, 44] (by decide))
  have Z602 := (m.lowC 12 0 [13, 14, 8, 4, 44] (by decide))
  have Z619 := (m.upC 12 1 [14, 8, 44] (by decide))
  have Z627 := (m.lowC 12 1 [13, 14, 8, 4, 28] (by decide))
  have Z635 := (m.upC 13 0 [12, 15, 5] (by decide))
  have Z638 := (m.upC 13 0 [12, 9, 5] (by decide))
  have Z642 := (m.upC 13 0 [12, 5, 45] (by decide))
  have Z644 := (m.upC 13 0 [15, 9, 5] (by decide))
  have Z647 := (m.upC 13 0 [15, 5, 29] (by decide))
  have Z648 := (m.upC 13 0 [15, 5, 45] (by decide))
  have Z650 := (m.upC 13 0 [9, 5, 29] (by decide))
  have Z651 := (m.upC 13 0 [9, 5, 45] (by decide))
  have Z653 := (m.upC 13 0 [5, 29, 45] (by decide))
  have Z664 := (m.upC 13 1 [12, 9, 5] (by decide))
  have Z667 := (m.upC 13 1 [12, 5, 29] (by decide))
  have Z668 := (m.upC 13 1 [12, 5, 45] (by decide))
  have Z670 := (m.upC 13 1 [15, 9, 5] (by decide))
  have Z673 := (m.upC 13 1 [15, 5, 29] (by decide))
  have Z674 := (m.upC 13 1 [15, 5, 45] (by decide))
  have Z676 := (m.upC 13 1 [9, 5, 29] (by decide))
  have Z677 := (m.upC 13 1 [9, 5, 45] (by decide))
  have Z686 := (m.sepC 14 (by decide))
  have Z688 := (m.upC 14 0 [15, 12, 6] (by decide))
  have Z691 := (m.upC 14 0 [15, 10, 6] (by decide))
  have Z694 := (m.upC 14 0 [15, 6, 30] (by decide))
  have Z695 := (m.upC 14 0 [15, 6, 46] (by decide))
  have Z697 := (m.upC 14 0 [12, 10, 6] (by decide))
  have Z701 := (m.upC 14 0 [12, 6, 46] (by decide))
  have Z703 := (m.upC 14 0 [10, 6, 30] (by decide))
  have Z704 := (m.upC 14 0 [10, 6, 46] (by decide))
  have Z706 := (m.upC 14 0 [6, 30, 46] (by decide))
  have Z717 := (m.upC 14 1 [15, 10, 6] (by decide))
  have Z721 := (m.upC 14 1 [15, 6, 46] (by decide))
  have Z723 := (m.upC 14 1 [12, 10, 6] (by decide))
  have Z726 := (m.upC 14 1 [12, 6, 30] (by decide))
  have Z727 := (m.upC 14 1 [12, 6, 46] (by decide))
  have Z729 := (m.upC 14 1 [10, 6, 30] (by decide))
  have Z730 := (m.upC 14 1 [10, 6, 46] (by decide))
  have Z732 := (m.upC 14 1 [6, 30, 46] (by decide))
  have Z739 := (m.sepC 15 (by decide))
  have Z742 := (m.upC 15 0 [14, 13, 31] (by decide))
  have Z746 := (m.upC 15 0 [14, 11, 47] (by decide))
  have Z749 := (m.upC 15 0 [14, 31, 47] (by decide))
  have Z751 := (m.upC 15 0 [13, 11, 31] (by decide))
  have Z752 := (m.upC 15 0 [13, 11, 47] (by decide))
  have Z755 := (m.upC 15 0 [13, 31, 47] (by decide))
  have Z758 := (m.upC 15 0 [11, 31, 47] (by decide))
  have Z789 := (m.lowC 15 1 [14, 13, 7, 31, 47] (by decide))
  have Z795 := (m.upC 16 0 [17, 18, 0] (by decide))
  have Z798 := (m.upC 16 0 [17, 20, 0] (by decide))
  have Z800 := (m.upC 16 0 [17, 24, 0] (by decide))
  have Z804 := (m.upC 16 0 [18, 20, 0] (by decide))
  have Z814 := (m.lowC 16 0 [17, 18, 20, 24, 48] (by decide))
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
  have Z882 := (m.upC 17 1 [19, 21, 25] (by decide))
  have Z894 := (m.lowC 17 1 [16, 19, 21, 1, 49] (by decide))
  have Z895 := (m.lowC 17 1 [16, 19, 25, 1, 49] (by decide))
  have Z896 := (m.lowC 17 1 [16, 21, 25, 1, 49] (by decide))
  have Z898 := (m.sepC 18 (by decide))
  have Z900 := (m.upC 18 0 [19, 16, 26] (by decide))
  have Z921 := (m.lowC 18 0 [19, 16, 22, 2, 50] (by decide))
  have Z923 := (m.lowC 18 0 [19, 22, 26, 2, 50] (by decide))
  have Z931 := (m.upC 18 1 [19, 22, 50] (by decide))
  have Z933 := (m.upC 18 1 [19, 26, 50] (by decide))
  have Z942 := (m.upC 18 1 [22, 26, 50] (by decide))
  have Z951 := (m.sepC 19 (by decide))
  have Z952 := (m.upC 19 0 [18, 17, 23] (by decide))
  have Z957 := (m.upC 19 0 [18, 23, 3] (by decide))
  have Z963 := (m.upC 19 0 [17, 23, 3] (by decide))
  have Z973 := (m.lowC 19 0 [18, 17, 23, 27, 51] (by decide))
  have Z975 := (m.lowC 19 0 [18, 17, 27, 3, 51] (by decide))
  have Z976 := (m.lowC 19 0 [18, 23, 27, 3, 51] (by decide))
  have Z977 := (m.lowC 19 0 [17, 23, 27, 3, 51] (by decide))
  have Z988 := (m.upC 19 1 [17, 23, 27] (by decide))
  have Z992 := (m.upC 19 1 [17, 27, 51] (by decide))
  have Z998 := (m.lowC 19 1 [18, 17, 23, 27, 3] (by decide))
  have Z1000 := (m.lowC 19 1 [18, 17, 23, 3, 51] (by decide))
  have Z1001 := (m.lowC 19 1 [18, 17, 27, 3, 51] (by decide))
  have Z1002 := (m.lowC 19 1 [18, 23, 27, 3, 51] (by decide))
  have Z1004 := (m.sepC 20 (by decide))
  have Z1013 := (m.upC 20 0 [21, 28, 52] (by decide))
  have Z1019 := (m.upC 20 0 [22, 28, 52] (by decide))
  have Z1022 := (m.upC 20 0 [16, 28, 52] (by decide))
  have Z1027 := (m.lowC 20 0 [21, 22, 16, 4, 52] (by decide))
  have Z1055 := (m.lowC 20 1 [21, 16, 28, 4, 52] (by decide))
  have Z1057 := (m.sepC 21 (by decide))
  have Z1060 := (m.upC 21 0 [20, 23, 5] (by decide))
  have Z1063 := (m.upC 21 0 [20, 17, 5] (by decide))
  have Z1067 := (m.upC 21 0 [20, 5, 53] (by decide))
  have Z1069 := (m.upC 21 0 [23, 17, 5] (by decide))
  have Z1073 := (m.upC 21 0 [23, 5, 53] (by decide))
  have Z1074 := (m.upC 21 0 [17, 29, 5] (by decide))
  have Z1076 := (m.upC 21 0 [17, 5, 53] (by decide))
  have Z1077 := (m.upC 21 0 [29, 5, 53] (by decide))
  have Z1079 := (m.lowC 21 0 [20, 23, 17, 29, 53] (by decide))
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
  have Z1124 := (m.upC 22 0 [20, 30, 6] (by decide))
  have Z1126 := (m.upC 22 0 [20, 6, 54] (by decide))
  have Z1127 := (m.upC 22 0 [18, 30, 6] (by decide))
  have Z1129 := (m.upC 22 0 [18, 6, 54] (by decide))
  have Z1130 := (m.upC 22 0 [30, 6, 54] (by decide))
  have Z1132 := (m.lowC 22 0 [23, 20, 18, 30, 54] (by decide))
  have Z1144 := (m.upC 22 1 [23, 30, 6] (by decide))
  have Z1150 := (m.upC 22 1 [20, 30, 6] (by decide))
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
  have Z1196 := (m.upC 23 1 [22, 19, 55] (by decide))
  have Z1202 := (m.upC 23 1 [21, 19, 55] (by decide))
  have Z1213 := (m.lowC 23 1 [22, 21, 31, 7, 55] (by decide))
  have Z1220 := (m.upC 24 0 [25, 26, 56] (by decide))
  have Z1223 := (m.upC 24 0 [25, 28, 56] (by decide))
  have Z1225 := (m.upC 24 0 [25, 16, 56] (by decide))
  have Z1226 := (m.upC 24 0 [25, 8, 56] (by decide))
  have Z1229 := (m.upC 24 0 [26, 28, 56] (by decide))
  have Z1231 := (m.upC 24 0 [26, 16, 56] (by decide))
  have Z1232 := (m.upC 24 0 [26, 8, 56] (by decide))
  have Z1234 := (m.upC 24 0 [28, 16, 56] (by decide))
  have Z1235 := (m.upC 24 0 [28, 8, 56] (by decide))
  have Z1269 := (m.sepC 25 (by decide))
  have Z1291 := (m.lowC 25 0 [24, 27, 29, 17, 57] (by decide))
  have Z1292 := (m.lowC 25 0 [24, 27, 29, 9, 57] (by decide))
  have Z1293 := (m.lowC 25 0 [24, 27, 17, 9, 57] (by decide))
  have Z1295 := (m.lowC 25 0 [27, 29, 17, 9, 57] (by decide))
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
  have Z1353 := (m.upC 26 1 [27, 30, 18] (by decide))
  have Z1370 := (m.lowC 26 1 [27, 24, 30, 18, 58] (by decide))
  have Z1371 := (m.lowC 26 1 [27, 24, 30, 10, 58] (by decide))
  have Z1372 := (m.lowC 26 1 [27, 24, 18, 10, 58] (by decide))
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
  have Z1424 := (m.lowC 27 1 [26, 25, 31, 11, 59] (by decide))
  have Z1426 := (m.lowC 27 1 [26, 31, 19, 11, 59] (by decide))
  have Z1427 := (m.lowC 27 1 [25, 31, 19, 11, 59] (by decide))
  have Z1428 := (m.sepC 28 (by decide))
  have Z1433 := (m.upC 28 0 [29, 24, 20] (by decide))
  have Z1436 := (m.upC 28 0 [29, 20, 12] (by decide))
  have Z1445 := (m.upC 28 0 [24, 20, 12] (by decide))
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
  have Z1496 := (m.upC 29 0 [31, 21, 61] (by decide))
  have Z1497 := (m.upC 29 0 [31, 13, 61] (by decide))
  have Z1499 := (m.upC 29 0 [25, 21, 61] (by decide))
  have Z1500 := (m.upC 29 0 [25, 13, 61] (by decide))
  have Z1525 := (m.upC 29 1 [25, 21, 61] (by decide))
  have Z1526 := (m.upC 29 1 [25, 13, 61] (by decide))
  have Z1528 := (m.lowC 29 1 [28, 31, 25, 21, 13] (by decide))
  have Z1529 := (m.lowC 29 1 [28, 31, 25, 21, 61] (by decide))
  have Z1530 := (m.lowC 29 1 [28, 31, 25, 13, 61] (by decide))
  have Z1531 := (m.lowC 29 1 [28, 31, 21, 13, 61] (by decide))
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
  have Z1578 := (m.upC 30 1 [26, 22, 62] (by decide))
  have Z1579 := (m.upC 30 1 [26, 14, 62] (by decide))
  have Z1581 := (m.lowC 30 1 [31, 28, 26, 22, 14] (by decide))
  have Z1582 := (m.lowC 30 1 [31, 28, 26, 22, 62] (by decide))
  have Z1583 := (m.lowC 30 1 [31, 28, 26, 14, 62] (by decide))
  have Z1584 := (m.lowC 30 1 [31, 28, 22, 14, 62] (by decide))
  have Z1587 := (m.sepC 31 (by decide))
  have Z1595 := (m.upC 31 0 [30, 23, 15] (by decide))
  have Z1601 := (m.upC 31 0 [29, 23, 15] (by decide))
  have Z1609 := (m.lowC 31 0 [30, 29, 27, 23, 63] (by decide))
  have Z1610 := (m.lowC 31 0 [30, 29, 27, 15, 63] (by decide))
  have Z1612 := (m.lowC 31 0 [30, 27, 23, 15, 63] (by decide))
  have Z1613 := (m.lowC 31 0 [29, 27, 23, 15, 63] (by decide))
  have Z1644 := (m.upC 32 0 [33, 34, 0] (by decide))
  have Z1647 := (m.upC 32 0 [33, 36, 0] (by decide))
  have Z1649 := (m.upC 32 0 [33, 40, 0] (by decide))
  have Z1655 := (m.upC 32 0 [34, 40, 0] (by decide))
  have Z1661 := (m.lowC 32 0 [33, 34, 36, 40, 48] (by decide))
  have Z1693 := (m.sepC 33 (by decide))
  have Z1694 := (m.upC 33 0 [32, 35, 37] (by decide))
  have Z1696 := (m.upC 33 0 [32, 35, 49] (by decide))
  have Z1699 := (m.upC 33 0 [32, 37, 49] (by decide))
  have Z1705 := (m.upC 33 0 [35, 37, 49] (by decide))
  have Z1715 := (m.lowC 33 0 [32, 35, 37, 41, 1] (by decide))
  have Z1718 := (m.lowC 33 0 [32, 37, 41, 49, 1] (by decide))
  have Z1742 := (m.lowC 33 1 [32, 35, 37, 49, 1] (by decide))
  have Z1746 := (m.sepC 34 (by decide))
  have Z1747 := (m.upC 34 0 [35, 32, 38] (by decide))
  have Z1772 := (m.lowC 34 0 [32, 38, 42, 50, 2] (by decide))
  have Z1789 := (m.upC 34 1 [38, 42, 50] (by decide))
  have Z1812 := (m.upC 35 0 [33, 39, 3] (by decide))
  have Z1820 := (m.lowC 35 0 [34, 33, 39, 43, 51] (by decide))
  have Z1823 := (m.lowC 35 0 [34, 33, 43, 51, 3] (by decide))
  have Z1824 := (m.lowC 35 0 [34, 39, 43, 51, 3] (by decide))
  have Z1825 := (m.lowC 35 0 [33, 39, 43, 51, 3] (by decide))
  have Z1852 := (m.sepC 36 (by decide))
  have Z1860 := (m.upC 36 0 [37, 44, 52] (by decide))
  have Z1866 := (m.upC 36 0 [38, 44, 52] (by decide))
  have Z1869 := (m.upC 36 0 [32, 44, 52] (by decide))
  have Z1874 := (m.lowC 36 0 [37, 38, 32, 44, 4] (by decide))
  have Z1901 := (m.lowC 36 1 [37, 38, 32, 52, 4] (by decide))
  have Z1905 := (m.sepC 37 (by decide))
  have Z1912 := (m.upC 37 0 [36, 33, 5] (by decide))
  have Z1918 := (m.upC 37 0 [39, 33, 5] (by decide))
  have Z1920 := (m.upC 37 0 [39, 45, 5] (by decide))
  have Z1921 := (m.upC 37 0 [39, 53, 5] (by decide))
  have Z1923 := (m.upC 37 0 [33, 45, 5] (by decide))
  have Z1925 := (m.upC 37 0 [45, 53, 5] (by decide))
  have Z1926 := (m.lowC 37 0 [36, 39, 33, 45, 53] (by decide))
  have Z1935 := (m.upC 37 1 [36, 39, 5] (by decide))
  have Z1938 := (m.upC 37 1 [36, 33, 5] (by decide))
  have Z1940 := (m.upC 37 1 [36, 45, 5] (by decide))
  have Z1941 := (m.upC 37 1 [36, 53, 5] (by decide))
  have Z1944 := (m.upC 37 1 [39, 33, 5] (by decide))
  have Z1947 := (m.upC 37 1 [39, 53, 5] (by decide))
  have Z1949 := (m.upC 37 1 [33, 45, 5] (by decide))
  have Z1950 := (m.upC 37 1 [33, 53, 5] (by decide))
  have Z1958 := (m.sepC 38 (by decide))
  have Z1962 := (m.upC 38 0 [39, 36, 6] (by decide))
  have Z1965 := (m.upC 38 0 [39, 34, 6] (by decide))
  have Z1967 := (m.upC 38 0 [39, 46, 6] (by decide))
  have Z1968 := (m.upC 38 0 [39, 54, 6] (by decide))
  have Z1973 := (m.upC 38 0 [36, 46, 6] (by decide))
  have Z1974 := (m.upC 38 0 [36, 54, 6] (by decide))
  have Z1976 := (m.upC 38 0 [34, 46, 6] (by decide))
  have Z1978 := (m.upC 38 0 [46, 54, 6] (by decide))
  have Z1988 := (m.upC 38 1 [39, 36, 6] (by decide))
  have Z1991 := (m.upC 38 1 [39, 34, 6] (by decide))
  have Z1993 := (m.upC 38 1 [39, 46, 6] (by decide))
  have Z1997 := (m.upC 38 1 [36, 34, 6] (by decide))
  have Z1999 := (m.upC 38 1 [36, 46, 6] (by decide))
  have Z2002 := (m.upC 38 1 [34, 46, 6] (by decide))
  have Z2004 := (m.upC 38 1 [46, 54, 6] (by decide))
  have Z2011 := (m.sepC 39 (by decide))
  have Z2013 := (m.upC 39 0 [38, 37, 47] (by decide))
  have Z2014 := (m.upC 39 0 [38, 37, 55] (by decide))
  have Z2016 := (m.upC 39 0 [38, 35, 47] (by decide))
  have Z2017 := (m.upC 39 0 [38, 35, 55] (by decide))
  have Z2019 := (m.upC 39 0 [38, 47, 55] (by decide))
  have Z2022 := (m.upC 39 0 [37, 35, 47] (by decide))
  have Z2023 := (m.upC 39 0 [37, 35, 55] (by decide))
  have Z2025 := (m.upC 39 0 [37, 47, 55] (by decide))
  have Z2028 := (m.upC 39 0 [35, 47, 55] (by decide))
  have Z2034 := (m.lowC 39 0 [38, 37, 35, 55, 7] (by decide))
  have Z2059 := (m.lowC 39 1 [38, 37, 35, 47, 7] (by decide))
  have Z2081 := (m.upC 40 0 [44, 32, 56] (by decide))
  have Z2083 := (m.upC 40 0 [44, 56, 8] (by decide))
  have Z2086 := (m.lowC 40 0 [41, 42, 44, 32, 8] (by decide))
  have Z2117 := (m.sepC 41 (by decide))
  have Z2156 := (m.upC 41 1 [43, 45, 9] (by decide))
  have Z2158 := (m.upC 41 1 [43, 33, 9] (by decide))
  have Z2161 := (m.upC 41 1 [45, 33, 9] (by decide))
  have Z2164 := (m.lowC 41 1 [40, 43, 45, 33, 57] (by decide))
  have Z2166 := (m.lowC 41 1 [40, 43, 45, 57, 9] (by decide))
  have Z2167 := (m.lowC 41 1 [40, 43, 33, 57, 9] (by decide))
  have Z2168 := (m.lowC 41 1 [40, 45, 33, 57, 9] (by decide))
  have Z2170 := (m.sepC 42 (by decide))
  have Z2201 := (m.upC 42 1 [43, 46, 34] (by decide))
  have Z2203 := (m.upC 42 1 [43, 46, 10] (by decide))
  have Z2205 := (m.upC 42 1 [43, 34, 10] (by decide))
  have Z2217 := (m.lowC 42 1 [43, 40, 46, 34, 58] (by decide))
  have Z2219 := (m.lowC 42 1 [43, 40, 46, 58, 10] (by decide))
  have Z2220 := (m.lowC 42 1 [43, 40, 34, 58, 10] (by decide))
  have Z2222 := (m.lowC 42 1 [40, 46, 34, 58, 10] (by decide))
  have Z2252 := (m.upC 43 1 [42, 41, 59] (by decide))
  have Z2253 := (m.upC 43 1 [42, 41, 11] (by decide))
  have Z2259 := (m.upC 43 1 [42, 59, 11] (by decide))
  have Z2265 := (m.upC 43 1 [41, 59, 11] (by decide))
  have Z2276 := (m.sepC 44 (by decide))
  have Z2277 := (m.upC 44 0 [45, 46, 40] (by decide))
  have Z2278 := (m.upC 44 0 [45, 46, 36] (by decide))
  have Z2280 := (m.upC 44 0 [45, 46, 12] (by decide))
  have Z2281 := (m.upC 44 0 [45, 40, 36] (by decide))
  have Z2283 := (m.upC 44 0 [45, 40, 12] (by decide))
  have Z2285 := (m.upC 44 0 [45, 36, 12] (by decide))
  have Z2289 := (m.upC 44 0 [46, 40, 12] (by decide))
  have Z2291 := (m.upC 44 0 [46, 36, 12] (by decide))
  have Z2294 := (m.upC 44 0 [40, 36, 12] (by decide))
  have Z2297 := (m.lowC 44 0 [45, 46, 40, 36, 60] (by decide))
  have Z2299 := (m.lowC 44 0 [45, 46, 40, 60, 12] (by decide))
  have Z2300 := (m.lowC 44 0 [45, 46, 36, 60, 12] (by decide))
  have Z2301 := (m.lowC 44 0 [45, 40, 36, 60, 12] (by decide))
  have Z2302 := (m.lowC 44 0 [46, 40, 36, 60, 12] (by decide))
  have Z2323 := (m.lowC 44 1 [45, 46, 40, 36, 60] (by decide))
  have Z2325 := (m.lowC 44 1 [45, 46, 40, 60, 12] (by decide))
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
  have Z2360 := (m.upC 45 1 [44, 41, 37] (by decide))
  have Z2361 := (m.upC 45 1 [44, 41, 61] (by decide))
  have Z2362 := (m.upC 45 1 [44, 41, 13] (by decide))
  have Z2372 := (m.upC 45 1 [41, 37, 61] (by decide))
  have Z2374 := (m.upC 45 1 [41, 61, 13] (by decide))
  have Z2379 := (m.lowC 45 1 [44, 47, 37, 61, 13] (by decide))
  have Z2382 := (m.sepC 46 (by decide))
  have Z2384 := (m.upC 46 0 [47, 44, 38] (by decide))
  have Z2385 := (m.upC 46 0 [47, 44, 62] (by decide))
  have Z2386 := (m.upC 46 0 [47, 44, 14] (by decide))
  have Z2390 := (m.upC 46 0 [47, 38, 62] (by decide))
  have Z2392 := (m.upC 46 0 [47, 62, 14] (by decide))
  have Z2396 := (m.upC 46 0 [44, 38, 62] (by decide))
  have Z2398 := (m.upC 46 0 [44, 62, 14] (by decide))
  have Z2408 := (m.lowC 46 0 [44, 42, 38, 62, 14] (by decide))
  have Z2419 := (m.upC 46 1 [44, 42, 38] (by decide))
  have Z2420 := (m.upC 46 1 [44, 42, 62] (by decide))
  have Z2421 := (m.upC 46 1 [44, 42, 14] (by decide))
  have Z2425 := (m.upC 46 1 [42, 38, 62] (by decide))
  have Z2427 := (m.upC 46 1 [42, 62, 14] (by decide))
  have Z2432 := (m.lowC 46 1 [47, 44, 38, 62, 14] (by decide))
  have Z2437 := (m.upC 47 0 [46, 45, 39] (by decide))
  have Z2439 := (m.upC 47 0 [46, 45, 15] (by decide))
  have Z2444 := (m.upC 47 0 [46, 39, 15] (by decide))
  have Z2450 := (m.upC 47 0 [45, 39, 15] (by decide))
  have Z2456 := (m.lowC 47 0 [46, 45, 43, 39, 63] (by decide))
  have Z2458 := (m.lowC 47 0 [46, 45, 43, 63, 15] (by decide))
  have Z2459 := (m.lowC 47 0 [46, 45, 39, 63, 15] (by decide))
  have Z2460 := (m.lowC 47 0 [46, 43, 39, 63, 15] (by decide))
  have Z2461 := (m.lowC 47 0 [45, 43, 39, 63, 15] (by decide))
  have Z2488 := (m.sepC 48 (by decide))
  have Z2516 := (m.upC 48 1 [49, 50, 56] (by decide))
  have Z2525 := (m.upC 48 1 [50, 52, 56] (by decide))
  have Z2528 := (m.upC 48 1 [50, 56, 32] (by decide))
  have Z2529 := (m.upC 48 1 [50, 56, 16] (by decide))
  have Z2560 := (m.upC 49 0 [53, 33, 17] (by decide))
  have Z2562 := (m.lowC 49 0 [48, 51, 53, 57, 33] (by decide))
  have Z2563 := (m.lowC 49 0 [48, 51, 53, 57, 17] (by decide))
  have Z2565 := (m.lowC 49 0 [48, 51, 57, 33, 17] (by decide))
  have Z2567 := (m.lowC 49 0 [51, 53, 57, 33, 17] (by decide))
  have Z2594 := (m.sepC 50 (by decide))
  have Z2623 := (m.upC 50 1 [51, 48, 34] (by decide))
  have Z2624 := (m.upC 50 1 [51, 48, 18] (by decide))
  have Z2630 := (m.upC 50 1 [51, 34, 18] (by decide))
  have Z2632 := (m.upC 50 1 [48, 54, 34] (by decide))
  have Z2636 := (m.upC 50 1 [48, 34, 18] (by decide))
  have Z2639 := (m.upC 50 1 [54, 34, 18] (by decide))
  have Z2645 := (m.lowC 50 1 [51, 54, 58, 34, 18] (by decide))
  have Z2678 := (m.upC 51 1 [50, 55, 59] (by decide))
  have Z2680 := (m.upC 51 1 [50, 55, 19] (by decide))
  have Z2682 := (m.upC 51 1 [50, 59, 19] (by decide))
  have Z2691 := (m.upC 51 1 [55, 59, 19] (by decide))
  have Z2699 := (m.lowC 51 1 [49, 55, 59, 35, 19] (by decide))
  have Z2703 := (m.upC 52 0 [53, 54, 36] (by decide))
  have Z2704 := (m.upC 52 0 [53, 54, 20] (by decide))
  have Z2710 := (m.upC 52 0 [53, 36, 20] (by decide))
  have Z2716 := (m.upC 52 0 [54, 36, 20] (by decide))
  have Z2721 := (m.lowC 52 0 [53, 54, 48, 60, 36] (by decide))
  have Z2722 := (m.lowC 52 0 [53, 54, 48, 60, 20] (by decide))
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
  have Z2776 := (m.lowC 53 0 [52, 55, 49, 37, 21] (by decide))
  have Z2793 := (m.upC 53 1 [55, 61, 37] (by decide))
  have Z2794 := (m.upC 53 1 [55, 61, 21] (by decide))
  have Z2800 := (m.lowC 53 1 [52, 55, 49, 61, 37] (by decide))
  have Z2801 := (m.lowC 53 1 [52, 55, 49, 61, 21] (by decide))
  have Z2802 := (m.lowC 53 1 [52, 55, 49, 37, 21] (by decide))
  have Z2804 := (m.lowC 53 1 [52, 49, 61, 37, 21] (by decide))
  have Z2806 := (m.sepC 54 (by decide))
  have Z2808 := (m.upC 54 0 [55, 52, 62] (by decide))
  have Z2809 := (m.upC 54 0 [55, 52, 38] (by decide))
  have Z2810 := (m.upC 54 0 [55, 52, 22] (by decide))
  have Z2814 := (m.upC 54 0 [55, 62, 38] (by decide))
  have Z2815 := (m.upC 54 0 [55, 62, 22] (by decide))
  have Z2820 := (m.upC 54 0 [52, 62, 38] (by decide))
  have Z2821 := (m.upC 54 0 [52, 62, 22] (by decide))
  have Z2831 := (m.lowC 54 0 [55, 50, 62, 38, 22] (by decide))
  have Z2837 := (m.upC 54 1 [55, 50, 62] (by decide))
  have Z2838 := (m.upC 54 1 [55, 50, 38] (by decide))
  have Z2839 := (m.upC 54 1 [55, 50, 22] (by decide))
  have Z2840 := (m.upC 54 1 [55, 62, 38] (by decide))
  have Z2841 := (m.upC 54 1 [55, 62, 22] (by decide))
  have Z2849 := (m.upC 54 1 [50, 62, 38] (by decide))
  have Z2850 := (m.upC 54 1 [50, 62, 22] (by decide))
  have Z2859 := (m.sepC 55 (by decide))
  have Z2862 := (m.upC 55 0 [54, 53, 39] (by decide))
  have Z2880 := (m.lowC 55 0 [54, 53, 51, 63, 39] (by decide))
  have Z2881 := (m.lowC 55 0 [54, 53, 51, 63, 23] (by decide))
  have Z2882 := (m.lowC 55 0 [54, 53, 51, 39, 23] (by decide))
  have Z2884 := (m.lowC 55 0 [54, 51, 63, 39, 23] (by decide))
  have Z2885 := (m.lowC 55 0 [53, 51, 63, 39, 23] (by decide))
  have Z2906 := (m.lowC 55 1 [54, 53, 51, 63, 39] (by decide))
  have Z2907 := (m.lowC 55 1 [54, 53, 51, 63, 23] (by decide))
  have Z2908 := (m.lowC 55 1 [54, 53, 51, 39, 23] (by decide))
  have Z2909 := (m.lowC 55 1 [54, 53, 63, 39, 23] (by decide))
  have Z2910 := (m.lowC 55 1 [54, 51, 63, 39, 23] (by decide))
  have Z2912 := (m.pinC 56 0 (by decide))
  have Z2913 := (m.pinC 56 1 (by decide))
  have Z2919 := (m.upC 56 0 [58, 60] (by decide))
  have Z2921 := (m.upC 56 0 [58, 40] (by decide))
  have Z2922 := (m.upC 56 0 [58, 24] (by decide))
  have Z2924 := (m.upC 56 0 [60, 40] (by decide))
  have Z2925 := (m.upC 56 0 [60, 24] (by decide))
  have Z2928 := (m.upC 56 0 [40, 24] (by decide))
  have Z2929 := (m.lowC 56 0 [57, 58, 60, 48, 40, 24] (by decide))
  have Z2936 := (m.upC 56 1 [58, 48] (by decide))
  have Z2939 := (m.upC 56 1 [60, 48] (by decide))
  have Z2942 := (m.upC 56 1 [48, 40] (by decide))
  have Z2943 := (m.upC 56 1 [48, 24] (by decide))
  have Z3000 := (m.upC 58 0 [59, 56, 62] (by decide))
  have Z3003 := (m.upC 58 0 [59, 56, 26] (by decide))
  have Z3012 := (m.upC 58 0 [56, 62, 26] (by decide))
  have Z3052 := (m.sepC 59 (by decide))
  have Z3073 := (m.lowC 59 0 [58, 57, 63, 51, 43] (by decide))
  have Z3074 := (m.lowC 59 0 [58, 57, 63, 51, 27] (by decide))
  have Z3075 := (m.lowC 59 0 [58, 57, 63, 43, 27] (by decide))
  have Z3076 := (m.lowC 59 0 [58, 57, 51, 43, 27] (by decide))
  have Z3078 := (m.lowC 59 0 [57, 63, 51, 43, 27] (by decide))
  have Z3095 := (m.upC 59 1 [63, 51, 43] (by decide))
  have Z3096 := (m.upC 59 1 [63, 51, 27] (by decide))
  have Z3097 := (m.upC 59 1 [63, 43, 27] (by decide))
  have Z3099 := (m.lowC 59 1 [58, 57, 63, 51, 43] (by decide))
  have Z3100 := (m.lowC 59 1 [58, 57, 63, 51, 27] (by decide))
  have Z3101 := (m.lowC 59 1 [58, 57, 63, 43, 27] (by decide))
  have Z3102 := (m.lowC 59 1 [58, 57, 51, 43, 27] (by decide))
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
  have Z3158 := (m.sepC 61 (by decide))
  have Z3178 := (m.upC 61 0 [53, 45, 29] (by decide))
  have Z3179 := (m.lowC 61 0 [60, 63, 57, 53, 45] (by decide))
  have Z3180 := (m.lowC 61 0 [60, 63, 57, 53, 29] (by decide))
  have Z3181 := (m.lowC 61 0 [60, 63, 57, 45, 29] (by decide))
  have Z3182 := (m.lowC 61 0 [60, 63, 53, 45, 29] (by decide))
  have Z3184 := (m.lowC 61 0 [63, 57, 53, 45, 29] (by decide))
  have Z3198 := (m.upC 61 1 [63, 53, 45] (by decide))
  have Z3205 := (m.lowC 61 1 [60, 63, 57, 53, 45] (by decide))
  have Z3206 := (m.lowC 61 1 [60, 63, 57, 53, 29] (by decide))
  have Z3207 := (m.lowC 61 1 [60, 63, 57, 45, 29] (by decide))
  have Z3209 := (m.lowC 61 1 [60, 57, 53, 45, 29] (by decide))
  have Z3211 := (m.sepC 62 (by decide))
  have Z3228 := (m.upC 62 0 [58, 54, 46] (by decide))
  have Z3229 := (m.upC 62 0 [58, 54, 30] (by decide))
  have Z3231 := (m.upC 62 0 [54, 46, 30] (by decide))
  have Z3232 := (m.lowC 62 0 [63, 60, 58, 54, 46] (by decide))
  have Z3233 := (m.lowC 62 0 [63, 60, 58, 54, 30] (by decide))
  have Z3234 := (m.lowC 62 0 [63, 60, 58, 46, 30] (by decide))
  have Z3235 := (m.lowC 62 0 [63, 60, 54, 46, 30] (by decide))
  have Z3236 := (m.lowC 62 0 [63, 58, 54, 46, 30] (by decide))
  have Z3246 := (m.upC 62 1 [63, 54, 30] (by decide))
  have Z3247 := (m.upC 62 1 [63, 46, 30] (by decide))
  have Z3257 := (m.upC 62 1 [54, 46, 30] (by decide))
  have Z3258 := (m.lowC 62 1 [63, 60, 58, 54, 46] (by decide))
  have Z3259 := (m.lowC 62 1 [63, 60, 58, 54, 30] (by decide))
  have Z3260 := (m.lowC 62 1 [63, 60, 58, 46, 30] (by decide))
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
  have Z3322 := (m.conC 2 (by decide))
  have Z3323 := (m.bitC 0 3 (by decide))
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
  have Z3390 := (m.bitC 6 5 (by decide))
  have Z3412 := (m.bitC 9 0 (by decide))
  have Z3413 := (m.bitC 9 1 (by decide))
  have Z3415 := (m.bitC 9 2 (by decide))
  have Z3417 := (m.bitC 9 3 (by decide))
  have Z3422 := (m.bitC 10 0 (by decide))
  have Z3424 := (m.bitC 10 1 (by decide))
  have Z3425 := (m.bitC 10 2 (by decide))
  have Z3427 := (m.bitC 10 3 (by decide))
  have Z3433 := (m.bitC 11 1 (by decide))
  have Z3434 := (m.bitC 11 2 (by decide))
  have Z3436 := (m.bitC 11 3 (by decide))
  have Z3437 := (m.bitC 11 4 (by decide))
  have Z3439 := (m.bitC 11 5 (by decide))
  have Z3441 := (m.bitC 12 0 (by decide))
  have Z3443 := (m.bitC 12 1 (by decide))
  have Z3445 := (m.bitC 12 2 (by decide))
  have Z3446 := (m.bitC 12 3 (by decide))
  have Z3479 := (m.bitC 16 1 (by decide))
  have Z3488 := (m.bitC 17 0 (by decide))
  have Z3491 := (m.bitC 17 2 (by decide))
  have Z3498 := (m.bitC 18 0 (by decide))
  have Z3500 := (m.bitC 18 1 (by decide))
  have Z3501 := (m.bitC 18 2 (by decide))
  have Z3508 := (m.bitC 19 0 (by decide))
  have Z3509 := (m.bitC 19 1 (by decide))
  have Z3510 := (m.bitC 19 2 (by decide))
  have Z3512 := (m.bitC 19 3 (by decide))
  have Z3514 := (m.bitC 19 4 (by decide))
  have Z3515 := (m.bitC 19 5 (by decide))
  have Z3517 := (m.bitC 20 0 (by decide))
  have Z3522 := (m.bitC 20 3 (by decide))
  have Z3524 := (m.bitC 20 4 (by decide))
  have Z3531 := (m.bitC 21 3 (by decide))
  have Z3539 := (m.bitC 22 2 (by decide))
  have Z3545 := (m.bitC 23 0 (by decide))
  have Z3546 := (m.bitC 23 1 (by decide))
  have Z3547 := (m.bitC 23 2 (by decide))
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
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3591 := (m.bitC 28 1 (by decide))
  have Z3593 := (m.bitC 28 2 (by decide))
  have Z3595 := (m.bitC 28 4 (by decide))
  have Z3596 := (m.bitC 28 5 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3614 := (m.bitC 31 0 (by decide))
  have Z3615 := (m.bitC 31 1 (by decide))
  have Z3616 := (m.bitC 31 2 (by decide))
  have Z3617 := (m.bitC 31 3 (by decide))
  have Z3618 := (m.bitC 31 4 (by decide))
  have Z3619 := (m.bitC 31 5 (by decide))
  have Z3620 := (m.conC 11 (by decide))
  have Z3625 := (m.bitC 32 2 (by decide))
  have Z3632 := (m.bitC 33 0 (by decide))
  have Z3641 := (m.bitC 33 5 (by decide))
  have Z3645 := (m.bitC 34 2 (by decide))
  have Z3651 := (m.bitC 34 5 (by decide))
  have Z3653 := (m.bitC 35 1 (by decide))
  have Z3654 := (m.bitC 35 2 (by decide))
  have Z3656 := (m.bitC 35 3 (by decide))
  have Z3658 := (m.bitC 35 4 (by decide))
  have Z3660 := (m.bitC 35 5 (by decide))
  have Z3661 := (m.bitC 36 0 (by decide))
  have Z3663 := (m.bitC 36 1 (by decide))
  have Z3672 := (m.bitC 37 1 (by decide))
  have Z3675 := (m.bitC 37 3 (by decide))
  have Z3677 := (m.bitC 37 4 (by decide))
  have Z3690 := (m.bitC 39 1 (by decide))
  have Z3697 := (m.bitC 40 0 (by decide))
  have Z3701 := (m.bitC 40 2 (by decide))
  have Z3706 := (m.bitC 40 5 (by decide))
  have Z3733 := (m.bitC 44 0 (by decide))
  have Z3735 := (m.bitC 44 1 (by decide))
  have Z3737 := (m.bitC 44 2 (by decide))
  have Z3739 := (m.bitC 44 4 (by decide))
  have Z3746 := (m.bitC 45 3 (by decide))
  have Z3749 := (m.bitC 45 5 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3757 := (m.bitC 46 5 (by decide))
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
  have Z3801 := (m.bitC 52 0 (by decide))
  have Z3803 := (m.bitC 52 1 (by decide))
  have Z3806 := (m.bitC 52 3 (by decide))
  have Z3816 := (m.bitC 53 4 (by decide))
  have Z3821 := (m.bitC 54 2 (by decide))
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
  have Z3909 := (m.pairC 1 0 26 0 (by decide))
  have Z3910 := (m.pairC 1 1 26 0 (by decide))
  have Z3915 := (m.pairC 1 0 35 0 (by decide))
  have Z3916 := (m.pairC 1 1 35 0 (by decide))
  have Z3921 := (m.pairC 1 0 44 0 (by decide))
  have Z3922 := (m.pairC 1 1 44 0 (by decide))
  have Z3925 := (m.pairC 1 0 49 0 (by decide))
  have Z3926 := (m.pairC 1 1 49 0 (by decide))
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
  have Z3955 := (m.pairC 2 0 35 0 (by decide))
  have Z3956 := (m.pairC 2 1 35 0 (by decide))
  have Z3961 := (m.pairC 2 0 44 0 (by decide))
  have Z3962 := (m.pairC 2 1 44 0 (by decide))
  have Z3965 := (m.pairC 2 0 49 0 (by decide))
  have Z3966 := (m.pairC 2 1 49 0 (by decide))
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
  have Z3991 := (m.pairC 7 0 35 0 (by decide))
  have Z3992 := (m.pairC 7 1 35 0 (by decide))
  have Z3997 := (m.pairC 7 0 44 0 (by decide))
  have Z3998 := (m.pairC 7 1 44 0 (by decide))
  have Z4001 := (m.pairC 7 0 49 0 (by decide))
  have Z4002 := (m.pairC 7 1 49 0 (by decide))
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
  have Z4020 := (m.pairC 11 0 35 0 (by decide))
  have Z4023 := (m.pairC 11 0 44 0 (by decide))
  have Z4025 := (m.pairC 11 0 49 0 (by decide))
  have Z4027 := (m.pairC 11 0 52 0 (by decide))
  have Z4028 := (m.pairC 11 0 55 0 (by decide))
  have Z4029 := (m.pairC 11 0 59 0 (by decide))
  have Z4030 := (m.pairC 11 0 61 0 (by decide))
  have Z4031 := (m.pairC 11 0 62 0 (by decide))
  have Z4032 := (m.pairC 19 0 25 0 (by decide))
  have Z4033 := (m.pairC 19 0 26 0 (by decide))
  have Z4036 := (m.pairC 19 0 35 0 (by decide))
  have Z4039 := (m.pairC 19 0 44 0 (by decide))
  have Z4041 := (m.pairC 19 0 49 0 (by decide))
  have Z4043 := (m.pairC 19 0 52 0 (by decide))
  have Z4044 := (m.pairC 19 0 55 0 (by decide))
  have Z4045 := (m.pairC 19 0 59 0 (by decide))
  have Z4046 := (m.pairC 19 0 61 0 (by decide))
  have Z4047 := (m.pairC 19 0 62 0 (by decide))
  have Z4048 := (m.pairC 25 0 26 0 (by decide))
  have Z4051 := (m.pairC 25 0 35 0 (by decide))
  have Z4054 := (m.pairC 25 0 44 0 (by decide))
  have Z4056 := (m.pairC 25 0 49 0 (by decide))
  have Z4058 := (m.pairC 25 0 52 0 (by decide))
  have Z4059 := (m.pairC 25 0 55 0 (by decide))
  have Z4060 := (m.pairC 25 0 59 0 (by decide))
  have Z4061 := (m.pairC 25 0 61 0 (by decide))
  have Z4062 := (m.pairC 25 0 62 0 (by decide))
  have Z4065 := (m.pairC 26 0 35 0 (by decide))
  have Z4068 := (m.pairC 26 0 44 0 (by decide))
  have Z4070 := (m.pairC 26 0 49 0 (by decide))
  have Z4072 := (m.pairC 26 0 52 0 (by decide))
  have Z4073 := (m.pairC 26 0 55 0 (by decide))
  have Z4074 := (m.pairC 26 0 59 0 (by decide))
  have Z4075 := (m.pairC 26 0 61 0 (by decide))
  have Z4076 := (m.pairC 26 0 62 0 (by decide))
  have Z4104 := (m.pairC 35 0 44 0 (by decide))
  have Z4106 := (m.pairC 35 0 49 0 (by decide))
  have Z4108 := (m.pairC 35 0 52 0 (by decide))
  have Z4109 := (m.pairC 35 0 55 0 (by decide))
  have Z4110 := (m.pairC 35 0 59 0 (by decide))
  have Z4111 := (m.pairC 35 0 61 0 (by decide))
  have Z4112 := (m.pairC 35 0 62 0 (by decide))
  have Z4133 := (m.pairC 44 0 49 0 (by decide))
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
  intro h28 h29 h32 h44 h48 h52 h58 h64 h100 h106 h107 h112 h113 h115 h122
  have u28 := negOk (f:=f) (i:=28) (fun eq => h28 ((cell (p:=z) (x:=27) (s:=0) (by decide) (by decide)).mp eq))
  have u29 := posOk (f:=f) (i:=29) ((cell (p:=z) (x:=28) (s:=0) (by decide) (by decide)).mpr h29)
  have u32 := posOk (f:=f) (i:=32) ((cell (p:=z) (x:=31) (s:=0) (by decide) (by decide)).mpr h32)
  have u44 := negOk (f:=f) (i:=44) (fun eq => h44 ((cell (p:=z) (x:=43) (s:=0) (by decide) (by decide)).mp eq))
  have u48 := posOk (f:=f) (i:=48) ((cell (p:=z) (x:=47) (s:=0) (by decide) (by decide)).mpr h48)
  have u52 := negOk (f:=f) (i:=52) (fun eq => h52 ((cell (p:=z) (x:=51) (s:=0) (by decide) (by decide)).mp eq))
  have u58 := negOk (f:=f) (i:=58) (fun eq => h58 ((cell (p:=z) (x:=57) (s:=0) (by decide) (by decide)).mp eq))
  have u64 := negOk (f:=f) (i:=64) (fun eq => h64 ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mp eq))
  have u100 := negOk (f:=f) (i:=100) (fun eq => h100 ((cell (p:=z) (x:=35) (s:=1) (by decide) (by decide)).mp eq))
  have u106 := posOk (f:=f) (i:=106) ((cell (p:=z) (x:=41) (s:=1) (by decide) (by decide)).mpr h106)
  have u107 := posOk (f:=f) (i:=107) ((cell (p:=z) (x:=42) (s:=1) (by decide) (by decide)).mpr h107)
  have u112 := negOk (f:=f) (i:=112) (fun eq => h112 ((cell (p:=z) (x:=47) (s:=1) (by decide) (by decide)).mp eq))
  have u113 := posOk (f:=f) (i:=113) ((cell (p:=z) (x:=48) (s:=1) (by decide) (by decide)).mpr h113)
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
  have u42 := (R u106 Z2117 106)
  have u43 := (R u107 Z2170 107)
  have u49 := (R u113 Z2488 113)
  have u51 := (R u115 Z2594 115)
  have u57 := Z2912
  have u121 := Z2913
  have u123 := (R u121 (R u113 Z2936 113) 121)
  have u125 := (R u121 (R u113 Z2939 113) 121)
  have u105 := (R u121 (R u113 Z2942 113) 121)
  have u89 := (R u121 (R u113 Z2943 113) 121)
  have u5 := Z3893
  have u69 := Z3894
  have u114 := (R u121 (R u115 (R u113 Z2516 113) 115) 121)
  have u117 := (R u121 (R u115 (R u113 Z2525 113) 115) 121)
  have u97 := (R u121 (R u115 (R u113 Z2528 113) 115) 121)
  have u81 := (R u121 (R u115 (R u113 Z2529 113) 115) 121)
  have good : Claims4 f s2474535 := ⟨⟨⟨⟨⟨(R u1 Z6 1),(R u32 Z1172 32),(R u48 Z2439 48),Z3675⟩,⟨(R u7 (R u6 Z317 6) 7),(R u32 (R u29 Z1484 29) 32),Z2821,Z3886⟩,⟨Z619,(R (R Z1772 u43 43) u51 51),(R (R Z3207 u122 122) u125 125),Z3986⟩,⟨(R (R Z896 u81 81) u114 114),(R (R u106 (R Z2166 u105 105) 106) u122 122),Z3436,Z4136⟩⟩,⟨⟨(R u70 (R u65 Z67 65) 70),(R u57 (R u29 Z1235 29) 57),(R u115 (R u113 Z2632 113) 115),Z3760⟩,⟨(R u65 Z405 65),(R (R Z1528 u93 93) u96 96),Z2906,Z3921⟩,⟨(R u70 Z674 70),(R u6 Z1920 6),(R (R Z3260 u123 123) u125 125),Z4014⟩,⟨Z988,Z2278,Z3512,Z4165⟩⟩,⟨⟨(R u6 Z255 6),(R Z1347 u28 28),(R Z2726 u49 49),Z3827⟩,⟨Z477,(R u29 Z1547 29),(R (R (R (R Z3073 u44 44) u52 52) u58 58) u64 64),Z3942⟩,⟨(R u71 Z726 71),(R u7 Z1967 7),Z3323,(R Z4041 u114 114)⟩,⟨(R u6 Z1069 6),(R (R Z2328 u105 105) u125 125),Z3568,(R u6 Z1069 6)⟩⟩,⟨⟨(R u7 Z286 7),(R Z1422 u96 96),Z2770,Z3864⟩,⟨(R (R Z551 u28 28) u44 44),(R (R u32 (R Z1613 u28 28) 32) u64 64),(R u57 Z3116 57),(R Z3970 u117 117)⟩,⟨(R u1 Z800 1),(R u48 Z2016 48),Z3380,Z4068⟩,⟨(R u7 Z1118 7),Z2382,Z3618,(R u7 Z1118 7)⟩⟩⟩,⟨⟨⟨(R u1 Z17 1),Z1186,(R (R u48 (R Z2458 u44 44) 48) u64 64),Z3701⟩,⟨(R u71 (R u70 Z343 70) 71),(R u29 Z1488 29),(R u115 Z2839 115),Z3901⟩,⟨(R u6 Z642 6),(R (R Z1823 u44 44) u52 52),Z3229,Z3998⟩,⟨(R Z923 u51 51),(R u107 Z2203 107),Z3443,(R (R Z4148 u114 114) u117 117)⟩⟩,⟨⟨(R u7 (R u1 Z99 1) 7),(R (R Z1293 u28 28) u58 58),(R u115 Z2678 115),Z3764⟩,⟨Z427,Z1534,Z2910,(R Z3929 u117 117)⟩,⟨(R u7 Z688 7),Z1926,Z3295,(R Z4020 u100 100)⟩,⟨Z1001,Z2285,Z3522,Z1001⟩⟩,⟨⟨(R u6 Z263 6),(R (R Z1372 u89 89) u123 123),Z2756,Z3831⟩,⟨Z503,Z1553,(R (R (R (R (R Z3078 u28 28) u44 44) u52 52) u58 58) u64 64),Z3946⟩,⟨(R u71 Z732 71),(R u7 Z1976 7),Z3333,Z4046⟩,⟨(R u6 Z1077 6),(R u48 Z2333 48),Z3574,(R u6 Z1077 6)⟩⟩,⟨⟨(R u7 (R Z298 u5 5) 7),(R Z1427 u96 96),Z2794,Z3874⟩,⟨Z563,(R u1 Z1655 1),(R u57 (R u29 Z3123 29) 57),Z3974⟩,⟨Z847,Z2023,Z3386,Z4074⟩,⟨(R u7 Z1127 7),(R u48 Z2390 48),Z3632,(R u7 Z1127 7)⟩⟩⟩,⟨⟨⟨(R (R (R (R u65 Z34 65) u69 69) u81 81) u97 97),(R u57 Z1220 57),Z2560,Z3737⟩,⟨(R u1 Z370 1),(R u32 Z1493 32),(R u115 Z2850 115),Z3905⟩,⟨(R u6 Z650 6),Z1860,(R Z3234 u64 64),(R Z4006 u117 117)⟩,⟨Z951,(R (R u107 (R Z2220 u105 105) 107) u123 123),Z3488,(R Z4152 u114 114)⟩⟩,⟨⟨(R u71 (R u65 Z125 65) 71),(R (R Z1319 u89 89) u122 122),(R (R Z2699 u100 100) u114 114),Z3780⟩,⟨Z450,(R u32 (R u29 Z1538 29) 32),(R u57 Z2924 57),Z3933⟩,⟨(R u7 Z697 7),(R u70 Z1941 70),(R (R Z3315 u96 96) u112 112),Z4028⟩,⟨(R u29 Z1019 29),Z2297,Z3545,(R u29 Z1019 29)⟩⟩,⟨⟨(R u70 Z273 70),Z1405,Z2760,Z3837⟩,⟨(R u107 Z510 107),(R (R Z1582 u93 93) u96 96),(R (R Z3099 u122 122) u123 123),Z3950⟩,⟨(R u48 (R u32 Z749 32) 48),(R u71 Z1993 71),Z3341,Z4054⟩,⟨(R u70 Z1099 70),(R u48 Z2345 48),Z3593,(R u70 Z1099 70)⟩⟩,⟨⟨(R u71 Z309 71),(R u29 Z1450 29),(R (R Z2804 u114 114) u117 117),Z3878⟩,⟨Z577,Z1696,(R (R Z3179 u58 58) u64 64),Z3978⟩,⟨Z858,(R (R Z2059 u100 100) u112 112),Z3415,(R (R Z4106 u100 100) u114 114)⟩,⟨(R u71 Z1144 71),(R Z2408 u43 43),Z3653,(R u71 Z1144 71)⟩⟩⟩,⟨⟨⟨(R u6 (R u1 Z41 1) 6),(R u57 (R u29 Z1229 29) 57),(R (R Z2567 u52 52) u58 58),Z3756⟩,⟨(R u1 Z379 1),Z1499,(R (R Z2881 u52 52) u64 64),Z3909⟩,⟨(R u70 Z667 70),(R (R (R Z1901 u69 69) u97 97) u117 117),Z3247,Z4010⟩,⟨(R (R Z973 u28 28) u52 52),(R u107 Z2259 107),Z3501,(R Z4161 u117 117)⟩⟩,⟨⟨Z161,Z1339,Z2716,Z3816⟩,⟨(R u106 Z463 106),(R u32 Z1543 32),(R u57 Z3000 57),Z3937⟩,⟨(R u7 Z706 7),(R u70 Z1950 70),Z3319,Z4032⟩,⟨Z1057,Z2302,Z3550,Z1057⟩⟩,⟨⟨(R u70 Z278 70),Z1415,Z2765,Z3860⟩,⟨Z527,(R u32 Z1601 32),(R u57 Z3106 57),Z3962⟩,⟨(R u48 (R u32 Z758 32) 48),(R u71 Z2004 71),Z3373,Z4060⟩,⟨Z1105,(R u106 Z2362 106),Z3614,Z1105⟩⟩,⟨⟨(R u71 Z313 71),(R u29 Z1454 29),Z2810,Z3882⟩,⟨(R u29 Z590 29),(R Z1718 u42 42),(R (R Z3184 u58 58) u64 64),Z3982⟩,⟨Z868,(R u106 Z2156 106),Z3425,(R Z4111 u100 100)⟩,⟨(R u71 Z1156 71),(R u107 Z2425 107),Z3660,(R u71 Z1156 71)⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z9 1),(R u32 Z1174 32),(R u48 Z2444 48),Z3677⟩,⟨(R u7 (R u6 Z318 6) 7),(R u32 (R u29 Z1485 29) 32),(R Z2831 u51 51),Z3896⟩,⟨(R (R Z627 u69 69) u93 93),(R u115 (R u107 Z1789 107) 115),(R (R Z3209 u122 122) u125 125),(R Z3991 u100 100)⟩,⟨Z898,(R (R u106 (R Z2167 u105 105) 106) u122 122),Z3437,Z4137⟩⟩,⟨⟨(R u70 (R u65 Z68 65) 70),Z1269,(R u115 (R u113 Z2636 113) 115),Z3761⟩,⟨(R (R Z417 u89 89) u105 105),(R (R Z1529 u93 93) u96 96),Z2907,Z3922⟩,⟨(R u70 Z676 70),(R u6 Z1921 6),(R (R Z3263 u123 123) u125 125),Z4015⟩,⟨Z992,Z2280,Z3514,Z4166⟩⟩,⟨⟨(R u6 Z256 6),Z1353,Z2753,Z3828⟩,⟨Z480,(R u29 Z1549 29),(R (R (R (R Z3074 u28 28) u52 52) u58 58) u64 64),Z3943⟩,⟨(R u71 Z727 71),(R u7 Z1968 7),Z3327,(R Z4043 u117 117)⟩,⟨(R u6 Z1073 6),Z2329,Z3569,(R u6 Z1073 6)⟩⟩,⟨⟨(R u7 Z287 7),(R Z1423 u96 96),Z2771,Z3866⟩,⟨(R (R Z552 u28 28) u44 44),(R u1 Z1644 1),(R u57 Z3117 57),Z3971⟩,⟨(R u1 Z804 1),Z2017,Z3382,(R Z4070 u114 114)⟩,⟨(R u7 Z1120 7),(R u48 Z2384 48),Z3619,(R u7 Z1120 7)⟩⟩⟩,⟨⟨⟨(R (R u1 Z18 1) u5 5),Z1196,(R (R u48 Z2459 48) u64 64),Z3706⟩,⟨(R u71 (R u70 Z344 70) 71),(R u29 Z1490 29),Z2840,Z3902⟩,⟨(R u6 Z644 6),(R (R Z1824 u44 44) u52 52),Z3231,(R Z4001 u114 114)⟩,⟨(R u115 Z931 115),(R u107 Z2205 107),Z3445,(R Z4149 u114 114)⟩⟩,⟨⟨(R u7 (R u1 Z100 1) 7),(R (R Z1295 u28 28) u58 58),(R u115 Z2680 115),Z3775⟩,⟨Z433,(R u32 (R u29 Z1535 29) 32),(R u57 Z2919 57),(R Z3930 u117 117)⟩,⟨(R u7 Z691 7),(R u70 Z1935 70),Z3301,Z4023⟩,⟨Z1002,Z2289,Z3524,Z1002⟩⟩,⟨⟨(R u6 (R Z264 u5 5) 6),(R (R Z1374 u89 89) u123 123),Z2757,Z3832⟩,⟨(R u107 Z504 107),Z1578,Z3095,Z3947⟩,⟨Z739,(R u7 Z1978 7),Z3335,Z4047⟩,⟨Z1079,Z2337,Z3575,Z1079⟩⟩,⟨⟨(R u71 Z301 71),(R u29 Z1433 29),(R (R Z2800 u114 114) u117 117),Z3875⟩,⟨Z574,(R Z1661 u49 49),(R u57 (R u29 Z3124 29) 57),Z3975⟩,⟨Z849,(R u48 Z2025 48),Z3390,Z4075⟩,⟨(R u7 Z1129 7),(R u48 Z2392 48),Z3641,(R u7 Z1129 7)⟩⟩⟩,⟨⟨⟨Z35,(R u57 (R u29 Z1223 29) 57),(R (R (R Z2562 u49 49) u52 52) u58 58),Z3739⟩,⟨(R u1 Z373 1),(R u32 Z1494 32),Z2859,Z3906⟩,⟨(R u6 Z651 6),Z1866,(R Z3235 u64 64),Z4007⟩,⟨Z952,(R (R u107 (R Z2222 u105 105) 107) u123 123),Z3491,(R Z4158 u117 117)⟩⟩,⟨⟨(R u71 (R u65 Z126 65) 71),(R (R Z1320 u89 89) u122 122),Z2703,Z3801⟩,⟨(R u106 Z451 106),(R u32 Z1539 32),(R u57 Z2925 57),Z3934⟩,⟨(R u7 Z701 7),(R u70 Z1944 70),(R (R Z3316 u96 96) u112 112),Z4029⟩,⟨(R u29 Z1022 29),Z2299,Z3546,(R u29 Z1022 29)⟩⟩,⟨⟨(R u70 Z274 70),Z1409,Z2761,Z3854⟩,⟨(R u107 Z516 107),(R (R Z1583 u93 93) u96 96),(R (R Z3100 u122 122) u123 123),(R Z3955 u100 100)⟩,⟨(R u32 Z751 32),(R u71 Z1997 71),Z3351,(R Z4056 u114 114)⟩,⟨(R u70 Z1100 70),(R Z2354 u42 42),Z3595,(R u70 Z1100 70)⟩⟩,⟨⟨(R u71 Z310 71),(R u29 Z1451 29),Z2806,Z3879⟩,⟨Z578,Z1699,(R (R Z3180 u58 58) u64 64),Z3979⟩,⟨Z860,(R u57 Z2081 57),Z3417,(R (R Z4108 u100 100) u117 117)⟩,⟨(R u71 Z1150 71),(R u107 Z2419 107),Z3654,(R u71 Z1150 71)⟩⟩⟩,⟨⟨⟨(R u6 (R u1 Z42 1) 6),(R u57 Z1231 57),(R u115 (R u113 Z2623 113) 115),Z3757⟩,⟨(R u1 Z383 1),Z1500,(R Z2882 u52 52),Z3910⟩,⟨(R u70 Z668 70),Z1905,Z3257,Z4011⟩,⟨(R (R Z975 u28 28) u52 52),(R u106 Z2265 106),Z3508,Z4162⟩⟩,⟨⟨Z162,(R Z1344 u28 28),(R Z2721 u49 49),Z3821⟩,⟨(R u106 Z466 106),(R u32 Z1544 32),(R u57 Z3003 57),Z3938⟩,⟨(R u71 Z717 71),Z1958,Z3320,Z4033⟩,⟨(R u6 Z1060 6),(R (R Z2323 u105 105) u125 125),Z3563,(R u6 Z1060 6)⟩⟩,⟨⟨(R u70 Z279 70),Z1416,Z2766,Z3861⟩,⟨Z528,(R (R u32 (R Z1609 u28 28) 32) u64 64),(R u57 Z3110 57),(R Z3965 u114 114)⟩,⟨(R (R Z789 u96 96) u112 112),Z2011,Z3375,Z4061⟩,⟨Z1110,(R u106 Z2372 106),Z3615,Z1110⟩⟩,⟨⟨(R u71 (R Z314 u69 69) 71),Z1481,Z2814,Z3883⟩,⟨(R u29 Z596 29),(R (R (R Z1742 u97 97) u100 100) u114 114),Z3198,Z3983⟩,⟨Z882,(R u106 Z2158 106),Z3427,(R Z4112 u100 100)⟩,⟨Z1158,(R u107 Z2427 107),Z3661,Z1158⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z11 1),(R u32 Z1178 32),(R u48 Z2450 48),Z3690⟩,⟨(R u7 (R u6 Z319 6) 7),(R u29 Z1486 29),(R u115 Z2837 115),Z3897⟩,⟨(R u6 Z635 6),Z1812,Z3211,(R Z3992 u100 100)⟩,⟨Z900,(R (R u106 (R Z2168 u105 105) 106) u122 122),Z3439,Z4138⟩⟩,⟨⟨Z88,(R (R Z1291 u28 28) u58 58),(R u115 Z2639 115),Z3762⟩,⟨Z421,(R (R Z1530 u93 93) u96 96),Z2908,(R Z3925 u114 114)⟩,⟨(R u70 Z677 70),(R u6 Z1923 6),Z3291,Z4016⟩,⟨Z998,Z2281,Z3515,Z4167⟩⟩,⟨⟨(R u6 Z257 6),(R (R Z1370 u89 89) u123 123),Z2754,Z3829⟩,⟨(R Z496 u43 43),(R u29 Z1550 29),(R (R (R (R Z3075 u28 28) u44 44) u58 58) u64 64),Z3944⟩,⟨(R u71 Z729 71),(R u7 Z1973 7),Z3328,Z4044⟩,⟨(R u6 Z1074 6),(R u48 Z2331 48),Z3570,(R u6 Z1074 6)⟩⟩,⟨⟨(R u7 Z295 7),(R Z1424 u96 96),Z2776,Z3868⟩,⟨(R (R Z553 u28 28) u44 44),(R u1 Z1647 1),(R u57 (R u29 Z3118 29) 57),Z3972⟩,⟨(R Z814 u49 49),(R u48 Z2019 48),Z3384,(R Z4072 u117 117)⟩,⟨(R u7 Z1124 7),(R u48 Z2385 48),Z3620,(R u7 Z1124 7)⟩⟩⟩,⟨⟨⟨(R u65 Z21 65),Z1202,(R (R u48 (R Z2460 u44 44) 48) u64 64),Z3733⟩,⟨(R u71 (R u70 Z345 70) 71),(R u29 Z1491 29),Z2841,Z3903⟩,⟨(R u6 Z647 6),(R (R Z1825 u44 44) u52 52),(R Z3232 u64 64),(R Z4002 u114 114)⟩,⟨(R u115 Z933 115),(R (R u107 (R Z2217 u105 105) 107) u123 123),Z3446,(R Z4150 u114 114)⟩⟩,⟨⟨(R u7 (R u1 Z101 1) 7),(R (R Z1317 u89 89) u122 122),(R u115 Z2682 115),Z3776⟩,⟨(R Z443 u42 42),(R u32 (R u29 Z1536 29) 32),(R u57 Z2921 57),Z3931⟩,⟨(R u7 Z694 7),(R u70 Z1938 70),(R (R Z3313 u96 96) u112 112),(R Z4025 u114 114)⟩,⟨Z1004,Z2291,Z3531,Z1004⟩⟩,⟨⟨(R u70 Z271 70),Z1403,Z2758,Z3833⟩,⟨Z506,Z1579,Z3096,Z3948⟩,⟨(R u32 Z742 32),(R u71 Z1988 71),Z3337,Z4048⟩,⟨(R u70 Z1095 70),Z2339,Z3589,(R u70 Z1095 70)⟩⟩,⟨⟨(R u71 Z303 71),(R u29 Z1436 29),(R (R Z2801 u114 114) u117 117),Z3876⟩,⟨Z575,Z1693,Z3158,Z3976⟩,⟨Z854,(R u48 Z2028 48),Z3412,Z4076⟩,⟨(R u7 Z1130 7),Z2396,Z3645,(R u7 Z1130 7)⟩⟩⟩,⟨⟨⟨(R u6 (R u1 Z36 1) 6),(R u57 Z1225 57),(R (R (R Z2563 u49 49) u52 52) u58 58),Z3746⟩,⟨(R u1 Z376 1),(R u32 Z1496 32),Z2862,Z3907⟩,⟨(R u6 Z653 6),Z1869,(R Z3236 u64 64),Z4008⟩,⟨Z957,(R u107 (R u106 Z2252 106) 107),Z3498,(R Z4159 u117 117)⟩⟩,⟨⟨(R u71 (R u65 Z127 65) 71),(R Z1321 u122 122),Z2704,Z3803⟩,⟨(R u106 Z457 106),(R u32 Z1540 32),(R u57 Z2928 57),Z3935⟩,⟨(R u7 Z703 7),(R u70 Z1947 70),Z3317,Z4030⟩,⟨(R Z1027 u5 5),Z2300,Z3547,(R Z1027 u5 5)⟩⟩,⟨⟨(R u70 Z275 70),Z1410,Z2762,Z3858⟩,⟨(R u107 Z519 107),(R (R Z1584 u93 93) u96 96),(R (R Z3101 u122 122) u123 123),(R Z3956 u100 100)⟩,⟨(R u48 Z752 48),(R u71 Z1999 71),Z3352,(R Z4058 u117 117)⟩,⟨(R u70 Z1102 70),(R u106 Z2360 106),Z3596,(R u70 Z1102 70)⟩⟩,⟨⟨(R u71 Z311 71),(R u29 Z1452 29),Z2808,Z3880⟩,⟨Z579,Z1705,(R (R Z3181 u58 58) u64 64),Z3980⟩,⟨Z863,(R u57 Z2083 57),Z3422,(R Z4109 u100 100)⟩,⟨(R u71 Z1153 71),(R u107 Z2420 107),Z3656,(R u71 Z1153 71)⟩⟩⟩,⟨⟨⟨(R u70 (R u65 Z62 65) 70),(R u57 Z1232 57),(R u115 (R u113 Z2624 113) 115),Z3758⟩,⟨(R u65 Z396 65),Z1525,(R (R Z2884 u52 52) u64 64),(R Z3915 u100 100)⟩,⟨(R u70 Z670 70),(R u6 Z1912 6),(R (R Z3258 u123 123) u125 125),Z4012⟩,⟨(R (R Z976 u28 28) u52 52),Z2276,Z3509,Z4163⟩⟩,⟨⟨(R Z189 u100 100),(R Z1345 u28 28),(R Z2722 u49 49),Z3823⟩,⟨Z468,(R u29 Z1545 29),(R u57 Z3012 57),Z3940⟩,⟨(R u71 Z721 71),(R u7 Z1962 7),Z3321,(R Z4036 u100 100)⟩,⟨(R u6 Z1063 6),(R (R Z2325 u105 105) u125 125),Z3564,(R u6 Z1063 6)⟩⟩,⟨⟨(R u70 (R Z280 u69 69) 70),Z1417,Z2767,Z3862⟩,⟨Z532,(R (R u32 (R Z1610 u28 28) 32) u64 64),(R u57 Z3111 57),(R Z3966 u114 114)⟩,⟨(R u1 Z795 1),(R u48 Z2013 48),Z3376,Z4062⟩,⟨(R u7 Z1113 7),(R u106 Z2374 106),Z3616,(R u7 Z1113 7)⟩⟩,⟨⟨Z315,(R u32 (R u29 Z1482 29) 32),Z2815,Z3884⟩,⟨(R u29 Z599 29),Z1746,(R (R Z3205 u122 122) u125 125),Z3984⟩,⟨(R (R Z894 u81 81) u114 114),(R u106 Z2161 106),Z3433,(R Z4133 u114 114)⟩,⟨Z1163,(R Z2432 u112 112),Z3663,Z1163⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z15 1),(R u32 Z1181 32),(R (R u48 (R Z2456 u44 44) 48) u64 64),Z3697⟩,⟨(R u71 (R u70 Z342 70) 71),(R u29 Z1487 29),(R u115 Z2838 115),Z3900⟩,⟨(R u6 Z638 6),(R (R Z1820 u44 44) u52 52),Z3228,Z3997⟩,⟨(R Z921 u51 51),(R u107 Z2201 107),Z3441,Z4139⟩⟩,⟨⟨(R u7 (R u1 Z89 1) 7),(R (R Z1292 u28 28) u58 58),(R (R u115 Z2645 115) u123 123),Z3763⟩,⟨Z424,(R (R Z1531 u93 93) u96 96),Z2909,(R Z3926 u114 114)⟩,⟨Z686,(R u6 Z1925 6),Z3292,Z4017⟩,⟨Z1000,Z2283,Z3517,Z1000⟩⟩,⟨⟨(R u6 Z261 6),(R (R Z1371 u89 89) u123 123),Z2755,Z3830⟩,⟨(R Z500 u43 43),Z1552,(R (R (R (R Z3076 u28 28) u44 44) u52 52) u58 58),Z3945⟩,⟨(R u71 Z730 71),(R u7 Z1974 7),Z3331,Z4045⟩,⟨(R u6 Z1076 6),(R u48 Z2332 48),Z3572,(R u6 Z1076 6)⟩⟩,⟨⟨(R u7 Z296 7),(R Z1426 u96 96),Z2793,Z3873⟩,⟨Z556,(R u1 Z1649 1),(R u57 Z3122 57),Z3973⟩,⟨Z845,(R u48 Z2022 48),Z3385,Z4073⟩,⟨(R u7 Z1126 7),(R u48 Z2386 48),Z3625,(R u7 Z1126 7)⟩⟩⟩,⟨⟨⟨(R u65 Z25 65),(R Z1213 u96 96),(R (R u48 (R Z2461 u44 44) 48) u64 64),Z3735⟩,⟨Z368,(R u32 Z1492 32),(R u115 Z2849 115),Z3904⟩,⟨(R u6 Z648 6),Z1852,(R Z3233 u64 64),(R Z4005 u117 117)⟩,⟨(R u115 Z942 115),(R (R u107 (R Z2219 u105 105) 107) u123 123),Z3479,(R Z4151 u114 114)⟩⟩,⟨⟨(R u71 (R u65 Z115 65) 71),(R (R Z1318 u89 89) u122 122),Z2691,Z3778⟩,⟨(R Z446 u42 42),(R u32 (R u29 Z1537 29) 32),(R u57 Z2922 57),Z3932⟩,⟨(R u7 Z695 7),(R u70 Z1940 70),(R (R Z3314 u96 96) u112 112),(R Z4027 u117 117)⟩,⟨(R u29 Z1013 29),Z2294,Z3539,(R u29 Z1013 29)⟩⟩,⟨⟨(R u70 Z272 70),Z1404,Z2759,Z3835⟩,⟨(R u107 Z507 107),(R (R Z1581 u93 93) u96 96),Z3097,Z3949⟩,⟨(R u48 Z746 48),(R u71 Z1991 71),Z3339,(R Z4051 u100 100)⟩,⟨(R u70 Z1097 70),(R u48 Z2343 48),Z3591,(R u70 Z1097 70)⟩⟩,⟨⟨(R u71 Z308 71),(R u29 Z1445 29),(R (R Z2802 u114 114) u117 117),Z3877⟩,⟨Z576,Z1694,Z3178,Z3977⟩,⟨Z856,Z2034,Z3413,(R Z4104 u100 100)⟩,⟨Z1132,Z2398,Z3651,Z1132⟩⟩⟩,⟨⟨⟨(R u6 (R u1 Z40 1) 6),(R u57 Z1226 57),(R (R (R Z2565 u49 49) u52 52) u58 58),Z3749⟩,⟨(R u1 Z377 1),(R u32 Z1497 32),(R (R Z2880 u52 52) u64 64),Z3908⟩,⟨(R u70 Z664 70),(R Z1874 u5 5),Z3246,Z4009⟩,⟨Z963,(R u107 (R u106 Z2253 106) 107),Z3500,(R Z4160 u117 117)⟩⟩,⟨⟨Z141,Z1322,Z2710,Z3806⟩,⟨(R u106 Z460 106),(R u32 Z1541 32),(R (R u57 (R Z2929 u49 49) 57) u58 58),Z3936⟩,⟨(R u7 Z704 7),(R u70 Z1949 70),Z3318,Z4031⟩,⟨(R (R (R (R Z1055 u69 69) u81 81) u93 93) u117 117),Z2301,Z3548,(R (R (R (R Z1055 u69 69) u81 81) u93 93) u117 117)⟩⟩,⟨⟨(R u70 Z277 70),Z1411,Z2764,Z3859⟩,⟨Z521,(R u32 Z1595 32),(R (R Z3102 u122 122) u123 123),Z3961⟩,⟨(R u48 (R u32 Z755 32) 48),(R u71 Z2002 71),Z3372,Z4059⟩,⟨(R u70 Z1103 70),(R u106 Z2361 106),Z3613,(R u70 Z1103 70)⟩⟩,⟨⟨(R u71 Z312 71),(R u29 Z1453 29),Z2809,Z3881⟩,⟨Z580,(R Z1715 u42 42),(R Z3182 u64 64),Z3981⟩,⟨Z866,(R (R Z2086 u42 42) u43 43),Z3424,(R Z4110 u100 100)⟩,⟨(R u71 Z1155 71),(R u107 Z2421 107),Z3658,(R u71 Z1155 71)⟩⟩⟩,⟨⟨⟨(R u70 (R u65 Z66 65) 70),(R u57 (R u29 Z1234 29) 57),(R u115 Z2630 115),Z3759⟩,⟨(R u65 Z399 65),Z1526,(R (R Z2885 u52 52) u64 64),(R Z3916 u100 100)⟩,⟨(R u70 Z673 70),(R u6 Z1918 6),(R (R Z3259 u123 123) u125 125),Z4013⟩,⟨(R (R Z977 u28 28) u52 52),Z2277,Z3510,Z4164⟩⟩,⟨⟨(R Z190 u100 100),(R Z1346 u28 28),(R Z2725 u49 49),Z3826⟩,⟨Z474,(R u29 Z1546 29),Z3052,Z3941⟩,⟨(R u71 Z723 71),(R u7 Z1965 7),Z3322,Z4039⟩,⟨(R u6 Z1067 6),(R (R Z2327 u105 105) u125 125),Z3566,(R u6 Z1067 6)⟩⟩,⟨⟨(R u7 Z285 7),Z1421,Z2768,Z3863⟩,⟨(R (R Z550 u28 28) u44 44),(R (R u32 (R Z1612 u28 28) 32) u64 64),(R u57 (R u29 Z3112 29) 57),(R Z3969 u117 117)⟩,⟨(R u1 Z798 1),Z2014,Z3378,(R Z4065 u100 100)⟩,⟨(R u7 Z1116 7),(R Z2379 u112 112),Z3617,(R u7 Z1116 7)⟩⟩,⟨⟨(R u7 (R u6 Z316 6) 7),(R u32 (R u29 Z1483 29) 32),Z2820,Z3885⟩,⟨(R Z602 u5 5),Z1747,(R (R Z3206 u122 122) u125 125),Z3985⟩,⟨(R (R Z895 u81 81) u114 114),(R (R u106 (R Z2164 u105 105) 106) u122 122),Z3434,(R Z4135 u117 117)⟩,⟨(R u32 Z1168 32),(R u48 Z2437 48),Z3672,(R u32 Z1168 32)⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p2474535 ok2474535)
