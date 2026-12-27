import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H3_R1_H4_R1_H4_R1_H2_R1_H3_R1_H1_R1_H1_R1_H2_R1_H3_R1_H1_R1_H2_R1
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
private def s2436434 : Store4 := (node (node (node (node (node (lf 286739) (lf 106114751783085) (lf 1080987069898670280) (lf 3293473)) (node (lf 3246879176145877762056) (lf 104466155389082) (lf 1153045214430691536) (lf 131953610063926)) (node (lf 53330676293657) (lf 7121298999747529801888) (lf 1071986469458493610) (lf 53330676293657)) (node (lf 128104984289417) (lf 13893214411) (lf 132507057856721) (lf 128104984289417))) (node (node (lf 630829) (lf 103366442385556) (lf 14430027926) (lf 3195197)) (node (lf 7969822190145161560200) (lf 1564735) (lf 59380607778852) (lf 131954281152576)) (node (lf 2886000675) (lf 1459208065542299714) (lf 892973) (lf 2886000675)) (node (lf 129204361715875) (lf 14027432139) (lf 884796) (lf 129204361715875))) (node (node (lf 10403111059) (lf 104465886920854) (lf 123159866572952) (lf 3318163)) (node (lf 6241361947) (lf 106115691405471) (lf 860263) (lf 128657222615126)) (node (lf 30239321546787) (lf 118211393167559) (lf 69826438324303) (lf 30239321546787)) (node (lf 15906218155) (lf 6375989323) (lf 141304358772929) (lf 15906218155))) (node (node (lf 100615582834835) (lf 12953526441) (lf 53332690001951) (lf 100066832859176)) (node (lf 4228128799) (lf 9371806279240076607646) (lf 132506789159081) (lf 4228128799)) (node (lf 127005875364007) (lf 128107668906183) (lf 131407411994799) (lf 127005875364007)) (node (lf 12819243183) (lf 62128917192777) (lf 3260685) (lf 12819243183)))) (node (node (node (lf 1597587) (lf 106114751766697) (lf 52232775721031) (lf 3227943)) (node (lf 119307280507029) (lf 4094124061) (lf 1153045214162190496) (lf 1523770)) (node (lf 123705863954585) (lf 9445602264933327044768) (lf 7584194667) (lf 123705863954585)) (node (lf 8560118005452542083208) (lf 15772262603) (lf 9445818464107210014928) (lf 8560118005452542083208))) (node (node (lf 1679533) (lf 279253966913945638) (lf 5973401673) (lf 3350935)) (node (lf 102815008792731) (lf 69823350956079) (lf 468430992672604198) (lf 123158724870216)) (node (lf 11476983971) (lf 13691822274) (lf 131957302050988) (lf 11476983971)) (node (lf 1053937981860438178) (lf 14027432133) (lf 69826438225983) (lf 1053937981860438178))) (node (node (lf 10537312403) (lf 3825655833) (lf 1802394) (lf 3187075)) (node (lf 10805813403) (lf 140200686117047) (lf 62129454243881) (lf 128657893703776)) (node (lf 56628540137507) (lf 127007486173379) (lf 110620845065368920025317422) (lf 56628540137507)) (node (lf 8707709976289488486564) (lf 7449862223) (lf 1157564758318907584) (lf 8707709976289488486564))) (node (node (lf 118209782161559) (lf 864792845495894168) (lf 69825364418591) (lf 1376296)) (node (lf 6375596055) (lf 292768064666533920) (lf 131957033337000) (lf 6375596055)) (node (lf 1384489) (lf 128107132035209) (lf 140203773452463) (lf 1384489)) (node (lf 12819226791) (lf 114912858317001) (lf 3211535) (lf 12819226791)))) (node (node (node (lf 40134926082057) (lf 864788446912544936) (lf 423386749323591750) (lf 3309867)) (node (lf 88520954912905) (lf 12953559227) (lf 811075) (lf 128655343566906)) (node (lf 123708011454621) (lf 5033746499) (lf 7315742797) (lf 123708011454621)) (node (lf 10994520702001000833058) (lf 15772246211) (lf 9445818464106941382832) (lf 10994520702001000833058))) (node (node (lf 1695903) (lf 279253416822489110) (lf 5973286937) (lf 3342663)) (node (lf 12550643867) (lf 69823216705591) (lf 130857454854342) (lf 1753174)) (node (lf 3020234789) (lf 56630687899719) (lf 62129856929895) (lf 3020234789)) (node (lf 7315234859) (lf 15906480325) (lf 17181958382) (lf 7315234859))) (node (node (lf 30238650343447) (lf 3825541145) (lf 6510321741) (lf 102264782405656)) (node (lf 10805813397) (lf 105015911309471) (lf 7584161865) (lf 131956831289446)) (node (lf 100616656707747) (lf 1035941177416278210) (lf 132507192090799) (lf 100616656707747)) (node (lf 4228259887) (lf 13893198023) (lf 3195139) (lf 4228259887))) (node (node (lf 118209782210711) (lf 279256166205636634) (lf 436900847076180048) (lf 131952670539816)) (node (lf 12819112095) (lf 141300197744825) (lf 495455339820105770) (lf 12819112095)) (node (lf 3837174995301750325256) (lf 8560226109437932765320) (lf 62129856946257) (lf 3837174995301750325256)) (node (lf 35737416622121) (lf 132506252353743) (lf 3326223) (lf 35737416622121)))) (node (node (node (lf 110512261243017) (lf 3959840787) (lf 14497276102) (lf 3309873)) (node (lf 7969714099905612644488) (lf 12685107357) (lf 6913024035) (lf 117660629778496)) (node (lf 1008911880453079196) (lf 13624729795) (lf 7584194605) (lf 1008911880453079196)) (node (lf 102815948431523) (lf 6241787981) (lf 679987) (lf 102815948431523))) (node (node (lf 1812127763) (lf 104465954168998) (lf 123709622395033) (lf 3342673)) (node (lf 12550627475) (lf 69823216672799) (lf 1071984270166769830) (lf 1966192)) (node (lf 11611185315) (lf 12027736546106405347394) (lf 69826572574799) (lf 11611185315)) (node (lf 7315365933) (lf 5436465227) (lf 140754603065534) (lf 7315365933))) (node (node (lf 10256632915856673923090) (lf 12416639129) (lf 15101304989) (lf 123155503644696)) (node (lf 8117414157133615939732) (lf 140200551833775) (lf 7047028777) (lf 139654083887216)) (node (lf 127005875314855) (lf 40136939708425) (lf 140203907735759) (lf 127005875314855)) (node (lf 7449468967) (lf 1712209) (lf 3178761) (lf 7449468967))) (node (node (lf 963870386419859607) (lf 105015911211163) (lf 436899747296051232) (lf 1490998)) (node (lf 855771900802187414) (lf 106115557105825) (lf 130307900137643) (lf 855771900802187414)) (node (lf 128105521160359) (lf 1663051) (lf 508966138500743216) (lf 128105521160359)) (node (lf 11215908654132681343016) (lf 132506252353737) (lf 3195163) (lf 11215908654132681343016))))) (node (node (node (node (lf 548899) (lf 106114751783081) (lf 5839151171) (lf 3195173)) (node (lf 88520954929301) (lf 1548349) (lf 1013430876934635680) (lf 139650191573046)) (node (lf 10625612834976808796184) (lf 9445602264933595545776) (lf 129758144315562) (lf 10625612834976808796184)) (node (lf 6789194545579406164104) (lf 129206509478091) (lf 132507057856689) (lf 6789194545579406164104))) (node (node (lf 147339658756124) (lf 1499191) (lf 1777753) (lf 3277117)) (node (lf 1269787) (lf 35738356244535) (lf 1892455) (lf 139650862661696)) (node (lf 6644097059) (lf 112713432342723) (lf 132507057873101) (lf 6644097059)) (node (lf 129205167055019) (lf 13758980293) (lf 753724) (lf 129205167055019))) (node (node (lf 84672462880915) (lf 1515577) (lf 14832722075) (lf 3285391)) (node (lf 4093911069) (lf 140200686117051) (lf 7047274569) (lf 131955757547606)) (node (lf 56627600613411) (lf 127007486189767) (lf 69826438324271) (lf 56627600613411)) (node (lf 15906250925) (lf 7449731147) (lf 141303419248833) (lf 15906250925))) (node (node (lf 118207768879251) (lf 12953526425) (lf 69825498701903) (lf 102265856147496)) (node (lf 6375612447) (lf 1581121) (lf 131957033582792) (lf 6375612447)) (node (lf 819750800968704162) (lf 128107132035269) (lf 140203773485263) (lf 819750800968704162)) (node (lf 11745452199) (lf 12396644407632502292552) (lf 3293453) (lf 11745452199)))) (node (node (node (lf 1597603) (lf 132503030833321) (lf 52232641470535) (lf 3162411)) (node (lf 88520954929289) (lf 4362575917) (lf 9445746396616225063072) (lf 117660227125306)) (node (lf 123708011454623) (lf 9445602263833815416992) (lf 7584194667) (lf 123708011454623)) (node (lf 8560118009301034123400) (lf 13893198019) (lf 9445818464107210014896) (lf 8560118009301034123400))) (node (node (lf 13691617436) (lf 279253966913945622) (lf 5973401625) (lf 3195205)) (node (lf 10671595675) (lf 69823350956063) (lf 495453140528185382) (lf 126457259802696)) (node (lf 93469629776035) (lf 13691846853) (lf 130307833036972) (lf 93469629776035)) (node (lf 1053944579064422562) (lf 14832771277) (lf 8523726942) (lf 1053944579064422562))) (node (node (lf 10537345173) (lf 35737953443865) (lf 14765605018) (lf 3219847)) (node (lf 10537361557) (lf 140200686117039) (lf 7047274569) (lf 131956428636256)) (node (lf 56628540203047) (lf 127008023044291) (lf 132507192090855) (lf 56628540203047)) (node (lf 1433647) (lf 14027448523) (lf 141303352131776) (lf 1433647))) (node (node (lf 100615985488019) (lf 1531963) (lf 12913153249393488019486) (lf 117659019165736)) (node (lf 6375858207) (lf 292768064398032928) (lf 1925227) (lf 6375858207)) (node (lf 26940786663461) (lf 128107668906121) (lf 8855513644349823500462) (lf 26940786663461)) (node (lf 16040452263) (lf 123709085573325) (lf 3244303) (lf 16040452263)))) (node (node (node (lf 145138219417609) (lf 1080961229026328744) (lf 423386749323591702) (lf 3178801)) (node (lf 119307817394325) (lf 106115557187757) (lf 811043) (lf 131953878499386)) (node (lf 123708011454617) (lf 3615931174303144902723) (lf 7315742765) (lf 123708011454617)) (node (lf 10994736874783114616866) (lf 1053955576194228418) (lf 9445818463007429755056) (lf 10994736874783114616866))) (node (node (lf 1695919) (lf 105015777091735) (lf 123709622509769) (lf 3162443)) (node (lf 102815008776339) (lf 69823216705583) (lf 130857454854310) (lf 1835104)) (node (lf 1315075283132653602) (lf 56630687883331) (lf 69826572574827) (lf 1315075283132653602)) (node (lf 3288703013) (lf 15906611405) (lf 140754603065534) (lf 3288703013))) (node (node (lf 47832447000599) (lf 11511056563710617518104) (lf 6510321693) (lf 105563317338136)) (node (lf 14832378013) (lf 140200551866551) (lf 860233) (lf 139653412798566)) (node (lf 127004935774371) (lf 1035945575865442498) (lf 140203907735783) (lf 127004935774371)) (node (lf 4228243499) (lf 16040714443) (lf 3219847) (lf 4228243499))) (node (node (lf 819742003801809042) (lf 270248416591036442) (lf 436900847076180000) (lf 139649252048936)) (node (lf 10671579287) (lf 106115691323553) (lf 486447590205374506) (lf 10671579287)) (node (lf 97318121824421) (lf 8560262138234951729288) (lf 508967238281003088) (lf 97318121824421)) (node (lf 62125695688745) (lf 123709085556937) (lf 3211543) (lf 62125695688745)))) (node (node (node (lf 11275534473) (lf 12684927125) (lf 14497276054) (lf 3178809)) (node (lf 7969822190145161576596) (lf 12953559213) (lf 59380608024644) (lf 123158187999296)) (node (lf 1335331) (lf 111063963566275) (lf 7584194637) (lf 1335331)) (node (lf 129204227498147) (lf 7315529805) (lf 6577340466) (lf 129204227498147))) (node (node (lf 5570224147) (lf 104465954168982) (lf 123159866687688) (lf 3195229)) (node (lf 837756402579759250) (lf 96111964126363120197550110) (lf 130857387475110) (lf 2080894)) (node (lf 11611218085) (lf 113812943986883) (lf 69826572574767) (lf 11611218085)) (node (lf 11879686315) (lf 5436465223) (lf 17114710206) (lf 11879686315))) (node (node (lf 10256777031044749778962) (lf 106115288719529) (lf 123160135041180) (lf 126454038577176)) (node (lf 1302559) (lf 140200551833759) (lf 132506789404873) (lf 1302559)) (node (lf 100617059360931) (lf 3837319124235667931144) (lf 140203907735727) (lf 100617059360931)) (node (lf 7449600047) (lf 62128917192783) (lf 3178765) (lf 7449600047))) (node (node (lf 963870386419851410) (lf 104466222637226) (lf 141302345474265) (lf 117659958689846)) (node (lf 1318945) (lf 141300197728433) (lf 131407411765419) (lf 1318945)) (node (lf 97318121808009) (lf 1486230763086635074) (lf 141303419363561) (lf 97318121808009)) (node (lf 11216124826914795126824) (lf 1008921229322191048) (lf 3277083) (lf 11216124826914795126824))))) (node (node (node (node (lf 141841429446674) (lf 132503030849705) (lf 5839151123) (lf 3227941)) (node (lf 84122774184073) (lf 4362575931) (lf 1153045214430691488) (lf 105565599039546)) (node (lf 10625756967207516225564) (lf 9445602264933595545760) (lf 130857655943338) (lf 10625756967207516225564)) (node (lf 8560118009301034123428) (lf 13758980291) (lf 141303419347121) (lf 8560118009301034123428))) (node (node (lf 1417373) (lf 34638441930775) (lf 6510288983) (lf 3277119)) (node (lf 1270031589472165906) (lf 69823350956091) (lf 495453140528414790) (lf 1638472)) (node (lf 11208532131) (lf 112163609419970) (lf 132507057873069) (lf 11208532131)) (node (lf 129205167022243) (lf 14832738507) (lf 7248511036) (lf 129205167022243))) (node (node (lf 86321931657363) (lf 4362543159) (lf 1802442) (lf 3309935)) (node (lf 6241394717) (lf 106115691372719) (lf 7047274537) (lf 139652339056726)) (node (lf 56628003282983) (lf 127008023060679) (lf 69826438291535) (lf 56628003282983)) (node (lf 15906218149) (lf 6375989319) (lf 141304291786976) (lf 15906218149))) (node (node (lf 100615985504407) (lf 12416524441) (lf 69825498701855) (lf 105564391079976)) (node (lf 2080595991) (lf 35738356228129) (lf 131957033582760) (lf 2080595991)) (node (lf 1035923583082487970) (lf 128107668906181) (lf 140203773485231) (lf 1035923583082487970)) (node (lf 12819226795) (lf 12396716465226540220488) (lf 3326221) (lf 12819226795)))) (node (node (node (lf 13020446866) (lf 132504104607917) (lf 52232641470487) (lf 3195179)) (node (lf 119307817394327) (lf 4362575901) (lf 843875) (lf 123157785346106)) (node (lf 106113677893785) (lf 4765294659) (lf 893035) (lf 106113677893785)) (node (lf 8560118009301034107016) (lf 129206509461699) (lf 8892402629997261095088) (lf 8560118009301034107016))) (node (node (lf 148439304618014) (lf 252231819058266134) (lf 6510288969) (lf 3227973)) (node (lf 102814874558611) (lf 34638576148527) (lf 131407277777095) (lf 131954818023496)) (node (lf 1351717) (lf 1630279) (lf 131957301805228) (lf 1351717)) (node (lf 1417261) (lf 15906513101) (lf 8523726910) (lf 1417261))) (node (node (lf 85772108734610) (lf 4362543145) (lf 1654938) (lf 92369177608216)) (node (lf 12684861595) (lf 140200686117023) (lf 7047274537) (lf 139653010145376)) (node (lf 10847144907794660253730) (lf 127008023109831) (lf 140203907735787) (lf 10847144907794660253730)) (node (lf 3288719403) (lf 14027448519) (lf 3162371) (lf 3288719403))) (node (node (lf 118208171532435) (lf 34638710399019) (lf 1843297) (lf 123156577386536)) (node (lf 10805829787) (lf 292766964886405152) (lf 61030076801067) (lf 10805829787)) (node (lf 31338833174565) (lf 8560262142083443769540) (lf 9372026984762097385646) (lf 31338833174565)) (node (lf 16040583343) (lf 123709085573321) (lf 3260687) (lf 16040583343)))) (node (node (node (lf 145140366901257) (lf 3959873587) (lf 396364601467912214) (lf 3211569)) (node (lf 119309428007061) (lf 106115557187741) (lf 7181492323) (lf 139650460008506)) (node (lf 864779649745649816) (lf 13356277955) (lf 925805) (lf 864779649745649816)) (node (lf 102816082665643) (lf 5167996997) (lf 811091) (lf 102816082665643))) (node (node (lf 13825851550) (lf 101717107859607) (lf 123709622509721) (lf 3342667)) (node (lf 10671579283) (lf 69823216705567) (lf 1071984270166769830) (lf 1884262)) (node (lf 95119098552483) (lf 56630687948871) (lf 69826572574823) (lf 95119098552483)) (node (lf 4094042157) (lf 8707854109071898132676) (lf 17181958334) (lf 4094042157))) (node (node (lf 47832446984211) (lf 12953526455) (lf 1567305453124812828) (lf 1245208)) (node (lf 14832345237) (lf 140200551866543) (lf 860201) (lf 131957099724906)) (node (lf 100617059377319) (lf 1646665) (lf 132507192058063) (lf 100617059377319)) (node (lf 7449468971) (lf 16040714439) (lf 3285391) (lf 7449468971))) (node (node (lf 963857191877664914) (lf 279255615845777434) (lf 436900847076114464) (lf 102266795671606)) (node (lf 12819095707) (lf 141300197744801) (lf 131407546245323) (lf 12819095707)) (node (lf 92919941079177) (lf 8560262142083443769480) (lf 508967238281003056) (lf 92919941079177)) (node (lf 62125695672361) (lf 132505178579145) (lf 3227927) (lf 62125695672361)))) (node (node (node (lf 13423018121) (lf 1548453) (lf 118761685827734) (lf 3211577)) (node (lf 7969822186296669536392) (lf 12953559197) (lf 59380608024612) (lf 126456722931776)) (node (lf 2617548835) (lf 1613893) (lf 7584194605) (lf 2617548835)) (node (lf 129205167038635) (lf 6241755205) (lf 7315628093) (lf 129205167038635))) (node (node (lf 10134659219) (lf 101167352037526) (lf 123159866687640) (lf 3277149)) (node (lf 1286173) (lf 106115691405495) (lf 1908841) (lf 123159664394326)) (node (lf 94569275629730) (lf 118210990497987) (lf 69826438324327) (lf 94569275629730)) (node (lf 11611234469) (lf 6376005711) (lf 141304358904033) (lf 11611234469))) (node (node (lf 10256777044239291965458) (lf 106115288719513) (lf 53332690001999) (lf 131951596797976)) (node (lf 2214846491) (lf 7084410014100092207262) (lf 132506789404841) (lf 2214846491)) (node (lf 127005338427555) (lf 3837319128084159971336) (lf 140203773485287) (lf 127005338427555)) (node (lf 11879702699) (lf 62127843418185) (lf 3195149) (lf 11879702699))) (node (node (lf 1253401) (lf 104466222637210) (lf 123709890896033) (lf 123157516910646)) (node (lf 35736342732825) (lf 141300197728417) (lf 130857723322570) (lf 35736342732825)) (node (lf 128104984289445) (lf 1486246156383649867) (lf 132507192074417) (lf 128104984289445)) (node (lf 11216124835161333678124) (lf 1080978823360118984) (lf 3178785) (lf 11216124835161333678124))))) (node (node (node (node (lf 1335443) (lf 132504104607919) (lf 1761367) (lf 3211559)) (node (lf 101715094462613) (lf 4094124077) (lf 1153045214430625952) (lf 109963645616186)) (node (lf 106113677910169) (lf 9445602264933595480224) (lf 1941613) (lf 106113677910169)) (node (lf 8560081976655523119240) (lf 129206375243971) (lf 141303419314353) (lf 8560081976655523119240))) (node (node (lf 1679517) (lf 34638307680279) (lf 53332287348761) (lf 3309887)) (node (lf 87421711769747) (lf 69823350956087) (lf 495453140528414758) (lf 117661166649416)) (node (lf 11476967587) (lf 13423386818) (lf 131957302051020) (lf 11476967587)) (node (lf 837765199746654370) (lf 15906480331) (lf 2089087) (lf 837765199746654370))) (node (node (lf 10268876947) (lf 3825655849) (lf 14765605018) (lf 3252619)) (node (lf 6241624093) (lf 106115691372703) (lf 7584161895) (lf 126458870415456)) (node (lf 56628540153895) (lf 118211393151171) (lf 69826438291503) (lf 56628540153895)) (node (lf 15906349229) (lf 7449731143) (lf 141304291655872) (lf 15906349229))) (node (node (lf 118208171548823) (lf 106115288604825) (lf 69825364418639) (lf 109962437656616)) (node (lf 4228112407) (lf 292768064666533936) (lf 128108541313192) (lf 4228112407)) (node (lf 1035927981531652258) (lf 128107668971721) (lf 140203773452495) (lf 1035927981531652258)) (node (lf 16040452267) (lf 12396716473473078771788) (lf 3162383) (lf 16040452267)))) (node (node (node (lf 1122313) (lf 132504104607913) (lf 47834326425623) (lf 3260715)) (node (lf 119309428007063) (lf 11658630518499585654812) (lf 876643) (lf 126456320278586)) (node (lf 123705863938201) (lf 5033730115) (lf 7315742765) (lf 123705863938201)) (node (lf 1400875) (lf 15772278987) (lf 9445818464107209818288) (lf 1400875))) (node (node (lf 1433759) (lf 279253966913847318) (lf 6510288921) (lf 3162439)) (node (lf 10537361555) (lf 34638576148511) (lf 131407143297191) (lf 139651399532616)) (node (lf 2751766563) (lf 56630151028807) (lf 1957999) (lf 2751766563)) (node (lf 4094009387) (lf 14832738501) (lf 8523595838) (lf 4094009387))) (node (node (lf 1237015) (lf 4362543129) (lf 1810525) (lf 100065759117336)) (node (lf 14832345243) (lf 105015911309487) (lf 925801) (lf 128658296356966)) (node (lf 96218610196643) (lf 963883583378350274) (lf 132507192090831) (lf 96218610196643)) (node (lf 3288719399) (lf 16040730831) (lf 3187075) (lf 3288719399))) (node (node (lf 118209782145171) (lf 279256166205636650) (lf 53332690051105) (lf 126455112319016)) (node (lf 10805829783) (lf 141300197744829) (lf 495455339820105802) (lf 10805829783)) (node (lf 31339370061861) (lf 7969930299079227113608) (lf 1974385) (lf 31339370061861)) (node (lf 1450033) (lf 132505178595529) (lf 3293455) (lf 1450033)))) (node (node (node (lf 145140367032329) (lf 3691405347) (lf 423386749323493398) (lf 3244337)) (node (lf 6789122479188201341064) (lf 12685107373) (lf 6913024067) (lf 1572928)) (node (lf 1008894837821505688) (lf 13624713411) (lf 7584194637) (lf 1008894837821505688)) (node (lf 129204361732267) (lf 5436448837) (lf 811059) (lf 129204361732267))) (node (node (lf 1543675923) (lf 105015642742935) (lf 119311441666201) (lf 3178833)) (node (lf 12550660251) (lf 69823216672815) (lf 127558852591782) (lf 1917034)) (node (lf 11342749859) (lf 12027664488512367419458) (lf 62129856897071) (lf 11342749859)) (node (lf 4094009381) (lf 1695823) (lf 140754603065534) (lf 4094009381))) (node (node (lf 47832447049751) (lf 12416639145) (lf 15101305037) (lf 117657945423896)) (node (lf 14832607389) (lf 140200551866527) (lf 62129453998121) (lf 139653681234026)) (node (lf 127005338443943) (lf 44535120453701) (lf 132507192058031) (lf 127005338443943)) (node (lf 4228243495) (lf 1071971074416656582) (lf 3350935) (lf 4228243495))) (node (node (lf 963870386017198226) (lf 105016045559963) (lf 436900846807679008) (lf 105565330604086)) (node (lf 12819095703) (lf 141300197728441) (lf 131407546245291) (lf 12819095703)) (node (lf 128104984289447) (lf 8560262142083443753096) (lf 508967238012370992) (lf 128104984289447)) (node (lf 62126769446953) (lf 132506252353741) (lf 3162395) (lf 62126769446953)))) (node (node (node (lf 13423149193) (lf 1351829) (lf 118761685827734) (lf 3309881)) (node (lf 7969822190145161576584) (lf 864795044787617948) (lf 57181181870116) (lf 128655746220096)) (node (lf 2885984291) (lf 5167980613) (lf 893005) (lf 2885984291)) (node (lf 102816082649251) (lf 7315628109) (lf 884828) (lf 102816082649251))) (node (node (lf 10403094675) (lf 855785096552431766) (lf 119311374549144) (lf 3277151)) (node (lf 4093878299) (lf 106115691405487) (lf 7584161895) (lf 126458199326806)) (node (lf 1368103) (lf 127007083520195) (lf 61030076833839) (lf 1368103)) (node (lf 12684992683) (lf 7449747535) (lf 141304358904001) (lf 12684992683))) (node (node (lf 87421443301523) (lf 101717107875993) (lf 69825498701911) (lf 139648178307096)) (node (lf 2214846487) (lf 9371810785588483047582) (lf 128108608430249) (lf 2214846487)) (node (lf 127005875298467) (lf 114912455614601) (lf 131407411994831) (lf 127005875298467)) (node (lf 11879702695) (lf 62128917192781) (lf 3244301) (lf 11879702695))) (node (node (lf 3246879176145877778440) (lf 103366643761306) (lf 141302345441441) (lf 126456051843126)) (node (lf 53330676293661) (lf 141300197630113) (lf 130857723322538) (lf 53330676293661)) (node (lf 128105521225897) (lf 113813212455107) (lf 141303419347177) (lf 128105521225897)) (node (lf 11216124835161333661736) (lf 1080987069898670284) (lf 3277089) (lf 11216124835161333661736))))))
set_option maxRecDepth 524288 in
private def p2436434 : Prog := (q (q (q (q (ReplayFast.packedGroup 6 0x9ea316c4e10d7218b4408c5c1101f0a44406c27d0ff20c02316c181100d185e0d986b10a3310dc20d43d98a6a12341aa81690ffe145c28c87eb0eaa04fc0a5832d030604b424f831d061a0c841b7862d07b2191c2bb861703f1201e28a8800900b1efc03987fb81e609f20d9c1b30d7620143fd880b0d72083c2708807060603bc14182950b42045c28383f90b25202e29a88098a2a15d42d081ef05060c0a402c6f503661ac43fd88050d721f04403c20f0a4d1f0607782fd0f81201635d856f0eaa0cb42e28803886610623fdc48d0d6210dc00c80630ff61ae410784e1031a062c0968125001a0cf41b9831d093d1fee0d987fa8dff1bfc27e47fb8d761ac421b87fa836716d437a8679091a0d5417185bf0d72145424e812d0b7614bc2ba84a703de073c09f81b3030920063fe87ff891a12742ba84a7025a07bc09f81828ffb14bc2dd47fb88320cb43aa47f981da032408b47f78032044c21c809e8fe31ac421184250856195400c87748fdf0a0c2d047798a2a16823a4c5150ae91bf61a384188deb1d24358825b0472056435a813f0dea1a9426586fd0a5e1fb237ec25b047204fc0ac86b50e9a01c437e86bb0fda096c11c81510e9a05543f847498fde1aec12d823902b21ad409f86f50d4a132c19885bb0a5e12aa37ac7ef0d76096c11c815902aa1d3437a84bd0db616fc10783090ef203bc01a46f58fde1aec12d823902b21ad40a88155027e1d3437e80f300d61d2414085bb001a0a54149852f005606a4255838706461bd237ec5bb0a5e1bf425384950d6d1fbe12d874d047205540a887ef0a5e1fc60ac86b50a6a1ae429e86b7041e1fc23fac5c307f216423f9c30105060a5414985a10056141c1fa858c8fe30a44375830104f603cc064819d006a1bfc015852309f91fbe12d823902b21ad42608239027e1fb624684a68dff0e0c1c6802b001a0a54056827c8a530a0413d80cd0dfd149e14883008777149c014852883671a5c2df86b90a5e1a9425e87ed0cd2137c35a848d0a2a127424d84a50ae615d418683bb036607e419b86130c9218ba3f6c4bd0a5e051c35a855d0d6e1454247857502d612723f5c48d0a6a129a3f4c15904711f9e0ac87808fcb085415882708fc70a9433b47e182be09023efc331082d1f7602984168fb7114c2d180c308e51f6615c87d788d216ba17bc2f705de08e23eac4c109511f4e163806504751a7e34882850d3d1f46246848f0d9d1f3e32485e68f9b16ec2d882c30b9507de0fb85788f97113c2cf47c9892a14f438547618a5e1d823e3c2a10b591e8600480410f411f1622787b08f87099c18047c180e61efe020827c8f671ecc20d47bd82a612ca3ddc52f0b591ee615285ac8f6f17ac01647b58a5e163a3d9c04f04551e5624687948f6314542cf47af8a62125425247ad8a0e126a3d5c05308251ea60fb85748f4f14cc2d545db80460dec31985da8f4b057c25d47a382be12da3d0c39308991e7e29e84a48f3b117c2d5479b87c215e23ccc25506151e5e18f849a8b9b100c2e64795828e12a23c9c50d0b411e462478509099e126a2e8c64b0ba11bee37d802c8f1f0f842b9478d89be12c23c5c5db00451e2614185a28c8b142c2cf45cf8a1a167a2e6c5cf0b99152601685490bde190432246338c9218ca3c3c31707460ca23c2c25b02b2062a3c1c55702ba12ca3c0c25b04711d961a687648efb0d2c3be84b10842155c2aa877f80e200d23bec00b069612c425b855702c51dee1e983cb0b2116e6165855b0b711de62ac83ef0b211dde16485b48eeb099c089809e8ee710e42444771868612c238ac5570e291dbe26d84b28edb04dc3b5c14f03111da60a8823c8ecf0d0420f47658aaa12c23b1c52f0b551d8609f84ba8ebf0ac4399475d854e16b23adc45f0e7f0a9c2d74625805a0aec2f686430c49188632586208e4f1254263833109490ef61de873e8c7f098439345d784c2083c18045d5805a175c2f8446b8bda175431f846a8eb315142d5475785921ca23aac5350ea712342524751891a12a23a7c48d0a6a12fc253474d857a08ea3a5c15909651d26169827c8e8f159c2d84745868a12c2391c1590e451d0e0f480348e83118c23b873f877e16aa39ec43308351cee1a2841e8e73085411445f78c9217da39bc5af079216b22fcc64b0bf11cd628a84bf0e311cce22f85ae878f10441e385aa8e630a142d1472f871e1132396c34b08411cae0ac823c8e53095411d4727841e0c2a392c2cd0b711c8e12b823c8e430cb4210432f865e129238fc345096d1c7621984888e3710cc20f460f8bf6190c3074719891a1272388c3d50e211c5e247850909e11c562aa80348e27123c28684ee8e2307b401a470f816202e405b870f001a06640cf802b070200d2387c0b1016e0e141c5802b032a00d2386c5310d8d1c2e0a384a68e130f4c22247078292052c371c6e300091c1605c84488e07051c114470185aa0a0237fc4ff0a0a071c1d3802a8dfb15942b180348df717a42eec0230ba7174c2ee45cd8b9a001237cc3910a051bde267849c8de71bcc2f346f5865a0c6a379c6490c6d1bc625486c68ddf175c31c46ed871e1112375c29104f91ba615885ac8dcf0d1420c46e587160c6a371c02d0ba2192c2f446e18bd200b236fc06908391b7633b824d0cc11b6e26084cf0da1109635884250d65) (ReplayFast.packedGroup 6 0xd42b8c0b704f9149e26086b488ff083c1f5c4cf0d710f760b984b2875b0f34258435984c20c0a007c261001d06061fb84868167148c292802a80ef067413d400f816601dc1ee86b3030202cc37a8679001e1a940b4829106060c14101820901f604440858113006a00ac32a880b075a202435a83eb076e14bc29d85330ae21adc1ac83830d620d341eb43dd81660f7403bc6b9041e01da235c7cf00590f7600786a507c20eb60c080b305220c0c18281ef040608242bb85790dd614bc299850701da032435b803500560e0c27e41818d7616d4059c26101661ae42e18291020b175c0c086eb04f6079c07681050a1a00d42a786b683b3076c0ec822886d311942d74181841e0a442eb81050a0e143435b827b101a06740d281a3020e1bfc01a41058522167c22786eb04f61c3c22240b384c21bd433c82e302d20eb435d80b30d6204143ec85d2820b1bd433c800f0d4a02cc35883ad0d76041429d853906d211b43ec802d0bd2192c31d818103de14542d085790b3e031c1ee41818a7214ec37a8679001e14d429386a5085205a432a801d00a609240c58181027e1eac2cc822c86d30eb42b785c48167145405940f988d600b2059c105075a1aec2b785c501661bd41b487ef08fd02ce29785350d6a12c4259834d0696055c0a98035001a042c059806d01f1178e2e8827c82ef008c32085e2820b15bc1d685c50d761bd433c800f0d4a0b8c0b481770d621f6408285d38b5a16ac15b8467005a179c32486130a2a16842ba81b503f104163ec846d05c605a429d85350a7200b42f485ed0c96190c28a863b0bfe16842cf8283018e04141ac865502260c040f7857907bb0f7422a43598852014c124807f0302105c20983590b2a126a0bbc3ad0d7615bc2e281770ba607bc3a445d3875a15bc2e286f5052211fa0bbc6f50a5e14d429986b50d6e0a4423f820302ee12ec1a6834b006a14a413e81a50ba302cc006447f860211fc08987c108350eb62e083ac882b1adc1ecc50b0b410eb600786a50d660f842dd852f06710dae2c583ad0b210da60f78574867314542b9400f84c2003a002c5d100090bf6027832d083d0bee0fc81b38046174c30a418188d216a4016822f045617ac10b86470c12053203cc64b0c55003e00786f50cf206cc0c0865500a601e410786b90856092417d86b509be202429784b3096204fc196822d0b32105217dc80b0b6a1aea0c0c00f036601e40f7820f04061ae40c087f705fa1ad426f83390d760da417d43398b6614bc2ae85750a121ada17ec5b50d7614d43904181801e06cc203804f0b6a1aec17e84250e42060429a84df0d690bf608982fb85220c1203cc00f00ef0a4418140178032025a007c00f041e1ae40f780770dea19e40d9840706aa01e43f882fb0caa014c00b86bb030211b428a87b10af215d43ec8399077a0f8c29d86f283031c8429a81810d690bee03b800f041e1ae40f787f7002e17120c0c6b308be1c8420b852f065a12c203cc00f041e1ae40f784df03021ad403c80178a2a1d52007c29105f601dc37a86790366101c1aa830101f61fc4007818d031604b417e86bb002e1ae42e186b30f3a117c3a087d90e66076c23b8473005a11442f886ef07c9005e09f80fb06aa05a43f586b502ae0da432a8053049201fc11680170b2e16642ec849f082610543248467061a18bc19c43698fee041c359803508be0d0c3d386b70abe12c217ec5bf0d72201c28a86b50ffe127217dc4e10d720bec141877885f71bd433c81b3080e01dc3f884e10d72137c35a830101f6003c1ec407986d61aea007c00f00321954029824900fd01de03b82fb0366101c37a87bf0ff601ea03bc0770d761bd40d9840706d201e435c85c305fa1c8203cc6f50366101c2b785150b8a01e4293c1130a4d01e603c80ef0fde0c0217ec52f0fe603bc17e87bf00f501de1b486f50366101c2df86b90a2a1c6c35a87ff093a04b40c6801900ee010437547ff891e1adc3fec55d0b751c6e37a81b3080e16fc35c851506d2128c2468801003201dc03c8819000e205a1b4c4df09c21ad435c836903020f661b588070d750dae29a85150ffd0da61b4871b0d750da627086b909be1ad437a81b3080e14d439083d90a2a01e407787b10ffe113c1b4836b09050f6627086b909be1ad437a867905c6006421c83d88e431e74359471b89c21ae426f86b50dea06cc20385151002006403b87ef0f7d06ce35881b30d6a0d1421086b10e3606cc35a84df068a1c8410786b9101214bc2584721868a0c0c184862d052a03bc40181168e371ac40d986b5068a108438d82fb0d6206cc35a83450dea185c402471b8d6206cc35a84df068a1c8431687fd0e361ae42e1880d05060bf43c987f30a961ada38dc56f0e3617123fec6b103661ad431686f509be1ff435c87c10fe60c042a588118506203e3c986b68ffb14542d082830f820c02390c6b103661ad4408862d868a185e21b8418836706cc2da86bb10161ae410784e106060a0c14a829300560fd42d085070b2506ce30b81b30d6218b43fe86bb0e421ae4107880e903b14f42d5480f8d72170c407481b87121112379c6f3005920660c2812d102b145424e47fd891a16fc35c8515093a04b440a8185027e1ff42534817805e059a40ac1ef0eab1ff42ba462d89c21ae431686bb0e431c843aa4813834a)) (q (ReplayFast.packedGroup 6 0xdcc1ba83a90651231607b8710918700640c648c18032062a443c1eb00691e3e038841a86fb08541be474989d61d22268c4d10f1d142624785088f3f12543cf460d898a18322abc557110d22fe2ae84ba847f096c11f480d83c62032456c3d11159210602088408ee31dc401a4877808221da45ec2b10e711e9e22f87a6917701a412c823c9173118c3ac48b7834a13fa0fdc1510471074617482ed03a207ea45ac2c30b6517be2f78132823b124c08e476f8aa61dba0ebc5470b5a075c3f6439b873e0e6c23c48b3836a07ea458c465055616ba457c48d098a1c2a456c31906a1047608e849c9157031417448a9800e02ea453c5af01ce104a377c5c30ddd229629787c68bd314ec2f44471851611c23bcc2850ef1228e15488a18a8e16b244fc2850b4122761c8844491370de42224899817209fa44bc50d09391d3e1ba874f06ed225615e889501961baa44ac025057a0954110823904f609f409480c9027a05cc1804893841e162a284c50909dd08b62cc822c912308f4434823a911f0024026488d852e0a64015482b83a220aa445c3b301ae00aa444c55507ad221e26e888582ae12ca3cbc51f0f2d220e16685b48ec3168c237c46f05d10df615886e90ec208a2066c0cd01750c4e1be831291030fe426d837090ff01c411d484b8ac2212a43ec55d0b6521ee290828b0b4121e62a584fc90ef03cc03a487580e2090242cc16503d62162439c53d0b5921c61f8858880271764009486f85a616d2436c38f0a9e13f2071c5630b75038607080e30b5d15ee2dd857b0b6921ae16985ba90d307a40b2486783ae073c17348658b7a218e2a685b090c30b5413d44b982ae12e242fc54d0b9521760d1828090b70f14252485983c613fa42bc1ed05bd1c060d18700909321242d747178a661c5a15cc54108d503a615c822b01d216ba42ac39d0b3d0f0e1e1830f861e0dea429c057082521462f08623051d213e148827a86d30ad41b4484d8a720ade23185aa847f0554162823e83b30adc0ec85ac9097068c27f48498e6e03e2423c54b103120be01380250a551b8e19983350dc51d3e18a8352884f109c22e87dc837f09f40df82808c630e6431e44bf8b42167c146828b073220ba1f1c2d304f50d5e2248337889a035c1d2802a861b123425f8535094a14d42d583c506ae16b43a780eb097e123428a857308d6175431b863109360f141868397066e117c1f148458bba20fa1abc535097e123428a857306ae126a3a7c1d70e9d210e2b385ba908303cc039483f878a03ac370483d8872195241dc54b0965122e1fb848a907308342c7483783aa1b822fbc5f7014920d618c83d1069d20ce159882a906314cc2d6482f87c6008c31c482d886a1fda02cc42900b11b9e21986e6882312942ca8410905714ec2d64829893217b43c587e388a2146c2cf45ed88a60a242d14499850e11c628e85a0864b10dc3fb41438932050c2534317862e0e8c19243df8bda064a06fc47308e2037c08183df0fc517fe08185e50bfd209e0ad8238904b063c27f41b1850e16840d8826e90470ad415986e08c1b148430647f1842a1fc2410c2870a4216823d9c21505621eca072c3a107f5029607280390149127e24684c5093d18f622a85e10c79016620b84110076016240fc5dd0dc2118c40283bd0fd711443f5847689db101401c841288cf13b40c943c788ce0f1a402c4631009206626d8744902f0d1425d449189261244002480d8252069a405c6a305461a0a404c80708411cee21b873a900f0d3401a40a38146112202dc22b03b217d402d4805877a11c2307c0a50c1e064a0f9c5750ae607cc1ed4801833613fa28bc51707be15ca3ffc54b09611fee15285ae8fef01a420d47f380d208ea3f8c2b104551ede15a82b30df517d62fa87b68fd7040c3f1c5e10bfd1f7e14282e68fab069429443db87be0f6c37d46618faa1984128864e8fab0924123864c8f9f0c5c22547c1816613f23cac4db09611d063ca87408f7f0a9415886768f2b16bc38d87e28eab14c427747498fa2143424d47418d0a1cfc33a4727891e126a390c5150a1a1b5238dc2b10b5d1c6633986d30f2a1a0a386c57b0afe13f2325c70d0d911926037823a8c8f06ec27f46438b3612a4116c40f0459190627e86290a5918ee1c8831a8c5313f40e085048c1b04c438c40238c52008a016c6410059180632086008bcb190c2f245e18c861782302c6470c0917d632385f48c17192c31d46038c9618322f7c64b0c0517b6324860a805b17bc01645e58bda00b2011c5e50045177e2ef80228bc31784011470f88521f7a37fc48d0fa91bd629887268c1309743e945b98b7e16e22f8c42b0f5517ae00c809e875b0e3c281400f801e0afc16080350c1217c42f5820f0e2a13741d685908de70d3425d46ef890e1204089843e8c5f04341854609801e0b0c35d85eb0b861acc2f884dd05820afc01a82a10eca18222f5c6b9001e0b0c35d82a10bd616b2315c38f0abe13f22f5c00f05861aec15f82c1006a14cc35b852f0bd5182639986b08be3003c35a82c30d760afc1608035054216b4297853d0d6e17ae1c7872f04f2141223fc01906e9003e148800e882b105435c400f84c2003a082c3450841003e082830308fe003a082c2910bd6170c13081048bd70fac00745e9856e16b22f3c0190141174e26986a48aef) (ReplayFast.packedGroup 6 0x21124f3c25504711dce2e181130ee5045607680c9022927961fc84330901278e2e183f9086620e44c2848093c30af413d49d38b9e274c38944318caa10c435249df926608ea4eec3f700551936126824f0c9918e634986e90d01056e324815a892f018400643e7892e12921b0c42106c2106a1cbc38f11bd0d76067844c86b7175431c835b06ba0e5c1f340fd81fa1bea4edc663048e19d24ecc5350b59271e4e384448af70b0c2bd49c38172270c38249d7867a0c6a1c2c449088a02c41c2802a93ab1f2c22249d3889e226a19bc0b90e0a06fc19b827c93a302dc0df89d086cf26141b349d186ae09f21b3c48706ce12124e7c91f130b115c4c249cd886a219a4e5c8ad084127262a88528938f0e2c00649c5871600d246ec02911b9270e22683a5111a25d613e827f03ca06a21b2c035016e113218bc36312be113c1b2831712bb1ec435c4365875e0d92244c51f0b3d0d9618e832b09b625721b1c95f075e0ca4004832b06ca0d8c3c3844f11a2113422c8975138602ec07684890b8227024bac95f075e0ca446884590f0e1134004832b06ca0d8c227831d138602ec01880ed091225d4386856c92eb12f43e889750b8627024e1c95f075e1e1c46884590056262c18e84bd0e921ada3dfc7bf101527064c38688937f16d44dec47b083126ee33481470cf126e61f883d6936f091c33c442d8d4a10b435946dd8dba0914123866492e306ec13d490f888a11241d1890e862f136c26e831682bb25c40ae8034936b069414049b392ea26c624786b6935f075c37d48af8d6a19a435b88af0cf125c64b88034934b15344ac456d89fa26942b649ad82c208e24bbc977083526ae03280349353168c2cf869f0a161a4c39886a080a7014c3f840878472021c12042ed818a0bb2405c80b0d29269e34782a50d392626079842090f303cc22347b990f21ee44c4868c8403065c10081c88e070854123870288571a3422f868a84e71ac4215865483a709cc13881d3032524be2a685b68ff302bc006430786060c1c13387f8826724bc09942a3854619e201ec03d00190a8e1518696934b13f40f3850293471c6c34949a18d1e1c6c33f499f829e04aa09ac135025526762b2899b832e13fa4ccc0b50019265e29a85aa8d0b1a1415386748e070ac438141a1834213fa4cac007034d264622480ab016a26440154993815e112243cc6a30d321e7434d4317862e21e42734991900200320adc239001a056c01a498f856219e24c6c3af088914d64c685350a661b3a4c6c6d10a7a1b524c5c19d0a051ea629887a893131e7434549878e621a5a4c2c4590055260e35b86bb10e61ad24bec03112f926060f685b0875b066c1d6803492ff010c006497d80660b824bdc7210b3d25e63768034885310a4352497791b2111a16ec03305b9138e2e3858f09c5259e01f896692eb1c8424d436386c60ea4195429f804e00a414f4973827207224b8c19f025525be16a896d85ae00d24b5c5c30b1d25a607a844692cf032c05d49658a1615d2492c2c91249258e363845f0d7d258636c86c308be1b2a4afc7870889257635b87910d71256e22283d30b612566015895787121f024aac4ff0a4602cc478c88d11e1254e0f482de90cf170c433453f828a14fc253448b8b86122a4a8c20f09ba062a1d0c32306e20e8418d48e5826e23923b9c3f90ee501b60368420929f04ec110494d80ce00d24a5c78706e1252611b84ba928f0b6c01a490d89be24324a2c203030521d60a88874921b159c486487585b621d24a1c34d12830b3c1688034927f1c5425d493d858e0b14403493b869612ea49cc25b0e5524de0ac825b09ba23143f3493580de1082499c2c7058a00d2498c5610abe00d2497c6050bbd24b61c881a69013095c3f4405d82c2202201bc03700b924ae1bf83d707520c6a051c73104e2113c0514929825a0a0c1104927896605843b849258b9616c2491c2050b1924860ef82128573150c15c474d84ba1d322c3c5870afe072214dc29d053600aa48fc449088a02c448ec389005519de33b8653048a193a33bc24f049219da48dc2a307bd06860d08034852b0a54149802a923316b439b8548922f153c2a88034922b130426a866e922709ec13e8911833a243e058802a921b0d0c25a490b891a130424d4897891e225a1efc24507bd242606b829e920f071c0e28220920b1064210843700e5231611e84b7118a12ca481c3d312031134210844511ff033c46c48fd807a01ca0d3c50309fa079c0d348fb83ca069a1c6c00b071a06a247cc3890056116405584488e3f137c38f48f780de090247ac00900e923ce2b485ba91b303cc46c4889869a0fc444448f1816209fa3b3c0690ecd230627088c091df051c0a481328b4b0a3445585a490cf044c24443df850a0854398889f09321ce4138826f073e0304285878b10ce04841ef45f78bee1e2a476c5590b6123ae2708592914301b400642b385662282072c3cb01c923a602f800c91cf06ec108478182aa1e02472c1530311238e0b084b2915f14f445744c38662130c3a948e1874a0e4a46fc44d088a033c05d48dd804a116a46dc5150d25236602080ba91af234c2268445019e23561d5845a91a70f2c1d083fe91a31e1c2268445019e0ebc22d48cf82aa08e2294c1a30a51233616c85b29197158c2d845b38aca16ca464c353118f))) (q (q (ReplayFast.packedGroup 6 0x225c33c8797018e06dc35a85df0662181447784a88ec7113c06443618b6a16c41b088ed0ab600d21b0c0f701ea0d84226475183721be634486b70a1a153644f869686c30d844e545378222121a23cc2d50faa00320dcc0150a9a06e42bf85b088eb16fc2d841b988ea009400a854d08f205fc01385370df226440dc46f98ff2112223ac537002a26942a6880109fa26741c8800d08ea112223cc537002a153437c8027004a11e427e81a50e0a0e4400646f9802a15344d28649833a255229bc537002a153432488dd0b7e22d427f85b711f60b340dc46498d2e14dc22780150e621a243248027019e035c489870110da25b2353c0630019192646e89a48a6f219400a41cf8a6e1fb40e78574885f10bc359463791361422313c43904ca012c08785e68c4716842cf8613836e031c1ce863c802b005435d414f829e25122ecc337001916a60d2812a8b0f11442cf40158d6a00542c0c30d0d7115f618686c28aa30cb43a84199833204e42c34015802a1aea271c19d04fd122644c800c890307742c7444383ca09f21f2c9670891056e0ad84188643001c026430784c204ec0c141fb84b607460fd864900190316353845f0d51030e06281d0802b00540618306862f148424e81b70b410c1e35a85ab0a7a1ada00ac6b50642030c3ac801505da16bc359868900f320841f240158642030c00a80790b5e0a8417e86890ff61a5a17ec20f04c2170c0bcc29b060501e61fb807882d7114424441358a4a0bf2061c0c3097a1ad43cf86b68193173c35b40c3818602cc29285810afe141c19084bd017a032434485a10b3e0a1c359846308ca11444d786b48193261424380c90891030e09a8321002a05ac0bc80c308921114057891c818712f40bf86b3001a1ad40dc80c30892111434b80f501da0e2414d85d6837321b41004179802a1384190813502d605fc25e844f02f2168c2cf81b90a3e1a2414486b308c611944ca8389115a110c01580d500860c1c4d78962860f018c220841882ff002c49641798642113c2d1801509c204d40b58283001a04dc4368351060e009c06780d504421134130817902fe138c095430780560e244ac870d0a5e15f42d6844d0542236418384210f7105ae18b816b130a00ac4c98985113a111437688f90901140e0bb861089030034100c0350aa206820cbc5c30c7d04d61908197002a237444e81350a06003209ac19b100214bc34486e90cf2054409a4197832e0c8400a85a9027600a414d8481040225e22d4c89d097a140c006819b100204d4297813f0b5a1fb44d3450388921bb405a8035122e266a0cbc44f032d072600680630835065e00a83210276082c3c481c9032e21b401a89c10903170c085863e88eb02d44368034864311d42928507064111d600a82fd123e005417e84750afa05f40bf8481004e2562240c02b111a03541104475802a003c00a82fd0a06068c23a85c7002a138417e85a907120eac226858f0a9e12022d4c02b09c602c422644e3871e13ec1fd84e28a0711e424fc3890a05120605b803488f323c40154475802a0bf44e7416b87ee05aa17ec29704160674117c13b039107f60cd897282e30e444eb40c385da21ec0eb8362802b1ad433481fd0186005417e86970b5614bc11786b30b561514176860d0b5e0f9434482a102e10f962f687b6873f11dc1b3c63707c908be013895683fb030c00a84e706aa15bc25e81450d6621ec17687590b5e0aac370846b0c6e11d20b8c29b02e21baa061c2fd09ce0fe403c801501861a5c3b1822e82e3244413d40c3897a1fec0a283f900f21a24176860d0b561d642d7852f05420aac37085dd017a02cc0158801037e067405c86f90019005600a86b480f3148c18b816a802b19a403c84e7002a091c12886b30cf2195422f83250d6100562b783670c1a0bb425e814506aa1acc22f846308ca1ac4370846b0bba1764309863708a607f41f285a3018611e4211842f002a19540b887f71375056e12a8341067a24cc0ad43678c1a0bb425e81450d660d8e23184650dc21774229828d0b450c862cf844f123d01e6273848d05fa0d8c03c4145828a151c3f642bb873e126a03cc4bd00f108be1fc85c3045e149441c422f805604441b3416b8a460e2422b83b480f30bb40eb860d07f211b4246835500f205ac12682510d2e195441e886682d716b4297873707f205ac35884690dc2177405e80b302da1a5c2e18839130a188a0b6c28d1156168a0b5c5ad0a5e1cdc23684070866120407c822f0d2e036c070867905d21064141828508360d0419e868900de003401a82cf102501e624685a901d61fb43858143094a0f1441f80f9005a01e419986e30816189c190859b093e08640b6816b05750bb628f8855121505ae306884506420a3424f85a302d60bb2311c02b0bc30e241da44818b860fe421989e3090214944c24363897a0c743d6836288eb17741f2845301fe11d217ec5e10d6d08be0a384a905fa08ba2f0c4e7097a27a433789eb112e1d242e7879302620e7406385e10c461e2c2d585af0a820ae43db82ab051d27ae3e884bd0a1a225c3a485cf0f2606dc097844f073a031c0bb80230f16184431a83c10e2613cc2a182b9032211a423282850d7e1b1c34e843307f2170c24043c187820c3a4f4c4bd0a7a16ac3cfc8970e92173c3c9879f03ae21cc0db839d018e) (ReplayFast.packedGroup 6 0x172c3a381210e0200d20dec1bd03510ee6032896c8623274401a42cb899e2642138c4cf09a61ab2090c1210596159430782710b7216ec17bc2a101471a2434b8679042a028a138c4ed0595028e14280a284571a2435b86970cf20a1410a824502da1684288851304e217dc11542cb82420b2c2ad85bb0542183c2dc81d48597255c29782cb0242255c29789590d121acc35a86b70db6142c414859f0c6e15cc3d7863308a20c441dc837a82430b5420b82d5005e00cc2dd85b5110e079c2e582f705aa11e42dd852f02420b2e4e986d48243118416a812108f20b2c35885bb005e14bc19b890b098e1f4439084a50ae60cb41f089050d49118648584790d961b2432589d28597242c35a412188c2101c21286b30d120b2c2ad85b90c1e1a5c37c867905460a140908575848a1d82165c2cb0d660ccc276c56512ad118616a847905961acc19984178ab616ea19ac46110a50cce35b86b50d721b6c28585310c8a105431b85750ae60ccc2288453036a0ee42ed42cb880e23cc4ac890b05961be447981e9005e00cc4ca876f0e19075634486970cf20a1410a81d5101d0abe120823904b2190403a40df91a6252a02bc2150fb6126441480df066a11ac02b82af082624b411840df882e1f7402b80df07b61faa090c4eb01bb1ac434b86890cf20a141518245042a05b40d8826f04e21ce409084ed01b9269644f8688831f1adc3e886b50982063a4cec4c109a61aaa25cc4df09712656017803311e21ff2430c8610899264e26d81b893231354338498f8a2a19c21cbc031072d255e4ab85ba90c30f4418c88828bd7099c2f54195832a21824c4c33f06351396272801b06e125ce44e844906a22622261c4c30d7925b612c823a925b05240654925841604ec0c642f785ee0f8a45fc033069a24b449a892490fb0d34258470d8aba1c341c8834f117e1d0c0f1887d0afe13fa386c9130e1a079443e495586f225524acc56911e6255e2d882cb0b95255620a87130d3d23be47780348f87041c3e1494589a61354333492d8ace0132492c8df138a23e400648858ac222123f4c8c50fd1247e467831911b5244e2b0850492230b5c4e84783816e0b5c3c1490b85aa23ca481c34909611e0e01781be85031e0c01a41bf837e0a0247fc1e303ce12ca470c8e10d7123e61e983d10f4923c646d87430e2212ca284c5330a1123be1a486e491c314cc35b48db896e221c25848cf87a60f4425848c389660f5425b438587e2164410682f3130a121a0cac705033e06541c2800c8afb15f435f48b58cb60c3432e48ab81c20ba21b2c365016e0cdc4da800c86cb00bc0188364804b009c012852c8a7b14f435a489982aa062a221c44304fd225616789c89117143435b4205840a062a1ffc37506e60ea41ff4883889a2384224486d859e233a3b4c0690ed11ea61d8832a899313243d44043808e017c021458188f215ec01a43e78b021ad20dfc1bf03510cce19983e68e030b5c2da457b85ae15ea23cc47901721c022bdc0b7136a00bc2bd836587220d9223cc565034611e440ac3910a09201e46e88548fab16bc2d582a10a5e1f522c0c5810d751efe059896a83bf06340c481df02cd16ce16585b288ff10e41fc847e85330a6444a4643899a190a262c4c103ad051626281448a7f125429f4767899e205223cc56508f10c1e10483068b9b10dc3b3416182c2201a1e0c26b0f7d0e561ca83c0871b00cc1c6430f872a0c3a0e3c1c711150b7613388c2819710142e6404d85ba16ea01fc03f01960132432c3b30756164a42ac3b30a592116092800c8cd71d7c335483d907a106a41fc98f0d1120f620c88ad0f2514f635b853d0d7520e622b87ad870211123d0c3f705351e4e22288ff08990b7601882dc8c1f0b642dd41cd866a1eba06ec2e705d2073406e860e85770e7415d4789886a01ca3aac5c111051a761ea89028c8301043d0844d074a112231bc4950ea9188e1c786288c2724942dd43df871e19020e7c1cf037200542da85b1054214bc0f686230ac6251c3c486b90d1219e41ef86968bb31c844ea41cf802a073c2e081b90bb21b4434e87790d1d176600a81cf0b8206e423685d90d7214542a645d98bb21a4c46d87350b42184c48545d98b3e168c46d8515050a1a820e7c1b9039e17643c9852f0c471c842cf844f0d7218dc35b41cf8372176400a87ad0aca14bc25e86b5006a036c344895d0d72126428a87350b42242c0e785730c46031c1ed4825889e2572400c5150d711ee6130813704411eb60dc85d90f2700543c985ba8f3f082418047938b960b2c3c4c2cd006917660dc85d90d6e1d4635c86b50e9314c44e945d9837200542b1838f0bb21c2e32085df876611122ecc38f002a158c27e457b85ae1762076c0ed00690d861c7836106ba1bb20ccc29703310d86059886c83ab0a1444f826f0a0e20920dcc1d5002a15ec00a81d50b7e0d840dc87d10d6e12f435885bf0f261a2414186b50bbe19a432187770cf1177e2df84bd09c2083c13085df05920c0a321c247028e085432145038a5e1c2a1e1c0c70c79063e2e787490f26143444b839d0506031c0db827b0f16063c31984f1078613ca0eac75103721f4435b84bd0e92173c1ce85cf089e1e4c25e8897036e031c286826b13a611141bc84f3023e075428181908c0b1c1446e89c28bbf173c35286b10f26)) (q (ReplayFast.packedGroup 6 0x142c44f87490d1d023e05a804d0b8216f40478035023603cc2dd841b0a5e11ec4aa8444815f035c026806d016a02dc01a80b9019a02bc1e88445089e16f44bd40cd819a013206bc04d0b8216f406b80e30d3e1052071c0e30231048633282510ca5046602685c10d2d038e06b80e3009a16f4076c693050a1052071c0d70a16269206bc6b701c601342de80d70d7e1d2436140d781c6035c1db804d0b8216f423686b50d721a5c36d850b0a621bd423040e38d6e035c2b3804d0b760a8443585c10b7a11b435c86970cf2142c12285a508e2191431e839d0f21035e036891100690336169886b07a60f544df844480db01b44c085b4816b01342248861137901b6036804d0b8216f401780b505b2183c29781eb11ee03344aa88de819b01342de80b50c1e079c1f18283082902d602685c1016a08aa05dc689123619e205ac06d009a16f401782d512160cdc2dd852f015e0cb405a86d50d9e131c3e884a4816b01342de890b005e01b416a8337015e0cb42dd852f01761b4424a86db094902be02684210f121062036c06d0c1e07ac16c802f00660aba036c0af009a17042de846d019a02d403640cd809a16f406686c301761b02066c04d08da16f42e080af016902ee32283d9089e0a0c0ca40b58d6e1ad434b86db0d72142c37a85310ae6073425f40af809a1704485856911e6183c15081d480e71a2433c869712361ae2036c68b0d861a6448d867a80af0c641a7404d80e6015c036869d0b760134164861301c6023c0e7803111a202bc2108901126a01a41198381079605fc1b8801b0176112446e890908b614ac06a80b48177006c4b380cd017620bc05ac58d02f60882057c69d0b760b24047803106820f440bf88df088a11343c9800711ba24244b380af023222ec12c8221012e05d4434408f806222fa026c05700da01cc34e85b1009a16fc047838f0dda237442a84fc811f015c03680730d3a16c402685bf0e42023c4808379016a1ad435b86370d7102d6036805700e61a742d8804d0b7e023c480838b083210842dd82ef05e200c405a8437120a210447e800708922374110878d027902d620c84210882018c25d800d0962054c274408f80da0f442ec407380da0484039833505a6210c169818e80e701b416b805701da106421080d711a201b401886e5016a001c039808f01121f4435b86b5098214344078929093903b606b806d00ae048419683d507a20d1c1e685bb0f9a111422682c3037223740588279016a116c1d9858d042204dc09580dd827e1bfc35a40d780ae234403680310242210c1a685670e8e23bc21084190f9a02d4003893f024a01cc258808f01120664110827706ad02d6302800c809b1a74026406d80ae048401a80b500da0b6c038875701b9028e217865480db015c05a88d1024200d42bd80a303e60b340a580ed02fe05c42dd852f0db6235c118832d00da240421084e5001a0e24079844908b6035c06a87b884631d4c35a417f888220f2076c57b00ce03b4210897306a2237442a817e83e7048401a80b501ba15ec17b40a3816a048401a857b0ffa0d8415082cd014503b60338518816b015c090803501da01c4210832d0836046c2dd81f30a5e1f44118833d110602d40068875122a129435a423187721102076c057024200d408d85bb0b6a07cc2b585bf01da08aa0f9c057024200d408d851109a5046e07b80f510c21082076c121082e00d2071c38f0ac60e5c22680af0f81015e076811b00ae158c071838f0c46141447d8007072d015e08d80ed0242015c1b082310592052c2dd852f0db61ad43598689006a1ae42f680db0fda145c24c85150e6a04740f98132846304840768057128e03762dd885f0b69015e1b280ed09d6046c06e842500ad052e2df892e80af0b8c09086b30d621a2433c80350d6a085406d84c1091a166c2f6814b0952129c207840b0a5e08c439282ad0b7e015c35c414b880a100c0a581490e0e032c371845d084e17f42528103077e11da06ec4250d66037434486790d2e0a8c142857486cb046c07681210ffa157401a82a1059a07520b1c12902c50d864a387fc866b0b4c07183650069046e076811b05af158c1b087cc8237046c16b81210069046e07683650242038c01a40ed82360cd407687770b7e13b2076c6b1066a0f9408d80ed066511d616e812502cd03b60e786b70d6a1f4433c86890b7e048428686430cd2167c2d0820f089e0a0c22284490c7e1dec07643e582360cd416186b10d6a1f4433c800f066619a42df84cd0a0616da19ac11b0d6e11d435c83350a2200c42b387470b760bc4177848f0f621d9c227812d07ca0882288c6b7024200d416685bb0a5e274a19ac47502421f341488567066a00d223ac55308e9134e2dd85b50aa6172a08dc11b0df10c464a385b48237046c090886b05a616d42e585590621046e08d86f884571a24151822a8237046c3584335816e0b5c13e411b866a109408d44178f0602dc005888282371acc34b86790d6e1ad40c7880f0b9e13044b780c702350cd637c86b1082e10942a985bb05421acc35b86970cf225bc122816d0236173c26a84d3089e19a43528705138e054c486411b876e1adc407850d0b9e123c393828b089e114438289c70bba008c3c5811b0c6a032c18783350e2620dc27944ed86661ac2230c4bf0ae50cce19986b2882f) (ReplayFast.packedGroup 6 0x1712021c261004a046c1d38221120e215400487a90086080c0be817302f6230c04b88790069010e13087b90602075402181cf0abe141400788fa839f073c4898034808703d402141d584c20c043dc800d06360d240e7850512d21c420e7c8fb03ca07361608034837703c44be88f08373197c12486828333108420d83450881064626e820f0309063e49988088317148c1fb85888313056426e883a82eb121c24283f9087d051e0a386fe82e30d0c3ca4167873207da0aac4b90069053e0dd82128297002c01483b1034d04d634582150cf5049612c87f282331c6c20687f081af10e400c80d681fb16ac0ed85ae81e71d642a283c50955037e09a89ce81bb20142ff847281af0fe42708374819b083c27087f480c7019c0318281001902d639d881900ce1c52049c45f009a1a0a046c04d0d4501ee02686ba80cb09fc13d80f510ad018640583c10d09017e4678392802f0b9c17481f101f9002613380190012052c00b84df032a2394030802b00be083c4a882dd00ca00d40838097008e023419f884480cb0fd40bf85550762163202fc14b00c200ac00c801709be099c0ca8065008e02d401a817f075e017c21c834301be1112032c14b00c200ac00b82670032137c472807b00ca0cfc0064065802e099c00c84df11ca003402f8019002e137c21c80df1311018600b84df00c9005e1338017065a03b410780dd1181005e02f80170126011c0a5811900c200cc21c800904ce006400a80f30316033416e81250eae086c04685c50f31005e0a5811900c200cc00482670032046c00b801501e600a41f4818b019a0b741b887290e9a049417a80d682970024133804b021a005a08cc0090032099c0838097005e005407982dd019a086c16387c281e7083c076c04d07cd0336133801908ea062a030c05f086e10e4133801900c2011c01a811b0406005401a818b110e078c06683f50b1a0ec41b840cd81be013407983330bbe1402030c061002a00d4004801904ce025c101817104360b72046c26700322494046802a80c30064133806100be024c08d84390032005404680df001a0c8c22283ab06e1023600c83f506e201ee191800c80bf00241338019013a1dd402f85eb008e041c046806100f6033408c801501d9046604680090bd6041c00c826709be065401a40ed8e9e0dcc1ff83a9124a00aa066c0090032099c04e80470bd6041c046806100f6017c3ba800d067e0c6400a844511aa1d3a03dc07b083d0236046801900be0054066820900560fa41c0898d06ed033604680090032099c04e8015008e017c0c582dd024a003409d833b074200aa046c05f0032137c1a1837507d200ac032c13b04120b72030c137029e00d202fc267009604342f34041860e00aa004c04100120056026801480130104004801900be00c4033806100162322030c00904ce017c08385e70082019400c821f03bd017e020800904ce006402f85e70296023401a834106760f54076800700c2059c0c5820f05fe0bcc2db83e6811b00240a5804104ce006410182dd031604dc0aa80cd00c601ee19e800c80bf010400482670032011c0258083011a00f402f837306760cf401a807b04062262046c00b026e1dac01a80ed0682231a02fc03d06460a6c015820902e9010600482670032137c0ca8041006a0d0c0a58375008e0f3c3a5874500f5010626f826700322394004805f01ee041c00685e7067e012c1ba837307520a6c3cf802a8013099c00c811909be23940048031031e064414d40098032099c08c84df032a0134044808d086e10e401a834300820a6c00481890441002614d84df032a00d41a1878500f60024194830b06e20fbc2e240418232137c00c804102fd06560ab82030315064602f800d067e0e820c7c0890232137c133801911ca02341108171006a017c07b800d06020cfc0c4c173096d05fe1a183e906e1010608c84df04ce00644728323075e003402087870895046602683e7011a099c00c820f09c2230416e812502ea0a6c09b817f001a0c8c1f3801909c20fd408c837082ff099c00c806107ce13841fa8119026e0dc41d883e7041e16340c581eb02cd05d60b8818b060208dc0b34171806600bc101818b0e860c020a5c2670032179c1ba8373021a0ea408dc29b129e00aa08cc267003204640318341067a019c006876d0069046613380190232062c16e8125019a18240308155006a0cec07640cd82ce00cc01780cc8233083c1f340f38afa1b12076c00d00f6038e09b81510311035e18e87870762069c2c986db136503361a9800900f502ee07b82e0816b017c0838016815f253420d4073827e12d2036c19109e501360368073119601b4039804d10c61ae2047c5250c8e162a026c06d00e601342c080af016a023c2d980cc816b233418840af8b0202d2039c06d00e6013441c85630b7a0f7a039c04d0b7a1ae402685c10d2e01b403980af016b1de434440af88f20cd2047c0bb0d2d01ce026806d0b8216f42c0807280db1adc057804d011e01b43a381cf016a035c2ac83850b6d035e047806d0e8e1d4205ac0af011e01b42d888ed0e12113c4d4406d816a013403680cd806a1d5434b40b5815e023c036831105c608aa057c6b700da023c0578701006a23b435c40af8e0200d4322844f12b5023e35b80d7009a170403680af0d2e01342de808f01da)))) (q (q (q (ReplayFast.packedGroup 6 0x161418241e1854e19e202bc8cf00ad06fe27f88e70b1d06be1bc8034835b0a243db416382a216a20a7c3bd08d60d9a0a3c1e302c504e635484c30d8d04ae1a183ef06e9038e27080e2821314e4370410181961e2a04cc319068e15b2040c3db03ed01fe08488e9013100de080824b00fe00dc040412380de224208cc23512fd02fe05f803481bb223422140bf85a206fa05ac19b0055023624686b4811719bc1868670810b1a6c0468698800f08f4003823881072684369405b89be0ab201dc59f0a2a04aa00ac0bf002a044c21b83d1053600ec4014015802a0a6c05f8437083200ee02680bf080e19e41e2800900fa0cb41a2803b0582046200ac015009a02fc21b84070cf20f14004826300fa00a402d85c503c20a4420c832d068a00ea02dc029017e10dc4c983f500b60a44160811906da0ebc487405b817e02d41fa8993009a02fc21b84070cf20f14004826300fa016c04d808306da0cb401d4083804e23641d183af0895016e1fa8993009a10dc203807d00760cb41ba8085083900ee48a871900760854374871b056200e407483c90003000402d403b8d1e051c3314039842a1ba438d82b10fe2076407483c900b600b401d80390c22166c3f28275035e119a00ac0bf086e03740a780150106106a00ac107017e0d0401a8207067a0d1419689930246043402684370cf200241318015053600ac110890702721a243538915013a0d7c2c6852f0dd21c6200ac0bf0246043421b83f50836022c00a83a3075e25da0a7c993024610dc0a783f506ea022c20e414f821a10dc131829b08b600ac0a782210272107404588d90d4e1f3c1b9414f886e020c20e4123820e185c08cc291067a0d0401a82bf088609ec0cf807481bb02fc30b80bf009a0d141f340bf809a02fa06dc1dd029d02fe05f8679078a01f41718355084a1aec06e80db0d621adc3ec811903b21acc3d3845f0f3a114c2288541057217fc1cf41198d621094359859908be1ccc113841281b7109417180da81bb0b8c06e86b10d66117c3af86890faa079206ec425089e036e35886b30fb2117c07e87db01b902fe21c811307a21dcc2368679078a046406d803507da120c09180bf06ca1f6409a80e88247044c21c8119078a19e423683d101b600d41f68483130a113c01a859f0a0e222c1c783ad06fe01d422640db8536036c16080bf8d12098c10a86bb0fe2076415888bd017e1ba208cc679078a044c21c83d108da01ec131829b07a6072c34482150fe222f415886e901d202fe02787371092026c2f2802d0232012c2fd86110b3600ac09181ad08ce02961378275017e02921e9c2bf04f6077418043c5936e0f121e8c3f308ae120a1e6c30b038607821e2c0090cd10f0630483bf8e2a249a1d4c9490841097e12f8768870f10a435840a9834a06742e880a9070e00aa1a9c02f00620d4c07a400d801a00aa1d0c25702b2202426f88c487330ecc3da85ac86f310d41bc4397926212ea0fcc82b03f10e4e085847d122e25aa1c2c26304550dfe1c8889d131626121bcc3f110cd0dc6035803486df22ec43487f2827b04f411043658f8a1b621b0c84b00690d5e34182470ce5005621b836f06ee0d1400a41e9935a26ac11d40a79142029a03fc101049601fa032c27b00ca03d40f484b286a7250413d41f589ae07d428e879a869f01244bf408d88be023219dc8ff11ce163218ac10b0069038e00c80e307f210e423f8377062a011c24b809c866f0aac45543338b86083c199433581d603e2199c3f911d50b061608570865f02dc375432987ee115c37741718aaa05c2183c4db068a1e8c0828071060d0bfe2e1871510e20bfa188c8770e510c1e38a827900dd0bfe38a8035040e162a17bc13703210bc612f82f085eb155c01a406386960d3403142f180d21caa0e7c02b130a073a177c469114d0496499812485cf0b741bf89b885bb170c14d830506060444106802a85b70d3420c42d98eb2151442d42d7918a08e216ac545065d0b3626e820f112616342e180e481cf039c2d7425b82b21f9c12d88c4800f03dc00342c985da131437d40b985561f5a056c10b090d029e053897e802f092c00b400d815a0032053c0a7001901be037800c808b01140064047808e003203ac0b90019001e00380748503098414042c38a9a1a22156c88505590abe089843909050ab601a855f0ee1034e1d983050606034c0e1802a854701344b0429d927a0b1c25b823700b90a0614e8300812719f4049867a84f30d2c258427782a61c7a119c7d3006908c641f86ba80d701ac006422b8226170c185421b917601a4304805c838b0ecc0e280b30a55084e1808971124208e2024c04900190786182830b03c2084a0f9c15909ba1fa20f8c55f0de5079e167885c81eb09fc13d80f505bd079644e81df8e0a00320edc1a504fd075633e871b0d19073e2e1853683830d2c20c417b84e605ec211841882fb071409e417b84e60d14218412b8c721b62021c043008e05ec0068153026e04ac0e084f9039d05ee021821f02f60c64130817d095a12bc0c28209039f2154222417d82f60c64385417b8086011c00487a902f612ec0a9863b001905ee02180090f5213d427b8047043e0c6c0068153025505ce160827a8087010c083811304c2009408d83a7120e21540b9803312f105ce3dc8261006a073c10183030ffa) (ReplayFast.packedGroup 6 0x1d4c2d58143081200140e940e985620854074871a802f1aec186846d002e101c118868f0cfe0ac410a808301d3076439b80e884630c342368017080e1314118868886c3170c4458261041e01041bd80ad07d908c633c823107890c3635d86b5002e101c24684c1098a0c5c16c8689051e19f40ea821501d1005e35d86b507be0d84344882d091a130416c831705da0c3434b8655050a0a940168337002d0f7e1ef86b486f3089c2e1825506f20fb6283888b122e163a1efc36108da0bb41ec81dd07cd056e219878f02b5077644582550b8607741bd89e487b3130424683170b3e0f0c2d041dd8b860954283888b06f607721dec2550732048c27e84ff071e04a449989e686c3149c35d86890d6a20841a0c28f0d6503e61c783d681d303a407c433d90420a3c33687030cf90cee06087e4852720841474077852601da069c7c701a50abe1f682ae8327141c0c94313909a1b843f185dc85df0f4415ac19d1309039e23482b50b5d0166212868b08561a1c073805883f70cf41a0893303f50a3e2f6836904510866168887e840b042c2e183f90e3908060ab8204815319a405486b683bb1bb422288ad07221084038820100dd06fe26684cb0ccd02fe2e1835b12660c2202fc0b7017e002c02f41b3871211320c9c59f030b113c1e840e1801a09f439781cc818722541e8402d8982075c176848d062e00b407082ab02da06cc1ec402d8982123416c81d7045200b414686190186168a002c59904320bbc37185d50dc218d4189800481cb18ac1b0408f8a0e222c2a584ff09fa023c26d80e5090206fa047c4ff011e162c0ee8210829b152c19d84fe814b17744288607042a0ac445e81d9023a0532010c0c70a2a0db42cb848f092603a419c85f90c06188430584550042064c14782b1014a1fc208fc2b101d20f7a001c78b026618cc001811f03090cee1fc84db06750db6063849d057606dc31e43398dc204241de833881630c94212400d816202cc006411588660fe44f284830892170c08a41c98a9613743de81c8839f0e441b6418b8b86152c26d83f90316023c0e743ff82160c121fec0a3002a10b21fac17109b60d1446d877d0f46266402f437982160b1c18440a184c6043402580a084eb24cc1b341e9926607a211fc06907ea0de411f827487eb10dc36f426d84da20c218dc67d0d1a085418d4277889e1122082c277020a016c42088a107e70e4422643d18dda0f4218dc6cb0cfa015434640998722026418d4001880e1ba4158800087e31a0415189a287d31f9c1f2c6ed12650f0644d850880ab20cc07482b10e361ba43f888490212015420683c086ff0dfc1be43e38cf2091434b4131891e143c09843e18d9220743634131826212720a7c14f08ed013e45d8069027e154421040018fe20004027807d03310f7e0ec891887b7091434143d985d622cc17443d3891e1bda1e8c35f00690f3e2368848879720b432a43c5842a03a442443c18922166a1d7c389001a111a1d6c91709f90ea61c5844482a301342e4400782a2001a049c5a700c216bc042824501250e960af80068747023424e439382220bcc3df437b88ae261414d820d0a4a0e4c185418589e613c42a0837a8307060c0c284e100390e7e2c1857f06050a56148829487370b3427e4399872213f21bcc10706f10a5614a884b0abe07342bb40af886a02ba1b7c1530b51072621a836f03910a5642588b709fa0e3c1c88389039a00d414a85e2821314ec08442fb8e2a12c20fcc4fd0c922472006c0b7122e00320dac1b505f607e43cb831f0c2a124c1c6c5ef09410e0e1f084d10af214ec3d8845308a20bec0da85a086ff20d4222437980ce10dc2f54375889e1bb21b9c0570c522614222424189060ff41e582410a010dbe21a81c086cf26b41b3436d86960c6a1b3c87f00690d96085871486bf02dc224435b87e2121a0c8c29b07ee273202fc44d08920e9402f4187841e061c0c8412784fe110c09343598e6e1b820b9c02f024e05ca15bc541056d0d4e15c85ac85af136c16b41ff82be0b5a087c10f08b2120a073c46901ce1c3a0fcc1f903fd03fe22980fe801b22dc006434387560e6203cc16b00f106b614381ac84bb136c1e0423384ba08ca160c2c108490c6612c836e82e705cc1a940e384b2038a162c2c50f0104ae26d812a84cf137c12d41c784aa277a069c1c701a5052e1d1814a8237098408d405989960cc420880590a8a151c2fa40458d4e01120c3c18704ce0072180c137133d03fe07f84728583028c192842c80af015c25841bd8d4e1082006c00d09fd0116022897e81330d2c04c4127824e06f2120c3cf090504661d983a50a01045e0778116817f00c401780be812b01a43fb84210696250c3f982410fc2025408c85d102c10ab61cd858680031cdc10a8001007109ee152846f0ff509d61a0803483e305640f8818e81d720841644013866211ac009835a8153133429f849505b21f24439881d01d61892006c4fd03460674054803507060e3400641cd857e0732137c20f06b1092e49e83a8847317340924229891a0b641644217841e08aa08ec11d042e08a2090c54b0b1903c6326812080830fc41fb85c305fa0a6c31f80f102221d0c02041678a36059a109c11304b20a4415e83050b86084a11ac2670c5d089e12a83f707e224cc16e4141917a050401c41f78602)) (q (ReplayFast.packedGroup 6 0x98c1c28113040e08341ad8305006a03dc04b86ef00962772002c2270ddd00060008017000a0b8c4a2804900aa032204cc5c304aa089c243810b0e2a092c1b382dd0702222202ac88b0b420a1c14486bb0d6e123c1b682bb056e0da40d6878a800b001426e800104b6174c002816905c6005c4458001094601242d08289050e222c2d086b70cf21aec3528727063e0292024c88b019216840638691091e0aec0df403984aa07fc14e872906ce01bc2af8278804b02cc2a584dd0aae1d943de8279006a01240534017820a01340128689002e1a8c3bc86d8802f153428a8016804b04140008005004a0264283859f089e00e4274844509ea015a01cc04d020a0264283859f089e0094275800509460fa401c846d0d121aec0578679042a0152057c11f0d0102660828825009a009400280d700021a2435d837f0cf100e635d86890cf204d43af831a804b041404c8507004a167c227868900721bb422480af11b2071a01cc1050002001402680990a0e167c22787a9039e1a2407484e9007209541f2823b03fe01ba074c5070b3e113c2d08283004a010c224881b01b300fc08d4099800a013408280d701321a2401c80af88da101c026867901d21aea01cc407000209c435d80af00fa19e40a082b10072263c08e4099800a04140008099104a0c9c31580ab051e112440d8931033613fa057c1170d7502ae31580ab015e10d40898449103615840cd8240815701342e284010bc20a6c0a58235021a012c10180d9015600d20a5c29b0056046c10481fd008d0266026809902960caa082c1050d1208b4283854c845b001408286890a9618ac27e84ff0712066c224844f130d066e1cc822d0056266c0cd8999006908b61cc80ab03421fe20bec54b09ba0dca082c04d09d60004002810502fa08b406886bb0ade00142518679023e1a22068c523053614940598507003e0954013843b0b3e028422783a5027a0f9406881f6845b0414000800502fa152c27e84ff01ae20d40a384ba82fb04140008005031201ec09085070b3e113c00080050cf20dfc34441218a960e6a082c005020a00142b7804d09d6128c34486790d76047e10a811e816b0a6c1318221008e012c05a41178cf211043d9410584aa035c28385230b3e0a6c22783e5073e1d941b340d784aa035c31581e880a318b40824017802e1a82000c00100a2016e40082c280a3013402d800107760b8c08b801500a2001400086e7020a0b2c11641178002016c01280050a0e0954133859f089e16841418053022e0e940be8221111e111401e838f038d045e13382550dce17141f283cd022e1ca2029c2550dda07a2010c5e900410146028846d00a5016e000805b017b1aec039c4150d121ae435b826d0e2d016e039800500020484171805b059608b423686e700a71a2435d80bd0cf2014c32a422d800a000435d8689045a0d141be867880b70004039800500b62094147c449088a00fc0558389023501460288688845b1aec1f885150b3e1684063822d0d1a194421586750d1605ac2f88595037d08b61168135093220cc0738053062619f2090c00500e6035e12a862b1266071c4f389ad06ce21dc0af803507e601aa039c005002a098c0f48073002a001413181e90b9a0004445859f089e0abc35d86b90d621adc3d386b280e718ac002400181ae001400080730242053437c41218242035e28380d682570fe421c8265003224941bb83b10a550486090888b01af01cc161407f87f2136c21c82650032035c472812b067e0a3c023807e824300041fc800509b60484105854b09fe203441d428f8e2a248c01a418b82b2095c16b4073800a0004039801503161b9c44580c90b42113c1418085003608440bfc4db0e2a0bfc3fa882f040e08340158035076205fa108c5c3021605d2042c0cd06ca065a039c001000a170c12a823109b6222c2d08283077e0b1c1ff4001809a001426d8001042201cc1618507051e01842e380050df2152c2c5807b03de1d043ef8084851f1a542158740842300042e380050586141c37c84db0a960624471858b0c8e0842039c001000a211c37c4001800a136c142801507fa00040398051845a04d435d80530cf100060028285002a001435d86890cf21fc432a805100010a16118825d060e10f426d80c9089e096c00d812b04f7071c43b84488463136c12a81ff0ffe05c41df833f00d6071a0ecc84707e904d636286bd0cf604d4410836902d617b415881d90bba0d62116c65f0cb2193c3af865680e71a54328842b0cea1a2c2d587ab0fba14bc196807304590016026800483a7095c00341bf862e2142088c0311152111a013c5c304aa009c088845905ba0d6c49941ad835a0d4a0b6c1bf0d56136433740058d76001435a4017850a1cc40b6827b1042227c28f863c800b001400b848d09820c5c2628689051e074c07382290d2e05b6152816c83a71a6435e8285054a0cdc1e7414386520a6a002c6bb0d6a001400b848d09820c5c16c814308da1a2405e80e705920a242d1833b0cf1050e260848d062e03061a08688817b03a433d408392c6020a002c6b50d761a2400b83e70982123418b828f0d660bb41ec888b04aa0de42e18227041e08341bd84c105da123418b828f07b2143428382d9098a1ac433480e705921b8405e82890c0600ac2d1838901820ed427e831d0a5e) (ReplayFast.packedGroup 6 0x704450401b8016001c4238345033205c400d80f701de20442eb401b8e2a0552005c00709ba002c033806305f5002e00082430016004e0a982f68017002c17a872d008e26644bf400b89ba1d92002c001000a090c00381f30025001600380010486002c014893700f20e9400d8031126e001404e8762806308c40bf8031058e071c16e806b06460cfc44040798106002a014c2750aaa0d343d2805504960b9c037400b8d76001c0058937084a000401480bd050a1a242f6816b1042177403c8737002e027606880d680f30a844118729100a21dc13b4029800e002c0008243126e097400f843b014207a42aa8609005223e44548447015e1d8a014c0a10c1207a4014809d092e23641c5844c8053011c4b38349071624ac22d84468017001c00082430436002c2208029127a1062014c36713ce1ca437e815f00dd002e1838007800e002c1f18000804f0f6c351400b800e002c00080138d2e0934334400b800e002c0008655049e1a5a005c02702d2002c003856f00fa038c4ce86b50d761a5c4518387091a0b6435286b108da02e40094027800e002c0008697049e0f2a005c527000e1ad435d82c30a420302003c0290016001c2e180010486009c3308357002a044c00f8049809208ac184829b05420d0c0c04049841a261402487a10ddd009e00080290486001c00580790106009c2e18207041a2614015817504220be401a8381088e044401f813c80f3245423683790b3e01e42d04083844e170c089848708ae261414d820d070900a6014820f000e170c0008243017e06e406980eb07f2138404140f985360bf40cb897d03da0c52075c007017e034c0008029041e170c121899d003a01042d08283032e09bc085897d05c21d0c0f68183072604b43e8849c81a7141c199801d06c102fe014800b000e000412180150286085a014c007001600a435d4099874e1112014c0010486083c1bc82270052167c22786ee8053170c06683330a5e034c04c85c30fde09bc01489328107168414180828133083c0898217017e115c14d400b800e170c0008243001602643308357002a10d4089801f013f027c03381af040e0c2c184829b05420d0c24540998016001c000882d0132029e33982510cbd02660ee815b09ce009c11385c30002090c2cf85a1089e0a0c2438083040e083417980990056279c1c0811102c9020e2c888a5060501e6046836c80b319e412486548017002c00380010486016403c801d06c206e4003801d0082170c2cf85a1089e0a0c243826f02160a8417085ad03da0e4c29e407980b2170c39e820513ca0ccc47e8907130901660c882168053009c3d6811b007e1122005c007058a026410783790b86167c2d0844f05061bb413782a11305001e0058007005200041ab8661002a05b4041833d13b500a6003800b0ade05a402c8015133a00a435786d30d2a1b3434186c5066217b410a848d0952166c18b879702920402014c425002a267403e80290d8e19f40ea86bd0d5204e40eb87d90792004a02cc00101d6194412486748053020c45c842505c6000403e8015005217b4159836908d617fc30d82ad04a6207c10a82b1036100a6000842b0d16016434385af044a1c3a003c6bb000e000448a8029017a1a240828251052619ba014c6b30002090c344810300520e242918609075900a60148391071e24cc11981c7104e125a014c0f90889001e35986bb0016000412180790d12040c0038117014d001e1c480290a46001c0d3411787220e3c162800706e2071a081c01711721ad2053c0a701f30d7422d40a787ca0c44223407982d2088c21282e3000201f4129861d0c3e180434483690bda040c15688210bb901c633682470cf9002e03c80710002198400a816d0d12002c363833d0d99002e03c80710002198400a816d04861a2435d80f308c6005c044852f0015022605385ac801703a407c800b06a202bc20c84210712019c044829b03420884283812d074503e607c80ae80f301c4344800100f203ae0dc80eb0cfa092432c40eb8bda0da4082824901d619fa082c3690bda196c075c8b901d501e635980710d121aec0798463002e1aec03880150d1203cc2318105022e14bc03c85ac822f002c07480af06a20e2420c8421053602243dc410581f2113422288dd019e02cc0d340f9872222b40de40af889a02bc22240f38e3619e2074c38f089a1bb4057c0cf0f81029e231807880e301c434480010486029c05e8915015e0edc00b854f071e0ef4376844d019e02ca05ec66d04a21962057c9330132279c0f18827027e07ac0918815002e1aec07986b4814f01c434488bb00d2049418c85cd027e04a41db816d08420cb445683d50a0a029a038c0010d1201c44ce82c50132083c12180af0882106420d834703a201bc11b8137030502be1628099076e22ec034825f027e1084196834707aa011c4bf87f9023600a440680a5014f1f4400b86f0814b046440d40998efe071a038c23f03f61384162842100e200d41db83ef013202942978407002e1b1c36683e1098a0cd42d640a58132083c2c683d7105e0e9c1c5811b064200f200bc88b0bda03242d086bb0d6e11441438369002d02662a780f8807300e40f884e8802f1e2c3db8352800b02640024001809a000400b80bc80ab095411e872908420b1c0b04001802e000437c40498b86))) (q (q (ReplayFast.packedGroup 6 0x1aec01380430dba0084047880f0d6e01060118678804f002c00d8945000e1aec000826b002e009c00780c9101e1adc14586a5018e123c3cb80950d661e2c35888b105721e7200dc01b0d75009626d80408037001c2e3800b004a1b74021808f0b42006c33c86b70046011626a86688047123c2cf80c7000209ac39382bb062e008c0bb88510c6a1844153873f0eba0e5408e854300d9010e34b86790e7e19a435986b50c1a05ac0a28362804b000401284bd122a01061df803b85a20ee2012c0b10002005c01284db00be0efa012c00700331a5c33486b30d6a22c40a2860d02d60094114400b801600642e9800101be00e6445846d0b420324019c9b106d900ae22383d10712037200cc00b04ca0064270843907f224941bb898512bd002e0b48007001600ac35d80210ba600c6445800104d6168400780c9051a0a2c33c86b7048a0a9c08e848f112e0aec09940218002005400fc00d00410056000800d002a09fc221827d05420b7c2d6844d01ee14bc00f402b8016099400386bb03e6009a014c13702c5005e000800d03ce005400b4027933a10b434b86a50d66023435a887b02d60b5445881d7059200961b180fe8017002c35d401b800200340108001001a006c13f844304fa0b7c22680f709f6007e1c884f9069e07e2005c00b0ade007a010c1a503b62234291849e803f001c0b486970d6619e4122802d0d6a18b43ad86b08017001c1aa81690ade0c94160818b0015006e000888d000200340d940178002003413e82d10e5e00d200ac001050622342d1880f0a46113c1d7400b8d2e1aec35986b10d6a117c01685af05da0b9415582a9029d001e026800b0012000400a821305c611b416586bb000e1ae433c87b10a2a00842d040158016002400082e30b8a005c00a800104d619a435286b312ba1ae40fa851502d6114c42885a0802f098c14882bd0606036c4f0400b8012002c4a282e3000209ac002800f8192203c35280c70d6e123c18b879710a1002e000800904c60a441718015057a0a6412e8915001601dc40980b3027a2164043400b800209ac44580c90fa2168415d80c7037d00260078000800b000414880e080030134000800500b5001e4db86688003002400280010486005c00380a70cc2002c00f80250f62113c00d827a804b19741288670803f09d437384e9007201540ff80c900de113c1d44007802e11b4002800905c6000400389db06ae00544db801e800f1aec0028009000e000412181e900371ae44ae8375059619a428a86b711c225940b783d2802f002400080170caa094433440178002005c00286890012006c1f386bb00e6035c4038052802f001434485c50d7600240008243002e13a4012807100e603cc044852f004e1ad42598147014a13fc14d852d03860f340dd8178804f1aec165833c804b001400b800909d21aec165800104861fcc15085ad0a5e009449e84b0804b013c35a401784720052005c8b504a2022a004c001002e0164005846d02d20b8c00480050d121aec00fc6b910661264138895d0d4a14542d08289036a18c42bc40178d76007c003800500162024150818f0b5a005c470401f800e063c1db8223001605a4171800100fa20b4129861b000a1a2435d86b9106611ac07386b0802f1bb41c7845908ae0364226400b85c605a40058017003e001413886bb0d1219e438d82a3018a14541c186b2803f002c000801500b1005e005800100b2001400b800700161aec039801f004a141c3f78042804b0e2440d84fd089e14bc01d401f85360cac02181cf0156052c06a80cf0f72011200bc00b000e001435d805100e5002e00380050d76202449c82a10b5e16b4297800b054620c43d886b7089e0f92005c93d1291001e1f380058002002c0028007002e009436e8677003e05f437c402580021b7433b81c90df1007e26e862700fe02cc095401780020014005802700c2001c2e38093002e000436e86770002090c3dd84dd04f21ef4023801f053e0dac1ee8220803f137400f85910b12082c012852a803f21f41fd4017800219dc31680928017002c0028001002e198400a80290226170c00f835704860122014c017000a00044ed800b003701c41ab8679048e19aa00bc00b000a001c000824309ba083c00b85c3003600a400e80410b22164c38a80f90766042c21f848a8053021419980cd05360ecc10887148037170c10784dd0012085c14d83f710ca1bba00bc001000a0164002800b000e005c1078001048610ec00d86bb005214bc38a85ad054220443e14029805200ac1d98098805700a4107800709ba16341d58017059a1112014c007000a002c00b8001048610ec00d801309ba0a6c014882f0a56046c22d813b124a061c048815703ee0b8402b896880530a6c107858d07f600cc4be81ab0bae0434117802a8037083c26e81210166012c08682810136221405d4017800a0054000800500b1002e00280010486002c3308357002a007c00b85c3022610d404f40178002001400580710cc2005400f800704860d5c4ed84a30ade03cc2328463002e0224275854b01d202bc2a483910712072c01a810700ce025c025821f016602d427f400b800e000412184dd041e002c00d85c30dce0074020818d0b22164c2a58715105e0714056401b8002002c00382430026137400d801d0402110416d80350332) (ReplayFast.packedGroup 5 0x19540118131025e0aec42885dd0f1617cc31980110d6202e406582b9078e0c3c27740118cf2001c0bd840703b21a943598011116200da00cc015001603242278001002f1374222835f123e1c543de81de8007031c44586b70d76225c24781b70576000a00ac001001a007c35d80170029003e03d818900410036002888b0b42032401680050012001c005888b0b420b8c000826b001e1adc35d82850cc20102005c04d00160004135800d11161f4400c84150b3e031c18b849b05761774428878b0c66009c29a899713b20e5415582a90e260ce436a40278ce61b4c36c84c90dad0066006888b004e00a401780190d7500be0068038805b11b4019401980160062014c00b001a0b8c000826b0d7602a435a4027800e028c21882730f960452006c3e70002003401389cf052e138a013c0050d76002c00b80428017013400583e6804b113c0f2400b801205a42b780070caa1a5c35d800b0d69006e15f81a3109d002e127802c800f002c00d82cb00621454018801b004e11b400386970cd2167c2d0887b02ce0f0a00dc00b07d600c4014802502d2009c026802f08da001c34b86b10d7619e400d82450b3e04742d0887b0b5a02e41e18109073a0e32018c00b0d7100960128001009a002c40482a1059e0b44015859f089e0f4435d88e10b5900be01384350016001c000804d105a0094373841908360b6c1a58067006a1a9c0ae819f043a04dc2748064804f00a42cf804d0d76009c01786b10062117c3594031800e006c2d7402f80161ae42278029000e013435d8001004e009401885a107820a0c35b83d1005e068c2b0852900ca254c40b84e88063002c35c84cf089e00a402686bb0002009c01281690c5a00c41e885a1034615841418301102a1222014c00b1001009e00080250076001c01380290016054443786bb0cd20b2c01585a10b3e1ae435880c70d66001c22f87330d2e03f4155828b010100ae28380e50e4100a612c8001117601a410c805c804f009412c800b0002202439182f110da056415082d305a21aec01a85af0b5a0a8c297853309761adc1a48029092d0096076800b809a002a00dc1e10d2d002e00580250036000402489450002113c015888b08da009a012c01b0016009435d80070dba011c26d8679008a012c2cf8507029a222a025c44f000e1a5c15383f9087216b42978483021e03ec17482eb0b3a07bc2c680b300461ada023c001008e01262d180c90506003422182ef04fd011e22788af0057003401540258002006c00580250002245402385a301920a0c00680c3056a09fa023c46d0002113c061888b004f00cc2d0401b8016006c4a280070b8e)) (q (ReplayFast.packedGroup 4 0x114001400180020fac0014001809a002400080050192113c00b4005800a003c00440058016083c00184bd04c2001c00e818d124a00240ca801300020a440028975035205cc03a884f0e2a240c478400b800200240b88557039a0cbc01a40098a4e000e02680030192003422786bb0d6e0f0435c40038006001c005800d0022002413480150b3e113c000800708920f44222803f10960e24483852c802b000c0088007001a0024134800b0002141c015884b016e06142d1828301ea076c0ce81e5027a113406a891c8013000400485a10b3e0a0c22781e50dda250440940098002002c283802b109602dc168827d050606142d14003801a002420a80c902d2000a004c0010016006c00480250b3d0026000800b0036002400680150032141c015884b016e06142d1828301ea09f40ce81e5089a03dc4c2838907220d3c22d401b826e0dba00cc0070002095c391880903a621dc16888f5007a006420a8283024e088200cc1590002001c391880905a221dc1d08397106a113200ac169002a0324006800308290056006800b000220042d0859f0506113c1e8856102ae068c1808443127601d2008c0010016006c0c98294801b005444585a1019200b40068007003203c400a888b001605ec2d080c9018e000413586b70d76000c44b848f0e4e) (ReplayFast.packedGroup 0 0x2)))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok2436434 : (runProg 6 (evenMask 217) (s2436434,get4 s2436434 0) p2436434).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit123444.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H3_R1_H4_R1_H4_R1_H2_R1_H3_R1_H1_R1_H1_R1_H2_R1_H3_R1_H1_R1_H2_R1.H1 := by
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
  have Z17 := (m.upC 0 0 [16, 32] (by decide))
  have Z18 := (m.lowC 0 0 [1, 2, 4, 8, 16, 32] (by decide))
  have Z31 := (m.upC 0 1 [8, 16] (by decide))
  have Z32 := (m.upC 0 1 [8, 32] (by decide))
  have Z33 := (m.upC 0 1 [16, 32] (by decide))
  have Z34 := (m.lowC 0 1 [1, 2, 4, 8, 16, 32] (by decide))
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
  have Z263 := (m.upC 5 0 [21, 37] (by decide))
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
  have Z379 := (m.upC 8 0 [10, 12, 0] (by decide))
  have Z383 := (m.upC 8 0 [10, 0, 40] (by decide))
  have Z396 := (m.upC 8 1 [9, 10, 0] (by decide))
  have Z399 := (m.upC 8 1 [9, 12, 0] (by decide))
  have Z405 := (m.upC 8 1 [10, 12, 0] (by decide))
  have Z417 := (m.lowC 8 1 [9, 10, 12, 24, 40] (by decide))
  have Z448 := (m.upC 9 1 [8, 11, 13] (by decide))
  have Z450 := (m.upC 9 1 [8, 11, 25] (by decide))
  have Z453 := (m.upC 9 1 [8, 13, 25] (by decide))
  have Z459 := (m.upC 9 1 [11, 13, 25] (by decide))
  have Z469 := (m.lowC 9 1 [8, 11, 13, 1, 41] (by decide))
  have Z474 := (m.sepC 10 (by decide))
  have Z480 := (m.upC 10 0 [11, 14, 26] (by decide))
  have Z484 := (m.upC 10 0 [11, 26, 42] (by decide))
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
  have Z524 := (m.lowC 10 1 [11, 8, 2, 26, 42] (by decide))
  have Z525 := (m.lowC 10 1 [11, 14, 2, 26, 42] (by decide))
  have Z526 := (m.lowC 10 1 [8, 14, 2, 26, 42] (by decide))
  have Z527 := (m.sepC 11 (by decide))
  have Z552 := (m.lowC 11 0 [10, 15, 3, 27, 43] (by decide))
  have Z553 := (m.lowC 11 0 [9, 15, 3, 27, 43] (by decide))
  have Z554 := (m.upC 11 1 [10, 9, 15] (by decide))
  have Z555 := (m.upC 11 1 [10, 9, 3] (by decide))
  have Z556 := (m.upC 11 1 [10, 9, 27] (by decide))
  have Z557 := (m.upC 11 1 [10, 9, 43] (by decide))
  have Z558 := (m.upC 11 1 [10, 15, 3] (by decide))
  have Z560 := (m.upC 11 1 [10, 15, 43] (by decide))
  have Z563 := (m.upC 11 1 [10, 27, 43] (by decide))
  have Z564 := (m.upC 11 1 [9, 15, 3] (by decide))
  have Z566 := (m.upC 11 1 [9, 15, 43] (by decide))
  have Z569 := (m.upC 11 1 [9, 27, 43] (by decide))
  have Z574 := (m.lowC 11 1 [10, 9, 15, 3, 27] (by decide))
  have Z575 := (m.lowC 11 1 [10, 9, 15, 3, 43] (by decide))
  have Z576 := (m.lowC 11 1 [10, 9, 15, 27, 43] (by decide))
  have Z577 := (m.lowC 11 1 [10, 9, 3, 27, 43] (by decide))
  have Z578 := (m.lowC 11 1 [10, 15, 3, 27, 43] (by decide))
  have Z579 := (m.lowC 11 1 [9, 15, 3, 27, 43] (by decide))
  have Z580 := (m.sepC 12 (by decide))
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
  have Z633 := (m.sepC 13 (by decide))
  have Z641 := (m.upC 13 0 [12, 5, 29] (by decide))
  have Z642 := (m.upC 13 0 [12, 5, 45] (by decide))
  have Z647 := (m.upC 13 0 [15, 5, 29] (by decide))
  have Z648 := (m.upC 13 0 [15, 5, 45] (by decide))
  have Z653 := (m.upC 13 0 [5, 29, 45] (by decide))
  have Z661 := (m.upC 13 1 [12, 15, 5] (by decide))
  have Z664 := (m.upC 13 1 [12, 9, 5] (by decide))
  have Z667 := (m.upC 13 1 [12, 5, 29] (by decide))
  have Z668 := (m.upC 13 1 [12, 5, 45] (by decide))
  have Z670 := (m.upC 13 1 [15, 9, 5] (by decide))
  have Z674 := (m.upC 13 1 [15, 5, 45] (by decide))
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
  have Z714 := (m.upC 14 1 [15, 12, 6] (by decide))
  have Z717 := (m.upC 14 1 [15, 10, 6] (by decide))
  have Z720 := (m.upC 14 1 [15, 6, 30] (by decide))
  have Z723 := (m.upC 14 1 [12, 10, 6] (by decide))
  have Z726 := (m.upC 14 1 [12, 6, 30] (by decide))
  have Z729 := (m.upC 14 1 [10, 6, 30] (by decide))
  have Z735 := (m.lowC 14 1 [15, 12, 10, 30, 46] (by decide))
  have Z739 := (m.sepC 15 (by decide))
  have Z751 := (m.upC 15 0 [13, 11, 31] (by decide))
  have Z755 := (m.upC 15 0 [13, 31, 47] (by decide))
  have Z758 := (m.upC 15 0 [11, 31, 47] (by decide))
  have Z760 := (m.lowC 15 0 [14, 13, 11, 7, 31] (by decide))
  have Z763 := (m.lowC 15 0 [14, 13, 7, 31, 47] (by decide))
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
  have Z792 := (m.sepC 16 (by decide))
  have Z795 := (m.upC 16 0 [17, 18, 0] (by decide))
  have Z798 := (m.upC 16 0 [17, 20, 0] (by decide))
  have Z804 := (m.upC 16 0 [18, 20, 0] (by decide))
  have Z808 := (m.upC 16 0 [18, 0, 48] (by decide))
  have Z821 := (m.upC 16 1 [17, 18, 0] (by decide))
  have Z824 := (m.upC 16 1 [17, 20, 0] (by decide))
  have Z830 := (m.upC 16 1 [18, 20, 0] (by decide))
  have Z840 := (m.lowC 16 1 [17, 18, 20, 24, 48] (by decide))
  have Z845 := (m.sepC 17 (by decide))
  have Z849 := (m.upC 17 0 [16, 19, 49] (by decide))
  have Z858 := (m.upC 17 0 [19, 21, 49] (by decide))
  have Z866 := (m.lowC 17 0 [16, 19, 21, 25, 1] (by decide))
  have Z872 := (m.upC 17 1 [16, 19, 21] (by decide))
  have Z873 := (m.upC 17 1 [16, 19, 25] (by decide))
  have Z876 := (m.upC 17 1 [16, 21, 25] (by decide))
  have Z882 := (m.upC 17 1 [19, 21, 25] (by decide))
  have Z894 := (m.lowC 17 1 [16, 19, 21, 1, 49] (by decide))
  have Z898 := (m.sepC 18 (by decide))
  have Z900 := (m.upC 18 0 [19, 16, 26] (by decide))
  have Z902 := (m.upC 18 0 [19, 16, 50] (by decide))
  have Z905 := (m.upC 18 0 [19, 22, 50] (by decide))
  have Z907 := (m.upC 18 0 [19, 26, 50] (by decide))
  have Z913 := (m.upC 18 0 [16, 26, 50] (by decide))
  have Z916 := (m.upC 18 0 [22, 26, 50] (by decide))
  have Z921 := (m.lowC 18 0 [19, 16, 22, 2, 50] (by decide))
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
  have Z950 := (m.lowC 18 1 [16, 22, 26, 2, 50] (by decide))
  have Z951 := (m.sepC 19 (by decide))
  have Z952 := (m.upC 19 0 [18, 17, 23] (by decide))
  have Z953 := (m.upC 19 0 [18, 17, 27] (by decide))
  have Z962 := (m.upC 19 0 [17, 23, 27] (by decide))
  have Z976 := (m.lowC 19 0 [18, 23, 27, 3, 51] (by decide))
  have Z978 := (m.upC 19 1 [18, 17, 23] (by decide))
  have Z980 := (m.upC 19 1 [18, 17, 3] (by decide))
  have Z984 := (m.upC 19 1 [18, 23, 51] (by decide))
  have Z986 := (m.upC 19 1 [18, 27, 51] (by decide))
  have Z989 := (m.upC 19 1 [17, 23, 3] (by decide))
  have Z990 := (m.upC 19 1 [17, 23, 51] (by decide))
  have Z995 := (m.upC 19 1 [23, 27, 51] (by decide))
  have Z996 := (m.upC 19 1 [23, 3, 51] (by decide))
  have Z998 := (m.lowC 19 1 [18, 17, 23, 27, 3] (by decide))
  have Z999 := (m.lowC 19 1 [18, 17, 23, 27, 51] (by decide))
  have Z1000 := (m.lowC 19 1 [18, 17, 23, 3, 51] (by decide))
  have Z1001 := (m.lowC 19 1 [18, 17, 27, 3, 51] (by decide))
  have Z1002 := (m.lowC 19 1 [18, 23, 27, 3, 51] (by decide))
  have Z1003 := (m.lowC 19 1 [17, 23, 27, 3, 51] (by decide))
  have Z1004 := (m.sepC 20 (by decide))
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
  have Z1056 := (m.lowC 20 1 [22, 16, 28, 4, 52] (by decide))
  have Z1057 := (m.sepC 21 (by decide))
  have Z1065 := (m.upC 21 0 [20, 29, 5] (by decide))
  have Z1067 := (m.upC 21 0 [20, 5, 53] (by decide))
  have Z1069 := (m.upC 21 0 [23, 17, 5] (by decide))
  have Z1071 := (m.upC 21 0 [23, 29, 5] (by decide))
  have Z1074 := (m.upC 21 0 [17, 29, 5] (by decide))
  have Z1077 := (m.upC 21 0 [29, 5, 53] (by decide))
  have Z1086 := (m.upC 21 1 [20, 23, 5] (by decide))
  have Z1089 := (m.upC 21 1 [20, 17, 5] (by decide))
  have Z1091 := (m.upC 21 1 [20, 29, 5] (by decide))
  have Z1093 := (m.upC 21 1 [20, 5, 53] (by decide))
  have Z1099 := (m.upC 21 1 [23, 5, 53] (by decide))
  have Z1102 := (m.upC 21 1 [17, 5, 53] (by decide))
  have Z1103 := (m.upC 21 1 [29, 5, 53] (by decide))
  have Z1105 := (m.lowC 21 1 [20, 23, 17, 29, 53] (by decide))
  have Z1110 := (m.sepC 22 (by decide))
  have Z1113 := (m.upC 22 0 [23, 20, 6] (by decide))
  have Z1116 := (m.upC 22 0 [23, 18, 6] (by decide))
  have Z1118 := (m.upC 22 0 [23, 30, 6] (by decide))
  have Z1124 := (m.upC 22 0 [20, 30, 6] (by decide))
  have Z1126 := (m.upC 22 0 [20, 6, 54] (by decide))
  have Z1127 := (m.upC 22 0 [18, 30, 6] (by decide))
  have Z1129 := (m.upC 22 0 [18, 6, 54] (by decide))
  have Z1130 := (m.upC 22 0 [30, 6, 54] (by decide))
  have Z1139 := (m.upC 22 1 [23, 20, 6] (by decide))
  have Z1142 := (m.upC 22 1 [23, 18, 6] (by decide))
  have Z1144 := (m.upC 22 1 [23, 30, 6] (by decide))
  have Z1148 := (m.upC 22 1 [20, 18, 6] (by decide))
  have Z1150 := (m.upC 22 1 [20, 30, 6] (by decide))
  have Z1152 := (m.upC 22 1 [20, 6, 54] (by decide))
  have Z1153 := (m.upC 22 1 [18, 30, 6] (by decide))
  have Z1155 := (m.upC 22 1 [18, 6, 54] (by decide))
  have Z1156 := (m.upC 22 1 [30, 6, 54] (by decide))
  have Z1163 := (m.sepC 23 (by decide))
  have Z1168 := (m.upC 23 0 [22, 19, 31] (by decide))
  have Z1170 := (m.upC 23 0 [22, 19, 55] (by decide))
  have Z1176 := (m.upC 23 0 [21, 19, 55] (by decide))
  have Z1181 := (m.upC 23 0 [19, 31, 55] (by decide))
  have Z1184 := (m.lowC 23 0 [22, 21, 19, 31, 7] (by decide))
  have Z1186 := (m.lowC 23 0 [22, 21, 19, 7, 55] (by decide))
  have Z1187 := (m.lowC 23 0 [22, 21, 31, 7, 55] (by decide))
  have Z1189 := (m.lowC 23 0 [21, 19, 31, 7, 55] (by decide))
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
  have Z1229 := (m.upC 24 0 [26, 28, 56] (by decide))
  have Z1231 := (m.upC 24 0 [26, 16, 56] (by decide))
  have Z1235 := (m.upC 24 0 [28, 8, 56] (by decide))
  have Z1312 := (m.upC 25 1 [29, 17, 9] (by decide))
  have Z1313 := (m.upC 25 1 [29, 17, 57] (by decide))
  have Z1315 := (m.upC 25 1 [17, 9, 57] (by decide))
  have Z1316 := (m.lowC 25 1 [24, 27, 29, 17, 9] (by decide))
  have Z1322 := (m.sepC 26 (by decide))
  have Z1328 := (m.upC 26 0 [27, 30, 10] (by decide))
  have Z1334 := (m.upC 26 0 [24, 30, 10] (by decide))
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
  have Z1382 := (m.upC 27 0 [26, 31, 59] (by decide))
  have Z1384 := (m.upC 27 0 [26, 19, 59] (by decide))
  have Z1385 := (m.upC 27 0 [26, 11, 59] (by decide))
  have Z1392 := (m.upC 27 0 [31, 19, 11] (by decide))
  have Z1393 := (m.upC 27 0 [31, 19, 59] (by decide))
  have Z1394 := (m.upC 27 0 [31, 11, 59] (by decide))
  have Z1395 := (m.upC 27 0 [19, 11, 59] (by decide))
  have Z1396 := (m.lowC 27 0 [26, 25, 31, 19, 11] (by decide))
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
  have Z1426 := (m.lowC 27 1 [26, 31, 19, 11, 59] (by decide))
  have Z1428 := (m.sepC 28 (by decide))
  have Z1430 := (m.upC 28 0 [29, 30, 20] (by decide))
  have Z1450 := (m.lowC 28 0 [29, 30, 24, 20, 60] (by decide))
  have Z1451 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
  have Z1453 := (m.lowC 28 0 [29, 24, 20, 12, 60] (by decide))
  have Z1454 := (m.lowC 28 0 [30, 24, 20, 12, 60] (by decide))
  have Z1457 := (m.upC 28 1 [29, 30, 12] (by decide))
  have Z1468 := (m.upC 28 1 [30, 20, 12] (by decide))
  have Z1476 := (m.lowC 28 1 [29, 30, 24, 20, 60] (by decide))
  have Z1477 := (m.lowC 28 1 [29, 30, 24, 12, 60] (by decide))
  have Z1479 := (m.lowC 28 1 [29, 24, 20, 12, 60] (by decide))
  have Z1480 := (m.lowC 28 1 [30, 24, 20, 12, 60] (by decide))
  have Z1481 := (m.sepC 29 (by decide))
  have Z1485 := (m.upC 29 0 [28, 31, 61] (by decide))
  have Z1490 := (m.upC 29 0 [28, 21, 61] (by decide))
  have Z1491 := (m.upC 29 0 [28, 13, 61] (by decide))
  have Z1496 := (m.upC 29 0 [31, 21, 61] (by decide))
  have Z1497 := (m.upC 29 0 [31, 13, 61] (by decide))
  have Z1502 := (m.lowC 29 0 [28, 31, 25, 21, 13] (by decide))
  have Z1508 := (m.upC 29 1 [28, 31, 25] (by decide))
  have Z1509 := (m.upC 29 1 [28, 31, 21] (by decide))
  have Z1510 := (m.upC 29 1 [28, 31, 13] (by decide))
  have Z1512 := (m.upC 29 1 [28, 25, 21] (by decide))
  have Z1513 := (m.upC 29 1 [28, 25, 13] (by decide))
  have Z1518 := (m.upC 29 1 [31, 25, 21] (by decide))
  have Z1519 := (m.upC 29 1 [31, 25, 13] (by decide))
  have Z1531 := (m.lowC 29 1 [28, 31, 21, 13, 61] (by decide))
  have Z1534 := (m.sepC 30 (by decide))
  have Z1535 := (m.upC 30 0 [31, 28, 26] (by decide))
  have Z1538 := (m.upC 30 0 [31, 28, 62] (by decide))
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
  have Z1593 := (m.upC 31 0 [30, 27, 15] (by decide))
  have Z1609 := (m.lowC 31 0 [30, 29, 27, 23, 63] (by decide))
  have Z1610 := (m.lowC 31 0 [30, 29, 27, 15, 63] (by decide))
  have Z1612 := (m.lowC 31 0 [30, 27, 23, 15, 63] (by decide))
  have Z1613 := (m.lowC 31 0 [29, 27, 23, 15, 63] (by decide))
  have Z1617 := (m.upC 31 1 [30, 29, 63] (by decide))
  have Z1620 := (m.upC 31 1 [30, 27, 63] (by decide))
  have Z1621 := (m.upC 31 1 [30, 23, 15] (by decide))
  have Z1623 := (m.upC 31 1 [30, 15, 63] (by decide))
  have Z1626 := (m.upC 31 1 [29, 27, 63] (by decide))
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
  have Z1644 := (m.upC 32 0 [33, 34, 0] (by decide))
  have Z1647 := (m.upC 32 0 [33, 36, 0] (by decide))
  have Z1653 := (m.upC 32 0 [34, 36, 0] (by decide))
  have Z1661 := (m.lowC 32 0 [33, 34, 36, 40, 48] (by decide))
  have Z1670 := (m.upC 32 1 [33, 34, 0] (by decide))
  have Z1673 := (m.upC 32 1 [33, 36, 0] (by decide))
  have Z1679 := (m.upC 32 1 [34, 36, 0] (by decide))
  have Z1687 := (m.lowC 32 1 [33, 34, 36, 40, 48] (by decide))
  have Z1693 := (m.sepC 33 (by decide))
  have Z1705 := (m.upC 33 0 [35, 37, 49] (by decide))
  have Z1715 := (m.lowC 33 0 [32, 35, 37, 41, 1] (by decide))
  have Z1720 := (m.upC 33 1 [32, 35, 37] (by decide))
  have Z1742 := (m.lowC 33 1 [32, 35, 37, 49, 1] (by decide))
  have Z1743 := (m.lowC 33 1 [32, 35, 41, 49, 1] (by decide))
  have Z1744 := (m.lowC 33 1 [32, 37, 41, 49, 1] (by decide))
  have Z1745 := (m.lowC 33 1 [35, 37, 41, 49, 1] (by decide))
  have Z1746 := (m.sepC 34 (by decide))
  have Z1752 := (m.upC 34 0 [35, 38, 50] (by decide))
  have Z1754 := (m.upC 34 0 [35, 42, 50] (by decide))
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
  have Z1798 := (m.lowC 34 1 [32, 38, 42, 50, 2] (by decide))
  have Z1799 := (m.sepC 35 (by decide))
  have Z1800 := (m.upC 35 0 [34, 33, 39] (by decide))
  have Z1803 := (m.upC 35 0 [34, 33, 3] (by decide))
  have Z1823 := (m.lowC 35 0 [34, 33, 43, 51, 3] (by decide))
  have Z1824 := (m.lowC 35 0 [34, 39, 43, 51, 3] (by decide))
  have Z1832 := (m.upC 35 1 [34, 39, 3] (by decide))
  have Z1833 := (m.upC 35 1 [34, 43, 51] (by decide))
  have Z1837 := (m.upC 35 1 [33, 39, 51] (by decide))
  have Z1839 := (m.upC 35 1 [33, 43, 51] (by decide))
  have Z1842 := (m.upC 35 1 [39, 43, 51] (by decide))
  have Z1844 := (m.upC 35 1 [39, 51, 3] (by decide))
  have Z1845 := (m.upC 35 1 [43, 51, 3] (by decide))
  have Z1846 := (m.lowC 35 1 [34, 33, 39, 43, 51] (by decide))
  have Z1847 := (m.lowC 35 1 [34, 33, 39, 43, 3] (by decide))
  have Z1848 := (m.lowC 35 1 [34, 33, 39, 51, 3] (by decide))
  have Z1849 := (m.lowC 35 1 [34, 33, 43, 51, 3] (by decide))
  have Z1850 := (m.lowC 35 1 [34, 39, 43, 51, 3] (by decide))
  have Z1851 := (m.lowC 35 1 [33, 39, 43, 51, 3] (by decide))
  have Z1852 := (m.sepC 36 (by decide))
  have Z1874 := (m.lowC 36 0 [37, 38, 32, 44, 4] (by decide))
  have Z1876 := (m.lowC 36 0 [37, 38, 44, 52, 4] (by decide))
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
  have Z1901 := (m.lowC 36 1 [37, 38, 32, 52, 4] (by decide))
  have Z1912 := (m.upC 37 0 [36, 33, 5] (by decide))
  have Z1918 := (m.upC 37 0 [39, 33, 5] (by decide))
  have Z1920 := (m.upC 37 0 [39, 45, 5] (by decide))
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
  have Z1965 := (m.upC 38 0 [39, 34, 6] (by decide))
  have Z1967 := (m.upC 38 0 [39, 46, 6] (by decide))
  have Z1968 := (m.upC 38 0 [39, 54, 6] (by decide))
  have Z1973 := (m.upC 38 0 [36, 46, 6] (by decide))
  have Z1974 := (m.upC 38 0 [36, 54, 6] (by decide))
  have Z1976 := (m.upC 38 0 [34, 46, 6] (by decide))
  have Z1977 := (m.upC 38 0 [34, 54, 6] (by decide))
  have Z1978 := (m.upC 38 0 [46, 54, 6] (by decide))
  have Z1988 := (m.upC 38 1 [39, 36, 6] (by decide))
  have Z1991 := (m.upC 38 1 [39, 34, 6] (by decide))
  have Z1994 := (m.upC 38 1 [39, 54, 6] (by decide))
  have Z1997 := (m.upC 38 1 [36, 34, 6] (by decide))
  have Z2000 := (m.upC 38 1 [36, 54, 6] (by decide))
  have Z2003 := (m.upC 38 1 [34, 54, 6] (by decide))
  have Z2005 := (m.lowC 38 1 [39, 36, 34, 46, 54] (by decide))
  have Z2011 := (m.sepC 39 (by decide))
  have Z2019 := (m.upC 39 0 [38, 47, 55] (by decide))
  have Z2023 := (m.upC 39 0 [37, 35, 55] (by decide))
  have Z2025 := (m.upC 39 0 [37, 47, 55] (by decide))
  have Z2028 := (m.upC 39 0 [35, 47, 55] (by decide))
  have Z2033 := (m.lowC 39 0 [38, 37, 35, 47, 7] (by decide))
  have Z2034 := (m.lowC 39 0 [38, 37, 35, 55, 7] (by decide))
  have Z2035 := (m.lowC 39 0 [38, 37, 47, 55, 7] (by decide))
  have Z2038 := (m.upC 39 1 [38, 37, 35] (by decide))
  have Z2039 := (m.upC 39 1 [38, 37, 47] (by decide))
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
  have Z2078 := (m.upC 40 0 [42, 32, 56] (by decide))
  have Z2080 := (m.upC 40 0 [42, 56, 8] (by decide))
  have Z2170 := (m.sepC 42 (by decide))
  have Z2175 := (m.upC 42 0 [43, 46, 34] (by decide))
  have Z2181 := (m.upC 42 0 [40, 46, 34] (by decide))
  have Z2183 := (m.upC 42 0 [40, 46, 10] (by decide))
  have Z2185 := (m.upC 42 0 [40, 34, 10] (by decide))
  have Z2191 := (m.lowC 42 0 [43, 40, 46, 34, 58] (by decide))
  have Z2193 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
  have Z2194 := (m.lowC 42 0 [43, 40, 34, 58, 10] (by decide))
  have Z2195 := (m.lowC 42 0 [43, 46, 34, 58, 10] (by decide))
  have Z2217 := (m.lowC 42 1 [43, 40, 46, 34, 58] (by decide))
  have Z2219 := (m.lowC 42 1 [43, 40, 46, 58, 10] (by decide))
  have Z2220 := (m.lowC 42 1 [43, 40, 34, 58, 10] (by decide))
  have Z2221 := (m.lowC 42 1 [43, 46, 34, 58, 10] (by decide))
  have Z2222 := (m.lowC 42 1 [40, 46, 34, 58, 10] (by decide))
  have Z2223 := (m.sepC 43 (by decide))
  have Z2229 := (m.upC 43 0 [42, 47, 59] (by decide))
  have Z2230 := (m.upC 43 0 [42, 47, 11] (by decide))
  have Z2231 := (m.upC 43 0 [42, 35, 59] (by decide))
  have Z2233 := (m.upC 43 0 [42, 59, 11] (by decide))
  have Z2240 := (m.upC 43 0 [47, 35, 59] (by decide))
  have Z2242 := (m.upC 43 0 [47, 59, 11] (by decide))
  have Z2243 := (m.upC 43 0 [35, 59, 11] (by decide))
  have Z2254 := (m.upC 43 1 [42, 47, 35] (by decide))
  have Z2256 := (m.upC 43 1 [42, 47, 11] (by decide))
  have Z2258 := (m.upC 43 1 [42, 35, 11] (by decide))
  have Z2267 := (m.upC 43 1 [47, 35, 11] (by decide))
  have Z2270 := (m.lowC 43 1 [42, 41, 47, 35, 59] (by decide))
  have Z2272 := (m.lowC 43 1 [42, 41, 47, 59, 11] (by decide))
  have Z2273 := (m.lowC 43 1 [42, 41, 35, 59, 11] (by decide))
  have Z2275 := (m.lowC 43 1 [41, 47, 35, 59, 11] (by decide))
  have Z2311 := (m.upC 44 1 [45, 36, 12] (by decide))
  have Z2323 := (m.lowC 44 1 [45, 46, 40, 36, 60] (by decide))
  have Z2324 := (m.lowC 44 1 [45, 46, 40, 36, 12] (by decide))
  have Z2325 := (m.lowC 44 1 [45, 46, 40, 60, 12] (by decide))
  have Z2327 := (m.lowC 44 1 [45, 40, 36, 60, 12] (by decide))
  have Z2328 := (m.lowC 44 1 [46, 40, 36, 60, 12] (by decide))
  have Z2329 := (m.sepC 45 (by decide))
  have Z2343 := (m.upC 45 0 [47, 37, 61] (by decide))
  have Z2345 := (m.upC 45 0 [47, 61, 13] (by decide))
  have Z2351 := (m.lowC 45 0 [44, 47, 41, 37, 13] (by decide))
  have Z2357 := (m.upC 45 1 [44, 47, 37] (by decide))
  have Z2359 := (m.upC 45 1 [44, 47, 13] (by decide))
  have Z2381 := (m.lowC 45 1 [47, 41, 37, 61, 13] (by decide))
  have Z2387 := (m.upC 46 0 [47, 42, 38] (by decide))
  have Z2388 := (m.upC 46 0 [47, 42, 62] (by decide))
  have Z2389 := (m.upC 46 0 [47, 42, 14] (by decide))
  have Z2390 := (m.upC 46 0 [47, 38, 62] (by decide))
  have Z2392 := (m.upC 46 0 [47, 62, 14] (by decide))
  have Z2399 := (m.upC 46 0 [42, 38, 62] (by decide))
  have Z2401 := (m.upC 46 0 [42, 62, 14] (by decide))
  have Z2404 := (m.lowC 46 0 [47, 44, 42, 38, 14] (by decide))
  have Z2435 := (m.sepC 47 (by decide))
  have Z2439 := (m.upC 47 0 [46, 45, 15] (by decide))
  have Z2456 := (m.lowC 47 0 [46, 45, 43, 39, 63] (by decide))
  have Z2458 := (m.lowC 47 0 [46, 45, 43, 63, 15] (by decide))
  have Z2459 := (m.lowC 47 0 [46, 45, 39, 63, 15] (by decide))
  have Z2460 := (m.lowC 47 0 [46, 43, 39, 63, 15] (by decide))
  have Z2461 := (m.lowC 47 0 [45, 43, 39, 63, 15] (by decide))
  have Z2473 := (m.upC 47 1 [45, 43, 63] (by decide))
  have Z2476 := (m.upC 47 1 [45, 39, 15] (by decide))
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
  have Z2541 := (m.sepC 49 (by decide))
  have Z2562 := (m.lowC 49 0 [48, 51, 53, 57, 33] (by decide))
  have Z2563 := (m.lowC 49 0 [48, 51, 53, 57, 17] (by decide))
  have Z2565 := (m.lowC 49 0 [48, 51, 57, 33, 17] (by decide))
  have Z2567 := (m.lowC 49 0 [51, 53, 57, 33, 17] (by decide))
  have Z2594 := (m.sepC 50 (by decide))
  have Z2615 := (m.lowC 50 0 [51, 48, 54, 58, 34] (by decide))
  have Z2616 := (m.lowC 50 0 [51, 48, 54, 58, 18] (by decide))
  have Z2618 := (m.lowC 50 0 [51, 48, 58, 34, 18] (by decide))
  have Z2619 := (m.lowC 50 0 [51, 54, 58, 34, 18] (by decide))
  have Z2626 := (m.upC 50 1 [51, 54, 34] (by decide))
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
  have Z2658 := (m.upC 51 0 [49, 55, 59] (by decide))
  have Z2659 := (m.upC 51 0 [49, 55, 35] (by decide))
  have Z2661 := (m.upC 51 0 [49, 59, 35] (by decide))
  have Z2662 := (m.upC 51 0 [49, 59, 19] (by decide))
  have Z2666 := (m.upC 51 0 [55, 35, 19] (by decide))
  have Z2667 := (m.upC 51 0 [59, 35, 19] (by decide))
  have Z2679 := (m.upC 51 1 [50, 55, 35] (by decide))
  have Z2680 := (m.upC 51 1 [50, 55, 19] (by decide))
  have Z2683 := (m.upC 51 1 [50, 35, 19] (by decide))
  have Z2692 := (m.upC 51 1 [55, 35, 19] (by decide))
  have Z2694 := (m.lowC 51 1 [50, 49, 55, 59, 35] (by decide))
  have Z2695 := (m.lowC 51 1 [50, 49, 55, 59, 19] (by decide))
  have Z2697 := (m.lowC 51 1 [50, 49, 59, 35, 19] (by decide))
  have Z2699 := (m.lowC 51 1 [49, 55, 59, 35, 19] (by decide))
  have Z2700 := (m.sepC 52 (by decide))
  have Z2713 := (m.upC 52 0 [54, 48, 20] (by decide))
  have Z2721 := (m.lowC 52 0 [53, 54, 48, 60, 36] (by decide))
  have Z2722 := (m.lowC 52 0 [53, 54, 48, 60, 20] (by decide))
  have Z2725 := (m.lowC 52 0 [53, 48, 60, 36, 20] (by decide))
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
  have Z2754 := (m.upC 53 0 [52, 55, 49] (by decide))
  have Z2755 := (m.upC 53 0 [52, 55, 61] (by decide))
  have Z2758 := (m.upC 53 0 [52, 49, 61] (by decide))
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
  have Z2782 := (m.upC 53 1 [52, 55, 37] (by decide))
  have Z2783 := (m.upC 53 1 [52, 55, 21] (by decide))
  have Z2800 := (m.lowC 53 1 [52, 55, 49, 61, 37] (by decide))
  have Z2801 := (m.lowC 53 1 [52, 55, 49, 61, 21] (by decide))
  have Z2804 := (m.lowC 53 1 [52, 49, 61, 37, 21] (by decide))
  have Z2805 := (m.lowC 53 1 [55, 49, 61, 37, 21] (by decide))
  have Z2806 := (m.sepC 54 (by decide))
  have Z2807 := (m.upC 54 0 [55, 52, 50] (by decide))
  have Z2808 := (m.upC 54 0 [55, 52, 62] (by decide))
  have Z2811 := (m.upC 54 0 [55, 50, 62] (by decide))
  have Z2813 := (m.upC 54 0 [55, 50, 22] (by decide))
  have Z2814 := (m.upC 54 0 [55, 62, 38] (by decide))
  have Z2815 := (m.upC 54 0 [55, 62, 22] (by decide))
  have Z2817 := (m.upC 54 0 [52, 50, 62] (by decide))
  have Z2819 := (m.upC 54 0 [52, 50, 22] (by decide))
  have Z2820 := (m.upC 54 0 [52, 62, 38] (by decide))
  have Z2821 := (m.upC 54 0 [52, 62, 22] (by decide))
  have Z2823 := (m.upC 54 0 [50, 62, 38] (by decide))
  have Z2824 := (m.upC 54 0 [50, 62, 22] (by decide))
  have Z2829 := (m.lowC 54 0 [55, 52, 50, 38, 22] (by decide))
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
  have Z2857 := (m.lowC 54 1 [55, 50, 62, 38, 22] (by decide))
  have Z2859 := (m.sepC 55 (by decide))
  have Z2862 := (m.upC 55 0 [54, 53, 39] (by decide))
  have Z2880 := (m.lowC 55 0 [54, 53, 51, 63, 39] (by decide))
  have Z2881 := (m.lowC 55 0 [54, 53, 51, 63, 23] (by decide))
  have Z2884 := (m.lowC 55 0 [54, 51, 63, 39, 23] (by decide))
  have Z2885 := (m.lowC 55 0 [53, 51, 63, 39, 23] (by decide))
  have Z2890 := (m.upC 55 1 [54, 51, 63] (by decide))
  have Z2892 := (m.upC 55 1 [54, 51, 23] (by decide))
  have Z2896 := (m.upC 55 1 [53, 51, 63] (by decide))
  have Z2897 := (m.upC 55 1 [53, 51, 39] (by decide))
  have Z2898 := (m.upC 55 1 [53, 51, 23] (by decide))
  have Z2900 := (m.upC 55 1 [53, 63, 23] (by decide))
  have Z2903 := (m.upC 55 1 [51, 63, 23] (by decide))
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
  have Z2930 := (m.upC 56 1 [57, 58] (by decide))
  have Z2931 := (m.upC 56 1 [57, 60] (by decide))
  have Z2932 := (m.upC 56 1 [57, 48] (by decide))
  have Z2933 := (m.upC 56 1 [57, 40] (by decide))
  have Z2934 := (m.upC 56 1 [57, 24] (by decide))
  have Z2976 := (m.upC 57 1 [56, 59, 25] (by decide))
  have Z2979 := (m.upC 57 1 [56, 61, 25] (by decide))
  have Z3178 := (m.upC 61 0 [53, 45, 29] (by decide))
  have Z3179 := (m.lowC 61 0 [60, 63, 57, 53, 45] (by decide))
  have Z3180 := (m.lowC 61 0 [60, 63, 57, 53, 29] (by decide))
  have Z3181 := (m.lowC 61 0 [60, 63, 57, 45, 29] (by decide))
  have Z3184 := (m.lowC 61 0 [63, 57, 53, 45, 29] (by decide))
  have Z3211 := (m.sepC 62 (by decide))
  have Z3231 := (m.upC 62 0 [54, 46, 30] (by decide))
  have Z3232 := (m.lowC 62 0 [63, 60, 58, 54, 46] (by decide))
  have Z3233 := (m.lowC 62 0 [63, 60, 58, 54, 30] (by decide))
  have Z3234 := (m.lowC 62 0 [63, 60, 58, 46, 30] (by decide))
  have Z3258 := (m.lowC 62 1 [63, 60, 58, 54, 46] (by decide))
  have Z3259 := (m.lowC 62 1 [63, 60, 58, 54, 30] (by decide))
  have Z3260 := (m.lowC 62 1 [63, 60, 58, 46, 30] (by decide))
  have Z3261 := (m.lowC 62 1 [63, 60, 54, 46, 30] (by decide))
  have Z3262 := (m.lowC 62 1 [63, 58, 54, 46, 30] (by decide))
  have Z3263 := (m.lowC 62 1 [60, 58, 54, 46, 30] (by decide))
  have Z3298 := (m.upC 63 1 [62, 55, 47] (by decide))
  have Z3299 := (m.upC 63 1 [62, 55, 31] (by decide))
  have Z3300 := (m.upC 63 1 [62, 47, 31] (by decide))
  have Z3310 := (m.upC 63 1 [55, 47, 31] (by decide))
  have Z3311 := (m.lowC 63 1 [62, 61, 59, 55, 47] (by decide))
  have Z3313 := (m.lowC 63 1 [62, 61, 59, 47, 31] (by decide))
  have Z3315 := (m.lowC 63 1 [62, 59, 55, 47, 31] (by decide))
  have Z3316 := (m.lowC 63 1 [61, 59, 55, 47, 31] (by decide))
  have Z3317 := (m.bitC 0 0 (by decide))
  have Z3318 := (m.conC 0 (by decide))
  have Z3319 := (m.bitC 0 1 (by decide))
  have Z3320 := (m.conC 1 (by decide))
  have Z3324 := (m.conC 3 (by decide))
  have Z3328 := (m.conC 5 (by decide))
  have Z3335 := (m.conC 9 (by decide))
  have Z3337 := (m.conC 10 (by decide))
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
  have Z3424 := (m.bitC 10 1 (by decide))
  have Z3425 := (m.bitC 10 2 (by decide))
  have Z3437 := (m.bitC 11 4 (by decide))
  have Z3441 := (m.bitC 12 0 (by decide))
  have Z3443 := (m.bitC 12 1 (by decide))
  have Z3446 := (m.bitC 12 3 (by decide))
  have Z3469 := (m.bitC 15 0 (by decide))
  have Z3472 := (m.bitC 15 3 (by decide))
  have Z3473 := (m.bitC 15 4 (by decide))
  have Z3489 := (m.bitC 17 1 (by decide))
  have Z3491 := (m.bitC 17 2 (by decide))
  have Z3500 := (m.bitC 18 1 (by decide))
  have Z3501 := (m.bitC 18 2 (by decide))
  have Z3512 := (m.bitC 19 3 (by decide))
  have Z3517 := (m.bitC 20 0 (by decide))
  have Z3519 := (m.bitC 20 1 (by decide))
  have Z3522 := (m.bitC 20 3 (by decide))
  have Z3524 := (m.bitC 20 4 (by decide))
  have Z3545 := (m.bitC 23 0 (by decide))
  have Z3546 := (m.bitC 23 1 (by decide))
  have Z3547 := (m.bitC 23 2 (by decide))
  have Z3550 := (m.bitC 23 4 (by decide))
  have Z3572 := (m.bitC 26 0 (by decide))
  have Z3581 := (m.bitC 27 0 (by decide))
  have Z3582 := (m.bitC 27 1 (by decide))
  have Z3586 := (m.bitC 27 4 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3599 := (m.bitC 29 1 (by decide))
  have Z3602 := (m.bitC 29 3 (by decide))
  have Z3610 := (m.bitC 30 3 (by decide))
  have Z3611 := (m.bitC 30 4 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3616 := (m.bitC 31 2 (by decide))
  have Z3621 := (m.bitC 32 0 (by decide))
  have Z3633 := (m.bitC 33 1 (by decide))
  have Z3635 := (m.bitC 33 2 (by decide))
  have Z3642 := (m.bitC 34 0 (by decide))
  have Z3651 := (m.bitC 34 5 (by decide))
  have Z3656 := (m.bitC 35 3 (by decide))
  have Z3661 := (m.bitC 36 0 (by decide))
  have Z3670 := (m.bitC 36 5 (by decide))
  have Z3689 := (m.bitC 39 0 (by decide))
  have Z3696 := (m.bitC 39 5 (by decide))
  have Z3716 := (m.bitC 42 0 (by decide))
  have Z3743 := (m.bitC 45 1 (by decide))
  have Z3746 := (m.bitC 45 3 (by decide))
  have Z3754 := (m.bitC 46 3 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3760 := (m.bitC 47 2 (by decide))
  have Z3776 := (m.bitC 49 1 (by decide))
  have Z3784 := (m.bitC 50 0 (by decide))
  have Z3801 := (m.bitC 52 0 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3824 := (m.bitC 54 4 (by decide))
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
  have Z3917 := (m.pairC 1 0 41 0 (by decide))
  have Z3918 := (m.pairC 1 1 41 0 (by decide))
  have Z3957 := (m.pairC 2 0 41 0 (by decide))
  have Z3958 := (m.pairC 2 1 41 0 (by decide))
  have Z3993 := (m.pairC 7 0 41 0 (by decide))
  have Z3994 := (m.pairC 7 1 41 0 (by decide))
  have Z4015 := (m.pairC 11 0 19 0 (by decide))
  have Z4017 := (m.pairC 11 0 26 0 (by decide))
  have Z4018 := (m.pairC 11 0 28 0 (by decide))
  have Z4019 := (m.pairC 11 0 31 0 (by decide))
  have Z4021 := (m.pairC 11 0 41 0 (by decide))
  have Z4022 := (m.pairC 11 0 42 0 (by decide))
  have Z4024 := (m.pairC 11 0 47 0 (by decide))
  have Z4026 := (m.pairC 11 0 50 0 (by decide))
  have Z4028 := (m.pairC 11 0 55 0 (by decide))
  have Z4031 := (m.pairC 11 0 62 0 (by decide))
  have Z4033 := (m.pairC 19 0 26 0 (by decide))
  have Z4034 := (m.pairC 19 0 28 0 (by decide))
  have Z4035 := (m.pairC 19 0 31 0 (by decide))
  have Z4036 := (m.pairC 19 0 35 0 (by decide))
  have Z4037 := (m.pairC 19 0 41 0 (by decide))
  have Z4038 := (m.pairC 19 0 42 0 (by decide))
  have Z4040 := (m.pairC 19 0 47 0 (by decide))
  have Z4042 := (m.pairC 19 0 50 0 (by decide))
  have Z4044 := (m.pairC 19 0 55 0 (by decide))
  have Z4047 := (m.pairC 19 0 62 0 (by decide))
  have Z4052 := (m.pairC 25 0 41 0 (by decide))
  have Z4063 := (m.pairC 26 0 28 0 (by decide))
  have Z4064 := (m.pairC 26 0 31 0 (by decide))
  have Z4066 := (m.pairC 26 0 41 0 (by decide))
  have Z4067 := (m.pairC 26 0 42 0 (by decide))
  have Z4069 := (m.pairC 26 0 47 0 (by decide))
  have Z4071 := (m.pairC 26 0 50 0 (by decide))
  have Z4073 := (m.pairC 26 0 55 0 (by decide))
  have Z4076 := (m.pairC 26 0 62 0 (by decide))
  have Z4077 := (m.pairC 28 0 31 0 (by decide))
  have Z4078 := (m.pairC 28 0 35 0 (by decide))
  have Z4079 := (m.pairC 28 0 41 0 (by decide))
  have Z4080 := (m.pairC 28 0 42 0 (by decide))
  have Z4082 := (m.pairC 28 0 47 0 (by decide))
  have Z4084 := (m.pairC 28 0 50 0 (by decide))
  have Z4085 := (m.pairC 28 0 52 0 (by decide))
  have Z4086 := (m.pairC 28 0 55 0 (by decide))
  have Z4089 := (m.pairC 28 0 62 0 (by decide))
  have Z4091 := (m.pairC 31 0 41 0 (by decide))
  have Z4092 := (m.pairC 31 0 42 0 (by decide))
  have Z4094 := (m.pairC 31 0 47 0 (by decide))
  have Z4096 := (m.pairC 31 0 50 0 (by decide))
  have Z4097 := (m.pairC 31 0 52 0 (by decide))
  have Z4098 := (m.pairC 31 0 55 0 (by decide))
  have Z4101 := (m.pairC 31 0 62 0 (by decide))
  have Z4102 := (m.pairC 35 0 41 0 (by decide))
  have Z4103 := (m.pairC 35 0 42 0 (by decide))
  have Z4105 := (m.pairC 35 0 47 0 (by decide))
  have Z4107 := (m.pairC 35 0 50 0 (by decide))
  have Z4109 := (m.pairC 35 0 55 0 (by decide))
  have Z4112 := (m.pairC 35 0 62 0 (by decide))
  have Z4113 := (m.pairC 41 0 42 0 (by decide))
  have Z4114 := (m.pairC 41 0 44 0 (by decide))
  have Z4115 := (m.pairC 41 0 47 0 (by decide))
  have Z4117 := (m.pairC 41 0 50 0 (by decide))
  have Z4118 := (m.pairC 41 0 52 0 (by decide))
  have Z4119 := (m.pairC 41 0 55 0 (by decide))
  have Z4120 := (m.pairC 41 0 59 0 (by decide))
  have Z4121 := (m.pairC 41 0 61 0 (by decide))
  have Z4122 := (m.pairC 41 0 62 0 (by decide))
  have Z4124 := (m.pairC 42 0 47 0 (by decide))
  have Z4126 := (m.pairC 42 0 50 0 (by decide))
  have Z4127 := (m.pairC 42 0 52 0 (by decide))
  have Z4128 := (m.pairC 42 0 55 0 (by decide))
  have Z4131 := (m.pairC 42 0 62 0 (by decide))
  have Z4141 := (m.pairC 47 0 50 0 (by decide))
  have Z4142 := (m.pairC 47 0 52 0 (by decide))
  have Z4143 := (m.pairC 47 0 55 0 (by decide))
  have Z4146 := (m.pairC 47 0 62 0 (by decide))
  have Z4153 := (m.pairC 50 0 52 0 (by decide))
  have Z4154 := (m.pairC 50 0 55 0 (by decide))
  have Z4157 := (m.pairC 50 0 62 0 (by decide))
  have Z4158 := (m.pairC 52 0 55 0 (by decide))
  have Z4161 := (m.pairC 52 0 62 0 (by decide))
  have Z4164 := (m.pairC 55 0 62 0 (by decide))
  intro h26 h42 h45 h50 h58 h59 h61 h64 h106 h111 h122 h188
  have u26 := negOk (f:=f) (i:=26) (fun eq => h26 ((cell (p:=z) (x:=25) (s:=0) (by decide) (by decide)).mp eq))
  have u42 := negOk (f:=f) (i:=42) (fun eq => h42 ((cell (p:=z) (x:=41) (s:=0) (by decide) (by decide)).mp eq))
  have u45 := negOk (f:=f) (i:=45) (fun eq => h45 ((cell (p:=z) (x:=44) (s:=0) (by decide) (by decide)).mp eq))
  have u50 := posOk (f:=f) (i:=50) ((cell (p:=z) (x:=49) (s:=0) (by decide) (by decide)).mpr h50)
  have u58 := negOk (f:=f) (i:=58) (fun eq => h58 ((cell (p:=z) (x:=57) (s:=0) (by decide) (by decide)).mp eq))
  have u59 := negOk (f:=f) (i:=59) (fun eq => h59 ((cell (p:=z) (x:=58) (s:=0) (by decide) (by decide)).mp eq))
  have u61 := negOk (f:=f) (i:=61) (fun eq => h61 ((cell (p:=z) (x:=60) (s:=0) (by decide) (by decide)).mp eq))
  have u64 := negOk (f:=f) (i:=64) (fun eq => h64 ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mp eq))
  have u106 := negOk (f:=f) (i:=106) (fun eq => h106 ((cell (p:=z) (x:=41) (s:=1) (by decide) (by decide)).mp eq))
  have u111 := negOk (f:=f) (i:=111) (fun eq => h111 ((cell (p:=z) (x:=46) (s:=1) (by decide) (by decide)).mp eq))
  have u122 := posOk (f:=f) (i:=122) ((cell (p:=z) (x:=57) (s:=1) (by decide) (by decide)).mpr h122)
  have u188 := posOk (f:=f) (i:=188) ((endpointIff z 59 (by decide)).mpr h188)
  have u1 := Z1
  have u65 := Z2
  have u6 := Z247
  have u70 := Z248
  have u7 := Z281
  have u71 := Z282
  have u114 := (R u50 Z2541 50)
  have u57 := Z2912
  have u121 := Z2913
  have u123 := (R u122 (R u121 Z2930 121) 122)
  have u125 := (R u122 (R u121 Z2931 121) 122)
  have u113 := (R u122 (R u121 Z2932 121) 122)
  have u105 := (R u122 (R u121 Z2933 121) 122)
  have u89 := (R u122 (R u121 Z2934 121) 122)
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
  have u2 := (R (R Z3917 u42 42) u106 106)
  have u66 := (R (R Z3918 u42 42) u106 106)
  have u3 := (R (R Z3957 u42 42) u106 106)
  have u67 := (R (R Z3958 u42 42) u106 106)
  have u8 := (R (R Z3993 u42 42) u106 106)
  have u72 := (R (R Z3994 u42 42) u106 106)
  have u90 := (R (R (R Z4052 u26 26) u42 42) u106 106)
  have u109 := (R (R (R Z4114 u42 42) u45 45) u106 106)
  have u124 := (R u122 (R u121 (R u90 Z2976 90) 121) 122)
  have u126 := (R u122 (R u121 (R u90 Z2979 90) 121) 122)
  have u211 := (R u212 Z3335 212)
  have u213 := (R u214 Z3337 214)
  have u140 := (R Z3437 u213 213)
  have u148 := (R Z3512 u211 211)
  have u155 := (R Z3572 u205 205)
  have u157 := (R Z3589 u205 205)
  have u160 := (R Z3616 u210 210)
  have u161 := (R Z3621 u205 205)
  have u164 := (R Z3656 u211 211)
  have u171 := (R Z3716 u205 205)
  have u176 := (R Z3760 u210 210)
  have u178 := (R Z3776 u207 207)
  have u179 := (R Z3784 u205 205)
  have u181 := (R Z3801 u205 205)
  have u184 := (R Z3828 u210 210)
  have u185 := (R Z3833 u205 205)
  have u60 := (R (R (R Z4120 u42 42) u106 106) u124 124)
  have u62 := (R (R (R Z4121 u42 42) u106 106) u126 126)
  have good : Claims4 f s2436434 := ⟨⟨⟨⟨⟨(R u1 Z15 1),Z1191,(R Z2062 u72 72),Z3473⟩,⟨(R Z553 u140 140),(R (R Z1480 u89 89) u125 125),(R Z2482 u111 111),Z4073⟩,⟨Z758,Z1634,(R Z2750 u125 125),Z758⟩,⟨Z996,(R u109 Z1880 109),Z2897,Z996⟩⟩,⟨⟨(R u6 Z263 6),(R u90 (R Z1316 u89 89) 90),(R (R (R Z2222 u105 105) u111 111) u123 123),Z3599⟩,⟨Z579,Z1534,(R (R (R u50 Z2567 50) u58 58) u178 178),Z4098⟩,⟨(R u1 Z804 1),(R (R Z1715 u2 2) u42 42),(R u62 (R u50 Z2771 50) 62),(R u1 Z804 1)⟩,⟨Z1043,(R u70 Z1935 70),(R (R (R u62 (R (R Z3180 u58 58) u61 61) 62) u64 64) u190 190),Z1043⟩⟩,⟨⟨(R u65 Z405 65),(R (R Z1374 u89 89) u123 123),(R (R Z2275 u106 106) u124 124),Z3756⟩,⟨(R u6 Z642 6),Z1563,(R u60 (R u50 Z2649 50) 60),Z4127⟩,⟨Z900,Z1777,Z2820,Z900⟩,⟨(R u70 Z1093 70),(R u7 Z1973 7),Z3300,(R u70 Z1093 70)⟩⟩,⟨⟨Z503,(R u90 Z1412 90),Z2389,Z4033⟩,⟨(R u7 Z694 7),Z1586,Z2692,(R u7 Z694 7)⟩,⟨Z942,Z1833,Z2845,Z942⟩,⟨(R u71 Z1144 71),Z2028,Z3376,(R u71 Z1144 71)⟩⟩⟩,⟨⟨⟨(R u65 Z32 65),Z1200,Z2175,Z3501⟩,⟨Z557,(R u62 Z1491 62),(R Z2486 u111 111),(R (R Z4079 u42 42) u106 106)⟩,⟨Z772,Z1638,(R u50 Z2754 50),Z772⟩,⟨Z1001,(R u109 Z1886 109),Z2906,Z1001⟩⟩,⟨⟨(R u70 Z279 70),(R (R Z1344 u59 59) u155 155),(R u60 Z2231 60),Z3613⟩,⟨Z609,Z1543,(R (R Z2618 u59 59) u179 179),Z4105⟩,⟨(R u65 Z830 65),(R (R (R Z1744 u66 66) u106 106) u114 114),(R (R Z2801 u114 114) u126 126),(R u65 Z830 65)⟩,⟨(R Z1053 u69 69),(R u70 Z1944 70),Z3231,(R Z1053 u69 69)⟩⟩,⟨⟨(R u90 Z453 90),(R u60 Z1385 60),(R (R (R u109 (R Z2325 u105 105) 109) u111 111) u125 125),Z3866⟩,⟨(R u70 Z661 70),Z1567,Z2654,Z4142⟩,⟨Z913,Z1784,Z2829,Z913⟩,⟨Z1105,(R u7 Z1978 7),(R Z3315 u124 124),Z1105⟩⟩,⟨⟨Z510,(R Z1426 u124 124),Z2401,(R (R Z4037 u42 42) u106 106)⟩,⟨(R u7 Z704 7),(R (R Z1610 u64 64) u160 160),(R (R Z2699 u114 114) u124 124),(R u7 Z704 7)⟩,⟨Z951,Z1844,Z2850,Z951⟩,⟨(R u71 Z1153 71),Z2038,Z3384,(R u71 Z1153 71)⟩⟩⟩,⟨⟨⟨Z161,(R Z1210 u72 72),(R (R Z2191 u59 59) u171 171),Z3524⟩,⟨Z564,(R u90 Z1508 90),(R u57 (R u50 Z2496 50) 57),Z4085⟩,⟨Z781,(R u1 Z1653 1),(R u62 Z2761 62),Z781⟩,⟨(R Z1025 u5 5),(R u109 Z1895 109),Z2910,(R Z1025 u5 5)⟩⟩,⟨⟨(R u71 Z312 71),(R (R Z1348 u59 59) u155 155),(R u60 Z2243 60),Z3651⟩,⟨(R u109 Z616 109),Z1547,(R (R Z2641 u113 113) u123 123),(R (R Z4113 u42 42) u106 106)⟩,⟨(R u50 Z858 50),Z1754,Z2807,(R u50 Z858 50)⟩,⟨(R u6 Z1067 6),(R u70 Z1950 70),(R (R (R Z3258 u111 111) u123 123) u125 125),(R u6 Z1067 6)⟩⟩,⟨⟨Z480,(R u60 Z1395 60),(R u62 Z2343 62),Z4018⟩,⟨(R u70 Z670 70),Z1572,(R u50 Z2659 50),Z4154⟩,⟨Z926,(R Z1795 u67 67),Z2836,Z926⟩,⟨(R u7 Z1118 7),(R u71 Z1997 71),Z3319,(R u7 Z1118 7)⟩⟩,⟨⟨Z519,(R (R Z1451 u61 61) u157 157),(R (R Z2456 u64 64) u176 176),Z4044⟩,⟨(R u71 Z720 71),Z1620,(R (R Z2722 u61 61) u181 181),(R u71 Z720 71)⟩,⟨(R Z976 u148 148),Z1848,Z2862,(R Z976 u148 148)⟩,⟨Z1168,Z2045,Z3390,Z1168⟩⟩⟩,⟨⟨⟨Z187,(R u57 Z1235 57),(R (R (R Z2217 u105 105) u111 111) u123 123),Z3550⟩,⟨Z575,(R u90 Z1513 90),(R u57 Z2503 57),Z4092⟩,⟨(R Z789 u72 72),(R u65 Z1679 65),(R u50 Z2766 50),(R Z789 u72 72)⟩,⟨Z1035,(R u6 Z1920 6),(R u57 Z2928 57),Z1035⟩⟩,⟨⟨(R u1 Z379 1),(R (R Z1370 u89 89) u123 123),Z2267,Z3696⟩,⟨(R u109 Z625 109),Z1553,(R Z2645 u123 123),(R (R Z4119 u42 42) u106 106)⟩,⟨(R u90 Z876 90),(R Z1769 u3 3),Z2814,(R u90 Z876 90)⟩,⟨(R u6 Z1077 6),(R u7 Z1962 7),(R (R Z3262 u111 111) u123 123),(R u6 Z1077 6)⟩⟩,⟨⟨(R Z495 u3 3),(R u90 Z1404 90),(R u109 Z2359 109),Z4024⟩,⟨Z682,Z1578,(R u60 Z2667 60),Z4164⟩,⟨Z933,Z1803,Z2840,Z933⟩,⟨(R u7 Z1129 7),Z2011,Z3351,(R u7 Z1129 7)⟩⟩,⟨⟨(R Z525 u67 67),Z1468,(R (R Z2461 u64 64) u176 176),(R (R Z4066 u42 42) u106 106)⟩,⟨(R Z735 u111 111),Z1627,Z2736,(R Z735 u111 111)⟩,⟨Z986,Z1852,(R (R Z2885 u64 64) u184 184),Z986⟩,⟨(R Z1184 u8 8),Z2054,Z3443,(R Z1184 u8 8)⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z17 1),Z1194,(R u57 Z2078 57),Z3489⟩,⟨Z554,Z1481,(R Z2483 u111 111),Z4076⟩,⟨(R Z760 u8 8),Z1635,(R (R Z2751 u113 113) u125 125),(R Z760 u8 8)⟩,⟨Z998,Z1881,Z2898,Z998⟩⟩,⟨⟨(R (R u6 (R (R Z264 u2 2) u5 5) 6) u8 8),Z1322,Z2223,Z3602⟩,⟨Z580,Z1535,Z2594,Z4101⟩,⟨(R u1 Z808 1),Z1720,Z2782,(R u1 Z808 1)⟩,⟨Z1045,(R u70 Z1938 70),(R (R (R u62 (R (R Z3181 u58 58) u61 61) 62) u64 64) u190 190),Z1045⟩⟩,⟨⟨(R (R Z417 u89 89) u105 105),Z1375,(R u109 Z2311 109),Z3823⟩,⟨(R u6 Z647 6),Z1564,(R u50 Z2650 50),Z4128⟩,⟨Z902,Z1778,Z2821,Z902⟩,⟨(R u70 Z1099 70),(R u7 Z1974 7),Z3310,(R u70 Z1099 70)⟩⟩,⟨⟨Z504,(R u90 Z1413 90),Z2390,Z4034⟩,⟨(R u7 Z695 7),Z1587,(R (R Z2694 u114 114) u124 124),(R u7 Z695 7)⟩,⟨(R Z945 u67 67),Z1837,Z2846,(R Z945 u67 67)⟩,⟨(R u71 Z1148 71),(R Z2033 u8 8),Z3378,(R u71 Z1148 71)⟩⟩⟩,⟨⟨⟨(R u65 Z33 65),Z1202,Z2181,Z3517⟩,⟨Z558,(R u62 Z1496 62),Z2487,Z4080⟩,⟨Z775,Z1639,(R u62 Z2755 62),Z775⟩,⟨Z1002,(R u109 Z1889 109),Z2907,Z1002⟩⟩,⟨⟨(R (R u70 (R (R Z280 u66 66) u69 69) 70) u72 72),(R (R Z1345 u59 59) u155 155),(R u60 Z2233 60),Z3633⟩,⟨(R u109 Z610 109),Z1544,(R (R Z2619 u59 59) u179 179),Z4107⟩,⟨(R (R Z840 u89 89) u113 113),(R (R (R Z1745 u66 66) u106 106) u114 114),(R (R Z2804 u114 114) u126 126),(R (R Z840 u89 89) u113 113)⟩,⟨(R Z1056 u69 69),(R u70 Z1946 70),(R (R (R (R Z3232 u59 59) u61 61) u64 64) u191 191),(R Z1056 u69 69)⟩⟩,⟨⟨(R u90 Z459 90),Z1392,(R (R u109 (R Z2327 u105 105) 109) u125 125),Z3868⟩,⟨(R u70 Z664 70),Z1569,(R u60 Z2655 60),Z4143⟩,⟨Z916,Z1786,Z2833,Z916⟩,⟨Z1110,(R u71 Z1988 71),(R (R Z3316 u124 124) u126 126),Z1110⟩⟩,⟨⟨Z512,Z1428,(R Z2404 u45 45),Z4038⟩,⟨(R u7 Z706 7),(R (R Z1612 u64 64) u160 160),Z2700,(R u7 Z706 7)⟩,⟨Z952,Z1845,Z2855,Z952⟩,⟨(R u71 Z1155 71),Z2039,Z3385,(R u71 Z1155 71)⟩⟩⟩,⟨⟨⟨(R (R (R Z162 u2 2) u3 3) u8 8),(R Z1212 u72 72),(R (R Z2193 u59 59) u171 171),Z3545⟩,⟨Z566,Z1509,(R u57 (R u50 Z2497 50) 57),Z4086⟩,⟨Z784,(R Z1661 u161 161),(R u62 Z2762 62),Z784⟩,⟨(R Z1027 u5 5),(R Z1901 u69 69),Z2911,(R Z1027 u5 5)⟩⟩,⟨⟨(R u71 Z313 71),Z1354,Z2254,Z3661⟩,⟨Z618,Z1549,(R (R Z2642 u113 113) u123 123),(R (R Z4115 u42 42) u106 106)⟩,⟨(R (R Z866 u2 2) u26 26),Z1760,Z2808,(R (R Z866 u2 2) u26 26)⟩,⟨(R u6 Z1069 6),(R u70 Z1951 70),(R (R Z3259 u123 123) u125 125),(R u6 Z1069 6)⟩⟩,⟨⟨Z484,(R Z1396 u26 26),(R u62 Z2345 62),Z4019⟩,⟨(R u70 Z674 70),Z1573,(R u60 (R u50 Z2661 50) 60),Z4157⟩,⟨Z928,(R Z1798 u67 67),Z2837,Z928⟩,⟨(R u7 Z1124 7),(R u71 Z2000 71),Z3320,(R u7 Z1124 7)⟩⟩,⟨⟨(R Z521 u67 67),(R (R Z1453 u61 61) u157 157),(R (R Z2458 u64 64) u176 176),Z4047⟩,⟨(R u71 Z723 71),Z1621,(R (R Z2725 u61 61) u181 181),(R u71 Z723 71)⟩,⟨Z978,Z1849,(R (R Z2880 u64 64) u184 184),Z978⟩,⟨Z1170,Z2048,Z3424,Z1170⟩⟩⟩,⟨⟨⟨(R (R (R Z188 u66 66) u67 67) u72 72),(R u90 Z1312 90),(R (R (R Z2219 u105 105) u111 111) u123 123),Z3581⟩,⟨Z576,(R u90 Z1518 90),(R (R (R u50 Z2562 50) u58 58) u178 178),Z4094⟩,⟨Z792,(R (R Z1687 u105 105) u113 113),(R u62 Z2767 62),Z792⟩,⟨Z1037,(R u6 Z1921 6),(R (R (R (R (R u57 Z2929 57) u58 58) u59 59) u61 61) u185 185),Z1037⟩⟩,⟨⟨(R u1 Z383 1),(R (R Z1371 u89 89) u123 123),(R (R Z2270 u106 106) u124 124),Z3743⟩,⟨(R Z627 u69 69),Z1555,(R (R Z2646 u113 113) u123 123),(R (R Z4122 u42 42) u106 106)⟩,⟨(R u90 Z882 90),Z1773,Z2815,(R u90 Z882 90)⟩,⟨(R u70 Z1086 70),(R u7 Z1965 7),(R (R (R Z3263 u111 111) u123 123) u125 125),(R u70 Z1086 70)⟩⟩,⟨⟨(R Z496 u3 3),Z1406,(R (R Z2381 u106 106) u126 126),Z4026⟩,⟨Z686,Z1579,Z2679,Z686⟩,⟨Z935,(R Z1823 u164 164),Z2841,Z935⟩,⟨(R u7 Z1130 7),Z2019,Z3372,(R u7 Z1130 7)⟩⟩,⟨⟨(R Z526 u67 67),(R (R Z1476 u89 89) u125 125),Z2473,Z4067⟩,⟨Z739,Z1628,Z2742,Z739⟩,⟨Z989,(R (R Z1874 u5 5) u45 45),Z2890,Z989⟩,⟨(R Z1186 u8 8),(R Z2059 u72 72),Z3446,(R Z1186 u8 8)⟩⟩⟩⟩,⟨⟨⟨⟨(R (R (R (R u1 Z18 1) u2 2) u3 3) u5 5),Z1196,(R u57 Z2080 57),Z3491⟩,⟨Z555,(R u62 Z1485 62),(R Z2484 u111 111),Z4077⟩,⟨(R Z763 u8 8),Z1636,(R (R Z2752 u113 113) u125 125),(R Z763 u8 8)⟩,⟨Z999,(R u109 Z1883 109),Z2900,Z999⟩⟩,⟨⟨(R u70 Z277 70),Z1328,(R u60 Z2229 60),Z3610⟩,⟨(R (R Z602 u5 5) u45 45),Z1538,(R (R Z2615 u59 59) u179 179),(R (R Z4102 u42 42) u106 106)⟩,⟨(R u65 Z821 65),(R (R Z1742 u66 66) u114 114),Z2783,(R u65 Z821 65)⟩,⟨Z1048,(R u70 Z1940 70),(R (R (R u62 (R Z3184 u58 58) 62) u64 64) u190 190),Z1048⟩⟩,⟨⟨Z448,(R u60 Z1382 60),(R (R (R u109 (R Z2323 u105 105) 109) u111 111) u125 125),Z3824⟩,⟨(R u6 Z648 6),Z1565,(R u50 Z2651 50),Z4131⟩,⟨Z905,Z1780,Z2823,Z905⟩,⟨(R u70 Z1102 70),(R u7 Z1976 7),(R (R Z3311 u124 124) u126 126),(R u70 Z1102 70)⟩⟩,⟨⟨Z506,(R u90 Z1415 90),Z2392,Z4035⟩,⟨(R u7 Z697 7),Z1593,(R (R Z2695 u114 114) u124 124),(R u7 Z697 7)⟩,⟨(R Z947 u67 67),Z1839,Z2847,(R Z947 u67 67)⟩,⟨(R u71 Z1150 71),(R Z2034 u8 8),Z3380,(R u71 Z1150 71)⟩⟩⟩,⟨⟨⟨(R (R (R (R u65 Z34 65) u66 66) u67 67) u69 69),Z1204,Z2183,Z3519⟩,⟨Z560,(R u62 Z1497 62),(R u57 (R u50 Z2490 50) 57),Z4082⟩,⟨Z777,(R u1 Z1644 1),(R u62 (R u50 Z2758 50) 62),Z777⟩,⟨Z1003,Z1890,Z2908,Z1003⟩⟩,⟨⟨(R (R u7 (R (R Z298 u3 3) u5 5) 7) u8 8),(R (R Z1346 u59 59) u155 155),(R u60 Z2240 60),Z3635⟩,⟨Z612,Z1545,Z2626,Z4109⟩,⟨Z845,Z1746,(R (R Z2805 u114 114) u126 126),Z845⟩,⟨Z1057,(R u70 Z1947 70),(R (R (R (R Z3233 u59 59) u61 61) u64 64) u191 191),Z1057⟩⟩,⟨⟨(R (R Z469 u66 66) u106 106),(R u60 Z1393 60),(R (R (R u109 (R Z2328 u105 105) 109) u111 111) u125 125),Z4015⟩,⟨(R u70 Z667 70),Z1570,(R u60 Z2656 60),Z4146⟩,⟨(R Z921 u3 3),Z1789,Z2834,(R Z921 u3 3)⟩,⟨(R u7 Z1113 7),(R u71 Z1991 71),Z3317,(R u7 Z1113 7)⟩⟩,⟨⟨Z513,Z1430,Z2435,Z4040⟩,⟨(R u71 Z714 71),(R (R Z1613 u64 64) u160 160),Z2713,(R u71 Z714 71)⟩,⟨Z953,Z1846,Z2857,Z953⟩,⟨(R u71 Z1156 71),Z2042,Z3386,(R u71 Z1156 71)⟩⟩⟩,⟨⟨⟨(R (R (R Z163 u2 2) u3 3) u8 8),(R u57 Z1229 57),(R (R Z2194 u59 59) u171 171),Z3546⟩,⟨Z569,Z1510,(R u57 Z2499 57),Z4089⟩,⟨(R Z786 u72 72),(R u65 Z1670 65),(R u62 (R u50 Z2764 50) 62),(R Z786 u72 72)⟩,⟨Z1032,(R u6 Z1912 6),(R u57 Z2926 57),Z1032⟩⟩,⟨⟨(R (R u71 (R (R Z314 u67 67) u69 69) 71) u72 72),Z1356,Z2256,Z3670⟩,⟨(R u109 Z619 109),Z1550,(R Z2643 u113 113),(R (R Z4117 u42 42) u106 106)⟩,⟨Z872,Z1763,Z2811,Z872⟩,⟨(R u6 Z1071 6),Z1952,(R (R (R Z3260 u111 111) u123 123) u125 125),(R u6 Z1071 6)⟩⟩,⟨⟨Z490,(R u90 Z1402 90),(R (R Z2351 u42 42) u45 45),(R (R Z4021 u42 42) u106 106)⟩,⟨(R u70 Z677 70),Z1575,(R u60 (R u50 Z2662 50) 60),Z4158⟩,⟨Z929,Z1799,Z2838,Z929⟩,⟨(R u7 Z1126 7),(R u71 Z2003 71),Z3324,(R u7 Z1126 7)⟩⟩,⟨⟨(R Z522 u67 67),(R (R Z1454 u61 61) u157 157),(R (R Z2459 u64 64) u176 176),Z4063⟩,⟨(R u71 Z726 71),Z1623,Z2729,(R u71 Z726 71)⟩,⟨Z980,Z1850,(R (R Z2881 u64 64) u184 184),Z980⟩,⟨Z1176,Z2049,Z3425,Z1176⟩⟩⟩,⟨⟨⟨(R (R (R Z189 u66 66) u67 67) u72 72),(R u122 (R u90 Z1313 90) 122),(R (R Z2220 u105 105) u123 123),Z3582⟩,⟨Z577,(R u90 Z1519 90),(R (R (R u50 Z2563 50) u58 58) u178 178),Z4096⟩,⟨(R u1 Z795 1),Z1693,(R u62 Z2768 62),(R u1 Z795 1)⟩,⟨Z1039,(R u6 Z1923 6),(R u62 Z3178 62),Z1039⟩⟩,⟨⟨(R u65 Z396 65),(R (R Z1372 u89 89) u123 123),(R (R Z2272 u106 106) u124 124),Z3746⟩,⟨Z633,Z1561,Z2647,Z4124⟩,⟨(R (R Z894 u66 66) u114 114),Z1774,Z2817,(R (R Z894 u66 66) u114 114)⟩,⟨(R u70 Z1089 70),(R u7 Z1967 7),Z3298,(R u70 Z1089 70)⟩⟩,⟨⟨(R Z500 u3 3),Z1407,Z2387,Z4028⟩,⟨(R u7 Z688 7),Z1581,Z2680,(R u7 Z688 7)⟩,⟨Z937,(R Z1824 u164 164),Z2843,Z937⟩,⟨(R u71 Z1139 71),Z2023,Z3373,(R u71 Z1139 71)⟩⟩,⟨⟨Z527,(R (R Z1477 u89 89) u125 125),Z2476,Z4069⟩,⟨Z751,Z1629,(R (R Z2747 u113 113) u125 125),Z751⟩,⟨Z990,(R (R Z1876 u5 5) u45 45),Z2892,Z990⟩,⟨(R Z1187 u8 8),(R Z2060 u72 72),Z3469,(R Z1187 u8 8)⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z31 65),Z1198,Z2170,Z3500⟩,⟨Z556,(R u62 Z1490 62),(R Z2485 u111 111),Z4078⟩,⟨Z771,Z1637,Z2753,Z771⟩,⟨Z1000,Z1884,Z2903,Z1000⟩⟩,⟨⟨(R u70 Z278 70),Z1334,Z2230,Z3611⟩,⟨Z607,Z1541,(R (R Z2616 u59 59) u179 179),Z4103⟩,⟨(R u65 Z824 65),(R (R (R Z1743 u66 66) u106 106) u114 114),(R (R Z2800 u114 114) u126 126),(R u65 Z824 65)⟩,⟨(R Z1051 u69 69),(R u70 Z1941 70),Z3211,(R Z1051 u69 69)⟩⟩,⟨⟨(R u90 Z450 90),(R u60 Z1384 60),(R (R u109 (R Z2324 u105 105) 109) u111 111),Z3854⟩,⟨(R u6 Z653 6),Z1566,(R u60 Z2652 60),Z4141⟩,⟨Z907,Z1783,Z2824,Z907⟩,⟨(R u70 Z1103 70),(R u7 Z1977 7),(R (R Z3313 u124 124) u126 126),(R u70 Z1103 70)⟩⟩,⟨⟨Z507,Z1418,Z2399,Z4036⟩,⟨(R u7 Z703 7),(R (R Z1609 u64 64) u160 160),(R (R Z2697 u114 114) u124 124),(R u7 Z703 7)⟩,⟨(R Z950 u67 67),Z1842,Z2849,(R Z950 u67 67)⟩,⟨(R u71 Z1152 71),(R Z2035 u8 8),Z3382,(R u71 Z1152 71)⟩⟩⟩,⟨⟨⟨Z141,Z1207,Z2185,Z3522⟩,⟨Z563,(R Z1502 u26 26),(R u57 (R u50 Z2493 50) 57),Z4084⟩,⟨Z778,(R u1 Z1647 1),(R u50 Z2760 50),Z778⟩,⟨Z1004,(R u109 Z1892 109),Z2909,Z1004⟩⟩,⟨⟨(R u71 Z311 71),(R (R Z1347 u59 59) u155 155),(R u60 Z2242 60),Z3642⟩,⟨(R u109 Z613 109),Z1546,Z2639,Z4112⟩,⟨(R u50 Z849 50),Z1752,Z2806,(R u50 Z849 50)⟩,⟨(R u6 Z1065 6),(R u70 Z1949 70),(R (R (R (R Z3234 u59 59) u61 61) u64 64) u191 191),(R u6 Z1065 6)⟩⟩,⟨⟨Z474,(R u60 Z1394 60),Z2329,Z4017⟩,⟨(R u70 Z668 70),Z1571,(R u60 (R u50 Z2658 50) 60),Z4153⟩,⟨Z925,(R Z1794 u67 67),Z2835,Z925⟩,⟨(R u7 Z1116 7),(R u71 Z1994 71),Z3318,(R u7 Z1116 7)⟩⟩,⟨⟨Z516,(R (R Z1450 u61 61) u157 157),Z2439,Z4042⟩,⟨(R u71 Z717 71),Z1617,(R (R Z2721 u61 61) u181 181),(R u71 Z717 71)⟩,⟨Z962,Z1847,Z2859,Z962⟩,⟨Z1163,Z2043,Z3388,Z1163⟩⟩⟩,⟨⟨⟨(R (R (R Z164 u2 2) u3 3) u8 8),(R u57 Z1231 57),(R (R Z2195 u59 59) u171 171),Z3547⟩,⟨Z574,(R u90 Z1512 90),(R u57 Z2502 57),(R (R Z4091 u42 42) u106 106)⟩,⟨(R Z787 u72 72),(R u65 Z1673 65),(R u50 Z2765 50),(R Z787 u72 72)⟩,⟨Z1034,(R u6 Z1918 6),(R u57 Z2927 57),Z1034⟩⟩,⟨⟨(R u1 Z370 1),Z1365,Z2258,Z3689⟩,⟨(R u109 Z622 109),Z1552,(R (R Z2644 u113 113) u123 123),(R (R Z4118 u42 42) u106 106)⟩,⟨(R u90 Z873 90),(R Z1768 u3 3),Z2813,(R u90 Z873 90)⟩,⟨(R u6 Z1074 6),Z1958,(R (R Z3261 u111 111) u125 125),(R u6 Z1074 6)⟩⟩,⟨⟨Z493,(R u90 Z1403 90),(R u109 Z2357 109),Z4022⟩,⟨(R u70 Z679 70),Z1576,Z2666,Z4161⟩,⟨Z931,Z1800,Z2839,Z931⟩,⟨(R u7 Z1127 7),(R Z2005 u111 111),Z3328,(R u7 Z1127 7)⟩⟩,⟨⟨(R Z524 u67 67),Z1457,(R (R Z2460 u64 64) u176 176),Z4064⟩,⟨(R u71 Z729 71),Z1626,Z2730,(R u71 Z729 71)⟩,⟨Z984,Z1851,(R (R Z2884 u64 64) u184 184),Z984⟩,⟨Z1181,Z2051,Z3441,Z1181⟩⟩⟩,⟨⟨⟨(R (R (R Z190 u66 66) u67 67) u72 72),(R u122 (R u90 Z1315 90) 122),(R (R Z2221 u111 111) u123 123),Z3586⟩,⟨Z578,(R Z1531 u126 126),(R (R (R u50 Z2565 50) u58 58) u178 178),Z4097⟩,⟨(R u1 Z798 1),(R u50 Z1705 50),(R u62 (R u50 Z2770 50) 62),(R u1 Z798 1)⟩,⟨Z1041,(R u6 Z1925 6),(R (R (R u62 (R (R Z3179 u58 58) u61 61) 62) u64 64) u190 190),Z1041⟩⟩,⟨⟨(R u65 Z399 65),(R Z1373 u123 123),(R (R Z2273 u106 106) u124 124),Z3754⟩,⟨(R u6 Z641 6),Z1562,(R u50 Z2648 50),Z4126⟩,⟨Z898,Z1775,Z2819,Z898⟩,⟨(R u70 Z1091 70),(R u7 Z1968 7),Z3299,(R u70 Z1091 70)⟩⟩,⟨⟨Z501,Z1409,Z2388,Z4031⟩,⟨(R u7 Z691 7),Z1585,Z2683,(R u7 Z691 7)⟩,⟨Z939,Z1832,Z2844,Z939⟩,⟨(R u71 Z1142 71),Z2025,Z3375,(R u71 Z1142 71)⟩⟩,⟨⟨(R Z552 u140 140),(R (R Z1479 u89 89) u125 125),Z2480,Z4071⟩,⟨Z755,Z1633,(R (R Z2748 u113 113) u125 125),Z755⟩,⟨Z995,Z1879,Z2896,Z995⟩,⟨(R Z1189 u8 8),(R Z2061 u72 72),Z3472,(R Z1189 u8 8)⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p2436434 ok2436434)
