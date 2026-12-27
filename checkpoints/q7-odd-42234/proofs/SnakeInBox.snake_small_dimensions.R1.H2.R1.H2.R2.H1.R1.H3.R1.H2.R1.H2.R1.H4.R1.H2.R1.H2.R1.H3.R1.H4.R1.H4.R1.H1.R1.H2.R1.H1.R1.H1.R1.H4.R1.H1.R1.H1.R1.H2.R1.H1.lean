import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H3_R1_H4_R1_H4_R1_H1_R1_H2_R1_H1_R1_H1_R1_H4_R1_H1_R1_H1_R1_H2_R1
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
private def s2458782 : Store4 := (node (node (node (node (node (node (lf 286725) (lf 15906676909) (lf 286725) (lf 286725)) (node (lf 12013887651) (lf 3178833) (lf 12013887651) (lf 12013887651)) (node (lf 34638710399003) (lf 126458065109076) (lf 34638710399003) (lf 34638710399003)) (lf 8120868937)) (node (node (lf 1302673) (lf 1859763) (lf 1302673) (lf 1302673)) (node (lf 89464347826477860678582280) (lf 3424633) (lf 89464347826477860678582280) (lf 89464347826477860678582280)) (lf 4228309023) (lf 139103053717661)) (node (node (lf 10256524826167014998022) (lf 8658034785) (lf 10256524826167014998022) (lf 10256524826167014998022)) (node (lf 3288719403) (lf 12080021511) (lf 3288719403) (lf 3288719403)) (lf 1026937276495052932) (lf 15772459235)) (node (node (lf 12684861595) (lf 3178789) (lf 12684861595) (lf 12684861595)) (node (lf 103915996881045) (lf 125354526933016) (lf 103915996881045) (lf 103915996881045)) (lf 5436465227) (lf 66527500738633))) (node (node (node (lf 1089541) (lf 16040943847) (lf 1089541) (lf 1089541)) (node (lf 125905424130211) (lf 3440987) (lf 125905424130211) (lf 125905424130211)) (node (lf 103916399648939) (lf 138553498501216) (lf 103916399648939) (lf 103916399648939)) (lf 52232909905947)) (node (node (lf 1319057) (lf 8523833403) (lf 1319057) (lf 1319057)) (node (lf 8560081976655523119240) (lf 3408255) (lf 8560081976655523119240) (lf 8560081976655523119240)) (lf 140200551866527) (lf 15101321435)) (node (node (lf 3825410069) (lf 3227907) (lf 3825410069) (lf 3825410069)) (node (lf 16040452267) (lf 15435874311) (lf 16040452267) (lf 16040452267)) (lf 5436416071) (lf 13134550210374361710628)) (node (node (lf 6375596059) (lf 3309867) (lf 6375596059) (lf 6375596059)) (node (lf 101717107957911) (lf 136350717116456) (lf 101717107957911) (lf 101717107957911)) (lf 16040714443) (lf 61030211084387))) (node (node (node (lf 1368199) (lf 9372022478413690945710) (lf 1368199) (lf 1368199)) (node (lf 30239724216359) (lf 3391845) (lf 30239724216359) (lf 30239724216359)) (node (lf 4094124061) (lf 139654889193596) (lf 4094124061) (lf 4094124061)) (lf 1810525)) (node (node (lf 10403111059) (lf 140754468831452) (lf 10403111059) (lf 10403111059)) (node (lf 102816082649251) (lf 12080685108) (lf 102816082649251) (lf 102816082649251)) (lf 11806492702015303909408) (lf 9371954918371161129118)) (node (node (lf 50031738724379) (lf 3293453) (lf 50031738724379) (lf 50031738724379)) (node (lf 3959857203) (lf 12214255633) (lf 3959857203) (lf 3959857203)) (lf 120410282221763) (lf 1062977070777794724)) (node (node (lf 1318945) (lf 3408183) (lf 1318945) (lf 1318945)) (node (lf 3825655833) (lf 12214403126) (lf 3825655833) (lf 3825655833)) (lf 5704933443) (lf 130307900137643))) (node (node (node (lf 1417361) (lf 17248886961) (lf 1417361) (lf 1417361)) (node (lf 127005875364007) (lf 3309933) (lf 127005875364007) (lf 127005875364007)) (lf 139100906021045) (lf 105181121531399715324264476)) (node (node (lf 99516071190675) (lf 140203773386943) (lf 99516071190675) (lf 99516071190675)) (node (lf 4094009381) (lf 15436128358) (lf 4094009381) (lf 4094009381)) (lf 1017924579749298371) (lf 1153045214564941984)) (node (node (lf 981871590655615122) (lf 3277079) (lf 981871590655615122) (lf 981871590655615122)) (node (lf 12550824099) (lf 15704342545) (lf 12550824099) (lf 12550824099)) (lf 6241755205) (lf 131407143526567)) (node (node (lf 2885984291) (lf 3391811) (lf 2885984291) (lf 2885984291)) (node (lf 101717107974297) (lf 128655343566906) (lf 101717107974297) (lf 101717107974297)) (lf 121510330671253) (lf 68726792429645)))) (node (node (node (node (lf 548899) (lf 139104127590573) (lf 548899) (lf 548899)) (node (lf 29139809902627) (lf 3227987) (lf 29139809902627) (lf 29139809902627)) (node (lf 34638576115739) (lf 139652204838996) (lf 34638576115739) (lf 34638576115739)) (lf 6510157849)) (node (node (lf 1433735) (lf 141303956185273) (lf 1433735) (lf 1433735)) (node (lf 101716705222823) (lf 3539321) (lf 101716705222823) (lf 101716705222823)) (lf 34638576148527) (lf 9298167940976811278492)) (node (node (lf 100615985504407) (lf 17249067257) (lf 100615985504407) (lf 100615985504407)) (node (lf 3154468903) (lf 12482723847) (lf 3154468903) (lf 3154468903)) (lf 43435608825923) (lf 15504007363)) (node (node (lf 14832378013) (lf 3211559) (lf 14832378013) (lf 14832378013)) (node (lf 846776247694688404) (lf 138548666662936) (lf 846776247694688404) (lf 846776247694688404)) (lf 6375989323) (lf 15638257893))) (node (node (node (lf 565253) (lf 17114718439) (lf 565253) (lf 565253)) (node (lf 99517413531813) (lf 3277149) (lf 99517413531813) (lf 99517413531813)) (node (lf 105015911276699) (lf 136354743648356) (lf 105015911276699) (lf 105015911276699)) (lf 104576584825608357357895706)) (node (node (lf 1543675923) (lf 2072701) (lf 1543675923) (lf 1543675923)) (node (lf 1400875) (lf 3539327) (lf 1400875) (lf 1400875)) (lf 1144019321196298414) (lf 15101321423)) (node (node (lf 101715631349911) (lf 3350935) (lf 101715631349911) (lf 101715631349911)) (node (lf 8781505959783715651750) (lf 16643981319) (lf 8781505959783715651750) (lf 8781505959783715651750)) (lf 99135754491495030974873608) (lf 128108474425541)) (node (node (lf 86441664369572614550798358) (lf 3211569) (lf 86441664369572614550798358) (lf 86441664369572614550798358)) (node (lf 105015642742935) (lf 102266661453876) (lf 105015642742935) (lf 105015642742935)) (lf 8781650092566125297862) (lf 59930565173291))) (node (node (node (lf 684626317392527492) (lf 16040927441) (lf 684626317392527492) (lf 684626317392527492)) (node (lf 56628540203047) (lf 3539301) (lf 56628540203047) (lf 56628540203047)) (lf 68723570860085) (lf 53332555816989)) (node (node (lf 1220629) (lf 139104060407996) (lf 1220629) (lf 1220629)) (node (lf 837765199746654370) (lf 12483338298) (lf 837765199746654370) (lf 837765199746654370)) (lf 1597507) (lf 6510338081)) (node (node (lf 10404368998033204142098) (lf 3244303) (lf 10404368998033204142098) (lf 10404368998033204142098)) (node (lf 3691405347) (lf 589841) (lf 3691405347) (lf 3691405347)) (lf 129206509461699) (lf 61029808365607)) (node (node (lf 2214830105) (lf 3359035) (lf 2214830105) (lf 2214830105)) (node (lf 66524279136281) (lf 125356540198966) (lf 66524279136281) (lf 66524279136281)) (lf 12470404363979179180050) (lf 129207851638955))) (node (node (node (lf 1417373) (lf 1153052362330144944) (lf 1417373) (lf 1417373)) (node (lf 8486322024707362447494) (lf 3309935) (lf 8486322024707362447494) (lf 8486322024707362447494)) (lf 139100905971869) (lf 123709890977949)) (node (node (lf 117110136283283) (lf 1153061708313116862) (lf 117110136283283) (lf 117110136283283)) (node (lf 11879686315) (lf 16644087928) (lf 11879686315) (lf 11879686315)) (lf 55531042021443) (lf 1859683)) (node (node (lf 2214830107) (lf 3162395) (lf 2214830107) (lf 2214830107)) (node (lf 33538661834789) (lf 16912449553) (lf 33538661834789) (lf 33538661834789)) (lf 14027432139) (lf 1071984270166999206)) (node (node (lf 3422871587) (lf 3227973) (lf 3422871587) (lf 3422871587)) (node (lf 136901614297241) (lf 14227767368) (lf 136901614297241) (lf 136901614297241)) (lf 14295793812) (lf 13429788191944442740780)))) (node (node (node (node (lf 1597573) (lf 61030076833871) (lf 1597573) (lf 1597573)) (node (lf 29140078370853) (lf 3391829) (lf 29140078370853) (lf 29140078370853)) (node (lf 94905178124558541550665770) (lf 128657491050586) (lf 94905178124558541550665770) (lf 94905178124558541550665770)) (lf 1794139)) (node (node (lf 1695919) (lf 16712007864) (lf 1695919) (lf 1695919)) (node (lf 101716705222821) (lf 3391869) (lf 101716705222821) (lf 101716705222821)) (lf 69823216705567) (lf 53332690034767)) (node (node (lf 12282159251) (lf 141304224751841) (lf 12282159251) (lf 12282159251)) (node (lf 7449468967) (lf 14227767303) (lf 7449468967) (lf 7449468967)) (lf 12027628456416746422278) (lf 8634112179769926238370)) (node (node (lf 8117414157133615939732) (lf 3408169) (lf 8117414157133615939732) (lf 8117414157133615939732)) (node (lf 93694038668630720082395158) (lf 102265856147496) (lf 93694038668630720082395158) (lf 93694038668630720082395158)) (lf 7449862223) (lf 15638257833))) (node (node (node (lf 1613957) (lf 17114718383) (lf 1613957) (lf 1613957)) (node (lf 6641602578041397330052) (lf 3318163) (lf 6641602578041397330052) (lf 6641602578041397330052)) (node (lf 855787295844221098) (lf 136354877866086) (lf 855787295844221098) (lf 855787295844221098)) (lf 122610379350171)) (node (node (lf 1812127763) (lf 14020102025499227553852) (lf 1812127763) (lf 1812127763)) (node (lf 58827831861283) (lf 1187845) (lf 58827831861283) (lf 58827831861283)) (lf 9371806279240076607646) (lf 140202833862815)) (node (node (lf 720660063086346376) (lf 3514795) (lf 720660063086346376) (lf 720660063086346376)) (node (lf 3288703017) (lf 17046683655) (lf 3288703017) (lf 3288703017)) (lf 58829174300739) (lf 130307766132933)) (node (node (lf 14966595743) (lf 3227955) (lf 14966595743) (lf 14966595743)) (node (lf 855785096552431766) (lf 123157382692916) (lf 855785096552431766) (lf 855785096552431766)) (lf 53331750395977) (lf 109412288176133265261609002))) (node (node (node (lf 630801) (lf 16040730801) (lf 630801) (lf 630801)) (node (lf 100616656707747) (lf 3457383) (lf 100616656707747) (lf 100616656707747)) (lf 4094074909) (lf 68725718605901)) (node (node (lf 46732801122323) (lf 14093889002893577404510) (lf 46732801122323) (lf 46732801122323)) (node (lf 1417261) (lf 14228168788) (lf 1417261) (lf 1417261)) (lf 6644392003) (lf 141302345490653)) (node (node (lf 102814874558611) (lf 3490067) (lf 102814874558611) (lf 102814874558611)) (node (lf 92484965266054652776169490) (lf 14630469649) (lf 92484965266054652776169490) (lf 92484965266054652776169490)) (lf 1053955576194228418) (lf 13208337187768711561254)) (node (node (lf 123705863954589) (lf 3309887) (lf 123705863954589) (lf 123705863954589)) (node (lf 31339638497305) (lf 138550679928886) (lf 31339638497305) (lf 31339638497305)) (lf 51132995625029) (lf 1062978719843958954))) (node (node (node (lf 253969) (lf 1153051262549885104) (lf 253969) (lf 253969)) (node (lf 31338833174565) (lf 3391859) (lf 31338833174565) (lf 31338833174565)) (lf 1135011022429847708) (lf 139103053766861)) (node (node (lf 117110136348821) (lf 70927023841377) (lf 117110136348821) (lf 117110136348821)) (node (lf 11879686309) (lf 17046741118) (lf 11879686309) (lf 11879686309)) (lf 97926090784102505085681668) (lf 6778806307)) (node (node (lf 4093911069) (lf 3522845) (lf 4093911069) (lf 4093911069)) (node (lf 11363446580124630417428) (lf 92369177608216) (lf 11363446580124630417428) (lf 11363446580124630417428)) (lf 14027432133) (lf 1071983720075411622)) (node (node (lf 87650737709102135901454371) (lf 3162443) (lf 87650737709102135901454371) (lf 87650737709102135901454371)) (node (lf 136901614182553) (lf 15435874376) (lf 136901614182553) (lf 136901614182553)) (lf 1818822) (lf 15906726061)))) (node (node (node (node (lf 1335443) (lf 69826438291535) (lf 1335443) (lf 1335443)) (node (lf 88253503491431971867082756) (lf 3178841) (lf 88253503491431971867082756) (lf 88253503491431971867082756)) (node (lf 94905178124557991190806554) (lf 125359358771296) (lf 94905178124557991190806554) (lf 94905178124557991190806554)) (lf 51133398278219)) (node (node (lf 270353) (lf 8389615707) (lf 270353) (lf 270353)) (node (lf 128105521225897) (lf 3506557) (lf 128105521225897) (lf 128105521225897)) (lf 105015911309487) (lf 69825498701855)) (node (node (lf 18143619768341) (lf 3162371) (lf 18143619768341) (lf 18143619768341)) (node (lf 12819243183) (lf 15033171975) (lf 12819243183) (lf 12819243183)) (lf 15503843527) (lf 59930430971941)) (node (node (lf 4228128799) (lf 3162411) (lf 4228128799) (lf 4228128799)) (node (lf 11437260579666835849238) (lf 123156577386536) (lf 11437260579666835849238) (lf 11437260579666835849238)) (lf 14966989007) (lf 136904835899561))) (node (node (node (lf 319495) (lf 140203773485263) (lf 319495) (lf 319495)) (node (lf 8412526040113757855876) (lf 3490145) (lf 8412526040113757855876) (lf 8412526040113757855876)) (node (lf 855786745484361882) (lf 138554169589866) (lf 855786745484361882) (lf 855786745484361882)) (lf 122060556427418)) (node (node (lf 82814444134824463330082835) (lf 14020102025498287898684) (lf 82814444134824463330082835) (lf 82814444134824463330082835)) (node (lf 129204361732267) (lf 10201636888) (lf 129204361732267) (lf 129204361732267)) (lf 8657543217) (lf 140202699612367)) (node (node (lf 828750302635262088) (lf 3178765) (lf 828750302635262088) (lf 828750302635262088)) (node (lf 11879686313) (lf 11274616849) (lf 11879686313) (lf 11879686313)) (lf 12175328513094859710530) (lf 1062977070778040516)) (node (node (lf 12819095703) (lf 3424565) (lf 12819095703) (lf 12819095703)) (node (lf 31339772813353) (lf 136351522422836) (lf 31339772813353) (lf 31339772813353)) (lf 15101206735) (lf 109412288176132714901618730))) (node (node (node (lf 630813) (lf 17248919761) (lf 630813) (lf 630813)) (node (lf 127005875314855) (lf 3441003) (lf 127005875314855) (lf 127005875314855)) (lf 68723570810925) (lf 68725987057693)) (node (node (lf 46732801187861) (lf 14093884496544365527102) (lf 46732801187861) (lf 46732801187861)) (node (lf 7315234859) (lf 15033475168) (lf 7315234859) (lf 7315234859)) (lf 15235326147) (lf 141302345474257)) (node (node (lf 120407194820755) (lf 3277077) (lf 120407194820755) (lf 120407194820755)) (node (lf 12148170899) (lf 15301640209) (lf 12148170899) (lf 12148170899)) (lf 5167996997) (lf 128108608643239)) (node (node (lf 1008894837821505680) (lf 3440961) (lf 1008894837821505680) (lf 1008894837821505680)) (node (lf 8120639529) (lf 119859250413626) (lf 8120639529) (lf 8120639529)) (lf 6241820693) (lf 59930565189709))) (node (node (node (lf 385055) (lf 811091) (lf 385055) (lf 385055)) (node (lf 89462576903014139050622984) (lf 3539315) (lf 89462576903014139050622984) (lf 89462576903014139050622984)) (lf 4228341807) (lf 123709890928797)) (node (node (lf 7822230220957885309060) (lf 8658083937) (lf 7822230220957885309060) (lf 7822230220957885309060)) (node (lf 15906218149) (lf 10200743943) (lf 15906218149) (lf 15906218149)) (lf 125908377182403) (lf 7181459523)) (node (node (lf 6241624093) (lf 3244321) (lf 6241624093) (lf 6241624093)) (node (lf 103915996995749) (lf 10201137176) (lf 103915996995749) (lf 103915996995749)) (lf 15906480325) (lf 57731273498665)) (node (node (lf 15235063971) (lf 3342667) (lf 15235063971) (lf 15235063971)) (node (lf 1116994424628641944) (lf 17046683720) (lf 1116994424628641944) (lf 1116994424628641944)) (lf 14899789974) (lf 139104127639757))))) (node (node (node (node (node (lf 548871) (lf 16980484301) (lf 548871) (lf 548871)) (node (lf 15235113123) (lf 3211601) (lf 15235113123) (lf 15235113123)) (node (lf 33539064487979) (lf 128657088397396) (lf 33539064487979) (lf 33539064487979)) (lf 5704851481)) (node (node (lf 1433745) (lf 1851570) (lf 1433745) (lf 1433745)) (node (lf 89464347826477860678565896) (lf 3449251) (lf 89464347826477860678565896) (lf 89464347826477860678565896)) (lf 8523341879) (lf 9298167940976811344076)) (node (node (lf 10256632915856606773254) (lf 141304359002361) (lf 10256632915856606773254) (lf 10256632915856606773254)) (node (lf 3288719399) (lf 12080701492) (lf 3288719399) (lf 3288719399)) (lf 8412670172895966150788) (lf 15369789635)) (node (node (lf 14832345243) (lf 3227941) (lf 14832345243) (lf 14832345243)) (node (lf 846777897163571364) (lf 126454038577176) (lf 846777897163571364) (lf 846777897163571364)) (lf 6376005711) (lf 66527500738601))) (node (node (node (lf 73733) (lf 17114718443) (lf 73733) (lf 73733)) (node (lf 99517413499043) (lf 3490139) (lf 99517413499043) (lf 99517413499043)) (node (lf 103916399648923) (lf 139653010145376) (lf 103916399648923) (lf 103916399648923)) (lf 50033349713947)) (node (node (lf 1450129) (lf 8255266907) (lf 1450129) (lf 1450129)) (node (lf 8560118005452542083208) (lf 3441023) (lf 8560118005452542083208) (lf 8560118005452542083208)) (lf 140200551833775) (lf 123710025195727)) (node (node (lf 84626873552489231146975240) (lf 3260675) (lf 84626873552489231146975240) (lf 84626873552489231146975240)) (node (lf 12819226791) (lf 15436144742) (lf 12819226791) (lf 12819226791)) (lf 7047028807) (lf 13134568224772871192612)) (node (node (lf 4228112407) (lf 3457325) (lf 4228112407) (lf 4228112407)) (node (lf 105015777091751) (lf 138549740404776) (lf 105015777091751) (lf 105015777091751)) (lf 14966972615) (lf 61030211084363))) (node (node (node (lf 1630343) (lf 16040960233) (lf 1630343) (lf 1630343)) (node (lf 56628003282983) (lf 3424613) (lf 56628003282983) (lf 56628003282983)) (lf 8389107771) (lf 53332555817045)) (node (node (lf 12013723795) (lf 140754468831420) (lf 12013723795) (lf 12013723795)) (node (lf 129204361715875) (lf 12214255621) (lf 129204361715875) (lf 129204361715875)) (lf 11806492702015303843872) (lf 1843297)) (node (node (lf 50031738740763) (lf 3326221) (lf 50031738740763) (lf 50031738740763)) (node (lf 3557187619) (lf 12215001142) (lf 3557187619) (lf 3557187619)) (lf 129206375243971) (lf 1892455)) (node (node (lf 2214846493) (lf 3424567) (lf 2214846493) (lf 2214846493)) (node (lf 8120639543) (lf 116560447045686) (lf 8120639543) (lf 8120639543)) (lf 5704933395) (lf 131407411962059))) (node (node (node (lf 1679505) (lf 15638077617) (lf 1679505) (lf 1679505)) (node (lf 6715398561535624495238) (lf 3342701) (lf 6715398561535624495238) (lf 6715398561535624495238)) (lf 139100906021037) (lf 123709890978005)) (node (node (lf 117108257235091) (lf 140754603065566) (lf 117108257235091) (lf 117108257235091)) (node (lf 7315234853) (lf 15704342533) (lf 7315234853) (lf 7315234853)) (lf 1613893) (lf 9445746397716005126304)) (node (node (lf 981886983952629915) (lf 3375385) (lf 981886983952629915) (lf 981886983952629915)) (node (lf 12550824083) (lf 15704662122) (lf 12550824083) (lf 12550824083)) (lf 7315497029) (lf 127008828350631)) (node (node (lf 3422855203) (lf 3424579) (lf 3422855203) (lf 3422855203)) (node (lf 136901614297269) (lf 136351925076026) (lf 136901614297269) (lf 136901614297269)) (lf 14765695172) (lf 68726792429613)))) (node (node (node (node (lf 9518817198302440767492) (lf 9298226494919463764140) (lf 9518817198302440767492) (lf 9518817198302440767492)) (node (lf 55528088969251) (lf 3277139) (lf 55528088969251) (lf 55528088969251)) (node (lf 34638576050203) (lf 123159932829786) (lf 34638576050203) (lf 34638576050203)) (lf 8120967193)) (node (node (lf 1695879) (lf 17181909224) (lf 1695879) (lf 1695879)) (node (lf 101716168335497) (lf 3187075) (lf 101716168335497) (lf 101716168335497)) (lf 34638576148511) (lf 9298154428528259072156)) (node (node (lf 10671562903) (lf 141304358969569) (lf 10671562903) (lf 10671562903)) (node (lf 4228243499) (lf 12483354682) (lf 4228243499) (lf 4228243499)) (lf 56629748359235) (lf 15504007331)) (node (node (lf 12684861589) (lf 3227943) (lf 12684861589) (lf 12684861589)) (node (lf 846777897163456660) (lf 139648178307096) (lf 846777897163456660) (lf 846777897163456660)) (lf 7449731147) (lf 136904835916005))) (node (node (node (lf 1122437) (lf 16040911055) (lf 1122437) (lf 1122437)) (node (lf 125905692598437) (lf 3342685) (lf 125905692598437) (lf 125905692598437)) (node (lf 105015911211163) (lf 138553766936676) (lf 105015911211163) (lf 105015911211163)) (lf 104576584816600607743361050)) (node (node (lf 1812111379) (lf 68727732019261) (lf 1812111379) (lf 1812111379)) (node (lf 58827831877675) (lf 1105925) (lf 58827831877675) (lf 58827831877675)) (lf 1144019321196298398) (lf 17114603743)) (node (node (lf 101715094462601) (lf 3416479) (lf 101715094462601) (lf 101715094462601)) (node (lf 1450033) (lf 16644104312) (lf 1450033) (lf 1450033)) (lf 1663051) (lf 128108474425509)) (node (node (lf 10805829787) (lf 3244337) (lf 10805829787) (lf 10805829787)) (node (lf 855785096552530086) (lf 12080185396) (lf 855785096552530086) (lf 855785096552530086)) (lf 1712209) (lf 59930564976683))) (node (node (node (lf 756683911430455428) (lf 16040927409) (lf 756683911430455428) (lf 756683911430455428)) (node (lf 88858040197222780681601030) (lf 3359079) (lf 88858040197222780681601030) (lf 88858040197222780681601030)) (lf 68723570860077) (lf 51133398294605)) (node (node (lf 15944596496403) (lf 1153060608667254972) (lf 15944596496403) (lf 15944596496403)) (node (lf 1053937981860438178) (lf 589829) (lf 1053937981860438178) (lf 1053937981860438178)) (lf 4765294659) (lf 6510321697)) (node (node (lf 87421711769747) (lf 3260687) (lf 87421711769747) (lf 87421711769747)) (node (lf 3691405331) (lf 1187912) (lf 3691405331) (lf 3691405331)) (lf 129207314800843) (lf 61029808136231)) (node (node (lf 6509830173) (lf 3391803) (lf 6509830173) (lf 6509830173)) (node (lf 3825639465) (lf 126456051843126) (lf 3825639465) (lf 3825639465)) (lf 1744981) (lf 1071986469458690250))) (node (node (node (lf 1679517) (lf 1071986469257216176) (lf 1679517) (lf 1679517)) (node (lf 8486322024707295297670) (lf 3342703) (lf 8486322024707295297670) (lf 8486322024707295297670)) (lf 851282596235411612) (lf 121510733455565)) (node (node (lf 99516339658901) (lf 140203706269886) (lf 99516339658901) (lf 99516339658901)) (node (lf 11611234469) (lf 16912449541) (lf 11611234469) (lf 11611234469)) (lf 55530505183301) (lf 6913040483)) (node (node (lf 1946378261) (lf 3195163) (lf 1946378261) (lf 1946378261)) (node (lf 29140480991253) (lf 16912621692) (lf 29140480991253) (lf 29140480991253)) (lf 13758980293) (lf 8781695141208057757862)) (node (node (lf 6644097059) (lf 3227975) (lf 6644097059) (lf 6644097059)) (node (lf 101716973658265) (lf 14630469704) (lf 101716973658265) (lf 101716973658265)) (lf 120960574849172) (lf 15906726117)))) (node (node (node (node (lf 1204359) (lf 61030076833839) (lf 1204359) (lf 1204359)) (node (lf 55528357437477) (lf 3424597) (lf 55528357437477) (lf 55528357437477)) (node (lf 94905178124558541550665754) (lf 136354072559706) (lf 94905178124558541550665754) (lf 94905178124558541550665754)) (lf 52233044189267)) (node (node (lf 927837191354318982) (lf 140754200363192) (lf 927837191354318982) (lf 927837191354318982)) (node (lf 128104984289445) (lf 3416479) (lf 128104984289445) (lf 128104984289445)) (lf 69823216672815) (lf 69825498701915)) (node (node (lf 12282224791) (lf 17249050849) (lf 12282224791) (lf 12282224791)) (node (lf 7449600047) (lf 14228185172) (lf 7449600047) (lf 7449600047)) (lf 13893165251) (lf 1876069)) (node (node (lf 1302559) (lf 3424553) (lf 1302559) (lf 1302559)) (node (lf 11437260579666835947558) (lf 11274879016) (lf 11437260579666835947558) (lf 11437260579666835947558)) (lf 100949364644900102929465414) (lf 136904835915945))) (node (node (node (lf 1105927) (lf 140203773485287) (lf 1105927) (lf 1105927)) (node (lf 8412490009117514285188) (lf 3342687) (lf 8412490009117514285188) (lf 8412490009117514285188)) (node (lf 855787295844221082) (lf 138553901154406) (lf 855787295844221082) (lf 855787295844221082)) (lf 122610245001371)) (node (node (lf 5570224147) (lf 14020102025499227422780) (lf 5570224147) (lf 5570224147)) (node (lf 10994520702001000833058) (lf 1089553) (lf 10994520702001000833058) (lf 10994520702001000833058)) (lf 4228358193) (lf 14967070927)) (node (node (lf 828750302635278484) (lf 3547567) (lf 828750302635278484) (lf 828750302635278484)) (node (lf 11215841098488869093392) (lf 17046757502) (lf 11215841098488869093392) (lf 11215841098488869093392)) (lf 58829979639883) (lf 130307766132901)) (node (node (lf 10671579287) (lf 3277107) (lf 10671579287) (lf 10671579287)) (node (lf 855784546461073558) (lf 125356405981236) (lf 855784546461073558) (lf 855784546461073558)) (lf 12396576851988690042896) (lf 109411845445267746617638954))) (node (node (node (lf 368645) (lf 17248919785) (lf 368645) (lf 368645)) (node (lf 127004935774371) (lf 3539303) (lf 127004935774371) (lf 127004935774371)) (lf 8389107765) (lf 68725718605853)) (node (node (lf 29139004497941) (lf 14093889002893577404478) (lf 29139004497941) (lf 29139004497941)) (node (lf 3288703019) (lf 14630469637) (lf 3288703019) (lf 3288703019)) (lf 97322144410151951708749891) (lf 123710025212065)) (node (node (lf 120407060603027) (lf 3178773) (lf 120407060603027) (lf 120407060603027)) (node (lf 12282405043) (lf 14630920282) (lf 12282405043) (lf 12282405043)) (lf 1053962173398221003) (lf 13208364209916567142438)) (node (node (lf 123705863954585) (lf 3350935) (lf 123705863954585) (lf 123705863954585)) (node (lf 66524279119913) (lf 139650191573046) (lf 66524279119913) (lf 66524279119913)) (lf 51132995624981) (lf 1071985919098699946))) (node (node (node (lf 385041) (lf 1007715) (lf 385041) (lf 385041)) (node (lf 57727649128487) (lf 3424627) (lf 57727649128487) (lf 57727649128487)) (lf 1135011022027194524) (lf 139103053766813)) (node (node (lf 6641530511650192507012) (lf 8658083965) (lf 6641530511650192507012) (lf 6641530511650192507012)) (node (lf 12685025453) (lf 1187847) (lf 12685025453) (lf 12685025453)) (lf 97926681079912863791333380) (lf 7181492323)) (node (node (lf 6241394717) (lf 3522847) (lf 6241394717) (lf 6241394717)) (node (lf 11363464594523139899412) (lf 98966247473176) (lf 11363464594523139899412) (lf 11363464594523139899412)) (lf 14832771277) (lf 1908841)) (node (node (lf 11208532131) (lf 3195211) (lf 11208532131) (lf 11208532131)) (node (lf 833265998702641304) (lf 15704342600) (lf 833265998702641304) (lf 833265998702641304)) (lf 1818774) (lf 139104127639781)))) (node (node (node (node (lf 1597587) (lf 69826438291503) (lf 1597587) (lf 1597587)) (node (lf 88255274378863047984037892) (lf 3227993) (lf 88255274378863047984037892) (lf 88255274378863047984037892)) (node (lf 105016045559987) (lf 126458870415456) (lf 105016045559987) (lf 105016045559987)) (lf 51133398278171)) (node (node (lf 401425) (lf 8389615675) (lf 401425) (lf 401425)) (node (lf 128105521160329) (lf 3539325) (lf 128105521160329) (lf 128105521160329)) (lf 105015911309471) (lf 69825364451407)) (node (node (lf 2214797335) (lf 3187075) (lf 2214797335) (lf 2214797335)) (node (lf 16040468655) (lf 15033491552) (lf 16040468655) (lf 16040468655)) (lf 1035941177349128326) (lf 59930162274341)) (node (node (lf 6375612447) (lf 3195179) (lf 6375612447) (lf 6375612447)) (node (lf 11437260579116744491030) (lf 125355600674856) (lf 11437260579116744491030) (lf 11437260579116744491030)) (lf 16040730831) (lf 16712016041))) (node (node (node (lf 581639) (lf 140203773485231) (lf 581639) (lf 581639)) (node (lf 1368103) (lf 3514795) (lf 1368103) (lf 1368103)) (node (lf 1548349) (lf 139653681234026) (lf 1548349) (lf 1548349)) (lf 999920078253801626)) (node (node (lf 10134659219) (lf 141304224653533) (lf 10134659219) (lf 10134659219)) (node (lf 102815948431523) (lf 11274616837) (lf 102815948431523) (lf 102815948431523)) (lf 8657444897) (lf 140202699612319)) (node (node (lf 1269787) (lf 3195149) (lf 1269787) (lf 1269787)) (node (lf 797232803100295312) (lf 11275477032) (lf 797232803100295312) (lf 797232803100295312)) (lf 12175328519692063703115) (lf 1062977070778040484)) (node (node (lf 14966579351) (lf 3473717) (lf 14966579351) (lf 14966579351)) (node (lf 31339772813337) (lf 138550545711156) (lf 31339772813337) (lf 31339772813337)) (lf 15101206733) (lf 131407546245323))) (node (node (node (lf 630829) (lf 17248919729) (lf 630829) (lf 630829)) (node (lf 100617059360931) (lf 3457387) (lf 100617059360931) (lf 100617059360931)) (lf 68723570810909) (lf 68725718556749)) (node (node (lf 83417800140907063963435012) (lf 141304358887647) (lf 83417800140907063963435012) (lf 83417800140907063963435012)) (node (lf 3288703013) (lf 15301640197) (lf 3288703013) (lf 3288703013)) (lf 13624729795) (lf 141302345474209)) (node (node (lf 120409073901723) (lf 3293461) (lf 120409073901723) (lf 120409073901723)) (node (lf 12550856883) (lf 15302008932) (lf 12550856883) (lf 12550856883)) (lf 6241755211) (lf 131407277777095)) (node (node (lf 1008894837821472912) (lf 3473729) (lf 1008894837821472912) (lf 1008894837821472912)) (node (lf 8120639513) (lf 123157785346106) (lf 8120639513) (lf 8120639513)) (lf 5704818709) (lf 59930565189677))) (node (node (node (lf 647199) (lf 811059) (lf 647199) (lf 647199)) (node (lf 89464347826477860678582308) (lf 3252619) (lf 89464347826477860678582308) (lf 89464347826477860678582308)) (lf 4228341791) (lf 139103322218701)) (node (node (lf 1237015) (lf 70926889590881) (lf 1237015) (lf 1237015)) (node (lf 15906349229) (lf 10201653272) (lf 15906349229) (lf 15906349229)) (lf 125908377247941) (lf 7181459491)) (node (node (lf 85837127663781805736280084) (lf 3277089) (lf 85837127663781805736280084) (lf 85837127663781805736280084)) (node (lf 103916265447589) (lf 116558433779736) (lf 103916265447589) (lf 103916265447589)) (lf 15906611405) (lf 66527500755017)) (node (node (lf 11476983971) (lf 3457357) (lf 11476983971) (lf 11476983971)) (node (lf 1116994424494424216) (lf 119860995244116) (lf 1116994424494424216) (lf 1116994424494424216)) (lf 6510256201) (lf 139104127639725))))) (node (node (node (node (node (lf 286739) (lf 16980484269) (lf 286739) (lf 286739)) (node (lf 8338730055520019054755) (lf 3342673) (lf 8338730055520019054755) (lf 8338730055520019054755)) (node (lf 33539064487963) (lf 136353669906516) (lf 33539064487963) (lf 33539064487963)) (lf 8120868889)) (node (node (lf 1695889) (lf 2039929) (lf 1695889) (lf 1695889)) (node (lf 97318121824421) (lf 3473785) (lf 97318121824421) (lf 97318121824421)) (lf 8523341871) (lf 8265136760400524181660)) (node (node (lf 100615582834835) (lf 17249067261) (lf 100615582834835) (lf 100615582834835)) (node (lf 4228259887) (lf 12214255623) (lf 4228259887) (lf 4228259887)) (lf 1026937276964839556) (lf 15369789603)) (node (node (lf 10805813397) (lf 3309861) (lf 10805813397) (lf 10805813397)) (node (lf 846777897163571348) (lf 128653061865496) (lf 846777897163571348) (lf 846777897163571348)) (lf 7449747535) (lf 57731139051561))) (node (node (node (lf 172037) (lf 16040943823) (lf 172037) (lf 172037)) (node (lf 125905692565667) (lf 3539291) (lf 125905692565667) (lf 125905692565667)) (node (lf 103916399583387) (lf 126459138850916) (lf 103916399583387) (lf 103916399583387)) (lf 104576584825608357357961290)) (node (node (lf 1712273) (lf 8255266875) (lf 1712273) (lf 1712273)) (node (lf 8560118009301034123400) (lf 3473791) (lf 8560118009301034123400) (lf 8560118009301034123400)) (lf 140200551833759) (lf 140202833862875)) (node (node (lf 88520954929301) (lf 3293443) (lf 88520954929301) (lf 88520954929301)) (node (lf 16040452263) (lf 15704342535) (lf 16040452263) (lf 16040452263)) (lf 5436416069) (lf 13134568226422339960868)) (node (node (lf 6375596055) (lf 3522861) (lf 6375596055) (lf 6375596055)) (node (lf 105015777091735) (lf 139649252048936) (lf 105015777091735) (lf 105015777091735)) (lf 16040714439) (lf 61030211084331))) (node (node (node (lf 40134926082057) (lf 17248936173) (lf 40134926082057) (lf 40134926082057)) (node (lf 56628540153895) (lf 3457381) (lf 56628540153895) (lf 56628540153895)) (lf 33539064504365) (lf 53332555817037)) (node (node (lf 12013756563) (lf 140754468700348) (lf 12013756563) (lf 12013756563)) (node (lf 129205167055019) (lf 12214902838) (lf 129205167055019) (lf 129205167055019)) (lf 11806492702015035408416) (lf 6510338141)) (node (node (lf 50031738707987) (lf 3162383) (lf 50031738707987) (lf 50031738707987)) (node (lf 3557187603) (lf 12482723857) (lf 3557187603) (lf 3557187603)) (lf 129207314784459) (lf 57731273482279)) (node (node (lf 2214846489) (lf 3473719) (lf 2214846489) (lf 2214846489)) (node (lf 31339772715033) (lf 119858981978166) (lf 31339772715033) (lf 31339772715033)) (lf 6107586627) (lf 131407411962027))) (node (node (node (lf 1286277) (lf 17248690353) (lf 1286277) (lf 1286277)) (node (lf 8486285992611741450374) (lf 3162479) (lf 8486285992611741450374) (lf 8486285992611741450374)) (lf 139100906021021) (lf 123709890977997)) (node (node (lf 99516339626131) (lf 140754603065534) (lf 99516339626131) (lf 99516339626131)) (node (lf 7315365933) (lf 15704563818) (lf 7315365933) (lf 7315365933)) (lf 55530236715075) (lf 1153045214564843680)) (node (node (lf 981886983818403986) (lf 3408153) (lf 981886983818403986) (lf 981886983818403986)) (node (lf 6863008549520194945170) (lf 16643981329) (lf 6863008549520194945170) (lf 6863008549520194945170)) (lf 7315628109) (lf 131407143297191)) (node (node (lf 6644080675) (lf 3457347) (lf 6644080675) (lf 6644080675)) (node (lf 101717107875993) (lf 138550948364346) (lf 101717107875993) (lf 101717107875993)) (lf 120960574849172) (lf 13429720636300764741676)))) (node (node (node (node (lf 1204357) (lf 1957999) (lf 1204357) (lf 1204357)) (node (lf 29140078338083) (lf 3342675) (lf 29140078338083) (lf 29140078338083)) (node (lf 32439015923739) (lf 125358956118106) (lf 32439015923739) (lf 32439015923739)) (lf 8120770585)) (node (node (lf 1433759) (lf 140754200363192) (lf 1433759) (lf 1433759)) (node (lf 128105521160359) (lf 3219847) (lf 128105521160359) (lf 128105521160359)) (lf 69823216705591) (lf 9298167940976408625308)) (node (node (lf 12282175639) (lf 17249067233) (lf 12282175639) (lf 12282175639)) (node (lf 7449468971) (lf 589831) (lf 7449468971) (lf 7449468971)) (lf 56630151028807) (lf 15772442819)) (node (node (lf 14832345237) (lf 3309863) (lf 14832345237) (lf 14832345237)) (node (lf 1499191) (lf 98967321215016) (lf 1499191) (lf 1499191)) (lf 6375989319) (lf 128108608659625))) (node (node (node (lf 1220741) (lf 16040911023) (lf 1220741) (lf 1220741)) (node (lf 125906229469349) (lf 3211615) (lf 125906229469349) (lf 125906229469349)) (node (lf 102816351084699) (lf 139653278580836) (lf 102816351084699) (lf 102816351084699)) (lf 104576584825607806998102042)) (node (node (lf 3422724115) (lf 68726792364093) (lf 3422724115) (lf 3422724115)) (node (lf 58827026554915) (lf 1089543) (lf 58827026554915) (lf 58827026554915)) (lf 1144019321196232862) (lf 15101321375)) (node (node (lf 101715631349909) (lf 3449251) (lf 101715631349909) (lf 101715631349909)) (node (lf 26941189365801) (lf 16912449543) (lf 26941189365801) (lf 26941189365801)) (lf 58829979623499) (lf 130307497681093)) (node (node (lf 10805829783) (lf 3260721) (lf 10805829783) (lf 10805829783)) (node (lf 855785096552530070) (lf 116560312827956) (lf 855785096552530070) (lf 855785096552530070)) (lf 53331750412365) (lf 61030076801067))) (node (node (node (lf 237585) (lf 17248936145) (lf 237585) (lf 237585)) (node (lf 88859811084653856798556166) (lf 3408231) (lf 88859811084653856798556166) (lf 88859811084653856798556166)) (lf 68723570860061) (lf 68725718605909)) (node (node (lf 29138736029715) (lf 2089087) (lf 29138736029715) (lf 29138736029715)) (node (lf 1053944579064430763) (lf 1089608) (lf 1053944579064430763) (lf 1053944579064430763)) (lf 5033730115) (lf 106390194929471084095471648)) (node (node (lf 102815008792731) (lf 3293455) (lf 102815008792731) (lf 102815008792731)) (node (lf 3959840803) (lf 14227767313) (lf 3959840803) (lf 3959840803)) (lf 129207314768067) (lf 13208364209916567371846)) (node (node (lf 6509830169) (lf 3440955) (lf 6509830169) (lf 6509830169)) (node (lf 3825639449) (lf 128655075131446) (lf 3825639449) (lf 3825639449)) (lf 6241820755) (lf 1071986469458690218))) (node (node (node (lf 1679533) (lf 1153052362329948336) (lf 1679533) (lf 1679533)) (node (lf 1384489) (lf 3482023) (lf 1384489) (lf 1384489)) (lf 1135011022429913260) (lf 139103053766869)) (node (node (lf 117108525703317) (lf 2105473) (lf 117108525703317) (lf 117108525703317)) (node (lf 12684992683) (lf 16912523388) (lf 12684992683) (lf 12684992683)) (lf 55531042054213) (lf 7181475939)) (node (node (lf 6241361947) (lf 3244315) (lf 6241361947) (lf 6241361947)) (node (lf 11363464596172608782372) (lf 17046683665) (lf 11363464596172608782372) (lf 11363464596172608782372)) (lf 14832738507) (lf 1044962122311188646)) (node (node (lf 3422904355) (lf 3424585) (lf 3422904355) (lf 3422904355)) (node (lf 136901614280873) (lf 15033172040) (lf 136901614280873) (lf 136901614280873)) (lf 120960574849172) (lf 16980484331)))) (node (node (node (node (lf 1335431) (lf 69826438324303) (lf 1335431) (lf 1335431)) (node (lf 55528894308389) (lf 3473749) (lf 55528894308389) (lf 55528894308389)) (node (lf 94905178124558541550600218) (lf 138553095848026) (lf 94905178124558541550600218) (lf 94905178124558541550600218)) (lf 52233044189259)) (node (node (lf 1187857) (lf 8523849851) (lf 1187857) (lf 1187857)) (node (lf 101716168319113) (lf 3441021) (lf 101716168319113) (lf 101716168319113)) (lf 69823216672799) (lf 53332690034719)) (node (node (lf 6715326495144419672198) (lf 17249018081) (lf 6715326495144419672198) (lf 6715326495144419672198)) (node (lf 11879702699) (lf 14630469639) (lf 11879702699) (lf 11879702699)) (lf 127007486173379) (lf 57731139264549)) (node (node (lf 2214846491) (lf 3457321) (lf 2214846491) (lf 2214846491)) (node (lf 11437260579666835947542) (lf 116559507521576) (lf 11437260579666835947542) (lf 11437260579666835947542)) (lf 14027448523) (lf 16712016101))) (node (node (node (lf 73735) (lf 131407411994831) (lf 73735) (lf 73735)) (node (lf 8412526037914533249156) (lf 3375457) (lf 8412526037914533249156) (lf 8412526037914533249156)) (node (lf 855787295844155546) (lf 139653412798566) (lf 855787295844155546) (lf 855787295844155546)) (lf 122060556427466)) (node (node (lf 3422773267) (lf 114852675792889672121417788) (lf 3422773267) (lf 3422773267)) (node (lf 10994736874783114616866) (lf 1187973) (lf 10994736874783114616866) (lf 10994736874783114616866)) (lf 4228358177) (lf 17114587355)) (node (node (lf 828746454143238280) (lf 3383707) (lf 828746454143238280) (lf 828746454143238280)) (node (lf 11879702701) (lf 10200743953) (lf 11879702701) (lf 11879702701)) (lf 58829979607107) (lf 128108474179749)) (node (node (lf 12819095707) (lf 3375413) (lf 12819095707) (lf 12819095707)) (node (lf 1515577) (lf 126455917625396) (lf 1515577) (lf 1515577)) (lf 12396644407632502292496) (lf 109412288176133265261412394))) (node (node (node (lf 630789) (lf 15906709713) (lf 630789) (lf 630789)) (node (lf 100617059377319) (lf 3359083) (lf 100617059377319) (lf 100617059377319)) (lf 8389107757) (lf 68725987057749)) (node (node (lf 46731190542357) (lf 14093889002893577273406) (lf 46731190542357) (lf 46731190542357)) (node (lf 3020251173) (lf 14630821978) (lf 3020251173) (lf 3020251173)) (lf 13356277955) (lf 141302345490641)) (node (node (lf 120409073885339) (lf 3195157) (lf 120409073885339) (lf 120409073885339)) (node (lf 12550840499) (lf 15033171985) (lf 12550840499) (lf 12550840499)) (lf 1679437) (lf 13208364209366475784230)) (node (node (lf 123705863938201) (lf 3375425) (lf 123705863938201) (lf 123705863938201)) (node (lf 66524279119897) (lf 12482838586) (lf 66524279119897) (lf 66524279119897)) (lf 46734814781461) (lf 1941613))) (node (node (node (lf 647185) (lf 1007699) (lf 647185) (lf 647185)) (node (lf 26940786647049) (lf 3473779) (lf 26940786647049) (lf 26940786647049)) (lf 1564735) (lf 123709890928845)) (node (node (lf 7822122132367603810436) (lf 70927023808609) (lf 7822122132367603810436) (lf 7822122132367603810436)) (node (lf 15906250925) (lf 1105937) (lf 15906250925) (lf 15906250925)) (lf 117111747289283) (lf 6913024067)) (node (node (lf 4093878293) (lf 3178785) (lf 4093878293) (lf 4093878293)) (node (lf 11363464596172608667668) (lf 100065759117336) (lf 11363464596172608667668) (lf 11363464596172608667668)) (lf 15906513101) (lf 66527500755045)) (node (node (lf 11476967587) (lf 3244363) (lf 11476967587) (lf 11476967587)) (node (lf 1116994424628740264) (lf 16643981384) (lf 1116994424628740264) (lf 1116994424628740264)) (lf 1622166) (lf 130307900350669)))) (node (node (node (node (lf 1597603) (lf 13503516619794991923246) (lf 1597603) (lf 1597603)) (node (lf 95119098552483) (lf 3359067) (lf 95119098552483) (lf 95119098552483)) (node (lf 105016045559979) (lf 128657893703776) (lf 105016045559979) (lf 105016045559979)) (lf 51133398212635)) (node (node (lf 663569) (lf 8523833451) (lf 663569) (lf 663569)) (node (lf 6789194545579406164104) (lf 3359103) (lf 6789194545579406164104) (lf 6789194545579406164104)) (lf 140200551866551) (lf 69825364451359)) (node (node (lf 18143619751945) (lf 3195139) (lf 18143619751945) (lf 18143619751945)) (node (lf 11745452199) (lf 15301640199) (lf 11745452199) (lf 11745452199)) (lf 4899528773) (lf 13134568226422340206660)) (node (node (lf 2080595991) (lf 3244331) (lf 2080595991) (lf 2080595991)) (node (lf 105015777091763) (lf 126455112319016) (lf 105015777091763) (lf 105015777091763)) (lf 13893198023) (lf 1117020816129425576))) (node (node (node (lf 1122439) (lf 140203773452495) (lf 1122439) (lf 1122439)) (node (lf 30239321546787) (lf 3260771) (lf 30239321546787) (lf 30239321546787)) (node (lf 4094124085) (lf 138555109113976) (lf 4094124085) (lf 4094124085)) (lf 120960977551514)) (node (node (lf 10403094675) (lf 141304224522429) (lf 10403094675) (lf 10403094675)) (node (lf 129204227498147) (lf 11275378728) (lf 129204227498147) (lf 129204227498147)) (lf 11806195463340117327904) (lf 17114587343)) (node (node (lf 32437673631771) (lf 3244301) (lf 32437673631771) (lf 32437673631771)) (node (lf 1466419) (lf 12080021521) (lf 1466419) (lf 1466419)) (lf 120410416455883) (lf 1044961022799544484)) (node (node (lf 14966841503) (lf 3522869) (lf 14966841503) (lf 14966841503)) (node (lf 66524279136309) (lf 139650057355316) (lf 66524279136309) (lf 66524279136309)) (lf 1008921229322190992) (lf 131407546245291))) (node (node (node (lf 9887797121271134814212) (lf 15906513073) (lf 9887797121271134814212) (lf 9887797121271134814212)) (node (lf 127005338427555) (lf 3178861) (lf 127005338427555) (lf 127005338427555)) (lf 103916399665325) (lf 68725718556701)) (node (node (lf 83418980732527781374738436) (lf 141304358887615) (lf 83418980732527781374738436) (lf 83418980732527781374738436)) (node (lf 4094042157) (lf 15301910628) (lf 4094042157) (lf 4094042157)) (lf 15235342531) (lf 1153045214564942032)) (node (node (lf 120409073868947) (lf 3211543) (lf 120409073868947) (lf 120409073868947)) (node (lf 12282388643) (lf 15435874321) (lf 12282388643) (lf 12282388643)) (lf 7315497035) (lf 128108608413863)) (node (node (lf 1335331) (lf 3522881) (lf 1335331) (lf 1335331)) (node (lf 66524279021593) (lf 125356808634426) (lf 66524279021593) (lf 66524279021593)) (lf 51132995510293) (lf 68726792478797))) (node (node (node (lf 647215) (lf 679987) (lf 647215) (lf 647215)) (node (lf 89464347790445215167578120) (lf 3375481) (lf 89464347790445215167578120) (lf 89464347790445215167578120)) (lf 8523341883) (lf 139103322218653)) (node (node (lf 30238247673875) (lf 8658067577) (lf 30238247673875) (lf 30238247673875)) (node (lf 8707709976289488486564) (lf 11274616839) (lf 8707709976289488486564) (lf 8707709976289488486564)) (lf 954875284410613892) (lf 106993846205060452603936802)) (node (node (lf 10805813403) (lf 3359011) (lf 10805813403) (lf 10805813403)) (node (lf 103916265447573) (lf 119856968712216) (lf 103916265447573) (lf 103916265447573)) (lf 8707854109071898132676) (lf 66527500754985)) (node (node (lf 12013854883) (lf 3490125) (lf 12013854883) (lf 12013854883)) (node (lf 1531963) (lf 123159530176596) (lf 1531963) (lf 1531963)) (lf 8120967253) (lf 16980484325))))) (node (node (node (node (node (lf 548883) (lf 139104127590605) (lf 548883) (lf 548883)) (node (lf 1351717) (lf 3162451) (lf 1351717) (lf 1351717)) (node (lf 33539064422427) (lf 138552693194836) (lf 33539064422427) (lf 33539064422427)) (lf 8120967241)) (node (node (lf 1302663) (lf 1693423836756508728) (lf 1302663) (lf 1302663)) (node (lf 128104447402149) (lf 3506553) (lf 128104447402149) (lf 128104447402149)) (lf 8523341855) (lf 9298167940976811344028)) (node (node (lf 10268893331) (lf 141304359002337) (lf 10268893331) (lf 10268893331)) (node (lf 7449485359) (lf 12214919222) (lf 7449485359) (lf 7449485359)) (lf 1630279) (lf 15772475619)) (node (node (lf 12684894365) (lf 3162407) (lf 12684894365) (lf 12684894365)) (node (lf 828761849185206420) (lf 136349643374616) (lf 828761849185206420) (lf 828761849185206420)) (lf 5302214727) (lf 66527500509225))) (node (node (node (lf 303109) (lf 16040943791) (lf 303109) (lf 303109)) (node (lf 125906229436579) (lf 3178845) (lf 125906229436579) (lf 125906229436579)) (node (lf 105015911276715) (lf 128658162139236) (lf 105015911276715) (lf 105015911276715)) (lf 104576584825608357357961242)) (node (node (lf 1204243) (lf 8255135803) (lf 1204243) (lf 1204243)) (node (lf 8560118009301034107016) (lf 3506559) (lf 8560118009301034107016) (lf 8560118009301034107016)) (lf 860289795624386718) (lf 123710025195679)) (node (node (lf 101715094462613) (lf 3326211) (lf 101715094462613) (lf 101715094462613)) (node (lf 16040583343) (lf 15704580202) (lf 16040583343) (lf 16040583343)) (lf 7047094345) (lf 130307766132963)) (node (node (lf 6375858207) (lf 3178801) (lf 6375858207) (lf 6375858207)) (node (lf 105015642841239) (lf 100067638165556) (lf 105015642841239) (lf 105015642841239)) (lf 16040845519) (lf 59930565173323))) (node (node (node (lf 79790579942186610048679940) (lf 17248936169) (lf 79790579942186610048679940) (lf 79790579942186610048679940)) (node (lf 56628540137507) (lf 3506533) (lf 56628540137507) (lf 56628540137507)) (lf 33539064504349) (lf 68725987057755)) (node (node (lf 801725406134829203) (lf 1153060608667254972) (lf 801725406134829203) (lf 801725406134829203)) (node (lf 129205167022243) (lf 12482723845) (lf 129205167022243) (lf 129205167022243)) (lf 11806492700915523780640) (lf 53332690051105)) (node (node (lf 10404224882845128286226) (lf 3211535) (lf 10404224882845128286226) (lf 10404224882845128286226)) (node (lf 3959873587) (lf 12483436602) (lf 3959873587) (lf 3959873587)) (lf 120410416439491) (lf 61029942616103)) (node (node (lf 6509830175) (lf 3522871) (lf 6509830175) (lf 6509830175)) (node (lf 66524279136297) (lf 123157516910646) (lf 66524279136297) (lf 66524279136297)) (lf 6107586579) (lf 131407411765419))) (node (node (node (lf 1417349) (lf 1153052362330144976) (lf 1417349) (lf 1417349)) (node (lf 8486322021408760414342) (lf 3285391) (lf 8486322021408760414342) (lf 8486322021408760414342)) (lf 139100905971885) (lf 139103322218715)) (node (node (lf 117108525670547) (lf 140754602934462) (lf 117108525670547) (lf 117108525670547)) (node (lf 90673421238059478307651620) (lf 16643981317) (lf 90673421238059478307651620) (lf 90673421238059478307651620)) (lf 55530505150531) (lf 1153045214430625952)) (node (node (lf 1286173) (lf 3424537) (lf 1286173) (lf 1286173)) (node (lf 1482805) (lf 16644186232) (lf 1482805) (lf 1482805)) (lf 100344827939109294114947140) (lf 1071984270166999238)) (node (node (lf 2886000675) (lf 3490115) (lf 2886000675) (lf 2886000675)) (node (lf 136901614297257) (lf 139650460008506) (lf 136901614297257) (lf 136901614297257)) (lf 14765695124) (lf 13429788191944845393964)))) (node (node (node (node (lf 1335429) (lf 69826438324327) (lf 1335429) (lf 1335429)) (node (lf 55528894275619) (lf 3375445) (lf 55528894275619) (lf 55528894275619)) (node (lf 94902964506261946789871642) (lf 126458467762266) (lf 94902964506261946789871642) (lf 94902964506261946789871642)) (lf 1549291054011318296)) (node (node (lf 1695903) (lf 17181909176) (lf 1695903) (lf 1695903)) (node (lf 128104447402121) (lf 3375485) (lf 128104447402121) (lf 128104447402121)) (lf 69823216705583) (lf 1826911)) (node (node (lf 10671546515) (lf 17249050873) (lf 10671546515) (lf 10671546515)) (node (lf 4228243495) (lf 1105992) (lf 4228243495) (lf 4228243495)) (lf 56630151012419) (lf 15772442787)) (node (node (lf 14832607389) (lf 3375401) (lf 14832607389) (lf 14832607389)) (node (lf 30239992635415) (lf 100066832859176) (lf 30239992635415) (lf 30239992635415)) (lf 7449731143) (lf 16712016103))) (node (node (node (lf 1351813) (lf 17114718415) (lf 1351813) (lf 1351813)) (node (lf 125906229502117) (lf 3277151) (lf 125906229502117) (lf 125906229502117)) (node (lf 7010609527555859234970) (lf 128658296356966) (lf 7010609527555859234970) (lf 7010609527555859234970)) (lf 122610379350219)) (node (node (lf 5570207763) (lf 14020102025499227553884) (lf 5570207763) (lf 5570207763)) (node (lf 58827831894059) (lf 1106053) (lf 58827831894059) (lf 58827831894059)) (lf 1144019320927797406) (lf 140202833862863)) (node (node (lf 6789122479188201341064) (lf 3482023) (lf 6789122479188201341064) (lf 6789122479188201341064)) (node (lf 3288719401) (lf 16912539772) (lf 3288719401) (lf 3288719401)) (lf 50033081278531) (lf 125909316706469)) (node (node (lf 12819112095) (lf 3309873) (lf 12819112095) (lf 12819112095)) (node (lf 828762948696850582) (lf 119858847760436) (lf 828762948696850582) (lf 828762948696850582)) (lf 53331750412361) (lf 109412288176133265261609034))) (node (node (node (lf 368657) (lf 17248936113) (lf 368657) (lf 368657)) (node (lf 96218610196643) (lf 3424615) (lf 96218610196643) (lf 96218610196643)) (lf 4094074925) (lf 51133398294557)) (node (node (lf 46730922074131) (lf 69826438225983) (lf 46730922074131) (lf 46730922074131)) (node (lf 1053944579064422562) (lf 14227767301) (lf 1053944579064422562) (lf 1053944579064422562)) (lf 5570601027) (lf 123710025212113)) (node (node (lf 120407194837147) (lf 3326223) (lf 120407194837147) (lf 120407194837147)) (node (lf 3959840787) (lf 14228267092) (lf 3959840787) (lf 3959840787)) (lf 981897982156300482) (lf 13208364209916567371814)) (node (node (lf 87046200935750735069642768) (lf 3522875) (lf 87046200935750735069642768) (lf 87046200935750735069642768)) (node (lf 8120639541) (lf 136351656640566) (lf 8120639541) (lf 8120639541)) (lf 5704933397) (lf 1071986469458493610))) (node (node (node (lf 918828892453732484) (lf 1153052362061512880) (lf 918828892453732484) (lf 918828892453732484)) (node (lf 26940786663461) (lf 3359091) (lf 26940786663461) (lf 26940786663461)) (lf 1135011022429913244) (lf 121510733455517)) (node (node (lf 117110136316053) (lf 70927023841401) (lf 117110136316053) (lf 117110136316053)) (node (lf 15906218155) (lf 17046683653) (lf 15906218155) (lf 15906218155)) (lf 55531042086981) (lf 6778806339)) (node (node (lf 2214830101) (lf 3277083) (lf 2214830101) (lf 2214830101)) (node (lf 11363464596172608782356) (lf 17046839422) (lf 11363464596172608782356) (lf 11363464596172608782356)) (lf 15906480331) (lf 1071984270166769830)) (node (node (lf 6644129827) (lf 3457353) (lf 6644129827) (lf 6644129827)) (node (lf 136901614280857) (lf 15301640264) (lf 136901614280857) (lf 136901614280857)) (lf 14966907031) (lf 15906726093)))) (node (node (node (node (lf 1597575) (lf 69826438324271) (lf 1597575) (lf 1597575)) (node (lf 55528894341157) (lf 3490133) (lf 55528894341157) (lf 55528894341157)) (node (lf 94905178115550791936065562) (lf 139652607492186) (lf 94905178115550791936065562) (lf 94905178115550791936065562)) (lf 52233044189211)) (node (node (lf 139273) (lf 8389615723) (lf 139273) (lf 139273)) (node (lf 128105521160357) (lf 3473789) (lf 128105521160357) (lf 128105521160357)) (lf 96114251522628260181950494) (lf 69825498701903)) (node (node (lf 1253401) (lf 1157564759124410592) (lf 1253401) (lf 1253401)) (node (lf 11879702695) (lf 14630838362) (lf 11879702695) (lf 11879702695)) (lf 15503777987) (lf 59930162520101)) (node (node (lf 2214846487) (lf 3522857) (lf 2214846487) (lf 2214846487)) (node (lf 11437233557518980268054) (lf 119858042454056) (lf 11437233557518980268054) (lf 11437233557518980268054)) (lf 14027448519) (lf 15638241449))) (node (node (node (lf 188423) (lf 131407411994799) (lf 188423) (lf 188423)) (node (lf 8412526040113556504708) (lf 3408225) (lf 8412526040113556504708) (lf 8412526040113556504708)) (node (lf 846779546229620890) (lf 136355146301546) (lf 846779546229620890) (lf 846779546229620890)) (lf 999920078253801626)) (node (node (lf 5570256915) (lf 14020088513050138345532) (lf 5570256915) (lf 5570256915)) (node (lf 102816082665643) (lf 10200743941) (lf 102816082665643) (lf 102816082665643)) (lf 4094042145) (lf 14967070879)) (node (node (lf 828750302635278472) (lf 3211529) (lf 828750302635278472) (lf 828750302635278472)) (node (lf 11879702697) (lf 10201735192) (lf 11879702697) (lf 11879702697)) (lf 12175256455500821782594) (lf 130307497435301)) (node (node (lf 14966579355) (lf 3391797) (lf 14966579355) (lf 14966579355)) (node (lf 3825655861) (lf 128654940913716) (lf 3825655861) (lf 3825655861)) (lf 14027448525) (lf 109412288167125515646877738))) (node (node (node (lf 368669) (lf 15906709681) (lf 368669) (lf 368669)) (node (lf 127005338443943) (lf 3391851) (lf 127005338443943) (lf 127005338443943)) (lf 8389107741) (lf 68725987057741)) (node (node (lf 46732801155093) (lf 14093889002892771967038) (lf 46732801155093) (lf 46732801155093)) (node (lf 4094009387) (lf 15033171973) (lf 4094009387) (lf 4094009387)) (lf 13624713411) (lf 141302345490593)) (node (node (lf 102815008776339) (lf 3227925) (lf 102815008776339) (lf 102815008776339)) (node (lf 12148170915) (lf 15033573472) (lf 12148170915) (lf 12148170915)) (lf 5436448843) (lf 128108608643271)) (node (node (lf 725166411895472272) (lf 3408193) (lf 725166411895472272) (lf 725166411895472272)) (node (lf 3825541145) (lf 116560715481146) (lf 3825541145) (lf 3825541145)) (lf 6241820741) (lf 68726792478821))) (node (node (node (lf 253959) (lf 1007667) (lf 253959) (lf 253959)) (node (lf 57727649128485) (lf 3506547) (lf 57727649128485) (lf 57727649128485)) (lf 4228341815) (lf 139103322218709)) (node (node (lf 7822230220957683957892) (lf 8658083961) (lf 7822230220957683957892) (lf 7822230220957683957892)) (node (lf 12684992677) (lf 1187975) (lf 12684992677) (lf 12684992677)) (lf 125907840311491) (lf 6913024035)) (node (node (lf 6241361941) (lf 3211553) (lf 6241361941) (lf 6241361941)) (node (lf 103916265447603) (lf 102264782405656) (lf 103916265447603) (lf 103916265447603)) (lf 14832738501) (lf 57731273498697)) (node (node (lf 12013838499) (lf 3293515) (lf 12013838499) (lf 12013838499)) (node (lf 1116994424628740248) (lf 16912449608) (lf 1116994424628740248) (lf 1116994424628740248)) (lf 14899789974) (lf 130307900350637)))) (node (node (node (node (lf 873787397950718084) (lf 13503584176538449985582) (lf 873787397950718084) (lf 873787397950718084)) (node (lf 99517145063587) (lf 3391835) (lf 99517145063587) (lf 99517145063587)) (node (lf 105016045559963) (lf 136354475212896) (lf 105016045559963) (lf 105016045559963)) (lf 52232909905995)) (node (node (lf 1187977) (lf 8523833435) (lf 1187977) (lf 1187977)) (node (lf 8560118009301034123428) (lf 3383707) (lf 8560118009301034123428) (lf 8560118009301034123428)) (lf 140200551866543) (lf 12913153249393756454942)) (node (node (lf 2214797333) (lf 3219847) (lf 2214797333) (lf 2214797333)) (node (lf 12819226795) (lf 15301927012) (lf 12819226795) (lf 12819226795)) (lf 40136939708425) (lf 13134568226422340206628)) (node (node (lf 4228112411) (lf 3260715) (lf 4228112411) (lf 4228112411)) (node (lf 101717107957927) (lf 128654135607336) (lf 101717107957927) (lf 101717107957927)) (lf 14966972619) (lf 1925227))) (node (node (node (lf 1237127) (lf 140203773452463) (lf 1237127) (lf 1237127)) (node (lf 56627600613411) (lf 3375461) (lf 56627600613411) (lf 56627600613411)) (node (lf 4094124077) (lf 139654620758136) (lf 4094124077) (lf 4094124077)) (lf 122060489179290)) (node (node (lf 12013707411) (lf 139104127525053) (lf 12013707411) (lf 12013707411)) (node (lf 129205167038635) (lf 12080021509) (lf 129205167038635) (lf 129205167038635)) (lf 11806492702015303909424) (lf 17114587295)) (node (node (lf 50029859676187) (lf 3260685) (lf 50029859676187) (lf 50029859676187)) (node (lf 3691421747) (lf 12080783412) (lf 3691421747) (lf 3691421747)) (lf 129206509478091) (lf 1062975421309026468)) (node (node (lf 8191210140627843104918) (lf 3359031) (lf 8191210140627843104918) (lf 8191210140627843104918)) (node (lf 3825655849) (lf 102266795671606) (lf 3825655849) (lf 3825655849)) (lf 6107603027) (lf 130307900334251))) (node (node (node (lf 1286289) (lf 17248886993) (lf 1286289) (lf 1286289)) (node (lf 127005875298467) (lf 3195245) (lf 127005875298467) (lf 127005875298467)) (lf 103916399665309) (lf 105180088500219139439820828)) (node (node (lf 86321931657363) (lf 141304358756543) (lf 86321931657363) (lf 86321931657363)) (node (lf 7315267629) (lf 15435874309) (lf 7315267629) (lf 7315267629)) (lf 15235375299) (lf 1013431976714698912)) (node (node (lf 837756402579759250) (lf 3227927) (lf 837756402579759250) (lf 837756402579759250)) (node (lf 12282388627) (lf 15436226662) (lf 12282388627) (lf 12282388627)) (lf 7315529805) (lf 131407143526599)) (node (node (lf 2617548835) (lf 3547567) (lf 2617548835) (lf 2617548835)) (node (lf 101717107974313) (lf 126456320278586) (lf 101717107974313) (lf 101717107974313)) (lf 12544200348022960848916) (lf 68726792478765))) (node (node (node (lf 9961593105864873607174) (lf 1666398938913718322) (lf 9961593105864873607174) (lf 9961593105864873607174)) (node (lf 89464347826474012186542088) (lf 3408249) (lf 89464347826474012186542088) (lf 89464347826474012186542088)) (lf 4228309039) (lf 139103053717709)) (node (node (lf 30238650343447) (lf 8658067553) (lf 30238650343447) (lf 30238650343447)) (node (lf 1433647) (lf 11275395112) (lf 1433647) (lf 1433647)) (lf 1026932878448541828) (lf 15504023779)) (node (node (lf 10537361557) (lf 3457315) (lf 10537361557) (lf 10537361557)) (node (lf 101716973625493) (lf 123155503644696) (lf 101716973625493) (lf 101716973625493)) (lf 1695823) (lf 57731273269289)) (node (node (lf 15235080355) (lf 3490127) (lf 15235080355) (lf 15235080355)) (node (lf 34638710399019) (lf 125358553464916) (lf 34638710399019) (lf 34638710399019)) (lf 6510256153) (lf 15906676941))))))
set_option maxRecDepth 524288 in
private def p2458782 : Prog := (q (q (q (q (q (q (ReplayFast.packedGroup 6 0x332e2b68cca99bb0cfc54e8aa3126a24b44da89d513860dbc26081190729336e39e873b0af220040374cd98e7a1cec2bc84fc9977169465d4cd7858e1f4a66ac8210fa5334e47788d299a31bb43eb87ae999f1bb43eb8c6f0f5e330e5478a9f14a932ee1938092994f24244714c9f8e16007a637c45311e622c2630cc6f183a225c44e8c21184632ec6308c9f198632ec6378c1d113a308c44b8c211146302c5ab8b1b15b21194231806f194e18ec29e8cc511d5329e6378c1d112e308464f8cc3113a308c20f890511d1327e6378c1d112e308444e8c2316ae228c6058cc31636327c24f8ca6999b2a7c4c74cc398de307444e8c2319862c6c5ab88a3181620c464f4cc3997631bc60e889d1846225c61088a318162d5c58d8cc311ba33142d0863b083e2312665c56f118133262118638998731bc60e889d1846225c6608c20997731bc60e889d1846225c61088a318162d5c58d8ad90ce219cc0378463197633146648cc311cd332664f8631198f0adc21a4cc58942127c0494cc398de307444b8c21113a24146114cbb99760d8c58d8ad906c2007c6378c1d1146302c44b8c21113a308c35c85470c7e10a4660c90511cd32ee6378c1d112e30844518c0b0ce22d5c56c867300de118c44e8c23197610c41778c88997731bc60e88a318162d5c44e8c231636128424f8093193e32ea65fc805118532f638288829977225c610889d184632e64828cb7905e238a65aca4119672a4c53f4cb187261d3c657c9c5195329b45284c9d848e092462bcc57001531f6103873e98df31bc6548c2298e7128435f88ea98df32746108c6f18e60b1416382bf16ae2c6c56c889f18fa302c2a6854b0a8a007c049806f02ba0d8c3398ca0995b03241b84ca9993a30846398c6f0f8e0b145ab8b1b19521284049859f195724144714ca998e631bc64e8c210f8e329e48288e4993b31bc63982c5058e0afc5ab8b1b15b2225444c8c23181615342a58545003e024c0378c9d02ba0d8c2508ca5831e10ca650c433037a18e264ecc6f18e60b141638b5716362b6444a88991846302c2a68c9f003e322e0ae863898f724bc5224c79848a0e4a637cc73058a0afc5ab8b1b15b231ec63c8c23112a227c6108c0b02b605740aa809318de1fe403787cb0ce2169c31a4c7998f631cc16282bf16ae2c6c56c8c8b18422264605815b02ba055464f8c7918de01bc31a8c998af61f2a645cc7b18e610ac64c4c7b98f618fc605889918421fb46458c7b0c7e302c44f8c23113232246104c7b991631cc16282bf18f6302c44f88991846308464e8ca119471fb43e54ca18f7a236c4614c9d91021efc46188df086531ee5ab8b1b15b218f464f8c23112a308463d867300dd322e63982c516ae2c6c2128c8b184632746108899181618fc64fc6bb0d72024a64ecc8b184631cc20e8c9899371c1c4414c99920a325e41188e4991b1cfc39c87990461322e6398425057e2d5c56c8895113e30846058465192d31ee338863c98e72d5c56c8c7318f6220421b8c8b191a308c44a889f1842302c2328463192f18f4648c67100dd32366458c7318f6220421b843916ae2c6c56c84a1093e31e404987cf192a308444c8c0b0d7218fa645cc7318f6220421b843916ae2c6c56c8c7d1846128424f80930a7e152c6454c7b98e62d5c58d8ad918f6308c64b8c790fa6324421b843506c20d8c646801e99232c6c5ab8c7b1846325c63c87d30f9a31cc56c8c951922308444c8c0b0a96024c24f8c810871325e63d8c2318e62d5c58d8ad9094210d421c836106c6007c64887d1192a308444c8c0b0d7618fa64ac4650ff132465ab8ad90a9a150c645cc0b11323084232846300dd31ee6398b5716362b6444a889f1842302c63d854d18fa10dc640c36106c6007a63ec895184211946404c7b8fa21fe4339863c98e72d5c58d8ad918f60604639815b02ba31bc6428c79184622546408c210ff231f2642c7cd0fa60bec2b7806e98e731ec0c08b5715b2302c642889918e531ee5ab8ad918f605740a88c0b113e22646118c210ff2322648288c298f72d5c58d8ad918de32440ad815518f6007c1b0843119121f343e987f90a96308404988951915324664881610306302c44c8c2119271fb44644c9198162264610889f18462b6458d8c6f16ae05343fc8c8698f72d5c58d8ad902b60554638854d0ff21f4c610889518f5323e1918204991b2d5c58d854d0a92302c049889f1917127c6114c89836a2d5c58d8ad9064e024c41c85a1184631f444a889f1842302c0aa87f8990b302c44c8c2118fa2d5c56c818108c601bc2b68c84990f208c3e64c8598162264610889f1846320e48288c099032d5c56c8895113e3084605846318ff15140374c7d96ae2c6c56c87d10f9e1c34387801f02ba055c605889f18f7308c63cc83b1072024a63bc94718eb017448fc91f127531ce3fc8c20923324640054c718e1a15343e84c6f8e1a1c3c00f4c6d8016017448c8a8b127131ae1c98c6994fa319e54f89be98cb20140374c63900601ba630c90511891fe63fd87f900dd317e2a58c5d8d7218d262dc48d11a5316622988b098af01fc48e8a8d128d31564a3807e98a724b454a4c5189b2135c3e54c4f821a17d2626c2590ed9312e3b183b2989303bc2f44c4787b22e3a622c3c3079e2e9a621c02d017a05fc0af808100dd) (ReplayFast.packedGroup 6 0x17d407d8399137e24d451f8e9b167e370c1aa81151cca220a74dc21519c124be5af808515ee141c28d875109ba2944441892f067a27141c9439d810a2bdc1d2839d0bea220c74cc4dd0a3536e66dc89be9d2f181c5a54e9596963a4e3048b36942b018c02f8a150d561ad43424a15969e2854747ce8f16ad3a461da888e8f8b1f1421c4e8f8bf62d2a746c0a5014621bc45d886a9d170294051890f1d131e3c4374e878faa1c7273ec0d706e12916122874e942b2dbc5a786410da21a845a985bf113e39bc5b3888f111634bc73e8b3f0f2a28543cd8b3a942b2d7c5ad86eb0ee608545a584ed19c628fc5228935125e29bc50a887f0bbe0cfc06b8b4307d22cda742c3931d072a8c740ca83138539f66e18e7d166d39fe3ca8b5a9cfb180c5a54e7b954639e65418a4e9cef08541b68d1719c539d63f688409ce7028404f83b507aa39aa738c7070f9539be5a78e6d8c022d2a735cb37021a04da734c7fd0e75399e1c98a7115262702732c01900361c42731c2451675327e57b8ab50e12327a730c21506e9397e1f781389cbb020c04084611aea129a72dc0a50146208c3f6886c9cb310ec1b64e57901a1d3272ac66d0c69394e54f89b49ca310ec4644e4f87da2232726ccb50e3d392e12f87709c931e045a54e478cce2312722c5510c7d390e38888829c832aa44eec4c1126724cc4ee4e3f901e1d3271ec43b01920ed41be8375167d38ee1a3839498a7314c5214e3987c60d4c1c14e37901e1d3a716c8971c5938d613784be9c6713ac38e4e3188ee0e52716c8fd1c5938be44b8e2d8fae22c2715c2450ea138a61ab8359003d389e1da848307312476546891c9c4b07342634e23839631de63b807e9c430b8416d84c69c3f0cfc1ca4e1d8f721ec42ae85369b8f22744078dc69c37071c24084c49c33034c1b74e17887a130270ac23b0e9d384e1e78e11868210f41b64e0f92720172706c84110d5382e3c08e0989da1c7248dc90d16dd246648d89189bbb028c6ee4e0788a623f44594e0581ae0dba701c07f103a25345188a689c030aac15886270c4a05040a285350a5a31b26ffcd170e3d27c654589f088df135c2b5850288db11bc034846c9bfb2314461868118c937ee37586ed1862208461b4df9912a22cc5478935153a316a6fbc0c3022937d612c82a49be715d42b887389be320b412e87689bdf332c2a74dcf8a32373a6f6c57709f937ae28b8de90ece17e4416882b0226024a6f4c01d0a2e1d9c3b6882d04c5379e3bf877917dd37962bb85029bc720b44374de1814202943728b569bbf00fc02185f89bbb018403180a5101621c26edc773005e00c4566877f0f0a2b8456e8dd98dfe1cf26ebcdd517e21e145ce4dd58eee1de45c94c918ce6324252ac8b7151e24d452a8a6f0f5e187c43f4995932a24bc4deca85110d253e4de894f110d374e44f8db49ba309441d749ef94da27ba6e7c82b0ecd37363c887689b972b8c3eb8ada9b930bdc0374dc78906234a6e2c6e904761da26e1c3ef111d37061f7888c9b7f22bc6decd13151d36ee4118ca69b732a7c51f4db788a634326dac48311a936ce0138023048a1dfc13f4db199ca28fa6d7c7730f1e1e546d6cadf1a122b6a6d5c22d0f2e1cea631c46908ce318a6d4c7011105161611687970e021fac39d45838b0616124a7c933151124a603f8929129d369e22484129b4b22043e64da382ba18fa6d0c4d50a35367e40c88d09b3b0cfc1b84d9b87c622426ccc68f11a9365e23088c89b2b057421c4d938ffe01ba4cbc933132d36463f5886a93272a0c4c94d8f9a2628fa6c6c3e71b171e6c4484d899b0e22ca684c029004e3422632c80318c9361e62989b89b0b1bac3a64d838dd61d426c0c2590ed135fe52089909afb1af46bdc83d11c528d64688d13146934764728d1d11cd35e619180929aef1a6c40a88d89aeb0f8c4474d73936e275a2c2c58511a126de54989b69ae31a842f94a41952629026b7cc67131d35b66b188869ad7203c3aa4d69937e2a7c4ea4d67925a2a024b4ca8b12d1359621d84c09ac72a0454189d89ac306f42574d5f91aa16444694d5d80fe05244a3896b951a25aa6adcd1511a9356623084329aaf20bc6aac5b910d9354e3578cb89aa31e544454d4f89f601ba6a6c35307c60eb26a5c4431165352649789949a8f21fc4da8a9f14dd3516359854b0c7d350e27a85e29a8320240374d3f9052239269ec5170bf134ee4598d3994fe34de5498a909a6b344c4da4d33922a223a698c6ad0be534be3c7888a9a5b319c4da4d2b8f363462694c8f50d262352693c6ab0be5341e68389949a4b1adc2fc4d238a9a18fa690c6630c71347e49989bc9a3b1afc41880929a3729fc54989b706e1285e1a983df075d24c64988a1694232a4c5084d1987da224268bcc7b1375345653e8d13953e2a72688cce514f9343e35a85f89a1b191c4594d0b8a1a1d32684c6eb0e41341e5368a849a0b0d7c1ae801e931729ec4c54d038f2a2232680c411139324d44e44cff868233f6013802506e133ee28385f499f31fcc46149eb94f627aa67bc6f310fd33d6283874c996732cc4db4cf38b7e2b3a678c35307c60eba677c915111533b64b7899f94ce267a675c34108920db2674c8ef110d339e19f83b9048a0dc43a889b519cb2a7c5254ce389da1c82670c6eb0e3d337e45185bf10fd)) (q (ReplayFast.packedGroup 6 0x1d7c7464f0199521d3277fc01b0182391274fce9f11c53bf644e88d29df71f2421c4ef986ee3a7c4734ef78102017c77ac0c502bd341655a8af71a093bce37f8ef186a6220a217c377014a028402f8063085e1a1476b868a9db3241475bc82911c53a5668a88d09ceb3b7c46a436586ca220a729c0a501462034407886d0fda2d8a49cc461094d10be2178b67127219dc74e49359d6e17ca217c939085e2d6c1bb806100be3b6473a8b6f11ce223c44588e3076a1dcc41489350f36210c5af8b3b118610ec72e846b167e127410a8b43067e09141b68e53137d39d649c867716ae2d4c349889f119a3b642178b5b1dba34bc5af86eb11f223445518a83149e39d47318b431d2a223a73ac0a50146020c0428e8d1cea21c2731c7730f36398a74ac3e91d293b7605280a3101a21b474587ed16be203c5b14ed9921e24e275cce7b11a124e61bb80a50142017c03186890dca24e4548c915073a2d9a49cc377014a028402f80630d121b9448a8b67127210bc7248b5a92730ddc05280a100be018c34486e512723b82540c2530ed124e61bb805f00c61a242178b5b16d6190405280a10dca23b45a9889915e60254558888714fe2a045498a83121a2a445518b6f1dc622bc4598d4b167e1f8c3f087d70876115c5a3805d16c60d5449c8a8b1dba251446988d50b221a7403f881b19362d7a217c377014a028402f80631db21a24372842f123539ce69c8886885f3b6402f80630d121a2c5a98b6b11320ddc05280a10dca23b43208eed16ce10bc5af8eef1d722cfc7398ce914fe2a4c5488ee29d7319041bb8eb89ddf1dec5a54eb9885e2d9c57b80850be2146c26a85e91696389e07789c38c1a2cda217cb67014a02843728b6b0be217cc28b8b4b13862cfc3c4842e93872d2c2f980fb014a02843728e27152a2a0c4e18e730c1a2cdc0868b430906387a739ceb91ce62d0a713c8ed1dc510be07d86ff16d62d9c47680a50146020c0308ab515ee0e747138b3b0f0e33a453f8a8115262a0c5488aa31a9622bc4598b470faa10ec1aa8da910d61cec406822711a6007c1658475018210ba713c0a3013e08b439d82a705421f541ef823b115e2d0c54a8e811c4d3bb605280a11dd724543724ee988ea0eaa773c3551b513b963c587689dc7114c4594ee1922a2d9a76fcd15110d3b7623a808100be120c23e8b43168e0d6c2198161018217ca76dc9110dc9398e731874e9db30ddc05280a11daa2d9c74e8ed792261b9276ac7fd014a028c4878ed38f2a21c2768c47d11a53b3e376871e9293252403f4ecd8f121ce2765c7fd19113b26406886c9d8f3a0c1ca4a39947628e2762c0c90bd13af600d815d1c89330e66187b09d6f03ec1ca4ea78e721d6c2704e9f921a242474f4ea18142027c1f78eac9cff1f5439d4e6b913611244594d4b9136352a666c79b11152a7643b8392942b2d8c411886c926b20a44118b5f0de62d8a496cdc3166d24ae43f827f199a29ba1bbc37716de3a845b588f31d7a24b4495888f16cd24ae75e8ea716860ddc7508b6b16de285434786411d7224aa496cebd1d4e0ddc7508b6b16de28543478641076a24b45b3892b912a02940518e6b0ee6221c53e8a7f126a24ac54e8a9111a222bc40687d510d939ae44a80a501463ada496cb43111639ac2fa85071cfe22546da8773154624b4527879b0f1e2cec5af8ec38dd638aa735c88b168622543ca8e6b1b862cfc6da84531d5d3b0645982151d7f2a6c68f836c9d7b3a9c1bb8ea10d1e190404280810da21b043188b6b16862dbc44a8083010212bc6da8a9d126a2a3c459843b08a6110c59f8b471d770d542194eb98142027c1da83bd07922cfc59b8ead81de04e2753cea716ce0e747564eaf9b7a22ca756ceaf06ee3a845b58ea716ce2dbc47788950d1e190405280a319d21dcc7568eb790e221bc3ea880d1d6b22bc759cdbd11a13ab675383771d423ab2758c60b166d3abe1bb8ea116d63a9c5b38b6f11de22543478641014a028c53e8a7f126a24ac54e8a9111a222bc40687d510da3ab636889169d4f3a9459b8ea7111e1b44755cb571d5318245a54ea786ee2dbc7508b6b112a1a3c32080850102018402f83e307ce11cc59f8b3b11e6114c4598a8f152a24d44968a9d1486234446a880d08ea11f45a3835b1d4e2454360863108653a9e05280a311161dcc3c7886d0f2a2d7c3ea8e9b16b528de69b8a369d4b028404f8ea3821a0fa409b4ea1942a0214040866d0cee1b0274bc6f30e9939ae0408af700c62ad408a801b017613fc2f44cfb81f633ea72bc33f06d9292e2838e56925f032449749bf937e292c1c9874f08ea20344724e5b81d20e221cec0a1013e0ed41e183db1cd62d0a1bbc05f00c61aac35a8689142a2d5c05280a3120a396c1ce8c8910e221b440688e110522d7c5b186f30ee6020c040806100be3a5c5b387950f36223c5ad837716750e76355839d1d3f2d9c74ece9716ad38f61fa80ef07f10e7602f80630d561ad434489051cb6222c421839c86ef0ddc59f846b042a38f449a8a4b0e9e1d341228507168617d41ad81111106058421c8203059538f64da8a3f0e4238f4497c4e30bd10dde0318ab506ee0df444185e909b213fa1cecb6311161e3c5af86f30f2a2d6c3cd8b3b0ee6223c1da80a50146020c0408af710da23943ea8475073a2d0c2538245125e) (ReplayFast.packedGroup 6 0x3c6449c88c5191237f43ea87ed100a31940c687fd155e005458f823307120cf478f4f199e2a22fc591803f0082399c5818cf1160e24246318aff048a2c3c3bf88e5101a208c59386f30e9e294453689c51a3a210c644846116163bfe1df8e4f868e11dc1c94d1d9212222a662c33d1105318e3cd8e4e917f3c8c72e89091a3a3c8c4848e5d1e4a20c418c88e30d563c9c3cd8f25063220c44848e5d11c61aac7918f271e3221b47338f15117e2b845da8c1b17e231942348dfd137f17ec60048bf921239747918e671e4a20c418c84a311c61aac7938f1910da22fc5d38ac517822f1c63284691bfa17ec5e148bf921239747918e67198a3c94418831911c61aac7938f1910da22fc5648bd517b62ea463284691bfa17ec5eb48bf921239747918f151cce377c23a8cc51e4a0bfc41883190946238c34786ab1e4e318c78c886d0fda3c4c1a389bf048a22fc5728bb7182231941df88a708d20e4c6fe89c118062a4c2df8cdf94e221fa4dfc7ed0faa2af478e8c651bfa063c78048bf92123a441228f151e4a0c6441889091cba238c3558f231e4e3c6443687ed1e261f543b984a3011a11d46ef8e67072626fc4e089c5153e2a4c5368a3f14e229443a88cdf1dfe22fc79a8ad10faa31940c785070ee623146fe818d175a2fa428e8725040e0e2c1c483ef1bee17d266fccdf0e3a13b45f54c638ee61e5478c8add181a2f2456d8b1d16b230945ee8b9b10da31941a383bf048a229c3f68c6302ce0e4c61388c51bfa27044e286f30c822ffc5498a6d0b7e272c50f8a510c4e3804312874f028610442c5852d087e31da792ce5d1e463c940494f39848a3cde3798cb09e5b088439d4f258d7e3caa78ecdd71e39377e7918e5d12121ad447388e31b76377c4188093036a06e431c863f0bf219c47964f15921234ba6bcc0411af1399e79189091cba399c7948f251e293ca6418849f11c93c8e35e8cb89e3f3c4c5918b0f162e2c9c58987771e35399e4848f2319121ff43f687d51cba34bc44587730f36210c47188e50d6a1aac35e86bf1e6a399c0498b0f1e522c6a733c47509463c8478f8e669e6b37f4799c02d006217a278fcf1f087a3cc65eb8f2f97aa17ec5ed4e6797ba10f41a08e669e5b136c2a84f2392123974791882f10623c9404986bf11ce3cae0dc85f29e5317ec5894f2392123c8c4454f2790d221bc40185bc9e47242472e88e511c61af435f86ab0d6a1dcc3c787950f363c6479184a301263c9601f80430be93c8e23a843b094e0c6443687d5117e1fb478585e71cce3c861a0833f177d399e78f8c25184e2ffc5e48c0d173609143798cdf076e399a78fcf131e3a0f2c7878c011cee2fc278ecf1317262e5c5cf8b951e3713b466f871d18f629d278cc8550b7a15cc4604e5d9212017c030875f1906231478c8f1b11ca11ac3af8e5d11893c6e4848f1a9e3324243af88c50876320c3ea8461167e3c6478dc84311153c6676a8b5b014a028c48488e51d1621bc24e8b5f0ee61e6c5a18b3b067e0edc7874f158126331478a4f17894a3c5635f88e69e1f08547878e9a9e271bac3768c2e9e2335fc13f494595162512787cd1706d93c3626b85509b631d346d8871c9e1700b40c58c6498c72b746318bb29dff320c4628eff1e023194784c02d006217aa780c18b0bcd3bfe5d68ad118c529965458a649df30d041b64edd893a0eca74fccaf07253a6644b87d7115d39be44a88ae9c5308ec3a84d05814a02843724c9f956a2bdc7144c8190421d9a509ca831425290e1ad888292072a0c521475f9cde2d9c64f842f06ee020c0408ab515ee17cc2f8875f1206239c44783a5094e3a6444184291a0a320274ccc9f1cde2d9c3af890306ee021457b88e30be2222c3ad8e988ebf10bc7378b67193e19b45a7866716ae1d7c75285ff166d259e54189668ebf2dbc7378b67193e243c3af4de19e022a92682c4db0c7d1d7e5a183771cde2d9c64f85f30be2120c447888b0ebe1dcc1da8b430a0e03ec0408af716be341408a83ef07e22cfc59d833f048a0e544e28a6d14a23b743a94d0595ee021400d851a993f0ddc5b58c9f11da23fc6f04c9f9a0a2d0c5b583770c8217cc07d8e9f167e327c77c8b47113611dc7464ef98c8210bc5a183770be603ec2f88ab515ee320426d863f08523be45b788951dd7120c7464c9f885e34141bb85f31dd617c457b80851dfe041c4418c9f1d313bfe2f98081156a2bdc0428063022a02ec2f485f30036220c77f870109fd3c1e1f988909d3f10bc775866316ae39bc5b383770be634140408af7010a018c7508b37022a37dc0608f0716de220c77f863f0f863a7a783c5f301822d0c04280631e1211d42468f07168d3c262f980c101f62dac5a188cd010602040428063095e07341e08f07168e110c1a384c11ad20e52783cebd0872220c776c7c90c7d3bae1bb8e6f16ce0294050805f00c63bac3464e8d867e3b8c1db8e8c9a0b39bc5b383771dda39bc5b3837700be018c34685f30be204446824f058f2a2242682cea500be2ad457b80851a0a146c6d084dd0bd23bc40794d058a2e327c682888293db2a0c4f64e6f9cde10bc3318e9c9e071bcc4078a449b2336445ad4e8d952a3a041ca49c793be271a3afc42f06ee020c0308ab515ee021403185170ebe220c6408ef70c7e15443f688210f9a0804164475f8eae))) (q (q (ReplayFast.packedGroup 6 0xbdc1194aed8a9a15143178ad589fe178a557c34107962aae10a836c953f11dc1df84be95271f2c17787d2951b07341eb84c695170bac1184a8398a21c0427d854f0f9529ee1098ce094f31de47874a778e1237aa53ac7091bd1007e568801e94e72b145394a6f95da29ba536cad914d9299e5748a6694bf2bc452f4a3d95ca28f251dcacd147528c65608a3094472ae45114a1f95c2287a50ecadd1439286e55e8a1a941b2b245064a0b95aa282a049cab50125282655a8a08940f2acc5034033955a00ca4e9c02113a500f6015803c809300ac0244023812e00d40114093955e024a00bc0170125005600a80928027004c049401f9626007a539cb07003d29be597801e94db2c6c00f4a679656007a52fcb33003d28f6593801e94772c3c00f4a319606007a511cafb003d287e591801e943b2c7c00f4a1b95fe007a506cb0b003d282e58b801e94132bdc00f4a0795ea007a044c089003d021e043801e8087010c00f40418082007a019c033003d274e555801e8117022c00f403f807e007a02ec9d300b9002e4e9800a80ff28c403f4925946224924fbca3113ed256e518895a8dfb299c37e493f94ce24fa493ca67124d248e5338922935b299c4d6497f94f625fa4a6ca7b1299248653d892093ff29ec50d498394f6260a4afca7b12bd255e53d895693fb2a3452f49f3951a27ca4cdca8d133525565468954934b2a2c4d24999951626624c3ca8b130d278654189e092e32a0c4b849fb9526337a4b9ca9312e5279e5498a1e93972a4c4e549b3953e26ca4a1ca9f1285277e54f8a1c85cf277c17341a993be06a20bdc9df02f5273e4ef89ce8b2728ec2c9497d947625f24a8ca3b12a102e651d80b893cb28ec511456794da159a269ca6d09a5252e536894a83e329b40f8487f94f221fa4f1ca7710fd2786539887e936729bc43f49b194ea21fa37eca3d0df9172650585c8934b281c2e449a3941a17224bfca090b91164e4ff85928acf27ec2b3497d93fa159a269c9e509a525ce4f084d292e3278c269495193ce134a1a8c9b306a125364d8835085cf2694173494b93460b9a0f8c97f03e1250e4be81f0835325cc0d4417b92e205ea05cc951017101fe4a6807e927f252c03f405d9286017249ec93d00b9249e49f805c8017249c0054925924a002a491c92300152486490800a99af1c3c66b4a55912e2952700c8a51c013c6e3768f1a99bb0eec66e4e778f0a39da6d8c6eb1b613a9e3848ea69bd7005c6f54de9802e37a264ec0391939333e44b8cce9e331bac78c4f418e023e5279dc8f71b8d35ae3798d6a9d37010c79d4df786ba3d026acc3551ab137c63bc8e9a99ab1c2c6f84101806e040262dc70719a90cce04d8332839f02640e740dd804a0372288c8a118b5086601382188437009c10d4103806e040a126c0390499092e01c824a89e700ec28844f1805213ca023c02909e1008e01180468b6b02742da45b3813a16ca06dc02501b531be44a8c6e99a722546694cd1912e33426efc0a51bbd36860218da09bdb00c46f64de58062379228dc03f1bed1406021851a809700c4280403d807a012a2dec0a50b7903ce01680f281eb00b407a40f7805a03da19dc0a30675075e05081d683b702840ed4049807a012265dc0431975045601f811484d3010413442638082098a27ec03109f903e601680f8847300bc11c41d981420762133c04104cd09ae020826a84cb010413245038062140a27fc03109fd14160188504846f00bc11b4233805e08ca11ac02f046908c601782309ec700b47b14f0d8ad63c32237c03108dd3eae3cc88909f530d6c7a24fa7839a0f342604fa5831e1a347d1c06d08e53e862a586349f3f152c3e84f9d8f36224a67bc5190ee129c65498a7119ed251e4a38b7a9f3721a42cd88709f333e245fe4a5b94da296a7c0c36d13732a0c4dc4a579526295a4a3c60d17d124ee44a8f85102a01fc4a38a8d12763e043ef87dd00b93e5e15b83289f2b1fd43e5856b0e713e4e0db84329f231fbc3f8806e9f1f0afc2184945928a01fa7c6c2ef05953e2e35588e69f13181c5f44f878e960e4a7c2c6591f07116c4594f81916222bc22d84590cae01727bfc31306220e4a7bec4951ef71a6446a4f7981a6116c1b74f7782ee0dba4a0c05d146225027bac64717f515d6434857510dd3dce07d83969ee322544584f6f8dd62ffa7b6c6a10be1247648e800a923f017448f89a89b4b369421849e994f627a27b5c30506060e4a7b4c2c508613d9e21d8f6581920dba7b1c0bd02fe03da7b0c1fd03f610c27afc8990c8e22ba7aec2eb08613d6e12386f70e9d3d6640788d09eaf0b1c2184f5586aa10c27a9c43b040e0db27a8c6b511d53d3e21d88b09e9b15242704f4b887210c40c08c849e931f543e64d939002364a7a3c71f0e4a1bbc2784f4584b20eaa527ca83149e1d3a7a1c347091a104a7a0c25f07653cfe33688c51e7b18e431a82fb0302332c0374a9d837212ae0de85f2895312ac04684a894a3293c5288a8314da2a8c4e28a9d11a53cee24d8cba9e4f32cc1b64f258d0219fc0374f238cf619f40374f1f80d601b42354f1d837a12b278cc775110e34443a84e67870e0e0c0c580f49cbb110c5f04cd999b237f6018873c9bbf15d42de493991fe3b8a45fc9091cba3c547338ddf117e00fc020808701122abc5818cf118c6) (ReplayFast.packedGroup 6 0x222c2f8888f0ee6141c1da90a5149a38fc6978c0ea15b2d745908c76a0b3407c2008d35185226965f7888f134a34bc61249a5a0b2182457b44018682172c80f83d308021a4c6068ad316a21bb410a8783110e29fc52089b713f61c7c390836d06e202bc3ec87db099e111c4d28e0e8803407c20050a7842a4292200c4010f06427e3c38bee88030f4c1a085cb110e29fc53e8a41136e344c46a88d10922123c40a8401181a2c545a88beb0dda085449f89b30e420dc405784e50b9110061e9888714fe26dc4f38a410802181c5f7440187a60d0437682150e3e0db43ea87a30876100446586410c5114760f8901f185a2e9460b8bbd0a3a1a3c55783cb1376347c6548a89214e30fc2f88507213d429e7f88886a13f223c445877317f2427c6978ec2a13f0fa43048b8a8a3b2ef41a08c41174a2dbc5988aef185a0ff484f8c3f214e2abc21e89bb136a31ec6548d2f186a14745fc50ab951a2a7c5c583e917a5147644783b511161dcc10a86eb14f226cc39087d50ac63cd42e385c51182063c23582d10a3a1f9c3a88a5d047e2462853cbf91116429c854c78f1869429e4458773111e0ed45b68b3115de429c5248d1f155d429e10a83410dda4294526871f0e42138c2f485e3019219041b889b513be26cc28e874d0ea2204c3d1823f0c52204483250a5948226dc390892f06e1427e6168ba51fe20f4c837c88714fe26dc55741f1a03e3544837909f1846308456c8b571732302c5d890630d361a7460e8c1f07a62d5456b8b1917da1e1c4438a7f150a26dc0f88c1b0dfe1ff43c490a3a10a1cea850c10d0be5427e8378d5121321a4c84ecc132137181c5f550999aa2425e8448c3ea12b1be4849c5c513f507c665483410de627ec2e385c521221d3c409894912420ac410481f0a123090c11f8c56a0df3544837908f987e42368448c22a11710f41b750898c0e2fe2842c2071c2541be6a8901f20de2e6460f8bb107a64212843c80f1d2b3a5444350859fa62a8c6b3888721071e1c5f6506f9aa241bc840d07b187941fe443878717ed41ee3038bf6a0df41bc5dc90718c0e2eaa837d01f20e23f4c5518aa9137239e46b3893320de2e8423e843d20f60f2c25f82771df141be7fb877d20dd41f61e78886a0f710f423e8ae916ce2e8483183cb186e12fc77c826f1c6d41e60868faca0e3407c838847d087a23545518aa91372359c499906d0dfe41e41e78e13110e12fc13b8ff6a0f310f45d083cb0ffa3be4103873aa0db10f46188b9d20da0f3c709907784ee12fa83ac73d0e720be411850739be616f2838d01f0ee611f446a8aa31ace1e24836506f910e0f4c7fb506d98622e741e98886a0d704341d65069888a419e108836ca0c71fcc8318f25118141962e385c50286315a831c8090e02230c17b82ed0e7e1f343e884f90b4237ba830c9f11c1d417638087f30f9623044618ccb20b9417e4e68a211c02104282ec18f0d09416e4998aa8a0b33efc24683b9048a3a0c80550578f2a1cea82ac78b1115414e5518aa1155226e44e5893320a30dbc2098fa7098205a40558195209f052406e904d92ae25b2825c48d07294126379880f13f6411e55088d0a08b1bfc3c58766a08713e427050418f121d9a81fc6ff0e7140f62cb85bca07712442478c76a07322041d6503781ba248c4ac50359a5e306a4a5c213087e0cc4155894aa0670fa44475031828a31b2817c957127940b63c7888ca05729a440e50298fda2302813c78f18352d4e5a98017002600545055025936a2aba811c9c7072540861a089fa92971f6c4a5501f9142229c60b501d92be252280dc35d04c940667df901793f62a8269ac47d155e34d446a501592d63152809c3d9079e2e32808d011078e0f4c5d35011971a0ef45c7500fa01a3f0a557c43d155d4036450889f17b1402e1a38392a0130ae43e750078bd213542fa5005983e191c60950038d7a1afc00b50019fba13742fa4fff88ee110c25f4ffd858e3d2a712cb991c4a2dc27fdcffb171e0f745ba4ffb87920f1c5b84ff9979a1f5c5e44ff79732181c5c94ff5836e05827f9cc230c8e305a7f8cc2d0f062e927f7cd9300de13ec39f4fed86420c941024feb84ba1dc27f4cbcf17c63efc61f4fe7858e3e443e64fe59f221f2a7f1c0910b3e3f863e98a9305913f7e44d889717c13f76021803f0be93f6e0e686cc9fb3226444b8c109c6f1bcc71b4fd7811e168c7eac1150be93f0e7e18fd388fa23527e6cfcd1fa330ec3eb8c2c9f9f06dc0af4fcd98763f046164fcb9e263f263eb871c9f8f30ec6168fc5888638ba7e1cdb5177d3f06376871c9bfb00bc6fe4fbf891a23527decbdf17960d1c24684109d8730b45d28c351d862f4a7ddc02f005a0e1a7dcc70f1f6f0d5c4414fb5908e214c3e54fb3913622545f34fb18e1a220a7d6cfad1f5f3ebc303860d16fd3ebe5f6860b16f13eb660f8b870c122fd27cac7090ecd3c3e1ab888303f20e0a6f5c09f007937a66f48b8f07822dc26f4c3d7077e2dd266fcc190c162e02599cc190c8e3032597cb2b0d12178a595c5e9031a178a593c35911052c8e08883ac963f226444d8bd896370ba43e64b1780d6057a589c02f005a0e2a587c04300821dc2585c7cd160f1cfc545c1f515152c0e5b983e9174d2bfe38087cd0e7608045454afb842a33aa57bcbc907d22e0257ac387070a)) (q (ReplayFast.packedGroup 6 0x2dc487cc0d71f4e43de6b9836ea1eb17cc2f8810b020e057c31f859d09b615447ee87f921e71c3c15e87cca1df2cec55e84450d1e3cf464882d10d322bf459c861108fa43bc469444588fa23547488aa912662a844e58aa3137210f423e8afd1672184477c90f1088a43ba878c43d038e1302222c44506820b5423e8410a1df2a8c4dc9081155224cc55089cb068211f421e8f3f097e104c1b7807d21db02ac875c14912de26b419950b58ce63192840c341088e405606c836e9e7f2aa44998aa113962a8c4dc834108fa10f4209841106de12fc055814906024052196c1f107fa0cb44508b6f216a3102196c1f1065a3cfc84050e9802e004c02050e786de05ac20950e58c162e22871c7b10aba1ee2829c6ff0fd6414a86fc7010fee1cfa866c6ff20a71e2439d4f3f87fa3cfc5788b6f174a302461f866d07a623144608f3d08760bec4a78c2d0fe643342354f3f9e7e30145ca83d316222d3482986990d2e436e7008a7f151226dc4e5893321a70d0423e843d21a53cfe86d83cb21b619b446288c105f610ec78483fd21be3f4c3478f3f0c7218d4031808516ce310c4a785eb16b61fcc786494f842a1e0c4a78ef8a1c3085439250df8cda231421d834121bb436455150db8cda231421d83411742436c551901321b1436e3368f0916763cf43478fd2a1b326e486ac36f21a303242f3432d83e20cb45d18c4121a21a3c44585f301f643543ca8c2aa1ab223c1e5834108fa2abc21e89b5136e319c4eb83951f4e2f441f48b88a1a343442685051955224cc55089cb154626e41a0847d087a4142868cd3517450cb61fe832d16de42d68638c08865b0cb45a78ad1172a2d3458890530d1e1a6434b8f3d0ce2324474890b517fe202423e90d521a1435e1868d5ca1ab10f41a08aa315422aa44dc89cb1266434e1b78413097e3e9c26080ab02d20cbc06e8957129142d65a78ad120a61a3c79e8c910ce619c485a8aa318ca434646182f308fa234c406886d207a17c279ec8c51e7a2302829c3410c2211f421e83cb20a62352827c0ab209d433e3fc88c2865b0ff433688c5065a2302866c181031618f42f590cb8b3e3c32864d0350825431e33688c511820bec7848f3f218a062c0378ccb0c7a02f47e750c58cda179a196c2fb0bce062c23541f183e20cb45d88bad140317ec5d54401940216ca196c1f1065a1004861cc1f17fa43063008bec880307c41968bfd181616fc80f8401217f354460c5035939e2aa2200cb9906822abc4da89b30dd640d2196c1f1203e0cb46048c17080242f62fe8c3e880330242df8ba5080242ee6a88c2ca15f17fc5c544018682222c55789b513661bac854432d83e2407c200832d215e1a4c2fe8bfaa1730f4c834c34120d142be2fe90aea16f0dc42eac8790baa1c82857c40107a6380482eca7d1a263f4a700c8870f0e2fa23d3c35f11050cb680f832d182a30f43498d3509a33544615432da03e0cb4268869317f6304c85986930d1e0d042ff8b7d111e17cc1da83e901f62f1423e83951a5a2aba268d01f1fa50cb655089e715460d041fe90af180a2b9c5948b65182616fc321869313c2189c31286e9028205140a1852b1a6a30a41738c3720ba1fcc46188c10fa2063c17683210d0a0b242bb81f50e7d0b9e2688aa113ce2aa470086fb0a5a14cc3d3891d1232383c62a844504220cb417350afa15e1a4c8598aa3216b26e455750b39aa23032858c5c10b862462857cd35155224cc5518e8113720d0423e843d07963e9c25f8ef904de0e4c445888f0f2a2bda200cb950802409e2fe8ba088032e5c5ca86430b7e100228ec5ff16e110063498afd15760d0423e843d11aa2a8c5508aa91d0227844e589e71266104c20886251f4e05140a181ef09a22dc448e895d111e04041da83e9072a2e3a0f8d01f03e210046108b99181630645d8851d20de307a28ec3411732308c447888b0a3a307423e8aaf087a34d44da89c91a26104c20888d30c420aa440687ed13661ba43e6451d8ee60ed41a08b99042a1bb48528aa10a3939d634789a581f617ca28ecc2308fa234c4079026880307c480f851d08022e345d98bbb175e1a4c23e88d515462aa47408933134a2ee43c18e74934b223c1da90af039a269458150af911e0ed459f84c108763cd283bc5c7124139d623e83d91ce9269680582451a5e2ed2200c51d03e2407c1a08401134a0f4c8378c0d0d2611f421e88d515462aa44dc8d6712660db483b8886a0df0f4c3c1906ea0b31f544614e258fce017453149a5a03e38946068c290d262692824c26f2015389680f8d3506821a3c3498c13111e17cc1da80fb08fa2abc21e89b5136e319c4eb83951f4e2f141f48b7c880310041a0851d03e2172c80f8b9b172e1a4c23e843d11aa2a8c5508aa913723a046b389cb1266104c2088fa7028205148248ba120263894443504996e210f41a0888f076a0fa425f8ef906de2e3c16d8f6b041e03744c4c2b5133e2562200c51d03e2407c2008b9b172e26243b9888b174238963c08b9293131a4c7fb8ba1111e26246978b9c93130ed43768afd15760d04407904911a2171c2e28aa315422aa47408e79214a24cc71b874d041e141c48e85f5131203ec82583b5171e092c1f48303087a3892200c51d03e2407c2008c1518561a4c69a44018682100482c868f0d26303460986ed042a) (q (ReplayFast.packedGroup 6 0x1eb44f0897f0006453c3058b64a2af18448a391558d8a39aa8a4c3cb068211248a48bc322a6439e7c28a95151e26e44e490e6a2a72d345678611068211248a988d515462a844dc8e811a6e272c1ca8e6b0826067432b9124a2a72c445a68acf0c220d048a591519a6e42a28a4cb11169a2b3c308834120a223548a4914f1ef33e146c38f78a29f1a5c34c83410892452c54a8a8f13722724689836f08261044469914d819a435a8a5c6970d320d042248e6b1162195c6808c7512823154530914b11a62a8c55089b913964494209514b8682112440b830d08221f944e689b915f534061a08d00a05f40bc06e5149871a184489c868f228f414446a51458e021cfa8a1c80f1861450608683ad0bea0ec41ae835f0bc61354020513f8d1e428289ec7a9056944ee2a285bca2732f0c8508b7aa26f043409a51358b061b32899c5e7180944c63038b48a25b182c594512b822e3eb2893c4f90bc544961a0906906de249c055896f029142ee0f8912518462e941e586551cd62a544dc85fd15f642ec61f512583e20ff47d9847d224a2e64893912b07960d04224912d11aa2a8c55089b91a6e0dbc2ec8e6aa25b0d0422481a1082627344dc90bf95f642fa895d1271732184489683cb16aa2b5c1a084491cfe44ac4694e7f8682112440b881b061a307460d84110e0e1e3c4e689cf13722a6c77c8afb1162081c73f8c18a25b2e645aa8ad7163218441e5912ca25f0d0454a8a8f137227844e48413082207bc3d682b500ae08440a480d106e544b61a084492252357c895caa3154226e469b89cb210241a473584130cb6447c4b48e0ea2530d04224893f128a25bc8948e6b1162196c32e8e0f1a0341a416c8d01136944a61a08a95151e26e44e4911f0825449e5cc83410892307c1e9894f1832449c53f8a7d1a6e272c68988b10822234c3ea87a50552203488b87cd1839449e60f8b992107420c67451258682112432a8e6b151e272468984130822234c46a86990bf62e4c54a861108920f2c18689b906823be4834836f223e08242e7896f13c2267c891c7ad0569448606c8372a23f0d04840836f01a2052288ec6eb1ced0cb62fe90fc83e30ff40f8832d167e2eec88e90c7175944765008bb0a2371bb45db4ec781f63b1a88cc8c51186202464844458de21bbc48e432d83e20ff41968c2116ae11148638bfc888b308c5cc8b55163218442229113155e42fa88bc6ff0e02306c88ac80f1839444e21e847d11420d044da89c91a26104c20888d311aa0684186859109a324a4519869e888b430460f432d865a111462084d1222317fc5c4510f8b82170c48e41038162040a886c7010e75442e37f90450a2e3362884c1fb059113465d183cb11422e8c1a085fd187a11f48828aaf09a144164da89b71a26235434785f3215204345e850a993822a841ca8e7511a9111619681f1088a228485788a1174a17f461f83cb206642d48544445888a2e941e58341220a44245c590f9887a43e2884d105174a17f461f90a986823544819888b185a2f4c55789b518ce0e4c12290a8a20b17f461f85ff1716440e81990b588ee2f4a813c9b3147e1c7a222c445204e42d422283d321f943fe12f851921d143f62fd8bf4a1f7025c04d8282918f441446350b58c22111481390b50d321a5c23e8d0311a643f434790faa1fb0d0421e90f90bfa43d61a08b2916ca43d44da8c6713920e5480e80b1082543d61a0908106de03445948b65203a43d44e0501d872a3dfc80e8100a1f70d0423e843d21f217f45c390a1179d43d64e5841321ae104285ac6111fa6340e55189b920d242041a08cfd155224cc55089cb08fa10f487884bf0826104477c836f065e078406885fd02922ca44b6896f1242267c87782b4888b11141e58d029d4b2d0c7528b369a07111487e8d0306820ff487d90f50d1e233c87f9103139a42d446291058876104c880c13b0c711b2636484c0a16b42d43ea83410ce610f453c8c651a5e2b8287fc3fd101a0d0446188c108763c7c3398ef908d626d417989c9082604ec43685bd0b2a18fa87ac4451a06440c5518fd29a07340c10a83fd1fa61a3c87d90b521e943ee02f80610ebe11ac46250b5a1f642d479e50f587fa230c4608f1f0ce611ac46182f3118219cc3af843b119e1a3c10a880d07fa43fc4db89d71f4e43d287fc8c305e62304339875f08760854406834107fa0dbc06b90f5a1fe43d2676c14919da0ad287fc79510d143d603390f51701340e681849121fd340e3088d030d2e440287ed0fd220a3b42883c79515b9441655191039372384287eced1088a43f434b8699220311f455189b9210208543089101155224cc21e84c101323cfc3fe8b1ca2032a8c4dc90811542272c1088209042a0d0430883fd1186230421d875f0ce60dbc209841108d603440a4806712de25ac4cf8aa912662a8c73c8207098212fc04c832f04de09dc62a82b51c6e2c7459086ff0f16336a87ec8d1155224cc87e849121e143fe554893321e143f6308844511a2340e5518aa113962aa44998d02a1f71ff456e4d03937242041a08cfd1d0211f421e8d351f4e12fc77c836f08261044197833104de08240688149201625b44b7899f056a43bc4908b0515f22c741f48d02a1df170437c89e0888b3a4459d8abd088a1a3c79e8c910ce619c41a083fd21de2034467843d21ea) (ReplayFast.packedGroup 6 0x24cc4dc912b08fa41b2895cbef21471bfc3fe90a2a0ff1bf45518d6722562e8c61e83d320fd44ae30885cb0dfa44ac8c9cba1230b22841e59050a25718442e588a107fa182c8958b71230a404482851858cda179c07180ed0bc63c2485086b3021a17d426a9185008544ae30885cb11420f4c82846fd86821bf45cc8c1f07a645bc347912b16fe42845e3847d0be62fb407d8787072a31a4443519186ba463e3878882a31b050431346fd91421bf47e9518b836e031a8c4c1b70c79461e49f897aa30b3f3c1ae863d11061c3c78650db84c21dc2621c17f017a03ca37ec6fd11420d041fe868f0d26310c5d08c3d182619b431c813b08fa436c8c1c341087a3e9c20991819396275a86dc69318261a3c4bf83b921b626dc8544c438dfa181c6218bf6a2ff1df4122888718d2402a621c6070d263fdc34788a107a611f45f5834107fa19b486d8f090c7218d42f185e7136a04ec2b5817f1392104c621843b00c2319446450db8cda3c242f185e70c7218d4064817f017a057c26b856b06de023c040843b0aa21fe446450c38682436a37ec6fd2185435e1a0836f0826104406881a121ad1bf637e916f22fb1a4c5fd85fd182545ee3f988c8a2df22847e950db888e3dda7f4c56518e91bf645083fd0dfa436c7df8fe921eb17f45e150dba2de45ec34b86991142436c34b86990c2222842fe8bcf091a0ee4288843d21e91bf637e917b8bfe182c6024e198682111c70c5179868243e237ec6fd22df2e848b5c5fd17291bf645086fd1fa5459615487cc8dfb228434c86970dfa436e5a68b11180a0f4c86d46fd8d1e07c62fe90a1170d000e1fe81f11f66000c5de8bb10dfa2ebc323916522e62a828b2cbb1175e1a4c7e946fd800607c41fe8fb3177a2ec4308916b0dfa2a8c5508aa91d0234dc4e5917322de2e9c32c865722c945d622588b105b210428b2c48d068e2cf455f888b111e45d41da8e0f08860e544b491651e8545be499903322de2dca8bbc491091e31528bac44b11621f8c3ca8bb2a2e734dc6a546fd800607c41fe8fb3177a45ac5d886fd0d8a3f4a37ecbb10dfa2dcc6a58a9b126645ba8b8c7e314f545be44783b522d9412e1a3904aa2db11f489d46fda0662e9c2468fbf0a221a3c37e8d371d22426a8b5c00322cd45a62088415069e05228b3cbb922c741c45d851618efa09146358ce88dfb22cc457844b089a1bf28a5c5690b7944ee2219103839a130284dd0a1174e42661a390a895ff2cfc0098017002a28c237ecbb10d2e1a643ea8b3d16022afc40686fd18aa31d43f087dd17662edc3ca870115fe220a37ec80d1036205c5da8bb70e0e1e3c3e588671b9e44ea001c1f100061bf45d283cb174a3fcc7358a951372308c57d909918591bf600183fd03e23ecc37e909aa17f34dc73546fd87961bf27bac6551ee91bf600181f107fa3ecc37e909b97322e5c23e90ba8dfb000c1a081f108920ff47d9909b181611f437e89b51a3e27246898a9b0826235430b8e6a8dfb11f485f8c0b068211241fe8fb3183e430c37e8e6b22c226d44e48d130826185c46a50b3a22e1cea84dc00307fa07c47d9847d21ce42ec5698b1516a2426c60990b3136a347c6898a9b22962352859d0bb15f642ca85dc6470d2639ac6de88d48007000c5d283cb2176000c5b68aef184618441a081f108920ff47d9910321ce422461f9163136a347c63389c91536104c2088e6b11620b6432b892712de45941ca8bd32066455a8b2c19d016205228b1cc09211230fc1fe8fb321ce0d04224836f22c22a545478e811392104c86a80ab17160374819895317a625a41ca819d02914586224834122bf0dbc0648e6b22bb19042f351038006308c8448c3f2206455e5c590d58c122fe26aec6eb0ef21c82680c34121a9000e85d861107fa07c47d98003173211f41e5800796aa2b5c58c83410892001c60f8d01152a2a3c4dc89c91a260dbc20988d311aa357c0b580ab1cfe06846ae4d018682112473588b10aca3404513816d02ee104c8aac36f210726e44e6400797fa2d5456b83410892001c8418a8f1392344c20981a111a9420e1a084491cd622c432085651a02436451389cd02da104a513c65f124e28a2003c0070dfb2a546b39082800f2ff4224894f16aa2b5c1a08e6b1162190486c89cd000e05dc1b78d1f1512420a003c5650682112432f8a27145628a44b4805d20d20b643ef89b51a3e105c544814919d2001400380b70efa1bf44d94003a17618440f883fd1f6611f40019155076a404c8ab515b802a286a8abc88f1741455655d8b3906821124873915511aa2a8c55089b91a6e272c77c836f1cd6104c20882d503c202ac32b893d1282249c4c189a112de086c0a48e2f00f20ad28aad0e715fa2ce41a084490d321a5c8aa8a95151e26e44e48d1306de104c20888d30156435a001c3fd1f660f2c0015149802a299a4bfcbcf227e2e1a001d1490c220d0422490e722ae437454a8a8f137227246898cfd1df241a41b78afb0826104446988d5041202ac1868699029225b44b78957133e037415a880f0f5a27844bf8003229e2d6482a8b5ca1bb0d042248e6b0c82455486e88d4a2b327044e58412a1cf0d0422490e6a2af18441a0844922ae2a5454789b91392344c67e8ef920d20dbc209841111a6235410480ab061a1a640a4896d12de255c4cf80dd056a))))) (q (q (q (ReplayFast.packedGroup 6 0x44948948bb5101e2edc6288a310e1e1f343e582bd18fd44a63c78890a24b0ed4365c6cb098144861eb916c84e31bac6ae874f04de09c425f511f8cb211344594003807a000c5dd890f1f8d444e3208e50a2070d3c20950e787ae073426250dd848a402a85fc6f7047e1d3a859c5e32157135c824c56b09fd3f1e01e9166995b11f4881403d800e2e9465683cb007928de51b86cc807b2e9422483fd1f66308c01e8c2d042a2bec4dd8d1f18f62a6c73588b11f8e1f548ab8c230caa30243208af122ba178c07184e31aba30d44108707110631443e68201161d00f68468c3f08920ff47d98b6f18462bc401e8d1f153639ac45886410caa1f546048bf90bce18242f18b8b01c603b427c84fb14be01bc382822520ad00f6611803d181217ec5fc403d974a423461f8ceb08920d041b780c917f2308c3ca860922ba2e2c7358891152a2a6c1f48e8112662f4c01e8477209132b600380031882243c656403d974a2dbc54684c721562e2c0e0803d027141460e680dc9ef317f46044e7f8c16308a656c007211d1b1e054810080fb081c65640078682000c450807d0d8e2c6456b8b551732243c610844908fa0f2c0038bfd1ef223546af88d31cfe41448598a95151e2a6c4dc89c91266420420984c1034242ee8c381cea167228423e8ad716aa3de446983cb08922c6473588b10c9a1f548898aaf19d63064103879521653de61e5844906822a8c5508aa9137234dc4e58933210239ac20984c10c9a196c0ca9124800f0f2c23e844911420d042e590bb0d1e001c2f98f7901f639ac7468a9515362f1c4dc893321420dbc260811f16fd42ee1e5847d089222841a088d515462a844dc8d3722bd4146224834107a246144da8d1f13922a6c2098e6b0342193489441ef83de44f27bcc3410c82185c2f384130192455279fc9b906dd1b1e45083411e7e11247bc8b3915fa1b1c5ca86551cd62a5454789b91392344c23e90bb0826104446a8d5f11a60684186868f18aa25ac88f9069076e2dc48508b8e8d8f3de479f8449115201f4450834100060ff423e90bb172e11b482888d50d1e17cc07d90bf16e244fc5c783b7072a3a3463386c713aa130285fc117079a44ec83f89d70c8242fa828cb970b962af459d844911420d045518aa120a226e469b89cb076a0f3473588b1082610445b886410faa04ec15485e70bc6224406480ed10c20dcc10382fd00de15ac31e504f9a6e27027bccf3f089222841a0904f08fa42ec7bc90dd0caa39ac54a8a8f15363a044e48d131266104c46a8d5f11a60684347912f2242026c54f917ca1bb3de445090bb17f60f2c82890e711aa454c34791389ef311241a090dd07a2228485d8f79228d44be01b803915f20e6c8508b04a2430d0454789c908220c342098a951372453403f893f18aa26844b7912f0b86443c0a482092241437632a91851b0f361c7354f7987a2437445083411ef242ec5678b11229d46161e88e04a2fb2cd48508b40a2f3361c1b750dd8bfe2d32827cf3f089222841a085cb22f21a4c34c847d22fa0f2c87390dd152a2a3c4dc89c906de413c209517d91420f4486e83d1153624cc89d4de1903214346f08d9ea2f3172c450847d2176461446a514d804a009c1b951058c8e39aa834c3cd22f13cfe79f800300fa243c5d14f3f80fa22841a0800320d2243c5968b69180e11f421e83cb22f22e248a686930d321a5c882913f21022f4479f85112152272c86b514d879611f48bc8b89087a228469a88d518562a8c554879513723a044998ef9097e09bc8058bd121a70fa4448506991420d042e590d322fa2cb45758c150d2611f421e83cb11aa2a8c5508aa91372272c4998ef906de41a42088413232a12fc1048141028a0cbc8a651838dd627828a6c0dd12a6266448c90950569434e2e5861108fa45f48c28b69165a172c450834111aa357c34786990be603ec8a68b8921422f441dc83952152441463389cb13aa434a8a6c8a111aa1a646af88d316d22cb4308834107a210f48ca918313b2275c4dc89cb1c320dbc8a68410a2fb01f44878002a2d73f3c31e50a39886179a83fc5e7188618e2836c59d0aa138068c486349a073014196c32d183d26263f587388dfb255c06e42e79a7239aa03ec00300fa22a448b407d8dfa2a8c4dc8d6700fa30845cc8c1f07a6221c3b987830efa30648518c1a80fb1bf403e898917420f2c03e80030dfa26246028b6516522b9c61e8ba11542279c55189b911420d048408d0322fa304c2df864313f6189431386e90a5605140a182e71a6a30dc61487f30fa21f2c54588470e75340e37e807d131230145d088a10c22340a4c4caa31ace45ac1e985fd1c0101f637e85cb00fa1a4c836919280fb1bf483f906d174230f46099197233630c41e588a116ca2ca42e58aa912662a844e58aa31cf226e41a0906908fa10f487890d30826104425f8ef906de01f40a08145041209dc13780dd1c6e26228cec507189d466e5d08aa31372228421e83cb1a6a3be461482071cd31e2437f8e68a31b19248c65199986e1bb46145197955224cc8cac47d225710f47d3506da0f61bf483f860b0b9641b45cb8aa912662a844e58aa3137222841a0901308fa10f47098413082212fc1b782db02820514180833301ba256e4ad89aea0db1bf45518d6707a6221c30387730f061df45518d671552) (ReplayFast.packedGroup 6 0xb2c21b501588a2405270bc3b708ee385a942c321012620e41655283934e0cca940cadd0dd6287a93fc793112149f646a8d5f09a1495e7999256a4f703ec693459b8b36024a921d24315b149e67fa8093064210e293bc1c10dc149d64769273911e222c3cd83f2a4e33ccc568925b8022003c006925aa4df45e4458526d905a0c743b4526b84c61dc2934c81512894956018802f0ee61df492a4495892a0e540d288d4a4cf1f848708561115d49960558146a4c70c741655261892a03fc1ca525f8f2e1d0292ec00f001a0044748525b8c0628ea86bd0d7144d49662668536a4af181456852559bb22b82925c011001e00342df924a99630914658839f076a0ee47dd8ac0a1e311ec8785253914212447bd4171898a05c425f5251920e238a927c20f221d493621082c8a4971ad45055249842e113c1b6524789263dfc4695245858a1f32921c011001e003432086551e12007a920c1c101f600b4015811b02622ae291fc483072548f64508ed0873f0044007800d073e3a4291dc8951dc548e641587689c9b1e0c10a8e4d110d48de0de81b7086948d6016802b03a606e409752338d62024a917cb1311c50e7e008800f001a0e7c914ca672443180451d4e919e66007a589c83124410e7e1cf8ac106aa3a44589922900ce01944878470a4533a4444752158ece3f5e3b6882d04c53a461cf8ac10022003c00683ef14463ccc5688e910bfe2b62748ce91073e2b041f7839f15820d4c008878f1fad3a4644589151e662b4444588ed073e2b041a98ac506aa2b2423b8011001e00341da833d15b2243c4848a6f15e23ecc32a90a91a6e48521cfc011001e00341cf8a6f121e3a42900c065005a00ac91251078dde1bc448c4e919116441c5668f3315a213b43b9800d001e00441cf8a6f067a3a4445f92290f1e1e6c578843b087a287c50d88c3141a1bac10a87ed06b635745728ac5147e203c1229200a4370fc4447439f88a63ccc568923315ba48bc1cf833d243548ce3ca839e9faf3f5c2f985f10a3648c604785009faf00440068fd70d5a140428d85f4a45f0ed41e68ab91bfa0edc5624dfd805a00ac89b439f873e2af61da8890873f2b3491789bb18f60e7c55e88911e662b44008800f001a0fc43018a22873f22046fe8add1e662b4456684ed0022003c006826d042a376c8708d5d0faa1f5c5708a3d10421f343b48891063a0e7c131522f910237f456e8f3315a20cf4008800f001a48bc06b8ab911220fc450d8453155548be19e922d88a60dba915c88b24531e5490d8adca44f0fbc55c5225827204d40d681d8a4470c9c2509221905e024a90fc8971b7628f290ec1b50c7d486e008800f001a1e3c3cd8a1f14364474566521981b2485e27784e918d94856008800f001a352c506835514623b8c44a890915e1484e4d98a8ea423167c31e4ecf836207623fbc2171d9d1fd63fb87f500dd483e0778384a41b119c234806e9b93230c460873b031e3722903c46308ca481a905c3952413271c43f52079e4a01bc2bc88c0a18f431c33688c51182118c232857900dd48160aa863ca40710cc1768438a40333943a751ff8612079c15951fd9d7610dc18f8f8ca3f708b439d51f988a60f2c10a91f7920626e48fac71f23e721ec1b651f18362075a8f7c49d086147b62ac8046a3d731844538bdaa3d313b42df91e793621c728f2c89b23c731845ed51e196ae00540098a6c9dd308ec7744c818e0e32028efc4590fc622c28eec6f1068627ea8edc3e30755476601d8c7523a1475e35e883d11d547560d98114a3a71c243858a3ca3a316340d38c54a39f0e541878396a39b09641f382a2a39703341a2836ea393114c1e689b912060dd41b680d3019a21ec1a1871f0e421f843f184e518d9353e2f385e9031e353a7f0c8811fc1471e3c18886a38b005400b803ea3871a6c6cf51c18d5236828dfc60317e9253e1e9894ea37b20843b451bb8f0e33a28dcc5b90db946de2fa91b58b4636828d9c4e30bc546c61b891af9a2e35728d6c4fb1d9946ae34d88d0a3531ff48d3c913118146963028b80a34716fc313519fa33e2e228d0ca7f110d467e3068bf6a337244c4625197a31210428c9c5d906dd32ce659836ea313078416a82b4a30f1a8485041e583ca086a8b3c8a1139a2a8c8b3517d8dea27828b3c4110f4a234a8afca8f13be18928aac9cf1535454e0a2814101b9453e6b38ce89c0b0f34702514d8bce17a433a914789aa13fa89ec6630bcd44be33a84fea24b1ab435490e8936331ec4d8509b806a00e458e8fc7842a09fa6a0cbf30c02300a403c8071a81341687d821516b10dde1bb8d048bdb00b40188ad10cee17b21bbc0a1014a0ddc3734c7f8cee179a05cc5bf068203440a280b884e310ec462403da0b62352001c3fd007a2ef45c68bb11142000c7e3847d04e21a3c3498baf2136352c54d8d37126644845b990a118fd426e3208655175a179c2f985e30be202ec83f810b01da049c0af91290c6e16746d04c7fa1360efc5d3427188fa110c4508bb1171a23545518aa11552240c73c8d371266352c45886410caa191c3ea8bad175e2eac8908b730bc6179c27180e301da31fc897912522522ed4448879504e22eca897cb3f15821dcc3c2877f17662ed437f873b09f213ec518822500dd31fe5b986410bce03b407185e308fa2cfc5608bb1101a)) (q (ReplayFast.packedGroup 6 0x451451e4f339bb600ac560800d0022003c562806708ee28341cf802d005e0e242308f3315a229bc56c88ff070e3eec54a8d6724562ba4715c3ef0bfe288a049c43b073e0044007800d116622e471788990faa28f4505882311d61aec35c8093251e0b1431987ce9bb72b14033848315e224340338ac509062bc423a8f8a9963225c53845ed958a120c578890b24f1019e7dd802b15822b141cf806700ca00b4008800f001a00bc83388ed070e0e247158ae907da286c2f68a6f08e223fc4798ad915e234bc6a88ddb1e52287c56e86eb196220346538ac98d5e48ca2f6cfbb20ce38ac57485ed15b223e445f8af08bdb38ac57485ed00562b041cf802d005e3eec833838908c22b24008800d001e0e1c1f68a1b11da2b146978d511bb6287c56e82450dd60e4c4e089c5195222fc5788e37114228f44fd87ed0b7e23043338a0a9c573eec83388ed0022003c006890111ee23f456c8af114de17b43028ab91c561aac9174fbb80562b041cf83b51f75419e0158ac1073e00b4008800f001a00bc83389c1138a3a044e38a41142232a44ec8a8924562ba41c3838907da0fbc21d8a1b1446130425f832f066207140e681c915b22b8448a8ddb1a5e287c6a88add0dd63a445598aad00421d443a7858f18aa31d42778d5d0e3a082c2b2910f023e177a833c011001e003483389d91ace487c533922b80562b041cf802d0022003c006802f070e495c55c83eb1436221c3c1925515b9487e0158ac1073e00b4008800f001a00bc1c383ef24e2288a905c64d113222ca900c90f1a5d419e562839500562b041cf802d005e0e2421d8ab495c300ac5608ac5073e00b4008800f001a00bc1c383ed143609145708ff5922a34ba71ac44f20cd3596227836d07230b6c25f427191fe1954735402ba4e22ae4138839102160194015802d0bab04c476785f28b3724cc6b243918022003c0068e91158a0e44578848304e201940ec927115720cfc1db839f005a00ac008800f001a166c439889d147a17544418da9240204c43838add07e203ec50f8a1b072a1de410a89c11482338c51d45d584e22b64008800f001a487a2cdc00d001e00442cd8a6f158a0e44578848304e22b6447c806503b249c455c833f076e00b4015813101f60e544e08e8115462354469868f243e29041389271157248045788ac5067e0e7c008800f001a0fc444185f114361ba428389fb1c6a28f46d4870715ba287c10a87790baa339a71ac80f15c2243c940459b958a0e44578848304e22b6447c8453248622544598e8d153624cc71a4391873e49c455c827100ca07641c88883006200b401581310bd203ec2f78ad1001a004400783910d6a282c1388ad90c86492c37486bd012601947fa8ac5073e166c9058a0d093e4a3c21c871106420c743b7878f243f17f4533520b867e0edc23b88a724152b9616284388b370034008800f07221ad4505827115b22b1419f921f0e022a5457288a31272166c537521f8dd21c0457288a313c1464e4c1821a8723166c1c84ec78b1a1d322cdc27115b20044007800d117e166a71acac5076e2ad692084c0872309c403281d906ce019c008800f001a29bc2398ec704e22b649388ab9005a00ac008800f001a480409880fb0722166e53385fd1d210e46229827115b223fc9388ab9158a0044007800d1e660fc45688a1b0caa0e4490f893887230cfc1db8a95153626e4740893306da38d41c84271958a0cfc1db8011001e00341388a6f08a6166c47688fd15d23ccc9158ad08b37019c032836704e211cc2cd8af10d5649c455c8e2b156a3b1e562839f00ce0044007800d08ea11dc5068431250a23aa715c02d0056074c0858130956b0034008800f0b362bc4355827114de49c455c8ab51c5622645058d710be2042c48688e319763e2a715cac5067e0edc006800f002209c453784530b362bc469380fb072a3a344e08641136e3c248c98ad08b370034007801104e229bc229927115722b1419f83b715662ab4016802b09062254479859b072a03ec09881c1098227644ea89b91a260dbc4698d5f092a02a480e459b91e622542298ab3155a00844e08e811a6e26dc4ec8aa318de48ec1b69289098223544698d5f05c615940b98307033631da138d27115720034008800f158a0cfc1db802d0056166c57884831c561a3c3508a0b113e09c447686d71b6a3b1c09842718b362bc40068011001e38ac3508a0b113e49c455c85ed0b7e2b14241833f076e09c447b8ae9111e0fc469792351436287c811c87f0da7091481142718b362bc40068011001e38ac3508a0b113e1a3c562848324e22ae419f83b7005a00ac6da8aa315523a04499839501f604c40e086d304e21302715c913158a166c578848324e22ae42f6800d0022003c19f83b70be603ec1ca89c5195217c42839281143e48a41cf8011001e003444783f11116220c50d87730dd238aa940c39f159a1804574888b0eae220a91ac011001e003447b8ae9111634bc3ca928096270c9c257459ba4e22ae4355890711c6239c1938b13246a04a4085859b0dc948d655a802d005604c42fb81d319752c4e9388ab9246a2c4a93ccac5073e0194008800f001a11d423b88e711ca283435786b10d4a49e2947c2c5093e10e2946c45309060cfc1db8aa315524a2e4dc8e8112660db41c9826f2513114c47984bea50f) (q (ReplayFast.packedGroup 6 0x4b6e3038b569c1b1d7c9718b4f0bc64b6c05280a30106021448492e716b61bfc38087290e5a3832973c75f25c62d3c2f184d900c61c4c27f52e586061302971d2db122a3a3a970c4d90a054b7e0ae863c9cc7398c96ece7b11a54b6e1bb8b5711161d7c031879516964b5c2f192d98bf62d3a50ac0a501461f543eb8a14a5af136427f52d5917e2dba969c4d924814b462f18b4ea59f24341bb52cd8146027c12c83e505494b2e050809f01060204042813702620fac1f280c915fe2d0c19f845324dd4b264918350a58f03bc2f352c584a60a82961c72110f60dc2960c4db0f954afe2218bbe9bff1e1410a8dff155d4af62308f54a093314482452bb977e2f9c7818be0a5730ebc2f683aca30306346f6801b01e92a7e23b8347153e460420852b7858e1f42957c3870706062c95752b586aa0e0c959c45d08be01ba958c3570e0a0e1c1c1873b0e7a062c2bc92af85f601ba647c70f0f760be46478f4aa55b0d841b18a72a557127c41d88eaa553279455352a78e0a1cfa952c6b702b218e2951c57b031e01ba83bc5c520ed4a861aa920ea53f4a6c33e8f2318ca4a7623188c2a5372314460846518c94a663fc846911894a5e48189b923e61c8294ac7912527095c3b44e338fc238ca948cb43002a004c00b8a72a50b1c0c3828a728d931b2436288b28d932a6c49986c8a5030d5c1ac8fdca4f3234c6af8ab5060e3152938c8fd11ee31027f0c3590e0e0d5c587835306aa3f8426d87670ee249763c88262a4b700a40138724a4af017453187e4a4ab1c5c8f95211a42218e2926cb37002a005c0098a22a4970cfc863c3b70725003600690c6a40f0034903520d801a4832892c00d2249471600691c4900f003440347f5801a1fd2867c00d219d37260068dc89a9f00346a74f3d801a3cf288cc00d223145060069140a1ff003487f50e9801a43a27f7c00d1fdd418e00690629fcf00347f34ffd801a3ff2044c00d01113f960068fe4810f0034043403f801a00fa045c00d011501060068040808700340214b0f801a2c3a800c00d20013c960068f249b2700346c94f23801a3c8a7a5c00d1e953e460068f909ccf00347334c65801a3192648c00d1921336e0068cda991b0034646406f801a01ba642c00d19091fe600687f8992b003464a5243831e060c21a52418af213fa91ac56b0a9d48ce176924ca45f06040af522b8cee469a7eec00d1fb948a617582c8a44f060c0b04f27877a0cfc7938886a447007c2fe8a6ca43f1c1c3b851cd870a0e241f682329bfb241c46048b988a622e23b5c70710421daa109c213041631b255cc00d008200fc19e833f068229cc76e8a0c8043083c1a183708023044c1d6400f87ce3e72006c011001e003492e922924ba0044007800d239a28ec01086031bfa2ae28e6d25d00420044007800d07d2496c51151458f3633ba6c3cd8719d5443e38388372489419e41988e49f7722c4439871e9e671e446c04f09889e085c1ba4e918d6e17ca715c5010bf1379e198821304f5376e0e480d502f52bc621e834114f12ba634e88d495c3044c1d94ad9901e3bf2568c4e50dde1c822dac5830b692b362438c7695931e4c8e64ac58c6a169c3e54ac190721ae44754ab58332066c46a4ab3875217e2556c8eb108e239a505c1d70dc917b61918264873f22c4181cd3713ad019e13283b2805f0c3c017403183d2077c1b6402f860612fa016c34b0b8627ea015c0a918d900860158ac1158a0044007800d00620d1c50685ed14de008447988ed11fe2bc456c8f291592238c91188e680430034007801100562b045628031068e28342f68a6f10ee3eec1cf802d005e019c578848300422b641c38389248610ec4598a951536359c499922b09822ba40e6922680cb177c30280da804300ac560839f005a00bc1c4843b070e2b140338af109060034007801100620d1c50685ed14de0d241a5887b10ee3eec5598aad004201944598a95151e2a6c73c8d671a2624cc9158d5f11a6235426084bf15d20c1c0cd83ed122a34bc6a88ae118aa286c50f891d1bce1d442858acc80cb00ac560839f005a00bc1c4843b070e2b14006800f002200c41a38a0d0bda29bc3208f0915a219345058ab515d20fbc48a86a1002200340078ac5068e283403286e103ae2b760ad8638956b0034007801100562b045628031068e28342f68a6f0c823c24568865b0cba019c578848310ee3eec5598aad004248ac53f8a7d151234dc68989331162234c6af88d5098212fc183819b05be31da033c00d001e00440158ac1158a00c41a38a0d0bda29bc7dd806500ce19047848ad10caa193456c8a0b0d4a2b7421d8ddb14ce48ac5448933156a243493c4ddb9216370c47386e10942075a55ac6a515692b760158ac1073e00b40178388956b3eec26081c1121a1b822f6c39f005a00bc049c4610711019e008800f001a3a44018887700562b041cf802d005e024c0338ad91f7600ac5608ac5073e00b40178a9515363a046b3893324562ba42f6838915c210ec55a839881270034008800f1f7600ac560839f005a00bc0498a951ace48ac5748e2b070d024e018887700562b041cf802d005e019e459843b071100c60158ac1158a0e7c018802d0022003c006802f00ce11d423b8483141a2bc46ed8ad9071210ec2308a6f11fe490c79988b31172024c44b87d515ba) (ReplayFast.packedGroup 6 0x29f4689891a80c70efc24186eb0ef20914528874e80bf480402f406180be2d0c03e8b3b077e0ddc5ab88f9101a01845518d67238e2d9c0318e8b16bd018e4878e5280c31d7c5a1808301020ddc5ab88f91c1a02146e98b5300c221cc3768db516c61a3c31a86390a9a4c1c441406180c22d7c02f880d1d162d9c5a1807d16760efc1bb8b5711f21e0c02f875f01060204042806315fe08547268f270faa3942031c063114222745a38b6308c2324a031c081010602141bb8b571ba62d4c47c8db50d1e3bda030c081010602141bb8b571686374c5a9805f101a01f459d83bf0906233425788f91c1a203c1228b631ca61fb448787cb0f9a2d9c2a689c31c4e29f4633924b20162cfc6ac8b4680bf2d0c03e8b3b077e120c1bb8b5711f2233405280a3010602040428b6b112a017c03087d716c6293c435886d0ee6245c3af878f11122d7c5a586eb048a018c40c881b012a2a8c6e98db516a61a3c31a8e150be102562418af30142027c04a8ab11d0239e491f83990ea20d241a580fb0a1604dc4908b3701fe2522031c78f1cc62d7a030c05f16d6225403e8b3b1686120c04188cd010212bc1bb8b5711f22a4459f806116c61bb403188d3154234dc52b88b10f6210ec22182a91eaa2d1a031c8cd06ee0294051880d101e21ac4368b5f0f1e245a030c081010602141bb8b5716862dac7368b5300fa2cec5488b3f00be225424188f91c1a293c3e5854d193e220a02fcb6b0e260184031880b168601f459d87d506ee2d5c47c8483112a293c0408083010a39b45a9871300c61d7c5a585fb169e017c56a4a91877e085419f84531d7e31ba527c80d1042234c5af8aa30dd61de41228a4e80bf1d7c706805f0036153431a87d30c7a3f3c217c42d110501f65a187131c1a0294051809f01060184031842f101a2a445b3879b10de21ac48787d510162dac03e8b3f07da0a94724826b1fc2220a736c8f90c8e374c6de8e6e80fb120c03e8a9518dd3926051809f054e07cc1524a9186ee2d5c5a188f9085e20341e189c314fa344c6338a7f136e29042418af3012a2ac43af8a9116be1bac3ba88191036203c5b18b4b1c922dac44a8e331efa36d44a286c908aa115c7074e498102020c042837716ae2d0c6e98b530906233425788f91c1a1fb43e587cd0a9a389c31c868f1b6a21dc4508395168e03ec1638d5914122bfc1b180c71ece10ca713c08100be389c00c82c702bd389e0418061141205741644dd391f21a4c6e94e1589b61402548ce0d0f221da411d8cc5247d10be5a1837716ae23e42178b670786246c5518d6713873924443491b96860f0c2418083119a0204257837716ae23e4706808511a6334c46b8efd247a21cc44f8b6b0d1e2d8c5a38b530ebe1fb431a86390a9a05749838a09058e4af43e6843115fe208421d8b5f0eea221c7938a85040e32a470a8204885f2d0c241837716ae23e43af842f1dfa234c5b1889516d6243c814442f8f362d0c2418aa300fa346459f407d9d0226e43af80a3013e0edc19f924b085e08ec5a782a100fa179a217ce811372028c04f83b7067e492c11d82a1054a081c1f88e7d166d0dde5a58e6d169e2a445a3930b16ce0ddc1a08b3f085e389c2f34377a6162d9c1bb89c2873b05cc2604377a5f62dac5488b4711360ddc989842f014a028436f868f073a2a8c7e9891a873b39b45a78ee116864c2c5b3839d25f62dac5488b4708864c4c050809f1372359c966888702721e1c1f28b3a9dc34c2c5b3839d25f62dac5488b4708864c4c7368b4f0142027c23b83471dc23ffc4ec89b91d020e5407d860d166e04c4966c0c906de03bc59f4ee195222d1c1a3847726162d9c1ce92fb16d6226c989842f014a028404a808301022ac404292cf0dbe2dbc34786a11f7e42a45a98aa31a6e272c7408d671a9645d47b591bb0ca2194c48f833295230ddc48d83771dc24bec5b5889515224c4c2178e6d169e02940508083010202141ce86df0d1e234455189b91ace221c8dd860d0ee61dec59d8b3716be4b345a185e7019203bc57f92d188a64b2e19f836e95230ddc77092fb16d62a445b18897101a4c4c2178e0d014a028c05086df0d1e4b3c1ce8b6f101e2d7c9688887237618343b98b3b166e21ac3b387d50bde4b2a968d2fb16d6225c9898e0d14fa344c6da8d9194862d0a548c377152220341bb891516ce364497d8b6b121a2dbc7068ce914fe34dc96887d518de2cfc97ec35511054b4640692fd1c1a1f2c824842f1cda4b4297ece6d169e203421780850fd64bf454185e29b23029405187730f023642217ce6d169e198c217531b88ae4c6632e88b29cdb4c2c7368b66a62f0f0c1cc501b875a406c1d853158c4a22bc29587d50f954c4e47683769d13029405188291d114c4606b8374a61f089c1c4530d9036334a985c91506ed3bde706863911060d5477b5309912a2342983c0c51dee0d8450453059136110c458530388aa12fa980c54d0c694176450905c989b1e3462652ff9a2a3bf297ec0a501421a8436f52fb92260dda97cc3870176399a97bc4dd0a014bd616f84bea5e7241c46252f187660a341d652ef88ea3e9a976c1c5098138363af8e0ca5d7057421b52e98fae1c7a973c0a1013e0ed4097810507862d0a706cb4b1c1a2d9c03186010c1a2d3c59b85e30bce038c26c92d70e0a2822971c60716cd)))) (q (q (ReplayFast.packedGroup 6 0x2ed24c3c80f176d26064c38980a4cb18ac31281a124c94d1e3578cb6a68b0cd44365343847629429a0c60117594cfe3008baaa67b043c043533b8372031a99cc59522954cde5508510873712341a3839a9d6b225475a533580062ea2999c8951cde36f46da533185d20cea997c0b5028d4cb62fd8baca65748f46de9304a5cf13b497353298c062dca993c6ad0d522bfa992c2610ed14c8e4fd932195422362759c8971d663a6298fc5a301094c7617b8430991f017c2a6854502aa05740378c8f01114c4e982930b9b7a45ba983c80f00c54bee44a8db49f931bb47e452e78eee36c2971cba9068e2e9a96dc56d0aa138c61db8e30a5b3484c45752d597ba08545c852d3876e0f2c5c752cf8372129a966c63f0c6a060c0af52b780d21a3294ac0c102bd48ee02f88e7231a238a919cba716e62ea4914c3c108ee44228fac05f002647128f7cf7517fa193460551ed821617ca8edc255075547560c58472a3a70f9c21c81fb04c946b625191aca3a31af48e1c83911c546b641d88e4a32b017c00a8017002629ba8c6c1b9197545d61928082a2e3044c2f9408380be020a8b6c05f0d7e400c00a80132522010401f83b2800f0d9c003510b8f16442a7e5c79f1f951fde3ed87f696470d7c591468780be05fc03746838d0601ac3434d35914234d2109c027042544ee44d9174800f233400341f18bfe07c2848c039212139361e98e4ca24323e48904cad91f232b288fc8ff22d9442647f913aa15b2b7c8564af187962bc271ac3cb1c6943a644d911ea1b31ffc8d6509591f24652821c8a7231929ee3bc8a7a9fd7228c84a4fe38b4e3f8a71fc6f31c7d3a7644d8e9c9f7f1de48b84f43905a4a5276ac89f23853b4e01d91d09d4323cc91d4e638e163faa72bc8a11f7d38564508f429c1b1c3c95b4d919066487a6bcc4cd23d92dbe1ad91ee8207067408141ef85b207ba5b5c70320852d9e18e910896b7167470a472d8e5a4b4a5abc20124652d2e0fa9228968f03048ea4b438e0e474a59fc05f002a004c00b8a1e957b017c0098017002a2c3a1bbc1bb0765028e5d082591861027e07180c6810b017c6bc4083802a43a202fc05f16950206246900a80bf017c5ad8e6316ce1e540408b430106366c59f40839cc62d9c02f8b5b0f2a2af40518ed516d6114c7318b67013e383402f8b5b0f2a1cec1038aa3137233141b640819cc62d9c04f8e0d00be2d6c3ca873b040e3b545b58083010202140518aa313720ddc57f8a1588a602921bbc37716ae4b647318b671d422852052c3b71cad028e76a8b6b1cc62d9c04f8ed312122dbc44a80a3014a017c5ad879510d620341bb8b5711fe383491e88d3168e120c6c84ed580be2d6c1bb8b571daa4b8a7e9c483048a492a777c3611105388e0e38e229da7017c5ad80a501463b4a758c36d06ea0d1406e4e9386a604341f083ae9ccf0064079409f80be2d6c3ea87fd013d327e1a98e6725f2006495c409f813e2daa5afc8f11cdd2d3e3ca8d1c95ab226c224926e8777035c1dd836e94130fbc448409f813e2b545a7492d8d6a18d204fc37716ae027c5b38b4b125a3a4c02f8b5b11731e64728475f890633746da409f86ee2d5c04f8eb081431a5c6cf409fa3b624b402f8b5b013e088450480e325ce1d7c02f8b5b23b624b404f82211412038c050409f810a020c0408c9f15fe3f4c5af892d00be2d6c051809f117247d41bb8b5711f60ed41f28eef1686221c229833f14fe26dc96648b9925a4b3c1da875f87ca2d0c04280830102327c57f833f08a622e454a875f21b122e604280830102327c57f88b90bcd4b3e496805f16b6028c04f91f58f2e0a9a64fd1db125a017c5ad822d193e47d4962c0ef24030fac1c351f586ee3ac45ab51db80be476c5ad48b98c820ddc5ab88fb11713f4e02f8b5b1fa6476e27c875f0bc53f4e4968fd3141238343af85e7017e220a7e9c05f16b61e34051809f04424b12752c6410bc53a7622488b09cc70ddc96d4e5187e22242548c483249524b64968a909bbb1e243b44b3b83fa098a496cb3b06ee2d5c5a5892d1d252cde3c58890942b3a9459b492d8ebe017c5ad8083010202147508aff0f2a34745b78c6f08a60f2c54a89b911220fa45a185e7067e4b3202fc05f16de2a444848b4b06ee2d5c96c8a15010a020c040892d15fe39446ee8a910f362cec02f8b6f1cc62d7c6f88a491a3e08543af8ea5166e40cc2f3888f168603241da8d9c925b2a44752892c9ca33a745484a158ebe1f547e98a151ca10286050809f02713f4e548805f12122dba7b3c1f504653d5607785ea9def0b1c3e64ee181de0e224decc7b13793afe12883aa9d57006407b4e3b88ee38ea754ca41136e47d2752c3771d55285602f8a1516dd3a7602f92d49d1f07342298e8b8982131c18283329bbb017c5b78713014a028c43788231bb93a2619f83969cc724247444e538de2077c38f4e5191822daa724c81b19a60c3c5284e2994821c72713c3971ade09fa5b1ce791c512d4e00d80f295e73abc4694ad586ee3a3a02fc05f15220e341bb8b571d523a92558c2df05ca131a548cb6706ee3a7216ec2dd06652946375874e949f0d4c8ed49c387c644a248dc7d70dda38bc38f843b040e0e0a04ac6471d3101f60f9823280c30f648e3405f86ee2d5c47c8b4300fa2cec1df806100c62d7c02f8b67238e) (ReplayFast.packedGroup 6 0x398a8e2c35f002609849ac50019d6e1af435f900102220d7c00984a32741400675b86bd0d7e20a447284a3287247148008abc9d6f51d4a398eb6a8eb0064a24947509461294a1d5475a8920d7c475876526b151cea3988eb283a37dca2e85f8a8e7128c25288dd287250eca39808b0e12506c1d48770a8e74714a1a547188923a74a37d155082551b61ae8086a8d704342fb8f8b11c6129465d5469935e3a2aa33c255076551962f48b2b01e5518e12a83b0a837005c289941aa8c304241d84dcd90523732a2fc54d0f95517628b8042a83b044ca0e545b95c20ecc9ac941d284a514401f54598c0a18045bc4ae1894a2b82a2bc453098151561f28deb0261514e8ba876c989b1bfc62654518a2e1dc2a27c11128494fb618c886ca33723049f6919aa89b004c00b8a5ea8970e441988282a89304442fc5447906e20d48fa42f590de219c17a833aa88b260c49e54438d7e044c3b285f8a883364c435543f8a9a4dc2a1ec35307be3d12a1dc5170a32004c021543984be1c2c00a883d19ed50de1a983df282150d69de8abd0eae17e2a19c8fd186550c613090ff0bf14fce221910927e6275aa17c18d01e950b61a983df23b550ae037942989f6178aa13cbef17ee38b45f954258e161c2401f54239a6e3d7aa10d37b0bcd507e1138386a83b20f441f91f4a837400c2fc5419893a23aa9aec6a726b92606413833710d50c260ef830905aa260251aca350d99505e1ac835714bd49a640b9268a82b23d400354139e52239441791f4a82309641d7540f90c2214c17e540d8bce178c0c5857900dd502e31c863502aa15140374fe988a600bc25f836d1aca09bc4c0c24d1302086a015c8f3112a120c3a486f500550b7e22988f3112a276454a8aa3251213046378ee305be49e40b98fe8a81312fc6b9cd7306d93e3e2318f8ea5e719dc9795407920e3e2aa02c3e71121500e1ed83c316e950061ed8b84a3e31b9c8f886dca7ff22944518bd8a7fb094402053fb9e6a4fb49fc510591fe44129fcc8c3118219fc906402b88a60edc19f88d315462a8455489b91d0234dc4998393072a3b8c62c8d6506de00c40bb856500550b3617682cc9d73203c75c8e36a7ef459420853f5922a35d29f9cd371a194fc610f8382a7df231446093ed900648329f5caaf0dd6351a9f4c65318ed4f9e6b38886a7cb0b0c00a53e38cee37f29f0cf0b18fd4f7e41f88e4a7bb1b7c42f86e0a7b716e436f53d988ca4f5e231806ea7ab23144608465100d4f4e2968c76a7a3118c79253cf920a4a6a71ec3831c7a0e2294fc913253d330e3768e2f0fae330a701c8d31abe380a97ac2e525e90e461708390a79b0efc1a4823d247d4f2e0b0806f036a118c9e4c2bb08614f1e412882700254f169e2870d0e1e286a9e2c7cb0fa20c84412915a9a1b184458f8d0ca787038c2f353c1a7822e6c3be8c24a7831dd43c18b9ca54730ac3c18ba280bf017c95152af80be4aba95ac05f25694a6602f9298a53f017c94f529b80be4a6a958c05f2561003602f800ca40f017c903520d80be4832892c05f2249471602f91c4900f017c40347f580be1fd2867c05f219d372602f8dc89a9f017c6a74f3d80be3cf288cc05f223143fe02f90fe9fdf017c7f7506380be418a7f3c05f1fcd3ff602f8ffc9fcb017c7f2401580be0052009c05f0025005e02f8016a007017c8014f2580be3c926c9c05f1b253a6e02f8e9a9e47017c7914f4b80be3d2a7c8c05f1f213c2e02f8f0a94ef017c53b4f3580be3cd2632c05f18c9324602f8c9099b7017c66d404980be012265dc05f197501be02f806e990b017c64247f980be1fe264ac05f1929489e21b8431036a489a635c77d048a31ac44353bf8eea085c67082e506d94ef602f80830026005c00a80430edd4eee37587750e394ee63f687cea76f017c337866b00dd4ed607793b38312179a9cac3e101de4e529d8c93d027a2522974c6ed25d14ebe17b8236a75b0f9483551cb879a472a9d5c90d1f154ea6381870514cd4e9e02f920d11864e9617c8388a293017c00b9148a747017c9d186bf0d7a004a9d1c05f0d7e1af400a900314cd4e86472917507654e7e2bc857b0bd54e7602f822d23f61cf42bc92aea73733946339363273321ec1cb5397978e091460d52b380be4aca9cad20f070e4e4e17b818f08e14e4617d82f907154e3e88f830326094e364aa8976a717195474c5389910232f43818a1aa70f017c3fc87cca2b7017c00b915aa31b017c1d7876d231a1da29c2c63f1a1e18d49c1c18325294e062f9937f817604527c9c1bd1f253c467888d5c89670ee412287790dd608543908a3f1492319c4cb8d1f072609ec259836ca6fb22043b68f95064a098a9bdc05f0cea19e403753799cf629429bbc66b0c794dd69b98c411132305a9b9c895113e30529b8c7d10f960c84164536f80be0054009801714194dae3e5936b0f9d4db64aa895ca6d71c3c9b4c31f05914d9e02f9299118149c69388c3ca6cb23dc5f15363848a1dfc3a8518b910206ec8c553618b3a136c2a7535f803a1524165535d80be15140378669029e18e29adc7930ed14d6608883b2a6af08847f65355907e23aa94ac1b325294d4e37088590dbd4d460c281d6a69f1934737534d8dda38bc3eb8e99102e1c7c719817905c2249c63a8a2918aa1a6434e865ea697055421b53498eea)) (q (ReplayFast.packedGroup 6 0x4daa58bd4bd162e1cd4aa795612ab2488c27c94a12aee0574abeca3b0f2a55ee0458a670c0e1a848f05223962e1e5491155799cf62b62911d4bd162e1cd4aa795612ab255dc35086b3002e004c9118a66aaef322caa68634aac3024418f83191e1a4b7c31e8089083e055427b9560a787004c2cf92de9fd300c47f44fafa7863ebaabacc3f2a92221a72dc3591cb555ce56c8bdf068211248b38e9caae31e94208556f98722f446198f03174555b63509534a5772f7c95d8b90aa0b5334351944d002e004ca829194aad747d46d085f8aad318d4aadc56b09ae13f2aa7d559162e1ca4aa784a9095a0244786955b119218f40c087a702bd559e8098886aacb2f8c5dc83410825558e07480e708da558617e806eaab72c5c3ca954f2ab655642568319064e0244aafc6a12a6a5322aaec35325f20ebaaadd5592a9e12b40488f0d0c69553e35a954eaab3023c78694f0aaaf0d0421e841299ff33fc563555598122e2c3028c3eaaa70244253554f962e1ca4a5e88830c7218d4062954c962f2c5ca5e94a102ba10a4aa75551901e2362a8ad5151545553e44184d91fb9553678684d70115552e1a98386a5ab4b545d44987930e2ed2aa4cbd3077a2ef2aa3cbef2a8b181c60c55438d6654c2aa0c5f30be247d40888513008554fe2f3953daa565282a9dc60917ed5446a88916eaa7330e44078c32aa6f0fac1c255358ae216f258bcb17294206d4a99d52b0bcd537601f92b8962f2c5ca6e550591de299aa6ec46f29e253743598017009553762378634962f2c5c23794bd0c7a057421494dd011153ce1e783b7179d537626c8882a99f536ca798fcd11aa2a8c6b3888729b92c5ea82846f29e22c5ca678502962f11bc31e4503802e004c58b8502aa63005c0098fdcaa5f48bc464552daa5a228444e8be0aa5b2f9c4528c3aaa0b11bca82863caa5702f4a7255299fbe2f944528c38aa0b0234a82552798122fe4a8ec5fb1845546e60385fd18413f367e68c40aa0b012c282801b162d53de2b8886ca9b301ac0368470a97b52f4a8c801529b2546ca8294f6aa371c1439a950aa9ef5364a5e9519002a127ca50841f11923c3431a868f06c2126418c8327003a11d427194f72986546ca7188ed2a39538e3b9879b29c55496481871caa47114c5d954e3a9b65314a9088d52a022a8c48194e2aa4330b45de8bd3174a30d47e8833f0772114c53c551b803a546ca8e551f84460bf2a8ec86d0ae213faa8dc8891e1d53dea6c94a1083e2324a5e8f0d0c6a546400a849f06320c9c00e84ff0ae253daa6cd4bd2a32536400a5519837a545e0da8638a9b35414a6c551592061c82a89cad92a23416c890550f97ee3084a86c6091711536604694d90032179ca7294a0aa0b1c3ca7e54d9a97a0074a6c95050e0a1cd4a85801502b606f431d8f0d0a8a13f2a85c361064654261608204aa0f127c2508014aa0b00740255503a806221aa80cb9b184a309c5e48ad91cf63c0aa6dd4bf29b553fe7d988a117c953f6193831f0f9953ee5d28c3f177a0f4c5d28c35187e31ac5e94da79396369aa6dd4db1881122e2458c08a9f3535c61f54f790da53d63508916a9e728fc63d8d13150a23544438c3ea9b3007427e806b0ad65364a78c1bd036a18eaa6cc01902be18f2a5ed4d9297a023c00c92110bce53960bf815ea99b533461f94e5188153be6898ad8a9db0d046d340f7826a04dc0c280f6a9d71bcc3a754e998362f7c5da912b1705539e60186f318014e5e9cb8b988c6f007400c863702be01ac27e54e591f6308aa5dd4bb17fd53661b08cbd29b1538e78994e18e423f2c5db8215173d536635994d8a9bf404444354dd986e30a47e48c3ca9b7225444e8c38a99b536ca668c3ca9b723bc47a8c20a9b3007431a853d09fd49c6a4a9270a9af30dc6148c31187a2b646c78fcaa287450c61b54d5984e203c61254d3921a1b72a5ec6b32979534661f94a9a9523022a67c6b30c6953364788c1ea9970ceca64c91710d9531e1228eb8a98b30ac6198ba317a22eec259c33f0965530e3858882a983227475c4f139e26309c3798c24a97f225444b8c3aa97b007431a853d09f952ee32a8c18a9730cfc63554b78ae213f2a5ac06f0a8a3f92a59c3550f9a1fbc7c8934ba5664d2aa58c1b9036610e2a57cc330c9a303aa56c215079609faa55c77514a2344444354a98bfa308a245c5fd0d42308a244c48909163152a53c6ff0bea17cca52c5a325ed528e121881390261d3aa26c015289932fe2338cbe81270d5404954a1a4223c3431e549f8cda446446087f3100e06040c5949da42218f478685eaa937209441391f4a93321b4433831505d21e5c19d5497887622cca4ac8fd11e630faa49c797273952461a789b2a91f20cc475548d91060d5c1ac8042a91722041c354898dfe1e341108cd8a90f0d641ab945ca90b312407785e70aee3c94906948384520e2a4e8c5f10be6146408591f4892f274424b548198922f0aa3fc1070bf151f637f878d0ed140c60a0903082c706040b154738d7e51caa3dc12526fd51e6385870914e551de48293faa8eb041c06354738d7a020a76cc6ab1db1516e08283faa2db0d7c1ae8fdc9d6f06dc1ad84391f260bb416548db9d6e1afc35e900111be236ca1c916d11022af2a1cc6bf0d7a4714130943911020d74a2e8770a87309841d9945b0bde) (q (ReplayFast.packedGroup 6 0x58061d683ab007e096c8fa55fb891a2f0aa7cc48b187d3f26a5090c51bcb06dca9540c5818a3794af690ab09fe012c31e806b1f9e02f486240c5abbe1a840624faf9cf623626c7cbe3185230dc61e8bcf0fae395c6c78fc0925b533c44395f514fe29047e440c5abbe24b41d394cd09c61dcc85584ff0096423c035857726ee3f3c94a81b7017a0314afd87910d66057ca338faf29f157ee00c806d046657eca6c8388abff307c5c385ff180957f61e194f3174d57eea6695f980062f8cafbcbd50c0e2f6aafacbe5091a2f427e4d5ef091a3f227e6cc2d187631047e68c531d3157ce5f28c3318722f44af8c80f0a213f267e48bdcabdf57bc5e44fc99f922f82af7cbcd1ff23f02af6c63525c211baaf5cbdd17c24b543768720abc711f45ee55dfa15613fc2bb8634abb711f45f255d3901e48f2adbc47d17c153e65f18bcf091a53e2acfc215177537963368de482bf004c0af558b97ca30f45d18bd1078e11dc8bf52e18c6a4b840478f0caafb300c2fe8c1c925b42ac27f8577125948c6acc88b31d323972281cbe518422eec8958b88883748cc5d843a7a4621e54281957d276e0e9c91895b709b2567cac584d52b961e6c18c88832abe106a2d4c6a30b5156de91885030aee4a1aaafc3552ba54a1e3ca84fea46348c41d3959f2b16578c39a8503250e3244231955f002e135426b86b32b6d557e18f831905f94a1eaf18735074e48c4acf958b09aa135c2818577250e19a4037955f2b6f18fc215841f05fa218caef5287abc6140c2bb83a72462135c26a959f2b1613e4aed801d0d1a01a40aa818f2b6e12641ad9286abb7127caed80170b3216e431f81830d19567e26c84d70fa253f4628842b0c7e06f4acf55e3a462136426b83a70a0655f49db95e12bc557a65e08607178d579e5e483bd176557963038c22abc7140cabe9231074e1354331866d2b163f8c26c8a432b6f245cadb84aeabc30afc3e855dfa81e0bf49f6884b2bbb16a400b55db893e128400b86b9105e16a2aecc79709fd562e0de958aabaf220cae6c3632b870d847ee55a5985e2e7ca5c8bccab1f2b643ee8817215953ee5e98bbd067e53ea918c5032b4a19b41d3958f0f121ca433195c3122e56dc52195cd246212baadbc0912b6d57565a385f6aba70d8411a559b91021c3cacd55d18fa21f342a5880d19a65132ae6d5cd095e573e0dc81bd0bed573624d95cb8be21accae2c0152a85570eae187972b89572635a8fe31976238aae3d5891842240461e55c5874e127428195a50942570c6f586630cde07642f085770e6a3e841fa81391f59570e2818577228e3f8aac4c8fd11fe307a7f1c6b50be13e861aa95889f3f10ac31f48e1837247d2258cc9108c6446220dc42708360bf21d3c503074e1ca47d094fd11c21e5425848e1803a2c5c7f181bd002d12c628195a50cc623847d083a70e5253f42818ded0bc219b47cf84b1037206bc3cb8deb02623eb27cfcef10f2e533423a8003158e2c245a28be517c62e445f38ba917aa0f4c8dd8d6705bd23867d083a70e52140c7cf862f11c21f2aae0c6631bd956fe5f18e6b177156f61e38c6a9f3f3e841d3872929fa140c4418b171bda4edc2f981b901863e7c01f4b178036153458b4fa1874e1e547d055bb80062f9aad8cc232b2f42bc604555f8d461b4436793ed002d3e861d395971f4206f428187350d661a8400b9535063e0c64aaf8c9105fa22f49f6555fab2e3e840de86b3002e0c6419395b12abd56e6334806eab6f54d49f65597874e1e54ad885032b4a198c33695971f4156d65fb95b38c0e3082ad8c6b51f4156be3598014ab5b300cad68c08ab4f0e241c183e101e93e86ad384d71f42140aad6cad9180156ae0c6818f071156a61ef954a9a2b34548dd55a78a060e9c39495a52b1619bc3c485f116b6220c77a863eab4b37b428155a386a60e22ad0c3e12a95567e2d380169f3f0af400a870f1f3d56760dc81b5010e0d7c063559b818e021a8bfcbe517a230cc61e917f174556666a58bdca1bb3a046b3888717c62e8461890dd179d56468a385f0874f140c2bb91470bea564496b8883074e12a2acbc1bd0d6654d4256891727db0c9c9f6559591e623e461055938bee4a5431f55918d6a140cac7801b09ae2c5aac7c5032b1b15dc27f558b811e06d4786863eab0748341b2557d8a0652f62bb85049f43006c58bc63f030606d40af4503a97a2c5c28195830e521cd4a7e8fa109f25464ac593c32af9562ea058639057e107c3e6956190960bf27d0d569037a140c58b95830e5253f49e194bd2ab63e842d380172ac156269598388ab07140cac19589162e52f4a8c93c321563e842d380171fb956262818b17064e42ac7d05587912a56169468db4ab07140c58b94bd2b034c04645957f807e010c2fb554f8786221a7d0c7cf085618f2281c5032a9e13e4a5e9519162e1ca4a7e8fa11fc6004cab0ca3b0f2a4da6009957a9f4353f431c8fa102be01a49b487cd104612b2aa7cb170a061ca4a7e94bd2a9e06f47f180172091553e58b85030e5252f498090489f433e840095049aab6553c27e4503a97a2c5c281951925c24124a5e95192a85556600b801329e347d40218d0ea5c354cc31c5049962e0c9c82492228a0711bca7892230a0618d47f185a725c201b49b5450388de140c31e554f80da4dc2911c3272012) (ReplayFast.packedGroup 6 0x5a44b4d8355074e42ac27f95df26ee1acc2809161168e17d2a80cbc909065402b4dc3552d331ca44415697901a3a52b4ac4fb1f415a4686492c71f5a43240628d97074e179cb4890ab2bf15a4e1aa821f002a0b04127833708620df414e569181d203c41aa87730e6a13ec95a92b300de0ed42188ebb057e0adc15d815b14ce29bc51e9577112e1a3c352950514be3a544078789143d43266f690c900955a3e32a8c02ad1b3f2c6298e2ead17005412d94caad13392463b568798022e54601930717855806a6b954d89062f3aa84c15b0d4e18ea864c795219145866a683e322c25802864c735219a4322a65d5090029432639a8729018a0e9caa692df1b2e0d543cb84fd00da15c486496892d1618d435994cb10823fb404454cb922e5264a65886d2d0e0222b45d2df1c1a007c51d85fb14d95a2606283a72a9a57e2b43c3170409534e35294d2ad0b208ca5a554d86aa15ac23792b30e6a10c475d8fa102ba1a1c15f82bb2a995a0e48788c0ac6b2f745c88bdf09662efa062c0c52c6a570494385772d0342acb09567f84c20eaab3ed61b257159ee5c68a45174d59e6b0494a11e1a59de047952aaceb14042fa5673984a2e745578bb4a35f08548d78aaeace3314c38e566d86a60f8caa5888303f22bd2b2ec477179558d602595c18f2a0312656d635186518de1c4838307de03d2062c637018a19b46f640c5818a1e2431b90c9195a5704a664cada19218dc32080c50e6a1dcc3cb8ded0bc2198c6568be31862307c5d08c3f187a352c9858a9515363a044998eff224225fa985d30b1a9532b6331866f195955a62f893958a0e38fa656c641195a000cab48be514fe34dca9f4cad8c824a041c4838708760ed44438a7f151234dc499964d17ca3104610958b272a32b45c4564d9f6622cab11cd4b1b7a48f2ab4c8871f5a0ed4afe810d21423b3c099553f9f6622cc2218be71d422ea2864c3a721913bfe1228efeaa7b22cc2218bdb12722ea2864cfe31ea216942804d158886114c5d44637818a1e24a9f8d152a5a031431b88c1119210ec476953d17c630dc6188c3f101e55a427d94a1241a04ec5dc8341219154f6a9f8d15018a18dc46088c911da1dcca9e956909f652849068181252a1e5c8099622a19311f4864923cac4756eca968003110e2f845ef8a85101e32a474a8e3f0d1e141c2fc55698e52556c31e8e012c9a220aa9ed1a70c6d43168b688829a2b031431b88c111921cd439488471f6a1f34aad82ed1fde062c8624637aa7e03143b98d152cba1e243cb86372ad254f4a66908f2c4659baaf9d56f1cf657cab11d53d299a59b4688c0031a22537aab4c637018a1e5c3c48d152a7e1dccaad95f9299a55a4b11966f97c630dc5d08c31179e203c7818e7b0a21588eab4955b2bf25334a948f890d1e18d27c4cf8917be2f2c5ce962f091a0f1cb114f89ac323ae49cb85fd1f1158665f08b9f2c322f32ab4cc3f091655a2afcc6a10c6918dea9f80c50f121e5cb2e8d150e6a0e9c31b953d299a57e4a9f8d15018a1e243cb83a70e6a597431b953d2cdb4b1c7d6562d9836574c5ed55a797c230e460e8b9f22422e1231bc77309fa18dc34786a10d66533428095a7000656ec5f18be117222f7c5d483d3101e58b2ad3c06b06a653642fa81112b4d3bd61a9906b193d18de27e806b2ab618dc31d92951dea17e41d9850101220992b35c80f1c7e38dc468803b061e16340d384d0acd311f45ea5667980217f460d566591aa56dc407960cacc717ccb30c5a30a0154f6a9e913cacbf030401f565d9a2a03140478f0d22c21e242808d249a23344495d50b5a16a2f9ab2ccbe517b619545eb560d88fa2f7a8b0c1bb036618ea824c827278e4a4400a8b3f26de51348ca915b14ce0f1c1a3848d22c13456b0680c50e524124a9f87970e6a3452b06c0c50e521e2456285012c1a06cc2fa560d8d6e18e268acac51a2a1f34b0b96590c72179cb06965b80264da451d5659ac823fbc15c815e9a2b49c44068827278e00549b7944d232a456c8a48a3b247a0f6468a56578d4e18e4b0281ab108e21243715049818a1ca4aad90490f961f444128e0127c959562248511174d594e0769420958b152c5625619868e0f1cb0c556baad65124441835d011159461e78bbcac9f0d4c1ef8382ac9b060477a564b8a961a8c31a5649833e0522b22c04907ee0a72a9fd6452a7d591e20b841306160ad2b0fc89b2c3d591635d83a71559590e41188e8ac7f33f455f553faa7e208c1d38f50aa7f54fcb1f412f87ea04bab20c06902a60224164563f8d6a55a2b1ed445043158ee23b8bc2ac730d1c5e74e63957a398c5874cb39966221ab1bc3f915e958d632a8c1aac1b58cc2a296170f9a0ae4b0656338f960c843e8563197ba14445e4562f97be395c5e5562da9fe3a52b15c24f040958a610e8204a8db0d7ca364297870a0a5c1c452e1a5c252846f285e6ac4f120c5df5625a47a11f4b11d0dd15455886a668002ac3f112420b561d8bea586e05d8fdcac33123463556178e1e58569f287cc818b563406295d90ad6012cb09d6090bcd58160a781592c0a01baa2dc3b30756516c01f40c5ac0e0312b08d2950bed583e65a8d5cac1b01bc16480e70111582e2fa888302221c3c01f56098c6a379431e5607a1561e744108e70ac0b43cc043560388ee2f42971cf2125c5)))))) (q (q (q (q (ReplayFast.packedGroup 6 0xa1c3c8846f06aa2b14959845d0ae2533c64b4c478786311a64bc01706764f12562c4d908622b1418a8c96958b007456282ca88df0a1c3c8800d09ae18f4700846f02aa0e9c9d78fa3050e003426b8e010c7a05542378791074e4ebc3598017105a01bc179956d10d94ebe00e823509b213549d7806f0ae2290ca6394cf905a21b418b8770a98f007400b93c984c65a829d7c4d9158a0cd464b82fc958b005c9e282e908620d6c59d96a0850f003426b863d1c02136412e846f02aa0a1c1aa94db0d1e0e9c27187730f3a1acc00b8337192e10c421d92b32d6a5aec2b884f510da20344688aa11a6e509c6a0860117fe5a3460342878d42003426b863d1c02136412e846f29b61a3c00e83a709c61dcc3ce908f050e10ec9d796b50d66005ca9a833710da20348ba88d11d2a2a841da8d37053a012456284f52a363504459968d29752b1621d84e30a0a45049e142878ee6138c237908f0f3a536c0aa868f09b20e9c143806f0ae21acc5218017066e2b1443642878d1e0ce49e28017056e10c417e835b050d4f162cc85a710d94f0eb5d96b529b657f444394cf1d2a29f4b4d880f1a263d766da8bcc992f0adc19094f700dd0a1e3b9828706522b1640696012bfa3a52237c1550e6a13dc03786b3002e0adc19a82fd08465a6212ece01158a58cc00b400d84ba11bc35a80c504ba3d7400688ed1182325c86592df27860d8431e81551c020e9c943806d2d7a11cc21853c394de297c47886a114d9325e1d3800d11da325c1d380c52786003412e879521564b7c53788f314bd003612e846f04ba5a0c0064f5792123ca2006c00d018a3d7412e8f57219618f40aa8fa3250d3d5e006825d018a0e9c4648f572aee5abc1b093c89eaf1ad4a6d90cb1c021a3c7ab83612d7d481e60e8c23272e3ae27abc78f0f361e5496f87730e2228f452f8a1f1436290ca638a72801b0974006846f8c6a15ac943400d874e03149e18f5704ba03143ca90ab009618f421287cf1046211c006846e9fdb10b43e8442f885e1f427abc3a7018a3c0412e88c908de2d5e4848c9688df09743ca80c521564b7c50e879b14361e3c50f84e31eba28c410a8d5d147e344c537808b011200fc02095df0d1e3804943806d00d60e9c7ab88810766561a12ec25d2b5e0e9c23796a72ba249c2237c3a7018a56bc12e8fed11da4f0c5ab846f25be18f47008089084a1f3c46088232a0911be476846f240e4c2693886a52b8d2d5e1d380c52b5e09747f688ed11822d5c9384fed91da3c044658fed1916299c53788ef2ba2297a7f6cf011fda4b7c7008a6714de022447d95050d4a29b27f6cf0111da18cc219843506c60b143e3808711ca541212ec3a7018a56bc7f693c30d1e3d743b9930904ba57642b592df0c7a299c51884252c0e1f3c4068823108e297c4608e95112a29ba9e1ce0d0c66432277dc8810c663bea984cfed0d1e56bc0628f5d074e1dcc780825d2bb201ac036856b25be38044648a671462010401f808914de022cb03888714fa344c7ab8881076629cc97d86b514bd3d5eb4294b5289a20349844f0186c23d5a12ec25d0f3a1e5c39a87291fda56bc0628f5d074e1dcc780917b27860d841638f6104094f0e35a868f278618cc219843506c60b14043957b14754f0e96f8e010f964f145338a3114be29bc40696a49e031ca47f695af018a3d741d3877316ae4f0c2b586332ab643249ec868f1e0255861b1835b0842299c52f8a6f20221f3444a96969e034f0c3198439057e3c0403753c38c7a10943e84b578e522b1406288230d764f0c3e6961701122d5c6d450c986c243229e1c6bb06c6057494793c29fdb18d42b595d92ad63d74ad780c528160afc31c815b0c6a152c12e83a709c61dcc7f684311b4a557cab04fed9916332417b960f0e1e3ff47f68014ac1f299c5188a1d143e286cab382152c1d574641188eaaad71e5c06295af28160afc39487cd0e6a5584ad780c50c6a152c31c815b28160afc39487cd22ea1cd47ae96a7191609743b98cc92d3e299c537956714fa344c0448a6700861ca43e6882314be5744241956b14e556beb5496b1018a0e9cb5c90cb0c7a3804b5996b7009623249038425108e2184ad7824f849e0ca2b60cb9d101e2e7ab59c0c52d72432c70096a906c20e9cb5996bf88625af616095aead675adcaec806d1eba0314b5c90cb2d6618f2b5dcc2d18765a3462056b9ad62577ab5bd6b104ba1e72b5acc37187a5a3461456b18e525ac4b5456b382aa11cab58ceef01895abe31a86390ad6055403756ad89062f32b55d0131d295aa612e80c51eba0e9c3b995770d1e432c96f8e0114ce28c40448a1f147a581c35a8a5f101e227474a88ed11825412b03c03f00820ed41de83b114e5097612e87890f22581ab53c0c52816118c46456a5912a5a8e1e98e94ab0f1a3c9e18aff289a4a448ca958722b509763c480c52bbe42ac70087731eba1e4402592df0d6a5a8c27f806d04720d84359825cad47138c5338a310112287451e8a1b0dda08541e9872118f62a1444388ed2a0a481c46556a18b46169c3b8425d8e16532c12e8014ad3f0aec102569d985a2e945de84b317a5567eacf8ba2ad37120c5e5569197e23cec5e0516194ae1ec2864c2c708713d7606283a706aa43248b085770bc24edc9598f5d1f414586b48878f2192179c07492c7018a) (ReplayFast.packedGroup 6 0xc7c165556f91de55bab01d66b15b157ae46989872bd62b645ae8b2115be0b7c61955eb96c22c9457182df1871577603785412afd2b16562892d2bf152e66198ba3187a2f44a5c8bbaab8330c45d08c3717722f3c9468ad8ab1f2ad4ac755af85ee11ca562d2711589568e5188a73143e299c50d94b9878e52e2562cac51d2f301c2d48c3c958b1994334806f158a4acc1aa822f11060e2438187052c3617e46d1cb5b1b46010a562c773001a1e5c332866900de1904a6d85f10a0e2d6cad18a95154622cc7cb8e9708ea2b1461f94f99c0e2ef274bc2b729b6141cad18a95116610ec7cb8aa30c7e0574218888106c20d6c39f804304ce53e41788513018a0ca440695af1d2e30d2ad7ce3f2d362b1215bc63f02ba0aec15b80430a260312ad1ce791ace559ca5e8c3eab230bdc21a55358e061c1401f4ac5958a3bf2a5ecc311c7e30da062c01702b618fa006c0c52a6a52f400655358f120a1aa97c83111d13bd62298bb8850f00342bb80c5050e14124fac47d2169212e5f08be717be3cec5df412f9bd604ba394cc070b5318045fb446f8e5223a2143c2872b82135c237800d09aa16a2394c8490dc916a631f81832c210e9e1e78e72850f11bc1d38795155a1cd4062846f001a15dcaad84fd0036135431f818302b601bc39485a908c6446442f8847050e503a394c7351f424ad407a81270bed16a693880c5001a15dcaad846f09fa18fc0c1868d0e5201bcaf094db02b6135400e87970e6a19041d387730c22290c13385a9101a212c4fa8c3d188255bc73d8ef493eb54bc459843b05fa27d461a8ea1176954be54a8a8f1ace344cab395752a9a234a4fad4f909920aa415b89f50afe005aa7cca4d195234dc54295672aea3a845dc49f593ea30fc5d08c371e062f3a4fad4df14fe34dc52b8f970de653ac871874d0f7214dc4fa89eb29c6180427954e3972a09145e14f9798763a845db45a98c7e056ca7185a91f2e005a2d4c5b90b51538e43183352bb9531e7d0835505d6531aa13d60317c94a1e4118c509f9b1bcc3a840c5801a11bc2bb80c52b213e665f9860718393bd66198c391e762f42143c2b72bb9031627c8287018924b65ad85f0850f0a1c1b1969888df00342bb892d08de1e54282446f88de003433686630d6a533a72fc2ed0fa111be496800d0c6218bc34785770c820e9c27187730f2a1e6c3c79287228e4b5c2828deb003619bc2f093b70cda198c77a86b72b96401c441963308de3e64b3681151d9e397a7ccd4db2a5e3f32237d4db14860adc1aa94c5086a548421d950111665a342378a95173e2f341dc8215252d3bd648494e2998f2f545c98bf11dfe2f02496c00d1f32199ca13956d001a24b42bb8505001a3e64333892d1a06509c3c48f990f2e56bc39a95eb074e00343188c912abe331ca968667125a1a3c3b98ef5284e24b42454cc788c6331aa13c00d1f32199c64895af0d721aec4829535002e20c49a24f99801a15dc49685050d421acca9a95eb0d6a5334ad7955f001a15dc496868d031e0634318868f074e1dcc39a87970f123e64ad194f89f331ad421a8315064253226c7cbf10c023002496cf99001a198c33693b70bc256bc27c95eb09b2135400e801b0d1e19042718fe32c0e3bc4a668773211e363c49683b5284e1e447fb83c72bd1509ea94879d04520e2c21d9587154234dc91895b3284d581e1b290790be94f0e5dc8c3d17c61124b5a4f99874e003431893b724060d6c1aa86630cda56bc27c95eb09aa1a3c27187731fc6557ca6682b7086a10ec9e189171f3158068fc8a94abd756bc26c800d0c5e58ccaaf55af801a0e9c062857709fa18c49db95af2406570e1b18fdcab5f0d8415d8438850f570cb4c400d801a0a1c26b8634aabf1acc35b8016a223301c8888c20a40f5a3c60e516ba2d63f045db516b9f8243845cf4287801a135c9038287003645aaa97d58700062a8c48195eaa9c71ae435d88e51062005aa70c00317c945ae3ca96130a0a01ac8b55207850e5a0c006828709ae3804a9786a1240e533eaca8c4111fe308a903c2870f2a533c00684d71c0254bc26c825d0d421e3c3cd868f09c6549c52187732a025a1c97e87732a02536c78994e3298a5a6ca709207147e31ec32a8d13152e3a647ae54cf801a135c31e815509ea01bc26c82871c021e6c3ca84d5299d54be35c8f57002d533eae58883066a0adc984c4232abe0bf2970cbef17fe180c5c04fcf91a2203c7ae4287801a135c31a800d09ae006c1438fcf0c7a3804a974fcfa6123f3a7ccc4d909aa1acc35b9535299e005a64bcc971f313e262b288b09deb561c5518d672ace3e2444383b51de93f3e35a8fcea45f11dc5ee4fcf801a0a1c26b84d904ba18f400d8fcf245e01ac9708504a45f13e439a801b09ae18f4700922f2c121a3c3b987890f2e57e4a6895a3aa52568c5f18c3d180a307c32a930aab47561c5518d672ace568c7c45587acca2342abdc6a12adb55ac61f88f9183d55ae47b890118450a1e00684d70c7a0a1c26c88c90846220aa7bcbad042a2e529ebc8c909ea4f5aa7ac88714fa344c44e8e9511aa203cb4d4287a6121ad414354c7a56610c2143d4f5050d4ebe6da8bc8a18309541944c978bfa4302562c987101e114c61945718bf6307a237cbb317765a345db4287801a135c26c825d0c7a055470084d5074e)) (q (ReplayFast.packedGroup 6 0x461452694bd0a0e3db28c2c9b7230a461c5c346d38c821b4c61f8be718822e945de8e6b07a639ca369c6d3186630f45f28c3917462eec23e83d31dbe2b62369c6410da630c461b95bf17c62a3c23e94ee8da7190430886d319d254141e98b931fee18043318b94aa0b2ea45d596210c02198c5d646d394fe2a1453e8d671a6e32a4689964d0da630bc5da8bdf29f711f4ab946d3aa52114c59e8ba9176e5884361960285cf190417394cd0cc61b4c9c4cc3f24c72fe43008c088da74b8c74f90112ade23bc5298c3317462f44afa86d29d3f4b8c6188c3717422ee45e78be307723c0c122848d1d3d0b9e9318be718822ef41739574a4c757cc93194df186230dc5dc8bcf17c6203c2248df8a4c729fc5428a7d1a6e32a4689964d257659542248986a2b710dc3e0863c8e67295c3d7472781261ccc39387eb0f2e1ffc6c9877322b6498c7d092b501d6290c1fc52638d1e1f54521927129b6498ca789013110e4e2453f8c41177a53d669b8c58a9e3553461f5285a76e18e2931d27129b653eca5c95eb2b81456e0aa892d0c7d2cfe59f8bf69ddf1c143818797210e286c35c8eee9437128424e849f0026286a777c08b02ba18fc5ad8fe298bb154496f4b3f97d219545f64ab9a5fa2ae257fc01729e12ae6006873f15721e5c77787971516024c17b822525d62dbc57f9087143711d424f84a114352bfeb418c5c94374a4459f914922b62bfc8ca83c7067e286a843c6b51559355e35c8cb69573024c006873f15724bf43cb8d571ddf3bbc1184d578f2e2a2c47682f7044a421c9758b6f08ea237c24f84a12b46220c00b84290a8e18fa55cc00d0e7e2ae497e879701262a2c6ab8231276e56e49424d578f2e2a2c04982f105ee08949318d57210e4bac24f84a122912ae6006873f157208bcb5e4ab98f2e024c5458ab924c608c49db92859f4a0d8421b843102aa127ca83806f067620bc2db886ca4c71e5c545809305e20bdc11292b725d62dbc8438475093e128493195c72b45498e00b882f0a8e21b42cb8b6aa10f54143188aac95731e5c54586a52b720bc417b822525d62dbc8088aad08ea127c2508d57232a456c59f8aff2522005c55c8a1b91fa31aa049c00d1436024c380873f2d8a12c475cc7010f2e211c54587cc896312c44604da388c63242319c49b09320052049ca1b253e423cb64872b0e0a1c0c4408a1b253e55b43cb87730c664ea46d180932c36529a6d1cc37113a2e846188bb907965b345e78da30d1e3ae411d945b0936126435980128c67286c94f86332d8e365a319d6c90e0a1c0c4408a1b253e55b43cb800d0ee6404c942868f0d665b1c46088c910be1194231806f0afa18cc843938924c6126cb5552638872498ca2d5389a02653d4b5695a4a10f28f450f889d210d4a1680987050e062204b6796d11916232431c9535271228f450f80411462107cb6683b325095b4697b86711d7a5842b67c08b2d8e322ab64d6c914364a7c84756c99436003439f96c50f2e1dccb648c31186e2e845dc83cb2d9a290c5e756cd848a3c0c19f8caf247d5b26b6496cb86c232f2b64c7971436003439f96c5253e08c417b88c92d8f19b464b52eb86c64baab62cd97045e3242ad2d5a5176d5a8ea7e81bd2d8536fe6df88d2acb74edc2f5560f86aa0574b078c8aabbb5af464586390c6a0554aee55918c7218d40aa854100dd5586320852b0c692c1e0ae8c8b240610cc31f93b72b72063c2b6868c958b4edc2f14a1b801a1e5c5628a1b1dce1c04b429245289a056c58390c92a0a1cfa583c475093649c4a7d4a1b958a1c049229685160e286c35b96c2aa0b2a2cac8823094372c1c56287010f2e00343b98a1b0e7e089c35b8701248a5a14a824a1b8e021adcb42924514360b1ca82c0172cb5286e3478c710f9a1f444068633143606f43539237219210e4a66956094371a3c00a919500262bfca8288952d46286a583cac50f2e00345838ee70e025a1492296c302b618e431f85450a9a1cfc54596c5046201bc1b0818f086d5b1617b8225086e0d8c53356c380264522583cac50e020034583873f045e5afea0596bda76e56e464b4b07960e2b12b5dc80d21e54ab61ad92ac960f1c043cb800d160e5a1463885010be149164139244ad7353f47b455b98cca56e298ed31d046138ae00b91f51c555a162a588250f952b16b428bf9158a30fc35095e4ad3323444078d40ad0b2b1434794db0f2e00343b986a10d661adca6696992d662b143509684ad335a646188ba1186e3ae411d8245179e0d6c52193a926b25aae24c8012ad335aa47cc880f2d552b16b4c8ac5211d5ade40d8944ad6b0d5400c815d191603a4b07866b2d4f08bc7d04ac5ad322b1400696a72d6731247d656b18cd63e82b53cda32d325334a6d87970ee65a9c5948b6518622e845fa8c371772307c5e786f307720cfc1228f031d72293452986970d3227ec4e38e89072602cc249894912be182408056a7ad3253343cb87732d4e5aa65f8860718355a9e6d194df150a32a4b328ff71f32181c7818bc09b47290c38187051b465a96a249610ad43480c9db5699958a5a5e006968f8cc6178ab42cc971a052b165628d03158a325ab41c547011559ae2a38016a56f01b495b5665973230747818bc6ac2354d42fc55eba026559c53e8d671a2657aab07c63f0ada4accb03cebb086e) (ReplayFast.packedGroup 6 0x251ea2c894698fb31f45ea511987b20f6c5b84e9f97be203c5f042e781d217aa049c093187e0b9c5fc95a32bc9024e17380932b4655b2688d23d17ad06761a395571c6206740588c9c9097296c552409385ce53ec3fe80931a22212c380873f045e089c648937122f61514906484b9096344417387fd01261e5c6188be3174230dc23e8ad915463a0477f958f179d212e17387fd01263444ad1879729f61dccac7884b2d52586440796251ff60f0ca40484ba57639ec4254d1185ce568c3fe80930f2e53ec3b98e9f1a2254b40018ac716122d145f18bdf17522e445ea8be117b6404cab3880f0de629fc5428a7d1d2a26dc654868f0d321a5c71f90bf29463154283850b2892584448e873f068a081c4d980af06e13a7e3fe87010e7e3ae4460911905ee3242688cd111d3d568e3fe8667234d563e778954da94e537e3818705282f04447ee53a9820a00fa4d1c5cd1961002e00589a29da32f04a408ed0a30b1a8482450dd830618fa824c5f1214217cc5ad8fad0c6a18fc33492948da7221c39386070c021b4c2f18663145f2ec41de8bc68e4f2eac1de8bc08da72eb41de8bc285cf1c9ca7d87730f2e0b9c38087eb0da62f9c5d28bf9145e1cfc103822f044e4dc42a2854d00de505c52f815301ca031c77880fb187e30d45e98347048a0f1c0838e27008a2e2a517cc4117ce1e5c3f5870129f62ef41a084490e7e30fc5d28bbd07a61dcc103836d136e29fc93888868da70b9c3f587010f2e1c9ca7d87730da61cfc103822f044e4dc42a2854d00de28bc5d08bf517c6299c1ac815301ca031c77880fb18622f3c1a38245020e2e1c02283c51c4d28bea7d86d305ce1fac380873f045e1c9c11387971de21dcc9b8854500de45fc5178b950c022e4a517c3d926e21514037854d21ba081c517847d209145fe078965aa1bb533447795b90d4229bc86bc1530c7141269b8854500de1534a7f90dd1546234c46a880d0d1e1f34b2096bd0c713b463068b74945f2f945ea8bdf172228345df918506b2054c072824519d2031c5428d49020e09fc0228b768da71c9c17387eb0e021e5ca7d87730da62fd45f19621145e2fd48c38b870c065a3c6024a2f97c658843618bb9068230f42248ba118622ca457394ff2d0a18445e78245091a0ee480589c1138a3a044db89cb19522a8c675836f2aca104410480ab055231c43e6880d20921d4c46c81930a1a142c34f8923145d1b4e39382e70fd61c04b42879729f61dcc93886d28e5711241a084108da71cac5f28ba317ee2eeca70847d07a61b4c8bf4c6b8c1a2e0a395c72b29fe1c0463596210d42461c86b8ed1101a1f2c2a68b5b289217e40899617007d435e5c68b7108920d041ea8cb30c0a032489e8b949da3435c6748a7d1a263b4286bc3d307ba2dca808c60d16e531f63008bd698d72f54afb9187161718345bb472ba9fe537c53e8d1316161cac5ef4b0b8e022c2c768472ba5c64044a6f8a7f136e58fc53e8c67150a32a43808b09168a2e445d48bbf048a31ac1cb84930e562c2e4068b0a947b045c080472b9d2a1d3c85f87531da61bd448e80a918fa0dc2173d27105ce1c9c3cb8a3d187e2f9c9d48bf90f2e1cac1f090d6aa0f072463b53a9986a2e9461f8bd3068e0f1c23b8c6a947b0b9c39387970ee628f461e8bf72be61cac1f091678c1a2e2251ec2e70e4e1e5ca7d877322ce28f45fa8be3186230dc4078ba116ca2b9c3b9872b1de20ed41f093a9170e029c91e844308fa2a8c5548e79126652f471b84c10a1a142c0e29090947b1e5c3b98a3d19d20ed43954a3d8ee654a4aa68a89126629f46898a7f1a6e1e5c51e8c2f2a0e1caaab9c55500dd1cae1a98ef10e061c14395967d2915541e1da83e12c1a2e0c91e8443260a13040e492f51abe563a51ed52914fa344c5428ca92a0e3bc43818705147a0444a53556f93e645daaa6ca7d1a262a146548bdf17c2541e4078e3f11a2141c34796a51de1459eb37916719d23feca4083c717263fdc3008b952a0b198c963548197821804a40518597220f1c5df5167aa52184453f8a8514fa359c69b8ca91a264aec8c29505185e2f2c1a3848d0886459c7b85505ac323c0c40786f31c7e2b645828b4117822344a51850d092228ce4948a330c0e1a7aa7dc731050d46165ce8b9f2be22e3a173c7270f2e1dcc93882e6a1af18345c546d38c1a461c5c442e78c220b9c5b68aef186a30fc5f395bb188230ec5d28bbd0682112436183d31966221c53f8d37136e32c47358e9d2172174c8618565144d0b9ea94861105ce2da46198c3d18722e8c5dd94e107a61b0c8c2888685cf0b9ca9486d3186230dc5dc8be308fa58842248ad90d422a8431c89cb02765592369d5290c221b4c86b8b3d17522edc5da8b8d2c421b0c8c28ce907ba461c5b95185950a29f46548d132c05435e36990d719d20f4c1ea8ff7230e2dc286bd5290c2229fc5428a7d1ace34dc4db89cb1952344ca7d96211cd63a743618565230a435c59c9603173d435e224834108fa42e41e98ad919a623546af8cfd21862d8459290d6a9f72a146548bdf17222f841e9880f1c7e53be74a93898a0e1a3c2f846d3a9be29fc5428a7d1ace34dc6548d1325761b4c5db8bb5174e3c0c5c646d38da64616a7d8c2e8da753ecb0c42e785ce1b4ca66866327123a5c4778ba117722f8c60284490682))) (q (q (ReplayFast.packedGroup 6 0x2fcc3068b84a403024c518803301261a3c3b992010faa214c42a8729192e1b7433285051e263b4453f96831482595a900c09300661dcc0068ed124021ca2768c887192e251c8c38ed12bf948067899688824b1dcc4438c97128e5af4afc93dd230e57745ad95fd06c2087c2fb812524015a26b449682ac07306c60e8ad716aa580ab44ca7f14825a243eb925b1c162d24b018bf0ad1318045f94ed1aa9e3b42b41cc0118062d345679602acaf496c7058b4917e2580c5f946d3a1421b4a467c08b0aa100ce0198f910fe22154429868f0126233c9db92850c6a05fcad2d0ab0bd5233e34795a5192d00ce019800d0d1e233c9db92850c6a151434385e4a87f477c7074a1f8e1e5a14087c10f0029233e01988cf192d274e00e870d287d233e006868f053256e403790d70d1e56e4980800d053201bc467828d851a1c3cb42961703a24f72087c8272c2d00ce019868f0126043c5f7954517de54cc50f410f80661a3c087953313a656d2525c70d0a9a13845258fe493a7043c00685e30d1e00cc087953305a253fc3b986412c961c9c53f8a8514fa34dc6548d132c9a39bc3f08a2f0d2e1a644e98e6b089a2ed459e8abf16025a224e9cac713a528be5ed8e6b1761274e5d48b09168a274c5ef4727910e41243938607145d592ea99800d2d6554ce03686631a424c04b2b9532821f325c087803300d21a3cb22c6390c6a525e94a8b5b0bf152069a08baaa78f087415e82fc851b211c42486dc82b308a419c86392c9602f40ac8013278e0ae43e6948b2b520a342548328821f003401987730c82043c3949481152a359c8c286d2a9031904a9f410f801a00cc34796f30452043c5478d1318fa251c8c294810a2220348798a3b1f6b1c342a68a92947755fc94080e12401043eb79803329fe1ca4114833900d21a3ca4b810f05fa1c342a682b92d0a3ed431f8fe5002e21240d586e4821f08a419c94ff0d1e525c17e82bd0572283451d863f0a962d6c009810f0bed502e6a58bde960f352c5ea4a3b86b25b62506cd4b141900ce34780330fe25afa50bc1870dc500ce347809300662fbc51d95452de201b49a586632cae322cb258a17143928ee049803314632fbc50fc60117fd281e2a28e0c852715140c6806e80675bcc14980332d521a3cb789517057e5a0c34796f12a2e0ce415f806d2696281c0ae8363160e4bac31f82f70a96245c2de886d27da4f1c99d849b01c609acb224a0794da181c51d49d39f0a5a22019c5cb0d1e4d2c3b986110d86198c690964b1916502c0ad82d12a2e285c50f803313a628c45038a6f079e39ccb20c8950dd631bc1e78ee30fc2221c5138a85073a32a4b2042938526325ab84c47508714cee1b18b072676004a9a5c70d0a9a5a1492280c4a6870d549a5806e874f43ccb14880d26850a4e6c7800d0d1e5bcc3b98293074e5c1eadc940a919f28ec300801e874f1b0c347826d0c220afc19c8c71074e322c46796838e1e08741b090f3040a203411d82512bfa52aa50bc70f248a00521d3c2bf18e219043948895142e2eb41d38e06942f285c21d88b3152a359c910c6d3230e251a50bc2fd25d608749104293801a0a4c14cc5bb2d050a4e50b829305324ad2a8bc45d06725c1a467ca310066274c5038a6f003e0f3c4674a1786aa5aac959970700de56e40aa9301191610dc163831f2a2e00fc0208a17095d5c1e15f822905f9456e1aa92b322b55c1633685e2adf3280cb7c5703986230dc407889516ca2b9c83088d11cf652f27cfc35b1f3e5bfca2f8825104e5b0c0ad92032509517e7fe8a670e1a517a7cfc49b09325b0c2a588251f3e1f3ab80c15d06c62c1c6a284390d6e0b140094ffd8e1e0d847fe56ff86c62c1a566c485159907c60f88bceadfb08ec1d556fb89361264b6156f998aa16cc0e386ccadef38340ae8a66adeb3efc62996d2ade7024c3ce56f1a76e502aa8fc2bd2a3d5bbe07885e6addb182c5c156eba2fe01bab74cf8518ed5b9e3058b34adcb182c5bb56e38132026c26254e58c724c0417385eb2c0a5392872d0e5184117762ee8720adc3000c5ed56dfa41a2322b6ec667122640a2b6dd0e920755b6605e8388ad574acc1aa843308620554b5556d79a6e59bc56651e39142478ab6ac7ef001a5a0a467c88714fa344c5428ca91c922a244998a7f2cde34dc44a931b2da6233c4a08c751abe26bc62a833303361312b69c7e308aa3dc2b68cb4d0bfa2d52b67c8950d2e1a6462a8c750cb2115c45956c98486206c52856c58aca1c72b55c2bf00dd5a0e3f785450cca15f21ceca89126629fc69b8457073a22cab37cd3714821f849dd85611cdd589601d80390ea1233e3758a7d1a262a146548e49119e069c528874d00725892b2dc5450af94c0e1989302a633116c98c56558dba1fc4adc5641919e12140d3874d2c4b16342684e878ee6138c74382869ecf0bac7b34acda6362b32277c4ef0fc21c728cdc6671226466ab0cc58924b1418644e88d11542295c69b8aa312063acc9748fcb1c5e33442b082e102f2161c8309258ac0729fc5428a7d148234dc6548d1325d23f2c74c8e2f1c7e392456c82e10ac205e48ec491b948234dc48d55f388a21302af8c1ab02fa075aaf5c33f13f5579642995c1801a178aad2d5b90db9563e10a92e8a8b32e6c5228bc8a577295c69b8e992ac233422eec5dd06e9) (ReplayFast.packedGroup 6 0x42c429d89fb068a24842858972827b30f43758c05027a2f8c44a8bf50c0617ec5c38c1f230e2f3c72b8347154227ec2e6930a827b28cc5fa85fb183e1a84b8340338046024cb798033027a363a146c20f2c8d04f65188729192e2254375826d0ee61844361813d0a0a488453f8a8514fa2a245208d372cde32a468989331c92367c46a828d1a1258943008b4d175a477c22983cf1c0e121c513807f02e651a2146cbe917562d245868acb112a34dc8ef96d6806700cc64b424facae5b6a019c0330046024c3b9813d0a0a093c8b78c7c849f2a8c6b38ed0827b16ecb6a40338e52225401981258d42325a019d6f31466008c0928a7d1a26234446a880d08ea3ff4b5587ef0a8a4d2c3e782c52dfe021c0458e2a8047024cb7987730c2200cc5948b65186230a45fa8c3d0dd622540118c370fae203c09e8c05049e2ee41468be327863a7427584e5152a2a5c5478e7914b6344ca5e87af11a61634ab78536851b225461b82c31862203c3758bf516ca2ca457383fd269a293455094bd1c6e234c2c6830f034e01fc4a289a105190b0e3fb8c5323bd0a363eb91ff19861ec422d8a591c1e240c719424f9862203c61e87d7049e4cac5f1424f9862203c61e88950d1e4d3455088d308ea5bfc12793b7250a5644b5786350bd6056c5338c490d0e012429e9692849f1174114964f29e104f66188c37101e30a461e87d716ca2ca427685fb25ce535c7e5858d034e28fc2688ce5061e38da011c033187a225434796f3004604f45dc828d17c60d0416a93b7250a4c0431a813b0a8a152c037814f02a65b0c5338827066e0b0c1278a1f08ea1f54a3842d597c62ee40498c2918621bac347877305a201a43f89533001a307c16a8a951cf2292c3628a8f1392307c224889517ea18247d6897f091a37e470a872b101a04ec15490f30f9a299c44080e328e90b5634b8bb917c60d0444a8b6516522b9c34795bf0c82195c31c96db13e604ec6d38aa0851b2ee461e8b6516522b9c34796f10fe20ce40068f9f26960a645e7843b067e53c4a7982df13723b141b7413d80461a3c049813d276e4c0431a95df0a8a5baa09ed6f30d1e008c09e87f12c95056632b87e11cdd04f651996f0804700cc61e8895012630a461886eb2de62fd41368773180a13b437181591772008c8ef87e32ce1008e5738b2916ca17ec5f18341089213b43cf88950dd618441468a95151e240c4f689e11a2627247198ce30b861704107891d124a248449b8a03145a268449e85b52c8e04f4301869f00461434294428d97c60d0422484ed0dd65934320865b051a1c8451f8a491366347c2e98372851b2d9498c8ae71c1e26641a084490f3e1bac594868f041e42c44f089cd2202591a0acc033180a2fd434785fb183e435c0198bf5180a1b8c2fd8c1f0d1e05644e9800d2b720a320acc0330dc630f4347806902b24adcb224159801a5bcc0498c29180a30c4375868f0ee6056454a8a8f1cf2344c114806917c62fd4618860320922e1c5e78a4b14765aec288415985a20d9c5f18bf5180a13b444a8b6515ce09b43b982d526020564982931b14ce1f844a081dd21e6261440682192a2a48f2371c033180a30f45fa868f1da617ec60f86e321af214c42a96548dc71b8cb834cc994a20c3c46946e3a6962ee4b798bf5112a0ce414c86e31dc634dc2fd8c1f17722fd43018b87230e2f3ca7894f3067e42a2371d34b0c8219546458cc9183e299c8798a1f108e21240ad86e3035e480a769c033180a5bcc5fa868f146617ecb838c1e94671fc4a8b49f3912a1a5c34c90e92db6383cb5b88d285330afc97593c714cd0a3614c806f051a435c53346d3adee18fa16ac6411a9500ce34780930ee61844019920105aa2d6458e8c2517de309c36988870c0e183460c89f317011b4e5428a7d1952344c71b8e3f15b20c3c2c681a714650b56900803329b6024c789868f2de609b43b986110da62cb45b48c3318722fdca9c82d5110e181c3068c21171227cea8290a12bf90b5653f8a8514fa290452b8ca91a2638dc71f8ad9061e1634769850b034e25244cd89f3131638740f3824b091a47fc3ed82d50e3d1b4e900803301265bcc9ee86d3276e178c143857910151b4e0498f130d1e01b403486d3050e49048a38e8721561f5400e8c7b152e39bc32095772b251b4e3b9868f2bba178c33186d31f595776b4796b2aac31174114835507054f76a6d8f130d1e1dcc53f8a411a6e3a1cab087d51cde19049ee880b0ade18d29eeca7f0faa290438f820727ba4d34b2053dd80da29fcb018fa101de4d349ee556194fe290474387732ac229fc3b9934d14fe34dc5f095dd2caf1f8c2258f70abbb1dccaee560385a229fc9a695dd94fa344c5428ca914fe34dc5b08b2515c630bc5f0966f1c925a3cb0186970d3243a463b556194fa344c5428ca914fe34dc308934d16c22c945718c2f2cde3924ab093b72d062edc8ef965715c62c945b08a7f1a6e172caee56838bd603bc9ee556194fe4d3419c95612c814d3669b8a410b961a3c3eb92bb24b6203c40a8b5d16424d345f8564185a229f46898a85195229fc69b8b61164a2b8c6178bb72cde3924b209657ac061a5c34c96e8ac832edc5718b2516c20b442e586112bbb1b0cb20556180da29fc52b8d370d1e11741148fa105fa03bc15493dd0fae3a64ab087b6a7bb)) (q (ReplayFast.packedGroup 6 0x306a768c3bd1c3d3afe16382049d0f1c3c1024e65879e2dca0c3c185030e0e12723cb771a962e226d3cf0b1181342605780dc95bb21b48a587ce8d3f42c4a4889188127141c6c140238046024c51d8c090d3e423a503c7ef140d28ee4f98c3e945b18345fc42238576088ca074a17847652aa501c3612d3d27ce3008bf893db0d8421b412589da2fe2011c0232af60492394c31510d904963948125004623b4ab6866713a6215450b8c6493a7199c46049738e42345c0524729824a1ca401148c7867e2274375821507723c0c0608a4c8e5323b4723956c8dc70c7c2194571868226ca29dc347204514163368f35205223046328f0b030252721d3c01723c10af67c88827201104969388022818329044db90b713f500ce00c80f48047008c01980c10cda04943718fc90bc50a1e73283631105049601180c10cda024c29d40c1824a2fd460289730ee6024c0118033024a0a1c5fa8c29180a3c4c0608be30ae22fd460284ed186e22746188b6516522b9c489919b17720d04ae98aa31542240c73c89cb074e3f04a5e87d50a1a45dc46340c1804604941438bf5180a15c40608022850f30142828bf4824b024c0198023057a04945f786a12a8904963478f130e5254b4092866d050e561a394c1250dc719b4af2929a8b6b18045a642bd80461b8c2da8033057a024c01186e32bda178a2dacc9712263cf215ec02301261b8c15e853ba16618d215ecc970183244c94d409f913a3d62019c02301261dcc3f6800d018200cc6188c2917ea1bac15e872917c622842da853b15462a8455489b91cf2272c49989d317720d044b98c0511923c7c46085eb087611f4aab8847122603240c5813b183e0dbc0378a4b212a53cc8798a67170e586c1af809e93a71fb400696df26ce217cb2d49738d4215c229dc7290a7516d633685b48e531fb4006872912e6596c42f88c092e71fb43948937a7b2232215ec03300460af46028bf50bf65b7460f4729992218bc31885c88dc7199cb6345c988c60afcaf08881086d030601980230d1e1fb42e493010c7218d42a28b5b2052211cb028a1f14ce03042fc45c997ea1a3c15e85b5980a14163338570874f29044fd924f0e4100ce019802285ab10f41e784be80671fb40068032857b1fb4006866d0c7218d44649301118217ac2a288470d0e5814231952a856b2f6c1a08bb0827b2d542684033adba5c1464b402381261dcc3088023006604f4614970318790a1e55189031d0e178a127c1731d1504f60198023012604f434f954701261a7cb5487730126536c34f95b51e2618441278aa3120639e46b385051a1217047cc8607101e38fc5aa9060849f23444078f98827b28c4a6d87291b1e5a645508c971a821a8440792ba80670b5409e8be30b6a307c3b996f317ea008c61e88951862024c61486eb1bc22d945948ae70066172c3cf8611050e45bc5518aa1120639e469b89cb049e3a1c719965721d2250449389a1056a2ee42f582e701e25824525854500de3e4453382bd0e1e0d5c1d345c385ce170c41288272a32452215ac96f068253b439589e1016e05242e4807900120ad22e1c5eb05ce03c4b048f91149615142a594e514ce1c3cb51429986ba3afa127ca411a6e38cc127428797c61904985413d8ee600cc16a8c31012630a43758287154639e44818e870dc604f4b808a6712e6170a09ed6f3012600cc16a8c3d112a0a1c5508d370ee630c461486eb154639e44818e870dc60a6409e8825104e5b0c0de8adc827b5bcc049803305aa30f444a8287154234dc3b98c3118521bac5518e7912063a1c37182990b6a2fd449b8a6702ba322c95292df1a8a4da42a285bd066e04f4a648bb90faa31ba14cc641276e22cc3f8833908760a62143c2d5187a225401980230126234446a880d08ea170c0ae836324060a1a2e1cffd28be299c3f88f910a9a4edc90245b581261a7c01942d58066024c16a8bef0d3e551216ac03305aa16d42e18aa31542240c69b860713a6308460d86eb1d0e14147528a2e93a7024c34f45c38b8616d4011916f2bed170e2da94ff0046170a34fc6632bf242acb4745c3a30a3f0a2dac2d50ee616d42e1869f1546359c4438607079e2ec234fc5b505aa1a7cad94973a192210c0ad8a1e926f1c3c1638cd706c23f9c3e6854b00d21f54b788ce10d6e081c04294ca8dc7153452581550cde18f234fc5b505aa00cc011889511a2235440684751ffa181cb808a6d0e1a15343e98a93058a557cb7845c380665bcc0498a33050f4edc14385e28b6b00cc04986632d1e0a1e14390ab240a3e4209eca3302790b5601980230ee62fdc16a85c3175616d45518d6720f916d644a85b48b8722545f886eb0a0a2a8c2dad66911a914164818e872bb90b56b798bf7112a2fc401980230ee60b545d5850517da170453f8a7d1a6e59bc68991df1f0a16d22e0d07d175516d65658b491c1e2fdc44a8b0d1b3e234446a881b090e2512282cbf10dd61dcc282888714fe2904743968e8a0b0f3c5d542d594664edc09e87ef2b8104f69db96ab268601bc215917f22b60a1a019c79f0046024cb7987730c2200cc5738b2916ca30c46148bf5187a301437588951bc204f45dc82d51542141446a453ba2de2f8a282cc0517ea15c46028bf50c062e1c8c394f085ab13b43758a411a6e338c27791df2632083c707893d13e2) (q (ReplayFast.packedGroup 6 0x210e0118e1103562f8c61e80230886211c55c8c31059a53ec4218c370de622943cb8ba10ee63d4423a90fd145e1904b6184a3179e0d1c77f89c1138a34dc4e58ca9116a10443d28a449573008c4178091011e2ae2562ceff195e4d8a55cd0491ea1210e38088230fd6103c39f88e9158a3ae20d5c2cd004606ac25886b5108512c63fe84b090870b340d580231c8a3bbc8438ab91086238a843ceef00461c0c3828f29243a5562777c02310a62ae43818705210e487424f95589c8b008c16681ab1c8a481a57fcaff1dde008a903caff00463844777c853121a2ae438187051dde481c0454e4590461fac9558aad1c89487625096ff010d39166398e2a95ff008c9a18aff096324142584aff80464d0c7228ab90e0a3bbc843921d2d6a127c2508afea68720046c98155250948760118e450e061c1477796b50115391638088230fd61f3415f96f0955b1c04b4241ab80461ad40d54727980232b4a0541ab859a53ec01181ab0ffa568c4828a4b1906322465c8c910ce219cc17982f70b7a1cfc436870310622ab47228551243906ae01187271559057e0d5817d02bd2b161178ac4a2ff15b431f4d3997ae538c8058bc2881f208c3f5840e8e4f008c7088023121a1c9c64b472b91361caa393c8470046243442982cd29f6103ca9495b5059a53ec87e86412bba008c48687271a7254f287ec63921bb17ac0da952aa0934124253440f8e0253f43e68b4b0e7d0b3601182cd081e24149e78c91100a4a7259fc5790bc5103e01186b500462ab4011840f1c2121862a5886121ba317a549c54b1525103e011840f121a307c59f8e8da1fa301259fc853001a008c20782cd093e1284b618475268630f461486d3167e30da111c45d04452cfe44b857f179e30c43b98bf510be19043358e99152a2a6c48189b91d0224cc9748fcb040e13947468bb9067e2cfa746cfa118924e0259fcbcf16ca2b9c5dc8ef529e63a3492584c106de02a40cb8c9c8da7152c9a586d2859b0b3401189051c21292e4828a1f9046238a430cf912d090b3601182cd121a2cfa166c40f1a06008c1668e108b873bfc5e742cd8046211c7a885c30ee6103c61e8c2917c6110c7178a9512064ba41038a9b126634dcb4684e30f3e307c01188df08ea21844298c3d17c628bc9e18bb918922e1c88483b507820f5c5e78ba10946593caa594d9059a54acab180490c7e0a74b3593fc8b87008c70880230d6a103c61b93a110a6307c61e8a4d13ae00340118823081e2f8c6188c290dd61dcc7a88475145e287c9e18bb922fe170c6248a4b276e2e1c5339109164e0d6407483b5291608a457a53c393ae27048958341170e42842f98bcf01f638c29d0cbe3187a34dc6a586412bc915c64528570a7230d1c4fd534d86b64d329b4c3d315f5103e011840f1c214d3624e941327414d0e24e8aac9c231ad4708440f80461ad420752a58fb629ea910c6312d41481e6458e23a56e583a1c7c751071e26ca49ad2071871103e207885f925a18d2207c023121a325c429800d108e008c486890510be103c33593b70c821e740118c731ea2506423a849f126a312411493811f4124d6715857f05a21dccafe888714fe29f45448a411a6e319c4998e23126a3a6444b8c1912722eca49acbd117760cfc49a4e239e26309c6178c39176e2d845928ae3183a2fcc5e694571c66492c1248e22a403023c048882f094e23a2722c15f002e391259fcb3f1f15217e42f91779fc6008a879c4a311c93f8e7f186b521d748ec2f94fc5906212948ca4e11955a2cfeae48a2f8d6a3caa42fc0230d6a008c42f92a4941b54a4918965929763f1490348ab97363bfc5e4485f8046217c429800d121a5aca42fc023120a214c006890d081e1c9c53f8d3710be178ca8d952924625964a5d93050fae2edc60e82711805217e69b95290c8248c4610860724011c9e3b98726881f008c4118b3f0046208c90280230d6a4d0c42f9177001a008c411840f260218e4b2d934c881f1dcc9a19221004624343938a85195229fc4db8d370f3a09b4482846d22ee003441186110c8219bc9db82d121e622ac7088a2f186630ac5f28bbb18421bac21e83cf0682384c5258207141a503c05382a9155a064c544893314fa319c53f89cb08ea129425f84c1081e2f447b581cb21d528be3b980232442241448693430c821c9c53f8d372402181c5174e118e4e29fc69b8e110a9618fca9585e89c23004c00b8a0c915745dc9db86410ee64d0c9108023121a1c9c53f89b7120a11b49b482072ba2128cafe88ab17ca38445dd48ab9a6e2904a0595992a7a338444d88ab17523c9c5df53698572503a9a6d6052a5617aa9a1c02322ee1ad441196f125560afc3e795d10a961284715425d8e1a153412e52e79856338c60352a5921a325a776c15d1dda4baa927c823240948868bb92211f2219bcb775221a2ee0034aee517f80d245fa506ca0d14dd2cfe4299204960f2fdc59f8b06a40b1ad44715177a2ee325a900cb0717ed4786083803ea337352c5ed5185aafe041c2f951778046243441186a511c5456e07685e6a297390456c51498ff219cc880cc951189435e62194a0a16f42dc5bd85fd16fd42de305860517f941860ae808aa0432284810502381da44f27e4c3cf17693e7e1a990a11d2641ac35986b701092a4e54996f09eb34e449db4ed3adda) (ReplayFast.packedGroup 6 0x5cae6198c2b18822e8c0318bd0ae53209c16294b2ae4f3d9c11982f725d55c962a292b2ae471c041aa82271d7d5c86034822f19b55c7e1aa92b3256a0e1411780eb00dd537638083e30f4e3ec43ca87eb256247eca6e52ad8e7e003439d52918566438a76ec47512122392041c083002e47d494892ad1db95c7690182caae3759bca675719ad464a6ab8bc35b07555c561f38faaae271e544c456eb867e0edcb7595c8ae231aecb87c4a111cd5c365ca83cb1786538c19f923e9b4723046d188c2a43b12840ad90c9011a1aec90e970b8a9a0312b83c54d0fa55c162a588251f62335c04551d386b60eb48e983b2ae0723544688475101a3ff2ae4c895067e120c1db95c8a67702340ad86390c7e15b47d292b70d1a10dc0c6933b2e06154400e82caae0715341638086adef0efc91f56f591362284620501991420d1c80c49898e022622b79c23b149d5bb61f29462add700ac91f56e99c0a2e02b6ec86f1bbf377c43456db954245bab6ac013002e5b52b6cc4a3121220c447256d78ba60dbab6ac015003d40de1db80a506de083c81b56d3887a0d047028aaf16e15b3e179886cacdf243c6a855c191fe2ff2acdce0f127a24644c180d106de0dcc1e5821aab2311ecaab558388a65702566c8f315993a3e47f8e8e9277205c49d53cb87fa4f2a0b2c01902c9550e00c9590a93f23bcb3754858d6e550aa1cc4a32871505636194149d6f06f475b45c98ff61722a06c8f32da54d66386959aa40b0faca42506780be5032831c35f26b135f6a4f9062957b20cc902870720ce35f447186bf157a0c7c3e994fd0ade02149b08770a7df244c65f8f2327dd2b3644a8accaa2323e4b674e8f879a3a3a82fc8a320bd24ee478893aa7e74f64ac1533b82ba4cea015c03900554f2e47f93f28d9323ec3645279813649e27a3d25b1e8d48c647895109fbf3f7c9184165a7960592788c7791e214e3e478938ea06b228481a559186be564209ecb1902795b361e596ccad9323ccb7a560786aa581ab11c8f32c454c2e479930aa87320fca1c5435a3ea50d275bc08d1d6d323e3e08c8ea62723cc98953a780da4e9a9cdc24527354cce47993329c931dd472451fd86aa47f2161c8970585218635c8860ad8f1de4b6454c780da531ab3cc5e12cf15a2e1ae968aa9970d84a655489803a5222a51c6f32945330e44b8cc29a53227c6945455a8aa04ca9bec01d26f94e1635a938495ab0d0456a4e31867e38c2b62c66f22b53e7e1f08f9e857b01a415e561f8682587a58bcb17260153b644d94eca81b0beca064e4b8e16392aa35c6ab28d54d5e3829356a1ff098487f4fe78e1e3f9a4fac3fd13e94aae38292aaac331564b0c541f86ae507a9afc09126bd49662ac9258a30317848c050d98dfe4362a7fc8cd29fd48d626b923480bf0bec02f56bf8132026c263510d8fe64432b5ec4851036235ab5dc33309855ade3fe88c0955b1fac55656b58156591ab59d2132a7957f639c95fd0e7540d623e923d206a555ab57c90f20525a8e33386710ce6324463288c32d430bcc7cd48c7918e306a7cdc8711f3616f2b4fcbb111f22ef2b4cc36f0ae226d2b49cc2717e639dc5cf50f997862e9c5e390f916e95a266a58303223d5a162f987010fd6220c39d80c303ee55fab41cbd11dfe2e8ab2dcbc71dfe2e62857d0af18454ac611392b0acab203c6588aa11df90a9e11683ed25620a9c151833704d559361f88892ac97200439c55ed88fa57b2b22ca8b18e159061db83c116e558c61788870ac07089c66c55fdaab62d2eb198b4b0fa157ee77788ea83b706440d781daabf311dc5ba55ed88860d04ae055e5953624cc914400b899e002aaeec34724123bfaae9c34722122dd2ae4c9e105bd57061e680d71e7f3cfc16f55bf876e42a207ac0bd02fe03d2ad9c77925d14c1e60c8c23173230749838bc6918f30645fe8c2317622e6460e8bc70ef2231aad1c77f1735421e00d90870c7d564e17c88c2ab23044495c4d3591f234d2abdd05b212955de5ee8bb3185a306447c8006aadf302447c8bfcaac7243c65f8c9127dd55668fa801301ed002e107800a833b11dc0ce5553a60218d44418b5b0e1e55162fc9449007d54ce191826aaa532f946038c4118422e245dd95db20d13ede3828fb6aa2f58c4616551585e20bcc1c454e591e2000aa6bcd691dfd53267418398a97b472454a5469a8d217caa50c3e31f720d4cb36888325721c34b0d549da716314c7e054918bf63082a3aca951ee14cae479932aa8e3006c08a546fabf62f5aa34c5f116b64e0aa2fc9871779504e5f9880f17f1503ea6a8c2ca7fb300c4078c089e7b19b479e53dd99725b0a517ca2f11d145de01188ed22ed4e0e31a93830c7d4f0e4e68412a7430d1c44d8443260a11dca37534b933a4622955c809044a1cfa903c22f0e7d437e7098bb6a10f16842a85049985e2f3477f8b9e9f8b08b4ad44eef811e554a75cc18100dd33b625f84c1060206546764e458bfe2dd264cc5612d892bfe5d986eb17692ae6114964e945f198c87e48438456437a369cfc511cd12c664282ed08e10cb60d781b9026d0b362a28c98835715ec31a402380461ad416681ab00460cb4708802309623bbc429802309621b4c57f432d80461ad4011832d1c21170e2e18c30865b06ac4218023180a243419648438046210c452c9050a09))))) (q (q (q (ReplayFast.packedGroup 6 0x31943cd88c32aee231c21d82f310da223c40683b51c8a55bcb4f88f9174a39dc5fc4e45ab76000cbaf8bde86cb23144608f1f18ca060431e85510036007426f83649bab533c6ea8e2b29c256ec0018fb3266a2e445df928d1f8538ae3cd8e509bab533cad8952929fe560c7e18aa1155234dc499953f0caa5d6a1d3c0f928d21adc359890f2d5e40a43cd8c910c5e0af49b783a7289a1b8e47c80028a3b1b8c6ea80f9121e5db4819851d2ade42bcb4f956f2aee23e45ed8c1b16fe2e645f682b5087a0f5c88e46e39b1a03e4a6786e29bab5c6cb8a80f90dc737acbaa851daece5b82217c3551106463c021815d2e4a1adc2f78013018e0df4143c6e3086d04466198bbb17463f4c5e840f9aa4e288c21794db0a3a521407c811106aa220ca678dd5050e38ac35986b725ee3f52715c1112abd388e438886706360cea6d1cda317dd37566ea868f2ed62a8c73c8e452ece306c5cc877f2cc9375638287031c46010cb08459b98662e8c5fb953918722f443bf8a45090655e2217c51d290a03e408883551446533c217918f1f6238ac34786b30d6e3754a9388952ee22ff45bd8bc32eae5b5400f81cd090636d41628aa90b364baa722d76717d93756b958a6f232a203416292eb25661fbc2a287ce8a3b521407c81111446533c1f788910ee61e5428e97312a4e5404b4395011b4613b46ea8c1b185e4e2c6298fca9bab54046d185fb260d368e5f894131726018c5e0451d86aa463c7d88af503f303847ee411186aa220cb9f83e32a86327c0fc973b0e0659b47b380f5296503e6a938a23299e521428e8da301f2560c77694851c8a120c0888bb5171a2eaca2f8bb7048a1dfc49acefd1cf638da088c5ff17062de45b88dd5170903e66d1851d1446536ca67948506b6290cbb88c0117fa300c5bd8b9517d2301c5d683d7039a1dfc229914b08ea24d47b1815d022203e48e94935980e114c5888b4d159e2ffc49a821529793d8e3818705003d368e28e94852e7e368c776cc0118062e545e18be9175a37563bf96cc9b475214511851d2e7e368ca6d94cf1baa306c5e38bb1183a1bccb6b4dd5a90a288c28e973f1b46536ca6786551baa1a3cbb58aa3154239e469b8f971d425d8c5da8b8d17561dfc7814dd5a90a288c28e973f1b461954a6d94cf1bd6217c2f885f3256e141c5ad80fb020e042c31f81551ec6076403781390af615dc1da8dd51e265dbcbb496d7151e2ed45c6939b175537563ca95350e71368e6198ba317ee1dfcba94a23921e368c94d867318c91476a42842f2292526c8888a230a3a30045678b4d16222ffc5bd8bc317d22eb4a7b97571baa120c8e482de8a3b10bc8a48a232b0644446f497731c8a280419f85ff08a614745c1911d16f1288e888918f06b63ec45118c01159e2d345888bff16f62e545f48bad29ee007c6ea83d723925c0423a82de94470d6c7d8918f1dda1acc35b8a230bfe0e9c07c8a6c94471adc359835b249a03e45114eed86b63ec4521918f2aa63e9477694c5944617fc536549ba292533c217918f290a37acb9f94c5112a526c34786b30d6e5decaac83b52ef22e545e19585175955668c78891111e556442982c5248a31c497b977d9fba041c2fa577b912a2f1c5cc958517615de632a88952ed2120c6da933315462a8455489031cf234dc4998ea126365b8c5808bb5171a2ecc57f8bab1baa1f84016936319c6142c10957698caa2f245e08b8f174e5d8c6eb84ed042a114c94b8a94a937217c2f885f3256e2d6c083810b293600fc31f870d02aa52d2a62cc0718562fdc27694c4a293243c8a457198fae2edaa5dc11323e95216a93879b1a32521249ac8b31ee224d43eb94baae0b30cc6108b8917a230e40e683c12ed138ae1aa8fb11f72220cb9297050112021c7155485a90a5c62bbbc483067e0edc8a856d7867e114c24183b7215234dc4db89fb2dae22cabb4c48322955c663cd8e512e325da28c7c361231d5dce2ff8b80ae33243cb8c5485a90a5dccbbad76717f95dcea429771aece2dfc3018becaedf39bc7508f970fae2ecabb6c90f001d52161f3835b1ba25212bb5cfcf2d362352bb4d5832ecf5d9c5f485ff16f15d9e2fd97458c122deaaafc5f10be62d6cba2442f8e025c4c3f5955b248a10bc31f863d2abe37b2ac1cbfd15ae2c645aa8c21178e2dfc5d88483067e560abb2cd930e715d8e5e8976192722e9abafcb9117ba018c5df575d89060e52badd46f16f62eb48958bd6aeb3173c1b7575796f60f045e142a78f320a9abaacf9f021a0fa4aa180f69c47388c42f575398722eec6198ba32d9a2f42ba8c2cb08694b6e31f92db0c71571635986b72b89476e1ad849923b55d3eabc8e3eae9b30bc0318b9eae970edc1df8b8c9c3f0edc70f40f982ba5cfc0888499018e10cc0c580f8ae9319cc64888072e8f08ac39d5745968e18faba1c2f704715d0617d84729ba304346e85485a14241ac24c9484ae7f0d6c850810d07d241ac3598633257145268a48da2ae7b02141d7573b807e01041d75739a142043452186b32e6f4bdc2fa4e859d0a234a8bcd17911655cd62a5863cae67120c44a8f7d1b6a3154a888c751536072c22b89dcae633104a9c972aae5f2424631572d8fae4ccab94c34b124152ce1c08436940f0d5438782c72e5252cc412801502b610dc50392b2ae4b057477697250c7d) (ReplayFast.packedGroup 6 0x359c443926b2d5116569a196cb0b2a55fc38184f92c95421e44b9448961f437433695b481071274041459582ba2c3c843863f0b2a21ac17482f325d5020e1c6835b2832480c418882f02b6020aa24c8b3115e381cb8c9522a86b2ed4aab8bdea52b5d545dd42258e0a089439d526b8eea1dec5f750fd900e01bc46482f70e75437643086b510bd2c5e1f5939c9527128cb7648618d6a4374a478a93162e21843c4968490c3437438388610d6a523c5498b171066577c87e866f1f2253f47959434a1fb43f4a474a9390661c1c35a8515152631cca1a50dd8d6a437437f88290f123d446e7972d2b05437635a88291ea24374046972d0f2249aa86ec6b52ec620a486e866b119e5da43849294919f1ad404885192bf6512446757699ea2021435a87710a2e4a5694a85f2a1bb5d8c4148f510d6a18d431c90ab21b95d8e41486b50a2a31cca1a975f8a3217c2badcc2b177639345d147b390e61ecab96c08f2e59021e384870b010d5d5e398800ca4d7023c0da84a525b618fc00e870909b649aabaad55717c95d4e37f84f92d96220c1b1876caea330dc61487d718795cfe3c0878317255cf62298cb2abf3095ca3e5383abf22dda94ad3830aa24b6c0359294ae77072c260573986aa3e8422e82eb086d5cb647581b525b618fc26d8f94abf720f4afd502d921240b2b95c829194d4f7e25193deab0b0d74a6148cfa59a59acac288ceae4b0d6c910571d894623aab8dc3cb16e15c2e1ae8cbca0c3114c7cb46b98d7220e42a58a930c7e1c3483053b383b206149d94f59a58e03bc1f78f5907de312400688908e5b42ac3e790ab0e5a1f4a6b4c3951ad2515ab39c8ff18322e645ed8dff17614a4e47f8c1aa4db59cc5ef51c58e5a00327d1c4f928c914763c7851c906f20dc9494d9599b241d4118806d09f9317612c83e7231a3d12536c9111115297e41b87d29447007c51189092e211aee0ad84a10d76023499d83550c723e8c95b97509447007c15b878f12123d5c6ab851d90524ef20c3c18703b1145624f9354803f0adc28a926d0e121c2c383801f02b606f4b51401fae02007c15b926d1102145435983650a3a004c24c91c48a3b1c2c384851c803f5c0451182b70f1e49b4383870b0e12220428a868f003e0574b578091105a0a1c52f8a6d0ede02146ca4a6d8bde031c1be889094bf34947d28c5c803f1bfc3858709168651e45368a5f003e287453786552e595c067fa82b6adff3a0470f56e190961ee2b6acc911f495abe257933a9b2b0c746ca56a3811a021c1b1933aad07335400a4eaf912a3abc468566d9ece10da936c515056e1e3cb08926d19aa1adc00a56658faa4332b2dc48317a149b615b85150d6e49b2ad1ca91177549b63c796112b06568c3b6801324da3652ad1c78f2c22006cad156118b46169c3b355a3a8ba554a99dd71d08710c6e18d83170ed1145615b8ff50a293af615f87f10f99145615b8a230a2a1c2c383955902ba322c587863f256e024429e95a2961f057475e8c8a8a2b0adc3c78dcf056e1e3c28a836114462c3c99d95829f473e9431c4d2580d63e8a28ac2b70f1e349441595270ece18fc28a90609a4b288c58782b70f1e560c0dc815b267618fc1b1808709b63492ad1c68d0596063c97555858b421674725517f857610da75ed17f1d794cee97e933aab07554c0428cbb0ed155e644e87af10963bf2587c2b70f1e288cb7f95591b9e2c3c731c36129852c3e51196ff056e1e3c587876d1cc655e426d80c50c7e20b40aa87690d1a0c5c2bd857310d51db602080430ed9398e31a863902b6554c26d8042961f5bfc73188211f222c3c0aa8d22aaf3288c95b82b70f1e1db43b3882d22ea0b2c0ad92fd1f4a10d2abbc017002a55faaacc7090e1655faa29cbb3067e2f22a09d4131811398eb7f8f63221e005c00a804328a6398aaa9c76d22ea1d9aa93c5a10b3a1d9aa4dc63f02ba10a4a4d8882a8272fe4984c6031715218ea098bf090ab245490d42b781f204a635094690d4217cc2f889151116223c42f8b5b0f2a1e6cadc863f056e549caaf81290dca16e442a886325ee4c2444155278d4217c45ad863f122a290cb9c92f72be253762dc86e4a98b1bcc3d854bd92063f02a59c28725d60d840445017867e405aa4dc7030e0a022a6cac3631b2951366eb944d17dd52161548328a89b568c612538b912a23546de8f70a5cf23cca80524d89063fe26d1c8f31b4545266038bf70c062e22579c89515e542be19d82e905e610c2775c8f31dd53f564da80a49b7f22546df43bb867e0eea7e9cab509813e5e19f83b722f13d8e776815b2dfe43240434eed811a023cb854e45845e0e2207cc0f91c232424708888a9bab4ff4600472795c62c945b08c768ce32b6c58e8b5918ed1476a62801e86cb04341f4973d20d503e607c94690d1e0d94ab1851d0ce21c9a64fcc41118e3a0c7e14727a99e549ca7f8fc315462a847408d37198e327c3938c32993f53fc7e18aa31d022c1c2fd946f172a2f0c1df8d38960f596c5ed48c7ad062f92338cd2b06c914761b29563299e03e4a34868f07c634ac28e952d0ce23c4c7cf8c9f040e22443b988c72b0e549a463caa31542240c69b8a0d25ce2c1a338c3e31e09147669583a786a65374a50436581f251a4359868f0a3a4b8c6ea966f121e0e9c78983650ce219cc64896a30b7a)) (q (ReplayFast.packedGroup 6 0x5e065d88bc70906387abb1c89d113e30428bfc36122fd46de8db85f2adab5b54baac08f037636842f856d5a6fe04542f3801b0cfe13fab61c79b2c1f243c44556058bd2519405d801b2ba317ccb3085f4aa930e341b38c2d1882359cae88c3f0f025524a4a8886aba30cfc6168c4113720edc229836d042a38ac5d255978a2e13fa3fdc8c50ff63c8aabbc22f00dd526e285850d18ad3e2e611860b1f15190e8f78c151842190c603548d918623042318f22a8871bec4fd4f3f88a63cfa9fcc05f27f122363c9888c8aa3549c2a853dd897e13041979506a76b220427050e78d7a17c223cc32f08f2439a1b4ca4125d2083c3fb8d370dda3a647178c9906d2116c4fd893d20ee289a9d2c60918454e1627c8b2a827303c41f793b502714bfe19d8315063210c2718c5bf182d004e2f9810b002535c6536927f056d29b61f38a6d07da0fc46b84a6d87da2ef460483e717a60cfc1f88b8b182e16fcacb8c2314da31049ba84531c0a26d497f89b29ae32ef45e9833f1716302400f8be7087a38144da8c671c6203ec6b895b0a5ff34641f38bd307e20ed44458873177a0cfc6048b8b01ae23b4acb8c2312223104229864d22f14ade60485e311222cdca7d528b9f8636f4a9f524f88a6120c75082df25162a6a8b9ce8105bd42ee5f18ad517711fd638087f50e7e08bc11393710ada01ba826c48325fe553a0cbc199032e0e527f1c2b30f6d3e2e9638b8a824b30240928c2c9ea35d8c602463787822e1a005c00b0c6e493a58dc7f1163621a26abc22f0e75233e32091728d4b1e348fd4169832a05a485d400b8c6e355c31b88cf00161a947c595770025371633495b91a4308ac66d4d0fa4d62f2a62fc7dd0fbe24f2570c49d11cd2b063d4841094cf089c39d4a4b93f637141c948cf80161a9431b86bb9f160c9c47146b5907e238a31bc90d001514f637f948c804720c4879400b801623b47f1400b8d6a008c005972b056d07c64dc80a4835756ac31b40238d6a1aec0f880230a7a002c56088390a96351462f8d2102a64adc34681ab26d514f6b02853d2eaa5b0c35a95d103e114f6baa96052d86307c0058c050d7630f432a802317c61ad45e78d4b153647b44999229170d036e82680da83e3008c35a946903e2008c52593850a7a023c4674a4b8d6a008c0f8851928d107c6b02800b180a307c35a81f12eaa5814b618c1f0016301435d8c3d0caa008c5f18a4b1a1e042c5c395e51a95292eb02802317c60d1c35a8c1f0016301435d8c3d0caa226c6a5844308ee2a3c4e484130276287a35dc6b514961ad465c96052eaa1ad4b6195771981151ea218ae080475814baa93dd14ce151c55680228a8f299c9ee86bb105e151c7a84a67a7ba5814baa93a5004620e42a58d451582335c0aa815d0856583c53353a5ac0a002c60293dd2eaa1ad42f88c29293630c45fa877727491aeeb0297550d6a002c35d96c2a7bb5814baa86b5120a4f72a4dc5190a2e5b0c96dc15b25b5322e400886a8a8f1ad4a4d96cb0a8e322a820c6ff2081583e7c88c7099175d5435a800b0116322c95b82cb2c1e5b5497555d1894a5742bbfc2531b992c1e5838c1aaaef06e40da8a1f1a1d004e00995768d77056c35d801d25b55dee0fd8262aef3091414057738292105a070c0e11f895dbe3858af4ae230bac16553ddae224f72041c35301055db612c947c81070424041576997c211dc5e6522fa45e2f22bb1cbf509da30a2baac6b500165d5415b883f194d5d56b02800b1a055cb66008bc317fe5a163ba954eacd72f5c2fe8bda9bbb1bfc6ee564ba10a2ed2b24cbdb08ee2f1ab02c00b192d57ee66d822b00dd55fe3838793106d518e1da9463202554be3f9910d2eae1cfaa69c4550ce1527660d877b17d9523e935948597e251263c08c24a74b307c5fa8c3d2ea213b4a4e8c36a60318045ea52cda0de2e52953c32b290948762b88a7ca1bb306447d8c2aa1834f044434a1f943e18fa12dc4a304b60d741d94d05967a341459c5087866e43027cbc8ab17b93cf602f93a49c2330ac6c28c329a43023c2a592cc961f53cc6228bb8945f128ca334a1f8b3a136c96d4a1b844e4a9a3dac6ff11051ece3d987b4914b30e43768c2a81131c24385808890c32abc5d04023a43a5b0a005c6b50016008c4768a1e80471ad4005802310462434471402380461ad443094688d734c0431a86390a8a053c7c8960480472184708802300161ad452588232de21ae4a0c806d0fe23af42de886b11020bcc178833911d638f450d46b99072152c66b86b890bf592420b459590fa104a0afd26b0ef61df438087eb23f62e4a041c3e10759002e4308e110d6a002c4768f3d2b8e198c42f400b8b2a1ad400586630c6a348448680830b723c34517883102be1b822cac6b5001634840ad86630c6a243404185bb0b721544b35849f2a5d020e33194d280171ad443094691c222c3c4528861186230dc5fa86b50b96184401190dd0c824edc33580830b2a30a4ba8877700160d54843888280172f3c61e889718621bcc5948ae717723bd47718a9529e6240c4dc833f1f2e0db496c8fcb015e002a86ec86110bd2c3e43086b528d22c3c1aa888321ba19ac9db86b510c2384401180830b2a421e96b8c492abd2c3e35a886128d2384486e866b276e190435a88610046020c5878c450b2a3e648438a952687) (q (ReplayFast.packedGroup 6 0x166e6198bbb17122f4424189d915463e9c6e98ad90876305461c87f50b3504f6715813c94df46dc2f447f5953a1adc7b1459b8222166c8ca82c525d6519408a91b68b37168caaf413d8f3603ca088c5f10bea1adc3598b4723ea146c143409398662e245e88c41174609140498bbb07e6044444889c50ee61e546a48bf718560114a56409398662f445d1824518422e240e683c1299e04f4049859b0e0236a494093850fe9166e6198c4118721bcc2cd40939866533c615973101260d548c78fb12f6629bc0748c9fa5be17a209ecc41090621dca6d94ff22ae0e4c1aa8e811b523ec44ec8a6f098210ec09e409397461de45e88245193e231c34789c50be232a404957b3a566463c09e8a6eaab333bcaac491f9882533c5e88bbb067e53fc48f56f397123fd4aacd53b184151fe9ba94db276e1c1c4108ebca73b0d4c9ce50d5adba435417a403f8216041cb41803e9bc71d9ca3f95589bbf378c18d882d1bbd4d5e2f781bb2aa5418e23a96f2a08b0fbc09c80ef2449061e1f783531d4641ac0d781869faf1bfc7eb90448edb313428b82590f1a1bfc91c976d20c61db41ae8df726ae52ea342c577071256ac2f08684aac73f0c806956329fd5ec636e86e50312075abd7c53310221eba69dcd3b110d397e02f818f0e1a397abd4c05f031e1c3439f8e5f8aee135c72f806eaf3313e42f5805f0e7d5c9e5a8800b16d95ac644c8bd300162f12aefc5e70bd213ec34447f5964e3edc97e8fdd09f21fd489355d38d6e17c2a3ac1391eb2312496385770d11512e27f92df8aee179a173d1f728e9010e7fa878f00860b9c68e8c22a1ab16f4036833a85cf010c1738f1521a90b9e89483ef00863c545c5413d86aa006407482e70bd2179c8e68577011301a43444043a2520fb41f1979d112a0fbc1da94791fea442c3c78043011204f456b8b1916aa30645e38b9916fe2fb460584832f3201143c28a95151e2a6c69b890313263a046898933289636d46af868f0d3a17cc07d90a9073221ec1208e3318aa4f7422b8c74827b1e3c885947922520f8c1f6979d008602241f7813d16871c1c97e413d94e62d0c5be8b75027a2e125a1cb43242b18245e04b4394e62d0c72dc60917d52d0e6e98aa11a6e3a643048bf294e72e043048bee943b517490a413d8fae39b2044c355112a4bf4a618709027a02245508d37116610ec1738b431d322872173d7271cb504f697e870906aa530c53992df01d25c9cb584089a5fa0d54a61889509061c2446a88d30d1e2034aef808901d25c9cb5882e6808744a41f683e3112a0fbc1da94791fea442c3c797a90c2204f402195d32f5b2ddc3048bd4808751e4885878f115e3f7c3ea8c810e0e20849608042aba723344fa8895153634dc49995d32f5a42a45ba57ad919a27d4884413d98322f6c09e8b7eaf53233489483e313ea22541f783b528f23fd4bd4919b17b62f1c69b9098af535ea45be8b772f571a4c98557a98c125a245ea57a7855e1042bd2cc410d263052bd1cc8110424d843e5408b88ea3aea044c70b010e022404593bca8f31e3c6cd9478af3f3fcc62054798f1e3464bcf52df86aa220ca3c82e721564b7abd0cd131ba55e7e320979d0f1e29d494085e701d2530c7ee579daf3a1e3c504976680871e3c64087071f722c9c021413d978e0d1c1e091e32f324c2cb118a950b223a049308f7f02795e763c78ff514125e6ebb88bfcaf33466c4578e990faa30743838821221e1da4bbd87ccacdb0d54487929b08c2230c63295ab2c4f060cb3652bfa57e2f4285ac437086206d458949f5a16a27d4b13579797ba2f9c5f28be11c5e5e564798be49ff33fe45e84fd19fa23102b7fcc0d182a1f5c60853af97ee13b461551fb89062f12885cd2f23f6089c866878f0dfe336c1ab95ab108a5bbc88551fb8f1e366c9d785170dfe1e3c82091fb2dfd5e3e595806eaf0b27d48054de38636378ab7fc6ff1fae4102a87c09106754ebe3c786ff164e1db297dc443116947ee631884523f548b635586dca3ab46dc6d0808f26fd455ea7f918f29b5385e19f843d1c2d3a3e90191d5086534b66da84832dfe2a8a281c89525c6140c34785f301f63a3ca9f86410bce41fc0648d2d2f1a43de5e38693178934b6bc28d2d24593a3e54a90f71535140e44a85030192179c320928a923f31046108b8917a22eec5f2978d212903ce07985e70bd215dc27f801b09aa401c08a81bb0be103ce48f868f0be217cc05d946501e6135403584fe923f222c4768891076a5b0c97d891f188230845c48bd117760734241950f0981247ebca89b9152a26d468996c311220ed444588ed25f6247c8ab8c22923f222c476826d2f1e22549d7889523be36d46378ee315862d045ba8bc70fc2196448f8e8eaf2b5b0c44883b501925e3ca87979506dd5e3e5d58b730c122ec297dc0c913b227544dc8d1321165e3c5dd92fb174d5e3ebc79795867e5e4e5e08b752f2318245e3578f819227644dc836f2a1f114ca87508b977a2f4c9688c408a074b8ca7f850313b25e344dc8ba721162efa281d4ff1f862a8c4dc922d2bb6140a916d2e3245a106abc6c9d51a2627647408fc31cea5d7287bce8112665e1270bd0f71c2d5e0ebc18bc6af0b4b8cbc2578b850e12babc4c1bb26fd5e1e91e962711a55e16bc0975d2f072e9c5ba9095177d5b56b0296d5236d) (ReplayFast.packedGroup 6 0x36e463c57d386aa10da657ccaf14894e061a3920920153d3e3e685a10fa133de41a8cf6885f0d542178c9b270110be1aa82c5050e10c424c8327168e5f4c1c4842f070915be3e687d30ade153a217c09106aa463c44185f504663d3c386842f00da153c80457d386aa0a1c05e8fb1231e3f729c0c3552fa60e0c1c28f67086210dc0da938100295f4e1aa83e32faa3d9c163838911061c347ee961b017a10ccbe984ab00295f4e04797d3095d5f5621884372f8606d45a380152fa71af42f95381817a05fc0b086b329424e0280bd0171b695f4647188e51e525f3e0de8014a623114c98857cda5660df464f57cb8aee17a2572c49915c95f26076818f0bcd4ade9ec890f0cfe4a6a7f9c641256e3fcabe3c08f012212b2be2c90314262784671836b0bbd5f0e21b8431036a12babe0caa31ba55e8e250849f00293ad647886931d694abe33782b681cf039c7ee4dd9986a2f4c5d28eff17cd15e637f8dd90e7615e495749ed858e27b2b14c81b091e234a9a3d3610f9d424e37a9092a32b24349a3421d843a4654b145785987a30fcb118be2abff1c2428b95278be21aa49abc5f526ae17c2a84c8730dfe43643c4972100de4d747d6542ba6f650aa9e4c73b0e7208bc27d806ea6bb03c433c85e6a16f42dcaff51bfa79200527a7c2f90465251eb08955290e7251c5c391bf1809022e383856f26c2022a432c69317f921765f6869317f121666168c190d26303236bd25b15b515d6a2e87712b9e02120c8d00d11a1022e3dd87668083423c3c888210082022c0c887ef0b7621aa0c8cc3f2f820104489808b2f7e2f4c62087910e0e3d0c36b87d50fd61fc461681910aea2a546b3954f0f022fe20c8c791237a022c3838f4304a61b5c7c8885910421d9c0c8943a83a35e1482793048323074412981908db3053c31e46d7904221ac36c86d50b72005435c87072f45022e432885b01161b5c19b879110421c1c3e59527002a1f060d685f28117208438387910ed20ce44108707011601bc19b82530f9615b40c8d1250dbd022e19c879110421c1c035819101161f2a0c8c3370f221c1c3b540418f221c1c020833703221dae6e78014832320843c8870703221da22bac6412b724dd445742c98fde16ec433419180820cdc19c879104a6208438381910f96219c2b4808a83233e4442e81d1224a1b92020c79110425f0461f88690aea21bc2dc97c3002a01043f888210e0e1f4c045d35d190101063c8882110de16e443487d51f221fac61687ed2f8600545fc87f12f7e2f4c38387c105921da40e88781188208ec1298b6700820534aa783c314fe29f45208d3718ce022c7058c0926f6039ca84819126ea3d3a164c8210f2221a43e08f9110de16e43ea87eb185a1fb462097c3002a2fe43c087f12f7e2f4c383801d05920534aa783c314fe29f45208d37136e319c3b5823b01161c7427184e18a2e1382045c87310f631644588393177a10ec045476baf7e2f4c1e1876b09aa1804604937b0bd60324078908aaf871c1c7a157c1af8249c29aed35d26c15f064768707187e20843c88b1b2ad63c8c81457bf84b21e448de57bd980a1934609482b905a20aabddd1250bf120ae4158014a37b1c1c8de57b9987a3abc61f522d87c241aa505d22d1a4e1aac33c8113141551ee4868d270d561b840d6947aaf6f243435588e8af6b07cc13157b384763772b98c5bf25b15c4e2bb818f0d1140be107800500420db40ba902eae0b0f7cab08f251b2d51b64ef8a8e8edb5db43b68259189a32ec0dc83af0a2e51b2b79c6bf0d7a0052744c03700723a24582431391a20c4c46a51c3802a1abc8e151b1842a19dc63f85e30192138c8d856e98c062dd2b69c5771b91581e5cf83e71799568e2528014aabf231433e90ceaa630d9c21e836d2a625b4ca7b53f3972e2abc6064edb92221fb4814867b0cfa199c4618f2305e60bb4a328825104e005476d87d10a9e006c00e93f311060e846985531add22ffa76dc9110fda40a433d867d0cce230c79182f305da51944128821104e54c400a870f0e1a4bdcb0e870d0e1e3f748c58edb03a657c40d69358aa632444424888aa8cb1f3c642886d09be16e42a74f979d0227843758f96a74f3bbc913c8e50b4e239a0d5c90f03551a1e04884ae85df178c2f385790d0d06ae23088c505de06ac005866d003d0bbe23088c3118a15eca32835500320bbc867806f23fa02f49d342ef80d206348e641ab88c2230c462857b28ca0d5491382ef1e4a01bc0d5818d03ea4732a32c35508c2230c4628cf9100e20240c195ab044e581a147ca09030e3a4c1478deaa7d71a4c8b746bb8d561aea9c2c7832b1d4bae32d87dd1cdd4b7e1e382450101424643d8343068a2484848894910361d3a538c8a314e11fee3fd948ca52318ac2ae88aea3eb0f3c16f519585d20a828abc7f91191025647d80948ed71e443b547fb992a1fea82dc8d320b64a22888c34127d53d8e2df89b2923f19dc81447f589060edc19f8f3e802b0054a98459b8ffa320a09ec3ed2251024e888813d2de6024a09ecd2b027a30845c481cd17a20f046208483299e2da45758bbb123e0cfc1fe879511220fcc13696f31866166c74095a31c3e091c12480fb0be61a3c3fa8c392a72536cb828fcf0de642a422784511552295c49984c50666269c4d48999252231d23fad1b72e25)))) (q (q (ReplayFast.packedGroup 6 0x5dc24dfc19d121e370a0cec5cb2cde243c0ce903325c2243c0ce90330a0a583c3c78a3d137e180c5be4a3d8c062e0a4dfd60f0f36243c0ce9033137e278e3018b70937f345c2e5890f033a40cca09889f2652180c8888b77253e17ec5bf419dacde583c3b9879b0f1e141473e8d351a2e243c0ce8adf176a30945908bcb173a30d4b4d833f09da26fc10a889f0d3a58d47cb926d087a27344da89730826319c377814514790676b37960f0ee61e6c3c785051cfa34d43478d17121e06745d9945317362f2442c8c2d0772091494f889f09065b347cb8bdd111e309c4e6843d27020fcc81484110dd219f41549387109220940e98ed6833b583c3c78d170a0a1e6cb3784ed033a2e3c5d38bd321ee227c94f91112c690676375960f1a2e1e6cba5819d177a2e3444f8693090609145d89381253e2ea20ced60f0f365d2c37584ed0f1e345c3b9966f121e0cfc9ca8abb16722e9444f869b0d26120c43f89e31732271c4e7929f072658d4447843d033a3b6cb49850b0a6a25429cac33f2e96091472c923f2d3939f66068b97178a303c60b8baf067e0914a984d178a0a583c3c7879b0ee659bc487887d272a22fc718946f2aa25fc4bf98d171cfa16fc5e2824527fa370ca039531877e396491f53fd9cfa16fc28293952fd539f668b960f0f1e14149ca97f32fe259bcaa888bf0f361dcc5e18bfb28de38c443e96f71cfa39645fe93ef280d39f65e197c12ded345e2829395121e345c6ba94069a2f14149ca890f206650d4b0797f12cde55443cd946f10fa21e43b983d1042a4ff46718d171cf94ff6b07879b0a0a4e54a37890f206650d41e8878f2fe65fc4b379551117e38c443e887910ea1dcc5678b4d16222fec2e2976717fa4a7c5eb888f2a6211f46ff8edb137626d460193fd18f632a44e492a50fb242fc818955690cb21945fd57f3981e16fc60057f197d616fc5f45551981a16fc5ff546f972e16fc5ca543596f616fc5be5395a5a6243cb37960f0f1e40cc6ba9605256e223c996d1b707423cd44418f1f25ad4b4e969966f121e370c4478d350d1e17cc2f881270bce17a433f9146a5a7243cb07878f2cde4fecb6a51b197e2306c3048b82a0b351bc6044d358a0a583c3c7879b0ee659bc48788bf1a6a2ecc5cd8bc9181a309461682452d9a227c241924b184e3a0481487ed1546230c6e988d9031e30644068f230cf639de17682f328c934d6487966f2c1e1dcc3cd878f117e36e42828d3515be2ed45908c0f17962e7461a889f042a120c4df8bdf24da26ec4da8c7b13922b44a1a8143028a319c51ec483279a387c447892307e6258451e49bfac1e1e3c94f92b7137e306a69ac8bf20b24cb4375890f2cde583c3cd878f1b724b4c9ca8b8f17a655449718bbf1a6a10f473b91b117855546b07879b253e4adc5e385fb2e194e56b07879b25a61e3c45f966f272a376495b81252d394e5619f88bf0a0a583c3cd8773121e120c70f8c7901f62e5c44f97f1253e223c5c88edb173e55445518e79272a17d2bf8c5052c1e1e6c5cb889f173223e40019017172216fc95b8b94a65b243cb37960f0f361e3c6dc8b8d174e3bfc5d4929f256e4cb45d850598dd6583c3c788bf0a0a1e6c3b9890f138a3a046548aa320b22ef45d78ba72cf6374c4c397f1176141664e08a410dd6243cb37960f0ee61e6c3c788bf1b725fcc82c8b8f25c6085495b8ce3178541664e089b71482243cb37960f0f361e3c45f8db925a65fcc5c78aab1be210ec82c57f39d022a8c45f85052c1e1e6c3b9890f1cb22e5c5d28483113e374c46c880f17322e7cbf8cedb111d39664e28ca91a92270452086eb048a4d8c10a94ad0a3e35726dccbef17562e4c5e08bf117f20cfc10a83b9048a120c91f8db913821f544db8e5911855fb65fd88a72fd95fbe5f78bab17aa2e4c8888bf0afdb2ffc5eb8b95180244445d64505ac1e1e3c4878505056d369e79a86771b4e31fa95bc90f256e3cd269acba7171e2f1c69a8bd2afd72fac5be860317f5501e5d785bf175940962b890249aa7354ca0380232b45462e23e8bd8818f031c7ee4087a316021a87cd2e3178e2efc47c90f8a237446c5d956d397ce0d045de53ffa7fe2f844538c109c6338c46045551891a55427cbd2e313723e5c9364aab974e2f245558b8eac335b4c4604317864a0c5c43449f78b120acc4d089f700fe1a74b0c57e9913234dc4f388b30c4e10ec09d8434afcf2e7c3eb8b9aab870d5cae14f17a3a246b478b80149cf739ec522453d8a2e14f2b01c01d0e0a580a954d2a90c4954d627b806e820b0414a9a8882a85f0bc419d40bba85e006c05d96632c393b3637f8eccafcb0cec43557e3905e0052be0ce812f815f7e07597deafc33c8c6fe57df87c20e12342c68511911fa653187e881cb03947ee57dd9012355a6f9cdf31c451ac635786b0adef2e545e194e32ded5f6e485888aaaef55dc1c155c386aa0d649b884d71fb9415e38087eb20ad52ce9ec917a8d631ac400a4201a9660a1c10095c2a89f0fc48944f4584b21e447a29411289e4632a30c79128093e8e1f2946086c730b41b183672fb10d8e1b38c2d1172463c6d483631f463f72becc701231e36a483a836309f23f72bebd75320e91b9e42488470dce06c436e4825904a209c00a57d5835e06b41d94687811e1a1a273c91d09ce31d26dcc33f1be2) (ReplayFast.packedGroup 6 0x2b3493488d2ae7b19042f2573390365c6a63bd49f1c9231dab8dc48511a554b6005952cae1f0d14068837090eb21d443c887d01815bde35888e6a6cb4d945f3819d17ca23fcbed8bdaa6cb5e540ce9364adeb263412656d5888a1c7c38e820f09cd5a8e384870b2c3559beb37806ea2ab4554395569d868e248448e894909125e9ab49c9b91c095a2663f867701da449c403942b2cdf089407154478376511a0a5c14b018d59b62f3912701c558a6478973298db009463653dd87ae4f72945c38d2f193ece7d9928a81ef0d7c07b5173876e45caac9c8a92b2535a619f8d689b4723346d1545ba2da516ab05c8f12d1151fe8b6960a9cb31e1472c4f8b9f1630fa70bc3b71c2d51ce47e973c91b70e3446d5463914258a2988c3cd2621506e37997aea7d751fcac252fb91364bea916c8f927d53116a318c449ba30d746e84fdd82ae5a8a102c357040939c61a997de8917002c2454ae586b62b92419c353245905864198e7081d303a47ee415182a23f720a5c14b1fb9055e0ab8fdc81bf037c7ee40e381c63f720aec15d1fb902fe05f8fdc8187030c7ee40bd817a3f72053c0a71fb9006e00d8160803300640b04115803204527dbcb7b16fa482c5c440e186a648b40868e93094a128ca0d947328623edc13280e11fb959a6024829cacb757346d45641acb63102b1ac2a5174d400e80185f0ac575bccb08d70f0029583e61081cd1711470e8d684a5238556c623b93ca840b089c10255a19216239c472883b0d612c9e5938fb11fb952bea578c00ab274c14b2c47a78f4e46447ee49e393c62f52591cb2305323f720a9c1531fb95616b7a8fb317c9550e110962aaa63178472293b68ba321e443a88af0ba21c72a94c881075e07fc95c4105820a4ae207bc10d07d237acaa1818701ed53766f586db8db6370aa37c0ef2b41517608691b69d6b191c75a5425867e1bac1dc8779214d3f1e12283b90ef23f1a9fec9ab1d153ab61df8eaca2e745cc9255027877e0cfc8135219a4320dd2636c6270c4a05ac2668c6ca7ab2a8446a5395821a0fa41ad8deb2729433e4628681219d4f4e03c807b10394e561d68137026a0cb407681d8a04f08549ad4fd5867e08544d98fd49d830cfc10a90269d5b114c19f8ec0820f041ca1246db87de4b1c82286db1d5936266c4836ca6b70b7c2298f80a4ff373caeb851726ad3f5e77187f50aeb19048684365803a145c7eb435f87d2428462785190aea06f41af888106c915d6591927e86bf313c28c90a1037a0d9465d835d06be15d2996d583247258441d49430a4ff51742f78df6a22b445460d401f8f362454449801f07e20fb493f5115a22a308a93fd13d2d1e198c86b50f99c5634acb0250c7813e3a469c48e3e9a33198c3508e511a3241fa564c82b0edd28363c983e71591106eb208b75079a2e9a152c48317790a8e00f927f07ce04f4a278793001603cc350866320fd007e15b944f003d08de0858e90803f002c00f82b7265a37d44fa8793033a0124151832b046e0ed467794cf2b6254a45068a9b12664a2420d42a380920a8c99682b71bea1e4c1528cef076a002c00f89f525c606746bd94cf2b6254a4506915121f10a8e005801f056e4cb46fa89f525c61e4c0ce90c6846f002c00f82b7265a37d44fa92e30f26067411b82a3218f08ec67794cf2b6254a45068a9515363a044999783218e106a11bc339056e4cb43c98237050a1c2c9ad884f112537d63c983e72b0a0124564cac91bea0bc411b4d71801635c2996c13d056d0d66440835706b14ca628b8f94a5a7062c17b838108d535ee6bd800b033a536a6bdc19d121d22361f8888c8d6b239c6bd86b509420052487cfd9121e30e294ec437050e0b2a404d3d51e4a202494e52b7864609a2927c82323731aac4714f97867e3b6e1e5924e9daf5d9cbcd4e7d84725d0cac94db9a28a0fcc6994d359a6a5c6c5b94d35879a0f5c5c64d17a372345c0eb94dc9a2f0624a6e4cb78a02165c04797b0943b1af465b492b963e54f2487c8a3182920e641c883b002922fe3cc8e5100920a9a282c693013d0d661a9835914390f4629993d2833b0f444878d75117e243c1e89033033a345c282960f0f1e1e6cb37892b111e4cb4b0249e396ee18245ed46e397222e943718b9892575fb45eb48bf921e0f44819819d253e4adcbba43d1a5a624ac1e8819d2c1e1e6c3b9966f121e2ffc5f48b95178622fc6e18c09175a3964b86492b833a583c3c792d318010f46495960f0f1e243c1e8819d27f63002495c3d1121e4fec1e881ab033a345c282960f0f3659bc5ff8bfb172a2f0c5bd8bd729c61bac1e288a7270222fc82c43d1833a345c282960f0f1e1e6c3b989e312564adc5f48bfb172a30045e18b7b175a53dca7186eb07a2011419f827f132227ec45f889f282524ae0ce960f0f1e59bc49596d5180124ae97189e3033a345c282960f0f361dcc3758d3517d22fec5ca8b7b175a2f5ca7b94e307a20114453892a9a6b583c3c7966f2da9278e0ce960f0f1e59bcb6a8bfe937f278c5c9453b88ee4e020cec8bf0b9626fcbb8960f0f3606745c989bf16f20f5c2828beb17f2227c3c78bf12cde2fbc3758d17121e4a7c5ea96692fde35d429d8bc0937f583c282819d17d62fe444f878f2cde1e6c68b890f137e59b48198db8937f370cbf7419d833a4fbc4df8a3d8b96)) (q (ReplayFast.packedGroup 6 0x22a4ba88c25022e2d6456d8b1d184e21644db8edd076a0fc41f48af707de548cbf3944d2b42514c50a836f25ce32c410480c91fa2002cb7f955120ee317c2f485e702ce15dc8a3868928b31aac2f84edd90b222a4ba88c25184e5ed415b96ff2aa229c419e8edd2f8234aca294eddaf6a04347158deb25723a8c09a81852c023aaa42cc8a92ea23b745508a4d11525d446128c272f6a0adca2c8855243623b44848fd110b2027aa2ccc2511525d44613944d1c6e5f7a76eca4d13823094789811707e20fa457b83ef289a5164ad0880d281e3b7492557c191525d44be097df9fa25f6e484888eaf8322a4ba892e70ee62242bdad1291152223c44888ed121224543b9879b1fa254046f5813900065ebe9ca828eaf5b145c797c5191e5d5e9e3019718a8870d24a214947a8f222a44a38e512ea1251ea3c81072cf2145c28c87d50be61804303971918321ab441580152d060cdc07188690da2179a083c5f50be2042c0838946807f145c28c803eaf37504428b916cae5f5cbc60c5795af1a309c3f18726af1b1f7c3eb8670ae5f1f5c60e571998061f5c5ff567997e61f5c5f7553daa7a59e45d183d9077e0f2cba88ff92cb22eeab3cd7e72a7a0f641df83cb2ea23fe4ad096599bd6580209cc0ef206604e448a9224ac03370c48a8186aa7b54f4bf383d728f15686b8c8bb2aa7b2e8c1eb8b88a8f32e143eb8b8091d31ac447443179bba0c5cbda53f9a7f206cc00c53f9acbe06cc00d53e99bba3f7a9cec0af20a13b1e28b958c9b3f367c40c8ec6923f244c48f539b877a0cfc24a536f9032342a7bbc33f077a116c7bb8d3aa6cb120c8fa52d58d3a121c46a4a0d88a6482a4f1cdcf26ad258e1038d8886bb1e4c62e90d306ba0d4c0248a0c851f258c1478ff513c51e9e38387a692c70a3c1af828f12c63cc64768d2e92c70a3ca278b9112c62ea45df8f31158e2d14584819d17ca54bc7568f9717ba2f9c91dc78b1a39258e1478ff5051e2f6c4b1819d00862f9283fcfb901d13cc61478ff520fe2efc5ed819d17ca191c5ec800b17ce3cc45eb828f28f22ea43208ac7168a2c242f380c90fe941fe5ed819d17ca191c5ec828f28f21e3c7988bd70c82179c2f1835f20fe571413091bd2cf1447626b85e29edb07cc1184f318b963cc4361819d2cb13cc61478ff517b53cbea0b81132d0533d663c887b14890a3e67a8db1051d33d6798828f19ea36c63ca8cee99eb0a3c3ca8cf511220fa44f14d19a82e46da67ac28f0f2a347467a8d19175236c448a94dd13c536c66a8828e9a3306745f28bdf19ea2e445df824517ce2efc5638b45161227d48b94cf5851e1e6467a96c311162f944768d1d0a062f9a67ad715051d2d7e9ce8fc5256212ee38180e8851f0a3c25d8b5f1212003a5afc4bb051e2424b97921b24e512ee14784bb17b6242e4858aed8d56349c91d85f0897712ec5c8828f00162f645ee819d12122f94a9786472f5a40cc6e18bbf1d5a2ea24c7d0cf27f24d9a25dc8ed09762efc4b18bdb1aea3cbc819828f0d56581450585f10b72368225dc4bb17b6258e0ce88ff17c912ee1c6828f11da3cbc44783b517222f745ef819d17ca2f5425d94dd17524b8c68a8e5914f231e43eb84752b422f8225dc28f1e5e2f7c5c888ed111e0ed45ee877916ee2f540228bdf048a0e3447686ab1a4e17c490080fb0a0e36849cd85e9131e258c06482810976048a147c19d2a5e2f945ef8be717ba2b1c5a28b0915da2f645af9795051e24546ba9033001e2f54a268ba925aa2ddc69a8b91239254b4b648a9515460b7c3f08ee31daa121c24293e8851f0a3c6c68b90851f2f945ed8be70d265e545ee87792d9233d414789e299eb09b45f28bdb0c8e2f74a978b4516122ea496a8d152a7a54b41e58d89152a2a3c3f0887d068a0d0c4dc929713be31b41ba4b5f833a2f9cbca8bdd033a2f945f38f2f17be140c5c8877916bd140e0ce8e2b1a561e6c20d8cef0a052d7e5df8aed17b22f7c5f38bdd048a2d7c34786930be217cc5ed850701f624546c1888f14a60ed44e389f507312d7e5ef8bbf048a0674a978be717ba2d7c07d85f50a0e360c6548aa51f852d7e0ce952f17be2efc1228be713ea3f0c1df94c895db3cbc5ee819d17ca2f9c5ef8b5f177e33d45c88779048a51a434786b30d6e1a849b78bdb11e253045f08aed2c260af49db4cf5833a2f945f38e2b1a561e6c20d93651a32140a5afcd8d1e5e2f740ce8be517be2f9c3758b910ef244745f08e9f0fae2d7c2f184e30e3a36c451f8d130a0e3db42f88bdb0d1e23c404f4b5f8fae1bac320866317b623c45af8eb3152a1a3c73c8cf50be14476797911d0e1a1534b0992af276e3f9415e88252b8a45c288ed19128fe505c2f986b30a013cbe7978b7717ae180c5ea4f2f856e44745f38bd717b216fc5ee96011e5e2f7c3758ac7168a2c240ce891517ca370cae48ba8ac032efc8198e2b122a03da88ecbd517ae2f745ef860316ee06745f289091a3a223c3cd83b507de0fa45c88ba91a2a4b8c88e552dac02316243ac20f10ea47724e9d52f13a64ffea9693feaa5f2f94ac2800b163d274e4e98be7120e39da4e9c9130fda274c8064e7780161fb441190290cfa3c8c33d8e772abd3d4e380952f1ea645eabc1c591060e2512bbad28107115dc674990a104aa4492ba1c60516ed4bae98d92eb1c1e) (q (ReplayFast.packedGroup 6 0x13b438d9719142a43e42f489bb2fce03246a48ce70a3e3f1a7c1c4530ec6147442c8777115206147fc8f1312e6085471597e687435cbc2fd9718830b14740c2945d07412bde8da8c4e8743061428e94790c125cbc48a84d925ae46dc44783a11105136603585bb0aee47c20ecc5f109aa32da0c2c4d91c5642841f4810d1bd604dc09a81b1030a34cc0ec44d989b21474a3c96052f4d13666ba8d2b122a37acb97818727bd080e28e87d500160adc7ef972f040613647c1851d21f222a457b97af2c093e7e1f483e32c0937064488d9b07d2581226cc51d056e080c2f193b705a21f547ef8f9f2e5e22a40058fd111e61d8c6bd8dcb0eb649346e08fcf15b2234c54a8b2516c2206ca8842038faa147415b8fdf2e5e22a40058fd111e61d8c6bd8f9f0142372c3ad800d11220ed41018ff9249a370456c88d313b22c945b0881b25ea58a2101c51d056e1f540068891236e3f7c454800b1b1a366c1d083a515ee0a3c52184d925ae505c692820308613f7eb4b8cee9f3f2a8c6e0851d2e5e3e7ca2e93de9f3f147415b8aa31b825cbc5508d371af6178c32089392b423e0e7cf93de9b83147415b800b1b82007c0794dc19152002c7e8924d1ff239e474087630a3a3c4cbf3953d048a4d8c67d839881e71e6c6958e2b01e5351e48a9032949745dc43349dd8fbe027c56c91d91c7d251e3298f828ec71474b2c43bb867e351c1dd451d91521d8cba8878f128e20a47e8851d11e233bcb97451d915214747fc894710523f4440687632ea235ec24188d313ba5684229928d19ba5f9ca27947893bb22a43b180432ea1251e45487632ea235ec28e8ff9128e3f4452588ed122a5cbc6e096ff0c8e374c5508d37127227726e0c8a90ec65d443c78a4b0a3a370444888ed0546010c1f94dc191521d8cba88a4b122a5cbc4a38fd10a3a49344768ff90f1e35eca2788912fce0fbcad08af7251a0a3c6e988d52dfe1a3c99485f11cc6057450f4a4b91521d8c697975093bb010cad0494791521d8cba8878f0faa002c48496ff10ce251cb9786b5051e5394ad0902d1b822774a3c46b592121ad42cc97d093bb0ed4454851d2b623fe24a3c8a90ec63fd4ba84763915214747fc95512e5e251c7e8882927d21d8c23b95512e5e22a44a38fd110524fa43b184430a3a3fe41a3800b2dfe243c47e83c313ba27644eb8e811ace34dc4e5954f1fbe104c3b9861b14952776b9793e90ec623f41e189dd0ee6221c53e8c6724f638ea9f4c90d1ad33ca435888e293bb24343ea886910ce0cac2dc8fff2fa21d8a4a3c8fd115214747fc83c3112a49346b4839d128d05ce22b88fd19a62bcc554817313b935a66b48aa31ace251eb3c88fd115214747fc954f0ee60f0c3c0860d237651e4bf38107007e251a6fbc333098935a628e924d11523fe444a88fd1b6a357caa8972f07861d6c6fb97950d3a2ad40d296ff1ad25684b3c86010c1a5c64a8294789bef14744548ff9112a23f46da868f05fe37dcb3c51edaa0a5bfa6fbd5512e5e37dcbaf80149bef1834a3c86ad23d91d8e5f087d717b91d6e3f087dd184d14763ad96790faa22a49f487631fa25edcb97851d1a63181cba84763afb6145c8b693e92f5a044c1d982592fce37dc3b196792f2e0d7c69894790c125cbabcbd16d02260eb41da88cd11525d448dd8a7f1a6e1834a3c88332b42114c23e8fdd2f2d5eb69f497db0a2e45b4b3c88a92f591d8e9f497db0a2e45b4b3c88a90ec65eb687f83b32f5a04343c787658eca51e23b1c1130ec623c4698972e8ec75f6c28b916d27d2044c1d987632fd6270c69895a12e5e5394521828eafd75f6c28b916d27d2044c1d982592fce0eb41da88952cf222a4ba891bb14fa344c46a868f22e14fa6bed851927d200540de9170a7d35f6c23a88a905fe098425184991fa252fcbf597ef11521e449f4878f2ea14fa6454953d2fce23cc3ad9679237629fc53e8a89073a34dc689893327d2357c45685651fa65e52bf7d7ad0be55faebed88a909463f4447994bf0932098423a851722da59e434785ef075e0ed4bf7972f1fea5d4446a8aa31ace221c8dd860d0ee65faabf7d6791152181cba889c3051e5394ad043a99c96505c1d487090ee15fb635486ad00295f067259329282e5f02befc79104b21dbabedc75b1c9659e445485f5021a505ca3c93290f1e1d9630697508eb71d9428b916d0eb51d9641597df2e5e1ab408985f68eb722a44148fd12fb65d44477882b02262034b3c875b0eca0ebc1d983b508ea334c5518d67110e46ec30697eb8f02251c5cd57df91525f6caa89750afb720ac08989c32b4234c4b9794e5051e0d6c24d83b30eca17d2be0c76f04c25eeabdac82b010a1dbaa24d26b289155463039678a9cb539468e9550a9cb5394bf3834108920ff49ff88a92a7a23fcbda96ff0c8e362410a878f2cf221649ef57b5a9ca0d9c36188a900162bdab2ccc250fae30baaa8c8a929ca0d9c3618af6a80b501428154e5acf238ac9efc60928f13b7648480028a3b1e3c48493df10525cac69f8867094a166428e4af7ae5e53947e84859910a2d6456d8b1d11523c4c57b8ff910b21e6c1f8921b2f6a242415b95511fa2572450495a095ef22a41f497b52e320adcb7f864d1dba2bdca918d2b2cb13b761f497da95ef22a47e8940f11e644fc7574859afce22a46128ff9048a) (ReplayFast.packedGroup 6 0x52bc4c33f13653dce7b991b6aed30fb47d5572f833a3102b8cc1f9018d5ad60748384ad572204385870901d25dba088c507022159e62f38af70bd1596609d80c6aaf755ec91641198232515ab14c7090e1603a2b08d3b301c604c26cccc531cdd0c161f18779060924461ad8fb11221281ea838a0708ea3664ac04b5d96422d7456f8bcb2d36409a488ca43232256040ae8ae50c7a484400a95191df51fee48887faaaff17c42fa86ad28e10d963c58364a07f1e2c81f46b98f261c1cabf88211b9e571435c8014ab4320843e6555189d21c8282dc713110a3fc43ba80411869328665082870c7218f42cf80149943056c650432f87960cbc242881720b546ae96a894524d246aaa9ecc431d1d353ea82822f1a9e17a41c284f9250154161c395050715548606e80052d69541eb558a070a8a1fbc335863d04ba0572772d0750e7a1ce40f988451dc954164409799250111a623494bf9e4a119ca5f4469aa0a201c07884690bd61cdc27c9774aa0b54142f144bb8e0a12eaa82c4fb2dbd52fe3408f25100e08bca5f838911024a04a72c4f90e7d52fe792822f0d02201c2f094e48d0b20241aa94bf1e4a19b445d822f0d0a0e24a72c73f255612eaa5fc7fd1b2d51e640697b2a8b329d4ae653df91c6239424f96f299571a3c65553898d62584293ad27517722dcc3068baaa4eb0fcc8949275175a4b965b98603175549d65d38b8d2e960fcc5da82452c0a46dc448888f01f6214c48a8909001a2ec45de9635175e4936a648dd2a41f2d4c733961ca3db17c42fa86ad236b4dfca3884ff0bd145c6959842ea2b3178c8ea85e6a2ab3744bb84129921604a49ba50f3867e2254241915118b143ae38395d6a0c7194c49e4fe390621ac2657cbd118662e8c3758caf1dfd238619388e09fa751c42804fcf91c643cc3584f8389461294bf14f7b89aa41d270cc2450a752c0e21d97c292cb4554735492f8e0e290a182c353123629345508e3720c62b620eccbc9179a1b9c5ba8d7b00ee24bc581830503b25e445e0494b9b9611be5508a4d218d07665c781d911e62f4c68e8ff5122a216469386ab240217c42809471153a06b423741d99fea2f2c48a83b50dda2dd45828ac3168222a45e080451c32372c4b28a4d1542431c5e9800b10b2349c3558bc5051e480495f80fb0be2076498285012d1a17a454b947109d6032452d894b0326048ca0d95069c33090c19782811322372e5208d370e3a22bc2718ea4860b2c0c1da892f0dce2dd45828ac316822f345e48d7b00ee09b43cd83ed174e0c14673ccef178d0c1622986ed11fe07341618c59152a2a5c54d8903137247dc52d89330e3a472c1078fa71d16131c4d389a9060a266448c96d5099a38647f14b038dce2dd45e0888f122a5e42497cbc90dce2dd45e0877717963fd4bc8475b952a240c4dc8723125e0dd2373c75b17922f3437681171af601dc5e08ce707e20fbc5c78b030f0a37fc8fc84532a5a0a3c54a88ed11fe23cc45b8d2f178e5484445864127d23d5c37397e299cf1d6c5e08bc91af601dc8948bcb0eee223c4768e2b29ba2e3ca968ba68eb70fa481991291122242448a879b1bd604e43ad903311da4e5499a475b87d222443b9903311da35ec03b8c59152a39e43ad8c27184a30b48ce8e3e8eb740cc4768d7b07d222443b9952d272a1b8a28ec4c7065621b203bc0772cf1084e2438f7a8407115c32c8d3a830b1ab48b840778a3a22a40c2975111fa51246738fd10c025c6403b8ce92a9e084c7fc407791520614ba886012e321834a3c86072e5e339ca5f8fd111fa372c53e8d670406344c0388077090e47d446a95a10d3a47b2101c76311520614ba888fd19ce52fc7e88a7d1a265ccc28e94491e262a14654936f2c4a29fc69b875b2f2a013422b88b30ca61964b7f972f09a21a84bb590a10405339e673972f1a631aac48690eb0be1339e45481851a612bde2bb92d68ecb1d44188874c8e37121c7e943a187c2483a109c8a9030a5d4428e83db079e51e4ad090a115ee3122101c8a90eca06164548d7b04065bfc0c28ff9074251e41e082132b42114c19f871b0b7e5c648da92731f0624247e8471b91523fe4ad0833f08a651e46bd851d1e260eec4f09719152a46d493a8ee2842722a40c28ff9074251e41e082032dfe35ec3b18d2b2fce1c6c8da8ce710fa084c22b8f831fa221641478eff08ee05048ac4f8391523fe4479924d22a222ca673c8a9030a0e8438d91b51ff21d8cbf3824528f20f046bd851d1e263f3c673845703923e0c42c8fd111e649348ecd2e5116546d628e90f98c823f7e2f385e323aa46dcbc485f084270e84a3c97e7008a1474a2688a9030a3fe41e082032dfe1d8c789887d0b8a171c1098fd110b20a3c23b8ac52796141ca2c972e842722a47fc87632fce091428e875b25ce48fc3eb89c5164a2d846a4821304fd3f3e45481851ff21d8cbf38245074251e41e082032dfe35ec28e8f130eb6339c61387e31f0621647e888f300c6493440d88190e4e1a7407f94c91b693e0e6bd828f2ed24e02673c51d289a5f9c45481851ff2080cb7f87631e26372c3eb8b1d16b24b9c7e88859051e48bc77f8443068e2b14740938920bd21664848f57143a58aa38dc3a12f4e51e21d0c71b2b4234ac6e194dd122a0e8238dc7630a3a21643bb88a9030a3fe47898f8309c6))))))) (q (q (q (q (q (ReplayFast.packedGroup 6 0x242c5aa50bd8dd6340630d89fa91f74a1c27f4575936e34021aec8fb1a19035e00f8b4d136e34dc44d844906820f3c703857506dd007e00f8b650c022d2200fc01f16aa17ec5a4401f9a6e007c4858ea116d9007e4db86550c9a2d545a890bd16ca007c06b8b3506ba36c45ac435d936e21545578b38803f172c15b807500e601c40288099009a013c224834106de0dcc1da92ab166a2cdc33882151672007c3c9835d2c9a2d044768e16a55711241a08e0486bb1c1c1ae50bd8c9a2d4432a8b55136e11241a08605166a42f42e993eaa17b42f41a084490c9a181459a8b510caa2d544db92ab01a24fae1b783bd230e2d02955c89b068227ec69b972711de3a740398071009a272c955896d133a05240f7961ea557226c1a089fb009e26dc4c18e1303cb1c5c0f250bd9a6e1934b9388ef1d3a01cc038804d139626dc44d844906820f4c23e836f0e5653b406885d3029227ec4b7899f03dd423eb9e8e069f57194c69d468b80da01a434545ed86a63a4c2f6906a9ef339cc4574dc58e5a4f5a339c00b024a1e6c3398d7099234edc9109203100f2d1c2f9468d8016362c09246738016041433981250cc603ca339c00b1b1a04921c5c22906a60e1c7d880e8820b002c082838b2e2a04921c5c00b211e198c082800b230e5552135c4431a7504160058bd31ef230d413581051882199c3368c910ce642f495588072e5e0adc117822b11021c0c61f8bbd174a5d5c19f95bd2b7611d40ae920284d7002c8bb8fab024904167bc800b07161c140828125056e4edc3358663117208ac19c8049054209ac04883250b7a322a082c00b1ef230d40828c3f11fa1a34443877b17f11a3653f868d2b724edca0f468d9a6e1904454800b07161c04a6d88b3087652a461f888100da01a49f5868d29f208bca9887408717002c7bc94d1187e37145de97210715534600581251a420ada9f5c00b2a39371600588a91ef2114c9f58c09056e30fca4a85fd184619a40058f79186a2f4c6e28cdb174a081c3be8f26a7d7002c7bc8c3517a619bc3318d2119b6533c5fc8125174a081c61f877f1e4d3de60058bd3020a190437f96c7187e5344611956b0f125cbc6208f79177a17f419f8453181219bc9f5896319b55346005866318125b1ca688c3ead8f002c09286ff0f3234846b84f79801630fcb638c230dfe1e24b9093b71ef152a600594a8ad8f1bfcadc8669045e5ecaa8ec6631812534600589f2a9531f543f594db115d34869db866f1a41507e00594d09f571e648bb4807a17a201c3a0438bab724edca544105801604145de8379076a0e2c7d58c3e8717002c082965086f304945d283d3187d04161da800b2a3a507c1c5822f045a32440928ba5187e0f1c1ee96c72e925e645e98b8b00be0de42bb87390dfe04121c5d48b0716017c956551d8016547461f9769024954760c6800b110a5ebc113822f045a01bc5d2857b0aee0f74b638b8b2a3a1ce2bd7c18d076a5ebc1c188812f67364c95657af8016017c95687030e0a07e4bd3c3db17155e661da800b2e924acc02f939329164ab2ba4c3b5070a0e2c1a9822d17a60f1c5d250bd8016199c3368c2318125d2437f80f921795d5e005956aae935d5cb97c00b0cda30243338c232e92049485e56c78f1245dab22c79122ed55268f080c6aa3b1c0c0fc4f55a97e3d52a5ac6f122030d344d950cfa2024f448675101a2022302a2ed3752f3e22cc62046d9831e062c36c854d018d504e08683b304c2061400a53d781c617a29d2c01d0e1e5e624eec7dd13b94c2617b818b00dd4b7641387cd057252d290cd6c71036121496e4d998fc2366427751b5a6ea288cac24dbd9b7a4d3a8acc6db0005052e99e814a9fe7039c2f34f11842a0f2c2298ee32a5a362454a87e3068a0d0c4dc9219252d3b3ea6780429c635f3421749738bce178c07687f927ad147e0778d4e824b37ac09289731c62302436d851f1d470d7ca2e8ea321422cac76746db833a533a28fd72f1bd625cc7188c090db60494add851f1bd625cc7188c090db62ef45fc8f110dfe0d94aeb4f73819206c40984f1188a622a45e98c2d2a921e3c54a8a751c5e43ac61d451f9bd625cc7188c090db62ef45d28bd317f230d43bf8f11185a0854375851e9e2304944548deb12e638c460486db2b762e9461a8245177a0ee47b98f110c823fcc8a6c5e30bce3f1e09391b69ee735ec9ba87eb0e02596cb2292ac9e230cfc8308ee301922a542f48e811ee538c65fc81252a3925ce5fc8b8b024a4e9225cc5f10bea06ec8da4125974a2fe40ce8915188204947fa8c350efe25cc6ba8bd329ba09145c58045078a04a46d8888f26ba30b43758a3f23da141c8a691591d862b141be8641149a294c147842f1a6e265c03b82811b9612e445b4a3f8b765e9a4b9cba5177a04946778795185a08540ce8c411fea30d448a8bf9111e0ed44b98b8b2c0a01142718f111aba09145248bd31a3e2bec26c828f25ae290a4b9c1251fea30d46778795185a1bac5d2821517f21dfc0ce8c41122a40cc5e9851f88a650944b98991149a3f1c28f8ec2824b24546979309177a0adc718819d26ea30d448a8ba51b6230b40929413042a1bac6ae8a3f20665e26bc48bd2a613302448a8bf91b864c22bd6c0e30bcd25e64bc81ceaf4f19d48f857998f9a1f442d0854eaf2f10c424d97958932) (ReplayFast.packedGroup 6 0x249c7078a6114521bd44fd861b2162067c13691048deb0b8c38b87a90fc9174e0f780271a6e3a7444d844911661594171801f1c1e3d9466688a906820d9c67589fb2c4242c4956419f83de34dc74e82e3113611244598565003e009c4a089a1127a260c493896f13960d0410d8e2f2c8e02dc0a48079033e52a2247c7eb091d15d686183d591360d0400f81ef004e34dc22488b31d3a15940f289fb05c61b0c4db836f0ba6289c1ea857516210b660f78d3711de3a74171889b089222cc2b28027003e272c4db834126d211f41e994ed06de430c92b91330ba60b621eac1ef1a6e3a74171889b089222cc2b28027003e39ac83141ef9eca3334a4a81ee85b3186c5134271857200520f7c9b7068211241b980251df2007c4e58d3711363a74459856502ee07bc389827105b2249c92b896f12b21bd41ea89fb0f52104420b819f015647740a446f5803e34dc44d844911663a742b289b706820dcc01281ef0e2605dc16c925704e23d9466689cb187e50fc5e789fb091a1bd2a1fcf65199a30fc00f8d37113611244598e9d0aca26dc1a08373004a07bc389817705b2495c1388ef9076a11f41e5965517421db461851339a6e3a744e5889b068227ec23e86f58f521caa16cc9b71c2634dc6668341139644ec7b2847d187d09c64db834108920dcc69b889b116605dc3208e9d01923be4666801f1396174c05786f505b244ec20b819f0c3605244b6895704e11bd605785d302ee19042b280c9004a249c4ac827181ba0f5489941ef936e0d0422483731a6e226c4598177004a3be40f785d3015e09c409080dc84e334dc44d844911663a742b28f65003e272c1a0895312b225a449391df05b244ec61684170922186c0a441ef936e0d0422483731a6e226c45981771d3a15940128ef9199a007c4fd81ef07aa03345948c29220e50fa0f7c89b068227ec69b8e9d00ee1e7c4db844906e622cc0bb8565004a3be47b28ccd003e272c1b3827118522c7461692572bce0b6489d90132f7e105c61280ab0dee1bd4491892512de25644d081ef23bb482c06e42719a6e226c22488b302ee3a742b28025003e272c1a091df23ba249c4a0896f12b22684a9096470c9a09c2956c6c3144d123e38092ac84e334dc44d9319089222cc74e89cb0682174c06889fb0292067c13841ef891e12440f7977284e31caca76827103dd39ae69b889b089222cc3298e9d0aca007c4e583411cd65112a54d1890e5551160f289fa99d7007c69b889b08923a74459865319d6317a2bacd370892226c2ba88b299d7159400f89cb113611241a08ceb1cd627ea2bac6410ae933ae44d86fb0fbe33aaa0fc8fd165150165ff864d18193d966b88f65105e349c47093aaa7e718345be53eb80ee22da62bcb2915ce315a8aec8fd18253d966b8890d2371321e3808c869ae3333445495c71ae133ae4e58feb0f5233aa735c61b20ee0784b0f4d71801634dc44d84491166333480283cf001634dc44d8449116626dc1a0836f019222a48ae864299d740c420b4ccd9a6e226c7358939199a33ac69b8449113639ac45b80771ae223b4485889318322af44458f1718361e6c5e39425173139ae1a08449136e224c6b888ed0c82179c7b2888e9ae333344498ceb139634dc44d84491d3a22cc03b86411a010796171944503c93406484882311ca11d439582a90e5a178a666cd0101ae34dc22488a9024a33348a2945c999b04944768ccc9127340406b8d37089235c40928c171812482c476879b14da224a6b8cd0119d6272c69b889b089222a44858643116e39ac3ea807711da36ec41188e508ea06f439582a90f9a1f3c386859f002a153c2b493ec9a03035c00581251a021e4c6b880d70016049468087930ce626dc22483412179340667580d70ce60ff415b96810bc533ae4db8d371136112445483410f2a222c44888ed076a3a744598ceb06de1f54320820701921cec37f85e7056e24543214a2b840e2852138c0790291035e4e58d3711360d044798c6f08fa3a843ea872b29da0aa406b871300ee09c47db8a2b18020adc3758d0117f528ae1a08d371d4231bc3ea89cb08fa1cac15480d70e2601dc4798271136e2abca76816d0aca44ec466801f06ce0ff4515861127d62aec51386c30dc54fae69b83411d4219044db84490f3642f644885e71ecb0ed47b24a2b9a6e3a8463787d5139611f439582a901ae1c4c03b8fb729da28ac38989b711360d041b383fd27e642f49364a2b91e60ff43cd88cd280909c64db8d3708920d042e582711c0a482c51582b71f6f1c1cad04a2b936e34dc22488a927e6302c42a8fb681af34dc75089cb08fa53b40b68c6f0aca1f541a088f32276007c4db84491152035c67e8ceb06de25041038a610fca1e7c03b90cd1456172c2e982b72caa52ba515cd3718de0d044e5847d11e644ec7508565003e53b40b689b701ae33f44a08a610fca33ac39587a9130a078410d826d00ba28ac882cd371d42272c23e94ed02da31bc2b288f311360d0400389fb0d86186c32f40d7876a0f2c06b8f051735035e1da8d8a803f34dc06b8b65003e2db4b93890b220a2d5200fc01f169a035c5b28099136e34dc4798c6f1d421f5432093eb1672179c0648e171b1a2d029f5c47d11e601d4039807100a20264026804f08922abc1e58b5919d6081c82b90cd0e4e452c85652ab96da)) (q (ReplayFast.packedGroup 6 0xf7413e833d040e08c45b4845311fa35ccb5f42318dea09b413e81f704620bdc11a8789110241d439b9619191223b44898003168a290ca2c42358dea2cf413e804f00ea0144039804d00e20be4393826d0ce235fc5b480c103ee08d237ac6f510be09f41a98b4106aa2d141ee809b0132355c73584771ada131237ac6f5166a341e74e8b648deb06747b28e1087bb09f41ee8b65076a44a21eec3d3078e2cf41a98b4084fb09f45b4804f00a201c40398075009a1ed43388ec516ca1e0c37a820704da0f7459e83d31a0e23b473e43dd8f6a3b145b286f5040e39ac027805100e201cc03a804d0ce21e0c1ec8d0684fb013c028807100e601d402687b50ce23b145b287830dea081c17c87270136025c6bf92e9167a29244cb90fb04fa0f1c1ee823b14762d02762c2f9009e0144038807300ea01343da8727033a2da4bc68d2f033a2da417c8d7b11da010c8318b3c8deb013c03a805100e6013403882f90e4e1bd459e909716ca3b145b48d7f21ae2d626bfc3d3042a1e0c9c28d7f21f5435e866909716ca2d243068b350c02181c5a6816d16a93b1637a8b3d212e2d94060c3d3009e01d40288073009a01c417c8e690ce208543c18d0721f62644060929f12022d52060c04f00ea0144039804d00e21c9c3768a410e42138c4db8b4527fe0d0406083711d8a2d3284bd097218706745b4509785f235ec37a8b3d009e01d40288073009a01c43938efb20c7114c1e5839f1ef723fc47992aa873f0e7cb5f4efb80ea01cc0388051009a1f54bc686ff0f161cea37ac6f516ca3bec7b2c19d1fea2da447f8b549df71bd45b2819d1c21217e5b283ef22511bd61ec885f1692180430686f49d4f2cd474ec60d1691217e42f8e6b91fa2da44808b1ba7de2d5242fcd57071212f621d8d6d2d7d0be658d84bd05f22d941ec885f16b21fac86682071a0e355e3c38b489a0f341c443485f81360be45b283d9012e1e0c42f8b1b097a355c0304e1180862da24edc8992e4d0be658d8b6905f2010c25ecb6911fa23fc5b28ff516a90be617c84bd20a62d6225ecb3d10422c6c5b4885f237a08ec70884531a92276c04d809907965afc25e88ed11e611d44728b6c9c430f4c47791c69c23085404d809704fa1e145a442f98e0e09b45458e1104720be4ad04e178fd63eda708c26d1516217c4c487371f6d341e68390fa96372c6c5ac870710be1fcc39c8e112fba570c3da4e1184da217c58d8b590e0e1fcc8868a8b2b412c6e42f826d033a2d943c18b1b11da0f6442f809b012e221c6abca851a920a04675c23b23792c6e38388210fda29b63e6886916360c5419d4a61a2622d5242fc85f0f1e0f645b2485f90be1e3c5b2497d85da3c8a42fc97d150a352442f4a3b9d262cd24bec04f00a201c40398075009a1e2433891c711da2d243008607169a2d5455e891f16da23bc5b4485f8f121dcc136809b012e3414140823b19364a043b8c7070a2e1dc42f894470be91bd65a680ef16691a367bd937c8ce73104a9c8e108cbf4ea406345d38e02355a2d6c01f07a64682279c0e90bcd122e6118125212d0f5685f823f1b06163c27943799812049451d4363a76e122a16cc2bf086d07be0f786530ca225020f7c8b3115e115c3f08940824b07bc8a2812483df07bc092879b14da22420f7c1250f36394416c81ef177a0d8c33985e321ae179a1b1c125171636345e9833f033a310422983cd184607340f78c3b29b61b6c1368aef16622db460b979f07aa0de4a2e91d91b12034c54c8a9b08fe120449984c71c4217a419983d109c6269c4d4894518ea16b43ee897c83df049436d819d18821e6c611826d15de2cc40f78c1726ea5e7c2e98b8b05b20de40e68bbd019a0f346c68453127247645e98a8f153627d423f833f126636242638e2106660d8c4d389ab041e441c83b97888ba738ac09243d581920de60ce979f26ea049436d8c4105b22ef46c6906117a50b66695812483df049436d8c230ce6179c06481ef17ce584c2a2854d05b22e2c0e683d506f22ef21eac1251b1a385c5e9437987da1a3216cc19d1eb25b14071846d1f2201bc19c93c683df04940f78e2b171507be33989110bce2f4c09283c1022e032433986db033a31046118d2b231e2ef4621958108a618f4845854d136e575c4eb92ef1df507964d78332833f136c42284d51d4d05b66c988012ca5007e666836711523d940b68c3f033e588436189b708920d041bc836f03de2e9410490b926d22cc4013801f1a6e226ca4a8e9d116615940bb892724ae28a467585d30cbe1be4acd419f9eca33340b68c3f06ce09b416c819f292a59441ea419f85b209b47b28ccd02da30fc0f78027003e272c69b889b089222a41a083fd184653341ae8e9d11660b8c2b2892703ca25bc4fd86f5033e00140f0885e945b138c2f24575945a2e2a16ccf65199a52547b2816d199a30fc4db8d37113611241b388b32ca2430a0b6ca6102da34dc44d8449199a3d94a4a88b3136e0d9ca0a9013000e0b642ba4a6182da34dc44d8449199a3d94a4a88b3136e09b453083cf2185298669b8ccd1eca525474e889b089222cc2b281ef004e007c1a081e513f611f437acd371136112445981ef13961caca7681e10c36067a0b6cd37199a3d94a4a8e9d11361124459856503de0b8c013801f13960d04594847d0e5653b40f0816d1282) (ReplayFast.packedGroup 6 0x24e474486410caa2c446e091272d96346228ac515033a2cb228ac5150e7b242459845158a2a16d648a8b188a2b1d0c28a8b15056e3d6457c85b511123c122dac039006e00ec4488d9b076a2c142418399138a3a0465489d91ad6447c5928ee7051d145601c80370f2a22446cd83b5160a120c92643ed87da5da458043ed833a2cb44848b310e860f7458882b7162a19340ce8b2d112a00dc775971516090f760ce8b2d112a1e6401b88912e2a0ed45828e89067e3bac4e084530c8226dc85e4235879e2c020a6d4ad15f90276382870327ad026e1a4972881330d4c12c943d07be50dc8c696a30709025e58f88a7182901d616382bf02ae05342a1806e80e7023404797972f8501c60ce8c1280a31cf426a8cd8809b5bcc4e8403d807a2d948618097167200f45b2805107da2cf41f38b41067e0fc459a83b5009a114c11a89d913ae26e469b836f1c0a03245a685e70c8222cc75089da80a300f45b280971b162ce2026c03d16ca430c01e8f7b16c900f65a485b5007a2da447e804c807b01344808b55007a19dc63f947b11ee2db2027c70b27ad01365a483dd009a44c45aa8b490b6a00f45a0804f090611dc5b68b450d5614544e8404f807a2d0404e80971672026c04c84c513b227547408d13009e03ec7688395167a0cf4060404f9a4e17cc5308b6c809b2d2403a807300e20144026804f215a1dec404913116aa00f45a0848308ee2db451d8b449637235446b88771f0d298634786a111aa227c5a84a4fa97e17ac27d84f9241a5dd251dc90d27d23ca44179388932b12ec2f5485f89761cf2404c03d16820274aa78d632dc51bd60a8806e897b5084076942a807b3a9c530809d012e2ce4086918716a20614850868f0d561aa45b6801511ee227cb768475007a5b8a1eec60d166909f644e88d484631e5c5af409d813a298209cc6410af63b2457940c181de4b141149420813b0ed404b8b3907b60f0c1e78b351682455459e409782722d941ec827d00e201cc0278075009a014406090ad02722d943be809b012e026404e8b6911de33a45428a891a9224cc140823b048a2d04118880d101e2d84b5f84c5046a10ec2218475167a2d141a98ebb1ffa0eccb2f839f8e1a4bf2118c07100e6013c03a804d00a20304856809b012e04e45b2877d04fa02745b48ce9150a35241408245168222544778e950d1e428459a81391a0d027604e8b3d04622c6a17cc77d110d08c613e807100e6013c03a804d00a20304856813916ca1df447a899504fa04e45b288f5013a2cf40388073009e01d40268051018242b43be84bd00e201cc0278075009a014406090ad0136025c09c8b650efa0a041228b4106a643ec103838307c25b9a04ec07100e6013c03a804d00a20304856813916ca1df41368099013a0d9c17c8a85150e2a246a48a39126643ec6828231040e1ff45a0839f11da244c5aa96bf0876232432086cd0c161a3c8508b34873f09f409c8b6504da0e7c5aa9415168a2024b68439f82722d9474e8b350ffa030408694a70e7e42848e08c4e85f304e45b2827d00e201cc0278075009a014406090ad0efa23dc443427d82722d9417c8b3d07b22db413e8b69120a01c4039804f00ea013402880c1215a1df41cf888712022d546a9929f16822d141188d6f1dfd0e7e17c8b3d02722d941ec8b6d04fa2da4482807100e6013c03a804d00a20304856877d04da2a145448d491266341411887fd168232246a9843b16aa2404b5f42f982722d945b6827d16d224149f793fb2da109f609c8b6511fa04e45b2807100e6013c03a804d00a20304856877d04fa0f64443427d82722d941ec827d167a2a244998a851a922db40388073009e01d40268051018242b409c8b650efa026c04b8099050208ec1228b4106a6131423a83ab07c22cd49d5860b16a909f6544893302722d941e98234827304e4861423588a65afa118c07100e6013c03a804d00a20304856809b012e0ee4bbc4139818209b404d80991ef608c459e8235076a0f5c1df8b35168237ac09c8b4d056e2d4413e920b153624cc2618475106509f61df8b4107ae2cd41da80c104da10ec71c85ed04f307cc749423584622cf47bd80c104da08d4b5f96e30876110c23a8b4504f22d04241885916d909e61aa8e39149e07cc1328091063a5e5a11ac231167a3dec0388073009e01d40268051018242b404d809713b227544c98d13046a1dcc3bc8b591a3a2db413e8d9b040e2d04122827884fb01c4039804f00ea013402880c1215a415c3938d9b1b8e2d0211ac99312ce2cf40388073009e01d40268051018242b404d8097013243ec1408207047609145a0835307c633c41c380fb0192048c51d42319ef601c4039804f00ea013402880c1215a09b41b383cb08a65afc4ec8993046219c43bc8d04846308c45b0845307963decb5f89d9132601c4039804f00ea013402880c1215a415c10390fb0efe2d22118c45307963decb5f89d9132601c4039804f00ea013402880c1215a026c04b889720c61f54bc6879516921dfc87d8281040e091439d954d1681030603a807300e20144026804f05f21c9c13e833d07ba1bd459e80c116ca35ec0ce8b691e62114c83196bf1df627641038f8081831bd459e83dd009e01d40288073009a01c417c8727046a08c406090cd16d21f5444b845311fa0e7a118c6f5167a))) (q (q (ReplayFast.packedGroup 6 0x2c741cd8909166223b40a68b1d00762c840218b01112a1e3c01c8035295a54b44c8876301ae2084383828f2652575a1e3c895122a2c64476814d163a00ec5908039006a00dc32386931d4234b454a8b051326518457e94ad07371e14586414d873616d40a6803b16420d7c57c860916190e6e01d9055164105361e38b15160a0e6c1da803b16421e2c0a68b0107ba2cc47448e811546222c48a8dd316310f7601d923b16410f1e01d8b21221600ec590878b0dfe0674596800b16620e6c1da8b011d122704666828f1106288cae6836107ba1a321cdc03b166e2c820a6c03b22162c8201dc03b07da05343b9888a829b00ec1f6814d0dd6354458e428191ca238ca7e96f2829b00e401a962514a6265c1408b1d073605341cd962514a6271c01d83ed1f3a0ed41f38e88873700ec1f68b0118c600ec580962514a60fb457e839b1aea2c121cdc3ed0076370c57c89c7007200dc1e2839707320d1c147848310b22cc2140c03b07da354211ac0232de500ee1408af9165208d459883ed00760f0c582946b0a2900ee594851505022be4594823516620fb401c803700761aaca358a3b160a2c2423b9317073627145968ca9078d0a06594860b16322ca411a8b3127562ca41f6823516620f6c08b800b162a11d41408b05094a12742518b092de6005465c8b2d2796345c58c428196520a0401b8b2907da08d459883db00720e644e28ca900761aac51d8b0907362cb41e3d2511cee203459286f30ea90e6e01b803907323a044ec89c11a6e507c6a584430c8249dc26042818c162c6211aca610a2a08d4582852910120e6c1f68039006a00ec6a48ca91ad6360c3a98b25163a20343f5886d10ce0cac3cb8afd078e0a02294c235160a00e401a803b0b562c343bd8b351a9227bc6548a070a5235ac6c187510c02138c5928b1d0dd22c443f58c4926f61cfc5808843040e0ef413f8afc966b2c141cdc039006e2714542839b1612553c477929f1659281e3bd8035007627bc294860109c6178c58849db8d5242824e8c3e51ba108d6530874300722c343bd86070c022c6458891872142313c58a81850d1e1aa46d0889f002a140411a8c490bc62cac58086410cee006c59688ef1a7653042248b2515ca2c2211ac10d002a08d44198c44846b021474982348e7b183458645158e7a2c621f6c3ed165220241f68b290a2a2c141e18b348a2b2744596890516822c641f68b290a2a2c044e88b2d140e2c743fe8b3d1612365ca5f89da967b0fb45988b29167a2bf43be8a07163a1454580835311da00ec23e974f1b522c925a0c9d112262cb259ec9d1165a2cf44898b18967b14545808a07163a2cf457c83ed22592cf67e283df1ba207e459cc7031de1281e4e88b2d0a2a2c041f68b2911da00e401d8f19076a0f6c1ec8af915fa45549028b1913b717f458849d18a2a2c041f68b2911da00e401d89d11622276c78c83b507b60f641e18af915fa2c148aa8a0693b722a428a8b0107da2ca458e89db076a0f6c1ec83c315f22bf458280e122aa245a4edc9d11622276c28a8b01163a2ce4582835313a20fb459488a911da245c59e8887150a32a4b1286e911052cf628a8b0106a60fb459487730efa2bf411683df22aa4ac4aae92f904aa44942f94b3987da2ca44048b3587da2ca44768039006e221c5428a7d1952319c9cc962493b70fb4594890d140d27461f68b29115214545808039006e00ec4ed89d1150a29f46548c67166a2c141cb887b10121d4259ac3ed165200ec01c88ed1e322c744e88a85195214545808b3515fa1df4b1286e91de12cd61a9822d258a29865868a2b8c1a2be24edcb29076a0f6c1ec83c315f22bf458291551066428446f89168a2b1454598890d13b5281e2fe8b1893b72c641f6888996521cf63038b0c8a2b0fb459488ed007200ec1e7851516321cf448989db164a35ac6548a851111276e01d803907da2ca447683cf1e322c743808b2d13a229fc00f8a43161127461f68b2911da222644388098ef62c3239ec515163200ec01c83ed165223b41e78f19163a2c1474489c1138a271c4db8ca9151235acaa78b250ee61c043f589130e7628ac5964515807600e41f68b2911da0f3c78c8b1d119a1b0c48b8515160a3a2419f89c1138a3a044db8ca9154635ac6e985fd164a2c54588866d1ea5145646683ed0d8600ec01c8b2911da0f3c78c8b1d0a2a2c4439e879710122c946d4898909f245b2404c3ed165223b401c803b1ad632a4552860b013e44fc57c473d87da2ca41b388ed15fa000c3be8b09110e290c54286e91952589228ac3ed0bfa2ca21f6c51512120fb458e8b31007200d401d88091b06294c4cb89c7295a2a4457e8d8d160914564848b3107da2c74476803900762c0448a8b190a2a203c592873d1b0620263bb8b0c8e7b2cc43a18ca9154a1cf4584916f245a1a3ca348b148e7b0d540ce8b2d112a1d0c8c788830e1a1cf458a86931ba623545828475282e353239ec2b7140e0574074866b2e724eda28ac19d165a22543758743007200ec3aa8a4d19522a9491e88d311a20a3c23a868f0d262c5415b92bb2a0e2c92258cc85058e12c21f6c73d0a2a0fb4476819d165a2254466803900761e546778003051e20246b58b250fd6262482b8a8b0e021f4426b965a90131e546778b1915fa2c041e58b2d0e8629345298d37138e) (ReplayFast.packedGroup 6 0x245468e8092991701a464582f119b53b9637f8ee4a03303bc1f08d4ea01f128cad1423187be08c27ebc16909813ebe07884bb240e01ba7cecda10e711cfe969873e9f2f1df45c94f879b9e20ac99280149f0306ec28d4f7b803a08ca7b7c7030e0a07e2788c35b1e2200527b2c7ff0e813d6610884591e4d3d4e5778adf101e2b8a79fc59910d53cc695982868ac315847534eed85c23a9e0bc8a26943f571450f85f09c0338040ad808d2b8a287cae94e019d4e3bb42a6870d1c024edc15f95e105f648da788c49b26753bee09385e89db74f047bc4ec980ee22ba36cc15b011a480c219933b0db211ca145c13302620a2c1fa4ec7987e30b4a558c349d4f056c75392852b9a2a749014ea79d8e57340de81bb24423a9c7004ec7811e1adc96d4ec5987a38bc6144ea782b610cc901854521921b640374e9dad96596c7ee4a93821a2a4c9d14e87858e3a1a744c15d0c7939f628889b29cd74cf40634e398fbe1f7457e4e278c5a18a459286491279389600a8085063e0812708d4251381383e49089489c071144b9d4dfd9ede300267acce518ce33d26e8c3b705be3a045a44dc792322bf26e0ca4d195234dc552931b25aa35fe4a28afc93df501450341ef93de309204dcfaf14a100d601a809a807b00f40f74c57807a315a6b9c03d24ad35be01a803d26c9277601e89dc9adb00d401e927c9ac700d401e91aa9aaf00f401a8f109a9b00d401e969c87a300f401a83d09a2f00f401a96d49a0f00f401a978298ef00f401a8c7698db00d401e8c6c9a0b00f401a902699e300d401e917299b300f401a935a995f00d401e8f96993b00d401e92ea990b00d401e8fd693ef00d401e89f689cf00f401a84e698ff00f48174c75806a00f4a4d4c5f807a00d48484c55807a00d48fa4c45806a00f490b47f5806a00f43fa4b6d806a00f479f4b69806a00f49ee4b65806a00f476d4369807a00d41b44169806a00f40b44b61807a58f25afc03d18bd2d6601a803d2b352d5601a903696a300f47124b4d807a00d4ae44b49806a00f4b754b45806a00f4af6469f806a1a7a5a0c035007a5be2268c03d006a1342566c035007a2b3259ec03d006a5442015c03d00552cde01e80351c05122601e803509112cd601a803d20610b7e01e803505bd2cc601a9106965b00d401e9268965300f401a93b0964b00d483b4b21806a49e258ec035007a472258cc0352161111601a8444962b00f401a903a944f00f45134b11806a00f480e4925806a2492491c0351245247601a891c961b00f401a905e961300d401e9064924300d44904919806a2462582c035007a31524a4c035007a25224a2c03d006a2512494c035007a24a249fc035007a24fa03fc035007a01fa493c03d124d250601e894080bb00f402e493d807a24f2580c03d18e92bf601e8e0e927700f401a893a95f300f464e4af7901a235a530c7951b264f22515c03d006a2eac5fb8acb17263e5c5e04a07807a00d45d98bc928a62b6c5cd8edb185527be5da8b9d16ba30ca4cbd593115d264601a92c891d35cfc84f8b9a911318045f74857a5d230ac60388a5275e1c82294c5291851210e623826a901320c4bdb476390da4fb419d452998621bac2944753995e30aa294c52918611cf642b83288d1b1a342f146b9904646b48e188e88d1b136427f45b5978e23fc2b7c19d17a114a65f18ba12bba2f3a28acc1b120230c2288d63917c50fb6b178c34878f30fc5f18c3118522f3c375901885af344c633900f1bb10a8e3e9859f0add025e04b952e84af4fe42fa414d83f2478409940d7807a00d44e583470a22395c246904b248e12542c8901d00fe02cc05889a113f6385420c82d7224500ee44a96b0807343d45e3403795ee220a01ac0d71652145412b83c7160a035c5948035165a507c15189c71512553c3c38b0c806b035c59483c7160a0f0c0a68039006e0fb412b80d716520f1c58283c300762c8401c8035006e271c5448529166223dc0308b1d253e39a45848207161a0d1c3c38e268a53053433b8529279e2c22294c14d0cee37f44e089b704ae4fbc3fe8b01155e2c721f6ce89262e38ec580848316122cc423092f284af2bf406b8b2904ae2982151c0d716520f1c58283c3007200dc98b8e3b09062c2451d8b3084af095c580814d01de0fac01d8b210546041c62492c71a9e3b1a12bc0d716520f1c58283c3029a00ec5908e891d02271c5518a890f22095c59888f72a9e041c586803f0c0e1e042f98b19163a1a3c350968926ea36d212bc03b16420fb412b804c87db00ec5908829029a3734a3e87090e16038ca2585e8878f0f1c59880d716520fb458c85290c162be2294c03b16421296850943900990fb61e38b3100762c841eec6ab1a4e5d7ca0e81132e3a00521e3c0d7165223dc1e38afd07b20fb458c8a61030a2bf401d8b21189e0f74086851721fe1bfc8b683b30f124cb21f6c0d711110f760a680d7165200e401a8b1d238e1e0c5428d49213609fc580820728dd0f1e06b8b29161a0f1c6278a2a878f00ec59083c707ba2be41f2979a87bb035c39e8b28878f035c5948b0d021a28aa1cdc6ad1055053658880d7029a2ca2151c03b0f222c820a6c6011619035e01d8b211a5e06740a68b2d11da00ec59080371212010c5988b01112a0f1c58a80d715fa51841518b050d72190477540d7829a)) (q (ReplayFast.packedGroup 6 0x5a0c01f96111b2903e68928ba30f2a33bc6108bf70ea63104619877f227e28244488bbb076a0fa45e8833f2d9a424461c8c150e021fac55680f92d8a08dc96e8014a27f2e243ca9558a24b1e546778c2117ee38aca86508f9f8a4ae21cfc31d2ef505361cf814c918f07cc132475392123c54463880d105e20c400a96f311ce1b4c250828f1a3a1dcc3cd87950ea5231e78a8c3312122fdc4858c21194e287447293df2de6403c18c8bd12dba1e6c3ca8ba3118e30ac72c8bbb1b86543283ac70325f940de38184d70e710d5e1ab930ea03f398c37f878b2fad40363ca9074818b1c1caeb854d206e297c0624f4d93362c12780c18127f1396e06880d91b8d35a698293a1152a18844f04925924a5bd26aad01f201a2f9a68dc5131e9934061758f2496af03245164afb8d023192562c68127ae059633f8f250cda4f640b2917e8ff70f4c10a8d1b238d1d8e4768f352b8d05f6098817d018d12c64a089ae860b114c1ba91f306da0324390887709c6423a153cd07098906ce6b4937480e31c3c25840679cb6019c4858c0b227e2e5c1538c0d033a30540388baf11fe06cc6bd96ff2a5906ce89f8b9700e22ebc1e582a7181a08540ce8c1500ce24244858c0b104636ec4728139051e3ca4be8849d0b322f1417a833f142a1e3c4da8c0f18ce2d5a09cc3cb11fe085457d8d87136a19047ba89c91a0101c6033890900e235d45e2407183660a3c0388c0f033a305403389091216302c89f8b970272370c5be41b390b2019a09cd4d7245101c60ce8c1500ce242c60588ff0085019e033828f024a44fc5cb82a7181a22145698071182a462c09c8baf042a0d041e58cd882731d6c605913f17d62454033828f172e0a9c6068dc31fea303c375813917f64fd45e28ac51fbe141c33a91ec82731d6c60589151b862df43018bea80cf1d6c60587fb024a44fc5cb82a7181a449460a830502722ebc0d9917311e6245472d952d0faa019c24d8499104a00542dc96cf0ec5019e3ad8c0b0ff6449460a82a7181a04944798139175e44fc5cb8e5b2a5a1f5448a917306b606cc69283051aaa0cec780806f057e480ca3293a527f2209c0334f01a24a305409288f3060a44fc5cb82a7181a1d6c60587fb02722ebc48a8e5b2a5a1f540d991731aaa0cec3f087e317d6085456981670302432457282652e2e0fa45be8b1d152a3a843018a269aab0d6c17990af08e634ce0c08ae4836704948928c1502722ebc8b9875b1816396c48a913f172e0a9c6068139175e08541829125182a1fec0928ad311e60f2c2298beb2a5a1f540d984750936126441280150b7221b419584bf13b240cc58e8b7c83670d6c48a8f01086210cc15f82c525fe0cec13283b3036620946aa801486771e3c410886882730c14153913f1a660fbc21781251a660f8c5e282a7227e1d6c605830523f60fbc8928c1511e630345cb843b08ba117c95989151fea3e442dd8c0f23e2018c09c856d101a0cec16287ce9a671d6c6998c0aa2ab24546e1417f86aa0e141c18f672fa601cc07a817f0032006c0fc4305a2aa2ebc6089125182a1d6c605812511e60c147fa8c0ea2ab449415396ff18223054092913f172e303472d958f18f62a5c6374e5ba27e2e5c1538c0d0f0a2faa3fdc1251af64dd43fd900c8eb722143ad807126e91d6e3618125227e22140388c1511e21d6c147800322622fec361913f1cb641145be4e5b824a0a9c606888500e230544788043181e1d6c147913f172e2b4c91896c924320f5cb0586970d32195c32c8d7e82b323c40ac475b824a22140388c1511e20a9c606913117f644fc5cb8e5b175e08541e5845322e6455460896ff0dda1d6c7175173854e303489f8b9715a62f148fd8d04a2ab396c8988bfb06b63ec489f86c3125e290c38793951a32581272dd13117f644fc72d94dd16f90c1689f8b97054e3034407830500c62f1289fd13f1c562df289fce5b228a302a898c5fb17d535469bc88d2854f3544153890902493216b8a8deb1d4603da153cd5111da2b4c466912526ea30541538b9722621e5489f8c8522162ebc8a8835f178945469468cf128f2234a642c79522620a9c5cb9125182a303c5048891175e0fa4642513fa1a647ea898cd51122a44c45be513395164c72898ce5b181532165698bc523f6091467842a791720a9c5fd8d5116fa17fc48a8c0a854f5c5445c8049224a305446693751aa223b46428baf027a0a9a642cb7d178a0f048fd8ad3067e4544642512d893a23942d396d9269a06ec0db91d2a24b22140385123a76a573288fc9491316092a883cd0715f9200e40188caa20b0abc15583d0a07b40f417a50fb9cae39d482550f5a2da505c95c50d7aeaa46da5abc24518f248fc23a8b5702492a7e2218a9e8a3f0fbc28f50459bd64112861c9f115f942f685e84f91f3d42f67cf970b1a3142c633f8f25117a5a8284fc0f121373194464509781de3c9445e903aa12309147415077812220bcbf24401928a1002044c06d01114196116925ea0c70d5ca61505f843e56a282ac353074140ee1f59482a06f20d43e94b3b8122220c59d9238a06314645644e55983e1a3c3498e55182540be28b8b6a9fb703bc1f5822d2a093d967118f9b2a1e16f22c0c4fb1ec9155e7ed85570b0218245808b4083cb01fc0f2502797da1dfc60d4e839ba63a0c91f501d9116) (q (ReplayFast.packedGroup 6 0x242c2ff812506be4bf4ab1435f8b960adc033864d0b7e17fc454814d121646d455089e70c4e4bf41af828e937f1f34998886c8213074c08481368bff172c51e8a5325c231744f780670c9a16fc2ff814d122a003c5298d3f152a284c4dc89bf042a351c9888b789a8f1d4c45485cb029a242c8da87851aad34fe033864d029a242c750812498bb294c97244ed89da2ab63c28fc094a717fc6a3814c93df172cb80814c8bff053448a9273029a24542ff8a3d1152172c48591b5024a3fd490d82b7289a07bc4f780670dd616fc3268453116628ac54a84ed2f8917fe0a6890b024a2e9c5d58a3d17662afc2ff88a90b9646d448a8aad101a294c7fa921b056e2ed457f944d171a5d2c03394072d92486440c864d1c3236641478dc126c6463c28385f10bea1a3c99391e126660b143868f48955b053448a890b024a58d451e88a90b9646d44698aa31cf249cc48a8ff524362ed457f944d2cf517fe51e814d1216049452985ff17662e9c48a8ff524362ed4a2f8063171917fe0a68a53147a01dc45485cb121646d409289151fea486c15b8f131b4651344f780672a5a17fc8f44a539b72053251ecdb10299282619f84832b7d28061338269256e0c947fe4753805200942ef433b91fe352a0a6c75306760532446d5b116e10536446814c932325743488695160a04048e745ff867e2e3a0a6ca01132217fc3a9800b00ce16fc0a68655147a282442c8f20947b2424005806711321ba47898dbb10461a3cb7993df0502239418f8d150faa1f4c45b852b22bd28263a9800b00ce22642df814d0caa278454a8938940328040a649b1921234fa4c8cf150ea523c6a1c96f291272cd44c8488d969e1d4a42bc909225a2b823a9c3650bff172c0a685fb0bfe363407b8b788e2f0d6c4688da9130d0d961b28125029a19542e588a90f2a17ecbb388b9141228aa202c0ab02d6051a1b2c14d024a23c42e5865506ca44c42028d370e2e288c4fa828f056e049447888a9236a2f041a390a9076e5e745d547178bf605322c1c14912d62c121b2c365024a17ec259cdd317810d9609288f10caa2a8469b840506ca019a202c8a90b9646d445982b714465e7468a43658caa0494349930b051e22a42e591b50caa04944788aa11a6e1844459843b0bf6114c2ff8bab16f238ac0bf435f954234dc4598aa307fa1014a0591832b310cb620086cc82ff0fbc0bf414d8b963b5c2e5814d17620cb44848f15243603dc42c828f160e224c4e0432d8b9622a409294cf065a2f1c6c680f6865b05345d891e515ae120c19f83b72dae33c466c90f300561c5c60d8c19029a2ec48f28ad7115228f491d8125299e3214a278bc71732120c8a8414d829a172c3ca8a091dad05368f285cb1152306419682b71836019c8f786eb0b7e0cec09294cf147a0fbc6e18e2b141203dc5cc8847260e2f1c9cb8483077e14ec147817f0876117c03891d90382053219dc5cb1212370c76b432d8b965e7213dc19d012504a629a852d0556371a07cd2d506262c12049c09301f20d7c6f59601025103e61af809301f20d6c0948c5d206503e6049812907d20d7c6f5810d20d6313c85083af065a4c7a04dc2511d0d024e0498c0717ee04a41b2809b1746223448a949081370d943a98bd101f2024c60393af17ee46d4615878501360cfc10a84b30bf6308419d89150f1e46f411d827a867730ac61c88a51362215a13dc0f9185608541dc833f0ea6310404991b5247e27044e28a4113f6352487088a504f61f54195833a896703e461582150126301c43c85bf0e4230545248a231a3e2abc147409b86ca024c04d43c5955a073a1b2c12917a203e40498c07275e2fdc6158c330bf630841af8ba3096645545dd435f97ee024c60385fb18422154094c0932291026ebce8bba81271d4c1af8d950b06026c09480928137160c1af901d0f3603e45fb835f0ea6160c6ca8fdf012619d48f68507122a223cb208c3318561ddc5e886eb171231045d183c5048a442c1b2834717ca38c49b1953914a6026c4e3868f134a0e62885c58317a23654619824506be2e241e28bf71fbe03e461586eb0ea63104049923f0cea27148f68ca90a0e4d8a2c1c583184224540078ba301f230ac6ca93f52b3e2eec1af8c332c0a138c26c8d5d25ae292468f8aaf14862f927b9cd7b29fe4dcc72cc35b122238047d892af276e20948c88f91057e05743e78ae51c23152c00a4d959fea30842c1c35f2a762e22200c583080131365988720955b24fc4bd435f9c560d7c8198aad18ba0d6c6264c5d8ea623b448a94e0989b0d7c1f490a1189e043483585a3075e06f40424aad86be0fa407c835304f303bca37827915e91d6e9bd85e486bf0d7ca6e836597462f4461982450ea6310407c8c2b17762a4472c8bf686bf1e3c5e88ba301f230ac3a988912c820ed41f78bbb2b3e2fdc3c280f918560d7c619833f111623b43a98c4106ca42a46bd94ff06e31c1c93f436581f230ac4db90a5155e1ba493f8be486bf0cfc7088c78833f1bfc62e8d81189a067c8b640f981f20d7c3ca86ff1b9e40749ab851721890d7e07c910b177644946f5879519de30843a98c4106be224436d8d2f17a20ed419f83650eb64dd4bd28dd31d0634b4551823b01f626e46ee882b108a433410383711ee617ca1b2c35f06ca1e5437f8dcf221637ac677823726ae) (ReplayFast.packedGroup 6 0x10ec8f985dc96af232421d91f306ea2d5c39049118796471c53f89b7148208543208adf08a61f8c1b691f306ea0d0c1a28721019205dc62284e30bca30020a4c3cb184a190456f8d21033a306c6198cad0c8e195c32c8c0100ce002c61a8b5d1ee6368c4da89b7137227244eb8a9518b2477c3ea8077124e0974488919112de2f7cb0680a72aae43c40a44da3984a06746198d21195a3004229821507961904649d0d106e926ee3208c9304da0d9c32088ed1b2a30c4a198d3f137649b26cacd21033a351e9498c329a7f23b494d94329377309410a8641137631ec38f90291e25324e6128215079609b41b38c9323ee2a546a389bb136e31ec53f8fbb2ace34fa6a3c21507960db48f988771c9a54b469fcc31033a30ca649cc250876114c619819d186239346498f129a431a3413d483b90765bca666cc25022a3004447921b0dce0fbc5ce8ead17692aae0758f6f19b5192e296864b0c49155e3008862847b29f46338d1314fe020411e80d68803181c431420d824a3a8454a89b90d1a22a4a67889511a236d41b38a2b00060a3c69a845300ce100410691148803235423a8d35163a0cf41ad8a53155508360928ea1153624cc54c8a39152a240c44a88d1101a2354243831308a604547a98ccd128a269c106805700b2059c0e58e8b0d9a131c2d584010a4a0cac2ab87952881155ea0780771e260854391420d912a03e44aa896b1d422a6451c8a8f13be2a544dc88d5090e0c4c2298cc7000a0d0c0a3836f06da18a406e820d0aad33360508815185d331e7508a8f13be225446a84870626114c07c894912d62c943138405198d2c76a9e85e7163a17a2663d179194b0d140a34a2b824a225434688a9299e114c1b381151b1a1d7c652868f0be217ccb028fdf09aa03ec2bb86411dd613fc51590f6994b04543468453024a22a4a6788950ebe32945508d3721f23a82652c68d024a22a4a6788951b6a5e4a62ec60916e91d7e15b8b7b178621943af4b49802a1b042f9937f168e179c2f49713050d2c762bb86890306329254fce110f9d294e3ca97d8945713e43cd8e51009204942818fdf236e5734b2d8d21276e2d1c648872f0672287c19182a090ab171c57c468d921604941b388a91b622154346914503dd1a3642a8adf1b62242c09283670d1a583448a800f111e49b41da89b905bd1a3608c8db114a60d9c1ad8fb114d624548198a430d1a19d433c937b25ae3e4415f85e9188610e421b849b05e62094a324855922a046442a9033121604946d888f306ce581426c92d7228e290c2f8828f0d1e3334b6d485590aa36c4a268119122a223c4458a53121604941b38db9153e019c2ff8641229917fe22988f3112a0d9c4548ea11456281c54a8d37120628246d78b8f042a17fa54fc91511165a5c8118f9094d7198cb47913d122242acb044a53a28a294c48581251b6201dc6378a8f1a262a5473c890311e651345358df1218e2e7a535d0c7184d294e48581251b6201dc6378a95184a21545ce944d23f121561b3891510aa003c6dc4a3d838a121c8a549ef88a623cc44a8a9515463a84458868b1157194c71c4849a1a21fd208ccdb102311f062418cf08233451408a890b17fe0adc5fd81190ca2194c0928c0108a623cc567889506ce2e54a7b8dd707964864b648be9124e2bf44ac868b154626e458e8eb08d174b5476a89448bff0f2c3758a95151e240c4dc8e791a262b441b68d9f25aa317a08cc90b024a045460082b717f6114c4798acf112a0d9c7508a95151e240c73c8d1325aa3b542ff891517d21ddc08c800f172a53dc1e58d8915a2317a08cc90b024a3a8454d8933152a3a044798115159e22545e1970d16923bac8308483076e215408c94348bff04546d88bfe86f7120c5e1414d91e6049208ac14d12160494479811486bf1c2c38481f92edd099e0548394822b05346d8814d0bfe24546e18ff506be35d416b8267022a023c35692f70be10b5e2fa85f30d524bda133c5ff029a3fd448589151aea0d7c44085cb056e019c6e18c63115246d40928b4704ce0dec048808d25ee4dfca3885f107121c44347843b24162a3c68982d711aa0b14b84437b922a1b942dc87c084cf24546ba8dc3168e3fd46318267111e33bc44082b712160dec7b38233086e01a4178868b095247c442485b906521f0697b80152afe4cf21afc35f0bfe053448a8c631fea51346e1890b024a35d43e085bb0b7200540c989ef120622ac51e91711e264b9c7048da2947b053448581250b9617fc7fa82b700ce24546ba87c10b760d7c2dc8015032627bc455934f1a6e3a0444783b51b86318c45491b5051e27d466390992dd122ae4f78e810bfe05347fa85cb056e019c32689151b86318c454807722e2331c4558aa11a6e180c72348ab829a242c4fa88a90b9646d40928d5f2f0e0a3c2ff814d122a318c7fa88a90b96242c8da81251156206c183830d173a2a7c5e548ab80ee1e7c4f7814d0bfe24546e18c631fea24a4535881d1d02053448585cb056e019c2df88a9236a0a3c66388ab0dd6180c4f0834716e927be2ff814d1fea242c2e582b700ce193448a8dc318c622a48da8a9524163b2421d842f08860a3a3e0c35f0bfe053448a8dc30dcb27bc35687c10dc927be00a86a92f610d7e04680910bfe05347fa89151b8635d41af868f0be23f4c2f9435f829a))))) (q (q (q (ReplayFast.packedGroup 6 0x304c47b880d0d1e0d6c94f93730df63a54636825906ee20aa413c8272fd93a1e19397ce9cef3f8c60b4e53864e06f42d380149ca318145fd4e4ba096498407e8af89c8f0cfc923430f834e0c3c26846f591a60c2c723453f80ce304c3c08bea80eb0b1415f8075002a14fc9af86f49c8f1ec43d986f90ab6162486185369b07019c60986fb110e29fc5208c0d1c6634dc5698c1100ee3b247178d8325d137060338dc1182538460338e11182538c67818c0e9c331f845804e11972e37063c38bea9b07382c7764d559c960ea4bdd43c997b2319c689806718260f241a392469817019c609860d17d51bee6058b1f0df6331c5fd4d439a8613ca673c3810bcd331e0338c1307b20f0c1ed8b97178a2df41a980c099731bac6cf8c7698172ebc03383cf1825294e51d8c168903120458245839ca60d241c9430d9e0210c213bc0671826302c60b83fd1aaa462c0ca923d087a0f3c8b78d5f060209dc2604301887a0d044ec89d71372272c1b784112aae0c340d080ab02d6160a13bc0671826302c60b83fd231635540ca8d5f247a10f41e78ab514a609dc4eb84bf060e35b213bc43d068226dc4e5836f0822555c08f830d02d1065621e8341079e2a8c5508aa91372359c4e589331c260dbc44384112aae13046b284bf04ee05bc180819521d932de3be8c0e995b2434a354c6d981e31763bd8bea981734c458fcc0b14a7019c84e485f998232e480741b383662c7a3b2c6f712411bee0338c130bff18045f545d3981a002c61645b586c23afa2b7c6fb1239125e03f84968a37370479a43f1a5022c9a11bc9070cee4a620ecc6eb1b061d9488f41398ca232b2006c00d14a62f4a006c56f046e00341f890f90bfe08dc5e5851b115224545e083f1111e0ed40ec8bc90076233409c8b8f0ef21bac0068b75158616d46dc96c90ba61c3497e8bbf13ea4c2cb1192bf1a96476440c8a951536066c48189331c662da22e9c5ff046e003448a85d30d1e32dc2f845d38272146c2ff800d07e236e448a888f03b24c2c2e945ff8bfe2f022e9ce31051d146e3ca800d027222441f983f1046e0034529885f21ae46dc28d8fdf230213ec44883b5111623b45e98bcb16ea31741178f3d07123e842e9843b13ea2f348a581cd19cd317600683f117822dd49bd979090bf2244b0285e906fe217a529cbc1121617fe5e3800d18b908de2da8139001a06743c78bd100863c1a09cc139228a2f1a09cc00d242a2dd2006c139001a2e9a09cc3f129ba1e6c11b400d846e1e6c11b8795171e0d9c11b8773027223b41f88bc9033a2f4401d952d0faa3fe448489150f1e2f4c5e3800d179508de1f88237112104e62b7888b0f2a294c5e383f11b862e9c90d8b8f17921b9c2ff8bd3001604e46d7828e8bff2f241f8888b0ee6370c5d385b524362e3c01d952d0faa34bc3738bcb14a62f1c466800d80060a3c8c785ff00ce00347088c7127ad17fe3b986470bfd294e6e18ba711161e3c69045b58b6a09ec48588f317a50fc65e181150add08de44588ed033a2f446368915198e190411b83ef174e114c01d88b31a6e002c5e983f1171e2f04001828f14a6407c5e68bcb0efe11ba6e2d1270bce178c07180ed09f61c1487e4cc7ad8a179c2f18237224e364c27d966e846f08dc5e44c6d833a2f447158b8f178a00ec5618891111634741da83ef11da24545e98ba7178e43dc3239761152a2a3c4dc8d1313be31b466382151791331e1048207033a2f4401d8ac320ae2f34bb586ff219a336c3ea816708a64c4c7578815198d31b62298d891b0e0dd443e83430c4e1894757816b0b16331a11bcbc1033a2f4444883ef174e114c4458915178e34745e988ed076a38ac5c7803b042a1e1417387e30fc208dc5e290f70c8e5d846c48a95151e21f41a1834513724a5c4ef8c6d06e908de0ce8bd1022a2f0c68e8bd311220ed41f78ba708a6222c4768bc11c562e3c3c2821505ce1f5438981d9122a000c1478237231e20947088c711b89384616282bf2b8a5bc2704c3531935353627d8f54961b228c586472b914e2b9c5dc8449116e2a5454789e1139217142e384130e56050c1588d4c961b2784586476391da571cab68d030ec62bee25588c11e16179a255d3fb1b823c7c57d8f2505e612ac6eb8e0910625bcc6604e098b7a21b2255cf2505e62bec9fd8dc11e3e12ac8078dd7a78a32e2255cafb1dde375c00a92cf0955375e2de93ec9b834f449e74daf943a3ca4b154da391da4fea6cacc050b7e29c218bc789219a20a418b4d3f916222dca4a800b2f7933ce5cb800b174932b644c8a21152a4a42634ccf316492d76124847f0725065e544893314fa319c24081970981066625f8199098d06ce45493751fb2243441181b2915722ac326865d15a638e2455cacf11562fea5abc3d90efa09144438c69262d0f265be8bd9079212341a392611ad926ee7b7948a92230f0c19f8a7f136e0dbc544893314fa319c6b28ed11f4e24f405486fc8d970f0c24185dd0d8a36d22eecaa912661b2a28ac60717e1052628a8c311b2a052228ac26d184a0d9c3208885278226ec3ea85dd136e29fcab388ed11ee50cc69f8515119630d45ef843b0016354c9f18c0f2fe639dc5e588a71e263f522eec26d278226ec3ea8c25042a0f2c1b3864124da34fc8e3891114fe30cc5208b57180217f460d89131196) (ReplayFast.packedGroup 6 0x2c8425b896b16020b4c8b44b9787c20d4c9068e712aed2bd612f8af51a7a07e206bcd5f068e035c0028b108d8b11f448085dd0d8a45ba5bec4bb0e5e5a5258fc7050dfe3dbc9d483e1211d2c5e077953695a71c2cbbf49738e06539228dc9050a3522ee86788bb12e5294e46489739b4a0afc7924827920a36ba37dc34512411b5653f8a7d1a6e344c49d88d08bff124c986456196de506416296f282cb1a040b2415f8ee6057a00cc18100310f269238b3680cf019c58f427798ea1d3211bd4870be105ce03b930480cf019c60985ff00ce0f2460b8173175e08dc60a915d04ee28ec5ec423797f60f2460b81b3a5e64f849f1417397f60f2460b8067182605cc47e9477182905ce5fd86d50792305c5f5817300ce304c0d988870c1a1dcc3bd8d270be22df401f8c0e83670f240d98a5317b106ce53f8d3703662fec36a93ef046e30340338c13182a2fac3618ad30886352c4b984770ac22f1211bc067182630545fd86d50792305c4868beb02e61b0c56987130f02221c53f8d37046e2f642218d4b260a25ccb7f84752c8508de1e48a5283672fec1e48c1703664f8c979823708c24ffa0d9c1b318291b560338c13079e1b521e4c3c9178a05cc60590a116f9158680c93f28a7f31d43a843c980ce304c47b83c90a7e30521e4c48300ce304c1e188f717d62fec56981b30df64dec1e48b1714fe359c69b8c55175e209c6368e6f0faa15843c0877b182230348668c0e8ac3019c60988f717f62fac1e186fb26f606cc1e48b1714fe34dc241839d150a29f46898ad31ace31545d78cd3101a209c6368e6f0faa11546548b970ac2179c9bd80f100de3f9c2dd80e90a8631442be4b978faa2b4c389942101e212ec0378dab0aaa43645cb8e311ae531b622a8bfb26f61b0c5698ea70aaa5bbc0374c1180ce304c3c08dc1181a08b45cb48278792019c6098483078623dc5f586c315a625cc4134b1780ce304c67487810ef630346079127160757343da497394fe2a2458b8d3712664bd445843c980ce304c24183c311ee2fac5fd86c315a62f641e48277068e110c5d78973110e29fc58b8d37139644ea4b9c06718261e046e0877b181a2e5c6078fdb2a111bee37d844312e62f6237dc6fb0c8201a416881b300ce304c24183c311ee2fac5fd86c315a62c0c6068d93162e33a43b9860d0bce089489380e316f92c5e53f839d1a6e3e245134b038f02221c53f839d1a6e289c3f088b092e71bec16881b300ce304c1e1838d11ee23345f58bfb0d862b4c21d84531d4e2ebc1aa8973181a1e04443856114fe1fc415f8a41216a1f343748e328df706cc0338c1307860e3447b88cd17d62fec1e488270876114c5d7835512e630343c085610df60afc85a497386aa01a40368d93045e38f47d084bb1b55209e0338c1309060f0c47b88b31a762a5454d87730f0237043bd89b91266209c60643c980ce304c1e188f717d62fec3618bd904ee110c6a58baf1a762a3c3c08dc1079230347ed8b968df71fc403682bf1d7a1f3c44087070e021c342a7944901222c0c69d45618df6019c6098c0d0d86221c53f8a411a6e50346068ad3182201dc7648e2f0ac23f02455c0e301d20fea1bbca89126629f46338a7f139611dc1bb46d5998e2eba1cdc97301c505ce58b8c1500ce304c3558c1726e623dcbf6868f073605cc5e28db51546359c5f586fb00ce304c3c0877b237630346078b970dfe3d0a2f7c8690daa21aa1bbc3470886393c7ff841104764a9a0b9cb17182a1bec0338c130d56305c47b83770d1e1b0c569817317b2462c8b7827708864c2c9898aa9175e1594499883309824bd45be86050392289a0b9c39b2fda0ddc1ad817300ce304ca3383b3172e098465b417387361dcc0b98067182617bcbe08c6c87372c5c60a86fb00ce304c3558c1726e623dc35497ed06ee1a3c4438e95073629fc8fd8487231634dc6ad8baf1d4231643208d831c220b141608c1100ee505c5969127115538461ad97971e0210e26c1c6ab182e2c5c9b980671826305437d88f7110e29fc69b8baf18b21f541bb97ed0d1e0e6c8fd918b06b61aa40b983b30476098418e8c0f2f2e17d4a608d25268e30426adc3772fda1aac60b8067182623dc58b86fb0d1e0e6c8fd918b06b61aa44198b7d1ab60ecc1d6831d2f2e11741be94211ca1356ebf686ab182e019c60988f7162e4dcc60a86fb0d1e3a541cd91fb231605cc2f78d5b25fa1c34a3f4d5b80ce304c47b86c31822203c60790db1de61ba46c18bea98bb41744434b1780ce304c3558c1711ee14fe9f78baf04ee4a7c5ec43778d565fb419181730d1e019c60983770a7e30346ee8c6c904f2e5c58b8c0e86ef019c6098c1711ee11d41bb8bc509520f0c94f839b80ce304c60a93731ab633a21bbc067182623dc191849917b209dc8b78baf15463a4c6b38b7d07b6221a0b9c5a71d0e39dc0b98b9700ce304c1ec88f7101a1a3c7088e95104e5d8a0b9c067182623dc406868f0d862b4c1bb8bd90322462c5508aa91a6e24cc1cd8c150df605cc6a5932b25ea15942ff8a2687370ddc5ec8067182623dc13b93ef175d0dde1bb8bc50d1e20340338c1311ee47ec46b8aa31ace0e6c62e4b1780ce304c3a183c311ee2b4c38986ff1d622ebca848355162d3ac62298cf1067e3fa262ec067182623dc607954f00ce3174609437780ce)) (q (ReplayFast.packedGroup 6 0x2245ca8bff041a003448581250e86245408c8bad11e6018c6e1880d085e45c422f87ef0b7647c443686e5062a10a2213c39f26c21f4a211c707058a443c0458a5e82ff21640bf42ef89ce2c1212bd36d020105fe0ce8093022a0224ae08a230c86019c44c820d001a04944328db5154234dc7718bad116610ec7738d2b0112288c0bf842e824f220464d4089884e0224106918f05de049c12b81510859095e595806900d61c3427c84d709aa12e4b1985f50be25b1407694212006042c2d386c0824f0bbc8c784270112049c0378c9f04ae108c216d5cd0f8a575a211d18f05de049c0378c9f04ae109c406820d1f621c3427a854306aa178c8918d1b191a58cc9bb8b530c823c949bd85070a2e00540338093021622642f9868f1076049436d88d11c562a8ca268e79140e36140f74257817a3ec438685431fd9049e177918f01120afc09385e30bce18bc44095cd09ae5782093c08905de095c23182bf00da0834093920311025734af08c711cbe136c34485f50be255fc77d86d1111d049e04482ef04ae118c22e82bf00da463c10684231f6236a42e4812684af0afc218843511025734af08c7109b6095a177c42701121ef483384351f2201a492182ee884f02241068ffd084e0afc162842d00ce1d5c44083552b9a1fe43ea857b00de2cac27c84d50bea17c480184b903765fb409286db01da179c3208f252fda138c04988991c562c748df81ef152a281ca2686eb2a4915ee2bd8b3e8ff31f2c62885432f1d1f262f18b2f0af615b43e5475781123ff41068fb111061c1c3ab97ad1fbd1d5e04487570866109c15f818f00de15dc2f4842701123ff415f87570866063c037857711061c1c7d8907f01c658123abc42701123ff47d882bf02a202f403797cb01123ff47d880bd0bcd10b616282bf1c025bc49db80150b3e4844744842d1f61109e0448ffd084e172444097072b9917267d8815d0871109e0448ffd084e1724317cfb1017a10e22e4c5c91102573488e87d28b93109c044924308523e447fe8da50f9a4acc9ec88810e1a02f474744278bce109c214c57b0ada1f3a213c0890bce490c0378ebd011201bca638ffd041a220438687011f1e179c093c8570d1102261068089085610a47d8918f02ba02f40a881b50eae3e443e781270447153c91a856d0bd5049e343859f194d02268c7862f044608340448fb10e1a109c54e87570fa6135c26d85490bc62cac2f485f10bea483cbd186c10da2049c44740898c5e088cae695d70b921f2421b819d011234942a7859f1b7517262e489090b9220e49ef45c99072575cae6820d0d0e02242e48f25125a00540dc935901ce1fe48ab841d0f9d24b618f8287192a1f3a044c20d0d0e596cae6862f0446215c0448a9d16910226ae6820d01c65eb40638089037211ccbc548579b725eb489793d69073083454e87568c5f0d547d8820d231e4bf4773907f018e06e4317875710720afc20e91cc90735f4c3e7939f25651d5e41c8b128c5f1f24be992b30ada15ac2f54223a31e3804005820d095e2c4c111863d0a9a575cbd68707041a3f7a111d3b71f6a575c100870700be4024317892c841b0d6c6ad820d04463ec43d38e58844706741ad8d5b11061d5c11183e907c6215ca9e967890af088c1f1820d0eae0fa41ad8d5b1106126450f8c432cf11d5e111835b1ab6220c37f90bc844736341ad820d1ab6220c448888f238a178c2f48b2b276e215c26e875725ee168c87a90a10446399a42bcd5b041a3804ae585f109325c92239c18f08e5083642b820d04f526c6a278df48dcf25a457e45b58e1e16d21d1c35b1f62463ca0b420d841a22a44d881252b2a0e8c033889f1ab60e344e186e71b1a252c3498067024a227c454959500ee508c55088d1281e34d45c2860910c534d6033864711520494aca8e99151e344c04f8d19970618245f8494b9e2601dc60c8c1d18362e643bc894a93870e8c1ad8fb114861c3c68c8d5b1386290c387835b1f620e8c9eb9604938708345218d5b06b63ec483f9678883f107c063420d841a09de3808a42841b26c41d180670f2a434c1069115183a306c379812516fe2fb456b88a92b2a227c6cd8d8d1a6a2ec45cc8453065e409c51e89ef137239e48e590bf04ed083609280670c8e1e5486988a91362565444f8d9b041a2a8469b8ee30e2f2dcc3048baa841b1e546cd812500ce1a4c3238d5b21a622a44d895950746227c1068716874726c44e188a907452c767af88b108a62ec21d1cd5b0f1e434c1ad8b1d0f1e224424d8499074640c400a49b19fea36c434689b127ea2eca4d8c7131ab6290c9fa8ff5122a40ccb0284d925ad215e24e89b110ad356e6c6819d012603dc663c115122a3fd46ba868d175903de07b8ed6996f023c0468f1099371c343df8151086d31b608a827a987f0d040a189e12785305e0e3848709813056012802706e9304e1478be29823049461f4c0f8a6a14b46e3439b8736179a2d0d6b90fa21f34be185a12f2d30361e7924898170ce417e4ac5ab9a2b123d9c99913e20acc92c87b2949f17ac52784fb0e6e5b7a2eec90111a617745794bfb8fd61c043e687cb267252625f5c70f1ded2f662b18b50816702cc588424b8496079c0048e1c978b09b43be83fb2dfa38da5d7c35b1486326c38587091fba505ca1883b284cf02b413344b788fa) (q (ReplayFast.packedGroup 6 0x270409e889b110a0ed40a6800d07e606ac87d8641182202dc484817f19990536044828f027a513408883e91f3e138c0a68a731a320e340ce809301123454088828f2d1a46bc371960712123c5a0a6cc1b173246bc60c413d833a024c088808911da1b6c949888f016e00341f18f9f236e435c1d29227002a46b403b8f1311fe59cc5f641118222451413d8115029a04f45d68ff51a4104f60a6827b022a2e548aa8b7b07ae022414784431216049423e8acf113604f46d88cc7056e30045ff800d00ce34e403182452d923a0440c81d113b22a8c3f092d516d1053648a888f076a08349fa814d0019083648a888f076a09ec7fa868d12160494044828f054a4cac1068986854b09ec48a8db1111e0ed403b820d81120a3c13d889b121604947fa8cef1b6224548a2868d0ee6223c0a6800d14d63e7c8198d7500ce13648a38b73176a2bfc5d98d15171a2afc5d585f12d9211f434788d526163784554865112664bb45b4414d922a223c7fa8089051e09ec44d890b024a0e341a3848d215206ac69b8641029907be1c68089051e1b6c0f7820d1bd107be36d8089051e04940f7820da9ba000a0f7c089051e22841a3848d215234dc1c68fdf0c820674049814d8112352c14740b782fe053405b41ab8bce178c7e38fde816f0224147800b00ce229c48583470b9606744848b4f1a3a024c4478f1300ee1dcc3cd83b5173e2e6455d8b93173611dc22188ff2b622234323833b23b235a4b4693a129ba2c3454a81cb09ca02dc5c689b916a905360a6817f921636ec484882323a22fec47296f3063e0c643968add16563e420a6c27b04da242c1c68089051e05340bf8b7f29ba2c1c5d8801f138105fe044828f0016019c453838d022e3f7c3208eff088627045a78d3727d50536044828f0016019c77f88ff1382508c5a78076823307d4b8841119216053413d40f39e9a0aca044c0f3011235ec106800d02323c4c0bf819d10b2024c092807703560a940f7940f2a022e6c6128483077e1dcc1228dbf11a643cc4488cef0c822a8c5d983ef1666179c73c837d02221d520f7c11902fe03cca26817f0112216409280f305ea5b04106800d06ca0efc6178815102e5a6c0ce811903de3d4c04982a5035601dc7898d7b1b9627044eb8aa121524f34981976b06961a3c2f985f101f60e641778c7b152e39bc32085e70bc64b1c8ea42ef8e3e1c7413784c502e22ad4177436582fe022442c812501e60bd4b6082a5035604640ce809300ee08347898d7b001a203c12287792d5a372c1df89c115420e6473a8f5c85eb0bd40ce8093054a06ac044811900ee03cc1068859024a05fc7898d7b001a120c031974d1b7e234cabc8abb0c822a8c550855b0bc621244818d3714ae138c7b8940d0f621c8c0bc81e116c10bd60ce8093054a06ac044811900ee03cc1068859024a05fc0f7969b1b7e19049638fde854b06ac0448119033a024c08a80f3041a2164092817f2d0e2ffa0d5c19d012621640a6417f85ea03cc08c817f228a0224b61809300ee3c4c106800d1c5634ac42c841b176e517cb4f8125054a06ac6df957900ce190429590a30c790bd6b61809301e638ac217417f81e631b40bf842904f505fe6368a2300ce2ff408c8089041a00340ce88590126049403b8e6c823336c408c817f144603cc044820d033a2164049812506ca55bc4328c0318022e545f494e30efe530208cc2f502fe03cc0448d7b041a22140ce88bf012604545d6811908a657043af83b8885f216451542f59b620bd413d4427a3c2529a1dcc85918210bd645c8115041a05fc0798c0129c62e545f480f3022a30043bf80891806288cae08859024a2194a60417f82fe007438184f905ea147c45c900c85eb05fc27c85e916561c0c5308b5282ff5b2c0bf41ab81e6083409280891af60034879945f084e2ec20bfc17f2b9a02240d5961b0bce0bd4034818f25390bd60d5961b193e01bcb5381ab2c36327c03782f523c208341dc87951e0d0ee6b61879919de577a17ac1ab23c2586c02485e70bd2327c0bf95cd01e6022410694fb1e0a324450f88832e7254cc18c872f05420fca0d5c0f32ba105fe07996cb017a597c53740f381e61f540d586ff02fe40fc27c95d6835703cc044807704f503ce079817f05ea1e2c0d58d2f1dca13e458142f59fea0bd436d83b900ce1e3c448820d01e61e3c53a820d01e606ac1f9817f1c0202243c782f51cc610bc00a819d2b9a057410093d71106349496b442f81222cec440870902ba5aba1dcc0891af606ac0ce8093077222bc5478d130f1e3fd4079820d001a34740928a070906374c56b8bb11a0a2e621dcc611033a024c3c78ff5035603cc106800d1666191c56b8bb117320cfc10a83b91a3a04942418cd883573fd40d544278d26508c82341ab8356024c17a8ece81e70bd47fa817f0f26083407986ff24fd05fe636827b02fe0bd63c788292e5624247ab97d10d6a0bd4816886f0b460a243b7417f9152022451180671af6083400681251fea2ff43218dd3154234dcbce8939175904f60218ff52b8102260bf8db102fe09ec08a8089084e04f4214c119122a318c5d6413d841a00340bf890b024a09ec08a8089084e120c5678793027a2eb46758cf0884f05fc13d81150112288c106842918021c1c41089150f1e0b243b384270ed110a60bf827b022a) (ReplayFast.packedGroup 6 0x1bc01d8635104a0b3201dc00b2b0a005c0aa86311f22097200bc00b2b0a00ec2a68d23054a18f444a8c1106c6348c2a680168077002cac295cd00760804219843713da0afc650805f1a8a005202fc1bd037218fc14980c680770034062800b2b0a00ec22e92b308be15140388e8900be56e42b982cd122e1c1c525403b801a002cac280c5023622549388c1108762ef4082807117d606bc0c787eb00760704616820720b63c9a082c00d00165614062811b1a4a49c413d95cd020a5604b9a812b15ca00540de81bb0db104ae00697352b02002c44a8bbd182210ecae6861110ee00ec095806f0316031c07d81bb002a0b1421c84751c3e27044e389b715120db4aba820720b6123c2e9412b801a00ecb9a800b112a2ef460895cd0c2221dc15f920305e60bdc17d87cd08ea546404287070e0245dc61a8c2d2b7a416c6799473053e0a8406483f70256031a082c00d0016046c44a8bbd2b0a0314938827b182210ecae6887708e6017c082828b057e480c61680c90f9e11d482d80c70a96221c07d94b114fa00546338ae51da200ea13dc00b0236225460896510016046c44a8c11018a5614308845d2566117c2a2807107b20f6c1e18e8919e62e2c5e995b90ae60b349d4827a82370034062800b2b0a573461e811b07b60f3c1e18b8917762f440d782952e31046e006800b24e20314ac2811b08ba4acc22f854500e20a6c744411b818a002cac295cd02362b940d78295018e062c7479741083a126c54f4295801656140629417035f335c864854b0c65046e0068bbb187a10ec062800b2b0a5734b208bd1035e046c0388beb031e1fac61581c1040e3c9c139c78117ed0706005958521921c3ca858d610c71046e08d800b2b0a573406380fb1c3e3a044ec84c1023e47845c4411b801a30f400595852b9a21dc659836f136a26dc63389d707263b4425f84c1047603ec13981c102362e8c5c4813302620a542da80c6835f00345dd8c3d087621dc064818b1d1e32ccba0841d0f9a1c1c380926b18650316006800b2b0a573443b880d056e15142a587c30f8e1eec21c843729fa2384729843b256600549388e01035e126c5878639031e11ccad780c5018e032414588951d2d0a2e0058c11020a2ef4616905b196503160068b0f001649c4ac28eab140608ec1458895020a0314763428b801a30f4603860505162e2215bc63f00165614ae68e5308720b14ae242a5801656142a68d230c7a0a6c00bc0171f690a6e0068c3d2b724edca8d40178b4e1c3415f95e105f610d491b8327002d0a3e0ad882484f700349ba958506b6591438680c7122e06347c88866841b0b1424c908683df227c31641d1af6e489c4188014833f02d429a852d112506760068ae717c630dc0a28141181d04966248577162e4b1490292b3272504561ad81ff0c660eca07bc0f718810446230868481ef304494f908c816f003494f85e70bd219fc34084f92b9a05948f094a7018e055c9d98133026204bc14d95fa81270d1c9048e3a811342cc3e74043976e2abc5cf400f966a061a006c00d0f1e3474044828f0086044436d800302221b6c092819d01260454044828f1136010c07b800f175a007c4eb8aa1212a45bc3478a092271003e006878f008602dc4d8819f001d02de08886db024a02240ce850301250036044828f033a024c44d804301ee04440e881250db602dc7158d8d001a4b8c20d928b145648ca0e8cd1d0f3602da021cd2b008506ae0058066808702dc0ce8042830f389c322862882ff17c47c085f482e31ec488287ae8087024c0888f150db6010a0a6c88106bd03de0a680b701120a3c088814d033a024c0bf812508fa1b6c0b880f71732045c3c78187056a2ec41f9801f154206ac46b868f14ee17c479785f283571e3c044828f101a4ca48b681ab13722abc3da8c1883570224147847d033a024c221889b139a2a542088c6f05521e943ea8fb71839061e0ce8043012505fe78a80b682e344a405b814d9b1609ec08883e7011204545fe879b1a3a049436d850281ef067407b413d93b22a8c0b884c51abe4b541e240f782222dfc049811517fa04f407b8c1b29ba0224147878f1a3a456209ec1111c562dfa07bc11116fe024c08a8bfd0e86022407b89c1160e37ac75140f782222dfc08a8bfd01120a3c00f9045176102de6f5811101120a3c0ce80931136045405b879501ee4a4c60d8c01173a2b7c4488b4f076a0494b06813d001a06ac1a3864125162d949148bb528ea2e0a09ec111252602241478c851b362ed4a74801f13ad03de0ce809301ee02dc3ca8089051e2d3c44588ed1122044400183e302fd03de08a811101120a3c5fe95c1172a0adc7ba8d4b152a3a0477f80f7001902de0ce8093022a37ac0888089051e02dc5fe95c1172a0adc6008be917fe3dd46a58a9513723a045578eff175a00340c39744816f06746f58111029a51d48d8819d1bd604440a69475027a513404480b7111e242409281d103de275c23783a72b4d07be0928089051e11f40928deb022251d4a26809329420224147889b0222252c03b8f131b962e6c5c09513184d074605b888f121204440bfc1ef001902de0a6811107c6003405b81ee829b04f40888089029a2ec45da9335016e2424006888f07d21c5a0a6c13d02220224147814d1dba223a0a6c089051e0674049801f1542)))) (q (q (ReplayFast.packedGroup 6 0xbd49718b0f1366221c9358aff184a1c548f942f5a58e31244418641067a4b6439682a9082248bc375965c85df110c43e82ef1892138c39682a9082248bc9dd965c85df003400580670b8a171c43e84430b96045c587963f110e49ac6128bcb16aa2ed2176c0c504b6063c3ea81270376099600695c70016019c13296492706509ca11860b13ae2f8c9148bce84cb003414995c705da337c87282a3152a359c44387751da501f6006882300fa239423a8f1704b6063c093870f0e1a1fbc3ea80c50016019c13291e105260bb485b8b2f09c63b4c00695c719be1dd49dd8cb52a050bb60068c1f187a2f8c9e58b8684cb01f48e8973680fb208c093870f0e1a099403e86bd11d63bbca0b85f284cb4cf435f85f280fb003442d87bf0e1a1c3c44086e9024e1fc47c887d5031e096cae380c5002e208c0058067002a099461e8be5185630cc3ba807d17a20d1caa78a7f148227ec9dd85bf09c6301c07385e880fb003461e84a3282e421c194807d05da5d6a132c00d002a216c3df870d0e1e220409387f10fde3e443ea818f04b6571c06280171046002c03382a3152a359c13284a3282e421c81c832900fa0ed48608c2918622e843bc952d17720bb607283890302031a132c00d0016019cae387d505462a6c4998a9513722a3c386870f11021ba40b3801704ca307c6148be31cfa40145e782cd274248a4072813b2a922e1a151d3051ebe2f6a132c00b192e1efc3968b2e824f3e4412d88230016049c6398daf10a60a9415197a3002a09947fe82c511021c340a884388547003435e85f10be63eb45ad851319ae4782132c82318e6063c12d800b2f46005447582c505461f4c26b8264854b1c1c15242c187861dd44438a7f14824eec375871f151224cc53e8c6713ce0cfc726820f042e27ec8498b5d0b8e2c9448e896d135624f419986450c16156470d8991028e18a2093c00d018a30a4411818f002e096cae38f910fde307c61e800b200a019c3ea8f5f152a26e454d8933024e0b043758c310dd231cc6d78853054b108c3b5412782ce002c03382a505da0b341aa8fb9024e220a166c00d179e17142e385bf10fa2b9c77a82cc85db00345e785c50b8e16fc43e8ae708764acc166cbb9161e3ab450a8b55041e085c0e68b2527f90b06006818f187a002c03387d504b6571c60f8f5f151e277c80287ef1f22005c41192d9067a0a945e7833f17724acc16082c70f7e2c9a160c437027618ac2958cd7024e1f4a15bd6f311be3da2152d4190ac234ccb79429f8bf630120c7c7ed19122414814829f0fda209c411800b031e11ac17982ed1bae4e1c3868def27710a7e3f68905104e208c65f88c326ce4834472856d26d50a6e2958628852b0494963426b91fa09aa149c00d280618dc5e742818c36104a062c0c504b7243492740c5818a1c0441187eb0f96002c1408905051e096c048923504cb1f2464b425b90461fac12d87010f96099400596f311d60a4c91a840e8527208c47587eb04b61c043e582650b3a313c777426598e62fac16280152de60992147c00d1f5909ee305919a818b003460f870110461fac3e5800b17ea4ce413d85fb180a1f240628a8284f7096c3f58823120a5262132c5490b3a47842fc425b8fd6321a0e0c00d1e2e04342fa90a12de623c435e88df152630c497b8b5b10662e84b198bb90faa1fac5788c28837700347d6890d0d7100ee006800b002e34dc00f8c13147600ec80288b2820b01dc58e4019838212741ad800b0032023408283b304b60c7413084310872390c0c0801a820b003400c800b01221274708832128321aac83c401986b6002c24e80190376041212ec00d187a30dc6148ef52d19080678990c114fe295c3d88b9f184e39345db41b7801a30f461b8cc31851041699d82010619006600c96f3001a28ecae3835b093a0eb41f283df076609641da81c107fa0e340058067002e5064406882f002a064c0828077163a2a546b3825d1dea06da12ec88719be07fe3ba96a8820b30ac0828c32836f0034ae3800b00ce233400b8c3d186e30a4ba88c31183e40145c388b11986073454b91d914b60c2ca0d849680330d6c24e83b3001607fc12e81fb003210e40db9419108a2b8212ec35b093a0ecc13288292de650620ffc35b093a0ecc44181ff04ca1d6438487611fba50649de8599215e21aa0e0c1c106b612741d9827b1ec22dbc18e8f8d059601b403482e906b612741d9825d25e257ec3818e9d002a20bc79f941884f70d6c24e81c1076609ec0fd831d084a4cea13dc35b093a10e40e0827b05175bcc2f9427b838206041ad849d0766002c048808d04c2006cb3a425d84ca20a482087892832168c75b93bc83830704a0b87031485080699d82cb00d24fe20e0c49d06b6002c0ddc1c1058206ea0e0d4b1003106eeb79941902265f8a0d7c00b00ce005c6038643234500662188019087104ae1a28c0e802f005c487800b29b5046e2718e28820b00344068c3d0da60eb41d988ed076a285a03ac7cd00ea1f2a062c59d21cd025e06f80c680bf23b46d7403b801a4fa4ae34017801a005c0338899187a025c9ba8a3b20f6318200bc00b2b0a005c0ad803b2b9a0574163870f00be1f4c7a58beb191e152c31984ae80bf002cac2828f002d00ee0059585002e056c01d88251f6900ee2a6870d0016561400b815b02aa) (ReplayFast.packedGroup 6 0x7fe0068b0f2b8e005c5758c21185630cc5e88bbb0eea1bac19f888714fe29f45448a41136e279c4fd909318ce24cc9df85c716ba06d422882c116a2182c2ae85630e42083c592891d12da26ac4c88333030e386c0a341b58b8e16fc19f8f27041e2c944d58e8b039607345aa4163801a00ec0b0808b031e096cae380c5002e002c033879f02c606d49718b0f03fe2bac5f28c2b18662f44a138bbb087a1dd437588871e4e29fc53e820f139627ec6338b2508222d749a541ff801a2c3c0ff800b00ce191c3038bf1001a2c3cae380171a2a07020ffc00d2b8e308460c8c1b03121dd48d041b5801a031412d818f0116058401d816304da571c00b800b00ce06d40dd8a7f14fa2a245208d3718ce24cc0ff87751b5a0994151827b0fc62f6cb248bc7007a110c1a383c3135e12fc5ae833284cb003412d80c5031e571c04581610076058c0058067036a06ec53f8a411a6e07fc3ba8dad0dd62a244998a7d18ce09b400b8be517a2509c1a383c3072627ec5ae82470b7e2c9460389ab053e0994b0792f51bed09ee006825b018a063cae3808b02c200ec0b1800b00ce06d40dd8a7f1a6e191c19d966b001a096c062818f2b8e022c0b0803b02c6002c03381b5037629fc69b864706760a7c13d8b76853f01f406292c7189215dc47d41ff801a571c60d8c330c8e502a0ddd6a90eea553caf441b5801a571c00b8c2b17ba30945e48b3308860f0c0e041638f3e06d40b18c96836b003413695c7002e002c03381b515d62f946108c2b18662eec1a0843d0eea1bac1e78cb3110e29fc5448a41136e272c4fd909312664efc70985bf0b8e083c5928919133a26ac4a996471d1607348a941b58016019c68a818914fe06d43238b3318362ec43ba907c836b06ec60c81b5176106ee0dd8c2517660f3c0e0d26b1a7506ee3038bab036b0f3c0ff8d3a807700340b0826d0116063c12d95c7018a005c411800b00ce307c61e8c29200a06d477a8bb90076275c14f823317c607040dd429f801a3bd44598a9513722ee461886eb15ce2f3c587833f014a27841078217059a2c940e593fc846705844119419041a5bca0dac00d0016096c0c78c3d200a031460f8161002e208c1198be30676110c5478a9b139224cc5fa85fb180a058c2888bcf08ee48a420882f5170d058e7dc800b07be0d4c7d8941720fe031c1d68385036a058a119c00d17ea003412d8c1f053e00340c78c3d0016005c12d95c702c2307c8028823056e1a3ca0c88eb08ea08cc21d8355162e18245c34233801a0d54119830d05250ade006882300fa0d546d7800b04b6063c61e9005183e0584ae380170446506415b829317ea0c362fd829518090ade0068823031e005c12d95c700fa30f400590051b5e0d5411188eb08ea0adc0b042ef801a340a15bc00d06aa002c8028c1f046610ec746800d162e3eb2119c00d06aa47640e68b8707d62fd42fd8c05258a049467392a08447002c03396f3056e0b14947843b0f9e04ec459852b28da18a20b0c00d011601f40c7825b2b8e031400b88230016019c0b08091011a585c17788eb0d1e0c341628da50f9a1f3c21d88810e1a14ac2a7928f00da349409d80bd0466088ca458643076a18a451089e51ace2a6486088b318790c3600682ef0016019c41180c504b6063c0458161061a0d741b288331f590d96006801706ca2ee45dd8ba92782404c1354365801a571c1af892b152a26e46b38363185221845f14363a782559a1afc00d187a2f94615906f17450d76006800b00ce208c062825b031e022c0b082ef061a571c1ae835f0c8e30f45f28c2b174641bc5dd435f801a307c6108bdb17322ec49e085ac86bb096c0c7800b0c8619040b0809100fa208c046961706a63ec4279430d801a571c00b958b061a40143238c4721822f6c1bb8bc6861b0c34194c00d183e2f8c5d085c3063b413c19d430da782210cafb42ef801a0584048807d10460234b0b825b0016127ca7e92230e1a48d42a7856d0ad24fb446f85f30bc6478485b42a5801a14a20b0c8232de623ac0b082a51e560052152c00d011601f406288230b3a165c3ce87cf10d60ba483b4161ade617c2045c07d1046002c0458beb221e31ccb79943b054a506492e8d90824f1b9c0a3408b80fa058441187070f9a002c0458b67063a07ec036936119021e44093826285db26dc0c48be518562e8c5578bba831334dc00580671a2a0d745ed8d711761049eb798ab311d5022e006807d02c21c1c0c7825b2b8e03140058d911b9a46f485584db0ee6049c61e8c2917c640145d08d4b152a26e4557808b1771049e00695c70016019cada812714fe34dc4db808b1a2a24ac1ae8b3317b62e649b48bb0824f0034ae395671f5a312464b408ba502220a03ec00b0fe2049c03e8abd10a6022c8de8b6718b501f600681271f22059c3ea818f04b6571c06280171046002c033807d05da062460f8c3d18522f8c61890050546110c3758a95151e2a6c4dc89c912660bbc2888bcf1cfa11dc2df82cd0822301417acc4905521cb2177c00d024e07045f1418985de04342fa8c97214203b435e94551b4206242f242ef801a571c00b82ef05ea29fc69b89972a350bd6b9685fd18322f1cb428c1a85df00340b395c7002e002c03395b505462a545478d6705de2efc5ee968517bd0bbe00689c91ace26e4481844305de)) (q (ReplayFast.packedGroup 6 0xb3e37988111a1506664d489770d86045c33e8e8b039e01e41998198844b1e5c19c822510d20b3c44bc22b18150b3e19082ce8cfb3bfca358ba689fb223c5d4800b176e1bcc0d588a30dca1ff4765859b2fc22e9c9158f1f0cfa0bdc5d685bf2bba2e343cb879b0e821c0c27e489593ce228ca218a710696303c03e48939476223a448c64d0b7e34dc4f39314911f2ec4446d0710375222e2df921324150efe623827b077e0bd2442c3412d31053637f814c90e706ac0058daf121a0412432c79104b240c2191ce93064620ca430d7ed21410ee61dc96b28ff31c343fc438b87be0e2a1eac77907a900f644c803c80030d0c000407d90fa01f2360d46b14151ad635a908a874b0e94a9f407597d601d2325c8a30c95013e384804e86c31c0c1b046898d525d7a308c6110d1118f630886c08037184400d45538c22154a2a7c6110a9d019e31e80668c6b18d403346398c72019a0aec15d00cd054e0a980668cd719ac033466f8cde019a0a7c14f00cd05560aa806682b7056c033466d8cda019a2a0c54100cd1ade35b80668d4f1a9c03346a38d46019a350c6a100cd19a633480668ccf199c03346658cca019a331c66300cd152e2a580668d671acc033454d8a9a019a2a2c54500cd216e47f885690b322a400b8f8490af114c45480171165214e45480171c0d2116480891086d3225c1b44171914605c22eec8950bb9210e2418dd087ab00241ea4001800231fa1c7cce5071d01f643b807c9083226458e43bd877a391a07cc89f01f11b2e47c86ca907722746b14839a4b6345a41bc0911bbd20be9ff9586818b031460948278c8e5eaa1e0c3c12b611a2e44f868a90470efc848481f80d628fa3e9c9131b4d1f26b9681fe8f8b23dc82647c3802e4a523dfd75b04651ef6b4882228f77533cadd402b80561f023cec6831d8509ae44d826a8f371e5cafd479991f2305a3cad4bf149d192e2df864a8f27009472d45ed87c217b23c7c89f25a9084e47c82128f1723dcb9944e78052139a3b7c02918891dae0138b608ed301b4b9c4767a1be0a5a3b1d7ed2a810d869408b1e81370d8404d47618e1a346a3afc7051c491d663849450876f0edc96847578dfe5aaa397c9d12ee11cb638295428e571c1c67b47179146506a1f2c707106d0c9e1f283268dcf20a46ee416586c20592102c70504091b964828d528083002c02046a58dfe1a92371d49d05991b6e86e81628db33f240c746d39f320a5a35fcc7d18251af66a082968d7357dc60946b5aca23042346d401052d1a1695182328d073fc4608464399be058a31fcff705e918ee26a94b68c6f404c17a463390561722193c10d064d18c61e791628c5f561c468880d194517f631d8066864f0964a0883b1110245b428b94511ca617e218fc63f00cd0a0608690a1189e5fb412a96ed0b4e0c7c193888122da136c3e941918b8623f400b83db16e63f248098503076a2edc2fe806722c60434850868f0d565fb4b28945f04aa5bb48ed81910b4e11d45d48d1515420cf4b1189cb050259522fec3db16e6140c8c391628b931e446c088811e89170e5dd83cf046516962d2917510820c9c1d945a7821a0f941d7457391021c2c13087090ac115a645088d483cf079c6764561a82e0eca04bd1e1012d156e1238b18801b00345e24559801a34fa2a1c00d228514a600687628a3f00344554513801a1caa288c00d1b29140e0068b0e89b3003476344b9801a3952257c00d1d89128e0068e7c893f0034b1b449d801a2a4a24bc00d0a21123e0068c56878f00341e34473801a4662237c00d2f090106006804088d70034bdc4463801a21ca21ac00d2a1110be0068f8a8853003485d4423801a3d4220ec00d2ea1106e00696fa881f00342e1412f801a04ba1fdc00d29710fe600694f087ef003477a43f5801a55b21f9c00d29e50fbe006956487d30034ac543e7801a38f21f1c00d28b50ee60069588874f0034ae343a5801a5252051c00d01450dde006927086cb00344bf435d801a37ea19dc00d07f10c3600683fa85eb00345d042cd801a307a14fc00d15cd0a5e0068c36852300341fa427b801a2f3a12dc00d122d08ce0068c3c844700345fa41ff801a30120ddc00d177106be0068b86831f00346184163801a30a20b0c00d0f3903165ef8f1917b9022e1098313128901f6312862b03424cba025cbbb0c8e2ec201dc0e904f5002e006825b03fe002c14f8fac801707fc411807d02c608cc6d7803b0116063c12d80c50016012c38692871a35002e006800b0c860d5463995c7002e5e8c00a88eb251e1a3c09d8223035e30ac5108d670375012e35e804b0b2e17c2025c82304b601f40b181ff02c2002c0c786830d7a2fac06290e70be61674b0d804b0afa4acc1aa8fa1070a0a5c148886a84f713ccac685e883ff00340b1823307fa00ec0b0826d0116063c12d95c7018a005c00580670f3e2c3c0ff827b14fe221c935825b01165aa401d427b801a2c3c00580671a6e0adc13d8c1b1b6e2ed215bcba71b6e2f1a13dc00b00ce34dc58e89b7119a1e7c15b88b30c8e194c3288b3315ae2ec43f19255067e00f449e8a6904f50ade69b8a410016019c466879f08a6548c22b8455157e2bfc3f08775007a24f4534827b069200d45b08ad1175509ee3ba888714fa319c5428ca913f62d745928265848e3d6c78c858f103d) (q (ReplayFast.packedGroup 6 0x1f6c3ec82cd0faa003c0f7807b024e04ac17f801518221a4c24288d71542279c0ff8aa91266295c55189b918260a5c44e86ed035e01e409f8d9708c20d547708f2505d601ca03cc1af182607fc14b829f06b6106c1d081bb00f20ed48354127859a30443498529090a235c55089e7155224cc52b8aa31cf226e460981ff113a1bb414f808f025606bc156835b074206ec03c83b507960bd4319818f04461ddc528823b0b4d01e64dc86ed0002380c493893d12de2c94093807887430d6c23083a0855b06bc0ff8c110d0e04fc6cb846106aa3b8468092bc827f09ec349829f0376140c80b80011c062c9449e412b822e0a3a093c12b13c101e603c87b9055a2c940c38ca513c101ee0f78713083a003c60982cd09fa30443498529052e22743ed87d90dda0a7c3ea813f0a6623445518aa11372295c3dc807b0c8219244648d97124e250421d81bb12b226841598005068607841b68373079a037203dc297113a1a4c4688aa113ce14cc03d829f0c4a18a420385c70396049a203c2970d26227451a85af044504fe0f781ff001e304c16684fd18221a4c2948713083a0a5c3ed87d90faa04fc0c7809f155224cc203889d0d26027c14f81c7146a2a8c73c840d0445071e0e581c71afd10363bb85211b09101e14f86410c9223246cb8941160210ec0dd89af160a121c0e3879909860f2c199413f8e2610740078c13059a13f46088529052e1f6c3ec86ed0faa105421f840d027d06a61ad8406827f0b340e58c110d2614a446b8aa3154e2aa44818a3912661b3409f807f125226bc50285b30a4a149c1478721040e14240dd8451042a5aea09fc2cd18221a4c0c9813f035203ec2f985470be910fe3ea84150d260a7c4a08b01135e2c140c98487038e20ac46b8aa3154e2aa44818a3912662d0436686090a4a149c0d78721040e10fc284c46106aa3b8221fc1bb07e608546fb44158d260a7c32086491192365c580843b160a064c24381c71056235c1f98e4083df1c4c20e800f18260b3427e8c110d2614a414b889d0fb61f6414f87d5101a20542a188170f4607bc20684150c52190432488d51192365c5808aa908760fcc58289330f31105616686930a52279c9ea440d88ea0fe41ad828f080f313c0868c4b148507be14b87a309fa304440b8543102a2034389841d001e304c16686930a5222743ed87d9053e04ec0f78475090e0fe46ac8b2d129206ec1f989a715fa19240e5845102d6101c3128a21144a26e44998e611d15101e1ad829f164a290c0ee8573267507be09d82cd18221a4c29481ff0faa23545518aa1154e2aa44dc89e7147224cc0f78d971e4a1da4077828e83df1a4c14f81bb07e6380c0f78b011f4e10ec46486090c822d021f9c1bb076a0fcc1e585c905e907be34980011c062c0449e8b05164a1e648898624801f0b3427e8c110a3613f4608847d07fa0b343498713083a0a5c44e87db0fb21bb414f87d51396279c0f7800f0f56204421f86410c3a232421d8414801f13f4608847d059a1a4c294829f052e1f643ed81ef11ae2a8c52b89e71396227437687b9001e0ac43248187081a101c284822283df279c4e58693113a205440b87a50f461b943248b01160a050c0f7887d083110fe313843f2645204643e86230831003e3dc86250562171400746e5913a205440b87a30c52050c0a08d7e8b2b279c4e5904302821652284c7d90fb624f458086ed0822104c3d582af0562050c59a8b25160a139428489708a8f146431e451b954248b227ec713083a1f5448284a703fe3cd42558c82894f0b342fd8222887f304c1a6819c8753228c4f383a90a6a18921d4c9e713f6468c1a68b3485a719341354235907a41042cb82d28387400411a81c285a71a943c4972120ed08d646e88df201e14641d485f8829b1c2c384835307c24ea4a08814c838706641a988f123ae23ac9aa8547002906664468bb1121a06640d9c829237106660058bab0376070c6548a850332140c1698190833306ec5da819917661dd4443890111fa18045d88bbb03662eb20e1c1bb176a06645d9877503862a1411a8bbb0322100e47e8886846b070c54281bb176a06645d98775094e100c0dd41c383322ecc0dd843f09fa100c0cc8bb3087e13f452d81c303762ed45db8775059e08d4253c887120218045d887d3175908d65d481ab11462ed455f8a7f14fa319c11a8ba725c6393c538909310a908d6482823510bd10fe0d58bb7114606ec5da819917661dd421f84a7177623f44438a7f1a6e21ca253c1bb0a364d0221fc1bb03224a7c8b141c383322ecc0dd84fd0386100e28182d38dca458a0e1c199176613f40c981bb038623b44808bb10dca4eac35d84a6838706645d984fd175211ec0d58143176e228c0dd8bb50eea2afc4438a7f14fa2a244e589e71266066c21d843f0882070c43e85bf0b8e10645d682b125e6303c5d88695030d070e5d48441087e279c0cc8bb309fa06ac5db88a315fe2ed455f8a71296a0d3c2018c0f0f7218b44068caa833711ec0a188a3082a104c25f84c105a60ac443e834f0386066c607862c89fb2edc0dd8bb50eea2eec0c888fd1a2a39cc7174199976a06ec55f81ab00162edc45188931752223c48684fd1776064447e8d1517561dec4438d3b14fe29f454486510ca634dc6338933260a1f7c5808199202119f6379802f1025) (ReplayFast.packedGroup 6 0x4dec89384f2844b147c1f392b308ba117c33a84fb132a3fba03cc297031e077c3ea800f04f6098c91582330fba1f7c00b8223053e14a460984430bfa1e5c6d58fdb045a088417884bb00920a4c11280a700f208ec1508339284101e623b86f31c9e27044e289cb1952104c20887a5055e1d54286850b00f117f613d8477031e0bd41df840f0efe09144e08f37139655c2294c18f044609ec28f82f5077e1dfc1228a3b031e09ec14b8c1107f2150c79b451f8f2e1b32112c47703ba091c15880e9082254144e683b51d02393a0efc2970faa003c13d8263245608cc3ee87df002e1c4c14f81bb07ee140c19f81df182206ac4868a3b182611b423b801f1382147c50a8207219a063c2078e4f05ea091c3cb822504361604037898502ce250228fcc13053e26d44e48413082205043d482b116be2c9425141df84f60cfc3ef8713053e1f5424187c111e61fd466c82df040e077c74090cd031e452c63c816f093b086c4c18b5e86533c342fe4263801e1f54915841c822345b428f967c80bb1274850400f80ba304400782ef0c3a098c3ea81108257312427c928118924b1c2bb86112b56060c1138096822306ac1668163095608cc3238529052e228c088812b0c660ca43cb822105e24784b31977c8c675b2c3c695cd23c218ca3c6d07512e606ec1fb850312c504ae09581ae85170e141c4822d067504460d5816309560a5c451801902221e5c11082f122da505c517828a82230b3411986471826110c29482f50dfa06ec1e58d89040e25cc11181110e6b313cb3090a08dfb406414744ab920a166c2558eca8cbf0f8495885ec8b2f088c2fd81fe84c7003c0b186ff00ba30443ea82630f12433437388292082197c2cb90728cbf322c43582851ed9098e007816300ba30443ea8367038608d635286ff0f1243343738829044e098c11a831b20e621aa2a8c31f0c7215b42a845e194ea29dc35b8f868b270bd4466827b07f209142c945c986b6290cb65851b050e101cb528b5b063d157e5518e790abe3c0a2c9c27b0a520efc742405d80ba0bba2afc77f04450bc63828f2c81e70c2c07942218e0613e439c41118c1206ba058c6ff0f1a5d1a02ec00f052e1874110812b05e2063c2a185290f322aa44998aa71542295c4e58aa31d0206bc0b1805d016204446094373919250a49ec411194860434a5340b1846614a444e81630faa11f405894bf1e4a06ec21e8007082208ac1548c0b0f2e42c2058c163224e179c8b68cbd01c501762948163113a2334166829f04f60fe40888c131dfe0bd47ed81bb0a0640d49258e1f1c0610f45ae92f521e202c412384bf08221eac02e83330446157c4d38c75128a1a5c2c94111919a0fe413d86f3046614a40b1889d059a0a7c3ea81110376140c70192f518f2017417a855521c64f6415488c9112e3c92178c12b035e0884119800f02c61f5437f82f10f125d4c39c42f185e21bfc3ea83730cfe1a043c4879b0e7237ac27c85e1244a4314148437385e21f544648f1f1cd24c242f342f181de1e52110c00f0c3a0b3414b829f0faa1f7c3ee82210c8222b43238659127a255c4c1812b0a52172c14b889d02c60a7c0d785c903760bc40c786f30f322a8c55089b913c2007c6098d090fea0dcc1b7827b040e0f2c1ad897304360774071815d0cbd0bc60d788cd1152096c86c8789219a3e6c178915b00dd088614b87dd0fbe14a400781630b961874166829f0faa04ac0d785c903760fdc42d8a95151e26e4689873505ea1e5c3cc818f0dfe4364866879b0e72081c110816709f20dcc05386fd12791e6656c809f09060d9239ac85b151e344c44e829f079632bc6c48365040e027c866818e8b93088c46688a904b60a5c7ed85c905ea063c2a1877f203209ec1fc83bf1e711b9608b829307ae08c417a45c98d4a433486c87890b911b361168dab16fa1d02359c22d297e593ca14920c8c930574063461d851e18740078163067a0434319d4a7110518a66a68b968c3b129c0ff833d001e058c13d8497067e16cc0dd45e589f63e8439a85c9845e3d922d9c0ef11062df42f445af867e304c00c827a80bb01743f445a792e603a22a3cef3167243d2292c5431d5d148629586348a37057438188828a13227477e881709f90466be98287023113f61098d5f1609130e046811900e512e63bb8222887f06ec44e829f11a6357c21f880d102e071c57e83f32be510fe44e8213165a234a20ac2b1091d10360649658880f1adc359801485d70d4c1f0883306463a4c0868f1d15e9003e253800e80f32484594400f8e2610740ff829709fa1f6c3ec87d5001e19b403c85e707420bac2f143a18c6a379403342eba1963c34b3b863880f319b4464843b052e365c9ec8079024e06ba156c70b0e12038a0f7c1bb04f6140c96541278cda14a4608889d0dda1c4c166829f0bce178c11190ab09ea18d425c80e30d661adc00a82ff00f6063c6d0809f0eee313c5548de107f2140c49981c7098101ee38595d680f314a4608811700f611d4243848507f201e40f78aa280f319b414b8127031e01e404f41ef83760f344dc8e7923960a7c1118127031e150c3bb8a511b0a00c463a412794862ebc38585730e121acc0ae8f1080f706ec16681170cda0a5c608889d1f4e275468988d500f31a3c25c86390ad6310c2f2400f8a521c4c20e829709fa)))))) (q (q (q (q (ReplayFast.packedGroup 6 0xddc096818f0a86027c2378aa12fd20c84a4c443789b6304c23e83a9264110ae880869e884b228c4f08a210c4e189409d87a3264611d423e8c1306b6480a194c70909c10ba69068e4483eb00c40fa82bb8be6043423142b3840a1cb4186412d8dfe04b20fac031001e1f5433b867926f6107485085f30be20614a6f80a5025b1e247c340a58a0236844b985e9045e2d4a03cd00f101101ce26981ae80671994334806e806302940078031253e1072018c27b0066140c24e81ab07f20a5c60880a500f207fc007871300624a7c119403183760cfc44e829f0fbe1f741fb82df0f821fd44dc90ef006203645ac4033893a06ac1fc829718222274052807903fe09ec007829f0faa0d54285841d04660ddc01986410cca19a4959806f045e43341c48383031e150c06483b515e60ba422b887d1c72156c74240338faa003c052849d0a1610740d5837704660d541fc82971822227403c81ff04f60a7c01986a10f6a18e431a818f0a862b645518aa11cf234dc98d8e39163207747ad815d0ee640da019c7d5001e029424e850b083a0d54039803301920e241ab822f0a520462039c2970faa003c052849d0a1608cc3ef841d03560ddc1aa83f918220ff403c81ff04f60a7c21d92b30b7604b40fa8ecd143615f4039818f0a861504b2a8af302ba0d2432e84390c7238e46b0899905fe0aca0fac1ab07f2304414b856b09ee019c0ae8227040a580c866823b0ee6063c2a18934825b4acc2dd81ab18220aa421280730ad6019a039c297113a3b342be818f0a8614ac37996e115b100ce3ea800f014a12742858233083a06ac1bb83f9052e304444e807903fe09ec14f81f50cba2d7c03982a9025a3b340c785430de6595456c80351542132452b80330f7214ac033412d852e142c11981ab06ee01cc1aa83f9086e00cc1438ebb0d0e3584194403386aa10ac0aa815d02b61c14113835700663d8415d94cb070604b403785b70d461b7a21bc1ab182209ec14f84c90e06135c26a80351b56019cb2a839f02b6063c3c48ac880e70d540d583f9182209ec14f843100e610dc343875f02ba132401a9655031e1e2476684d52f6907d63ea800f014a1274285841d06aa06ac17481f5086201cc21b86870ebe14a60aa815d00de15042dd84f70af907d617487d5001e029424e850b083a0d541548529219a3b340fa811902aa14c6a9a815c8a5312740d5837704660fe414b8c11113a01e40ff827b053e14a2174c7d5001e029424e850b046606ac1bb841d06aa0fe414b8c11113a01e40ff827b053e0ba411782fd219a0aa4294c18f0a861bccb2a8ad915e60d241a58aa31542115c5098a571c72177c3dc89f1123214c492c450b8cce365a24ec0a5093a08cc26dd29f001d0ba617483352f85134e3018222893b136c24e8c1100f207fc326829700ee22a42df88a3014a0ff414f87d507f20ddc1df84d30a861e8c76684e30a1638e498d8457152a4764286ca1302de177a285c81711462cb441d869d2551134e454837707f2304432687df0b7e228c13d829f0faa134c5798efd031e115c5518aa11d9a38e45098e8113ce510c27189690bbe099c607926489b71274608807700f207fc2df827b052e0a7c3ea84db0a861e843528b4d0375136e03b849d182201e40ff864d11521f5426d86a507f20ddc1fb8af289b7127403c81ff0c9a16fc05283fd052e063c269cc110fbe22a413d829f07f20ddc5798efd08ae2a8471c8969112912760528a3b001d0c2605585de844b177c269879283bf136c83640a583be140c0dd827b182611dc03c81ff052e029420e82330e26007c4eb8aa1044a06ac2df801f13821f7c389843d04f611dc14f924b04761b9c0c7840f0de6091c2b88885136a036424e8a14844b08cc13d829f18220ddc16f8ad913723ac2052c00f0faa244c05281f18cce2302052cc1303be06ec21e850304f611dc24b93ff00f207fc14b829f0faa16fc28581f1031e1bcc28884a3187e22144f08093270229344da80c901b2273407d8249048e02941f78411040e0b8c09d87a5044a1f6438c879315fa1d342878944844b058c3cb82f10e76220438180c683e3142c136807903fe16fc60981df037610f4281827b08ee125c9ff800f052e0a7c3a18ed9182207c4810857113c24e0455089b5139a029420882e306121f6411241f19826077c0dd843d04f611dc24b93ff052e11cc3d48e690822081c0f889cc8a1701e40ff85bf1826077c0dd843d04f611dc24b93ff052e0bd4206850b031e39a410380a5136a272456085708a171bccaee440d85ea07fc2df8c13087a4ffc13d816308e63f520efc00f03be4fbc20e4225882610440a181410f4a0abc57e88d90d3625120efc27b182611dc24b93ff00f207fc0078297053e1f540ef90cd031e089437982f50f2e36ac9f782f10e822204381823309c6110c28581ab121a4e9c32685bf161a128c4f0868f141e273447388e30bbe104c470840c8a1708cc2218297031e1bcc23b8c1106ee150c56c8df911162a8432089cb0d42104c131c13b0c71077e11682f518264ffc03c81ff001e0a5c11281df25021ed2112c27b08ee063c20786f32bba3a042df8aa303564fbc608837715b1077e3c48a7480f3003c3ea826303be01e437f8789219a0884b90822701d2508203cc1df04c6003c3ea8079067a125c112822f044e) (ReplayFast.packedGroup 6 0xa3a194c3290a2e154c2cf85f088cf307461191150f8a2f1a1c4c693105d09f613e83890cee3c942339055051d0e269f7838888d31cfc2f54389a58e0a3a14dcfb120fe0e2213ec27d131e11a413d891f28ee1fb41668c110d6603bc96386410cda3c9445e9097113e374c34982f515462a8474089e70536304c207870710421f2c8558c4885370d5415f8769216a04ec14d93b88d6709f448f828e84fb1fa49f782cd04fa19b413d8dd31546240c234800f052e058c1478c49240a138c17a8fc10c531e14111427d84fa0c6496382cd04f6120c3148dd3100e18e213ec27b09060a5c347827d059a0c64314caa912664b1c0d781cd098210ec2a0c8c92dde319218cc31927de0a3a14cc353043e0a62230c82527710c6618c867f258d0c6618c880506a60ed49069055070a0e0c078806f045244621d7c913103d0c6640283190c5206bc1eb86b305e90c66a3b880506a60ed418c8883075e0bd43ab952907ae04340d743af8cda20141a983b5240a01243af8461241a15042f5905f215613d4a0b8635075e0954203454186a64b4c1d082990a8203a23afc80506a60ed484f8384863320141a983b5101203c407781af00920f5c17a883d1e4a0c6423097051e1e0e0c8ab875f23fa130e261801a907b119c55c4319900a202407781af07ae0bd40788353076a0c641c18ab9043e204e6a1806e902308ec051877729810c66402880901de06bc1eb82f5076a483496988110bc50a661288319053120461a984f51a862c8c1288319875e0a740dc8319095920261a983b52a960e1417b8f250bcd20161499205077d1fa6a3b8c108f73119c81d47ab878657a234acfd118b2310233dc367182232cc1ba8e612da60cfc1038ba501362f4a240c89f0d263a5223fc26701b9103634a8b04875311fc240433580de3c942f3818b119104a6451879f001e0a7c3d781290f6107d623e889d11b20ea455082ab14ae53120cec79f001e1904333867703fe16fc0ce818f0f72304c206867b02c611cc0fa879105ea37ac111842309da291c49885df0192118c08681351bfe0f840dd41f5881a19dc0fa86cf057507d62068f23100a19dc4898871066a07d233dc19d031e3c8c402867b12261eaa206c19d031e3c8c402867b122610343d5c6ff0f431e246e4440d8f7206740c786670cee3c8c4028913113a1e840ff85bf092e1e7c23989b3136a278452c816304f6304c007829f06ce1eac2819081081a2034415819302e11036402891310d20ce420647b99e462014489948c8f571dcc3c88ec105e91e8e4ed841b2825067640786f30cce19dc0ff85bf1e460b44320889d0f3e003c14f87a313c2273452c87af298a14d494f8c1308fa0ea4158869d03391ea63bb8f1a8f473c8c4028913291a3c8c60983410f4306ec23388c28f33249c51442fb9182231417d86350c72332c75c47958a9618d23c9c01d1fce335c035854e833b304c14b800f0f620abc3d7829f02e214cc0ce84412206123a3c6c6e906ba1f3229bc7b70f62205429b475fa5024fc4074475591021c3c38696b48e9f272c7f586510b8e186c49e892108330ac420c47418c9a5cc2396c1550e323f9c0ae47198a9a1c343e544938926206c1248d508e0b05646298e328d9b1c2c54045b78a3216da354c01f266d1a7e7ad874f0e9a092463a464b964a45f44904637a21e004a30ed7ed0c3918ce347861dabfe46122fec8590cb228da2dbc5991bc513de383883509ed15f63e58ebd0a8a01ba009d7ed0025098e1318e148ab71c7439286f105c21daa294c107007e17ca288c03f020d142e41f95f889ef152c3e544e18dfe373a26dc06f02aa18e21e9c54b0d4618d2190c5450c69067e0aa806681770d9c1e98636811f2f4400c8be4806359fc0184073a5ee3e72018d4bb0759003e018800f052e1f5404780bb083a469c11987df033e0c5403981fe862b42842f38185224e17c49a893db0a0101ce14b8031011e02ec20e87d5001e469c11987df033e4284039419fa34e08cc00b818f071a0a5c14f868f0d565fb43508c1106ee150c04f8aa3154239e469b89e709ae07fc28885bf0c9a283423791a30c4a12640cf97e903d20c5419094eb0ee617ba26bc6a90bce178c8938da12e165872269c70514cd13260ae8638886f239c7c18fce883b003c20e808f0faa469a011c90d232a008c80796f681771f5400780310176107421b86ff0f12061424ec82b1e664c9400a85b9285e21aa21bc0bb2cca1072212c18502590c9600a882b21b502ee3ea808f234e003a047c031001e02ec047867706490ece94f8c12875316fc44e847d11b22a844f3864b0751023e20e80bb0122023c018800f2e161d8a192c223012207fc3018861035d0816243820485d30f84b8f4205890a13420fac86108c502ee3208031001e1f540fa86d10d9e02ec33186770cea4dec20e855304090ace3c4963121990816119868f052e1aacbf686ad18220ddc19a812d10da21c40c7854306420c943b986f3013e2a8c5508e791a6e1d34750850703762dac2fa8205282d02ee00781f50d9e1b44347864100620a5c14f87d503fe1a8435597ed0d5a228c2df8c1127da1274791867b05a20cd44368871101a20ac1908325031e1bcc212833d07660eac08680bb02c61f6421b40bb8f2e0acc18680bb05d112763ea93ed182200c414b841d0466)) (q (ReplayFast.packedGroup 6 0x384c878826d0f2e178c103910d27fe062c1c48c3b00de04ec33e82cf05a2105c4a481e12325095e3368887051e1dcc6e2416580c202c405b866d010e1ff44648f1f14fa344c0b2868f0d6e101c41788250e021f3415c833482cb18e431a8181292d045603080b7010e1ff433688c91e3e11843e98c2317b6478c2a085e3000e065446984f92bb245bc88b90fd0d1e060431c40b7822a422403087d3010e18c405884b3022a02dc53e8d130ffa227c34988d511a2137423a880d0e02095cb8187cd1d7a4f642328421098502de3fe8887051e1dcc1d7822102ca1cd407180b689bb137408a84b30fa6141436944dd822a02c428a44c39fde3d043cb9132827b0d0c37d41158966118405880610fa618c40438ad7184647ac60d86e3110e29fc5428a7d1512359c4db8ca91a26319c4998ed50f1e1e2c03f89af09861e7c3808a43178e045419f84832b7a04f46b2833289871b8c60d8c23183a027c71f8f3b0d1e141c2458bc68967021c3fe83738cda0dca245d6a5148502c603087d3010e1bfc3fe90d90f12088423386b9000602c4178879b1e4a3fca233c0870f121ff41108b0288c301843e9888e888b1ff473490d90cda232417b8334877b229c0a195908743143c2978950810f021c1b8c7d3120a2bec79a4337866e5b72156c20f164a248c4d589591d16072c9ce402f805e249212bc8d511a211d44068a52827f045c186412780fe40aa07bc66d0fda232439693d8810f1f4c245808700c21f4c09380f7044606ec0b18c13059a04fc1da850307960f3417a81af064e313c08690a1031e141c2d1863d245a1ddc37581bd15462d8c1d8413f80c206ec6098341087a1f4c16685cb027e0a3c627810d2142168c31e81b128aa03241b789b51a2648b20d4c327035d04fe3498c1308fa06ec21e889f1f8609ec398957b15462a845548d2d1d02165449980a908fe43c412b40f78b9601843e98087024e06a4318813f01ee0ab45d58bd5282a55ec9168b7915460c9c9a1435da4d6221a156c0610fa6021c0938631027e181c07b41a98c6204fc07b889f25c627d47e18aa315422aa44dc8e811ace272c499860b110e1ae430388e917562fbc5e0826d181a10f4aab82d506de454c7b5895b066504fe318889f0d262b5c15a8c1917b62ec42a0839b087a221c53f8a7d1512272c689893308260b5426081450c422c842229020824f021c33685e70bc642ac1d040f797b60e6c62e4087915203dc0438467024e290c497870d0e69049e0308127010e06a40b18467022e1f4c16681bb04461fb4281827b07f2374c19f8e83154208ec09f855527b20cd446482bf0f1a19dc5628771055a1ddc0c742ada14e429417a8207181504fe28181bb04f6374c55489331c060cfc55189b91aca0a7c44f85cb027e2bf4374835d16623af45f587f9014d06a604387d30fda049c44f80610c62119c0d482ad0ee649ac1b89484873730643c08bec855b433c4438e9514fa20346898beb11aa0e6c23a88bd117506a644f868f0d26217434d869d214201ec56b8c19176251245e38c1b110e0cfc375849314fe29f485289b31292083c59241159762227cbc08bc701fa0cfc24183bd1522130c59b4087824e01843e985cb010e088c0b1800f052e11cc1668467022e06a452190a1189e04342d184dd0c7a045420d8fdc835306ec44f850304f60fe46e9833f15462a9455489b91266359409f84eb0a5a16c43228566810f049c44f80610fa618c4230846709ea06a45518d67110e181c3b9926b17e201ec08385170a32575c31e82ad010d06a62338461024e227c46a84750966290c8508c4f03525292259c127113e11843e980610c62119c27a8607096501ee2f885f30a2e01ec8f044f598322fb43c088871d2a29f488a8d1311aa1cfc23a81a888cf1f4c147446180c21f4c31881270d1e1a4c42e8c190f02221c53e8d1318ce1184792868102ca119c4d2978088cf30741ad8a4308ce44543888efd09ba11d42fc92030226006a233ca43175e1c2424c849b282e50ec2fc44618fa6049c3498c1910ba1e04347828f0bce178c85085d508cd049e45480f70fa619b42cf86b7080e118434784f502c6003c14b84730eae2a8c481828f00c206ec33685e70bc603b4271909b0e4610ec9ec82170aaa049a3abc297113a234446a854308ea1d5c1fc44618cda0b1423087ed0a8a24da27ac7d309ea227436944f580c21f4c318866d0b3e1a3c8b1828f0bce178c07680c9213610ec9ec84f501c601ec39a976b154626e46b3836f110e0cfc68747578ae6290a39fcdb5178d1cc60f7827b2f4226d2396c54500ce1c96396815b104912ce2598bec8d670f6c7324677a1564b5c3e845d5855a17c426a95d68b3f42cc31a43af8bc6371427d8731126d062e0c58181071217aa030cda300c2483433f92c7075d1506611847d17b5130e8498af8875f0a3c03083af241912864de87248713019c865863886330e24b168c1c84e321dc43e862a80c315047928061297e19fc34086770b3e03bc3dc8deb189213fc138810b0ba909c638688251fca4e1c2a4827080c351dc030427d8942006a030c541297e19fc3408f250cda19dc13e83190b3e045c07790550f7223a462484ff09864ffc030888713ea29f46898d29211101866118c19178e2e645ed823d00c1130e1aa8fa109861da22cfc5410cee) (ReplayFast.packedGroup 6 0x118a053c8f727fe2b3c6018bff17ae2eb45f486ed08fa0f3c3c08887014e29fc40a8817136e272c8108e132aae083c58440fd860e05a2049c91301fa30441fc81710fda024c080c8c10792199a049c27b27de06ec19f85030f3e001c0ff81630832063c375929f1826045421e85550b7e278443f853b01260eec61f89cd1a3e09241f784111df205140809189133e25820b8c0fd1822244c14b819d2d6e03f42398c11052e2274007827b07f2001c0ff829f253e304c24b81df0b7e27ec4d9887f13c227044da89cf14b24fbc0dd8503087a4204aab83bd1c0a05c40a28815162103f607e8555079212ac0a143c9a7de1fb4489929f0e0233e446083c91e3e130c79144ab8956155444f80fd27de140c3cf8007253e27d4971851509ba2f245e18bcb0dd63d8a28ac8f70a0629f43e488870c0249ac5f844dd91ee227c6898c6703d65e1c6af878f0f165d741c98949048e1d2c3a4874718d20e3a255c0fd08331fb441087070f9a0f26489902912fa557a0f5c8f71a26319c3c783c881fb03f40a1c00724c503f620c8555253e4ffc4fa800701fa2f0c5e68bcb11ee16fc3798ad9154627849f792e281fb161c25587fd0832155494f93ff13ea1b0c00388f727de4b8c07e88870ee6050c2df860110c63a14bc38aa31372278437487450e76592c5ef4143a7fe2b3c6018bd718022eb46ea95ad087a40d466e8e851546452c0a08143028a091c325897881fb23dc9ff89f514fe29f426e80fd136e344c37487972f0e1cec74f908528bd03f647b93ff13ea29fc53e85151a26319c43d878f2f0e357cbae8393248e3a7c7a980d703d6252482480fd0df224822c3c007098a10642aa929f000e4fbc97185031e264ffc4fa88f70a2a1f2430088870c0a16fc27a8bd513f626cc80b843d13822a844da869b0d3a0dbcbc380d116211556489866705f71a8417d4515a7fe27d453f8a7d1a2656b4bc385bf27223a7a20cd29f13ea001c931891308321ff43c4850f8dfe5864766441983be001c9f784c511ee4b8c28193ff0832143c4db888727fe14042df860113f62fbc37687150ece2f82287d2e30a0642a2280cbff0f022fa220cc3c311ee1d0c9ff8a7f14fa344c63397871f86357c3c7841910f6491c59b86ed146110669ff84190b7e27ec1a386be8833272c9ff8c0317ae205c1a3894913f631a4310841883bf244c9f786670d42021c28081df0be1140678f880289eb4d245d944dd913e29fc53e8d132b5a234c2df95eb28bd13165e086011785130e17b8f4f0fa25ea42a742c98e0e20843f68913221e3af479188cb27b216ec16484b38f2226fa255d3ef0a0511a660186ed17fd119e0ad86a70c7111961e18bd288c30f0c5e087811791111635090a088430d6c9d6849910c10ebe1e683cb035e0a0417a437397220a045bb43718d660a0480942f385e62e0a19ac89f0d36161c31243198d4217c2179c28117390b7626282dd09810ad60798ad884af126420d88350a323554395422b8786393a0b2c6a7002904ee0a98638822b22844e940f797260a045e040b78d8613446b6916f13a5029e6888bc31546359c443846307b20f3c5ca872f1759021e35086670c69001e1b8800680c329047e04007800e1f4c1fa40078fa6021c255800718221f4c16680610376021c05387f31afa1c0405b8c13068210f4450847d01ee48b455089cb08220aa43e887cd1e9e211c110873909f6153a07bc061000e06ec05b8c13087a0d043e98087014e1c043f98c110cda11148bd8f1f08d213e407b90c505ea063c23e88a1081e164c4e0880d13964fda07bc7010fe61e5c3cd910d05e2054c5a586392672260420340b78fa6021c05387010fe6001c60882cd00c206ec233818f01ee290c13d833f10460bd43cb910d0e7208ac27d8f252965029e0038c1100c206ec0078297113a029c609834108fa02dc0c78543247a1bcc81a95791546278409d852b0c4619b403340b7800e029c6098c1100c206ec04387d3016e04541da850307961db417a4115859a1a4c37f81bb0ffa43647348789040e373c2de847d087a0d041b69409136a0cac6898af710d502de2228086814f001c6088297113a003c11187d3059a01840dd80870ffa119c0c785430de602dc2828aa3154239e452b87af0a5604543cb80a70442140c1e68735035d0456003818f0de601840dd808705ea1dfcb66874d04f6141c1ad8c4f16d632f418690f4814f001c60887d3010e119c2a1800f052e063c379889d059a1ff405b85051542295c3d7806103761e5c11082f1014e045439a828e822b30442828aa912662a8c74089b9053e0fe413d924b1c060cfc1238d65181d02de1b9808681630d04223816f06dd001e3e98007016e021c05889050b363b2c50e8f250cfe0bdc17985bd12e621b428088312de60054ae78cc0816f021c37f80070162241486c87a081631ff40434007816e118405887d3022a423404387fd00c21f4c3188165136a29f444386b9051e1dcc0038e1304420bc410391e1294e1cea0b2c0610fa6021c0b28693113e344c91683191f861c043178b5b189e5b920b2c631056a2f6c371843d000e221c3cb8a7f14fa26dc689836d0632081c8864115816e118404387fd016201843e986310e2619b4464843b1e3e045412b8a7f150a2a240b289b7139632a44998bf917ce56ecb698c350ef6))) (q (q (ReplayFast.packedGroup 6 0xa040d5800b001e0a5c28a81de8503001c00b80bb02c603440c786eb03fe06ec119829f0446108c231877706ee148c12e833f04f60a0408683ef05ea19346ab4523800e005c0dd823306ee0fdc291836f22f226d42e689b28a47005c2ec85cf2426215a28ac007068216ba287c65b1b31036600b845b0cba03648bc440d88b2085c1734403802e206c66440bb800e034405d8bad17fe301c6fe8c010eea1034604890d0a1e36bc35f801f14fe100a287c3cf175910366008bad08c60f3c0038017180e23bc3ba8acf0d8633a453f8a8514fa34dc00f83691952344c63391df17ae300c6cf82f918ee4e6c5e1810d08190be600b8167128e116c7c886a11a761c9417c40bb800e005c06880bb0356002c789850f185601dc28a88fd0e811456003819928a60d0400c8bdc8a1f005c06880bb00163c4c0d585bf121a0664a4784ab00ee118c35e946b1b5e140c97186bf23ce11242ed8884817702ec44444f58c7208960aa8f910e4902ee25580bb11de27ca05dc0d1267e523c25584f520fa29fc5428a7d003e32a46898c6708c6180435f8bf9002e34dc98c91df291e29046d686eb1b3e31dc9cd8bc1021a10841f780bb044913d63008bf0881b1e3c1f74225802e19344778ce91db629fc5428a7d0fc634dc6548d131b3e1e3c98d8c7681a3001c00b840d053e08cc0b181bb03fe13d40d5800b147619342df800f052e11cc60982230846112445b8a95152e240c50987230e3a177c10782170a4e148c06c80d1181e159c11244f5802e001c20681ff0376058c119846309ea09ec19f850f0f22041c20c803f001e11cc1f783770e81143e0b184f505ea130e003827b182208cc14f84c289eb001c00b822304660a7c193810d05ea0fbc3c2864d06ee355a261c3f91a0910361e4840c8957001c2d4440d800e118c361840d159e2eb45ff8c09180e0f3c4778be90f0233a453f89b706d2007c6018bd7083224bca7b8a15178510360038463081a4cfc1e7860108322fdc5f78bf915962e4c00b88ef0f0608547108a7f148234dc4db887523be4c64933970f15fa1dbc626441990421e441f286cd0c391036003801708c64cfc3008bf717de1af45fc80770dda23bc7268b930f220c9c0838bc1007e0cfc3a083ef8d4217ca1e4c90d03650eee0038017185601dc62c4017800e005a1d9c8a3102a14cc6bb884b0f5d06a647a8697102a3a520c3c5c50b8e24745848c0f0352061a13fc99304fd0e4e4a48b2509a10dce19188c71d250d8e20382c885f758a444142f98c8218e2179c54d063d0b263ca863902b60052120cbdd17ae382c5ea421b8c6a18e45ad95d480872d6c31a4029960225041d48b05130a0e4c120821a800f001c021802905dd07d6849876513f500a601480438086241c57641df8f52088a0d4c6910819067635786b1201e50b2094c483113e29fc53e89fb0dd607aa080c8211bb9009e34b8699004d010e003810103fe010c253411583763044166847d000641a40d44101808600a60038c96804f01fc0e389af05b900960148025004e4b0c55f40938ec20052043c3f91df9010e0038093008630440ff80870fda04049f78163037610640c786eb253e304c08a8341087a0eec2df911110fe0bd468f82811c0a06ba043c007008607fc608809312260a5c0ce81df031e150c043929f182604a434786e108c6075463291a6810f001c0ff80870765077e0218c11052e067400381ff01260b242df929f1826118c9f7832703760bd40ef91a902c504a62df82970de611f444e800f053e07d499188d90c9e0d341a78aa114ae04a2043c297031e1bcc2a1889d001e4fbc0dd8341087a021c350852b21421ebc0d7969314b10b260218c11052e067448982fa83bf1bb4812416986b61e8a021c00724c6024c02181690c020b24302810127de23dc0ef836305f209b41e7888705e60a043ba8b8083bf024c02181690c020b2494f83c911ee045408093ef0f3e244c53f8a8514fa2a244db89cb1952344c499878f03be1e2c76a8b0513362eac1e7837308fa07c21b9c9b719fe290408a860517ba557c3ba86eb06e610ec0a182152aa2317a1e4c7ed0777199c8d342f989ea1702164c419008507c61a0843d232e384a0efc8f72c1a2f7c5da8b3711a60c1c16a416982024fbc3cf8007175a23dc1e78bff03be30046fe8775110e29fc53e8a89136e272c6898933253e04545eb847d068210f4709902122de555c1c8816883bf001c0808bff27de2eb416497bf259a2f5a080c7ed122604020b4c41106de083c057862102d633b20a1c9b72eb227ea021c1431226010c3fe81f102d24a7c00388f703be4fbc2df860110c61afc91e8aa117e22eac35e86f320410aee5ef877b17a9077e47b804302d24a7c0038c011baa34445518d6727de2eb41e788870ef62fa20b8c3d905f105a63c489130ffa143a021d29f02d2010c049800711ee4fbc0b8948f0b7e23dc78986010c0a077c2e08a7f05762edc8108be08577203c47b8a8514fa32a46898e3f247a141c6278b7683bf30bc5da86d917be4874443417197fe30045d68dd50eea0f3c76f8d1082d3024c00380a78d420aea021c093000e4a7c2aa93ef27fe0e3447b80a70b7e05a4474956714fe29f44e58d130086309c5ee8bb32bc648f421e834120421eb42084043936e16fc98080430dda15c499f4169864e) (ReplayFast.packedGroup 6 0x1c1c41087cd0f964ce439489be88b30104003832d2b691016337836287cb001c83d432d80f209c635082618cc6167a0b2c82109ee1c648878beb02ca1322126c0072b6906a67ee943a8253001c00b8c2b110e29fc69b88b108b229f46898a571ef2196432b8adb03521b5449d86f50ce103ce47480170b96221c7bc8a7f148234dc92d91df116203cc22d863f144e24f410a860713d23d1a079c01702b2499c5cc4041809604a40208c2d2a8e005c1898bef077634dc3068a0917020c9c5e44041825203cc84680070096010461d8aef188201e42e586c317f21e04443836914fd03ce094804b04e20cb4443878101e6005c5f6828f0c8e0c9c42d9777178103ce00b86c3065a221c3c08271025209b402580790b960c4c03b8bf308a631640798a95120626e413040f3802e31645478d130f1e114c54a89b9182a2a6c4998a9714b61bb411c8975134e093474580590a5a073c66887b7023e205c40a8ad500420ccc0799288865b001c00b82710252012c53f8d370f220cb412d8841020a1f54383882107c7219c99c87ca865b34dc189807718dd0c4e3c895ff104232041f286cd28765fb499e85f2862335bc5e04271800e04a4188800714fa344c13980070f2209c46108dd3245a34a42408bd117ca11d4406835b04b24ca4366856084e3001c3c88270862309cc443427197ee09c4347852922cd09c600b8007110e29f468987911d2a36d446a880d17a211d4bef8f330d9a06142b9943a8253001c0258129185630b41388c6f05ff2a546b388e9110d0b2602b8211066238d41ba84c7068a073c9c680dc84e323a40038c2b00ee208438387d517362b6c03c88870b5a29fc6b38bdd1a6e01d43e5885705be35bc320847517920d6c74795a48253012c03c81290d06001c6208ba5238e29fc0f4cd37148226dc0efc215060904a602581df025223a40f4426185a2085c784937b23e603245168722849b269c50c8afd1d16072430742398f1e20ec596848519a507a600b888729ea29fa094c00703be012c03c8aeb0d0a2e8cacf87bf110e1284374887910f6229437686f10dde29fc27187fb104226dc75480c9087605d40f4835f0252303475e8bd115fa0d6c48c80cd17121d6c8508c4f0a323e4c31e41e9800e078e2758bf683bf012c0ef88e9002e1f843f1888714fe29f45448d67148234dc4db89e7003e344c4998947004a25045808afd135e25dc4b4845305be215c3c78d6f08ea12143238b050afe1a6c74a858b03c62e3c5c88e8b06b6073c08b830d0061078e00b82151cc20db4202887d0c59077e0038017009601e42e58aeb0d0a2e8cacf888706be29fc5428a7d150e2a241fe8a41136e279c6a48d13147224cc3c781e903be078c05681cb02f21a4c18941df800e4bd40ef964083d3005c02c85630aca157439092c310f21bc437792650c5625b4055892083bf001c5d186850faa0b443ed92f51bce08e461c8475047616d43838821243e4b041f140ad800e005c4438a7d1a261e3c544893314fe279c4db8a4115d6077c0f1845124aa39841b68721015a05ac0b7887d068609c42608627099a121434d8e0e83c7001c00b878f15d62d4457e8b2d2e3620ea0efc00715d6077c0bcc17702f20dd20efc7990cc1012e025826d03be2ef45d981e92c6a078c0038017174e2ecc55f8bbb110e29fc53e839d148234dc6898c67281a36d44698d5f0d1e20341648f790b064c143208ba90c7205541968c990ed61c7a0f4c04b04da077c5d981e3000e005cb1a8ba7177a2afc5dd8743110e29fc53e8d371a26319ca068db511a600f4347898d0be603ec98b8395062207a4126404b800e005c5d98b8d238e29f46338d1314fe34dc520878303be2e9c5de8abf177601e42e5804b2c6a50346da93cd11a6357c1ce868f101a0b247bc88b1260a190468a863902aa0cb464c80d1160213f413082ff06c50cb6374911b1f2201d2164c017101a01e46338d130e861f5403b87d70fc21c1c57e8a65103a0bfc92392e30afa19bc164404b800e005c5d98b8d238e29f46898a7f1a6e29043c181df177a2afc5dd87432c6a49d4a06804b0f1e1a246af839d00262eac17f8b37128a1bb47198afc86270c4c303832c83bf2ecc0ef81e38f022eaa0efc007002e2ef45d98abf1776221c53f8a7d148234dc52b940d03be09b4bdf8bb7223601dc76492e91c5a32640bc8afd0ed627c400481e303c226cc29b86190f6d077e0ef916284c3001c00b8bbb110e29fc69b940d02b22afc7bc865915fa2c0453e8d130426295c5208bb722d606a42848b2d090a1eca025c007002e221c53e8d131762084c5438a3914fe34dc5dd804b0d26120469480951a760c4c09384b52269077e0038017110e29fc69b8a4114fa2ef45d98abf177601e42e586c303be3de44588d1504c203443748a4284c3001c0bc8bbb1a2a50346898abf0ca22bf434481851056005417f8261093220ec3ac83e30f262eda0efc00717762ecc4438a7d0faa01dc3eb882103be1c643d341df802e344c5de87430f1e1a240c2801505fe443c59b847d175103460bc871f19320b8451340bb802e1c6a048c017197101e604881ff00f2129a048cc9700f3001c06880bb02c606ec0c781df0a06088c21184630eee0ebc12e886106ee024403c4281800e005c119872318a615620efc0d10176063c0ff81bb02c6)) (q (ReplayFast.packedGroup 6 0x2542079c0072bb62b64079417983be005c3ba888714fe26dc22d8d3b015a08540bc41df8eea221c53f8d370dd629040838a7d1a262a146548d670122121c62a41b59efe092426c41a7802e1f8432b8f7882ef19ac3f7872c82eb101c2a5831e82930d8c1128ae481f3001c00b8c331b3e25244c5892913f230e4a9c8505049638da023d00f0b721b02020c0171a6e23f4458403d9a62001c00b804700821b0c00080790b960ddc01e87750dd6221c53f8a411a6e26dc6d6810701f22ef400f869518b2215c5f387e10c8205241128a2708ce18e47bb88250d462f4c10680148293005c3ba888714fe34dc62c87e1003e2f9c22986eb1482041c4db8947127a0c141078b2513f60cfc1b58bd30cf606143b1811d904a083207cc26d015b005c3ba888714fa344c5428ca9080629fca4f86eb148234dc0838a89126602b455a8487073a12c416e40ad802e1dd43758d9f0806024403f8457135e093c69d403d800e0ddc0238001186a02b400b8001176a114c56f86c300f2172c69b801f1c5e477c6378ea117be30bc3ea87e10c8200f45138467044a1cb40b38177104a18e42be806f0fea1a8c44092032f2a2f2a01ec001176a01e4a4780171a6e477c56f8c6f0fc2251c493896f007a29a449e8b01136e114c92a8e2f003e279c5208887060a29f45448d67041e344c4998c55164a02ec24289fb215a0d1409e869b002e221c74a8a7d27a6344c0a380f90a5e18b2083c0170fc622c4170871e820b005c3ba8ce914fa344c5428ca914fe23bc058844d1f5502c600b8d3711de595c3ba86eb1b3e527c63b8b1515d102b653f948f110d011e0038377000e00046198775188201041368079008e001c3cf8775110e29f46898a85195229fc4db8a41177602b405886630d4213d402d40b1802e001c37587751b3e100c5dd8aeb0f1e252459289fb067e0d140ec8c7517ed02b600386eb0eea2bac1a1820f004230341b68ce10e4205d45ec4047800e005c6208887150a32a4a9c94ef0ce501060038377015a010400093c100f2430453f8a411a6e26dc02381df1749011e02080ad008e005c00090c114fe34dc8ef93c1148236b4544893314fa344c5428ca9003e01e405881e917220be422980bb012102c65ce81491d4102b60208001278201e455f8bbd176a2e346748a7f150a29f4520949f1952344c7df8e4904e2013e00b8ce914fa344c477868b15fa115c7d54047800e010400086c300f2172c0238377009d023e59289aa809f01dc78993c12182393453f8abb06d22e7a023c01700ee00049e08bbd176a2edc5c6898711de33a4a558e95040229fc53e8243047e290469b8a571a264eec53d8f7119a23bf41ff89f68083001c1bb8007000230cc3758c412b3e2e8c5dd93c10d8601e42e590c10f7e29fc5428a7d151229044db8d491952344c4998041002e001c3cf8c331746567c6ae85630dd6367c20187d517761b0c2e5804717ca013c3c786630d421c9431c404f9252298c3f3844f06622ac478482c9023a0a0a023c00715d607c485c8b508083001c00b8c33148235742b186eb1882367c201953918723a5446992a5034e02b42684001800e00041d38d31000e0ddc000c0012a8e00040208199000e30ac51d8bdd003e29fc443877317de18345c086ab0a51009600b8007011e30e2000c047000200943b9804100f220a45699329051e01340718f432896013a012c0b1000301e40208001004a1e0402381991052002c51d890d00ee2f543b98ad50192179c2f4937b067221a49949240804b1b0c0128198808f23a402380b1800201044438a7f1a6e005c0d5800b0209011e47486c3000201040cc8079004b172c4438a7f148226dc00f802506d2002c51d8be08003001c020819900f2002c45280471a6209cc000408f94fe29f44fd8571067e023a000c017000e0004610826d001630e457581ab110e29fc53e8a89148226dc499871d0e3e1fdc10780b117ca00645e8833f1fd627ec59281b508a2078c49e40b1800e09b40058c3915d606ac2b88b2513562fdc275843d127a02c47454001800e30842e58273000e005c0058c390fb61f641368aeb0356221c53f8a89136e24cc0838be500322f4419f8feb13f606d4228893d164a182c0004107800e221c544893314fe26dc53e800b18721f6c1368aeb03560d042b8843d1fd606d446d8bd0808f001c020800b03322e8cacf8685020e011c0f88be500322f442288f2683e3111c4a74047800e005c342819900162294acf8ba3238e29fc5208721136e29f461c87bf0fb61f6457581ab00f2172c493893d12b227a40f8801917a20cfc6ce8feb13663424306804683e3001c5d191c705da29fa083c00714760d7a079c007002e2f94aed81f080830104079908c809714441f74041800e012c020832d04b61e4414781070a521464203882d066d05963c8825902ca20ac4328337002906fe5e3848305bd065633186df2be218e20b2c35b02b6044c35b849b2faa06fa079c0410659016e003801715d62f94aed8341087a065491e916f1abe0c0416a80bb09820c1c68389a70666015c02d8d65210612da025c007002e0104025807901e630ac0b282ff18b111662418eb082cb001c615816504b612020b2c007185601dc3ea8b9b0cc6059447485ad17b903ce00380790082012c196825b08b203cc240c7d500ee) (q (ReplayFast.packedGroup 6 0x1f8c3ea821301425af4176808b038e2c144068afd00fe17f454d85ab1266147203fc41302b221645804005837608cc60980050fae203c03f45db8c520bd20c3c01f13821aa43a38080802f005c0c345d5802e35da0fac01703e9050e00b814283d7005c0f54493802e124a2e7c0170e8110ae00b842a8b9b005c32544fd802e1d3a095c01709f9001e003812a8b87005c4a345c1802e222a2dcc017112116c600386108b5f001c2e14191800e0642045c01701150ade00b82b6854b005c1524019800e006212ec00704b906de00381b68b5b001c8cf40d7802e035a2d4c017288508f600b823c8b3f005c5044071800e01c2257c007095d166e00b8eda8947005c2514595802e35a22c9c0171d91162e00b94b48b0f005c7bc457f802e491a2b8c0172735159e00b91d88ac3005c6b64559802e367a050c0170141155600b9218865f005c1974213802e084a29dc0170f1514de00b8d888a5f005ca964527800e5902291c0171939144600b909288df001c237446b800e11aa284c0171a75141600386b4871f005c1c744f7800e4eba27ac0172f0d13ae00388a489cf005c8bc44d9802e5312266c0172ed5132e00387c28993005c74243b9802e0ee2263c0071a8d0e7600b839c87f7001c1fd44b7800e54e21f4c00707d112d600b8e948963001c3dd44a7800e57d2250c0172c8d126600395da892b001ca6c4471800e1a12236c01724c90dde003837688b7005c96c4451802e4c6a227c0170d91111e00b8b20805b005c0164429802e49ba20bc0170929104e00b91de8823005c8d143ff802e31621ddc01721dd0e9e00b8de086db005c6af436b802e42a21afc01713c10d7600b887e868b005c4d94343802e27ea19bc0171f790cb600b8fc2860b001c7d24301802e3df217fc0171b690be60038aea85db005c46842e1802e234a16ac0170f6d0b1600b862a8583005c209428d800e30e2139c01711a9096e003825a849f001c5e84233800e08ca125c007177509260038b888487001c603423f800e30ca106c0071841080e0038c408403001c5fb41f1802e105a0f4c0170821078e003846c83bf001c23841d9800e202a0e5c0071855070600b88b482f3005c457416b802e1ec20a4c0170f5d04a600b88b0823f005c45b40dd800e2e8a069c00717c9033600b809f29822a848ff916080ff005c3758341003e11243548a79149a2a841738d9f1c6e100c929820f223d001600380170dd606ec119829f18260d0400f8449149a2a846cf840324a6252403f8b0512ae268400280cd116210a41738a95151e46244f089c92c3e05ac68440cd802e11241a087e30042216432c8a8f22f236244e4816b051900160038017046606ec6098449053e001401088b108520b9c54a80cd042e240c41c40218fc63862002c01708920d0432c80d322f100060038017000200146128bb318560084005807711fa316454a8d6706b9023e0038c2b18321b6c7af4021800e005c0028c2b2a4600843618c2d11de00046128bb315b6023ca078f13184e01dc1dd8a97151e2a6c52d8d1312661ebc3c5809f017616244a484d10a6a187c09e89b2811f001c0028c2b185a0004612808f14fe49ac67440b396da047ca2b408f800a0004612926b000e00146158bb3003e2f7469b8853185a31bc2b28641136e1e7c03c80212a4623bc56d82f91ae60b8c649403d802e23bc6748e951ef229fc30a87328043001c00b8005185630b44778001184a3064a9180210c8e0702010c007000a30aca91800117663064612926b000e005c6158c2d11de34ec01086410d8a1b2c5ee8149179100860038017185630b4477940f184e01dc74a8699025100160038017000200f400281ab0042351c6198c1b0c8e002c03b948f1ef10086010803d00af001c1d34021800e001400586eb0eea06640d5803d000201e42e5888714fe2a145448a41136e32a44998dad0042308461c80250fee21f402b8451039619f41b684c7042a083c047833280af001c00b81ab0eea221c375800b004a21f453f8a4118721fdc5448933150a32a452b89e7136e29f402b8be500322f4416087d9127a2c9410782471eb61e944a14057802e1dd421e8e130cfa083c0c38b250e2e1f6449e40219a6e01dc7af83691839001601e80012d52005c003803d299e000403c85cb0eea221c53f8a411a6e36b40028c41177a308c00f8859034e216c34a8be70c82191c11280670c721534ae68407000e29fc620801f17ce114c57282c517a610e423a8844800b001c00b94cf0eea221c53e8d13150a32a453f8d3714821bac0028bbb1762041c10982030121001600394cf02f2308400280170eea221c53e8d13150a32a420186eb1b3e084c4a289a7160a27f44a48a89126629fc4db8a4100ae016422881cb1d1608546f88d5d06da1f9c09e84cb1c7d001600b8775110e29f46898a851952100c3758d9f04262c144aa8a89126629fc4db8a410b9600142278217277e3c24754834520a22ac2002c0170eea221c53e8d13150a32a420186eb1b3e084c582895514fe26dc2e5860b0166001406e80208167001c00b8b890eea221c53e8d13150a32a420186eb1b3e2c144aa894918ce2a1c53f85cb03be21f468487fb03b2120c46980b31da107660038bd1233a07620efc017000e2c0452089fb067e0d1409e8bd11072139c627855d0a0e) (ReplayFast.packedGroup 6 0x21020f7c001000a06fc12d81ef038e308c56b820d176200143a183f500021c4c5ed8541003e0b7c4eb8aa1137209cc22c828f0d1e42845e341c7992e42240e383e484135db4992903d2081071e000800521b206fc12d87890dfe373c41b85bd038e43544068eb50faa0acc71141c78c8e1a4c12d87890dfe0fd40e381ef8f12436437f8dcf0052154c8178b02838f34547d98eaf101a36020adc82114d9009e3c486ff004e04b435b815a837f000400283f5037e000c0cb86b8837f325c002814f8002436437f879b0cde1e246e78f43080e00540a78638836f38e457e865102f1056e0ad8cb7003a15420cbc7890dfe178458141759c2e2a2c8294027844a009a04ec52707f5009e572817501390016002802705dd02761ad8ae506c60054182849b0865009e64b800587ea00040028233053e06ec60882cd031e009c17a800318260fdc020827b06b608cc0b48da90d26191c2924041848a1f02013c2cd18220fd40138c1304b6063c1668c1104660fd40148297001e150c37983ff1d6a2a5c5478a5b1a26052404f80870a561a3c1ad831f2d96146a014c7970fd6262411084fb036d009e119801f1542009a002c3f5000200140208c350406308c5de8ba50962114c0b8877d0a1219643238657040629fc69b83ff14fa319c5428ca9136e30d45d2877d08a62bbc389816917f22f4c19f8a151eb2065c1048d73059e00a2020c3f5000a000c0208001013a306c5d8820d15ae2e640b88a7d1ace344c0df853b06b605a44f78da9183902761fa800500060104000803104b60fd453e8d13013a29f468983f5038e05a436986070f79071e53e8d130d261004176416986b6290cb65870329be0444324409d97f6203417682e10d1e1a4c23a822505e610b2020c0010e262ea40698d15158e2f7c5ed8b910efa05c42848a7f150a29f432c8657136e01046548d130a7627745f08d730e02331471a40978cde01ba018c8870c0e18fc3be8bf0800b458c126908d0002096c0b4800507ea1ae4018809715ae06fc37193e6812f13ec27c81b7012e1f546c9809d0d26508c55084cc812f13ec27c95cd0f2e0bc47cd833900de054404b828e836f57343cb87010fd60f8c3cd82f1104a05440738e6a82d300043cb8159851e313c39a84d5005d02be3058248813b0554337838881171e5c6c9879b05e2109a018c797051e00be04e8b2b2ec900161fa801f14fe221c371860717f22fc40c38bc080030004698800480030ddc045802f0ee6000460880050376058c119829f07ee056460980310466304413d81b7001e0ffc69b859e811700bc000808b02c500be1bb800104660fdc60880050d8606ec0b1829f00f2172c057874302d209ec1fc84c3067e1f043fa82df05ea33644818e810f22083c13381b7001e0a5c239871d06d22d344eb84cf005d06de14f823319d61f020b4c001000a0a7c1198163037630441fb837702b2304c057803186b61a240b48185083600c400a85731e860c320d4c84d0dbd0476386854e815f00040c7829f0466058c0dd8c1107ee0ddc0ac8c13000a01e4057811d05ea14bc0078a4307460b5a08ec29f0466058c0ac8c1302ca063c36185cb084206bc08e800f052e150c20682e706d228f466781b7041e2a8429982b4823b0614412811d2fda550400a85f10b3a335a0b2c66300871a840218318815f0ddc6088233053e09ec1fc84c3067e124c3e087f51086336412380af042e05942e28b25123226ac199928913ae34dc09485c30fc22bf20b2c663109105661a0801f08fa275c550856925120b8466c80bb1a0e0c1c10a8217250501fe34e8568800b015c00082cd046600140d586470376058c14f80790b96002c00784730a2a164c22d8a9b0b8e171449983f7085214dc10a821705590016002825b000208cc1fb83f50376058c0458159154234dc00f812900fe304a0acc00102c600140458c11059a084c12d823307ee0fd40dd8027182601fc1ff8a95153626e4740893303520a5c0ac86930d2e088c3c282f502ca09ec1fc81ef010e0cfc1338fa7162105660ac85da83531d0c3b98233053e46f4314823b01461f0413d407f8faa01fc007408b8972063a002c25b000208cc1fb83f518220b340dd800501162a840d4408b82c608cc69b801f095e304c04582968353000416683f504b6001460881bb02c608cc0138c130116003c14b84730a5e0ffc16182f5153624cc0ac86930446059438283f9087d05663c882ff04e60bb413d8475101a3cccbef86cd265215cc0d4408b84660a7c03f87d50a5e0bd43c897bf237a09ec11d87c080ff2084383910f0f960f8c99c84b2804f084c119829f0682007c91e847d22de27044eb859122562db41b2826716210016000823307ee30440dd816300f2172c0c7800507fa009c00782970a8609741ff82e70586333c6618a95151e083c73c8d13080627dc04f402784660fdc60881bb053e172c0138aa315422aa44dc8e811a6e24cc209815910b2215c49386410c8e25641b1822515ca09ec1fc81ef1f4e11fa013cc110466028410980270a5e0ffc17382f5152a2a6c10b8e791266100c4a289a706663a2c94481cd08ea0fe40d7835b2759009e6088233053e1f8c3f0807f0d1e1a4c0bb82250c720c7c320866f0a9a152c750806f2b9a2a5454d92031cf224cc23a841b0806130c013407f8fc2))))) (q (q (q (ReplayFast.packedGroup 6 0x614000837700b61c4c0028115013a33a453f8a7d1ace34dc4db8d130b86114c42983ff0a763054320865113de35bc2f38d73171e03241088374800b000c006818506ee000400280b30b5905be04681130936406a006c37700b6000c000800d186a080c5de845317f21dec443850914fe190432689b71812083c0b6c5e701921412006c02b001a2ed45d5877b2682092c6748a8519522ed41bb80030002078ca2f8bb71d2212d2006c37700b6000c000816f001a2b7c11f8bf1173a114c8dd87870a12359c320864d05be3004107969a801b05bc1bb802b00b6000c000811502ea559c10080dd013a2a1453e8ca91a2608241ad837702da078c25b828d05c211d4006417582ea118c08a8ce914fa344c53f89b71a6e359c0f1845310a614ec60a864113de0b7c10796ac83c71fac41281e317d6039ea10942b0ff2039a0bac3770d86045c0ba80d90c9a114c28486011f2d05d61bb84bd05a205b422981750ef633a42848a7f14fa19444db8d13182a14ec02741e38e02209475e416d897a05b41ad8c4f214204341078da90b4a5fb436786d1268905be001816f17e231ac00080051b1d05be1bb802b00b6000c000816f04021dec4438a7f14fa2a244db8d13126614ec3c7868b12ea269c0f7826d06ee1b0c08b8421000a149c127824305ba0cfc80a81ce82df03dc23180f7000205bc059c0b30c1a05d65658bc10906114c1888d6710921f0467486410e8e2bca059c45316f22adc5ba877b016621220b7c20f0cea19e43cd94df05ad03de0008421000a02e42df86011596210c5e040b997d202e43bd914e800b1e5c002802f0cea19e427c808a81e7013c58285630aba25ac23685de81b32b3c5ca84530efa05c42848a7f14fa2a2432889b71a2624cc29d878f0592013a05ccacf1ade2f0a059c6410a1100ae02d80030d8600040158233053e06ec608818f18260d0400f844913ae2a841bb81e301b211f48b7878f247a07fc5b68cd928ae12fc1c885430192081c0b7832b1a0e2bf43f5942105fa194415489648057016c015820304960ddc11f82010ef6034c4438a7f14fa26dc4e58d1328c63b54079878f1e9900ae015864101662ed45d480b9175502ce0158641016630d45f38bf901731dec13540b391de00ac320805b00061b0c0008d15074a142454a8a8f15321dcc4dc8d1319fe0aec1a08d8709ce081c0ba818708c6363c05980f71daa1dec417869d0171061e33c8cda82eb0d044e48d130dd21c0416b8345105e537c31089f529d902e600f8aa111de518c05c8948816723bc08b8605016502e64ff895f08920d04363860f0172170437b85cc8057016c000871306ee00ac55f8bbd04962ed45d48bab0ef611f4674826b14fe29f4544839d0ca2051669b8d13126605d4982402b86ee00ac61a820317ce2fe400f877b234100ae1bb805b00560be411f80d3093208041a0877b110e29fc53e89cb1a26132c1de8ed528c645bc310814503ea2522015c377000600ac35f801f08c629fc5508ce91b1e1dec07b8863247903de00f8a7f19d21dec3be818701ed00ae68a837700b6000c00085e70192083c97189f506de139c4da8d1f1a26272419686170c2653b41ae8bdf158e00ac5df420f89ae0c52104c601048507be30682488287218c3008dd48167007c4eb8341159e2dec23e80b280b7000c02d80010dfe1e240a186a1084a118c1f78663168e18e20a1d527007e0fba02dc14304660fdc1bb818f182206ec02d80030d8600043508209052e003c2a186f307fe053c54b89d71542296c05d82e105da052424281ee829f34dc52b8179029219042904143829e498c0a1814f2901050e1bb814f000600043898143180208fc56f86a10c0a2e0c850969b17960b7c3fa89b90bb2116418188568287053c0cb80030d42083c0a782130c022fcc23184530de642843de8bc115420cfc0a1421386ee1b0c6ea94e708a62fa43bd8ce9096a2a1453e8a891952344c499936f0a7602ec268420f80b6000c00082098fd6089438083770d4218e418f86410cca19a4019854d0afa0afcae6880d104a168421c843b08ea126c579879b0139016e0a78379029e000c361805b0376063c0ff80d9182507be2c484d0837f190408740d98466007c55089d708920d0414f837701b22d1423e923d017613041b6881b0789016e0a7805b290105d697a8ad91ae5016e001814f00b634541bb86a10d8605d435f801f154220bc23190a1037d016e1bb86a10496090c02d826d0c0a02748508248837f007c55089c106820ddc4fa81bf17960db42bf857109a1071e5ef8171172106fe00f8aa113ae518c05d8560821f1a841e9863516b615342fc8113021e505a0bac14f02ea065e255824282eb00040ba877319d229fc00f86be82eb1fac38095fc829f059400141158efa1dec5c940278d42086a002c16d2cda1e5c178400382ea0bbc0ba82cd1822000c34982330c8e06ec14f8001000a1e2437f874307ea1c4c86c83f704b6215c2358a95153620344dc893308b2082413d400382ea0b3460881bb053e08cc002874307ea0004389800303fe195442b8a95153626e4499845904f604540138c12800700040ba800507ea053c0018197182505d664b81bf038e08345d8845318462b5c00283f500022fb40f78b9902ea1e1c8dd8c1d0a1229fc53e832f0ca634dc689883b1c72) (ReplayFast.packedGroup 6 0x2a146548bdf177e2f9c5c88bdb17ba3efc18080a118ee196422b8508815f0fd411f80d30406072c106824f094e1dd44438a7f14fa344c63382e124a6182c06b409584da0fd403c948f0002110c05189f507ea221c1358a7f14fa2a241ce8641148234dc68989331b5a4c1425f84c125ea15945808447085d022e1fa888714fa344c0458c2d18322f242468d2881170fd44438a7f148236b453e8c671a262a146548d370116112c22680af186a2f4c61186eb068e069c04a81b5068624f44a08b2514d20992057c3f5020a306c34983ec81470fd4051823f0406072c10686eb0eea221c5428a7d1952344c20180b1015202ba058c20301a6221c53e8d1324a62a146548a7f14ae0e34136807f01f1028e051828f015300041b9946e81470fd4136948f110e29fc69b8079260a01fc03b408b87ea221c2848a7f150a29f432386531952344c60d8ad7184602c460c407f80020f7c1a98fb11106464483f8755282e0e2c063818103bd01e65ef8ac717ce02b45ee405d86ce0002026c655059900e6328865315fa2cd44cc84a080631a84019832109b500a6248807e804b0afc019400388ce0f4c00a40018002140c00187430b5e00940dd83f307960f344068821105220ac17a80a3035e003c6088fa309364cac60940258002140c0019013064e1aca001c0010a06000c0cc8025121a0f3c1e6946b035d009600085030006066431883cb05ea0f3402e81ae800700042818003004a08cc0dd8c1106ee0fdc1d783cd016611140d74025800600042818371079e0642001c001000606ec01283cd035d00960188003059a30440dd823307ea0004281802507960fdc12d82f5104e02cc609802905dd009601282ee8063000c0dd80010a0601e40b1828f18220fd41c683b5022e04348508c4f06ca168c012863d011a06c40de8133228241ac1d89039203603b41ad81fd04da088c5ad85b1102201b42bd9371052d00968508c4f0b460e34608811706ca08cc1da840707960bd48ed8da10bc6304c320930a803f34dc87492530121000e31880018002007c3c486ff000620a46e78025051e5edcac181b91a4d0096000801f0f12000c4149041007e349c08b8001003e000c373823b004a08cc1fb800b001e0a5c0cc8515053e06ac02b83ff08522a5474084a504f600e4925839703fe068c05486c70b9e0eec2b7895c803f007c026828e803f000c0128233033200c44868a3b28d6304c13d801f08ee270493d8e1e8063000c0058025052e063c379823307ee003c0cc85150356000402b82cd0b8210a432381ff0192179c2f484fb09f216c439a80692f92060c01880b8804b000c6988024809b34c40014025851e009400184a5192e00e60008003105241043c4803f26520134046850b19aa4ecc071812e8057191c5fe4025851e000c02b8199001600940458039049e0a3411f80dd067e1df41228171150a29f46548c6700563f3201cc08b004a015c0018199001606ac05f957d00720cfc22996670de617045fe8b950c8e1df428440bf8116009408b80030332002c0d585cb0da65aa402b81152ace29fc69b89b71082170c05f833f19fa2d7c65889571a120eda05fc057056d022e12696a9192e00043cb826d004a045c00181990016172c01784fb09f2022c0b3806901da5f242f3864103061b4c37980bf018600c6ae680308187015c68a81890772142427385371382275c15d877b1a122f044ac8fff16ba26b416d8332817f0cf47908031ad964a72012c00300ae066400581ab0032043405f8031051a08fc06980dd087a1bcc1a0877d02e2009465985bf0192030c1214031817e000c005801900ae062453f8887022a00c460d40bf817e0002061d0070e6902fe3cb8159192d02e6119811f151e272454b8a5b182609ec14f818f0de61c5c25185130b8e1714244891d00830ac40f8862305a900ae67d8396800b06140e8400380020014001802b008202e423140118936004205cc6ad011a1e2437f81d3021618742fb948900a237ac0f981311bba3aac0c681a90dc10106000878909c21bfc4158015025a554cb418f43063637ac148804108c5016e3c4886b0c763b32020c789265200fc09a85f301be364c2f7402b8f121bfcaff802b0d5a17cc0d6933d008207dc44140418f121bfc866818726a500ae3da878909c25a0c41595ff0dfe02fc06194210bce17cc3678c8a800b016c00180010056001411981bb18220ddc1fb80b30e021fac922818f053e08ccbf6804103fe16fc421827b030a4914412801517d61f2c5ad85492a89010614f8233148609ec020884905ea19d433c879a8167063c14f8233052e003c2a186f307fe2a5c5478a5b1a26136438b81490f1e027c56c830b0a6a18544a4813d14a902766de82ec801b1bcc53f8a7d1a6e295c6898e6f0292185404f400586ee016c0018001001a1ab40028c3504062ef42298bf90ef6221c2848a7f0c8219344db8c09062a05b2002c005290200146c78005001a0ddc015805b0006065c361809d022a33a453f8d37141a02e406c813f02dd027607b8462800b00341bb802b000600040c2800504962ed45d596350ef633a453e8d1315b2334c5db880d0e021fac5f58ebd01cd0016001800d030a00040028adf047e5a6c5e582df067e1fd47408d6719b20e540648ce9040e03ec2f38773294e061a002c003001a)) (q (ReplayFast.packedGroup 6 0x4c146a58ed515b200a4a3192f50aca1c9a051c05906ee2b1c74f8be1038e2e44542800d0efa32a43ef87dd2946013a029c00100b20ddc00f87130f3e1c043f5858500a6015403c8ce902e21dcc5ca873b0c0a0dcc5b8407988fa110c53f8a8900ca34dc499920b260a352c567807880ab01641bb8ac717ae071c5c8864d0b7e29fc53e8d670efa14242c38a111a26115422b8ed50f1e14ec027893f0272158c4b78309028d014e000801f0f3e01641bb871302be33a453f8a7d1a6e344c76a878f0a7624a453180a3017e4c1402980550fc9028e0008bd520322c2a02cc0a300b2498a053c47b25d9016602c80a31b1d016605389f501721b0c0518377018a030c3bd80d713aa016455086bf0d7a218c5e08be92c460d1c4d1405989ea2b641b6881b1cba016206bcd1318ce13d456c87471d3e08ac5e640c5800202e405389f506ee007c38087eb018a2a8c6b3815f19d1031635086c309ea0cb41b6880d10361c643e687cb09a215142a58193002a4f9415c8033027601ba053c0b90146029a061c377003e1c4c6748a8514fa32a4689882f01861bcc71b8ad90ab20c3a061d5b717c22b8c04040b9992e028e00080b90cc64b1c05140bf88fa020205cc00106ee007c05c8c3517ce308c05f8bd313ea0d1c30595bd17163f6c5d240bf80022f9c1188ba50efa09ac320842e817302e44fa80bf000202ec3bd8bd517da057c22188630bb902fe05d80b913ea096c1bb801f0e2633a453e8d1305c220345fd8e9f1ea6020205dcbdf2c1a306c22186c5089e4c2a05cc0010dfa007a05bc701014102be08a8bf10f0e2e72051c6a1012a198c10d40a19de20002045c34f12310206674826b14fe29f454480651a6e344c499930515b201e697a85651ae5019623e839c80b302ec05b401f8102065c00f808111de498a00fc059010201944fa801f184a30b45ee8adb17fe523c05c401f80b201944fa8081003e30d46048be717a61bac3ba8443068e17044438a7f14fa2a241ce8a411a6e272c0168c671266041c71781e90582079c805401f80b201944fa808100f2007c56f80c2803f0164032807913ea02043ba8ce914fe2a1453e8a411a6e32a46898c671b5a595c72480a3003e02fc045407993ea2f7c5638bbf0eea01e467496c9048a2d5c53f8a8514fa0e740628ca91a26319c04881a51635019602c8081047e034c10181cb015e090c12786eb0eea1b0c1a3888714fe29f41a185bf091a0d1c6898c671cae15fc1b6806481172f0c82c8347082e1582032c41709a101661bb80a1039608fc3ba80810486080c069808b110e29fc520849900b213dc9dd405980ba072c11f8775110e29f46898ad90dd62a14654855928c62a244998a7f1422290412182f925ea029c2df80290d16162c1a18b0512a629741a7891d0fce13a402c8c9900c90286000808b01020ddc0508c25185a2f7456d95e317fe02e49e0872f234902e6443826b14fe29f4544839d0cb60512050c37701161b0c04080a1186a30245778be70eea02e413587d500ee1904326810e81430ddc04080a115be2f7cb0680c39802523c05fc443110e09ac53f8a7d15120e7432d8d371a2624ccb2b916f247a02ec88384be81430ddc04586c30eea221c53f8a41293e36b405f8105014201dc08286c30eea221c53f949f01421f54087864104d502fe1bb86eb0eea221c5428ca914fa344c7248a7f148234dc0838dad293e022c0408bd7009e1114ba140b98dd61dd44438a7f148213bc2c3864d014102c63ea8077104a21b2050c775110e29fc52086eb1a6e041c53e858702524eec2268ea709d22bf42e8842a8117325c040c081011608fc069820301ba028412784a7068e0ddcade40a1815216b2045c37701024f044438a7d18ce02c46ec80b101024f044438a7f148236b453e8c671a26272c69b808b065a02e405080a31796502c22186171c2902e6196868f04c102c604080a90aea022c04a80812782221c53f8a411b5a2a244998a7d1a2634dc0508443016209aa050d3c114fe29046d68a7d1a262a146548bdf17222f74a4f8e491f7e013a04ac663012a179a040c08b014208fc101837703961bac3ba80d305f21b0c4438a7f150a29f46548d1318ce518c2ac80b9049e0d1c72b8081082e0d0c1238392817300040e58775110e2a1465486eb14fa344c2ac80d328c62a24499935d016609b4b27843b0932077c05d84bf05a20792059c0010452087c9bd8812814700a40828ed51792545c1a3848d0102035c2888e4a8143028c0508377291e0174136888714fe29f45208d37139636b40598c35185a1bac08384431a96190432986510bc6138c390876b069a162c0f0861b03e102ce544893314fa344c53f8d370886352c058d30508fa12fc26086530ca24bd45808446814709b45ef8ac717ce2f7447780ac814309c404540958d420614a95863881170fd405180af012a43049e08a7d1a2602840458bbf17ce374c5ed40a1a7820fd48608a7f148236b453e8c67150a32a469b80a1016230d45e98c230ba62e943ce86eb068e069c8748fbf148a31e4580858f091102c69e083f5218229fc5208dad14fa319c6898a85195202c46128b9b25be2f22058cd3707ea595c0588c1b17960fb40d390e924a60d1c2bf86971afd02c669b9657003e2e6496f8bc681434f041fa90c114fe29046d68a7d1a26) (q (ReplayFast.packedGroup 6 0x9543b140e387b2037206cc0d901c5039e3e587cd0a8a152c2de949881c700040029119064620cc78e90a081b3001406c83db192e000412480df86a6035a06ccc97000208c40008353000a01fc03b80d70d1a0f6c5c18b8b16ee203c99540d7852a0002062c43b11de4e2a014c31f0c6a060c7f24005805223b40628005105246e402b40c586ee00a601480c50402181c698820c81a700041ef8259286e0c9c3ac80490532505a062c005013200a41008209000200a40698203039608043c0888714fa344c8b7868f000a17c428b90630075030e02e80010faa070c3528235121a0c5a014c029000a02663c480010dfe14f44f1409584b637cc7b2408b82a60e22032d16503d101863c480731c2e2d9c080402980c200a40d5808b11d2019448681b30009022e030800501160f2464b408b800200140308ad30f2220a4040d329007501860148077000a0ddc030808113ae29fc550888711d2022c04a84630d7a325c2809305022e0c9c05d86c30c022a3c4fa8bf91782272425f84c10baa0b8407e8e14810301dc5208d37025239742218bdd0dda0902030c001005202041bb8077000a418c03080990ee623a49828a8f1a2600ecaff80c2813300040029063005201dc2c386410bce4b1c01d82fb0a2e0d4c0bf4061805201dc0028be117ba022c0328887014a29fc2718060812b110c045408180020ddc0148077000a026447488870b0e29fc32092c7051e0254350833b018a08dc040409980020ddc0148077000a1e4404c808b260a2a3c68980c32bfe198c96386a10bc606542dd84fe81871e441bb839b051e181c294832717f21a3c1964099800200143c885cb06ee00a403b88870b0e29fc53e8a411a6e344c36b81290876397404c80c517ba030c37686c301a103161bb802900ee221c53f8d372609030e1bb8be717ba2f6c27a832d281a195c40b8b3c81771e4464b804b08c5029600090630bc600ec33a832881172f543c08bdc8073194c3288afd011600e2014c00b014a02ec06188e90d7e00a41698c08805302940058377018623a44438a7f1a6e02ec35f9305151224cc53e8d130f3e00143a18d4b005219344568d1108fa45bc25f8591060e049a061c0bb000a0c4c64b40bb8002001441080a5018623a4062935d1f2202ea062c00b06ee221c53f8d37000a030c41080510faa02ea061c0010016208438387910626373c8de86cd2652096cb6e928101d20a241428386817f000441087070d124d740c28f91064a145cb0a803a802b00047c888210e0e1e447a18dcf0d9a4ca47f0801501ca052a015c64d005502ee000870720c638243e683f1073e1d62042c00110663a4c12f808503f25672052c00500f30004410870700f23ee41f88759265215343c8839f18b501e6704800080e7000437f972080a3015c15140238282193c2208dda803f19042c94005800a16b40288005003e0804011820880a300141264047868e402c1ca80ff15f1001600f8079014a00140578047121a01443b986ab00e502961478051800a007c05d890d00a24e9c35d801280a302bc023c001121a067421b40058002014403c801f017e243435580470be200149ae92011b260294a15404780a2118a002c90d008e0012039d2010002118c2f8935d1b2601ca05fc28f00a302fc05d8079003e1aac01180511b1e007c0d586bf05a62e545e1963b11fa0d1cade4051800208b43cb83eb137601442f840bf803e32b405dc00100f2007c0d580b9800e325a051d4930001008e0008023121a1aac62485f12402368203cc01f001634c403c408180022f745f088fd123501e600f81ab291e019602b8077110e161c53f86471a6e05cc5ed40559836131c323858680a746ccaf7401f80a6065c0008053040608fc1bb801f00aa000480c85ac80b31e5c05c4055849e0fa42c284b7051a1f143bd820080a7000402c8377003e014c61a8be7088601545e989f5068e56f45d2858518761bcc2e08c091fb615d202ac37700aa3024326826b0ee61df405c8ba480ab00042218aef0e2608c45d2877d02e209ac53f8a85151219443298d371a9232a4499930520322e2c5fc8045014e01546b98b010cfa0b3c582405586620b8c141405380b20ddc00f805313ea01545ef8bcb08860d1c0328c010c9a482c2e09623151e27240f587ad066d01960008bf10c1a2e0c7ed8b9d047a46ea02ac05313ea01641bb801f01020154221807900ca33a406b8a8f13aa482c9828d4b159e2f0c60195ad25ea194c1a38aa109fa595203cc00108861c4c3cf858500f205c45c78b95068e482c26e8a8e8103000402989f500b20ddc00f805501020194674877301ae2a3c9828d4b0faa190411084d309e5020600087130b0a02bc6748081150a2b0c5658abb1a9236ca02ac053177e015474f8be105761f1202ac00100a62efc56389f500b20ddc00f8585038e2e440578bd514fa56f45ab8cf51a2621ec43e834906960e3c40d878f18e9014e0008059003e014c5ef80bb00aa3004326826b0ee6181405c865f170501560008231015e09ac320820e80a701641bb801f00a6028c02a806519d205c43b980b92d822e543269622817300041168fc51556118a02ac001003e028c5eb8055045a3f143cb8aab2e85028e000805300b20ddc00f82310146019408a8ce880cb11f453f8a7d1512019469b8d131266) (ReplayFast.packedGroup 6 0x101c3e3831e800700040028355004a02446f580030ee602bc0088001004a00141aa8091000602bc37f877300e602546c987ff01d63e8439b802f192d000e000800506aa00940488deb00061e240508011802201a4b0180010f121bfc1aa80911b9e29d430e812d26ae07e4416831b02fa364c02d406980021bfc3c4972101de5082008c0010f121bfc1aa83e105d215e43ff80830939000e0008003000a0d5401280910e260ddc05080110146311c4438a7d18ce344c5428ca900d22b3c5ca8be9178630041bd878f0bfe09149e68c7910f60d2c29f40a3800203bc62484bd09f65a9a008c001000600141aa802501220ddc1f0836105d240643ff85ed06e63a4c835801107065a2c0fd847508763d3c0518aa31542359c69b8ce92416041a051c2e10aae56b2050c003004a02e40004003800200141aa80250122028437f87892e42028c8668ecd012a089c06c80332ab6000c1c4819f0a61028e00087eb1b26117c0aa80eb06ae47f2050c001000a0d54012809106ee0284623888714fa344c05180d901560b8440681430e023af401840ab8d86311c4438a7d1a262a14654800508ea5a6c05596ad099a1ef41678204815700041aa8225240600c2051c02504b6325c000800506aa02440778c49258e17943378d92814300041b080a0812300041f5822d1376028a03ac05d0c9a16fc00283fd14fe29f46b38a111a6e279c6898753269e482c228878f05ca01d2034c05d110e29f46898a7f13ce34dc5088d67022e00141fe85bf0c9a1d4c9a7920b05ca1e3c228806900eb0db42918d730272158c2ae85df08da02ac06d4069910e29fc69b845114fa344c3c7934f24160b942df864d14221d4c4f3800507fa1214b4d8ed501e50096012819700020ddc01281cb0176038c06e91c714fa344c53f8a41040611c400280ef1bd601a403a852705c2179c4068c49284219d42718fa125ae081c75e84eb0e4101d600083e1226d00960709263000203841bb80bb11d203146238887151224cc53e8d13150a32a453f8d3700d21b0c002802501a214242c3859308761f5417280910e0e208403a8ebb0d0e18da048ca31148236b46c7878f0121034608b864d0ca619445678bff178650343c7892715fa120c17f897b05c2073c1534025800223a4623888714fe34dc00280d1004a1422068c8e9188e221c53f8d3714821b0c0028641000601dc09480d114621af42eb8fc081c300041bb80bb11d20314623888714fe34dc034800501de037c000837706aa19049bd859308ba3cf4a8a82bf2a3e5f0c2d0803b09be0af206fd2c7000103660008663258d031603480bb018a037c93183771bd6036408f800107c20424749810d0646038208fc00101be0f8400283550bda41ac086832306e6004423a97ed070617dc21d8b5b19762bcc66b8d8f101e1af206cc00106ee037c1f0800506aa0364749810d06460044070c25f21fe5eea06fc00101de51bc82a82f7284103669e0864d0ca22b3c5ca8bff020e3004027d6c90aaa013a012c59308760894012800380020d541128002818b11140344025804a5f4a034cc97018a02ec00080ef000a179c62485770b623e8427f80691ef5031664b800101de000400283550bce17a433592d71105024622b80908107126c04140bb800200141aa80bb01c2093405dc00101760ddc002835501be03049318001000a0d5406080c50ee6523c06c85010c9a180420c8bc100ee04bc99940c5800204040028355018209b40628ce914fe29f45208d371a2628c4a06811f083201dc2c986bd24b6194c11c81b6823f28c46748a7f1482363c6d680ac82031cbc00040bb800200141aa80bb049a03860608196817700041bb800506aa037c06080e124c6000400283550182040405d948e820300040028355018202ec08040d18dae2ffc23480d080971e44025410180020014033807706aa030478986a1020104562dd86de820303146c786bd19d2203c0a78a7e80cf00041aa8a33044a00cc001c0670006151479840f98d4218d2070c44501bf325c000800506aa035a06cc00107d600141aa8773291e3ea412c814d2319026e000821f013502c62d38000800b02c4231800501620a4c88c83b501da0a3a058c00501be02c406c8c4701c2000206fc00101b23f6c00283b50202031206cc00501b2311c0588cad192e000400280d9188e0d4c1da827881b3001406c80b10016031400080d9000a045403b80f908c203bca1085e70bd240ec32084e30876047c54a8903078657ba06cc0010e5e325c06f8000810b00041a980848163001406c80b0825f1a3c294401580021e4499486cd250207e400a84952a6d00563c8812f10de219c19c801503b104be2db85bc81030204000412d821600fc8f0882b1f290366000835301b200141da80d32232021683583232f8e3c740868d3d0109034e000943d286e034cbe388e081b3001406c80b193ea119400280f9188e0a4c08a80b1018b0f0c26240b1800203047ed80ef258e3124940942109aa17c419c903b0d1e1ab436886cf0162031208ac3c3049d03e63d5800481b3001406c80f9020a4462083c3d917290416000832310660614256410180020d4c1b080a281f3036407c80010e5e118a07ec3db170103e606c8005076a03b207bc3db170503b60008353018206149ae80b30706077c19c966904a2)))) (q (q (ReplayFast.packedGroup 6 0x6e0d580bb086210cc16580bd011a006a04bc025000a10ec084850909f63a9202cc00b001b000c2d688fd012e00340128003223201641494097801a0094001800500b64462035c003028900360018025028a003202ec6ff0f12065c3f5803104b6056a006c05d0b96221c012806b24c6172c4438a7d1a260094002800d00ea18140018b83170a3cec5ba400d910e29fc69b8a110c9a16fc3a984510c0a000c5c1800d170901d605d8a432d961c0ca6f815d018e03946c98075034e03742e44075836637b41c4406b8b9629fc69b87130006001405d80b70022482c21d81a301ea10cc302847500ea498a008c7eb0e024914112803100220d8c203831f0ada0422006c80f00190176035888714fa344c0128003000a025c04d805b0676028402e80ab82aa50aa050c06d0122041a04dcc0906f656b202dc05b0f2e06d42c08d9301d604ca04bc06b110e2a146548025000a025c6008c091baa539c25a874d0d1e141c2454097812e0092006ca7d1a262a14654853b13ba003204bc003000a01740aa820f1b2650ac33a8091026646040d8407782aa01dc0b7406b800600940cb800500d60cec500813d08c61fac0b7828f01d601de0588091285501ae13b8004806300c405c80bb044a0b640184025804a00ae00185ac804b23f40018463005601dc001806b2232161c3208025000a02ec047c1b90bcd01ae012804f8006001405d805d009200f63c895ff02aa00ec05982530e161b3466a821d05425fb49bd884f10a21b72015c0050332009601e802511da36bc0024025807a06ac0128003000a002c03b80191ff6166c0278a3b0055013e01e800b00ee0094001800500323fec8608a7f1a6e04a421d8a4103563c4c05d8131040e046438f8b471a4e023a01ec05300d6013c7898077004a000c88c8377013600f2035c053009e3c4c03b802500064464138800307ea026c321404f80a6001401280bb009e05547c88097140201ac32085e70bc6015438785b5058e491405597c2812f0014033c0bb23223ec401d404f800a017c1bb8025000644648608a7f148236b4033806b0c8e194460d8c191732013c611406b804a000c19d83772232001405d859b0a121f5421d81a92d725f0c7b3813080cf096c002805f017646441d18fb10222031c0a881571f2220940b088670be6166431e405f817605dc1128109050e052c1b182bf012d0176001828e80ab065403782bf0ced009601280538006118a012c06704da001402e800b00be000c0028019052602ec44186e90356540c2c38a7f14fa190432386510ca6290469b8a5718ce014c0948a3b1b5a015460c8c1d08aa1c7c38b802480bb0ddc033800300ba3c4c035803d01420a4c04d40a1806e028201ecf13000630b461394d501fa00f2050c003000a02ec04d97a70d1a03dc09d8a4d154238dc7748ad88137161c443864114fe046c2f1406b80060594147405d80ce09b40018005013606eca81829314fe29f42c38a411a6e344c3288653025201746128c2d1daa1e3c29d94d280bb161c32986510c8246cc02e406780ce01dc005837680cf01dc005807700ce000c002809b0525019e4438a7f148236b453e8d1300ee001409c80670faa026c0358bcb186a120c6e98cd3183620349bd8beb0ff20632035c00500ee026c443813904da000c05d80ad1716064403581ad0a1210ec30580a1184506b603b87d50c8206542f190ab1c1906460018b8b00de03aca108e7e815b2a244998a7d1a2601dc3cf80ad1792120c6e9839d25ea30646b981552ae50286a1080b301c2001405d80a10359026e05d80370136290c1d1870d03520eb40c8841e80cf01dc00280030176019c09c8177044a0424037843301d619bc0ed41bb817604e40bb8225021201bc14384048147028c00340259602050c1d48582803f039c2f38199003d000e002800314760092000c373000106e617d800080bb01742ad41b78dca000208cc119000106d628f80008367419400041b19f5e00020d6c29b000106a63aa8000834f151c00041a5853200020d1c28b0001067e1758000800f001c000419d8646000201dc03b00010496092800083332d0c00041978b0a00020cacd430001064683f8000831b13cc00041899fb600020c3d0630001060e81d80008303127c000417f86ae00020bec23100010306060800082eb17b40004171897600020b7cd4f000105b697e800082cf0d6400040e581ca0002074c0e90001057e940800082b320cc0004155a6ba00020a6d3c90001052ebe98000828f1a940004145886a00020a1c05d0ed504fe79e8000827b5c8c000413b9236000209cca33000104d6ab0800082673e84000413187ce0002097d437000104b66248000823f50f40004109a5660002083d2b5000103ce02e894c81e301741a840ef9de60002075c0f10001039e077800081c70d4c00040e18706000206ec37d0001036e02e821881a30e1400040c5870e000205dc355000102e622e800081570e0400040a186fe0002048c22f0001020e113800080d308a4000405b845a000201bc3df000100be1f08000804b00040028355004a16cc64b4025800a000c51d8001000a0d5464b80ef0bce00dc2f4400380060014012802f0146065a017c24d00070014012800317f200bc30080a3181100be001908c8023000412d83550e02089492280e70b42) (ReplayFast.packedGroup 6 0x401180bb02aa006c13d8063101a150c7f3802d030203a43868ebc8037000c002800d07fa063c0b186eb1822019c14b800f0a86006c329865100862bf434e89990199006e0018005052e058c608818f0b26006c54a868f1cf255a2021c005001a194c3288b0115fa2c144cc869b019900de0018005001a009c010800100460ddc0c781630dd63044231803704f60fe40218297001e150c56c8dbf2af22a8c55086530c320d7c69b85a9069650346074043827200b201bc155016600dc0c2813523b6041c0eb937b2fda0452019c00508ae020a016d37b02aa178c7c8806f0ad6383402a4027800a000c01086c3004602ec1bb818f02c61bac60886a1006200a414b800f0a8611d41fc8487090a053c5268aa1013e13442c685591ad61de411d82f5006e0eaa010c28f0003000c006800500460ddc0c781630dd63044013802105ea1de4b648555005a07fc28780330b7e1934000827b077e0fe41228063101a150c40c842300861a745828b0108a2115c54a850d0acd010e001800518220bfc5518aa11d0216e41cc80fb05ad000600180bb031e00bc0ce810d02b205d40008deb2fda04dc2fb84751d3603840ea850700e25d3c14b40338006009c0118377031e058c3758c11088a0fe4014402d80060bd405d837702c630440c780d901ce037c05494210cea09ec05c813f0266018c7b3880d0a8636942d087cf0d0e0472010c003004e008c05d8377031e058c3758c1104da0304080827b07f200a4016869d0d36000c00281ff02c61bac11184230eee124c4a48b0513060084b38934e8043003400287e30042114422b8a950b82240c1a480db19c500b6002800303fe19342df810104f609b437582ff26662a8c55087e30fc2240c1af8d37005a0d2422881430ede088c3bb87208053000c002818f0d4200c414b800f0a862b640a78aa0804f000c01180bb004e0bbc07380df025a035c2bb81090b62589c09940278006008c1bb81631822009c177800305ea063c054805f04f6150c03140278006008c05d80d705dd008e001800500460bd401381af07ae058c6088377031e155401486c3182611f4221803304f6103c15289c11d0234dc4e589d91546352c70a80a70c361582019c003000a003401381af02c630440c7802305ea5b243bc80291826013c23e844306ee1bac01981ff0a1e010c326920b08de4c2c54d88190d3a24cc5b44043800600140c78c13009e00a401182f5004e00cc0d783d702c630441bb85550ef21b0c23e84430dd6108c01c87d5021e19042378069261500e60029671260900ce0018005001a06bc1eb816318220ddc2aa87790f3e304c23e84430dd609c4019846f2616352c2b388190d1e1a7454a8a9b039217c458289031cf224cc0108507097e1c7c13787508067003400283d70aaa5b2423e84430dd6190432986510bc62bf449e84e30d162a8c5508aa71552240c4e589331aba029c1058b69164a0e8401c40278006008c01486c318260ddc0b18c11022e04140028003031e0bd42aa847d088609ec1df840f00c627047408819139627647eb8e148047000c002804300660a4c13d8c13031e058c1368047035e008c01486c3182211f422183770d42016411187770926009c320846f00d3159c40c81c509a100ce00180370086011c0c7816304da06bc01180290d86304c0278c1100920694035807f0c8200cc23787f100d20ce4406881910360a7438c84d104aa2c8c0c984ac80ff1a8407c810f0c7215340a98f9080d7000c0028029031e058c1368047008606bc0118c13009e3044989930b0faa06fa011c005001a000c0ff8c11182611f422183770dd6170432685bf24160d3c1a6846f26162a5454d881910361a74509893300462524582848f1306008427482810bbe036c09083908087000c002804703fe00a43618c1308860ddc0c781630dd63044080827b092e170435082230eee124c02c80430c8211bc6a58819151e13444e481a11c290166001800504f6304c221832d26162a8432089cb04c5011e001800d000a01ac609804f005201640d78c1108fa110c1bb818f02c61bac03f827b092e0a4c11187770926011c2ca869d0d362c140108653010707242b34047800600340c781630eee09ec6088c1308fa0ddc375832d078e0e9c55185c70b8a3a04023407f806e03b2035c2710051016607380c101be50840af85e91cbe060a014c003001a0014609804f182211f42218377031e058c37582cd05de00a417a87792d92155402c81af224248c40e683d713b2275c2b389031a6e326459e40598006304c16680538006001417a80a901be103c320831c809f000c0028c11001e150c995402980063044166837702c600a403f8003000a00340d78c1308fa09ec24b829324524e3cb0589d913aa15943f186591d02344c5808b5d025500a60018005182630441668827000600146098c1101be04b43208125215611bc9858881101a1a3c014402b9cf60bb200dc003000a304414b85431d650036001829e800b08cc001c003000a051400d88e90019006e00d806b0009006e0018463009e0016029801b001a001402d80ae804b03ac0b88d930299006ea47800d8056000c2318059000a003400c802500b6006c51d80030526015c04b401b800a0094006801900060cec05081ab0176068c09880eb0106006c08c827d0179)) (q (ReplayFast.packedGroup 6 0x1c0058462801b000c000812f023e034c08988650835002e0018005001a00240d583771822058c00381ff000211140258223084609ec1fc83bf05ea0c641f787850a0e146428b810b007e4784009875d00160a5c00784731f82143c5238a4918f629044998a9706d64c0c228859310fa24f4320803501f214ac4a8400b800220ac0d580312c2e4f94254873c8013000c1778007800e00043c480730156000400387890012059c3da4009800a000c000800700ae00240d580c301de09ec16686470312016c0d7801718250026001800500ae0b3400380010f1201cc37f8c11001209ec0058dd31542508c3ea81470129002e000800721b21e24039806f004a19bc2f584f90016022c0c5817e80170004003805d00c1002600380ef0001001e000818700320024003800107ba0a3a004c0050006007c0ee801d002a0fe4003829304f6006c1bb8011001202ec60881630002002c875822305ea0cec14b800f08e61e141d9813b15420dac04382ff0f1e21f41a588170d1e123c2f8853509ca141c7e08951148d007e00a80198022001c000803b0a2e006435685f0802b000400d8011001202ec05f8014803709c400840198a2e51c42fa4015814a023c441867525ad0046003828e8013000c6088007035e304c00882f506ee0f5c00484970006001413d847d088600041b58d3713964c140b98d4b03d21f54410864105520222004c00302c6004417a80010012088c3c280e306ee304c05f800f08e600e427181b90bd10046004800b80021e4400395ff0092057c01e4009800600146098c11000e06bc00082cd00120bd412d83d709024e3a004c00500060b346098c11000e06bc000800904f60a4c1e0938f00f21072004c0d30001001e00380bb0002037c09688830aee1c2427f4007800e000400486ab01be04b42f886752b2d00260028003000e002c00782970356058c0288a951206002417a812d0446138c5564009800e0004414879115a60202003c0050006002400382f506ee058c000812d003e066411184e3152a0a5c007878529790026001800706ee3044609800904f6125c1df800508fa037c467836a8013001c0cf8000800f00043c88007018257fc0af4007800e02ec06b40078006001416683770002304c2218007154234dc0b98d0d00f1001e0018c1104b60ddc00080d3002a203427a4001800234c400182cd0b2e000c0028001001206ac166864700ae002c007818f000e06bc0db801104f6005c60980bb00b605b417a833b02e2091406280d1040e10ec11181c10efe011413f8a94802f0014af292fa8023000c002800d059a073400481b7000206ac3238057031e002c14b86f3001e00640be8c1305ea4bec2218a97151e2a6c52d89c913be24cc38b910908f22a340cd89490662004443e80411649004600680030022005c29a83d1028205ec0f880cb0829005e162840b05a90046001834f069a102424785350589002600182cd0b2e001400180010356002c14b800f059a015c0c7864702f22a54481816300120bd43bc8fcb09c604b41474009800600040d5800b052e003c16680570022005c05d8008802f000c002800d04f6063c3238179152e296c38b8a8f13be27243798c13092e128c2218477274207a40a082ab05620abc00b4011800600140068001001600646098443071a172c00781ab031e0a5c166864700ae05e454b8a5b0e2e2a6c4998a8f13be272454a89671206058c00882f500a61de4ad981af1f96082c1eb81cd08f22a34271819b129209d44af89e9164a18242f48d7901920b1408181228023038c004c0d7051d0006001800506ee004400d81ff0c9a16fc00483fd00021c4c608818f00420a5c00785430de602749a78dbf0b9e1a7434d8a95152e11d41fc8483090a284c52d8159129224fc0b58149035e27a40f6852d0a6a03c406785df0c0613c2010c003001a00841bb801b00120004608818f0e021fac0cb9245016e0bd4134827b07f20efc09e824504461dfc01187cb101a209426482e1032621ec1a58aa31cf21a7a011cb5b2ab6118cbf685f70216024c8f0402180060bbc00dc0050006000460880110036003c2a18eb5059a002402d80bb014602ac03680b910020244099813103624604107401b8006063c004800100b60bd43f582230efe0ddc0088c11014609dc13d8a01067604f403b82cd00361a4c411880d10f600aa00dc25b17f500460028003000230440c783770012004414b800f0a861bcc00d807503fe0fe46df80290099006e0018c11000200240088543052e0ddc0c7805b05ea05a4043855f04f500260018c13009e00140018c11182611f422183770002063c38087eb032e02dc17a827b077e125c20782450992270440689cb00c900060018005001a008c1fe8377031e058c3758c11000206bc013803705ea1de4b64855507ae006c0ff85bf0c9a143c0108009090609140198b0115fa2c1434580ff2991002600680050dd61de42df864d0042143c1eb85552d9200b40198b0115fa24f4582896913e21a2c34e8aa315420d7c69b89e7082201f405a80f300123a6429c402d801a0014b6486eb090e2b345828949152a2a6c58089eb1cf20d7c22b81c901aa05ec30180b507aa03ca010ced510322a8c5508e7913ce0cd43a6401b800a000c0b18c1106ee063c01b82f50aaa5b243bc80270042) (q (ReplayFast.packedGroup 3 0x240c7408011052e13b47e082f50ee61b3431940118006001c00480010846088c006827b02c61d0c3cf8419024e0bd41df8f7f0f0a21ec38e400f8006001400683771822001c0008463001209ec0058163083a1f5c383882108320efc007868f0d361a7403d8003000a00341bb827b000e07fc005864d00021d0c609849708de352c0938a951d023dfa007c003000a07fc17f85b9154100360028003000e058c00580130446003c0ff864d00020f746088377001a39bc17a8a95120613b414b801108c5003e001800f03fd004e00180070002107446d82ef0022001c2314011800600bc0ac82570109003e2fd82cc8017) (ReplayFast.packedGroup 1 0x10132002400083c9000a000c00683f906ee3044003800108c6002413d81ff001619340b182230846003c99981791b7e1a6c34e8a95101a))))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok2458782 : (runProg 6 (evenMask 217) (s2458782,get4 s2458782 0) p2458782).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit123444.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H3_R1_H4_R1_H4_R1_H1_R1_H2_R1_H1_R1_H1_R1_H4_R1_H1_R1_H1_R1_H2_R1.H1 := by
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
  have Z11 := (m.upC 0 0 [2, 32] (by decide))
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
  have Z161 := (m.upC 3 0 [11, 19, 35] (by decide))
  have Z162 := (m.lowC 3 0 [2, 1, 7, 11, 19] (by decide))
  have Z189 := (m.lowC 3 1 [2, 1, 7, 11, 35] (by decide))
  have Z190 := (m.lowC 3 1 [2, 1, 7, 19, 35] (by decide))
  have Z247 := (m.pinC 5 0 (by decide))
  have Z248 := (m.pinC 5 1 (by decide))
  have Z255 := (m.upC 5 0 [7, 13] (by decide))
  have Z256 := (m.upC 5 0 [7, 21] (by decide))
  have Z257 := (m.upC 5 0 [7, 37] (by decide))
  have Z259 := (m.upC 5 0 [1, 21] (by decide))
  have Z260 := (m.upC 5 0 [1, 37] (by decide))
  have Z261 := (m.upC 5 0 [13, 21] (by decide))
  have Z262 := (m.upC 5 0 [13, 37] (by decide))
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
  have Z292 := (m.upC 6 0 [2, 14] (by decide))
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
  have Z391 := (m.lowC 8 0 [9, 10, 12, 24, 40] (by decide))
  have Z396 := (m.upC 8 1 [9, 10, 0] (by decide))
  have Z399 := (m.upC 8 1 [9, 12, 0] (by decide))
  have Z402 := (m.upC 8 1 [9, 0, 24] (by decide))
  have Z405 := (m.upC 8 1 [10, 12, 0] (by decide))
  have Z408 := (m.upC 8 1 [10, 0, 24] (by decide))
  have Z411 := (m.upC 8 1 [12, 0, 24] (by decide))
  have Z417 := (m.lowC 8 1 [9, 10, 12, 24, 40] (by decide))
  have Z421 := (m.sepC 9 (by decide))
  have Z422 := (m.upC 9 0 [8, 11, 13] (by decide))
  have Z424 := (m.upC 9 0 [8, 11, 25] (by decide))
  have Z425 := (m.upC 9 0 [8, 11, 41] (by decide))
  have Z431 := (m.upC 9 0 [8, 25, 41] (by decide))
  have Z433 := (m.upC 9 0 [11, 13, 25] (by decide))
  have Z434 := (m.upC 9 0 [11, 13, 41] (by decide))
  have Z437 := (m.upC 9 0 [11, 25, 41] (by decide))
  have Z440 := (m.upC 9 0 [13, 25, 41] (by decide))
  have Z442 := (m.lowC 9 0 [8, 11, 13, 1, 25] (by decide))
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
  have Z472 := (m.lowC 9 1 [8, 13, 1, 25, 41] (by decide))
  have Z473 := (m.lowC 9 1 [11, 13, 1, 25, 41] (by decide))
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
  have Z513 := (m.upC 10 1 [8, 14, 42] (by decide))
  have Z516 := (m.upC 10 1 [8, 26, 42] (by decide))
  have Z519 := (m.upC 10 1 [14, 26, 42] (by decide))
  have Z521 := (m.lowC 10 1 [11, 8, 14, 2, 26] (by decide))
  have Z527 := (m.sepC 11 (by decide))
  have Z528 := (m.upC 11 0 [10, 9, 15] (by decide))
  have Z534 := (m.upC 11 0 [10, 15, 43] (by decide))
  have Z538 := (m.upC 11 0 [9, 15, 3] (by decide))
  have Z540 := (m.upC 11 0 [9, 15, 43] (by decide))
  have Z543 := (m.upC 11 0 [9, 27, 43] (by decide))
  have Z548 := (m.lowC 11 0 [10, 9, 15, 3, 27] (by decide))
  have Z554 := (m.upC 11 1 [10, 9, 15] (by decide))
  have Z556 := (m.upC 11 1 [10, 9, 27] (by decide))
  have Z559 := (m.upC 11 1 [10, 15, 27] (by decide))
  have Z561 := (m.upC 11 1 [10, 3, 27] (by decide))
  have Z565 := (m.upC 11 1 [9, 15, 27] (by decide))
  have Z574 := (m.lowC 11 1 [10, 9, 15, 3, 27] (by decide))
  have Z575 := (m.lowC 11 1 [10, 9, 15, 3, 43] (by decide))
  have Z576 := (m.lowC 11 1 [10, 9, 15, 27, 43] (by decide))
  have Z577 := (m.lowC 11 1 [10, 9, 3, 27, 43] (by decide))
  have Z578 := (m.lowC 11 1 [10, 15, 3, 27, 43] (by decide))
  have Z579 := (m.lowC 11 1 [9, 15, 3, 27, 43] (by decide))
  have Z580 := (m.sepC 12 (by decide))
  have Z583 := (m.upC 12 0 [13, 14, 28] (by decide))
  have Z584 := (m.upC 12 0 [13, 14, 44] (by decide))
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
  have Z742 := (m.upC 15 0 [14, 13, 31] (by decide))
  have Z745 := (m.upC 15 0 [14, 11, 31] (by decide))
  have Z749 := (m.upC 15 0 [14, 31, 47] (by decide))
  have Z751 := (m.upC 15 0 [13, 11, 31] (by decide))
  have Z755 := (m.upC 15 0 [13, 31, 47] (by decide))
  have Z758 := (m.upC 15 0 [11, 31, 47] (by decide))
  have Z761 := (m.lowC 15 0 [14, 13, 11, 7, 47] (by decide))
  have Z769 := (m.upC 15 1 [14, 13, 47] (by decide))
  have Z772 := (m.upC 15 1 [14, 11, 47] (by decide))
  have Z778 := (m.upC 15 1 [13, 11, 47] (by decide))
  have Z786 := (m.lowC 15 1 [14, 13, 11, 7, 31] (by decide))
  have Z789 := (m.lowC 15 1 [14, 13, 7, 31, 47] (by decide))
  have Z790 := (m.lowC 15 1 [14, 11, 7, 31, 47] (by decide))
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
  have Z826 := (m.upC 16 1 [17, 24, 0] (by decide))
  have Z828 := (m.upC 16 1 [17, 0, 48] (by decide))
  have Z830 := (m.upC 16 1 [18, 20, 0] (by decide))
  have Z832 := (m.upC 16 1 [18, 24, 0] (by decide))
  have Z834 := (m.upC 16 1 [18, 0, 48] (by decide))
  have Z835 := (m.upC 16 1 [20, 24, 0] (by decide))
  have Z837 := (m.upC 16 1 [20, 0, 48] (by decide))
  have Z840 := (m.lowC 16 1 [17, 18, 20, 24, 48] (by decide))
  have Z845 := (m.sepC 17 (by decide))
  have Z847 := (m.upC 17 0 [16, 19, 25] (by decide))
  have Z849 := (m.upC 17 0 [16, 19, 49] (by decide))
  have Z850 := (m.upC 17 0 [16, 21, 25] (by decide))
  have Z854 := (m.upC 17 0 [16, 25, 49] (by decide))
  have Z856 := (m.upC 17 0 [19, 21, 25] (by decide))
  have Z858 := (m.upC 17 0 [19, 21, 49] (by decide))
  have Z860 := (m.upC 17 0 [19, 25, 49] (by decide))
  have Z863 := (m.upC 17 0 [21, 25, 49] (by decide))
  have Z866 := (m.lowC 17 0 [16, 19, 21, 25, 1] (by decide))
  have Z868 := (m.lowC 17 0 [16, 19, 21, 1, 49] (by decide))
  have Z872 := (m.upC 17 1 [16, 19, 21] (by decide))
  have Z873 := (m.upC 17 1 [16, 19, 25] (by decide))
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
  have Z895 := (m.lowC 17 1 [16, 19, 25, 1, 49] (by decide))
  have Z896 := (m.lowC 17 1 [16, 21, 25, 1, 49] (by decide))
  have Z897 := (m.lowC 17 1 [19, 21, 25, 1, 49] (by decide))
  have Z898 := (m.sepC 18 (by decide))
  have Z900 := (m.upC 18 0 [19, 16, 26] (by decide))
  have Z902 := (m.upC 18 0 [19, 16, 50] (by decide))
  have Z903 := (m.upC 18 0 [19, 22, 26] (by decide))
  have Z905 := (m.upC 18 0 [19, 22, 50] (by decide))
  have Z907 := (m.upC 18 0 [19, 26, 50] (by decide))
  have Z913 := (m.upC 18 0 [16, 26, 50] (by decide))
  have Z916 := (m.upC 18 0 [22, 26, 50] (by decide))
  have Z919 := (m.lowC 18 0 [19, 16, 22, 26, 2] (by decide))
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
  have Z948 := (m.lowC 18 1 [19, 16, 26, 2, 50] (by decide))
  have Z949 := (m.lowC 18 1 [19, 22, 26, 2, 50] (by decide))
  have Z950 := (m.lowC 18 1 [16, 22, 26, 2, 50] (by decide))
  have Z951 := (m.sepC 19 (by decide))
  have Z952 := (m.upC 19 0 [18, 17, 23] (by decide))
  have Z953 := (m.upC 19 0 [18, 17, 27] (by decide))
  have Z958 := (m.upC 19 0 [18, 23, 51] (by decide))
  have Z963 := (m.upC 19 0 [17, 23, 3] (by decide))
  have Z964 := (m.upC 19 0 [17, 23, 51] (by decide))
  have Z972 := (m.lowC 19 0 [18, 17, 23, 27, 3] (by decide))
  have Z973 := (m.lowC 19 0 [18, 17, 23, 27, 51] (by decide))
  have Z974 := (m.lowC 19 0 [18, 17, 23, 3, 51] (by decide))
  have Z975 := (m.lowC 19 0 [18, 17, 27, 3, 51] (by decide))
  have Z976 := (m.lowC 19 0 [18, 23, 27, 3, 51] (by decide))
  have Z977 := (m.lowC 19 0 [17, 23, 27, 3, 51] (by decide))
  have Z978 := (m.upC 19 1 [18, 17, 23] (by decide))
  have Z981 := (m.upC 19 1 [18, 17, 51] (by decide))
  have Z982 := (m.upC 19 1 [18, 23, 27] (by decide))
  have Z985 := (m.upC 19 1 [18, 27, 3] (by decide))
  have Z986 := (m.upC 19 1 [18, 27, 51] (by decide))
  have Z987 := (m.upC 19 1 [18, 3, 51] (by decide))
  have Z988 := (m.upC 19 1 [17, 23, 27] (by decide))
  have Z990 := (m.upC 19 1 [17, 23, 51] (by decide))
  have Z991 := (m.upC 19 1 [17, 27, 3] (by decide))
  have Z992 := (m.upC 19 1 [17, 27, 51] (by decide))
  have Z995 := (m.upC 19 1 [23, 27, 51] (by decide))
  have Z997 := (m.upC 19 1 [27, 3, 51] (by decide))
  have Z998 := (m.lowC 19 1 [18, 17, 23, 27, 3] (by decide))
  have Z999 := (m.lowC 19 1 [18, 17, 23, 27, 51] (by decide))
  have Z1000 := (m.lowC 19 1 [18, 17, 23, 3, 51] (by decide))
  have Z1001 := (m.lowC 19 1 [18, 17, 27, 3, 51] (by decide))
  have Z1002 := (m.lowC 19 1 [18, 23, 27, 3, 51] (by decide))
  have Z1003 := (m.lowC 19 1 [17, 23, 27, 3, 51] (by decide))
  have Z1004 := (m.sepC 20 (by decide))
  have Z1013 := (m.upC 20 0 [21, 28, 52] (by decide))
  have Z1017 := (m.upC 20 0 [22, 16, 52] (by decide))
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
  have Z1054 := (m.lowC 20 1 [21, 22, 28, 4, 52] (by decide))
  have Z1056 := (m.lowC 20 1 [22, 16, 28, 4, 52] (by decide))
  have Z1057 := (m.sepC 21 (by decide))
  have Z1060 := (m.upC 21 0 [20, 23, 5] (by decide))
  have Z1063 := (m.upC 21 0 [20, 17, 5] (by decide))
  have Z1065 := (m.upC 21 0 [20, 29, 5] (by decide))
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
  have Z1164 := (m.upC 23 0 [22, 21, 19] (by decide))
  have Z1168 := (m.upC 23 0 [22, 19, 31] (by decide))
  have Z1174 := (m.upC 23 0 [21, 19, 31] (by decide))
  have Z1186 := (m.lowC 23 0 [22, 21, 19, 7, 55] (by decide))
  have Z1193 := (m.upC 23 1 [22, 21, 55] (by decide))
  have Z1196 := (m.upC 23 1 [22, 19, 55] (by decide))
  have Z1202 := (m.upC 23 1 [21, 19, 55] (by decide))
  have Z1210 := (m.lowC 23 1 [22, 21, 19, 31, 7] (by decide))
  have Z1216 := (m.sepC 24 (by decide))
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
  have Z1274 := (m.upC 25 0 [24, 29, 17] (by decide))
  have Z1277 := (m.upC 25 0 [24, 17, 9] (by decide))
  have Z1291 := (m.lowC 25 0 [24, 27, 29, 17, 57] (by decide))
  have Z1292 := (m.lowC 25 0 [24, 27, 29, 9, 57] (by decide))
  have Z1293 := (m.lowC 25 0 [24, 27, 17, 9, 57] (by decide))
  have Z1294 := (m.lowC 25 0 [24, 29, 17, 9, 57] (by decide))
  have Z1295 := (m.lowC 25 0 [27, 29, 17, 9, 57] (by decide))
  have Z1296 := (m.upC 25 1 [24, 27, 29] (by decide))
  have Z1300 := (m.upC 25 1 [24, 29, 17] (by decide))
  have Z1306 := (m.upC 25 1 [27, 29, 17] (by decide))
  have Z1307 := (m.upC 25 1 [27, 29, 9] (by decide))
  have Z1309 := (m.upC 25 1 [27, 17, 9] (by decide))
  have Z1312 := (m.upC 25 1 [29, 17, 9] (by decide))
  have Z1317 := (m.lowC 25 1 [24, 27, 29, 17, 57] (by decide))
  have Z1318 := (m.lowC 25 1 [24, 27, 29, 9, 57] (by decide))
  have Z1319 := (m.lowC 25 1 [24, 27, 17, 9, 57] (by decide))
  have Z1320 := (m.lowC 25 1 [24, 29, 17, 9, 57] (by decide))
  have Z1321 := (m.lowC 25 1 [27, 29, 17, 9, 57] (by decide))
  have Z1322 := (m.sepC 26 (by decide))
  have Z1336 := (m.upC 26 0 [24, 18, 10] (by decide))
  have Z1343 := (m.lowC 26 0 [27, 24, 30, 18, 10] (by decide))
  have Z1344 := (m.lowC 26 0 [27, 24, 30, 18, 58] (by decide))
  have Z1345 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1346 := (m.lowC 26 0 [27, 24, 18, 10, 58] (by decide))
  have Z1347 := (m.lowC 26 0 [27, 30, 18, 10, 58] (by decide))
  have Z1348 := (m.lowC 26 0 [24, 30, 18, 10, 58] (by decide))
  have Z1349 := (m.upC 26 1 [27, 24, 30] (by decide))
  have Z1350 := (m.upC 26 1 [27, 24, 18] (by decide))
  have Z1351 := (m.upC 26 1 [27, 24, 10] (by decide))
  have Z1353 := (m.upC 26 1 [27, 30, 18] (by decide))
  have Z1354 := (m.upC 26 1 [27, 30, 10] (by decide))
  have Z1360 := (m.upC 26 1 [24, 30, 10] (by decide))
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
  have Z1430 := (m.upC 28 0 [29, 30, 20] (by decide))
  have Z1431 := (m.upC 28 0 [29, 30, 12] (by decide))
  have Z1433 := (m.upC 28 0 [29, 24, 20] (by decide))
  have Z1434 := (m.upC 28 0 [29, 24, 12] (by decide))
  have Z1436 := (m.upC 28 0 [29, 20, 12] (by decide))
  have Z1440 := (m.upC 28 0 [30, 24, 12] (by decide))
  have Z1442 := (m.upC 28 0 [30, 20, 12] (by decide))
  have Z1445 := (m.upC 28 0 [24, 20, 12] (by decide))
  have Z1449 := (m.lowC 28 0 [29, 30, 24, 20, 12] (by decide))
  have Z1450 := (m.lowC 28 0 [29, 30, 24, 20, 60] (by decide))
  have Z1451 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
  have Z1452 := (m.lowC 28 0 [29, 30, 20, 12, 60] (by decide))
  have Z1453 := (m.lowC 28 0 [29, 24, 20, 12, 60] (by decide))
  have Z1454 := (m.lowC 28 0 [30, 24, 20, 12, 60] (by decide))
  have Z1455 := (m.upC 28 1 [29, 30, 24] (by decide))
  have Z1456 := (m.upC 28 1 [29, 30, 20] (by decide))
  have Z1457 := (m.upC 28 1 [29, 30, 12] (by decide))
  have Z1459 := (m.upC 28 1 [29, 24, 20] (by decide))
  have Z1460 := (m.upC 28 1 [29, 24, 12] (by decide))
  have Z1462 := (m.upC 28 1 [29, 20, 12] (by decide))
  have Z1465 := (m.upC 28 1 [30, 24, 20] (by decide))
  have Z1466 := (m.upC 28 1 [30, 24, 12] (by decide))
  have Z1468 := (m.upC 28 1 [30, 20, 12] (by decide))
  have Z1471 := (m.upC 28 1 [24, 20, 12] (by decide))
  have Z1475 := (m.lowC 28 1 [29, 30, 24, 20, 12] (by decide))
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
  have Z1512 := (m.upC 29 1 [28, 25, 21] (by decide))
  have Z1513 := (m.upC 29 1 [28, 25, 13] (by decide))
  have Z1514 := (m.upC 29 1 [28, 25, 61] (by decide))
  have Z1516 := (m.upC 29 1 [28, 21, 61] (by decide))
  have Z1517 := (m.upC 29 1 [28, 13, 61] (by decide))
  have Z1525 := (m.upC 29 1 [25, 21, 61] (by decide))
  have Z1526 := (m.upC 29 1 [25, 13, 61] (by decide))
  have Z1528 := (m.lowC 29 1 [28, 31, 25, 21, 13] (by decide))
  have Z1529 := (m.lowC 29 1 [28, 31, 25, 21, 61] (by decide))
  have Z1530 := (m.lowC 29 1 [28, 31, 25, 13, 61] (by decide))
  have Z1531 := (m.lowC 29 1 [28, 31, 21, 13, 61] (by decide))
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
  have Z1560 := (m.lowC 30 0 [28, 26, 22, 14, 62] (by decide))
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
  have Z1589 := (m.upC 31 0 [30, 29, 23] (by decide))
  have Z1590 := (m.upC 31 0 [30, 29, 15] (by decide))
  have Z1601 := (m.upC 31 0 [29, 23, 15] (by decide))
  have Z1602 := (m.upC 31 0 [29, 23, 63] (by decide))
  have Z1607 := (m.upC 31 0 [23, 15, 63] (by decide))
  have Z1608 := (m.lowC 31 0 [30, 29, 27, 23, 15] (by decide))
  have Z1609 := (m.lowC 31 0 [30, 29, 27, 23, 63] (by decide))
  have Z1610 := (m.lowC 31 0 [30, 29, 27, 15, 63] (by decide))
  have Z1611 := (m.lowC 31 0 [30, 29, 23, 15, 63] (by decide))
  have Z1612 := (m.lowC 31 0 [30, 27, 23, 15, 63] (by decide))
  have Z1613 := (m.lowC 31 0 [29, 27, 23, 15, 63] (by decide))
  have Z1640 := (m.sepC 32 (by decide))
  have Z1644 := (m.upC 32 0 [33, 34, 0] (by decide))
  have Z1647 := (m.upC 32 0 [33, 36, 0] (by decide))
  have Z1649 := (m.upC 32 0 [33, 40, 0] (by decide))
  have Z1659 := (m.upC 32 0 [36, 48, 0] (by decide))
  have Z1661 := (m.lowC 32 0 [33, 34, 36, 40, 48] (by decide))
  have Z1670 := (m.upC 32 1 [33, 34, 0] (by decide))
  have Z1673 := (m.upC 32 1 [33, 36, 0] (by decide))
  have Z1676 := (m.upC 32 1 [33, 48, 0] (by decide))
  have Z1679 := (m.upC 32 1 [34, 36, 0] (by decide))
  have Z1682 := (m.upC 32 1 [34, 48, 0] (by decide))
  have Z1685 := (m.upC 32 1 [36, 48, 0] (by decide))
  have Z1687 := (m.lowC 32 1 [33, 34, 36, 40, 48] (by decide))
  have Z1693 := (m.sepC 33 (by decide))
  have Z1696 := (m.upC 33 0 [32, 35, 49] (by decide))
  have Z1699 := (m.upC 33 0 [32, 37, 49] (by decide))
  have Z1701 := (m.upC 33 0 [32, 41, 49] (by decide))
  have Z1705 := (m.upC 33 0 [35, 37, 49] (by decide))
  have Z1707 := (m.upC 33 0 [35, 41, 49] (by decide))
  have Z1710 := (m.upC 33 0 [37, 41, 49] (by decide))
  have Z1715 := (m.lowC 33 0 [32, 35, 37, 41, 1] (by decide))
  have Z1716 := (m.lowC 33 0 [32, 35, 37, 49, 1] (by decide))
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
  have Z1747 := (m.upC 34 0 [35, 32, 38] (by decide))
  have Z1749 := (m.upC 34 0 [35, 32, 50] (by decide))
  have Z1752 := (m.upC 34 0 [35, 38, 50] (by decide))
  have Z1758 := (m.upC 34 0 [32, 38, 50] (by decide))
  have Z1768 := (m.lowC 34 0 [35, 32, 38, 42, 2] (by decide))
  have Z1783 := (m.upC 34 1 [32, 38, 42] (by decide))
  have Z1784 := (m.upC 34 1 [32, 38, 50] (by decide))
  have Z1786 := (m.upC 34 1 [32, 42, 50] (by decide))
  have Z1789 := (m.upC 34 1 [38, 42, 50] (by decide))
  have Z1795 := (m.lowC 34 1 [35, 32, 38, 50, 2] (by decide))
  have Z1801 := (m.upC 35 0 [34, 33, 43] (by decide))
  have Z1803 := (m.upC 35 0 [34, 33, 3] (by decide))
  have Z1804 := (m.upC 35 0 [34, 39, 43] (by decide))
  have Z1807 := (m.upC 35 0 [34, 43, 51] (by decide))
  have Z1810 := (m.upC 35 0 [33, 39, 43] (by decide))
  have Z1816 := (m.upC 35 0 [39, 43, 51] (by decide))
  have Z1822 := (m.lowC 35 0 [34, 33, 39, 51, 3] (by decide))
  have Z1852 := (m.sepC 36 (by decide))
  have Z1860 := (m.upC 36 0 [37, 44, 52] (by decide))
  have Z1863 := (m.upC 36 0 [38, 32, 44] (by decide))
  have Z1864 := (m.upC 36 0 [38, 32, 52] (by decide))
  have Z1866 := (m.upC 36 0 [38, 44, 52] (by decide))
  have Z1869 := (m.upC 36 0 [32, 44, 52] (by decide))
  have Z1874 := (m.lowC 36 0 [37, 38, 32, 44, 4] (by decide))
  have Z1875 := (m.lowC 36 0 [37, 38, 32, 52, 4] (by decide))
  have Z1876 := (m.lowC 36 0 [37, 38, 44, 52, 4] (by decide))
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
  have Z1905 := (m.sepC 37 (by decide))
  have Z1909 := (m.upC 37 0 [36, 39, 5] (by decide))
  have Z1912 := (m.upC 37 0 [36, 33, 5] (by decide))
  have Z1914 := (m.upC 37 0 [36, 45, 5] (by decide))
  have Z1915 := (m.upC 37 0 [36, 53, 5] (by decide))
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
  have Z2013 := (m.upC 39 0 [38, 37, 47] (by decide))
  have Z2016 := (m.upC 39 0 [38, 35, 47] (by decide))
  have Z2022 := (m.upC 39 0 [37, 35, 47] (by decide))
  have Z2034 := (m.lowC 39 0 [38, 37, 35, 55, 7] (by decide))
  have Z2035 := (m.lowC 39 0 [38, 37, 47, 55, 7] (by decide))
  have Z2040 := (m.upC 39 1 [38, 37, 55] (by decide))
  have Z2045 := (m.upC 39 1 [38, 47, 55] (by decide))
  have Z2051 := (m.upC 39 1 [37, 47, 55] (by decide))
  have Z2059 := (m.lowC 39 1 [38, 37, 35, 47, 7] (by decide))
  have Z2070 := (m.upC 40 0 [41, 44, 56] (by decide))
  have Z2072 := (m.upC 40 0 [41, 32, 56] (by decide))
  have Z2074 := (m.upC 40 0 [41, 56, 8] (by decide))
  have Z2081 := (m.upC 40 0 [44, 32, 56] (by decide))
  have Z2083 := (m.upC 40 0 [44, 56, 8] (by decide))
  have Z2086 := (m.lowC 40 0 [41, 42, 44, 32, 8] (by decide))
  have Z2117 := (m.sepC 41 (by decide))
  have Z2118 := (m.upC 41 0 [40, 43, 45] (by decide))
  have Z2121 := (m.upC 41 0 [40, 43, 9] (by decide))
  have Z2122 := (m.upC 41 0 [40, 45, 33] (by decide))
  have Z2124 := (m.upC 41 0 [40, 45, 9] (by decide))
  have Z2126 := (m.upC 41 0 [40, 33, 9] (by decide))
  have Z2128 := (m.upC 41 0 [43, 45, 33] (by decide))
  have Z2130 := (m.upC 41 0 [43, 45, 9] (by decide))
  have Z2132 := (m.upC 41 0 [43, 33, 9] (by decide))
  have Z2135 := (m.upC 41 0 [45, 33, 9] (by decide))
  have Z2142 := (m.lowC 41 0 [40, 45, 33, 57, 9] (by decide))
  have Z2161 := (m.upC 41 1 [45, 33, 9] (by decide))
  have Z2164 := (m.lowC 41 1 [40, 43, 45, 33, 57] (by decide))
  have Z2165 := (m.lowC 41 1 [40, 43, 45, 33, 9] (by decide))
  have Z2166 := (m.lowC 41 1 [40, 43, 45, 57, 9] (by decide))
  have Z2167 := (m.lowC 41 1 [40, 43, 33, 57, 9] (by decide))
  have Z2168 := (m.lowC 41 1 [40, 45, 33, 57, 9] (by decide))
  have Z2169 := (m.lowC 41 1 [43, 45, 33, 57, 9] (by decide))
  have Z2170 := (m.sepC 42 (by decide))
  have Z2214 := (m.upC 42 1 [46, 34, 10] (by decide))
  have Z2217 := (m.lowC 42 1 [43, 40, 46, 34, 58] (by decide))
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
  have Z2245 := (m.lowC 43 0 [42, 41, 47, 35, 11] (by decide))
  have Z2276 := (m.sepC 44 (by decide))
  have Z2277 := (m.upC 44 0 [45, 46, 40] (by decide))
  have Z2278 := (m.upC 44 0 [45, 46, 36] (by decide))
  have Z2280 := (m.upC 44 0 [45, 46, 12] (by decide))
  have Z2281 := (m.upC 44 0 [45, 40, 36] (by decide))
  have Z2283 := (m.upC 44 0 [45, 40, 12] (by decide))
  have Z2285 := (m.upC 44 0 [45, 36, 12] (by decide))
  have Z2287 := (m.upC 44 0 [46, 40, 36] (by decide))
  have Z2289 := (m.upC 44 0 [46, 40, 12] (by decide))
  have Z2294 := (m.upC 44 0 [40, 36, 12] (by decide))
  have Z2297 := (m.lowC 44 0 [45, 46, 40, 36, 60] (by decide))
  have Z2299 := (m.lowC 44 0 [45, 46, 40, 60, 12] (by decide))
  have Z2300 := (m.lowC 44 0 [45, 46, 36, 60, 12] (by decide))
  have Z2301 := (m.lowC 44 0 [45, 40, 36, 60, 12] (by decide))
  have Z2302 := (m.lowC 44 0 [46, 40, 36, 60, 12] (by decide))
  have Z2304 := (m.upC 44 1 [45, 46, 36] (by decide))
  have Z2306 := (m.upC 44 1 [45, 46, 12] (by decide))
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
  have Z2341 := (m.upC 45 0 [47, 41, 61] (by decide))
  have Z2343 := (m.upC 45 0 [47, 37, 61] (by decide))
  have Z2345 := (m.upC 45 0 [47, 61, 13] (by decide))
  have Z2346 := (m.upC 45 0 [41, 37, 61] (by decide))
  have Z2348 := (m.upC 45 0 [41, 61, 13] (by decide))
  have Z2351 := (m.lowC 45 0 [44, 47, 41, 37, 13] (by decide))
  have Z2355 := (m.lowC 45 0 [47, 41, 37, 61, 13] (by decide))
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
  have Z2376 := (m.lowC 45 1 [44, 47, 41, 37, 61] (by decide))
  have Z2377 := (m.lowC 45 1 [44, 47, 41, 37, 13] (by decide))
  have Z2378 := (m.lowC 45 1 [44, 47, 41, 61, 13] (by decide))
  have Z2379 := (m.lowC 45 1 [44, 47, 37, 61, 13] (by decide))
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
  have Z2439 := (m.upC 47 0 [46, 45, 15] (by decide))
  have Z2442 := (m.upC 47 0 [46, 43, 15] (by decide))
  have Z2448 := (m.upC 47 0 [45, 43, 15] (by decide))
  have Z2459 := (m.lowC 47 0 [46, 45, 39, 63, 15] (by decide))
  have Z2463 := (m.upC 47 1 [46, 45, 39] (by decide))
  have Z2464 := (m.upC 47 1 [46, 45, 63] (by decide))
  have Z2465 := (m.upC 47 1 [46, 45, 15] (by decide))
  have Z2469 := (m.upC 47 1 [46, 39, 63] (by decide))
  have Z2471 := (m.upC 47 1 [46, 63, 15] (by decide))
  have Z2475 := (m.upC 47 1 [45, 39, 63] (by decide))
  have Z2477 := (m.upC 47 1 [45, 63, 15] (by decide))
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
  have Z2545 := (m.upC 49 0 [48, 51, 17] (by decide))
  have Z2548 := (m.upC 49 0 [48, 53, 17] (by decide))
  have Z2554 := (m.upC 49 0 [51, 53, 17] (by decide))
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
  have Z2598 := (m.upC 50 0 [51, 48, 18] (by decide))
  have Z2601 := (m.upC 50 0 [51, 54, 18] (by decide))
  have Z2607 := (m.upC 50 0 [48, 54, 18] (by decide))
  have Z2613 := (m.upC 50 0 [54, 34, 18] (by decide))
  have Z2615 := (m.lowC 50 0 [51, 48, 54, 58, 34] (by decide))
  have Z2616 := (m.lowC 50 0 [51, 48, 54, 58, 18] (by decide))
  have Z2618 := (m.lowC 50 0 [51, 48, 58, 34, 18] (by decide))
  have Z2619 := (m.lowC 50 0 [51, 54, 58, 34, 18] (by decide))
  have Z2620 := (m.lowC 50 0 [48, 54, 58, 34, 18] (by decide))
  have Z2623 := (m.upC 50 1 [51, 48, 34] (by decide))
  have Z2624 := (m.upC 50 1 [51, 48, 18] (by decide))
  have Z2626 := (m.upC 50 1 [51, 54, 34] (by decide))
  have Z2630 := (m.upC 50 1 [51, 34, 18] (by decide))
  have Z2632 := (m.upC 50 1 [48, 54, 34] (by decide))
  have Z2633 := (m.upC 50 1 [48, 54, 18] (by decide))
  have Z2636 := (m.upC 50 1 [48, 34, 18] (by decide))
  have Z2639 := (m.upC 50 1 [54, 34, 18] (by decide))
  have Z2641 := (m.lowC 50 1 [51, 48, 54, 58, 34] (by decide))
  have Z2642 := (m.lowC 50 1 [51, 48, 54, 58, 18] (by decide))
  have Z2643 := (m.lowC 50 1 [51, 48, 54, 34, 18] (by decide))
  have Z2644 := (m.lowC 50 1 [51, 48, 58, 34, 18] (by decide))
  have Z2645 := (m.lowC 50 1 [51, 54, 58, 34, 18] (by decide))
  have Z2646 := (m.lowC 50 1 [48, 54, 58, 34, 18] (by decide))
  have Z2647 := (m.sepC 51 (by decide))
  have Z2649 := (m.upC 51 0 [50, 49, 59] (by decide))
  have Z2650 := (m.upC 51 0 [50, 49, 35] (by decide))
  have Z2651 := (m.upC 51 0 [50, 49, 19] (by decide))
  have Z2655 := (m.upC 51 0 [50, 59, 35] (by decide))
  have Z2656 := (m.upC 51 0 [50, 59, 19] (by decide))
  have Z2657 := (m.upC 51 0 [50, 35, 19] (by decide))
  have Z2661 := (m.upC 51 0 [49, 59, 35] (by decide))
  have Z2662 := (m.upC 51 0 [49, 59, 19] (by decide))
  have Z2663 := (m.upC 51 0 [49, 35, 19] (by decide))
  have Z2667 := (m.upC 51 0 [59, 35, 19] (by decide))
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
  have Z2697 := (m.lowC 51 1 [50, 49, 59, 35, 19] (by decide))
  have Z2700 := (m.sepC 52 (by decide))
  have Z2701 := (m.upC 52 0 [53, 54, 48] (by decide))
  have Z2703 := (m.upC 52 0 [53, 54, 36] (by decide))
  have Z2704 := (m.upC 52 0 [53, 54, 20] (by decide))
  have Z2706 := (m.upC 52 0 [53, 48, 36] (by decide))
  have Z2707 := (m.upC 52 0 [53, 48, 20] (by decide))
  have Z2710 := (m.upC 52 0 [53, 36, 20] (by decide))
  have Z2713 := (m.upC 52 0 [54, 48, 20] (by decide))
  have Z2721 := (m.lowC 52 0 [53, 54, 48, 60, 36] (by decide))
  have Z2722 := (m.lowC 52 0 [53, 54, 48, 60, 20] (by decide))
  have Z2723 := (m.lowC 52 0 [53, 54, 48, 36, 20] (by decide))
  have Z2724 := (m.lowC 52 0 [53, 54, 60, 36, 20] (by decide))
  have Z2725 := (m.lowC 52 0 [53, 48, 60, 36, 20] (by decide))
  have Z2726 := (m.lowC 52 0 [54, 48, 60, 36, 20] (by decide))
  have Z2729 := (m.upC 52 1 [53, 54, 36] (by decide))
  have Z2730 := (m.upC 52 1 [53, 54, 20] (by decide))
  have Z2733 := (m.upC 52 1 [53, 48, 20] (by decide))
  have Z2736 := (m.upC 52 1 [53, 36, 20] (by decide))
  have Z2738 := (m.upC 52 1 [54, 48, 36] (by decide))
  have Z2739 := (m.upC 52 1 [54, 48, 20] (by decide))
  have Z2742 := (m.upC 52 1 [54, 36, 20] (by decide))
  have Z2745 := (m.upC 52 1 [48, 36, 20] (by decide))
  have Z2747 := (m.lowC 52 1 [53, 54, 48, 60, 36] (by decide))
  have Z2748 := (m.lowC 52 1 [53, 54, 48, 60, 20] (by decide))
  have Z2750 := (m.lowC 52 1 [53, 54, 60, 36, 20] (by decide))
  have Z2751 := (m.lowC 52 1 [53, 48, 60, 36, 20] (by decide))
  have Z2752 := (m.lowC 52 1 [54, 48, 60, 36, 20] (by decide))
  have Z2753 := (m.sepC 53 (by decide))
  have Z2758 := (m.upC 53 0 [52, 49, 61] (by decide))
  have Z2759 := (m.upC 53 0 [52, 49, 37] (by decide))
  have Z2760 := (m.upC 53 0 [52, 49, 21] (by decide))
  have Z2761 := (m.upC 53 0 [52, 61, 37] (by decide))
  have Z2762 := (m.upC 53 0 [52, 61, 21] (by decide))
  have Z2770 := (m.upC 53 0 [49, 61, 37] (by decide))
  have Z2771 := (m.upC 53 0 [49, 61, 21] (by decide))
  have Z2776 := (m.lowC 53 0 [52, 55, 49, 37, 21] (by decide))
  have Z2777 := (m.lowC 53 0 [52, 55, 61, 37, 21] (by decide))
  have Z2779 := (m.lowC 53 0 [55, 49, 61, 37, 21] (by decide))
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
  have Z2804 := (m.lowC 53 1 [52, 49, 61, 37, 21] (by decide))
  have Z2806 := (m.sepC 54 (by decide))
  have Z2817 := (m.upC 54 0 [52, 50, 62] (by decide))
  have Z2818 := (m.upC 54 0 [52, 50, 38] (by decide))
  have Z2819 := (m.upC 54 0 [52, 50, 22] (by decide))
  have Z2820 := (m.upC 54 0 [52, 62, 38] (by decide))
  have Z2821 := (m.upC 54 0 [52, 62, 22] (by decide))
  have Z2823 := (m.upC 54 0 [50, 62, 38] (by decide))
  have Z2824 := (m.upC 54 0 [50, 62, 22] (by decide))
  have Z2829 := (m.lowC 54 0 [55, 52, 50, 38, 22] (by decide))
  have Z2830 := (m.lowC 54 0 [55, 52, 62, 38, 22] (by decide))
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
  have Z2858 := (m.lowC 54 1 [52, 50, 62, 38, 22] (by decide))
  have Z2859 := (m.sepC 55 (by decide))
  have Z2886 := (m.upC 55 1 [54, 53, 51] (by decide))
  have Z2887 := (m.upC 55 1 [54, 53, 63] (by decide))
  have Z2890 := (m.upC 55 1 [54, 51, 63] (by decide))
  have Z2891 := (m.upC 55 1 [54, 51, 39] (by decide))
  have Z2892 := (m.upC 55 1 [54, 51, 23] (by decide))
  have Z2893 := (m.upC 55 1 [54, 63, 39] (by decide))
  have Z2894 := (m.upC 55 1 [54, 63, 23] (by decide))
  have Z2895 := (m.upC 55 1 [54, 39, 23] (by decide))
  have Z2896 := (m.upC 55 1 [53, 51, 63] (by decide))
  have Z2897 := (m.upC 55 1 [53, 51, 39] (by decide))
  have Z2898 := (m.upC 55 1 [53, 51, 23] (by decide))
  have Z2899 := (m.upC 55 1 [53, 63, 39] (by decide))
  have Z2900 := (m.upC 55 1 [53, 63, 23] (by decide))
  have Z2901 := (m.upC 55 1 [53, 39, 23] (by decide))
  have Z2902 := (m.upC 55 1 [51, 63, 39] (by decide))
  have Z2903 := (m.upC 55 1 [51, 63, 23] (by decide))
  have Z2904 := (m.upC 55 1 [51, 39, 23] (by decide))
  have Z2905 := (m.upC 55 1 [63, 39, 23] (by decide))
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
  have Z2926 := (m.upC 56 0 [48, 40] (by decide))
  have Z2927 := (m.upC 56 0 [48, 24] (by decide))
  have Z2928 := (m.upC 56 0 [40, 24] (by decide))
  have Z2929 := (m.lowC 56 0 [57, 58, 60, 48, 40, 24] (by decide))
  have Z2943 := (m.upC 56 1 [48, 24] (by decide))
  have Z2945 := (m.lowC 56 1 [57, 58, 60, 48, 40, 24] (by decide))
  have Z3052 := (m.sepC 59 (by decide))
  have Z3074 := (m.lowC 59 0 [58, 57, 63, 51, 27] (by decide))
  have Z3096 := (m.upC 59 1 [63, 51, 27] (by decide))
  have Z3099 := (m.lowC 59 1 [58, 57, 63, 51, 43] (by decide))
  have Z3100 := (m.lowC 59 1 [58, 57, 63, 51, 27] (by decide))
  have Z3101 := (m.lowC 59 1 [58, 57, 63, 43, 27] (by decide))
  have Z3102 := (m.lowC 59 1 [58, 57, 51, 43, 27] (by decide))
  have Z3104 := (m.lowC 59 1 [57, 63, 51, 43, 27] (by decide))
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
  have Z3167 := (m.upC 61 0 [60, 53, 29] (by decide))
  have Z3178 := (m.upC 61 0 [53, 45, 29] (by decide))
  have Z3179 := (m.lowC 61 0 [60, 63, 57, 53, 45] (by decide))
  have Z3180 := (m.lowC 61 0 [60, 63, 57, 53, 29] (by decide))
  have Z3181 := (m.lowC 61 0 [60, 63, 57, 45, 29] (by decide))
  have Z3182 := (m.lowC 61 0 [60, 63, 53, 45, 29] (by decide))
  have Z3183 := (m.lowC 61 0 [60, 57, 53, 45, 29] (by decide))
  have Z3184 := (m.lowC 61 0 [63, 57, 53, 45, 29] (by decide))
  have Z3198 := (m.upC 61 1 [63, 53, 45] (by decide))
  have Z3200 := (m.upC 61 1 [63, 45, 29] (by decide))
  have Z3204 := (m.upC 61 1 [53, 45, 29] (by decide))
  have Z3205 := (m.lowC 61 1 [60, 63, 57, 53, 45] (by decide))
  have Z3206 := (m.lowC 61 1 [60, 63, 57, 53, 29] (by decide))
  have Z3207 := (m.lowC 61 1 [60, 63, 57, 45, 29] (by decide))
  have Z3208 := (m.lowC 61 1 [60, 63, 53, 45, 29] (by decide))
  have Z3209 := (m.lowC 61 1 [60, 57, 53, 45, 29] (by decide))
  have Z3210 := (m.lowC 61 1 [63, 57, 53, 45, 29] (by decide))
  have Z3211 := (m.sepC 62 (by decide))
  have Z3231 := (m.upC 62 0 [54, 46, 30] (by decide))
  have Z3232 := (m.lowC 62 0 [63, 60, 58, 54, 46] (by decide))
  have Z3233 := (m.lowC 62 0 [63, 60, 58, 54, 30] (by decide))
  have Z3234 := (m.lowC 62 0 [63, 60, 58, 46, 30] (by decide))
  have Z3236 := (m.lowC 62 0 [63, 58, 54, 46, 30] (by decide))
  have Z3237 := (m.lowC 62 0 [60, 58, 54, 46, 30] (by decide))
  have Z3245 := (m.upC 62 1 [63, 54, 46] (by decide))
  have Z3246 := (m.upC 62 1 [63, 54, 30] (by decide))
  have Z3247 := (m.upC 62 1 [63, 46, 30] (by decide))
  have Z3257 := (m.upC 62 1 [54, 46, 30] (by decide))
  have Z3258 := (m.lowC 62 1 [63, 60, 58, 54, 46] (by decide))
  have Z3259 := (m.lowC 62 1 [63, 60, 58, 54, 30] (by decide))
  have Z3260 := (m.lowC 62 1 [63, 60, 58, 46, 30] (by decide))
  have Z3261 := (m.lowC 62 1 [63, 60, 54, 46, 30] (by decide))
  have Z3263 := (m.lowC 62 1 [60, 58, 54, 46, 30] (by decide))
  have Z3264 := (m.sepC 63 (by decide))
  have Z3265 := (m.upC 63 0 [62, 61, 59] (by decide))
  have Z3267 := (m.upC 63 0 [62, 61, 47] (by decide))
  have Z3268 := (m.upC 63 0 [62, 61, 31] (by decide))
  have Z3270 := (m.upC 63 0 [62, 59, 47] (by decide))
  have Z3271 := (m.upC 63 0 [62, 59, 31] (by decide))
  have Z3274 := (m.upC 63 0 [62, 47, 31] (by decide))
  have Z3276 := (m.upC 63 0 [61, 59, 47] (by decide))
  have Z3277 := (m.upC 63 0 [61, 59, 31] (by decide))
  have Z3280 := (m.upC 63 0 [61, 47, 31] (by decide))
  have Z3283 := (m.upC 63 0 [59, 47, 31] (by decide))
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
  have Z3317 := (m.bitC 0 0 (by decide))
  have Z3318 := (m.conC 0 (by decide))
  have Z3319 := (m.bitC 0 1 (by decide))
  have Z3320 := (m.conC 1 (by decide))
  have Z3321 := (m.bitC 0 2 (by decide))
  have Z3323 := (m.bitC 0 3 (by decide))
  have Z3325 := (m.bitC 0 4 (by decide))
  have Z3327 := (m.bitC 0 5 (by decide))
  have Z3328 := (m.conC 5 (by decide))
  have Z3331 := (m.conC 7 (by decide))
  have Z3333 := (m.conC 8 (by decide))
  have Z3335 := (m.conC 9 (by decide))
  have Z3337 := (m.conC 10 (by decide))
  have Z3339 := (m.conC 11 (by decide))
  have Z3341 := (m.conC 6 (by decide))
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
  have Z3388 := (m.bitC 6 4 (by decide))
  have Z3390 := (m.bitC 6 5 (by decide))
  have Z3408 := (m.bitC 8 4 (by decide))
  have Z3412 := (m.bitC 9 0 (by decide))
  have Z3413 := (m.bitC 9 1 (by decide))
  have Z3415 := (m.bitC 9 2 (by decide))
  have Z3417 := (m.bitC 9 3 (by decide))
  have Z3418 := (m.bitC 9 4 (by decide))
  have Z3424 := (m.bitC 10 1 (by decide))
  have Z3425 := (m.bitC 10 2 (by decide))
  have Z3427 := (m.bitC 10 3 (by decide))
  have Z3432 := (m.bitC 11 0 (by decide))
  have Z3433 := (m.bitC 11 1 (by decide))
  have Z3434 := (m.bitC 11 2 (by decide))
  have Z3441 := (m.bitC 12 0 (by decide))
  have Z3443 := (m.bitC 12 1 (by decide))
  have Z3445 := (m.bitC 12 2 (by decide))
  have Z3446 := (m.bitC 12 3 (by decide))
  have Z3458 := (m.bitC 13 5 (by decide))
  have Z3467 := (m.bitC 14 5 (by decide))
  have Z3469 := (m.bitC 15 0 (by decide))
  have Z3470 := (m.bitC 15 1 (by decide))
  have Z3471 := (m.bitC 15 2 (by decide))
  have Z3472 := (m.bitC 15 3 (by decide))
  have Z3477 := (m.bitC 16 0 (by decide))
  have Z3483 := (m.bitC 16 3 (by decide))
  have Z3488 := (m.bitC 17 0 (by decide))
  have Z3491 := (m.bitC 17 2 (by decide))
  have Z3495 := (m.bitC 17 4 (by decide))
  have Z3498 := (m.bitC 18 0 (by decide))
  have Z3500 := (m.bitC 18 1 (by decide))
  have Z3501 := (m.bitC 18 2 (by decide))
  have Z3505 := (m.bitC 18 4 (by decide))
  have Z3508 := (m.bitC 19 0 (by decide))
  have Z3509 := (m.bitC 19 1 (by decide))
  have Z3510 := (m.bitC 19 2 (by decide))
  have Z3512 := (m.bitC 19 3 (by decide))
  have Z3515 := (m.bitC 19 5 (by decide))
  have Z3517 := (m.bitC 20 0 (by decide))
  have Z3519 := (m.bitC 20 1 (by decide))
  have Z3521 := (m.bitC 20 2 (by decide))
  have Z3522 := (m.bitC 20 3 (by decide))
  have Z3524 := (m.bitC 20 4 (by decide))
  have Z3531 := (m.bitC 21 3 (by decide))
  have Z3534 := (m.bitC 21 5 (by decide))
  have Z3545 := (m.bitC 23 0 (by decide))
  have Z3546 := (m.bitC 23 1 (by decide))
  have Z3547 := (m.bitC 23 2 (by decide))
  have Z3548 := (m.bitC 23 3 (by decide))
  have Z3550 := (m.bitC 23 4 (by decide))
  have Z3557 := (m.bitC 24 2 (by decide))
  have Z3559 := (m.bitC 24 3 (by decide))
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
  have Z3611 := (m.bitC 30 4 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3614 := (m.bitC 31 0 (by decide))
  have Z3615 := (m.bitC 31 1 (by decide))
  have Z3616 := (m.bitC 31 2 (by decide))
  have Z3617 := (m.bitC 31 3 (by decide))
  have Z3619 := (m.bitC 31 5 (by decide))
  have Z3620 := (m.conC 11 (by decide))
  have Z3623 := (m.bitC 32 1 (by decide))
  have Z3625 := (m.bitC 32 2 (by decide))
  have Z3627 := (m.bitC 32 3 (by decide))
  have Z3629 := (m.bitC 32 4 (by decide))
  have Z3635 := (m.bitC 33 2 (by decide))
  have Z3645 := (m.bitC 34 2 (by decide))
  have Z3654 := (m.bitC 35 2 (by decide))
  have Z3656 := (m.bitC 35 3 (by decide))
  have Z3661 := (m.bitC 36 0 (by decide))
  have Z3663 := (m.bitC 36 1 (by decide))
  have Z3665 := (m.bitC 36 2 (by decide))
  have Z3668 := (m.bitC 36 4 (by decide))
  have Z3670 := (m.bitC 36 5 (by decide))
  have Z3675 := (m.bitC 37 3 (by decide))
  have Z3677 := (m.bitC 37 4 (by decide))
  have Z3686 := (m.bitC 38 4 (by decide))
  have Z3689 := (m.bitC 39 0 (by decide))
  have Z3690 := (m.bitC 39 1 (by decide))
  have Z3696 := (m.bitC 39 5 (by decide))
  have Z3697 := (m.bitC 40 0 (by decide))
  have Z3701 := (m.bitC 40 2 (by decide))
  have Z3703 := (m.bitC 40 3 (by decide))
  have Z3706 := (m.bitC 40 5 (by decide))
  have Z3707 := (m.bitC 41 0 (by decide))
  have Z3708 := (m.bitC 41 1 (by decide))
  have Z3710 := (m.bitC 41 2 (by decide))
  have Z3712 := (m.bitC 41 3 (by decide))
  have Z3713 := (m.bitC 41 4 (by decide))
  have Z3725 := (m.bitC 43 0 (by decide))
  have Z3727 := (m.bitC 43 2 (by decide))
  have Z3733 := (m.bitC 44 0 (by decide))
  have Z3735 := (m.bitC 44 1 (by decide))
  have Z3737 := (m.bitC 44 2 (by decide))
  have Z3739 := (m.bitC 44 4 (by decide))
  have Z3741 := (m.bitC 44 5 (by decide))
  have Z3742 := (m.bitC 45 0 (by decide))
  have Z3746 := (m.bitC 45 3 (by decide))
  have Z3749 := (m.bitC 45 5 (by decide))
  have Z3752 := (m.bitC 46 1 (by decide))
  have Z3754 := (m.bitC 46 3 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3757 := (m.bitC 46 5 (by decide))
  have Z3758 := (m.bitC 47 0 (by decide))
  have Z3759 := (m.bitC 47 1 (by decide))
  have Z3762 := (m.bitC 47 4 (by decide))
  have Z3763 := (m.conC 10 (by decide))
  have Z3771 := (m.bitC 48 3 (by decide))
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
  have Z3810 := (m.bitC 53 0 (by decide))
  have Z3811 := (m.bitC 53 1 (by decide))
  have Z3816 := (m.bitC 53 4 (by decide))
  have Z3817 := (m.bitC 53 5 (by decide))
  have Z3818 := (m.bitC 54 0 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3824 := (m.bitC 54 4 (by decide))
  have Z3825 := (m.bitC 54 5 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3833 := (m.bitC 56 0 (by decide))
  have Z3835 := (m.bitC 56 1 (by decide))
  have Z3837 := (m.bitC 56 2 (by decide))
  have Z3839 := (m.bitC 56 3 (by decide))
  have Z3840 := (m.bitC 56 4 (by decide))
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
  have Z3896 := (m.pairC 1 0 2 1 (by decide))
  have Z3897 := (m.pairC 1 1 2 0 (by decide))
  have Z3898 := (m.pairC 1 1 2 1 (by decide))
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
  have Z3915 := (m.pairC 1 0 35 0 (by decide))
  have Z3916 := (m.pairC 1 1 35 0 (by decide))
  have Z3917 := (m.pairC 1 0 41 0 (by decide))
  have Z3918 := (m.pairC 1 1 41 0 (by decide))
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
  have Z3951 := (m.pairC 2 0 28 0 (by decide))
  have Z3952 := (m.pairC 2 1 28 0 (by decide))
  have Z3955 := (m.pairC 2 0 35 0 (by decide))
  have Z3956 := (m.pairC 2 1 35 0 (by decide))
  have Z3957 := (m.pairC 2 0 41 0 (by decide))
  have Z3958 := (m.pairC 2 1 41 0 (by decide))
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
  have Z3991 := (m.pairC 7 0 35 0 (by decide))
  have Z3992 := (m.pairC 7 1 35 0 (by decide))
  have Z3993 := (m.pairC 7 0 41 0 (by decide))
  have Z3994 := (m.pairC 7 1 41 0 (by decide))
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
  have Z4024 := (m.pairC 11 0 47 0 (by decide))
  have Z4025 := (m.pairC 11 0 49 0 (by decide))
  have Z4026 := (m.pairC 11 0 50 0 (by decide))
  have Z4027 := (m.pairC 11 0 52 0 (by decide))
  have Z4029 := (m.pairC 11 0 59 0 (by decide))
  have Z4030 := (m.pairC 11 0 61 0 (by decide))
  have Z4031 := (m.pairC 11 0 62 0 (by decide))
  have Z4032 := (m.pairC 19 0 25 0 (by decide))
  have Z4033 := (m.pairC 19 0 26 0 (by decide))
  have Z4034 := (m.pairC 19 0 28 0 (by decide))
  have Z4036 := (m.pairC 19 0 35 0 (by decide))
  have Z4037 := (m.pairC 19 0 41 0 (by decide))
  have Z4039 := (m.pairC 19 0 44 0 (by decide))
  have Z4040 := (m.pairC 19 0 47 0 (by decide))
  have Z4041 := (m.pairC 19 0 49 0 (by decide))
  have Z4042 := (m.pairC 19 0 50 0 (by decide))
  have Z4043 := (m.pairC 19 0 52 0 (by decide))
  have Z4045 := (m.pairC 19 0 59 0 (by decide))
  have Z4046 := (m.pairC 19 0 61 0 (by decide))
  have Z4047 := (m.pairC 19 0 62 0 (by decide))
  have Z4048 := (m.pairC 25 0 26 0 (by decide))
  have Z4049 := (m.pairC 25 0 28 0 (by decide))
  have Z4051 := (m.pairC 25 0 35 0 (by decide))
  have Z4052 := (m.pairC 25 0 41 0 (by decide))
  have Z4054 := (m.pairC 25 0 44 0 (by decide))
  have Z4055 := (m.pairC 25 0 47 0 (by decide))
  have Z4056 := (m.pairC 25 0 49 0 (by decide))
  have Z4057 := (m.pairC 25 0 50 0 (by decide))
  have Z4058 := (m.pairC 25 0 52 0 (by decide))
  have Z4060 := (m.pairC 25 0 59 0 (by decide))
  have Z4061 := (m.pairC 25 0 61 0 (by decide))
  have Z4062 := (m.pairC 25 0 62 0 (by decide))
  have Z4063 := (m.pairC 26 0 28 0 (by decide))
  have Z4065 := (m.pairC 26 0 35 0 (by decide))
  have Z4066 := (m.pairC 26 0 41 0 (by decide))
  have Z4068 := (m.pairC 26 0 44 0 (by decide))
  have Z4069 := (m.pairC 26 0 47 0 (by decide))
  have Z4070 := (m.pairC 26 0 49 0 (by decide))
  have Z4071 := (m.pairC 26 0 50 0 (by decide))
  have Z4072 := (m.pairC 26 0 52 0 (by decide))
  have Z4074 := (m.pairC 26 0 59 0 (by decide))
  have Z4075 := (m.pairC 26 0 61 0 (by decide))
  have Z4076 := (m.pairC 26 0 62 0 (by decide))
  have Z4078 := (m.pairC 28 0 35 0 (by decide))
  have Z4079 := (m.pairC 28 0 41 0 (by decide))
  have Z4081 := (m.pairC 28 0 44 0 (by decide))
  have Z4082 := (m.pairC 28 0 47 0 (by decide))
  have Z4083 := (m.pairC 28 0 49 0 (by decide))
  have Z4084 := (m.pairC 28 0 50 0 (by decide))
  have Z4085 := (m.pairC 28 0 52 0 (by decide))
  have Z4087 := (m.pairC 28 0 59 0 (by decide))
  have Z4088 := (m.pairC 28 0 61 0 (by decide))
  have Z4089 := (m.pairC 28 0 62 0 (by decide))
  have Z4102 := (m.pairC 35 0 41 0 (by decide))
  have Z4104 := (m.pairC 35 0 44 0 (by decide))
  have Z4105 := (m.pairC 35 0 47 0 (by decide))
  have Z4106 := (m.pairC 35 0 49 0 (by decide))
  have Z4107 := (m.pairC 35 0 50 0 (by decide))
  have Z4108 := (m.pairC 35 0 52 0 (by decide))
  have Z4110 := (m.pairC 35 0 59 0 (by decide))
  have Z4111 := (m.pairC 35 0 61 0 (by decide))
  have Z4112 := (m.pairC 35 0 62 0 (by decide))
  have Z4114 := (m.pairC 41 0 44 0 (by decide))
  have Z4115 := (m.pairC 41 0 47 0 (by decide))
  have Z4116 := (m.pairC 41 0 49 0 (by decide))
  have Z4117 := (m.pairC 41 0 50 0 (by decide))
  have Z4118 := (m.pairC 41 0 52 0 (by decide))
  have Z4120 := (m.pairC 41 0 59 0 (by decide))
  have Z4121 := (m.pairC 41 0 61 0 (by decide))
  have Z4122 := (m.pairC 41 0 62 0 (by decide))
  have Z4132 := (m.pairC 44 0 47 0 (by decide))
  have Z4133 := (m.pairC 44 0 49 0 (by decide))
  have Z4134 := (m.pairC 44 0 50 0 (by decide))
  have Z4135 := (m.pairC 44 0 52 0 (by decide))
  have Z4137 := (m.pairC 44 0 59 0 (by decide))
  have Z4138 := (m.pairC 44 0 61 0 (by decide))
  have Z4139 := (m.pairC 44 0 62 0 (by decide))
  have Z4140 := (m.pairC 47 0 49 0 (by decide))
  have Z4141 := (m.pairC 47 0 50 0 (by decide))
  have Z4142 := (m.pairC 47 0 52 0 (by decide))
  have Z4144 := (m.pairC 47 0 59 0 (by decide))
  have Z4145 := (m.pairC 47 0 61 0 (by decide))
  have Z4146 := (m.pairC 47 0 62 0 (by decide))
  have Z4147 := (m.pairC 49 0 50 0 (by decide))
  have Z4148 := (m.pairC 49 0 52 0 (by decide))
  have Z4150 := (m.pairC 49 0 59 0 (by decide))
  have Z4151 := (m.pairC 49 0 61 0 (by decide))
  have Z4152 := (m.pairC 49 0 62 0 (by decide))
  have Z4153 := (m.pairC 50 0 52 0 (by decide))
  have Z4155 := (m.pairC 50 0 59 0 (by decide))
  have Z4156 := (m.pairC 50 0 61 0 (by decide))
  have Z4157 := (m.pairC 50 0 62 0 (by decide))
  have Z4159 := (m.pairC 52 0 59 0 (by decide))
  have Z4160 := (m.pairC 52 0 61 0 (by decide))
  have Z4161 := (m.pairC 52 0 62 0 (by decide))
  have Z4165 := (m.pairC 59 0 61 0 (by decide))
  have Z4166 := (m.pairC 59 0 62 0 (by decide))
  have Z4167 := (m.pairC 61 0 62 0 (by decide))
  intro h32 h44 h58 h59 h96 h100 h105 h107 h120 h122 h123 h125
  have u32 := posOk (f:=f) (i:=32) ((cell (p:=z) (x:=31) (s:=0) (by decide) (by decide)).mpr h32)
  have u44 := posOk (f:=f) (i:=44) ((cell (p:=z) (x:=43) (s:=0) (by decide) (by decide)).mpr h44)
  have u58 := negOk (f:=f) (i:=58) (fun eq => h58 ((cell (p:=z) (x:=57) (s:=0) (by decide) (by decide)).mp eq))
  have u59 := negOk (f:=f) (i:=59) (fun eq => h59 ((cell (p:=z) (x:=58) (s:=0) (by decide) (by decide)).mp eq))
  have u96 := negOk (f:=f) (i:=96) (fun eq => h96 ((cell (p:=z) (x:=31) (s:=1) (by decide) (by decide)).mp eq))
  have u100 := negOk (f:=f) (i:=100) (fun eq => h100 ((cell (p:=z) (x:=35) (s:=1) (by decide) (by decide)).mp eq))
  have u105 := negOk (f:=f) (i:=105) (fun eq => h105 ((cell (p:=z) (x:=40) (s:=1) (by decide) (by decide)).mp eq))
  have u107 := posOk (f:=f) (i:=107) ((cell (p:=z) (x:=42) (s:=1) (by decide) (by decide)).mpr h107)
  have u120 := posOk (f:=f) (i:=120) ((cell (p:=z) (x:=55) (s:=1) (by decide) (by decide)).mpr h120)
  have u122 := negOk (f:=f) (i:=122) (fun eq => h122 ((cell (p:=z) (x:=57) (s:=1) (by decide) (by decide)).mp eq))
  have u123 := negOk (f:=f) (i:=123) (fun eq => h123 ((cell (p:=z) (x:=58) (s:=1) (by decide) (by decide)).mp eq))
  have u125 := negOk (f:=f) (i:=125) (fun eq => h125 ((cell (p:=z) (x:=60) (s:=1) (by decide) (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u6 := Z247
  have u70 := Z248
  have u7 := Z281
  have u71 := Z282
  have u43 := (R u107 Z2170 107)
  have u108 := (R u44 Z2223 44)
  have u56 := (R u120 Z2859 120)
  have u57 := Z2912
  have u121 := Z2913
  have u5 := Z3893
  have u69 := Z3894
  have good : Claims4 f s2458782 := ⟨⟨⟨⟨⟨⟨(R u1 Z6 1),(R u120 Z2792 120),(R u1 Z6 1),(R u1 Z6 1)⟩,⟨(R u65 Z835 65),Z3689,(R u65 Z835 65),(R u65 Z835 65)⟩,⟨Z1431,Z4117,Z1431,Z1431⟩,(R u44 Z2237 44)⟩,⟨⟨(R u71 Z301 71),(R u121 Z2943 121),(R u71 Z301 71),(R u71 Z301 71)⟩,⟨Z976,Z3860,Z976,Z976⟩,(R u32 Z1540 32),Z2374⟩,⟨⟨(R Z496 u43 43),(R u32 Z3283 32),(R Z496 u43 43),(R Z496 u43 43)⟩,⟨(R u7 Z1113 7),Z3947,(R u7 Z1113 7),(R u7 Z1113 7)⟩,(R Z1743 u100 100),(R u121 Z2519 121)⟩,⟨⟨(R u70 Z667 70),Z3488,(R u70 Z667 70),(R u70 Z667 70)⟩,⟨Z1312,Z4025,Z1312,Z1312⟩,(R u7 Z1962 7),Z2661⟩⟩,⟨⟨⟨Z35,(R u120 Z2833 120),Z35,Z35⟩,⟨Z875,Z3737,Z875,Z875⟩,⟨Z1459,Z4145,Z1459,Z1459⟩,Z2289⟩,⟨⟨(R u71 (R u70 Z343 70) 71),(R u57 Z3118 57),(R u71 (R u70 Z343 70) 71),(R u71 (R u70 Z343 70) 71)⟩,⟨Z1000,Z3882,Z1000,Z1000⟩,Z1576,(R u107 Z2409 107)⟩,⟨⟨(R u44 Z543 44),Z3321,(R u44 Z543 44),(R u44 Z543 44)⟩,⟨(R u71 Z1152 71),Z3967,(R u71 Z1152 71),(R u71 Z1152 71)⟩,(R u44 Z1804 44),(R Z2565 u58 58)⟩,⟨⟨(R u7 Z701 7),Z3524,(R u7 Z701 7),(R u7 Z701 7)⟩,⟨Z1351,Z4045,Z1351,Z1351⟩,(R u71 Z2000 71),Z2701⟩⟩,⟨⟨⟨(R u71 (R u65 Z126 65) 71),Z2858,(R u71 (R u65 Z126 65) 71),(R u71 (R u65 Z126 65) 71)⟩,⟨Z903,Z3776,Z903,Z903⟩,⟨(R u32 Z1484 32),Z4167,(R u32 Z1484 32),(R u32 Z1484 32)⟩,Z2329⟩,⟨⟨(R u65 Z405 65),(R (R Z3205 u122 122) u125 125),(R u65 Z405 65),(R u65 Z405 65)⟩,⟨Z1041,Z3908,Z1041,Z1041⟩,(R u32 Z1610 32),Z2432⟩,⟨⟨Z590,Z3378,Z590,Z590⟩,⟨(R u57 Z1223 57),Z3985,(R u57 Z1223 57),(R u57 Z1223 57)⟩,Z1883,(R Z2593 u122 122)⟩,⟨⟨Z739,Z3574,Z739,Z739⟩,⟨(R u32 Z1381 32),(R Z4065 u100 100),(R u32 Z1381 32),(R u32 Z1381 32)⟩,(R u57 Z2072 57),Z2736⟩⟩,⟨⟨⟨(R u70 Z272 70),(R u120 Z2903 120),(R u70 Z272 70),(R u70 Z272 70)⟩,⟨Z942,Z3816,Z942,Z942⟩,Z1514,Z2355⟩,⟨⟨Z450,Z3257,Z450,Z450⟩,⟨(R u6 Z1074 6),Z3928,(R u6 Z1074 6),(R u6 Z1074 6)⟩,(R Z1687 u105 105),(R Z2484 u108 108)⟩,⟨⟨(R Z628 u69 69),Z3427,(R Z628 u69 69),(R Z628 u69 69)⟩,⟨(R u121 Z1260 121),Z4005,(R u121 Z1260 121),(R u121 Z1260 121)⟩,(R u6 Z1923 6),Z2633⟩,⟨⟨(R u1 Z798 1),Z3623,(R u1 Z798 1),(R u1 Z798 1)⟩,⟨Z1404,Z4085,Z1404,Z1404⟩,Z2161,Z2770⟩⟩⟩,⟨⟨⟨⟨(R u1 Z17 1),Z2797,(R u1 Z17 1),(R u1 Z17 1)⟩,⟨Z847,Z3701,Z847,Z847⟩,⟨Z1440,Z4122,Z1440,Z1440⟩,(R u44 Z2241 44)⟩,⟨⟨(R u71 Z309 71),Z3096,(R u71 Z309 71),(R u71 Z309 71)⟩,⟨Z982,Z3864,Z982,Z982⟩,Z1545,Z2379⟩,⟨⟨Z506,(R u120 Z3295 120),Z506,Z506⟩,⟨(R u7 Z1122 7),Z3951,(R u7 Z1122 7),(R u7 Z1122 7)⟩,Z1747,(R u121 Z2528 121)⟩,⟨⟨(R u70 Z674 70),Z3500,(R u70 Z674 70),(R u70 Z674 70)⟩,⟨(R Z1320 u122 122),Z4030,(R Z1320 u122 122),(R Z1320 u122 122)⟩,(R u7 Z1973 7),(R u120 Z2674 120)⟩⟩,⟨⟨⟨(R u6 (R u1 Z42 1) 6),(R u120 Z2837 120),(R u6 (R u1 Z42 1) 6),(R u6 (R u1 Z42 1) 6)⟩,⟨Z882,Z3746,Z882,Z882⟩,⟨Z1466,Z4150,Z1466,Z1466⟩,Z2300⟩,⟨⟨(R u1 Z370 1),Z3158,(R u1 Z370 1),(R u1 Z370 1)⟩,⟨Z1004,Z3886,Z1004,Z1004⟩,(R Z1582 u96 96),(R u107 Z2413 107)⟩,⟨⟨Z559,Z3328,Z559,Z559⟩,⟨Z1158,Z3973,Z1158,Z1158⟩,Z1822,Z2570⟩,⟨⟨Z709,Z3546,Z709,Z709⟩,⟨Z1365,Z4049,Z1365,Z1365⟩,Z2005,Z2707⟩⟩,⟨⟨⟨(R Z189 u100 100),(R u120 Z2891 120),(R Z189 u100 100),(R Z189 u100 100)⟩,⟨Z916,Z3783,Z916,Z916⟩,Z1488,Z2333⟩,⟨⟨Z421,(R (R Z3209 u122 122) u125 125),Z421,Z421⟩,⟨(R Z1051 u69 69),Z3912,(R Z1051 u69 69),(R Z1051 u69 69)⟩,Z1640,(R u44 Z2442 44)⟩,⟨⟨(R Z602 u5 5),Z3385,(R Z602 u5 5),(R Z602 u5 5)⟩,⟨(R u57 Z1231 57),(R Z3991 u100 100),(R u57 Z1231 57),(R u57 Z1231 57)⟩,Z1890,Z2607⟩,⟨⟨(R u32 Z751 32),Z3589,(R u32 Z751 32),(R u32 Z751 32)⟩,⟨Z1385,Z4070,Z1385,Z1385⟩,(R Z2086 u43 43),Z2745⟩⟩,⟨⟨⟨(R u70 Z277 70),(R u120 Z2907 120),(R u70 Z277 70),(R u70 Z277 70)⟩,⟨Z949,Z3824,Z949,Z949⟩,Z1526,Z2359⟩,⟨⟨Z457,(R Z3261 u125 125),Z457,Z457⟩,⟨(R u70 Z1086 70),Z3934,(R u70 Z1086 70),(R u70 Z1086 70)⟩,Z1701,Z2488⟩,⟨⟨(R u6 Z635 6),Z3441,(R u6 Z635 6),(R u6 Z635 6)⟩,⟨Z1274,Z4011,Z1274,Z1274⟩,(R u70 Z1935 70),(R Z2642 u123 123)⟩,⟨⟨(R u1 Z806 1),Z3635,(R u1 Z806 1),(R u1 Z806 1)⟩,⟨Z1411,(R Z4102 u100 100),Z1411,Z1411⟩,(R (R (R Z2167 u105 105) u108 108) u122 122),(R Z2779 u56 56)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z23 65),Z2818,(R u65 Z23 65),(R u65 Z23 65)⟩,⟨Z856,Z3708,Z856,Z856⟩,⟨Z1450,Z4135,Z1450,Z1450⟩,Z2276⟩,⟨⟨(R u71 Z313 71),(R (R (R Z3102 u108 108) u122 122) u123 123),(R u71 Z313 71),(R u71 Z313 71)⟩,⟨Z988,Z3874,Z988,Z988⟩,Z1550,Z2384⟩,⟨⟨(R u107 Z516 107),Z3302,(R u107 Z516 107),(R u107 Z516 107)⟩,⟨(R u7 Z1129 7),Z3957,(R u7 Z1129 7),(R u7 Z1129 7)⟩,(R Z1768 u43 43),Z2537⟩,⟨⟨Z682,Z3509,Z682,Z682⟩,⟨Z1343,Z4034,Z1343,Z1343⟩,(R u7 Z1978 7),(R u120 Z2680 120)⟩⟩,⟨⟨⟨(R u70 (R u65 Z68 65) 70),(R u120 Z2841 120),(R u70 (R u65 Z68 65) 70),(R u70 (R u65 Z68 65) 70)⟩,⟨Z892,Z3756,Z892,Z892⟩,⟨(R Z1476 u125 125),Z4155,(R Z1476 u125 125),(R Z1476 u125 125)⟩,Z2306⟩,⟨⟨(R u1 Z379 1),(R Z3180 u58 58),(R u1 Z379 1),(R u1 Z379 1)⟩,⟨Z1022,Z3900,Z1022,Z1022⟩,Z1586,Z2418⟩,⟨⟨(R Z575 u108 108),Z3337,(R Z575 u108 108),(R Z575 u108 108)⟩,⟨(R u32 Z1174 32),Z3977,(R u32 Z1174 32),(R u32 Z1174 32)⟩,Z1864,Z2579⟩,⟨⟨(R u71 Z721 71),Z3557,(R u71 Z721 71),(R u71 Z721 71)⟩,⟨(R Z1373 u123 123),Z4055,(R Z1373 u123 123),(R Z1373 u123 123)⟩,Z2022,Z2722⟩⟩,⟨⟨⟨(R u6 Z257 6),(R u120 Z2895 120),(R u6 Z257 6),(R u6 Z257 6)⟩,⟨Z926,Z3789,Z926,Z926⟩,(R u32 Z1493 32),Z2337⟩,⟨⟨Z431,(R Z3232 u59 59),Z431,Z431⟩,⟨Z1057,Z3918,Z1057,Z1057⟩,(R u1 Z1659 1),Z2464⟩,⟨⟨Z612,Z3408,Z612,Z612⟩,⟨Z1237,Z3997,Z1237,Z1237⟩,(R Z1901 u69 69),(R Z2618 u59 59)⟩,⟨⟨Z769,Z3611,Z769,Z769⟩,⟨Z1389,Z4075,Z1389,Z1389⟩,Z2122,(R Z2751 u125 125)⟩⟩,⟨⟨⟨(R u7 Z285 7),(R u120 Z2911 120),(R u7 Z285 7),(R u7 Z285 7)⟩,⟨Z953,Z3835,Z953,Z953⟩,(R Z1531 u96 96),Z2363⟩,⟨⟨Z466,Z3267,Z466,Z466⟩,⟨(R u70 Z1095 70),Z3938,(R u70 Z1095 70),(R u70 Z1095 70)⟩,Z1715,(R u57 Z2497 57)⟩,⟨⟨(R u6 Z647 6),Z3458,(R u6 Z647 6),(R u6 Z647 6)⟩,⟨(R Z1293 u58 58),Z4015,(R Z1293 u58 58),(R Z1293 u58 58)⟩,(R u70 Z1944 70),(R Z2646 u123 123)⟩,⟨⟨Z814,Z3661,Z814,Z814⟩,⟨Z1421,(R Z4107 u100 100),Z1421,Z1421⟩,(R (R (R u107 (R Z2217 u105 105) 107) u108 108) u123 123),(R u120 Z2783 120)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z31 65),Z2823,(R u65 Z31 65),(R u65 Z31 65)⟩,⟨Z866,Z3725,Z866,Z866⟩,⟨Z1454,Z4140,Z1454,Z1454⟩,Z2281⟩,⟨⟨(R u7 (R u6 Z317 6) 7),(R u57 Z3111 57),(R u7 (R u6 Z317 6) 7),(R u7 (R u6 Z317 6) 7)⟩,⟨Z995,Z3878,Z995,Z995⟩,Z1571,Z2392⟩,⟨⟨Z528,Z3317,Z528,Z528⟩,⟨(R u71 Z1144 71),Z3963,(R u71 Z1144 71),(R u71 Z1144 71)⟩,(R u107 Z1789 107),Z2554⟩,⟨⟨(R u7 Z694 7),Z3517,(R u7 Z694 7),(R u7 Z694 7)⟩,⟨(R Z1347 u59 59),Z4040,(R Z1347 u59 59),(R Z1347 u59 59)⟩,(R u71 Z1993 71),Z2688⟩⟩,⟨⟨⟨(R u7 (R u1 Z100 1) 7),Z2846,(R u7 (R u1 Z100 1) 7),(R u7 (R u1 Z100 1) 7)⟩,⟨Z897,Z3762,Z897,Z897⟩,⟨(R Z1480 u125 125),Z4160,(R Z1480 u125 125),(R Z1480 u125 125)⟩,(R (R Z2325 u105 105) u125 125)⟩,⟨⟨Z391,(R Z3184 u58 58),Z391,Z391⟩,⟨Z1034,Z3904,Z1034,Z1034⟩,(R u32 Z1602 32),Z2422⟩,⟨⟨(R Z579 u108 108),Z3372,(R Z579 u108 108),(R Z579 u108 108)⟩,⟨(R u120 Z1202 120),Z3981,(R u120 Z1202 120),(R u120 Z1202 120)⟩,(R Z1875 u5 5),(R Z2588 u122 122)⟩,⟨⟨(R u71 Z729 71),Z3566,(R u71 Z729 71),(R u71 Z729 71)⟩,⟨Z1377,Z4060,Z1377,Z1377⟩,(R u120 Z2045 120),Z2726⟩⟩,⟨⟨⟨(R u6 Z262 6),(R u120 Z2899 120),(R u6 Z262 6),(R u6 Z262 6)⟩,⟨Z933,Z3805,Z933,Z933⟩,Z1499,Z2345⟩,⟨⟨Z440,(R Z3237 u59 59),Z440,Z440⟩,⟨(R u6 Z1067 6),Z3924,(R u6 Z1067 6),(R u6 Z1067 6)⟩,(R u65 Z1676 65),Z2475⟩,⟨⟨Z619,Z3417,Z619,Z619⟩,⟨(R u121 Z1252 121),Z4001,(R u121 Z1252 121),(R u121 Z1252 121)⟩,(R u6 Z1912 6),Z2624⟩,⟨⟨(R Z789 u96 96),Z3616,(R Z789 u96 96),(R Z789 u96 96)⟩,⟨(R u32 Z1393 32),Z4081,(R u32 Z1393 32),(R u32 Z1393 32)⟩,(R u44 Z2130 44),Z2759⟩⟩,⟨⟨⟨(R u7 Z295 7),(R u57 Z2926 57),(R u7 Z295 7),(R u7 Z295 7)⟩,⟨Z972,Z3841,Z972,Z972⟩,(R u32 Z1536 32),Z2368⟩,⟨⟨Z473,(R u32 Z3274 32),Z473,Z473⟩,⟨(R u70 Z1102 70),Z3943,(R u70 Z1102 70),(R u70 Z1102 70)⟩,Z1727,(R u57 Z2505 57)⟩,⟨⟨(R u6 Z653 6),Z3471,(R u6 Z653 6),(R u6 Z653 6)⟩,⟨Z1300,(R Z4020 u100 100),Z1300,Z1300⟩,(R u70 Z1950 70),Z2651⟩,⟨⟨(R u65 Z828 65),Z3670,(R u65 Z828 65),(R u65 Z828 65)⟩,⟨(R Z1426 u96 96),(R Z4112 u100 100),(R Z1426 u96 96),(R Z1426 u96 96)⟩,(R (R u107 (R Z2222 u105 105) 107) u123 123),Z2787⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z11 1),(R u120 Z2793 120),(R u1 Z11 1),(R u1 Z11 1)⟩,⟨(R u65 Z837 65),Z3690,(R u65 Z837 65),(R u65 Z837 65)⟩,⟨Z1433,Z4118,Z1433,Z1433⟩,(R u44 Z2238 44)⟩,⟨⟨(R u71 Z302 71),(R (R (R (R u121 (R Z2945 u105 105) 121) u122 122) u123 123) u125 125),(R u71 Z302 71),(R u71 Z302 71)⟩,⟨Z977,Z3861,Z977,Z977⟩,(R u32 Z1541 32),Z2376⟩,⟨⟨(R Z500 u43 43),Z3291,(R Z500 u43 43),(R Z500 u43 43)⟩,⟨(R u7 Z1116 7),Z3948,(R u7 Z1116 7),(R u7 Z1116 7)⟩,Z1744,(R u121 Z2522 121)⟩,⟨⟨(R u70 Z668 70),Z3491,(R u70 Z668 70),(R u70 Z668 70)⟩,⟨(R Z1317 u122 122),Z4026,(R Z1317 u122 122),(R Z1317 u122 122)⟩,(R u7 Z1967 7),Z2662⟩⟩,⟨⟨⟨(R u6 (R u1 Z36 1) 6),(R u120 Z2834 120),(R u6 (R u1 Z36 1) 6),(R u6 (R u1 Z36 1) 6)⟩,⟨Z876,Z3739,Z876,Z876⟩,⟨Z1460,Z4146,Z1460,Z1460⟩,Z2294⟩,⟨⟨(R u71 (R u70 Z344 70) 71),(R u57 Z3122 57),(R u71 (R u70 Z344 70) 71),(R u71 (R u70 Z344 70) 71)⟩,⟨Z1001,Z3883,Z1001,Z1001⟩,Z1578,Z2410⟩,⟨⟨Z548,Z3323,Z548,Z548⟩,⟨(R u71 Z1153 71),Z3968,(R u71 Z1153 71),(R u71 Z1153 71)⟩,(R u44 Z1807 44),(R Z2566 u58 58)⟩,⟨⟨(R u7 Z703 7),Z3531,(R u7 Z703 7),(R u7 Z703 7)⟩,⟨Z1353,Z4046,Z1353,Z1353⟩,(R u71 Z2002 71),Z2703⟩⟩,⟨⟨⟨(R u71 (R u65 Z127 65) 71),(R u120 Z2886 120),(R u71 (R u65 Z127 65) 71),(R u71 (R u65 Z127 65) 71)⟩,⟨Z905,Z3778,Z905,Z905⟩,(R u32 Z1485 32),Z2330⟩,⟨⟨(R u65 Z408 65),(R (R Z3206 u122 122) u125 125),(R u65 Z408 65),(R u65 Z408 65)⟩,⟨Z1043,Z3909,Z1043,Z1043⟩,(R u32 Z1611 32),Z2435⟩,⟨⟨Z596,Z3380,Z596,Z596⟩,⟨(R u57 Z1225 57),Z3986,(R u57 Z1225 57),(R u57 Z1225 57)⟩,Z1884,Z2594⟩,⟨⟨(R u32 Z742 32),Z3575,(R u32 Z742 32),(R u32 Z742 32)⟩,⟨(R u32 Z1382 32),Z4066,(R u32 Z1382 32),(R u32 Z1382 32)⟩,(R u57 Z2074 57),Z2738⟩⟩,⟨⟨⟨(R u70 Z273 70),(R u120 Z2904 120),(R u70 Z273 70),(R u70 Z273 70)⟩,⟨Z945,Z3817,Z945,Z945⟩,Z1516,Z2356⟩,⟨⟨Z451,(R (R Z3258 u123 123) u125 125),Z451,Z451⟩,⟨(R u6 Z1076 6),Z3929,(R u6 Z1076 6),(R u6 Z1076 6)⟩,Z1693,Z2485⟩,⟨⟨(R Z630 u69 69),Z3432,(R Z630 u69 69),(R Z630 u69 69)⟩,⟨(R u121 Z1261 121),Z4006,(R u121 Z1261 121),(R u121 Z1261 121)⟩,(R u6 Z1924 6),Z2636⟩,⟨⟨(R u1 Z800 1),Z3625,(R u1 Z800 1),(R u1 Z800 1)⟩,⟨Z1405,Z4087,Z1405,Z1405⟩,(R (R (R Z2164 u105 105) u108 108) u122 122),Z2771⟩⟩⟩,⟨⟨⟨⟨(R (R u1 Z18 1) u5 5),Z2804,(R (R u1 Z18 1) u5 5),(R (R u1 Z18 1) u5 5)⟩,⟨Z849,Z3703,Z849,Z849⟩,⟨Z1442,Z4132,Z1442,Z1442⟩,(R u44 Z2242 44)⟩,⟨⟨(R u71 Z310 71),(R (R (R Z3099 u108 108) u122 122) u123 123),(R u71 Z310 71),(R u71 Z310 71)⟩,⟨Z985,Z3866,Z985,Z985⟩,Z1546,Z2380⟩,⟨⟨(R u107 Z507 107),Z3296,(R u107 Z507 107),(R u107 Z507 107)⟩,⟨(R u7 Z1124 7),Z3952,(R u7 Z1124 7),(R u7 Z1124 7)⟩,Z1749,(R u121 Z2529 121)⟩,⟨⟨(R u70 Z676 70),Z3501,(R u70 Z676 70),(R u70 Z676 70)⟩,⟨(R Z1321 u122 122),Z4031,(R Z1321 u122 122),(R Z1321 u122 122)⟩,(R u7 Z1974 7),Z2675⟩⟩,⟨⟨⟨(R u70 (R u65 Z62 65) 70),(R u120 Z2838 120),(R u70 (R u65 Z62 65) 70),(R u70 (R u65 Z62 65) 70)⟩,⟨Z884,Z3749,Z884,Z884⟩,⟨Z1468,Z4151,Z1468,Z1468⟩,Z2301⟩,⟨⟨(R u1 Z373 1),Z3167,(R u1 Z373 1),(R u1 Z373 1)⟩,⟨Z1013,Z3896,Z1013,Z1013⟩,(R Z1583 u96 96),(R u107 Z2414 107)⟩,⟨⟨Z561,Z3331,Z561,Z561⟩,⟨Z1163,Z3974,Z1163,Z1163⟩,Z1852,Z2571⟩,⟨⟨(R u71 Z714 71),Z3547,(R u71 Z714 71),(R u71 Z714 71)⟩,⟨(R Z1370 u123 123),(R Z4051 u100 100),(R Z1370 u123 123),(R Z1370 u123 123)⟩,Z2011,Z2710⟩⟩,⟨⟨⟨(R Z190 u100 100),(R u120 Z2892 120),(R Z190 u100 100),(R Z190 u100 100)⟩,⟨Z919,Z3784,Z919,Z919⟩,Z1490,Z2334⟩,⟨⟨Z422,(R Z3210 u122 122),Z422,Z422⟩,⟨(R Z1053 u69 69),(R Z3915 u100 100),(R Z1053 u69 69),(R Z1053 u69 69)⟩,(R u1 Z1644 1),(R u44 Z2448 44)⟩,⟨⟨Z607,Z3386,Z607,Z607⟩,⟨(R u57 Z1232 57),(R Z3992 u100 100),(R u57 Z1232 57),(R u57 Z1232 57)⟩,Z1892,Z2613⟩,⟨⟨(R u32 Z755 32),Z3591,(R u32 Z755 32),(R u32 Z755 32)⟩,⟨(R u32 Z1386 32),Z4071,(R u32 Z1386 32),(R u32 Z1386 32)⟩,Z2117,(R Z2747 u125 125)⟩⟩,⟨⟨⟨(R u70 Z278 70),(R u120 Z2908 120),(R u70 Z278 70),(R u70 Z278 70)⟩,⟨Z950,Z3825,Z950,Z950⟩,(R Z1528 u96 96),Z2360⟩,⟨⟨Z459,(R (R Z3263 u123 123) u125 125),Z459,Z459⟩,⟨(R u70 Z1089 70),Z3935,(R u70 Z1089 70),(R u70 Z1089 70)⟩,Z1705,(R u57 Z2490 57)⟩,⟨⟨(R u6 Z638 6),Z3443,(R u6 Z638 6),(R u6 Z638 6)⟩,⟨Z1277,Z4012,Z1277,Z1277⟩,(R u70 Z1938 70),Z2643⟩,⟨⟨(R u1 Z808 1),Z3645,(R u1 Z808 1),(R u1 Z808 1)⟩,⟨Z1415,(R Z4104 u100 100),Z1415,Z1415⟩,(R (R Z2168 u105 105) u122 122),(R u120 Z2780 120)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),Z2819,(R u65 Z25 65),(R u65 Z25 65)⟩,⟨Z858,Z3710,Z858,Z858⟩,⟨Z1451,Z4137,Z1451,Z1451⟩,Z2277⟩,⟨⟨(R u71 (R Z314 u69 69) 71),(R (R Z3104 u108 108) u122 122),(R u71 (R Z314 u69 69) 71),(R u71 (R Z314 u69 69) 71)⟩,⟨Z990,Z3875,Z990,Z990⟩,Z1552,Z2385⟩,⟨⟨(R u107 Z519 107),(R u120 Z3304 120),(R u107 Z519 107),(R u107 Z519 107)⟩,⟨(R u7 Z1130 7),Z3958,(R u7 Z1130 7),(R u7 Z1130 7)⟩,(R u107 Z1783 107),Z2541⟩,⟨⟨Z686,Z3510,Z686,Z686⟩,⟨(R Z1344 u59 59),(R Z4036 u100 100),(R Z1344 u59 59),(R Z1344 u59 59)⟩,Z1979,Z2682⟩⟩,⟨⟨⟨Z88,Z2843,Z88,Z88⟩,⟨Z894,Z3757,Z894,Z894⟩,⟨(R Z1477 u125 125),Z4156,(R Z1477 u125 125),(R Z1477 u125 125)⟩,Z2317⟩,⟨⟨(R u1 Z383 1),(R Z3181 u58 58),(R u1 Z383 1),(R u1 Z383 1)⟩,⟨(R Z1025 u5 5),Z3901,(R Z1025 u5 5),(R Z1025 u5 5)⟩,(R u32 Z1589 32),(R u107 Z2419 107)⟩,⟨⟨(R Z576 u108 108),Z3339,(R Z576 u108 108),(R Z576 u108 108)⟩,⟨(R Z1186 u56 56),Z3978,(R Z1186 u56 56),(R Z1186 u56 56)⟩,Z1866,Z2580⟩,⟨⟨(R u71 Z723 71),Z3559,(R u71 Z723 71),(R u71 Z723 71)⟩,⟨(R Z1374 u123 123),Z4056,(R Z1374 u123 123),(R Z1374 u123 123)⟩,(R Z2034 u56 56),Z2723⟩⟩,⟨⟨⟨(R u6 Z259 6),(R u120 Z2896 120),(R u6 Z259 6),(R u6 Z259 6)⟩,⟨Z928,Z3792,Z928,Z928⟩,(R u32 Z1494 32),Z2339⟩,⟨⟨Z433,(R Z3233 u59 59),Z433,Z433⟩,⟨(R u6 Z1060 6),Z3921,(R u6 Z1060 6),(R u6 Z1060 6)⟩,Z1661,Z2465⟩,⟨⟨Z613,Z3412,Z613,Z613⟩,⟨(R u121 Z1246 121),Z3998,(R u121 Z1246 121),(R u121 Z1246 121)⟩,(R Z1902 u69 69),(R Z2619 u59 59)⟩,⟨⟨Z772,Z3613,Z772,Z772⟩,⟨Z1390,Z4076,Z1390,Z1390⟩,Z2124,(R Z2752 u125 125)⟩⟩,⟨⟨⟨(R u7 Z286 7),(R u57 Z2923 57),(R u7 Z286 7),(R u7 Z286 7)⟩,⟨Z958,Z3837,Z958,Z958⟩,(R Z1533 u96 96),Z2365⟩,⟨⟨Z468,(R u32 Z3268 32),Z468,Z468⟩,⟨(R u70 Z1097 70),Z3940,(R u70 Z1097 70),(R u70 Z1097 70)⟩,Z1716,(R u57 Z2499 57)⟩,⟨⟨(R u6 Z648 6),Z3467,(R u6 Z648 6),(R u6 Z648 6)⟩,⟨(R Z1294 u58 58),Z4016,(R Z1294 u58 58),(R Z1294 u58 58)⟩,(R u70 Z1946 70),Z2647⟩,⟨⟨(R u65 Z821 65),Z3663,(R u65 Z821 65),(R u65 Z821 65)⟩,⟨(R Z1422 u96 96),(R Z4108 u100 100),(R Z1422 u96 96),(R Z1422 u96 96)⟩,(R (R (R u107 (R Z2219 u105 105) 107) u108 108) u123 123),Z2784⟩⟩⟩,⟨⟨⟨⟨(R u65 Z32 65),Z2824,(R u65 Z32 65),(R u65 Z32 65)⟩,⟨Z868,Z3727,Z868,Z868⟩,⟨Z1455,Z4141,Z1455,Z1455⟩,Z2283⟩,⟨⟨(R u7 (R u6 Z318 6) 7),(R u57 Z3112 57),(R u7 (R u6 Z318 6) 7),(R u7 (R u6 Z318 6) 7)⟩,⟨Z997,Z3879,Z997,Z997⟩,Z1572,Z2396⟩,⟨⟨(R u44 Z534 44),Z3318,(R u44 Z534 44),(R u44 Z534 44)⟩,⟨(R u71 Z1146 71),Z3964,(R u71 Z1146 71),(R u71 Z1146 71)⟩,(R Z1795 u100 100),Z2560⟩,⟨⟨(R u7 Z695 7),Z3519,(R u7 Z695 7),(R u7 Z695 7)⟩,⟨(R Z1348 u59 59),Z4041,(R Z1348 u59 59),(R Z1348 u59 59)⟩,(R u71 Z1994 71),(R u120 Z2691 120)⟩⟩,⟨⟨⟨(R u7 (R u1 Z101 1) 7),Z2847,(R u7 (R u1 Z101 1) 7),(R u7 (R u1 Z101 1) 7)⟩,⟨Z898,Z3763,Z898,Z898⟩,⟨Z1481,Z4161,Z1481,Z1481⟩,(R Z2326 u125 125)⟩,⟨⟨(R u65 Z396 65),Z3198,(R u65 Z396 65),(R u65 Z396 65)⟩,⟨Z1035,Z3905,Z1035,Z1035⟩,(R u32 Z1607 32),Z2424⟩,⟨⟨Z580,Z3373,Z580,Z580⟩,⟨(R Z1210 u96 96),Z3982,(R Z1210 u96 96),(R Z1210 u96 96)⟩,(R Z1876 u5 5),(R Z2589 u122 122)⟩,⟨⟨(R u71 Z730 71),Z3568,(R u71 Z730 71),(R u71 Z730 71)⟩,⟨Z1378,Z4061,Z1378,Z1378⟩,(R u120 Z2051 120),Z2729⟩⟩,⟨⟨⟨(R u6 Z263 6),(R u120 Z2900 120),(R u6 Z263 6),(R u6 Z263 6)⟩,⟨Z935,Z3806,Z935,Z935⟩,Z1500,Z2346⟩,⟨⟨Z442,Z3245,Z442,Z442⟩,⟨(R u6 Z1069 6),Z3925,(R u6 Z1069 6),(R u6 Z1069 6)⟩,(R u65 Z1679 65),Z2477⟩,⟨⟨Z622,Z3418,Z622,Z622⟩,⟨(R u121 Z1255 121),Z4002,(R u121 Z1255 121),(R u121 Z1255 121)⟩,(R u6 Z1914 6),Z2626⟩,⟨⟨(R Z790 u96 96),Z3617,(R Z790 u96 96),(R Z790 u96 96)⟩,⟨(R u32 Z1394 32),Z4082,(R u32 Z1394 32),(R u32 Z1394 32)⟩,(R u44 Z2132 44),Z2760⟩⟩,⟨⟨⟨(R u7 Z296 7),(R u57 Z2927 57),(R u7 Z296 7),(R u7 Z296 7)⟩,⟨Z973,Z3854,Z973,Z973⟩,(R u32 Z1537 32),Z2369⟩,⟨⟨Z474,Z3276,Z474,Z474⟩,⟨(R u70 Z1103 70),Z3944,(R u70 Z1103 70),(R u70 Z1103 70)⟩,Z1736,(R u57 Z2506 57)⟩,⟨⟨Z656,Z3472,Z656,Z656⟩,⟨Z1306,Z4021,Z1306,Z1306⟩,(R u70 Z1951 70),Z2655⟩,⟨⟨(R u65 Z830 65),Z3675,(R u65 Z830 65),(R u65 Z830 65)⟩,⟨(R Z1427 u96 96),Z4114,(R Z1427 u96 96),(R Z1427 u96 96)⟩,(R u44 Z2234 44),Z2788⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z15 1),(R u120 Z2794 120),(R u1 Z15 1),(R u1 Z15 1)⟩,⟨Z840,Z3696,Z840,Z840⟩,⟨Z1434,Z4120,Z1434,Z1434⟩,(R u44 Z2239 44)⟩,⟨⟨(R u71 Z303 71),Z3052,(R u71 Z303 71),(R u71 Z303 71)⟩,⟨Z978,Z3862,Z978,Z978⟩,(R u32 Z1543 32),Z2377⟩,⟨⟨Z503,(R u120 Z3292 120),Z503,Z503⟩,⟨(R u7 Z1118 7),Z3949,(R u7 Z1118 7),(R u7 Z1118 7)⟩,(R Z1745 u100 100),(R u121 Z2523 121)⟩,⟨⟨(R u70 Z670 70),Z3495,(R u70 Z670 70),(R u70 Z670 70)⟩,⟨(R Z1318 u122 122),Z4027,(R Z1318 u122 122),(R Z1318 u122 122)⟩,(R u7 Z1968 7),Z2663⟩⟩,⟨⟨⟨(R u6 (R u1 Z40 1) 6),(R u120 Z2835 120),(R u6 (R u1 Z40 1) 6),(R u6 (R u1 Z40 1) 6)⟩,⟨Z878,Z3741,Z878,Z878⟩,⟨Z1462,Z4147,Z1462,Z1462⟩,Z2297⟩,⟨⟨(R u71 (R u70 Z345 70) 71),(R u57 Z3123 57),(R u71 (R u70 Z345 70) 71),(R u71 (R u70 Z345 70) 71)⟩,⟨Z1002,Z3884,Z1002,Z1002⟩,Z1579,Z2411⟩,⟨⟨Z554,Z3325,Z554,Z554⟩,⟨(R u71 Z1155 71),Z3969,(R u71 Z1155 71),(R u71 Z1155 71)⟩,(R u44 Z1810 44),(R Z2567 u58 58)⟩,⟨⟨(R u7 Z704 7),Z3534,(R u7 Z704 7),(R u7 Z704 7)⟩,⟨Z1354,Z4047,Z1354,Z1354⟩,(R u71 Z2003 71),Z2704⟩⟩,⟨⟨⟨Z161,(R u120 Z2887 120),Z161,Z161⟩,⟨Z907,Z3780,Z907,Z907⟩,Z1486,Z2331⟩,⟨⟨(R u65 Z411 65),(R (R Z3207 u122 122) u125 125),(R u65 Z411 65),(R u65 Z411 65)⟩,⟨Z1045,Z3910,Z1045,Z1045⟩,(R u32 Z1612 32),(R u44 Z2436 44)⟩,⟨⟨Z599,Z3382,Z599,Z599⟩,⟨(R u57 Z1226 57),Z3987,(R u57 Z1226 57),(R u57 Z1226 57)⟩,Z1886,Z2598⟩,⟨⟨(R u32 Z745 32),Z3577,(R u32 Z745 32),(R u32 Z745 32)⟩,⟨Z1383,Z4068,Z1383,Z1383⟩,(R u57 Z2081 57),Z2739⟩⟩,⟨⟨⟨(R u70 Z274 70),(R u120 Z2905 120),(R u70 Z274 70),(R u70 Z274 70)⟩,⟨Z947,Z3818,Z947,Z947⟩,Z1517,Z2357⟩,⟨⟨Z453,(R (R Z3259 u123 123) u125 125),Z453,Z453⟩,⟨(R u6 Z1077 6),Z3930,(R u6 Z1077 6),(R u6 Z1077 6)⟩,Z1696,(R Z2486 u108 108)⟩,⟨⟨(R Z631 u69 69),Z3433,(R Z631 u69 69),(R Z631 u69 69)⟩,⟨Z1263,Z4009,Z1263,Z1263⟩,(R u6 Z1925 6),Z2639⟩,⟨⟨(R u1 Z802 1),Z3627,(R u1 Z802 1),(R u1 Z802 1)⟩,⟨Z1409,Z4088,Z1409,Z1409⟩,(R (R Z2165 u105 105) u108 108),(R Z2776 u56 56)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),Z2806,(R u65 Z21 65),(R u65 Z21 65)⟩,⟨Z850,Z3706,Z850,Z850⟩,⟨Z1445,Z4133,Z1445,Z1445⟩,(R u44 Z2243 44)⟩,⟨⟨(R u71 Z311 71),(R (R Z3100 u122 122) u123 123),(R u71 Z311 71),(R u71 Z311 71)⟩,⟨Z986,Z3868,Z986,Z986⟩,Z1547,Z2381⟩,⟨⟨(R u107 Z510 107),(R u120 Z3298 120),(R u107 Z510 107),(R u107 Z510 107)⟩,⟨(R u7 Z1126 7),(R Z3955 u100 100),(R u7 Z1126 7),(R u7 Z1126 7)⟩,Z1752,(R u121 Z2531 121)⟩,⟨⟨(R u70 Z677 70),Z3505,(R u70 Z677 70),(R u70 Z677 70)⟩,⟨Z1322,Z4032,Z1322,Z1322⟩,(R u7 Z1976 7),Z2677⟩⟩,⟨⟨⟨(R u70 (R u65 Z66 65) 70),(R u120 Z2839 120),(R u70 (R u65 Z66 65) 70),(R u70 (R u65 Z66 65) 70)⟩,⟨Z886,Z3752,Z886,Z886⟩,⟨Z1471,Z4152,Z1471,Z1471⟩,Z2302⟩,⟨⟨(R u1 Z376 1),Z3178,(R u1 Z376 1),(R u1 Z376 1)⟩,⟨Z1017,Z3897,Z1017,Z1017⟩,(R Z1584 u96 96),(R u107 Z2415 107)⟩,⟨⟨Z565,Z3333,Z565,Z565⟩,⟨Z1164,Z3975,Z1164,Z1164⟩,Z1860,Z2573⟩,⟨⟨(R u71 Z717 71),Z3548,(R u71 Z717 71),(R u71 Z717 71)⟩,⟨(R Z1371 u123 123),Z4052,(R Z1371 u123 123),(R Z1371 u123 123)⟩,Z2013,Z2713⟩⟩,⟨⟨⟨(R u6 Z255 6),(R u120 Z2893 120),(R u6 Z255 6),(R u6 Z255 6)⟩,⟨Z921,Z3786,Z921,Z921⟩,Z1491,Z2335⟩,⟨⟨Z424,Z3211,Z424,Z424⟩,⟨(R Z1054 u69 69),(R Z3916 u100 100),(R Z1054 u69 69),(R Z1054 u69 69)⟩,(R u1 Z1647 1),Z2459⟩,⟨⟨Z609,Z3388,Z609,Z609⟩,⟨(R u57 Z1234 57),Z3993,(R u57 Z1234 57),(R u57 Z1234 57)⟩,Z1895,(R Z2615 u59 59)⟩,⟨⟨(R u32 Z758 32),Z3593,(R u32 Z758 32),(R u32 Z758 32)⟩,⟨(R u32 Z1387 32),Z4072,(R u32 Z1387 32),(R u32 Z1387 32)⟩,(R u44 Z2118 44),(R Z2748 u125 125)⟩⟩,⟨⟨⟨(R u70 Z279 70),(R u120 Z2909 120),(R u70 Z279 70),(R u70 Z279 70)⟩,⟨Z951,Z3830,Z951,Z951⟩,(R Z1529 u96 96),Z2361⟩,⟨⟨Z460,Z3264,Z460,Z460⟩,⟨(R u70 Z1091 70),Z3936,(R u70 Z1091 70),(R u70 Z1091 70)⟩,Z1707,(R u57 Z2493 57)⟩,⟨⟨(R u6 Z642 6),Z3445,(R u6 Z642 6),(R u6 Z642 6)⟩,⟨(R Z1291 u58 58),Z4013,(R Z1291 u58 58),(R Z1291 u58 58)⟩,(R u70 Z1940 70),(R Z2644 u123 123)⟩,⟨⟨(R u1 Z809 1),Z3654,(R u1 Z809 1),(R u1 Z809 1)⟩,⟨Z1416,(R Z4105 u100 100),Z1416,Z1416⟩,(R (R Z2169 u108 108) u122 122),(R u120 Z2781 120)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z26 65),Z2820,(R u65 Z26 65),(R u65 Z26 65)⟩,⟨Z860,Z3712,Z860,Z860⟩,⟨Z1452,Z4138,Z1452,Z1452⟩,Z2278⟩,⟨⟨Z315,(R u57 Z3106 57),Z315,Z315⟩,⟨Z991,Z3876,Z991,Z991⟩,Z1553,Z2386⟩,⟨⟨Z521,(R u120 Z3307 120),Z521,Z521⟩,⟨(R u71 Z1139 71),Z3961,(R u71 Z1139 71),(R u71 Z1139 71)⟩,Z1784,Z2545⟩,⟨⟨(R u7 Z688 7),Z3512,(R u7 Z688 7),(R u7 Z688 7)⟩,⟨(R Z1345 u59 59),Z4037,(R Z1345 u59 59),(R Z1345 u59 59)⟩,(R u71 Z1988 71),(R u120 Z2684 120)⟩⟩,⟨⟨⟨(R u7 (R u1 Z89 1) 7),Z2844,(R u7 (R u1 Z89 1) 7),(R u7 (R u1 Z89 1) 7)⟩,⟨Z895,Z3758,Z895,Z895⟩,⟨(R Z1478 u125 125),Z4157,(R Z1478 u125 125),(R Z1478 u125 125)⟩,(R (R Z2323 u105 105) u125 125)⟩,⟨⟨(R u1 Z385 1),Z3182,(R u1 Z385 1),(R u1 Z385 1)⟩,⟨(R Z1027 u5 5),Z3902,(R Z1027 u5 5),(R Z1027 u5 5)⟩,(R u32 Z1590 32),(R u107 Z2420 107)⟩,⟨⟨(R Z577 u108 108),Z3341,(R Z577 u108 108),(R Z577 u108 108)⟩,⟨(R u120 Z1193 120),Z3979,(R u120 Z1193 120),(R u120 Z1193 120)⟩,Z1869,Z2583⟩,⟨⟨(R u71 Z726 71),Z3563,(R u71 Z726 71),(R u71 Z726 71)⟩,⟨Z1375,Z4057,Z1375,Z1375⟩,(R Z2035 u56 56),Z2724⟩⟩,⟨⟨⟨(R u6 Z260 6),(R u120 Z2897 120),(R u6 Z260 6),(R u6 Z260 6)⟩,⟨Z929,Z3801,Z929,Z929⟩,(R u32 Z1496 32),Z2341⟩,⟨⟨Z434,(R Z3234 u59 59),Z434,Z434⟩,⟨(R u6 Z1063 6),Z3922,(R u6 Z1063 6),(R u6 Z1063 6)⟩,(R u65 Z1670 65),Z2469⟩,⟨⟨Z616,Z3413,Z616,Z616⟩,⟨(R u121 Z1249 121),Z3999,(R u121 Z1249 121),(R u121 Z1249 121)⟩,Z1905,(R Z2620 u59 59)⟩,⟨⟨Z778,Z3614,Z778,Z778⟩,⟨Z1391,(R Z4078 u100 100),Z1391,Z1391⟩,Z2126,Z2753⟩⟩,⟨⟨⟨(R u7 Z287 7),(R u57 Z2924 57),(R u7 Z287 7),(R u7 Z287 7)⟩,⟨Z963,Z3839,Z963,Z963⟩,Z1534,Z2366⟩,⟨⟨Z469,Z3270,Z469,Z469⟩,⟨(R u70 Z1099 70),Z3941,(R u70 Z1099 70),(R u70 Z1099 70)⟩,Z1724,(R u57 Z2502 57)⟩,⟨⟨(R u6 Z650 6),Z3469,(R u6 Z650 6),(R u6 Z650 6)⟩,⟨(R Z1295 u58 58),Z4017,(R Z1295 u58 58),(R Z1295 u58 58)⟩,(R u70 Z1947 70),Z2649⟩,⟨⟨(R u65 Z824 65),Z3665,(R u65 Z824 65),(R u65 Z824 65)⟩,⟨(R Z1423 u96 96),(R Z4110 u100 100),(R Z1423 u96 96),(R Z1423 u96 96)⟩,(R (R (R u107 (R Z2220 u105 105) 107) u108 108) u123 123),Z2785⟩⟩⟩,⟨⟨⟨⟨(R u65 Z33 65),(R Z2829 u56 56),(R u65 Z33 65),(R u65 Z33 65)⟩,⟨Z872,Z3733,Z872,Z872⟩,⟨Z1456,Z4142,Z1456,Z1456⟩,Z2285⟩,⟨⟨(R u7 (R u6 Z319 6) 7),(R u57 Z3116 57),(R u7 (R u6 Z319 6) 7),(R u7 (R u6 Z319 6) 7)⟩,⟨Z998,Z3880,Z998,Z998⟩,Z1573,Z2398⟩,⟨⟨Z538,Z3319,Z538,Z538⟩,⟨(R u71 Z1148 71),Z3965,(R u71 Z1148 71),(R u71 Z1148 71)⟩,(R u44 Z1801 44),(R Z2562 u58 58)⟩,⟨⟨(R u7 Z697 7),Z3521,(R u7 Z697 7),(R u7 Z697 7)⟩,⟨Z1349,Z4042,Z1349,Z1349⟩,(R u71 Z1997 71),(R Z2697 u100 100)⟩⟩,⟨⟨⟨(R u71 (R u65 Z115 65) 71),Z2849,(R u71 (R u65 Z115 65) 71),(R u71 (R u65 Z115 65) 71)⟩,⟨Z900,Z3771,Z900,Z900⟩,⟨(R u32 Z1482 32),Z4165,(R u32 Z1482 32),(R u32 Z1482 32)⟩,(R (R Z2327 u105 105) u125 125)⟩,⟨⟨(R u65 Z399 65),Z3200,(R u65 Z399 65),(R u65 Z399 65)⟩,⟨Z1037,Z3906,Z1037,Z1037⟩,(R u32 Z1608 32),(R u107 Z2425 107)⟩,⟨⟨Z583,Z3375,Z583,Z583⟩,⟨Z1216,Z3983,Z1216,Z1216⟩,Z1880,(R Z2591 u122 122)⟩,⟨⟨(R u71 Z732 71),Z3570,(R u71 Z732 71),(R u71 Z732 71)⟩,⟨Z1379,Z4062,Z1379,Z1379⟩,(R Z2059 u100 100),Z2730⟩⟩,⟨⟨⟨(R u6 (R Z264 u5 5) 6),(R u120 Z2901 120),(R u6 (R Z264 u5 5) 6),(R u6 (R Z264 u5 5) 6)⟩,⟨Z937,Z3810,Z937,Z937⟩,Z1512,Z2348⟩,⟨⟨Z443,Z3246,Z443,Z443⟩,⟨(R u6 Z1071 6),Z3926,(R u6 Z1071 6),(R u6 Z1071 6)⟩,(R u65 Z1682 65),(R Z2482 u108 108)⟩,⟨⟨Z625,Z3424,Z625,Z625⟩,⟨(R u121 Z1257 121),Z4003,(R u121 Z1257 121),(R u121 Z1257 121)⟩,(R u6 Z1915 6),Z2630⟩,⟨⟨Z792,Z3619,Z792,Z792⟩,⟨Z1395,Z4083,Z1395,Z1395⟩,Z2135,Z2761⟩⟩,⟨⟨⟨(R u7 Z297 7),(R u57 Z2928 57),(R u7 Z297 7),(R u7 Z297 7)⟩,⟨Z974,Z3858,Z974,Z974⟩,(R u32 Z1538 32),Z2371⟩,⟨⟨Z477,(R u32 Z3277 32),Z477,Z477⟩,⟨Z1105,Z3945,Z1105,Z1105⟩,(R Z1741 u100 100),Z2511⟩,⟨⟨(R u70 Z661 70),Z3477,(R u70 Z661 70),(R u70 Z661 70)⟩,⟨Z1307,Z4023,Z1307,Z1307⟩,Z1952,Z2656⟩,⟨⟨(R u65 Z832 65),Z3677,(R u65 Z832 65),(R u65 Z832 65)⟩,⟨Z1428,Z4115,Z1428,Z1428⟩,(R u44 Z2235 44),(R u120 Z2790 120)⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z16 1),Z2796,(R u1 Z16 1),(R u1 Z16 1)⟩,⟨Z845,Z3697,Z845,Z845⟩,⟨Z1436,Z4121,Z1436,Z1436⟩,(R u44 Z2240 44)⟩,⟨⟨(R u71 Z308 71),(R (R Z3074 u58 58) u59 59),(R u71 Z308 71),(R u71 Z308 71)⟩,⟨Z981,Z3863,Z981,Z981⟩,(R u32 Z1544 32),Z2378⟩,⟨⟨(R u107 Z504 107),Z3293,(R u107 Z504 107),(R u107 Z504 107)⟩,⟨(R u7 Z1120 7),Z3950,(R u7 Z1120 7),(R u7 Z1120 7)⟩,Z1746,(R u121 Z2525 121)⟩,⟨⟨(R u70 Z673 70),Z3498,(R u70 Z673 70),(R u70 Z673 70)⟩,⟨(R Z1319 u122 122),Z4029,(R Z1319 u122 122),(R Z1319 u122 122)⟩,(R u7 Z1971 7),Z2667⟩⟩,⟨⟨⟨(R u6 (R u1 Z41 1) 6),(R u120 Z2836 120),(R u6 (R u1 Z41 1) 6),(R u6 (R u1 Z41 1) 6)⟩,⟨Z880,Z3742,Z880,Z880⟩,⟨Z1465,Z4148,Z1465,Z1465⟩,Z2299⟩,⟨⟨Z368,(R u57 Z3124 57),Z368,Z368⟩,⟨Z1003,Z3885,Z1003,Z1003⟩,(R Z1581 u96 96),Z2412⟩,⟨⟨Z556,Z3327,Z556,Z556⟩,⟨(R u71 Z1156 71),Z3970,(R u71 Z1156 71),(R u71 Z1156 71)⟩,(R u44 Z1816 44),Z2568⟩,⟨⟨(R u7 Z706 7),Z3545,(R u7 Z706 7),(R u7 Z706 7)⟩,⟨Z1360,Z4048,Z1360,Z1360⟩,(R u71 Z2004 71),Z2706⟩⟩,⟨⟨⟨Z162,(R u120 Z2890 120),Z162,Z162⟩,⟨Z913,Z3782,Z913,Z913⟩,Z1487,Z2332⟩,⟨⟨(R Z417 u105 105),(R Z3208 u125 125),(R Z417 u105 105),(R Z417 u105 105)⟩,⟨Z1048,Z3911,Z1048,Z1048⟩,(R u32 Z1613 32),Z2439⟩,⟨⟨(R Z601 u5 5),Z3384,(R Z601 u5 5),(R Z601 u5 5)⟩,⟨(R u57 Z1229 57),Z3988,(R u57 Z1229 57),(R u57 Z1229 57)⟩,Z1889,Z2601⟩,⟨⟨(R u32 Z749 32),Z3579,(R u32 Z749 32),(R u32 Z749 32)⟩,⟨Z1384,Z4069,Z1384,Z1384⟩,(R u57 Z2083 57),Z2742⟩⟩,⟨⟨⟨(R u70 Z275 70),(R u120 Z2906 120),(R u70 Z275 70),(R u70 Z275 70)⟩,⟨Z948,Z3823,Z948,Z948⟩,Z1525,Z2358⟩,⟨⟨Z454,(R (R Z3260 u123 123) u125 125),Z454,Z454⟩,⟨Z1079,Z3933,Z1079,Z1079⟩,Z1699,(R Z2487 u108 108)⟩,⟨⟨Z633,Z3434,Z633,Z633⟩,⟨Z1269,Z4010,Z1269,Z1269⟩,Z1926,(R Z2641 u123 123)⟩,⟨⟨(R u1 Z804 1),Z3629,(R u1 Z804 1),(R u1 Z804 1)⟩,⟨Z1410,Z4089,Z1410,Z1410⟩,(R (R (R Z2166 u105 105) u108 108) u122 122),(R Z2777 u56 56)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),Z2817,(R u65 Z22 65),(R u65 Z22 65)⟩,⟨Z854,Z3707,Z854,Z854⟩,⟨Z1449,Z4134,Z1449,Z1449⟩,(R u44 (R Z2245 u43 43) 44)⟩,⟨⟨(R u71 Z312 71),(R (R (R Z3101 u108 108) u122 122) u123 123),(R u71 Z312 71),(R u71 Z312 71)⟩,⟨Z987,Z3873,Z987,Z987⟩,Z1549,Z2382⟩,⟨⟨(R u107 Z513 107),(R u120 Z3301 120),(R u107 Z513 107),(R u107 Z513 107)⟩,⟨(R u7 Z1127 7),(R Z3956 u100 100),(R u7 Z1127 7),(R u7 Z1127 7)⟩,Z1758,(R u121 Z2532 121)⟩,⟨⟨(R u70 Z679 70),Z3508,(R u70 Z679 70),(R u70 Z679 70)⟩,⟨Z1336,Z4033,Z1336,Z1336⟩,(R u7 Z1977 7),(R u120 Z2678 120)⟩⟩,⟨⟨⟨(R u70 (R u65 Z67 65) 70),(R u120 Z2840 120),(R u70 (R u65 Z67 65) 70),(R u70 (R u65 Z67 65) 70)⟩,⟨Z889,Z3754,Z889,Z889⟩,⟨Z1475,Z4153,Z1475,Z1475⟩,Z2304⟩,⟨⟨(R u1 Z377 1),(R Z3179 u58 58),(R u1 Z377 1),(R u1 Z377 1)⟩,⟨Z1019,Z3898,Z1019,Z1019⟩,(R Z1585 u96 96),Z2416⟩,⟨⟨Z574,Z3335,Z574,Z574⟩,⟨(R u32 Z1168 32),Z3976,(R u32 Z1168 32),(R u32 Z1168 32)⟩,Z1863,Z2577⟩,⟨⟨(R u71 Z720 71),Z3550,(R u71 Z720 71),(R u71 Z720 71)⟩,⟨(R Z1372 u123 123),Z4054,(R Z1372 u123 123),(R Z1372 u123 123)⟩,Z2016,Z2721⟩⟩,⟨⟨⟨(R u6 Z256 6),(R u120 Z2894 120),(R u6 Z256 6),(R u6 Z256 6)⟩,⟨Z925,Z3787,Z925,Z925⟩,(R u32 Z1492 32),Z2336⟩,⟨⟨Z425,Z3231,Z425,Z425⟩,⟨(R Z1056 u69 69),Z3917,(R Z1056 u69 69),(R Z1056 u69 69)⟩,(R u1 Z1649 1),Z2463⟩,⟨⟨Z610,Z3390,Z610,Z610⟩,⟨(R u57 Z1235 57),Z3994,(R u57 Z1235 57),(R u57 Z1235 57)⟩,(R Z1900 u69 69),(R Z2616 u59 59)⟩,⟨⟨Z761,Z3596,Z761,Z761⟩,⟨(R u32 Z1388 32),Z4074,(R u32 Z1388 32),(R u32 Z1388 32)⟩,(R u44 Z2121 44),(R Z2750 u125 125)⟩⟩,⟨⟨⟨(R u70 (R Z280 u69 69) 70),(R u120 Z2910 120),(R u70 (R Z280 u69 69) 70),(R u70 (R Z280 u69 69) 70)⟩,⟨Z952,Z3833,Z952,Z952⟩,(R Z1530 u96 96),Z2362⟩,⟨⟨Z463,Z3265,Z463,Z463⟩,⟨(R u70 Z1093 70),Z3937,(R u70 Z1093 70),(R u70 Z1093 70)⟩,Z1710,(R u57 Z2496 57)⟩,⟨⟨(R u6 Z644 6),Z3446,(R u6 Z644 6),(R u6 Z644 6)⟩,⟨(R Z1292 u58 58),Z4014,(R Z1292 u58 58),(R Z1292 u58 58)⟩,(R u70 Z1941 70),(R Z2645 u123 123)⟩,⟨⟨(R u1 Z811 1),Z3656,(R u1 Z811 1),(R u1 Z811 1)⟩,⟨Z1417,(R Z4106 u100 100),Z1417,Z1417⟩,(R u107 Z2214 107),(R u120 Z2782 120)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z27 65),Z2821,(R u65 Z27 65),(R u65 Z27 65)⟩,⟨Z863,Z3713,Z863,Z863⟩,⟨Z1453,Z4139,Z1453,Z1453⟩,Z2280⟩,⟨⟨(R u7 (R u6 Z316 6) 7),(R u57 Z3110 57),(R u7 (R u6 Z316 6) 7),(R u7 (R u6 Z316 6) 7)⟩,⟨Z992,Z3877,Z992,Z992⟩,Z1560,Z2390⟩,⟨⟨Z527,(R Z3313 u96 96),Z527,Z527⟩,⟨(R u71 Z1142 71),Z3962,(R u71 Z1142 71),(R u71 Z1142 71)⟩,(R u107 Z1786 107),Z2548⟩,⟨⟨(R u7 Z691 7),Z3515,(R u7 Z691 7),(R u7 Z691 7)⟩,⟨(R Z1346 u59 59),Z4039,(R Z1346 u59 59),(R Z1346 u59 59)⟩,(R u71 Z1991 71),(R u120 Z2686 120)⟩⟩,⟨⟨⟨(R u7 (R u1 Z99 1) 7),Z2845,(R u7 (R u1 Z99 1) 7),(R u7 (R u1 Z99 1) 7)⟩,⟨Z896,Z3759,Z896,Z896⟩,⟨(R Z1479 u125 125),Z4159,(R Z1479 u125 125),(R Z1479 u125 125)⟩,(R Z2324 u105 105)⟩,⟨⟨(R u1 Z386 1),(R Z3183 u58 58),(R u1 Z386 1),(R u1 Z386 1)⟩,⟨Z1032,Z3903,Z1032,Z1032⟩,(R u32 Z1601 32),(R u107 Z2421 107)⟩,⟨⟨(R Z578 u108 108),Z3352,(R Z578 u108 108),(R Z578 u108 108)⟩,⟨(R u120 Z1196 120),Z3980,(R u120 Z1196 120),(R u120 Z1196 120)⟩,(R Z1874 u5 5),Z2586⟩,⟨⟨(R u71 Z727 71),Z3564,(R u71 Z727 71),(R u71 Z727 71)⟩,⟨(R u32 Z1376 32),Z4058,(R u32 Z1376 32),(R u32 Z1376 32)⟩,(R u120 Z2040 120),Z2725⟩⟩,⟨⟨⟨(R u6 Z261 6),(R u120 Z2898 120),(R u6 Z261 6),(R u6 Z261 6)⟩,⟨Z931,Z3803,Z931,Z931⟩,(R u32 Z1497 32),Z2343⟩,⟨⟨Z437,(R Z3236 u59 59),Z437,Z437⟩,⟨(R u6 Z1065 6),Z3923,(R u6 Z1065 6),(R u6 Z1065 6)⟩,(R u65 Z1673 65),Z2471⟩,⟨⟨Z618,Z3415,Z618,Z618⟩,⟨(R u121 Z1251 121),Z4000,(R u121 Z1251 121),(R u121 Z1251 121)⟩,(R u6 Z1909 6),Z2623⟩,⟨⟨(R Z786 u96 96),Z3615,(R Z786 u96 96),(R Z786 u96 96)⟩,⟨(R u32 Z1392 32),Z4079,(R u32 Z1392 32),(R u32 Z1392 32)⟩,(R u44 Z2128 44),Z2758⟩⟩,⟨⟨⟨(R u7 Z292 7),(R u57 Z2925 57),(R u7 Z292 7),(R u7 Z292 7)⟩,⟨Z964,Z3840,Z964,Z964⟩,(R u32 Z1535 32),Z2367⟩,⟨⟨Z472,(R u32 Z3271 32),Z472,Z472⟩,⟨(R u70 Z1100 70),Z3942,(R u70 Z1100 70),(R u70 Z1100 70)⟩,Z1725,(R u57 Z2503 57)⟩,⟨⟨(R u6 Z651 6),Z3470,(R u6 Z651 6),(R u6 Z651 6)⟩,⟨Z1296,Z4018,Z1296,Z1296⟩,(R u70 Z1949 70),Z2650⟩,⟨⟨(R u65 Z826 65),Z3668,(R u65 Z826 65),(R u65 Z826 65)⟩,⟨(R Z1424 u96 96),(R Z4111 u100 100),(R Z1424 u96 96),(R Z1424 u96 96)⟩,(R (R (R u107 Z2221 107) u108 108) u123 123),Z2786⟩⟩⟩,⟨⟨⟨⟨(R (R u65 Z34 65) u69 69),(R Z2830 u56 56),(R (R u65 Z34 65) u69 69),(R (R u65 Z34 65) u69 69)⟩,⟨Z873,Z3735,Z873,Z873⟩,⟨Z1457,Z4144,Z1457,Z1457⟩,Z2287⟩,⟨⟨(R u71 (R u70 Z342 70) 71),(R u57 Z3117 57),(R u71 (R u70 Z342 70) 71),(R u71 (R u70 Z342 70) 71)⟩,⟨Z999,Z3881,Z999,Z999⟩,Z1575,(R Z2404 u43 43)⟩,⟨⟨(R u44 Z540 44),Z3320,(R u44 Z540 44),(R u44 Z540 44)⟩,⟨(R u71 Z1150 71),Z3966,(R u71 Z1150 71),(R u71 Z1150 71)⟩,Z1803,(R Z2563 u58 58)⟩,⟨⟨(R u7 Z700 7),Z3522,(R u7 Z700 7),(R u7 Z700 7)⟩,⟨Z1350,Z4043,Z1350,Z1350⟩,(R u71 Z1999 71),Z2700⟩⟩,⟨⟨⟨(R u71 (R u65 Z125 65) 71),Z2850,(R u71 (R u65 Z125 65) 71),(R u71 (R u65 Z125 65) 71)⟩,⟨Z902,Z3775,Z902,Z902⟩,⟨(R u32 Z1483 32),Z4166,(R u32 Z1483 32),(R u32 Z1483 32)⟩,(R (R Z2328 u105 105) u125 125)⟩,⟨⟨(R u65 Z402 65),Z3204,(R u65 Z402 65),(R u65 Z402 65)⟩,⟨Z1039,Z3907,Z1039,Z1039⟩,(R u32 Z1609 32),(R u107 Z2427 107)⟩,⟨⟨Z584,Z3376,Z584,Z584⟩,⟨(R u57 Z1220 57),Z3984,(R u57 Z1220 57),(R u57 Z1220 57)⟩,Z1881,(R Z2592 u122 122)⟩,⟨⟨Z735,Z3572,Z735,Z735⟩,⟨(R u32 Z1380 32),Z4063,(R u32 Z1380 32),(R u32 Z1380 32)⟩,(R u57 Z2070 57),Z2733⟩⟩,⟨⟨⟨(R u70 Z271 70),(R u120 Z2902 120),(R u70 Z271 70),(R u70 Z271 70)⟩,⟨Z939,Z3811,Z939,Z939⟩,Z1513,Z2351⟩,⟨⟨Z448,Z3247,Z448,Z448⟩,⟨(R u6 Z1073 6),Z3927,(R u6 Z1073 6),(R u6 Z1073 6)⟩,(R u65 Z1685 65),(R Z2483 u108 108)⟩,⟨⟨(R Z627 u69 69),Z3425,(R Z627 u69 69),(R Z627 u69 69)⟩,⟨(R u121 Z1258 121),Z4004,(R u121 Z1258 121),(R u121 Z1258 121)⟩,(R u6 Z1921 6),Z2632⟩,⟨⟨(R u1 Z795 1),Z3620,(R u1 Z795 1),(R u1 Z795 1)⟩,⟨Z1403,Z4084,Z1403,Z1403⟩,(R Z2142 u58 58),Z2762⟩⟩,⟨⟨⟨(R u7 (R Z298 u5 5) 7),(R (R (R u57 Z2929 57) u58 58) u59 59),(R u7 (R Z298 u5 5) 7),(R u7 (R Z298 u5 5) 7)⟩,⟨Z975,Z3859,Z975,Z975⟩,(R u32 Z1539 32),Z2372⟩,⟨⟨Z480,(R u32 Z3280 32),Z480,Z480⟩,⟨Z1110,Z3946,Z1110,Z1110⟩,(R Z1742 u100 100),(R u121 Z2516 121)⟩,⟨⟨(R u70 Z664 70),Z3483,(R u70 Z664 70),(R u70 Z664 70)⟩,⟨Z1309,Z4024,Z1309,Z1309⟩,Z1958,Z2657⟩,⟨⟨(R u65 Z834 65),Z3686,(R u65 Z834 65),(R u65 Z834 65)⟩,⟨Z1430,Z4116,Z1430,Z1430⟩,(R u44 Z2236 44),(R u120 Z2791 120)⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p2458782 ok2458782)
