import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H3_R1_H3_R1_H1_R1_H2_R1_H2_R1_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1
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
private def s2398605 : Store4 := (node (node (node (node (node (node (lf 286739) (lf 3424615) (lf 286739) (lf 286739)) (lf 11289668610479358230546) (lf 53332287348809) (lf 69826438324327)) (node (node (lf 13745439023113) (lf 117659824472116) (lf 13745439023113) (lf 13745439023113)) (lf 69823216705583) (lf 53332690001951) (lf 16577781975)) (node (node (lf 4228112407) (lf 138553498501216) (lf 4228112407) (lf 4228112407)) (lf 1035945575865450695) (lf 15772475619) (lf 1157564759124410608)) (node (lf 129204361732267) (lf 5302214727) (lf 13355938164155175485482) (lf 3473717))) (node (node (node (lf 1679517) (lf 3457393) (lf 1679517) (lf 1679517)) (lf 3825639449) (lf 123709622509721) (lf 132507192058031)) (node (node (lf 101715094446217) (lf 1884262) (lf 101715094446217) (lf 101715094446217)) (lf 1441185969377509408) (lf 140202833862871) (lf 136904835801273)) (node (node (lf 53328528793625) (lf 139653681234026) (lf 53328528793625) (lf 53328528793625)) (lf 128107132035269) (lf 1062977070778040516) (lf 3547567)) (node (lf 7315234859) (lf 8781650092566125297862) (lf 62129722712141) (lf 3178821))) (node (node (node (lf 3422740499) (lf 3219847) (lf 3422740499) (lf 3422740499)) (lf 11584834534455804051482) (lf 52233044189267) (lf 62129856946225)) (node (node (lf 120407060603027) (lf 117661166649416) (lf 120407060603027) (lf 120407060603027)) (lf 1613893) (lf 53332690051153) (lf 2072812)) (node (lf 2886000675) (lf 129206509478091) (lf 128108608413863) (lf 3195157)) (node (lf 3154468903) (lf 132506252353737) (lf 132507057873125) (lf 3178833))) (node (node (node (lf 10537345173) (lf 1245208) (lf 10537345173) (lf 10537345173)) (lf 68723570860085) (lf 68725987057755) (lf 9445818464107210014928)) (node (node (lf 6241394717) (lf 136353804124246) (lf 6241394717) (lf 6241394717)) (lf 56630151028807) (lf 9445746397715736690848) (lf 140203773386943)) (node (lf 56628003266595) (lf 7315529805) (lf 136904835899593) (lf 3162407)) (node (lf 1450033) (lf 14497120404) (lf 9298240007368016167116) (lf 3342685)))) (node (node (node (node (lf 1597587) (lf 3391851) (lf 1597587) (lf 1597587)) (lf 11363464596172608782356) (lf 48934106505241) (lf 69826438324271)) (node (node (lf 84626873552489231146975240) (lf 126455917625396) (lf 84626873552489231146975240) (lf 84626873552489231146975240)) (lf 140200551866527) (lf 69825364451415) (lf 25233924152)) (node (node (lf 10805829783) (lf 131956697071716) (lf 10805829783) (lf 10805829783)) (lf 44535120453641) (lf 15772442787) (lf 1157563659344281824)) (node (lf 102816082649251) (lf 7449731143) (lf 130307900137643) (lf 3440955))) (node (node (node (lf 647199) (lf 3359091) (lf 647199) (lf 647199)) (lf 991289) (lf 15101272265) (lf 131407411994831)) (node (node (lf 7969822186296669536392) (lf 2064508) (lf 7969822186296669536392) (lf 7969822186296669536392)) (lf 5570601027) (lf 122610245099727) (lf 1121531562716496056)) (node (node (lf 6509830173) (lf 138555109113976) (lf 6509830173) (lf 6509830173)) (lf 7969930299079227113608) (lf 129757943210180) (lf 3195149)) (node (lf 7315234853) (lf 62128917192783) (lf 59930565189677) (lf 3342663))) (node (node (node (lf 10403094675) (lf 3441021) (lf 10403094675) (lf 10403094675)) (lf 105015911211163) (lf 52232909905947) (lf 1657386792527724592)) (node (node (lf 120409073901723) (lf 126457259802696) (lf 120409073901723) (lf 120409073901723)) (lf 1459221259950268482) (lf 12986944728738600517664) (lf 210015244632158)) (node (lf 15235113123) (lf 120410416439491) (lf 8781695141208057757862) (lf 3227927)) (node (lf 7449468967) (lf 6107619411) (lf 139104127639781) (lf 3359063))) (node (node (node (lf 1237015) (lf 119856968712216) (lf 1237015) (lf 1237015)) (lf 4094074909) (lf 68725987057741) (lf 9445818464106941382832)) (node (node (lf 10805813403) (lf 125358956118106) (lf 10805813403) (lf 10805813403)) (lf 12027664488512367419458) (lf 7181475939) (lf 1153061708313116862)) (node (lf 15436406946) (lf 14027432139) (lf 1117020816129425608) (lf 3424553)) (node (lf 401453) (lf 12617996333166656897046) (lf 9298226494919463764140) (lf 3408225)))) (node (node (node (node (lf 4899151881) (lf 3309933) (lf 4899151881) (lf 4899151881)) (lf 1507509) (lf 66526963769369) (lf 110621361578709332567638062)) (node (node (lf 84628054252200188107210760) (lf 138550545711156) (lf 84628054252200188107210760) (lf 84628054252200188107210760)) (lf 1144019321196232862) (lf 69825364418639) (lf 141303956300009)) (node (node (lf 12819095707) (lf 128658296356966) (lf 12819095707) (lf 12819095707)) (lf 12101460469257547055112) (lf 59930162274341) (lf 3219847)) (node (lf 837765199746654370) (lf 14966989007) (lf 1071986469458690250) (lf 3350935))) (node (node (node (lf 1695919) (lf 3375481) (lf 1695919) (lf 1695919)) (lf 12416614552) (lf 14564270233) (lf 140203773452495)) (node (node (lf 50029725442067) (lf 123157785346106) (lf 50029725442067) (lf 50029725442067)) (lf 6644392003) (lf 140202699612319) (lf 208915598770268)) (node (lf 123705863938201) (lf 8560262142083443753096) (lf 1612349146651181094) (lf 3326221)) (node (lf 15906218155) (lf 62128917192777) (lf 62129722662989) (lf 3457353))) (node (node (node (lf 29138736029715) (lf 3359103) (lf 29138736029715) (lf 29138736029715)) (lf 12550750362) (lf 12765570287405265141786) (lf 132507192074449)) (node (node (lf 981886983818403986) (lf 138551887888456) (lf 981886983818403986) (lf 981886983818403986)) (lf 13758963909) (lf 123710025179345) (lf 141304358953199)) (node (lf 55528894275619) (lf 981897982156300482) (lf 132506789404901) (lf 3424537)) (node (lf 12819243183) (lf 6107586579) (lf 139104127639725) (lf 3490135))) (node (node (node (lf 1252047977422446610) (lf 128653061865496) (lf 1252047977422446610) (lf 1252047977422446610)) (lf 68723570810925) (lf 12839492374438441746460) (lf 203416228479026)) (node (node (lf 1302559) (lf 136354072559706) (lf 1302559) (lf 1302559)) (lf 127007083520195) (lf 6913024067) (lf 141304359002337)) (node (lf 1333096279248781348) (lf 15906513101) (lf 61030211084363) (lf 3195179)) (node (lf 132503030849709) (lf 135804653084887) (lf 69826572574827) (lf 3514795)))) (node (node (node (node (lf 368669) (lf 3309935) (lf 368669) (lf 368669)) (lf 1515577) (lf 16711885015) (lf 132507192090831)) (node (node (lf 101715631349911) (lf 1753174) (lf 101715631349911) (lf 101715631349911)) (lf 4228259873) (lf 123710025195727) (lf 136905775456441)) (node (node (lf 14966841503) (lf 139653412798566) (lf 14966841503) (lf 14966841503)) (lf 128106595147973) (lf 1603340847750348836) (lf 3416479)) (node (lf 1053944579064422562) (lf 16040714443) (lf 1071985919098699946) (lf 3473729))) (node (node (node (lf 1812111379) (lf 3473785) (lf 1812111379) (lf 1812111379)) (lf 34638710399019) (lf 136904298930329) (lf 9372026984762097385646)) (node (node (lf 10404368998033204142098) (lf 131953878499386) (lf 10404368998033204142098) (lf 10404368998033204142098)) (lf 13624729795) (lf 9371954918370892693662) (lf 1711436585126035516)) (node (lf 1335331) (lf 58829979607107) (lf 128108608643271) (lf 3260687)) (node (lf 3288719403) (lf 123709085573321) (lf 68726792429645) (lf 3244363))) (node (node (node (lf 99516071190675) (lf 3473791) (lf 99516071190675) (lf 99516071190675)) (lf 4094124061) (lf 122060489179290) (lf 141303419347153)) (node (node (lf 4093878299) (lf 125358687682646) (lf 4093878299) (lf 4093878299)) (lf 1630279) (lf 1153045214564909264) (lf 141304358756543)) (node (lf 55528894341157) (lf 6241755211) (lf 132506789404873) (lf 3244315)) (node (lf 12819226791) (lf 14497120404) (lf 139104396091597) (lf 3490139))) (node (node (node (lf 117657945956498) (lf 139648178307096) (lf 117657945956498) (lf 117657945956498)) (lf 4228341791) (lf 69825498701915) (lf 16712130791)) (node (node (lf 6375612447) (lf 126458870415456) (lf 6375612447) (lf 6375612447)) (lf 127008023044291) (lf 15504023779) (lf 141304224751857)) (node (lf 58827831877675) (lf 5436465227) (lf 13355938164705535475786) (lf 3195187)) (node (lf 3557187619) (lf 1108007568621101206) (lf 62129856897103) (lf 3457381))))) (node (node (node (node (node (lf 548883) (lf 3457383) (lf 548883) (lf 548883)) (lf 1482805) (lf 66526963769431) (lf 61030076833871)) (node (node (lf 18143619768329) (lf 119858847760436) (lf 18143619768329) (lf 18143619768329)) (lf 69823216705567) (lf 69825498701903) (lf 1144050661371723990)) (node (node (lf 6375596055) (lf 139653010145376) (lf 6375596055) (lf 6375596055)) (lf 1035945575865442498) (lf 15504007363) (lf 1157564759124410592)) (node (lf 102815948431523) (lf 6375989323) (lf 131407546245323) (lf 3522869))) (node (node (node (lf 1679533) (lf 3482023) (lf 1679533) (lf 1679533)) (lf 8120639541) (lf 136903762043081) (lf 140203907735759)) (node (node (lf 6789122479188201341064) (lf 1917034) (lf 6789122479188201341064) (lf 6789122479188201341064)) (lf 1441184869865881632) (lf 123710025162911) (lf 1153058410315186392)) (node (node (lf 6509830175) (lf 136355548954736) (lf 6509830175) (lf 6509830175)) (lf 114912455598217) (lf 129757943210210) (lf 3383707)) (node (lf 4094042157) (lf 1712209) (lf 62129722712109) (lf 3227973))) (node (node (node (lf 5570224147) (lf 3375485) (lf 5570224147) (lf 5570224147)) (lf 11584834534455803985946) (lf 52233044189211) (lf 1657386792662171728)) (node (node (lf 120409073885339) (lf 119860189937736) (lf 120409073885339) (lf 120409073885339)) (lf 55530236715075) (lf 53332690051105) (lf 17181941996)) (node (lf 3422871587) (lf 120410282221763) (lf 131407143297191) (lf 3227925)) (node (lf 4228243499) (lf 1008921229322191048) (lf 139104396091627) (lf 3211601))) (node (node (node (lf 12147957909) (lf 102264782405656) (lf 12147957909) (lf 12147957909)) (lf 68723570860077) (lf 53332555816989) (lf 9445818464107210014896)) (node (node (lf 4093878293) (lf 138552827412566) (lf 4093878293) (lf 4093878293)) (lf 56630687899719) (lf 1153045214162190496) (lf 1153061708850118878)) (node (lf 1324114368627269666) (lf 6241755205) (lf 136905372803273) (lf 3211559)) (node (lf 401455) (lf 1761367) (lf 9298240007368016167084) (lf 3318163)))) (node (node (node (node (lf 1597603) (lf 3441003) (lf 1597603) (lf 1597603)) (lf 11363446580124630417428) (lf 66526426882073) (lf 69826438291535)) (node (node (lf 84628054144109948558278664) (lf 128654940913716) (lf 84628054144109948558278664) (lf 84628054144109948558278664)) (lf 105015844126878) (lf 52232909938719) (lf 206716306915384)) (node (node (lf 12819112095) (lf 136354743648356) (lf 12819112095) (lf 12819112095)) (lf 48933703852101) (lf 8634112179769926238370) (lf 3162371)) (node (lf 129204361715875) (lf 7449862223) (lf 131407411962059) (lf 3522875))) (node (node (node (lf 148439304618014) (lf 3391859) (lf 148439304618014) (lf 148439304618014)) (lf 8120639513) (lf 16711950553) (lf 131407411994799)) (node (node (lf 7969822190145161576584) (lf 2080894) (lf 7969822190145161576584) (lf 7969822190145161576584)) (lf 5033746499) (lf 140202699612375) (lf 1153058409375531192)) (node (node (lf 6509830169) (lf 139654620758136) (lf 6509830169) (lf 6509830169)) (lf 8560226109437932765320) (lf 1892455) (lf 3244301)) (node (lf 7315365933) (lf 53331750395977) (lf 68726792478797) (lf 3375433))) (node (node (node (lf 10403111059) (lf 3473789) (lf 10403111059) (lf 10403111059)) (lf 104466155389082) (lf 12765570287955625001034) (lf 132507192107241)) (node (node (lf 120409073868947) (lf 128656283091016) (lf 120409073868947) (lf 120409073868947)) (lf 13490495683) (lf 12986944728738600452128) (lf 210015244632126)) (node (lf 124256223805603) (lf 129206509461699) (lf 9076843046387410583718) (lf 3277079)) (node (lf 7449600047) (lf 5839151171) (lf 130307900350669) (lf 3408215))) (node (node (node (lf 47830433718291) (lf 123155503644696) (lf 47830433718291) (lf 47830433718291)) (lf 8389107765) (lf 68725987057693) (lf 811091)) (node (node (lf 10537361557) (lf 126458467762266) (lf 10537361557) (lf 10537361557)) (lf 12027736546106405347394) (lf 6778806339) (lf 1148553160883421374)) (node (lf 15436464295) (lf 13758980293) (lf 1117024664621465800) (lf 3457321)) (node (lf 7583703085) (lf 12617969311018801217558) (lf 9298240007367613317292) (lf 3440993)))) (node (node (node (node (lf 145140366901257) (lf 3342701) (lf 145140366901257) (lf 145140366901257)) (lf 12349513876) (lf 66526426767385) (lf 110621361578709332299202606)) (node (node (lf 84628054252200188107194376) (lf 139650057355316) (lf 84628054252200188107194376) (lf 84628054252200188107194376)) (lf 139650795946142) (lf 69825364418591) (lf 141303956299993)) (node (node (lf 14966579355) (lf 131956831289446) (lf 14966579355) (lf 14966579355)) (lf 12101460473106039095304) (lf 1603340847750594628) (lf 3227907)) (node (lf 1053937981860438178) (lf 16040730831) (lf 1071986469458690218) (lf 3375425))) (node (node (node (lf 13825851550) (lf 3408249) (lf 13825851550) (lf 13825851550)) (lf 16644513972) (lf 16711884953) (lf 140203773452463)) (node (node (lf 50031738724379) (lf 125356808634426) (lf 50031738724379) (lf 50031738724379)) (lf 13356277955) (lf 140202699579599) (lf 208915598770236)) (node (lf 88521290514584) (lf 1663051) (lf 1612345298024710182) (lf 3162383)) (node (lf 15906250925) (lf 12396644407632502292552) (lf 62129722662957) (lf 3490121))) (node (node (node (lf 29139004497941) (lf 3383707) (lf 29139004497941) (lf 29139004497941)) (lf 104466155389082) (lf 122610245001371) (lf 132507192074417)) (node (node (lf 1286173) (lf 139651399532616) (lf 1286173) (lf 1286173)) (lf 15369576645) (lf 141302345490649) (lf 141304358953183)) (node (lf 3557138469) (lf 1053955576194228418) (lf 136904835916005) (lf 3490073)) (node (lf 11745452199) (lf 12470404365078690807826) (lf 139104396091621) (lf 3359067))) (node (node (node (lf 118207768879251) (lf 131951596797976) (lf 118207768879251) (lf 118207768879251)) (lf 68723570810909) (lf 1826911) (lf 2023651)) (node (node (lf 2214846491) (lf 138553095848026) (lf 2214846491) (lf 2214846491)) (lf 118211393167559) (lf 6913024035) (lf 141304358969585)) (node (lf 1333096279248781320) (lf 15906480325) (lf 61030211084331) (lf 3309867)) (node (lf 11879694508) (lf 122609976533143) (lf 62129856929871) (lf 3375461)))) (node (node (node (node (lf 630829) (lf 3375473) (lf 630829) (lf 630829)) (lf 466997) (lf 14564384921) (lf 132507192090799)) (node (node (lf 119307817394327) (lf 1785946) (lf 119307817394327) (lf 119307817394327)) (lf 4094042145) (lf 140202833862875) (lf 141303956185305)) (node (node (lf 8191210140627843104918) (lf 131957099724906) (lf 8191210140627843104918) (lf 8191210140627843104918)) (lf 119311039013063) (lf 128108474425541) (lf 3449251)) (node (lf 1417261) (lf 14966972615) (lf 1941613) (lf 3506497))) (node (node (node (lf 3422724115) (lf 3506553) (lf 3422724115) (lf 3422724115)) (lf 33539064487963) (lf 136903761928345) (lf 9372022478413690945710)) (node (node (lf 102815008792731) (lf 136351925076026) (lf 102815008792731) (lf 102815008792731)) (lf 15235342531) (lf 9371950412022486253726) (lf 17181941996)) (node (lf 2617548835) (lf 12175256455500821782594) (lf 128108608643239) (lf 3293455)) (node (lf 3288719399) (lf 132506252353743) (lf 68726792429613) (lf 3260747))) (node (node (node (lf 10268876947) (lf 3506559) (lf 10268876947) (lf 10268876947)) (lf 8389107771) (lf 14698496154) (lf 141303419347121)) (node (node (lf 6241361947) (lf 126458199326806) (lf 6241361947) (lf 6241361947)) (lf 47833655337027) (lf 1013431976446263456) (lf 140204310388959)) (node (lf 1368103) (lf 7315497035) (lf 136904835915977) (lf 3277083)) (node (lf 16040452263) (lf 1769620) (lf 139104396091565) (lf 3178845))) (node (node (node (lf 117658348617879) (lf 1474612) (lf 117658348617879) (lf 117658348617879)) (lf 8523341883) (lf 53332690034719) (lf 16712130775)) (node (node (lf 2080595991) (lf 128657893703776) (lf 2080595991) (lf 2080595991)) (lf 127008023109831) (lf 15772459235) (lf 141304224751841)) (node (lf 10994520702001000833058) (lf 5436465223) (lf 13355938164705535475754) (lf 3375413)) (node (lf 3557187603) (lf 1108004270018969750) (lf 62129856897071) (lf 3506533))))) (node (node (node (node (node (lf 141841429446674) (lf 3506535) (lf 141841429446674) (lf 141841429446674)) (lf 33538661834789) (lf 53332287348761) (lf 61030076833839)) (node (node (lf 18143619751945) (lf 123157382692916) (lf 18143619751945) (lf 18143619751945)) (lf 11732696719070832476190) (lf 69825498701855) (lf 2039929)) (node (node (lf 6375858207) (lf 126459138850916) (lf 6375858207) (lf 6375858207)) (lf 1646665) (lf 15504007331) (lf 1157564759124345056)) (node (lf 129204227498147) (lf 7449731147) (lf 131407546245291) (lf 3359035))) (node (node (node (lf 13691617436) (lf 3506545) (lf 13691617436) (lf 13691617436)) (lf 66524279119897) (lf 119311441666201) (lf 140203907735727)) (node (node (lf 7969714099905612644488) (lf 1966192) (lf 7969714099905612644488) (lf 7969714099905612644488)) (lf 4765294659) (lf 140202833862863) (lf 1153058410315186360)) (node (node (lf 2214830105) (lf 138554572243056) (lf 2214830105) (lf 2214830105)) (lf 128107668906181) (lf 127558718603460) (lf 3227913)) (node (lf 7315267629) (lf 53331750412361) (lf 68726792478821) (lf 3342661))) (node (node (node (lf 3422773267) (lf 3391869) (lf 3422773267) (lf 3422773267)) (lf 11584825526706189451290) (lf 51133398278171) (lf 1657386792662171696)) (node (node (lf 102815008776339) (lf 123158724870216) (lf 102815008776339) (lf 102815008776339)) (lf 55530505183301) (lf 53332555735073) (lf 2089087)) (node (lf 11476983971) (lf 129206375243971) (lf 9076870068535266394310) (lf 3277077)) (node (lf 7449468971) (lf 1080978823360118984) (lf 132507057873101) (lf 3342673))) (node (node (node (lf 12147990677) (lf 109961363914776) (lf 12147990677) (lf 12147990677)) (lf 68723570860061) (lf 68725718605901) (lf 8892402629997261095088)) (node (node (lf 6241361941) (lf 139652339056726) (lf 6241361941) (lf 6241361941)) (lf 56630687883331) (lf 1859683) (lf 1153061708850118846)) (node (lf 127005338427555) (lf 7315497029) (lf 1117024664621465828) (lf 3227943)) (node (lf 7583703087) (lf 52232641470535) (lf 8855504637150434525356) (lf 3342687)))) (node (node (node (node (lf 13020446866) (lf 3457387) (lf 13020446866) (lf 13020446866)) (lf 11363464596172608667668) (lf 66526963769417) (lf 69826438291503)) (node (node (lf 84628054252200188107210772) (lf 131953475846196) (lf 84628054252200188107210772) (lf 84628054252200188107210772)) (lf 139650796044462) (lf 69825364451407) (lf 206716306915384)) (node (node (lf 14966595743) (lf 138553766936676) (lf 14966595743) (lf 14966595743)) (lf 44535120437257) (lf 1876069) (lf 3187075)) (node (lf 129205167055019) (lf 14027448523) (lf 131407411765419) (lf 3162431))) (node (node (node (lf 1433759) (lf 3424627) (lf 1433759) (lf 1433759)) (lf 8120639513) (lf 15101272217) (lf 140203773485263)) (node (node (lf 7969822190145161560200) (lf 109963645616186) (lf 7969822190145161560200) (lf 7969822190145161560200)) (lf 5570617411) (lf 122610245099679) (lf 2072701)) (node (node (lf 10625756950164884652056) (lf 139654889193596) (lf 10625756950164884652056) (lf 10625756950164884652056)) (lf 8560262138234951729288) (lf 61029808136231) (lf 3260685)) (node (lf 90673421238059478307651620) (lf 62127843418185) (lf 68726792478765) (lf 3408201))) (node (node (node (lf 84672462880915) (lf 3506557) (lf 84672462880915) (lf 84672462880915)) (lf 12752216234) (lf 12765570287955625000986) (lf 132507192107217)) (node (node (lf 837756402579759250) (lf 131954818023496) (lf 837756402579759250) (lf 837756402579759250)) (lf 13758931139) (lf 12986944728738332016672) (lf 210015244501054)) (node (lf 3557072931) (lf 129207314800843) (lf 9076870068535266164902) (lf 3375385)) (node (lf 11879702699) (lf 5839151123) (lf 130307900350637) (lf 3424599))) (node (node (node (lf 47830836387863) (lf 125354526933016) (lf 47830836387863) (lf 47830836387863)) (lf 8389107757) (lf 12839366271999406604316) (lf 811059)) (node (node (lf 10805813397) (lf 128657491050586) (lf 10805813397) (lf 10805813397)) (lf 113812943986883) (lf 6778806307) (lf 141304359002361)) (node (lf 3288653861) (lf 15906480331) (lf 1117024664621449416) (lf 3506473)) (node (lf 7583703085) (lf 12617996333166656798742) (lf 1957999) (lf 3473761)))) (node (node (node (node (lf 1245321) (lf 3162479) (lf 1245321) (lf 1245321)) (lf 12349513876) (lf 15101272279) (lf 132507192090855)) (node (node (lf 88520954929301) (lf 1523770) (lf 88520954929301) (lf 88520954929301)) (lf 4228358193) (lf 105784551419033653416149022) (lf 141303956299961)) (node (node (lf 12819095703) (lf 136354877866086) (lf 12819095703) (lf 12819095703)) (lf 12101460473106039078920) (lf 1603340847750594596) (lf 3326211)) (node (lf 1053944579064430763) (lf 13893198023) (lf 1071986469458493610) (lf 3408193))) (node (node (node (lf 1204243) (lf 3424633) (lf 1204243) (lf 1204243)) (lf 16644513944) (lf 136904298930377) (lf 8855513644349823500462)) (node (node (lf 50031738707987) (lf 126456320278586) (lf 50031738707987) (lf 50031738707987)) (lf 13624713411) (lf 140202699579551) (lf 208915598639164)) (node (lf 123156108132508) (lf 58829979623499) (lf 1612349146650951718) (lf 3211535)) (node (lf 129754184655018) (lf 12396716465226540220488) (lf 68727060930637) (lf 3162443))) (node (node (node (lf 1243008891927830546) (lf 3408255) (lf 1243008891927830546) (lf 1243008891927830546)) (lf 4094124085) (lf 14899962058) (lf 141303419347177)) (node (node (lf 2214830107) (lf 119861129461846) (lf 2214830107) (lf 2214830107)) (lf 15369609413) (lf 141302345490641) (lf 141304358953151)) (node (lf 6778363941) (lf 1679437) (lf 128108608659657) (lf 3162395)) (node (lf 12819226795) (lf 14564237461) (lf 132507057823949) (lf 3391835))) (node (node (node (lf 118208171548823) (lf 136349643374616) (lf 118208171548823) (lf 118208171548823)) (lf 1564735) (lf 53332690034775) (lf 2015458)) (node (node (lf 2214846487) (lf 139652607492186) (lf 2214846487) (lf 2214846487)) (lf 127007486189767) (lf 7181459523) (lf 141304358969569)) (node (lf 1333096279248764936) (lf 1062963875027697860) (lf 59930565173291) (lf 3326251)) (node (lf 16107577518) (lf 1108007568621101254) (lf 62129856929839) (lf 3391845)))) (node (node (node (node (lf 147339658756124) (lf 3408241) (lf 147339658756124) (lf 147339658756124)) (lf 3825639449) (lf 123709622509769) (lf 140203907735783)) (node (node (lf 88520954912905) (lf 1835104) (lf 88520954912905) (lf 88520954912905)) (lf 1441185969646010416) (lf 123710025195679) (lf 141303956185273)) (node (node (lf 1318945) (lf 136355146301546) (lf 1318945) (lf 1318945)) (lf 128107668906183) (lf 130307497681093) (lf 3482023)) (node (lf 3288703019) (lf 16040714439) (lf 62129722712165) (lf 3522881))) (node (node (node (lf 5570207763) (lf 3539321) (lf 5570207763) (lf 5570207763)) (lf 34638576115739) (lf 9150593986187843141784) (lf 1974385)) (node (node (lf 120407194837147) (lf 138550948364346) (lf 120407194837147) (lf 120407194837147)) (lf 15235375299) (lf 1843297) (lf 17181941996)) (node (lf 2885984291) (lf 12175328513094859710530) (lf 135805726957799) (lf 3326223)) (node (lf 4228259887) (lf 132505178579145) (lf 110016382146554406048989228) (lf 3293515))) (node (node (node (lf 10537312403) (lf 3539327) (lf 10537312403) (lf 10537312403)) (lf 33539064504365) (lf 122060489179290) (lf 141303419314385)) (node (node (lf 2214830101) (lf 128657222615126) (lf 2214830101) (lf 2214830101)) (lf 56629748359235) (lf 1153045214564909216) (lf 140204310388927)) (node (lf 6912532515) (lf 5436448837) (lf 136905372803301) (lf 3178785)) (node (lf 16040583343) (lf 14497120404) (lf 139104127590605) (lf 3195229))) (node (node (node (lf 117658348609682) (lf 102266661453876) (lf 117658348609682) (lf 117658348609682)) (lf 8523341871) (lf 53332690001999) (lf 17114783975)) (node (node (lf 4228112411) (lf 131956428636256) (lf 4228112411) (lf 4228112411)) (lf 963883583378350274) (lf 15369789635) (lf 141304224686305)) (node (lf 10994736874783114616866) (lf 6376005711) (lf 13355938164705535279146) (lf 3391797)) (node (lf 3959840803) (lf 1108007568553853078) (lf 69826572574799) (lf 3359079))))) (node (node (node (node (node (lf 1335443) (lf 3359083) (lf 1335443) (lf 1335443)) (lf 11363464596172608782372) (lf 66526426882121) (lf 69826438324303)) (node (node (lf 48930482233365) (lf 125356405981236) (lf 48930482233365) (lf 48930482233365)) (lf 140200551866543) (lf 52232909938767) (lf 25233924184)) (node (node (lf 10805829787) (lf 128658162139236) (lf 10805829787) (lf 10805829787)) (lf 44535120453701) (lf 15772442819) (lf 1157564758855909600)) (node (lf 129205167038635) (lf 6375989319) (lf 130307900334251) (lf 3391803))) (node (node (node (lf 385055) (lf 3539313) (lf 385055) (lf 385055)) (lf 466969) (lf 136903762043033) (lf 140203773485287)) (node (node (lf 7969822190145161576596) (lf 2031736) (lf 7969822190145161576596) (lf 7969822190145161576596)) (lf 5033730115) (lf 140202833862815) (lf 1153058410315055288)) (node (node (lf 53328528777241) (lf 139654083887216) (lf 53328528777241) (lf 53328528777241)) (lf 128106595131529) (lf 129757741859012) (lf 3178765)) (node (lf 4094009381) (lf 62127843434569) (lf 59930565189709) (lf 3227975))) (node (node (node (lf 10134659219) (lf 3416479) (lf 10134659219) (lf 10134659219)) (lf 11584834533905444192282) (lf 51133398212635) (lf 1657386792661942320)) (node (node (lf 120407194820755) (lf 125357748158536) (lf 120407194820755) (lf 120407194820755)) (lf 1459208065542299714) (lf 12986944728738600517712) (lf 69826438225983)) (node (lf 15235080355) (lf 129207314784459) (lf 9076870068535266394278) (lf 3211543)) (node (lf 4228243495) (lf 1080987069898670284) (lf 132507057873069) (lf 3162451))) (node (node (node (lf 810733705035423890) (lf 117657945423896) (lf 810733705035423890) (lf 810733705035423890)) (lf 4094074925) (lf 68725718605853) (lf 9445818464107209818288)) (node (node (lf 6241624093) (lf 123159932829786) (lf 6241624093) (lf 6241624093)) (lf 56630687948871) (lf 6913040483) (lf 1153061708849987774)) (node (lf 11678310562) (lf 7315628109) (lf 1080992019110461640) (lf 3408169)) (node (lf 7583703087) (lf 12617996333166656897094) (lf 9298240007368015970476) (lf 3375457)))) (node (node (node (node (lf 1122313) (lf 3195245) (lf 1122313) (lf 1122313)) (lf 12349513876) (lf 53332287234073) (lf 110620845065368920025317422)) (node (node (lf 84628054252196339615170568) (lf 136351522422836) (lf 84628054252196339615170568) (lf 84628054252196339615170568)) (lf 139650796044446) (lf 69825364451359) (lf 206716306915384)) (node (node (lf 10671579287) (lf 139653278580836) (lf 10671579287) (lf 10671579287)) (lf 12101460473106039095364) (lf 59930162520101) (lf 3195139)) (node (lf 129205167022243) (lf 14027448519) (lf 129207851638955) (lf 3277119))) (node (node (node (lf 1695903) (lf 3252619) (lf 1695903) (lf 1695903)) (lf 136901614280857) (lf 16711885001) (lf 140203773485231)) (node (node (lf 1269787) (lf 117660227125306) (lf 1269787) (lf 1269787)) (lf 6644359235) (lf 140202699612367) (lf 68726792364093)) (node (lf 123705863954585) (lf 8560262142083443769480) (lf 1612349146651181126) (lf 3293453)) (node (lf 11879686315) (lf 62128917192781) (lf 68727060930661) (lf 3424585))) (node (node (node (lf 1220629) (lf 3539325) (lf 1220629) (lf 1220629)) (lf 12752216218) (lf 12765561280206010400794) (lf 141303419363561)) (node (node (lf 981871590655615122) (lf 136352864600136) (lf 981871590655615122) (lf 981871590655615122)) (lf 15369543875) (lf 12986944727638820388896) (lf 1720444884026638398)) (node (lf 6778298403) (lf 129207314768067) (lf 9076870067985174806694) (lf 3408153)) (node (lf 11879702695) (lf 6107586627) (lf 139104127639757) (lf 3473751))) (node (node (node (lf 1252017190694215698) (lf 126454038577176) (lf 1252017190694215698) (lf 1252017190694215698)) (lf 8389107741) (lf 12839492372788972978204) (lf 679987)) (node (node (lf 87971467575444) (lf 131956025983066) (lf 87971467575444) (lf 87971467575444)) (lf 118210990497987) (lf 7181492323) (lf 141304359002353)) (node (lf 3288637449) (lf 14027432133) (lf 1925227) (lf 3162411)) (node (lf 925745) (lf 122610110881991) (lf 62129856929895) (lf 3490145)))) (node (node (node (node (lf 1638537) (lf 3285391) (lf 1638537) (lf 1638537)) (lf 1482900) (lf 14564384969) (lf 140203907735787)) (node (node (lf 101715094462613) (lf 1638472) (lf 101715094462613) (lf 101715094462613)) (lf 4228358177) (lf 123710025195735) (lf 136905775456473)) (node (node (lf 14966579351) (lf 138553901154406) (lf 14966579351) (lf 14966579351)) (lf 119310502125765) (lf 1603336999258325028) (lf 3350935)) (node (lf 1053944578930204834) (lf 14966972619) (lf 1062978719843958954) (lf 3440961))) (node (node (node (lf 1543675923) (lf 3449251) (lf 1543675923) (lf 1543675923)) (lf 1531963) (lf 123709622395033) (lf 9372026984762365821102)) (node (node (lf 10404224882845128286226) (lf 128655343566906) (lf 10404224882845128286226) (lf 10404224882845128286226)) (lf 15235326147) (lf 8265145767599913156766) (lf 1711436585126035516)) (node (lf 123156108132504) (lf 58829979639883) (lf 131407277777123) (lf 3244303)) (node (lf 1433647) (lf 12396716473473078771788) (lf 68727060930605) (lf 3195211))) (node (node (node (lf 1243022086335799314) (lf 3441023) (lf 1243022086335799314) (lf 1243022086335799314)) (lf 4094124077) (lf 14899962010) (lf 132507057856721)) (node (node (lf 1946378261) (lf 123159664394326) (lf 1946378261) (lf 1946378261)) (lf 1026932878649893058) (lf 141302345441441) (lf 141304358887647)) (node (lf 6778429477) (lf 5167996997) (lf 136905372803303) (lf 3195163)) (node (lf 16040452267) (lf 1769668) (lf 132507057823917) (lf 3440987))) (node (node (node (lf 86871620378770) (lf 138548666662936) (lf 86871620378770) (lf 86871620378770)) (lf 4228341807) (lf 53332690034767) (lf 17114800375)) (node (node (lf 4228128799) (lf 125359358771296) (lf 4228128799) (lf 4228128799)) (lf 127008023060679) (lf 7181459491) (lf 141304358904033)) (node (lf 1400875) (lf 1695823) (lf 61030076801067) (lf 3457325)) (node (lf 3959857203) (lf 999917878962077846) (lf 69826572574823) (lf 3424613)))) (node (node (node (node (lf 1417373) (lf 3441009) (lf 1417373) (lf 1417373)) (lf 8120639541) (lf 136904298930391) (lf 132507192058063)) (node (node (lf 119307817394325) (lf 1867876) (lf 119307817394325) (lf 119307817394325)) (lf 1441185969646010400) (lf 123710025162959) (lf 141303956054201)) (node (node (lf 2214846489) (lf 138554169589866) (lf 2214846489) (lf 2214846489)) (lf 119311039013061) (lf 130307766132933) (lf 3514795)) (node (lf 3020251173) (lf 16040845519) (lf 68727060930667) (lf 3547567))) (node (node (node (lf 1812127763) (lf 3187075) (lf 1812127763) (lf 1812127763)) (lf 11584834534455804051498) (lf 1794139) (lf 62129856946257)) (node (node (lf 102814874558611) (lf 139650460008506) (lf 102814874558611) (lf 102814874558611)) (lf 1017924579749298371) (lf 53332690051161) (lf 2097405)) (node (lf 6644080675) (lf 120410416455883) (lf 135805324288167) (lf 3178773)) (node (lf 7449485359) (lf 132506252353741) (lf 110016824881924623630434348) (lf 3342667))) (node (node (node (lf 12147925139) (lf 98966247473176) (lf 12147925139) (lf 12147925139)) (lf 33539064504349) (lf 53332555817037) (lf 141303419314353)) (node (node (lf 4093911069) (lf 131955757547606) (lf 4093911069) (lf 4093911069)) (lf 47834058006599) (lf 1153045214564843680) (lf 140204310257855)) (node (lf 6912598055) (lf 6241787981) (lf 132506789388489) (lf 3211553)) (node (lf 8781505959783715651750) (lf 1605780) (lf 139104127590573) (lf 3277149))) (node (node (node (lf 1253401) (lf 109963242962996) (lf 1253401) (lf 1253401)) (lf 8523341855) (lf 69825498701911) (lf 17114783959)) (node (node (lf 6375596059) (lf 136354475212896) (lf 6375596059) (lf 6375596059)) (lf 1035941177416278210) (lf 15369789603) (lf 141303956250849)) (node (lf 102816082665643) (lf 7449747535) (lf 13355929156955920744490) (lf 3424565)) (node (lf 3959840787) (lf 1777753) (lf 69826572574767) (lf 3408231))))))
set_option maxRecDepth 524288 in
private def p2398605 : Prog := (q (q (q (q (q (ReplayFast.packedGroup 6 0x8c43544aa389ce2a8a3d7c8370f5d2c2620b8b08961f13e433a421380be084a586c58f04a52c2e340867496131a044a64ad98dde187456c4b0792ee1f3a4e0c9c10d912c16410879893f319e44fc4a9988022a62581ca970d912c064eb868e95ff1a044b54afd908e21145304afb88261a3a57cca8b0d1d2086411882095ef13e4291430d861a05d257ac67f07e92bce33f867495e3157c2ed4aef8ba61e72576c27b0d952bae33f86e295d3167453f4ae7908e05dc3c3823e95cb17dc1718a35946a1b2239bc7370055251e4a3868695c713ec2934ae185c60faa56fcacf15bb275c3434adb8aa2148256cc67d0dc52b5e1718ad587ce1f3c401c823100614ba569c12b099d2b46112868c8fdf1fc43f74acf8b3e1ac2507ca0f040d1f9e3f384c8959b166c2914acb84c21ad2564c6db0b211f9e3e487e6958f1a242d78946958b190c428c8511587214c40d4ac1947a1ad255fca3d0d912af64a38688957727bc4244ab989921ad455bc9d50fd12ad62f784ef0a5d2ace2848674956301fc118471f8e3e1fba557c5ed0dc92ab611a82148e37104438d4aab8466018c11a4aa985820f72553ca910ce92a960ab899a9547055c28b4aa1884e28fa0b6c16d0c892a7e2cd8512953b0bdc2ad8423065d2a6e21186a895330ec42634a9790ae2a5641b8800952714042c8471f94ee1c7c4124a91800e002428548358f96211c415471b845604ac34584c90e3620d2547c15704192a360f7817295171f244184a8983de1912543c5f10d9129265248514950b20cc3434a8392f61452540c12b144129fe2748514937319fc4dc479d8dde1aea390c7210f3929f6300852e94f711fc3644945928a1fda53cc3b10c8529de1d8864894eb18042984a73858a144a538c2c305b60c42537c3cb0e1529b637e86ba94d7166c3604a698b4a1aca4b2c4e90b3a144a046c12500a60232387c8410e1d2576094877592ca00aa3b0c01d12ba1d8238bc77506761c5c3df4a6780a60822532c21f03ee095410347278e4e00724a3c94710691c66419870d8e3221144a7470b8e1a1c2a531c2e307cd298613586b494bf00ac307873b0fc6206252ec9c70a291ed641f87b494b7139c27489150c2a247252cc37106de148252bc1650a9529563108a5382ca151a522c2fb148929463108668949f08840088092949b1064472431b87f20c6c1fe4a278ab2151a3c1c783144e1a22525c21f0d1529264bd8686948f215c4f686868f63208c3d84a458c3e1512521c4f90a492906031821687c30b4c1f04a3f845e1a9a51ec9bf108528ee30b89829473271c1064a3784d626da51ac9a707cd1f3641b87cc8f93214c3e44a3388661aa2518c1ef02e928be4ce87f28f1f1ce440b878e945b13bc515c2e30a5d28a627d8674944f1c8441e4a258fca1cf601587170e79288e130824094430ec42664a1f8ffa214c3d54a1d8256024a50dc2b305fd286630586c8942f032c1294a158baa0092509c6cd0e47214439188310d111da641b8768942326fc3f94a0f941a1ad22edc2d30a4117662ec85da941b25143bf4a0b8bee2826273852e940f139c2994a0588fe1b32501c4b3140318c437149ff85ee15124fec9bf0fcd27ee0ec80328e371c6c3f549f98aae1a8a3bec8470ef927de3d687f5908e1fd22edc5db004927d641d87538fe21d4a4f9c2d30a4927c616883d693df1a244f6c71b10691d5641f875493d720d441b879693d31b341c586ca932b19ec4ca49e7805602e439a875790821d5a4f2c3e707121b224f1c5fd0d911dae12d86b48e3b1c743b549e18de21afa4efc34d08b927762ef8024939719fc4e549db8c3a1b924ecc6b513af20cc4eac8471089274e20c86a893a311e436649cf89420fe24e6c4ad07f9272e250841507f1272628b89c78ff21e024e2c2d307ad270e36589c1906226fe4298850937b267441849bb906a20dc40f49b989560ff24dbc4610d6926d6170852e9367139c28b49b18f62208c41c4765905e1d924d7c23f0f0b1c8c3c2476d8f661db24d6c5530d451ece38f87b2935710bc35149a985ce0f9c1c5852e934f1f3441b88568f4f20bc3d349a38d02268a4d2c3c9090e0b9c1f349a385ee105c1fd497992f21df24d0c6ff0d45267e0fb8261040d267642987fc9337139c28a499980c608bc10949978cee1bd421c86a6932b10641fc41b9837205ea4c9c7b5107e1e824c8c5250a460dcc2eb8024931f0e744c2498d831e16624c5c4e90b3a15ea4c4c6790ce9261e27485a50af1201e4298806930b077401949838cee1bcc3714981850e093a4bfc5ef11f125f627f867492f71fd44bcc847106525de41188029297252c00249758cfe0a2425a86ea92e7093c08c84568ff31c743fc497185820f7a4b7c6df0ce925b633e896b8a0219d24b4c1d90295259e1a3802492cb1cd4388c01d0e221ca24b1c5ef0a611c2e385800492c3141c1a7859692bf001400e870b12bb20fc393495b836209324acc6c112af17442e7802492ab0d344a9c4af08a925462d7894f84d61aca4a6c2f707e9252e015870f10821cd24a4c7350055251e35889458e3621224a1c2b7056a16424a0c05f042d24fe03183dc927b018c10a493b87fe0f5c16989399272235c20688c09273100c20388c4926f225c2038898926b08641088933843e21ea498c8d9080623da497c0eb0049) (ReplayFast.packedGroup 6 0x311e111825d83ee0972622c3d10e25284e13d82291425310e2df801d102531061d885f10c8530fe20c867b0d4530f623c889a987715442914c3989ea30de1e7879e986b057c0ae894a98670484618c7330f4130be20d83d697ff088c5ff49c193821a225ffcbff0d1130b63008c2b8d92215c4f68c269853117c6124c2792661a22612c3ab098d308e52c83c29843302c4914c1f83de0a7212ec25d183b054c1034c1b82ea05cc09d8162983307bc3e94c1792360ec44654c158f6a1c9a603c5530aba301c1d8891298271c8442e4c11809e0f72607c4fb0b92148a606c55d0a45302e0f7821b0539302633c88a0980f154c2b088c8980b08241208b89053e035401c80f3180702e402a87430eb1300627c85530cf215125ffc831137e2ee25fec8d317f707bc53b4bf9859e0afa5fbc9330d152fd61e4889a83cb07943234bf385060a043ba4bf184461a225f3c5570d4906b633c8be682f3055412b81e902f206b25f7c0b512bd2fb64ab86bc97d71d0c3954be98efa1fc25f3c55b0d452f960fb879e97b32f6405b41ad8b5206b25f1c4e709da2f7a5f0c79f10a92f7e1c082eb000a1ea23dcc7130f712f76273879e97b7220c23a888097b31d5c4a447f184aa1fc247ac8f517b2239c24488d697b311e423f88d491eb240c472847511e92f5e0c0859497ab23fc23088f0896b12cc25a803297a70e441cd832e87530ebc1d48774863f0c7c192866497a308b44304bcf9146169444f4bcd8bae009416a85269797075c0ed814a979305942a74bc7831e2dec2c94bc596f616425e1c031072e16643ea81909783045c03d4bbf87360c0a53ac4ef14e92ef647d846111d92eee44a8bb984f61b325d7cbaf176f24842d2890e976b24844938919176717bc2bc4bb1822603325d7c921174e243a5d6cb2b175716942894ba984b629a25d3c4e90a252e4e5c9891b0b4a24225d2c3b100220c4a5d1c39f0c722e8601684b8973f193c32a8590973b141c33a4b9b97362e74206841310d52e76462841110c92e6e47f8875081e233a194c2cb065120de42388369733045c03e4b978a0615124bfc97f11f52e5611388609727167c2d78906972323dc208886c971f23dc23088e8971b227c414887a908f211c46b840b10d5214e0d78592908f100c208886690830ad4166882a907f151c2a7831d0ad920de47f88e1080a21d2417c8851102100c447482d84c216bc4148a0d0d6520ae2c887d50bd520a60ab899e90470d3c1a382d707ad205e217880f8ab61aa23f8c1f70436055c10347e389f60b3c3eec34f057d1f6621785610d511f562c881b10b311f4e095822705451e460aa899a803b1e4400e40058f220012015c7e300551ef63f187bc8e5b205c3964715902e1c523ddc8170f751c4e41787128e9320bc3a44743905e1d0a392c82f0e49080642082008fa3210440747c790821f723dbc8410f6d1dc642087708e8321043a043d3907e0f4a3c6c83f0f191dbe41f876e8ce320dc338479f908e20aa3c5c8470fa91e1e42387868e63214c398477990a61f4a3bbc79f0f151cee3f887d88e731fc43e841ad904606b2338c82d0ce11cc6414867087a71f1c1e942018ef208020d6c777035900ae39d802a8e5b1ce4015401d8e620072395c72b00391c56396801c800b1c5400247138e2600124c6c50913192a2e2038a8a945f139c5174b3b89ce2cea046c21d01192e2e2f78a2c93b719f44ed4a558a0a295252bc50514ad292e2018a4a837306740dc4b2786d62c9a5c4c12b043a0a7a5c3c34d08a92e16183864297070d3428086290b212036411880c908b21143454a458d0229124ffc68113fd2e062c4845a96df081c3bfc8370efd202642388088e6b19dc372472996e6181c015873510821ca45b785ad0b5600725bfc17f03bd2116422883296fb044c1274b7b8b8a171c0124b7981ca1ad2399c73300552dde33f84a10dcd2dd61898315054a0b225b9c46b16e309cc35a4b6f8d661ac4139827108d200725b6c4850d992dae07282088e5f00743f1872e96d312245b3c3c907cd2d962cf86b296c70ec45628a7a96c327543e54a15942a190a3c7c78f00551c3e387800496bf0074163872b0f4720bc3d14b5d87460b641974b5b828a09325acc4610d61211642388450d652d5e2f686ea96ab18043644b53831e093254dc67b15352d4633d86a8969f12ac3754b4b85b22d2a5a6c9bd0d0d2d2e1d183289587190c3fecac30ff92d263228a158d66178e4ea881c8baf175c50a45e18bc2008c2f14b478a2a146427582c6968b139c2fb8530851f008400f85e4851b0a3c016828c95170b8c3438a8b07d92d0e42487eb08d61ad406f84c89683124c3664801900220dc42b86ca967f11f4266837b07cd2cf61d885ef0b3e190a59dc689137a14ca59cc25b116d2cde1b883c2905720ac33849f793ee0c4259ac62516670a1c3724b3183ee2252597c41907b52ca60ab8b2915492cb608a83fc9657139c27489108e6720fc3994b29938e081a593c2b506a528be2978a2f0a2520d6338883507cd205638486e28e9720fc40a406f805601bc39c88170e952c960fb8206962f1bb458b4b238cee1bcc3514b218b4a1ac258fc1ef0c912c763488674963707bc3234b198b36149a58bc6770dc52c560c782509627189c37147f7906e1fda3a8c8370ea1200e40188589623)) (q (ReplayFast.packedGroup 6 0xb5a512ca25092926b633c89ac99f70ae41ca82fc9843229410d8c2095d3055c5744cf98d922a1c2fb891099eb25945088a8684bb086c0fb825c8f271e4c67a4cf7850217fc36549dd8bba2772678c4ef0f3d32a616985551485299e27c8ca884bb33c412e8cf704f6299a67bc689107a1cb6390827b19e9097610d81f7124609ec12a8689106620c43be8787137e09745328209048208fc4f486cb029a03fc01c80d7038a00ac39689490e1e1dcc3ad817d187202e2610c27b19ea304c3664a67984209543c9c7970f2a1e4c3bf8787137e0974592824114ce08fa67ac255183d33ce21489c499e309ec366885710ba27b43908bf1184309546104cef88020b8c676c52f0cd60f9a675c227193933a666f8ce50e4e339e23485b50d61339623582650d69338e0f5864899c31fac5a18c250e4d337e1318cdd8b6e1aca0b6cb450b5e05b44cd4cdb837e07240b94cd983521aca66bc22702560a8266ac4f302ba14c2669c3d719a30ad4667c36b05ad328e651887a999b32bc1ef45d38ba61b02665c67912d533264be800c998b10bc1f04cad85c60c3a651c02711550b6e16d894c992704a407284c898cb013c1ef4c4d882e0f5a602c4f90ad5300e20d83da804f009c44e4b898efe0822533c9e90d96053407f81c5129217c46514a0d941a2b2a014ca0d0411009e014826103ee299c23c848504f62e2410d8c4d004e2124421877f0f0a08246018240971311e411080270442213c3908c9494cf09ec6498c050d99200e30582e1100628624a6c3cb07cd205e0f585b70c89203e3978772887710ec407473f88462532014c1f718ca00a4479847904f6095410d86cd10ae215442e877f0f0e1c84592820904ba08fc1208b89053a053405980b503c61cfa06ac679102d00a606a80290df2299c656885710aa21743bf8721198a331e13d8c0b84aa302a662c78703ee23bc13d825504360a7c14e8209164a090411f825d0252078c01c814d0e7f015439f876f0e1630e40be4cad84f630f43664a6780520354533885d0e422e22533c2210df209ec0fb86cd0d9627a423c848511de09545c48cad0bfe1e5c396877f0eb6299c104805101713196454827b087e319460286ca98cb035421f82370bda331460286cd140a11cc644845508ae0f6c1eb836b056a32bc030805b125e0334017800d18ca2c9a662c43f180a32b436680af08e6115a661c42f138932ce65984549983170429040d581aa229a65cc463197132fe48e84e912152e2613d82551711035606a8cbd90ae27b45f84c058436301265dc40107622a6407084cc81ab035444e45a1875a16843214cb9816611321acc44d06b2114265bc011062132d6657845a9967044c22d4cb1899a0d7c26440d581aa2ee2657c0eb0092019a06ac0d5114d32b60fb8255171209043c3879481ab11e406a4cab84aa09025b5c1f716d532a62aa89fe994f17243604b6b84be2daa652c3670e21328e3b8817c994317242934a6783ee097c53341a184c61acc0d0823e83cb17fc0f24c9f8b761e4264ec27b192900a6014887a993701740774c99847e090c0ff80b8992f0da41e14c9584b604ac14f4029915600a4627827b113a226c649c46108f22b2c51e86cc805300a44554c81874a0b7c1894c5f820203dc0484029805222724d7c1f704c22b2c3598367135e1f7c06d80e5048208243bf87888fbf11b438a87de81e72aec13081f715961acc079875981ca03ee3c1820881e70d9c23687e1003a1e0c12e4029989e09ec10d843f03ee09846268759004f31340fb826115961acc23489af18be1b3442b885510b61d443bf87870fde2c941048241047e0534027803907b60ffc388872b0e5e32043e187430ee6009c01480fb01e601540be859f1929317e6498c4d83ee098462f47599092210c3bf8785137e082412086cd0072121405c87590e86313402a4ad188222b4264ac4cd012200441da4c5f96e62124421877f0f0a317a626c483090a07dc1308c931092210c3bf8785137e0824120823f0d9601446264c93890612140fb826115961acc23489af0e221cbc4a4881119261b2c42b88550efe1e1c6408240992707dc1308609038a17fc11f85bd0f121dfc41449af83ee26ba648cbeb00a9323e42687ef099130962348c24991b00dc1e683e899170e942664c89883210cc4334c87868e0f0a642c14d12bd00fe1e6803f07d1320e16783d6990307dc12e82090e2a00e43ad80b892f325e434549af84ba06844d7877a93cb12444f24c7f87120f9a63ec6790a9d31ee274888a98f322342fb888898ef15644ff4c7589da13ac3874c7391fa17c447d4c7189f6148a633c43b18cd109621282f707f531be0df81c902e131b6160852698d724242f8890698d313a446e4c678ac21a8a632c95718c714240c2859298c30954091829e98bf082406b824098bb00440b9435b8af60d6c2c04c3b89f2170461d4c5b89f61734293431580220c5262cc4f918750356111827b180a1b2c366838b090a1a24419883d0efa1e1c39080d498af16c41d786428b4f13a42d3857a81ab07dc13d825501a931560ab87831649314e0ab851898a30ffc1ed4c4f8d7e22a2602c85d0e4221543c388570efe07dc13d8255180931360e289e681ab0824120829d17120a7c01c80d503c601543a18736980700e46014c4b872e2c9a624c6150a89) (ReplayFast.packedGroup 6 0x13a42ce8a48944f19f430e8a269c5b183436581c71c4938ae00480669c530044113812b03de0ec426687eb0fda1da43d7882102ea0c542888a769c4f06940d582a29c4b139c2984e2388c22c82710c2290d11387e2d987269c3b170c3604e1b8cf619d270cc2b905fd385e070829e9c2b0f242448a6290830b3c4204e138d9a384608083e89c1f1c841514dc383ce370a706c2e31a7e1eaa705c26d0b6e211263fc06d09260fa21c5c38b18fd27963e489bf13c938260658456946300441138a30928f16bc4a34e0784b61aca1bec37d0716190a702c5f115d9380e1a784549c0307bc1514dff85760bfa6fec2bb060537ee0d2829c9bf31a1c4bd85169bef017c10c8214969b101c5a68b8a9beb032c1284df38b4a14526f8c26104112de63be89d504e62de41064def80b610f26f6c26b041137ae4bb885914f537a6065845a9bcf0adc16b4de59096253a6f1c2b71b812f861e48be11b211536339854c9bc3018c1ed4ddf815a02ac02d807c9bbb0cbc69383309bb7096c44a4a5d82ae29743f84da58cfa3692667c59d0af10e264a18cce85d711fc36483e707120baa4b4c969049934fe4ce87c919da0f9c1f6860b0cd60f2c1e68d3e99db26743e48cec9bb308bc00a4ad788122b5a6ebc4ad018e115a622c41907ad0f3e1e78c4498ef1a0417b89a318ee2e5c0398d089bab114422580fd01b62f626e9c7f70efe312428b4dd1878210a426c4dcf85b20b8c44c841507e937362dc8a729b9713f427f800c93d727ac3454dc98d9627a46c481bf1291371e00e88130b79143e2878c489b8b1a244bd89649a7334e422b47bb867a1eec3ad4dc383da1dd24a6c2a512990aa64ea879f0d622dcc154846916bd37061b982d69b7f12243644dbd8862019a6ddc36b06a136e62d7899a9b6f1e7c419868c9b6b140433e854e9b67019410b4db18d02153a378c6f10d751ae613586b89b5f139c6d68dab1b5e36c26d5c99b0f2236aa6d8cc35129205c40d287109b5f057c63785309b5b05546d5c14f12bd36a60a881f90415369e2b184350d452836506899e9a9714043158d4a9b4b189c3724da389122a1a6d0c26702b208326cfc3c908ea0f9a6cec4ad07f11e3e3c782849b2b00446ca4b2984aa07dc5944d9b84e6014c1064d99892228626cbc2c309d6145a6cac2dd0621364e21586f50d4d364624486cc9b1f0f2423a83e89b1b11541cf85909b1718b425786ea9b1303dc07c86cc9b0f1bac32786e69b0b07bc1358b489b03071c6c04d83828604ec1034d8183760a72650c4fb194135fe2e08ae293f31bcc4fc4d7d8dfe27e26bdc1ef1af30ec43234c1d84ce30726bbc287049935d620d83dc9ae70e1c2974d7195fa1e526b7c18d050e094a6b6c26b053932160a98c849ad71a2c4f5829e9ad3124416f83e69acf17c43654d65821201f2645c47d1915358e11886a69ac300a43594d5f8c0e1cca6aec5b918a6356e1b186b099bb09c466e4d5988f21b342268275015e093a6abc3851aab0a9c19d4d53896211526a8c6890e6220c2630c27918c1110e2488442953311d454c4d4f84c221126a6c15904ce081a6a5c18d0b252a0e0ab8a830d1113b627584ed0e1535260f781709a8f17dc5a44d4589be1a6c26d4d4382ae07bc68b8797053935062a985249a7f14cc69ec06d186934ee39888429a730e5c22d4d3788fe2eea69ac22d0d1534ce20a83da94ff056453f4d318b9a172c01245e98042007c2f44b07960e14ca50fca1f062534be2b1833085cf0b94173894a9a5b030c22d4d2b8b82148a694c3c1065d349e15983029a4b0f042714d23836209424ddc64313761a220e0c10709b505060e0814102f53486135821b02ae345a68fc4e5146b28d42894d1d9512346e3fa881c9a3309bc09282a29a2f1fdc3bf8d118a2a31263368206970b0f6c657882308b504360868132968b0d5c16347a989da07e433844c18a0231221d9c2710b761aca14ac4ed03f21e7a0b6c5af09ce17dc0b686cb076614bc3ff8a9513aa207c35982950c890ece2fb816d0d962d1436484e70b5e0ecc40f881d0fee27544cd85130d621acc1b180e7034e34521d9c5f702da1b241c38b850d962d1408284e70b5e190c399873d0f821ea468885130ff2212c358835f09820eca688c387054a0d74174847f076505b62fb885710b21fdc54a882102d92e162fb84e70b5e3444364885710b21fdc4108b850a25344668885f709ce16bc40f881d10361fdc4ea89bf1336144c35886b30d96069c16280e7168a34563888d069a2710541eb4d118bee139c2d786430c8a0eb418385130fe61fe44df884b0d961ac43598b451a0e039c0d18710968b17dc2d781c7037a2d14687c7fd0c89343608780769a17140c684c5050019341e1c381051291341602881fb0411258e27789629a07123450c4c558446315267bc6150a8d337e1e5870e98430fec1cd8a1a95b7104c20488e0946b0b041eb49af85aa2b6a3c4c48d0d911dde02380668e5b1bf435f419f827a067c0be44438bfa0b7c51a425d84ba328c61088a504f6086c25e84430e5a213a221c443135d15ce3c488570ae5110e247848d04c207dc5658cdf0886119423382410e221ddc4a4885d19ed15ce11f85730d953406421877908951e4e3bb884e84bb09740fb8ca3184233fc492827b04aa086c3c94cff8df61afa67ec3190566))) (q (q (ReplayFast.packedGroup 6 0x241446382e314f93cfe28b8a7f02ae222a5d5c91d12162eac494432783ea0c9c7404a11923a242c48a89291ca6284453f4f3b92f62eba1c6c9070c022412193cd39018600bc00584af12a60cfc1ca838d05ae0c941938af51e763cf637b84d89e7704d41ed8aab1bbe08446574f398d9a215c3fb89ed0d0e247453f890a8dab07cc381866683eb00c436a8d3904923cc40fa84ff1e5107d636a8f311a72030c124856705a207d274dc8d11d36249267ccf1b17263cb479b8cf910ae1fdc54a8513120e23644828b8b118d3cde48188d3124224645d78d1b16793cb65c989271226246c48488df1e5a18045174f359e6605b4793cf2711b13cce47c847f11b53cc628289889e5f304c76b4e9b925a238c48f8901122e3a6c5c54f2d92260b8c4664f2982d6052a78dcb2b120e13bc48246d58daa00bc79484ff1a72092478d814a83eb07d40124f2b91c211fc47f41f5806207d2794cd3901860924018856d05a207d401249319262242a0fac1f50369291e52386cc96c717c45b14f2788fe23da6b6c8d911be259446e46d58d821b5433b897d095e1b0436a8677000e34e412480c308aa0cfc1cc8d6d0dc51b5636a84ff05a639242b54f25912e229445188a1167a227236ac4af0daa28042b24de58d0e229a500c67d14011b5625784550daa1c24257802f00160b0419f834d071a0b5c69c842907b6092433a84db1d1e24bc0318505036a0784792887b1bca249448f890d043e37126f2cb931bca1fe468f889e9e4b223c48a891d1216248c494826b0bde333a791c68107f5068e0d187de9e430d7c3ef4f1f88520f041ed8e8f09b53c76012834717893c6e0ec829280fb043c025807c9e3338944de86888243167c2f784ef0a5e15ec40487fe82070484264810301213c5e0af8f158c0a14c2789c4a3093e00ca788cd39164e116a4bcc3df07ae013c1ff897904113c3e33381cd1ce93c363398bc516f60e22785c3c908ea100c1f34f098c4e1baa783c41b1bc13c1657a83f905f601d40194f0390c235d60318d7497df153c2a484f90ad902ce0598bee9e0308a460f4eff8b36164c5e74efd896a2c2263bc55918ed3bee76588a89df301cc0264ef780c203ba77acae90b3a3472779c877124a2e94480479384c2392c3c982409de31c9c777c755016d3a0e20b8e829ddb134c1eb4eeb869e1642774c26b053d3b9e0e886669dcb187c3108032836719a433081b303e53b8e01b807084b309641d449eb882227ac76b4ee1804a0b541eb4edf804203b41e284da93eb231c4688a691195023e11680110d1e27d40474edd885a0f6a74ac49d1d29357e3048d5e9adb00c40178025019e0d3465281f50bc206d2652c65f0caa06d24b3c45708aa030c4b341a584d61e5c42488571ada0a7c4a78a61034a37240708ca49db719ec20c83f49db308ac438410d89c6043426c4247885e158c5914243848e090c0fe81ff04ca098c4af4ed783de335a0c5c18b006535462778d509dab18cc3724ed393ba1b02768c65d09b93b3e1288111019d3b365a9800c9d971bbc35f4ec984222aac10b4ec78d9627a452f4dfb835637ea762c18304993b0e30c8ec18c3600ca75fc05b1c7d3af61e4847514c53aee205868e95c3101c5704df389d237ca75cc21d1a093ade281800c9d6b12bc25880329d671c3c38881f9135d3ac633989f296ef12845bb8aeb0512263c57a4eaf8e821d7a756c3ff0d0d3aae1cc84549d530fe4753c04700ed2df608c8b7c98672dd461984cc939f107c4e74ea587b60f7c21482d69d4710045314ea18b2e16440eb81909d3b164474e85948dbb19cc36e85909d3f185c5e285950dca3a7628481d503213a6e4bb88590bee29ea74cc39505720d4274bc00b0696064a74ac347004a02f422b4e938c661baa20ec4dd09be10741e24e63821e398a32cc4dd0cb2136a748c0951d1f03b40994e8d8b3e222a745c1191d0d3a262a885469d0f044422b4e8581860942741c2f307e93a060178031052539fe300888a9cfb13bc2bc480f901e050273dc6230dc539e61c68c969cef0f1426c4e75835e07ca51ecaed147a381a739c41f07e92afe55f8b209ce31c9c3b7817a9cdf381c736ca3d177139ae4df87790d9a1b2422581cb070a297a734c16502952eae2748baa9a7734ec3584e6782ae22ca732c8b90b5e22ca731c04b0199398627385129cbf06241264e5d871a0da41e34e5b831a093272cc4b31caf18b43714e5583ba18d20edc1db0065322e2d285af11ba185c46f4bad8d8a322a013c203004d29fe2b78bac8a9b16a453f45498a9a15226a1c21b1a850976362825c999f16bc5a44c8b84060972013c6c5004d2a0e1118a8290830adc4204c8189d2333a594c21b165130762008c8a935f086c60e45d58baa26ba5f1c40119012f7e1558bde85630ac45f14bc3873e2f0a53ec4ef14f9280e33f8a029ca7180436544258d02109221dc67908752f262828bc89b2719dc6c94db58c4e36d25a2c2a716892fe627e8bf89c330e5470c4de38a3a378a686c04b1a192576091895c9ca307ec02a4e4f800e019a4f1c48313c539361308d609c9709843594e498cfa19d2723c81f163d39162a986790d51390e1358d609c83100c6c74e3f88620f6a71ec18f0b2538ee1358d211c7321243594e378ff220e43444e3588221a1a719c14502cd38c613686b29c5f) (ReplayFast.packedGroup 6 0x3fde032805f1feb3fb40124ff388aa359422d4f5199a215a430a8a92973f2e7c19083250a76185c7a886730b22164c1a383db1fde3fc63698f0e9fdf115c49780491fdb318c0064f5183ea14ec6c384b10c2e1b945cf83250cea14247f482d107b600947bd8f510b1e116a7f5cf7b042d3fa61ed8fe780ba00325cfc1f50a762e7c2b44fe5966221ea5cfc5590a0236946688b9e9fc7237447d8fd314093f7678883db1acb044c7bd453b8d8214ec7e78d6505823f727f0c867080e21927eec47311562eae4538bab1fba10b45e84fdd97562f446f0893297572eac3448fd51eaf20cc3fa8fdc9acb14ec1608d65114e02b47ab8689127b086449e4d65914e02b47ac4baf975e21ea056c8330fea3f7445440a9815a084c6b280a89fbf0c9419084d89fbb227c4518bcf174d06660668007033232927e6c27b11653c7e6f084551f9a3c7a7edccd108a93f661ea82169faf0f6c555caab04213f5613d88bc9fa709ec45b4fd182ae224229dc53b064a3e3279ec49b1e793e367e784b11f1a3c427e7c4551efa3f360178b268a17142c0a48033028e1894372865f03bd14ee0fa85690ab219f430e8cd105ae1b9437580210046116c32f84b1095e03340038033032e077c29d867492df25bc35a8b2116713f2e7e585f70be224427e5c9130c02246a7e4c55d0ac60b5a7e3c68107e93f16143829098d331a446c4fc38b5618243ba4fc19a1a0fda7dfc6170b253d0e41987f51e86227a7ddcfbb12513ef6451859f11493eee48e89151246223c7dcc59f0bde36127dbca7b115d3ed634186749f6722ec565888e9f6319dc33a4faf85a615aa7a3cf4711193eb648f88d111c6245c5c589249f57231465688f893d708ac4f54f4f99463d3c45e4fa98a7a2aca7d3cab300193b9e026800c92df1dac459479383ba3b9a1c4c1d503a206d20fac3891d1607d414943899d1625bc0fa8291895e00ca0fac2910f2607d40ea8df507113e66704800c92df07d43c982911c12380c006438983ba250c006429187123a2c3c9851b1eaa0a4474587930712146c4b78f55170e00ca1c4ce8b07120a2a7bec45508ae33447bd8b92871307d43c981dd17ae250c1c48347001a0c947be83da97132e2442b4f7d83a207547cc4bd783ba2f5c74e479383ea1e4c7be82cf1f4b3c447d1c0cb00192a5e54b8e529a1f07bc2f7859f1a1d3e867048f8f08a93e7e01983971bd13e5e465891111ba3e5c43845739ca622d40fb82610ae6392a7cecc271ea722ec7a9892a84bb22f4496825d11213df67be828c9f3722ec44781f704813e6602e8f389f2f0b8c65b4f959256247446788e1122a394c1718f93952e29f2779cef311a13e46490859f124d3df63c9851b12de3df2655c1f719551e4e3c981f51e22032c7c780c304923a2c7c8829303a200341668f389f230a1c4a980329f1f0ad400647938d821e4a79bc92d1e6e249a733ce6710f939fe73f88889f1b3dec1ed47938f260a327c5c05f00193e2618c8f849f0f134426986669ed73dac5dc4f8585660bf23fdc7fb0ff21ecc41c868d119e238465689149a87247c30089168f2707d478881111efa11cc25786e10db2126c36f89fb1f021e4c0194b93864a0f6a3c9c1111ef609d40e886670f260adc33a4793815e00347c2867507b613941ff832508661a8410a8f87114a2cc43c988bd121a247c2ce8a5c8f272e4c3c988b304d6350a7c3c88d110e21fc4428e2910bd3e1633a83db154e14e41928bee8f272e4c3c94f83916e22cc45d8dc511713e06190836f07853df6788811108aa2c9c018828a9ea3197c0da4baf843e229a5d5cf51175e1b3442b89ed0d122eaa7bdc0491e993db64258e069ecf2e4c3594baf975e24b27b2c8bd0fe22242508c36f0ccd07d60fa8e8b00663db47b28f6714213d9627f8f6494233db40fa8e8b00660a1c78886c1164e115423980c303a207540ee8275058228447988f7b1ef93dfe13588869efb22a445586cd113e215c3fb8f429ef73cc40058f5d1eee3dec2b34f778ac6199c1b782d69ebb1a741084a119eda3c4436081f5164e115423980c31d1600cc14381d103aa0774005827505823ddc7ae8f7b142222a27bdc2d11e7306d40124a118582284423982d706de199c3818497115624dc79c4f7984d621127bbcf6d03ea3a2c01985051ec93db60fa8e8b006607544fd8f6d09fe052a7bac8951146096c0f785ef0b3e2d227b9c3ef05f93dc64948f6f91a2247c48b88e3169a24927b6cf67005a3db419280071e223d341ed4f6d805a002c00382d7004203347884f6b982633aa7adcb931eb624327b4c6b3116609844434f678a123d527b2c1d91ec706240a54f61850e3d7e14480329ebb3c6c455889f0d9a215c3fb851317263d6e48f859d12493d665e886889e7724b479d8e209eaf328c61388ba9eab07740ea85929ea709744474ccf925a243c48c88bf1242249c0f785ef04b6333a508ca1112553d463f987f9137e20e4366868912553d3e65188bf116622d40b688b89e9b03ac0664f4b9272233c470840111fd07d60fa8f49806200bc1454965921a25944924a2383ee288a4b2c965123d1ff63fe8b3c9e8f2224440888b171621fa193c4ef0a6107d601881f51a72092419384ff0aa23ca2193c1f500160c9c2b182d706d6254c7404f458fee2a547a08f439e363cfa7a0c90711b2)) (q (ReplayFast.packedGroup 6 0xc860b4842b07b6017c0328de1064204343488fa7205940c660588a4a05f328c45e50278d320852807d00f02d2157429b9026a05b3fcc7888b27205700bc7bd502790f622545d688aaa01f05a451cc51b147140061ea86a1042928e633a882d8d32084229bc16903ea19dc800882d0aa6156c6688ff30cea0f6c29b8a38a00305a47c3c6ed0d7d20b60fa8169201e20b433b8cd105ae3f6c010845b096212bc7f98bb100660f6c553862f14731a6c372482da01e07d40b4902b204e0b0441688bd121a3e1c48b482d82d207d4807882c939324143f88888905b0c94815902705820f6c027882d1166399c45a88b910fa36e4135821b147120b64e48913120a20b444449c9a00224244e4888ca00321ec44f84e70b5e4002815c6770de6361c814c6e5096212bc3128032a04f159c19286771f9e40961ed8ab31f15403e0b486771f1d3eb631780329f3b16bc5944f8791222726273815713921fc2416c21b105939b6736876a9e0f1ad412d8a6110f9373e12d826b10f92e0e7d686b50d622ce42cf876b117105a636081688347328c45f416b986a14ca0b4c16b02d22e0c7c381a30abe154445382c11b9e3e7480b88a10582373c7ce88ab114618047838b9b0d0e3f8641889bf1f6b2bb444a4dcf9156373c7a588a70d0e20c44df88a1114618043648fb51139373e45388ab0d063f8481189331142228c49b8dce9fc322ac3418adb17a21a1c41c87b11f2e22846e7c687106220e44bb8a7d0c02403c44b84731b9d33ae45b891f11f633ac43849bd8c0226f45154adb9fc22b6c20588c0a04710b46f0502181c20a8a0d1cb8302d6068a80fc9b106293e766998f7b1e21068e21f88ab1d92068c25e901684bb167c32241a39f3a09747f49007106620e44ea8821034540461af8314a00f22e45d6888c8347167c5b28acf0be2191432180e706be068a7f4c8b7175a222a025c04b00193a36746888c9f6b11fc44c4f87970600bc5938cb29e573cac4954f3994f622c2760d0070d912e0e79c81690a3636340b58b831f0e3e047604f3982d2146c6c682d502d62e0c8088f810aa2404465987032036194c79c8fb508ad3b06760870320353e1e6c68ec11b1a162c2c98033001a3fa40e6818107b63e1c5e680c108ad40761148722a0373c3c2c94fb795da3edc4585011893a115c29d81070c9e3fde32884de970705ac0b490110aaa2e0c16a83c51fed40665d6887a9fef3b247ce8831137e405c7fb84731fe1405e65188949e7314ec05e858d1e714046808856aa02b01841ed501380c23b727fbc7011fee10b426c501185a605a26c6c34d1b193fde380845709be03a47fb500f9382246447288d305c633b2806cb6b0fbd3fc65dd88aa9ee30d3424c845482d71b040b54e0f848a08fc07e80b89aa707bc707883c82fb091412081c302f905ae0fa816b096205a47b88e37005a146c6a9845706d6031c29d800d0b1a3ca27b8c4b1005e3996593845482d705a428d81f505aa0b4c0b5849b08ae3dec6998e6512aa3fc47a8c0330182400c0124e65893611547a88ffd0cfa3dc480288bb123a233c48a88e112462e2c2cf8e64a013229c802c897114a22844518b4d11313d4624d86f71ea2185c374416b82d20b4c0b5900d201d3fc68028032995b225c44e8899076232b20b5c16b12aa3e040b4851b0c2e164c80790091fe2115a804c6170b163f7c8048bcca01f3e3c0b4416b82d20b4c0b58f8f201b19f42b54f8f8a3619d20b5c16905a6005c7888f7b07b6146c0fa816b095612bc21e8f810cea1b4c36d807d0cce3e3c5e681f100653e3e0748217033308cc051416b8aa23c4428d8455164e3d44018816b1f1e06645e6500b912e298c4504cad912e32b44505009a00600ca7efc0c100192b2656484549f1f2c9c018801f018206540a58f8e9ea32c9c7ef84af0dd114f601981c1979200320b4c6c10a7a05a424e8fdb08ae0c9419081c082d305a47a885649fd33df41a3858b0b2606047fc4f7d8b22075c2cb4f519fd214f47a8849902d215b419282d100661404315858b0b2606047fc83da9ea305a429e8f7d1ea23f6a7bec49b1fb6115c192832109b6041c7be5007914217dc45250058c5e3fbe2c5800c8c7311541a683db1efa3fbc0168638a00718bc0c085929f53031c0064f098b5e392a732c9771ed938de33e8f088a7b3fa40b4856d0aca0c9418c82d103ea0b047d48e651c6e14041ed867500be019429e8ff49c6f38dc12e4e658a022e0c6d284b10dae36d42c981d3006538de6518f531166399c43e8e650a32088c71b4fa99fd2115c0b4856d0aca0c9416883db1fde01247d4800ca003144c7b4c9451c9525967ad868710661fd44ea89650a263da27ffc7090dc93ff63758fdf08a93fee24b83f49fef1c0426f8107026505b60b688a49fd305a42b683251f9f3f747e74fdf87322c9a7a8c7011fbd2e7e13082448b1f0fec023c0470019162e284818b0b2514ee05e80c71fe905a65cf853b1ea2156418c832502d2163c659858b07b63fa47dac4ad1f693fa622b80eb1cc60fdc7da458f82d214ec7a88559064a2e7c1688ff707b505a629d8ec30a763d442ac832503ea0b441ed8ff3069a3fec284858f1fd200cc0b4802503e2077a7fbc2c11fde12747fb8ca3117622cc73388b512661a244bd89b29ff7164c0c58ff9030200ca7fccfe70049) (ReplayFast.packedGroup 6 0x1d4c3f786c90d9a28640e58e7f0c02247c46588fb168630941eb83df0836013c438808f0022293c0808c331292131438882710d693e261eb83df00c610f251cc601147229ea7c0c27f0e5105ae080866b079a05aa248c0cb049d0a660a48e091b96149a14bc011045a24443438831137e20e43d8871d1066275409282970532357c3ed846d06c6404214cc6cb0d9209f414c84911e771cdc3b28c1a852f1ad435881ab052e1b2c4f48fc29e67372c33a434986920032796c34900653b564998c27106227b44df8ed49e3b093c12881d503253b563658e7f1daa394c0d289169dab069448f4ed1819200ca739c03301921172551c91512162a8c4474db18c4a1ba2675c27b1155066600b8198975719ec7394ba382fe0932508c4e714551a5e30b89428d23232c20688fa8c733e8c1274637918e1a4447b41f58da619d20a4c14903ea2eaa1c8c42b16b50ade1cf863683eb05241c881f5056d0b366298ba711150ade15b82cf059626242b341f587222e8c0fa8149056a0e4415b853f14220b342ab855d058218e421984190d361a5c8148ceb1e6518e61c88149056a0adc29f8a11059a155c2ae847305823e347998f1b113e2eec45488570c721fdc6f08f3e97471be435d42cd82920ad422d80c3059a009415b8391196636c450881f51c362e8a6d8c4af02d200ca5d1c4b9163a2e8a508c149056a0adc24e849900663df41c88a110aba10ac7e74a1182920ad424e849900660e4422d80c30dfe2844166802503e206d21c8c39102922eae15a845496b73b4426d43918d820e42310c67d1da90e461c88149056e0b3c1658e490ad10e460a482cf1e76052416582c102922d6c15a8cb3056e14fc22d800917620b3c00f82b30ad23c745d58703072200c43108f8109723cb46d84bab88e62eaa799c8bf125a096c7994b5b8d822d6a5e6c9c10c0222825adc149059e3cec0a482b5056e2f3465984af00660acc0fa862516b619f42a781d313b60ad422d80c3059a3d166528024979b05245e682cf1e770b2c2b64d8d91462a1c4524bcd82920ad4659845b179a197c06182cd004a06d40bf803309321c0a1c8c03303e60e42508c1cd14212f360a482b508b632cc06181f5179a0b340124bcd979a07c450881b4979b00cc5d1c391035e09321c8c391073e199a5adc2cf059615a2508c17f03ae28440124a3990ae13bc54a8a2a8a7f32cc6c68f7d0065070633b86e682d319dc3798b34829314fc0e08169147207d436081491fae3e820a4cc4b1bd232cc0a484af1e750526625845b018632cc1608bcd1f922d6c126818303120524012803307360e7c254849918fa3d141688ba29e8b0b540124bcd989632cc23982c10aba158c2ab861f049a062401984a9115222844558f4510ae2c3636486011145146e2298b0c8383070428d8569179a05a40fa824d049e061c0618fd88a37146c7d28bcd02d207d47c4818f16b6052a7cfc4b1019635bc7cf4fa582d22f344b3818703ea0932799c90f124214dc4964bcd979a05a47d78c4b08b6030c0e08fa503ea3ccc2b44fd985a200927d7c1691f4a07d47eb4ec59f961b225e6c51b1f4a3ebc0b481f51fae312c22d8ec501862f327ebcec51fad3ebe0e08fae9faf115422b836b018600927d2cfa502d13f26625861e9f6f00cc7cbc0c904a507060e0853f82d207d45a9816903ea14fc7c4c61f0dab114c127461f9bd2003229fcf9902d10706360853f02d23e5c2ac8fdb19a232cc6f481c1001a0b5c0118c410932187c018836f0da9337e4a483cd19bd07062ac8cd11bd219f44a9861d09563e240e08eb49f2f14fc0b481f51e22032c0068f11018615b4799c2d11e6514fe0b4851b1e220b5406580c3004a19d429f800d0306052a7bbc26b16c93d3e80588989c03380448d4f35831e094a51ccf3520023cd41ed805f14723cde798800c94730f6c02f8de102d23cd451c81f51e6e33447ed845b1eee3d3c0064f778cf612a417f8d0d07f53d3e79a816914723d3c0fa83db1e6e3f6c6688fc90ace0b5c0118cb3097200c41cf8fb71eed3836465891110e238347cb4f77963a07cc7bb4fc987b6017c33b8675001a3ede0a4824c9e6f017c0328f369ec7342c4c44f4f9e6a10ac1ed805f00ca07d40b48a391e6e33447ed8cb309323cee0068e5f00653cde16880251d8a003236ac6d50ad93cd67ec8fd69e673b1401249bd925224b448b88e3123e234434384ef13793106282803302ca310229bca7f128a29a21c6c90b071a14da796c1cf0ccd3c7679d892a9d3717c44524c419ec600ca2c7c8c9080e236a29bc22913810c8630b8f1c82d31b04807853702d20c842c790170ab6334474d46919882241a2c7c32102d2403c29b858f0ac63f246688021004633e420c869708aa116c6598bb10972001c55380310c321a425d0c03117413a6e8008cf99fe60f6a675c6391f6e3f8c5dd86011e65163e807858f0acd2e8e79b8e9b1e5a3cd467c4691832216522c7c5370642403c7a7832507b6163c81646399152215c42e87f70e4233ac53f889e8b1f0b440b4832507b60194012805f06320c8480785370c721a4433d8ab30b1d1a460068ba318c50c860b4900f08560f6c190855b0d210c860b4842b07b6403c19085630d2333447f94321a01e159c29b900f06421a447d3d01911291a4648788bf125a24644938f9d1125)))) (q (q (q (ReplayFast.packedGroup 6 0x20cc418883b138211ac23489d5137e1fbc305860d1a0e0e32628c149011e0e042b4464f811e15a400d83bd0c9e22821dec5c5068e0ef416883748c9f006c239864f0b8e115c4978dbd0ff220e462886869b7b139c1ad83de8c9f40747108149011e15a400d84730c9e36f4718827b112938c611489ed0d9617b47188ca3205e069443e4e3188e6385e22b8e030bce0f7c29d8f4c9b7b006c2c082750b4d160600d86cb0bda11cc704858112cd193e21484571ba22d6c7b88e030caa193c0748107029204cc2c58d5b87b2355602d800c86f70dec2974bf399ca2fca637c1cd0b29169e127824d0186169a0b8cc6f0d9606f40e381709a0f16ec71847dd8a0e1f7260ac483090a2524388846b04de1ad255fc15f0c1a389254fc2751faa09341278187125e085a3b8c3670a25169e0c380248b03061c63189610019132e41e8721106627541378e170d690f964ea87f50b72356c730438d803a1c443e28949076a0e1e6c484cc870310a41eb435b85822a7c0a4433b8e220ed423581290995006e00d88a285d310a46de42ad8d7e1954360401b8036228209dc3831aa9006e09d808f0ad2006c19d41418d92215440489d510ae1fdc55f8df314fe29a44c38363034e039c1c08c151aa9006e78d830504521804101843f0d123c644e08833107220c44bb89bf14fa394c0828387101205740af86011a0e1cdc3b887a715da0ab43cf8141003605ec2d342ad870e0f9415682e882831edc3b88140867718040478f1b087e0e341148689106620e4418880912ee26fc53e8f171ca60e1c13a8d071f9a1edc12681770b020d6c155833a9b7b3c7c1eb413b811e3c6c09d8dbd120e3c0c4454dbd811e04ec78d8dbd11122414781ca6b15053b5608380e9026536f6300813b011e15a461584730d7e115c32a814904030f5c1ef8431195d05061008003067615e42c085a902810aa62d287f513aa153479f8df3164229a41b180e7040a0aa43ef413b887e023c09d4bb5901236f44c34a759112241438bc26b14d104ee6138831137e20e44bb8833101227543fa8ed51e36227c5da827b114622844548f3f1c5a37cc36385a514ea29f45908a69054a0d8c0d3813b130e15ec1c3871702f539ee034809082d722d430088b6811f023c2b98ca102d5179e02f83de82d73b240b585e7124e07bc4958919124217bc047889317e220e44108a6b0c8905ae0478573194205aa6bac91b11f6305c321416b914e05ac047857316331b0414189dc82d7179c0b58fcb1fc2309a0b5c08f0ae605ac4ee8283011e05ac4ee80c30bce17244538c27106226fc4ad893f84ea093a2f3c5d3011f22ac04788a6892b10c449f423987fe24fc41b408f892a179c047857304722b8c1418d308fcb13c429742399152225411c86870d120ffc49f8bd084733f2c4198839106227544048821137e3b144ad88a3114a22847de84ef16ca0df411c44958bce023c7d3431d87fa0c741fc43f193aa2c64725435d999a115a141c06507bd049639e87c50249023e04785c107e1099613081f7047d0496188831306ba0eda047c08f115503ce0928774811f03cc2f3855f0ae6023a11cc26304ca08e41ad8bf2811f229c04786870d122f446ba8936811f10fc4198839106225dc4df88951142228c30084ef14fa29d47298897145a1b2478b82e105ba0a0c44c873d186a1f940ff849519e2103401e8043011e3c0a2b9c51f029103ce2f3855f087e15cc49588bf034624b444984bd044603ca2b9c8a90ae6245448e888f117609ec65182611f2a394c24b885508ae1e1c0578f9a8ae7309c419883113da27544df889510f6228c13d85728bcf05ac2f38df79a62030c5c08250937b162412845e79d92179a4adcfcb0d95179e6fb816b0a3e15ac4ad85e700420db46f48b0292b722ac4de895a9bef05ac2e085d716c236cc239859b114e24cc3448bb5106624b4386889296c3030c22b449189fe13f42488f61095e3e624a9cb6114c10d261a4895298bf12bc73d4bcd91a20b8c471416b8d8205aa5dac933179a228a0b5c3f102d6317c495892d1f02224c52784fd09fe00345da88331bee1a225dac919124213bc7c88809176a0ccc6f44f819242249c73f89d51eed39fe4198bf098bf317c52789411b950d0e22b845501860d0c0124dbd8666115262fc16b137a30ce52784918922372a4dec9bd1f752c0e1ef8dbd07ad293e0a48526937b09d476a416b82d60fc60a48ae2853338641fe4297869a18642c8416b91560a64239855f02920fc44de8a4f08e630b40b589171192236c7c484730d0e20c44df86cd10761d4c21f84bd20460f7c437804f045a004462f8297012526f61f8829908e6157c4de8a4f922a233c48e88e10c022c0c51649bd829211cc61689bd0d0e05ac41988311192244444488db13aa26fc36486cd0396293c7c088f8949f11cc3438831137e1b34111883b0ea610fc25e83d707be10b4027886f0022293c62f8296985b0ffc1eb416b8d0e20e44188977137e1f2436486cd1432180446588dd05b60b8c545816b14c50fc614c84730abe052424b84a9095a30b41eb83df07e2017c7994c2d914e30b448b88c91222222447c8033044610340db868d138220cc41889d5137e1ca4366810107ae0f7c20d804f011e21ba616c50d186630b43484c338d0e20cc41c8831107627b44ea87b1137e) (ReplayFast.packedGroup 6 0x87c12a8c610f3e360c66f451180362aac677893d1d0a0c1470b847300362aac67783211e3618f421f8833107220ec3fa89d512ee1fbc288880b10c53a1670b847300362aac67783211e3610fc7a5868710661fd44ea85111f1205241ad859b1c63381c4594e1780362aac67783211c2e24f63438689184e24f44234e179e3620cc3fa8809113e1154199845706b60f7c7bd81110dd217b44c388a299df12ac33f8dbd18be361c3128033053312ac08a8111053211724fac687108e3d2c24a8c2690c7218c48288b311ee241c4368e070b5a0dea431c8631752244447d89f510e1218e45a88b110c627d664f837a8a2325bc78d89f5060a309c499883310621df43e48511116623dc46c8931110e311c12a8a6516e611a40fb8209029a1c9c3cf8c8d14dd14463be87f51e7e33bc703825b0b4a1444592888a99df21f415488b693eb25bc7a58687106620e4418883d13da1b743be89770f921c84357836713ea385c48288b311ee23644438907043e31845b98cef0b5a1c4430186051291385e2d285bb1222222c45b88fb11ba298c5328ce105b638c2555ce170caa052455583de9ce308d41084e1780361bbc32a81490642309c41989d51c2e394645e88911c4b095410f81f712f1385e5e7851b9c0e146a14cc67f063a0a62564cf6512190c861908b7b1592030c00d85c712ce255422d84b11f3e0d3c0198c2b850e3b32564c3210b86166c7648c271066275436fc6df1c0e22a236fc8b3116a139c61546dd90662754703883313aa146e4a7887c8713385c22b43218a36006c71286dd0962126c25781490ad200cc3e9853f001a0e2472883208713185c56483890dc91b7600d8e25192e185c37186e90ce63d5436e8593069e1b7a712ce250ad138c60a883cd0e15389600d86f70292389425784b10fa614fc01983bd001a38c40128e51818201741ec80ef086204da718c181194938961de851b0292006c30b8e0308ae14ec70bcf7b07bd146e00d851b12ce3e7c29f84b10fa60032643cc87095e0f0a64bc02100460c82643c6170dc61ba433986dd052e321a29fc507069e14fa564c617004619cc56482970b26400c1a786df192e00ca28dc01b0c2e061c2c98595069a3d84339851b1b0d2e4e5c980249b7b12ac5754321864236f40124c9789621ba236fc6df192e115a38cc71911a137d6039800c9b7b19cc1a38e9e992f14ec124828a9823018471f41bb92ee20842fd8e25037619125dbcff307bd2e0665783da96bf32bc7884a49830e37d24a2c43107ad193e10f8888811f030c5c0864e8037023c00d856492571f544b342ad8196251200dc2ad003510463338c970b290ba65bc8b5e8037023c2b48305003624b41748473121e2464273892b0c7a36f471082290fd620cc41c87f50efa25dc1ad8c9f0702240c1bd8879092a10c4449826b02ae3044106437b88221c6c095846908d6133438887c3076a0dfc1bd480b88623782329c6051ce10ba61568dbd1092006c496808f121e24ac17488bf04b6381c2cd8bb70ca63154449465388aa0d1c22b81491c2e194c2c683df036a24ba3fdc00103fa04f470742e9811e006c487891909ce36f4424880b125a24ac11b8e51176e2484718894f0d66224c13680e705d2195432b85e908ae11540648333130e15fc3028211042e08640318689026620cc26f87f5120637cc23487fa85d3023c00d8e311b7a21244968bb70d66039c136894f1126248411b880b121e2464273892b029211541eb82e906660ffc48189870afe29242348d138c0a1fee09e8e7085d3023c00d890f1232139c495843f097a408c17487df10f2234c6898c2d06c60d7c11587fb1b9939467048e03001a063c5a982510222030c71acb7b0fa536f600d8dbd125538c6496892b176e1ac44248dbd93da3882696c1cd0ccd32760ea824e98a307dc3984bf384aa087c14e4b91915e07dc4404acb916207dc4424a9f918211fc46241419196180436481411f2516065a98581001a2dec1a78d2c84c7098c5f9494580b63be2131c5bb04c61aca3e9c509052e00cc30d858a8ed722c456588848e83141c1a787d48e331dac456464f9d0a00922c0cb53001a141c775401b8036229a1c6c94d058d0cee64f89451a0d006e047856900360cec1c6859b0b862dec4868b93110e088c261c7190d110e3600d8e1d011e0cec482801b0ade18f44868c5111ee0e3444382230d1220cc418883d13aa1df44df872116e6130c4e08a190d9a183413f8949129e09ac53087410fa211a42de815303d226bc10687d31ca1130e047833b071a221c1118689107a1c8441889bf106627546288ca3116623dc4868581129e298413e84c308d2389c60a438d811e0cec00d8c51029215a424a8b910d0e20f43908831137e21b411688f7121a0ef464e88b30b4e09d42c086cc8677006c70e808f0ad2006c1de863d0c9e0e342cd86550cae2dec54f8b930676245c71d88888677023c2b48b9309ce0cec613897b06b530ae541887c97270a0c0328b92953f10a42718a1381da0f6a1c6c8a1003631440a4864f011e15a41de863d06770c141c68c27126630ac41988311076182c30689bf0fde1b3413f89490e661f04454877d13aa1fd41f28c9f0e220cec13788850d6a055c072820c871b0c1424a8e21106226fc3668275153e169c50988b110c638d4115871b0822)) (q (ReplayFast.packedGroup 6 0x287a5cfc1f7173d3af620a8ffa9d3f04647e24e9788023af2749c67d1d25273e33d89ce978f14245e3413b86ae04ea56dc68515b53a161cd8f729b7700c474b45d589f2175215ac2b51b7505863888727129205843854e8384f2048c6b54e718902048c26441618bf605842984e558bf636042984e0d8bf225226b0c47f16a9355e01c817c994b1b041b685e4976b2254703884f0e4240c2537c3cd14dd1ff617288988caf10e411786aa88b30cbc1988d27073a3d24375435b976a0d4a110c1090265050611088788153116405486bf0d360f6c22b83d701d605244ab902c81532284454865708b20d6c2b9864b0152158465281411aae1ff44528fb911451ff6446888510fe3d1c3fe888a9aaf11641ad8ca519bf19dc5144ccf84422182652c45906b615cc32b864b202d0d6e454889f0152195c22c8ccf085e139c65285af1fca225443d8e0704b621243fb835b07ba013c10d8d60994b22e44468ca51651333e0548566994b166c54fc14907ad050622c8677028128be49285f7125924e666f88988caf116432b8573105b084435083d68caf11640548567105a19dc32b8f5d03821b8c7a48e548caf19dc5598657059624e232bc677156610bc1ee805f0cad20b6054882d199e05b644f816d1151287e7e585ef124120b6054856708b2287c1658941001a20b45594a1f815211642b3842f105a0f7402f89859566195e5ce800c8c9710ac1eb4391943e14ba14cc36907890506677869b0382329457582991cb22612054c14108b228ec45588a90282116451d85630722192c2b18895002e328c054889910c2227423f8f6a8153018c11784330151192e33d841919dd05060a086550292116434d83d682832284454864b115611642b1855d0c96195c44f8f1b087e28bc0a08a9f116e237447d847f1006328c4cc88dd08fe100417188711c1a34fc16287f31086327c1318ce5140a1c9c42b87cd152a0fb455f806d0e652a7e21f84590ac6195c2ae889f1e3628bc0a085a50c0228f46ab4141953e05026abc8af145625dc42c8f38945f3b6c16c88a30b4a18045178d138582311232bc459085613641eb86570291211e00480768723115c2158391108e0f6a677c3f51c321152325c4590de619dc0e086e30c9605243ce4cdf952a28ac44b4ca58cfe2bac3738eab1ca9321e7018fa908ad293e1cc835288b311641548a4f08ae15ac65286c1190e2772652c4570ae6080264bc02106a5321e0758216986723ec0958870976b13f433a4bb3851e1b023b8c3630ee12d3e44384e7111118d6017802d0c692d3645a88b9115a22bc5a688b688b3116452782a9169d2e4e74a8454969f33cc2b54459969e0aa422c8bb30c6a00b45c98a4e9767293c0178b938ae60e2222cca4f0ae613ec5a783890a4e34c42c180bd08b12d862c58f5100192d3e00d82a9149e15cc3848aab8f3a1ba253fc4ef17651f561a687d4949f0aa42b24a418cfe1b9c0ee82991d5600ca417c6350dd51ed64ea88090d662ce42bc85ef1c0e22e2248c67f1d050aa645382a90f6a124400d849b095612c4257855f0ae620bc5208a4f0bae0f5c1ef80610879290600d8673166a00ca417c01b0caa1b646194491855212443da4639851218e2248c82f0922293a417cb610bad1246248801a8f6b006c765801b0f6a0aa42af8573105d27d627d86170b82325c643901a905f22a424d84ab1f1220ba49cc941001920be49c8687106627544998f070dba3f94357897910f51ed6154857300361ed46c38673105e1ba432585269257041c0194847820e3dea417c2a90ae6006c3da8d870ce6195429347b5855215cc3cec45707be04447bd45819d6a18941438f9f0b011e463fa89d510121ed2361c34d1255144619f8f448a17170c3ce438d96f60a5a1bdc67f169d0aa615488a68643088c41442a98a16006c154849b1ba215a2154c01b0a160aa467783211e3615a41c6837b113d0e36520884686f71a1c41987f506b6344a174c5d90d850aa600d85110936006c28884730ad2309c41887c910660c142858cef0d7e0c8421f82a9071a2432154c3210036142c35f856919de309c41988310f920c14288847305d220ec3f7883912ee275478d863d087e29d415488f7110e253c2cd85ad02920dec4a2886c8553309c41887c9106627541548b208a23142c35f8bb50a21142e288832119be142c41745a98b521e423dacb2114fe29a42d28df306c6039c0d3824d0e4e05dc3da857b1aae15fa285c01b0da61b6425584b1095e19540a4865d0dee19d428582bd00663e241ba8b9302fe3292417c01b19be12ac23986ef0caa052437b8321087e27d441988310f9215a4182889f071b0ba455588a9055327543fa8f1b1e7e29a41b180e7071a0aa4417438d93aa29a43fa8df3034e3cfc154872b11021e8c1c642e992661fd478d89071222247c44588fb11ba3cfc64f8e3b02ae100c4a685b905d1385e004835299bf15a466f86550292344e24a8e7099bf006c28886ef176b0c844518237113e2aac45484550666309c419880913aa1fd478d8f3f14ea29a42d28df3176a0d8c073857f034e344a555cc2710662754555890d14c2221a555c9d5164222a2288caab0d7e144249ec02f0062188c14586e88a23006c288849b1556115c6e8845519a20f7c7bd8111020e3fdc37445118a2222a2431c77d03ee) (ReplayFast.packedGroup 6 0x29be2f78a1494831c9c0a88a6e9337227444b899b113124e613a8b56905b227444b887b113e0ec42d78d211c8d116622c867705221bd437986ed133221ec4548b051986229451488a31eee212c4108f2488b320b433b845908323f0a22cc2910dda22a422c893893572e0422b4459885e20b405482910de61bd433b801508b2397422a493993560a4437a86f30cee28a445288a1172a228c27785ef112a096c49c49ab85221bd437989aa905b0a4437986ed0dea19dc255882d1152266444e8a4110f6330c582c8a5112a22847ce889e948310cc45088971132266c514882319f1266e4528fbd1586228a416c67705221bd437686f308e612ac4168a2911522294520899b112a10bc450889f09ce381c42487f71469290645285af113d266e44e889510c204ac44b8899076210244cd49ab914a227c2d788951c0e2274420c84b112e20845fd482d85221bb437988a9114a3dd445044119fca21243bf8ded10f50a4633b882d08223e446158f6b10820a4437148418c5a3d82208c82d0cee2c1433b884108221afc43d88a9105a09d452089ab114a227c2d78bb49483290421986a30ace2b8e2b983d694831afc43d88a91fca08c435285670ae60f7c571804f0b362e547214841948220b433b88411609290661f84ab14822baa582c6e70dca362c2588fac908320b433b8ab30d7e1044582842f0d4602a437083d707b621047c54b059e9220b433b8301145220b45828c5f9fb61e72582c677156612c4370828b03aa285c55bccd1156e165250bc7dd0bce0032208ce01105a28ec24d824713ea19dc30b86e504ea317c35f8a1703aa0744208859b16f62adc14183d7086622a4450889f160a32567038894960b212464a87f7154a217a55bccd11bc61662416c677105a12bc75586e2905b20b401984b11d0e070250bc67713061b94258828a905b2c1433b8a17048e2cd43128ab703a23c642ae882d08663c12416cb05142e091c33b8b350c4a2adc0e88f19105a19d264acb95109e1c8444a8c9511392a462cd8792905b1574732882d1522325e1ef8ff300ce0af464b49c9939222d2732cde302912c16325849b1cc9285e33b8a170dc61b946de8287160a10cc823c3db205a0f5a582c6770cea0a1c82386bf0cee372c582842f1e0a1a8a582cdcb09ca11cc44f8b05114a25fc45185ef10de38a446450478d7e19dc33a84e5152226ac5829045914a228c821c5ef1141285e33b8a170d7e10cc1ed806100b628fc35186751b9617842b381491605285e33b8a170ce92cf61358206942f17b40ee81d7142e1afc33b86e7095637f400a8dcb0bc22cf42178a9f1f752cf6272824d1609285e33b8a170cea19dc54889ab09ca1afc37384ab160b225445488a504b62e5449cc8a30b3e24e443788f903de04ac58249399146227449c881f167a225a820c4af140126ae2b089aaa07f17840a449df895e277a5d2c405174940f617e81da8e7f19e439f503b8df61a8a81ccfe10572076a81bc6a509a61aa2315c62b0b3140d646889011c5221da5e4c00b00660bf43198bc8a06708bc21d41458a0a00cc7b08633028940be1438620a05318cc00682f1172d40761438e92a037178c58f4a5594aa00ca560cac10d9140662cd8c58a0230e6c1cf8544a01f1ad42d78f7ea003134426a86a29ff70bec5d54ff7830e171c2c94c6b98d6243a7f1c18304a1263e0ed89fb131e151a7d3ce9b1f4d3ede22a84570192076c15c800c98e731cc48141458a8e05940a28fb683b7152c0ed85449fc30e641ca85449fbb151c1ce854a932f08bc4cb4fd9821613827ebc4ef0af52e8e5d18024868738240c4817f068600327e7cd89053d3f36455816d114129267ad8a4912113cd6017897505123cd431a4c9d993a09427e4c5a511153f1658688a09f8739ec1fc4f8187ea0fe470c8f809f770cbc196836f078d39ee6868456986739ec1fe4c1791f630cc60b84cc93fb23dc484890710da231c09583b113f93ea67e58ec510ae216454a882114123ea44884faf91f6246c4658e2910e12a5e54b8a7c9f53244c2ce8a889f4f21ec4518ef511493e9644f88a30b3a22924fec4cd13fa2d527c0cd0d08b900a601486b49c0319dc7c04b4998663802524c905121a241c0f785ef1691023e0478a490019023e36085cf011d3e7e00f89909f2b00940618f1c9f27149c0a485229f2330ac6c58f3500653e361d88dc30c8d1f9617287e4974b0b8c5d24cc18aba33027c0c1690de6317c7b9c0331ed712c47b2c2890dcd3d7623584691b852c163228b0505453d462da83af08d2190c2f186b89e9b1c841504127824e132268ecd1d15492b0e2f783b115862e2a0f3c1e70c893d1e0198f4585123cd279fcf611e6a35be0198c2b9856032c6b74f3581923cd4739c02d096218e41a78e72985718bc0c68c2b0a0e0d3c2cc4f398d9a09d45a94cc189f63302647c12b191d3c7e48785c91241349621a8d249e3319a459b8662956f1bcc31286e486e30dc41e3499b899a2adc70347298b6605644cd46098c121ca2741c4031d0538a62078e28943f18f450f4e598cfe396278bc6270cee1bd4371849b0a021294372811913f631f401981d50b323d541b68e9885d7100c1754f059f9e0f5a047c08f00493c0e7ee83d69df314147244eeb8d023c12766c4ef1e2d39360fb8e4c9a6f08dc69b4a1f8a56))) (q (q (ReplayFast.packedGroup 6 0x512124c4ab203a25d463e8032842b27ec6da407d92da19f4587807c832f13e47f080a3964e149203ec07d049219f410980a308ae278422a833319a21e743738e930dd61bdc2f686311eb6065c495881d106608541ff829909b508563438a89124507665e8868a839f19f45f340a384263d2c03e82490cfa11541998cd11f12073c3ce86eb0bda187405141cf88aa334433e8ad907123294017802316ae0d4a0ccc93301f5065e7ad89d51012065c7b38b39130e38c20cbc925123e320448640a39eb6028c34388cf11fe248c49488bb111e0ec41308a14814720cc41c8809104235d42bc84e91212231c53c88f680fb0dd403e8551042901f61ba84b1095e18740cb80330426126c33e8bc9049201f417e8549039e29bc16b8dc106de199203ec0170012140c81c8b971fe6116c15983d9019a01f47c48233087a03a405141979d6a065c0cc8dc10291066633e84af09622f240cb800d0426126c12482911e09065e109849b06ea3b2c2588249001206647c48197123a242c4fc88bb05de223a0ccc1491e2217a406641978426126c7a583750d0e20cc4ea85030012187433e84af09622f241248f89032e1b945cc81d90a9e0ae47f9845b07b2033421e80e90331065e2818ecb0c3a12c433e865f0db2065c2a781d311523bfc0efce07116638ec43e419780120ae42a0845b03be033400f819686eb0dd432a82158cfa13e452182cf042919561ba8213093619f425784b10caa140c17e8eb50c6619742a489fb1ffd1976109849b04923c0c21e84af0caa140c33e84b11792003402d83df1b821b0232ac375096212bc124867d042a076c81c82b3176d0dd633e84af09622f2424d82490426392428184f91cca3c1400682919bde0f7a124c2490a02189c6158eb50d863d7c71b42498cfa0a4468f861d06ea40746c386e305120922288cf4b0d0e20cc4ea851111522fec7bf45118d6a22a2124c45508ae030c124851100650dd633e84b1095e2f241ba8eb5001a032c64e43759a3e0a4430e867d0a063a7c75a89db0cbe195432e837508a60ae412981d30a9d0dd60a48503057e116c1ba854101862dfc0124d1f8cfa2c3c1488cb5842615b230fcdef07ad0a4633e8291161e3f6c148867d095e12c462581451f0a076c281861e98fb11547048bb497f72c844514bb58cfa2ed2148c291203a19f422b84551c1203240198bb59fc214141a44a6f87be0f5c21e805b170127e648e890b0b4a24a21eac26b01f50a461eb8213093610f433e84af096205141ef805b0cfa2e02109c29112da084c1ea842f0c7240b41ed49c78fe2271c574482d971a225231cc42f07ad0f56109842f05223cc41ea8e0907ae0b2c00643d587aa0a447988677042610bc2ad84af096200cc81480cb1e220f5a109c291042612ac4ca8edb05f60be431c896d08aa0d4c22b80211cc518e614884ab1db60be47988f988427084c1eac96d0521084e1488677161e084a10ac4af096240f2109c2910cee085453783d51fb6084c1ea882d042a33441488677095e12c467c869f006618cc31c4215852208544fc83d51fb6084c1ea882d05223cc466884af09623e146f48bb4905b1a744164bb58cee3adc0ed421585223cc41ea82130cee1a7c8208f6b042a3e82537c6f30aae187431c8b2287ab0f5c1ea8213052219dc34f86a1208218e4319803309621e740e04639a0821b8c37284b105160764537898e87ab0f5431c83d69667017c68546398522407410986770d3e18e21eac21307aa0f5a352cc9d1d690f5625884af052219dc34f8215842a18cc75a4215966600ca109c2910cee2c3c10982910822364c33b8cd117f610cc1ea8455042a1a94416c6bf207d085620884730dda22945da821510592fee33b86a70d521bb481f42138522084c27c8d4097cf3a1c375499b85722e5a109c2910822084c4cd867708aa1e7419986e70dd61bb42f68f5b114a22a444f88a3190220347b6889488b30bf42a244118cee1bcc5f3421387ae0a4422c84af096219dc5e4899b1b261044141821317623ad400682910a0618cc33b8bfb0d3618840ec8c7d0572116a5fdc5032072116a5dad035121910462398bb50d7e10425dac6ed08230f7c02788a51eb62e5444f90351f5e10447038f7710f92e060068b578a0619d24cdc45913360f5c1488f3116ae26241098eb696af12c42578b57019632740194b5785223cc425886771d6a0a1c310800d0d36140c81c8cb507bd29be2a485031d0929761098d0a93370a447988e091d6e3ec231cd0411ee5116621983d685df13a452e42ad9a4e3eea148c2910dda22a422c82910de619dc4cd84ab08323b6c79a86391f86124417782ad13bf00cc00682871cbd18e622c899b09560a4437686f31e6a18e420c86f50cee3e044cc82ad1e66277a31cc67718562acc31c49df9eb62294450889d112e21ec45183b104d629ba4cdc9df1986266a509c84b10422c7c48949df85221bb422c86770de6266c4ef8a1294933dfc5244b058bde228a509cf5b0cea2294450842f113e228c2f78a13103a2a22509c7f51a3d1176257862d069a1b0c22e85071f45266e14884590cee1bd4379899b13bf2acc4ef8c2b0c7318e40198507095e18b43614135942604d24efc02f1ce5266e4cd88a08c7330ac31c800d0066032c4ef448187621fa440e8c1d099a133c53b84811eb9) (ReplayFast.packedGroup 6 0x1f742a7890b09ce20d41e1859b03c23db43fc8dcc83c3166c5bd8f6d01a61fe428a8159148102e61d184c50cca078410d82a28103084c255849b1e9612bc25886870066225c24d821309563d2c41c87b11066275405684b100fa0dd476585a70582020417088a90172185c154837b192a166c3e9800d00be226423982e315160c3c03483a3009a19942298c6e85c301f445040b980fa02b4109849b06ea12bc30b82a90a0e0d3c29f8eb50b322cdc0e686690da62e72040c5a7058202b4257849b06ea01f410982a91d9612ac7a58301096211cc1bd85e905de0204019856f087e06dc17088c1118a21fc4568a4b043e09540fb8833106227b436e8e83168627543be87870f921c64532820908d206a4646872f0e2a1dcc3ad819f01722e7a170c617087e1a1c41c87b1107a1c8441d87ef10661df44ea86dd036e0d7c61285cf115e22046728a65043e06a4630871112920e94170830e8b9f166c343883d0e4220e43d8883313aa0b8c18783a31e0e199435784c503c224cc151435f8d0e20e43d888330efa275446b88b1110a1dac7d58a65043e0d7c5b581a90fbd020648088d111c600cc45e889105c62a2c0db8a4b043e09540fb80fb10723a0c01b87b1061e0c441d2808100dd0bbe21f88c911b623e44448917116a0bbc2e78a4b0b3620cc418883b13da2d0c3e9877d0f0e1f243f7800d14ca0b6c612803503521c9c3aa87fb0e1517a629f87e30b36173c34388330dba1fd4730890c8b9f236c47c8889122e1b7452545a7815a12bc24d837500fa084c76584ab09623e246b78f4b0d0e0c043ee8e510dba166c1e1c7d3078600321fec1cd0cc90f0e30f83de86eb084c453849b0956084c1ba833f867e3e221bac375042612ac24d833f9e9601f419f4375842612ac24d8375087a0f5a1bac0ad00fa12ac25784b10426126c7a5837506f62edc1a38fad0d0e0c043ee83df1ca2016c03086dd004a166c7f6437b896212bc6b743758d7e02b415e849b095601f4109837506f610f4653882286f702b4109807d0956126c36b82bd06ea0d1c1a7837b194e33421bdc3df00b601844ab8ff486eb3d2c7f983df067f0b0434388390f6232b445242bd8db2169c2e786c0815b02b403e833f08aa386415e867f1d790af610988a7015a0cfc22a833313c201f410983c301520dd48118adb20121bdc32983bf07762c9c1a9828315560af401285ed1f3e3c6c0ec8833107220244bb837b0bd2261c1fe89108bd324144638a2b11b10dd61e180ad067e115422b83750dee194c1dd8b271556189449584dd085a33321bac0ad067e27841e18455066612f403e843f208e0ffc21685e9169a3dbc48d888b1db22fc47058d4f10660dd42da877d201917a65a68f6f0bd213bc343883306ea1df43da8e8d0b5616b410f900c8bd3193c2f443c3815a0cfc1e184570192115437b8653077e0eec1a98f2d050e36c2329c6f708ae3cf426f842d1da917a648988890b1e167c7bc433f867e169610988a686130b641848c328a230d0c00643fd91ba232c508890686f7245c47188d1145a247a19fc0ad00fa115422b8e1906f60cfc056845708aa1444593802f1fd6084c19f8511015a11546688b2707fa3b2c7a5807d055216947a48ffc8b4b19cc499868b106622a44ea88950a832b34703451184260ff47658f8900fa0aa419f865f1e960f7c0278e5112663f94345883313aa1df44b7851b0d5e17a219fc07d04260ff415480ad08ae1154061833f19a23e841a4c5d7068713fc291433f815a115c061807d04260ff4154854304260ff47658f89015a11541a184570192030c704823700fa0ccc019833f0692009409c819b1e9624cc3458833101227543fa8f1b113e22a428887710caa228c53485a5130e15fc073865287fb01f405684551c32115c1bd83c3842601f4804437b8cfe33bc1fe841b1a190d0e01880ad08aa2c9c0168389068635da0cac1231b8502b610988a7032a01f410982a906f63b2c255849b1e9602b432f902d1e220b5425884af0066126c25783c3095611cc352859b042e06dc2a086dd17ed1a9631286610cca1b4c0f8802501823cca2a0c9171202238c468891f117a224417184ef149620cc41c8831107a25dc67687210a8214ca32fc3df07ae10f402d8dcb0a491976343897b1cc117a6499889f04123f222a0c60310c50dee10988a7032a01f410982a90bd202b436d86d30ce6065424d84af184619842a085d6815b065424d82131d9612ac7a5837b058202b22f4c5e9189637a432e82cf19911976160819504263b2c255849b1e9602b605686868cab29d448845e9832a01f410982a9093612ac1bd854f87be0f5c21e80610a87175c294454181861a921bdc49b0956084c7c481951d9622a47a589330d1620cc4ea88a3113e1c5c43d4375906620e44ea897717050bbe4448261122d0a666f489de831300cc0c48f6104990a460308ed2839f2a9c5d98bb0832b01f410984ab201101f64b6807c828b19f4587407d8cfa2c3c0a2819500fa18741bd84ab18bd06560a2807d0c3a12ac33e901d12ea00cc17d83fd07ea106c73d414b921a2a0c4484145839e18cc0a2807d095619f422a845719a20e246eb810f1a16273417c800d0a86293c01181950295073e0a2807d0956073c124cfdb0711051603e8cb5095609243188e091a1619f422b8fb70192)) (q (ReplayFast.packedGroup 6 0x115c1a381d70506179c01280cd1da21e740068e37030903360168c2b0199075e0cb80ad83ae12ac04e807d065602b4405828307be3fcc1a38e5d0602009462d829900f90e96010801f105617ac1a78fee815b075c056821307be013c4538fe5126639441ea887a8533084c14c435b9fca24cc43d88951be222a2195c96d0139075e1bd809c815b12ac04e807d04260f5c1ef8431015a3fcc4b68ca703ad0af645388951c4a21ea056c2bd0d7d027603e80ad093610a422b8cf313c211542f0832b164e052401783b9072a136c19780e9026602741ed432b815a0c961c0807c815b05fc10988a700fa02b416982c104262ebc18bc89f114a371445140ad815a065e03e894506b905fe1098ec8824305fc6bb40ad842602b4453404d97820132056c07d015a0b4c25589c507be24ec2188317064a04847f98197066622845e888a511521a3c45184ef0b3e0f0a090c0ad062e0514192807d05a6179c25884af00660a1c36a88a3115222941438189049a00340bb8bf905b20484450432580fa0b4c58c4317815a01f416983df138a10c4657845b06660c5c0cb835b1ca20c9419583a50b3e3ab427783c38f6a20ca1adc0ad1d6a01f416983df138a10c46578980832f19f42aa8196862f02b403e82d307be27142188caf08b612bc35f86d3062e0d6a1d2c88b1c4a22da195c88d1c4a22e2192c8891c4a22d218bc5dd0d81075e72e832a815b02b42d241cf83ae1b8412640c78cfa342c52940ad896212bc01980c7128202b406381cf05e340b410b41cf839e3d6c10984ab00fa031c4058837015a0f7c7f9833304021a1c4198809114a228453f88a2839f02b403e86bf1e061b4c17882cb1e220c9418b800d14ae073a178c21300fa031c35f86d3015a12ac1ef8ff310163974178832b85320c0615c8bbe85e3342c33a42e18602245a15fc2f1057d031e05684ab00fa084c0638ebf106e0b84160832b12ca0dd62728e491e350cae0ec88330fea227c535851309ca392459542e1842612ac03e8ebf106e002425783df1fe60d4c1b686c11eb639440ec81df906627540ef40c7815a12ac03e8213018e0b04165902d1e22003471f8bb1106e0a3c77c86c11e362592063c4af00fa031c1e380ad04260f5c1ef84311fe6325c1a982b91c920a662b280150655031e01082d1160502b625884af006612c42578287018e02b40c4824d02fe3e52056c213095601f440580ad050e10fc16885e7040220dc34388331e360926454889f0f22228a100cd0b1c91016e02d843107b1031e143807d018e093c0618ba2818f0084168824f01962c0a056c6c104260a3c76480ac8173227450e8860815b12c4257807d015a02e41a9829881730b441b6820108b502b600482cb160502a6698852280fb084c03e88a681033fdc4b3407d849202b404080b91c06115c03e82e101520dd45c980c70b9a14421bac07d01020b8405480ad049213ec22a83750b06148a1bac0b90102115417084571ef60f6c1ff824913c202b44aa83471c0622a4343883313aa13ec5b0859b1929092605680b90102380c22b807d049200b45c980c7001a06160c285091e510c064898889116a3c24482424981020b8412440b9815a02e430b807d04260aa419f808106020d7e701845508ae0d1c05e8b7b0a750c0605c83010102092219fc4fb1a550c0605680810c2e259c1ba8ff70ce63d8437542e1815a07d661583751e8d02e61708301017202b4040807d03ea00bc1af41f5815a020403e80a90cfe2acc0fa821300661c2472c41f5990e07d205cc0b904260cfa1bac62d069a263422e435f9c06115c17f810f137102e6180835f010202b403e82130e120dd431683a5017219fc3738e03022a0bfc4e640b981020c041af8213015a0dd42f6856f087e3d2c3438833107227543be8787104202e446688d1118a21fc4568ce9102e09545328ce503ee1d543b784570ff602bc0be40b984263d2c03e8081060202b41ba88a10d0e20e44bb883313aa0e9407885ed01520f0c05c8e070b36380c22b80c7001a0d0c44f8a11191502e63438839104220cc4ea88b1115e22e443e80b91ea211f45b98f8c87870c041af88a8874b0b8405683750c5a00ca1bac30106be084c38482e101021ba4743828a86bf01f404080a9015a115c0fa80bd12b10c06056808112ce0bbc17082130e1202b4180862d1e8d0c06056808112ce0bbc10988150dd219cc14486c300650bbe2e886c085c3084c056862f010200b4615807d01520b840fa8f4b0e121b8c37486731eaa166c17786871066275464a42ef80fa02b40168081185602a40fa88a885c301f404080ad185602a4317802d042636f438481f58712303c7ed41e18b3616520b0c1771c1d02e6343883b0fde20c43e4883912ee20cc4ea88b1115e22e443e8c2505c62a2c6768a6305b632ec1d885f90cd60f342668cdd01ea0582040c213015a12bc24d83750c2e01f415480811d6a24542c088bb1d9624a425584b108e602e47c482c105c214fc0f084fb03ea27d20f0ccd105ae16541b783fc81730aa448a88cf11c20b8c45d88ff1e960c0444781e1058222ec447825b122a233c15482e105de1e644258fb301720c3c3d687f506be13ec2a0435f85822a8a177c7f90f620c3c1d18665039a2a8c27d859285c3166c2e08f6d12161fe473041e183ee233c47082e31e96) (ReplayFast.packedGroup 6 0x9ac0f78d7105390a6627c8b0a8507103434742498b8e214c33142398cfa2c4a109c5ab0b5a1caa100c4070d0d07d62fa825c83e319f431986e283bf40c443d41d785720bf20dac4f90aa215120cbc4e9026d06260f685a30c8904de3cf8a84821f13e474441078b423e32066c21f16022982063cd1b14ed02b644f89c710f501f61d882df14ee0654266407791f623dc574888480b701f403b805b09361bdc6e8405b80b6255406380ad00ee185c1af8032818f016c615802d015a115c7bd807d0b4a031c20b83da818f01f4063821300ee02b422b805b1c06185c083810f18560b4c160802d1ef60ef40fa83db106e0764066883301821fd4006889f0fa6166c1ec410f805a00c433e8e370a02263a063c05b185600b41c480ad9d6a016c056821300fa01dc08383bd0c2e202c06381d700ca2ab2063c4b1015a01f440581370426016c03b8107077a185c3698ab3018e0b2c006805f07b6065c066cb7b004a07c418f40c7956630ac255807d07be179c50b8ff320520c02056ceb500ee01f4109810700b60ef430b81b503ae304403b805b0c2e01f41de8213020e06d40eb8ecb019a062416582d3096212ac41b8137032e031c00687d30b36227c45084e7021e02b20ebcb7b004a07c433141b58b4a12c403e807700b6062416581f5026e3b2c06681df05a612ac10981b5032e031c006850903ad06d603e807700b60ef40da41f59d7e304471a800c83bf0ef432d81f10fa600940068c11026e065a0dacb7b004a06040da41d7906e1a1c41989d50efa0d6c02780ef08a63df42cd86de832f030464d4189819a084c15e40cd80ee160402d409d802a0cc202dc2131d920624109807d00b6027422a8b27092220dc16982c100ee3b2c066418980fa02740c4902d1c7d062602d807d013a0b4c160821300ee3b2c08384551c122c9c5da88a9114e24cc7a1868882ff19f45cb409d832e016e04e894100b5041e2ac82a8815b223c45d80ad1215016e03b84af09620274019807d00b60b4478880c1004a07c408382131d960b4c625862509563afc67c8375106e0c7c2cd88a7021f07640ef814a80b7027402d807700fa157c1ef805d0a85016e257809d096200cc0838213095601f404e805b106e01dc765810e820f032c4c0409d80fa041c165809d096212bc006818905e1041e25884af00660274141807700fa041c6e585d715e1041e04e807d092a12ac109823900ee3b2c21f8107021f227c45381d91066275445188a917522252083c28706ea080445381d9049220ca053c1d9114d027604e807d00ee0b4c16082131d9612ac0538837019b229c4548f5703b1029e04e8f1100fa0b2c0068213095603348168bb101d210c45cc80a6819b12c42578188813b027475a40ad96522452053c233014d027603e821316060f7c0758c9d057901de03b849b00fa115c214809d00920f6a04ec09d00ee126c22a8347042601f467989e108ae380c4aa8429019a408c1c082c1015a00347458107156638dc26e86d10a76166c45088a71eb220cc3fa83d4815b02b401940cd813a01dc24d845700fa33cc4f089551c0602b421480cd0066041c26d832300ee126c04e807d0852115c083821319e6043c22a83471c063a946578233015503361928076815b00b431780cd001a14241d2407782fe01f405682d3013a01dc10981f505c101de0eb807700fa02b416982c1013a084c22b8ebf009225b414c83da85c3229c499868910661df441688a883af02b4160807d05a6027425784b1006630ac0eb821309560b8441b896d065622941fe889f063316bc45442e180fa3afc03b41d7813a01dc25580ad00fa084c75f896d063101de04e81d7170e084c03e80ad05a6075c1bd82cb058202741e180771e8a0034284832b05c22bcc22e42e1813a01f4056807707863d140eb837b04260b82195c923121624a42d7832a88bb20dc169868710661df44548bd110590b8616982c1114e309c41989d505c211740278e3e88bb227c61388330fea24cc7f284e710f6145c07d8e6704c23f4203bc1d700fa117423e867f082e01dc1fc447d88ba0f0c109807d015a0b4c0eb837b05960b0404e88371e7e00342848033031618bc2c9859b07fa0caa22ec3c303ae0274109845d0cfe00cc317881488bb01f405682d11822009410982d30786075c1bd82cb0582027479f800d0a1200cc4539003184e24cc2cd88330fea27541708e61110e22cc48689311a9d0f0e0eb80ad06f601f416882d30582027410983c3182226ac14cc6c10b36105c41b83fd12160a6448a43fd8d0e20cc3fa889f07b3398445043c385de00921bdc07d05a20b2c169809d0cfa38dc280862712aa3a2c4c78cfd0a79075e1e18213013a02b4160807d05a60b2c06381d706f612c425784ab106e3ad4317800d0b16166c195868710661fd44ea82e107ab398444f43c38426027405682c100fa0b4c16580c703ae0dec25884af05a2304471f8025009e00342848033114e400c61389330b3620cc3fa89d505c2398444388b31c9a2432195c88f1176242c49489151ed239820ebc213095601f404e80ad0596031c0eb831985820b4c41b889f11421b042cd82998cba229a0ebc07d013a0b2c25884af1822255c35d86d71fdd031e25884af0cfa189c29e8eb5001a0c640634185921a282448b40ad815a02744aa8e0308aa))))) (q (q (q (q (ReplayFast.packedGroup 6 0x305c73e865a8197002403383df1fe61b041b683d70866168c0c98caf0196217a0c9c0670cbe0f5a065cd391c2d019e00486bf205a0f6c21786930d82378c33a4009914600242d188a480131afc37d80090b46016c431841908661a4c06583df06ba32bc5d08d3909723a2c429806710be007c125897d0325217e5d9806681971afc4318693085e1a6c219841907fe217c37d85a300b60b0478880c3019603247698cd108aa11cc5d08225056e0e6c43a8ec510b61fbc43948759e622e5c00648738cb633d44fe486390be00242d183d71e22030c7698fa7113d217e35f86fb0012016c449890310be0f5c78880c301963b4c48780c71dea234c50f82cb1e6e246242fc05b0d7e1bec20c842f0d262934469886312323cc442f486380b61afc37d890314d62b0a42fcb8110a7016c0658e091a7225cc25c4837885e06b20f8c1c1140207c47af40c783de16740638ae8905b35ec465439389422baa191c21b12a209ac191884884b309641c984d890570964085c10b09b9205e3ca8cc6902b16dc1368d469017089c10d885e84b3137412c81328ff70bfc1c784d88ff312cc3118aea8fdb249443b89010dce23423f1c0bb04a51f7647b88fb0b3a23f23dec0bb16fa093c08a83f68f770b8c5838a628f6b10641ad473f8b86164a31dcbf5113113ce017802d0c75108e63d8886873f1b9408c86e2870700cc11286251305076e211855b05ee1cfc1cf81da84f33bd443d413b870605ec3b987bd0056123c09d4259804239da0a1c4f30f3e050c299425784ee09e412b82588f3b304c66b471f8e3e1b9a3ccc88117b611fc02d88928f2307cc3324141894a05022c2c6770dea1a8a253c4fb0b8230320a0c4a70065015e45f81f70a1a15bc638859b1e3e34c449682611c9621243bf83db009e01840a08208806f0244049803700ad152e7ee854b1f0a1492156cd010d61044630b861b0c3200cc2c2811104a20a32149c2ad19960a4a156c2ad042d1aee2c9859906da0d42156cc9d0cf601244c24293842219ec3cc818f042e19d4283800d008e012412782930066046415686ba852719ec017879105251e6633d824d04a21c5c0888d0d00661e462598e590d3e0fe23b5c15b15191d6e1f3847511351c6633d82fb20223b6a316cb1f0b3618b238bc251049a044414946f98bee36fa1bcce71098e02dc1bc87ba8dcf0ec430f42818c1a0a0436546e188c234045ac46df89e230da36ec8730816237a36dc50502ca2f2c2a346d78a060be436acfc7093e076e79181db1f8d1b4e56d88e110ea102446746d18212136a361c8790be221c22c1c50106da3a642c146bd822e377a35dc11916591abe2f889228b07160c2a240bd817a116a330c5c5077e1982352c50119ed179e7cf80248ba305440008da9040e038c648449b8d92072c36643c7880613221b9c033094a395a031c65700c6409a197cda309350ca632082a28607107c81d405f9f0e017a15dcf490dca0e7c373405f811e085c02f802f1ef6174202fc2110a56085c02f806506e6008c1e38303001a37641948ddd05761a6433a43039332002c181801504220cbc34e86be8ba3085c032837313320054108852b0d7e1b0469c869d0b36174447a889f11563ea45ae852b1d823f2c42c88210c8622921b9c02506e61b02194c2cb011e376419683290d3a0e8c35e8bed0b36229450f88ab158a3ed2156c3f9084637fa047c941055900261568009000e38246f485e7011e312a156c6c1055a36cc4ee42ad855a197c35f86c10df21a542f2837386e60f5a34ac9570cd301941ed465f8d7e1a7c108465b90de244c47c8a81119119561eb83db06e624ba156c6c10d7e1be437686fb1332008c00f85d10362177c108824d04a2195400a869d0d3e1a540648d0d07ae0a4c33a8de70062342c1568fbb113e265416c84731f5222aa32acecf0499194e20c82f70ab62c245e98fba8c9f16bc5ac462d98da0c5230fc12b081e133a2f5c8c70b3a232a2f4c5ad04e21aca2f0c011024914c633681f903f61c4c61a87370c1a14c22eecaf915c1173e0a883cf0f3d0aae1e484891baa0f9c155833c8b4f087c0d245a58792122457245a38df21afa2d0c4350ac634a22c5c061026202922c0c3cb09ea1e7a2b9c07500e6295400641db8d020fcc08b81da8acb168c67145558cf62a822a7cddd17a6136219bc3370c0615e22a1c9d90d11150623f8475115614f602d889a8a7704a406c82a2850724d4141452d914222ac2fb84790d910c961928ba48a2307bc1d880110256133c3f587ed0ed21ebc4108a8d062614b46bc44c58bee1004258847f0cd62b9225bc5730c9512c66f58a2a895f345c71c44ab88560f6a24dc96b114511664cd8d091fc2116224ac8d711c6118446a447d88c2226a22ec05f1e6d114e4a08f6287fb155c33c86ff08561a8a1eccddb11510f5613a824d078733ac44a43a5979e22a21c4c4f90aae3e7c2ea8db300490e06251841f07f10dee61e889c86b70fec1fa811706b50d7e1af8ea686eb106433d8c2113290d7e017811714363b6a1adcea707b50cae2d88e1e864b1eac3e48e968647055c2d78d16824f118c093431f822e089625b805b0971006e02d801a80a308940fd805104150c063fa8df302a215344ea84e9164229a43b8820504e61e7c39583cf0fbd0b861c9839f09c10af62b08eb08553) (ReplayFast.packedGroup 6 0x2284371863d09ce0b8c239883507ce2b540ff81fd0f961f3c3fa87b11b9a29c4189870f06fe1f0c1db474f8dea19dc0b986e9885616143538da70ab6227c10c81f10c4333fc4544579842e14247c541f1912a07c413a88a1114a10747ba41f183e2229429bc5af1c0d07c612d884f0e42307c452413b827607c445043198dd23d2441541f1913e0c6437a867708561a9c10c858503e204ec0b98567046214dc02d86770dea05cc44d842b0d4e0f2444c84a1139e2bd449e809714360f7229bc4e70ace168c45488950e621dec5c643198dea1afc21585850ac604ec44f88a510f619dc37a8173112a0c641918b29122d132625086e283e319dc37a8fe502e71b943718287028104ee2158d7d0276225478b80ad914602b4452416994b20f120a7c6f50c4205040e0413b8dea07c4817814081e72a244288dbe8113227c45184e9148621845e78a49043208c4044889d0256114c45080f3112e091c21788ab0af204ea079c89d0022103c079874f0fd20244034813b1156016c44d84610fce13244a88898827721543ff824b1ac22262079c89d09d21fd44ea87670a2637343588b591132076c161846b113636ac02d83cd1156180456b4089802a0ff4450842b0dfe086427488610d5a04ec2b188970022053c0b987670e9e1ffc42a824b1156016c0b489cb0942226c44a893d07b201a476d87fb1c0e0bfc29b83dd1096211c162804f101a05e40788089066e03ca3b3c7f51a26144a0b9c15f03c605cc2bc8766829f004445084bd09d218f444c814f1156016c44d85790ffe26022bcc7f51469053e20482e3152e09f44fe413b87fa228421586ff09d230fc59188991156180419d8a3d14961ffc4bb87f5101221646f985130af23f5c5aa8e53029e070c09d4a4b8c0229f451682d90b42225a524c89f179e38ec108887a948308bc5204a43913e2f3c4cc8a419c7621ea515c8c71c7621fa510c563078210d400a854e943b0f24245806d07d1286613f8b6c942f09bc23585428a6714cc0e4852e942b09fc7e7469b8c1a24aa0b4c6f302d21fe434d4a1380420efe1df810c8ff73b6c15987fa9403052432549fd85c629f454b880512ee09fc4fcc7b310b236642f0465b8efe1f34103866f14c506ae23a8461106620c441d89d50f921fbc35a81ab0f16100c1e483e90cb60f1c3cf844d01ea0104393823b1ddd27d62338b7093bf0f242038db693af106435489cd88a608c24e3c6f7166a050437143f58d020fd24a9c40112a526e64fd854892a70f24230895307cd26ae25684a90065268611884108ae70be417d86810ae5266e2498e1292bb050437443f5882a0bec1fa4361898e13241b0895c8c1728643058d72931f1194358498d880e22ba247c48f04fe1b32102c4e70fea27543cf8db9040a1aca4c3c439207526162398b0885eb154c21782d3065a0cc417a837090c710ac6228669021a0dbc4314983887228fa4c0cecd07d925ee2ae89a086e30b4c1b8852892df10645a8496589fa3e2a3f3c4610f5b11d43f38e9687db102417183c90f5a1f2c1f589a500da0492021c7cd152a0f9c1f68a07008634f24aac47f1092215c5b98d991276126c3ba495188e626524a2c28312f62e9a4a0c3e51c5a1dd22d9c5b304ce0564688493b84fe2d02498c5ff125709f43654923843e23d634489d712a123562818505008d22ee29c8dfe911b2f7c27b857a90eb0f6c0308c8313ba0d0c6aa4873885a0f6c6418d5490c70f141c7849f07e91cd637687348f77139c3dd4481880212020ccc2030331217e3568a488553086c15445dd880e177219bc4ef066d03462068a20817f189c549400d817e0032062c0c50019016602c800c809301240064035806a0032003c00701a1033e00380ce80f3001c03c4511844e144242dc92514622342429c06107c11dbe479890108ea238a2c4c47507622a6426684610b111c0620485a481d303a458a405d8b92337c2cd85c100ba1ae645488a5115621ec45085f71b091a7e4448c0714261ae234dc6770cbf12d4317cf650065172e2f18a768b132404095887686e719dc37a841d05120a1c1b9441d8dea19dc0e086e50c5e0502060c489113102f626d869f09bd013602e805b1bee405c27d804d0ce901766d98d30809b017402b805b009a1a0a02ec05700b634c42e585c90b82125c7b8845701d21c0420e404d809a34c427d8f7100ba02f432f803280bb17347b8804d09f63a542c48e69006501366fb8d3120261a6c00680c100ba115c699804c8d370d3c1678bb680af34c434d805700ca12aa34dc5cd0b9624bc255465f831618aa02bcd3108ae11cc80984ab009e37dc02d85c90b3610ac25b80570cbe2244737887c8cbf2cc44058e431151015e02b88928cb7037c07383c68973113422580d7054e257a212c4330012064e1ed806112b101ce2ad8425032601cc68544599616342c29c80731e450db60d2826b16dd06e63d087a50ede1ccc385801d037211ec1e88cb886bb12ac5af864a856f04a4266424b96aa29f423982d91db5076e44e8541113101d621380751b39064e0ed89fe81972ff4481406785f22e5a004c5a300b6002435f86fb00ce0f5c62283df07fe10cc34d842f0d263fcc19986c10b36032c4ee806500ba0d742398ba1056e11640c98921124e240c52688d3158624620c9cfcb1d8a215442d88090fde)) (q (ReplayFast.packedGroup 6 0x109c025830303e231cc44988d3018e2c3c487404b884e08bc82280730162012c44981cf01321c144d6404b82164114039822f11462294025890111a2224406382991219012e085822f208a2294025888506460a6447b404b914622942cf822f208a01cc129822f00964112129c8410a3507c637686a2814b29847bb8bbc809707c42f6867b006e019c05285490a8a051c02584b51db5012e33d83e3050e074c129804b19120fea052c5ed006e19ec4ba806702160bec17b8033203a0fbc1f98b0b0a0a1aa41188017014907c601b867b1562274a0f5c23113a5055600a8652826b24ec4d38c7e8247262459984aa823f09fc08f8ee8815b07ac2db8a76806f02c482280371156048c3768677015a15543da8539131102b601b85ed1156048c376836f112a154c05641238ab6225c09188a4814b10cc09a8d550149048e01b88ab0bda19dc376839f162e154c085822502462274451889f018e21ea091c6770dda023c15d40cb91a6167406580c71125032e20c88d30762266443c835b0022103c16c83130f5e207c0654037806e1ba4058ce9b114500de45281230aa600dc085874f016217c445540b1821631ac7ad891b123e23b4490832303de17f42ff888b01621ac4683846708ca06b43ba88dd04fe266449d86c310ba089c08f8f4c8163246c08589211196212442588430fee1f3441089bf0ef22c7c1d681f10a2614640aa80b108ce123c3ba40b189d619ac24787750e7a25243df8c75067a02c422741f182162484465830b060e2da40d688dc806f048c2a98f5b0e9e00dc48d891f120e232c47681f111f500de09185531eb61d3c4528037097e240447b8323110912fe25f85cb1456118447480c7110512fe0f784bf0b97243446880c7112112fe51585cb159d00de09185530e9e17d444e8f5b006e23cc48688d107622c7c40f8825104e26643b487af0fde1c8481a887714621fb476b84bf02aa118c22f8d151de500de101869f08c211ac2348999118623a443483b1163e089c0958011081e207c40e875113aa341c5f580368d3f07bc4cc869f0e3e230c46388410c9d1a7e436886910ca07c632783b12035048e3a78fcb0dea22943b087670f12016c085897f02462444475859f08c207bc38f869f133221ba091c5ef177a144443881231332222a091c1ef14c209ac10d884b109e208439082a30252048c0f84511881e14423c4ca1f12311d9e3a785668ec323242f788ca8e9f2294451855b20851bd648b89250bde247a374c05b11551ae651789168c6b22944518ab51141107e20f867b17560fec25188468c67264c19e46318c2a164a317c625193a115c22d83970065189606489728bf717c4640427184e2336462445f9891e1ccc6af87888a6f10641eb867b1f1e19ec588400180aa00046ab437185a615842178331065a0e3c1b844c98d8a364424483c31e72363222ec5fd091a270222cc9d90d0d107627f896486e735ec44b4099884e35f404c4349869235521b7c67f15d61b9414384b48633118438d4259828218ba110c85703fb27b47ac41f183de232c4168a770bf217ec2da85b70ee906b662281f1056634cc0d681c105ae0084727804706ea265433d8231206e14e458541f1835a34cc20f867b17560fec2518ea6839f24b44878323124d07060d6867b10c6107c0d6867b03822eac1fd84a31d4e34ca0e0c6fb02163f3420f81c10dae117469941c1883e06b40e08eed07ba107c33d8ea9005e073a0e0c1ad19fa0dbc0e0849f039f22ec58e41c1883e19a44ca82211a8906b620f8de102f3107c04c817908b2159a0bcc67b060622a4085841f013219ec18186a902f2290444f41799eb62bfc7e64099883e05e40d684f90daa0bec0b4867b083e1aa427c86d70daa0bec59780991aaa128c36d80328133107c33d83f9013202f20d6c67b0606042c51486b91f7a22a20bcc87b114a33fc2a9867b114222a409dcfb91452228a085c6770dea10ac35381ad0216273c04c81c0821704ec37a81ad085619dc4bd88a5130616142b089ad039e042c45089e111523ee40bc887e8217042c45141cf8216073c46e410b82761bd433b842b135a0dcc20e805d09f60aec7aa810a839f04ec37a81ad0cee260c440842b135a236c4bd88a51f7233fc47141c1894213720d6c13b085616142b086f5135a19dc4bd81ad06e6107402e84fb1e923d540a0882a835b04ec21585850ac21bd44d6867712f606b425081c1063218d412c41c188561bd45bb41ad8dea10ac09d89ad1142226409d842b0b0a158444b88a3027610ac33b897b035a278445441ad914a05e66878b8a829f17ec706413b827610ac37a81790c6618c40a7810b8282042c0194179827610ac37a8585035a07040ee81790c4619447ec803282f310ac2c281790acd06b6215858502f204ec0a086250acd05e60bc86f50cee1ba20bcc13b02f2073c0a0417999fe10ac37a8179035a3d841dc84d8835b1bd433b842b0d4e08640d68da7113e07c445441798dea070209dc6f50cee13243a7813b0dea19dc21586a7043216144cb8173112a227c44b8861002233fc45481fd11460224274856706322294295814103de14dc0db88491096213c3fb876902f21c846e68c1b1a321d820fec89f0dea10ac09d8cff1152016c44c899710c21d3c44b84090cee004431d858502e6225425e8f170ace) (ReplayFast.packedGroup 6 0x204c39584bd0fbe000409e82650b7900064ea82610d6a1df4157838316d607dc7258367133e06a439787730e2a1d14104878716ca000409f80b3010e354c344413f84c207dc1208b9f0386067a059c9d51c961df401e82af0706267c0d482610d6a2dac0fb8367097a1f7c222879f027e02cc130877d13aa0abc1c18e4b133e06a435a8b6b0f0e07dc1b387150e8a1cbc3b9820916ca0004345883d0e4220e438e87110ec613c40f78c0b054609dc0428c1a827b27541308e4b0d6a119c10983670f0e09840fb8311027a1e7a122c2af0642275413086b51c960d9c31e87870efa07dc10f8a650f3e08245b582710a1e04fc3958dc709ea15d412280390e250c4627b85ad06210c8601e86f706420dbe2508415139613740848e911a650c8601e84bd00b60c2c19089d504c21ad472583670f0e1df410f8a6516d606a43ef813d0e550c8647883c911c10abe18588a682fb13ec7df416185660e8201ec32100b60c2c3be89d504c207dc72586b50b360d9c5c78bd502fa239c5b981610b3e084c2d688ef0e861c9c1c1820918b223ac678804f11ce25e401e82c105a60f6c02a88c307fe01fc568843d10720f8c3d88d9507a505864ea805b02fa239c5b9830b04c21ad45ea8321171e080c47682af126613ec4ea82610d6a392c1b3859b0f0e1df40fb899f04120fc40d4803d05aa0b3c39380a10eaa0582157c32100b6275413086b5171e05f447684fb11ce2dcc1858bd51c960d9c3c3877d03ee1e7c1c1820907e209c416082d30e5e1cac6e388c30ee61d0c34483b1081a407c000417d80b60c2c4ea82610d6a2f541908b8f040624cc13089d5136e1ad42338e4b06ce1e1c3be81f7133e08240d4872f0e561dcc3a1813d0f3e139409f83f105820b4c462868910721ec4188800102fa104c00882af01650c463c38c390aea0dba09ec445079e04f45cf42af855e0c421c1c20312650dbe05982448643016c185877d13aa098435a832117a909963be826103ee087c532850f0b9d05de33b810b0de6091c51d86170dca09d408c826502ee165455b8397188a0e0a013c02711550c2e01386e91136009c455810b15fa0686230889c804f2fa401340db8a0218c2013c9d5129e2eb431e81f70f0e09ec0d08a6106ce288c06d872f102216f41328575003a1f844ea8a610f0e09ec51180db129e0d9c0fb80270f3e12f4222846c8607119c2a142fb956e356a17bc25b0a85094e6a58032844b32cc112845482f713a4397872b0ee61c4c1538c810afe17d40bd41cf8192127422b40df81be038c049417f89f63e4a060c0c10d91059655f860d04fa2002060c0c11135056e2dc85bb0e5609ac6828d830e25025e6228b2f012e0dd2048c12b044e02420aace45071208c20a3c2e30f021df44bb853307d9032e4fb89b28143164c2cb839906a101ce5be803280db01b421a85630dfe1aac1e0807307ba028469740738dfe158c61f83fd00da10d435583c100e616840508edc814b00c401684ba80e7349c018839d036501b61e086ff0ac610d400a83fd187e153a02cc0a11989012e036806b1295011e0588824806f00dc085804a806f00dc0238898806f00dc4528059208a02948198073110a0c8c65488f680e70294039805b006e22943568059008e411406a8ca9206608647ad889f0646220c3cc888b08460f2423086e1067207bc35888491096210c42787f710421de43908b1f089a37cc1d78671008a14ec6d640a580e6016c01b889d08fa229401b8047113a218420288a303b621846478ace80e700dc3568059208a01a63828836806f00dc82280590cf222a4025842f03e101662f68037114a4114023804b0196016c0aa85ed006e4114023804b019622a444e88970bda2294822804b00b600dc0b2807302b6100402d867908ea118454c87eb0fd21f344ea878b07d20f9c052864f089a01a416c80af0a9230042a2817f028e221c02c8ee680e7012c02385ed006e411406588a90096016c44b81cf00e6239a0e7c5ed006e229482280470096032c44b81cf113a118456788a2839f016c42687ef039e22742008588839f275447388ed10d2167c095848082cb17b401b88a5208a011c02580cb00b605541e488e7118623cc0ad807380e621a20adc8ed0b3e239c46183b11332220c58f85e30149055646e88c111ae238c24a83b10b3e406c56740cb8cf22c5c39a8119044a00c41cd90110a9214140b340c78b3e2d62039c8a5081e0ec482280370bda07bc008822700e602c4412879b163e335c7ad82750e6902c611380110256103c1d887530f66024c18a8099809e25c2033c0670a8901ce33c84f91802019e2a382d902b601ca025c0b11155011e8228679006e274c04c804b0432411433c80370bda019c61f80c709f21414597804f0092011c7c589950db2093c44a88a91eb6393443d40c795e6012e04c804b208a19e401b85ed00ce031c06581ad09f2151c38c816902aa26540b282170a6d059675380bd821202f20aacf131a6605947c58230819727fc4d188d51a65031e3828c3e8133012c4518219208a19e445280b1006e17b418180c702aa21e46398099019631aa0aac67903e21bb458b8735073e280c1f789b8818f19e41818154813319e427c8a671802151c46982d902b6103c00883b100e70c4c3b68a8c8097228c8228679006e22940588073045e))) (q (q (ReplayFast.packedGroup 6 0x19dc455889b091219e402488951d8221543c588570f9a18ec60484bd1d2e32e444b805700ba21ec02fc00b1152168c604867b085e017a02bc89b0cf6226400588a90b4619dc45584890cf23b0442b87cd18123a5c15e88968093002c45485a3114a19ec44c8c090cee22ac0248cff113a02cc44d86f910ae1f3402b86771156302433d8899001622a42d180490166226c047887b01a633fc44e863b057a0176452889f09ce17dc37c885710b21fdc54a86710f52208439487e503f6315c4af4049801622a44ac804880af3a5c44b4049801622a40478c090cee22ac2d18ed3114622942fb8279113d002e33d88991812015c44e81db0016018c44d863b08c2012419982b508961f5c3e68e970c72225a024c057113a018c44d84610cf618ec0058c0900ba227c2738049114a022433b88ab03b622643398073112a02040c3818d006603c40508bc5004a17b41aa8a7b1582215c42a867113aa1e2c5ac844d0b76011406c8ef0814301cc44a8057113a018c44d846101421ad41358db310f5028602b889d00c6226c230867b0c7619dc4558843137e1de46ac40818ce6165c2cc8b7b02221f8c761407380ae2274031889b08c219dc455867b03b639b2031c00b00ae19ec112805d00c6012445280891d86163474580731f2e2252039c05d01020124452808900c616341a7867b113217b402b889d0cee22ac53d88550c3619e4339800110f63ca47c5406380c6017402488a5011219dc02b86730b2616441a3834f00e600946318187112a028410b8ca2814322547c58ca280e70124452805d011219cc0318591069e164c005867700ae19ec039889501020194651408187be0f6c2178cd080e719cc040818f063e3f9c06240638016017402488a50112015c33d859b16f608940318895018626f2031c6771156015c33d81db1cdd002e02488a500ba0224339861900c60a5c1c687d5069a171422d8455125e030c32a83df178610bc0058dc080c70124452805d011218641bb8c09113e139c33b88ab00ae227433d81db113219cc44d863b08c2018c5e2859101a6166c3588d3b108626fc3bc8a050936113411e804501fa2f62031c057113a226c230867b0c760124452805d011218641bb889f0cee22ac0ed88990ce60ccc1a5834108960ab43c5873b0b7221544268a0504ea098c44a8ff716a60c4202ec049114a017425388a280bb015c44e867b11320af444b8c090cee28e445540578092229433b88ab0cf62264604867908561bfc02b806301420af42eb805d004e225c451886106ba0b8c20483db09de226c31d80ed091219642718835014a0eec0398fe48143018c02b8049114a1bfc21586770cf602245bd85c707ae0f6c03080ed0cb2138c69283bb0c9a37045c284bb156e002c0528b7d0321018e02488a500da018c3398523112e018c02488a50dfe19cc04480a10152198412480248153302444f8049114a022433d889905c6015c43d8677115617b47618a090ffe25dc000885901822252050c42b0cee19ec3398021003e0f5c1ed82d719a203ac076800b0a7e250c750824f05c2046426e406380ae21ec02488a5097a19ec44c8c090cee22ac2ae85631402227c0448897113618ec03180a1202602a2050c67902263b0a031c48905c6139c0ab8ccf10c20044204814701961eec41a8d3f1b360b1416181fb0fe6056c6d540578092229437f842b0cee22ac33d8899181219cc334806310c2015c44f808909ce2dec05085631402225c44d863b09122b5c2f680a99e1a192a050c049114a10ac334867300ae022444f86ff00c6218425e8677115619ec44c8c090cf228841df8897004a05941718409049217b47618a0901e220144bb89f880af15744c840498d5a19ec44c8c090cee22ac339863d02da0af444b84c5113a10ac024887b0cd2266477088610e02226c255864b096e3e4c64180a903623e2c81686770ce625a438b40498cee22ac33d889918121ab431e816d057a225c262889d085617dc050889b0956192c64182d500ae1b2c364847308ae012449783c303060f5202bc6ad181219dc455863d02da19ec44c82bd112e131444e80a1113619e41718857152a18d402b817e814319dc455867b11323024356863d02da0af444b84c5113a10ac17186790ce610fc37c870110ae21544308a95061609dc31a8895004617340c38c830141030644c80c114f6073c44e42e185c212ec26e41138872005c33d810b0bda13cc09783ed07d21a6408986ff09b9044e34188ab08e60464089824f07861b3c42b877f152a226444b83ef00ba31c21f7c9c91422227a1f4c12f0dfe10e405583e90d550fb609786ff087208bc32b80ab07d3194408b84e085ef24d417b43d3a046192c2158a1305ad0eb630b873e873f13fc27e8d5a868b156452881d113b503167ef8ee68177063c0c380c501760d14012439d805a1c5a1cdc5990b06164a1ccd00f0d610e5e25a8eea84b319f412c43918bde26ea1c1c5051ab50c86216887484b31bdc4e38b350c460962188c24f055f00340124277885a3b740308ee084cb17dc4e1868884c3166c638803683e70b2c1eb419f85f2107a0c2c5930cc609240e681f2827f24b46a18184827b000473f40b3818618ba013d0130bad00060008026810f0b8c1c840018efa275401e82af0706098435a8b6b1c960d9c4cf81a9003a) (ReplayFast.packedGroup 6 0x10cc3518063115200a403a805b11561bfc4528323113e0c2c02f88948053018c454822f10f600a44528323113e330c117887b00c622a401488a50646227c219889b00b20cec27c85851156320c00581790a962264016816709922bdc42a859b0e190166117887b00c622a401488a50646227c44d826b113a118435a884b1042036c02c837081b722940f7889706e6098453b40638016261c21280db00c5062e0e9859280c7002c21985a30d0a08bc43d81f11156227c031818b0d81018e45288a300c63bd20c5c43302b5036e005843303e222ac01488a5113a036c2cd85c913ba0ba4451806105a62cbc44b8b631131036e21980db001610cc0f888ab06f600a4452889d0d0a303c0318373103626fc0c58fc484970a441ed4075801610cc351805b202a0f6c21288a90e0a01d4641834880eb016c117889f148601d4125901681b7176c169839e8053168c45484331136002c51986a31646086411786ff115621ec44e837b08c20cb442488430efe26fc3bc80db0052055c44f4029829a168c45484a711463f1427c8c591322166c069826b1cde2b04303802881b709ac5078a0d041a19bc0fc844d08962b0406b8385005101d62d188a90866002c519822f10f609ac35186ff113a2c8c455821902ae12bc2dd85b900ea226c1bd8461065a283c42488430cde07e40fd877f1ba61de425c820c80eb168c4548433164622ac0058a33043208bc43d826b0d46225c0ab84af0b7216ec2cd850d01121bfc44e80db114209e46518899112a01d45598ec30772258417d43b9831a061c4d5896681b71a940e980da871b225c2d7838d10c20cde1d880b1104a2c7a14bc247113d06e653f8337067206e2123c05b1136042c44e8247114a193c42588210b5e002c1918a8910f60a5c01b438d8646266443d42e188620b821bfc67f0ff22cd432f414f8c82053c07bc29d01ee0a8a1b6c26f204109b631f837f0d661ccc1368726845b08b462e435d803a1f84238433b80da188218fc3af08be2b4a174c9dd00c20f7204ec55f05a610a41e0809c849718940308b7b077a1f4c76180250e82355209dc4e302620ba205bc417138900a653088430ef21b3413f849b04d60c7c39b8757079e1134198802903f602da04bc4690b561ac2036c8a1071a01b4215800b0dfe1a9c1018345012e04ea0b2c26b14c2225c44f815706b904ee125838d040610ac1a283b91136002c37f86a7043204ec036810b115609ac44f8897113218ec273833b1c7605940ab8489100616e41ae8a6108ce1c9c399835f04fe215c1b687f70f5207ec6cb870a877310ac00586ff0d4628048098b7a871b042c09d86ad1f99092e1c6810b115604ec5e7894f108626fc4248a950fee080c125806d154a217a125caa5120e092c7a0438d82762f3c4a788491a4224121bac26b1092215c53086b306be119c02e430b8616205a09dc13b1141017e215800b0c96017c641897d1f4504ee088800b027622921afc48f1a061cca1aec21b09ce212442187f70efe2a544df8d97040e182c247853083af3f840eb41ed83da20521aac5931cea199a1a3c49f1ff50d1600586ff1ac50cc601c80d7016d0cb6530887a864338ac6e0431f891e126c4a443118016194c5848a9d0ab640020e9c1d31c650a3611880d48317002c58740c58ab626247328b3314ba1a841ee4079818a1a1436080790da601844ac85d90d1220cc3fa818b058230b20c5cd6d080e232c4638dc51199046e12a8b88814b243c4908dc5124d01e61ff83d705ae27841ff82cb014a255c0308fe701d603b42848b150d1220c44df828d00f222ac5dd8fb508e617b426d845702360ee40c586ba814b0b0416b86bf0dfa166c06280a520461a2441987f5059a227a052c0a50dba371446e840b10e10bc646e88df1c0a22ba062c2d707fe1a1467983d7018a1b4a170c2d3073e2bc2105c22304150b5e44c840311390b2613d8be08417055c3c1820a858b09ac1068c49009e2aa428b4005800a1e920dcc5ef14fe3f5c62b864503722d1215fc26d1c4e21120d9c5590c3a0d140d942bd9cb62572156c14f16350a5e5ce85790ce905de10d88291c761dec2cd878502ed09e6135847f0802196c4aa42638bfa2522124c00b155d08966228225165d08f627d8af2844f09ac0958ab908d611a44248843109a1dfc3e689bf0fde341416d849b14323074759894881271e2c3e540918256089c0488ee30125013615383570c660132112c35f06e9077e3d38736839f216c43b419585a60cb4198838f1bfa27ca0c8c3731149063e259849082ff00c43118790828f051c44e402d806200b481e415ba02a255a0a3c89f114a21840ed8e29112d044e28182be8223002c215897a81fb0fe476f877681b318740da40cb8a4e301429440c58642147c36040c1903e1fac068819514ed02ce50e822b0256370c1508257054502a61688c4c809b0d5c164401b809a0bc41ef864b083a006c2924063806e018a052c86d08162362050c0e70fbd020655d8073979e1ac2031c6af1239017e5148f1080bb16b42d5872680af23fc4708f2b08ea016c47840498d2a1b02005c677115619cc604800b1152168c45285f70092225402b800919fe1afc5768b1d0d26217467c872100ba303c02f882280bb225467585a303bd015e00588a900ae33fc44e4057801622a42d1867b1132)) (q (ReplayFast.packedGroup 6 0x1f2c3e7815d01121fd43c587b10ade3734225844d14e22f8c19e80450f71002e00488ab00b6226c085889d003622a423080150052228444f800f10c2002c123838d0256225c452840f0de602243d68d6314762264149847307b22ae200dc0091f0e22aa004c029003622a42d188a50c4222743628009113614b442c8821114217dc5358a88801300a4450801b1152168c45285f7002a227c007800b001200b421783d7009221ec1188d1d0d52166c0a4402d803622a42d188a50c420054014800f044a01a200dc00b0052228400a86ad02da02245ce801b0052228400a86ad02da003c215834500161bfc6d383d28037005401488a10d5a05b4044800f0016006c44b842f0ac61aa41188b9d0016409200dc89d002a00a4450889f001e21841828047081e004427382e30a8212c469f88030c1a1fcc3a687ab193e29c465b80430582215c6708a050e6636240808c650115005601488a1001e218400a88ab009a225c02c889905c6102400d889d03b613144528d3f0f5632dc1608cc11472228a00dc01b10f600a4016806d1151006e0078029002a013444b886100b2226420488a105c60044455801b114a04440ed8b951a7e1d343d580b9013232da00dc00f00520054026889710c2016444c8409115622842d284c51136227425584b700be107400d852280b300a40078225009b002c3ec842f046219d420e83e0802b00a40078015009a225c2b0842f05a631140ca404d805a22a4085889d00b6226c230850d0052228400788610022103c01b855d0de630fc44c863b03b60b8c74b87cb0f9e1e2c3d8844b17c632dc02682e3081e3a5c3e589d509de2b542b88b58806f00a445088a90216227402d889b08c2003c4308511114900b601488a1001e005443086ad0b461884452889d006e225c016805b11360c94023c225113100de35686210b460dc2016c5a3114a00a445088ab0bee1ab4310889d001e218444b8011081e0ec401682250cd6021c44c402d8d5a188444e800f10c2225c20785a3114a22ac01488a1044a22640ed8ae4805300a42a98047112e018c452802d001e21840d6889d066e2bfc7d2402980c6011c0168029005e002c0338075006e227425181c1070213e40b480bc806f00b420c8067008e225c03188a5001e218400584bd01620cdc02c80370f363e944548ed7052607c41e1407592de00b2033c00f005a002c0f54063805a003c005855713ad011e016800f0ab6273454d402d805a0ff4033402d801e00b431e804700b222a43768837006e051a023c02d0c7a00dc02388a9115600b40ed889d001e2184031808f07863cbc5dd40698c7a003c0a34063805a18f4007828d028d011e016863d00b100b644e81db00522294229804719462254312889b0c7600b445285a3115211842298047115600a4078852b011215bc73588430659011e00789a0805300a4007800b008e10ac0318067033e06b41a385531c8a00cc11882170db63e2a033c063112e188408588ab114a019c2a9889f0b5e0c8c43d80c5001e218444c8409002207bc5ca852b0016226c31d832f01e6110c09a88570bfe1da479d4067801e002c21586a9024608c2031c00f0016035411884ab166619d2023c029114a07bc007801510c2002c44e80591152011c2ad831101aa10bc0f88899046222ac047889507861e7469b404780522294023889d001e21840058897066e25ac7d24047805200de2a980591152303c01b88a5001e005417a800f10c22274023889680b322740078b95114a218400580590aa613e44f988970022103c1d880670bda011e023837280b31ab444e88a5113e0e3414b80688053003c00585a30aae3b9445483fd005a022428086a50982074c229823113a61aa406a81db11320ffc44b81d703c200a2016cc590b36003c0aa841911320ff40ed8ca9112e0ffc1c480298b46003c405887b11520ff444e88610462253c20882271155003e4cc887b005a00a434e84330016003c3ec855d1c8a2294450833b113a016437688ab0bee0dcc40d89bf0a5a2b8c44d4059914a225c44e83b1043622a4382826b00b6226c2308a611096213c4108721032202b458f8329029e16d40948710801f086c1018029005a10cc005889f001e055c4548e3b0646166c2dd85b9074a229437986ff0aae158c455889d1142018c44b40298866002c01486a8801f168c44f80590016003c4b58566801f00b434e889f02ae168c45281ef0dda22ac37d889d043610cc21d88a10bee34742cd800f0a5a2a7c44d400f89ce17dc42b88590fee1da454a88210a2e05d450586470582003c5a5402d8866002c51f86a310f600b444b856318ce229444f8323189d016645288a3006e3bd2016cc4f060a016444e8433001628fc43d86a3005a228403a855d114a3ee445184fb01b6131470d889881b7157445288ab0dd2226c2308a610552212c13a88210492064203ac02d11420c1402c889d0866002c3518a3f10f6227c2b38a4300ea22ac02d81771476226c44a847306fe2264171895280eb227c219800b0d4628fc43d8e3b0b7216ec2cd802d060a290c0ab88a100b2227435382190d8a018e13c8ca3113222545598063113605241dc89611ab5018e2308164805b10cc0058a3f10f600b435140598866002c51f887b0d46188419d802d8aae22942a98323113d00a6117887b0016) (ReplayFast.packedGroup 6 0x504384403784aa07dc3cb87950efe1e1c104823f1956071407f803901ae279a016c3d707b60b447fc400f87fe002c00784310852105c016801583b6227400a801b914a016c31d88991136228c00488a7003622a456e80c6803722944308009114e016c44d87c91b1e01ac50e8f0b100e0c1445186c504560764095871b107620f4231845f0fde1c8459f84cd1b8602cc15086c10b361e3c2fa81c31fae22342be40159df6227400488a700b6226c0ed831910c1003e02d889b0016228c36283ff0012229c44b800f097a10b420a8861113218ec00d863d002a00b440387850f92287476588a900861cc401b8605039206fc0e581c5008a22841d282590afe225419c83350486111c11d86b710921da411640378f920e2c01588190c260b8c01b40458bda1bdc0db860512ba228433e825909f217542a881b51fca3e7c012806507be3d247c240439132016c31d838b0bda139433684e909ee13d42778577113e22842a8867d04b2151444a82d907d6012c0e583d9047d00de69a89b10bc10056007842d07fe0054016c831005300240534015801e278400d8009114e002c4518897001e105444c899d145a22842168861045622a437b83ff0012229c33e861d13b6096400a86e302320a2c42284d11521006e02d800f082a22642168861112e002c451889b07fe002445388a50036401434388310f92287400488a711520ffc343883313aa2d9441c88210cfa016c44d8adf08ce1194014801509a608ac1ec86eb1c164074144871100660ddc6e181f5129100a62cf85ed0c8609741d38dc280372784007c8970016228c02d889b0012229c44e800f10c210f433f8029114a0ec4115812b15f620e441d883d10421fbc390861f01a2118c22f847308ee11ec0838dc3003500a6004800f087a227444b800b07fe3b2c454805b1136118400488a70cfe2184451822b03b204ac38d8833107220ec41e847308ee11ec4ea89770ea61fbc3908b590d6a01cc30f82bf0b5609bc18486750e220a6427289490a662282007c00b11460ffc20d81db00b618ec44c889d001e20c43e48f4f112e016c44d883b0fde30a400488a710621f2416d8d8f10662754014889f09d2388c09b88a900823b2c4528e2f197636b2014c67d112e0024453805b113620c43e48f0b05be0b6441d87ef1072208401480d9114900a600488a7112e0dcc1d88cbb01a217d42b280f50ee9006e49c82a080170ffc00488a70016227c27d801b0c2e17042c98af103a6225c01488a1006e19fc44c82e3005a218421e80110dee34d441c87b106260e8c787402d806e19fc44c800b113e006c30b84fb0b82164c0e98029114200244538af1112e016c44d842d113a00b474b40378016227c00d861709f617042c981d30052228400488a715e2225c02d8037113218ec02181db113a00b475140438dee1b8c2688f0e806f002c11e889e805319f4087401b8016227c27d805b11360ffc00488a7114a006c44b80290b36172469888a901a61a1c419883910622754410871d0f621f243588b5908ca2274216841510c22f4444c8011143a18b45448cdb04d900a602d889b0016227c00d88970012229c27d83ff005210b420a886117a2226434588390f6200dc450856b05c614841608cb6806f13ec02d80090cfa189c05f859303a62fbc06582d51d3100a602d889b0016227c452801b112e002445384fb07fe22741d88029083621845e8868f10721ec418a82c1019500a600488a7113a225c0ed8029005b1ce441d82828053016c31d8899113600244538f0b1e9e0b6433e862703162fba00dc009114e13ec1ff843105a610a45e8889d0d1e20cc4ea85270b3617245ac88a88017016c44d83ff0012229c00588a5003624d43448833107220c441d883d0fea1df441087c90fde1c8401484310852105c4308235113a22640ed812b1dae287409384cd0d82166c1088a8910f6072c2d983a880530024453800b114a006c49a868910621f2441d850d00b6226c44b856d00522284016859b0de2227474b88990162106c430402d8012229c49a8689107220840f78a7713c22272014c05b0cfa189c280883f03a60e6a00dc00b114a0024453850d00b6226c1ff88a9128e16bc3438461106620e4418889d0e3a1ec43e4842d085210544308bd1112e226431d801114e2006c450867d0c4e14043b5883e803725dc17189a515c206ec0a1804a802b05cc1ec400b8012229c02d889b07fe002c1f1841b082e10544308bd1112e22740088d35106620ec4ea87530fde142c454846116b21ad408185bb0b72037c38887470121002e02d889b07fe002445388990c76002c1828431085221845e8889d03b61a2c41887c91b1e1d6c0358ecb10661e2c4ea889d0012229c454846116b2112c2dc82b10355002e02d863b1132185c00488a711360ffc0058861085a22740ed800f10621f247858f4f05b214046da81d3075a16642c988a90666166c370400f80123792005c897113218f400488a700b6226c1ff807f1a6a10f441c8831097a1bdc3d889770f9228740058473090e08e445084e705c614cc2f0400b8dee016c31d88991e9e0f9c33e8da504b208e416c811905760852004c00f10c200a44508015113e139c00488ab00b6042c44d889d003622a4230800b07fe1064217889903b618ec44b82e31d2e1eec0088037106a)))) (q (q (q (ReplayFast.packedGroup 6 0xb2068c40d0762034422084ce828313bc6c08f1481e713bc30189b4813b027407985d705c104d60fc85d081c7038c5a441338a060e0a094c49f07e9001e21f8006819f10fc067412388b6226a08fc4551135046622b889a822b3e8c44d40c38186226a064c0c911350446256889a821f127444d410d8932226a085c4971135041e1a6889a820712a444d40ff869e226a07cc21d023d03d610f85b28107052c04140f38862214a074c42d0b15029e34880a68047163c01140e39db2029a06fc937008900260048bae80af002402b40db801232fa06cc0090da503560048f9a819700247c140c780123d4a062c0091e9502f60048b9a8177002452d40ad80121c1a053c0091239026e0048232812700243814083801224a203dc0090879016e00488e0807f0024447403d80121a0a01ac0090ad5008e004891480430024485400d9432126c399400b801a008434b800b07ad008600480230106003428580210126185c02d889b0c7a00fc05c88a700b6226c2b782d70d0e20cc41d87f50f16026c3f7823700e200d401e807b12022434471876f1fa20f1c27383c90896113428b8129015901ee41989d5014e1ad45308f7f110222145a7807a807b0b5c34388310f9220e44bb883300b6226c2b78495017a269405d805b11360f244ea86c50ade119c2328b8f007a0ecc273829500e21cac39380350e261d2c01440bd91221184442402985ca00a43f240bb8d0e20c43e489a5079220f4390883912ee1c7441987f512022434231845f1b3e363c273822905ca04dc0208daf1b5604046fd8c42807f002447c8915122e241446d846105ae0f2423a82291c422af422c8833106216ec2dc826f0f161f2439381ab089a00fc276409f90f628dc44e40238046027c72d850b0042016c44d88a90342011417b8894813f00240118031001a185c041809300b60a1c7aa81d117ae141c15a835106d2199462685688047002433f80830126185c25a86eb013e02ec019811500460c742b440238cfe185c25a86eb013e02ec0198115001a016c05e8e9900460da43c840bd8cfe185c3758f61010600342c885951d3a37fc0d7831b0cc902ee0048083001a024c30b82f3072a0e3c2b485950cca06bc0bf409f896a002c57a4083801a185c280859303a6020a04dc77d159200f64ea805b1136373c4db88b1007a2212041c00d017e14045138db505720e5457982fc801b00342cd850b0042016c44d809b008a0b5c04188a88137026c579408395ba020a04dcb7b0a12141c7f386170b0e024c1ef83db082e2ada041ce0716b222c2006c08315e62dec284800c8107011401082d716f6166c285805b113622a4343883313aa36cc053407b8b7206aa014c5330c21008601488a9008a00844198e208043185c01080bb112a024c37b86e50ce625744ea82451c0e21ec77f800b204619a40c083bf004900a637b86be804300840148259114100a601086170dee3d24450805b0a0208e408c814113f607546da862b05721aea010c009114e185c37b83931132185c04986f704ea00847b086bf005201ec2148009172a016c44d83c907821bdc271810d01da08d4344820f017901ee1e086f7086e138c26c813102822dec3c94029872600a2022c009114d00a602d889b008a00a2017c689000220ca014c009005201fc44f88a707b218ec49b8895112e2264273868d1ad60b8c4ef883d005e177459d80f903fe1c842438d8100dd01160048935114d00a65ca8009008a1b4c44c889f114e0f6444a8861112e00a42738d6b05c620e401789df0bba03e40418b3b0f62121c0ff8a711869011600486d30cde0f2447088e3115e2f44346825b1066150c3c38445048100be41888970f92298c44c40218c2e1bdc1c98093005e12941dd893d09b2137c03d804502663a3c01083df1d4a33440b040458c2e1bdc25286e30ce624f4098809b013e2f1c5bd8bc5008a0d2c773407b805e10dc03d81331daa3a3c0748ee706960bb41d040bd90663f945ee889e8127024c37b84fb0c2e17042c880bd00b63c3c1dd82b51afd024e02d833f0abe1544049823d05ae226c34388310f92225c44e88a11d2e2262049c23d09f6185c2e0859101262bc473c409389f6185c2e0859101962bc400488cf11fe0ccc02d889b11c2015c1e480c5122a3a8c04980c6819702f42e086170dde3c3a063c00900b6226c47083c900ae24a45ea844a818b19f40da855103ad02f62e0817c808b164c0228590807300246d280391c6d02ee37b82bc8173002476440b38bd62332056c2a706ae0de2053cb590d6609ac4424099829a1c3a006c5070b0e00341284091843e3532047c5f503cd02360ab8a830416081c071832a8117131c15b87710e4d02260f78e55054603dc09483a90559021e1d8839080bf09ac10f80cd0d1621142358469106227b42d689bf034a1c4450c827d00bd01d62e084fb0b262bc42c88e791e1d01c62848e3c808f0b9c0fd804680db0ed426382b708dd01ae134808d1d7201c2034c27b1b920a6c3ab8711033a3262033c41707c101960f789eb1832095c535864880c707ec389405f80be120c4a4405f906620c44ea89bf0c121b2202cc1ef18a6055c1868b1e809b10b40c9402d83e600b2025c3c10dee06ca024c66309aa1992023c3cd0f3d01160c68187017600cc1a08dbb055d010e1608dc48073) (ReplayFast.packedGroup 6 0x1d4c3f788330efa1fd4356854d1432003439b88610fb6022c3a4871b075601ac2374025820e046408f841b195e0672010c8ab00c2010403c80b9000e00942e18031007e016c010889500ae07dc12a827b17722f8442a8ae7017500c60308041000e031405c89330d1620c44df83c3031d009602080070172018401880c512661a2c41889bf009a20cc3c380251775018603d8061115501ee70e807880c3010403c80070172057403d80c7007e225402b825504f62ee442a86c10f0e176406a8061015e077a063c0070082057403d8079018a02e4499868b106226fc06383df19a2047c2398bba818f01842ec86c0808301e470e8040814b06440648ec28083011400380c5017224cc3458833106220ec3fa877d0f921fbc06388931242243c48188d311ca13a42a680a5039230a472083c913be0b6c02082950e261cac1348c93151e243a063c0c707be0b0400380b9018a24cc34588330fea228c44f8a6b174d031e00380c7019f01840b040c7809e001c05c80a500f60f5c1608933018a1a2c41d8831137e063c0ea86c703961fbc419877d10f6227c44e88a31b42059444b8c290c0e2514393846306c102960038161018606d41ef83d700c201ea03cc0070221013643f888110fa101c244827b148d00c6455803f00b6225406d81f70591009624488af18d2095413d8c510892067a003c9e101d610b407e80070dfa0f0409d400781fa03ac05c8031180602a46268061059635540268025018e03ac0188c0301fa31341658d5500c2013c054842d004a057400380a4804b00940c180cf049a042c7408353023d00c602288ab01fa03ac679804d01d610b405c80090062057439181c2806302e407e80eb085a002476e814d07ae01840d082cb0d8201e40d88d550d160e7438b80cf106200c44df8c41164e061c76240fd81fa03ac21683db00c206ea07ec04501d603f4601806112b203ac07e8c2f058210b405c800904960c5a08dc155161503f607e804d01d5041e669811e81fb03ac216824b017200243448831137e22ac075842d037e0f5c668811f08e63632075c72d008a03ac21480b9001203f4699804f195e029400f8fe503fa215c0948fe500123ed45dd8473161231e4065c0fb04aa2252052c0b9016e313416080a90012029443d81071fca0f0c065811b1b1a26144ad41078342348c36040fd915602e47ac8831020e26fc07e80eb085200b41e1816c805b0f6c00fccaf12b22c5400f802c820f26fc07e80eb085202e41ed8caf024604640838473021e00cc64e8ff081fb03ac21480b901fa07847ac40fd87ae03be1ed8caf036903ae396804501fa03ac6998415194e3d64419883910621fd4410871d137e02e41eb800912b21b042cd8dc105660d6c340887b01de243c4698059124d03be7608bad08e622541fb87bd1d4d03ae05c800901b21a3c41887c9137e20cc3c580fd01d61ab44ac86bf115605b41e180d3097a06bc45283db09ae03bc0578899079236fc244899b089a062c1ac87c708e106be657893f02db364444c40fd81d607040d780b91a6632bc0b683c301723f9407581af1a66013c004822101fa04a644981dd117d03f620a895b1b1a04a4340847301f905b620a83d705aa320c1278e81053232740b641af817206ba0f0c831137e06fc45541c181d602e40d78d33082a0f5c0e086c083bb095407d41c1851e0c820d7c00901b2070445540eb835e329c0d780b90012077406c868f106226fc35f895903c222ac5dd8473023203ac08f41e182f2030c6688eed0231077e0da83de835f06bc05c81dd01b2002435f86c113ba077c06183c30d1e20c44df88ab114a359c7f441df823206d477641af81721afc0d786c083bb34cc0858caf023106be0d785e503620f544518f59106226fc4558d671149075e481827b116105760ae83da80cb244c47c88b500ca21ba0eacdbf0d9211e446b41b58246312c08c41618d7e06d436040cf83063f8c1ce80ce82bb05840ae83d683a719bc22741d188f222720e4c47508f223920e2c1ab11f6231447e88f9156a0c1c1c841c385e212246c88bb91fa6368c45c41c18d1e20c44df81bf913212246c6418f93a2364446b4121831e04847b084b51dfa20ba0ddc5d914d906d62ec80ac8367041470841af835e32bc091811906d63bb20d7c3db07be134c1b5811e835b232446380b31cc106ae47d88f71b8a23f20d0c5e50d81067e5c88241115d044e165811281d7256465380eb033b33441ef4195820e047a05dc4e50176164a0c8c0c3031a2f1c08a418d81fe141c2c8418b8bfe098a0c0c5010c5206020c3c473023d0606083859082ff13e4522417d81863bda055c0ab0d7a13720acc6871c5e1974419883902a205643c58809104206ec0dc41798186048a0bbc3c9080636fc24d899b05d60e2c0ef4173906226fc41c8821106620243fa83050be21b2c5438473020a2c2479384e90b3a144c2fd898b06fa2d140e18c3082db3c4c17f83c500661b441fb4169822a04620b3c1d103ba01220b2c49b0bf1044605686be82070444081803282c3047c6b2812282bb312c593902b0231055628285031aa9053621889f0829714145854149879e1caa0a3c1d31b69030620683b1056e03042f98a7880fb1034347883b0fde0ec415b853d185220c43e4883910423c2c535807c828719fc20b8ab305de)) (q (ReplayFast.packedGroup 6 0x74c14f844d054e09f4246894a80f7123c621872700f3357c49585f880df0d74036c0e501ce0832035c9bf00ce357c6df40678f9226fc20383c91b2236fc4cd8d690396297a00ec68710721ec44198137052a07ec00e87270f8a1c2c1db82c305ba0c3a032c687107225dc41889bf0c160b8c03083cb079a281c61a8493148e0404545401f87960f3400f406384e61d642a1401f803a1c9c3d2870b058e007a030c687107225dc41889bf1c5a182c41989d507661f243be8137052a266c0fd82e712820fac03781570446366a02dc0c316f6029202bc4e70c162502029c10b07f10136001890d179e253a021c2cf199901060818195023203240194035823e046470c8fc0806303240878118805b401c4934025825a389a00dc21b02ae20cc41c82950e3a058c6a440158d1220cc3be873301190016087803280070114001802505a632840018025002a02e443d8933000a019c02780079fca032a002c0030172001c499801b0a7a21ec00a802515de00c40168ca905a60b5c3468833107220f43be882112ee1c8444a81f704aa082402783dd0862038c61c80650bde258c2778d510312360c1e88004806332a448d88b9122607dc12a8689033220cc0278cf100ce00c2016cca912662b2c45888fb11f209540cc8d51009e0f2403388d6804b006c0018025005a002c01a8c0e807f13ec3138593017e33ec0a340258172001c499802d113a009444b8689107220840204025807e006a00ac003004a0b4c65086c10006006c01280b9000e24cc05b82d70d1a20c400a82d308620ba2018c3c911bd00960018ca70172000c499801b006200b43608ecb046e21ec021859b119223344658bf10ec213bc1c8883310720ebc404882112ee062401289628087177c2cd8ecb081a1a3441887c90086013433f897d00a60f7c6178caf1e39014e28e8af2809b236c46f808711b9010e29e84751d2e01f4489402d8036051400140258b3627742bd80d3101d00860fc80628037000c2e980788007000c02240058e1e0222001c89f000602e4499887b0d1220cc3be87f11129000e0228003003600140a180a90cfe3b2c09081a0800b02e400389330036000c765887b0a7a1a2441988390fea1e2c404882112ee001444f8021017a013478d80a7005a153420688cd016623240d68515011e05440dc4021800a02e400389330036000c765887b0a7a00940268689107225dc01680210d1220e44bb8821005a2294020c8a1160a35ea016c7dd038900960018ecb0172001c49988970d1220ec452889d01622182010c8cd119602cc0ac88c8800b227c05c80071266006c001800507fe02f41cb802102b6352a010cecb0d1220cc3fa887b014e00842068ae91199008603b88fc800b000c4b680b9000621ec00389331d961a2441d87ef107220844f6801b0a7a001420d805708e6225c452889d11463e9461480c0800b1a2441d87ef106608dc29e8021004a231446688cb10ca3714717819718720c7c00282c6804b009427488a2804b14f411b8021114a1a2441d87ef10661fd40168025114621840cb812b01a1009634488330efa024440488fb03561f74435879f1c5e0f440a8817b04d2014c07d40218d1220ec3f7883310121df43fa866d03f207ec44b88a5113a228c7d28861005a03d46e286e708c605ea00dc01b0089007e0a88df8800b0f440a880048037227c001801b000e0b5c05c8041004a22741828021001e0f6c0c9801e8043000c29e80b910f63b2c4518fa502b2228200dc041000e0b5c05c893300060084012889d1d9625b444f868b1062392400d88a3001e010c0994041800600fe76588a4804b0094022402d8b6229ca012c007000602e44998021113a226476588a500fa225a010c00703b5000e05c8003112a001c651400d81fe044a001c8ab008a02e44998723001a00c423c80210006105c00380b913a21b2413a85ed004a00fc01640259f8a36344d18c771a1a093a001c00d000e227400380b912660b5c3458831137e063c0ea81cb0d8e1f24419878b046e0084182887b113e22641e48b6903660a544f2802b1032000c2b786bf015a18f4020860e80072c3445183c902ee000c012404189ce011a012c3391ba9003601080070172010401f800d082e03bc626400d800e0104012800d006100fe218803e801b001c16b80b912661a2c41d87ef106226fc01083050d92228c2f88607000e1ab400687c10fb601b4658811d025605840be88608063001c44e402588e604640618160804322ac0228021006202e40038933004a1c8c5dd4025926611e456588f7116222140eb82550d1220cc418883d0f0e26fc390824117e60a7c05a84491b9231d45f24021808a00c405c8021004a11cc02d887f17fe22b202dc007017200c4010802508e622741e1840d148d00c601888aa809b106c0c94031800e010402280b912661c8c026802100623f1408d8c0280af1a047e383f905f2052c6fa4031809a02e40038031113a24cc05e868b107620c44df87ef10661fd4451887b113e225c614854d02ca21840938726809b001c0e880319156001c02080310089010635f8e1d015900c6003803107fe02f401fc0cf07b500c6003803107be33440bc81608063001c01080b9113a21ec06780b9004a11cc08181b707c6227c4518897017224cc3458831137e1b2430384e91076) (ReplayFast.packedGroup 6 0x394c297887b064e2dcc2f481c71a29014603a85ed0d921b2c23c827500b6093a026c0c30369011e00280448007000c5e6404180063f5201dc003012500e60018890805b000c43b40298006245a00fc0031259007600188d08033000c4714015800622f2009c931129e16d400987df03de0db2006c9d514c2253c1b380010f161df4418883d13da26fc3e487210b4e366449d869b12921ccc3db87c70fa21d742de80191c4e06a4236812d00a2102c1554005913e000c002800d002a14f400e891711f2118456389130016020200ec06f001a007c00a887b0052007447e40298a7a1a2441989d50c9e229200fc015001621ec29e800d0d1220cc03789d5179e2d6418088fa802b0014450800d1156000c3448831137e20e44bb883313aa1fd4273801f1122221400a8a19142e015a00fc06f003e1a24419877d04e6150c0ab806c803f1a2441989d509ce1fd400a8831137e20e44bb89ed00ae09fc2d3400f8f3e26a40148020801b001425e800d0a7a21ec00f800f0d1220cc3fa89d50efa01bc4fa801d0766253c2dc872b04d6055c4d982c5040e10a401082c31199003e002800d10f6003c037401f8006245c00f8003122e003e005800e803b139c344883313aa0ecc3fa85af158e08146dc86b30ee205440738149014100562dd86b3034e1452006c87b001a001425e8689106620c43fa89d50efa1f241d980151232139c0ab8d5d1b7209ac53082c5040e01b41ff8415085219bc3ef88e511a6269400e4015801a005443d401f9246244a00ac0050d1220cc41e8721106226fc41c89771142007c20a8014803f0f944ea83b302ae00541ff842d16f2015c00f80f910cd007e2738065003e018200ac77d0fea055c16240138d1220c44df835f0e4e09bc181400f979e3c6c541400d8006001448b84e7125a3f4444884bd0d12020c4198839106220f43fa877d0e3a25dc4df8721136638b4305800f001a249435c8a0904ca270415281050a620052006c0030ade245c7e889b306ca139c3058e2d0b36224425e863d001a22f4009893b091e238c08580a50231004e39e88130b7e099c0f48e271b4201540428174801b00346238c42801f000c48b87f513660d94273892d0c1638b46a1813f123e27043658cd50b521674082804700762892002c003001e2434002887b00263dfc001800b12122434344813d106620f445989d50e421acc780859b04ea352c01c4013801e21ec344883313aa0132007c06f000a21ec34488330fea1df40ab800f0589003612f8c54800b000c43d8005001a24b4491890e801b01bc00980050c7a21ec5d68689106620e4418883b13aa20844df87ef19ba00b402c807311ee22cc5b989e3001a231c1d881e500ee1ac4234804080ef166c2da807a801b1a2441889bf001a01dc3668f3904ea0454127407b8eea03c4044407788e62c24793407390f60014491806e80b3000c016887b000a01bc344883313aa337441c88210fea18f47ad807700e62dcc234872b0f46016448381730c6d01663448831137e278c41989d516e6337441d87ef10721c743fa815702e22d1c020c775076210342428386805b01bc009800510f612f401686891066275431e8bad11ea22cc01880890b36253a016c0030d1220cc4ea8cdd0fea18f47ad8f6700e609cc0508f2106c626ec1668c6a8027004c002887b1246227a00dc5b508ca2af2009c0030026234448680050c7a1a2441889bf10721c7441088330efa1fd422e887b0a563f440e7807f01ea24c424780591a921cdc2d88765026a058a009c00510f61a2422e8833106220f44ea89bf0e42004c4fa8cdd124607bc1cc8f7f01ee119449887748027000c0028689106226fc41c871d10661df422e830510f614ac4868fd1126207bc247873702ea1ccc4a487250eca004c0288c75011a19bc00d4005800621ec016892d000a240c02088d3050620cc3fa89d50efa2dcc001892d121e0ecc0ab8d5d1b2e1cac0108b3c80830c14001802d000a240c4878927125a21ec0ab868910661fd44ea83b316e6357439587a300822d1a002c00300f600b44878927125a001443d408b806202260c0825280e31a2c4f685a6805b00b444f404181260222016c00300f621ec0388925005a1a240ab826b1c7620cc41c88310a86166c5e785bb0b721fd44ea877d0e3a26fc3e4806d1a960b14624820702e21f7c395804107fe37e40108c15129a237a038c00300f621ec038809300de130c044c59b179e140430a85930b2206142ac8e791a5a0d52043c09516b501c643d806f000b130c25e859b179e16ec2dc80051b9e3f942a180630fbd001630a8181031a352c038800502d1019e44b8067113101f63e489bf079212246df89e51336126c52f407b80f6227a02ac01902a607a44d7820d054607ec0968eaf00a901ae3e489bf080e0f2403581b31b2101ee001887b00f624b471d8003125a1a2441989d507661fd46ae89f50e561df40ab826b058a2984287820708c2145c0108903058610a4469407b90f601ec261806e80f3123c03c407b90f601bc2dc85bb0d1220cc41889ed13aa1df43c58001137e27d438887270eaa09ac0d2848f04fa252424689c1070a055c5478207066219bc228406f800622a201dc689106226fc247883d0e4220cc3c5877d0fea01bc03d82690a1e2a3c10385170076035c06e866f03f2))) (q (q (ReplayFast.packedGroup 5 0x14cc1388dc6801b18f4135800d11b62324011868b019a2114418846700fa01ac02e400d897a143431e800d01b201fc0128688801b09ac34580cd108a20cc41c8831107a27b4012846508ce1df43d889bf0e42340c34d835f06ea1e843e08727001a0edc0d48e27118208340428b74804b20cc418883d13aa26fc39089f514c2253c247869b06be11943ae80250e4d0076455887b003a2282013c9ef0349007601d8415008e000c286863d00de1a24419883113da27543be89bf13ea09ac530894f0d3611941ba83db1b8e013c0a9820c80231784008815f19b614d200cc0290032007400ac40715f23852003c03b013a011a001c045008e000c01d800700623b942a884f9004e00cc61d802d002a030c64e402d8146047a013c55109f2043408c85d50186179a00ac5510bae01240b381cd0499001e001803b008e005400f8893117e0004419800711ca3aec0138878802b21ec001852b0076011c31e80350072006400a804104aa32f45dc8aed127607dc4f4803717e60a7c0f18dc91d8e009c016840b0d1620cc3be8581164a341404c4039806a00ec00180471b9e009c01c803d81b2406442240399952011a013c02718b100d601d8035002a09540fb8199009e34ca01ac03b0006011c27c8551006a042c34083c300e20ffc0298d0d023100d634084210daa15cc029400d801a20ca001c0450076011c04e84bd0006246400f889311a609ac2a18689106620e4418883d13aa00044bb87c90e42253c1b38035007223944908407028203cc2d687df00c6132c33781b30f1d000e01d8047000600d43448831137e00e401e8fc512fa11cc4398119008605a201cc03509f600f433a4035813a1054699810b006a015408f80571c320d0c04383f6806b10540858034800700ec023809d097a143431e80070d1220cc418883d13aa1e1c4df8721000600e443e888110fe373c78386b3127609ec2038d6b06ce132c034829c800720f43908831137e20e43d888330efa000c026856f00b1000e014801d003200540208003050224ec5f984071b3229940b7812480b320cc00088b5001a22ba003c03b1a66013c003887a80af175c076865880ab10540858873006901364198839000225dc45a88ad115e05ac51688b68077011444e804d0076011c6548055003e224c4698461081a033202ac05500dd0136023803b0aa213e461d806f00aa068c026899080ab011c01d8c3b00aa0b5c43d805f1145015602382990075014602e898f0e4d01362a884f9009a149201dc045115622746518895008e1a2401d8831137e01440378831137e3f1445188a11066275404b8831137e20e44bb84ef0c02) (ReplayFast.packedGroup 4 0x27400880030dee21ec005853d0d8a000411b82770336228c21680df002e026c3458833106220f44ea87c90e4227d4028878d04d6253c1098873015604e408e83cf053e0a8c44c81b3037a0a12000c00d008e0044001887b001614f46e78015013a000200ac09d002900063458845106620e441889d5000225dc3e489f5116a22dc45688af00ba0b8c4d28b671d9a122c3994015805e0052008c00d00061bdc1b7400d80de000c29e8c271066275404f400781b213bc346883910621c743d889770f9222641e489a92016122c430889705c60042001c00d008e001c2a884f90a56000c01d863d1952026c007801901a6264200cc0191155003e6548017001d006602280d903b220cc41889d5137e21ec03780670bd201e4028400f803204bc00740198aa213e42168ddf02622642007cca9002e10b42a884f91322003c08b80e8802b2634456400d808e001c01d8681082a003425183f90212003e32c8c58801b154420a86d702fe1a0452a8c590bae3f9c6994007808a000c01d8047003a001c007800d1126222443f80151101003e00c801e801b143431e800d12322394469826b07920b8c20382010a8621144198839106220f4232846713aa1df44bb87c90e422694531848b00461cdc4a4802b0e661c4440c805d04e2003a011c26b0282)) (q (ReplayFast.packedGroup 3 0x33744a787110e5600343af801100261b7c10381ef190a0a8c07b8eb90259004e33680210ffa14ba008c009000a001c43d800f17e220cc4ea8f77047a228a003c045115601bc43d8007097a003c450826b00122fc40f68543106620c441e89d5137e1c84009400f80022292006c329029e03843884007808a01bc00088ab126621ec4528689106620c44ea89bf19ba3b0444e8b73090a24c4003400b99ba2dcc003c9e31292339c388400388ba006c3ba4001801201140068011000201bc0018047009609646e7803d008e026c007400180de0034001853d0022011c04e80010c7a002c25e88a3000e2282000c00d008e) (q (ReplayFast.packedGroup 2 0xc4198831107a27544df8721129e3ddc50a89310b36228c005808b1139003649980050532001a004c6c5078624cc013400384d624cc3448543106620c441e846713aa26fc3908cdd142a24c40014007808a01bc450800f000e21ec13580090a7a2fc400d8543106620e441e846108ce27543be89770e42) (ReplayFast.packedGroup 1 0xb9008a21ec0378003000e0034499800519520004344883313aa253c2cd803f1f79000e4558009001e09ac49980070d12)))))))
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
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H3_R1_H3_R1_H1_R1_H2_R1_H2_R1_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1.H1 := by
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
  have Z18 := (m.lowC 0 0 [1, 2, 4, 8, 16, 32] (by decide))
  have Z31 := (m.upC 0 1 [8, 16] (by decide))
  have Z32 := (m.upC 0 1 [8, 32] (by decide))
  have Z33 := (m.upC 0 1 [16, 32] (by decide))
  have Z34 := (m.lowC 0 1 [1, 2, 4, 8, 16, 32] (by decide))
  have Z141 := (m.sepC 3 (by decide))
  have Z161 := (m.upC 3 0 [11, 19, 35] (by decide))
  have Z163 := (m.lowC 3 0 [2, 1, 7, 11, 35] (by decide))
  have Z188 := (m.lowC 3 1 [2, 1, 7, 11, 19] (by decide))
  have Z190 := (m.lowC 3 1 [2, 1, 7, 19, 35] (by decide))
  have Z247 := (m.pinC 5 0 (by decide))
  have Z248 := (m.pinC 5 1 (by decide))
  have Z261 := (m.upC 5 0 [13, 21] (by decide))
  have Z263 := (m.upC 5 0 [21, 37] (by decide))
  have Z264 := (m.lowC 5 0 [4, 7, 1, 13, 21, 37] (by decide))
  have Z277 := (m.upC 5 1 [13, 21] (by decide))
  have Z278 := (m.upC 5 1 [13, 37] (by decide))
  have Z279 := (m.upC 5 1 [21, 37] (by decide))
  have Z280 := (m.lowC 5 1 [4, 7, 1, 13, 21, 37] (by decide))
  have Z281 := (m.pinC 6 0 (by decide))
  have Z282 := (m.pinC 6 1 (by decide))
  have Z295 := (m.upC 6 0 [14, 22] (by decide))
  have Z296 := (m.upC 6 0 [14, 38] (by decide))
  have Z298 := (m.lowC 6 0 [7, 4, 2, 14, 22, 38] (by decide))
  have Z311 := (m.upC 6 1 [14, 22] (by decide))
  have Z312 := (m.upC 6 1 [14, 38] (by decide))
  have Z313 := (m.upC 6 1 [22, 38] (by decide))
  have Z314 := (m.lowC 6 1 [7, 4, 2, 14, 22, 38] (by decide))
  have Z368 := (m.sepC 8 (by decide))
  have Z370 := (m.upC 8 0 [9, 10, 0] (by decide))
  have Z373 := (m.upC 8 0 [9, 12, 0] (by decide))
  have Z376 := (m.upC 8 0 [9, 0, 24] (by decide))
  have Z377 := (m.upC 8 0 [9, 0, 40] (by decide))
  have Z379 := (m.upC 8 0 [10, 12, 0] (by decide))
  have Z382 := (m.upC 8 0 [10, 0, 24] (by decide))
  have Z383 := (m.upC 8 0 [10, 0, 40] (by decide))
  have Z385 := (m.upC 8 0 [12, 0, 24] (by decide))
  have Z396 := (m.upC 8 1 [9, 10, 0] (by decide))
  have Z399 := (m.upC 8 1 [9, 12, 0] (by decide))
  have Z405 := (m.upC 8 1 [10, 12, 0] (by decide))
  have Z417 := (m.lowC 8 1 [9, 10, 12, 24, 40] (by decide))
  have Z421 := (m.sepC 9 (by decide))
  have Z424 := (m.upC 9 0 [8, 11, 25] (by decide))
  have Z433 := (m.upC 9 0 [11, 13, 25] (by decide))
  have Z443 := (m.lowC 9 0 [8, 11, 13, 1, 41] (by decide))
  have Z446 := (m.lowC 9 0 [8, 13, 1, 25, 41] (by decide))
  have Z450 := (m.upC 9 1 [8, 11, 25] (by decide))
  have Z451 := (m.upC 9 1 [8, 11, 41] (by decide))
  have Z454 := (m.upC 9 1 [8, 13, 41] (by decide))
  have Z457 := (m.upC 9 1 [8, 25, 41] (by decide))
  have Z460 := (m.upC 9 1 [11, 13, 41] (by decide))
  have Z463 := (m.upC 9 1 [11, 25, 41] (by decide))
  have Z466 := (m.upC 9 1 [13, 25, 41] (by decide))
  have Z468 := (m.lowC 9 1 [8, 11, 13, 1, 25] (by decide))
  have Z474 := (m.sepC 10 (by decide))
  have Z478 := (m.upC 10 0 [11, 8, 42] (by decide))
  have Z481 := (m.upC 10 0 [11, 14, 42] (by decide))
  have Z495 := (m.lowC 10 0 [11, 8, 14, 2, 26] (by decide))
  have Z500 := (m.lowC 10 0 [8, 14, 2, 26, 42] (by decide))
  have Z504 := (m.upC 10 1 [11, 8, 42] (by decide))
  have Z507 := (m.upC 10 1 [11, 14, 42] (by decide))
  have Z521 := (m.lowC 10 1 [11, 8, 14, 2, 26] (by decide))
  have Z524 := (m.lowC 10 1 [11, 8, 2, 26, 42] (by decide))
  have Z525 := (m.lowC 10 1 [11, 14, 2, 26, 42] (by decide))
  have Z526 := (m.lowC 10 1 [8, 14, 2, 26, 42] (by decide))
  have Z527 := (m.sepC 11 (by decide))
  have Z529 := (m.upC 11 0 [10, 9, 3] (by decide))
  have Z532 := (m.upC 11 0 [10, 15, 3] (by decide))
  have Z538 := (m.upC 11 0 [9, 15, 3] (by decide))
  have Z540 := (m.upC 11 0 [9, 15, 43] (by decide))
  have Z548 := (m.lowC 11 0 [10, 9, 15, 3, 27] (by decide))
  have Z549 := (m.lowC 11 0 [10, 9, 15, 3, 43] (by decide))
  have Z550 := (m.lowC 11 0 [10, 9, 15, 27, 43] (by decide))
  have Z551 := (m.lowC 11 0 [10, 9, 3, 27, 43] (by decide))
  have Z552 := (m.lowC 11 0 [10, 15, 3, 27, 43] (by decide))
  have Z553 := (m.lowC 11 0 [9, 15, 3, 27, 43] (by decide))
  have Z554 := (m.upC 11 1 [10, 9, 15] (by decide))
  have Z556 := (m.upC 11 1 [10, 9, 27] (by decide))
  have Z559 := (m.upC 11 1 [10, 15, 27] (by decide))
  have Z560 := (m.upC 11 1 [10, 15, 43] (by decide))
  have Z564 := (m.upC 11 1 [9, 15, 3] (by decide))
  have Z566 := (m.upC 11 1 [9, 15, 43] (by decide))
  have Z567 := (m.upC 11 1 [9, 3, 27] (by decide))
  have Z574 := (m.lowC 11 1 [10, 9, 15, 3, 27] (by decide))
  have Z575 := (m.lowC 11 1 [10, 9, 15, 3, 43] (by decide))
  have Z576 := (m.lowC 11 1 [10, 9, 15, 27, 43] (by decide))
  have Z577 := (m.lowC 11 1 [10, 9, 3, 27, 43] (by decide))
  have Z578 := (m.lowC 11 1 [10, 15, 3, 27, 43] (by decide))
  have Z579 := (m.lowC 11 1 [9, 15, 3, 27, 43] (by decide))
  have Z580 := (m.sepC 12 (by decide))
  have Z587 := (m.upC 12 0 [13, 8, 44] (by decide))
  have Z590 := (m.upC 12 0 [13, 28, 44] (by decide))
  have Z599 := (m.upC 12 0 [8, 28, 44] (by decide))
  have Z601 := (m.lowC 12 0 [13, 14, 8, 4, 28] (by decide))
  have Z602 := (m.lowC 12 0 [13, 14, 8, 4, 44] (by decide))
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
  have Z661 := (m.upC 13 1 [12, 15, 5] (by decide))
  have Z664 := (m.upC 13 1 [12, 9, 5] (by decide))
  have Z670 := (m.upC 13 1 [15, 9, 5] (by decide))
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
  have Z745 := (m.upC 15 0 [14, 11, 31] (by decide))
  have Z746 := (m.upC 15 0 [14, 11, 47] (by decide))
  have Z749 := (m.upC 15 0 [14, 31, 47] (by decide))
  have Z751 := (m.upC 15 0 [13, 11, 31] (by decide))
  have Z752 := (m.upC 15 0 [13, 11, 47] (by decide))
  have Z755 := (m.upC 15 0 [13, 31, 47] (by decide))
  have Z758 := (m.upC 15 0 [11, 31, 47] (by decide))
  have Z761 := (m.lowC 15 0 [14, 13, 11, 7, 47] (by decide))
  have Z772 := (m.upC 15 1 [14, 11, 47] (by decide))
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
  have Z830 := (m.upC 16 1 [18, 20, 0] (by decide))
  have Z834 := (m.upC 16 1 [18, 0, 48] (by decide))
  have Z837 := (m.upC 16 1 [20, 0, 48] (by decide))
  have Z840 := (m.lowC 16 1 [17, 18, 20, 24, 48] (by decide))
  have Z847 := (m.upC 17 0 [16, 19, 25] (by decide))
  have Z849 := (m.upC 17 0 [16, 19, 49] (by decide))
  have Z854 := (m.upC 17 0 [16, 25, 49] (by decide))
  have Z856 := (m.upC 17 0 [19, 21, 25] (by decide))
  have Z858 := (m.upC 17 0 [19, 21, 49] (by decide))
  have Z860 := (m.upC 17 0 [19, 25, 49] (by decide))
  have Z863 := (m.upC 17 0 [21, 25, 49] (by decide))
  have Z898 := (m.sepC 18 (by decide))
  have Z902 := (m.upC 18 0 [19, 16, 50] (by decide))
  have Z905 := (m.upC 18 0 [19, 22, 50] (by decide))
  have Z911 := (m.upC 18 0 [16, 22, 50] (by decide))
  have Z924 := (m.lowC 18 0 [16, 22, 26, 2, 50] (by decide))
  have Z937 := (m.upC 18 1 [16, 22, 50] (by decide))
  have Z945 := (m.lowC 18 1 [19, 16, 22, 26, 2] (by decide))
  have Z948 := (m.lowC 18 1 [19, 16, 26, 2, 50] (by decide))
  have Z949 := (m.lowC 18 1 [19, 22, 26, 2, 50] (by decide))
  have Z952 := (m.upC 19 0 [18, 17, 23] (by decide))
  have Z963 := (m.upC 19 0 [17, 23, 3] (by decide))
  have Z973 := (m.lowC 19 0 [18, 17, 23, 27, 51] (by decide))
  have Z976 := (m.lowC 19 0 [18, 23, 27, 3, 51] (by decide))
  have Z977 := (m.lowC 19 0 [17, 23, 27, 3, 51] (by decide))
  have Z1004 := (m.sepC 20 (by decide))
  have Z1013 := (m.upC 20 0 [21, 28, 52] (by decide))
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
  have Z1055 := (m.lowC 20 1 [21, 16, 28, 4, 52] (by decide))
  have Z1056 := (m.lowC 20 1 [22, 16, 28, 4, 52] (by decide))
  have Z1057 := (m.sepC 21 (by decide))
  have Z1060 := (m.upC 21 0 [20, 23, 5] (by decide))
  have Z1063 := (m.upC 21 0 [20, 17, 5] (by decide))
  have Z1067 := (m.upC 21 0 [20, 5, 53] (by decide))
  have Z1071 := (m.upC 21 0 [23, 29, 5] (by decide))
  have Z1073 := (m.upC 21 0 [23, 5, 53] (by decide))
  have Z1074 := (m.upC 21 0 [17, 29, 5] (by decide))
  have Z1076 := (m.upC 21 0 [17, 5, 53] (by decide))
  have Z1077 := (m.upC 21 0 [29, 5, 53] (by decide))
  have Z1079 := (m.lowC 21 0 [20, 23, 17, 29, 53] (by decide))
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
  have Z1193 := (m.upC 23 1 [22, 21, 55] (by decide))
  have Z1210 := (m.lowC 23 1 [22, 21, 19, 31, 7] (by decide))
  have Z1214 := (m.lowC 23 1 [22, 19, 31, 7, 55] (by decide))
  have Z1223 := (m.upC 24 0 [25, 28, 56] (by decide))
  have Z1225 := (m.upC 24 0 [25, 16, 56] (by decide))
  have Z1226 := (m.upC 24 0 [25, 8, 56] (by decide))
  have Z1234 := (m.upC 24 0 [28, 16, 56] (by decide))
  have Z1235 := (m.upC 24 0 [28, 8, 56] (by decide))
  have Z1237 := (m.lowC 24 0 [25, 26, 28, 16, 8] (by decide))
  have Z1269 := (m.sepC 25 (by decide))
  have Z1274 := (m.upC 25 0 [24, 29, 17] (by decide))
  have Z1291 := (m.lowC 25 0 [24, 27, 29, 17, 57] (by decide))
  have Z1292 := (m.lowC 25 0 [24, 27, 29, 9, 57] (by decide))
  have Z1293 := (m.lowC 25 0 [24, 27, 17, 9, 57] (by decide))
  have Z1295 := (m.lowC 25 0 [27, 29, 17, 9, 57] (by decide))
  have Z1316 := (m.lowC 25 1 [24, 27, 29, 17, 9] (by decide))
  have Z1317 := (m.lowC 25 1 [24, 27, 29, 17, 57] (by decide))
  have Z1318 := (m.lowC 25 1 [24, 27, 29, 9, 57] (by decide))
  have Z1319 := (m.lowC 25 1 [24, 27, 17, 9, 57] (by decide))
  have Z1320 := (m.lowC 25 1 [24, 29, 17, 9, 57] (by decide))
  have Z1375 := (m.sepC 27 (by decide))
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
  have Z1430 := (m.upC 28 0 [29, 30, 20] (by decide))
  have Z1434 := (m.upC 28 0 [29, 24, 12] (by decide))
  have Z1440 := (m.upC 28 0 [30, 24, 12] (by decide))
  have Z1450 := (m.lowC 28 0 [29, 30, 24, 20, 60] (by decide))
  have Z1451 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
  have Z1452 := (m.lowC 28 0 [29, 30, 20, 12, 60] (by decide))
  have Z1453 := (m.lowC 28 0 [29, 24, 20, 12, 60] (by decide))
  have Z1454 := (m.lowC 28 0 [30, 24, 20, 12, 60] (by decide))
  have Z1468 := (m.upC 28 1 [30, 20, 12] (by decide))
  have Z1475 := (m.lowC 28 1 [29, 30, 24, 20, 12] (by decide))
  have Z1476 := (m.lowC 28 1 [29, 30, 24, 20, 60] (by decide))
  have Z1477 := (m.lowC 28 1 [29, 30, 24, 12, 60] (by decide))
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
  have Z1534 := (m.sepC 30 (by decide))
  have Z1536 := (m.upC 30 0 [31, 28, 22] (by decide))
  have Z1537 := (m.upC 30 0 [31, 28, 14] (by decide))
  have Z1538 := (m.upC 30 0 [31, 28, 62] (by decide))
  have Z1543 := (m.upC 30 0 [31, 22, 62] (by decide))
  have Z1544 := (m.upC 30 0 [31, 14, 62] (by decide))
  have Z1549 := (m.upC 30 0 [28, 22, 62] (by decide))
  have Z1550 := (m.upC 30 0 [28, 14, 62] (by decide))
  have Z1560 := (m.lowC 30 0 [28, 26, 22, 14, 62] (by decide))
  have Z1575 := (m.upC 30 1 [28, 22, 62] (by decide))
  have Z1576 := (m.upC 30 1 [28, 14, 62] (by decide))
  have Z1581 := (m.lowC 30 1 [31, 28, 26, 22, 14] (by decide))
  have Z1582 := (m.lowC 30 1 [31, 28, 26, 22, 62] (by decide))
  have Z1583 := (m.lowC 30 1 [31, 28, 26, 14, 62] (by decide))
  have Z1584 := (m.lowC 30 1 [31, 28, 22, 14, 62] (by decide))
  have Z1585 := (m.lowC 30 1 [31, 26, 22, 14, 62] (by decide))
  have Z1589 := (m.upC 31 0 [30, 29, 23] (by decide))
  have Z1590 := (m.upC 31 0 [30, 29, 15] (by decide))
  have Z1595 := (m.upC 31 0 [30, 23, 15] (by decide))
  have Z1601 := (m.upC 31 0 [29, 23, 15] (by decide))
  have Z1609 := (m.lowC 31 0 [30, 29, 27, 23, 63] (by decide))
  have Z1610 := (m.lowC 31 0 [30, 29, 27, 15, 63] (by decide))
  have Z1612 := (m.lowC 31 0 [30, 27, 23, 15, 63] (by decide))
  have Z1613 := (m.lowC 31 0 [29, 27, 23, 15, 63] (by decide))
  have Z1644 := (m.upC 32 0 [33, 34, 0] (by decide))
  have Z1647 := (m.upC 32 0 [33, 36, 0] (by decide))
  have Z1649 := (m.upC 32 0 [33, 40, 0] (by decide))
  have Z1653 := (m.upC 32 0 [34, 36, 0] (by decide))
  have Z1655 := (m.upC 32 0 [34, 40, 0] (by decide))
  have Z1656 := (m.upC 32 0 [34, 48, 0] (by decide))
  have Z1659 := (m.upC 32 0 [36, 48, 0] (by decide))
  have Z1670 := (m.upC 32 1 [33, 34, 0] (by decide))
  have Z1673 := (m.upC 32 1 [33, 36, 0] (by decide))
  have Z1676 := (m.upC 32 1 [33, 48, 0] (by decide))
  have Z1679 := (m.upC 32 1 [34, 36, 0] (by decide))
  have Z1682 := (m.upC 32 1 [34, 48, 0] (by decide))
  have Z1685 := (m.upC 32 1 [36, 48, 0] (by decide))
  have Z1687 := (m.lowC 32 1 [33, 34, 36, 40, 48] (by decide))
  have Z1693 := (m.sepC 33 (by decide))
  have Z1696 := (m.upC 33 0 [32, 35, 49] (by decide))
  have Z1705 := (m.upC 33 0 [35, 37, 49] (by decide))
  have Z1715 := (m.lowC 33 0 [32, 35, 37, 41, 1] (by decide))
  have Z1718 := (m.lowC 33 0 [32, 37, 41, 49, 1] (by decide))
  have Z1721 := (m.upC 33 1 [32, 35, 41] (by decide))
  have Z1724 := (m.upC 33 1 [32, 37, 41] (by decide))
  have Z1727 := (m.upC 33 1 [32, 41, 49] (by decide))
  have Z1730 := (m.upC 33 1 [35, 37, 41] (by decide))
  have Z1733 := (m.upC 33 1 [35, 41, 49] (by decide))
  have Z1736 := (m.upC 33 1 [37, 41, 49] (by decide))
  have Z1742 := (m.lowC 33 1 [32, 35, 37, 49, 1] (by decide))
  have Z1746 := (m.sepC 34 (by decide))
  have Z1748 := (m.upC 34 0 [35, 32, 42] (by decide))
  have Z1749 := (m.upC 34 0 [35, 32, 50] (by decide))
  have Z1751 := (m.upC 34 0 [35, 38, 42] (by decide))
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
  have Z1786 := (m.upC 34 1 [32, 42, 50] (by decide))
  have Z1789 := (m.upC 34 1 [38, 42, 50] (by decide))
  have Z1794 := (m.lowC 34 1 [35, 32, 38, 42, 2] (by decide))
  have Z1795 := (m.lowC 34 1 [35, 32, 38, 50, 2] (by decide))
  have Z1797 := (m.lowC 34 1 [35, 38, 42, 50, 2] (by decide))
  have Z1798 := (m.lowC 34 1 [32, 38, 42, 50, 2] (by decide))
  have Z1799 := (m.sepC 35 (by decide))
  have Z1800 := (m.upC 35 0 [34, 33, 39] (by decide))
  have Z1806 := (m.upC 35 0 [34, 39, 3] (by decide))
  have Z1810 := (m.upC 35 0 [33, 39, 43] (by decide))
  have Z1812 := (m.upC 35 0 [33, 39, 3] (by decide))
  have Z1820 := (m.lowC 35 0 [34, 33, 39, 43, 51] (by decide))
  have Z1823 := (m.lowC 35 0 [34, 33, 43, 51, 3] (by decide))
  have Z1824 := (m.lowC 35 0 [34, 39, 43, 51, 3] (by decide))
  have Z1825 := (m.lowC 35 0 [33, 39, 43, 51, 3] (by decide))
  have Z1827 := (m.upC 35 1 [34, 33, 43] (by decide))
  have Z1828 := (m.upC 35 1 [34, 33, 51] (by decide))
  have Z1830 := (m.upC 35 1 [34, 39, 43] (by decide))
  have Z1833 := (m.upC 35 1 [34, 43, 51] (by decide))
  have Z1836 := (m.upC 35 1 [33, 39, 43] (by decide))
  have Z1837 := (m.upC 35 1 [33, 39, 51] (by decide))
  have Z1838 := (m.upC 35 1 [33, 39, 3] (by decide))
  have Z1839 := (m.upC 35 1 [33, 43, 51] (by decide))
  have Z1841 := (m.upC 35 1 [33, 51, 3] (by decide))
  have Z1847 := (m.lowC 35 1 [34, 33, 39, 43, 3] (by decide))
  have Z1848 := (m.lowC 35 1 [34, 33, 39, 51, 3] (by decide))
  have Z1849 := (m.lowC 35 1 [34, 33, 43, 51, 3] (by decide))
  have Z1850 := (m.lowC 35 1 [34, 39, 43, 51, 3] (by decide))
  have Z1851 := (m.lowC 35 1 [33, 39, 43, 51, 3] (by decide))
  have Z1852 := (m.sepC 36 (by decide))
  have Z1860 := (m.upC 36 0 [37, 44, 52] (by decide))
  have Z1866 := (m.upC 36 0 [38, 44, 52] (by decide))
  have Z1869 := (m.upC 36 0 [32, 44, 52] (by decide))
  have Z1874 := (m.lowC 36 0 [37, 38, 32, 44, 4] (by decide))
  have Z1875 := (m.lowC 36 0 [37, 38, 32, 52, 4] (by decide))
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
  have Z1905 := (m.sepC 37 (by decide))
  have Z1912 := (m.upC 37 0 [36, 33, 5] (by decide))
  have Z1914 := (m.upC 37 0 [36, 45, 5] (by decide))
  have Z1915 := (m.upC 37 0 [36, 53, 5] (by decide))
  have Z1918 := (m.upC 37 0 [39, 33, 5] (by decide))
  have Z1920 := (m.upC 37 0 [39, 45, 5] (by decide))
  have Z1921 := (m.upC 37 0 [39, 53, 5] (by decide))
  have Z1923 := (m.upC 37 0 [33, 45, 5] (by decide))
  have Z1924 := (m.upC 37 0 [33, 53, 5] (by decide))
  have Z1925 := (m.upC 37 0 [45, 53, 5] (by decide))
  have Z1935 := (m.upC 37 1 [36, 39, 5] (by decide))
  have Z1938 := (m.upC 37 1 [36, 33, 5] (by decide))
  have Z1941 := (m.upC 37 1 [36, 53, 5] (by decide))
  have Z1944 := (m.upC 37 1 [39, 33, 5] (by decide))
  have Z1947 := (m.upC 37 1 [39, 53, 5] (by decide))
  have Z1950 := (m.upC 37 1 [33, 53, 5] (by decide))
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
  have Z2042 := (m.upC 39 1 [38, 35, 47] (by decide))
  have Z2045 := (m.upC 39 1 [38, 47, 55] (by decide))
  have Z2049 := (m.upC 39 1 [37, 35, 55] (by decide))
  have Z2051 := (m.upC 39 1 [37, 47, 55] (by decide))
  have Z2054 := (m.upC 39 1 [35, 47, 55] (by decide))
  have Z2059 := (m.lowC 39 1 [38, 37, 35, 47, 7] (by decide))
  have Z2060 := (m.lowC 39 1 [38, 37, 35, 55, 7] (by decide))
  have Z2061 := (m.lowC 39 1 [38, 37, 47, 55, 7] (by decide))
  have Z2076 := (m.upC 40 0 [42, 44, 56] (by decide))
  have Z2078 := (m.upC 40 0 [42, 32, 56] (by decide))
  have Z2080 := (m.upC 40 0 [42, 56, 8] (by decide))
  have Z2081 := (m.upC 40 0 [44, 32, 56] (by decide))
  have Z2083 := (m.upC 40 0 [44, 56, 8] (by decide))
  have Z2086 := (m.lowC 40 0 [41, 42, 44, 32, 8] (by decide))
  have Z2117 := (m.sepC 41 (by decide))
  have Z2158 := (m.upC 41 1 [43, 33, 9] (by decide))
  have Z2164 := (m.lowC 41 1 [40, 43, 45, 33, 57] (by decide))
  have Z2165 := (m.lowC 41 1 [40, 43, 45, 33, 9] (by decide))
  have Z2166 := (m.lowC 41 1 [40, 43, 45, 57, 9] (by decide))
  have Z2167 := (m.lowC 41 1 [40, 43, 33, 57, 9] (by decide))
  have Z2168 := (m.lowC 41 1 [40, 45, 33, 57, 9] (by decide))
  have Z2169 := (m.lowC 41 1 [43, 45, 33, 57, 9] (by decide))
  have Z2170 := (m.sepC 42 (by decide))
  have Z2181 := (m.upC 42 0 [40, 46, 34] (by decide))
  have Z2191 := (m.lowC 42 0 [43, 40, 46, 34, 58] (by decide))
  have Z2193 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
  have Z2194 := (m.lowC 42 0 [43, 40, 34, 58, 10] (by decide))
  have Z2195 := (m.lowC 42 0 [43, 46, 34, 58, 10] (by decide))
  have Z2201 := (m.upC 42 1 [43, 46, 34] (by decide))
  have Z2202 := (m.upC 42 1 [43, 46, 58] (by decide))
  have Z2214 := (m.upC 42 1 [46, 34, 10] (by decide))
  have Z2217 := (m.lowC 42 1 [43, 40, 46, 34, 58] (by decide))
  have Z2218 := (m.lowC 42 1 [43, 40, 46, 34, 10] (by decide))
  have Z2219 := (m.lowC 42 1 [43, 40, 46, 58, 10] (by decide))
  have Z2220 := (m.lowC 42 1 [43, 40, 34, 58, 10] (by decide))
  have Z2222 := (m.lowC 42 1 [40, 46, 34, 58, 10] (by decide))
  have Z2223 := (m.sepC 43 (by decide))
  have Z2228 := (m.upC 43 0 [42, 47, 35] (by decide))
  have Z2229 := (m.upC 43 0 [42, 47, 59] (by decide))
  have Z2230 := (m.upC 43 0 [42, 47, 11] (by decide))
  have Z2231 := (m.upC 43 0 [42, 35, 59] (by decide))
  have Z2232 := (m.upC 43 0 [42, 35, 11] (by decide))
  have Z2233 := (m.upC 43 0 [42, 59, 11] (by decide))
  have Z2240 := (m.upC 43 0 [47, 35, 59] (by decide))
  have Z2241 := (m.upC 43 0 [47, 35, 11] (by decide))
  have Z2242 := (m.upC 43 0 [47, 59, 11] (by decide))
  have Z2243 := (m.upC 43 0 [35, 59, 11] (by decide))
  have Z2250 := (m.upC 43 1 [42, 41, 47] (by decide))
  have Z2251 := (m.upC 43 1 [42, 41, 35] (by decide))
  have Z2252 := (m.upC 43 1 [42, 41, 59] (by decide))
  have Z2253 := (m.upC 43 1 [42, 41, 11] (by decide))
  have Z2254 := (m.upC 43 1 [42, 47, 35] (by decide))
  have Z2255 := (m.upC 43 1 [42, 47, 59] (by decide))
  have Z2256 := (m.upC 43 1 [42, 47, 11] (by decide))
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
  have Z2274 := (m.lowC 43 1 [42, 47, 35, 59, 11] (by decide))
  have Z2276 := (m.sepC 44 (by decide))
  have Z2277 := (m.upC 44 0 [45, 46, 40] (by decide))
  have Z2280 := (m.upC 44 0 [45, 46, 12] (by decide))
  have Z2283 := (m.upC 44 0 [45, 40, 12] (by decide))
  have Z2285 := (m.upC 44 0 [45, 36, 12] (by decide))
  have Z2289 := (m.upC 44 0 [46, 40, 12] (by decide))
  have Z2297 := (m.lowC 44 0 [45, 46, 40, 36, 60] (by decide))
  have Z2299 := (m.lowC 44 0 [45, 46, 40, 60, 12] (by decide))
  have Z2301 := (m.lowC 44 0 [45, 40, 36, 60, 12] (by decide))
  have Z2302 := (m.lowC 44 0 [46, 40, 36, 60, 12] (by decide))
  have Z2317 := (m.upC 44 1 [46, 36, 12] (by decide))
  have Z2323 := (m.lowC 44 1 [45, 46, 40, 36, 60] (by decide))
  have Z2325 := (m.lowC 44 1 [45, 46, 40, 60, 12] (by decide))
  have Z2326 := (m.lowC 44 1 [45, 46, 36, 60, 12] (by decide))
  have Z2327 := (m.lowC 44 1 [45, 40, 36, 60, 12] (by decide))
  have Z2328 := (m.lowC 44 1 [46, 40, 36, 60, 12] (by decide))
  have Z2331 := (m.upC 45 0 [44, 47, 37] (by decide))
  have Z2332 := (m.upC 45 0 [44, 47, 61] (by decide))
  have Z2333 := (m.upC 45 0 [44, 47, 13] (by decide))
  have Z2337 := (m.upC 45 0 [44, 37, 61] (by decide))
  have Z2339 := (m.upC 45 0 [44, 61, 13] (by decide))
  have Z2343 := (m.upC 45 0 [47, 37, 61] (by decide))
  have Z2345 := (m.upC 45 0 [47, 61, 13] (by decide))
  have Z2351 := (m.lowC 45 0 [44, 47, 41, 37, 13] (by decide))
  have Z2354 := (m.lowC 45 0 [44, 41, 37, 61, 13] (by decide))
  have Z2355 := (m.lowC 45 0 [47, 41, 37, 61, 13] (by decide))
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
  have Z2430 := (m.lowC 46 1 [47, 44, 42, 38, 14] (by decide))
  have Z2433 := (m.lowC 46 1 [47, 42, 38, 62, 14] (by decide))
  have Z2434 := (m.lowC 46 1 [44, 42, 38, 62, 14] (by decide))
  have Z2435 := (m.sepC 47 (by decide))
  have Z2436 := (m.upC 47 0 [46, 45, 43] (by decide))
  have Z2437 := (m.upC 47 0 [46, 45, 39] (by decide))
  have Z2439 := (m.upC 47 0 [46, 45, 15] (by decide))
  have Z2450 := (m.upC 47 0 [45, 39, 15] (by decide))
  have Z2456 := (m.lowC 47 0 [46, 45, 43, 39, 63] (by decide))
  have Z2458 := (m.lowC 47 0 [46, 45, 43, 63, 15] (by decide))
  have Z2459 := (m.lowC 47 0 [46, 45, 39, 63, 15] (by decide))
  have Z2460 := (m.lowC 47 0 [46, 43, 39, 63, 15] (by decide))
  have Z2461 := (m.lowC 47 0 [45, 43, 39, 63, 15] (by decide))
  have Z2466 := (m.upC 47 1 [46, 43, 39] (by decide))
  have Z2467 := (m.upC 47 1 [46, 43, 63] (by decide))
  have Z2469 := (m.upC 47 1 [46, 39, 63] (by decide))
  have Z2480 := (m.upC 47 1 [43, 63, 15] (by decide))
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
  have Z2548 := (m.upC 49 0 [48, 53, 17] (by decide))
  have Z2560 := (m.upC 49 0 [53, 33, 17] (by decide))
  have Z2562 := (m.lowC 49 0 [48, 51, 53, 57, 33] (by decide))
  have Z2563 := (m.lowC 49 0 [48, 51, 53, 57, 17] (by decide))
  have Z2565 := (m.lowC 49 0 [48, 51, 57, 33, 17] (by decide))
  have Z2567 := (m.lowC 49 0 [51, 53, 57, 33, 17] (by decide))
  have Z2570 := (m.upC 49 1 [48, 51, 33] (by decide))
  have Z2573 := (m.upC 49 1 [48, 53, 33] (by decide))
  have Z2579 := (m.upC 49 1 [51, 53, 33] (by decide))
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
  have Z2621 := (m.upC 50 1 [51, 48, 54] (by decide))
  have Z2623 := (m.upC 50 1 [51, 48, 34] (by decide))
  have Z2624 := (m.upC 50 1 [51, 48, 18] (by decide))
  have Z2625 := (m.upC 50 1 [51, 54, 58] (by decide))
  have Z2629 := (m.upC 50 1 [51, 58, 18] (by decide))
  have Z2630 := (m.upC 50 1 [51, 34, 18] (by decide))
  have Z2639 := (m.upC 50 1 [54, 34, 18] (by decide))
  have Z2641 := (m.lowC 50 1 [51, 48, 54, 58, 34] (by decide))
  have Z2642 := (m.lowC 50 1 [51, 48, 54, 58, 18] (by decide))
  have Z2643 := (m.lowC 50 1 [51, 48, 54, 34, 18] (by decide))
  have Z2644 := (m.lowC 50 1 [51, 48, 58, 34, 18] (by decide))
  have Z2645 := (m.lowC 50 1 [51, 54, 58, 34, 18] (by decide))
  have Z2646 := (m.lowC 50 1 [48, 54, 58, 34, 18] (by decide))
  have Z2674 := (m.upC 51 1 [50, 49, 55] (by decide))
  have Z2675 := (m.upC 51 1 [50, 49, 59] (by decide))
  have Z2676 := (m.upC 51 1 [50, 49, 35] (by decide))
  have Z2678 := (m.upC 51 1 [50, 55, 59] (by decide))
  have Z2679 := (m.upC 51 1 [50, 55, 35] (by decide))
  have Z2681 := (m.upC 51 1 [50, 59, 35] (by decide))
  have Z2684 := (m.upC 51 1 [49, 55, 59] (by decide))
  have Z2685 := (m.upC 51 1 [49, 55, 35] (by decide))
  have Z2687 := (m.upC 51 1 [49, 59, 35] (by decide))
  have Z2690 := (m.upC 51 1 [55, 59, 35] (by decide))
  have Z2695 := (m.lowC 51 1 [50, 49, 55, 59, 19] (by decide))
  have Z2696 := (m.lowC 51 1 [50, 49, 55, 35, 19] (by decide))
  have Z2697 := (m.lowC 51 1 [50, 49, 59, 35, 19] (by decide))
  have Z2698 := (m.lowC 51 1 [50, 55, 59, 35, 19] (by decide))
  have Z2699 := (m.lowC 51 1 [49, 55, 59, 35, 19] (by decide))
  have Z2700 := (m.sepC 52 (by decide))
  have Z2703 := (m.upC 52 0 [53, 54, 36] (by decide))
  have Z2704 := (m.upC 52 0 [53, 54, 20] (by decide))
  have Z2707 := (m.upC 52 0 [53, 48, 20] (by decide))
  have Z2713 := (m.upC 52 0 [54, 48, 20] (by decide))
  have Z2721 := (m.lowC 52 0 [53, 54, 48, 60, 36] (by decide))
  have Z2722 := (m.lowC 52 0 [53, 54, 48, 60, 20] (by decide))
  have Z2724 := (m.lowC 52 0 [53, 54, 60, 36, 20] (by decide))
  have Z2725 := (m.lowC 52 0 [53, 48, 60, 36, 20] (by decide))
  have Z2726 := (m.lowC 52 0 [54, 48, 60, 36, 20] (by decide))
  have Z2729 := (m.upC 52 1 [53, 54, 36] (by decide))
  have Z2730 := (m.upC 52 1 [53, 54, 20] (by decide))
  have Z2733 := (m.upC 52 1 [53, 48, 20] (by decide))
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
  have Z2812 := (m.upC 54 0 [55, 50, 38] (by decide))
  have Z2813 := (m.upC 54 0 [55, 50, 22] (by decide))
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
  have Z2830 := (m.lowC 54 0 [55, 52, 62, 38, 22] (by decide))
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
  have Z2880 := (m.lowC 55 0 [54, 53, 51, 63, 39] (by decide))
  have Z2881 := (m.lowC 55 0 [54, 53, 51, 63, 23] (by decide))
  have Z2884 := (m.lowC 55 0 [54, 51, 63, 39, 23] (by decide))
  have Z2885 := (m.lowC 55 0 [53, 51, 63, 39, 23] (by decide))
  have Z2886 := (m.upC 55 1 [54, 53, 51] (by decide))
  have Z2888 := (m.upC 55 1 [54, 53, 39] (by decide))
  have Z2890 := (m.upC 55 1 [54, 51, 63] (by decide))
  have Z2891 := (m.upC 55 1 [54, 51, 39] (by decide))
  have Z2892 := (m.upC 55 1 [54, 51, 23] (by decide))
  have Z2896 := (m.upC 55 1 [53, 51, 63] (by decide))
  have Z2897 := (m.upC 55 1 [53, 51, 39] (by decide))
  have Z2899 := (m.upC 55 1 [53, 63, 39] (by decide))
  have Z2900 := (m.upC 55 1 [53, 63, 23] (by decide))
  have Z2902 := (m.upC 55 1 [51, 63, 39] (by decide))
  have Z2903 := (m.upC 55 1 [51, 63, 23] (by decide))
  have Z2906 := (m.lowC 55 1 [54, 53, 51, 63, 39] (by decide))
  have Z2907 := (m.lowC 55 1 [54, 53, 51, 63, 23] (by decide))
  have Z2908 := (m.lowC 55 1 [54, 53, 51, 39, 23] (by decide))
  have Z2909 := (m.lowC 55 1 [54, 53, 63, 39, 23] (by decide))
  have Z2910 := (m.lowC 55 1 [54, 51, 63, 39, 23] (by decide))
  have Z2912 := (m.pinC 56 0 (by decide))
  have Z2913 := (m.pinC 56 1 (by decide))
  have Z2926 := (m.upC 56 0 [48, 40] (by decide))
  have Z2927 := (m.upC 56 0 [48, 24] (by decide))
  have Z2928 := (m.upC 56 0 [40, 24] (by decide))
  have Z2929 := (m.lowC 56 0 [57, 58, 60, 48, 40, 24] (by decide))
  have Z2936 := (m.upC 56 1 [58, 48] (by decide))
  have Z2945 := (m.lowC 56 1 [57, 58, 60, 48, 40, 24] (by decide))
  have Z3026 := (m.upC 58 1 [59, 56, 62] (by decide))
  have Z3027 := (m.upC 58 1 [59, 56, 50] (by decide))
  have Z3028 := (m.upC 58 1 [59, 56, 42] (by decide))
  have Z3036 := (m.upC 58 1 [56, 62, 50] (by decide))
  have Z3037 := (m.upC 58 1 [56, 62, 42] (by decide))
  have Z3039 := (m.upC 58 1 [56, 50, 42] (by decide))
  have Z3050 := (m.lowC 58 1 [59, 62, 50, 42, 26] (by decide))
  have Z3052 := (m.sepC 59 (by decide))
  have Z3073 := (m.lowC 59 0 [58, 57, 63, 51, 43] (by decide))
  have Z3074 := (m.lowC 59 0 [58, 57, 63, 51, 27] (by decide))
  have Z3075 := (m.lowC 59 0 [58, 57, 63, 43, 27] (by decide))
  have Z3076 := (m.lowC 59 0 [58, 57, 51, 43, 27] (by decide))
  have Z3077 := (m.lowC 59 0 [58, 63, 51, 43, 27] (by decide))
  have Z3083 := (m.upC 59 1 [58, 63, 51] (by decide))
  have Z3084 := (m.upC 59 1 [58, 63, 43] (by decide))
  have Z3085 := (m.upC 59 1 [58, 63, 27] (by decide))
  have Z3086 := (m.upC 59 1 [58, 51, 43] (by decide))
  have Z3087 := (m.upC 59 1 [58, 51, 27] (by decide))
  have Z3095 := (m.upC 59 1 [63, 51, 43] (by decide))
  have Z3096 := (m.upC 59 1 [63, 51, 27] (by decide))
  have Z3097 := (m.upC 59 1 [63, 43, 27] (by decide))
  have Z3098 := (m.upC 59 1 [51, 43, 27] (by decide))
  have Z3099 := (m.lowC 59 1 [58, 57, 63, 51, 43] (by decide))
  have Z3100 := (m.lowC 59 1 [58, 57, 63, 51, 27] (by decide))
  have Z3101 := (m.lowC 59 1 [58, 57, 63, 43, 27] (by decide))
  have Z3102 := (m.lowC 59 1 [58, 57, 51, 43, 27] (by decide))
  have Z3104 := (m.lowC 59 1 [57, 63, 51, 43, 27] (by decide))
  have Z3158 := (m.sepC 61 (by decide))
  have Z3178 := (m.upC 61 0 [53, 45, 29] (by decide))
  have Z3179 := (m.lowC 61 0 [60, 63, 57, 53, 45] (by decide))
  have Z3180 := (m.lowC 61 0 [60, 63, 57, 53, 29] (by decide))
  have Z3181 := (m.lowC 61 0 [60, 63, 57, 45, 29] (by decide))
  have Z3183 := (m.lowC 61 0 [60, 57, 53, 45, 29] (by decide))
  have Z3184 := (m.lowC 61 0 [63, 57, 53, 45, 29] (by decide))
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
  have Z3237 := (m.lowC 62 0 [60, 58, 54, 46, 30] (by decide))
  have Z3242 := (m.upC 62 1 [63, 58, 54] (by decide))
  have Z3243 := (m.upC 62 1 [63, 58, 46] (by decide))
  have Z3244 := (m.upC 62 1 [63, 58, 30] (by decide))
  have Z3245 := (m.upC 62 1 [63, 54, 46] (by decide))
  have Z3247 := (m.upC 62 1 [63, 46, 30] (by decide))
  have Z3254 := (m.upC 62 1 [58, 54, 46] (by decide))
  have Z3255 := (m.upC 62 1 [58, 54, 30] (by decide))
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
  have Z3327 := (m.bitC 0 5 (by decide))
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
  have Z3412 := (m.bitC 9 0 (by decide))
  have Z3413 := (m.bitC 9 1 (by decide))
  have Z3415 := (m.bitC 9 2 (by decide))
  have Z3417 := (m.bitC 9 3 (by decide))
  have Z3424 := (m.bitC 10 1 (by decide))
  have Z3425 := (m.bitC 10 2 (by decide))
  have Z3427 := (m.bitC 10 3 (by decide))
  have Z3432 := (m.bitC 11 0 (by decide))
  have Z3433 := (m.bitC 11 1 (by decide))
  have Z3434 := (m.bitC 11 2 (by decide))
  have Z3437 := (m.bitC 11 4 (by decide))
  have Z3441 := (m.bitC 12 0 (by decide))
  have Z3443 := (m.bitC 12 1 (by decide))
  have Z3445 := (m.bitC 12 2 (by decide))
  have Z3446 := (m.bitC 12 3 (by decide))
  have Z3469 := (m.bitC 15 0 (by decide))
  have Z3470 := (m.bitC 15 1 (by decide))
  have Z3498 := (m.bitC 18 0 (by decide))
  have Z3500 := (m.bitC 18 1 (by decide))
  have Z3501 := (m.bitC 18 2 (by decide))
  have Z3509 := (m.bitC 19 1 (by decide))
  have Z3510 := (m.bitC 19 2 (by decide))
  have Z3512 := (m.bitC 19 3 (by decide))
  have Z3514 := (m.bitC 19 4 (by decide))
  have Z3517 := (m.bitC 20 0 (by decide))
  have Z3519 := (m.bitC 20 1 (by decide))
  have Z3524 := (m.bitC 20 4 (by decide))
  have Z3525 := (m.bitC 20 5 (by decide))
  have Z3531 := (m.bitC 21 3 (by decide))
  have Z3555 := (m.bitC 24 1 (by decide))
  have Z3563 := (m.bitC 25 0 (by decide))
  have Z3564 := (m.bitC 25 1 (by decide))
  have Z3566 := (m.bitC 25 2 (by decide))
  have Z3568 := (m.bitC 25 3 (by decide))
  have Z3570 := (m.bitC 25 5 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3591 := (m.bitC 28 1 (by decide))
  have Z3593 := (m.bitC 28 2 (by decide))
  have Z3596 := (m.bitC 28 5 (by decide))
  have Z3606 := (m.bitC 30 0 (by decide))
  have Z3610 := (m.bitC 30 3 (by decide))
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
  have Z3641 := (m.bitC 33 5 (by decide))
  have Z3645 := (m.bitC 34 2 (by decide))
  have Z3651 := (m.bitC 34 5 (by decide))
  have Z3652 := (m.bitC 35 0 (by decide))
  have Z3653 := (m.bitC 35 1 (by decide))
  have Z3654 := (m.bitC 35 2 (by decide))
  have Z3656 := (m.bitC 35 3 (by decide))
  have Z3658 := (m.bitC 35 4 (by decide))
  have Z3661 := (m.bitC 36 0 (by decide))
  have Z3663 := (m.bitC 36 1 (by decide))
  have Z3665 := (m.bitC 36 2 (by decide))
  have Z3666 := (m.bitC 36 3 (by decide))
  have Z3668 := (m.bitC 36 4 (by decide))
  have Z3670 := (m.bitC 36 5 (by decide))
  have Z3689 := (m.bitC 39 0 (by decide))
  have Z3690 := (m.bitC 39 1 (by decide))
  have Z3696 := (m.bitC 39 5 (by decide))
  have Z3697 := (m.bitC 40 0 (by decide))
  have Z3716 := (m.bitC 42 0 (by decide))
  have Z3718 := (m.bitC 42 1 (by decide))
  have Z3719 := (m.bitC 42 2 (by decide))
  have Z3721 := (m.bitC 42 3 (by decide))
  have Z3722 := (m.bitC 42 4 (by decide))
  have Z3733 := (m.bitC 44 0 (by decide))
  have Z3735 := (m.bitC 44 1 (by decide))
  have Z3737 := (m.bitC 44 2 (by decide))
  have Z3739 := (m.bitC 44 4 (by decide))
  have Z3742 := (m.bitC 45 0 (by decide))
  have Z3743 := (m.bitC 45 1 (by decide))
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
  have Z3775 := (m.bitC 49 0 (by decide))
  have Z3776 := (m.bitC 49 1 (by decide))
  have Z3778 := (m.bitC 49 2 (by decide))
  have Z3780 := (m.bitC 49 3 (by decide))
  have Z3782 := (m.bitC 49 4 (by decide))
  have Z3784 := (m.bitC 50 0 (by decide))
  have Z3786 := (m.bitC 50 1 (by decide))
  have Z3787 := (m.bitC 50 2 (by decide))
  have Z3789 := (m.bitC 50 3 (by decide))
  have Z3791 := (m.bitC 50 4 (by decide))
  have Z3801 := (m.bitC 52 0 (by decide))
  have Z3803 := (m.bitC 52 1 (by decide))
  have Z3805 := (m.bitC 52 2 (by decide))
  have Z3806 := (m.bitC 52 3 (by decide))
  have Z3811 := (m.bitC 53 1 (by decide))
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
  have Z3909 := (m.pairC 1 0 26 0 (by decide))
  have Z3910 := (m.pairC 1 1 26 0 (by decide))
  have Z3949 := (m.pairC 2 0 26 0 (by decide))
  have Z3950 := (m.pairC 2 1 26 0 (by decide))
  have Z3985 := (m.pairC 7 0 26 0 (by decide))
  have Z3986 := (m.pairC 7 1 26 0 (by decide))
  have Z4016 := (m.pairC 11 0 25 0 (by decide))
  have Z4017 := (m.pairC 11 0 26 0 (by decide))
  have Z4018 := (m.pairC 11 0 28 0 (by decide))
  have Z4020 := (m.pairC 11 0 35 0 (by decide))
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
  have Z4033 := (m.pairC 19 0 26 0 (by decide))
  have Z4048 := (m.pairC 25 0 26 0 (by decide))
  have Z4049 := (m.pairC 25 0 28 0 (by decide))
  have Z4051 := (m.pairC 25 0 35 0 (by decide))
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
  have Z4063 := (m.pairC 26 0 28 0 (by decide))
  have Z4065 := (m.pairC 26 0 35 0 (by decide))
  have Z4067 := (m.pairC 26 0 42 0 (by decide))
  have Z4068 := (m.pairC 26 0 44 0 (by decide))
  have Z4069 := (m.pairC 26 0 47 0 (by decide))
  have Z4070 := (m.pairC 26 0 49 0 (by decide))
  have Z4071 := (m.pairC 26 0 50 0 (by decide))
  have Z4072 := (m.pairC 26 0 52 0 (by decide))
  have Z4073 := (m.pairC 26 0 55 0 (by decide))
  have Z4074 := (m.pairC 26 0 59 0 (by decide))
  have Z4075 := (m.pairC 26 0 61 0 (by decide))
  have Z4076 := (m.pairC 26 0 62 0 (by decide))
  have Z4078 := (m.pairC 28 0 35 0 (by decide))
  have Z4080 := (m.pairC 28 0 42 0 (by decide))
  have Z4082 := (m.pairC 28 0 47 0 (by decide))
  have Z4083 := (m.pairC 28 0 49 0 (by decide))
  have Z4084 := (m.pairC 28 0 50 0 (by decide))
  have Z4085 := (m.pairC 28 0 52 0 (by decide))
  have Z4086 := (m.pairC 28 0 55 0 (by decide))
  have Z4087 := (m.pairC 28 0 59 0 (by decide))
  have Z4088 := (m.pairC 28 0 61 0 (by decide))
  have Z4089 := (m.pairC 28 0 62 0 (by decide))
  have Z4103 := (m.pairC 35 0 42 0 (by decide))
  have Z4104 := (m.pairC 35 0 44 0 (by decide))
  have Z4105 := (m.pairC 35 0 47 0 (by decide))
  have Z4106 := (m.pairC 35 0 49 0 (by decide))
  have Z4107 := (m.pairC 35 0 50 0 (by decide))
  have Z4108 := (m.pairC 35 0 52 0 (by decide))
  have Z4109 := (m.pairC 35 0 55 0 (by decide))
  have Z4110 := (m.pairC 35 0 59 0 (by decide))
  have Z4111 := (m.pairC 35 0 61 0 (by decide))
  have Z4112 := (m.pairC 35 0 62 0 (by decide))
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
  intro h27 h32 h52 h58 h59 h61 h64 h82 h84 h89 h91 h94 h96 h105 h106 h110 h122 h125
  have u27 := negOk (f:=f) (i:=27) (fun eq => h27 ((cell (p:=z) (x:=26) (s:=0) (by decide) (by decide)).mp eq))
  have u32 := posOk (f:=f) (i:=32) ((cell (p:=z) (x:=31) (s:=0) (by decide) (by decide)).mpr h32)
  have u52 := negOk (f:=f) (i:=52) (fun eq => h52 ((cell (p:=z) (x:=51) (s:=0) (by decide) (by decide)).mp eq))
  have u58 := negOk (f:=f) (i:=58) (fun eq => h58 ((cell (p:=z) (x:=57) (s:=0) (by decide) (by decide)).mp eq))
  have u59 := negOk (f:=f) (i:=59) (fun eq => h59 ((cell (p:=z) (x:=58) (s:=0) (by decide) (by decide)).mp eq))
  have u61 := negOk (f:=f) (i:=61) (fun eq => h61 ((cell (p:=z) (x:=60) (s:=0) (by decide) (by decide)).mp eq))
  have u64 := negOk (f:=f) (i:=64) (fun eq => h64 ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mp eq))
  have u82 := negOk (f:=f) (i:=82) (fun eq => h82 ((cell (p:=z) (x:=17) (s:=1) (by decide) (by decide)).mp eq))
  have u84 := negOk (f:=f) (i:=84) (fun eq => h84 ((cell (p:=z) (x:=19) (s:=1) (by decide) (by decide)).mp eq))
  have u89 := negOk (f:=f) (i:=89) (fun eq => h89 ((cell (p:=z) (x:=24) (s:=1) (by decide) (by decide)).mp eq))
  have u91 := negOk (f:=f) (i:=91) (fun eq => h91 ((cell (p:=z) (x:=26) (s:=1) (by decide) (by decide)).mp eq))
  have u94 := negOk (f:=f) (i:=94) (fun eq => h94 ((cell (p:=z) (x:=29) (s:=1) (by decide) (by decide)).mp eq))
  have u96 := negOk (f:=f) (i:=96) (fun eq => h96 ((cell (p:=z) (x:=31) (s:=1) (by decide) (by decide)).mp eq))
  have u105 := negOk (f:=f) (i:=105) (fun eq => h105 ((cell (p:=z) (x:=40) (s:=1) (by decide) (by decide)).mp eq))
  have u106 := posOk (f:=f) (i:=106) ((cell (p:=z) (x:=41) (s:=1) (by decide) (by decide)).mpr h106)
  have u110 := negOk (f:=f) (i:=110) (fun eq => h110 ((cell (p:=z) (x:=45) (s:=1) (by decide) (by decide)).mp eq))
  have u122 := negOk (f:=f) (i:=122) (fun eq => h122 ((cell (p:=z) (x:=57) (s:=1) (by decide) (by decide)).mp eq))
  have u125 := negOk (f:=f) (i:=125) (fun eq => h125 ((cell (p:=z) (x:=60) (s:=1) (by decide) (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u6 := Z247
  have u70 := Z248
  have u7 := Z281
  have u71 := Z282
  have u42 := (R u106 Z2117 106)
  have u57 := Z2912
  have u121 := Z2913
  have u5 := Z3893
  have u69 := Z3894
  have u2 := (R (R Z3909 u27 27) u91 91)
  have u66 := (R (R Z3910 u27 27) u91 91)
  have u3 := (R (R Z3949 u27 27) u91 91)
  have u67 := (R (R Z3950 u27 27) u91 91)
  have u8 := (R (R Z3985 u27 27) u91 91)
  have u72 := (R (R Z3986 u27 27) u91 91)
  have u20 := (R (R (R Z4033 u27 27) u84 84) u91 91)
  have good : Claims4 f s2398605 := ⟨⟨⟨⟨⟨⟨(R u1 Z15 1),Z3787,(R u1 Z15 1),(R u1 Z15 1)⟩,(R Z1237 u27 27),Z2228,Z2817⟩,⟨⟨Z529,Z4053,Z529,Z529⟩,Z1549,Z2389,(R u121 Z3039 121)⟩,⟨⟨(R u7 Z703 7),Z4145,(R u7 Z703 7),(R u7 Z703 7)⟩,(R Z1797 u67 67),(R u121 Z2525 121),(R Z3312 u96 96)⟩,⟨Z1034,(R u7 Z1971 7),(R Z2726 u61 61),Z3568⟩⟩,⟨⟨⟨(R u70 Z278 70),Z3829,(R u70 Z278 70),(R u70 Z278 70)⟩,(R u20 Z1389 20),Z2256,Z2839⟩,⟨⟨Z567,(R (R Z4071 u27 27) u91 91),Z567,Z567⟩,(R (R u32 Z1612 32) u64 64),Z2414,Z3098⟩,⟨⟨Z746,Z4161,Z746,Z746⟩,Z1837,(R Z2588 u122 122),Z3339⟩,⟨(R u6 Z1067 6),Z2005,Z2756,Z3632⟩⟩,⟨⟨⟨(R u1 Z382 1),Z3868,(R u1 Z382 1),(R u1 Z382 1)⟩,(R Z1451 u61 61),Z2277,Z2863⟩,⟨⟨Z613,Z4103,Z613,Z613⟩,Z1693,Z2437,(R (R (R (R Z3209 u94 94) u110 110) u122 122) u125 125)⟩,⟨(R u1 Z804 1),Z1881,Z2630,Z3413⟩,⟨(R u7 Z1122 7),Z2054,Z2780,Z3689⟩⟩,⟨⟨⟨(R u106 Z460 106),(R (R Z4017 u27 27) u91 91),(R u106 Z460 106),(R u106 Z460 106)⟩,Z1488,Z2332,Z2906⟩,⟨⟨(R u6 Z648 6),Z4129,(R u6 Z648 6),(R u6 Z648 6)⟩,Z1752,Z2486,Z3257⟩,⟨Z911,(R u6 Z1921 6),Z2687,Z3498⟩,⟨Z1163,(R (R (R u106 Z2169 106) u110 110) u122 122),Z2800,Z3749⟩⟩⟩,⟨⟨⟨⟨(R u65 Z32 65),Z3803,(R u65 Z32 65),(R u65 Z32 65)⟩,(R Z1292 u58 58),Z2232,Z2821⟩,⟨⟨Z548,Z4057,Z548,Z548⟩,Z1576,Z2394,(R (R (R (R Z3074 u52 52) u58 58) u59 59) u64 64)⟩,⟨⟨(R u71 Z717 71),Z4149,(R u71 Z717 71),(R u71 Z717 71)⟩,Z1806,(R u121 Z2532 121),(R Z3316 u96 96)⟩,⟨Z1041,(R u7 Z1977 7),Z2736,Z3593⟩⟩,⟨⟨⟨(R u7 Z296 7),Z3833,(R u7 Z296 7),(R u7 Z296 7)⟩,(R u32 (R u20 Z1393 20) 32),(R u106 Z2260 106),Z2844⟩,⟨⟨Z577,(R (R Z4075 u27 27) u91 91),Z577,Z577⟩,(R u1 Z1649 1),Z2419,(R Z3102 u122 122)⟩,⟨⟨(R u32 Z755 32),Z4165,(R u32 Z755 32),(R u32 Z755 32)⟩,Z1847,(R (R Z2593 u82 82) u122 122),Z3373⟩,⟨(R u6 Z1076 6),Z2019,Z2760,Z3651⟩⟩,⟨⟨⟨(R u65 Z399 65),Z3876,(R u65 Z399 65),(R u65 Z399 65)⟩,Z1468,Z2289,(R (R Z2885 u52 52) u64 64)⟩,⟨⟨Z622,Z4107,Z622,Z622⟩,(R (R Z1718 u2 2) u42 42),(R Z2458 u64 64),(R (R (R Z3232 u59 59) u61 61) u64 64)⟩,⟨(R u65 Z837 65),Z1889,Z2643,Z3425⟩,⟨(R u7 Z1129 7),(R u57 Z2076 57),Z2784,Z3716⟩⟩,⟨⟨⟨Z474,Z4023,Z474,Z474⟩,(R u32 Z1493 32),Z2343,Z2910⟩,⟨⟨(R u70 Z661 70),Z4133,(R u70 Z661 70),(R u70 Z661 70)⟩,(R Z1768 u3 3),(R u57 Z2493 57),(R Z3261 u125 125)⟩,⟨(R (R (R Z948 u67 67) u84 84) u91 91),(R u70 Z1935 70),(R Z2697 u84 84),Z3510⟩,⟨(R u32 (R u20 Z1174 20) 32),(R Z2193 u59 59),Z2804,Z3759⟩⟩⟩,⟨⟨⟨⟨(R u20 Z161 20),Z3816,(R u20 Z161 20),(R u20 Z161 20)⟩,(R (R (R (R Z1317 u82 82) u89 89) u94 94) u122 122),Z2242,Z2830⟩,⟨⟨Z552,Z4061,Z552,Z552⟩,(R Z1584 u96 96),Z2399,Z3083⟩,⟨⟨(R u71 Z726 71),Z4153,(R u71 Z726 71),(R u71 Z726 71)⟩,(R Z1823 u52 52),Z2560,Z3320⟩,⟨(R Z1051 u69 69),(R u71 Z1993 71),(R Z2747 u125 125),Z3613⟩⟩,⟨⟨⟨(R u71 Z313 71),Z3858,(R u71 Z313 71),(R u71 Z313 71)⟩,(R (R (R Z1422 u84 84) u91 91) u96 96),(R u106 Z2264 106),Z2849⟩,⟨⟨Z587,Z4082,Z587,Z587⟩,(R u1 Z1659 1),Z2424,(R (R (R Z3179 u58 58) u61 61) u64 64)⟩,⟨Z778,Z1851,(R (R Z2616 u52 52) u59 59),Z3380⟩,⟨(R u70 Z1093 70),Z2028,Z2765,Z3656⟩⟩,⟨⟨⟨Z424,Z3880,Z424,Z424⟩,(R (R (R Z1479 u89 89) u94 94) u125 125),(R Z2302 u61 61),Z2891⟩,⟨⟨(R Z631 u69 69),Z4111,(R Z631 u69 69),(R Z631 u69 69)⟩,(R u106 Z1730 106),Z2466,Z3242⟩,⟨Z854,(R Z1900 u69 69),Z2674,Z3434⟩,⟨(R u71 Z1144 71),(R u57 Z2083 57),Z2788,Z3722⟩⟩,⟨⟨⟨(R (R Z500 u3 3) u27 27),Z4027,(R (R Z500 u3 3) u27 27),(R (R Z500 u3 3) u27 27)⟩,Z1499,(R Z2355 u42 42),(R (R (R (R u57 Z2929 57) u58 58) u59 59) u61 61)⟩,⟨⟨Z686,Z4137,Z686,Z686⟩,Z1775,(R u57 Z2502 57),Z3293⟩,⟨(R (R u20 Z973 20) u52 52),(R u70 Z1947 70),Z2703,Z3519⟩,⟨Z1193,Z2202,Z2808,Z3763⟩⟩⟩,⟨⟨⟨⟨(R u6 Z261 6),Z3824,(R u6 Z261 6),(R u6 Z261 6)⟩,Z1375,(R u106 Z2252 106),Z2835⟩,⟨⟨Z559,(R (R Z4067 u27 27) u91 91),Z559,Z559⟩,(R u32 Z1595 32),Z2410,Z3087⟩,⟨⟨(R u71 Z732 71),Z4157,(R u71 Z732 71),(R u71 Z732 71)⟩,Z1828,(R (R Z2567 u52 52) u58 58),Z3331⟩,⟨(R Z1056 u69 69),(R u71 Z2000 71),(R Z2752 u125 125),Z3617⟩⟩,⟨⟨⟨(R u1 Z373 1),Z3862,(R u1 Z373 1),(R u1 Z373 1)⟩,Z1430,Z2268,Z2857⟩,⟨⟨(R Z602 u5 5),Z4086,(R Z602 u5 5),(R Z602 u5 5)⟩,(R u65 Z1679 65),Z2433,(R (R Z3184 u58 58) u64 64)⟩,⟨Z792,Z1869,Z2623,Z3386⟩,⟨(R u7 Z1113 7),Z2042,Z2770,Z3665⟩⟩,⟨⟨⟨Z450,Z3884,Z450,Z450⟩,(R u32 Z1484 32),(R (R Z2326 u110 110) u125 125),Z2899⟩,⟨⟨(R u6 Z641 6),Z4125,(R u6 Z641 6),(R u6 Z641 6)⟩,Z1746,(R Z2482 u110 110),Z3247⟩,⟨Z863,(R u6 Z1914 6),Z2679,Z3445⟩,⟨(R u71 Z1153 71),(R (R u106 (R Z2165 u105 105) 106) u110 110),Z2793,Z3739⟩⟩,⟨⟨⟨(R (R Z524 u67 67) u91 91),Z4031,(R (R Z524 u67 67) u91 91),(R (R Z524 u67 67) u91 91)⟩,(R u32 Z1537 32),Z2385,(R u121 Z3027 121)⟩,⟨⟨(R u7 Z695 7),Z4141,(R u7 Z695 7),(R u7 Z695 7)⟩,Z1786,(R u121 Z2516 121),Z3301⟩,⟨Z1013,(R u7 Z1962 7),(R Z2721 u61 61),Z3555⟩,⟨(R u57 Z1225 57),(R Z2219 u105 105),Z2812,Z3780⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z16 1),Z3789,(R u1 Z16 1),(R u1 Z16 1)⟩,Z1269,Z2229,Z2818⟩,⟨⟨Z532,Z4054,Z532,Z532⟩,Z1550,Z2390,(R Z3050 u91 91)⟩,⟨⟨(R u7 Z704 7),Z4146,(R u7 Z704 7),(R u7 Z704 7)⟩,(R Z1798 u67 67),(R u121 Z2528 121),(R Z3313 u96 96)⟩,⟨Z1035,(R u7 Z1973 7),Z2729,Z3570⟩⟩,⟨⟨⟨(R u70 Z279 70),Z3830,(R u70 Z279 70),(R u70 Z279 70)⟩,(R u20 Z1390 20),Z2257,Z2840⟩,⟨⟨Z574,(R (R Z4072 u27 27) u91 91),Z574,Z574⟩,(R (R u32 Z1613 32) u64 64),Z2415,(R Z3099 u122 122)⟩,⟨⟨(R u32 Z749 32),Z4162,(R u32 Z749 32),(R u32 Z749 32)⟩,Z1838,(R (R Z2589 u82 82) u122 122),Z3341⟩,⟨(R u6 Z1071 6),Z2011,Z2757,Z3635⟩⟩,⟨⟨⟨(R u1 Z383 1),Z3873,(R u1 Z383 1),(R u1 Z383 1)⟩,(R Z1452 u61 61),Z2280,(R (R Z2880 u52 52) u64 64)⟩,⟨⟨Z616,Z4104,Z616,Z616⟩,Z1696,Z2439,(R (R (R Z3210 u94 94) u110 110) u122 122)⟩,⟨(R u1 Z806 1),Z1883,Z2639,Z3415⟩,⟨(R u7 Z1124 7),(R Z2059 u72 72),Z2781,Z3690⟩⟩,⟨⟨⟨(R u106 Z463 106),Z4018,(R u106 Z463 106),(R u106 Z463 106)⟩,Z1490,Z2333,Z2907⟩,⟨⟨(R u6 Z650 6),Z4130,(R u6 Z650 6),(R u6 Z650 6)⟩,Z1754,(R Z2487 u110 110),(R Z3258 u125 125)⟩,⟨(R (R Z924 u3 3) u27 27),(R u6 Z1923 6),Z2690,Z3500⟩,⟨(R u32 (R u20 Z1168 20) 32),Z2170,Z2801,Z3756⟩⟩⟩,⟨⟨⟨⟨(R u65 Z33 65),Z3805,(R u65 Z33 65),(R u65 Z33 65)⟩,(R Z1293 u58 58),Z2233,Z2823⟩,⟨⟨Z549,Z4058,Z549,Z549⟩,(R (R Z1581 u91 91) u96 96),Z2395,(R (R (R Z3075 u58 58) u59 59) u64 64)⟩,⟨⟨(R u71 Z720 71),Z4150,(R u71 Z720 71),(R u71 Z720 71)⟩,Z1810,Z2537,Z3317⟩,⟨Z1043,(R u7 Z1978 7),Z2738,Z3596⟩⟩,⟨⟨⟨(R (R u7 (R (R Z298 u3 3) u5 5) 7) u8 8),Z3835,(R (R u7 (R (R Z298 u3 3) u5 5) 7) u8 8),(R (R u7 (R (R Z298 u3 3) u5 5) 7) u8 8)⟩,(R u32 Z1394 32),(R u106 Z2261 106),Z2845⟩,⟨⟨Z578,(R (R Z4076 u27 27) u91 91),Z578,Z578⟩,(R u1 Z1653 1),Z2420,(R Z3104 u122 122)⟩,⟨⟨(R u32 Z758 32),Z4166,(R u32 Z758 32),(R u32 Z758 32)⟩,Z1848,Z2594,Z3375⟩,⟨(R u6 Z1077 6),Z2022,Z2761,Z3652⟩⟩,⟨⟨⟨(R u65 Z405 65),Z3877,(R u65 Z405 65),(R u65 Z405 65)⟩,(R (R Z1475 u89 89) u94 94),(R Z2297 u61 61),Z2886⟩,⟨⟨Z625,Z4108,Z625,Z625⟩,(R u106 Z1721 106),(R Z2459 u64 64),(R (R (R Z3233 u59 59) u61 61) u64 64)⟩,⟨(R (R Z840 u82 82) u89 89),Z1890,Z2644,Z3427⟩,⟨(R u7 Z1130 7),(R u57 Z2078 57),Z2785,Z3718⟩⟩,⟨⟨⟨Z478,Z4024,Z478,Z478⟩,(R u32 Z1494 32),Z2345,(R u57 Z2926 57)⟩,⟨⟨(R u70 Z664 70),Z4134,(R u70 Z664 70),(R u70 Z664 70)⟩,(R Z1769 u3 3),(R u57 Z2496 57),(R Z3263 u125 125)⟩,⟨(R (R (R Z949 u67 67) u84 84) u91 91),(R u70 Z1938 70),(R Z2698 u84 84),Z3512⟩,⟨(R u20 Z1176 20),(R Z2194 u59 59),Z2805,Z3760⟩⟩⟩,⟨⟨⟨⟨(R (R (R Z163 u2 2) u3 3) u8 8),Z3817,(R (R (R Z163 u2 2) u3 3) u8 8),(R (R (R Z163 u2 2) u3 3) u8 8)⟩,(R (R (R Z1318 u89 89) u94 94) u122 122),Z2243,Z2831⟩,⟨⟨Z553,Z4062,Z553,Z553⟩,(R (R Z1585 u91 91) u96 96),Z2401,Z3084⟩,⟨⟨(R u71 Z727 71),Z4154,(R u71 Z727 71),(R u71 Z727 71)⟩,(R Z1824 u52 52),(R (R Z2562 u52 52) u58 58),Z3321⟩,⟨(R Z1053 u69 69),(R u71 Z1994 71),(R Z2748 u125 125),Z3614⟩⟩,⟨⟨⟨(R (R u71 (R (R Z314 u67 67) u69 69) 71) u72 72),Z3859,(R (R u71 (R (R Z314 u67 67) u69 69) 71) u72 72),(R (R u71 (R (R Z314 u67 67) u69 69) 71) u72 72)⟩,(R (R (R Z1423 u84 84) u91 91) u96 96),(R u106 Z2265 106),Z2850⟩,⟨⟨Z590,Z4083,Z590,Z590⟩,(R u65 Z1670 65),Z2425,(R (R (R Z3180 u58 58) u61 61) u64 64)⟩,⟨(R (R Z786 u72 72) u96 96),Z1852,(R (R Z2618 u52 52) u59 59),Z3382⟩,⟨(R u70 Z1099 70),(R Z2033 u8 8),Z2766,Z3658⟩⟩,⟨⟨⟨Z433,Z3881,Z433,Z433⟩,(R (R Z1480 u89 89) u125 125),Z2317,Z2892⟩,⟨⟨Z633,Z4112,Z633,Z633⟩,(R u106 Z1733 106),Z2467,Z3243⟩,⟨(R u20 Z856 20),(R Z1901 u69 69),Z2675,Z3437⟩,⟨(R u71 Z1148 71),(R Z2086 u42 42),Z2790,Z3733⟩⟩,⟨⟨⟨Z504,Z4028,Z504,Z504⟩,Z1500,Z2382,(R u121 Z2936 121)⟩,⟨⟨(R u7 Z688 7),Z4138,(R u7 Z688 7),(R u7 Z688 7)⟩,Z1777,(R u57 Z2503 57),Z3295⟩,⟨(R (R u20 Z976 20) u52 52),(R u70 Z1950 70),Z2704,Z3524⟩,⟨(R (R (R Z1210 u72 72) u84 84) u96 96),Z2214,Z2809,Z3775⟩⟩⟩,⟨⟨⟨⟨(R u6 Z263 6),Z3826,(R u6 Z263 6),(R u6 Z263 6)⟩,(R u32 (R u20 Z1386 20) 32),(R u106 Z2253 106),Z2836⟩,⟨⟨Z560,(R (R Z4068 u27 27) u91 91),Z560,Z560⟩,(R u32 Z1601 32),Z2411,Z3095⟩,⟨⟨Z735,Z4158,Z735,Z735⟩,Z1830,Z2570,Z3333⟩,⟨Z1057,(R u71 Z2002 71),Z2753,Z3618⟩⟩,⟨⟨⟨(R u1 Z376 1),Z3863,(R u1 Z376 1),(R u1 Z376 1)⟩,Z1434,Z2269,Z2858⟩,⟨⟨Z609,Z4087,Z609,Z609⟩,(R u65 Z1682 65),Z2434,(R (R (R Z3205 u110 110) u122 122) u125 125)⟩,⟨(R u1 Z795 1),(R Z1874 u5 5),Z2624,Z3388⟩,⟨(R u7 Z1116 7),Z2045,Z2771,Z3666⟩⟩,⟨⟨⟨(R u106 Z451 106),Z3885,(R u106 Z451 106),(R u106 Z451 106)⟩,(R u32 Z1485 32),(R (R (R Z2327 u105 105) u110 110) u125 125),Z2900⟩,⟨⟨(R u6 Z642 6),Z4126,(R u6 Z642 6),(R u6 Z642 6)⟩,Z1748,(R Z2483 u110 110),Z3254⟩,⟨Z898,(R u6 Z1915 6),Z2681,Z3446⟩,⟨(R u71 Z1155 71),(R (R (R u106 (R Z2166 u105 105) 106) u110 110) u122 122),Z2794,Z3742⟩⟩,⟨⟨⟨(R (R Z525 u67 67) u91 91),(R (R Z4048 u27 27) u91 91),(R (R Z525 u67 67) u91 91),(R (R Z525 u67 67) u91 91)⟩,(R u32 Z1538 32),Z2386,(R u121 Z3028 121)⟩,⟨⟨(R u7 Z697 7),Z4142,(R u7 Z697 7),(R u7 Z697 7)⟩,Z1789,(R u121 Z2519 121),Z3302⟩,⟨(R Z1025 u5 5),(R u7 Z1965 7),(R Z2722 u61 61),Z3563⟩,⟨(R u57 Z1226 57),(R Z2220 u105 105),Z2813,Z3782⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R (R (R (R u1 Z18 1) u2 2) u3 3) u5 5),Z3791,(R (R (R (R u1 Z18 1) u2 2) u3 3) u5 5),(R (R (R (R u1 Z18 1) u2 2) u3 3) u5 5)⟩,Z1274,Z2230,Z2819⟩,⟨⟨Z538,Z4055,Z538,Z538⟩,(R Z1560 u27 27),Z2392,Z3052⟩,⟨⟨(R u7 Z706 7),Z4147,(R u7 Z706 7),(R u7 Z706 7)⟩,Z1799,(R u121 Z2529 121),(R Z3314 u96 96)⟩,⟨Z1037,(R u7 Z1974 7),Z2730,Z3589⟩⟩,⟨⟨⟨(R (R u70 (R (R Z280 u66 66) u69 69) 70) u72 72),Z3831,(R (R u70 (R (R Z280 u66 66) u69 69) 70) u72 72),(R (R u70 (R (R Z280 u66 66) u69 69) 70) u72 72)⟩,Z1391,Z2258,Z2841⟩,⟨⟨Z575,(R (R Z4073 u27 27) u91 91),Z575,Z575⟩,(R u1 Z1644 1),Z2416,(R Z3100 u122 122)⟩,⟨⟨(R u32 Z751 32),Z4163,(R u32 Z751 32),(R u32 Z751 32)⟩,Z1839,(R (R Z2591 u82 82) u122 122),Z3353⟩,⟨(R u6 Z1073 6),Z2016,Z2758,Z3641⟩⟩,⟨⟨⟨(R u1 Z385 1),Z3874,(R u1 Z385 1),(R u1 Z385 1)⟩,(R Z1453 u61 61),Z2283,(R (R Z2881 u52 52) u64 64)⟩,⟨⟨Z618,Z4105,Z618,Z618⟩,Z1705,Z2450,Z3211⟩,⟨(R u65 Z830 65),Z1884,Z2641,Z3417⟩,⟨(R u7 Z1126 7),(R Z2060 u72 72),Z2782,Z3696⟩⟩,⟨⟨⟨(R u106 Z466 106),Z4020,(R u106 Z466 106),(R u106 Z466 106)⟩,Z1491,Z2337,Z2908⟩,⟨⟨(R u6 Z651 6),Z4131,(R u6 Z651 6),(R u6 Z651 6)⟩,Z1760,Z2488,(R Z3259 u125 125)⟩,⟨Z937,(R u6 Z1924 6),(R Z2695 u84 84),Z3501⟩,⟨(R u20 Z1170 20),Z2181,Z2802,Z3757⟩⟩⟩,⟨⟨⟨⟨(R (R (R (R u65 Z34 65) u66 66) u67 67) u69 69),Z3806,(R (R (R (R u65 Z34 65) u66 66) u67 67) u69 69),(R (R (R (R u65 Z34 65) u66 66) u67 67) u69 69)⟩,(R Z1295 u58 58),Z2240,Z2824⟩,⟨⟨Z550,Z4059,Z550,Z550⟩,(R (R Z1582 u91 91) u96 96),Z2396,(R (R (R Z3076 u52 52) u58 58) u59 59)⟩,⟨⟨(R u71 Z721 71),Z4151,(R u71 Z721 71),(R u71 Z721 71)⟩,Z1812,Z2541,Z3318⟩,⟨Z1045,(R u71 Z1988 71),Z2742,Z3606⟩⟩,⟨⟨⟨(R u71 Z311 71),Z3837,(R u71 Z311 71),(R u71 Z311 71)⟩,(R u20 Z1395 20),(R u106 Z2262 106),Z2846⟩,⟨⟨Z579,Z4078,Z579,Z579⟩,(R u1 Z1655 1),Z2421,Z3158⟩,⟨⟨(R Z761 u8 8),Z4167,(R Z761 u8 8),(R Z761 u8 8)⟩,Z1849,Z2613,Z3376⟩,⟨Z1079,Z2023,Z2762,Z3653⟩⟩,⟨⟨⟨(R (R Z417 u89 89) u105 105),Z3878,(R (R Z417 u89 89) u105 105),(R (R Z417 u89 89) u105 105)⟩,(R (R (R Z1476 u89 89) u94 94) u125 125),(R Z2299 u61 61),Z2888⟩,⟨⟨(R Z627 u69 69),Z4109,(R Z627 u69 69),(R Z627 u69 69)⟩,(R u106 Z1724 106),(R Z2460 u64 64),(R (R (R Z3234 u59 59) u61 61) u64 64)⟩,⟨(R u20 Z847 20),Z1892,Z2645,Z3432⟩,⟨(R u71 Z1139 71),(R u57 Z2080 57),Z2786,Z3719⟩⟩,⟨⟨⟨Z481,Z4025,Z481,Z481⟩,(R u32 Z1496 32),(R Z2351 u42 42),(R u57 Z2927 57)⟩,⟨⟨(R u70 Z670 70),Z4135,(R u70 Z670 70),(R u70 Z670 70)⟩,Z1773,(R u57 Z2497 57),Z3291⟩,⟨(R u20 Z952 20),(R u70 Z1941 70),(R Z2699 u84 84),Z3514⟩,⟨(R u32 Z1178 32),(R Z2195 u59 59),Z2806,Z3761⟩⟩⟩,⟨⟨⟨⟨(R (R (R (R Z188 u66 66) u67 67) u72 72) u84 84),Z3818,(R (R (R (R Z188 u66 66) u67 67) u72 72) u84 84),(R (R (R (R Z188 u66 66) u67 67) u72 72) u84 84)⟩,(R (R (R Z1319 u82 82) u89 89) u122 122),(R u106 Z2250 106),Z2833⟩,⟨⟨Z554,(R (R Z4063 u27 27) u91 91),Z554,Z554⟩,(R u32 Z1589 32),Z2404,Z3085⟩,⟨⟨(R u71 Z729 71),Z4155,(R u71 Z729 71),(R u71 Z729 71)⟩,(R Z1825 u52 52),(R (R Z2563 u52 52) u58 58),Z3327⟩,⟨(R Z1054 u69 69),(R u71 Z1997 71),(R Z2750 u125 125),Z3615⟩⟩,⟨⟨⟨Z368,Z3860,Z368,Z368⟩,(R (R (R Z1426 u84 84) u91 91) u96 96),Z2266,Z2855⟩,⟨⟨Z599,Z4084,Z599,Z599⟩,(R u65 Z1673 65),Z2427,(R (R (R Z3181 u58 58) u61 61) u64 64)⟩,⟨(R (R Z789 u72 72) u96 96),Z1860,(R (R Z2619 u52 52) u59 59),Z3384⟩,⟨(R (R Z1105 u82 82) u94 94),(R Z2034 u8 8),Z2767,Z3661⟩⟩,⟨⟨⟨(R (R Z443 u2 2) u42 42),Z3882,(R (R Z443 u2 2) u42 42),(R (R Z443 u2 2) u42 42)⟩,(R u32 Z1482 32),(R (R (R Z2323 u105 105) u110 110) u125 125),Z2896⟩,⟨⟨(R u6 Z635 6),Z4123,(R u6 Z635 6),(R u6 Z635 6)⟩,(R u106 Z1736 106),Z2469,Z3244⟩,⟨(R u20 Z858 20),Z1905,Z2676,Z3441⟩,⟨(R u71 Z1150 71),(R u106 Z2158 106),Z2791,Z3735⟩⟩,⟨⟨⟨Z507,Z4029,Z507,Z507⟩,Z1534,Z2383,(R (R (R u121 (R (R Z2945 u89 89) u105 105) 121) u122 122) u125 125)⟩,⟨⟨(R u7 Z691 7),Z4139,(R u7 Z691 7),(R u7 Z691 7)⟩,Z1778,(R u57 Z2505 57),Z3296⟩,⟨(R (R u20 Z977 20) u52 52),(R Z1952 u110 110),Z2707,Z3525⟩,⟨(R (R (R Z1214 u72 72) u84 84) u96 96),(R Z2217 u105 105),Z2810,Z3776⟩⟩⟩,⟨⟨⟨⟨(R (R u6 (R (R Z264 u2 2) u5 5) 6) u8 8),Z3827,(R (R u6 (R (R Z264 u2 2) u5 5) 6) u8 8),(R (R u6 (R (R Z264 u2 2) u5 5) 6) u8 8)⟩,(R u32 Z1387 32),Z2254,Z2837⟩,⟨⟨Z564,(R (R Z4069 u27 27) u91 91),Z564,Z564⟩,(R (R u32 Z1609 32) u64 64),Z2412,Z3096⟩,⟨⟨Z739,Z4159,Z739,Z739⟩,Z1833,Z2573,Z3335⟩,⟨(R u6 Z1060 6),(R u71 Z2003 71),Z2754,Z3619⟩⟩,⟨⟨⟨(R u1 Z377 1),Z3864,(R u1 Z377 1),(R u1 Z377 1)⟩,Z1440,Z2274,Z2859⟩,⟨⟨Z610,Z4088,Z610,Z610⟩,(R u65 Z1685 65),Z2435,(R (R (R Z3206 u94 94) u122 122) u125 125)⟩,⟨(R u1 Z798 1),(R Z1875 u5 5),Z2625,Z3390⟩,⟨(R u7 Z1118 7),Z2049,Z2776,Z3668⟩⟩,⟨⟨⟨(R u106 Z454 106),Z3886,(R u106 Z454 106),(R u106 Z454 106)⟩,Z1486,(R (R Z2328 u105 105) u125 125),Z2902⟩,⟨⟨(R u6 Z644 6),Z4127,(R u6 Z644 6),(R u6 Z644 6)⟩,Z1749,(R Z2484 u110 110),Z3255⟩,⟨(R u20 Z902 20),(R u6 Z1918 6),Z2684,Z3469⟩,⟨(R u71 Z1156 71),(R (R u106 (R Z2167 u105 105) 106) u122 122),Z2796,Z3743⟩⟩,⟨⟨⟨(R (R Z526 u67 67) u91 91),Z4049,(R (R Z526 u67 67) u91 91),(R (R Z526 u67 67) u91 91)⟩,(R u32 Z1543 32),Z2387,(R u121 Z3036 121)⟩,⟨⟨(R u7 Z700 7),Z4143,(R u7 Z700 7),(R u7 Z700 7)⟩,(R Z1794 u67 67),(R u121 Z2522 121),Z3304⟩,⟨(R Z1027 u5 5),(R u7 Z1967 7),(R Z2724 u61 61),Z3564⟩,⟨(R u57 Z1234 57),(R Z2222 u105 105),Z2814,Z3784⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u65 Z31 65),Z3801,(R u65 Z31 65),(R u65 Z31 65)⟩,(R Z1291 u58 58),Z2231,Z2820⟩,⟨⟨Z540,Z4056,Z540,Z540⟩,Z1575,Z2393,(R (R (R (R Z3073 u52 52) u58 58) u59 59) u64 64)⟩,⟨⟨(R u71 Z714 71),Z4148,(R u71 Z714 71),(R u71 Z714 71)⟩,Z1800,(R u121 Z2531 121),(R Z3315 u96 96)⟩,⟨Z1039,(R u7 Z1976 7),Z2733,Z3591⟩⟩,⟨⟨⟨(R u7 Z295 7),Z3832,(R u7 Z295 7),(R u7 Z295 7)⟩,(R u32 (R u20 Z1392 20) 32),Z2259,Z2843⟩,⟨⟨Z576,(R (R Z4074 u27 27) u91 91),Z576,Z576⟩,(R u1 Z1647 1),Z2418,(R Z3101 u122 122)⟩,⟨⟨Z752,Z4164,Z752,Z752⟩,Z1841,(R (R Z2592 u82 82) u122 122),Z3372⟩,⟨(R u6 Z1074 6),Z2017,Z2759,Z3645⟩⟩,⟨⟨⟨(R u65 Z396 65),Z3875,(R u65 Z396 65),(R u65 Z396 65)⟩,(R Z1454 u61 61),Z2285,(R (R Z2884 u52 52) u64 64)⟩,⟨⟨Z619,Z4106,Z619,Z619⟩,(R (R Z1715 u2 2) u42 42),(R Z2456 u64 64),Z3231⟩,⟨(R u65 Z834 65),Z1886,Z2642,Z3424⟩,⟨(R u7 Z1127 7),(R Z2061 u72 72),Z2783,Z3697⟩⟩,⟨⟨⟨(R Z468 u66 66),Z4022,(R Z468 u66 66),(R Z468 u66 66)⟩,(R u32 Z1492 32),Z2339,Z2909⟩,⟨⟨(R u6 Z653 6),Z4132,(R u6 Z653 6),(R u6 Z653 6)⟩,Z1763,(R u57 Z2490 57),(R Z3260 u125 125)⟩,⟨(R (R (R Z945 u67 67) u84 84) u91 91),(R u6 Z1925 6),(R Z2696 u84 84),Z3509⟩,⟨(R u32 Z1172 32),(R Z2191 u59 59),Z2803,Z3758⟩⟩⟩,⟨⟨⟨⟨Z141,Z3811,Z141,Z141⟩,(R (R (R Z1316 u82 82) u89 89) u94 94),Z2241,Z2829⟩,⟨⟨Z551,Z4060,Z551,Z551⟩,(R (R Z1583 u91 91) u96 96),Z2398,(R (R (R Z3077 u52 52) u59 59) u64 64)⟩,⟨⟨(R u71 Z723 71),Z4152,(R u71 Z723 71),(R u71 Z723 71)⟩,(R Z1820 u52 52),Z2548,Z3319⟩,⟨Z1048,(R u71 Z1991 71),Z2745,Z3610⟩⟩,⟨⟨⟨(R u71 Z312 71),Z3854,(R u71 Z312 71),(R u71 Z312 71)⟩,Z1417,(R u106 Z2263 106),Z2847⟩,⟨⟨Z580,Z4080,Z580,Z580⟩,(R u1 Z1656 1),Z2422,Z3178⟩,⟨Z772,Z1850,(R (R Z2615 u52 52) u59 59),Z3378⟩,⟨(R u70 Z1086 70),Z2025,Z2764,Z3654⟩⟩,⟨⟨⟨Z421,Z3879,Z421,Z421⟩,(R (R (R Z1477 u89 89) u94 94) u125 125),(R Z2301 u61 61),Z2890⟩,⟨⟨(R Z628 u69 69),Z4110,(R Z628 u69 69),(R Z628 u69 69)⟩,(R u106 Z1727 106),(R Z2461 u64 64),(R (R Z3237 u59 59) u61 61)⟩,⟨(R u20 Z849 20),Z1895,Z2646,Z3433⟩,⟨(R u71 Z1142 71),(R u57 Z2081 57),Z2787,Z3721⟩⟩,⟨⟨⟨(R (R Z495 u3 3) u27 27),Z4026,(R (R Z495 u3 3) u27 27),(R (R Z495 u3 3) u27 27)⟩,(R u32 Z1497 32),(R Z2354 u42 42),(R u57 Z2928 57)⟩,⟨⟨(R (R Z682 u94 94) u110 110),Z4136,(R (R Z682 u94 94) u110 110),(R (R Z682 u94 94) u110 110)⟩,Z1774,(R u57 Z2499 57),Z3292⟩,⟨(R u20 Z963 20),(R u70 Z1944 70),Z2700,Z3517⟩,⟨(R u32 (R u20 Z1181 20) 32),Z2201,Z2807,Z3762⟩⟩⟩,⟨⟨⟨⟨(R (R (R (R Z190 u66 66) u67 67) u72 72) u84 84),Z3823,(R (R (R (R Z190 u66 66) u67 67) u72 72) u84 84),(R (R (R (R Z190 u66 66) u67 67) u72 72) u84 84)⟩,(R (R (R (R Z1320 u82 82) u89 89) u94 94) u122 122),(R u106 Z2251 106),Z2834⟩,⟨⟨Z556,(R (R Z4065 u27 27) u91 91),Z556,Z556⟩,(R u32 Z1590 32),Z2409,Z3086⟩,⟨⟨(R u71 Z730 71),Z4156,(R u71 Z730 71),(R u71 Z730 71)⟩,Z1827,(R (R Z2565 u52 52) u58 58),Z3328⟩,⟨(R Z1055 u69 69),(R u71 Z1999 71),(R Z2751 u125 125),Z3616⟩⟩,⟨⟨⟨(R u1 Z370 1),Z3861,(R u1 Z370 1),(R u1 Z370 1)⟩,Z1428,Z2267,Z2856⟩,⟨⟨(R Z601 u5 5),Z4085,(R Z601 u5 5),(R Z601 u5 5)⟩,(R u65 Z1676 65),Z2430,(R (R Z3183 u58 58) u61 61)⟩,⟨(R (R Z790 u72 72) u96 96),Z1866,Z2621,Z3385⟩,⟨Z1110,(R Z2035 u8 8),Z2768,Z3663⟩⟩,⟨⟨⟨(R (R Z446 u2 2) u42 42),Z3883,(R (R Z446 u2 2) u42 42),(R (R Z446 u2 2) u42 42)⟩,(R u32 Z1483 32),(R (R (R Z2325 u105 105) u110 110) u125 125),Z2897⟩,⟨⟨(R u6 Z638 6),Z4124,(R u6 Z638 6),(R u6 Z638 6)⟩,(R Z1742 u66 66),Z2480,Z3245⟩,⟨(R u20 Z860 20),(R u6 Z1912 6),Z2678,Z3443⟩,⟨(R u71 Z1152 71),(R (R (R u106 (R Z2164 u105 105) 106) u110 110) u122 122),Z2792,Z3737⟩⟩,⟨⟨⟨(R (R Z521 u67 67) u91 91),Z4030,(R (R Z521 u67 67) u91 91),(R (R Z521 u67 67) u91 91)⟩,(R u32 Z1536 32),Z2384,(R u121 Z3026 121)⟩,⟨⟨(R u7 Z694 7),Z4140,(R u7 Z694 7),(R u7 Z694 7)⟩,Z1780,(R u57 Z2506 57),Z3298⟩,⟨Z1004,Z1958,Z2713,Z3531⟩,⟨(R u57 Z1223 57),(R Z2218 u105 105),Z2811,Z3778⟩⟩⟩,⟨⟨⟨⟨(R u70 Z277 70),Z3828,(R u70 Z277 70),(R u70 Z277 70)⟩,(R u32 Z1388 32),Z2255,Z2838⟩,⟨⟨Z566,(R (R Z4070 u27 27) u91 91),Z566,Z566⟩,(R (R u32 Z1610 32) u64 64),Z2413,Z3097⟩,⟨⟨(R u32 Z745 32),Z4160,(R u32 Z745 32),(R u32 Z745 32)⟩,Z1836,Z2579,Z3337⟩,⟨(R u6 Z1063 6),(R u71 Z2004 71),Z2755,Z3620⟩⟩,⟨⟨⟨(R u1 Z379 1),Z3866,(R u1 Z379 1),(R u1 Z379 1)⟩,(R Z1450 u61 61),Z2276,Z2862⟩,⟨⟨Z612,Z4089,Z612,Z612⟩,(R Z1687 u105 105),Z2436,(R (R (R (R Z3207 u94 94) u110 110) u122 122) u125 125)⟩,⟨(R u1 Z802 1),Z1880,Z2629,Z3412⟩,⟨(R u7 Z1120 7),Z2051,Z2777,Z3670⟩⟩,⟨⟨⟨(R u106 Z457 106),Z4016,(R u106 Z457 106),(R u106 Z457 106)⟩,Z1487,Z2331,Z2903⟩,⟨⟨(R u6 Z647 6),Z4128,(R u6 Z647 6),(R u6 Z647 6)⟩,Z1751,(R Z2485 u110 110),Z3256⟩,⟨(R u20 Z905 20),(R u6 Z1920 6),Z2685,Z3470⟩,⟨Z1158,(R (R (R u106 (R Z2168 u105 105) 106) u110 110) u122 122),Z2797,Z3746⟩⟩,⟨⟨⟨Z527,Z4051,Z527,Z527⟩,(R u32 Z1544 32),Z2388,(R u121 Z3037 121)⟩,⟨⟨(R u7 Z701 7),Z4144,(R u7 Z701 7),(R u7 Z701 7)⟩,(R Z1795 u67 67),(R u121 Z2523 121),Z3307⟩,⟨Z1032,(R u7 Z1968 7),(R Z2725 u61 61),Z3566⟩,⟨(R u57 Z1235 57),Z2223,Z2815,Z3786⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p2398605 ok2398605)
