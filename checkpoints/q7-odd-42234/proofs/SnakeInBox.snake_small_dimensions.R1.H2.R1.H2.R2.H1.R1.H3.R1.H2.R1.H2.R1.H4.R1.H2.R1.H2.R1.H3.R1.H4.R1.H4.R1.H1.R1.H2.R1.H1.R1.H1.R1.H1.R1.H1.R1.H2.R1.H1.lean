import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H3_R1_H4_R1_H4_R1_H1_R1_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1_H2_R1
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
private def s2458783 : Store4 := (node (node (node (node (node (node (lf 286739) (lf 2023603) (lf 286739) (lf 286739)) (node (lf 89464347826477860678565896) (lf 3506557) (lf 89464347826477860678565896) (lf 89464347826477860678565896)) (lf 1468220762757849154) (lf 53332690001999)) (node (node (lf 117108525670547) (lf 70927023841401) (lf 117108525670547) (lf 117108525670547)) (node (lf 7449468971) (lf 1917034) (lf 7449468971) (lf 7449468971)) (lf 14027432139) (lf 7181459523)) (node (node (lf 120409073868947) (lf 3178789) (lf 120409073868947) (lf 120409073868947)) (lf 3422871575) (lf 8043744303020015894674) (lf 136904835916005)) (node (node (lf 3422855203) (lf 3473751) (lf 3422855203) (lf 3422855203)) (lf 103916399665309) (lf 51133398278171) (lf 16980484325))) (node (node (node (lf 147339658756124) (lf 206716307046456) (lf 147339658756124) (lf 147339658756124)) (node (lf 1400875) (lf 125354526933016) (lf 1400875) (lf 1400875)) (lf 14564335815) (lf 123710025195679)) (node (node (lf 5838675991) (lf 3187075) (lf 5838675991) (lf 5838675991)) (node (lf 167129056133164) (lf 126458199326806) (lf 167129056133164) (lf 167129056133164)) (lf 5302214727) (lf 59930162520133)) (node (node (lf 10805813403) (lf 3391797) (lf 10805813403) (lf 10805813403)) (lf 66524279021593) (lf 119311307415701) (lf 16712016041)) (node (node (lf 8338730055520019054755) (lf 3514795) (lf 8338730055520019054755) (lf 8338730055520019054755)) (lf 69823216705567) (lf 999920078253801626) (lf 13503516619794991923246))) (node (node (node (lf 5570207763) (lf 14020102025498287898684) (lf 5570207763) (lf 5570207763)) (node (lf 837765199746654370) (lf 136350717116456) (lf 837765199746654370) (lf 837765199746654370)) (lf 1044953874766020744) (lf 9371954918371161129118)) (node (node (lf 10330428900450345582600) (lf 3195149) (lf 10330428900450345582600) (lf 10330428900450345582600)) (node (lf 12148170915) (lf 138553498501216) (lf 12148170915) (lf 12148170915)) (lf 8781650092566125297862) (lf 130307497435301)) (node (node (lf 2080595991) (lf 3277117) (lf 2080595991) (lf 2080595991)) (lf 11584834534455804051498) (lf 122610110881991) (lf 13355938164155175485482)) (node (node (lf 125906229436579) (lf 3441003) (lf 125906229436579) (lf 125906229436579)) (lf 6644359235) (lf 68725987057741) (lf 140203773452495))) (node (node (node (lf 7748434236364146507923) (lf 1720445434923302974) (lf 7748434236364146507923) (lf 7748434236364146507923)) (node (lf 11879686315) (lf 116560715481146) (lf 11879686315) (lf 11879686315)) (lf 129207314800843) (lf 123709890961617)) (node (node (lf 1269787) (lf 3326229) (lf 1269787) (lf 1269787)) (node (lf 101716973740197) (lf 139654889193596) (lf 101716973740197) (lf 101716973740197)) (lf 5704933395) (lf 131407277777063)) (node (node (lf 8191210140627843104918) (lf 3260747) (lf 8191210140627843104918) (lf 8191210140627843104918)) (lf 855787295844221098) (lf 14564384921) (lf 59930565189677)) (node (node (lf 6912532515) (lf 3539315) (lf 6912532515) (lf 6912532515)) (lf 1459212463857246274) (lf 123709890928797) (lf 17248886993)))) (node (node (node (node (lf 1335443) (lf 135255098540210) (lf 1335443) (lf 1335443)) (node (lf 101716705222823) (lf 3408255) (lf 101716705222823) (lf 101716705222823)) (lf 15503777987) (lf 69825498701855)) (node (node (lf 117110136316053) (lf 141304359002361) (lf 117110136316053) (lf 117110136316053)) (node (lf 11879702699) (lf 117661971955796) (lf 11879702699) (lf 11879702699)) (lf 14027432133) (lf 15772459235)) (node (node (lf 981886983818403986) (lf 3457321) (lf 981886983818403986) (lf 981886983818403986)) (lf 1396149973103722518) (lf 46734814781461) (lf 1908967)) (node (node (lf 3422904355) (lf 3391835) (lf 3422904355) (lf 3422904355)) (lf 139100905971885) (lf 12765570287955624935450) (lf 16980484269))) (node (node (node (lf 13691617436) (lf 141303956185273) (lf 13691617436) (lf 13691617436)) (node (lf 58827831861283) (lf 138548666662936) (lf 58827831861283) (lf 58827831861283)) (lf 14564335813) (lf 140202833862863)) (node (node (lf 87421443301523) (lf 3260675) (lf 87421443301523) (lf 87421443301523)) (node (lf 97318457409704) (lf 139652339056726) (lf 97318457409704) (lf 97318457409704)) (lf 7449731143) (lf 59930430971941)) (node (node (lf 10805813397) (lf 3522869) (lf 10805813397) (lf 10805813397)) (lf 136901614182553) (lf 990910679573217428) (lf 61030211084387)) (node (node (lf 55528894275619) (lf 3391845) (lf 55528894275619) (lf 55528894275619)) (lf 140200551866527) (lf 53332555817045) (lf 16040943823))) (node (node (node (lf 3422773267) (lf 141304224653501) (lf 3422773267) (lf 3422773267)) (node (lf 1053944579064422562) (lf 1474612) (lf 1053944579064422562) (lf 1053944579064422562)) (lf 58829979639883) (lf 53332690051105)) (node (node (lf 119309428007063) (lf 3326221) (lf 119309428007063) (lf 119309428007063)) (node (lf 837768498751226002) (lf 136354743648356) (lf 837768498751226002) (lf 837768498751226002)) (lf 14027448525) (lf 1062975421309026468)) (node (node (lf 6375596055) (lf 3490115) (lf 6375596055) (lf 6375596055)) (lf 11584834533905444192282) (lf 9076798002144061571222) (lf 131407411962059)) (node (node (lf 125906229502117) (lf 3342701) (lf 125906229502117) (lf 125906229502117)) (lf 13624713411) (lf 105180088500219139439820828) (lf 17248936173))) (node (node (node (lf 46731190509587) (lf 141304358953151) (lf 46731190509587) (lf 46731190509587)) (node (lf 11879686309) (lf 125356808634426) (lf 11879686309) (lf 11879686309)) (lf 1053962173398221003) (lf 9445746397716005191840)) (node (node (lf 50031738707987) (lf 3277079) (lf 50031738707987) (lf 50031738707987)) (lf 101716973625493) (lf 6107586627) (lf 9076870068535266394310)) (node (node (lf 1297054836638056472) (lf 3260753) (lf 1297054836638056472) (lf 1297054836638056472)) (lf 855786745484361882) (lf 123709622493337) (lf 68726792429613)) (node (node (lf 127005338443943) (lf 3424633) (lf 127005338443943) (lf 127005338443943)) (lf 15369543875) (lf 139103053717661) (lf 1153052362330144976)))) (node (node (node (node (lf 1122313) (lf 17114783975) (lf 1122313) (lf 1122313)) (node (lf 101716168319113) (lf 92369177608216) (lf 101716168319113) (lf 101716168319113)) (lf 127007486173379) (lf 69825364451407)) (node (node (lf 954862087250813074) (lf 141304358969569) (lf 954862087250813074) (lf 954862087250813074)) (node (lf 11745452199) (lf 126458065109076) (lf 11745452199) (lf 11745452199)) (lf 15906480325) (lf 15504007363)) (node (node (lf 4093878299) (lf 3244331) (lf 4093878299) (lf 4093878299)) (lf 3825639449) (lf 1531270608053633044) (lf 15638257833)) (node (node (lf 11476967587) (lf 3277149) (lf 11476967587) (lf 11476967587)) (lf 1135011022429913244) (lf 122610379350219) (lf 1957999))) (node (node (node (lf 1433759) (lf 1153058410315055288) (lf 1433759) (lf 1433759)) (node (lf 129204361732267) (lf 1376296) (lf 129204361732267) (lf 129204361732267)) (lf 14564237449) (lf 122610245099679)) (node (node (lf 86871620378770) (lf 3449251) (lf 86871620378770) (lf 86871620378770)) (node (lf 3557187619) (lf 128657491050586) (lf 3557187619) (lf 3557187619)) (lf 14966989007) (lf 13134550210374361710628)) (node (node (lf 14832345237) (lf 3473719) (lf 14832345237) (lf 14832345237)) (lf 136351858360472) (lf 1761367) (lf 59930565173291)) (node (node (lf 55528894341157) (lf 3539301) (lf 55528894341157) (lf 55528894341157)) (lf 139650795946142) (lf 51133398294605) (lf 16040911023))) (node (node (node (lf 10403094675) (lf 140754468700348) (lf 10403094675) (lf 10403094675)) (node (lf 7315234859) (lf 123157382692916) (lf 7315234859) (lf 7315234859)) (lf 12175328519692063703115) (lf 12987084341976450596896)) (node (node (lf 119309428007061) (lf 3260687) (lf 119309428007061) (lf 119309428007061)) (node (lf 33538661834773) (lf 136354877866086) (lf 33538661834773) (lf 33538661834773)) (lf 15101206733) (lf 61029808365639)) (node (node (lf 12819112095) (lf 3342661) (lf 12819112095) (lf 12819112095)) (lf 103916399648939) (lf 123709622509781) (lf 1071986469458690250)) (node (node (lf 1026919682631049378) (lf 3309935) (lf 1026919682631049378) (lf 1026919682631049378)) (lf 15235342531) (lf 123709890977949) (lf 16040927409))) (node (node (node (lf 46732801155093) (lf 140204310257855) (lf 46732801155093) (lf 46732801155093)) (node (lf 15906218149) (lf 138550948364346) (lf 15906218149) (lf 15906218149)) (lf 5167996997) (lf 1859683)) (node (node (lf 102815008792731) (lf 3195163) (lf 102815008792731) (lf 102815008792731)) (lf 828761849185206420) (lf 14698586323) (lf 9076870068535266164902)) (node (node (lf 123705863938201) (lf 3391829) (lf 123705863938201) (lf 123705863938201)) (lf 68723570860085) (lf 16711950553) (lf 16980484331)) (node (node (lf 126455515512999) (lf 3539321) (lf 126455515512999) (lf 126455515512999)) (lf 14295867589) (lf 9298167940976811278492) (lf 1153052362061512880)))) (node (node (node (node (lf 11275534473) (lf 2039929) (lf 11275534473) (lf 11275534473)) (node (lf 8560081976655523119240) (lf 116558433779736) (lf 8560081976655523119240) (lf 8560081976655523119240)) (lf 14027382981) (lf 105784551419033653416149022)) (node (node (lf 1677910035) (lf 17249050849) (lf 1677910035) (lf 1677910035)) (node (lf 16040452263) (lf 139652204838996) (lf 16040452263) (lf 16040452263)) (lf 5436465227) (lf 8634112179769926238370)) (node (node (lf 6241394717) (lf 3522861) (lf 6241394717) (lf 6241394717)) (lf 8120639513) (lf 121510330785941) (lf 16712016101)) (node (node (lf 12013854883) (lf 3375457) (lf 12013854883) (lf 12013854883)) (lf 4228341807) (lf 122610245066907) (lf 69826438324303))) (node (node (node (lf 1204243) (lf 68726792364093) (lf 1204243) (lf 1204243)) (node (lf 102816082649251) (lf 123156577386536) (lf 102816082649251) (lf 102816082649251)) (lf 1044953874766020804) (lf 140202699579551)) (node (node (lf 1253401) (lf 3383707) (lf 1253401) (lf 1253401)) (node (lf 417811) (lf 125359358771296) (lf 417811) (lf 417811)) (lf 16040714443) (lf 128108474425509)) (node (node (lf 2214846491) (lf 3391803) (lf 2214846491) (lf 2214846491)) (lf 33539064487979) (lf 1540282755446358038) (lf 13355938164705535475786)) (node (node (lf 99517145063587) (lf 3457383) (lf 99517145063587) (lf 99517145063587)) (lf 5033730115) (lf 68725718605853) (lf 131407411994831))) (node (node (node (lf 12013723795) (lf 70927023726655) (lf 12013723795) (lf 12013723795)) (node (lf 4094009381) (lf 136351522422836) (lf 4094009381) (lf 4094009381)) (lf 129206375243971) (lf 123710025179345)) (node (node (lf 7969822190145161576596) (lf 3178773) (lf 7969822190145161576596) (lf 7969822190145161576596)) (node (lf 11363464596172608782356) (lf 138554169589866) (lf 11363464596172608782356) (lf 11363464596172608782356)) (lf 1728595) (lf 13208364209916567371814)) (node (node (lf 14966579355) (lf 3342663) (lf 14966579355) (lf 14966579355)) (lf 105015911276699) (lf 15101272279) (lf 1071985919098699946)) (node (node (lf 56627600613411) (lf 3391859) (lf 56627600613411) (lf 56627600613411)) (lf 1613893) (lf 139103053766861) (lf 15906709713))) (node (node (node (lf 86321931657363) (lf 1153061708849987774) (lf 86321931657363) (lf 86321931657363)) (node (lf 4228259887) (lf 1785946) (lf 4228259887) (lf 4228259887)) (lf 7315529805) (lf 6778806307)) (node (node (lf 120409073885339) (lf 3211553) (lf 120409073885339) (lf 120409073885339)) (lf 3825623063) (lf 14430134467) (lf 57731273498665)) (node (node (lf 123156108116120) (lf 3539285) (lf 123156108116120) (lf 123156108116120)) (lf 68723570810909) (lf 9150593986187843240088) (lf 130307900350669)) (node (node (lf 89462576903014139050622984) (lf 3391869) (lf 89462576903014139050622984) (lf 89462576903014139050622984)) (lf 1026937276964839618) (lf 53332690034775) (lf 679987))))) (node (node (node (node (node (lf 548883) (lf 1859795) (lf 548883) (lf 548883)) (node (lf 97318121824421) (lf 3539325) (lf 97318121824421) (lf 97318121824421)) (lf 1468229558850871362) (lf 69825498701911)) (node (node (lf 117110136283283) (lf 70927023841377) (lf 117110136283283) (lf 117110136283283)) (node (lf 4228243495) (lf 2031736) (lf 4228243495) (lf 4228243495)) (lf 13758980293) (lf 7181459491)) (node (node (lf 837756402579759250) (lf 3227941) (lf 837756402579759250) (lf 837756402579759250)) (lf 1396149973103820838) (lf 1744981) (lf 15638257893)) (node (node (lf 6644080675) (lf 3490135) (lf 6644080675) (lf 6644080675)) (lf 139100906021045) (lf 50033349713947) (lf 15906676941))) (node (node (node (lf 1417373) (lf 1693423836756508728) (lf 1417373) (lf 1417373)) (node (lf 58827831877675) (lf 126454038577176) (lf 58827831877675) (lf 58827831877675)) (lf 14027382921) (lf 123710025162959)) (node (node (lf 5838659603) (lf 3195139) (lf 5838659603) (lf 5838659603)) (node (lf 11879702701) (lf 128657222615126) (lf 11879702701) (lf 11879702701)) (lf 6375989323) (lf 59930162520101)) (node (node (lf 10537361557) (lf 3424565) (lf 10537361557) (lf 10537361557)) (lf 101716973658265) (lf 121510330671253) (lf 1908905)) (node (node (lf 1351717) (lf 3260771) (lf 1351717) (lf 1351717)) (lf 8523341871) (lf 990912328639266970) (lf 13503584176538449985582))) (node (node (node (lf 1812127763) (lf 1711436585126035516) (lf 1812127763) (lf 1812127763)) (node (lf 1053937981860438178) (lf 138549740404776) (lf 1053937981860438178) (lf 1053937981860438178)) (lf 1044953874766004360) (lf 9371954918370892693662)) (node (node (lf 88520954929301) (lf 3244301) (lf 88520954929301) (lf 88520954929301)) (node (lf 12148170899) (lf 139653010145376) (lf 12148170899) (lf 12148170899)) (lf 1712209) (lf 1062977070778040516)) (node (node (lf 4228112411) (lf 3309885) (lf 4228112411) (lf 4228112411)) (lf 11584834534455804051482) (lf 122609976533143) (lf 131407546245323)) (node (node (lf 99517413531813) (lf 3457387) (lf 99517413531813) (lf 99517413531813)) (lf 6644392003) (lf 68725987057693) (lf 140203773452463))) (node (node (node (lf 1220629) (lf 14093889002892771967038) (lf 1220629) (lf 1220629)) (node (lf 11611234469) (lf 117660227125306) (lf 11611234469) (lf 11611234469)) (lf 129207314768067) (lf 141302345474209)) (node (node (lf 32437539397651) (lf 3162391) (lf 32437539397651) (lf 32437539397651)) (lf 101716973740181) (lf 6107619411) (lf 135805726941383)) (node (node (lf 1318945) (lf 3342667) (lf 1318945) (lf 1318945)) (lf 855787295844221082) (lf 136903762043033) (lf 68726792478797)) (node (node (lf 6912598055) (lf 3252619) (lf 6912598055) (lf 6912598055)) (lf 1459221259950268482) (lf 139103322218701) (lf 17248886961)))) (node (node (node (node (lf 1597587) (lf 17114800375) (lf 1597587) (lf 1597587)) (node (lf 101716168335497) (lf 3441023) (lf 101716168335497) (lf 101716168335497)) (lf 14430101703) (lf 52232909938767)) (node (node (lf 117110136348821) (lf 17249067261) (lf 117110136348821) (lf 117110136348821)) (node (lf 11879702695) (lf 119860995244116) (lf 11879702695) (lf 11879702695)) (lf 14832771277) (lf 15369789635)) (node (node (lf 1286173) (lf 3522857) (lf 1286173) (lf 1286173)) (lf 1396149972701069334) (lf 51132995510293) (lf 15638257833)) (node (node (lf 6644129827) (lf 3440987) (lf 6644129827) (lf 6644129827)) (lf 139100905971869) (lf 12765561280206010400794) (lf 139104127590605))) (node (node (node (lf 385055) (lf 141303956054201) (lf 385055) (lf 385055)) (node (lf 10994520702001000833058) (lf 139648178307096) (lf 10994520702001000833058) (lf 10994520702001000833058)) (lf 15638077637) (lf 140202833862815)) (node (node (lf 118207768879251) (lf 3326211) (lf 118207768879251) (lf 118207768879251)) (node (lf 1466419) (lf 123159932829786) (lf 1466419) (lf 1466419)) (lf 7449862223) (lf 57731139018789)) (node (node (lf 12684894365) (lf 3359031) (lf 12684894365) (lf 12684894365)) (lf 101716906541208) (lf 972894631594852500) (lf 61030211084363)) (node (node (lf 29140078370853) (lf 3424613) (lf 29140078370853) (lf 29140078370853)) (lf 105015844126878) (lf 53332555817037) (lf 16040943791))) (node (node (node (lf 5570256915) (lf 141304224522429) (lf 5570256915) (lf 5570256915)) (node (lf 1417261) (lf 116560312827956) (lf 1417261) (lf 1417261)) (lf 58829979607107) (lf 12987084341976450695248)) (node (node (lf 88520954912905) (lf 3162383) (lf 88520954912905) (lf 88520954912905)) (node (lf 1482805) (lf 138553766936676) (lf 1482805) (lf 1482805)) (lf 15101206735) (lf 1062977070777794724)) (node (node (lf 6375858207) (lf 3178821) (lf 6375858207) (lf 6375858207)) (lf 105016045559987) (lf 9076770979996205891734) (lf 131407411962027)) (node (node (lf 810742502202319010) (lf 3162479) (lf 810742502202319010) (lf 810742502202319010)) (lf 15235326147) (lf 123709890978005) (lf 16040960209))) (node (node (node (lf 46732801122323) (lf 141304358756543) (lf 46732801122323) (lf 46732801122323)) (node (lf 12685025453) (lf 126456320278586) (lf 12685025453) (lf 12685025453)) (lf 1053962173398212802) (lf 9445746397716005126304)) (node (node (lf 10404224882845128286226) (lf 3375385) (lf 10404224882845128286226) (lf 10404224882845128286226)) (lf 103915996881045) (lf 6107586579) (lf 9076870068535266394278)) (node (node (lf 1297089471455674396) (lf 3342673) (lf 1297089471455674396) (lf 1297089471455674396)) (lf 1548349) (lf 16711885013) (lf 13429720636300764741676)) (node (node (lf 127005338427555) (lf 3449251) (lf 127005338427555) (lf 127005338427555)) (lf 117111747289283) (lf 9298167940976811344076) (lf 1153052362330144944)))) (node (node (node (node (lf 17716936713) (lf 17114783959) (lf 17716936713) (lf 17716936713)) (node (lf 128105521160357) (lf 98966247473176) (lf 128105521160357) (lf 128105521160357)) (lf 127008023044291) (lf 69825364451359)) (node (node (lf 954862087519248530) (lf 17249067233) (lf 954862087519248530) (lf 954862087519248530)) (node (lf 12819226795) (lf 128657088397396) (lf 12819226795) (lf 12819226795)) (lf 15906611405) (lf 15504007331)) (node (node (lf 6241361947) (lf 3260715) (lf 6241361947) (lf 6241361947)) (lf 8120639541) (lf 12544200348022960848916) (lf 16712016101)) (node (node (lf 12013838499) (lf 3342685) (lf 12013838499) (lf 12013838499)) (lf 1135011022429847708) (lf 122610379350171) (lf 69826438324327))) (node (node (node (lf 1695903) (lf 1121531562716496056) (lf 1695903) (lf 1695903)) (node (lf 102815948431523) (lf 116559507521576) (lf 102815948431523) (lf 102815948431523)) (lf 15637979273) (lf 140202699612367)) (node (node (lf 117657945956498) (lf 3482023) (lf 117657945956498) (lf 117657945956498)) (node (lf 3557187603) (lf 136354072559706) (lf 3557187603) (lf 3557187603)) (lf 16040730831) (lf 13134568224772871192612)) (node (node (lf 14832607389) (lf 3506487) (lf 14832607389) (lf 14832607389)) (lf 1531963) (lf 47834326425623) (lf 59930564976683)) (node (node (lf 10773132750418941878306) (lf 3359079) (lf 10773132750418941878306) (lf 10773132750418941878306)) (lf 1144019321196232862) (lf 68725718605909) (lf 17114718415))) (node (node (node (lf 12013707411) (lf 139104060407996) (lf 12013707411) (lf 12013707411)) (node (lf 3288703013) (lf 125356405981236) (lf 3288703013) (lf 3288703013)) (lf 120410416455883) (lf 12987084341976316379168)) (node (node (lf 101715631349897) (lf 3293455) (lf 101715631349897) (lf 101715631349897)) (node (lf 29140480991253) (lf 138553901154406) (lf 29140480991253) (lf 29140480991253)) (lf 1712333) (lf 56631493189671)) (node (node (lf 14966595743) (lf 3162439) (lf 14966595743) (lf 14966595743)) (lf 103916399648923) (lf 14564384981) (lf 1071986469458690218)) (node (node (lf 1026919682631073957) (lf 3342703) (lf 1026919682631073957) (lf 1026919682631073957)) (lf 14161633475) (lf 121510733455565) (lf 17248936145))) (node (node (node (lf 46732801187861) (lf 140203773386943) (lf 46732801187861) (lf 46732801187861)) (node (lf 15906349229) (lf 139650460008506) (lf 15906349229) (lf 15906349229)) (lf 6241755211) (lf 6913040483)) (node (node (lf 120407194837147) (lf 3244315) (lf 120407194837147) (lf 120407194837147)) (lf 846776247694688404) (lf 14295916739) (lf 9076870067985174806694)) (node (node (lf 88521290514584) (lf 3424597) (lf 88521290514584) (lf 88521290514584)) (lf 68723570860077) (lf 15101272217) (lf 15906726093)) (node (node (lf 126455515504802) (lf 3187075) (lf 126455515504802) (lf 126455515504802)) (lf 15369609413) (lf 9298154428528259072156) (lf 1153051262549885104)))) (node (node (node (node (lf 368669) (lf 206716776947816) (lf 368669) (lf 368669)) (node (lf 8560118005452542083208) (lf 117657945423896) (lf 8560118005452542083208) (lf 8560118005452542083208)) (lf 14564253893) (lf 123710025195735)) (node (node (lf 47830433718291) (lf 17249018081) (lf 47830433718291) (lf 47830433718291)) (node (lf 16040583343) (lf 119861129461846) (lf 16040583343) (lf 16040583343)) (lf 5436465223) (lf 1876069)) (node (node (lf 4093878293) (lf 3178801) (lf 4093878293) (lf 4093878293)) (lf 31339638497305) (lf 117112149942421) (lf 136904835899561)) (node (node (lf 15235080355) (lf 3408225) (lf 15235080355) (lf 15235080355)) (lf 4228341791) (lf 122610245001371) (lf 69826438324271))) (node (node (node (lf 1543675923) (lf 1711438235534458972) (lf 1543675923) (lf 1543675923)) (node (lf 129204361715875) (lf 125355600674856) (lf 129204361715875) (lf 129204361715875)) (lf 972891882010476680) (lf 9371954918371161194702)) (node (node (lf 18143619768341) (lf 3178761) (lf 18143619768341) (lf 18143619768341)) (node (lf 3959840803) (lf 126458870415456) (lf 3959840803) (lf 3959840803)) (lf 14966972615) (lf 125909316706469)) (node (node (lf 2214846487) (lf 3440955) (lf 2214846487) (lf 2214846487)) (lf 33539064487963) (lf 1540278906820018198) (lf 13355938164705535475754)) (node (node (lf 125905424130211) (lf 3539303) (lf 125905424130211) (lf 125905424130211)) (lf 5570601027) (lf 53332555767885) (lf 131407411994799))) (node (node (node (lf 14161207443) (lf 69826438225983) (lf 14161207443) (lf 14161207443)) (node (lf 7315234853) (lf 138550545711156) (lf 7315234853) (lf 7315234853)) (lf 129207314784459) (lf 141302345490649)) (node (node (lf 7969822186296669536392) (lf 3195157) (lf 7969822186296669536392) (lf 7969822186296669536392)) (node (lf 11363446580124630417428) (lf 139653681234026) (lf 11363446580124630417428) (lf 11363446580124630417428)) (lf 5839167571) (lf 13208337187768711561254)) (node (node (lf 12819095703) (lf 3162443) (lf 12819095703) (lf 12819095703)) (lf 105015911211163) (lf 136904298930391) (lf 1941613)) (node (node (lf 3154452519) (lf 3424627) (lf 3154452519) (lf 3154452519)) (lf 46734412128323) (lf 139103053766813) (lf 15906709681))) (node (node (node (lf 99516071190675) (lf 1153061708313116862) (lf 99516071190675) (lf 99516071190675)) (node (lf 7449485359) (lf 1835104) (lf 7449485359) (lf 7449485359)) (lf 6241755205) (lf 7181492323)) (node (node (lf 102815008776339) (lf 3277089) (lf 102815008776339) (lf 102815008776339)) (lf 4228325399) (lf 14430134419) (lf 66527500754985)) (node (node (lf 1335331) (lf 3359063) (lf 1335331) (lf 1335331)) (lf 11658617006051033448476) (lf 1794139) (lf 130307900350637)) (node (node (lf 89464347826477860678582308) (lf 3416479) (lf 89464347826477860678582308) (lf 89464347826477860678582308)) (lf 1630279) (lf 53332690034767) (lf 203416228479026))))) (node (node (node (node (node (lf 548899) (lf 1859763) (lf 548899) (lf 548899)) (node (lf 101716168335525) (lf 3359103) (lf 101716168335525) (lf 101716168335525)) (lf 13893165251) (lf 53332690001951)) (node (node (lf 99516339658901) (lf 70927023808609) (lf 99516339658901) (lf 99516339658901)) (node (lf 7449468967) (lf 2064508) (lf 7449468967) (lf 7449468967)) (lf 14832738507) (lf 106993846205060452603936802)) (node (node (lf 981871590655615122) (lf 3309861) (lf 981871590655615122) (lf 981871590655615122)) (lf 1396149973103820822) (lf 51132995625029) (lf 128108608659625)) (node (node (lf 2886000675) (lf 3539287) (lf 2886000675) (lf 2886000675)) (lf 139100906021037) (lf 12765570287955625001034) (lf 15906676909))) (node (node (node (lf 1679517) (lf 141303956299961) (lf 1679517) (lf 1679517)) (node (lf 58827026554915) (lf 128653061865496) (lf 58827026554915) (lf 58827026554915)) (lf 15638143175) (lf 140202833862871)) (node (node (lf 5838725143) (lf 3219847) (lf 5838725143) (lf 5838725143)) (node (lf 11879702697) (lf 136353804124246) (lf 11879702697) (lf 11879702697)) (lf 7449731147) (lf 55531981545509)) (node (node (lf 12684861595) (lf 3473717) (lf 12684861595) (lf 12684861595)) (lf 136901614280873) (lf 990910679573217476) (lf 16712016041)) (node (node (lf 29139809902627) (lf 3309923) (lf 29139809902627) (lf 29139809902627)) (lf 8523341855) (lf 999919527894007962) (lf 16040943847))) (node (node (node (lf 3422740499) (lf 14020102025498287898684) (lf 3422740499) (lf 3422740499)) (node (lf 1053944579064430763) (lf 139649252048936) (lf 1053944579064430763) (lf 1053944579064430763)) (lf 1663051) (lf 9371950412022486253726)) (node (node (lf 101715094462613) (lf 3260685) (lf 101715094462613) (lf 101715094462613)) (node (lf 12550824099) (lf 126459138850916) (lf 12550824099) (lf 12550824099)) (lf 184723389923404) (lf 1062977070778040484)) (node (node (lf 6375596059) (lf 3350935) (lf 6375596059) (lf 6375596059)) (lf 11584834534455803985946) (lf 9076798002144061571270) (lf 131407546245291)) (node (node (lf 125905692598437) (lf 3178861) (lf 125905692598437) (lf 125905692598437)) (lf 97322144410151951708749891) (lf 68725718556749) (lf 9372022478413690945710))) (node (node (node (lf 29138736029715) (lf 1720444884026638398) (lf 29138736029715) (lf 29138736029715)) (node (lf 12684992683) (lf 119859250413626) (lf 12684992683) (lf 12684992683)) (lf 981897982156300482) (lf 9445746397716005191888)) (node (node (lf 50031738724379) (lf 3211543) (lf 50031738724379) (lf 50031738724379)) (lf 103916265447589) (lf 5839151171) (lf 131407143297191)) (node (node (lf 53328528793625) (lf 3178833) (lf 53328528793625) (lf 53328528793625)) (lf 855787295844155546) (lf 15101272277) (lf 68726792478765)) (node (node (lf 96218610196643) (lf 3375481) (lf 96218610196643) (lf 96218610196643)) (lf 13758931139) (lf 139103322218653) (lf 15638077617)))) (node (node (node (node (lf 1597603) (lf 16712130791) (lf 1597603) (lf 1597603)) (node (lf 101716705222821) (lf 3506559) (lf 101716705222821) (lf 101716705222821)) (lf 15503843527) (lf 69825364451415)) (node (node (lf 810733705035423890) (lf 141304359002337) (lf 810733705035423890) (lf 810733705035423890)) (node (lf 12819243183) (lf 123159530176596) (lf 12819243183) (lf 12819243183)) (lf 15906513101) (lf 15369789603)) (node (node (lf 2214830107) (lf 3162411) (lf 2214830107) (lf 2214830107)) (lf 1515577) (lf 1531274456545771588) (lf 16712016103)) (node (node (lf 87650737709102135901454371) (lf 3490139) (lf 87650737709102135901454371) (lf 87650737709102135901454371)) (lf 851282596235411612) (lf 12765570287405265141786) (lf 139104127590573))) (node (node (node (lf 647199) (lf 1153058410315186392) (lf 647199) (lf 647199)) (node (lf 10994736874783114616866) (lf 98967321215016) (lf 10994736874783114616866) (lf 10994736874783114616866)) (lf 14027366537) (lf 122610245099727)) (node (node (lf 118208171548823) (lf 3350935) (lf 118208171548823) (lf 118208171548823)) (node (lf 434227) (lf 125358956118106) (lf 434227) (lf 434227)) (lf 14027448523) (lf 13134568226422340206660)) (node (node (lf 14832378013) (lf 3408183) (lf 14832378013) (lf 14832378013)) (lf 136351858458792) (lf 990909030104334484) (lf 61030211084331)) (node (node (lf 55528357437477) (lf 3457381) (lf 55528357437477) (lf 55528357437477)) (lf 139650796044462) (lf 68725987057755) (lf 17114718439))) (node (node (node (lf 82814444134824463330082835) (lf 140754468831452) (lf 82814444134824463330082835) (lf 82814444134824463330082835)) (node (lf 3020251173) (lf 117659824472116) (lf 3020251173) (lf 3020251173)) (lf 12175256455500821782594) (lf 12987084341976450695200)) (node (node (lf 119307817394325) (lf 3211535) (lf 119307817394325) (lf 119307817394325)) (node (lf 33538930286643) (lf 139653278580836) (lf 33538930286643) (lf 33538930286643)) (lf 1712335) (lf 1892455)) (node (node (lf 10805829787) (lf 3195205) (lf 10805829787) (lf 10805829787)) (lf 105016045559979) (lf 9076798002144061472918) (lf 131407411765419)) (node (node (lf 1026915284316102818) (lf 3211631) (lf 1026915284316102818) (lf 1026915284316102818)) (lf 13624729795) (lf 123709890977997) (lf 16040960177))) (node (node (node (lf 29139004497941) (lf 140204310388959) (lf 29139004497941) (lf 29139004497941)) (node (lf 15906250925) (lf 128655343566906) (lf 15906250925) (lf 15906250925)) (lf 1679437) (lf 9445746397715736690848)) (node (node (lf 10404368998033204142098) (lf 3490073) (lf 10404368998033204142098) (lf 10404368998033204142098)) (lf 846777897163571364) (lf 102157552558725185994768402) (lf 8781695141208057757862)) (node (node (lf 123705863954589) (lf 3277139) (lf 123705863954589) (lf 123705863954589)) (lf 33539064504365) (lf 14564368537) (lf 13429788191944845393964)) (node (node (lf 95668787273890) (lf 3473785) (lf 95668787273890) (lf 95668787273890)) (lf 125907840311491) (lf 8265136760400524181660) (lf 1071986469257216176)))) (node (node (node (node (lf 17717067785) (lf 16577781975) (lf 17717067785) (lf 17717067785)) (node (lf 101716705222793) (lf 102264782405656) (lf 101716705222793) (lf 101716705222793)) (lf 127008023109831) (lf 69825364418639)) (node (node (lf 954862087519273109) (lf 17249050873) (lf 954862087519273109) (lf 954862087519273109)) (node (lf 16040452267) (lf 136353669906516) (lf 16040452267) (lf 16040452267)) (lf 8707854109071898132676) (lf 15772442819)) (node (node (lf 2214830101) (lf 3309867) (lf 2214830101) (lf 2214830101)) (lf 3825541145) (lf 1531274456545656852) (lf 1908965)) (node (node (lf 15235063971) (lf 3318163) (lf 15235063971) (lf 15235063971)) (lf 1135011022027194524) (lf 121510733373595) (lf 61030076833871))) (node (node (node (lf 1695919) (lf 1153058409375531192) (lf 1695919) (lf 1695919)) (node (lf 129204227498147) (lf 117659019165736) (lf 129204227498147) (lf 129204227498147)) (lf 15638143185) (lf 140202699612319)) (node (node (lf 117658348617879) (lf 3514795) (lf 117658348617879) (lf 117658348617879)) (node (lf 483379) (lf 138553095848026) (lf 483379) (lf 483379)) (lf 13893198023) (lf 13134568226422339960868)) (node (node (lf 8117414157133615939732) (lf 3522871) (lf 8117414157133615939732) (lf 8117414157133615939732)) (lf 34638710399019) (lf 52232641372183) (lf 61030076801099)) (node (node (lf 10773348923201055662114) (lf 3408231) (lf 10773348923201055662114) (lf 10773348923201055662114)) (lf 1597507) (lf 51133398294557) (lf 17114718383))) (node (node (node (lf 14161191059) (lf 1153060608667254972) (lf 14161191059) (lf 14161191059)) (node (lf 4094042157) (lf 126455917625396) (lf 4094042157) (lf 4094042157)) (lf 129206509478091) (lf 123710025212113)) (node (node (lf 6789122479188201341064) (lf 3326223) (lf 6789122479188201341064) (lf 6789122479188201341064)) (node (lf 33538661720085) (lf 139653412798566) (lf 33538661720085) (lf 33538661720085)) (lf 15101206733) (lf 61029808136231)) (node (node (lf 10671579287) (lf 3211591) (lf 10671579287) (lf 10671579287)) (lf 103916399583387) (lf 136903762043093) (lf 1071986469458493610)) (node (node (lf 1368103) (lf 3482023) (lf 1368103) (lf 1368103)) (lf 15235375299) (lf 139103053766869) (lf 17248936113))) (node (node (node (lf 10182836931263069331474) (lf 1153061708850118878) (lf 10182836931263069331474) (lf 10182836931263069331474)) (node (lf 8707709976289488486564) (lf 1736788) (lf 8707709976289488486564) (lf 8707709976289488486564)) (lf 7315497035) (lf 7181475939)) (node (node (lf 102814874558611) (lf 3277083) (lf 102814874558611) (lf 102814874558611)) (lf 846777897163456660) (lf 14295916691) (lf 1908841)) (node (node (lf 123156108132508) (lf 3473749) (lf 123156108132508) (lf 123156108132508)) (lf 68723570860061) (lf 136904298930329) (lf 15906726061)) (node (node (lf 1384489) (lf 3219847) (lf 1384489) (lf 1384489)) (lf 15369674949) (lf 9298167940976408625308) (lf 811091)))) (node (node (node (node (lf 630813) (lf 1693423836756508728) (lf 630813) (lf 630813)) (node (lf 8560118009301034123400) (lf 119856968712216) (lf 8560118009301034123400) (lf 8560118009301034123400)) (lf 15637995717) (lf 123710025195727)) (node (node (lf 2080579607) (lf 1157564759124410592) (lf 2080579607) (lf 2080579607)) (node (lf 8781505959783715651750) (lf 123159664394326) (lf 8781505959783715651750) (lf 8781505959783715651750)) (lf 6376005711) (lf 57731139264581)) (node (node (lf 6241361941) (lf 3309873) (lf 6241361941) (lf 6241361941)) (lf 66524279119913) (lf 121510599237829) (lf 15638241449)) (node (node (lf 12013887651) (lf 3440993) (lf 12013887651) (lf 12013887651)) (lf 8523341883) (lf 999920078253867210) (lf 69826438291535))) (node (node (node (lf 1812111379) (lf 1711438235534458940) (lf 1812111379) (lf 1812111379)) (node (lf 129205167055019) (lf 126455112319016) (lf 129205167055019) (lf 129205167055019)) (lf 1044949476048404616) (lf 8265145767599913156766)) (node (node (lf 10330428900450345598996) (lf 3227913) (lf 10330428900450345598996) (lf 10330428900450345598996)) (node (lf 3959840787) (lf 128657893703776) (lf 3959840787) (lf 3959840787)) (lf 16040714439) (lf 130307766132933)) (node (node (lf 4228128799) (lf 3522875) (lf 4228128799) (lf 4228128799)) (lf 34638576115739) (lf 1540282755446259734) (lf 13355938164705535279146)) (node (node (lf 99517413499043) (lf 3359083) (lf 99517413499043) (lf 99517413499043)) (lf 6644342851) (lf 68725987057749) (lf 140203773485263))) (node (node (node (lf 12013756563) (lf 1720445434923434078) (lf 12013756563) (lf 12013756563)) (node (lf 7315365933) (lf 139650057355316) (lf 7315365933) (lf 7315365933)) (lf 120410416439491) (lf 123710025179297)) (node (node (lf 7969822190145161576584) (lf 3227925) (lf 7969822190145161576584) (lf 7969822190145161576584)) (node (lf 11363464594523139899412) (lf 138555109113976) (lf 11363464594523139899412) (lf 11363464594523139899412)) (lf 6107603027) (lf 13208364209916567142438)) (node (node (lf 14966579351) (lf 3195211) (lf 14966579351) (lf 14966579351)) (lf 102816351084699) (lf 123709622509721) (lf 68726792478821)) (node (node (lf 56628003282983) (lf 3473779) (lf 56628003282983) (lf 56628003282983)) (lf 55531042021443) (lf 123709890928845) (lf 17248919761))) (node (node (node (lf 117108257235091) (lf 1148553160883421374) (lf 117108257235091) (lf 117108257235091)) (node (lf 3154468903) (lf 1867876) (lf 3154468903) (lf 3154468903)) (lf 7315497029) (lf 6913024067)) (node (node (lf 120407194820755) (lf 3457315) (lf 120407194820755) (lf 120407194820755)) (lf 4228276263) (lf 14698569923) (lf 66527500738601)) (node (node (lf 2617548835) (lf 3408215) (lf 2617548835) (lf 2617548835)) (lf 11658900734477227884572) (lf 52233044189211) (lf 139104127639757)) (node (node (lf 89464347826474012186542088) (lf 3441021) (lf 89464347826474012186542088) (lf 89464347826474012186542088)) (lf 56630687883331) (lf 69825498701915) (lf 2023651))))) (node (node (node (node (node (lf 141841429446674) (lf 1728691) (lf 141841429446674) (lf 141841429446674)) (node (lf 92919941079177) (lf 3383707) (lf 92919941079177) (lf 92919941079177)) (lf 14430036163) (lf 69825498701903)) (node (node (lf 117108525703317) (lf 70926889590881) (lf 117108525703317) (lf 117108525703317)) (node (lf 7449600047) (lf 2080894) (lf 7449600047) (lf 7449600047)) (lf 15906480331) (lf 15504023779)) (node (node (lf 981886983952629915) (lf 3408169) (lf 981886983952629915) (lf 981886983952629915)) (lf 1396146674166186006) (lf 51132995624981) (lf 16712016103)) (node (node (lf 3422871587) (lf 3359067) (lf 3422871587) (lf 3422871587)) (lf 139100906021021) (lf 12765570287955625000986) (lf 16980484301))) (node (node (node (lf 1679533) (lf 136905775456441) (lf 1679533) (lf 1679533)) (node (lf 58827831894059) (lf 136349643374616) (lf 58827831894059) (lf 58827831894059)) (lf 14564253833) (lf 123710025162911)) (node (node (lf 10256777031044749778962) (lf 3227907) (lf 10256777031044749778962) (lf 10256777031044749778962)) (node (lf 11879686313) (lf 138552827412566) (lf 11879686313) (lf 11879686313)) (lf 6375989319) (lf 59930430971973)) (node (node (lf 14832345243) (lf 3506485) (lf 14832345243) (lf 14832345243)) (lf 136901614280857) (lf 8117540287063797563540) (lf 1925227)) (node (node (lf 55528088969251) (lf 3375461) (lf 55528088969251) (lf 55528088969251)) (lf 140200551866543) (lf 1810525) (lf 17114718443))) (node (node (node (lf 5570224147) (lf 141304224653533) (lf 5570224147) (lf 5570224147)) (node (lf 1053944578930204834) (lf 102266661453876) (lf 1053944578930204834) (lf 1053944578930204834)) (lf 58829979623499) (lf 1843297)) (node (node (lf 101715094462601) (lf 3293453) (lf 101715094462601) (lf 101715094462601)) (node (lf 12550824083) (lf 128658162139236) (lf 12550824083) (lf 12550824083)) (lf 14027448525) (lf 1044961022799544484)) (node (node (lf 4228112407) (lf 3547567) (lf 4228112407) (lf 4228112407)) (lf 11584825526706189451290) (lf 8191327264458147414166) (lf 130307900137643)) (node (node (lf 125906229469349) (lf 3309933) (lf 125906229469349) (lf 125906229469349)) (lf 13356277955) (lf 68725718556701) (lf 16040960233))) (node (node (node (lf 46730922074131) (lf 141304358953183) (lf 46730922074131) (lf 46730922074131)) (node (lf 15906218155) (lf 123157785346106) (lf 15906218155) (lf 15906218155)) (lf 1053955576194228418) (lf 8302034753247350751392)) (node (node (lf 50031738740763) (lf 3227927) (lf 50031738740763) (lf 50031738740763)) (lf 103916265447573) (lf 5839151123) (lf 135805189808295)) (node (node (lf 53328528777241) (lf 3211601) (lf 53328528777241) (lf 53328528777241)) (lf 846779546229620890) (lf 136904298930389) (lf 68726792429645)) (node (node (lf 127004935774371) (lf 3408249) (lf 127004935774371) (lf 127004935774371)) (lf 14295802051) (lf 139103053717709) (lf 17248690353)))) (node (node (node (node (lf 13020446866) (lf 16712130775) (lf 13020446866) (lf 13020446866)) (node (lf 97318121808009) (lf 3539327) (lf 97318121808009) (lf 97318121808009)) (lf 15503909063) (lf 52232909938719)) (node (node (lf 954848893111279762) (lf 17249067257) (lf 954848893111279762) (lf 954848893111279762)) (node (lf 16040468655) (lf 125358553464916) (lf 16040468655) (lf 16040468655)) (lf 14832738501) (lf 15772475619)) (node (node (lf 1946378261) (lf 3195179) (lf 1946378261) (lf 1946378261)) (lf 3825639465) (lf 1531274456545771540) (lf 136904835915945)) (node (node (lf 11208532131) (lf 3178845) (lf 11208532131) (lf 11208532131)) (lf 1135011022429913260) (lf 122610379350227) (lf 9298226494919463764140))) (node (node (node (lf 148439304618014) (lf 1153058410315186360) (lf 148439304618014) (lf 148439304618014)) (node (lf 102816082665643) (lf 102265856147496) (lf 102816082665643) (lf 102816082665643)) (lf 15638143173) (lf 140202699612375)) (node (node (lf 118208171532435) (lf 3416479) (lf 118208171532435) (lf 118208171532435)) (node (lf 3959857203) (lf 126458467762266) (lf 3959857203) (lf 3959857203)) (lf 14027448519) (lf 13134568226422340206628)) (node (node (lf 12684861589) (lf 3424567) (lf 12684861589) (lf 12684861589)) (lf 136351858458776) (lf 990910679573102740) (lf 59930565173323)) (node (node (lf 55528894308389) (lf 3506533) (lf 55528894308389) (lf 55528894308389)) (lf 139650796044446) (lf 53332555816989) (lf 16040911055))) (node (node (node (lf 10134659219) (lf 140754468831420) (lf 10134659219) (lf 10134659219)) (node (lf 4094009387) (lf 119858847760436) (lf 4094009387) (lf 4094009387)) (lf 12175328513094859710530) (lf 106390194929471084095471648)) (node (node (lf 101715094446217) (lf 3244303) (lf 101715094446217) (lf 101715094446217)) (node (lf 33538661834789) (lf 128658296356966) (lf 33538661834789) (lf 33538661834789)) (lf 15101206735) (lf 61029942616135)) (node (node (lf 10805829783) (lf 3227973) (lf 10805829783) (lf 10805829783)) (lf 105016045559963) (lf 9076798001593970114710) (lf 129207851638955)) (node (node (lf 1026919682362613922) (lf 3285391) (lf 1026919682362613922) (lf 1026919682362613922)) (lf 14161600707) (lf 139103322218715) (lf 17248936169))) (node (node (node (lf 46731190542357) (lf 140204310388927) (lf 46731190542357) (lf 46731190542357)) (node (lf 12684992677) (lf 136351925076026) (lf 12684992677) (lf 12684992677)) (lf 5436448843) (lf 9445746396616225063072)) (node (node (lf 87421711769747) (lf 3162395) (lf 87421711769747) (lf 87421711769747)) (lf 846777897163571348) (lf 14430150867) (lf 9076843046387410583718)) (node (node (lf 123705863954585) (lf 3375445) (lf 123705863954585) (lf 123705863954585)) (lf 33539064504349) (lf 136903762026649) (lf 15906726117)) (node (node (lf 126455112851618) (lf 3506553) (lf 126455112851618) (lf 126455112851618)) (lf 125908377182403) (lf 9298167940976811344028) (lf 1153052362329948336)))) (node (node (node (node (lf 11342651529) (lf 1144050661371723990) (lf 11342651529) (lf 11342651529)) (node (lf 8560118009301034123428) (lf 1245208) (lf 8560118009301034123428) (lf 8560118009301034123428)) (lf 1035945575865442498) (lf 69825364418591)) (node (node (lf 1237015) (lf 141304224751841) (lf 1237015) (lf 1237015)) (node (lf 12819226791) (lf 138552693194836) (lf 12819226791) (lf 12819226791)) (lf 1695823) (lf 15772442787)) (node (node (lf 4093911069) (lf 3457325) (lf 4093911069) (lf 4093911069)) (lf 8120639529) (lf 119311307530389) (lf 15638241449)) (node (node (lf 11476983971) (lf 3342687) (lf 11476983971) (lf 11476983971)) (lf 1564735) (lf 122610245066955) (lf 61030076833839))) (node (node (node (lf 13825851550) (lf 2072701) (lf 13825851550) (lf 13825851550)) (node (lf 129205167038635) (lf 119858042454056) (lf 129205167038635) (lf 129205167038635)) (lf 14564335753) (lf 140202699579599)) (node (node (lf 117658348609682) (lf 3547567) (lf 117658348609682) (lf 117658348609682)) (node (lf 417827) (lf 139652607492186) (lf 417827) (lf 417827)) (lf 14966972619) (lf 128108474425541)) (node (node (lf 1302559) (lf 3359035) (lf 1302559) (lf 1302559)) (lf 34638710399003) (lf 1540282755446358086) (lf 61030076801067)) (node (node (lf 95119098552483) (lf 3424615) (lf 95119098552483) (lf 95119098552483)) (lf 4765294659) (lf 68725718605901) (lf 140203773485287))) (node (node (node (lf 10403111059) (lf 2089087) (lf 10403111059) (lf 10403111059)) (node (lf 7315267629) (lf 128654940913716) (lf 7315267629) (lf 7315267629)) (lf 120410282221763) (lf 141302345490653)) (node (node (lf 7969714099905612644488) (lf 3522835) (lf 7969714099905612644488) (lf 7969714099905612644488)) (node (lf 11363464596172608782372) (lf 136355146301546) (lf 11363464596172608782372) (lf 11363464596172608782372)) (lf 1843409) (lf 13208364209916567371846)) (node (node (lf 12819095707) (lf 3227975) (lf 12819095707) (lf 12819095707)) (lf 105015911276715) (lf 119311441764505) (lf 1062978719843958954)) (node (node (lf 2751782947) (lf 3359091) (lf 2751782947) (lf 2751782947)) (lf 8338874188302428700867) (lf 121510733455517) (lf 17248919785))) (node (node (node (lf 10182981046451145187346) (lf 1153061708850118846) (lf 10182981046451145187346) (lf 10182981046451145187346)) (node (lf 1433647) (lf 1753174) (lf 1433647) (lf 1433647)) (lf 5436448837) (lf 6778806339)) (node (node (lf 120407060603027) (lf 3178785) (lf 120407060603027) (lf 120407060603027)) (lf 4228325427) (lf 14698602707) (lf 66527500755045)) (node (node (lf 123156108132504) (lf 3490133) (lf 123156108132504) (lf 123156108132504)) (lf 68723570810925) (lf 16711884953) (lf 139104127639781)) (node (node (lf 22542605918217) (lf 3375485) (lf 22542605918217) (lf 22542605918217)) (lf 125908377247941) (lf 1826911) (lf 811059)))) (node (node (node (node (lf 630829) (lf 206716776947768) (lf 630829) (lf 630829)) (node (lf 8560118009301034107016) (lf 123155503644696) (lf 8560118009301034107016) (lf 8560118009301034107016)) (lf 13356277897) (lf 140202833862875)) (node (node (lf 47830836387863) (lf 3162371) (lf 47830836387863) (lf 47830836387863)) (node (lf 26941189365801) (lf 125358687682646) (lf 26941189365801) (lf 26941189365801)) (lf 7449747535) (lf 57731139264549)) (node (node (lf 6241624093) (lf 3375413) (lf 6241624093) (lf 6241624093)) (lf 66524279119897) (lf 121510599237781) (lf 2040041)) (node (node (lf 15235113123) (lf 3490145) (lf 15235113123) (lf 15235113123)) (lf 69823216705583) (lf 999920078253867162) (lf 69826438291503))) (node (node (node (lf 3422724115) (lf 1711438235534327868) (lf 3422724115) (lf 3422724115)) (node (lf 129205167022243) (lf 128654135607336) (lf 129205167022243) (lf 129205167022243)) (lf 1044953874094915720) (lf 9371954918371161194654)) (node (node (lf 10330428896601853558792) (lf 3178765) (lf 10330428896601853558792) (lf 10330428896601853558792)) (node (lf 12550840499) (lf 136354475212896) (lf 12550840499) (lf 12550840499)) (lf 16040845519) (lf 128108474179749)) (node (node (lf 6375612447) (lf 3178813) (lf 6375612447) (lf 6375612447)) (lf 32439015923739) (lf 12617996332616565440534) (lf 13355929156955920744490)) (node (node (lf 125905692565667) (lf 3391851) (lf 125905692565667) (lf 125905692565667)) (lf 5033746499) (lf 53332555767837) (lf 140203773485231))) (node (node (node (lf 14161240211) (lf 1720445434923434046) (lf 14161240211) (lf 14161240211)) (node (lf 90673421238059478307651620) (lf 1523770) (lf 90673421238059478307651620) (lf 90673421238059478307651620)) (lf 129206509461699) (lf 141302345490641)) (node (node (lf 7969822190145161560200) (lf 3277077) (lf 7969822190145161560200) (lf 7969822190145161560200)) (node (lf 11363464596172608667668) (lf 139654620758136) (lf 11363464596172608667668) (lf 11363464596172608667668)) (lf 5704933443) (lf 13208364209366475784230)) (node (node (lf 14966841503) (lf 3244363) (lf 14966841503) (lf 14966841503)) (lf 7010609527555859234970) (lf 16711885015) (lf 59930565189709)) (node (node (lf 6912548903) (lf 3506547) (lf 6912548903) (lf 6912548903)) (lf 55531042086981) (lf 139103322218709) (lf 17248919729))) (node (node (node (lf 99516339626131) (lf 2105473) (lf 99516339626131) (lf 99516339626131)) (node (lf 4228243499) (lf 1884262) (lf 4228243499) (lf 4228243499)) (lf 7315628109) (lf 6913024035)) (node (node (lf 120409073901723) (lf 3522851) (lf 120409073901723) (lf 120409073901723)) (lf 4228276247) (lf 14698569875) (lf 15638257893)) (node (node (lf 2885984291) (lf 3424599) (lf 2885984291) (lf 2885984291)) (lf 103916399665325) (lf 51133398278219) (lf 139104127639725)) (node (node (lf 89464347826477860678582280) (lf 3473789) (lf 89464347826477860678582280) (lf 89464347826477860678582280)) (lf 56630687948871) (lf 53332690034719) (lf 2023635))))))
set_option maxRecDepth 524288 in
private def p2458783 : Prog := (q (q (q (q (q (ReplayFast.packedGroup 6 0x206a670c7930db1337e2d3852c99bb139444f4cdb8eba210a66cc8991099335e44c885499ab169c4294cd38eba20f2668c1df0db5333e26f84e11619333633a875f07be1ab2665c707112a20ba475c92b140e23aa664c2b50ff5228e4fa88a296272c4c0174cc787f614ea662c0a1060d330e156830499831d0439d8475089932fe03682d8921301c44844cbd8e221ba245fc8bf004132ee18f881e997325f429d4af595ea27a265bc4db196b01c42874cb393ce206a450c2b3113f228444f4cb193de22d42874caf93fa22c645889e9103d32b603882d897fb13dc5fe4cab805e1e84469899513a132a611182290b0e161407280e90896111c586495b93e6256a1c8c3c909060fe21c7c39100460e3a653c4f10b3d3296428884f194717a45814ca180b202c264fc48d09121b0a64ec7b1193707ac3754c9996b211925eac41517a9325e24980290bca1e3a64ac815001a104c649c6e919231bbc3d881ec991f123c1fc4c8d8f621fc2645c6870d8d32262fe8ab2990f1524210854e9647176c5914c85897212b43f84c838ae619b2640c40d0dd131fe26b866e96972d2c41049298e121baa45bc929116e207263ecb4d103531ee26b844098f30a943f84c778fe60a3c3f44c7583ca086a639ca0b1826206a5eac7af0dd124865ea892098e31d6c3614c6f8e161baa636c1d5060531ae1ce8c2e98d32efc4f34c6784de00a2632c327105d318e41d8c61940a27da62fc7a716bd317638f883298b7281c4d34c59973a14da4bfc9eb12fd315e2bb883498ab281c4bd4c539702269a628c7fd189f071c38b86c4989b1e241c4884e932f1a24404449f838e1c5c344876f0d89127624e849e916f22dc4f848d5932e22b601788ad11a9312e1b88342989320143a94c478f3a2172622c2ad05b5310e080836898831e0c014490b916e242a61fca05134d30f63908832987730d441f4c398f0230de1fa86c296071e1c5814c3595e6248a619caf312e530c633986da985f180c4304c2d8c6e30ae3e088749853103c3744c27852e00da612c5ad0c99308e3128878984322143038651093f127c42e493f927e0df260fc9fb12413076390882e935327ec4d448ed934223b260dc80f16f1306638f882c8dbf1e4c36f4c178bba30561f88524982722c44f448ef93e623ba608c15f0761303e43084ab10bd303601780ed119a23c64fa88f09817207c5dc8860981314dc254885c980f0e0c1b14c05899e1fba601c62916a13006389882c97ff0fdc014490989b61442459c8b312112ff631684610b492fee1f5852497f31e340144bdd90262f725fbc7ad10ed2fd641f8bf393ce2fc64fd89f897df15544194bed8aaa20c25f5c70710592fa62af882c97cf2c1448f4be58e422ef2457c8af13692f8e44285fd10c12f862fb854897bf156426b866c97bb13bc2a886250a912f6e318854e97b30e0c4274bd78f221baa5e7c4f1179d2f564578bd393ce207a5e8c4630b492f3e2e5859e979b22dc4944bcb8ab62e2a5e4c7ad10e92f1e4f389fb12420b6a45ac8b512ed2f1616d8bc392ee2f064d08926977f27ec4b84bbd864a20ca5ddc9ad12492ee64f28a05940e28125dbc6d7176b2e044f24bb38c5e153a5d8c5ad107d2ebe4f68822975b281445c89e5103d2eae389882e97530d0449bc8b9126d2e9e3c0884e974b103c5ca4ba38eee213a5d0c56b10592e7e1ff853709561b5a5cec97f13d6282a5cdc40f0ddd255e4f18956973319ec3fd460b89c6182c1ff8536972f13642884b9589de154c2a54b9393da20825c8c8b913ca20825c7cb4b12412e3601788cb1142246c1504b8b913620b25c4c815081e1c342af86ef1006152a489c8f5139e244a5c3c2af06e20b5a5c2c88110392e0e156830f03be0b6c36d891f1703281c4d94b7f891e00a25bec6730d5d2dee09985f1090a124c3ab4b59890a2d625bcc4ef0aaa15225bbc6c70d8a12443c2802896eb12f45b04b738f862dc625e803696df08fc3ac4b6d83ce1c3c3774b6b8f4a1d625b4c80d10112d9e440885e96cb19d43ae873896c727dc4deca0713792d8614d803696bf202c447887496bb222c43d4b5b84720da25acc48710992d5e40383530b3d2d56117836496a7222c43c4b5191162d3e3d98874969b26a45a5c9fb13cd2d2605280a3168d24c649889b993aa26e25a3c1e103c62be657c8006968b018c2874b4390260ea431c887c9683222c43b4b3f82660d8a59ec36302be167a59dc1010b3d26b645989ac967302841824b37861a2cd60ef8302964f2c9c4bd4b3389261d42598c7710ea12cbe1b18b2d900221da595c8110d1e2022594c7fd0ea12c9e45c896e964b1b24361871b03952c2e00381b116152c8e2ec802896430e1c3be4b1f8ea61d641398b1d890e00a258dc88b109d2c663b88852962f1e9c3a94b1591162132589c8cd114b008445288c0913f227c0034b118d2a118c3ab4b0f80e62c360038b0b8042227c4f988be96130c0c583c9e5160b281c495477f8efe232a581c78900511dfe4f989648efb1dfc3be802896031184319859c95ff0e7442f4afd881e151257dc45d07ad2be601788a313ea233257bc8cd005d2bd641d8af3916227f2578c9d7140e2792577c3cb07921d42576c1e70ddd2bae044852a95d30fd4573c1c70d8d2b965718ae5062e071c5184ae5861a0bb4571c3131491) (q (ReplayFast.packedGroup 6 0x97a468c91704bd063647e818c919323fc0c6404d91ae0132017c8d3005d2316468802e8043232401048c391860082455c8c50041001e4558006915322a400348a7914e001a5b7c69716dd24ae18c892a9cb7207c55f4d3580ba34d2677c4ff19dd355627f8d549b9319cc6e446df8cf61b7a62bc32918ad2fde4088bf69ba71c0c6e94c07857e301a699c6f91a6532763498c9c96d71a3c5b54b6d8d262db2709c7191a4936be1318e12875f203c1d74ba5902a2e92663c4831b5d25ee38d88329257028440f89e5140e24ac4bd8309060a07543fc8cc70de1396609985f51caf009c1ca4e558ae220d2605c5fd1815394e230859c9733105437949d993f627645cc4e5188c21d42727c4bf09621fc2726c7eb09661fca4f4ca0b13d627a46714e4b88c21302724c3111671270e4ea89c29c8f103c2ac84389c7b38f440f4207840e10f2722c3a310bd390e00b80de97ab20545ea4c29902a30a2720cbad19cd248e4f589229c57205440449bf93f626fa466c80b10ed23067178799005e23344fa88c11c561d943b180209c7f08bc14e4e3d93f2279a71dc15906c538e62718a889c6f1dcc3ba80289c6b08dc1b04e33823a20fa465c8cb005d38c613382429847204c6114e2f8b8638b61bc883e9c5720f441d837906ee17040104e29850e0a141814e27874a3896304886080db01b41bc82d89beb37d43654e23823a0b62463c021132a231a710c60d1c3f138c29b4e1d8b5a2a2a70dc2ad01420c441838d110a7938665f8897c9147228c0034c4998920d8270bc02107c2230c4a7c9e3129d38564b3894d93ea253262bc72518ad384e0c881d09c23005c06a4b9189862e42707c199032e0d82706c79107f61ba2705c5ad107538260ea82169c0f2e7468249f993f627e441e4e058aee20ca701c26306c138060f0867f0db137fe3c9885c9bfb13143bfc77f005d360e2fe8d829bf708fc1b045478ffe151a6fcc4070a9537de15f83609beb068c16b4d25901e34926f9c80f1065362e1638d8a9be3101c2a24def8c5e21f26f6cbb5103537ae38d882e9bd3138c5454de789ae1fc26f2ca0b10b9378e1f986c29bc30da41b08125163d31063c28c409a6b017c69a4ddf90a61f5c428495393e6254a6eec6af0d6a19dc1f04ddb856a0e741a14dd989e217544288ca71baf16741398dd5824a2d640144dd38d0e2de620686ee875f056c0af8b78875b0ebc01883ac9b2b27f44ce85c31b2a20fa6e8c3a50c2e21826e7cb8f05ad37362f485e70051084e2f185e50051084610982110885372e01280270719372637b881d176a1b6a6e3c2f105da04bc0474dc5911e34b267dc72119f5370e4ec87fa9b831c4c53e4dbf83761b126dec7b5074e21da6ddc2a50f6a1fc26dcc7130d9536de27785550a5136c60d78db11a6536d6005800d1b0936ce2cf85a107a6119a684c6730cea2b3a664ccc91a123412465c9f3119536c65dd82d69b5f0f242334dad825e2c0a6d5c7fb1a1214da4e5c9f3139536a615782d69b4f222440588749b4b202c447882c9b471d7441d4da18f4a1ba26cfcc330a1925ce4f589729b3b1edc43a49ab93d626aa6cdc71f0fd936663a785a49a6319cc37c8d309aaf154c6ab4d97995e20ea6cac1170c99364e33d87931a3d24d64a389349b2315643364cef8016015c6774d8f8e9e0da26c6c05d0205362e02b83629aaf20546ab4d8991162f226c1c8851b052e461fd8440930314dc36b89b9130126ce5c889b29b0f2ee442e4d85859220226c1cc7310b92fae4068bea9b03346442e4d7f83ce1baa6becbf3103935ee15f89969af3224c3364d77903635d6634850c9ae7204c2a24d7188ca1d5a6b7c715186d35b6277854497831a1c0e387050d8d25de4bb8bc105b135ae1ec850c9697204c43a4971969625c2280c009001a14026b4c6750d5d2f264088bc89acf0c145a48302919f233c0174af595ea206a5dbcbb7103535965f9881a9ac71bfc3614d61902221d26afc4e30bf234126aec7811635356e01788d1139e23ec0b44d59873a0ad44308d1b0609267e4d0899e9aaf13bc57e4d55801604046774b6396c61cea6a9c8130a9135463ad86c49a9f0dac41f4d4d86e220fa436c86d0ea1352e37a881a97db203c5f64cd18ce633426a4c2bf06c5351e630883e9a8b20ec6a1cc6110b935065f8899a9a7f03842c34d3d872e21da67fc3fb19fd34de0318d369a77020c1794d39865a02241984d3787b214aa69acd0b101134ce0d78b7c98b7316c4954d31835e1ac23a5c74b06d134be44a8d2d8e3e34ae4078be89a531d6c3564d27881e1c342af84409a4b157c4194d2380e20b6a690c6731a3f077c36c48af83be1fec36c88af13b134761818d1b941624be4f5892e9a33282c4dbc9eb136d345e50688b50a19345634787509a271e043624d11930626844994d0f81a203240304d0d99920c0c4ec89fb1259275e15688b99172275c3fd4d0b8012002c34c4d0992fa27ec4ec4d0798aa2792682c0a10a71340e4b780a1117225ec29c4cfd99fa0b62680c4db0a1933fe3c886d699fb315448f4cfb864a20ba67cc4db0a1d05960b2865099ef279c4104cf5969a1aba679c6f715e31fec578882099e3173c4284cef88ce16925d9c813176533b634c880899d7119c2d14ce98f261b5a673c60310b9339615a830495e72bcc4d54ce38dee) (ReplayFast.packedGroup 6 0x3b3c4068ee89ddf25b45044ee5835e13747558ee512c22b0c5608eeb1dad3bb65ac83d70922123c4264eeb855e2efc60f896d0ce619dc33c8abb101a3b24774c30d1db93b2615782db1b5201cc035836b06da229c42888c30b4e3a3a4b0c4dd0b5225844be899b0a6e14e4325864d02760c3c24d81af09ba3ba433b867912b225bc4bc8947179a161c2c28da901ca03a42378ec892b319e433b867319f201ac4ac4ee9835e137415788fd11fe1fec4c588b5179a161c2c28cf91b520394237807106da05a445588fa92c316a426e82af177e25244b6850d19f2161c2c286730cee19e433a83df00e601c403580e71dce14dc62a89990c96193424c8169089e258447d4ee789422566201800712b13b960d784dd15522a7476b8ee3855e25b47678673061a2a84770c80d1dbb1c344174edb9d562adc5558a3715360c3c26d81af1d9e3b5e5048e709d9f0abc5df8c1f12da0b6c6d486770cf201cc035836d113e22fc75fc5bb1d1f0f7c2864d219d1e21ec3c88d21152a29045648ab314de296426e82af10f2204456886730df222ba690ce8f10f61e447678ebf145e29a4523831d0dfa207c43c89ed102226e46908a6a9d7f3afc5478a3315162a24525831d09c60abc40f887913ce20444b6867315213afe75f8a2d14a6293437e881b10f2279c4f689e5102226e45828eaf14aa0ad45034ebf855e3afc26e8ed71dba28e455c831d10f2207c40889e71db62aea76ec4dd055e16a476e8a3b063a21e440f881113ce27944f78ac5177e25244b68c55133e19fc33d867d19f214342c2860b0c9601ac23b8edf889e229c4af4edd855e3b6443c88111d5e207c51e89e71db719cc4b64ed9855e0c7437e81af103e35dc4f383df07ba2efc60f896d19f20b5c33c807300d63b2276bca9f146a1bf440d887913ce20444b6867315413afe5568a371d7e1bf46594ecf9d1e3b447678a6714ca17e45314ecf9d9e3b565288a4f0bf22932767c2af1d9e3b4e4f38eb09da32a3454585f915113b3e43d8ebf09ba25b47668ab90bf22a7a766c6730cea3b1c2fc8ecb95761edc55e4ec795461edc5504ebf955a2a6c26d887912da20443398aae9d1f3aac75f8a95157e2b245598a6f154a29642d484dd055e3a3c5058a09141a25cc47e8949133e3b1c67c4ebf9d2e3aac7658a6714c228bc5348a4714ca298c37e85a909ba206c6c189e713ca27bc5df894918aa28144cf8cf90b0e161429c88610c9601cc0358ebe9d973a5c7558eb49d2f3aac56f8acd158629145398aa91d2e2a6455b8a5d035e138c40d85a9063a0abc4f38d77177e307c4a4896d07be0f7428782d70b0e19e401e810f1d930db45864ec78cee19e4762c5870c9a00f40878071113e039c761c8f702d13b0626e85a90c96193424e88c511f605a408681150b0e143c4b9898a9d7f05040758499050e3af64788af69d7716a44f389ef177e25244b6899f0a1e161c2c286770cf2192c01e849915f13ae618e8a4b14a2294c52786fd0b52137440d8d8313ce27944f78bbf12923154502899f0b0e2184073839f149629445278a4d0b52137429b850f0c9a161c29c84a9022a00f405d8af711b601d275bc4e30a7130863268c210b762c4a75ace7114163ace6098eb1903e3abe18b831314593aae7558ead1556183454e4ead8bfa180c54d4eab95862aa42fc8ab69d530ad41814ea784621d52752cabf0b5a2aca751c4b109761102750c23f1bc13a7e214842f0fd93a76050853c9d370c6418b8a109d331ffc29183c90b453a5e56686fd14893a561fb86c89d270a5414c81a09d2307ac3794e8f94de39c456f4e8d847e38dc3a94e8b9c6e1d42744c7150d853a1e01a84b70eb2268c1204e858e121ba2741c15d01693a0625d841699c319ec6704e7f9ce2297a73cce791cfb2b6c3ae8acc9cf705640814e7995b639cc5664e779a1239d63ae86ac9ce719d43564e71873a2182668cacd148a334456a4e6f8062190a736c6970c7f0b04404463b8c7e00cc31d4e6b8f9e1f5c3a84e6989e61a544044e6787e210ea732c15d016d398e34886e89cc30bbc17a82c1039936c60508a1c932b26546d8883a9cbf39742f885249cbb14ac09885249b870b0c27a880893c7174c4f14db1907a0dc452885ad149d3256130875296db022406c49e180120b0c4f04a078ce627ee0ef89f592da1b6c4f9c533060d26860c889a093d706bc5c349e38b22175c4d1802893c3020c4efc2f105de09bc0e64995932a20ea4eec56b13b71c3441949d588c60f5a4e7c56b134b1c6441949a38ea2099c3ac49a184c6072a4caca670b5a29924c6c1ad16f9262637c8db0930f1a4464a49839106339a4a2c80d16d900864a28020800f251400348e1928a2382017c995005d1a164e78684918b273c46248ab939e22aa454c9cf115125a64e7896892c3273c4b048a793c6229a481c9e31205239e4f188e691bb278c46e48bd93c622f24aec9f512b9243e4fa890e91b727d446d490d93e62432471c9f311c523f64f588fc92db27ec6e1494993f6262249cc9fb1271251e503898684bf251c12f48c9928e2322026c947009924f64a3893c878b26841e249199342263248bc9a1130523464ea88d0831b27540c647fb93c21fea47fc9df0ff523f64ed87fa91af27743fd468593461a12469c9a50d0913b64b684ec878b25241e2425f9232))) (q (ReplayFast.packedGroup 6 0xcdc0b4831b1b510cfe56d82258ee221320edcd21072e25640ed8a6714c228bc5348a4714ca298c53885a909ba17e41128a6f063a1bf440f8d7713ce27941ee8bbf18aa143c039806b1292161c77d8584844b369c1128a6114ca137419f8961855a25b219fcda7044a29945338a630bf2298426e85a912fa266c29b85390c961934156849b14c2299426e8a670b5222e447f896f123214342c383df1db623d44b484c4844b19cc33a8a6b0f6e29b20edc1db1da225d419f8ed5044a2aac54d84db1331089626e82250bf22a944b08a3492eb2ae454f85f915590cfe4058ed5055e0e5c19f8aa7146a2a6c54e8da7035e13742d48ecd1dc622e4496896f1d910cfe157839709b60cfc2fc8a37156a06bc4ba433f855e0e5c5608a391dae369c0d7892d1d2e22e44d3896f123e3ae428683dd1d95076e0ed833f151e2b2451d8ab914a62a7c5568ec7863a0abc26d85a9103e279c4f289ef177e25b462a8d61933e14dc1e0ceeb0c950cfe19f8a3315162a245258a9509c60abc18e881f13ce25b43398ec71ac22a4219fc33f154a28d454d8a4d153a0c740d784dd07810cfe26d8225067e28b452c8a4f0dfa206c4f389e513de2efc62a899f0a6e3bd429c433f89b60cfc4ccca37156625860d7831d0783207c76789e6867f0abc26d896114820cfc45c89e50626207a19fc9610b5219cc77b8d6109b62b4476c8a3c844b28e455f8a51063a0abc40f89e712da19cc74b8d611575076e19f8a8f159628ec55c8a53153e2ab42d482af09b6076c5df894912da143c2868585078601ac23882250a6e31544cc864b09323bc2112c5a90a1a11c4287806b0786128477841db89b60abc2d4897d133614dc29c864b0c9a126c09d83c1117223fc46b896f1232143c286858500d60edc23b83e31296256c465889f089e076c0d2822503190f062d4864b09360f04775896f128e161c2c280e908de3bc6778867f0cf63b7a778cd8915893bae1e0849b0a1e143403584771de10cfe1cb833f14662a2c5448a4b152e138c1578da71d8e25b4496830f0606077c6c48a909d8f19cc33a8a910f6e2a4a19fc80b072e0cfc5538a351536293454e8da7035e137415785a91dc624b4764896f117219cc33a8ec69d93143c0388a1b0aee20c4416830d0e1a2cd4550433f872e136c19f8a37149e2ad40d782af12eb369c4ba88b90ff6269c4b7891f1d7214341ee830f1d92075c49a830292eb19cc33a8aaf0f6e2ac219fc4db10160e5c7758ef3145a296c6d387911e060cfc468c2b512d90cfe2d484db12fa266c4da85370a72192c326849b02763c044b78975116a251c2c3858501ca03a41df846f11fe0aec19d833f1146229c57b895f1186113c14f81ad11a13c0e339867514aa1edc52b4f018a1e143401d80bb022a0f7450980750aee23644168953113e1bd470084029de716a426d880b055e25845218da71dee25b447f8dab125a266c45a864b09363bca77bc6730cea28f43db8a3e9de7136c287850d00e20f745088577106220b4186870d1ace28f2775c4db072e2b0451c8a511b4e06bc1578ed7125a25f429b8e9711fe235c3fd88b5123226b45e68eb90b0a0efc765c30f0606075c7644eb98b4e2134428875b06d61acc28582dc9d2f19cc33a8eca92b33aac77589591d2e21845058a09141a25cc4bf8c13133e3bcc77b8f011e06138c29b85391dea28cc75c8a949deb25242d4850f0b0a1434326811500760efc2388ef49e072a9475c8a349e032b2475c8a3a9deb3bd47748a2d1dff0abc4b64ef7946e2acc75cceb9103d3bce51c8abf1d72396a775ceab14ce29845398a69148e299453185a910c23bdc26e8a0b177e25244bf8d0119f2161c2c283dd00e601ac77d495994ea3aac4ac8a9f155228d454d8a4d153a21840d784dd1dc628224acc4db12b22adc5558aad146e293c43081af14120c3c767495989b6256455c8a53159a16a41578861141628244b9897f11fa25242868cf90a6e0f042c2847100d63bca4acc4db12b229745168a5110c216a45058a09141a25cc4bf8949133e143467c85370a72161432683df07ba045401d8ef492b325644308ac312c229124acc2af09b6282c504897312fe23f44a485371dae16a42c284a112b13b5e5608a39035e3baa690cd211dae3bf640588789daf3aac76b8a6714c229cc5348a4714ca298c2d484dd1dee2efc4a4850d19f2161c2c283dd00e601ac77d891718aa28344cc886110ba193409e84a5050e3af675e80ea9df714dc29c8ee9028225b407582b11df3229c4794ef794c2299c53284dd0b5225f44cd8a090a6e14e4325864d10c2217424d813b050e22b4462896b11ea3b6c2c3898b12e614341ef84c49db704ec021810d01d523463b088d09daf3aac76d8a5d149628b45288a53149e29342d484dd1dae2efc4a4850d0b0e16141ef83dd01ce03940748ef50a6e245c506886110ba0e7c19e84a515ee25b433c88a29deb26a42508ee912da0aec4538ee712be230c37c844f0ec22632774c6730cf23b9a76dca75055e3aac76d8ab9159a2a7c55685a909c63b5c5df894912da143467c85870b0a0ef4038806b01ce11c477485371de71284778c3e31296254c44f867f08053ba648b8c55141a26644308ec1873e3b02772c8e7119d3b6e1578eab1db613747728a39148a16a476b8bbf12da143433986a5147a) (q (ReplayFast.packedGroup 6 0x203c2b18c0099530e7c42f87910f363ad45584bc5834a06ac66743378b521374157831b00e232d44b78979128e2f342c3833705b10a7e18d8071178a32d212fca0d133e28244a48a0b12e60abc1998f17152a2acc26e85a90bfa23f465a85870b0a19c407280e901ce11140038ac904be2b5c75a8777109e21343ab813304ca0a542f68241091e0644364425f878628244a48a0f19521a0c22384490e5e228c44f88bf15ee0db40d5829f04bd001e1e186750cf2228c00388f912c605a4327846f0932113a78bcf131e2e29e278ec80f0abe300278cc4df09c2227a78bc80f141625cc78b8f191e3e13742d48cb51e42158c5128f1d14413c864168f1b9dee3c6a78fca8f15263c763898f049e33203c2af82af105a3c6426e8ee31e3729f43808a7e9e332a3c3808ef715213c5e4078f17061a157c4184f17835e203c50589231b520dac78c8f170dea2fa278cc55f0ce6282478c87f51d9d3c665f58a909e2f282c4d58f170d5d3b0634386ff1851063653d818d14910f0627588a6831b2a1c0c681db14623b0453e8f13035e0c7415786fd103a279c60f82d713ca28142778861066e3c6455a8553183e0b6c03189490a520f042d387f50b0d3c660d7831d183e0b5c1b586fd09de154c60f82db00c626a429583d90d6a3c5e3ad884e9d833b04789c5fd14f13b0677b8a8314fe15545f54d378aaa203c41648fb835e0f064d48c1f0d6234dc16d418d83b63b041e085f71e262b0c5608a3915562afc52888fb063a18443098abd1aae063455d4f13878217dc76081db1e2617f451b8a4f156a2acc18e88fb1562355c55786fb0f26207478ac9e5140a2bfa789c3c10bee3b040ed8adf148a2b8455b8a5d11f60c742fd85ff15b6355c56a818d8df620744f3818d13d93c463408f0f89d225b2785c1690ca506364dc82af0cf625b427584e91e021b643cb88cf114e08a40d2818c9e0307740ec8af887830f045434ec789861fba6c3cd8710390f0676081db0782296c5218f010d0e1bfc78743c187823b1c7858a0b18263c367588a829e1721743c988fb15013b1e7638f0b1416304c78686871e1f355c5d28c29097e05743204f0d95a2348451e4f0b9d8e21743c88a7f0d0e30a2784c6c70d8609c40e54ecd8f021fa2763c6ff14fd3b161b681ab05ad252e4a9894a9d83076c2aa880f180123ee3bb88fb1b9a21326b0c4eb09d2039c57c48fb8f1a1a24427826f04ca1b243a9875707de12e464c433f92b622fa0edceab03b61a6c47d833f152e2ad45608a5b154e2b842d482af1ce2238626d8a0b141a25cc4bf8d6111f90cfe34d8eab11c20cfc56f8ac3148a2aa454c8ab71d8e297219fc8e11d560cfc5448aa5146a2a6c5268a9d09ba16a418e881f13ce27944f78bbf129228144cf850f0b0e218403880e71d810cfe4708eab067e0f065168a591ce2282c6098317103d0cfe75588e11d8a0f0451c8abf063a0cfc72d4ec59d9a28da1e0c2af0d3639c42718a0b141a25cc4bf8c1311fa267c29b8ec5103e0c741e08a329d8b2a541e0c5a907813ad634487770ea221344278b591e0523865438eab11c22a2454d8a4d153a137415785a90e263c145518e7114162824506897311fa25244cf850f0d021a0c76248e18d363aac3898f051d6a295c5258a51149e136c2d48e7114162824506897312fe25244cf850f0a1a14dc29c85850b0e193401d83b7088e039405d83e300ea23844a84eb5855e3c147558a7909c63ad455e8ee315761a1c406882f1ce2282c497897f0a6e0fec37781d5061a3c1e1ce8ea89d6b0abc7828eab09c63ad47718ef7147d3c163448777109a213c361848f1e0704cc2f64eb59d563ad448b8a0d1ce13ad634d8eb5101a1a1c271853707f63b5c377829903da1a1c0c78d129d6b138c7388c59055e2a442d48eb51ce12e765ce885c9df701c42d4850e9d6b282c506897311fa267c1e048fb83b63aac75a88fb156a296c5538a4315c2138c77d4f019dee2b4a77dc7131ce23bdc5058ad312fe2034682882d0ade28a277bce71073a0c3c0ef8ef691f72a1c47d8a489def346c75448fb91f629ea77ac7130d8923ee75588fb146a39c4505892f1dea0abc1ce830f16693bd65508701101a2e8247dc8fb14f13bce076807711ba23ca778c39d060923ee47d8a309c0f381c7384ee38cf61e4c4b68c399412217247dc8fb0ce21c4c61c48fb89c60abc2818dab12da22e447f897d1336282448f89190a72218447d81a30f020fd46dc4ed78d0e1c0440686e89d6b29245438eab1dae3ad45204ed79d563b5c7384ed98f021b0a76bca0b182634845414ed58dfe1ba2766cab31d970c74764c81f067f27945028e7083b729f431d8333067e076a75cc6af15ee1d7c4524e9787420e7c5894d21863a207a19fceab14ee29e453d833f1491299650582b511f925660748b0c867f28c44b4833f055e138c4ac896d141225d24acc95912eb218454349598cf219dc33984e3141628244bf89490a6e161c2c280e91dcd0cfe15784e30a060cfc45c88ff123e245c4ac8538867f169c5428675067e06bc6178a0b124621441b5830f1b5125660d782af09c616bc2d5830f1a0a028c6d482db00ee0db446e88c291f7051c1cf885d0952231446588df11f625d42c3864d01ca25624bac2af0b5e16ac45f836d05ba36a401d831b00ed25a61ce8a8692b3) (ReplayFast.packedGroup 6 0x3cdc507850d07be0f7445f806911453d063848c2887b7232c57b8f1f07b63cdc50743db80de019c45f83db11453cfe33c86771145001e0038a7a9e7b1a1c3448abb1e771e4c55e4f398e2a1faa003c00715093cde26f84e111453cd62af85489e371a243624ecf832e0902763c92d14120c144308be1812e2f82493c90703f50cf640f89e7183e3b1475a89ef133e279450281a505aa3b3c1d0839f10b609ea003c33d000e249c5434c018aee3002610c4db1551249e4938ec718423abc5204c219d8e249c75d48a98ac2103c2a5427b9e3605a461041f9855e207c4f38c1f05b601c40358ec51d6a279450289ed116624e442f88610c12181c13d88a911962bdc45d891b11e203b41a4818500260a840fc427b84f60a0414281f9069203b447988bd00253cce13d828503f53b2e1408b1291a725b428883bd11a522a640f89e7177e3b2a16ac81f13ca281443086070c12217c4f38c1f1d6a24e45df81a5055e22a449c8bbf035606940d782af0b763c7c5e288c715ee25b43cd879f0502234c1de834105aa1442454cf271152137c2868f31877a25b2454c8a9114e23d446780ed05020d22767c81f13ce307c75a89e5140a2efc42e885f0c12181c1cf8ecb9196233c57b88bf1e3e0f6c79388a69d8f249c2bd8a311d963b1c2fb86090c0e180c541881f13ce2bfc42d8ecf1e623cca767cc1f13520abc0d786fd0a123b3a799c81f13ce307c75a8939055e213c426836b0b4e0d0c1a08dd71e4f13840358a0e87b7137c1ed850c9def304c49d4ee5860a38a477280a69d8f3b2c157886107420e7c541881f13ce27bc60f899f1d6a3b146108f1b02d201c477b8ec705b13c6e47b88f911963c7c785c49d0c953bde03882db034a3c2a765ca0b1826207c541492794620c3c5188f271dee0abc49385f70c06216c7998f1b12763b2c428836b068603842cf84f714ed3cce1998791109e21342ed838d04d61c7c3f5492794623bdc4938f1b141639c278dc9231b523b1e1b58ecb10a1249e3c88333109e21341b585a70bb636a41c6892704d6267c763864a9def3bdc0d78e710bee180c78d8f318f023cd454f4f2d9d9632c278dc1af0f220ccc427884d0bb60e341358a7d0e261faa785c84f109a0dac2d3807105b2249c45a899f196a1454326864b1e32059c23b88be9def3bdc1d08f309def3bdc2fb86070c063c2a77bc1af14fa1e040d78a7d03463c6c77b86c50d0e29fa793cf271e5a2bfa797c67515453cb650589231e593c9e57f8a311e5e180c30386090bee3c2e50589231d6a282449c81ab034a0abc2bd8f33073e29dc4678af709ee32c4765884f06d60b640358f0b1e4e229a799cf3314ee3cd676584f719613cce50589231d6a282449c892f055e15ec427836b05b20d0c035807101da23cc47380a706093cbe518885d1416248c7628f2f1e663cb66d4836b1e593cce1d0885d1e6306bc53e8781141224e4505892f055e213c1b5834302820c12797c39d0af621745058a091272248c75a82af1e5a0dac16c834300d601c407688f511de23dc0b48a0d133e22ac2dd864c9e5b2144765884e9e5715dc5f54f298abe110a793c4df0d0223f2792c697046a1d4a791c4db0a713c560508a109d97176c5814eb5855e0dbc03982d8867b001c19e8eb515c23b2c766ca4315ba180c2fb831d103e279458282af1e2a216c7664f2185b2043c1a14ecd954e290c56e831d152e0c0c0ef8ecc9e2b290c56e831d1e2a207a765ca431d962b72785c8f1121e08b41a3803d01d93b7e343876f1dbd3bce3438edf8dfe1b12766cd5715a53ad675a8a749d7319d43cd8eb89d770c745414eb586663ad245bc1af0dfa22dc6d44eb58baa2144426827309e20e346588125025e168c29684b70ee2331a6ecc1af0d690cf60038a85067a29d26ebc281181932c6428884d1bae167a654c03d1de52a2e3be884e867b0ccc19e4499896e331a12fc25f06850cf62ea8851109a09cc2788dd9067a04bc0148b590b46014473d433d89e217540c6c56b0a51001e0c6800714ba292c5168a5114b6293c24c8a591516294c7588a4b14a2293c2d484dd0bfa279c4f28949140a161c2c2886110ba0cf43c8896d1d6a1cd452b4a8b8b5213742fe86fd1036279c4f28949140a161c43080e7073e0cf475d44999496294452785a909ba12645298ca9056a2a2a654ca51149e17f47384a8b941625cc47e850d0ce20f643898ed889330ad42fe8e710b5213745058a09141a25cc47e8949133e143433b86790cea161c2c2864b07be03a424c8ede941f32c440f49998b623a3a003c00714f5097e49e8a0e83b70f642884007950e06340ed8a31000e0c7412f85fd0c12181c5458ab513322ab440f89e713da27944f78bbf183e26fc4598a05133e32a457b88cf119623dc48d8ecd1e0a3c7c65a850d0a1e01cc45284771e153c7e2df85bb11493c1618e8ec5855e3b12766c8bd15160c7415787f509be138445381a505b636a403980710a0e0db40b488a50ca6130c237801305421c540fc8f051d9a061455887910e81266618e881f13ce307c4d48819055e06bc37e89990a130b6c3fa85090d61097e7658a30800f097c54b8ab515ba17f4738880f0bfa16a426e82af14162824506897311fa25244cf8cb50b0a161c51480e501d2039c2b1800718022b2a12fc25f1ce217f46968ab29e2f)))) (q (q (ReplayFast.packedGroup 6 0x282c50488fd127219c41a186c501d21c04453867d1575287e55582af06e216cc6a689fd13ee248c50282d913d621840388ab9143e3aaa45bcaab06e22afc45b8ab91eb627f44fb8c13140a2e1442f88610dea1bec3c88f3d1e2e3aaa7adc371055e353440f89e713ca24e450283430afa218278bcc291575264e555837106662afc45b8ab91e2e264c5e68a0313e226545c2875b0dea1bec55d8f518d0e30da4c9c371157e22dc55c8aab1e2e36a40d1899313fa304c5c286f50df62aec1fa8c8a93270dc46d481a503460abc16c8ec5157e22dc55c8aab073e0e8419989951a9a1d6c23f85b9114a231c57b8915138e18447a889931ec63c443b54f5193ce28245c2885d0dea3cf436249939272264a78bca8d0b6635344fe8c131cb528763548007073a3c846448f75103e2acc50e891f179a28145018f7710c128766448f2113d62ab478b8a1d1ef221845048bf100593c5e6448f5113ee28146178f1715353d46644802c9d873c2c32688cb022a3b0a6ebcf7b00ca375a74cc4ef0a55375e2fe8f0b0c962bdc45288a308de13a42c24d51825a037a644c5ad0bfa35346308860924316f46a689fd13ee304c502881f19122182354c6a9148a0c3c49041418282010c0764bed995e3532490cf510d522a642788a45055e001c1b8892115be2fb44fe892305b227ac5668063153215ac698c3f50a552fb654c8a4509e2248456f83711a9a2fb449289ad153215ac2d3852507b23d945f58acd1a622b52606c6730df21ac25f6c5a7055e0b645d4c063031924866578d4d0b4e24841b88a99116e2b341578f66932700f4020834712da09fc7b646a99ea215ec00386a914720e741878991855e0dc44c88abf132627f44fb8923126e281416c834310be2184607810f007a35440a28c0c93270abc1b88d4d107a11fc5d485c9022604741a182d9124624ea4c8c2af06e21a144c889f7126e28141a1814510c1264615783711a9a20f423f8ba91162172449d8113068517262e488ab13211a166578371116e0abc6a6883d116224ec342811d131f248416c468588fe0abc1b885c9131e264c4c888ef00423b141288765123e2f341a389f101da2e14000800300961bec34288b88d533d442bd82af000e0dc41ce8f5b146613c46eb830d17da21845058a091246304c5f889391a9a38bc41e83430682169c2e080e10442094446188dd12061aa45208e990622284274cc4f10ade20c429485250ffa2004406880f1d32018c03e8ca70b46003c7be82dc8d530c7c40d82511efe01dc16e817f0d513dfe000803d05ba1aa635481b497db0c343018a351d5e2fb45204dd7855e0dc47908dd710c2282c504892317e224e46d482d91a9a0d0c1a0824d02fe00f42e088c3118e22ac481891511ea06d40768cd3005608b26ebcf21055e0dc430486071efe27f44fb8923126e281416c83430682217c01e8dd69eff180c51a86070c1217dc79083711a9a20f42d385c11d96207c520880f0aaa34dc292841d1ad93b2e15789e713ca307c49c8a051b520d0442f825b1d953d6e1878f5a9efb12dc0d18643034200c40f84f5b9e42259a016c02d1e430abc1b88f2092cf15ec157837112ce27f44fb8923126e281416c834310c200f430480ed11e623747bc807692cf15ec016c2af06e2353441e85c117523ddc4308a0b141228344918939133e0d0c4528f5b12ce00b409c8651898a1942790ce2f13fa27dc49189371e413dee7178c3500d93de63038609055e0dc47bb89fd13ee248c49b8a0505b20d0c1a0885f00ca375a7bbc6070c120abc1b88d4d107a17045d488a5118e2bdc4e38f7710be282c504892312723d6c1a14f77855e0dc43cd828106821dac49d892313d52ea61578ba89eeb0abc1b889e713ca2fc460f8939140a3534717834310c217043048f5a9ee71c7c41a4f718076139c29c4f6f8f262b427b6c73104593dae2b58bea9ed30fd43654f6785b2018c1fa852c9ecb0fd42924f639b523b140d28b0c9ec3139c02185389ebf0fbc2924f5b855e3b1416c88ab007a23d407644ed800200142764f0592423c127a8c0071ea22b0c522830f1eb53d7609e864c9eb716f46a689fd1826248c4b982af06e2207c6d482d913d62b7c0d18071159a28ac78b8aa909b6340447e83d90ce21c643634f51800e0e747a88a7a943f3c5c50f4d51855e0dc43cd879f05022af455d83410d1e1c1c49d893d1246280c6d489eb107a068c6a88ab89eb30abc4fe89f7124623f449b83430682062c39b822d003606ac076806b05b93d5e47788be97533b141288ba9123d3d5651c82af06e22afc18e88b71572396c4f389e517e224e4502883d0682217c3ad872d04421e4479e875315793d4e39b822c9ea316f46a689f7140a2184303860910be0dc4157893706820a041a189fd124625cc2bd8c09118a2bdc47a80ed00e60b74287817f1e6d3d3e03982dc9e9b181c30485bd1a9a27f46098f4d1d6229027a6c57b0b7a35344fe892312e60abc1b88af711e23024076807305ba143c0d28f3698131384035850e8c2b18546044f4b895214da62cc61518b2311a7a4c31d055e0dc44f389e517e2307c49c8d4d107a3c146d48eb505b211fc0d2806b0a0e22fc46188a7117223bc486868101da08b41a34f0b8c0e3c2a003c00714913d1e33a8a569e8b2144427878d16453d0e4658af71e3e) (q (ReplayFast.packedGroup 6 0x1de63bd877900513f461938fcf81120bba7e6c02500461e3a7e5c36b05e53f2638f8442879f0f3c25784169f8f0ff41ff8af89f8b0e241c5802896ff213c426838907162dfa7e1c84f109a1b140998c669f7f0e141c38fbe9f8324d43fd4fbf9b9a00a4248884c9df7137477d4fbd81f2168a7ddc76f0fd13ee61e384169f6f138c47e46018c023a727dac12706cd3ece1b1826506d109f613e818504553ec66a48367052638c27d7c1c70d893eb63578fab8fee0b5a7d4c15302e53dd67ba86ac9f4f19e415888fc961706a45854da18d1e36827d2c3770ed220f27d1c679056225b27cdc8a51f352f0e1b885b305b22f0c2874fa182aa02c27cfc6911f3b1a4c0074f9b894e052c57b4f99860a0a0c1834f978a5214ac0998bfe9f2b005c21f4f938dfa20727c8c3f119113e3e3088c469f1b1e943754f8b87ee358a7c4c4dd0b0d3e1e027808c9f0b22644284f8382fe09341164f81830606d27bfc4db0a72341c40f4f7d93ee251c2c24f7b916a23fa7bcc4db14653dde7bb8af691ab13c42e585288c33235430c4f779e7e22e27bac9ad11ad2fe63c58bf89edb177c7b3c4ef0a513d3e010896a86df0abc1b78f4e9ec729fc6ab8a7695fb156457e49db901a276a7adc5c304a70dd441f41ff84b620f20fec1ff03fa094c1504f5983be3aa2790cf2114913d463818f50917b22f44614f5589ba14327a4c0e1068d3c860038a869e3f0fd4644c4ef0aa614920d2c03b014d062e2ab8528800f001c53d414583163db2016c5771349001e518800706e20abc016839d191229d42de8d4d13ee24dc502834310c2303c42f8145055e27dc49b834105020d0c4fe8923005e231457b891511ea3d642708f3701da06947a74c35986a3532654cc3505b100b60038371055e140c78f85fd0c120e747a4830f1e4200b44fe89f7124624dc16c8ca906853d3627784f11d553d26157831b1ef617f47bc4f1f873a32244308a0917e20c3c0164f1789ca14da789ca051de329fc765cdff15013b166a68d410c9537ce2b18df29d87136c29b4e5b8aee276a711c55f15f9277640689dc916f19cc47e41f99cf6168a003c007116e07e26ebc56b1ec9264e6db8b8f194d264625a8466916f225454246859c4616720fcc1f90d0a290418788b692cf1dbc361492184ca1d4a45bcabf06e20abc45b839d152a24842de8d4d13ee24dc50283430682217c7788860916f2afc5208371055e259c5598ea50bfa32246a683a1073e27f44fb8a011246251c502899f170e0b6476281a51bae3b0a342c1f91d9628e418e88b70af61a145468e5b1eaa0e841cf8f48916f264c45b46858a060c742bd899107421a12778c2811e993b2e7578bad03f20e744308c0f0c12207c790837113ce2fc46a6883d0b823b2a5f6c5bd17d9259e1ce8f210a060e744b34d138dfe1a1c6894d2195ae19d456441f983f22a0c5188a0b182634820fcc1f914f53b3634b88089d7325242c641f983f239c2759c15900c1388e0ac85a2997f118c0074b8f8246014404641f983f22a0a16ac1230a5909ee0ef8ad083f307e42818ecd14620b5418f881f13ce17f40fc8ef1073a217c53c831f183e2e3c49c85f7055e175465380e106860dac42989a90c0e182413d48d38df6077c40e8b071d510f6e3be885285ab0b540fc433d855e388a16ac5fd14f2180c2fb82af09e20b545218a29154e0c74690855713ca2c141ce8ea9060a077c04b8ad3102a152216ac4f10bee1754653859d01c2180c16a8eaf146a284440f855713ce14a429289391bb6021c241836b00520cde3c4885285ab34844f3893913523bc43038609055e0e7442f834306d60dbc429827b8f021dc453e8a81035e1bf475c41f994f607e47898a31067a29d44308337197e2acc2df85bb07b507e616a81f9146209ec4698a74978b1ddc42948d38b7e16ec54183db80e20c6c430839f074221741578cbb1de2279c5df8c1f05b606bc0d283db118e311c3cc8bc511a509ee13d8a749c470dbc711427b8b7e2a0c430839f07423bc413d41f98b4e0abc2fb860303f229045198a3509ee167c07086070c120e7442f8f171d6624ea78bc3490686093c1408f1f15ed0b5673882af0c12181c30181f9148228cc757881f073a2bfc79389e713ca2efc60f8b051dca3aa47148071196a2bdc16d817d1e6d07e616a8a750af62a0c1ce81f8997f21841cf83a1197e2a0a782c1a505b532fe65d83db13de267c78542d585aa29d25c7c2af06de32fa16ac57b171e2a0c038831b055e32ec4f38c1f05aa0b6a5c7c39f0c0e182454183db80e20c6c1578cbb1de2279c5df8c1f05b606941ed433d94ea2a0c430839f07423bc45c7827b9a4227bc4cf827a83f30c7419e81f8971f0c7440f8b8f1d693bc618e8f049c3b0dcc41e8251068128de3b4898c943f0ad47784007800e292250ec0810269280e430839f074220fc41d864b1e160dcc23c8b128d531c54362457d8e0e30a2074c68f1e81001e54386a9000e15f418780e88e0316f470e40e98d52001c074857d947228dc1ce8c8881d31aa4157800706e22874555839d01d2247c5e68937140a280c1a188610afa3532074c39d116e287c54682af06e236a476282d913d6068c0d28063157203a44fb8a0510c21c4c69b8eaa81d32aac1578371066626546a6875b08fe169c2dc88c31b6e3aac54e886109c6) (ReplayFast.packedGroup 6 0x16b43255153801202328a8c883107514062808808a29f221c2de8d96a29b0dc480d514b80e20c4416c51498c0e311a8a3c089228b0c8c178514386e220f28a0c811101144fe12c825503f544f637f86eaa27706640f6513993e6341260ec329183944de0c881cca26b0e0c42951338ada14a2898c23f0ea535966b2883ca25f02241794bb389ee2eca5d7c9ad175d44b6191856d0112390a7d6c9a9183e3eb2895c6f7110e206a300c3ff0c0144a638f8da4a24f0ab4183492990221eb449451258f3e2d9c1419114a24726a4356512180a62022724c2ad1c91447e005808ca23b351c42f511b8b7a20ea88cc56f13b5386630184db0b7a14dc70c883aa22f3f247dc8440a22b19cc36c51138eba19d466986af06d6068c1765111831e0732887ca0b12fe3c8a688c6031672344474e510d90c2442e0a38538a213136c6bb51078b8e20fa882c585107611143ad8750a2071a841f1510189fa20227a5c4ab1e95185662a8a050c292cee27f8b3aa1ff070417950fd8f3e2d9a87dca0b141225cc5f88c710a1943e66199036a1ef16cc7aa50f590262022879c1a316f943c6231859ca1df0f4420b50ed911a2142875c81b169a1ac2874c77119b1439e0808366a1cb1d7435750e386e20b62719cc1f17e20de471982de9afb35f441d4f4f9e9e131204ac5770ad60252870c3cb07f1437e08085a2a1bb07cc10c50db92da24b459c4eef89c63bbc828405b80b601644044f0585623c127afc4f31ebd43661ec86c298e30f64638883a8de31ff437850d781ba037c02780b68ca30084452896b15ee04f432850d5811214a2869c4411f72110a868c3831bed417e408905e93e71fe44f950cf847e1d5a863c2f105da04bc86350cd857e0bb4865c37f070200a2864c2c10d1a0bc417686c50d8e04bc24890c784e600a2862c603110a217429b84a90805430e1d3823d0f7e430643e87fd0ea542fe11e836105361d4a85ec70f177942ee400836306d204cc1328028a1730c941938018a16f006421e50b592322832859c4ef0aaa1492858c493026600a21e0c4e9078142be40a840f174a3d0473190ad81563e7279fc9490b0a3e2443084a5028600f40878287118a233c57b88f5114e3cfc07582bb12d9360e2fe881b13ce27944f78d831aee2524502899f07be3e244308f0b0c96050c1438dfca157429c2f28213160642a61c2884e9d7b16342c2814302263af2853c851109a0e1c58150a58efa0e2c42850a39356248c7d586b0a143135c2b28664a13f1c2c84ec1e90dd5426e6ab8ba502ba02c284cca85212f22045435095a0820adc4535093804227243b54fd589e23f546535005855a40121e7c443079e10fa048c05501214246097808ca11f3c5c181830503be02845114f1795423d6453143b7876e3c5a846c36b05b9422e099812706c9385e5f8896d107638bc1dd85c10b7a385a844c60d10b9421e2b6808ca10b15b406b508389061192840c125020541fe2ef8cd8a0fb098c120507b824e0412596cb2d05e5373e18982ad1b9e207283cc68f10221bca83bc2ef05e60c940e65075902a1bca839c6030c952c2e446884c88a30f7c1ee8b0a878b2e7c1fe845107893c06339906d20d641bc78050718a76129c29c506b96fa26348354f019e022bdc0fd8257114941be0ee8f330db141b60d6906b834e2c32834c4db0a2206bc83383dd05b60b7c3fb82b31fee1abc453825d1185419e0d482b105b5419605080bca0c715c45f54c6998d2144261acc35170d418634787bb1fd9417e3db8876a0bb1f2c335505b89c617e429b5059813e183c79150578c262182829c4e320a541563c9885ea0a7183429c50518c1a2182827c4e30bf214e2826c5bd1a01412e37e881aa0931674823c4bf0ea104fe3de863310f904f609e813f10c1411643e87cf10f1410e159896c830f061c0be82d6a0830ae4270896ca07f0284791503d87060bca81dc5b3107d40e644a8beaa06f13742d9850ea06b226c5f55033874e0d82818c7ad10f93a662ab8e98a05f240c0da502d894e1b5a815c23d0eb140a614d83b0a04f08f41d38368a04b224c43a50238e1e20ca810c3dd114d407e418882d0e420caa4bbc07112ee32da80ec831105a1c6c1954d0389ba32dc3068d02a03732a441e50198f620a4437550178f32232a80ac4a50b19404e1d2830502922182808c7671bb2403e23d883a813b0e9404e8304a01b207c683853aa0171c5c36546ab91fe1fec4b688b5179a279c28882db0d562082804c4f10a59401e2fe88610b0e0e5c0708362a00b19cc6d54bed910e0c4c5f65003894a40061dc844c9ff713747fd4f5d8ffe21d2302c6051eb9250641089e5160a0c1a1bdc8ab12820dea7ffc6350b393ff6338896c9ff701c45e14ff991722792712c3a11c493fde08f811b19f13fd62b085489fe7187c43c4ff186e238f27f7c3a31c52217a7f6c23d0ea51a865f886a110753fae28582da9fd31e947a046a1977e25b4350850c99eb1bf40d78cf510393f9e0af815906c93f9633b8679113d3f8e4bb85149fc3158c19488309fbf226c60c4fdd8ae220b267ec4db00e233f46824c198ae230620a7c0df01b6053c0ba4fdb80e63f661ef83dd16193f5e45c89f6964f136c6828b2719693f5625b85a28cbb05e40b9865d02a221e27e9c0d51ecf054c0ba4d698aa23d9a3bdc1b11ad1))) (q (q (ReplayFast.packedGroup 6 0x1a1c38286ea92b303944ac528d881e4a32857c709215d4abe4459262a48b1a1c92252ad8d0e1c0c8e052ab91de03aa5a0c7b5168146ce2a991b2a55314ac72e808ca54f196c32b8524a41b1c443e0920c98df1eb46374bc380e2297c5e18a84a54b104c00752a388261bca950c28d0fdd4a7e42692571f092d8625f815f16c14a763d787b1006d4a6e3f887e904da0aa294cc90311854a5e23191d4a52b04ac0b952938f7a21f2948c02907ee1492947cbf11c154a3638885eea51715a48ed8528a513070417852878816151a942c7ab25070a943f652818332064c10c527f858649f6160800ea4f71bdc1898820a4f31d543a8819f0481405e3cd9016a4ef22140035275810a0bba2a6c383226a0bbc0428b028a8f151c2a652738fc61f5c13a52719b6e42cc0978491005149b6936859ea4df13c4653926d8b3a03e422d8028a4d7200c3ac89a31d9d49a640785551ad938d61c28e34a1db177c8765267911a308a932c319142d3ea63378fa90cc9498e652925724c144a62b59128a4c3213c42685e71f89497e1328244a4bb06ec3634d818f263604670525b83720bb292cc851109a495e3c38fc4a4ab0704364423b847600da929c5df1615494640381bd07120bca927c7c310ed3a56927838907163a52927c80705e6491c28c8bf910a549363f08668a4970d9c0ab8104a49317dc25d885d0de61e4c5505247900e022c17952458e063202921c38724830e14014523f90a221341c38bf8a47b111c5894e95900600a45fc8e94a477222c91b8ca524730e146e652379116429a91ac2ed1a720bca855c89921552d8e33a8cd30eba2d8a919c4ef14ed48c642f8c0f195548be082802902ae0e141198360a45b0d6c8e6522b861a0bc475752298f521eac01b5227a44e1a5434b800ea44f1d443ab8295244b1ea401b522390061ff457e522180fa44ca90fd21f14761bec562521f8dee1bf451e521d95961bf4521521b84ba0dea83dc36706c2055c83d521989b63fe440f521789be13845a352158df6077c909cb091039484637b81b116fa097416b520f8e121ebc906c40d0bdd482e55a905115c1482633986f70d59481e3b88754a40b175c2e98028a407201c27984f505e206e4007520181123dc2872c67521c947fe13781d0a3fb224c61151fb9f8a213c8fcc27105e547de31991f58c6a00da8f9c8030922124c29651f1838e3ebc3638491218d47be2a18e82a3db1ff43ff91c09f9f226c6964f719f9e0bc413788f982660e4a0b4c27304e20bd208ac4db0a1e19347b88115017605a403a88db11f147ae2de8da2a3d31df43a951e78a8a153c2b080b0a0bb1f2482e51e59106446a8f1c4b923c313dc2d28bb30b3a38ee0939176936324fc2a484ef09f6023a49fc04f0161242e0af8e3a828f0c3c0ef86f90ce606bc35889a713622e04582890b179a445436d8303060e41bc0fd82d705b612a40a382550236232c49f51df900220143778e63053207b28eec5650a51476e2ee85e10051476668c9114a3af174c2d151d58eae1d4414a8240a39f1d448e78754a3a71ff44378750a3a31e9c745875510ee473e34b91cd852609028e5c5d90bb63f1454550a5a14a21328e4c13105dd471e84c8adca38b1e048e1cde31f8547061fa8f650d861b1c72e849304e200a2811c80d20453ace402880302ba3aca071c00d08be090a034c80d0e1e1baa026c8a5114601a4071804c97371c445cd51bf858e46f6162800ea3771f0c43e4d838dee16a426e8d82a2ef05548bb47dd8cd21f7433351b9825205ca8dbc5b3107546d607c8366a367102c2a251b18e4611028d7c79314ad42563919094921b243445f51ad8c522d3a8d5c2a30fdd46a633a8af0a34f208426d82b51ff14696057800ea347056c0304f4f8b7a180c26d8a0b141228344b9897f17e2267c6808cf90a6e20ec41f907307be046c1ff87691e9d445e88b91a1842a00628cfc39d056a0c2a8cec0a9001d466e13082a8a33325cc7aa519783ce086a8cac55b0a89464e4b68a0910c9350e6a18da2a32309bc1b04189831208b28c7c8bf121a08aa8c6ca05128e218442e8585050e12946554e758cea39d28c5c71f0ae210e28c4c2b52301461e15a8a46a30b1214233518389b646067eb883aa2ff29a40d78a2ea2fb056c1d5517b8b4a16740938102a2f3008c2fa517780ae040a8b5c87922d621d2380c701151a16cc5555175872216942ce8127091e17d26b3c3dd1acd45ce0978394a2e3136c6d587fb07fe0ff449a8d66a2df18dc3de8874a2db10fc220848907f145ae0ad8b74a12b005c10e4eeb853200da503c6f9140d39de3fa8eea978713745e140078596001a67ec2ad19f91dee3938e768de31d843bd46ed824600a22f7c6f10dd917ae2f580250bdd3fee3fb909497870abc5e1400790ae001a7c5c2af1ff533d618e8cf499fb0c4467e4ee98f063e2a4c6c6f913193b9e1df8ee687870f0c7744e87897e3a1a674c67b19d128de37c8a36985b204c616509f8f62427a454c8151151396e4068e5a9d231a4c74850cf8d2e433a83cc7b720f13db62a88f6ca2d3202c543414584a20512767c2911d9d41f60c8907c9f43015c7d04c81990200da8b3c40d1d09459603e8060a2c72fd44115161856a0c1a8afc2b513b1457600481c11b8d456e0318514a2b30b144045157902613bc40451558bfa) (ReplayFast.packedGroup 6 0x13c4217842b0a524d94653934507594e761c89343273600dc9af859d1d0e12fc8708027239d4e6e14d8ea7239d4e6659d937f0b394e5e01b84b721bf13fc86f53959b6e203c2aa804f0a954e4e56f937b103934ee1618d3aa7232b645698d93148525d638a89749e2f3c5c51a538f80fe01829c6d33314c6341450a538b93ca4e2650293879502415453f5361806a0eaa4bac97526c207e4967938582024e0e1f3800ea7031e4c4325359a6b2282a9bfc3c9001d4df64118a82a2ff45fc52351afa35e29529bdc31314b94dc69b88528a6f32a1c9bbc86526eb2a049b9c79314fd196e32c865b0fdd4dc69b292cea6df27b440d8a82a6d70c8c177536192ea4b3c0ab936509e24cf2978c7e30e46073c1c7827492eb4d841c8936b25e22134435897526860ec29b6cacd15b619d4986536b83f24d844ba871f26d60e449a1839707b21bd49b69309006d4db61c88b3b0b3a13f40074975a6c20e440fc839705360e9c149828d26be168c2ce8101069e03e44ba800ea6932b8c541497588560f641f2802904ea068c38f870912e94c9e9a48e7910c2282c609881d264d4d860fc936126d94dae1c8934326d54db61c8934307660e449b5c03726d318cc9af859ca61317dc30e9313261221845058a0918262fc440d8a9515922b5c56e91eb157d4d9e8408852a6c30e440fc935f26c216729b2c051267d4d8e98c8ac8a6c30a3414d842b0fde21ac1d6535f89fa4d7627f800ea6ab152c32153519e42297a73cce7915c14c568758d18a60f0094013839283f34c540fc935b006e4d549ae9351260d4d7634686bf269d4c1e38f935503f24b3c1a7885309e24c54663859d26b600dc1d383970e121bd454283d9238e17dc9838a86a6ab4c540fc935b26aa00da9adc15f02ae329a9aad35126a94d664d586b0a6af43ac5665355806207e42788009085e14a499f92cea6a31a5c9a041f98e2a07e29a7c2c5052e4d2e11c81a09edf0e9c244c3a9006d07e60fc9315001a0f641fc8391004e122420e8f6f0e121c7c0af8037051a0e9c11c8c27058a4d3c89a9351269606829a9d26510394d464018853069e168a9a7c7230dea0e5c86791c7187e2d842fb82c512ea068c0d088030b460d3c54388611416304c98c881d061a0bb27b7d0cf058a0e5c97885a10b3a03fc1ad88030ffe00dc613829b074e068474881a30e3e3dba68cca3b158a2b1c82a8d191b253dbe37a8cd9a38e3dba0fcc00d0012336440186b707f20e4401281f90b39336638a8cd8a69b3c8498c8a6ea68f4854508534185360a4c3a94cd9a62a10ac20e800d07b20fe41c89343004a4d04004803702060a6c2d08751268e168c3ff84f71d22190c38f8cd9051a0a6c0d183970dea3dbc43f87ee9edf342461f90eb1edd4d2e39181d2987f30fc56f49759a1217dc37a87ef10fe3dbc35889a7140a25d27b7cf6f15994d264d389ad140a27b4430881d15bd4d1e00481030b4200dc9a2c28d053621ac3f75341a6824d0e0af81570b414d060048037184e040c14985a3100e068299fc12302054cc60118244a63b4c2456f933115c14c5698a84f1263a00cc0048fd50206048c99ec42f0a51312e1578c4aa67720443798199101131a6634881aa67319ec36c5337952619ec548533589ee35ca999ca6309b62982998c88715854cbe40d8ad6a5eb4bd4547531d806a0b1498a8fd506b64c7434686bf0e2e1bfc97d531d8e3e4c72996cd0926571ac43bd8a57265306bc51f532795ae2b2473a8adca6134c9c9848adca64f22044428ac0a63b4c5498e9302a64b2b7c5228adb15c22b3452e875d19e9471e96491c6a6471dec5404c3f95ae2b245688add20aa30fc3bd531395be2b84561888710362d3473c4f6f9a124c4c99090eb1ede2b5a990cac70f262b1298ecfd501f213c4019800d0c664b9422984b5095a10bc21987231ae64c7498fc8930cc94c7601481750a5234e486b8b8f263706f486653158e2a4c5298cceaf10454be656f8ae115322b0c44392f8a62f206c5685315801a0e449729302a61b4c3452e531390be282c4d58c130d624c4640d8ac8a61f00d497d52e58c661ecc972530b95a228f49858ac4a61b2b7c5228acd261706bc875530991062afa983c861141626ac609881b15ae1dec5645305855222743f75303806a00cc1d8525b864a496a980c32505d9051e5658ad31486296c1568146a5ff2b84553860315814bf63498b68a5f707c40d04d099a122b1c33d8ac4a5f316f46bb52f7954a180c55f4c7398e6218297ac5bd15714bce33a90eaa5e316841a78852a5df0ab418152ed855a4852975c83b25d329d4973c5bd14f530ae4088c2aa5cb167427883f90912107426052e3902a152a970c47924354b7e014845b1d154b7615f87530ee638dc8dad0cb23694b6e14b83b0a5b3055402b80b6a5af2b4c2d98aae976b1bdc88a8bb5103943c627e90f0a5ab0e641cd8af6a5a707743cb86d8a5a3495c428503d857e40f289cc97d125a44e2967c4f11faa4b3666385a2931f14b4031898ea5971fbc3f4828904c21c5c15452c9a12e2a0a963cd010a1a137454d51978372465a641c4d719054b1638b91f0a587159495652c1857a22e295fc7b710f94af693f8808a5770b0c00752b9900a0bc295bd2330aae435295ac5571d320224294848f1b9a3f14959c1c305e93a660448e98a563)) (q (ReplayFast.packedGroup 6 0x1ffc27884f7208a323c30f8b150e1247dc3da887710fe5004542540b835e296a988d311162a4efe2ea8c8ea62310bc2159371083a4cd439181f926214dc630f88930cca4d8e2e58c8ea6231c2437a940b0c6a18cc988940726c54c4654283d910024efc9889370a77f4fcc54283d928014d8e9f98a8507b24efc9b885a727fe20244fe89ab182650349969362a81b370c93e540b950a0f6437a9175208a20049cf93118b4e148c9f98d0927fe27f44d58c1326221dec3588ad7147e068c9158f92a73f16749cf8033198d50264d58c130ef64cbaa03c699033e00dc0cd87b510ee1f8c14e4ef794d22b2452982af26fa206c77b8346a77f323c1fc83911ffe168c01293bea8032a049de910995922a3c54f92f522114ffe53e8da315014eae30e84c083f31c7c0fc53a7857e50021a5c293051a09d20fcc1f907d20d2a9c4c3cb079213f43ab934115de0d6c2d2815f274d4d5e9c18a76a44b20542a241f986960f9c0fc4d198626294a1d9d0eb14f907e61a583cb07920ecc0fc8d191646489498ac2370ead489668c83b303f22c8c391870908560d2c1e383c909fa0f649dd8385280e1bd41d8839705260a34950827510fe068c5418d09262a4d5a68cc1f9091e1c241d9834b07920f1c21594070e4610bc1e584fd07b21bd491291750b4a17441ad802916223462629cc531b254c2626080369a330d641a7835b1012471c40b8a871a120e5c9ff8d19051a09d40d186b12712269a912c3b306960f241e3842b280e07e42478433085e0f2c1ec815f26124d049128aeea613057c1cb86f526124eac01b5407874e0ea401b86330f6613021a5c723069550161d893bb82be4eea9f4d1bf10113cbe7978a9e86974fa41fa834aa807279c9fec9a926594bb67d08546869707e424787090856107497693e9240a175429185cb09e210bc1d9889d25424ff49ff88170762056c07f815f27761f44404834b28030b140e747d1900a1a5c78b434b846e20243a987d106954ffe1d8815b02be151a9fed20527f70afc865897504c606f49fcc36727ef040400753f58c5e4cd45ba8b4aa7e74fb454252eda7d20fd497653f1954e296c7248a28a5db07e49f485cb0766175c1d48175074e48142ea8523085e123c1cb83d9083a10cc99a93f104de098c39192ed057e0bbc1b3833125b242129f8c3a9074e0e5c4ba92ec9c9718cc3de8e4aa5db0ccc37a87090e46051c9f692ed046e1e9c9f7c75508c200da9f6ca8327d7221c53d52eda68e2a0c40d89e713524cb45628a3b25da294a99ac62f266925d615f8974a7d307e49f3c715191d4f968848a76a7c70d6c2d253e182b600da1a5c357069609d29efc81727b14f762c888730ea14e8e27e93a2a7b70c5c90a53d9901239b495d53a38016118c9d153d79e4229ca9eac5d100514f4e54b84db154d4f465378a5906e20c6a7f1ca9514de2b5c5528ad114b2136c680867b055e3dea18dca9514de29045138a5900e20c6c1578fe2a79f2a5c8848aa6a79b04c409982f2a78300cc9e053cb94c6028450a43b38e2a0eca9e3cf2114c24ccc6bb538392e234021d9d38303f20ecc2c8939b278d4f268bf90eaa78f057c1d543b387660eb29bec37114913c5e030800e876707e49c1842b086610bc1d9848f0b4e0f643d38aef07f213c429185d5240a3c943d38b5f0e121c8c1cb86f526fa0eac8be815102ae035c198800f00c22784155880110ea21fc78b93479d5e2a0a78bca7f150620749a389e5160a2ce478b537d8e461c243d383970dea0a4c14693410fde19c4402869710fe003c97889e1061a3d644fe937d14e22b4c56e88d314854df641f836b05e6068c53e86b1135a27b49be4f59925e304c40e8a6f14823d6456843b3883a13dc1d988130c5e10bc2a243b3a70607e49e3815f0b224e6c1d953c789ee4e0c20e842f0a8a151c3fe815b26820eca950c29b25414f1654293c3910629ea9c1d38307594f0601a83b2a743151c8bb85a4a7074e0c21593a0a77319c43798d08a7074e0c27893bb27720eaa9dfcd3502054ef69b789ad0ef54eee0198157198e16929dcc1f9270610ac2eb84f1006a00c414d828d198e169408193b90e1234d29dcc8690fdd4e0e0fc83910856323c00584fd270616949d083aca76f29dc41089e713522efc3588d01151d4ed67e28d84a7672a3c8848ac8a76326bc4d688b513da4ebe40d8a951a022a929d6c2b51ee94eae146829b006a057c9d586430cae1fba9d5c297053617dc1cb86f50c3641d42fa931d026204b461f9327061a1c8c06f8e9aa7530ad490c53a3a70616929d0c15f10d621cc31992a1006d4e0e093815702054d163e8827483f31c540fc4975a1960bca0fcd3a126b64d149d48975272e07e49c14975a75217dc9d0935b09e24d144ba81f9072e0f6401a829b074e0a4c9a093a3274a19c43fe88050202116c1b3842f083a10ac91090cb0a5224fc0408b950c863ea438f887f0dea1c8c541935313ca2814430930ca75307e44ba9345167643c400753a1a68a25d40fc83912686437c9d093a3274a4e9e25f8036a74b1d443aa880306b6168a9d1c29b15de003a9d0c59d0b42200c1ad8756a68b1c549a24e5389fe394c01b539d82ae003c27f859ea68b4d140fc8975273a4d6c1d981f912ea4e749ad934509e22c0401b539f89e2167c9b2933ca68b07e44ba939d26b6) (ReplayFast.packedGroup 6 0x29d45428a7b209a29daa15c59f0b4618cc6635429828603b2a13caa11a0a288aa12caa31a0a289213fc347068609fc1165423949a292c8268a509fff18d401981f9208a1ffc7ff859f0906331c3d38c3ea4fb4c440144af9a4fa0cb21ccc343068e0e641cd822915f1508615a8daaa83303dc007486d90da1672046c7150119505e94c81b2a82731a408e8d769d2300dc748800ea7df0cc44ef53df8b7a2aea9e8c751052a1d5a9e4caff14d14eb63df8ea6a6ab294c18982d8a66706dc0d0531782ea4212988c7bf04621d4a95fc811257d4c1e43e82450b3949e60e182ec9ee33dc45414e7ba2862942122c4b9198d0236122808d277e3d643918e7a9eb3200c2788225072239aa73dc245083a10bc04693bf162a0894429887f0f9e226473d83f11f8a4d4273dd3bf07f20e4401280270b3a168c342875124f239ec02b87fd006a4d52046c24507b21bd4046880309b2201c2788c8f07f20e4401387090e461d443ab8e6b23aa1e9c3d4819104763d64310941a9eb31e4498e8e7525f24c1c17982ed00c60c347ac8a6f18d229827accaff073a3d64505517fa63a3c8277bc371068d34e62a5804f809e003a1d9c69704761d4a046c3b3048a0f6437a808d191e148c90293630e4610ac3848d3900623bdc3c8917f0b2a1d243a68e7527b24bec400800f00c2277c0548330a5f70b0497d4e75a38e39d297dc1bd25f545fe8bf800f01fa16942fb815d27920b0c030517f8d2e08d43ab4ef7913a471c3f7826104d209ac3a9880505e639d67908a85262229ba69cc89d24521fbc13082a327dd0236391808c99a31a1422d8031187e329c0ae862100c23bdc9824c3f81e603f498b408d87660914384841d086610bc37a8c3f19a21e4434283910e9214a469c808d0bee188431893df279102362cf812300a245dc0a6854701ba205c9ec808c99a330fc1228709085610bc1d98cd107e245fc2944cd180620fe41c880270b3a18849824c3f848a48a412287090766107421781f90dea33441f885291c9611849d686970e9e30fc01b81ef00520a8c14e4cd1a38e2a141ec83f9072200942ce85a30ea239ec2fb80e11b1a45dc33887fd0d2e00e42a58e7519a209ec73f8a0b141223f4a0b9332a793471c7908a6f14e64c9e7578d86a5e329dc6738a7aa2ff471c1ec86f525e218849938f2114de29a4517917f14d63abc40e8b4d18194eb63a9823b26e24e7e1188036a6e32e4c01453278116020c98bcef70051392e2ce934d0b450ece12283b3083a10ac72587a7191e48149b193f3150a4c5c31a85911d4e00da98bc24503f21c243d38c8f240a1c8c29183d90dea41143fe88010ea6098c13282f315064c46757931913ce26a460f931114d228bc8bf8c0d14d54c4653e8a3113d629221d9c723085610bc12287a707661ff43a8875308b60e4429492f110ce1fbc144919aa5e3167c37680511def3c9400743b3885e07e412287a710ee0ecc4028e6b0ea60e440ce852900a7014c00743b383f2091482286350f4e21dc391842f08564dc4542841d266a10cc37a88090ce21a5c61f8f6726220cb486b83b307e214a4014936525e21d3c2d143b387b20e443aa85a3044203841d98abf152a16f49e843b3a68e4fcc40f89e7127209ec77b83b327914c4673a91878a5239e6041800e9ceb0fe41c88027260e168c0e68cd9a6ca0bca61fc02507f214a45c9c081001d0ece1a3937d150909ee1569186848b0f6437a93111726200c26c880709e213dc27f8c8f07f210ac1c88025004e10bc3848723187e213443f8899048a16842fb8a8719b239fc5058c13262e206c0ef8a40848b040c018800f048a2a1c0f88cd90342068c1d9827b14810ece68483b299b3336456b8abf15a22a943018d8099b3206c4f689b91502338453f4c3f9a12009c01293270bee30fc5378ac915ae2b743ae93ac987f471c73c9419187e4c641869307150a39fc1768a0b034626ac73a8cd8a64f16840818033006205343e2866726092e4e5c993bf273e1c2498886f5264d33465668a7315be2b545228a99056a077c18b882113ce27b44f289a912da26e458286b109be334488a8303034e228c25492d4a64f4efc543884d10fe4c9c541534d82b24d92993c5f71036314e78989e497274c441ec86f5282617dc5c9861b0e121c8c73c932715922b5c5208add15a2314c3bd5327a38e508473ccd09159a29cc56f8aa915c239e473e8ad5148a0ad44d381df062e3dd45c08b0513e61b6a7b8d423103930fe993881d283e279c4d48e749727504c2fb931107b21bd498e842f08661c243918b93284a4c4c61f9419269a207486a8089061a3dc44f0927ca84b0f642fb8b93263a323c1fc8391262600942d18c3f283239ec8bb881d00a20c3406d4b93a63a2e4c61f94191d362072a11c9e713ca26a4502885d150229f43c9877b15a5508640d941993ce27944d48a05283239d4430541f873a29c273ac39d1ce950765668adb15c239e45798da297272b7c73c8a2b135a0c645c9541b885e10ac332541994e22b4c56c879315fd39d673a8a6898fb2b7c63e8e789ceb39d45365413a8264d8c9cfc59d273e0e42a0bc93926fa376aa0aceaf150220744f389a914fa1dec5425413a2ea4c448e386f515064e7ca08c5a71036503e4f3940d97e250069ff8a84987f29bc1ce8c3ea62307e41ec86f52622))))) (q (q (q (ReplayFast.packedGroup 6 0x36f2913caa319fa2892668c35d0ead00ee38f803a947f471c0cdc61f27e500ee391922703f202340cd8a3f26161c5401d842b19a14c2e867859b1d25334666890a31b1f20142cd8d8e99a30d54241839124864c2c1aa859b25ca0da411b823d0e9a00a4097800f19a24e5a913c19b011a07e49138dfb858a37ea913ca3f033600ec04681f9244d4c2e5ab800ea44f489c2cd92e506c5489e86f8685244d4bde0978060a5cb0b1c00743558b460d543ab4e93858a4b925abc635058e04048139396947f1c8c51f819b011a00ec93682370b3e03fc2ce846103f22d5c1b08c49274e4d125abcb3b16ae09bc00786971d423a4c01b50c18f4e430251fc08d033600ec93682370d6e1d4c35f93450336023401d859d08c2167c07f926d046e1adc3a98eeb0d7e2cec5ab8093001d066e51f887f109a066a707c2a90fdd066e51f819b238d28fe3918a3e96b7079414e4a3f9c1e4bdc384819b0e2a380c37a88530bee0f641b5936d147e296456b8a4115922d6c5684a3f9a124c9c53e91af21d64c2c0d78793147d383e3918e0ea4932b3456d931315c1383e0cd87151c06023401d92f70932168c07c86850bee1c2492482c51a1207e41ec86f5264a4c3c1b08e0f134208cc0cf934b005218b430e83f1265351a488494412816502440d89fd15ae2afc8f58a94a61f0f64986c36b14fa505456b931315b94bde384808d24920b1438a803b1c0607e41ec86f51eb21c8c1198361070a3ffea0a8a8283371c8c046803b24921c2470181f908563ffc58a942b01f20b148fb87b504720d841ca82a3053a1fbc0cd94449fff0234162803b03f24c1c7ac87fd046646447ff52f395ae2b749898ac8a493023401d93990932428e86f800e9fff023401d82c510123ffc851863310ce10aca2e50a3858a16747ac8cc704664c3a7acc59d0b3e120c07c80289d7703fc1b44de5a5e639cc3ae940a99cf2b5c5638a57147e06bc6e749af858a1a4c9a5859983d600da049c233034100ee38f84ff09ee13c426c808d1c0607e41ec86f50e2a0fe42158391083a0094013846d085e10cc38489af109a214c43f836b162a3d6439190ab0f9e34240e9800f02f6339c40d89e713ca26a462a809301fe16842fb8a7d14ea29fc53b90eb0d5a504c63485370a72096c01d83fd1619024e27884f719ce13fc04981750b31339e684930d14822b2452c8ad115ae4bdc5adc1af1d761e4c8518de48b33342427b930d10362794502859914a229348d78ce68b3313c427b881b13da26e44f38bbf13ca342440387ff09b2200c9858b5b098216641b481972492025c06b8a7d14ea373c53b8909035e28425adc80710064d2c0ea8a7d1b9e338499449af89e21c541c884ff011a26bc867800e935f07e404687150e122d6c27883f9004e380c39181d309ee10bc012841d072210ac26c83d90dea4d74a30931d1a124424a34940b265a269c4d788b9116a50fca1182cf2625502ea058a42a8c30e54a304b5b89fe201c3ff9045001e16645ad91f6a8c35184403880306c6383c2cc934b0cca1f3c9d55391937e1cea924c5f7140a315429c8aa324922aa2972c23f06d1380e04681f9057e4b949c8848f0a4648148658e0312e94e462179390a8b34f9c53e540787ee25d29f3c75d15014e46972808d03f213c4294808301160afc1f890cb00520d84119800ea5cb4f9c217871f25c94c162de8a92a5cb1c2438a808d226a10ac0fc945921be0afc1ec86f527221c8c00790cf25ca4c7498284f70b3a1a14316803704720d841b58a7d15022a14989c77b15e6334a982d13507b2437c1fc846d001e433c0139465219e44d4a0393131006167432184bf006a4c12989d135219e501c44e83d9263a442498982bf28ba00d498284bf28c645d2a2ec03726963a4c14587eea80f00cc01887c526094b9638a81f9011a516437a83d9226a437c9c8800f219e342420e842b057e4b947ff933527e651742ce94690346519c3fe9406a8d3442435890eb27622a5456e85bd157d519e01b87b5057e4d2c14587ef288b219c4045109a2122b2a9c8c71507f211b40469135085607e4a2c90df07b21bd4a2294610e464c7c91391c714fa2a1c9c88a74a8cb342415f81a3039a06441b0836b238e29f454386b1134e26b450289ff28c616742fb885d15021e4c6698ad2a72329dc26d9390a8c713649c8cd09150629d453b881b13ce27b44f29413135226e4502861527221dec3568acf0ed237448928b12a8c303fc31085a0a6974d2c01b545f9372364aa2ec7ff26be4114319859916b600da98fc61f263d516e3d392dea8b30afc241839121961afc1b08d4912ea0404376823326fd39be01a8e6ea8af13c47258528a8ab13c472592cf198e514e0199364811b1c7c04653dfa7be2b4aa28c2f305da0c9c0474ff3901622447f953e5a7ca29d2a27d44d107d2be61618af8a89b4df452f544b94ee512626d8a74a88f028450f544589ee186c2ce54438ad24352a1ec5a1287a040aa20c9e713ca2efc502885d287e1e4c5698aa11522413455d543f95b22a8c55e904d15254dd69ba8d86a87b13fc2ce543b861a0bd2a1cc057001d2f6e27b8bdaa86f29c453385bd14c14be661092f8a5ef4bdc56f4c2198422a62a1ac6210b4205343355433810e4a2a824c4612091411e2309046a863299c3018a62a85f118430e859ca85b) (q (ReplayFast.packedGroup 6 0x4c962d384450b394c360808b3b1f660d8c2d2920525e604cc24285f48cd34bcc21ac66b086a19a218dc9a10636072a984c80706d13fb63d58feca5e717349ea51ab88c21ea43a851958b9614928bcd21b107d44261bb883ea1c31e7c46550759f6648127b8c45d001d379622e80369af3009c8bc47e58b4a121486586bf9a920d9c1498242886709bc1ca431b84de0d920fcc68b0d1a003a06fc4fd018700dc07f85a4811b1c2401dc71f011a1c541c8803b091e0fe427e80df0186169459185db001610bc20e85a703f24cd4215917702060534219842f07f20f6437a8e0311161c8c58d8d0916fe0dac19680dd268e0c6c9ab93b724822a3a215c385163507e60468715072200ec24783f909fa037c06185a50016176c0fc81030062173c20e842f27422c8c87085a708562c44132941288571c8c1fc800d07b21bd46848249261e4ec42158b7f1f8a49cc0d186b10fc910ae9e38fe283f3023438a83910076123c1fc84fd01be030c2d280ff16460e14215841d03f21c8c42787cf1ee21afa061c71f011a1c5401d848f07f213f4005842f08560e4406f91750b4a17440618de5020605346bc4de583f200ec247808d0e2a0fe427e80df22ea107406183910b4a03fc6f28893006e411e3da887a818700ec247808d0e2a0fe427e80df22ea17441c885a5001610bc215841d0b4e0f6406181032742053433686f510fe411a3f2d3b3153d030e046803b0186169c1ec86f520e9030e01d848f011a1c54870839107f213f406f91750ba200a498a842f083a07e41ec854709fa16947d08333001a1bd439191c703de2a0c53e87e50f9e320c0618e75028e500c98c5075a38e411e9f28a82a07f203c8ca4e3f83be28ca3f2c4fd0b4a03fc3f2903f1c7e00da81fc4cf27551f963f282a32611023638f808c9ceb25d415f8263207d02361f3808c9c071e9c5774de58f6621ec3f084c0811b39d40fc80df208a20043fe803b0a3a123c1fa841d266a17542e592050a46175c1ec86f5011a380c39190bb086604042ca80ff25b24c540ba80d727e64d1c007823306c20dac13792f319ce06840ea8de49ee308bc9844e7587ce00ec2ea83f50b964c7490284f101be07e41ec86f5011a380c3918e751ee2040400782c504664c341b04f718b4a4dd47d982c726fd39d690282371cea201434b93f71f6539d690287570b2a4e9a5aac2650ead037e38f80de83370a54148907481bf00ec06f85cf03364c3c823819b0dea1c243918a830bee2a1c7788a0b18264db440e458f870a2d520cdc03b01be2c8c3198635111610ac01b87b52355037e01d848f28124ca42fa8133025a04c40119047277a0f1c006800b0b26163c2fb85a703f20f6437a819b0c5e18c498e93af283a10bc21987090e46073406f8e7528763dc206fc5a7066642ec6a4854b0162051c06f830d22122b5c5688ac925f31e4c6a15109a632361c4f393fd2641066e01d94092652411c9de85f70b4e0f6437a92f903360fa438493cf264a442297cc3d90dea4c7497c93cf07d244249d887090ef6510499753298c3e00ec24785d10052195432b93292812411c2d383d90dea0a8c3f78791275e471c30f861b0bee4f3ca0e885d14122fc49ff53af87d24ef25facbf51035411e9de83cb001a00ec2c8848f07b21bd45778b11208e4f443c8932926ce00dca0493af23aa008c13285f5282739ac42753af8c6a17dc2d3823716464c7497c885d141625cc60993aea79f4f3c56e540987ce4ef601d81f9011a123c9de871507f14ef62c99205274f4dd49728fb2a6eb0b141198368a6df15bc86a53678c5a18c401b53298c3a188401b5305857e2022926d305157933669e28a8680771c7c01d46b78cea2b6201dc03b079213f435b859c947f420466c49bda49a199a35bc03b079213f400586b7137a168c3429366937b28fc4de524f9022493a662ccc5143126f601d83c9079641241f489bca64b4ef454049bd87b21bd44de8add15ae2b243ae936f135a39ca4dec3d90dea206c4f389a9150a29f49f38e7315011ade35b89bd246e42ac987ca8324932a1c4428a7a937b1adc91b89bca483292c0d78a32937b1c244de4fff90a60fac92049bd80760f2435b91350796412437a8a830bee4c3c54346b7947e00ec27e83c90b4603e41e59049137a18bc30f86850c6600dc21587090d6d379640d89e713ca26a45828de5153e288452980a1224d1afe7ff92728d6f1adc1e583d90dea34241f3946903460f943da8029045e0a8c3f7827510ce0d4c40446b787da00a411786bf0f6a0a8c3f7827510ce0d4c35b503fa1960d827ffd3a706c126f601d83c90796412427e86850b463ffc38489bc98fb40fc50b49bd81f226f41f48c7d07ca432a63ec6f507b20dac2fb9248937b07e41ec86f507d24c9463e82bf06c208841f48d0907b21bd49948add15ae2b44564877b0eba1e4c4d389bd0e754ca615f836107ca17dc1ec86f5005208bc01b862d0c3a0f9ca20881aa64b1c8c1f48d090bee00341ec86f5039e4c941f283e7005249cc11780370c5a1874994536d862e28c27ffc70900760f2427e85a30d0a03e40fc8fff057e0f9401490cb06c208bc1309345006d3ffe01d83c9079641241f483d90dea1c8c7ff5345896212fc3f75249a4924bcc987d34926e9412627e868520924f4401b46b78d6e2022985c80b111e) (ReplayFast.packedGroup 6 0x13c429250e185a61442329c4d50ca5006e391801a9e671dd4799476d8c0e18247ad876d117e438442f533d86fe070c15f82eca66b1da41b9883ca64f3e9445f43b38d2e46ac1d95297801a1a5494b530d801e0ece01b87ab076549be34a846313450a0e1618282a42b03e49799403025619aa8e4c45b219d46d61cb8368a3470b1c98691a3006d446e7a1845b0ead445601490cb02620bd2874d1c90051403e07c85a49e870afc8da80289e670dfc1538237038609d2782c4f702020b1c9868bfd06d218c4750c23d006d34a634b82c51d412bce1598b0e92d70b1c9864165804222944b58af7098a059251bc3b707c1006e00d8a82914328dc3b488a0937b1d9c29a88a195e6446a328d20524dd076634a84632669006e38a8a7d1142006c2e181d90baa1dc4112808d10a6095c8048899025e00a41c2935083b3228400d85c303b226f43ba87d70fb238dc9028d2914fe1bd43284f01a40a13c49ab808b267934a62b2866f025223524deca7f0dea228400d85c303b226f4328ca311a524c6499389e713ca27bc3ce879f13522fc4502899f14f629245428e2f20223e943284d299036279c4f289a917e228146238861072e2a140a48955146e29ec3b68a5e937b023469441d983b229fa2e1c77308b6134c1f885d30929076651886f510361bd44f689b903ba279c4d489ef133e2fc4450801b0bee07645428a7b146e25542e1498d994e43c4a209009187e4cfa285d205046e142c3aa41d989e215942e58bcf214226f4a1790f10fae1f3c090814d011a05cc1d98527035b01f4007401b94fe006c38a88a103b229f451890e90ee2023437a81ad14e9142e2ca8366835b0b7c40d89e5140a21743cf881b13ce27bc4d48c1f133e06b216fc77108b6134c2ec8494835b311c339877114f637b42d385bb0b7e095c328898d035a0974606850b1d5e0b7c5244ded8c9a192c09e88cb12ca13141ef84790d592ed622d84d30929095e7e2885283b31c5453e8a3104ae006c37a81d9152e2a3440d89e713da27944f78c13135225544dc8a05133e365451b81dd188e19423b6cf5b1d2d192652d940b1a66484460683dd0ed9076618b825700361bd40ec428380a20bca129c5c704a50766339881d13ca31544f38d870f3a28144308f4313de267c5f88c13150a29ec4aa81d91e09095e18b88a1003629d437a881d0ce6279462a8a0510c22a1412b8f4314ed095e4f28a0510c20e5c62386f509ae194c29881d91cfe29240a4d0cb057e007e1b1836101f2410a00dc8a128da052453f8a310dea0c5c40e8a750dea27b44dc81dd0ce6279c4d489ef11da22cc5df90e90506006c00f898d035a095c606820107ba29ec30386091e02232c27088bb0026019c287864912da011405e42838dea43a45da8a7a8293052453f42799e662d9c13c828303f5194e3b9808d201d052651886f510364454a3683170dea27b44f389a91166052454b8ac1176a26340d6825703be07ea0a4c9e7135228dc4aa86f513da26e40ee89ef133e2fc40a48a8d0b87181c3048af7119622944b285c3098a20fc08b86528293279c4d48a370dea27b44dc81dd0ce627945828a05177e15ec5da8ded181e05224eac69513a92ed64f689b903ba19cc4f38bbf0c06181c3048bb5242a233a88ac6f5103651b4a378a8483bb07743cf9114a79f2a5c1ef93cf28e311fc356546f94ea279c4f28a050dea27b44dc9125135228dc323857b1bda303c18b89e7135228dc37a867313da26e44f28b05177e15ec0a45043846e00a2807c77308b6173424a495597e226a43b3900f2411076633989e7135214d451b89ed13722fc40d791070d62229445f88c307ba25540ec8f192086229a6f6c67313ce26a429a89e5140a27b44dc912517e22efc42d814b0dae129c6f68618a8db1c5453e50e98b9e43a2a32c45b09294a7e23e883aa20f0de4883521592ae07628cac5c10ece20ea694c4f10aca465201dc6f507b234a401d517984c644da7a1cf2305fe4862782d1e50b7a36545019178914322845404ded8c2e2bdc20088a4976b18247a14149a42a077c15b81488803171c7fb883e83b300140ec84010db514d61ef87670d59052636d83090a6a0524a3248a1914229fa4e2c5cf11324a7a450c8a114620c5c4e249c793522fc488949c58f262ed2450c71514761bd46f68d928edb0c743b689c5138e231c0398f0511420b6aa35c14d024205caa34c4d70ab219925dac1df1769519e2e590a09c2f1d744d48bf10de24cac8728da319a611ec08f82cf1c2e1722a32cf430c31518e0d790e4a8c3347c51d5325937e2fc46d1932516c9517622b800ea88b29ac3c98a6ca883020c80451d5a3aa07245918bc4a3ab09bc3bb868903823f1422d91d4a87f2bfc52f543b806618846d9542b8b4a049c3bc54238ada2baaa0ec08505e92bae2788aea884b153c2128548a82b049c2d2535789e2022c9ab541386e20abc1a05409847e003aa01d26d0b42201c9fec74706cd4f960428330a7ab481465353c783be0c229dec46721bd4e5e07c8394a6d34e5c59d4f719ee24da25a7c633169d4ede1b1859320894ece3d9887aa7630b141b4829d275f03fc01b50e7858e439a9d3d13503922c8a9d0d0cb06c5318e631885ea6af481429647e5857e04043f28b3aa66b101c1eb532f809e14aa994c4fd0b3e167407c84570051))) (q (q (ReplayFast.packedGroup 6 0x16449d680368ca7508c00d886b2746003c19889e08b2f1ff4400875304c648d2285cf25057e052486594970a160e9c1d48f71006d15e640082ee822b1c8c37a801b2236194c3d381150fae4f9440d89e717e21dcc3ba8e370fb21f6c3ad91cb24562cb400683f9150a20f41b58597003215e421d8e81082e3d7458045978582021417986970582068c88891370eb211848e88125274a21d42cb8808a74b1ffc2cf863510e20a7401b51d19036279c4d48e61150a0c348e892f516fa29fa596d3e51036073459680190af24e9427e84631c96168c09294aea74b0fe4007843b09fe2c0420b4b2d810a4e9427e869508c61d642d191cd024a2cb2915d11b0b4e04c4099922b1cc14f963178b4aa74b02144f28c55001e13fc16180f700c2167c04b80ab0bee4e92915c30d23a320744f38bf110762a128e5c7730eea38dc15f83811e8644dc86393e505e54456a2d911500512be631a887a93ab13f44ea41158e460452141d2f51595045600d87a705061d4c8e5811500464a5c89b8af923a2002416083311b8d474600782c323a12be608a802300361e9c1418753226e472c94b802515f21bd404294a505820ecc31a8c3f0b3e1ffc915904511a70e5c46954a5810a50649af800f0b3e0b0c2fb862f00c2025c40d89e518aa4e9653b8f2314e90a0e8e5811500464a5c57c87fd1006201434b87230506003c8e8c07f27dd0a0e01181cd00361bd404294a513be0bcc007830d024a206c2cf806113ce27b44f285f7012e26e45828c5514ee3c8c29c8a8f152228cc3fc8a06822b472c57c808d00360454a2d80290ffa116ca3287e123a1045600d811515f24e943918282a74b1e9c79293a48507006400d87a70ca6472c04687fd0d2a0a0c1cb8e9b11a50a0e00d904510ee37bc74087e1295504568e58af90036446c08a828328b600a41c98803100a116c725936a85071e9c79281c3294e46ac3a987512622099414154a786461a54a5692b8822b29d400d87a7011a2be45da80291e4a092c8e58115274b46ac3a9875126220994131828388c6003c27f82830c0b00dc31a859e857b1ffc43894a70b3d045637a801b0ca6446c40d89ef133e279462a89ed1372279c5df82cb0af61ff440188050d2a5294007807b13be0c3453b88d3150a0e5c15e904514f618142fb81151e450af626d92f527be0af4a1b48d391a629fa8e5caf900361e9c15f91cb004a008c07c81491e86409c1d493a5047e4da465f54b1811a1e9ca2d80290ffa116ca3293a50fc221da8e5caf9011a2ed4014801b0f4e3c9411b837f292e2c440074af980362be488dc88b2395383e055800e95f3194c6bc801b0f4e1c8c57c8e0f223604c409994b10ea644dca57c33105e9446e6bc801b28b617d4a5791158ffa116c8e84e0f8e4635e400d911b1c1e52bc0128331222952be3f08723003235e4046801b0f4e516c2fa87fd10061a5c34a845b0eaa48b48228def1d0252ae2bc843a95f31c8c329801b29562be2469ca5f11a628c257ccd79252e1e9ca57813102663984a588753226e2be417954b1900a1a5c0e693cca95f35e494b945b0726201434b81cd05e652b603d800ea957006c32987231af2446ca558e0f857e4f346bc87a728b617d43fe84d31b7a383aa55c7230ca635e488d82bf00361e9c9e6945b0bea1ff4401869708b61d5411e922d027e47d4822522d90d648b42d254a58c5e003c05584248ca7006c3d3861f1126194c7ae94a50cd338dc3ba85d10cd252a6090859ea94b224c3d3861f10ea20043fe8f5d169621ec8e993410ea6118ca53859f294a29d2a53cc3f06b60eaaa52c5a725e6099413182ed05e60c340318a0f2947136c53b54a1810e44caa4fc0f90b3d526e339949aa93b2c84428549b96fa11443565499971e4b3aa4bc23721cd5256148819703e5524e2b68524a26713c4899549188b6490aa47c45308ae105aa46c573064602140b88e42a397472c85249a3934619420b4c169240906ce48181b299870c4c661548b847e0682a44c12902560bba6f8c8011be249faa42cdad109950a61578371170e0b640d48f83008209fca149412878b15b486a42bd8ce625b415d82bd135214d42e388bf12b6521444f877b07894b0678c92c1113d521e3b991c8a23707340ca8191223552161ee850512da0af415d889ea90744d43eb90a6a90308cc0de92728037006c5434093858a024aa3fc17f231d51f671b83b2a8f70b141b3401b80362a0aa3cc2ad0ce606bc1878d930a1226d2a37c29306c551b615788b8a0d309c48634981845e0d8200dc01b10fe2604a378af38baa3294112884d160636b409292cf201127165c790089303006c98794790c3651bc4e285f728da1c5400d86f514fa29d453f8a4914ee19cc26d906915021e4c39189811d5e28c41fe882113ce26a45df8c1f12da3e8c6668af2a0d321fc1124af38de22bcc834547980364c3ca3789c528da1c5400d887f14fa29d41128a8114921bd439184d71d5e28c433285590ae6208453b8a1713ce01c44d48bbf183e3334834547789ae10d4332814d0ae605caa3ace370f563a9aa39c1af063a33dc284c9a9183e14244b6546da8da006aa37d1c7003551b68e385cf261d342e68582c71011500e921885485a70b4c63453518ee2023427885d5194e167442990f1109a402422d87cf0dda30fc1c29364a67f) (ReplayFast.packedGroup 6 0x472431786f515e634248e59115226d472e5798d091646313489bceaf14be29241579137151e486454f51379d5e0abc89b82af151251cc51a51c98e46006c3ec803b15e60454684904916463134757842504f644dc53b442589ee204c9f28425169e41143da93e0a26f486453a5115962a495c6ef5111806600d43d983ab10f5430e005800d07aa3612824d0490ffe32c2824c8750f8e2c5201dc7d9022a006c37a803b2822197626b861f086a4c7c2b9865d0ffe167c09094768cbb2d3c32e8025024236ca01dc1150dea430401d8a849e03139c451403b8dea206c86185f709e2045468489e713de26a45f889bf133e4ffc78085a7078a29f42d384f10dea00ec824852d088a392a861c01b0fb2045437a881b1a12279c4d48bf1137e4ffc2d38a7d09e216742228ca7007614b49b2815710f61e445b28a808fb3045400d86f51116224c3ec90c19b32206a3ecc01b1116352c4f38bf1150a13c400d87d90bee04543eb808d1126342437a93ff0b4e3c0480494231c96206c22289e713de26a44df899f14fa412652f8a810eba1dec8728cd316ca1cfc23d825906ea29fc53d8a17044e1e540b24f018dea206ca2c886c8fb3045400d888b11261f64729cd4b1b33279c5dacbf1150a2d5e9ff92f5249a2cb653a91eb14f51f6659687d90036222c3eb808d022a1bd42cb8ca71a96510480489e7020602244d48bf102ae4114391880106622a14540911314f92cb62d381150036222ca078d4a8fb3006c44587d7011a224c08a8d4b13ce2fc460f87d9165a2a149ff943725ea4f9c2854b2d950a4ffc80480630fb609ec490c83927ce4d523eccbf1057b169ca004115857a1dd471b87d90fae006c49081150c3e485208ac01b057a1f5c4908e3701f22ed43d387750ee2045459691f716ad2ed681388011b792d5e7ae887524da16944008e5927f92cb615e8e37124203e400d87a70eea13c42eb86511602168c31a8b5708c600dc4e6c3a71a52003a490c2bd0ee21d6c08a86f5124126362858a849243206c542886d93ce2fc43edca5f0a174df441e42df8b3e4d9429642bd85be2634579850b0036045416f898d057a1f6c31a861f0c66023439180370766073c1c788d309e2003c4368bb5222921b61c787a710da0d2c43b42bd8036263449087a705be045437a935110ea21ec3fe934123a61d4c9a48463057a20742d38af8931b006c4458115131a0e3c44982df011a1c8c4e686330c6a0ecc0e787db11a600dc2e184f1001e2cb40148bb581ee020429381350ada05da596c23124e51f6e31a86330fb648124e6c2df0b862634278808d00361e9c4e690f10b3e30fc9b29008939b006c4458115131a1c8c2d386f51659263600d82df0f4e2634319863510d627345ab88d3261927369028593046e3c024c6c7a70ca2430c11b875521821184244450b85be13c400d850b240a49b45ab88d3160218d498642df8e460b7a490c025004e4452302c98d0c09234e34a846320911f8e5c38a488c93200c0808d9921cd0b7e08a801b12420b7c302cb2316290b7e08a86f512420b7c757808d00361e9c3028bb50052444432488d310ed192637a801b022a0b7c302931913ce2fc4490808d176a00a4888929712721e9c44987e30c92003c1d986970c6a1d4c8228221072e2a1413d944f286e4df41a0464982164c644f28b0513da26e44f38bf11d5e215c01c84ff01ee2c042d1859f0c6a18bc435803714ee19243a7880905562a14729944e8c933abc98c89e714ee09dc4f689b9183e26a4393857b0ea60a7433881d5165a50dc53f86d90db612a43d183fd139a23c448788a3057644dc5658a9714864f3c3245137a86e24e460f8bf125ea4df441e896d24321da4a148a4aa2231ffc888861f1126446e26b94a90cd54446757931913ca2c144098a7704f62a144f689b913ce2cb4729d2f514fe19cc90c8a07146518162d381150dea4c644f38bf105be1812596d31915f3279c5f88605a89e2a1216fc1151242023400d860511160b7c59194028c0b0454490801b0f4e2be4a5880f90c0a394c59686331cd6006c7298b2d0c6a18cc3d3886b1d423c063a9880506d1394e1d983a91d2518163fe87ff23563fb43024af980361e9c9798e5915f2394c5a78e6b9ede21da729c01b15f21e9c729802508b64724a2d87551006201491693b69ca7006c57c802901f2394c8228b2d07520eca729c86b0b22007c4028e6a965b006c8228f6f08c24d7c2d24af98f4e1ff440091ab0ea23dbc242801e9243006c3d3850b1242222c4c68b4f10ea21dc31a8af90b222c5257cd39b006d263601187a70ffa47a41328b1a9243006c329850b0f4e3c940e7838f1af224844368b4f10ea21dc31a834b006d21b63d380270ffa1ffc43691ab0ea64c4423182bd15f200da490c01b0ca635e4285838f0f4e3c940e7802724e608c449091f721e24114007939d1ca524863d387fd0ffe219c8d590f10b3e30fc01b46538f4e187c44984d710ea1fbc3fe8c948a17006c3d382370ea61d542308f6f0ffa363c8224115822a142c71b87751e01142e391850a8b2f008c9ab450b822a170c2858f010051142e00d8115011a170c3d3850b0b2e24843298875169e2cb2490c5c309e21e9c2968b0128822634725863508c64c322cbc7fd1242165a329c01b0f4e3c940468653027e4114596c6350fb7)) (q (ReplayFast.packedGroup 6 0xbba9d2ca49055e4e9454249138af6297c53a830d14fa19cc48953a5a89e27f449bd4a311f9244e5438cd9150a0e7413d944f26fa27f44fb892311fa281449b84e120aa389442f8341068629243f1879f1f063ad4489539b94be336453a8a85150e0e7453b8c2f1e9e29f29b0cab9151a2b0c5288a39157a4d5e37c9478a6a3124c9a853559c6e17d49a8c48b0fe50a7e53e8a7714ea28c450b81af09b60a7a69acd352657002c27f91e30b494c36092812b1b661684256866aa52f3d143bd8fc4a4e73dec28650c1912e173c678884d1f8a121c24694352181495e44a8c4d164649628d7c29703e542a68548a288c7f1a3431f51a7a7922b328aec4f10b96159c2925049858245727bcc0b500c13dd6134826b05e5069e38f81a69693245c47f4a3d831e003a3b6c76d140527ee00580b092e312d471d46d9a35e2972334d321159910d654987931531069e00d81a713ea10d2026c2b50ce6136c46b87fb1eea26e41ef83dd0dae1b6470083ff03c62d240268af68ca71ff443a4435803600ec0d3887f27e61e9c7ae88750ffa2cb443d866909ae194c9a092f31ca50a0e4b88cf8834f00ec43f81a70036109438a8d09086a00ec43f81a713f61c54684801b084a1c8c37a904914ee2c8c6268eaf1042297c1418a7e93f713c42ea8cb08ef71e2c2ec884c886b29bc5688aa5159227ec3bd41a7807621fc00d86f5034e10943918a3d086a495c8d38f79115d469e553888715393de67bc8887252d3de651c9273157928f600d803b034e1c8c43f84250dea1c546848f7914d628f45488aa1062e469a7bcca7714be3424141936d10410a0e15a89e705063de44b6529795b2290c939c67b062e0a0c410525794e2221c53348af9576221c56941a795ae069c01d887f086a4fca0d3c7231482006c01d887f084a2a94568867b15ba29bc37a8a9509b61c5456481a70f220ad445741a78eba19ec43d8397056a077c4ec88d7125a26d44d6830b25a630c45be80a50146069c7e34e3b8b3a38ec2d2522d92760d0a8c1c5bd230548ae3c681bf0d9148560e486c8a3cf29d45248d23142d478e25c8466a3a700343458d84a3a3486453b51cb80664d82489c91301d946ce3398a7ea22711eca384e518f7a3942677c4bd23c5015e02b8cef0b4a12142cf4bcfa1e235e423190f128564a5a21ac5cb179e506c21a814d22250e4e58f826507252cce22d8b32887729c454b843b154d463e40991b2a22713c42e58bcf0aca4d9429350c1804a124ca1e50a9952e2a9c65b8a5a80771c5401d507591162bca822c3a7006d400e1d4800f12d713fc4b54fe38d1246aa729c59f0cd638fe0a680369c2f19ec5404def88a600a26b3c4850b49352e5308e3f1d5133165488e3f19892e7e653900902ae4d925a1cb230f1242a24adc9a917e226fc4ad4b2d88c21f64a0a8b00934711844d146058ee218123bdc88b15e62a5426d877b11a226d251bc293240e164411249fb8036222c1cb842515e61bd44fa90490b4e2c8c626934915a219cc5528a9509b629bc15a896d136a25f44968fe3173e359a4fac88b0f4e1dc430288748fb338dc8d5403b80762a0a3bdc6f510f61e4436c81df0e46290232ec8131bdd10ee26d82b511710a0e4f28b0513da26e44f3831703be0ad44fa4115863a27aa01dca7d13f6006c01d843b05061dec51b81150dea19742d387d9103528de6268b23290527ee08a8a808ef7006c14184250076045437a87230ef610ec32e85a723a62a0221dc03b0ef610ec08a8e528ef7006c215d23716461e2421544258c5e109221dc01b05062bcc01d81151a121bd421d8a81150a29f440d86350c66279c4df8bf1135215ec01b83a71b7a20044ad443b8dea0a0c579881b022a2a0454284f1007604546848a7d13ce2fc44d486f51b461dec23d8b2c850700ec08a8d0900361bd42bd888b050621ac21d82bf1036279c4d48bf1137e2a045428a7d12b7368c3bd8cd30eba439423d836b023e09641b088bf0442256c39d90030e7d1f862c990748877006c4458893022a1bd4860801b050618bc2fb888b022a342437a857b0a06352c4f389ed13ca26e45828c550e463abc4fd8a8123a63abc8e88bf1135234249958cd308f6047c5f88cd31352439412c932b1c2e230c526894f146d0a0e01d81151a120a0c6a58a8114fa006c4f3888b150a2fc44d482bf0e46006c3eb808d0fc21bd43bd8cd321ca368c23d836b0346169c59d8b2d0ffe13f488982f3208a003c19880cf01a252047b78085087600a425a8494965b2fc46d185a719a626a437a90e504b2047c3ae89bf06664c942ce84450e7e05fc140918e85071c8c00d803b0f9e222c44981150dea2a048e58b4323a60a0c00d81150076222c3e787230dea472c540931913ce2fc44498b2d15092d0e27b8b43102637bc7b7840b1a16479a8e5ca812632279458289ed1372279c75783331a1213c48e5921513f72b1451d8a9f14a60ab44fd5215a3a64c644f28b0513da26e44f38eaf23a2169c2ce84452632279c4df8bf1135234249958a7f19a61d74872932508f6047c39f82590f2e51fa8e9d31913ca2c144f689b913ce3abc53e8bf11b4647465698a5b154e290c1568a06a39713c44098def23663dba8e4c6db060222e289bd24d15b11f664f38bf10fb144562738b468fb3368c542403b80361f6401d81150e46) (ReplayFast.packedGroup 6 0x360e4428d829143220c450522f801248ba4aac88112a949de3239276a38b1c548e247d18d2a1f4295ac323256949c68589270a2df204c8b754299132313410992589183220c4604399856a0e627a7c8831e9d468e08091a2a5f71ff497d522fa45e0422996c69b265938664418e1898b30ffc62c46bf857e1afa99dc6932675153615f854ca3f7009c8fd51258dee44927d8c2bf1f612cb63198b2ca82b222c88841dd8df2077273ac0271ce950462919454a73b057c9ce47d190061f429a5c2c526954b4e33d92d2a56b13bc95a51df801a477a8aac88322a9478631791e0a29b0abc8a64df1900e37c29dfc5d729414ed60119474939b1efc4e641d989fa07629cac4f527293bde1578ef6a7474e8c878525b8582496a938c27324e131be4088c6ea44313d49104afd902a2bf289ec68722794d8637b8820a56f14c495b516589ea45928ebc4f123ad46ee40891baa317135c8c54b9b902a2e6a746c6971d1948ae346922aa67f175499f530d85964d22944c2c12511038e01a80e2a00311c48004ee98d0e3ba2841c3c9210542c613990b09faf0abc2de8fd71a993c6e3bb8f1a9ff319cc7fc8ce2a3431e5c0f19338a183180c6ff4fe38ede3f8a6d3c03d04fd33c67eb944e979f474454149779a1225b2048c5cf21822f3a026c04d034e2254048829f0d1234d214fc771112a213c1128b2304ca2c44696826b1c9a105c3f587ab04de4efc14f8c570aee07c44168835087e1ff43ff8801018e033c3ab81a10b2a3c5a14fc895044a1dc44278b2324ae09ec696826b04de0dac2d3829f0fe633c4186897699e320d421b821e8123013492b88950122173c5e7ccf1109a372c9868b0292ef29d45248a7712ee285a048c04d24ae225404881a7179e15dc41687fd1a6a34b46a5ca5f04f625a46848c570aee20b441a8a75061a45a46958a7f14ee180c8b84d2ba6c22aea5e7c04d112a34b4026925704f6024444a81a714be25a45e78c859e8a1e0469a884d0ffa2c8c416826b04de1fcc2148db8979f495c44a8c850b4e176c5918b03109e09ac137829f0fd639343e28299042e0c3453a94a3179d321644a884d1962214458187870ffe13f4092882f07f216846d98c85096a12b48d0843c853f0a7c5244091809a495c4fa8dc5034e202c444882d1b4e3bf414d83970756055c048880309b215dc6954bcf9a12352c53b8bcf142d352e52690db142534d63bd87811f8534ae13d91c51a1229dc50b8a49179f3f047244091969e27d465885a51a9617642ed8d3508ce2c0c00683d5276a2c6a026c1a70122203c5e581a7009a024440794111a5620ac5e7888f09ee152404b887f061a506a5e7c4f7179e5052a0dca5f150e0e749c38d1b143d34ae0d38d2b0121505627b85490d121dbc40486c500b2064c0075411809a384c0485403890e1b0a66ec4e719b943260e090c8a7cb123c36153cf8f262764504885ea74b10a43f9535d8aea4d729cdd0c926c7087c10d82a503e528be2ba832710690246048804d034e28bc95d535d865220d2998c7850d854aee44d857109ae20b441a866d0cca1ff466d817125e62ddc62082690fe50246542809114fd474e9e8907d0ead024652f81a7009a02448e98a75257615dc19388330ffa29ec66c8c6aa577024466c81a7009a29d495d87fd14f631ae2de8a77150e136c87d8c6aa577069c026809123a629d453d93310d121dbc36186c507d207049ae86890c7e2f3c95d8808a663285c53b84db15022a1c33d86031991474e52f8091009a069c6cf4e17a5ce513a6cfca7514f633642de8e17274a1a243b787f50d860f646cf4e1799b216f470b93a4805b0c9c0164d9f9b3e513a88bd1cb10f93f7609a815102ed3956194802c8123069c6d2857714be223c77e880b009a069c4178b5f0f661ed462f83ab02a2055c53a8091111e3bf440581a7105e2d7c3d987b518be33ec0f88e551006201c27f84fd001e07045bb9331034139560ab93bb0b3e169424284670d16202417086c681230e3c9be832b1a96200c27f84fd0122003c0dd8b770d8a1b1c09a875b07b2169c4218a01116a13642864d4b8b3e169424284672656474a5c1c6f91705349644d8571106a352c66d4a2f834e202c4488fdc93ff0fec2618438809b013444d81a713fe203c2ad882c93ff01344ff8a2f034e34946a5c89b09ae320c33280d31f9211041e393629a4b069c6d28cdb9136135c3368665025a4bcc0b980330062445c5b2c7f30fe21dd43e24a2f8ae201324ffc04d1136069c72a49c38622285a489c577144501365428913111e3bf44058b5f0f6a069c6d2855f105e0c341cb879118be270c19283ab026e29ec53f8d0913fe297c53e8a75150229dc51885bd0eba1be44218373009927fe4fe89f7125e26dc53b8d4b09b622e415a8a2f1a3e1be453449c394f6244c4478efd16be1ed40d38da50abe1e4462f8d09138629d42de89fe938727f413d83ab138623f40ab844509b216924ffca5f14fa2a049be8cda938727f44ff88fd138626f426d8a9f16ca2a8a4deca8f16ca2a4a489ca7f14f62a146928cd9137a29d42de8912937b0c341928a7514be2a1c3b6c39d0b7a29f4518867311421be40ef89bd1d5224b4499892f17e2267c5058f5b0ed9349653d8a7f2736069c69253c98b7a29d2047c0510246023a9dbc32910654eb615587f9168a)))) (q (q (ReplayFast.packedGroup 6 0x4b723ecc4630072495c40c8b37057e1f64019868501be169c2fb890b06d6432c24789d507f6336429b897d17e2530641f8a848fb300dc1d887d9004a0522a5fd101001d52f608082bf21960b9c22d80611d06169294bd179039a09bc87351f588b6432a874c10109fe0afc936896b0b4a0d3422d90e88b7f206459b949b0b7d400e31a9002a16f1e0c6f14f3d8d120afc0e0948a8b7f206459b80390b7e0afc94b87131e7a42dc8fa88030d161a340fc8101297a3ecc3c281c91af20dfc9ce834b26d152f615f87e502023a0c35f82e700c147d615f940923ea00340e08b77004a4f341c080f91e86352411c83b10066119c9a151f5a81247d49c45409804607245bb5389a19600a407c86bea16f3cf401c92970e26206459b90c92812009c8fa88030d164e241f984d3038e42dc74094b78fca003aa04c2bf2196433417781c9011e1afa8fac78323e93cf640c8b3700723cf43c18713064e43248fa87fd00594e9ea3a8a08a3eb1b0c24191f4a713433497bc78307e636e294bc819166e00e42df82bf0d121c4c7f194b50ede3fb436281c103924a5c0a490cb00524e241d8890b001e13fc03f91a2a52f116c8fac3ed091e428a79ec3270f1520a638d832523e11e2e15f90cb219a0bbc0e48085005116fe15f9297070616fc6f6878b108e17642ed8b23274e514486684ff0202439c4148c07045e5014365478b870644d45fc878b0f1a03e47a18c071f6208e41d8815f006636ca6f6c6890eee4e9c6e0c6c9011a1b1201cca7714fe37b440c8b37296e1e4464280391b822b0c405930b111e2d7c5a791f49b831e4438987931e7a2af43b78fe30d8a3fb43a88753006e098c07f940925be13fc16394a11216057497b403990322cdc6f694b7190a29d45428a4929361e4426d869b150e52e4301879f0f26370454086890ede3f8ca5a8fed0ea21d4c638803707b225f409b9409209a14dc01c896f0da23f1c15888b8a96f37b440c8b37296e282c53d8c85150a260ca4d8a86a9773ecc12154b9990a3362a5bca7509b637b44b98a49190a50b41ec94b5150219ec3bd54b58e26259aa59c6351e8b0ea443c477b855a23f22dfc8891e8a1dec92141678b7e059c3265027875252ca4e6c9cd058e040481354b381fe3a4c0188635295e400aa58c577276f1c949db54af88c6037a4e6c7bf047a273434a94ab88c61d626f6c819166e37b4a52c89516872d0c8534ded94922a1453b94a519b22a1c53a8a7d1bda29eaa54c4610f5244045b7800e9bdb37b453f54a7858e242c7d9917300c137b62de8f4f1bda260a802c86110ba0e5c3c88d289bdb30bc30184db18b219cc156900511fa22e436783a3133a269c6f651018d2a4402702c71f1c09529640c8b372937202c985888f169e47d4a4d500f88c2403c3ec54a395322b0c6108ae11cfa16f41569180a94300c407f859f0b4a121472c8d790bea0d9c09891a32812119c0068242a813118ca04549b911e4c2ca41c4891df952062b88719106950aea158a5ea8f31c7ca3b542b949250ac026861d0e2651de44d857109ae20d485c90d2a85729fc5248a7726fa29d402685f71136136c38f8a2f1992285a638c5bd177e2fc4638904c966f2cdc541539b838e4e6a968c88b189a2c8c846d2d11629259e344896698d715dc5104b3794fe297ca158b37211a292492b8a750ce629f43898cd90ce229ec6358a84a11b013431986350cf64df4338908d150150ae52f8b37285629d2a3acbbf17e225b46a793aca8570134a1594750bee29dc26d8cd9150e29965328e70a8eb495c524542ba8ea0132973d2e710752cde0398a82946f28dc5a04073a85601cc59b8a7f0c3a188433d937d1ee61dbc5404f7398ee00da59bca7f14be01cc7b98b36a7bb45a44165227865620d27b9c8970b9e2144165884d04e60e340958d4b8ae231fa59bd42b00e6188430e861f0bee29d453b8d4b1ee62a1443f84db055e0dc43fd8935244e15d453e871318ae20d45188969166d489e67e8a169ee73dcc542857510fe0abc1b880370e3e31dc62b88350eb628c418689889ee72a1443f84db055e0dc445c891f142e15c403882d9061a3dca6a5c4db055e0b2c54288b913ee142c01b875b18ef226c38f84d718ed01cea15807314fe352c52f4d9fa0fa1d4a6a5cd4b0ce6367c6428a7c9b3f0b2c66c8f210e420b2c53e8d9f150939de3fa82cb0b7a513c76289fd12e625fc73b85369a9751dc31a86330bee489c52f888f101619ec33986711a9630049bec67314f9489e447880b0ce2321468487a7044a1dc49ee88769a9700dc54282cb26fa489c6a58a7ca8ef18d431986730ce24cdc547908d806e352e4059479126f223c3da8876853f0ca46f5407394be50ac2fb82cb14ea24dc43f947719b232140398c850e3e0a7c6a5407394ee336443f82af09b629ec50b8a7d1dfe01c43fd88b912fa2f344b7853900e6242465b809b0b4e11448468850a8ff1a24a3cc76f268124dea158a750bee51dc1578a871cfe24dc5055477a85629d4a3ad4730bee29dc50b84db1991321644a87131909307644a8c1ca8e71c7c2bb8da4a8e33024a4d545589ca0ff46d5543d87e600a2a1bc4d70fd14c7e26b8573263d01ce03985bf0a1d50d6039850ea85701345414a039106280a79fc4dd1e7d41ae37c906a91831e6c4605317802e4c5a978d3c525e1) (q (ReplayFast.packedGroup 6 0x2fa2621c2c718850d3e865834f2162121c2d052f990c2318441e52f790021ff411e8de0a5bb0aa4130826b06c149b613881d0a3df028450b51ab9a564c242cf514b8ffe42ec2cf502184ce363c1b34f29851a1fc2789c2ad149134ae59d8239045e4ca400747798d1208dc3bc8756963b4cc458e86c29a470ab48a54c3da5e649b25f4c97b01fe25ac749800e92f700c401994ae884b0ca44bd40398072203c057888f084a2fa221ac43515211db652d82ad14b628a4170c3111a450766407855f187902be057804d0bee00e427b81d924ae34ac3b682e114fe33644078e13061a157ca0d80970a960fec5438e7f141626dc54086df1e0b077c5184ebf9a3639fa3b6c71f221e29fc66c8a8714ea2a1452f8a7b142e28c418a876c85c3203c27b87130d121dbc40486c50abe0b844d24d2b83b200e4685c80f0e42157c5de41d9807202bc02685f71a5e07622dfc7211be5076666c8a87150a29ec73f8a0917e24f24a2740af8e3e00e42af80af101e13dc69694a5106621fc0ec82bf21720c9c40485bf0796102c20384c92042342c54286990bee18c401b81951a560dac86584d31e520f647898ad5148a2b6c56686f9262534ae15f945101f237e2264c4f7057e2024642800f0202132431891ef006e01841738df88b7f0c9c15f855f101e13dc344863f0d164084007862d0c62040401b8df921960b9497b41d9807234b443f855f101e1c7c41994a5015e0cac0ec8f05150a34ac54385bf0bee3afa8acd30114e916fe2af880f0e3e20cca5284f722ea15242a280c70816101c79484d308ce16fa782d4a50e3e157c40784f7170618b43188f052056003c34583e91e1140ae34691589e0b13dc1638101015600dc0308079188237e472c843321be331c6dc4df9a8de0d9a5c1c5490a8a02ac20381f922b2003a0ecc0390abe203c38f8833015e0caca528d2d10fe13dc96e8c8503b217dc31686311e0a003c1638101015620242a580610ce20fec0318df915aa291452e8acd035e2e0a6fcca851bf229ea782c69508c64d9c3d5902a83b313dc8ba854903b2383a0b3c7f30fd20a3c15440af950e02bc0b38039101e1c842af8df31a5a21fc44a902114f617dc5428ebf94ea16f453f8a7d25f22a02057c039101e1c842af8bbd09ee37cc6428d2d10fe225453d8a85015e17dc31686310c9237e678282c7020200dc1cb829306ce21841b58a0917e24f2441f4649801e02c46fc40af9d7e003c59d8e5909ee152475f800f015e3c14163864923560a4c8734f13a26e3c4c4fb5137907e20f489b875d25e94d56152821ca6032a04766d1eb14f932161628ecc82cf2a1c01c87211be63214a5c880f09ee157c5f292dd204217dc778869b141a267c5048bf1141625cc53d8a75150a285c5408a490b7a20ec41f8167196a01c41bb876309be1454010895107c5408627b85450a923afc2059020a5bb203ca5a899707d246fa8faca750b7a2a128c2d055150137ce1948df2a21f0c9c6f950e9943e297a480c901036941ae1218364a0433e847a1c5a5230a167a1e5c43f079645b26c0ca7f14622a040ef8d809d7f13dc2a28549079a3e842d24d9b84e2074a6c7c27307290fb61f686c29a3b347442f4ca9995220fa413cf7b19691b3e8878dfe8b7f16741aac5a501f217d201cc03914ed02a64b988fd0a1a0ae415b9020807329d440c8b3729361b3c2df803924ae02a440c8b37057e29fc66c8a8509b6342453d8355064e29f42de93e7230620ec4fe89f7135625cc502904d1d7e33e41ee803f104e2914515806f20d5209e8608a808d9f00e441286cf14e92096405888f19f51b3e53f803924ae02a419285bf10322cdc15f8a7b06ab336426d8d0906aa209454285bd28ea20ec50489fd135625cc67c80630d9e0bc2412ccd910491b3e0d186af150e38643678982904b0d549f38a8486ab136c6848ab9159a2b2c33485bd274e260a054c819166e00e41aa949b01510d5615f8697047e530c96e87a9006e03fc1b39487219502a601c8819166e0afc1aa87fd297e13247378819166e00e415f925706aa1ff405494bf104a48a42648101076200dc9b48fb306c612c485882a91b35209626482bf1216057c759836b1b1e018ca6344c98202200c32491f50b4902a61aa88030ffa00e440c8b37057e3ccca5f8101015239bc11e85a508b63d0a054c819166e00e415f85bf24ae0d543fe94bf02020c943908695015248a41d8803726d205244b583630b4e323c85884c91d020dac3f68a75104a4ae403194c0904b083c21e47d999b22172054c819166e00e415f925706aa1ff4a5f8101064a1c844198f33100600cc05490e928924c049b190cd00c6134c218836b0ee65314a3243558072495c2df8819166e0afca6183550fb2002c27f810123564a5c40480330152512403f94c9104a52f441394971a920aa49aa939ca9930afca6191ab006613fc08080a92892018c86682ed08b60daca63d4c521bd0d5640c8b370072530c15f9257064a3ccc3ec84ff020246ac01980a921d2512498090cd00c60dac3b9845b06aa53162d38a752983336467c897313fa53028d5c101076200dc9b48363216246aa874c10109fe0afc01980a928920bac873890b21d1512608084ff00c23a0c8d140a980f602a403047d990322cdc01c94c3057e52fc00787ff28921f62a61c7ab047a) (ReplayFast.packedGroup 6 0x35e483551df81be0134406888f261645665a780369cb70c9c72d500f8f86003c2048e629dd752240ba4d9b874e46ea06fc04d01be26f434886930d1e366c07f815f1a8d366e77594a5009a1c1c4de868f0d261a44402880301be20347cf81011b6600d43d88e6f1bf20f2c80785ef184e366a807c5430a82018417388328797371c72c93bc818f1a1c401880d081e157c1e5854b1066031c00c4eeb8822013275dcb231cb136ce1d88d549b370a446214d478062003c1638d5499d7327401b4cbf9a8e21725b1d17906cd26f606f85f7009a203438394a520c626f400682c5193a00dc310863101fe057c4858cd906d23a4c75d836b044206440cb87910dde0fec65f84d91b36432c85b8ceb14fa2b6c5b18ae09b3733646758a9915522b0c570939d18e225f429b4ceb99b21f645048bf1150a44dc41e875b1de532fe02693091cb2371c67549bd809a203406f870720c652949af9309137a1e946d0834f07f64b7c07c8cbf0c4218c46cd800f08c61d443ad8a8714ea2a1453d8e1914ed32fe8d18cbf006d26f6026935f2612529406f8db30062188407f8d9b001e26f41e686851af239641218fe6937b013406f8db3006203fc0af8631294a2034383935f2612366c3108cd920c617dc37486ef1dd61e440f685a3088a1264807939d0fb228245f889bf150a26f49808a7a9b6720343839063234636cc00780372032310a6d9c80d0e0e418c00580371b661ec465c889b19021fc2831c4bb097e1ba26d9c643254a3dca6cdc15d02be529a6aad4bb06d132fe3dd823d0eb2310c65f4cb9851e0a2c3754c818cb2197c4164c0194a62a7c7248a2097a32aa452e8e491455037e02680df0823226c831434f846e1dd43a940df809a529406f88030d261a3c7cf810116760a542d28d79006a114c9cb42958202355459d40df809a1c1c4068411193a037c0198c8081bf366c026880d0e0e104464e82c5294a037c1cb91a301fe4d7426c84f71802477c1fd8bd1052a36cc1a690cb06fe0d3c26982a919721b943f64cb986d6336440686eb0f22068417291591cb62a645548ac315b62b845668a2b0b7a19d40509475197136ce162800906ce0644a288025279a36ca14ad0b7052a07042fa813112e92f46004832503722f428efc2c50e0e203437486ef0f22063c0cb836706d60e045bb8a8722b3336442f8a0917e244dc5424c018822037ca5282c5009a203438391a326ba13dc66c80ff1b3632741cb8e5706ce08841198191032e1bac3c891df055230049ce8a7b10be28245f88cd922b22a12600c7071dea1f2460051df8e0e2034375879119b2477c9ce8a7d10be2a045428a090eba19d49c851df8e0e203437586ef19163bd420f87cd0431395e72c8db31b8f009472b4d9b88220b14a52804d0e0e037c1cb880d0f4a08fc74693690dd61d4c07c81e70eb61dbc1b38d9b06d613dc35bca8719b22a1497c8a7b0c0629da208c04d0e0e20349af86b70f5e3ca437485a508224fda35bd4a501be01344068707234633640ad80ff1b8e0e5c984935d277616942cf82ab058e169c00783cd0dd2477c3778bdb0f2229d480786b7273b297456d8acd0cea528a35bc85f14ee29f45058a0909b623f435086b6a01f1c1c4068c8b0d8608143e4882e9b8f529402687071b8e4d7c8074dc7809a20346e391a2a72f17d4121813321cd4da623087b916dd359e11983669aab359c6aa4d9b858a0134984935d006e26bc6cd906098032034417882d18020cac4a281e70376109c10c535d809a4c24a504dc781fe25ec00784ff1b8d468e7b98c2716ea1baa6e3c04d2612167c2d28e59090a118c2fa800f02620b1c6fc91a281bf013438394a512d6371c27b8f9f17aa037c994c2c525f9371ea52896b009a1c1c4068f9f1b8e00cc01a8c818f5e32026e3d4a512d60134383880d01be0b1464e8ebb006e1e9407f8fb306c60da40c88dc7004a04cc6d94dc7872a2f4419380b302f205825e8ce051b8d037ea52896b009a1c1c4068bd1001e13f49948eeb079a037c2d287b101f21bac2fa828b0926122c3f653298b3a167c07f8f7325770f340074bd192d64aec71b800f01f24d7c5e84eeba94a35e40268707101a1bbc374800f0f623bac27e824301fe4c2472c836495f7104457d5309857e2da26f2c035006613f46f2859ca5772fa483080369fe710248ef4ebb8dd607ac0cb8ebb006d33f653a8a7714f62a1c5248a170c0633f27b9c6ef1dd61ba2794c4b9096a1ba214ac5a11b66120ca01404d80720a5430f804d10163fcc4488b4f1edd34962d2810106b207e44044cdb91361c849ae429580723f3c0394215858a4ec41b0836904d64e5a039c03910320854039942a842b00e42b8889b0e3e135c41a8295042a51dc517861d19b50a56794862102a219b210ad309007215c438f889b105a200441a90ab09ae3dcc692861d0c42434c9ce871f042a00dc3f887f3052a3f346c783609ee71c7c44d92bb0c3a18847b9878518824bcc07c8d4b02560d8a984c0390e3e226c26b9309265234943108f29a0523ca41d853298e3e4aec3109328a61300e42b8871f113620b441a90ab09ae4c249948d250c3a434c9b4939da44e034c6a585cd0b2642ea9b4c71f042a00dc3d587f0a6533f8c3b78f72a62719ec39d51bd9bf2439c8de44cb899610146f293aa98fb31f453b53098c42))) (q (q (ReplayFast.packedGroup 6 0xb04a739411281a169c2eb9205054647e404687ed1ece3994216908521215036319863507e20f9c00794e728220b0489484f1259e0f148408a3f05de06e419842398c6a18cc11c8036a723072436553758f5a1c242f7423981ba165c11c81f9188235ba11cc0dd284644a483a82392647169c8484d4189864c8c40f8abf15ba192c6a093fea647279c4f78bf1133e4ffca6c5319874e539211cc0dd2012508c317912920ea13c42bd8239262f392c19cc445066b29f4541949b24ca279c4f28bf1137e2c145408a8514be1d7433a8cd30e7e29dc50b8339066a2ce211cc3a7057e4504a698a832936279c53e8a81150a256c10ac6f714fd03768fb80dd07ea44a483a862f042a169c2eb85231ece08e4848d40d13ce3616a4d8a82842b03741f3800f0f6a0fd41ec912920ea18d410a8d852912326c843ca83150a526c4f389a914fe29f480dc6f7264536169678b8f0f6a18d4319907509e252bc07c8d8f072a0a8c438ce9f0a51085606e92cf07ce003c24c856d042a515a11cc56d1cca03648428017065908562b687b50c6a18cc317907522520e9ca5780f90472363c1ca8f67042a023415181e50fda0cb421690d681bb47dc31984f101ba1c540fc91c1186e1b1c85b93310ada1d6c620920520122e3c84885a308ce00340e59205201244a483a887115062a145718ca9a89a38f2438c2a5171e018c894862f074e52e41b2832f05560a44a748a8281bb13c46c28591195244a401d862f240a175c83a86331ece03745418ca905461ed42d38871281e526a6e4d21f281e4c62490d317065a0362438cae30ada14ac0318a7d1242005c21f83fb1d0243bc6e4800d03aa0b2410c88091b5e21c414e4dc9959e3724a524ca99f3e421a06ecd85240a0a8c2c885930b4e1ed43179075225213c41d3822f0fc24dd47328365053a201415594e307ae0dac85881d500760fec3f6842108464aa429580dd00c60c346548acf14b22b74a24901a9953294c6548aca959f37245678ad30eba4e42490c921243e279c98c4ce7a43e4c644f38d0919ce29f44ad9474a72338f45695087a9ae24a40f5800e9b0b18cc31785f7225213c4292908729aa40242b680632122048c2d18467001a0f541e693911b0a0ff65418a7f07fa4ee637b8a7ca72313c42d184450a4a15b43da912920ea0e9c6fc93911002088414893b91506526c4f389bf14fa2a14540875d0e7d533e13982711a753a4600b90d2883b18d431988110f6e3a448fb800f083a326a8fcd0b123f1268e4d194ce95d715b4575525d865e085a871c71d24b93c0618983191425392613d8ae31492297c8718a8487fb2a0c53f881b13ca315458289e7183e2b8c53e8a5f1492419c53b8a171d3a0ffc7248d0507fa3c0496a54f390224c1c9dd83aaa9e31c0c3439330a9df12d41e68f42a9db13c4a4989c4a9d70e9c4c050339a5640caa52d4a514d553a6a4d89ef11da279c60f8ae30e3a085c10e81a300220b6c5268a13014202fa9c8cc432721539e86594aea9cb0afc3f053758b2648149ba93e6a72313c429290090ada2e3c9c84c9b90223e7c64d54e39f3e535aa70c3cd1d01537e23d84770c955376538946d14b5536e56c8675159553663258ac0a9af10241eb51418ce245046844d8590223612a6ac02507e2421aa69cf9f2281149e03e856d0a4d421e2788525210e4022a68c711042d533e8138036a99b0d3c32854cba1e216742cf845b01e638dc61f4d9f8ede367c36254c98f4e19444d1834f0ffa3dbc43e54c78d124cc24d1c7bd08c22dbc4d149c589e227142cf4cdd99ba25b2a2ac67d28a953163aa82610fd9530e4e68036a08f0e9c82354c1854e070c10f54bfa40a169c9ff883f28120724346868b06d634ec007532b82020a5499585a5095a1fb4130826b21cd52f65678da3158952ee571940f103d274e4e987a29243307c5f8827b150a503449087da837f1a340df86c4a97303e40978df923ed52be162803704723dbc1b054a7864647c2a52ca5506e22b4a7dfcfbf10a1528e5658a5b19ea290aa50c0fd1e85526e932881e9da750347695497902200cc89c46bd8d7a0232a44c08d259e3f340814e7b9cf6299aa43c83f159651d652d940b1b9d2bee3488afb006d4f9e1d393e7001d51be34383ef20564b9440454658b3a2cec7b8c8111e521a4c7b8544995ae2b243ae8adca85707a495847e392461f8c52f541b881210e28bbce3b08ce3d0c0129176a80707a42f753e7858e1f829e4c2bf12ea0dfc1318366a27321f40ab8f430b4a0f3473151178f82445a76ec80b111e3b72285ca5f14ee2a1450b8a490a160c4489c53bd8f5a2d7a9d8d3b121ad4cfe278933f0a4a4aa43f0896a884b15bc21249a389e218cc3de84611346169434a93f6a76305d4094812d0a514eae34491c095d701f429541698ade13c486a8089064e05a42b7832715d60234419513993fa2fc44bf91391d394e9e2b58be4a67b15bc19549d593aa510400750c3864a4cf2439c3ab10e6055c2d290c31e854e5e4058b5f10ee18d41d55391a1220d929b4c56b0e4a20b29aec63318552e8638c8ba0a13b0b0c5b44e238f76427244bc80d1c45024644b8090a6133ca41e68f72a3bf13f4231917a98fb31f453a506b8f761d62801c04d101a037c8ef888f2965395e07f83a90c6a00c401990031aaa13f415f859f1cae) (ReplayFast.packedGroup 6 0x14b40318e4b0102118c0078c9b07f9040e278949281bb18d431994c300af41d489493f300ad030e0058ace80b32ae44438aca80af030c06e912920ea0fd42d3909100b2015c06192050ba603741f3852327f644a483a83f50a3a10bc27881030f5a09143da87b30b4a38ec71f8b6d225a0c3454294bf13fa304c5418147a43e2072081c05900ae030c90285d301ba0f9c29193fb225210bc08184cd239621f440091f91eea1fb2081c05900ae030c90285d301ba0f9c29193fb225210bc2788f43020600c49dd949701fa0534007887d225a0b040de92fb24be0bca081c4f107ce45dc7a18523240a175c0ba8d8d006e42148fc82a3085a1fb206ec0c3240a175c02b9129085e0374620939081bb44a483a805728464c8c061c05700b244a421784f10b3a167c1e280c3198e00cc01a80dd282214a4218814702060eac9834103a822331c01983f107ea44a44008103066215e44f090808207331c01a8033020603dc9bf81b9147d040e014810303860a9c00490dc828f13c42ce8cc7006a53ca06ed12909e2015c02c859d0186331c266907507ea09141f88445059610bc19982bf27323d648659465228205ec0de824b05da48d418681f5054e03743f640c389e2015c1e280590b3e1674894842f20ea51042cb8c8901861ed43d993af028e0ce2061c05709e232242cb80590b3a11141e29129085e41d40618b9f10fa1ff458e83348187015c2cb944109e201642ce9129085e030c0a3c1f91639030e02c8057057e0ccc278859728820f142ce8445059644a421790752282030c2668de508a6519425a800f087a00a4865817b037a08cc00c824b24f20a9c13a81f5061a03763ad8a83103e279c4d489bf150a2a0453e8a7f264a1cfc37b8797045643940d98910818713c42cf80ff208a13c42cf80ff057e3224a2083c50b3a21f440880372066030c865801909a6523c21e40c3857e34ac81982a516b65174865405780ae0fd402c9075225213c4061941101ba1eb412287b50f6616742d28e3b1c7e169c21b8921002e421206ec05707ea03742d3892100ae03742eb80c328220f9c02c912909e2051c43e93bb09e2472c8bb8526828f015c28e85d70b4e030ca0883e707ea0164894842f20ea13c44088437002e051c01984cd0a4e25c4220414789e23d0c8bb8527029a421206ec0dd2252016427880570b3a331c06183f507b241d48e593071022421a06ec0570186504489940c380ae016427880dd048a1ed43d980c281bb015c1f8912900b210bc06e85d7240a148c11c81470a4e44a42d383f520ea42420a3d07509e2051c1d38037231e4b6405b82c720424caa0a3c96b0cba02da06ec0590666015c1fa83d9225241d421784f10b3a167c59d8cc7096a3dc4266918f01ba2e3c0a383971506526c4f389e513522c1460093f1203629fa0a3c4f11eb24e6411982c506c209cc135887081bb15b42208017028e2a0c571921f103a279c4d4932d14f9015e02b8059225210bc27880dd0bae48143f18c41037e4cc4365868b04d2003c56787b3099a1fb2567d4a1006d10ce53f843319c6294a490d075225242423f1c0dd225241d42d394bb15051a66a7785a48867338c65d8a20847303fc1d490bb10f9015e894907500b210bc2788035006203742d385d7240a08e4219800b00ae3d0c9b285272122310436581a3038a4d1c542944f0fc627f2293c1750ada2482219c23901ba174c2eb8031006a0164894842f09e245ec23383d5163a44a421787b5006a03742e9803100b213c411c917b08ce175c08194ef0866169c83a8437212215b47ca44379b922a0a219c8111cc508e606e92050546175c2d380590f6a44a421790750af6366c1d3822f10fa0a743fe880103aa4cc4a75836b216210cc3f68239065e4cfc21b821f1506526c90f89e717e2521a11cc56d15062b8c6738017087e29f41fd8ace81bb53b402cd12901ba18cc31a80370a4e1ed424c80590d32169c1fa90750472424234cc3f1259e437ca2b80f700520a8ca678e9e8473037402c8083058644a483a852707ea18cc31a80370f6a17dc21784f1078a169c9029319054647e490087ed061a350202cd1290a4e08e42d383f520ea424411c85d71ece41d406e80090c6618d401b800b27ce481415185270a4614742d383f50f6a18bc2fb9129085e13c475886991242016440488670fe2130c21690d7061a2a0c762881e9d633ac47698a829d630a8c0f48aeb0bde09c4741c4190fd92bae0f4850b802e0862217c709007508e6319863501ba00dc29383f1259e03dc01482a3047241d424c87b50c5e17dc9109457085210bc74f87f10eb6099c435829d03aa142a436d49b10da528a293c0dd0a4e1c5457582c32882020c90291f927212bae89480dd0a4e1c543198635006e1ed400580090bee41d474185a70bae48149f38c4105461b2c3f681c509862bac7588ec593ce27bc5f8899f289e5362741c7150f6a002c00484f1047240240408e4b1882119c365802709a64a0c0e5452781ba18bc27885270586510404194230b263996741806095d72afc52c8a6f1d8a2b72293c0dd0a4e169c83a912909e22bac84845278c66037431a8037047244a431784f101ba149c83a9317201108e600590750202437c16383a706c6371c23340dda3ee08e41f883e707ea037431a86330c5e41d489487b5001e)) (q (ReplayFast.packedGroup 6 0x4db221bc7b5007610da21dc43300fa10ec0d387b5086f222c21b8f5d051a3cb43f5443b80fa0e9c21bc7b516b910ce03e8d8884ef002c34882770de50ffe33a8daa84ef13f41e6917a80fb47dc03e827710160b7c49b43938d1e1c3c71142df80ae0134347880b0c6a18cc38691a2817716f44f389e513de304c5df8c55133e365467c8ec31e46192c326849b017509de02b862f00fa273413b85f708662cdc21b803b066a29ec53b8a5f150a29fc26d82df19c610ec5248e771fad0b7e5428a7b0b7a29dc4f389e513de304c1c98bbf18aa267c6ca83ff05be33e2293c76f1f5d10ee40d8ce3103e1bec217c30d085d10de03e838f8c0a0e3a219ca8300fa10cc1fd88110d1e427c31785f7066a0e4c9b6881e88671a3c40887bf1d090e3e3df888b146d0b7e79180bb0c9901f602b87b500fa01344058937111e06ce3838297051a2fac06ec5ef0842323203ec62f14ee0374317805700fa2cdc01d85f705be06cc53a838f103e206c1868a7f19c61bec217ca7d14620a940e3821f002e526a1c7c9e713ca27bc609839318aa267c53f8f2315020ffc5df82770cf629ec21d85bd0c9a365467c80bb827602ec6ad41b380ae0b7c06e862f00fa2cdc53a84db0366279c4f28bf114fe2a0433d94dd071e10762de944e85bf0374317805700fa2cdc9688ae3103e2a0402b80dd007601f444592d114ea136c4f282df0cf60ff652f946d14910e3e528946d14cd0b7e4f289e714aa29ac157946d12ee19c469a407d950618bc53b805700fa0e9c31780dd007618d42bd838f057e0b7c20e83fd103e206c186921f054a526c05b8017212a530410f829103ca4e241b0802505d63f4a1fec3a7057e10bc68489e717e22a142198a8107fa29f2219d3df297910be549933715222a5c5478ce307fa279a20ec2df0c6a18cc0fc90b72812539c9c443fd8dee256a1c7c1b300ae17dc53a827713ce27944f78bbf18aa267c7618f2314f60e3c2de904d0c961934a6f849b098a04ec3bf438f80fa2a1219ac05714e906ce571881e80fb0e9c03e923681bb015c31787b50c6a18cc2fb881103661bfc343909f1ee60fec06e8a7507263c320d9c81100ae18bc2fb81b325a210bc64e900f05be29f453a8a8310221ed41c783348727279462a8ec314ed0cd619a83fb1d0a19c41c98b5713fa304c40d83cb8dfa28c21c9d21d103610ec4f2438f81020fec19aca771d862ed44be42df8f6a0e9c0808c431a920a2486584d30fda42c424390de8473279c4f28bf116ae536c21d41b3902218cc3178057085e3274807823905be29d413d81b285bf204464e82a503d20b7c575832f29a10b7e3da8daf03a20a74138886b0fd508e60058057074e04041638b41079637e20d9ca8114fa4d1c33a8bce81ef31b42f740dd8d0e44f438181eb1ee64d7c20492bc81031c44a01407d9646164c2c7405780ae187c449946680af015c83a912927e5015e06e920500ae1e9c2eb8e371e4a49bc03e80810b8641d427881b3047203dc0078c3f0586020c030815b10fa1ff41c9875320fa34ea11cc05700fa41d44d141b381ba015c2d38081225241d4a6481b31505073e542949b13ce2fc4a2741b395c62be440f40f780ae44a4217807d01ba1e9c90285d71c6e00dc2668461298903762788057160201f404087a7299600da03ec081225210bc02b85c30f4e41d42788031139a040c06e85a70bae481471b817507fa49bc9da823105460ecc33887fd100a1a242ca87ed001e21f41cb80f700fa020c03080b5284644b490083d9150a0c34541881f243e279c4d48bf114fa1ac40d18d4f1a7501f61c78275034601f40e740f78aa635cc2a48419265d01f607b856d00fa45947218097061a06cc40f8a5914de30d456e41b384f62794582830481ef2a0c05a949b00c2279c0318c1f1c91037611c80dd225213c4040859f00ae43c43d3842f020627341fa83d900624d942e184f1066a14a4a4d81b313ce03dc4d4800f14fa0ecc3ad920914fd040e018803510224afc34791a281bb015c4e6803109e20b7c040c6350c6600dc02b80dd00ae0204894842f0b861e9c83a84f1078a040c21980230116165c29483f508521fa46dd875b06623984542836b15063a6c71e410389e202041e291290c5e015c21785c30f4e219c736810307ce003c16180830a5206cc07b8e64836738dc01482a31d3d040e2788e6d139a18bc296944113aa392c80794e08103015c8fb808101bb48142c893b4810344a421780570b861e9c0818433277e015c3d385c3225210bc081843320ea03741c7808107ce0fd431a8177065e06cc20e800f07661d6c53e8a7f0ce610dc6dd82a503ca10b410e443790da2a0a219ce3700520a8c3f543fd9c6e49f219cc7df05121d4a081c103047344a454141038c6a015c04083e7066a05dc83a80dd071e040c1fa833903661074007869704710ce602b808120ea03741c783f507b2170c71b802904624c4413a86710d1e068c53e8a7f0dee43aa19ad221277e51f400741038b861f7c15183b30052003c9df81770365020602b8081240a16449da91f6810318d4319803701ba18bc2fb80570b8644a42788103010238dc01493110d1e1a24296806307f908e61c7843313ce2fc460f8e4900c604d42cd93d10eb61f6c54241b381ee2872040c0570206037431785f7225210bc3d384f112ce) (ReplayFast.packedGroup 6 0x204c08187bd08c22ff409f8b6f01f204041ad800f1c6e2c4219ac7b30cb9040e08180e90b35040e02b801f09ee03a403e9175007600cc08184150f822bec99d8239820601f402b800f167635e412187e51d76439a0e7ccef23961972074c03b003e204c03e8b50807700ec074868900fa040c00f84f7102600dc11c90270de64e8c0ab859f257a169c12281ce81d300ec3d38239020600dc01d902714be007c409807d09ee040c01b803b04721bcc81380e9048a015ca4d81570b3e279c5f885a508b617d4098810b066a29fc6bc852702f62fc45428a7d25ce0ad4339896d0ed21d9c667452782ae056c3e893a309ee47343a993d90eb62632074c03b003e1edc074449b83ce31ba122c0ad1fe908e603e89f50077007c03e810309ee204c01b886b0cba21e411c87d30f92149c0d3803b00ae29d453f863f23c22f6c12280ad02aa45dca4d859f07aa10f44f385a700322fc460f849b0d963ebc0d1944f0ed918fe02b807d003e040c27b8813006e21ac01d82390a4e29d43eb840722ee3d0c2a480fd0ac2003ca4d863f13ce2a145f88e168473007c03e8103006e08e4435c4f702b6055c34c8bb28a4f007c27b810300fa015c244803b006e03fc72b800d1e8500ee00f881300fa2d4a00fca830a4e00ec00f91cb027e1ff43ff8b2c8b2f03b40bf83468a4f00ec435868900ae165c00f807d14ee29d443981a714fe23443798397150a29ec52f82b517da4f6c52485271461234602b8a7f00fa069c53a868910022a1453d8c7113ce207c40d949b15c61beca538a3090e700ec00f886b0d12040c3db86ff1b3d21ae02b801f10d621c653b8a7f14ea136c53e8a5f056a3fe2435c0570b2e007c01d810300fa204495f87b70d1e00dc1cb93a322fa054453a8a7709b61c2437581d510d629ec5428a7d14be16f415a892b0d42285c4968303061a4db40f3886da95a3842435c27b15c62c2440f4867832e07b200fc03b00fa007c43587fd0ffe21bc433846127c61d62435c03b00fa219c3de846116de4d7c59685a5100a0404a5448679ede007e01d88670ffa1ffc400886b0f7a394458090b11666007a435c59700fa00ec0818be9006d219e03e803b0de71e9c43e459780fa27d401d443b831e07ca21bc67508570c4c21d4277918622fc453843701463e6201dc03b150508e6408903083f31a4c4ef403b80ae10ac11c803b03f22a0453b8a7509b61bcc53f8a850cf629ec52f85bd04ee0ad43ad8bcf24e633c49b683d9038e1b2a0fcca7700ae10ac11c803b066a1f5c199810300fa29fc53d8a85150219ec2de8597061a2b8c932936d21920afca538e57006e1e2c3fe880308a607e22cbc81f179e279c1568bbf17e220fc41d8ff70b2d1f5e53f849b94f62a145408a7d23d62fcc671435581f237ba11cc0570856040c03e881106aa445c53b87ad10fa0eac53a8a850936279c11c86ff0d0e31c453d449b9022207c40d86f52272200c9af86eb03ce4db21aaca77102201f43d6887d075210ac08183350936491408187ad102201f443e83a9006e0d5454081030f5a204403e887d07521bd401b839714f629f449591eb0dfa285c4fe8a31002e25cc20684cd087a0f6482643558dea204403e87ad10fa0e5c02b921d12560d54514935f002e103426691750879126e2158a81066a206c4f38bbf13ca2c145f8881100fa1eb443e8397066629ec54285bd23d620fc67c883b14fa046c3b1913d2436075498692ee83f320240fc85a48867098c121442b8866015c24d842b166d07e608081f889372a0453b843308560cd453f849b0cf6136c40f89e525a20ff2302d41525a2222c69a87fd10062d4c439887489374b44571443b855a486221bc8cb113e028c838442f92da32ca1d9c06320790d5634981e716f1040e03e8057020601343e18b5e84ef2a1415a918314ed040e54182770f7e0d5403e8a770cba51fc5a5810314fe18144f28b0513ce2fc403e843b086e09dc3df835514ee13dc32e8397066a2d2c08181a7051a204c0188a5f150a4b9c3ad83b30fda126c64380970156499467241038d1e040c3eb934084ef10dc21d807d04ee069c53f859b085e10ec03e8277034e1ed402b8355086e29dc32e828d072e29d453f8a5f13ce2fc414b859b150a4b9c3ad87ed056a4f6c53d8a310b7a513c0e386cb085a08622cdca7f0c0a015c6cc427780fa0d5421d8a770f6a197414b8035102613dc018827722ee103c5d9443780fa10da24dc03123be003a21bcd89086d10ee1aa83a70f6a197453b43559506126c02b843b00fa0d540d3859b14ea136c53f8a8514f6297c21789e7177e1dfc82687e38ede1a2486c442f8d36206c40f86fb085e2b8a3cbc017273510be217881e8eff457c540459b89360d5421d833514fe2a149dc84db1036279c2cd85bd14fa297c15a86a08de708e453f860599c629f22cdca67157219cc46843558936015c21d803500fa27341d383350f6a00ec43e87fd0ffe166c30286f30d86331c24783548de731043c180f92295181601a91ab0b3a03e46638b1c8b37166c2e1d3b914fd166e4e68a811036279c5f88a7b1d9a2a122cbc7632435163e5bb81c50051126e02b843b0a6201f440891bb1b361f0c14b828d227a163c11c849b157e2a545378ad715922b74a2484db0cea16f48c4458fa3760a5c34789288937207ca4d830d212a)))))) (q (q (q (q (ReplayFast.packedGroup 6 0x287c51b8a669537336426c84ff0d7e3aac3808a9a959f32e46464abf8d0e2afa3e8c6870e0e50243e88c411bc600a23e8c7070d0e203400782c310521f4455fcc91027d1f4644d88950e0e1a1c406800f1b860b0c40484ff0e0217ac535888f1d56017c02a84d910fe1f4472d8177026a0e0454dca75150e2a1487d8e7e8fa31a1c406800f1b860b0c40484ff14d6017c02a8829006207b43e84a3794c6298470c8a708fa3226c40688950e0217ac4478eab10fe1a1c38386eb0f923bcc36183d9083628dc4ed82e5026a058c53a864d0fa22672535c687001e13ec84e435f87020d7a51fc2c301de4e3a51bc80d105a226c53d4a1d8c4a19924fad14d14bd27867d9917306c5277e2ef8fbe93ab27f44c58e710b5a138c2c38585139b20ec41f84750222486a4d1c9d50bee306c04b89a3289e169c6db806321d22f9c4e649a3934627f24eac55509de275403185290b4e0ffa4eace7f1416248c54289cd84f6292416c837114bd268e49790e8931b490c8df836292e3169c859496b858a359a4afc721112a34da4adcfb7156d1c063808ab5158216a454b49378c464a1a3b5cfe50d021daa495cfa305621dac341c68312d92486858926092230f34468cf2908cd21ce0ae863c90c72a6461085108fcb279c504886315be4dec40f47d788120fa421e464389a61f943d787d6898f201440383d687cb0f9401b8405098d18f631e801f0c85006e00f801a90d7137426d8a9a816f00340dc90c918ea00dc05b840b22d91f9620684c7898e10f23ebc4910fd91f464b992c68f87002c05b47c1935243940d486f117e219d46d18cd322260b3c1bc896d11860f042e4476d8d0e358a379c84d091a19ba259c4b3097e19b232ed4292131194e38c856b23d918fe1548289051a0d82319c62f0d860a3c21487e88c5f4e94361461f901a332a302cca50f92214a1ffce7f18c2513a19ac899214101ee3438e2a80af0c6440f401f80ae007c30f833500f50b7e53e8a17056a073a0d3c9c3060501ee03d82df003e187c08087a710ea3d743fe83ff034e125c979911b28b5132e26b866a87ff1e9c00f861f07fd125e3ba8c950fd50ffe1a78c3c86ab072436241019022367206ec7051f5d01ee541807b003e187c16f911105be0ffc00f861f01ba308c435803681bb2a0453b807b01ba0ffc16f8057003e187c0d381010ffe00dc3fe8a7f14be29d426d82b513b2279c1aa9265071f05bc6414355803e187c9b0882114fa1bec51884d71ca61744979824d838a2dda080c87914ea136c1cb8a7f006e297c33d8151056a25b449681011672320c50b41019906499206ec2df0c0901ee16f83ff003e187c317807b09ee308c31f8b4a80f72a0406e83ff05be194c302801f14fe29dc2678b4f0f6619ec3ff807b0202009c3198a7d26c20c3498d8ae28203007c30f835480f72d3c3ff805714ea136c3d9801f099e187c317824d12de22e41568a490cba003c59d81010fca17349e4863300f629f413ed26526c109363d98b4f003e133c30f824d04fa2cec57192f326c218cc53e427d969e1ffc02b8a75003e187c1268b3b02021f942d385cd168a4f22126c7b3003e18bc265800e81bb0ffc1c7805705be194c24b8605003e187c31789e713da27944dc8b05099e2d3c3d987ff10f60e5c53f8a7514ee19ec26d896d055a292432e824d14fa18cc06e94b6849b015c53a84db0cf625b41568a4913520ccc00f857b0dee1d745be824d03460c3493290cd0b9a4c7a06ec7ff003e187c0e0863301ba4bcca4f8c40849b136c33d896d137e26a437b875d24122df48d083dd1ff624444af88cf2002029439f8309049a09f232ec4cb003d194e31780368c7f00dc5ba84b927ea2ecc2d286358aba3e82319c78501ba09a43f7438f85be0e3c5424355a5e616741aa859e8c5f007c30f83a901fe52cc8a587ff0b9a167a302c01f0c3e2f221c7c605071e0ffc00f8c03006d181600f861f071e21e42e7815726862d64a1d43ff803e187c16f852707fe069c3da887b051a379a2cdcc2305362d2a293c8110f8621d21ffc2df003e187c823438f8ffe007c30f85cf19610b7e449801e83671a1c95e40dd8ffa370203ec67514f9007e02b801f10fe01f406e804d1016417c3db82df10e9037606e801f27e601f48fb89f481bb007c9f9807d071e27d203ec01f10fe01f43178813169621e414d886b22b101f600f887f00ae01f4026935d01ba00dc31a93bc81bb21fc92787c3036501f600f93f3003e21fc02b83ff009a4d74405807d0e0e40e49de87ad0c6a4e5c43b8c27051a03721ffc057003e21fc03e92d107fe362459b81a715c6166c3028d350f6a194a1ffc01f25a2015c43f807d0bee18cc31a80370f6a0ffc59b852716821ff48e28ae30b3729dc6848a7514fe29f426d936107fa2792293cb3710fe0e5c14685270f023ce2293cae314ee09ec6848a7522e229fa1ffc01f0c6618d401b87b50bee09ec02b887f1022493c14b913d14ea29dc5418a8114fa136c571867507fa27941ff882107f61bd42f7407d803e21fc5a1401f80fa007c02b8335a77a013211cd3cd28a1073e53b8a81167219d47e04103922e14ea00fc01f150503a607f8f4280771e143f6401f80fa007c01d81cf0076040c7f1801f020603a401d8335102613dc03e8d252056117411c413f8d0e3b52081c03b003e) (q (ReplayFast.packedGroup 6 0xc5c0ef8f06894f311c3ce84a70db931ee3fc87f50df6347c42d93da98eb159463d4c6f8ede35ba636c7050d0e1bba630c2610431310e7858c3f9ab6193261ec4d723612e76829860d1739308e38f94b1101a087a601c5711805308632989ce98071c7c63d4c01a1da177c1398b0a89a313447334bfd8bbe14a25f6c78116292f9e272868112d9187e192861e8fcf15142a586310c5a3e8401b8ca11bf110ee295848f1b6d087e2b78017276e315c19487ff276200cc01890d30fce425421d821e979f15642078546979304cc2f94bb39606022c7b640b78ac2005c19180ad015602dc0074b9f953216f45704543902a150c0ae8f7297133cfc42e4b55901a1a1c6488ed6969b006422148a991523d04056929c968b1fe418f82d89687282c4324b3b90024e8259bd0d300663a8c599c6650cda04b40b94b09901e20342b8871909ae226ca3b9481006a42e494d84bd08812776919852893b711243ca8738925742c409986951255272685881330d2a1b24495c48f07922d54014476b89e60fbc29690b10d9101d637e8821169a439201fcbf1177e137481d883b0a1a097408d847d117e22ac01088df12a2272401f807505a224ac3b5896c807f000c01f910292572efc286847d181224ac44f49bd8ace23523e8c41114f6276c3e885f7277a2a1a3e8c9db150e1f444478d2d14ed1f4659b89db1686065c383880d150e007c44787ad01421f4453c904f0c9625f42618bf10fd21d6c70547d193362fc44ce897f106e3a746af83fb107636844de801f0fa1276e41b861f064a065c42b8b3b161227744ed8a7c93bb1b342fb86031ec5276e42b861f13b62c241928837167615ac85c8327061a2d0c383880d168a20fc6d1836b1712282c4978a810d1e1e9437581d513ba28dc18449dd8ad62fac30f90b9064a10440cb8707101a277415f8009010613d4599852b0a5241dc2478b91804617c24eec2bf1f3e1bac5cf8409147a0bcc04589dd15012e26430885d1cfe2a041cb8791057e1a3c6948b6d9cd2370c0074b4593fa28044bf899f142e29dc8398b911d39276e584861f064a20dc42b8b3b0ad62fac85c8327061a1044383880d09de349c6ab840f174a426c26687d30bde05749ca8c270c8253944ed4b33a52e34ea4edcb3313b6297a599cb43032e1c1c406883b27fe1d6c6d0868f0f4a2d141e6875093b7215c51b89f717e2281461782b510ae28dc53b85551d8d187e4ed8edd0822187c53d8b6d14ed187e30f8a7713b7157c4ed461f9cb6187a4eecda10f4a3a3495d8e8a8c3f1c1c40684111dba187c417887f13ba14c41658a7b150e31f45998a7912fe400c5058e7e96db180c5434b3389c62a1450b8b331a092da688e8a86969f13c45b44b43901a10445a183250c3e29ec54285bd274e29d25a1c5a7169e2a142d38b4316da2c242d68b88973f1ba43e9844097131c1c4068a7909e214a42928b890106003c5b1c69116c52e2627882c125f92df65058b75925e0c225b6c56b16852d8e1e38c9296bb2a145adc5ad14f12d3e44a9258968710445848b431676495c53a85a914f12d0e2d3801f111e42343804b0196022cec2af903896772c042088cd916122cec5428a8708221c040cb8707101a29f453a8a790bfa13742078da1150219d48f58d430f3627f44fb87990152281471388ce96771c1c2088cd9032e2c04887898709ee400c59d8b45168627f4a004b439686297a5a2c80d0d1e39b484e800e968724bc51b8a1714620ad418a8829060a075404b8b88967747d45844b0196022cde72d8a1696032c048018197165a104466c8eab059602e45848a85150e29dc53c8c7d166725fc50589d4965b0afc44a90a70706213c58193cd024e2d8a580c411032e1c1c406944b1cb62c0458ec61f061a29ec50b8a3714be2a1c53b82df056a36841fd8d109603104472d8b011613104453d4b0199b228dc53b8a870c0629ac6174af98c1a3b0a55fcc21003e21aa54dca9b14bd01f603e8a80839f285c0e78a7c95630d9c1b0815720512ab61cb8361146d2a6e53b84db05bd21ae54d886b151128de4b48a5e86133aa49e58308937b39f457047d1955a2ad43ae8ab086bf183453b41978e0e20343e881c11de6065c09f87c9105a15c44068197027e1eb438387d121921a1c00681c11de61f24696882d0f021dbc3c8878311a22ddc3ad832705824f343638cd914f60d7c66c8a87137a023c51b85f70b423ab251bca6b0fb126f64ba8a75287e28245f891e515090d7e2908a8705e625d4a1f836b1379065e1fd835f1136065a1afc6870e0e1f440e086c7101a106c41641978fa2070477987830f021d6c38390c9064e0c343438b770582203464e887f111e20ac3e4913d03aa065c76093cd06be022c543852905e625d47a6836b1cfe26f65048bf1107a2a121afc687101a49145438a7b146e26f40788eab06be0e5c4308a6b941625fc63e4a3794ea28dc4b48ea9125a24bc5f88a0b23ca4bfc73f47d1901a1c1c53587d0953721ac6f44a6b87d210245e08abe947f2a142d98a74905325a475447d18d0e1c1c406800f058620a43e8882d157e15ac2b8841b1db220343838687001e0b0c41487d1157e0fec417830d105a29aca0490b70052106c2068421296a322c36182e50eb62b3c01b81ed253603bc4948791153628fc04b815b1b162a1c9788a0b125e) (ReplayFast.packedGroup 6 0x1fac72686610ad602542108ed9003e02bc6d0929d0f623e7c75980c29e5b225409980270bc6179c2458167164e33ec1c64c9f912a1c4c3c08c9f1e5a1ff4417884d109e04cc1358029091e122c6dc820d02cd3cb63c08713112a470a677ccef10993ca65308a89266e332264fc7810e2622543f98c9f0f021c4c44a87f30ffa20b4426884f26a204cc014842904de36e264fcc9f1f8518ce14c828b0fd518be31786330d8938fe2af870d081e225c25f8e3e9e4b1c5485b4f0f87de1b2266bc5df19ad3c36191941c9e0734a427d4d51810a354277dd0b50b093bd634381c701ba2fe4424941c9db32134781884e8c6718cc13482a89daf0aa43f6478d909e21443c6821280ff01fc0074b998c522e62708c4bf0c7922464058891105937ce19392749a1b1a243b78ef498b71c3c6f94b998c5600da0ced1bd1bf206749724b5b86524462081c10311fd28f62b593aa858f1a2464289971e120b1c1f7800e8dc300340048a3d0dc21b1255bc4fb00f521167be883a8f532b3456a8a45061e1ea2068c77101a22a123d4c2ad1a66316c59a4431857e0d9a068c0d10f4e2a1a068c7a70f4a1dc471b876f0e861eac3d48037108a05440af81570f9a1f243e387450f221d6c1cb8a7f075a39841b381f3100e200415f82c70b4a49b400780d1105e471c42f8c631416169c609813520ba1c047528a7d010e1bdc9a940d190022adc4168427065615d42b780d10bd604d2213c219084e10c42634ab7a38e0cb41978c630432169c067813493630ad4686484582a2057c3e487c70f221d6c858934320ba0dac1cb89b1156e2d6c422495b93fa27dc4978a0510ca2f42422c39719b22114380895a96b70e041d64ab795c22ad45608acb15a617f4432867314122adc4b682b5055a29c41c08a5a956f138c26e8aa71a6e2a5a4d8d31d06d60e5c1d68381136220f44fe89f71826281442f8acd15be2b5437b939293634c745708ab515ba2b045658ad30bfa2b8c37b8d8692b744745668a5d15aa2adc54c8673055a3502422ccd9072e0ebc7558a7b150a2d6c88e88451c222b3452e8ad513fa19cc156895a90571d4c25c875689931ee45cc41cd9056203c15f8035047a37e41b0829b1f4226c417982ef1daa321440484c9039a386434a8555004e3a9c80184649dab200c27c84f71da71d4c3ac848708c9132601a82bf190a20242a581cd1c321a54264802708ca3a9a4d8c2bf1bf2203c028808f09de39a4642800e90570afc41582ed05de45e41b0836702ae26c401b482b901e0afc7699179047e0bcc27d88090d2a003c027805106c620ac01b815f1e6920ae4078033076218dc8b7882b0a913b4e407836106ce3aa40ab8fa1006e18dc3de916f105615242a38803096a1d624d8c80f00a2048c04781050aaa18b44d844fb89f613e40074db18a6e14ec2fc8db09d9b200c86582e70a523b16247852a964f400c2f58895164d3ab64a48a05200d3aa61b3836102ae0ec2593ca752006169c2f582391d5201f462b897994ee29245938a1680fb29d47568a7b149229e450b82ad09ba3bec4b7897911722f34691836b109e1dc43c0807c9d7726a45df94709d6318e401b4ea98bee400c2f58ea9101621d443c829b07522d4401b4ea99d522a1a756c80f1fc13aa68018a791cfb17f453d4e77910617f46a242e1855a0b82733ca33151e2a4433986f90d5d399687c91b69cc308fca3d439f8f3e0e7c42f4e578b5a3df47054e538cfa3c3a728c8930ffe46b2725c4f509e6003c4018e4987ea438a630c1b718c24cca721c4090f770f9c21c41eb806e07ac11d87bb053938fe9718543244938ee8ed929097ff1b1436181c917fd38ae0458e238bc214a270cc2710399385e8318f729c232aa465f8aa69c0f20041764def83ce06826f4c40f0a9d289e56f8a27156629bc552860d09c6381a6f3c9e713ca2fc4502883b24162a9a6f2ccaf1c15378e07985a29b5f36bc10c4dc98aea40d26e1ca950b662aca6d1c68f1f192c7642b8a37055a0b2c7558a7d1b4629dc53a8b1d138629fc3399170963b215c4358707101a2c726d1c857150a336438083fe9b3f1a3c7454d9d8c6e18e42078081006d142e285925c9b330ad45314d8d811600a26c5ca7f1af31bec5184d678f5a3d026b1c8930c4a21ea6adcbad1cfd2f865f08a1e987b15cc00b8c3c9a9f4d8453f4d438f02313a6a0c4dd230134ee09985f09263018c81b8a74816f101c05b46dd9b2624c436e4d35950e34ae00f8a789a4f0c8c00b871d038e529c864939b19160b0c1f4800e8e5f1cbc2c24d25900220c2688c85d050e2182678c97313fa40ea677c48f1f85179642885e51515339e9be88fc99cb472c43b84bf10f114666e6851924a1333e2488524999700cc0838f788473225411c4cb38a4a14a424886ec84730e0c4288cb30472007c2ea80de99670e0c427885109262cb415f800919622a2c0148fb100a247ea658c023026241da11cc383109e21442498b2d057e41ec1338dcd005208e4098819120ed2e9e15f838324964342596c2bf0706213c4288ba317f21e3409393cd03821afa4c2c32514620c344c28383165a22545d3498598fa261449a8a1714ee028452f82b5143e2ce41838a87072e077c405888910ee1eb453f459b8c4a166a64dc6fd28c532563b28377107932462e287631075321ea6f850c8dbb))) (q (q (ReplayFast.packedGroup 6 0x27f449781a71491270e4d6801f01be292451b8a7513862a6a27fc4ff001600cca5049ad8c3e0132161c80505820b0a4c2c80d2179149e2098e6289133bf461585270911244e1b38df90485235e14b81f0916f18945a548b59136407a44ac6370f662d2a3dfca75196a285a3c4ca75142e29245e18a788db31ef43df80368cd303c41b4464989f20034005880f0abe101c2a2854b02ba1922319c9c3149110762fe8dfe85bf079c5cd42c385864a9464942c9950a29d453d8cd908390a2e224923c841f19a4a304103955e137454840cd966a28c2030c71f00c102be65285df290a2ff204aca7709c629e203ec03300621f12030c07d112a018492c86d9012a2c0c44a806110a204ac6d69259214e1dc464f87ff031a09ec4068d09101628dc40780ae80fb0254581889500c221440958dad24b2429c3b88c9f04f601f4405880d101e28dc6848091015f01cc43588fd14162a1c6a582c881231ffc0c6407d912a4da460e8895193e018485380951606214492c809102061dc43c38125019a1364057807c839f3acc7cf40af815e168c2cf84b708ce1a446da4091819a22544168061214e02543b8855b0ace21ac0488621009a18746408195a53a31e401b40cd812a225403090a702061dc4416882f061a307464f81950ab628dc0664195912a01844288103183a20b492c836b0abe15ac67e4103912a20bc1868c1d00c24964853809516062144095836b0ee206548948102832b065482e8b5e832b2e646408dba8207215c6e28abf112a339413d8c9f124625143d68d090ff623fc5e6891714ea03341cb8a1716a6348c2fb8d051499033616f8a5e80c302543c48771193e225464b8dcd019a1f34030880b1b8a21dc43a8945051a18f41548b2719c9018604a8b0302621e246e68b23193e1dc464b90b11a5e01845938103032a307445b4103964e28dc4358c9f100220340618d0904f623f450582c9150d018664f80950ee21e2464b8b231a5e3aac6e680cd160604c4858875b112a01840818195100218ca081ceab10d6169c081828b105a073c107428b8516342443588d7116a297246bcd0910d625b44da88b514a6295c5168a550df2364a45ac8b5151e209c63548b591ae26b445a92411ccd22d647f88b511ae26b465b89851a66244a4c2c57714210a2e5548a4d151228d454f8aa126ae2a8a0e7c8010c7d040e155863f04f5018664f80950ee21e245918d2f1b9a21ac06687cd160604c409385a7112a2034770903916020aa4146828b051232e42f7908b0ce2200c40286911f3a0fec0308d0f012e09ec08181ce8f533d1c52941cf949a2a2450d8f2f104d033604a87891b9a2c8c64f8771192e225406681950f52307459381cf00fb01f445bca49163a2a1a0e7c0950ee21e246e68c9f192e1ea459380cd032a2254417827b183a0c3442b8dc5116e2afc49189450f5a34244b6897d18fa17dc77e8397039d251643b815f10e9248e01b863d0f6a2d7a45bce4f16a11ea60668195112a1b66416882f0aee0caa280c15f10ed065644a882d105e0c3404a87891b9a2c8c64f8771192e42c42d38b030f0e08e467d8c650a02215c6e28ce5157e06542348805100e0b04161800f0db22d8ca6b46d99a120aac3fd88ff126a22d448b8a7b14ee33149638db107b20fec2634501960234242af85008bc729d426e8a788a033aac4358195055623fc48b8c7c832b4f3465881950a01033604a8b0302621e246e68b23193e1dc464b90b11002202c4078eab0c6602543c48dcd1646203c64f8771192e202c4068801160604c409390b10eb6178c4358eab193e342444a80cc8c6737cc4c282ee8bc7203c435880b1d562034400820f06c60d9c1cb82210bc61ea452e45e3901a342440582c91416282447e89bf055a295c36c873a8593202c4078eab101a4dda107cd0904f623f45058a3726f105d61ce9380819b2c9c62b8a87018609ec47e88ff1416245c9c69427073a4e04a1240c3864a0bba04ac895109a213c09980950186202c406880f019a2dfc247802924860994137826b146e1fcc3f58e4d0f22083c579851d0bbe148c75590830c6620d43ab830d22d210b43e28865043200c4505832b02ea24bc842809721d1083e247807309ae17b2066c0c3101a202c4008095112a213442781330592009c5ac93510bc6179c24587e9051e248c11c8167064a20d4543820f1dd605e401980cd0f8a474c178420f9016203c40688010ffe29fc11c8895109a17642f18eab146e1e444328a0b0bce21ac64f820f1b3222dc54f420f92fe25cc1928239109a179c2ec886b0bc63aac5ac884f0266169c29c8537012e0fec776820f00c633e453a420f851e0bc48e981b9041e1f1400780d51995248e44a813302ce2c9c1c642c981862254426884f02660dac0148fc5248609ac3f984d70591198613d8ce714fd18ce31981f30f8a00346b842c9912a1fac3c8827b101628dc40787ff059217b4755856b106a14ac186916900c62194505892305b22922164c80d1016225457980ae8187025444a884d109e04cc417882d1e5a0c340148fc5248609ac3f987eb1c9a19843c8855f0aee15ac2108ed9003e02bc6d087b10dde030c164880926be251419542c983320b22061c1d5003e13fc0618a370bee2a1c5be8864812b2254426884f02661ff4401882d1e5a00a47e2826b0fe6) (ReplayFast.packedGroup 6 0x4f1a79fc4f11e7715ac292414989e23bc473f8861200a0e5c0a4845b0ee6174c2d188d327ed3ce61868327288e285a79ad3eb17e93cb64018d308ed720143b5927e9e1f3cb41c4cdcd07123c3a796cc651e5a2fe4045838b0a5a1b041f78c789e5b3cd47968ccb0d920bac4294ccb8d1a332a79acc650a5a3cb61fb82569e1f17a46e68bf903923cb417988051e1e49fa796cdcd039217a45fc85230d9248ac6654efd8b5a4422776c69310113bae5cc8f45006d3b6688f915317693ace09783649d63099c1b24e958b72230a73bc29b27c1399e27190da912315c438f88909c9b220c4fe8a0b1c4e230239ac5ad09c6395c39a918092e326a45f886ad10760f644b8460f9136159c41a409f89c6183c04f85389c8316cc01f424590260cec27a8245006d053e191814e8f77101c3dd44d5804a13542478fa89c7f02348ae4e2d855a06bc0ee896d09b2129a4c2c2fd12d904ee2fc85ad13ce27944f78bf118aa267c41f825d02750cee31b8eb0827725242718539130a19344b685870276011445f833b2555347e3b28dff20aa3e6c6744af1a3b64282492c5b91c5921662718af089631be415681af05ae249448f89b9160a347c42c8b348913223c4068489096239aa70bc8931c2b36f45cc88749be7133401b46238c46189c01b4db5910239026d8c881103e2ee48444dafa53a309c2f74c8f991e19926cfd00309e23d0a341c2b70d0502ae40a8aed25c6151405680ab1c2d2bb640a880315da13ea6bac617221935c65cc887a862f0ad418b89ac9a8f1c2426687e882ab351c0aa80089a8f50e40aa81048f3b195420c852482d7311c3ce902c827b04f40b54d398e0a006a699c81b17e6441a697c313055a404a68ac6a51fd533e667c850d18123f6a687ce6d1cf133f62b3903499f715bc88f4cf1831e072a673c70d09ee225a5c5c71317152e863298ba099971a2c73c492192b624848524cc590fe34b24d1c555101e01842df8be50c66268a65ac2ad104d32c62b788328da71fdc3698306993f06a461d8fa299031c8c6dd4c79a4fe0bca635c3e31c2a1312632ce95038203d25e7c627015a2f3a62ec5c700de283a62dc81f13ce2fc42e2929f14a5315e4aa9125162530fe304813d0c9900fe5df803f206d30ee3fa87f90a1130be6c4870b1732135c6dd4c238d221a4c0274c1d8aa647025fec0f51011275630189d48fcf13dc3f347d990ae1f625b1ccdb1845276e0068b628dbb1bec36e43398cf6276a147c28f06712f2e07d8d4697871044a3c4bb589f634e25d3d35f27312c063d28d9e866b177c19a465d8cba492257dc61f160113f627e8afa80e7007c03944f589de463a084c7b71a2903d62798108801f03d400740ef81de003a07dc0fb001d01e603c800e80bb0174007405f80be003a02ac055001d042627a800e80a30144007400b80160422082c00b020902ce00580b28013002408240b1801202c25cfca3f14f12e6e04385e107ea14ba5c6c60f014a3c8a55acab5158217e45534b7da37e265a51ec71b1c9628f2090c12b024239825bac063206d2d4e61987be90835134420405b80b602ca593ca17062a28c2591c12b02520bca58ed2d715212bce5cf8ac29537432403f82ee9517136c30a4a55803e37e4730940494a7136c6ba881e859b16cc3fc8a0f206e0b346784a2d87d2506a49bc559126d020e0988dcd0baa020c1318ba68a0b1fd441d85050d59270e1368028935b1bf48d440bb93ca02ec5028d10930b045c08f864c920f025c89348fb8b5a39da253c2ad0ce60c3c37c88fa83bb1be40ef8907125a26d450481fb202607742538b8c92b721442f48a8a8fb7180c441896f177e25cc5028615133636546e88d11187d02ae0558f9e8fab30ec16b47d382be468a372c4f1240a149429492cf07e21bb20a7c089029d15d62b58c5c852b15d455d40df8e42037c2b3889b106a037c1948325052915d679d8ac2852b0a544de44ff839e4dca14ecdff19d217dc1fd9268839f037c2b5806881fb4a742f7406981be01a407e81ce852b45742e5949881fb1ec43d780fc839f01a4387880d105a408c3e981cf04161b9422041cf8e1e037c034880d105a1f4c72184f11c7e1f5494e8b5b130a1bbc0e784f1101213fc00792a9083e4a020e7c70f01be01a4406882d00c2007c3e98e43253a2d6c542879110fe261427885f702be05640e785a7052a4ca46a34295946e256ca2741cf89e24b3c292406981be408c18689850e1e20345ad84f100d2073c07e88970dd61ba40ea81e704121024007801f105a21fc0308a85052a10643f6875b1f9a363c71890e70fb628dc5ba89fc852b003c27891210a55073e20685ef0416069e266844081fb03f401b406981be1c3c406882d10fe408c186898516b613c4030801f006a07a4040928d00d220147cf81cf150a39bc1528295075a069c14e841f1b5d073e27889bd22ba172c5c792cc834f14ac0318b8f13c229f45408a490eba27d207ecf9f0d262014030801f0e1e20344168a8510fe261427880fd09fe17dc0af81cf1aaa504429285a707fe2a1a06fc01f01be01340d385750c3e018462d89ac8aeb0ca42ba9022935b33649ce8a3714f62ed45048c2f14ed225e71f8c28834f01344e184f7034e225c94686312539069e00f80df009a26b44e18a3704f61c3c406806103aa2f2c66c8a8516ae)) (q (ReplayFast.packedGroup 6 0x96c6dc8d0d118e241400381f5036a2d740bf8f49259d1a8e1b783710206307c6d4830d18410dbe5f88371110620fc8a1847f1c5e24e415794590e4e0dbc849839d1c390dbe5f8888306e22ec453c8bf11106450ca2c8371107e169c0818c1f055e13c41b78ba905b90dbe5f8888322860dc441f85a7020613c47d2872708fe38bc5d88939055e06a435188c71156245447a827f01c2167c2fb839d14ca504c025836e921b0c446ac436f9f060b2601580ec8207040c42b8bf1106e0b2c19982c914ea013460f8371055e226c7708dc9061a32b450b410397e20dc441b81030bc62e7c53c8a7510860dbc486868714f9040e53c810314ea137477f8671121b13742d98a7d17e20dc4421875b177e1c4c6b586c282072fc41b8883713662a445578b1d0206210c1b7c75d0ece1da449c8c1f06e20abc77f8fa30cee1a8c4ac827f06de24324d9c2af0ce6178c4b6494b8d1e26ca250c6a31f010eee1dd8f30878716e48b143bd877a16147618471078612841f1894b08053a261f48e889e7348143f08fb31f42306a796c3d922b53b368df8366849b48142eb824c974f4d7c5d384990b4537a640a8de88163355c5d2815d01613a8e7078f169d0f2fc48834e4f8d0a18f42ce4e098e06006a6f1c67905770aec45c495b9bc648e44ad4de3a93a21326d3d35f026604bc6f184631e2d045e2e580ff0c42329a060c117023603026cdc1ad0a5534d600686970965347e3b18d1e9a3709bc097802898ef4d7c9fb85a3292225021afc35f10b90fce34486c507e61b0a1afc35f14f1303683e803521052f2620f80d687e726841f983e9096527fe68083d90c9627fc7614bc3924e3c823bbc6891e361ddc8e986c321060fcc1f4803520fa12ca5b2c70d09de225a59bccd90fa12c7e7f9927e96130c9c7024a2f89e614a429280870efa3ffa493c06119b11f9e04487e68cc3077c18781af094e249a26ac1ad0a5112e615f8b6d047e2c7c73044b38ea61d5c25c846487f30d845588ea9052e1baa069c71f1136135c59b80d3004e12440b340d3966e2c2426a85710e3e226c41a84d70966352c33280d302de05c47518c03006e0f1c63b8c4107f112ce59b8b090ae21c7c44d84d5145e135c0308891206a3f3c60c804d0ffa20045e485f3004605c40b3866d0cc21dbc5b2929b09661f12330c02302ce0fe47e68661001a3a1c01a8e4f26064b72330c5f710d61914018890b25362a1c3c886609687009c2498166966f462c44d84d70ae21c7c41a84d51f92034c33684bb0bee19bc5848a2f112240d47e78c19009a3a04877880122d221ac322800d0062057c0ac8f0925361e443e2866117861dcc85d4661946e19845a14b0989aa15c438f889b106a135c60c87ff161214ac0678fc89613226c60c87ff0ffa1c7c69b8cfd09aa15c441a84d711220f9c1f88b091806033c06989bd251619b459b8b65806a00c43224b37a53612cc2328b650f8a1f34130875696133ee401a84bd2535135626b889b0e3e15c400c8c0308860f1c26a8b0907f233f469b8b369613226c38f857117162c249134bc389ae226c63b92dd0fe52d3e68d8b34967b0ab477149fb901a27ec89e4a55806a00c431e8d9a93f715ac95683f501ea063c64549f59cf20bba4f9c8050d261a4473c81f88b33200c27d86e90dd610542cc49c392de3154829455b8d221a4c73c44f98ab613e4407903f0a96189c4fd49b38f4a1d4a4d5c07f1e2d25064a08df90b3e168c25b8036928303fc59e41e5806a07949a541ff86ee07fc7d54819900e149236dc6fb13b233da35ccb8f13c10e5652486db15061a3434588030ffa14942958e5d00c606b40288633203a21fc1ca8db9100a1d6c858849317f200a4542826706ce27d21cac7fd0db62a0c345868d100614ac0d6901d10fe18cc02885250b4e39745248689100a068c35c8833065607146e68a85072a30d44898a5e8db71a1c53f868d0d16200c40c894114922b8c15686db0dea1bec51883f51eca14ac72e8063035a310450b89b30d951b6e40c894114920ab4571868714fe1a3434588030ffa19c41fa85250a56397403181ad142e1b6c0ea81df146226ac4d9c1a3038a0b6c6e691db183e4fcc4f38cba93571c7428586cb0926270a4a0cccb1e591b6e52482ad142e18cc36d8a770142250236dc6331db20fec4d986da8fcf1dac0e48f970a560bbc1f7927e8ed70bc43b582f4839b17e43018d3482d3138c217414980ee00046d340c3969e400a046c04d0ad629fc00f8a8709e2030c505892f136e023453b880f02d24e9c5938a3103be20a452f82bf10121c7c4198ecd0fce0fec36f8a8127560732061c061003e2a1c026814910fe4f1469694670c3a2f0a046c01f150e013453f892f12fe02348ae8a7b0c063cfca119205142e028474e8d0501864e9c19287250386430c7038a5f04d638248cf40c394622c9c0ef89f2811b26ac53f801f150e01341ec808d0b4e148c2e585d514f62a1466c860307ea0f9c53e927f029228245f8883f06d6030c1798a3103463032046ca7f009a13c49b78f43125e13c400f8a87142e02841f8856b07ce00a4294927f1cf229540de8a5f1e72511c8cf82ed218e2c9c0ea826b011a085a7a1c4f10116175c0c64a55857e13c400f83f121963d0c07c8a5506c53d0e15f90cb00523f4492d8233142e28c45938aad0142) (ReplayFast.packedGroup 6 0xfec4488a7b14ee23bc30f8a4891df17e470d48df86764ef246ec87910ea0ea43d9892291b3171474748bd917a005243dc8110eed1f4e2a983f51c9639723cec3890a5a0fdc1f78fc518f11dde4498e171b7a1ecc77547319c963d9232dc04117a518be00780288b2f279c9b0447f88fe141e8a381b901e911fe044914703864a2a1b8c3e70a490d563818f6b13f61f247a8433d8dfa2082188c76f12950b7678d87771bda4752164c26504250a7e1f3852a84a31a241aa41b58d1e3fa20a4c23706cd04569028e4e81db15943ff8c16812b00a48ed8c1480cb275c4f2404b88c646fa020c095150e01040768bf106e2128404a92c9107e307c16592771d5e001c032811480832fc41b884a1012a4b2441f8c1f03ea0104986833c80832fc425080952592450c1b8883f08fe010412d8939055e22ac14f88f512da06d41d08149009600042cb41b597e20dc441f80411272504c625817f0b02012a076c4a11505012e0208bf12286096c1b8883f08fe231c48a88c3120622ac47a8939055e06d4669827f009603b401581430cb5045619e82af00822fc41b8883f228611fc14f896d04b6191c60f82d90a0e05242e4406580822fc4440914304b60dc441f847f1272307c1578115073a0c7462582d9067a424c164850700c905260208bf12286096c1b8883f08fe18bc74a4145a87a1b2a020c09509424b2402040658b021722020cc1f055e0dc416e8da912722fc48a1883f08fe0474032869b00820514455909311ea237c128831f12da1cc41a08347028600f40a480ec84a32fc41b8883f228611fc60f82af05ba019434d811d028a424c0208095094224e41288ade85932fc48a18939055e09464b6839d0e62504a0a2cc1f06e236a41898bf109420abc49c8e1d012a0e7456f4041983e0abc1b882dd17e220fc08e91431b5224e42838041028a094470e83470286160407688f311ba0b220a2c0410a0e047423f88ab11be0b22032cc1f055e0dc416e8bf1107e04746d480650a0e01040a282c9862201da0a2cbf106e220fc8a1847f012a24e415788d911be23bc4558fa504a238745668347074216040764065983e0abc1b882dd17e220fc08e914308fe36a4250896d028a0c7c0328ac91fca4c9a0a2c2af17e2450ca2c8727183e0dc416e8da909420b2c0a28d191591052681d8076828b2fc41b8883f023a450c23f8939055e3e947d188ab118e23d446f8915029209fc2d98bf1220e0dc441f914312720abc283806b12da03b40a1941318960b240a2462f97e20dc441f85b9228611fc49c82af155618ba32dcf83282518be14f896c812b26cc00f8bf106e2196c3ad88430b4e18bc3ce809511262abc2a887cb14391e765f883710cb61d6c421801f106e2e7a317c2af0cb625b43178a7f0cf619cc540876f14f918be157865b0c5e25b433889b3183e1e743148b990fa626cc4498bf68fa7204484f87d30dfe28c408a8a7c8f3b26cc157865b17e20dc43ad884312ee2044812462f855e12844d98bf106e21d6c42189771126007c6e18aaf1ffa18bc408879d0c5621d2317cad10c5e2b5c4b6876f0ce62b223cec9b311261e743148c2a8f3b20444d98893094200dc84f8a41120a2b3c67591a30dd203d443d86598cb21e72482c4a1183e1bfc4828ac8955f224c45b49778b4e224c3d387ad0f661ed43e58b99006e19ac0b68c4112ed196e55787b30f5a196c4d9801f055e2acc73b8a7f163a27645ee8094956726cc5c391fd15652e1e55787ad0cb60abc4ec8a7e9567007c04a462f8c5e2aca58eca7f0bc62762557c65b1366224c1578333116e007c53c8a7709c627644b68a7f0cea20445fb8a7d10ea33940af8c272279196e4d98371055e2a0444987a7116e24e45578445003e252441b8a7914ee138c4b686710ea608841a0839710ee21ec6b887ff0bee18a414485852106196c2d38525173d2c5e3448b16954b0fd4725852c8c5f2a943178ad0955716041e0817f1ded26ce00f84a117e20dc441b89b315662aac4438b5d107d26ce250883727e626ca557c7550ea208843fe8d3d068126ce5f88371176229ea317c4e313b1158e0af8ce50c7912862b1912902050a7e12d92990941040e0818a870c5e0a7c49c8bf106e220dc448880b0e02210c6a6875b28b221fc62f87a710ee0e5c0af941304421d4c3aa8695096e00dc232848125410a7e14f862f803e158e0818a86853f0a7c53c436fa0c61f4a14fc10306de2a1c4488837053e15ac380429f86de0dc45f888430eb6353443f829f0ac61c4c3174563853e2fc46a6810306de2a1c40582af059619c42b1887f06562eaa2b1c56f0ac62afc4b6429f97e2353443f837110861d6c081836f150e202c60f82af0e3637ac14f830d142e2e1c69181a314ea1b142aa867111ab25b4351c4e314ed0dbe0818c1f17e20dc441b82af06de1c4c9ee883310fe0c348a1883f170e0b643ad85a70346018c36288030d0e14a4026889b0e010dbe8b4810382060dbc2b38c1f06e20abc44d88d514fa1c4c41a830d170e0b640d180630d4523561b7810319fa29fc60f8371055e19cc4b688d51462241618789ea91ab226c2b382cb0e42336c69b863314ee0b64271806311aa29e2351c5670e262e2c3fe87ff1c462dda1b7ca7b020624e45f88371106e0abc4418e2f228620fc3ad847f0b4e0dbc34d86a30346)))) (q (q (ReplayFast.packedGroup 6 0x8dc90247db87de1a2c006871b0d7a03fc0188d55057e1f6c3ea93d48fb74cc469c87da8fab003401884f1240a090c342852d1fce115c92191728e3703fc01884f100e640ac38d920527aa1a140af87d50a5a202c22b84630052090c0978fe6901740ac5be8bca8fab13c41f78b7d259d1c6e03980ff09e21c6c1f791bf16fa4eec7d9471b89e201cc81580ff0faa3ecc40282bf26621c6c3edc31b0d9209cc75847d589e2057c38987d48d7b03fc0af93d509e21f6c35e87d50036057c07f93d50fb653c435ec0ff02be4f540ad84f10d7a4eec1f7876f237e06fc78b47db81fe057c65393d509e2148c70487d580664cc4a63868b01d119863b28763117d16be2c68589078216bc46144a789e225021c9d1c90a7508ce4008c51038e31049e68b230cd5037e0308a8501be29ec44d80b90466037c405806119b201cc4078eab150e203453c8a7f16ba138c2538a750fb60e4c81b8a49043e018c193897f0af20dac41f85770e3e2804329c99f13fd129e039806116ba203453f889b01be202c66c880f150e1ffc2b788e114920ab43298b6314fa28c40d7830f0df2198425381dd04aa1f52470c89b0ade018406f807310021ffc86a8fd1011204cc29583f10be1183e53c8d0512fe29fc53d860f043d226e06f880b101e0184542823319b201cc7558a87101a285c53c889b14f616b453f860f1491226e165823301be202c0308cd900e62a1c0508a7914f6413c4bf8a0b13a920d627180a1209e25fc10f4721894e24b2307c2ad09c63b8c6af860f12fa19cc5f8894912ed19a6441899d15650e4e1c984e318b20ab4a2a860f0cfe19cc47088a71ba2344446743f38ede0fca307c88309c63bbc4b688fd074a25f44cd8a091abe2aca2b8ca4d09c6293a10fc98b13fa282c2c385851ce2273206fc21f14ea037c030880b150e203c53b8073043e2e7c2b88a491a062e2c50b45718ae2226c38f80d3064a20d210fc653043e034c25ec721064a183a10fcb8b101a29fc119937d0c66087c8ed85a710162a1c40080df1492285c30684e3055a436c47e8397146e262c69f8fb28467203c53b421f901e29dc5c5880d0ace1ffc294806301be138c5c78a7f149229f43198a17055a19cc05087fb055a202c5438801179a24d416c8305143e0dac1cb836314bd037e0398a7881231ffc8ed8ccf005101ce039821f0122202c493407380c2024440580730cd23362039c80f101a194c0394091901e2034039880b10021ffc3fe8091170e26f48ae856704664b3ca0880ff097a32cc139827104ce0d8406f8f5f00a24b6c0d040dfa2ba037c46b8093270912f6407880d00e602448ae8b8704664b3c2b389bd1c7e12f4334c0df01a512f609187ff1ebe38ec0df80508467024410fc80d043e336c4a6421f9716203c406807322ba2e1c3ff942f1f7200646014091901a203c048808d97fe0232048c061101a203c40580730ca612f452482ad0e4a08cc543821f150a18cc53e8a7b14fe29dc50b8bff0ce60284486945514be02443c89229130604dc505892f12fe23f418386018c02445225ec80f101a01cc25e92050466202c2ea8f2114be08dc2d38a8710021ff41a786690f2248a4558859106d62fa41cb911d150912f63ff880f101a01cc2b585290466202c40080611e42297c048922901fe4d6c4f04233901a12f440780730ca62f744058a870466169c6154233901e2034039856b0dca009c3ff85250a524b3c1f3941100a2432c11981bd175112f6407880d00e6194c5ee871f0ad61b944058a870ffe2f4c10f8bc314be12f461585a713c61492615d459185620ea25ec71f101e2034039856b101620043fe8035099a4c0c0f892dd1f6612f421c83e727ee08cc8c88092897b133420284bd27ee1fb4138809297a7203c40680730ca62f74a2c856b10162a1c5e98c2b93ee305e5028c099de22ffe53d81cd14ed2f4e40087ff107620f42d3836b289a2f4c2944bdd80c22a124f1ccc71c9d0246407880d00e620043ff87fd299a0d3c4f192df01f22504097809097a72e3c4a0449587e21252334c8010ffa1d5c3ac8e3701a219a49144bab8e2631045ff4ba9901620043fe8ea9269e37da5c5ccdb01a52e1e2e580729697433c2428d34963b476c6c691dc95db476c6b448cd919a0da40ac8e1095bf0ad452f4ad78e4610e2567c759096e3b4a4c3cf03260922a63488693234905560aa854a808f1584454840f130e42b4971404392720ad457f8e71073a287c7f7901309563b940178047008624544b68ddb0692093c7a94ab39a223654621414186820d240888140955f3fdc90d40bb910a02ea14fd27f100e15b4044829e9557414c17d9050953749fc54d4711881e1c445768afc81571c4420785610155290643b8b4b26820cea4fdc6372765275e26b87151f751b1e36386cb100a1a343458c4100fe0bca4e1c5531a6126ce7b481c51b9925de44185ad1c1620fc2c2858704ba11d40889092929b226c02685cb137a159c26b8d4b02523ea23e1c089225a11fc00b832302de49fc3e180da920b1a343458d9a92070ee44a6895d07c61d7422748f38e1232341468bf685ff315479180a3140a2a2c4308d1105fe3dda477c23f046e03ec07884590051237e0188ea88727302405189c286530e4c1948edc8727007c53c8a170e1e1a3c3db880d07261bac46f81d50dd2) (q (ReplayFast.packedGroup 6 0x368453c879128b223ea035c70d14f62ffc3668a871106140c2de80df15f629dc53e83ff09b6400c53c8b0f15f20fec6d0945927fe395c5248e6513fa01ac7d38ee68207040c2af80df296225e2081c7b714f6140c081900314f2157c3078a7d14fe19cc2df87bf89ba16f465a8a168f6f140c081900314f213742af860f14f62a1c44185bd015606d45a993008207157c3078a7b150e220c2818a5f020628243db87bf0bfa29e402681cf0d1e339a3dfce7f150d1ede53d855f150e140c0818a0911062ffc738455f8a06157c0268afb1491157e5248a7b150e29e42fe80df29621c9444185bd177a157c50b883514ed183e06f8e550e5229ec54388830a0616f450b8a4915f60134685886b17fe183c53b47298d3629ec54388830a0616f44bc87b714f213742fe8a170f7e01c44b78973055a3994502894713fa209c42e872912ed25e6165832994f616f45ff89788523037c1948290964704a40bc48eb860a23ac05f4b0f92fa25fc5df8a0b1a02143c1ee8b888ca7282c3298a0c956703ec1b14a5387be16c468049059412252450589730b6a143c0878586912f405c45f4867893a37f2390c2ad0e422cd23dbc71909ee00e434388968c7324148e040cf8ad6033a148c01f0d1e1edc37586e9081a1024769829110cd150644787070f5a2fac5298b5f112a18e42a08dae94a7223c5fb4a4f80620ea46aa48dd8d160f2436142c1858243fa379c78327c913ce3898f0889a301ac58744a78eea09420a9c0df11b9032e8d08fc6809713c42ea83db01f23ef402584a6812321242ef812f04e600a4379848d0cca054c248852509e6024494a866502a604bc014808901960e342688e1516e63a024ffc5e71b9a1754921922f12d5278e1fa8d6f100624124eac5e71b9a175411a8d34863b0c740d78bc71f25274e43f8ca527e527364018528829f005c1918d51029d069e20681a6937b169c52949b38e121eb4479929a93134bdc6b844b18ce606bc156830f05ae26242588c1f0ed207724cdc8832329194e4b9897f0ca5260e8ec885e930304041b7905e92a322b44e944c7898e46fa42ac035006218f21c5c13107160bba1c9c7f9170231541c940d782de467406b4315862a2cd22a1cf411aae2e9438487af0a851e1e5d98cd685171e1c42a4223844e088c14544af92ae233a010c02112a10f3e1fa843f088612bc87783cf23811f8606f82bf047e2ff234cc56f064e1f82227c699089d033e1fa8c211bae1c641e7852f1c96033a4bdcfe70c81257638e85e912b91f4e38e8f1f0fa625765fc89b2929b022c4a0cb0310a5238607a852c91370f9c26345198a3203d227ac63709e9062e277818a901f009c5c8480d838e402a405c2c11dd91f9e19192b28fc302243f3928901e91f6e8ce8f168ed700d4404913b16f10d2e1a589808e930224191920307891c6e34894d68a0f201c283469992ba2bda342c0890646071c3b540ad87ee02b2067c0cf003108461fa8493091608447b444ff804600ec1348b76890f022c665921500510f56401925501e90cde3998346865b1c547b442bd810e04d2107c15d194106ae2b6852e822f1a2c34694ac815b1e0c365407d83560ddc6e74073a19637e2034c11f0b9100961078ac4803713c400f803101fe045c2438025001a1c6c00d82bf1aaa057c65393d50b4a169c2ea837f07aa3364218880904c6037c703830d150a1af4541401b8e36009400680ff09e2006c2ea8685194e2e9c22b87d524860cda00dc71b004a0034243811701fe00c4278801f003601a42fb815f1aaa2014056807314122fc403e8ba70a4901f666c82bc80e7007c543807319b22a0477887d909fe01f2056c56b003501f60f6870717ad01a601880ff0e36006c03e8117090e009400684f1194e169434c85a707aa2a142b5801f19b24ffc4fb8a0517fe007c54380731de201a43838c9280fb13c49b3869924d1006e00f871b022e33642438025001a03fc01884f1113a0cb49b38ca727aa1a642d380ad1002205403e801b0e920d9c71882610fd51d2638d832d090e007c08b8cd901fe13c401893670d32329c2d380ad102a006c03e93d5113a09ac13987ea815b2f6c05690908e370094278897b08c61a543429205046e4c541398fe6865b007c08b848715064d2466c80ff026e0cb42fb92ff194e169c35eccaf27fd0cb65428a83269233645d68a87269233643ec8a811492207c4f38bf1118229ea064c0c9018a14aa105d21f1af903a606c80d704160cb2012c02501fe03a49ea8237194e007c8df8fb311be42c435e87fd0ea61e442ea836b022e33641cb85a716d22a1235ec0ff01d2329c2ea8117237e4f5400f86bd113a009411b88df04d642c427885a510121a3c3a4801b0fd51af607f80e9194e17549ea801f237e3ecc012823711be0dac08b8cd9072e169c54383af150a20fc4fb8a0517fe2182074c025237e13c40af815d0fc220343424025a37e03fc01984f101d2057c1b48bcb033e00940398808804b13c48df803301d2057c3f0868508ce009407f8bcb259e242c08b801f0a5a149498786bd06d6121c07f8c0701122a14a2c883d13fa304c6c246bd8ada454a243c0ff006613c438d86bd0fb646fc4058fb306d21ff490293d50d0a057440684671796121c0c88dc0901b03fc1b18fb308b63a4c6d380288fb71f6c3b78b1111a6) (ReplayFast.packedGroup 6 0x1a24637455f902244f2280c68f1022260221fc01901be1c644e7856b07ea0f3c21f832b09de101c95e8ccb1a61012e2ea804b1092234a258c99d13fa282c6ca864b107620fc50192e080af2b7402b8a28894b1fd433884a197e2252488244478ada278a21ed34528290e9e1d483a7006e1ecc3b8844716a212dc21e8754888f1dc43fe8753087b0d34427442d902622546de803706763d12211c40f26e90b6643f92628307171c2e28c1f177e144416d82d91a2a060c1bb902f1185107608b92b88397072c7b443ff855a3e621f9c71507ea159426b83950886071400c43958e2a0fd42b284d723b61cc45a64165910a32ec18f89e713de38f46da8bf11c66267c1bb879b0f320a440b24329810a045c5bb4315888e16c42c2430f93de267c4f28a05187d0a768028ef0853307147b441f98c9246fc06f8a3d190a0c3c8d79303075e00dc91482a5047a0c5439280df23fe49c410c87ed084610b45da852a819f07bc165801d01be20dc53d8a7514fe15ac894871f150e33640678a7709de07e4a58864913460a742d38b5d053232242948993190a2ed45c99367083238dc94241f98596007453a856b0e3e033c53b8a7f058e29f4277912914621be40fc429d8596007453a856b0e3e0b1c15684ef106e037c8948575061a2a1c66c8a7b065619244d191bf053a3214187839726060ebc763803717e208f441f836b062b4fe46fc897b28721522187c4ef0d7214a42958f39091e17c40938b3e853b0ab400e8a7505962a0414e93fe858f13bc1fa839518390a762778a8701be27dc5f88a051d8e37fc20e83970bee29e479c8992853313bc2d38b5d1912526429442918b821d8c8a840cf83de007453a856b225229fc5438a7b039a0a4452f883701be15d41868cd90e3e0b2c156829914620cac0678ecb200a03d416381f90df229f2067c531003a29d48948a870ad629fc5058a09125e26dc5f88a0714fa033c4f185a70eb6454214cc2ad039a037ca588a170142515414c8a0b125e25fc04e91270c02341214cc01d14ea037ca588a17039a311c688885d1d96389c4658a3d14fa0a645f88e2f13364c9a14cc0a1125a25f489386d51d390a46543883719b20ccc2508a091cfd09464da8a09053907e60f7883719b229fc543800714be28c400e8a75059609441488a7d09620ddc0fc429181be1c4c1634251946229fc0ef830f150e07bc41b8cd901be2a046c08d930bee2ffc4dd8549126a241a0fcc30f0ce638b20f7c1ef01a507c611f8dfb1b8e34d20f7c1dd0ace0b2c66d80ea83bb007453a41538d261a44a5681f8828708f48da41038ea6466c3f740eb81be22d200ec01d018f037c7ef404d83de07c446b82991a51012622290ce803b0134024801d01be223c41294730e3e34b400c80eb057e054c6de80c71216057c865837f10ee233426981670f4e090c248800d1d0210f2075c01d111e34b45ff94730092007c53c84dd14be03ac62f87a7111e037c6728501124503ae53b8a171502332433d8a7e818f037c4478dbd02a61c7c4918e11099a4a6a054c6330f1101ae44780df1b7a225419d9482809b01346e2801c809b0ca4a39801c80931c1c03580a9009201345ff801d003e29e426e888f0f5a285c14889b314ee2a0453e84890cea332452f406b832e01aa054c61f00d70124194804d8a820072024c01d111e3caa016c03d021e03aa00eca7b150e220c281806b009a29e42fe80a9005a00747388a7714fe3d3c53e401d805a29ec0358a870a06013453c85fd09ba220c2de8a5f018e27f44fb8a01140a251c4cf885d10c2344453e85850b0e29fc25281430ce62bdc47e88f1009203ac00e810d10ce193a063c02d14f6040c0358a870a06013453c84dd110640ec0ee8a8701be29f453f80c7161229220eec50300d6013453c8a7b150e220c81d836b005a16f49ff80a90bfa25e40ee8a4910c2401415f8397155a0d8c11b808f20ed017e0388e40805b02a453d810300d61c7c5438503009a29e42fe88830b7a00b43948a4900be077473f885d10c23bc415f8791072e52d43b7868904a2378474f823d055107762818a6a80bf140c38f8a87009a29e42fe80df134a017c3298a7680bf037c73f88611de2401415f8397296a34344cb83e905ca017c1b1402d8e3e2a1c281804d14f217f444185bd01be15dc0168a770ca60fca054ca7b020601ac38f8a870a06013453c85fd110602a434d81dd221e0c541f9c3f31de10c562fe84dd110628245f8894914fe292459e897683bb02a47098103065629ec0358729150e140c0268a790bfa220c06f81dd14be39fc51b8a7f056a282c50b8a31125e0c520eec5fd110616f419982bf03ba28245f891512076282c4b984dd120a143423e921a83bb3bc480284fb132d02a653e806b14fe29ec081806b03ba2a1c281804d14f217f426e88830b7a19cc1ff82cb142e28c410f88a112e6236428780a900de230a1ffc67314f601ac281804d14f21efc52441dd8e3e2a1c281804d14f2443c53f8a7d0ce6220c26e8a49018e40ec3bd89fc818f19cc1bb8a31055a0c3c0d7896d03b901ae386810314f62a1c44185030b7a037c035868715f6031c5ff8a7707fe136c638900321f625f453c885d1c1a2be2063c6870e1a037c78e840f1d822d5437787c90dc101ae386810314f62a1c28180df00d6031c2078ce70afa))) (q (q (ReplayFast.packedGroup 6 0x5441d48e371696433c241848109aa33643e884170ad61c7c21c44d58ace199a0cec0df057e39a464293051af6343c78b815b033a07e426a8237069a41da26ac4310eaa47cc86541f98db240a20cec74f0862432c24284830a59012e00f801b0762012c14984312196116c8eb404b81be13c4642801b003e0e5c98183b12052067465385a308c64fa4237868f0096159c075404b81be13c4642804b0036007c31e855503f1067600f8a8701be13c4642804b150a169c2e5920519b249bc9f4819d0d1e0dac858883f1d4e27dc2c88a0510c22ffc2aa8c1b1c1e07e60fc832b0ae907c66c781f088df03d42b784d4821b17f42719089141a24642c28587133e2e74326864b021a3b6c2378f5680ab1a5c02a42518df209423c4c9fd12fe414c53b477b9c1629ea128c97104a11d260f78a488e7b01840eec1dd15091cc600e8bdc8e5f0abc07388fd24591ca62928cfb0a591c965f18a868e3b37341b84713a17e3aa213ac2a704e91b56296879d07ee1b0412b46d38aa62772126c6972261010e7e382b30499000660782b50086000477246c989b243d443546bb99961aeca0346a58fea1a9463446b981124daa24dc69309351a06a6f83e08cd3256c4238c49046e37321d3c87716b22ca21c3c7a711161dc458d83a710ee490c1c387fd16b23a2a29dc6d30a7513264f389e517e22814460885c882b205434787b9082a132437481d50dea484a32fc3a321f9194e2e087631af918be3b283731c79183e44290c08a7b17a44ff44b39bf63a4c0ac81250011128e26b8559166511ce86583f70d92070417588e0889b03ec914437181ea0dc430742998e3a0a62210c4d7112626ca1aac0f506e2180219fc23d0d123782182c7eb0cbe1fb2126c4e712d9027682184b28133287c04e8099168d091e1568fee81c708f411b88ef006e1154071862e84571cec39e868108e6128c19f844c83ff1d9c45241f781ea2fec30041b38ce605ac62b414f8ada053c3a44183838e10746934165a812059a091c17f04550456191871d0f2d03a608d837a81ab0294182814b1efd02fe440881f13ca185462d8b1281532204156881f13ca2c145028fef13ce307c5f8896d03fe441c18383050152286c62d900d1f363dfa054c81f13de23b44f38c1f055a01c41708a0f017e07dc0c14055858a522a029c7ad0d0e1c0c408836f003e215c1cb805718524ac4374942b248a2afc0ea81e70812056c0a883a900a6201c02a8f5d01d202a472a801701a903a602b87030d0e2b9c0e38faf1a4e47c41ec841908360bcc1868849216229d433387010a1a25bc582830880a7204438186870dd210240d9881125621c0c34386e9285649140ad815100ae02a400b88111caa10240f387030d0e202402980d581aa03a4102841b191502a6408836f1b120ea400f80a880af1c0c3438c370ede19a432983f517821c0c3438355238215b42b592c3183a322c0d194f1186e1d6c3c08c410daa04544008811263a015c1268eab02460d8c0b282470841048e09381231549091e1238a271e021ae2126c7030d0e30dc3c0811510220d5496191c10ad64c74400866918821b5408583f51782194c0fa856d183a322c0d194f10eb60934a768aa50bee39bc0318b93048613f43ea816508422ab413d8207107a20ec8a18e7b06e6170452c8a4d142622f478080a111d5108652d8aa714522b84050890c80af1c0c3438c370f020454408880118823ba4334865307ea2f041aa91c10ada15ac9618c1d29e2322c3ad839700ae2a945c9840929ae10846d7846902be53b2210d3c101c61c4a02bd31d0b4e175c7558de700ae20ec103c9fd13ee24bc502886117a104563818687186e19a46208355238215ac1fa8bc10f023ba4329856d25863074a788c8b0eb6202484f820705561c941fd840d08121084488805b172603bc8df8115154a169c096853d0f5a4c7431d8a2702c23c0440f83971bcd14f60d1913d03aa080c3f8887f0a7a0e5c43f93490e520c0a29ec1610bee4d2429e93cb150a30d4524453d860e24cc48b853d14ed1ca6496893517e227c44208056840f19a438183f519161a1c61b813f18da1f2c1034725a53a491236ac12f21622a92334c7030d0e0d548e0856d0ad64b0c60e83f51916068c61b875b0f023ba4620876f0cd207040c8818f032624a436a87138e1a14b48588fb48e1b2e3c68d83668dc317dc755920529d91b568bf931d27ae50c40b246698e061a1c61b8c4106aa47042b6856b07ea3c2458f808b0a5a42c419882ee8a2f4a7489e43558a2e1ffc72583f529e21c0c645866919e244f43c88dd3134213bc07a880703461a1c61b875b0f021e946208355125233ac36a852f0aca15b47a6917f263a0594078836706d20dac1cb8a8513f21f920b2ca6f14e6291c5388a6d14c628540b28a668dab201c3ad85a723b642c40938f4d22fe4c741b38a731a8a29c235cc6b91d4a296461a8a6e8a2f1ffc72583f529e21c0c645866919e244f43438c370a2e0fd462087cb010e2d3235cc81f1c7a279c1b58bf106c22652334c3f501ea070464546538d1a3922327c7a50fd9183e07a85250a520fc49b8460181ea461a10cc01704322bac0f38037035a035a2dfc01b11a646fc9fb83691faa3a82025c95b0baa012c8df8c768b63304c18786688afb279c4a48bf10b5a382c397813a8aef) (ReplayFast.packedGroup 6 0x3d427880a301a203245ff805b09e229e402580f51d2637ec09280e109661364062879101be002443c8a870fb228244a48e3700921632004c04b00b603d46fd8e93024a38dc2b5804b00b603d474984f1219e37ec09280090066420c08680c501be14bc173815681a3012c02d80f51d2613c46fd81250012053408684b30ace018433380a32196123424090ce81473a4c6fd812503e1016e06280df190a016c226805b0096037c734869506ba028c3ab83c901a2422c16a40d180b6037c734835d0d2a028c3ab83c908b21114642818d057e0384075872914f2032406287910b4e17c44ad84b910fe2a1c7558589216a2172051ce37018a016c078922880b7037c64280c50096067473482bf00b61d143a1836504e642c405183eb07de00a40e8812f16d61eac3e487cd0f8e14a40f9882f084e4cf2051c52d0a4a04bc67d405b81be012c062819d1cd2016c05181f907d6034401440a381be321402580c5033a063453c805b1cd20afc1558695076a032488f856f01d6058c5ff815503de08dc3a6802908da0fac2638525164a169c3d383fb0f222a1c2718a850fb2249c5058a091a8a32fc4bf88fd1292097453e853f0b0e19e40518111161907be34a83650eae2dec1e48524831b07bc588416392b628bc4258dcd046e0d920aac0c914ed03ae06f8e6917ba0afc3a4405b81be012c062819d1cd20afc34a8c85019205540988087025216fc02d81630a4203ac0c64207860e47bc53b41638ad639720aac0df009603140ce815507921d34845852c82ab03143d380df0192012c062819d0d2a05542b7805b0ace32143ab81ef14f239a41a893d10f222a1c31d8eab040e214c09a8a8502c61f64493843b1419081e28e812d098e05845b8415581be321402580c5033a1a543ab81ef0046032429491db025a05540c6c7a70c760584914415594f2032406280970f4e1e440aa41578f9e20ca0aaca87124e2e7453b40c9818a012c06f84ef190a03240aa800f033905562778555092503260ab80df09de3214062804b019200a420b8155031a06768df874b27d1063606f80c9005239a41f58459080e131a0aac0511cd21a5422c8cd08193055c06f84ef190a15540258237019214946db819d01a320148df83c92629032606f804b09de15540ab8155070a08dc01380d11f6620148df9315162224ac1e685f10a96151427c80c90cae20c2068c0df009613bc2aa815702aa0e141bf8237004e32141a9818d01a1055611b836106ca20148df931516220f340aa415789de1554062804b0e8a49c41b28e370046422c65940c5809634a407a8157046e031440291bf040e15541b8846f0052124e1f38e5c88df124c66743718ea22bbc22c8e5d0051081e0ab80c506ba0d448df880501be012c69481ef047a08dc07a82070ea22bbc22c845f005200dc72e85670ade016c1b8863b02c204b4094852c840f018406291bf08de0f1c0258d2901ea3cec06291bf08de0f1c0ab880501be012c69481ef046e03d48ed856b040d11be0ab8747018a226c8df443b933e309453d4371911e2cba1acd15514f5081e2928e5f092612143a840c5809634a40ab8237018a15ac1b840c5809603141b1836b01be34a407a8e6902ae07bc53c82370b4e04cc6e691db00522a1410383591e2e105c04b887310fa2a1c4938789107d0ebe2718b490a710d660ab80df009634a411b8dcd018a03d47348358840f037c0258d2902ae08dc6e680c506c604cc01480f51cd200cc10383599a1e2782103c0f508723c5a062c15701be012c69480f51cd208dc00780510052031424781f98ad614aa062c0df009634a45fe8e6900a203120f7c23d046e006c3289205006e12dc7ea90a306ba44020abc04b1a52037c0ab818d100a52ac8df418d9cd24fdc1b44157809634a406f8157031a0676734805106d106360c68157009634a407a8805057e46fc3ac83c90a4a15bc88f8b8f1d6506360ab804b2116067471b8d2918921d4c8659243100a1a5402889e082af06340ab819d892612143aa4157809606348458156831b012c69480f50319055e014834f009600a473a88051c6a0314068c43b0be103162b589cc8097012c1ad80df06b239a406280f527ee0144007815703f238dc3aa80d108ca420c242852c81a34c0c25b8b5e818b012c1ad80df190a13c41ac8e690d2e055c0fc8ed3159e317c981404b80960674062823f1cc2034469a80611b8d03460628e6116421d6c1b580df190a13bc11f8697001a012c1cb80d10d6e3dbc3de8acf18bd0346062804b047e1a5c006889126060344769410d847e42c45a540c5833a012c06f80f508de39a434a8357021a15541d781f90eb20f241e6845f2166397429592690a963b647b786410cae0314692410d80c2037c2378e6906ae1a54086875901a21d5a086ca8501be11bc73483570d2a03d40ce804b14f20e5c22c83c908be3dbc543810d1032397c2d381ef10fe30620f7c44514f207bc52685710c1a3bec828410d950e2a1419985670ade2ffc66c82070ef61d6c53d87530b5a29243c88a771dfa0432237c06108dd135605a8f16897322244ad446f81be03d49f4868f033a2a140678a488877159c5c580ea887303d420b80b50ade3b1423744178aaa10ea0cec04b04722a1406f82bf1cd2067440180f509de1f8473090cb070212e45b081f90066)) (q (ReplayFast.packedGroup 6 0x6341c393f302aa1e9c3b7824d0d121d44071810d02ae007c53c8e032106120c8df809d096e4a4c59d836300f21ffc1b58f1715c6207c04b89e713ca2fc462a8153107e031c560415382ee06341c3801f02a61c020c6c00902ee0e1c08681570d121e9c3b78751088a007c53c885727e615dc55f87012936279c4a48bff0b0905de34487a70ede1d440aa801f0e2a1b14606896682af1a243d3876f0ea205540ab876f0f4e1a244098a4111161d440aa801f031a21f4a3f8191075209341ad834d06ae00dc0bb84fb22ae117c25a84550a9e17ac04e893f0269064640987a7031a21f4a3f876f0d12055483e86a8831b1dbc3d386890ea2007c31b908302c71c544b341578e2a007c0ab8481095a237423241578ac21fb414482610552005c22084430816420a0aac76f162d054e3b78446824b51643bd410d80122a0a075c3d92245037e8df8ab281a71d4c0718750819f01e478b40c7a09e2a9a046c89313121dda035cd6313f61ed401b40618a1a143c0378fd880730dfc117843080371ff440a8039003629fa01cc0091506204c32e935313ca28144f689b9102a29fc5438a81270e3bc46748397146e17dc1fd92ed16750076004827d1505006e0048a830dea1bdc37d8a7d15d228c2006c959018900260308a85003a29d4894800914be003406389271e420184542801d14ea031c4938a870012018454289a3001a031c0048a5f17fe29240358e70801b037c584808d14fe003453c873100350036006808d018e002452f80df003e00e45438927274e15d41868a37056a2a043c98f051a39006e2bd800d011a031c00480df00360c949d381d9143221ac7688f28803715ec046806103ba44a400d400d8e7a023406780df274e034c89480c717fe249c00640d38ad6037c9d380cf011a031c0048a5f09de2c9c0689129150e249c51b801b220239b43008d0f240a14ac3ba8f7501d6282c49780d314fd03ae38f800914be39fc57f85f70f223a0c93440d3856a033200dc009146e031c4938a8714be0ad4593801b14f217f453f8e7f169e28c2068d27f1be2101c1078b94801b2a1c0048a37164e3afc00640cf864e037c702408d80c20232062c5af0b561622061c73b04461ce2046c08d14ee2a140638541124e1f42051c80502a5023606380a3003e249c04640a38146031c383808d10fe140449340a39cb6065c004801b039a29f453c84e314be2a0450b86751991023603087d1150901ae0208a088037031c53d400d8012297c15a908f143e3c5453b40098012006c0678bdc801300340048bdd003a29d425e8a48801b034c004c061150a00740048927225229d2004c00d003629240468a4914f20184542801d14ea29ec00d8a7f00122a0400680df22521c7c2b58a870aea1e4c07590b9079e516202dc191086500360068a7d0e7a3314004800d00c22a14a2c806b150e016c00d8d0901462a041288a308147006c53f405b80b61cf42aa80df17ca292202dc73d12be2a1400d80ce801b1cf406f805b001a1a2c1f780a30d32109427940a38aaa016c27783ef0a5639743458bab223d016e27780df2056016c277804f1385016e02d91bf0aaa13bc00d800918363c5c73c8b93035a2e8461083f50e32018495380a30dca10fc3c2829881473d9440785f1042211bc0e5405b89de016c02889c280b713bc06f902a8037028c00d800928b22f7200dc41100b6249c02d87070822030c39e800901be043453c84f100364ca4092815517de18f406293f71b3d031639e805b021a29e400d841101be0024061870709e24ca4092815517de18f40308a8519624a74068869113b61bac4e281d50b4e031441d41558e7a030c208801b09e21c1c06f81550d22276c98494d682ab030c068832b0e7a006c06f80090e0e016c2789329024a00dc94e93f71b3e42bc7374125806a1dac402869127ee36ca086c05b150e104453d80d100c22a1447d85fd021a1c1c061873d0012037c1958a4915022fbc156873514ed043600480d100c22a1438384110e7a15bc6d28a87150229ec52485fd11f60ab43c88735215e29da078c5ad14f5034620880d081d717f49478c3881a308e4542805b166d032653b8d5f142d030e30f870f0e7a2d6c0048061018634dc02d8b650162015c6ab8ba50c92201445481cf184650e421c8db31b6e37e432b8d3a8187034400480eb039e1cf438780df018620b42b38061150a4f0c0648a4881d71cf45ad8061150a1c3c06f80c3105a159c319805b19b229dc524805b150e2ffc39e8b5b0012037c15680eb14162a0442e8e4d14f503ae497897f040e07549588c6d253a0fec00d8e2114f1030e39e8cfd0e7a002406f80eb09e2006c0e7946f0d0e427c06184fd237d03ae39e8b5b00c22a1443f800914f2028ca2c877b13fa25fc0648a51149a357c50940c98e7a2d6c0308a85001229e4a2c877b019207544fb8a0513fa2ffc38780df055a29dc27188fd0ce21bac3c887d901a3016c54340c980122a1453c94590ef603164fe892f0c663c4c10340a380ae1cf202dc0df0e0e1eb49de888f261639ac244929b1dba1fc425d82090bdd012e3ad8445108900260308a85003a002453a404994ea16a453d4009809603143c880c900b613642788a7901ea37ec749812501c20344004895b09721df443f8a871e9a433c1af84451d722822004c04b00b6) (ReplayFast.packedGroup 6 0x2e2bd800a820b15ec08244578af611a222ac57b08c9114e2bd846a820f15ec083444d8af618ea220c5a314f110fe2cf8a78887b4fdc53c443ba83229e221cc59114f110ce22e8a78884f174c53c44258bae29e220bc5db14f110562ca8a7881e703cc53c44138b2629e207cc0f914f103fe07f8a788823175453c440b88ae29e2202c5d914f10f3e3188a788793188453c43b58c3a29e21d3c61b14f10e1e2e88a7886e3173c53c435f8b9a29e21aec5cb14f10d6e2308a7886af18b453c435388a629e21a8c46314f10d3622d8a7886634d7c53c432f89ee29e2195c4f114f103363fb80cc862715845c142478626091a163c553058d024604890ec864f224c6174325906e44da0a9c15316ad0c560a9944e81a30a7c068430b89ba2412023c0ab008d0b9e4408c5a815f226405742dfa946037a16ac15325d5033e27d80ce812b159404a42d18e2e163a166c3890da9007e00f86c8858b11dc63542ab89ba0c5214cc5730f850a4e23e890284a3122c5a1424586463bd211cc7090c85088e01393c8834f1c240d3421189de30720f2c03103c9083e2778244840f154c3dd41f98f5e351a0f9c7ff0b3107c634389f283df15b45cd41dd8e0628b20ecc7af22cd074638187d6839f13bc4e141838646060a0e6c7ad0abd072e2f38f90833b0b1429e419b8d260b7a0cbc8150a4d037600e8a8680b31a1c06e402b80b200aa01fc8af007d064690e80de831b167453c41778b4229e20b9c5a514f1033e70780ce801300244e9416980124d220b1c00927dd057e0048d2082bb0024285415780124c3a0aac0092469054e00493ec824300249f941098012471a081c00906610406004832e81c7002444e40df80122b72046c009152901e60048a588097002440b403f80122b42015c00915910076004802b003a2a0a015c7711636222c112802b0ee20e1c3d3801f02660e341358265087a47a434a8c99240d00ae3b8888b070e1e9c626884f214a3f141d38485239d0076004801d007e007c393808d14fa2a149f98b5d00f200ac53f80090dee19cc00f8a7910ae4c3415691631afa20741bc83770ece279c4f689e5117e230c4b689b9160a272c1e081e11c0230c42548e290f4500ae0048079003a4fcc015804b0bee2ffc95f930d072e3dbc156841480971a3c00f8a790096138c7f48a76809700243d3802b0d1e0d3c07180790596007c0468b5d003a4fcc5428a79009603d4408854322ce3a1452a8f6f006e102443e80fb02ba037c8df91731e2d038e0048079003e02345ae801d27e62a1401f8a7d14f2178c53a810114fe06d45ff88110d1e038a080c6730dee10bc79a82d10599038e0da8009011a29d400f85e300f22d7400e93f3150a00fc53e87a714f229dc071875b0ed204242228585131625cc7d38cf880f3002400f808d16ba00749f98a85007e29f401583330f4e29e452482bf00f229fc408868f036a2ffc53b84e300962db453a80e30eb61d9c08484450b0a262c48c897314022abc41f40e394ee2a14947897d20b60fec742404b96de012c12640798012007c54293f316ba1bdc57a8009003e29e41998a8527e62d7403c88130dee1d9c3b48f3519c60dec4f3811b01c62efc2fb903710fa29d427a8f6e81c7338c6098d9480f31bdc5ff8f3519c6279c609928f1b2a01e2046c01d14f501e63b3921a805701e4004803f003a00ac53f868f1022007c53d8b5d14be4fcc54287a714f21bd437483fb036a2ffc53b84e320b65084252897c80f3002401f801d005629fc00f8a7b16ba297c9f98a8514f202344f38bf1289e01e45d8408d801200749f9881a80f3002454283730d1e204400f801d14f62d749f9803f14fa1e9c53c89e713ca2fc4705875b0ece04243a98445056a023426c87f51656202c03c927f0a4e104c951870b033607b2046c9491bc6162c4b6867712b100ae0048a7d0dee19cc52f93f3003e29e442b82b5085e00249f98a7d0ce61bdc52f82b500f214c453d8b5d150a1c9c27484eb056a1bdc79a8ce306ea0dcc4f389ed13ca2fc44dc8b051c161d9c45f88a511c6272c44f81e11c0230c425487a325aa00ac714830b0632029a03cc16914ed0076004803f0f4e007c53c8893116e00740468d7117ee29fc5418a5f14fa29dc15a867309c625b44f384d719024db49b0401d803a01e443d8a7e80f3007444987a7239601e453f40cd8cee19e413b4079803e1a3c080815f1732309c149907920d60f34769401d80122a0c03c8f6f14be1e9c44988b714ee1e9c01f8893072e01e445b801f14f2138c26b86cd056a29f4339896d125a279c00e8573018e4db406640c78e463a4205ac723002e15cc869409d8012499454140798f4e224c45b86291ca2133c8888875100201e4332866b006615cc05a817328d646e40908f1708be101426040798f4e224c314911110ea1ff41a788012156133c7288033116e476c03c8131025a049c0998e61013a1304641840509a9027626786291126444485587a710ea1ff41a791db00f2049c400813306ce00d43a387e90e46040a03cc7a7003e17cc2428e8a807f00fc44987a713ad00fe0048177031a02e41c393f302aa08f43d3876f049a04340ab86890ea2111400f8a7900f20ea41a6835715ca00dc22f84ad259621a49f484d901ea1c0440f89e71292161455a803f1da101e60b1800902ee))))) (q (q (q (ReplayFast.packedGroup 6 0x6f429580b307ce252c90f845f1c1e3c5c25a81070a8e05345e4400b803609d41c48dcd05c6164c400927f01a24abc00542e3a55e006c13a8921108e275473c83890822177c0868575001606742c08a3705c608542cc42e39572302c56642759632006a124cbaf0d69006e957801a82f3201c2c680f4803704342ba801b011215b414f94290d7244bc7879179034605e42088dcd0a3206f429583d907ce063c1248e0f174a29ec543921f1a122f8c9ac8a7c84932a1c10bcbad0b1d063e1cb90d1146d05e600d829f225e0224a148f0f0d7245e42b6810d0aea4adc1e289cd06aa1ffc195818f150e2ab43028ddf0b1e1bac10b401b80363c3c0bc8dcd0a3209242a9852b07ce49fc2c9424982f2006ca148411021a15d42ca881f146e11320bcc01b02f214c436942179772051a103d08910ba17f454e419f8dee2b320bcc01b1e1e25043028ddf02f214a429683e7083649fc17982ef020606e410285ef009633b20bcc80701ea162492340838882126421f401b89663c3c0bc894d0822328c0e5810d0aea020c543819d011600a42a984ef09e2282c609814703861c8c1538275292a085c1718207033e006c40442078aa639e41248407006a00c449f84610a8d06762ad85428107328c29184110116072c014855309de0afc0ce80830696055473c8723080e081c2668457006e0f5c48587fd1ad913c62788a7a89671e1c0bc43d189c6163c30683970b0e03846a44179821a526ca14810d13ca28144a6841107a228dc0bc43d1a8522534208851f0a4614642f385a7057e06740418e7902aa1c8c259804b10120f4456b84c313de267c53d85910c9512ce7218567099a115a254c32b096612a4292445f904611364f28a0502f3163c54340b3857e38d411b822311be4c0c08284550af5002e2ef8411089a37342f4845f02f20e242c080b3075a002c0b0445f8d2a48a474591e908be4e7a1d4c3a90209166653d881d146e279450287248b270bcc0de85928b2b0e242f38dcd033a16522c9c59305e5165615f89750b27070c0b145918bf217f455444f18bfa3bc2219c43309e1163e5f1905115390a5651b8be3052a50fa0d5c089035507de0fb80288b1b0bcc2c4c2ef0372040a2c1ce691a1e0bca2c0c77113aa24844258dcd057e3ccc0aa808302c515f66a9916b1ae515ee914920683570fc40d54575813a15c495a82988ae34db4086414b8296442a2b7c5ff15ed15ae3da888b19461faa2b3c3e70e351586426885104e606346ea843e8abf0d6c0c64555900a1a5c34a89f48a970d343ab45418b66350229fc0f90a723a3421e453d968e233c8cf88e7014d14e61a886950ea1149e1d1879f03c6260a290c6931afd13d64028695087a0d9a0ddc1bb03ce0152234c35b08d2433c27a44fd8d1e1ee427e45178a2e1d4228ec751069e145e1a680288a171ab435a867904b2505a280c0f3087d13f61ad875089f31a1c5ea44f7805203e421f44f586860cc4279c35b09e30ed40c644d593ca28142fe85ad0b61133e1a6818c897303e422044af89c642246888d75218a3d2c25744ad887a10fa0b2cc4f09ae1c540b243ef89ae1fbc3f4826b0e460aa21f1c87f109a042215dc2bb25810f36013802308b90d0e1af8387005104ce09986ff1de61bcc63342a3899e0ed4335426184c20a8c754425b8746232a0bac32f15f9039e1e6899081cb096c0ba80e50c221d7c465890081cb0d0c1a080e701ca1cb411388bf10ca1844465410f89ba16147c4844b07c6043c01040cf9d320fbc93f84ef0aae3a6486a848f08c64f3409381c1019d120617782f3038e040a222c3d924e507b602c868710221bfc77981cd0f5a1b0c0e081ed027e32e474144198d0e1bfc4ed86c2882746fc01b8ceb203212e214dc7050d0e1ec40f482a50bde1fb420c86c2845f0cbc33d84d50e2e131c25685f7045237fc1528a09137e0fb414d8417080a212c01481c5045e09d214dc8530882490c22288dd09021d048df87ed04420a6c1b443ed882610f4429868b07da490a256c717098e12b407c843d0d16237436182d1091e0632256c717087e05cc20b840511ba119c8f18029095a13a6153803a89ab48fc42784052485131e3468dbe89831c5c0e38c4f0d761b2a25ec2ef05da023c02d44b9887a0da203dc32f00f50d5e2fe84b080b710c46fc805a80730cbc40a9135057e202c4048417080a1a44014843d044600e461182291bd1011e384804684530f3c1ab8036818b08a406244b78cea08a40d480c583c22322006c949137e03142c18581001903164a48939068e1ccc11480c4896b056408344b3831a4d3422044a98932331ca29843e894b15b460a44a190aa10fa006c7410b0a08a4274800c87e7224c6b8439591162fda0f7c39503de3104223439587e60e543c2832c892716cc26e84a08433221c27189e70afa1d8c94741b7984e145a051c687014506b661e840d002e135c72182a7043209c40db87ed035a035c94e448d83d203f2244c171070e199a241c1711606213223bc569065602ba237ca7714ea136c21740cd8fea033209dc88702750246048925287271fdc1c940bb8c0602ea236c7f71a2903462a980d088d7221c32940d3849a034a166cc6505990a6614c814e85872004161446980461de2232c57b0c89118e2bd85f088c315ec320445d8af617ca22dc57b0bd9) (q (ReplayFast.packedGroup 6 0x21e8558a370256226404387810671021e0438007285205a440a8a8114be29d453e84dd0cea26c40ea8709081e03f437786272445021e40a889928520dc419783a7010e10fc14580e704424892145cdcb051509961568cf2844318d42a7412b913204ac3b89429044242ac3448ba3109a372c109837104ca09be137882b0eae272422a4221825650a4855827b146e05a40038a5f14ea29f453b8a49044246cc17142218ee222643d2868f0ea60884151833b10421bd4a1b433b89b6279c4f28bbf183e24e44b68b0518aa294c75a8341171a0db406642a391320dc4112409184f605a44f28a05160a50fc6078a75012229da095ca8705460cec09590ab146e1e040038a8114be29d453b8a7f0cf60ad426d83e30f26464c306837085470e6419d90ab000e0e3454c8aa915b62b5433d82a2873350a40b4438d867642ac51b8385a716207a19dc12b0f02226419cc6ff0d0e33bc3b6412b82560cb668490ab05c7001c52f8a7514fa29dc53f82b509b650a437b896d02d233da095d0ab150e1c2426b80071502297c53a8a7d14ee136ca14831702d22924518812b150229d453e8a7709ba19d430682ad11fe36ac4d6891707f628c461e8c7c85474ea45394195952619d4547412b91320dc4428884d160604ac151866b0792065216cc0ff079210fa14bca75150229f453b8437149109d619783a70a89097e20780810c461c42097c8150d1e0afc1c19305025e13ec11f8ab08397136c17f418b879200da0bdc43b087d04be982898709f64c0c11f8ed4820f13744cc40d5814a366480940a58c2e02947bf40af8efa145a048c0d51c5232aa043c3a706e2008e197818c801707241d94009866212b2003c007003a021a003c00710fe002c0438a4901222a040b480092476008c53e8675015e14c427788130aa615f419d8b41052e0a341cb842314fe1c84083856b0e4628c2083cb151b5a2772057ca5f055e04346958077042a0032048c087000e21fc00585df21da30042b282cd012214bc4ef838d09ae04ac3374087800e055c09785df05c60b640c540459a9e29f2006c85914ed001e086800d000e008e5f68d5d0f023734137832c800f002c0578169001a2924543802314be0abc003804507ea015c3e9895d131e2ffc1b5881f178a314a011c0af14f62a1c0058a49001a1e040118a7f1ade111c19688050d12285c0438a81197629dc4f28a050c1d021e0e781cb0fa62684386402380ae0036006810c803736243d68d9d00ed003653e801b003a021c53f800b015e05a400d8a49004609ec37b881d13ce26a460f921113da26e452f867312da34ac72989bf127227c453d8a81096e46844458ca506d6041c2fd879506721d7c006410789d635841cc4087810e006c079c81111162fdc3d68c2d128a309c2114087803602bc01180779022222c5fb85631b11008e91d801b950e008c00580af00360434022cf4d02d2356a00dc10d0046002c0578169008a006c73e8a4914fa297c7908e7f1416304c40e8cbb0dee01da00dc01b008a002c05781690046101c5058c13103a292453e8a5f19761bdc7908077942e02ac53f401b808a104464483e70aa614a4011801b0396002c21f80e126ca014437680f30d2e08d44a0827b146e47a41b5879114be097c57f4045801602bc0b4881f00462794502810680870d442b34023950e008c0578f4d0666002c086832b01ea05ec26c81692466207c4f389e51292281462a86151a22218442e8d751c423adc57b88cf0006228c4ab804508061b444b64023950e04340058169175a01dc22b85fd0086072c921855300162f8c42e83970f2209d43348087004509d60e58ef10a862e9485786911f422632021c077015e010c53d400380060efc75e4043815e002c0b4881f13ca28142c78207050e216c62a89e712920ccc5248a7d14ee138c710814b1f46185401789d104ea1c9c02187a084eb3b2c54084e3095e000c13a40438ce6010a13ac44b1d7901de0058411089a021c03b8553191209d42944077815e11341c2807708bd021e2b684a50a52490c043894080ef002c0b4881f13ca315450289e7183e140c688885d1d962a0453e86750f3229dc1568dd112da2f9c57b88cf09ce236c4ab88a30806419c0d48e9d00ee046c16b444d88221dc4226885288bf002c5244457815e29ea226c3db24850e16208800b0bee10fc07c8941070a490c1f886e0880f17dc73f43ef8d2a11643a843db869a11041c4c53f01fe48a219ac70b03ce17ba171c4770ad222642ef833509ae19bc0b8816f1606119466b8035097e0fba097c8990bbe159409742d98bbe3e146d6907e815f177c05790ed16162234581812b0aca31fa166c4ef10261544312857c815f177c05785691132135c241866e825f135c7d4866f02563e12011c0230a52277407a860d2009008e5c78023025e0e148a9871c80470f6c73080230e3909d65c78082815f177c44c90ab015e09d408640af89de15440574275946e002c0b4881f13ca28145828bd110c217dc0c7832b0ac1002e16c800a831f414453b400ba55e002a064ca7b103e341c064400b80160e0c7e2810d0aea50a40e5814d903e27945028a87020f2ffc73f40b3902a202a00dc32b095214a2005d2af00160a7c35c801b01120b3417991790ada24840868575031e09d42ef84111b9a17a42f38519108e) (ReplayFast.packedGroup 6 0x2be0058771020e002c3b88389248639841988193015e304411e84f5268102be9218365046e02bc42941938ee20e2492180c302e608dc1a88ecc831b12ac4a84107880a0d341ed90cf0661030e110843f015f105c0144091950e021c0ab8007015e05a440f89e5140a2c1404880c3146e09ec53a8a7b14fa292452f8a7f0ce60c0ca368e252292485a061c091000e021c0ab80af02d2207c4f28a05001629d453d8a7d149229fc15680c307460e9433986f7103e279450289e72292327c2178f3715ed030e3b8885f10c21e442fb8539049a002420b840500521474921823709e90246003808702ae02bc0b4881f13ca281400587270d9a030c51b8e7f012217dc197826514bd030e00587710f4a1a3c3a8834d0a720e24830824d0a3a46fc92183631822105c00440af8016021c0ab8007015e030c53a8a3714f629f452f8a7f0dee338c33982b50a4e31cc21789e50c0e180c30484df09c22c1490b853d06323c1a061c77107120e0c89a8431082e101482140af80161dc404387a50d1e13f459885390ea60d3493f8fc504ae105c21c8415015e147411a826304620eb41798037295a013c59181608017002c08640398b76321a016c4dd177e00b2005c00b00721e04043800701862a1c51b869b02ae29d40838295141228344a4899f1502137453d85fd0b52072c06541078eda0f6453d80cb89ba2f8c2d48d1681872a1c005803900ba279450289e7177e021c0ab800714ea13c426e80390f02021c003876d07b20124286405d8f02021c0ab881f29360c340b485710a9a1e2c247880c80172a04543800b031a032c33d8039010e055c0618169103e27945028e7f0bee29fc19787810dfe1db403d881509f2331c02e40c38cf619c43c08c4f14fe1bfc061400b810e055c01c87810426032c3fa800b02d2207c4f38c1f177e19ec0838a7e831b2a1c065867b0ce2084c01c8781010e055c53f86ff0eda0f64677818d0326207ca4d8169048a15c20c9ca370fee1fd43c0808702ae279c4f28bbf12722814286943f1cfe169c39b943110a60dac1a0418d8fea1e040438157001605a440f89e7177e307c083ca490fea1e04689876d03460f647d5850d06d63352005c2bf070644d457285a7082e1014507800b0051032e543821300721e0404381570196041c0c68169103e279c4f689e5137228147788a4914fe4e1c1568793146e25b41178c7b1461063604381570072084c06581070f0229fc3c9818d14be50fc36e8a0b1462304c62781c72936201408b9144831b1e4c01c8781010e055c15f8383045e2b94518881f02731beca2f89ec820f2ffc53b8a7f1de2136c3678a0b141225b417c88b08197084c01c8781010e055c68986ff0d0e1db40658169103e27945028107065e01ec40a84f90326331c02e85f7079e08a41b78e7f253a50ac1f6831a80bb344c0c986870f0206340b98417080a01741688418820f29dc2158a4881971e043b683d90dfe0164061808702ae15c440f89e5140a2ffc73f8a77137a44d2061c2c300f500e601c810c816749fca5682f0807300e4543409793ce25b44f689b913ca0e4c8208683019500e60438157000e025c01c80b314ea29ec5408a7d009213746c1881b0cea412c53f881f14620c340b4822517c6282c5048a0d061625cc47e8949137e267c2868107275a3e242c2864b0c9a1a9c1c18449098a04e452f8965202e030a112c81f29360bec17b80ab075e29da0e5c5850c960ee422482c4805b2524287802d1f1102ce01c8097010e055c00389e713ca27bc4a48a05133e344453a8a7b15020124155864b061e219a01cc097010e055c01c8a8114fa29fc4f48dfe807329f45408675010e001c53a809702ae00e4825949b103e1c2451880ab061a05a400b8a772982465c26d80b314ca297a01cca810cea021c53d800714ea055c4f389e5183e281442e8d111cfe389c3cc81cb15ee29dc01c816914920ab44b68f37193e06a437e91e7015628c2059c54d07060afc35f84050dda0bba04bc0871cfa021c0ab80070166181c30480971a1229d45408a7d14fe1e4c37b8ce313ce27b44f289b9140a4ce49c381a5a42e261204bc225065e02cc30486070c0617dc0438157000e29d45408a7d04de05a4524881f13ce27945028b05012e217c4df8c1f0cea0e8c15688c5115a2bdc4b688e912c6137c79b8cc10352419c0c282e1034a0c1a04bc169103e27945828a490bee216c04b8cc284df0cbc04381570072297c137936d01560272137c81f04cb27945828a1f012f025c6f44225810e2ffa059c08714f500e619780b300720e0c58180f91f61088620284ce8427001c53a418785663f6487086b082572a7c37b8aa081cb13742da9434810f043409580870442061ca148771113242ac3448ba3109a03946e5826f0425061e0958187044250a40b4800714ea29f453f8a4909ba078e3398264830f021c3b887a50d1e1d4c072c899044a0b242f24087950e0a2c1cc812b010e08848558a371132001c53a8a8114be29fc26e94290f1a0ad436e87930cf627641fe8a4906d61fec47e89b11412247c75a872f05ae061c49e89c103c60394061428b810e34240958221215628dc003942902d209ec53a8a8114fa297c5248a7f09ba51b43c986f71362269c48f91930de233340f18eb50c22184c589422191320dc419783a70ac1))) (q (q (ReplayFast.packedGroup 6 0x11456a8abf03c501164408b8513ce327c53f867302e90056524801b02d2085400a804515aa28ac3398071055a4d8435589e709c2137c61d89a9183e327c45381b10a6a01b44614015800e28a456980710dee19cc93d82ad13ce27bc0b3850913522efc60f8c9f208223b426f8b451e3206bc0d888a71176005406088c308a2444c28a40459102206c4f38bf11f4a2efc6998c9f02ea1fd43fb867311b21a840228a2282eb206c4f38bf11f4a26a46998535117e3c6421782b31fb20b4c87540cd819a206a00dc10d003605d444987ad003a1c242b984d711e61fc43f48b9904da325c332417594ea006c03c8213149229f4003810902d2207c4f389e517e23e948838a8702bf29dc091cc55160a281426d82e7151635d4452824715ed037e40f80cd9c82279a046c3a7065e152203ccbcf0e12011c94e81f28037043400d8a751a56137443d801d149201e40b4827b142e13747c58a6914da19d40b34079800e2b2ca6d8a2914e20c7c03882af0d55006e00d81b5000e0334046807901be0ab40af801b102a1c24207855909ae09d472384dd0b661112066ca75003606d4003817502d203345658ac7159a2884a2c888100e2207c7f88e3d0396279c4f2837706f22fc460f89bf140a2c149ff8c9105c234bc12388c7117e405c48a885d024608aa066c175003605a40668adb145619d40cc40cd82d20884a2c8881103e279c5f880cc8443001ca6d8a2903330ab40b384d909ba0e9c57e4175800e05a400d8a5b14ba292c440881f13ce2fc40da800714b62204a2c80cda36e02a61d38174808b066445f401b821a29d40038a4902d2006c56580a91599006e366801b01ba29240b482131102207c4f389e517e2307c5828c55220e3e940668071055a0b8453b8045243103364408a1b05ce0294066842a8037001c00d822115322a5c4408296844305a4112822f159a2b6c55f8a2b0cea0882117d45902d2220471e881f06ee0de44f38bf127fe171445f822f0153288454f84db014202a2117c199144a10dc50d4199903e279c60f8bbf00e2419c78c851108da0662112c0071596536c51493d304430ab40b3401b800e05a452d87a914ae29745258a13149a006ca2c888101420b9c62e8e3d103e486480689e7056a0ae415b89bf06f6093c10dcee70e7d084e0038a8483972204732419982ce317415882b31fb1064e050905282cf01c435540259a120092016c885005904ce3f880811be504be55d89d91579041e2b2844281cf039c25c40f7919e0f0430c40f3856a19cc1cf842f2082137c29e40c5865e08a406240cb89b6281471382fe818b157c21f80ff006d02be62a8a051ce24e32021c32b0085029e40091bf081232f2048cc551719006e52584db1499003626e8e388017308c4e64007821a0034005801b149234ac0038169012200746ae8bed0f020dac2d38a7514fe2a0415684dd0cf61b6c93987fb14620f645e687171be90246006800b0d0e02446ae409791ca2bdc05383fe81232fb43c08132810f011c4018d66801b0434005801d001901de26882db008b1a7c352400d801634ac0038857003629240068077042613740b4804513ce34244b6808704f501de55f8169008a279c6848960801b002c0798091001601dc0058811001a19c41ca81d91edd0036003800b10ae2afc00d8169149234ac1ca87ad1b120e5c7b784bb055a25b4006892d0dea03da048c10d00160074005888d01221894933859b012e0eac0a88bde812f002c0438091865a002c1938420810f222c216405d8bf615ba024c2bf020612f200dc10d00160074005801b1a56084c26e805d009221fc5408a7f24b231345968d5d0f02297c7e28b7f091620340b385710dea20848af89e68093006c024881f2936206c18685710dea071c19492b91a8501260058d2b04261374024801b13ce2efc28683d9111635745f68781101a3f1438a825080bb002c00d878103d90126005801b0b4e2fb201cc67b012d006e005801d14fa002c44580391502002c44592590b4e50a469580070cea297c53a84dd062e0ad4518896d117223f43fd92730036279c4d3896f1276262c1ef83dd14fe143c37b827d0e46018c19180170092068c06286af0eb61d84427895906d60cdc2c5404984360bc40cc9362807349641c182bf17b22c0c9e6812700b500b62d485fd09ba279c4f289ef061e2efc4a48a05231a267c01c850d0b0a34447c783b9089d002e0868a8700ba05a4048800b0e4e021c0ab800714ea29ec0248a4909ba17f4793881f055a3b244f389e5061e25b4016918d0cfe19f477c405d821a2a1c0578091010e055c00380cb14ea29ec0248a5f09ba01741c182bf13ce3ab44f240cb8122002c057808702ae0ccc4b482dd0dea39f463940af8122002c0438007020e02bc086896902ae2a1c53a84dd14f629f42fe80cb18e61a745324107821a055c54381690e4e39f4061c81f13ca29d453e8a7b09ba360c2d4830f231902be0868a5f150e0afc0058771226a02440438007015e0c341c5845b090a2c0406140af80161dc489a85a7070602440438157000e02bc09780c394ea29f453d8d8314fd02be40f8bad13ce29dc4a483d0812304340058091015e041c3448771010e055c0b48a5f1e421c5c2638f1b0d860cc479281c507d20b4421d80c30bee3b2454341078e2a0b72048c0910219) (ReplayFast.packedGroup 6 0x1e3a0a5c0071595050e0038a428183001c538402b8ed207fa008c01114f900560038acb157200ac7054011800e004406081431a56005401f8ad3157616b400e86bc802b00540608121800e048200ac0070286007437b8a491a56030400a8503103a279c5428bf128b2382c3e08abc8287004453f80c1150e29240038cd9150a050c37b881d13ce2fc47178a7a82871bdc40e89e717e219cc4d4810113ca2c1450289ed1372059a092c4270ee60f6a060c0150022030453f8893059a292469585970ce60ab446a40c1800e084c00a8109024a2a1c37b881d13ca28144f386470a060304195835d149201043e08a5f15020b6404b843f088217dc1da835110c200dc8df814281831bdc40e89e5140a27b44dc867302d6279c4d48bf102022c145248925018104960088a7e82031da441e82590d5d034e37b8b8513ca28144f689b913ce220406983750785034e5f88881266a1bdc339816b12aa315c74b905680431594292401194fa001c0108011003a0422010c00700220484010801110fe005406988110f5a21ec24d870b01ea2fdc43a8ce5173218ac6dd86591b5d034e1098021149221ec5408a5f146227ac5dd8c9a8043001c084801184260084069801080430044109801d10f60082069ccaf1a560074092400397c617f4271800320b5010e5828a05073a2f844304021a8b232a2008ca8714fa001c010801114920054109810101c6010a053c9e70082297a021c32b0a0606a440f89e70082297c0a5868f0f4a029c021875b1c6e38f421284b901f20dac9fe404380861e94347832b03f21474069824d084a10fc5c988731e2d052e40f89e717e23e944f7899f13ca31544d4945927fe38f41bc8a7714f62a040a5899b0cea39cc3598199117d04060d8801506560d7416c929d0e16061c2b284d7008a0ed401b81e9054a02046468101043a107c95341b1802a513438581870aca135c51b80450bee0f241da92f9006e1d6c9429458808b0d741958044804329f4003801500220cac52486cd0a0606c4071821303c600840c88543008e27f43388c1319ea32ec50841e38eb6516434787a50e12075e3a984970fd60a2415441d3884a03120d8c647149200542818213035e0f2c40e8d7d13ce26a45f88fa5107a28c48088068835f1d6ca2c81ad8d1e1e943a9870909ae017c3f6828f233506a638585431aae103c5d288a9091a08a2010c81f13ce2fc441e883b023e3e944f7899f13ca315450289a900421bf451a8a390296266c45f895303321acc3fa8677218906660d4869f059e3372010c81f13ce2fc441e883b023e3e944d48199146a06bc80880211bb9066640f89e717e220f441d811f1f4a27bc4cf89e518aa2c1450289a9029609246ec86ad03520b3c51c87f50cee266c6ba82768297047c23d80691186180c4a783b70d01004653e8011150d00f60038ae11bca2b0a008c81f000e084c0088a4913ce27944f78bf1133e1c2c01e80e30ef604943ad87a50fd2130c1ac403d802a00f45f88fa5124a315450281ad107629dc2db819909c64224828814b112d06b63ae81998d9a05d60ba8a76832314c40da85430aa62e949ff8c230b4e27720bacc55140a138c30690890c2a35d46888caa8007000c257403d8e16159426b8e43033605d412f400b8a862e942a9800a802329f45438a49033200441e58a311afa16e440e89e70b6e2fc47d288bf114a27945828a0513da22cc4a48c1f035e33d413c87f51fca34bc6228af7007a184480a8d868023001c0cc8a490322290ca0582df103a09243fa87f729b619d433c867713ce0f6418e89491f5a06c40038063032220744f28a0513ce24e400881ac8363001c23d84710b0a18340da8aa68023001c0c8881d13ca2c1450289ed1166290c366801504960db489f825503a629c40ea820100aa004407a8107158217f46978cdf231906b608d88c7117e24544a1889f06fa00f41ce834910be0a0411641999492084c1e586cd103a27945828a051462091c3b4881d13ce2fc44928767118e247415088c3114a1d744f28b05140a27b445981af03f6373c69781d710722bdc1e086112319041e38484d7020d061e2b284d706561c2c00b81ad08860fc4a19802882eb2e948d2929c80ef047c357911304b2172202fc4d70e121fa200dc05f13cd0056086816914ea29f400380150242207c4f38c1f17e22efc524818704263e9400d8077042a05d20c3c007002a048440f89e7183e2fc45df8a4904260b547d29459036a061c03b91d0830f001c090881f13ce2efc0da8bf1220e3e9415882b31fb250b200dc007103e279c5f891071f4a2efc3fb87f905620acc00d8fd90dee4f7c28640778fea19e433b88d900ed03968a78a38802b0054086401b93522efc5f88c9f12da3e948838186802b29d453e801b042a005400e821328b2006c072406b80d64a8401b40e5949234ac2d98a7f02d220844f38bbf01ca3aea04bc0f91c6e0e2200ac01514f901b619783a70ab2135c022c66728d610fa00ac01b042a001c00d8a49002a01b404b8169008a2b54339810902eb20744f389a917e2327c29a8fa5220e22fc78c8960808b05a400d804482cf19cc0b580c19a5e315a04bc00715c22b4c08486730dee14c40b480b9103a279c4f689e5193e26e45028b0502d60ab44b684e11e6e34bc04b406d949205a400d8213042a)) (q (ReplayFast.packedGroup 6 0x217c60790551c4a3c1c50f802f118a000404c891511ea0eec0a08f8321d505a62138f9082bf16b41ab413f82ae29fc53e8a5f150e29ec37b912b13ce27b44f28bf11372281499a801a825f0b2c008402d865e0e9c1a1802d09ed048e1d09056818f382c41d85b31519029e11b834280cb0b64279803680a7185c1d08860805b0cbc267401182d2004200dcbf11eb638940d94011821a006c032802d11261eb4029801080e31eb444980538842135c02988f31ae10196032802d149200746958071001a029c53f8a81047a29d453b8a170cf632dc1568f7a814f00b4695801d1492019403881230036004405387770ffa031a091c00d14fe2a040af8a30818f3c942b984d71126031c168862902e219b2053c01b0ae6135c0388065005a224c524801d1a56029c06386292221029e0068a7f1502297c51882af0db501c6038801a80cb084c016801b112610b45248d2b00ca029a040c4d7094602040a891fc814f029c53a8a5f1f16285a053c25900590196016801b112610b431291110b360e3c01b401b805a292400880650f5a20440e6813f03aa0fec00d8121103e279462a8b051a560ab4181839710fa17dc70f8a7680cb04840168a49003a004400d881f014e34ac0cc81ff03f2138c33d8064814f048440f89e717e234ac34d81230ef624943b28279055a06dc275812f13b2029c55041b7855a3c4444f86a30d05006e109802d149234ac0db801a837f16b454641b7836e00b46958011037e04c600c87150aa6073c1fa8f1f0262110c269824c837f004438b82c6836f084c0168a491a56006c0088715036d006e090801a828b31040a241b787ea096a0afc2ad0db5048e55e8aa30b5a221c2fc84e3103e279c6098bf112924a3c6ca8efd0b0a11d484940a78bf20862019c0b9014d00b60868033005a00445248109042607bc00dc01b14e9037e3ad8d7c814f037c53a40818c4e364203ec881170a35f48b189ed13ca0dd44dc8a05073e347a019c10d002201f401680a70212048c04080ff079200cc00880a909ae015c40f89e7177e2fc40af85a706be0e1c1a1822f107e31041b5896b066205cc0db8019035a074423341b78dfe0a9c0e2864f198e1b2a0afc0ff07921bfc34382d902ee1ffc19883d31e4a23443b781bb03590206091808081cf07a49aa4081a53a1bfc34384d701ce06dc04040e78ffe0764100408189ae4a7437f8687010200640e88f2504de13fc01480f90972057c21f4081a53a06fc01b829b01021dbc620878301cd06fe90783b50866079c0044123824605bc07f83c900661bfc26b857303ba122433391bf18820d7c1a1815d0c9e119c0b981bf066108063ff8ceb066106de27f834282bb09ac1304123a53a1bfc34384d70ae607740ae81230ffe3c9427f826f068600a424484b902bf0ed423341238d0e0764091415d8ae6135c37f8c3d002e1034221803703d20a6c15286c102b9048e37f8687036e104a03ec10d150e292453f82130212207c0af807d14ea04244f28a051de2279c5f89107160a27b44dc8a81270e0ab41238c91192a27647cd8277117d01f653f802d0022080412a810902be084c53a8265103e279c5f8910713ca29dc51881230df601f2132c7150ede11a405a881f13ce2efc53b8a170fc6242205ac4d7016909563b780970d1204241d3832f087e05cc2d3838706860d4428e8237237e1e44389836906d60e5c88e8212827307ec5198a930df604e45c24201814e04320c3caa119c22a8a053c109103e292405382128253310409487dc82bf00b4038c1ef002100b60868a7b150e084c038802d0d9a055c13a881e817702ec53b40418f4a075a016c213150e0044038802d04de055c40f89e713ca2fc45028a4904aa2a02016ca8702ae01c41328213103e279c00886ff0d0e1a6c020802d1492207c4f38bf11c5e279453a85bd2212057a016c81517aa0cbc84f8229006e03fc21f81730b4e08042428187021629244f38bf122a220fc12e802d14e901065f88315149216f402042798cc222fc2db883a803716cc26e881f0036283a13ac5ad13de267c4f28a05182617f442e8d11061e3c2c65584c9096109be18889a11dbd0996008805700e304345438a7b04ca09d40ab8a750426207c008869b229e29244f38bf10b7a20fc1b5825d1d0e02ec53b802d805a09bc540402d93de267c4f38bbf0e4e00b48498097065e11e423e8e610c9614542fb806300e205cc50b8351237e3a8a13ac15704ea055c40f89e717e2292402082130b7a0c52020c1fb0082298213bcf1903c21b7a13aca5103e6196c533426584ca0432137c9e713ca2fc450282559c5e0952132ca8702ae0044132881f13ca28140ab8577181109960ab8011103e055c4f28a050aee13bc1fa87150aa6073c12d91ed1cba3e1c2a485f71de104ee09d8e0a84c710940144255992a0a4412a88be84bf18bc23588a484b713bc2ab863880230044086425991260b3212bd0171c8a232a12ace271182217442f860704b5001e00383cc819f001c067424d800e118a124c00708b909160038af2847b001c51f422f800e42a2116c00711f100fe003803e844b001ca0f4221800e4bc2084c007021108760038fcc8403001c72c41ff800e2b62071c00701c507ee0038a9683f3001c56941f3800e2b020d8c00715c106660038aa6830f001c2fa4167800e) (ReplayFast.packedGroup 6 0x1e6c113822a8183318c543406d8aca135c8508fa90cde05b4232403d8022000401e8d2b003a048403680bd0eb607b4a2c406d824200f400e8d2b0002015ca2c806c817b207c058cbf3018d01b6657806b82421dea01ec06b007a055c0008709102a103c0da806d0d0e3b04377879103aa207c4f28a05160a50fc4148a7280db055c6578152807b00f4035c157029900f6008800100ae055c40a8d57036a13bc0ce8191008e034405885f728b227dc0b18a05035239fc01e40619042279c4f2896d160a315429d405d80220fd4044856d1a6214bc07a83d521620b02000c0010425001e00883231126135c3918573187a005c6408443078e53045cc8af1191d000602e8d8b00220004030806d00d6001c26b889300ba1bd400e8dbb173208cc53f8d2b150219ec52f8a77142e0ad443c83971ccd01b60008061017a017437a800700da362a05ec12100020324695406d824202f440f89e7177e2fc416a875b0239018602e8007002229fc0c18d7880bb000400e80c100ba01b40038d2b10ae07bc4108a7f00c22a0433d812280db00046958a7f024220744f38bf1150229ec53b846b0cf604ea02ec0c1000201ac0608007000229fc090881d13da26e44f3894917e22efc34d801d1a561c5405e82d50eb601b408e8a5f14ea16cc26e850f18ba40ec53d850d04ba2a04518847d04be4b4c02e810e823b0044695880d07b243dc53a4119819a29d2067d2c50021030600880070002007438a8183018207bc0678a7f000234ac006882100c21dfc4f340cf8ae6135c4498d2b0c4a28746418251025a0922060c007000200746958121103a279c4f689e517e225244dc8c5514fe030453d8a770b5a382c27185f9209e2a044ec858506021cac99c40c1802200046958121103a279c05c80cf0103390453a406d819a2862030c00d0232298a003c5c314fe000400e945900da001c030406b8c4a224c0404061800234ac41089e713ca2efc5f88a5f14fa285c53a823d01820182003ccf700da000400e811d1a1234ac003800d0281001e449862522221894449801d1a56135ca348c83000e325c0b7806a80db000400e811d11260b340368001003a342442b813680db20844f689b913ce000400e811d1a1234ac0368a7709c6050656f896c80db004414f84d70112224c27792b7041e2bb403691f9254104de52f812394ee048c50b411d800234ac2e1812128b203c46be411993ca31545368a6101bf2e3401c403f957600fc2d68d7c80db18942a88d6319fe35ca021c10106f500061098a8714fe28dc0218109000201b40088a5f14ea0ad426e93db279e28c424f8a8080db004451b81090002297c15a93db14621c5c3428a1700da02f453b4043950e29fc51b8109070a010c02581090002037c3c88bad287d037e008876f0d1214e493f8809066207043544043946e04241c28043146e042400086890ede2eb403ec3a7065e14c4323943f1cfe303c3c8879f0a721d4c3a88619069a0d6c09b8037047608c41a1817b0051010e54380e301be04240008a7f02320cbc03e86fb1462038c0848001103e279c4f28bf1140a0b54a1f875b00221e4424f871718a22034a2287e90852010a03ec1090002037c0718a7f170a2794502943f0f22279c5f882d50eb628dc82a871500fa2a0434481d680fb004453f8001093e01f208cc011103e279c4f28bf1140a0b54110875b0f221e4c5408689093e044e38a81d680fb297c53d8a8114ea16f403e40df950e04240008a7f146e037c37a83f512ce207c4f28a052309037e53f8a37021200045c289e5140a41542bb8a8081a70dac71e40bd8022084466581ce8137023c21f4069825e057a00dc01107ea3c7c0e78169090e169c06f400184262a1c53e8a7f0212000433986f7170a279c4f689e513522fc44dc8a050202006c52f8a7700a606cc1298a748037004408486f7170a2794502867313da26e40b5912513ce26a45f8810113de23b44aa89390002297c069801b065601a43ae8a7700a62bdc0d9890f06ea458c2d3811d0226046453d9443142e02f404d81410ff214cc13f8347030a30c20a0cc55127219cc4b68de303123f1c1a286d710b614da091c2b5014220844f389ed13ca25b44dc8b0518aa139c2728b3922c23e641cd81e1168e3f1c36b8e9d0f2a0632060c373108501b640f8b07288d00be008856506a900060848a7d150e29fc0178a5f0a621bdc5c289e713da27945f889b9140a2c1499a80010036048a017c06d0a6207e406081b1029600bc0fd86730dee191c15a881d13ce27944b684dd02470e7415a8a05160a39c47f78c0f024504fe2e3837a81d304bc81d80e9206d048e809861880c313742d990371bc6019c03040f78eb6516491487ee80d31bdc40e89e7135219cc5f8810113ca35f441e920906ea01a41ee88bf0a0a0aea036c13f00da07e40d88109029619cc37b80c10c8e14c440e89e713da27944dc8a05160a0e7c0b582b51ce23c1c809896d03c203da036c10900d9026600881c30372476c0fb406d94be01b404c8123033e2b52091ca7f01a629f204cca87103a279c4f28b05140a297c036853114fe000609180d31f1e469c15a839d1e0e0004729809880db04fc00884ef06ba510c036413f8a6204fc017c15703f203040d8814b03e6089437b8673056a149c40e89e713ca24e45028b0517c6)))) (q (q (ReplayFast.packedGroup 6 0x17dc65f409b8022206c4f38bf100020dac8658f35064a1dcc2d383da80332efc5f880e88003000400c809c80d7048404d401980024db4008806b0d0a000418681c7083a00646958717189e084c5bb8ae70eb63c341ec836b14ea16cc421919913f901ae000936d0022084c00c8d2b003a001ca2c814f00d600d44fe89f712e625fc4a380af0d9a02ac5ff800d0b0e02c445c81951e5e14347b083bc81630064695800117fe366417c8eb6815f0064695821328b2048453a8d0915be1502054ca910dee2a3a04dc0b1103502565198321143102361af83b506a605da03cc4ef0aa238ea00cc001003201e49b6809d00fb0044385948d012a38dc0964079950e042400c801100024db43858213013a0c34055814f0306005c5ff80e7232e530473f824114122fc416a81530eb6252a038c9ab0021014e94e8e6280330044000810926da027451b8a870032014c08a887080a7004404e829926d900660088001042602749b6830d00f215740388717038e10747d7940906520bd45bb875b06d608b40b8801900a501c6008800100f24db404e821300e2157418c8a5f14fe29f453a86f70ce6338c15a80cd085e279c4f28c3d0e4626a45f88a05016e14149c3808d0eb61ff403e40718022157423f85070d0a022495b8e99100249fc57683c70a8a0a9c3f385f70c4e195c32a80f700e101e6298821300f2026c0088001013a04549b6409b94ea000418c8a5f14fe29f453d86f719c616f463989e713ca0c3c3038a05160a03ca03cc011000202740a7936c80e30dac029405f876a062a029c88125f1011e5228321145500060008212807b13bc02340358b6606fa00cc5f70fb900060008709007a135c00c801d0f5a224c03888f300be1fc45cc83f304da0eac0a88c970995006601e84d70002042406980d5006a1d6c02980190206207c71e89e706d62fc441d80791502026c07780d6813700443848c4103a22a6a03cc011021200d43ad800101a6014c40f89e717e220ec2d389e5160a38f41b580d5020628dc38481b5047a0c2454381d5015e368c2fb87ff013615e2029c0350eb6034c0848053103e279c5f8823d1075014e008803d09ae034c06a80010e122c7c01a80790ae602a43ad810900a631040ee8171010a0e1c71e836b026a0b0421d40a98eb628dc08480a9047a041c41d40a9802238dc04281710ede1d6c1d68109000212241c383c9076a19bc3ef81eb1c323f2c71e40358022000438480d5163e034c084803d035a00d4081881f13ce02a4077876d21920f6455b800d047a0342077cbf1047a4ffa054c011021200040698035103e279450280d50206006401e81ad09ae1c240548053150e1a1c79280d903a2432473f802906860cc421d85f7087d00d6000803d01aa06b40698a3702121c2403c8035023a03660088687281100d6008803d0ae6000403c80d5035a034c26b8709026e1a1c792876d1de6077401483d9038204ec00680350b4e0346084881f13ce2efc0684035802205c4a568667006a0aa43f6929d233a03bc06c82e5026900d601a803108c904ee1a183310876020a09bca3702120476029823d27fe041e4fb8a87140a063a029d4590212207c4f38a8117e2014c41d40d581a60424083875b01aa207c4f38a8117e2047441d412d8022135c2b981830646005ca6084430922059a06ac011020e034c51b8109007a00043668727036a037471b948d175a207ca1f89e5160a0c2414292311ba2035454441078022034c084800100b2041ca2c881f13ce2a045f893ff023b08f406bc1090002034c01e80a900a5025600884d70e1215cc1918017187a465c0d38409012a52b406b4107821200f426b80010e121b3439381b501ba193c153881f13ca281473f85f7023a0d0c083411d821205d2083c64f054e1e9434784fd0ea61d4404a8ecf069a368c01487ff0a01034e008803d09ae000438480570aca390c93f811d025a034c10e81370032040c08383f120d2059a09bc011026e09c4139912e826f00448ed81ab0051034e0088001007a0474096805728b2135c38485651c8649fc51b810901820064081810718ea07c41f881370fda1b8c404851b01a605e209bc01109ae1c242b28e4324fe04ec008870923b604dc58e40c18022135c38485651c8649fc08481410fda1e4494e816f029a052c2d380c0829700442b28109005e199c0de85f7029644ba0a6c01102de159408491db0356199c01485f702b20af40a5c36b25f22a1a0a0c0110112135c38485651c8649fc7ba91db251604de154802f0ffe3272096c12d026e06b209dc26b04d2055209bc0110f4a1a3c26b87090aca390c3b98e371c561ffc6d181d908aa49aa096c0110aca0cac7158e37035904760088001007a135c38485651c8649fc0848bad023a1e4409191db03860a9c3f6826723f2156c6f78e788247004426b87090aca390c93f802f0d26079c19a85210ffe03b42928b1d083e318208ec109287e2a1a04ad29d250600da022c01109ae1c242b28e4324fe11fc195835d008a14a4715802f0792156c04c809503ce4a740d082a704ce0c12087c01109ae1c242b28e4324fe1e94087802f1cf2476c7ba91f90c9d043e008868f24fe079c29081b90ffe03b40d08235163903462868a7480a72a1c71e811f103e279c4f28a05137e297c1b98a7714ea014c26d80bf1a22) (q (ReplayFast.packedGroup 6 0x724008403f8382004201cc1c3002100de0e38010802f06e400840078006215c0008017112610b401b8abf10f60074695800726da487c5408a7f14fa29dc53a9361007202444f240078006001c00b403780221ddc3ff8893057e0224a21928b23f239d47ba8f6f10de301200bc213002204840008003003a34ac42b82bf28b200fc0438a5500e600d455f80c700d602f44fb86f5061a4db45ff89470936005c2c394c101c2244c52790cb006e0f949068239040602ca039c01100060074a2c8121000234ac15f807326da38f440f836b13ce44bc5f881a31c16005451c80751579021e01f8087000500fe0088003003a516409080011a560afc019807326da487c0a3820b1c7a00fc4f385ad06d626a455c90f3225d01ce0a78010806751642e1806a8007000c109401380220cbc07182bf0d12025c7f681130e2608a43a68172801f004404d83311af500260088323038e107406740038022000400180330ae6135c00781831b160022007c0110e2a060c34380d903ba3c948658029010a0b0400780130f4a1afa009c0110d0e3c94865871501b21afc008876f0d123fb42538ed680130044004800303064db402e8109017202a440e4009950e00440008003006600240c18d8b0025002638a868701b2002401ec3430045004e00881090006060c000936d103a2794502803309ae15cc38a82bf0026217c43087910bee122462087ed02ba0aa4146863f0052051419f82e51e4a028c9c340138022000c0c1805d000200cc084936d103a29d44f38bbf17e200f453b8401014a279454584db146227b445980b90746232c05f88bb1236092c009834303fa008c17e80090ce211ba01ec01109ae15cc38a83a7065e122418987fd1e4a5024014403380220004001803d03064db402e8109006500f600880e303060afc01e876f0d12026c04b8e8902260cc4a5687db245100f600880e30e2a060c15f800910061a2c3468117087a088c78b86bf233a383c8658db304a21282004c0110e2a3c94a0490cb005203e404282c10d7d000e10980030012042401e8073150e4db4058823d035e365a058d36d243e051c11e89e713ca304c1058a0514fa4db48b18949177e1d9c097825d00020ccc53a8a7f06f6137432f8f8f043e046c08886130a26162c1498af680e70044004803d000615cc04480b100e62a1a058c0110112002400184d70ae6000415f87090282390c05891db0bba47e44ba81ad0fda1fcc0de9459253a198c32b80c101f646741cb8160816300440448573057e06aca2189cd219625d43ff917907f101ce008936d0212000415f814713ce27945f88a0500e6169c8ed85e10bba4ffc1bf823706c23aa446f836726064ed4082845480e7000401789dd0c1a0a7201ec003001204249b6881f13ce2fc40008073007a02c441d93ff0eb606b2058d36d103e279c5f889a90002169c01194591c7a010c053c3cb14f9010ea2c8a7d00862a0201ec01126da207c4f38bf10002487c0538bf527fe0dac04b803d0045029e097921f26da207c4f389a917e2000419985a7004629f4a2c8d0914ea444c6b28101027d008e00882bf012e026c011403d814e10c2001ca8701c6002408480b126da000c01e8709017a1d6ca2c868f008100f608480b9243e0462001d36d00020ccc05a86cd007a085c40f89e713ca27bc4a48a0518aa267c1038359050e127453d800314ed02d69b680b9028e135453d40b181c60024084800100e64db405581e30e1238f4057881f13ce26a45f8883b25ea493402186fd01ca28ca021c12f0cea20ec08f80010666444c02140aba6da487c53a808d28b2453c53d408d8002026c038407d817629ea039c01101120cac2b683c50a56109421383e7005225d40de843d04450026109807300120424046807d0b8502360088001057e11fc04640a98102279a046c0b9023101ce0048109150e00440a780730162137453e86f7042a02ac53d85fd011a51649478e57150225f4504844b095e29da046c7a50d1e1c9c2fe80c3092625f45048aab14ed01ce05c80cd01610026004821280cb004415f8f33012e026c1a1802386621104032834d00e500260088001057e02dc23f83230212005c391807d0ae6135ca468c3d2982110c01483c706860e440658023016a3a04046800925b206e406d82ed00c60dac543801128b21c8c00b857309ae110c1ec807d00020afc23f80d1015204ac26d8511186620f2011c3a70045034603e8d090e46005c2b984d708860f6461e83fb1036279c4d486ad158a4c845db40cb80221c8c191801729825234014807d005a025c04680b48137004404b80d080e30044084881b13ca28140008097057e0cc404d84311bf235241cb8c1107622d9c0b9815b0f2201c205bca8700221c8c19180172982053c071800102120afc05b80b1015e170c05580e7232e090c754836b064a27dc5ff8a7714f6032c53e40af8022000404b80d10022000404b8109057e0cc405784311bf2352460883b102e6056c3a680718e9e0d443a380710a3902de08480b11036279c5f880b728b2479453d40b78022000404b80b701a308fc730869721961dcc2a540b78022000404b8109029e0c8c15f8331013637e46a48c11076205440b9815b06a221b2058c011029e29d2057c01100020dac86584d30002025c3b9834d07b61fa40b985a70f22) (ReplayFast.packedGroup 6 0x40028131005b00dc38b8137015a3104015c08b01a1009600286890ede35bc53a401f903a279c5f88bbf00020ccc2d984dd207603346be8f5518ba11f4063401b8036001200ac03d014602a404b8149007900161098015003e34ac0028001003a21eca2c806a802b007c695800500060004054801d0f5a21eca2c812126a602744f389e51afa26a45f889bf0b5a20f400a8abd06d6035c33a90e50206068c0fa849b0e1602cc02e819701dd007e084801e804702a46fc805f087d00862058566803f007ca2c8d6500064d4c4f38bf11352010c00fc01f010a0084002801f1036279c5f880010d1e1e941a7809b007a038c0f1883b00e20912010c01f010e037400080650119007e00c80010152001400487270d9a000c06e935302ea279200cc001009200ca006c0ff0e12483c07e89af081210f2004c68f102a13bc088811c800b007c00180050002002400c801d1d3621fc695842d001a027c410401f8006001400080090032007474d810302422a045188a7d0eee03b403a81a301810066004801d28b20014001800100123a6c0a389e717e220f44f688b31a56082c2dc85b70666007c06d8a3b158a077c89f40098042425c0048d0928b20004199881b1aca279c4d48bf1137e4ffc2db85b90031008600280090042008c84b80608047000c04a8a9902722a42010c32b00123424a2c800500063a6c41089e713da26a44dc80250d5a0f6400f815706ba008200fc82113ce26a45f88d0928b200140008333041635940809113023e036a004c01f005a008c0158881001100ae0018005153229145668ad51456011c55485b327060a0c19e867307be0f74037806713ce27b44f2906d135222cc4dc8c550d5e41bc82c860b00562bda004c003103600244f28a1915322a2462a81928047000404b8055004601dc1a1402d803e0424043802c810b0424043402d8002025c02a802d00ef028c11b80e680ab2a1c00f80050155007e00080050212007c042803381520cac0928097018600cc073401f8002001405484ef003e15440748e37009a01dc2d38d69022e1a5c02a823f1fda0224754401f8002007c0788077800a000c08181091d360004054820b22c61d6c1b5812d217e3aa4019d179019d007e27780a9024a025c0618df901ce031411b8262800b001403b80030002026404e8d2b006602a43bb87fd1026208400f809f93ca315453f8a8114ea037c53b4099803a01de03b8109000a018453a40778212001403b8087801229d203bc001000a019404d8071150d0186684945900020ccc40d8d6513ce26a45f889bf27fe171c2e280188013206c4f38bf10b66002441d401981b604041278ac5159a2b1c9909312801313742d980010666206c5fa8d7713ce097423e8018800b000c00480051a5629fc53b8a17003a138c18c8a81104202844f389ed13ca018434189b918aa0ae41c991a1013e3f1a02ec5b90b6e1abc08080e5030205fc45c84e30afe1cfc5514005801201740fa80871a1204242818003013a4d4c6be89e713da27944d48bf1137220f408f8a7d2226040435780e502fa060445c80050c8e01dc271818715510016084800326a6279c4d48bf1013a35f46848a7b0b8229f46be883d023e140c080812f0d5e230c072894f000a0f82043c10900120214024400980ba0004004808710fe10b2043c003000202744098d2b1afa16b43bb8a7a80130424277805d00060024684809914fa02746be80b90b5a021a05ccd7d103a169c4f380eb0a490266684853100ba140c0fa800326a602744f38d7d14fa2fc441e811f13521abc080911301ca22ac276818112d9002602e81f5000600040049353013a279c4d48bf1107a29f46be85b90b6e16b42d384ef025e0f6429280878aa229ea02ed45900ba0074084405da8b20074034805c810b206c040c9e518aa0202034c0030139017602e881d13ca3154034808180062a1c50b819314ed01a602e8a7f0002516406a800128b213bc40e89e5140a27b44dc8c1313ce1d6c0548a8714fa3e3c3b486730102315c08585b90052458c1b5806914f615445768099016a00040548087026a1ff4389823f01de0fac22c83ef19fe0f5a040c613074a218202ed45900930cac00080030152019406a8125012e030c0148363011610947ee4009865602a406a8125012e030c0148df903a5001e054832b1011000e1098001000e000c00e800911261ddc3fe857309ae04ec7928c41018602140b881070cde049c05f40098002000c054800700124db469580b90242207c4f3808100ba001a008c049002104be097850a80b7016c008413b82ca004209bc4c1002104d62c18010825b1554008412b8902004208ecb6d0021046e24f8010823311cc008411786aa004208ac2330021044e2ad80108223202c00841078582004207dca9b002103e6363801081ef129c00840f39996004203fc07f002103be73c801081d338ac00840e78862004202cc05900210396097941681c33cf400840db825e0dea06bc9c700210356799801081a74f3400840d192ea0042067c1550021032e8248010818f04bc90d40c3a1960042060d0cd002102fe7d880108177352400840b797820042045c08b002102160428010816b0bb400840b385e60042058c2ef002102a615f801081470dfc008409187020042044c2eb0021021e174801080e7))) (q (q (ReplayFast.packedGroup 5 0x452018c0051b16006c69580310b6600ce00d8d2b09ba004c0008003013a00b401b80a9004e02cc031808f141e37e443f81210eee135c5cc811480630004009802d14e9006e10980050036362a011c0050dea000c000868901ee1dbc7928e89018600a408180fa803f000c0008015000a1bd40548063011e007c011805b09b2076c07c401f8112009a00dc031002600dc0848003000202a4013809d0166018c00f801b09ba283a00dc01b14e9007e0098001015200dc01380b3003e000c04e80310236006c00286f50b4e16cc54c84351b622a242ac80330d1a131c0f28623025100ce0098037000a1bd401380f907d2135c00080a90166046c03f804f1882051449b82a706961f1401d40318026006c00f8001023600dc00286f5000602a426b8027016603e4031808f1bf202ec018930306861f14274403187b2042400d80032936279c5df8a75172e020a013c0050dea000405180910289007e001801b002600dc08480050dea0004054949b13ce2efc5f88a75003e20fc1b580b31e5a03e200fd2e90037004c0028001005a362a009c5c30009003e001809d02120322002c21300060004007809d002634ac00280a91042279c5df801b126204aa00dc00f00260004002836b0186006c3bb87fd1e49006e0078d2b006a3cd2009c0130002003c002802d003e030c3c1801b0bba1ddc3fe81188037001400080c307ee0dac001809d0242006c8b1880301e6337a00fc001000a003c0018103004e34ac054812b019e022c01f801f00b60ea4028401f9a5602a41b08363048601440188104803700140008f250185004e00e800f84260424034801b001e007c53a400f950e003c00280130066001400080a900f620744f788ed13ca279c5f88bbf0082191c0018a05000202a453a8a81142e29dc5458401014a095c33088f7107a04f41b5803d20c90106012881c8067000c00080a90dfe00b477480d90206030c014808b0161006e00780570009004e002881d001e006c00980808037006c000402580fa29d200dc6870dfe046c3b7801501c60102009c001000602a455b80090376040c065400f803600cc00d8003002620744f38bf1177e001400080a900960094007401380362074002801300672a1c019881c807b018c095403393ca28144f689b913ce29fc54093870cf633840b583a50349004e4f38bf1177e000c00080a90236013407084fb0026009681d836b16ea04aa009c76f0d123fb408d8097002a004c062822902e61214061401b94ea2a1c002801b004a07bc40e8c1713c9006e0028003000229d4016801b0206009c01984ef0aa203a403c4027804e01cc06040338006) (ReplayFast.packedGroup 4 0x40038d2b10f600740909459013a02f40008013000e000c00e809d28b221ec0908811093602a407a880902261af471e85a706d6045c29680b10166106c1029374800f001c004800b0212000c04e823d0d79002e0048013036a042400180812935002600494590212000c003809d0d7a38f42d3836b001629d4001809d0d7a1714a4d89e7137e516471e811f00261b34000833314fa285c53b8a8101b6028426d8675049e1a0c806904104350036001810929360094122400b8026001437a8001102a0cbc0cd840f003603fc029843c8013001437a800101ba005407180ae800f002c00381090006027435e8013000202a4004800c8017001c2d381090026001437a80030002002c006800f0aca135c01781231c861a4c00b81e70f5e114c049806d0f9212540158028801b000c009809d021e0322003c1090006006404e86bd003251642d38003013a0cac0848013000a1bd400080a9008a038c71e836b003603fc94e80070a5202c4059852d085208343f840078656004c00081130116001c0068039002e00a4010843c801b004c00080ff253a001437a80a9016a003437382090265006e0548df90176304421f4013800a000c00080a90026006c695803103f21bec0a1802d006e07ec01380b30066023c2d48df903e62e643bb889309ae)) (q (ReplayFast.packedGroup 2 0x4a002c007014e0012003c013000a1bd400180010152001c34380d9006e0164016811b16ee1e0c04880d1011e002424d8912801300040038109002601643ad80032936279c5f8883b177e00dc3c180d100c602a434380050dea2ddc06980b707b200b41f4807f033600344318a750396007a003c0130006) (ReplayFast.packedGroup 1 0x434109800b000a004c3438f250002030c004800700060042005c005000e008a004c00500ae)))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok2458783 : (runProg 6 (evenMask 217) (s2458783,get4 s2458783 0) p2458783).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit123444.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H3_R1_H4_R1_H4_R1_H1_R1_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1_H2_R1.H1 := by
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
  have Z141 := (m.sepC 3 (by decide))
  have Z163 := (m.lowC 3 0 [2, 1, 7, 11, 35] (by decide))
  have Z164 := (m.lowC 3 0 [2, 1, 7, 19, 35] (by decide))
  have Z187 := (m.upC 3 1 [11, 19, 35] (by decide))
  have Z188 := (m.lowC 3 1 [2, 1, 7, 11, 19] (by decide))
  have Z247 := (m.pinC 5 0 (by decide))
  have Z248 := (m.pinC 5 1 (by decide))
  have Z261 := (m.upC 5 0 [13, 21] (by decide))
  have Z262 := (m.upC 5 0 [13, 37] (by decide))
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
  have Z386 := (m.upC 8 0 [12, 0, 40] (by decide))
  have Z391 := (m.lowC 8 0 [9, 10, 12, 24, 40] (by decide))
  have Z396 := (m.upC 8 1 [9, 10, 0] (by decide))
  have Z399 := (m.upC 8 1 [9, 12, 0] (by decide))
  have Z402 := (m.upC 8 1 [9, 0, 24] (by decide))
  have Z403 := (m.upC 8 1 [9, 0, 40] (by decide))
  have Z405 := (m.upC 8 1 [10, 12, 0] (by decide))
  have Z408 := (m.upC 8 1 [10, 0, 24] (by decide))
  have Z409 := (m.upC 8 1 [10, 0, 40] (by decide))
  have Z411 := (m.upC 8 1 [12, 0, 24] (by decide))
  have Z412 := (m.upC 8 1 [12, 0, 40] (by decide))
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
  have Z477 := (m.upC 10 0 [11, 8, 26] (by decide))
  have Z478 := (m.upC 10 0 [11, 8, 42] (by decide))
  have Z480 := (m.upC 10 0 [11, 14, 26] (by decide))
  have Z481 := (m.upC 10 0 [11, 14, 42] (by decide))
  have Z484 := (m.upC 10 0 [11, 26, 42] (by decide))
  have Z490 := (m.upC 10 0 [8, 26, 42] (by decide))
  have Z493 := (m.upC 10 0 [14, 26, 42] (by decide))
  have Z496 := (m.lowC 10 0 [11, 8, 14, 2, 42] (by decide))
  have Z501 := (m.upC 10 1 [11, 8, 14] (by decide))
  have Z504 := (m.upC 10 1 [11, 8, 42] (by decide))
  have Z507 := (m.upC 10 1 [11, 14, 42] (by decide))
  have Z513 := (m.upC 10 1 [8, 14, 42] (by decide))
  have Z521 := (m.lowC 10 1 [11, 8, 14, 2, 26] (by decide))
  have Z524 := (m.lowC 10 1 [11, 8, 2, 26, 42] (by decide))
  have Z525 := (m.lowC 10 1 [11, 14, 2, 26, 42] (by decide))
  have Z526 := (m.lowC 10 1 [8, 14, 2, 26, 42] (by decide))
  have Z527 := (m.sepC 11 (by decide))
  have Z528 := (m.upC 11 0 [10, 9, 15] (by decide))
  have Z550 := (m.lowC 11 0 [10, 9, 15, 27, 43] (by decide))
  have Z551 := (m.lowC 11 0 [10, 9, 3, 27, 43] (by decide))
  have Z553 := (m.lowC 11 0 [9, 15, 3, 27, 43] (by decide))
  have Z554 := (m.upC 11 1 [10, 9, 15] (by decide))
  have Z556 := (m.upC 11 1 [10, 9, 27] (by decide))
  have Z561 := (m.upC 11 1 [10, 3, 27] (by decide))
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
  have Z586 := (m.upC 12 0 [13, 8, 28] (by decide))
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
  have Z746 := (m.upC 15 0 [14, 11, 47] (by decide))
  have Z752 := (m.upC 15 0 [13, 11, 47] (by decide))
  have Z760 := (m.lowC 15 0 [14, 13, 11, 7, 31] (by decide))
  have Z763 := (m.lowC 15 0 [14, 13, 7, 31, 47] (by decide))
  have Z769 := (m.upC 15 1 [14, 13, 47] (by decide))
  have Z772 := (m.upC 15 1 [14, 11, 47] (by decide))
  have Z778 := (m.upC 15 1 [13, 11, 47] (by decide))
  have Z786 := (m.lowC 15 1 [14, 13, 11, 7, 31] (by decide))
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
  have Z925 := (m.upC 18 1 [19, 16, 22] (by decide))
  have Z928 := (m.upC 18 1 [19, 16, 50] (by decide))
  have Z931 := (m.upC 18 1 [19, 22, 50] (by decide))
  have Z937 := (m.upC 18 1 [16, 22, 50] (by decide))
  have Z945 := (m.lowC 18 1 [19, 16, 22, 26, 2] (by decide))
  have Z948 := (m.lowC 18 1 [19, 16, 26, 2, 50] (by decide))
  have Z949 := (m.lowC 18 1 [19, 22, 26, 2, 50] (by decide))
  have Z950 := (m.lowC 18 1 [16, 22, 26, 2, 50] (by decide))
  have Z951 := (m.sepC 19 (by decide))
  have Z954 := (m.upC 19 0 [18, 17, 3] (by decide))
  have Z972 := (m.lowC 19 0 [18, 17, 23, 27, 3] (by decide))
  have Z973 := (m.lowC 19 0 [18, 17, 23, 27, 51] (by decide))
  have Z975 := (m.lowC 19 0 [18, 17, 27, 3, 51] (by decide))
  have Z976 := (m.lowC 19 0 [18, 23, 27, 3, 51] (by decide))
  have Z977 := (m.lowC 19 0 [17, 23, 27, 3, 51] (by decide))
  have Z978 := (m.upC 19 1 [18, 17, 23] (by decide))
  have Z979 := (m.upC 19 1 [18, 17, 27] (by decide))
  have Z980 := (m.upC 19 1 [18, 17, 3] (by decide))
  have Z982 := (m.upC 19 1 [18, 23, 27] (by decide))
  have Z985 := (m.upC 19 1 [18, 27, 3] (by decide))
  have Z988 := (m.upC 19 1 [17, 23, 27] (by decide))
  have Z989 := (m.upC 19 1 [17, 23, 3] (by decide))
  have Z991 := (m.upC 19 1 [17, 27, 3] (by decide))
  have Z992 := (m.upC 19 1 [17, 27, 51] (by decide))
  have Z994 := (m.upC 19 1 [23, 27, 3] (by decide))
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
  have Z1055 := (m.lowC 20 1 [21, 16, 28, 4, 52] (by decide))
  have Z1056 := (m.lowC 20 1 [22, 16, 28, 4, 52] (by decide))
  have Z1057 := (m.sepC 21 (by decide))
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
  have Z1164 := (m.upC 23 0 [22, 21, 19] (by decide))
  have Z1187 := (m.lowC 23 0 [22, 21, 31, 7, 55] (by decide))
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
  have Z1249 := (m.upC 24 1 [25, 28, 56] (by decide))
  have Z1251 := (m.upC 24 1 [25, 16, 56] (by decide))
  have Z1252 := (m.upC 24 1 [25, 8, 56] (by decide))
  have Z1260 := (m.upC 24 1 [28, 16, 56] (by decide))
  have Z1261 := (m.upC 24 1 [28, 8, 56] (by decide))
  have Z1263 := (m.lowC 24 1 [25, 26, 28, 16, 8] (by decide))
  have Z1269 := (m.sepC 25 (by decide))
  have Z1270 := (m.upC 25 0 [24, 27, 29] (by decide))
  have Z1274 := (m.upC 25 0 [24, 29, 17] (by decide))
  have Z1275 := (m.upC 25 0 [24, 29, 9] (by decide))
  have Z1277 := (m.upC 25 0 [24, 17, 9] (by decide))
  have Z1286 := (m.upC 25 0 [29, 17, 9] (by decide))
  have Z1291 := (m.lowC 25 0 [24, 27, 29, 17, 57] (by decide))
  have Z1292 := (m.lowC 25 0 [24, 27, 29, 9, 57] (by decide))
  have Z1293 := (m.lowC 25 0 [24, 27, 17, 9, 57] (by decide))
  have Z1294 := (m.lowC 25 0 [24, 29, 17, 9, 57] (by decide))
  have Z1295 := (m.lowC 25 0 [27, 29, 17, 9, 57] (by decide))
  have Z1297 := (m.upC 25 1 [24, 27, 17] (by decide))
  have Z1298 := (m.upC 25 1 [24, 27, 9] (by decide))
  have Z1306 := (m.upC 25 1 [27, 29, 17] (by decide))
  have Z1307 := (m.upC 25 1 [27, 29, 9] (by decide))
  have Z1309 := (m.upC 25 1 [27, 17, 9] (by decide))
  have Z1312 := (m.upC 25 1 [29, 17, 9] (by decide))
  have Z1317 := (m.lowC 25 1 [24, 27, 29, 17, 57] (by decide))
  have Z1318 := (m.lowC 25 1 [24, 27, 29, 9, 57] (by decide))
  have Z1319 := (m.lowC 25 1 [24, 27, 17, 9, 57] (by decide))
  have Z1320 := (m.lowC 25 1 [24, 29, 17, 9, 57] (by decide))
  have Z1321 := (m.lowC 25 1 [27, 29, 17, 9, 57] (by decide))
  have Z1323 := (m.upC 26 0 [27, 24, 30] (by decide))
  have Z1325 := (m.upC 26 0 [27, 24, 10] (by decide))
  have Z1328 := (m.upC 26 0 [27, 30, 10] (by decide))
  have Z1333 := (m.upC 26 0 [24, 30, 18] (by decide))
  have Z1334 := (m.upC 26 0 [24, 30, 10] (by decide))
  have Z1336 := (m.upC 26 0 [24, 18, 10] (by decide))
  have Z1344 := (m.lowC 26 0 [27, 24, 30, 18, 58] (by decide))
  have Z1345 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1346 := (m.lowC 26 0 [27, 24, 18, 10, 58] (by decide))
  have Z1347 := (m.lowC 26 0 [27, 30, 18, 10, 58] (by decide))
  have Z1348 := (m.lowC 26 0 [24, 30, 18, 10, 58] (by decide))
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
  have Z1415 := (m.upC 27 1 [25, 19, 11] (by decide))
  have Z1416 := (m.upC 27 1 [25, 19, 59] (by decide))
  have Z1417 := (m.upC 27 1 [25, 11, 59] (by decide))
  have Z1421 := (m.upC 27 1 [19, 11, 59] (by decide))
  have Z1422 := (m.lowC 27 1 [26, 25, 31, 19, 11] (by decide))
  have Z1423 := (m.lowC 27 1 [26, 25, 31, 19, 59] (by decide))
  have Z1424 := (m.lowC 27 1 [26, 25, 31, 11, 59] (by decide))
  have Z1426 := (m.lowC 27 1 [26, 31, 19, 11, 59] (by decide))
  have Z1428 := (m.sepC 28 (by decide))
  have Z1430 := (m.upC 28 0 [29, 30, 20] (by decide))
  have Z1431 := (m.upC 28 0 [29, 30, 12] (by decide))
  have Z1433 := (m.upC 28 0 [29, 24, 20] (by decide))
  have Z1434 := (m.upC 28 0 [29, 24, 12] (by decide))
  have Z1440 := (m.upC 28 0 [30, 24, 12] (by decide))
  have Z1445 := (m.upC 28 0 [24, 20, 12] (by decide))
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
  have Z1486 := (m.upC 29 0 [28, 25, 21] (by decide))
  have Z1487 := (m.upC 29 0 [28, 25, 13] (by decide))
  have Z1488 := (m.upC 29 0 [28, 25, 61] (by decide))
  have Z1490 := (m.upC 29 0 [28, 21, 61] (by decide))
  have Z1491 := (m.upC 29 0 [28, 13, 61] (by decide))
  have Z1499 := (m.upC 29 0 [25, 21, 61] (by decide))
  have Z1500 := (m.upC 29 0 [25, 13, 61] (by decide))
  have Z1502 := (m.lowC 29 0 [28, 31, 25, 21, 13] (by decide))
  have Z1505 := (m.lowC 29 0 [28, 31, 21, 13, 61] (by decide))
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
  have Z1586 := (m.lowC 30 1 [28, 26, 22, 14, 62] (by decide))
  have Z1640 := (m.sepC 32 (by decide))
  have Z1644 := (m.upC 32 0 [33, 34, 0] (by decide))
  have Z1647 := (m.upC 32 0 [33, 36, 0] (by decide))
  have Z1649 := (m.upC 32 0 [33, 40, 0] (by decide))
  have Z1650 := (m.upC 32 0 [33, 48, 0] (by decide))
  have Z1653 := (m.upC 32 0 [34, 36, 0] (by decide))
  have Z1656 := (m.upC 32 0 [34, 48, 0] (by decide))
  have Z1659 := (m.upC 32 0 [36, 48, 0] (by decide))
  have Z1661 := (m.lowC 32 0 [33, 34, 36, 40, 48] (by decide))
  have Z1670 := (m.upC 32 1 [33, 34, 0] (by decide))
  have Z1673 := (m.upC 32 1 [33, 36, 0] (by decide))
  have Z1676 := (m.upC 32 1 [33, 48, 0] (by decide))
  have Z1679 := (m.upC 32 1 [34, 36, 0] (by decide))
  have Z1681 := (m.upC 32 1 [34, 40, 0] (by decide))
  have Z1682 := (m.upC 32 1 [34, 48, 0] (by decide))
  have Z1684 := (m.upC 32 1 [36, 40, 0] (by decide))
  have Z1685 := (m.upC 32 1 [36, 48, 0] (by decide))
  have Z1687 := (m.lowC 32 1 [33, 34, 36, 40, 48] (by decide))
  have Z1693 := (m.sepC 33 (by decide))
  have Z1698 := (m.upC 33 0 [32, 37, 41] (by decide))
  have Z1701 := (m.upC 33 0 [32, 41, 49] (by decide))
  have Z1710 := (m.upC 33 0 [37, 41, 49] (by decide))
  have Z1715 := (m.lowC 33 0 [32, 35, 37, 41, 1] (by decide))
  have Z1716 := (m.lowC 33 0 [32, 35, 37, 49, 1] (by decide))
  have Z1720 := (m.upC 33 1 [32, 35, 37] (by decide))
  have Z1721 := (m.upC 33 1 [32, 35, 41] (by decide))
  have Z1722 := (m.upC 33 1 [32, 35, 49] (by decide))
  have Z1724 := (m.upC 33 1 [32, 37, 41] (by decide))
  have Z1725 := (m.upC 33 1 [32, 37, 49] (by decide))
  have Z1727 := (m.upC 33 1 [32, 41, 49] (by decide))
  have Z1730 := (m.upC 33 1 [35, 37, 41] (by decide))
  have Z1731 := (m.upC 33 1 [35, 37, 49] (by decide))
  have Z1733 := (m.upC 33 1 [35, 41, 49] (by decide))
  have Z1736 := (m.upC 33 1 [37, 41, 49] (by decide))
  have Z1744 := (m.lowC 33 1 [32, 37, 41, 49, 1] (by decide))
  have Z1746 := (m.sepC 34 (by decide))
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
  have Z1784 := (m.upC 34 1 [32, 38, 50] (by decide))
  have Z1786 := (m.upC 34 1 [32, 42, 50] (by decide))
  have Z1789 := (m.upC 34 1 [38, 42, 50] (by decide))
  have Z1798 := (m.lowC 34 1 [32, 38, 42, 50, 2] (by decide))
  have Z1799 := (m.sepC 35 (by decide))
  have Z1826 := (m.upC 35 1 [34, 33, 39] (by decide))
  have Z1827 := (m.upC 35 1 [34, 33, 43] (by decide))
  have Z1828 := (m.upC 35 1 [34, 33, 51] (by decide))
  have Z1829 := (m.upC 35 1 [34, 33, 3] (by decide))
  have Z1830 := (m.upC 35 1 [34, 39, 43] (by decide))
  have Z1832 := (m.upC 35 1 [34, 39, 3] (by decide))
  have Z1833 := (m.upC 35 1 [34, 43, 51] (by decide))
  have Z1834 := (m.upC 35 1 [34, 43, 3] (by decide))
  have Z1836 := (m.upC 35 1 [33, 39, 43] (by decide))
  have Z1837 := (m.upC 35 1 [33, 39, 51] (by decide))
  have Z1838 := (m.upC 35 1 [33, 39, 3] (by decide))
  have Z1839 := (m.upC 35 1 [33, 43, 51] (by decide))
  have Z1840 := (m.upC 35 1 [33, 43, 3] (by decide))
  have Z1841 := (m.upC 35 1 [33, 51, 3] (by decide))
  have Z1842 := (m.upC 35 1 [39, 43, 51] (by decide))
  have Z1843 := (m.upC 35 1 [39, 43, 3] (by decide))
  have Z1846 := (m.lowC 35 1 [34, 33, 39, 43, 51] (by decide))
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
  have Z1904 := (m.lowC 36 1 [38, 32, 44, 52, 4] (by decide))
  have Z1905 := (m.sepC 37 (by decide))
  have Z1909 := (m.upC 37 0 [36, 39, 5] (by decide))
  have Z1912 := (m.upC 37 0 [36, 33, 5] (by decide))
  have Z1914 := (m.upC 37 0 [36, 45, 5] (by decide))
  have Z1915 := (m.upC 37 0 [36, 53, 5] (by decide))
  have Z1918 := (m.upC 37 0 [39, 33, 5] (by decide))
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
  have Z2034 := (m.lowC 39 0 [38, 37, 35, 55, 7] (by decide))
  have Z2038 := (m.upC 39 1 [38, 37, 35] (by decide))
  have Z2040 := (m.upC 39 1 [38, 37, 55] (by decide))
  have Z2042 := (m.upC 39 1 [38, 35, 47] (by decide))
  have Z2043 := (m.upC 39 1 [38, 35, 55] (by decide))
  have Z2045 := (m.upC 39 1 [38, 47, 55] (by decide))
  have Z2048 := (m.upC 39 1 [37, 35, 47] (by decide))
  have Z2049 := (m.upC 39 1 [37, 35, 55] (by decide))
  have Z2051 := (m.upC 39 1 [37, 47, 55] (by decide))
  have Z2054 := (m.upC 39 1 [35, 47, 55] (by decide))
  have Z2064 := (m.sepC 40 (by decide))
  have Z2067 := (m.upC 40 0 [41, 42, 56] (by decide))
  have Z2070 := (m.upC 40 0 [41, 44, 56] (by decide))
  have Z2072 := (m.upC 40 0 [41, 32, 56] (by decide))
  have Z2074 := (m.upC 40 0 [41, 56, 8] (by decide))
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
  have Z2112 := (m.lowC 40 1 [41, 42, 44, 32, 8] (by decide))
  have Z2117 := (m.sepC 41 (by decide))
  have Z2122 := (m.upC 41 0 [40, 45, 33] (by decide))
  have Z2124 := (m.upC 41 0 [40, 45, 9] (by decide))
  have Z2126 := (m.upC 41 0 [40, 33, 9] (by decide))
  have Z2135 := (m.upC 41 0 [45, 33, 9] (by decide))
  have Z2138 := (m.lowC 41 0 [40, 43, 45, 33, 57] (by decide))
  have Z2140 := (m.lowC 41 0 [40, 43, 45, 57, 9] (by decide))
  have Z2141 := (m.lowC 41 0 [40, 43, 33, 57, 9] (by decide))
  have Z2142 := (m.lowC 41 0 [40, 45, 33, 57, 9] (by decide))
  have Z2143 := (m.lowC 41 0 [43, 45, 33, 57, 9] (by decide))
  have Z2147 := (m.upC 41 1 [40, 43, 9] (by decide))
  have Z2150 := (m.upC 41 1 [40, 45, 9] (by decide))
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
  have Z2185 := (m.upC 42 0 [40, 34, 10] (by decide))
  have Z2188 := (m.upC 42 0 [46, 34, 10] (by decide))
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
  have Z2272 := (m.lowC 43 1 [42, 41, 47, 59, 11] (by decide))
  have Z2276 := (m.sepC 44 (by decide))
  have Z2280 := (m.upC 44 0 [45, 46, 12] (by decide))
  have Z2281 := (m.upC 44 0 [45, 40, 36] (by decide))
  have Z2283 := (m.upC 44 0 [45, 40, 12] (by decide))
  have Z2294 := (m.upC 44 0 [40, 36, 12] (by decide))
  have Z2297 := (m.lowC 44 0 [45, 46, 40, 36, 60] (by decide))
  have Z2299 := (m.lowC 44 0 [45, 46, 40, 60, 12] (by decide))
  have Z2300 := (m.lowC 44 0 [45, 46, 36, 60, 12] (by decide))
  have Z2301 := (m.lowC 44 0 [45, 40, 36, 60, 12] (by decide))
  have Z2302 := (m.lowC 44 0 [46, 40, 36, 60, 12] (by decide))
  have Z2303 := (m.upC 44 1 [45, 46, 40] (by decide))
  have Z2304 := (m.upC 44 1 [45, 46, 36] (by decide))
  have Z2306 := (m.upC 44 1 [45, 46, 12] (by decide))
  have Z2311 := (m.upC 44 1 [45, 36, 12] (by decide))
  have Z2313 := (m.upC 44 1 [46, 40, 36] (by decide))
  have Z2315 := (m.upC 44 1 [46, 40, 12] (by decide))
  have Z2317 := (m.upC 44 1 [46, 36, 12] (by decide))
  have Z2323 := (m.lowC 44 1 [45, 46, 40, 36, 60] (by decide))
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
  have Z2351 := (m.lowC 45 0 [44, 47, 41, 37, 13] (by decide))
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
  have Z2429 := (m.lowC 46 1 [47, 44, 42, 38, 62] (by decide))
  have Z2430 := (m.lowC 46 1 [47, 44, 42, 38, 14] (by decide))
  have Z2431 := (m.lowC 46 1 [47, 44, 42, 62, 14] (by decide))
  have Z2432 := (m.lowC 46 1 [47, 44, 38, 62, 14] (by decide))
  have Z2433 := (m.lowC 46 1 [47, 42, 38, 62, 14] (by decide))
  have Z2434 := (m.lowC 46 1 [44, 42, 38, 62, 14] (by decide))
  have Z2435 := (m.sepC 47 (by decide))
  have Z2439 := (m.upC 47 0 [46, 45, 15] (by decide))
  have Z2456 := (m.lowC 47 0 [46, 45, 43, 39, 63] (by decide))
  have Z2458 := (m.lowC 47 0 [46, 45, 43, 63, 15] (by decide))
  have Z2459 := (m.lowC 47 0 [46, 45, 39, 63, 15] (by decide))
  have Z2460 := (m.lowC 47 0 [46, 43, 39, 63, 15] (by decide))
  have Z2461 := (m.lowC 47 0 [45, 43, 39, 63, 15] (by decide))
  have Z2463 := (m.upC 47 1 [46, 45, 39] (by decide))
  have Z2464 := (m.upC 47 1 [46, 45, 63] (by decide))
  have Z2466 := (m.upC 47 1 [46, 43, 39] (by decide))
  have Z2467 := (m.upC 47 1 [46, 43, 63] (by decide))
  have Z2468 := (m.upC 47 1 [46, 43, 15] (by decide))
  have Z2469 := (m.upC 47 1 [46, 39, 63] (by decide))
  have Z2472 := (m.upC 47 1 [45, 43, 39] (by decide))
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
  have Z2544 := (m.upC 49 0 [48, 51, 33] (by decide))
  have Z2545 := (m.upC 49 0 [48, 51, 17] (by decide))
  have Z2547 := (m.upC 49 0 [48, 53, 33] (by decide))
  have Z2548 := (m.upC 49 0 [48, 53, 17] (by decide))
  have Z2551 := (m.upC 49 0 [48, 33, 17] (by decide))
  have Z2553 := (m.upC 49 0 [51, 53, 33] (by decide))
  have Z2554 := (m.upC 49 0 [51, 53, 17] (by decide))
  have Z2557 := (m.upC 49 0 [51, 33, 17] (by decide))
  have Z2562 := (m.lowC 49 0 [48, 51, 53, 57, 33] (by decide))
  have Z2563 := (m.lowC 49 0 [48, 51, 53, 57, 17] (by decide))
  have Z2565 := (m.lowC 49 0 [48, 51, 57, 33, 17] (by decide))
  have Z2566 := (m.lowC 49 0 [48, 53, 57, 33, 17] (by decide))
  have Z2567 := (m.lowC 49 0 [51, 53, 57, 33, 17] (by decide))
  have Z2570 := (m.upC 49 1 [48, 51, 33] (by decide))
  have Z2571 := (m.upC 49 1 [48, 51, 17] (by decide))
  have Z2577 := (m.upC 49 1 [48, 33, 17] (by decide))
  have Z2579 := (m.upC 49 1 [51, 53, 33] (by decide))
  have Z2583 := (m.upC 49 1 [51, 33, 17] (by decide))
  have Z2586 := (m.upC 49 1 [53, 33, 17] (by decide))
  have Z2588 := (m.lowC 49 1 [48, 51, 53, 57, 33] (by decide))
  have Z2589 := (m.lowC 49 1 [48, 51, 53, 57, 17] (by decide))
  have Z2591 := (m.lowC 49 1 [48, 51, 57, 33, 17] (by decide))
  have Z2592 := (m.lowC 49 1 [48, 53, 57, 33, 17] (by decide))
  have Z2593 := (m.lowC 49 1 [51, 53, 57, 33, 17] (by decide))
  have Z2594 := (m.sepC 50 (by decide))
  have Z2600 := (m.upC 50 0 [51, 54, 34] (by decide))
  have Z2606 := (m.upC 50 0 [48, 54, 34] (by decide))
  have Z2610 := (m.upC 50 0 [48, 34, 18] (by decide))
  have Z2613 := (m.upC 50 0 [54, 34, 18] (by decide))
  have Z2615 := (m.lowC 50 0 [51, 48, 54, 58, 34] (by decide))
  have Z2616 := (m.lowC 50 0 [51, 48, 54, 58, 18] (by decide))
  have Z2618 := (m.lowC 50 0 [51, 48, 58, 34, 18] (by decide))
  have Z2619 := (m.lowC 50 0 [51, 54, 58, 34, 18] (by decide))
  have Z2620 := (m.lowC 50 0 [48, 54, 58, 34, 18] (by decide))
  have Z2627 := (m.upC 50 1 [51, 54, 18] (by decide))
  have Z2637 := (m.upC 50 1 [54, 58, 34] (by decide))
  have Z2639 := (m.upC 50 1 [54, 34, 18] (by decide))
  have Z2640 := (m.upC 50 1 [58, 34, 18] (by decide))
  have Z2641 := (m.lowC 50 1 [51, 48, 54, 58, 34] (by decide))
  have Z2642 := (m.lowC 50 1 [51, 48, 54, 58, 18] (by decide))
  have Z2643 := (m.lowC 50 1 [51, 48, 54, 34, 18] (by decide))
  have Z2644 := (m.lowC 50 1 [51, 48, 58, 34, 18] (by decide))
  have Z2645 := (m.lowC 50 1 [51, 54, 58, 34, 18] (by decide))
  have Z2646 := (m.lowC 50 1 [48, 54, 58, 34, 18] (by decide))
  have Z2647 := (m.sepC 51 (by decide))
  have Z2649 := (m.upC 51 0 [50, 49, 59] (by decide))
  have Z2651 := (m.upC 51 0 [50, 49, 19] (by decide))
  have Z2656 := (m.upC 51 0 [50, 59, 19] (by decide))
  have Z2662 := (m.upC 51 0 [49, 59, 19] (by decide))
  have Z2674 := (m.upC 51 1 [50, 49, 55] (by decide))
  have Z2675 := (m.upC 51 1 [50, 49, 59] (by decide))
  have Z2676 := (m.upC 51 1 [50, 49, 35] (by decide))
  have Z2677 := (m.upC 51 1 [50, 49, 19] (by decide))
  have Z2678 := (m.upC 51 1 [50, 55, 59] (by decide))
  have Z2679 := (m.upC 51 1 [50, 55, 35] (by decide))
  have Z2680 := (m.upC 51 1 [50, 55, 19] (by decide))
  have Z2681 := (m.upC 51 1 [50, 59, 35] (by decide))
  have Z2682 := (m.upC 51 1 [50, 59, 19] (by decide))
  have Z2683 := (m.upC 51 1 [50, 35, 19] (by decide))
  have Z2684 := (m.upC 51 1 [49, 55, 59] (by decide))
  have Z2685 := (m.upC 51 1 [49, 55, 35] (by decide))
  have Z2686 := (m.upC 51 1 [49, 55, 19] (by decide))
  have Z2687 := (m.upC 51 1 [49, 59, 35] (by decide))
  have Z2688 := (m.upC 51 1 [49, 59, 19] (by decide))
  have Z2689 := (m.upC 51 1 [49, 35, 19] (by decide))
  have Z2690 := (m.upC 51 1 [55, 59, 35] (by decide))
  have Z2691 := (m.upC 51 1 [55, 59, 19] (by decide))
  have Z2692 := (m.upC 51 1 [55, 35, 19] (by decide))
  have Z2693 := (m.upC 51 1 [59, 35, 19] (by decide))
  have Z2700 := (m.sepC 52 (by decide))
  have Z2701 := (m.upC 52 0 [53, 54, 48] (by decide))
  have Z2703 := (m.upC 52 0 [53, 54, 36] (by decide))
  have Z2704 := (m.upC 52 0 [53, 54, 20] (by decide))
  have Z2706 := (m.upC 52 0 [53, 48, 36] (by decide))
  have Z2707 := (m.upC 52 0 [53, 48, 20] (by decide))
  have Z2710 := (m.upC 52 0 [53, 36, 20] (by decide))
  have Z2712 := (m.upC 52 0 [54, 48, 36] (by decide))
  have Z2713 := (m.upC 52 0 [54, 48, 20] (by decide))
  have Z2721 := (m.lowC 52 0 [53, 54, 48, 60, 36] (by decide))
  have Z2722 := (m.lowC 52 0 [53, 54, 48, 60, 20] (by decide))
  have Z2724 := (m.lowC 52 0 [53, 54, 60, 36, 20] (by decide))
  have Z2725 := (m.lowC 52 0 [53, 48, 60, 36, 20] (by decide))
  have Z2726 := (m.lowC 52 0 [54, 48, 60, 36, 20] (by decide))
  have Z2729 := (m.upC 52 1 [53, 54, 36] (by decide))
  have Z2730 := (m.upC 52 1 [53, 54, 20] (by decide))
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
  have Z2888 := (m.upC 55 1 [54, 53, 39] (by decide))
  have Z2889 := (m.upC 55 1 [54, 53, 23] (by decide))
  have Z2890 := (m.upC 55 1 [54, 51, 63] (by decide))
  have Z2892 := (m.upC 55 1 [54, 51, 23] (by decide))
  have Z2893 := (m.upC 55 1 [54, 63, 39] (by decide))
  have Z2894 := (m.upC 55 1 [54, 63, 23] (by decide))
  have Z2896 := (m.upC 55 1 [53, 51, 63] (by decide))
  have Z2897 := (m.upC 55 1 [53, 51, 39] (by decide))
  have Z2898 := (m.upC 55 1 [53, 51, 23] (by decide))
  have Z2899 := (m.upC 55 1 [53, 63, 39] (by decide))
  have Z2900 := (m.upC 55 1 [53, 63, 23] (by decide))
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
  have Z2926 := (m.upC 56 0 [48, 40] (by decide))
  have Z2927 := (m.upC 56 0 [48, 24] (by decide))
  have Z2928 := (m.upC 56 0 [40, 24] (by decide))
  have Z2929 := (m.lowC 56 0 [57, 58, 60, 48, 40, 24] (by decide))
  have Z2936 := (m.upC 56 1 [58, 48] (by decide))
  have Z2937 := (m.upC 56 1 [58, 40] (by decide))
  have Z2938 := (m.upC 56 1 [58, 24] (by decide))
  have Z2942 := (m.upC 56 1 [48, 40] (by decide))
  have Z2943 := (m.upC 56 1 [48, 24] (by decide))
  have Z2944 := (m.upC 56 1 [40, 24] (by decide))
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
  have Z3078 := (m.lowC 59 0 [57, 63, 51, 43, 27] (by decide))
  have Z3085 := (m.upC 59 1 [58, 63, 27] (by decide))
  have Z3087 := (m.upC 59 1 [58, 51, 27] (by decide))
  have Z3096 := (m.upC 59 1 [63, 51, 27] (by decide))
  have Z3097 := (m.upC 59 1 [63, 43, 27] (by decide))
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
  have Z3182 := (m.lowC 61 0 [60, 63, 53, 45, 29] (by decide))
  have Z3183 := (m.lowC 61 0 [60, 57, 53, 45, 29] (by decide))
  have Z3184 := (m.lowC 61 0 [63, 57, 53, 45, 29] (by decide))
  have Z3198 := (m.upC 61 1 [63, 53, 45] (by decide))
  have Z3199 := (m.upC 61 1 [63, 53, 29] (by decide))
  have Z3200 := (m.upC 61 1 [63, 45, 29] (by decide))
  have Z3205 := (m.lowC 61 1 [60, 63, 57, 53, 45] (by decide))
  have Z3206 := (m.lowC 61 1 [60, 63, 57, 53, 29] (by decide))
  have Z3207 := (m.lowC 61 1 [60, 63, 57, 45, 29] (by decide))
  have Z3209 := (m.lowC 61 1 [60, 57, 53, 45, 29] (by decide))
  have Z3210 := (m.lowC 61 1 [63, 57, 53, 45, 29] (by decide))
  have Z3211 := (m.sepC 62 (by decide))
  have Z3220 := (m.upC 62 0 [63, 54, 30] (by decide))
  have Z3231 := (m.upC 62 0 [54, 46, 30] (by decide))
  have Z3232 := (m.lowC 62 0 [63, 60, 58, 54, 46] (by decide))
  have Z3233 := (m.lowC 62 0 [63, 60, 58, 54, 30] (by decide))
  have Z3234 := (m.lowC 62 0 [63, 60, 58, 46, 30] (by decide))
  have Z3236 := (m.lowC 62 0 [63, 58, 54, 46, 30] (by decide))
  have Z3237 := (m.lowC 62 0 [60, 58, 54, 46, 30] (by decide))
  have Z3243 := (m.upC 62 1 [63, 58, 46] (by decide))
  have Z3244 := (m.upC 62 1 [63, 58, 30] (by decide))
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
  have Z3264 := (m.sepC 63 (by decide))
  have Z3265 := (m.upC 63 0 [62, 61, 59] (by decide))
  have Z3267 := (m.upC 63 0 [62, 61, 47] (by decide))
  have Z3270 := (m.upC 63 0 [62, 59, 47] (by decide))
  have Z3276 := (m.upC 63 0 [61, 59, 47] (by decide))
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
  have Z3327 := (m.bitC 0 5 (by decide))
  have Z3328 := (m.conC 5 (by decide))
  have Z3331 := (m.conC 7 (by decide))
  have Z3333 := (m.conC 8 (by decide))
  have Z3335 := (m.conC 9 (by decide))
  have Z3337 := (m.conC 10 (by decide))
  have Z3339 := (m.conC 11 (by decide))
  have Z3341 := (m.conC 6 (by decide))
  have Z3351 := (m.bitC 3 0 (by decide))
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
  have Z3410 := (m.bitC 8 5 (by decide))
  have Z3412 := (m.bitC 9 0 (by decide))
  have Z3413 := (m.bitC 9 1 (by decide))
  have Z3415 := (m.bitC 9 2 (by decide))
  have Z3417 := (m.bitC 9 3 (by decide))
  have Z3420 := (m.bitC 9 5 (by decide))
  have Z3422 := (m.bitC 10 0 (by decide))
  have Z3424 := (m.bitC 10 1 (by decide))
  have Z3425 := (m.bitC 10 2 (by decide))
  have Z3427 := (m.bitC 10 3 (by decide))
  have Z3432 := (m.bitC 11 0 (by decide))
  have Z3437 := (m.bitC 11 4 (by decide))
  have Z3441 := (m.bitC 12 0 (by decide))
  have Z3443 := (m.bitC 12 1 (by decide))
  have Z3445 := (m.bitC 12 2 (by decide))
  have Z3446 := (m.bitC 12 3 (by decide))
  have Z3469 := (m.bitC 15 0 (by decide))
  have Z3470 := (m.bitC 15 1 (by decide))
  have Z3472 := (m.bitC 15 3 (by decide))
  have Z3483 := (m.bitC 16 3 (by decide))
  have Z3486 := (m.bitC 16 5 (by decide))
  have Z3488 := (m.bitC 17 0 (by decide))
  have Z3491 := (m.bitC 17 2 (by decide))
  have Z3495 := (m.bitC 17 4 (by decide))
  have Z3509 := (m.bitC 19 1 (by decide))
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
  have Z3578 := (m.bitC 26 4 (by decide))
  have Z3579 := (m.bitC 26 5 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3591 := (m.bitC 28 1 (by decide))
  have Z3593 := (m.bitC 28 2 (by decide))
  have Z3596 := (m.bitC 28 5 (by decide))
  have Z3598 := (m.bitC 29 0 (by decide))
  have Z3602 := (m.bitC 29 3 (by decide))
  have Z3603 := (m.bitC 29 4 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3620 := (m.conC 11 (by decide))
  have Z3629 := (m.bitC 32 4 (by decide))
  have Z3632 := (m.bitC 33 0 (by decide))
  have Z3633 := (m.bitC 33 1 (by decide))
  have Z3635 := (m.bitC 33 2 (by decide))
  have Z3641 := (m.bitC 33 5 (by decide))
  have Z3642 := (m.bitC 34 0 (by decide))
  have Z3644 := (m.bitC 34 1 (by decide))
  have Z3645 := (m.bitC 34 2 (by decide))
  have Z3651 := (m.bitC 34 5 (by decide))
  have Z3661 := (m.bitC 36 0 (by decide))
  have Z3663 := (m.bitC 36 1 (by decide))
  have Z3665 := (m.bitC 36 2 (by decide))
  have Z3666 := (m.bitC 36 3 (by decide))
  have Z3670 := (m.bitC 36 5 (by decide))
  have Z3689 := (m.bitC 39 0 (by decide))
  have Z3690 := (m.bitC 39 1 (by decide))
  have Z3692 := (m.bitC 39 3 (by decide))
  have Z3696 := (m.bitC 39 5 (by decide))
  have Z3703 := (m.bitC 40 3 (by decide))
  have Z3707 := (m.bitC 41 0 (by decide))
  have Z3708 := (m.bitC 41 1 (by decide))
  have Z3710 := (m.bitC 41 2 (by decide))
  have Z3712 := (m.bitC 41 3 (by decide))
  have Z3713 := (m.bitC 41 4 (by decide))
  have Z3715 := (m.bitC 41 5 (by decide))
  have Z3716 := (m.bitC 42 0 (by decide))
  have Z3718 := (m.bitC 42 1 (by decide))
  have Z3719 := (m.bitC 42 2 (by decide))
  have Z3721 := (m.bitC 42 3 (by decide))
  have Z3722 := (m.bitC 42 4 (by decide))
  have Z3724 := (m.bitC 42 5 (by decide))
  have Z3733 := (m.bitC 44 0 (by decide))
  have Z3735 := (m.bitC 44 1 (by decide))
  have Z3737 := (m.bitC 44 2 (by decide))
  have Z3739 := (m.bitC 44 4 (by decide))
  have Z3742 := (m.bitC 45 0 (by decide))
  have Z3746 := (m.bitC 45 3 (by decide))
  have Z3749 := (m.bitC 45 5 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3757 := (m.bitC 46 5 (by decide))
  have Z3758 := (m.bitC 47 0 (by decide))
  have Z3759 := (m.bitC 47 1 (by decide))
  have Z3760 := (m.bitC 47 2 (by decide))
  have Z3762 := (m.bitC 47 4 (by decide))
  have Z3763 := (m.conC 10 (by decide))
  have Z3771 := (m.bitC 48 3 (by decide))
  have Z3773 := (m.bitC 48 4 (by decide))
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
  have Z3816 := (m.bitC 53 4 (by decide))
  have Z3817 := (m.bitC 53 5 (by decide))
  have Z3818 := (m.bitC 54 0 (by decide))
  have Z3820 := (m.bitC 54 1 (by decide))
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
  have Z3885 := (m.bitC 62 4 (by decide))
  have Z3886 := (m.bitC 62 5 (by decide))
  have Z3893 := (m.unitC 4 0 (by decide))
  have Z3894 := (m.unitC 4 1 (by decide))
  have Z3913 := (m.pairC 1 0 31 0 (by decide))
  have Z3914 := (m.pairC 1 1 31 0 (by decide))
  have Z3953 := (m.pairC 2 0 31 0 (by decide))
  have Z3954 := (m.pairC 2 1 31 0 (by decide))
  have Z3989 := (m.pairC 7 0 31 0 (by decide))
  have Z3990 := (m.pairC 7 1 31 0 (by decide))
  have Z4015 := (m.pairC 11 0 19 0 (by decide))
  have Z4016 := (m.pairC 11 0 25 0 (by decide))
  have Z4018 := (m.pairC 11 0 28 0 (by decide))
  have Z4019 := (m.pairC 11 0 31 0 (by decide))
  have Z4021 := (m.pairC 11 0 41 0 (by decide))
  have Z4022 := (m.pairC 11 0 42 0 (by decide))
  have Z4023 := (m.pairC 11 0 44 0 (by decide))
  have Z4024 := (m.pairC 11 0 47 0 (by decide))
  have Z4025 := (m.pairC 11 0 49 0 (by decide))
  have Z4026 := (m.pairC 11 0 50 0 (by decide))
  have Z4027 := (m.pairC 11 0 52 0 (by decide))
  have Z4029 := (m.pairC 11 0 59 0 (by decide))
  have Z4030 := (m.pairC 11 0 61 0 (by decide))
  have Z4031 := (m.pairC 11 0 62 0 (by decide))
  have Z4032 := (m.pairC 19 0 25 0 (by decide))
  have Z4034 := (m.pairC 19 0 28 0 (by decide))
  have Z4035 := (m.pairC 19 0 31 0 (by decide))
  have Z4037 := (m.pairC 19 0 41 0 (by decide))
  have Z4038 := (m.pairC 19 0 42 0 (by decide))
  have Z4039 := (m.pairC 19 0 44 0 (by decide))
  have Z4040 := (m.pairC 19 0 47 0 (by decide))
  have Z4041 := (m.pairC 19 0 49 0 (by decide))
  have Z4042 := (m.pairC 19 0 50 0 (by decide))
  have Z4043 := (m.pairC 19 0 52 0 (by decide))
  have Z4045 := (m.pairC 19 0 59 0 (by decide))
  have Z4046 := (m.pairC 19 0 61 0 (by decide))
  have Z4047 := (m.pairC 19 0 62 0 (by decide))
  have Z4049 := (m.pairC 25 0 28 0 (by decide))
  have Z4050 := (m.pairC 25 0 31 0 (by decide))
  have Z4052 := (m.pairC 25 0 41 0 (by decide))
  have Z4053 := (m.pairC 25 0 42 0 (by decide))
  have Z4054 := (m.pairC 25 0 44 0 (by decide))
  have Z4055 := (m.pairC 25 0 47 0 (by decide))
  have Z4056 := (m.pairC 25 0 49 0 (by decide))
  have Z4057 := (m.pairC 25 0 50 0 (by decide))
  have Z4058 := (m.pairC 25 0 52 0 (by decide))
  have Z4060 := (m.pairC 25 0 59 0 (by decide))
  have Z4061 := (m.pairC 25 0 61 0 (by decide))
  have Z4062 := (m.pairC 25 0 62 0 (by decide))
  have Z4064 := (m.pairC 26 0 31 0 (by decide))
  have Z4077 := (m.pairC 28 0 31 0 (by decide))
  have Z4079 := (m.pairC 28 0 41 0 (by decide))
  have Z4080 := (m.pairC 28 0 42 0 (by decide))
  have Z4081 := (m.pairC 28 0 44 0 (by decide))
  have Z4082 := (m.pairC 28 0 47 0 (by decide))
  have Z4083 := (m.pairC 28 0 49 0 (by decide))
  have Z4084 := (m.pairC 28 0 50 0 (by decide))
  have Z4085 := (m.pairC 28 0 52 0 (by decide))
  have Z4087 := (m.pairC 28 0 59 0 (by decide))
  have Z4088 := (m.pairC 28 0 61 0 (by decide))
  have Z4089 := (m.pairC 28 0 62 0 (by decide))
  have Z4091 := (m.pairC 31 0 41 0 (by decide))
  have Z4092 := (m.pairC 31 0 42 0 (by decide))
  have Z4093 := (m.pairC 31 0 44 0 (by decide))
  have Z4094 := (m.pairC 31 0 47 0 (by decide))
  have Z4095 := (m.pairC 31 0 49 0 (by decide))
  have Z4096 := (m.pairC 31 0 50 0 (by decide))
  have Z4097 := (m.pairC 31 0 52 0 (by decide))
  have Z4099 := (m.pairC 31 0 59 0 (by decide))
  have Z4100 := (m.pairC 31 0 61 0 (by decide))
  have Z4101 := (m.pairC 31 0 62 0 (by decide))
  have Z4113 := (m.pairC 41 0 42 0 (by decide))
  have Z4114 := (m.pairC 41 0 44 0 (by decide))
  have Z4115 := (m.pairC 41 0 47 0 (by decide))
  have Z4116 := (m.pairC 41 0 49 0 (by decide))
  have Z4117 := (m.pairC 41 0 50 0 (by decide))
  have Z4118 := (m.pairC 41 0 52 0 (by decide))
  have Z4120 := (m.pairC 41 0 59 0 (by decide))
  have Z4121 := (m.pairC 41 0 61 0 (by decide))
  have Z4122 := (m.pairC 41 0 62 0 (by decide))
  have Z4123 := (m.pairC 42 0 44 0 (by decide))
  have Z4124 := (m.pairC 42 0 47 0 (by decide))
  have Z4125 := (m.pairC 42 0 49 0 (by decide))
  have Z4126 := (m.pairC 42 0 50 0 (by decide))
  have Z4127 := (m.pairC 42 0 52 0 (by decide))
  have Z4129 := (m.pairC 42 0 59 0 (by decide))
  have Z4130 := (m.pairC 42 0 61 0 (by decide))
  have Z4131 := (m.pairC 42 0 62 0 (by decide))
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
  intro h32 h44 h58 h59 h61 h91 h96 h100 h120 h122 h125
  have u32 := negOk (f:=f) (i:=32) (fun eq => h32 ((cell (p:=z) (x:=31) (s:=0) (by decide) (by decide)).mp eq))
  have u44 := negOk (f:=f) (i:=44) (fun eq => h44 ((cell (p:=z) (x:=43) (s:=0) (by decide) (by decide)).mp eq))
  have u58 := negOk (f:=f) (i:=58) (fun eq => h58 ((cell (p:=z) (x:=57) (s:=0) (by decide) (by decide)).mp eq))
  have u59 := negOk (f:=f) (i:=59) (fun eq => h59 ((cell (p:=z) (x:=58) (s:=0) (by decide) (by decide)).mp eq))
  have u61 := negOk (f:=f) (i:=61) (fun eq => h61 ((cell (p:=z) (x:=60) (s:=0) (by decide) (by decide)).mp eq))
  have u91 := negOk (f:=f) (i:=91) (fun eq => h91 ((cell (p:=z) (x:=26) (s:=1) (by decide) (by decide)).mp eq))
  have u96 := negOk (f:=f) (i:=96) (fun eq => h96 ((cell (p:=z) (x:=31) (s:=1) (by decide) (by decide)).mp eq))
  have u100 := posOk (f:=f) (i:=100) ((cell (p:=z) (x:=35) (s:=1) (by decide) (by decide)).mpr h100)
  have u120 := posOk (f:=f) (i:=120) ((cell (p:=z) (x:=55) (s:=1) (by decide) (by decide)).mpr h120)
  have u122 := negOk (f:=f) (i:=122) (fun eq => h122 ((cell (p:=z) (x:=57) (s:=1) (by decide) (by decide)).mp eq))
  have u125 := negOk (f:=f) (i:=125) (fun eq => h125 ((cell (p:=z) (x:=60) (s:=1) (by decide) (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u6 := Z247
  have u70 := Z248
  have u7 := Z281
  have u71 := Z282
  have u36 := (R u100 Z1799 100)
  have u56 := (R u120 Z2859 120)
  have u57 := Z2912
  have u121 := Z2913
  have u5 := Z3893
  have u69 := Z3894
  have u2 := (R (R Z3913 u32 32) u96 96)
  have u66 := (R (R Z3914 u32 32) u96 96)
  have u3 := (R (R Z3953 u32 32) u96 96)
  have u67 := (R (R Z3954 u32 32) u96 96)
  have u8 := (R (R Z3989 u32 32) u96 96)
  have u72 := (R (R Z3990 u32 32) u96 96)
  have u27 := (R (R (R Z4064 u32 32) u91 91) u96 96)
  have good : Claims4 f s2458783 := ⟨⟨⟨⟨⟨⟨(R u1 Z15 1),(R u121 Z2938 121),(R u1 Z15 1),(R u1 Z15 1)⟩,⟨Z977,Z3878,Z977,Z977⟩,(R (R Z1768 u3 3) u36 36),Z2387⟩,⟨⟨Z454,Z3265,Z454,Z454⟩,⟨(R u7 Z1126 7),(R (R Z4097 u32 32) u96 96),(R u7 Z1126 7),(R u7 Z1126 7)⟩,(R u70 Z1935 70),(R u57 Z2505 57)⟩,⟨⟨Z625,Z3488,Z625,Z625⟩,(R u27 Z1336 27),Z2112,Z2675⟩,⟨⟨(R u1 Z800 1),Z3721,(R u1 Z800 1),(R u1 Z800 1)⟩,Z1513,Z2283,(R u120 Z2790 120)⟩⟩,⟨⟨⟨(R (R u6 (R (R Z264 u2 2) u5 5) 6) u8 8),(R (R (R Z3076 u44 44) u58 58) u59 59),(R (R u6 (R (R Z264 u2 2) u5 5) 6) u8 8),(R (R u6 (R (R Z264 u2 2) u5 5) 6) u8 8)⟩,⟨Z1004,Z4025,Z1004,Z1004⟩,(R u100 Z1830 100),Z2412⟩,⟨⟨(R u27 Z484 27),Z3318,(R u27 Z484 27),(R u27 Z484 27)⟩,⟨(R (R (R Z1187 u8 8) u32 32) u56 56),Z4126,(R (R (R Z1187 u8 8) u32 32) u56 56),(R (R (R Z1187 u8 8) u32 32) u56 56)⟩,(R u7 Z1971 7),Z2547⟩,⟨⟨(R u70 Z661 70),Z3564,(R u70 Z661 70),(R u70 Z661 70)⟩,Z1395,Z2158,(R u120 Z2691 120)⟩,⟨⟨Z840,Z3763,Z840,Z840⟩,Z1550,(R Z2326 u125 125),(R Z2829 u56 56)⟩⟩,⟨⟨⟨(R u1 Z377 1),(R Z3182 u61 61),(R u1 Z377 1),(R u1 Z377 1)⟩,⟨(R Z1051 u69 69),Z4045,(R Z1051 u69 69),(R Z1051 u69 69)⟩,(R u100 Z1850 100),Z2432⟩,⟨⟨(R Z553 u44 44),Z3373,(R Z553 u44 44),(R Z553 u44 44)⟩,⟨(R u121 Z1251 121),Z4145,(R u121 Z1251 121),(R u121 Z1251 121)⟩,Z2005,Z2586⟩,⟨⟨(R u7 Z697 7),Z3602,(R u7 Z697 7),(R u7 Z697 7)⟩,(R Z1450 u61 61),Z2201,(R Z2726 u61 61)⟩,⟨⟨Z880,Z3805,Z880,Z880⟩,(R u1 Z1656 1),Z2343,Z2849⟩⟩,⟨⟨⟨Z417,(R (R Z3234 u59 59) u61 61),Z417,Z417⟩,⟨(R u70 Z1086 70),Z4079,(R u70 Z1086 70),(R u70 Z1086 70)⟩,Z1892,Z2472⟩,⟨⟨Z580,Z3420,Z580,Z580⟩,⟨Z1297,Z4167,Z1297,Z1297⟩,(R u57 Z2074 57),Z2627⟩,⟨⟨Z735,Z3666,Z735,Z735⟩,(R Z1476 u125 125),(R u100 Z2258 100),Z2760⟩,⟨⟨(R u27 Z913 27),Z3841,(R u27 Z913 27),(R u27 Z913 27)⟩,(R (R Z1715 u2 2) u36 36),Z2368,(R u120 Z2902 120)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z31 65),(R (R (R u121 Z2945 121) u122 122) u125 125),(R u65 Z31 65),(R u65 Z31 65)⟩,⟨Z982,Z3882,Z982,Z982⟩,(R u100 Z1775 100),Z2392⟩,⟨⟨Z463,Z3291,Z463,Z463⟩,⟨(R u71 Z1139 71),Z4113,(R u71 Z1139 71),(R u71 Z1139 71)⟩,(R u70 Z1944 70),(R u121 Z2519 121)⟩,⟨⟨(R Z631 u69 69),Z3512,(R Z631 u69 69),(R Z631 u69 69)⟩,(R (R u27 Z1347 27) u59 59),Z2126,(R u120 (R u100 Z2679 100) 120)⟩,⟨⟨(R u1 Z809 1),Z3735,(R u1 Z809 1),(R u1 Z809 1)⟩,Z1525,(R Z2300 u61 61),(R u120 Z2794 120)⟩⟩,⟨⟨⟨(R (R u70 (R (R Z280 u66 66) u69 69) 70) u72 72),Z3096,(R (R u70 (R (R Z280 u66 66) u69 69) 70) u72 72),(R (R u70 (R (R Z280 u66 66) u69 69) 70) u72 72)⟩,⟨Z1022,Z4030,Z1022,Z1022⟩,(R u100 Z1836 100),Z2416⟩,⟨⟨Z501,Z3323,Z501,Z501⟩,⟨(R (R Z1210 u72 72) u96 96),Z4131,(R (R Z1210 u72 72) u96 96),(R (R Z1210 u72 72) u96 96)⟩,(R u7 Z1977 7),Z2554⟩,⟨⟨(R u70 Z670 70),Z3570,(R u70 Z670 70),(R u70 Z670 70)⟩,Z1421,(R Z2166 u122 122),Z2701⟩,⟨⟨Z854,Z3776,Z854,Z854⟩,Z1576,Z2330,(R u120 Z2835 120)⟩⟩,⟨⟨⟨(R u1 Z385 1),Z3199,(R u1 Z385 1),(R u1 Z385 1)⟩,⟨(R Z1056 u69 69),(R (R Z4050 u32 32) u96 96),(R Z1056 u69 69),(R Z1056 u69 69)⟩,Z1866,Z2439⟩,⟨⟨Z563,Z3380,Z563,Z563⟩,⟨(R Z1263 u91 91),Z4150,(R Z1263 u91 91),(R Z1263 u91 91)⟩,(R u120 Z2040 120),(R Z2592 u122 122)⟩,⟨⟨(R u7 Z704 7),Z3629,(R u7 Z704 7),(R u7 Z704 7)⟩,(R Z1454 u61 61),Z2219,Z2738⟩,⟨⟨Z889,Z3817,Z889,Z889⟩,(R u65 Z1673 65),Z2351,(R u120 Z2887 120)⟩⟩,⟨⟨⟨Z428,Z3244,Z428,Z428⟩,⟨(R u70 Z1095 70),Z4083,(R u70 Z1095 70),(R u70 Z1095 70)⟩,(R Z1902 u69 69),Z2484⟩,⟨⟨Z599,Z3427,Z599,Z599⟩,Z1309,(R u57 Z2081 57),Z2641⟩,⟨⟨(R (R Z760 u8 8) u32 32),Z3692,(R (R Z760 u8 8) u32 32),(R (R Z760 u8 8) u32 32)⟩,(R Z1480 u125 125),Z2262,Z2771⟩,⟨⟨Z931,Z3860,Z931,Z931⟩,(R u100 Z1722 100),Z2374,(R u120 Z2906 120)⟩⟩⟩,⟨⟨⟨⟨Z141,(R u121 Z3036 121),Z141,Z141⟩,⟨Z991,Z4015,Z991,Z991⟩,Z1784,Z2396⟩,⟨⟨(R Z471 u66 66),Z3296,(R Z471 u66 66),(R Z471 u66 66)⟩,⟨(R u71 Z1148 71),Z4117,(R u71 Z1148 71),(R u71 Z1148 71)⟩,(R u70 Z1950 70),(R u121 Z2528 121)⟩,⟨⟨(R u6 Z641 6),Z3521,(R u6 Z641 6),(R u6 Z641 6)⟩,(R u27 Z1378 27),(R (R Z2141 u44 44) u58 58),(R u100 Z2683 100)⟩,⟨⟨(R u65 Z824 65),Z3746,(R u65 Z824 65),(R u65 Z824 65)⟩,(R Z1530 u96 96),Z2304,Z2806⟩⟩,⟨⟨⟨(R u71 Z311 71),(R Z3101 u122 122),(R u71 Z311 71),(R u71 Z311 71)⟩,⟨Z1034,(R (R Z4035 u32 32) u96 96),Z1034,Z1034⟩,(R u100 Z1840 100),Z2421⟩,⟨⟨(R (R Z521 u67 67) u91 91),Z3333,(R (R Z521 u67 67) u91 91),(R (R Z521 u67 67) u91 91)⟩,⟨(R u57 Z1225 57),Z4135,(R u57 Z1225 57),(R u57 Z1225 57)⟩,(R u71 Z1993 71),(R Z2565 u58 58)⟩,⟨⟨(R u70 Z677 70),Z3577,(R u70 Z677 70),(R u70 Z677 70)⟩,(R (R Z1426 u91 91) u96 96),Z2170,Z2707⟩,⟨⟨Z863,Z3783,Z863,Z863⟩,(R (R Z1585 u91 91) u96 96),Z2334,(R u120 Z2839 120)⟩⟩,⟨⟨⟨(R u65 Z399 65),(R (R Z3207 u122 122) u125 125),(R u65 Z399 65),(R u65 Z399 65)⟩,⟨(R u6 Z1067 6),Z4055,(R u6 Z1067 6),(R u6 Z1067 6)⟩,(R Z1876 u5 5),(R Z2460 u44 44)⟩,⟨⟨Z569,Z3386,Z569,Z569⟩,⟨Z1275,Z4155,Z1275,Z1275⟩,(R u100 Z2048 100),Z2606⟩,⟨⟨(R u71 Z720 71),Z3641,(R u71 Z720 71),(R u71 Z720 71)⟩,Z1459,Z2250,(R Z2747 u125 125)⟩,⟨⟨(R Z896 u66 66),Z3824,(R Z896 u66 66),(R Z896 u66 66)⟩,(R u65 Z1682 65),Z2359,(R u120 Z2892 120)⟩⟩,⟨⟨⟨Z437,Z3256,Z437,Z437⟩,⟨(R u70 Z1102 70),Z4088,(R u70 Z1102 70),(R u70 Z1102 70)⟩,(R u6 Z1912 6),Z2488⟩,⟨⟨Z609,Z3443,Z609,Z609⟩,(R Z1319 u122 122),(R u121 Z2096 121),Z2645⟩,⟨⟨Z778,Z3708,Z778,Z778⟩,Z1488,(R u100 Z2266 100),(R u120 Z2781 120)⟩,⟨⟨(R (R Z949 u67 67) u91 91),Z3864,(R (R Z949 u67 67) u91 91),(R (R Z949 u67 67) u91 91)⟩,(R u100 Z1730 100),Z2379,(R u120 Z2910 120)⟩⟩⟩,⟨⟨⟨⟨(R (R (R Z188 u66 66) u67 67) u72 72),Z3052,(R (R (R Z188 u66 66) u67 67) u72 72),(R (R (R Z188 u66 66) u67 67) u72 72)⟩,⟨Z1000,Z4021,Z1000,Z1000⟩,(R u100 Z1826 100),Z2404⟩,⟨⟨(R u27 Z477 27),(R u120 Z3304 120),(R u27 Z477 27),(R u27 Z477 27)⟩,⟨(R u71 Z1155 71),Z4122,(R u71 Z1155 71),(R u71 Z1155 71)⟩,(R u7 Z1962 7),Z2537⟩,⟨⟨(R u6 Z648 6),Z3534,(R u6 Z648 6),(R u6 Z648 6)⟩,(R u27 Z1385 27),Z2150,(R u100 Z2687 100)⟩,⟨⟨(R u65 Z832 65),Z3758,(R u65 Z832 65),(R u65 Z832 65)⟩,(R u27 Z1545 27),Z2315,Z2820⟩⟩,⟨⟨⟨Z368,Z3178,Z368,Z368⟩,⟨Z1041,Z4040,Z1041,Z1041⟩,(R u100 Z1846 100),Z2427⟩,⟨⟨Z527,Z3341,Z527,Z527⟩,⟨(R u57 (R u27 Z1232 27) 57),Z4140,(R u57 (R u27 Z1232 27) 57),(R u57 (R u27 Z1232 27) 57)⟩,(R u71 Z2000 71),Z2571⟩,⟨⟨(R u7 Z688 7),Z3591,(R u7 Z688 7),(R u7 Z688 7)⟩,Z1433,(R (R Z2193 u44 44) u59 59),(R Z2721 u61 61)⟩,⟨⟨Z873,Z3789,Z873,Z873⟩,(R u1 Z1647 1),Z2339,Z2844⟩⟩,⟨⟨⟨(R u65 Z408 65),Z3220,(R u65 Z408 65),(R u65 Z408 65)⟩,⟨(R u6 Z1074 6),Z4060,(R u6 Z1074 6),(R u6 Z1074 6)⟩,Z1884,Z2466⟩,⟨⟨Z576,Z3412,Z576,Z576⟩,⟨(R Z1292 u58 58),Z4160,(R Z1292 u58 58),(R Z1292 u58 58)⟩,Z2064,(R Z2616 u59 59)⟩,⟨⟨(R u71 Z727 71),Z3651,(R u71 Z727 71),(R u71 Z727 71)⟩,Z1466,(R u100 Z2254 100),(R Z2752 u125 125)⟩,⟨⟨Z902,Z3835,Z902,Z902⟩,Z1693,Z2363,(R u120 Z2897 120)⟩⟩,⟨⟨⟨Z448,(R Z3260 u125 125),Z448,Z448⟩,⟨(R u7 Z1118 7),(R (R Z4093 u32 32) u96 96),(R u7 Z1118 7),(R u7 Z1118 7)⟩,(R u6 Z1921 6),(R u57 Z2497 57)⟩,⟨⟨Z616,Z3470,Z616,Z616⟩,(R u27 Z1325 27),(R u121 Z2104 121),Z2651⟩,⟨⟨(R (R Z791 u72 72) u96 96),Z3715,(R (R Z791 u72 72) u96 96),(R (R Z791 u72 72) u96 96)⟩,Z1500,Z2272,Z2785⟩,⟨⟨Z972,Z3874,Z972,Z972⟩,(R Z1744 u66 66),Z2383,(R u57 Z2928 57)⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z16 1),(R u121 Z2942 121),(R u1 Z16 1),(R u1 Z16 1)⟩,⟨Z978,Z3879,Z978,Z978⟩,(R (R Z1769 u3 3) u36 36),Z2388⟩,⟨⟨Z457,Z3267,Z457,Z457⟩,⟨(R u7 Z1127 7),(R (R Z4099 u32 32) u96 96),(R u7 Z1127 7),(R u7 Z1127 7)⟩,(R u70 Z1938 70),(R u57 Z2506 57)⟩,⟨⟨(R Z627 u69 69),Z3491,(R Z627 u69 69),(R Z627 u69 69)⟩,(R (R u27 Z1344 27) u59 59),Z2117,(R u100 Z2676 100)⟩,⟨⟨(R u1 Z802 1),Z3722,(R u1 Z802 1),(R u1 Z802 1)⟩,Z1514,Z2294,(R u120 Z2791 120)⟩⟩,⟨⟨⟨(R u70 Z277 70),(R (R Z3078 u44 44) u58 58),(R u70 Z277 70),(R u70 Z277 70)⟩,⟨Z1013,Z4026,Z1013,Z1013⟩,(R u100 Z1832 100),Z2413⟩,⟨⟨(R u27 Z490 27),Z3319,(R u27 Z490 27),(R u27 Z490 27)⟩,⟨(R u120 Z1193 120),Z4127,(R u120 Z1193 120),(R u120 Z1193 120)⟩,(R u7 Z1973 7),Z2548⟩,⟨⟨(R u70 Z664 70),Z3566,(R u70 Z664 70),(R u70 Z664 70)⟩,Z1415,Z2161,(R u120 (R u100 Z2692 100) 120)⟩,⟨⟨Z845,Z3771,Z845,Z845⟩,(R u27 Z1552 27),(R Z2327 u125 125),(R Z2830 u56 56)⟩⟩,⟨⟨⟨(R u1 Z379 1),(R (R Z3183 u58 58) u61 61),(R u1 Z379 1),(R u1 Z379 1)⟩,⟨(R Z1053 u69 69),Z4046,(R Z1053 u69 69),(R Z1053 u69 69)⟩,(R u100 Z1851 100),Z2433⟩,⟨⟨Z554,Z3375,Z554,Z554⟩,⟨(R u121 Z1252 121),Z4146,(R u121 Z1252 121),(R u121 Z1252 121)⟩,Z2011,(R Z2588 u122 122)⟩,⟨⟨(R u7 Z700 7),Z3603,(R u7 Z700 7),(R u7 Z700 7)⟩,(R Z1451 u61 61),Z2214,Z2729⟩,⟨⟨Z882,Z3806,Z882,Z882⟩,(R u1 Z1659 1),Z2345,Z2850⟩⟩,⟨⟨⟨Z421,(R Z3236 u59 59),Z421,Z421⟩,⟨(R u70 Z1089 70),Z4080,(R u70 Z1089 70),(R u70 Z1089 70)⟩,Z1895,Z2477⟩,⟨⟨Z586,Z3422,Z586,Z586⟩,Z1298,(R u57 Z2076 57),Z2637⟩,⟨⟨Z739,Z3670,Z739,Z739⟩,(R Z1477 u125 125),Z2259,Z2761⟩,⟨⟨(R u27 Z916 27),Z3854,(R u27 Z916 27),(R u27 Z916 27)⟩,(R (R Z1716 u2 2) u36 36),Z2369,(R u120 Z2903 120)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z32 65),(R u121 Z3026 121),(R u65 Z32 65),(R u65 Z32 65)⟩,⟨Z985,Z3883,Z985,Z985⟩,(R u100 Z1777 100),Z2393⟩,⟨⟨Z466,(R u120 Z3292 120),Z466,Z466⟩,⟨(R u71 Z1142 71),Z4114,(R u71 Z1142 71),(R u71 Z1142 71)⟩,(R u70 Z1946 70),(R u121 Z2522 121)⟩,⟨⟨Z633,Z3515,Z633,Z633⟩,(R (R u27 Z1348 27) u59 59),Z2135,(R u120 Z2680 120)⟩,⟨⟨(R u1 Z811 1),Z3737,(R u1 Z811 1),(R u1 Z811 1)⟩,Z1526,(R Z2301 u61 61),Z2796⟩⟩,⟨⟨⟨(R u7 Z295 7),Z3097,(R u7 Z295 7),(R u7 Z295 7)⟩,⟨(R Z1025 u5 5),Z4031,(R Z1025 u5 5),(R Z1025 u5 5)⟩,(R u100 Z1837 100),Z2418⟩,⟨⟨Z504,Z3327,Z504,Z504⟩,⟨Z1216,Z4132,Z1216,Z1216⟩,(R u7 Z1978 7),Z2557⟩,⟨⟨(R u70 Z673 70),Z3572,(R u70 Z673 70),(R u70 Z673 70)⟩,(R (R Z1422 u91 91) u96 96),(R Z2167 u122 122),Z2703⟩,⟨⟨Z856,Z3778,Z856,Z856⟩,(R (R Z1581 u91 91) u96 96),Z2331,(R u120 Z2836 120)⟩⟩,⟨⟨⟨(R u1 Z386 1),Z3200,(R u1 Z386 1),(R u1 Z386 1)⟩,⟨Z1057,Z4052,Z1057,Z1057⟩,Z1869,(R Z2456 u44 44)⟩,⟨⟨Z564,Z3382,Z564,Z564⟩,⟨Z1269,Z4151,Z1269,Z1269⟩,(R u100 Z2042 100),(R Z2593 u122 122)⟩,⟨⟨(R u7 Z706 7),Z3632,(R u7 Z706 7),(R u7 Z706 7)⟩,Z1455,Z2220,Z2739⟩,⟨⟨(R Z892 u66 66),Z3818,(R Z892 u66 66),(R Z892 u66 66)⟩,(R u65 Z1676 65),Z2356,(R u120 Z2888 120)⟩⟩,⟨⟨⟨Z431,Z3247,Z431,Z431⟩,⟨(R u70 Z1097 70),Z4084,(R u70 Z1097 70),(R u70 Z1097 70)⟩,(R Z1904 u69 69),Z2485⟩,⟨⟨(R Z601 u5 5),Z3432,(R Z601 u5 5),(R Z601 u5 5)⟩,Z1312,(R u57 Z2083 57),Z2642⟩,⟨⟨(R (R Z763 u8 8) u32 32),Z3696,(R (R Z763 u8 8) u32 32),(R (R Z763 u8 8) u32 32)⟩,Z1481,(R u100 Z2263 100),(R Z2776 u56 56)⟩,⟨⟨Z937,Z3861,Z937,Z937⟩,Z1724,Z2376,(R u120 Z2907 120)⟩⟩⟩,⟨⟨⟨⟨(R (R (R (R Z163 u2 2) u3 3) u8 8) u36 36),(R u121 Z3037 121),(R (R (R (R Z163 u2 2) u3 3) u8 8) u36 36),(R (R (R (R Z163 u2 2) u3 3) u8 8) u36 36)⟩,⟨Z992,Z4016,Z992,Z992⟩,Z1786,Z2398⟩,⟨⟨(R Z472 u66 66),(R u120 Z3298 120),(R Z472 u66 66),(R Z472 u66 66)⟩,⟨(R u71 Z1150 71),Z4118,(R u71 Z1150 71),(R u71 Z1150 71)⟩,(R u70 Z1951 70),(R u121 Z2529 121)⟩,⟨⟨(R u6 Z642 6),Z3522,(R u6 Z642 6),(R u6 Z642 6)⟩,(R u27 Z1379 27),(R Z2142 u58 58),(R u120 Z2684 120)⟩,⟨⟨(R u65 Z826 65),Z3749,(R u65 Z826 65),(R u65 Z826 65)⟩,(R Z1531 u96 96),Z2306,Z2817⟩⟩,⟨⟨⟨(R u71 Z312 71),(R Z3102 u122 122),(R u71 Z312 71),(R u71 Z312 71)⟩,⟨Z1035,Z4037,Z1035,Z1035⟩,(R u100 Z1841 100),Z2422⟩,⟨⟨(R (R Z524 u67 67) u91 91),Z3335,(R (R Z524 u67 67) u91 91),(R (R Z524 u67 67) u91 91)⟩,⟨(R u57 Z1226 57),Z4137,(R u57 Z1226 57),(R u57 Z1226 57)⟩,(R u71 Z1994 71),(R Z2566 u58 58)⟩,⟨⟨(R u70 Z679 70),Z3578,(R u70 Z679 70),(R u70 Z679 70)⟩,Z1428,Z2185,Z2710⟩,⟨⟨(R Z866 u2 2),Z3784,(R Z866 u2 2),(R Z866 u2 2)⟩,(R Z1586 u91 91),Z2335,(R u120 Z2840 120)⟩⟩,⟨⟨⟨(R u65 Z402 65),(R (R Z3209 u122 122) u125 125),(R u65 Z402 65),(R u65 Z402 65)⟩,⟨(R u6 Z1069 6),Z4056,(R u6 Z1069 6),(R u6 Z1069 6)⟩,Z1880,(R Z2461 u44 44)⟩,⟨⟨Z570,Z3388,Z570,Z570⟩,⟨Z1277,Z4156,Z1277,Z1277⟩,(R u120 (R u100 Z2049 100) 120),Z2610⟩,⟨⟨(R u71 Z721 71),Z3642,(R u71 Z721 71),(R u71 Z721 71)⟩,Z1460,(R u100 Z2251 100),(R Z2748 u125 125)⟩,⟨⟨(R Z897 u66 66),Z3825,(R Z897 u66 66),(R Z897 u66 66)⟩,(R u65 Z1684 65),Z2360,(R u120 Z2893 120)⟩⟩,⟨⟨⟨Z440,Z3257,Z440,Z440⟩,⟨(R u70 Z1103 70),Z4089,(R u70 Z1103 70),(R u70 Z1103 70)⟩,(R u6 Z1914 6),(R u57 Z2490 57)⟩,⟨⟨Z610,Z3445,Z610,Z610⟩,(R Z1320 u122 122),(R u121 Z2098 121),Z2646⟩,⟨⟨(R (R Z786 u72 72) u96 96),Z3710,(R (R Z786 u72 72) u96 96),(R (R Z786 u72 72) u96 96)⟩,Z1490,(R u100 Z2267 100),(R u120 Z2782 120)⟩,⟨⟨(R (R Z950 u67 67) u91 91),Z3866,(R (R Z950 u67 67) u91 91),(R (R Z950 u67 67) u91 91)⟩,(R u100 Z1731 100),Z2380,(R u120 Z2911 120)⟩⟩⟩,⟨⟨⟨⟨(R u6 Z261 6),(R (R (R Z3073 u44 44) u58 58) u59 59),(R u6 Z261 6),(R u6 Z261 6)⟩,⟨Z1001,Z4022,Z1001,Z1001⟩,(R u100 Z1827 100),Z2409⟩,⟨⟨Z478,(R u120 Z3307 120),Z478,Z478⟩,⟨(R u71 Z1156 71),Z4123,(R u71 Z1156 71),(R u71 Z1156 71)⟩,(R u7 Z1965 7),Z2541⟩,⟨⟨(R u6 Z650 6),Z3545,(R u6 Z650 6),(R u6 Z650 6)⟩,Z1389,Z2152,Z2688⟩,⟨⟨(R u65 Z834 65),Z3759,(R u65 Z834 65),(R u65 Z834 65)⟩,(R u27 Z1546 27),Z2317,Z2821⟩⟩,⟨⟨⟨(R u1 Z370 1),(R (R Z3179 u58 58) u61 61),(R u1 Z370 1),(R u1 Z370 1)⟩,⟨Z1043,Z4041,Z1043,Z1043⟩,(R u100 Z1847 100),Z2429⟩,⟨⟨Z528,Z3351,Z528,Z528⟩,⟨(R u57 Z1234 57),Z4141,(R u57 Z1234 57),(R u57 Z1234 57)⟩,(R u71 Z2002 71),Z2577⟩,⟨⟨(R u7 Z691 7),Z3593,(R u7 Z691 7),(R u7 Z691 7)⟩,Z1434,(R (R Z2194 u44 44) u59 59),(R Z2722 u61 61)⟩,⟨⟨Z875,Z3792,Z875,Z875⟩,(R u1 Z1649 1),Z2340,Z2845⟩⟩,⟨⟨⟨(R u65 Z409 65),Z3231,(R u65 Z409 65),(R u65 Z409 65)⟩,⟨(R u6 Z1076 6),Z4061,(R u6 Z1076 6),(R u6 Z1076 6)⟩,Z1886,Z2467⟩,⟨⟨Z577,Z3413,Z577,Z577⟩,⟨(R Z1293 u58 58),Z4161,(R Z1293 u58 58),(R Z1293 u58 58)⟩,(R u57 Z2067 57),(R Z2618 u59 59)⟩,⟨⟨(R u71 Z729 71),Z3661,(R u71 Z729 71),(R u71 Z729 71)⟩,Z1468,Z2255,Z2753⟩,⟨⟨(R u27 Z903 27),Z3837,(R u27 Z903 27),(R u27 Z903 27)⟩,Z1698,Z2365,(R u120 Z2898 120)⟩⟩,⟨⟨⟨Z450,(R Z3261 u125 125),Z450,Z450⟩,⟨(R u7 Z1120 7),(R (R Z4094 u32 32) u96 96),(R u7 Z1120 7),(R u7 Z1120 7)⟩,(R u6 Z1923 6),(R u57 Z2499 57)⟩,⟨⟨Z618,Z3472,Z618,Z618⟩,(R u27 Z1328 27),(R u121 Z2106 121),Z2656⟩,⟨⟨Z792,Z3716,Z792,Z792⟩,(R Z1502 u32 32),Z2276,Z2786⟩,⟨⟨Z973,Z3875,Z973,Z973⟩,Z1746,Z2384,(R (R (R (R u57 Z2929 57) u58 58) u59 59) u61 61)⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z17 1),(R u121 Z2943 121),(R u1 Z17 1),(R u1 Z17 1)⟩,⟨Z979,Z3880,Z979,Z979⟩,(R u100 Z1773 100),Z2389⟩,⟨⟨Z459,Z3270,Z459,Z459⟩,⟨(R u7 Z1129 7),(R (R Z4100 u32 32) u96 96),(R u7 Z1129 7),(R u7 Z1129 7)⟩,(R u70 Z1940 70),Z2511⟩,⟨⟨(R Z628 u69 69),Z3495,(R Z628 u69 69),(R Z628 u69 69)⟩,(R (R u27 Z1345 27) u59 59),Z2122,Z2677⟩,⟨⟨(R u1 Z804 1),Z3724,(R u1 Z804 1),(R u1 Z804 1)⟩,Z1516,(R Z2297 u61 61),(R u120 Z2792 120)⟩⟩,⟨⟨⟨(R u70 Z278 70),Z3085,(R u70 Z278 70),(R u70 Z278 70)⟩,⟨Z1017,Z4027,Z1017,Z1017⟩,(R u100 Z1833 100),Z2414⟩,⟨⟨(R u27 Z493 27),Z3320,(R u27 Z493 27),(R u27 Z493 27)⟩,⟨(R u120 Z1196 120),Z4129,(R u120 Z1196 120),(R u120 Z1196 120)⟩,(R u7 Z1974 7),Z2551⟩,⟨⟨(R u70 Z667 70),Z3568,(R u70 Z667 70),(R u70 Z667 70)⟩,Z1416,(R Z2164 u122 122),(R u100 Z2693 100)⟩,⟨⟨Z847,Z3773,Z847,Z847⟩,(R u27 Z1553 27),(R Z2328 u125 125),(R u120 Z2833 120)⟩⟩,⟨⟨⟨(R u1 Z382 1),(R Z3184 u58 58),(R u1 Z382 1),(R u1 Z382 1)⟩,⟨(R Z1054 u69 69),Z4047,(R Z1054 u69 69),(R Z1054 u69 69)⟩,Z1852,Z2434⟩,⟨⟨Z556,Z3376,Z556,Z556⟩,⟨(R u121 Z1260 121),Z4147,(R u121 Z1260 121),(R u121 Z1260 121)⟩,(R (R (R Z2034 u8 8) u36 36) u56 56),(R Z2589 u122 122)⟩,⟨⟨(R u7 Z701 7),Z3613,(R u7 Z701 7),(R u7 Z701 7)⟩,(R Z1452 u61 61),Z2217,Z2730⟩,⟨⟨Z884,Z3810,Z884,Z884⟩,Z1661,Z2346,Z2858⟩⟩,⟨⟨⟨Z424,(R (R Z3237 u59 59) u61 61),Z424,Z424⟩,⟨(R u70 Z1091 70),Z4081,(R u70 Z1091 70),(R u70 Z1091 70)⟩,(R Z1900 u69 69),Z2482⟩,⟨⟨Z590,Z3424,Z590,Z590⟩,Z1306,(R u57 Z2078 57),Z2639⟩,⟨⟨Z746,Z3689,Z746,Z746⟩,(R Z1478 u125 125),(R u100 Z2260 100),Z2762⟩,⟨⟨Z925,Z3858,Z925,Z925⟩,(R u100 Z1720 100),Z2371,(R u120 Z2904 120)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z33 65),(R u121 Z3027 121),(R u65 Z33 65),(R u65 Z33 65)⟩,⟨Z988,Z3885,Z988,Z988⟩,(R u100 Z1778 100),Z2394⟩,⟨⟨(R Z468 u66 66),Z3293,(R Z468 u66 66),(R Z468 u66 66)⟩,⟨(R u71 Z1144 71),Z4115,(R u71 Z1144 71),(R u71 Z1144 71)⟩,(R u70 Z1947 70),(R u121 Z2523 121)⟩,⟨⟨(R u6 Z635 6),Z3517,(R u6 Z635 6),(R u6 Z635 6)⟩,Z1375,(R (R Z2138 u44 44) u58 58),(R u100 Z2681 100)⟩,⟨⟨Z814,Z3739,Z814,Z814⟩,(R Z1528 u96 96),(R Z2302 u61 61),Z2797⟩⟩,⟨⟨⟨(R u7 Z296 7),(R Z3099 u122 122),(R u7 Z296 7),(R u7 Z296 7)⟩,⟨(R Z1027 u5 5),Z4032,(R Z1027 u5 5),(R Z1027 u5 5)⟩,(R u100 Z1838 100),Z2419⟩,⟨⟨Z507,Z3328,Z507,Z507⟩,⟨(R u57 (R u27 Z1220 27) 57),Z4133,(R u57 (R u27 Z1220 27) 57),(R u57 (R u27 Z1220 27) 57)⟩,(R u71 Z1988 71),(R Z2562 u58 58)⟩,⟨⟨(R u70 Z674 70),Z3574,(R u70 Z674 70),(R u70 Z674 70)⟩,(R (R Z1423 u91 91) u96 96),(R Z2168 u122 122),Z2704⟩,⟨⟨Z858,Z3780,Z858,Z858⟩,(R (R Z1582 u91 91) u96 96),Z2332,(R u120 Z2837 120)⟩⟩,⟨⟨⟨Z391,(R (R Z3205 u122 122) u125 125),Z391,Z391⟩,⟨(R u6 Z1063 6),Z4053,(R u6 Z1063 6),(R u6 Z1063 6)⟩,(R Z1874 u5 5),(R Z2458 u44 44)⟩,⟨⟨Z566,Z3384,Z566,Z566⟩,⟨Z1270,Z4152,Z1270,Z1270⟩,(R u120 (R u100 Z2043 100) 120),Z2594⟩,⟨⟨(R u71 Z714 71),Z3633,(R u71 Z714 71),(R u71 Z714 71)⟩,Z1456,Z2221,Z2742⟩,⟨⟨(R Z894 u66 66),Z3820,(R Z894 u66 66),(R Z894 u66 66)⟩,(R u65 Z1679 65),Z2357,(R u120 Z2889 120)⟩⟩,⟨⟨⟨Z433,Z3254,Z433,Z433⟩,⟨(R u70 Z1099 70),Z4085,(R u70 Z1099 70),(R u70 Z1099 70)⟩,Z1905,Z2486⟩,⟨⟨(R Z602 u5 5),Z3437,(R Z602 u5 5),(R Z602 u5 5)⟩,(R Z1317 u122 122),Z2086,Z2643⟩,⟨⟨Z769,Z3703,Z769,Z769⟩,Z1486,(R u100 Z2264 100),(R Z2777 u56 56)⟩,⟨⟨(R (R Z945 u67 67) u91 91),Z3862,(R (R Z945 u67 67) u91 91),(R (R Z945 u67 67) u91 91)⟩,Z1725,Z2377,(R u120 Z2908 120)⟩⟩⟩,⟨⟨⟨⟨(R (R (R (R Z164 u2 2) u3 3) u8 8) u36 36),(R u121 Z3039 121),(R (R (R (R Z164 u2 2) u3 3) u8 8) u36 36),(R (R (R (R Z164 u2 2) u3 3) u8 8) u36 36)⟩,⟨Z994,Z4018,Z994,Z994⟩,Z1789,Z2399⟩,⟨⟨(R Z473 u66 66),(R u120 Z3301 120),(R Z473 u66 66),(R Z473 u66 66)⟩,⟨(R u71 Z1152 71),Z4120,(R u71 Z1152 71),(R u71 Z1152 71)⟩,Z1952,(R u121 Z2531 121)⟩,⟨⟨(R u6 Z644 6),Z3524,(R u6 Z644 6),(R u6 Z644 6)⟩,(R u27 Z1383 27),(R (R Z2143 u44 44) u58 58),(R u120 (R u100 Z2685 100) 120)⟩,⟨⟨(R u65 Z828 65),Z3756,(R u65 Z828 65),(R u65 Z828 65)⟩,(R Z1533 u96 96),Z2311,Z2818⟩⟩,⟨⟨⟨(R u71 Z313 71),(R Z3104 u122 122),(R u71 Z313 71),(R u71 Z313 71)⟩,⟨Z1037,Z4038,Z1037,Z1037⟩,(R u100 Z1842 100),Z2424⟩,⟨⟨(R (R Z525 u67 67) u91 91),Z3337,(R (R Z525 u67 67) u91 91),(R (R Z525 u67 67) u91 91)⟩,⟨(R u57 (R u27 Z1229 27) 57),Z4138,(R u57 (R u27 Z1229 27) 57),(R u57 (R u27 Z1229 27) 57)⟩,(R u71 Z1997 71),(R Z2567 u58 58)⟩,⟨⟨Z682,Z3579,Z682,Z682⟩,Z1430,Z2188,Z2712⟩,⟨⟨(R Z868 u2 2),Z3786,(R Z868 u2 2),(R Z868 u2 2)⟩,Z1640,Z2336,(R u120 Z2841 120)⟩⟩,⟨⟨⟨(R u65 Z403 65),(R Z3210 u122 122),(R u65 Z403 65),(R u65 Z403 65)⟩,⟨(R u6 Z1071 6),Z4057,(R u6 Z1071 6),(R u6 Z1071 6)⟩,Z1881,Z2463⟩,⟨⟨Z574,Z3390,Z574,Z574⟩,⟨Z1286,Z4157,Z1286,Z1286⟩,(R u120 Z2051 120),Z2613⟩,⟨⟨(R u71 Z723 71),Z3644,(R u71 Z723 71),(R u71 Z723 71)⟩,Z1462,Z2252,(R Z2750 u125 125)⟩,⟨⟨Z898,Z3830,Z898,Z898⟩,(R u65 Z1685 65),Z2361,(R u120 Z2894 120)⟩⟩,⟨⟨⟨(R Z442 u2 2),(R Z3258 u125 125),(R Z442 u2 2),(R Z442 u2 2)⟩,⟨Z1105,(R (R Z4091 u32 32) u96 96),Z1105,Z1105⟩,(R u6 Z1915 6),(R u57 Z2493 57)⟩,⟨⟨Z612,Z3446,Z612,Z612⟩,(R Z1321 u122 122),(R u121 Z2100 121),Z2647⟩,⟨⟨(R (R Z789 u72 72) u96 96),Z3712,(R (R Z789 u72 72) u96 96),(R (R Z789 u72 72) u96 96)⟩,Z1491,Z2268,(R u120 Z2783 120)⟩,⟨⟨Z951,Z3868,Z951,Z951⟩,(R u100 Z1733 100),Z2381,(R u57 Z2926 57)⟩⟩⟩,⟨⟨⟨⟨(R u6 Z262 6),(R (R Z3074 u58 58) u59 59),(R u6 Z262 6),(R u6 Z262 6)⟩,⟨Z1002,Z4023,Z1002,Z1002⟩,(R u100 Z1828 100),Z2410⟩,⟨⟨(R u27 Z480 27),(R Z3313 u96 96),(R u27 Z480 27),(R u27 Z480 27)⟩,⟨Z1158,Z4124,Z1158,Z1158⟩,(R u7 Z1967 7),Z2544⟩,⟨⟨(R u6 Z651 6),Z3550,(R u6 Z651 6),(R u6 Z651 6)⟩,Z1390,Z2154,(R u100 Z2689 100)⟩,⟨⟨(R u65 Z835 65),Z3760,(R u65 Z835 65),(R u65 Z835 65)⟩,(R u27 Z1547 27),(R Z2323 u125 125),Z2823⟩⟩,⟨⟨⟨(R u1 Z373 1),(R (R Z3180 u58 58) u61 61),(R u1 Z373 1),(R u1 Z373 1)⟩,⟨Z1045,Z4042,Z1045,Z1045⟩,(R u100 Z1848 100),Z2430⟩,⟨⟨(R Z550 u44 44),Z3353,(R Z550 u44 44),(R Z550 u44 44)⟩,⟨(R u57 Z1235 57),Z4142,(R u57 Z1235 57),(R u57 Z1235 57)⟩,(R u71 Z2003 71),Z2579⟩,⟨⟨(R u7 Z694 7),Z3596,(R u7 Z694 7),(R u7 Z694 7)⟩,Z1440,(R (R Z2195 u44 44) u59 59),(R Z2724 u61 61)⟩,⟨⟨Z876,Z3801,Z876,Z876⟩,(R u1 Z1650 1),Z2341,Z2846⟩⟩,⟨⟨⟨(R u65 Z411 65),(R (R Z3232 u59 59) u61 61),(R u65 Z411 65),(R u65 Z411 65)⟩,⟨(R u6 Z1077 6),Z4062,(R u6 Z1077 6),(R u6 Z1077 6)⟩,Z1889,Z2468⟩,⟨⟨Z578,Z3415,Z578,Z578⟩,⟨(R Z1294 u58 58),Z4165,(R Z1294 u58 58),(R Z1294 u58 58)⟩,(R u57 Z2070 57),(R Z2619 u59 59)⟩,⟨⟨(R u71 Z730 71),Z3663,(R u71 Z730 71),(R u71 Z730 71)⟩,Z1471,Z2256,Z2758⟩,⟨⟨Z905,Z3839,Z905,Z905⟩,Z1701,Z2366,(R u120 Z2899 120)⟩⟩,⟨⟨⟨Z451,(R Z3263 u125 125),Z451,Z451⟩,⟨(R u7 Z1122 7),(R (R Z4095 u32 32) u96 96),(R u7 Z1122 7),(R u7 Z1122 7)⟩,(R u6 Z1924 6),(R u57 Z2502 57)⟩,⟨⟨Z619,Z3483,Z619,Z619⟩,(R u27 Z1333 27),(R u121 Z2107 121),Z2662⟩,⟨⟨(R u1 Z795 1),Z3718,(R u1 Z795 1),(R u1 Z795 1)⟩,(R Z1505 u32 32),Z2280,Z2787⟩,⟨⟨Z975,Z3876,Z975,Z975⟩,Z1760,Z2385,(R u121 Z2936 121)⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R (R (R (R u1 Z18 1) u2 2) u3 3) u5 5),(R u121 Z2944 121),(R (R (R (R u1 Z18 1) u2 2) u3 3) u5 5),(R (R (R (R u1 Z18 1) u2 2) u3 3) u5 5)⟩,⟨Z980,Z3881,Z980,Z980⟩,(R u100 Z1774 100),Z2390⟩,⟨⟨Z460,Z3276,Z460,Z460⟩,⟨(R u7 Z1130 7),(R (R Z4101 u32 32) u96 96),(R u7 Z1130 7),(R u7 Z1130 7)⟩,(R u70 Z1941 70),(R u121 Z2516 121)⟩,⟨⟨(R Z630 u69 69),Z3509,(R Z630 u69 69),(R Z630 u69 69)⟩,(R (R u27 Z1346 27) u59 59),Z2124,(R u120 Z2678 120)⟩,⟨⟨(R u1 Z806 1),Z3733,(R u1 Z806 1),(R u1 Z806 1)⟩,Z1517,(R Z2299 u61 61),(R u120 Z2793 120)⟩⟩,⟨⟨⟨(R u70 Z279 70),Z3087,(R u70 Z279 70),(R u70 Z279 70)⟩,⟨Z1019,Z4029,Z1019,Z1019⟩,(R u100 Z1834 100),Z2415⟩,⟨⟨(R Z496 u3 3),Z3321,(R Z496 u3 3),(R Z496 u3 3)⟩,⟨(R u120 Z1202 120),Z4130,(R u120 Z1202 120),(R u120 Z1202 120)⟩,(R u7 Z1976 7),Z2553⟩,⟨⟨(R u70 Z668 70),Z3569,(R u70 Z668 70),(R u70 Z668 70)⟩,Z1417,Z2165,Z2700⟩,⟨⟨Z849,Z3775,Z849,Z849⟩,Z1575,Z2329,(R u120 Z2834 120)⟩⟩,⟨⟨⟨(R u1 Z383 1),Z3198,(R u1 Z383 1),(R u1 Z383 1)⟩,⟨(R Z1055 u69 69),Z4049,(R Z1055 u69 69),(R Z1055 u69 69)⟩,Z1860,Z2435⟩,⟨⟨Z561,Z3378,Z561,Z561⟩,⟨(R u121 Z1261 121),Z4148,(R u121 Z1261 121),(R u121 Z1261 121)⟩,(R u100 Z2038 100),(R Z2591 u122 122)⟩,⟨⟨(R u7 Z703 7),Z3620,(R u7 Z703 7),(R u7 Z703 7)⟩,(R Z1453 u61 61),Z2218,Z2736⟩,⟨⟨Z886,Z3816,Z886,Z886⟩,(R u65 Z1670 65),Z2348,(R u120 Z2886 120)⟩⟩,⟨⟨⟨Z425,Z3243,Z425,Z425⟩,⟨(R u70 Z1093 70),Z4082,(R u70 Z1093 70),(R u70 Z1093 70)⟩,(R Z1901 u69 69),Z2483⟩,⟨⟨Z596,Z3425,Z596,Z596⟩,Z1307,(R u57 Z2080 57),Z2640⟩,⟨⟨Z752,Z3690,Z752,Z752⟩,(R Z1479 u125 125),Z2261,Z2770⟩,⟨⟨Z928,Z3859,Z928,Z928⟩,(R u100 Z1721 100),Z2372,(R u120 Z2905 120)⟩⟩⟩,⟨⟨⟨⟨(R (R (R (R u65 Z34 65) u66 66) u67 67) u69 69),(R u121 Z3028 121),(R (R (R (R u65 Z34 65) u66 66) u67 67) u69 69),(R (R (R (R u65 Z34 65) u66 66) u67 67) u69 69)⟩,⟨Z989,Z3886,Z989,Z989⟩,(R u100 Z1780 100),Z2395⟩,⟨⟨(R Z469 u66 66),(R u120 Z3295 120),(R Z469 u66 66),(R Z469 u66 66)⟩,⟨(R u71 Z1146 71),Z4116,(R u71 Z1146 71),(R u71 Z1146 71)⟩,(R u70 Z1949 70),(R u121 Z2525 121)⟩,⟨⟨(R u6 Z638 6),Z3519,(R u6 Z638 6),(R u6 Z638 6)⟩,(R u27 Z1377 27),(R (R Z2140 u44 44) u58 58),Z2682⟩,⟨⟨(R u65 Z821 65),Z3742,(R u65 Z821 65),(R u65 Z821 65)⟩,(R Z1529 u96 96),Z2303,Z2804⟩⟩,⟨⟨⟨(R (R u7 (R (R Z298 u3 3) u5 5) 7) u8 8),(R Z3100 u122 122),(R (R u7 (R (R Z298 u3 3) u5 5) 7) u8 8),(R (R u7 (R (R Z298 u3 3) u5 5) 7) u8 8)⟩,⟨Z1032,Z4034,Z1032,Z1032⟩,(R u100 Z1839 100),Z2420⟩,⟨⟨Z513,Z3331,Z513,Z513⟩,⟨(R u57 Z1223 57),Z4134,(R u57 Z1223 57),(R u57 Z1223 57)⟩,(R u71 Z1991 71),(R Z2563 u58 58)⟩,⟨⟨(R u70 Z676 70),Z3575,(R u70 Z676 70),(R u70 Z676 70)⟩,(R (R Z1424 u91 91) u96 96),(R Z2169 u122 122),Z2706⟩,⟨⟨Z860,Z3782,Z860,Z860⟩,(R (R Z1583 u91 91) u96 96),Z2333,(R u120 Z2838 120)⟩⟩,⟨⟨⟨(R u65 Z396 65),(R (R Z3206 u122 122) u125 125),(R u65 Z396 65),(R u65 Z396 65)⟩,⟨(R u6 Z1065 6),Z4054,(R u6 Z1065 6),(R u6 Z1065 6)⟩,(R Z1875 u5 5),Z2459⟩,⟨⟨Z567,Z3385,Z567,Z567⟩,⟨Z1274,Z4153,Z1274,Z1274⟩,(R u120 Z2045 120),Z2600⟩,⟨⟨(R u71 Z717 71),Z3635,(R u71 Z717 71),(R u71 Z717 71)⟩,Z1457,Z2222,Z2745⟩,⟨⟨(R Z895 u66 66),Z3823,(R Z895 u66 66),(R Z895 u66 66)⟩,(R u65 Z1681 65),Z2358,(R u120 Z2890 120)⟩⟩,⟨⟨⟨Z434,Z3255,Z434,Z434⟩,⟨(R u70 Z1100 70),Z4087,(R u70 Z1100 70),(R u70 Z1100 70)⟩,(R u6 Z1909 6),Z2487⟩,⟨⟨Z607,Z3441,Z607,Z607⟩,(R Z1318 u122 122),(R u121 Z2093 121),Z2644⟩,⟨⟨Z772,Z3707,Z772,Z772⟩,Z1487,Z2265,(R u120 Z2780 120)⟩,⟨⟨(R (R Z948 u67 67) u91 91),Z3863,(R (R Z948 u67 67) u91 91),(R (R Z948 u67 67) u91 91)⟩,Z1727,Z2378,(R u120 Z2909 120)⟩⟩⟩,⟨⟨⟨⟨(R u100 Z187 100),(R Z3050 u91 91),(R u100 Z187 100),(R u100 Z187 100)⟩,⟨Z999,(R (R Z4019 u32 32) u96 96),Z999,Z999⟩,(R Z1798 u67 67),Z2401⟩,⟨⟨Z474,Z3302,Z474,Z474⟩,⟨(R u71 Z1153 71),Z4121,(R u71 Z1153 71),(R u71 Z1153 71)⟩,Z1958,(R u121 Z2532 121)⟩,⟨⟨(R u6 Z647 6),Z3531,(R u6 Z647 6),(R u6 Z647 6)⟩,(R u27 Z1384 27),Z2147,(R u120 Z2686 120)⟩,⟨⟨(R u65 Z830 65),Z3757,(R u65 Z830 65),(R u65 Z830 65)⟩,Z1534,Z2313,Z2819⟩⟩,⟨⟨⟨(R (R u71 (R (R Z314 u67 67) u69 69) 71) u72 72),Z3158,(R (R u71 (R (R Z314 u67 67) u69 69) 71) u72 72),(R (R u71 (R (R Z314 u67 67) u69 69) 71) u72 72)⟩,⟨Z1039,Z4039,Z1039,Z1039⟩,(R u100 Z1843 100),Z2425⟩,⟨⟨(R (R Z526 u67 67) u91 91),Z3339,(R (R Z526 u67 67) u91 91),(R (R Z526 u67 67) u91 91)⟩,⟨(R u57 (R u27 Z1231 27) 57),Z4139,(R u57 (R u27 Z1231 27) 57),(R u57 (R u27 Z1231 27) 57)⟩,(R u71 Z1999 71),Z2570⟩,⟨⟨Z686,Z3589,Z686,Z686⟩,Z1431,(R (R Z2191 u44 44) u59 59),Z2713⟩,⟨⟨Z872,Z3787,Z872,Z872⟩,(R u1 Z1644 1),Z2337,Z2843⟩⟩,⟨⟨⟨(R u65 Z405 65),Z3211,(R u65 Z405 65),(R u65 Z405 65)⟩,⟨(R u6 Z1073 6),Z4058,(R u6 Z1073 6),(R u6 Z1073 6)⟩,Z1883,Z2464⟩,⟨⟨Z575,Z3410,Z575,Z575⟩,⟨(R Z1291 u58 58),Z4159,(R Z1291 u58 58),(R Z1291 u58 58)⟩,(R u120 (R u100 Z2054 100) 120),(R Z2615 u59 59)⟩,⟨⟨(R u71 Z726 71),Z3645,(R u71 Z726 71),(R u71 Z726 71)⟩,Z1465,Z2253,(R Z2751 u125 125)⟩,⟨⟨(R u27 Z900 27),Z3833,(R u27 Z900 27),(R u27 Z900 27)⟩,Z1687,Z2362,(R u120 Z2896 120)⟩⟩,⟨⟨⟨(R Z443 u2 2),(R Z3259 u125 125),(R Z443 u2 2),(R Z443 u2 2)⟩,⟨Z1110,(R (R Z4092 u32 32) u96 96),Z1110,Z1110⟩,(R u6 Z1918 6),(R u57 Z2496 57)⟩,⟨⟨Z613,Z3469,Z613,Z613⟩,(R u27 Z1323 27),(R u121 Z2102 121),Z2649⟩,⟨⟨(R (R Z790 u72 72) u96 96),Z3713,(R (R Z790 u72 72) u96 96),(R (R Z790 u72 72) u96 96)⟩,Z1499,(R u100 Z2269 100),Z2784⟩,⟨⟨Z954,Z3873,Z954,Z954⟩,Z1736,Z2382,(R u57 Z2927 57)⟩⟩⟩,⟨⟨⟨⟨(R u6 Z263 6),(R (R (R Z3075 u44 44) u58 58) u59 59),(R u6 Z263 6),(R u6 Z263 6)⟩,⟨Z1003,Z4024,Z1003,Z1003⟩,(R u100 Z1829 100),Z2411⟩,⟨⟨Z481,Z3317,Z481,Z481⟩,⟨Z1164,Z4125,Z1164,Z1164⟩,(R u7 Z1968 7),Z2545⟩,⟨⟨(R u6 Z653 6),Z3563,(R u6 Z653 6),(R u6 Z653 6)⟩,Z1391,Z2156,(R u120 (R u100 Z2690 100) 120)⟩,⟨⟨(R u65 Z837 65),Z3762,(R u65 Z837 65),(R u65 Z837 65)⟩,Z1549,(R Z2325 u125 125),Z2824⟩⟩,⟨⟨⟨(R u1 Z376 1),(R (R Z3181 u58 58) u61 61),(R u1 Z376 1),(R u1 Z376 1)⟩,⟨Z1048,Z4043,Z1048,Z1048⟩,(R u100 Z1849 100),Z2431⟩,⟨⟨(R Z551 u44 44),Z3372,(R Z551 u44 44),(R Z551 u44 44)⟩,⟨(R u121 Z1249 121),Z4144,(R u121 Z1249 121),(R u121 Z1249 121)⟩,(R u71 Z2004 71),Z2583⟩,⟨⟨(R u7 Z695 7),Z3598,(R u7 Z695 7),(R u7 Z695 7)⟩,Z1445,(R Z2196 u59 59),(R Z2725 u61 61)⟩,⟨⟨Z878,Z3803,Z878,Z878⟩,(R u1 Z1653 1),Z2342,Z2847⟩⟩,⟨⟨⟨(R u65 Z412 65),(R (R Z3233 u59 59) u61 61),(R u65 Z412 65),(R u65 Z412 65)⟩,⟨Z1079,(R (R Z4077 u32 32) u96 96),Z1079,Z1079⟩,Z1890,Z2469⟩,⟨⟨Z579,Z3417,Z579,Z579⟩,⟨(R Z1295 u58 58),Z4166,(R Z1295 u58 58),(R Z1295 u58 58)⟩,(R u57 Z2072 57),(R Z2620 u59 59)⟩,⟨⟨(R u71 Z732 71),Z3665,(R u71 Z732 71),(R u71 Z732 71)⟩,Z1475,(R u100 Z2257 100),Z2759⟩,⟨⟨(R u27 Z907 27),Z3840,(R u27 Z907 27),(R u27 Z907 27)⟩,Z1710,Z2367,(R u120 Z2900 120)⟩⟩,⟨⟨⟨Z453,Z3264,Z453,Z453⟩,⟨(R u7 Z1124 7),(R (R Z4096 u32 32) u96 96),(R u7 Z1124 7),(R u7 Z1124 7)⟩,(R u6 Z1925 6),(R u57 Z2503 57)⟩,⟨⟨Z622,Z3486,Z622,Z622⟩,(R u27 Z1334 27),(R u121 Z2109 121),(R u120 Z2674 120)⟩,⟨⟨(R u1 Z798 1),Z3719,(R u1 Z798 1),(R u1 Z798 1)⟩,Z1512,Z2281,Z2788⟩,⟨⟨Z976,Z3877,Z976,Z976⟩,Z1763,Z2386,(R u121 Z2937 121)⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p2458783 ok2458783)
