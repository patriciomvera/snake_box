import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H3_R1_H4_R1_H4_R1_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1_H2_R1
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
private def s2437590 : Store4 := (node (node (node (node (node (node (lf 155655) (lf 14228185172) (lf 155655) (lf 155655)) (lf 1417261) (lf 7449862223) (lf 17114734831)) (node (node (lf 270353) (lf 100066832859176) (lf 270353) (lf 270353)) (lf 11437260579116744491030) (lf 119311441764505) (lf 1720444884832075838)) (node (node (lf 972865490711117960) (lf 131954818023496) (lf 972865490711117960) (lf 972865490711117960)) (lf 140200686117051) (lf 69825498701903) (lf 3227941)) (node (lf 106113677893785) (lf 113812943986883) (lf 129757741613220) (lf 3252619))) (node (node (node (lf 303109) (lf 17046757502) (lf 303109) (lf 303109)) (lf 15906349229) (lf 114912858317001) (lf 7584211025)) (node (node (lf 10403111059) (lf 109963242962996) (lf 10403111059) (lf 10403111059)) (lf 94905178115550791936065562) (lf 104576584825608357357961242) (lf 141304224686273)) (node (node (lf 837756402579759250) (lf 138552827412566) (lf 837756402579759250) (lf 837756402579759250)) (lf 9371810785588751483038) (lf 122610245099727) (lf 3162431)) (node (lf 1351717) (lf 12101424440460528091144) (lf 843817) (lf 3539327))) (node (node (node (lf 7379382255801213173892) (lf 14228267092) (lf 7379382255801213173892) (lf 7379382255801213173892)) (lf 8781505959783715651750) (lf 6107619411) (lf 811091)) (node (node (lf 117110136316053) (lf 123157516910646) (lf 117110136316053) (lf 117110136316053)) (lf 11658617006051033448476) (lf 68725987057749) (lf 3449251)) (node (node (lf 12684861589) (lf 139653278580836) (lf 12684861589) (lf 12684861589)) (lf 1153027620096835744) (lf 123710025212121) (lf 3391829)) (node (lf 96218610196643) (lf 13893214411) (lf 15973564586) (lf 14228168788))) (node (node (node (lf 385041) (lf 92369177608216) (lf 385041) (lf 385041)) (lf 3959840803) (lf 120960776315028) (lf 8255135803)) (node (node (lf 100615985488019) (lf 139650460008506) (lf 100615985488019) (lf 100615985488019)) (lf 139100905971869) (lf 123709890928845) (lf 3195157)) (node (lf 12819112095) (lf 125907571876035) (lf 6778806307) (lf 3408225)) (node (lf 792726454291169416) (lf 13758980293) (lf 139104396091621) (lf 1187975)))) (node (node (node (node (lf 9518817198302440767492) (lf 14630838362) (lf 9518817198302440767492) (lf 9518817198302440767492)) (lf 3288703013) (lf 16040730831) (lf 132507192058063)) (node (node (lf 1450129) (lf 116559507521576) (lf 1450129) (lf 1450129)) (lf 3691421721) (lf 123709622493385) (lf 17249067231)) (node (node (lf 10404224882845128286226) (lf 119860995244116) (lf 10404224882845128286226) (lf 10404224882845128286226)) (lf 140200686117039) (lf 69825364451407) (lf 3309867)) (node (lf 7084274890716363292816) (lf 127007486189767) (lf 7449927751) (lf 3375485))) (node (node (node (lf 1351813) (lf 11275477032) (lf 1351813) (lf 1351813)) (lf 7449468971) (lf 132506252353743) (lf 132507192107185)) (node (node (lf 46732801155093) (lf 123157382692916) (lf 46732801155093) (lf 46732801155093)) (lf 104466222637226) (lf 122060556427466) (lf 1157564759124345024)) (node (node (lf 6241361947) (lf 126458467762266) (lf 6241361947) (lf 6241361947)) (lf 106115691421857) (lf 140202699612319) (lf 3547567)) (node (lf 99517145063587) (lf 114912455614601) (lf 925769) (lf 10200743941))) (node (node (node (lf 630801) (lf 15033171985) (lf 630801) (lf 630801)) (lf 132503030849705) (lf 6107586579) (lf 2089191)) (node (node (lf 7822230220957683957892) (lf 138550679928886) (lf 7822230220957683957892) (lf 7822230220957683957892)) (lf 139101174472891) (lf 68725718556749) (lf 3178765)) (node (node (lf 1302559) (lf 138554572243056) (lf 1302559) (lf 1302559)) (lf 6644359235) (lf 141302345490593) (lf 3408215)) (node (lf 127005338443943) (lf 13893198019) (lf 68727060930605) (lf 15033475168))) (node (node (node (lf 9961593105864873607174) (lf 12886147096) (lf 9961593105864873607174) (lf 9961593105864873607174)) (lf 33538661834773) (lf 1761367) (lf 1711436586065559612)) (node (node (lf 1253401) (lf 14631305306) (lf 1253401) (lf 1253401)) (lf 9298023808194401632412) (lf 139103322218653) (lf 3211543)) (node (lf 14966579355) (lf 117111747322053) (lf 7315693667) (lf 3457383)) (node (lf 96768365985928) (lf 14832771277) (lf 139104396091565) (lf 11275395112)))) (node (node (node (node (lf 1204359) (lf 15301927012) (lf 1204359) (lf 1204359)) (lf 11611234469) (lf 16040714439) (lf 17114718439)) (node (node (lf 1812111379) (lf 125355600674856) (lf 1812111379) (lf 1812111379)) (lf 434217) (lf 1008925627905638600) (lf 1153061708313116862)) (node (node (lf 120407194837147) (lf 131955623329876) (lf 120407194837147) (lf 120407194837147)) (lf 140200551866551) (lf 123710025195735) (lf 3522869)) (node (lf 8265006124671490523280) (lf 7896134315035445444742) (lf 131407143297191) (lf 3473789))) (node (node (node (lf 319495) (lf 12215001142) (lf 319495) (lf 319495)) (lf 12819243183) (lf 132506252353737) (lf 132507057660081)) (node (node (lf 86321931657363) (lf 138550545711156) (lf 86321931657363) (lf 86321931657363)) (lf 104466155389082) (lf 122060489179290) (lf 3187075)) (node (node (lf 6241361941) (lf 125359358771296) (lf 6241361941) (lf 6241361941)) (lf 106115557105825) (lf 9371954918370892693662) (lf 3162439)) (node (lf 99517413531813) (lf 7969930299079227113608) (lf 16040960203) (lf 12080021509))) (node (node (node (lf 1286289) (lf 15435874321) (lf 1286289) (lf 1286289)) (lf 132504104607917) (lf 1531274456545771540) (lf 1892535)) (node (node (lf 47832447049751) (lf 116560715481146) (lf 47832447049751) (lf 47832447049751)) (lf 139100906021037) (lf 123709890977997) (lf 3293453)) (node (lf 6375612447) (lf 111063963566275) (lf 9445746397716005191888) (lf 3539287)) (node (lf 127005875298467) (lf 5167996997) (lf 16980517101) (lf 15436128358))) (node (node (node (lf 1302663) (lf 119856968712216) (lf 1302663) (lf 1302663)) (lf 12617949348) (lf 1540282755446259734) (lf 140754468831452)) (node (node (lf 119307817394327) (lf 16107700336) (lf 119307817394327) (lf 119307817394327)) (lf 69823216705583) (lf 9298167940976811278492) (lf 3195163)) (node (lf 8191210140627843104918) (lf 7822338331541218279556) (lf 7315693637) (lf 3162479)) (node (lf 11745468587) (lf 15906611405) (lf 1957999) (lf 12214919222)))) (node (node (node (node (lf 1597587) (lf 16107233392) (lf 1597587) (lf 1597587)) (lf 12685025453) (lf 62128917192781) (lf 17114718383)) (node (node (lf 5570224147) (lf 139649252048936) (lf 5570224147) (lf 5570224147)) (lf 1531963) (lf 1794139) (lf 141304358904033)) (node (node (lf 102815008776339) (lf 123159664394326) (lf 102815008776339) (lf 102815008776339)) (lf 140200551833759) (lf 123710025162959) (lf 3391803)) (node (lf 11208532131) (lf 44535120453701) (lf 843877) (lf 3383707))) (node (node (node (lf 1368199) (lf 1573009) (lf 1368199) (lf 1368199)) (lf 16040452267) (lf 5839167571) (lf 9445818464107209818288)) (node (node (lf 117108525670547) (lf 109963377180726) (lf 117108525670547) (lf 117108525670547)) (lf 68723570860077) (lf 68725718605909) (lf 3260675)) (node (node (lf 14832345243) (lf 139653010145376) (lf 14832345243) (lf 14832345243)) (lf 1153027620231151792) (lf 1585320401457348640) (lf 3178833)) (node (lf 6641602578041397330052) (lf 972891882211803272) (lf 15973843146) (lf 12483338298))) (node (node (node (lf 1679517) (lf 16912449553) (lf 1679517) (lf 1679517)) (lf 8855301943827497320592) (lf 121510599237781) (lf 8389615707)) (node (node (lf 118207768879251) (lf 125356808634426) (lf 118207768879251) (lf 118207768879251)) (lf 139101174472885) (lf 139103053766869) (lf 3260687)) (node (lf 4228112407) (lf 55531042086981) (lf 9445746397715736690848) (lf 3490139)) (node (lf 1384489) (lf 6241755205) (lf 15906676941) (lf 16912523388))) (node (node (node (lf 1695903) (lf 131951596797976) (lf 1695903) (lf 1695903)) (lf 103366241058964) (lf 14430036119) (lf 1153060608667254972)) (node (node (lf 7969714099905612644488) (lf 119860189937736) (lf 7969714099905612644488) (lf 7969714099905612644488)) (lf 11732412989545260630046) (lf 53332690034775) (lf 3211553)) (node (lf 106113677910173) (lf 1630279) (lf 15839568036) (lf 3359091)) (node (lf 11745452195) (lf 6376005711) (lf 69826438291535) (lf 1572999))))) (node (node (node (node (node (lf 286727) (lf 14362001415) (lf 286727) (lf 286727)) (lf 3288703019) (lf 14027448523) (lf 16175194319)) (node (node (lf 663569) (lf 102265856147496) (lf 663569) (lf 663569)) (lf 105015642742935) (lf 123709622509769) (lf 1720444884831944766)) (node (node (lf 1269787) (lf 138551887888456) (lf 1269787) (lf 1269787)) (lf 106115691372719) (lf 69825498701855) (lf 3309861)) (node (lf 123705863938201) (lf 118210990497987) (lf 1892455) (lf 3449251))) (node (node (node (lf 565253) (lf 10200743953) (lf 565253) (lf 565253)) (lf 8707709976289488486564) (lf 132505178595533) (lf 13577312605488510795824)) (node (node (lf 84672462880915) (lf 116560312827956) (lf 84672462880915) (lf 84672462880915)) (lf 105016045559979) (lf 122610379350219) (lf 141304224555201)) (node (node (lf 981871590655615122) (lf 139652339056726) (lf 981871590655615122) (lf 981871590655615122)) (lf 9371810785588483047582) (lf 140202699612375) (lf 3277119)) (node (lf 55528894275619) (lf 114912455614661) (lf 925797) (lf 139269))) (node (node (node (lf 7379454313395251101828) (lf 14362001425) (lf 7379454313395251101828) (lf 7379454313395251101828)) (lf 106114751783085) (lf 5839151171) (lf 811059)) (node (node (lf 117110136348821) (lf 125356540198966) (lf 117110136348821) (lf 117110136348821)) (lf 106115557187765) (lf 53332555767837) (lf 3514795)) (node (node (lf 14832345237) (lf 131956831289446) (lf 14832345237) (lf 14832345237)) (lf 4765294659) (lf 141302345490649) (lf 3424597)) (node (lf 100616656707747) (lf 120410282221763) (lf 1941613) (lf 14362001413))) (node (node (node (lf 647185) (lf 98966247473176) (lf 647185) (lf 647185)) (lf 1482805) (lf 118761551593620) (lf 2072701)) (node (node (lf 7895918115861830975622) (lf 13423345736) (lf 7895918115861830975622) (lf 7895918115861830975622)) (lf 7084401006900703232156) (lf 139103322218709) (lf 3227925)) (node (lf 14966595743) (lf 117111747289283) (lf 6913024067) (lf 3440993)) (node (lf 96768366002340) (lf 14832738507) (lf 132507057823949) (lf 10200743943)))) (node (node (node (node (lf 1204357) (lf 15033171975) (lf 1204357) (lf 1204357)) (lf 7315234853) (lf 14966972619) (lf 132507192058031)) (node (node (lf 1712273) (lf 117659019165736) (lf 1712273) (lf 1712273)) (lf 450613) (lf 123709622493337) (lf 17249067199)) (node (node (lf 10404368998033204142098) (lf 123159530176596) (lf 10404368998033204142098) (lf 10404368998033204142098)) (lf 140200686117023) (lf 69825364451359) (lf 3375413)) (node (lf 8264866511433774596240) (lf 127008023060679) (lf 13208364209366475784230) (lf 3391869))) (node (node (node (lf 1613957) (lf 12080021521) (lf 1613957) (lf 1613957)) (lf 7449600047) (lf 123709085556937) (lf 141303419363537)) (node (node (lf 46732801187861) (lf 125356405981236) (lf 46732801187861) (lf 46732801187861)) (lf 104466222637210) (lf 122060556427418) (lf 1157564759124213952)) (node (node (lf 2214830101) (lf 131956025983066) (lf 2214830101) (lf 2214830101)) (lf 141300197744829) (lf 9371954918371161194702) (lf 3178821)) (node (lf 125905424130211) (lf 119310502125705) (lf 925737) (lf 10201636888))) (node (node (node (lf 368669) (lf 15033573472) (lf 368669) (lf 368669)) (lf 132504104607919) (lf 1744981) (lf 2089175)) (node (node (lf 1237015) (lf 139650191573046) (lf 1237015) (lf 1237015)) (lf 103916399665325) (lf 68725718556701) (lf 3195149)) (node (node (lf 2214846491) (lf 139654083887216) (lf 2214846491) (lf 2214846491)) (lf 13356277955) (lf 141302345474265) (lf 3424599)) (node (lf 127005875314855) (lf 14698537163) (lf 68726792429613) (lf 15301640197))) (node (node (node (lf 1302673) (lf 109961363914776) (lf 1302673) (lf 1302673)) (lf 4094074901) (lf 1540282755446358086) (lf 1711436585126035516)) (node (node (lf 1677910037) (lf 15033958496) (lf 1677910037) (lf 1677910037)) (lf 9298010295745849426076) (lf 139103053717709) (lf 3277079)) (node (lf 12819095703) (lf 125907840344261) (lf 6778806341) (lf 3178857)) (node (lf 1400875) (lf 15906513101) (lf 139104127590605) (lf 12080021511)))) (node (node (node (node (lf 1335431) (lf 15435874311) (lf 1335431) (lf 1335431)) (lf 12684992683) (lf 16040845519) (lf 16040911055)) (node (node (lf 3422724115) (lf 126455112319016) (lf 3422724115) (lf 3422724115)) (lf 434201) (lf 1008925627905638552) (lf 141304359002353)) (node (node (lf 102814874558611) (lf 138552693194836) (lf 102814874558611) (lf 102814874558611)) (lf 140200551866543) (lf 123710025195727) (lf 3522871)) (node (lf 2885984291) (lf 8486466157489772093574) (lf 15503777959) (lf 3506557))) (node (node (node (lf 581639) (lf 12482723857) (lf 581639) (lf 581639)) (lf 16040468655) (lf 8265082710607389065360) (lf 1153054011731837136)) (node (node (lf 99516071190675) (lf 139650057355316) (lf 99516071190675) (lf 99516071190675)) (lf 1548349) (lf 1810525) (lf 3195139)) (node (node (lf 10805813403) (lf 126458870415456) (lf 10805813403) (lf 10805813403)) (lf 141300197728433) (lf 9371950412022486253726) (lf 3342663)) (node (lf 125905692598437) (lf 936859236700815496) (lf 16040960171) (lf 12080685108))) (node (node (node (lf 1417361) (lf 15436226662) (lf 1417361) (lf 1417361)) (lf 132504104607913) (lf 1531270608053633044) (lf 1761463)) (node (node (lf 84022336846697872777953286) (lf 117660227125306) (lf 84022336846697872777953286) (lf 84022336846697872777953286)) (lf 139100906021021) (lf 139103322218715) (lf 3326221)) (node (lf 2080595991) (lf 1613893) (lf 8302034753247350751392) (lf 3359067)) (node (lf 8486285992611741450374) (lf 7315497035) (lf 16175177933) (lf 16107044869))) (node (node (node (lf 1433735) (lf 123155503644696) (lf 1433735) (lf 1433735)) (lf 12617949332) (lf 12617996332616565440534) (lf 140754468831420)) (node (node (lf 119307817394325) (lf 16913006716) (lf 119307817394325) (lf 119307817394325)) (lf 69823216705567) (lf 9298154428528259072156) (lf 3244315)) (node (lf 1318945) (lf 8412634141899923931268) (lf 7315693605) (lf 3285391)) (node (lf 102815948431523) (lf 8707854109071898132676) (lf 69826572574823) (lf 12482723847)))) (node (node (node (node (lf 1597603) (lf 16912449543) (lf 1597603) (lf 1597603)) (lf 15906250925) (lf 62128917192777) (lf 9372026984762097385646)) (node (node (lf 5570256915) (lf 100067638165556) (lf 5570256915) (lf 5570256915)) (lf 33539064487963) (lf 52233044189211) (lf 141304358904001)) (node (node (lf 120407194820755) (lf 125358687682646) (lf 120407194820755) (lf 120407194820755)) (lf 7084410014100092207262) (lf 123710025162911) (lf 3440955)) (node (lf 11476967587) (lf 4899528773) (lf 6913040457) (lf 3408255))) (node (node (node (lf 1630343) (lf 13422362641) (lf 1630343) (lf 1630343)) (lf 12819226791) (lf 6107603027) (lf 1153054011731607728)) (node (node (lf 117110136283283) (lf 116560447045686) (lf 117110136283283) (lf 117110136283283)) (lf 68723570860061) (lf 68725718605901) (lf 3293443)) (node (node (lf 10805813397) (lf 126459138850916) (lf 10805813397) (lf 10805813397)) (lf 1153027620231151776) (lf 12986944728738600452128) (lf 3211601)) (node (lf 8412490009117514285188) (lf 1663051) (lf 15973843114) (lf 1572997))) (node (node (node (lf 1679533) (lf 16912621692) (lf 1679533) (lf 1679533)) (lf 3959857203) (lf 119311307415701) (lf 8389615675)) (node (node (lf 100615985504407) (lf 126456320278586) (lf 100615985504407) (lf 100615985504407)) (lf 139101174472877) (lf 121510733455517) (lf 3293455)) (node (lf 6375858207) (lf 97926681079912863791333380) (lf 9445746396616225063072) (lf 3277149)) (node (lf 97318121824421) (lf 7315497029) (lf 15906676909) (lf 17046741118))) (node (node (node (lf 1695919) (lf 138548666662936) (lf 1695919) (lf 1695919)) (lf 1499191) (lf 999917878962077846) (lf 2089087)) (node (node (lf 972865490711134356) (lf 123158724870216) (lf 972865490711134356) (lf 972865490711134356)) (lf 106115691405495) (lf 69825498701915) (lf 3277089)) (node (lf 106113677910169) (lf 56630687899719) (lf 129757741613220) (lf 3391859)) (node (lf 12550791339) (lf 7449747535) (lf 69826438291503) (lf 13422362631))))) (node (node (node (node (node (lf 286739) (lf 14362402902) (lf 286739) (lf 286739)) (lf 3020251173) (lf 14027448519) (lf 16175194287)) (node (node (lf 1187977) (lf 12886278184) (lf 1187977) (lf 1187977)) (lf 12282290327) (lf 123709622509721) (lf 1720444884026638398)) (node (node (lf 50031738724379) (lf 139651399532616) (lf 50031738724379) (lf 50031738724379)) (lf 106115691372703) (lf 69825364451415) (lf 3195179)) (node (lf 123708011454621) (lf 127007083520195) (lf 7449927779) (lf 3187075))) (node (node (node (lf 1122437) (lf 10201735192) (lf 1122437) (lf 1122437)) (lf 1433647) (lf 123709085573321) (lf 141303419363565)) (node (node (lf 1220629) (lf 117659824472116) (lf 1220629) (lf 1220629)) (lf 103916399583387) (lf 122610379350171) (lf 141303419248833)) (node (node (lf 1286173) (lf 123159932829786) (lf 1286173) (lf 1286173)) (lf 9371806279240076607646) (lf 122610245099679) (lf 3309887)) (node (lf 88255274378863047984037892) (lf 119310502125765) (lf 827465) (lf 1187845))) (node (node (node (lf 237585) (lf 14362484822) (lf 237585) (lf 237585)) (lf 132503030849709) (lf 5839151123) (lf 679987)) (node (node (lf 6641530511650192507012) (lf 126456051843126) (lf 6641530511650192507012) (lf 6641530511650192507012)) (lf 106115557187757) (lf 68725987057741) (lf 3547567)) (node (node (lf 14832607389) (lf 138553901154406) (lf 14832607389) (lf 14832607389)) (lf 6644342851) (lf 123710025179297) (lf 3490133)) (node (lf 127004935774371) (lf 13758980291) (lf 68727060930661) (lf 14362386518))) (node (node (node (lf 253959) (lf 100065759117336) (lf 253959) (lf 253959)) (lf 4094074931) (lf 120960574849172) (lf 1711436586065690716)) (node (node (lf 7896026205551489900678) (lf 14228652116) (lf 7896026205551489900678) (lf 7896026205551489900678)) (lf 9298023808194401697964) (lf 123709890928797) (lf 3277077)) (node (lf 10671579287) (lf 125907840311491) (lf 6913024035) (lf 3490145)) (node (lf 92919873962120) (lf 15906480331) (lf 132507057823917) (lf 10201653272)))) (node (node (node (node (lf 1335429) (lf 15033491552) (lf 1335429) (lf 1335429)) (lf 7315365933) (lf 16040714443) (lf 140203907735759)) (node (node (lf 1204243) (lf 119858042454056) (lf 1204243) (lf 1204243)) (lf 450601) (lf 119311307448473) (lf 17114718399)) (node (node (lf 87421711769747) (lf 125358553464916) (lf 87421711769747) (lf 87421711769747)) (lf 105015911309487) (lf 69825364418639) (lf 3391797)) (node (lf 8265006124671624773776) (lf 127007486173379) (lf 16040911047) (lf 3416479))) (node (node (node (lf 73735) (lf 12080783412) (lf 73735) (lf 73735)) (lf 11879702699) (lf 132505178579145) (lf 141303419347153)) (node (node (lf 83417800140907063963435012) (lf 126455917625396) (lf 83417800140907063963435012) (lf 83417800140907063963435012)) (lf 855787295844155546) (lf 999920078253801626) (lf 1157564758318907584)) (node (node (lf 4093911069) (lf 138553095848026) (lf 4093911069) (lf 4093911069)) (lf 141300197744817) (lf 8265145767599913156766) (lf 3195205)) (node (lf 99517413499043) (lf 119311039013061) (lf 598057) (lf 11274616837))) (node (node (node (lf 630813) (lf 15301640209) (lf 630813) (lf 630813)) (lf 106114751766697) (lf 51132995624981) (lf 2089143)) (node (node (lf 47832447000599) (lf 12886425658) (lf 47832447000599) (lf 47832447000599)) (lf 103916399665309) (lf 105180088500219139439820828) (lf 3244301)) (node (node (lf 2214846487) (lf 139654889193596) (lf 2214846487) (lf 2214846487)) (lf 13624713411) (lf 141302345441441) (lf 3473751)) (node (lf 100617059360931) (lf 14698504387) (lf 13429734148748914294828) (lf 15301910628))) (node (node (node (lf 1433745) (lf 116558433779736) (lf 1433745) (lf 1433745)) (lf 11363464594523139899412) (lf 1540282755446358038) (lf 141304224653533)) (node (node (lf 88520954929301) (lf 15302393956) (lf 88520954929301) (lf 88520954929301)) (lf 1564735) (lf 139103053717661) (lf 3293463)) (node (lf 14966579351) (lf 125908377215173) (lf 59930162520133) (lf 3309933)) (node (lf 1342097980676988962) (lf 14832738501) (lf 139104127590573) (lf 12080701492)))) (node (node (node (node (lf 1597575) (lf 15436144742) (lf 1597575) (lf 1597575)) (lf 15906218155) (lf 8781650092566125297862) (lf 16040911023)) (node (node (lf 5570207763) (lf 131952670539816) (lf 5570207763) (lf 5570207763)) (lf 335897) (lf 977398781112287384) (lf 141304359002337)) (node (node (lf 120407060603027) (lf 139652204838996) (lf 120407060603027) (lf 120407060603027)) (lf 140200551866527) (lf 140202833862875) (lf 3178809)) (node (lf 6644080675) (lf 8486466157489704943750) (lf 130857387475110) (lf 3539325))) (node (node (node (lf 1122439) (lf 12483436602) (lf 1122439) (lf 1122439)) (lf 11745452199) (lf 8855378520966094717072) (lf 1153054011731837104)) (node (node (lf 117108257235091) (lf 102266795671606) (lf 117108257235091) (lf 117108257235091)) (lf 33539064504349) (lf 53332555817045) (lf 3219847)) (node (node (lf 10537361557) (lf 131956428636256) (lf 10537361557) (lf 10537361557)) (lf 141300197728417) (lf 1843297) (lf 3375433)) (node (lf 125906229469349) (lf 972888033719779464) (lf 15906463915) (lf 12214902838))) (node (node (node (lf 1679505) (lf 16107044881) (lf 1679505) (lf 1679505)) (lf 7084346957107568115856) (lf 1531274456545656852) (lf 139653413519542)) (node (node (lf 87421443301523) (lf 119859250413626) (lf 87421443301523) (lf 87421443301523)) (lf 106115557138605) (lf 123709890977949) (lf 3162383)) (node (lf 4228112411) (lf 55531042021443) (lf 9445746397716005191840) (lf 3391835)) (node (lf 8486322024707362447494) (lf 5436448837) (lf 16175177901) (lf 16107217008))) (node (node (node (lf 1695879) (lf 125354526933016) (lf 1695879) (lf 1695879)) (lf 12148048020) (lf 14967054551) (lf 140754468700348)) (node (node (lf 119307280490633) (lf 17047224446) (lf 119307280490633) (lf 119307280490633)) (lf 69823216672815) (lf 9298167940976408625308) (lf 3277083)) (node (lf 10625473221738958618640) (lf 8412670172895966150788) (lf 130307497435301) (lf 3457393)) (node (lf 11611234467) (lf 1695823) (lf 69826572574799) (lf 12483354682)))) (node (node (node (node (lf 873787397950718084) (lf 16912539772) (lf 873787397950718084) (lf 873787397950718084)) (lf 12684992677) (lf 101553310987325458780586000) (lf 1974385)) (node (node (lf 10134659219) (lf 102266661453876) (lf 10134659219) (lf 10134659219)) (lf 94905178124558541550665770) (lf 51133398278171) (lf 141304358772929)) (node (node (lf 120409073901723) (lf 126458199326806) (lf 120409073901723) (lf 120409073901723)) (lf 9371810785588751548590) (lf 140202833862863) (lf 3522875)) (node (lf 11476983971) (lf 5436416071) (lf 925799) (lf 3441023))) (node (node (node (lf 110512261243017) (lf 13422960712) (lf 110512261243017) (lf 110512261243017)) (lf 16040452263) (lf 5704933443) (lf 1153054011597390000)) (node (node (lf 99516339658901) (lf 117659958689846) (lf 99516339658901) (lf 99516339658901)) (lf 68723570810925) (lf 68725718605853) (lf 3326211)) (node (node (lf 12684894365) (lf 131956697071716) (lf 12684894365) (lf 12684894365)) (lf 9445602264933595480224) (lf 1585320401457250336) (lf 3342673)) (node (lf 8412526040113556504708) (lf 1486230763086635074) (lf 130857723052202) (lf 13422862408))) (node (node (node (lf 918828892453732484) (lf 17046683665) (lf 918828892453732484) (lf 918828892453732484)) (lf 3557187619) (lf 121510330671253) (lf 8523833435)) (node (node (lf 118208171548823) (lf 131953878499386) (lf 118208171548823) (lf 118208171548823)) (lf 139101174472861) (lf 139103053766861) (lf 3326223)) (node (lf 10805829787) (lf 112713432342723) (lf 6913040483) (lf 3318163)) (node (lf 92919941079177) (lf 7315628109) (lf 16980484301) (lf 139271))) (node (node (node (lf 927837191354318982) (lf 139648178307096) (lf 927837191354318982) (lf 927837191354318982)) (lf 4228309015) (lf 123709622509781) (lf 69826438225983)) (node (node (lf 972861642219094152) (lf 125357748158536) (lf 972861642219094152) (lf 972861642219094152)) (lf 106115691405487) (lf 53332690001999) (lf 3293473)) (node (lf 123705863954585) (lf 56630687948871) (lf 15369535652) (lf 3424627)) (node (lf 12550758563) (lf 5302214727) (lf 13503521126143398363182) (lf 13422878792))))) (node (node (node (node (node (lf 548883) (lf 14630469639) (lf 548883) (lf 548883)) (lf 7315234859) (lf 14966989007) (lf 140203907735783)) (node (node (lf 1319057) (lf 109962437656616) (lf 1319057) (lf 1319057)) (lf 104465886920854) (lf 119311441666201) (lf 17249067247)) (node (node (lf 50031738707987) (lf 117661971955796) (lf 50031738707987) (lf 50031738707987)) (lf 140200686117047) (lf 52232909938719) (lf 3244331)) (node (lf 123708011454617) (lf 118211393167559) (lf 6913024071) (lf 3219847))) (node (node (node (lf 1220741) (lf 11274616849) (lf 1220741) (lf 1220741)) (lf 4228243499) (lf 132505178595529) (lf 132507192107217)) (node (node (lf 46732801122323) (lf 119858847760436) (lf 46732801122323) (lf 46732801122323)) (lf 105015911211163) (lf 121510733373595) (lf 1157564759124345056)) (node (node (lf 2214830107) (lf 125358956118106) (lf 2214830107) (lf 2214830107)) (lf 106115691421873) (lf 140202699612367) (lf 3350935)) (node (lf 95119098552483) (lf 119311039013063) (lf 827433) (lf 1187973))) (node (node (node (lf 368657) (lf 14630920282) (lf 368657) (lf 368657)) (lf 106114751783081) (lf 6107586627) (lf 1666398938913718322)) (node (node (lf 7822122132367603810436) (lf 131953610063926) (lf 7822122132367603810436) (lf 7822122132367603810436)) (lf 106115557187741) (lf 68725987057693) (lf 3383707)) (node (node (lf 8117414157133615939732) (lf 139653412798566) (lf 8117414157133615939732) (lf 8117414157133615939732)) (lf 5033746499) (lf 123710025113761) (lf 3359063)) (node (lf 100617059377319) (lf 14698520779) (lf 68727060930637) (lf 14630821978))) (node (node (node (lf 385055) (lf 102264782405656) (lf 385055) (lf 385055)) (lf 3557187605) (lf 990910679573102740) (lf 1711436586065690684)) (node (node (lf 7896026205551422750854) (lf 14362869846) (lf 7896026205551422750854) (lf 7896026205551422750854)) (lf 9298023808194401697948) (lf 139103322218701) (lf 3162391)) (node (lf 12819095707) (lf 125908377182403) (lf 1876069) (lf 3514795)) (node (lf 96768366002312) (lf 14027432133) (lf 139104396091597) (lf 11274616839)))) (node (node (node (node (lf 1597573) (lf 15301640199) (lf 1597573) (lf 1597573)) (lf 11879686315) (lf 14966972615) (lf 140203907735727)) (node (node (lf 1543675923) (lf 123156577386536) (lf 1543675923) (lf 1543675923)) (lf 450585) (lf 123709622395033) (lf 17114587327)) (node (node (lf 102815008792731) (lf 126458065109076) (lf 102815008792731) (lf 102815008792731)) (lf 105015911309471) (lf 69825364418591) (lf 3424565)) (node (lf 8265006124671624741008) (lf 127008023044291) (lf 16040911015) (lf 3441021))) (node (node (node (lf 188423) (lf 12214255633) (lf 188423) (lf 188423)) (lf 11879702695) (lf 132506252353741) (lf 141303419347121)) (node (node (lf 83418980732527781374738436) (lf 131953475846196) (lf 83418980732527781374738436) (lf 83418980732527781374738436)) (lf 103366643761306) (lf 120960977551514) (lf 3162371)) (node (node (lf 4093878293) (lf 139652607492186) (lf 4093878293) (lf 4093878293)) (lf 141300197744801) (lf 9371954918371161194654) (lf 3342661)) (node (lf 125906229436579) (lf 972891882211819716) (lf 13282160192310947151912) (lf 11275378728))) (node (node (node (lf 9887797121271134814212) (lf 15302008932) (lf 9887797121271134814212) (lf 9887797121271134814212)) (lf 132503030833321) (lf 1531274456545771588) (lf 1892567)) (node (node (lf 47832446984211) (lf 109963645616186) (lf 47832446984211) (lf 47832446984211)) (lf 139100906021045) (lf 123709890978005) (lf 3260685)) (node (lf 4228128799) (lf 13624729795) (lf 141302345375905) (lf 3490135)) (node (lf 127005338427555) (lf 981897982156300482) (lf 16175177957) (lf 15435874309))) (node (node (node (lf 1695889) (lf 117657945423896) (lf 1695889) (lf 1695889)) (lf 103915996881045) (lf 1540278906820018198) (lf 141304224653501)) (node (node (lf 119307280507029) (lf 15436611686) (lf 119307280507029) (lf 119307280507029)) (lf 69823216705591) (lf 8265136760400524181660) (lf 3162395)) (node (lf 14966841503) (lf 125908377247941) (lf 59930162520101) (lf 3342701)) (node (lf 102816082665643) (lf 15906480325) (lf 9298240007367613317292) (lf 12214255623)))) (node (node (node (node (lf 1335443) (lf 16107044871) (lf 1335443) (lf 1335443)) (lf 11879686309) (lf 1712209) (lf 17114718415)) (node (node (lf 1812127763) (lf 138549740404776) (lf 1812127763) (lf 1812127763)) (lf 1405152774043533336) (lf 1008925627905540248) (lf 141304359002305)) (node (node (lf 120409073885339) (lf 119861129461846) (lf 120409073885339) (lf 120409073885339)) (lf 140200551833775) (lf 123710025195679) (lf 3359035)) (node (lf 6644129827) (lf 1646665) (lf 7584145509) (lf 3359103))) (node (node (node (lf 1237127) (lf 1572881) (lf 1237127) (lf 1237127)) (lf 12819226795) (lf 8855446076609906966672) (lf 1085498367919390896)) (node (node (lf 99516339626131) (lf 12886392886) (lf 99516339626131) (lf 99516339626131)) (lf 68723570860085) (lf 68725987057755) (lf 3227907)) (node (node (lf 12684861595) (lf 138553498501216) (lf 12684861595) (lf 12684861595)) (lf 869299194305052832) (lf 1585320401457348688) (lf 3244363)) (node (lf 125906229502117) (lf 972891882211819656) (lf 16040681643) (lf 12482723845))) (node (node (node (lf 1417373) (lf 16107315312) (lf 1417373) (lf 1417373)) (lf 8855234388183685070992) (lf 121510599237829) (lf 8523849851)) (node (node (lf 100615582834835) (lf 123157785346106) (lf 100615582834835) (lf 100615582834835)) (lf 106115557138589) (lf 121510733455565) (lf 3211535)) (node (lf 6375596059) (lf 55531042054213) (lf 9445746397716005126304) (lf 3440987)) (node (lf 8486322024707295297670) (lf 7315529805) (lf 16980484325) (lf 16912449541))) (node (node (node (lf 1433759) (lf 126454038577176) (lf 1433759) (lf 1433759)) (lf 103366241058964) (lf 14564384919) (lf 139104060407996)) (node (node (lf 720660063086346376) (lf 116561655005256) (lf 720660063086346376) (lf 720660063086346376)) (lf 69823216672799) (lf 1826911) (lf 3178785)) (node (lf 88521357631641) (lf 8412670172896167501956) (lf 15839568068) (lf 3482023)) (node (lf 12550774955) (lf 5436465223) (lf 69826572574767) (lf 1572871)))) (node (node (node (node (lf 172037) (lf 17046683655) (lf 172037) (lf 172037)) (lf 15906218149) (lf 101553901283135817486237712) (lf 7584211053)) (node (node (lf 10403094675) (lf 12886376500) (lf 10403094675) (lf 10403094675)) (lf 94905178124558541550665754) (lf 104576584825608357357961290) (lf 141304224686305)) (node (node (lf 120409073868947) (lf 131955757547606) (lf 120409073868947) (lf 120409073868947)) (lf 9371810785588751548574) (lf 140202833862815) (lf 3277117)) (node (lf 93469629776035) (lf 5436416069) (lf 843849) (lf 3506559))) (node (node (node (lf 6198790635083801870468) (lf 14227767313) (lf 6198790635083801870468) (lf 6198790635083801870468)) (lf 16040583343) (lf 5704933395) (lf 1007715)) (node (node (lf 117108525703317) (lf 119858981978166) (lf 117108525703317) (lf 117108525703317)) (lf 68723570810909) (lf 53332555767885) (lf 3350935)) (node (node (lf 14832378013) (lf 138553766936676) (lf 14832378013) (lf 14832378013)) (lf 1153027620231053472) (lf 1585320401323032608) (lf 3375445)) (node (lf 1368103) (lf 113813212455107) (lf 15839346858) (lf 14227767301))) (node (node (node (lf 253969) (lf 17046839422) (lf 253969) (lf 253969)) (lf 3959873587) (lf 120960776315076) (lf 8523833403)) (node (node (lf 118209782161559) (lf 138550948364346) (lf 118209782161559) (lf 118209782161559)) (lf 139100905971885) (lf 139103053766813) (lf 3178773)) (node (lf 10805829783) (lf 117111478853827) (lf 6778806339) (lf 3375457)) (node (lf 97318121808009) (lf 14027432139) (lf 16980484269) (lf 1187847))) (node (node (node (lf 1187857) (lf 98967321215016) (lf 1187857) (lf 1187857)) (lf 34638307680279) (lf 119311441764553) (lf 1720444884832075870)) (node (node (lf 972865490711134344) (lf 126457259802696) (lf 972865490711134344) (lf 972865490711134344)) (lf 106115691405471) (lf 69825498701911) (lf 3195173)) (node (lf 123708011454623) (lf 98531217785703672605851654) (lf 129757741613220) (lf 3506547)) (node (lf 837765199746654370) (lf 7449731143) (lf 16175194343) (lf 14227767303))))))
set_option maxRecDepth 524288 in
private def p2437590 : Prog := (q (q (q (q (ReplayFast.packedGroup 6 0xa544144a61811602141dc4a5f810e021403587e10202038a52ec0cb108a02944bec43912f9296e19f883894b303342364a57876e20f252ac08b011218042e8863894a717c431b4a518872113a527c43908a128ee0448085051e28ea526c05500a211642774a4b8d2619ca524c6930ce1291e04480850b4e07a44144a4589fe19fa521c4430d5d1ace3c386b28d971b2c0344a418112021c1458a311071265e04580890d26265a364c6c9009d28fe044808705160cdc17d8830947b0c0419e4a3b83ce072c4184a39887202a42284a3786f21ac61a983b28d5f1ac43574a3586f611aa518ca31106128ce1598341107128c6183833e85cf0d341f0837485cb0b9c02b82e4937b1a8451889ad0bce26f2518c6750ce613b44f24a2f8cae19a43c486c70f2e25a24f3c42f13cd28b60e581e6935b0b744d64a2b87d60f9c2bb4a299452139c2f58670945326fc338867309d226b2513c971079d28962be87cc92ef137c4bb4a23881a100c31d4a218c1a109c31d4a1f830e03fa50ec48f0ab1286e16c8272943314642a849878c16261a4ecc13f07e2276250bc253067128560e081e49427170c2bb4a1185de278a507c21d00b928363328a0b934a1e22504c99b08d5281e3c1874a8daf1b5c2354a058f321d1a391c06905f21b643b98722940706d42bc4a018ba219c24ffc1b513fb173c2bc49db8dce1e1437b43f987f2276a4fdc247066d27e616182708dbb094c19b46bf80d21afc36e49f7856e0a7a3a0c7410f1a1d824fac2cf0ced27ce08f82b093e3178c02e49ef85b219d24f6c5cf0c6d17e62fc867e93d70db42bb49e98bce18f24f3c5e30c7927962f389d88d831b043a149e389fe1a0a4f0c67f13bf26943af4745847601f2361c7450cd21b0c3c949dd8a0214f44edc3fb0cfd1c363c6870c93b317a402e49d786d2117a377c7850ddd27560b7832293a71a0c20086808de31e1c37849d1877e0d424e7c46b07fe19fa4e6c253067d272e16782aa938f008c00f89c693930dbc02e49c78872114a4e2c521079612c24e1c2c9055527061b1845e937f17b402e49bd89d619c24ddc78d0f152666011801f133126e627b8682936f0c044b549b589f61a0a4d9c253068126c61e684b08e23133c25546c58d8a1c424d7c25303cd26b616d805c93571b0c3a249a98f1a1d024d3c1b503c526963cc8796934706d413849a1896e19a238bc6c70e2d267e1b683b8933b175c339499b8e961e0c3ce49998876114a4cbc6070c75265616c834093271a5c16c867293230fb402e497187c625c24c7c57d0af20fbc2f2805c92eb10444ba498d83fa17024c3c60900f925d611f807c92e70f94257497187ca19c23b4c7770ed11a1e343897312711a1e4c389370d0e25d40fd81fd03ee212c40687c90cba25c449283cd07960f1c00e807d00ba047c26f898a92e7261c49b8973130e24dc4ba86870b6a19dc4ba86870b6a261c49b81f710961f241f1805d027226324c3c68712ea07ec0fe81f7109620343e486570cb224e449283cd07960f1c00e807d00ba261c08f8315028a0aaa4c6c6730d160aaa4c5c2ab02de12aa4c3c68712ea07ec0fe884b101a1f2432b8659127224941e6898b003a261608f84aa93030d5c227497d88da114436bc9870e8d1a1e4ba81fb03ee212c40687c912fa1a1c49c86570cba24dc492811d022e01f42ee805d0b72137420984a88d0f25f44ba81fb03ee212c40687c90d0e24dc32c8925023a045c4c586d700ba12a44b3c3f10b711a1e4c2868712ce19d2343c97d130a212c3e481390bba260434386729303212c3e481390bba16e24bec991130a260425889250cba24e432c8937131a263c336897d0d21263e4c289810962249432e89390cb2263c49b499192ea26144c084b1124a197449c8659126e16cc4c7c9670ce52636155868b0ce926064c2897503f607dc4c089250cba24e434782aa9303212c40687c9095e262c49c8657126e260426f805c930b25d40fd884b101a0a944c2893912e624dc32c89250962262e294852700f926260538450930f1b1c39f498592ea0a940fb884b0f92195c32e8937124a0b4c02e898189ba12ba4bbc4dd00b925d64ba82af101a212c4bb893913021b5c2e085bb12ea1f244bf89370cb224941e5807d13070c4c158498192ee24e44ba8315056125fe16985dc92ef25d442587c90cae24dc4bb82af12e3195c49b82d312e125de2df85dd05a60aba4bac84b101a1f244bb813712ea04744bc86d71272195c4b889370bba16fa4bcc5bb0b8208841f2805c92eb25d44bbc84b101a1f244bf811d022e0aa44bb85bb0b8217741e5893700fa195c4bc497f924a197449c82a912fb0c04475497b8476067a4bcc313127125de0b3884b101a1f2411f807d0c2e103449c85bf0cae197449b8925022e17724bac9250cb224dc4b9c2c911d525c642587c90cae197449b892505a20f1c02e46d78c32185c03e46cb8dae1ad602786b50d951abe357800892df0f342df45dd8bbe177402e496d8796149c254496b85860aaa4b4c2ef0d01259e34b88ea92cb1b5c03446c18d821e3a4b1c34d0b712586060846292bf23bc4aec59d11e1256e0da857c92b322b42ce88ae92a725444a988b692af243c4aac59d1221254e4a9828d036a22124a9c27112a322dc145889e929f253c49d859d1279253e2cc85a31285) (q (ReplayFast.packedGroup 6 0x16842cf890d111223dc1298337058e0b142f28aa380ba2a861b58576953f0ac4154813712f127c614588a305860cda2f2c5e513e12a6614588e505f622ea398c7850e612a5e12f82ef053d0c7e25584a9044204dc4b8805c863b0c7c03b831c825b1e3c3b184c7025a19a2548c2f70a1e1a0a541c4ed09d60172540c4e709d2017227ec4fd0a7a0fdc2354a7584ea09c40a080c694e70fac219477b8ef6191a531c1ab0af11d1601c874493030924307863a919f234446788d50876260252ec7f900f91b563c286d494af009c0a089e492fb191c4be846a8ee31e143b84695909e298c42985a30d2a215a522c64910bd27b61bc89ec8dd701a406986d90ee61baa4f6c0cb08dd265e32b8a448eef195c3324747811602242ff89ec8d831b0422747438f061d0a322c64508a10e2e42287470ca60e2c41885410116021c028805514fa0a3c27a8825090a1562096c12d0a710e2e418838b10ae1ddc028805514fa13d23a3c8450716215c32988310112021c14588390e8e20b2389c7290e251a562ff8a7289e316642cf884f107a11fc363441b836a078203fc5410116021c028805500fe106c277869509e5106e20d884f09e229323a5c64b10bd13c652e84f10c9e2112278c4f109c6212c42384f90882297420d884f00fe022c0428a73132e17c442f865d0cfe1e743c1874b08d60de42d28a5694cf022c04287e100de0edc1dc835f07292976429841b14c513c620d884f00fe014402a84f10a82022c04385590eee29362d18856933f022c04485c3132b17fc31b46c78b3e1b1a3cbc5f10d011dde352883888371504045807f010e014402a841b09e2156427988390d4a1dda363c7651079106e20d86c714ea215a363c41b0a961b1c41e807f00a201543b284ee8d8f106c52e861d08361b1c2a5884a8d8f14d454b86ac8837106c03f85410116021c02880550ab213bc363877790ae1d945404775836a20b23b2c08b010a267a363c08b01122a4223bc7770ee9106e2eb86c710ae17c403f88470a82022c043805100aa11dc42f841b09de1a562ac854b8d4620e220dc65d0966138c42584fb0cfe1e5c3cc875f0836152a23bc4770d8e01fc2a0808b010e01b4028806f00aa160c30d876509de1a542ac47658d8e27ac4ca46c780fe1504045808700a201542f085ff10a61d9436384ee8ecb1a7c2ac46c78b3e152e2bb836d107901fe028805500fe1b1c422847d09e6152c242814b10491b1e03f854b00a201543638a4d09e6211c282876510bd293642386c70a0a217c03f854b1499296e300869094ab022c0448a83132b2a5441e46c7932a217c03f854b108e12cc36384e31082052c412848f107a19742208089010e29543c1879d14b529563a1874b089e0e6c235414b8526052a363c07f0a9612cc363885a932b01fc2a5805100aa26542798a4d891629064128a31107126562a587659482052e533882c80ff211c043808500a2015442584ef09e2293403f80f7029511de32488528297052c42f882510721a5c518414b904a115c42584b309f6052c23f883d052620b44ca87650ece1e7c23b49958112021c20d885710721d1e350899488ef13ec32e867f0be229cc54a414b909613ec4128845092e110423b87830f3a052a23bc08b010a1d2c23583790765052e32e8a9880ff032c52a885f09f6197403f882508ee2114220846d0e9e1d9c3cf8a9880ff197427d87df00fe12cc0748481108a110423687490e8e1d3c3c687990ece1d543af879f094214e429b89e30cfe049c0a583f904562a7603486d90ee61bec0ba4a9b8be218e254cc089010e278c14982ed105a20e416c8336952f1a8454ac5a910ad2a4e4ef85389523178431c4a55896611dc52a4a3b852a28ec4144a558c9a211427c8441019601ac3f080e5091a11b441e87470f321d7c20d8a5510ad2a3e3b38764951b0cdc4a94a898d3a20e2530c1fd0561150653088570a822a164128089010a0a3c14a8a8494ff29fc41445419512298442b8541010e02140608101091a2a02544ca8910592a2e32d82b70cd12a265308a8790ae0224042828b05222a1641888290b3a29fe516885294c329fc530869b107129865308a7e9507180431d4a7f94fe1504037806b0a62133c2994a818b5220f253fc5410ca620c453ec087010a0a2c147882d104a1204060810094f7282c33446c78cae02240438a7b0f121b1c3cb8a5b8d060bb452d4a7b8112021c519ca330cd129e629c866914ef26ec3b04a65817609da52ac69314a91506532854110ae174404580890c7a29d6350883894e7022c044863b0cda18da2a0c54107170e2c537c65310610e2e2d4883d0b3a29bc1c5885294e3193c4294a6f8116021414783b7090e209220dc41b0a6d29b63cf89ab089d29ae06f80fe94d317443394a678112021c4ca883894cb150402a805109ea1444279454180de01ac53285410a6129963448a618d1e02240438a5a92fb1d243c6877a8a8315044be8a61104a02240428293052a20b44148a3b03d2214c0da8a638b32213a518c089010e0a3c5184a61810e021407f4a5d8d2e20e236bc6d7149d25f60658841108a13dc2598087010a2974416897d014a02a452fc1011049297652e80cb108a10e4043808500d61f8423687470d8e1cfc2278a5f0202039252fc35314be035c4128a61107a0d5c4278275036a) (ReplayFast.packedGroup 6 0x1fe64a085a711311fd611c823d033d1fc60fe8ad30b751fb656985b88fd3103c20583508fcb05b407247e1881e0e523ecc7d911991f6e17788b68fb322dc297c2ef0d05009e014802704e914ae29780790a551f5632d865711c1010e04280428fa3118c0a1845e8f8b150426b87c48f93196432d88d48f8f083c2dd47b983361ee23e2c4a309b61eec02e47c186ce1ef61e683508f7716e410a85c08f7308440dc47b58d4628a200ec7d500391eae3e287e08f331f043cc478d8f761e323c3c7b50f0d1e163ec87848f071f243c147818fb61e023bfc7bd0efd1df63d9877c8ef71eac3bd47798fa21de23b9c7cd0ee51d9e3d787668ebb1ee43ae47598f8e1d623d3c2fb13851c9e3d38726806b009401a407d80522742021c025008500fe012803e808300940204015802a01f2009c01300f90046008807c803b206400e47e1900a00723ccc80100391e363fc801c8f0f1fc400e4785903a00723c1c80d00391e06410801c8eff1ff400e477d8fda00723bdc7e500391de640a801c8ee7204400e47678fd200723aec7f500391d66404801c8e4f1f8400e407380e60072038c071003900ee01d801c807300e400e4035806a007203ac075003900de01b801c809f1c9c02740098e4e0022034c75d00d11aee3ae86ba8dfb1d7437e46ed8eba1bb2367c7730d9d1af63b986bc8d731dcc35c46b78f021ada380c7810e011b8e3c086e28e0b1e1c38246ff8f0e1bfa370c7870dc11c863c287208dcf1e1437346d98f061b623aac78d0ef51d4e3c687548e331e3438c46d38f321b4a394c7990ea51c76394871c8e9f1d9c3ac46db8ece1d3a323c77f0c8d1b663be86468da71de432340698db601a2367c6d900d1013e369804e8d9b1b3402746bd8d9e013a004c6bd00111aee35d80088d731ae400446b78d6e00224f8c65f142105d60408174815f007c05749698cbe25a20d2c0210349034e01780d286ff00cc1bf435b80460d6a20ec0830839107e041841e815b007c05649d98cae1a024e8c2111579261e0458a72872b00ec1ca439180760e421c9c03b0725010e01a80428867022c2194437811610da21ac08b0869031601380c4818f009c06340c9804e032212bc08904ad095604482548313021c0c4418f810e063a01fc035007d06460438190808300d4020418b810e062a4bac03b12e9038e01b80e281cb00dc07241d580720752073c03701cd0dc6015837084b3022412c418d810e06320ebc03903ad074e01c81d286eb00ac1ba437380560dca1bbc02b06ed06f601481bc837700a40dd41b9805206e23c5c08715690b9e01582e68e1f17642bc432b93e2094c42087c10656244c1d4c6a113b10cae4f8825307520c0448a880110820bf417f807d05da2a9c487864f130e241c19586350c76288c57085c308521e2c485432b954e243c1d482fb1176200442082fd05fe01f43e0832b15320a3c38788a310da24344fc8273016616940d481b1017a007447b805d070a0d744e84aed807a03fa553c3a905f62a9c45d49f192220ea417d88bb0b4627c2565c3cb09511e2e32b89e30f361e343c58665096612dc5654aeb8aae15440c3849493b30b244ec834095cf0f2c2dc4ae583020d02570c413080e18ea204c635081218f256dc3cb0c2616e2551c03d076d277e4cb89df0a790ea656d83a90bfe24442d1890d15461c3c45d4add807a040256dcaa31176243c553c59913e10ea655188bb154e2bac1d4880110821f0456d82531222255c2d18ae112192b6e19c83a98752094c4888aed0752094c48885a3121a2b6c3e0880106660934123884115c92b6e1d4825312ad2b062da84ae87532a8c45d83a9154f23dc2d289f1921a1c3e1458ac087532a8c45d89f10751153e3c1870e87532bc42a7880110821f041558337075204cc573454f92220cdc57887c11002210456d85490a9e2a9a563c1b30af12a9e15481fd03f607dc5638add154e1052578c90f0b32243419b8957100221043e085cf055216e431b81fb03ee100c216807d02f20172570c24d048e0aac57085d900ba2bbe099833a95db16a447b4aeb8586228c5518ae9851622ea573cad30c6d0ea61298427066e2b740e485950752079a56ecadd00f92b9657085d900ba0aac154811303fa16d400e8ac715c70d841a84ae1855207f4563859503b615e2563c389070a2b1a4f8c33513e12b7e2ec85b907c215da56dcadb0c3a21043e086a70b4624342eb8677055216e41f181f700ba04e41554add82ba0aaa56dc61d0c92255a56cc16905552b5e220890695ab10bc2ab49d98ce6276433a4ad38ba6175402e4ad18bba19ca567c1f705511b5636a8068959b131c15f866885ef0bdc281c5030d052b1e563807c959712a44844ac7958e0aaa368c04f0eba1b42564c1430aa52b1e08c801c958b12dc4844ac38c6a0fac31d4ac19552228a55fc9bb0e911cee32b86668d671acc004472d8e761e1c3964abd833606f255dc03d01ed2ae632c84b70cc915ee1b5857a956f10ac2a94ab183fa0aa2552c3610aed2a8e42087c10ca2243c4ab85990b3e2a9448688f71552228c5518ab0956b0574099818a9547094c01e818103d217940d98aa29567228c558c29310d92abe2208908955b1a94218863a95570e041b083b495530b0c4d14aa787820f2402e801d058e044c1554aa5921e21043e089570b32))) (q (ReplayFast.packedGroup 6 0xd5457c85390daa04ac5144153827e0402084c1090e55025e0a980970215133611381ec8213042439b43fb899a1af43ad410995fe096c08482b705321f541fd8291104e1eb458986830f3a1e6c2a789bb0e322a2c5668667053e0a7426282070ae71b343718701052615ca373c0130ecd15ce10386e1015e09b40c985728dc30014048826d0ae715cc0d246cf8ca6200a1fdcaff053204243ea829107f513f63c98a8f0a7108160c9820503d90fee14982ef11022c0c44287e7104e0bc417982ed0cc60a64047878f0f121e4c50389a5151e19fc1fd84c5098e194c4458099813227741ff817508e211ac37b84450dce034a04cc2f105de0bcc36786bf0df61cf40ba853d0c42107c1ce847108d60264578408f91022c0c3f387ad104e096c15b8a8b159a199c2628b190cfe1e743cf854f140e2a3c329888b09fa1b8435a820b011d13f637486f912ca05d427e4b198b862b344408b030fce1eb441385f10ca6222c58c86b50b962244590c5bb0f7215e258cc6e91632259450383ff163f11c4235809901a5023e13680af011e111423644fd8a7a13f41fb844501a611c258ec2510c792c6e1b6845e96331e743b186f912ca0fe40ba853c95ff1cac08482990faa2bfc39b84c115161e244d28b150d052c5e055826c962b0a44589cb0310412c460c981a49313029c085443f887e262257fc29902121f5457f49cf8a1a273a587c3ff08d52c2e2868a090bf12bfe17882ef05e60bb433182990522223c41387e7110222142608a8b0f121e4c4d28a8f05262c0c1fdc5390cfe14dc0b983fb06760cfc36a82190dee0bac092817495f3140457f410982122be45854b0d915e17cc4564b0b91622c2c44f46b38ac2157c3594b0b905a1ecc1a34b0989fe2bda57ccaf90ab906760ce81fe95e30bcc5784af995f20422583c5d70af12c1621c892295f30a4457c89c2960713fc580c653111507ae0f585ba95ff0fe429b4afd8be623ba3e6c5d70f992bee0fa85ba95f31ebc414834695ef10e42364af382c60cf2508c015002200e24ccc5db0afd0c7e33a831f0ce10d1e39884dd09be0d1a084c10907fb21fc2d088210ca222b2084c1090e6d0e7e1a9845282131cac1fe810915e60a441cf443d887a10fc357439f84b6225c444888d087612d427d839f0cfe17c450889991121284627d8683110a0bb421d8a10873f1e743cf8743151e114422782930a6e14e4052839f104221840b98887090e2bd606f80fa8893112435b4ab590a2204c3654aa78b5a23f2513c1a10af1288e2be8577043e06e24edca2b086520ce2eb8833150619c2419c5ed0ce60874109857f0b7616fc1b3840d144d042608483fd13a220ca1acc4390f3a1e7c3a18a0706b21b624ccc5d70b7219c43398971133127462eb86710ce615dc1f68999828a13ba46ac99b0cfd233e25a8450908f10142194109853204241fec3fd106722c42aec291112d0ff61fe855c903b0bcc17886ca8e570a4444c46db8ca2224a1fec29107f9157641687b30692227a1fec7af10520d2444243558106020429e43498e6213b427583478bba26b4339410994460bb40848a7306922a9c1aa834709f20a4444543d19262246c27c892686930d24330888d0522229a1ccc847002a0044009875886930d241fe4359951e11ac130853686930d24444829111450d261a4888b052222921a4c3470692169c43f434986920d56148888c8693096c21c84b506921b4c323875f0db61d3c29c829308da128414589da86931574324829111250d1e4478291115100261ad80090e5d09861a483f708a2113c053839907aa1caa084c81902122bcc3fc86830f3a1e6c3a18a0706aa0d641fe881d088211ac236826113a22222130c753133212d4228849f089e023c1a383d106ae098240ec9d111150ff64e8889084c300cc13043bd84b61d521acc9d111190d564e8888e8213206446b88d111c21edc3f988d9113a235446984b5103a1a0c1ac843b0f3a26a43a98a07119e294452784a1093e0e5c1aa80ab014e11ac2368ab502a61d54084825d0d6e1bca1acc8d111ae235421d881d096a20cc3f987490ec21e6c235846d0a6e14e4341867f07ee053411586bf0d9e1ccc39e86f507fa12843ab8743119e113c1de839706b217cc20f43fd829a025c0938108877b234446a843b11ae12d4467844f072e0d541bf426187fa2ad43aa826107792ad62ae856115692bce32f8661125d1cc6338867505ba1772395c35b0e561cc4357856506fd2bc617886ea957b14bc3aa879a93b70534082810702ea276c0694ab580660ff41bf80090e6529ce441829111391cde148888e877b0ef435b8736944729cc5114aa791522a6645384f9114929ce326882094471fe440c8a2294531bdc0ba4a23903a288c44185a711b1288e4e189d1111e225c448888910fe222c446825b088212d45088a230f39284625a87af105219fc2f885a3112a28443b18a238e861b642b5844e942314dc29c841702e618cc19d82dd13c9274614885a71155270e4428291113d2086410828d0522226a410c87f0516220240ec65f0cba23523ecc65f0fb1206640c881d124a141448c481d89f613fc48b48199272248c27c892e902b07c42de4811880e103c1db480d83fa2a7a404c599123920161d686369003030c16b82728ffb1ff4440829510c91ff6147828d10c1) (q (ReplayFast.packedGroup 6 0x185438d4af582ca038a313c6270aad2bc6220850508d92b46214863294d305cc55d4a278cba141434149ab888213e42364151898229420a7c43908dd00a62b185650d6d009e2548025882616e2007c14f02a21a0a006c1d3047a26aa005c00d0016003c01287670522009a012c00f001a002c3c6802500520072066c0cd15ed289625c86590cd1286621d84b908a1283e15982aa93a7130454549c98e0206924d5c2350b75260e0fd8982932307ec1584989857a2cca4b2c6a114d1207627d865d0d061284176810305551c7e1c483b285831a8450b402b8d7a1c7c1604029805600a42d18a248f670b241544027804e1eca3d0c2c3055108ce11982568a07197c17985028f2b10ec22847918bea140433f473d8392091c120471d838e0c0c143471b83f616ea382c4d908c915b64dd866513521d542b6844e8d5f061c19f4025804a00a42b0c25303d1157e2af85610d5d063608080fd02be0632374c5d10b711b8636987888d8b05cc29c46b5881612ba311c47d08c1172e2ed85d900b9172606082728b8f0b7c170805c8a9f19cc33882df05c22642286c6730ce215e40a28a0e8a130d2c1ca44c98556084c158449b836a176c2ec827104ea050402e44779096004c0088782883b0af42e58666868b158412e875485731184231814513910ad601e83b48413004c00a8036840714242fc41978f1e2a2a0abc429143104161b7857681a710bc2ad409787fa2b44148889501a61b1408287e7104e0adc32f825b012e065c3c787890a9e1c5c4d2829d053e26fc4e9815712ca1bc4382820513862084149826d056a218405280a7030e2bd408585051115065e3f387ad104e0adc32f825b1516199c15c849b0992132c35e86d10d6a1bd438181970a9e2084329888b0a1e14344b289bf0f361c6414f86e10215065e32f871b0f3a0a7c4df89d302ae259204bc1050f5a209c15b865f04b61a0c3ce879b140e26ec38c8a8b05720a7c25c84c909961af437a809710422bdc58041058f5a209c32f8535020a1a042f98b211125041615b825b0f3a1e6c2a789bb0e322a2c33382b9053a0a7c2e385c502521af436883fb0dca1c0c24e86d9032e069413682930209034e44a80d30d8a19f4177888105e20bcc44a87e70f5a209c32f825b0a6a0a4c329888b0a1a141435f888d0e661ba44448439103a1e3c3a18a070db21c741cb859d040610fc5288af1068a0dfc2374203903a1e2438b879108ee1e3c2a782f105e61afc39e8b030de20adc32f825b0992132c3ca841d0b92188c104820304da262415046e9912a1c7459a87ae81a7225406986c585262184247871c81a70bbc44088950cbe0a4c3d080d30f122694591867e81a71f9c41387ad0d8a0bbc44082f3056e197c12d8a8b0cce0ae440e84c9099617142fa86b50da219fc37487030f3a2c04503843901a61b641368195832a06923d0c89511121c743d087af8b4622423d0c7af10521e844f584e509c2176c02e47a196361c762d488868a17289c13644bb940e11ba24dc50b0a120adc32f825b15160ae424d84bb097a0a7c35a871d12ca1e844df44c58da21312069c439014e034a40ec65f15160ae43cac4cb09922072083c71d0f2904160838105015d191e4d58646968f061c2aa4b4588722222359c6b312c92cf626784608d671acc3694ad185222214148889707fa1a8c3d788290e631cc42748ad0937f197c17885f70d011f362f589be8f6b159c3da802900561f342bf4541967a021c04585410ab52d0e27184609683061c2428a6a967f19444a14ad18e622b4416d8a80967b021c0458558962f00cc017846e856b096c15a8b168f6b267416e87b49677194c45b4b3989c62c6a59bc489166b133c58d42bb898e0aec33442b985722cce2e4866694ef0d4c52843fd94ee0ff2590c6511041034e069846c962b175c5904b13869a0f841b94b1189562cc423244fd89fa2a2a53bc04b0e551db635088f48e6f11fc22f470b890211820f6c19703d91b1615b865f0e161b144d287950cfe2a2c33385f50992132c2e4881c8dff0db42314573888611aa2aeca8b14ee14da262c76d0b99130e07e80ff02760632095c43908d5042632888ee81332ccc254408f8b9e15da025c7370212130c33186a70c3a0adc1488293104e1f9c047888909822a2c3c787890f26153c38b89a5151e2c54025408f8212130c33186a708960a443d6882705160a4c15b865f04b602643ce879b0a9e26ec38c8a8b159a199c262808f16320a7c2b9829c811f112c32f82f305e2023a04cc29116260a4c3f388270516208430e82b701322a2c3c787890f26153c38b8a8f0097197c34182f105e6096c57c85370a7204ac58186d504da1bfc37b873902ea012c0268127083e0a842d28b108133197c34182f105e619fc22587e7104e131426386531116023c3c78793140e2a3c04c44c38aba0422055c4c30156293a2aec55d0522270c41086a10db722542ce86da966705a42574b31826a027c0624b2f8d421fda596c8b70d42231a595c65311cd2ca6329891e964f175c33b4b258ca6210a591c5f30db52c6615c8667040e0a72581c2f305e2259257fc29510c5042608483fc958b02e40a34a298d060bc417986690cca14dc57c82b907ae1b2a4eec59f11591df61ef84328eb720b4008801500261df237dc64f11591be62608ac48257) (ReplayFast.packedGroup 6 0x213c1b38a410e8e01fc2be8a67091a2094149877480ff01fc5208053109e01bc1c987c0949b0adc3334a418e8e014c4278089010a01b4035806f1481291e149875a8e8f014c42788290b42214c2d58746948b066c0dd4a3d891a118251dc1fd0b7527be00b80c8933f12340608adc8d2b0b0c51e45418d2e27ba029c0530b32214a029ca450d2a159c02985a7105215045234695810e021434a884114de166441e885314762094060848d02011a5634a885b0296212c26085a310ae29343cd89bb0b321ddc4cf8852949b1a5442d88390112021c52f82c3066e052c425865705da278c5264a5f94e220c42cc8a5e94e3052c425883513e22936422859914e11a5641c85670d2a2dc45264a8594f61a0253ec4c10eed1ac627f8439098211ac55f87768a8306f4044808503d206640f3453383d2079c0cc81bc871701ac028838b002e07f4090438b80da014c393811f03fd052e043838b0116052c42086b1107a12242a98541010a01ac0378a8516e614cc58d884f14fa20e44188b6516822dac4294a8595121502358c54110721a9454a4541829621042a0848915090e2e0a58841099e01fa0a5c14b0d62022c043806d00d601bc21c843b108a0e2c1cc84850a22154a0a5c6b10296123c542ca6f107929fe341815908d929be044808500da01ac037859f0b4a16b4429884f1052290651681e9106206d4145875a829720e4520885f0d62052c42d808b010e0214036806b00de1504352885703a20e2c2a98b7309ee0e6425c861f08a20294080461f8cae1cfc3a189a50f1e19fc30f87768997132c3344a55810e0214028810101fe02740644a4195121ac42a0848f14a928ce24f866507770eec2e185b8905b173c42746b18d62217c5378a408f2f15b41ad46b194de052c42d808b0112021c32b8a8510ae1e5c2ab84f70d6219fc2f8863a8d6320b4045808714de1e5c2ab84f70a8210e43ce8743140e11b4235837908722094234844b0116021424a80eb0d62114a3cbc14b10b6195c5378089010e12cc3cb879b137628ca3cbc44b14de15044168469092a2a1442b814b10b6195c044808710720cfc55682ed0f2d29be412828f107220c43528a6f10ad0bd62fb82f513b129be04480850b3a16ac53f440188022c3a4e7ca05134a273a416c845104a0a3c537454b904a0a4c14a882d134620a20a5c54b02952dd61e684a8829715045ba814b104a123c41e85a90ba2215a5bacb750ce12dce045808716e6154a5bac4d300fd2dce28881d11089037e06f80f696e31a844f74b6f816603da20dc089010e021403680f701ae20c40eb828d051620a420d882c96d3047c2574a3d8112021c51e4a5f8ca2214a0e8c1d1107a2da442984690112021c042806b0b5a28ec414882503ce040407f81cb14bd2db608080ff14bf02740734a1386a6284c33247478e8e215a3b2c5d710b507465b4876510a611a4045808500aa0edc1dc834b06ea0224043808500da01ac0378a3b104a03fc080809d01ce030439381d10eb6079c14888288ecb2da4429808b010e02143b283b7077221041bc835308722db43a489a908a6029451d8a5e96db10e45b48853010e021423780cb01fe2dae51d882496d311a42c1808b010a01bc2cf850910792d9e06084608a130edc28483b896cb1a942cb885696c717641b285b908220d425b0c2530c692d7e0fe85be96af09d4138814116ad2d761388b5b85960b3402e4b5984ea09c42bc857d02820fbc5abc22100b92d56429849b893615e24bdc5b1043e25ec54f4b5383f60aa411f85ba969f0aac158814504260172224c3f1028a0172223c447089113a65a784e9150227941688672969f19d433882d313c92d362ee82e10ce92d2e232857504ed1c8621884890aa10af615b82bd05f21c843644b359062004c00880150f0d1dee35082530c791ad621886a50ab515ce35a84aa8a9f2094009801500221dea20cc419097e2c8a1a1c3430ae5002e005854e8b8f002c2e34209801608223e6c00b0f99172e00585ca8693002c1a4449b8016126a286c00b0a190ae600582b8863f002c18f434780160d1a508c00b142120ce00588328fe3002c3f8480d80162032039c00b00e51fb600587ec8f8b002c3e24071801601c201bc00b006d01d600580748073002c01c403b801600ea1d4c00b07512a0e0058a828bcb002c2f24a8180162a0254fc00b153d2b4e0058ad294eb002c53a49e5801627924dec00b137926b600589ac92ef002c4bb498f8016263a02ec00b00b925e600589788bbb002c2ee497f801625fa599c65d0a0a19fa4e5c3e1079d096610c82588f3316ac2d18767036a1dca3accb4f003a1d64328859d0ef11d660058b4f05b201cc3c3875916961e0c3ca800b0cee007403a85bf07c62ccc1e74795842207fa3c1c2d904e11d665a686970f021a8c3c18b4f003a0b644fc827313961e743a18b530016029403887270966050c599875902460abc1088a830f2a1e62599c00b0e4e25dc0db8b349397002c0388727169619dc0a189cb05da2d544f18b330d012d5600587270cba1d644bb81b1051a1d9a4e5c00b13960aa4091821112ed2d4e5a5867696a304ec19e4b4f8d422d3616c86731697174400e85d716692d260a18272966b168c3b94b338f5617cc32787788e63002c3984b2389fe14da398c6a30e612c862e886329603)))) (q (q (ReplayFast.packedGroup 6 0xe3e1c7803a970f0bec1554b85846218e25c1c011002a1e025c0c41302de08fc0094b7f8c2a184c1044b7d882e18ea5bdc7010d992de6008803a8f57005400880130f552dde2d5889296e7050c0634b71842e095a5b7c48b13da11825b5c1af04e92d9602180fe907b145c41e49e1849218da29dc9e10a7525f621c897c96c708bc12b4b5d842a0aa25adc0bd04e52d6616789f504e602f44f24b5785ae0b5402e4b55895612a408b83c700b92b3e1688ace969f21a414788b6969b19cc33884eb0b8d2d060d5857c963706a41384b198cea19c42f385c6961f07e40094af58d2e0d2256cc2c7058a0172569c677157f0b4c168805c89d31a7c2744ab983fa067a55ac5dd0ced268624c87c913412a7e05a8a3c953b2a7444885a112752a762cc85a71125112649f85a7112d01460288448952f01445a74a9580a22d5a544c05116b92a1e0288b4c89d301442744a8380a22d62398c0510e61002e028800a8b8f01442e347cd80a21f322e5c0510b950d2602883488f6b01443da450d80a2143215cc05105710c7e028831e868f01441a3483380a220ca3f8c0510fe12036028880c8fdb01443f6401380a2004a008c051002100560288014875301441d44a8180a22a0a2f2c0510bc929de0288a8094eb014454f4a7180a22b4a52bc05114ad279602889e4937b01444de49ad80a226b24bbc05112ed263e028898e807f014401f404180a201024bac05112e90176028805c92f301444bc45dd80a217724bfc05112fd00ae106802a94df01440358011002a004c01d859494cf014426d84d700b9126e02881b50935297e0288b5a94bb08740a282e894ab01442ee85ba8c4f189431346e780a200543734a4d836a2d52520c8c50b3a231a51fc16f15b128c600c801706ea016c0de4a1188c21194244837293db014427084e500b925ee42f894d0cb224ba42fc6570cba24b242dc9490cae252a42bc5bf0b7208e40ff475d80a2004c00880150eb9214e11b81fe909f1924477484b80a22d34338484580a21784550850c908301441b68b1b0aee15f43e883f1043e017241ec051078e017426a8111095510d62aa8557090610d241cc13b031120d611f82370b7520c625c8776905b045c1574829851e226a412c6a516c11f7e0c385588fb30c2c184875a8f8309441a047a582d6028a3cac4030ef90a06177825f05011e1606a80708a8f01442a3818515a618e23bcc1c503c91dd6207806c8ecb01441e683c7022e047c02e897b00e51d2e27c85368e8f12c4254813902411d1602b84f48413014400882088df31be448584b912491c9e20183df086d1b1e0288013002a00443c246b1872a1a561da83b707ce0dd22fcc03d03d1152e01e81e68a5f08f4035c05100d509863208260812f19ec04b404b84c6012a15ec2bf0579025e13180968a03196c58c404b8cf6012a1dfc3bf16c513c60408a9c88ab1f3c55a440585321f6215dc65b057504162f181048407196c52641ed8cba080a0e8c65f0a5d067632f8a968297081c0f6408b846a0672044c19b0f29021e1da8405077102160288013002200543bc407f80a22972037c0a115e901b6028874480d7004c508405180a201fc420405188aa20a441c806f00da01ac043875b00a2216c0e88a8680a718fc33f405180a2170c0a5884b0982112c0298a6f107a01bc036806b010e1d6c3ef808b011202143d2828b0526079c41888250396295442984870b3a211442b84390c7a18dc34d85f110be265c32b84ff0f3a0d643a1826708a11156037806d00d6021c148875a83a3022c04481d10d4218f206fc36d08c9021e029884f010e06bc2784087810e29bc41e8053109e1c9c1b080de810f11544148295104a0a344188087010a035c5b7445580a6213c0448085036a07a21ccc017035e29d21c9c4fb096e14da1c5c9a914a1037e029884f0aee014c06f884e818b005c06241d180a620b206fc5c300a21d9202ac0190241014603f88410296212c260805500a2198c27a806d00d601bc280883901be21140e8885708aa1e3c3328ab90cd6196c1cc82b3106a0e4c34a830105520e2c4b5445580a6213c3a18a5106a616ac4ad882883a3037c422814b109601fc420843910721404260808b010e02140e8885f0d361a5441a865b0cca1e3c3a18a0714a211445378353014a28c441e85f9104907460a5884b00fe210406f88450982022c04287770d6207443c7837909221d0c53b83b281bf140403f88410296212c2608053109e022c04286c70f1e1d0c06f80a508aa0d4c537883d077215f4243826f0a95037e029884f010e021413a81b510520a54146882501be20c2363c07f1082052c42584c10eee1d2a280c06f00da01ac3ad807f1082052c42584c10116021c0428293104a2954280878f0e86281c537883d090e211421c8a4f14a202941a985f981ee27b41d945019072052c425807f10821304545866b106a0acc51f43938eee217a1c5c38b079a1a24254407f80da01ac03783930eb601fc1498824883714042fc407f80a6213c03f874709e206ac3938a41016a106a278c747011202140f4445b818209d21c9c053109e290442986c700a6213c3a381b50726116c13a439380a6213c4ad874680ff290442984f100a6213c1b3874712b6014c427836700fe119422f80191482214c02880c5091a167c41e407f80a6) (q (ReplayFast.packedGroup 6 0x1e403d860d06361a4267cc1850aad2eb60098bac99eb149c67a4313862620340394bd389562f4c2324a4999f22922627c3cd189d33ee189831500fd29264bb8a4899f3015c3008a550426292a3c6c0150f1931ae02b8c6a8f1b00443c64cf7861614a434840d981b200da67ac52900fd33ce05f8a3c979f00f42438bce99e3301c2324cef8bba137c4bf867499db21a4149889e99d71ab43384ce9913a0a4c4334ce7852621e2672c4dd157e19ca671c11f00e90ef632f83bc99c3123422f4cdf89ba19c266ec59911dd336e05f8b3c9583045c56082ca99b3123c05e818315b90ec621b83b099af06c402e4cd58f763292606cc0d00b92e2e0e08b8a99a704ec09e827299a31a8433c834103022792667ccc912812d9e2468b66999b0a4c43e4ccb8ba632aa664c599128d331e5388cb695e705bc5794cc5846e0aaa2a3c24b0c0a151a661c4d91401330621c88ba8bd317a416d867888ef005423b481594e2181440a4cbf8362078265ec2fb194532ee12986a516ae0ce2111c5d5044532e63328203187532de63380130c0a301265ac6a5136532ce14588a89963061c1a04caf879a1eea656c6a502fe26ca655c3c716bd1e9663487a5002132a608b84b0905b0b2c1e385be859720b402e42238596093c0fb81b104452e764bb82511739329e0e98286994b299c5aa4ca395b2326a650c5d3078e10b41b484d707e52c9627f8b248dcf00443734c9f8b8e19da39cc739083d327652f8c9b85560aa408b81f700b932665fa8b54899725dc5aa42bf857e132a522c2111489325e35281871439325634f867882bb05740998188992710c424185508e43133c3904c91870600ea647c0bb08c9323664681b712ee2c9a646c21d0bae06bc2e383c710ad322e2ce894692c312344b04c8981ae00da643c0bd04f13216101889e990704e42584c8191420a2c45c4ae995d2228a435c59f10d531ae0618c6a98ff0adc12d829c95ff0a4457f4c7d91060a3445a4c7b95b22e1a5aec2c516b931e653384aa98ef240c1bd892098eb183431c4c73861e0c340094c7193ea06dc4bb4c6f94be0aaa636ca0d0d0131ae533846498d3047c4c284c9055612c45338bf5028a0f8c27a4c618f7231840dc471b8c0a1c6a5fac4d117e91f7e24287de98cf0f2c30185b898cb117c23280c1092d318e2648a668e8b016c3a24c61843a0ab262fc015023a12c23edc7db11e9258e3008962834f07040d34c5d807600dc23d4c5b95b20ab23a0c74114a1316628985170029315e46084c111753156154822d067109060e3824098a722dc146888498a3101c2098638989f026401382390029312e62584ae8f0f00dc01c828b050e1e1a575c6a515d5310e6218910989b07cc02e461b8b7208e430d4c4b854a16fa624cb091239311e6038460988b308c4874c439292130449a4c2398462512539c3fd14e52fb63348bed1199310628884a8987f01ac1048286987b237404b88ae9877237c46b84c111a12c165828914987302fc2304c378ece0a343c34c3591ae13fc4694afd95fa23c2619c3cb0a2612a2613c8e5184e23ca618c29d185f055408544cd8542133414f4c098cb63022616c011022a30ae607805c95df04dc5774b5182822d425e1c0b7178530a61aa8848984f23ac0a888e6984b24642608906819b248c48a88cb019a21f252cca591169027604e80369847130449942398b7208e42df4c218ca21e1a60fc28b0526219260ec1c1033d306e4638c19851622ba0d3c1a7033d305e4d289f0982b01dc30d4c13927e30462cc8944981f18640f885ba981b06c413845979186165c4634c0b82fe1ad2604c2b70541301658785ba8237044408d8c0500b9301e2548169095d301657d807098070bbc45d416982d22f4a1b9cb1306e60fb42544c0191860a2c4554bff83ee16fa5fec6010b752fee15384b097f305ac1044bf785162cd25fac4d500b92fce489843912412fa603c8be897e32d5c5d14bef8ee6168c00e4bed856e227a5f5cb5704e52e1611f8b8497d301ec1924acb959600425f3c8c3051e21d2083c25b020d2f961f0834d06e12f0e5ab827694b32f0c4698a5910cd2f8e465828b11652f86008801c97a7027c5e94bdd82de2f725efc313062a004a5eec16709552f6e3ea865f11bd2f663418681177a17cc5df4bd78d4a18e25eac16f02ce12b25e9c13502410096205802497a306a40cf49f784b627da013c3cb004d2f3e07e80ff027603225e6c439179722f414588a49793244421c891e978f26b433b4bc596ae09c25e1c8d3087223425dacbb512192f064a6892109fe24da5dbcbb712352efe49984ff12392ef64a5891f09fe24d25ddc9231272054448a4bb98cee19c416486ac976f13fc4984bb5898224c25d9c4c111d52ec61f38370975f045c0a082ae975b00540088035027e050c0a2820904e603dc5234bab860201fa523ca470a9d2ea602e83c70fd92e9e2dd85d314e220b652f882c8143059405080e6974b016402d82ea8fbf1a943ef4ba3836a09e25c1c0131705034e35280d29743091c5cfc303067d2e764bb82db05f60ce25cdc2df0bd219ca5ccc35d07660f7c1a84b9780ba2e565ab8b5a972706a43bc4a1d886228725c8c48910812e3e0d88278946726ec3a98a3287770eec24f4b8d85ce0eca083c2b70406041c14f4b8b848e07825c4c0db050d) (ReplayFast.packedGroup 6 0x14a4293826108be1234523870508ca301c1e383cd0c9a2f0c43180b906e60172431c07316822082414cc1f1052218a382c7050a52149c1898bdf1ad6004400e864919c31674042470589b21c146708c07078e19246888c6b0bba327a688caf5129e34dc6884ce18d123392588cce1162136260d7857e876314a42938d6b00260ec267dc28b118932961a787e087b30f641ea8536981f0e141a84c05915e168c455478d807e0eca3bfc22d0111133e18486190d210dce2e58c0e84c31dfc3c684cf0e2225b45ba84a9078e364c300811b194a0dcc2e78c0504c12f0e324894e92c70c0467d478d8efe364c3008d99178636243c685cf1a62023c5b48adf0af216ec4b18c79180a02226c4c0790236136c53384d714e22bec2198637041e086410b896f14ca01c25e1cd930c0236645e1877f0f1a01e408d84db14ce135c53884331b1216ea08dcb75095212ac1e3811114e2046a5e1c5cf1a62276c2bc85bb0c6e022412487b88f1b364c5e18d931b321dfc300837309b6299c26b8a7115f6303c219878d0d3618ca1b9cb7506e62f4a130c2610af136663bf8601194b35846524d978b3a00726cac9451b2316744a44d839afe3642521ca430ea9261e32689508eff360c28a86490a52149c6c989870efe167c0424d939afe364a617cc2f0541364e3248d9191fe16a44a14d8f91fa167c2d085cf1406221a6c6c64d1669362e2de8d89841e18da6c3c8fd11dd36162d488f09b0719244778d818b3e238a5a3c48b168d35fe2ce859f120135f612781b103d1294e20b8a5291fb16642cf88fc9af71f3402e8677043a15e24c3c60f0d36092c4c34d79849e07a410f86369aef16742d488fe9aeb16a447e4d739292168c49f4cc38d26330a6b8c17b066d35be2d285a7110d35b61c283ae9ad7149c294801499ab149c30b8cd49ad3004400a80349acf170c5c24d658c2a170253dc65714f619fa6b1c65711e90a2645988cb051221f26b0c1f70baa16ea6afc5910c6d1e9666287a49abb243448d8941176e04aa6adc38506c21ef26acc5f11509355e1598d558cae1a0c505873a9aa707ec53a4d51841e0aa2542c6571509353e10f81bc9a9b173c38d4d4b96ae0b541e385d910ad35260fb85cb0b7d330666088bc9a8f195c6364d458afa087c2bb4d438b2e231262fcc5f023a31a4530807098bf01dc03c8c5e9a8302a413646cb8f96203c42686ca9a7f092469ec1c703cd331666282ae9a7709240f34d39876e0ed41f384369a6f05045934405880a23321bbc3ef06ed345e10e8b52999717c45b04ba783fa345c5d38603002604741578ccb14bd1b5e21c86d69a2f18140fd8ba69a032f7c680807e97bf0c4c0098bdf1a6d25ce2f78d1712e531c62f18aa096d3015c0db898e8f032da43c04a8994be2a2413981b7017a0172165c5d9059509762eb8c710af1002612e800899df28ac21b4ce599de33943384983862a34da189c313023e260a69bc11d14c2340603b85291a02317e1e68c5e862718640fd8313079a17023a2c7451a2d32a61e58ca918c5197e32d865f12992af632f825f1579284e26089a91376284c0a84d35836a2a0c117c1e903ca08bc0eb4bb38cb62ecc3324bed8d4a092c2e786050c691b0630c869b0496173c31a4261811216ea011c6410c7e098c2608bed0d8215743c780230e86281c130846a930f18ec4c386348eff004400a80130efd34ce1f584369a1709340d985f899ff0dac02e4c55891e10c45514bd98b9e1a6430086910c6616e467f843117c927a621689e8973705ec19f4b0b807a2c2a58cc67b17b128a634f8b9b14ee2c621aac35514512b06560805c8f4b047c3d24b0b891a03f2130c03304c10ec601a83b086fb0df4585476585fa31522a4c5b50ec9151e2a485469907145c6854bc38a4e320a4e8c059178526d632e89b48e9712d43a548339066274266dc48b19b533ce26d8cf2902b015c40a43138c320c4a65fc24d197d302612d8c0893ef196c4fb45e98d4217a2681c69b1a052f6e13189508f6b1a8c3da49cb8cf62f6a1a6c34d1395014611080508dc3096c260865b0dc22a2a698c5cf18cd34be04884cc9a5b175c2bb8d239a4615e2337c66f0af6171a695c63d081210ca66fccdf0bc21432694ca83036a07a40f2824703ad290e2228a42950706bc5414d2787da15da692c0b304e5348e5f28d2184723482360c6c117d9063e0a38161031d031e1bc8417075d027e04f8135018d348604485be9a3f0fc41f4863c9a3b0b5c5a444d387fa236a18fc4d3063d191e323844e9a37087c138437b86f6238a61ecc3d1295346611d81d6982b01e460a4d1787e217ba1d8c03b00ea0ec25f0c01317c134561e384d109511dce00887729a27066401c4b45968a222a601cc0311a1337e2f58cde897705c43c780cb097534463e686770afe08741714d0f836a09d21a3c697068d2f460e08bd08427084c52a4d0b8b9616c426a8d0a95cf185c5734d0d97ea20f42544d0b822212b2616c1830aa530166028c2d00e51eee1e587ba9a13172c67f499983662662174c97904260ba2683c16102d603fa4b3c3c712cd34161268336820f196c0834d038c1e0c243484d01862a31a40384c7f8cb631fa67fc8350b7602242bf4c838796318c641896c99ab0f2c66a4a498ba22922631ca7118cd1dce00980150ee512962528c6299fb))) (q (q (ReplayFast.packedGroup 6 0x1a3613982d705aa0b0c045858f12f111e601e80f108f207242c9806b08420eda23cc28503ae01ec11e8ac31a7211e41ca801901cd153e13982d50586022c16b803d01ee0a140eb823d12f114561f78856899f00f401b8d1315760cc40f3431b81aa05ec55d4261870a2e62083c8b50406226a011c0230a2a041c03d861713a2069a083c54f0d1a193401185150c92041c13084cf063618044b18cf7060202145ec89548637008c28a84cf0c9a231c4d3830b1a2a299460c42618a9e1a3432680230a2a1924130810711e218043488bd90626343418d82310c7610c46c343138baa1f1c31a426184c20c4a346c54f00461454324864d099634542678a490d1a3384532859d153f231414588ac94cb008c0bf8b570675296e0db85789493008c28a86490996133c67b8ce093a30f2c30b80230a2a263464c84b1195e338a4d3c01517c125b608584cc8a9f008c34e86990c9223c4011869d0997167447743138626340218fc885052a21a2130c0230a2a0c7a011c4cb04c2008c2a78617034d1f664728bb31199069e1e587bb0b82069c00b81fe8a9f19342a747738216064c15046e78b3a247a2a7c26112da1dcc324854f0616004c59a8d6905160a343ec8d350dcd153e3b9896d004619242a789631482258c145859d0b4225646bf8895140606d42e5857d150627441b0801c8a9f231414588ad051a153a4b6c7730c9223bc4a885a1093622123b9c2610c921c144b6830b010a16643b9496d8c921c14011894f12c71a6c52d44cb8046132c346896307962fec2e0496392c6132e265861715ce25b402889671935132e265802318d2317c08382610c9200540098085134e18046cb49a798be29d40fb8b55175a260e4b384f48997008c67284cb0d162b3a4b0c5f90332075a4aac69b153a094c2cc88fd11862884147877310ea20561858b9a8f5f042c150475d926616644984721836a16020a7c033005e053c40146198b5216ac44343738c320dcc49e46198b561eba294c529127a169448045298b4635d2130c649004614a430c8d030c9a23bc2b3859f0b42254413088e28c33192429486190c9a1674463828b115e1684360c49b112918664a1864d118a0a2c45685ab0a9f126c44945298c92008c5e18d030e09149e12f856c8a47166448743f79266167449a43ad931e06cc02e43478e4e2e32011c5290a4e008c6b586491b1a0214009801100d601fc2ce801d0b321dcc2d0828b0dce1d6c12989a6844b00bc37540238c9a148c3248023044a24742ce891f0d82090e2cc891a844b0eb4189864900460d1c184861909ee153c112869b04962b0c1748634844b10e41128d9509821a2432d8a41129e0a2c14789591506284c56f8d4b0e921d840958af7162e14dc29c80d107ee05cc2788337024a090c02e468991ba167446d454f8c92008c499859d0b3224d43608930875b041c324890f12aa041c0118649121e1b042cc890c8047148c18984f70c92153c4af83ad11d6239c46688f311de10e42cc8689113e008c37046898b3216841308d8e8a9f29243248619129e2b7c2eb86890a1905360a686ea875b041c47242e986720cfc56c8b57044204f4175426191da221412481b503d2078c01e81c7169d0916499859f11f506b647e88ff0b4a24ea090c90b15ee2462083c2610242041c28a86990e41041e0908601020e136c5338a71035a1a6c1d641ad820e299c090860109b629c457d8caf0a9e330c4c381ad0eba01c417485bb011229920d6c98704c20484300810714ce136c538824515f632bc2a78ca11986260c0d689611ad200ec22e845907691d7613081210a9e041c3008a6709b629c403f8245884e0f2c6c541078a9e09141308121194218044b684ab0236041c5b3878b102a1a6c3268b5713662cd414686e6820f25b42a782450242180408d8cc30d8e004c255810315962dd43ad88150d36193434882ed060230dc3ae8b610b86041a40ac96d0a9e09140908601023601fa2a7c261024232842a784db1755153e1308121048a2dd43268d0300ee2a7c5a74245824218042938529102a1a6c12284db14ce29c41d6c2510c69091613082450c9a2cd41d6875b16ce0a3c2a743ad8c9a2fda122c1210d360984650860104960c24122863b09b62d4423283ad08c12056294852700fe048440a8b1104c22d9c3268b4e9623048467a8b11102b299c2518814848b29c402e82450c692c46294826102422c441af8a9f06da19244314a9f953e33cc6638072975729c46154ac5822a2b12588c121011e291e324870492c3297c139486391de1e342cc88aa8f1b166414988748e8f00f469f424184920902382c8ef086f166447641218c9204841308b37129d0ec601e850886e7169c44a412184c20484324836d129d06b666a8983002104860908a671a8a2f0a0d3c07907961d1a090c1a704c225b45ba84a909560f1c1b98b6718d6323c02e812107622f4c03881ad0c9a2f145a743b1823a2eac64e412180ee0c4c0904373834e2c4413041a784c2149c294837314ce135c21b83b112c21c146b58013002200ec0d343b186e60ec41b987050a52149c52343b189ae09842468463016a0ec4382c6190f890dce382852304c219241b98b6718d6323c2328c07079a0f1c3938ca500ba069e294852704c21e340d3806b002635a465f807e834f01cc0f881a686e7) (ReplayFast.packedGroup 6 0x22fa1c5c38b0e91164e62b88c88b2313fc4f1899b0255163e282812a8a9f2c1401180ed8a9e03b4483455f8fb623322a7c0ed155d14b647984b911c911de33986750bbe2a021f5c1b700b90e9e2f089ea874b1be44968937096a244a1bfc55f0b990d760288b4c865f05b426742858d7e1ccc21c8af708d61bac003837e837b342c67f4039807a27440de848d090e123c01c41bd876e341c1c28b7880730a1401e89d1007600e40de806b02f60cbc12685f9068f08741a0432f807600e401e89d1037a01ac17f81ff01aa164c2c783470b8106f60f381e5049a06f201cc6491a16194401e89d1007229bc17f832e8073342c328803d069e0a1406a89d106ba0ecc1a9836b00ba00e40f38327065e267417f832b0d8e11dc3d589a7170613040a884ff0c3d00e6035826100710d76328803d0b2225d40f382ff049a0cbe01e834f13a20c940bd816b01ee01c4058805d065b0dac2e58576850b035401e89d100760cb419781e70bf201ac683816b05fe0c2c247848d01ee02243538285037a0c6c1308d13069f0e14198c36107650c6e02e87cd15410a1602b81b3019228c41d9859114a9035601e89d10076094c4d785f900d605ec06a8057043e084410e81b31a0a0d04683816b091a03dc0648a31050a16441d38d78850b0ecc31585ba81ab00f401d8253135e17e40e280d502f601740de82611a260e141b083b3050a2e6c1a0816b028203da142c62d0aed0986058831a81ab016402d842d037a0dac2f28d5f076500ee01e80d50d6200ec4e88b93133e01741308253135e17e4142806b02f603dc059834f070a344a142c42d100a18241f7863684c30a1424686b1133e017406a803b007a2744247826101660c6c008868d15760e24402834707de0cc40f3835d0586022c2de803d0076274413080b30636184c008435d9a4a0982198c33104e50986358899f00ba00ec01e8b9306ba256c130838517dd0d761b5835d17dd098601d803d1726256c5f78285007a00ec246848f12b60d1c60740e7878a16e201dc03b05b21ac4142848701aa00f4130824d048e017450d80b301e6039c3ac83a504e2076c1f58655060a0a1a1f5c69706160cea130c03b14361ac42fc81b100ba06a401e81e700760b6414280b301e6344c28a854f074900ee01d80a504c10e961ae801507021f1a01dc285090e123424783eb06f20e9c01d8d0f129e094c1d2864d0d36260423c43a5874a090e121891c874b0e9423dc52312190e963ae8439074a1d244d48451188a130416a43a59aba04ac2cc84ff128d00ee14283eb074a00f405980f308f6256c34a81a904de00ec1c080150a9e14b40f3454f83b6153c0eb46958a5a17e21f5c49b050a098407980b30d621a541f5807b091e00f429681e708f217e40cc864d04de0d3c35383408d63035405e818115751a5624d80d5007a05ec07b80770a5a17e423c826f0a9f0c146b8452d84a6253a23cc03d12c2079a1f5c03d07d602cc0088d0f08f2091c0f3852f129e10b431b83ef076511ee06a803d01ee091c28a826f0bf10fae01e86b101aa0d3c4a781b51a5217e438e8271064e30fa1a7c03d1afa017401e8253085a152c1d9835d00710a1606a803d01fa287c1428aed016605ec296854f0d6211ec1a783eb069e153c06a8aed02f600f407e80c10936274400a869487d714241da8d3907ce35f402e434f81aa2bb401e80fd01660a14296854f02f61ac423d803b070a0d3c00a871d048e142411781e7036214bc11a805d07d616f223dc47b070631722a7c54f050a00f41c483b7084201744cfc1b1049a17e22a7c0d5007a03f4059854f0936253a2a7c03d04a6109c0f385f9076e06641c080388a5b00f440880d515da05ec01e80fd0166287c26786b1192200f406a8aed02f6287c26782850a5a153a358c1a91716004a2a7c03d01aa03f4060864f0ca634a434a452d899e006c00a871d0c9e08bc5cc8cd6899f14b40118530850b02f40b2c18115b903be65f805c81db10ec21c891681cf06a43c140d581aa03bc01e80e700f2037406d817b1a52267c076801b0d6103b607780e702f62b7405e80dd01aa036c01e80790a1205940b5809d099e08bc1da81b104de0d3c02e83eb05563482073c26101aa03bc01e80c1016602f40768285013a133c1da83810706082407382471a790a1600d81a9150628540098285070e1a52267c09d06ba2d5c02e824d0a9d0356077803d13a203541048389099e02cc328864f01cd035601e8b9301de03540b5817b00e22b741c280bd076e0ed41f38b571a0a01724e8c1c912ab091c0f3480587121f1e21083b28d1b2fc41b5895a81df03bc130454f8a2a079c19b828303ad145603d8077048e079c0368336899f00f456e83b7076a06041f3847996ae2e3c02e4285806e039c0d481c303c9098601e828503ce126c1298261129d0b562cc893e84c309cc01e828503ce0cc407b824704ea06a45f582d504120354130803685ab0e243098594850b09d40d4827305862fac50d803d03b60b5407b8add050a123c23c86490392163c2c98b99099e0c6c192806b067e108435383b307de201223cc2750352153a16ac27503b606a413982d705aa0b0c5f5849b007a061c0bd8329066a11e407e8b0b090e1a3428a807b038e08f432a80230a5a1a4228ac08b00d6108428a83b3082225e228ac2e70a29)) (q (ReplayFast.packedGroup 6 0x1a43cd89bb0566008c44c873b0b860f1c62540698cae13fc4cb89e30cea003c17c87250dda1bf4034817507fe04b45038b1e829b025c4478023113220844e1887f07fa220c1498653111613fc10c828b104e1f9c2598257112e195c15e82b315b219a426b878f0f121e4c4448b450e86281c4d289cf151e10fc57b8675029a14e215ec9c3012e008c1fe888310420bec15e82a90f720c1c1f6858107a7194454e43079386208404b802307fa32f444142bd87e2267a12bc6a1173908ce5588c4f0f0d086636d8820812f21fc149828b1386208404b86a50db5052619b8d5104ae08b4154409790c2061c43f8149057a0cfc19d821904ae08cc22782bd012e354c44142bd860e0bec44c8097110505264308187155e0af40a4848b13da09441a0833f00a20c14008842918a215620a4c861030e0af41e981491111113e326889887a71f0453b414990c2061c5578149002210a415e84b310fe225c1e9833b06820bb418382fb04a2226444189cb17ea2a2c4468789134a289c341888b09ee1f7a1e9c89710c2061c5578149002210a415e84b3056601441e982ed060e0c9c44c8d5917ad0f4e159889710c2061c43f88270fce0cfc10c8bf5111a10ec32c8a250ca619343c4888b113226941e985050c56289a0a4c861057a061c43f88270fce05241828ab706760cfc44b82b304322fd444686530c9a222c1e98898857b061c557887f15960af4008830501b60cec143844f091e122c02180f70282032400b849f8ca2074a227c1870d6a2d921e9c5050882195c25c8a250f1e1e243a18a07134a273c21f8af70cea1baa15ec897030e1eb441384291532156c2ab8887090a122c27b85130a3a222c5a28889111a22644bd84b9089e1d5c3c7879d0942127c3348777144e19d41e981550579113e3a18a07089e0e6c2c74acb830e2abc55b80110852155c205841315961cbc2f385b88f830b6c3e04acb8ba219e41938c50956f061c182872f09ce179c3384aaf84962e7a54cc187091e156a543c4e3192929be0a18b2694cb0b6452ac6a30cf129264528a9909fe008c4594153817a054a518c0b700e117b62f68a5a87470e8c5d8451f8a3a147a3bfc3eb04e11be619d83410462095a28fc51f0021103e207816d00211a063ac89468c5318cc31a8429069a1dfc2de46258c06181400845b3907a02620b3c6010bfe174453885cf0b621814301801114621a040b385b30c4a0abc18e462582c218a431283408d031a04187830511991a0618288f311ea0c3c3ea83050be2170c17686f90d02282c64246f9861e1f540b0816f02ce17c42e182ed18da12cc0a38bd50c4e030c37c4a318be2170c17682b300a22f544bd8a310cce304a518c789134a1a046674a158b7610342df4a098b7617041f283ce937305bc0084991861a26424d3c2af0552059c191499f952e2d7409c805c933b02e4038498596ea2614038418b99a6062a4cdc1fd055d25d62fd82f10d0125863528cf8920f0c2c184801091ab0db45a0481d86be0eba3e3c15f0aa51eee2e587ab8af215dc0db836f00b9139606184e508c11e6610f81ba87570eac493475b807614a22f7c03b0eb617bc2e58528846f214c11b878185fe00422f7c05900ae0b5c05e8ba30bdd1d6e3c0875b0bb91e063cc82d904e61e040398b73150d1e6650d80b70bb91e06350865109361db65f385a30d63231c14788788757168c495438f88821ac2039c77d07de0fc4647895b00e607140d4819f071a16cc22f852903ca0eac2ca438d84a6078a039c0730efa0fbc4ad83e500e2303c3b680c104de01042b0852880e709cc13880bb03520e34038c07100e50e363be83ef12b617241f28c0f07e2117c13980bb04e206a41a8838f008227441c680110f0214a23cbc87d051e232a3c0ccad092d1df6400807596ae3032039c07500e600423b6c27317d601441f784648eb31d642e789410ca2232c47a85a50f0224123acc7590bfe2d8447a47598eda1d623adc0590b8e2d6a3acc75b0ca2232c355877d0b9e1d643c0c28f17c600ec43e477d8eb6094c2ff86370ca2232c2dc84030efa0354147887c8ecf17fc2e9863707be16e23adc7670eb51dbe08884ae8ecf1a9447a475b8eb6094c47a475b8bfe18d431d84310b9e1d664a085a512091d3e0c3848f15d9065e2258663127202b45dd8743032d1cce3058609002115562ab855508621252397c6a3135a0cea363c3cb0c262b6c1c487bb0b82172c2ec85950116328c08b82ed137212c2107c20f04ad1afe47785a111091ac62828a09144d1a5647a802311d11a365338cf08ceb19fc11586828c5712e4176815506761284159874f0f2628922e6c8cb166622f2286c5d70ce215dc1f6850c86330c6400843db87de117a1ecc9a50e5220721bfc3d9089d0d5e2788538810b094c556406b83ee29da01acaf10a0a235200ec69f09c62802008c07f002a004c008803500d60074042859d0b42269c4d78766803b00540098011006a01ac1ab8767135e079400e87990eb60a2c6104357802a004c008828d184109a62448b38841b138455b40ad922a13044a64093989e1e02027c0230c9a22fa003c9bb1352196421d8a250cca113c106812f07b61b2435e804f0dca1cbc3b78357000e02b4134837f0ea9001e00380930f2d0d5e4d4843b089e0f6c1ab85cc8bbf13fc27c88cb0046) (ReplayFast.packedGroup 6 0x96c3c788f110f2281c36c81850b0e35fc237848f01962bb21c8c6c1052a23c45cb887883f3004c05185d70b9e04842e585c30b3a236c4878945123a10e42d485ab11fe224c526895911de080c14981850f1e21dc3a18a07091e2bb456e80cb014a11bc229837906a60ad20eac49b1131004e2ed8bf50b963104288801309560f340e7c11500e107365418a3104e5069e32f87d511bd04de0fc80130046028c2e781210caa07340cf81af004630f42d580688027028c2ed8bf50046172c2ec85d70b9e31042888c33107a16d42558013026e04cc21a86a90ca6041c0d381af1041069e0cf81d516c60cda083c1ab1839028e0518107079616d40d38013039e19440cf81af035620820d3c1070bb620f2083c0a30bb62fd40908107072211d428981a688eb026400943918146184c6418012820f07e46b240a38bb62fd409085cb020e336c1658071022a02e438886230ca21f9405142cb879a0d9c34641078bb62fd42e5810700e22dd41e68c59095e04dc09986510242176c1e68d6510a608b454641078bb62fd461985cb022a12bc2d885d7024217642e1811517ea12ac28b80110046144427b8651020e02dc05180e5172e095e24d8c52820f0064083859503922082083c3790722041c4f988b0820f11d412b812b17c625444108749140e27444dd879d007a041c0e88ce884af2344451891504ae0b2a23ac8a5124622f446982ef05970adc6aa41218f4a0b2c2e581170046048428b8513002226445f187a50242145c28985cb022e176c5fa8011095e17646628ad90bae13dc51f88f2824311d44e785d70b9e0b2c3d285cb0bb229bc090802309ee170c4c28be30cae1a0c3cd89bb0eee29f46598592930b13dc08b80230b8631ec4c288f50ae61a1e32b868309662832335c573198a0042090c5cb022e0bb450785cf05961e9427b85d70046273c23a8a6f0b8619ac3c48793134a2a3c09088af116622a432b84c1152219fa335c6670e7619ac05686868243173c2ec85cb05961e9427b85d70046273c23a8a6f024a170c0908a411916252a520c6570e761e244d2867f05162bf465e8a40824313dc557873b0f1e1e243c98a07134a2a3c0904aaf80462a663288be282430a4c32b867f0cea048440b8935188614e457c800f09e1048661485a90bea04842608a918c4214da090c5830526202c327891902420a2c0ac828494df2444472832b0b56222252bca611702263251fc5c30b6a0ac415782ed1aad11d63d285cb022e176c23a49cf8596175c2e585d9139d11d653384af0ae616d415882af175e05bc15c8475099d273e4e788b093e70a2c46449cf822e0a2c4648c7b11e5261608b8991002228fc1878145056216d43b7482d95b223ca3d2c5cb022e1e944cd814509551e962e581171362176c2eb8985139e01c402881430f490b2e2e581170bb60b2c2da84b10bb6172c08b85d914be331451f89f300210b2e165882c93e700942ec85cb14be2d2456049cf930a0f2c2588139023e01741df8070939710e44e74231891e121c49a8231123d267e1b08d6c92ff061c247855292030fc419d8339027e086c02e46fd88d214d427c86fd17791f062a083f10ce5035e11887c101ae00ec16c889516b609c42d3893d036e0c6a06bc7c10462240446388af05222254328894f1a160c6c16e818101ae29bc55d40d781ae253c58385d7035615dc1b0807084631f0411889010c9a231a118c5350f8212346218757129211a45e48911072e03a442a881712962ef4353890112fe1cfc3c4875f08a219a429c80a504d60acc0b988af068209e419d803b04622dc24bfc9a5140a273c4cb86830cea04ac58481590b120a12480c28d0516225401d88ae8f831f04430c9010b5a22523e0c53508d212443e0885b0a520a2c45780731405216e32888c68f8324042cf89428f0f02fc26d84608eaf252432c885b0dfb008c49546db8f361a0a315c47705a225fc540867086af13fc39f89a90e8626944e78761025a2a4433a83568bd30c0419d418d818206322efc8c10bbe22f211dc141043a09bc17141d5847607522c7c10f056114c627389ac893f25c42dc444f94ae0d021ffc88d0876222215ec05b00ae13bc2f442579806245211ac0a300e10386185833c806f038401b4233830e1a941a0414d93e2193c445409784960c2419f4069812e208403488830c9a0ff2034c14d111a025c447887f05260a2c4e18821104e1f9c14c82fb0ca6222c27c844104661ecc44b84b7046a1d843cd853900d2113a11ac65913761d4c33484a10566040c156423390421944410887f052621844e182fb046607ec0fe89c310420bec0a68219012e21fc14988610f0e224c44686531116074c143864d0196036c44c852b0b3e004432e8887084e0e0401a85f107921052119c01701ae08ca0a6c09710fe0a4c43089c31042008c1fe888305f6053400b80d713e608ce1438235093d053604b80231042270c43f83fd11060bec10c814d04ae2e1c08b8a710465095e0a68097111e008c44c882113860ff44418653111613fc10c82b3058e2b64164889704ae0af439d87890f26269454789970a7a17c420b83070bca0f4a183c637066618ca15ec3c70b86008c25484af013214c420982a50b79095e43f82930516025c4478023113220844e183fd1106194c44582c9112e2b640a688270fce))))) (q (q (q (ReplayFast.packedGroup 6 0xa4c4178823147a20ec328859f08a9142e052850a873f26ec545839f0872210c329828b105d0e7e12d82b7097226ec10185c30e1a26a432d87550f46029c13681a10ade21341cf85808f47196c12d87551376080c030805f008a1c643d186f30e0e042c0a58c088f47196c12d87550fba1e8c145882f10b61adc2b2885090b7158c428c65110a106562b7819490a7008c40343498d460d2227ac24b0d4a061c119833f00a22e120cbc0a3004613d4459872b0af206cc4bb81970aed13d642d8853036e25dc13984f500a2349a429c85304f1216e0a1885b036e01741f88d2690b709c4429c0510af113d61398a5f00a22d5c52e85788397232c1468898832f008c1318293052223d45f1887d1132065c48a8a6709b606cc4c7884a832f008c0cb8bf50366342c12681e3120a072c2cf8946832f112c1f683530046253442584f504a6051409f833705f6238432981969097252c2d18941129616742d589471132126c54c483d878e328a40ec1cb03c51dbe0a281410ede0f3411a421d843a050402e47d5941620c23d2c42b0f0f0dac1dc4419811201ec1a640c794a20d4c29b80c7025500263cf8a8f0f3a281c3a18a51138e10641a1843f00120d62396cb070bae34842bb834d06d60d8403d80890dd51c561b6808e8e2325e44cd46eb8b7616fc20683ce8d8f0aa4187830d00210e2e1c5812a8d5317fc2dd4695946208d2340c5670ff21664340466b8cd604744c542b99afe2cfa13ac275036e0ae4139469189f213fc34a468d815e001469742df8d222a0416f868c8d231a443e680c305c22d2a348c6a90d2215fc13786768d531194348c36f193d1a3654081b704ee2a040db84ed0f9a11742bf465f897a1b32311c23f17f117be0bf8010800f12e400345b38706207207ec0b501f915163528253086218f22a1c4290a1f1a6c63a45078efa2fac0a184f489a71494290801089031a943998ad10e660044125863488ef06a41c644758e6618da237c48f0d6910d62878a7e86070c0c1828010883f1a945ab833b06720614128805c8723147c34840e182fe03821aec25316c218dc352879486b7061c35289cc86ab06640dc42e588ee0d7442542cb91be069c01187c8852f13645e38cea825f04bc135802a84c30d6c396841e845f06cc53b4219931e0b5c64340079352001c50c41f99186168c46341d588fe21020a6c037021a08d208fc65706a9024e0118092817717fc3f64071817601c2089c11300e1043608680708233046403840b1816201c205ac0b500e102ce05980708193047c038408d811a01c200cc0190191048e00c8122802f005c09140e3802e038a09ec86d10e2289443d41158a5a23a2083c5d7128a175c2e78d9081a3141c0688af681af04f4099899a8173006c1ca40b78f921992051c0b70ca2028c2e780b8816f173c05180b70173176c2ec83910b56126c2ce8892815b02b449c40b78172028c01185cf016e252c2d581d4816f028c2e78121016e22d463e828f10ce17bc46640b78146173c2ed85d901ae0a3c14683910146004c2d48a83016e1e244d2849b029a223a05bc0a30046175c2e780130242069c2ed85cb0b86199c33282b30966041c53e80b700e2356c16588f6816f045405b8cd3028d041e47588730bde223a06bc8c70b56126c44040b98146175c2e788c91b222514147828d10f6225c2f788f28147028c3288013017232cc46040b98146041c2ed865114ce173c2e580b9017e1e1c51e8481179632044a885a901ad02e605186510ffa176c0838a670146004c09080b903560714327857d033e0db42da8497188d02e62ed8121020e0b2c53380a30026172c03880b908ca11841b6864f092d041e05180230bae173c0098121034e172c09285c3020e22bc45988b1115222743f588a310560ff453e84c10f121e4c4d28a8f137e140c3c886d50e2a07e410c889b12d213c4310853e8433076413d829683f30a3c328889a820f175c05181070ca227ca083c0a30242041c14586511169041e05181070ca2307a083c0a30046175c00983fd020e170c09081a719721e4c5478789134a172c14585a904321944465828b0ca2230462b89bf15f207e210cc651116d07e6281828b01d204943288c810fde1b1c01e84f113a213f400885df04c203745e741078b9e0a2c42d40a38046175c2e780130242069c2ed85cb0b86028c083881710aa25244a58935128623744578911188630f4101828b0f1e1e243c98293118e23c46bf8743140e26945478879030208c401e843f12ea140c57c8a6b0dd62c2448f4107820e167443b82931159041e0d385c301d2167446d890f128a251c4098851184624cc45684d314fa0a2c3c7878911de23142d48743140e26940c088ff087e26fc3c88503007a1bac584891d090e29aa051ca670146041c2ce88ac820f041c2ce8137852621da083c0bf147a35da051c943115e0a4c43c80bf147a35fa009c5db17ea004c61984530022175c0fc85cf0b96048405182cb166e336c020810700e2045405c871108ca2cf42a185450aea2b141728aff026e2e8410c4137845e1ff2083c5cb0bb62fd4619843508a60044083813688a72fd42d944358b6a1dbc58741f98026172c2ec8c6b0aea2a52009c0130046028c2eb85cf0242069c2ed85cb0bb2170c0fc89491286237448f8bc9072230f445782030526) (q (ReplayFast.packedGroup 6 0x1c644dd865b056e096c1318669014e0004263812905220a7c03482ed04a6040c0d285f9103a0912000c9bb0406196c15b866907ba02441058021073e1c6412d86bd0da21bd438481950096076441f8755000204f4001800503260a7415082f30215000e04889bb0406082c32d82b70cd20f741cf80210da21c2435e86f50e32096c266809b0216019c0aa82048003196c14c800100ca000c40589a112d9065604880211376080c32d82b70cd20f74105839f0d7a1bd436480a7011a1c6412d82630a6a1a940c38291107e1d5403489cd05da31fc4fb8193013612741fd810b00ca10f2053c9bb0406196c15b866907ba0234048802100520e7c12d8263102e0a4409e80a7032a112c15f883f0eaa306c3298bc8832b00a449a892b102e098c4dd82030cb60adc33483dd0122082c2e18021073e1c64386825b12220fec2458129183630245948193026224f40a5c50b167904c610580210e32196c2b784cd0eaa1c2422284430d75029e014829104c626ec101865b056e19a41ee8091041600841cf825b159a1b343648701014e068c3d186531835029e2e181a10af224f2046c02919ce26ec15b8299014e012c0ec808d02622684405813c82630a4c438408d812206844fe8c1f1376029c10185c30cb60adc33484b3189e012c12983dd0122082c01081a1073e096c0f181c3011a0a4c3f1887310ea2b340d1856f0d9a1adc3aa84430ca621ba053c1310cc60a6414886a504c6307c0538068827b02444dd82030416196c15b866907ba00841cf82270cbd04c621486a51376080c2e186030c6502be07b80fb091e010a04ac187012a08ca053c25306060cfc2a3817f0a8a00440208d3e812b10a4204863b15c2014431340918e1a096c15b826d003e00a41cf89bb0cb6080c33483dd0262029c2b384c50e1a096c15b826d1376196c33481310e32080c10382a1012214040aa80af0972042c3788d410982112c1768201012a029c0ca8115073e198c1318291051601a4081814b10e604f44348d3117da114c008414b85da196c0a5835b11ea1fdc59d86511606239c1be88ee82971304225865b0cc624e440586511606308c329837d1849040e131829100d20a2c0f540af8e1a096c15b826d0cb61c644dd8203040e0a8404881030a02055417680a70cd204c42e18195014a198c131829905220a2c1498069015e1b7c377810b093226840a581eb918222dc1ad8c1e8297052c43688e506b60e920d2c6a50d5d052e14c85790aee06ac1b38235191200dc43988690c4a1a943144095814e1c3412d82b704da26ec32d86690262080c014839f0e32113404a814b040e14041508155093a042c37986e30349052e2b3813107ba007c26240a78e1a096c15b826d1376196c3348131003e029c22680950296069614980ae829726ec32d82b70cd2080c1ee8115073e1c6412d86df0dca1bbc35e841d040e14044a082a105e6127408540a78526196c12d87551376080c38682b704da19a409883dd003e00a408a839f0e32098c053880f1282131460082070a021944150893b012215942b186b90d761bd437287090296289405740a79376196c15b86690262080c1ee801f073e1c6412d841d068a1af436886f50dca1c2434684cd0972029a0cac029056e1c3414988790516231c478825b04da26ec32d81150cc619a4259829904c630f405281951886061c0d2823115b9069601482b8832b118424682b880530e7c38c870d1376196c15b825b040619a44c483dd034a112c01484bd032a09b400f86bd0da21b943848246832b00a438c89bb056e196c4c4866904060f741cf84bd00421b4438481eb093a1c0c12d8755052206520d2c447005326ec10185c50cb6262415b86690e3200a414881a5025230240f5819313921c1a0d2c0211376080c2e2865b056e19a41ee8989073e1c6412d86bd0da220fc37a87030e121d540d281eb0136064c61840a79376196c15f82b70cd2080c38c825b089a029c3aa810b02aa1efa014c9bb0cb60adc08a866904060f744c4839f0e321c3412d826304da0a4c00f81310d7a1b4436686f50dca1c24346844d014e1d543df814b103e2f8c3288029128d052e17882f302961eba3dfcc7f13ee1f740a544479376196c15b866904060f744c4839f0e321c3412d8a25097a1efc3ff86bd0da21b3437287090522089c136824785261a32113c9bb0cb60adc33484bd04060f741cf871904b6111c42d4205840a31fa0f5c65b056e096c14f8c09044e081208ac9bb004607ac123865b056e19a410185c30cc623c408a85c511da27ac2d488e290b720fc3aa4247856e196c4dd824710b5219e2ce892a848f1a74131829100d219a4433851f0612091c19f81870c9a307a433c4b305161a7401182630c9a307c45f8b47144a2ba20f5c9bb0406170c0f5864d17b5151e19c8ba505d107ae42d87190c0207ac1c8c6010d32258c1c88547012d15fe1a58414869b102c1a6857e90b7216c4dd82b705322684145864d1181111e24e8447032630220f5c2ed03d631fa42dc0230c9a0a2c45f483f84162dec0ca47dd80ce042a3d1c1a5032a171440b8a43123d0e7e024804500c2018c023805f073e1b2c031806100be01240228047051620bc328859908a90e7e1cf883f0e1a26ec32d82b704b6080c33485c30966142c031806100be012402280470516) (ReplayFast.packedGroup 6 0x205c327814f0b461d4440787130fee194401787ee825306843f381290ff6169440787f70063004c40986510fde0a2c3f581b5043100be0d087e7032a207c018802f05020a2c3f98aa90fd504a6009881303421f9c01e87f70076094c3f58a2d025106862d685a70b561fec4078817052a0a443f187eb0fee066e638819796d22e5a0cac0130c92204a0c9c02f006611c44d584ff10a6207a0b1c2930fd5052e4d1813d836a0b5c4c740138fee004c3f5859d0b3e16842cc88170ff61f9c40781b513462d5c2f1857a82530a2c3f7401385161fbc3678599101e167440b8129103e04f42e78012827b1a6c3fb4013827a206c2cc880f0b421f9c2cf87fb0b3a205c094881f0026201c0a589eb0ffd052e234814f09721d244d48a5106a616040da87eb1472000c3fb87e30fe62d84129830100be18345cd852e827b1664407859f0ff6167440b8129103e1a4c422400b836a002c2c041298026201c220802f006614142398749135226ec2ce859f0b42166440b87fb0fce203c2e78a0313d61fac3ff812910362cbc42241298cba12e450c805384d619a2009c0131016008c40f8033005e13fc2388599101e1d343b480a3140e1e7402988171a62167c2d087fb0fce280c3f5829305161f8c3fb87ef007a094c18185610e8e00440bd80db1ae22aec638821c8027167440b859f0ff616842cc87e7101e004c2a287f680a700c401985f300a6162a067c001140a2bdc06789a513961a0c33a827f0d65046e0e78234821f1f24330892c8217292445440e183fa07dc08c810f078a017204bc07700f21b1c4d340658bfe1a842e88b6100c902560bd878515d9020e1648964810317844d68a8680c7138406940618862260428f80850a8a094c306801102fe0384028855680bf094c2a5404982260172023c187091e1d3c01e8add1a16036c3d2805d0282050c28a8011084a20444bf4001800220da022c1b50f0500060008855008a0254413800110aa168c24d884c808b20ac145810b105d000604b811b10560a4c411828b105e000442c86a1012a209c129806300c2017c0248045008e020441d803d145a11542cc884d19be20ca040c6a1012a209c12983970b4a21342f0877b145634aa000c11b10560a2c41780971092193442e8b25012e212408d882b051620bc326885d0102020c29e8657051620bc149806300c2017c0248045008e1d8c3b0875f140e00044d286830cfe194432982f908aa210c39286ed0b122c7a08dc11b10460a3c4178851012a209c031806100be0124022804709361664365411b812a209c01d883b02522d5c2d2811b109a06d46434129812a209c01d883b00b2046e04a88270b4a21342f28a02812f0254413811b105e0a2c147882b104620dc0c3812904a61a941ad823305da0acc5ab82d9058610bc42c809710ba04c42ab84f702de35546b38324826312cc1f88a9b1509025e21786a5012e0c2c28f80110aae0fc4287412990aa0254413803b0b5220ea08dc11b10460a4c415883702520254413806300c2017c0248045008e094c352865108aa166442681b513ce2f1208dc11b0253042c42a411b906e0254413811584a61a94046410b8b3a2142053c0c108b606c45b7409b86be117a04ac837012a16ac2d385ad10aa213441d85cf18e2296c5cb829510450256148882a80cf2c1c03385ed0bae15dc690872d07c22f945408c9e80cf097464640658bfe17442dd85b90c6a18cc189822d07be09544d68964800b029c033800514c60252002c00500ce02442bc8940800b212c03380051a420f1c08580a7013606cc032409b9166019c04d8c4f00ba073c08a829310fa2f8c6448234822b02c4666410b814e019c42587591406333a053c84b00ce029c2ff85bb02161ee42bc87f88217029c03385ff0b720f1c2dd8adb01362d5c085825103e200445ee811b02c60cda085c0a700ce17fc2dd809b189e2ea40858a310ff2066c2bc410b8bfe2ea42dc83c716ae313c56d810b196e073c0a384ab046a0614327832e821701745ab811102f2051a053c8990b42251a04dc197012b2504048c6811095019e033884a800b0014051809103f60bf453a86050c2a253a048c0050122328c2e9884a8123001405189410cc60bfc5c183cb012a170415182a70d02024204ac00502ce212a002c005109502460518090812707dc1574091855e08544b9400580ca065c6988d4d000a2e0c1e382ff1945019e05180658d022502025c0a313d500a6126805c804301744f689d6800b2d7c0494003822a0194395811500ca000c01488f48007019c0ec811500ca0244010839f0e3226ec32d82b704b60a6449c89a1040619a410583dd0d7a20fc37a87550096000c0028193185d00a608a802900ca252c12982630d4a0a4c5f1887d011b0d6c04a830280cf0454014806512961c644dd865b056e096c33482bb025224e414f829311ea0bb41ad887c80cb26ec32d808d03b2019c15f8064811b000413189c280cf26ec32d82b7000219a410185c301221c64386825b03b201942638129097a30241498bdb11d2064c43488e50fee23ac245865311ce04c40a588ec80cb26ec00082030cb60adc33483dd0122082c010839f0e32096c35e883f0dea1d5402582f30fee04f400180050ee5012e4dd865b056e19a4048871918fe27dc0c9849d0005000604680910342))) (q (ReplayFast.packedGroup 6 0x12c2e586510692267406f835505da19244bd828886ab0d2432889eb068e172c1aa85cf0bb2175c1b6895b108212345c881d50b8619243538356869327ac2e7836d181e16c41a44357809625ec1ab88d5133a037c09f828906762a5c2af4349868e0db42be8385069207742ca4357827204d406f42898966136c40c83090cca1e244d2868305110d560a0805101bd0d1e4f585cf06da27ac1a387bb01861194028827286932e441b689eb069e303c2018d32868f2104246803f06da35142be835514461ee400d8b9106da27ac02583470b2a0e2450443478c2634cc2c683b2868b16fc2dd8c15081a14ba196c1ab0ef10c9e0b687c68633117c2308369133a017218bc2530ece1df2189c59f11890c2e32488c4825b118422f80bf06de35ea08fc8c50b3a08140a588c68057195c3b1878f0f3a04b429b86650cd2047c1eb802a86132324147887a816f19044dd8753077602da0b0c49b063d03be214842f0d4a32ec5ab89b302c2061403680ee8293061c16182fb06761a940a442f986120c2c008832700a2143a179c0fd0e8e0042117cabf164e08bc58342e1885e10a4181841e8597094c65842bf866e18bc19d42bd8faa289a0bec17d01b603fa15dc011085214643ef42b98032036211bc99b05560abc0fb823682ab13ec4d287290d0619d420d84a102aa0802054c0a900010ade4d1895b06d62d5a0e8c4fb1526074209dc13b032100263ce80090f3d0a9e08c82aa8547070c55c42a187f2069439c41d38332074a14fc5e31a4d08c61188934852f1e542de418d937a06342944165817e05920c6caf50692175c583857706de0d9c4d682970dd62c9c1088a80826704cc11a4153807a054c0c642858712109c1db4281807a03f400881c7042e01741b483b907d2117a13fc0db15d903f601e827f00ba021c1af82170386322407e421783ca085c0f3427f86d210841dc40098e86281c0044275836a1c3c5ab426d80f601dc267425d82860b8413940f982fa1e1407c4081874e02020d0c9ad14a902062f086a1020a26b404081a084ab05bc3ba425184a2185c1124251982a0c82123c07108c109163368c390bb908c637e891e845b0304687422787d62f12112c3170631085605f8146841f01ec18189fa841706a44fc420794be3312102c59917cd025e08e820518f207dc255802309920bfc04b80510b7617c426c82b305da12cc01188f3150a23d2102c16f02da129404c8203823a0aac26483c714c21dbc02e40c7819212ba009c1af13f1002654780c6800f004c004400180260004003412f800204ba100c01300021c8a0f5c01306ad07660098001050906ee00082248057000401541b9802613c208fc013023d069600080130da9068e0098358832b18943f6419391d61a4447341678b7e170453881670b1e18920b1cd6f154e2242087c10f0595053e2d0894280671a6c01182c3136e0c040198aef02f6048c00b80d1816609ca032c22d041d00ce16185e8805b00b414685a70b56230c0cd88c68063146428d8010805b00ec0b1802d112e00ec44885a3153a019444a402d806600ec0b18881005a064c06887490f3600c40ca888c806300ec44488910b4622540a780230062195c44c41958076193c44586491132033e578827d144d00c601d88910b4622540c98023113200c43bb87890c9e004c44487ad11162d1421a80cf09ee13fc64b888e806322442d18895111215c42b48031174e2d14441825f0c8d03460c9803b1122222444080e901a2008c44c8657032a168c44a864f174e2d142938882832b224444484b30982223c0c3848f0d6a168c44a4193807622442cc889281a3000400988890f5a22342d18006806700cc13980b3014a00ec0b18033005a09c452281bb0f32085c0ca889312de004c448888911021eb444683ff03261cfc50285a3112a193c3248233111620643fc82bd01a2217c067419387fe22344448193143211444478897096629920cac5991121064e444888d07fe233a0b1c03b006609c413981af036e02cc5cb8c71112a16744498a2b069e03d44cf403380662d5c16b832c806700ec0198b56829f12cc260888f0253061c23740339122168c54e88950bfe10b42e983068063193c54e402d891a03042e48b5706d2118a009c7f7005a00c400987ef051a0a3c3f3803b0fc5004e0098651102500c6009814f102500be5798558805b00b43fb802f00621fac0ca8817100229c2018c0130252204a016c7fb0b52205c3fd802d0b4a203a016c7fb0026204c01680330af215dc1a981631016076439981a30062105c1d0864f0e6a200c5028192806300bc2bb83670af204143fb80310c6e0694129805d039a06e20ecc16303b200bc2bb83670af204143fb807913b600c40d182010fd607ac3d542018fee00bc0d182910fce06cc02e81eb82f20432018c013102600bc08287f716ae2b6418387eb0fe6181c1fe82930061058e009881303b200bc2bb83670af204143fb848102fe07ac02e81a3133a04345b78b5702c61f8a0d1c1ab035e068a086c99d021a051a0f5c7f702fe1a94128834683b300bc2bb845d08ae1fdc01782750fd60a4414987e7006300c43f141a596d206cc0d1c7eb05221f9a0d0cd2b0cf2094454041958b521fea0a7c7eb02530a2c094402f805e1f8c0098813051e04a632887ee805f1ffc00988130252) (q (ReplayFast.packedGroup 6 0x196430889450c0216743ab401981c216ea00ac005009e19644798005009e1964087897b003216ec00a85b9009226dc458864d13e50066002804f0cb225ec00c8649020d006600c8005009e19646b94019800a25ec3268005009e19644648a71021e25ec146889711e61a6c18082c7142d0056002804f0cb2043c4bd880d060223ca002c023034e001408e8015019207f400c85c114ea28ec2a483cb056e31cc19140198046069c002811d0c4a006432b884a8033001401181a7002a032408e81170132006c09080188037001401181a7023a18946b940199956009c02e80111a2e1fd200ac023034e001424c8097002a024432b8194802b24fc32b8288800b008c00a80050035005601181a701460064335800500290066011800511e6028c01181a715b20f1c4c680188147008c0d380a3079616dc15882b70046358c47940a38962008c0d380a30826295c0638bf506520ac40fd84d3065e08d40df80058cae001447a40a383ee0abc11085be8133008c0d38117094e026407a80c88133129c01181a7023a07f44c685bf0c4a028c6b94015832a008c0d380150192129c4c640158046069c0ca8099028a050c26d899b0236005447940998046069c04c81fd0e21065601181a7079a006c08b80f5823a065401181a70036025c6b9401b8036026600c88f2812f047408b83cd0242352411c805d004b0efc00840198046069c00c8025074e0052012c573095e0adc41e40158046069c00a8025056e0bec17f89c5013223240728949051616a4458802d1205009601181a712d622c4149887b191227ca00ac023034e0f344d8802502da0adc10180148033008c0d380f5074e006404b420383f608e41f88c5a812f03d401181a7046a009415b896b012d00964d880230132144c01280a30e89006601181a7028606fc4d8801912d60adc1948513130506fe0d3809701660c2447982fb12d5025e4588291051601a44648651012e365207ac023034e12bc1e3882d0cd502664bd86031a62112404b88c912f6069c03d8099079612c403c8d31127e15cc63189670f8a051464d80f513aa039414588b10b4a00ec48140f592f615cc631813f0286319c04b88c9079612c469882350fd20ddc1478abb10f5025e31f81a712f6025c3128241002219444a28d3105a902662698ca8812f19444a28077061e025c08e8c5f12260aac53084c909ee145c0b684d304061dbc490809914e201741f683e901ea04ac3a682870ed206fc2dc85f10b1503d61bc8c770f7a0ebc1d9823501ea124a120c1fb061a0902190c60f00210bce01e80230862123c28f817d0ab215441dc813f07da0bcc27943118b42221401e807f07b6070c0d581e480ff16844428747007a0bb42478487091a01fc19088cd062223d4213819311ce23941c783790b120ecc34283530f3a1d0c61385e107b90e3e47a838f1a62013a1eec3790b120ecc342835306d61e7455f87430cee12cc52843218e8e0a64326832087b71944477859d11e2023c1b0836b075a02c40a64283807a1944329874705060f740e183db098603fc03c81770a1210b41d643db81b60f6a1eec03d03ca0a1c5c481ab07b701fc5558c8885071d1c01e8d0700fe130c213808705060edc1a581e5035632221ebc48d10810b4e2cc859f11560b4c45043c18046013a1ddc3f107b50eae0728234874f135c5338ad901250e964998c49121d0e86540809a86b32d4c2df85bb134e1034363404f809e23a21abc5c716b61dfa169c48d0dfd062e30086930ba2292c55f82d312e21fb2027c04f1252194445f818b0516229a027c04f125a0d5c041886686af0d5c2cc892686af013c496859f0e5a23e21aac5b90f2a18da0c5c18b009e24b218cc2c304e5062e0ad818b1255056e16c896482b305640ad8af68137026c18c42478136091a194c23f02de104c00841a18d4a2b540d042fd84a6279a070c5b9009307ec0fb80e100220f041e4804880531a8c4d6872f0672061401442b785fa1e02106c0030db5062e30e818b0755074e04f8b86831716ac2d4888d056e23e20afc303066e062c0af8077050e19440e940e38efa1384170813d0d4a034c2a8817f041a0ca41a481c30ca6038c14343499382091a10cc26f08c108363be825306720c0c1ed8c50827b061c245806316ae1722027c04f111a04f42d38926827b0d64027c04f06aa249c09e88bf051e0d24474887111f206d42d48219125504f60278355124e23a40da82710ca204f41064355809e169447c834906ae22fa1a4c28f11d200ec43842818076054e246815316cd013e453829105160a4c4468871009e22fc474834904ff12340b2827f05010bce24682f284ff05ec13f4349917e0d542cf88f8841b219c49441158916061c01e8165041a085c02e404f851622fc329828b117e04540278354822b23a4148888d051622fc1498871022a24ac328859d1251014e0298a4e81db094c119404f81da242433183a5051622fc3318349124a245c027874302a216642ce8353124e023c495404f85161e3c3ce866904d60994527873f0da616140278997125d0e7e3a186d904ce293a1acc88d052a21c414888e9114e16ac2d6892b033623e21abc59906ab194449443498c9a25ea1a3c947004624a2144c927004625020eac0b101ed012e4f5836d0b8607545c88841091a0d1c4ad88d50bae) (ReplayFast.packedGroup 6 0x2ba4410895114a20e2c39f89a906f228143b08af70a7214dc0658173082e0e74640803d15760ecc1e686a104a6113c3bd43cd9052208401e8951183607e42ce83c3065a23121e5c117009d0efe60d83bf079316a464043bf95d2306c2ce85a318020efc54f43c78b4630021dfc5350e4e105c4108829007a008c19683c707860efa1e3c4690a6a032c05083c90516177c1e343c988d202840658a49078f2bdc50387630e9614dc259804e878700f41b081d503790efe01e832d0a6a1c9c6858c0f03aa28ac02e43b1807a0cb468583530a6a2bdc09580cb06f20ecc39383b1100a017460781d4876314d467743ab84c60a4403443a792b20e8e14988770526167443c4195832a069c02e4391876e1044284438f82fe1cca17ec6a505f90dee08e820905110db621482030aad0d9e08e82aa869b2d5c21787de84930d8418d81d583020752087c60b039209242ca8637021e15da198c3670aed0836120820c865310b43c3420d8426017200bc123002e02ca0c4c20d0312004218ac6730ce2084c4d6416981e605a40274311891a275a186c2cf0b910be630c886085e717944f542e3897210ec51940f5802a22bc2ce80f483072014008410790520d6c41040fd8f0a004207ac649115903c6357882881cb2544595802312a2270c07a88ef113e0a4c434810705c611a417988e3007a315424784310772142420883810fc203c46bc835301ca23d417c8183061a03f44f68c2c861b2394296838a8307123c01e818307710be64348431091e00f41dc85050307060c02e836b086d060e0c181a70aa50bce07a859f11dd0b8e1bc865318aa0dec47342d58406062c079401994760062053c0a70501048634b81208597015c6a442b5893213ca158c49909dd005e24c801682471264091429b89320f3a146c4990a55013e257804e851312ac02740c98192013a0e7c1cf009d0a0e251804e84c3135c027425189b6013a120c4df009d08e6253804e822304440274117822e013a08ec11d009d08961e1804e84271374027420d8a4a013a104c517009d080e289804e837f144402741a789aa013a0cac4d1009d062e1e5804e83131484027417d879a013a0bbc3c7009d059633180050cd104c61f4813081fb123407e415d847e09420a2c2211a3500862448020825f0f54130401f803e04ba01ac65d006904d62468164826711fc2d9412185b21f02028c051120101260fe8048823f176c52d411b802a1d62087c34b074504261b082b4820f23c426580f58ca22542011c9510212008c6c040f38952013a03fc4ad009d008e4e18951113e0a4c4348023038e070c03f80db041232241c0803d12ba109c1d98361086d01fe4ae889f1386254401181c3052621a42cc88ed011e0d841b583ad01e602c40994023913e270c4a8829310d2194c0c988e712ba1d1c07a828705da01fc112801111ea008c187800511e60834466407f92a2270c44f829310d203d4143895d007a01e4261807f086d03d64ae8747007a079406d8209084e10dc01e81ab19120e0419840c78962013a011c9510212008c4a8829310d2270c47a859f11c603c424688e5086e036c2348193089610e4063879d140e28d447180f107b60c440e18286818f11a4583808f035603d414f8adf06ca0dac1f085f11a5a031c599804e81eb2c1c0d5808f0bc2036c1d6817701e634b424880fb157e050c33b40f386c202c455d40f181e20a0c21b40f18e8e00f40be843118aa1a7c0088411164103963a3869905e503864f5836d091a1f442f240d78c6e18cc12586aa816f00144648c570cc9028e5a78205023e0a3c43b409980ba28c45f540918f9616643e74027916212dc4544015802a008e30086930ba2292c011849f1359008e3498a010046062c300814504260b8a011c5d10d261804339849f0b8d005600a80268037166442740158036005432686490046024404bc8ab0b3222b2048ccfb0b323002030c5991265008e3008301101a26dc18c8019026a29c200dc015003619243ae80270c92005401188db0b322362011c6490c960054011804f00c2110412140618c92006c32580150046013c609806107a213e440440618c92180434d8015000a008c02784b700c21d8454e853704a62df2030c753094226ec05b89a105361d52013c015148d006e013801b109d009e00a864d0036009c47e864b0862160c5a7848f0762314a013c01b0c021a64325864d002a01e428e842919fa009c2a8855700c202440c48495107201642328a11162615fa048c6010d32147400d864d19fa060c07880f30fe229c43f68019079208d2030c079091e03940c4815d1072035c11a83c907021052013c6010036193434c851d19fa3584274842900f2192c00a89ed004e050c09f8139028a266c030841511fa28741c083aa80c310a428e86990036193467e84e90c0235844f680270272051415785b50c65009e300802309e60f8c3f6401b8c92006c00a8a9c80370e4448384290d321a3c325806104a6150c53885d5030a25842ac82f913da0b2c24a4015803600540fd86010b9e16e401383150022100c3458632804f023c00d8027002a18042e78a3b0b7201241f08c6f130d009e00a86010b9e28ec2dc804900460c0434d8b61136e258c630834c803718042e785b9002a008c2bc8419011d00562e78bfc800b00144bd8015009e)))) (q (q (ReplayFast.packedGroup 6 0x20844a885cf0b96306c09a83c88307001c145882101ea22cc41481030b86254422585cf0bb2172c2eb8c1b030222c42d48c81007a043c452818305da09f41778035113a2b6428a83670021060e452803d01ea22cc6a382bd09661304454848f0e9e2db4050816d051104962f28181058e0afa087c487007a043c09281010022060c0a08514824b0374087c48715d9040e0038103051603d2081c5cf18360f242e581250b9e306c003828f051620a40818be307ea170c4a88821026a2ba42eb80051162130453e87890f26269454782f505ee25640dc864f149214e2081c9511042001c14588a91052061c2e78c1b0b960f2401e8425091e2b744088ac88157278c4f882ed113a2b6419b40078156231c00381a080631a6c1298b6108120c82003c1030a6a001c0fc88210156231c4a88253006217c41aa403183f2001c64081030382232441080310156231c4a882531136043c10182ed13b21e6c3cf8003151e167c45a88c5056e0bfc399864f0c6e0d745e58417080e2c8c1c98198821f20a44a8817b02e607e40038c81020614d40e0867b0156231c0188821042e0c4c06bc0110e66043c06b81050865085e0fc81030a6a070446488210156231c4a88253042e2314304864f0c6e2f2c2ef841713bd085e003859f1901080e464800504a6226c19b8203056614d433f8a7b0f36315c00188b5020a2b62101c5350bbe193c18941f98156231c2e78030820707044648821006202ac463895104a6226c41488c102061a9411982fd05da2b6445a80030f3627642f885cf16c1070633d8821006202ac463895104a6001c44d8829165a17841ce840903822304081818701e208ca0e0c53513b506f610180f283430054465411582ee03ca078c6a5135a0b7416489e50a6210bc5f48b8513720682055c007079101de2d48c1a80a7169460040319802001c014c5a51901001e08a88290052208403b88c50c9e177c5e58031056603c460d88c100a62f8c1cb889b052625442b38d0b00962ba40d580051192164c30f8a7b14f2001c05585f70bea003c0dc41ab85ba0c6a0ccc4b301e501de07880398b3a306a018c951105200c40c0817b104200f408a8d0b037a017403b8038830727bc15c4031806200e607881c0806300c40788053105200a44608821007a25443278bcb022a342c0de832d00960174402831b077e1a9c01c833a822b03c405bc3c7183500c60788c1b078e20a44a8882101e2306c01e8515016e04544148951104204d40788029118200f4327832d17960efc1a780b103aa00c43c2801116fe050e0c585b8816f20a441080f1183600f42e1859d118a0cb4414802911822544410813501e200f43278bcb0bbe33041df834f0162075401880cb014211b40a38749048226ec05b40f1905200a4410803d11362544129805f03d2066407881430bca15d40c08183057e2b9468c862d0e3e03520c1c8290052208407880e1113625440a185e10b8602dc3c78a070bca0604574814115ba2aec24380cb179a2f2c2ef846c8287038468580fd00be00f412981e9033223045b086370d42105c213842d1192164c06a805d1a32060419b8141058e2b7445a84870bbe1572078c951104220a407e803d04a63004078853281fb017c129823d08f2182406a40f1807a35e421380d50b32231205cc25300f6109c23a8478812b05ec39940539052208401e895100a6094c02f869b102a28840f4852f158601b40cc8b6105d217846a7407793a2060a029cc1b0b3a0c2a018c0291182226c4108add1576123424380cb15d22f2c2ef84b5135603f43a48005119226a44dd80528053208401e8951030e123c0188101070e10ac014807711961a74078833b049a050456c82ea80ef00c42128821007a25442478a1f00ee025406e89550021025603b82c110422544018842b091e00f40c38101143e2f2c04a80b91a8604240f281ab013902e601e848f143e061c5b6816d0142032c0808595042e17c402e803502860a2204ac821007a123c4a8818716da0b0460d81e503f216740d588c5070a025203bc82112a20b040188425007a123c50f818700ee004406e8327056a02e40eb4327904200f44a8848f143e00c42128187058201dc0088327038a0ed404a836103f10c9e16081c1983604562ce88c480ef00f403b403190520b04410803d12a2123c50f8187022a00c403bc077039207045b688c501b2165c1c18108806300f42478a1f030e0c9c0b6803116d90c9e247803d030e04041c5897f02860ad40eb8d4311aa27ba15ac48f030e00f432781c5070a02545b64115891e00f40c38101143e0d2c462864f13a2085c1db83b916da0e242078327022a050c1f682b503290d2e247803d030e04040f3824d0b2e1e941db81e5077201740d5834b01610e263518a770ab50e1e2478821007a254450f816b070e0edc4108951084a0e221c5c48f15450e1e410803d091e25440c38a1f02d62db41c38389802201b44aa42c1905220844a88107192e315412a805e81fb0e2c4148ae91042254407e8417077e14dc1298763140e04ac1cd8c8100be109c21685f901aa26b40cc8d19058103f61c5835310522ba44108951073a306c2d48c81007a0ecc1bc812b0dae281c05287630a7216740b981f9118a2aec1c489d1065a0d3c07e439d8d42094c3bd85e713ca26b4572438b9052) (q (ReplayFast.packedGroup 6 0x8ec23280b787c20fbc69040818142016402d807d063e0084053801d008202040f281c704b1029e27180a100b22ad2050c5c70b9209cc13880c300ba06c418f4081808207a203ecb4f18a6029c16f807991da16944714077963601c2025cd2102d209e201cc1770b7d00d60be85b8805307dc5ff82b70472316a013cb01147616e40c5817d02ee0adc0088ad9054d001e0258c8100ee01e40258007051600a444e80350072009c159882101ea02dc414895104a6020415b8d710e66004406b81c90e7a01f41c64081904200e44a882530096009c15980b7105218241ae8081066e060405d4081816e20844a882530072182431b8423082e012c1ae8007051601e404088a5115200a444e80f5116600d4458800505da278c3cf80a1151e2c8c1c983ad09660f2a058c61302850206327803880ff13dc079407992a220844148027056603b4025818280a702042dc404b800e0a2c4108039016e20a44a88079009622a40588c04809725444108829016e00e403c8c1b00a62ba402583c680a7001c1458829104200e432788a51492254405b8079183603d44598035116200143d880e9087213042d181eb005630045288a07076100a64108007051603d445980351162001401c882901d20bbc0148ae900a601fc640803d0c9e229421c80b9115213041df859103d628dc52840b980a6041a058c187091e042203fc07700a7208401c80b71052254403c8c8100a600e44a8800710520a2c41080f5006a22c40148ae9004e0acc1298233016e01e445484c100fe276c4ca407f846622a414c88b30c122fa431b8337082e05cc29f864f0ebe305c452407981aa01e405c4029800e208414580f5053200d401c8027056602dc414895100fe02c4600810b005102c61298233020a012c1988577075a298c0c080bf066e2fa406b816b021a115c07d407f9836001c14580390b5232040258c04806b25444108829016e009c1598007051600d403f88ae806b040c30e8007051625444108829016e00d45744039800e0a2c4568039000e0a2c4568027056602dc414882112a2094c2cf85991902300401e80fd1a1611e428a8637030210b402e40ab8b723584040c17700b901ee1ae85b8804f009c2f8807b1042001c14580f5116602dc414895101420cc453180b505a622b40258ac719022dbc2bb85790b5222a41b788af00ba094c31b808106ba06044ed8847000a101c3278595114a0774055810101ee1e7422b80cb140e2bc407940a1800e0a2c05b8829104225446008c050b4a16641298637190222b421380d4804f01ec003828b016e20a44108951004e02846008c050b4a0b0464040a18916061c1988a63014202d445880b108c1009e03d8821000e0a2c05b882912a2043c00288b101b226ec33484b3004e04441988a63016a037c232870b05a632041b788ad0b522b1c457805d0af206040e78289042a09b456c80890d510446003828b105220844a88c01180a16942cc8c81115a042e01e848d050a035206cc007051622a441080f5116602dc414879b12d219fc44e810b09f604441988a6301b2032405a82348223001c1458c010b321bea087c07b020725444de810309da043a081c0b712a226f433b82dd021d006608e8625003102c607a88b313da093425989ed145e2a1444e82ed058a0cda050c6a309c619c203dc821000e0a2c05b882912a22ba403d8c1b020622c401ac5a9190204444148821007a001c14580f5116602dc4a88959180a043c3278d0b065a06ac0c088a50aee0d841e180b10196028401a8241028d044607a88b3161a193c4528c050c421ed468581ab0aee22a4085867706a612cc3a08536821f306c003828b105220844a885a9180a3204685831a8207001c1458103115201ec083c82912a2061c41080070516306c2d48c81091e25640848c0482072084003828b01ea22cc32b807b18362ba441489510a6a13042d1866918021e3c3a18a070b5232044ac864f114a042c1d8815080f72ba44108007051603d445980b7105203a44a8825300f608cc454807f000a22c426086690f121e4c4d28a8f15f203c40858107113a040c19b8d7102e614fc20b863701fa1ccc4ee8c8082072084003828b12a202dc41482b705fe02e40818c80820f19a43c489a505ee1e4c547871705de097c517819d053a17c41148637034a105c37b853f024e05d203fc253046622a407a88b30d4233441a084b302e60ea418a81d1113901ee003828b12a201ec45889ad12a21a844108253016e20a41ce89e907ce32042d28577180101ee5748007051601fc454882101ea22cc4a88253016e20a432b84c10cd21e243c989a5151e03c408581071902193c07e847916c201ec19a810e820f001c14581038b3e1bea078c67f14a614da03fcae9000e0a2c41080f5116602dc4148951020e1a940c382ed01e200144588103144a19a4259836d056e2e94003828b12a20b0464086a5016e20842cf85a516c222b460087330aee0eb4088820917ca01fa081c789134a332c4ec40b79042254441480b7020630041298029026b00f4299821f03d102de05b81039042001c14580f5116604d42e78b0d1836254441485cb020606641e4803d091e27441968d3300220d3c3c281d4833320844a888290302060c084c03d15ba2bb4196809d070a04220c1c3c9183504d60c18ae91052) (ReplayFast.packedGroup 6 0x6240c580c68107035448240618d4a1894319863508520182017c4890862020c04489ed0442086c31d873302fe00ba07dc5c30bfe209205fc2a700210226352808308622c744f64049885206140244083891204a4605803f0e660a14556806184960042018c031008a253a018c031000e19440d64031800e00c448686510a4500c600580070112008c030893f176a24c445580f707560a4c129865110ea24ec32980bf0106250434d88150061020e002891b12621f2c5db81a30cfe16242c2897c80c30054003865101b2332400386530112020c011800707560a4c328806101ee166400284c104a621dc48e8bbf017e10e42b687610f3603c207bc0050982099c13286c30c8903660058c10804f170c2ff802681ab189404240bf84a604d2058c1bf0d4a151464985d50329022602280890359006608b8a71003102260228083011224ec058878c811301140d68083011202c607283ab192e315402f825506b5022604180450b3204da041c045012d01261638048808b1944003401b801623ca002c0050017002c398800b008a056c00d4045808a0054022800b010629cc005801b0112002c00d815b000e006c2e886510016094c35084090ef60c0c19c89ad085a06b2044c6a10a19019e329800680ab05fc182833e80930adc19e401b8016006c0228121132601240a2805c8093002c00d80451a3a1502022c01b0c9a001a014c181017a040200dc00b017e011400d8a1b0f060d5c0d785eb01660d942bb401b800e012405f801b005201540338a72805303dc0248029017d013657c85370a720a8402681b8805334b42eb800b016208341098028809302244578045017e175c14880491129022603380bf05f2022404fc59d16ed02262eb8b150aee2c1c309836b06c21ee414d85be80cf011405f85d70093001c3288d830016342c01e8a630aee09241b08c88808b019c05f801b001603dc024804514361e0c04f81af036e022410686510ca6013c144840b065e09b41818ca68113019c00580f70092286c04f87a7017e1e0c0db81af0036002c16c85d7164e215c12e83e30561015600587a701aa045c08e87cd1772083411c81ef03e60044064838115c5012607b8067017e022404980490016194402a8b070366083407d40558bae002c18a804101b22c9c1068241042626645f283710b72186c60a841300aa031a06cc00b135a0b6c199803902ee022c69081e08113024c05f85d700ce002c07e8b070aee06cc1b5836103560c6c5938139027e1e9c1078d210112036207ec0670ca2360a07bc0f7017d019e03387fc805300a40c582ca818319740604067817e019c00340fb83562c9a07bc5d7001627ac0c640d580160bec3d940bf81aa03da024c00b05f61e9c56787b303f6012408e81170022177402e85b9082602fa07bc0070eda002c079c02d0a51037e21d84b507b102ee61a8a588163002c1648677156a0f2c0c585b5056e1eca04ec461162605a2049caff00d101ae2d4859d11fe011c1d34067808a002a029c8a30872229200ec43b15ad006e398800b81ca002c326801b00ce006c1678952803723b400d800b8016008c00e806b0ba203f447680670aee05844fa83ed15110076003801d00a6037c4664053803a0a64033401d80a6002c00e800701261f6c47a88e5087623ac47688b709f603cc2b58abc8127233403585d113ea014c005801d04ba0ac41f180bb0e09014e035800b003a014c04980f700ce02c41fe809c8163194c07b85d114c634b4583857718e234840d98361075a062c12081cf0cee02c410e814d099d0276035809301ee2332049c0530126019c0058022812701ac2e880fb00d6174400c8093013a20d44ea409d957e0ab40fb809d0ced024e2e88019157e024c058405380a623b407ec65119b903de2e8801901ee03ee109805681ef264455f82ab055e0c3c0fb801100ba062c12083ca816302fc144809d84820172029c00b00461c1403585d1001617fc05886e9006a16ec0bb85c7193e0904141823900a602ac0fa821103e20c7413b80110166027409d817081eb12fc1bf40f3887626d425a8a6c81bf01ac2f0800b169e008c6298b5915120fb439040bf84260452035c00b0d5a1434062400d938e1f0a005c00b14520392005c0bf018a037c03580e50ca2175c005831f06ae0164273842b06d636241f9800d078a3224143815d1a11002e68781b51346050433787cd001501ae06280bf0bae03cc03589c281e7175c550822e81bf031406bc257000d031647885a311d901ae16789f500d60d6205fcd8511c5014e2ee805280fb24c42d288fa80af05dc00c804e803b007403e8022803b035c326801d00fa035c06f805709c6122422f835f168609a406280bf016a00843288ab50bba07d411d8345033d031603e80d70ca2218a02bc4e309122d0c062805681bf14a427180df091604b206fc07d19d903163158311048a2b4a02bcb3100ae050416880c50741015e55a899b00ae0e8206cca150535035e03e800681ab19444a740c1966619fc27d8918817316644a040b78a6e029e27c84fb124502864da8a27123102061a4805c80fb01f4040831f0ca2126c3824081814213ac060845b061a02042f3846507c23482040c07d0102193435682e48103028427180a7059e020422d80c1091602dc2334081814e0b3c27180a10102))) (q (q (ReplayFast.packedGroup 6 0x17fc03d40bf800617fc039807a816f000c5ab8271009606a404cc1b1013102d65b48002815b000c218848f007a31545c98285070a02b405980f8815b1ccc4f0801081531a940bf82090aa90296042838f196900be001802f00e61512051c87d10e621944f8886e811b023402340978936000a049c0030b421674360408f93fe000a025c00302fa012a01fc00305c2052c040803f011e016416b81cd083e0d8418183810765023e0018c71044d0236001880105e5021e00186a500b206140d3841f06da0c0a02fc0030052000c11385e500be05dc6c48b6b07da05a2023c081092600fc1948003010200fc5ab8227178a07341b083b9010e011c2bb40818336000a035c00310021794113836f04c227ac6324069829e2252033c0d511fe16b444940618006089c02fc05b0b9605dc42b405384e2000a023c63102bd011600182e10d4a015401ac5c30c4a18e2018c003036206a44f680808047000c129847d1976285c4e6842f09c20eec10c817f02ae2f5c29781e28017028c001400984c6000e00180e4800f01441768d468007001c3288002800b036408740038046000c00388ad07560024002806b0015008e2ce8009800a22bc00483aa801f0dec16a8010801300144578003000e0a4c43c800b008e360a001c00512b200141d18003000a0eac4ac4003800e19340028959000a0fdc00480030ca6002c002884b04f6360c14c8567000a0f5c19584c101ee008c3e78943123a2efc0a2861f02ea05740cc8a4f040209ac00781a480471304002859d0fa608c448f8145132e16242c281728007002c002884b04f603a4329802307ae000c1fb4023800a360a001c9570d12130400189d30e921d843cd878f028e140c0ba874305e210fc0dd83a516121b9a005c005129d00260058005808a005400280070012024c07280610046025a004c0e5004622b400280090b4201a2011c00505260eac072800910ee0eac072800700c20a4c1d580e5001200362cc887480131a94129808d000d001600288ad036e019c00288ad001a22cc2cc88ab0e2a22944548a49026a1ec40298493156613040158009140e265c2c4846a801b06dc4598599115622a41eb8397114a292409a87b10c3a014c451815b098200ac2d08743140e21fc0a88a4f08da11ac1a1812f014a032c2c48a6902e100160338023052600c4006886f10e621f443b886b072e13fc14987a9025a0eac2b38253000e18742e789eb156610e407b84c1028a066401a800519d100360038023075600c40068067016a124402f85cf04a60bec1aa862501b605ec5c480ff03ba15e202fc031001a001c01183ab016a03f2006c00700ce008c01883ab00be070c12985f9007a342c05a861d0b9e02a408e89471272245405689230a9e02fc047800d014e1d243b08af7025602dc0658379082e0f0c1d940bf924604740e1808b11c2044c00186e1014e1d242c3812a8153173c1d582530bf200f402f8d0b016a159c0548143030604440908127025206340648299011e12d405f879d028a190c0d740c98252050c0e182530116041c089825b096a051459980f10b0a0ef43b040a98b9e0e5c1d580b50ace094c148861d01521f3c499891d121e2efc07b84c1028a16bc4cb80f103321dac3af8771033a17f2054c3ab04f6187407082990656023c25c800d0e921e6c05f81ed0182028448c85fb02b20802006c9a9001a02a2047c0c9011d03862e783ab00be070c12985f9007a342c04580e104b6000c3b0879b022603040a680a10b0a162448c890b0cfa05ca0a6c0a7096e03c2089c0391a4201740be8c8903a903862e785670f6e234c46b8c3511a2060407b814503121d8407840b581c2044c12985cf011e0cc42bc8a6306de322405a81b3075a1c740ff814d0c4a0a5c0e0403187560a4c0118007006206b413f878d10ed07062e786250c6d0016001879b0ec213f40078004837f1734599896911a506863ea8140815326a40548a1882ab05fc35284310a36120c2ac4117839234ea064c36b06c22b6463d804d022e313406440618d4a094c02a8060824b049409340fd8b9e348c04740d58b42167c44340618b9e018205fc1a104f602fc21d84fb02aa04fc0cc875f0402003c29c403584f60a6401a80f101fa1d7a05fc5cf006b0bec01a80190be231ec0a0817701a900d600c8a610b7616e4055803503f6062c16380be83730064063818b046d06de2cf88a0824b167c08a411385f604945318331191202d411a857702260dbc1d64119823208d2026c2fb055101262ff86a504a62d8431d804914e10016002804c81e3001407841b5800a0b8a005c00b1b2906be002839e8357002c1844155800a05520d2c00514f1068e00585068343001420d419f800a10d2056c00b0159067600289ca8333001433a418d80162fca0c4c0051425060e0058bc08303002c61d4175800a2c620b9c00512f905c6002853a82bb00143c8400f800a003a0adc00506f9051e0028af8828b00140d1414380161f5a0a0c0050cfd04fe00286828277002c353413780161aaa09ac00b116104b6005887a8253002c489412780162512090c00b126d0476005894c822b002c481411180162482087c00b127d043600286648217001433341098016225a083c00b11bd040e13085d300ad03f600284b702a9035627b80c6811300641558cc5056e) (ReplayFast.packedGroup 6 0x18cc063804f0b8613dc34340178006001c1598a5f085a001c00c85d302ee015c31980c7096617c427b8a7a8027000c00382c3002e2a2400989a304e601640598021078200cc4db830102461e840bd8065066d008600180070586005c4d18021004a052401740258006008400382c3002e09cc00980b31512268c02d813b0df21d940bd80248043000c00b800715120b0c139801301660d942f18576802f001c010803d005a000c16183c1136e0c043d08a4500ca09e419b80bd02f6005a016c003007a001c0218149005a008429440438006008401e8007027603cc00182c305f60ce4032804c807b000c3ad80218042058c001802107a600b201dc0030876001c161811b00f60f642e18789106100860018007007606b4001825304461d9c5cb400d80060b0c0444007800e0034001849b007900360068c52800f001c01080430c9a1ff2021c0030042003401680070c92019a010c097004200345f380070b4600543584021812e000c01d80210a5100f60038649129e008600a8006801b1934003c021001a001c01ac65118a5001e001849b001a001c0624021801a001c4af400d801a00d401087fc806b000c0068007004200be01682f880431944010800d000e00ae015809316ed00ae04989428043001c1b9800d812e001c2948003001a001c016876c801b1944001800d04ea268a006c94f000f000c01a800d18a6126c0068035000e00846298b4f00f200a60018cd914e202b2010c003006a003400d88f518a6001c014864f0326008403c840514061e6c2e189bb0fb100a60018c5300362d3c3278281007a064c08b8b931afa10140ff879b13761f642e186a8801b000c01a8007005600343fe802d005204f40c3802f016a2a0c02186090e66012c21785e3053e15dc575836502da02cc057404b8006061c20f805d0c4602f405740438d4a010c21785e30c65010e0cb8002805f000c01a800d0ffa00b40b140298006003401a87fd005a010c003802b005e12440148163016a2a0c2f2805d0aee28ac1b280b301a2040404a8306805f03240b1400d800600ac01a800704a6012c35280510f2e06ac017804101de18ec31e8733001a01cc1f8817f092a034a017c00301f61a940528545010a00bc1598b5707e217c4399810b00aa02a2028c0030d4a094c01d813d06b603b45ab842f1586347c399816f15d5012e0038097005600d4028805f00c21e5c5f380db017e012c26080630eee170c03d40638f2e1e3c3c48a07134a02ec2d280a3051e22e2030c00700a2000c129807b0ece2e54538405f821e169408a4055941606fa028c003000e00ac01a802d008a124c2ff800304a61d9c5ab805100aa0e142ca81dd04e101561298767007e000c5ab809904e1014600182530ece2d5c04b89af022e35f4142808b002201740bc89b300a20e142dd83750c5a0ee2028c3b70c5a1aa2023c6950005011618b8002807f000c0e28476806b1944003402b8c9e001a010c003169e314c116815300f100260018489048e13940e181a90042093c0f14007800e002435f40238b3216246ae4009800e023c38240078006001c0938009025a0a54084814b0b32043a004c007024a0204001803b1539001e001800701c2001c0338007001200fc54e40078006052c00380230006001c0a580d48047081443b828f118900360018b57197632d45f4823f0bdd001e001814b04a6008c00486a500aa001c00689471282166c041400d8006052c1298045001a06b455685f1006a1664486802b123500d6487891d005714140d0400d8006052c07184890359001e001814b0012333c001814b04a601140d686a5010a15142f8800d0966001a006c0850be21514352800d07ca00ac50b81bd060500ae159873b0f12269403f8140801b021c00640238006002435280230ca61ff40e5802d090a061c02180ff01ba0aec1258341067e0acc5ab82ed0262034a011c0030012052c329804700561e5c011804b035a12e412986a5086202140aa8545006a17c40d08d4709ee0bb40288c92809722ec147886c8047000c12986a508fa1394018802303c62fa4036817f00c61df2015c003090a061c1ad80ed005605bc1928b57085e13d40694047801202c4001814b035900ae001834d01d9003603a80028013036432a80d900122a7404680668013000c0a58ccf0006002406c8047029603943ae80a7096e012c048802b048600343a18a0715e203ac50c847a8097000c3be880101b2011c0a580a7035a10b425b825314e2033418186370be2030453d879f05662a3c36286dc808f000c06c80b700d6011c1cc80030b9e018416b8d1d04e6012c518404781b2027405b806b008e1244021805e816f2a7404ec003029606b404e817700b6094c2e980391a42022c0f1409d800603640a580e500062d5c0a5809d092603c40be818b05ce0e5418183af142e18b40d180b681e3000c5ab80f102d209ca078c1a300050276001877d04c203c424b809d18c903c6001877d04c2094c1b4846501ee09bc0f181c301e201c207bc0030efa09841b4846500ee03c6112816881cb000c01d81ac81b3000c32980d901c31ff4016806681b3000c329814b01b2002a06dc8c1051e21ca06cc0030296194c06ac02d0359033621386030c6d0036006887681970bb409f80cc8193000c0828b57016a0174061827280f7)) (q (ReplayFast.packedGroup 5 0xcac00880a5001612e421d80030002001c14c811b01b6037c27d873f0f121d7c07a8a19144a007c3bb400b800e004400180a5000a009c005810d0f1e1e2450389a50056001a005c0010006001c328832b0982036a002c005001300040168002800b0114001c003000a000402740058006001c01480670026004401e85cf18e22a94025805c80071c140028003153a000400e800a8007253c00a8003035a2a744a780310caa253c0078a9d035a000c01882430882001c0198017001204dc146801b00a60084012803914e201741af80e7078a10b41f9863d08b2077c1c8401b8002001c017801b06d2174c21681910c6618941878035007200dc08c4035800e00bc15983c506a20fcc2df837909660a9425d81648063001c0198653006207f402a8167134e00bc1b483e30e6d00c623f8007013600c4017805d02721f4466282ab06be0c8c0b58046806311fc1b4842d08c604cc01c4003953a000c4a7401d800e004400081d30041000e00a8003003a1952016c651169d003e003800f005900ae006802a805b040c00c802f055e2914029402b800e0004008801903722e1c01184f701950076003802d0086004400082fb170e01bc14381db06720cdc3c5854d0061000e01a85d3000500264f680088007001c000801104a6013401a80510006194c38d8363078a0d440eb83830082079a007c0070002003c0198103003200bc01a805d05560094128818e8027027c0344001803a004c06b80130002031200ec6510002007404b802a80030054000400380ee000a02acbd10005014618c8002809f0584001404d8416000a025c1cd0005010e4fc8002807b047c001403980e2000a01ac77d000500ce1118002805f297c001402d9002000a014caa9000500960618002804725ac001402184e6000a00dc2cd000500461618002800300440008097002600d40334011800e00040018c7115110006000801307a6314a000c013003600440008029003b004c382400180020046009807880030044009800111ea004c01088ed19ba193c47585ff09f606d43a4879b11ce033c45b4001800600440098153072e1874074827b0ca2194c47280910002090c3a4879b199e007405080c10a0a067c200822b00460762008c0110026006a008c0070022003e001822300320654027800f02ee081a008c013002201e200bc00303520a8a008c01311ea004400981370006001c00c8025000e006400b82af198a0aac4ea8323018e05ac2db817d0b6a011c055402583fa266c52f85d300710086001801302a62392008c0130ca21d1c00880b9068d004609b80070032005c15582ed061e004431284270316) (ReplayFast.packedGroup 2 0xc00280010ca206aa002c0050006000432887fc800b025c0028003000219443b64005811e00540048005000e0cac005800d0972000c0038049007601f2006c001000e000c02089af007e1944008800d003201ec0dc8023055e29c41bb85b50fca09541a880468017001c0018651000a))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok2437590 : (runProg 6 (evenMask 217) (s2437590,get4 s2437590 0) p2437590).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit123444.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H3_R1_H4_R1_H4_R1_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1_H2_R1.H2 := by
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
  have Z10 := (m.upC 0 0 [2, 16] (by decide))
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
  have Z40 := (m.upC 1 0 [0, 5, 9] (by decide))
  have Z41 := (m.upC 1 0 [0, 5, 17] (by decide))
  have Z42 := (m.upC 1 0 [0, 5, 33] (by decide))
  have Z62 := (m.upC 1 1 [0, 3, 5] (by decide))
  have Z66 := (m.upC 1 1 [0, 5, 9] (by decide))
  have Z67 := (m.upC 1 1 [0, 5, 17] (by decide))
  have Z68 := (m.upC 1 1 [0, 5, 33] (by decide))
  have Z89 := (m.upC 2 0 [3, 0, 6] (by decide))
  have Z99 := (m.upC 2 0 [0, 6, 10] (by decide))
  have Z100 := (m.upC 2 0 [0, 6, 18] (by decide))
  have Z101 := (m.upC 2 0 [0, 6, 34] (by decide))
  have Z115 := (m.upC 2 1 [3, 0, 6] (by decide))
  have Z125 := (m.upC 2 1 [0, 6, 10] (by decide))
  have Z126 := (m.upC 2 1 [0, 6, 18] (by decide))
  have Z127 := (m.upC 2 1 [0, 6, 34] (by decide))
  have Z187 := (m.upC 3 1 [11, 19, 35] (by decide))
  have Z188 := (m.lowC 3 1 [2, 1, 7, 11, 19] (by decide))
  have Z189 := (m.lowC 3 1 [2, 1, 7, 11, 35] (by decide))
  have Z190 := (m.lowC 3 1 [2, 1, 7, 19, 35] (by decide))
  have Z247 := (m.pinC 5 0 (by decide))
  have Z248 := (m.pinC 5 1 (by decide))
  have Z255 := (m.upC 5 0 [7, 13] (by decide))
  have Z256 := (m.upC 5 0 [7, 21] (by decide))
  have Z257 := (m.upC 5 0 [7, 37] (by decide))
  have Z261 := (m.upC 5 0 [13, 21] (by decide))
  have Z262 := (m.upC 5 0 [13, 37] (by decide))
  have Z264 := (m.lowC 5 0 [4, 7, 1, 13, 21, 37] (by decide))
  have Z271 := (m.upC 5 1 [7, 13] (by decide))
  have Z272 := (m.upC 5 1 [7, 21] (by decide))
  have Z273 := (m.upC 5 1 [7, 37] (by decide))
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
  have Z317 := (m.upC 7 0 [6, 5, 15] (by decide))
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
  have Z386 := (m.upC 8 0 [12, 0, 40] (by decide))
  have Z396 := (m.upC 8 1 [9, 10, 0] (by decide))
  have Z399 := (m.upC 8 1 [9, 12, 0] (by decide))
  have Z405 := (m.upC 8 1 [10, 12, 0] (by decide))
  have Z417 := (m.lowC 8 1 [9, 10, 12, 24, 40] (by decide))
  have Z421 := (m.sepC 9 (by decide))
  have Z431 := (m.upC 9 0 [8, 25, 41] (by decide))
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
  have Z474 := (m.sepC 10 (by decide))
  have Z484 := (m.upC 10 0 [11, 26, 42] (by decide))
  have Z490 := (m.upC 10 0 [8, 26, 42] (by decide))
  have Z493 := (m.upC 10 0 [14, 26, 42] (by decide))
  have Z495 := (m.lowC 10 0 [11, 8, 14, 2, 26] (by decide))
  have Z501 := (m.upC 10 1 [11, 8, 14] (by decide))
  have Z503 := (m.upC 10 1 [11, 8, 26] (by decide))
  have Z504 := (m.upC 10 1 [11, 8, 42] (by decide))
  have Z506 := (m.upC 10 1 [11, 14, 26] (by decide))
  have Z507 := (m.upC 10 1 [11, 14, 42] (by decide))
  have Z510 := (m.upC 10 1 [11, 26, 42] (by decide))
  have Z512 := (m.upC 10 1 [8, 14, 26] (by decide))
  have Z522 := (m.lowC 10 1 [11, 8, 14, 2, 42] (by decide))
  have Z525 := (m.lowC 10 1 [11, 14, 2, 26, 42] (by decide))
  have Z526 := (m.lowC 10 1 [8, 14, 2, 26, 42] (by decide))
  have Z527 := (m.sepC 11 (by decide))
  have Z530 := (m.upC 11 0 [10, 9, 27] (by decide))
  have Z554 := (m.upC 11 1 [10, 9, 15] (by decide))
  have Z557 := (m.upC 11 1 [10, 9, 43] (by decide))
  have Z560 := (m.upC 11 1 [10, 15, 43] (by decide))
  have Z566 := (m.upC 11 1 [9, 15, 43] (by decide))
  have Z568 := (m.upC 11 1 [9, 3, 43] (by decide))
  have Z574 := (m.lowC 11 1 [10, 9, 15, 3, 27] (by decide))
  have Z575 := (m.lowC 11 1 [10, 9, 15, 3, 43] (by decide))
  have Z576 := (m.lowC 11 1 [10, 9, 15, 27, 43] (by decide))
  have Z577 := (m.lowC 11 1 [10, 9, 3, 27, 43] (by decide))
  have Z578 := (m.lowC 11 1 [10, 15, 3, 27, 43] (by decide))
  have Z579 := (m.lowC 11 1 [9, 15, 3, 27, 43] (by decide))
  have Z580 := (m.sepC 12 (by decide))
  have Z590 := (m.upC 12 0 [13, 28, 44] (by decide))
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
  have Z633 := (m.sepC 13 (by decide))
  have Z635 := (m.upC 13 0 [12, 15, 5] (by decide))
  have Z642 := (m.upC 13 0 [12, 5, 45] (by decide))
  have Z644 := (m.upC 13 0 [15, 9, 5] (by decide))
  have Z647 := (m.upC 13 0 [15, 5, 29] (by decide))
  have Z650 := (m.upC 13 0 [9, 5, 29] (by decide))
  have Z651 := (m.upC 13 0 [9, 5, 45] (by decide))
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
  have Z760 := (m.lowC 15 0 [14, 13, 11, 7, 31] (by decide))
  have Z766 := (m.upC 15 1 [14, 13, 11] (by decide))
  have Z768 := (m.upC 15 1 [14, 13, 31] (by decide))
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
  have Z790 := (m.lowC 15 1 [14, 11, 7, 31, 47] (by decide))
  have Z791 := (m.lowC 15 1 [13, 11, 7, 31, 47] (by decide))
  have Z798 := (m.upC 16 0 [17, 20, 0] (by decide))
  have Z802 := (m.upC 16 0 [17, 0, 48] (by decide))
  have Z811 := (m.upC 16 0 [20, 0, 48] (by decide))
  have Z821 := (m.upC 16 1 [17, 18, 0] (by decide))
  have Z824 := (m.upC 16 1 [17, 20, 0] (by decide))
  have Z830 := (m.upC 16 1 [18, 20, 0] (by decide))
  have Z840 := (m.lowC 16 1 [17, 18, 20, 24, 48] (by decide))
  have Z845 := (m.sepC 17 (by decide))
  have Z854 := (m.upC 17 0 [16, 25, 49] (by decide))
  have Z868 := (m.lowC 17 0 [16, 19, 21, 1, 49] (by decide))
  have Z872 := (m.upC 17 1 [16, 19, 21] (by decide))
  have Z873 := (m.upC 17 1 [16, 19, 25] (by decide))
  have Z875 := (m.upC 17 1 [16, 19, 49] (by decide))
  have Z876 := (m.upC 17 1 [16, 21, 25] (by decide))
  have Z880 := (m.upC 17 1 [16, 25, 49] (by decide))
  have Z882 := (m.upC 17 1 [19, 21, 25] (by decide))
  have Z884 := (m.upC 17 1 [19, 21, 49] (by decide))
  have Z886 := (m.upC 17 1 [19, 25, 49] (by decide))
  have Z889 := (m.upC 17 1 [21, 25, 49] (by decide))
  have Z892 := (m.lowC 17 1 [16, 19, 21, 25, 1] (by decide))
  have Z894 := (m.lowC 17 1 [16, 19, 21, 1, 49] (by decide))
  have Z896 := (m.lowC 17 1 [16, 21, 25, 1, 49] (by decide))
  have Z898 := (m.sepC 18 (by decide))
  have Z925 := (m.upC 18 1 [19, 16, 22] (by decide))
  have Z926 := (m.upC 18 1 [19, 16, 26] (by decide))
  have Z928 := (m.upC 18 1 [19, 16, 50] (by decide))
  have Z929 := (m.upC 18 1 [19, 22, 26] (by decide))
  have Z931 := (m.upC 18 1 [19, 22, 50] (by decide))
  have Z933 := (m.upC 18 1 [19, 26, 50] (by decide))
  have Z935 := (m.upC 18 1 [16, 22, 26] (by decide))
  have Z937 := (m.upC 18 1 [16, 22, 50] (by decide))
  have Z939 := (m.upC 18 1 [16, 26, 50] (by decide))
  have Z947 := (m.lowC 18 1 [19, 16, 22, 2, 50] (by decide))
  have Z949 := (m.lowC 18 1 [19, 22, 26, 2, 50] (by decide))
  have Z950 := (m.lowC 18 1 [16, 22, 26, 2, 50] (by decide))
  have Z951 := (m.sepC 19 (by decide))
  have Z978 := (m.upC 19 1 [18, 17, 23] (by decide))
  have Z980 := (m.upC 19 1 [18, 17, 3] (by decide))
  have Z989 := (m.upC 19 1 [17, 23, 3] (by decide))
  have Z998 := (m.lowC 19 1 [18, 17, 23, 27, 3] (by decide))
  have Z999 := (m.lowC 19 1 [18, 17, 23, 27, 51] (by decide))
  have Z1001 := (m.lowC 19 1 [18, 17, 27, 3, 51] (by decide))
  have Z1002 := (m.lowC 19 1 [18, 23, 27, 3, 51] (by decide))
  have Z1003 := (m.lowC 19 1 [17, 23, 27, 3, 51] (by decide))
  have Z1004 := (m.sepC 20 (by decide))
  have Z1027 := (m.lowC 20 0 [21, 22, 16, 4, 52] (by decide))
  have Z1032 := (m.upC 20 1 [21, 22, 28] (by decide))
  have Z1034 := (m.upC 20 1 [21, 22, 52] (by decide))
  have Z1035 := (m.upC 20 1 [21, 16, 28] (by decide))
  have Z1037 := (m.upC 20 1 [21, 16, 52] (by decide))
  have Z1039 := (m.upC 20 1 [21, 28, 52] (by decide))
  have Z1043 := (m.upC 20 1 [22, 16, 52] (by decide))
  have Z1045 := (m.upC 20 1 [22, 28, 52] (by decide))
  have Z1048 := (m.upC 20 1 [16, 28, 52] (by decide))
  have Z1051 := (m.lowC 20 1 [21, 22, 16, 28, 4] (by decide))
  have Z1057 := (m.sepC 21 (by decide))
  have Z1060 := (m.upC 21 0 [20, 23, 5] (by decide))
  have Z1063 := (m.upC 21 0 [20, 17, 5] (by decide))
  have Z1067 := (m.upC 21 0 [20, 5, 53] (by decide))
  have Z1069 := (m.upC 21 0 [23, 17, 5] (by decide))
  have Z1076 := (m.upC 21 0 [17, 5, 53] (by decide))
  have Z1077 := (m.upC 21 0 [29, 5, 53] (by decide))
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
  have Z1124 := (m.upC 22 0 [20, 30, 6] (by decide))
  have Z1126 := (m.upC 22 0 [20, 6, 54] (by decide))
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
  have Z1191 := (m.upC 23 1 [22, 21, 31] (by decide))
  have Z1193 := (m.upC 23 1 [22, 21, 55] (by decide))
  have Z1194 := (m.upC 23 1 [22, 19, 31] (by decide))
  have Z1196 := (m.upC 23 1 [22, 19, 55] (by decide))
  have Z1198 := (m.upC 23 1 [22, 31, 55] (by decide))
  have Z1200 := (m.upC 23 1 [21, 19, 31] (by decide))
  have Z1202 := (m.upC 23 1 [21, 19, 55] (by decide))
  have Z1204 := (m.upC 23 1 [21, 31, 55] (by decide))
  have Z1207 := (m.upC 23 1 [19, 31, 55] (by decide))
  have Z1210 := (m.lowC 23 1 [22, 21, 19, 31, 7] (by decide))
  have Z1212 := (m.lowC 23 1 [22, 21, 19, 7, 55] (by decide))
  have Z1213 := (m.lowC 23 1 [22, 21, 31, 7, 55] (by decide))
  have Z1223 := (m.upC 24 0 [25, 28, 56] (by decide))
  have Z1225 := (m.upC 24 0 [25, 16, 56] (by decide))
  have Z1229 := (m.upC 24 0 [26, 28, 56] (by decide))
  have Z1234 := (m.upC 24 0 [28, 16, 56] (by decide))
  have Z1269 := (m.sepC 25 (by decide))
  have Z1270 := (m.upC 25 0 [24, 27, 29] (by decide))
  have Z1272 := (m.upC 25 0 [24, 27, 9] (by decide))
  have Z1275 := (m.upC 25 0 [24, 29, 9] (by decide))
  have Z1281 := (m.upC 25 0 [27, 29, 9] (by decide))
  have Z1294 := (m.lowC 25 0 [24, 29, 17, 9, 57] (by decide))
  have Z1312 := (m.upC 25 1 [29, 17, 9] (by decide))
  have Z1317 := (m.lowC 25 1 [24, 27, 29, 17, 57] (by decide))
  have Z1318 := (m.lowC 25 1 [24, 27, 29, 9, 57] (by decide))
  have Z1319 := (m.lowC 25 1 [24, 27, 17, 9, 57] (by decide))
  have Z1320 := (m.lowC 25 1 [24, 29, 17, 9, 57] (by decide))
  have Z1321 := (m.lowC 25 1 [27, 29, 17, 9, 57] (by decide))
  have Z1322 := (m.sepC 26 (by decide))
  have Z1328 := (m.upC 26 0 [27, 30, 10] (by decide))
  have Z1334 := (m.upC 26 0 [24, 30, 10] (by decide))
  have Z1348 := (m.lowC 26 0 [24, 30, 18, 10, 58] (by decide))
  have Z1365 := (m.upC 26 1 [30, 18, 10] (by decide))
  have Z1368 := (m.upC 26 1 [18, 10, 58] (by decide))
  have Z1369 := (m.lowC 26 1 [27, 24, 30, 18, 10] (by decide))
  have Z1375 := (m.sepC 27 (by decide))
  have Z1378 := (m.upC 27 0 [26, 25, 11] (by decide))
  have Z1379 := (m.upC 27 0 [26, 25, 59] (by decide))
  have Z1384 := (m.upC 27 0 [26, 19, 59] (by decide))
  have Z1385 := (m.upC 27 0 [26, 11, 59] (by decide))
  have Z1390 := (m.upC 27 0 [25, 19, 59] (by decide))
  have Z1391 := (m.upC 27 0 [25, 11, 59] (by decide))
  have Z1395 := (m.upC 27 0 [19, 11, 59] (by decide))
  have Z1396 := (m.lowC 27 0 [26, 25, 31, 19, 11] (by decide))
  have Z1428 := (m.sepC 28 (by decide))
  have Z1434 := (m.upC 28 0 [29, 24, 12] (by decide))
  have Z1450 := (m.lowC 28 0 [29, 30, 24, 20, 60] (by decide))
  have Z1451 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
  have Z1453 := (m.lowC 28 0 [29, 24, 20, 12, 60] (by decide))
  have Z1456 := (m.upC 28 1 [29, 30, 20] (by decide))
  have Z1462 := (m.upC 28 1 [29, 20, 12] (by decide))
  have Z1468 := (m.upC 28 1 [30, 20, 12] (by decide))
  have Z1476 := (m.lowC 28 1 [29, 30, 24, 20, 60] (by decide))
  have Z1477 := (m.lowC 28 1 [29, 30, 24, 12, 60] (by decide))
  have Z1478 := (m.lowC 28 1 [29, 30, 20, 12, 60] (by decide))
  have Z1479 := (m.lowC 28 1 [29, 24, 20, 12, 60] (by decide))
  have Z1480 := (m.lowC 28 1 [30, 24, 20, 12, 60] (by decide))
  have Z1481 := (m.sepC 29 (by decide))
  have Z1487 := (m.upC 29 0 [28, 25, 13] (by decide))
  have Z1488 := (m.upC 29 0 [28, 25, 61] (by decide))
  have Z1490 := (m.upC 29 0 [28, 21, 61] (by decide))
  have Z1491 := (m.upC 29 0 [28, 13, 61] (by decide))
  have Z1499 := (m.upC 29 0 [25, 21, 61] (by decide))
  have Z1500 := (m.upC 29 0 [25, 13, 61] (by decide))
  have Z1502 := (m.lowC 29 0 [28, 31, 25, 21, 13] (by decide))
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
  have Z1528 := (m.lowC 29 1 [28, 31, 25, 21, 13] (by decide))
  have Z1529 := (m.lowC 29 1 [28, 31, 25, 21, 61] (by decide))
  have Z1530 := (m.lowC 29 1 [28, 31, 25, 13, 61] (by decide))
  have Z1531 := (m.lowC 29 1 [28, 31, 21, 13, 61] (by decide))
  have Z1532 := (m.lowC 29 1 [28, 25, 21, 13, 61] (by decide))
  have Z1534 := (m.sepC 30 (by decide))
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
  have Z1582 := (m.lowC 30 1 [31, 28, 26, 22, 62] (by decide))
  have Z1583 := (m.lowC 30 1 [31, 28, 26, 14, 62] (by decide))
  have Z1584 := (m.lowC 30 1 [31, 28, 22, 14, 62] (by decide))
  have Z1585 := (m.lowC 30 1 [31, 26, 22, 14, 62] (by decide))
  have Z1586 := (m.lowC 30 1 [28, 26, 22, 14, 62] (by decide))
  have Z1615 := (m.upC 31 1 [30, 29, 23] (by decide))
  have Z1616 := (m.upC 31 1 [30, 29, 15] (by decide))
  have Z1617 := (m.upC 31 1 [30, 29, 63] (by decide))
  have Z1622 := (m.upC 31 1 [30, 23, 63] (by decide))
  have Z1623 := (m.upC 31 1 [30, 15, 63] (by decide))
  have Z1627 := (m.upC 31 1 [29, 23, 15] (by decide))
  have Z1628 := (m.upC 31 1 [29, 23, 63] (by decide))
  have Z1629 := (m.upC 31 1 [29, 15, 63] (by decide))
  have Z1634 := (m.lowC 31 1 [30, 29, 27, 23, 15] (by decide))
  have Z1635 := (m.lowC 31 1 [30, 29, 27, 23, 63] (by decide))
  have Z1636 := (m.lowC 31 1 [30, 29, 27, 15, 63] (by decide))
  have Z1637 := (m.lowC 31 1 [30, 29, 23, 15, 63] (by decide))
  have Z1638 := (m.lowC 31 1 [30, 27, 23, 15, 63] (by decide))
  have Z1639 := (m.lowC 31 1 [29, 27, 23, 15, 63] (by decide))
  have Z1644 := (m.upC 32 0 [33, 34, 0] (by decide))
  have Z1650 := (m.upC 32 0 [33, 48, 0] (by decide))
  have Z1653 := (m.upC 32 0 [34, 36, 0] (by decide))
  have Z1656 := (m.upC 32 0 [34, 48, 0] (by decide))
  have Z1670 := (m.upC 32 1 [33, 34, 0] (by decide))
  have Z1673 := (m.upC 32 1 [33, 36, 0] (by decide))
  have Z1679 := (m.upC 32 1 [34, 36, 0] (by decide))
  have Z1687 := (m.lowC 32 1 [33, 34, 36, 40, 48] (by decide))
  have Z1693 := (m.sepC 33 (by decide))
  have Z1701 := (m.upC 33 0 [32, 41, 49] (by decide))
  have Z1707 := (m.upC 33 0 [35, 41, 49] (by decide))
  have Z1710 := (m.upC 33 0 [37, 41, 49] (by decide))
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
  have Z1741 := (m.lowC 33 1 [32, 35, 37, 41, 1] (by decide))
  have Z1742 := (m.lowC 33 1 [32, 35, 37, 49, 1] (by decide))
  have Z1744 := (m.lowC 33 1 [32, 37, 41, 49, 1] (by decide))
  have Z1745 := (m.lowC 33 1 [35, 37, 41, 49, 1] (by decide))
  have Z1746 := (m.sepC 34 (by decide))
  have Z1754 := (m.upC 34 0 [35, 42, 50] (by decide))
  have Z1763 := (m.upC 34 0 [38, 42, 50] (by decide))
  have Z1769 := (m.lowC 34 0 [35, 32, 38, 50, 2] (by decide))
  have Z1773 := (m.upC 34 1 [35, 32, 38] (by decide))
  have Z1774 := (m.upC 34 1 [35, 32, 42] (by decide))
  have Z1775 := (m.upC 34 1 [35, 32, 50] (by decide))
  have Z1777 := (m.upC 34 1 [35, 38, 42] (by decide))
  have Z1778 := (m.upC 34 1 [35, 38, 50] (by decide))
  have Z1780 := (m.upC 34 1 [35, 42, 50] (by decide))
  have Z1784 := (m.upC 34 1 [32, 38, 50] (by decide))
  have Z1786 := (m.upC 34 1 [32, 42, 50] (by decide))
  have Z1794 := (m.lowC 34 1 [35, 32, 38, 42, 2] (by decide))
  have Z1797 := (m.lowC 34 1 [35, 38, 42, 50, 2] (by decide))
  have Z1798 := (m.lowC 34 1 [32, 38, 42, 50, 2] (by decide))
  have Z1799 := (m.sepC 35 (by decide))
  have Z1800 := (m.upC 35 0 [34, 33, 39] (by decide))
  have Z1802 := (m.upC 35 0 [34, 33, 51] (by decide))
  have Z1805 := (m.upC 35 0 [34, 39, 51] (by decide))
  have Z1811 := (m.upC 35 0 [33, 39, 51] (by decide))
  have Z1821 := (m.lowC 35 0 [34, 33, 39, 43, 3] (by decide))
  have Z1826 := (m.upC 35 1 [34, 33, 39] (by decide))
  have Z1827 := (m.upC 35 1 [34, 33, 43] (by decide))
  have Z1830 := (m.upC 35 1 [34, 39, 43] (by decide))
  have Z1832 := (m.upC 35 1 [34, 39, 3] (by decide))
  have Z1834 := (m.upC 35 1 [34, 43, 3] (by decide))
  have Z1836 := (m.upC 35 1 [33, 39, 43] (by decide))
  have Z1846 := (m.lowC 35 1 [34, 33, 39, 43, 51] (by decide))
  have Z1847 := (m.lowC 35 1 [34, 33, 39, 43, 3] (by decide))
  have Z1848 := (m.lowC 35 1 [34, 33, 39, 51, 3] (by decide))
  have Z1849 := (m.lowC 35 1 [34, 33, 43, 51, 3] (by decide))
  have Z1850 := (m.lowC 35 1 [34, 39, 43, 51, 3] (by decide))
  have Z1851 := (m.lowC 35 1 [33, 39, 43, 51, 3] (by decide))
  have Z1852 := (m.sepC 36 (by decide))
  have Z1875 := (m.lowC 36 0 [37, 38, 32, 52, 4] (by decide))
  have Z1879 := (m.upC 36 1 [37, 38, 32] (by decide))
  have Z1881 := (m.upC 36 1 [37, 38, 52] (by decide))
  have Z1883 := (m.upC 36 1 [37, 32, 44] (by decide))
  have Z1884 := (m.upC 36 1 [37, 32, 52] (by decide))
  have Z1886 := (m.upC 36 1 [37, 44, 52] (by decide))
  have Z1890 := (m.upC 36 1 [38, 32, 52] (by decide))
  have Z1892 := (m.upC 36 1 [38, 44, 52] (by decide))
  have Z1895 := (m.upC 36 1 [32, 44, 52] (by decide))
  have Z1900 := (m.lowC 36 1 [37, 38, 32, 44, 4] (by decide))
  have Z1912 := (m.upC 37 0 [36, 33, 5] (by decide))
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
  have Z1965 := (m.upC 38 0 [39, 34, 6] (by decide))
  have Z1967 := (m.upC 38 0 [39, 46, 6] (by decide))
  have Z1968 := (m.upC 38 0 [39, 54, 6] (by decide))
  have Z1971 := (m.upC 38 0 [36, 34, 6] (by decide))
  have Z1977 := (m.upC 38 0 [34, 54, 6] (by decide))
  have Z1978 := (m.upC 38 0 [46, 54, 6] (by decide))
  have Z1988 := (m.upC 38 1 [39, 36, 6] (by decide))
  have Z1991 := (m.upC 38 1 [39, 34, 6] (by decide))
  have Z1993 := (m.upC 38 1 [39, 46, 6] (by decide))
  have Z1994 := (m.upC 38 1 [39, 54, 6] (by decide))
  have Z1999 := (m.upC 38 1 [36, 46, 6] (by decide))
  have Z2000 := (m.upC 38 1 [36, 54, 6] (by decide))
  have Z2002 := (m.upC 38 1 [34, 46, 6] (by decide))
  have Z2003 := (m.upC 38 1 [34, 54, 6] (by decide))
  have Z2004 := (m.upC 38 1 [46, 54, 6] (by decide))
  have Z2005 := (m.lowC 38 1 [39, 36, 34, 46, 54] (by decide))
  have Z2011 := (m.sepC 39 (by decide))
  have Z2025 := (m.upC 39 0 [37, 47, 55] (by decide))
  have Z2028 := (m.upC 39 0 [35, 47, 55] (by decide))
  have Z2033 := (m.lowC 39 0 [38, 37, 35, 47, 7] (by decide))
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
  have Z2059 := (m.lowC 39 1 [38, 37, 35, 47, 7] (by decide))
  have Z2060 := (m.lowC 39 1 [38, 37, 35, 55, 7] (by decide))
  have Z2061 := (m.lowC 39 1 [38, 37, 47, 55, 7] (by decide))
  have Z2067 := (m.upC 40 0 [41, 42, 56] (by decide))
  have Z2070 := (m.upC 40 0 [41, 44, 56] (by decide))
  have Z2072 := (m.upC 40 0 [41, 32, 56] (by decide))
  have Z2074 := (m.upC 40 0 [41, 56, 8] (by decide))
  have Z2076 := (m.upC 40 0 [42, 44, 56] (by decide))
  have Z2078 := (m.upC 40 0 [42, 32, 56] (by decide))
  have Z2080 := (m.upC 40 0 [42, 56, 8] (by decide))
  have Z2081 := (m.upC 40 0 [44, 32, 56] (by decide))
  have Z2083 := (m.upC 40 0 [44, 56, 8] (by decide))
  have Z2117 := (m.sepC 41 (by decide))
  have Z2124 := (m.upC 41 0 [40, 45, 9] (by decide))
  have Z2138 := (m.lowC 41 0 [40, 43, 45, 33, 57] (by decide))
  have Z2140 := (m.lowC 41 0 [40, 43, 45, 57, 9] (by decide))
  have Z2141 := (m.lowC 41 0 [40, 43, 33, 57, 9] (by decide))
  have Z2143 := (m.lowC 41 0 [43, 45, 33, 57, 9] (by decide))
  have Z2154 := (m.upC 41 1 [43, 45, 33] (by decide))
  have Z2156 := (m.upC 41 1 [43, 45, 9] (by decide))
  have Z2158 := (m.upC 41 1 [43, 33, 9] (by decide))
  have Z2161 := (m.upC 41 1 [45, 33, 9] (by decide))
  have Z2164 := (m.lowC 41 1 [40, 43, 45, 33, 57] (by decide))
  have Z2166 := (m.lowC 41 1 [40, 43, 45, 57, 9] (by decide))
  have Z2167 := (m.lowC 41 1 [40, 43, 33, 57, 9] (by decide))
  have Z2168 := (m.lowC 41 1 [40, 45, 33, 57, 9] (by decide))
  have Z2169 := (m.lowC 41 1 [43, 45, 33, 57, 9] (by decide))
  have Z2170 := (m.sepC 42 (by decide))
  have Z2191 := (m.lowC 42 0 [43, 40, 46, 34, 58] (by decide))
  have Z2193 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
  have Z2194 := (m.lowC 42 0 [43, 40, 34, 58, 10] (by decide))
  have Z2195 := (m.lowC 42 0 [43, 46, 34, 58, 10] (by decide))
  have Z2196 := (m.lowC 42 0 [40, 46, 34, 58, 10] (by decide))
  have Z2202 := (m.upC 42 1 [43, 46, 58] (by decide))
  have Z2206 := (m.upC 42 1 [43, 58, 10] (by decide))
  have Z2216 := (m.upC 42 1 [34, 58, 10] (by decide))
  have Z2218 := (m.lowC 42 1 [43, 40, 46, 34, 10] (by decide))
  have Z2250 := (m.upC 43 1 [42, 41, 47] (by decide))
  have Z2251 := (m.upC 43 1 [42, 41, 35] (by decide))
  have Z2253 := (m.upC 43 1 [42, 41, 11] (by decide))
  have Z2254 := (m.upC 43 1 [42, 47, 35] (by decide))
  have Z2256 := (m.upC 43 1 [42, 47, 11] (by decide))
  have Z2258 := (m.upC 43 1 [42, 35, 11] (by decide))
  have Z2260 := (m.upC 43 1 [41, 47, 35] (by decide))
  have Z2262 := (m.upC 43 1 [41, 47, 11] (by decide))
  have Z2264 := (m.upC 43 1 [41, 35, 11] (by decide))
  have Z2267 := (m.upC 43 1 [47, 35, 11] (by decide))
  have Z2270 := (m.lowC 43 1 [42, 41, 47, 35, 59] (by decide))
  have Z2272 := (m.lowC 43 1 [42, 41, 47, 59, 11] (by decide))
  have Z2273 := (m.lowC 43 1 [42, 41, 35, 59, 11] (by decide))
  have Z2274 := (m.lowC 43 1 [42, 47, 35, 59, 11] (by decide))
  have Z2276 := (m.sepC 44 (by decide))
  have Z2280 := (m.upC 44 0 [45, 46, 12] (by decide))
  have Z2283 := (m.upC 44 0 [45, 40, 12] (by decide))
  have Z2297 := (m.lowC 44 0 [45, 46, 40, 36, 60] (by decide))
  have Z2299 := (m.lowC 44 0 [45, 46, 40, 60, 12] (by decide))
  have Z2304 := (m.upC 44 1 [45, 46, 36] (by decide))
  have Z2306 := (m.upC 44 1 [45, 46, 12] (by decide))
  have Z2311 := (m.upC 44 1 [45, 36, 12] (by decide))
  have Z2323 := (m.lowC 44 1 [45, 46, 40, 36, 60] (by decide))
  have Z2325 := (m.lowC 44 1 [45, 46, 40, 60, 12] (by decide))
  have Z2326 := (m.lowC 44 1 [45, 46, 36, 60, 12] (by decide))
  have Z2327 := (m.lowC 44 1 [45, 40, 36, 60, 12] (by decide))
  have Z2328 := (m.lowC 44 1 [46, 40, 36, 60, 12] (by decide))
  have Z2329 := (m.sepC 45 (by decide))
  have Z2330 := (m.upC 45 0 [44, 47, 41] (by decide))
  have Z2332 := (m.upC 45 0 [44, 47, 61] (by decide))
  have Z2335 := (m.upC 45 0 [44, 41, 61] (by decide))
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
  have Z2377 := (m.lowC 45 1 [44, 47, 41, 37, 13] (by decide))
  have Z2379 := (m.lowC 45 1 [44, 47, 37, 61, 13] (by decide))
  have Z2380 := (m.lowC 45 1 [44, 41, 37, 61, 13] (by decide))
  have Z2381 := (m.lowC 45 1 [47, 41, 37, 61, 13] (by decide))
  have Z2382 := (m.sepC 46 (by decide))
  have Z2383 := (m.upC 46 0 [47, 44, 42] (by decide))
  have Z2385 := (m.upC 46 0 [47, 44, 62] (by decide))
  have Z2387 := (m.upC 46 0 [47, 42, 38] (by decide))
  have Z2388 := (m.upC 46 0 [47, 42, 62] (by decide))
  have Z2390 := (m.upC 46 0 [47, 38, 62] (by decide))
  have Z2392 := (m.upC 46 0 [47, 62, 14] (by decide))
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
  have Z2415 := (m.upC 46 1 [47, 42, 14] (by decide))
  have Z2416 := (m.upC 46 1 [47, 38, 62] (by decide))
  have Z2418 := (m.upC 46 1 [47, 62, 14] (by decide))
  have Z2419 := (m.upC 46 1 [44, 42, 38] (by decide))
  have Z2420 := (m.upC 46 1 [44, 42, 62] (by decide))
  have Z2421 := (m.upC 46 1 [44, 42, 14] (by decide))
  have Z2422 := (m.upC 46 1 [44, 38, 62] (by decide))
  have Z2424 := (m.upC 46 1 [44, 62, 14] (by decide))
  have Z2429 := (m.lowC 46 1 [47, 44, 42, 38, 62] (by decide))
  have Z2430 := (m.lowC 46 1 [47, 44, 42, 38, 14] (by decide))
  have Z2431 := (m.lowC 46 1 [47, 44, 42, 62, 14] (by decide))
  have Z2433 := (m.lowC 46 1 [47, 42, 38, 62, 14] (by decide))
  have Z2434 := (m.lowC 46 1 [44, 42, 38, 62, 14] (by decide))
  have Z2435 := (m.sepC 47 (by decide))
  have Z2456 := (m.lowC 47 0 [46, 45, 43, 39, 63] (by decide))
  have Z2458 := (m.lowC 47 0 [46, 45, 43, 63, 15] (by decide))
  have Z2459 := (m.lowC 47 0 [46, 45, 39, 63, 15] (by decide))
  have Z2460 := (m.lowC 47 0 [46, 43, 39, 63, 15] (by decide))
  have Z2461 := (m.lowC 47 0 [45, 43, 39, 63, 15] (by decide))
  have Z2462 := (m.upC 47 1 [46, 45, 43] (by decide))
  have Z2467 := (m.upC 47 1 [46, 43, 63] (by decide))
  have Z2468 := (m.upC 47 1 [46, 43, 15] (by decide))
  have Z2470 := (m.upC 47 1 [46, 39, 15] (by decide))
  have Z2471 := (m.upC 47 1 [46, 63, 15] (by decide))
  have Z2473 := (m.upC 47 1 [45, 43, 63] (by decide))
  have Z2480 := (m.upC 47 1 [43, 63, 15] (by decide))
  have Z2481 := (m.upC 47 1 [39, 63, 15] (by decide))
  have Z2482 := (m.lowC 47 1 [46, 45, 43, 39, 63] (by decide))
  have Z2483 := (m.lowC 47 1 [46, 45, 43, 39, 15] (by decide))
  have Z2484 := (m.lowC 47 1 [46, 45, 43, 63, 15] (by decide))
  have Z2485 := (m.lowC 47 1 [46, 45, 39, 63, 15] (by decide))
  have Z2486 := (m.lowC 47 1 [46, 43, 39, 63, 15] (by decide))
  have Z2487 := (m.lowC 47 1 [45, 43, 39, 63, 15] (by decide))
  have Z2490 := (m.upC 48 0 [49, 50, 56] (by decide))
  have Z2496 := (m.upC 48 0 [49, 56, 32] (by decide))
  have Z2497 := (m.upC 48 0 [49, 56, 16] (by decide))
  have Z2502 := (m.upC 48 0 [50, 56, 32] (by decide))
  have Z2503 := (m.upC 48 0 [50, 56, 16] (by decide))
  have Z2541 := (m.sepC 49 (by decide))
  have Z2542 := (m.upC 49 0 [48, 51, 53] (by decide))
  have Z2544 := (m.upC 49 0 [48, 51, 33] (by decide))
  have Z2547 := (m.upC 49 0 [48, 53, 33] (by decide))
  have Z2548 := (m.upC 49 0 [48, 53, 17] (by decide))
  have Z2553 := (m.upC 49 0 [51, 53, 33] (by decide))
  have Z2554 := (m.upC 49 0 [51, 53, 17] (by decide))
  have Z2586 := (m.upC 49 1 [53, 33, 17] (by decide))
  have Z2588 := (m.lowC 49 1 [48, 51, 53, 57, 33] (by decide))
  have Z2589 := (m.lowC 49 1 [48, 51, 53, 57, 17] (by decide))
  have Z2590 := (m.lowC 49 1 [48, 51, 53, 33, 17] (by decide))
  have Z2591 := (m.lowC 49 1 [48, 51, 57, 33, 17] (by decide))
  have Z2592 := (m.lowC 49 1 [48, 53, 57, 33, 17] (by decide))
  have Z2593 := (m.lowC 49 1 [51, 53, 57, 33, 17] (by decide))
  have Z2594 := (m.sepC 50 (by decide))
  have Z2595 := (m.upC 50 0 [51, 48, 54] (by decide))
  have Z2597 := (m.upC 50 0 [51, 48, 34] (by decide))
  have Z2600 := (m.upC 50 0 [51, 54, 34] (by decide))
  have Z2620 := (m.lowC 50 0 [48, 54, 58, 34, 18] (by decide))
  have Z2637 := (m.upC 50 1 [54, 58, 34] (by decide))
  have Z2638 := (m.upC 50 1 [54, 58, 18] (by decide))
  have Z2639 := (m.upC 50 1 [54, 34, 18] (by decide))
  have Z2640 := (m.upC 50 1 [58, 34, 18] (by decide))
  have Z2643 := (m.lowC 50 1 [51, 48, 54, 34, 18] (by decide))
  have Z2647 := (m.sepC 51 (by decide))
  have Z2648 := (m.upC 51 0 [50, 49, 55] (by decide))
  have Z2649 := (m.upC 51 0 [50, 49, 59] (by decide))
  have Z2650 := (m.upC 51 0 [50, 49, 35] (by decide))
  have Z2652 := (m.upC 51 0 [50, 55, 59] (by decide))
  have Z2655 := (m.upC 51 0 [50, 59, 35] (by decide))
  have Z2656 := (m.upC 51 0 [50, 59, 19] (by decide))
  have Z2658 := (m.upC 51 0 [49, 55, 59] (by decide))
  have Z2661 := (m.upC 51 0 [49, 59, 35] (by decide))
  have Z2662 := (m.upC 51 0 [49, 59, 19] (by decide))
  have Z2664 := (m.upC 51 0 [55, 59, 35] (by decide))
  have Z2665 := (m.upC 51 0 [55, 59, 19] (by decide))
  have Z2667 := (m.upC 51 0 [59, 35, 19] (by decide))
  have Z2670 := (m.lowC 51 0 [50, 49, 55, 35, 19] (by decide))
  have Z2700 := (m.sepC 52 (by decide))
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
  have Z2764 := (m.upC 53 0 [55, 49, 61] (by decide))
  have Z2767 := (m.upC 53 0 [55, 61, 37] (by decide))
  have Z2768 := (m.upC 53 0 [55, 61, 21] (by decide))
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
  have Z2805 := (m.lowC 53 1 [55, 49, 61, 37, 21] (by decide))
  have Z2806 := (m.sepC 54 (by decide))
  have Z2811 := (m.upC 54 0 [55, 50, 62] (by decide))
  have Z2814 := (m.upC 54 0 [55, 62, 38] (by decide))
  have Z2815 := (m.upC 54 0 [55, 62, 22] (by decide))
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
  have Z2857 := (m.lowC 54 1 [55, 50, 62, 38, 22] (by decide))
  have Z2859 := (m.sepC 55 (by decide))
  have Z2860 := (m.upC 55 0 [54, 53, 51] (by decide))
  have Z2865 := (m.upC 55 0 [54, 51, 39] (by decide))
  have Z2883 := (m.lowC 55 0 [54, 53, 63, 39, 23] (by decide))
  have Z2887 := (m.upC 55 1 [54, 53, 63] (by decide))
  have Z2888 := (m.upC 55 1 [54, 53, 39] (by decide))
  have Z2889 := (m.upC 55 1 [54, 53, 23] (by decide))
  have Z2893 := (m.upC 55 1 [54, 63, 39] (by decide))
  have Z2899 := (m.upC 55 1 [53, 63, 39] (by decide))
  have Z2900 := (m.upC 55 1 [53, 63, 23] (by decide))
  have Z2901 := (m.upC 55 1 [53, 39, 23] (by decide))
  have Z2906 := (m.lowC 55 1 [54, 53, 51, 63, 39] (by decide))
  have Z2907 := (m.lowC 55 1 [54, 53, 51, 63, 23] (by decide))
  have Z2908 := (m.lowC 55 1 [54, 53, 51, 39, 23] (by decide))
  have Z2909 := (m.lowC 55 1 [54, 53, 63, 39, 23] (by decide))
  have Z2910 := (m.lowC 55 1 [54, 51, 63, 39, 23] (by decide))
  have Z2911 := (m.lowC 55 1 [53, 51, 63, 39, 23] (by decide))
  have Z2912 := (m.pinC 56 0 (by decide))
  have Z2913 := (m.pinC 56 1 (by decide))
  have Z2923 := (m.upC 56 0 [60, 48] (by decide))
  have Z2926 := (m.upC 56 0 [48, 40] (by decide))
  have Z2927 := (m.upC 56 0 [48, 24] (by decide))
  have Z2928 := (m.upC 56 0 [40, 24] (by decide))
  have Z2929 := (m.lowC 56 0 [57, 58, 60, 48, 40, 24] (by decide))
  have Z2936 := (m.upC 56 1 [58, 48] (by decide))
  have Z2937 := (m.upC 56 1 [58, 40] (by decide))
  have Z2938 := (m.upC 56 1 [58, 24] (by decide))
  have Z3036 := (m.upC 58 1 [56, 62, 50] (by decide))
  have Z3037 := (m.upC 58 1 [56, 62, 42] (by decide))
  have Z3038 := (m.upC 58 1 [56, 62, 26] (by decide))
  have Z3039 := (m.upC 58 1 [56, 50, 42] (by decide))
  have Z3040 := (m.upC 58 1 [56, 50, 26] (by decide))
  have Z3041 := (m.upC 58 1 [56, 42, 26] (by decide))
  have Z3050 := (m.lowC 58 1 [59, 62, 50, 42, 26] (by decide))
  have Z3052 := (m.sepC 59 (by decide))
  have Z3073 := (m.lowC 59 0 [58, 57, 63, 51, 43] (by decide))
  have Z3075 := (m.lowC 59 0 [58, 57, 63, 43, 27] (by decide))
  have Z3106 := (m.upC 60 0 [61, 62, 56] (by decide))
  have Z3111 := (m.upC 60 0 [61, 56, 44] (by decide))
  have Z3112 := (m.upC 60 0 [61, 56, 28] (by decide))
  have Z3117 := (m.upC 60 0 [62, 56, 44] (by decide))
  have Z3118 := (m.upC 60 0 [62, 56, 28] (by decide))
  have Z3124 := (m.upC 60 0 [56, 44, 28] (by decide))
  have Z3158 := (m.sepC 61 (by decide))
  have Z3179 := (m.lowC 61 0 [60, 63, 57, 53, 45] (by decide))
  have Z3180 := (m.lowC 61 0 [60, 63, 57, 53, 29] (by decide))
  have Z3181 := (m.lowC 61 0 [60, 63, 57, 45, 29] (by decide))
  have Z3184 := (m.lowC 61 0 [63, 57, 53, 45, 29] (by decide))
  have Z3198 := (m.upC 61 1 [63, 53, 45] (by decide))
  have Z3199 := (m.upC 61 1 [63, 53, 29] (by decide))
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
  have Z3242 := (m.upC 62 1 [63, 58, 54] (by decide))
  have Z3243 := (m.upC 62 1 [63, 58, 46] (by decide))
  have Z3244 := (m.upC 62 1 [63, 58, 30] (by decide))
  have Z3255 := (m.upC 62 1 [58, 54, 30] (by decide))
  have Z3256 := (m.upC 62 1 [58, 46, 30] (by decide))
  have Z3261 := (m.lowC 62 1 [63, 60, 54, 46, 30] (by decide))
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
  have Z3311 := (m.lowC 63 1 [62, 61, 59, 55, 47] (by decide))
  have Z3312 := (m.lowC 63 1 [62, 61, 59, 55, 31] (by decide))
  have Z3313 := (m.lowC 63 1 [62, 61, 59, 47, 31] (by decide))
  have Z3315 := (m.lowC 63 1 [62, 59, 55, 47, 31] (by decide))
  have Z3317 := (m.bitC 0 0 (by decide))
  have Z3318 := (m.conC 0 (by decide))
  have Z3319 := (m.bitC 0 1 (by decide))
  have Z3320 := (m.conC 1 (by decide))
  have Z3321 := (m.bitC 0 2 (by decide))
  have Z3323 := (m.bitC 0 3 (by decide))
  have Z3325 := (m.bitC 0 4 (by decide))
  have Z3327 := (m.bitC 0 5 (by decide))
  have Z3328 := (m.conC 5 (by decide))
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
  have Z3386 := (m.bitC 6 3 (by decide))
  have Z3388 := (m.bitC 6 4 (by decide))
  have Z3390 := (m.bitC 6 5 (by decide))
  have Z3412 := (m.bitC 9 0 (by decide))
  have Z3413 := (m.bitC 9 1 (by decide))
  have Z3415 := (m.bitC 9 2 (by decide))
  have Z3417 := (m.bitC 9 3 (by decide))
  have Z3422 := (m.bitC 10 0 (by decide))
  have Z3424 := (m.bitC 10 1 (by decide))
  have Z3427 := (m.bitC 10 3 (by decide))
  have Z3428 := (m.bitC 10 4 (by decide))
  have Z3441 := (m.bitC 12 0 (by decide))
  have Z3443 := (m.bitC 12 1 (by decide))
  have Z3445 := (m.bitC 12 2 (by decide))
  have Z3446 := (m.bitC 12 3 (by decide))
  have Z3469 := (m.bitC 15 0 (by decide))
  have Z3470 := (m.bitC 15 1 (by decide))
  have Z3472 := (m.bitC 15 3 (by decide))
  have Z3473 := (m.bitC 15 4 (by decide))
  have Z3489 := (m.bitC 17 1 (by decide))
  have Z3491 := (m.bitC 17 2 (by decide))
  have Z3495 := (m.bitC 17 4 (by decide))
  have Z3519 := (m.bitC 20 1 (by decide))
  have Z3521 := (m.bitC 20 2 (by decide))
  have Z3524 := (m.bitC 20 4 (by decide))
  have Z3563 := (m.bitC 25 0 (by decide))
  have Z3564 := (m.bitC 25 1 (by decide))
  have Z3566 := (m.bitC 25 2 (by decide))
  have Z3570 := (m.bitC 25 5 (by decide))
  have Z3579 := (m.bitC 26 5 (by decide))
  have Z3581 := (m.bitC 27 0 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3591 := (m.bitC 28 1 (by decide))
  have Z3593 := (m.bitC 28 2 (by decide))
  have Z3596 := (m.bitC 28 5 (by decide))
  have Z3602 := (m.bitC 29 3 (by decide))
  have Z3606 := (m.bitC 30 0 (by decide))
  have Z3610 := (m.bitC 30 3 (by decide))
  have Z3611 := (m.bitC 30 4 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3620 := (m.conC 11 (by decide))
  have Z3632 := (m.bitC 33 0 (by decide))
  have Z3633 := (m.bitC 33 1 (by decide))
  have Z3641 := (m.bitC 33 5 (by decide))
  have Z3642 := (m.bitC 34 0 (by decide))
  have Z3651 := (m.bitC 34 5 (by decide))
  have Z3652 := (m.bitC 35 0 (by decide))
  have Z3665 := (m.bitC 36 2 (by decide))
  have Z3689 := (m.bitC 39 0 (by decide))
  have Z3690 := (m.bitC 39 1 (by decide))
  have Z3696 := (m.bitC 39 5 (by decide))
  have Z3707 := (m.bitC 41 0 (by decide))
  have Z3708 := (m.bitC 41 1 (by decide))
  have Z3710 := (m.bitC 41 2 (by decide))
  have Z3713 := (m.bitC 41 4 (by decide))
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
  have Z3746 := (m.bitC 45 3 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3758 := (m.bitC 47 0 (by decide))
  have Z3759 := (m.bitC 47 1 (by decide))
  have Z3760 := (m.bitC 47 2 (by decide))
  have Z3762 := (m.bitC 47 4 (by decide))
  have Z3763 := (m.conC 10 (by decide))
  have Z3789 := (m.bitC 50 3 (by decide))
  have Z3793 := (m.bitC 51 0 (by decide))
  have Z3816 := (m.bitC 53 4 (by decide))
  have Z3817 := (m.bitC 53 5 (by decide))
  have Z3818 := (m.bitC 54 0 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3829 := (m.bitC 55 3 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3833 := (m.bitC 56 0 (by decide))
  have Z3835 := (m.bitC 56 1 (by decide))
  have Z3837 := (m.bitC 56 2 (by decide))
  have Z3840 := (m.bitC 56 4 (by decide))
  have Z3854 := (m.conC 2 (by decide))
  have Z3861 := (m.conC 8 (by decide))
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
  have Z3899 := (m.pairC 1 0 7 0 (by decide))
  have Z3900 := (m.pairC 1 0 7 1 (by decide))
  have Z3902 := (m.pairC 1 1 7 1 (by decide))
  have Z3903 := (m.pairC 1 0 11 0 (by decide))
  have Z3904 := (m.pairC 1 1 11 0 (by decide))
  have Z3905 := (m.pairC 1 0 19 0 (by decide))
  have Z3906 := (m.pairC 1 1 19 0 (by decide))
  have Z3907 := (m.pairC 1 0 25 0 (by decide))
  have Z3908 := (m.pairC 1 1 25 0 (by decide))
  have Z3910 := (m.pairC 1 1 26 0 (by decide))
  have Z3911 := (m.pairC 1 0 28 0 (by decide))
  have Z3912 := (m.pairC 1 1 28 0 (by decide))
  have Z3914 := (m.pairC 1 1 31 0 (by decide))
  have Z3916 := (m.pairC 1 1 35 0 (by decide))
  have Z3917 := (m.pairC 1 0 41 0 (by decide))
  have Z3918 := (m.pairC 1 1 41 0 (by decide))
  have Z3919 := (m.pairC 1 0 42 0 (by decide))
  have Z3920 := (m.pairC 1 1 42 0 (by decide))
  have Z3922 := (m.pairC 1 1 44 0 (by decide))
  have Z3924 := (m.pairC 1 1 47 0 (by decide))
  have Z3925 := (m.pairC 1 0 49 0 (by decide))
  have Z3926 := (m.pairC 1 1 49 0 (by decide))
  have Z3927 := (m.pairC 1 0 50 0 (by decide))
  have Z3928 := (m.pairC 1 1 50 0 (by decide))
  have Z3931 := (m.pairC 1 0 55 0 (by decide))
  have Z3932 := (m.pairC 1 1 55 0 (by decide))
  have Z3935 := (m.pairC 1 0 61 0 (by decide))
  have Z3936 := (m.pairC 1 1 61 0 (by decide))
  have Z3938 := (m.pairC 1 1 62 0 (by decide))
  have Z3939 := (m.pairC 2 0 7 0 (by decide))
  have Z3940 := (m.pairC 2 0 7 1 (by decide))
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
  have Z3953 := (m.pairC 2 0 31 0 (by decide))
  have Z3954 := (m.pairC 2 1 31 0 (by decide))
  have Z3955 := (m.pairC 2 0 35 0 (by decide))
  have Z3956 := (m.pairC 2 1 35 0 (by decide))
  have Z3957 := (m.pairC 2 0 41 0 (by decide))
  have Z3958 := (m.pairC 2 1 41 0 (by decide))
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
  have Z3971 := (m.pairC 2 0 55 0 (by decide))
  have Z3972 := (m.pairC 2 1 55 0 (by decide))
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
  have Z3989 := (m.pairC 7 0 31 0 (by decide))
  have Z3990 := (m.pairC 7 1 31 0 (by decide))
  have Z3991 := (m.pairC 7 0 35 0 (by decide))
  have Z3992 := (m.pairC 7 1 35 0 (by decide))
  have Z3993 := (m.pairC 7 0 41 0 (by decide))
  have Z3994 := (m.pairC 7 1 41 0 (by decide))
  have Z3995 := (m.pairC 7 0 42 0 (by decide))
  have Z3996 := (m.pairC 7 1 42 0 (by decide))
  have Z3998 := (m.pairC 7 1 44 0 (by decide))
  have Z3999 := (m.pairC 7 0 47 0 (by decide))
  have Z4000 := (m.pairC 7 1 47 0 (by decide))
  have Z4001 := (m.pairC 7 0 49 0 (by decide))
  have Z4002 := (m.pairC 7 1 49 0 (by decide))
  have Z4003 := (m.pairC 7 0 50 0 (by decide))
  have Z4004 := (m.pairC 7 1 50 0 (by decide))
  have Z4007 := (m.pairC 7 0 55 0 (by decide))
  have Z4008 := (m.pairC 7 1 55 0 (by decide))
  have Z4011 := (m.pairC 7 0 61 0 (by decide))
  have Z4012 := (m.pairC 7 1 61 0 (by decide))
  have Z4013 := (m.pairC 7 0 62 0 (by decide))
  have Z4014 := (m.pairC 7 1 62 0 (by decide))
  have Z4015 := (m.pairC 11 0 19 0 (by decide))
  have Z4016 := (m.pairC 11 0 25 0 (by decide))
  have Z4017 := (m.pairC 11 0 26 0 (by decide))
  have Z4018 := (m.pairC 11 0 28 0 (by decide))
  have Z4019 := (m.pairC 11 0 31 0 (by decide))
  have Z4020 := (m.pairC 11 0 35 0 (by decide))
  have Z4021 := (m.pairC 11 0 41 0 (by decide))
  have Z4022 := (m.pairC 11 0 42 0 (by decide))
  have Z4023 := (m.pairC 11 0 44 0 (by decide))
  have Z4024 := (m.pairC 11 0 47 0 (by decide))
  have Z4025 := (m.pairC 11 0 49 0 (by decide))
  have Z4026 := (m.pairC 11 0 50 0 (by decide))
  have Z4028 := (m.pairC 11 0 55 0 (by decide))
  have Z4030 := (m.pairC 11 0 61 0 (by decide))
  have Z4031 := (m.pairC 11 0 62 0 (by decide))
  have Z4032 := (m.pairC 19 0 25 0 (by decide))
  have Z4033 := (m.pairC 19 0 26 0 (by decide))
  have Z4034 := (m.pairC 19 0 28 0 (by decide))
  have Z4035 := (m.pairC 19 0 31 0 (by decide))
  have Z4036 := (m.pairC 19 0 35 0 (by decide))
  have Z4037 := (m.pairC 19 0 41 0 (by decide))
  have Z4038 := (m.pairC 19 0 42 0 (by decide))
  have Z4039 := (m.pairC 19 0 44 0 (by decide))
  have Z4040 := (m.pairC 19 0 47 0 (by decide))
  have Z4041 := (m.pairC 19 0 49 0 (by decide))
  have Z4042 := (m.pairC 19 0 50 0 (by decide))
  have Z4044 := (m.pairC 19 0 55 0 (by decide))
  have Z4046 := (m.pairC 19 0 61 0 (by decide))
  have Z4047 := (m.pairC 19 0 62 0 (by decide))
  have Z4048 := (m.pairC 25 0 26 0 (by decide))
  have Z4049 := (m.pairC 25 0 28 0 (by decide))
  have Z4050 := (m.pairC 25 0 31 0 (by decide))
  have Z4051 := (m.pairC 25 0 35 0 (by decide))
  have Z4052 := (m.pairC 25 0 41 0 (by decide))
  have Z4053 := (m.pairC 25 0 42 0 (by decide))
  have Z4054 := (m.pairC 25 0 44 0 (by decide))
  have Z4055 := (m.pairC 25 0 47 0 (by decide))
  have Z4056 := (m.pairC 25 0 49 0 (by decide))
  have Z4057 := (m.pairC 25 0 50 0 (by decide))
  have Z4059 := (m.pairC 25 0 55 0 (by decide))
  have Z4061 := (m.pairC 25 0 61 0 (by decide))
  have Z4062 := (m.pairC 25 0 62 0 (by decide))
  have Z4063 := (m.pairC 26 0 28 0 (by decide))
  have Z4064 := (m.pairC 26 0 31 0 (by decide))
  have Z4065 := (m.pairC 26 0 35 0 (by decide))
  have Z4066 := (m.pairC 26 0 41 0 (by decide))
  have Z4067 := (m.pairC 26 0 42 0 (by decide))
  have Z4068 := (m.pairC 26 0 44 0 (by decide))
  have Z4069 := (m.pairC 26 0 47 0 (by decide))
  have Z4070 := (m.pairC 26 0 49 0 (by decide))
  have Z4071 := (m.pairC 26 0 50 0 (by decide))
  have Z4073 := (m.pairC 26 0 55 0 (by decide))
  have Z4075 := (m.pairC 26 0 61 0 (by decide))
  have Z4076 := (m.pairC 26 0 62 0 (by decide))
  have Z4077 := (m.pairC 28 0 31 0 (by decide))
  have Z4078 := (m.pairC 28 0 35 0 (by decide))
  have Z4079 := (m.pairC 28 0 41 0 (by decide))
  have Z4080 := (m.pairC 28 0 42 0 (by decide))
  have Z4081 := (m.pairC 28 0 44 0 (by decide))
  have Z4082 := (m.pairC 28 0 47 0 (by decide))
  have Z4083 := (m.pairC 28 0 49 0 (by decide))
  have Z4084 := (m.pairC 28 0 50 0 (by decide))
  have Z4086 := (m.pairC 28 0 55 0 (by decide))
  have Z4088 := (m.pairC 28 0 61 0 (by decide))
  have Z4089 := (m.pairC 28 0 62 0 (by decide))
  have Z4090 := (m.pairC 31 0 35 0 (by decide))
  have Z4091 := (m.pairC 31 0 41 0 (by decide))
  have Z4092 := (m.pairC 31 0 42 0 (by decide))
  have Z4093 := (m.pairC 31 0 44 0 (by decide))
  have Z4094 := (m.pairC 31 0 47 0 (by decide))
  have Z4095 := (m.pairC 31 0 49 0 (by decide))
  have Z4096 := (m.pairC 31 0 50 0 (by decide))
  have Z4098 := (m.pairC 31 0 55 0 (by decide))
  have Z4100 := (m.pairC 31 0 61 0 (by decide))
  have Z4101 := (m.pairC 31 0 62 0 (by decide))
  have Z4102 := (m.pairC 35 0 41 0 (by decide))
  have Z4104 := (m.pairC 35 0 44 0 (by decide))
  have Z4105 := (m.pairC 35 0 47 0 (by decide))
  have Z4106 := (m.pairC 35 0 49 0 (by decide))
  have Z4107 := (m.pairC 35 0 50 0 (by decide))
  have Z4109 := (m.pairC 35 0 55 0 (by decide))
  have Z4111 := (m.pairC 35 0 61 0 (by decide))
  have Z4112 := (m.pairC 35 0 62 0 (by decide))
  have Z4113 := (m.pairC 41 0 42 0 (by decide))
  have Z4114 := (m.pairC 41 0 44 0 (by decide))
  have Z4115 := (m.pairC 41 0 47 0 (by decide))
  have Z4116 := (m.pairC 41 0 49 0 (by decide))
  have Z4117 := (m.pairC 41 0 50 0 (by decide))
  have Z4119 := (m.pairC 41 0 55 0 (by decide))
  have Z4121 := (m.pairC 41 0 61 0 (by decide))
  have Z4122 := (m.pairC 41 0 62 0 (by decide))
  have Z4123 := (m.pairC 42 0 44 0 (by decide))
  have Z4124 := (m.pairC 42 0 47 0 (by decide))
  have Z4125 := (m.pairC 42 0 49 0 (by decide))
  have Z4126 := (m.pairC 42 0 50 0 (by decide))
  have Z4128 := (m.pairC 42 0 55 0 (by decide))
  have Z4130 := (m.pairC 42 0 61 0 (by decide))
  have Z4131 := (m.pairC 42 0 62 0 (by decide))
  have Z4132 := (m.pairC 44 0 47 0 (by decide))
  have Z4133 := (m.pairC 44 0 49 0 (by decide))
  have Z4134 := (m.pairC 44 0 50 0 (by decide))
  have Z4136 := (m.pairC 44 0 55 0 (by decide))
  have Z4138 := (m.pairC 44 0 61 0 (by decide))
  have Z4139 := (m.pairC 44 0 62 0 (by decide))
  have Z4140 := (m.pairC 47 0 49 0 (by decide))
  have Z4141 := (m.pairC 47 0 50 0 (by decide))
  have Z4143 := (m.pairC 47 0 55 0 (by decide))
  have Z4145 := (m.pairC 47 0 61 0 (by decide))
  have Z4146 := (m.pairC 47 0 62 0 (by decide))
  have Z4147 := (m.pairC 49 0 50 0 (by decide))
  have Z4149 := (m.pairC 49 0 55 0 (by decide))
  have Z4151 := (m.pairC 49 0 61 0 (by decide))
  have Z4152 := (m.pairC 49 0 62 0 (by decide))
  have Z4154 := (m.pairC 50 0 55 0 (by decide))
  have Z4156 := (m.pairC 50 0 61 0 (by decide))
  have Z4157 := (m.pairC 50 0 62 0 (by decide))
  have Z4163 := (m.pairC 55 0 61 0 (by decide))
  have Z4164 := (m.pairC 55 0 62 0 (by decide))
  have Z4167 := (m.pairC 61 0 62 0 (by decide))
  intro h32 h44 h58 h59 h60 h64 h117 h122 h123 h125 h188
  have u32 := negOk (f:=f) (i:=32) (fun eq => h32 ((cell (p:=z) (x:=31) (s:=0) (by decide) (by decide)).mp eq))
  have u44 := negOk (f:=f) (i:=44) (fun eq => h44 ((cell (p:=z) (x:=43) (s:=0) (by decide) (by decide)).mp eq))
  have u58 := negOk (f:=f) (i:=58) (fun eq => h58 ((cell (p:=z) (x:=57) (s:=0) (by decide) (by decide)).mp eq))
  have u59 := negOk (f:=f) (i:=59) (fun eq => h59 ((cell (p:=z) (x:=58) (s:=0) (by decide) (by decide)).mp eq))
  have u60 := posOk (f:=f) (i:=60) ((cell (p:=z) (x:=59) (s:=0) (by decide) (by decide)).mpr h60)
  have u64 := negOk (f:=f) (i:=64) (fun eq => h64 ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mp eq))
  have u117 := posOk (f:=f) (i:=117) ((cell (p:=z) (x:=52) (s:=1) (by decide) (by decide)).mpr h117)
  have u122 := negOk (f:=f) (i:=122) (fun eq => h122 ((cell (p:=z) (x:=57) (s:=1) (by decide) (by decide)).mp eq))
  have u123 := posOk (f:=f) (i:=123) ((cell (p:=z) (x:=58) (s:=1) (by decide) (by decide)).mpr h123)
  have u125 := negOk (f:=f) (i:=125) (fun eq => h125 ((cell (p:=z) (x:=60) (s:=1) (by decide) (by decide)).mp eq))
  have u188 := negOk (f:=f) (i:=188) (fun eq => h188 ((endpointIff z 59 (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u6 := Z247
  have u70 := Z248
  have u7 := Z281
  have u71 := Z282
  have u53 := (R u117 Z2700 117)
  have u57 := Z2912
  have u121 := Z2913
  have u113 := (R u123 (R u121 Z2936 121) 123)
  have u105 := (R u123 (R u121 Z2937 121) 123)
  have u89 := (R u123 (R u121 Z2938 121) 123)
  have u124 := (R u60 Z3052 60)
  have u52 := (R (R (R u60 (R (R (R Z3073 u44 44) u58 58) u59 59) 60) u64 64) u188 188)
  have u28 := (R (R (R u60 (R (R (R Z3075 u44 44) u58 58) u59 59) 60) u64 64) u188 188)
  have u5 := Z3893
  have u69 := Z3894
  have u92 := (R u28 Z1375 28)
  have u116 := (R u52 Z2647 52)
  have good : Claims4 f s2437590 := ⟨⟨⟨⟨⟨⟨(R u1 Z9 1),Z3958,(R u1 Z9 1),(R u1 Z9 1)⟩,Z1057,(R u7 Z1978 7),(R u117 Z2834 117)⟩,⟨⟨(R u7 (R u6 Z317 6) 7),Z4033,(R u7 (R u6 Z317 6) 7),(R u7 (R u6 Z317 6) 7)⟩,(R Z1348 u59 59),Z2253,(R (R Z3233 u59 59) u64 64)⟩,⟨⟨(R Z579 u92 92),Z4109,(R Z579 u92 92),(R Z579 u92 92)⟩,Z1564,Z2390,Z3491⟩,⟨Z777,Z1773,(R (R Z2593 u116 116) u122 122),Z3854⟩⟩,⟨⟨⟨(R u6 (R u1 Z41 1) 6),Z3978,(R u6 (R u1 Z41 1) 6),(R u6 (R u1 Z41 1) 6)⟩,(R u70 Z1103 70),Z2038,(R u52 Z2865 52)⟩,⟨⟨(R u65 Z405 65),Z4051,(R u65 Z405 65),(R u65 Z405 65)⟩,Z1453,Z2299,Z3305⟩,⟨⟨(R Z627 u69 69),Z4130,(R Z627 u69 69),(R Z627 u69 69)⟩,Z1584,Z2419,Z3606⟩,⟨Z845,(R Z1821 u44 44),(R u60 (R u52 Z2656 52) 60),Z3886⟩⟩,⟨⟨⟨Z189,Z3994,Z189,Z189⟩,Z1158,(R u57 Z2076 57),(R u57 Z2926 57)⟩,⟨⟨Z463,Z4069,Z463,Z463⟩,(R Z1502 u32 32),Z2341,Z3333⟩,⟨⟨(R u70 Z676 70),Z4152,(R u70 Z676 70),(R u70 Z676 70)⟩,(R Z1639 u92 92),Z2462,Z3708⟩,⟨Z925,(R u117 Z1881 117),(R (R u117 (R Z2752 u113 113) 117) u125 125),Z3918⟩⟩,⟨⟨⟨(R u7 Z286 7),Z4015,(R u7 Z286 7),(R u7 Z286 7)⟩,(R u57 Z1234 57),(R (R Z2166 u105 105) u122 122),(R u57 Z3124 57)⟩,⟨⟨Z512,Z4089,Z512,Z512⟩,Z1526,Z2366,Z3413⟩,⟨(R u71 Z720 71),Z1722,(R u57 Z2497 57),Z3759⟩,⟨(R Z998 u92 92),(R u70 Z1938 70),Z2790,Z3942⟩⟩⟩,⟨⟨⟨⟨(R (R u1 Z18 1) u5 5),Z3962,(R (R u1 Z18 1) u5 5),(R (R u1 Z18 1) u5 5)⟩,(R u6 Z1069 6),(R u71 Z1994 71),Z2838⟩,⟨⟨(R u71 (R u70 Z344 70) 71),Z4037,(R u71 (R u70 Z344 70) 71),(R u71 (R u70 Z344 70) 71)⟩,(R u28 Z1378 28),Z2260,(R u123 Z3243 123)⟩,⟨⟨(R Z601 u5 5),Z4114,(R Z601 u5 5),(R Z601 u5 5)⟩,Z1569,Z2396,Z3524⟩,⟨Z786,Z1778,(R u52 Z2600 52),Z3873⟩⟩,⟨⟨⟨(R u70 (R u65 Z67 65) 70),Z3982,(R u70 (R u65 Z67 65) 70),(R u70 (R u65 Z67 65) 70)⟩,(R u7 Z1126 7),Z2045,Z2889⟩,⟨⟨Z437,Z4055,Z437,Z437⟩,(R (R Z1476 u89 89) u125 125),(R (R Z2323 u105 105) u125 125),(R Z3312 u124 124)⟩,⟨⟨(R u6 Z642 6),Z4134,(R u6 Z642 6),(R u6 Z642 6)⟩,Z1616,Z2424,Z3620⟩,⟨Z873,Z1832,(R u60 (R u52 Z2664 52) 60),Z3903⟩⟩,⟨⟨⟨(R u6 Z257 6),Z3999,(R u6 Z257 6),(R u6 Z257 6)⟩,Z1196,(R u57 Z2083 57),(R u123 (R u121 Z3036 121) 123)⟩,⟨⟨Z472,Z4075,Z472,Z472⟩,Z1511,Z2346,Z3372⟩,⟨⟨Z686,Z4163,Z686,Z686⟩,(R u1 Z1656 1),Z2471,Z3718⟩,⟨Z931,(R u117 Z1890 117),Z2768,Z3924⟩⟩,⟨⟨⟨(R u7 (R Z298 u5 5) 7),(R Z4019 u32 32),(R u7 (R Z298 u5 5) 7),(R u7 (R Z298 u5 5) 7)⟩,Z1275,Z2170,(R (R Z3181 u58 58) u64 64)⟩,⟨⟨Z527,(R Z4093 u32 32),Z527,Z527⟩,Z1531,Z2371,Z3424⟩,⟨(R u71 Z727 71),Z1730,(R u52 Z2542 52),Z3789⟩,⟨(R (R Z1003 u92 92) u116 116),(R u70 Z1946 70),Z2794,Z3946⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),Z3966,(R u65 Z25 65),(R u65 Z25 65)⟩,(R u70 Z1089 70),(R u71 Z2003 71),(R u117 Z2843 117)⟩,⟨⟨(R u1 Z373 1),Z4041,(R u1 Z373 1),(R u1 Z373 1)⟩,(R u60 (R u28 Z1390 28) 60),(R Z2270 u124 124),(R Z3261 u125 125)⟩,⟨⟨Z610,Z4119,Z610,Z610⟩,Z1573,Z2409,Z3570⟩,⟨Z791,Z1794,Z2639,Z3877⟩⟩,⟨⟨⟨(R u7 (R u1 Z100 1) 7),Z3986,(R u7 (R u1 Z100 1) 7),(R u7 (R u1 Z100 1) 7)⟩,(R u71 Z1144 71),Z2054,Z2901⟩,⟨⟨Z448,Z4061,Z448,Z448⟩,(R (R Z1480 u89 89) u125 125),(R (R Z2328 u105 105) u125 125),Z3318⟩,⟨⟨(R u6 Z651 6),Z4140,(R u6 Z651 6),(R u6 Z651 6)⟩,Z1627,Z2433,Z3642⟩,⟨Z882,Z1847,(R u117 Z2729 117),Z3907⟩⟩,⟨⟨⟨(R u70 Z271 70),Z4003,(R u70 Z271 70),(R u70 Z271 70)⟩,Z1204,(R (R Z2140 u44 44) u58 58),(R u123 (R u121 Z3040 121) 123)⟩,⟨⟨Z493,Z4079,Z493,Z493⟩,Z1516,Z2357,Z3378⟩,⟨(R u7 Z695 7),(R (R Z1687 u105 105) u113 113),Z2482,Z3724⟩,⟨Z939,(R u6 Z1912 6),(R u117 Z2781 117),Z3928⟩⟩,⟨⟨⟨(R u71 Z308 71),Z4023,(R u71 Z308 71),(R u71 Z308 71)⟩,(R (R (R Z1317 u89 89) u92 92) u122 122),(R (R Z2195 u44 44) u59 59),(R (R Z3205 u122 122) u125 125)⟩,⟨⟨Z560,(R Z4098 u32 32),Z560,Z560⟩,Z1549,Z2379,Z3443⟩,⟨Z735,Z1741,(R u52 Z2553 52),Z3818⟩,⟨(R u117 Z1034 117),(R u70 Z1951 70),Z2806,Z3950⟩⟩⟩,⟨⟨⟨⟨(R u65 Z32 65),Z3972,(R u65 Z32 65),(R u65 Z32 65)⟩,(R u70 Z1097 70),Z2025,(R u117 Z2847 117)⟩,⟨⟨(R u1 Z383 1),Z4047,(R u1 Z383 1),(R u1 Z383 1)⟩,Z1428,Z2276,Z3298⟩,⟨⟨Z618,Z4124,Z618,Z618⟩,Z1579,Z2413,Z3591⟩,⟨(R u65 Z821 65),Z1800,(R u60 (R u52 Z2649 52) 60),Z3881⟩⟩,⟨⟨⟨(R u71 (R u65 Z126 65) 71),(R Z3990 u32 32),(R u71 (R u65 Z126 65) 71),(R u71 (R u65 Z126 65) 71)⟩,(R u71 Z1152 71),(R u57 Z2067 57),Z2909⟩,⟨⟨Z454,Z4065,Z454,Z454⟩,Z1490,Z2335,Z3323⟩,⟨⟨(R u70 Z668 70),Z4146,(R u70 Z668 70),(R u70 Z668 70)⟩,(R Z1635 u92 92),(R (R Z2458 u44 44) u64 64),Z3689⟩,⟨Z892,(R Z1851 u116 116),(R (R u117 (R Z2747 u113 113) 117) u125 125),Z3912⟩⟩,⟨⟨⟨(R u70 Z278 70),Z4011,(R u70 Z278 70),(R u70 Z278 70)⟩,Z1213,Z2156,(R u57 Z3111 57)⟩,⟨⟨Z504,Z4083,Z504,Z504⟩,Z1520,Z2361,Z3386⟩,⟨(R u7 Z703 7),Z1710,Z2486,Z3739⟩,⟨Z951,(R u6 Z1923 6),(R u117 Z2785 117),Z3936⟩⟩,⟨⟨⟨(R u71 Z312 71),Z4028,(R u71 Z312 71),(R u71 Z312 71)⟩,(R (R Z1321 u92 92) u122 122),(R u123 Z2216 123),(R Z3210 u122 122)⟩,⟨⟨Z575,Z4104,Z575,Z575⟩,(R Z1555 u32 32),Z2383,Z3470⟩,⟨Z768,Z1746,(R (R (R Z2589 u113 113) u116 116) u122 122),Z3833⟩,⟨(R u117 Z1043 117),(R u7 Z1967 7),Z2823,(R Z3954 u32 32)⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z10 1),Z3959,(R u1 Z10 1),(R u1 Z10 1)⟩,(R u6 Z1060 6),(R u71 Z1988 71),(R u117 Z2835 117)⟩,⟨⟨(R u7 (R u6 Z319 6) 7),Z4034,(R u7 (R u6 Z319 6) 7),(R u7 (R u6 Z319 6) 7)⟩,Z1365,Z2254,(R (R Z3234 u59 59) u64 64)⟩,⟨⟨Z580,Z4111,Z580,Z580⟩,Z1565,Z2392,Z3495⟩,⟨Z778,Z1774,Z2594,Z3861⟩⟩,⟨⟨⟨(R u6 (R u1 Z42 1) 6),Z3979,(R u6 (R u1 Z42 1) 6),(R u6 (R u1 Z42 1) 6)⟩,Z1105,Z2040,(R Z2883 u64 64)⟩,⟨⟨(R (R Z417 u89 89) u105 105),Z4052,(R (R Z417 u89 89) u105 105),(R (R Z417 u89 89) u105 105)⟩,Z1456,Z2304,Z3306⟩,⟨⟨(R Z628 u69 69),Z4131,(R Z628 u69 69),(R Z628 u69 69)⟩,Z1585,Z2420,Z3610⟩,⟨Z854,Z1826,(R u60 (R u52 Z2658 52) 60),Z3899⟩⟩,⟨⟨⟨Z190,Z3995,Z190,Z190⟩,Z1191,(R u57 Z2078 57),(R u57 Z2927 57)⟩,⟨⟨Z466,Z4070,Z466,Z466⟩,Z1508,Z2342,Z3337⟩,⟨⟨(R u70 Z677 70),Z4154,(R u70 Z677 70),(R u70 Z677 70)⟩,(R u1 Z1644 1),Z2467,Z3710⟩,⟨Z926,Z1883,Z2753,Z3919⟩⟩,⟨⟨⟨(R u7 Z287 7),Z4016,(R u7 Z287 7),(R u7 Z287 7)⟩,Z1269,(R (R Z2167 u105 105) u122 122),Z3158⟩,⟨⟨Z522,(R Z4090 u32 32),Z522,Z522⟩,Z1528,Z2367,Z3415⟩,⟨(R u71 Z721 71),Z1724,(R u57 Z2502 57),Z3760⟩,⟨(R (R Z999 u92 92) u116 116),(R u70 Z1940 70),Z2791,Z3943⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),Z3963,(R u65 Z21 65),(R u65 Z21 65)⟩,(R u6 Z1076 6),(R u71 Z1999 71),Z2839⟩,⟨⟨(R u71 (R u70 Z345 70) 71),Z4038,(R u71 (R u70 Z345 70) 71),(R u71 (R u70 Z345 70) 71)⟩,(R u60 (R u28 Z1379 28) 60),Z2262,(R u123 Z3244 123)⟩,⟨⟨(R Z602 u5 5),Z4115,(R Z602 u5 5),(R Z602 u5 5)⟩,Z1570,Z2398,Z3563⟩,⟨Z787,Z1780,(R Z2620 u59 59),Z3874⟩⟩,⟨⟨⟨(R u70 (R u65 Z68 65) 70),Z3983,(R u70 (R u65 Z68 65) 70),(R u70 (R u65 Z68 65) 70)⟩,(R u7 Z1130 7),Z2048,Z2893⟩,⟨⟨Z440,Z4056,Z440,Z440⟩,(R (R Z1477 u89 89) u125 125),(R (R Z2325 u105 105) u125 125),(R Z3313 u124 124)⟩,⟨⟨(R u6 Z644 6),Z4136,(R u6 Z644 6),(R u6 Z644 6)⟩,Z1617,Z2429,Z3632⟩,⟨Z875,Z1834,(R u60 (R u52 Z2665 52) 60),Z3904⟩⟩,⟨⟨⟨(R u6 Z261 6),Z4000,(R u6 Z261 6),(R u6 Z261 6)⟩,Z1198,Z2117,(R u123 (R u121 Z3037 121) 123)⟩,⟨⟨Z474,Z4076,Z474,Z474⟩,Z1512,Z2348,Z3373⟩,⟨⟨(R u7 Z688 7),Z4164,(R u7 Z688 7),(R u7 Z688 7)⟩,(R u65 Z1670 65),Z2473,Z3719⟩,⟨Z933,(R u117 Z1892 117),Z2771,Z3925⟩⟩,⟨⟨⟨(R u71 Z301 71),Z4020,(R u71 Z301 71),(R u71 Z301 71)⟩,(R u28 Z1281 28),(R (R Z2191 u44 44) u59 59),(R (R Z3184 u58 58) u64 64)⟩,⟨⟨(R u28 Z530 28),(R Z4094 u32 32),(R u28 Z530 28),(R u28 Z530 28)⟩,Z1532,Z2372,Z3427⟩,⟨(R u71 Z729 71),Z1731,(R u52 Z2544 52),Z3793⟩,⟨Z1004,(R u70 Z1947 70),Z2796,Z3947⟩⟩⟩,⟨⟨⟨⟨(R u65 Z26 65),Z3967,(R u65 Z26 65),(R u65 Z26 65)⟩,(R u70 Z1091 70),(R u71 Z2004 71),(R u117 Z2844 117)⟩,⟨⟨(R u1 Z376 1),Z4042,(R u1 Z376 1),(R u1 Z376 1)⟩,(R u60 (R u28 Z1391 28) 60),(R Z2272 u124 124),Z3292⟩,⟨⟨Z612,Z4121,Z612,Z612⟩,Z1575,Z2410,Z3579⟩,⟨(R u1 Z798 1),Z1797,(R u123 Z2640 123),Z3878⟩⟩,⟨⟨⟨(R u7 (R u1 Z101 1) 7),Z3987,(R u7 (R u1 Z101 1) 7),(R u7 (R u1 Z101 1) 7)⟩,(R u71 Z1146 71),Z2059,(R Z2906 u116 116)⟩,⟨⟨Z450,Z4062,Z450,Z450⟩,Z1481,Z2329,Z3319⟩,⟨⟨(R u70 Z661 70),Z4141,(R u70 Z661 70),(R u70 Z661 70)⟩,Z1628,Z2434,Z3651⟩,⟨Z884,(R Z1848 u116 116),(R u117 Z2730 117),Z3908⟩⟩,⟨⟨⟨(R u70 Z272 70),Z4004,(R u70 Z272 70),(R u70 Z272 70)⟩,Z1207,(R (R Z2141 u44 44) u58 58),(R u123 (R u121 Z3041 121) 123)⟩,⟨⟨Z495,Z4080,Z495,Z495⟩,Z1517,Z2358,Z3380⟩,⟨(R u7 Z697 7),Z1693,Z2483,Z3733⟩,⟨Z947,(R u6 Z1915 6),(R u117 Z2782 117),Z3931⟩⟩,⟨⟨⟨(R u71 Z309 71),Z4024,(R u71 Z309 71),(R u71 Z309 71)⟩,(R (R (R Z1318 u89 89) u92 92) u122 122),(R Z2196 u59 59),(R (R Z3206 u122 122) u125 125)⟩,⟨⟨Z566,(R Z4100 u32 32),Z566,Z566⟩,Z1550,Z2380,Z3445⟩,⟨Z739,Z1742,(R u52 Z2554 52),Z3823⟩,⟨Z1035,Z1952,Z2811,Z3951⟩⟩⟩,⟨⟨⟨⟨(R u65 Z33 65),Z3975,(R u65 Z33 65),(R u65 Z33 65)⟩,(R u70 Z1099 70),Z2028,Z2857⟩,⟨⟨(R u1 Z386 1),Z4048,(R u1 Z386 1),(R u1 Z386 1)⟩,Z1434,Z2280,Z3299⟩,⟨⟨Z619,Z4125,Z619,Z619⟩,Z1581,Z2415,Z3593⟩,⟨(R u65 Z824 65),(R u52 Z1802 52),(R u52 Z2650 52),Z3882⟩⟩,⟨⟨⟨(R u71 (R u65 Z127 65) 71),Z3991,(R u71 (R u65 Z127 65) 71),(R u71 (R u65 Z127 65) 71)⟩,(R u71 Z1153 71),(R u57 Z2070 57),(R Z2910 u116 116)⟩,⟨⟨Z457,Z4066,Z457,Z457⟩,Z1491,Z2337,Z3325⟩,⟨⟨(R u70 Z670 70),Z4147,(R u70 Z670 70),(R u70 Z670 70)⟩,(R Z1636 u92 92),(R Z2459 u64 64),Z3690⟩,⟨Z894,Z1852,(R (R u117 (R Z2748 u113 113) 117) u125 125),(R Z3914 u32 32)⟩⟩,⟨⟨⟨(R u70 Z279 70),Z4012,(R u70 Z279 70),(R u70 Z279 70)⟩,(R u57 Z1223 57),Z2158,(R u57 Z3112 57)⟩,⟨⟨Z506,Z4084,Z506,Z506⟩,Z1522,Z2362,Z3388⟩,⟨(R u7 Z706 7),Z1716,Z2487,Z3746⟩,⟨Z978,(R u6 Z1924 6),(R u117 Z2786 117),Z3938⟩⟩,⟨⟨⟨(R u71 Z313 71),Z4030,(R u71 Z313 71),(R u71 Z313 71)⟩,Z1322,(R Z2218 u105 105),Z3211⟩,⟨⟨(R Z576 u92 92),Z4105,(R Z576 u92 92),(R Z576 u92 92)⟩,Z1561,Z2385,Z3472⟩,⟨Z771,Z1754,(R (R Z2590 u113 113) u116 116),Z3835⟩,⟨(R u117 Z1045 117),(R u7 Z1968 7),Z2824,Z3955⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z15 1),Z3960,(R u1 Z15 1),(R u1 Z15 1)⟩,(R u6 Z1063 6),(R u71 Z1991 71),(R u117 Z2836 117)⟩,⟨⟨(R u71 (R u70 Z342 70) 71),(R Z4035 u32 32),(R u71 (R u70 Z342 70) 71),(R u71 (R u70 Z342 70) 71)⟩,(R u123 Z1368 123),Z2256,(R (R Z3236 u59 59) u64 64)⟩,⟨⟨Z590,Z4112,Z590,Z590⟩,Z1566,Z2394,Z3519⟩,⟨Z781,Z1775,(R u52 Z2595 52),Z3866⟩⟩,⟨⟨⟨(R u70 (R u65 Z62 65) 70),Z3980,(R u70 (R u65 Z62 65) 70),(R u70 (R u65 Z62 65) 70)⟩,Z1110,Z2042,Z2887⟩,⟨⟨Z421,Z4053,Z421,Z421⟩,Z1462,Z2306,Z3310⟩,⟨⟨Z633,Z4132,Z633,Z633⟩,Z1586,Z2421,Z3611⟩,⟨Z868,Z1827,(R u60 (R u52 Z2661 52) 60),Z3900⟩⟩,⟨⟨⟨(R u6 Z255 6),Z3996,(R u6 Z255 6),(R u6 Z255 6)⟩,Z1193,(R u57 Z2080 57),(R u57 Z2928 57)⟩,⟨⟨Z468,Z4071,Z468,Z468⟩,Z1509,Z2343,Z3339⟩,⟨⟨(R u70 Z679 70),Z4156,(R u70 Z679 70),(R u70 Z679 70)⟩,(R u1 Z1650 1),Z2468,Z3713⟩,⟨Z928,(R u117 Z1884 117),Z2764,Z3920⟩⟩,⟨⟨⟨(R u7 Z292 7),Z4017,(R u7 Z292 7),(R u7 Z292 7)⟩,(R u28 Z1270 28),(R (R Z2168 u105 105) u122 122),(R (R Z3179 u58 58) u64 64)⟩,⟨⟨Z525,(R Z4091 u32 32),Z525,Z525⟩,Z1529,Z2368,Z3417⟩,⟨(R u71 Z723 71),Z1725,(R u57 Z2503 57),Z3762⟩,⟨(R (R Z1001 u92 92) u116 116),(R u70 Z1941 70),Z2792,Z3944⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),Z3964,(R u65 Z22 65),(R u65 Z22 65)⟩,(R u6 Z1077 6),(R u71 Z2000 71),Z2840⟩,⟨⟨Z368,Z4039,Z368,Z368⟩,(R u60 (R u28 Z1384 28) 60),Z2264,(R u123 Z3255 123)⟩,⟨⟨Z607,Z4116,Z607,Z607⟩,Z1571,Z2399,Z3564⟩,⟨Z789,Z1784,(R u123 Z2637 123),Z3875⟩⟩,⟨⟨⟨(R u7 (R u1 Z89 1) 7),Z3984,(R u7 (R u1 Z89 1) 7),(R u7 (R u1 Z89 1) 7)⟩,(R u71 Z1139 71),Z2049,Z2899⟩,⟨⟨Z442,Z4057,Z442,Z442⟩,(R Z1478 u125 125),(R Z2326 u125 125),(R Z3315 u124 124)⟩,⟨⟨(R u6 Z647 6),Z4138,(R u6 Z647 6),(R u6 Z647 6)⟩,Z1622,Z2430,Z3633⟩,⟨Z876,Z1836,(R u60 (R u52 Z2667 52) 60),Z3905⟩⟩,⟨⟨⟨(R u6 Z262 6),Z4001,(R u6 Z262 6),(R u6 Z262 6)⟩,Z1200,Z2124,(R u123 (R u121 Z3038 121) 123)⟩,⟨⟨Z484,(R Z4077 u32 32),Z484,Z484⟩,Z1513,Z2351,Z3375⟩,⟨⟨(R u7 Z691 7),Z4167,(R u7 Z691 7),(R u7 Z691 7)⟩,(R u65 Z1673 65),Z2480,Z3721⟩,⟨Z935,(R u117 Z1895 117),(R Z2776 u53 53),Z3926⟩⟩,⟨⟨⟨(R u71 Z302 71),Z4021,(R u71 Z302 71),(R u71 Z302 71)⟩,(R Z1294 u58 58),(R (R Z2193 u44 44) u59 59),Z3198⟩,⟨⟨Z554,(R Z4095 u32 32),Z554,Z554⟩,Z1534,Z2374,Z3428⟩,⟨(R u71 Z730 71),Z1733,Z2547,Z3816⟩,⟨(R (R Z1027 u5 5) u53 53),(R u70 Z1949 70),Z2797,Z3948⟩⟩⟩,⟨⟨⟨⟨(R u65 Z27 65),Z3968,(R u65 Z27 65),(R u65 Z27 65)⟩,(R u70 Z1093 70),Z2005,(R u117 Z2845 117)⟩,⟨⟨(R u1 Z377 1),Z4044,(R u1 Z377 1),(R u1 Z377 1)⟩,(R u60 (R u28 Z1395 28) 60),(R Z2273 u124 124),Z3293⟩,⟨⟨Z613,Z4122,Z613,Z613⟩,Z1576,Z2411,Z3581⟩,⟨(R u1 Z802 1),Z1798,(R (R Z2643 u113 113) u116 116),Z3879⟩⟩,⟨⟨⟨(R u71 (R u65 Z115 65) 71),Z3988,(R u71 (R u65 Z115 65) 71),(R u71 (R u65 Z115 65) 71)⟩,(R u71 Z1148 71),Z2060,(R Z2907 u116 116)⟩,⟨⟨Z451,Z4063,Z451,Z451⟩,Z1487,Z2330,Z3320⟩,⟨⟨(R u70 Z664 70),Z4143,(R u70 Z664 70),(R u70 Z664 70)⟩,Z1629,Z2435,Z3652⟩,⟨Z886,(R Z1849 u116 116),(R u117 Z2736 117),Z3910⟩⟩,⟨⟨⟨(R u70 Z273 70),Z4007,(R u70 Z273 70),(R u70 Z273 70)⟩,Z1210,(R (R Z2143 u44 44) u58 58),(R (R u123 Z3050 123) u124 124)⟩,⟨⟨Z501,Z4081,Z501,Z501⟩,Z1518,Z2359,Z3382⟩,⟨(R u7 Z700 7),Z1701,Z2484,Z3735⟩,⟨Z949,(R u6 Z1918 6),(R u117 Z2783 117),Z3932⟩⟩,⟨⟨⟨(R u71 Z310 71),Z4025,(R u71 Z310 71),(R u71 Z310 71)⟩,(R (R (R Z1319 u89 89) u92 92) u122 122),(R u123 Z2202 123),(R (R Z3207 u122 122) u125 125)⟩,⟨⟨Z568,(R Z4101 u32 32),Z568,Z568⟩,Z1552,Z2381,Z3446⟩,⟨(R Z760 u32 32),Z1744,Z2586,Z3829⟩,⟨(R u117 Z1037 117),Z1958,Z2814,Z3952⟩⟩⟩,⟨⟨⟨⟨(R (R u65 Z34 65) u69 69),Z3976,(R (R u65 Z34 65) u69 69),(R (R u65 Z34 65) u69 69)⟩,(R u70 Z1100 70),Z2033,Z2859⟩,⟨⟨(R u65 Z396 65),Z4049,(R u65 Z396 65),(R u65 Z396 65)⟩,Z1450,Z2283,Z3300⟩,⟨⟨Z622,Z4126,Z622,Z622⟩,Z1582,Z2416,Z3596⟩,⟨(R u65 Z830 65),(R u52 Z1805 52),(R u60 (R u52 Z2652 52) 60),Z3883⟩⟩,⟨⟨⟨Z187,Z3992,Z187,Z187⟩,(R u71 Z1155 71),(R u57 Z2072 57),(R Z2911 u116 116)⟩,⟨⟨Z459,Z4067,Z459,Z459⟩,Z1499,Z2339,Z3327⟩,⟨⟨(R u70 Z673 70),Z4149,(R u70 Z673 70),(R u70 Z673 70)⟩,Z1637,(R (R Z2460 u44 44) u64 64),Z3696⟩,⟨Z896,(R (R Z1875 u5 5) u53 53),(R (R u117 Z2750 117) u125 125),Z3916⟩⟩,⟨⟨⟨(R u70 (R Z280 u69 69) 70),Z4013,(R u70 (R Z280 u69 69) 70),(R u70 (R Z280 u69 69) 70)⟩,(R u57 Z1225 57),Z2161,(R u57 Z3117 57)⟩,⟨⟨Z507,Z4086,Z507,Z507⟩,Z1523,Z2363,Z3390⟩,⟨(R u71 Z714 71),Z1720,(R u57 Z2490 57),Z3756⟩,⟨Z980,(R u6 Z1925 6),(R u117 Z2787 117),Z3939⟩⟩,⟨⟨⟨(R u71 (R Z314 u69 69) 71),Z4031,(R u71 (R Z314 u69 69) 71),(R u71 (R Z314 u69 69) 71)⟩,(R u28 Z1328 28),Z2250,Z3231⟩,⟨⟨(R Z577 u92 92),Z4106,(R Z577 u92 92),(R Z577 u92 92)⟩,Z1562,Z2387,Z3473⟩,⟨Z772,Z1763,(R (R (R Z2591 u113 113) u116 116) u122 122),Z3837⟩,⟨(R u117 Z1048 117),(R u7 Z1971 7),(R Z2829 u53 53),Z3956⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z16 1),Z3961,(R u1 Z16 1),(R u1 Z16 1)⟩,(R u6 Z1067 6),(R u71 Z1993 71),Z2837⟩,⟨⟨(R u71 (R u70 Z343 70) 71),Z4036,(R u71 (R u70 Z343 70) 71),(R u71 (R u70 Z343 70) 71)⟩,(R (R Z1369 u89 89) u92 92),Z2258,(R u123 Z3242 123)⟩,⟨⟨Z599,Z4113,Z599,Z599⟩,Z1567,Z2395,Z3521⟩,⟨Z784,Z1777,(R u52 Z2597 52),Z3868⟩⟩,⟨⟨⟨(R u70 (R u65 Z66 65) 70),Z3981,(R u70 (R u65 Z66 65) 70),(R u70 (R u65 Z66 65) 70)⟩,(R u7 Z1124 7),Z2043,Z2888⟩,⟨⟨Z431,Z4054,Z431,Z431⟩,Z1468,Z2311,(R Z3311 u124 124)⟩,⟨⟨(R u6 Z635 6),Z4133,(R u6 Z635 6),(R u6 Z635 6)⟩,Z1615,Z2422,Z3613⟩,⟨Z872,Z1830,(R u60 (R u52 Z2662 52) 60),Z3902⟩⟩,⟨⟨⟨(R u6 Z256 6),Z3998,(R u6 Z256 6),(R u6 Z256 6)⟩,Z1194,(R u57 Z2081 57),(R (R (R u57 Z2929 57) u58 58) u59 59)⟩,⟨⟨Z469,Z4073,Z469,Z469⟩,Z1510,Z2345,Z3341⟩,⟨⟨Z682,Z4157,Z682,Z682⟩,(R u1 Z1653 1),Z2470,Z3716⟩,⟨Z929,(R u117 Z1886 117),Z2767,Z3922⟩⟩,⟨⟨⟨(R u7 Z295 7),Z4018,(R u7 Z295 7),(R u7 Z295 7)⟩,(R u28 Z1272 28),(R Z2169 u122 122),(R (R Z3180 u58 58) u64 64)⟩,⟨⟨Z526,(R Z4092 u32 32),Z526,Z526⟩,Z1530,Z2369,Z3422⟩,⟨(R u71 Z726 71),Z1727,Z2541,Z3763⟩,⟨(R (R Z1002 u92 92) u116 116),(R u70 Z1944 70),Z2793,Z3945⟩⟩⟩,⟨⟨⟨⟨(R u65 Z23 65),Z3965,(R u65 Z23 65),(R u65 Z23 65)⟩,(R u70 Z1086 70),(R u71 Z2002 71),Z2841⟩,⟨⟨(R u1 Z370 1),Z4040,(R u1 Z370 1),(R u1 Z370 1)⟩,(R u60 (R u28 Z1385 28) 60),Z2267,(R u123 Z3256 123)⟩,⟨⟨Z609,Z4117,Z609,Z609⟩,Z1572,Z2401,Z3566⟩,⟨Z790,Z1786,(R u123 Z2638 123),Z3876⟩⟩,⟨⟨⟨(R u7 (R u1 Z99 1) 7),Z3985,(R u7 (R u1 Z99 1) 7),(R u7 (R u1 Z99 1) 7)⟩,(R u71 Z1142 71),Z2051,Z2900⟩,⟨⟨Z443,Z4059,Z443,Z443⟩,(R (R Z1479 u89 89) u125 125),(R (R Z2327 u105 105) u125 125),Z3317⟩,⟨⟨(R u6 Z650 6),Z4139,(R u6 Z650 6),(R u6 Z650 6)⟩,Z1623,Z2431,Z3641⟩,⟨Z880,(R Z1846 u116 116),(R u52 Z2670 52),Z3906⟩⟩,⟨⟨⟨(R u6 (R Z264 u5 5) 6),Z4002,(R u6 (R Z264 u5 5) 6),(R u6 (R Z264 u5 5) 6)⟩,Z1202,(R (R Z2138 u44 44) u58 58),(R u123 (R u121 Z3039 121) 123)⟩,⟨⟨Z490,Z4078,Z490,Z490⟩,Z1514,Z2356,Z3376⟩,⟨(R u7 Z694 7),(R u65 Z1679 65),Z2481,Z3722⟩,⟨Z937,(R Z1900 u69 69),(R u117 Z2780 117),Z3927⟩⟩,⟨⟨⟨(R u71 Z303 71),Z4022,(R u71 Z303 71),(R u71 Z303 71)⟩,Z1312,(R (R Z2194 u44 44) u59 59),Z3199⟩,⟨⟨Z557,(R Z4096 u32 32),Z557,Z557⟩,Z1547,Z2377,Z3441⟩,⟨(R u71 Z732 71),Z1736,Z2548,Z3817⟩,⟨Z1032,(R u70 Z1950 70),Z2805,Z3949⟩⟩⟩,⟨⟨⟨⟨(R u65 Z31 65),Z3971,(R u65 Z31 65),(R u65 Z31 65)⟩,(R u70 Z1095 70),Z2011,(R u117 Z2846 117)⟩,⟨⟨(R u1 Z379 1),Z4046,(R u1 Z379 1),(R u1 Z379 1)⟩,(R (R u28 Z1396 28) u32 32),(R Z2274 u124 124),Z3294⟩,⟨⟨Z616,Z4123,Z616,Z616⟩,Z1578,Z2412,Z3589⟩,⟨(R u1 Z811 1),Z1799,(R u52 Z2648 52),Z3880⟩⟩,⟨⟨⟨(R u71 (R u65 Z125 65) 71),(R Z3989 u32 32),(R u71 (R u65 Z125 65) 71),(R u71 (R u65 Z125 65) 71)⟩,(R u71 Z1150 71),Z2061,(R Z2908 u116 116)⟩,⟨⟨Z453,(R Z4064 u32 32),Z453,Z453⟩,Z1488,Z2332,Z3321⟩,⟨⟨(R u70 Z667 70),Z4145,(R u70 Z667 70),(R u70 Z667 70)⟩,(R Z1634 u92 92),(R (R Z2456 u44 44) u64 64),Z3665⟩,⟨Z889,(R Z1850 u116 116),(R u117 Z2742 117),Z3911⟩⟩,⟨⟨⟨(R u70 Z277 70),Z4008,(R u70 Z277 70),(R u70 Z277 70)⟩,Z1212,Z2154,(R u57 Z3106 57)⟩,⟨⟨Z503,Z4082,Z503,Z503⟩,Z1519,Z2360,Z3384⟩,⟨(R u7 Z701 7),Z1707,Z2485,Z3737⟩,⟨Z950,(R u6 Z1921 6),(R u117 Z2784 117),Z3935⟩⟩,⟨⟨⟨(R u71 Z311 71),Z4026,(R u71 Z311 71),(R u71 Z311 71)⟩,(R (R Z1320 u89 89) u122 122),(R u123 Z2206 123),(R (R Z3209 u122 122) u125 125)⟩,⟨⟨(R Z574 u92 92),Z4102,(R Z574 u92 92),(R Z574 u92 92)⟩,Z1553,Z2382,Z3469⟩,⟨Z766,Z1745,(R (R (R Z2588 u113 113) u116 116) u122 122),Z3830⟩,⟨(R u117 Z1039 117),(R u7 Z1965 7),Z2815,(R Z3953 u32 32)⟩⟩⟩,⟨⟨⟨⟨(R u6 (R u1 Z40 1) 6),Z3977,(R u6 (R u1 Z40 1) 6),(R u6 (R u1 Z40 1) 6)⟩,(R u70 Z1102 70),Z2034,(R u52 Z2860 52)⟩,⟨⟨(R u65 Z399 65),(R Z4050 u32 32),(R u65 Z399 65),(R u65 Z399 65)⟩,Z1451,Z2297,Z3304⟩,⟨⟨Z625,Z4128,Z625,Z625⟩,Z1583,Z2418,Z3602⟩,⟨(R (R Z840 u89 89) u113 113),(R u52 Z1811 52),(R u60 (R u52 Z2655 52) 60),Z3885⟩⟩,⟨⟨⟨Z188,Z3993,Z188,Z188⟩,(R u71 Z1156 71),(R u57 Z2074 57),(R u57 Z2923 57)⟩,⟨⟨Z460,Z4068,Z460,Z460⟩,Z1500,Z2340,Z3328⟩,⟨⟨(R u70 Z674 70),Z4151,(R u70 Z674 70),(R u70 Z674 70)⟩,(R Z1638 u92 92),(R (R Z2461 u44 44) u64 64),Z3707⟩,⟨Z898,Z1879,(R (R u117 (R Z2751 u113 113) 117) u125 125),Z3917⟩⟩,⟨⟨⟨(R u7 Z285 7),Z4014,(R u7 Z285 7),(R u7 Z285 7)⟩,(R u57 Z1229 57),(R (R Z2164 u105 105) u122 122),(R u57 Z3118 57)⟩,⟨⟨Z510,Z4088,Z510,Z510⟩,Z1525,Z2365,Z3412⟩,⟨(R u71 Z717 71),Z1721,(R u57 Z2496 57),Z3758⟩,⟨Z989,(R u70 Z1935 70),(R u117 Z2788 117),Z3940⟩⟩,⟨⟨⟨Z315,Z4032,Z315,Z315⟩,Z1334,Z2251,(R (R Z3232 u59 59) u64 64)⟩,⟨⟨(R Z578 u92 92),Z4107,(R Z578 u92 92),(R Z578 u92 92)⟩,Z1563,Z2388,Z3489⟩,⟨Z775,Z1769,(R (R Z2592 u113 113) u122 122),Z3840⟩,⟨(R Z1051 u69 69),(R u7 Z1977 7),(R u117 Z2833 117),Z3957⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p2437590 ok2437590)
