import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H3_R1_H4_R1_H2_R1_H1_R1_H2_R1_H1_R1_H1_R1_H3_R1_H2_R1_H1_R1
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
private def s2314365 : Store4 := (node (node (node (node (node (node (lf 155653) (lf 3162463) (lf 155653) (lf 155653)) (lf 16644513974) (lf 9076798002144061571270) (lf 13577312605488510992432)) (node (node (lf 5704425491) (lf 16643981317) (lf 5704425491) (lf 5704425491)) (lf 860289795624386718) (lf 999919527894007962) (lf 9445854496202495295672)) (node (node (lf 1286173) (lf 12482723880) (lf 1286173) (lf 1286173)) (lf 8560262138234951729288) (lf 141302345490653) (lf 1157564758855909600)) (node (node (lf 1333122667527872520) (lf 128657491050586) (lf 1333122667527872520) (lf 1333122667527872520)) (lf 132506252353743) (lf 15973843179) (lf 3162411))) (node (node (node (lf 13422952585) (lf 3375473) (lf 13422952585) (lf 13422952585)) (lf 104466222637210) (lf 66526426767385) (lf 1007715)) (node (node (lf 47832446984211) (lf 16643981319) (lf 47832446984211) (lf 47832446984211)) (lf 6644342851) (lf 139103053766869) (lf 1711436586065559612)) (node (node (lf 12684894365) (lf 119858981978166) (lf 12684894365) (lf 12684894365)) (lf 5167996997) (lf 7181459523) (lf 3547567)) (node (node (lf 7449468971) (lf 131957099724906) (lf 7449468971) (lf 7449468971)) (lf 6107586579) (lf 132507057873101) (lf 3506487))) (node (node (node (lf 385041) (lf 3506553) (lf 385041) (lf 385041)) (lf 8389107741) (lf 136903762026649) (lf 2007253)) (node (node (lf 18143619751945) (lf 14362484822) (lf 18143619751945) (lf 18143619751945)) (lf 47833655337027) (lf 52232909938767) (lf 69826438225983)) (node (node (lf 6375858207) (lf 136351925076026) (lf 6375858207) (lf 6375858207)) (lf 14832738501) (lf 1108016365787996358) (lf 3326223)) (node (lf 7583703081) (lf 121510330785989) (lf 69826438324271) (lf 3342663))) (node (node (node (lf 401425) (lf 3539327) (lf 401425) (lf 401425)) (lf 8523341855) (lf 104576584825608357357961290) (lf 206716307046488)) (node (node (lf 7969822190145161576596) (lf 17046839422) (lf 7969822190145161576596) (lf 7969822190145161576596)) (lf 44535120437257) (lf 123710025162911) (lf 1153061708849987774)) (node (node (lf 123705863954589) (lf 15436775508) (lf 123705863954589) (lf 123705863954589)) (lf 13893198023) (lf 136905372803273) (lf 3408159)) (node (lf 169328817618964) (lf 48934106488855) (lf 140203773485231) (lf 3424597)))) (node (node (node (node (lf 73733) (lf 3342687) (lf 73733) (lf 73733)) (lf 33539064422427) (lf 9076798002144061472918) (lf 141303419363565)) (node (node (lf 5704491029) (lf 10200743943) (lf 5704491029) (lf 5704491029)) (lf 1144019320927797406) (lf 51133398294557) (lf 8389615675)) (node (node (lf 6241361947) (lf 14630469672) (lf 6241361947) (lf 6241361947)) (lf 58829979623499) (lf 141302345490641) (lf 3195139)) (node (node (lf 1342104577880981547) (lf 139652607492186) (lf 1342104577880981547) (lf 1342104577880981547)) (lf 8265082710607389065360) (lf 1941613) (lf 3457325))) (node (node (node (lf 237573) (lf 3482023) (lf 237573) (lf 237573)) (lf 499771) (lf 119311441764505) (lf 811059)) (node (node (lf 84023517546408279781031942) (lf 10201735192) (lf 84023517546408279781031942) (lf 84023517546408279781031942)) (lf 1613893) (lf 123709890928845) (lf 141304224653501)) (node (node (lf 14832607389) (lf 131953610063926) (lf 14832607389) (lf 14832607389)) (lf 7315529805) (lf 1941737) (lf 3227913)) (node (node (lf 12819243183) (lf 136355548954736) (lf 12819243183) (lf 12819243183)) (lf 119861130461395) (lf 16980517101) (lf 3440955))) (node (node (node (lf 647215) (lf 3375485) (lf 647215) (lf 647215)) (lf 12685099164) (lf 136903761928345) (lf 16712130743)) (node (node (lf 10330573015638421454856) (lf 1835153) (lf 10330573015638421454856) (lf 10330573015638421454856)) (lf 118211393167559) (lf 69825364451359) (lf 1720444884026638398)) (node (node (lf 14966595743) (lf 117661166649416) (lf 14966595743) (lf 14966595743)) (lf 1695823) (lf 66528037642281) (lf 3227927)) (node (lf 16107577488) (lf 134705007239381) (lf 140203907735787) (lf 3490121))) (node (node (node (lf 1450129) (lf 10200743941) (lf 1450129) (lf 1450129)) (lf 69823216705583) (lf 122610379350219) (lf 136905775456473)) (node (node (lf 1269787) (lf 109961363914776) (lf 1269787) (lf 1269787)) (lf 99135754527527676485861384) (lf 140202699612375) (lf 141304359002353)) (node (node (lf 1008894837687255184) (lf 138552693194836) (lf 1008894837687255184) (lf 1008894837687255184)) (lf 16040714439) (lf 67627415085163) (lf 3277089)) (node (lf 34638307581975) (lf 12617996333166656897046) (lf 9372026984762366017710) (lf 3408215)))) (node (node (node (node (lf 188423) (lf 3457387) (lf 188423) (lf 188423)) (lf 32439015923739) (lf 66526426882133) (lf 141303419347177)) (node (node (lf 14228357269) (lf 13422362631) (lf 14228357269) (lf 14228357269)) (lf 1441185969645944864) (lf 68725718556701) (lf 8255266907)) (node (node (lf 4093878293) (lf 16107044904) (lf 4093878293) (lf 4093878293)) (lf 120410416455883) (lf 141302345474257) (lf 3260675)) (node (node (lf 7315267629) (lf 16644833400) (lf 7315267629) (lf 7315267629)) (lf 5839167571) (lf 68726792478797) (lf 3391797))) (node (node (node (lf 630813) (lf 3424627) (lf 630813) (lf 630813)) (lf 4094124077) (lf 136903762043081) (lf 2007251)) (node (node (lf 118209782210711) (lf 12215001142) (lf 118209782210711) (lf 118209782210711)) (lf 46734412161093) (lf 139103322218653) (lf 1153060609204256956)) (node (node (lf 2214846487) (lf 109963645616186) (lf 2214846487) (lf 2214846487)) (lf 100344827939109294114947140) (lf 2007237) (lf 3260685)) (node (node (lf 1450033) (lf 139654620758136) (lf 1450033) (lf 1450033)) (lf 51132995510293) (lf 1135039063399416012) (lf 3375425))) (node (node (node (lf 1695889) (lf 3473789) (lf 1695889) (lf 1695889)) (lf 4228341815) (lf 9150593986187843141784) (lf 16577781975)) (node (node (lf 101715631349911) (lf 15704662122) (lf 101715631349911) (lf 101715631349911)) (lf 117661570236615) (lf 12913288357382577569822) (lf 141304358887647)) (node (node (lf 12819095703) (lf 128656283091016) (lf 12819095703) (lf 12819095703)) (lf 6375989319) (lf 16712016103) (lf 3424537)) (node (lf 3959873587) (lf 9003002018649834406084) (lf 132507192058063) (lf 3359055))) (node (node (node (lf 1812127763) (lf 13422362629) (lf 1812127763) (lf 1812127763)) (lf 96114251522628260181950494) (lf 122610245066955) (lf 141303956185273)) (node (node (lf 10404224882845128286226) (lf 15033630744) (lf 10404224882845128286226) (lf 10404224882845128286226)) (lf 128107132035271) (lf 140202699579599) (lf 141304358904033)) (node (node (lf 26940786663433) (lf 15436791894) (lf 26940786663433) (lf 26940786663433)) (lf 62127843434569) (lf 61030076801099) (lf 3260711)) (node (lf 1396149973036613654) (lf 122610110882003) (lf 9372022478413690945710) (lf 3539287)))) (node (node (node (node (lf 79790579942186610048679940) (lf 3211631) (lf 79790579942186610048679940) (lf 79790579942186610048679940)) (lf 94905178124557991190806554) (lf 66526426882073) (lf 8892402629997261095088)) (node (node (lf 47830836387863) (lf 1835015) (lf 47830836387863) (lf 47830836387863)) (lf 175926021586976) (lf 123709890977997) (lf 68727732019293)) (node (node (lf 10537361557) (lf 102266795671606) (lf 10537361557) (lf 10537361557)) (lf 128656686547147) (lf 9445746397716005191840) (lf 3416479)) (node (node (lf 3288719403) (lf 16108011632) (lf 3288719403) (lf 3288719403)) (lf 6107619411) (lf 13429734148749316948012) (lf 3522869))) (node (node (node (lf 1679505) (lf 3408249) (lf 1679505) (lf 1679505)) (lf 499757) (lf 136904298930389) (lf 2040053)) (node (node (lf 1253401) (lf 13422960712) (lf 1253401) (lf 1253401)) (lf 14295834821) (lf 9298167940976811278492) (lf 9445872510601273245884)) (node (node (lf 4228112411) (lf 15033909306) (lf 4228112411) (lf 4228112411)) (lf 15906480331) (lf 1108016365787996358) (lf 3211535)) (node (lf 7583703087) (lf 12544200348022960848916) (lf 62129856929839) (lf 3522881))) (node (node (node (lf 113261375897744) (lf 3383707) (lf 113261375897744) (lf 113261375897744)) (lf 4228309039) (lf 52233044189211) (lf 2039929)) (node (node (lf 101715094446217) (lf 16644186232) (lf 101715094446217) (lf 101715094446217)) (lf 1646665) (lf 140202833862875) (lf 140204310388927)) (node (node (lf 1318945) (lf 139651399532616) (lf 1318945) (lf 1318945)) (lf 14027448523) (lf 136904835915977) (lf 3162395)) (node (lf 169328817618964) (lf 9003002017000365523092) (lf 140203773485287) (lf 3211601))) (node (node (node (lf 1220629) (lf 1835013) (lf 1220629) (lf 1220629)) (lf 140200551866543) (lf 999920078253867210) (lf 9445854497302812360888)) (node (node (lf 120409073885339) (lf 136349643374616) (lf 120409073885339) (lf 120409073885339)) (lf 128107668971721) (lf 9371954918370892693662) (lf 141303956250849)) (node (node (lf 1333122667527872550) (lf 138552827412566) (lf 1333122667527872550) (lf 1333122667527872550)) (lf 123709085573325) (lf 109412288176133265261412394) (lf 3424553)) (node (lf 135252279746710) (lf 122609976631495) (lf 62129856946225) (lf 3178845))))) (node (node (node (node (node (lf 548869) (lf 3244383) (lf 548869) (lf 548869)) (lf 16644513944) (lf 8191327264458147414166) (lf 13577312605488510795824)) (node (node (lf 1946361877) (lf 16912449541) (lf 1946361877) (lf 1946361877)) (lf 1144019321196298414) (lf 1810525) (lf 8523849851)) (node (node (lf 2214830107) (lf 13422362664) (lf 2214830107) (lf 2214830107)) (lf 8560262142083443769480) (lf 123710025179345) (lf 1157563659344281824)) (node (node (lf 58827026571307) (lf 131956025983066) (lf 58827026571307) (lf 58827026571307)) (lf 123709085556937) (lf 130857723322570) (lf 3195179))) (node (node (node (lf 237585) (lf 3408241) (lf 237585) (lf 237585)) (lf 12617998490) (lf 123709622509781) (lf 1007699)) (node (node (lf 47832447049751) (lf 16912449543) (lf 47832447049751) (lf 47832447049751)) (lf 5033746499) (lf 121510733455517) (lf 14020088513050138345532)) (node (node (lf 14832378013) (lf 15033876534) (lf 14832378013) (lf 14832378013)) (lf 7315497035) (lf 194620672467010) (lf 3383707)) (node (node (lf 4228243495) (lf 136355146301546) (lf 4228243495) (lf 4228243495)) (lf 14430150867) (lf 16980484331) (lf 3522871))) (node (node (node (lf 647185) (lf 3539321) (lf 647185) (lf 647185)) (lf 8389107757) (lf 136904298930377) (lf 17114800375)) (node (node (lf 48930482233365) (lf 14630469649) (lf 48930482233365) (lf 48930482233365)) (lf 47834058006599) (lf 69825364451415) (lf 1720444884832075870)) (node (node (lf 86441664369572614550798358) (lf 138550948364346) (lf 86441664369572614550798358) (lf 86441664369572614550798358)) (lf 15906480325) (lf 135255904018630) (lf 3522835)) (node (lf 91882494582086001678942224) (lf 121510330785941) (lf 13503521126143666798638) (lf 3375433))) (node (node (node (lf 663569) (lf 57349) (lf 663569) (lf 663569)) (lf 34638576148527) (lf 104576584825608357357961242) (lf 206716307046488)) (node (node (lf 7969822186296669536392) (lf 10200875032) (lf 7969822186296669536392) (lf 7969822186296669536392)) (lf 99135754527527676485877828) (lf 140202833862863) (lf 1153061708313116862)) (node (node (lf 123705863954585) (lf 128657088397396) (lf 123705863954585) (lf 123705863954585)) (lf 14966972619) (lf 1117024664621465800) (lf 3178785)) (node (lf 20670021652) (lf 52232641470487) (lf 140203773452495) (lf 3490133)))) (node (node (node (node (lf 172037) (lf 3514795) (lf 172037) (lf 172037)) (lf 67624059232283) (lf 9076798001593970114710) (lf 132507192107217)) (node (node (lf 117108525703317) (lf 327687) (lf 117108525703317) (lf 117108525703317)) (lf 4228358177) (lf 68725718605901) (lf 8523833451)) (node (node (lf 2214830101) (lf 1835048) (lf 2214830101) (lf 2214830101)) (lf 58829979639883) (lf 141302345490593) (lf 3219847)) (node (node (lf 1342130966160048171) (lf 1884384) (lf 1342130966160048171) (lf 1342130966160048171)) (lf 8855378520966094717072) (lf 68727060930667) (lf 3522861))) (node (node (node (lf 368645) (lf 3539313) (lf 368645) (lf 368645)) (lf 4094124077) (lf 123709622509769) (lf 679987)) (node (node (lf 100615985504407) (lf 327697) (lf 100615985504407) (lf 100615985504407)) (lf 42336097181763) (lf 139103322218709) (lf 141304224522429)) (node (node (lf 8117414157133615939732) (lf 136351656640566) (lf 8117414157133615939732) (lf 8117414157133615939732)) (lf 6241755205) (lf 2007273) (lf 3178765)) (node (node (lf 16040468655) (lf 138554572243056) (lf 16040468655) (lf 16040468655)) (lf 1744981) (lf 16175177933) (lf 3522875))) (node (node (node (lf 9961593105864873607174) (lf 3391869) (lf 9961593105864873607174) (lf 9961593105864873607174)) (lf 16912982202) (lf 9150593986187843240136) (lf 17114783975)) (node (node (lf 10330573015638421438472) (lf 1884177) (lf 10330573015638421438472) (lf 10330573015638421438472)) (lf 127007486189767) (lf 69825364418639) (lf 14093884496544365527102)) (node (node (lf 10671579287) (lf 119860189937736) (lf 10671579287) (lf 10671579287)) (lf 5436465223) (lf 62129453998121) (lf 3277079)) (node (lf 450611) (lf 119311307415701) (lf 132507192090831) (lf 3539273))) (node (node (node (lf 1712273) (lf 327685) (lf 1712273) (lf 1712273)) (lf 69823216705567) (lf 121510733439179) (lf 141303956283609)) (node (node (lf 50031738724379) (lf 116558433779736) (lf 50031738724379) (lf 50031738724379)) (lf 114912455614661) (lf 122610245099679) (lf 141304359002337)) (node (node (lf 30239724216359) (lf 139652204838996) (lf 30239724216359) (lf 30239724216359)) (lf 16040845519) (lf 61030211084331) (lf 3326241)) (node (lf 1396149973036711974) (lf 12617969311018801217558) (lf 8855513644349823500462) (lf 3424599)))) (node (node (node (node (lf 319495) (lf 3195245) (lf 319495) (lf 319495)) (lf 94905178124558541550665770) (lf 48934106603545) (lf 141303419314385)) (node (node (lf 1237015) (lf 14227767303) (lf 1237015) (lf 1237015)) (lf 175926021685296) (lf 12839352759550854397980) (lf 8255266875)) (node (node (lf 6241361941) (lf 16643981352) (lf 6241361941) (lf 6241361941)) (lf 129207314784459) (lf 123709890896033) (lf 3285391)) (node (node (lf 7315365933) (lf 16913268860) (lf 7315365933) (lf 7315365933)) (lf 6107603027) (lf 68726792478765) (lf 3424565))) (node (node (node (lf 630829) (lf 3539315) (lf 630829) (lf 630829)) (lf 4094124061) (lf 119311441666201) (lf 2023635)) (node (node (lf 100066162573463) (lf 12482723857) (lf 100066162573463) (lf 100066162573463)) (lf 11953832472922519257092) (lf 139103053717709) (lf 1153060609204125884)) (node (node (lf 4228128799) (lf 116560715481146) (lf 4228128799) (lf 4228128799)) (lf 14027432139) (lf 134156258181316) (lf 3293453)) (node (node (lf 26941189365801) (lf 139654889193596) (lf 26941189365801) (lf 26941189365801)) (lf 12544200349672429731908) (lf 1957999) (lf 3408193))) (node (node (node (lf 1433759) (lf 3506557) (lf 1433759) (lf 1433759)) (lf 4228341807) (lf 9150593986187708924056) (lf 16577781943)) (node (node (lf 119309428007063) (lf 16107044881) (lf 119309428007063) (lf 119309428007063)) (lf 126457663258823) (lf 12913288357382309134366) (lf 141304358887615)) (node (node (lf 14966579351) (lf 131954818023496) (lf 14966579351) (lf 14966579351)) (lf 7449731143) (lf 15638257865) (lf 3473689)) (node (lf 3691405331) (lf 8117540287063797563540) (lf 132507192058031) (lf 3457359))) (node (node (node (lf 3422740499) (lf 14227767301) (lf 3422740499) (lf 3422740499)) (lf 105015911309487) (lf 122610245066907) (lf 141303956054201)) (node (node (lf 10404368998033204142098) (lf 15436283928) (lf 10404368998033204142098) (lf 10404368998033204142098)) (lf 114912455614601) (lf 140202699579551) (lf 141304224751857)) (node (node (lf 57727649128487) (lf 128657222615126) (lf 57727649128487) (lf 57727649128487)) (lf 62127843418185) (lf 61030076801067) (lf 3309863)) (node (lf 105015777091735) (lf 119311441748167) (lf 1974385) (lf 3359067)))) (node (node (node (node (lf 79791760533807327459983364) (lf 3285391) (lf 79791760533807327459983364) (lf 79791760533807327459983364)) (lf 105016045559963) (lf 66526426865737) (lf 9445818464107209818288)) (node (node (lf 47832447000599) (lf 1884167) (lf 47832447000599) (lf 47832447000599)) (lf 175925887369248) (lf 139103322218715) (lf 68726792364093)) (node (node (lf 12684861595) (lf 109963377180726) (lf 12684861595) (lf 12684861595)) (lf 128657491853515) (lf 9445746397716005126304) (lf 3449251)) (node (node (lf 3288719399) (lf 16644882552) (lf 3288719399) (lf 3288719399)) (lf 5839151171) (lf 13429788191944845393964) (lf 3359031))) (node (node (node (lf 1679517) (lf 3424633) (lf 1679517) (lf 1679517)) (lf 499741) (lf 123709622493337) (lf 16712114389)) (node (node (lf 18143619768341) (lf 14227767313) (lf 18143619768341) (lf 18143619768341)) (lf 14295867589) (lf 9298154428528259072156) (lf 2089087)) (node (node (lf 6375596059) (lf 15436562490) (lf 6375596059) (lf 6375596059)) (lf 14027432133) (lf 135255904026855) (lf 3244303)) (node (lf 3288703017) (lf 12544200349672429617172) (lf 69826572574799) (lf 3547567))) (node (node (node (lf 1187857) (lf 3408255) (lf 1187857) (lf 1187857)) (lf 4228309023) (lf 51133398212635) (lf 206716307046488)) (node (node (lf 101715631349897) (lf 16912449553) (lf 101715631349897) (lf 101715631349897)) (lf 44535120453701) (lf 123710025195679) (lf 140203773386943)) (node (node (lf 2214846489) (lf 117661971955796) (lf 2214846489) (lf 2214846489)) (lf 14027448519) (lf 16712081641) (lf 3195163)) (node (lf 20670021682) (lf 9003002018649834291348) (lf 131407411994831) (lf 3342673))) (node (node (node (lf 1677893651) (lf 1884165) (lf 1677893651) (lf 1677893651)) (lf 140200551866527) (lf 999920078253867162) (lf 9445854497302812229816)) (node (node (lf 120409073901723) (lf 138548666662936) (lf 120409073901723) (lf 120409073901723)) (lf 8560262142083443769540) (lf 9371950412022486253726) (lf 1157564759124410608)) (node (node (lf 10920940892388331929608) (lf 139652339056726) (lf 10920940892388331929608) (lf 10920940892388331929608)) (lf 132505178595533) (lf 109412288167125515646877738) (lf 3457321)) (node (lf 135252682399894) (lf 122609976631447) (lf 62129856913457) (lf 3195229))))) (node (node (node (node (node (lf 548883) (lf 3277151) (lf 548883) (lf 548883)) (lf 1531963) (lf 9076798002144061571222) (lf 13577312605488242360368)) (node (node (lf 46731190542357) (lf 17046683653) (lf 46731190542357) (lf 46731190542357)) (lf 1144019321196298398) (lf 51133398294605) (lf 8389615723)) (node (node (lf 1946378261) (lf 14227767336) (lf 1946378261) (lf 1946378261)) (lf 8560262142083443753096) (lf 141302345490649) (lf 3162371)) (node (node (lf 58827831877675) (lf 136354072559706) (lf 58827831877675) (lf 58827831877675)) (lf 132506252353741) (lf 15839617226) (lf 3260715))) (node (node (node (lf 368657) (lf 3441009) (lf 368657) (lf 368657)) (lf 12752216218) (lf 119311441764553) (lf 1007667)) (node (node (lf 84022336846697872777953286) (lf 17046683655) (lf 84022336846697872777953286) (lf 84022336846697872777953286)) (lf 6644359235) (lf 139103053766861) (lf 1711436585126035516)) (node (node (lf 12684861589) (lf 15436529718) (lf 12684861589) (lf 12684861589)) (lf 5436448837) (lf 16443613417) (lf 3178761)) (node (node (lf 7449468967) (lf 138554169589866) (lf 7449468967) (lf 7449468967)) (lf 14698586323) (lf 15906726093) (lf 3359035))) (node (node (node (lf 385055) (lf 3187075) (lf 385055) (lf 385055)) (lf 8389107741) (lf 123709622395033) (lf 16712130791)) (node (node (lf 10330573015638421454868) (lf 14630920282) (lf 10330573015638421454868) (lf 10330573015638421454868)) (lf 12027628456416746422278) (lf 52232909938719) (lf 1720444884832075838)) (node (node (lf 10805829787) (lf 139650460008506) (lf 10805829787) (lf 10805829787)) (lf 15906611405) (lf 1908841) (lf 3162391)) (node (lf 11879694480) (lf 117112149942421) (lf 13503584176538449985582) (lf 3408201))) (node (node (node (lf 1187977) (lf 139269) (lf 1187977) (lf 1187977)) (lf 34638576148511) (lf 104576584816600607743361050) (lf 141303956299993)) (node (node (lf 7969822190145161576584) (lf 100065759117336) (lf 7969822190145161576584) (lf 7969822190145161576584)) (lf 99135754527523827993837576) (lf 140202833862815) (lf 1148553160883421374)) (node (node (lf 123705863938201) (lf 131955623329876) (lf 123705863938201) (lf 123705863938201)) (lf 16040714443) (lf 1925227) (lf 3211553)) (node (lf 1499191) (lf 52232641372183) (lf 140203773452463) (lf 3539285)))) (node (node (node (node (lf 565253) (lf 3228003) (lf 565253) (lf 565253)) (lf 34638576115739) (lf 1777753) (lf 141303419363561)) (node (node (lf 10470228117) (lf 12214255623) (lf 10470228117) (lf 10470228117)) (lf 4228259873) (lf 68725718605853) (lf 8523833435)) (node (node (lf 4093911069) (lf 1884200) (lf 4093911069) (lf 4093911069)) (lf 58829979607107) (lf 123709890961617) (lf 3227907)) (node (node (lf 3288703019) (lf 15705309290) (lf 3288703019) (lf 3288703019)) (lf 8855446076609906966672) (lf 62129722712141) (lf 3178801))) (node (node (node (lf 630789) (lf 3359091) (lf 630789) (lf 630789)) (lf 4094124061) (lf 136904298930391) (lf 1666398938913718322)) (node (node (lf 118208171548823) (lf 1187880) (lf 118208171548823) (lf 118208171548823)) (lf 46734143692867) (lf 123709890928797) (lf 139104127525053)) (node (node (lf 1302559) (lf 138550679928886) (lf 1302559) (lf 1302559)) (lf 7315497029) (lf 1908933) (lf 3195149)) (node (node (lf 16040583343) (lf 139654083887216) (lf 16040583343) (lf 16040583343)) (lf 51132995624981) (lf 139104396091597) (lf 3309887))) (node (node (node (lf 1302673) (lf 3416479) (lf 1302673) (lf 1302673)) (lf 16912982172) (lf 9150593986187843240088) (lf 17114783959)) (node (node (lf 88520954929301) (lf 1884305) (lf 88520954929301) (lf 88520954929301)) (lf 127008023060679) (lf 69825364418591) (lf 141304358953183)) (node (node (lf 12819095707) (lf 15034024008) (lf 12819095707) (lf 12819095707)) (lf 6376005711) (lf 66527500509225) (lf 3375385)) (node (lf 483379) (lf 121510330671253) (lf 132507192090799) (lf 3195211))) (node (node (node (lf 1543675923) (lf 12214255621) (lf 1543675923) (lf 1543675923)) (lf 69823216672815) (lf 121510733439131) (lf 141303956283577)) (node (node (lf 50031738740763) (lf 117657945423896) (lf 50031738740763) (lf 50031738740763)) (lf 119310502125765) (lf 140202699612367) (lf 141304358969585)) (node (node (lf 1324083581899038726) (lf 119861129461846) (lf 1324083581899038726) (lf 1324083581899038726)) (lf 8781650092566125297862) (lf 59930565173323) (lf 3211559)) (node (lf 1396149973036711958) (lf 12617996333166656798742) (lf 9372026984762365821102) (lf 3473751)))) (node (node (node (node (lf 581639) (lf 3309933) (lf 581639) (lf 581639)) (lf 94905178124558541550665754) (lf 66526426882121) (lf 9445818464107210014928)) (node (node (lf 30238247673875) (lf 14362001415) (lf 30238247673875) (lf 30238247673875)) (lf 175926021685280) (lf 12839492372788972978204) (lf 8255135803)) (node (node (lf 6241624093) (lf 16912449576) (lf 6241624093) (lf 6241624093)) (lf 129207314800843) (lf 9445746397716005191888) (lf 3293443)) (node (node (lf 11068532865974057410602) (lf 17047486590) (lf 11068532865974057410602) (lf 11068532865974057410602)) (lf 5704933443) (lf 68727060930637) (lf 3473717))) (node (node (node (lf 9887797121271134814212) (lf 3252619) (lf 9887797121271134814212) (lf 9887797121271134814212)) (lf 8389107771) (lf 136903762043033) (lf 16510779602)) (node (node (lf 117658348617879) (lf 12483436602) (lf 117658348617879) (lf 117658348617879)) (lf 117111747322053) (lf 139103053717661) (lf 1153060608667254972)) (node (node (lf 6375612447) (lf 117660227125306) (lf 6375612447) (lf 6375612447)) (lf 13758980293) (lf 131407277777095) (lf 3326221)) (node (lf 3288719401) (lf 12544200349672429731860) (lf 69826572574827) (lf 3440961))) (node (node (node (lf 1695903) (lf 3539325) (lf 1695903) (lf 1695903)) (lf 4228341791) (lf 1794139) (lf 16577650871)) (node (node (lf 88520954912905) (lf 16107315312) (lf 88520954912905) (lf 88520954912905)) (lf 126458200129735) (lf 123710025195735) (lf 141304358756543)) (node (node (lf 14966841503) (lf 136352864600136) (lf 14966841503) (lf 14966841503)) (lf 7449862223) (lf 136905372803303) (lf 3490073)) (node (lf 3959840787) (lf 9003002018649834406036) (lf 140203907735759) (lf 3539279))) (node (node (node (lf 5570224147) (lf 14362001413) (lf 5570224147) (lf 5570224147)) (lf 105015911309471) (lf 122610245001371) (lf 136904835801273)) (node (node (lf 102815008792731) (lf 128653061865496) (lf 102815008792731) (lf 102815008792731)) (lf 119311039013061) (lf 8265145767599913156766) (lf 141304224751841)) (node (node (lf 57727112241161) (lf 131955757547606) (lf 57727112241161) (lf 57727112241161)) (lf 12396576851988690042896) (lf 109412288176133265261609034) (lf 3375401)) (node (lf 135252682408119) (lf 122610110881991) (lf 62129856946281) (lf 3391835)))) (node (node (node (node (lf 79791760605864921497911300) (lf 3309935) (lf 79791760605864921497911300) (lf 79791760605864921497911300)) (lf 104466222637210) (lf 48933972287513) (lf 9445818464106941382832)) (node (node (lf 30238650327059) (lf 15704342535) (lf 30238650327059) (lf 30238650327059)) (lf 4765294659) (lf 123709890977949) (lf 1711436586065690716)) (node (node (lf 14832345243) (lf 116560447045686) (lf 14832345243) (lf 14832345243)) (lf 128657491869899) (lf 9445746397715736690848) (lf 3482023)) (node (node (lf 7449485359) (lf 16913318012) (lf 7449485359) (lf 7449485359)) (lf 5839151123) (lf 16175177963) (lf 3408183))) (node (node (node (lf 13691486352) (lf 3449251) (lf 13691486352) (lf 13691486352)) (lf 1024061) (lf 136903762026697) (lf 2072821)) (node (node (lf 18143619768329) (lf 14228267092) (lf 18143619768329) (lf 18143619768329)) (lf 116561924391109) (lf 9298167940976408625308) (lf 69827243663455)) (node (node (lf 4228112407) (lf 128655343566906) (lf 4228112407) (lf 4228112407)) (lf 14832771277) (lf 130857454854342) (lf 3260687)) (node (lf 62125695672361) (lf 121510599237843) (lf 69826572574767) (lf 3178821))) (node (node (node (lf 139273) (lf 3441023) (lf 139273) (lf 139273)) (lf 8523341879) (lf 52232909905947) (lf 25233924200)) (node (node (lf 6789122479188201341064) (lf 16912621692) (lf 6789122479188201341064) (lf 6789122479188201341064)) (lf 57729259987013) (lf 123710025162959) (lf 1153061708850118878)) (node (node (lf 2214830105) (lf 119860995244116) (lf 2214830105) (lf 2214830105)) (lf 14966989007) (lf 16175145161) (lf 3244315)) (node (lf 169328817618964) (lf 1761367) (lf 131407411994799) (lf 3375445))) (node (node (node (lf 46730922074131) (lf 15704342533) (lf 46730922074131) (lf 46730922074131)) (lf 140200551833775) (lf 999920078253801626) (lf 9187586568371679461560)) (node (node (lf 102265185861787) (lf 139648178307096) (lf 102265185861787) (lf 102265185861787)) (lf 7969930299079227113608) (lf 123710025212121) (lf 1157564759124410592)) (node (node (lf 1333122667058085896) (lf 15034171482) (lf 1333122667058085896) (lf 1333122667058085896)) (lf 123709085573321) (lf 131407546245323) (lf 3506473)) (node (lf 136901614297241) (lf 118211661586583) (lf 62129722499121) (lf 3277149))))) (node (node (node (node (node (lf 1161964988953313284) (lf 3318163) (lf 1161964988953313284) (lf 1161964988953313284)) (lf 34638710399003) (lf 9076770979996205891734) (lf 13577312604388730732592)) (node (node (lf 5704458261) (lf 1187847) (lf 5704458261) (lf 5704458261)) (lf 1144019321196232862) (lf 68725718605909) (lf 8389615707)) (node (node (lf 4093878299) (lf 14362001448) (lf 4093878299) (lf 4093878299)) (lf 1663051) (lf 123710025179297) (lf 3187075)) (node (node (lf 58827831894059) (lf 138553095848026) (lf 58827831894059) (lf 58827831894059)) (lf 132506252353737) (lf 15973834954) (lf 3309867))) (node (node (node (lf 630801) (lf 3457393) (lf 630801) (lf 630801)) (lf 1548349) (lf 136903762043093) (lf 811091)) (node (node (lf 84023517438318590189256710) (lf 10200743953) (lf 84023517438318590189256710) (lf 84023517438318590189256710)) (lf 6644392003) (lf 139103053766813) (lf 141304224653533)) (node (node (lf 14832345237) (lf 128655075131446) (lf 14832345237) (lf 14832345237)) (lf 6241787981) (lf 15906709701) (lf 3211529)) (node (node (lf 7449600047) (lf 139653681234026) (lf 7449600047) (lf 7449600047)) (lf 14698602707) (lf 139104127639757) (lf 3391803))) (node (node (node (lf 647199) (lf 3219847) (lf 647199) (lf 647199)) (lf 139100906021021) (lf 136904298930329) (lf 16712130775)) (node (node (lf 10330573011789929414664) (lf 1835025) (lf 10330573011789929414664) (lf 10330573011789929414664)) (lf 12027664488512300269574) (lf 69825364451407) (lf 1720444884831944766)) (node (node (lf 12819112095) (lf 116561655005256) (lf 12819112095) (lf 12819112095)) (lf 8707854109071898132676) (lf 66528037642313) (lf 3211543)) (node (lf 131953275027600) (lf 121510599237829) (lf 132507192090855) (lf 3457353))) (node (node (node (lf 1319057) (lf 1187845) (lf 1319057) (lf 1319057)) (lf 69823216705591) (lf 104576584825607806998102042) (lf 141303956299961)) (node (node (lf 7969822190145161560200) (lf 102264782405656) (lf 7969822190145161560200) (lf 7969822190145161560200)) (lf 99135754527527676485877768) (lf 122610245099727) (lf 141304359002361)) (node (node (lf 725166411895472272) (lf 136353669906516) (lf 725166411895472272) (lf 725166411895472272)) (lf 14966972615) (lf 61030211084387) (lf 3244321)) (node (lf 30239992635415) (lf 12617996333166656897094) (lf 9372026984762366017742) (lf 3359063)))) (node (node (node (node (lf 73735) (lf 3391851) (lf 73735) (lf 73735)) (lf 34638576050203) (lf 48934106603593) (lf 141303419363537)) (node (node (lf 14228324501) (lf 12482723847) (lf 14228324501) (lf 14228324501)) (lf 4094042145) (lf 68725718556749) (lf 8523833403)) (node (node (lf 6241394717) (lf 15704342568) (lf 6241394717) (lf 6241394717)) (lf 12175328513094859710530) (lf 141302345474265) (lf 3252619)) (node (node (lf 7315234859) (lf 16107962480) (lf 7315234859) (lf 7315234859)) (lf 1728595) (lf 62129722712109) (lf 3375413))) (node (node (node (lf 368669) (lf 3391859) (lf 368669) (lf 368669)) (lf 8389107771) (lf 123709622509721) (lf 2023669)) (node (node (lf 118209782161559) (lf 12214255633) (lf 118209782161559) (lf 118209782161559)) (lf 46734412128323) (lf 139103322218701) (lf 1153060609204256988)) (node (node (lf 2214846491) (lf 139650191573046) (lf 2214846491) (lf 2214846491)) (lf 7315628109) (lf 1941701) (lf 3244301)) (node (node (lf 130854635831471) (lf 138555109113976) (lf 130854635831471) (lf 130854635831471)) (lf 51133264076821) (lf 16980484301) (lf 3350935))) (node (node (node (lf 1433745) (lf 3441021) (lf 1433745) (lf 1433745)) (lf 1564735) (lf 9150562459341049888920) (lf 17114783927)) (node (node (lf 101715094462613) (lf 15704342545) (lf 101715094462613) (lf 101715094462613)) (lf 127008023109831) (lf 12913148743045081579550) (lf 141304358953151)) (node (node (lf 14966579355) (lf 15436677192) (lf 14966579355) (lf 14966579355)) (lf 7449747535) (lf 16175145191) (lf 3408153)) (node (lf 417811) (lf 134704470204565) (lf 140203907735783) (lf 3375437))) (node (node (node (lf 1812111379) (lf 12482723845) (lf 1812111379) (lf 1812111379)) (lf 69823216672799) (lf 121510733373595) (lf 141303956185305)) (node (node (lf 50031738707987) (lf 119856968712216) (lf 50031738707987) (lf 50031738707987)) (lf 119311039013063) (lf 140202699612319) (lf 141304358969569)) (node (node (lf 1324087980348203014) (lf 15034138710) (lf 1324087980348203014) (lf 1324087980348203014)) (lf 1712209) (lf 59930565173291) (lf 3227943)) (node (lf 1396146124410372118) (lf 12617996332616565440534) (lf 9372026984762097385646) (lf 3490135)))) (node (node (node (node (lf 40134926082057) (lf 3342701) (lf 40134926082057) (lf 40134926082057)) (lf 94905178124558541550600218) (lf 48934106505241) (lf 9445818464107210014896)) (node (node (lf 47830433718291) (lf 14630469639) (lf 47830433718291) (lf 47830433718291)) (lf 1441185969645944864) (lf 123709890978005) (lf 2072701)) (node (node (lf 10805813403) (lf 17046683688) (lf 10805813403) (lf 10805813403)) (lf 119860593524939) (lf 8302034753247350751392) (lf 3350935)) (node (node (lf 1433647) (lf 15705358442) (lf 1433647) (lf 1433647)) (lf 5704933395) (lf 68727060930605) (lf 3506485))) (node (node (node (lf 1286289) (lf 3375481) (lf 1286289) (lf 1286289)) (lf 68723570860077) (lf 123709622493385) (lf 16980582645)) (node (node (lf 117659959279767) (lf 13422362641) (lf 117659959279767) (lf 117659959279767)) (lf 13758963909) (lf 8265136760400524181660) (lf 1139544861982818492)) (node (node (lf 2080595991) (lf 119859250413626) (lf 2080595991) (lf 2080595991)) (lf 14832738507) (lf 135805726941383) (lf 3162383)) (node (lf 62125695688745) (lf 12544182333624451366932) (lf 62129856929871) (lf 3473729))) (node (node (node (lf 1695919) (lf 3359103) (lf 1695919) (lf 1695919)) (lf 8523341883) (lf 52233044189259) (lf 9372063017957162926262)) (node (node (lf 101715631349909) (lf 16643981329) (lf 101715631349909) (lf 101715631349909)) (lf 126458200178887) (lf 123710025195727) (lf 140204310388959)) (node (node (lf 8191210140627843104918) (lf 138551887888456) (lf 8191210140627843104918) (lf 8191210140627843104918)) (lf 100949364644900102929465414) (lf 132506789404873) (lf 3522841)) (node (lf 4094058517) (lf 9002984002601856041108) (lf 140203907735727) (lf 3178833))) (node (node (node (lf 82814444134824463330082835) (lf 14630469637) (lf 82814444134824463330082835) (lf 82814444134824463330082835)) (lf 140200551866551) (lf 120410684874907) (lf 9445854497302812360920)) (node (node (lf 120407194837147) (lf 131951596797976) (lf 120407194837147) (lf 120407194837147)) (lf 128107132035269) (lf 9371954918371161129118) (lf 141304224686305)) (node (node (lf 1333091880732508168) (lf 136353804124246) (lf 1333091880732508168) (lf 1333091880732508168)) (lf 12396716465226540220432) (lf 109411845445267746617638954) (lf 3408169)) (node (lf 1107989974287310998) (lf 135804653084887) (lf 62129856946257) (lf 3440987)))) (node (node (node (node (lf 10201727113) (lf 3342703) (lf 10201727113) (lf 10201727113)) (lf 12752224443) (lf 66526426865689) (lf 9445818463007429755056)) (node (node (lf 47830836371475) (lf 16107044871) (lf 47830836371475) (lf 47830836371475)) (lf 5033730115) (lf 121510733455565) (lf 1711436586065690684)) (node (node (lf 10805813397) (lf 117659958689846) (lf 10805813397) (lf 10805813397)) (lf 1679437) (lf 9445746396616225063072) (lf 3514795)) (node (node (lf 3154468903) (lf 17047535742) (lf 3154468903) (lf 3154468903)) (lf 6107586627) (lf 139104396091627) (lf 3424567))) (node (node (node (lf 253969) (lf 3473785) (lf 253969) (lf 253969)) (lf 8389107757) (lf 119311307448473) (lf 16980549845)) (node (node (lf 48930482233367) (lf 14362001425) (lf 48930482233367) (lf 48930482233367)) (lf 1630279) (lf 1826911) (lf 69827243532351)) (node (node (lf 6375596055) (lf 131953878499386) (lf 6375596055) (lf 6375596055)) (lf 15906513101) (lf 135255501365446) (lf 3293455)) (node (lf 7583703085) (lf 119311307530389) (lf 69826438324303) (lf 3227975))) (node (node (node (lf 270353) (lf 3473791) (lf 270353) (lf 270353)) (lf 8523341871) (lf 52232909840411) (lf 25233924184)) (node (node (lf 7969714099905612644488) (lf 17046683665) (lf 7969714099905612644488) (lf 7969714099905612644488)) (lf 44535120453641) (lf 140202833862871) (lf 1153061708850118846)) (node (node (lf 10625473221738958618640) (lf 15034122324) (lf 10625473221738958618640) (lf 10625473221738958618640)) (lf 16040730831) (lf 16712016073) (lf 3277083)) (node (lf 20669939732) (lf 52232775720983) (lf 140203773485263) (lf 3391829))) (node (node (node (lf 1946329107) (lf 16107044869) (lf 1946329107) (lf 1946329107)) (lf 140200551833759) (lf 990912328639266970) (lf 9445854497302006923448)) (node (node (lf 119857371906203) (lf 12214255656) (lf 119857371906203) (lf 119857371906203)) (lf 8560226109437932765320) (lf 123710025212113) (lf 1157564759124345056)) (node (node (lf 10920940892388331929608) (lf 15436824666) (lf 10920940892388331929608) (lf 10920940892388331929608)) (lf 132505178595529) (lf 130857723322570) (lf 3522857)) (node (lf 12416630936) (lf 122609976533143) (lf 13577312605488510992464) (lf 3342685))))))
set_option maxRecDepth 524288 in
private def p2314365 : Prog := (q (q (q (q (q (ReplayFast.packedGroup 6 0x8a40ec4a398336218c51c816e949b084c522c7230f4928fe51581fa947300a4000876d0e161d6c07880f30d2a28e2105c0bf00122914001809b10da04dc074802910ca0004431819b041621bc078875b0e161ce40258349044a28ae433827504e60162105c0bf147e18941058a2a947f066c001809b0172219c00f80bf026e00b40148865001a002c004800110c6293402587370e721c1c38587d70eb6198c0798839107e0e6438c871d0fbe1f1c0e0887910fe0ddc17483b710e221cc1c38437147d293609b819b10da00a4000886310f605bc329876d0e161d6c33180f3106e20fc1cc84c10e461c743f388570f8e0f9c51282bf06a621c43618885038221fc2ab85cf0a81000e0158137005200240008863000602a43a3870b0eb603c4079869514961e4438c877714720602525c1cd148528e60e6828f14721c8c14687a5051e084a524c871059a28c2522c181042308443bd4a3f8aba1efe15c8304800721d405f813703ce05ac43d8a3f1102288c4388865001a002c004800310c62914025873b0e1e1efc16382e50f8a291e38c879103bd291651287c50e321e44521c00b03bd29062a88676947f04dc05f816b10f621d41048871147e219400680090006218c025873b0e1e1efc33182c710820b9438f87c8947f02fc51287c704231c7441f8660841f168c35842098ca2067e1668a2e831310f433b402b831204dc0cf802b04120844107800b03b21e4438c87b3052528f621c88788d9715142a4887f0a7614fc2d985cf057e22141f386cb14771fac41e885c946f1514328854d10e228d6166853e940320d43df4189826e067c0158209042202fc014800102e606240798a01146e28d443a4a3980161e3c0ec4a35873221b40cf88650016218c43d816f0ca61dbc387873b00961304515888103b21e3c3c887230e321f9c3e28a350ab20f9c15f853e946f067c000886307ba02a43a587130ee205ba51aca2510e1280609b819f005608441048173017e026c5008a2b110128ce1c983b694630e8c2128406945f154c29f4a2d8b9e1872515c00b03b21984514ca0b0f21280643a887b005608241088865001a002c004800310c6288c4388a2900961cec38787bf058e28041724a2980162894500ca010f89289600680091449289e3288a26831305cc0cf886510c61d6c38587390eda06240254a27838221e443f842d0aaa1be433b4189817e0034005800903b21e4438c87c51072062404d887510f619844408a2310e22896172834b05d1288e32882cd0ab214fa0c4c86302dd00ae0158029000203c40c487858ebe206c3c24a21839a08d40ed4a1d8c861bbc223867a943716542cb803494330cdc50c4a178746109c20240bb8396215c42e87230e361e3c3d8879f03ba0a5405d81ec93d30da44f44a158bca0da402c49fd8c8a18d24f4c1ad00b1277e32186ed0db9276e4f4898d0d2225f450a89fd142e276c4f4898d0d2225f450b80f90d0a264c50a89fd0c62277c35b4a17844627f64fe8a17142a27a44c6868b132a1a144c9869112fa2324123803d143611ec23e8633062228443724a1b93d226344fe8a170d16265410d86e50c96262a4fec9e9131a1a444be89fd01f2232450a86851326286c01e8a1d13d2263450d869112fa27f4239868b132a287e366863493fb27a44c6868b132a2324348897d13fa280a50bc9e9131a1a2c4ca88c9142e1a144c98a150da21b6c10f8247007a286c50ec5af0d5d286e4f4898d0d0a18f44c94a17942a27a44c6868b132a1a144c9869112fa232450b86d314220d9423c847d0c62086c3594a1793d226343458995142e178c4c54a1986721aba50bc22513d2263434589950d2225f446480fb00b217944c54a1593d2263434289930d2225f44648a13894a129c01e4a1184f609e402c4a0f8c7a18d2506c5d50dd21b72505c84d1071282604388f0939327240034a07813607b2502c9ef0fcd280e27784ed00b1280638c879103b927ee325863493e31c2c0408709000d27be39187dc93d327a411188c913e226544fd89ef0b0e16044f489f913261a1c4be831500b227f613c822493f727c44ca89e904f608924fcc2470b4d27c64f488c90d06264c4fc82230d06264c12389f093f316142d38247044527a646489fb023627a407d89d713de265434189f11326169c2c249d78b02275c2c349e993f6046c464897d13f21a1c4f449fb9192280407d80f9043e27ec2c085870b4e0c544c980590d0627f2500c97d0d0e264c10f89fb13ff168c2c049fd84f226524fdc14d119206b402c85df06ca26542c286830d1a264c4be80f90b4d27e64be868d132a16042ec898a93ef19744fac83913e71c643c881da93e32324346897d062600f24f7c5e10bbe01624f6c73913d700d4385872c93d3169c4c947058e0a001a4f3c007006a1c14422872a93cb211438249e3906e278642c879a93bf23244eec5af0079276e345899501f203ec46489db00b213b423c83110079276e345899513b309e410f49d7867200f24eac0f90079169e2d3803c93a70c54276847893a318fc35b49cf84ce1b124e6c23d0d3d272e16684009393012c38488470e71271e38589c58e72012a4e1c69d13831c6c42749bf936e197a4dec40d136e0f4415c89bb92de10544a649b99236105448f49b79322257c208896e936b046407e804d0079) (ReplayFast.packedGroup 6 0x1c8c42b8ab1157a1d5438f88410c9a197c562888084231d5438f88410ea21c6c3da874d0e46215c3cd8acd0422220c3a787190f22002c55d421184222ae44428ad184ba2a960e581ea84230844442825d154a0a62108c6e70dd2220443f821110d52b360f48acd11061d4438d87b5159f08f414a4acd8eaa1c7c42087510e361ed43a6872310ae2ac455c8abd910a2af44408647158b18dc5628acb885a21e2564c04b01e61ce4563c8470eb52b163a9871d0ef619dc561c86b158315140048181157f21ec0e0855510fd2af614c86c50cc606c42d985450bf621fc2d486169573193455bc6e109be21e2558c299154a22143738aab8cbe2202552c6c510f21bd437b888110fe17ec3314a2b87ce0d4c3614a278b761b0a016c72310ae1b1a001ca27013621b400180bf01d221e40168a2b15562202515caa5156e2ac45158884954b18940058aa5110a1a0c0ef88830dea2ae255bc8830d121a0c4378277110928ae347868d0d1621bc43b887d1456126c26b831508f92aae312800b153500b6001802d051a0a2c005800903c61e4438c877714d705dc435402d805a21e4513809b10da000c05f80e9001629ac4408aab11062adc55c8abb847a078a55cc64900121e443cb87190e3e1ddc3f18ab510e618ec21c86770a8a05f44354ab790f21be4377887f110a2ace005823d03c61e3c3c88ab30f251ede3bd82930e3a1eda55ac00d00162ab2559c7230e321c6c42b87b3109e1b1414985f90d3d2aae0058ab1110a2aac0ef81e3039a089c111886e95631bd4324886704fa09fc02c84e3156129ae0168879144e026c43680bf10ce002c535888504ee193c13e827f10de01645598883045e2a32559c4e30dd62ac636e85e310f50f8e15d803c842300240e08549042205da016ca27012603a405f8003013621b443c8a8f110a04dc016802910ca0034005886314d622045588883047a078c3c787910f261e5c39187190e361c7c42b87b3109e1f8c36286c705261a841f184cb098606741db804b09261cdc42287f89563024c547888500162aac0f1822704522abe110886e95571924555886a955b0e441db4aab8f2e1c7c3f187910e321ddc3c7872310ae18dc37a800d001600240be85450d8e19dc1f1843915530edc4394a6b944e02fc074800d0016197c41b88390e461c6442b87df0d8e0f8c26183b710ee21cc1d28a6a954f08bc3504aa58dde193c43386e10dbe138c27280590bca21ea551c71d0ef52a3e32781fa950b089c0f14a27944e02fc5478a8511012a86341868d110621dc1d3849b09aa11ea54fc4b3096a00f254ec64d14f52a1643a81590126219c43c8a9d110a2a141784a9d826e00a4000886304ae097407880a90eb6211c3a34a9b83be2a665368790952f173c36f4a958d422a4e41c8a91909a212a547c00b05162a3632f8a8b90722a2638c879103c529de3d2878e944f21d453b8881000602fc09b80290002218c53f80a90e8e1c2c3ad80f1144e03ca543c63b084e19f2513c86b10f6002c00481cd03be1e443cb87190e3e1ddc3f181771466289c31d887285e3191c21686ef09be147420284090c620d6c33b82f105a528ce006800b14652a16323842d0dde137c28e8405081214641ad8631059a0cf433b855507152a0e1d18406950310c433b4a7f8016072c0ef81eb14fb27843c74a7790ea000c05f886b041629da53dc3a3084629e626f840494ef002453ac21102f900ae015877a94e70034005883710721c8c38c88570fbe0edc43983a30846101425f84df14e31b1c4424a6f8b6614ea001c00310d529a61d28a6894db1c6441c865e94d721e436384bf098621dc534c49708f51e66390879894cf138402c4a658b52187a531ca471071298638f87e294bf1f8c52ec80b0f2d296e42687de94b30e8c211840509be1354442868d10ed295e20384dd05a5295615c84ab07a1293e41b87a590b2215a0f3c83b107a20920b9c4e9081501263e3802b905220fa001c0bf026e024c006800b0056000c2a2817303ce026c43680491102192452787a50c4618940ef87970e3e1f8c1db88730c7621e421c867714a71bbc37a8a51910a1a0c44147a586921924074802910ca002c00088630f4a21bc078875b03f61c2c12782770e72221402581a50d8a215c391878f03c628e611382228f4b292c0e6878f0e461e941148a390425293e3248a3f10de08a452587910e321ecc1498a398c921dc612781fa809321b42a2854910fe21ec329853b0b66171c2e7887d110a1a2c024871303461b143b7c8570e4620dc32f471390ca218c025816f0e761b2e41a876e809321ec2a4887f10da194c2a2853b0b9e22142e3887d0d161534438853f059628fc43780290002218c02484cb02de1db4385875b01e60e6412b86ca83cf000c015813700522194000886310ea079c05487470e921d2c385870f0e261d6c39d877101e203cc0e68a4b0d2a1e3c39187a51472012c0d18229042528e6431804902dd079e10588810c8e151400581e703d221ec51188710a9621fc29d85b30b8e173c43e88850d161b1442b8723146f1e3c0ef420b946e21ea001c02b026e024c01488650016002400088630006026c436820b1102192451c81810eea1ddc391871910ae1e44525886f01e228fc3ad81fb06921c2c12782770e72221402581a50d8a18940ef41d9839a)) (q (ReplayFast.packedGroup 6 0x294c43c400390ea2b2c00140298c560eda001c0930006000443a80bf005100b6323886709be101420486310cee1b8436e89e90a6a051c1784029805a21cc323800b142e21c443c87c30c8e19dc2a28a57001a002c00487dd0fbe1c8c38c87f30e9e1f1406582e505d2056415f836f0812101c28f84bf09aa0e3c2418028942f00b4439864700162bd443c87c38c6e295c441877f8fc608f438f879703c500b6323800b00120e8c50b8407097e1dfc38e87530f2a032c43c8a7b110a00b414581e28eff191c31d86770a8a0e8c20382bf001a00243e382e515a500b615f863b0cee1514006800915ea21c401682e4817f2b9c05f824f10ea191c049825d0efd00b601687c294b3072c0ef40bf90ea2b2c57388750c8e00040498009017e21cc52c887110f21be443f8a570fbe1c643bb886b0382152c0c04a598c8e21e452b87dd0e46215c5784a57801a002c58140bf90ea191c00080930746285c20384bf057e02fc43888790df221fc00680090d8e215c39187c305ca152c43540bf8c760e8c56a8878800302fc58d840d0172024c43a800114ae220420f8abd10e621e444283a31542296434786830d1a18bc437888310ee128407c808d07a9295e0498875164a0002508c3a70c6921962d5803c8eff07ec436470f8efe210a000c0011102024c43a8abd110a21943878ad91106024c55e8885083e21cc05f840d1599219643a8093049e0974588886c8eff05f4390877e8e1f220455e888510f21084438841f10e6103457288830e1e21b432a864115bd1c3e562870e90c7167430c470f87462bb2000c8750c8e02fc0498ab110da00043b8886b0e1e191c20688630cee18c431d840710e60b3456e4863801215142aa887f03820a6457081808ef320f43bc470f8c7221e4323840d163221c420e88730746295c50b4001956221b443a80bf012600044318a11027a02a43a4870f0e762b9c323886510c6097c12b804b10de0d2451f4a1180162bbc5088884956321d43238ab115b6093c12e8ab711092b6e0498adb15d2221256dc40d01262b6a558c87501262ac412e8ae795ce2212593c1e313821a82558c64715de2214558887a95c32b843bc4aef90f21bd437c8883156621fa014c46310ed000e001802915de2c9c04d886d0052103420c84170826220443c887110e618ec5298b18964f2c9c014800315df1894005800915dd2c9e43a802901d2024c5938881157a21e45508884964f00a40498875164b191c569841d10f229644394b23857214ca590c5ab0c3d2abe2d486b08b5b16b401e42118b9e14ea014c00304222c6c5578028938327043c94aaf849e03a45858227040e2aba58fc9c10fc100a609b80030422026c4368b1b00512c7655a887294d718ec21e870b8abe19f2014cb0b00522c7c44240298012002c06587530e3a1dec3a6872310ae00a443280090002218c3638b1d0d8a132c26180f30eb61c2c39c804b034a29aa58fc0e9044e2c7c114886e963f09dc1104b1d8052219400088630d8e1b1426584c3033a2b2258dc09b10da002c2068419082e104c440887910e221cc31d8b190dea1be4441887f047a078c3c8886b0e3207043d9829a963319245834b1789e22c562f186dc96270b3429c4b0b8016002406581e3160a1d3a108c09304222c2c1278875162319540fd49ef93de215a585c029026e0004431821103ca02a43a3870b0eb603c40018b0a961f156c33b4b0d8aaa19da585ca4b04521e4c570829496130d3c3614b078abe19da582c84d0f212c0e1db8a33071e21dc580c4d508092bbe0658a470e9d2ac62068ab115dd2bfe25484ad00792bf64f0877495f7210457cc80b0ea929fe3238a16842321b4074821114fe093c128822510dd2bde31d863495df21cc20e887910e2137c5774af58cee156443d4af38ac219da53fca7f10d92bc632386c710f612fc577c2cd08112bae3cd88590f612b7e1d1840515ab1404544421190ea0844206886d0006024c0f48ad515d62204574888515b72b6c56f4aed880a12fc11e80bb0d8d2b6e323863b142e19dc25f802d15b52ba656f864715612b5e38d883a95ab103443a800d00162b544418ae9110a2bac440864715ae21d456a8acf11052bae20f842110e621c45628aea8eb321143ac4aeb94620b3443d4ae9957a2204573c6ef10f12b565728ad511012b96206841f084221cc43c887107462952566c3a315992b8e41d8ae1907a1ed256fc87b10e6288c56ec41d10e12b6e3ba8ac295b31034433841f084221cc43c8871074618fc25583d107aa0ad4359812500792b5e3d887b30e461c6442b87df0d8e12fc50b840510e60e3c1d383b9090e21da56ac6f510f12b4e4388a2310f52b3656787b10e46215c36384bf080a2b16328887a94ab18fc52a4a8985720f42508ca11110608f414a8a890f652af6326841f10e62ac653d887894231bac43c421190da000c049800d00160024065874d0e9e1d5439187190e3e1e6c42b87910fbe2104108824f1562197c4408a110c8e221436381eb097e18ac50b8aa89423002c0ef864d10ce0034005862b03a20edc4378873142213c450b4ab1849e1d4438d87b50e9a1c8c42b81371562220c1278867005221940008863052a0a64117819b10de03c43ad870b0e72012c1a48a11110a2ae636383550d892ac63aa871f10821d4438d87b50e9a) (q (ReplayFast.packedGroup 6 0x2102577c8d111ba1a1403580690a8a2bb42c4858b0c3e2352576c69d010e214c574ca6107692b7656e8ae78a9a22b256ec8d10d0a2b74572c40d0c72236434e8ae190961c6456fc8390cb52b76468806b00d22b6e2c4858b11aa2b5430f4ad9847a1a8256ac54f11992b4e04381dc903b012c2e1873f100e207255fc18508c6118407580ef061a0c244f34ab1874a11ea557c38516412a0e19f833b0a6529c61d383a30975299e2e9853a948f12c401e4a3f859e2afa512c34105791f1e3e3894d085a25223e3c431088625ba3a9c5d30c391c7e033806b11822324216851c82fb05f402c85e3121905f638f854b02fa266238fc0590bc6253a38ec01701950dfe2ea837f0c391c4e222851c84170b2c29c417d8bc6016205fc86b005a1c7c438817d10ea105410580be82fb1d4c016886b0e3e21c42a6800110d2024c006800b0012198c41b8839107e1c8c38c871d10ae1f7c3bd87c702fa060451282e503360afc5188873076e28cc1c7862310ee102c25f84e9110a1b1c52b813d0e2528c62148a828ea71c7c438886b005a024c206841b10e60e8c203840506ce1d4a38fc86b005a082c38f8875146202fe005865f017e2ac441c887f10e61c643c881e3044e08f4441863f155d28c6016871f10ea21ac005840d08220f7c4398879017e21fc518865d14e220e43128a469463000443488670a8a0ae432085330b5600f404584ad07b51c7e5188873012600044348433005a21e417888770726299c435820b0cb20034005871f0cba02fc100883910fe1c641c387910fbe292c1dc886f090628fc26e8514946321ac0498a3105921d4a566c5570a75299e0008869086621ac016809310ce15142a4887f10f60b3443c85390812174c2e88a66959719845548ac588222ad2561c61f03561852560c85d15ae196a528c8290f8d082e105802d001618940ef87910e3220e432e886b0a9221fc5288878957f174429c420b805a082c005886b0cbe02fc41c887f0e321e440f1823d11061bdc43c4a9b8016072c54d420b805a082c43a841510e2104443983df10d629c42a2854910f621fc32082b90a66182429d4a71805a024c005865d106e20e4391871910ae1e440ef8a4b039621bc43681fb049e09dc5384a0b8b1214ca105c40d157e21cc10588788e3f00b4049800b0cba20e438c879103be072c0fc886c81c70394071811f0121082e04982f110ee21ac105802d0e3e282c32e420b90d6082c016471f872600b4006800b0fbe0ee424388830dee1c7a55fc40d01260e8c203840506ce21ac3a9c02d0126002c3a9865d10721c643c881df1496072c4378a3f10d9294637b86f114a12af615f85429563197c55a8aa994b620e238fc87f017f00242a481c10cba00ac0c0402d805a22040008869017e2ac4312800b0e3e077c3c887190eee2b0a38fc6250c46003400581df0f2e18e438f86770fc62aa205fc02d017e2202554c40d08822aa255bc7230fce0f9a559c6390cf92aae34e8a498f4a2122016c88114922ac40008869005a21d455586390cf6111c43c4aab801607f4436886b0396077c3c887970e321c7c3bb87e3158218e455586771563191443d4aab881a110458e4aa18b92277a016c00110d210d4323802d0c7219ea016c647000221a421a8093001607f4436886b0396077c3c787910e461c6442b8777158219dc3188405097e21e40168a57110929264408093149221e437a86f90dde220c43f88851566093c12e886d0c9207da53dc7190f222882539c09303f129260008869001607f4333867110da21ac0e581df0f1e1e44391871910ae1ddc3d98a49110a097436285b30a7621ea524c0090dda21fc0e0817703d21b9c524829294af09743634a1794760f9a3f5c83d0fd51f1642c87e6800707040c0400180062204000800b0f8a189454d47c5942e026c3e2886d0ca621ea529c36f0a351f1650b80031102000452988850016197c41c87190f221f7c55a887310f2078c5258227047a21bc441863f0dd61f12529c0031102285c000800b0012197c41b883910821c8c38c871f10ae1e443ef8755156a032c43981e3051608f43638883098618fc43b8a3d874a18d250bc0031102000432f8a170c4a002c5314a1790ea000c44080010126285c43686551479292611e8882947b002c004865f1072210438c871f0f221d540f181df01960a2c3158a7310f1285e00581cb03be1e4438c88390002000c55547538a9a1d4a400c34d16111df616683028ee321144004753949221ea3a0c8090e2f012c38b874080070004001809b01321dc405f86250016077c3a987970e3e1f8c55a877c8f9308d410a47718006026c04c800101261dc43a9800b10f210e44398ab50fc61c7c3cb81e3044e08f4114888310de18dc3e2c86704461ac4359811d0eff0d1401e477d947a21ca3a9c86d0ea6002c43c877d0c7618dc43988830efe2ad23bec1590c92003400580090cee2c642a2887110d62afc0c087770efa1c6438f87910fbe1f240f182e9047a0dbc441851f090612ac1dd88728f87292c43747538012002c06587530e3a1f1c3bd886d0c921f0c44186370cee2c642a2887110d628940be8181036a1c4a3b8c86d10f21bd437c86ef110621fc44286490ee22aca3e1c23d1615000e04988750006191c05f8879085a00b4442868d10ee0bc61d38b00817f) (ReplayFast.packedGroup 6 0x7044564323918a0e64206883710b21f9c1f483e7107221343fa884b110e016c433848311ba1a1c34e86a108c2118c191810703260a8c03889e6975315244564ba7802e22b25cac5510cf12cc62d48b3094cb01ac034854514c92e362a68662945b15142a388cd145a23524e1cb8d0d9e0ee42418039006e23744e188c5097212ec343850f0dde1bc446c88d515de19745ca8547119a230445c8ba38746272a4e1cb8d0da61b3c5d186ef0de2125c46c88d5138622f25d2c6850b161a724e1c8dd090600e401b863514e211ac46085870822234432f868513852e8e5c686cf007200dc51e84bc971b087c3558b55806e0932234c64d08090ee65c6846911b2190c1dc863b119210e42808b5497430e645a2471b8c460fa238ccb7d0d4113de38d879303b511a627b88c1077211a4425871910722e5632f865d082a15145d088b888d32e5446e848315b2120c5ca88dd0d0a1a1c46888c508d22e8c352c23d0d492e8e2c48584954f1a245534ba180d6019415c8305173f103432f4b9b8b9e23325cac4f70772014402684a1095613d24f2c00713ca1d8a5c6c4f70772014402684f9092e13ea391c68300d601a45c685450cba20dc41c87230e32215c42586c30d3a16cc2c4861a971b1a0c035806917292df642a879903b513de5c68b7d09ee12fc2418b9a973b215c42c88209737237445888e10d06295c5ccc8570e46212456c4b9794921a825cac61f0c3a16242d98b938d3a29243614b8d877219045c683b8972308bc45a4b8f8c762e3632a8ae49717019c03280af171307f407244f78772014402684a1095613da5c3c9f30f652e1603282b905f92e0e0e581da9703089c2c486b096ff093c30085b30dbd28c60578a3096fb00dc01c84df09d212e41dc863f0c9a2b961d18634877300e401b8ae50772137c27484b687730ee44644b7b8caa18d25bcc6510c692dde11088b4966f1a2c59b4b758b661b0a5b9c5a30b092dc616688cc96d701ac0328b5f859a1564218830287732d7c57284fd0a020ee446c8b6b11992dbe0f5885d16db20f43cf4b6b8c6e191c52043b9877223825b4c3b514db29b43ef4b67883e2ba25b2c68d0fe620b442b84610c5a1b0c18385710b662d921dccae509aa231434688bd0726140427e8b5f097e120c035806907721c8c3f9885708c6118436186c701d20c1c2d9824f04ae22d411086ad0c3623542da8b658afe23421dcc83716c220dc3ee806b00ce019432e865f0a8a106c45c8303060a0ffc15480df00f20ee25b1c41f0cbd2d8632f841f11512d7e5728039006e12f426a84ba95cb2b9446440dd840203725acc7ef10161e825a7c3e7140a0eca572c4fd15c92d0e04388a895cb22f44608b4f11b22b9425f8483168622a45ac8b5d91822d6e208865e96b310445abc8390e321f7c3c84b4388220e44035806700ca037c03c88ad166a1f743ef87230e321f9c41c83e70cc20afc2a2854d16852d3e57288c1117a12fc241806700ca00dc4648501169e0e442098087166a1f7439187e7168a22c4324863916ab19dc5a9c55111992d460e0817e969f22a45a5c09101bd2b9604988bd11820e4425f848300d601945a588d908220fa43f387230fba20dc1d982a90cc215141828ae49697013405a806700ca00dc5a581fd169b02440734b4b809a02da5a4c7c5106d2d1e026803701fd2d1604d83e896870c0c45c4b41809a02d259ccb3903b92cfe0e08600967b136428d4b3b87220eca59cc7c50f1d2cde2da86c2966b0e441da4b3389361aca598c6e90d6105ce3268172965f1ba435747b9852a1c8639087b8965b07440f64b2b84a207b2594c5b30a71020e0ae808301891c26423870893db27b40254b25857e0faa590c1cb03d92c7604181dc955b021c5564b1b84520a5258cc1cd0452076a516c06b00d21ba45164b0b843e22d2292c63d0a491cae3958034961312fc28d4b0391c216d446a45258a4a2322580c24f043d2bd611e86a114da212a4e1c58b138620ea577c83915b71c644258ad8938f22a43c8c3910cd7021c1da452591ba1034292866b11b2271c460842f084622a445e80870cbe234434288390e321e443ef884b047a2b640ee862b07620eda4e3c70715b61514292866b11b2141457788d111ba1a14206888710ce01ac034805b160222e42a388d50de2238432f883710722bd439187190b1216442c988571096186456c85b309221b0c36280350996133412f89c70e592c061c883ab0a4a19ac46c850515de103422288a90cbe22f441c87190fbe1e4446e8087076a2bd434d81e295b7149433588d9081a196c41c87191096141457788d111ba1a1431880510072190445e8adb15b10ec61d881e295eb190445e88390e32212c46886850c62014401c869d15b7121c462831908f11496292863911b114962928adb11822bc62158ae595ce22e256dc5250c8222f42a28aef00d6019c28d84bf081a01941c88ae71172111445480870cbe20dc41c87230e321f9c3ef83e7076e0afc15482fe8a4b1494383c64111791c1638387048a4b2bbc03580670a3612fc46888dd0d0a10340348adb090e231426c88e10cb620dc39188570d8616cc2da88d50c36149430e4adb8d0a01ac0348adb15c92bbe46e840d007200dc24183c9117a12f4287863911b22b7445c842b088a2304454839115de2ba632d808715d2)))) (q (q (ReplayFast.packedGroup 6 0x197c41c884d10961a7439dc5890e751e6e4588add11c22374341875511aa041c1d383b900d601a401b8039090623343288bcb117a12f428784050802024c166825d1172106c32f8839107620dc426883d10b2212c42e879b0d3a2ef42c48bc897972eec0834bc98b66153c30c4bc7909e2f165b681ec8f471eec3d14add820e2f0446e8bc50c9a041c3aa88d5074e0ee4035806709061bc428e872d0856172445c8add0c692f1601b8039097a1904083864d14211d5608387551777125c4644755820e2f043aa4ba78d161b12574c3a7141d1d5645e8755081a00dc01c848311ba12f4215842f117222a42a3865b107221344258ae90c462b623aac75511992c062d985808eab2c041dc8107074e195420280af1152024c2008bbb059a22e421086631082202c3aa86350c8222f40438ba7018d2c065e188dd17760ee42418bc5119a197441c8837109a2164425879b174a2344328809311622f1c47086830d42089c55381cb116a2c040f64bc78bb21b941278b20978b041c1d383b9080a1944466446f88de08825e1c1071783126c4644bbf8caa283a5dec1ed0c4a1b125ddc54716ee22e25d1c65117452ee637485cf0c961b72586c2d70605270e52786c28f3f2eb436346a78c8a2c32106c0df1151041e08383b900d6019c01b80390906083446e84b90976147432089c3020e083401b80390976231446e86870d4e0ee42418bb7119a236446e83a30ca2100416688b9080a024c56c884f107a1e7c41d865f084222a405788b104ba2c825dbc3a30c82191c31a4bb5849e07d25d9c5ed0a752e66424885910ae097436285b3119a2dd62a8853a96e3108433146a7877201ac0838067006e00e410684b90a3a12ec32088dd09061a9c4e1c8e10dde1bc44e188d911aa22d43bd8aa716ab286c42746a7841a2d543534a1b907a20ec32e4a178abe1efa3e6c6530a711dee2a285470f7e22e2353c8c1118a130c10688dd0d0e120c5cc88c511ba1a1c363824f04ae2c2a106c107077201ac033820d142e2352106c7cd0d4e1aac50d88d9020e2314241877b11722dd447088c9095622f410688c116e2154c4664bad949e19725b8c06b00ca2dc25bbc06b00ca15145b8cb7106050836208820d15c32ea432d420d89860e6441c883b106e213441e88590fea2174106477b820e0ee4035806715c2286c46c85470f9a1a9c355877b118a238434688c9095622f420d865b107620f442e8b770d8a29761278a5c96ef16d45b2c58111a12976026803704ae22d407f8220841b1a345b284630d8e03a4127820d16ed1f3608383b90f991efe03580650f7d1f3603580670f99209e41488269437041c1dc806b00ce1f3437a88c88ef7041c50d877b11b22eb452e863d009e01442f685eb0c961b9c5204bad8c7a013c02886a70b4617b42f5864b14811dee08383b900d6019c3bd86a70f991dee50d88d50b6618f408388c500d6019424188cd16ea23845d688bd07261dec1548bb3176222e418182bf059a230420884c3169d2ec62a38bb0976715142a988b91763106c5d7c65b0fbf2aa41d9477b8a6615142a988b9115a106c0e0865b107220fc42688290fbe209c3bd83b30c0a0b840c04bad895623225c0c55316452dd6083806700d60ee4570c8c90dd61472532c64d080129760288039062e161250dc107077201ac0338a1791921bdc28e47e38b5201ac03486f30ab6187a3eec2b911711f3628e88c8877b0e8c2004107918a0ee401b80391192143c08388c10e3e108c46c84bb0a1e120c21188bd085622e421783bd11511d6e3f18a5d03b90ef61c983bd11aa151c5b3473b8a9e187a39cc2570d891cb632686dc8db3285c361432381362d1412e8b5903d9041e08388d9119210e422388a9117a23141cc840d09060c8c470868d0986021c59a8b530fba21643f38857168a0f9c45882bf0c9223345ba853886472324287810711b210e41dc86430dc2093c22388a9117a10342418323116a09dc458809b010e072c59a81ed13c21f72191c40d0906021c59a87e310161e5c0ec4107918a232428783b9006e00e424181070986238419188bd09761b64458864f0dba1b841278277081a197c41f883b105220f441387b50e5a013c01b80510c7a2e6c2f585a304921ac2396c5b30b9e176446a8525175222b40e0860117020a4a36cc8c50986238426284c10732103432f8839106e213442c87df0f362cd41d988cd0c961b8412786d916411c8e4548547088a22e236cc88700b6219c04d806d1152111445c82ad039607ac003870d115a20d40b583c98e76012a1deca6516cd0c8e462810709862384464850f081a0ee424183c9077a10dc25588dd11720c8c36c86dd0c96233236cc6d90c690c8e3718b9b11aa0c3c46883218bb22332187c54715c22e92083c8c9118a0e64287840d110e016c433848306462384346865f107220ec41b884d107a21643ef884b0fea20bc42e87e708c2118c36186c707ce0fa40d38353027a0a8c038804b0e72211c3ad872d0f9a0c3c45e84ab11ba1c8c34e86a111aa041c50d430f966a0ecc082832101e20c3c10685710c592d0e2a785328647232446283990a1e10341dc84830cbe20e441f8837109a20a442c87df104e1f9c1f38323095622f459a83b31686111445c8a2d05b6233432586dd0b662e6c46a8bab0c092d0e5a188bc9757) (q (ReplayFast.packedGroup 6 0x1a243418944905f054c05a482d9322253421088f090530ad417e481390262642010c0650041206e46c803c902725bc20c88f0901b201c405893889470f5c09383d0893f127c251480b846a1a7a403c6870d1224da3fdc03b01f9128e251803c8feb18ec21e87f38ab219f23f7c25105251f5657582928f5f194c0fd401b80ba006a00cc05d0031007602e801c8037003c00d4019801e006200ec00f003900d63d780348ed71ebc3b5404b900e012a003c807000d1cc640d87308e2b206c38a471190361c42291c8350a451c3641a870c8e9320d43a44729906a1ca23e9c84710251f4642387fa8f07211c3c14781908a1e023a2c8450e891d8641e87608f9f213441747bb909a1fd23d3c84d0f4d1d0e42c87428e7b216439e47ab90b21fca0cac7bb032901de3dd80768f171eec3d547578f761d5a3c4c80b0fdd1cfe414873e8e6b20a439a462d906618b23b0c8310c591d0e416862c8a47203429143578faa0d5a39fc7d306ad1cf63e8835686631f3c19841958f16065239ac7890329050e3b0814280ef1d0c03b404b8e7e012a398c73d009500d639a80348e5f1cbc01a47158e6200d2003c715000d1c4638880068e1b1c340034abf8d262afa4dfc9bf132126f632c89bc850b154c1424acb88222b2a053c011014d070e03081c282bf017c0af49cf8d1e273a054c0110151029600880a482db004c0b6416f802605ba163c015058d0b1600a82c485670034159437580c60dd200dc00900350066004801886ef018c1bb401d80120072620c683139930fe34186c49567157c5594beb80d62faa3aac54f0ea92f6e31d8bda871301ac1c4438d80d60e321c5c06b0715071e03481c6838b01a40e241c980d207220b3c06702cd05a60338168964b0cd418c454183da18ac5928540987b10645a24c3b8252093261cc2cf0a8530de18a857e986b185c1af861e902320a44084c339866197a51fc651147d2c4e3288b128f2720f43c9480f909a203a619c84b107130c60a782208b43168401e4c2f82261a8239bc737009530b632684df0dc130ae12286a09853069c0d281ea8e6700d44038732984f130c612c39907cd308e3428c218b161a7a60fc6830d3d1c263848006983b01e40ee4c198b661b0460c4c1b8232024260cc3ed057e14f2425c84d10961a7a60bc3830a2d100e3198402982b089c0ed4ab38c8e10c45594c138c8e2aca608c58b12c520ee27486e48fcf0e644ae471b906e21643f3883b107a217438d86c2981f180434f8a911045303615b853293af089410f811b13ad302e1d284a10d662ac4604c4790236286401e4285859614fa141c28500a60a0a603c26f180b13343634c038ca614fa600c09b082e0faa5ffc90b131e265449c81c104ae0a4a5fec21f044609d407f4bfb84ea27a25fcc62517ef27d432f4a47895e291a5fac34b07cd2fce01d824897e3191c0fe80af03f12fbe0aa828697db190c376867697d70cfc1c44be983a209440f5482f905e18b25f3c5d704f21b7a579c64708622bca5f2c4f300b12f8e2d48b2e97c309fc3704bdf84fa01625eec1cd039624625edc3a3084e0f525ecc31908f91cde422873697af1c0c36e4bd58096029439e881b0e952f4e0e681da97931b9c42b4bb38396281a5ccc6830d39285e0e0860690c7192431a43c7878e2332429c08710a6298459a48578c861b723f0c64903f50f1e1e388c88eab01ac03485c710c519ae21e8a16878f15441e381070c8a1c7c1dc806b00ca120c24d849711ba22f41c88bb311c21a0c33588b908860c1415486390cfa2b64427883d0fc20ecc20988a903fa2e64458466b8e3e0ee41e381071766238424d88dd0d06125c45e83910aa219141ee805109060b642078bc90b6618e45e9850f0cfa2b644278849107a21643f088570cd61b14454825d0ea92f4e341806b00ce147422388a90cd61f8441e884f15b12f4634e8b1f07652f3e41e87e0979319145e1c2d10a712ece32286ef15bb176436e43c78aa20f1c3228bc317662b7437c88c897670ee40358067006e00e428e86770c7612f256ec10715ba19145e18039009e00dc02883ab097a1bbc5d943c78aa20f1c28788c88a4b16c429943c79786149401c8bc90b6200dc01c83c7097a110c57b43c7878e14ca5e6c44305a12f2646888dd0d0a103438f810709061cec4648497088e22f44548aed87222bb25ddc2d10a7d1d560fe88b08ea320f43a8471f820e23043aa88d90e3e0e9c32386370c692e2e3238a1095ef0af4299471f8e3e1d5446c88c1006e00e4213842d09791c7e083875511b2230432383a715ee1c7a593c1c105311c7e1dc88c10eaa23643238107074e1014049871f116223740358067006e00e424184bd0a3a1bbc470868304ba072c5e38ad88e3f2374460875511b2041c1dc84831192125c216871f117a2e2c37788a911c21a0c578c23d010e2c9a577c84f0f3720f43c981e28eab23041dc803700722f0c3aa8aef0f36196c57884bd119a22b42a688b9174710945d14af1877201ac0338bbb15e214725ddc107092e22f432a83a70772143c20280af16c12bbe32a8107074e0ee42068405015e22a420f8add9192125c45e479b91ba2b74470868309062bba3aac8cd020e2eec3aa473b80d601a439d47558f362b7447088dd0d061d5446a83b900d601a403380370072120c25e851d081a) (ReplayFast.packedGroup 6 0x65441882571593231c43c8899039a08d4676884f10921e4c52287a503ba085436286c7157204140378cdf02762b22677cac701e533b60e68235154e1a7c1978a4d0ffa0424089821519d70774674c7930f511ff624987150ff92a6e54d886c949b0734526407587da0f9c03a80a499cf1e4c0f04ce580f22f6a671c56f0315000600580090002031a670c733102a1662651c655194533763cb8af9018d33562c48580951319045444231839a08c40ee871500de1d7c0794cd3953208c2648c995032a0814418825719aa334c0e6823519ba1b1c42e885b0f261fac54887a703ba2a9c10a8087075a0ebc09b88f10c720fa4648896e99bb073411a813b099a08544b787a90f26077404388f10c723242669c45519ba231c43c81cd046a337c66986c499bf073411a81a1042631dc3d44cdd918e21e444c845519b1336e04081e099b3073411a8cd71572334e42e885b0f262a443d38ca904622a9c10a848f19a61d663ac872a99af073411a87310e6e1d7c66b8aa70d3e123c248872b149b08c40c78a4d0f1d335e0e6884f10921e4c5228cd3042933560e6823519aa20e441b8a910f4e1e9434f82130d8a16242b585b30b02263266ac991121623241d5865d0cbe26fc2a2854d0a92107c1d3898b129a263c4788651197228fc58980ad0ba60162669c1cd1952077404080f299a30e5c04083b49457132c5154ccf86a60f9a666c235199720e45828bd299932a9c663c84f198b1e4c51042af8e6e0abc4e240cb810a032a605c55716250abe39582af0e1106560ca81cd132a264c464868f198a257c1d284a10c7e1f1c3598abf1322089c25f884518162172662c9951987242c4638879113211541148cc117a5315e3248c56998308a412b868f039a1e3c3cb8b05148a1e9453087b3042a084c36286c7052a0a4c09d81a106aa040c0dd8737138a1c5c3b1872b158e20240af80f3099e021c209839d166a0cac1db4cbf931e16d44c64b0788922c1a65ec39112f532ee128892e98c3191c21a8c60997310cc1668406996f01740308180996b03a423d421983420862659c39701022da2157c395055e0eca62ac1ed185231540534ca18caa32823c2c0f30f0a062a540c647150132c650986b2995f112462e4cad872a14843b04cab87220fa2654c1cd0466325604481dc9917005c0bf4c6f8a9e3232635c01705d1302e3c98ad703ba197c03c840d07a930260d08ac8957f1acc604847a8f8f18dc25086b30d5e0e9460585a30b5e00f408d812508fe0f642b6c36316490a8655f821483b3049412441b3859a300a0cacc6b18de264c48581d9132206543cc88430cba15340d9894c832b1ef44af897d132a07342b6819503be25f426484c712be0e4c46388791132073404082a1083625343e3885d0366197441c86b9131a322c2a9898a8d7313242638c9f0d711f1e56b865d036715140d9898a8543231c43c8899039a197c41c883714b61f3c3d283b305421ae44c68c15041d1ae63848c95138906560e681df0f7a257c4be890b0ada2654422895f010202244be8393118e21e444c81cd10ba216c56b87610f76197423184610a8a03b40ca8c8b131915b648582310c7a231c43c8899132a07341028483090a12244f586b9106e210c3e387a50e42131c264856d138a263464ac2690b821b1235cc4830c7a197432f8549075e263c0ee85a90d711f1e4638899132a081441b88430f4a1c8436386c30ada09ac134898d0b7e2712153c5c70a710766635895f12fa0e4c4858993132a31bc1ee87bd040a191c31b8c9111e2021c15381d90f1e1e5c58287a514c22be43d983b7076a0aa4241856d131a262c2a886770a661f1c2d48017131e031c2da80930d8a273c12781fb12453246323843519212afe3c588608adb1acc35782270b3e2ffa153c40d083a19dc2af894c841f18f41074231839a32520d9c65114690656153885b0f76218455f8309061615b438487050e56271411881b303290e861d0870c994f18ec21386470ced324e465889b13d931ae6378c9318d612fc4858ca71746262a653c991193a2532652cc6d0cb9328e1d18429194302bc2024c9f8a420e7c3e74c6b98d6265264ecc6d1937153432e49c39386197264cca830711325e4898c811351325611881da992731bc32084270c8e324633b8c8f8aa2262a35cc2270d712ade55b8836991b194c29d47f78f521fdc55f8212991718f42d186af0d6214cc1a08129096d3226322853e990f28ec3614c858e422182641c6410b462a7c3574c7998f21b1a640c1c1052531fe2a8855f129d31f642e8793163131ee13381ec98f3217463bc79317a531d61b482d098e71544322853898df31bc4ca4c718cbe31b6636883898df3134635c7bd18d631b65828b1898d7216c4224c69836e1812633c26b04d227b2632c64918c131763228c5c98c719242208c6183fa19ea62fc0ef13cd31762ac8676918b231402c4c5b839a1f3a62ccc5101e1315e0fe86788f7b1a3c34a898885670acc38287bc98ab1d241e44c5392e617644b84c51958e2712627c68f0d1a24da626c99512fa130c4b74c4b83a207aa624c35d06ce0c0a623c251045e0a4a622c017030116862d085809887155c29c48598d121a1449e484d86ce0b5a423c6870d0a260241ec83d108b095c363483d94ae246241ac2670d8d20ce02984f89063))) (q (ReplayFast.packedGroup 6 0x227c43f88d3045211742238439085a23dc4b2897515a6130c660445d8452095c469889f0c6e1bd425f868f039a08146bd8983098e132458c878f160a29143d287b304260854362829308ba06840dd8743138a15cc3c14d7b893614643598121049135e61d2849707a935de3a084ce948319145204d7586c20b42688c09513cd09ae347826b122a244412b8c7d0d8a16cc2da8d109ae71f5c1ba4c9d80f20eda135c26b193935c603180610c0935be033806b0e3e146a134c68f04d216f43624d65872635926b6c2b105c535ae6b5806700d60ee428f4d638c7e12ac6aac3a307a909ae698826b1356358c6aa426b84d631e26b5c06700d614726b4c62f0c6210026b3c01500220faa6b2c46708c203bc075848513cd327664e8d65178b095c5e24d659aa6358e421872119a532764d48c9d12a5358605787ae80eb105403a4d5f8ca6150a6aec68f04ae2efc64286c684d709ac12b868f1aba1b1442e886115ae1c846a98c969abb16cc2da8d5b1aa627fc4d14d5b9086343e3908bbe978b325c5d1c2291a1d2c4e1d18a8884d712fc34781cd1352227c469825704522e8c47b826b0cba20e441b8843160a1e9c3d2872103ba08541098ab90d8a0a54085813b03423422135c4451352095c25f868f039a151463689990cbe09ac4ba865116260b342d984090d8a024c057885d178a24a2135c4c30822260c1358964974726a44cc8c6d0cbe2d8c20c8965174625d26acc087076d355e21b826b892e09aa4e5c42b1395325e1148c969aab26bc4d58d538a9219726a8c5530a75353e1b082d29a9b191429d4d4b846e35262cb869e99fb191467e4d478aae06ca6a2c55d1645350e2ab8d418ca629ba69fc5930d3d34f62a2853a9a7719445074d398866328269bc655033d34d60a580fc9a6714843864c15982a340a698c195132934ae1608d2299bf0e8c21283d097ff10a41ea4ac9936a11ea103c63f074a12841ea4195839a06543478207113221e4463890b17fe264c11a82571592257c69886c715721b1466f8d2b1a66213c42488550f2629143908ca9042a0a5409d8d099a12057a699c879118e2264553848719822882698c235039a217442d88610f262a443d3872119522a9c10a8295090e123c09782309593095c11a868f075634bc5648455189a33ac6644d2f84ae34b634782330d8d34ae11a81cd15a61e3c3cc8a4510aa0854553813b090e335a3b0c487091e124438a87330ebe1e1c0f08081075a03cc3b0804519c533ae0e6848308b22f6c10a807919d52ffe10286f30452343c5ff49c193820772694c4490e15349e1d183a51899349615c83d69a470e6c1f34d21837a165c3004d1f8a8a19f468ec6450c92249263cc25704521a3c63c470b8c721c2a68dc39107cd0b1e00b82c68fe711243f94b89815e10d45c442a5854a0b1268cc2571a2f08a40e082931a1f31dc3da42c798d60b9c15682c699fb156429d47f58c8a1fd2669c257177f08a46404a318c7610f42af82b9060a14cc180833f13c70d6c1c649bd874a18ec4fe40e78042039a416c43d15111bf66878478840f065410386970df91e062ce853284d70e945444233998a21720c5c7810315086632a8a30840f31f40e682071326242c4c88cff097e08cc4788219189a328c214892304ae262c1d18651174610144a680930a9a07b44f1865c843323c425f890b132607341028455105a10a413582190f321534421865c905b264c41681cd097e264c32f88390f4e0e94250847b01d21a3c67e482d89420e9431f89bc85570dcc2c685fe846712fc5df897d189a131c2648d171246099c4e7898b074602e44c888c710f222640e6865117462534416854d002e197c6698839107e20dc5828a5113c208cc61481ed138a024c04a89eb08161c2415f82ab05c9345e1d1863f16f52efe05c89910c7e07341d284a108f626d41ea83d9081a0aa432f883f106e29444f082b9129a11442a6801705ca0afc5df892304ce07b4049840b0ca2262a68ac7bb08cd344e2d98c6e9a2327fc4874d0f829e11fa686c6530c69342e2cf85809a131cc43b44cf98a9a005c67c4d07840607d2682c54d188933f612b8b1c99870f644dac1190119086625f89b50c7e08141d284a11562086423c49b5989a252c5d1897e84d718fc1d284a107a20f54558847900f2046407e833503ba015402682270632169c4e8421987a20f5419a89b4840f1a3c4c98991108a257c463887911321a3c0e68cc312fa313426384c91a0a33f4669865f040e20e424284590f4e27ac13589c504321b12682c68f0836253412b86c50b66262c35cc5531625081e1c988c710f2226434781cd0cbe32cc41c8b050f761ae44c685a317a616142c083070b66119410386c49987330c4af4c09839a077410a8213010204ec6044d038c7a168c35b4d01865e27aa3c1c78303152c761148214846707341198b1c99ff1a3c4224cfd8cbe28a46544cfb846e1a7c0c7821298d316f4634426b84d609a44e24cf990020d4c1734c7b83a231ea10bc0930f5d0756109821703aa03ca591c641164532462a7853a832b265464881cd032a08d4102883112fa095c510878f0f3229143d28855042a1b1c22c8aa699ef20e441b87a70f4a085422c86c699eb29243634c9199222652631c63b18c533ce09b807101e533c609e8133019132466488455040a) (q (ReplayFast.packedGroup 6 0x1aba70ec3eb06a20fa2062c3e91c3a0312728c561088619da727c44318b92aa655483b69c9b17742c04e4b8bb21b7a724c6e90dbd391e0a580b49c8b052c07f4e4389862cda720c63f0c6905c60648171053138fe05881fa9c770e6471d4e3d8362186271dc4c307d138e631d84390dde19ea71bc26113d938d634684c30d8d38ce37486e09c63110c1804e2f87220faa716c47906d615fa715c5df09da1b92714c133026a1b1a713c0af085e0bc2712c1670a39388e0e0823d181d388654887b28337068c0cd82929c3f0ab44f34e1d82b22c222a0cb6d0fd6150270dc4131689386624386870d41385e1c984870769385637c86a69bf7024c6fd4e138472076a03bc08100ed38462e487029c1f1a1c56c4adb95b61eca706c41b0cbd382e365816c9c1306b41444e07847a38160e5826a99eb1a0c24384c319ea3712701c23d052538060e5825b014607b264ac23b19292b8e32f8ae3052937fe26582c307cd37f611386b69bf7056406f4b1b84a22c6a6fcc5b5174d37de3638ab91aed37d611e89f48eb7021c209875b0f2137ce0ff867a9be3270434f4def8b7e1cda137c26f03da04fc3634ded80de03c26a4c2431a9137ae32f8de996920faa6f3c3a507b13796247869c9bc707b453eca7d03b9360e1c98d829bc318cc36e4ddf81f608926c1c0871b0537763a18836838f06ac0e34ddb8b76132c364410d853204341494dd98dd61b726ebc2e10775375619283271675374e08a8295021e042c59a4115822a044459a4dd1886610126e7c1b91852180236cc4cb0db1373626c86e09b9708d46194dc984da30a436247398d1e1ce26e3c5c7181537163418ad8986305546184dc389c628326e0c51b0cde145a3f7c1c10fdd2ce61c88413010e2ce45a2432388260c8a6dfc30113c60c126dec743109136ee1b1847e8a0f0534140416982d2059c28381470dc135562118d549b73169401e4db78ac20c126dac35b05ad36ce322899e9b631ac43578daf825200f26d6c247153e00f41a186ae9b5707040bc4d598722104c6ac4da9847a076a6d3c59d0b0136961c88413010e1d6c1db4da3870e0c0a6d0c3870a3d367e10f8d9d844a046c1264d9b823a088a6ccc5ff03ce19726cbc1c10a9218125e3c25d03962f1c6204d958482057414d4d9383da33b412d87369b2318a40ed42f7895618ec35786b305ee00f419f8d8f8a2a147c0a4816685ef048409282f69b1b09dc10f4d8b93b61a5449c4d898d12361e4ed89389b0b232402c4d2d802a27ac6964d83846a121c6c0c1dd14be0ed26bfc64d09e2178c3724d7b829602ca696c3511a3305044e24ced83da068c0f74ceb87360b041f5407b80f633760e781dc87c70f541eb812907c51a06294852d068d19fe33f862f0d013366092808c99af171c29d4cc186ce0b4a64bc421082e25da63cc2bb168531de26386c2949b126c0838a4694530e4c23147618dee1aca119c4ab092e261a053c0a70462244412b868f04661d8436285b30b6a243c66382350d1e335434f476190d622ac11a81cd10ba216c3c98a910f4e2a9c34f8d4b04261d8410a49f5883e021c3d8c65f0f1728a40ee4269882232aa119c9050466244c696890d198e191431d888b10d622ac13487b08467222c43588ab046a1a3c0e682330d8e1b143c5883916fa08d4347869f0bea197236cc5bb05861b623d8ca3d12111ea65a4865e84d713dc42e4231814e08c422e826a8f1708d434781cd15221e9c553869f1a9609a410a85950f0704243fe445d99a633143da426b9a5e095c469887f04d6331c11a868f154e1a7c2478491149a1ccc40a8599039a31dc150c68f0f52217422e426b998e2594469887f046a1a3c5538ced098633ac4ba402d801600240168a4319ba21a2118c0a71a6231e413582a104621e0c12b88d71142220411a81cd098609a44bb884f085e108c3c988f915a6259a118ccc70f06095c46b88a1110208d434781cd154e33b4248848f19821e3c569823111f2133421789768543095c135878311ae228444082a1198e09a626484c7046a1a3c0e68aa71a961164245848d042a27ac3c589c510c209a2150c26b0f06235c4508881046a07344c282a1109e21243c98cc103ba259c03c89f4854309ac3c188d7114222043478ced19821ec464b4231846a1a3c0e68cd904620a841344cc1846a1a3c0e68a450f4a08541348ab90276335a4f8ccad13e13186290870893eb19046bc4783846a15ae0e689f51aa51176109856b0d8909ae469887f113e08d434781cd04ae28843c78799148a1e9442a8213042a1b1455381a10276116466c8cec819b1e2c42a40a79a620814135845d122a244437a863718f212fc053842d0886241c2618cc11211029e25f86370dea222c455868f039a08146bd82570452242426384c90986241c0668905014e1e3c5828a450f4a1ecc10982690d8a0a4c4e285b5037e1e0a053c9070452095c44588ab0d1e07340ee8ca9010e02044718c6111fe34645b68c5503da1b1405388610e961c843988d7d83720a4a68cc2570f6a217414a82691a110bde31b86f509560f6c1ea851f0a3218cc1ae833b0cee0bdc1c5445d84d634c463c845d1a3226aa660c49b0d662fcc124811b024211f428d83590715117668c845c819b1bd42558d6314fe3304066851899831bd42558d630a32047c046445d839a) (ReplayFast.packedGroup 6 0x1f8c69186430752283a3f1c77b009e01443f185a30bda2d4c6a688cc961718dc357477b97a21c8e31e86ae8063019c5e8806b179612fc28b840d11aa00c445e843b1562108c45489c7106e1e944f087230b46340c58088a911822384027804d00a21ce445a821b016a16042f787af1162097404d8bbc8e470e9423c805100720c62018c06717a201ac5e584bf0a2e103447088d5009e014401888d10bda16d43bd86a91616271c391865a9617234434588370f4a1b1439c824f16151dee468877b116218f40338bd100d6145c02886b7044e2ddc41c8b0515ce22a42178445119a319e3298ba985a2150a3bdc5b504ba1dec3e9ca4f174d00c64708bd11a06089c2b2806700d612fc28b840d0d2e221c02d877b107220fc4218a5b160a209c3908ba915ce22a421788c1099a132c6338c6904be271439b87d30ec600c45d5829a80630a340af8601005e00c42cd4c69910e016c14982951ba606e46844c6789961334443805b0d8216f414a8dd31a1130663b1815e979723845e888d517962cdc46885a31a06089c3bd8839160a3064617cb010d85306631281da965301ac0338b290a2d2b9e04381e28ef7197c32e8ae7081a22a43bd8b6311792f4624d81069797217456b8b7711a92f062a48b3e96ef354c4564b418b6627fa594c4d500e62302573cae7118201cc20684450cc6151c45c4ae7885e29b445c8b770cb929b62a3865c938f2d8c33188bd0a8e10dc45c47bf96821eba014c9f5010e00a23a3c5f9052d1af60c882928a471bac359439d960a2a4412281e317f230ba136c04f009a014424388c909b22312106c58b17a106de2168d6a82ff230426f8d6e813f16cc2ec86010b162342039c8cd00e6104420a88bd013e22e208ac23d1be1027e2a987be80e729b445c820d0a8a198c41c884114b61e240398d2b1cfe027c35e4073822a221c433807300da1c341068545022a198c41b8073013e01b40bf409f822a024c032806700f2037c454820d0a8a198c41c8a5b1cfe120c5e58791117901ce10685450cc620dc41c8a5b138e08342a28115012623343318839160a153c46a888700ce0194027804d006e219c02887a5166e234404f870d0a460e7403980970e860774454868d0d06089c06f88c511ba02442508d02813f29b445c88cd041a153c46a83cd0f4a04540bf888700b6027c1e485bd04be1b220bfc88710ce1c243a38a6d11722334106854f11aa0f343d2826d115a151408a888700b6198c41f884315461c845738099002e0f242de81b70d92068c0bf4ae7814a04f40988b2684db2334106854f11aa151408a8a6d1172221c02d88670146028433188370f4a1f145738d2b079a09b44e44ae7841a1514331883914b60454049806500ce026c45480df00f2271e73f86bd89062f2c59a88bc84db09b42de86c8879b1f143d28dff0b76188c361420d94da233432f88370f4a083446e8683079a39fc36185b307ba0144168853c879b0454049865f1072120c0838a5b00ce01944648497117a2cd403c80df138d083632f88370f4a013c0268051041a168c2d488d111aa2cdc2618e7f17822312106c63d14da233408a80930cbe20dc3d28839160a296c1ee80510a660aa410688bd05a21af403c83cd0e3737f40f146bd809e01340288207118a041c34684c307aa1b0c3198b28841b019c0328391076e01e4043820c822b29b445c8ae70d7a306445e839114da22e4443805b009e01344338051107220dc38d8a5b15221e9426584c31cfe2314464848309360ecc46e82b10d061a743508c3f044e064c08a824f18ce2c2a35ecc19117a31a453688b90d7a2b9e573865a9d0b02dc07246bd8b660e44466804f009a014441c883714b62a443e283e91c760fac73f86bd118a0afc464848309360ecc46e82a90a721a743178a0a98332f2c60c4e838b12186260ccc69119a39fc74183e90c46197c41b871b0f4a30643634e8394da22e43c488411d032b9c32e4c698a8a14b463488bd0c822f2c1e88e7f071e0fa43c488410cb931a6466854f11aa22b42a28a6d1172221c02d804f009a219c02883910cb620e441f883714b62a4441387c507d238ec1f58e1d099a39fc46288c90906126c5d788dd05620b6c34186a10d3a064c08a89eb18d2271273fc06b00ce12fc28b88c894db233403580650aa61efc1818305117a0afc15487a9072201ac03383e7097e232428b848314da0eca725c64b1c951afe35f84d09cfb1c5c40f4e7b843e39e60d685809cef088c23a85849b5f104c3c84c59874618ec21383d087430d146d7439f873e0e82523ca471ce904e623384610272042462c4e758d661abc12385ac9ce70e4c20d8ade9ce31b1455c8e29033a2712737ca9115b208f45fc4dbb874a36ec5584e6b83ea07e40a880b49b6b0c146da83009a471bac40d4b3d837e27b2570c29d1a45206e035806716790ee61d58039006e206c7358051009a013c4628399077210341ee806b00ca113c45480871cde0bfc15483b714b620e45704e6f810e15143308839160a078c1138e6d8c7a1aca735c051009a013c4628399097e103415f83e70f1221045704e698d1a130c3614e67887e0232732c335062d398e08d80fc9cc312ac72fc6f70d5d2b7e3e78ade9cbb047407f4e5b839627da68cc34d1a31396632585429caf19442a14e55899a09843644e538dd6))))) (q (q (q (ReplayFast.packedGroup 6 0x1da440d83e70586214c09e81311756180434d829690a7192c01888dd110e016c0af87370372027c30086e50d36093c14b481b8a8e04fc1f284d106e20b9c3c8cd9700311cee2cb81bf0c010ec6034801d036e069437788d90de2235401888dd07622334456839100ce01942a481c10cb62da441f883700f2209c3e280df013e024c1f5844f857e39621d8c01d00d2069437788d90de2235401888dd0a0a111445c8547061e196c46888430e42233432585d90dca093c45681c11c0506de460842f02fd069603486ef11b21034208817f80d6019c460871f09be145a034c01d006223746b5817f081a111c222839111b222e40d2806911aa151c187865b11a220e454887bb119a00c446e804f009a014432585d90dba12fc26c88c50d0e118434e830717a101a656a8068834b00c446e806b00ce120c136851a80d301ac0348b9b0c39007645483b115da0694470801d036e22a4209803111ba01ac033804f009a01441e3851b103609b4462868710a62b621d8c83914b600740db88a9082601ac03383b10a36120c3c843b194b6069447088a9036e104c01888dd04da1e420d2c01d1ad606dc1ee803111ba0eac035806900ce1a0c0d288d50762146c25f873b0d8616cc30e855b0aba113a39dc01d034a235401888dd0d06216c54888cd0e7627321d8c1b7078e120c454841316ae2d8446c41a5915206dc2098391006223740d288d90cbe20dc3e28b4f0d061d043d288391522296c00e888700d6019c02d88670f2235242418491091e27ac28d89c5097e16f436141a58062237400e8d6b088622a446683ab010e2bbc31c855115ed00760db88a90062237400e88d90dde23840d288b10643021c11e81cb14fa1f8a0d2c01d11b21bbc4708321009a013c028803111ba0ec424388c5090622a432488cd010e2bbc01888dd0dde238437c80a7116a08f401b824d11aa22b40e0806b00ce162431c81a50b1619cc4688e770a2d2bbe11e8aef1881069601888dd0756154433e84431172152c57b8a6f181d05c62c58b64803b0c8401888dd0762123c2438491036e0e44454841300b6219c32f88371082210c3d289e10f8a2be4390801d1162026c5a283eb1c3a2d4c11f8035101205c4022825909a207c40d28c3e82e3016c44388670e661dcc4f58d2d138a07c40ad817102d92d4e32f88370f8a026c70e8b4500622374619865f10861c8441b87a500b6219c5a98191006a27ac4048b7109a2056c12d8ae296e3221c02d825d1ce20a525a9c88700b60a4c12c825d04b6032638b880909a100760db803111ba22a4209865f10861c8441b87c50cb20c841c8801d1c3a1d0404988e10de2193c46a8bab047a0a4c127820303ed00760db803111ba22a4209865f10861c844208af9106e1f1441f88270cb20c84026804f00a20ec424388c5091e1244241839107ba0eac035806700b6219c5a986f109b2235428b844f05b22e444f5872716e202640ad83e901920504593801c972308fc2cb8c3296e301340278051118a136401888dd110e016c3ec89c506ea06e45b88d9711592dc632785b3034e1b94149827717212d4e0db803111ba22a4209865f106e1e9432c83dd0756238437d8073089e2d4c35f8c3f1a8623325a9c659036e22a4209803111ba1bec19083b1091e124402d886713d608fc619859311a21d563aa88cc969f026426683e894570d5466747418f8a1e9451546bf910e016c12f826113890c86026804f00a200c446e83b1090e23140db83911152104c31286830d121a1447088b511a2136437788d916c620dc4f087c5145a1afc458864f06421b9235fc625110e016c35f43b1915200c446e83b10c4a1a0c47086ef1bea236235fc09b168a33b45038e1d02821d0435f4a2d849e09dc50388b0876306dc1c888a908260ec446a86f9145a2362576cb6311b10ec61d881b71152104c57688b9169e151432d855f11b12d3e0db83911152104c03580650cbe23641e384431cfe0c1418182a9057e2d3a576c3b1036e22a4209803111ba0eac16c877b11b218e45a98af715d92dae2a58003802e000a57bc0390b122bda1d8c1b71152104c5ab41b7915200c446e806b00ce013c026805111821c7c1d888d9085a06dc28b86ef09aa23844628b71083a22e45b588cc97a316242bf4bcb90ba216c5e78a9107661a74505c2a914152dc624380871b8a2c7e58f8e16876322a401888dd076218946fa4a5d806a20221d8c8a90062237420f865f10722c145488a5b047a00a41d88ad8945b021c5b4480b8d12202a4e3c23f05250ee61a683550bfd00c6035806717a20ee437a86f70dd6236446a8bcb11c212fc28b840d145a23042178423115222f44e38839106e2c143d2803116e21aa42d188d10b6a29745d34b718c7a2dc435b4b7f8b6a1ce25b8c22715cd28b61dc86f511b21bac37b8bcb11c2013c0268051098600c446247e384ba281a3bdc5470cb50ee63f188d9077223843bd806b00ce2f4428d84bf1ad610342d485a311aa23443b78b3687732f4473688cd0ef6089c3f188d90b1235ac2d488d5077210ec21b88a9117228b43258b7f16e10ee63bd85a911aa23343f188d902fe2f44691806b00ce146c2c48d6b081a0ee422288b9145a192c113866116ff20fc42188270e4222b40e08b7796fe0a4a507c1c105350ee61dc88bc8fc72f446b5842d0872) (q (ReplayFast.packedGroup 6 0x5fe11787ee82e7216c5488c40820f15446a6409f8aa2191433e406b874e05ca033c251165901960e581ee80b739f42e240518c96173c566404f972e1b12026c19103260a6a01cc66907a100c62cf86ae803b007445e8039117200c433588d88063019c04f806b003a22f401c88b9086e145c0268051006223845948b1309f500c601888dd00ce027c035801d117a00e445c84370a2e12fc032804f009a014439d84d9118a0e6402d82bf020e0c142a2865d107220dc58287c507ce0fbc20c80931152037c03c8aba820f007445e80390fb9016e035801d117a00e445c8437170900e602d88d9020e22a4210865f10722c1401c4171821e0a5201cc03111ba00e451088b4820f00c446e8039116a08bc3448107013e007445e806b00ce10ec28b84bf02fe213c42e869f0b12211447086f10da205c446a417f80b6074c46c405b807222d408386ef11c2095c033809f00d6007445e84390a2e12fc37c88d50062237434486c710c21c845df88ac8073016c47083c7003a22f41d8843b1152041c02d88e10dde236437888d50a8e1cec20a803111ba196c41b87c513c220e4407817f009e0134028838f074a231434386bf0da628b413b80390c5222c44688b45061e162c22b85748d7f007445e83a5168e08921d8c05b11c21cec08386ef11b21c1c04f801d117a01ac03385170f7e1b4436688d1007218d202dc067013e01ac00e88bd00b6236421c85170c761aec0268051076213ec1d286350c8a23321d8c067013e01ac00e88bd00b6236421c8517097e00c446e868302fe2f6c03c86c310ba1e4c1d8807311610ec600e8b8f1179016e01888dd0d0605fc04f801d117a01ac033805b1182108c28b84bf0d86074c42e4073847a072c0ee405b820e1aec01886590df617cc46e868302fe007445e888700b601cc20a843b1152197c41c88371082210c54887a515f21c843618c3f1caa132c261824f04be1afc39b87d10f1a219c1d886a1065e124c0178d950226043c38e81c290cf00c446e88370f4a30fc127868318660ec6113821e83a72b5c740417f820e0ec4468817f11b21bbc37c8b0282ff0ec4468809f00d6019c0e98517097e1efc460817f11c23a0400e88bd074600c446e8685106e1e9452b88b110a719045bd47bf80622374342810700e6105447086f111aa162c2a3865b0efb20e43aaca911399074e01888dd076223443428107081a197c41c8a9103a6238437888d50e8f162c4e641d38062237400e88bd087622a420684231182197c41b87c513c21e941d888d10d0a16cc16c80510b8216fc46681d318ce22c20e9c88700b6097460381d313890ec61d885b31b4d0ec600e88bd0b6600e41d888e1078f1c1c1e3473b803a22f4460842302fd00e60288039074a1c7e18b85868e0f007438343c793f623321d8c107013e007445e803100d6019c02680510d761bec46684390c76191428b83b1147a13ea1d8c01d15ca22f20e9c88710ce026c67581ed03a61c220d2c5891881041e01888dd00d6019c04f851b020e13644708683003a22f46b584230872236421d84bf081a197c41b87a50d8e093c4668a570f7e22c2083c01d117a35ac211806b00ce027c28d8051009a13ec21d88a9081a230402788c5073212fc21c88d90cbe20dc3e28b451162193c1f382bf119a0fa404985430db607ea04fc01d117a125c08340698d8e00de09e83e8803b00c446e806911c21a0c00e8037081a10bc22288c111720e440d2883915220a5c52d81b7013d0a5e12084910d41027e0d288430e42007401b842f118210341c8806911c200c446e8683106e1d043d2809f0172221c02d886707620f1c38a89eb0e6e1da435f815f187e067414c41a5852e069446c43c7847e1a0c41c8a910d3e164c2cb88d10eaa23521d8c01d006e10bc460840d00d2238414b88d9013e00c446e86830172016c43387630e56057c11f8b5b1866210c0c88721053506de24782b1076500de03488e1052e236401888dd0d0600741d5806b00ce019401b807311821c7c28b84bf036e295c45880af169506de14b81b711b1027e03488e104c200c446e8683052e236404f81b70d8d0a5e033801d088e00c446e83ab00d223841e3806b0a2e12fc341829703fa22c47038a56852f019c0328037169909b60fe867c836f217456b81a5919a2d7400e806b00ca10bc706865d117215143be409f80d2238400e804f009a014426684c911821c7c462842f165101a600e80b900622374035806700d21bc437788d511b206940db83910762120c2488487091e09b428b84451172151c32d883f106e210c41387c50e42233439d82691c3a027c0a0813517560a6204fc64b0d7600c446e885309a2027c3b886e5049e0a5a39dc8cd0c9601a40d2803111ba00740db86ef11b21bc446a80670762120c035826d0a2e111445c85470cb6210c39088370f8a20e4548848f09220e4405c805b10ce1cec2d98a2b0dca093c3a38853138e1c543b48ad582be0a6214bc03111ba016c43387630e56057c11f829690a7221c02d8867103706e459e4747849e028c09888b104ee22d4344822f0e8e1a7a39dc8cd00d2069401888dd003a06dc37788d90de2235403383b1090601ac1368517088a22e42a3865b10861c8441b87c5107e29444138487091e12441c886bb0172016c433873b0e561cbc38a87710e52) (ReplayFast.packedGroup 6 0x9f448f87ef120d3ace37086dd035a3acc433835f173e1452759c147173e1462758c56518a61602757c4ab1ca515ae1d180c1126a18c454f8eaf0e4615ac4ba8b2f0dee34c22b5c3a3018224d44838a9f0c623abc35b82270ad53abe2d4890712ea15246524ead8a863a9e29d855305a13a663198e978bca1b7a748c9dd0d6d39762728866818319641d183a512da22fc44a88751d2220e441b8a91160a1e940608e5d12f61a3475382271d32093c3628ab90d8e3a5c2d984c912f21a7c3508589065e12342c089730b2617044f64e998cb23a4441c8b05106e1e940608e5d1d323a9a755c6130a313a9e1d28ea7043e088c754c14d01fd3a9e1d183a512da25ec3468631043e093c36384bf1a4e291c57f89790446053408b8ea710ce09cc1d8891e9d4f0e8c31980570702145c21d80b5040607e41444e5d9d4e087c1d180c1074a3a9c7488839160a18c413b891f1cba3a545c1823d12f13a9e1d18e9110722c141138e9904ee2e0c48f4e9981823a6401e8ea58236089274cc3a311c225c2060c3a31d22210c390883f154620e45828a91074a25d474c897912da22fc43a89070a921a1c6a489cd038208f456c859503020a4c14d81e3091a1c5409980c11d3f1da40af4e999d320e8c74f896e9d47154c1054ea1848e00f274fc6310dd612ac74dc6b30d5e091c4ee4e99874625d474888370f4a25ec74c89730b6a3a6c5d34e9d861227b274dc24f07460e94319821f044a046c07f814b04ba07ec48f4e99874625ec1d2896d0d1a3a4441b87a50c6618c474c824f0d8a16cc2c3858112e216946a185429d33087c11289d7044e046c07f8db900aa014c0a585850bde39943d78533123e151472d4e97874618c4523896e9d2b1ba473a4a478dee291a748c65d0a8a0e8c4b886330a7e14ec1b482d11d2222c410f8225120e046c6a9886512e93a4612783a31d22247c32e89710a8a0e944b686330a7614fc2d989e904f605344bd868d0d8a21743c982231d27089c5c14e91874619744b885450c66300c29d8bfb074625c41d287af1d1f087c746c2251d17046c722481d8296089235ec6c5157220721d0c1930d79007600e83a0948f00745234e75803a39d26d6c01d1b59277600e89dc9b7300746dc4db1803a36c21f1c01d07c50bde00e82f6957f007455f4cb1803a32c23e3c01d0f8d320e00e8c828b4300742d04a9f803a2a7a432c01d10c92fee00e8bfa8b5b00742d6417d803a05f250ac01d142927a600e89e8807b007401e45a7803a169a4fcc01d13f13976111814d1cb93a2631e8639135d37761c88ddd16b5127e00e849e88530e8c21483d69d0f104432d49d98746193454e84df084602c4372840106d2219c4ec8225023603fa501c6f1185913ce00e8a0280b3007427984f100b13a0600e8a9f0b6139fe20d877a9cfb09744d64e778c661dfa737c5190a3a0cf41c5410982121972736c01d09be30b4396827b13d202cc2044af38df22bca17dce211015007e00e855905fe0bec224801e97bf007436f86dd11aa05545ef4e598cbe38e6128810894270074123821b007a284c189847c960f007432981f90a7e2c1c29d4e2784fa219a6fec27d03f537b63318dcb8a9224326c1c3651adf0e9c240806b08f235ae08e8d3494f310b453c4aff803a2bfa6b2c25d0d91358e6a589b30d0e26226a5c6830d1a261a3bfc01d05722a2429984a30efd350e1b083169a470074189803d093a03dc23d4d198bca1b9267dc5190a3610ac1c54cf7823e059a667c155199d338e2438b98999f053423d4cb981f2088a64fc01d1425324e1178e18831708fc0df82928213210c390883713c220e43d38a910d1208bc0e88aa710162374625821504260cbc084858b0e56066c0c54c7988ca118409d8dec98d3138c633c5d50db92f960b1851c97b7007400f4bd190b6273a5d5c38b0a292e4e3418b9297371ce4524880a971f10b42004b858c5e14ea5c0c4cd0d8e04f41f749d5803a0c4c4ea4b7190162d965248cfe96c3158422182fa96bb0cdc18c4b5782a20a025a9c631169f120423c811d01f92d3600e86e1160e1b725a5c95f090e25f25a3c35906660e3259ec0ad0809275e00e89d6967304941264b2984fa2ca2596c5df0db92ca62f086de962f06b42f540c583960e4404d80870826281c3ce87a114b62be43c483b50906031253eca7d140d2c4e3778c2d003a18c4321842d09be101436e8d69160f05444f44b03803a09fc5ef4af781621012577c01d17c92bb634a8d64814f1aec0534ae183962ce2470c64111c117a600e81190079179e2f380570bd10b1e20e82c68053107c01442318d7608c2566c68f19ed0836342820c95771a246e54a418d1233ea0cac6bb032928b60e68d82944321ec64948e18b5631e246ec6891a9523663488c9e91ab193458b48d188222cd2466c0631a3123263288cb88fe719143f948c18c722c1a41ac68f106922f63218e389173176472c48b58caa389a458c641170122b631c8a409153108c6b148878c8636ca0c7c18f19c5082e1058867803a0162422c92d0c6e24aa00ec01d11911f9632786348fbb1d5c3f247d18c9207f469447bf8a8a14ca39dc79307611c1e73788388d7f17642c044578c9e115a335cae1056519a63c98da888af09dc0fa43c7875218d21d8c1cb1b510c3e41c8a910d49074e34482351be1))) (q (ReplayFast.packedGroup 6 0x135423c4f8d83ea033c0fd4c979f1a325c20c89489f83095c4984c6b821e0a6a024c04918d53efe2c586009f7b0c9c6354fbb814e24fa7dcc0a7127932ee65d89449f6f095c49d4fb582a6052c23e4cbd997a25aa716c3151c593ece18a84d708f13ec64b88b4511e52ab64af896f155a23c27d7cf6712ee259c20988f89ecf3d9c4ad841911d5283e507890c9f5b241c50789749f57162c55d4fa98c6607ea7d3ce5912453e9612889289f47094448e4fa19552044c5d74f9f83a224aa3c5c78b0cb920d649d883512493e764bc8969155a23ea7cdc0530bdd1eb632587ac9f3318bc0fd4f9789aa0ef27cac25d12313e4e23c8f8f08fd3e46133891c9f1f053c79e4f8d91da10544744f8b84ae250a7c4c25712793e1e4cc85b5132d0db626b836c9f0b19442004f838b2217045104f819af6100a7bfc4e91e6227a43964f7d92f224b45d988fa9e6313a47984f7b82a2219a7bcc9270b1624a27bbc6cf0c693086610897a819b1a2411780cd154d3dd655389409ee72b4c47e4f71893a00f27b7c969072225e27b6c933014e25aa7b5c9350136239a7b4c1ad0db93d9e20f841111d93d964898efd1351033606682129daf06b476b4f639a06091c01e83350b093d8670389289e8b25044d189af1e8a26a2150c93b039a08d4150880a9ebf029c49d4ef5839a3bd27aec94513663d4c4054bc592822f144d84f559eaa250a7adc4150822251a7acc33505793d5e4a189b31eab08c448a48699282073410a4001800221a27a9c9a70b1626b258ec1cd16393d4669889449e9f25ac4a288fd136207346fa4f4d80ae0a027a5cf4b0d1e1a2c49e4f4b928a1a4c4d34f4990b2250c34989a49e8f254420d896287eb0fd41684f458b16202a795c27904f6219a792cf251e553d0e418868f12853d064a0893313ea239a795cf2b13650996132896a9e7f05540a6847c9e7b046407e4f3b9a6224e279cc9bb13211f260e687c89e6f24345df893a95532aa432d4f3592ca0e444ba4f338c9e2f5a798c3a714c93cbe49a839112653cb6276847c9e571a0c34589a49e531bc428a4f278d8a3c963418685134d3c8e2f3836c95832b043634f218e021aba78fc96f12be3c7620988f0962b192c58a4f1b86760af278cc0c115113c5e32884069e2b03e40928222903b054440e4f13829602da788c99d090e25fa132c411132a13544bd426384c609944e24f0f874a36ec592847e9e1b10ec47e47b187b20f4403c840d0f613c2e25083a50c8232c439185a313ba046c0928dbb08fe2c941ec4f098b9617344334713870e1c4a783c4370efd1eb62ec86e484e31eb41384c5f81d6317a782c5cf19213c0e2a785389e0307045c34eff84fe13943724efd8b16388a3bfc6410aa61dfa77dce21177d3bde0fd80af04052f7e4858549131d1b5677b8bdf0daa1b440fd83ff0a852f7e5ef8ef709e217945774ef79dee1b9477ccebd0f5d3bde13e827f1d953bd611a880b1de7033410a4ef181f6219a777c0af085e100c616872d04fe27a2776c27f10cd3bae11e87189c93175c72445018a0a14041e84ee989c63762773caff07aa3b0c0464ebd81623af2772c41f083623a271fc27f1c7d2bb61568aec9dc7008406f4ee1859e3b7e139827510cd3b7628f84dd07153b6e093808c9db33b446484ed78352186a76ac36b02aa06b443340cb82ba032a769c5dd0bb6219a768c5d10ba6219a767c1c50c393b364328618981f07046074ecb90ce178c61c4ec98242059a65acaa7042a120c65a4ec797b60c0a762c03d05760f42761c03b023e0e2c28b4afb802e198c57d80c694eb005c53a4ec186b60b4275fc43b15fe0f5275ec5e30bca219a75dc2c908053ae613b86e49a47136c6914eb78c821dfa6f7c123007937a62e08dee9adb37546b647bf88220e446f48e8688132f9c3df86de8807100c2044eb5811600f24eac9d508f53ace1d28ab113ab275423c4d01862600f20c8c23d0d061ed4427885d1c060a546208ad9032239c40878d00970f2e1c1494eb183fa2f6a74cc647084e0ef2291c4ab0c7e148a725c6eb185931d63498691126d314e31f89dd0a4e04941ed4b0f887a15845f64acd8df22c3a2b5c5510a65084629d8c750a7d030662983a3042215ac4bc83a512da030449a8839152225ec11a81cd154e095c5664c53874608444bd80c1126a18cc32e854512e214ec2d98c5310921e9439c4c538cba0e8c629897512e218cc2a2853b0ba214fc168856b12f2030449a88b10b12202a629c5f3074608444bd80c11843029c49a47bf8baa219a1e0cbdb05f908461d18875117e030449a856b12f208441e086f112ea3084084891f16aa1efa084c251021130861d187ef8a92241a3dfc3a312e208441e086f112ea15ac4bc80c1126a08bc1d2896d0d2a1a7c610858912e6314c2bf8d5f116235d21e0c3a312dd08461d1896f074615ac4bc80c1126a08bc1d2896d0d2a18cc1e085890d3e213c42a8ad70e422bfc10889751d323acc4b984e312e2392c27287ee842319741d186330a8a08444b843c18c620e8c0608935074a25b434a856b12f23ac41e0822f09061a844278ad70f7e1972758ceb112e618cc74c89751d6a1b742e789709d6b138c27288670bae1b7c0d4861b070e0b442a189709d3308bc3198c21109e215456b87211d66138c27288670fde3a644b847ef90ce) (q (ReplayFast.packedGroup 6 0x28c4e2506380aa014c2f55061885e02ca82fc76502bd41766dc857d093a360a82dc24f190130de2ef8c36a0b33dc469184789b0703dc23e444d86d2360a1e0c44d0781415e38186e0a0ab190451e505385923cc2807c3150b0d2ac6544900f156140a608b9028a08b193c37081ad1dd93cd679a904512513bd63448ef4965f25a46d7897886f7266c0698b2f20a614a41bd505381a64134597c63d0b522cba828c145022e03f2826d04d1339413e1c28381063141362a28cab1275412e0a3828096bb11ec5ae84809b4f17246d350499632250a7fac6891fe9411e2cf8e789077193441d4cd595223354405502d8d2640b2822c1d10f9d410e2eb8866a08325a42088978881309dc32784089d73193c75c4a0d941a193c81fc05500ae175414086e2a07b09f436f503b8bae3bb281cc27913ad40de3278b28965f327c59750358262057a65cc5a713f232e2819c41f12bd316e3478c5aa063022c6bc4495806a1ffc24a502f960a2e0a816c1cd0e8540ae0e6875aa05303f423e501f874a407a813c229052540960e68934a047073449c501f8c7e0f42174c5cb203d006600c82e8954f2a9c49d502181f23dc411181210a35407e2e6886699bf18fc66f501d8d06213c0c88e3784be38da759c49f1d65406e00d8180a033017c0308298a02f021c0af4d878d1e361a0b8c8430e4220e4548824102e21a824e3c1bb138d38de14b8e36a02b0514809c11702cd40461c3842b0a29403e6f3843f13693b9677288eb0842251a778c931083624ca069c99f01a6266a0f0c73904ae343c43040d383c2034c77885450b46160432e85b31e4f20dc3d287391275034e79380d31de22f12806c721177e244a7bac73912653c9e0698ef10a8a3d2c32e88370f4a3edc30d4ce180aa136c5ec40d383c20a842d480d31e750a862d4849b0dee1c8a0f0c1e11de20a82655c23519961972607c22f181d078677881e11ebd27de793828c83c33bc40f082a1936625140e68235136215144fb41e19de23d0c150859d0be632ac0f089ae86ef1c5c3ed837683c325042b28257201a1e4c5808941039a08d446b88810d8a216c54887a703c23dd45208c1f02260cbc670500d90ba401658086c499573bc4150859d0a8a24ec32e8b0119553fd611a81cd042532ae12b8caa9eef08f43c5437785ca0b9c192837685431514778899f133a266c32e883915ae2a4449d899704ae0a82778c52901a51b3e7fc86831339186e7c386c488db3fd44d8437b8a5611b4069837b0c361bc44c5461b8c2609e410d8f2b038a3cb42ea83590c35184e802822486f714b41bd821f0446184c36780f90c6a00f423b834688db14ac2364c6789da319a236c0d31de230ec111821f08da3dda805c5d50dc53bc60698c3b06f7088c10f80f904f23cac01e81c50baa0dec30d40d381a63bc464f8d03048e402601e8f2186261612778c99f1336034c296863d20123e1c2f385450ac6327c79086b7044e091c0e4803d0cba0e0c41b8843068e1e9439083111de2093c5d389a11902243a804c0d30c7a291c4c54ef1844a06bc778500384de3152069c0d32006161418983150b0200f42f780f91cf20892801c0d31e4a400c4d889b3134e26b48048a910e8d40262a288390cb92aae55586c4a00f089410f900581f20932801c5451b3e266c127900281a7034c4cf4f8382aa0892069c99b01a617342e585451f053ef67b8847a9f0719742c085b31956093c678cddf10cd32ae41b87a5187e26722e6c5cd0b01172e18a85cb0afd2cd62c0858506ca17346918866851726d411240d3933e3e0c06984bf1e4a15742a28b350c82266c29685451e4a12fc59a8cab133a24344a7898b097e196c41b87a50d8e210457c83a50756115424b83d107b210ec03c88f3002e1c74678828a99570e9420689bb092e0f4259ac99b0cba20e441b8a5b15221e943e286c30d8e265c4ce894f12c23f544b881a70b7e0e4465581b7027a2cd42488a211a7f090c69f4b35966a1a84044824314413e0e06984d513153c9e4da849f07b10a3624f8ab08517005c4cb889b1196196c41b87a5107e2944551883915220574145828d1bd21fe4249832b1f790a36793828d03010a2e350869d03260a2c3628ab91f053fce7f9895e81a7034c4c550038cba2b5c8014eab862200f2069cf710a8a401c2a29005049e267c4cd8545201207d40fd820301a6034475550098cba2b5c7ee9002a00f18cc23d80f9049a087c12790059336197456b899f2007232c44d887b032226727b8c4991ee1400612b8cba81bb008406e4fff985a143c7984b8f8c8e2e3a7fec94f083625827fdc36b0bd92b864b2897512522b8447b4eab9d56145a74bc64b1d2d3fe67ee86c69fef1b1c7f88b371fbd3fd612e892a9fe7106c4a64ff194ae249a7f7c6430dc13fb632186ed17cd3fae493897315c223d27f4c6370d6d3f9e7c386c29fcb03e401e4fe384ba249a6d6c63f1b593f861b3836b0a8534ce69983c895972b2c4394fdf9cfa24a27eec25d12493f6e342874713313f6607d84db08f93f5e4b0841112e13f564a7841512e13ca626c8f289067015c4194f3d80aa3cf27e9cc9f0d5d3f462f088669f9f09444924dcd8c861bbc6e64b6596ca2a9a1f0c39107c20eca7e6c2d308053f2e41886a1045e37144a24fc9874e24d27e3c1811f8b005c0af4fc3874e) (ReplayFast.packedGroup 6 0x2d145ac906696cb266c0c7d0ab1316316c0c7893a9483126c37a85a316151e1e31c84430abe42da0c7c4d9031e40ac59447838b46269a0c7c6290c42136426b84db097e11543c1887b1196219c4cf899d032e3edc5b28b710d8e123c248885b15221e9c5208ff50e661e1c0c750b99586219a62dd0ab1316136425f896112e224ec62d899ea16f221c33b50b58cee19fc32481fe9b43110c6d04ac38df215841c38ac28f07073445d887312d625a4114868f16ca095c5b88cff065e216c54887a70f052fae30e8beb0c2d42ce47e8b45125d42c62ce8e78a15f15842248beca15b0cfc1c650ab81fa266a854c85b0e71429e22281630a3142961aa834d0c05336e3958cdb0e09428604483b4a0ef08f483b46d58ca21b527b1c5a31ec50bde37a82f694fb072c53e4afb88422bea53ac54d14e935be2f28d6e80ef073c03b4d438bb2190c37786dd09b2138c36f815518e6219c2c38e790672350a604c355181138de3418e368fef1a443fb4cf9884233e27fbc6bb1fed39c60308e70819b07340664d6d881e35b21e6c4cb0799425631c8df285ef10e417b47478d0a1d1a847c63f1a192bee2a68afa94eb108453a432387220c8a761c1271d85039e69480e69cdb19347364db18c7a36c282ec4db20b9314e20d8b8c8d5b1ab46294ecb8c9e3b2a6b7c64f0a8527662748d6e872f09dc4ec41d3839a074a03bc39700ed0f8e32083e2a06310ec81850398bc240e2841c65303e93e5e2118f968f931a243e449cb8ca2272a834c64d1c7d3bbe26f8eee9d030d147404d198c96346273bc62f1ced29e63238a7896c30e1c5b05001840a400281dc4d920d1407e250901e9e8718ec8414c978cb2325a1fac36707e92c3e31d8b0e813f18e404f4cb18c7a32c2417c6bb1e850fee1fd882e9ebf017c030829a941b1ba43278a0d0dba40ec7194f518b521c8a2e5c59d0b9503f61e080fd212a3d7c7a886370dea126c5998b0b157e2fcc2d386330236048433b847d0a36110c18a838aa10b168c8504f5f81fa3d7c37a89391ebe03f437a90851a613ec67d889249ebf03f47a8863709362ccc5f9908f04913d4684290951ebe3d4284ac0fd205718dc379902aa123021c476508581fa1b9c31b908519623bcc84a86ad1b61421607e86370dce40ae77985a91b6103f607e86470c722842608c3390a65303e1a0853294fb021c53e40fd81fa26723cdc0870f3505f6324844704d903f607e817d21152ca6053899e82fb262c37786390782190c07e90850cee110c6e686dd035a09fc0be84470b662ca43448c0f12ea219c2ef8c109653190c36e85b3127e2ca449e89011e923bf2607c27f0dba424411786890b662c5c1af8365181e429480984832055404e28d901308f9429647b88f51dfa238a607cc0f12c9421631c83c10dde190c33b84431b9a1b740d690850502417485040fd931618e41e086f9214a03f462b893b10f6226c4658961133e4264479508d8b3a428207ec3c1214a425c37c863917ba24ec43d889b119625844cf8925045e094483b8191211a23cc3c98093088e077433b80791f7a111c01080df02ca058c07e4fbd8c663ef284cc2572131425e2219096a14b1be431c83c10c8637345f6867918ce111c58181fea14716cc30250a18a66427e7ac8584955b3c7c556509d9e9a1b9284dc8c103fd42360e8908ca13308bc0e69076a0cf074483350978df20e1c849cf710a291e0e520878304292d4e3188b5320f200ec19b80fd08f542360c88b6d165541de0438ce799ce064262dc39119fe316c42d43c1a0ee0f04846855b212642563738ef30c6e32c47f78bc91616168c4ee9079162e046c7965093993e41da848c5df1605423e08d812117b211f41ac851aa0fb18ec83e5077933a24ec83b8999078242340e68235121a262c6e6824f1e01423683b908b9ebe267a844c8250c0941f63218a3c9823241c77e8972981f304460747d58faa2a92594c6431fde1b74594827f20f9421e7dd89ac9f3701547cd4b2f965e23ea842c6431fde1b747a68b16a1070e9424b843907a1420628a907f86b20ccc1c54c0f8d12303c482507d8bbe219a83bc55b078131962238c64a0db103c20b88eaa09b0e9c82684049f233e44499504d8802353c6b54f378b461c8a799c41112c93bfe1d284a10c7e2afa779c5af094a1c8a6b5c4791ad612021e0c3c11335340623d847901ee34026f1c0a10102378a713c1d10d1208bc40582511de5196e3278f331dfe389c37243c1a09a0f0432d8c9f0c7a41d401d907920ee11f232dc0d320da18cc372824f074a0dec82683c120e60e9c4db85450cb6210c3908f37133141ee4cc8c81121941e61b28318a0db4134836863d08f641d483bc11b0a521ada83ac63d13ba092435b50738dd6126c834906320e618c43198b330dc2398c83a8b16a0e741a424d86eb20e541d61b2847ca0e711e455f83650c5e2c5c3704f4d80aa3d321e0d04d01a618f42d183c10936394a1e0d04d06f6168c069852d0c7a161418985810bc230dc2b18545168e41cc1d283a708ee11ac16b8d030d5e19741e082270da620e401e8b0510ce04840ab80ab17ba076a839d04d0b461614189906d20e3340c23d906f823600f2836cc9f209941ae318857d1ca541a624d86eb1bb237843178abe8eb31d64679506784a2281a3c2c293052a06640978784a0cb)))) (q (q (ReplayFast.packedGroup 6 0x32fe72688669823275c2ee886688df16d44b14333997e265205ac0fd0c8a18e450880fd0aa21914570863901fa1544322846f0dfe19e419988c103fe18e46ef80b488df03f42a8864515c211ba5c5c36506c214e2570c53b06d214fa237c0fd0aa218e4199846f0aa218e464f818f01f227742998aaf0d6d11be65c85a315c21aac237858495c3168c6818533155f0adc750433381fa15443228bba831f11f45ec8335182103f64c5818f09b203f46e6827b0c861bbc36e8aaf088e3cac1b2835f06652abe26c8dcd0c861bbc36e8f2b06be424a0c7c639031d29f61ad851c85ab191c2168acc831f2e2c0b9c659031e262c0b9844305aa1be42b083870cee192453e8aaf09b6051c28e4a7d931605cc16a86f9212e135c26d90b910ca3dc407c8a7d1b412abe7048aaf05110b567898e05049e262c570899d133e1a0c16a861b10b62a4472342d5849e0b5473c85891b7203e47de42d59e42093c144805501f617bc16a85891f7b088c1138c1f109e21543c987211706380c49481c111fd0b567b882d49e27262c0b98fbd1e26110c5ed8e0504e609d4127855f1fb23c944ce899f17b6186c42d8a911fb62e64241886709ae0df4181851706c2405423e4fdb90ba2f3c433837d060a0aa47ed858b12ca25d46ac88f69fb7258c4b98d5911e93f666da8867062a14bc2c24fbd8fa205ca789c4430dea126c35982471d420e0c6c74ed78722386a723cfdb132d38164c5900715c3126c85f4513a1b209320b9c65902e6063a286c6830d8e292460f44ff9c8e089216ac0fb0b023382027c683009d05ce4c5817305aa143426b84db09fe219c26d855b0df242d428185131c122abe0d4861c89ff262c28684db09ae0b540b9855b0df2111c33b908d0c66219c2898e0903521874557861709fe2194333c0f9063211fa289ca47200d143616a817313161be4333850d00ae0e0414485131ee2146c80a816714fb0484110450d931605cc33382d50a26156c52386f903fe219c85a86790c663ef407c88650a6609347ac821f08f2143476b45138042156c52386f9088e19dc3198fbd01f23c4c60d886501be14cc1268f59043e11e470482890352144c30e46678ab6262c37c805500a603ec7de86770cce3f642f8849d0a1a219430a46678f02377c7ac8a251e7d0b560b9898b0df21924632910505a911d61fd8fa885ab262c0b986f918ca156c87d82d500ae0e04767836506673dc480942d5931605cc87d86f918ca3b7c05ac6490c6a02d47d441738cb2063c4c58f7105aa12fc4c590bf02e6192486e81730c9218cc4c590bf05aa136c26b84bf1e42437c1c58475044a093c1448e79044616246dc82271e2a0484199896b12f624bc3338a7d11f9199e32484470a3e199c05b80e086671b3c42d8a91183e26720b9c98b217e0b5426d84bf1c0a441c8808f25133e3f9c42d8a91133a258419981730d362b846118fea82e705cc7f3510793160b54702910589ae18d41fd91039dbe3ea2702c98b217e0b5425f8e05220643764cf899d21ba216c5488c411c0e3de285fc6f5217e1aca881c4db09ae07f4433827303e938164c582d509b63814880c63508e611c42c38e09044938164c582d509ae218c23990d29b8314cc19c803c95571a0c55549d583962b4a16ac98b1fa60b54319864913aa267c4ce8f2506663f74880861b1ef21a6c70243339e4a0ccc7ee861a93ab262c472cf7113a90b564c58f7105a90cce42d8a9115b2267216ac98b1fa60ccc792863511ca093c16a899f1f0e267488086c51ec20db62c5899685ab262c16a85e71dbe370407c847706d944067c386c510b62a44620899c9b833f4c23e8f5906b20c4401e85b10a663704090822291cb262c7e9900686db0db41bc803c8667262c7b889d5066603e423b8db90b090cce4c58f2106663f4c23e83150716434c1128e09051239e41118db90242145c22388e4a1ff38a414a50fd83964382199c98b01f643f46ef81471ee23cfc6708fd90666370287ec98b1fa643ec87e805500a617bc07d88e5933e16041118589044e267460f884f0f262e0c48e879b11c93f6607d8fd919c23d6460850fd80aa262c223816321fa008487f815101be3b0c04850ff9316111c0b180fb02ae3dc47da85170666338287ec0551e420e2c7b88516a1f703ec87cc27504493f4e37a849b16663f4c1238ea1067e286428d85151fb2111c0b349ed90fa227446789eca1ef0d142d850f58c3e18540d581c49ceb1bcc7e98e7521e7129c2d650f18162219a877c1cb20ed43b6181830106760e32875c25d03d943a649c895f11e208a456940e3815e07f407150e7933224342a5894ea1bb3f7486e50e59af61202871c3a70802353c23c4cb999723f4a86fc58521be11fa5b7cb6f0d8943864e086a0a1bf03e46dc4f218b4a3c82863d0c710cd43767c386c8a1b740e48614c0d8b56303286cc03b0b61435e5c18924a01f177c80750d584ee275a715ce2b19e1434e76f8224a1a3070448b50cf84b206e414c50cd925a1f444ab50cb92b21f444974d858142019261bc5890b16263481c8c37217636123c0c6390ab61e02864c23d0f35431e27790c584f61b82861cf2b19e1430665890bf9de63a8285ec1b90c0142ee13d8ddea1571b1c361902b849e3fd62d989d698b703ec23d8c3b04451c2e221870a96e31a2434789b296b3) (q (ReplayFast.packedGroup 6 0x34d427947fba0aa0e2402b903d1e1625bc029864d17ae0e9c5a78b5d0ff641e27f0cbb91fc143ce582907d963224f282bc64d074e103469a8404a0ab2ba47858ea712e140f67858279207a175c41d896ea07b40f413c8f0b071225bc3269056a07b0e247c18f0b12e22ba63268ae89f4f3e9c49c501b964a37027f5c23d1cb53f862eb837b0dd23f8436e8de11fd53c2e785898a9fd706a4317861721e62afa7f0c5d70dd21b8a7cbc22b13d53c2e1ee8ea69dff070480d4ea78bca192c2a180571d4d399e2a8853e97ab00445ea4dfd8a922412680c5530a7932e6327903c89db070448a43898712262a274c8390f9e2c146c843898712192c27784ed0aa63f821c4c98b09da13a43258fea856b0e246d382b4968f014c3258fbd0f59298e68084808d9b173c2ab853c8ccf21946a244f38c9e37f2070c20101c10e262798d57071113ce1c482b9093e0e24279864114c513ce24f864109d2443427983a51bce3e4c4268b470d9a0e2483e8a3d0c9e379c03c83a507a210fc5ed82ff0a8a266c5ee8f770ccd2aee4ce8abb12751b3615a84a11ad61b3483a81251a051b3631f86cd197139061be83610a2e035417e42b587120ae415a83890c82127c5314d0186c22d72558d063029a1b92531c3a5156115e6531865c89e7127c2bc84f2856b127c15a49d38b1630ca15ac641074a0e2415c8de7151210fc4da847f09da0e2415a83188af319041c482b904f2274a2bbc5770af1274e1d283d11bce10fc14546d78c96390232dcbdb05fd0ad601d82b5074a0f447338de687130e246d39055092e3c2c1c483a51a0241541c48f0b074a3e5c24b89d320fa1b5c77f89af14d203a44a088670bc2196c49585810b12389a82ad07d13221b5e1c48da707123c2c36b83a520b20e241d286d7092e274c7e886d7074a3c2c24b8f97221a3bfc1c489d320aa219c882c64f2209445e1d2847b136a379a82ac94f133224ec88c8925209f151c72d4fe5933224ec88d89249f2f3c2c75983889e170e246d38f0a9e73267449d8e2712493c2e83e84d91e162642710c8dd1c42062a785d07d09b23c2c38184e91e72443427784ed07123e5c4cc893b10ce446c81b89249f2f13b486d4207840e340c794c12500791b36366863f14790e261c4910d074a1b5c24b84791a9e3ca43268f969e53443483e899b074a0e2436b849708f23ca41c486d71dfe44344cb8fe513393ca682786f114d2125c794851b087640527f2c68513323f547d5c58b143f08f461946d7a21a262a333d117128511463178dc08713127c7d5910d20fa0dec33384e909b20e943208451057613bc276886709b213b41c4852f0bae287c30a44518c820e946f383d11f2611440458dc08ccf3eac886907d06f6415436b86cd0c5e3eac26c84ed074a326430a85ab10ca13b43334fab893e41f427484d91e7244347f28f0b132224ec7d5898ea23721ec4658e5913393eae4cb8fab1339446611a899c9fcb136483e899122320aec7f28f0ea2333c2c88683a520aa193c4928641133a072c11e87b09e1719041d28a1f1e15445e0e682290f61441e31f8dad0d65184630885808c4313a43259107213915de3108576a22b2e2c592853321b23702889c9ab167e245277fc6eb1dfd444654887a7139a443e58e89429d2b18fc74a4feb89de3faa886c64b20a935ae1d284a10c7e0f6269acd6b06322d7401d8d34a13b178c84e510b8b9e277a4e0c1cb047a2702884c27d1d2d441e62d8b4ea20b09f437249f7874a27da880c23d21f937ee03c8dfa9383270435250fb8ab62fb286fc63b1479437643390bf89da2c520c4c63b0abe062285cc6370dea19da84dc93f120224f477e8942a12f24c449f854b1201424e2ee85869e2711cc85d80fd0aa23c4a7f5c86705a217942a14f1388e63c4c27680fd0c8a3f8643385e50a753f4e13c8e969e2711cc07e8f830aa23c4a7c1c2791a313c4e07e864515c2219a702cb151e552ea65b68b2094cf299c4334b978d062e5c3614b8f84ba24b2239cb8f016a03f470283a708e63e0c3228867044a3ef40d6855917512f360d5853a971f02d407e86451fc1284e4bd892f176623f205ac0fd0aa203f478980b491cb036c5ed446f88de2592153c2cf171d007e1be801e816b02d407e86451426155437c82a714ce219c07d8b5d0c620e9c60842a78df2155432282a711ca18c41d38bcc982314fc5e6cbcd0ced284e07e8551182203f43228a130a7639d6790821e9427381431880fd0c8a0e9c608853f05a202d42218a130a2614cc12682eb1ee2048428b4d4d92a616d44a84c1181fa154407e80b51cea353407e864518223ef40a383a70c622eec82e84430b0a14cc235851705d614fa73ac8e50169284e31b8fd2816b03f450985550c8a2b8405a8a131cea03f432285551f7a03ec7f5822318762f64809c03b04993fae50980fd0aaa191466b4fd99c0e1b12789c64515c1284e07e86451e26284a62dc36506c2357a509c0fd0aa202d450980fd0c8a3ef47ec8c5a9fb7320448b4fd99dbe1bfc07e8631074e191433c909b17753ef629f89e90a75284e07e8551016a18dc07e8a131a9a3c860d685ec9427284c64f86b7044603e42d340b5816a03f42aa864515c203f42aa864514ce33c273ac6371ce9007e165801e9e2715445704c119bbe3042702c0fd0c7227f23eac1c10fa9) (ReplayFast.packedGroup 6 0x136468c824f16ba34d407482f1081a10bc32f883910822a443d38af9000227643fd88cf127a38e449349d981ba136449f911912511fee7a4858b22211c0e4d5899d125a250c12882b512d23d241d3805701ba13644e5895716ba39fc07488390f4e443a309c0dd0de21bac26c8f83133a24942988e46897b19341d380dd09b201ac830840088970ad406e86eb0de23a9c2258b65056a26744cc89970b1612f2277c83915221d1a25ec96112e2104455d444b81ba112c13e86eb0c263632225cea713363a9c15a80dd0dd61bc4225845392e225842088fe4889709e406e86eb200d0eee32784ef17c10dee2eb8cb881bb0ad406e80fd06f60e5632183898bb22dd21bdc0dd0c8618e450882b501ba03f4321837b0c7215441c4910b222a3c4c7a487fb07760e543e8844b04fe1ebc7da848321ee14cc154899315b2213c5e78aac872b0ad406e80fd0aa218e4789837b0712442c1ca84bd090626340c780e9131e24e422989230b16389a25ec2b501ba03f41bd838922163c4c25e8f4908a63de432dcad90a631cec42744bd856a037407e837b0712442c7898f4908a61a74427879317ba36a2229c943135624b448a81d104a207041148b8688971544321820b142a399a1ddc0dd07760ad407e85510c862b821ddc2b501ba03f42a8864317750e5632182b51e26427407e437b856a037407e83890dce2f247f78b150bb20dec0a686370aa232c4779818f003a36c21bdc2b501ba03f41c486e7162a3e8a159c7a7163903764c8844b0c9a0e9c1c480dd05660e5431083c106f601ac4ec80af06b218d482885310cb50dee1c483a700aa0dea1cac38908960374159861086f70d845a742b3856a2ba406e844b0c9a0e9c1c4837b04ee3ae46bf85d506ca0da423c848100d6100424180f9015e103425e8453063e0b644b083bb113e21fc47b808716c62da441c8cb3072a296c15943bb9bda20e4548870285670acc1dd470393b6264c61b869c86f7112c1c483a70c9a0dec200840d00d6024c57480dd17ae20ec37085d50e052f5e127865f106e2784590892286f72ba406e844b0c9a0e9c3fd838906d20d84167835b17ae12041bd80f910ca071430c462180aa0e9c3104611889a3d3441d40dd889619343fd88671c7e037430883890ff6112c1d3864d10ce2ba485d82b51c220544035840505a610346e88e2ea06740cc47850518c9a0ad4229904c8c2303741c4861095d32ba42254dd1815a374206ec0dd131538be32f883917ba2c1487440dd8712112c3fd88671df203747174ef9874e05440a68a6300d503761c487fb0896193441d8e330bd63be43fd844b10760e243268e330bd6415c1d38867056a34d45ae806b080a414407b82cd08a6024406e507d81f62d7282bc3890ff6112c43380fb074e2d72308c5d90c961b7482a87030c2214ea82ac5d913fd112e225900f131640f42254e118dca384437046118bb2184281ec64b0bb23ab2638cc7112753e9e77687ac9c57193c13b8e2a9f471fec4334f0b8e5e1cac3868f0b014233b2225c44b132138be32586e50dc2173c381444b9316112c717864f0ff60e247808f050e053c063278b151dda1b823acc9331f461d62717ce2f13151c1e3838b5a9c5f38bc3258f05131d3a7e2e78e858c963242717c98b089617cc15a89b71c5e21e44638fa7132538be22587030712192c58a87fb218d35c62f5886704fe1b92525c1bf0b1e1802225c44b131517fe6b88ab50c0217fc6ea881a8ebb072c6ee444b87122ee44c7899108960ad44db865f10722c1483e82b5136e1d7422583890c961fec717812d04fe1b942d9895f0cbe210c390883f104e20e4582890b0a9207046cb8b3f037a35c41948939039a292c1148ca913ea1c5474f829a9c5f26dc32588670bc61b94127865f10861c844858bbf127133ce00a80111c5e22523aec44b07122ee415a89b708aa3a144b2889f10fe25d44d4893f13423e94494869303a2197c6ee8839106e210c2908a5b0f4e278439081ed1ba60284386875d19e62c72742ce85089624ac4a0825103a208a47808912837b163c0de86009e171cdc38280a11c393a1615a89b718e2112c49c4cf1802a00443df889488970e243fd844b18c33ae413b8b478bc633c2225c3891772192c3fd82b5168e093c13d863d21821b4c4338ea3069226444c78903089626dc100895f18c22632481c5470a92240a630c65f10861c8480c884115f220fc413883914b6008463080450b7206e43008293053204342c4858d0b1e089c0ac86b71d0a120c00089eb0eca25bc6d7815e98c3197c4218721203220dc4f0883910f222644b789db12460e4470081cb164227143e780a118c12d1e32583890dca178c67887fb87120ad43fd80fd1e1615445a34f0b8ff60e2478583a7056a03f402985e51e26190c68c86dd00ae34d4202866f1f793c2e02b82b50ff603f42f286431d591fee4c88f0b0ff6178481e896f216220ea65aca910f4e32d281ec3890ff6178482a8f0b17ae19344b747fba07a3c2c02b838912de415c32f83890ff6175c88289230ff640f41c4910d0bae3c2c82a896f1076093c49c8839152226743d383a71e9244660e88cb5845e32d23accf4910e622ec4b4893312c62474117865f03a220e441b817118661e9c4f085910b2608543ac81eca21b3c2c4b787fb0bae1934648507980ae))) (q (ReplayFast.packedGroup 6 0x17ac22a87130a0e104432f88390eb218c454880dd09b20f045538483031d1d6606e84d916b91c4e43387591ece10540b18713128d17ae2f584530c9e1b72277c1bd09a212f422580dd09b2192c36e85cf09de21d445f8867126a25d41dd891f0fde0422277c44b037a0ad425e84d109de037426c864b0dc2093c36e85cf160610445cf877112512e7e34b8f490cbe1dc441c893f15221e9c79a822f03a22d3c40544ef81ba136432586dd0b9e0ad443988bb12663c044b2891d1bfa0422268c4bd0896037426c90bb156213441d38c2d0e5a219c4f48f7f06ca01ac21790e489a3134425e844b2176219c85f899689a3112c0de84bd09de134485d88671332037426c838118ce18cc7b8851b08f211ec08b8eaa96d316442c9872e89df0ad426884ef10752ac632782770dc120ee4b0850f96b625c2268d0bb21b912f60de844b01ba136437884d10c9a143c07484bd13422da449e8bc91562219c2268bbb10762e7c12788390f4e1f225e4c93d119e21f41d380dd09b20ad44e586211e8e219c72c8ef902961ebc4934b698a1e03ec4338b33132d12f626881bd089612f4342850f01d2193406e86f109b22da45588867089a20ec1278bbb081a10ac873866110722a443d38bc9163a24fa5e4c58b101624ea5ddc64d01ba1364829904c96d31a14287864d01ba1bc426c862110ce3be40a582f1081a1ebc7d589d8897b134406e844b0a1e03ec43388b5097a0d847e1848305922ccc0de86850de20ad45b4896512a6106c57a48b581ba136445a4b6981ba0ad425e836105923f0c2418ba5109e2b5c4b08e7f129d2cce1678d7f04ee12f2268c4d1166625cc15a896316b643cc41c4b3389a2037437881bd166624d44ba822f1846213c56b80dd0de22d4e4ba8d53120d2cce0de84d11666037437882b512ca24fc6668b5a969f15bc1094b47882a1982599c1bd09a2162c15a8771082224cc405884f15ae354c48247718b161a5c7a48a1e89a313443b8899695ab16546f2477189a21dc44b882b5082225823b8c4d101ba1bc45a7899889a30a8422584d10bc6192c02a82b50ee2256c20d8ea312911dc62f1864b00aa0ad420884151d46251a268c2a10bc6037426c8eb90de20ad40de84d112c621f444e88cf1342249c4b9865f1072296c2f180dd09b2192c372824f10861c846e98a9107220d243b88ac58b2a123c35247718cbe210c390818b13d61d9456a44d181ba1bc40de868509a23eac4ba44d188960a8402a81bd16660e4434285e301ba136432586e5049e3ae41a486f10d76115432f8839106e296c3e28ac519e62d3c49488d3168e05c405180a11d46254c0db84d1047e164c61944d18e5e1cac386877109a234aa5a7c1bd09de197a56ad019168e028c04d881b15a92d1e55e8dea96671a1406e86f1056a3eac4b24abb92c610444b942a18896430a0dec44b01ba13640de82a1074e30b43968ef910ce27a41b28f7f089a01ac240842f04ee35ea150c44b037a0a8455d899c957f3dc423c4abb856a25e44b480dd09b2192c85f86e110ce09ec55d42a181ba136455f90c1054241ca55fcae901ba126c81d84d9217e2afc5a98b331cc611f450c8bd895d3037426c86130dc2126c667814d1e7e18c450c8ce0957f037426c90bf0c263cac37041bd81ba1bac0de899c916b09dc75c836506d23ffc7e141bd81ba1bc437589ab056a25a422584d9116a3d244a181bd074e143c4e5862101d2255c4338e7f1df2052c41c87a70f5e24b4128910e837b037437589431e921bc455f85b3039a25e44d589a5122a1524451888311b60ad44b48b5b1bba20e441f8521160a209c59f81bd0b1a08a46548cda957f26ac32580dd09b21b941278943122a356c6a94abb92862ab66368b5a916b112c55688b50a1e03ec43382cf09792ab606e84d918c122d622588b50da62d1a45ac2b501ba1bac4b48979125a2d6c4218721106e278441c8a5b2082192c37889ab1146236c22584d90dca093c13d8dd310ce0d2445a862503da07ac50380a3122a298e0e0816b1a120a6245ac64b0a760374375864b09b21b9415a896912f224b4820824f0a8a2d6c41c8a5b10861c846e988370f8a278441f8a51160a0e444d288a31106236c0e58e011c261f3c2908d511e16150c4ab82bf1ad91fee06e84d92076184c0d686e08897037426c844b14c6284442c82b5116a1fec5b24859985a06b439647fb856a037426c844b0ff622d450883c1155a21644b089711276266420885d70dc606a411786170b1230ca556c7fb116a0ad434b80dd09b2112c50885f308a522d63fd8279044a087c08d869704991fee06e84d9089628443fd88b51339298e02b90452209284632585e50db922d606e84d920763f842f290728ff7112c06e84d904f23e0c370899d0c2718cc31780dd09b2126c55f444b81ba136437886eb0896184c4d189af1352162c28780e90ff62504713892b04fa34644cd47fb81ba184c26c8f831335143e32683a701ba136423d8a630a1e1002309c44b074e037426c861320f20374225861308ae22d410147039aa62432309c44b01ba1bac37886131e921c0c3fd89d91422265a4ecc64d074e037449f892903a227643ce88391656197c049840d05e1276649f8fa515221e9c4ec4a118b160e9c06e84d91fca3ce420680e914c63cc23fdc7031e9219341d3805701ba) (q (ReplayFast.packedGroup 6 0x36c22fcc5f9053534f621690b89a133d3436f836b0dc1339e1a183d099c3015c1444cd589be216265ec5930486307a642c48f0b222e6256acad513d5050e0a187848ff31fe41978ae709250ace2d386b6828727e455340ed8d8a321470140998d2a03b40ad8255098a02641598142990f38ec2618c8689a3072c2684cbb888632ea018c4ab00611dc612e81cb0ee11f5612e823d0fa929ae17a8a6a997715846d14829870620a265ac63f09560f5252ac43714a90e6e1cd85210f9d32c60ff867c8e271c4c5ad4c9988560b342014c67825212ea60bc4a9182d2fae0e28bea988f02b453343ff8ca20ffc29f42fb85f6311a630cbdb060923264648c0b015a3b42625c62b03b92a5628a851d102f048c0b34599952a19720ebc8c300d6237a088ca9114b61a1c1c98e190d3a0ecc0c98111065a1cac01a881703ae312c2cc87ce9897296c6688704988b14b47a14c37887235e20c3c187042508b61168f9697872e2c5e14c3592de0e444af4be1997a01ac3f34bd98446087c0a68e088fcf1f9c310895a97af32ec8008f94979b312c7b581f09793097449047e78c421f9a3a9cbcd0ea52eee3228e66973f1be4216867696cb137c28a4b39967208825aec4ab220d2d2652b825d17522172599c92f00e626ca595cea104412ba639c8f950d892b767ef8b2112512b6e345868d13012a9e52686b294231e545518c4493b310e485c49d5857210f431d83db00f2078a467c79315ce25aa45acb4b13251fee4a6841d11e11fbe26e8eba8fa718dc37a8785949a1aba2ccc5210b311dc611e8ce68eb72e2c18c475992d632f41db46c99072216c364865f136113d627a806b09f11c4e5a4826881a701ac069462187260e444b6461f8aa614ca30ac6af067e147a309c35f06d6147217ac55f087a39da0d5c6110a66015c0d582f50c2918462998c350c3e0bd617a8c988bd719142a88ae11d59141e11e81c115b60a4a27bc23d04ba13dc0c844d9847a121c3ad44d184ba1f8c5b68190897b202c48c445383a62502226c6d10da6055a1ddc63f0a46394c15ac12513b90a8612e87d30cb907ae099813103d906f658c8944831f01ac48b417190ba2b5c5ad41518d16270a06ec65d149e3592035c06b0c86037426c86ef0dba0ad407e90bf208a03740358dcd09b21bbc15a80fd14223c4c28390bf1a86154431c8f71031d01ae0de900f02a2037426c81bd03d6112c03582b502e22d920f5c15101ba05c415a81bd09b207ac1e082a116c907ae0a8899b02a203743758171128226bc37889a9125606f42ec8cd50f6605fc4894171a1b606f20a8c1bd201e06f40f5815101ba13642258da7133105460de81eb08aa0ad406e84d90896436c1dd806b089a05c2035c0dd09b20e9c3268c2d10b2219c0a8814d00d5113681b871280d70bc403584810856353a225c64b15b90eee06e84d90c261fec370886701ba126c81d8ccf20d63cfa0f5c1bd201e06f40f583bb0543037426c844b078243c415043bb837a07ac1dd80dd09b20f0415a896112e21044638444b8bc244121e0c7ad04fa3e9a1ddd0391c5507ae06e86f1037a07ac4cc892508aa0ad406e86eb21b605c41508093074e26741dd868903a2094459585eb0f390eee86d893a8543193406e82f100d610ac16941718aca2674492817103a224ea0b8c9610a1e210c390883713c220e43d3893b0d1208bc1288e21165605c4109821500e21e120f5c1bd01ba1bc437582b521b617640f5893f1356259434489d919aa25d441c8b5a83d706f406e82b521b613642ec81eb074e272c1dd83c11232247448d82a11cfd0f0686d8bdd0776176432583c119aa20e469e865c87830ad406e84d9074e272c1dd83c10f5a093c3258ef10cbe20dc4f081ed01260bc42178df511cd0f0643988bb1266251c2a381088777037426c83a713961eb412786eb056a25a44a189571cfe210c3908bbf12290a8666a883883d740f40dec1bd054207ac85f899a83d70a840de81eb077622d4310899a877707ac0de80dd0542015426c86111666266a0f5c1bd133606f44d180dd0dd626bc37889a90b160a8426c864b0bc61b9412781eb04ee2504405900d10a904be09781031a1107ae32582a10bc614ec0de892b12ee072c0de80dd1256244c32584d90542178c372824f0de226a415a834912ce235c450855312aa103c1dd884f10aa2f3c5b6872103da07ac5038dd30146298a1ddc1bd01ba268c37589af0de21d1c4d442a18896037426c886705420eec77c8c2c877706f4225886721760ad45b281bd0896219c15090bb12822ba47a489af1346037426c864b0dba173c4d4822f0b16331c34f42a1837a037437589af13461bc44d4858b05422504663880a837b037426c84bd09a20eec0de844d0e5906f626880dd09b212f41dd90bf037a0ad41e0864f0dba3dc41af836500aa037426c8f2d2052146a1e0c697207e114a1ddc4bd0896037426c83bb185a3be443343bb837a134425e844b078225cc43386971e9224f41dd892703a20ad44b18411119e21f406e84d91cb2094432f89a1107217ac6f085cf132d13be4ea88e6878306f426884bd089613bc1e087138776219a1e0c3c112e117ae06e84d919690f0615a80dd09b21a5c2f58f4908aa1c4c1e086e1124a18cc208865f10722a443d380dd09b224ec7e7911887830ad406e84d90d2e) (ReplayFast.packedGroup 6 0x7241d183a7071e18c432380b307f613740918b9f1a7a19f4143833c8247156c05984dd07f21f4c09143f981660fe43238e66824707241fd84bf07460e9c1c78647067a048c143d10303fd048e6b181f9133e26747fc897f10b62a4411e899d1c322582059c42d03920e8c1d3838f0c62191c091828703fe19ec37c86f5067a02cc20182d300ae33846ce8e1a816720740594287824610b431886470aa232c2091c1230aa20a1a40bc61306be205a0b3c1671a33051c7374287824610b40e483a3074e18c43238b9f1a7a300c570853b1ac60ff43d7824f1f7a3b840d68f21028e3d5c14388f711d623bc4718a69890e141a143cf5714d216242d2828709063bc4427879315ce3324499412382461bd447981c9133a0e8c4b083a71ac63c44578433d9eae3db468c833d1f96213c5e78793047a021c56983b5039a10744984d1991fa029c47343f39f9607ce864884e824710b431886470cee0fcc20180b103e6048c2ad81679cde2eac0b34123885a18c432386770a8a07241d183a70246145428c8381202a3b2435982211eae34647b6848711de0cf62438877112e230c4c49099126d048e21686310c8e19dc0e483a3074e048c0b3851d067a1f4c25d4123890615142588123023a04a428e8221070234667ab8fcb109e1de423ac8f31332253c001890c87e70b4c1ad80551529072631883f30392346423a842d09be33543968df316060da40f94df389be39b45ab8f4d1f9907ce323840303e619ea6bfc4f10baa1cb223ac3f313150fc6348898683930fcc0e484f11afd072623a83f307460e9c0e48fef0dde1b9c45a899312fe1a1c11e8ad9109e1e4c5c18922839311d4318864707e237cc26f83a3074e1b9c36888b51f4a264c4af884711e2248c11e808721f906be0e481ae88eb11d41f98d7f9fde3466377898a95df177c7e843f38c8e40e45778d7f208a346443390690c8e07fc2a8809f07e614fa822c3f90da2150a81dc0f5044940e681c86d3207640f658182cf1abd40ee81c86d3207607fc04f503b8c8e19bc1f98538a073235458186310c8e07fc5ca47d38a521f4a76ecedd0a311f4e3e98c8ea06718dc37985a32052154481980fd183a1b9c5b98fa70b020c5c2f7803b066e014c0d680ff044a41d2819c6470c6e2b92814c6470c6e2b9431b90849c3f1b9c70f4f91983a2c5a54bc64b152d3a761858e9c85ef1bcc17b4eed9f2225aa719c267140d370e6e18e3306f63bb2724c257126d38ce7248e5d1c6513be48c84ef1265406636f81550db9403e0e6894498eb31d449e8695130140360e58d1c9b4f25c4261897e8de716a42ad86f30c6e369a6d1cda30e45281650289229bc3130c5ac44318862156416683fe8a6b29e437784df1bc214d42014bab9cde00ec0918baa981b15746064fc1814e24025f7c91112022dfc48749e992a625447e08df8850f2fbc143851700aa0e2a42cc6e70c8e34f421689e90abe216260ec3cb1839401e3228fff8aa2084278dc42d1ba12d7e218855f16be0b3435c835f21d918460aa84f485d7293472941c585d63c6a0d5c61103560712780d1091e0239762718e5c9fcb152c59f49e98dde1924616842d09be09fc33d8dd903e627a420147b78a96070411782570f6e000a60ec5a3041e2c2c094803c8f07154484243cb94322dca103cfe5128a07342b2863b216e081c2c487830b3a26cc11a880b109e1e4c60e83d515fe1bfa103c63b0a660aec1e589b314d2128410343cb928a08d4418863b1fca07340ed8cc90f26120c42783d50d3e18ec2998995079629a27f2c945074a1ef40e686391fc226cc11a8a690b122df434f89b29fc3168c29985851cca0d944ff4ec5910e159431c8635074a29a4752878313653a9631c88870c6a0e9453489890d0e0f3a534c5331f4e39942c243cf847a16242ce8db9135a273442a87211fb6093c752821e87970f2c1e783c508aa16247f0832f09060eac46f888505763b142f4810114d21ff426d859705d226b27f0c32f0756237c44289a70b261ff40808f3e9f6b18fc5234fab8dea2c2a56ac7b5109e062c14b8ad499c301546704fa78b020d942c24c398bb630e27d2c3a71f4716042c38339062d2b9e11e8ae69f2f09cc1124f9587aa022c7624f8380aa015c1434f7f8c6e1bd422190b69c37088c10f814d051127f61d489fc940b25bc4788daf140a386a70fc8d51e562bbe46a8fef1d2e2bba042cb1f19c501f61c9841d1c2e0ecc0db808500fa387a634c6f10c6631a278bc8670bba06ba1ffcf1707fe3e1264bcc9712ee23e420b89549e7f2bfc7624f39a0662642772cee511f2259c20e89549e6b201c34f4f318a762b842f64f2d8b6a26a277cc24f14253bce07b847e9de3120c7b88d630d393aee2238e149d5725ac243898887b7108c20043d387a618c41ed4c438596310a193c327142d3a8e347869512f601ac4b64e63890a1caa72cc93b124a419c4794ba188322e82712cb65153a137c25680b11c49391e21b8a889c7f171c6484e2f820200f2715c6f109be1b8a710c54f14cd205e40b85149c2338d451d8e3a9beb00440098065111937b625586b29bcb1b0c0d386c6965b219c2718b2c90b318f43c28e4b09be21647a6904b1cdd1e163c289dd0962091c3594ddd925e39a448f4dd18d761bbc85b4dcd8832197a6d4c5a31b4f1c8c2998da38682)))))) (q (q (q (q (ReplayFast.packedGroup 6 0xbcc05a859d00d6422a179c5a30b3a03dc05a8db90b4a0f8c1fa83150afa13b417986510a5214ea179c06b1ee2162475686330ca602dc2948f57178a3db429e8c210722104415f82d107ee197c6f584bf107211ec54885e9022e12f404d85eb088a145c17980de8bd73dac05388fc89db0fd42be83151a4618cc1d38eac87eb424c2c385db20ba219a1f1cf711b720e947d983f51de60f8a1facf71074a19046dc90311aae15f429783d1222e0fd4294853c87ef0afc1fb89af12f209944b443f78bd60fdc13289b1128213b449543f7926625ac77683f68bd725ec48f893509db099c1fbc2350a1909961c88411156e2d6a07bc2650c7236e42d285e901ee30dc07e86450aa218d423b8ae107c509967b882650c660e9407e83f708fa15f45ba43f789b6135c23883e3a126219a132c6391ee236e423f847b0afa12fc26a82f90bd603f48188c3700f23dc47d980b500d6168c2c4808f105a10e462282d118e6099410342f98c72218a132c82f106a2f745eb885d022a2db47be40b59b7203e405a8f130c720be48188c3719b2088a05ac0b51b7203e4035859d04ca136c26b886704463e5c11383e3135a26c449788591cb50f8e05a826509b6135c6dc80f910ce088c1138f970b46167425f83f7135624b427681c884cb26441f1806b016a12fc6dc858904ca1f1c286899490b3152448b47c781f228e2132cdb901f2093c42c83e30b121f1c4278ad704c91f1e4ed869e84cb16746dc80b5097e0f8c17c87c70b12262c25f82650d06307c42487a50d8616cc4df426580d6099432f49bf931e39fc4a686b9137d1f1e07c806b07ee25aa29cc2251daa161a1fbc589044a088c12782270a190be605a8db901f20be21f1c5a313250be632083a5093e36ec11282231e2a18d40aa83e307ee13d205acdb901f201ac2d18589051a02d41118227025211ec1d38e671b7203e41128223025211f418a8edf0afa11ec319806b0b46167414680b50b4a1bec09082270b12408428c838b05de103417c8539133a1f1c3418bf913611f1e619892b03961f1a733c993136e26543418c33132137ce1c884110e813636247823d10861c8441c8b0515ae407439b804d1af31d8c3fc815e8fbf10441c887df16b52c7e21f8e768417219c2ed820a8fdf10ac3f744b38b5e0aec25983468cdb19b44d644e38a32147c271838a8cdb01ac4c1447393322c7c4d6866d12ea191431c85511af225942398983131e111c85c817d13563f7c67a4473963e26b42398fba9af3154458f89ad0cda25d43228441013e07f47ef898f217226ac7b08d791c6a260a6bcc4410c762c7c4d688d3113e21fc1d28d7900f21dc443189289b0f0d8c2c34b1f963e333e3368c9f8c8a15444608210982311242ac867e972b191431c8b948cdb10d404f8c11086a19b445646698cd20642336c66d16f13166814821c9823288c0914b1f8dde263a50ec1551f79282e1d1843093ef15640d947c7939a08f45be421d993e087227cc06b1065087610e80fd0aa21914570806b043a13e43e3883388e63cea3e3c0fd0aa2191431b8fc30dea304227cc21d01fa1914035847309f23fa43e38bf30eb51f1e10e855101f913e610e80fd0c8a0ce42a8875a843b18dc379806b074a128410e87c70dea13e480f8c591ad61104337843d0cca3e4c4fb88331ff62f0c4c544f9843a128431b8f0f09f2046c12444f9894214bc35b421d94161bd425083a50c6e01ac58f8427088228746b59117136a36ec27c8ccf19b2087250ec4a114392c7e2508b1e97b312fc5a443f987f201ac7928f4b14161bd44ed4b1f874a18dc1e88a1d9e1e03e415d89dd1d423fa2505c7c71e250fe61fc83f08a6b38147f743f1908e0fc44d243f987f218e463a86e70a692166113821c8ff72a7c74d47d384ee1b7c8318d8d044a091c07f45358f0a276a1fccadb134e1a444c442d58c6e1bd43c240e38a523e9a001c0030042038a091c12305aa18c41fc83fb8de621621fcc6471a7a1bd437986310f0a154484542d58246000c01080e301720e8c1d3863107ba0b5447f888b120a22ac484890d122a072c2438ebb07f208f43438911122e3864870825d109e2124040804f16da1e942dd900285ab000c01080e307460e9c32382d507f614d448e8921125a2494243868707f2141c1278bd71b3a1fea29ac0030042038c16a83fb0a6a1f4c4ce88d590f6232c44d833c8fa71aec001802101c6191c0e087d31eae072411387fb97b22dd23e9c1c1047a072229ac3a3074e14d41fc8d6312d626244d9872d890e196a29ac3a3074e25fc4b0899d1e22267c343850709be1bbc1278fee85ab18c416a44f789be1cb21fdc87f113e234c4cc89ab12520fe419e89ac81c710d41d180e287f318c475d84351ba2137c3778a1d0a6a23540688e6e867b072c27b412380060e8c1d3897d1316362c09181fd1246072c19e88b51dd6264a19ec0031216048c0fe8923086a191c379898f0382154445690290dce26545ba8ae103923c846988227043e24e20e4c1cb04ba2e1a091c003086a027a001c123016607241d183a7071e18c44ca88f112be25f44a6898f1b0e021c3fd82871326242c2a581c120660ccc3e980030eee1de452d8825076e282c300428796962c7c56c4123816607241d183a70de6358c45a88f112be25f44c98ad9010e1fec58f40b3885a) (q (ReplayFast.packedGroup 6 0x223c5d08bb911ce18e472786f9127e4324427885d0322352471b8a278996289a609c2cd074e13547c24bb98c7205f25d0c487126e01ac4a2886f1166223c5eb8bdd0cd12dde31c8b578c8e048c31a4b098abe2c8a38fc6490e3e2162566c63915990bd68568b2283130bd40c447e5884e304a1fdc63b088219f2140c63d0dd60fec0df87e51cba0a041be88671276192c78086e117ba051c52686b30a32429c11384371e810a063f28e5d0dd624ec3258f010dc20a040a38c750a351f9602981bf0dd624ec32585531f7a3a5a0dfc3fb128206fc32686eb09be1b742d98cd51c9624c449e87e5127e151c32e883f104e292c1558b091e0224ea584c93f1262151c32e883713c220e4582824f09be01ac49b886f1166223c48c8bdd1e9a0a045ab81ed11b2051c54e8e6f126610bc64a8d1111cd1f9626f8bb9127506fe1fd89410dd606fc25585231ca62fcc12481210b5224c449a841500d624dc271843b1276197c473864b1e0220dc48c8d090f8a2e841c58b08837f0fec4a08933126224d403589370dd624f443788b3111e24ec3258f0112322f740df8f05127d06fe20a83990a8e197c4ed8839107e20dc4218b05104e27843e287211c02236464a8f0b0b1e08e40df8b7687f71bac35d86f3127e0fec3c38d6b1ca61acc4ee85af044e04842718439088e239c49989310fca2b4c3ca8aa316d624023f2c06b0fca2f726b5c6eb18eb12c425789dd1b610f8e25083e3182b3bb463a44a192860fd4035880687c729341f189450dd63cda1f1c5a30d2e313c24d8fab1282076431e86b712661a346278bf309423f241f14ac98c9e3b9a417c5a305d512864a18b5b10722c14312893700d6126c60a8f4a87c71a3c627882f09363eac4a089330d763d2c24d8d0320e2089c5fc84d5082224d20ecc68f0d763d2c627882f074a18fc250893907c61adc3578ac9057641c40ec850519692b26250863f074a35ac80f850108762b2279ac22717f13c6e1aa819d0e6d3c567688c0a9e2313840568c989b87193c6e14ef396b620e4548848f0fbe0cb45cc45cb90722a443188cbd127a172c6918866990b0a5c642872b1c6e37a43624c0584c23012778c5bd04be1b1270bc6411265044652d81111c2d3bb60358f4a9dcf1bac38f90371dbb39743704ec98c7a250a699cbdd09b12c4e5898f1a8af71dcc0b642638aee15ec2dc85b71a65061e0e8870d0e120f2413181869d4b32d474cc08b1e7d39f62128eb69cef3b7c3d74e6d8a5a14fa733c42f194130266548c088fa701ac3e94e599e92426a23ad0e708e9391e1ee8fb09c67408c8744de38396378a4edc41b13b5361e0e88e329a47136c82c43bb89560eea0b9c06b02e50e5e03583969483290410e48eb91d623bc70c88fa88670b24219840299c72c0c72548178dd6205c6ec4cd9883e021c55444078c9a100c20384f11f49270604389c098e7056428b4c218b4626724edc393090a0ac45d7411f895a355408f8edc864b0e4c2428325175d1cb604584ad0db70ae41e945eb898a028c13444a3931224bc396896a879f25a44bc892d018a23ea1acc9690d0e2572103cec5040d02166dc83cf010a17ac256835913b60e8c72343598b4626742ce85a51b720fdc31c86db079e02142f5835914fe16246108cd9094530866108c7309861ede0538936894710e425686490c720e8c6aa84a317e23a64773811f06b61eda66cc3cf0b3a16946dc83f70c721b6c04285eb06b229fc2c484bf18e708f45c4885b15223cd25c4ccff12750d6621c84ad10c60e8c08b8b890a2e0e2c1ac835f0b0d2e265c4811b01ea087c27d8ed51b0d2e26112853906c63b7a08bc121022e088a2f5c59d0b4636e436d808514fe0fdc6b185890dfe17ac79d8993189a42ac3aac75510b5128e31c83a3084e128c293867c810b168c4ce8a7f079e0fdc2c480850fa225844bf88f303e6338a042c961004229fc1e783f71b7216244c5808512fe338c42787eb17112eae23988f69713253c47981fd088e05945c480e512e2024c2078e3a810b16241fb83cf14fe192431c808718e602145d583dd078d31ce20e894e975725b45b8c00310c529fe36d899e94d30fdc4c485a31366358c2c4855f11fe10f4752820691ff1f4447e89b312d6121c34e823d11ab233c42743cf8b460fdc36d8d630b3a162446a88ff17ae2e3c1e785a30db616242ce83f711aa3f7447fc99d133e24945e3823d0126143425f8a7f1b4d23566b18b7118e626745d5899d1ac6235449088ff14d224725c7cb8f136531ce7ee899e9757262448b8a6912d52dc643f889f11a626ac4d6847311ee24a473e90ef12c92cb602c8ab7a18a219a51cc15905351f961d487e493b71f442af843d05722f6c6da46db8db6262a45ec08b0882037a36dc6431b7216942ce86ef10b21c7c36d88bd095a10e40c481ff106b0594271471fa06e09fc59646db937e2164377864307ee36e42d2859d1a1220d422388c117561b6c38f4835937e1bbc32183f70b46162484a842d106a213c5b68e5912e120d64ce84bd106926fe32186ef10b209ec13c8b2c90b31bbc3218fef0dbe178472e4835900e1a72418c4c30f8f097448f47b78a2e19cc28d45eb8c72109c1d18ca70a4e128a276c9831212262447789370f6e252a25ecf1112c10fde1f180b5127201ac1f18d3087eb2dc4418894287c7) (ReplayFast.packedGroup 6 0x1acc11384a1839a111c479843912c2110c5698795154611d211bc6ef094230ac4cc407d890e296c548807d046e164c35144a1894206fc2238439081a01ac4bf88f312c21bcc516899c89431bbc32185cf09421b8c2aa85030ea530463778fed182133762168971188f1bbc615ce97182339747f74bb98dde14d47e98e5c973b2cfc5c0cb9d1cd10446243811095ef19542708af6960f098487f4a5d891a30aa527c63b08821a9a4f3c6f117ce397436e47b9848230fc0278861021e1ee2178c65105e102fe09f80bf14ba133a38ec10f0e3924666e687f3949e39a23bec6f903fa30422e6c5b3190d172e1678651188d01a626680688943397437143ad8c8a03f43238643133e267425e8f871b4e2e4a178c423059e1002018c6f700610ba658381f4858318f425081bf12822ee44988e170836250c57a81bf1c2e12844a18f0512822ee4498841b10de22cc44784831272121c247893700d62514174808701020eb447382f1126a1df40f287f3107220dc54887a50f8a172c60f82430581172e3be87f3106e1f143d281e5037e385c24189391286121c49b82e9010e239c1788935075a02040358945091e12847828941177224c420d886f1166223c2e582c18e5e1d2438682c119d62e0405245cb8b121fcc41c8a9100d625142cb8cbd127e24f42e685ca8efb06fc70b84831272250c243893705d2021c47382f1126a01ac4a2848f09423c144a08bb91262106c43788b3111e24645ee865f107220dc58287a513c237cc1378dc9138a27ac12181da85e32ee4318862f1f861354217847b05e2438c6b4814b06c2219c69a83f71c990ba6174894309421df43f942e992861a6c3f98839160a33744a1869b0fe620e45828a5b1c2e06fc7828941177224c420d886f1166223c174893d16d2077431583b7055a1c323f9c1bf12822ee44988e1708361fca174cbb9126206fc4a08f2f1286385c24389370d36123c49c8f05177224c443788b3111e3d0415689e70b1218c42cb8d2305d224fa7a0c1bf12822ee44988e1708362aa4315878a9e0b06fc4a08bb912623c14797c54d12013c1670b81bf12822ee4498841b0c7a250c2508f018cc22a4c14b4eeb882a24d2764c1cb04dd350e12e81909a67293c71a4bb99772154c49d4c5d899209843634bb9977224ea5e5c23d1c312ee65dc862f14692ee670b8ec9037e250449a841112720f8c5dc894500d624dc2438af4977324e40df894108220f8c32f8ef3106e1e946f98c0517720f8c0df89410cbe20e4548829710de22cc447825f1c6e08fc61986a11c3236325dcc1bf1282104432f8ad710de22cc44781908fe706fc32f8940837f18e40df45418dea393a1c4c1fd0fe506fe0df8f41071215020dfc541127606fc4a289390dde393a589c087050d06fe35d81be87e71bfc62e41bf928615040df89190fa2239c6a1893316260fca2a0c1bf12323c1449f8b1312761914498854117722fc447389391202154469e8943174221447e54bb9926a24ec2a88bb88a8306fc48c893b12721bbc78043899276393c49c41bf9276154449d86450a8228d40df8eeb128612841c48639127625140f28bd711ce350c4998b130c8a24c420e8d3317963cdc5744d339a8624cc43788b3111e18ac83b4389837e250c775893b0c8a0e246a1893311ce3c1449f8b13127a27062c589c08a8306fc4a18eeb11ce07946a18933126a15040358d33126d15066a189331dd6239c49a84131ed607947978f05037e12844a1893f162625145eb85410c722f2a0dfceeb11ce350c499893b0c8a18dc7a589351ed6104c49c83e32172110c0df8945210a3c1449f893d043a16d464389369e9724ec3228d3d12713bae49d86451dd6250c49c8f49888e42e27a0c6f512713bae34b84a103962c4c7754f05927619147828acd12713c16782844312713c1649c842d126a24ec2aa8bb89a8724ec6a189391ddb18ec21c8e149a8724ec2a8863b1626191449c84391ba227644a289431b8a08f442787931a8635ae57f89d49a87240449f893b0c8a154449c89d91a86239c4a18b13087218ec6e889451b8a3c144284d439276110456a8939123224ec2208d6b1dda250a0dfc93b1a8606fa6b5c93b10de22cc447833d128a1bbc4564b1392762c4c499863b12023d046b5893507462de27a0c93b162624cc49c84391ddb1bd44564d6b962624cc49c8d6b128608f449d863b087215446e889451dda3d0449b83a51a193d063228e691e6f16cc5ba4eed92762c4c49989391dda239c31d84391c2a24fc241885d10be1e4c4ea8f05974224c2776cb13126624e46b5893b0c7615440be4d6b92722c4c499863b090621bc459888f123235ac37a86ef128625145eb877100f230dc6aa8937126a39667038e349ad724ec5898933127210e44564d119da214ea63ac54b142d2ea631d843d18b9041e2d9810695ab07f404f47838c6e1e0a218c3a70861150648c893b0c8a21bc459888f180a3bc45748ddb138a16cc2a08ad497432a8c5b547dd876e1f740634b139276154449c893b0c8a21bc459888f174231d449a842d162634f409189451286121c49b84d505e20a9c0498d1112322f5c5d481909a2324ec32280b114ce14ec84b85b31da6396263acba117730f7449d864504212e8649d8645088642e44a18487126e01ac4a28c13126a123c1f1886f1166))) (q (ReplayFast.packedGroup 6 0x215c3e8835708e5215e1d687770fa2157c42c8ddd0d5b22fc43a8895067919d61d6804f07560e4c3bb84550fa2157c16c83f9219a220c45188db03962e3c5d3885d10b61e4c5b68cad15221eec7098c95164219d451186451e6225e40cb8e010142029c3828e630d59013e3bb87d1134a121c7f1823d009d087610e885690b3191451a485781720eb43bb83f910f222644a687d10382248c4c581cb04ba2e9c511885d10c231344b78793195a1c845a48c95053240d405089e4875b36cc4cf8551132a0eb44de89d912d50eb64d389ad1366162c47f89bf10ae267c1d6855105b2084242bc959137e23fc4bd89b310b22154390884f16da1e4c4d389ad07f208f446788fd122e070486587d105362ccc0e58e010216215c82f49bf932a21644278793137e25644d9823d1ad526fe4d689a710b226cc2c58851104e1ddc48b89bf135923fe4ca89a7135a26cc2c5885910a2209c3bb88ff13e2256448b89bf8a9626fa4f8c3a31e0e267a47fc995134e26b44d9858b07f227c44c48a0712b223fc2514a0785b22dda4f8c42d01fa304c5bb49bf967e26b242cc85912d6265421c89bf0dea2706456899e937f269c4d6874713651f9637f8188885328c431d855f05721f9406c842890b3265442c89b3137a15444cf49bd9b660b540df8f7f12b226b47a4900f11fa245c11481c10a9628447b948cb8c8e34f242cc9a7135a162c34b83ab07f21a7424389891e263d7242bc885114a27c44b547998b6635421fdc1fd07f51dde2d987770c8a1e6429d48178c6e1b9c33b467b8e8e2632083c1071f0d08de31b84390dea19ec2558b5d1bda0bdc1e982371d411fc64c185b513011e662a887779f0e267c03e898a8cfb18ec21c8c450cf91c7e31d83a510c51bbe69881be81db06d412f85c101d91b7e62e87371bd231da356ce9d08ca118407884c718a118b631e8aa68a0726f478944ff8d1a16ec26389c28943137c67d44758c7a291a1b6ce5d156d0d7e4cf84bd06af249412e8f8706da2aaa148c42d0c8e01f46b184d521c6125c07e4167965206fa03ec6430dde01f431c8acd1ba219ec2af81670522048c53c80d108e90a4627f83f90c721bbc0b38c6500fa190c56684731ba2157c01088ad00d6140c36f871f037e2f7444d887b119625fc4a7890d124a3f3c1cc81c106be08a44ce86ad12c2103c6f182910fe218b4290870906ae128425f8e5d07d2065c83244a180fa18e437788ad0c86059c566847318ca13fc36f871f037e24347e7835f133a128442b435786e216dc161830b09820d5a148c2290f321e8c39081dd00ce37ec14846ad9d5e1ab4291471f8c861bbc22b85b305aa1b7c27f83f900fa2b340b384730c7237442a288ad121a3bf44ce46df8dde01f4456899709ff18e4377816718ca190c03e8dd10abe22b456689bf10b202146848e7909fd140e377807d115a25c223ac4df14ca29f4737427d81fe08920b3c07d0c7237442af86ef115a190c566827d137e216438f80851e9a39e472e816684fb1bbc321807d115a265c84a807d0c72374437788ad0c862b342af827d0eee11d213ec27d037e1bbc03e88ad0c8608a40e688f3159a26645488b050e8e2b4c4ce82f712c112862508fee89ff397443380551a3113f61138235043e06fa250c07d0dde190c58b90631e9a319440b445b835a3dea22bc6df0dba09e472e43cf9dd2406465c886686bf3bec3a3427d8dde09dc22b8c2d03fa13fa11bc0d70c2901f6281807c818b2a0c1c5407d818a06fc11b824f0d7610b421c8be10886111c20686ef00d601f44a4896d12b623b41af8a2d12f20f3c27e8b0b04fa30844b9435f885a01f422388ed0872256c035896d0886252406281bf046e093c35d8be1081a1bbc38f897304fb3a8c44a8875117e4094043822915a61e3c3cb8a450f56298458e8213076a0edc22c845b030a2bb203ec0c5037e01f43798229094101f611b835f04fa09fc43386ef0e3e031412784390886111c206807d070217542ad8ece80fb06fc0358961133a0fe44e08a5b15222ad411786e3140e260c47b889f11a601f44d04a079926308c4c049c18f6608bc83d4675841a26721e7c639018a08dc37786430de61b746848f9086bf249406281bf046e093c21c8443088e10344a7896111e6243404d81d1002e281c3d08af9010e031a062c0c50dde190c11b82791cba1b7413d886706be09dc127842d0872111c16a83ce841b266434b8997097a2e92062c23704f609e443386ef0c86397436e85d5177226645dc842d046e26fc13b8439088e01ac4b080c511da25cc48f8675138103165dc842d046e09ec13c88670dde190c72e86dd137e01ac21c84470d762f8412782770b662a3c1a4840d018a19d44cb858b174a083444d897f11e62494427885110aa13145e787eb104e1c846008dd305ba17fa062c443046e09ec13c88670dde190c72e86dd06be09dc127844711d2031448d4a8f881a08f44b083f90cea1a844278bcf0fd60ed472390908ceb1a5c25e42378872111c377885919ba08dc5dc8c111fde13f433a46e392a2308c4a946758cea18e474d899c89ff13fc54746758d2e01ac4cc899712c223cc25e8daf179e213c3a342378872111c206806b037e08dc281897f12c228b44794503888610b43778b950cea190c1084237988e18e411b85f3037e1bbc4ce8fef09fa) (q (ReplayFast.packedGroup 6 0x35521f9cb550d390f2e2a489ac81a7034c59143ad8dfa13d423c41e783ce181a069c55301a50a7e54f829e86bf0f2c7504357803a366a14fc6af13f21aca10ec63d1d35083638a872f0ebe1c3414f8c78841706fc03580a7132907ce36186ad0d8905866b18f1307e9023e2af863908e6023c55981ff02c206cc10e4161812e023c2398a2301fa26740b088f712ca07cc1064161932e25fc4b08487174a213c3c98ae711e5023e2398bdb012e157c148808f07f2041c2518f1302c2261c4d5896912f223ec4d28e43082621745e787eb165e3e7461388b505520afc718416182c2082c4b285131305082e11e820b12c625742c5835f1c85082e11e820b109e21243d2879b1cd223ba105c23d0e8e38644c0416192b625b4476823d1c321e6c427408f86ae192423980970abe18e41d680fd1e260fdc686824b0c3e023c2c282b71806160401e847708d60bb42ee812b07e6058410543ad86ae18e41d4886286bf217442d8a910d3e23ac3cd896886af11cc04b855f0c720a440ff80a7037e3c4c1ab83ad010a19145ca870b0dfd0d5e04b847303fe0a442ac8443013e25841ab835e8eab23dc494906712e90d7e4ce835f13050d5e4ce848706ae2662356c831179119fe4c0848712c515661fc86ff116a264c2ac8c4d1fee216c548898f174a2632337c383056e0c12239c473144618e432284a31e260f1a251c343052111ce04b801f0abe18e410ec08501fa0eb204bc55f0c72128c0278fe1012e19bc4858a2308e60b6433f821d132d19fe51189608cdf013c5ed8b5f131519ae750821e812f0a4431c855f09463f8408383f9009e0b64626867f1e3e19bc43c889912fa257c478896f1cd2321c242885d012e2f3c3f5866b1ab119fe251804f0c72157c7f082d908e62634485821d12bd19be4be895f11e225bc73489ef1b5d15662af86391501013e2af86f5009d128e5208832875b14cc15b85f085230a444ca42f3870a1562148c2f3052226b437c86390ab642da179c99f094610b414889ad0c8a15541084291894617cc1d6867f05220bcc332842d0872111c33782110ea90bce2f983ad0cfe26cc2518959122e152c356858914fe0bcc3228d631e6e388a356c6ad0be60eb433f863909461e1c78985850b0217c47ac8365202615ac73d85ee8f0f1ab42f983ad0c72128c3c3909f0ad51e1e2f983ad0cfe06fc356896b136603f44c486cf890e3322356c5f3075a267c103c551040d036e2f88fa701b50a46148843913810a462f983ad0cfe26cc251896b0d5a23f43c3842d115a03f414886ce8f0f128c35685f3075a19fc3c3899f03fe2e523c3c6491ffe1d5647e896b136603f46b186cf9312121c57846ad888e270233fc6390dea30722acc4a91b1d128e3c385590dea1be44d983ad14fe2c2407e896b1ac6262424384a30fa223f411e88d515b1156631c8675075a110c2ac8645217226cc11e867f0fa229a447e861f1612233c154896b109e2b9c70c8797131229842188d5912f519fe22185590c8a42e44d9823d122e19d44d681c1125e19fc0e58bd7170d19fe33a83ad0886156432290b913663b147898d63094519d6322861388862b322f8c5810b0a0d9418b40dba026059a027c0db0706013c6d886391c9e17c40c480fc8be3110c31c8677110e0b5c31c804f01b60df42f885b3020e15fc73285328be318e4727897f0c72393c4ce84430c7219dc3238649031217c4734885b152208f470c8e07123917c6356891e8a2708f424384c3172d12ee5c08604809f18e402784431c9e19dc443807d05ae021400f82d50687029c0df41679dbe087a06dc44301b62f6c33a8a950c7201541a140db888622b416b80db00fa059c042801e82cf110c33f8637149a145428f88e50be1036e221851301b614546f7851c81b7144c221867f0cea2f6c06d851f1d6222b46d882d700fa120c2398443133a059c1b186131182221c2bf835682cf267424184bf02ce19dc44386cf0d06216c5488fcb0d420d5c1138e7b1862219a0b3c63b02ce03f46338d9b097519d622186390be331241a14513888619fc16b82b7060a2f6c75880db08e6147c24184af066e144c4ce85f1110e23022f8c58506ad144e22188ac8687110c72786770c8e2c3216bc5610df20e1c33a82d7068643d216bc5130886158437c867f070e0b5c6d0851501b6058c0b28c4910ce219456142d785ae110c2b086f90a260e1c379807d0c72385457980fd0976059487a851d0b3a0da476786130be119d631c8b610df20e1c22185610cfe144c6db80db0a3a3854579884c85af1be431d8e510c6615846538eed0a26110c33f838705ae32ec06c8ebe86d3015c02984fa85af0b5c02b83691d9d144e37c8561009f110c31c90b4803f007c1d5804f0a26007c1d5804f075a1ddc3e887551ef219d44904755875a11cc3bb87d107f2215c47f46759e262e6c0df435f81fa0d7a289c9871e263d5a00fc3ad08e61ddc3e886750eaa2e3c4d2896905722e9c4308915133a1c844588cfd003e334c28947558cea0eb43bb87d107f21d5442c88ff924e3f8c7ec48599aae11cc2af87770fa223fc4908747124a212442c87a51bb923fe1d6877710af09743a38a49174d144e0df85131ce91d5623987770fa20fe448e89630b1609743aa8ba68ceb1f944af404f875a11cc0278675090e2e9442487a51c86) (ReplayFast.packedGroup 6 0x222425188911aae225c20b868d0b99128e00188a1002629d2218c4a308622242251c0650876000c450889b002200543bf838f1bd510c600188a10026003c2a6870f1719105e6a8889a8827000c450888b1136194c20a88910f32000c450841911121054448840d00ca226c4588d570e5a16244328897113e15245ce40659116224c00188a11136104c2a685491122227c2188065106e2d6c44c85591129019600188a100ca22942098549113e153444885451126226c3d287c5082e0b346e386b9113a16cc601868b0d8a097444644318006228420985450a9a22442a4889f1126226c4448bdb16c6226441b83870f8a105c166842b0605105e00188a1112a104467944139126000c4508cf11136194444980031142104c629819f1121104e009800f0e1d0fbe166864b145d05ee26f82cd193235bc0588eca80cb019444a889b02f61b546fa417b9116000c45088930f46210c629889100ca2254104889a80cb0f74449800311421044679878910822d6a001c8991136019444883ef00fa22940bd87a50006355c67e85b309450fbe001889500fa229444d8065112205ec3e289e10026004400a8893072233cc1f784130986222444b8f13111e2b44446877d014d05ee032889102f622641f6c07d05ae023a0bdc89900ca224444d863b0f1e212403e8541114a228c11e8dc509062752032c013001e140c339888b038201943ba817a80cb000c44a8065082e2224218889b0c8a226430388a5002627841f684c3112e2b4444681fd0cf90fb63e287a50c0e22940018895086218ec008801507de188c1c78a5710c62232032c8990a0610c444d83ed1112222c2a5863b0026003c008855102fa22345a88afd00c90fb630388a5086218ec0018895001e004400a83ed0986225c44c8f43186e0aa403c867305ca1f2c3ab80c68ce719cc28143ed802a000c44a801107da1fb455185030026003c445854b16a119ce2a5888a8a0710c444d889f1dda2262218c4311112000c44d8c9f0a06227c37c88988a07226c21888890c7215443228013113201f47a4817d114a228c44687d5111510c600188951126103c1c8800f0022021c063874d0f8a359a001c89b0c8a1544356843103662244001888b0a0619cc44c807d0df21bd457b88a5113e228c2a586830a7616cc7698e230b162272281c89b0cea22b2218c89b0aa210c445188cb113110c62188897111a37d43ce8a91160a1a1c56c8bcb00e6120c67288928863226c2a8843118b2228c6fa879d14f6140c0df46ad9136027c33ac42d1131160e7ac858289e313c4805460989ba399a303c07d1131177631e8da88a5718fc7574513881a082444a84110832224c44c888911621cb4432888b1aa6227a27ec5570c961d4a1b6c91d0822247a0f4cf5b1292106c4ad41e780a601540b38e1a83af260c37989848047008c45540638c960102030c5e31dd1017e21d86411d490176375863d1b46187a021c0931931010637889e717ce17541b6403f9d42148a013c6330c5e009621d8e991d7d008e01f8041004a010c01180271442017c02e88b703ce235c0eb88d30eee152c65b806100c61de484441d783ce235c0eb86f311b6231c75d8eed114e22ec11e879b0f6a3d7a0f3c05d116e15340f3405d804a010c0138041004600fc02f89ed00ba07a45dd88d709fa18cc32586530ca2237c45788bf0d16231c78388bb16b620dc3d28d010b663b4436289cf1cd2093c4598ddf118513f602e8a2e83d3154c0f48c8911ad07a62ee88d280bb0b3445f805d11a607a445d84fd11ae15242898e8689fb023c03e88c683d3017446982cd117e017c03080631162162474081e911ae1ddc5d48cfd105a0e9430188c3104a20843c987a513aa39a446f86e70da613f446d41e99162162402e88d300c2018c2a48cb70ef22094303405d859a22fc16582bf03ae017c606831900ba18cc322864b11ae237c0f4826511763c1c46341e9897e130c4618abf118d017602e88d70cea231a0bbcba919fa1824458405d80ba0b3445f817700a2237a0bbc177086e231a0bbc8b110ca1dfc1d288c3192216cc48c88a70e5a231a02ec05f0596075c60683190aa622ec02e88db0b5214cc154803d059a22fc16582bf14ce014446f82650fbe12fc26184831b06230a02ec2cd117e0e4420882bf00c20174356883f106e2a8c3d287c502ee0fac0498c9100a216cc46f8c3f049e07a40fd88ae83af009402180270082008c01f805f13da18bc31c863d0a56190446b88db1176075c35688d3107220fc41b8aa30f8a32dc2a688b70a7e29ec45986310c5e0afc16582cd117e104468d84bf0f061bf44614783a0fa299a37eca9117951ab60128043004e0104011803f00be27b40eb88d30d5a314c45b46ad918e2d8c5ad88a7117e15667888f1483af018403185490b16075a0f3c5130cb9075e0f38d5280bf075c46d855900c2017c11e869d11a6177414d88d70f6a1ecc322879314f60ec445988af0a762b8429f816717f6367234ec59d0b8e16022eec5490a26354a0ebc5590bba18f46d485a30a663f8422a806b0b02075c2e382310e0222cc24d8f628bbb18f46d486450de61b9c7f08a3d011e1e0a2acc553116e15442a288d71936144e41f8aa3196d128e44b8e691129034e1fb80d2809310840248b8c88e7228444089c888d740f4715444395fe)))) (q (q (ReplayFast.packedGroup 6 0x27c2c481ff05f325f421c855103122f6c0f08987047a3104427879305f21f0415c89d50a220c12190c08501b507860c486f512f9075e379804f011d06264bf81e111de06243f08291115a10b44b6897d087225740eb8321130d075e0c481e111de1f84148842d12da25f42a8825d0cb2075c2ee82d5130206fc3fe8df8885b22b4216897c83c3333c4bf41898fc207843db89870de6062405b8fff12fd07863db89870de61f840c490330eee0a4432c81d7121220c40f081be90631edc4c382d512f91ede31c89210fc220c40c4894b052224244c186970f6e20cc62087470b12036c4c048339242213c3bc897d18ca2dac47748318c7202dc2ad897d0f522e7c31c882d816e0f1a3f0c07d12f9102613b840902a61f820c4c189011d206e34b8d630d0e13d6325897e80a7015c02984f48ffb21745b68d868517219c139828a88530ae46da435d8dda277c5f5835d1d9d0ce619c88150b35013e379804f146210a45ed47f79f1a0f4a33ec309061a19f23f6c3a317fd1f563e0908e8fa302dc27a88671ed23fba3e5ca9f07a51f0632983a304211ea605b843915991e8e761808c8f372534485854b131d081e3bf83a5130e33f42d98a0b12f22c8c4d58db90bb2081c09281191cd2088c4308f8b1a1e250a3ccc2bf1e051e5e2118e248f0f10c46b94783811a0f623bec09318f51dd654f8a888ebf0ae466f46478eee3cb44d1428d81f60a3411240398c820e9401c8634851b03ec0aa828c8c8b01943a146438b26164407b451389460f2205bc0b70c8a262a15ac5130ebd02de05b82b505ae190c0474323893e03da05bc64700720ad468e86430522191405b89711b4e2584479900d0645192621880f6816f0ad401c86430522191c3248645016e25c44bf89611fba243467a8231133a0b540df40b78c8600e43798d63056a192432287750b1216ac05b8f2900f2306c1118bdd022a26723bac55b0df20ad4317853321ea0e1415e40b7888e1be437980210c8e1924322886502ca037c05b8153103a14640df848319922672239c6330c5e2bfc673803c856b10e4319862f08e632d437a84ab0c5a0ad435744738c8e19144b886450c8600e468e82910c922674106cfdd1cb225fa011c02308e5000e001802304191dc600180231a850446001802302211d5e00180231bed1b7e00180230dbd02fe01180be8ea7008c0018d8c830f000c011818684c7008c00182628e6f008c0018e9c8e67008c0018f1a8cd3008c0018668867b000c011833c8e63000c0118c84845b008c116405b8046000c02d472f8006008c3b844d18046000c268412f8006008c097472b8006008c78540c98006008c06447178046000c53145ff800617fa38ac02316d11c460118bd48e1f000c0118cda8e1b000c01190768e13000c011881a8e0b000c0119098892b008c24a46fd8006008c80e46d38046000c6bb46bd8006008c71b43778046000c1bb46ad8046000c35e467d8006008c62f41918046000c0c846758006008c6f4410980460422339c0231c7104e6001802302710e7e001839e8ccb000c738461180062332304c0230006364a303c0231a5917a601180031811173601187fc855f000c01182ae8a83000c0118c54800f000c003451380061c42281c0030e1113ee01180030fed128e001870c893f000c382446b8006008c4e243c98006008c1e444318046000c39b44178006008c38b43c18006008c398404b8006008c02543ad80461c5219cc0230e6500d601180348357008c3974173804627aa07bc0230e5500e632386450c5e05cc01c8f43078203dc7878439186e0464319862f1e7d03de01c81ab0c5e191432383c10c663ecc0b98f43186e190c14880f705763ca42c085ef1cf60d0a0d5c6470c8a18bc0b98f4301ee0aec20b4039875a191c322862f02e6190c1488633093e0ce401c852d1e1e0aec01e85e901f20f540df86650356029a19cc52f075a191c322862f02e6127c3198de707a211044da847f1b760ce418c40398c6618bc01c8532875b191c322862f02e618cc1fb849f1c5a0eb4189803d0c861bbc75980f90c22089220bc633166a17c2209c36b09f50f0624b8172872f008c001887512f20cf448f41f18b0a0cdc2f8417b87323782032cf9f128100ae7998974802b1f041624013920e15244ba401196a62d6c32e89050a922592007c4dd09c2219a001c8991116000c450889b001e1e8c421865f0cba15342898890801f003c44f8015111a226c009801103e2019c12e888f00c62292007c0031142222c6a9802b1116000c4508013001e15245a840159136019400a80031142030420988a50ca6004c007817b082a2244028889f111615244588d5116a216242d98779104a2cfa0bdc015000622841c78065072e030200ac3c1111205ec44a8413114a226403588970732226c03280031142004400a843b1bd610543bf88908783104c452806b112e05ec44a83990006228420c83978f52359a0bdc8990826229403588971136194c03280031142137c1cb8a9d02f6328c178888f1d7a224444483c10d2a3764210889d114611ac11789d3113d104e03280031142004c4458413112a030444c8417111210c453a889088630194211877f1135105e032842315ee226c3298609015e219c0fd8fbd04e6153c053888e88272264445889b0ca6104c03280110862) (q (ReplayFast.packedGroup 6 0x2e5c040826104ba097c3f48a2b0e2238ea204c98b0c72401c0918b7885ab0b5420481828893029c148440980fa0a440df86f3014d0b5616a818286631214158837306120cc216bcc5d1bca11aa0c1c1831339081e1c786348307060c803863916ae060e05b81830c26264a0c1c183011e0b5c4ce855f030610f40bb87f505721f9448a8aff03fe0f4c103801e85af26742af863903061024758891505ae10f40bb82b90fca19bc57f8525040e0f4a16bc18305ae023a204c0b70e16264a16bc2d713250d7658d8aeb00cd09b605b844904d90bee2ec853a841701f420482fa80a701f42e7910b00a60d720c1c07d1325036e2d58c0e805b082c0c4846510f21a5c4b784c1098a12342458183109e1ed4485802d189a1bb44c781c10d0e08f433d8d49139a0a4c07b858908620964129892301b606fa232c183109e082c707818887130dcc63a4183841631340c183951315060e016820b189a1bb44c7898d005a082c62686ed0eee1e4c48581890d0e162c0c18483169608f471189d50f35060e4c6858b12160704016820b189a1bb43bb8ba510a2209c3018fbf1216152c2c58ba510a2209c4c581c1214a215439088490f5618e43c98bcf04160624343802d189a1bb443c896f0f360e64262818301720e24491823d0a0e072c880829b04b2384c085812f0e6e11920c1c20b031225bc262890b0b162e944288827191e070485288550e4218e40168c4d0dda1a5c5ed88f11b2a060c15c843d03c1060e4b7887912be3c7c6ea83750fae1f642188173047e060c39a445f81020224191420b88e606fc0358d30805b12fc105802d131a2a84626845f037e3acc789445f805a263410584bf154234c2016c20b191e02dc016845f0a76262a22fcc4d0b9e262a17dc0b7096900b6016820b191e02dc27c863b131619e452781fe805b0bec01c802c85f318ec17c402d991e12fc6268ab1047a06fc0c480b705f618ec33b840d18c61a1432c81cd005a25bc26284c117a61c643c7879308b21234522884f042a202c12984310c850bee6478685097e13e46268b4b15622b6442787930c72315c719420b84160bec4c5420b841615943bb8535037e133c5cd829085f701ac0c4820b0aca1ddc29a81bf099e02dc25f86e1162a093c5818923193e22b44c7840d0d12202c71382fb109e214422f80ef038206e43a88b6d102200042ba8521179a15e6003857a8417263425f820b0522112c4c5420b8a6a1aec626898b0c720fdc105856a8a6b133c64784bf0a6a3c4c2bc8eb3131915e629a806b0522263c2da8f13016e18ec33b843d0d06242c3cd8e228a6b12fc62685351315133e64780b7097e16244c7858b131a18e429984cf041702dc10584bf189a1b742c285df1cc9133e2398c4d0dc21b7413d85df0fa111ce05b8472896b1b8436e827b0baa1f42239d0df1e250f163de8c4f12890b1e354863f0956049401e8615067e11cc04685150292049401e80d5049220a422b8a15109904660a2863f081a04640928f3f13ba18fc20683c5046b14cc2a283d6823305142558119046a03044e8841913ba022c4714235828a196411a4119828a0eec31f84ab0cb208d406089d10ec210644ee808b023223f4111823111cd08d652a805f192d05162068659137626dc409814517be0ae411a87cb0cba20e458282c687af1f2c03c83c313a2089c1d0ca8b0cb90b1e03c808b13ba1dd41e182b3950a274211ac659136e26ec15c8145131e2f7c409840d132632ac32e893910722c1411a82b30396248c16383c30efe262a163c08b00f22a241d281e3044e2ff2159c2b9046a01e42bc42358cba20e45488d890c820f4c1eb8483074a0fcc5d2858903e226320a2c659136e051415982c713260e844328d89003a1624241811d044624e411a8b7d0d450e8632c89b7028a0acc00e88131376072c81189230aba219458f811d13160a1476f8220858f12d42d642b38cb226dc6a289ba828b051432c8813136e022c33389ba8297190415941458cb226dc4dd840d0db503960a2814b01c902fe4b6898904ba06244c282c70dee260c0e08d53107e20dc42188270f4a27843908299026a25fc32880bf0b7a16ec36940bf838209740868549167e365c5de83a106520d3405f42c78312261c37d8d6312fe262412e8e0712da26240c48985157230fc2d98c0b1296106c01ac035131206244c2865f04c221dc0dacad7032100d60c489850cbe20e454886971ac60a5c4c488430e4220dc3d2883f14a225b443b85b1099e1b4c4048803036a097c3b58a0112fe271c3628299006a16cc0af848f18162e644a583290a9a0b1a2d8c189130a197c34b8d63131220dc3d288771bca197c41c8a91052e2bd43a98c408b4b08fc0268c328a232d6c41b87a5180a20e45488297072210443a08ad715ea0644620825f0ea513b62ab85cf09fa3b3a216cd631036115a180c5bb08d50be605b863483c314cc18281e1150616c20f0c533060a0c042d289e2831306243f08290831306240f089830df225f20f0c1e1016e16cc5ba897e83c306240f086bb0be61bfc4bf82f903c2261c35d8d630c7215440be892117923f6217cc97f03121aec0f0897d0df2260c17c895d130e2424477808f12962e843ca8ae685f306244be86f9130607844c386bb0872027c21688b103fe13b417c80db0b162602216c97d0872) (ReplayFast.packedGroup 6 0x6fa067c2b910ca182c0458c60813f0efc31982b90aa60e8c59180cf083a16bc04f8bdb136a36fc13d8225077603565ee8079178a077c08c8a98819f0efc2a9864105720e8c1d286331646162406781e117b60364694808b04f636e414140cf8aa62c8c08a807d14d603540ff80d901ae033c45e8db8822b18cc2a98d51038e0efc03c828507460e94591858904f60bec6b180d51b723c5c81d8bdd022a3d5a06ac3bf0c66190415c85531aa20a141d183a5164617b486c852506d2023433780d5182d0bee2a9864105722c8c2c482fb1d4e4364292808d15060c1406a82831cba305a141c3f1132626440a2865f186620e41138a91043e203213dc3bf078601e432082b90aa6354414283a3074a2c8c2c48a1d1f7a06b40a38283060a145c5ed841d0116199c6dc83f10bda09ec4c98453071b051450f4283828e053422d8a830c160e3479485190446113414144ed8aa60ba632982e8823f00ec211811e84e3012c13844d9945616e423544659d2e397200fc923003e1194083892c88cb1a5c26c401f803e248a04fc1ff0fe9007e2a8801f05aa029c48e843908ca196431d8845014e247200fc507003e19c42768441013e1174491401f803e13b2283c92309da110405b863b0cee154422e44ed923a029c26cc2d51245007e28384410c7613644918dd10a7613b400f872d1b7114ee491845d0a6b18ec05b8b570421141e05b8f49124513b6591808e89b31bcc49680a7123a110431d80b70cee1be449144bd953e3a52216c64d1afe2f9c596418f831e24220f5c8430e4220dc4f0825b03d60a521aac189130a00244844133852604cc14d434b8d2e358c42386f10b9210b211fc95d160a2b9a004cd530382210c3908e030382354c42187210482152441f8827064e2a8c00488370f8a1a5c45a8483047e34846cb8b3f01ee05cc1b786990d361d943ec829b02b204cc0af84bd13860d547558487083e0d641a583711a36252c4b684df0856145a1acc359086112f63ec8611069a0d660d18c8b06e90d560e08d5310861c8441f88270a92090411f8b3f0d360a6c09983271546002469081730eca057c05c86991f7e19fc07b8d97106e1f1434b89c31d560d543f3895b1ece0f9c1f4834b017a10c40d18b5086ab093c45a84df0f5a12f2120c24118d508fe2a48d53107e209c19381c1154600244218721047e04cc11e829a86a715240c043278b2a0c9a004c009030108fe0d3824f1aa620e4548835906a610c407b8597047e308c60f805a86a7257434b88b506aa16ec1a985b7097a3aac132867f0f5a137c4b643599aa6210c39088370f8a20fc41388391522152434b88b5090e1a1c1ac84ed0172285c2cb858b01ee19fc21884ff06aa0d4c25e8eab0f5a137c3f3895b1ece0f9a1acc69706b221cc4ae848b091a13642768a170d36165c2fc84f982e6417a276c5f7069e1a7c218823f01ed13660e08d21167e05cc34d8765099f057c14d44638c5e010222ec10705a911262f08058888f072c676441d93ba022c3e543ed8aba0ae421b838718c10c863208d24854f0c242428460841b109478c420b874639f20fec21f202617c20beca3b184d041e0be81e502c21ea403e8291087218ec3418697133224340e0845d037e07f401c848306423714083899710a2162c4138e230c0615148738d1f06de0ae4758830483fb01f414881610f522664486845d037e05f434b81fd0e3e0c820fec90d133208f43418107132e162c3a38e23109e439c3c989d482fb05843d4807d052218ec3418039133221ec4868fdd124a1cbc283820d00f2120c6aa897082c3029c4b040fd810e23d2078c86709ba2a52053c639014d039e26e82a6814f0fb45ab80e701fa039c05383ed200e03c207ec697041601f41cb829081e3082c03e8291041a2492073c20b00fa05f42a8841d0ab6029c0c484870d2e0eac0b08291016e112407e8bab11e6111c0fe823d1796213c4248855179e1e943908c5d01ce31fc243840f120e2ed428340e7872602dc1da8cd100f2022407380f102b23eb207ec1e5017203f220ec3ed16ad05f61f68b57041605f40f280a701f903c626187a50f561d0416b8463158e03c207ec18907da1a5c1d5820b00fa0584148848707262f2c4278849179e1fac3d28c5d01fa021c6d783b5083a252207ec48707260eac47688e920da33d46ff8e3b19a2097c38840a784160fb41d580fd1e2606fc2a8807d052202dc8038b9f014d0fb61d583ed041500360e68705001a369443a4465816e32c2204c5e31d7a2c0c3d7426d847a2e5a079c0f3158e11aa105c3ab0812082c047898b04da133c491426d80d60624204855f0c7236241d5826d07de1192267c06b07562d2c6c4865a8417102410582879446262a105c639099e265437683ab050e03f45a58189005a25bc20490af11e213b4105902309b113b61d58c3514090ad615a80f0899f10242b088790c72133c136833d1245133e14383ab01fa06246c4846591e23c7c589428792de10242b0846503120a1c2068f1d099e0a4467a824f04ba248c0fe9082899f173c5c28bec850f10242b08287132a1bb42e78b850d4e1b3417784ec850f11940c483ab186a00b44b785f31b122c4c1434465875600b40358f1308ca0a4225ac63921f511ce0e5866888cb34bc0df4287847a362443c83ab03122d2c1438cf50222))) (q (ReplayFast.packedGroup 6 0x30f422b88ef0a0a03844ae8265057e28bc4bf40e18e5a09f2004c009086e2bfc54440098482248413c89870312261443b89831312003c0ba8673126e20dc3e2883914b605544b684bf12ba1f9c2088ed70e2623bc049844505f6115c285890900120ed403c80e085f7090427a898884f309044c486eb064d09064c1813b0312261400784bf121209046a941558276003c25f84df131205544c182cb048320dc3d28cff166e24dc4eb898082ab05544c384df1312352c00784bf0482151413c89211792295c42d886115221c8411e869f052616240d882898c2e142430c4279860a04ec58884dd027609e2120c15509be262426e813b097e0a245e48e49048209e674681668483137c4c48155027612fc1448b11179105561878154845f11d449b4155860a04ec0aa89210caa069612081fa82ab137c4c484dd001e12fc17d822f106e1e941a2413b801e12fc0c489850276015c0d2827913120bec0aa8921175a0d166b28fa30fe109e609d82790609069600781a51d0a25fa0d2c3050312261425f813b068a074c1278989097e04ec1a284751a961b1c42d8a91130e15140d4800f070e069430c43459312093c0aa8921051208bc41b87a514ae411c56d4289831226146a5879e82ab09cc182413b82aa3974462828906ce003c6af897e801f3b5400789891cba17944bf400f8276242400783278c7a1e14182430f88ea0c16061893685ff24240c489850a8a15344a583870b5243d2007c189130a16cc25f8d4b0d86270c42e854915ae003c4c1422f831219744c2413b8da204ec6b186f713120f141b585b3097e0b2c41b87a51aca248417f822f10ce053c11242ff8caa194c7cd841282771b444c485b3097e1b0c42e8ad70276003e082800f0ba625fa09dc9830b6606244c286d1131212fc361885d15ae04ea17dc1a113050bde0e58dc885eb193c1e742cb8312261409d8982858b0eb43b4429d821e1732141c547168d04160c4898512da197c5ad8415020909ee4c486f1085909b612d846a8483087c11282471c8908be7cb821f1d1607ea0e3c6eb0c9e2b2422b87d30dc2179472e40c398da030a0d0c189130a152448440c3818605d60c489850277354c48440c3840a05d40c48985038e262410283c51c9231f439c822919fe2ae40378293033a0a54714865f0cba030c3ab854d16b604164bf894b01e701444ae406f845207343da87b30f261e9c0ee8213163a068409d806f020a03ca061c189130a071c4c482051c920f1463e8ab919fe1ce41148e2901861ecc1498733033a1d8c3c68757038610640f0c02f02bd030e11481cd160a1e9c0ee8213163a030c0d0812e838f260c1028189130a071c4be86f109be39744b681750cbe10544a5838709fa25fa0e3c983038e31b40ac8189130a197c32e840d12fa1bc428e838703a7252c2a68908838f08a40e68205031226140f0865d0a8a08bc506898714f61ecc14d81b1038e25b40e9895d13ea23bc4be86f11ddd08be4908ba31635074e4b68189130a03040e9897c83c3081441c884314f61c844c38b1b141a24820e9c64d0de2108c26f8a9d14ca024c1ae8921015e2bdc7128d1107020e1c16941c7831226140ba865f12fa103420a84190de2252c477838706fe18742eb8e5d17ca219a0bbc937039a08a441c8b0503ba210c39088370f4a1e9c4c483c51c9213341498295163a042c332806f19dd05d66368936823b0d2c40341158822123c3ef865f065a0c3a07ac8370f8a20fc4138a2b07722fd46cc40d9845e1a240c4898510ee15240e085990cba002441c883f10860eac54888270e42237419382410b99035e4cf806b12fd035605181ed02821c4a069c65f106e1a0c3a08ef30c91033e02882d912d608245f0892f11fa25ec04d8087052226c420f81cb146e27843e28a1303de111c8598e1d07d605041e486cb14020b1414e816d0fba05d4554409f83962fda028c553013e3adc21f8f070c820ae459180cf11c221940288f3b01a60d5c1ec40d3936a3ca411140cf8aa6027c75b843f087a033c36b80d3040613b2069c553013e39f475b843d019e0ae43208a9f07b23c1c380821d01a9033e2a9809f1d6e10fc5ed864105722c8c0678e8121b21e0a067c553013e3adc21e8f0705722c8c32080d3019e14f41658fa2819f176c31a90ad0a6e0bfa04fc2b90aa62c8c31983a51aa216cc04f80d9019e1f2c1e98aff1d020d1425c85d901ad033e21e8437132210dc2a986330a7e033c21f840d057e248c1c780c10cbe20dc3e283eb013623c206cc09f0c660ae42a98d510b660a141d28b230b1216a42e3886502ee014453383f101ae0f4c20684371a4e34c449c80f504460894113824f1326212c36440d78b12120c57f801d023a349c6988223128a2e4c4a140cf813e18cc15c85531aa20a141d183a51646162427680cf0b52171c0bb805107e2035c1e98aff003a34c40b38941071a250a06bc43f0405033e276809f019e2f6c06b843d0405035e32082b90aa61f2c1e98aff03c1033e04f86330572154c6a885b3050a2c8c21f87cb07a6120c57f8e81003a17640b38f571a4e09b44ca409f8c66154c6a8828516460efc067809f01ae022c7c68db916063c8206bc553164618cc15c8d51077e033c04f84ed00f20a145ed808d136a0c14092822305ea035c17b820281af1624101818303a6) (q (ReplayFast.packedGroup 6 0x25fc01f8075130e1bac7028e4a80eb06244c2892100ea3faa01ac839160a0ec2007c989017e01d40c48985006a003c32e883915220eac1aa8dc481b3106c11d8089151902fe0c480bf124200fc32a80d91dee07d206cc24f130e06244c28035018624dc05f8921007e19544c480750cba20dc3d28df91302168c7d38edf034902fe4848189130a262403a865d15ae21dc3b889870c7a00fc0c48985131201d401a800f0cba20dc4bf80d90ca230e4061893715ae21dc3b889870f4a0f742f98143017e03742d9834481b3260403a8189130a00d42f987f1054101d60d08034807f01d44c3803f03122614007896d0822188401a887701862d6c49b8839106e210c52d87a50f8a1c846e980e10c7a03643c284af0b5e1bac35b8989044e376c57182930e12133409883e881c30c7c06cc189130a00d4061893700ea261c750800f12da2d6c41b87a5007e18b437589891bf226045268d0280eb00fc0c48985001e25b42088035075621dc32f8839106e210c52d89e10e42374c0c5807512422c8408a823f159e0b1481a407580ea00d401f8189130a003c4b684110cbe210c390818b106e1e9441c8a910d2e26246b18c051de2052203ac075006a00fc0c48985001e25b4208865f10861c840c5883914b6374c1d5800910ee036449b8eb915de04b408a823f09f22b3a03ac189130a003c4b68411006a197c41c8a910e8e2602026c13d028209a201fc075009a00fc4c34075809a261c0c48985001e25b42088706809b18f402686eb13122f2400783ab12fe194c1e3404d809a0c9c4c3404d847a1a5c0078189130a00d44b68b5b10722a440048c23130200fc3508d63089625fa01fc035001e0eac1aa4035930600fc49080351312193c0208304806b260c01f892101c200d44a58d4712fd00d6484803f124206244c2804d01e6197441b87a5107e294407083dd00ea260435d8983023a003c20d8035157220042df824f13860d44173897f002e358447740f381c200fc4908983031226144bf8d4703a5038603a89811306013408e8189130a003c43b896d020a20e441b8a910f4a37cc6028d3f0e6101d64c1803f124225fc3298e3e809b260c01f8921130e1bdc6e1804d08ea0f12026c03f1242260c37b8dc3131201d441b87a5009a11d4724409f870e10ac54a407593061bdc0c4898505fe1972026c03f1242260c37b8dc313121b142d9804d12da01d43ab8e2912fe00fc49089830dee06244c2800f1a8e252c2d48e0d10861c8414c81b10a9e185a03ac03f124216cc4c186f71b8626242e08d0b130101360c48983007e24844c286f71b8626240078b5b0d8e11d40bb404388c6291a01fc983018624dc01f8475130d00fe0618937031226144c1800f001221dc01f8411083625b44a5827b04ba1dc45b6897f00862c8201fc23d0312027c4c2400f809a26240618937001e260c031897e801f06244c2800f129600fc4c3823d0a8e01d472d892080eb00fc4c38189130a003c4a585470cba20e454887471302030c49b804d1312002475c85d912fd00fe4ae804d131200240c48985095618fc29585230dd6089c061893716ba2ac401f824712420cfc0e585150a361ec421d863302d101364ae86410d76013431283c51ac62b6c2558a470596340c41c822713e50136007804d01c201d441f40e192960624536898480eb2a8c02689090382003c4a58189130a151c2f9883710861e943908ef101c2093c72480750b66275c3f8407583122614007894b009a151c48481c11546210c390882712ba00246cb8b3f06de16240c0801711de10ec03a89870466274428b82271471038608686c715720a6409a84310ec63f1a03ac189130a0134007894b0a8e197441c8a91018624dc56b88770d2e08f4611819118822604127858903f90136484898303122614007894b0a9a257432088770186197449b8839107e210c56b8a4715222a8c39089871b8a31040c8832f04c201d42e68493009a06ec3ff8d050ed6057a03ac23d031226142a6865d10722c1408981e2801f03cc4bf4009897e003c0aa800901c226240ba811d00ea04ec4bf4149831226144b688770c42104414b80d2827706244c2896d020a014441b895d0f4a099452b82bf1242194c781407592fe252c03a8207121101d60708989097e06244c2800902ea04740aa896d1296105432f88370f4a295c490865310ee14444ae8cff126e379460287c50d2e0da409d800f11de10ec03a834910ce05240a7815316723b8a03ac3c90e921e6403a4207831226142a680e1131212fc0048175023a05544b684150cbe20dc3d28a571242194c3618de5180a20fc52885f3001e005c67c879906ed05d6103898701c2262400484bf02ea20dc3d28cff045d081e4c38189130a00240aa896d082225747da830482eb002437b8189130a0bfc33140e180121bc409d8a9712fd00260708981001209044c489830276030c49b81c7130e1d1c549817481c309044c480090c9e260c0078ee7130e435449b80d981b22422004c241131225fc32584bf001e05544c18241131200240708641031226144a5854712da105433188370f8a09e410383e684f3003c15f854312fd03864b68189130a2574132844f12fd00260c48985124209044c484e5130605544b6813b001e12fc43b8279130e05d441b86730f8a24dc004838f0c66) (ReplayFast.packedGroup 6 0x11ec004436b894e002207cc0f9001103ee07d800886d311dc004436588e200221b0c4a500110d76275800886af136c004435589ae00221a8c4d500110d2e24e80088693126c0044345893200221a1c49700110c5618a8008867f139c004431186220022189c31300110cc61d38008864f0e9400443238d2e01f456c40038016000a0c3c693030d0c8634389cc801b08a400642d78d1a0b5a163c2c70a450c3e34586de861b1114720403980fa00e2183c63f1f290bce01d82f2854f0e4c15343058b1a0cc217fc00b08bd0bee028842885f3194c68840498a9a012217ac68d18b90bc631e9084841b190479f41c787ba0832021c043038d0b563198210859718fc73042c987460bc2162c42117190a7e21f872c852318f43fd428f8ba2310a070c3a301c10a3631e8b3085172a6c0c442878c7a2f8a009c013029d09f61b68176806318fc018427b8dd60bd213cc6e91b8509a631e8784848341040b4423f9596062211bcf4702fd08ce7ea80b4845f2f7c0c54207937205da101c47d001108062408008803f007c68341ff803e1912032c01f00c9008e00f802283fb007c64b41f3803e3b920f8c01f1e71078e00f846c83af007c43441d5803e3d120e9c01f1f5d06fe00f8f4e8377007c5e241a5803e080a0d0c01f0df5063600f89128317007c4c84189803e22020c1c01f0e0105fe00f89a282fb007c1004177803e24aa0bac01f135105a600f89ae82c3007c4aa414f803e25da0a6c01f136d048e00f8966822f007c47c40e7803e195a05bc01f0ac502d600f899a816702c40fc40a78c9a0b2458181fa80d709dc32781fb04ee01ac747409787262eba042c01f1eca268a03ec07d07e201ac792407d80fa358c04280090d0e17644ce408f882e207a042c07d00121a1c6b185871f460d842c088b9184101f603e806b07ea03e405a900880fb01f41fb858080fb01ac1fa807d062a15f411282231cf23b541138867051a021461d847a810b007c03583a7010a26bc8208bf8810b1a0c09e896b12f610445fc407d80d60fd403e847d0b0a0074111407d80d614e41fa40539c5613c4821404f803e22044a0867d134500e64a18af5028500b60358008803f01f401c81bf1a6201f400f80b9009e00b45ed8639011e014c518900680a701ac4fe404f80fa262c00f80b900fa242c016898f007206fc029829119a61ed43d987790f2629ec7198183009e2dac4a64053812e007c05c81ff016e10245ba402d80fa00e40df86f30306029c4af802d010a34c2016c07d0de6060c053895f005a02cc42e80e7161e023c2aa805281cf00e40df8cff052102ce3798183007233140df40978166025c07380b7150e154404740e7812e023c3fa9006812f01f44c5895f014e060c3738b94803f01f4478801f086a025c4c5401f8166007c373863700fa23c44c58caf200d02ce03e80390ddd025e03e801f007206fc05b8551102e34c200fc07d11e2060c053895f0882025c3d9898b01662b5400f40b39216029c4af84410c7600e40df817f131e15545f68d30812f00e453d81be811f262c03ec2d5014e023c01c81bf00fa0a4412b81cd10e619a2047c7a900fa0a4401c8342810b109c25a40398cb200e409e807d011d00e601c82d5011d00e6059801f04ba381c05380850166025c01c83f90c3625847fc87a90059025e5db8085011e058416a408f931602162a8808500a214d2042c08f010a029c0c186371c3e05a2047c085014e060c3798097200e048c69d4085810a0b544af4085847a02cc00f81cb0d2e00e44398f1307f2196419e813d00fa22d438c403980720214073811700fa023c31c8b5701ce00e431c8168822f18e405b85c70b3a1be43c08e510b05039e22e8085810a060c01c8f1300121a1c45a80b30cb6007a042c0391e2618dc05b863507520a1c0914039816600e404285b3176e0be41c783a50012087c112811b01d2039c08b81750b4e0a4469385850d1a07cc1838d1510b5045e01c8d9e81cf00e405b82371b3d02164eb8039807218ec05b8635074a3aa401d85f1029a02cc0738fa3010a338201cc63b0072088c08b85f10b0a160473c8fa7066a3cac80986f30ad617ba08bc22313f21624113863b016e18d41d1824f022e053c042c3950109053e0c1802d0a1a0a4208bc22313f2093408b9013007205dc059807d19c20c5c7d1853901ce16740a78f9b00a20e2a0bbc01d03e105d631d86e7053d053e21c851681cf2bbc70440b381ce060c059814f05aa262a0a7c0510aa21f52083d0ab1fcd039e073898b016601442a887c10c763432073c107016602dc0288551042202cc21c855100a21f0405b83fb0c762bdc073828b088502ce31c80b71e260f1c0a7845d17e227dc0598d0c829f053c0c180a712bd05a678989fc82ab05f471a414f829e3c4c416414f9e26053c7f0855f2065053e0aa8e1f029d05560eb8b7082a7002c0f1414f8de602dc37387d282931c2414d90cf047219220a1c1bf128104f614889b082770c341848322826b39ec2c285811c360d940b340a98b7242f2041c23b010601ec054411d815e1ebc7708d5e820b02bc328840b1dc207ea079c2570cca0a3c5638173031a0752070c425064103760e784a2818700d432f40bf8ca63b6203ac3c1100900fe666865e801f18f44fd400992fa00fc007897f0daa030c49b800f0012))))) (q (q (q (ReplayFast.packedGroup 6 0xc0e2ed8302863b15fc189803c86371e946f98c0708d5008e05180a100450c0e18a857e85fb16540b94285862a0d541bb424b8c8208340458442835f0c4c1bb405781f20022027c5890316013c12583b502d2015c09180b50a5612ac09e864702ea06bc1d1908e835f04f40a7818d00a205844e8854b0382423c19387c1098612ec6ae836f02863a843408c5b0639031e26180619aba063202ec22501f606bc4334057816a018412583b502d2013c0c5805716060ea202bc5890316013c12583b502d23a2402b806100ba05840ba818d0a96053c06384af050a1adc0e082bd05a201de09e840f02ea05fc34583910db2191c3298d5f0c6a2fcc2f68f21044a065c7d480e906d2024c1a3836f0c0a2094410882b0fd61e9403b8ceb00d2008a15ec65305a239b2142c18b04960ed40b480570b12013c744806100ba06340b0813d029e191c20781750a960a12063c24b027a191c02b814f0b12062c02783b502d23a24030805d02c2103c06385330a8a063409e8175050a0d2435b8ea103750a160e08e69097621743bc87eb184e0b7c0c040c7849616240c5804f076a05a4744806100ba0eac15e405d80ba187c15b81bb1dbe3a8435b822103ce0d2425880fe80c3013c03080b50ca60a12030c24b076a05a4027818b016a194c0308589009e092c1da8e89031605a402b80b50756031c0dd81f998b634341bf83490d6e3a841bc8680818f0fec05a40578316013c12583b502d20f6c21a84dd00ae015432a80c706fa10ac3f78401015e0cc45ed82fd060603c415b85530dd60c6c79140c7831a062c027824b076a05a474483db086a13741d5858902c207e452680c705523d641dd833b012602bc08b8017010e07cc3ee433b89ba1ebc19d43bb871e0e4c1bb40c782c206341d585890a6602dc3d78093015e045c00b81f3010e031c3a78b050e3507e6127818d049605d40b0818b07b61374027817f076a05a474484350756162419d83bb027a07e404980af022e07cc00b8087018e1d343d28df883f3137432a840303f210bc0d2433b816e14cc7ac82bd144a0cec7298f22886b0b3c05a40cb82c20eac08b81f3002e032a1edc04f04960ed474483db070910ce32a801f9ac2007a1c2c38516f50f6e125804f049e3b7c0a181750703345c0c640538de22bdc5b2805307022c0a144ce670caa19041d384231aaa2bdc2008cf705a60e0428b41ad8c62397a0d4c1a9035a0a221dec81d03f5092e12580b4870b18cc7d481f5015e06921bdc6330de231a41bd8b031db9092e1c2804f18de173c2d9854f05f20154125816902ce050c09e8a7b2151092e02786531db2013c1c280550496093476f903a870b062c2c483850596048a1c2c3ab0b12062c34b83bd070e0e1474482bd16850ef62c4818b0dee153c87a439f895212b4255865514e20f6a0cdc2d30779036e094854f01b600f2032cf591b81018e29082fe809f05dc0e58063005a078c0bf813d0d1601940278123031606242c4819b02d23a241a4847507ee05d46fc858f0b1a21743c98cad192a1c3a0cdc1cb0d1606242c98591047a06443978793195a02243874063809e048c0bb818b02fe16240318169033605d474482eb027a078c6fc885b10ba1e4c2c6858f0396236417f81de83370194031816908ea062a031c063033604f2031c065076a018c0c54345881a2cf40f941ff86da03ae1a2834b007901960328143182a013c0918177031605fc0c4858904a208a407583b502ea3a240b4858f0b1a0bac09e8df910ba1e4c6568ca90e1d03ae0bb814304a203ac0eb8e9f0169075e0b48177031211cc09e40eb8316162437b80eb06921c8a075c04f02460e4c0a1822902ee09440328c1502fe2e0c3c78a45169e40b2027c17f0b12062c0bb804f059605a403e823d0396066c09e802d00c6050c12883b1028606243c78a45042a084c075856f0e2a0e7c0ff406380c602d20cdc1770396062412e8668809f16241da8169031612ac0bf852b027a05d40f18df910ba1e4c0bb8b6d08660acc15d88610e42216c3d3885f0c8e1904214816115a22c840278cb500f21c6a027c17f0b12062c295813d0d1612ac2c78327074627440a782271d42026c26182950526066c0eb85fd025e013c161873e85670f4c03c82b28867108c21d814f1766045a214c0510169109e05b853280b3109c0578058884f1934057843309e635c210cc2191982328a212c3310c69104e2998da306821aac6cd838a866f08041b683370eb5102e5bc8c0307fa1eba1b0c21d0d620d8475044098a9e0fee329821087f30c7c33543f7844e08f435b816887eb0c9c68643f1834a39aa13bc64f005a190413b8a9f0d6e07ec1128247015603fa1f6c7c11a190f3e2c7858d01ed0f1e0578f98867f0d7419f8866878b0ddc7c78008878715b45928f3d06d90efe48189110a9a254a1ddcb030bc640f21d4c6eb07510ed60bf858b02e90ea632584650dc104ee09d8466874f0fb414f8666874b18f42d482ea80b313cc02c43958142140a1a6c3931b7a3862192c6611072296c1a68dd5064a1b4a194c601065218121c6c1650696145a163c2c70a550d8e7778796861b0d8c18642a78d220a9a021c27700850b2626e82c88717115425b40ff88aa03fa1bfc45507510c6e22a831a862f115418b431d88aa0c72004c47f00110dde23c800886db) (q (ReplayFast.packedGroup 6 0xc625580310dd601fc143803a80ff0e8c326842309be02f201dc031095600ec21b82c70db500ee018863f0956394c01d81770b46148c11386eb0c7e12ac729807f087627742d7812109c501fe016817f0d22053c1cc81cb02c2062437581fd022e026c10e828120ce09445ac80990f3a1e8426087a70f12085467580ef030d017e34a83e2807700c4375863f0956394c01d843b13ba16bc41a403b806212ac29182270dd608745ee81fd17ed00c601d8429007600c421d863f14aa0ae414f89dd046900ee01d8031087612ac2d481ad060d00ee018843b095618fc01d81e3027a01fc05d805f029e1fb404582490295017e01d803103c604f4255843b00fe02ec0a1817500be031c19340bb887612ac08c80bb029d046621d84ab1a06168c1838ea1064e0aec71a8a77056501fe03f80bb87460c1a03fc17502fe37e442f88270c8e013c05a830705aa151403dcb3f031900ee255803100760e8c04a403b806210ec255863f00761594681822700f62f7405d8959135a151c3c5807907aa1f2c154807e817712ac018843b007601ec5eb8bdd1a06089c02f8327018209ac71a409588760c1a03dc5a31a060c1c75082bb077e0f5a01dc031087612ac01d888512b226b44d3892f12f6151c14181cb082a20e441b87a713c2380403d8c1517ae0f0c4a2839b16420b0c11480a1030d01ee4bd8959135a0a0c41b89e11c0220e420a81cb0a8e269c4428307064e07bc46c82c3154a2c84050850308d605ac48b403b860e0c9c06083c510ba2b5c32f8415040e25446a682a1129e151416a4031895618fc018843700761bdc1c38d8f0a3e04843b0403b806212ac01d817703c604f403d875f029d01ee0e581170fc62db442e8e35064e295201dc0310956071c01884370c7e00ec52a82b90b4608d201dc031086e12ac03d8a55057203041e98bdb011a26d417d803b0a8a046433088370f4a278422083c51df22caa03dc4ab0c7e0c9c1e88cb5136a10fa018c4ab00f600c437b8fb5182a056c0fe809502ee04f408b814f02f6026c5ec80ba82b71bdc25588a908460bcc2d48f290d6902560fe8bd7182a2f7432f8839106e2c143d289e11486284c3638ab9097e02ec71a815d0992247c4b982f7164223641e48095094502ee31f832707f501ee255863f00f6078c09e815b074622a4211845d136a0f4434682bb089a02ec2d184388177045c0bb80bb0591113611382290446050a0adc17702ea045c25581fd029e2ecc04d8b6d1c2221746fc817f1a06168c004814301d32c0439c407b895618fc226807b074622a421183d11a060aec794407b889a03a425581fd0cbe20e441b8841160a27843e28af90002340c113815b11fa25644d6892f12f6284c03d854701360b0c675850304d9056e2d181fd0cbe20dc3d2815b0d1a10d20adc1fd0cbe210457c800110861c8441b87a5044e3a8418f815b0f8e1a3426190aa82b71a340ae844f1572056a226c0e9095618fc22683a31152108c1e882bb1e5203a422688a9136a088c5eb8c1517ba03a422688a900f20efc5d682c908c62512164c4230c363fdc16484bf0f4511360fe865f106e1e944f083c512f611340f78a1288c708a43c540e9895611740fe865f106e1e944f080e91a06168c004844d03b210d65808ae881d311740fe865f10721e9c41b84ab0c7e118c1138009182a2f5c08d89dd0d5e117c074843508832f5c3d289e1089a11046fc845a82370c9c092811b087e0f62231c327095618fc35989d108be26d429783d888bf0c9c1b6843f0a01002619384ab0c7e3a8419a8a191b5a330c004445d864e12ac4548351136a0db222dc8f5124e269c04d8fe3164105ee0bb813d022e050c0bd814e88af265412b893888ab26b412b893e88a73edc4cf415b8526056c14a415d91da38d447e415b82b60572161c663106e1f1427f895912f60b0c2608c24889f26b471a8974889b23f4226892e878718fc19383c307a911364a2906712f5112e734896e887f00242b6836c878b10fc1f343c38c7e0c9c1e283c307a1111e49c83330e71110e221897312ea2dfc49a4443898638d467f8f891c8624fa220c755127d10fe34684c31fed0f9e4b9891f12ea09746fc42e59c6a25ba05ec469169a299203fc9a7027a168c03f8959086e0ae41eb407f934e2a7c6818227027a19744218721106e1f1441f8a5101820c9c1c7841500fe0b8c17283e707d60dbc25f80bd21a20a6a05ec159017a3c3428b407f827a19744218721107e2a8c15f82c3122e0704640813300fe0b7c1a9407f933e04f432e883f104e18142d981a71abe016c800807e87d304f448b8b011b2d0e2609e85b71b2e245a0f7c9ad027a256414188370f8a20fc55184150a8e269c102839903de00dc03f85b70616130416183710e7900de0a0803683df26b40dc81a302f2245a03fc399027a0a0c41b87c513c220fc4138839160a10542a38885079211ac21882710d96072c46c8503014207bc1f483eb02da384c1c4823b00fe1e2a1c4c3cf0712181a21ec65307e105760ae8708866b0c9c21e89b500120db419a8500887b0c9c1ea83d90a0a0cd41bb43a18a6615141d0426d84b209b221cc63f007a2a7c1ea81250d6d10d6812821512690fee359837706da286483743db81f227721ddc31506ed0de607c85a086d329ec5e8433b862a1612180c5bd0601) (ReplayFast.packedGroup 6 0x31c00c81ef13b6041c26287130262434414c41078cbe210c39088370f8a20fc413883914b61c2414c8293044e08e40b9876509b2057c2ff8b670b12032624186b68153197c41b87c513c220e458281cb0bd62364709872a803307a44d389ad12b2197c41f8827018e267c4bd896b17c2221431e8697069202a400c892f0182041a00cc6250cbe210c39088370f8a278441f8a51104e20e452d854701b2035400c82ab149605240b984950eca2d9c0af40198b7215a41e083c901921da43948b4502be05241588dd5142e0062063c95906e20e22054c34903d2197c421872112f625644cf89ad12d62f844d388850c7a0814054892f0ca6030435b821103f2089c0c78ead038232042f68133032e09c2054c65f106e1f144f0883f104e20e42a380d9039603541cd80a90556292c39540a98b721364064850301421c4a03fc3bf001209a403f8349018e25c40f4866112c208fc05480d78d16265a054c8370f4a20fc4cc88270c7a186c12780ef0d6e3a8418f8997144e02544a7407f83d2198441b87c50f4a20fc4138839160a296c346807f146602a416180d7129225cc4ed809481af0e4c3468e69098638d472180691a9a069c69580d913b60f2406e8e1313d902a63d2868d0f8a254c4ba844f180a276c6f984c304be0b5c69583c901ba384c05440c7801207a431e8349018e188c312868b12a226844b980d7020f3cd435b40d78012258c06c8661106e0f341a489e1107e209c41c8b0514b609a42c489dd0d52030407c892708b6384c06a8dcf02ca27b409582b11939031e00481e90cc2210c390883713c21e9441f8a51154620e452d863d018e035c083895112e6301477883cd07820f243b486cb023207940b78dab121d046660280d910fa3f8c4938ff116422ecc1f290351ada0522083c0090c7a07a433080c701ae0d2441b87a5107e294441382690d2e2cdc2da8df9049e03bc35b8ea1063e041c4a4887507ce03645258ef1012a34343038173092a20041c782e70e4e2d9c3c84107869218f4134800903d2198406388370f4a2cdc6fc824f01de1adc750831f044e05042da80d7107e209c11f8391144e292c778846b02e63e8404482a90741025659b8df9028216d404a40ef93ba1aa407c822081af07a433088370f8a1e9441f8aa3104e258c237894712b637e41508e55079a3bc4127891d07923434365838f0f5e05bc482809316a2365c16f83ea818f0d2441b87c50f4a00240f4863d10fe254c4d0897512ca30146f980bb0ca6030410881f90d6e3b7c75682270f5e17b415e8093032e0e84675846b0102140a060c34904d2277435480f904423b7c1aa8c5b040502ee41b87a5180a21fc4f0883912522b740e582f701420e6c28940a9992a05ca04acef101b2292c324407f92c62594721895a8013002403f818a81072c6449c407f801201fc028898a80ff00244c5807f001225340548083131e1ba44708db08107020c0048095127102a60418009127225342d4898f012b151c6524083812a0144041409580fe00244c5894d097a263c2a3865d107e2a8c41c8b05012a253425e898f0c7e2a7c35b890b16d6089c4788b8304ee248a04ac64b129a12f44c785470cba210c39088370f8a20fc4138879005a18fc2c485a313ba263408080a913f60e3c1d180c1028a03d44858c75167e0dcc2d98095157a309204ac02d097e131423581730dca08e482d408d81ba076a03fc07f010700244c5407f8012014403f8f3b0b5223847508a9f13a101fe00489950306320c1488447131e253442e8547143501d61298d7c80c3018412d813f1641018603a84d2800b001415181388087295c491403186f203ec7844009895600c400482790a46010c375807f17e600f4092812100c210dc15c87ca80c32fcc32784e308760fc2004c0090b520b2a004c0090c7e0e8c5bd8030801300c42558009086e018431982b907a6020c14f9075007a0e0c2598f8d061a3b7a041c08300c32954004c009027a05d40a7808d064e130c04a806102850256193814f02ea00c4255809510c21c8405d843b031a070405a86330c7e1f0406383f7052614b412787f6817700c421e80b4812b130c3468e692156191a046c009006218fc68680b4801300c400483270182023405d809501a3217456b80bc8177023400480c1064e0e3c4d68959201e251414182290d2a13a204ac0bb0986110c2d98b890b4615fc6ba8d5e811b023421d8009018200c425583bf017a20dc3d2809501a21f044cf40d1818e14b41eb40c78a4e107205ec3bf0cb9025619384c30d1a10ec31981071c6a39a412785b30a861ebc0fa8ead1d820d9c0688516811b0024041c0310c660fc2004c4ab012a00240fe865f10722c1404181bd03fa197c41b87a508862d0405d408383fa197c41b87a5010600c484780d6810700c4041863f09560024641908f066a340c5c484bf20de0db2041c1fd001200c4847899f0ede3054229861a801312ac04a863f006234340f284ab0012020c2d18d031d420aec04683d8810707f43b781fd133e1a347c38fe7007639a426384c9049e21d44a4897512e623b432f85471de20c3c41c883f10820f04582882715f21d2c1fc8a4b010603da004c291095618fc0048d0313a20f6c22f40bb83b239a4362809984ae24d2046c4ab13a2091c046408b84ea055a01dce3512e1))) (q (ReplayFast.packedGroup 6 0x2f5a046c00912d6168c0278e4d0726336447e842f1f4e10cc112886702fa0084072407b80320024025896b135a256473f88430e42106c2a3807700f6089c7ed407b8b4618f468180b70906025a03bc019009626b44ac800912d639fc41f8aa3104e01da026c04b135a00640268945001225ac4ac8c6d1cfd01364bd800912d6256473f88370f8a01ec0268be110861c8441c8b0514b6106c2a38885009e276c047875917623e842418d03044e356404082c30e120a6c0af87630ece1d142188259014a33ac046408f92f600244b589591cfe20dc3e2804d107e2a8c413841b0a8e159448b82c3038205e41a981a305c2016c302407b801225ac4ac8e7f10861c8403d8945177e245a03dc97b00122f844b589591cfe210c390883f1546209c20d8547110a013c4ed807717623e842418d03044e2b8c14982c300f61c2203bc5a3122e07041a982e107d1012e00c8009011e0344130825704be01dc098893305e224c45a08e7f106e1e9406386c310861c8441f8aa3104e151431e85650d2e24ec085890113b6131c59f83c100961da440a81410326166a098c077003218f4068824f011e013c7fa83850d1a097412f82610012247448d886d1cfe20dc3d286c3098e0f0421887691cfe210c390854713b6106c06c80f70e1208e409840778032168c31e80d104be095c130808f0aca002434b81e900ee20fc41b8843104e2a8c3d2872102720bc449a8931079a0f040258769102a2d0473480b7044e05062a2890103822cfc0c083290536166c00b81e0827300240f4825f04c2013c346902b1cd21b0c4a4887512b6131c2a389db078229343b48d03044e036438481318536405c546410f81f200f2085c651084903a67cb886681a300645a080d10e721b14346804f07c5031e34783e2814713346028cff07c5025626680a30e25023e00c800912a6259420d808f127e168c17885450cc220dc3d280e8811f00244b289530032023c1278fdf1c1a20dc3d2902b0c7a013c734838512e9023e004896512a6006470685a3009e20dc34687a52009013e2d1863d016e16141898ea08093023c2e140198012006460a804f02fe269c4a889a1127a08dc4b18f890a8e1dec560883710861e943908ef11572243c0e08c81053204341158e2913da0f0415883250ed201240af404f80120064843804f012a256409e896b1cfe20fc41385470556292c4218721154620e452d841b128a221448b81c11b2e0dc4063825504a611ac116817303020a6c085810f1bad02560278959027a0064843800912d639fc4218721107e2a8c2a389450b6e16e448b81c1018e09541e087690302005c04a40c7827a356c73f40b786921ada04ac0d90452133a03dc4c502621c4a027c019210e16d402783bf00f62eb44f4407b801216d460a807b1cfe20fc41b88270f4a0aac39c886f17de365c1b8809480f72eb47ba404f809e05840a1873910be209c7f2818c80ef0efc330401f803e0c6a011c00912ea11544b289ad02ea30543308ac1107220dc26684cb0f4a2784362861b0b661704235801f0ca6357c75682bf1f06085c3df401f927e21fc49481d121d60e6c1ca40198012006400f816102ea02dc03b817f027a1a2c323817502c2013c011807b10421e94362824f086602d203dc64702ea013c03d4023824604f4345818903c605dc6fc81cb10ba217c3d28b6f0f262db44138305192a384c6e78b3f1c1606aa00fc0190012008c00f887d134e25444b185471cfe20dc42187a50e4202dc1c989db05ea1a3477880d909fe0f041e4870913da1da411c829b02be33644fa8071855a037200fc0230032002431e801f110a25ac4ac80d90a8e39fc41f8827016e276c038892f018e292c07b81730eca1f644ac896b0a8e276c73f88430e4220fc55188270c7a245c0e08b3f1b2e16241b88139044e0a4c099829b06b2057a09cca4d0d6d031e2d9899f1a1a031c6af40718a8e276c1c986911cfe20dc4f0883f104e20e440787bb160a03641ee81cb1ce623640388a4b05fe2962038c1cb0d2222142db85b90ae215cc2b3806108ce01c43048e1301ed01c6038813704c502de31e835106920cc405b836d043603e4748401f877e008c2da863d0032002409281390542197448d88370f4a007c4a74139801239fc41b87a5166e37e425f824f016e39fc41c8a5b083628cc41b87a5166e131c2da883f104e0aac3458094816f09a431e8349066203bc35b8377048e3d6469d80b71b8104962da82a1123a197441b87a5003e258208ccd53038213fc0a88107907e20dc26488270f4a0ca46cb8ef10f0d008e00c8009004618f41df807f935a25944a9841b0cbe20dc3d282f510722c144d089db00fe266400fc68b0ca22dec0638e570b661b14127801e818f0b3c1fe8e7680ff26b4345887f1fbe24a436281cb0cea384c64a80f680470cc469d899880330064027817f02c204f40a781750b6a008c0c6854b1739008e00c817502c2008c03bc54b0319008e00c813d02ea05840a780090246103c0bf868b07221b640278023003202d41a480090032048c0ba814f02c218f432980c10d6e08440fc8ea105a2063415e81c100ed008e09e85b50d16078c0bb86c50396217442d885f07362db44138b211b9e008a00cc63d001207a403f8885134e2f844b589ad12b225ec32f80d90a8e20fc42188270e42) (q (ReplayFast.packedGroup 6 0xc7c1a0861f077e18d47f9865f00fe13fc1c78839106e296c58287bb0f4a0e840ed8153039e019c5d7801500060bd4778804f08d6163c28182ad12a1019e092896280bb00142c4898f009e08bc32e404f907e209c1998bc1121500ee0028995028a00ec32f88370f4a0ccc225403b800a060c31e821d06c20dac4ee4023800a00244af40199f6e24ec35686c5033a409a00ac39309124282002c0050dee16a45268722800f03ec1ab836c800b001400a80b4800b001c00280190412422a00fc96113ea23ca003c0070b4602944ff8f9b003e39e47d385ee803f013c10f824701fe0892003c63d000a0064003801f1a6e267c16c8f8713321a344cb890d0a92046200fc33116f5001e00a899f002a007c7c38006803f266400ac01904120012003c997124a24342a482a0800b00140dd8009000a001c00c80b50c7a01dc00f4005800e006400480050046267c047801480470014011800912d625ec00c8c15134e25145ad883f154620e458289ad110a0b64807839b04522b4c0ee8081093e245c39285491dfd008e0048005000e0064011899f0c7a01da011c01f133d0016003801900120014011805d00ce023c28788370f4a00ec5c484c30131023e2d1863d0aa6194c30f82b70b0a2e2c18b406792b624cc26180d119fd017601180c7000a168c003863d0032002405b822700ba00542878839106e2c143d387a51712019c793850e80cf1b042f4893a802b0d242d180150c7a02dc2a9861f007a16140908d0d06ca300c17681c50a2d01760048f6c8047001400c82d90012013c05289ff0b66008c4b0850f106e1e9473480a0804725944ba87f316b500160038005018e002402e802300ce25cc49a85b501a21ce2033c007000a031c004801900ba008c5ad883f106e209c3d28df301463bc421887d71f720b642da8bef0a9207046cb832906e9008e4d08975127e11542088b5b004620dc2a287a50e72350430d405d88de03447ba4005840a001c00c82d90012019c047805d000a25cc2da80a18d1a004c4838011138613fc0e0810680bb00640038067003e179c28788370f4a035c00f834904d218f402e408f800e00644d089750d1610445ad88370f4a1f1404784c31cd2309c7f385b3057e154c3e6408f93421a2c13480070c7a00641a4801f0bce017630d824f01de02dc7508383056e0174188834680cf00244b1896508de256c4b0801f098637f40a8401f8182042a003c01f029e001c0dd401587060adc00a4007800e029405a400782ee078c004812302ea04f40c4817f1bf22184390868b10b621745b68793039638045908ad117660e6c64a80a1093e001c3b18773011e057c593816c803f0024033801f012b25ac4bd8b5b10722c140de401f8012034403380c7003e168c21a4067803e02944cf801f009e0294102801905b200240338095000a25c2052c5a30c7a006430f82b71d4204d2002c3930d1a2d6c2618839106e09943dd87a51be630143638ef1000902564ba8fdf02e2113a033c04f0d1a256c48e84c304ba0344363401f80320b6400480a5182a2f5c00f8885134e25ac4d68be112f624bc4a2841116b6074441c883f106e210c3a1839b14b6209c4f087c50e42374c0338be920ce0354050810d0946140c24f87670eda0f3c0478bc102d9007e60a800901a22ba400480bb012a30544d08975125224fc5ad81d1107220dc3d289e11b92007a05dcc1512ca11bc05d40a5814a267c00480a512d625ec5ad88370f8a20e43dd8b05082224bc5f089ad134e2214102801905b2033c34885eb03961d7464a88d9021a02a4072c0e50616130470e846701420ad2072c25901ca09b2054cb5b10722c140e58c95106e1f142f589e1107e209c40787bb14b6104459080a91c2602842c68309054e12146ea857709820abc0cc8602821b16e451584d901cb0f242818a0101420a941f540cf803224bc13483490216277435480cf01f20594095807914b1029600480a51f0e25844cb89711fba05c45d340a58012029406883c4814b006413480090d2e0d2408589dd0d52040407c80a50c461894345887d12c625cc2088b5b107220dc52d8b0513c2384c22d8165025601e446883b706561252052c019021602941348009012a02ec0728927123e2d6c41b87a51bf2093c077410b8c7a02dc557861e81cb002412e86c501a3217456b8010817721cc4b1895b123a072c12e82a116de1b142a4885d10b621845b6839b0e422ecc59080a10af2128c3b3808e812b11bc2da85bb0b7a25cc4938fe303962d6c04a8839106e210c1e48b0513c21c843658c9517662b4438b816c814b00244d0896512ea1a2c5ad88371be602ea04bc33106a21002047c1b9219e043481a408d992a297c6e9407b865a0cbc59d401586260d1a002c417000a0052026cd3316b5012e19889ca8033002400c808f0032012c0ba813d009a01ec0a18257070101ee09e804f0b462dcc7d3807b095e0c5a03dc5a30c7a3e9c0c681c107ee07240bb8edf0865013600c863d009604f4004804d03c6095c0a1804f00ef0dfc686404d824605840a78175027a06ec20785a30c7a013c71a81551c22217442f8861179e209c390804d07c2120c1fb8c81031901362d182dd05b606342c081c12145012e00c8009009626b4026807b00ee0234047c5a30c7a427c213408d92b2151c127808d0866) (ReplayFast.packedGroup 6 0x4122052c03b0b2a122c1f940a38076130c41c883715221e9452e8d490d3e289c17e82d68143001c04cc303197d022632f828b036901b63b8892280d300ec10381fd039602e411e89cd178e37c4427884900da2db43d2803b04ba295c3628ab9027e0f7c2a0403380062e3c7be402f800600ec44189431f1607341148c7d0e7233fc55c806f204e020c14a819d0e661e340e1802f0066384c67480f280cb01a4044806480d31dc448d404980761f143d28399098639a43a080691bca012201bc7c50f4a10541cc8099006e38d204ec2f5061e19d412f8c3e81331e9404486751cd1022601d87c50f4a10541cc8e351cd201a46ff81a70091020e01d8b068103120c24383510046019a03fc245092202246c0407d8076106c3308839160a296c78081b716ce336456f82ad039e037424f81ab04861fe4619406786620d4421583870a2e40541b6405f80be01963b8891e80bf00ec7798df30df90176329855719ad016632f828b009f044441c404b86a20cc4202404586a2012a01dc00300f9008e1988d38803b0cc419f83bb06da03ec433400f86620ddc1b68d4f1f0100264b2841b12a5001608f820c8007000c0028287149a000c002828d050e04a4007802d001205341c5803b17e50016002818b0006001402e801c800b0074007840d000600240028ac903e205347f980af014e013a002c003003a003c004800503e205347f986d500b10016001801d001e002400280231fad007602f818b00be011400e80b480bf003c001800900be05343268ff3033e262a02fc63d000620bc02f801d00061bac00780091fae193472584f71a122c5a00ec0030dd618b45f9800f081a18f432583a905d6277400e81210a32138c2a98a1c80bf003c00480451fe6262c0078009008a08240a6404580061bac134400f801e062c00183a5001e01140c58003001e017600280b4808b003c31e8003031620bc007817f016a003c0bb800303161bac134814304a218b41138bf3005a017c0e5800902460e4c0c4863d0c960bac68489dd003a040409084a1029e378c817879d1c0201142428b830f1e1e4c522902d09f614842608186808b0624128902f0f3a38043f481cb07262e0c3c78a45205a084c29081850e55003e007898b0006011456480030dd609a414081cd0c5a089c5fb4045801e262c00186eb0c5a089c1348bdd17ed003e31e8003001e0194146400f808a000c36a802d00120dfc007404580ba248c022807f1319018632f883713c220fc413883914b603d402185fe808f01ec7098338808b000c0e5805d005a362c32f883914b6020c5198015072620dc3e289e10f762c1435d8067008a011c12d85eb00c207b47098137013a04ea033c05d131e000c0168d8b010608bc001802d0726197c41c81cb11b21f3c52d8a33002a20fc41387bb160a019c18585b7149602046598461093e0f3c1dc4081800600b4242806303bd019e00181cb005a197c41c88d914b628cc00a883713c220fc413863d00ce0204659878b0906121411382390d6e03dc2c48dcf0861023e1c9865f1072072c46c87cf14b628cc00a88370f8a1eec0478547021a02a412880e4811f072c32f883911b2296c5198015072620dc3e289e1107e209c047849f00ce0f3c07a408f83960e4c0408cb30f16121411c872a8107002402e895e80ff415400140678946127c1e483cf1b9d017631e80030dd618b402e806581b60a1a02ec00307521bac134862d044e192c0028d0917ba18f417589dd003a04844f988390cc2151450e85190a360314177853e809f101c2248402808730a402d403b8dd210b2011c40d000600243758e4b1dde338c66a827f03e60df4078400584f60ea42f18b02800700140c5803b0006008c2cf80050012013c7f98d31127218f42ae84130085013e00289950046002400280030b3e00ec31e865f1072296c4af8393009e0ecc1548b431315013e011803b0d1a20dc3d288390f4e000c2cf8c2f0906001401d868d0046000c0048459008624e422b8b1c8087340c7a8863d0b3e091c7508c0d0b4216143068064807700ec0028d31000a24e201dc0030046167c0218023000600c401d40438626161201dcea10445008e002818b000a002402e8005132a197c00280231272019c00188370f4a262c68987388047013c01d804300460e4c03380030b5218f400280090a9e2d0c68682a9131a197c41c883714b61e941db8a0900fe093c205837e80ff2e9c17285b30239019e002800900ba010c32f8839160a296c002800912be262c1c980030b5218f40028b4305520ecc24186b71d26248a021c0050012010c02ec14d1fe608244c54043808600144c640438086008c002898b0006197c41c8a5b160a189c2d4863d16860aa46c883b3044e0322027c0051329010e02180051316000c002865f10722c14041854f0ca6300c64680bf17f60ef2021c005132a008c34580051246097432f88370f4a278402186c5157217043ae8ec90da5000e00180050306265431e820f032a0d7c49c4003800600140c5403b800a262a001c005131600144ca8009009e00ec001895f1cfe2634199894d0aa606cc11782a11245000e0018005132a20dc3d284468077000c00281450ede00ea027c005131d00ee2238994800700140c189950012081401d86510c7a0874241805d06c21ac434682271d42)))) (q (q (ReplayFast.packedGroup 6 0x303434e803d01f2015c037836c811b00bc2a7808d02520b54003834b0192079a094c16306ae0e1c22280eb0a2d0236073854f1da2023409481a301d6063a0d1c63314cd063e768854f10ce00bc05f813f00ae35d429e413f8a9e21940d480c9043d04a6017854f06aa0b5407580bf86da0ddc07c8bc31eb21142046c387088a01743178633181a1a74075803d071a015c037c355063101761478e20805f153c3288351066228fc71080fb000e0cdc1a585c70b3a0c72014c00f016e00a406a894514f620e4017897b1b9a2d6c47e80e712d500be01480d5128a29ec41c800f0a9e02dc022806712b223f416289168053003c05b802f0052033c060814b045231f467f8739030a0734094806f204e0a54399876300ba03bc20c8ccb0cbd017606780b901ce057c0728155011900a601780b7001e08f405f802903fa197c09c8839106e2b5c5488b0514f61e943e28fcb0f8624d449888e70322061412f839d03b61fe43158dff086100a611e805103a6197c41c8b0514f613bc02e8028817f153c05f80e703d2197c41c8a7b0582423401440e78c822384193834308763ad41ea40bf8172153c1c380510d3a02060148a7b0f6620e442d865f1576095c81382950e72170409481b1025e16cc7418ef4805321bc4998935005224f2018c17f0df900be05b800f0a9e17cc022833100ce00c407780c1005e034411481cd0a9a27d43c580e500f219041a1842307a900c605b800f0a9e019c1988351008a19440188bd7011210340f9804b068635ec1b640318a9e019c1988351008a02fc57b840d0846197c0188839160a29ec57388e680cf0cc4328842f00cd01c6028840880cf0ffc2e5804a80630cc432883dd126606840738839123a197c1a280be801f003c05a40238b3a00c419d90d2801f267c0078067004621ec06d899712c225c411e80299de610445ad8139107220dc56b8593152205fc35e81908047019c00780b706a20cc443d80db132e258411e8023129e383420d883915ae05ac09c8a5b0ee2124438a89251cce23cc00f80710051008e06d887b06a202045b188f3004604ae7ee811388e62492040c0db10f620e456b8a910ee20c8c040892480cf019c00780b70062044c4b8887b01b625845ad8ad70255022e7cb886706ae058c055808a825706441278224822700c41a8833103fd019e4cf80670169039e53d885b0f3a07341338369027e30a40c74067801e019c07381e918e103b60d1865e81cf019c00780b7070e157407380e5019e03040a58b5b045231f441c8cff0e722c143d3812a81cf08f449d8a7b0f6620e442d865f081a074c12b8cff0e720a4c25f85b303620e34766406780ce036a047c93b14f620e44a78e0d12c1019e11e83dd011e24ec53d87b310b6265c4868fb701da019a047c23d0be6159449d8a7b0f66216c041801880cf020c0c7400f801e02d2012c143039a095c334400f933e02dc0da80db00ce0e9c00781ad10822be441c8a91064e0eac01281fd0002253c4cb88f3121a32f41918131065e1734089871c804b19040124067801e0c9c320808f01ce18d2007c3a7064e108c125834300ce108c1a8800e836b02dc1d381b5036f06b441c8b050346029a0dac0b706860e9c19386411aaa0d4403c828917ae036c11e8bdd084602240ee8b051072092c4a78c9b0842238a0d6c2330cbd068e41c814d94f624ea05bc0b70315034e0bb81e308e502de4c5854f01ae02dc069895f090e2f2c0b5884f029a3fcc3c981b30762248a069c0b701ae08f44ca8879131601444a6890b0d3a153464d898d02f620e441b80ed091a2a443d2830f0c860c8205bc0d7047a265443c898b035a068c4af865f02d604e441c883710862b5c2488b0514f61e94390806d032224e4041825f016e25bc61a817f01a610c46bc8196835b265443c80d7131619040288327129a242c64d8ad71a1a01b205bc3310a9e02dc05f835d034d06ae32180f709161a920d3c65301f60cda0d1c14d1fe607c419888c8816f00c41988f97016e3e5c00e8867023e09d411041a181ca29ec499419f9fc60642074c3a310a5014e1bd86f10846137c1b18053073e0d6c16940978c1e145a047c3270686001c018828501d1019e32a842307460d0c1a880971cce0ddc0338d4e807700ec047401980760062001c00303ad067601d834c810b00ec0424039800600e2037c03b00dd066601d8a26832f00ec2d2419580060e5a0c9c03b1d91063e01d875681db00ec076418780761c620c2c03b1809060e01d8ef082ff00ec6f9417d80062e3a0bdc03b0b3105e60018f6e82e300ec1cd416f80762ba20b5c03b15e905a601d90e082bb000c809415b8006444a0abc0031ea90556001824082a3000c0ea414b80063e2a0a4c03b052d051601d8b90828300ec711413f807609ba09dc03b1a9104e601d8c32826f00ec514413180762732095c03b0bd104a601d8ab8824b00ec3e74121807620f208fc0031875047601d8a56823300ec400410d8006220a085c03b0d85041e01d86c48203000c0d040ff80062692079c003125903c6001816881df000c47d40e5800625a206ec0031355036e001899c81af000c4c940d5800626ca068c00312ad033e00189788193000c12640c780761a7a062c00312290306001894281770c9c1a18376816f0cfc18a8200815300ec42540a78006) (q (ReplayFast.packedGroup 6 0x140e38edb01c1019610c80db038e120c1058545047a05ea02ec0010b66275c323405390720042027c001127e29ec026c839017901060e581710a0605b46c2403f8d7e25ca01ec64107e90076726801c805f13fc052864880530cc41a88e66800f03ac003402780162964436400786a20cc41b680f9000e00f2010c13b158a05240b9400d80022662003c331035d00060008e9f016a000474f80db0be60004016800d000e00847eb805912c10086003800d000200b4035823d003e20e441d401f952238640d04007800e000400683a7003e00840fe865f10722c1411e90d6804301ac0fe80ec803f001c000801f004e010200fc007001a03b41d38029003d00360008e9f01b6000474f8001000e1bc421684df005a008401f903f009a00340f98387013e00bc0a38a02809b000426f864d074e108c0cd403f80021bc421684df005a0dec026804f001b00fc006404f881a07cc57b809e809b00041d380528043000400386f1085a08f426f8eef17ba0084047805d2021008600084df0de210b4777903f085e19341d3819a800f000474f898a800701ac053400180060004010800701aa00e409e4007800e00840008003009a03c4091814f03c633d2026c00700420004001804f019e03940be804c809f17cc011805908220652011c91d0e760092003c007004606942a782e88047008c003854f05f202ac13a87ae8047008400080030be6008c03381d300e201bc0278064804700040038023081101be0a58e35019d008e05c8001004201c400380b7070e01bc34e8023058101c604a813c8047008400080070a9e000c038802301e101c611e80810246053c12b8cf480df000c000802100ee001a033c85d10b62b5c54881a100ce03c40aa865e80cf121c7e540658286045c5168122804300040038003016e17cc470805100ce008471781fd00ca035409e80c3125d01960fe828b00ca03c408b814f09a205da032c1fd0516197c41c883715ae2a443d289e10066019465e809d0355019e0008071000d00de0d282e8804301442a780270421007e7758930801f014432083ec8003001c2a780b70ca2019c01b802100de07cc00781a500ae0004145817703c6007c0784001816e001c0018067006e0084328800f034a153c02b806f03e617cc32f8839106e210456b87a515f2000403f8a6f00f101fe06a811112d501e6083817d0222009200fc13d022e048c0e5870c801f02dc003800300ce00dc010854f00de07cc00f800f0cbe20dc0d287a50ca232442d980b302dd003e007814280df0e1c21582cd1d8d008627086510ab210bc0b180ad0042037c6488091024e025c28c40678ca21904572405d8906061a027c03f0cbe21bc0278932806f153c51f865114cd001e05a8003000e017406d899f0be608f443d8971129e08cc32f816b027220dc2468049006e190a02ec0070006017405b403992f600e44b5405d81b60e9c4b889610073104402a4007933e00e4003800301b625847fe8055890e05aa01cc0b70072108c1d18af7009721ec09580da800f00e40038003016e0e9c02a804a80af02c413a81f680ab10ac1c384e102c6145c08f81e68073267c01c800310f6036c4a7890d047a326c2a6817b15ae121c0c8896101d23f7201cc0b7074e000c01c804b81b625844798487083e05aa01cc0b7000e21ec06d833d124a195405787ef10ce09cc0fd402590e61dc448e4019806e32f40d54007804a267c06d893b000e04b400180b7007e103400c80390466015427080b11f9900e65eb887b022500662f983a714f6216c3d981cd047a25847db8019090e067439c8573019900be270842b0a39001e003802581e20624012813c801f048c078811703e628b2003c0db000e120c664893a800f001c00781b6805308cc01f400f933e036c003808f047a000c05b86411aaa01e40748bdd17ae07740b4878f0f4a291409084590f9224ea003c007016e0e9c0018095001e074c0768023819e052c02680e4801f02e41d3855d070e036c0a6893b047a1ecc04082571c0616747848e3c800f02dc0018007001d007e0df80d4801f0e9c00681cd01b608f400f400d818224cc4738487083e00e2003c99f01b602dc49d823d14f6216c00384bf19fd001e21583870a2e05640b28007194218c4606803c800f29ec3d98bd70529000e05b800f0a9e001c0788189027a000c017808d00ae053c08b835709a205dc01181a700ba01ba001c00f000e03c40a18a7b0f3a04f40148117016e000c025814f1b0e05dc0068408809703c40a18a7b0f3a0624328804b08461c14091404b86622bdc025877d02ed00a600380b7001e000c0068161025a03c40a18a7b10b61ecc0e6813d0a9e02e403380e7029e048c207839100fe095c7018cff017e1ce2006c14301d601440918045027a03c4014800d022d000e0038003001d02fe56787331831000e7688143027a153c646817704ce000a014c38701e229ec42d87b3027a111412b8cff159e12fc6394007801e02dc014802f00ae017403780eb000d017607580fb06ae153c00382030c6218cc606869d0eb5015e017805700de03ac02e406f8a9e0b5202ec0571da2153c02e8867031e190434e806f027e03e408d822280df0db41bb80f920350176017854f06aa02fc1b688e1021d015e2a7805d01d6015a02ec633051e068a02bc05d0c5e) (ReplayFast.packedGroup 6 0x394198800d0c6a034402a80ef034a021c5398afa8007000400480dd021a001402880d10a8e197441c883f106e209c3d289e10f8a000c07981cb0026033c7008415002203540168399003a03fc0b8801f047208ec395858d05560dcc07a8dcf09b2285c1e486cb0081007e004800500a2000406e80d10a8e000c72d80f2803b002400980cf000a014400080dd01a2151c32e88370f4a2784001801101aa00b41cc841501e638040e5883f104e159435f858901ea010c0ad4011819e03cc00086bb04ba047408080331c6a12fc06b80bb068610ec84040038002002406e800500a203442a3865d106e1e9441c8b0501d2033c008800301a9004600080dd000a002c01e8e691c6a390c2d9824f13ae03fa005c00102ad0026000801100520024005801d003e15240118053005a2a445e58904804725ac4bd892f006a2d6a00fc00100520024005801d047a001432e817b10722a4409887470b12007c000865d10722a440988589160a08f40bd8483001600240148011000a04044ca896b007224bc7a981cb01323dcc1ab81630b0a429c83f851a803b012c336400b801200a4008802b001600743d9883910b6197c13e825d187e17ec701401d80160024014802b00222a445828323026204ec2ca85f5004a00742438022804b0024014802b1522004458280270276197c41b8ad700be009200ec02704fa097403987b9075e1732005c009005200ac01780708013000400c83bf0032002c00480050052004411e865d02f620e454881310e8e162400e801f805a121c35f8962803b16242418005000225ac00f8f53090e0072005c00900220064024800b0012004411e8005000219740bd802f10722b5c241833115222c140988027076216240188f7880330824002400b8012015c005400980520044002800112ca00644d6802d00b20fbc0044029800a000402883bf00520014016804d00260144008823d000219740bd80a5107220dc421848d15222c143e28721026204ec3a380270b120eb40b9803f0d7e1da41cc890f0dc63de40e08c81082a072c0f5829b04da057c04d8e1c80530134014800500a2004411e8959209e24ba026c013000a01440088001125225d44a98415018500a600280510022006401480498a8e246c438833c805300a400c8011047a001432e817b005e20e456b8483064e2a4458281310e8e009c2c4819f00630284036402980321aec009800500a200440058bd70a8e022448d893100d217d41b4401f935a22144ac892f128a151c08440198d760044000887f1fbe11cc4944013874619045bc8004801700445ee86bb17ae08f432e878b15ae002c0c840118052013c00c8011002601ac01c40138032013c014823d0002007c0294011800200a40278019009608f401785490022004c43580a28033013c0148005047a00040288019006201ac4ac897b082a04e42c48f530b0a316c09a804582ba0c5a018c031003200140288001009a001411e8a9114f602a43a389450b121afc49e4031808a0066002805100520004018804f0052000443f897512a6105432f816b107220dc2468a9100320122027c029047a001400080e9009e019c03b8549077e0fbc48b4077800a05ec24386d512d5019e0278029000a00040178d37077d013e0748029047a00140008965090e05ec0b5854503660022022c00500a200044d6806b009d00c61df802f847a19740bd8839106e210c2468a91160a1e94390813b02a6020c0c1802e80530004016803100520f2c48b402980020114014801115ae20dc018802b0a92019c483886b082204540bf81450df9019e0188029008a37f4015c23d000221fc4b2897500562d6c08a816b107220dc4218ad709222c143d2817f0e420644041806680af152402b4031808a00a401680050002197441c8a910262162401880711ea6026407d90f880e300b4018865d10722a4403c8747027608f40bd8131065e1624582815310861c8441b87a5107e209c56b80050322020c127807100421bf4180817f0232365c483407180ee258a018c65d10722a4403c813b047a05ec098832f160a054c53d8ad7106e01c40d08031126901e6000823d02f6197441c8a9102620cbc582815310861c8441b87a515ae26b44b28975005605fc0c880830922019e37e825f00cd01161938078805300140008029077e0114117405780023f02014c07f06620014329823d0cba20e45488b0514f604c40a9858900521d1c0408b7b00aa069402b809912c603f447a800d1eee312c4a8862900f90206198800505823432014c23d0002197441c8b0502a62b5c03f802d000a194c4d68965131e06440068029049e24444a981a511ee07dc043809315f501fe1988079800a19046864077813201be07d822480ab0cc408283c704e60cfa006cd37000b02d406d800d1b9600147f58924800b001405a404b92ca00ac02a400581b60014035800d127629ec41c8702800b001405a4007824603c411e8001018e2f2c00383b4800b267c025899f000a036a033c19700cb10c45738c18800b00140068703107220fc41b884315ae2a4441387a50e4204ec43d8961121a064411e8083158a00840e085490d7a0c0408c8604800b036c1d58005047a0034381883910862a44582872102760c8c0988153065e25c450780a305390016320898b000204041d1842300ca))) (q (ReplayFast.packedGroup 5 0x664235802110a2209c4278bcf082e1f6c35d8101000a003408584bf00220ed4301836f06ea14742068dd48023275c0378ed2801b000c02e400b80061aec0c480d301e1002635d80010202000c0ba80f1047a0624002818d001206ec0e0800b0246062c006885b10be218454888270e4204c41918bcb004204cc14d858909060c040ac80990c0a0d5c529400d800603c411e80070d76002400081bb0016062c0918175031a07040a78189030a06640c18417086211ac3ed8021109e214442488550ea2209c3d587211c060a6c12780110986121c0068103026d0046001800102ea0704002818901e2275c2d985db1da63484194860501f603dc1ba808b05b2032a005c005007a003c071852902ce01142c240078d76000c0c480f101a60004001817501e206340e0800b000e050a005c0010461001e00387b31c06093c005400d800603c411e8e19109e1e4c032400b88660012004c00301e200043238084800f000c54880e9000e062a001c00100120374006800900060394000800b019e2d6c4218721106e27843d28839160a037400880f30396380464a8015033209743f18ad10e2e004a00ac00900060394000800b019e2d6c41c8b05002203cc0e58c95106e27847008a5b02aa05e406e810d01aa00b401d804700c1004e700819903062b4470583c88023002400180e50016033c00880d5155a01ac06040118012000c07280010016033c5ad88370f4a20fc55188271072296c0aa80dd021a06140cc8183078211ac3b480c50382060400880d9002e004c0b9807b06e6285a009cb5b106e1e940c288430e4208e42674011800a0024001800b019e03940008b5b106e1e9406e8183030a06641e4872901a2006c2a980b9006d002e004800101ba0034004800301ca004406a802d0726002c07981cb0cba20e441f8837160a049441389e1192a006406889db0026384c00a806314b1005608681731032000406e83391b9e056c50b834f0b89004e00480c48023000400480dd001a002400580f304ba072c00286510006039400080dd021a197441c883f106e2c1452887a513c232547098193020e16cc18086b902e6150c06882b106e60afc20d82e28017002400080dd000a003400586d501a900362a480c48017002400180e500020374086865d107220fc41b8a5b15461e940c180c50382002c27f82f5072610c423587250302003400a8011047205cc4ed848516ce006a008c0010cba20e452d800b0012000c07288370f4a0bd406e818309fe10c43928005018a070441f8aa30302003400a876310861c8414d8d371f8a0342006c41b083e006a005c009000a002c06286510006) (q (ReplayFast.packedGroup 3 0x3c400085890d7e0ed2004c003000e04f401680f100d6050c00485450016003c002400b8d9e048a004c00301e2050c0008009198e0542004c005000603c411e800102ea29ec3d980751046001c09e85650d7e16240c681c10282285c099834f00b5001e000800302ea03c400286bb001600240c681bb0a8a07040078123000e216c4308a910e4204c45e58e03076a093c0084007800603c411e80070d7600040058009000a1514007818b024605d40c6854b038206ec0a78189030a06640c1846b0042213c4248855179e1eac3908e030536093c0ac800d0986121c6d7812f026d0036000800302ea06240788183030a) (ReplayFast.packedGroup 0 0xc004817701e200042988130800300140018007027a)))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok2314365 : (runProg 6 (evenMask 217) (s2314365,get4 s2314365 0) p2314365).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit123444.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H3_R1_H4_R1_H2_R1_H1_R1_H2_R1_H1_R1_H1_R1_H3_R1_H2_R1_H1_R1.H1 := by
  intro z inj adj a b c d e len hb hc hd sh he
  have ord : Good z := ⟨inj,adj⟩
  have witness := physicalSet len ord sh hb hc hd he
  have cut := (bridgeSet z a b c d e len ord sh hb hc hd he).2
  have m := witness.model cut
  let f := assign z
  dsimp only
  have Z1 := (m.pinC 0 0 (by decide))
  have Z2 := (m.pinC 0 1 (by decide))
  have Z5 := (m.upC 0 0 [1, 8] (by decide))
  have Z7 := (m.upC 0 0 [1, 32] (by decide))
  have Z16 := (m.upC 0 0 [8, 32] (by decide))
  have Z18 := (m.lowC 0 0 [1, 2, 4, 8, 16, 32] (by decide))
  have Z22 := (m.upC 0 1 [1, 16] (by decide))
  have Z26 := (m.upC 0 1 [2, 16] (by decide))
  have Z31 := (m.upC 0 1 [8, 16] (by decide))
  have Z33 := (m.upC 0 1 [16, 32] (by decide))
  have Z36 := (m.upC 1 0 [0, 3, 5] (by decide))
  have Z40 := (m.upC 1 0 [0, 5, 9] (by decide))
  have Z42 := (m.upC 1 0 [0, 5, 33] (by decide))
  have Z89 := (m.upC 2 0 [3, 0, 6] (by decide))
  have Z99 := (m.upC 2 0 [0, 6, 10] (by decide))
  have Z100 := (m.upC 2 0 [0, 6, 18] (by decide))
  have Z101 := (m.upC 2 0 [0, 6, 34] (by decide))
  have Z161 := (m.upC 3 0 [11, 19, 35] (by decide))
  have Z162 := (m.lowC 3 0 [2, 1, 7, 11, 19] (by decide))
  have Z163 := (m.lowC 3 0 [2, 1, 7, 11, 35] (by decide))
  have Z164 := (m.lowC 3 0 [2, 1, 7, 19, 35] (by decide))
  have Z188 := (m.lowC 3 1 [2, 1, 7, 11, 19] (by decide))
  have Z190 := (m.lowC 3 1 [2, 1, 7, 19, 35] (by decide))
  have Z247 := (m.pinC 5 0 (by decide))
  have Z248 := (m.pinC 5 1 (by decide))
  have Z255 := (m.upC 5 0 [7, 13] (by decide))
  have Z256 := (m.upC 5 0 [7, 21] (by decide))
  have Z257 := (m.upC 5 0 [7, 37] (by decide))
  have Z258 := (m.upC 5 0 [1, 13] (by decide))
  have Z259 := (m.upC 5 0 [1, 21] (by decide))
  have Z260 := (m.upC 5 0 [1, 37] (by decide))
  have Z261 := (m.upC 5 0 [13, 21] (by decide))
  have Z262 := (m.upC 5 0 [13, 37] (by decide))
  have Z263 := (m.upC 5 0 [21, 37] (by decide))
  have Z264 := (m.lowC 5 0 [4, 7, 1, 13, 21, 37] (by decide))
  have Z271 := (m.upC 5 1 [7, 13] (by decide))
  have Z273 := (m.upC 5 1 [7, 37] (by decide))
  have Z278 := (m.upC 5 1 [13, 37] (by decide))
  have Z280 := (m.lowC 5 1 [4, 7, 1, 13, 21, 37] (by decide))
  have Z281 := (m.pinC 6 0 (by decide))
  have Z282 := (m.pinC 6 1 (by decide))
  have Z285 := (m.upC 6 0 [7, 14] (by decide))
  have Z286 := (m.upC 6 0 [7, 22] (by decide))
  have Z287 := (m.upC 6 0 [7, 38] (by decide))
  have Z295 := (m.upC 6 0 [14, 22] (by decide))
  have Z296 := (m.upC 6 0 [14, 38] (by decide))
  have Z297 := (m.upC 6 0 [22, 38] (by decide))
  have Z298 := (m.lowC 6 0 [7, 4, 2, 14, 22, 38] (by decide))
  have Z301 := (m.upC 6 1 [7, 14] (by decide))
  have Z302 := (m.upC 6 1 [7, 22] (by decide))
  have Z303 := (m.upC 6 1 [7, 38] (by decide))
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
  have Z370 := (m.upC 8 0 [9, 10, 0] (by decide))
  have Z373 := (m.upC 8 0 [9, 12, 0] (by decide))
  have Z379 := (m.upC 8 0 [10, 12, 0] (by decide))
  have Z382 := (m.upC 8 0 [10, 0, 24] (by decide))
  have Z383 := (m.upC 8 0 [10, 0, 40] (by decide))
  have Z391 := (m.lowC 8 0 [9, 10, 12, 24, 40] (by decide))
  have Z421 := (m.sepC 9 (by decide))
  have Z424 := (m.upC 9 0 [8, 11, 25] (by decide))
  have Z425 := (m.upC 9 0 [8, 11, 41] (by decide))
  have Z427 := (m.upC 9 0 [8, 13, 25] (by decide))
  have Z431 := (m.upC 9 0 [8, 25, 41] (by decide))
  have Z433 := (m.upC 9 0 [11, 13, 25] (by decide))
  have Z434 := (m.upC 9 0 [11, 13, 41] (by decide))
  have Z437 := (m.upC 9 0 [11, 25, 41] (by decide))
  have Z440 := (m.upC 9 0 [13, 25, 41] (by decide))
  have Z460 := (m.upC 9 1 [11, 13, 41] (by decide))
  have Z468 := (m.lowC 9 1 [8, 11, 13, 1, 25] (by decide))
  have Z471 := (m.lowC 9 1 [8, 11, 1, 25, 41] (by decide))
  have Z472 := (m.lowC 9 1 [8, 13, 1, 25, 41] (by decide))
  have Z474 := (m.sepC 10 (by decide))
  have Z477 := (m.upC 10 0 [11, 8, 26] (by decide))
  have Z478 := (m.upC 10 0 [11, 8, 42] (by decide))
  have Z481 := (m.upC 10 0 [11, 14, 42] (by decide))
  have Z484 := (m.upC 10 0 [11, 26, 42] (by decide))
  have Z486 := (m.upC 10 0 [8, 14, 26] (by decide))
  have Z487 := (m.upC 10 0 [8, 14, 42] (by decide))
  have Z490 := (m.upC 10 0 [8, 26, 42] (by decide))
  have Z493 := (m.upC 10 0 [14, 26, 42] (by decide))
  have Z495 := (m.lowC 10 0 [11, 8, 14, 2, 26] (by decide))
  have Z496 := (m.lowC 10 0 [11, 8, 14, 2, 42] (by decide))
  have Z500 := (m.lowC 10 0 [8, 14, 2, 26, 42] (by decide))
  have Z506 := (m.upC 10 1 [11, 14, 26] (by decide))
  have Z507 := (m.upC 10 1 [11, 14, 42] (by decide))
  have Z510 := (m.upC 10 1 [11, 26, 42] (by decide))
  have Z519 := (m.upC 10 1 [14, 26, 42] (by decide))
  have Z521 := (m.lowC 10 1 [11, 8, 14, 2, 26] (by decide))
  have Z522 := (m.lowC 10 1 [11, 8, 14, 2, 42] (by decide))
  have Z526 := (m.lowC 10 1 [8, 14, 2, 26, 42] (by decide))
  have Z527 := (m.sepC 11 (by decide))
  have Z528 := (m.upC 11 0 [10, 9, 15] (by decide))
  have Z532 := (m.upC 11 0 [10, 15, 3] (by decide))
  have Z534 := (m.upC 11 0 [10, 15, 43] (by decide))
  have Z538 := (m.upC 11 0 [9, 15, 3] (by decide))
  have Z540 := (m.upC 11 0 [9, 15, 43] (by decide))
  have Z550 := (m.lowC 11 0 [10, 9, 15, 27, 43] (by decide))
  have Z551 := (m.lowC 11 0 [10, 9, 3, 27, 43] (by decide))
  have Z552 := (m.lowC 11 0 [10, 15, 3, 27, 43] (by decide))
  have Z553 := (m.lowC 11 0 [9, 15, 3, 27, 43] (by decide))
  have Z554 := (m.upC 11 1 [10, 9, 15] (by decide))
  have Z556 := (m.upC 11 1 [10, 9, 27] (by decide))
  have Z559 := (m.upC 11 1 [10, 15, 27] (by decide))
  have Z563 := (m.upC 11 1 [10, 27, 43] (by decide))
  have Z564 := (m.upC 11 1 [9, 15, 3] (by decide))
  have Z565 := (m.upC 11 1 [9, 15, 27] (by decide))
  have Z567 := (m.upC 11 1 [9, 3, 27] (by decide))
  have Z570 := (m.upC 11 1 [15, 3, 27] (by decide))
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
  have Z601 := (m.lowC 12 0 [13, 14, 8, 4, 28] (by decide))
  have Z602 := (m.lowC 12 0 [13, 14, 8, 4, 44] (by decide))
  have Z609 := (m.upC 12 1 [13, 14, 28] (by decide))
  have Z610 := (m.upC 12 1 [13, 14, 44] (by decide))
  have Z616 := (m.upC 12 1 [13, 28, 44] (by decide))
  have Z622 := (m.upC 12 1 [14, 28, 44] (by decide))
  have Z627 := (m.lowC 12 1 [13, 14, 8, 4, 28] (by decide))
  have Z628 := (m.lowC 12 1 [13, 14, 8, 4, 44] (by decide))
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
  have Z709 := (m.lowC 14 0 [15, 12, 10, 30, 46] (by decide))
  have Z714 := (m.upC 14 1 [15, 12, 6] (by decide))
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
  have Z751 := (m.upC 15 0 [13, 11, 31] (by decide))
  have Z761 := (m.lowC 15 0 [14, 13, 11, 7, 47] (by decide))
  have Z769 := (m.upC 15 1 [14, 13, 47] (by decide))
  have Z772 := (m.upC 15 1 [14, 11, 47] (by decide))
  have Z778 := (m.upC 15 1 [13, 11, 47] (by decide))
  have Z786 := (m.lowC 15 1 [14, 13, 11, 7, 31] (by decide))
  have Z791 := (m.lowC 15 1 [13, 11, 7, 31, 47] (by decide))
  have Z792 := (m.sepC 16 (by decide))
  have Z821 := (m.upC 16 1 [17, 18, 0] (by decide))
  have Z824 := (m.upC 16 1 [17, 20, 0] (by decide))
  have Z826 := (m.upC 16 1 [17, 24, 0] (by decide))
  have Z828 := (m.upC 16 1 [17, 0, 48] (by decide))
  have Z845 := (m.sepC 17 (by decide))
  have Z875 := (m.upC 17 1 [16, 19, 49] (by decide))
  have Z878 := (m.upC 17 1 [16, 21, 49] (by decide))
  have Z880 := (m.upC 17 1 [16, 25, 49] (by decide))
  have Z903 := (m.upC 18 0 [19, 22, 26] (by decide))
  have Z921 := (m.lowC 18 0 [19, 16, 22, 2, 50] (by decide))
  have Z924 := (m.lowC 18 0 [16, 22, 26, 2, 50] (by decide))
  have Z957 := (m.upC 19 0 [18, 23, 3] (by decide))
  have Z958 := (m.upC 19 0 [18, 23, 51] (by decide))
  have Z961 := (m.upC 19 0 [18, 3, 51] (by decide))
  have Z972 := (m.lowC 19 0 [18, 17, 23, 27, 3] (by decide))
  have Z973 := (m.lowC 19 0 [18, 17, 23, 27, 51] (by decide))
  have Z974 := (m.lowC 19 0 [18, 17, 23, 3, 51] (by decide))
  have Z975 := (m.lowC 19 0 [18, 17, 27, 3, 51] (by decide))
  have Z976 := (m.lowC 19 0 [18, 23, 27, 3, 51] (by decide))
  have Z977 := (m.lowC 19 0 [17, 23, 27, 3, 51] (by decide))
  have Z1008 := (m.upC 20 0 [21, 22, 52] (by decide))
  have Z1013 := (m.upC 20 0 [21, 28, 52] (by decide))
  have Z1019 := (m.upC 20 0 [22, 28, 52] (by decide))
  have Z1025 := (m.lowC 20 0 [21, 22, 16, 28, 4] (by decide))
  have Z1027 := (m.lowC 20 0 [21, 22, 16, 4, 52] (by decide))
  have Z1060 := (m.upC 21 0 [20, 23, 5] (by decide))
  have Z1067 := (m.upC 21 0 [20, 5, 53] (by decide))
  have Z1073 := (m.upC 21 0 [23, 5, 53] (by decide))
  have Z1077 := (m.upC 21 0 [29, 5, 53] (by decide))
  have Z1079 := (m.lowC 21 0 [20, 23, 17, 29, 53] (by decide))
  have Z1110 := (m.sepC 22 (by decide))
  have Z1113 := (m.upC 22 0 [23, 20, 6] (by decide))
  have Z1116 := (m.upC 22 0 [23, 18, 6] (by decide))
  have Z1120 := (m.upC 22 0 [23, 6, 54] (by decide))
  have Z1122 := (m.upC 22 0 [20, 18, 6] (by decide))
  have Z1126 := (m.upC 22 0 [20, 6, 54] (by decide))
  have Z1127 := (m.upC 22 0 [18, 30, 6] (by decide))
  have Z1129 := (m.upC 22 0 [18, 6, 54] (by decide))
  have Z1130 := (m.upC 22 0 [30, 6, 54] (by decide))
  have Z1144 := (m.upC 22 1 [23, 30, 6] (by decide))
  have Z1146 := (m.upC 22 1 [23, 6, 54] (by decide))
  have Z1156 := (m.upC 22 1 [30, 6, 54] (by decide))
  have Z1158 := (m.lowC 22 1 [23, 20, 18, 30, 54] (by decide))
  have Z1163 := (m.sepC 23 (by decide))
  have Z1164 := (m.upC 23 0 [22, 21, 19] (by decide))
  have Z1168 := (m.upC 23 0 [22, 19, 31] (by decide))
  have Z1170 := (m.upC 23 0 [22, 19, 55] (by decide))
  have Z1172 := (m.upC 23 0 [22, 31, 55] (by decide))
  have Z1174 := (m.upC 23 0 [21, 19, 31] (by decide))
  have Z1176 := (m.upC 23 0 [21, 19, 55] (by decide))
  have Z1178 := (m.upC 23 0 [21, 31, 55] (by decide))
  have Z1181 := (m.upC 23 0 [19, 31, 55] (by decide))
  have Z1186 := (m.lowC 23 0 [22, 21, 19, 7, 55] (by decide))
  have Z1210 := (m.lowC 23 1 [22, 21, 19, 31, 7] (by decide))
  have Z1212 := (m.lowC 23 1 [22, 21, 19, 7, 55] (by decide))
  have Z1215 := (m.lowC 23 1 [21, 19, 31, 7, 55] (by decide))
  have Z1220 := (m.upC 24 0 [25, 26, 56] (by decide))
  have Z1223 := (m.upC 24 0 [25, 28, 56] (by decide))
  have Z1226 := (m.upC 24 0 [25, 8, 56] (by decide))
  have Z1229 := (m.upC 24 0 [26, 28, 56] (by decide))
  have Z1232 := (m.upC 24 0 [26, 8, 56] (by decide))
  have Z1235 := (m.upC 24 0 [28, 8, 56] (by decide))
  have Z1275 := (m.upC 25 0 [24, 29, 9] (by decide))
  have Z1290 := (m.lowC 25 0 [24, 27, 29, 17, 9] (by decide))
  have Z1291 := (m.lowC 25 0 [24, 27, 29, 17, 57] (by decide))
  have Z1292 := (m.lowC 25 0 [24, 27, 29, 9, 57] (by decide))
  have Z1293 := (m.lowC 25 0 [24, 27, 17, 9, 57] (by decide))
  have Z1294 := (m.lowC 25 0 [24, 29, 17, 9, 57] (by decide))
  have Z1295 := (m.lowC 25 0 [27, 29, 17, 9, 57] (by decide))
  have Z1322 := (m.sepC 26 (by decide))
  have Z1336 := (m.upC 26 0 [24, 18, 10] (by decide))
  have Z1339 := (m.upC 26 0 [30, 18, 10] (by decide))
  have Z1344 := (m.lowC 26 0 [27, 24, 30, 18, 58] (by decide))
  have Z1345 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1346 := (m.lowC 26 0 [27, 24, 18, 10, 58] (by decide))
  have Z1347 := (m.lowC 26 0 [27, 30, 18, 10, 58] (by decide))
  have Z1354 := (m.upC 26 1 [27, 30, 10] (by decide))
  have Z1370 := (m.lowC 26 1 [27, 24, 30, 18, 58] (by decide))
  have Z1371 := (m.lowC 26 1 [27, 24, 30, 10, 58] (by decide))
  have Z1372 := (m.lowC 26 1 [27, 24, 18, 10, 58] (by decide))
  have Z1374 := (m.lowC 26 1 [24, 30, 18, 10, 58] (by decide))
  have Z1411 := (m.upC 27 1 [26, 11, 59] (by decide))
  have Z1422 := (m.lowC 27 1 [26, 25, 31, 19, 11] (by decide))
  have Z1423 := (m.lowC 27 1 [26, 25, 31, 19, 59] (by decide))
  have Z1427 := (m.lowC 27 1 [25, 31, 19, 11, 59] (by decide))
  have Z1428 := (m.sepC 28 (by decide))
  have Z1431 := (m.upC 28 0 [29, 30, 12] (by decide))
  have Z1436 := (m.upC 28 0 [29, 20, 12] (by decide))
  have Z1438 := (m.upC 28 0 [29, 12, 60] (by decide))
  have Z1440 := (m.upC 28 0 [30, 24, 12] (by decide))
  have Z1442 := (m.upC 28 0 [30, 20, 12] (by decide))
  have Z1445 := (m.upC 28 0 [24, 20, 12] (by decide))
  have Z1450 := (m.lowC 28 0 [29, 30, 24, 20, 60] (by decide))
  have Z1451 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
  have Z1452 := (m.lowC 28 0 [29, 30, 20, 12, 60] (by decide))
  have Z1454 := (m.lowC 28 0 [30, 24, 20, 12, 60] (by decide))
  have Z1457 := (m.upC 28 1 [29, 30, 12] (by decide))
  have Z1475 := (m.lowC 28 1 [29, 30, 24, 20, 12] (by decide))
  have Z1476 := (m.lowC 28 1 [29, 30, 24, 20, 60] (by decide))
  have Z1477 := (m.lowC 28 1 [29, 30, 24, 12, 60] (by decide))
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
  have Z1492 := (m.upC 29 0 [31, 25, 21] (by decide))
  have Z1493 := (m.upC 29 0 [31, 25, 13] (by decide))
  have Z1494 := (m.upC 29 0 [31, 25, 61] (by decide))
  have Z1496 := (m.upC 29 0 [31, 21, 61] (by decide))
  have Z1497 := (m.upC 29 0 [31, 13, 61] (by decide))
  have Z1499 := (m.upC 29 0 [25, 21, 61] (by decide))
  have Z1500 := (m.upC 29 0 [25, 13, 61] (by decide))
  have Z1517 := (m.upC 29 1 [28, 13, 61] (by decide))
  have Z1528 := (m.lowC 29 1 [28, 31, 25, 21, 13] (by decide))
  have Z1529 := (m.lowC 29 1 [28, 31, 25, 21, 61] (by decide))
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
  have Z1587 := (m.sepC 31 (by decide))
  have Z1590 := (m.upC 31 0 [30, 29, 15] (by decide))
  have Z1595 := (m.upC 31 0 [30, 23, 15] (by decide))
  have Z1601 := (m.upC 31 0 [29, 23, 15] (by decide))
  have Z1608 := (m.lowC 31 0 [30, 29, 27, 23, 15] (by decide))
  have Z1609 := (m.lowC 31 0 [30, 29, 27, 23, 63] (by decide))
  have Z1610 := (m.lowC 31 0 [30, 29, 27, 15, 63] (by decide))
  have Z1611 := (m.lowC 31 0 [30, 29, 23, 15, 63] (by decide))
  have Z1612 := (m.lowC 31 0 [30, 27, 23, 15, 63] (by decide))
  have Z1613 := (m.lowC 31 0 [29, 27, 23, 15, 63] (by decide))
  have Z1644 := (m.upC 32 0 [33, 34, 0] (by decide))
  have Z1647 := (m.upC 32 0 [33, 36, 0] (by decide))
  have Z1650 := (m.upC 32 0 [33, 48, 0] (by decide))
  have Z1653 := (m.upC 32 0 [34, 36, 0] (by decide))
  have Z1656 := (m.upC 32 0 [34, 48, 0] (by decide))
  have Z1659 := (m.upC 32 0 [36, 48, 0] (by decide))
  have Z1693 := (m.sepC 33 (by decide))
  have Z1694 := (m.upC 33 0 [32, 35, 37] (by decide))
  have Z1695 := (m.upC 33 0 [32, 35, 41] (by decide))
  have Z1698 := (m.upC 33 0 [32, 37, 41] (by decide))
  have Z1704 := (m.upC 33 0 [35, 37, 41] (by decide))
  have Z1716 := (m.lowC 33 0 [32, 35, 37, 49, 1] (by decide))
  have Z1730 := (m.upC 33 1 [35, 37, 41] (by decide))
  have Z1731 := (m.upC 33 1 [35, 37, 49] (by decide))
  have Z1733 := (m.upC 33 1 [35, 41, 49] (by decide))
  have Z1736 := (m.upC 33 1 [37, 41, 49] (by decide))
  have Z1741 := (m.lowC 33 1 [32, 35, 37, 41, 1] (by decide))
  have Z1746 := (m.sepC 34 (by decide))
  have Z1748 := (m.upC 34 0 [35, 32, 42] (by decide))
  have Z1751 := (m.upC 34 0 [35, 38, 42] (by decide))
  have Z1769 := (m.lowC 34 0 [35, 32, 38, 50, 2] (by decide))
  have Z1772 := (m.lowC 34 0 [32, 38, 42, 50, 2] (by decide))
  have Z1777 := (m.upC 34 1 [35, 38, 42] (by decide))
  have Z1778 := (m.upC 34 1 [35, 38, 50] (by decide))
  have Z1780 := (m.upC 34 1 [35, 42, 50] (by decide))
  have Z1789 := (m.upC 34 1 [38, 42, 50] (by decide))
  have Z1794 := (m.lowC 34 1 [35, 32, 38, 42, 2] (by decide))
  have Z1795 := (m.lowC 34 1 [35, 32, 38, 50, 2] (by decide))
  have Z1796 := (m.lowC 34 1 [35, 32, 42, 50, 2] (by decide))
  have Z1798 := (m.lowC 34 1 [32, 38, 42, 50, 2] (by decide))
  have Z1799 := (m.sepC 35 (by decide))
  have Z1800 := (m.upC 35 0 [34, 33, 39] (by decide))
  have Z1802 := (m.upC 35 0 [34, 33, 51] (by decide))
  have Z1806 := (m.upC 35 0 [34, 39, 3] (by decide))
  have Z1812 := (m.upC 35 0 [33, 39, 3] (by decide))
  have Z1820 := (m.lowC 35 0 [34, 33, 39, 43, 51] (by decide))
  have Z1823 := (m.lowC 35 0 [34, 33, 43, 51, 3] (by decide))
  have Z1824 := (m.lowC 35 0 [34, 39, 43, 51, 3] (by decide))
  have Z1825 := (m.lowC 35 0 [33, 39, 43, 51, 3] (by decide))
  have Z1826 := (m.upC 35 1 [34, 33, 39] (by decide))
  have Z1827 := (m.upC 35 1 [34, 33, 43] (by decide))
  have Z1830 := (m.upC 35 1 [34, 39, 43] (by decide))
  have Z1831 := (m.upC 35 1 [34, 39, 51] (by decide))
  have Z1832 := (m.upC 35 1 [34, 39, 3] (by decide))
  have Z1836 := (m.upC 35 1 [33, 39, 43] (by decide))
  have Z1837 := (m.upC 35 1 [33, 39, 51] (by decide))
  have Z1842 := (m.upC 35 1 [39, 43, 51] (by decide))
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
  have Z1875 := (m.lowC 36 0 [37, 38, 32, 52, 4] (by decide))
  have Z1880 := (m.upC 36 1 [37, 38, 44] (by decide))
  have Z1886 := (m.upC 36 1 [37, 44, 52] (by decide))
  have Z1892 := (m.upC 36 1 [38, 44, 52] (by decide))
  have Z1900 := (m.lowC 36 1 [37, 38, 32, 44, 4] (by decide))
  have Z1901 := (m.lowC 36 1 [37, 38, 32, 52, 4] (by decide))
  have Z1903 := (m.lowC 36 1 [37, 32, 44, 52, 4] (by decide))
  have Z1904 := (m.lowC 36 1 [38, 32, 44, 52, 4] (by decide))
  have Z1905 := (m.sepC 37 (by decide))
  have Z1912 := (m.upC 37 0 [36, 33, 5] (by decide))
  have Z1915 := (m.upC 37 0 [36, 53, 5] (by decide))
  have Z1918 := (m.upC 37 0 [39, 33, 5] (by decide))
  have Z1920 := (m.upC 37 0 [39, 45, 5] (by decide))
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
  have Z1965 := (m.upC 38 0 [39, 34, 6] (by decide))
  have Z1967 := (m.upC 38 0 [39, 46, 6] (by decide))
  have Z1968 := (m.upC 38 0 [39, 54, 6] (by decide))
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
  have Z2017 := (m.upC 39 0 [38, 35, 55] (by decide))
  have Z2023 := (m.upC 39 0 [37, 35, 55] (by decide))
  have Z2033 := (m.lowC 39 0 [38, 37, 35, 47, 7] (by decide))
  have Z2035 := (m.lowC 39 0 [38, 37, 47, 55, 7] (by decide))
  have Z2039 := (m.upC 39 1 [38, 37, 47] (by decide))
  have Z2040 := (m.upC 39 1 [38, 37, 55] (by decide))
  have Z2042 := (m.upC 39 1 [38, 35, 47] (by decide))
  have Z2043 := (m.upC 39 1 [38, 35, 55] (by decide))
  have Z2045 := (m.upC 39 1 [38, 47, 55] (by decide))
  have Z2048 := (m.upC 39 1 [37, 35, 47] (by decide))
  have Z2051 := (m.upC 39 1 [37, 47, 55] (by decide))
  have Z2054 := (m.upC 39 1 [35, 47, 55] (by decide))
  have Z2059 := (m.lowC 39 1 [38, 37, 35, 47, 7] (by decide))
  have Z2060 := (m.lowC 39 1 [38, 37, 35, 55, 7] (by decide))
  have Z2061 := (m.lowC 39 1 [38, 37, 47, 55, 7] (by decide))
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
  have Z2093 := (m.upC 40 1 [41, 42, 56] (by decide))
  have Z2096 := (m.upC 40 1 [41, 44, 56] (by decide))
  have Z2102 := (m.upC 40 1 [42, 44, 56] (by decide))
  have Z2112 := (m.lowC 40 1 [41, 42, 44, 32, 8] (by decide))
  have Z2117 := (m.sepC 41 (by decide))
  have Z2124 := (m.upC 41 0 [40, 45, 9] (by decide))
  have Z2130 := (m.upC 41 0 [43, 45, 9] (by decide))
  have Z2135 := (m.upC 41 0 [45, 33, 9] (by decide))
  have Z2138 := (m.lowC 41 0 [40, 43, 45, 33, 57] (by decide))
  have Z2140 := (m.lowC 41 0 [40, 43, 45, 57, 9] (by decide))
  have Z2141 := (m.lowC 41 0 [40, 43, 33, 57, 9] (by decide))
  have Z2142 := (m.lowC 41 0 [40, 45, 33, 57, 9] (by decide))
  have Z2143 := (m.lowC 41 0 [43, 45, 33, 57, 9] (by decide))
  have Z2144 := (m.upC 41 1 [40, 43, 45] (by decide))
  have Z2147 := (m.upC 41 1 [40, 43, 9] (by decide))
  have Z2148 := (m.upC 41 1 [40, 45, 33] (by decide))
  have Z2150 := (m.upC 41 1 [40, 45, 9] (by decide))
  have Z2152 := (m.upC 41 1 [40, 33, 9] (by decide))
  have Z2154 := (m.upC 41 1 [43, 45, 33] (by decide))
  have Z2155 := (m.upC 41 1 [43, 45, 57] (by decide))
  have Z2158 := (m.upC 41 1 [43, 33, 9] (by decide))
  have Z2161 := (m.upC 41 1 [45, 33, 9] (by decide))
  have Z2163 := (m.upC 41 1 [33, 57, 9] (by decide))
  have Z2164 := (m.lowC 41 1 [40, 43, 45, 33, 57] (by decide))
  have Z2165 := (m.lowC 41 1 [40, 43, 45, 33, 9] (by decide))
  have Z2166 := (m.lowC 41 1 [40, 43, 45, 57, 9] (by decide))
  have Z2167 := (m.lowC 41 1 [40, 43, 33, 57, 9] (by decide))
  have Z2168 := (m.lowC 41 1 [40, 45, 33, 57, 9] (by decide))
  have Z2169 := (m.lowC 41 1 [43, 45, 33, 57, 9] (by decide))
  have Z2170 := (m.sepC 42 (by decide))
  have Z2177 := (m.upC 42 0 [43, 46, 10] (by decide))
  have Z2179 := (m.upC 42 0 [43, 34, 10] (by decide))
  have Z2183 := (m.upC 42 0 [40, 46, 10] (by decide))
  have Z2188 := (m.upC 42 0 [46, 34, 10] (by decide))
  have Z2191 := (m.lowC 42 0 [43, 40, 46, 34, 58] (by decide))
  have Z2193 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
  have Z2194 := (m.lowC 42 0 [43, 40, 34, 58, 10] (by decide))
  have Z2195 := (m.lowC 42 0 [43, 46, 34, 58, 10] (by decide))
  have Z2196 := (m.lowC 42 0 [40, 46, 34, 58, 10] (by decide))
  have Z2197 := (m.upC 42 1 [43, 40, 46] (by decide))
  have Z2198 := (m.upC 42 1 [43, 40, 34] (by decide))
  have Z2201 := (m.upC 42 1 [43, 46, 34] (by decide))
  have Z2202 := (m.upC 42 1 [43, 46, 58] (by decide))
  have Z2207 := (m.upC 42 1 [40, 46, 34] (by decide))
  have Z2209 := (m.upC 42 1 [40, 46, 10] (by decide))
  have Z2211 := (m.upC 42 1 [40, 34, 10] (by decide))
  have Z2214 := (m.upC 42 1 [46, 34, 10] (by decide))
  have Z2217 := (m.lowC 42 1 [43, 40, 46, 34, 58] (by decide))
  have Z2218 := (m.lowC 42 1 [43, 40, 46, 34, 10] (by decide))
  have Z2219 := (m.lowC 42 1 [43, 40, 46, 58, 10] (by decide))
  have Z2220 := (m.lowC 42 1 [43, 40, 34, 58, 10] (by decide))
  have Z2221 := (m.lowC 42 1 [43, 46, 34, 58, 10] (by decide))
  have Z2222 := (m.lowC 42 1 [40, 46, 34, 58, 10] (by decide))
  have Z2223 := (m.sepC 43 (by decide))
  have Z2225 := (m.upC 43 0 [42, 41, 35] (by decide))
  have Z2226 := (m.upC 43 0 [42, 41, 59] (by decide))
  have Z2227 := (m.upC 43 0 [42, 41, 11] (by decide))
  have Z2231 := (m.upC 43 0 [42, 35, 59] (by decide))
  have Z2232 := (m.upC 43 0 [42, 35, 11] (by decide))
  have Z2233 := (m.upC 43 0 [42, 59, 11] (by decide))
  have Z2237 := (m.upC 43 0 [41, 35, 59] (by decide))
  have Z2238 := (m.upC 43 0 [41, 35, 11] (by decide))
  have Z2239 := (m.upC 43 0 [41, 59, 11] (by decide))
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
  have Z2270 := (m.lowC 43 1 [42, 41, 47, 35, 59] (by decide))
  have Z2272 := (m.lowC 43 1 [42, 41, 47, 59, 11] (by decide))
  have Z2273 := (m.lowC 43 1 [42, 41, 35, 59, 11] (by decide))
  have Z2274 := (m.lowC 43 1 [42, 47, 35, 59, 11] (by decide))
  have Z2275 := (m.lowC 43 1 [41, 47, 35, 59, 11] (by decide))
  have Z2276 := (m.sepC 44 (by decide))
  have Z2278 := (m.upC 44 0 [45, 46, 36] (by decide))
  have Z2280 := (m.upC 44 0 [45, 46, 12] (by decide))
  have Z2285 := (m.upC 44 0 [45, 36, 12] (by decide))
  have Z2289 := (m.upC 44 0 [46, 40, 12] (by decide))
  have Z2291 := (m.upC 44 0 [46, 36, 12] (by decide))
  have Z2297 := (m.lowC 44 0 [45, 46, 40, 36, 60] (by decide))
  have Z2299 := (m.lowC 44 0 [45, 46, 40, 60, 12] (by decide))
  have Z2301 := (m.lowC 44 0 [45, 40, 36, 60, 12] (by decide))
  have Z2302 := (m.lowC 44 0 [46, 40, 36, 60, 12] (by decide))
  have Z2304 := (m.upC 44 1 [45, 46, 36] (by decide))
  have Z2307 := (m.upC 44 1 [45, 40, 36] (by decide))
  have Z2309 := (m.upC 44 1 [45, 40, 12] (by decide))
  have Z2311 := (m.upC 44 1 [45, 36, 12] (by decide))
  have Z2313 := (m.upC 44 1 [46, 40, 36] (by decide))
  have Z2315 := (m.upC 44 1 [46, 40, 12] (by decide))
  have Z2317 := (m.upC 44 1 [46, 36, 12] (by decide))
  have Z2320 := (m.upC 44 1 [40, 36, 12] (by decide))
  have Z2323 := (m.lowC 44 1 [45, 46, 40, 36, 60] (by decide))
  have Z2325 := (m.lowC 44 1 [45, 46, 40, 60, 12] (by decide))
  have Z2326 := (m.lowC 44 1 [45, 46, 36, 60, 12] (by decide))
  have Z2327 := (m.lowC 44 1 [45, 40, 36, 60, 12] (by decide))
  have Z2328 := (m.lowC 44 1 [46, 40, 36, 60, 12] (by decide))
  have Z2329 := (m.sepC 45 (by decide))
  have Z2334 := (m.upC 45 0 [44, 41, 37] (by decide))
  have Z2335 := (m.upC 45 0 [44, 41, 61] (by decide))
  have Z2336 := (m.upC 45 0 [44, 41, 13] (by decide))
  have Z2337 := (m.upC 45 0 [44, 37, 61] (by decide))
  have Z2339 := (m.upC 45 0 [44, 61, 13] (by decide))
  have Z2346 := (m.upC 45 0 [41, 37, 61] (by decide))
  have Z2348 := (m.upC 45 0 [41, 61, 13] (by decide))
  have Z2351 := (m.lowC 45 0 [44, 47, 41, 37, 13] (by decide))
  have Z2353 := (m.lowC 45 0 [44, 47, 37, 61, 13] (by decide))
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
  have Z2393 := (m.upC 46 0 [44, 42, 38] (by decide))
  have Z2394 := (m.upC 46 0 [44, 42, 62] (by decide))
  have Z2395 := (m.upC 46 0 [44, 42, 14] (by decide))
  have Z2396 := (m.upC 46 0 [44, 38, 62] (by decide))
  have Z2398 := (m.upC 46 0 [44, 62, 14] (by decide))
  have Z2399 := (m.upC 46 0 [42, 38, 62] (by decide))
  have Z2401 := (m.upC 46 0 [42, 62, 14] (by decide))
  have Z2404 := (m.lowC 46 0 [47, 44, 42, 38, 14] (by decide))
  have Z2406 := (m.lowC 46 0 [47, 44, 38, 62, 14] (by decide))
  have Z2407 := (m.lowC 46 0 [47, 42, 38, 62, 14] (by decide))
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
  have Z2462 := (m.upC 47 1 [46, 45, 43] (by decide))
  have Z2463 := (m.upC 47 1 [46, 45, 39] (by decide))
  have Z2464 := (m.upC 47 1 [46, 45, 63] (by decide))
  have Z2466 := (m.upC 47 1 [46, 43, 39] (by decide))
  have Z2467 := (m.upC 47 1 [46, 43, 63] (by decide))
  have Z2468 := (m.upC 47 1 [46, 43, 15] (by decide))
  have Z2469 := (m.upC 47 1 [46, 39, 63] (by decide))
  have Z2471 := (m.upC 47 1 [46, 63, 15] (by decide))
  have Z2472 := (m.upC 47 1 [45, 43, 39] (by decide))
  have Z2473 := (m.upC 47 1 [45, 43, 63] (by decide))
  have Z2475 := (m.upC 47 1 [45, 39, 63] (by decide))
  have Z2476 := (m.upC 47 1 [45, 39, 15] (by decide))
  have Z2482 := (m.lowC 47 1 [46, 45, 43, 39, 63] (by decide))
  have Z2483 := (m.lowC 47 1 [46, 45, 43, 39, 15] (by decide))
  have Z2484 := (m.lowC 47 1 [46, 45, 43, 63, 15] (by decide))
  have Z2485 := (m.lowC 47 1 [46, 45, 39, 63, 15] (by decide))
  have Z2486 := (m.lowC 47 1 [46, 43, 39, 63, 15] (by decide))
  have Z2487 := (m.lowC 47 1 [45, 43, 39, 63, 15] (by decide))
  have Z2505 := (m.upC 48 0 [52, 56, 32] (by decide))
  have Z2511 := (m.lowC 48 0 [49, 50, 52, 32, 16] (by decide))
  have Z2541 := (m.sepC 49 (by decide))
  have Z2578 := (m.upC 49 1 [51, 53, 57] (by decide))
  have Z2579 := (m.upC 49 1 [51, 53, 33] (by decide))
  have Z2580 := (m.upC 49 1 [51, 53, 17] (by decide))
  have Z2582 := (m.upC 49 1 [51, 57, 17] (by decide))
  have Z2583 := (m.upC 49 1 [51, 33, 17] (by decide))
  have Z2586 := (m.upC 49 1 [53, 33, 17] (by decide))
  have Z2587 := (m.upC 49 1 [57, 33, 17] (by decide))
  have Z2588 := (m.lowC 49 1 [48, 51, 53, 57, 33] (by decide))
  have Z2626 := (m.upC 50 1 [51, 54, 34] (by decide))
  have Z2637 := (m.upC 50 1 [54, 58, 34] (by decide))
  have Z2641 := (m.lowC 50 1 [51, 48, 54, 58, 34] (by decide))
  have Z2642 := (m.lowC 50 1 [51, 48, 54, 58, 18] (by decide))
  have Z2643 := (m.lowC 50 1 [51, 48, 54, 34, 18] (by decide))
  have Z2644 := (m.lowC 50 1 [51, 48, 58, 34, 18] (by decide))
  have Z2645 := (m.lowC 50 1 [51, 54, 58, 34, 18] (by decide))
  have Z2646 := (m.lowC 50 1 [48, 54, 58, 34, 18] (by decide))
  have Z2647 := (m.sepC 51 (by decide))
  have Z2664 := (m.upC 51 0 [55, 59, 35] (by decide))
  have Z2665 := (m.upC 51 0 [55, 59, 19] (by decide))
  have Z2666 := (m.upC 51 0 [55, 35, 19] (by decide))
  have Z2667 := (m.upC 51 0 [59, 35, 19] (by decide))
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
  have Z2698 := (m.lowC 51 1 [50, 55, 59, 35, 19] (by decide))
  have Z2700 := (m.sepC 52 (by decide))
  have Z2701 := (m.upC 52 0 [53, 54, 48] (by decide))
  have Z2702 := (m.upC 52 0 [53, 54, 60] (by decide))
  have Z2704 := (m.upC 52 0 [53, 54, 20] (by decide))
  have Z2706 := (m.upC 52 0 [53, 48, 36] (by decide))
  have Z2707 := (m.upC 52 0 [53, 48, 20] (by decide))
  have Z2712 := (m.upC 52 0 [54, 48, 36] (by decide))
  have Z2713 := (m.upC 52 0 [54, 48, 20] (by decide))
  have Z2721 := (m.lowC 52 0 [53, 54, 48, 60, 36] (by decide))
  have Z2723 := (m.lowC 52 0 [53, 54, 48, 36, 20] (by decide))
  have Z2724 := (m.lowC 52 0 [53, 54, 60, 36, 20] (by decide))
  have Z2725 := (m.lowC 52 0 [53, 48, 60, 36, 20] (by decide))
  have Z2729 := (m.upC 52 1 [53, 54, 36] (by decide))
  have Z2747 := (m.lowC 52 1 [53, 54, 48, 60, 36] (by decide))
  have Z2748 := (m.lowC 52 1 [53, 54, 48, 60, 20] (by decide))
  have Z2749 := (m.lowC 52 1 [53, 54, 48, 36, 20] (by decide))
  have Z2751 := (m.lowC 52 1 [53, 48, 60, 36, 20] (by decide))
  have Z2752 := (m.lowC 52 1 [54, 48, 60, 36, 20] (by decide))
  have Z2753 := (m.sepC 53 (by decide))
  have Z2755 := (m.upC 53 0 [52, 55, 61] (by decide))
  have Z2756 := (m.upC 53 0 [52, 55, 37] (by decide))
  have Z2757 := (m.upC 53 0 [52, 55, 21] (by decide))
  have Z2761 := (m.upC 53 0 [52, 61, 37] (by decide))
  have Z2762 := (m.upC 53 0 [52, 61, 21] (by decide))
  have Z2767 := (m.upC 53 0 [55, 61, 37] (by decide))
  have Z2768 := (m.upC 53 0 [55, 61, 21] (by decide))
  have Z2776 := (m.lowC 53 0 [52, 55, 49, 37, 21] (by decide))
  have Z2778 := (m.lowC 53 0 [52, 49, 61, 37, 21] (by decide))
  have Z2780 := (m.upC 53 1 [52, 55, 49] (by decide))
  have Z2781 := (m.upC 53 1 [52, 55, 61] (by decide))
  have Z2782 := (m.upC 53 1 [52, 55, 37] (by decide))
  have Z2784 := (m.upC 53 1 [52, 49, 61] (by decide))
  have Z2785 := (m.upC 53 1 [52, 49, 37] (by decide))
  have Z2787 := (m.upC 53 1 [52, 61, 37] (by decide))
  have Z2790 := (m.upC 53 1 [55, 49, 61] (by decide))
  have Z2791 := (m.upC 53 1 [55, 49, 37] (by decide))
  have Z2793 := (m.upC 53 1 [55, 61, 37] (by decide))
  have Z2796 := (m.upC 53 1 [49, 61, 37] (by decide))
  have Z2803 := (m.lowC 53 1 [52, 55, 61, 37, 21] (by decide))
  have Z2806 := (m.sepC 54 (by decide))
  have Z2808 := (m.upC 54 0 [55, 52, 62] (by decide))
  have Z2809 := (m.upC 54 0 [55, 52, 38] (by decide))
  have Z2810 := (m.upC 54 0 [55, 52, 22] (by decide))
  have Z2814 := (m.upC 54 0 [55, 62, 38] (by decide))
  have Z2815 := (m.upC 54 0 [55, 62, 22] (by decide))
  have Z2820 := (m.upC 54 0 [52, 62, 38] (by decide))
  have Z2821 := (m.upC 54 0 [52, 62, 22] (by decide))
  have Z2829 := (m.lowC 54 0 [55, 52, 50, 38, 22] (by decide))
  have Z2832 := (m.lowC 54 0 [52, 50, 62, 38, 22] (by decide))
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
  have Z2853 := (m.lowC 54 1 [55, 52, 50, 62, 38] (by decide))
  have Z2854 := (m.lowC 54 1 [55, 52, 50, 62, 22] (by decide))
  have Z2855 := (m.lowC 54 1 [55, 52, 50, 38, 22] (by decide))
  have Z2856 := (m.lowC 54 1 [55, 52, 62, 38, 22] (by decide))
  have Z2857 := (m.lowC 54 1 [55, 50, 62, 38, 22] (by decide))
  have Z2858 := (m.lowC 54 1 [52, 50, 62, 38, 22] (by decide))
  have Z2859 := (m.sepC 55 (by decide))
  have Z2860 := (m.upC 55 0 [54, 53, 51] (by decide))
  have Z2862 := (m.upC 55 0 [54, 53, 39] (by decide))
  have Z2863 := (m.upC 55 0 [54, 53, 23] (by decide))
  have Z2866 := (m.upC 55 0 [54, 51, 23] (by decide))
  have Z2875 := (m.upC 55 0 [53, 39, 23] (by decide))
  have Z2880 := (m.lowC 55 0 [54, 53, 51, 63, 39] (by decide))
  have Z2881 := (m.lowC 55 0 [54, 53, 51, 63, 23] (by decide))
  have Z2883 := (m.lowC 55 0 [54, 53, 63, 39, 23] (by decide))
  have Z2884 := (m.lowC 55 0 [54, 51, 63, 39, 23] (by decide))
  have Z2885 := (m.lowC 55 0 [53, 51, 63, 39, 23] (by decide))
  have Z2887 := (m.upC 55 1 [54, 53, 63] (by decide))
  have Z2888 := (m.upC 55 1 [54, 53, 39] (by decide))
  have Z2890 := (m.upC 55 1 [54, 51, 63] (by decide))
  have Z2893 := (m.upC 55 1 [54, 63, 39] (by decide))
  have Z2896 := (m.upC 55 1 [53, 51, 63] (by decide))
  have Z2902 := (m.upC 55 1 [51, 63, 39] (by decide))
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
  have Z2930 := (m.upC 56 1 [57, 58] (by decide))
  have Z2933 := (m.upC 56 1 [57, 40] (by decide))
  have Z2937 := (m.upC 56 1 [58, 40] (by decide))
  have Z2945 := (m.lowC 56 1 [57, 58, 60, 48, 40, 24] (by decide))
  have Z2973 := (m.upC 57 1 [56, 59, 61] (by decide))
  have Z2974 := (m.upC 57 1 [56, 59, 49] (by decide))
  have Z2975 := (m.upC 57 1 [56, 59, 41] (by decide))
  have Z2977 := (m.upC 57 1 [56, 61, 49] (by decide))
  have Z2978 := (m.upC 57 1 [56, 61, 41] (by decide))
  have Z2980 := (m.upC 57 1 [56, 49, 41] (by decide))
  have Z3026 := (m.upC 58 1 [59, 56, 62] (by decide))
  have Z3027 := (m.upC 58 1 [59, 56, 50] (by decide))
  have Z3028 := (m.upC 58 1 [59, 56, 42] (by decide))
  have Z3029 := (m.upC 58 1 [59, 56, 26] (by decide))
  have Z3036 := (m.upC 58 1 [56, 62, 50] (by decide))
  have Z3037 := (m.upC 58 1 [56, 62, 42] (by decide))
  have Z3038 := (m.upC 58 1 [56, 62, 26] (by decide))
  have Z3039 := (m.upC 58 1 [56, 50, 42] (by decide))
  have Z3040 := (m.upC 58 1 [56, 50, 26] (by decide))
  have Z3041 := (m.upC 58 1 [56, 42, 26] (by decide))
  have Z3050 := (m.lowC 58 1 [59, 62, 50, 42, 26] (by decide))
  have Z3052 := (m.sepC 59 (by decide))
  have Z3073 := (m.lowC 59 0 [58, 57, 63, 51, 43] (by decide))
  have Z3074 := (m.lowC 59 0 [58, 57, 63, 51, 27] (by decide))
  have Z3075 := (m.lowC 59 0 [58, 57, 63, 43, 27] (by decide))
  have Z3076 := (m.lowC 59 0 [58, 57, 51, 43, 27] (by decide))
  have Z3078 := (m.lowC 59 0 [57, 63, 51, 43, 27] (by decide))
  have Z3084 := (m.upC 59 1 [58, 63, 43] (by decide))
  have Z3085 := (m.upC 59 1 [58, 63, 27] (by decide))
  have Z3086 := (m.upC 59 1 [58, 51, 43] (by decide))
  have Z3090 := (m.upC 59 1 [57, 63, 43] (by decide))
  have Z3091 := (m.upC 59 1 [57, 63, 27] (by decide))
  have Z3095 := (m.upC 59 1 [63, 51, 43] (by decide))
  have Z3096 := (m.upC 59 1 [63, 51, 27] (by decide))
  have Z3097 := (m.upC 59 1 [63, 43, 27] (by decide))
  have Z3098 := (m.upC 59 1 [51, 43, 27] (by decide))
  have Z3099 := (m.lowC 59 1 [58, 57, 63, 51, 43] (by decide))
  have Z3100 := (m.lowC 59 1 [58, 57, 63, 51, 27] (by decide))
  have Z3101 := (m.lowC 59 1 [58, 57, 63, 43, 27] (by decide))
  have Z3102 := (m.lowC 59 1 [58, 57, 51, 43, 27] (by decide))
  have Z3103 := (m.lowC 59 1 [58, 63, 51, 43, 27] (by decide))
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
  have Z3166 := (m.upC 61 0 [60, 53, 45] (by decide))
  have Z3178 := (m.upC 61 0 [53, 45, 29] (by decide))
  have Z3179 := (m.lowC 61 0 [60, 63, 57, 53, 45] (by decide))
  have Z3180 := (m.lowC 61 0 [60, 63, 57, 53, 29] (by decide))
  have Z3181 := (m.lowC 61 0 [60, 63, 57, 45, 29] (by decide))
  have Z3183 := (m.lowC 61 0 [60, 57, 53, 45, 29] (by decide))
  have Z3184 := (m.lowC 61 0 [63, 57, 53, 45, 29] (by decide))
  have Z3198 := (m.upC 61 1 [63, 53, 45] (by decide))
  have Z3199 := (m.upC 61 1 [63, 53, 29] (by decide))
  have Z3200 := (m.upC 61 1 [63, 45, 29] (by decide))
  have Z3204 := (m.upC 61 1 [53, 45, 29] (by decide))
  have Z3205 := (m.lowC 61 1 [60, 63, 57, 53, 45] (by decide))
  have Z3206 := (m.lowC 61 1 [60, 63, 57, 53, 29] (by decide))
  have Z3207 := (m.lowC 61 1 [60, 63, 57, 45, 29] (by decide))
  have Z3208 := (m.lowC 61 1 [60, 63, 53, 45, 29] (by decide))
  have Z3209 := (m.lowC 61 1 [60, 57, 53, 45, 29] (by decide))
  have Z3210 := (m.lowC 61 1 [63, 57, 53, 45, 29] (by decide))
  have Z3211 := (m.sepC 62 (by decide))
  have Z3225 := (m.upC 62 0 [60, 54, 46] (by decide))
  have Z3227 := (m.upC 62 0 [60, 46, 30] (by decide))
  have Z3231 := (m.upC 62 0 [54, 46, 30] (by decide))
  have Z3232 := (m.lowC 62 0 [63, 60, 58, 54, 46] (by decide))
  have Z3233 := (m.lowC 62 0 [63, 60, 58, 54, 30] (by decide))
  have Z3234 := (m.lowC 62 0 [63, 60, 58, 46, 30] (by decide))
  have Z3236 := (m.lowC 62 0 [63, 58, 54, 46, 30] (by decide))
  have Z3237 := (m.lowC 62 0 [60, 58, 54, 46, 30] (by decide))
  have Z3243 := (m.upC 62 1 [63, 58, 46] (by decide))
  have Z3244 := (m.upC 62 1 [63, 58, 30] (by decide))
  have Z3245 := (m.upC 62 1 [63, 54, 46] (by decide))
  have Z3246 := (m.upC 62 1 [63, 54, 30] (by decide))
  have Z3247 := (m.upC 62 1 [63, 46, 30] (by decide))
  have Z3254 := (m.upC 62 1 [58, 54, 46] (by decide))
  have Z3255 := (m.upC 62 1 [58, 54, 30] (by decide))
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
  have Z3322 := (m.conC 2 (by decide))
  have Z3323 := (m.bitC 0 3 (by decide))
  have Z3324 := (m.conC 3 (by decide))
  have Z3325 := (m.bitC 0 4 (by decide))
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
  have Z3410 := (m.bitC 8 5 (by decide))
  have Z3422 := (m.bitC 10 0 (by decide))
  have Z3424 := (m.bitC 10 1 (by decide))
  have Z3425 := (m.bitC 10 2 (by decide))
  have Z3427 := (m.bitC 10 3 (by decide))
  have Z3432 := (m.bitC 11 0 (by decide))
  have Z3433 := (m.bitC 11 1 (by decide))
  have Z3434 := (m.bitC 11 2 (by decide))
  have Z3436 := (m.bitC 11 3 (by decide))
  have Z3437 := (m.bitC 11 4 (by decide))
  have Z3439 := (m.bitC 11 5 (by decide))
  have Z3441 := (m.bitC 12 0 (by decide))
  have Z3443 := (m.bitC 12 1 (by decide))
  have Z3445 := (m.bitC 12 2 (by decide))
  have Z3446 := (m.bitC 12 3 (by decide))
  have Z3462 := (m.bitC 14 1 (by decide))
  have Z3469 := (m.bitC 15 0 (by decide))
  have Z3470 := (m.bitC 15 1 (by decide))
  have Z3471 := (m.bitC 15 2 (by decide))
  have Z3472 := (m.bitC 15 3 (by decide))
  have Z3475 := (m.bitC 15 5 (by decide))
  have Z3500 := (m.bitC 18 1 (by decide))
  have Z3501 := (m.bitC 18 2 (by decide))
  have Z3503 := (m.bitC 18 3 (by decide))
  have Z3505 := (m.bitC 18 4 (by decide))
  have Z3508 := (m.bitC 19 0 (by decide))
  have Z3509 := (m.bitC 19 1 (by decide))
  have Z3510 := (m.bitC 19 2 (by decide))
  have Z3512 := (m.bitC 19 3 (by decide))
  have Z3514 := (m.bitC 19 4 (by decide))
  have Z3515 := (m.bitC 19 5 (by decide))
  have Z3517 := (m.bitC 20 0 (by decide))
  have Z3519 := (m.bitC 20 1 (by decide))
  have Z3522 := (m.bitC 20 3 (by decide))
  have Z3524 := (m.bitC 20 4 (by decide))
  have Z3531 := (m.bitC 21 3 (by decide))
  have Z3534 := (m.bitC 21 5 (by decide))
  have Z3545 := (m.bitC 23 0 (by decide))
  have Z3563 := (m.bitC 25 0 (by decide))
  have Z3564 := (m.bitC 25 1 (by decide))
  have Z3566 := (m.bitC 25 2 (by decide))
  have Z3568 := (m.bitC 25 3 (by decide))
  have Z3569 := (m.bitC 25 4 (by decide))
  have Z3570 := (m.bitC 25 5 (by decide))
  have Z3572 := (m.bitC 26 0 (by decide))
  have Z3574 := (m.bitC 26 1 (by decide))
  have Z3575 := (m.bitC 26 2 (by decide))
  have Z3578 := (m.bitC 26 4 (by decide))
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
  have Z3632 := (m.bitC 33 0 (by decide))
  have Z3645 := (m.bitC 34 2 (by decide))
  have Z3651 := (m.bitC 34 5 (by decide))
  have Z3652 := (m.bitC 35 0 (by decide))
  have Z3653 := (m.bitC 35 1 (by decide))
  have Z3656 := (m.bitC 35 3 (by decide))
  have Z3658 := (m.bitC 35 4 (by decide))
  have Z3660 := (m.bitC 35 5 (by decide))
  have Z3663 := (m.bitC 36 1 (by decide))
  have Z3671 := (m.bitC 37 0 (by decide))
  have Z3680 := (m.bitC 38 0 (by decide))
  have Z3684 := (m.bitC 38 3 (by decide))
  have Z3688 := (m.bitC 38 5 (by decide))
  have Z3689 := (m.bitC 39 0 (by decide))
  have Z3690 := (m.bitC 39 1 (by decide))
  have Z3696 := (m.bitC 39 5 (by decide))
  have Z3707 := (m.bitC 41 0 (by decide))
  have Z3708 := (m.bitC 41 1 (by decide))
  have Z3710 := (m.bitC 41 2 (by decide))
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
  have Z3742 := (m.bitC 45 0 (by decide))
  have Z3743 := (m.bitC 45 1 (by decide))
  have Z3746 := (m.bitC 45 3 (by decide))
  have Z3749 := (m.bitC 45 5 (by decide))
  have Z3750 := (m.bitC 46 0 (by decide))
  have Z3753 := (m.bitC 46 2 (by decide))
  have Z3754 := (m.bitC 46 3 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3757 := (m.bitC 46 5 (by decide))
  have Z3763 := (m.conC 10 (by decide))
  have Z3769 := (m.bitC 48 2 (by decide))
  have Z3803 := (m.bitC 52 1 (by decide))
  have Z3806 := (m.bitC 52 3 (by decide))
  have Z3811 := (m.bitC 53 1 (by decide))
  have Z3816 := (m.bitC 53 4 (by decide))
  have Z3817 := (m.bitC 53 5 (by decide))
  have Z3820 := (m.bitC 54 1 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3824 := (m.bitC 54 4 (by decide))
  have Z3825 := (m.bitC 54 5 (by decide))
  have Z3826 := (m.bitC 55 0 (by decide))
  have Z3827 := (m.bitC 55 1 (by decide))
  have Z3828 := (m.bitC 55 2 (by decide))
  have Z3829 := (m.bitC 55 3 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3832 := (m.bitC 55 5 (by decide))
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
  have Z3886 := (m.bitC 62 5 (by decide))
  have Z3893 := (m.unitC 4 0 (by decide))
  have Z3894 := (m.unitC 4 1 (by decide))
  have Z3895 := (m.pairC 1 0 2 0 (by decide))
  have Z3899 := (m.pairC 1 0 7 0 (by decide))
  have Z3900 := (m.pairC 1 0 7 1 (by decide))
  have Z3903 := (m.pairC 1 0 11 0 (by decide))
  have Z3905 := (m.pairC 1 0 19 0 (by decide))
  have Z3909 := (m.pairC 1 0 26 0 (by decide))
  have Z3911 := (m.pairC 1 0 28 0 (by decide))
  have Z3915 := (m.pairC 1 0 35 0 (by decide))
  have Z3917 := (m.pairC 1 0 41 0 (by decide))
  have Z3919 := (m.pairC 1 0 42 0 (by decide))
  have Z3921 := (m.pairC 1 0 44 0 (by decide))
  have Z3923 := (m.pairC 1 0 47 0 (by decide))
  have Z3927 := (m.pairC 1 0 50 0 (by decide))
  have Z3929 := (m.pairC 1 0 52 0 (by decide))
  have Z3931 := (m.pairC 1 0 55 0 (by decide))
  have Z3933 := (m.pairC 1 0 59 0 (by decide))
  have Z3935 := (m.pairC 1 0 61 0 (by decide))
  have Z3937 := (m.pairC 1 0 62 0 (by decide))
  have Z3940 := (m.pairC 2 0 7 1 (by decide))
  have Z3943 := (m.pairC 2 0 11 0 (by decide))
  have Z3945 := (m.pairC 2 0 19 0 (by decide))
  have Z3949 := (m.pairC 2 0 26 0 (by decide))
  have Z3951 := (m.pairC 2 0 28 0 (by decide))
  have Z3955 := (m.pairC 2 0 35 0 (by decide))
  have Z3957 := (m.pairC 2 0 41 0 (by decide))
  have Z3959 := (m.pairC 2 0 42 0 (by decide))
  have Z3961 := (m.pairC 2 0 44 0 (by decide))
  have Z3963 := (m.pairC 2 0 47 0 (by decide))
  have Z3967 := (m.pairC 2 0 50 0 (by decide))
  have Z3969 := (m.pairC 2 0 52 0 (by decide))
  have Z3971 := (m.pairC 2 0 55 0 (by decide))
  have Z3973 := (m.pairC 2 0 59 0 (by decide))
  have Z3975 := (m.pairC 2 0 61 0 (by decide))
  have Z3977 := (m.pairC 2 0 62 0 (by decide))
  have Z3979 := (m.pairC 7 0 11 0 (by decide))
  have Z3980 := (m.pairC 7 1 11 0 (by decide))
  have Z3981 := (m.pairC 7 0 19 0 (by decide))
  have Z3982 := (m.pairC 7 1 19 0 (by decide))
  have Z3985 := (m.pairC 7 0 26 0 (by decide))
  have Z3986 := (m.pairC 7 1 26 0 (by decide))
  have Z3987 := (m.pairC 7 0 28 0 (by decide))
  have Z3988 := (m.pairC 7 1 28 0 (by decide))
  have Z3991 := (m.pairC 7 0 35 0 (by decide))
  have Z3992 := (m.pairC 7 1 35 0 (by decide))
  have Z3993 := (m.pairC 7 0 41 0 (by decide))
  have Z3994 := (m.pairC 7 1 41 0 (by decide))
  have Z3995 := (m.pairC 7 0 42 0 (by decide))
  have Z3996 := (m.pairC 7 1 42 0 (by decide))
  have Z3997 := (m.pairC 7 0 44 0 (by decide))
  have Z3998 := (m.pairC 7 1 44 0 (by decide))
  have Z3999 := (m.pairC 7 0 47 0 (by decide))
  have Z4000 := (m.pairC 7 1 47 0 (by decide))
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
  have Z4017 := (m.pairC 11 0 26 0 (by decide))
  have Z4018 := (m.pairC 11 0 28 0 (by decide))
  have Z4020 := (m.pairC 11 0 35 0 (by decide))
  have Z4021 := (m.pairC 11 0 41 0 (by decide))
  have Z4022 := (m.pairC 11 0 42 0 (by decide))
  have Z4023 := (m.pairC 11 0 44 0 (by decide))
  have Z4024 := (m.pairC 11 0 47 0 (by decide))
  have Z4026 := (m.pairC 11 0 50 0 (by decide))
  have Z4027 := (m.pairC 11 0 52 0 (by decide))
  have Z4028 := (m.pairC 11 0 55 0 (by decide))
  have Z4029 := (m.pairC 11 0 59 0 (by decide))
  have Z4030 := (m.pairC 11 0 61 0 (by decide))
  have Z4031 := (m.pairC 11 0 62 0 (by decide))
  have Z4033 := (m.pairC 19 0 26 0 (by decide))
  have Z4034 := (m.pairC 19 0 28 0 (by decide))
  have Z4036 := (m.pairC 19 0 35 0 (by decide))
  have Z4037 := (m.pairC 19 0 41 0 (by decide))
  have Z4038 := (m.pairC 19 0 42 0 (by decide))
  have Z4039 := (m.pairC 19 0 44 0 (by decide))
  have Z4040 := (m.pairC 19 0 47 0 (by decide))
  have Z4042 := (m.pairC 19 0 50 0 (by decide))
  have Z4043 := (m.pairC 19 0 52 0 (by decide))
  have Z4044 := (m.pairC 19 0 55 0 (by decide))
  have Z4045 := (m.pairC 19 0 59 0 (by decide))
  have Z4046 := (m.pairC 19 0 61 0 (by decide))
  have Z4047 := (m.pairC 19 0 62 0 (by decide))
  have Z4063 := (m.pairC 26 0 28 0 (by decide))
  have Z4065 := (m.pairC 26 0 35 0 (by decide))
  have Z4066 := (m.pairC 26 0 41 0 (by decide))
  have Z4067 := (m.pairC 26 0 42 0 (by decide))
  have Z4068 := (m.pairC 26 0 44 0 (by decide))
  have Z4069 := (m.pairC 26 0 47 0 (by decide))
  have Z4071 := (m.pairC 26 0 50 0 (by decide))
  have Z4072 := (m.pairC 26 0 52 0 (by decide))
  have Z4073 := (m.pairC 26 0 55 0 (by decide))
  have Z4074 := (m.pairC 26 0 59 0 (by decide))
  have Z4075 := (m.pairC 26 0 61 0 (by decide))
  have Z4076 := (m.pairC 26 0 62 0 (by decide))
  have Z4078 := (m.pairC 28 0 35 0 (by decide))
  have Z4079 := (m.pairC 28 0 41 0 (by decide))
  have Z4080 := (m.pairC 28 0 42 0 (by decide))
  have Z4081 := (m.pairC 28 0 44 0 (by decide))
  have Z4082 := (m.pairC 28 0 47 0 (by decide))
  have Z4084 := (m.pairC 28 0 50 0 (by decide))
  have Z4085 := (m.pairC 28 0 52 0 (by decide))
  have Z4086 := (m.pairC 28 0 55 0 (by decide))
  have Z4087 := (m.pairC 28 0 59 0 (by decide))
  have Z4088 := (m.pairC 28 0 61 0 (by decide))
  have Z4089 := (m.pairC 28 0 62 0 (by decide))
  have Z4102 := (m.pairC 35 0 41 0 (by decide))
  have Z4103 := (m.pairC 35 0 42 0 (by decide))
  have Z4104 := (m.pairC 35 0 44 0 (by decide))
  have Z4105 := (m.pairC 35 0 47 0 (by decide))
  have Z4107 := (m.pairC 35 0 50 0 (by decide))
  have Z4108 := (m.pairC 35 0 52 0 (by decide))
  have Z4109 := (m.pairC 35 0 55 0 (by decide))
  have Z4110 := (m.pairC 35 0 59 0 (by decide))
  have Z4111 := (m.pairC 35 0 61 0 (by decide))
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
  have Z4123 := (m.pairC 42 0 44 0 (by decide))
  have Z4124 := (m.pairC 42 0 47 0 (by decide))
  have Z4126 := (m.pairC 42 0 50 0 (by decide))
  have Z4127 := (m.pairC 42 0 52 0 (by decide))
  have Z4128 := (m.pairC 42 0 55 0 (by decide))
  have Z4129 := (m.pairC 42 0 59 0 (by decide))
  have Z4130 := (m.pairC 42 0 61 0 (by decide))
  have Z4131 := (m.pairC 42 0 62 0 (by decide))
  have Z4132 := (m.pairC 44 0 47 0 (by decide))
  have Z4134 := (m.pairC 44 0 50 0 (by decide))
  have Z4135 := (m.pairC 44 0 52 0 (by decide))
  have Z4136 := (m.pairC 44 0 55 0 (by decide))
  have Z4137 := (m.pairC 44 0 59 0 (by decide))
  have Z4138 := (m.pairC 44 0 61 0 (by decide))
  have Z4139 := (m.pairC 44 0 62 0 (by decide))
  have Z4141 := (m.pairC 47 0 50 0 (by decide))
  have Z4142 := (m.pairC 47 0 52 0 (by decide))
  have Z4143 := (m.pairC 47 0 55 0 (by decide))
  have Z4144 := (m.pairC 47 0 59 0 (by decide))
  have Z4145 := (m.pairC 47 0 61 0 (by decide))
  have Z4146 := (m.pairC 47 0 62 0 (by decide))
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
  intro h26 h28 h32 h48 h51 h58 h59 h64 h81 h82 h114 h125
  have u26 := posOk (f:=f) (i:=26) ((cell (p:=z) (x:=25) (s:=0) (by decide) (by decide)).mpr h26)
  have u28 := negOk (f:=f) (i:=28) (fun eq => h28 ((cell (p:=z) (x:=27) (s:=0) (by decide) (by decide)).mp eq))
  have u32 := posOk (f:=f) (i:=32) ((cell (p:=z) (x:=31) (s:=0) (by decide) (by decide)).mpr h32)
  have u48 := negOk (f:=f) (i:=48) (fun eq => h48 ((cell (p:=z) (x:=47) (s:=0) (by decide) (by decide)).mp eq))
  have u51 := negOk (f:=f) (i:=51) (fun eq => h51 ((cell (p:=z) (x:=50) (s:=0) (by decide) (by decide)).mp eq))
  have u58 := negOk (f:=f) (i:=58) (fun eq => h58 ((cell (p:=z) (x:=57) (s:=0) (by decide) (by decide)).mp eq))
  have u59 := negOk (f:=f) (i:=59) (fun eq => h59 ((cell (p:=z) (x:=58) (s:=0) (by decide) (by decide)).mp eq))
  have u64 := negOk (f:=f) (i:=64) (fun eq => h64 ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mp eq))
  have u81 := posOk (f:=f) (i:=81) ((cell (p:=z) (x:=16) (s:=1) (by decide) (by decide)).mpr h81)
  have u82 := posOk (f:=f) (i:=82) ((cell (p:=z) (x:=17) (s:=1) (by decide) (by decide)).mpr h82)
  have u114 := posOk (f:=f) (i:=114) ((cell (p:=z) (x:=49) (s:=1) (by decide) (by decide)).mpr h114)
  have u125 := negOk (f:=f) (i:=125) (fun eq => h125 ((cell (p:=z) (x:=60) (s:=1) (by decide) (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u66 := (R u81 (R u65 Z22 65) 81)
  have u67 := (R u81 (R u65 Z26 65) 81)
  have u73 := (R u81 (R u65 Z31 65) 81)
  have u97 := (R u81 (R u65 Z33 65) 81)
  have u6 := Z247
  have u70 := Z248
  have u7 := Z281
  have u71 := Z282
  have u17 := (R u81 Z792 81)
  have u83 := (R u82 (R u81 (R u65 Z821 65) 81) 82)
  have u85 := (R u82 (R u81 (R u65 Z824 65) 81) 82)
  have u89 := (R u82 (R u81 (R u65 Z826 65) 81) 82)
  have u113 := (R u82 (R u81 (R u65 Z828 65) 81) 82)
  have u18 := (R u82 Z845 82)
  have u84 := (R u114 (R u82 (R u81 Z875 81) 82) 114)
  have u86 := (R u114 (R u82 (R u81 Z878 81) 82) 114)
  have u90 := (R u114 (R u82 (R u81 Z880 81) 82) 114)
  have u96 := (R u32 Z1587 32)
  have u50 := (R u114 Z2541 114)
  have u57 := Z2912
  have u121 := Z2913
  have u5 := Z3893
  have u69 := Z3894
  have good : Claims4 f s2314365 := ⟨⟨⟨⟨⟨⟨(R u1 Z5 1),Z3750,(R u1 Z5 1),(R u1 Z5 1)⟩,(R (R (R Z1423 u84 84) u90 90) u96 96),Z2217,(R Z2881 u64 64)⟩,⟨⟨(R u26 Z431 26),Z3933,(R u26 Z431 26),(R u26 Z431 26)⟩,(R Z1581 u96 96),(R Z2328 u125 125),Z3104⟩,⟨⟨Z633,(R Z4034 u84 84),Z633,Z633⟩,Z1849,Z2464,(R Z3315 u96 96)⟩,⟨⟨(R (R Z977 u18 18) u28 28),Z4135,(R (R Z977 u18 18) u28 28),(R (R Z977 u18 18) u28 28)⟩,Z2045,(R (R (R Z2748 u85 85) u113 113) u125 125),Z3517⟩⟩,⟨⟨⟨(R (R (R Z190 u66 66) u67 67) u84 84),Z3826,(R (R (R Z190 u66 66) u67 67) u84 84),(R (R (R Z190 u66 66) u67 67) u84 84)⟩,(R (R Z1477 u89 89) u125 125),Z2243,(R u57 Z2923 57)⟩,⟨⟨Z490,Z3973,Z490,Z490⟩,(R u1 Z1650 1),Z2361,(R (R Z3181 u58 58) u64 64)⟩,⟨⟨(R u70 Z673 70),Z4068,(R u70 Z673 70),(R u70 Z673 70)⟩,(R u6 Z1912 6),(R u57 Z2505 57),Z3339⟩,⟨⟨(R u7 Z1126 7),Z4158,(R u7 Z1126 7),(R u7 Z1126 7)⟩,(R u57 Z2083 57),Z2782,Z3578⟩⟩,⟨⟨⟨(R u7 Z286 7),Z3863,(R u7 Z286 7),(R u7 Z286 7)⟩,(R u32 Z1497 32),Z2265,(R u121 (R u114 Z2980 114) 121)⟩,⟨⟨Z538,Z3996,Z538,Z538⟩,Z1748,Z2393,Z3231⟩,⟨⟨(R u7 Z706 7),Z4087,(R u7 Z706 7),(R u7 Z706 7)⟩,(R u70 Z1949 70),(R Z2645 u83 83),Z3390⟩,⟨(R u32 Z1181 32),Z2148,Z2821,Z3651⟩⟩,⟨⟨⟨(R u7 (R u6 Z318 6) 7),Z3886,(R u7 (R u6 Z318 6) 7),(R u7 (R u6 Z318 6) 7)⟩,(R u32 Z1544 32),Z2297,(R (R (R Z3076 u28 28) u58 58) u59 59)⟩,⟨⟨Z576,Z4014,Z576,Z576⟩,Z1812,Z2415,(R Z3260 u125 125)⟩,⟨⟨Z769,(R Z4117 u51 51),Z769,Z769⟩,(R u71 Z1997 71),Z2690,Z3462⟩,⟨(R (R u26 (R Z1294 u18 18) 26) u58 58),Z2179,Z2847,Z3710⟩⟩⟩,⟨⟨⟨⟨(R u6 (R u1 Z36 1) 6),Z3757,(R u6 (R u1 Z36 1) 6),(R u6 (R u1 Z36 1) 6)⟩,Z1436,Z2221,Z2887⟩,⟨⟨(R u26 Z440 26),Z3943,(R u26 Z440 26),(R u26 Z440 26)⟩,(R Z1585 u96 96),Z2336,(R u57 Z3112 57)⟩,⟨⟨(R u6 Z642 6),(R Z4039 u84 84),(R u6 Z642 6),(R u6 Z642 6)⟩,Z1860,Z2469,Z3319⟩,⟨⟨(R (R Z1025 u5 5) u17 17),Z4139,(R (R Z1025 u5 5) u17 17),(R (R Z1025 u5 5) u17 17)⟩,Z2059,Z2753,Z3531⟩⟩,⟨⟨⟨(R u6 Z258 6),Z3830,(R u6 Z258 6),(R u6 Z258 6)⟩,(R u32 (R u26 Z1482 26) 32),Z2253,(R u57 Z2927 57)⟩,⟨⟨Z500,Z3980,Z500,Z500⟩,Z1693,Z2366,Z3199⟩,⟨⟨(R u70 Z679 70),Z4073,(R u70 Z679 70),(R u70 Z679 70)⟩,(R u6 Z1921 6),(R u114 (R u82 Z2580 82) 114),Z3353⟩,⟨⟨(R u71 Z1144 71),Z4162,(R u71 Z1144 71),(R u71 Z1144 71)⟩,(R (R Z2112 u73 73) u97 97),(R u114 Z2790 114),Z3593⟩⟩,⟨⟨⟨(R u7 Z297 7),Z3873,(R u7 Z297 7),(R u7 Z297 7)⟩,(R (R (R Z1528 u86 86) u90 90) u96 96),Z2269,(R u121 Z3029 121)⟩,⟨⟨(R Z552 u28 28),(R Z4000 u48 48),(R Z552 u28 28),(R Z552 u28 28)⟩,Z1777,Z2398,(R (R Z3236 u59 59) u64 64)⟩,⟨⟨(R u71 Z721 71),Z4103,(R u71 Z721 71),(R u71 Z721 71)⟩,Z1958,Z2665,Z3425⟩,⟨(R (R (R Z1215 u84 84) u86 86) u96 96),Z2155,Z2834,Z3658⟩⟩,⟨⟨⟨(R u71 (R u70 Z344 70) 71),Z3903,(R u71 (R u70 Z344 70) 71),(R u71 (R u70 Z344 70) 71)⟩,Z1549,Z2304,Z3086⟩,⟨⟨Z580,Z4020,Z580,Z580⟩,Z1825,Z2420,Z3292⟩,⟨⟨(R Z791 u96 96),Z4121,(R Z791 u96 96),(R Z791 u96 96)⟩,(R u71 Z2003 71),Z2702,Z3472⟩,⟨Z1339,(R Z2193 u59 59),Z2854,Z3718⟩⟩⟩,⟨⟨⟨⟨(R u7 (R u1 Z99 1) 7),Z3806,(R u7 (R u1 Z99 1) 7),(R u7 (R u1 Z99 1) 7)⟩,Z1445,Z2226,Z2896⟩,⟨⟨(R (R (R Z472 u66 66) u73 73) u90 90),Z3955,(R (R (R Z472 u66 66) u73 73) u90 90),(R (R (R Z472 u66 66) u73 73) u90 90)⟩,(R u32 (R Z1608 u28 28) 32),Z2348,(R u57 Z3122 57)⟩,⟨⟨(R u6 Z650 6),(R Z4044 u84 84),(R u6 Z650 6),(R u6 Z650 6)⟩,Z1880,Z2475,Z3323⟩,⟨⟨(R u6 Z1073 6),(R Z4144 u48 48),(R u6 Z1073 6),(R u6 Z1073 6)⟩,(R u57 Z2067 57),Z2761,Z3564⟩⟩,⟨⟨⟨(R u6 Z262 6),Z3837,(R u6 Z262 6),(R u6 Z262 6)⟩,(R u26 Z1486 26),Z2257,(R u121 Z2933 121)⟩,⟨⟨Z519,Z3986,Z519,Z519⟩,Z1704,Z2371,(R Z3206 u125 125)⟩,⟨⟨(R u7 Z691 7),Z4078,(R u7 Z691 7),(R u7 Z691 7)⟩,Z1926,(R u114 (R u82 Z2587 82) 114),Z3376⟩,⟨⟨Z1163,Z4166,Z1163,Z1163⟩,Z2135,(R Z2803 u86 86),Z3614⟩⟩,⟨⟨⟨(R u71 Z303 71),Z3877,(R u71 Z303 71),(R u71 Z303 71)⟩,(R u32 Z1535 32),Z2274,(R u121 Z3039 121)⟩,⟨⟨Z559,Z4006,Z559,Z559⟩,(R (R Z1794 u67 67) u97 97),(R Z2406 u48 48),Z3245⟩,⟨⟨(R u71 Z729 71),Z4108,(R u71 Z729 71),(R u71 Z729 71)⟩,(R u7 Z1976 7),(R u114 Z2675 114),Z3434⟩,⟨(R u57 Z1229 57),Z2164,Z2838,Z3680⟩⟩,⟨⟨⟨(R u1 Z379 1),Z3915,(R u1 Z379 1),(R u1 Z379 1)⟩,Z1560,Z2313,Z3096⟩,⟨⟨(R Z601 u5 5),(R Z4024 u48 48),(R Z601 u5 5),(R Z601 u5 5)⟩,Z1831,Z2425,Z3298⟩,⟨⟨Z957,(R Z4126 u51 51),Z957,Z957⟩,Z2017,Z2712,Z3503⟩,⟨(R (R Z1347 u28 28) u59 59),Z2197,Z2858,Z3724⟩⟩⟩,⟨⟨⟨⟨Z162,Z3820,Z162,Z162⟩,Z1454,Z2233,Z2908⟩,⟨⟨Z481,(R Z3963 u48 48),Z481,Z481⟩,(R (R u32 (R Z1612 u28 28) 32) u64 64),Z2357,Z3166⟩,⟨⟨(R u70 Z664 70),Z4063,(R u70 Z664 70),(R u70 Z664 70)⟩,(R (R Z1901 u69 69) u97 97),Z2484,Z3331⟩,⟨⟨(R u7 Z1113 7),(R Z4154 u51 51),(R u7 Z1113 7),(R u7 Z1113 7)⟩,(R u57 Z2076 57),(R Z2776 u50 50),Z3570⟩⟩,⟨⟨⟨(R u70 Z273 70),Z3859,(R u70 Z273 70),(R u70 Z273 70)⟩,(R u32 (R u26 Z1492 26) 32),Z2261,(R u121 (R u114 Z2974 114) 121)⟩,⟨⟨Z527,Z3992,Z527,Z527⟩,(R u114 Z1733 114),Z2379,Z3210⟩,⟨⟨(R u7 Z700 7),(R Z4082 u48 48),(R u7 Z700 7),(R u7 Z700 7)⟩,(R u70 Z1941 70),(R Z2641 u113 113),Z3384⟩,⟨(R u32 Z1172 32),(R Z2142 u58 58),Z2810,Z3619⟩⟩,⟨⟨⟨(R u71 (R (R Z314 u67 67) u69 69) 71),Z3881,(R u71 (R (R Z314 u67 67) u69 69) 71),(R u71 (R (R Z314 u67 67) u69 69) 71)⟩,(R u32 Z1539 32),Z2280,Z3052⟩,⟨⟨Z567,Z4010,Z567,Z567⟩,Z1799,Z2411,Z3255⟩,⟨⟨Z739,Z4112,Z739,Z739⟩,(R u71 Z1988 71),Z2681,Z3441⟩,⟨(R (R u26 (R Z1290 u18 18) 26) u28 28),Z2168,Z2843,Z3690⟩⟩,⟨⟨⟨Z421,(R Z3923 u48 48),Z421,Z421⟩,Z1575,(R Z2323 u125 125),Z3100⟩,⟨⟨Z616,Z4029,Z616,Z616⟩,Z1842,Z2433,Z3307⟩,⟨⟨(R (R Z973 u18 18) u28 28),Z4130,(R (R Z973 u18 18) u28 28),(R (R Z973 u18 18) u28 28)⟩,Z2039,Z2724,Z3510⟩,⟨(R (R Z1372 u83 83) u89 89),Z2207,Z2863,Z3742⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z7 1),Z3753,(R u1 Z7 1),(R u1 Z7 1)⟩,(R (R (R Z1427 u84 84) u90 90) u96 96),Z2218,(R Z2883 u64 64)⟩,⟨⟨(R u26 Z433 26),Z3935,(R u26 Z433 26),(R u26 Z433 26)⟩,(R Z1582 u96 96),Z2329,(R u57 Z3106 57)⟩,⟨⟨(R u6 Z635 6),(R Z4036 u84 84),(R u6 Z635 6),(R u6 Z635 6)⟩,Z1850,Z2466,(R Z3316 u96 96)⟩,⟨⟨Z1008,Z4136,Z1008,Z1008⟩,Z2048,(R (R Z2749 u85 85) u113 113),Z3519⟩⟩,⟨⟨⟨(R u6 Z255 6),Z3827,(R u6 Z255 6),(R u6 Z255 6)⟩,(R (R (R Z1479 u85 85) u89 89) u125 125),Z2250,(R u57 Z2924 57)⟩,⟨⟨Z493,Z3975,Z493,Z493⟩,(R u1 Z1653 1),Z2362,(R Z3183 u58 58)⟩,⟨⟨(R u70 Z674 70),(R Z4069 u48 48),(R u70 Z674 70),(R u70 Z674 70)⟩,(R u6 Z1915 6),(R (R (R Z2511 u17 17) u50 50) u51 51),Z3341⟩,⟨⟨(R u7 Z1127 7),Z4159,(R u7 Z1127 7),(R u7 Z1127 7)⟩,(R u121 Z2093 121),(R u114 Z2784 114),Z3579⟩⟩,⟨⟨⟨(R u7 Z287 7),Z3864,(R u7 Z287 7),(R u7 Z287 7)⟩,(R u26 Z1499 26),Z2266,(R u121 Z3026 121)⟩,⟨⟨Z540,Z3997,Z540,Z540⟩,Z1751,Z2394,(R (R Z3232 u59 59) u64 64)⟩,⟨⟨Z709,Z4088,Z709,Z709⟩,(R u70 Z1950 70),(R (R Z2646 u83 83) u113 113),Z3410⟩,⟨Z1186,Z2150,(R Z2829 u51 51),Z3652⟩⟩,⟨⟨⟨(R u7 (R u6 Z319 6) 7),Z3895,(R u7 (R u6 Z319 6) 7),(R u7 (R u6 Z319 6) 7)⟩,Z1545,Z2299,(R (R (R Z3078 u28 28) u58 58) u64 64)⟩,⟨⟨Z577,(R Z4015 u84 84),Z577,Z577⟩,Z1820,Z2416,(R Z3261 u125 125)⟩,⟨⟨Z772,Z4118,Z772,Z772⟩,(R u71 Z1999 71),(R Z2698 u84 84),Z3469⟩,⟨(R (R (R u26 (R Z1295 u18 18) 26) u28 28) u58 58),Z2183,Z2849,Z3713⟩⟩⟩,⟨⟨⟨⟨(R u6 (R u1 Z40 1) 6),Z3763,(R u6 (R u1 Z40 1) 6),(R u6 (R u1 Z40 1) 6)⟩,Z1438,Z2222,Z2888⟩,⟨⟨Z460,(R Z3945 u84 84),Z460,Z460⟩,(R u32 Z1590 32),Z2337,(R u57 Z3116 57)⟩,⟨⟨(R u6 Z644 6),(R (R Z4040 u48 48) u84 84),(R u6 Z644 6),(R u6 Z644 6)⟩,Z1866,Z2471,Z3320⟩,⟨⟨(R (R Z1027 u5 5) u17 17),(R (R Z4141 u48 48) u51 51),(R (R Z1027 u5 5) u17 17),(R (R Z1027 u5 5) u17 17)⟩,Z2060,Z2755,Z3534⟩⟩,⟨⟨⟨(R u6 Z259 6),Z3832,(R u6 Z259 6),(R u6 Z259 6)⟩,(R u32 Z1483 32),Z2254,(R u57 Z2928 57)⟩,⟨⟨Z506,(R Z3981 u84 84),Z506,Z506⟩,Z1694,Z2367,Z3200⟩,⟨⟨Z682,Z4074,Z682,Z682⟩,(R u6 Z1923 6),(R u114 (R u82 Z2582 82) 114),Z3372⟩,⟨⟨(R u71 Z1146 71),Z4163,(R u71 Z1146 71),(R u71 Z1146 71)⟩,Z2117,(R u114 Z2791 114),Z3596⟩⟩,⟨⟨⟨(R u7 (R Z298 u5 5) 7),Z3874,(R u7 (R Z298 u5 5) 7),(R u7 (R Z298 u5 5) 7)⟩,(R (R (R Z1529 u86 86) u90 90) u96 96),Z2270,(R u121 Z3036 121)⟩,⟨⟨(R Z553 u28 28),(R Z4003 u51 51),(R Z553 u28 28),(R Z553 u28 28)⟩,Z1778,Z2399,(R Z3237 u59 59)⟩,⟨⟨(R u71 Z723 71),Z4104,(R u71 Z723 71),(R u71 Z723 71)⟩,(R u7 Z1965 7),Z2666,Z3427⟩,⟨(R u57 (R u26 Z1220 26) 57),Z2158,Z2835,Z3660⟩⟩,⟨⟨⟨(R u71 (R u70 Z345 70) 71),(R Z3905 u84 84),(R u71 (R u70 Z345 70) 71),(R u71 (R u70 Z345 70) 71)⟩,Z1550,Z2307,Z3090⟩,⟨⟨Z590,Z4021,Z590,Z590⟩,Z1826,Z2421,Z3293⟩,⟨⟨Z903,Z4122,Z903,Z903⟩,(R u71 Z2004 71),Z2704,Z3475⟩,⟨(R (R Z1344 u28 28) u59 59),(R Z2194 u59 59),Z2855,Z3719⟩⟩⟩,⟨⟨⟨⟨(R u7 (R u1 Z100 1) 7),Z3811,(R u7 (R u1 Z100 1) 7),(R u7 (R u1 Z100 1) 7)⟩,Z1450,Z2227,Z2902⟩,⟨⟨Z474,Z3957,Z474,Z474⟩,(R (R u32 (R Z1609 u28 28) 32) u64 64),(R Z2351 u48 48),(R u57 Z3123 57)⟩,⟨⟨(R u6 Z651 6),(R Z4045 u84 84),(R u6 Z651 6),(R u6 Z651 6)⟩,Z1886,Z2476,Z3324⟩,⟨⟨(R u6 Z1077 6),(R Z4145 u48 48),(R u6 Z1077 6),(R u6 Z1077 6)⟩,(R u57 Z2070 57),Z2762,Z3566⟩⟩,⟨⟨⟨(R u6 Z263 6),Z3841,(R u6 Z263 6),(R u6 Z263 6)⟩,(R u26 Z1487 26),Z2258,(R u121 Z2937 121)⟩,⟨⟨(R (R Z521 u67 67) u73 73),Z3987,(R (R Z521 u67 67) u73 73),(R (R Z521 u67 67) u73 73)⟩,(R Z1716 u50 50),Z2372,(R Z3207 u125 125)⟩,⟨⟨(R u7 Z694 7),Z4079,(R u7 Z694 7),(R u7 Z694 7)⟩,(R u70 Z1935 70),(R u114 (R Z2588 u113 113) 114),Z3378⟩,⟨⟨Z1164,Z4167,Z1164,Z1164⟩,(R Z2138 u58 58),Z2806,Z3615⟩⟩,⟨⟨⟨(R u71 Z311 71),Z3878,(R u71 Z311 71),(R u71 Z311 71)⟩,(R u32 Z1536 32),Z2275,(R u121 Z3040 121)⟩,⟨⟨Z563,Z4007,Z563,Z563⟩,(R (R Z1795 u67 67) u97 97),(R Z2407 u48 48),Z3246⟩,⟨⟨(R u71 Z730 71),Z4109,(R u71 Z730 71),(R u71 Z730 71)⟩,(R u7 Z1977 7),(R u114 Z2676 114),Z3436⟩,⟨(R u57 Z1232 57),Z2165,Z2839,Z3684⟩⟩,⟨⟨⟨(R u1 Z382 1),Z3917,(R u1 Z382 1),(R u1 Z382 1)⟩,Z1571,Z2315,Z3097⟩,⟨⟨(R Z602 u5 5),(R Z4026 u51 51),(R Z602 u5 5),(R Z602 u5 5)⟩,Z1832,Z2427,Z3301⟩,⟨⟨Z958,Z4127,Z958,Z958⟩,Z2023,Z2713,Z3505⟩,⟨Z1354,Z2198,Z2859,Z3733⟩⟩⟩,⟨⟨⟨⟨Z163,Z3823,Z163,Z163⟩,Z1457,Z2237,Z2909⟩,⟨⟨Z484,(R Z3967 u51 51),Z484,Z484⟩,(R (R u32 (R Z1613 u28 28) 32) u64 64),Z2358,Z3178⟩,⟨⟨(R u70 Z667 70),Z4065,(R u70 Z667 70),(R u70 Z667 70)⟩,(R (R Z1903 u69 69) u97 97),Z2485,Z3333⟩,⟨⟨(R u7 Z1116 7),(R Z4155 u51 51),(R u7 Z1116 7),(R u7 Z1116 7)⟩,(R u57 Z2078 57),(R Z2778 u50 50),Z3572⟩⟩,⟨⟨⟨(R u70 Z278 70),Z3860,(R u70 Z278 70),(R u70 Z278 70)⟩,(R u32 (R u26 Z1493 26) 32),Z2262,(R u121 Z2975 121)⟩,⟨⟨Z528,Z3993,Z528,Z528⟩,(R u114 Z1736 114),Z2380,Z3211⟩,⟨⟨(R u7 Z701 7),(R Z4084 u51 51),(R u7 Z701 7),(R u7 Z701 7)⟩,(R u70 Z1944 70),(R (R Z2642 u83 83) u113 113),Z3385⟩,⟨(R u32 Z1174 32),(R Z2143 u58 58),Z2814,Z3620⟩⟩,⟨⟨⟨Z315,Z3882,Z315,Z315⟩,(R u32 Z1540 32),Z2285,(R (R (R Z3073 u58 58) u59 59) u64 64)⟩,⟨⟨Z570,Z4011,Z570,Z570⟩,Z1800,Z2412,Z3257⟩,⟨⟨(R u32 Z745 32),Z4113,(R u32 Z745 32),(R u32 Z745 32)⟩,(R u71 Z1991 71),(R u114 Z2684 114),Z3443⟩,⟨(R (R (R u26 (R Z1291 u18 18) 26) u28 28) u58 58),Z2169,Z2844,Z3696⟩⟩,⟨⟨⟨(R u26 Z424 26),(R Z3927 u51 51),(R u26 Z424 26),(R u26 Z424 26)⟩,Z1576,(R Z2325 u125 125),Z3101⟩,⟨⟨Z622,Z4030,Z622,Z622⟩,Z1846,Z2434,(R Z3312 u96 96)⟩,⟨⟨(R Z974 u18 18),Z4131,(R Z974 u18 18),(R Z974 u18 18)⟩,Z2040,Z2725,Z3512⟩,⟨(R (R Z1374 u83 83) u89 89),Z2209,Z2866,Z3743⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z16 1),Z3754,(R u1 Z16 1),(R u1 Z16 1)⟩,Z1428,Z2219,(R Z2884 u64 64)⟩,⟨⟨Z434,Z3937,Z434,Z434⟩,(R Z1583 u96 96),Z2334,(R u57 Z3110 57)⟩,⟨⟨(R u6 Z638 6),(R Z4037 u84 84),(R u6 Z638 6),(R u6 Z638 6)⟩,Z1851,Z2467,Z3317⟩,⟨⟨Z1013,Z4137,Z1013,Z1013⟩,Z2051,(R (R (R Z2751 u85 85) u113 113) u125 125),Z3522⟩⟩,⟨⟨⟨(R u6 Z256 6),Z3828,(R u6 Z256 6),(R u6 Z256 6)⟩,(R (R (R Z1480 u85 85) u89 89) u125 125),Z2251,(R u57 Z2925 57)⟩,⟨⟨Z495,Z3977,Z495,Z495⟩,(R u1 Z1656 1),Z2363,(R (R Z3184 u58 58) u64 64)⟩,⟨⟨(R u70 Z676 70),(R Z4071 u51 51),(R u70 Z676 70),(R u70 Z676 70)⟩,(R u6 Z1918 6),(R u114 Z2578 114),Z3351⟩,⟨⟨(R u7 Z1129 7),Z4160,(R u7 Z1129 7),(R u7 Z1129 7)⟩,(R u121 Z2096 121),(R u114 Z2785 114),Z3589⟩⟩,⟨⟨⟨(R u7 Z295 7),Z3866,(R u7 Z295 7),(R u7 Z295 7)⟩,(R u26 Z1500 26),Z2267,(R u121 Z3027 121)⟩,⟨⟨(R Z550 u28 28),Z3998,(R Z550 u28 28),(R Z550 u28 28)⟩,(R Z1769 u51 51),Z2395,(R (R Z3233 u59 59) u64 64)⟩,⟨⟨(R u71 Z714 71),Z4089,(R u71 Z714 71),(R u71 Z714 71)⟩,(R u70 Z1951 70),Z2647,Z3422⟩,⟨(R (R (R Z1210 u84 84) u86 86) u96 96),Z2152,(R Z2832 u51 51),Z3653⟩⟩,⟨⟨⟨(R u71 (R u70 Z342 70) 71),Z3899,(R u71 (R u70 Z342 70) 71),(R u71 (R u70 Z342 70) 71)⟩,Z1546,Z2301,Z3084⟩,⟨⟨Z578,Z4017,Z578,Z578⟩,Z1823,Z2418,(R Z3263 u125 125)⟩,⟨⟨Z778,Z4119,Z778,Z778⟩,(R u71 Z2000 71),Z2700,Z3470⟩,⟨Z1322,Z2188,Z2850,Z3715⟩⟩⟩,⟨⟨⟨⟨(R u6 (R u1 Z42 1) 6),Z3769,(R u6 (R u1 Z42 1) 6),(R u6 (R u1 Z42 1) 6)⟩,Z1440,Z2223,Z2890⟩,⟨⟨(R (R (R Z468 u66 66) u73 73) u90 90),Z3949,(R (R (R Z468 u66 66) u73 73) u90 90),(R (R (R Z468 u66 66) u73 73) u90 90)⟩,(R u32 Z1595 32),Z2339,(R u57 Z3117 57)⟩,⟨⟨(R u6 Z647 6),(R (R Z4042 u51 51) u84 84),(R u6 Z647 6),(R u6 Z647 6)⟩,Z1869,Z2472,Z3321⟩,⟨⟨(R u6 Z1060 6),(R Z4142 u48 48),(R u6 Z1060 6),(R u6 Z1060 6)⟩,Z2061,Z2756,Z3545⟩⟩,⟨⟨⟨(R u6 Z260 6),Z3833,(R u6 Z260 6),(R u6 Z260 6)⟩,(R u32 Z1484 32),Z2255,(R (R (R u57 Z2929 57) u58 58) u59 59)⟩,⟨⟨Z507,(R Z3982 u84 84),Z507,Z507⟩,Z1695,Z2368,Z3204⟩,⟨⟨Z686,Z4075,Z686,Z686⟩,(R u6 Z1924 6),(R u114 (R u82 Z2583 82) 114),Z3373⟩,⟨⟨(R u71 Z1156 71),Z4164,(R u71 Z1156 71),(R u71 Z1156 71)⟩,Z2124,Z2793,Z3611⟩⟩,⟨⟨⟨(R u71 Z301 71),Z3875,(R u71 Z301 71),(R u71 Z301 71)⟩,(R (R (R Z1533 u86 86) u90 90) u96 96),Z2272,(R u121 Z3037 121)⟩,⟨⟨Z554,(R Z4004 u51 51),Z554,Z554⟩,Z1780,Z2401,Z3243⟩,⟨⟨(R u71 Z726 71),(R Z4105 u48 48),(R u71 Z726 71),(R u71 Z726 71)⟩,(R u7 Z1967 7),Z2667,Z3432⟩,⟨(R u57 (R u26 Z1223 26) 57),Z2161,Z2836,Z3663⟩⟩,⟨⟨⟨(R u1 Z370 1),Z3909,(R u1 Z370 1),(R u1 Z370 1)⟩,Z1552,Z2309,Z3091⟩,⟨⟨Z596,Z4022,Z596,Z596⟩,Z1827,Z2422,Z3295⟩,⟨⟨(R (R Z921 u17 17) u51 51),Z4123,(R (R Z921 u17 17) u51 51),(R (R Z921 u17 17) u51 51)⟩,Z2005,Z2706,Z3500⟩,⟨(R (R Z1345 u28 28) u59 59),(R Z2195 u59 59),Z2856,Z3721⟩⟩⟩,⟨⟨⟨⟨(R u7 (R u1 Z101 1) 7),Z3816,(R u7 (R u1 Z101 1) 7),(R u7 (R u1 Z101 1) 7)⟩,Z1451,Z2231,Z2906⟩,⟨⟨Z477,Z3959,Z477,Z477⟩,(R (R u32 (R Z1610 u28 28) 32) u64 64),(R Z2353 u48 48),(R u57 Z3124 57)⟩,⟨⟨(R u6 Z653 6),(R Z4046 u84 84),(R u6 Z653 6),(R u6 Z653 6)⟩,Z1892,Z2482,Z3325⟩,⟨⟨(R Z1079 u18 18),(R Z4146 u48 48),(R Z1079 u18 18),(R Z1079 u18 18)⟩,(R u57 Z2072 57),Z2767,Z3568⟩⟩,⟨⟨⟨(R u6 (R Z264 u5 5) 6),Z3854,(R u6 (R Z264 u5 5) 6),(R u6 (R Z264 u5 5) 6)⟩,(R u26 Z1488 26),Z2259,(R (R u121 (R (R Z2945 u89 89) u113 113) 121) u125 125)⟩,⟨⟨(R (R Z522 u67 67) u73 73),Z3988,(R (R Z522 u67 67) u73 73),(R (R Z522 u67 67) u73 73)⟩,Z1730,Z2374,(R Z3208 u125 125)⟩,⟨⟨(R u7 Z695 7),Z4080,(R u7 Z695 7),(R u7 Z695 7)⟩,(R u70 Z1938 70),Z2626,Z3380⟩,⟨(R u32 Z1168 32),(R Z2140 u58 58),Z2808,Z3616⟩⟩,⟨⟨⟨(R u71 Z312 71),Z3879,(R u71 Z312 71),(R u71 Z312 71)⟩,(R u32 Z1537 32),Z2276,(R u121 Z3041 121)⟩,⟨⟨Z564,Z4008,Z564,Z564⟩,(R (R Z1796 u67 67) u97 97),Z2409,Z3247⟩,⟨⟨(R u71 Z732 71),Z4110,(R u71 Z732 71),(R u71 Z732 71)⟩,(R u7 Z1978 7),Z2678,Z3437⟩,⟨(R u57 Z1235 57),Z2166,Z2840,Z3688⟩⟩,⟨⟨⟨(R u1 Z383 1),Z3919,(R u1 Z383 1),(R u1 Z383 1)⟩,Z1572,Z2317,Z3098⟩,⟨⟨Z609,Z4027,Z609,Z609⟩,Z1836,Z2430,Z3302⟩,⟨⟨Z961,Z4128,Z961,Z961⟩,(R Z2033 u48 48),Z2721,Z3508⟩,⟨(R (R Z1370 u83 83) u89 89),Z2201,Z2860,Z3735⟩⟩⟩,⟨⟨⟨⟨Z164,Z3824,Z164,Z164⟩,(R (R Z1475 u85 85) u89 89),Z2238,Z2910⟩,⟨⟨Z486,Z3969,Z486,Z486⟩,(R u1 Z1644 1),Z2359,(R (R Z3179 u58 58) u64 64)⟩,⟨⟨(R u70 Z668 70),Z4066,(R u70 Z668 70),(R u70 Z668 70)⟩,(R (R Z1904 u69 69) u97 97),Z2486,Z3335⟩,⟨⟨(R u7 Z1120 7),(R Z4156 u51 51),(R u7 Z1120 7),(R u7 Z1120 7)⟩,(R u57 Z2080 57),(R u114 Z2780 114),Z3574⟩⟩,⟨⟨⟨(R (R u70 (R (R Z280 u66 66) u69 69) 70) u86 86),Z3861,(R (R u70 (R (R Z280 u66 66) u69 69) 70) u86 86),(R (R u70 (R (R Z280 u66 66) u69 69) 70) u86 86)⟩,(R u32 (R u26 Z1494 26) 32),Z2263,(R u121 (R u114 Z2977 114) 121)⟩,⟨⟨Z532,Z3994,Z532,Z532⟩,(R (R Z1741 u66 66) u97 97),Z2381,Z3225⟩,⟨⟨(R u7 Z703 7),Z4085,(R u7 Z703 7),(R u7 Z703 7)⟩,(R u70 Z1946 70),(R (R Z2643 u83 83) u113 113),Z3386⟩,⟨Z1176,Z2144,Z2815,Z3632⟩⟩,⟨⟨⟨(R u7 (R u6 Z316 6) 7),Z3883,(R u7 (R u6 Z316 6) 7),(R u7 (R u6 Z316 6) 7)⟩,(R u32 Z1541 32),Z2289,(R (R (R (R Z3074 u28 28) u58 58) u59 59) u64 64)⟩,⟨⟨Z574,Z4012,Z574,Z574⟩,Z1802,Z2413,(R Z3258 u125 125)⟩,⟨⟨(R u32 Z751 32),Z4114,(R u32 Z751 32),(R u32 Z751 32)⟩,(R u71 Z1993 71),(R u114 Z2685 114),Z3445⟩,⟨(R (R (R u26 Z1292 26) u28 28) u58 58),Z2170,Z2845,Z3707⟩⟩,⟨⟨⟨Z425,Z3929,Z425,Z425⟩,Z1578,(R Z2326 u125 125),Z3102⟩,⟨⟨(R (R Z627 u69 69) u73 73),Z4031,(R (R Z627 u69 69) u73 73),(R (R Z627 u69 69) u73 73)⟩,Z1847,Z2462,(R Z3313 u96 96)⟩,⟨⟨(R (R Z975 u18 18) u28 28),(R Z4132 u48 48),(R (R Z975 u18 18) u28 28),(R (R Z975 u18 18) u28 28)⟩,Z2042,Z2729,Z3514⟩,⟨Z1411,Z2211,Z2875,Z3746⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R (R (R u1 Z18 1) u5 5) u17 17),Z3756,(R (R (R u1 Z18 1) u5 5) u17 17),(R (R (R u1 Z18 1) u5 5) u17 17)⟩,Z1431,Z2220,(R Z2885 u64 64)⟩,⟨⟨(R u26 Z437 26),Z3940,(R u26 Z437 26),(R u26 Z437 26)⟩,(R Z1584 u96 96),Z2335,(R u57 Z3111 57)⟩,⟨⟨(R u6 Z641 6),(R Z4038 u84 84),(R u6 Z641 6),(R u6 Z641 6)⟩,Z1852,Z2468,Z3318⟩,⟨⟨Z1019,Z4138,Z1019,Z1019⟩,Z2054,(R (R (R Z2752 u85 85) u113 113) u125 125),Z3524⟩⟩,⟨⟨⟨(R u6 Z257 6),Z3829,(R u6 Z257 6),(R u6 Z257 6)⟩,Z1481,Z2252,(R u57 Z2926 57)⟩,⟨⟨Z496,Z3979,Z496,Z496⟩,(R u1 Z1659 1),Z2365,Z3198⟩,⟨⟨(R u70 Z677 70),Z4072,(R u70 Z677 70),(R u70 Z677 70)⟩,(R u6 Z1920 6),(R u114 Z2579 114),Z3352⟩,⟨⟨(R u7 Z1130 7),Z4161,(R u7 Z1130 7),(R u7 Z1130 7)⟩,(R u121 Z2102 121),Z2787,Z3591⟩⟩,⟨⟨⟨(R u7 Z296 7),Z3868,(R u7 Z296 7),(R u7 Z296 7)⟩,Z1517,Z2268,(R u121 Z3028 121)⟩,⟨⟨(R Z551 u28 28),(R Z3999 u48 48),(R Z551 u28 28),(R Z551 u28 28)⟩,(R Z1772 u51 51),Z2396,(R (R Z3234 u59 59) u64 64)⟩,⟨⟨(R u71 Z720 71),Z4102,(R u71 Z720 71),(R u71 Z720 71)⟩,Z1952,Z2664,Z3424⟩,⟨(R (R Z1212 u84 84) u86 86),Z2154,Z2833,Z3656⟩⟩,⟨⟨⟨(R u71 (R u70 Z343 70) 71),Z3900,(R u71 (R u70 Z343 70) 71),(R u71 (R u70 Z343 70) 71)⟩,Z1547,Z2302,Z3085⟩,⟨⟨Z579,Z4018,Z579,Z579⟩,Z1824,Z2419,Z3291⟩,⟨⟨(R Z786 u96 96),Z4120,(R Z786 u96 96),(R Z786 u96 96)⟩,(R u71 Z2002 71),Z2701,Z3471⟩,⟨Z1336,(R Z2191 u59 59),Z2853,Z3716⟩⟩⟩,⟨⟨⟨⟨(R u7 (R u1 Z89 1) 7),Z3803,(R u7 (R u1 Z89 1) 7),(R u7 (R u1 Z89 1) 7)⟩,Z1442,Z2225,Z2893⟩,⟨⟨(R (R (R Z471 u66 66) u73 73) u90 90),Z3951,(R (R (R Z471 u66 66) u73 73) u90 90),(R (R (R Z471 u66 66) u73 73) u90 90)⟩,(R u32 Z1601 32),Z2346,(R u57 Z3118 57)⟩,⟨⟨(R u6 Z648 6),(R Z4043 u84 84),(R u6 Z648 6),(R u6 Z648 6)⟩,(R Z1875 u5 5),Z2473,Z3322⟩,⟨⟨(R u6 Z1067 6),(R Z4143 u48 48),(R u6 Z1067 6),(R u6 Z1067 6)⟩,Z2064,Z2757,Z3563⟩⟩,⟨⟨⟨(R u6 Z261 6),Z3835,(R u6 Z261 6),(R u6 Z261 6)⟩,(R u32 Z1485 32),Z2256,(R u121 Z2930 121)⟩,⟨⟨Z510,Z3985,Z510,Z510⟩,Z1698,Z2369,(R Z3205 u125 125)⟩,⟨⟨(R u7 Z688 7),Z4076,(R u7 Z688 7),(R u7 Z688 7)⟩,(R u6 Z1925 6),(R u114 (R u82 Z2586 82) 114),Z3375⟩,⟨⟨(R (R Z1158 u83 83) u85 85),Z4165,(R (R Z1158 u83 83) u85 85),(R (R Z1158 u83 83) u85 85)⟩,Z2130,(R u114 Z2796 114),Z3613⟩⟩,⟨⟨⟨(R u71 Z302 71),Z3876,(R u71 Z302 71),(R u71 Z302 71)⟩,Z1534,Z2273,(R u121 Z3038 121)⟩,⟨⟨Z556,Z4005,Z556,Z556⟩,Z1789,(R Z2404 u48 48),Z3244⟩,⟨⟨(R u71 Z727 71),(R Z4107 u51 51),(R u71 Z727 71),(R u71 Z727 71)⟩,(R u7 Z1968 7),(R u114 Z2674 114),Z3433⟩,⟨(R u57 (R u26 Z1226 26) 57),Z2163,Z2837,Z3671⟩⟩,⟨⟨⟨(R u1 Z373 1),Z3911,(R u1 Z373 1),(R u1 Z373 1)⟩,Z1553,Z2311,Z3095⟩,⟨⟨Z599,Z4023,Z599,Z599⟩,Z1830,Z2424,Z3296⟩,⟨⟨(R (R Z924 u17 17) u51 51),(R Z4124 u48 48),(R (R Z924 u17 17) u51 51),(R (R Z924 u17 17) u51 51)⟩,Z2011,Z2707,Z3501⟩,⟨(R (R Z1346 u28 28) u59 59),(R Z2196 u59 59),Z2857,Z3722⟩⟩⟩,⟨⟨⟨⟨Z161,Z3817,Z161,Z161⟩,Z1452,Z2232,Z2907⟩,⟨⟨Z478,Z3961,Z478,Z478⟩,(R (R u32 Z1611 32) u64 64),Z2356,Z3158⟩,⟨⟨(R u70 Z661 70),(R Z4047 u84 84),(R u70 Z661 70),(R u70 Z661 70)⟩,(R (R Z1900 u69 69) u97 97),Z2483,Z3328⟩,⟨⟨Z1110,(R Z4153 u51 51),Z1110,Z1110⟩,(R u57 Z2074 57),Z2768,Z3569⟩⟩,⟨⟨⟨(R u70 Z271 70),Z3858,(R u70 Z271 70),(R u70 Z271 70)⟩,Z1490,Z2260,(R u121 Z2973 121)⟩,⟨⟨(R (R Z526 u67 67) u73 73),Z3991,(R (R Z526 u67 67) u73 73),(R (R Z526 u67 67) u73 73)⟩,(R u114 Z1731 114),Z2377,(R Z3209 u125 125)⟩,⟨⟨(R u7 Z697 7),Z4081,(R u7 Z697 7),(R u7 Z697 7)⟩,(R u70 Z1940 70),Z2637,Z3382⟩,⟨Z1170,(R Z2141 u58 58),Z2809,Z3617⟩⟩,⟨⟨⟨(R u71 Z313 71),Z3880,(R u71 Z313 71),(R u71 Z313 71)⟩,(R u32 Z1538 32),Z2278,Z3050⟩,⟨⟨Z565,Z4009,Z565,Z565⟩,(R (R Z1798 u67 67) u97 97),Z2410,Z3254⟩,⟨⟨Z735,Z4111,Z735,Z735⟩,Z1979,Z2679,Z3439⟩,⟨(R u26 Z1275 26),Z2167,Z2841,Z3689⟩⟩,⟨⟨⟨Z391,Z3921,Z391,Z391⟩,Z1573,Z2320,Z3099⟩,⟨⟨Z610,Z4028,Z610,Z610⟩,Z1837,Z2432,Z3304⟩,⟨⟨(R (R Z972 u18 18) u28 28),Z4129,(R (R Z972 u18 18) u28 28),(R (R Z972 u18 18) u28 28)⟩,(R Z2035 u48 48),Z2723,Z3509⟩,⟨(R Z1371 u89 89),Z2202,Z2862,Z3737⟩⟩⟩,⟨⟨⟨⟨(R (R (R Z188 u66 66) u67 67) u84 84),Z3825,(R (R (R Z188 u66 66) u67 67) u84 84),(R (R (R Z188 u66 66) u67 67) u84 84)⟩,(R (R (R Z1476 u85 85) u89 89) u125 125),Z2239,Z2911⟩,⟨⟨Z487,Z3971,Z487,Z487⟩,(R u1 Z1647 1),Z2360,(R (R Z3180 u58 58) u64 64)⟩,⟨⟨(R u70 Z670 70),Z4067,(R u70 Z670 70),(R u70 Z670 70)⟩,Z1905,Z2487,Z3337⟩,⟨⟨(R u7 Z1122 7),(R Z4157 u51 51),(R u7 Z1122 7),(R u7 Z1122 7)⟩,(R u57 Z2081 57),Z2781,Z3575⟩⟩,⟨⟨⟨(R u7 Z285 7),Z3862,(R u7 Z285 7),(R u7 Z285 7)⟩,(R u32 Z1496 32),Z2264,(R u121 Z2978 121)⟩,⟨⟨Z534,Z3995,Z534,Z534⟩,Z1746,Z2382,Z3227⟩,⟨⟨(R u7 Z704 7),Z4086,(R u7 Z704 7),(R u7 Z704 7)⟩,(R u70 Z1947 70),(R (R Z2644 u83 83) u113 113),Z3388⟩,⟨(R u32 Z1178 32),Z2147,Z2820,Z3645⟩⟩,⟨⟨⟨(R u7 (R u6 Z317 6) 7),Z3884,(R u7 (R u6 Z317 6) 7),(R u7 (R u6 Z317 6) 7)⟩,(R u32 Z1543 32),Z2291,(R (R (R (R Z3075 u28 28) u58 58) u59 59) u64 64)⟩,⟨⟨Z575,Z4013,Z575,Z575⟩,Z1806,Z2414,(R Z3259 u125 125)⟩,⟨⟨(R Z761 u48 48),(R Z4115 u48 48),(R Z761 u48 48),(R Z761 u48 48)⟩,(R u71 Z1994 71),(R u114 Z2687 114),Z3446⟩,⟨(R (R (R u26 (R Z1293 u18 18) 26) u28 28) u58 58),Z2177,Z2846,Z3708⟩⟩,⟨⟨⟨(R u26 Z427 26),Z3931,(R u26 Z427 26),(R u26 Z427 26)⟩,Z1579,(R Z2327 u125 125),Z3103⟩,⟨⟨(R (R Z628 u69 69) u73 73),(R Z4033 u84 84),(R (R Z628 u69 69) u73 73),(R (R Z628 u69 69) u73 73)⟩,Z1848,Z2463,(R Z3314 u96 96)⟩,⟨⟨(R Z976 u28 28),(R Z4134 u51 51),(R Z976 u28 28),(R Z976 u28 28)⟩,Z2043,(R (R Z2747 u113 113) u125 125),Z3515⟩,⟨(R (R (R Z1422 u84 84) u90 90) u96 96),Z2214,(R Z2880 u64 64),Z3749⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p2314365 ok2314365)
