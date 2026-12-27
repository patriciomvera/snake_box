import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H3_R1_H3_R1_H2_R1_H3_R1_H2_R1_H1_R1_H1_R1_H1_R1_H3_R1_H3_R1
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
private def s2476860 : Store4 := (node (node (node (node (node (node (lf 155655) (lf 116560447045686) (lf 155655) (lf 155655)) (lf 1417261) (lf 598041) (lf 1153061708313116862)) (node (lf 1695919) (lf 846777897163571364) (lf 15772459235) (lf 3178801)) (node (lf 6107144219) (lf 8523341871) (lf 59930565189709) (lf 3187075)) (node (lf 29139809902627) (lf 1053962173398221003) (lf 1657386792527724592) (lf 16912449543))) (node (node (node (lf 873787397950718084) (lf 119860995244116) (lf 873787397950718084) (lf 873787397950718084)) (lf 15906349229) (lf 6241869909) (lf 3219847)) (node (lf 5570256915) (lf 855785096552530086) (lf 128108474425541) (lf 3547567)) (node (lf 10537361557) (lf 855787295642878112) (lf 130307900350669) (lf 1105925)) (node (lf 8412490009117514285188) (lf 7449731147) (lf 1851570) (lf 14630469649))) (node (node (node (lf 40134926082057) (lf 138553766936676) (lf 40134926082057) (lf 40134926082057)) (lf 1450033) (lf 139103053766813) (lf 3211535)) (node (lf 117108257235091) (lf 12416622745) (lf 130857454813350) (lf 3490145)) (node (lf 10805829783) (lf 55530505150531) (lf 9298240007367613317292) (lf 14228168788)) (node (lf 1384489) (lf 114912791199888) (lf 8523833451) (lf 100065759117336))) (node (node (lf 918828892453732484) (lf 450611) (lf 140202699612367) (lf 3227941)) (node (lf 100615985488019) (lf 4094074909) (lf 61030211084363) (lf 3441009)) (node (lf 1335331) (lf 12101424440460528091144) (lf 16175194287) (lf 10200743943)) (node (lf 8560118009301034123428) (lf 14765695172) (lf 140754468831420) (lf 128654135607336)))) (node (node (node (node (lf 548883) (lf 131953610063926) (lf 548883) (lf 548883)) (lf 3288703013) (lf 1794139) (lf 17249067261)) (node (lf 270353) (lf 846777897163456660) (lf 1859779) (lf 3391797)) (node (lf 87421711769747) (lf 12819292335) (lf 68727060930661) (lf 3416479)) (node (lf 55528894308389) (lf 14027432139) (lf 9445818464107210014928) (lf 10200743953))) (node (node (node (lf 565253) (lf 136353669906516) (lf 565253) (lf 565253)) (lf 4228243499) (lf 68725718605901) (lf 3416479)) (node (lf 12013723795) (lf 855784546461073558) (lf 130307497435301) (lf 3457359)) (node (lf 12684894365) (lf 1153025970560958624) (lf 139104396091621) (lf 1187973)) (node (lf 1368103) (lf 14027448519) (lf 2039929) (lf 15704342545))) (node (node (node (lf 237585) (lf 138554169589866) (lf 237585) (lf 237585)) (lf 11215841098488869093392) (lf 1135028616763637916) (lf 3227925)) (node (lf 117108525703317) (lf 136901614280857) (lf 16175145189) (lf 3391845)) (node (lf 12819095707) (lf 125908377182403) (lf 69826572574799) (lf 15301910628)) (node (lf 10920688686960707141640) (lf 6107586627) (lf 1007723) (lf 125354526933016))) (node (node (lf 253959) (lf 12148170899) (lf 778333) (lf 3309863)) (node (lf 1253401) (lf 68723570810925) (lf 109412288176133265261609002) (lf 3359091)) (node (lf 2886000675) (lf 58829174300739) (lf 16040943823) (lf 12080701492)) (node (lf 8560118009301034107016) (lf 14966907031) (lf 2089087) (lf 139649252048936)))) (node (node (node (node (lf 1335429) (lf 14227767368) (lf 1335429) (lf 1335429)) (lf 11879686315) (lf 104576584825608357357895706) (lf 141304224751857)) (node (lf 1319057) (lf 11437512780695877238806) (lf 1876069) (lf 3359031)) (node (lf 1286173) (lf 17114325151) (lf 68726792429645) (lf 3539325)) (node (lf 125905424130211) (lf 14027432133) (lf 9445818463007429755056) (lf 12080021521))) (node (node (node (lf 1613957) (lf 128657491050586) (lf 1613957) (lf 1613957)) (lf 11879702695) (lf 8389369885) (lf 3383707)) (node (lf 29138736029715) (lf 136901614297269) (lf 1062975421309026468) (lf 3342675)) (node (lf 14832607389) (lf 13356277955) (lf 139104396091565) (lf 11275378728)) (node (lf 10846928735012479320070) (lf 16040714443) (lf 140754200363192) (lf 16643981329))) (node (node (node (lf 9887797121271134814212) (lf 139654083887216) (lf 9887797121271134814212) (lf 9887797121271134814212)) (lf 11879686313) (lf 6376087583) (lf 3277079)) (node (lf 7822122132367603810436) (lf 136901614182553) (lf 16175145129) (lf 3391851)) (node (lf 14966841503) (lf 1026937276495052932) (lf 13503521126143666798638) (lf 16107217008)) (node (lf 97318121824421) (lf 6241820755) (lf 1711436586065690716) (lf 138548666662936))) (node (node (lf 1302673) (lf 1482805) (lf 1859683) (lf 3457321)) (node (lf 6789122479188201341064) (lf 16980091061) (lf 1071986469458690218) (lf 3539315)) (node (lf 11476967587) (lf 120410416455883) (lf 17114718415) (lf 1105992)) (node (lf 7181000739) (lf 14899789974) (lf 14093884496544902398014) (lf 119858847760436)))) (node (node (node (node (lf 1597575) (lf 16107044936) (lf 1597575) (lf 1597575)) (lf 11879686309) (lf 999920078253801626) (lf 1157564759124410608)) (node (lf 1812111379) (lf 101717107859607) (lf 1603340847750594596) (lf 3359035)) (node (lf 6241361947) (lf 12819341497) (lf 139104396091627) (lf 3441023)) (node (lf 125905692598437) (lf 15906480325) (lf 811091) (lf 589841))) (node (node (node (lf 1122439) (lf 139652607492186) (lf 1122439) (lf 1122439)) (lf 16040452267) (lf 121510733455565) (lf 3260685)) (node (lf 46732801187861) (lf 101717107875993) (lf 16040927399) (lf 3359067)) (node (lf 6375596059) (lf 15235342531) (lf 9298240007368016167084) (lf 12214902838)) (node (lf 11745419427) (lf 7583965263) (lf 8523849851) (lf 17046683665))) (node (node (lf 1417349) (lf 8855234388183685070992) (lf 69825364451359) (lf 3277083)) (node (lf 10256524826167014998022) (lf 11585104750432842235930) (lf 136904835899561) (lf 3285391)) (node (lf 10805829789) (lf 13893165251) (lf 132507192090831) (lf 16912523388)) (node (lf 97318121808009) (lf 6241820741) (lf 141304224653501) (lf 11274879016))) (node (node (lf 1433735) (lf 11363464594523139899412) (lf 7181459523) (lf 3244331)) (node (lf 828750302635278472) (lf 139100905971869) (lf 1941613) (lf 3424633)) (node (lf 12013854883) (lf 129207314800843) (lf 1657386792662171728) (lf 15704342535)) (node (lf 129204361715875) (lf 696345) (lf 140203773386943) (lf 136351522422836))))) (node (node (node (node (node (lf 286727) (lf 119858981978166) (lf 286727) (lf 286727)) (lf 3020251173) (lf 991257) (lf 140203706269886)) (node (lf 927837191354318982) (lf 846777897163571348) (lf 15369789635) (lf 3211569)) (node (lf 6107160603) (lf 8523341855) (lf 59930565189677) (lf 3219847)) (node (lf 55528088969251) (lf 5436448843) (lf 141303419347177) (lf 16912539772))) (node (node (node (lf 1089541) (lf 125358553464916) (lf 1089541) (lf 1089541)) (lf 8707709976289488486564) (lf 6241869901) (lf 3227907)) (node (lf 10134659219) (lf 855785096552530070) (lf 130307497681093) (lf 3424585)) (node (lf 12684861595) (lf 1153025970829459632) (lf 130307900350637) (lf 1089543)) (node (lf 8412526037914533249156) (lf 7449862223) (lf 8523817079) (lf 14630920282))) (node (node (node (lf 6198790635083801870468) (lf 139653278580836) (lf 6198790635083801870468) (lf 6198790635083801870468)) (lf 26941189365801) (lf 139103053717709) (lf 3244303)) (node (lf 117108525670547) (lf 16711622837) (lf 127558517047462) (lf 3514795)) (node (lf 12819112095) (lf 55530505183301) (lf 1957999) (lf 14630469637)) (node (lf 26940786663461) (lf 6107603027) (lf 8523833435) (lf 10201137176))) (node (node (lf 253969) (lf 3691405347) (lf 17114587343) (lf 3309861)) (node (lf 12282159251) (lf 8389107765) (lf 59930565173323) (lf 3457393)) (node (lf 2617548835) (lf 1663051) (lf 140203907735759) (lf 11274616839)) (node (lf 8560081976655523119240) (lf 14765695124) (lf 140754468700348) (lf 131952670539816)))) (node (node (node (node (lf 548899) (lf 136351656640566) (lf 548899) (lf 548899)) (lf 7315267629) (lf 51133398278171) (lf 141304358969585)) (node (lf 401425) (lf 1499191) (lf 1859747) (lf 3424565)) (node (lf 120407194837147) (lf 12819292319) (lf 62129722662989) (lf 3441021)) (node (lf 55528894341157) (lf 13758980293) (lf 9445818464107210014896) (lf 10201735192))) (node (node (node (lf 1122437) (lf 138552693194836) (lf 1122437) (lf 1122437)) (lf 7449468971) (lf 68725718605853) (lf 3449251)) (node (lf 12013756563) (lf 12416639157) (lf 1062977070778040516) (lf 3162451)) (node (lf 14832378013) (lf 1153024871049330848) (lf 132507057823949) (lf 10200743941)) (node (lf 30239321546787) (lf 16040730831) (lf 25233924214) (lf 15704662122))) (node (node (node (lf 368657) (lf 139653681234026) (lf 368657) (lf 368657)) (lf 11216124826914795126800) (lf 1135028616360984732) (lf 3277077)) (node (lf 117110136316053) (lf 12416524441) (lf 16712016101) (lf 3424613)) (node (lf 14966579355) (lf 125908377247941) (lf 69826572574767) (lf 15704342533)) (node (lf 1333088032240467976) (lf 6107586579) (lf 1007707) (lf 128653061865496))) (node (node (lf 385055) (lf 12282388643) (lf 6376104017) (lf 3326247)) (node (lf 88520954929301) (lf 68723570810909) (lf 131407546245323) (lf 3391859)) (node (lf 6644097059) (lf 58829979639883) (lf 16040943791) (lf 12214255623)) (node (lf 1400875) (lf 1818822) (lf 69826438225983) (lf 100067638165556)))) (node (node (node (node (lf 1597573) (lf 14630469704) (lf 1597573) (lf 1597573)) (lf 11611234469) (lf 122610379350219) (lf 17249050873)) (node (lf 1450129) (lf 93696104730988573316399126) (lf 59930162520101) (lf 3408183)) (node (lf 2214830107) (lf 140200551833775) (lf 68726792429613) (lf 3359103)) (node (lf 125905692565667) (lf 14832771277) (lf 974947) (lf 12080783412))) (node (node (node (lf 73735) (lf 131956025983066) (lf 73735) (lf 73735)) (lf 16040468655) (lf 68725718556749) (lf 3178765)) (node (lf 46732801122323) (lf 12416639145) (lf 1062977070777794724) (lf 3424597)) (node (lf 8117414157133615939732) (lf 13624713411) (lf 139104127590605) (lf 12080021509)) (node (lf 11342766243) (lf 14966972615) (lf 17181909176) (lf 16644186232))) (node (node (node (lf 1286289) (lf 138555109113976) (lf 1286289) (lf 1286289)) (lf 132503030833321) (lf 8523604047) (lf 3162395)) (node (lf 1237015) (lf 4228358171) (lf 16712016041) (lf 3457387)) (node (lf 8191210140627843104918) (lf 8412670172895966150788) (lf 13503584176538449985582) (lf 16643981317)) (node (lf 101716168335525) (lf 5704933397) (lf 1711436586065690684) (lf 139648178307096))) (node (node (lf 1433745) (lf 1387141674136125476) (lf 7181475939) (lf 3522857)) (node (lf 720660063086346376) (lf 16980091053) (lf 1071986469458493610) (lf 3252619)) (node (lf 12013838499) (lf 120410282221763) (lf 17114718383) (lf 14227767303)) (node (lf 10994736874783114616866) (lf 14899789974) (lf 141304358887647) (lf 125356405981236)))) (node (node (node (node (lf 1335443) (lf 16643981384) (lf 1335443) (lf 1335443)) (lf 15906250925) (lf 120960977551514) (lf 3162371)) (node (lf 5570207763) (lf 105015642841239) (lf 1603336999258325028) (lf 3391803)) (node (lf 2214830101) (lf 17248542909) (lf 132507057873101) (lf 3473791)) (node (lf 125906229469349) (lf 15906611405) (lf 811059) (lf 1187912))) (node (node (node (lf 1237127) (lf 128658162139236) (lf 1237127) (lf 1237127)) (lf 12819226791) (lf 139103053766869) (lf 3293453)) (node (lf 83418980732527781374738436) (lf 136901614297257) (lf 15637995687) (lf 3391835)) (node (lf 6375596055) (lf 1017924579749298371) (lf 8855504637150434525356) (lf 589829)) (node (lf 12282290339) (lf 7583965261) (lf 8389615723) (lf 17046839422))) (node (node (lf 1417373) (lf 1466419) (lf 14967070927) (lf 3211553)) (node (lf 10268893331) (lf 11585104751532353863706) (lf 136905372803241) (lf 3309935)) (node (lf 10805829785) (lf 13893165251) (lf 132507192090799) (lf 17046741118)) (node (lf 128104984289445) (lf 5704818709) (lf 141304224522429) (lf 116559507521576))) (node (node (lf 1695879) (lf 1387141674136010772) (lf 7181459491) (lf 3260715)) (node (lf 828750302635262088) (lf 1135011022027194524) (lf 62129722712165) (lf 3449251)) (node (lf 12013887651) (lf 129207314768067) (lf 1657386792662171696) (lf 16107044871)) (node (lf 95669055742114) (lf 8120868937) (lf 140754603065566) (lf 138550545711156))))) (node (node (node (node (node (lf 548871) (lf 125356540198966) (lf 548871) (lf 548871)) (lf 4094009387) (lf 8120770585) (lf 141304359002361)) (node (lf 1187857) (lf 828761849185206420) (lf 15369789603) (lf 3309873)) (node (lf 6107127827) (lf 69823216672815) (lf 68726792478797) (lf 3375485)) (node (lf 55528894275619) (lf 6241755205) (lf 132507057856689) (lf 17046683655))) (node (node (node (lf 172037) (lf 128657088397396) (lf 172037) (lf 172037)) (lf 3288719399) (lf 8389369947) (lf 3293443)) (node (lf 10403094675) (lf 828762948696850582) (lf 130307766132933) (lf 3162443)) (node (lf 14832345243) (lf 1153025970829459616) (lf 139104127639757) (lf 1187845)) (node (lf 8412526040113556504708) (lf 100949364644900102929465414) (lf 8121147447) (lf 15301640209))) (node (node (node (lf 684626317392527492) (lf 131957099724906) (lf 684626317392527492) (lf 684626317392527492)) (lf 62125695688745) (lf 139103053717661) (lf 3260687)) (node (lf 117110136283283) (lf 101716973658265) (lf 130857454583974) (lf 3342691)) (node (lf 14966595743) (lf 55531042054213) (lf 69826572574827) (lf 14630821978)) (node (lf 22542605918217) (lf 5704933443) (lf 1040507) (lf 116558433779736))) (node (node (lf 385041) (lf 12282405043) (lf 17114587295) (lf 3211559)) (node (lf 12282224791) (lf 8389107757) (lf 61030076801067) (lf 3482023)) (node (lf 2885984291) (lf 58829040083011) (lf 140203907735727) (lf 11275395112)) (node (lf 8560118005452542083208) (lf 14295793812) (lf 139104060407996) (lf 136350717116456)))) (node (node (node (node (lf 9518817198302440767492) (lf 138550679928886) (lf 9518817198302440767492) (lf 9518817198302440767492)) (lf 7315234853) (lf 104576584825608357357961290) (lf 17249067257)) (node (lf 663569) (lf 11437512784544503578662) (lf 15772442819) (lf 3473717)) (node (lf 86871888846994) (lf 17114325175) (lf 68727060930637) (lf 3473789)) (node (lf 88255274378863047984037892) (lf 14832738507) (lf 8892402629997261095088) (lf 11274616849))) (node (node (node (lf 1220741) (lf 139652204838996) (lf 1220741) (lf 1220741)) (lf 7449468967) (lf 8389369941) (lf 3482023)) (node (lf 801725406134829203) (lf 101717107974313) (lf 1062977070778040484) (lf 3227987)) (node (lf 12684861589) (lf 5570601027) (lf 132507057823917) (lf 10201636888)) (node (lf 30239724216359) (lf 13893198023) (lf 141303956185273) (lf 16107044881))) (node (node (node (lf 630801) (lf 136355548954736) (lf 630801) (lf 630801)) (lf 11879702701) (lf 1826911) (lf 3211543)) (node (lf 117110136348821) (lf 16711622825) (lf 15638241449) (lf 3457381)) (node (lf 12819095703) (lf 954875284410613892) (lf 69826438324303) (lf 15704563818)) (node (lf 1333091880732508168) (lf 12470404363979179180050) (lf 2072701) (lf 131951596797976))) (node (node (lf 647199) (lf 12282388627) (lf 778321) (lf 3408169)) (node (lf 101715094462613) (lf 12685058221) (lf 131407411962059) (lf 3424627)) (node (lf 6644129827) (lf 58829979607107) (lf 140203773485263) (lf 12214919222)) (node (lf 7181017131) (lf 1818774) (lf 14093884496544902529118) (lf 12080185396)))) (node (node (node (node (lf 1204359) (lf 15301640264) (lf 1204359) (lf 1204359)) (lf 12684992683) (lf 122060556427466) (lf 17249050865)) (node (lf 1712273) (lf 101717107957927) (lf 55531981545509) (lf 3424567)) (node (lf 1946378261) (lf 140200551833759) (lf 110016382146554406048989228) (lf 3383707)) (node (lf 125906229436579) (lf 15906513101) (lf 974931) (lf 12214255633))) (node (node (node (lf 188423) (lf 136354072559706) (lf 188423) (lf 188423)) (lf 11745452199) (lf 68725718556701) (lf 3195149)) (node (lf 29139004497941) (lf 12416639129) (lf 15638225095) (lf 3178841)) (node (lf 2080595991) (lf 15235326147) (lf 139104127590573) (lf 12080685108)) (node (lf 11745435815) (lf 16040714439) (lf 16712007864) (lf 16912449553))) (node (node (node (lf 1417361) (lf 139654620758136) (lf 1417361) (lf 1417361)) (lf 16174686381) (lf 8523603999) (lf 3195163)) (node (lf 30238247673875) (lf 11585104751533025017898) (lf 136905372803301) (lf 3309933)) (node (lf 1318945) (lf 1026937276964839556) (lf 16175194347) (lf 16644087928)) (node (lf 128104447402149) (lf 51132995625029) (lf 1711436586065559612) (lf 98967321215016))) (node (node (lf 1695889) (lf 1387141674136125460) (lf 6778806339) (lf 3162411)) (node (lf 828750302635278484) (lf 16980091037) (lf 1062978719843958954) (lf 3375481)) (node (lf 15235063971) (lf 129207314784459) (lf 9372026984762365821102) (lf 14630469639)) (node (lf 129204361732267) (lf 696393) (lf 141304358887615) (lf 128654940913716)))) (node (node (node (node (lf 1597587) (lf 16912449608) (lf 1597587) (lf 1597587)) (lf 12684992677) (lf 122060489179290) (lf 3187075)) (node (lf 1812127763) (lf 100617327796375) (lf 13134568224772871192612) (lf 3440955)) (node (lf 6241361941) (lf 17248542897) (lf 132507057873069) (lf 3506559)) (node (lf 125906229502117) (lf 5436465227) (lf 13651140118577370775602) (lf 14227767313))) (node (node (node (lf 1368199) (lf 131956697071716) (lf 1368199) (lf 1368199)) (lf 16040452263) (lf 121510733455517) (lf 3326221)) (node (lf 86321931657363) (lf 136901614297241) (lf 16040648871) (lf 3342685)) (node (lf 6375858207) (lf 1613893) (lf 9298240007368015970476) (lf 1089608)) (node (lf 12282355879) (lf 7583965257) (lf 8389615707) (lf 92369177608216))) (node (node (lf 1679517) (lf 3691421747) (lf 17114587355) (lf 3277089)) (node (lf 10671562903) (lf 1548349) (lf 1117024664621449384) (lf 3375473)) (node (lf 10805813401) (lf 1630403) (lf 17114734831) (lf 1187847)) (node (lf 128105521225897) (lf 12544200348022960848916) (lf 139104127525053) (lf 119858042454056))) (node (node (lf 1433759) (lf 103915996995749) (lf 13060772240729089523746) (lf 3309867)) (node (lf 1269787) (lf 1564735) (lf 68727060930667) (lf 3473785)) (node (lf 8338730055520019054755) (lf 981897982156300482) (lf 13577312605488510795824) (lf 16643981319)) (node (lf 128654538801323) (lf 8120868889) (lf 140754603065534) (lf 139650057355316))))) (node (node (node (node (node (lf 286739) (lf 128655075131446) (lf 286739) (lf 286739)) (lf 7315234859) (lf 1549304248150851608) (lf 141304359002353)) (node (lf 139273) (lf 846776247694688404) (lf 1925347) (lf 3375413)) (node (lf 10404368998033204142098) (lf 69823216672799) (lf 68726792478765) (lf 3391869)) (node (lf 29140078370853) (lf 7315628109) (lf 141303419314353) (lf 17046757502))) (node (node (node (lf 303109) (lf 131955623329876) (lf 303109) (lf 303109)) (lf 7449485359) (lf 68725718605909) (lf 3326211)) (node (lf 10403111059) (lf 855785096552431766) (lf 128108474179749) (lf 3342667)) (node (lf 10805813397) (lf 1153025970829394080) (lf 139104127639725) (lf 1089553)) (node (lf 8412526040113757855876) (lf 14027448523) (lf 8523800631) (lf 15302008932))) (node (node (node (lf 756683911430455428) (lf 136355146301546) (lf 756683911430455428) (lf 756683911430455428)) (lf 62125695672361) (lf 995415378645057692) (lf 3293455)) (node (lf 99516339658901) (lf 136901614280873) (lf 130857051930790) (lf 3375461)) (node (lf 10671579287) (lf 117111747289283) (lf 62129856929839) (lf 15301640197)) (node (lf 1333091880732508196) (lf 5704933395) (lf 8255266907) (lf 119856968712216))) (node (node (lf 647185) (lf 12148170915) (lf 1144036915530023070) (lf 3227943)) (node (lf 6715326495144419672198) (lf 8389107741) (lf 109412288176133265261609034) (lf 3539313)) (node (lf 6644080675) (lf 58829979623499) (lf 17114718443) (lf 12080021511)) (node (lf 8560118009301034123400) (lf 120960574849172) (lf 1153060608667254972) (lf 138549740404776)))) (node (node (node (node (lf 1204357) (lf 139650191573046) (lf 1204357) (lf 1204357)) (lf 90673421238059478307651620) (lf 104576584825608357357961242) (lf 17249067249)) (node (lf 1187977) (lf 11437512784544503578646) (lf 15772442787) (lf 3522869)) (node (lf 119857371898002) (lf 17114325167) (lf 68727060930605) (lf 3506557)) (node (lf 99517145063587) (lf 15906480331) (lf 9445818464106941382832) (lf 11275477032))) (node (node (node (lf 1351813) (lf 125358956118106) (lf 1351813) (lf 1351813)) (lf 7449600047) (lf 8389369933) (lf 3547567)) (node (lf 1220629) (lf 101717107974297) (lf 1044961022799544484) (lf 3277139)) (node (lf 14832345237) (lf 6644392003) (lf 139104396091597) (lf 11274616837)) (node (lf 10846892702916925472774) (lf 14966972619) (lf 17181909224) (lf 16107315312))) (node (node (node (lf 368669) (lf 138554572243056) (lf 368669) (lf 368669)) (lf 11879702697) (lf 8523604059) (lf 3227927)) (node (lf 6641530511650192507012) (lf 16711622809) (lf 16712081641) (lf 3539301)) (node (lf 14966579351) (lf 1026932878448541828) (lf 69826438324271) (lf 16107044869)) (node (lf 1333091880732491784) (lf 1744981) (lf 68726792364093) (lf 136349643374616))) (node (node (lf 9961593105864873607174) (lf 819754100241744018) (lf 1585318752055590944) (lf 3424553)) (node (lf 88520954912905) (lf 12685058205) (lf 1071986469458690250) (lf 3473779)) (node (lf 11208532131) (lf 12175328513094859710530) (lf 140203773485231) (lf 589831)) (node (lf 7181033515) (lf 1622166) (lf 14093884496544902529086) (lf 116560312827956)))) (node (node (node (node (lf 1335431) (lf 15704342600) (lf 1335431) (lf 1335431)) (lf 15906218155) (lf 122060556427418) (lf 17249018097)) (node (lf 1543675923) (lf 101717107957911) (lf 1603340847750594628) (lf 3522871)) (node (lf 4093878299) (lf 1144019320927797406) (lf 132507057873125) (lf 3408255)) (node (lf 99517413531813) (lf 14832738501) (lf 974899) (lf 12215001142))) (node (node (node (lf 319495) (lf 138553095848026) (lf 319495) (lf 319495)) (lf 12819226795) (lf 105181121517887267174711324) (lf 3244301)) (node (lf 46732801155093) (lf 16711622839) (lf 16040927431) (lf 3277145)) (node (lf 4228112411) (lf 13624729795) (lf 9298240007368016167116) (lf 12214255621)) (node (lf 12282306727) (lf 16040845519) (lf 140754200363192) (lf 16912621692))) (node (node (node (lf 1679505) (lf 139654889193596) (lf 1679505) (lf 1679505)) (lf 16174686377) (lf 69825364451407) (lf 3244315)) (node (lf 30238650343447) (lf 11585104751533025017882) (lf 132506789388457) (lf 3162479)) (node (lf 10625473221738958618640) (lf 1630279) (lf 140203907735787) (lf 16912449541)) (node (lf 128104984289447) (lf 51132995624981) (lf 141304224653533) (lf 100066832859176))) (node (node (lf 1302663) (lf 1387137825643986964) (lf 6778806307) (lf 3195179)) (node (lf 828746454143238280) (lf 139100905971885) (lf 1071985919098699946) (lf 3408249)) (node (lf 11476983971) (lf 129206509461699) (lf 1974385) (lf 15301640199)) (node (lf 129204227498147) (lf 991317) (lf 141304358756543) (lf 131953475846196)))) (node (node (node (node (lf 1597603) (lf 17046683720) (lf 1597603) (lf 1597603)) (lf 15906218149) (lf 1810525) (lf 3195139)) (node (lf 5570224147) (lf 105015642742935) (lf 1603340847750348836) (lf 3350935)) (node (lf 10805813403) (lf 17248542881) (lf 139104127639781) (lf 3539327)) (node (lf 6641602578041397330052) (lf 6376005711) (lf 1859763) (lf 14228267092))) (node (node (node (lf 1630343) (lf 136354743648356) (lf 1630343) (lf 1630343)) (lf 16040583343) (lf 139103053766861) (lf 3162383)) (node (lf 99516071190675) (lf 12416622761) (lf 130857454813382) (lf 3318163)) (node (lf 10805829787) (lf 55530236715075) (lf 9298226494919463764140) (lf 14227767301)) (node (lf 6715398561535624495238) (lf 132505178595533) (lf 1024123) (lf 98966247473176))) (node (node (lf 1679533) (lf 434227) (lf 14967070879) (lf 3293473)) (node (lf 12282175639) (lf 4094074925) (lf 1925227) (lf 3408241)) (node (lf 725166411895472272) (lf 1695943) (lf 16175194319) (lf 1187975)) (node (lf 6789194545579406164104) (lf 121510330671253) (lf 140754468831452) (lf 125355600674856))) (node (node (lf 1695903) (lf 99517816152213) (lf 1876195) (lf 3522861)) (node (lf 50029859676187) (lf 8523341879) (lf 68726792478821) (lf 3506553)) (node (lf 1351717) (lf 1053955576194228418) (lf 1657386792661942320) (lf 16644104312)) (node (lf 128654538793122) (lf 991305) (lf 140754602934462) (lf 12214403126))))))
set_option maxRecDepth 524288 in
private def p2476860 : Prog := (q (q (q (q (ReplayFast.packedGroup 6 0x15144cf895a83a7132c0e946e38e3615fc308c6e50dc5074e308805500a61ca43af80570b6a16bc2eb844708fe130425685a103a605e442e819e934711fc255461180e60154029807500ae184423f89730f6626944d384cb095612b44d1844706920df40fd84f4934f01cc03a85750c0a226a4d2c5d71135268e03a8057003e05c41be84f48c2314a404a8093099216443088974934311fc0cd84cd095d267627d89509133024c04882c31131266e26684aa8c87190c03746c3899212aa360c6c30d81265e038875f01960314073498f8b76262627e85d0930f024404782c9132d25ae2df85d492cf1e2c06582c101f524de2df89368e27259c389899b0b661eca389c967131a1e5c4c7898713121edc3dd844d083e1c4c4b587b28e271e5c2d7899d0b7218c44d082c30f2518c638986310e0a174428484cf0f5d03b6038875f01da028c07349a184ba16e404980910be20bf419382cd05ba1e3c2ea81890e221a3c1394967931a261c4c4898f089a107c4cd89670f65267e2bc89918e261c5436e49678f2e1eec3db85b90c2e259c1618793132224143cb49678f761edc2dc85b5133e17444b38704933f1ebc284899d89961e9a4cdc987131a1e5c4c789890f6e1eec226896b8b5616e44b5499985fa0b741904997819603ea4cac9070bd9264e1ae83ee931b26344ba49918e2618c43828936931f261c3dd85a30b4e1ecc3cb898d8f3626144c5c091011e037c15e80f8931325b403a80710876119a4c3c05300ae1174224898712e9221644285a0930f18142d9879b059e2616200878a930702bc4bb49818bc213e424f497f88021e6a4bec5430bf925ee062828692f311fc2d04977867a0f924bac7b312e70ffc3cd497187ee1eca2c7c09501261844267858e92df1844474495b8b82256a4b6c9690f3d25ae4b386f492d30fd43cd49678c621c4c48249658df61a524b1c5a30b55258606f82b501f1257e06f80f892bb015c029844a910b1d7c39484891109256e2a285ec92b310ec20a48ff88e613ec2a288ff0931255e15b879692ab06ec26349538e2618c4363849892a311cc24c494f86fe1072432c8650d9525361de857892970ef42c049498126023c0db81de86870d0c24b49478b7613fc2e9494586ba0cea4a1c26704d200824a0c473127f13ec24b461f8e06187a49ec261052121ee43d806e927702d413a493589f624d249cc44d082d18ce3198050926f0b8c2ea4927836e249a49ac345092d21ae43586348c3b0b8c2e9461b8c3a186a433c0b704e91b6e24b88670d95154603785510c8e1afc36d41f183da07c4207840d020204141b6836710e924ce45a84989263062413b46a58e021a92497c33307160d4a467c615125e22ec29788ce925f178c2f0844511e924b605480e692570acc0f3c1b703cd22ee17a88ba872b0e541c884aa925315840dc84c0924f0acc150491386be244a492c3970699248e1cb8352923b246429985351239248623f84ae923f2464298852f123b21f4030891b85ea178a48cc5df0bc20bcc43e4917889e20d243ec44110f9245617882828df304ac1cd86f88d1309440f446298c521a22489c55f097d24462f6890f8e2618c437a85aa921b06a426346298c521bdc2d5490b859e16ca484c2c90b65241e4588704917f0afc45f490585fe17c2481c2bf04ae0c82480c2e305ad23fe47b85ec91fb099c47dc48b0b4123e629580608ce70bc42f1462f8c5e19ca337c6fb0cdd23de45886c6858f134c16348f58a5e1be2479c8650d1523c6364866c91df118c476c5710bf522e60db88b891d708ec04148e9899e16ba473c7090d11237e46f868691cb0b0c2d946c98e121b2237cc53100c118ae31586f88ca71c04329473b88021cea471c5f1074617ba470c06f020e190432ac7030ca9237e31887130be1237612b83288ce30d2c030462d8c5a19c246dc59d0d0e1c5437448d988b60de420e48d78a6a018246ac60d11a7134c16685b08c9b1954381864c91a30acc15348cf8886177a383c7090e0d233623f84cb097d232e45886869193132c2da48c7858616c2462c26505560a8a461c26105191c8639086709183117c1f948bf84ae0caa45ec54309811a3e317868e91770bcc03048b984ca0ab415248b78c2616ca163c2c70b6922d6366868c91671bd4458c7150e2522be37c86fb0dc122b622e83f2915710942ea47218dca1bf2011c721004609b413580208ccf1bcc33348a9856e16c2453c2d50d3318c434c48a58c12177a451c25f1143009c0128276913f184c44ec2b70b65226e26585ae91330bc4195489785e2178233dc6d90cf5225612f82e304e5224e286850f00a12246176806091070e34441488f895e12b41cc852d00c1223625784ad07320d32443c3b5110d222e2aa84f69113168c2f74887847e020a442c48b0041220e1c785de8ac7158c30385fa90db21b40064881815e09da366c62d0d9921fe24385a090fb10fc030487b8c8221e602886218c4218d230dc61b001921de246837b09e921d600680510c361c0431946918e2a1a42439c5270a4a0182438c37908c3118420a486f8b4e0bfc2f7486d80de187c381864090d71884434c64100dd219e2e888658c561c2a431c335066613ba430c0df07dd217e0db84c290bb0654134827f00420d241f2485b81960f9242cc02d014a0484086807100c1) (ReplayFast.packedGroup 6 0x24124fcc7d30802207a4fbc3b708ce053c25b83ee93eb123c4f9c2670b4127c624685a093db27b44f7c3ff08061f0a4f6c7cf0802206a4f5c489097d27a6141828904ce0682015c08f0055272627e8509107524b6240834906f60f9c27782170836148442c476d8eca1db42848425105d1e1e00f817b06fa13da3b4c5bf0ed11afe24084ef075e1afa3b4c7690ba11e0e01883490e051dfe1f2812f07c11c4e13485a08dd71c4c21c86ea8ee3038c151476d8eca1da62e982e3084a1fc2108c2590436084427846f186660d1c37847658b7e24dc2e885090fe51c5626e84c08e130b8c2df85090dda23cc2e9470384de00ec01e82a68e03106c37886fb80ba0432379c03f007a131a378c4ef042e150235fc4810d7e13c425886c582e21b12377c48109e212b40bd86c48ddb062444a46eb882610f410b80608dd30a14141821d03411b961a783e08db31ffc135826d0d3d085e277821709ed1b16109819e8d7f218c240834b06fa13ba010c73900411aee3ac86c48d731d5435f46b18eb61aea34fc73d0d71020e39a86b080731cc434f402b805600e2021c02b008501160158044803300640414017802e020a00ac015010500863b680208d8b1e0c01046bf8efe008235dc78700411ae63b880208d631da4010469f8eca008203cc079004101de03b8020807f00fc010403d807a008203dc07b004100ee01d802080a31a7c028400d8d3e0032335c69f0cd501be35f806e8c4b1afc312465f8d7e197a31cc6d90c71189e36c86268c7b1bcc31e46238de6188a330c6f30cc1193e379864e8c931bcc32446778e0619da323c7010c8d19d638086748d571bec35546af8e121baa356c7090d751a6e384869a8d531c5435446a18e2a1ae2107c6a1041d0e9637283a48b3b1bc42ce46ab8dda1672354c6e90b3919fe377859c88fb1b1423e43cd8d5e0f32323c6ab0799191635883cc8c7b1ab41e643a58d520e92107c67f041d01be323806e8c73191403740518c7a014231bc63700a1189e31c8050801b189c00646258c4a0032311c623001907c62e481f091ff170447f46318a1218c237cc0910df1247e30a891e925309ac4e44925891624a206cc03501b1092e045824a9117121c44541578112055a05dc025017521be2e2886e8493022c124418d804e06320d7c037035d06c601b81b0924716e444443c1806224921a8c0311245033e01d892c808f00c41a840398072011a04ac095078100b601680ce81a300b4068425981260962021c0390085011601c804482bf02440af4887807e221a073c03b01cd06fe01e81be869b00c41a641a7805e069a1a9c03106a50d3e018834e86ab00c41aa41a5805e06920d0c02f0341068e01781a2833f00bc0cf498d87162632497c031125d136626c85b493cf0de420a49e586f213d2449c35f098d1b4e0ae832a8757162c1d585908da30de4243856909dd1a2e37286d28c831bec34546358e121b42117c5b905d6153403786410e0618d411785070a0a014237cc5e10df2178a28ec51b0a3a0182435c5b90a92152c44989e510d608ba31fc63f00dd224e2dc89e511260bae21882eb0ba908be2e985d105d60ba42178050845b08bc116828c93cb0c1c4f1c4550be1224e435889293c302d41758274823b047413a463b80a21afc31d49df8b7613f42e949dd884a20824edc5b90ba5187e30f800c8c43092402886210d052766057827493af16f421285d093ab117430149d385ba174a4e8c3770675273e38386de91f313e427845398a5a23e229bc53700be14e24e6c1b70541272e13082ff05ad27260dd82a8938f017402d853a938b10ec2f189c3882e10541108123110601824cfc99f10dd2706222844300c1223644689bf806212ba375c6eb0b3926f60c884ac9377182c47448eb807a23aa4dcc02d00620f924dbc14d07e5265e091841a8c7f1c0431f498d86660dfa4b9c02d00620f9a36bc7010dad25b612f827292bb18142fd46cb8b7613fc2e846b38b72174234ac6fb0d6518c62e88865093113b637d86ca83a7074c276843b12d913b64c687b712e61ecc0e9871300e2014c03a8057083e0fb406984ed0f2618c4054810d04de107400f837f0d2a1eec4abc60d12ad253e30685b28d2b24dc38586fb0d2a1e5c12e85a7110b0bfc147463183a6263438983ed0c62036c442475f8c2e23a2318c3ed00e21d7c03a805701ce0fb42d08487129d13b60e9895d12e61ecc38983ed131a01c43af807500ae107c4c3899701ce24b41f280a70c621eec2d0894f083a13b430685fa8c631e5c17f83eb0f2e18c4394c61711c918c62d387b70b721ca42f782c30b7216d41428631094e1e9a394c7af13620d7439446a38df61a8a4dac0c505051a5e3508696929f0074053894e936717042f749b18a8a121c3d549af80e2014c4d6c0ab021926a623f894384ca1682394c7290ebe250c2d049a585960c824abc5670bf5074e0e989748b8709bc2d041d3934a074c38989a90b861eec2fd855d0bf616cc2ff805500ae159c29d83190bc1170e4d289a90e26170a44cc09301220bf417f89570651163e2a1858e8b871e8c22785c311321e4c2d982b70f2e169c12e82ff0be21c6437d8695051e26ae06983ec9317262c3c549a98c2626924d3c095012613e427f858d0aaa1eaa4d2c05300ae11220e9c05300ae11240e9897490bb)) (q (ReplayFast.packedGroup 6 0x40c482889d1019040e227842107861d5c3c0825f0e321c5c38e86ab0d5a1b041fc840d081e04040828103070626aa0f8ca2b03e2083c2278821106a113c4bb4243916a09da10ac89d1005083e51585f105fa083c414875514260fe43e780df056a0a8c153826b04da264c01e420f9456083c2d983f9113a0b3c504420f920a227440041f18e3a1b0438b86ad0e32097c27088290ea61df43d888350786108422786ab07f2103c2068471020204140818363070620fc0f88847149e147c2f085df09ea04c410a8239088e07ec1cb8171096107c619787170d5a1c7c0f8847b06ce0dac271861f0c3618cc43482df030e090c1074383865e11cc23b861f001a196c353815708de0e0c1ce836e948b226c4174a3b878a0f1c30d497787f2242c3e344e189c225da4d5c5af135616ca4bbc5af0b6625dc1fc89ab859e260626587c892ef132c41144e183121c64320825f04ee16cc27080b7059e1e8e1fa87c289c30b3c3e2840110210a663ed829907ee1f9214cc7db0b660b3c1fc87bc830711344d5402f805e28ac4bb82990fe61cd43c987fb0fe2060c51887f48307113c3ea81830ff216ac3c987350dea22c44ad88cf0fed0e961e586228307113c3c887670e6616cc2d78a3b0e321c5c38d896509c2060c48582b70f7e1fac13082ff051e230c53480d301ae03540d6862307de190c1ab88e906d615341d287ed077a1fda270c5af11fe28e214cc977005e28ac2708a45053229d43d1818904be16ac37b88e704e61bd445885f105a6260441b88e704ee02bc35683e31306107c2cc840e93030624473827305ba239c13b80af0d920f9419e898085330a6453ac8410f4e1d24518883a85330a643d1c44f0e8a1e8c41b8a3110610a6614c885314e7242c519c81d13ef10043e84299948228ac0c4825f0b5e16cc14c87170be22274519429991ce260c13b8471015e0f8c1f28443069e007c1988a2707d6053c4fb8467098e020414c81be948b13843f3878f0e6228c43f044e192ee00bc27087df0fba113c50e87e511d21f643f1885d89f60ef442e44e192ee00bc51584e1106e210422781890eae1ed43c088ff109e191c47488528c8f062423985ab0dee1bd436488e711621264522896c89c3097c2708647089e20bc41a84730312260c36f88e9102620cc27d8a4d877a15142bc464789c2191c0c488ff14e61c5c26f8a2b14ea16cc4748a4c94e71384539864694eb1d543d988cf109929ce0c4847304be260a323c83f0a072054485850188021f22270c25f079e28ac270844f105e1d0c3d08473031216ac37b86c911ce1abc24c849b04e609dc04d85010a060cb417086470c651386515825f079e16ac37b86f50d92239c45885f10bda0c0c180854d09c220bc3ba87a1102611cc0c486390d52126c13b809b067e0f32270c5ab0dee239c35686c909c229c61ff881489c3097c2398189093209cc27c84e105ba0b4c2f3841f082125de01787fd10ae25dc537c855103e242c51ac4010fa5260e36488e70936260c13b497784be210c3f481890b561bdc36488e704ee28d4057847312ee126a535c0df07d900be017889b14d6113c41a8a6d87fe204a535c89b14cd29a623c83c90d5d00be44d802f14cf2154532c3ff103d00be44d802f14c7214c525c3ff103900be0178a498ff20ffc3f6488192da05fc256402f910228ac52487190e361c7431586110d8211fc4dc802b13da16ac3d9881b148200bc4268545077a15e427c84ab095a0d241a588bb0bce107c4e083df08de064c0aa86b901b603ca524ca4907fe1e6c525802f12b62062017c47f005e14a448984ab072a0d2c2c888bb04aa27042f34a57895e12ac10f819e872b0e5404a48819102292c1ff8a409103097c5158a630e321c6c38e864112ca18ac30886c1099200ac4f685ab0fca206c42683bd0a8a15fc12087b31372295c20f844308de22ec0aa832b064e0ad417e880b051e0a3406981c3110203ca531ca4912b60ffc264881894af295c1f14a61856a297e06f82a294bb0b7c0c3827294b70adc3ff4a59908a0ef440b4a5787c202bc252827505ba179a52ac47f1002209c294858b098212b412a81bb033d294e412895b104d293e240851f09de177c2f08883149d294648288a90fd5293e0988446949b0adc5024a4b902e1cf43cd8a30949317b42a18a4112b6213429484c908fe12ac2c484bf0696291e1d48094948b17c42f6854d0a02140c1708a4386060c0443d4a418eaa1ecc5188846947f0adc51ec4cf0b6128ee4ad8a39899e1fda51bc95b0fc528d63ad87bb1462212a519c2ff100e1ce43cb8a31945211142218a2f90e628b645d85e0945717142e588389453177c2f182f510e5193e3278642944f0f9419883ee944b109441a4a2388c6119400c433994160ce41f743b987760ee443d4a21819a0bbc1414a0994121f4a50fc80709fe201250ec3ff0fb1286e48287fe9433109441c4a17828a057a50ac239047a05f20dcc1b9098d284e405890510a9284604083af141f13dc10b81fa941b0ecc1d7833a941700fc01d83ee941324143e04a07884a20c2500ca01109613fc4214a05920a20244ad88069407052c0864a019096272442149ff89fe125a4e4c473092d26fe4e4884509fe20f2017c02f137d1bae00984810dd624b24fec705116227e448289fb8f8210043ff49058b4e) (q (ReplayFast.packedGroup 6 0xf6c02c81d30b1e1ebc4d88417135e168202cc25f00b2178c16e896d0d0e1a64270405980b2242c1fc872c80b3265c48f83f910fa10fc2a180590a8a10fc43e887307761f2a1edc25f0bc2177c47f82dd05e6074c343887d0d221a64391872705ae0b5411586390ca20f6c51544b3899622a21edc28f013a0fe406c40138af6004c1ed81d31132178c2f882dd0e3219044b643db8af613e41ed85e305ba25b434686cd0bba28a4259873c8bbb126424f8473068a205a1edc57b07b6241432389c50bba17c417e899710fa21cc10d86a71409191e48f8a3f0e710f6e27c825f0e3213b432083da8af717842ef82dd05e6074c4b6887d0d0e22c448289c489c30b5c07e841689670d1424f403182fe062400985e10bbe0bcc0e9887d00621d2426584b280b301641dd87cc8027138400987a70b1e147c3d785450f5513863a4851f0a521d342a287508027265c48e891f10e6004641e85451075003e1008695089a115450484e10bde21bc17e8899145613e42bd868d0c22191c007801100261ce445484cf0ea2253434f46479456191c2ee887d04360c8c1fc8a2c8af7097c4b6827705ba02dc2f18a2d0646086c2bd4a2d859e0adc3e04a2b8bc2177c179857b938a21f2270c25f0e321c6c320861111420f740f8896d05ba178c2f081d3088228ac270857a94571c64320896d05ba178427c84ed04be0f6e1ed8276941308040c48a2b0bde21bc44c8a08945708040c38189004e1a5422a844d04be1c6438b871b0c821a6c30883dd11fe13844cb857b03a6178c16e841701fa226416b49978882246a270c4f90e461c9c3a4852909c21d4247fc5e10bbe0b7417981d304ea21f405b890b0e591a56100825f0bda1c64276864103e223fc34a896d04ee0b7405b85e109f20f6c4d54695860617b438c825f0e2e1a6c4b281890d2a178c16e82d7026a0a3c44e8797132d1a560c481d314561a5448e4a2b87ea2052504c89d132d271644e873891ff08042f687190c82097c47f82dd12da09d40c489c3816e26aa47fc2010bda1c6432083dd04be22842f185e103a611044e1827709f21c6427688ff07b70f6c24f49c38e3219041ee825f1142062447f4997900a1ce448e48ff8e3618442bd869587ea1cf22bdc4f911ea24743bb87a5107a13862bd8579048a0ee224ac189093111ee1e284790d55080624a820087770fb41f580dd01b6043420e83ad066e0dfc5058873091e07dc27842018f1e1cc423d844d0c8e21f421f88bb0bc2086c10085ef10de0bf435387d684031cc43c7847b089a191c43e8201123a1f7c21f88bb0bc2149c3f0847309f21c64276864109320f741dd447b88f61256398878f123e1f8c2a2849488f717b438c864108f60b7c4b687310f1e062c48e87de892b11c43f0447b8bda1c6432087310f1e0f741dd896d05ba178c2f0844110e623d448e87e10fc623fc3ef43dd84be0b8405c827487771c6c308871904be1a543b187310e5e1e3c3c6891d123e1f7c3f18185077618cc31b8a3b0d5611d423984950c461f840598a29083e0f72081c02f020617143dd84e110ad040e017810308f6298a4bbc019002a00f249cc275022a0b5a470c6550cee07cc16c8099020d1c7e23f85170e3d237e24085230961216623f871f899212b235ec35d098d11ee23d875b0f761fa441688550876178c16e8629123a210a23dc6bd08f620a21ddc50b077615e2271c15708dd11ee3ed87410f3e11ec22685ab0c8e1bdc43e86c905e624742f0882309f2149c0c484e28d7b1af421d85e30bbe088416e89730e3e237c22689c5082e105402b80750f66216431483e70f4e147c4c648df8d7a10ec2f182dd0bbe25cc46f862911c2247428f85290f56256c3d748e1887625cc3d38a31123e20ec4ad883c8c530624314896c91bf10ec4b987b31482247c4ad884c9107062424f471f8876178c16e825f0d591af621d85e305ba097c35e86ad8d5a1c6235ec43b12e61e3c323844d1462247c51b87e08d5b190413a8437815e0f8a081c02f020629ca028c0510d7a10da2ccc4011039040e08187bb09c30b4c416410382061e7c3a087db0b32138232dc22b11c116663cf874108f61134323887d088210fc2cc87190cb6088443988f50436209441385450bde21bc17e88010d4f0adc191465b8e821e7c51646478bc6270c2ef459983121d043cf84ed0c8225b416e85e10bc613e4220887309c72544412447b8e821e7c23d84e1923a208a23dc7410f3e062448f882711fe2094238ca29087e1104517410384be10ec2f185df04420b4c02b83e30206216449c42d38876178c2ef822112e62714169851f0a660184091812d08360f9c1c1c3af13190b4e21d85e30bbe08844b989c505a604b403088830836029450142d3844210ec4b983e707320d3c0308333132d040e11082dd12e60f8c1f080af025a0e6403082751132237a017c02f02061fbc14cc3f50fd904162a2886e820700bc081882d020a0fdc42a4105820a20b2107c89b108504161fc890b0fa5040e0178a2b0532040c082844f07ee20820f8c25f14b904161fb8299104220ac2d586f70dea1b2447386ad116217c448285ed03e2041441141f18a86293c4128a5312b6132452a41058ee61e7439f87410f3e06244b6864705ba0b4c4128a290bc2107c27c840f0b321262081ca2b03e220ac41b8853089e) (ReplayFast.packedGroup 6 0x20844008425126e1c2c32086ed0966208a4e1c25f05c610b449b870b0c8209d437689c2935f26bc4108829136310941078936935f0c04181825f05c610b449b83f70e161c1441a87530efa1ec432086a11162113c1e1896d04ea17b420686ab030202cc197c3a1065e21b209ac135013a041a4cbc2e304be262e13a80af127324dc499c41f07c500160028a6514dd247e09b82d28cb7046416b420f8e1600be3158962800b083c204800f0b7e00bc002872f0f1a097c17188db0cb617c438c87170c821c1c34d896d04ea24dc16b82d50406059404c842f0c6e18ec31386610cfa19640c68107128e23fe03581f28cb7236c3b1878d04be0b8c22a845312321c2c38286410d3222c413a82d705aa17bc04c865a800b16fc002465784f2026405d463d802e1ae2272c80b0c461f3a002c8ff0812097c17188db045e1ab438587050c821a6445888a112da07c413a86ed05ae0b542f785f1030202641158455020e195c32c86490cf602ec0f984e50d5618f4002869d11361e92356c25f05c624dc20f89190d5a17c23d5c45505c6174c3d58937085e236c12f85150c4e000401a876b0cb20a3c08386930d360b5a46dc25f05c6236a117c40904be0b8c117891f0812097c17189370ba610bc3d581c7123217c438c87170c82259434d88a104ea0b5c31b809905a6192409a80bb051e100c405422f8812097c171822f123f1c2c38286410d3222c4450896d03e209d416b82d50bde17c40c080990456115408386570cb2192433d80bb03e61394355863d000a1a7448ec4030f6108be145825f05c624dc2e9842f0f56071c48c85f10e321c5c320869b114209d416b8627015e026432580bb080608ba48cc469126d23fe44c825f05c6227440088a911b70bac38587050c821a6449c48a98f3a1cfc204825f05c622a42f887190e2e19044b287070d360a3c49b82d7026a10bc16948a98ee61e7439f840904be1454453c70708e11b5617588f313c11a76229845504be0b8c28a870b0e0a190434c88b104ea0b5c16a85ef0162196a28ac45308aa097c17189370ba610bc3d588790c7621a436a85150bde1c6438b86410d360b4c16b451584be0b8c2a7822b0a960b5428a869d0c821bb23d5c25f0f5522663ce873f081220a44b1887584be0b8c37b86f50e0e239c34d88b1126e0bac16b85f1085e1154169402f85fe00bc3e0c7d7143a22743f2402f841e003c2df802e8f0702bc13c472d86ea0d3a105c6390416192c00380ba8cd7061c13c466581be0a8c1f782a704d609b41f083310079188e2268a6a805f002417f802f08fb100423e402f85fe00ba23eca5b0b650d96180830304be0b8c22985eb0c8621a4311887911c20d94282847909cd0f4e1ba8094879b0e2404a43bb900229ac3e2400985c6097c004870b0c8209d4057862b05fe258c117c80b005627b415a80df01ed082e31c88690c96238405d809b01321aac27282d88013097c1718937083e071c00486410c5609d4057896307c620a20e3c7b103630ffc3cc4009801205b607489ec801300244f787ce8047060443a4009926e107c17f82fd05c6008c004877d0ee61dac31482b501be1ddc151826b04da1e0c1f040238ea61cfc39b8629056a037c3a382a30046002e1a483e080131c6434e8937085e0b8c2e982eb06020c0c204825f001611a42f6822f00120b6410388790c7621a433e86d50a9207cc28a816d11b61bb2004c5ed06020bfc181825f05c60b4c34686870c5a1aa41e681870a26082c0d88107000e002423e866b077506c632b8667038e05ac0d843cd90f218ec31386650d0621a436a86590a92041c1258515000e06241dd42d384be07c413a862701321964083400b8e321a7449b842f05c6174c17583010606097c23485ed045e0b4c16c82070c76189c33e81f3000e002c1e642d386020bfc18180a1020e195c32c86670c7a189c005818703e2082c0d8868d0c5a071a107c00f05a61fa421689370e1619041fb86ed041e2152169c00f0b7e0b4c1e9443584be1c2c38286410d561a6416b82d502da13940f9804f030e041c05982788867097c17186390c7e196439689370ba610cc21a86330f5707c410388a70d0d1cb612f870b0e0a190434c872d05ad0f4e12f82e3085a24dc382869911620b5c16a85ef0be211541fa87d90e161024171822b0c82097c4b681f104ea1cb40c083d30cb21aac33d874d89ca07ca3a4c0b904f11ce62298455085a24dc385864108120b8c1fb877d0f6221a432a872d84be0f7413a80b3020d0b4e00784e1085a24dc385864105fe097c1718275016e00be485889d0f81003e017800f0f261fec14c82d30fdd1c9e3fa85450fed0eae1d580948c9f22743f5410388ee11d430f400f8206003c32783f90fa10f161e283c70c3d1a9e0bb81fa8d2b1a1c47388b10be211341f684710ca3037c406464f87ee242c42944718d261c5c14781830be1003e081802f001e17142e4884b0eb61eec2384647869a12c2007c00f0fd20fdc42a825f0f761d6c48e89971216246442187d309f221cc0c480b7109609dc23989328bbb09ac13686b08b1f15ec0dd83f308b625da2bdc1bb06be25da007c00f09c30fdc10043db810e022c0e743bb8362071a100c3f510350166147822d0c9e0362018c33d0961004e4c58796801f080400780310026113422a84530bd6)))) (q (q (ReplayFast.packedGroup 6 0x213c2da854b0a8a132c43488410cee06244c1827708ee040c0f9809905b5138e004861300091386123857f05bf0ef440e429584be0b7c335402f800a002417f8613005e16643e882ff101a1edc3ac84e2845f24b41bd820f8e0200c63278414805f0adc309880c801300c4017800882db145c25540098fca0b8c2e2825f02da00244148917085a24dc382869911620b5c16a85ef041e17c20b6c7e505c617342e2825f045e20d451289c5126e0bfc385880b0c8209d4057816d13c1083e1158738805f00bc50e803107ee17141078009138a226441040098b8a26bc2708008841f00c42e28295089e08bc10789630e861e8443a422f879e171400488db079e1714004822e852b0f3c2e285f1001226c410741ad89621b1427a4031835a00c44878201840220a20a2c26d0b4100c60d6829509ca214c002861502da1f3c3aa87e50e36184438c86a312ca190412f8005109a00ac40d83bd063e202c17f828d051e034c1f683ef06ae0ecc1ae8467028a03cc05780c104ee1ae40bf818903860714245883f0b020d8427c8030863f0ad406f847d063e03e2314c84708e620fa2ecc0af1261139648781ac852b06b438c862b052a16ac4294295835a1c6435189650c82097c002843b121e1f9430a884d052a202c17f828f051a034c40d83bd07de0f8c1f08357015e0cf41b081c504ed0a560d6890f02da0a543e74051870e014214ac43b07c6030406483e112e629ac22d80df07de0cc44ee803e842309ac24785a0835b06b4272829510a6171450985ed000a17c430a884d12b6211c24387550a860bf410885a104da09ac2ec86f28423121c30a86290b4209b413582110de518a624385a104da09ac379837b0dd618a214ac5c509ca241414a880d08061f4415a87d10cbb1714482880d0eb217c417e847c89c70bf4007429589ca06b427182948c9f052c20d4295800a17142f886150fc6256c3f085ed120a1f5c2a182fd052a256c3f085c50bda121c48287d70a861684136826b007217661ae83f3053a131a14ac4870c2a193c2d0826d04d600e4108ca1106ba119c25f84c700fa051414a8211064213742ec86be8c9f121c21d85a104da09ac01c837b125a18a627b821703f606f438a44e3835a171427285f105fa17b448284030cea15242d586f70dfe239c36088a303e2193c50d83ff137218a417084e30f1228243ca44e386020c0c17e88850c72197446084e310061f1c20f89c28c5317142f882fd120a097c3148275015e1b62271c3b909c5286e39187610ed6282615a847c8c9f16ac37b88e712b6097c21d897307fe0f841f180af04ea09dc16e81890bca20541cc864e8ceb19d400249ef82ae18e432e467587fe19d24eeca0304d6106c2d0848f131926ae0de84c6932729ac3ff493b8f1229ac3ca48c1877221e40ab842308dd194e2e787608c9f1e6c40b88bb08f113960d685c5000a1134227864f10a620d43aa87b30876105420b84e50bde18544268545108e0dd41bd88bb0bca11e4439834f02420f9a272c44d089e20d421d841705fe139440580e907da194c1f147c18312210233ac6151031194e07181210059193e0d683ff103a0ffc22785ab089a097c37b88e7102610ec4b983e107c6105c20a80af024202940868333071609d403f807105ba0dfc43985e4823b097c08e45cf94d61daa28aca6b101111e628f85e4823b0b8408e43d387ee20021b4c25f05c224ea0d6c4e1105206ae1ff8810801f037c15182a7125209b40de87030b1e0d744604005801e16fc00287fd03561fc42128a49035a1f0438b41ad8fe2113c327402f805e1c620d5c005001e16fc3fe87910ece1ccc3ea84090a2a0f4c38c871712ca1c1c34d86350f8210bc218889d0fd6098417f820710f218cc329867513260a3c46180d701aa04d40d581ad05ae0b6c30d88690b9e07cc23c854d06d2139a4c9c90b0f7d081e17285d3040e0b52442c303060221a23e0c7070b5e23a426587650fed0f4e002800f0b7e1ff428a83d308d2193a1e9c3d30e1625943e0864f920a193a3e0c44d07da16cc06982b70fd612ce130888487a70f4c4828a510fd612cc3b28a3887a70f4c437864e8d0f258c3fc4515800a29221e9c5d50ba20b9417383d28a0b29ac3f5826108e113563c980150032005c04143d388a6115427c87910ece1ccc2a183d310d221e4288850d0a0a1fcc3fb87f509aa120437785a087a7150c2a7854b0fea1fdc2438215899e13bc2c4891307a500160078005042a1fa450c89370e1618ac32086ed108616ac44d885488fb037c151826b04da264c3814433885a277210ac005001e16fc10a87dd138a0bfc3e0432f878602cc355840d02ce0cba10ac005001e16fc10a88db138a1d0c3ba87a110ea258c41a84330d0e1a3c45887110a2a17c2219c9c50dda291210ac2ff086611f43478711126e109410a447d88660bfc23e86ed135510ce17f843304be0b8c2e6820f084a24dc38586410c5609d4057896302da202c4f0c7cf056a0f8c1f28397089200ac09580fa8db320541f2834913da286c36c8a60841f20d410782ff10061d1417e8937083e100c3e389c3856a1992219c25f05c6270c4e287430eea1e84410842d126e1c1434c88b105aa17bc2f888e30456115421949c5884a113c49b89070be1245e21689370e0a22c41fb89170be1270e17f89af1386) (ReplayFast.packedGroup 6 0xf1408381810e9102de0598089089a17144e288210776236c454408985c6171412f85f10e321c5c38e86410e0e1a6c3608599126e0bac2e982d705aa081c044842f085a10cc27c81eb0c6e209c32484fd0a122094411848110ee13d41ba864702fe195a059c5c5138a0b8c12f80b30be202dc05c40d991e624da05cc0d90b8a097c36a89c50e7e1dcc34e40b381b2097c36a82e30e321c5c32087070d361664433889503e224dc2e982d705aa209c0c0842f09fa18ec169867d11fd025e17f86170172113404b820b077624ec32989370e16190438286990e1a1a2c12f82e30b32113c2e2889504ea07c41ee818101660d92105c42d0775025e171825f01b2025c3b980b7885a02dc08dc937022723cc13a40d987f21e7204bc5c504be1b5422782e3012e24dc385870d0e0a190434586990b32225413a81f10225025e2e2825f0daa17ac229842f085a11ac39f8097104d02e617f80d9145a0a5438786c10112171438288b10bda097c171870b0c821664350869906020c0c376889504ea07c40c0811b01721094197824682371dcc1fa876e81131e74216808881730b8c12f864104ea082c21880b90236209c40883bd08dd082e2e285ed04be0b8c320859906020c0c10580b307ea138444288e108f6187a270c5491031082e18083030b8a209c2a4820a852b0b8c2e289370ba610b44138509048f232441140d985fe0b8c12f80d90e1619043768275016e200408ac823056e232206cc5c504be1b5418082e3126e174c217842d084a1cfc3ce8773104e13f42878a430c76152433e85ed0e321c5c320869b112a247c32e404f899e16d2007c009005e00140078455089e185c17185c504be13841238515009e246446d870b0e0a19044b2869904ea0a3c16b809901b2193409a404f88a61154227844d05c6171412f893b0ca611a449b870b0e0a190434c88b105ae0b542f7854b0a8a01bc31c867d0cb20a54083804f022a07cc0c08278852b001c04c829503e51456227844d0b8a097c3a787ad0f9a145453588a70f55091e22682ff0bd628b428a8653048e24dc38686110bb214242da864f09962012327c5b507da037c4c045d9889a15e41de89930f851666012802704f1091e17f82fd1372107c2ec846b086210bc226893b0bd6114c4428a43048e194228ac5150f99138622a844f0c2e0b8c2e2825f0daa0c7c27089190e161c14320869904ea22540f882d705aa02c40c081070cb219ec45885ef0a9615140f944e18b8a097c36a82e308d224dc385870d0e0a1904308868b0d32228413a889503e202c40c084e109c710043b744e18bd60c0422a844f0b8a0ee41b28407811615fa04bc8851486025c123c2470a1e1a34308857c822702c40c08364801f00bc00485c5000a003c27084e30b32044c38b870711921db2089c005001200bc27085c50be2241417e8a1b09c617142f685490be20c04181895b120a0024017800f000a13842cc83cf05c616a4327870b0e0a1c3c32086990d82196c0448639110a1adc33b8407022627ba044c08d011211ba32dc2fd084a1d143e3847d1005193e2e2893705d61da421784250a1e1d0c3d08a428b33171451682cf05fe27143e344e3800a0024017800f09c2185c2e287510f9a20cc16789c505fa0bfc23e880889c3185c18f84e30e121382272c425126d138e171825f09ca1714482840114b5003e00480050c2e00bc17184e3001e1c6438b86410e0e24dc20f85990cb6171435685c505fa0bfc32743b9811a0ee232dc5c5145a0bfc356459984be1f3416783e3015e09e40c488c91079003e2e285f1120a0bf451685990e461d743b0800f0ed516662e28905145a17c417e85ed0c2e16a42cc895b0a92004c4dc864f0e161c1438786410d321b0432d8789001e1e5232dc30106060bf41e782e30b8a221431f86770d6a196c21884070227013c12f811b022609e432ec2d9030207ca32dc63f0d6a0f3c4f78651080f11bc1de84068ca326e420f842f07c61764057829510f1193e2da89b905c624dc2e9841f0a12132c3e486651009176639b86650e5516662e285f105fa24143d787511012003c3e644e3805e0b8c12f84e309cb1c6438b86410e0e262a271c009005e001430b85c50bda150c48280e905c60c7c38484e3140a201424084cb0b421bbc27c89fd0ba5138e18f8709056e138620085b50847132c40a431f88022062170c7db07ea1f62017c02f000a002430987e6805f0024002802f0c26014641583f5103900be01784e3106e113c3ac8009079e001430b884f0b321f4416782e10e321c7432089650d8200ac40e83bd063e16d440682ff09961f043e887570f6a097c0f8827700a202bc147865101ed0b86004802f09c620dc2cc87d1059e113c32e409786d207c443c405181a6097c13b896d015e025c17080f301760554325846f0846189a017c00904be001401784e309ca1c6438b871b0e3a19044b286110d82185c2cc87d1059e0144406828f01a616d401584cb01ee17644204051909e1a6c3ab87b508120f3c2e2825f0c4619ac270802b103a0ef4327857900a20b8432d466b8c4616d442787590a861514424848709961684015881d04da09ac32786f3083e1bc41f0464f877a11bc0aa895e89cb1d5c3da87810b8a097c2f885ef11c6113422a85990fa229ac40684710d2a1a6c0f88617059e)) (q (ReplayFast.packedGroup 6 0x239401646e5803a1b92399c89d1216039a398c42d0d650ee613283b88e5f14243d784cf134d03b60e9805707c20f8c1a7833107de03b4282472d815e09d40658792885310ac21488788de30d2437845b1899616c2395c195050d0e7e1cf83a30af11c8e1bd84148e3b133442f471589fe1262388c9630f6509162d182448db7142436d4703877a0d142bc83c5092d1c0619a834e8dff0cd432d46f981960f8a379c2570b151a5e26686968ddf0bd432e46e389f6139a05cc863017104b61428281025a1b8a375c267090a0a1414084ad095e04b41cc86e384420182286c5d10baa143417386328db308fc18b807f0ae91b561cd813100c10e961e483a48d87134435fc1b509811ade30486b58ae61ab618785fc8d471e5c00b80150032008234ec61504ae164234cc269090e099c3288265065e0e3c1998337097e131c0df89a10d2f13442a040298052009c24f445585fe21bc146854312190ebe1d7841686af11541ab42f988aa0be2180c455060107c622a81f0886b115421a469588aa28c21b0c45506c115ee22a857a8d1b11544bb458f88aa163a03cc45500f101de22a80768077115401d407b88aa01ea01ec455007900fe22a803e8673115419c468b88aa1be233dc455138114e622a85388a3b115428e467788aa23d233ac455119d19c622a88ba8cd7115443e466588aa223a030c45500c1197622a88728cb70e641a7465787160df2329c1230219194622a86f28c9f084c0fd464d88aa00f401f807900f615d4263447b88f616aa324c3bd133d191e22a8a0a8b6f0b6c0b4c169035d136e26d85b681b3036444a46398ace17f2311c6150bc117be22f83ec8bd703941544587864a0c842c3861888eb0cfc23a849a8bb3181c2ff45cf8c2616c22cec1b70549166e20a83b709dd16662df85d28a9710b449b453f8cc206320c3c667035d008e0c380228a2b15144d9450f8226174a183c54d0c7d04ee2d38307051e04ec2f8420b85d2082a282c4d30b690c661428319050d1386119825888fb171418189e288f71bd4458886e88e317142f8446d8b7e1742235c305045a2222234c14d01e1115639e89b907ea1d0221bc569065d0ebe1d7841a886b148c2908060885f032c141440780ba016c29f42f985ee0be403043dd8d2e16721e3c19b09590f1636486de877713b432084990b3609ca0e5c1cb092d0ee615882a086cb1834485436187c60f94098867086af2884448432f8b3e283a180c017003200ea170c55509810b4e1a586c28407059410181f282cf059c0c64295885210ac52142918e0a1a84206424b86620d3a123c189133909164a088f712b5072e366867e806700cc01b87770312072a117c08d080d083e2e28301040f152c2f741f18a66235a0e7c3db03121e92059c1cf039608941254005800a02cc30b8207005e1ff42e287910ece1ccc3ea87f7041e113422a84530fda0ef412381f10c7e08bc38384010a0a1efa0f8c54b048a07c2123c44d05fe1fac5358246845f08ac1178633085e14342e8422f88620b9c2ea420f840e00bc3fb80b30ffa17143f683bd045e17c438d8611041e15e428487f308021efc13cc2cf1191083e2e287f70be21c5c38387ed0b9a150c2a287f5090e10043df82cf07ea1fbc2da84cb0eca1db420f83e307c20304378872d041d08be01787fd05fe1fac17e80b30fda1cd4117824788021efa117c2b708f908ae172820b8a1e174a103c02f000a1fec30980b283e31b8c2f741c587c2060619980b987160d3a059ca49005f0014004802f0fd2299442a80b310861c2430b88508167299442a82e30b7e1eec3ad80b30d1e1c4449b85d3083e10b427c882d103e0f8c20083e10fa60304064834906961ac40308485032602da059c0b305c6097c13a80af112a1fa440f80b9089a11b4234840107ca24dc3e9833d0e1629ac1f689650d460fac40780d306ae0a440e28360817300ac532885505c6097c13a80af103e185c42883bd080224cc3e98937059e03ec38781550d8211ba017c009000a215c309802e816f132c25640b3905a025e1fa881e805f002401788548113062421b8276807310ec1f1402f80122992007c0c907c5002600782e1001e00bc0048005011200e430b87e2807317144e287630e5e1e3412f80970be2238c2f7844d08aa152c2a283eb07da190c3f0835d01a6199c24385a1015200e40b0826b035e1f5c149886b0e0e1a4a04bc72f0f1a0b8c12f87190e2e1904383869b126e0bac2e982d705aa081c20f842f09fa142431b86270c76198432c867d012e041c0038099031a09e204bc06b03e60f8c0b287828113002400787630f1a00bc17185c5000a0c0c17f83010fae0adc30b87e3012e1ef431185b5011224dc385870d0e0a190430888b10bda152431f868109961f643ef8895077a14240c582490b01025e00784010fb102263f182ff0fae0c0418182fd0ec61cbc3c685cd0b8a107c2178431084a1f7404487170e361c1c30885d30a1e290c1dc863b0a921a14124857e81131f8c39885ed12b6150c3f084870b4209b4135822f0e05003e0178009000a003c04b86170b8a2714171825f01660224226845508a602dc21689370e161c143838965116217bc0c080b908e224ea0c0c035006e1d8414985ce8173097c382869905aa08ac16b870b0c821664037863910d219f432c8435078e) (q (ReplayFast.packedGroup 6 0xe5c33d82f90dff065c14445f787d60fb41af80dd0e5917d623f84cd098117ce1af83ea8b4b08ec0df45a38b4616941ff87fe892b164c24a45eb84da09ac32345a38b461694180c5f508ca118c18085f70be60ce437f859f03490ce62328463067206f42f5859f04d621f426345eb837a0aa42f583e903710ce61368015037a1d3a180c5f508c6119418080e304da00541898792860317d423184650f4217f418987c106020ce40d247a18bea11942b987a10f82191a2fac7ab0bea221a3d5c01b10c61eac18983150fa11eae431826d0c0612f43a745f58bea180c3d7892910fa0fca2fac313062a17d43e087d1111201ec24487ab053e131a444c30101d9221e2ff85fb062a1ebc32e83f0910b09ac03b4883914a178c17a81f08eff037c15a82a6805b0f943bf802c8f571eac00c487d86ba00fa3ddc4fb0e051ebe07287ae8bd717ac154874f0f5e0ff63dd86bd00750fee1fe83fb0f8517ae18a85ea8b47168c532471d88fe1c7243ac29d07dd21ce072830b0551203e1af830b0612203a436c0e30f7521ae00a80190d61218e07183f290bf0c2c0b0826505560c2439682a4901f005c3e847fb8ad615a439647e78abe158439647df8cc218da300c55d0c1e18023eac265055a27323e8c35d06be005401f47c18376122c00b8571112503b607681a5096a0fca2bdc1bd0af60fca3ddc48b091200ea3dbc6f70f671c1c4eb4259843209623d7c5710ae61cb23d5c35b0f420fca0bcc17902e6078a2a7c26904ce1ac22a4c23104b10c1e2a783068a57031c14142ed85de0bb4030450d848e115e45a86ec8853184c34a4295831e0a02115c5a30b961bdc37a87071162083c214822b0a92115c295422b860608ac2e582950c7e1432214c6f51162083c37b87070456172c2f888e308b218fc43484290a1907e60fc80168f4f0d9c43d45518b46222447185508ddf16fc455401380261bba36ac0130da904b6009812c8dd7004c375435780260d5a17cc01305f10c06009830083e3004c0f84435802610d234ac0130d290d8600983608af7004c2bd458f8026163a00bc013002d005600980148033004c00c47a18026288a33dc0130cf514e600985388a3b004c28e4677802619da33ac0130ce919c600986708cd7004c335466580261992021c0130085011600980448cbb004c443406180260182262c0130cb903b600980ed002a006400b803f09891e7e009843d087201823cdc0cb02560f8a38ac4730e2918f600980190c791e5e009879708ca118c00a479780261194231801714461ae23c9c5fd0e220aa229ec0130cf614f23c7c39907360f9a3c5c01303360f1c257839902591e1e110821f05111e0e06382c113d11c9600982a509861c942604771939e15e23b6c125014d1da605180e68ebb08f40df475b8872106a3acc4f509de08e40fd475789de13cc2478755846e07ea26dc2cd0c2e136a3a8c3ad066e0df23a7c0e3055106460c88a148e9315cc30140a7828e029a3a2c4cd00090f3626484c0874f0e9c1e647438e2e21ba149c2ff04c20a4a3a0c5b90d66169c4ca473f837a0adc150473d88e627fa39cc2610fd51cd61c6837e8897016c22540a7814e0432397c0130bfe1c942fd472d802600541804725829a221a388c23d01db004c07646ff802611945118017002a1a8c01e803b05511bc621985d088ab098422a46c383821b0a004c27100111b96136877088ab169c22a46e383820012361c5e900091a9e13880048d1b16fc4e240098bd20022327c5c51409187619a86f08b6f167c3c3452b8b4617b2287c4730dc50b4e29582d2845716fc11544a38b8e29a223bc3b7142111d62df861c85a311cc49a428f8ac21b0a0dcc48b037109e62e28904848717144e5422d846a1a9a0e9c4a30dfd05c60b8864e834b004c00a8019002e19420b1c1b70fc9058600988ea81db005c346409385fe230a048c60d11c9023e2d184530a9217b2044c5bf05c6143a009c01312e902160d488bc80271e6c009898480af169c0024013802609e43d3405385a21412009c05700261eec4ba897f0f16014c302890a80eb062444188b512d9014e4ba80130f7618344ba897f0f160b3c029405582e20682029c0930122015402982fb065501ce304867280e30d1421686da805f11dc0b184988027004c3d9807500e601c402b84d50b4617a401780130f66168c07686f51162074c044878b0dee239c03a807300e2015c26a836908fa097c2e281c10d221a6c3ae8085011e1e5c17f890510de0a3c461844f045a21a432186550cce04d42db408f80261ecc2d180ed0dea22c40e9847d00ea01cc038805709aa097c044878b0dee239c36484910eba024c047808500aa1c94159892b129213440bf81a50f361ebc13b847502c2083c058886c83a71714049808f08a624142f687970a9224ac26887ae811303b437a86910dee239c03a807300e2015c26a80130f66168c048808f07ee074c3cf89610f2e097412182cb01121e3a121c0930122023c07c80fb01a61cb44cc828e81db004c388405780261ecc02b879f0122023c201896680af25c4009c9690f3e074c248805300ae1b941f187350c261ce43db872f00ea01cc03884d500ae12440e986e50122023c02983e307c202bc016833d01d2258400980ed04ba1e3c0c4824311051ce63cd89690f3e261c4c247359216) (ReplayFast.packedGroup 6 0x9b444243518a1211d2086c6d1090e0d440c0834f0d6213bc3ad805d0ad6052c0864351890e1b441a88353125e017c27a803103f21d624a0c86508e922f622e86031282105226ac4d5117a011a4a4c1970501245e49d8916917b22f443188c107c525061d8898c922f1cf445649118b46244247fc2e305b123de24781f909e107ee03081fb018601e2479c4151182106a39cc25f0e71235e17f88008073218c01c88c182960292456c83f108e214c40584ff04f223dc4e4473d8e7a16ac3f386f70d921d12452c7cf07f220a23f3c2ff10191d1617f87448d97210c4258857114a21943654745900a201c50f89c88d6306041a783970829043600a810c8bf30fac2fc83ee86af20fc423847306ad17e622d872c853722843f3412388ba0faa03ec07d0d62128409188cf0bf2132c14d45f9803e02e423b815100310a6e14d81230d621284467807d07820f7c2fc83170d7701dc3a245f9919e250c26686d10d76005448c863c8537048c35884a100fa0a6c20985f909dd1a7e140828904d2034203bc5a113ea09a403b429b82461ac425088cf00fa168405c83c10f3e0fb40a680a9115a00ea05cc01d06f602e2091c6b10d3e0cc414d84a102451a7e35884cb0d621324460829b02a2128422d8161126a08fc26387af0d3e1d12460c45d05351a7e479830908b6005a1b8c26704d2191a14dc07d0536007419980b8863720b400487ee826304bc098828685371ac403e88c10636235c265829a863301fc34f429b87be129c2508397099a0a6c36c893b000a1f4418c82670ca10a6e25083ed0536168218dc31b11810c761768886863701f43cf86b1094e12842d0830f06e223b418e831b044605ec0ff48d789921ac2460c3c100f91aee10886ba915b07dc00b848f13c91aee0a6814900ee09b405646b18d62054403e83970496116c0b083ef0e5a08fc35d489185da0a0a35dc24b0d751f9e36388910ba21c2c38284ed116222942f885930b460d5a3abc24b07de1f9c35dc701098d1ac603e839704960faa34fc081062d13561cb834e80f709ac136807a81fb1b1c07e437186e2263400a80b9817210721b8c07f0292263420e4357907e214c36d884c8477184c485412382a223fc11d823f098d03f636487070ba2230205cc1250292043203ec0b912820d241b888d700fa128446784a7069603f423b80150d3e132c00a891681fb233c17e8417082a22b407e810d06f2016c09187550bca13c435d85430b7e1d5c18b86b106ae1354230869b0e2e248c26586b88eaf22b401d8756928301f405c84a1119e0dc44a0815108ee00641a6494180fa02e425083710e460d32456c9e700290d364998941069902e64a4807d11ae22f4456801d002a0edc05c48ad86e201f446b81810836043402e805b0e021d623abc03f115902e605c8757069d252603e8487119d1d5e02f87569283017c3ac491787fe1ae2470c84710a6213447087f88fa30bb4134897a86af09941558357050101f603e84cb0fa122ee49d85ab12591f4648b87d100fa22ec3a2c93b0e8922ee1b8807d122e1f4445d8317047608fc25384a1098e21f41348319017e27b2459c8b30c9d24fe42684fd149924ee2d188db10a91f4645d837111e61f4249ac575034923ce18488f28e4f1c9c3fe47d186e20c243e8493387160ccc1a6493186620faa3e8c8bb0fa20faa496c85500121fe2495c2ed050d247e3fc825f05ad24662d18004922f117448b48bb80fe263445d491780fa12841b885a1082e1054055898d066601ea487c5930b4e125c402490d84ca0a1224fc49f102a20ec526883c920b0aac00248f388b61f4439683ee80fb01f446b88f2920302243fb48f390c602941f143918722025245ec18108291cf645088bd114a17c438c862b0b561cf237dc265122901f603e81490df501f603e892f11e6106247fc45b003123d6421882d1096207c42b885108e601c2479c15108b6006402341218b8a172442540a5814a048203ec07d125e1bec20d48eb8b7e172442448c19082212449f884e915326fc2e948a59402215a37dc04706aa007437d437186e222a446b8017046e08fc460848509e2229246bc1510292105a460c8d71181229600d88a510c5238627e8474918301f400f801b069e017408688628d8f26fc46088408c931b1c24f883d100a20ec40a85450c911b1e36386c911621b7c2f885a70ffe201c526880891b7168c2d3880a91af123c46748c1909213ec42748a191422302467c23f046e13c2460c8a310ad22f636386cd11621bf42f885ab10a922a600f834d00ba0e2c45488bb82a2052420c48a98036043420d4121824204321d7c26b0b410dc61b8807f00360ebc452c10d02420f8a230c25f120101d6171807486e3007c230837106991186452808100fe11844548316916b19c42f248ab85560a02454c26b094e1214040801f0da206ec1a6817d00be07f2453c42d1045229603f892f0036007c1a9805d021a116c20c473d908e20fc39e8852914716e42e08848914316e42dd884a91330a0414382c501a12246427885710a621241228840911f208c4168825104e091441442938b4e0a4a444c43d07c5221e0cd82bf051121ae00b886a90c70ebc4c6841a8a570184176852a8f83159c30147af8b42099c134803e8f57167c14247a188fe12fc26384cd037d1e4e42d80cb07c6))))) (q (q (q (ReplayFast.packedGroup 6 0x23d23abc5c5133d00e601c873c867315cc19c40ed8e5a03b23a2c05b0f051b0e13886c285530f7c154408984be0222193c251064d128624684a08e47097c47b40b981721c8a230c5bf08c11cfe24589548a7b0e6c29e4191890a0642259c5a7096516ae2d185aa832712140c9473d88760f8237dc2ab0df50b4e23f82d28caf0ccc32b46d584421b52399c5290bbd1bae04c81f28dcf0e3c29d46bb87f21f321d5c3ab0b211ae60ca86ea8c5f18bc37346a989aa05c427a46a390461fbc41387090fb51a7e1cd85408cd712144f9465381461ba2328c7710ba1192638589da8c7b007407345f9882a1db420e410d861e0c4408641938a6a064c2584385833a12c2109c385042517761bc82168b87050c0a680f88b370afc0c782888b0f0afc448451d84a20c82091c5bf0245029620b83e70292029207ec51d01f9153e23d88488a930c4c2fe452b88ba17ea22bc0db0075115615f82f1087619ac22081970d3d112e3c3879e8827049c0948282880b026c05d43fb8c2a179c195815d0ced0f0612f86a886af029c1f94327857e065c0ef4223832e088a16fc4030f110a7617c85e485370fdc3ce4213870e125a02ac21300a909360c48714848b0fec11cc7c5080a20420eec85f054506ae063828882470b8c12f82d4823f0b04295410d802a18f207ec3790ab213ba03ec05f089500c61fb81aa804300c4498802080f30ef4408407587fe205a018c07900ea00c41cb807b89960d5203cc03108761e7c21e807508be117403c8413072e107c03e833d023e092c1a787010a9e0fbc00e801f0b42135426987330b5a093403d86c711421b2c09182ed04de26ac2a1810d000a164c07e86df0af2077436d82de83bb0f0440a410d8fc6213c41e810d0fed048e363844d0642088c50b817f01be19243f386b310ca1d1208fc4cb00e901e6267807588ba00c403a866b0042161c03c839706aa0cd419884a7099a01ec08f81dd0009047e17c893280f708e411a84c680eb01e403a8031089a107c19e807b08ba228408f888f07ee0d5a08fc8a103ba299c26680051352193c38c87170c561c1c2d58853108e2624426407b80620e5c03c84c906a901e603a8021066200c4226841f067a0d2421d807902460fbc533829b13da0bfc06f824480f300c421d8021069201d419a8331003e00742268397067a048c22f80791286245c53340798b860fbc2d0829d0ead01d601083350062104c26a85868063008400e8333006224c422e8327089a008419983350942047c00f801d00fa161c2a484cb067a0d5402e807909a6017c02e81a111d623d422b86c70e7e01d403d82c305ba115222bc6c708ae213a22ac4551152193c38584ed121d163e16182808a930ccc00e8548869b1b2436f894c80eb1b1c1a680748b0f116c22f80188a9f117c2fc4549883623cc4448a0289c310b4400445790922074415854f10810c9e267811f804224c40108333003a047c018c41b0062194c2f241dd8b46080208fc45d00420ccc20d803100fa115c00e8a03023e016c329833506620c9c30c81dc88af0cf403e8021066600c419a84a1083600743298a03023e1384226858709a2299c2a48853108e20fc3f288ad09fe0aac4e484570ff1152653385a3120a1cf2270c01d0666106c50180310ca60cd419884c9099a106c08f805b064f186419384e10a92131a2a7c4730a8a1c0a250c0310b36135400c449f909e151442b447b885a20921a6c34d0b4e243c40689410fd5115638c87170e3613b43838611093e05fc4e982808783293441d434d8c9e06e438c84ed139200243f942b1837a0a8203ac84310ae21443f480750ff90aa64798863131a011e03f80a4804300842658181069e011c1cb817591e60f8a03ac50900e904360c480d881a30994158890d0b4205d4374407b850e0a0416480d080f3106c01889ac804300841cb810d094e01f426683c107be0d3403d88550552001446d89ed056a01e203dc34d021a00841e083df099a0e5c25385a300f600121d7c3710b410d3603e8123096e2752154c7d11256099c35c407b86e224aa03cc77f0dca1772010c10d094222f403d85e50042132426682f11232215400288db0b420d4c03c40838bd6168203dc10d0992008445e810d00f6020c266893b000a1be44f640839276299c328844d0c9e1c6438d862b0c2216ac423881b127e214a03dc083004222f40868079894201f403c80e3075e00ea03cc0790b1e24d403d82a883f700243fb41b980121fd203cc929037a01e413682a88107008403f898d0061008645e810d094e128404186d1069a0d2c35d85a1099a1b4401088bb0dea22c434881b9034a07ec1f141b98ad612dc351845510d5008649d87d113ea153c3d781b90d7200842a1847a8d77043425088bd01061aea4afc11d126d07762c381dd064d166e1bc859a926709341114083917a043425084cd1352020a2eec1bb00790ab613282ad05010d3649980310699020e2d0826b04da020c2d186b881071774135826d0012020a497c2d511ff04dc08341f385b20b5c11481f291ef16fc47f48bd917a01f422e87c0917b01f445e488582ba03ca1a6c933069a135400b4651926610520dcc1a503721942051c0a30075091640288071016091440441fb89aa0dd447b84f103ea07ea26ac4ef047213d2086c10d09a91d6e49b87f686a7) (ReplayFast.packedGroup 6 0x1840658045032d00e6009815904d2099c2cf803f057e19d401c89a1138e050c29d88df043e032c0b8853a80730afc1a48399138e14ec46f821f01960792009c265057e134426680390732092c0e98013138e237c0658432802724cc00941d3899a0e641a784d10a6e1a5c30e80130972032c0228326807300e40a1c38f04d2099c094c59f0c8e01fe43e833a8073133426984d104d2099413382bf05da04a429b89c70a76173432388df04a2032c0228327097612e447f814300fe0e0401c845506ae105a03fc07f0632057c19041438b3e02943048381141a17ea094c2ed09a613441348267057e004c06680cb098a01840228251064e06d425d803d11fe0ddc00a81290c320c443e08a17064104a6195814302510566009827f04ce033426280cb018a121c15f803f03ca05640e941e58732074e0308171808a1a220acc4870d7e017c1c78699067612f402281e48027121c19786bf00261e3c15f8787063a161c2a085550d31004e19782bf0f0e121c28f84c5002619ec48a82890b3609a4323817107ce0cc40e984c30ad20744388815902660524190432f857e1e1c34f832f0da2094c26280130cf61bec144813303b60c840a483168d3f133426882bf0f0e15ac0da869f0f0e121c292867b098e092c1f3432f89a213343db82bf002a15a43688013122a166c134864706ee0cba368c4cd09a20afc3c3869f8d3e1b442a047b7857e1e1c0ac84c511be1a7c368c39907cd146e37788388713134412b822d845a1554243858d148e12fa116c55500be146c2c6838909e608b417045618ac2157c00a40fd91b20de422d8415024a15a424386d1042e03f4262869e85c3121c1704335866a007c02f83990eb11c761578a5e86a71edc2d542a5909e1c2a0a6c329032206dc38e865d029a0a941ae83529287134c00448dd8596237249fc3bd084a194218ac315002924d616188b69267033426242378c1a08da498c50913ad06b640a84fb102d006628f84810359005e26285e4802b005400b80190c8d249630b85ae922f20b4216885681b7037406d88a10075243e448886b029e0fba486c5a7001122ee309879a90db134c13288b910da22ea466c47f119a1d763ae84c283231c741ae81b7099a11fc1da83290a5600fc13589290322217a311c2f10a52188a36ac34907ce1b5425849058c2e242a3cdc79b0896216c37c8397089119261dd864889c3138440642938e322594259423392ca0a4a0d2c233034900761f183e5072e0d3c00e8331144e039c0a783ea91a70b342da48678c26234a0c1c183096510ce1f783eb029e10ca061c0c30c8d20ae20f83e08ed3252403044338ed2039c1f1801d08860d3a210c433106e1084415437f90ce0dfa47fc59f067523de05f864691eb0b2c06380eb11e922660c7826705e2226247ac2ed0a3a018246fc2ed0dfe01823cdc0cd05921e6c07d43fd81b60ff2459c2cd0a0921ee1f0818102e91cb623a87f08b6f11d43f5408981121fe2054c3eb07de118c23280a900761cb42b785b6807321ec100803910a521ee459844d10f522ce0528a6490f7029449d88b30b5521c638c884f8c5616aa110c22110511ebe0ce84ac8f3f041c0f947358dee16aa2a4c4cd078d117623f87ae814f15942a440a588ba02944ab80a68dd3209c03c86508a5b14b42c6430188fe132425f428b85160c02358c177037d0f362ae860f0bf50d1624586e8865306dc2fa422190360d1441f40a58442029410042fb88fe0f32110c0a500610666332819900c104a6191832905da088409482fa80f301e441345dd8f22073c3c644b7909e0b8c3fb4337833a237a129c6090d29087647f82d8834b0e542c6419784a6065c0f440ed83e201842f2821d095902e60658288814b029c22e80b9034a1f042438871082e02940a488f510f502e6053845d0f8202e435885dc814f03b422e857107d60d7405383ec81db12dc22e85f308ba0cdc39a80ec896f11743cf84b707d51e7e22e873513aa0c442f980ec8bbb1f0405281a58ace1f04243879f0bba1cd418881a4866f01fc19b48f5894a008239ac30f0e91180e0ad89a48bf3211c41f84ff10a510760da85f4814f17e41bf873500ba029a19bc60302921cd420e833713d523ce13588fa91d71424402426f803a007c13789f088971be406582c908960b2442d80210b6922f60c084f303a706040e984f68d7f15ac35f48bb836e0aec39289cc915b219c19b886a80f701ec01048a98ad613da3ddc4730f7501c603888049143249400b489187660edc25f407b873201ea119c23304621302447c8190a8a205a008c01110850eb61d883ad0e7d21ee43581610cba130201fc03d007e130a435c4c30e2212fa433c3b1075a12fa1dac4c1076a130a093c1270655219602281e88f530974433475b8eca1d6a3a5c74b0ef21ea443d48638e8e1ddc3d2887a8f27037c15e879314bd217e072872c908317544ed854f09fe229a3e2c7c510221f0e1fc87c28f8b0fd420087c48e6b107439a84168fcf066425647d187320d523c9c161054903ce1f480f28227044c2ea47838b7e171442b416d890205b23bfc90704f11dc600e801f04dd00e621d803886730c4c19c474585de1d123a7c2c50f2512861bd84a08a5709b43a742378ace14ac243863911de17ec2328161098e069411b84f7119e0e3c3a8476d9142)) (q (ReplayFast.packedGroup 6 0x1baa25bc9f504211116473889485ef167c36a8370832719ec17b8192878f12141e34193888a19ec0f8819d03260a1c2cf8371069212c20c9c67b033a11140f883df0962064c1e34277831209dc2cb825d0bda20242a28806843710ac31b415f8fee086c385862b02be1a1a231c30914bd057e2f4815f00ae1faa0afc16102bd086e3f985090eca107c212821b10f61fc2217c6c90e0e125c2e8833d10550abe157842e82e3118c0b8429f8e7e038c14f8489098d11ae2e684b70bf20ffc23544b7937e133c49289be831f063c0a140db86ba0d7c06d449b8a0e13fc431446b902e13fc40a430986120c2c00a41dd84ca0772234c72505411196268825708ab0e9c2c644478b4611aa21bc487028910ce13288f30b42122406243e982de067a1e3c4830189075e39783ea835f0dc4143413d8cd206ba081c1030932125c0c281d68147122424580a2827304e409e891e81cf053c3fd403b8076039c05640a9814a02a21e2c8a310810ee61b886528683169c1a0410984ca1c72062c0c50c8d039e084864681c7038c32340bd817a191a060c0c10c8d02ae05586468037006c073439b805a1f32192c9cf12950c8e306889c84231c4c4f88646828b05141088646843711d439887ee82570e6c19283230256086c030439988fe133403f83c6857b03244444297805609ce45d8908849b06041264159884a0562126c61d0cb613ba0fdc189049a1b3c3478894805b0d940168909058e00ac45d83c4805b2144016805303f509b601681fa84d7007c1ae88cc805b168c42688510b4e20240168161857a29ac430835f037a05440b0859f0f2506f637283e882c321841af8a6b02a21e4c32e826b04da0582077c80f0616130c077829f0af500b601686bb104d00b6428802d0b4e20245358436805b21442d38809103200b41af8861086500b6428844708aa169c404846507d20fbc07288510b4e202422384550b46213426984cb08ca0fa443083ef107a1f8c2cb8593002a06f41dc87f7031200b419e849b0d9e1a3c1398399052e22dc25b439990a2111c22a83990b410fa643e83e9125111961cc8151002a08fc479816088ab169c40480e307de12ec407852a888f21442d388090b4621342da82bd086f2064219c4010f99104e2cf89b50731101e06e85ee87f708cc38543dd8b3e09a61338268855308ec15443c5832e209a15dc2bb0a090e66244848b0c8d0aa615487c4855b0d744f542a988761cf415483e282430ab40528120871f0fd4409437787ea1ffa038c5930b4e1ffc404807110190dae2d3894286af0f1424c434f82fe22321a0c2ff0d190cce2de893e865f15b42b7801484d30994134887d05010cae1b587a6863b113c41040e191ae20b2056c0ad0c8d00ee070803a862f28b41fc8800855b17242e58830847b08f4118858a852b188c3a28676852315143ab42818eba12fa122c267048906ae16281aa84970d7422e412785e219dc2988585024e27a2122c2690eb20ccc32341db8cae0ec427841d98ab2156c00a41d78c3e0d0443c41d584c20f7446141b589e20ec427a41a18ad2224a0cbc3f5103105c6232801482bf1efc20087ec82b3113c3a0412d88fe24842568399025904ce209815e825f109414889d6825312b4255819d0696018208fc7d30a8a1f2a078c21f034103be448886a817f113c3bf4077889e09e202ec0290e8d00f615f80ef017e00f43238267052900f61ae80ef017e004c03f805d086a1f4424382bf00ee15a407884c7036600f41bb88ff050101de03f8487057e01dc25f84c709a606d40eb8197002a056c1888619065501de077801300fe017421a87d109d615ac00a8487057e047c14088ff00ed047e2438244821f15ac00a40ef857e01fc02e88df071e10d400987d1057e03bc134828281e312fc0ea84c681df0afc2cd81290505017602e805b05de031c443854080ff0afc178807f049604bc0778525098a149c0ae80c7023e0a242cd86fb04d2191c0ac86090bae04cc07883210eaa052418b810f06f622a2078c24f03b607640b8814701e105661958325049e076c0ec846902e104be17882bf04ae185433b88bf02560fea077c2bf05e2004c0778609025e1e1c44382830b361b9c3e8826902b221f447f412f802601fc06381f10fa202fc44c864701de182415f824b025e21f419d838f11ea0fba0cbc1b503ae180c00a412f817e04bc36c831902c321f4263819702c1091613f85a0825f037c45c40ef857e01fc12582f1002604bc0778265036e22e43ea86fb055a03ac39281db065504be17880a500e60e6c223812f110e271a077c07f05e20afc12284cd138e19cc1cd88df00c20944195832301de056c18c8161064d092e2cf8489091623dc48a424580fe091410f819b0a760e6c339424585e20afc14480c70ce60e6c030825103d203bc19541e589820ed42ba407f802601fc0e9c2451149065e0a889b682e3121c00a88ad086d05662cf826704d2193203fc4d30c26231a01fc5451099004e009803907320e6c03f88fb007d050e268825703c101fe06283e6807f004c01c8399071e191c244807e80730afc51082ed0ed1004e15f859f04ce09a4009803f02b200e40a183490732101c46f80cb04fe07920a1c0390026056415f89a10a6e095c0a1839b07ce032c13f8864828700e40098159134214dc20382bf11be) (q (ReplayFast.packedGroup 6 0x1ed41fa84290f39041e2d586fd0c5a02ec0e0808b010e17740e681a910fe0dc4073c48706ba131c1f580e707dd03fe14d80cb05bd03a6065879c81771e6426583ff0f61028624087ae80d70dc401c4069812e299a004c0010e69000e10484bb04921a04352863f06de03fc2288410800307ac1388215000221542d1800500d2070410a81eb000221542d18445004e124c34d87070b7e0b8c12f86ef08ea175410683870c4e136432c86af0012000c0038165043901a6473870712bd002638385bf05c61754222869b024611840b2840b0005000622280270e0e11d42df82e30baa0e1c10684930176000400486270c9613e40f58119109a03a40bf821511ce097c10d87e509b208a413a86af07ae1012004c8e70239000647387070b7e0b8c2ea811d0e0e11d42df82e30baa0e1c222820d0b46009c249869b04be189c31b863b0cb2198433e80090382136435780010416000c003816505aa0b641818106800711143838475041a16fc17185d5070e124c013863b0cfa18dc33086270cb21a6c12f818d128e07cc050810700d604dc10140018b7e00040348003031a1bbc4a3879e817704640f580bb109a100c3e640bb8e0e11d427c844502fe216409c87070b7e0b8c2ea80bb085a08e205dc70708ea11ac26f81390b7e0b8c2ea8387088a083401384930d36239c12f83cf04ea0474313863b0c9619f420180ba82731c1c0f584750b7e0b8c2ea8387088a13e4013817f042a124c12f8a2508120784175821b0fca136412b82290d5e04e440582b310c904e622280270e0e11d42df82e30baa0e1c10684930c4e19640f5869b04e2090c0508107026a04e4149422992760acc0db8142843705fc0c48859107d082e222870708ea08342df82e30baa0e1c013849305ae086a0f0c1e109a21f920f0c189099220fa0b3c2b303c1046647382e312da046420487070b7e0b8c0f585d502ce168c512416782321a6c38382e3042a277c2df820b0baa11d41c384930856009c31d867d0452102c331825f04e21abc371816682331c1c2df82e303d608542e685770baa107c23a84f904e20e94371844504e2173438381eb042a15dc23a84f90a1216fc17185d5083e0e9410589df0d3604621d2c5a3127620d447084a1086d04661d281190e4608a40b2853f0cf10e96013870708ea14242df82e30baa0e1c10589df09261a6c12f86270c76136432c86630cfa1abc0c682290142059449742d78e0e16fc17185d5085611d41c384930d36097c1d283c48407080c09142298b7e0b8c12f82d70e4608a410143c589b21aba10ac0a50e0e16fc17185d5042a07ac5368a24874b102c1d281650e45085638384e483d708541e2870708ea11ac23d869b096a16fc17185d5083e07ac261850909ca20ba26cc20d0fbe059a0f5c60b0aae17f417e812303d622f41f0421588f6085438382e30a3512d625a847b842a11ea261c4e5106512fe16684d8842b08544738707132d0a4e1498278828b12040a243c585c61c1c23a84f911ce12fa10ac7070a9612d438382e30b9a11d427c84c309220d441e28827090e155430b821489871c1c171847509f2239c41184bf899611fc44044b58e0e173421089368927239c171825f13b2124a24fc4d10de5124e249879d0e0e24e2249c7070a95059e249816688f7029404bc8b3012d112e15285d08763099443f439b915e16020f8c0cd03e107860db81e086fb1f7436187f0864b03041f242f7803e123c14141db83b613d2154c70b09da12520cec0cb0339025e4fc80970476215a04bc02b13f2025c41682730ffa1fa41678905119221443848842850713c427a83b106f909de27e8324804312bc0b78a56802300440dc8011004216bc30689f880430bdc008802103730b3c2da411f858616d2010c5e904ee047a008c021050615140088021113e201c2d384d3126a06e2141c021073609de200888e804300442a1802112ba055635b817081f70d7425a83ae8043004440f823b1469004626580fb0552130c07d80a50996004442484d3102e14dc01086c702aa107c1f0847a82ab211405281550802047a0aac12107ea20942e8870b09da029442587e108961fd424a81b881f7132c36384d3093e212414187cb06ca0b3c41d88310fc2205c01581211096281c52c86b3089e1c2c382870f0c8222c436083f508de20940aa816104e603ec3fa80af04ed127e25f881d093e13ae1b289f6897f134c25f84eb0fb20d9425e44eb897e183426584eb08e6140a275c4bf099613ac40c8813102a24c438584ed048e02443f644eb897e132c0908401073613ac27f83650f9113fe212863103120d9404887be89d70d943e344bf897e130e2a282f6897f132c008847309a6048442887e9103e28643b686cb0c620cf40c4872710b628d2192c325131d12f620087bc8867204c1ecc4010f8d0aa621982a90a6e00841f083d888670294428881f0022212c23988b30fd20aa442b8121083e0f6431881890e4e112c51a43d9814a0aa43b640d188660342135c4cb04d50f4617187a886c3132c4d1407b890e16841b8826906f60d7403d88fe863f155427842b58b82151428741bd856a218453583b3061206f20e5c3d907a2072a17bc31f07350a0e2008816833b0bdc0ce836107ca0a0c1a4837085ef0a1417b8288897715e42c08209044e188205dc0bb000e) (ReplayFast.packedGroup 6 0x91a0e3c7290fe206bc3ee896f106e06c40c6882f046e07ec41841b183621d7c41941b1831a20bc0d888370a12025c0d787dd038e1fc41be82a90e59071e40981af00560e3c410827307b106c62bb838f1042184c2148831002223940d787dd031a20bc3f881a3102506be0298432834f0c14103418d8996226c3068097097e16d416182b70319068e27d834d048d063640185a706f9043630486b711de1e5c08685fe806b14a401a411783de07b408b416d830609e20b2c1d707d904e6065867b0bb604e20a6c70108860f8a0a2c265055d04e616286fe826f121c2b484f6801f175c00784c4826b11342278959106904b602d852d04321992095c55d05f5048e1898314824303341e3838500c1047e0c986f8819f053c067411d867205c201fc011007e211a08cc8cb04f500ce02a84f08043110c33d86710a6a1782001c0330042000a08bc02100660caa081c0210066040a011c0210066008a087c02100661542083c03300420c1a07fc021006608aa07ec0210066290a02cc03300420162074c0330c490036019800c818f00cc30d40bb8066008443440b780660084321409f804221e204ec0210c65023623585d08117200418e8278810b056c06e80f480df0084019869b0b460984437827905fe12cc223813b07460164037809f013a19f4357824305b608143a6403785aa0b6c08b8134806b185416984c90ce20eac2f382550cf500ce019877d07fe1dba019c0851216184c01986170ef500ce01988b30ec500ce3c0808b038218343c2876f0056138c3b080330eea101c01b803501fa043a01bc5b901161ddc28485770ef2004452684730f761b7c21787728067022c3bb850913ae0fd438587730cde09cc0198766806b05843b5860d0f0a00dc01a83fb090e1e042dc808b0eee14242bb85d10e62107c3b9824d07c1022e46482cf010b138c3b0407385862322033c2bf09ae066c12b81e90d720bbc33284830f5623dc02240658b7e172c41b406392622052026c1710bed00860d887b1004222cc3c6404b83260f9c1a5834905f206ba024c2b30299010e13282f1115500860e380210f1210043cc4021859e013c3d680430f22012c033804d00ca012403180210e96232405b40438096019c02680650092018c010874b038203fc02187b105920a5c02787990f3a02143d6404381fe0b0402182650f2a012c033804d00ca012403180210e96070404687b505e2022c17e82ff0f7201cc304812b0bc102362d180ff0042010c090825b0096019c02680650092018c3a580bb020e16ac3d6817f0dee1b24383808d10b2218c24d811f08e6125c4a386af05ba0f540748288811b16ac37b87070b46019c0328063009a012402584f90896174c16e82890196031c3ce853910c611cc0e5408b8b46022c04682f10232178427c8295023a1eb208cc6090c2a1ee43d68545024503fe02182650f2a012c033804d00ca012403180210e96046407f87b50c261ec42d186090c2a1ee43d6854505fe048e28a8991045d03fe08c804304ca1e540258067009a0194024806300421d2c045808d01fe1ca43d6801109fa15f436e88b110de18343dc411991ca03fe48e8788810b242c04586130f6a10b413b4043808605fc01080850f6204643d6801101fe0f6a08cc0850ebe1ec2042c085008503fe317822e8177022c04684fd0239010e02181c6816f019c0328063009a01240258863039e23c41234043816e1ed44b787ad0042010c3c8804b00ce0134032804900c61d2c09686e109da091c4bc87a4816f008402187910096019c02680650092018c3a580b70ebe0084045808d0f5a0044091857c816f019c0328063009a012427c849b08fe02da021c0bb0f62010c1618284808702ec3d881c101fe010c09b81190f3104de05d87b105e2163a096c577002208ba07fc02101761ec40258067009a019402480630e96022c04682c90196013c3cc879d0f5a00442bf86e109da0b443d284cb025902ee07f80ba823f012c033804d00ca0124031874b0b76021a05dc02101761ed417882868177012c033804d00ca0124031874b0b7616ac37b8707050e0b744a385d313be1e9427c88590f59021e235844a804302ec010811f038d02160bf8106804302143da808b00ce0194031804d0092023402580870f5a008443185090b0202143da87910247124c36f411d873616aa010c0870f5a00843c880850f6a02ec243808b011a12b427c80010dbe1602043c021010e1c7c3d240878f2202143da811d0352021c249866c810f062404580870391047605d82e080431e4424381c100ce0194031804d0092012c0bf86c50042218c0d181a702de087c08e831f0f59047604287b50176121c045808d0a12041c09187b080430704362879101760474010816d0f5900863c881c10d8a04740bf80850f6a02ec243808b011a041c3d88361004213e4091c4c10a8615f40f586de823b12a40e0811d014a01a443b8145121a1e5208ec48703b5041e2d5872107b5021605d80850f62173c21482cf0f3a0fe43c44085820e1eb405d84870116021c2d586fd0c2218b411780850399041e4b787b10176022c04385ab0dfa18b40e681a905c102ee0e081070f621e6401580bb126a04661fa84010f3a1e6c3c440bb8382041c3d8879900960134031806500ce012405d88630f22177433688e70dda)))) (q (q (ReplayFast.packedGroup 6 0x1ba0ddc48b037611a2001c0030b01008e2e38022827b15c409e41cd8b3e07320fbc409089107d6204838082ef106c0bb41f3882a05da0f7c41702ed07b621c817683d710f40bb41e3888205da085c10b02ed078621d817683bb0dcc0bb41db887e05da0ebc45f02ed074e1bc8176824f116c0bb402786f605da012c37502ed000e01380028047009401140fb8b8e03ea081c583024d00a60148102825f16f409740fd85ca03f20e7c1150c9d066626b81988097064c025413d810204f201dc5eb0075073623f83448397122435e40938b4e024a0e4c2ab03b9071e2cf824483630e2c19a4197857e237a0c3c4871151037e15c80de8143148c050416d88fe152203ac075012d059620c817681bf037c00ec1b70b3a0a9c2cf85eb06ba1af40c383f2802f115c00e40118022005a09ac01102690436008810c82c700441144161802218a2044c0110111057e008822082ab00442fc41158022236a068c01112750306008892c817b00440b140ad802227b2052c0110fc902660088752812f004442340918022202a045c011109901ee008885280f3004440d4071802220a2037c0110ff1019600887ce80c7004441f405380221372028c1e305960112027c0110401006e00d8064803b02f4056401b814a1e0a008c01d00220b0c2da80c111920b1c00d402d85e2064c2f14011803a0b0c02787c504761f14016805100e2018c411850900f200740e38365012e058404c8757002201ec37889070115007600e805304761f12029c01d00a6034400e805100c6209c3f7806f012e0c6c3ed85a70132059408a406f81a2007405288d500de015c028842100c61fbc04881c901b101be30680a5056e0c342d8863912fa01bc02b805080df034400e81c70b9a01ba068c9bb003a25bc02880630c2e1fbc04b8a3d056e0732039c3571299007600e805110ce227c04c81b100af05540cb401d80ae1d7c06880a502ee0d9411b8323003a11ac0088739015e01cc199890081a3025c02b80730ebe22cc00285a7013205840af826d01a214040b2c3510a120aa2068c4bd00e5015e265889b0c1a025c46488d3056e015c04c407380e6204403180510c26242c3e1409180a2018c351407380e618344748073129e0b343ec8237102e18342d78091103203440aa816481a31fb4028850d084501ce0e7809702da0b0c2da807309a6072c00dc0d10035073e04b816d058616d42d38099099621b4068416d8fda073c309861700a220640b685b506d6026426582bb102a1c243ec416d8fda073c309805100021c5c349816d14b5073e3f6889d0b66073604c82cd1219072e1b280c10009071e2d485cb0b8a071a0e4c4cb08fe09ac1a7405380a61f120e3c177014a0162073c48710fe020c1ae887501cd06b60d68818822f02940bb40cf87d6033c1f740fb89d2045c273401b81f6006a0dcc48704d221fa0d8c057012d05a6000869280df1b1c21080630dd1016604b885480970f9c025834b09520a72003c5a311c60984037800700b100de0b48036832f182435b81968343121c0db81a10612249c46885eb01ca1fec35e40218c1200843048882835f115427741718c1e0f340b885650d59065e2ff831111da0052099c26505560424462832101ca04ca0c6c2ab04ca0a820c3c23f02a20edc00a409f8a22027a0a0c2ab04ca0c241908133028207720bdc187016d00be0178263051905de409818d07fe20d2053c607014e05c42ec8563024505d615f817481db0dc4108409993f6242c0dc85ad0a0a242c04c87eb0c2e20241b281b90b5a22dc40687d70996201428486a7055216da04cc0990183014c14b409986ee2002005c00b07c60f8406080c9069612140764023881e103404c836d06ce008a0bac19b0f1612bc1b88349058e074a0a7c2cb0da504fe1ce83a10ca1018e09f836500c505361af829f07e5018e03183cf02c21f12031c063079e01c626581b90f89018e04b814d031a113c2e68783085a018c0388705116209e41bb40718c2e133c359808d09f2136c2aa82e10b1208f41d381bf02ee13ca031c097089e17343c1807100c617c41fa82ff0ffd018e38b8707032e0fd4031414d812e0f3c0a6814f0e5201ec008886f06ed053e1e78299012e17343c1814f00e2250c1bb854b0e1619041e881b90f45053e04b84db009e00142d38316829b0f3c04b85cd0f0610b438b8707096a023403d87eb0eb6169c26d800480f70b1c03d40fd85ce03f209fc3cf0f890146028813f1465006e1f583ef029e006a09fc05302c2203414b813f00ae215a0a3c2350d61006e00d863d077104fe275881c827b007c1ad87a081d7099c39540e981d204f205cc2c10171005e041893a801f1a541298429001e051c00b80051276020c49d835d10c1005e0a380170bca0f841f18671068e0e2c06084f502f6168200bc2cb028e005c12986950cf6110c09f85db04a205341ef80c102ea06bc00a8467119e135428e875101d60fc20d7c603061609ba0bac35913a1053616583e5010a0534198886104dd053622b828303ea005423b83ec828f1204246848f01820534192401788760af40ba801706ea19c203fc2f100fe179209fc4430cf610ec0fb82f681f304fc0a380f8831b06c40c688370c0a1ad40b88164831b06c411b81b1031a02443f8418d838e20c4419818d105e14240d787dd1282) (q (ReplayFast.packedGroup 6 0x2dc0c640558076002c02182f100a900ee00c800b0181007600c810c8017020c005801d00ae03440d0803a8107007412b808300e71344055400b803a168c03185930116015c00580d100b2010c0d0803f02fe0044023c07300f1007600e8257017a011c29484d70d3a185429483ab07261cca05ec61505e21a2c45f4047803a19d40188046811f185405e4047803a095c26880ab008e015c30a806300de0164038815f0022025c0b0809104ba1704067811d021208141d3856105fe023c1e18148817b081c2988677029a246a055c2b301be01140f3408f89a219fc0ea86cd035212740bf8034808f18542aa8519093d007600e8399008d01de00c8063011601e4051894d026a1b7c1b186350569011e0478019008e025c00e810d00b201dc051c0630116217403c4077889e01da047c019008e00440b0810d0116018c02c803f00e21c0c03c4047803a023c3a781a1008d007602b800b801e006402c801d001600ec08a400b803a003c01d808f003a003c26680a30262002c29a853c81470074022847f099a00640458079077a024402c800f007e025c008806f030e028c0f08979020a1c6c308857d048205e43b880ab06fe05da051c01900ca022c03c83bd012209740e0803f012e004404c844f12b61c6438b871b05fe0a4c32089650c6a128c30888c301aa035c1b4857d044a03ec0b580e8803b006402c800f007e025c045806303220064031800f02c2070402c80970b8200fc008808b01e2045405e82b301be007403c804500e625340bf86e10dbe077c276863504a2093c4e484e70cf607f419e836301860f9c2f580e3014605f2078c01900b2003c04b801900c6022c03c885d089a113c0b940e1825a01e2067c20300e1003e007808f809e006602b801880ab0aac1328055011d01fe24384b680ef078403f404785e20afc20989f50b4200de076802586ba033a00cca65006e02b400c811f0061006601880e1006e011c0f0807708f219c41a58025003103860188919015a037c01b807710e2071205dc30901c9012e0c982f10096179203bc51f027900de03b82f1006e02b40a28030816f08c412c405580aa118a047c2ab04ca015418481410562096202ac48700aa06d409b80f080ef02b401b85a3036d00de0d28a71006201dc056803705e202e40bf808f0e3213b41ff8075035a2542047c1cf089e011a03bc0ad006e00c40dc8695027201fa01bc5ab0dea22c401b81cf089e011c1fb80e0806f003c1e985a3000a16ac39c8077038217142d586f70dea1a44458869b0b46023c0d3813b017602dc32a8667006d01de37a88b100ed003e00780ac83a3168402983dc806f171404984b304c20bfc01b40e181c2209a0e4c0271289071622781ce81c3168c438882501c214520dfc1bb01e106e602981b8836f037c002419180e21eec03c403b88fe13341948191047e00ea0d2c3ff1031067e2858342826f0eb409b404b83e2012a0cac6f9015904f609e81e3069619ec45a4187804214cc1a5813d018105ce0f081c503e505be0e981f282b7243c1f541518d5207bc144414b82ee07cc0a589ac8293056c12b8591075623741c98151029205920a9c46509dd053e013848d09dd050e000874282570464012875902ee07cc0a5812a827b11fc4cd4119890e15a408c413183c6133433d800a823b095c33b8615023904b61de8290825700540fc8186824b253403c41238ae6107208ec2f5029d04660e984ee81f311fc48940dd81ba056c2e180f903ae054a084c61504ae1a7429786770ce2053a072c2b110be0a8a061c4891289020e0b880d0802f216c1a4837110b61be41cb81f7026204940ca801680230474031847f0022016427c80830186132442c812b0aba0c0407283a907290396096858d03a20fa2061c01100b20804086807a81070474031847f0022016408b84f904e204240618201010601ec1b8813d01ca12c413e85e506ba0cec1c681f481cb0d2402740c382da11fc2648859025615740ca85a5037e048c0d24083823a25e40314051850221ac07281c880230044027403b836e079201ac25700a2050a008c11d00c613e4008807b040201ec23f82d3099200d408c806b04ae0664041806f0186000438b84c9010611fc489828f072a00542c6803b0a8621bc048411990b2132423f85e9023206540b9816f000a03441da8873114104662f484c9006a0464264847f006a0344140845d000904662f58978810712144de403589060d242554011812e170408e806309f2076c01a803f0022020a00fc20b01590046227806308fe179416e82f105e619c4037834b095612c4266817f033e007c2f483e7002202bc08c85ec810700d4045847f0bca0b74178867100de0d2c1f384b1015e07bc0bf81dd0106024408c810483b70474031820d03b60192106c67b032601bc2f484f903c60294361820b837a03420f1c47f099a1f9a0edc40100f105360f181db00c1047608e814c8413075c0938014840f17842ef81db0ce1058e0bf818902c60292102c615093d080e1fc806482ab185444b414d8922080c0aa867500e1011e0f0814d03de011c1f041ef83e623040bb40478706263402381ee829b07841f1411d87ea01e2084c1fb023a042405641238ae20c041d98600823b048c2b8811d0299080e04b808b09f6018a100c09709fa022a0fdc7ed07fe) (ReplayFast.packedGroup 6 0xa447e8036801b00b40d080078b561bd434888b1000a137c2d18069002e003401280070e7603fa016c005005a13e41a9402d87121554000848711fa0ec427880ed028e072a012c0491011007e0008371004e007c177814a800b000401d85a3022e16ac37a86f70e0e009427c846d083e011c3e8801b06e2010402988b100d200b41558005054606ec0714041822e011c0d08040808f000400981b8804b000401d8487004a0742016c5ab0dea1bdc38385a3008100962438025005a0132020c0690082011c23688eb101101360008487075d00b60e481b106a90096000802d090e000c01785a1004a01aa025c0010aaa121c00981528093098417f80b100ee01fa020c047013d00ee0008555090e039c4fa80ed03960ab401384d1028e222a01ac14711f100be243805f03da04aa016c0010556099408c80ba8053000406586f910b6021420f8397011a1c0419780aa804711ac1a9401f8002009c0a8401580020d2c1a484a70029006607e81071245005e39b80ff1011001e37a869111621bdc17f800710dd00561b880c51255002600082c10339001617e830908e211340b740038002032c37c81eb03da065a000c009009e00140048057000200541008097000601bc04480170b2a006200ec40100c9006602b8117084a03644eb87050d4202b4057811700ae10941f283e3009a0d2c091830f0e9202d4052844d0222008a00bc009000600640488001022e001402b8015040201e44eb870d0c221c2c4b2806f084a022c04480d9015e02b41f283e3009a0d2c09180b51296029401588850386005a00cc28b00010056004804f0012000c000811700ae10940378015015e0a2c13780ad08fe168408b83e507c601341a58123061e1d2405a80a900560574079401781a624f2000c01f00120304004800100de016402b80490122050c02b85430bea06a40b48092802b097c171811a801b0c0c006400582e2007c002802d002a01640378057003a00a200ac02d002a0164002805700e210b4001802f00221cc4385896504ae01bc02b8003099203640bf8167002d005601680050006095c00c801100060b4c23f819903d6015c2648913051e082400a810b02ca26341f380af011100b6002802d006100be12b8018805b000c264847f05a600b40cc4019899211fc2aa8018805b02b40ad82cb02ba032406d80f4804307ac03040198a2e06ba00bc0190069003622c84708007005c00480570002045c21280630106000c046870b09da000c00885930019000e2ca859300ae045c03784df02e2022c28489310e161c342768611092a008403c850912621c2c27684990e0a1a843868611084a01ec4a6894b044e000a010c425073e02cc09740178012015c031806f002e022c2848001022e24c438580210e1a18442768705013200bc04b802d048e1c541e583c9030a031c3408079129a252c2a38248805f00240378001002e137c02b80630116142408b89310e1600842f480790e1224c438686110a12252c4a68227077a1c3c36087050d42109412486810d0a1b5c32f855300da0e7c059840100aa11bc080815680070ef40cf833f0005005e0b88000801b125c19e805700960222000c00900c6003403780570116142402c835100021c2438586930dbe1c5c05284ed002e068401f8124802f016402b850901a2024423e820f005d003600480170022025c0b0800900b201bc03180570132020c1e7808904be0b8c23a86490e16058c0c284ed00e600144e4809b065a0074006864500530d0404840178012018c02c806f00ae00041718693002e19240b1800509a2007417080198032024200bc00900ae01bc000866d00f2018c2bb80590a26005c05280050312082c03280290081005e12b84d10075003e00780a68017002c00b40b5801607da003c00f000d02ce007813e811b003c0464003801e000a043c00f010d02c600784468157002c12640a38016245a04fc00b09c1023e005854e80fb002c03e407f801e043a03dc00f0db501de007813a80e7003c3554057801601ea02ac00f082100a6005800f00f601bc171809900aa015c2e980890c921c2c058818b09da00a202bc513013d015600782e304be10c405a8112808301040554009801207ea025c0af07c9011e34888b105fe060c23840098012010a017c00f05fe024c471802f02f5010e0058a4a807713e4116846a805b003c0b083c080430ba40c583ba803b095c039401b804e030a00cc1a90125003e00d800b803202dc005801d01a209944bc800b003202dc00e80d1008605fc13285a300b2022c2c9806300fe004401f804680170064005800f0042007a007c0190b46013a005c0190b4601bc031800b014a015c02c80b70116003c01f8097034601e200cc0550106006433a804b001606e200cc055010602cc01d8077005a185400c808b0122004404b80e100b101de04180b30146023c00c808b0022025c02c854500ed02ce33a801c814702cc04b8059089e028c05bc675010502ce0418675003102ae34180b2810700c402740558106043402a40a788a615344884083803205c402a403b8076020c311803b01060aac02182650016055408181be810700ec05380558016001201dc03b1352015201dc019021a00ea02ac0570032018c005805900760bc4021817f00aa00fc008809702c2254c4d982fd0266))) (q (ReplayFast.packedGroup 5 0x18a001c117000a0034003800b00b2000c07080908007000400280030022016401f800500160154003833300f100460208021024e17ca007c70b09da0b4403c400d800201d2005c00100aa000c002820080030014008800b00f20fd4200807100020192005c00d0022002c4bc805f00ce006c01384a500ba016c03e814a801b0044243800d0a4210d4023803d03d601bc00740118006002c029800b00ce21fa005c0030022001402780030016159c24380ab0027010c056400b8006002c008c01500a1002e002800b00c601640088091000e015405f89308023000c00b400b810600d40168013003e0114017803d007201ac0308037029e094402484b903d1001e00180050115000e002804f0006132400582d3008e01bc07c8006800702b40b8800500aa06f4048803100760164001804d0022109422782790e2e1c1c3d9896b011a13e416e8555006601b2008c005000606f40488059007600c40428019005603dc039856103520ff2001c00500aa01640de80910062134412b80230096004c008800302b2150c01280288033015401d8031003200ac07b870b01a608ca02ac00500ad002e01e80690a720152000c00b000101ce47e800080df03ac000406d81720002035c06b000101a61e3800080cf0f74000405f86e2000202ec1c70001015609480008027004c000405182da000201cc039000101360e6800080930c9c000404785da0002021c85b000101061558000807b0334000403b8196000201bc27f000100d615f800080630b04000402d8002032c00fc0010026121c0178039032e07ac00f402980020bb412b858d012a020418c81ff120605741118060804b000401282ad0b1a03141c9839107cd00962af83bf0b19008e00081b3031d0086000826501750066000802b00121be442d874501ba107c0f681810e02018404681d9042d005e0008265002e06840294005800a010a00ac001086a0bbc23f84cd007a05d2002c031000a0024056400f800210d406683e7069203b2006c001005e0034007866b0029003e0008337024200841f3400d800211fc25580a1038e25e2003c001000e132423f824b00a1001e00084c908fe05b40ba819b00ce06ac29c4005800a003408b4005800a001c043846b0b561bdc383859905ca0b9c364805d0dea22c42d180a3114e023c2398213001e11f400c809c801b00140114007854a0004002808d083e0652002c001005a16ac37b8707000a121c006805307ba005c0038567098200d44eb4007800200b4006805307ba001c00bc001090e0aac0dd80ef118a0394071856905590036018800103420afc01684870b561bdc383800d0b42) (q (ReplayFast.packedGroup 1 0x2400e40018002001c002805500060034005807100c6109c007808c80170014006800b00221c2c276806313920cf40094011800a001c02a80031262) (ReplayFast.packedGroup 0 0x20c00280790002))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok2476860 : (runProg 6 (evenMask 217) (s2476860,get4 s2476860 0) p2476860).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit123444.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H3_R1_H3_R1_H2_R1_H3_R1_H2_R1_H1_R1_H1_R1_H1_R1_H3_R1_H3_R1.H2 := by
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
  have Z115 := (m.upC 2 1 [3, 0, 6] (by decide))
  have Z125 := (m.upC 2 1 [0, 6, 10] (by decide))
  have Z126 := (m.upC 2 1 [0, 6, 18] (by decide))
  have Z127 := (m.upC 2 1 [0, 6, 34] (by decide))
  have Z161 := (m.upC 3 0 [11, 19, 35] (by decide))
  have Z188 := (m.lowC 3 1 [2, 1, 7, 11, 19] (by decide))
  have Z189 := (m.lowC 3 1 [2, 1, 7, 11, 35] (by decide))
  have Z190 := (m.lowC 3 1 [2, 1, 7, 19, 35] (by decide))
  have Z247 := (m.pinC 5 0 (by decide))
  have Z248 := (m.pinC 5 1 (by decide))
  have Z255 := (m.upC 5 0 [7, 13] (by decide))
  have Z256 := (m.upC 5 0 [7, 21] (by decide))
  have Z257 := (m.upC 5 0 [7, 37] (by decide))
  have Z261 := (m.upC 5 0 [13, 21] (by decide))
  have Z264 := (m.lowC 5 0 [4, 7, 1, 13, 21, 37] (by decide))
  have Z271 := (m.upC 5 1 [7, 13] (by decide))
  have Z272 := (m.upC 5 1 [7, 21] (by decide))
  have Z273 := (m.upC 5 1 [7, 37] (by decide))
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
  have Z370 := (m.upC 8 0 [9, 10, 0] (by decide))
  have Z373 := (m.upC 8 0 [9, 12, 0] (by decide))
  have Z377 := (m.upC 8 0 [9, 0, 40] (by decide))
  have Z379 := (m.upC 8 0 [10, 12, 0] (by decide))
  have Z383 := (m.upC 8 0 [10, 0, 40] (by decide))
  have Z386 := (m.upC 8 0 [12, 0, 40] (by decide))
  have Z396 := (m.upC 8 1 [9, 10, 0] (by decide))
  have Z399 := (m.upC 8 1 [9, 12, 0] (by decide))
  have Z405 := (m.upC 8 1 [10, 12, 0] (by decide))
  have Z408 := (m.upC 8 1 [10, 0, 24] (by decide))
  have Z411 := (m.upC 8 1 [12, 0, 24] (by decide))
  have Z417 := (m.lowC 8 1 [9, 10, 12, 24, 40] (by decide))
  have Z421 := (m.sepC 9 (by decide))
  have Z424 := (m.upC 9 0 [8, 11, 25] (by decide))
  have Z431 := (m.upC 9 0 [8, 25, 41] (by decide))
  have Z433 := (m.upC 9 0 [11, 13, 25] (by decide))
  have Z437 := (m.upC 9 0 [11, 25, 41] (by decide))
  have Z440 := (m.upC 9 0 [13, 25, 41] (by decide))
  have Z443 := (m.lowC 9 0 [8, 11, 13, 1, 41] (by decide))
  have Z448 := (m.upC 9 1 [8, 11, 13] (by decide))
  have Z450 := (m.upC 9 1 [8, 11, 25] (by decide))
  have Z451 := (m.upC 9 1 [8, 11, 41] (by decide))
  have Z454 := (m.upC 9 1 [8, 13, 41] (by decide))
  have Z457 := (m.upC 9 1 [8, 25, 41] (by decide))
  have Z459 := (m.upC 9 1 [11, 13, 25] (by decide))
  have Z460 := (m.upC 9 1 [11, 13, 41] (by decide))
  have Z463 := (m.upC 9 1 [11, 25, 41] (by decide))
  have Z466 := (m.upC 9 1 [13, 25, 41] (by decide))
  have Z468 := (m.lowC 9 1 [8, 11, 13, 1, 25] (by decide))
  have Z469 := (m.lowC 9 1 [8, 11, 13, 1, 41] (by decide))
  have Z474 := (m.sepC 10 (by decide))
  have Z477 := (m.upC 10 0 [11, 8, 26] (by decide))
  have Z480 := (m.upC 10 0 [11, 14, 26] (by decide))
  have Z496 := (m.lowC 10 0 [11, 8, 14, 2, 42] (by decide))
  have Z504 := (m.upC 10 1 [11, 8, 42] (by decide))
  have Z507 := (m.upC 10 1 [11, 14, 42] (by decide))
  have Z510 := (m.upC 10 1 [11, 26, 42] (by decide))
  have Z512 := (m.upC 10 1 [8, 14, 26] (by decide))
  have Z516 := (m.upC 10 1 [8, 26, 42] (by decide))
  have Z519 := (m.upC 10 1 [14, 26, 42] (by decide))
  have Z521 := (m.lowC 10 1 [11, 8, 14, 2, 26] (by decide))
  have Z527 := (m.sepC 11 (by decide))
  have Z554 := (m.upC 11 1 [10, 9, 15] (by decide))
  have Z556 := (m.upC 11 1 [10, 9, 27] (by decide))
  have Z564 := (m.upC 11 1 [9, 15, 3] (by decide))
  have Z574 := (m.lowC 11 1 [10, 9, 15, 3, 27] (by decide))
  have Z575 := (m.lowC 11 1 [10, 9, 15, 3, 43] (by decide))
  have Z576 := (m.lowC 11 1 [10, 9, 15, 27, 43] (by decide))
  have Z577 := (m.lowC 11 1 [10, 9, 3, 27, 43] (by decide))
  have Z578 := (m.lowC 11 1 [10, 15, 3, 27, 43] (by decide))
  have Z579 := (m.lowC 11 1 [9, 15, 3, 27, 43] (by decide))
  have Z580 := (m.sepC 12 (by decide))
  have Z584 := (m.upC 12 0 [13, 14, 44] (by decide))
  have Z590 := (m.upC 12 0 [13, 28, 44] (by decide))
  have Z596 := (m.upC 12 0 [14, 28, 44] (by decide))
  have Z599 := (m.upC 12 0 [8, 28, 44] (by decide))
  have Z602 := (m.lowC 12 0 [13, 14, 8, 4, 44] (by decide))
  have Z607 := (m.upC 12 1 [13, 14, 8] (by decide))
  have Z610 := (m.upC 12 1 [13, 14, 44] (by decide))
  have Z627 := (m.lowC 12 1 [13, 14, 8, 4, 28] (by decide))
  have Z632 := (m.lowC 12 1 [14, 8, 4, 28, 44] (by decide))
  have Z633 := (m.sepC 13 (by decide))
  have Z635 := (m.upC 13 0 [12, 15, 5] (by decide))
  have Z638 := (m.upC 13 0 [12, 9, 5] (by decide))
  have Z641 := (m.upC 13 0 [12, 5, 29] (by decide))
  have Z642 := (m.upC 13 0 [12, 5, 45] (by decide))
  have Z644 := (m.upC 13 0 [15, 9, 5] (by decide))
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
  have Z697 := (m.upC 14 0 [12, 10, 6] (by decide))
  have Z700 := (m.upC 14 0 [12, 6, 30] (by decide))
  have Z701 := (m.upC 14 0 [12, 6, 46] (by decide))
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
  have Z760 := (m.lowC 15 0 [14, 13, 11, 7, 31] (by decide))
  have Z768 := (m.upC 15 1 [14, 13, 31] (by decide))
  have Z771 := (m.upC 15 1 [14, 11, 31] (by decide))
  have Z777 := (m.upC 15 1 [13, 11, 31] (by decide))
  have Z787 := (m.lowC 15 1 [14, 13, 11, 7, 47] (by decide))
  have Z792 := (m.sepC 16 (by decide))
  have Z795 := (m.upC 16 0 [17, 18, 0] (by decide))
  have Z798 := (m.upC 16 0 [17, 20, 0] (by decide))
  have Z802 := (m.upC 16 0 [17, 0, 48] (by decide))
  have Z804 := (m.upC 16 0 [18, 20, 0] (by decide))
  have Z808 := (m.upC 16 0 [18, 0, 48] (by decide))
  have Z811 := (m.upC 16 0 [20, 0, 48] (by decide))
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
  have Z849 := (m.upC 17 0 [16, 19, 49] (by decide))
  have Z854 := (m.upC 17 0 [16, 25, 49] (by decide))
  have Z856 := (m.upC 17 0 [19, 21, 25] (by decide))
  have Z860 := (m.upC 17 0 [19, 25, 49] (by decide))
  have Z863 := (m.upC 17 0 [21, 25, 49] (by decide))
  have Z868 := (m.lowC 17 0 [16, 19, 21, 1, 49] (by decide))
  have Z873 := (m.upC 17 1 [16, 19, 25] (by decide))
  have Z875 := (m.upC 17 1 [16, 19, 49] (by decide))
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
  have Z903 := (m.upC 18 0 [19, 22, 26] (by decide))
  have Z921 := (m.lowC 18 0 [19, 16, 22, 2, 50] (by decide))
  have Z924 := (m.lowC 18 0 [16, 22, 26, 2, 50] (by decide))
  have Z928 := (m.upC 18 1 [19, 16, 50] (by decide))
  have Z931 := (m.upC 18 1 [19, 22, 50] (by decide))
  have Z933 := (m.upC 18 1 [19, 26, 50] (by decide))
  have Z937 := (m.upC 18 1 [16, 22, 50] (by decide))
  have Z939 := (m.upC 18 1 [16, 26, 50] (by decide))
  have Z942 := (m.upC 18 1 [22, 26, 50] (by decide))
  have Z945 := (m.lowC 18 1 [19, 16, 22, 26, 2] (by decide))
  have Z951 := (m.sepC 19 (by decide))
  have Z952 := (m.upC 19 0 [18, 17, 23] (by decide))
  have Z954 := (m.upC 19 0 [18, 17, 3] (by decide))
  have Z973 := (m.lowC 19 0 [18, 17, 23, 27, 51] (by decide))
  have Z974 := (m.lowC 19 0 [18, 17, 23, 3, 51] (by decide))
  have Z975 := (m.lowC 19 0 [18, 17, 27, 3, 51] (by decide))
  have Z976 := (m.lowC 19 0 [18, 23, 27, 3, 51] (by decide))
  have Z977 := (m.lowC 19 0 [17, 23, 27, 3, 51] (by decide))
  have Z978 := (m.upC 19 1 [18, 17, 23] (by decide))
  have Z979 := (m.upC 19 1 [18, 17, 27] (by decide))
  have Z981 := (m.upC 19 1 [18, 17, 51] (by decide))
  have Z984 := (m.upC 19 1 [18, 23, 51] (by decide))
  have Z989 := (m.upC 19 1 [17, 23, 3] (by decide))
  have Z990 := (m.upC 19 1 [17, 23, 51] (by decide))
  have Z995 := (m.upC 19 1 [23, 27, 51] (by decide))
  have Z998 := (m.lowC 19 1 [18, 17, 23, 27, 3] (by decide))
  have Z999 := (m.lowC 19 1 [18, 17, 23, 27, 51] (by decide))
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
  have Z1056 := (m.lowC 20 1 [22, 16, 28, 4, 52] (by decide))
  have Z1057 := (m.sepC 21 (by decide))
  have Z1063 := (m.upC 21 0 [20, 17, 5] (by decide))
  have Z1065 := (m.upC 21 0 [20, 29, 5] (by decide))
  have Z1067 := (m.upC 21 0 [20, 5, 53] (by decide))
  have Z1069 := (m.upC 21 0 [23, 17, 5] (by decide))
  have Z1073 := (m.upC 21 0 [23, 5, 53] (by decide))
  have Z1076 := (m.upC 21 0 [17, 5, 53] (by decide))
  have Z1079 := (m.lowC 21 0 [20, 23, 17, 29, 53] (by decide))
  have Z1086 := (m.upC 21 1 [20, 23, 5] (by decide))
  have Z1089 := (m.upC 21 1 [20, 17, 5] (by decide))
  have Z1091 := (m.upC 21 1 [20, 29, 5] (by decide))
  have Z1093 := (m.upC 21 1 [20, 5, 53] (by decide))
  have Z1095 := (m.upC 21 1 [23, 17, 5] (by decide))
  have Z1099 := (m.upC 21 1 [23, 5, 53] (by decide))
  have Z1100 := (m.upC 21 1 [17, 29, 5] (by decide))
  have Z1102 := (m.upC 21 1 [17, 5, 53] (by decide))
  have Z1103 := (m.upC 21 1 [29, 5, 53] (by decide))
  have Z1105 := (m.lowC 21 1 [20, 23, 17, 29, 53] (by decide))
  have Z1116 := (m.upC 22 0 [23, 18, 6] (by decide))
  have Z1120 := (m.upC 22 0 [23, 6, 54] (by decide))
  have Z1124 := (m.upC 22 0 [20, 30, 6] (by decide))
  have Z1126 := (m.upC 22 0 [20, 6, 54] (by decide))
  have Z1129 := (m.upC 22 0 [18, 6, 54] (by decide))
  have Z1130 := (m.upC 22 0 [30, 6, 54] (by decide))
  have Z1142 := (m.upC 22 1 [23, 18, 6] (by decide))
  have Z1146 := (m.upC 22 1 [23, 6, 54] (by decide))
  have Z1148 := (m.upC 22 1 [20, 18, 6] (by decide))
  have Z1150 := (m.upC 22 1 [20, 30, 6] (by decide))
  have Z1152 := (m.upC 22 1 [20, 6, 54] (by decide))
  have Z1153 := (m.upC 22 1 [18, 30, 6] (by decide))
  have Z1155 := (m.upC 22 1 [18, 6, 54] (by decide))
  have Z1156 := (m.upC 22 1 [30, 6, 54] (by decide))
  have Z1163 := (m.sepC 23 (by decide))
  have Z1164 := (m.upC 23 0 [22, 21, 19] (by decide))
  have Z1170 := (m.upC 23 0 [22, 19, 55] (by decide))
  have Z1176 := (m.upC 23 0 [21, 19, 55] (by decide))
  have Z1184 := (m.lowC 23 0 [22, 21, 19, 31, 7] (by decide))
  have Z1187 := (m.lowC 23 0 [22, 21, 31, 7, 55] (by decide))
  have Z1191 := (m.upC 23 1 [22, 21, 31] (by decide))
  have Z1194 := (m.upC 23 1 [22, 19, 31] (by decide))
  have Z1200 := (m.upC 23 1 [21, 19, 31] (by decide))
  have Z1202 := (m.upC 23 1 [21, 19, 55] (by decide))
  have Z1204 := (m.upC 23 1 [21, 31, 55] (by decide))
  have Z1207 := (m.upC 23 1 [19, 31, 55] (by decide))
  have Z1212 := (m.lowC 23 1 [22, 21, 19, 7, 55] (by decide))
  have Z1216 := (m.sepC 24 (by decide))
  have Z1220 := (m.upC 24 0 [25, 26, 56] (by decide))
  have Z1223 := (m.upC 24 0 [25, 28, 56] (by decide))
  have Z1229 := (m.upC 24 0 [26, 28, 56] (by decide))
  have Z1231 := (m.upC 24 0 [26, 16, 56] (by decide))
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
  have Z1294 := (m.lowC 25 0 [24, 29, 17, 9, 57] (by decide))
  have Z1295 := (m.lowC 25 0 [27, 29, 17, 9, 57] (by decide))
  have Z1300 := (m.upC 25 1 [24, 29, 17] (by decide))
  have Z1303 := (m.upC 25 1 [24, 17, 9] (by decide))
  have Z1317 := (m.lowC 25 1 [24, 27, 29, 17, 57] (by decide))
  have Z1318 := (m.lowC 25 1 [24, 27, 29, 9, 57] (by decide))
  have Z1319 := (m.lowC 25 1 [24, 27, 17, 9, 57] (by decide))
  have Z1320 := (m.lowC 25 1 [24, 29, 17, 9, 57] (by decide))
  have Z1321 := (m.lowC 25 1 [27, 29, 17, 9, 57] (by decide))
  have Z1322 := (m.sepC 26 (by decide))
  have Z1344 := (m.lowC 26 0 [27, 24, 30, 18, 58] (by decide))
  have Z1345 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1346 := (m.lowC 26 0 [27, 24, 18, 10, 58] (by decide))
  have Z1348 := (m.lowC 26 0 [24, 30, 18, 10, 58] (by decide))
  have Z1350 := (m.upC 26 1 [27, 24, 18] (by decide))
  have Z1351 := (m.upC 26 1 [27, 24, 10] (by decide))
  have Z1356 := (m.upC 26 1 [27, 18, 10] (by decide))
  have Z1360 := (m.upC 26 1 [24, 30, 10] (by decide))
  have Z1362 := (m.upC 26 1 [24, 18, 10] (by decide))
  have Z1365 := (m.upC 26 1 [30, 18, 10] (by decide))
  have Z1370 := (m.lowC 26 1 [27, 24, 30, 18, 58] (by decide))
  have Z1371 := (m.lowC 26 1 [27, 24, 30, 10, 58] (by decide))
  have Z1372 := (m.lowC 26 1 [27, 24, 18, 10, 58] (by decide))
  have Z1373 := (m.lowC 26 1 [27, 30, 18, 10, 58] (by decide))
  have Z1374 := (m.lowC 26 1 [24, 30, 18, 10, 58] (by decide))
  have Z1402 := (m.upC 27 1 [26, 25, 31] (by decide))
  have Z1403 := (m.upC 27 1 [26, 25, 19] (by decide))
  have Z1404 := (m.upC 27 1 [26, 25, 11] (by decide))
  have Z1405 := (m.upC 27 1 [26, 25, 59] (by decide))
  have Z1406 := (m.upC 27 1 [26, 31, 19] (by decide))
  have Z1407 := (m.upC 27 1 [26, 31, 11] (by decide))
  have Z1408 := (m.upC 27 1 [26, 31, 59] (by decide))
  have Z1409 := (m.upC 27 1 [26, 19, 11] (by decide))
  have Z1410 := (m.upC 27 1 [26, 19, 59] (by decide))
  have Z1411 := (m.upC 27 1 [26, 11, 59] (by decide))
  have Z1412 := (m.upC 27 1 [25, 31, 19] (by decide))
  have Z1413 := (m.upC 27 1 [25, 31, 11] (by decide))
  have Z1414 := (m.upC 27 1 [25, 31, 59] (by decide))
  have Z1415 := (m.upC 27 1 [25, 19, 11] (by decide))
  have Z1416 := (m.upC 27 1 [25, 19, 59] (by decide))
  have Z1417 := (m.upC 27 1 [25, 11, 59] (by decide))
  have Z1418 := (m.upC 27 1 [31, 19, 11] (by decide))
  have Z1419 := (m.upC 27 1 [31, 19, 59] (by decide))
  have Z1420 := (m.upC 27 1 [31, 11, 59] (by decide))
  have Z1421 := (m.upC 27 1 [19, 11, 59] (by decide))
  have Z1428 := (m.sepC 28 (by decide))
  have Z1431 := (m.upC 28 0 [29, 30, 12] (by decide))
  have Z1450 := (m.lowC 28 0 [29, 30, 24, 20, 60] (by decide))
  have Z1451 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
  have Z1453 := (m.lowC 28 0 [29, 24, 20, 12, 60] (by decide))
  have Z1454 := (m.lowC 28 0 [30, 24, 20, 12, 60] (by decide))
  have Z1481 := (m.sepC 29 (by decide))
  have Z1486 := (m.upC 29 0 [28, 25, 21] (by decide))
  have Z1487 := (m.upC 29 0 [28, 25, 13] (by decide))
  have Z1488 := (m.upC 29 0 [28, 25, 61] (by decide))
  have Z1490 := (m.upC 29 0 [28, 21, 61] (by decide))
  have Z1491 := (m.upC 29 0 [28, 13, 61] (by decide))
  have Z1499 := (m.upC 29 0 [25, 21, 61] (by decide))
  have Z1500 := (m.upC 29 0 [25, 13, 61] (by decide))
  have Z1518 := (m.upC 29 1 [31, 25, 21] (by decide))
  have Z1519 := (m.upC 29 1 [31, 25, 13] (by decide))
  have Z1520 := (m.upC 29 1 [31, 25, 61] (by decide))
  have Z1522 := (m.upC 29 1 [31, 21, 61] (by decide))
  have Z1523 := (m.upC 29 1 [31, 13, 61] (by decide))
  have Z1525 := (m.upC 29 1 [25, 21, 61] (by decide))
  have Z1526 := (m.upC 29 1 [25, 13, 61] (by decide))
  have Z1532 := (m.lowC 29 1 [28, 25, 21, 13, 61] (by decide))
  have Z1534 := (m.sepC 30 (by decide))
  have Z1547 := (m.upC 30 0 [28, 26, 62] (by decide))
  have Z1549 := (m.upC 30 0 [28, 22, 62] (by decide))
  have Z1550 := (m.upC 30 0 [28, 14, 62] (by decide))
  have Z1552 := (m.upC 30 0 [26, 22, 62] (by decide))
  have Z1553 := (m.upC 30 0 [26, 14, 62] (by decide))
  have Z1565 := (m.upC 30 1 [31, 26, 22] (by decide))
  have Z1566 := (m.upC 30 1 [31, 26, 14] (by decide))
  have Z1567 := (m.upC 30 1 [31, 26, 62] (by decide))
  have Z1569 := (m.upC 30 1 [31, 22, 62] (by decide))
  have Z1570 := (m.upC 30 1 [31, 14, 62] (by decide))
  have Z1578 := (m.upC 30 1 [26, 22, 62] (by decide))
  have Z1579 := (m.upC 30 1 [26, 14, 62] (by decide))
  have Z1586 := (m.lowC 30 1 [28, 26, 22, 14, 62] (by decide))
  have Z1587 := (m.sepC 31 (by decide))
  have Z1614 := (m.upC 31 1 [30, 29, 27] (by decide))
  have Z1617 := (m.upC 31 1 [30, 29, 63] (by decide))
  have Z1622 := (m.upC 31 1 [30, 23, 63] (by decide))
  have Z1623 := (m.upC 31 1 [30, 15, 63] (by decide))
  have Z1634 := (m.lowC 31 1 [30, 29, 27, 23, 15] (by decide))
  have Z1635 := (m.lowC 31 1 [30, 29, 27, 23, 63] (by decide))
  have Z1636 := (m.lowC 31 1 [30, 29, 27, 15, 63] (by decide))
  have Z1637 := (m.lowC 31 1 [30, 29, 23, 15, 63] (by decide))
  have Z1638 := (m.lowC 31 1 [30, 27, 23, 15, 63] (by decide))
  have Z1639 := (m.lowC 31 1 [29, 27, 23, 15, 63] (by decide))
  have Z1649 := (m.upC 32 0 [33, 40, 0] (by decide))
  have Z1659 := (m.upC 32 0 [36, 48, 0] (by decide))
  have Z1670 := (m.upC 32 1 [33, 34, 0] (by decide))
  have Z1673 := (m.upC 32 1 [33, 36, 0] (by decide))
  have Z1676 := (m.upC 32 1 [33, 48, 0] (by decide))
  have Z1679 := (m.upC 32 1 [34, 36, 0] (by decide))
  have Z1682 := (m.upC 32 1 [34, 48, 0] (by decide))
  have Z1687 := (m.lowC 32 1 [33, 34, 36, 40, 48] (by decide))
  have Z1693 := (m.sepC 33 (by decide))
  have Z1696 := (m.upC 33 0 [32, 35, 49] (by decide))
  have Z1699 := (m.upC 33 0 [32, 37, 49] (by decide))
  have Z1705 := (m.upC 33 0 [35, 37, 49] (by decide))
  have Z1707 := (m.upC 33 0 [35, 41, 49] (by decide))
  have Z1724 := (m.upC 33 1 [32, 37, 41] (by decide))
  have Z1727 := (m.upC 33 1 [32, 41, 49] (by decide))
  have Z1736 := (m.upC 33 1 [37, 41, 49] (by decide))
  have Z1741 := (m.lowC 33 1 [32, 35, 37, 41, 1] (by decide))
  have Z1742 := (m.lowC 33 1 [32, 35, 37, 49, 1] (by decide))
  have Z1743 := (m.lowC 33 1 [32, 35, 41, 49, 1] (by decide))
  have Z1744 := (m.lowC 33 1 [32, 37, 41, 49, 1] (by decide))
  have Z1745 := (m.lowC 33 1 [35, 37, 41, 49, 1] (by decide))
  have Z1746 := (m.sepC 34 (by decide))
  have Z1783 := (m.upC 34 1 [32, 38, 42] (by decide))
  have Z1784 := (m.upC 34 1 [32, 38, 50] (by decide))
  have Z1786 := (m.upC 34 1 [32, 42, 50] (by decide))
  have Z1789 := (m.upC 34 1 [38, 42, 50] (by decide))
  have Z1822 := (m.lowC 35 0 [34, 33, 39, 51, 3] (by decide))
  have Z1852 := (m.sepC 36 (by decide))
  have Z1858 := (m.upC 36 0 [37, 32, 52] (by decide))
  have Z1860 := (m.upC 36 0 [37, 44, 52] (by decide))
  have Z1864 := (m.upC 36 0 [38, 32, 52] (by decide))
  have Z1866 := (m.upC 36 0 [38, 44, 52] (by decide))
  have Z1869 := (m.upC 36 0 [32, 44, 52] (by decide))
  have Z1875 := (m.lowC 36 0 [37, 38, 32, 52, 4] (by decide))
  have Z1880 := (m.upC 36 1 [37, 38, 44] (by decide))
  have Z1883 := (m.upC 36 1 [37, 32, 44] (by decide))
  have Z1886 := (m.upC 36 1 [37, 44, 52] (by decide))
  have Z1890 := (m.upC 36 1 [38, 32, 52] (by decide))
  have Z1892 := (m.upC 36 1 [38, 44, 52] (by decide))
  have Z1895 := (m.upC 36 1 [32, 44, 52] (by decide))
  have Z1900 := (m.lowC 36 1 [37, 38, 32, 44, 4] (by decide))
  have Z1901 := (m.lowC 36 1 [37, 38, 32, 52, 4] (by decide))
  have Z1902 := (m.lowC 36 1 [37, 38, 44, 52, 4] (by decide))
  have Z1909 := (m.upC 37 0 [36, 39, 5] (by decide))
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
  have Z1962 := (m.upC 38 0 [39, 36, 6] (by decide))
  have Z1967 := (m.upC 38 0 [39, 46, 6] (by decide))
  have Z1974 := (m.upC 38 0 [36, 54, 6] (by decide))
  have Z1978 := (m.upC 38 0 [46, 54, 6] (by decide))
  have Z1979 := (m.lowC 38 0 [39, 36, 34, 46, 54] (by decide))
  have Z1988 := (m.upC 38 1 [39, 36, 6] (by decide))
  have Z1991 := (m.upC 38 1 [39, 34, 6] (by decide))
  have Z1994 := (m.upC 38 1 [39, 54, 6] (by decide))
  have Z1997 := (m.upC 38 1 [36, 34, 6] (by decide))
  have Z1999 := (m.upC 38 1 [36, 46, 6] (by decide))
  have Z2000 := (m.upC 38 1 [36, 54, 6] (by decide))
  have Z2002 := (m.upC 38 1 [34, 46, 6] (by decide))
  have Z2003 := (m.upC 38 1 [34, 54, 6] (by decide))
  have Z2004 := (m.upC 38 1 [46, 54, 6] (by decide))
  have Z2019 := (m.upC 39 0 [38, 47, 55] (by decide))
  have Z2025 := (m.upC 39 0 [37, 47, 55] (by decide))
  have Z2028 := (m.upC 39 0 [35, 47, 55] (by decide))
  have Z2040 := (m.upC 39 1 [38, 37, 55] (by decide))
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
  have Z2128 := (m.upC 41 0 [43, 45, 33] (by decide))
  have Z2132 := (m.upC 41 0 [43, 33, 9] (by decide))
  have Z2142 := (m.lowC 41 0 [40, 45, 33, 57, 9] (by decide))
  have Z2161 := (m.upC 41 1 [45, 33, 9] (by decide))
  have Z2164 := (m.lowC 41 1 [40, 43, 45, 33, 57] (by decide))
  have Z2166 := (m.lowC 41 1 [40, 43, 45, 57, 9] (by decide))
  have Z2167 := (m.lowC 41 1 [40, 43, 33, 57, 9] (by decide))
  have Z2168 := (m.lowC 41 1 [40, 45, 33, 57, 9] (by decide))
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
  have Z2239 := (m.upC 43 0 [41, 59, 11] (by decide))
  have Z2240 := (m.upC 43 0 [47, 35, 59] (by decide))
  have Z2241 := (m.upC 43 0 [47, 35, 11] (by decide))
  have Z2242 := (m.upC 43 0 [47, 59, 11] (by decide))
  have Z2243 := (m.upC 43 0 [35, 59, 11] (by decide))
  have Z2247 := (m.lowC 43 0 [42, 41, 35, 59, 11] (by decide))
  have Z2276 := (m.sepC 44 (by decide))
  have Z2283 := (m.upC 44 0 [45, 40, 12] (by decide))
  have Z2297 := (m.lowC 44 0 [45, 46, 40, 36, 60] (by decide))
  have Z2299 := (m.lowC 44 0 [45, 46, 40, 60, 12] (by decide))
  have Z2300 := (m.lowC 44 0 [45, 46, 36, 60, 12] (by decide))
  have Z2304 := (m.upC 44 1 [45, 46, 36] (by decide))
  have Z2323 := (m.lowC 44 1 [45, 46, 40, 36, 60] (by decide))
  have Z2325 := (m.lowC 44 1 [45, 46, 40, 60, 12] (by decide))
  have Z2326 := (m.lowC 44 1 [45, 46, 36, 60, 12] (by decide))
  have Z2327 := (m.lowC 44 1 [45, 40, 36, 60, 12] (by decide))
  have Z2328 := (m.lowC 44 1 [46, 40, 36, 60, 12] (by decide))
  have Z2329 := (m.sepC 45 (by decide))
  have Z2330 := (m.upC 45 0 [44, 47, 41] (by decide))
  have Z2331 := (m.upC 45 0 [44, 47, 37] (by decide))
  have Z2332 := (m.upC 45 0 [44, 47, 61] (by decide))
  have Z2335 := (m.upC 45 0 [44, 41, 61] (by decide))
  have Z2337 := (m.upC 45 0 [44, 37, 61] (by decide))
  have Z2339 := (m.upC 45 0 [44, 61, 13] (by decide))
  have Z2341 := (m.upC 45 0 [47, 41, 61] (by decide))
  have Z2343 := (m.upC 45 0 [47, 37, 61] (by decide))
  have Z2345 := (m.upC 45 0 [47, 61, 13] (by decide))
  have Z2346 := (m.upC 45 0 [41, 37, 61] (by decide))
  have Z2348 := (m.upC 45 0 [41, 61, 13] (by decide))
  have Z2354 := (m.lowC 45 0 [44, 41, 37, 61, 13] (by decide))
  have Z2360 := (m.upC 45 1 [44, 41, 37] (by decide))
  have Z2361 := (m.upC 45 1 [44, 41, 61] (by decide))
  have Z2362 := (m.upC 45 1 [44, 41, 13] (by decide))
  have Z2363 := (m.upC 45 1 [44, 37, 61] (by decide))
  have Z2365 := (m.upC 45 1 [44, 61, 13] (by decide))
  have Z2372 := (m.upC 45 1 [41, 37, 61] (by decide))
  have Z2374 := (m.upC 45 1 [41, 61, 13] (by decide))
  have Z2377 := (m.lowC 45 1 [44, 47, 41, 37, 13] (by decide))
  have Z2379 := (m.lowC 45 1 [44, 47, 37, 61, 13] (by decide))
  have Z2381 := (m.lowC 45 1 [47, 41, 37, 61, 13] (by decide))
  have Z2382 := (m.sepC 46 (by decide))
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
  have Z2436 := (m.upC 47 0 [46, 45, 43] (by decide))
  have Z2437 := (m.upC 47 0 [46, 45, 39] (by decide))
  have Z2440 := (m.upC 47 0 [46, 43, 39] (by decide))
  have Z2459 := (m.lowC 47 0 [46, 45, 39, 63, 15] (by decide))
  have Z2488 := (m.sepC 48 (by decide))
  have Z2493 := (m.upC 48 0 [49, 52, 56] (by decide))
  have Z2496 := (m.upC 48 0 [49, 56, 32] (by decide))
  have Z2497 := (m.upC 48 0 [49, 56, 16] (by decide))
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
  have Z2541 := (m.sepC 49 (by decide))
  have Z2548 := (m.upC 49 0 [48, 53, 17] (by decide))
  have Z2551 := (m.upC 49 0 [48, 33, 17] (by decide))
  have Z2562 := (m.lowC 49 0 [48, 51, 53, 57, 33] (by decide))
  have Z2563 := (m.lowC 49 0 [48, 51, 53, 57, 17] (by decide))
  have Z2565 := (m.lowC 49 0 [48, 51, 57, 33, 17] (by decide))
  have Z2566 := (m.lowC 49 0 [48, 53, 57, 33, 17] (by decide))
  have Z2567 := (m.lowC 49 0 [51, 53, 57, 33, 17] (by decide))
  have Z2570 := (m.upC 49 1 [48, 51, 33] (by decide))
  have Z2573 := (m.upC 49 1 [48, 53, 33] (by decide))
  have Z2579 := (m.upC 49 1 [51, 53, 33] (by decide))
  have Z2583 := (m.upC 49 1 [51, 33, 17] (by decide))
  have Z2586 := (m.upC 49 1 [53, 33, 17] (by decide))
  have Z2588 := (m.lowC 49 1 [48, 51, 53, 57, 33] (by decide))
  have Z2589 := (m.lowC 49 1 [48, 51, 53, 57, 17] (by decide))
  have Z2591 := (m.lowC 49 1 [48, 51, 57, 33, 17] (by decide))
  have Z2592 := (m.lowC 49 1 [48, 53, 57, 33, 17] (by decide))
  have Z2593 := (m.lowC 49 1 [51, 53, 57, 33, 17] (by decide))
  have Z2594 := (m.sepC 50 (by decide))
  have Z2623 := (m.upC 50 1 [51, 48, 34] (by decide))
  have Z2626 := (m.upC 50 1 [51, 54, 34] (by decide))
  have Z2627 := (m.upC 50 1 [51, 54, 18] (by decide))
  have Z2630 := (m.upC 50 1 [51, 34, 18] (by decide))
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
  have Z2703 := (m.upC 52 0 [53, 54, 36] (by decide))
  have Z2706 := (m.upC 52 0 [53, 48, 36] (by decide))
  have Z2713 := (m.upC 52 0 [54, 48, 20] (by decide))
  have Z2721 := (m.lowC 52 0 [53, 54, 48, 60, 36] (by decide))
  have Z2722 := (m.lowC 52 0 [53, 54, 48, 60, 20] (by decide))
  have Z2729 := (m.upC 52 1 [53, 54, 36] (by decide))
  have Z2738 := (m.upC 52 1 [54, 48, 36] (by decide))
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
  have Z2765 := (m.upC 53 0 [55, 49, 37] (by decide))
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
  have Z2808 := (m.upC 54 0 [55, 52, 62] (by decide))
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
  have Z2856 := (m.lowC 54 1 [55, 52, 62, 38, 22] (by decide))
  have Z2859 := (m.sepC 55 (by decide))
  have Z2880 := (m.lowC 55 0 [54, 53, 51, 63, 39] (by decide))
  have Z2881 := (m.lowC 55 0 [54, 53, 51, 63, 23] (by decide))
  have Z2883 := (m.lowC 55 0 [54, 53, 63, 39, 23] (by decide))
  have Z2884 := (m.lowC 55 0 [54, 51, 63, 39, 23] (by decide))
  have Z2885 := (m.lowC 55 0 [53, 51, 63, 39, 23] (by decide))
  have Z2896 := (m.upC 55 1 [53, 51, 63] (by decide))
  have Z2898 := (m.upC 55 1 [53, 51, 23] (by decide))
  have Z2903 := (m.upC 55 1 [51, 63, 23] (by decide))
  have Z2906 := (m.lowC 55 1 [54, 53, 51, 63, 39] (by decide))
  have Z2907 := (m.lowC 55 1 [54, 53, 51, 63, 23] (by decide))
  have Z2908 := (m.lowC 55 1 [54, 53, 51, 39, 23] (by decide))
  have Z2910 := (m.lowC 55 1 [54, 51, 63, 39, 23] (by decide))
  have Z2911 := (m.lowC 55 1 [53, 51, 63, 39, 23] (by decide))
  have Z2912 := (m.pinC 56 0 (by decide))
  have Z2913 := (m.pinC 56 1 (by decide))
  have Z2920 := (m.upC 56 0 [58, 48] (by decide))
  have Z2921 := (m.upC 56 0 [58, 40] (by decide))
  have Z2922 := (m.upC 56 0 [58, 24] (by decide))
  have Z2926 := (m.upC 56 0 [48, 40] (by decide))
  have Z2927 := (m.upC 56 0 [48, 24] (by decide))
  have Z2929 := (m.lowC 56 0 [57, 58, 60, 48, 40, 24] (by decide))
  have Z2943 := (m.upC 56 1 [48, 24] (by decide))
  have Z2945 := (m.lowC 56 1 [57, 58, 60, 48, 40, 24] (by decide))
  have Z3000 := (m.upC 58 0 [59, 56, 62] (by decide))
  have Z3003 := (m.upC 58 0 [59, 56, 26] (by decide))
  have Z3012 := (m.upC 58 0 [56, 62, 26] (by decide))
  have Z3039 := (m.upC 58 1 [56, 50, 42] (by decide))
  have Z3052 := (m.sepC 59 (by decide))
  have Z3074 := (m.lowC 59 0 [58, 57, 63, 51, 27] (by decide))
  have Z3096 := (m.upC 59 1 [63, 51, 27] (by decide))
  have Z3099 := (m.lowC 59 1 [58, 57, 63, 51, 43] (by decide))
  have Z3100 := (m.lowC 59 1 [58, 57, 63, 51, 27] (by decide))
  have Z3101 := (m.lowC 59 1 [58, 57, 63, 43, 27] (by decide))
  have Z3102 := (m.lowC 59 1 [58, 57, 51, 43, 27] (by decide))
  have Z3103 := (m.lowC 59 1 [58, 63, 51, 43, 27] (by decide))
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
  have Z3198 := (m.upC 61 1 [63, 53, 45] (by decide))
  have Z3199 := (m.upC 61 1 [63, 53, 29] (by decide))
  have Z3200 := (m.upC 61 1 [63, 45, 29] (by decide))
  have Z3204 := (m.upC 61 1 [53, 45, 29] (by decide))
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
  have Z3245 := (m.upC 62 1 [63, 54, 46] (by decide))
  have Z3246 := (m.upC 62 1 [63, 54, 30] (by decide))
  have Z3247 := (m.upC 62 1 [63, 46, 30] (by decide))
  have Z3257 := (m.upC 62 1 [54, 46, 30] (by decide))
  have Z3258 := (m.lowC 62 1 [63, 60, 58, 54, 46] (by decide))
  have Z3259 := (m.lowC 62 1 [63, 60, 58, 54, 30] (by decide))
  have Z3260 := (m.lowC 62 1 [63, 60, 58, 46, 30] (by decide))
  have Z3262 := (m.lowC 62 1 [63, 58, 54, 46, 30] (by decide))
  have Z3263 := (m.lowC 62 1 [60, 58, 54, 46, 30] (by decide))
  have Z3291 := (m.upC 63 1 [62, 61, 59] (by decide))
  have Z3292 := (m.upC 63 1 [62, 61, 55] (by decide))
  have Z3294 := (m.upC 63 1 [62, 61, 31] (by decide))
  have Z3295 := (m.upC 63 1 [62, 59, 55] (by decide))
  have Z3297 := (m.upC 63 1 [62, 59, 31] (by decide))
  have Z3299 := (m.upC 63 1 [62, 55, 31] (by decide))
  have Z3301 := (m.upC 63 1 [61, 59, 55] (by decide))
  have Z3303 := (m.upC 63 1 [61, 59, 31] (by decide))
  have Z3305 := (m.upC 63 1 [61, 55, 31] (by decide))
  have Z3308 := (m.upC 63 1 [59, 55, 31] (by decide))
  have Z3311 := (m.lowC 63 1 [62, 61, 59, 55, 47] (by decide))
  have Z3317 := (m.bitC 0 0 (by decide))
  have Z3318 := (m.conC 0 (by decide))
  have Z3319 := (m.bitC 0 1 (by decide))
  have Z3320 := (m.conC 1 (by decide))
  have Z3321 := (m.bitC 0 2 (by decide))
  have Z3325 := (m.bitC 0 4 (by decide))
  have Z3327 := (m.bitC 0 5 (by decide))
  have Z3331 := (m.conC 7 (by decide))
  have Z3333 := (m.conC 8 (by decide))
  have Z3335 := (m.conC 9 (by decide))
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
  have Z3415 := (m.bitC 9 2 (by decide))
  have Z3417 := (m.bitC 9 3 (by decide))
  have Z3424 := (m.bitC 10 1 (by decide))
  have Z3425 := (m.bitC 10 2 (by decide))
  have Z3427 := (m.bitC 10 3 (by decide))
  have Z3441 := (m.bitC 12 0 (by decide))
  have Z3443 := (m.bitC 12 1 (by decide))
  have Z3445 := (m.bitC 12 2 (by decide))
  have Z3446 := (m.bitC 12 3 (by decide))
  have Z3470 := (m.bitC 15 1 (by decide))
  have Z3472 := (m.bitC 15 3 (by decide))
  have Z3473 := (m.bitC 15 4 (by decide))
  have Z3491 := (m.bitC 17 2 (by decide))
  have Z3495 := (m.bitC 17 4 (by decide))
  have Z3500 := (m.bitC 18 1 (by decide))
  have Z3501 := (m.bitC 18 2 (by decide))
  have Z3505 := (m.bitC 18 4 (by decide))
  have Z3506 := (m.bitC 18 5 (by decide))
  have Z3509 := (m.bitC 19 1 (by decide))
  have Z3510 := (m.bitC 19 2 (by decide))
  have Z3512 := (m.bitC 19 3 (by decide))
  have Z3515 := (m.bitC 19 5 (by decide))
  have Z3517 := (m.bitC 20 0 (by decide))
  have Z3519 := (m.bitC 20 1 (by decide))
  have Z3521 := (m.bitC 20 2 (by decide))
  have Z3522 := (m.bitC 20 3 (by decide))
  have Z3524 := (m.bitC 20 4 (by decide))
  have Z3534 := (m.bitC 21 5 (by decide))
  have Z3545 := (m.bitC 23 0 (by decide))
  have Z3546 := (m.bitC 23 1 (by decide))
  have Z3550 := (m.bitC 23 4 (by decide))
  have Z3563 := (m.bitC 25 0 (by decide))
  have Z3564 := (m.bitC 25 1 (by decide))
  have Z3566 := (m.bitC 25 2 (by decide))
  have Z3568 := (m.bitC 25 3 (by decide))
  have Z3570 := (m.bitC 25 5 (by decide))
  have Z3572 := (m.bitC 26 0 (by decide))
  have Z3574 := (m.bitC 26 1 (by decide))
  have Z3575 := (m.bitC 26 2 (by decide))
  have Z3579 := (m.bitC 26 5 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3591 := (m.bitC 28 1 (by decide))
  have Z3593 := (m.bitC 28 2 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3620 := (m.conC 11 (by decide))
  have Z3654 := (m.bitC 35 2 (by decide))
  have Z3661 := (m.bitC 36 0 (by decide))
  have Z3670 := (m.bitC 36 5 (by decide))
  have Z3684 := (m.bitC 38 3 (by decide))
  have Z3697 := (m.bitC 40 0 (by decide))
  have Z3701 := (m.bitC 40 2 (by decide))
  have Z3703 := (m.bitC 40 3 (by decide))
  have Z3706 := (m.bitC 40 5 (by decide))
  have Z3710 := (m.bitC 41 2 (by decide))
  have Z3725 := (m.bitC 43 0 (by decide))
  have Z3729 := (m.bitC 43 3 (by decide))
  have Z3733 := (m.bitC 44 0 (by decide))
  have Z3735 := (m.bitC 44 1 (by decide))
  have Z3749 := (m.bitC 45 5 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3762 := (m.bitC 47 4 (by decide))
  have Z3763 := (m.conC 10 (by decide))
  have Z3774 := (m.bitC 48 5 (by decide))
  have Z3775 := (m.bitC 49 0 (by decide))
  have Z3776 := (m.bitC 49 1 (by decide))
  have Z3778 := (m.bitC 49 2 (by decide))
  have Z3780 := (m.bitC 49 3 (by decide))
  have Z3783 := (m.bitC 49 5 (by decide))
  have Z3803 := (m.bitC 52 1 (by decide))
  have Z3806 := (m.bitC 52 3 (by decide))
  have Z3816 := (m.bitC 53 4 (by decide))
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
  have Z3839 := (m.bitC 56 3 (by decide))
  have Z3841 := (m.bitC 56 5 (by decide))
  have Z3854 := (m.conC 2 (by decide))
  have Z3858 := (m.bitC 59 0 (by decide))
  have Z3859 := (m.bitC 59 1 (by decide))
  have Z3860 := (m.bitC 59 2 (by decide))
  have Z3861 := (m.conC 8 (by decide))
  have Z3862 := (m.bitC 59 3 (by decide))
  have Z3863 := (m.bitC 59 4 (by decide))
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
  have Z3917 := (m.pairC 1 0 41 0 (by decide))
  have Z3918 := (m.pairC 1 1 41 0 (by decide))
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
  have Z3938 := (m.pairC 1 1 62 0 (by decide))
  have Z3940 := (m.pairC 2 0 7 1 (by decide))
  have Z3942 := (m.pairC 2 1 7 1 (by decide))
  have Z3943 := (m.pairC 2 0 11 0 (by decide))
  have Z3945 := (m.pairC 2 0 19 0 (by decide))
  have Z3946 := (m.pairC 2 1 19 0 (by decide))
  have Z3947 := (m.pairC 2 0 25 0 (by decide))
  have Z3948 := (m.pairC 2 1 25 0 (by decide))
  have Z3949 := (m.pairC 2 0 26 0 (by decide))
  have Z3950 := (m.pairC 2 1 26 0 (by decide))
  have Z3955 := (m.pairC 2 0 35 0 (by decide))
  have Z3956 := (m.pairC 2 1 35 0 (by decide))
  have Z3957 := (m.pairC 2 0 41 0 (by decide))
  have Z3961 := (m.pairC 2 0 44 0 (by decide))
  have Z3965 := (m.pairC 2 0 49 0 (by decide))
  have Z3969 := (m.pairC 2 0 52 0 (by decide))
  have Z3971 := (m.pairC 2 0 55 0 (by decide))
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
  have Z3993 := (m.pairC 7 0 41 0 (by decide))
  have Z3994 := (m.pairC 7 1 41 0 (by decide))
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
  have Z4036 := (m.pairC 19 0 35 0 (by decide))
  have Z4037 := (m.pairC 19 0 41 0 (by decide))
  have Z4039 := (m.pairC 19 0 44 0 (by decide))
  have Z4041 := (m.pairC 19 0 49 0 (by decide))
  have Z4043 := (m.pairC 19 0 52 0 (by decide))
  have Z4044 := (m.pairC 19 0 55 0 (by decide))
  have Z4045 := (m.pairC 19 0 59 0 (by decide))
  have Z4046 := (m.pairC 19 0 61 0 (by decide))
  have Z4047 := (m.pairC 19 0 62 0 (by decide))
  have Z4048 := (m.pairC 25 0 26 0 (by decide))
  have Z4051 := (m.pairC 25 0 35 0 (by decide))
  have Z4052 := (m.pairC 25 0 41 0 (by decide))
  have Z4054 := (m.pairC 25 0 44 0 (by decide))
  have Z4056 := (m.pairC 25 0 49 0 (by decide))
  have Z4058 := (m.pairC 25 0 52 0 (by decide))
  have Z4059 := (m.pairC 25 0 55 0 (by decide))
  have Z4060 := (m.pairC 25 0 59 0 (by decide))
  have Z4061 := (m.pairC 25 0 61 0 (by decide))
  have Z4062 := (m.pairC 25 0 62 0 (by decide))
  have Z4065 := (m.pairC 26 0 35 0 (by decide))
  have Z4066 := (m.pairC 26 0 41 0 (by decide))
  have Z4068 := (m.pairC 26 0 44 0 (by decide))
  have Z4070 := (m.pairC 26 0 49 0 (by decide))
  have Z4072 := (m.pairC 26 0 52 0 (by decide))
  have Z4073 := (m.pairC 26 0 55 0 (by decide))
  have Z4074 := (m.pairC 26 0 59 0 (by decide))
  have Z4075 := (m.pairC 26 0 61 0 (by decide))
  have Z4076 := (m.pairC 26 0 62 0 (by decide))
  have Z4102 := (m.pairC 35 0 41 0 (by decide))
  have Z4104 := (m.pairC 35 0 44 0 (by decide))
  have Z4106 := (m.pairC 35 0 49 0 (by decide))
  have Z4108 := (m.pairC 35 0 52 0 (by decide))
  have Z4109 := (m.pairC 35 0 55 0 (by decide))
  have Z4110 := (m.pairC 35 0 59 0 (by decide))
  have Z4111 := (m.pairC 35 0 61 0 (by decide))
  have Z4112 := (m.pairC 35 0 62 0 (by decide))
  have Z4114 := (m.pairC 41 0 44 0 (by decide))
  have Z4116 := (m.pairC 41 0 49 0 (by decide))
  have Z4118 := (m.pairC 41 0 52 0 (by decide))
  have Z4119 := (m.pairC 41 0 55 0 (by decide))
  have Z4120 := (m.pairC 41 0 59 0 (by decide))
  have Z4121 := (m.pairC 41 0 61 0 (by decide))
  have Z4122 := (m.pairC 41 0 62 0 (by decide))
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
  intro h28 h29 h44 h48 h52 h58 h64 h96 h100 h105 h107 h112 h115 h122 h125
  have u28 := negOk (f:=f) (i:=28) (fun eq => h28 ((cell (p:=z) (x:=27) (s:=0) (by decide) (by decide)).mp eq))
  have u29 := posOk (f:=f) (i:=29) ((cell (p:=z) (x:=28) (s:=0) (by decide) (by decide)).mpr h29)
  have u44 := posOk (f:=f) (i:=44) ((cell (p:=z) (x:=43) (s:=0) (by decide) (by decide)).mpr h44)
  have u48 := posOk (f:=f) (i:=48) ((cell (p:=z) (x:=47) (s:=0) (by decide) (by decide)).mpr h48)
  have u52 := negOk (f:=f) (i:=52) (fun eq => h52 ((cell (p:=z) (x:=51) (s:=0) (by decide) (by decide)).mp eq))
  have u58 := negOk (f:=f) (i:=58) (fun eq => h58 ((cell (p:=z) (x:=57) (s:=0) (by decide) (by decide)).mp eq))
  have u64 := negOk (f:=f) (i:=64) (fun eq => h64 ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mp eq))
  have u96 := posOk (f:=f) (i:=96) ((cell (p:=z) (x:=31) (s:=1) (by decide) (by decide)).mpr h96)
  have u100 := negOk (f:=f) (i:=100) (fun eq => h100 ((cell (p:=z) (x:=35) (s:=1) (by decide) (by decide)).mp eq))
  have u105 := negOk (f:=f) (i:=105) (fun eq => h105 ((cell (p:=z) (x:=40) (s:=1) (by decide) (by decide)).mp eq))
  have u107 := posOk (f:=f) (i:=107) ((cell (p:=z) (x:=42) (s:=1) (by decide) (by decide)).mpr h107)
  have u112 := negOk (f:=f) (i:=112) (fun eq => h112 ((cell (p:=z) (x:=47) (s:=1) (by decide) (by decide)).mp eq))
  have u115 := posOk (f:=f) (i:=115) ((cell (p:=z) (x:=50) (s:=1) (by decide) (by decide)).mpr h115)
  have u122 := negOk (f:=f) (i:=122) (fun eq => h122 ((cell (p:=z) (x:=57) (s:=1) (by decide) (by decide)).mp eq))
  have u125 := negOk (f:=f) (i:=125) (fun eq => h125 ((cell (p:=z) (x:=60) (s:=1) (by decide) (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u6 := Z247
  have u70 := Z248
  have u7 := Z281
  have u71 := Z282
  have u93 := (R u29 Z1428 29)
  have u32 := (R u96 Z1587 96)
  have u43 := (R u107 Z2170 107)
  have u108 := (R u44 Z2223 44)
  have u51 := (R u115 Z2594 115)
  have u57 := Z2912
  have u121 := Z2913
  have u123 := (R u121 (R u115 (R u107 Z3039 107) 115) 121)
  have u5 := Z3893
  have u69 := Z3894
  have good : Claims4 f s2476860 := ⟨⟨⟨⟨⟨⟨(R u1 Z9 1),Z4066,(R u1 Z9 1),(R u1 Z9 1)⟩,Z1057,(R u48 (R u44 Z2241 44) 48),(R Z3262 u123 123)⟩,⟨(R u71 Z313 71),(R Z1317 u122 122),(R u121 Z2519 121),Z3545⟩,⟨(R u29 Z590 29),(R u29 Z1549 29),Z2759,Z3866⟩,⟨Z847,(R Z1902 u69 69),(R (R Z2885 u52 52) u64 64),Z3975⟩⟩,⟨⟨⟨(R (R u65 Z34 65) u69 69),Z4114,(R (R u65 Z34 65) u69 69),(R (R u65 Z34 65) u69 69)⟩,(R u70 Z1103 70),(R u48 Z2330 48),Z3320⟩,⟨(R u1 Z386 1),(R Z1370 u123 123),Z2570,Z3620⟩,⟨(R u70 Z664 70),(R u96 Z1634 96),Z2785,Z3896⟩,⟨Z894,(R u7 Z1974 7),(R (R (R (R u121 (R Z2945 u105 105) 121) u122 122) u123 123) u125 125),Z3997⟩⟩,⟨⟨⟨Z161,Z4151,Z161,Z161⟩,Z1163,Z2365,Z3384⟩,⟨Z451,(R u96 Z1413 96),(R (R u115 Z2642 115) u123 123),Z3762⟩,⟨(R u71 Z717 71),Z1699,Z2805,Z3918⟩,⟨Z951,(R (R Z2059 u100 100) u112 112),(R u57 Z3116 57),Z4017⟩⟩,⟨⟨(R u70 (R Z280 u69 69) 70),(R u57 (R u29 Z1229 29) 57),Z2422,Z3491⟩,⟨Z512,(R u29 Z1487 29),Z2703,Z3828⟩,⟨Z792,(R Z1822 u52 52),(R u115 Z2839 115),Z3943⟩,⟨Z999,(R (R (R Z2164 u105 105) u108 108) u122 122),(R (R Z3206 u122 122) u125 125),Z4043⟩⟩⟩,⟨⟨⟨⟨(R u1 Z16 1),Z4073,(R u1 Z16 1),(R u1 Z16 1)⟩,(R u6 Z1069 6),Z2276,(R u96 Z3294 96)⟩,⟨(R u7 (R u6 Z317 6) 7),(R Z1321 u122 122),(R u121 (R u115 Z2528 115) 121),Z3564⟩,⟨Z607,(R u96 Z1565 96),Z2764,Z3875⟩,⟨Z860,(R u70 Z1935 70),Z2906,Z3979⟩⟩,⟨⟨⟨(R u6 (R u1 Z42 1) 6),Z4120,(R u6 (R u1 Z42 1) 6),(R u6 (R u1 Z42 1) 6)⟩,(R u7 Z1124 7),Z2337,Z3331⟩,⟨(R u65 Z408 65),(R Z1374 u123 123),Z2586,Z3684⟩,⟨(R u70 Z673 70),(R u96 Z1638 96),Z2790,Z3902⟩,⟨Z898,(R u71 Z1991 71),Z3052,Z4005⟩⟩,⟨⟨⟨(R u6 Z255 6),Z4160,(R u6 Z255 6),(R u6 Z255 6)⟩,(R Z1184 u32 32),(R Z2379 u112 112),Z3415⟩,⟨Z460,Z1417,(R u115 Z2674 115),Z3776⟩,⟨(R u71 Z726 71),Z1727,Z2814,Z3926⟩,⟨(R Z974 u52 52),(R u57 Z2081 57),(R u57 (R u29 Z3123 29) 57),Z4025⟩⟩,⟨⟨(R u7 Z292 7),(R u121 Z1252 121),(R u48 (R u44 Z2436 44) 48),Z3505⟩,⟨Z527,Z1499,Z2722,Z3833⟩,⟨(R u1 Z804 1),Z1864,(R u115 Z2844 115),Z3948⟩,⟨Z1003,(R u107 Z2214 107),Z3211,Z4047⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),(R Z4102 u100 100),(R u65 Z22 65),(R u65 Z22 65)⟩,(R u70 Z1086 70),Z2300,Z3301⟩,⟨(R u71 (R u70 Z343 70) 71),(R Z1346 u28 28),Z2541,Z3572⟩,⟨Z633,(R u96 Z1570 96),Z2770,Z3879⟩,⟨Z875,(R u70 Z1944 70),Z2911,Z3983⟩⟩,⟨⟨⟨(R u70 (R u65 Z68 65) 70),Z4135,(R u70 (R u65 Z68 65) 70),(R u70 (R u65 Z68 65) 70)⟩,(R u71 Z1142 71),(R u48 Z2345 48),Z3341⟩,⟨Z424,Z1405,(R Z2592 u122 122),Z3706⟩,⟨(R u70 Z679 70),(R u65 Z1670 65),Z2794,Z3906⟩,⟨(R Z924 u51 51),(R u71 Z2000 71),(R (R Z3100 u122 122) u123 123),Z4009⟩⟩,⟨⟨⟨(R u6 (R Z264 u5 5) 6),Z4164,(R u6 (R Z264 u5 5) 6),(R u6 (R Z264 u5 5) 6)⟩,(R u96 Z1200 96),(R u48 Z2386 48),Z3427⟩,⟨Z469,Z1421,(R u115 Z2680 115),Z3803⟩,⟨(R u71 Z732 71),(R Z1743 u100 100),(R Z2829 u51 51),Z3932⟩,⟨Z978,(R u44 Z2118 44),(R (R Z3179 u58 58) u64 64),Z4030⟩⟩,⟨⟨(R u71 Z301 71),Z1269,Z2488,Z3512⟩,⟨Z574,(R u96 Z1520 96),(R Z2748 u125 125),Z3841⟩,⟨(R u65 Z824 65),Z1880,(R u115 Z2849 115),(R Z3956 u100 100)⟩,⟨(R u29 Z1022 29),(R (R (R u107 Z2221 107) u108 108) u123 123),(R Z3234 u64 64),Z4054⟩⟩⟩,⟨⟨⟨⟨(R u65 Z27 65),(R Z4109 u100 100),(R u65 Z27 65),(R u65 Z27 65)⟩,(R u70 Z1095 70),(R Z2326 u125 125),(R Z3311 u112 112)⟩,⟨(R u1 Z373 1),Z1356,(R (R Z2563 u52 52) u58 58),Z3589⟩,⟨(R u6 Z642 6),(R u96 Z1614 96),Z2781,Z3883⟩,⟨Z884,(R u70 Z1950 70),(R u57 Z2926 57),(R Z3991 u100 100)⟩⟩,⟨⟨⟨(R u71 (R u65 Z115 65) 71),Z4139,(R u71 (R u65 Z115 65) 71),(R u71 (R u65 Z115 65) 71)⟩,(R u71 Z1152 71),Z2360,Z3376⟩,⟨Z440,Z1409,(R u115 Z2627 115),Z3733⟩,⟨(R u7 Z701 7),(R u65 Z1682 65),Z2801,Z3910⟩,⟨(R u115 Z937 115),(R u48 Z2019 48),(R u57 Z3106 57),Z4013⟩⟩,⟨⟨(R u70 Z275 70),Z1212,Z2398,Z3446⟩,⟨(R Z496 u43 43),(R u29 Z1453 29),Z2688,Z3823⟩,⟨(R u96 Z768 96),(R u107 Z1783 107),Z2835,Z3936⟩,⟨Z989,(R u44 Z2128 44),Z3199,(R Z4036 u100 100)⟩⟩,⟨⟨(R u71 Z309 71),(R Z1294 u58 58),(R u57 Z2505 57),Z3521⟩,⟨(R Z578 u108 108),Z1526,Z2753,Z3860⟩,⟨(R u65 Z832 65),Z1892,(R (R Z2880 u52 52) u64 64),Z3969⟩,⟨Z1043,(R u48 (R u44 Z2236 44) 48),Z3257,Z4060⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z10 1),Z4068,(R u1 Z10 1),(R u1 Z10 1)⟩,(R u6 Z1063 6),(R u48 (R u44 Z2242 44) 48),(R (R Z3263 u123 123) u125 125)⟩,⟨(R u71 (R Z314 u69 69) 71),(R Z1318 u122 122),(R u121 Z2522 121),Z3546⟩,⟨(R u29 Z596 29),(R u29 Z1550 29),Z2760,Z3868⟩,⟨Z849,(R u6 Z1909 6),Z2896,Z3976⟩⟩,⟨⟨⟨Z35,Z4116,Z35,Z35⟩,Z1105,(R u48 Z2331 48),Z3321⟩,⟨(R u65 Z396 65),(R Z1371 u123 123),Z2573,Z3654⟩,⟨(R u70 Z667 70),(R u96 Z1635 96),Z2786,Z3897⟩,⟨Z895,(R u7 Z1978 7),(R u57 Z3000 57),Z3998⟩⟩,⟨⟨⟨Z188,Z4152,Z188,Z188⟩,Z1164,Z2372,Z3385⟩,⟨Z454,(R u96 Z1414 96),(R (R u115 Z2644 115) u123 123),Z3763⟩,⟨(R u71 Z720 71),Z1705,Z2806,Z3921⟩,⟨Z952,(R u57 Z2070 57),(R u57 Z3117 57),(R Z4020 u100 100)⟩⟩,⟨⟨(R u7 Z285 7),(R u57 Z1231 57),(R u107 Z2425 107),Z3495⟩,⟨(R u107 Z516 107),(R u29 Z1488 29),Z2706,Z3829⟩,⟨(R u1 Z795 1),Z1852,Z2840,Z3945⟩,⟨Z1000,(R (R (R Z2166 u105 105) u108 108) u122 122),(R (R Z3207 u122 122) u125 125),Z4044⟩⟩⟩,⟨⟨⟨⟨(R u1 Z17 1),Z4074,(R u1 Z17 1),(R u1 Z17 1)⟩,(R u6 Z1073 6),Z2283,Z3295⟩,⟨(R u7 (R u6 Z318 6) 7),Z1322,(R u121 (R u115 Z2529 115) 121),Z3566⟩,⟨Z610,(R u96 Z1566 96),Z2765,Z3876⟩,⟨Z863,(R u70 Z1938 70),Z2907,Z3980⟩⟩,⟨⟨⟨(R u70 (R u65 Z62 65) 70),Z4121,(R u70 (R u65 Z62 65) 70),(R u70 (R u65 Z62 65) 70)⟩,(R u7 Z1126 7),Z2339,Z3333⟩,⟨(R u65 Z411 65),(R u96 Z1402 96),(R Z2588 u122 122),Z3697⟩,⟨(R u70 Z674 70),(R u96 Z1639 96),Z2791,Z3903⟩,⟨Z900,(R u71 Z1994 71),(R (R (R (R Z3074 u28 28) u52 52) u58 58) u64 64),Z4006⟩⟩,⟨⟨⟨(R u6 Z256 6),Z4161,(R u6 Z256 6),(R u6 Z256 6)⟩,(R Z1187 u32 32),(R Z2381 u112 112),Z3417⟩,⟨Z463,(R u96 Z1418 96),(R u115 Z2675 115),Z3778⟩,⟨(R u71 Z727 71),Z1736,Z2815,Z3929⟩,⟨(R (R Z975 u28 28) u52 52),(R u57 Z2083 57),(R u57 (R u29 Z3124 29) 57),Z4027⟩⟩,⟨⟨(R u7 Z295 7),(R u121 Z1257 121),(R u48 Z2437 48),Z3506⟩,⟨Z554,Z1500,Z2729,Z3835⟩,⟨(R u1 Z808 1),Z1866,(R u115 Z2845 115),Z3949⟩,⟨Z1004,(R (R (R u107 (R Z2217 u105 105) 107) u108 108) u123 123),Z3231,Z4048⟩⟩⟩,⟨⟨⟨⟨(R u65 Z23 65),(R Z4104 u100 100),(R u65 Z23 65),(R u65 Z23 65)⟩,(R u70 Z1089 70),Z2304,(R u96 Z3303 96)⟩,⟨(R u71 (R u70 Z344 70) 71),Z1348,Z2548,Z3574⟩,⟨(R u6 Z635 6),Z1578,Z2771,Z3880⟩,⟨Z878,(R u70 Z1946 70),(R u57 Z2920 57),Z3984⟩⟩,⟨⟨⟨(R u7 (R u1 Z89 1) 7),Z4136,(R u7 (R u1 Z89 1) 7),(R u7 (R u1 Z89 1) 7)⟩,(R u71 Z1146 71),Z2346,Z3372⟩,⟨Z431,(R u96 Z1406 96),(R Z2593 u122 122),Z3710⟩,⟨Z682,(R u65 Z1673 65),Z2796,Z3907⟩,⟨(R u115 Z928 115),(R u71 Z2002 71),(R (R (R Z3101 u108 108) u122 122) u123 123),Z4010⟩⟩,⟨⟨⟨(R u70 Z271 70),Z4165,(R u70 Z271 70),(R u70 Z271 70)⟩,Z1202,(R u48 Z2390 48),Z3441⟩,⟨Z474,(R u29 Z1431 29),(R u115 Z2682 115),Z3806⟩,⟨Z735,Z1744,(R Z2832 u51 51),Z3933⟩,⟨Z979,(R u44 Z2121 44),(R (R Z3180 u58 58) u64 64),Z4031⟩⟩,⟨⟨(R u71 Z302 71),(R (R Z1291 u28 28) u58 58),(R u57 Z2493 57),Z3515⟩,⟨(R Z575 u108 108),(R u96 Z1522 96),(R Z2750 u125 125),Z3854⟩,⟨(R u65 Z826 65),Z1883,(R u115 Z2850 115),Z3957⟩,⟨(R Z1027 u5 5),(R (R u107 (R Z2222 u105 105) 107) u123 123),Z3245,Z4056⟩⟩⟩,⟨⟨⟨⟨(R u65 Z31 65),(R Z4110 u100 100),(R u65 Z31 65),(R u65 Z31 65)⟩,(R u70 Z1099 70),(R (R Z2327 u105 105) u125 125),Z3317⟩,⟨(R u1 Z377 1),Z1360,(R (R Z2565 u52 52) u58 58),Z3591⟩,⟨(R u6 Z644 6),(R u96 Z1617 96),Z2782,Z3884⟩,⟨Z886,(R u70 Z1951 70),(R u57 Z2927 57),(R Z3992 u100 100)⟩⟩,⟨⟨⟨(R u71 (R u65 Z125 65) 71),Z4148,(R u71 (R u65 Z125 65) 71),(R u71 (R u65 Z125 65) 71)⟩,(R u71 Z1153 71),Z2361,Z3378⟩,⟨Z443,Z1410,(R u115 Z2630 115),Z3735⟩,⟨(R u7 Z704 7),(R Z1687 u105 105),Z2802,(R Z3915 u100 100)⟩,⟨(R u115 Z939 115),(R u48 Z2025 48),(R u57 Z3110 57),Z4014⟩⟩,⟨⟨(R u70 Z277 70),Z1216,(R u107 Z2419 107),Z3470⟩,⟨(R u107 Z504 107),(R u29 Z1454 29),Z2691,Z3824⟩,⟨(R u96 Z771 96),(R u115 Z1784 115),Z2836,Z3938⟩,⟨Z990,(R u44 Z2132 44),Z3200,Z4037⟩⟩,⟨⟨(R u71 Z310 71),(R (R Z1295 u28 28) u58 58),(R u57 Z2506 57),Z3522⟩,⟨(R Z579 u108 108),(R Z1532 u93 93),Z2754,Z3861⟩,⟨(R u65 Z835 65),Z1895,(R (R Z2881 u52 52) u64 64),Z3971⟩,⟨(R (R Z1051 u69 69) u93 93),(R u44 Z2237 44),(R (R Z3258 u123 123) u125 125),Z4061⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z11 1),Z4070,(R u1 Z11 1),(R u1 Z11 1)⟩,(R u6 Z1065 6),(R u44 Z2243 44),Z3291⟩,⟨Z315,(R Z1319 u122 122),(R u121 Z2523 121),Z3550⟩,⟨(R u29 Z599 29),Z1552,Z2761,Z3873⟩,⟨Z854,(R u6 Z1923 6),Z2898,Z3977⟩⟩,⟨⟨⟨(R u6 (R u1 Z40 1) 6),Z4118,(R u6 (R u1 Z40 1) 6),(R u6 (R u1 Z40 1) 6)⟩,(R u7 Z1116 7),(R u48 Z2332 48),Z3325⟩,⟨(R u65 Z399 65),(R Z1372 u123 123),Z2579,Z3661⟩,⟨(R u70 Z668 70),(R u96 Z1636 96),Z2787,Z3900⟩,⟨Z896,Z1979,(R u57 Z3003 57),Z4001⟩⟩,⟨⟨⟨(R Z189 u100 100),Z4158,(R Z189 u100 100),(R Z189 u100 100)⟩,Z1170,Z2374,Z3386⟩,⟨Z457,Z1415,(R (R u115 Z2645 115) u123 123),Z3774⟩,⟨(R u71 Z721 71),Z1707,Z2808,Z3922⟩,⟨Z954,(R u57 Z2072 57),(R u57 (R u29 Z3118 29) 57),Z4021⟩⟩,⟨⟨(R u7 Z286 7),(R u121 Z1246 121),(R u107 Z2427 107),Z3500⟩,⟨(R u107 Z519 107),(R u29 Z1490 29),Z2713,Z3830⟩,⟨(R u1 Z798 1),Z1858,Z2841,Z3946⟩,⟨Z1001,(R (R (R Z2167 u105 105) u108 108) u122 122),(R (R Z3209 u122 122) u125 125),Z4045⟩⟩⟩,⟨⟨⟨⟨(R (R u1 Z18 1) u5 5),Z4075,(R (R u1 Z18 1) u5 5),(R (R u1 Z18 1) u5 5)⟩,(R u6 Z1076 6),Z2297,(R u96 Z3297 96)⟩,⟨(R u7 (R u6 Z319 6) 7),(R Z1344 u28 28),(R u121 Z2531 121),Z3568⟩,⟨(R (R Z627 u69 69) u93 93),(R u96 Z1567 96),Z2767,Z3877⟩,⟨Z868,(R u70 Z1940 70),Z2908,Z3981⟩⟩,⟨⟨⟨(R u70 (R u65 Z66 65) 70),Z4122,(R u70 (R u65 Z66 65) 70),(R u70 (R u65 Z66 65) 70)⟩,(R u7 Z1129 7),(R u48 Z2341 48),Z3335⟩,⟨(R Z417 u105 105),Z1403,(R Z2589 u122 122),Z3701⟩,⟨(R u70 Z676 70),(R u1 Z1649 1),Z2792,Z3904⟩,⟨Z903,(R u71 Z1997 71),Z3096,Z4007⟩⟩,⟨⟨⟨(R u6 Z257 6),Z4162,(R u6 Z257 6),(R u6 Z257 6)⟩,(R u96 Z1191 96),Z2382,Z3424⟩,⟨Z466,(R u96 Z1419 96),(R u115 Z2677 115),Z3780⟩,⟨(R u71 Z729 71),(R Z1741 u100 100),Z2820,Z3930⟩,⟨(R (R Z976 u28 28) u52 52),(R Z2086 u43 43),Z3158,Z4028⟩⟩,⟨⟨(R u7 Z296 7),(R u121 Z1258 121),(R u48 (R u44 Z2440 44) 48),Z3509⟩,⟨Z556,(R u96 Z1518 96),Z2738,Z3837⟩,⟨(R u1 Z811 1),Z1869,Z2846,Z3950⟩,⟨(R u29 Z1013 29),(R (R (R u107 (R Z2219 u105 105) 107) u108 108) u123 123),(R Z3232 u64 64),(R Z4051 u100 100)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),(R Z4106 u100 100),(R u65 Z25 65),(R u65 Z25 65)⟩,(R u70 Z1091 70),(R (R Z2323 u105 105) u125 125),(R u96 Z3305 96)⟩,⟨(R u71 (R u70 Z345 70) 71),Z1350,Z2551,Z3575⟩,⟨(R u6 Z638 6),Z1579,Z2776,Z3881⟩,⟨Z880,(R u70 Z1947 70),(R u57 Z2921 57),Z3985⟩⟩,⟨⟨⟨(R u7 (R u1 Z99 1) 7),Z4137,(R u7 (R u1 Z99 1) 7),(R u7 (R u1 Z99 1) 7)⟩,(R u71 Z1148 71),Z2348,Z3373⟩,⟨Z433,(R u96 Z1407 96),(R u115 Z2623 115),Z3725⟩,⟨(R u7 Z697 7),(R u65 Z1676 65),Z2797,Z3908⟩,⟨(R u115 Z931 115),(R u71 Z2003 71),(R (R (R Z3102 u108 108) u122 122) u123 123),Z4011⟩⟩,⟨⟨⟨(R u70 Z272 70),Z4166,(R u70 Z272 70),(R u70 Z272 70)⟩,(R u96 Z1204 96),(R u48 Z2392 48),Z3443⟩,⟨Z477,(R u29 Z1450 29),Z2684,Z3816⟩,⟨Z739,(R Z1745 u100 100),(R u115 Z2833 115),Z3934⟩,⟨Z981,Z2122,(R (R Z3181 u58 58) u64 64),Z4032⟩⟩,⟨⟨(R u71 Z303 71),(R (R Z1292 u28 28) u58 58),(R u57 Z2496 57),Z3517⟩,⟨(R Z576 u108 108),(R u96 Z1523 96),(R Z2751 u125 125),Z3858⟩,⟨(R u65 Z828 65),Z1886,Z2856,Z3961⟩,⟨Z1034,(R u48 (R u44 Z2234 44) 48),Z3246,Z4058⟩⟩⟩,⟨⟨⟨⟨(R u65 Z32 65),(R Z4111 u100 100),(R u65 Z32 65),(R u65 Z32 65)⟩,(R u70 Z1100 70),(R (R Z2328 u105 105) u125 125),Z3318⟩,⟨(R u1 Z379 1),Z1362,(R Z2566 u58 58),Z3593⟩,⟨(R u6 Z651 6),(R u96 Z1622 96),Z2783,Z3885⟩,⟨Z889,(R u7 Z1962 7),(R (R u57 Z2929 57) u58 58),Z3993⟩⟩,⟨⟨⟨(R u71 (R u65 Z126 65) 71),Z4149,(R u71 (R u65 Z126 65) 71),(R u71 (R u65 Z126 65) 71)⟩,(R u71 Z1155 71),Z2362,Z3380⟩,⟨Z448,Z1411,(R u115 Z2639 115),Z3749⟩,⟨(R u7 Z706 7),Z1693,Z2803,(R Z3916 u100 100)⟩,⟨(R u115 Z942 115),(R u48 Z2028 48),(R u57 Z3111 57),Z4015⟩⟩,⟨⟨(R u70 Z278 70),(R u57 Z1220 57),(R u107 Z2420 107),Z3472⟩,⟨(R u107 Z507 107),Z1481,(R Z2699 u100 100),Z3826⟩,⟨(R u96 Z777 96),(R u115 (R u107 Z1786 107) 115),(R u115 Z2837 115),Z3940⟩,⟨Z995,(R Z2142 u58 58),Z3204,Z4039⟩⟩,⟨⟨(R u71 Z311 71),Z1300,(R Z2511 u51 51),Z3524⟩,⟨Z580,Z1534,Z2755,Z3862⟩,⟨Z840,(R Z1900 u69 69),(R Z2883 u64 64),Z3973⟩,⟨(R (R Z1054 u69 69) u93 93),(R u44 Z2239 44),(R (R Z3259 u123 123) u125 125),Z4062⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z15 1),Z4072,(R u1 Z15 1),(R u1 Z15 1)⟩,(R u6 Z1067 6),(R u44 (R Z2247 u43 43) 44),Z3292⟩,⟨(R u7 (R u6 Z316 6) 7),(R Z1320 u122 122),(R u121 (R u115 Z2525 115) 121),Z3563⟩,⟨(R Z602 u5 5),Z1553,Z2762,Z3874⟩,⟨Z856,(R u6 Z1925 6),Z2903,Z3978⟩⟩,⟨⟨⟨(R u6 (R u1 Z41 1) 6),Z4119,(R u6 (R u1 Z41 1) 6),(R u6 (R u1 Z41 1) 6)⟩,(R u7 Z1120 7),Z2335,Z3327⟩,⟨(R u65 Z405 65),(R Z1373 u123 123),Z2583,Z3670⟩,⟨(R u70 Z670 70),(R u96 Z1637 96),Z2788,Z3901⟩,⟨Z897,(R u71 Z1988 71),(R u57 Z3012 57),Z4002⟩⟩,⟨⟨⟨(R Z190 u100 100),Z4159,(R Z190 u100 100),(R Z190 u100 100)⟩,Z1176,(R Z2377 u112 112),Z3388⟩,⟨Z459,Z1416,(R (R u115 Z2646 115) u123 123),Z3775⟩,⟨(R u71 Z723 71),Z1724,Z2810,Z3925⟩,⟨(R (R Z973 u28 28) u52 52),(R u57 Z2074 57),(R u57 Z3122 57),Z4023⟩⟩,⟨⟨(R u7 Z287 7),(R u121 Z1251 121),(R Z2432 u112 112),Z3501⟩,⟨Z521,(R u29 Z1491 29),Z2721,Z3832⟩,⟨(R u1 Z802 1),Z1860,(R u115 Z2843 115),Z3947⟩,⟨Z1002,(R (R Z2168 u105 105) u122 122),(R Z3210 u122 122),Z4046⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),Z4076,(R u65 Z21 65),(R u65 Z21 65)⟩,Z1079,Z2299,(R u96 Z3299 96)⟩,⟨(R u71 (R u70 Z342 70) 71),(R Z1345 u28 28),(R u121 Z2532 121),Z3570⟩,⟨(R (R Z632 u69 69) u93 93),(R u96 Z1569 96),Z2768,Z3878⟩,⟨Z873,(R u70 Z1941 70),Z2910,Z3982⟩⟩,⟨⟨⟨(R u70 (R u65 Z67 65) 70),Z4133,(R u70 (R u65 Z67 65) 70),(R u70 (R u65 Z67 65) 70)⟩,(R u7 Z1130 7),(R u48 Z2343 48),Z3339⟩,⟨Z421,Z1404,(R Z2591 u122 122),Z3703⟩,⟨(R u70 Z677 70),(R u1 Z1659 1),Z2793,Z3905⟩,⟨(R Z921 u51 51),(R u71 Z1999 71),(R (R (R Z3099 u108 108) u122 122) u123 123),Z4008⟩⟩,⟨⟨⟨(R u6 Z261 6),Z4163,(R u6 Z261 6),(R u6 Z261 6)⟩,(R u96 Z1194 96),(R u48 Z2385 48),Z3425⟩,⟨Z468,(R u96 Z1420 96),(R u115 Z2678 115),Z3783⟩,⟨(R u71 Z730 71),(R Z1742 u100 100),Z2821,Z3931⟩,⟨(R (R Z977 u28 28) u52 52),Z2117,Z3178,Z4029⟩⟩,⟨⟨(R u7 (R Z298 u5 5) 7),(R Z1263 u93 93),(R (R u48 Z2459 48) u64 64),Z3510⟩,⟨Z564,(R u96 Z1519 96),(R Z2747 u125 125),Z3839⟩,⟨(R u65 Z821 65),(R Z1875 u5 5),Z2847,(R Z3955 u100 100)⟩,⟨(R u29 Z1019 29),(R (R (R u107 (R Z2220 u105 105) 107) u108 108) u123 123),(R Z3233 u64 64),Z4052⟩⟩⟩,⟨⟨⟨⟨(R u65 Z26 65),(R Z4108 u100 100),(R u65 Z26 65),(R u65 Z26 65)⟩,(R u70 Z1093 70),(R (R Z2325 u105 105) u125 125),(R u96 Z3308 96)⟩,⟨(R u1 Z370 1),Z1351,(R (R Z2562 u52 52) u58 58),Z3579⟩,⟨(R u6 Z641 6),(R Z1586 u93 93),Z2780,Z3882⟩,⟨Z882,(R u70 Z1949 70),(R u57 Z2922 57),Z3986⟩⟩,⟨⟨⟨(R u7 (R u1 Z100 1) 7),Z4138,(R u7 (R u1 Z100 1) 7),(R u7 (R u1 Z100 1) 7)⟩,(R u71 Z1150 71),Z2354,Z3375⟩,⟨Z437,(R u96 Z1408 96),(R u115 Z2626 115),Z3729⟩,⟨(R u7 Z700 7),(R u65 Z1679 65),Z2800,Z3909⟩,⟨(R u115 Z933 115),(R u71 Z2004 71),(R (R Z3103 u108 108) u123 123),Z4012⟩⟩,⟨⟨⟨(R u70 Z273 70),Z4167,(R u70 Z273 70),(R u70 Z273 70)⟩,(R u96 Z1207 96),Z2396,Z3445⟩,⟨Z480,(R u29 Z1451 29),Z2686,Z3818⟩,⟨(R Z760 u32 32),Z1746,Z2834,Z3935⟩,⟨Z984,Z2124,Z3198,Z4033⟩⟩,⟨⟨(R u71 Z308 71),(R (R Z1293 u28 28) u58 58),(R u57 Z2497 57),Z3519⟩,⟨(R Z577 u108 108),Z1525,(R Z2752 u125 125),Z3859⟩,⟨(R u65 Z830 65),Z1890,Z2859,Z3965⟩,⟨Z1037,(R u48 (R u44 Z2235 44) 48),Z3247,Z4059⟩⟩⟩,⟨⟨⟨⟨(R u65 Z33 65),(R Z4112 u100 100),(R u65 Z33 65),(R u65 Z33 65)⟩,(R u70 Z1102 70),Z2329,Z3319⟩,⟨(R u1 Z383 1),Z1365,(R (R Z2567 u52 52) u58 58),Z3613⟩,⟨(R u70 Z661 70),(R u96 Z1623 96),Z2784,Z3886⟩,⟨Z892,(R u7 Z1967 7),(R u121 Z2943 121),Z3994⟩⟩,⟨⟨⟨(R u71 (R u65 Z127 65) 71),Z4150,(R u71 (R u65 Z127 65) 71),(R u71 (R u65 Z127 65) 71)⟩,(R u71 Z1156 71),Z2363,Z3382⟩,⟨Z450,(R u96 Z1412 96),(R (R u115 Z2641 115) u123 123),Z3756⟩,⟨(R u71 Z714 71),Z1696,Z2804,Z3917⟩,⟨Z945,Z2040,(R u57 (R u29 Z3112 29) 57),Z4016⟩⟩,⟨⟨(R u70 Z279 70),(R u57 (R u29 Z1223 29) 57),(R u107 Z2421 107),Z3473⟩,⟨(R u107 Z510 107),(R u29 Z1486 29),Z2700,Z3827⟩,⟨(R Z787 u112 112),(R u115 (R u107 Z1789 107) 115),(R u115 Z2838 115),Z3942⟩,⟨Z998,Z2161,(R (R Z3205 u122 122) u125 125),Z4041⟩⟩,⟨⟨(R u71 Z312 71),Z1303,(R u121 (R u115 Z2516 115) 121),Z3534⟩,⟨Z584,(R u29 Z1547 29),Z2758,Z3863⟩,⟨Z845,(R Z1901 u69 69),(R (R Z2884 u52 52) u64 64),Z3974⟩,⟨(R (R Z1056 u69 69) u93 93),(R u48 (R u44 Z2240 44) 48),(R (R Z3260 u123 123) u125 125),(R Z4065 u100 100)⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p2476860 ok2476860)
