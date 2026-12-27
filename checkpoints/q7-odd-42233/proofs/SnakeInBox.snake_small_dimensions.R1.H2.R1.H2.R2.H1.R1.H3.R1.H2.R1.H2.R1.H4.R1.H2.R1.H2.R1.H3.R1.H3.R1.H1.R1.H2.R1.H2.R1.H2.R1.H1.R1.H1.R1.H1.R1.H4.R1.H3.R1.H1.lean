import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H3_R1_H3_R1_H1_R1_H2_R1_H2_R1_H2_R1_H1_R1_H1_R1_H1_R1_H4_R1_H3_R1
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
private def s2398605 : Store4 := (node (node (node (node (node (lf 155655) (lf 1414162721943142426) (lf 62129722712165) (lf 12080685108)) (node (lf 139273) (lf 128106595147973) (lf 2039929) (lf 15033171985)) (node (lf 837756402579759250) (lf 53332287348809) (lf 3178773) (lf 123159932829786)) (node (lf 58827831861283) (lf 6510321745) (lf 3359063) (lf 58827831861283))) (node (node (lf 303109) (lf 68723570810925) (lf 132507057873069) (lf 15704563818)) (node (lf 10403111059) (lf 7315529805) (lf 2072763) (lf 109961363914776)) (node (lf 14832378013) (lf 123709622509721) (lf 3211553) (lf 136354743648356)) (node (lf 129754184655018) (lf 7181475939) (lf 3424613) (lf 129754184655018))) (node (node (lf 684626317392527492) (lf 55530236715075) (lf 925799) (lf 13422362631)) (node (lf 2080579607) (lf 62128917192777) (lf 141304224686305) (lf 126455917625396)) (node (lf 87046200935750735069642768) (lf 6107586587) (lf 3522869) (lf 87046200935750735069642768)) (node (lf 434227) (lf 15839592677) (lf 3482023) (lf 434227))) (node (node (lf 385041) (lf 118210990497987) (lf 1085497268139327664) (lf 16643981319)) (node (lf 88520954929301) (lf 14765719748) (lf 3514795) (lf 119860189937736)) (node (lf 55528894341157) (lf 15101305037) (lf 3506497) (lf 55528894341157)) (node (lf 12349513876) (lf 136905372803303) (lf 3219847) (lf 12349513876)))) (node (node (node (lf 1335429) (lf 4094124061) (lf 68726792478765) (lf 13422862408)) (node (lf 1187977) (lf 8560226109437932765320) (lf 206716307144792) (lf 15435874321)) (node (lf 6241361947) (lf 48934106505241) (lf 3227927) (lf 131956025983066)) (node (lf 1053937981860438178) (lf 53332555800609) (lf 3391835) (lf 1053937981860438178))) (node (node (lf 1613957) (lf 21475328048) (lf 139104396091621) (lf 16644087928)) (node (lf 29139004497941) (lf 13758980293) (lf 138554170359994) (lf 125354526933016)) (node (lf 253979) (lf 16711950553) (lf 3408169) (lf 136354877866086)) (node (lf 385063) (lf 6913024067) (lf 3424615) (lf 385063))) (node (node (lf 630801) (lf 13490495683) (lf 876591) (lf 14630469639)) (node (lf 84023517438318590189256710) (lf 132506252353737) (lf 141304157634784) (lf 138550545711156)) (node (lf 2617548835) (lf 53332555817037) (lf 3473719) (lf 2617548835)) (node (lf 483379) (lf 1892455) (lf 3391859) (lf 483379))) (node (node (lf 1215997190170869766) (lf 127008023109831) (lf 958547) (lf 10200743953)) (node (lf 101715094446217) (lf 14765555860) (lf 3178765) (lf 128656283091016)) (node (lf 843815) (lf 16980353181) (lf 3195205) (lf 843815)) (node (lf 20804157462) (lf 132506789388489) (lf 3441021) (lf 20804157462)))) (node (node (node (lf 1597575) (lf 68723570860085) (lf 68727060930637) (lf 14630821978)) (node (lf 1543675923) (lf 50032947060803) (lf 141303956054201) (lf 16107044881)) (node (lf 4093878293) (lf 66526963769369) (lf 3473689) (lf 126458870415456)) (node (lf 3020251173) (lf 141302345474209) (lf 3318163) (lf 3020251173))) (node (node (lf 319495) (lf 4765294659) (lf 139104396091565) (lf 1105937)) (node (lf 10537312403) (lf 14832738501) (lf 1711436585663037532) (lf 136349643374616)) (node (lf 10671579287) (lf 16711884953) (lf 3522857) (lf 138554169589866)) (node (lf 401455) (lf 59930162274341) (lf 3195245) (lf 401455))) (node (node (lf 1286289) (lf 15369576645) (lf 7584194609) (lf 15301640199)) (node (lf 711652314142883974) (lf 5839151171) (lf 3195139) (lf 123157785346106)) (node (lf 87650737709102135901454371) (lf 68725718605853) (lf 3391803) (lf 87650737709102135901454371)) (node (lf 1482805) (lf 15571148998) (lf 3375481) (lf 1482805))) (node (node (lf 1302663) (lf 40136939708425) (lf 679987) (lf 12482723857)) (node (lf 7969822190145161560200) (lf 5839052823) (lf 3293453) (lf 119861129461846)) (node (lf 95668720124038) (lf 794711) (lf 3408201) (lf 95668720124038)) (node (lf 136901614280857) (lf 1080992019110461640) (lf 3383707) (lf 136901614280857)))) (node (node (node (lf 873787397950718084) (lf 4094074909) (lf 110016382146554406048989228) (lf 15301910628)) (node (lf 3422740499) (lf 1679437) (lf 140754200232120) (lf 16912449553)) (node (lf 10805813403) (lf 16711885015) (lf 3244315) (lf 138553498501216)) (node (lf 7315267629) (lf 1153045214430625952) (lf 3490145) (lf 7315267629))) (node (node (lf 1368199) (lf 13624713411) (lf 9298240007368016167084) (lf 12080021511)) (node (lf 12147990677) (lf 13893198023) (lf 17249050845) (lf 117659824472116)) (node (lf 2214830105) (lf 1794139) (lf 3375413) (lf 2214830105)) (node (lf 7583703085) (lf 13134604253569890156580) (lf 3309935) (lf 7583703085))) (node (node (lf 1679517) (lf 47833655337027) (lf 141303419347153) (lf 15704342535)) (node (lf 10330573015638421454868) (lf 12470404365078690807826) (lf 3350935) (lf 131953878499386)) (node (lf 55528894275619) (lf 15101305051) (lf 3375425) (lf 55528894275619)) (node (lf 11363716796102272647188) (lf 15503769766) (lf 3473785) (lf 11363716796102272647188))) (node (node (lf 1695903) (lf 12101424440460528091144) (lf 8121131061) (lf 14362001425)) (node (lf 50031738707987) (lf 118761685827734) (lf 3244303) (lf 128657222615126)) (node (lf 162730271342600) (lf 712735) (lf 3195211) (lf 162730271342600)) (node (lf 1531963) (lf 59930565173291) (lf 1089553) (lf 1531963))))) (node (node (node (node (lf 548871) (lf 104466155389082) (lf 68727060930667) (lf 12482723845)) (node (lf 270353) (lf 128107132035269) (lf 206716307144792) (lf 15033573472)) (node (lf 981871590655615122) (lf 66526963769431) (lf 3195157) (lf 125358956118106)) (node (lf 10994736874783114616866) (lf 6510321697) (lf 3473751) (lf 10994736874783114616866))) (node (node (lf 565253) (lf 68723570810909) (lf 139104127639781) (lf 16107044869)) (node (lf 1220629) (lf 6241755205) (lf 1925339) (lf 117657945423896)) (node (lf 14832345237) (lf 136903762043081) (lf 3277089) (lf 138553766936676)) (node (lf 1433647) (lf 6778806339) (lf 3457381) (lf 1433647))) (node (node (lf 900799099506311300) (lf 55530505150531) (lf 925743) (lf 13422878792)) (node (lf 5838675991) (lf 12396644407632368042000) (lf 141303956250849) (lf 128654940913716)) (node (lf 123705863954585) (lf 12765561280206010400794) (lf 3359031) (lf 123705863954585)) (node (lf 3959857203) (lf 15571132612) (lf 3506545) (lf 3959857203))) (node (node (lf 253959) (lf 127007486189767) (lf 1153054011597390000) (lf 16644104312)) (node (lf 101715094462613) (lf 120960776175764) (lf 3547567) (lf 123158724870216)) (node (lf 1368103) (lf 16980386013) (lf 3522881) (lf 1368103)) (node (lf 12349513876) (lf 132506789404873) (lf 3375485) (lf 12349513876)))) (node (node (node (lf 1597573) (lf 8389107771) (lf 68727060930661) (lf 14362001413)) (node (lf 1319057) (lf 8560262138234951729288) (lf 25233924184) (lf 15436226662)) (node (lf 2214830101) (lf 66526426882073) (lf 3375385) (lf 136354072559706)) (node (lf 1053944579064422562) (lf 53332555735073) (lf 3277149) (lf 1053944579064422562))) (node (node (lf 1105927) (lf 21475328032) (lf 132507057823949) (lf 16912449541)) (node (lf 10182728842672787832836) (lf 14027432133) (lf 2072701) (lf 126454038577176)) (node (lf 253975) (lf 15101272217) (lf 3424553) (lf 138553901154406)) (node (lf 11879702695) (lf 6913024035) (lf 3457383) (lf 11879702695))) (node (node (lf 368669) (lf 13758931139) (lf 843823) (lf 14630838362)) (node (lf 118207768879251) (lf 8855378520966094717072) (lf 141304157569248) (lf 109963645616186)) (node (lf 2885984291) (lf 68725987057755) (lf 3506487) (lf 2885984291)) (node (lf 417827) (lf 6913024039) (lf 3424627) (lf 417827))) (node (node (lf 1302673) (lf 8486430125394151096454) (lf 958515) (lf 10201735192)) (node (lf 7969714099905612644488) (lf 120960776175764) (lf 3195149) (lf 131954818023496)) (node (lf 6912532515) (lf 9298167940976811278492) (lf 3342661) (lf 6912532515)) (node (lf 170427658059798) (lf 136904835899593) (lf 3473789) (lf 170427658059798)))) (node (node (node (lf 1335443) (lf 68723570860077) (lf 68727060930605) (lf 15033171973)) (node (lf 1812111379) (lf 1486246157188956235) (lf 136904835801273) (lf 16107315312)) (node (lf 6241361941) (lf 66526426767385) (lf 3490073) (lf 128657893703776)) (node (lf 4094009387) (lf 1153045214430691536) (lf 3342687) (lf 4094009387))) (node (node (lf 581639) (lf 5033730115) (lf 139104127590605) (lf 1187975)) (node (lf 12147925139) (lf 15906480325) (lf 1711436585663037500) (lf 138548666662936)) (node (lf 12819095703) (lf 136904298930377) (lf 3195179) (lf 136355548954736)) (node (lf 7583703087) (lf 13134604257418382426180) (lf 3309933) (lf 7583703087))) (node (node (lf 1417361) (lf 15369609413) (lf 1657386792527724592) (lf 15301927012)) (node (lf 963857191810515078) (lf 5839151123) (lf 3219847) (lf 125356808634426)) (node (lf 11409866915) (lf 68725987057741) (lf 3440955) (lf 11409866915)) (node (lf 11363464594523139899412) (lf 15571148966) (lf 3408249) (lf 11363464594523139899412))) (node (node (lf 1433735) (lf 48933703852101) (lf 1666395640378834994) (lf 12483436602)) (node (lf 1269787) (lf 12617969311018801217558) (lf 3326221) (lf 123159664394326)) (node (lf 3288653861) (lf 794655) (lf 3424585) (lf 3288653861)) (node (lf 12416614552) (lf 1117024664621449416) (lf 1105925) (lf 12416614552)))) (node (node (node (lf 1089541) (lf 8389107765) (lf 110016824881924623630434348) (lf 15435874309)) (node (lf 5570224147) (lf 7315497035) (lf 136904768684216) (lf 16912621692)) (node (lf 10537361557) (lf 14564384921) (lf 3277083) (lf 126459138850916)) (node (lf 4094009381) (lf 1153045214162190496) (lf 3514795) (lf 4094009381))) (node (node (lf 1630343) (lf 13624729795) (lf 9298226494919463764140) (lf 12080701492)) (node (lf 6641530511650192507012) (lf 1712209) (lf 140754468831452) (lf 119858847760436)) (node (lf 53328528777241) (lf 6241869907) (lf 3391797) (lf 53328528777241)) (node (lf 925745) (lf 13134604257418382180388) (lf 3408241) (lf 925745))) (node (node (lf 1679533) (lf 56629748359235) (lf 141303419314385) (lf 15704580202)) (node (lf 10330573011789929414664) (lf 14832836805) (lf 3416479) (lf 136351925076026)) (node (lf 3557138469) (lf 139103322218715) (lf 3408193) (lf 3557138469)) (node (lf 93091568025196665124454420) (lf 132506789404901) (lf 3506553) (lf 93091568025196665124454420))) (node (node (lf 1695919) (lf 12101460469257547055112) (lf 8389566565) (lf 14362484822)) (node (lf 10404224882845128286226) (lf 118761685827734) (lf 3260687) (lf 131955757547606)) (node (lf 162730942447624) (lf 1576312652178309150) (lf 3211601) (lf 162730942447624)) (node (lf 1414163272303001642) (lf 7181459499) (lf 10200743941) (lf 1414163272303001642))))) (node (node (node (node (lf 9518817198302440767492) (lf 4094124085) (lf 68726792478821) (lf 12483338298)) (node (lf 401425) (lf 128107668906181) (lf 25233924212) (lf 15301640209)) (node (lf 2214830107) (lf 53332287348761) (lf 3227925) (lf 126458467762266)) (node (lf 102815948431523) (lf 6510288929) (lf 3490135) (lf 102815948431523))) (node (node (lf 1122437) (lf 12819218590) (lf 130307900350669) (lf 16107217008)) (node (lf 15944596496403) (lf 7315497029) (lf 1925307) (lf 119856968712216)) (node (lf 2214846491) (lf 136903762043033) (lf 3457315) (lf 128658296356966)) (node (lf 401455) (lf 6778806307) (lf 3359079) (lf 401455))) (node (node (lf 237585) (lf 55530505183301) (lf 876647) (lf 14362001415)) (node (lf 5838659603) (lf 12396716473473078755344) (lf 1157563659344281824) (lf 131953475846196)) (node (lf 123705863938201) (lf 120960977551514) (lf 3408183) (lf 123705863938201)) (node (lf 3557187619) (lf 15839568068) (lf 3539313) (lf 3557187619))) (node (node (lf 385031) (lf 127008023060679) (lf 1153054011328954544) (lf 16912449543)) (node (lf 101715631349911) (lf 14765719700) (lf 3383707) (lf 125357748158536)) (node (lf 319523) (lf 15101304989) (lf 3547567) (lf 319523)) (node (lf 1482900) (lf 136904835915977) (lf 3391869) (lf 1482900)))) (node (node (node (lf 1204359) (lf 33539064504365) (lf 62129722662989) (lf 14362386518)) (node (lf 1450129) (lf 8560262142083443769480) (lf 141303956185305) (lf 15704342545)) (node (lf 4093911069) (lf 66526963769417) (lf 3408153) (lf 138553095848026)) (node (lf 1417261) (lf 12986944727638820388896) (lf 3342685) (lf 1417261))) (node (node (lf 73735) (lf 21475229728) (lf 132507057823917) (lf 16912523388)) (node (lf 10182836931262867980292) (lf 14832771277) (lf 68727329366077) (lf 128653061865496)) (node (lf 10805829787) (lf 16711885001) (lf 3457321) (lf 131957099724906)) (node (lf 11745452199) (lf 7181459523) (lf 3506535) (lf 11745452199))) (node (node (lf 630813) (lf 15369543875) (lf 1648379043383132206) (lf 15033171975)) (node (lf 118208171548823) (lf 8855446076609906966672) (lf 3162371) (lf 117660227125306)) (node (lf 3422871587) (lf 53332555816989) (lf 3522871) (lf 3422871587)) (node (lf 417811) (lf 1612345298024710182) (lf 3539315) (lf 417811))) (node (node (lf 1433745) (lf 8486466157489704943750) (lf 811091) (lf 12080021521)) (node (lf 7969822186296669536392) (lf 1761367) (lf 3244301) (lf 136352864600136)) (node (lf 6912598055) (lf 6510305367) (lf 3227975) (lf 6912598055)) (node (lf 20804059158) (lf 136905372803273) (lf 3506557) (lf 20804059158)))) (node (node (node (lf 1597587) (lf 68723570860061) (lf 68726792429645) (lf 15033475168)) (node (lf 3422724115) (lf 981897982156300482) (lf 140754200363224) (lf 16643981329)) (node (lf 6241624093) (lf 15101272279) (lf 3162395) (lf 131956428636256)) (node (lf 7315234859) (lf 1013430876934635680) (lf 3440993) (lf 7315234859))) (node (node (lf 1122439) (lf 97322144410151951708749891) (lf 139104127590573) (lf 10200743943)) (node (lf 10537345173) (lf 14027448523) (lf 1711436585662906428) (lf 102266661453876)) (node (lf 1318945) (lf 136904298930329) (lf 3260715) (lf 138554572243056)) (node (lf 401453) (lf 13134604257418382426148) (lf 3342701) (lf 401453))) (node (node (lf 1679505) (lf 8412634141899923931268) (lf 141303419347177) (lf 15435874311)) (node (lf 1253401) (lf 6107586627) (lf 3227907) (lf 126456320278586)) (node (lf 3557072931) (lf 68725987057693) (lf 3522875) (lf 3557072931)) (node (lf 11363716799950764785700) (lf 127558852591782) (lf 3424633) (lf 11363716799950764785700))) (node (node (lf 1695879) (lf 44535120437257) (lf 8389599349) (lf 13422362641)) (node (lf 50029725442067) (lf 14497276102) (lf 3162383) (lf 125358687682646)) (node (lf 3288653833) (lf 745559) (lf 3457353) (lf 3288653833)) (node (lf 16644513972) (lf 1925227) (lf 1089543) (lf 16644513972)))) (node (node (node (lf 73733) (lf 8389107757) (lf 132507057873125) (lf 15436128358)) (node (lf 10134659219) (lf 5436448837) (lf 2072811) (lf 98966247473176)) (node (lf 14832345243) (lf 123709622509769) (lf 3490077) (lf 128658162139236)) (node (lf 7315234853) (lf 9445746396616225063072) (lf 3539297) (lf 7315234853))) (node (node (lf 4899151881) (lf 1613893) (lf 925803) (lf 12482723847)) (node (lf 1237015) (lf 53331750395977) (lf 141304224751857) (lf 123157382692916)) (node (lf 6509830173) (lf 6241869851) (lf 3424565) (lf 6509830173)) (node (lf 97318457409680) (lf 130307766132933) (lf 3441009) (lf 97318457409680))) (node (node (lf 918828892453732484) (lf 56630687899719) (lf 141303419314353) (lf 16107044871)) (node (lf 10330573015638421454856) (lf 14564237461) (lf 3449251) (lf 138550948364346)) (node (lf 6778363941) (lf 16980353243) (lf 3440961) (lf 6778363941)) (node (lf 11363716799950764670996) (lf 136904835916005) (lf 3539321) (lf 11363716799950764670996))) (node (node (lf 927837191354318982) (lf 12101460473106039095304) (lf 8389566517) (lf 14630469649)) (node (lf 10404368998033204142098) (lf 14430027926) (lf 3293455) (lf 136353804124246)) (node (lf 162730942431240) (lf 1843297) (lf 3342673) (lf 162730942431240)) (node (lf 1414163272303001626) (lf 129758144315562) (lf 10201636888) (lf 1414163272303001626))))) (node (node (node (node (lf 1204357) (lf 4094124077) (lf 68726792478797) (lf 13422362629)) (node (lf 663569) (lf 7969930299079227113608) (lf 206716307144792) (lf 15302008932)) (node (lf 1946378261) (lf 66526426882121) (lf 3277077) (lf 128657491050586)) (node (lf 129204227498147) (lf 6510223393) (lf 3539287) (lf 129204227498147))) (node (node (lf 1220741) (lf 4094042145) (lf 130307900350637) (lf 16643981317)) (node (lf 29138736029715) (lf 7315628109) (lf 1794235) (lf 123155503644696)) (node (lf 270367) (lf 15101272265) (lf 3375401) (lf 131956831289446)) (node (lf 385067) (lf 7181492323) (lf 3408231) (lf 385067))) (node (node (lf 368657) (lf 11953832472922519257092) (lf 7181492271) (lf 14362402902)) (node (lf 5838725143) (lf 132506252353741) (lf 141304157634800) (lf 136351522422836)) (node (lf 725166411895472272) (lf 1810525) (lf 3424567) (lf 725166411895472272)) (node (lf 3557187603) (lf 129757943210180) (lf 3359091) (lf 3557187603))) (node (node (lf 385055) (lf 127008023044291) (lf 958563) (lf 16912539772)) (node (lf 101715631349909) (lf 14497120404) (lf 3227913) (lf 126457259802696)) (node (lf 385063) (lf 16980353229) (lf 3359043) (lf 385063)) (node (lf 20804157478) (lf 136905372803301) (lf 3416479) (lf 20804157478)))) (node (node (node (lf 1335431) (lf 33539064504349) (lf 62129722662957) (lf 14630469637)) (node (lf 1712273) (lf 8560262142083443753096) (lf 141303956185273) (lf 15704662122)) (node (lf 6241394717) (lf 53332287234073) (lf 3424537) (lf 125359358771296)) (node (lf 3288703019) (lf 141302345474257) (lf 3162463) (lf 3288703019))) (node (node (lf 188423) (lf 175925887369248) (lf 139104396091597) (lf 1187847)) (node (lf 10268876947) (lf 15906513101) (lf 68726792364093) (lf 131951596797976)) (node (lf 10805829783) (lf 14564270233) (lf 3506473) (lf 136355146301546)) (node (lf 1450033) (lf 1876069) (lf 3539303) (lf 1450033))) (node (node (lf 9887797121271134814212) (lf 13758963909) (lf 1974385) (lf 15033491552)) (node (lf 118208171532435) (lf 6107619411) (lf 3187075) (lf 119859250413626)) (node (lf 6644129827) (lf 68725718605901) (lf 3359035) (lf 6644129827)) (node (lf 3959840787) (lf 128108608413863) (lf 3252619) (lf 3959840787))) (node (node (lf 1695889) (lf 1646665) (lf 811059) (lf 12080783412)) (node (lf 7969822190145161576584) (lf 5839151175) (lf 3260685) (lf 138551887888456)) (node (lf 127005338427555) (lf 794715) (lf 3342663) (lf 127005338427555)) (node (lf 170427658059798) (lf 1117024664621465828) (lf 3539325) (lf 170427658059798)))) (node (node (node (lf 1597603) (lf 4094074925) (lf 68726792429613) (lf 15301640197)) (node (lf 1812127763) (lf 1053955576194228418) (lf 140754200363192) (lf 16644186232)) (node (lf 85837127663781805736280084) (lf 14564384969) (lf 3195163) (lf 136354475212896)) (node (lf 3288703013) (lf 1153045214430691488) (lf 3473761) (lf 3288703013))) (node (node (lf 1237127) (lf 13356277955) (lf 9298240007368016167116) (lf 10201653272)) (node (lf 12147957909) (lf 14027448519) (lf 1711436585126035516) (lf 109963242962996)) (node (lf 2214846489) (lf 136903761928345) (lf 3309867) (lf 138555109113976)) (node (lf 7583703085) (lf 13134568224772871192612) (lf 3285391) (lf 7583703085))) (node (node (lf 1417373) (lf 1630279) (lf 132507057856721) (lf 15436144742)) (node (lf 18143619768329) (lf 6107586579) (lf 3326211) (lf 128655343566906)) (node (lf 6778298403) (lf 12839366271999406604316) (lf 3350935) (lf 6778298403)) (node (lf 11363716799950764785684) (lf 127558852591782) (lf 3449251) (lf 11363716799950764785684))) (node (node (lf 1433759) (lf 12101460473106039095364) (lf 8121131109) (lf 13422960712)) (node (lf 50031738740763) (lf 14497276054) (lf 3211535) (lf 126458199326806)) (node (lf 3288637449) (lf 745503) (lf 3490121) (lf 3288637449)) (node (lf 16644513944) (lf 7315742763) (lf 1187845) (lf 16644513944)))) (node (node (node (lf 172037) (lf 8389107741) (lf 132507057873101) (lf 15704342533)) (node (lf 10403094675) (lf 6241787981) (lf 2072795) (lf 102264782405656)) (node (lf 10805813397) (lf 136904298930391) (lf 3178785) (lf 131956697071716)) (node (lf 7315365933) (lf 6913040483) (lf 3391845) (lf 7315365933))) (node (node (lf 79791760533807327459983364) (lf 42336097181763) (lf 7584178223) (lf 12483354682)) (node (lf 1677910035) (lf 62127843418185) (lf 141304224751841) (lf 125356405981236)) (node (lf 6509830169) (lf 51133398278171) (lf 3473717) (lf 6509830169)) (node (lf 131953275027600) (lf 129757943210180) (lf 3457393) (lf 131953275027600))) (node (node (lf 253969) (lf 12027736550504384708614) (lf 132506789224625) (lf 16107233392)) (node (lf 10330573015638421438472) (lf 14832672917) (lf 3482023) (lf 117661166649416)) (node (lf 6778429477) (lf 14832853149) (lf 3473729) (lf 6778429477)) (node (lf 1507509) (lf 128108608659657) (lf 3187075) (lf 1507509))) (node (node (lf 1187857) (lf 12101460473106039078920) (lf 7852564533) (lf 14630920282)) (node (lf 120407194837147) (lf 1777753) (lf 3326223) (lf 138552827412566)) (node (lf 1400875) (lf 6510321753) (lf 3227987) (lf 1400875)) (node (lf 1414163272302936090) (lf 1941613) (lf 12080021509) (lf 1414163272302936090))))))
set_option maxRecDepth 524288 in
private def p2398605 : Prog := (q (q (q (q (ReplayFast.packedGroup 6 0x1f7a3bcc4a5087a1a3a2a3c2610d0e1a6c1a3847b090a174c2f385e5096214b4202884c84c320ec41c805100aa0dac34d8851068e151c34b847504c219bc319c4850ba6144e2f385e5108d09861a3884b0d2e023c045839b0d3618cc03782f505ee02f4263826104d60fa43bc426188ea08dc13082e70cee028c05b866b090a0c4c2ed859b0a2600f406d484b811e022c1cd884b07b6131a425c69b0d2e11d424285d30bce179441884b08a8f023c045839b00da01ac31984c30eca0bd42a3847d0cde209c424884b07ba0344009817107a5212e035863300de09ac00a80d08a8f1a4c42a86730a8e20d44254547817a151c349485787ba0f4a42ac0bd0a5a151e2f485d70a8e110434583dd07a6058c0f648538626122a3d7c4750f5e14b2428c67f109f0dd433d484d8ce6212e252868e90930fac3bc4847843611f425a4839897220ec41c867e8ef3023c04487789073023c045839b107116fe2e085be908b0f741e0484187d210c241dc83b1082136a403c401100d210e2a581e889f313e4034484186ea19fa41fc25d05e520f61ed83be907719fc41cc36f0d0520de2e8848a8b33166c2cc4835880612c2419c2570ff5209e045808903e20cc441347e18fc21792418c3ff078120be10884b4905b09441e2482b88ea12122eac4750e7a102c2ea48298bde1e3c0ea4827816e03c2412c5d509091ebe3d785e88f1302f43c448238382075240ec0a3103913862708598904307dc0f1481f83ea02dc0fb481d847a0b9a40dc47f02be1da240cc15f0771205e19284e4902b09941f283230519204e2eb85468b53175c2d444e1900213842e1454b8b0a166c2a5481182be074a407c1bb02f520363cb81e89017174c24148098ec20ed2403c3a10769201624f836f0cfd158e11584e389c6158a401c1c903d11cfe39f85a090030b0422947ff848a0eca3adc3470eb51ff620284b28ff705a41e6454381ba142e2a185f10a151fe618c867a8fef0dc434147f588ee0e8420083b289a3178426847f3827e08ba3abc75700d11fc60e081e88fdf02a40eb47ed840a08aa3a0c1c3040a1d32274c4e9009d17563a085d489b70c5433d44cf8ba6136c2f28748899b133c26647eb80d2113427e85910b711fa63c383b48fcf0abc15583be82df05bc1e947e584d20f423f1c26707a11f5e01e80de8f9b127c1b7870a8f2b0c6c17c45418a821e5424245758b8215d23c6c4790042007c0e0878d090d1e9e0b183d88bf702dc0f245a584a20baa29dc61f080a185a294c331093113960f8849888a3189c3eb85ff08a214a4233847f0c2e164c2fd8331017a14ec305849507d60f743d386070c36149c12e84e48a77125417c83dd0f4e095c30d852709cb05a427285a5079914a62c985fb0fae17fc010801f0382076429d84db0a521e9c19884948f4f008400e87a688a3189c3eb85ff08a211f431584bf0c261f2c1b8860a88a3189c3eb85ff0f9a0dc430984bf098618ac22886228fc3179c29447cd8f9a189a3efc1bb045116062f885808fbb0cc424d47a78f4e05e23edc1bb02f91f661f083e70f911f5e2c987670bf5164e06185928f9f0b7c0f2479589c617722c7c5df0b1d164e30580bd0f2a1f5c31387cf003e007406f851309c2176c24544ff8b26136603484d909fd1f5e06187cc8fab08440fe47c98c361f2430b47d3846e09aa3e7c0c30f9d1f46215805c8f9f182c05e82ff05ed14c627185308a57175c29547cd8c161f2e05e87648f6b1ed42a147c9804600843bf443184a20efa217c42f08611f1e39f853c87770e7c1e643b7876e119c1dd47c58b3e14a23ccc021003e11e43cc47c384ca0f423e0c3e109291efe2ad87bd8bce14ea2cfc5e70b3d10c6218805c8f771d3c29347b98b36144a3dbc3ed09291ed6272852702f11ece12883c28f63150c2f885588f5f121426ec4dd0ba914562ef85148f5b17542eb855c8f5711d424347a980d203f427b85178bc2145a3d3c021003a05a40be861b03760f8431144518042007c10d81d30a7614f426d84dd0ab617a41148451096514b610584b489bf137c29647a588e614e42f885c6886b10d402e47a3896a1e862e9879f8bce17923cec31909351e6e18c84988f33070c0ec47978e9e14e23cac13f0f26184a0eec1dd0a591e4e18a82f68f2311e43c6478f89c615023c6c5d30bce14ec0ec478b897e12623c4c25705f11e1e2d1853e8f0b09441b182e08f0717542eb85bc8f030d2c25a477f873e0ee23bec57503bb17042ec41d383a611ac0ee477b83f6153e272854e8ef30944147477787ba12522bbc4e10aed1dd619684948adb173c2b64773862e0be23a2c7450a751dc626184948edf11e424445358b6e14d23b6c1c3042207523b5c1c102d207641e685390be216923b4c39f07691d9e05b81f103c11d9618c82f68ec70f0c1e082b3085a01723a4c47d0e911d862cf87458bce174a2d5c54902db17042d5416b82d605b43a280048b47137c2d1475f818607a23aec16903cd1d6e11e82e88eb3136c29d81d68eaf13dc269c04f09a613aa266c4cd00091d56002804f099a177c274475383ce1d462e8874f8be2150a3a6c47903a91d2e2058749843612ca3a3c26505e91d1603484d10bc213da3a1c4f700d11d06258873f89ba17a239ec47709091cee05b82e68e731ce4379830d0dbd1ce618183070dc5) (ReplayFast.packedGroup 6 0x22cc45dc36f0d750b5e16b84d49167054432388b30cb622da45cc41b009e16d2459c8b3116f0dbc38148b582e6219a459c1c306de1c2c3b280bd116320342eb48af861e00f427c827d04fe15b4456c23104bd22a618c8494913b1a2432a8756903b167c3de83b9103a076232dc4850cb6174a0a8c89d11521c6438086bd093a0ddc38987170d02184c32684850ba617640a88711087a228c38a48a986de22a438648ab888a1c12454c49d0e0e1114382843d11461c22453c3db0781228e1ed88a283030eb40b5c2d50aa905460e183a70aaa0b5c16a816b088e13e426a818102aa0542452c31b05c1228e21483c091431f7c399489f841a056c3a6489d913a191a3f9c1bb0fe5227618c849507ba0f9c44b836f11371c5444cc4410e21225e384889588821c12449c01f004207621dec2e1077a12ea448c23d0785223e21183c0911b10a4445c3e7078122261f584948f9b03f405585050a3119fe1ee83d08ccf1af41b886b88cc70f8424b465f8a0a13b232dc7bd0bad195e1f284948ca70f84388464f8cfe0044006800f00f9192e0dd85ca8a13142427c4005800a15ba2ebc2050bad191e323870106ea1bca323c36f06e21bc2321c7cd0e2d18fe10582288c7700f40be4637807600dc17c46318bbe18b620283b28c530e841d946218c421cb4202871e8c4b1894314830d06261a9a314c6e306221a82312c7170d620c3c37646058c221812021c08900851886201840b0e391876387834b0e05184630886f306161a9a30cc2e702460b82308c30306221a8a304c5b70606171a302c7170dfa0c1435845f98d7a1ae418186c68beb084420585f10f8e12ca2f9c03b00720f622f8c15f0ed9179e19685e187ca126a2ebc1c302be07522e7c32d0b9b0fac24d45cb839205a40f387b1045117260ae87688033189400c45c78c1a17322e0c62d0b9516de30a85c88b6318a42e3459b8c4217022c8c6090b6d162630085b08b0b17f42cd457f8c3a16422bcc6190b11155e302858480fb18442bf40358bf215e2012c025006900ae2fa802a8037006c2ab4043804a010a020c025008100fe040802d007d0046008807c801f003c03e400d801a01f200cc65f0031173632380188b97199c00c45c98c9e00622e3c6630031170632d80188b6f190c00c45b18c7600622cdc6370031164632b80188b13194c00c45858c7e00622bfc64b003115e6318801880e701cc00c407180e2006201dc03b003100e601c8018806b00d400c402b805600622abc5f3003101d603a8018806f00dc00c404f8aae013a002c557000901a62c8806889df16dc27744d78b6e135a16cc5cf05b113562e784d48a13173c28445058b9e1412273c5cf09cd159e2f085b08acb17842bc45338bc214ca281c5e10a0513ee2eb84fa8aab179c2e445518bce1622292c5e70aa113ce2f884f2846b17c411a451d8aca155208bc59b022d13f62cd858482a317040a844738b9a11ca27dc5cb08e513ce2e3847285b315fc16c42358ace08d20a8c52502a1045e28e811680d313f403444ef89f601a2027c4f3009d13b6276804e89af13bc027400589ae001226ac4d500091fe620587f8910f00c40b5474b88f61d2a440c47d11011ff623d87fc905f11f4417476d88fa1db2064c02f0191050604181408157007c05540ad803e02b212fc03304bd091e01182468587021c161403f803a00fa162c08705891f4e01d87d284db00ec136426b807609aa021c03500850b3604782cc8597023c16540bb804e02ea0dec08d037906fe04681be828f022c0a34041806a0102068c03701a105c601c817081a700dc069425580520952430c2a910c1221609f822a88431084243487d82c6095c1eb453d83aa13de2eb853c89d7220403484f70bc213ac43e8409080e013a210c5e50ba5107e20f842100b9220e08984b489eb13d4034488186aa21fe11184b490fb12cc258822304420d4c027487b8352079a43cc11303ad13c6027859109e11346268800490ef028c0eb45698bc215a243ac34b096117962f385e5096521ce3cf85ba8fa30ffc2294439885a1f4221bc43700b610e2438c3b5076e0e8c1234843839207f2234c46b08d2030c421886e826704cc3b2486f81860c24179486d8fbe1c52435c7450e9921a610586d690cf07240f345c98b9211ca432c02700520b9a3dbc3230f6d218e18c82e48bbf0e7c1d0872489eb177c27a486184720a5a42fc1c303a91fde0e0875e8a8f01442a383590fed217620284b090b706ec229485987fe0f12424c32d109121462f285e70ab61f7a3fcc47b09621cfc1da45a18bae16822a3c05106ba151a287c5d70a1d151e42885470ff21a5a428c3470d3619ec17b80bd10a220ec337485180a20d6434185470d2e19ec41388510cd52156253867290a30bdc05e869b027e129c339820b039208ac3d881e89077070441d88468b0717a42b9c5d70ae5151e2a38582909b0c5c3a345838d3611d42c18693068e21342428475011e02342e985e70bca12c41ff8462909b12040288359099120ee2f4881303d120e605981e08a9b15942a6477986b201422c1c5470d3611d40288347090a11d42e985e70bca20d4251868e8a8f0d74028426182da160a028c839011e20ec045805100aa0dac1cd869b04c21a1c23d83470a8e1a5c2618693081612c42f285e70ab61de4339884b8416)) (q (ReplayFast.packedGroup 6 0x23943a785250ab2041244fc3730d32199419c81c3040a23a4461855d0ab613dc2928151113e075a489c04301e1244619688fa918b0c6443182e1118a02ec11b834500b2128c15c8296889b000c22684ab0991243e20e83be91d30814442444d8386113438c8717121e1a9c474864706360bdc05e81e90ea31d44242490f8e2e127c380864706ee243c4848710921f035438b86810c2619340e1884d0dc6189401e876f11ea174c2ec85d10f7a15d43a7815110f607a40f38743017a02fc0b284d305fa134412b823f04f5243601e827a918b046c04f80ba889b113432187369187070c102888503fa14942ad444d918a113418888c2915b00f413e88ad04fd131610281fc889b0dc4226830d098a1bfc377884d0e5624260b484850ea2219a262c30d06de131424245b98dc2213438244c5838617443a7849f0c8e1b84426875d0e0911361b883730386000c46186650d321314243844f0ba61744292874f10f603240f481e700d2026c04b81690b72155410083fb0899230e1b9836f093e192433e88c290f3070c43c48c39186121a43cc20f10f1225e15384d28fdf14cc0c141518386083c3f74003800605440ffc8bb0d79065610984b3032a07ea0a8c00302a207fc35e8897068e0dc41c1838106fe1ae418c87651152218c17a849905c202f4051825701c608f4140869d0d6e03642888276912f1af444b869d120f14b4470c5ef09c624122e4c4170b91225e35e8371112e1ae43cf88fe83ff000c36381510d7a238418887ab0bb2137c2e985250f3e0ce433686390bfe0dcc1b886b912120d4c1aa89070e86145c2698213096606540e7c1fb03fe073c07e490986221eac2e9879f0a59241e0d2844b03521b040bd884d007a1ada470c6c70a6a1a7436386bd0a5a0dc41bf86b90636072424385d10e9e238244bc4b50962084c10a8896920b082c44248ff864a23ce0e488e28b1319bc0068011001e162244bc6bd06e619b431c85ff112e1d0c26984070ca5225e224865389461b0a001c0030386054410886530e02225c29c878f0a9e17bc0fe833d105d225e47985f10e1e225c454864691e71c0438b85350422070c417882b0f53174c292833d03f9194e0018151119a0dbc30786490cfa2414415870b0ca61e3c2f789068ca70dbc33e86490c1e23342f887030ca62424352465386de0dc432986f080070ce40a8800309f71a04309864d0386084427d87170ef617a42f184f70a9e075c0fe8107012623cc09487a88ef7070c108882f09660a9c3bd858b0212044c0fe880d83ae13dc2a9458b86ae135c2c544fb89f614d62f484dd105513ee10886810c26070c41784b30a6a044c27d81d68a6b0a9c1ab858d009e083427dc78f0bba20aa001c00302a10b6600785b080070ce40e18211119a23fc00085e90bc613dc2a7889310be08340eb85f103fa07ec1b881550126069c1b980fd0a32146c28285350156060c22283fb09f60b6400189090cf21a14344875987ba22a2000c82f068e12040e1821106e2114400086790632218c47180a30eb11146228880d112500061b9821109661dec4178353119a070c48384d7000200bc28d81e901fa151429281fc919b070c10888cc91ff0ce40e1821111fe17a42f184f709ba153c449885f041a075c0fe81fb06e2055404981a706e603f428c851b0a0a14d4055818307f613ec16c800312121a54485c3110edd23fe19c882f068e23fc417890b06fe1e34313490b905e0dfc4828907090e1982466c8810bd2178c27b854f119924261b981c30422241c2f485e309ee153c0eb81fd113f07ec053889e920f0dcc108882f09660d4c3bd84d309e21d0c2d981c3042211240d3844303f610642a984f70be11dee0e1877a920b070c10885d30f3e1ef4292882f110207f41a9837311ed240e22287289203028c431459386320cc4351401d803e00742c980da91ff070c108869511821a1447f82ff061a23ec33a48ff8102021c3d585d30bb21ef42ba81d701460ba411e825111fb09fc33a48fb84a20b8247cc24d05c123de0e1820d03ae135c049851b01f923d632d8745090d23ce0e182110886112c0d387150e2207ec1f085530a3a13dc2f785f1096620c4387477b841a06543bd853891630fec0c1415182a222c424f86c891e31b1422086c091df1b0c21e86c491db0f8c3e148eb874a0e8c26848b182a222c4474c49f0e31239e38a843d0e2523963de83710dfe0c94471c54511c307a405e82f691130cdc44448df84ca0be246ec081010a05f2284c4dd0aa503260f4887b0a12032246dc23d07892366191865691af1c7c21e871c91ab0e8437c420d841a056c42f48d3866e195a468c3ad09f5232e3df81d691630544458849f1195233e008800d007123360eb810703f9232e46287369193109c1e248c7807a09fa462c6990cca0dcc24288c38ba617743de852509c604160e18205020923060af854110bd22fe0af83b69163054424f83710dfe22a43b280bd11621c8c1f388bd87ba22ce39a84410e5522c60e188b0913f069c3d4410583ae07f411488850456024c08281b10156141427c47cd81261f3244bc3dd07ce226a32dc1c3113d194e192849507ba0f9c44b45118aea14420a8c64702a222cc38c870f0d7a194c32d87168ca722a4329849d0e25194e18c81c302be0e8440e855b040a21b422286529167) (q (ReplayFast.packedGroup 6 0x792014c4c30f81001e0148615000e0dc43064197832e08a22fec31b05cd001e00385fd063621922d8c4f71026138c0ea81e702e60ba610d8228818f070406381e880fb121c3d6822a8053001c2fe832b10c9002e09780d2801311f431940078b6218540058009000e00a4013876f00fa0d64174476f8b6218540058009000e0dd42e3831510c916c60058009000e16c42e088fd06de01f22abc4a10aad16c60058009000e24f42d883110ede1774271821b110924f60038009001624fc2e0821b127a185409f81c1045615744a088130ebe183249fc00b0012001c49f85c712830c64432493f927a18540058009000e23f41b6807c927b0ca443243d983e612620b8c17107b124ee09581e892730a8c2584919812603ea110c2211251030606081e891ff091414f827691fb00a4013835d05d123de2a681ea91eb08b4086822891a30844210480988f2057c4048484919b0e64246839490f3057c0dd87550aba08a241ec40b0031203618a82e4884b109c212805c84c30bcc13083cc8b0f05a4061825d10de161c2a681ec8fdf153423947cd883a0f023d4c2c9051909b611b826c8ef711ec10d815f0ea915a62cf85ba85870b0c2b4857a8edb087c09c822e8eab168427b8745876a194e23781d48b6f1a0c007800d0b6d17d623d8221082e12ca2f1c31905e9160e09880d084b30b4412c82f28aa7029c0e381d68153086c27b85a108f6074c0ea80a9014e11bc0e283b50772105420b82410ea914d61b183928a3b003c008803688a30c4c18486fc87ef094c41e423f810e020447e41db86ea1bd20c8c09d0175060e1b183590e19052e0a581fa82a31d140eb414b829606440c1414f829e000c0a881db08a20fdc11f44518902070c22843f78bea084434284410d120f74472855b0f3e20c4259423f86fa08fc1dec8ff0bdd08fe108882f0ef60dd429a880d0c89076e19481da841b154c1de41db8d22188c32e821103860df40ed85e90bc613dc2a7876d03ae08340fd81fd02aa028c0498129034e13e403484d5126614dc3848183068223420edc6910c460844417877b06ea203437d4151829e000c11f851d02a2076c2c1415183b61a54330821103860fdc2f485e309ee153c3b681d703fa110c0aa812902a21d0a2c1c375062a1bf228ec23f03b61a5433086270422070c28e83770a6a17a42f184f70a9e1db410681fb088605543e6453586ee20bc495834f06a2134c22187428a3b08fc0ed821103861c2c28e85e909ee075c05189328a3b08fc1fbc1db0d2a189c1be877a83b708440e184850ba61e7c3de8525105e12cc49581db0e9a21e4208840302aa07ec0fe87a9025223dc48c867c847f08440e187330c461a44460823f05fe121c47a85d30f3e1ef4292882f096621e415384f10b6610641dec3f703f508fe34886230422070c1be823f0a721e3c2a785ef03fa20bc19e877a847f1ccc10881c303ae028c1de415189f21a54330862705fe0844193832b0dda1ac4053815109aa104415f823f0966160c46344f38a3a17ba1dec2e5068e14d4417414f8ca6070c001814f0cca1a6439a82051199053e194814f077a1ef41fdc55b11c90ef60e1820503ae028c490414f86520814348865d0386127c3848377077a14e43de854f0ab607ec0fe82290682069c0da84f30e860fec0a787ee877b12fc24a85d7077a1c7a49bc281126b08dc12a493386b20b92288c511118d13fe27f837a877b0d8c1de48b5916a08a2403c15f100d194e0e18652919b2334472493182be05e221ac4330869249e46e815f0d0924861b182e4918b09441ef83c28ca7231449086610d2a194a490c4850bba23fe27188e4918b070c399865d0c461a4410284850ba61ef4292820d0e82075c0fe81fb02aa04a40498107034e01a4277874309a214dc28d8183030203f2329c653040a23323c2c31d0f092286193835911f51d1e18e87468ca70814450400383f2000435e8921124e000c1b783710d761ae432988c511fe14b2462c3470632218c3b282e105ea027446280cd016a038c080892f068a0ae43e9465386460bd4132865291ff17bc3cf84e3120a23fc34e46538d821114329492f87c2126a001c9210956132c00148ad861e22b2496c353082212c210ac355042a12d2495c2131253104c2594927924212ac2648002924b04fc116492180022484364492382d2219a154c239055209522b4c56909a6057443849218002247e35e849f117524761f384ca91c306c43a1486d87d61eca41dc13f015513ee18b82e0889b0c6c172400180061134000886d0e32084427d83390c8e1d9440680bd107520360e18347067a218c0fe80a31019173627b81d6866f0cdc2e6486d8d0219340e184bd0e2a081443688cd8aba156c27b8525041a217c0fe81fb02aa04a40d387cd8e8610f43f747c78f3e1512082c7c703ad00060828211089a070c1b7837311c2233400085e90bc613dc2a781d70f9a07f2470c36f11c2000248dc25105cd076e00f802103b523163b28863013a231248cc443030614dc27884a30d19245e18c88c387ba126a2f0c3370bc1041608288c3122b0dbc386415182a2083426948e5840a1f7a461c003089a12f40e18559040a06ec1148647113f15743b28813017a07a22acc36f0e110416226849f0d3219940e1837106e61bfc18c8765017a227c35981e911c6) (ReplayFast.packedGroup 6 0xea4bec21b045525ee31785d292f30b2c1ce4977832e06d40be497584ce09a4006803a8b8f0044006800f0b8d1e0610589050ab61e7c3c0497380ba094c170411f80b2047c165839492e30cac14a82e492df112427a445d88ba11540d04897843608a423e817303a9066610d855d0bd20ba41158749108e0664470810f112d1efe11487bf03a925b6400887312c925a60dd89248f4b023c23f839f0f49116e105852d12ca08ac114834f06a2067c26988e0872f116c1cb496383be207c0f2419f833e258a0cbc19b032d254e23d847d0d7d01460288952886b014421a442580a21092007c051001d0036028800c80230144008443980a210e220fc051083d10be028842e8ec701443b1405d80a201723a9c1690ea612123b4c47902c21da40cf874c92bf0dd4386495b88f2121241fc307107d24661d0895e85b3014400882d891ef11bc0f548cf82d21c42460c46b03d1227623e85d6855b0e5c1cd82ad05951ede26187b68c1b2414306896490f30bdc435c09d01a10a56028836106ca017211dc2b904760a5234bc1310d2d11661cb84590729217608f814690ab0f6c1e94849888a1b0a0dcc21d037208a2413c3430252246240ec3a11015033e06780708083014402041ef839207ba403c4410d89201618f82f48c5b0e8431647a783921ad23aac15f0da51a6e36c840b0da51a5e0508100800f014400680068d270e7c1d9468f819a0bda345c051001e004400685c080a70144029468783921e9a341c47f10f100060e880008a8f0fd42a3463188fe201a161c087058518be23f881c81df11fc07745f788f6256a2f9c47b0965108623a84208baf07440a7458388fe1d522bfc4771181151e23d86308993186c44e422188fa0882215c47910d50fde21583f688c711ec42e408f88fe175a046c315124101fe050858280d70144007800d002215fa02ac051001a004400785f280a7003c467405180a61a1c02a806b00a2222c34b406f88fa086c411405180a201bc240805500d6023c04684c908c50156349806f0d36015403f406f80a22014341406d802602ea035c0530d0e0ffc214807f0d350156028868300da01ac03788050d36100c02a446588fa0844259407f8a8e1a5c23a807f0d161214028868300da01ac03785d30f3e12c41a5864f09461114347407f8a8e1a5c23a80510d0612142e9879f0c5e01fc2fb84b106e612cc1a9835508ca1a4c2218743043a134a232c0530d0e0f6c02884ab011e023426484648cf7058c1e9466f91ee16ba2a3c66f0a8d19de42d85c50cd7138c116454780a21a0c0298687109219dc335803d00da01ac037813f0a8e143c2ae836f120a2154327454780a21a0c0298687109219dc187854701be037405180c310c619ea337c54700da01ac03788270662162423e8749043617a427b82e5038219ba428c77b0bd1213e2df885a8f6b082c42889648ef317a425947458b4619ce2ec84848c7f167c3de8744887707040f5440f843a12ca150c7b503d504960cc819f045d03ae15382a10719022e20784e880a70144341880500a50156045868e80a7014c075868f087a1a4c028808f011a111423084630d160f842644053875e014c02a843b01d70144341806b00da01bc045c36f0946193a028c08f01161de40288677064e0e52044c10f045501464b6869700a21a6c23a884f0ce6082c04580890392049431f855d09ee204c26e81e90f5602f417f83130cd619bc0754125909e19cc0e4896d0d2e014434d847504160df403f85f712d219ec18384210f5606642e985d10f3e14943a7852d03fa1d7c153810909ae148c03e8125028119be05181d7016e19ba4b6c779011e022c194839492d711f410d81c103ad213e036806b00de129c327884f12d31de4047808b062a0e5228ec03d101d06ce0d9851c92cf0f7424b47db807a1f6a4b2c20b0965136e10e822880a3023c0458051072a136c036806b00de0dd424f864e86b706ec117405186b601424b1c1990451258623b84830ec20ee24afc4050769220e3de879f08ea088c44181d292b7102c4ad83b292bb1834115495b8b4617ac2584959839605940f34957816e0b92077c3b901a711bc0ec40af81e203bc05780d284db0a34136828e8fd3057c3f485d692ab111436b495383e2010216bc31905c10b5616a82d682330d14253812d023204024a8c2c9064e0e4a3ffc47b082a1ffa2e4c47b0b911eb623a8385870a12d41c1837f04561eb43d543858bd217bc26e84e3090e0e1411548e1824e23824a7c02300420eda2dac04f0b6a10624a6c73d0ec21fd23d3c7a703cd1616335800f002200342c2494b8382079a329c4670ca525264a381e703d205a406186aa928f1bdc49186cc8a3b06e43ab4007800e147221ac007086910960038424919f001c4674073800e01ca038c00700e100de003803680eb001c03a4039800e00e231bc0070c6d00ee003803a8be7001c2f94439800e10e220fc007083d10be003842e8ec7001c3b1405d800e0172159c2b304a92516003894490171554405486b838221ac2424945888217cc2bf49438172079206cc0c301b125061f6893f8666125249ec3330cad23f610b816103a5234610f83510969219622080188edf09041d183b88c6708a430ac4b30c1b1e7c2ad460188f223420a4c14d02920752013c4bd0f81001e0038601004e)))) (q (q (ReplayFast.packedGroup 6 0x207e22286f885bb127c4a3812d13da207c1f082dd12a6000c3ea86d30dba1a6c34186b485bb0f94154825500b20ac41f082dd0f6a26b625189ac93df1cd421e8730903f27b4096894710ca0fb44f782a900b20ac44fe881f063227ea40fc7b512a6207a4ffc3710d9927f61f689ef0562016415482dd0f6a27ee25189f9932627d6222899e93db04b44a38359065227b41f282a904aa0aac4c549ed825a0ca41ac886513de130c155839293b7110439a49d7913a082c362885d8c961b0215ac079056a21724eac47d000526be165807913a1251e09683e707ba219625189f085bb0b7424981e28f6b275c17b43bd8e36023c3604281881611ec3da412d825a0d740968281128e0f6c16f88650e661b6c39b834703ca27b41de86c690cb0a044a3812d07b60d1c4b189c310c9251e096834705be251c36d8729135e1cdc29689cd8bd2204c4914947928e26be0f289c2928f0d641a381e50006121436e85d30f3e20ba432c4850ba61e7c0a7882f896a082c42386b48c4b082c10d86b4825b127c14084a3025a26bc1f483db1206269c23a823d10ca27344a389851212189436a872b0e4a1b9c38886ab090607242e985d90ba21e7c29285750e9e08540ca88c712760af4417494780062762432c9d5120621944a349d59206275423a89a693ab27544e984850ba613743cf89a712121c944ed86c09213111448449d588a2120c2ec85d10aea1d3c4ea89d9088a1bdc35589df8186200a484c9090dad1a5e36b87310e26241435644518d2e114418586de93a70cac4ab49af894626ba3bec77d118d273618a89d110c20ae417a49af92c6270c263c4c7087a1f524c0c72f087a1cca3eac6d90bae1b12263c6d70bae1b0a050c0a1006d04b6140812d07b6128c03c8861068a03cc4b187d4825b0a04251825100f2218412982cb098e04b44d6834501e604c417b82ff05ba07944c049ad8fea2672432c475134520e609883448feb10f44c9412d868a04b41cc4687816a25c2284c8930bfd054623c815109090fbe04e80368503127c2518280850b0034035800f10c90a0e0eb86be85031424140835905060fca140c28107e626bc41c428187e60a041ac8283898e0a0a140c3f305020a141f7823d135e1a1c1a389df135212143fa899c8d0f08f44ab860513521a1c4cc48399352207e00189d28a13128c2844761890a1d843bf4819813e07923d3c1c10f4d142624f85088d2f1a8c18386a081e31b2c18686d0801703c441c800b01d90a0e142828307251a1e24185d30ba2167c3a788190d2e1a1c36e48198d0e1b4a34bc6870c5a1b5a284c69706b226a411e8509050a0a0c1f18395103e26b2284c359047a0aa412a8345055603cc4c582ff05ba0cac0fbc9a903ee078428485d309061b6c390872f0e6e1b1c1d084050fd114264d4859f13ea273428487310d920e8440c49f58da61b5c3aa83a107712736292820b1085262e1a28395025a274240fc2e50166255c08c89f513151a5e4d48697103e0f8c4818947890a17443a7899f128e0dc42228712903f0954158881e90430dc437f481f939a207c16e81e4903f2734172881f03bd1a5e4d782a904aa016415883450d2e0bdc16e831b104227324fbc15f0d9127d603c88608a131b4c39086bf098a14244d549e593ca12d4231886893e327c422089f3887a1c924f8c727088a1cb24f7c3e707da09524efc7210e5e0e844ef49938df20dc438947f59326174c1b8859f0fe9235646a86f4905f112426447f78dfe1b243fb86b289e7082c279882e93db1b6c41786c693d707a44f4c6cd01861a7a279c4f303f5279e36e872b12121cda4f2c52d0da5278e16d82f493c31c6418186fe935326a4390847b0e6d277e39087370bee1cca4eec47908ee1afa4e4c9c90e51275637487250df2275435649db888a1b540e18211041a11923eac9c3120612142e98525109207044ec87d5134d27664aa86d49303270c0a789810906174c29288ef13621b5c21e86d893031b6c39787330d8e070c201898093af1a5c1a2414f8dba053c36449d584ba2432262c1c309891e663cc8602939f000c4a9c953139d1d563aa86b493a71b341b886d093a327441a2484990921b024e8c09f05c9273e391847f0d9127364e1899780061b5c36986dd0db61ad420289968d07086c341494d8dae1b4c36d894d0db126d60068018813f027c4da49cb8c4212ca4e4c4410e6526b648184850ba6167c3de89a5135a1b7404786c8938f086c35f49c39386271623a847d0d8d270e39b84790d91270623b83b8937f18844df8722923311ec48c49bf8e62100439a49bd933a11044cf49bb92a6000c4dcc6d5136f110436c49b5823604024d9c7390dda1bf418087169363070c3ea49af850a0a0417a49ad8bbe254c1dc854702be1b0a4d5c483135311d423b8722934f1cc4222872a9207240c39749a58e3a111438d49a38dfe0dc438c49a1932a1bd24cfc71106e21bda4cec6fb06e21c524cdc72704ba1baa2efc5df0e3a0e9c38d49998dfa0dc438b4997874220224cac3710e1d264e3878713129a1c5a3fac6fd0dea1bec3fa86f8932307043a9498f8d8e1b14361894d0d7d263614f858a93170d6419382c91266217642e839493130aac158839c930f0aac16549858636255a4c1c0b70bf92606108846503fb13cc0fe40bb85ce186405d497f84ce) (ReplayFast.packedGroup 6 0x44006800f0b3529ae0a0822c94d30f6c1e84037801a00da533c16902f5299649c81b309a6081c1144a63840e134a530c2050afd17962f2871894bf15a440044f38e261c3c31886bc82ff05fc2794a5d80820a3a52dc5d30e7929661f1820c908310e44204283945a0a0a493c9270cd91fce38f870f0fe61aa252bc47903b129562e9848494a71cc41d0872294a310941e04a4d949a1b22527c72310121b22430c2b910c20f0a526c4c50db9292e3978721080a1cda141c723138e0a0a524c21b02a128fe24f8a3e948f254c39186dd0d9206ec0af820503861efa22bc39f03821fec0af8456948b0e7c52045e58de61b4438786a713be082c23d85e50a89290e23d86f48f6307a43d8897c948328ec238858681b31c3c35486d301b21bd21dec3bd0da91dd61f58774820b11f40824a3f886e01da51eca3b04ba11b44374a3b84ba05a4061866f8cde1fea51cc4bf092917860f885e0946f21cc42d4a3582de003a519c3ff114d06b60d683d2946309a44024a2f8dd610f43744039807200ec1eb40378022003c01b4a2d83821afa15cc2b907a1038607083949457004403584450b3526b64d686f69453049c1154a278c3e19643468756944b185c32886850ead00de01d803705f9288e49186d0944328543734a1f880a1b0a50dc79f11c50efe21c83be9427284c36c456383e2286a082c105096904f61b987431212134c2f7813d043e158a4eec0570ec5243e1f3890e929f04fc16c4261806600bc018826081b304fc4ef850b01b116460068011001e1642157c2af059913ae22484ea8b9311ec2e442c3929e0b0a0f0c35903c103ae23b80ea91c302144704871929e21c23c3c47f0f0d1fa601287e889e7070c279428393ba0a0a4c8c64d1321206623b88189227270c00142859386053a091c0110509047e091811e866f0cdc489483d802220f2109c47b0425103e23d840e93a70cac4e9469388ee1a4a50ec35d05c111462408450845f020c042822e94370c9424d4a178f62277a504c1f1093527461cd8393024226be09781468b9b17340cc4595827e15742ca8885045a0e341b982070412069415e875683ef127c0fb47978db21c9c38f86c50f2e248a4c5c9af131526d60dd87be90cb000c35a47978f2e023a3f4c03b00ea27420fbc1f710c91cee1ac832905c1123600789b488cb003450441f7894607da005c0b703e20cc400544578c5e169a0fbc20d07ce177c22b848d08aa130c03b81f70daa1c6c38887250e5611ec20287e912ca1b042f784e3120a1cec35541f788ae083426183e703ed115e10683e708ae285c36a871b0e221c943958405133e11ec18c8a1b0d8208440af84650b0617a250dc4e50c1a1aaa50bc20d07ce115c0fbc5df03ee178c12b8445142d286616b83470961115e106835906520e4c170845700ed285e50586d6942b111437441fd8392082c0fe89649427248c3934839854620e2508c6bf073e1b02507c2050d89283625884b504161a6a41ec00d001e20f42bc4a0b924616ae2d587fa8c2317ec3084a09801e00442bc49fb885e12ea4f6c03d07e5278e065803693b314b436849d3816a24ca4e8c2cd050d26ce34f852d0d6526b622086fa85c7211c1a382e290470cbc4ab478787721e1c41145b7802216da4ccc2050451265e36881c30d79264634084fe92e3021c040867904ba09f2109c417042612ca39fc52d0da917262e4873f081d133e26784849273020c042822c81d7176c2cc85d30b3e04fc18880eb071a0a74349440f882e103a484c3730e86134c1aa821f096920e615383b28113177427185d30f3e087c04484b490331e7c2cf841512721a4a316c03300620f3226dc1b509b515f626084ba898f0d644a8449382be246216cc0bd01b90836253820d093e128c16c8736841b127c25384a3041a269a22fc79f10b211921cbc4d90afa0e5a1f9c12b07e5117610881c303f50fce09380dc872f09ec13e829d05890b7609c875685b70d644e942d99206083641584750ba613743cf89d905b21c940e4820b041a12ca16cc4751211092e377825d0dfd08e60e085ab03cd07de22289928317003416c4171801e004400685c7060e164207fc72b0e6e2644364407780ee0ac407f817107ba0f8449b83590bc626b20b8c07706ba01dc11e84a3094e0b7411b824d13c60d64124818a825b086c3634119822213a207fc0ff140a129c16e824907e103fe07f807706b20ac41f389370bc627ea080c6e9061a1c4a07fc0ff00ee0b6c1588a05126e0bd207fc07706b20d741a38a051352128c253812d049226cc48189a71356174c3cf84b1134a10144c9409f8e6a11ec38f407793da03fc251849f023208e400b84a7046e093412483f1013e01dc0b8409f868a027c4e884930201078619489af072904661f08239002a046411b85e313f20ca40fb410183c2254c26340ff93da0fcc4f680ff049208e424f84a3094e0d1411b823d049a040441c82fd031726cc4cc89a90906268c2e9859f132618b44d04101935220644cb40ff93da005411c8119140a0d1400b84a3094e040403b80ff0316092c22e805c83ef0e5c1ca4101868a03cc24f84a7047a027c080805705ca25c417f81f688bb068422e845f0731281e15384b287e7093412483f2940b09344f64a03830a054a500c43d0e6927f622286e693db129c16e49478dee)) (q (ReplayFast.packedGroup 6 0x28f42a5843a850f0c6431b412386660a1a01cc00d001e004417f86370b8e00e4076c3710b6d00e60b880ed024616140f8858903820034007801105fe00e42468035003600ac26187c100d628ac0b481e71026066424e85c081db048c2c28039091a05c417f8011001e003449780ed0b821274515412380721234006800f00220bfc0b886370b8e00ec0128309060a164414385b680730034007801105fe05c431b85c70246164401c828d06020c242db8585097e1a2c076c2ff0022003c0068035004a006c015800701da02dc0518589059b11f40e085cc851b00e40b882ff093100e601c81230b22113c17f8011001e003431b85c706020c242db8585051a17041b1892105c2039c4c48978851b05c40918591001a003c00882ff0c6e171c184858503e21624227803b04361104035867f0af220f40af83d0807305c4247800f0022003401c828c8247113c0b8800f0022003416683c7091e00e409143c785fe05c432b828c859b05c42f3828d888201aa144c55d04590a1e1f687a882e3003c006801105fe18dc0c5800f001a0044143801905fe171c0b886090616161414682890b110a36008800f001a208c05b834706c60b9c34582510baa15e2144c18b001e0044006860902e20a1c00c82ff08f2070424285d30f3e0a242bc828d12421d2c345428d8146054452482050aae1702144c011001e003414488fb0d160d1c423428783160bfc0078011001a00ec003828705f20b32143c28d03160bfc008800f001a0a1c31b8608850f0bfc0078011001a00ec01283c7050e18dc0b8428785920a1a1e3c2ff001e004400683c70b0a0c2c31b85c6878f01ac1e3834706c60b7c34584750b26086c0f28588878f08f417f8011001e00344ab858908f20f1c0b883e90af2057c3b043c7801e0044006803b078d0a360c5828d0022003c006859102e200ec1898585078f001c3ca428d83160bfc0078011001a00ec0128007051a0b243b98608859b003c008800d007600940b8860905920f8c146428980e201d4039828911421e1432783750b8d0a26128828907d210a41e3428984a20a2421983c4851301d4038807304a216542e385b70076009416687e905120cb41ef820d06da193a2cac4fb062e0d9c3f443ad85a20eb42aa40058e3220843bc800507c224bc2f2859505c900161e482ed0d661c64332862b0e6a132c4b488d90aba1bbc18782c100091de64d3871909462452341c2e70562218a2f2c71910420c6424d859503e61f8c17389dd0562213412a45958d66028c34c86650c5607cc00b8a850e32208409f884d0dde0c3c01e80df0a1e16541b7831d8dba09b6253870c828f0c7446f412184da01e41c9839b0242051a2c9c7a309090dae43182e704a60daa230ca050e750f4623e85830ef10b662058682837b0ca4499402783be005c0de802703e20dbc1b8884d0de21a8c48384a70d99009e0de832d13ba0f844268026837b077c0f88017150a27740de84a705b2184c32686810e1e1a9c3718701150e00f42f485ef0f3e1684295881309c625dc32383770eca0c6405e88e303da11bc0b387ff0e860b7410f84d285b3277400b81df037a129c0f88a85094a0aa4255836f0dc22a0c187813f007a12c42f486470a1e0b643b241bd83be07c400b8a8513ba06f419c83d10b2617b42f784610b32138c34f86cb0ce218f4301830f027e249426d838d034a0af409e4593802e277425189e488c317bc3cf84e306e2072448286a30b26238a1e8c70f13b21b4435385e9132207f640980d8837b077c0f88017150a06f432381fd13b21b44159c79f11e507f60fe82a986de1a920fec36f120e1b3a0deca850632191a079c20914c5036635389df0da1005e1a38a89150a27742f28461002e268c43182d70172213415487b51229005e54282b30c8e0d1c2f284610566005c49781f107c22a144ee82e505c2028c124824f09460ae425380d901e60d1206cc0d906e211ec37c840503f9036635486f5060a036200bc3e105ca0b8400b80b307a200e200bc9dd07c2005c0b781bd05c10ace1a385e507c2277415947b5894e1ed2484c4a70e0d11861f089dd004e0ace3f1886305ae02cc31b884d02de06f6159825500b60aac0de84608bcb2a141a38a8913ba0c644d1890906320cc42f2490987920d4c196831905fe0dc437a86790c8a182c2c986df08f60e04002855d0bd2136c49281b11211001601e813f0a1e204c2b980dd12b209f446388ad017e08c40024a8b86ea1c021e8c23707a12a2625e84bb128610ba4c8c1c9150e17a440980c110f62642543c9d908c612943894a8587c2130c194849495071c0c38684050e0d27761f089dd07ee2a064a1805c896f082c25b4a7b89860c7c24a4027892a130c013849b03e21796323870f0e32128c2538713080a1792435c7650fa601e443547ed838208143f648cb94f621aa3f6c8cb0fd902ee18c809d01761d9253fc7f10d8929f61a382d681770c6405d8a7b80f210363e985e2817721ac06882e5002a0d9c12a409d85ce02ec04e8764811710340454a79865228e22e6c21b0b9929de23d896483fb07f436642b985720a5a16ec229045606c416e4a75838e029c52b403785ee033401b45b1843611f442381990b6217ba539c47d03a220ba538c75f14df204c0cc495189822542536c8c50d6d1236008848c8b37) (q (ReplayFast.packedGroup 6 0x14f623e853c8b9b11f42e644eb88fa13aa2c9c1c10f6103fe4e180fe820711d42c940b386c62542038c0b300e1005600a81028027004c08140d1802603422f0c7350fb61bba2e0c6af11ca1a7a2d2c0b506ca16922d5c00b0d5d1246439880087330e5424883988b371104232405380a61b2a29ac69d113a1a7a062c4771039002e00587270ece1b14348865d0c46031439a81690ab1031606285e485f31a4432e86231266028c16685aa818b0be43b38331018a002c29a857986ea1bea29ac6c503821a4432e862311c61e7c2ab836f0e6a0bd438a87d3056e12fc29a42f98662166c39a8a1d0e120be42bc849885f3166c39a8331018a002c39385e10a8a15243de816d0b82119c3fd825713361bec2fe80e305f117862508a128b83166c39a87670d8a070419882e70146075c50784a10db1166e198859b01460b9a2cdc7670d8a1a4432e8623059916460b48930818b002c3938169018a1a4432e86230b821566537894a8a5307042f040c58b821cd406284bf0e2a127c2ac40c583a2002c444859b0f2d002e0058591018a14a439a84bf133914a606285910df612ac26585290c130dd4384452986621a4432e86231266031e05182cc818b1644348865d0c46171c38f852903e21b140e0847f02be14f439a88d30dd6128436c86230cba1a44362847f02be1bec047853f0a72168c3a7876f14fe256443380c7018a13540b384f88bcb127c38445e182be14f22e3c3310eed002e2c886c50bc2010c00545c18ece1b122dbc3e50f8516463b3859085671b641598a0c8b230c942c886230cba1a4436281c1064a1ddc38f815f08fe14f439a86c50eee1c7c23f84a10fa914f60cc821b0a79164636285910e12129c36c889d0b57127c39a45918d8a0704471879f0b21166e25087348b231b14348865d0c46155c39a8579897e0dbc38a4557908e0b342a5c347120112f61be899c88c3126c24f849908c22472234c9a708f6269222bca430dfd0d9e12b85e285df1d2410d8828851b0cb432b41eb8376100452f863082f307042d840cd8ae20b0445740538d3e0c3c368403585de155c1f6804307c2223401a84a100a6002c2bc8557111a0fb4021803500a6002c1f0849f0b360dd422b405386ce00d6066855707c2014c24f8705006a1702066c557093a0fb450a84a10aae0f84446849d0bbe0bbc0bc80cd0b3609742348a0b0d3d03360b485df0a96033412e83d10d9903362ef87fb0b4e16b42c884fd10de03320bcc55707c22234029849d0bbe128424f831905ea00d412b85ab144605a443380bb86de1b3a029c4a1093e155c1f683e1111a014c05d846480a7155c1f083ed111a02ec146839f0f4e0bbc0b480530dbe1adc35080c308fe1fbc0f540538aae0fb41f0888d01760a341cf87a700a61a7451d86b880a70a341cf87a705de11fc0af817900a61a7a0bcc169007a05e42988472851b155c1f683e1111a1afc372871b0d5202ec14686f488af1c0c38286bb038205a42c281e685df127c2ab83ed00860f8444685b706620d9c2cd800b059e1c0c35d870505de115a1b3c3310aae223425e84990eca0bd407182e505ce0d9c49b45b78aae0fb41f0888d093e16542cd80bb06320bd412b80350b6e1c142e0c36f0e2116de238846d0b561d722cdc6f7093a207a2cac47108da0b3c37086a514761c122c8c5df0aa9162625086b48b0f1274424458588fe15240b684df0a8a167c1cf81690ff6057c49882710efd15f605182e48af31b9435b86cb00a61b9a2abc49f097a125418c83290c8d152e35684450d551386389848d86de1c1a232c6f706ea1c120edc1db0e0505361d58555029a0f32228c3630af910ee27083a8886707c419a88c287fb107444543d7893612641f684ca815b037406f80910159090e268824309a50f460e487ef10cd0f1e25f893e87530b0400640b1816201c21d3c307135508ee251823b07f905ae1d4816a871f099c17a4185830a080a182c4510dfa1ac418486ec86030a544b94007800e0bee17b812f07290bc605c836505c901d621e86ac80e722dc387407180e201d4039800684f7219c3e3896484b70cd4014418b8e121bec1b68714819b072436640cb8fca0bd417b80cb019a28d44bf406b87d21eca02ac48112c500ee05b832b124100e60178031087500d61b18a888057137c2ba880f10fa09ea00dc3eb0b9e09443ba8051051e0e3c488401986161eaa008c31f1471003e23d840b10e9003609f830f0719001e003805500d5001e00c818b0072122c2e8874f0bb205b40078011001a00ec01a801b0056001c0b4895903da079c23781cd079a0bc4095844b0b8e1d0c17d84d104b60c5c2c84287838a071c26a844b09f1048e19387a8804b0c9c47d4019801e00340088025128a0062029c1c30f490096008800f001a0a1c0078011001a00ec01280530b22048c2db83710b8d014e1808585001a003c00882870b8e00ec029846514d201ac12e83e702d20c143fd85af0a9a252c3b38588860b0e9c3e6859a8603003c008800d0076014c2328a6900d60a1c2e380ed948211b42c34053801a003c00882870b8e03b42c28a4500d60f8401d805307ad08e60e08a7081db0044007800d066218dc2e38239098603b211cc3310f8201ac1cf800d001e004419886370b8e1f04035825d09ca16240b482390ff50a360b481c10186) (ReplayFast.packedGroup 6 0x1a34234844b033e04f2131ca7b046701dc39d41cb8b52204c03381750176019418c85df02d21fec3c481ec82eb12ac0e58a8307fe0dc40a981750e760ca403b84948397019c12e80650bbe1884167836d02a6130c3fd80ed0b4e00544d2847b0aaa070419a80a082eb18842618186826301942ef80670c5a14ec145825b0262111c38e412b86a221fa033c26300cb1884255806514960f8403384c302a604ac00a837101760c6424d813f03e6009c23584ad113e08aa095c4ab00ca292c31080670986054c1f087dd03e2273c1c4802880cf12ac31080651496019c095814786621f02095c4ab02a618840328a4b07c204ac050802711520dc422b412b89560194525862103a207cc33140678c4212ac0328a851495019623a806501121212032c28b00ca017c030825a80cb01943d580670bba138c0cf406589560a3c0a9828b0c42019412d837906ee049c09580bb1506164c47680a101520c4c00a835913090196255828f02a614ec31081a300ca06a42ac80a1028e02a447680bb06160dd400a817185b62a0a0a3c28f02a61204157830702e2014405d406785161884227828f0a76134c2bd82c50a4213a42c7851502a61eac2e985d90ba217742a885750e9e138c0ba806700ca21ec0d481a508e207240e681cb03da08a411684cd01f602f4257814101ae030c05d837b028e0d0c054823304fd05d63d585dd09c617443a785d90aea0a3c0a9853b05161884227825b06f2049c095893b017608b40f681cd039605d43a380a882eb00c427484d3099a15ec162817504fa08c413f428f884e0a741be828e884f12ac1c4c36f094e2a0a157c2ff060e0c4c05d868f00290a763108303061a02ec47680a8851f0abc0e4815307921eac2e985d10f3e1d3c43d847505161884227837304b6011410a829d051d0abe36b829d880a1b4a147c6590fd50a2e20a84070e39098e38d84050e49054e0a9870e84b706fc38e8417144d06fe20484051449061e17683711342054e20287128263101420b868d0d161c9205dc6f9080a1bd2054c6e9080a1b92050ca1f0d7d005635684050d51004e00a81310025005605081310029014618a826905e900ae3d38150805300a426380510d6a061c34f802b006a1b743128a850da229cc2f784e3110900ae26380a900561b440c380510652014e0f988c280571b640c38041098e02a41ee869f00520df40df86cb00a60ea4015859681531b4c0c38051098e1d540f985e7015200d405d86d90b3a098c3c581528153061c34f80510d6a1b7412d85e90c0619c431e80a90d95098e0c3869f00520ca419685470da1096e02886b5005229cc36e40bb8a62061c34f84c7006a1b643ed80bb0d9506fe1ee832d04a20a2c1478263055d02ee14684bf0175061e02886b50052180c338863d030e05e436e4187830e02ee368849f0175061e26380510d6a096c36c87610052180c338863d02f101463b38051098e061c54281bf0db101462638187150a1b640ef80510dba0a741ee83c10712109c21e86d68713077c0288187098e2a1436e829d07ba0f0c129832905e2017215dc03d101e058c42b429d8db206ec1be869f0052180c338863d0da61a6c23d8a0d0bd217ac2f785a10a56204c2df84e310b61db40d984db053a0b0c269803d0e86059c407429d857600a426382bf053a1b2c2fb881508de27aa0d9c1370459061e26381530db200d44ee86dd0da611ec01341538d3e1b4409f8029098e06ec1b886cd109a1b2c1d4866b0b39031e39d82950952061c0a94029818e0d1c30186710c7a06cc25f86dd00521ad416680a3037a203436782fb86ea1b32014c4c7018e0ca41c4834712ae16dc16b880d065200a443c8a31130e0bea1c4c4c7018e0ca401486d90d9a10f436b837509461b3a0d9c4c7018e0ca40148347127a1b2c0d987670d3e0d2436689e906120b841a6c23d007a0b941c980a30576144406d434986520b5c1c98277855617920d9c4c7018e0ca43bb86d300521dc436c40c7898e06cc36c8017018e0c6413b40c783661b6401a86dd098e005c35a83470c0619c431e80c705c909de36686b5006a1b7430186710c7a0cc411c869e83671b441a681b306a61b741a48276869b0d541a686dd04ef127c36741b383661b2c36884c7109a27fa0d9c6d104ee0dcc26382c110b60ffc30186710c7a06cc42286d284ef1b4416083470b7a17142b984e307120dc436682d70bc608f412b827687131b441c481bb045906ce16081b308a6110c27a808a805700f4448802a866b0cd427247718d6a0b643b0c6dd037f10f424e86d68357061c0d08153035606fa2a1c3e70ee110c6147828b056e0abe1578430898f1b544db84c70daa150c128890f12a9150e3b086b50ee6130c36886d502d21b2c3b380530d3e27fc01e813f0eca02f42a181ec8ee7131c1f386d511521dd436686cb0ece03b434f4761806a1b7436a81690c0619c431e85588a8f0ea436544c78ee61b4426386d50da61d8436689b9006a1b741cf86cb04ba1fec2d3859f06ea1b3c39d823d0946151c36b44c793721dcc36884c30ec21b341ba84c68ee727fc3b0c6d30daa05a43b0836707751d862d7854d0ebb1f2c0f6475790a21d223a5c1a509e9131e26386ce8d17206422587568caf1cf43d0874a8c9f17a4409867b03dd18de05a84350781179616582b705e9))))) (q (q (q (ReplayFast.packedGroup 6 0x25a20d5c6a90d4a1a840d4c00f058228da0b8c3e513e105be23d86550d12186c294412386ee13d208cc1230232204c0e8871514fe059e3e584bc82470ca417c41198d22188c32e819881f709441f5832d0861031e0f28369086a0b7c1e2409d813a1b240628586813b027436380c50d821a744e284850ba21d3c0b480c70d72030c0f640c78bb205b42e8874f018e02f40b481e708de0f3412b82fc818f05a40f640c5813a1b1c33685ff0c72031c08c80c50d92270c24285d30bba1e7c2a884e306ea1ae44ac845b06de0ddc04484db0d7a1e4c05e81e903da11c40e6816709de1d0c28d84d309a203ec1a782910685031608c869d018a1ae44ef8588818b031424e88ee818b0464063809d0d8e010434e836f0d7a031418986b704ca0f8c09140c582de1afc4ac844f079219b42ff863906ee05c40d484f90fd60b5406284a10f4d05c6433858882df2154250816310ce1ad208cc69d013a1b1c2a685dd0e7a1afc4298a6c818f0274363869d0d76031c18581190a9a177424541198d3a030c363830b0cda17fc31c875f12b207b4460846f08e207340b181a9090a174c2e885dd0b3e1604271837905e61d0c27a825709a20f5411882590d6e29641ef86c50d7e06ec1d988f50115031e04e86bb0d3a031c25182ff0d721b1c1e4866d0bfe18e436188ef089223b435b803d10a617642ed85dd09be15d43dc84e312ee0fcc4b784d909fe15bc09f88ad01be08ac15e8118818f1aec35c809d0d8e1a740b780c711da1ada063c6bb0d7219b431c803d10a60c4c2ed87b909461b0c22483f305ee253c27f409d813a05c435c81ab0d76031c0b741ab83e602740b886b9035601b436241ab8d72179c2278319118601640bac36f0d7905c61b886bd06ea2a1435d816f8d8a128c0b8409d8d8207cc04e832d09360fb4403409d83e605bc360869d0d6e03b435c8319013a126c24c83f108aa130c03b81fe82df1b040b4869d0b9e1adc01e80ed0d721e743b283e7017a1b14073c80f0a4e1d3c0f640c783e601b618c892e80a7034403c80530fa50166072831f018e01641b083650eca178c0c8893505cd016616b8805046e203407280c704aa016403683ef0ec902860508028818f0c7c07388a906920d8414a836307e2201449b8267079e0b9c0388a03018d039e40284bf063e0394073816f068e05d401488b3039208340c3c20b113e1f7a0b7c2d710d62032073c31f01ce0e3c134818705ae203412a80710556001e0b78006830f0c7c1c784bf05e203941a3835906c20a543b28255017a004c173807110f204cc0c28029018e12a40b181ab07fe08340c386a90d66193c53b420d813e0acc39a418783da193c2a484b709be147437740e7863e039407382e705c21cec18f82f10eca004c43c813307e20a5425f8267079e01c40c280c681cf039449b836105560c7c1788765135e2332072c31f01ca13940f8856312ae260c05b839106c20cdc49b85e281cb0c7c07284bf093212fc18f808d06c6039c1ce827705ad03960728953030e00a40a780a192a6175c050418781ca002c0c3831f094a26fc0a98170830f12944f74171887a1b0a0a9c1c114361d22072c31f01ca032c008817502a5039600580e5097e0f7447888b308fa05c40bac4a513e105c6014814f0bae082c42e40e5863e039417b415382a600a2072c31f09320394156839b056e20120a9c9d71165053607686ac82431f9c16540a982d20f42050c6bf0d8a102c4a989650bde138c42586c480cb11ec2cf879f076612c411e8a7c80c71b943ab86b6802b01944d284050d1a196423d853b002a14a40504015895604c452580630ece0052031c4ab0262292c31080630986054c054836f1506129c01481c9113e241205dc4a7005102a625581311496188403184c30175018e25581311496188403180a901aa0fb403288a9024202ee0c380ba82430fb4164833300820482098c47509020194255882b0ba617643cf816d041a2a0c1bb88d10261026610f83550205018e25581751352292c24284ab02ea292c0a68313002a0c340a9853b09ba026402f8063033202841bb8170829b12ac03281751496019c2ef853b1356176426e816d0c5a026402f819901420ddc1b98a8302a6053416d8014829b01942558175134a105c033844513520224131409980ce12ac0ba844b00ca177c2ec816d0c5a174c3cf809905da26a4145825b008a087c25a835106aa13fa04cc4ab04e201940ba8a4b1352019c2ef853b051602ec1d3830704ba09842e985d90ba2202c2ba816d0b0225c40a6829d134a11141bc883f06ea1d0c04c856509a20a4c1208234853b06a41e64271895605d44d48a4b090a177427185d10e9e11c4033828b088a24ec43d8089033e289a131c06700ca12ac0ba8a4b0bbe214c2ec816d0c5a176c3dc85d3062614ec346871d13da1a2a0bac26f02ea02ec255813d1506098c1578015053a09c410f81390e3a11ec4ae84b4855f01941a3834b10c60b5c0a9886b10090a762558067027a2a0c14582710e3a105c225828f86ee289a138c065080a2692131c2630ece0282131c06700ca269423d817501760c942ef8263047a0ec403782e70a7e028c26f876b04e21642131c21b00ca26942ef815f0f0d072e16382b1072504f61ff862102ea02ec032826302a612ac033853b0516072c222855d0cb2) (ReplayFast.packedGroup 6 0x18402f8049008a0ffc42281be80ab015434a81bd01061a640ab81aa837b015434a81b3810600d40d5c69102f7113c00340b7816e12120abc06100be01240228047004e277423d8a248107020c49c40df82ae121205bc1dd11b9020e041808501021574295867b02f5020e023804900be018402281ab144a02140418087016e1a541f08691093a1a642058676816f037c2ec84df016d037e023804900be018402281ab0e7a289205bc1ab124e07940d58927008e012402f8061008a289406f81bd0cf202dc3348313109a19d206fc0a308ee020404184890bb61ee406f81b2837b0c2c0d9c0b70cd106ae0d583dd0d2a0f7c33a83db03660bfc18382f50cf106ce3488695010a0204043848b0bb216fc2ba827f047a1f441e241ab84ae0f7c33a83db07ba1a4434a80850102021c24e8699105617642df857508a609e41ff88da835311d40848a54831710e4216868682e30c4c3be848682cf08f4175410982121ef404741098f3e1d2444e844f08fa070c2928195108e0a9c0b389b102121ef444984f10b66106422e83f9009e16343cf88470a4a26c40848749054e11f40e180010aaa0df419f835682cf1ef43cf821108fa070c0b38695108e0d1c43b88630cf20dc41ba8681037a19f20b3c7bd00920114030804700be059c2f88a2482cf11f4000879f08fa084425a83470f7a084423e81c303ae117c051823d04a2203433a8679090a0c1c2ec8575047d057616f81e282af1e0c229413b8b46176439e410d821a044406f41398d5e277c37d4123906a1be208cc3eb078d03d64a18a5081d301dc29740e390c60376071876481af230c4ee81f281a70a0401440cd89862502052c3eb04a21e7407485fc80ef00f409f830f05821ee42bb859901be231c1d480a30eb501d626588a880c707cc3ce400780c601d4003873500ee1bec53c80cc80ef01d40038735093e01dc03180110149001e255807513e2018c06988ef01ae125426580dd0df61f8c2db80590cfe09a40f283c302420b7c003807081bb01d42d580c301ba0dd403b40dd894e12ac4f8806301ae1254265873b00ea034c477872d0052082c401864f10261ff42ae88d70456218400d8253026a078206bc07506320ca406686fa81a701d40698319065204640c540d380ea018c24d81d1001607ca03ac063087a034c39880750662125406e84cb05b2035c46b40dd80c6282447740d780ea10f406987310d1a187c32c89f10866215c47781630ab101d621e806301ba1c4c194849b03e6018c4f8843d0376048c07a807501a61cc41e98163027226fc25885e90bde14ac40984e3101e07b406b822c827310f403189f101ba1c4c194812301ea01d4069873100360f0451783ff05761f84258412393e210f406e8713065201d4069873108d611ec23e88d711de006c42b8a2f02c600f40f387bb101d03d6031843d01ba01d40698731088606ec091855b0f3e04e407a813b043a24a207ac21f01ea12ca09dc68d0c3e0a3c2c5413988220d3c2598707094e21a2091c1b904521db40d98a2710d20d3c4844117826e25f207ac831139503761be843d01a6018c265849506e20c6437c40d3887a018c24f8a7909c1018e031849f00ee27c41f283dd01a610f406e80590af10376031849f014a01da069c9f100c6127c03b83dd07ca034c06e871281a7018c24f848c814b0dbc47340778e1210f4383406393e20f7403188d7014a28041d0843700ee26fc0b8843d0892197431186910b561bac01e80d30df603d448c87ff02ba08cc18c88e705ce019418780a30a1a0dcc06f84f5027613a207ac0a5087a034c37d89f107ba018c46b8a0108f610dc03b89bf0b4617ac50c40d393e2018c1ee8437046603361b888e6814b27c41ee8063086e02941198712814b018c4f883dd11ae1cc40b886e9086e01dc4df83c9014a0d1c16b83710df10296396844308f61a3432c84b10f3e029403a837306e20332052c72d08f612c42f484f70ece0cc436182e702be028c06987f880c727c41ee817100c6059c50089f107ba018c46b817102ce0e844df847b0352197431186910b561bac3848449035617a42f685a1123218a43ff83770246055c0ae824109f213a426a821f06a204e407a80a5022d06ae34886230cba11ec258840f06a20d3c09184e8835327c41ee806302e210f40b3c70701bb0dd402c86f880c727c41ee89bf02e2018c39687310e3a1ba438381a90e25018e4f883dd137e05c406e81ab00c61c6438782d90d79018e0b381ff00c60d2c38181eb0d75059e4a981bb02ce07fe39186ef03d61b220b3c063092220d206ec5ab0e6a1bac04f87090e2a04fc01e830f10ea17a4287816701b906ae4f883dd137e05c421f81ab0e321b8c0ff87670d4d07fe0dd83dd0e1e0e8423d87010c9a184c34081d1007a08341a8834f03fe1ff410e84d709a6141c3a18137036615742af884f0b42143c1d98273015907fe01e83a108f617a42f585a10a1e16fc48c83b303fe216a106c03d03760e842fb8463048a17a42f585ef0b42143c2df84e31232216c3b681ff82ba09cc26b84d30a0e1d0c09b80ac835726fc0d586ef0582216c2e2876709c625a435941ab83a206ac1a5835506a61d9c33e860f0dc21c0c35282c110b604fc01e830f0b7a16ec287879f081e197c05641ab83761d9c0d5843b0dc21b9400785ef09c6)) (q (ReplayFast.packedGroup 6 0xa430785c90896241c1b9835306aa099210ac48102f60154386821504fb1aec076870308f6183c1214215890205ec02a870d01da1c0c23d8709004e0bcc382417b86fa03b4381844f058a1c34220870509960b6414686bb042a12940bd42158dc20b14386837d0052191c0768703081611ec30787670d4a09f43cf84b1125608541a980b708860dcc0ab427d861e00f4160857106ce09f2162c43d093a1c1a11ac85b0ad222fa07ac2d7058a218a076c60f059a1c34076870901ea277435d823f02c6215207ac70505b603d2076c0ed059a113c26580f50e1a183c220870507ba10cc1e986bb02c608fa07ac0ed046a130c3848895046a0ca446183dd01da130c0f980f5000d08d6166870d01da132c16e89dd046a1aea16ec2dd0d490b7e0b4823e85bb1c1438082df1026248c16e42f3894a111438342df859a1c342ae890505bb111417c8028846b1a9430781c103de1bc418c8a1b046909ce3b386a481db0b7c38282dd0d4a0bcc38482fd0de209cc07680cd0dc10bf6179870907ce22a217cc4a50e0d0bce44a82df8eee1d64378837106521c0216ec2db0b8e1c1216dc60f02d20b6c386823f0ece1aea16dc3c90902225402a42d58092128c4f742cf897218dc17242cd806a011a163c4a703ed0b1646587648233046435942bb8f96200a15bc71908f61c3a15ac4a30e610ace1f3831901950aa615486a684c71784359411988f61aa207dc71b08f61caa039c26311e1010601a811901f601cc020407180e20b9203bc47b0dca1aa402c870f00ee0b042e1856110b612b43f942b18e3211f435e42af8e6a11f436242678d8a11fc133413d8e1e11fc35e40a5805223a42e04073814a03ea00bc47b150a265437a884d08d611ec54289950dea0c64471879f0dca01cc00b84a3027a129c25b86d2855b0ca42a1411f85ee047c0c842ab85ca0d7c45d42a1892a130c002429d914e10e405a80d6852f02f4401429584a213ea149c33900e50a461ac8291056a0a5a148c35913150a3e00389808517186c222861e850f0a8c13fc115035509e600a84b084ef1024203809684e70dc4380427186621aaa131c47f04c509a635c82cf0d75099e38f80350e450996073809684c7110438d403980721c6a130c39f0b2a09743fd85ad09fa21bc1ba86a484b700d412d804906ea183c10f86ba84b7182c37f821f0d7109664d683750b361c22022c0450b690926022898c80230114008874a848b0114008868a848701140088528847f0044022855884730114008853c846b0044022855681e70114079408b808a022a118c0450022090a117c04500220a1a10fc011008a0b32106c011008a1732100c011008a0b720ffc011008a16c20f7c045002208e20f5c01114c9078e02288b883c3011400884fe83bb011400883968397011400887ea833301140088198837f0044022896e837b004447041b3802223aa0d5c0450b15032600880450191064e00884d082f3004426a416f802213320abc011008a1d0a074c011008a13e2073c045002213d206fc011008a13ba027c045009d02ee02284ec816f01142694097808a13a2043c045002213aa042c045110d02061f3876280d30114008860b0d7205e437f4067808a004435b86ef0c0e05e202fc04500221afc51686170b621c8a01cc6c1006705bc395402f805e0b82018c295101900be0e58254805b011400885250392200c43d893b019201a404d80970a6e15544218201032622c2008c0110cc200b433284750ea20202016c031005e07b40088661006619542a4854d09be177439e86510072228c32e401180221d3c04040118022191402f852700661954018802d150a203c32e4039806200b4407401180ce18d40198655007223643208011006200b418c87c10cba016440780e90c99019e01c88170c7207040088651006200b4017815f054100e60338039093e1922033c665010a1974008865108f600cc32a80270c7200e432487570946019a01cc03906de1932042c44f099600e62618086802300cc32a83dd00721994008864d010a0dbc3244039816e18e401c85450f3e1ef4423854b12d502de019865513ba021e32e8031005a00bc073408580661954042849f0cca18e401c8545021202ea042c9dd0946001a040c031005e07b2019c031005e00cc040846708d619ba040c0850cc200c401784850bb217440b68080810b021432880310066111432c83bb006200bc2d7854d094a07bc31e40858882197422283fd0cb102063a788f70c590186164839280bf0dc432640558e1200d4385404992be1bfa023c49d000d011649c855d0a56017c0308047008a012402a84c9010a0204533408384920b8202ac04700920184022805f0106289c02a866d016e1a6406f80870d09037e0af84930f8a2372043c04700920184022805f0106289c0ab869500aa19b423c80b70d32037c34883db114e0f0c0ab869500aa19b423c8673047a011c0248061008a017c0418a2702ae1a5402a866d08f202dc34c80df0d2215d404382510ce9021e040808702e209fc334830d03161a0206fc085010e100c06f40b782ae1a5402a866d016e1a44023804900c2011402f8083087a289a05bc479008e0124030804500be228c512815f016d055e0ab81b30d31055e04180550cda011c0248061008a017c513815708fa086c30a822e82af) (q (ReplayFast.packedGroup 6 0xaf41c380f3045501ae1c1837f00f900ce03580330e5101ae38d847f0a82038c38d81d1077a079c153873d0bba138c2e987bd0b3e057c30d821b082e1d3432981d3038a071c4e08113017614140bc80ab04821b9c03588850e2100ce053871b006a00ca071c0a70e36057c23f80e30b0617a40b287bd0ba617cc242814e82cb057c32988090eae053e39480350e55038e10d82050e56128436a40a78e3611fc0e88727014e038c39484850cae174c39587bd09420ef2071c72701c61c440a7840b080205920a7c2c107160a7c0dd815f0c36053c08a8217009e15ac144815f08fe1684438414f86b6160c2ae40a78e4e1c6c0a7872703761c6c0af847f03a20d1c30d83bd045e114c11a85bd047a0a8c2d084dd0b060ed439e8115042e11bc1d283a30e5202ec0ec81790146029c13882ea845f102c0f3414f8a7e168c2df863110b61c94205814e83cf128439541658e561274392414f893a1caa071c06700a501ae193806b0e36057c23c827d090901ae416806b07fe053c35581650e220c440f3872b01c6180438284a70da9079e393842313e5059645081650f0a11920b2c4790e560ffc41283470049053e1978251029e1cac1ff8479099d053e21a80b505cd03b61f48251064e0b2452e40e38e5611e438888750bd21374485402d8ba21d3c2e9886702ca00b2034c39d028a27ea033c1d1095603b401c80ed0476033419484c30932125413681d1029e096402a806900ce0d1c0714067843611f40e884ab108e019c02f85e90b421f640af81e680d309b411d81d10652053c12c8055095608bc1a3837500d108be19481d1045e007c12d42598652130c24a823313a6107a11dc32904ee08ec1ac825884ef0ca40e0823b11c60d1c289426d84da03b400a87490bd2168440d89a484db03b400a87490bd21dec38d4261843611f42f48847096607a41a8827681fb04241fd40ed855a11f42eb8029094e0ab419481d1095603b411d8347108e1e7c1ba80fd00d108ee10d847d038208bc01089b50c4508be2be821e83d30ddc07341e78bd2168427b876f03aa0ddc11741ad85021bd2048c09103d1053e26183d881fb070447140db81fa145c0ab408f83d2142c06d4053859a0012024c08f02810016002814f00920cb41f682a0800b06b400281c90dba12944d34005835a1cac0b480490dde08ec18c80530e460e7c00281e70a9220140b688328477014c39181ad0e560e7c02486b314821bfa0d6c14f150a0f8402482a10632268a0a7c2d5063222cc0248053109a0164002408f81be148a024c08f00921d9c395816900a61c8c36488b312960fb42c286ee811f1d9c02483e100a6254c4f784a5029d012619880530e461f740f886c913ee070402486ff11c61ef4317808f14a6048625286dc80931f740f8833100a6254c24a80490e6a130c00186dd06ea09b2024c2ed00a6291c253804880a70484156873500a61bfc4af843d056904864d1805380a6048402982b300a60f9c53d877882430f9c18c82a080a70c6402984cb0eee22ca029c8bd035a21b4072879d06321d942f180d100f204bc090839907861f3c02941ad8bc61d9439a831911660e3c06783ef12ea20340d6836106ca10f439884250475009e0138646828f14cc0ab4027894e00a401384ab0996051c00b899f0ece248c409855d0946059e2228696828f2754333402784c20b1c0a3866713ea005e4ee8017004d051e163816703a211144cf8497028e07ca163c26107ea001a130c9930946191a0b3c1670c8e0dc416384bd04c2100c20586f913420f7425281f684c312f41b886470956098401481f707ca0f7436f8457037625b2163c64707c20b1a0b3c16704c3129c32341678052082c32381f707c20f744ce82730e1d04ee37c843d0df5048e17f84810e721814091830302761c3c128816705ce02d421a83c482cf120439c8123060604ec38786110bf20bfc4f0847904a223ec1a38859104904ee091830302761c5424086110bf211e417f815f0e8a098416c89e10816175410a83b7068e028c0b342d982460c0c24086110bf211e41d7813b0e2a1d1424e84f284fb174c2cf879f0f7a05ea130c4810c2207042fc413b890218442fc81c10276048c181826106ba2a2a130c4810c2217e409183030e722784130806b0e1d0986130815f04361d32130c7bd14b504ee09d84810c0a02d405186110bf2048c181873903820854420870e842b057c3c8873c8277048c181873905fe0bac128870f02760e84240812306061c4c30885f908f2000c25286d08277120430885f902460c0c39c82ff05d60944387823d02be11e409d83b882471204302873905fe048c2fd85f88247070409186f502be10ac10a88d5094a0814366421588f225ec242412388f2094447d8619068e1ecc1f486fb090a174c3cf8123078905ee23c821b03a6194c05183b9047a0b8a091c435084a048c37f4055842a00a407687030902183c13e80550e1a05ec35d815f038608e20bdc17b0e0209f438484c3042a00a40768703066a2a14382839f04c2282c12b880484fb085401480ed0e0610f4383849d05021c32139c47b081606ec31942618de205ec38080ed0e062a14066870504c21b8210ac4a50e0e05ec38084450e0a2a14003417b890205ec02a870d04fa09cc0768703090205ec02a870d08f61c240138705042a) (ReplayFast.packedGroup 6 0x2834114822b06f20dd4153810f0105029e009809503e2006c0148053014e02840d640a7802600a40e4818700a50286139884b142e1aa204ac01b00a612ac00980a0810309cc35f401b8652014c00d88c500ce23c202dc07b063e0164072808105e20c0402d85e514a223241ee876501ea2744247815c8103004c0148053113a189435b85350d8a00f40dd82290aba14ac407816310ae23c203dc4c30f360ab43db8a85002600a402984ab063e0724471805d0f3e0d1c402825700f603ec39f407b802600a403d8467141501ee009852d005101e61f389ce80bf0c6401a8005002600a40e488e30212017c3b386bd06de01c6251800880bf00d4009802903920c64471879f113e03d41a3805f13660aa408c835f0101017e01a8005002600a4482852d07fa0ada02ec31905ca037407a40138026031c01a8005004e031c01a800500ba004c02f84a50652019c26180cd1442251c22286c309ca053202ec4a500be1c9402e843d0e4d0176009805f0dee129401a800500ba0ca403384c30d8225042728a210d560c24061837500120d641a6873a80bb017c009899e80af1aac3b386c080731d9c356401380be129400989a5094a031c02f80570e4a112401a801300720a2c002847b063200542ef80650a8a156c471895909b607343b285e3017a07b403c85a30bd612c41a3886305ae255c05c886b10f201fc12780710266061402e4079876a0ecc0b9822d11ea049c0534057894a031c02f8013006a001400a85df02d201942a2875c80270c64009824d0c32129404080068027017c009886d00ae1d9c3b280d100f209ac2f140578942001402f84a500ae0ffc1e083e713e1015e02f8319094a054c424401380260c6402f84a50eca0fbc06780b305ce025402b840d00f606241128202812b1d941f781e50eca0fbc04a831913c6017c250800506d6019c04e40958eca278c1f7831908c207940f94013812a129c009876480bf017c1ff884500be129400a84a10009017e252800700be0f7405d83190196035a05dc0350221017e05680bb018e00d44a98005023603cc02f836f0c26090c35e411b867203cc0638035000a187405d834b0d7a057c0e0895305dd04460798107804e0012079ca85018f129400340bb894200142528017000d02b6253800881370c6404d82e704aa08dc2f140a78462055a04dc3190d05025608d811d10c501ae0aa819280ab007c01081d2804b00a436d400d82be202410a81d50222022a004c1070d760034386821b00aa1c2c23c80250e0201ac02a870b020e1aec00680090e19024604d80c8801b003425086ce805b0254048400d81761c3402a870b004a1c0407986bb001a0c3418883030dc21a9441180c70e0611dc016873c810706f41138517016e063c0e7400d810602ec38680550e16009438080ad090e176c2ee83730b32138c1b88647001a1c0c016802500aa1c2c38086470bba138c2ed85990c1e04fc442822d071a081c10481a50022055c04b80a701d616e2006c0250e0203cc35d860f018e0032056c08301761c3402a870b004a1c0407986bb0c1e11dc381848b018e176c2ee83730b32138c323800d852a261437086a5027e003411680a7034a055a041c0550e16009438080f30d760d1c09484770e06020c24585db0bba1ee427183730c8e0e0c4c2822b045a1a9410480110a02048c056412980aa1c2c012870100d60824103834701e61aec307864706e20dcc1bf8383090e174c2ec85db0bba167c2ba87b909c608b40d2801101d2140404b856d054e0a8c4c286a5015a048c38186930e0a2134370883911fe0e8c12f4123852a00f437040bb80aa1c2c012870104161eb2059c3171235020e012870100aa1c2c1868123052a1b8201dc3130fad009602a870b004a183c08386bb08f2121426e8199029d009602a870b004a1b841be80830e1a128436780f30d7600ec35280bb062620da041c0550e1604d404181310ba61e7c23a80890c1e13740cc86bb01660594258821d0306129409441838e12183c1d781e50172017414c83f7115601120b2c21d06fa183c13f8299150102ce02a870b08ea0df430780b30ba617740c1879f09c6067c259408380aa1c2c23a837d0c1e1b3c04181c9041612142e981830f3e14940ca413582ca04d40c680550e1611d41be860f1056060e2e980890f3e281c0d5416580aa059209ac05502ca02ce02a81030e15020e02a870b0f5e1b3a012c0830e0a0094220870901661c340c185d30bba1e7c27184450e0e04d41a3852d03a104d6059870d05920c9c1ca81350456082c0e8c4a50d9d060e059870d02630154415870a804b01543858475004904a602a870b0e0611dc1be84850ba6167c3cf840f00aa1c2c38184770c1e1c1c09882790ffa0a1c3144083918a1c0c04187090252053e162870c810702cc462870300aa1c2c386873d09ba183c0cc814e80e3020c038402580aa1c2c23b8183004a1c0a0e2c23f0382225a0d3c1c110f502ee367874f0176072443d412980aa1c2c23b84850252059610d814f92c61aea094c5d30f3e102c259410780aa258a06dc205038615742ad84f70a4a075c0fd84c5034e04a4049810701b503ce10280550e1603cc02a895b0e1503ce2e985d10bba1ef43a784e3116a1d02071c3ab02f103061ba86b881771a9436789df039202ae06081e0814f)))) (q (q (ReplayFast.packedGroup 6 0x17a017c08d093a128401780bf01b900be2608363005e10a425d402f862a0d8c17084c1005e08dc17a40bf800e022c05f847901b21ae205fc0070f4e121c2e985d10f7a1d3c284805f06ea034c1bb86b90df21b340d387f11296060410280e9017e05240bc40dd805203661ba805e811b127402f80d1000e023418a89f100a2047a06bc20502a1034e1ba86a281a30dd409d40cf885e1142066c1c114ad00de1908036818f110c0ab40a581da029442040c5894a1ad2061c283002500261ac8008817b11f412140bb88fe18fa05cc475104902a6527803880cf019c41740a7879608fa052c32f0b4902863c68056813f1e6402b409b8202014a04ac0f10049023e1a28008800b0014481408b800a0c12040c00501fd01ee002812c80f300144d44077800a272203ac00513cd01ce002891280db00144a64067800a2712032c0051385018e002828480bb00144c7405b800a190a02cc0050e2d015e002862680a700143974047800a07d2020c0050e6500e60028736806b00143764029800a1bf2013c0050d8d006e00286b0802f00143944013800a1c82005c0050e6e1b745308722800f258c002c005002e006c333800708fa014a003c01700c900160098029000a0f2400b8027008e23c402e8205014a1f7c0054005806a015c00380390632005c3bb83dd0082002402c8005059e018a02cc01300520814013804708fa04243c0855b0fbe16aa020c0270036127c265400780720c64013801700361b043bb83dd0996009c4478006807300e400b86bf004e1b14029801301a500e601a8027008e004c01480390b561c7c04d813f08fe028c3f64039802600a402d88e4806b009c00b801b002600a4001803507ca0fac4dd807304cd00d600980290036005c001802711521e7426581f30082002c2db8072804f009c1f08035000a004c0148017008e006c00189cf08fa0314198829d07820aac21c402780b2006c01a8005002e004c01489cf004e1ecc01c4059803600d400b801300f200a200bc767059a001400b805900f600e4033405990da01dc00b8047002600a402c86ab000e00d400280fb002a183202cc07500ee006c0098029093e01b40e4805880f7001c03bc4a300e901b600280678036009a00bc2cd002d017e24f8008802f006c002802700ce0f7400b805f0026001400d84cb102e01d40368077141a0d1c1ee82d7094628fa03bc00500ee027a036c013005201b42f44075808e0dbc0044067802e019a036c8130575019e00d807480bf006c146807b0995011e00d805f0e2a004c014806701aa011c37980d9102615744258005093a1fd2023c06d000a017c023406d802600a40e4801b00be061c38a405f80ce006c3098013005200d4002820b00da017c388803910da233c0e485cb113e1c3c15b81b5045609ec09b84150401017e02f806701aa07cc03dc035002f005c002406d803601ea02fc01b00da017c03d871480bf006c02f870f00da1bcc00980290c26113c0dd844306f226f40ab80e7010215742de88f503d6022c42d82bf0bce1b8a040c06d0036004c379806701aa07f202fc01b00be226c00d806d00f700d4083405f8036004c014807b0e2a00d40ef805e80f7259c1ee801b00da113c265888f0fe901b60368917003601ea036c01b00da01ee44d801b006a00e419183d680db006c38780130052077c4cb86bd027a08140af87bf037601b438a40498aba23d411683770091019e00d86a70ece006c03380350b56226400d8067006a019409e83dd111e239a032c01b00c9019e00d86a70ece0ac4032c013000600a202bc013005200e439381bb00361c4402e88e5124a015a02ec0130052016e0e4889e8073006c0098029006a001401c83e700b61c4430d879d00ba07241a3889f03fe241402b405f8562000a02dc039006a00141f3879d002600a400d805b03e2000c02f847d1091016e01a80130052006c0e4805f00b3227c0b340398632004c0148035000a006c0e4805f11c600544d285df00c9006e009802900a60ca400d8a85055a130c24a8499128200e40f8807b00b21514409859f0f3e15740fb800903b611941ba837704260e7c30586df0d461ffc105820080b3004c01481c9129100e600d8053150a019c15684ab002600a43608953007227344b24039802600a4029801b150a019c36084c312820ab4255895314220ca424a83ff002a08cc02d82690151006e02984ab002600a402c889d003602e421e86c309460dd4004401b80b2006c01c85ab0dd600f42d583090652004c01481c90c12030c49980a3011d00e6009802900a6082c3ef855d1026277c21e837500e200e202cc0590036029c05080090102025437d40a78026014c25580a701730abc3ea40a7802600a4029801b01fa1ae421e805b0d85028619c80130036014c25580950df6016c25440958652004c01482f103920164029820b09021f7c325889f0dee0f74528828e81030ca439d825306b223e4499801301ca128c1484059802600a402980950416006c02c81ad113a02043b380a0812b006c02c800b0171006e04a81df002600a4029801b0416029a00dc013005202540e481f100360ca402984ab0b56188c38f809f041602e444f88e30456136c3cf813714ee283415382008173004c0148053041612ac04f871f0c461bec09c854510261e7c292855d14ee) (ReplayFast.packedGroup 6 0xce2e987bd013e016a015c0030012019440680a30f4e00ac3a986c08057019403a8625005500b620e80a5006a006c04588db1219000e0018059005a00e41a5802700ae0174423402d80060164013802d015a0092001c0030c2600cc35e801380b620aa001c36f0026019400180ad0019004e0058013118a019400180ad011a2192009c01300e700e402b802705be005a016c3710059004e03280030122004c25289f88027019400986bd0066184c049401380ca000c048800b090a129400980730ba61e7c26e809500d2026422280870d8102660cc86c2812b026c18689fc802709441f483170166004c30c819105ed0246032800d0c4a0e143684087810e1c92046c065012a0142009c31b0c320efa005c00b004e0234009402d86e600e402b81c3021215142ad88e9041a00b4064408786e6021a000c001049502160008a4c810300040404075800201d2032c00100c9018e000806280f30004315406f80021cc201cc0010071013e00086c8809b0004359404b80021cd2024c0010e5500ce0008718802b0004377400f80021bfa006c0010db9002e006800b0e36003c220871e801f003400589a500020034391800f0ba620aa007c00107ea003422786bf0e46185c3cf87bd108e1d2415380c300de044c0ce8044801b0004006800b00f2005444d88f1090a174c3cf80330e561c9c084800f015a26e2019c0010016005403c800d090a174c2cf87c911e2226c1b989db0f3e17d44408244802b002c00a86c100021cac10d803302050056000800d001601e424285d30b3e1f2400084850ba61e7c2cf839f00921b2435e801506e6026412240498002113c049871900960124027404b890a112c1b981570ace174c2cf804b009a206c222841a80931214225837302ae140c2ee84e30ba61ef42cf8049042e05843b488fd0176071c41d812480931214225839f06e6055c2e9859f016e20e407582ed090a17441cf874f0ba6012423880910fe1017e222805e809f00044d14015882e12cc0cd83b4801b003400a800100f2002c24285d30f3e167c3e485dd09c6027402783150151013e40c879f0bea057c05482ff0656220c122804f022e1a8a027c39f010a013c05040a98f7a1e7c2cf815f02f502760198846802b0054062800d00161b0441585d10e9e248a00ac00d0016027400a85df101102760058848801b0004005872b073e01e424280a90ba6167c3de807313b600041fa872b13ee1dfc15286c9089e0484000862b001a196c0f140738002269a024c1c10aa90036107857e80170124006800b006e000403c844f0bae01cc05686d280e7000403c840b099d017e000805f0db900360058037001a012432b829280930004005844f14021cc4000844f094a018a006c00d001600dc32b80010016003401f803700f212142e9879f044204ac2e8874f0c2e025c51684431276039a01fc411069e02e2006c001001a1c8c03c800b089e12142ec84df09ba0df44fb826301aa06ec2218048801b0004005803700f212142ee84e3001a195c0dd89c7045100360008079001612142ec84df0ba61ef413780370c561c8c4fb844303760ddc074817d01ce055c273803f14ea06cc0e0800c80a3121c034805a804700043fb400b8002008c01b800b0c2e1c8c028874900bb17a42f784f709c60712028c00100a21c8a005c001004600dc03c800b00a2133a005c0010046002c039831c8017000401b80790016133c1be8417082a02b431287a70206054402e801f0355002e0008037015a002a011c03700460004391861700f2024e242805b89ba0662011c0370046016c0008079099d016e000802300f202a4242846d08de0e8402d4023800200dc03c8093090a174c26e859f0f7a008c0cc4093800200dc03c862b13ee121400585d30bba07e42cf87bd0aa2138c049819f0139024e02682a5054e0a6c4e080ef08da0e941d18827068614640498178813b12142ee84e30ba61ef404e82191022042c115409d80020ddc31581e3037e025a01bc0010d7e17fc36480790e7a174c2ec879f0b7e00dc20585d5016a12cc08a840f10b60e04124403780021afc39e85d30f3e1b2403c803700a212cc056862480a301c400a403780021b1435f873d0ba61e7c2cf85ff0d920f2403c80c1013a103c0ba837700a2022447680370d6e068c0e580e707421ffc04b40b58baa102c39e85d30f3e12cc08a800f069e02d404b844303d102d639e85d909be16fc2e9859f033606dc1db845302fa09d41614085890617640b6825d01420b4416983bb06f20212027c2d105a6013a02ec2230206044c0a8404f809e025c2b5816f048e0172050c1c110150236000803900ae02f2036c16b01c6155202dc5d30ba215541cf805a8047008c00f802101de17fa034c0a10bfd017e0e1820502961d0202dc74f06ee21ec0e5402f82820492000c001005e016a000c4a100d2017c017836f08f200043684069800e00bc48f406181ee131202ec15912c1014e35b83130d3900be1b1802f0656014c02e84c1059201a202ec49d011a02fc029c053005e0cac1b182e5016a033a029c053093a00bc1b184a1000e0234452823d089a028c02e8253065627c402882cb01c20bda02ec7a700ba035c036402f86c600bc19380d109820182029c041087a127402940d1805e023424e80bf909a27c2046c49d01a2)) (q (ReplayFast.packedGroup 5 0x11c00488c50086003a004c08b00d2004401c8009004d0046045806900ca121c2e884dd0e9e03040cc8022801f00440a1800e80230f6c19580af028a1d8a007c32b001d0036005800500060c5400682f7025e003e1ed88a7002a1162006c3db062a0e3c3f28a35114e10e421680b1006100160398001000601940028017001e030400683750ded00361be80110116035400684848023121c2ed800d0f72007402d400d8436174c2ee879f0f7a138c09588470e9201541bb844b03d20d3c28f802f012d0016002800d0d82111425286c2801b003430d8013009100360018315001600041d7844f00ca020441585d309ba1e7c3de812b0436211c3a4844b00aa0d1c1a7826105ca0114051815b03a5001600080030016003401c8057004e00940e181090422156c1bb8375041a08e44be8229032e001401480a3021606bc0088097083a00c40d0834f02fd00360008065001a013c02484850ba61ef4292844b00be0ddc0a3400d801a0d1c3128102802b0d943b1400d800200340608015001f0dd4007401583520bea006c00100160ebc2278065001a17fc02786c10d6a20ac3d785d30bba02241a7879f09c600544b2400d8002019400d8079009200340e184850ba61494042806108960d0407c806d01d1006e31280010006019440680a30f4e075c08285390f1e153c19e833b136211cc36a8603014d005e00180a5001500060568000801300a40f7801a8003002401c8027004a04242a280010036000c00b89df0051005e01c8027004a04242a28315052e0bda000c001001600ac0014009815a0004001837d0016019400485ff009e005c31288c50056022c24384210ba61774044879f09c6019c0cf82a70355005e00583db06fa01941768747002e1a7402984870ba21d3c3d3887b0155002600083c90006002c2278065001200b403c800f001a08141bc81c301b6266411581b1037a072c015804d0616121c2e987bd075a217c2a9806a805b0024001800100161894015802d011628cc210402d918a002a015c18b114d0026001802b001a08140e1815101460024406402b8006000400583db002e019402882ff071e0bdc1fb800900fe023c03882b8802f0c840654015833e1114022400180060004056803900f6002c0528035002e009c02b800906fa00940e18109041a156c2b880a305d228a440682e5034a0784002832b04ba00b2000c0ad0006002c052837d089e019401584850ba617743cf852509c600042ff804f0d6a1ae435b862500ce12cc1bc830700fa0a9c0448083045100062ee84e30bb215d42e987bd0066012400a800f001a0004225837913320c1c3a0817703b9) (q (ReplayFast.packedGroup 3 0x110c49d841102260992001c003001a000401b86c5009e17fc03284850bba138c22181bb000a1ae41bc80df0a46231435b800b01120dc453540058006000436281bb00ca121422185dd09c6174c3cf804f0bfe0bb404481b9045a049c004800503c1000e0018001009610f403784a500c50036000807701020034001c065090a174c26e87bd00060662006c00111e1002e00c85db0f72176426f85d30f3e0c2c006803d0016043425a810f022600ea005c00b06f202dc063400d882606dc259819b0c75002e20882bf01720a8c0b8400982ae24b405b4005807e0992001c01f00420332000c00d001600140008003118a) (ReplayFast.packedGroup 1 0x70002000c020802700ae00e40e0821f033213dc40981c50ab61e7c3a488470442))))))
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
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H3_R1_H3_R1_H1_R1_H2_R1_H2_R1_H2_R1_H1_R1_H1_R1_H1_R1_H4_R1_H3_R1.H1 := by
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
  have Z161 := (m.upC 3 0 [11, 19, 35] (by decide))
  have Z163 := (m.lowC 3 0 [2, 1, 7, 11, 35] (by decide))
  have Z188 := (m.lowC 3 1 [2, 1, 7, 11, 19] (by decide))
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
  have Z292 := (m.upC 6 0 [2, 14] (by decide))
  have Z293 := (m.upC 6 0 [2, 22] (by decide))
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
  have Z376 := (m.upC 8 0 [9, 0, 24] (by decide))
  have Z379 := (m.upC 8 0 [10, 12, 0] (by decide))
  have Z382 := (m.upC 8 0 [10, 0, 24] (by decide))
  have Z383 := (m.upC 8 0 [10, 0, 40] (by decide))
  have Z396 := (m.upC 8 1 [9, 10, 0] (by decide))
  have Z399 := (m.upC 8 1 [9, 12, 0] (by decide))
  have Z405 := (m.upC 8 1 [10, 12, 0] (by decide))
  have Z421 := (m.sepC 9 (by decide))
  have Z422 := (m.upC 9 0 [8, 11, 13] (by decide))
  have Z424 := (m.upC 9 0 [8, 11, 25] (by decide))
  have Z433 := (m.upC 9 0 [11, 13, 25] (by decide))
  have Z443 := (m.lowC 9 0 [8, 11, 13, 1, 41] (by decide))
  have Z446 := (m.lowC 9 0 [8, 13, 1, 25, 41] (by decide))
  have Z451 := (m.upC 9 1 [8, 11, 41] (by decide))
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
  have Z504 := (m.upC 10 1 [11, 8, 42] (by decide))
  have Z507 := (m.upC 10 1 [11, 14, 42] (by decide))
  have Z513 := (m.upC 10 1 [8, 14, 42] (by decide))
  have Z521 := (m.lowC 10 1 [11, 8, 14, 2, 26] (by decide))
  have Z526 := (m.lowC 10 1 [8, 14, 2, 26, 42] (by decide))
  have Z527 := (m.sepC 11 (by decide))
  have Z532 := (m.upC 11 0 [10, 15, 3] (by decide))
  have Z550 := (m.lowC 11 0 [10, 9, 15, 27, 43] (by decide))
  have Z551 := (m.lowC 11 0 [10, 9, 3, 27, 43] (by decide))
  have Z552 := (m.lowC 11 0 [10, 15, 3, 27, 43] (by decide))
  have Z553 := (m.lowC 11 0 [9, 15, 3, 27, 43] (by decide))
  have Z554 := (m.upC 11 1 [10, 9, 15] (by decide))
  have Z556 := (m.upC 11 1 [10, 9, 27] (by decide))
  have Z559 := (m.upC 11 1 [10, 15, 27] (by decide))
  have Z565 := (m.upC 11 1 [9, 15, 27] (by decide))
  have Z567 := (m.upC 11 1 [9, 3, 27] (by decide))
  have Z575 := (m.lowC 11 1 [10, 9, 15, 3, 43] (by decide))
  have Z577 := (m.lowC 11 1 [10, 9, 3, 27, 43] (by decide))
  have Z578 := (m.lowC 11 1 [10, 15, 3, 27, 43] (by decide))
  have Z579 := (m.lowC 11 1 [9, 15, 3, 27, 43] (by decide))
  have Z580 := (m.sepC 12 (by decide))
  have Z587 := (m.upC 12 0 [13, 8, 44] (by decide))
  have Z596 := (m.upC 12 0 [14, 28, 44] (by decide))
  have Z599 := (m.upC 12 0 [8, 28, 44] (by decide))
  have Z601 := (m.lowC 12 0 [13, 14, 8, 4, 28] (by decide))
  have Z602 := (m.lowC 12 0 [13, 14, 8, 4, 44] (by decide))
  have Z610 := (m.upC 12 1 [13, 14, 44] (by decide))
  have Z627 := (m.lowC 12 1 [13, 14, 8, 4, 28] (by decide))
  have Z628 := (m.lowC 12 1 [13, 14, 8, 4, 44] (by decide))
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
  have Z668 := (m.upC 13 1 [12, 5, 45] (by decide))
  have Z670 := (m.upC 13 1 [15, 9, 5] (by decide))
  have Z674 := (m.upC 13 1 [15, 5, 45] (by decide))
  have Z677 := (m.upC 13 1 [9, 5, 45] (by decide))
  have Z688 := (m.upC 14 0 [15, 12, 6] (by decide))
  have Z695 := (m.upC 14 0 [15, 6, 46] (by decide))
  have Z701 := (m.upC 14 0 [12, 6, 46] (by decide))
  have Z704 := (m.upC 14 0 [10, 6, 46] (by decide))
  have Z714 := (m.upC 14 1 [15, 12, 6] (by decide))
  have Z717 := (m.upC 14 1 [15, 10, 6] (by decide))
  have Z723 := (m.upC 14 1 [12, 10, 6] (by decide))
  have Z729 := (m.upC 14 1 [10, 6, 30] (by decide))
  have Z739 := (m.sepC 15 (by decide))
  have Z745 := (m.upC 15 0 [14, 11, 31] (by decide))
  have Z751 := (m.upC 15 0 [13, 11, 31] (by decide))
  have Z752 := (m.upC 15 0 [13, 11, 47] (by decide))
  have Z755 := (m.upC 15 0 [13, 31, 47] (by decide))
  have Z758 := (m.upC 15 0 [11, 31, 47] (by decide))
  have Z761 := (m.lowC 15 0 [14, 13, 11, 7, 47] (by decide))
  have Z772 := (m.upC 15 1 [14, 11, 47] (by decide))
  have Z778 := (m.upC 15 1 [13, 11, 47] (by decide))
  have Z786 := (m.lowC 15 1 [14, 13, 11, 7, 31] (by decide))
  have Z795 := (m.upC 16 0 [17, 18, 0] (by decide))
  have Z798 := (m.upC 16 0 [17, 20, 0] (by decide))
  have Z806 := (m.upC 16 0 [18, 24, 0] (by decide))
  have Z811 := (m.upC 16 0 [20, 0, 48] (by decide))
  have Z814 := (m.lowC 16 0 [17, 18, 20, 24, 48] (by decide))
  have Z840 := (m.lowC 16 1 [17, 18, 20, 24, 48] (by decide))
  have Z847 := (m.upC 17 0 [16, 19, 25] (by decide))
  have Z849 := (m.upC 17 0 [16, 19, 49] (by decide))
  have Z854 := (m.upC 17 0 [16, 25, 49] (by decide))
  have Z856 := (m.upC 17 0 [19, 21, 25] (by decide))
  have Z858 := (m.upC 17 0 [19, 21, 49] (by decide))
  have Z860 := (m.upC 17 0 [19, 25, 49] (by decide))
  have Z863 := (m.upC 17 0 [21, 25, 49] (by decide))
  have Z898 := (m.sepC 18 (by decide))
  have Z900 := (m.upC 18 0 [19, 16, 26] (by decide))
  have Z903 := (m.upC 18 0 [19, 22, 26] (by decide))
  have Z907 := (m.upC 18 0 [19, 26, 50] (by decide))
  have Z913 := (m.upC 18 0 [16, 26, 50] (by decide))
  have Z916 := (m.upC 18 0 [22, 26, 50] (by decide))
  have Z937 := (m.upC 18 1 [16, 22, 50] (by decide))
  have Z945 := (m.lowC 18 1 [19, 16, 22, 26, 2] (by decide))
  have Z952 := (m.upC 19 0 [18, 17, 23] (by decide))
  have Z957 := (m.upC 19 0 [18, 23, 3] (by decide))
  have Z963 := (m.upC 19 0 [17, 23, 3] (by decide))
  have Z975 := (m.lowC 19 0 [18, 17, 27, 3, 51] (by decide))
  have Z976 := (m.lowC 19 0 [18, 23, 27, 3, 51] (by decide))
  have Z977 := (m.lowC 19 0 [17, 23, 27, 3, 51] (by decide))
  have Z1004 := (m.sepC 20 (by decide))
  have Z1022 := (m.upC 20 0 [16, 28, 52] (by decide))
  have Z1027 := (m.lowC 20 0 [21, 22, 16, 4, 52] (by decide))
  have Z1035 := (m.upC 20 1 [21, 16, 28] (by decide))
  have Z1037 := (m.upC 20 1 [21, 16, 52] (by decide))
  have Z1053 := (m.lowC 20 1 [21, 22, 16, 4, 52] (by decide))
  have Z1056 := (m.lowC 20 1 [22, 16, 28, 4, 52] (by decide))
  have Z1057 := (m.sepC 21 (by decide))
  have Z1060 := (m.upC 21 0 [20, 23, 5] (by decide))
  have Z1063 := (m.upC 21 0 [20, 17, 5] (by decide))
  have Z1065 := (m.upC 21 0 [20, 29, 5] (by decide))
  have Z1067 := (m.upC 21 0 [20, 5, 53] (by decide))
  have Z1069 := (m.upC 21 0 [23, 17, 5] (by decide))
  have Z1073 := (m.upC 21 0 [23, 5, 53] (by decide))
  have Z1074 := (m.upC 21 0 [17, 29, 5] (by decide))
  have Z1076 := (m.upC 21 0 [17, 5, 53] (by decide))
  have Z1077 := (m.upC 21 0 [29, 5, 53] (by decide))
  have Z1105 := (m.lowC 21 1 [20, 23, 17, 29, 53] (by decide))
  have Z1110 := (m.sepC 22 (by decide))
  have Z1120 := (m.upC 22 0 [23, 6, 54] (by decide))
  have Z1126 := (m.upC 22 0 [20, 6, 54] (by decide))
  have Z1129 := (m.upC 22 0 [18, 6, 54] (by decide))
  have Z1142 := (m.upC 22 1 [23, 18, 6] (by decide))
  have Z1148 := (m.upC 22 1 [20, 18, 6] (by decide))
  have Z1163 := (m.sepC 23 (by decide))
  have Z1168 := (m.upC 23 0 [22, 19, 31] (by decide))
  have Z1172 := (m.upC 23 0 [22, 31, 55] (by decide))
  have Z1174 := (m.upC 23 0 [21, 19, 31] (by decide))
  have Z1176 := (m.upC 23 0 [21, 19, 55] (by decide))
  have Z1178 := (m.upC 23 0 [21, 31, 55] (by decide))
  have Z1181 := (m.upC 23 0 [19, 31, 55] (by decide))
  have Z1210 := (m.lowC 23 1 [22, 21, 19, 31, 7] (by decide))
  have Z1214 := (m.lowC 23 1 [22, 19, 31, 7, 55] (by decide))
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
  have Z1344 := (m.lowC 26 0 [27, 24, 30, 18, 58] (by decide))
  have Z1345 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1346 := (m.lowC 26 0 [27, 24, 18, 10, 58] (by decide))
  have Z1347 := (m.lowC 26 0 [27, 30, 18, 10, 58] (by decide))
  have Z1348 := (m.lowC 26 0 [24, 30, 18, 10, 58] (by decide))
  have Z1380 := (m.upC 27 0 [26, 31, 19] (by decide))
  have Z1417 := (m.upC 27 1 [25, 11, 59] (by decide))
  have Z1422 := (m.lowC 27 1 [26, 25, 31, 19, 11] (by decide))
  have Z1423 := (m.lowC 27 1 [26, 25, 31, 19, 59] (by decide))
  have Z1426 := (m.lowC 27 1 [26, 31, 19, 11, 59] (by decide))
  have Z1428 := (m.sepC 28 (by decide))
  have Z1450 := (m.lowC 28 0 [29, 30, 24, 20, 60] (by decide))
  have Z1451 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
  have Z1452 := (m.lowC 28 0 [29, 30, 20, 12, 60] (by decide))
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
  have Z1541 := (m.upC 30 0 [31, 26, 62] (by decide))
  have Z1585 := (m.lowC 30 1 [31, 26, 22, 14, 62] (by decide))
  have Z1601 := (m.upC 31 0 [29, 23, 15] (by decide))
  have Z1609 := (m.lowC 31 0 [30, 29, 27, 23, 63] (by decide))
  have Z1610 := (m.lowC 31 0 [30, 29, 27, 15, 63] (by decide))
  have Z1612 := (m.lowC 31 0 [30, 27, 23, 15, 63] (by decide))
  have Z1613 := (m.lowC 31 0 [29, 27, 23, 15, 63] (by decide))
  have Z1644 := (m.upC 32 0 [33, 34, 0] (by decide))
  have Z1647 := (m.upC 32 0 [33, 36, 0] (by decide))
  have Z1661 := (m.lowC 32 0 [33, 34, 36, 40, 48] (by decide))
  have Z1670 := (m.upC 32 1 [33, 34, 0] (by decide))
  have Z1673 := (m.upC 32 1 [33, 36, 0] (by decide))
  have Z1679 := (m.upC 32 1 [34, 36, 0] (by decide))
  have Z1693 := (m.sepC 33 (by decide))
  have Z1694 := (m.upC 33 0 [32, 35, 37] (by decide))
  have Z1696 := (m.upC 33 0 [32, 35, 49] (by decide))
  have Z1699 := (m.upC 33 0 [32, 37, 49] (by decide))
  have Z1705 := (m.upC 33 0 [35, 37, 49] (by decide))
  have Z1715 := (m.lowC 33 0 [32, 35, 37, 41, 1] (by decide))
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
  have Z1754 := (m.upC 34 0 [35, 42, 50] (by decide))
  have Z1772 := (m.lowC 34 0 [32, 38, 42, 50, 2] (by decide))
  have Z1774 := (m.upC 34 1 [35, 32, 42] (by decide))
  have Z1778 := (m.upC 34 1 [35, 38, 50] (by decide))
  have Z1780 := (m.upC 34 1 [35, 42, 50] (by decide))
  have Z1786 := (m.upC 34 1 [32, 42, 50] (by decide))
  have Z1789 := (m.upC 34 1 [38, 42, 50] (by decide))
  have Z1795 := (m.lowC 34 1 [35, 32, 38, 50, 2] (by decide))
  have Z1798 := (m.lowC 34 1 [32, 38, 42, 50, 2] (by decide))
  have Z1799 := (m.sepC 35 (by decide))
  have Z1803 := (m.upC 35 0 [34, 33, 3] (by decide))
  have Z1810 := (m.upC 35 0 [33, 39, 43] (by decide))
  have Z1812 := (m.upC 35 0 [33, 39, 3] (by decide))
  have Z1820 := (m.lowC 35 0 [34, 33, 39, 43, 51] (by decide))
  have Z1822 := (m.lowC 35 0 [34, 33, 39, 51, 3] (by decide))
  have Z1823 := (m.lowC 35 0 [34, 33, 43, 51, 3] (by decide))
  have Z1824 := (m.lowC 35 0 [34, 39, 43, 51, 3] (by decide))
  have Z1825 := (m.lowC 35 0 [33, 39, 43, 51, 3] (by decide))
  have Z1828 := (m.upC 35 1 [34, 33, 51] (by decide))
  have Z1837 := (m.upC 35 1 [33, 39, 51] (by decide))
  have Z1839 := (m.upC 35 1 [33, 43, 51] (by decide))
  have Z1847 := (m.lowC 35 1 [34, 33, 39, 43, 3] (by decide))
  have Z1848 := (m.lowC 35 1 [34, 33, 39, 51, 3] (by decide))
  have Z1849 := (m.lowC 35 1 [34, 33, 43, 51, 3] (by decide))
  have Z1850 := (m.lowC 35 1 [34, 39, 43, 51, 3] (by decide))
  have Z1851 := (m.lowC 35 1 [33, 39, 43, 51, 3] (by decide))
  have Z1857 := (m.upC 36 0 [37, 32, 44] (by decide))
  have Z1876 := (m.lowC 36 0 [37, 38, 44, 52, 4] (by decide))
  have Z1900 := (m.lowC 36 1 [37, 38, 32, 44, 4] (by decide))
  have Z1901 := (m.lowC 36 1 [37, 38, 32, 52, 4] (by decide))
  have Z1905 := (m.sepC 37 (by decide))
  have Z1915 := (m.upC 37 0 [36, 53, 5] (by decide))
  have Z1918 := (m.upC 37 0 [39, 33, 5] (by decide))
  have Z1920 := (m.upC 37 0 [39, 45, 5] (by decide))
  have Z1921 := (m.upC 37 0 [39, 53, 5] (by decide))
  have Z1923 := (m.upC 37 0 [33, 45, 5] (by decide))
  have Z1924 := (m.upC 37 0 [33, 53, 5] (by decide))
  have Z1925 := (m.upC 37 0 [45, 53, 5] (by decide))
  have Z1938 := (m.upC 37 1 [36, 33, 5] (by decide))
  have Z1944 := (m.upC 37 1 [39, 33, 5] (by decide))
  have Z1946 := (m.upC 37 1 [39, 45, 5] (by decide))
  have Z1947 := (m.upC 37 1 [39, 53, 5] (by decide))
  have Z1949 := (m.upC 37 1 [33, 45, 5] (by decide))
  have Z1950 := (m.upC 37 1 [33, 53, 5] (by decide))
  have Z1978 := (m.upC 38 0 [46, 54, 6] (by decide))
  have Z1988 := (m.upC 38 1 [39, 36, 6] (by decide))
  have Z1991 := (m.upC 38 1 [39, 34, 6] (by decide))
  have Z1997 := (m.upC 38 1 [36, 34, 6] (by decide))
  have Z2011 := (m.sepC 39 (by decide))
  have Z2022 := (m.upC 39 0 [37, 35, 47] (by decide))
  have Z2023 := (m.upC 39 0 [37, 35, 55] (by decide))
  have Z2028 := (m.upC 39 0 [35, 47, 55] (by decide))
  have Z2033 := (m.lowC 39 0 [38, 37, 35, 47, 7] (by decide))
  have Z2035 := (m.lowC 39 0 [38, 37, 47, 55, 7] (by decide))
  have Z2051 := (m.upC 39 1 [37, 47, 55] (by decide))
  have Z2054 := (m.upC 39 1 [35, 47, 55] (by decide))
  have Z2060 := (m.lowC 39 1 [38, 37, 35, 55, 7] (by decide))
  have Z2061 := (m.lowC 39 1 [38, 37, 47, 55, 7] (by decide))
  have Z2076 := (m.upC 40 0 [42, 44, 56] (by decide))
  have Z2078 := (m.upC 40 0 [42, 32, 56] (by decide))
  have Z2080 := (m.upC 40 0 [42, 56, 8] (by decide))
  have Z2081 := (m.upC 40 0 [44, 32, 56] (by decide))
  have Z2083 := (m.upC 40 0 [44, 56, 8] (by decide))
  have Z2086 := (m.lowC 40 0 [41, 42, 44, 32, 8] (by decide))
  have Z2117 := (m.sepC 41 (by decide))
  have Z2154 := (m.upC 41 1 [43, 45, 33] (by decide))
  have Z2158 := (m.upC 41 1 [43, 33, 9] (by decide))
  have Z2161 := (m.upC 41 1 [45, 33, 9] (by decide))
  have Z2164 := (m.lowC 41 1 [40, 43, 45, 33, 57] (by decide))
  have Z2165 := (m.lowC 41 1 [40, 43, 45, 33, 9] (by decide))
  have Z2166 := (m.lowC 41 1 [40, 43, 45, 57, 9] (by decide))
  have Z2167 := (m.lowC 41 1 [40, 43, 33, 57, 9] (by decide))
  have Z2168 := (m.lowC 41 1 [40, 45, 33, 57, 9] (by decide))
  have Z2169 := (m.lowC 41 1 [43, 45, 33, 57, 9] (by decide))
  have Z2170 := (m.sepC 42 (by decide))
  have Z2181 := (m.upC 42 0 [40, 46, 34] (by decide))
  have Z2188 := (m.upC 42 0 [46, 34, 10] (by decide))
  have Z2194 := (m.lowC 42 0 [43, 40, 34, 58, 10] (by decide))
  have Z2217 := (m.lowC 42 1 [43, 40, 46, 34, 58] (by decide))
  have Z2219 := (m.lowC 42 1 [43, 40, 46, 58, 10] (by decide))
  have Z2220 := (m.lowC 42 1 [43, 40, 34, 58, 10] (by decide))
  have Z2221 := (m.lowC 42 1 [43, 46, 34, 58, 10] (by decide))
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
  have Z2259 := (m.upC 43 1 [42, 59, 11] (by decide))
  have Z2260 := (m.upC 43 1 [41, 47, 35] (by decide))
  have Z2261 := (m.upC 43 1 [41, 47, 59] (by decide))
  have Z2262 := (m.upC 43 1 [41, 47, 11] (by decide))
  have Z2263 := (m.upC 43 1 [41, 35, 59] (by decide))
  have Z2264 := (m.upC 43 1 [41, 35, 11] (by decide))
  have Z2265 := (m.upC 43 1 [41, 59, 11] (by decide))
  have Z2266 := (m.upC 43 1 [47, 35, 59] (by decide))
  have Z2268 := (m.upC 43 1 [47, 59, 11] (by decide))
  have Z2269 := (m.upC 43 1 [35, 59, 11] (by decide))
  have Z2276 := (m.sepC 44 (by decide))
  have Z2277 := (m.upC 44 0 [45, 46, 40] (by decide))
  have Z2280 := (m.upC 44 0 [45, 46, 12] (by decide))
  have Z2283 := (m.upC 44 0 [45, 40, 12] (by decide))
  have Z2289 := (m.upC 44 0 [46, 40, 12] (by decide))
  have Z2301 := (m.lowC 44 0 [45, 40, 36, 60, 12] (by decide))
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
  have Z2356 := (m.upC 45 1 [44, 47, 41] (by decide))
  have Z2358 := (m.upC 45 1 [44, 47, 61] (by decide))
  have Z2361 := (m.upC 45 1 [44, 41, 61] (by decide))
  have Z2362 := (m.upC 45 1 [44, 41, 13] (by decide))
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
  have Z2392 := (m.upC 46 0 [47, 62, 14] (by decide))
  have Z2394 := (m.upC 46 0 [44, 42, 62] (by decide))
  have Z2398 := (m.upC 46 0 [44, 62, 14] (by decide))
  have Z2401 := (m.upC 46 0 [42, 62, 14] (by decide))
  have Z2404 := (m.lowC 46 0 [47, 44, 42, 38, 14] (by decide))
  have Z2435 := (m.sepC 47 (by decide))
  have Z2436 := (m.upC 47 0 [46, 45, 43] (by decide))
  have Z2437 := (m.upC 47 0 [46, 45, 39] (by decide))
  have Z2439 := (m.upC 47 0 [46, 45, 15] (by decide))
  have Z2442 := (m.upC 47 0 [46, 43, 15] (by decide))
  have Z2444 := (m.upC 47 0 [46, 39, 15] (by decide))
  have Z2448 := (m.upC 47 0 [45, 43, 15] (by decide))
  have Z2450 := (m.upC 47 0 [45, 39, 15] (by decide))
  have Z2461 := (m.lowC 47 0 [45, 43, 39, 63, 15] (by decide))
  have Z2475 := (m.upC 47 1 [45, 39, 63] (by decide))
  have Z2477 := (m.upC 47 1 [45, 63, 15] (by decide))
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
  have Z2505 := (m.upC 48 0 [52, 56, 32] (by decide))
  have Z2541 := (m.sepC 49 (by decide))
  have Z2560 := (m.upC 49 0 [53, 33, 17] (by decide))
  have Z2562 := (m.lowC 49 0 [48, 51, 53, 57, 33] (by decide))
  have Z2563 := (m.lowC 49 0 [48, 51, 53, 57, 17] (by decide))
  have Z2564 := (m.lowC 49 0 [48, 51, 53, 33, 17] (by decide))
  have Z2565 := (m.lowC 49 0 [48, 51, 57, 33, 17] (by decide))
  have Z2567 := (m.lowC 49 0 [51, 53, 57, 33, 17] (by decide))
  have Z2579 := (m.upC 49 1 [51, 53, 33] (by decide))
  have Z2588 := (m.lowC 49 1 [48, 51, 53, 57, 33] (by decide))
  have Z2589 := (m.lowC 49 1 [48, 51, 53, 57, 17] (by decide))
  have Z2591 := (m.lowC 49 1 [48, 51, 57, 33, 17] (by decide))
  have Z2592 := (m.lowC 49 1 [48, 53, 57, 33, 17] (by decide))
  have Z2593 := (m.lowC 49 1 [51, 53, 57, 33, 17] (by decide))
  have Z2594 := (m.sepC 50 (by decide))
  have Z2607 := (m.upC 50 0 [48, 54, 18] (by decide))
  have Z2618 := (m.lowC 50 0 [51, 48, 58, 34, 18] (by decide))
  have Z2630 := (m.upC 50 1 [51, 34, 18] (by decide))
  have Z2641 := (m.lowC 50 1 [51, 48, 54, 58, 34] (by decide))
  have Z2642 := (m.lowC 50 1 [51, 48, 54, 58, 18] (by decide))
  have Z2643 := (m.lowC 50 1 [51, 48, 54, 34, 18] (by decide))
  have Z2644 := (m.lowC 50 1 [51, 48, 58, 34, 18] (by decide))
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
  have Z2699 := (m.lowC 51 1 [49, 55, 59, 35, 19] (by decide))
  have Z2700 := (m.sepC 52 (by decide))
  have Z2704 := (m.upC 52 0 [53, 54, 20] (by decide))
  have Z2707 := (m.upC 52 0 [53, 48, 20] (by decide))
  have Z2713 := (m.upC 52 0 [54, 48, 20] (by decide))
  have Z2749 := (m.lowC 52 1 [53, 54, 48, 36, 20] (by decide))
  have Z2753 := (m.sepC 53 (by decide))
  have Z2754 := (m.upC 53 0 [52, 55, 49] (by decide))
  have Z2755 := (m.upC 53 0 [52, 55, 61] (by decide))
  have Z2758 := (m.upC 53 0 [52, 49, 61] (by decide))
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
  have Z2782 := (m.upC 53 1 [52, 55, 37] (by decide))
  have Z2783 := (m.upC 53 1 [52, 55, 21] (by decide))
  have Z2784 := (m.upC 53 1 [52, 49, 61] (by decide))
  have Z2785 := (m.upC 53 1 [52, 49, 37] (by decide))
  have Z2786 := (m.upC 53 1 [52, 49, 21] (by decide))
  have Z2790 := (m.upC 53 1 [55, 49, 61] (by decide))
  have Z2791 := (m.upC 53 1 [55, 49, 37] (by decide))
  have Z2792 := (m.upC 53 1 [55, 49, 21] (by decide))
  have Z2793 := (m.upC 53 1 [55, 61, 37] (by decide))
  have Z2794 := (m.upC 53 1 [55, 61, 21] (by decide))
  have Z2796 := (m.upC 53 1 [49, 61, 37] (by decide))
  have Z2797 := (m.upC 53 1 [49, 61, 21] (by decide))
  have Z2800 := (m.lowC 53 1 [52, 55, 49, 61, 37] (by decide))
  have Z2801 := (m.lowC 53 1 [52, 55, 49, 61, 21] (by decide))
  have Z2804 := (m.lowC 53 1 [52, 49, 61, 37, 21] (by decide))
  have Z2806 := (m.sepC 54 (by decide))
  have Z2808 := (m.upC 54 0 [55, 52, 62] (by decide))
  have Z2810 := (m.upC 54 0 [55, 52, 22] (by decide))
  have Z2811 := (m.upC 54 0 [55, 50, 62] (by decide))
  have Z2815 := (m.upC 54 0 [55, 62, 22] (by decide))
  have Z2817 := (m.upC 54 0 [52, 50, 62] (by decide))
  have Z2819 := (m.upC 54 0 [52, 50, 22] (by decide))
  have Z2821 := (m.upC 54 0 [52, 62, 22] (by decide))
  have Z2824 := (m.upC 54 0 [50, 62, 22] (by decide))
  have Z2829 := (m.lowC 54 0 [55, 52, 50, 38, 22] (by decide))
  have Z2859 := (m.sepC 55 (by decide))
  have Z2863 := (m.upC 55 0 [54, 53, 23] (by decide))
  have Z2885 := (m.lowC 55 0 [53, 51, 63, 39, 23] (by decide))
  have Z2896 := (m.upC 55 1 [53, 51, 63] (by decide))
  have Z2897 := (m.upC 55 1 [53, 51, 39] (by decide))
  have Z2899 := (m.upC 55 1 [53, 63, 39] (by decide))
  have Z2902 := (m.upC 55 1 [51, 63, 39] (by decide))
  have Z2903 := (m.upC 55 1 [51, 63, 23] (by decide))
  have Z2904 := (m.upC 55 1 [51, 39, 23] (by decide))
  have Z2908 := (m.lowC 55 1 [54, 53, 51, 39, 23] (by decide))
  have Z2909 := (m.lowC 55 1 [54, 53, 63, 39, 23] (by decide))
  have Z2910 := (m.lowC 55 1 [54, 51, 63, 39, 23] (by decide))
  have Z2912 := (m.pinC 56 0 (by decide))
  have Z2913 := (m.pinC 56 1 (by decide))
  have Z2916 := (m.upC 56 0 [57, 48] (by decide))
  have Z2917 := (m.upC 56 0 [57, 40] (by decide))
  have Z2918 := (m.upC 56 0 [57, 24] (by decide))
  have Z2926 := (m.upC 56 0 [48, 40] (by decide))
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
  have Z3073 := (m.lowC 59 0 [58, 57, 63, 51, 43] (by decide))
  have Z3074 := (m.lowC 59 0 [58, 57, 63, 51, 27] (by decide))
  have Z3075 := (m.lowC 59 0 [58, 57, 63, 43, 27] (by decide))
  have Z3076 := (m.lowC 59 0 [58, 57, 51, 43, 27] (by decide))
  have Z3077 := (m.lowC 59 0 [58, 63, 51, 43, 27] (by decide))
  have Z3095 := (m.upC 59 1 [63, 51, 43] (by decide))
  have Z3096 := (m.upC 59 1 [63, 51, 27] (by decide))
  have Z3097 := (m.upC 59 1 [63, 43, 27] (by decide))
  have Z3098 := (m.upC 59 1 [51, 43, 27] (by decide))
  have Z3099 := (m.lowC 59 1 [58, 57, 63, 51, 43] (by decide))
  have Z3100 := (m.lowC 59 1 [58, 57, 63, 51, 27] (by decide))
  have Z3101 := (m.lowC 59 1 [58, 57, 63, 43, 27] (by decide))
  have Z3102 := (m.lowC 59 1 [58, 57, 51, 43, 27] (by decide))
  have Z3136 := (m.upC 60 1 [61, 56, 52] (by decide))
  have Z3137 := (m.upC 60 1 [61, 56, 44] (by decide))
  have Z3138 := (m.upC 60 1 [61, 56, 28] (by decide))
  have Z3148 := (m.upC 60 1 [56, 52, 44] (by decide))
  have Z3149 := (m.upC 60 1 [56, 52, 28] (by decide))
  have Z3150 := (m.upC 60 1 [56, 44, 28] (by decide))
  have Z3155 := (m.lowC 60 1 [61, 62, 52, 44, 28] (by decide))
  have Z3158 := (m.sepC 61 (by decide))
  have Z3176 := (m.upC 61 0 [57, 53, 29] (by decide))
  have Z3178 := (m.upC 61 0 [53, 45, 29] (by decide))
  have Z3179 := (m.lowC 61 0 [60, 63, 57, 53, 45] (by decide))
  have Z3180 := (m.lowC 61 0 [60, 63, 57, 53, 29] (by decide))
  have Z3181 := (m.lowC 61 0 [60, 63, 57, 45, 29] (by decide))
  have Z3182 := (m.lowC 61 0 [60, 63, 53, 45, 29] (by decide))
  have Z3187 := (m.upC 61 1 [60, 63, 45] (by decide))
  have Z3210 := (m.lowC 61 1 [63, 57, 53, 45, 29] (by decide))
  have Z3211 := (m.sepC 62 (by decide))
  have Z3233 := (m.lowC 62 0 [63, 60, 58, 54, 30] (by decide))
  have Z3234 := (m.lowC 62 0 [63, 60, 58, 46, 30] (by decide))
  have Z3301 := (m.upC 63 1 [61, 59, 55] (by decide))
  have Z3302 := (m.upC 63 1 [61, 59, 47] (by decide))
  have Z3304 := (m.upC 63 1 [61, 55, 47] (by decide))
  have Z3307 := (m.upC 63 1 [59, 55, 47] (by decide))
  have Z3311 := (m.lowC 63 1 [62, 61, 59, 55, 47] (by decide))
  have Z3312 := (m.lowC 63 1 [62, 61, 59, 55, 31] (by decide))
  have Z3313 := (m.lowC 63 1 [62, 61, 59, 47, 31] (by decide))
  have Z3314 := (m.lowC 63 1 [62, 61, 55, 47, 31] (by decide))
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
  have Z3425 := (m.bitC 10 2 (by decide))
  have Z3432 := (m.bitC 11 0 (by decide))
  have Z3433 := (m.bitC 11 1 (by decide))
  have Z3434 := (m.bitC 11 2 (by decide))
  have Z3436 := (m.bitC 11 3 (by decide))
  have Z3437 := (m.bitC 11 4 (by decide))
  have Z3441 := (m.bitC 12 0 (by decide))
  have Z3443 := (m.bitC 12 1 (by decide))
  have Z3445 := (m.bitC 12 2 (by decide))
  have Z3446 := (m.bitC 12 3 (by decide))
  have Z3456 := (m.bitC 13 4 (by decide))
  have Z3469 := (m.bitC 15 0 (by decide))
  have Z3470 := (m.bitC 15 1 (by decide))
  have Z3472 := (m.bitC 15 3 (by decide))
  have Z3483 := (m.bitC 16 3 (by decide))
  have Z3508 := (m.bitC 19 0 (by decide))
  have Z3509 := (m.bitC 19 1 (by decide))
  have Z3510 := (m.bitC 19 2 (by decide))
  have Z3512 := (m.bitC 19 3 (by decide))
  have Z3514 := (m.bitC 19 4 (by decide))
  have Z3515 := (m.bitC 19 5 (by decide))
  have Z3519 := (m.bitC 20 1 (by decide))
  have Z3522 := (m.bitC 20 3 (by decide))
  have Z3524 := (m.bitC 20 4 (by decide))
  have Z3563 := (m.bitC 25 0 (by decide))
  have Z3564 := (m.bitC 25 1 (by decide))
  have Z3566 := (m.bitC 25 2 (by decide))
  have Z3568 := (m.bitC 25 3 (by decide))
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
  have Z3613 := (m.conC 5 (by decide))
  have Z3614 := (m.bitC 31 0 (by decide))
  have Z3615 := (m.bitC 31 1 (by decide))
  have Z3616 := (m.bitC 31 2 (by decide))
  have Z3617 := (m.bitC 31 3 (by decide))
  have Z3618 := (m.bitC 31 4 (by decide))
  have Z3619 := (m.bitC 31 5 (by decide))
  have Z3620 := (m.conC 11 (by decide))
  have Z3621 := (m.bitC 32 0 (by decide))
  have Z3633 := (m.bitC 33 1 (by decide))
  have Z3641 := (m.bitC 33 5 (by decide))
  have Z3645 := (m.bitC 34 2 (by decide))
  have Z3651 := (m.bitC 34 5 (by decide))
  have Z3653 := (m.bitC 35 1 (by decide))
  have Z3654 := (m.bitC 35 2 (by decide))
  have Z3656 := (m.bitC 35 3 (by decide))
  have Z3658 := (m.bitC 35 4 (by decide))
  have Z3663 := (m.bitC 36 1 (by decide))
  have Z3690 := (m.bitC 39 1 (by decide))
  have Z3696 := (m.bitC 39 5 (by decide))
  have Z3701 := (m.bitC 40 2 (by decide))
  have Z3716 := (m.bitC 42 0 (by decide))
  have Z3721 := (m.bitC 42 3 (by decide))
  have Z3722 := (m.bitC 42 4 (by decide))
  have Z3724 := (m.bitC 42 5 (by decide))
  have Z3735 := (m.bitC 44 1 (by decide))
  have Z3746 := (m.bitC 45 3 (by decide))
  have Z3749 := (m.bitC 45 5 (by decide))
  have Z3750 := (m.bitC 46 0 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3757 := (m.bitC 46 5 (by decide))
  have Z3760 := (m.bitC 47 2 (by decide))
  have Z3761 := (m.bitC 47 3 (by decide))
  have Z3762 := (m.bitC 47 4 (by decide))
  have Z3763 := (m.conC 10 (by decide))
  have Z3764 := (m.bitC 47 5 (by decide))
  have Z3776 := (m.bitC 49 1 (by decide))
  have Z3778 := (m.bitC 49 2 (by decide))
  have Z3780 := (m.bitC 49 3 (by decide))
  have Z3784 := (m.bitC 50 0 (by decide))
  have Z3786 := (m.bitC 50 1 (by decide))
  have Z3787 := (m.bitC 50 2 (by decide))
  have Z3789 := (m.bitC 50 3 (by decide))
  have Z3791 := (m.bitC 50 4 (by decide))
  have Z3792 := (m.bitC 50 5 (by decide))
  have Z3811 := (m.bitC 53 1 (by decide))
  have Z3816 := (m.bitC 53 4 (by decide))
  have Z3817 := (m.bitC 53 5 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3824 := (m.bitC 54 4 (by decide))
  have Z3827 := (m.bitC 55 1 (by decide))
  have Z3828 := (m.bitC 55 2 (by decide))
  have Z3829 := (m.bitC 55 3 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3831 := (m.bitC 55 4 (by decide))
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
  have Z3881 := (m.conC 6 (by decide))
  have Z3893 := (m.unitC 4 0 (by decide))
  have Z3894 := (m.unitC 4 1 (by decide))
  have Z3896 := (m.pairC 1 0 2 1 (by decide))
  have Z3897 := (m.pairC 1 1 2 0 (by decide))
  have Z3900 := (m.pairC 1 0 7 1 (by decide))
  have Z3901 := (m.pairC 1 1 7 0 (by decide))
  have Z3903 := (m.pairC 1 0 11 0 (by decide))
  have Z3904 := (m.pairC 1 1 11 0 (by decide))
  have Z3907 := (m.pairC 1 0 25 0 (by decide))
  have Z3908 := (m.pairC 1 1 25 0 (by decide))
  have Z3911 := (m.pairC 1 0 28 0 (by decide))
  have Z3912 := (m.pairC 1 1 28 0 (by decide))
  have Z3915 := (m.pairC 1 0 35 0 (by decide))
  have Z3916 := (m.pairC 1 1 35 0 (by decide))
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
  have Z3940 := (m.pairC 2 0 7 1 (by decide))
  have Z3941 := (m.pairC 2 1 7 0 (by decide))
  have Z3942 := (m.pairC 2 1 7 1 (by decide))
  have Z3943 := (m.pairC 2 0 11 0 (by decide))
  have Z3944 := (m.pairC 2 1 11 0 (by decide))
  have Z3947 := (m.pairC 2 0 25 0 (by decide))
  have Z3948 := (m.pairC 2 1 25 0 (by decide))
  have Z3951 := (m.pairC 2 0 28 0 (by decide))
  have Z3952 := (m.pairC 2 1 28 0 (by decide))
  have Z3955 := (m.pairC 2 0 35 0 (by decide))
  have Z3956 := (m.pairC 2 1 35 0 (by decide))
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
  have Z3979 := (m.pairC 7 0 11 0 (by decide))
  have Z3980 := (m.pairC 7 1 11 0 (by decide))
  have Z3983 := (m.pairC 7 0 25 0 (by decide))
  have Z3984 := (m.pairC 7 1 25 0 (by decide))
  have Z3987 := (m.pairC 7 0 28 0 (by decide))
  have Z3988 := (m.pairC 7 1 28 0 (by decide))
  have Z3991 := (m.pairC 7 0 35 0 (by decide))
  have Z3992 := (m.pairC 7 1 35 0 (by decide))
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
  have Z4016 := (m.pairC 11 0 25 0 (by decide))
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
  have Z4078 := (m.pairC 28 0 35 0 (by decide))
  have Z4080 := (m.pairC 28 0 42 0 (by decide))
  have Z4081 := (m.pairC 28 0 44 0 (by decide))
  have Z4082 := (m.pairC 28 0 47 0 (by decide))
  have Z4083 := (m.pairC 28 0 49 0 (by decide))
  have Z4084 := (m.pairC 28 0 50 0 (by decide))
  have Z4085 := (m.pairC 28 0 52 0 (by decide))
  have Z4086 := (m.pairC 28 0 55 0 (by decide))
  have Z4087 := (m.pairC 28 0 59 0 (by decide))
  have Z4088 := (m.pairC 28 0 61 0 (by decide))
  have Z4103 := (m.pairC 35 0 42 0 (by decide))
  have Z4104 := (m.pairC 35 0 44 0 (by decide))
  have Z4105 := (m.pairC 35 0 47 0 (by decide))
  have Z4106 := (m.pairC 35 0 49 0 (by decide))
  have Z4107 := (m.pairC 35 0 50 0 (by decide))
  have Z4108 := (m.pairC 35 0 52 0 (by decide))
  have Z4109 := (m.pairC 35 0 55 0 (by decide))
  have Z4110 := (m.pairC 35 0 59 0 (by decide))
  have Z4111 := (m.pairC 35 0 61 0 (by decide))
  have Z4123 := (m.pairC 42 0 44 0 (by decide))
  have Z4124 := (m.pairC 42 0 47 0 (by decide))
  have Z4125 := (m.pairC 42 0 49 0 (by decide))
  have Z4126 := (m.pairC 42 0 50 0 (by decide))
  have Z4127 := (m.pairC 42 0 52 0 (by decide))
  have Z4128 := (m.pairC 42 0 55 0 (by decide))
  have Z4129 := (m.pairC 42 0 59 0 (by decide))
  have Z4130 := (m.pairC 42 0 61 0 (by decide))
  have Z4132 := (m.pairC 44 0 47 0 (by decide))
  have Z4133 := (m.pairC 44 0 49 0 (by decide))
  have Z4134 := (m.pairC 44 0 50 0 (by decide))
  have Z4135 := (m.pairC 44 0 52 0 (by decide))
  have Z4136 := (m.pairC 44 0 55 0 (by decide))
  have Z4137 := (m.pairC 44 0 59 0 (by decide))
  have Z4138 := (m.pairC 44 0 61 0 (by decide))
  have Z4140 := (m.pairC 47 0 49 0 (by decide))
  have Z4141 := (m.pairC 47 0 50 0 (by decide))
  have Z4142 := (m.pairC 47 0 52 0 (by decide))
  have Z4143 := (m.pairC 47 0 55 0 (by decide))
  have Z4144 := (m.pairC 47 0 59 0 (by decide))
  have Z4145 := (m.pairC 47 0 61 0 (by decide))
  have Z4147 := (m.pairC 49 0 50 0 (by decide))
  have Z4148 := (m.pairC 49 0 52 0 (by decide))
  have Z4149 := (m.pairC 49 0 55 0 (by decide))
  have Z4150 := (m.pairC 49 0 59 0 (by decide))
  have Z4151 := (m.pairC 49 0 61 0 (by decide))
  have Z4153 := (m.pairC 50 0 52 0 (by decide))
  have Z4154 := (m.pairC 50 0 55 0 (by decide))
  have Z4155 := (m.pairC 50 0 59 0 (by decide))
  have Z4156 := (m.pairC 50 0 61 0 (by decide))
  have Z4158 := (m.pairC 52 0 55 0 (by decide))
  have Z4159 := (m.pairC 52 0 59 0 (by decide))
  have Z4160 := (m.pairC 52 0 61 0 (by decide))
  have Z4162 := (m.pairC 55 0 59 0 (by decide))
  have Z4163 := (m.pairC 55 0 61 0 (by decide))
  have Z4165 := (m.pairC 59 0 61 0 (by decide))
  intro h20 h27 h32 h52 h59 h61 h63 h64 h82 h84 h89 h91 h94 h96 h106 h122 h125 h191
  have u20 := posOk (f:=f) (i:=20) ((cell (p:=z) (x:=19) (s:=0) (by decide) (by decide)).mpr h20)
  have u27 := posOk (f:=f) (i:=27) ((cell (p:=z) (x:=26) (s:=0) (by decide) (by decide)).mpr h27)
  have u32 := posOk (f:=f) (i:=32) ((cell (p:=z) (x:=31) (s:=0) (by decide) (by decide)).mpr h32)
  have u52 := negOk (f:=f) (i:=52) (fun eq => h52 ((cell (p:=z) (x:=51) (s:=0) (by decide) (by decide)).mp eq))
  have u59 := negOk (f:=f) (i:=59) (fun eq => h59 ((cell (p:=z) (x:=58) (s:=0) (by decide) (by decide)).mp eq))
  have u61 := negOk (f:=f) (i:=61) (fun eq => h61 ((cell (p:=z) (x:=60) (s:=0) (by decide) (by decide)).mp eq))
  have u63 := posOk (f:=f) (i:=63) ((cell (p:=z) (x:=62) (s:=0) (by decide) (by decide)).mpr h63)
  have u64 := negOk (f:=f) (i:=64) (fun eq => h64 ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mp eq))
  have u82 := negOk (f:=f) (i:=82) (fun eq => h82 ((cell (p:=z) (x:=17) (s:=1) (by decide) (by decide)).mp eq))
  have u84 := negOk (f:=f) (i:=84) (fun eq => h84 ((cell (p:=z) (x:=19) (s:=1) (by decide) (by decide)).mp eq))
  have u89 := negOk (f:=f) (i:=89) (fun eq => h89 ((cell (p:=z) (x:=24) (s:=1) (by decide) (by decide)).mp eq))
  have u91 := negOk (f:=f) (i:=91) (fun eq => h91 ((cell (p:=z) (x:=26) (s:=1) (by decide) (by decide)).mp eq))
  have u94 := negOk (f:=f) (i:=94) (fun eq => h94 ((cell (p:=z) (x:=29) (s:=1) (by decide) (by decide)).mp eq))
  have u96 := negOk (f:=f) (i:=96) (fun eq => h96 ((cell (p:=z) (x:=31) (s:=1) (by decide) (by decide)).mp eq))
  have u106 := posOk (f:=f) (i:=106) ((cell (p:=z) (x:=41) (s:=1) (by decide) (by decide)).mpr h106)
  have u122 := negOk (f:=f) (i:=122) (fun eq => h122 ((cell (p:=z) (x:=57) (s:=1) (by decide) (by decide)).mp eq))
  have u125 := posOk (f:=f) (i:=125) ((cell (p:=z) (x:=60) (s:=1) (by decide) (by decide)).mpr h125)
  have u191 := negOk (f:=f) (i:=191) (fun eq => h191 ((endpointIff z 62 (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u6 := Z247
  have u70 := Z248
  have u7 := Z281
  have u71 := Z282
  have u28 := (R u32 (R u27 (R u20 Z1380 20) 27) 32)
  have u31 := (R u63 (R u32 (R u27 Z1541 27) 32) 63)
  have u42 := (R u106 Z2117 106)
  have u57 := Z2912
  have u121 := Z2913
  have u123 := (R u125 (R u121 Z2935 121) 125)
  have u113 := (R u125 (R u121 Z2939 121) 125)
  have u105 := (R u125 (R u121 Z2940 121) 125)
  have u127 := (R u63 Z3211 63)
  have u55 := (R (R (R u63 (R (R (R Z3233 u31 31) u59 59) u61 61) 63) u64 64) u191 191)
  have u47 := (R (R (R u63 (R (R (R Z3234 u31 31) u59 59) u61 61) 63) u64 64) u191 191)
  have u5 := Z3893
  have u69 := Z3894
  have u39 := (R u55 (R u47 (R u7 Z1978 7) 47) 55)
  have u111 := (R u47 Z2382 47)
  have u119 := (R u55 Z2806 55)
  have good : Claims4 f s2398605 := ⟨⟨⟨⟨⟨(R u1 Z9 1),(R (R Z1454 u31 31) u61 61),Z2754,Z3908⟩,⟨(R u7 (R u6 Z316 6) 7),Z1828,Z3052,Z3999⟩,⟨(R Z627 u69 69),Z2228,Z3412,Z4132⟩,⟨Z1022,(R u47 Z2437 47),Z3716,Z1022⟩⟩,⟨⟨(R u6 (R u1 Z41 1) 6),Z1499,Z2783,Z3930⟩,⟨(R u65 Z405 65),(R u6 Z1921 6),(R u125 (R u121 Z3138 121) 125),Z4020⟩,⟨(R u70 Z674 70),Z2256,Z3470,Z4150⟩,⟨(R (R Z1105 u82 82) u94 94),(R u57 Z2493 57),Z3778,(R (R Z1105 u82 82) u94 94)⟩⟩,⟨⟨(R Z188 u84 84),Z1696,(R u63 (R u55 Z2811 55) 63),Z3955⟩,⟨(R u27 Z480 27),Z2028,Z3304,Z4057⟩,⟨Z761,(R u47 Z2289 47),Z3570,Z761⟩,⟨(R u57 (R u27 Z1220 27) 57),(R (R (R Z2589 u82 82) u113 113) u122 122),Z3830,(R u57 (R u27 Z1220 27) 57)⟩⟩,⟨⟨(R u7 Z286 7),Z1774,(R Z2908 u119 119),Z3973⟩,⟨Z554,(R (R u106 (R Z2164 u105 105) 106) u122 122),Z3337,Z4104⟩,⟨Z863,(R u106 Z2366 106),Z3618,Z863⟩,⟨(R (R (R Z1318 u89 89) u94 94) u122 122),Z2678,Z3868,(R (R (R Z1318 u89 89) u94 94) u122 122)⟩⟩⟩,⟨⟨⟨(R u65 Z22 65),(R u32 Z1484 32),Z2762,Z3916⟩,⟨(R u71 (R u70 Z342 70) 71),Z1848,(R (R (R Z3076 u28 28) u52 52) u59 59),Z4003⟩,⟨(R u6 Z642 6),Z2232,Z3425,Z4136⟩,⟨(R Z1053 u69 69),Z2448,Z3735,(R Z1053 u69 69)⟩⟩,⟨⟨(R u70 (R u65 Z68 65) 70),(R (R u32 (R (R Z1609 u28 28) u31 31) 32) u64 64),Z2790,Z3934⟩,⟨Z433,(R u70 Z1938 70),(R (R u125 Z3155 125) u127 127),Z4025⟩,⟨(R u47 (R u7 Z701 7) 47),(R u106 Z2261 106),Z3509,Z4155⟩,⟨(R u55 (R u7 Z1129 7) 55),(R u57 Z2502 57),Z3787,(R u55 (R u7 Z1129 7) 55)⟩⟩,⟨⟨(R u6 Z257 6),(R u106 Z1721 106),(R u63 (R u55 Z2821 55) 63),Z3961⟩,⟨Z496,Z2054,(R (R Z3313 u96 96) u127 127),Z4061⟩,⟨(R u1 Z795 1),Z2331,Z3577,(R u1 Z795 1)⟩,⟨(R u57 (R u27 Z1229 27) 57),Z2594,Z3835,(R u57 (R u27 Z1229 27) 57)⟩⟩,⟨⟨(R (R u7 (R Z298 u5 5) 7) u39 39),Z1789,(R u57 Z2917 57),Z3979⟩,⟨Z567,(R (R u106 (R Z2168 u105 105) 106) u122 122),Z3372,Z4108⟩,⟨(R u27 (R u20 Z907 20) 27),(R u106 Z2374 106),Z3633,(R u27 (R u20 Z907 20) 27)⟩,⟨(R (R (R (R u27 Z1345 27) u28 28) u31 31) u59 59),Z2685,Z3876,(R (R (R (R u27 Z1345 27) u28 28) u31 31) u59 59)⟩⟩⟩,⟨⟨⟨(R u65 Z27 65),Z1488,Z2767,Z3922⟩,⟨(R u1 Z370 1),Z1857,Z3097,Z4007⟩,⟨(R u6 Z650 6),Z2242,Z3436,Z4141⟩,⟨(R u6 Z1063 6),Z2477,Z3756,(R u6 Z1063 6)⟩⟩,⟨⟨(R u7 (R u1 Z100 1) 7),(R u1 Z1644 1),Z2794,Z3941⟩,⟨(R u106 Z454 106),(R u70 Z1949 70),(R (R Z3179 u61 61) u64 64),Z4029⟩,⟨(R u71 Z723 71),(R u106 Z2265 106),Z3515,Z4160⟩,⟨(R u32 (R u20 Z1168 20) 32),Z2560,Z3811,(R u32 (R u20 Z1168 20) 32)⟩⟩,⟨⟨(R u70 Z271 70),(R u106 Z1733 106),(R u55 Z2863 55),Z3965⟩,⟨(R Z521 u91 91),(R u57 Z2078 57),Z3319,Z4082⟩,⟨Z814,Z2339,Z3591,Z814⟩,⟨Z1269,(R (R (R Z2641 u113 113) u119 119) u123 123),Z3858,Z1269⟩⟩,⟨⟨(R u71 Z308 71),Z1803,(R u57 Z2928 57),Z3987⟩,⟨Z579,(R u47 Z2188 47),Z3378,Z4123⟩,⟨(R (R Z945 u84 84) u91 91),(R u63 (R u47 Z2388 47) 63),Z3653,(R (R Z945 u84 84) u91 91)⟩,⟨Z1417,(R Z2696 u84 84),Z3881,Z1417⟩⟩⟩,⟨⟨⟨(R (R u65 Z34 65) u69 69),(R u32 Z1493 32),Z2776,Z3926⟩,⟨(R u1 Z382 1),Z1905,(R (R Z3101 u122 122) u123 123),Z4011⟩,⟨(R u70 Z661 70),(R u106 Z2252 106),Z3445,Z4145⟩,⟨(R u6 Z1073 6),(R Z2485 u111 111),Z3762,(R u6 Z1073 6)⟩⟩,⟨⟨(R u71 (R u65 Z126 65) 71),(R u65 Z1673 65),Z2801,Z3947⟩,⟨(R u106 Z466 106),(R u71 Z1997 71),(R u125 Z3187 125),Z4053⟩,⟨(R u32 Z751 32),Z2276,Z3563,(R u32 Z751 32)⟩,⟨(R u32 Z1178 32),(R Z2565 u52 52),Z3824,(R u32 Z1178 32)⟩⟩,⟨⟨(R u70 Z278 70),Z1748,Z2899,Z3969⟩,⟨(R Z550 u28 28),(R Z2086 u42 42),Z3328,Z4086⟩,⟨Z854,(R u106 Z2356 106),Z3614,Z854⟩,⟨(R Z1293 u28 28),(R (R (R Z2646 u113 113) u119 119) u123 123),Z3862,(R Z1293 u28 28)⟩⟩,⟨⟨(R u71 Z312 71),(R Z1822 u52 52),(R u57 Z2950 57),Z3995⟩,⟨Z599,(R (R Z2220 u105 105) u123 123),Z3385,Z4127⟩,⟨(R (R (R u20 Z975 20) u28 28) u52 52),(R u63 (R u47 Z2401 47) 63),Z3663,(R (R (R u20 Z975 20) u28 28) u52 52)⟩,⟨Z1428,Z2707,Z3901,Z1428⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z11 1),(R (R Z1475 u89 89) u94 94),Z2755,Z3911⟩,⟨(R u7 (R u6 Z317 6) 7),Z1837,(R (R (R Z3073 u52 52) u59 59) u64 64),Z4000⟩,⟨(R Z628 u69 69),Z2229,Z3413,Z4133⟩,⟨(R Z1027 u5 5),(R u47 Z2439 47),Z3721,(R Z1027 u5 5)⟩⟩,⟨⟨(R u6 (R u1 Z42 1) 6),Z1500,Z2784,Z3931⟩,⟨Z421,(R u6 Z1923 6),(R u125 (R u121 Z3148 121) 125),Z4022⟩,⟨(R u70 Z677 70),Z2257,Z3472,Z4151⟩,⟨Z1110,(R u57 Z2496 57),Z3780,Z1110⟩⟩,⟨⟨(R Z190 u84 84),Z1699,(R u63 (R u55 Z2815 55) 63),Z3956⟩,⟨(R u27 Z484 27),(R Z2033 u39 39),Z3307,Z4058⟩,⟨Z772,(R Z2301 u61 61),Z3572,Z772⟩,⟨(R u57 Z1223 57),(R (R (R Z2591 u82 82) u113 113) u122 122),Z3831,(R u57 Z1223 57)⟩⟩,⟨⟨(R u7 Z292 7),Z1778,(R Z2909 u119 119),Z3974⟩,⟨Z556,(R u106 (R Z2165 u105 105) 106),Z3339,Z4105⟩,⟨Z898,(R u106 Z2367 106),Z3619,Z898⟩,⟨(R (R (R Z1319 u82 82) u89 89) u122 122),Z2679,Z3873,(R (R (R Z1319 u82 82) u89 89) u122 122)⟩⟩⟩,⟨⟨⟨(R u65 Z23 65),(R u32 Z1485 32),Z2764,Z3919⟩,⟨(R u71 (R u70 Z343 70) 71),Z1849,(R (R (R (R Z3077 u28 28) u52 52) u59 59) u64 64),Z4004⟩,⟨(R u6 Z644 6),Z2233,Z3432,Z4137⟩,⟨(R Z1056 u69 69),Z2450,Z3746,(R Z1056 u69 69)⟩⟩,⟨⟨Z88,(R (R u32 (R (R Z1610 u28 28) u31 31) 32) u64 64),Z2791,Z3935⟩,⟨(R Z443 u42 42),(R u70 Z1944 70),Z3158,Z4026⟩,⟨(R u47 (R u7 Z704 7) 47),(R u106 Z2262 106),Z3510,Z4156⟩,⟨(R u71 Z1142 71),(R u57 Z2503 57),Z3789,(R u71 Z1142 71)⟩⟩,⟨⟨(R u6 Z261 6),(R u106 Z1724 106),(R u63 (R u55 Z2824 55) 63),Z3962⟩,⟨Z504,Z2060,(R (R Z3314 u96 96) u127 127),Z4078⟩,⟨(R u1 Z798 1),Z2332,Z3578,(R u1 Z798 1)⟩,⟨(R u57 (R u27 Z1231 27) 57),(R u55 Z2607 55),Z3837,(R u57 (R u27 Z1231 27) 57)⟩⟩,⟨⟨(R u71 Z301 71),Z1795,(R u57 Z2918 57),Z3980⟩,⟨Z575,(R (R u106 Z2169 106) u122 122),Z3373,Z4109⟩,⟨(R u27 Z913 27),Z2379,Z3641,(R u27 Z913 27)⟩,⟨(R (R (R u27 Z1346 27) u28 28) u59 59),Z2687,Z3877,(R (R (R u27 Z1346 27) u28 28) u59 59)⟩⟩⟩,⟨⟨⟨(R u65 Z31 65),Z1490,Z2768,Z3923⟩,⟨(R u1 Z373 1),(R (R Z1876 u5 5) u39 39),Z3098,Z4008⟩,⟨(R u6 Z651 6),Z2243,Z3437,Z4142⟩,⟨(R u6 Z1065 6),(R Z2482 u111 111),Z3757,(R u6 Z1065 6)⟩⟩,⟨⟨(R u7 (R u1 Z101 1) 7),(R u1 Z1647 1),Z2796,Z3942⟩,⟨(R u106 Z457 106),(R u70 Z1950 70),(R (R Z3180 u61 61) u64 64),Z4030⟩,⟨(R u71 Z729 71),Z2266,Z3519,Z4162⟩,⟨(R u32 Z1172 32),(R Z2562 u52 52),Z3816,(R u32 Z1172 32)⟩⟩,⟨⟨(R u70 Z272 70),(R u106 Z1736 106),(R (R Z2885 u52 52) u64 64),Z3966⟩,⟨(R Z526 u91 91),(R u57 Z2080 57),Z3320,Z4083⟩,⟨(R (R (R Z840 u82 82) u89 89) u113 113),Z2343,Z3593,(R (R (R Z840 u82 82) u89 89) u113 113)⟩,⟨(R Z1290 u28 28),(R (R (R Z2642 u113 113) u119 119) u123 123),Z3859,(R Z1290 u28 28)⟩⟩,⟨⟨(R u71 Z309 71),Z1810,(R (R (R u57 Z2929 57) u59 59) u61 61),Z3988⟩,⟨Z580,(R Z2194 u59 59),Z3380,Z4124⟩,⟨(R u20 Z952 20),(R u63 (R u47 Z2392 47) 63),Z3654,(R u20 Z952 20)⟩,⟨(R (R (R Z1422 u84 84) u91 91) u96 96),(R Z2699 u84 84),Z3896,(R (R (R Z1422 u84 84) u91 91) u96 96)⟩⟩⟩,⟨⟨⟨Z35,(R u32 Z1494 32),Z2777,Z3927⟩,⟨(R u1 Z383 1),(R u6 Z1915 6),(R (R Z3102 u122 122) u123 123),Z4012⟩,⟨(R u70 Z664 70),(R u106 Z2253 106),Z3446,Z4147⟩,⟨(R u6 Z1074 6),(R Z2486 u111 111),Z3763,(R u6 Z1074 6)⟩⟩,⟨⟨(R u71 (R u65 Z127 65) 71),(R u65 Z1679 65),Z2804,Z3948⟩,⟨Z468,Z2011,(R (R Z3210 u94 94) u122 122),Z4054⟩,⟨Z752,(R u47 Z2277 47),Z3564,Z752⟩,⟨(R u32 (R u20 Z1181 20) 32),(R Z2567 u52 52),Z3827,(R u32 (R u20 Z1181 20) 32)⟩⟩,⟨⟨(R u70 Z279 70),Z1749,Z2902,Z3970⟩,⟨(R Z551 u28 28),(R u106 Z2154 106),Z3331,Z4087⟩,⟨(R u20 Z856 20),Z2358,Z3615,(R u20 Z856 20)⟩,⟨Z1294,Z2674,Z3863,Z1294⟩⟩,⟨⟨(R u71 Z313 71),(R Z1823 u52 52),(R u57 Z2951 57),Z3996⟩,⟨(R Z601 u5 5),(R (R Z2221 u111 111) u123 123),Z3386,Z4128⟩,⟨(R (R (R u20 Z976 20) u28 28) u52 52),(R u47 (R Z2404 u39 39) 47),Z3690,(R (R (R u20 Z976 20) u28 28) u52 52)⟩,⟨(R (R Z1450 u31 31) u61 61),(R u55 Z2713 55),Z3903,(R (R Z1450 u31 31) u61 61)⟩⟩⟩⟩,⟨⟨⟨⟨(R (R u1 Z18 1) u5 5),(R u32 Z1482 32),Z2758,Z3912⟩,⟨(R u7 (R u6 Z318 6) 7),Z1839,(R (R (R (R Z3074 u28 28) u52 52) u59 59) u64 64),Z4001⟩,⟨(R u6 Z635 6),Z2230,Z3415,Z4134⟩,⟨Z1035,(R u47 Z2442 47),Z3722,Z1035⟩⟩,⟨⟨(R u70 (R u65 Z62 65) 70),(R (R (R Z1585 u91 91) u96 96) u127 127),Z2785,Z3932⟩,⟨Z422,(R u6 Z1924 6),(R u125 (R u121 Z3149 121) 125),Z4023⟩,⟨(R u7 Z688 7),Z2259,Z3483,Z4153⟩,⟨(R u55 (R u7 Z1120 7) 55),(R u57 Z2497 57),Z3784,(R u55 (R u7 Z1120 7) 55)⟩⟩,⟨⟨(R u6 Z255 6),Z1705,(R u63 (R u55 Z2817 55) 63),Z3959⟩,⟨(R u27 Z490 27),(R Z2035 u39 39),(R Z3311 u127 127),Z4059⟩,⟨Z778,(R (R Z2324 u105 105) u111 111),Z3574,Z778⟩,⟨(R u57 Z1225 57),(R (R (R Z2592 u82 82) u113 113) u122 122),Z3832,(R u57 Z1225 57)⟩⟩,⟨⟨(R u7 Z293 7),Z1780,(R Z2910 u119 119),Z3975⟩,⟨Z559,(R (R u106 (R Z2166 u105 105) 106) u122 122),Z3341,Z4106⟩,⟨(R u27 (R u20 Z900 20) 27),(R u106 Z2368 106),Z3620,(R u27 (R u20 Z900 20) 27)⟩,⟨(R (R (R (R Z1320 u82 82) u89 89) u94 94) u122 122),Z2681,Z3874,(R (R (R (R Z1320 u82 82) u89 89) u94 94) u122 122)⟩⟩⟩,⟨⟨⟨(R u65 Z25 65),Z1486,Z2765,Z3920⟩,⟨(R u71 (R u70 Z344 70) 71),Z1850,Z3095,Z4005⟩,⟨(R u6 Z647 6),Z2240,Z3433,Z4138⟩,⟨Z1057,(R Z2461 u64 64),Z3749,Z1057⟩⟩,⟨⟨(R u7 (R u1 Z89 1) 7),(R (R u32 (R (R Z1612 u28 28) u31 31) 32) u64 64),Z2792,Z3936⟩,⟨(R Z446 u42 42),(R u70 Z1946 70),Z3176,Z4027⟩,⟨(R u71 Z714 71),(R u106 Z2263 106),Z3512,Z4158⟩,⟨(R u71 Z1148 71),(R u57 Z2505 57),Z3791,(R u71 Z1148 71)⟩⟩,⟨⟨(R u6 Z262 6),(R u106 Z1727 106),(R u55 (R Z2829 u39 39) 55),Z3963⟩,⟨Z507,Z2061,Z3317,Z4080⟩,⟨(R u1 Z806 1),Z2333,Z3579,(R u1 Z806 1)⟩,⟨(R u57 (R u27 Z1232 27) 57),(R (R Z2618 u52 52) u59 59),Z3841,(R u57 (R u27 Z1232 27) 57)⟩⟩,⟨⟨(R u71 Z302 71),Z1798,(R u57 Z2926 57),Z3983⟩,⟨Z577,Z2170,Z3375,Z4110⟩,⟨(R u27 Z916 27),(R u47 Z2383 47),Z3645,(R u27 Z916 27)⟩,⟨(R (R (R (R u27 Z1347 27) u28 28) u31 31) u59 59),Z2690,Z3878,(R (R (R (R u27 Z1347 27) u28 28) u31 31) u59 59)⟩⟩⟩,⟨⟨⟨(R u65 Z32 65),Z1491,Z2770,Z3924⟩,⟨(R u1 Z376 1),(R Z1900 u69 69),(R (R Z3099 u122 122) u123 123),Z4009⟩,⟨(R u6 Z653 6),(R u106 Z2250 106),Z3441,Z4143⟩,⟨(R u6 Z1067 6),(R Z2483 u111 111),Z3760,(R u6 Z1067 6)⟩⟩,⟨⟨(R u71 (R u65 Z115 65) 71),Z1661,Z2797,Z3943⟩,⟨(R u106 Z460 106),(R u71 Z1988 71),(R (R Z3181 u61 61) u64 64),Z4049⟩,⟨Z739,Z2268,Z3522,Z4163⟩,⟨(R u32 (R u20 Z1174 20) 32),(R Z2563 u52 52),Z3817,(R u32 (R u20 Z1174 20) 32)⟩⟩,⟨⟨(R u70 Z273 70),Z1742,Z2896,Z3967⟩,⟨Z527,(R u57 Z2081 57),Z3321,Z4084⟩,⟨(R u20 Z847 20),Z2345,Z3596,(R u20 Z847 20)⟩,⟨(R Z1291 u28 28),(R (R Z2643 u113 113) u119 119),Z3860,(R Z1291 u28 28)⟩⟩,⟨⟨(R u71 Z310 71),Z1812,(R u57 Z2947 57),Z3991⟩,⟨Z587,(R (R (R Z2217 u105 105) u111 111) u123 123),Z3382,Z4125⟩,⟨(R u20 Z957 20),(R u63 (R u47 Z2394 47) 63),Z3656,(R u20 Z957 20)⟩,⟨(R (R (R Z1423 u84 84) u91 91) u96 96),Z2700,Z3897,(R (R (R Z1423 u84 84) u91 91) u96 96)⟩⟩⟩,⟨⟨⟨(R u6 (R u1 Z36 1) 6),(R u32 Z1496 32),Z2780,Z3928⟩,⟨(R u65 Z396 65),(R u6 Z1918 6),(R u125 (R u121 Z3136 121) 125),Z4016⟩,⟨(R u70 Z668 70),Z2254,Z3456,Z4148⟩,⟨(R u6 Z1076 6),Z2487,Z3764,(R u6 Z1076 6)⟩⟩,⟨⟨(R u20 Z161 20),Z1693,(R u63 (R u55 Z2808 55) 63),Z3951⟩,⟨Z474,Z2022,Z3301,Z4055⟩,⟨(R u32 Z755 32),(R u47 Z2280 47),Z3566,(R u32 Z755 32)⟩,⟨(R (R Z1210 u84 84) u96 96),Z2579,Z3828,(R (R Z1210 u84 84) u96 96)⟩⟩,⟨⟨(R u70 (R Z280 u69 69) 70),Z1754,Z2903,Z3971⟩,⟨(R Z552 u28 28),(R u106 Z2158 106),Z3333,Z4088⟩,⟨(R u20 Z858 20),(R u106 Z2361 106),Z3616,(R u20 Z858 20)⟩,⟨(R Z1295 u28 28),Z2675,Z3864,(R Z1295 u28 28)⟩⟩,⟨⟨(R u71 (R Z314 u69 69) 71),(R Z1824 u52 52),(R u57 Z2953 57),Z3997⟩,⟨(R Z602 u5 5),(R (R (R Z2222 u105 105) u111 111) u123 123),Z3388,Z4129⟩,⟨(R (R (R u20 Z977 20) u28 28) u52 52),Z2435,Z3696,(R (R (R u20 Z977 20) u28 28) u52 52)⟩,⟨(R (R Z1451 u31 31) u61 61),(R (R Z2749 u113 113) u119 119),Z3904,(R (R Z1451 u31 31) u61 61)⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),(R u32 Z1483 32),Z2761,Z3915⟩,⟨(R u7 (R u6 Z319 6) 7),Z1847,(R (R (R Z3075 u28 28) u59 59) u64 64),Z4002⟩,⟨(R u6 Z638 6),Z2231,Z3417,Z4135⟩,⟨Z1037,(R u47 Z2444 47),Z3724,Z1037⟩⟩,⟨⟨(R u70 (R u65 Z66 65) 70),(R u32 Z1601 32),Z2786,Z3933⟩,⟨Z424,(R u6 Z1925 6),(R u125 (R u121 Z3150 121) 125),Z4024⟩,⟨(R u47 (R u7 Z695 7) 47),(R u106 Z2260 106),Z3508,Z4154⟩,⟨(R u55 (R u7 Z1126 7) 55),(R u57 Z2499 57),Z3786,(R u55 (R u7 Z1126 7) 55)⟩⟩,⟨⟨(R u6 Z256 6),(R Z1715 u42 42),(R u55 Z2819 55),Z3960⟩,⟨(R u27 Z493 27),Z2051,(R (R Z3312 u96 96) u127 127),Z4060⟩,⟨(R Z786 u96 96),Z2329,Z3575,(R Z786 u96 96)⟩,⟨(R u57 Z1226 57),(R (R Z2593 u82 82) u122 122),Z3833,(R u57 Z1226 57)⟩⟩,⟨⟨(R u7 Z295 7),Z1786,(R u57 Z2916 57),Z3976⟩,⟨Z565,(R (R u106 (R Z2167 u105 105) 106) u122 122),Z3353,Z4107⟩,⟨(R u27 (R u20 Z903 20) 27),(R u106 Z2372 106),Z3621,(R u27 (R u20 Z903 20) 27)⟩,⟨(R (R (R (R u27 Z1344 27) u28 28) u31 31) u59 59),Z2684,Z3875,(R (R (R (R u27 Z1344 27) u28 28) u31 31) u59 59)⟩⟩⟩,⟨⟨⟨(R u65 Z26 65),Z1487,Z2766,Z3921⟩,⟨(R u71 (R u70 Z345 70) 71),Z1851,Z3096,Z4006⟩,⟨(R u6 Z648 6),Z2241,Z3434,Z4140⟩,⟨(R u6 Z1060 6),Z2475,Z3750,(R u6 Z1060 6)⟩⟩,⟨⟨(R u7 (R u1 Z99 1) 7),(R (R u32 (R Z1613 u28 28) 32) u64 64),Z2793,Z3940⟩,⟨(R u106 Z451 106),(R u70 Z1947 70),Z3178,Z4028⟩,⟨(R u71 Z717 71),(R u106 Z2264 106),Z3514,Z4159⟩,⟨Z1163,Z2541,Z3792,Z1163⟩⟩,⟨⟨(R u6 (R Z264 u5 5) 6),(R u106 Z1730 106),Z2859,Z3964⟩,⟨Z513,(R u57 Z2076 57),Z3318,Z4081⟩,⟨(R u1 Z811 1),Z2337,Z3589,(R u1 Z811 1)⟩,⟨(R u57 Z1235 57),Z2630,Z3854,(R u57 Z1235 57)⟩⟩,⟨⟨(R u71 Z303 71),Z1799,(R u57 Z2927 57),Z3984⟩,⟨Z578,(R u47 Z2181 47),Z3376,Z4111⟩,⟨Z937,(R u63 (R u47 Z2385 47) 63),Z3651,Z937⟩,⟨(R (R (R u27 Z1348 27) u31 31) u59 59),(R Z2695 u84 84),Z3879,(R (R (R u27 Z1348 27) u31 31) u59 59)⟩⟩⟩,⟨⟨⟨(R u65 Z33 65),(R u32 Z1492 32),Z2771,Z3925⟩,⟨(R u1 Z379 1),(R Z1901 u69 69),(R (R Z3100 u122 122) u123 123),Z4010⟩,⟨Z656,(R u106 Z2251 106),Z3443,Z4144⟩,⟨(R u6 Z1069 6),(R Z2484 u111 111),Z3761,(R u6 Z1069 6)⟩⟩,⟨⟨(R u71 (R u65 Z125 65) 71),(R u65 Z1670 65),Z2800,Z3944⟩,⟨(R u106 Z463 106),(R u71 Z1991 71),(R (R Z3182 u61 61) u64 64),Z4051⟩,⟨(R u32 Z745 32),Z2269,Z3524,Z4165⟩,⟨(R u20 Z1176 20),(R Z2564 u52 52),Z3823,(R u20 Z1176 20)⟩⟩,⟨⟨(R u70 Z277 70),Z1746,Z2897,Z3968⟩,⟨Z532,(R u57 Z2083 57),Z3327,Z4085⟩,⟨(R u20 Z849 20),(R Z2351 u42 42),Z3613,(R u20 Z849 20)⟩,⟨(R Z1292 u28 28),(R (R Z2644 u113 113) u123 123),Z3861,(R Z1292 u28 28)⟩⟩,⟨⟨(R u71 Z311 71),(R Z1820 u52 52),(R u57 Z2948 57),Z3992⟩,⟨Z596,(R (R (R Z2219 u105 105) u111 111) u123 123),Z3384,Z4126⟩,⟨(R u20 Z963 20),(R u63 (R u47 Z2398 47) 63),Z3658,(R u20 Z963 20)⟩,⟨(R (R (R Z1426 u84 84) u91 91) u96 96),(R u55 Z2704 55),Z3900,(R (R (R Z1426 u84 84) u91 91) u96 96)⟩⟩⟩,⟨⟨⟨(R u6 (R u1 Z40 1) 6),(R u32 Z1497 32),Z2782,Z3929⟩,⟨(R u65 Z399 65),(R u6 Z1920 6),(R u125 (R u121 Z3137 121) 125),Z4018⟩,⟨(R u70 Z670 70),Z2255,Z3469,Z4149⟩,⟨(R u6 Z1077 6),(R u57 Z2490 57),Z3776,(R u6 Z1077 6)⟩⟩,⟨⟨Z163,Z1694,(R u55 Z2810 55),Z3952⟩,⟨(R u27 Z477 27),Z2023,Z3302,Z4056⟩,⟨(R u32 Z758 32),Z2283,Z3568,(R u32 Z758 32)⟩,⟨(R (R Z1214 u84 84) u96 96),(R (R Z2588 u113 113) u122 122),Z3829,(R (R Z1214 u84 84) u96 96)⟩⟩,⟨⟨(R u7 Z285 7),(R Z1772 u39 39),Z2904,Z3972⟩,⟨(R Z553 u28 28),(R u106 Z2161 106),Z3335,Z4103⟩,⟨(R u20 Z860 20),(R u106 Z2362 106),Z3617,(R u20 Z860 20)⟩,⟨(R (R (R (R Z1317 u82 82) u89 89) u94 94) u122 122),Z2676,Z3866,(R (R (R (R Z1317 u82 82) u89 89) u94 94) u122 122)⟩⟩,⟨⟨Z315,(R Z1825 u52 52),(R u57 Z2955 57),Z3998⟩,⟨Z610,Z2223,Z3390,Z4130⟩,⟨Z1004,(R u47 Z2436 47),Z3701,Z1004⟩,⟨(R (R Z1452 u31 31) u61 61),Z2753,Z3907,(R (R Z1452 u31 31) u61 61)⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p2398605 ok2398605)
