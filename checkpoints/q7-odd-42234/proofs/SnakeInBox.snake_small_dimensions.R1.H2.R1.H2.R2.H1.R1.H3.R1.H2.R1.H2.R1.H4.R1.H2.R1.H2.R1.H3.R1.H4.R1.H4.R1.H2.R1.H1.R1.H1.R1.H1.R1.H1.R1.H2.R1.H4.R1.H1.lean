import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H3_R1_H4_R1_H4_R1_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1_H2_R1_H4_R1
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
private def s2471393 : Store4 := (node (node (node (node (node (node (lf 286725) (lf 16040960203) (lf 286725) (lf 286725)) (node (lf 6509830169) (lf 3342667) (lf 6509830169) (lf 6509830169)) (lf 4501284810151336230954) (lf 5704933443)) (node (node (lf 647185) (lf 508967238281003056) (lf 647185) (lf 647185)) (node (lf 8486285992611741450374) (lf 16912449541) (lf 8486285992611741450374) (lf 8486285992611741450374)) (lf 140200551833775) (lf 51133398278171)) (node (node (lf 1237015) (lf 68726792364093) (lf 1237015) (lf 1237015)) (node (lf 11879686309) (lf 16107315312) (lf 11879686309) (lf 11879686309)) (lf 12027664488512300269574) (lf 53332690034719)) (node (node (lf 120407194837147) (lf 3178765) (lf 120407194837147) (lf 120407194837147)) (node (lf 103916265447589) (lf 119859250413626) (lf 103916265447589) (lf 103916265447589)) (lf 7315529805) (lf 6778806339))) (node (node (node (lf 873787397950718084) (lf 68726792429613) (lf 873787397950718084) (lf 873787397950718084)) (node (lf 6644097059) (lf 3195235) (lf 6644097059) (lf 6644097059)) (lf 4094124077) (lf 121510599237829)) (node (node (lf 1187857) (lf 141303419314385) (lf 1187857) (lf 1187857)) (node (lf 101716168335525) (lf 12483354682) (lf 101716168335525) (lf 101716168335525)) (lf 34088618950688) (lf 120960977551514)) (node (node (lf 100615985504407) (lf 69827243663423) (lf 100615985504407) (lf 100615985504407)) (node (lf 7449468967) (lf 125354526933016) (lf 7449468967) (lf 7449468967)) (lf 44535120453701) (lf 123710025195735)) (node (node (lf 4093878299) (lf 3326229) (lf 4093878299) (lf 4093878299)) (node (lf 279253966913847318) (lf 138551887888456) (lf 279253966913847318) (lf 279253966913847318)) (lf 1695823) (lf 130307766132901))) (node (node (node (lf 1237127) (lf 139104396091597) (lf 1237127) (lf 1237127)) (node (lf 88253503491431971867082756) (lf 1106053) (lf 88253503491431971867082756) (lf 88253503491431971867082756)) (lf 103916399665325) (lf 47834259308566)) (node (node (lf 5570224147) (lf 2089209) (lf 5570224147) (lf 5570224147)) (node (lf 8560118009301034123428) (lf 16107233392) (lf 8560118009301034123428) (lf 8560118009301034123428)) (lf 1613893) (lf 68725987057693)) (node (node (lf 252219172996694036) (lf 17114587327) (lf 252219172996694036) (lf 252219172996694036)) (node (lf 7583703087) (lf 131952670539816) (lf 7583703087) (lf 7583703087)) (lf 128107668906181) (lf 9371954918370892693662)) (node (node (lf 14832345237) (lf 3195173) (lf 14832345237) (lf 14832345237)) (node (lf 31339772715033) (lf 136353804124246) (lf 31339772715033) (lf 31339772715033)) (lf 13893198023) (lf 66527500738633))) (node (node (node (lf 630789) (lf 132507192058031) (lf 630789) (lf 630789)) (node (lf 1368103) (lf 14227767301) (lf 1368103) (lf 1368103)) (lf 8523341883) (lf 136904298930389)) (node (node (lf 83417800140907063963435012) (lf 16712016057) (lf 83417800140907063963435012) (lf 83417800140907063963435012)) (node (lf 837765199746654370) (lf 12483436602) (lf 837765199746654370) (lf 837765199746654370)) (lf 125908377182403) (lf 139103053766813)) (node (node (lf 119309428072601) (lf 1157564758855909600) (lf 119309428072601) (lf 119309428072601)) (node (lf 3557187603) (lf 139650057355316) (lf 3557187603) (lf 3557187603)) (lf 13893214411) (lf 141302345490593)) (node (node (lf 12819112095) (lf 3244337) (lf 12819112095) (lf 12819112095)) (node (lf 101717107875993) (lf 15436906596) (lf 101717107875993) (lf 101717107875993)) (lf 101553901283135817486237712) (lf 128108608430249)))) (node (node (node (node (lf 548883) (lf 15973843146) (lf 548883) (lf 548883)) (node (lf 123705863938201) (lf 3260753) (lf 123705863938201) (lf 123705863938201)) (lf 4501284809600976371738) (lf 5839151123)) (node (node (lf 647215) (lf 141303419363565) (lf 647215) (lf 647215)) (node (lf 1384489) (lf 1187847) (lf 1384489) (lf 1384489)) (lf 1144019321196298398) (lf 4501428942933745877066)) (node (node (lf 47830836387863) (lf 68726725247036) (lf 47830836387863) (lf 47830836387863)) (node (lf 15906218149) (lf 16912621692) (lf 15906218149) (lf 15906218149)) (lf 118211393167559) (lf 69825498701903)) (node (node (lf 102815008776339) (lf 3293453) (lf 102815008776339) (lf 102815008776339)) (node (lf 103366442524836) (lf 131953878499386) (lf 103366442524836) (lf 103366442524836)) (lf 3984911095072614334532) (lf 59930162520133))) (node (node (node (lf 303109) (lf 16175177957) (lf 303109) (lf 303109)) (node (lf 11476967587) (lf 3309933) (lf 11476967587) (lf 11476967587)) (lf 33539064504349) (lf 120960776315076)) (node (node (lf 663569) (lf 9445818464107210014896) (lf 663569) (lf 663569)) (node (lf 97318121824393) (lf 14228185172) (lf 97318121824393) (lf 97318121824393)) (lf 5033730115) (lf 53332555817037)) (node (node (lf 118208171532435) (lf 69827176546366) (lf 118208171532435) (lf 118208171532435)) (node (lf 12819243183) (lf 138548666662936) (lf 12819243183) (lf 12819243183)) (lf 468418346611163144) (lf 123710025162959)) (node (node (lf 6241394717) (lf 3277079) (lf 6241394717) (lf 6241394717)) (node (lf 12416639143) (lf 123159530176596) (lf 12416639143) (lf 12416639143)) (lf 7449747535) (lf 129757943210148))) (node (node (node (lf 40134926082057) (lf 9298240007367613317292) (lf 40134926082057) (lf 40134926082057)) (node (lf 125905424130211) (lf 10200743941) (lf 125905424130211) (lf 125905424130211)) (lf 139100906021021) (lf 14967038103)) (node (node (lf 10403094675) (lf 2089191) (lf 10403094675) (lf 10403094675)) (node (lf 8560118009301034107016) (lf 16912539772) (lf 8560118009301034107016) (lf 8560118009301034107016)) (lf 55530505150531) (lf 105181121531399715726983196)) (node (node (lf 88520954929301) (lf 141304359002353) (lf 88520954929301) (lf 88520954929301)) (node (lf 7583703081) (lf 100067638165556) (lf 7583703081) (lf 7583703081)) (lf 7969930299079227113608) (lf 53332690051105)) (node (node (lf 2214846491) (lf 3162407) (lf 2214846491) (lf 2214846491)) (node (lf 3825639449) (lf 125358956118106) (lf 3825639449) (lf 3825639449)) (lf 16040714439) (lf 66528037642281))) (node (node (node (lf 9887797121271134814212) (lf 16040911023) (lf 9887797121271134814212) (lf 9887797121271134814212)) (node (lf 30239724199971) (lf 14630469637) (lf 30239724199971) (lf 30239724199971)) (lf 8523341871) (lf 136903762026649)) (node (node (lf 99516071190675) (lf 141303956054201) (lf 99516071190675) (lf 99516071190675)) (node (lf 4094009387) (lf 14228267092) (lf 4094009387) (lf 4094009387)) (lf 125908377247941) (lf 139103322218701)) (node (node (lf 7969822186296669536392) (lf 3195139) (lf 7969822186296669536392) (lf 7969822186296669536392)) (node (lf 3959840803) (lf 117659958689846) (lf 3959840803) (lf 3959840803)) (lf 120410416439491) (lf 141302345474257)) (node (node (lf 14966579355) (lf 3350935) (lf 14966579355) (lf 14966579355)) (node (lf 136901614280857) (lf 139653278580836) (lf 136901614280857) (lf 136901614280857)) (lf 132505178595529) (lf 136904835899593)))) (node (node (node (node (lf 1335429) (lf 15973564586) (lf 1335429) (lf 1335429)) (node (lf 1008894837687255184) (lf 3244381) (lf 1008894837687255184) (lf 1008894837687255184)) (lf 105015911211163) (lf 51132995624981)) (node (node (lf 1695889) (lf 132507192074449) (lf 1695889) (lf 1695889)) (node (lf 57727649128487) (lf 10201653272) (lf 57727649128487) (lf 57727649128487)) (lf 4228358193) (lf 4501428942383386017818)) (node (node (lf 47832446984211) (lf 139104127525053) (lf 47832446984211) (lf 47832446984211)) (node (lf 3288719403) (lf 98966247473176) (lf 3288719403) (lf 3288719403)) (lf 127008023044291) (lf 52232909938719)) (node (node (lf 837756402579759250) (lf 3244303) (lf 837756402579759250) (lf 837756402579759250)) (node (lf 846777897163456660) (lf 116561655005256) (lf 846777897163456660) (lf 846777897163456660)) (lf 15906480331) (lf 59930430971941))) (node (node (node (lf 1351813) (lf 16980484325) (lf 1351813) (lf 1351813)) (node (lf 29139809902627) (lf 3285391) (lf 29139809902627) (lf 29139809902627)) (lf 4094074925) (lf 120960574849172)) (node (node (lf 1712273) (lf 9445818463007429755056) (lf 1712273) (lf 1712273)) (node (lf 101716705222821) (lf 14630838362) (lf 101716705222821) (lf 101716705222821)) (lf 5570617411) (lf 68725718605909)) (node (node (lf 7896026205551489900678) (lf 572024230268092478) (lf 7896026205551489900678) (lf 7896026205551489900678)) (node (lf 16040452267) (lf 102265856147496) (lf 16040452267) (lf 16040452267)) (lf 110514274869385) (lf 122610245099727)) (node (node (lf 10805813403) (lf 3277083) (lf 10805813403) (lf 10805813403)) (node (lf 1515577) (lf 136353669906516) (lf 1515577) (lf 1515577)) (lf 6375989319) (lf 16040927463))) (node (node (node (lf 110512261243017) (lf 1648379043718479918) (lf 110512261243017) (lf 110512261243017)) (node (lf 99517413531813) (lf 12080021509) (lf 99517413531813) (lf 99517413531813)) (lf 1135011022429913260) (lf 119311441764553)) (node (node (lf 29138736029715) (lf 1892535) (lf 29138736029715) (lf 29138736029715)) (node (lf 11745468587) (lf 10201735192) (lf 11745468587) (lf 11745468587)) (lf 55531042054213) (lf 123709890978005)) (node (node (lf 119307280507017) (lf 141304224751857) (lf 119307280507017) (lf 119307280507017)) (node (lf 132503030849705) (lf 117659824472116) (lf 132503030849705) (lf 132503030849705)) (lf 8560262142083443753096) (lf 53332622934048)) (node (node (lf 2080595991) (lf 3326247) (lf 2080595991) (lf 2080595991)) (node (lf 66524279119897) (lf 138553095848026) (lf 66524279119897) (lf 66524279119897)) (lf 53331750412361) (lf 136904835916005))) (node (node (node (lf 1286277) (lf 1974385) (lf 1286277) (lf 1286277)) (node (lf 100616656707747) (lf 15301640197) (lf 100616656707747) (lf 100616656707747)) (lf 69823216705567) (lf 136903761928345)) (node (node (lf 117110136283283) (lf 8389615675) (lf 117110136283283) (lf 117110136283283)) (node (lf 7315267629) (lf 14630920282) (lf 7315267629) (lf 7315267629)) (lf 8412670172895966150788) (lf 8265136760400524181660)) (node (node (lf 50031738724379) (lf 3285391) (lf 50031738724379) (lf 50031738724379)) (node (lf 33538661834773) (lf 15436529718) (lf 33538661834773) (lf 33538661834773)) (lf 981897982156300482) (lf 141302345441441)) (node (node (lf 8191210140627843104918) (lf 3342661) (lf 8191210140627843104918) (lf 8191210140627843104918)) (node (lf 1116994424628740248) (lf 17047535742) (lf 1116994424628740248) (lf 1116994424628740248)) (lf 132506252353741) (lf 136905372803241)))) (node (node (node (node (lf 1597575) (lf 62129722662957) (lf 1597575) (lf 1597575)) (node (lf 3422855203) (lf 3211615) (lf 3422855203) (lf 3422855203)) (lf 103366643761306) (lf 50583239802900)) (node (node (lf 1433759) (lf 132507057856689) (lf 1433759) (lf 1433759)) (node (lf 3837174991453258285064) (lf 12080701492) (lf 3837174991453258285064) (lf 3837174991453258285064)) (lf 4094042145) (lf 122610245001371)) (node (node (lf 84023517546408279781031942) (lf 139104060407996) (lf 84023517546408279781031942) (lf 84023517546408279781031942)) (node (lf 3154468903) (lf 116558433779736) (lf 3154468903) (lf 3154468903)) (lf 8486466154191170060422) (lf 69825364418591)) (node (node (lf 981886983952621714) (lf 3178773) (lf 981886983952621714) (lf 981886983952621714)) (node (lf 34638307581975) (lf 125357748158536) (lf 34638307581975) (lf 34638307581975)) (lf 14832738501) (lf 468429893160960036))) (node (node (node (lf 188423) (lf 16980484269) (lf 188423) (lf 188423)) (node (lf 29140078370853) (lf 3187075) (lf 29140078370853) (lf 29140078370853)) (lf 8389107741) (lf 47834326425623)) (node (node (lf 3422724115) (lf 811091) (lf 3422724115) (lf 3422724115)) (node (lf 101716705222793) (lf 15301927012) (lf 101716705222793) (lf 101716705222793)) (lf 13356277955) (lf 53332555767885)) (node (node (lf 13745439023113) (lf 141304358887647) (lf 13745439023113) (lf 13745439023113)) (node (lf 8781505959783715651750) (lf 119858042454056) (lf 8781505959783715651750) (lf 8781505959783715651750)) (lf 128107668906183) (lf 140202699612319)) (node (node (lf 10805813397) (lf 3244321) (lf 10805813397) (lf 10805813397)) (node (lf 66524279136309) (lf 123159664394326) (lf 66524279136309) (lf 66524279136309)) (lf 14027448523) (lf 1908841))) (node (node (node (lf 237585) (lf 16175194319) (lf 237585) (lf 237585)) (node (lf 6641602578041397330052) (lf 12482723845) (lf 6641602578041397330052) (lf 6641602578041397330052)) (lf 1564735) (lf 136904298930391)) (node (node (lf 29139004497941) (lf 17249018089) (lf 29139004497941) (lf 29139004497941)) (node (lf 102816082649251) (lf 12080783412) (lf 102816082649251) (lf 102816082649251)) (lf 117111478853827) (lf 121510733455565)) (node (node (lf 101715094446217) (lf 9482770506747171700960) (lf 101715094446217) (lf 101715094446217)) (node (lf 1080961229026295952) (lf 15436513332) (lf 1080961229026295952) (lf 1080961229026295952)) (lf 1486237360290627659) (lf 123710025179345)) (node (node (lf 6375596055) (lf 3260715) (lf 6375596055) (lf 6375596055)) (node (lf 66524279021593) (lf 131956428636256) (lf 66524279021593) (lf 66524279021593)) (lf 62127843418185) (lf 132506789404873))) (node (node (node (lf 1679533) (lf 62129856913457) (lf 1679533) (lf 1679533)) (node (lf 127005875314855) (lf 16107044869) (lf 127005875314855) (lf 127005875314855)) (lf 105015911309471) (lf 9150593986187843141784)) (node (node (lf 117110136348821) (lf 2072701) (lf 117110136348821) (lf 117110136348821)) (node (lf 11879686315) (lf 15302008932) (lf 11879686315) (lf 11879686315)) (lf 47834058006599) (lf 1826911)) (node (node (lf 10404368998033204142098) (lf 3178761) (lf 10404368998033204142098) (lf 10404368998033204142098)) (node (lf 270246767524986900) (lf 139650191573046) (lf 270246767524986900) (lf 270246767524986900)) (lf 6241755211) (lf 9445746397716005191840)) (node (node (lf 6509830175) (lf 3342663) (lf 6509830175) (lf 6509830175)) (node (lf 34638710399003) (lf 138555109113976) (lf 34638710399003) (lf 34638710399003)) (lf 8855446076609906966672) (lf 9150666052579048063144))))) (node (node (node (node (node (lf 548869) (lf 16040960171) (lf 548869) (lf 548869)) (node (lf 87046200935750735069642768) (lf 3178833) (lf 87046200935750735069642768) (lf 87046200935750735069642768)) (lf 4501284810151336230938) (lf 5704933395)) (node (node (lf 385031) (lf 508967238280806448) (lf 385031) (lf 385031)) (node (lf 8486322021408760414342) (lf 16912523388) (lf 8486322021408760414342) (lf 8486322021408760414342)) (lf 140200551833759) (lf 51133398212635)) (node (node (lf 30238247673875) (lf 68727664902236) (lf 30238247673875) (lf 30238247673875)) (node (lf 12685025453) (lf 16643981329) (lf 12685025453) (lf 12685025453)) (lf 113812943986883) (lf 53332690001999)) (node (node (lf 102814874558611) (lf 3195149) (lf 102814874558611) (lf 102814874558611)) (node (lf 103916265447573) (lf 123157785346106) (lf 103916265447573) (lf 103916265447573)) (lf 6241755205) (lf 6778806307))) (node (node (node (lf 1089541) (lf 13429734148748914294828) (lf 1089541) (lf 1089541)) (node (lf 3422904355) (lf 3228003) (lf 3422904355) (lf 3422904355)) (lf 4094124061) (lf 121510599237781)) (node (node (lf 139273) (lf 141303419314353) (lf 139273) (lf 139273)) (node (lf 92919941079177) (lf 13422362631) (lf 92919941079177) (lf 92919941079177)) (lf 32989107322912) (lf 122060489179290)) (node (node (lf 118208171548823) (lf 69827243532351) (lf 118208171548823) (lf 118208171548823)) (node (lf 7449600047) (lf 15436283928) (lf 7449600047) (lf 7449600047)) (lf 44535120437257) (lf 123710025195727)) (node (node (lf 6241361947) (lf 3162391) (lf 6241361947) (lf 6241361947)) (node (lf 279253416822489110) (lf 139651399532616) (lf 279253416822489110) (lf 279253416822489110)) (lf 5436465227) (lf 128108474179749))) (node (node (node (lf 1368199) (lf 139104396091565) (lf 1368199) (lf 1368199)) (node (lf 88255274378863047984037892) (lf 1187845) (lf 88255274378863047984037892) (lf 88255274378863047984037892)) (lf 103916399665309) (lf 51682885550102)) (node (node (lf 5570256915) (lf 2040039) (lf 5570256915) (lf 5570256915)) (node (lf 8560081976655523119240) (lf 16643981319) (lf 8560081976655523119240) (lf 8560081976655523119240)) (lf 46734143692867) (lf 68725718556749)) (node (node (lf 252215324504653832) (lf 140203773386943) (lf 252215324504653832) (lf 252215324504653832)) (node (lf 3288703017) (lf 136350717116456) (lf 3288703017) (lf 3288703017)) (lf 128106595131529) (lf 9371950412022486253726)) (node (node (lf 14832607389) (lf 3227941) (lf 14832607389) (lf 14832607389)) (node (lf 66524279136297) (lf 138552827412566) (lf 66524279136297) (lf 66524279136297)) (lf 14966972619) (lf 66527500738601))) (node (node (node (lf 368669) (lf 140203907735727) (lf 368669) (lf 368669)) (node (lf 25841275035683) (lf 14228168788) (lf 25841275035683) (lf 25841275035683)) (lf 4228309039) (lf 123709622493337)) (node (node (lf 83418980732527781374738436) (lf 16711884985) (lf 83418980732527781374738436) (lf 83418980732527781374738436)) (node (lf 1417261) (lf 13422362641) (lf 1417261) (lf 1417261)) (lf 117111747322053) (lf 123709890928845)) (node (node (lf 6789122479188201341064) (lf 1157563659344281824) (lf 6789122479188201341064) (lf 6789122479188201341064)) (node (lf 3959873587) (lf 102266795671606) (lf 3959873587) (lf 3959873587)) (lf 120410282221763) (lf 123709890961617)) (node (node (lf 14966595743) (lf 3260721) (lf 14966595743) (lf 14966595743)) (node (lf 136901614297241) (lf 131956697071716) (lf 136901614297241) (lf 136901614297241)) (lf 101553901350691461298487312) (lf 136905372803301)))) (node (node (node (node (lf 548899) (lf 15973843114) (lf 548899) (lf 548899)) (node (lf 725166411895472272) (lf 3342673) (lf 725166411895472272) (lf 725166411895472272)) (lf 105016045559979) (lf 6107586627)) (node (node (lf 9961593105864873607174) (lf 132507192107217) (lf 9961593105864873607174) (lf 9961593105864873607174)) (node (lf 26940786663461) (lf 1105937) (lf 26940786663461) (lf 26940786663461)) (lf 1144019321196232862) (lf 3468402267056396386330)) (node (node (lf 47832447000599) (lf 141304224653533) (lf 47832447000599) (lf 47832447000599)) (node (lf 15906349229) (lf 17046683665) (lf 15906349229) (lf 15906349229)) (lf 127007486189767) (lf 69825498701855)) (node (node (lf 120407194820755) (lf 3326221) (lf 120407194820755) (lf 120407194820755)) (node (lf 103366442524820) (lf 136351925076026) (lf 103366442524820) (lf 103366442524820)) (lf 14027432139) (lf 59930162520101))) (node (node (node (lf 565253) (lf 16980517101) (lf 565253) (lf 565253)) (node (lf 11476983971) (lf 3342701) (lf 11476983971) (lf 11476983971)) (lf 68723570860085) (lf 990910679573102740)) (node (node (lf 1187977) (lf 8892402629997261095088) (lf 1187977) (lf 1187977)) (node (lf 128104984289447) (lf 14362001415) (lf 128104984289447) (lf 128104984289447)) (lf 5570601027) (lf 68725987057755)) (node (node (lf 6715326495144419672198) (lf 69827176415294) (lf 6715326495144419672198) (lf 6715326495144419672198)) (node (lf 16040468655) (lf 139648178307096) (lf 16040468655) (lf 16040468655)) (lf 468418346611146760) (lf 123710025162911)) (node (node (lf 4093878293) (lf 3162395) (lf 4093878293) (lf 4093878293)) (node (lf 12416639127) (lf 125358553464916) (lf 12416639127) (lf 12416639127)) (lf 5302214727) (lf 127558718357668))) (node (node (node (lf 79790579942186610048679940) (lf 1957999) (lf 79790579942186610048679940) (lf 79790579942186610048679940)) (node (lf 99517413499043) (lf 10201636888) (lf 99517413499043) (lf 99517413499043)) (lf 139100905971885) (lf 14430036119)) (node (node (lf 10403111059) (lf 2089175) (lf 10403111059) (lf 10403111059)) (node (lf 1400875) (lf 17046683655) (lf 1400875) (lf 1400875)) (lf 55531042021443) (lf 105181121531399715726917660)) (node (node (lf 101715094462613) (lf 141304359002337) (lf 101715094462613) (lf 101715094462613)) (node (lf 91882494582086001678942224) (lf 102266661453876) (lf 91882494582086001678942224) (lf 91882494582086001678942224)) (lf 8560226109437932765320) (lf 53332689952801)) (node (node (lf 2214846487) (lf 3211559) (lf 2214846487) (lf 2214846487)) (node (lf 8120639541) (lf 15436824666) (lf 8120639541) (lf 8120639541)) (lf 16040845519) (lf 62129453998121))) (node (node (node (lf 1286289) (lf 17114718415) (lf 1286289) (lf 1286289)) (node (lf 10846892702916925472774) (lf 14630821978) (lf 10846892702916925472774) (lf 10846892702916925472774)) (lf 8523341855) (lf 136904298930377)) (node (node (lf 117108257235091) (lf 1153058409375531192) (lf 117108257235091) (lf 117108257235091)) (node (lf 7315234859) (lf 14362001425) (lf 7315234859) (lf 7315234859)) (lf 7822338331541218279556) (lf 139103322218653)) (node (node (lf 7969822190145161576584) (lf 3219847) (lf 7969822190145161576584) (lf 7969822190145161576584)) (node (lf 3959840787) (lf 119858981978166) (lf 3959840787) (lf 3959840787)) (lf 13893198019) (lf 123709890896033)) (node (node (lf 12819095703) (lf 3178821) (lf 12819095703) (lf 12819095703)) (node (lf 136901614182553) (lf 16108011632) (lf 136901614182553) (lf 136901614182553)) (lf 132506252353743) (lf 136904835899561)))) (node (node (node (node (lf 1597573) (lf 1941613) (lf 1597573) (lf 1597573)) (node (lf 1335331) (lf 3277149) (lf 1335331) (lf 1335331)) (lf 104466222637226) (lf 46734814781461)) (node (node (lf 1302663) (lf 132507192074417) (lf 1302663) (lf 1302663)) (node (lf 26940786647049) (lf 11274616839) (lf 26940786647049) (lf 26940786647049)) (lf 4228358177) (lf 122610379350219)) (node (node (lf 47832447049751) (lf 140754468831452) (lf 47832447049751) (lf 47832447049751)) (node (lf 3288719399) (lf 100065759117336) (lf 3288719399) (lf 3288719399)) (lf 127008023109831) (lf 69825364451407)) (node (node (lf 981871590655615122) (lf 3260687) (lf 981871590655615122) (lf 981871590655615122)) (node (lf 1499191) (lf 117661166649416) (lf 1499191) (lf 1499191)) (lf 14027432133) (lf 59930162274341))) (node (node (node (lf 1613957) (lf 15906676941) (lf 1613957) (lf 1613957)) (node (lf 55528088969251) (lf 3309935) (lf 55528088969251) (lf 55528088969251)) (lf 4094074909) (lf 990910679573102740)) (node (node (lf 1204243) (lf 1007715) (lf 1204243) (lf 1204243)) (node (lf 97318121808009) (lf 15033171975) (lf 97318121808009) (lf 97318121808009)) (lf 6644359235) (lf 51133398294557)) (node (node (lf 7896026205551422750854) (lf 17249067247) (lf 7896026205551422750854) (lf 7896026205551422750854)) (node (lf 12819226791) (lf 109962437656616) (lf 12819226791) (lf 12819226791)) (lf 119311039013063) (lf 140202699612375)) (node (node (lf 10537361557) (lf 3326235) (lf 10537361557) (lf 10537361557)) (node (lf 3825655861) (lf 138552693194836) (lf 3825655861) (lf 3825655861)) (lf 7449731143) (lf 15638257863))) (node (node (node (lf 6198790635083801870468) (lf 1648386740299874350) (lf 6198790635083801870468) (lf 6198790635083801870468)) (node (lf 125905692598437) (lf 12080685108) (lf 125905692598437) (lf 125905692598437)) (lf 1135011022429913244) (lf 136903762043093)) (node (node (lf 46730922074131) (lf 1761463) (lf 46730922074131) (lf 46730922074131)) (node (lf 102815948431523) (lf 11274616849) (lf 102815948431523) (lf 102815948431523)) (lf 55531042086981) (lf 123709890977997)) (node (node (lf 119309428007063) (lf 141304224751841) (lf 119309428007063) (lf 119309428007063)) (node (lf 132503030833321) (lf 119858847760436) (lf 132503030833321) (lf 132503030833321)) (lf 1663051) (lf 53332622835744)) (node (node (lf 4228112411) (lf 3162411) (lf 4228112411) (lf 4228112411)) (node (lf 3825541145) (lf 139652607492186) (lf 3825541145) (lf 3825541145)) (lf 62127843434569) (lf 128108608659657))) (node (node (node (lf 1417349) (lf 62129856946281) (lf 1417349) (lf 1417349)) (node (lf 127004935774371) (lf 15301910628) (lf 127004935774371) (lf 127004935774371)) (lf 69823216672815) (lf 9150593986187843240136)) (node (node (lf 99516339658901) (lf 8523833435) (lf 99516339658901) (lf 99516339658901)) (node (lf 4094009381) (lf 15033171985) (lf 4094009381) (lf 4094009381)) (lf 8412670172896167501956) (lf 9298167940976811278492)) (node (node (lf 50031738740763) (lf 3293443) (lf 50031738740763) (lf 50031738740763)) (node (lf 29140480991253) (lf 131953610063926) (lf 29140480991253) (lf 29140480991253)) (lf 1679437) (lf 141302345375905)) (node (node (lf 1318945) (lf 3162439) (lf 1318945) (lf 1318945)) (node (lf 1116994424628641944) (lf 136355548954736) (lf 1116994424628641944) (lf 1116994424628641944)) (lf 132506252353737) (lf 132506789159081)))) (node (node (node (node (lf 1335443) (lf 68727060930637) (lf 1335443) (lf 1335443)) (node (lf 6644080675) (lf 3277151) (lf 6644080675) (lf 6644080675)) (lf 104466155389082) (lf 46734747664404)) (node (node (lf 1695903) (lf 141303419347153) (lf 1695903) (lf 1695903)) (node (lf 3837174995301750325256) (lf 12214255623) (lf 3837174995301750325256) (lf 3837174995301750325256)) (lf 34088887451696) (lf 122060556427466)) (node (node (lf 87421443301523) (lf 1153060608667254972) (lf 87421443301523) (lf 87421443301523)) (node (lf 4228243499) (lf 117657945423896) (lf 4228243499) (lf 4228243499)) (lf 8486466157489772093574) (lf 105784551419033653416149022)) (node (node (lf 1286173) (lf 3195157) (lf 1286173) (lf 1286173)) (node (lf 279253966913945638) (lf 15436677192) (lf 279253966913945638) (lf 279253966913945638)) (lf 15906480325) (lf 486444291670442020))) (node (node (node (lf 319495) (lf 139104396091621) (lf 319495) (lf 319495)) (node (lf 55528357437477) (lf 3219847) (lf 55528357437477) (lf 55528357437477)) (lf 68723570810925) (lf 52232641372183)) (node (node (lf 5570207763) (lf 811059) (lf 5570207763) (lf 5570207763)) (node (lf 128105521225897) (lf 1884167) (lf 128105521225897) (lf 128105521225897)) (lf 13624713411) (lf 68725987057749)) (node (node (lf 18143619768329) (lf 141304358756543) (lf 18143619768329) (lf 18143619768329)) (node (lf 1450033) (lf 123156577386536) (lf 1450033) (lf 1450033)) (lf 119310502125705) (lf 9371954918371161194702)) (node (node (lf 12684894365) (lf 3277089) (lf 12684894365) (lf 12684894365)) (node (lf 3825655849) (lf 125358687682646) (lf 3825655849) (lf 3825655849)) (lf 14027448519) (lf 66528037642341))) (node (node (node (lf 368657) (lf 16175194287) (lf 368657) (lf 368657)) (node (lf 8412490009117514285188) (lf 12483338298) (lf 8412490009117514285188) (lf 8412490009117514285188)) (lf 4228341815) (lf 123709622509721)) (node (node (lf 46731190542357) (lf 17249018073) (lf 46731190542357) (lf 46731190542357)) (node (lf 11745452195) (lf 12214255633) (lf 11745452195) (lf 11745452195)) (lf 125907571876035) (lf 139103053766869)) (node (node (lf 119307280490633) (lf 1157564759124410608) (lf 119307280490633) (lf 119307280490633)) (node (lf 3691421747) (lf 131953475846196) (lf 3691421747) (lf 3691421747)) (lf 1486237360290619458) (lf 141302345490649)) (node (node (lf 6375858207) (lf 3309867) (lf 6375858207) (lf 6375858207)) (node (lf 101717107974313) (lf 136354475212896) (lf 101717107974313) (lf 101717107974313)) (lf 62128917192781) (lf 132506789404841))) (node (node (node (lf 918828892453732484) (lf 62129856716849) (lf 918828892453732484) (lf 918828892453732484)) (node (lf 127005338427555) (lf 16107217008) (lf 127005338427555) (lf 127005338427555)) (lf 140200551866551) (lf 1794139)) (node (node (lf 6641530511650192507012) (lf 68727732019293) (lf 6641530511650192507012) (lf 6641530511650192507012)) (node (lf 11611234469) (lf 1884177) (lf 11611234469) (lf 11611234469)) (lf 47834057990211) (lf 53332690034775)) (node (node (lf 10404369013426501156891) (lf 3211529) (lf 10404369013426501156891) (lf 10404369013426501156891)) (node (lf 252230719546621972) (lf 109963645616186) (lf 252230719546621972) (lf 252230719546621972)) (lf 7315497035) (lf 9445746397716005126304)) (node (node (lf 2214830105) (lf 3162443) (lf 2214830105) (lf 2214830105)) (node (lf 33539064487963) (lf 139654620758136) (lf 33539064487963) (lf 33539064487963)) (lf 8855446076609772716176) (lf 9150634525732254580904))))) (node (node (node (node (node (lf 286727) (lf 15906463915) (lf 286727) (lf 286727)) (node (lf 123705863954589) (lf 3211601) (lf 123705863954589) (lf 123705863954589)) (lf 4501284810151336165402) (lf 6107619411)) (node (node (lf 385055) (lf 508967238012370992) (lf 385055) (lf 385055)) (node (lf 8486322024707362447494) (lf 17046683653) (lf 8486322024707362447494) (lf 8486322024707362447494)) (lf 860289795624386718) (lf 67626206978075)) (node (node (lf 47830433718291) (lf 68727664902204) (lf 47830433718291) (lf 47830433718291)) (node (lf 15906250925) (lf 16644186232) (lf 15906250925) (lf 15906250925)) (lf 118210990497987) (lf 69825498701911)) (node (node (lf 120407060603027) (lf 3244301) (lf 120407060603027) (lf 120407060603027)) (node (lf 101716973625493) (lf 125356808634426) (lf 101716973625493) (lf 101716973625493)) (lf 7315497029) (lf 1594329250314862626))) (node (node (node (lf 73733) (lf 13429788193594314162220) (lf 73733) (lf 73733)) (node (lf 6644129827) (lf 3309923) (lf 6644129827) (lf 6644129827)) (lf 8389107771) (lf 119311307415701)) (node (node (lf 270353) (lf 141303419117745) (lf 270353) (lf 270353)) (node (lf 128104447402149) (lf 13422878792) (lf 128104447402149) (lf 128104447402149)) (lf 1597507) (lf 1810525)) (node (node (lf 118209782161559) (lf 69826438225983) (lf 118209782161559) (lf 118209782161559)) (node (lf 11879702699) (lf 131951596797976) (lf 11879702699) (lf 11879702699)) (lf 468418346611163204) (lf 140202833862875)) (node (node (lf 2214830101) (lf 3211543) (lf 2214830101) (lf 2214830101)) (node (lf 105015777091735) (lf 117661971955796) (lf 105015777091735) (lf 105015777091735)) (lf 5436465223) (lf 130307497435301))) (node (node (node (lf 1630343) (lf 139104127590605) (lf 1630343) (lf 1630343)) (node (lf 95119098552483) (lf 1089553) (lf 95119098552483) (lf 95119098552483)) (lf 139100906021045) (lf 122610110881991)) (node (node (lf 3025491222364862709779) (lf 2040023) (lf 3025491222364862709779) (lf 3025491222364862709779)) (node (lf 8560118005452542083208) (lf 16644104312) (lf 8560118005452542083208) (lf 8560118005452542083208)) (lf 55530236715075) (lf 68725718556701)) (node (node (lf 252219172996694024) (lf 1153061708313116862) (lf 252219172996694024) (lf 252219172996694024)) (node (lf 62125695672361) (lf 138549740404776) (lf 62125695672361) (lf 62125695672361)) (lf 128107668971721) (lf 1843297)) (node (node (lf 8117414157133615939732) (lf 3309861) (lf 8117414157133615939732) (lf 8117414157133615939732)) (node (lf 66524279136281) (lf 139652339056726) (lf 66524279136281) (lf 66524279136281)) (lf 16040714443) (lf 57731139051561))) (node (node (node (lf 630813) (lf 17114718439) (lf 630813) (lf 630813)) (node (lf 30239321546787) (lf 14362001413) (lf 30239321546787) (lf 30239321546787)) (lf 4228309023) (lf 136903762026697)) (node (node (lf 83418980840616371454885892) (lf 141303956185305) (lf 83418980840616371454885892) (lf 83418980840616371454885892)) (node (lf 3288703019) (lf 13422960712) (lf 3288703019) (lf 3288703019)) (lf 125907840344261) (lf 139103322218709)) (node (node (lf 7969714099905612644488) (lf 3162371) (lf 7969714099905612644488) (lf 7969714099905612644488)) (node (lf 3691405347) (lf 109963377180726) (lf 3691405347) (lf 3691405347)) (lf 13758980291) (lf 141302345474265)) (node (node (lf 10671579287) (lf 3309873) (lf 10671579287) (lf 10671579287)) (node (lf 101716973658265) (lf 136354743648356) (lf 101716973658265) (lf 101716973658265)) (lf 123709085573325) (lf 132506789388489)))) (node (node (node (node (lf 9518817198302440767492) (lf 130857723052202) (lf 9518817198302440767492) (lf 9518817198302440767492)) (node (lf 1008894837821505680) (lf 3178845) (lf 1008894837821505680) (lf 1008894837821505680)) (lf 105016045559963) (lf 6107586579)) (node (node (lf 1302673) (lf 132507192107185) (lf 1302673) (lf 1302673)) (node (lf 22542605918217) (lf 1187975) (lf 22542605918217) (lf 22542605918217)) (lf 1144019320927797406) (lf 4501428942933745877018)) (node (node (lf 30238650327059) (lf 141304224653501) (lf 30238650327059) (lf 30238650327059)) (node (lf 8707709976289488486564) (lf 17046839422) (lf 8707709976289488486564) (lf 8707709976289488486564)) (lf 127008023060679) (lf 52232909938767)) (node (node (lf 120409073901723) (lf 3162383) (lf 120409073901723) (lf 120409073901723)) (node (lf 101167217803412) (lf 138550948364346) (lf 101167217803412) (lf 101167217803412)) (lf 13758980293) (lf 55531981545509))) (node (node (node (lf 1122437) (lf 16175177933) (lf 1122437) (lf 1122437)) (node (lf 93469629776035) (lf 3162479) (lf 93469629776035) (lf 93469629776035)) (lf 68723570860077) (lf 120960776315028)) (node (node (lf 1319057) (lf 9445818464107209818288) (lf 1319057) (lf 1319057)) (node (lf 101716168335497) (lf 14362402902) (lf 101716168335497) (lf 101716168335497)) (lf 6644342851) (lf 53332555816989)) (node (node (lf 7895918115861830975622) (lf 572024230268092478) (lf 7895918115861830975622) (lf 7895918115861830975622)) (node (lf 11745452199) (lf 98967321215016) (lf 11745452199) (lf 11745452199)) (lf 114912455614661) (lf 140202833862863)) (node (node (lf 6241361941) (lf 3195163) (lf 6241361941) (lf 6241361941)) (node (lf 12819292327) (lf 15436775508) (lf 12819292327) (lf 12819292327)) (lf 6375989323) (lf 129757741613220))) (node (node (node (lf 79791760533807327459983364) (lf 69826572574799) (lf 79791760533807327459983364) (lf 79791760533807327459983364)) (node (lf 125905692565667) (lf 11274616837) (lf 125905692565667) (lf 125905692565667)) (lf 139100905971869) (lf 999917878962077846)) (node (node (lf 84672462880915) (lf 2089143) (lf 84672462880915) (lf 84672462880915)) (node (lf 1342097980676988962) (lf 17046757502) (lf 1342097980676988962) (lf 1342097980676988962)) (lf 46734412161093) (lf 105181121517887267174711324)) (node (node (lf 101715631349911) (lf 141304358969569) (lf 101715631349911) (lf 101715631349911)) (node (lf 97318524526761) (lf 109963242962996) (lf 97318524526761) (lf 97318524526761)) (lf 8560262138234951729288) (lf 53332555735073)) (node (node (lf 4228128799) (lf 3227943) (lf 4228128799) (lf 4228128799)) (node (lf 31339638497305) (lf 131956025983066) (lf 31339638497305) (lf 31339638497305)) (lf 8781650092566125297862) (lf 66527500509225))) (node (node (node (lf 1417361) (lf 17114718383) (lf 1417361) (lf 1417361)) (node (lf 10846928735012479320070) (lf 15033171973) (lf 10846928735012479320070) (lf 10846928735012479320070)) (lf 69823216705591) (lf 123709622395033)) (node (node (lf 99516339626131) (lf 8523849851) (lf 99516339626131) (lf 99516339626131)) (node (lf 3288703013) (lf 14362484822) (lf 3288703013) (lf 3288703013)) (lf 8412634141899923931268) (lf 139103053717709)) (node (node (lf 7969822190145161560200) (lf 3227907) (lf 7969822190145161560200) (lf 7969822190145161560200)) (node (lf 1482805) (lf 123157516910646) (lf 1482805) (lf 1482805)) (lf 14698537163) (lf 141302345474209)) (node (node (lf 14966579351) (lf 3195205) (lf 14966579351) (lf 14966579351)) (node (lf 833265998702641304) (lf 16644882552) (lf 833265998702641304) (lf 833265998702641304)) (lf 123709085556937) (lf 128108474212521)))) (node (node (node (node (lf 1204359) (lf 68727060930661) (lf 1204359) (lf 1204359)) (node (lf 2617548835) (lf 3342685) (lf 2617548835) (lf 2617548835)) (lf 104466222637210) (lf 51132995510293)) (node (node (lf 1433735) (lf 141303419347177) (lf 1433735) (lf 1433735)) (node (lf 57727649128485) (lf 11275395112) (lf 57727649128485) (lf 57727649128485)) (lf 4228259873) (lf 122610379350171)) (node (node (lf 84022336846697872777953286) (lf 140754468831420) (lf 84022336846697872777953286) (lf 84022336846697872777953286)) (node (lf 4228259887) (lf 102264782405656) (lf 4228259887) (lf 4228259887)) (lf 7896134315035445444742) (lf 69825364451359)) (node (node (lf 981886983952629915) (lf 3293455) (lf 981886983952629915) (lf 981886983952629915)) (node (lf 34638441930775) (lf 119860189937736) (lf 34638441930775) (lf 34638441930775)) (lf 14832771277) (lf 486445941139456068))) (node (node (node (lf 1105927) (lf 15906676909) (lf 1105927) (lf 1105927)) (node (lf 29140078338083) (lf 3342703) (lf 29140078338083) (lf 29140078338083)) (lf 8389107765) (lf 1761367)) (node (node (lf 1543675923) (lf 1007699) (lf 1543675923) (lf 1543675923)) (node (lf 128104984289445) (lf 15033491552) (lf 128104984289445) (lf 128104984289445)) (lf 6644392003) (lf 68725718605901)) (node (node (lf 1253401) (lf 17249067231) (lf 1253401) (lf 1253401)) (node (lf 16040452263) (lf 116559507521576) (lf 16040452263) (lf 16040452263)) (lf 128107132035271) (lf 122610245099679)) (node (node (lf 12684861595) (lf 3178785) (lf 12684861595) (lf 12684861595)) (node (lf 31339772813353) (lf 139652204838996) (lf 31339772813353) (lf 31339772813353)) (lf 7449862223) (lf 16040911047))) (node (node (node (lf 7379382255801213173892) (lf 16175194343) (lf 7379382255801213173892) (lf 7379382255801213173892)) (node (lf 125906229469349) (lf 12214255621) (lf 125906229469349) (lf 125906229469349)) (lf 1135011022429847708) (lf 119311441764505)) (node (node (lf 46731190509587) (lf 1144050660230742198) (lf 46731190509587) (lf 46731190509587)) (node (lf 11611234467) (lf 11275477032) (lf 11611234467) (lf 11611234467)) (lf 97926090784102505085681668) (lf 139103322218715)) (node (node (lf 88520954912905) (lf 141304224686305) (lf 88520954912905) (lf 88520954912905)) (node (lf 797232803100295312) (lf 123157382692916) (lf 797232803100295312) (lf 797232803100295312)) (lf 50033081278531) (lf 53332488618016)) (node (node (lf 6375596059) (lf 3195179) (lf 6375596059) (lf 6375596059)) (node (lf 8120639529) (lf 125359358771296) (lf 8120639529) (lf 8120639529)) (lf 62128917192783) (lf 128108608659625))) (node (node (node (lf 1417373) (lf 62129856946257) (lf 1417373) (lf 1417373)) (node (lf 100617059377319) (lf 1884165) (lf 100617059377319) (lf 100617059377319)) (lf 69823216672799) (lf 9150593986187843240088)) (node (node (lf 117108525703317) (lf 8523833403) (lf 117108525703317) (lf 117108525703317)) (node (lf 7315234853) (lf 15033573472) (lf 7315234853) (lf 7315234853)) (lf 1630279) (lf 9298154428528259072156)) (node (node (lf 50031738707987) (lf 3326211) (lf 50031738707987) (lf 50031738707987)) (node (lf 33538661720085) (lf 136351656640566) (lf 33538661720085) (lf 33538661720085)) (lf 5436448843) (lf 9445746397716005191888)) (node (node (lf 2214846489) (lf 3211591) (lf 2214846489) (lf 2214846489)) (node (lf 1116994424494424216) (lf 138554572243056) (lf 1116994424494424216) (lf 1116994424494424216)) (lf 8265082710607389065360) (lf 136904835670185)))) (node (node (node (node (lf 1597587) (lf 68727060930605) (lf 1597587) (lf 1597587)) (node (lf 2886000675) (lf 3318163) (lf 2886000675) (lf 2886000675)) (lf 1548349) (lf 414377900465750036)) (node (node (lf 1695919) (lf 141303419347121) (lf 1695919) (lf 1695919)) (node (lf 3837174995301750308872) (lf 12214919222) (lf 3837174995301750308872) (lf 3837174995301750308872)) (lf 34088887451680) (lf 122060556427418)) (node (node (lf 100615582834835) (lf 2089087) (lf 100615582834835) (lf 100615582834835)) (node (lf 7449468971) (lf 119856968712216) (lf 7449468971) (lf 7449468971)) (lf 8486466157489704943750) (lf 105785658228184424664121374)) (node (node (lf 2214830107) (lf 3227925) (lf 2214830107) (lf 2214830107)) (node (lf 279253966913945622) (lf 131954818023496) (lf 279253966913945622) (lf 279253966913945622)) (lf 15906611405) (lf 486445941139210276))) (node (node (node (lf 581639) (lf 132507057823949) (lf 581639) (lf 581639)) (node (lf 55528894308389) (lf 1105925) (lf 55528894308389) (lf 55528894308389)) (lf 68723570810909) (lf 51682885648454)) (node (node (lf 1812127763) (lf 679987) (lf 1812127763) (lf 1812127763)) (node (lf 128105521160329) (lf 1884295) (lf 128105521160329) (lf 128105521160329)) (lf 13624729795) (lf 53332555767837)) (node (node (lf 18143619751945) (lf 17114718431) (lf 18143619751945) (lf 18143619751945)) (node (lf 3288719401) (lf 125355600674856) (lf 3288719401) (lf 3288719401)) (lf 119311039013061) (lf 8265145767599913156766)) (node (node (lf 14832378013) (lf 3293473) (lf 14832378013) (lf 14832378013)) (node (lf 3825655833) (lf 15436791894) (lf 3825655833) (lf 3825655833)) (lf 14966989007) (lf 62129454227529))) (node (node (node (lf 630801) (lf 140203907735783) (lf 630801) (lf 630801)) (node (lf 8412526037914533249156) (lf 13422362629) (lf 8412526037914533249156) (lf 8412526037914533249156)) (lf 4228341807) (lf 119311441666201)) (node (node (lf 46732801155093) (lf 17249018041) (lf 46732801155093) (lf 46732801155093)) (node (lf 12550791339) (lf 12215001142) (lf 12550791339) (lf 12550791339)) (lf 117111747289283) (lf 121510733455517)) (node (node (lf 119309428007061) (lf 1157564759124410592) (lf 119309428007061) (lf 119309428007061)) (node (lf 3959857203) (lf 136351522422836) (lf 3959857203) (lf 3959857203)) (lf 113813212455107) (lf 123710025179297)) (node (node (lf 10805829787) (lf 3178801) (lf 10805829787) (lf 10805829787)) (node (lf 101717107974297) (lf 138553498501216) (lf 101717107974297) (lf 101717107974297)) (lf 62128917192777) (lf 136904835915977))) (node (node (node (lf 253969) (lf 62129722499121) (lf 253969) (lf 253969)) (node (lf 127005875298467) (lf 16643981317) (lf 127005875298467) (lf 127005875298467)) (lf 140200551866543) (lf 52233044189259)) (node (node (lf 7822122132367603810436) (lf 68727732019261) (lf 7822122132367603810436) (lf 7822122132367603810436)) (node (lf 12684992683) (lf 1884305) (lf 12684992683) (lf 12684992683)) (lf 12027628456416746422278) (lf 53332690034767)) (node (node (lf 87421711769747) (lf 3227913) (lf 87421711769747) (lf 87421711769747)) (node (lf 270245118056103956) (lf 116560715481146) (lf 270245118056103956) (lf 270245118056103956)) (lf 5436448837) (lf 9445746397715736690848)) (node (node (lf 53328528777241) (lf 3195211) (lf 53328528777241) (lf 53328528777241)) (node (lf 34638576115739) (lf 139654889193596) (lf 34638576115739) (lf 34638576115739)) (lf 5839167571) (lf 9150666052579047833768))))) (node (node (node (node (node (lf 286739) (lf 16040681643) (lf 286739) (lf 286739)) (node (lf 123705863954585) (lf 3244369) (lf 123705863954585) (lf 123705863954585)) (lf 4501275802401721630746) (lf 5839151171)) (node (node (lf 647199) (lf 508966138500743216) (lf 647199) (lf 647199)) (node (lf 8486322024707295297670) (lf 17046741118) (lf 8486322024707295297670) (lf 8486322024707295297670)) (lf 1144019321196298414) (lf 52232909905947)) (node (node (lf 30238650343447) (lf 68727664771132) (lf 30238650343447) (lf 30238650343447)) (node (lf 12684992677) (lf 16912449553) (lf 12684992677) (lf 12684992677)) (lf 127007083520195) (lf 53332690001951)) (node (node (lf 120409073885339) (lf 3260685) (lf 120409073885339) (lf 120409073885339)) (node (lf 103915996881045) (lf 15436562490) (lf 103915996881045) (lf 103915996881045)) (lf 7315628109) (lf 1876069))) (node (node (node (lf 172037) (lf 13429788191944442740780) (lf 172037) (lf 172037)) (node (lf 11208532131) (lf 3178861) (lf 11208532131) (lf 11208532131)) (lf 33539064504365) (lf 121510330671253)) (node (node (lf 401425) (lf 9445818464107210014928) (lf 401425) (lf 401425)) (node (lf 101716705222823) (lf 14227767303) (lf 101716705222823) (lf 101716705222823)) (lf 4765294659) (lf 53332555817045)) (node (node (lf 100615985488019) (lf 69827176546398) (lf 100615985488019) (lf 100615985488019)) (node (lf 11879702695) (lf 136349643374616) (lf 11879702695) (lf 11879702695)) (lf 468414498119122952) (lf 123710025195679)) (node (node (lf 4093911069) (lf 3227927) (lf 4093911069) (lf 4093911069)) (node (lf 12819308727) (lf 119860995244116) (lf 12819308727) (lf 12819308727)) (lf 6376005711) (lf 129757943210180))) (node (node (node (lf 1122313) (lf 139104127590573) (lf 1122313) (lf 1122313)) (node (lf 99517145063587) (lf 1187973) (lf 99517145063587) (lf 99517145063587)) (lf 139100906021037) (lf 14967054551)) (node (node (lf 10134659219) (lf 2039991) (lf 10134659219) (lf 10134659219)) (node (lf 8560118009301034123400) (lf 16912449543) (lf 8560118009301034123400) (lf 8560118009301034123400)) (lf 46734412128323) (lf 105180088500219139439820828)) (node (node (lf 252219172996677640) (lf 141304359002361) (lf 252219172996677640) (lf 252219172996677640)) (node (lf 7583703085) (lf 139649252048936) (lf 7583703085) (lf 7583703085)) (lf 8560262142083443769540) (lf 53332690051153)) (node (node (lf 1302559) (lf 3326245) (lf 1302559) (lf 1302559)) (node (lf 3825639465) (lf 123159932829786) (lf 3825639465) (lf 3825639465)) (lf 14966972615) (lf 66528037642313))) (node (node (node (lf 630829) (lf 16040911055) (lf 630829) (lf 630829)) (node (lf 30239724216359) (lf 14362386518) (lf 30239724216359) (lf 30239724216359)) (lf 8523341879) (lf 119311307448473)) (node (node (lf 86321931657363) (lf 141303956185273) (lf 86321931657363) (lf 86321931657363)) (node (lf 3020251173) (lf 14227767313) (lf 3020251173) (lf 3020251173)) (lf 125908377215173) (lf 123709890928797)) (node (node (lf 7969822190145161576596) (lf 3187075) (lf 7969822190145161576596) (lf 7969822190145161576596)) (node (lf 3691405331) (lf 116560447045686) (lf 3691405331) (lf 3691405331)) (lf 14698520779) (lf 123709890961569)) (node (node (lf 12819095707) (lf 3277117) (lf 12819095707) (lf 12819095707)) (node (lf 136901614280873) (lf 138553766936676) (lf 136901614280873) (lf 136901614280873)) (lf 123709085573321) (lf 132506789388457)))) (node (node (node (node (lf 1204357) (lf 15839346858) (lf 1204357) (lf 1204357)) (node (lf 1008894837821472912) (lf 3195229) (lf 1008894837821472912) (lf 1008894837821472912)) (lf 103916399583387) (lf 1744981)) (node (node (lf 1433745) (lf 141303419363561) (lf 1433745) (lf 1433745)) (node (lf 26940786663433) (lf 10200743943) (lf 26940786663433) (lf 26940786663433)) (lf 9371806279240076607646) (lf 4501419935184131276826)) (node (node (lf 47830836371475) (lf 141304224522429) (lf 47830836371475) (lf 47830836371475)) (node (lf 1433647) (lf 92369177608216) (lf 1433647) (lf 1433647)) (lf 127007486173379) (lf 69825364451415)) (node (node (lf 120409073868947) (lf 3211535) (lf 120409073868947) (lf 120409073868947)) (node (lf 103366241058964) (lf 139650460008506) (lf 103366241058964) (lf 103366241058964)) (lf 14832738507) (lf 59930430971973))) (node (node (node (lf 1220741) (lf 16175177901) (lf 1220741) (lf 1220741)) (node (lf 1351717) (lf 3211631) (lf 1351717) (lf 1351717)) (lf 68723570860061) (lf 118761551593620)) (node (node (lf 1450129) (lf 9445818464106941382832) (lf 1450129) (lf 1450129)) (node (lf 128105521160359) (lf 14630469639) (lf 128105521160359) (lf 128105521160359)) (lf 5033746499) (lf 51133398294605)) (node (node (lf 7896026202252887867526) (lf 69826371108926) (lf 7896026202252887867526) (lf 7896026202252887867526)) (node (lf 12819226795) (lf 100066832859176) (lf 12819226795) (lf 12819226795)) (lf 128106595147973) (lf 140202833862815)) (node (node (lf 6241624093) (lf 3244315) (lf 6241624093) (lf 6241624093)) (node (lf 855785096552431766) (lf 131955623329876) (lf 855785096552431766) (lf 855785096552431766)) (lf 7449731147) (lf 1062977070777794724))) (node (node (node (lf 79791760605864921497911300) (lf 69826572574767) (lf 79791760605864921497911300) (lf 79791760605864921497911300)) (node (lf 125906229436579) (lf 11275378728) (lf 125906229436579) (lf 125906229436579)) (lf 851282596235411612) (lf 123709622509781)) (node (node (lf 1220629) (lf 1892567) (lf 1220629) (lf 1220629)) (node (lf 102816082665643) (lf 10200743953) (lf 102816082665643) (lf 102816082665643)) (lf 55530505183301) (lf 105181121531399715324264476)) (node (node (lf 119307817394327) (lf 141304358904033) (lf 119307817394327) (lf 119307817394327)) (node (lf 132503030849709) (lf 116560312827956) (lf 132503030849709) (lf 132503030849709)) (lf 8560262142083443769480) (lf 53332622934096)) (node (node (lf 6375612447) (lf 3309863) (lf 6375612447) (lf 6375612447)) (node (lf 66524279119913) (lf 136354072559706) (lf 66524279119913) (lf 66524279119913)) (lf 1712209) (lf 132506789404901))) (node (node (node (lf 1679505) (lf 9372026984762097385646) (lf 1679505) (lf 1679505)) (node (lf 96218610196643) (lf 15033475168) (lf 96218610196643) (lf 96218610196643)) (lf 69823216705583) (lf 136904298930329)) (node (node (lf 117108525670547) (lf 8389615707) (lf 117108525670547) (lf 117108525670547)) (node (lf 4094042157) (lf 14630469649) (lf 4094042157) (lf 4094042157)) (lf 8412670170696942895236) (lf 139103053717661)) (node (node (lf 1269787) (lf 3260675) (lf 1269787) (lf 1269787)) (node (lf 33538661834789) (lf 125356540198966) (lf 33538661834789) (lf 33538661834789)) (lf 14698504387) (lf 141302345441489)) (node (node (lf 14966841503) (lf 3227973) (lf 14966841503) (lf 14966841503)) (node (lf 1116994424628740264) (lf 16913318012) (lf 1116994424628740264) (lf 1116994424628740264)) (lf 132505178579145) (lf 136905372803273)))) (node (node (node (node (lf 1335431) (lf 62129722662989) (lf 1335431) (lf 1335431)) (node (lf 2885984291) (lf 3162463) (lf 2885984291) (lf 2885984291)) (lf 855787295844155546) (lf 50583239802948)) (node (node (lf 1695879) (lf 132507057856721) (lf 1695879) (lf 1695879)) (node (lf 3837174995301750325284) (lf 12080021511) (lf 3837174995301750325284) (lf 3837174995301750325284)) (lf 4094107697) (lf 121510733373595)) (node (node (lf 84023517438318590189256710) (lf 140754468700348) (lf 84023517438318590189256710) (lf 84023517438318590189256710)) (node (lf 7449485359) (lf 109961363914776) (lf 7449485359) (lf 7449485359)) (lf 8486430125394151096454) (lf 69825364418639)) (node (node (lf 981886983818403986) (lf 3326223) (lf 981886983818403986) (lf 981886983818403986)) (node (lf 34638307680279) (lf 123158724870216) (lf 34638307680279) (lf 34638307680279)) (lf 15906513101) (lf 486445941139456036))) (node (node (node (lf 73735) (lf 16980484301) (lf 73735) (lf 73735)) (node (lf 55528894275619) (lf 3252619) (lf 55528894275619) (lf 55528894275619)) (lf 8389107757) (lf 52232641470487)) (node (node (lf 1812111379) (lf 1007667) (lf 1812111379) (lf 1812111379)) (node (lf 128105521160357) (lf 15301640199) (lf 128105521160357) (lf 128105521160357)) (lf 3615931174303144902723) (lf 68725718605853)) (node (node (lf 18143619768341) (lf 17249067199) (lf 18143619768341) (lf 18143619768341)) (node (lf 16040583343) (lf 117659019165736) (lf 16040583343) (lf 16040583343)) (lf 114912455614601) (lf 140202699612367)) (node (node (lf 14832345243) (lf 3211553) (lf 14832345243) (lf 14832345243)) (node (lf 31339772813337) (lf 119861129461846) (lf 31339772813337) (lf 31339772813337)) (lf 4058707078566841499718) (lf 1071984270166769830))) (node (node (node (lf 7379454313395251101828) (lf 17114734831) (lf 7379454313395251101828) (lf 7379454313395251101828)) (node (lf 125906229502117) (lf 12214902838) (lf 125906229502117) (lf 125906229502117)) (lf 1135011022027194524) (lf 123709622509769)) (node (node (lf 46732801122323) (lf 2039929) (lf 46732801122323) (lf 46732801122323)) (node (lf 12550774955) (lf 12080021521) (lf 12550774955) (lf 12550774955)) (lf 97926681079912863791333380) (lf 123709890977949)) (node (node (lf 101715631349909) (lf 141303956250849) (lf 101715631349909) (lf 101715631349909)) (node (lf 1080961229026328720) (lf 125356405981236) (lf 1080961229026328720) (lf 1080961229026328720)) (lf 1486230763086635074) (lf 141302345490653)) (node (node (lf 4228112407) (lf 3244331) (lf 4228112407) (lf 4228112407)) (node (lf 8120639513) (lf 15436873824) (lf 8120639513) (lf 8120639513)) (lf 53331750395977) (lf 136905372803303))) (node (node (node (lf 1679517) (lf 62129856946225) (lf 1679517) (lf 1679517)) (node (lf 127005338443943) (lf 1884293) (lf 127005338443943) (lf 127005338443943)) (lf 105015911309487) (lf 9150562459341049888920)) (node (node (lf 117110136316053) (lf 8255135803) (lf 117110136316053) (lf 117110136316053)) (node (lf 7315365933) (lf 15301640209) (lf 7315365933) (lf 7315365933)) (lf 47833655337027) (lf 9298167940976408625308)) (node (node (lf 10404224882845128286226) (lf 3350935) (lf 10404224882845128286226) (lf 10404224882845128286226)) (node (lf 270246767524986916) (lf 138550679928886) (lf 270246767524986916) (lf 270246767524986916)) (lf 5167996997) (lf 8302034753247350751392)) (node (node (lf 53328528793625) (lf 3227975) (lf 53328528793625) (lf 53328528793625)) (node (lf 1531963) (lf 139654083887216) (lf 1531963) (lf 1531963)) (lf 8855378520966094717072) (lf 9150666052579048063176)))) (node (node (node (node (lf 1597603) (lf 68726792429645) (lf 1597603) (lf 1597603)) (node (lf 3422871587) (lf 3342687) (lf 3422871587) (lf 3422871587)) (lf 4094124085) (lf 50583239688212)) (node (node (lf 927837191354318982) (lf 132507057660081) (lf 927837191354318982) (lf 927837191354318982)) (node (lf 97318121824421) (lf 12482723847) (lf 97318121824421) (lf 97318121824421)) (lf 34088887386144) (lf 999920078253801626)) (node (node (lf 118207768879251) (lf 69827243663455) (lf 118207768879251) (lf 118207768879251)) (node (lf 4228243495) (lf 123155503644696) (lf 4228243495) (lf 4228243495)) (lf 1646665) (lf 105785658223678075989245982)) (node (node (lf 1946378261) (lf 3277077) (lf 1946378261) (lf 1946378261)) (node (lf 252231819058266134) (lf 136352864600136) (lf 252231819058266134) (lf 252231819058266134)) (lf 8707854109071898132676) (lf 130307766132933))) (node (node (node (lf 1122439) (lf 132507057823917) (lf 1122439) (lf 1122439)) (node (lf 55528894341157) (lf 1089543) (lf 55528894341157) (lf 55528894341157)) (lf 95509714816837451367415836) (lf 51682885648406)) (node (node (lf 3422740499) (lf 67076786634802) (lf 3422740499) (lf 3422740499)) (node (lf 6789194545579406164104) (lf 16107044871) (lf 6789194545579406164104) (lf 6789194545579406164104)) (lf 111063963566275) (lf 68725987057741)) (node (node (lf 31338296188949) (lf 17114718399) (lf 31338296188949) (lf 31338296188949)) (node (lf 62125695688745) (lf 15436415016) (lf 62125695688745) (lf 62125695688745)) (lf 128107132035269) (lf 9371954918371161194654)) (node (node (lf 12684861589) (lf 3178789) (lf 12684861589) (lf 12684861589)) (node (lf 8120639543) (lf 131955757547606) (lf 8120639543) (lf 8120639543)) (lf 16040730831) (lf 62129454227497))) (node (node (node (lf 237573) (lf 132507192058063) (lf 237573) (lf 237573)) (node (lf 8412526040113556504708) (lf 13422862408) (lf 8412526040113556504708) (lf 8412526040113556504708)) (lf 4228341791) (lf 123709622493385)) (node (node (lf 46732801187861) (lf 16712016089) (lf 46732801187861) (lf 46732801187861)) (node (lf 12550758563) (lf 12482723857) (lf 12550758563) (lf 12550758563)) (lf 125907840311491) (lf 139103053766861)) (node (node (lf 101715631349897) (lf 1157564759124345056) (lf 101715631349897) (lf 101715631349897)) (node (lf 3557187619) (lf 138550545711156) (lf 3557187619) (lf 3557187619)) (lf 120410416455883) (lf 141302345490641)) (node (node (lf 10805829783) (lf 3211569) (lf 10805829783) (lf 10805829783)) (node (lf 136901614297269) (lf 139653010145376) (lf 136901614297269) (lf 136901614297269)) (lf 101553310987325458780586000) (lf 136904835915945))) (node (node (node (lf 385041) (lf 508967238281003088) (lf 385041) (lf 385041)) (node (lf 6715398561535624495238) (lf 16644087928) (lf 6715398561535624495238) (lf 6715398561535624495238)) (lf 140200551866527) (lf 52233044189211)) (node (node (lf 7822230220957683957892) (lf 68727731888189) (lf 7822230220957683957892) (lf 7822230220957683957892)) (node (lf 15906218155) (lf 16107044881) (lf 15906218155) (lf 15906218155)) (lf 12027664488512367419398) (lf 69825498701915)) (node (node (lf 102815008792731) (lf 3260681) (lf 102815008792731) (lf 102815008792731)) (node (lf 270246767524872212) (lf 117660227125306) (lf 270246767524872212) (lf 270246767524872212)) (lf 6241787981) (lf 9445746396616225063072)) (node (node (lf 6509830173) (lf 3244363) (lf 6509830173) (lf 6509830173)) (lf 2287666513556575436826) (lf 6107603027) (lf 9150666052578913616040))))))
set_option maxRecDepth 524288 in
private def p2471393 : Prog := (q (q (q (q (q (q (ReplayFast.packedGroup 6 0x27645324ceb925e1284674c87b0ea5339e215840299cb17743a94ce38c0a1bec3464ce18402051a66fc8bd0c353376222891899b7063c20d4cd9907a01ea66bc82911553356384892e99a7139c3d34cd1907a22c2662c8411989333e6568a60999b11ec20a4ccb8666027a664c7090ea6331e2d48926998b210c03d4cc389ce1eaa660c6e3197f138c31449ab947226aa65ec1ef091932ee49585b5125132e60458179131e26b651d89ac996f1c144954cb58c7a16cc4934cb3909a249a658c445082932be1c387ac995b00ac0138ca8995713a403d4ca98bfa186a653c425120d3296398856d0d45328e26e86289943211c03d4c9f8df2249a63cc02b004e31e264ec029004e326e1ad837a99331bfc4954c9791a6299264ac56f0d45324e368869c992320545384c8f92e205e2646c6ab120d322e4b389d30599273651b89cc9913107c2004c8786ba3216014802706f5320e2738550990320c448a4c7f932227de51b89f698fb022c4c7896b92d627541664c7b8d4a1a2263cc5ff0c3527664678a7492e326c44b889d9059931de51889d898eb0d74215837698e7166403d4c7189a21e62637c81b103a01a2620c58f188131b63d587a90b3620fc03d4c6b85be2042634c8551021319e067822f071d31862c882ff00f531562c886a0988316444894c37819e186260ccc3717be30646308ba8985b08bc3d64c1998aa2f7460c8c2d05ae2bd45378c410b1e1bbc03d4c4198aa2f7461b8bdf185a306440282dd05be0b5c57a8ab514de24644898c41081e102c224802100f615842c6809f0c6224d406380eb042207c261bcc5517ba306461682dd05be0b5c57a8ab514de23cc61b8bc70ade15b42b38021013e01ec0c786e118bd318662a8bdd185a306416e82df05ae22dc57a8ab514de318420e8c41081e1124222802100f62d542b0809f11822f6c1e58379019e0374066811b163d318662a8bdd185a30644028c6112313196067837a98c331545ee8c2d1832201416b8af514de163c03d81b718c1315660c8c2d05ba0b7c16b8af5156a29bc47688ef17be2f1c2b7856d0ace008404f807b18aa063c23f8c6383861052630c915126e105262fc41503de1a7262acc19185a0b7416f8af5156a29bc47688ef17be2f1c2b78c55004231760c7869c98b7042c1ce4c57916a31162688616986b042c31f4c19985a0b7416b8af5156a29bc6228c1917be23b44798bdd178e06340c3809f184601ec40486df0b961a6a60ccc45185a0b7416b8af5156a29bc60c8bdd11de2f1c0c6818718aa30d403d869b189716744044c19985a311462582dd05be22cc57a8ab514de315c48c89171192204c61188311056251c0c181b302fe2f546008021013e1e5426084bf0c62140c60c8ba898af31146258af514de06dc6118c5718b324cc48a4c5795ea29bc0db8c231011311662c8ab515ea30b46258c450d462f1c4798bdf11de2f7462b86a505ba0b7c45b88b514de316c611883112161bbc0e08bd5128a2ea422c847f08f6230404f8b6d17b60efc1ce86170202130426880cd172e008428184be98b7202462ccab515ea312c62286a3178e23cc5ef8c3508fe105262bc415126e245a622cc4b185a0b7416b8c45178e23cc5ef89410829311657a8ab514de1a8462a8bdf11da2f7462286e100f5315639c8737013d312e6258bdf18a723245eb4c5190962022627c0d70c3131363d687a70fd60962613c00d047e309a625cc2d081e0b5c57a8a6f11da23cc5ee8bc7089201ec622c6df0d4130fe36f807a985b30b420c8ab515ea30fc5ef8c45186a20444058c2d14de310c5ee88ef178e15b404f8c4988fa106a622cc3f17be30b423f841a988711246114c4195ea29bc2b78565178e23bc5ee8449088e01ea61fcc2d15ea29bc4768bdd187e106461bc8ed17ba112461b4c3f901e308c2248418985b2bd455a8a6f187e06d4616818d187a30d45ef88ed186e2f74611880e987b202c408830b0b2201ea616cc3f036a2bd45378bc7187a23bc6164c3f95ea29bc620818f03062f1c20988ef187e2f74611880a98832bd455a8a6f188606340c38413187e202c4088c230ada2f7404f88ed1881310e6228bdb14de2ad445b88b3178e23cc4778bdf17ba310c010841308b230fc23d880b16da204c4158831077e2f645ea87bb073630ec3cb4c439892104c61f8c43102131265e388f317be11fc2094c4594de2ad457a841303ce30fc40588110b22310c0108c45030e15b403d809f0612311e199822c988b2f1c0c988f311de06dc5ef8bdd128e245a621caf5156a15bc2b58bc7013e23cc620c47d17bd30fe0f38af5156a29bc19b809f10d617145ef880f11da23cc5ee8bc7030e308a61ecbc711e62f7c405886517ad30ee130822f045930e6436880a986f2bd453788ed11e62f745e384470ace01ea61ac86d10d6027a619c98f186301a4617c96b130530b66118bdc92cb25940064c2b8ade203a614c00d184f01a44b28a39130130963dd8796984720e441b807a984315b439b869a983f11b44944c1d902a306e21a8904983313445cb4c178a0630562b484be9827003404589691476263a608c98f0115303e25d8808981b0f840b54c0b81ee18ba604cc03180a0efc12a8c0787aa2cba602c3b10712300e1df83cb169130065f68be10f762faa5ffc02f019206cc0c8808d00f5) (ReplayFast.packedGroup 6 0x2b42709c0b1015e204c708c855115531366d180b1131e02b4035806f0de61df45788b0911de313457c86a51b5a2bb46e88b01129e2c3448188131b4931366d68c4c9c1f01242934d75909624a2626cdf915e231343528d75083a2c24706c8ef120d382e57e8db391a22b726bacaed15e21c3c6d180b1131e02b4035806f189a1bcc3be891d15e22c24477808d00d60244037892b124e33dc22c846110962b745708415032600742b888091052231c4ad4c4d9aea31345808db31c131f3c57e4da58e1e18146d24e018fa62bf26f5c6050df618f2626cda1189a21c46f5890b15e21a945868e0115ea1b9457485ff1b4a1c3c703cdad15d938063a289609bd735d44c78af11b4602c4056806b00de1a943be8af50de237ac5808e07190638045724c83816202ac6414deb816202bc6f54e0795fa1f4c57280b1015a1df457a8e019b422c3437f8da8989b35d4047806d148e02440378831101620242b8801f09760b843d38c4d088a236448a4d75811e02446ba8e01160a2304702c8c310dd38064188d751602212c57886a515fa36845868e0115d217fc6f287a70f5a1ee43e987d5045e2b9456a83d50692185c4428e038a460a72700c8f30dca2bd46ffc6ff124d37f63e98cd29bc3252c3be4d759096263c5788da3016202b442b8b0d1aea348457a4d898fca334a6bac9550ef9348637f88f3124d263e5788da300d601bc3528de10e8a1d944c78aed1a42193c32b865b160a2ba437a8ae50bfe311457c8d890eca1a943278ae90cae2b9432d8ad10bfe311457c88cb1ae937ee12a87d50f5535d62ff808f01222c344798d75119e21ba6f2c4c10c2d35d641d8915083a34dc56c84451aea2b826ddc4611251362656885ff0d4a186430b84c11a6e2b6446988cf1b7624446c44dbb816202bc45687a71b761eb26c4c0cf15a237946c44dd38faa1e9a4c8c9910115263e578898f0e1e37e2637c8571289263e6f08af10c0a1d9454480a114861a946d08b0d11e61a243468927125618f431f83230b66075c257808b131e28ec4c189fd1bf62ba43728b091ba6240c4838b01034231ba6fdc6170aee155a6f7c7cf0f4d3786578806b00de2bd43788de11bde37e66d08b0c9bdf195457681351bde23cc35286050df632dc0eb892706462a2405086890d1a18f42d580bd0116264c51889a919ee04526c2c84b1b0937d62ee8de89bc337d45868ad115ea1a946f08df78df6363a6fac6a515ea2b446f9c6ff1b1d37c625785569bdf1bfc32a8aed1bdb181431f4deb907622b26f4c2010ea934ee1ec8d3b15a9379e080863e9bcb0e3c12a83f29bc70b7c20d4de191962bb26efc41d082937763028c349bb722d431f4dc79b8e05926ecc93d1011375e08080cc994f23c46534dd591e234d26e9c8ed016202bc49389031096204c4564dd1902a240a6e7c86f101137364768cf69b9703dc0b64dc99026240a6e3c6270a9137161ad83769b8710746e0c813122936d60678db49b7f03c41c74dbd87e60e326ddc2550ff936e624987509b6f0fbc07b83f29b6b13043174db188ce36c26d9c0b1015e22bc48588aa9b4736b46d14db191a62b726d7c8130f2936b64678afc98ff31fc0454dab81ba0dea6d4c5dd0e9d369e11e83769b4b23cc34489270aa631426d1c6f90d4a02440468da1161a1d043a186d50d2a2c24476892b120e1164230841d082a2b826d0c8c915f9367e27a863c9b3b05740a980cc9b372b4461a8d99919a2b726cbc16b15a1365620e89069b27119c1cd4d91847a0dfa6c7c2010ea136364618afc9b1717f431f4d89819e03741c58ad89b0f02c405788571b0b20ac4564d83869222026c0c5fd0c2d35fe20e89189afb17f430c41f783ee1d4a69dc0af01560ec41e28d3a9af71b5448b4d7988c232626bbc949122935d61eb80b1015e1184494849d10960804456895515e935ce4a489129ae31c144934d6f82162b426b6c363073935ae2ee88869ad302bc0558279057d359e1cd828b0935359626787949ac7181c4b24d6188b60e726afc8131231357630086031851356e26987949ab3033c1c64d579512290c05080d301b630a26aac1fb01b205026a9c00d1396354651d89689a9f07fc619cc330115353608586409a970bcc17684a29a93177443f4d4786b60e726a2c1f908ca12826a1c0d906f132a606e8ca89a83107c24e4d3f87960d7420f83769a7b26040344d3b858e09e456e4d398bfa34da698c7c11a61259e1b0896592ce259269bc0dd0c3134d621a89069a6703741bc4d3189a21e52697c08b10a2265450e8a32925b118449649fb947227ea229c4bb0b1a13c2228c45300ea1142696c917122a1bbc6624cd18be23342695c5970b261e9a694cc410ae1349e2cc84ea9a4b16642784d2390c222ba690c0ad01622bb457a86590ef9347e3d58a729a3b01240a34d1b978a194c5da4c3f8dc230fa68cc66d0ef9345e479892a9a2b23cc67b4d139162344619588a69a1f09bc1624d0d90261e9a685c6fb0ea1342627386329a0f09841cd4d0588da32da681c31709413406183807a99ff1b846114cfd993a295267dc5f310aa229a441c813110533e63828cf788ce24aa67ac349053927664ec810b14aa234453a4cf384aa1f9c3d44cf19056244a677c2550fce33b641487a8998f169c6634a179472285a4cbca1f12ef022c4bb899693b3)) (q (ReplayFast.packedGroup 6 0x25fe518897e932728dc4c9496d946e25b24e1ca371385269e51b89a6933b28dc4ce497d946e25f23c2ca3b0f0927f651d8a0e93ab28ec4fe49d3947627524e0ca3b1381266e51d899a939328e44e949a3947227224caca3913451e1651087849327288c3c2498b944a1e12045c9950115261e4c9808a80d3262c0344985930a01a24bac98700d100364ba800c92e725cc006496f92de00324b6c96d0019398e0228e629aab0f246aa492d91ea24b2682c8f51a093a7e1f58e9e9d270fac7494c9d8772327208bc039022d0d2e053834a8407029410140e3804e038a072c02701c9307e47a8c1e848300a412042438052090a08cc0390231045601c811484d700ec135426d807609b2280c03d0a0113fe01e84fe89fb00f427e44d78056135a26ac02b09a9177e05485de809b0094026404b804a012a2f1c0a90bc5178605485e0809f009402740e1804e0382782c8ed18353c0e47689289d330bec74c4eff815e3bfa728c0b11ca1335e3e78cd69a4f00cc6934d258066349228ec0450a39145602285148a33011428c451b808a146a28bc0450a2d13be01984ee80af00fc02b45fb816217ea2fac0b10be917e605885f88bef02c42fb40fb805e03ea07ec02f01f903fe01780fe86ab02bc1aa4359815e0d62105c0ad0415083e056820e80a700fc0294211815a084202ac03f00a904ae020812a825b01040964131808204c2097c041025d0a16021828484ff010c13f4133808204ca275c03309d50d5e0578356841b02b4106428380860a0a143c043050d0a06021828089e300cc27844ed806613b2279c03309e5097e018825e84b700c412d425d8062097212cc03104b1114e01984529e0322ec1b282410f2d3bfe17c83569dfb20cc3d44efb84020f2424e4ef983861bdc77bc07908ad3bd62b6869a9de715b44074ef18e621a6a777c56d10113bb62e585bd115d3bae45485bf11613ba62b6886710113b9e07381c49dcb01442a74ee38ada1732770c3b718b53b7e028816c9dbb20143504edb84a61ea276cc833101216343d34ed783d2105276ac60517493b4e416882f00f53b4661189149d9f0b5c2094ecd835a241a4c6c98d01153b2e2b088089d9316643d64ec785ea0dda762c6c11d8710f44834ec186460c841cd4ebf88ea3af6385892a9d77036421e83789d730b5c1864eb7835a0de24c4c069143a262275ac70f1d67181431e4eb191721e52757c8130f593ab63558ba69d5722a42cb88ae87330e640a04ea991da24126a8cd51001930be0348c2f13bd27be51b89ee9d4f0c54189839a9d4b10742094ea3819e0de2750c8bd186927b651d89ec9d3f1fd433888ea9d3b212c49286431d3713d43db4e998452097a74bc05102c53a5611584129d270144338816a9d2323bc35589029d1f042c58c4e8d85f6104a745c5ed0eed3a2616f84129d0f1074742c22f06ed3a0e26d87a69d0310744824e7f902a220273ec605174d39ee41688089bb7376c4934e7989ca1e9a73bc101075d39d620d8413036a30f2739c8131015336641f8cd893e728e44f94e718f2e1e743c084d49cdf1efc6c14e6d86c611b42014e6b8db6245c244c69d0d360c2c0da8c4100f5121e2448099090d387e3608e1f120d39a623a8e678e3224aa732cb3b17b22f7c5c1834908c2126a731c5150b7617244554e61916e0dda72fc6ef0dda01ea72ec6e90dd601ea72dc6a71be5396638187531caf169431e4e5580ee01e42274e53871a0e240df80fc9ca3165c2fa4e4f86c6393622d839a9c9709243d44ccb8086332a724c35110c622ba723c02f006618ba722c5ff1889390e181844e9c830d741ad8b629c7f2b1404f4e3d836a1a824c6ca391319384e01780330c61260657e898315fa1ecc5848af91c0e263c35288ed13022bd43688ae90bfa185c2688ae5120620545808a2d8fb2384a4c0c7b3161223b457c8e070142290c3528705120e240c3a787511c6632dc0d382f7102a207c663832300d221444c08969947228b23d9caf91b1a263c36a8afd1c0e1b6c57485fd0c6a02c405586a50c2e25a426084d10cea2b942a487b30aa125a657e8e07131e1b6c57485fd0daa2bd435286170982134c26884cb0c3225a4382898391922c324b4c0cf15ca04d457e8a89016202b405580a1148618f431f874f0ea213d408080b50b4a06942a5816309fa1f841d889f515aa28ec4c1899b12d201a4070800d047210c41af83769c77022c08a8993146226a271cc35d06ed38de26885249c6b1c146c74e3391da35c26e4cdc9115538c61a488869c5f1a946534e2d89821e52715c3491109335e05880af10aa335a714c8b31205389e47689029c4b1c146d44e2386921282710c8bd0c31387e0d387509c3b0d6c1dc839c9bc310d41bc4dc79096202a6d8c697082936961ce88b7125136162338adc989b1164250498f9b4602c4056806b00de1a94578898f189a1bc437a877d1bc2242c5868da51c0d31364c78af1016202b405586a5189a1b9457a8d85160236c457686050df636a46fb8ae515a218f431f84f50202371a70dc8cf15d936c64658c4d0dca2bd45788b0d0dfe36c26c2cd85189a1b9457a8af10d4a242c4a48b0d0dfe36c46d28aec9b632bc46c3c8f31b6224aa6c2cc4d0dca2bd45788d851b0e2c326c2c8f30dfe249c05880af1b09386667b8adc9c2f15c44044e1582ca) (ReplayFast.packedGroup 6 0x3f744945001846208e46ae4e2b8bba38aa7fdc6a51b513e6e300860312c935e635c8fea95e317fc3538c4494d729ac5788b3b1f362f52578cf8b15e23fec6bc8b528c1b18344b64ffb95e229ac7c58ffb157a35e45e44fff904a01a45154ffd8dfe23145e74ffb95e23e2c7fccd7916713fde57d8abb18653fd611e8db49f771f345cc4af194d62bc45b04db58f3236d41bd4af19f222fa2535cfbb1fee3fd437f8a6b15e234a45e84ff79f723fd65438b0d1a522ff27f9c41f06f13fc62e7874e9fdf19543144fbb97ba29bc7dd4fed8d523fae2eb874e9fd31eac3d3830904b13f9e69585f49fcb0d2424d4fe3884e08e41bb426d853a0a6c10a826c9f8b23147c24fbb95ea34a64188d291cbe244a694c847122a0c1c17e87ad1016203c27085c51a513ec64fd8d3c9f0b3ec47e287871eb63e2c7dd8bdf178a2ed45e98f8516c13f864938fdd909620c44048913122a31047ee4fdf89ae03844d089f09fbb070c3784fdb92de26a27ecc5fd0c793f5e06e8fd58d4e18627e2cfb11eb63e2c7e28fd517fa231c7938b769fab3eec5868a871fa620c43d48913122a0c1c72f4fd38fa22fc27e8c33d18653f3e1a483c709353f364ce89ae9f9711b41ce4fc9986a2dca7e3c7e30f513f167d88f8b1f8a2d845aa8fab16a13f163c38f5b1f160d747dd8bfb150a2b2c5a38bc517a60f3c30288bf0c7a18fc259841f1a7e0de411880b512e6262a7e1c4e717453f063d487ab102620ec2738bf717463efe3e48fbd869235aa7ddcf5b1f733e2c7964fb19eb63e2c7d88f2d17d13ed619f88849f633ed47c58fb116c23eac5aa4fb788e211bc6194fb19f623e2c7d58f909f6b2cdc55e8b509f67038c4b7899e9f632af459d4faf957a2d127d6c8c716913eae2308cb69f5305d46144fa7933a26127d2c5871a793e8e2ee85289f4302f43484f9f88b62de27cec0a9014a1d4a7cdcabd16a93e665788019002a005c5104f8586ba3e127cbc8c917593e565348aaf15de2ce45e7823d079e3df27c9c35d117d3e4655e8b469edb3db40bb4f8f839602f40ce81769f1b132c27e400d8f0600327c5c8f511ee2f4a7c2c6a70c0a22fc30b8689095a15dc31e8f851f1316ac4f5c4d713d63e1e4f984fc9f0b18f4290874e9f07269c4c84f819026244a006c03d0b5613f400689f89eff230c5de4f7d86ba22fc1bd8e390f021e0c06f80d7084e259469e8f7b8d723de626986169eef1bec5bf4f7596a61bec5a84f7397522e9c37d8ba49ee323245e54f6f8f02155a7b6c9ad18213dae35388bf0c321a3434487810f061d3c05b85a318253da64ea85569ecf0f547b2c3cb16593d8e7b183c3079e2d227b1cb2d07722cba7b0cf5f1e512af620f8abc9ebf23d44798b809ebb23d47944f5b9eb63d745e3870f17713d7637f8705176d3d6e5ef8bc50df62f4a7acc36307353d5e168880c9eab2f6c3558bce9ea716f42e3854e9ea3116c7a7c42509353d3616f8e749e97176c2ea8c328a7b14f42a088aa9e933d2459783d916253d261e283c3161d3d1e1ec804905393d165ef86ab17a53d0e5f487c3168d3d0666c807b1e7f13a43d64f3d86620cd41164f3b85be3b4c4054f399da6202279bc09d0b86204455882e09e6b171c2e184be9e6707b40984f31962a3c9c5894f2f8b8e1472794cf291e5b11844954f2b83d20642794ccf716c53c9e236892a9e4b172c4378f2381321d0239fc031005e0e3239dc73f01361cea790c09701261d0278fc88f112a202278ec8f111da2e3a78dc4d90a913c663df87c917c9015e05580569e2f2f543558bc89e2b2dbc5668b489e272c740858b6a9e233c3c37986289e1f18bc0e086289593368c36c8ac89e1b23bc4788b809e170be44054f0994421aac5464f078976137477f4f0191e23754481881516ad18e631c839e9dff202455888489d33202c70bc7ad155308a45544acd847a31d2564c6930dba2ac403d4ac5871a0e2c183825a958315bc2b3869309da18a255ec35d078e369a55cc45b0776126a55ac56f097d2ac640482ff10212ab610083d309452aa617d82589543303c2748e16953b0d6c780402194f6008254cca6715412a565318a9c9523295c54c4a8395062a52546ca6f15212a2e53f8a8c948f2a1c5454a3d94be28f251dca53147528e65258a38946f29dc51b4a3194e628c2512ca4f1449288e52d8a22944329ac510409f948e027a50eca471439283e5228a0e807f00b401f4035947e00d24f4c02313d12a960188e9894830c9477f4057805a015a029c02d00a501560168054809b028c026404b8146012a027c0a3009d013601b804c809700dc025404f806e013a04fca41013d006600c809e802f005c04f4015802a027a010cac100412a865568020953b2aa40104a99953a008254acac900412a4655a8020951b2b140104a8b959a008251ecaa5004128ee54c802094732a440104a37957a0082518cab90041289654a802094472a840104a219562008250eca8d0041283e5458020812b0254010409381260082022c0450041010e0218020807f00fc0104035806a00824f4ca3d0041025e04b802080830104010406993d201a2006c9e90019271e4f489c693a327a44e849a193d226824d9c9e91365022e50e808a92e728744b949bd943a26f24c3ca31130d25d6518897492df28c44b74a09946228224f1ca3113c5))) (q (q (ReplayFast.packedGroup 6 0x2c0c573900d15ee028c0548379019e18c426084e715c61f34295509389ce18a2848ce391fc6423e1188c28a11b182405e863ea1171384314508986ba3f8c1bc8975016e26c40bc50879d4618b2842c3fd210241ec5ef508187fa0fdc78e84612101420e494835d08560c74200508186ba41fe2158905080224a4409907d8596371a83dc6bb1ba932d638b8cb4a0f316cc31e503b8e1240ea71ec98d1c7a30421fec3fd20e741cc5b0507781b6051a83ac917122a211c61f507391ea41c65aa8461196e41be5a888cf16b1412e83586169fc3263460890071fc241ac30c4fe181b6034c71ecd3d098e35426f2c7830f0235424b8c7051b150ff61fe897117be2f745378af511ea37945d486db1fc1379659d8bdf11ea11841e3841f201a2f545798ab307ee24a44958de5107639926f2c5b5083e412c0e7849c92e30ff471e89711bca2ff2836d0071a6e41ae30086031aa13f1611582e09bcb2d141e388f5168a19ec6f28fc517f1379647a8b07158e118467fd0531a7d25c671e83fd12e223d45a38cff17f60f1c5438b0d083e0d741fb8de520d2320441887e912261ea41838c3e9bcb2a1c586860f1b4e2fa464088311caa244c61f82fd060e30ac27587ac99ff23d45a388b5157a34fc5f4822f1062244c3d686a51bc925c64b88b47078e33fa7e9c41f1df533fe5a38cff17f6107c71c822f1fa641a655e8be89fa73f4c833c8310f5141964618bf0a0c717f45e2506197f6116c7edc8c716f133fe5858acb150a0d7433d83cf20423f8c20f8d3f06f208c406b906119fe40a40bc840299ff0f3c1ae8b0b15962a1420f837901ba035c69f82311fc6408422d845d08be33fc8268bc50e0617f431f863d022a13ec7ed5061935e26c44b689750d72131a67fc45b11a62de24b8ccff12e241847b38b42a0c30f1c4b8505f92ee26444fc89a7022a035c27e905d89a2186a82dc2cb10151f1626887c50c2e22e46385059862e0c8414b5057863a30ca829c92b0e121c2c4949021046200a41ae9053047208c411e802906ba1ae480390011312304445f831d131612b420083750c35412e33d904aa0a7313c82986010c2e415625688bea0a725bc4b689b1132205e4828c31d0811413e0b78402a09b26344c88c111a7a401c2638c4f12d9412e810835d122a244c20e86a50806100465c8c4f8c06313a263c601098e185a4b8c41f12e238e2818c8d316e925c68188f2d0e161184494823912e141261ae837901ae2b0c5818f83873a3b047c1811692e308c420f846106ba19ec810837901ae100c2008179063a25c2823c8d31781411626087aca07f107448b503b998e1d3a818c35d0cf62b4c5498461083e24a4495870b0e1240841bc84030802035c65c4cffa0620f1c8188dbb19fe0d746c68f2d0df21c14492903b207e245c20e8403208705bc34e503f8dc2107c81f8cc52083230c53b503b922a107471c503989a21e7267fc23d1e5a1be46c69039206a33fc244503987ee245448986e1089e249438289150606107411e884b207240ec81fcfe5207b23145df503b8fc622a281cc8c5177540de3d68a72a06b20c453950339062244a818cf2d205f1c14816c8c5166d40ae16a880aa053107c813c1f90939409635e902383fe1d42810c35d085239ae06f83789c7b0ff471e88f5168e2ff45da86db122e244c20e8831078e40345f44e3d87fa38f4735900917f9407e00c801500854076024829aa0132d148048bf8a03720a480a5019906a1eb280bc0490a5540563e787a8a0130f3c5838ac7201140464678bee9cd739ac5a38bb517f61b6c1e7891712261074806883117d139ae73590111761404e40b85db10fd404659a83cf154e2b9c804cf2d0e161c247bec35d08c2107c7be4e6ba0120f1c80486db122e244c20e8e131e5a1be4735900d201f20c457c500d847a38e2805c23d0f39402636d8e1315aa3f8624486f91e5938f61fe8e3d17fa3f167968f958e0a23145e14f6b80d228543664e3d87ee38f45868a6b176938f671e8f6a99730c7465c4f7d86f2100c24d8efb093a02dc0ce833d01c626744c84f6b9e5a1c144628ba48913245c24489129c7b0fdc71e8a6b8db6244c4188a6a9c7b1b6c48b891306160fdc035844e94d71b6c48b89130616384c7358a6b037e01ec62086a101923caa535c30b0db6384c31686310cca166c276807b097638f21fecf8b14d63df45b08b4f16aa294454b8ad716be2d4c1fe8b5716aa2d4c37f8fe087fb1a9c2ff86ff0d1a24ac0b9846f07fa3daa7beca6b1efa2f747e28bdb1f163e545e38ba91676400c5ea83cf0bfe0d7430b84c11062320474387ac9f2b2cec1e786a507ee3e52801c3cf0bfe2bcc5368ab306ba08f445f900506f61e043c180df01ae259469e8ff98d5e3de27cac917122610744158e649f0b130430d4f7d94d63e147c58f95150a2b2c5858b4717fa2ed45e985ff0d4e23145fd83cf0c2e3df45f48ff91c7210746404ff989823f761178fb990621eb27bec23d1ef93e561ae8a6b1f0a3e2c7fc8fb91e5a1bfc3858709174e29a45578aef17a23e545e48fdd1822264480188bf200a401c30b8619095a035c4b6821b1a7d401e35e86b9186140161e78fe386ba3f8a801cba7155e29a4300860312da08c469f4f95879e235c1ae823d0f863e547fec37b0c2722e430987989f733ff47dc4fdd88de) (ReplayFast.packedGroup 6 0x233c5eb5009859610026afc41d1abd400e0b8868c8af31a342bc8690818323d40608f2c9f4707a43504f7d930e26ea67fc7530afe1d42557c7cd0092415a551c5830e9d2566259863c87f306cc06480fa8183020c1ae83f701822d0c5fc84611fa61bfc5e7870517821be484a8b27076a19541fc40c18106183c47a90090dfe1be404188f506ba030459c86db2091030606083d10e121c2c37f80830c1e23d42308959155e2bbc7be49598df223d41ae86db0d3a05bc7f04037807a00dc7d18aa28f0b233c5e543f98db6384c316869d019e06cc064819106f2023480140c18e0a1c24385808306ba0ff40608ac7160e2d144ac8bc3079e21c44698b77183e3b0469740c199fe1a9438287090e161bfc47a835d07f23d6c5578aef16722c744698655079e2dac316846d183e033c7c1839d06f63b040038009018208f46088785117d0fe635287050df223d41ae83f70d3a1a6c0b79011079e0fe45678aeb11a6195456d86290c5a39b42c680cf17fe10741bd8919047a211c57b50118df21a740b78e130e0a23d456a8b37161e234c32a8b2f0c5a39b407a9003883a308c48c442986ba10a267fc7050e121c2c37f88f506ba433c67f8f5b155e2ce446983cf21a62daa67fc70519fe40445e14cffa19e1be436d869d02de1c1447a83f9166e234c597841f1cd90fe6382835d079e0fe401c803b15560e7c4698a9a87f30f3c384870b0c1e23d47be408391ea020c5ee8bdb1e5a2ea459d8af314da2acc47a835d19fe2f1c389871520062f54866900507f21abc33f8c31218e3044828892887f317fc59d83cf11ea185c26088310f5a08bc5548e39101e202c2a9884b0d1e0fe44944cff96760f3c5d48af3156623d433d90cd08c224a465d841f19730d741bc84030802035c0ea8cb8810723d40418f2d0dfe2abc5778b39174e2f3c2308cfe810723d404190cb1e59435e4188918885310a475b50d58b0e30c2865c6f90d4a23d41ae90498d3a05bc823c4611fc3107c2014083a08e43441ae870b0e121c140418ad3149a2a4c5a18b35165e3d8c2368c1f189e3e0c7ac8ec101ba34dc608837b042a41aa041c7090e1619ec47a835d20920f340418ae7154e2ec45b3900508da307c6a1839d1eb23b040818265182226b44e981792195020e33d90cf01062dd42368fd281071c243858fe108de020a824c7050e121c2c47a835d20922b9c5538bb116ce0f3c869c46d183e3e0c1ce8ec1000e002405a80c118220dec45f823d0f09412686787050e121c2c33d90d316ea11b41da8c1f083e4122869c35d08c233fc01c803b07462a6a67fc3cf11ea33fa829c23106f5350e1ae84291a85020e06e83cd0e121c2c47a835d1fc2020c829837a9fc303741e6835d200a321c1bd82311fc200e401b8142a08f23d48238b43166a3cb45498a4d15a623d41ae870b0e1211844948f67083e313c69f90210802085c173831d1c79411e47a90471e59434647a8f2ca08f23d43858709208e2b9c5538bb1079e3df2823c461208e433e05480a50ea9411e38290cf219a411a867c7090e1623d41ae841f078e126c2008403067a0d0c33d8c4f02f226c463b8987000a0b32866c3cf2041432e1668408a19310b448282eb08013ed64278fb4a18f11c42378c10a0e3174427c8528a0af331c2d985289f970d8c7e543fda0ae0ff41fb8f1d20e22d82862c5811865430e200840506d605e2860c667212542fe2c585f4a17b109485dc201093942e6266852aa1032b6400a8019002e28ea82bc3fd20ae42047a28dd4a16f363c5954ead8d763ab2857c1bd02d942265b7906191a22f8282bd057168e41841da83cf16f2231c5fd5061a0ae2d1c5ef867b07fa418484441d183a202f40bc508988560fdc78e8ec516162a146ea86bf1fc626244ed8e3904620d742018401215e4222842cdd508560d741bc80cf1fc62ed48068be907ee3c747628b0b150a1a9435f8631130a139c4ce84031746422405b81d10392038c0248144a0c3421482b8bdf07fa2d1c2589060a16b075c0e6814489630fdc78e8dd51d8a1a9435f842b176a40345f4835d16162b2c54283f71e3a38e47f18379046226144c480cf133a276c31884c109ce2e8c3e690b501c642440248527096612c445f50b5816e101c859c31b0599415e842867b07ee0ff478e9057167611841e38af314da4292858c9ad02f142961ae842b1baa24142c38fe32106068c20150838d8e25d45095057a10a0ff41fb8f1d08c2420c82b90a5125542b600b8a24a14b1c1459b90ad214a3d8a82bc92b0e121c2c7628a93149a2b4c2158dd5120a1afc82b50ad918a2d0a82bc35d1c72100449482f520ad420e1fb8f1d078e420a855c0b701c5427e00b8a8aa12b427c5ba5083a12a325e495835d0e0a325c64290ad1d8a0d748418039073a2a6a64bc705192e42ac856c8c515d542ae3828ec52106234c5555095a15a19ec6ea86a5212a42ac53e8c9d993a2952856c67b1baa1a9484a90ad125542be04282cca15b1c1464b90aaa1071c243858dd50d7e3f8c618908318213e9e7d380e2a1570d742158dd51d8a100c49586bf0e1642227f5c6bf1fd542a610b82e70599429e321863d01820452852c70511a62cda851c0b50c1218fa850c5d10ea5427e3829046a13b009c01289d90285426e2b385f4a133139c3d750978c5a2ec284ac35d0856)) (q (ReplayFast.packedGroup 6 0x5c00c8040a01b0f3c8065141805e00cc3194ae389d237ba051c0a9014614ac571513f8bfe1a3287cc0c701f543de4aa891695271b943688bd0879b04641e68acd168211845494affa1521002549caff21d62a4c5268ad3085623d41ae8dd5210a1b0c3628c3111ea100c8938cbb03aa3042873c3c901c52bfe5268ad311ea1d1457f892aa14b1eec59e4fe38436090a566c3cd0232439c5664aff885623d41ae8dd5120a421487b84031036068c84145898bb21622566d0d108c22bfc53c90a5078e10ac47a8dd5120a1b0c3628fe3131228a45668822a14b0f1c3a28aff14f210ac47a8dd521f2429287bc42b11ea0d7487b8dd4a26f205443f507d880241f449450ed8b0e40f64c490eca05b1a946ea4fb78d6a1adc7db4c7d82ea05c407143cd82320fdc63e83cd168a254c86886f9205a19643358b370e1e40f459c502d8df2254c1fb913716721c3c816513d8682126a89dc3c91a6544e608b839c879b31f408c90d1079a439c5fa503d8daa244c48b8e550616113c0da81bb0d3e1dec2dc85f6879b439c1ae841f207a19bc3308b25079a2eba81ec9530df20fdc89b8bcd0e1e40f289bc6d50ef2244c48b81bb0616113a89ac52f097213b2899d119182144c6368862ca25f265c38d502f897a170428a4c7d91ea0d748178b4515a62a4c5a18b4108c2107c4959127125232ec4258c7d167a20c4804d009101531f620f835d1a7e10042018237047e31f24dec243040626f44e2512d81ae3792395ca030bbd1ca63958729203d44ae067861aa05f0f1c81751298152029c442512791ea11bc892c84f125132864228ca0a24706e43bf5121899a149288ccde5117d368e6d19118a23f00bc0198a630dca18ca6d1c0ad0162368c3bf511d8dca18b288dc5711dfd446605680b10ef9445e01e80390c81445636a87210ef1444e2ef911180d2282a885c4d3102e402a817d0d1221640ba887c9871822286c38d85ff1862443626686af0c2d31f60ea8c7ca05f0f1c47a835d17e62afc57f8461083e3f8c8178d3ea2171184885502f880640bc200510b883e3f92884c6e52125441e32f86d12125441684291031a7a1afc40d8902a2071b042178906a1c3387c7f58d3ca10b10b483dc81d120941ce18b8321053541a617a8904a09328d44284fdb87a608042504119823241ca7d9c6291a3712ec661c58d09d927b64f68c31047639c2334c69d09630fe431843fd88c242ea08cc083168e04641e38b4707fa2b345f443fd97be0ff483d8bb487fb12c45a383fd17f6183c5858acb150a2f7c66186691a362cac38387031f661afc6ea4fb3a1c2304422e8fd2998710ac1ae8cc306f112c65a383fd17f631d4117842b06ba0de42588ba30c1e2c2c5658a8517be330c3348d1b16563aec0688dd50d7e2ab48484cc3819e3754352862c89631fa466143fd9baa2f7c1e7907b0d5612c4842411981060ff45fe8fb302313f064be89849f672d1c20f895117ee0d245a38ab91fb504660418b4720d2020c5fe8bfb02320ff4824883b1a7e08bc7e08ec99d923eca880c5db0b0a21fa822c22f20893f06117883b07ee435c72a8fb38f5a1ea444787e51ccb303c2754d678bfe185a08cc083168e2fec1e78bfd06ba0ff4824841f201a2fa469f81191cca234c5bc845b1acd399637c841f06ba0f3c1bc80cf1a7e08bc41d8b0d17be2a1c7ad86db0d361a7431889190b1a06d403d82fd161a2a1c61e888f1f8104660418bdf168e2fec5fe860f15962a1408c8b2b1cca44047c58bd31f662f12880c655168e2fec1e7841f201a2fa41ae8379019e18b431786a509ce015c3a881f302da059409283ee9f67107c1e7835d0c0a22fc69f8379200618f411890a309663eca732cb2b079e107c1ae8e650caa3a8c64b4e65883e0f3c1ae8b2b0c1e2b2c5428bdf178a34fc1bc8231019e428c64b866717460a54071899912ca2ab627b90f0852b07fc0d6875082330f3c20f900d17d22c2c5658a8506ba363c10090051a7e0de46a18753093a2ab406780d10afe116c22e845f052a0a4c732909121c2051430589a51822396408c50ff819e18c287ec6510c513f1e05a811698cb08bc6324fc38db6435a7b5c6550c593996352860f16162a147b585830afe18c480b8fc2992f1b6c316495f8f0227bc26a408387fa020c64b8b3b1cca2f747e3895ea1f73df41014fc791ea0f1c215890510262af463a8bd5045e3f1a4afcc9707fa020c732895e844b089416650f986ba43de33f84029ccb2cec1fb8951083e0f1c732502f997624a411881d5063a31f264bcc97205e020a87ac58d0d413e563d487ad0fd213aa1e6c3cd1a65325e7ca808311ea11841e38c96a1e7139c31750f18c0e18f2877c345103a22027a5c0a91e9543b65148822a1cb230c4638b709f2b020c7ca902fa05e43427cac08307fa43947ca90d0a1d723d449550e592a24392874c4b309f9439687290e788c23f3a872c8f508c232dc81e50e39012242c34d50e1879a350c7f18c309f9f107c7e750df816e102286ec6f90d39436e20e83789f473e8c34d408387fa020c47c895ca1b3139c3f290d390521e9a866c2fd1015432e3d690959552203a82bc5db0e9d41463e7883b0f5141264b083fca0071ab4801504788c23f4a060c46d18b5020e04180c121a241241ae86f917ba1b6c34e816f11ea411a824cf5b2023) (q (ReplayFast.packedGroup 6 0x356c0b28101026646948a5839f0c7e19040e3841d0b620ddc4c88215244f27341354d5b94ae004c008800f03e635046ad8a229a830ecc22d8d409ab707cc52b83b31ab6107424e91d388ce47fc5434d5b813e292c10381f30e3e298c52b835b076601c4016800f0062474c24e839d073647ac25084310222044c130833b1d4e0b0c3dc91ff1ab6105420981931af61b543b0869b100a24626adca8723a6291451f807100260044011800f091a0cbc20c81931af61b544aa89190042204c8f890d7182229cc6ad8c30a3a7295c038800f08b2119c20a8a870326252c6bd51cf94ae0ecc04f8a4b06da01cc038802f005a004c008800f1506115c21a91a502ca07cc24e846723fa2a1a8d2ca570c6a0d6c1d980130022003c080813303ca0e740f5845b206b1054511471f813e292c3318e4683bf00bc016800f02d205b40ef8132813f295c38f800f002600441d9835b013e2a0c91390351529447e8a48d50a06b1a94709409f801e004c0088a570766447c545809f14de1c7c352835b23a610cc218841d148a28fc0178023122e24644aa894b10260084543920108ce478c1ce839b2422042c0818a992332298c06e837b042a473c91588b5206a186c2c191a4a457291451f9229925632ec89751cfa39e40d28e9c35b002600440078d3323a51c7e007801100261c7c53180dd0c3217f4911ca992443233c51b471f813e29bc0098011001e00cc017871f14421b44318471f801e004c008809f14de1c7c54190c591de34d2784c2dd08351c7e3728e12813f004c008800f223e295c1b6813507e20d6c1d9802d0062080404f8a830e3e0e6c250826106760afc512828f028e29dc06e8a95241a384c51086a51b1e1bfc4648a868e3f003c0088013013e2a0c52b8467150e43146c7871f152a483451086fb1e111c7e52b8463148a28fc23290c51b1e08043aa85a7130e286c23392211a6e17fc38f50c5801e00440098a5708ce2a1c3528e1314c64884784c8cb1531027e0098011001e295c100874506b60ecc1b68a45147e01cc038802311f210d475d845706ee3bec6a5845908b6118c2328a230826105486286bf1e1230c40c6809f182143161008a45147e008c6c789090eaa169c862511f94ae447c2339222a44f10d4699511f801e00440099227150610d488f8a6f0402295c1d9849ca44f004c008800f244e231454c5227a23e29bc52b80130022003c9108a95241a2884912c6050df630d2911c8c1150d488652b810b04020ecc06e8140a23f295c1ad83b32446447c06e83792446447c06e91f52441488e52b835b0766004c008800f150610d4912866124454896007801100262a0c4628a67006600bc91286a51a7218bc54a5225886a295c1ad83b3006600bc31992239a66298a910c0130022003c20e84351506254c48b521f902a242290ec23d06f5486e11c8c30a43311d41ce81d91255485e40f900b0b06240a90ac0b702ed027e2d0809ea42710ec83d521188ea041c1ce520f899e15fc292520d806600bc905c6db0c614826346845902de10524f3c97513cd473e47985ff239d447e0098011001e2a54330911ea40f1b0c481409f85ba027a902c9f709f9480e089863ea4031ee401980310f76347a8ffc0130022003c8fec8c9146d47ee39c869aa20b23c4882502988be40a28fcc8f508e23af28fbc3d11a6547d60098011001e1a9436a8a2123e717fc30c4cd5909a33528f8c84d0e2e24ba8f7c4a1034e126a6adcde51ab547b62be857f1b0147ae8f4849d035206946be51e9835e06ac6be51e7910a12543aa51e5909a1c2449351e386823b044404cb38e2e32ca8f0c4251209477e37d8da8a3bb10ac4825037806600c481b51db847e10c41bb51d985ea30ca8ebc4731d8224a28eac2dd1015474e7098a949b7723d46dd51d1a392240a8e7c8bf239b1e3430d51cb8c2a0dea8e4c8bf0f12185a8e3c8ed1a6947163e1823d0f2d470e3c0878312c947063528916a37f0d2414b51bd8136145a8ddc435121146e645c861aa36f1dec4728776a36b0d2455c51b38e1e34528d8c16d02d2077c10651af905620228d6c815004146ae627823f046e46a606f91a789a646962658c28a06f204c40a9036a34717f461a51a18b861a828cfc1e7090946763828f5ca337208421b8908a333193c3165197906a20cc03d519581ee0e2a8c9c41d071d46463f78550a31f112c226807a98e72454489844b089a31ca680c91512261ea40e18d00a31b111c2248e5f00f6166c489518b94d61b6c48b8913088e11242cd807aa313116420a4fd78bfe3f5a8c3c1870d41461606e861aa30717cc2a75181897214728bfc5f30efd45f621a8376a2f7042c5955179882a106c17e8456a2ef105417e841aa2eb07743bb517384aa1ea28b8c3490f9222124f6c5df13da28128b7c43903f6128a8b6c39d229611944c6516b920a240c21c84370afe444a8b4c79722cf22ec1bb4ac1a2621b441fc869d15821a828b2c7750efe078c105516388f6104a8b0cc1911ee2e0a8afc255106a20cc1c4838d037e01ea8aecc191705456e57a8017002a2a32613c237184d456621d88211209455e3c1835f117d455601e8c31229d454e3278628a2a30794095514f8b6245360ed8c10a2970e7418f839ea293181c27b8640a28f03441b08378995718b431781c31955451627190fca287) (ReplayFast.packedGroup 6 0x423c53780130022003c88a8a8b12fe295c04f873f00e2294c019802f00624104900838d071e296c20e8363073a126c24e8349149e0f9451c810b026e04ec54c864f0cae298c52f8a771bf629cc26891b910fa14aa8dcc4d1237234c2847c97f14ae1cfc0388a53005e00b4018908f083a126c24e833b069207cc1008a4f14960f940b182bf020209841d04e13a22a027c4658e130ced469681b8908a22b027c0388a53005e00c4471c8e30719027e0388a53005e00c41c7841d14ae003c0088013013e0d8c5119041150622dc483807114a600bc018838f083a44528a0c18d0d3944560078011002601c45298a57013e0d8c511904115061a948a08a630d861b148ff8a8708ce22dc39f8a45147e008c4828929197624ac24e849b062e073c1788c32a11f01c4529802f00620e3a820c02f006240d6222838e9c8f28e4706c10b074129fe2658616813f027c4bfd1d314ad027e04f873f80e2294c1d8873e83bf1ac4706409f813e410453f409f91ae295c1ce839b04c204040388a53005e00b40098011001e00c41c6838f083a127424d81f303960cec753816514720fcc085813704020a241618a9914de391c531809f150611148fa8a5b1c8e298c0098011001e077c51085ff11ee423c91041df806600c439091150c9a1ddc4678955121a14d43d687f6813f003c0098011153201cc4658a8711da48aa039c5ff0d621862038c07114ae47fc5438467245d01c64bf807314ae47fc543846703be027c525835b076601c4017802d073a04040b181f3206a08324bfd1a514ce077c53791ff150e1c1452b846706da48dc47183ef19f224bc45a884b0c7a25fc27a922314ee0aec3db5237a3fe2a1c52b846706b60ecc683407394ae47fc543846706b60ecc683923903c2027c525802d005e07ac0b281630132077c8d28a6714ae47fc543846714de1c14039923706aa0fac15d897f0cce298c2fe892f0c7a212c27a87b714ed48de91c81e1013e292c016802f03d6059491b8162a473077c8d291ff013e292c038802f005a003c1068133091a05940b18329066648de91188e312ff297c52b91ff150e119c8d281df12fd488e04f8a4b06da00b40098011001e00c4338922307dd25fe4bf8672a46b1774442522f94ae077c04f8a4b06b60ecc038802f005a0e74080922f02c9354e27d8d5304d548ce218837724630bb424d497f94ae077c53783b3013e292c1ad836d00e200bc016839d020248b44bf828907de058c917c1f3041a078481ac1dd206948b6219920d83fe12724bfd1a514ce295c1ad83b303be29bc1ce81110736183c3b38a45147e004c0088023001e25fc21a84311506483451086050df63fb431e8c31130a13e427b8c1104d225b24bfd1a514ce295c1ad83b303be29bc1ce811107361d9c04f8a45147e0de424d82911d4e038c4cc899f131a25fc0259070a4470b0c3f08a36a443232c543503594ae0ecc0098011001e12746a0841d2069486e32a862ea41f1aec8e351d98caa391a8e0c9c3048546960098011001e48820efc00f002600440ef9222a1730cb4405508f948a28fc45f8cbb073648644c88f7d8442489a6adc2dd1021347e19b848c98930b74624471f8d62471a0efd04103bd131e3878cf6846b10d424d41df8e3e298c52b8745013e292c1ad83b3002600440078a8b03be19b452f84c7150e347c7358767046a118c75384a1040626dc4dc897d1ab51d9e1ad83b308ca044c1ce423594ae0ecc1ad871f14c6004c008800f1516027c52581df0cda347c7358a5f0bfa0db45228a3f005e00b411a897b182213e431e86410b4e040408885250a521334261804b05120fbc0b187710ece3df41bb841d086a245c5414f7d948a28fc01182398472423a11aca5707660d6c38f8a63002600440078a8b013e292c0ef866d098e2a1c68f8e6b14be17f45228a3f0046356c4bc897d131a13e431e86410b4e044429284cd098626146a88431046a0dda735c4331cd5356e52280130022008c0078d5b083a10d42188a831862252c8e04d1f94be00cc01887b90f82347a6adc37906ee035c5228a3f00463df46a88231046a012c6ad4f7d948a008c26184f71b021494293857f2436012a148c33b04c200b401887b905220b0c52744c7813e292c0ef866d14be1c7c53180130022003c54585fd14ae1d141ad83b3148a28fc233839d23d6044c85c91cf098e127424d82031d4e3df2263ca570bfa0ecc8e7800f0022004c23391eb06b60e7408991a51506291451f8023083a10c42638c111862470626691c11b01473e38b84f90c79131e218841d001e00440098a570766119c8f5835b073a044c8d28a8302220e6c04f8a45147e008c7538ec104d2128449782030c7626d44db8c8112ca30c453984c70f82483a85cc00f0022004c52b871f14c60ecc23391eb06b60e7408991a521722a0a8d2ca5708ce0d6c1d98a45147e008c21a88ed1e063c148e3837719763b0436191d8a1730db452b835b0766119c38f8a63002600440078a8b073a0404017809f149600b40ef877102c60fbc1448765022619b452f874512aa008490091f121720d048f18d5f093542e68f58a45147e008c608898d12f226d40258203093a10c46adcc3123da42e20efc36d013e292c31a81df07de0a2438f8a630bfa295c31a809f14960d6c1d98a45147e00bc016800f239e))))) (q (q (q (ReplayFast.packedGroup 6 0x410454888d1146d42e61d883d7071603cc51c5041801e291c50e8c23012602541c9907108ce123460f8929144623cc8208cb0a0e347f45238467001e20c488a8a8b1056212c1c98a1d1846113441b8839008601145238a370f6e233c54c8601217241c45108a3d14463d743f086f904b61a745ff838ea3b3003c3dd819b008200fc01a89e910fe220473785dd068e289451e8f4b020e044c51c8a9907ca03cc32e8168a22b003c50e8c23089a20c441c9115128e245c8e9c1c1234b0e2c1c783e704b544560078043118e2a4450e8c23089a20ac41c8831012a00fc523835708ce44541c4825b058e1f7c51b5115889a00841f483e71472289412d8349071e070448b89531fb62a3285cd0b9106228c285cc00f0042147c52388d70086011401a8a0f0f0e41c451188f508c236ec893892b1976180442586f90e32288451b808b0f6e273c46887ff0d3a2a44144816f06c60efc7ac8409043a09aa847c71908d624ba838c00f148e024c04a8a1d146e308c4688a91091a119c65886012083061c51050378e0a1d3a7d2c94b1225309e26984cb184d30a642a87b68b6319042d8863e940f042431f81cf02810a4e3cb823b0466281c4438293028e050c0d481051851281e7d281a90282051c082829312da22045038a769f4b01a44c28a0b12da177c08285a50c813e0611d823318511a161e885fd1a6622fc47f86849c8f0d6c4668a908d0b0f4406e8e130bfa186c26584d31a6622fc1bd91e9047e25d44c28a1312da1b2c08286850189384e11b835f06f536f608581408bc721a48ea400f8bc6003a543c8f714f71c3c7964a778b52177a539c90511661e5a537d15908763982445c88b0ef5299e218823f06fd298e3528d3494b704243888d8a851f0d0c11d8296828b051414784a094af1b544894a538d62185a51fc605147d293e26287810f31292e37d90a2948b173c2a54a3f8e1e18fa4f0c201028125fe45a88fb0c2d21f67c087948e7f11ac619460191e61c3c49545e391a229da189c6050df618fa148c6bb1b01027e2fe864080e31a6c019c5cb101100c60e681cf125500be1408335217100b6261861a80470f6c1c64011863e0042009c21f042a0dda008c3130935003e009800f002228dc0118a7310fa29ec01980310f9e1eaa011c0130022003c43e8a7b12fe295c39f807114a600b40188a870936127419d85e3147a296c53380230fe61804164826107ca391a011c73f12fe004c008800f013e2a1c24e85e3147a296c5338a4f09360a441788a45147e008c512802f067a298c4f08dbd149619b453781f91c2626444c287030b02161c3a74e138026004400791151516295c39f897f150e1274148849b05e2178c51e8a4f14b6299c512833d005e298c4f08dbd0bfa1f0c0388a3f004625f44ce804d01c2186c3c984cb053209944b64dbd8bfa25fc52b873f148a28fc011810b03ea30d41d086410b6209944c68fa51c79296e04f80130022003c32e8657147208045374a4f92fe295c0098011001e027c39f8367073a040c0888a4b0cba2a624f0c0130022003c04f873f12fe07fc8f58a6f0cae2a62299c3670c0622fa148c013001e00442f18a3d0e7e25fc04f8a8709360cec43e8a7b14b609841488601144a0a2c3cb8a7711661f6442a89050f6e2a0c299882b115500be88a809f00e2294c01780310cce36f2300c02d00621fcc16145e38e7e25fc0098011001e44545458a87093621f43e085e314b60c4c5278601099e1e7410a828b04d60d2c4e689e0949f2a1c2f18a5b04c21cfc4bf849b067621f453d802d00620d0c5278a770fb60b0a300c73f12fe004c008800f222a2a2c543849b0bc6296c18987c1093a21f452280230c0206a461889df1c260d2c531828b2071296e52b80130022003c39f897f00e2294c1cd8f59116e288c48290368bc7004c008800f222a2a2c3e0873f12fe295c543849d093601c45228a3f00460bc452d81a90b0e261469e89c30bc60e841cd81cb11760d9c1b2896d098a1e641208293067a14ac29385a51319178e5228a5b0b0e008c39f897f00260044007911515162a1c24d82f1093a06a46188a0513be1f0443e83131c260d2c531828f09a214ac293874d0b4a178a52dc73f12fe295c0098011001e44545458a8709360bc43e0849d00e2294c017803120e218042678581103e14ac541828f2082293c1c68a5b07ca0d8c51c813b073918060098011001e44545458a8720e21f0439f897f093a126c3008e13152941c652b80130022003c39f897f00e2294c1cd8f59116e288c4839037a0822a0a709ca45004640dc61889df005e00c40388a53071a21f488a809f06260d2c14483f30cc6384c0fc8a6ea06f027c0ff81fb14de198c5254e13805e00c40388a53071a21f488a8a45147e008c69e8c31131a26dc4ef834b05120a3c1f9813523b2080c8388a668c03004c008800f222a2a2c3e0873f12fe295c543849d148a28fc01184d10c3e185c0d288bd0c0618043098985073608544b64a8780e2294c01780312325297e3aa85a70bc121f60098011001e295c04f887d15061cfc4bf908f14de297c51e865714ce19b451c810b073a22dc0388a53005e00c41c790371d01297e0098011001e21f4541897f0e7e01c4529802f0062147c1c6838f206e107424d91a5120a0d2435288ed149e2a1c1f28e1290fb) (ReplayFast.packedGroup 6 0x2c2426088ed0c8534ee31c8ae90a4234ea6e4c16d02d6031c0994d3b8bfa023c04680910c7e28fc4b892a7123e3e6457a86a513021b5430b8b090982190e68689028c7314849518ae5016202bc31c86a5131e1b4436d8e2515ea2c24580870511da376c4258dc88c73148457e8635254e18fc32188b51bb624ac69d8e9d04c218e46d94d3b815a02ac04683b11a764a94568801d02d623440994ffb99ae2c02290d2a315ca2bf495587cf16023fec2908ae91c4a18a27dac8311611148657e92ab0f9e2c043ea8ad50f724a8c5728a890142023c0468a43012217f431f8a3f0c8216c44b88719254e3e6457a86a50daa185c58484cd0a4223b4483890305ee47a46188fb518213fee2608ffb25662ba430b86a525594ace7fd92ab15fa1f3c58092a315ca3894956d2a70c7d3896352898f0da2389457a4ffb811e023404885fd0c0a2ba47cc8ffb0e0a4a9c3688af49ff72bf495585fd15d21384046808f012218147cc879f0f9e2c043ea92a315ca376c425880b255a44c43168ffb15e94ab656a80cf255a2b44958c3d90092050a956c91d011e023404880f701d642041e68a1d05be2b82955c7b9254601bc57c8981254e376c425863f1b1622e45748629098213b46d78c0ea5472bf454480b10156290c28f92a315f2260495392ab0f721f843ec8ad516024ab4321863f1bb613d445c86090c0e21342a484fd098227d43cc82331aa14ab657e92a325561f8456a80ad015604049568d9787620f646cb52ad82022bf43ec8b010fc22b543dc8981254e2be454480b1015a02ac050808f011a290c04892b115a2059406788d115ba044c08892ad098243c42a484f50c7a22d42fe892715d2213c42680f7182242047098d50a55b033c047808d01224ab430d8ae901ee420411e9298a5632bf4957c10b1b654ab654480a1148622d445c8607124e1e64427884d0466304a955d2a313024a9c57e80b10156153c27a863d116a4aa649588d11b094a9e05880ad0df21c143bb8af4a54b02bc05680ab011e023404883b11a762b440b5816d018e04cc07b8a1d04fa420416383cf15a94a8e57e80b101561f4c641854f0aa22ba427a84c1254317f405880ad0c7a1be43828af50eee1a9430b529f876205ac69d8ad0a53b01b403789190d3a2ffc22283f8a53703dc31652998f3222ec1bd52978a9e46042a852958a3a12f440452939066137c40485c9097d4a462128b62a4ab1f5492a528f888a104a31cc8bd0c714a36491871c9987303c661524f916a1aec30b8c4f01be493c484528b8382349c00e80fca5130b7c4075281871a0e240df9280a50f0e24942c441088601ea941c38d07121ea43d581bf0b364a06185807aa4ff457c3d4527d92ee28d293dc705124e18f42d984fc988f20041848c471ce930e616e8c38a4f30b742098337101549de18a9124827f126c24f81a5027e080a217c903120e206c2178d3ca4eb105420d81c305fa01ea939c3e707d2014a306c59d038601ea305c60b0c1949c60d88190a4df23cc344913f125616bc0e980b7033e0c8c4c38991182226c44b68de502ee49b61b488bea4d7499c3758e5d198a49a622389149edb1a4434481d303463db2933c9171226112466252659846113448b52638c621e941c752618be6197c3ba4d65903e35922e8cfeb0e9e1d442e881a71865497e56e8017002a0064548525d8da2466292dc90724b31d2424e5257925232ec0188317182149563ed8848a4a700ac014879ca4a314cc1b2896c92ff0f2c69a84352376313c45b8e6112fe39ac927c2f5184e161481e524d8f16459a925c0f101f2064a8d0d1a10d39492656880170032005451c524786b60ecc1cd52458bb61ae481b5243837e03ea920cbbd073a042c591523f8a82349a91ec347186529be11f8a6ea1e3129c8784c7382163662007c00f18e5462e007918aa31b003c8c6518f801e463a394c00f0e51450e00791429943003c6505197801e465a768c00f1da1457e007915e9a03003c6804cab801e32aa244c00f091141d60079074a03f003c80f4f41801e3d02694c00f1a513cee0078f3a9e9b003c7a64095801e0252790c00f1e413ce60078f389593003c5644093801e024a020c00f0081025e00780968087003c0214045801e011272fc00f1cbd33660078cd89cbb003c72e4e75801e39d2769c00f1da5394e0078e529a5b003c6964cc5801e331261fc00f187d31860078c6098db003c636407b801e01ea61ec00f1879308e0078c229887003c621506d81ba08047098a67028e41b44bd804ea477070c0db8416a35746ac6be52398b3613b291bc4ed0c6148be479870f124d48ae3338164a44716342b8522186060d5a900c3d7217547fe0da8190a3fb0bf440751f58dca255448951d985f60b828a6c2fb071d44560db8192a1730ee46e250718b4e4532820c00f143a20c441c8c23089a41c452390410dde397461f81c1152a2a34510838b071e396c12d83e5147141c6007911515162874611844d2172003c4188a31143a308c2268837107220ac022803f012e41c435286ef1cba30fc0e08a9509e217e4510838b071e17fc12d82b70c2e152c2688a3ca0e3003c4188a311056008488a8a8b0f762874611844d0336204c01a8a0f13d2245c4a58a8d119a2a44838887f110239bc80985d506820d1c69e898923b2271454e916ca083)) (q (ReplayFast.packedGroup 6 0x4b2637c8d9aa58b23046d1866115d21964576866f15a219ac572929d102602c405692bf0ef61be40468091161a1d0c6bd883115f213444158b010f7a1e54047808d012222cc9628ca921014b162228f2d15c14a7695f8912a46f4afc48c413fa57e24644278925123e16d405692bf01621be43bb8af90f761d1454480a1083a48dc09a865b0cda198c5768ae515d21c6496284d10bfa26341ea861b12f226d4025813f10f614aa91bd2bf15f21eec628856f151202845218ad107ae4aac24d849d068e0d2492b81fb138230c46d28ae909a61e5466f879d0f0609026d2c0ad257e02c43bb806f0cbe4a7491b49bd815a4afc0588d870df21ddc58689bd15d2198c34e864f02de20c486b841d1b4a212c48f892510160b2c207840515c1369656883d715da2c3404780911b762b84207880b10de234456e8467021636924decd87160219ec95f8b0d0e8a2a24050808f011a024441890d7083a35bc56e83bf08ce126c24e8341068e0d240e78ad5137a16d44bb8afd143e1f5438d9173258a4b0c84049bd88ce0efc20e8787011e02340488dbb12522b8445b84451b26420400992c31cc239ac4de52c79512028424d849d23d60d0487d52c58e2e1c6454480a1124a213c24e91eb21f5361e5868d8708ce382a95dc0b1015a4aec3bb52c381ba337c822837ea583037456852bf8daa263a95ec7c91b05361e5868d8715f2023c0468091125624bc47a88f3109620c45708f9910161b5486b840f0d3a1d6c95dc721021e2bb295cc92b116e316a6c3cb011b0e35bc56e83bf08ce33dc952892f116622dc426839d1b262bf495c8ad10216386a95cca890142290c32d866d0cc62bb45728ae90226044455692b3182208546a852b78426287295ac2df1439361e3c387b3016202b4047808d01221ddc0878aed0e42361c7cc52b38f8231c2699c2f51ffd337e1e88d3301ba337a957c2f109354ab64a58916a557204c43b8919083a126a954c6db131d4a9e0c78418a5472674070511186ba10ac1bc4ecd887a0dfc7308ecc9f8703ac33c4e23a22217826cbca050bc134ee35889029327063c3504639850e0b0a290c62915d10cfe352861884f3043c4c14263815e02ac13c83e1058d043e9518ae5021e264c556410f8c721ee4290810115fa34ec3ea8ad51b2e4aa43e78b0125462b9454480ad01560284047808d1486024408780cf016a059456881090092264c94f8e23139a0cfc4b6908104c6036406e898d04da2ba41a28e250c6634f426085d9202d388e9518ae515fa18e469d87cf16021ee429081010faa2b546cb810f13264a7c05580ad019e05945688049021202d454480a11322098c71149938c722bf469d87cf123a023c046809111ae1c3c38292a71f322bd46d186d512b5043e31c8afd1a761f3c58092a315ca4aac31c87b90a42040457e8d3b0faa2b546cb92a90f9e2c043c392a315ca2a2405680ab011e02340358a430122043c19f908120a625b44c980b30c1202fc08288bf06f22b4447988ed083a05947cc8b091f8603fa19fc9cd15ba04045448a43255a2b44082804912da098c1a4826c821f4a8c5728afd0c7234ec3e78b01253e1ee429081010faa2b546cb92a915ba2a24050810f1c46414c56c92ad15a20424024899104c70cfc131829aa55b02b405583dd02d5414e1af9052821f2a24050810f1322213c234892e9c4714840808afd0c7234ec3ea8ad51b2e2a245218d51134a388a6cbc0ad0156365a711d2a315ca2bf431c8d3b0f9e2c0494f92a90faa2b543dc852115120284711810900922644427833f125e0c7c14d4e23822a075c0e58e22a5532bf431c8d3b0f9e2c043ea8ad50a424a8c5728a890142290c089811125524ab4556929f254a304a956c63915fa34ec2908101015602b40858ad102ca033c3e78b0125462b94955d2a70d4a38946be8ae8a5530f0c95052a588e6213c49752a186ca09946c9529fa39e213445a89269a7718e43dc852125462b9457e8af9130234ea88cccf71c153a76067862a9c2b2a245218111072e44626b7c8d115f918e69518ae515fa148431c8af913021f0469dcd3b15d235bc95392a89adf2be4047808d012201bc45988f311da23d47cc8b0915c218a426084ed0f2a12ec40986a1101e103c48c4d3b820202b405585fd09a23a7231cd2a315ca2bf42908a890142290c31c8b0911da34ec953892b124e11640eb884b064635bc40989051c4e10740d78e1515d217f436191cf1ccb304421b8c309c2b422c9538635012214543db88d10c5a2b740858f2715a22b840758e95143935be31a80911c2a1e9c3d484e10a2a1edc11388d1143a18b456e80eb1add38560378e650f4d34ee31c8b0911da4a8c5728521151202c405780a114861a94481890710260bdc69d892b124e075c425832311562c044268e251036304457491e9186134ee31c8b0911da148435289031026263c382863b15ea1b4457492a10c8713043d3463990622bf429081010c72023c04680910f4e1ea4260822f1a76420470a8ae90c86033c3138d7f06fd385605680ab0bfa186c06780dd1c2934ee3d487a70982040405680ab049e34ec57485fd1d3b186c0678165255e2b4269dc4e1143a03c4321c62d192e263a31cc0ad01564a7a290cd3b0c722ba42fe8521011e02340488ddb0e1e1c149538f9915ea1a944c086d50c2e) (ReplayFast.packedGroup 6 0x2b740858c350c8216c4807843700d2287c0a2808508c61c741d083211e0505160508a89148634f48b683651312273c618915518220e840fa814504d5417e42784731e05403e08585b1186a04fc5848745120a0284521900f05e201a46188a1f20be1c740fa84650939417e54480a108ce495c24e500f9512028424d846308ce11944bb8a1f0e39385621b907a9b4b03741bf4d9982121c6431f4d878b6a41e26c2ca89014211a42358c109a1b335c57e4a2d849e0e3a508c13f1612087c3588e070bfa2b443a288ed161a253458283d71b32265e45b8a890142265a10fce070bfa2b4409f8b090e8a2a24050821f142222dc4768b0d129a2c141eb88cd15ba265e0858c352296316c2d881db132e4a32508ce070c6a04fc584860f14222c044ab894f160a2c340878677120628b457e4cf580920f4c67a4cdf8fa22bf2508ce070bfa2b4431a813f1612183c0508a430c32185c69c89071206036c260858515b20bdc409881500d22be44f887ad0f4e08bc12a87b915aa28445868cdf0a3e2bf43e88b050cee043a66fcaf914b738045724a11929a2c141e983491e8e0a7426b8139094e190210fce070bfa2b4409f8b090142290c4778a11161a253c4a68b01160a37441eb8af90c32034c06d861703be240c6538a5b0b0a0bdc409806912ea087c4f889b109ae05dc254868e9423381c387813f161223bc2fe8cdf15f22a240508a431421337e09f8e07015a19ec4c780b10c6a0244046891d0e861ddc2fe860f1b1a19dc4ad87e50c2e20a43214bff89823432508c6190c2e249c265926e940f15bc95a421f8bfe1ac430c80dd15b2185c0ef89030982133426182f70f4e1eb46ab87b9045e095456a80490532088410f88be937b23b469d458991da249a2adc8f123c10dbe21b849a8527169c2da887e827f1d1405880ad011e023404892bf0ab6254c4aa894b160a2c046c38b0d0df21ddc09f8aed0cb6193c32b8ad115d22b941498af9137a3e6438987151062435c1eb8a890142290c20e92c315b211145708461224e12741b7849a8527156c4aa8b0112a62c144a58b0d015a4afc0588d870df21ddc09f8aed0cb62b4432b8ae50f8e193c57483d70e8a2a240508a4309a20a4c91b841d19be2b642228ae111ea11848938cbb093a126c0e7836f83f60d1c887429389a22b44409890d23721e7406780dd045e361209fc0ad257e02c42ad8953160a252c4aa8d870df21ddc586808f011a01b4048806f0e1e3e644de813f15d2198c34e865f0d3615bc2768da50c6220141fc8bff251e35bc246413f8ab602b495f80b112a62c144a589551b0e1be43bb808d011e0244586870f1f3226f457c8b010e2e1c643a28a890142290c2fe8293246e04fc20e8dbb15c2111484083cb06de04d433692c715ca248c234846709a2455c60889910c36269c06b8115223d0dbe2ad8953160a0244047808d12aa252c6c38b0d0e1e3e644de8293246e02b495f80b10df21ddc57c8b01027e36ec570844521020f2c20e860f0c6a2a240508a4315a219dc8a380dd19be147c70a837e8527156c05692bf0162254c582894b12aa361c37c8777011a023c0488b0d0e1e3e644de8af916021c5c38c8745102624342c4866d15a20f5c50882930ab6254c58280ad257e02c44a589551b0e1be43bb874516022c3438c8717011a023c048870f1f3226f457c8813121a16243368ad107ae147c2fe87bb1512028452187950f2e08bc503838906de186270ace15184d36ce8e68daa8527156c4a98b05015a4afc058894b12aa361c37c87770e8a2c0458687190e2e023404780910e1e3e644de8af9102624342c4866d15a20f5c3dd82930f2e284645d8afd1b661a162338c5a8527156c4a98b05015a4afc058894b12aa361c37c87770e8a2c0458687190e2e023404780910e1e3e644de8af9102624342c4866d15a20f5c28f85fd0f7623e454480a1148608bc503861b0c32134c265878d05262b545088add07b60dbe840868506c2309c1b78e15a0be3552508ca891486119c8f58c5b0d9622dc9288a10940f033c06e8d848b13183c58287bb0c6a2b9433b84d11a6246e409a879d019e08bc57e85890762281c6c2c38f15b135a62b7869a940f2a240508a4301ae0dd46f292c708d230422c4c7bb0f3a08bc0678135011e0234048839121020f2c805837515aa4b1c6b48d848ab74afc05880ad1b461dec37c929d258a2c142ad83b107ae2b4432d866d0cc62bb45728ae9102602b40558d8b0202058c06791b9201d156e05880ad257e1dec6d192cd0ab6191c576455b816202b495f877b1b42245c58686f90ab62b6422290d115c1156e9628b0515f202c405692bf0ef63684048808d0c6a1d0c48b841d0cf62c3494e88130df2368c3a28e1515d2198c32f8ad115ca1f048b49147155a204c47c8a890142290c11b823f105635444b68b0113fe4a7c2ad858906f222dc45e8927140e1b264278c108b13284457480a11486033c06c8631130a1b2426085889c2b4b145828da1161a17f405880ad257e1dec37c8da30c7e245c20e929d1026417c6988e1510562c0282fc5fd151202845218ae50cda2b4408280dd1a72186c1bf8e130996309c11e8d51035225ec02781469c2b17f431e863f1512028452188b30966249c495884f109a075c6088de51c2a041482f52cd90624a72965c3490945))) (q (q (ReplayFast.packedGroup 6 0x23d4570844515b320ac48c4a1d827e2bd44c0ccf91c3501b656e8467027e247405880af161223b450e806d102a2b64580406d811a023c048813f15ea2b745848d151f322874476898f15aa1e1c6758b01130239bc4258c51101615bc03690dd19ed33ae09f8add161228744768467123a02c40578ad99aea22ac45688d912b9287658488ed15ba263c56a83bb08ce04fc57a8a890142290c4098e27120a3afc67b8cbb035e1afc3a484371fa212824c7c0b1015e02ac047898f160233ac4258a1d160a1fc445788ab12a2204c5848f0515b20f9c1638da311860a1a6d1c0af01560b2411382c6943b33ac425898f1602247446b8da30fb62bf2036c08d00d601b400d82df032101b6047806d143a063c1704d158dfe345228bc4bd0a2d368e09f80b1015e22bc455882b12b933ae4c78b0115ba119c047808d0f0e02444948f03125e36ec4798b090df22b847cc87b310561a6c34e856f031e287416f880b10aa2bf24c7c28915ba119c09f8af5131e33ac58288c515da1c144974ceb90e2119c09f8af5123a1e1c46b83bf0f762584781892f16121ecc48989171026107443f874b0939263e233813f15ea24743c38a890142023c0468091109a213c57e89811186233c5828aed0e820efc3008d0519f2263c7cc8ae1116e264434d869d1b2627342b7818f256e09aa4c7c4670e1607e46754521909e22120a2c287057d04fe09f8d8d160904fe0a28ae90a422b9432f898f015a02c43bb813f0122023458692bb1b5a1d0a09fc0ad131e02c40a28ae90a422b9432f87770df2023c04680911c0e1c947cc86051b3e04fa617c813185904fe6d1894f015a263c058814515d21484572865f0eee1c9449c813f0156024403785491e36139c88d4a07835212724a6cc2f0695148609f8b090a422b84478898f028a2ba405880ad129a2c345038b050cc2231c6e54a07929a2c3409f8b090a422b84478898f028a2ba405880ad140e2bb432788d31b971ddc56e86f91e4d281e503813f16121484570894d161a118421288f1028a2ba43a280a11486043c331849d120a2b440fd8ca70c02126c2c382f1210525362908ae11b46263c0a28ae9016202b44a68e07119a24d45828add0eee281c22d83630cc6316c56845218a4237e2503c14515d202b405583b107ae0f2c5688ad90cc6372a290c0ad131e02c40a28ae9140e2c1433087770df204fc58488ed0a42249a503c13f161223b4290898f028a2ba405880ad140e2bb43278c9f0eed4a7621a8d8586b60de2503cda3123a04fc46b895b10e22c244768521131e0514574874515120284047808d0122043c331875b15a20f5c4938f03211e1c5c387845908d236144c68f9913fa277434d8c5d253a281c48385870d8e018c8b781ad035234741a5529d931e368c3ad8c5d0d3604fc5848f0308b223b44828a07883a281c2094521a57e368c4ab8b05027e2c244a78b0d11da0514574898f011e023429088131e0a241456c841d253a2bb4469864f2332123495d924b0829148642592c3028a2ba428f880919861484327929d15d914864c781450a414b0e6d192bf12ae2c144a78b0d028a2ba4425898f012220a494e8aed0c9e4aec5508628a53b368c95f894f161a255c582813f161223b40a28ae915120284087866315a20f5c57e88d115ba119c734810b19764a741d0832118214afe6fc8da3027e24746c6895aa56b1adc35a8c309e0f1384783529d9512290c08583c522920e741b283671aa14a36170911990de202a6d1c13f161202c4056898f0ef6368c3928b0d11da1be488c4da3828a2ba46d1864f15da023404780911f32181405880ad131e1dec3a186632591263e0a28ae90da2263a91bc92b1c17075c31f4145827e2c246d08b0d11da051491b865b0cda2bb457285fd24de1334705526f8872443e36289069c17051491b865b15da17f46d08b0d027e2c246c68b0511da32d488781350e8a2a240508a431c1649bc4ba8c31131a26ec6c282031e062bf44278317160212841ea83bf15aa2b743ed8262a4df10dc47689051042207457c8d0d1601382e0a28da1161a3634582910f027e2c2447681350e8a028452189b51a7a080c91e83bf1c1548f621b890505e2128a266c6c3099a185a91bcda1161a3634582810f1c0d443e6d08b0d08d604fc58488ed221e24aa88fc0ad015601ac0b6816b018e03fa887cda1161a1c647035079877e0e826abca890142290c639c34124792ffe40e8347110128460708203039e428a4cbc82915f105166c6813f161205145088b0d17fe1be405880ad0ef61a944c788cd15ba381c2fe8ad10c2e31cc32084a70c32036c33d8da30c6a183c3a280a114862c1433b851f078a265c48389030b0a0bdc0348d5713e20d946cdd1d109ad2ffe5088b0d1c0e17f46cd4a1f88b235d2508c13f1612381c0a28da30bfa2b4431a860f016202b46c68677143e1be43bd8a1115f9287e61a8e0a94231a944c08e270c2e1f4c5ff421f918e12320a2ce0715a204fc584860f011e02340358091043e1ac47cc8a11028a2c144a68957161a2c0450f8add091a403c56c9079083a10945708415031e03f483dc8dd071541e623383bd120a204c40a8af919be45cc7f28ad4a01f0ef41ad8684943f05144638b04828b2b441eb8a11027e2c2410f86c30d621b1470385fd15a21d140508a431ade) (ReplayFast.packedGroup 6 0x4322576c8291d91020e48e808295d315749494ae594ea3fda571c3f71eb92b76478910295ab20f45714ad18f7e442a544c8f1210912d647b9002801b12d40064a5b8b963cda521c7cd1e8d265e05490708d9300f48a7464b91ea3c9a31cc8f51cd9145e327911c84f32304832422585d60892131c32d1f8904fe2e08516816308a48ec40af81964542056c06b002e005400c8a368157219440540a181d60332048c06b1995023e00b901e80df1aec7da406d97662ff44b88bc280d701bc572806d15f23804035408d84b21eb2035cd6f04c62c24048808f011a296c840806f15ca01b457c8add07660d6c03580af15d202b432e8aed014213046c086a525c20244047808d14b642040368af9045e1e9436440a18122023c0468a5b21022b741d98d8d160a04fc57a806b00de2b940578ae9015a197457687670bfa0d6c735806d15f22a2405880ab0142290c3d587a70a9608bc409899709ea0ddc69c8b010c7a10c435c90070e061d246ab8c1108c61282057c091011e023452d908115ba0ecc1ad8263161201bc572806d15f2139c9548c650f5502b652d8d8d07e22b44048808f011a420456e83b306b601b457c80af015603746d5822f0f560b242608b0d15a901ae6c68b0500de2b9405880ab0a9e01ac286827915d901ae6c6806d15f201bc5728c83016202ac2a884c11bf22b74048808f011a296c84083b30a9e0d6c05780ad00d646046d183f10c96059406780ff06f6006c11786389bf30244047808d14b6420456e83b315d22b541f78b0d223e4b02131c091011e023452d908100da2be4131843510261ea41178df915fa2b727dac9071c0f22d430b4df984c6204c6fc8ae900da2be43d4822f027e2bd435d8091011e023452d9081118e4b6c5824da380da2be40378ae50fda02bc055808f058e368c1434df980de2b940368cd315f1337e2738630961b0244047808d14b6420409f8af515120284521861b0c3e22f435c86bd20020dea52dca5b1b1a2c147da8a5b076201bc572806d15f202bc05582550fda0b22570c46d1eb1296e7038d6f15ba04fc57a8a5b16124b146fc4a5b9ade2b740368af914b64b8c5748cdf0982360435292e100da2be409f8af504aa1e9456a8919083a11145708d05236a2c346b98b00a5c7296c09f8af51ade2b740368af900de2b942738c83255218c433380cf15a238261008dbc94b701b457c806f14b5371600d824f1ca5368637f87509a1b10d457ec3b31b89260e067861e8d9335fc1bb410f883a42e2037c06d15f234340378da11c1204fc36492a9021e244a364cb011612098c40e881b027e36845868af50bba260c364410f9b1a2582037c08f01222bf46d08b0d1c1201bc28f84eb181e21bc09f88c3119e2c145768673021d353e0fc8d4ea5c338243d452dd8dfe1aac3a74521a4ee148296dc3cb086a4b6a712c04907a60a726d6caa908252bf657e8cdf80da2be470487a695fb01b457c8afd19be2c1257ec13f1b5a2bb428f806d15f2235c57e87d50f9e2c0496e87a111922c3408786730cf2389496a8aa925bf1ec440552dd80da2be43d68e0980da382457c52db9cc2241a7dac3d515a903ee00d80fa98cb3194318499780da265a704c81304c63ed2364c13f15ea23b48f28a890142290c70f8753124e30c401886c89a73098c5848e09160236042608d3904c62c240368af915aa1f241a488811062212c0368e9915f14b66554880a9c133604260806d15f220ec70487a69a7336042608091011e02348408d3915a218d430788d700da2be4418806d15f204fc3d387ad0fda0adc339911ea58b23b467c4263827e2bd41318ae90d76389c6fc51dd91e247728f0c0dd076e0de27fdc4252369399622c8dde9c3303dc64dc3e50719098e57e88c904c5260e09f8af50e0a381a131cb0d04c62b8447691e084c704fc5868e19130601b457c87d5015e02b4055808f011a024473288cf15da230c582810f0cf2098c56e81331ff60b240b1822f04aa033c84083b919353fee476808f011a02441f292c5120939964678b0d027e023404887411c4e04fc57a808f011a024435286ab18ba3e6270cc98300da2be4047808d0122139c6fd908111924b624c1c06d15f22b544c18afd1c322c143e48ffa99af119c923498395fa23444c18add027e2bd454480a1148623b47138ebf120a1afc3608cd7160240fc82f8e6499af01b466b8af89c3304fc57a88c1118a2c3457688c711da1c1470c52d99e0a2c3296bc8f11839279e114825a887f279c21f52d581ee18c2969c2df10154b464598794a59f04441cf52cd81ee0e3a539c435047a29ca964c6670c594b1e22d8d6ca58b10d4840406d80da2bf2961c49d09460c541a552bf81b649bc95dc8b50c313ac67588616a56f0d6c1cf527d886e352c539511b8f0608543cb50dda4fa214a850c41d071501b60368982a07f1754426887e9fa308bc3cb4ee186b63b8278dc01d01f5386e35d8e269b9708046724d5fa32246042a7406d80da2bf2675c2f105ee128a50ec5870b021d524c7c709214101b6468806c9303107411783888f67206469e406d95ba04fc57a8afd00da22cc4c0406d95fa230c56e813f00da1e1c3d9898f15aa0eec233891d160a28745808961069240fc24d4a1d95ba263c56a806d0f0e1ecc047808d01222874840823d238a357c85c4a1d943a)) (q (ReplayFast.packedGroup 6 0x6400a801715314e6e3558d8ea73312942ab53978f922cfa821cca708061a948215395858e0b141808356a72701ec2748628a72301dc0dc85f70eed16ee2dd8514a71f198c98d862ca71b093c1c6538b84ae4a043d652f78e4e4bda18cc85b05e30d4445542e7842a0c6417382f0a24347b48904db98e0a23b435d89071b7232da9c4c6b10d1d435645188950619268e34e869b030e159c03d42f184d6268c1214235886a23b411a849d1e0a34d41789257035243529c3c4471d9d4ab637292aca70b0f6c940538387ae0efc58953819a5a4ad49be537f883a107c6668b86a6fb245448986ed231d4dee1038483024207c29bcc2490f554dde2c6880ea6eb0d247ed5373848e0e229b8c91712264ad6420918e9f6f23dc89392b51f6e4dbe4268713124d3ede2388a8911ee3edc4c6842ea56b449c54488f7125632ec38a898d18224ad42174c8b88b6322a9b6c2db002d4dae3728fa4a6d31184200536784fa09c43fe536591421de29b1c41903ce064a9b0c91926bf11249aec44700f54d6e48b89130892328279fcca11e7d4d662338b68a6af25249aa8d2d088e397a61dcc3b07354d564a49266a6a70e249a8cdb7071d49ae4aa926aa69f0b7c116534d87aa2cda697c929197634ba957c2f7255d48c61799230a5430eec950534b832601ec0f3844726930b4c2095347984624629a2c3b1071a3d8a9a1c85910b60052646c67b1e1a32329a0c0eb25914cfe5f087c3167d311e5f387c3168901ae0358c468c1b01ac306527380d649ca93ac06b24e94a060359280a50f01ac943526580d64992935c06b24d5499e0359266a50701ac941400f80d6003a8c5c06b23154636035918ca31f01ac8c7472980d61ca2650c06b1941465e03591969da301ac768515f80d6457a680c06b1a0132ae0358caa891301ac244507580d641d2535c06b14d53d060358f409a5301ac6944f3b80d63cea7a6c06b1e993ce60358f38802f01ac00b401580d6005200cc06b0031397e0358e5e99b301ac66c4e5d80d6397273ac06b1ce93b4e0358ed29a5b01ac6964cc580d6331261fc06b187d31860358c6098db01ac636405380d6014a02ac06b00a901ee035807a987b01ac61e4c2380d6308a621c06b1885445620c841303ce445299ec7d910be142c3db533b97a218045fe533980d6023c00a8019002e01143db53379056203299ac06b0dba1b6403d5333860e097a998c3c9228d4cbe184838ea13f01ac00c909e9c7f01ac39b87391c7d49fe035825524fd4cb62338bf699170efc645528580d64a12995c3072653070c22a532786160c241c85325933626da711c74f052a388a991c45b19154c860358c231015222e0358449088e103403d8c3f0ace1a7a444c889111542b60358019215904ae063812a9daf07bc76b531f847a1e6298ec62d0c62197c276531b80d61b8c373807a960b22dc58253198db21a8298bc467125d4c4e45a930f8e0a30d297fcfd117fa23bc5e94fd191da23cc5e84df797ea23b45fb491180d64c043529303261e204c418882b1222308c41c81b703821bbc3758fd125fe106460c838f05be08bc12d91a507ca37dc9899317262a2fdc4798bcca62f2f3c4798bfaa62b22cc612531397562f245f48e5b164137de60c882b1062204c6fb88c9180137de45988cb0f2e2f245908df717754c1e0358015003241027e8c06b26024c3c61181c1122220ac4188813260e4c0c4598f5f170a2e3c46088c9071e30047e85311901e202419882e0a61f4c1c48a844526024c0c7af930d971e23245c3530b80d6005c00a801914454c1e9809303260d4c2649f8808a60f23dc7b88f8aa60b0cbc170530380d61b7c370918f1da14c06035926512254bfe03584451da2245c97ec1c107154bee03584e721261e9c3d58f0f0b3a0c2403d52f98b8212f42b852f780d6159c03d86d725eb060434e52f384923cf2793c1e51e4d4bc63bc889b0eed4bbe35192ed8822203a975c1b904154ba619b832f10154b9e0f792e49c6f1f0471b52e583ce1a72971c18708314b8616b880aa583162c2cb8808a553014415f49a3934626fa949c43724e30d1c24d52518872281c484524f8bb2133c29252159a7a26144c689c3153a478a645c8f1084a0d8c653855b15123d6420184010b0e068c69e8011043a322a0eac68f0d12075490a51d985960c328a8c1290125453e0f580cc9abf357c03582b900a5450e2dc90be874711b41b183a2a23f046c049510b83ca032c938510390d22d62864c2f906a942f613982c4a10b0c1c209507180d615bc2b38187031e01ec6238094a03f24ac4938689064616bc69750038fde19ac2a3500196960d8c5a44ff78df61d3a7e2c3b31ac13ed65c2823d16613c5678a8b2e9f0307ac2424f5d8d461a6c0db81909e8f01d437b4f37971220545c24f2781960642764cb4916222d2c736c3bd08b642f2700c06b002a450a6fccead17521ac45e34da38b72162c2fc4d8d88a61a8c34d81b70b321bda6b7c0dd079227826abc1bf08ad34e62fe88be999701ac00b8019002a2a0a641c54d0a9e164c2784c65866a023e035808e984f3ab44814b0986ea2c22566c28915990f3648e83cc81070db40414685877a1a12586c06b036601ea584c027249d27b605489ec960b22ec9284acd923a2b32580c0291f012be60148c26879b0db41e64af591e2) (q (ReplayFast.packedGroup 6 0x2fc45bf8b8316c62c545c58705078a4ae2a1ad43503c252741d282d5075a092c08c8b7f17062c5471a8b8ea93b07aca4e54a7881a43d4a4f84d92943189ca5054a59dc640ac6658015261628c401088f11ba152864669335127e5282a51d4a3171a2f745fc8b5f1652107c90054a3994e2e0c58a8b8b169610d490054a1a0564c249748697090a3e04a4d549f88a6349400e92e4a93b079ca4dc0cd012552266538b84a1eb16642798d1b09da1b74351801d21e95216465840d290a07bc349943911a6123aa42c40d0b3244d4a42854111a619340f592e9091d52162cc84f31a361b7431093aca86b122c4ae92b5866e4ad29d6c64d1e4e1a8a972c6a3036e43d60f38190881b1164a1a948521ea1e8c97493ad25ca1384973948f081a51c404b8a832912291a449d1230c591036a4792e918ba268c34e809705ae1034405830d112652563d8886ea91f2504a4753ada1ae111c224840b26ee01ea972d0f525d25214a1a8459292a4b940f79471275a136ca4c53ada5ca07bc9749495286a1164a3688090b964eb400c9491999652264769486a5cb43d49749485286a35a462e869b25ca025ca3687d301594bb6942838ea1eb52149768919088e112420690f500f54bb6a4a948925ce5214a4892e928e250d422c92ed09b252665238a83292f23b4a3a52ed9a364bb43505495a5ce5244974873727ed52469739485286a35a462e89a30d3a0b5c20689192922202c5238095012e332c22c949390963c0aa48d485291f268ca46c2d7127e202aa44d485286a1164229943713261a6ca44880912864eb42e58019291a203c2058918a91b1be4541947391da51caa45c7ef0fba21baa44c337181e0252a42d2e725d252142455487802a51daa42d2e7286a2504974869d1dea064403a9305101624fc2455483802a006454a87330e4a2a64148915a9deb3bd400a5479a8da51e427554119ad22a5404b939d0bfa130434d869d28da06442a0853f03621ddca08915aa9031a6c34e8d1b289a51fe2a0862ca8fb0de45a5547b971e2d841ae8378a8f301e49885477948e51d637c892aa8e724ac5235471802a170c4c9546fa8262ff20a8c151057d50ee5c58bfb28762d0aa34d469171951b62c684bb09d551ae5c68bfd28d32d145668b5ea8cf2dfc1e68b50a8cb42745245463a8422dfc61a8b149fc30d747f043a582ca0e940b64c87990e2962a30c09d0909517e4ae88ad0fed51767da8b4aa8b71d643ad88aca8b312e428a48e5a8aa22b4472895ca8af0f941c554558a7e164c2fa545387960ecc5ba5451877e2d9aa27c1b51e4d51360649430a89714fc2c984f2a89301dc03c8454a88f10d45ab46458c8a1452a22c33328870b64116544188fa11fc00b5435a86a4ba400b81ef25d24b9400b543f9e3a23d45c6543da82e24aaa1dcacd16b950e619b8808a86f07bc0f3869ea86b15b440493a90d3550ce08c8b86a86306cc0c840338b8600caa17c247045950b63ca8b8499cf0d74673542b845a23341425429967e2e1c7e78b58a84f0e241c783dd25d550960b4816b037203fa9dbcbd7170e4edc5ac5423975e17f45df542196fe17f45be5409a8122eaa98fcb3f263e2f821d6c22d075a2352a0fcbd7175a36e45de541d87ce4dcaa0dc3e7071150665fe8bc30e0a2f72a05d40b1775505e5eb8705177950565fb8bbf0e0a2f62a09cbc517be0a445da54118d76185aa07cbc10e0a2f6aa06c9611225502e3828bd4a8131aec5ea540787120e3c1f280fca80b16349445403889201eaa00c59309d54ffe04b88ed11f22474438851f10961b4449386f90d36159c2fb895b0ee94ff62bf9082a7f7061c0df8418a7e3247400c884b1cea4fbc16b807b266a4fc29fac077003200540db93f51c5e49d451153f58386070435293f5119a0e9c9d5838b238e42029fac48527ea4fe69d593f7919202b29fac1b700ee49d422c86a5003223b47138f031256204c42586f9101215c448e8077030e1a742469274a7e3061c46988c50d3a1cd4324864724be005484f93f127e7123420a53f1802a00fc20e9285037606fc840862d02ca0d6c54a91f724914fbe16e88cf0ace4fbc404859d27821a829f7c56705ae1cc49f78c4b13454fbe2b382d705be329439885c9031e268c04b8599097d4fb603d85671e714fae405882d1da64b8e94292e2a7d307ac0f2841aa7cf0ccc24653e583ca032c09953e397de1ac45e5427d84fa2fc29f0c42b171d4eae00b93aaa7bf20543cb53dd8896210c48a53dba7ae2fec1dc8871083a25846a083791f8a033c09b91310cc62caa9eccea30c614f5e36d9032a7ab22b4453832505f21f9c1aa4cc39e723b4c66153d39b02185c2ff8bb6a17b091c85e4d198be634629e8c7e724fd4f0e32f93c2a79f195494d53cd8caa4f1c07b862d0b32397c8c793cb84a20e427d4c1711f514f261ea8fe4a78f03dc90d53c592924e02413c0691456209a9e1c7d325f54f060c680aca77f26ac0bb53bd93ca4b0a9ddc201086a307496153b984ea0eba3abc75b0eae18a29dbcfd316454ed609083aea76715bc40453b1886a12729d7c20117bd4eb69d493aca56b0ca445650f792264ad487b53ad83de172c19b93ab802a006452353a98b9607bc19b8016a0ef07ec83b53a7915e229c1828354a74b270c4c253a3883a32329d0c56f26214e7e0dd820aa73b) (ReplayFast.packedGroup 6 0x5416125822d170e36ec13e54fda9d21be439394fd2865540ea7b85411e2a53d431694f90ada138ca4086f92a0653ee42d93ab29f64c2aa81c80b29fa4db4a7f82d12a0353c466554ff80f60b840778094a9fb03e4078807b2056291c51194fba87e3cb2a7cc69b29be1a82a7bcd1b0ff6215440454f589e2114c03b80790d3653ce3508f2b2003006c9884f15a002232442b8d25119a2fbc5648599226a13b429f94a702da232442b8d25266a40ac71a8ec90c4e251478f880b0d2e0b4417d82fd071e53c404980cd0202046c78a93b71716116c5ba54f1802a42b4985909f210253be51894ed884a403278ace411ec62e1c6b08f14a00340043f9853f0a82215c404880b0ace114c31694e9126a53ae4568325219153a634e9481161a0324a73d02b01255396a26838ea003215c68d88089c83390480054e388da2d9aa70c23d165d537e0f4944ca9bb23443fd83db00460a941d754db877e514c5a454d9971a11b45bb54d38a8214fc3ba54d188c22e12a64cd1b09da166434d54c788c22e32a50c23d16bd527e36d8d24a91b00540c84ec98da23492247cec916a905b624791bd02d9103637c86a282db05b4247840d0b3250d4a4687a30fa23e5499a88c125c95236206859902da50d4247913509e213b499a853f0fba4b9423e847f294e02b2a1ac7e30fde13b20b6c48f237a05b296fc32f06520c328dec4bb101e4ba460784110d4607bca1a4ef388fa1cdc00c43a596de0ee45ab435985ae203a0b6c48f081a16641ac933502da0e9471a8ef30faa4b92779c40d06b205b42cc83a51c6a123c27687e125ca4cd271ac7e70fe613b21d2c3a5081a0d6499a848f1c6a139c2fd87fc9c6b10342478359266a0e943fc85fb85ae4b7a1d2c40d06b21b6c24786271de61f3c27386d102da4cd436e923f0d4a2574a4685fb11aa015c23c820d074a2fc416b880f0ada38d49ce45fb91a617ec8de848ca91b0274a2a92b4a76302bc3264ef3881a166427687d90a7e150c89a816d06b24cd436d86270dba1b4491f848f0d4a257495a85fb11aa11e410683a505ae203c2b6939d275638d68ad8e35249117ee469848d03d607bc326416d881a0d6499a86db0c4e1b74368923f091e166422c847d08fe08340b687a309ce4bb49d887d50fce17ec46585191de6529c00a915b1c0242046658a8b007e52329d8c35902da139c9d888c90ff94ec62068359091e4bbc99a447b9dc22ca20b6c40d06b21b4424786dd08fe083423d847d266a1b6c313923f0b32116489a84ed0a8614fc465949f2942531ca6482b702da529c924915b2102332c92f83b704024ec2a64c8c90ff1531e17d830704a20e2c20c83f327ca48aaa4fd2ed293d529e39b886b1dc552863ec82d710ae20342b680aca93f11fc23e845905ae3bcc405886b002a456c700908119962a2ca46c43502ca5322977c2d71287215c4054359881a48fc24785991a4a349c3d1852f0fa61fb43f2894306b21b5c03d92e5a5d20b5c405880f0ada21ba1acc59925ca4ba4a6a8359291a15b4977549588221a8aa46d2e911aa1934445c1eb1c010d6623c835911161bdc77c81870d4610642b682df28834fd466552e58b3252cc37b90f592c2003a75ccc3f088e41d24a1c40d1a4a349c3f287ed0a861e8c91f848f0b32130446589430dae523403d494388fa0d644a1888b08f6531c1f790f4911730fc4458eb8a1eb11fc23d847d0d4a116437b8187037a1a8c6e4856d288200549ce8a950bfa527a247c40d25d2528487a848f118e121a87ac01f25ca296c0f78018891f1034a5092e921ea1b44a4a81ef1592123c2e594a391a61d0287ac40d247e528487a92e90f46166435284c11a4e14bc29f87d30fda1f94a6a94a30dae1b5403d94d111a6529ca5c8d8128cf519c5e254a7a94e534aa6ac6931012172c437523f8c4248faa4ad4a121ea4ba43d1840d2946189c36d9335090e4ba4a6994d50fce525424554d79c662dfaa6ac4590232296454f8adf171a2e2c5988b8f16960f3c11a54d3874e0e32a51c7a30b321304693923f0a5e1f4c3f687e52946534624781eb298b193446a54a38d4a234ca5794b312c25312a50c40d2942250e34989431011528620692e529421b44693923f0a7e4ba4a5154cf971637545ae54cd994e52b2a51c8cd090a078449b877c82cf11642428f81294607840b282bd02cd53269009248a943103497294a12991532e17e838ea993232c87a87a3081a166469387d30fda1f94a6386a508b21304a5f8b7d166a2ebc7e78b4ea98f24dca5994c5a6061bda972c01d0ade4b92a61c119171d530636b807aa97f36045de54bd976617f45e154bb8e4252cc37b5483812a520aa5ccb7d176a0f345a754b7871e0e241ee80fca96b0d748fb54b38382070c1c754b196fe042c58a54af823252b65be94210c2d529e4ad877d03c24bac2458333065e0ca4186845101d252961168094a93f185c5d78ba9290b2cd49ba8b18a8730f741c654358b96006287ac40d21ea1a4ca1c81ef286a122c4a18ac8a86b349400f8a5b003143d6a42840d0b3244d487a85410a8614fca4f86270db64cd426c94a7286a5292a55cb8d17ba2f0c5bb8d0517f95296a52949581360264a4e949520555296a52833709153bce16a8ef3002d529635292e9294950d699a86db0da21a943f787d90fe650d424354a98232)))))) (q (q (q (q (ReplayFast.packedGroup 6 0x1c94a0883a8927b0ea43d184c111962324610917528fa1fb427288cd1bb2504437c893d0d32239488180152a3e4d1403d5411984251f4272869d282224cc472880b2a9a01ecaa7d51f2919553603a81852a97025417055179f3a2bca9a2cbef17da4d1460494e929ea1aeca6654f597b22e0c5798a6d26462db29a2c41d037e03349a2810129d2362c0378bb8a9d32b9c5308baf16ce4c8c5be548397721aec5d254119842232c0b6894510da005400b9411199537666ec869aa8fb51b4a3c9515002d45d63f2885711ca51e2881c73729062a0a806d3a50481400622d8b729e03116c5b34c978c3606b430b454386c62dd21d4cf01293e0ea42a18fa31a36150429f8913192e258439391750d39325e780949f0a863e8c2298d1b0a82325c48985670e7224cca7445439e02527c1d494f52206400448c8913290210743ad86f90e4644c406794f9037e159c68d807b231e150c181830705fa40343fc947d264153ce2308b86a8fb212c63282bf076251ec49388b711ea51f2806cf01293e400448c94f52902244c3ad913129f2159c8c78723083a545ca798015002e4c2c840909f215a403451850019e02527c278845300ee01e4350900103215526a318ae32a8f2f145da8b7923462caaa31d46316c553d6780949f075253d44899481126a2582aa2c0c7008153d6a4f94f4aa87233c4648740a7730f6c9dc553b87e62b12a4cc6bb17ad50b60c8936d0b961a7a780cf011d9250b439394c90d3a150429f9174a85b0ea47809103285a1be439194990fee15040568ec92a2a114c056862d2a7653faaa0c3af11a953fea8a856711ca202c16894feaa2b2024198880ea9333c04881942d0e460ea476495152a2e1ffc2a084e329e6005400b930b27565264236953f91a22a42a79c86911ca202c16894ff0c5950b67808ec90d365204229514d970a307c5b751039d921c94a64869b0d3a150429f84530eee0774a404f0187524534a8b87f70a8250b478094f32206026c04c873510de55047908bef0df2535431680f12a7d550627186f92056535403d8bef0c5a03e4a9fcbf121a22d2c79b8f04a2070ea48a69517285a3c048818f251dde1d02881c3a9229a545c3fb942d1e02440c5f6553d970e192c5b85103aa2e1cc4056854129e6138c881862d266a1a4c168880ea2071cc405691030df20b44405953b909654e65f89537a87e249aa98c2d12a6e0252881c07b01ea03e407780cf251a234c7209102a51b005c9465103812a239479e822f27060dec88150bb901a02741704f0187524534a8b87f70f721504a16852f0a7e529ca7984e30e72130485d95310d4a4cd434995351e02332aa9ac86d1ead54c61d4914d2a2e1fdc2a0852f0a7e529ca16873929e6138c31695312a6a01eaa9bc26f045954d6a8f80acaa670ee41bc553181de02b4a97c86d2a43239404a50bbaa421a9431390bb2669548631680f101f201ec056886d20560252a79cd2509e2114c03b807929e550b61d4914d2a2e50b43fb8d8d09c6150426087b92a4e1a9431393352a4242ee1288023217554b6122822caa572e346dd8bfcaa53026443794fcaa4f1a6c2b6862d290253a4a92c09910dd50b61d4914d2a2e363426087b9285a1a943139335119a548485dc251071e0e3420e83b107ca548c5c68bdd16ee2ca422d90baaa47242448388f11e6d54865f78f01aa423c045c2881525a23742a90cb891baa2d6aa8fc86d2a3b0b44405551b8316024aa16c69d0d364534a8b83a90fee15046c684e30a8613043dc862d290253a458680c903ba07944038093048a233411682af055605ac186841d17da4e0ca328bef285a3cdca8c8af716de322c5f15519902a2faaa16c905116623c4a1655178fc23ba4a8a8d1b09da5324404931900ee21a40f4948ca29b0ea426087f92a2a545c313933511921fe43dc95190f62202c17e914caa2f0ea43ff87f90a82545446784e309821ee4a8b88c92a3218b407880f90f623c84815807aaa3351ac08c8b8528ba3cdc3ce551787521ffc3fc85412a2a138c31687b129d154567748d2509e2114c03c880f1f464db4988551384a20e22a88c95b0ef60774105550f87160adc1c755058e4e1c8c00b43a98752527ca828e350fe601dc2c694c90d423e8c7959343101154365c78b792a170d8c22d83feaa0b53dc2a083a9293e33c448c888f2a0a138c64b918f037e541e227950385fa4c82a54c119295253ee2338b629e2b10ac20348e5a6da202a1d4cf1511ca16646928627266a3b242768e350a7e1f64a7d80992a06541c34b880728660ea404980cd158a049c08d83f28753092c116838d07520a12a83d5070126062c351950983da0332a83c2d5101d540e4ae94c4a9f72574a62885b2686216400b8a47150628945118a8b151a53eca1f842507aa118492d54c59e1622b2472cf15298a38d43f9807700f2163427794c90d4253e47d18f2b00364d0c40682e10c5a02741a8945b11c953f60c0818b29cf539c03d54c59e2a53dc3ec852f0a8253f4a818fa308a618b4a62873511a9531634e81b31e4e5312a82c453101153f678a94f70fb21504a7a84e30c5a53e4469950329fa212c403888f2a0e1be4393950901e25414790550982322e345c78f1d124d541607c950500f5541e271869d29a62c3406480932a0a35c608c8b7f171a2e0c5c78f1d1ae1) (ReplayFast.packedGroup 6 0x2c2c5428b8f17ee1b245fe540fa5d61de292ecb89079a2d6a7cfcf9f171d418e5c68b830d762df20f2c1ed03c93bc6a078bfa83cb079434f40cba0c62ed201bcef10752032c0388151006e1e8ca3c4ef1a4ba0ea4065807109d2054401b87a31de251543f387cf01320a147788fa312ba513c42588072822062c1168092a4bb0ea4065807102a200dc3d1925d28f3521ca2a947929a72574a27548780e251e440588e529a650fca6b869d2a5218b4a7f930b08c2521aa94c75b0eb2513aa6bd54d1e820b44a4654d380e2239440593ab148e53fc19282d10c5a516c7a094a5830a1a72a3cc84b10b64c2c6dd93aaa4bb0ea4065807109d2054401b88d31de2515477887cf12ba4974a27d3d510154976425925ca8231a7437c9538a4bb2fc4888cdbb171a535c5c14ef18e4e1a74a7e81dd111e22443bd40cb875200dc3f2946d28f2202440788591f464db201bc15107521e8c01b80cb1de21f4c3ea8ee924ba13a42fb935328d650ec78e944f28221be4888544f9e3a3d9c08c8adf17062d2c5c78b63289e10d4233925aa4bb51b47d1947ca23336eca7d89289de30544065803707521e8c77887fd0c9213a40389119294a534c92e8740a9cf03d4316525da4ba191c00a862d2a2a03bca7f807b100e0cac18654d3a2321a7492e8015030a555292ed28d24b95296a9885f72aae5042a51c07b285b03d49c7541192b652943318774a233556c46a40718ada01c2778c3a909ce054426091192aa250442b68ef0a82305441d484e50982032c27387ed22325544aad80370f4650cc1c4838f07e603cc074807b268a0b44a08528da6da504288cc1510196256ca6951119e522c2ca2740cb91a250b488c803702a20ea43d1816d0ffa1924a1384e922221894065928d0066528a946c09b0132078c0f681e910de03340e294e681971a7434d856d2a52234c33c83e101964a3403a948c819709d41d780cb00823cf4472556197061c145bf51118c5a033ca7c856d2ab21a7437c88d317da44445c690d117f9444678e91112abe50f423083cb1695557e1e58b60a2233c7488894f3287944465c7911116c15566a94944ca85b23440a8895b223200dc1d487a302da1ff432484e92a62552c2fb9427285a189433194a50eba556400b8ccb002a4c2c84093ab08c227a45078a8b006a55761e58234aab3545434c81c52aab01ec168834d0619544698590d1275552964ad869d0ef606c4a88542d8c5a1dfc975815701d605241d793670085509e1ed8388a23300dc0a883a90f4613042a0853f09ce1f4c3f6955512b61dfc3ba87270e421c8ca1394b928ce17f437c8d8b0c3604040678bf10df254dc425880911ca1a6406690d114451926a3684eb28f22024407951500ee006ca16809b10dd00de0a89119083a0ea43d184c10f72512422880370fa61f542758649119e1ec440582fd00f606d434e86f9294a2e2c5a18bf3295746d45ba54a5814652aca27cf1d1e522a145c786c917ed19263d8880b05fa01ec07c838d00df4e3c1f94037a89244640a883a90f461e1c26087b900de1ff4275864908a2512420e88d52ab6513c0788c9b071a18b41d886470d3a3bd40da830f08aa0b8c17e880b109600dc5c58dbb17f500dea32952b01463c74a7a8905120e161c3608989186228a441180371e522e3c364cc8b16f100de01b80a30e8e496c36481db0a4a30448f28ba2a89f47fc8d094a48c931144a2495312a96192292ec09526891926a5288d501e24972037d44902a2256c88c83a90f4613042a0852f09ce1fb45f795592aa2556ca278bed0e621be4228841d294a192400a95150d3203340df80e908aa01bc17e8dc680df3d24a74953700de2f7aa27c69d289e1932aadc09b2a521cd434e555982a2534ea6995578e422352aa5d5310e4e54a434e55318ada1c8c34d54a5a8224db417e954aa823202c63294a510dd44664688451289205441d487a32822555c27587fd004653e40df80f10ada115417e95312231555e26084e72aab234caa8d55128dd554e8688b8aaaa350fca1e8461171a2e0c5be8db916fd5046228944902a2256c1d487a3282213ac3fe80230c4a53e40df80f70ada17dc8b2541188a21e8c0b685410a7e534c3bf87270e4606ec22a916505fa50e41ee880b029231941d7415182a2244c49a9410aa9f101ca85c40103a605e2a08c1511232244c34e869b036a163403d82fd12664c82965c05507e20afa8fdcbbd186a2c8a859cb832a162db278ad2cb167d367620390b3080524f60c0807a855723c478a415182a21ce41d4893d1192026404d87a30f0e13043dc91fb0d3a16340c081dd031653f403d8093100e0b8c4668933045a50ac15782ab0fda0c3427585f7083a11443bd838d01ee2fb45f7938329ea51945c380a311e22b7448289070b0e01a4515882326462dc2148cb51169e0a445aa493d8e7247ec34e858d10ae53f20a8c3a902da24f427481510e4a1a746ce8c21119a5044a97c015030a440ea8f807a9b3b1c944a78c6e82a30ea449e84e70f4605b488188c9119a232c6ec87fd1842258ca08801510da547ca7f880b128a098c3168a410d3219e46ce815101995046a979345a13e005c9858ccb24be00844f48a0f191545d66428a50a20724f4610945507521e8c42b880b22061a7449a93d4a207215c40588e52a9a553c7a0493d927a)) (q (ReplayFast.packedGroup 6 0x28c45418021144a20548054ddba65a2dca692c46716e10796a4c8bae825b00dc0b681e5025a1664313933518a34a1474692ec825b04b446f81e50c5a03c46928037025a31440b6957f2992230446293ff1e41349609688c303ca04b4330913101e203e40b6803718a24d2468d956c98a31e8c27488e1250d04b601b81e51a4a15043128f2b1a3653244c9812d2ada3e8c77488c92aee1d02096c1e51a4a150401b86251e56532437c8d1b1f46264c0b694870c9e04b439194dd25621c946db87ff2b0628e45488a99148e042c6288ddaa563079401b8d250a8218947958d1b2add3cae3d184e925d936de3ed94f69a4b079431680f9256205b401b8d251b6e03c4abd94c91a363e8c94480972a8536de3d184e90faa23446db92869a4b4ac40f2862d01e203e401b8cdd02da3cac69280790b1a3e8c34d86f927fe025454180972ad23c849d588ed27e2249a9ffc03703ca05b431680f9280a3492795cf2b0fee4d262718a37250a4d2403d52b183ca18b407880f9019e4a6c01b816d2af255f49ff87d90fb6346c27694c91f4605442c988d12aea2a2c51e8a39144a2a64548810b256155d63919575114645929ffc16d006e079466e957d0c5a55e407895811a361ffca648fa30e4a1c8cac18a3d1506008452393ff1011560e1238273288555f6316957901e24a6cabe95811a361fec02a94c91f461c8c51b8247002e0b64137835108260e0c15f55818c5a55fe07c957aaafb55e407c87f72af7138c692557981f23cae2748d25a50a3b3c03d41e5806e05b47958d2503ca349aabbc6470d3555ce117879c9e573cacab95575802e09ec16c87b106713cae01b816d1e5655aaab9c03702da3cacab75571831a1c9c34f556f932655b69448a36aad71ec44045443a886005aab4c85727d9556694480972865527e39194339012545443750bb881e203a0f2c7a309ca4a140f24f2b8b1a114c94287a303cb104c20a92ed05ae2c3201bc0370c920794a4f865391b2244a0f2c0371186194a096c1e50259194eab480372ab21924ab290bb0fde50d468d807700f21664a9386530d361a847d18f2b0e82006c04e88592ad53c8e04e8f22a17755a401b95590c925594a198d1b09da01dc03c85992a4e194c34d86a11f463c947958741003642eaab5c2e11019549ea7c862ca86700dc3fa95652ad250cc01b95592a4e189c99a88e12ace0c1c1c55527aab2138c01b85410c5a03e403d80f12ad21924ab29527118a3c84792902aaad300dcaac86491d92198489895690fba55aaab4c0372ab2198489886491d9255a43f7956aaad300dcaac86612262192476495692ad7346ca7c5569aaca192401b8bf1287e556427186611d92549c37c88c71e51556601b864909de1f743f784531a4a55946e74649806e556432488d927ad556601b87a32aca1924aac86272ace1f8c36887eb0fa22d64a6183cd170d559e470838caab3556401b87eb0fa21f8cab29428aab300dc3e887e32aca55646e7d51500e2373aaacc0372aca1e8c3f187d10fd21924274856d0bee237c46288d911c218b494d838901f2556422a91650d3a0bf4792880a8c9300dc3f487d10fc655946938648aacb230401b4abd97c22cfc55e8b58aac720542ad555b88b62dc2a66c3a9175952fea418bc2a9332fd435d8bd8875352645f7414d871e0e241f480fc806f0ea401b814d0db6349c3e987ed0fca52fc36a94330daa43d2a5fc3a9006e053436d8d270fa6130446586db0d4a0a465de8d811759053614883a9029a00dc3e98d270f461f3c3ea86a5297e1b443ea86a5119e48fc78e8d9511a24d4a148c8c9029b0a4401b83a90f4605343f287e71a4e189ca6655579716329c5fc54cd8da21a94a669555823251f45c654cd8d4a0e3c20e8bef29773c74483523f971a2ff45e18bdd1f5723d47d5414d852200dc35283a90f46053469387fd0c4e4cd491f947d17dd48fe0119411287e0e3c17e880b1b2a212ca95414d8d4a1e8c26084e70fda38bc29f852f247e1664352895b297e52ec0a6864d0382031c37b80fd02921df2a5fd46b28fb3c744838425171e471c5a5414d8a7e14bc91f85992976193446994b3071a1bdc1f9814d0ef938bea669528852300dc1d48e2f0522189c35287a317de51f4a5f5551920e109469a8b4aa8fb1074a3e54bf871e52b6a3e948d884a10d45a542918b321e8c26086f711961a94a5695291baa52cc1484e2f806e0ea43688d2711961f94a468bf91c5e2e2aa46c6d10d4a1304a469529119a3024a5f94e8aa532ecc6c08bc2a9ff329c5c454ab81264d12a46c6a5083a2fbca3ec90727b723c45c341518e421a6a01bc3a9006e52343e787d502a22d0c5f98b8b1232107446894aa82a352341d487d50f9e054401b8913123253fc4b08919083a51f4274918f27b6234492e95512a522cc2aa8c3cd165a11849e453db971e2fdc5b0835d27b654364688b78a8fb3ba4a3688d128fa2024407872710960b2c34f816f2a1a36ec5988b892a532d8c23393c8a91b0ea40a88037123253fca9487e70c9213a45f88b87122624644b0954b00e2434437c869d036a523403d82d1264254e64258dbaaa53244c48c94ff0ffa255478f858d231e50caa7fc7d30fda13943f2918f28532fc492e94f32851535e2308b7aa90f198c94d54798352128aa08d41117f55156067838ea823) (ReplayFast.packedGroup 6 0x6dc0c881dd119e303c6db884b0a821b44468911128211506a2584f31b1a15044ad877c82db04b40b69555266a1f74aaa812d06b24cd23e8c12d02da35c432487d30bf604b42cc86a5098251b435181b71b96233c71746498fa21924096859909e255bc61f957b0fa21924229812d0b3213c42fd956f0d461b8400e95790322026ca1987d10c92114c096859909e255bc61f8c2b05fa54a2abcc7d10c92114c096956f06b230faab7c7d1025a1a942609579119655bc7175579825a16643e8864909e217ec6c686d708a61a8c00e84f30a82512cab78191013607743be8f1f286555d62298358aa5710d45ae4649aaf204b4aba8c3f2a561924abdcc0f18560bf462c5579aa56192400e812d2aea1b8425d85fb0d46064404d94330fa204b4aba952b0c921e8c61f8aed18560bf448a557788c23e7aabad52b0fa204b43529575119613047175575aa56192425d85fb0d46007409681b70322026ca19952b0c9212ec2fd86a3003a04b40db819103ba1f442cc86f700f6136c3d186a509822bb46078c2b11220bf43be8e2f0b3206dc37b86a50cb64a2c5f7838f28f955be3e89555825a16640b6956f2aaa1bdaab7c6d7275a01eaab3d285029954ae096859902da54ac03d9555830e49d2a95c12d02da4eb2a1ad46d06b1372e1ac807a8fbf2f045758aab14ca2e944bf8b508fa31f7c46085fb025a372c36e87d1006e007425d86a3032244d604d94328fa304b40b687d09b971f7c3f187ef1a3604b42cc87f1286a1b4436d93350c4e1a94615835905fa0bec1c795548fbf04b42cc816d1b961f7c3fb84d92a551f7e89a87df2acb215c607552b806e54ac99a549f84de54b29d6c7dd06b144d609693350dba18842fd8599293e372c89a87df09760d649d6552baa560d62a9bc04500821932a95c69724e9527e09686db0da24cd435287df0976303c1ac884b2a564444abb546f884a2e3a3efc12d02da1f7a6e5c12d02da35c627087df806e1f463e89335101e1f7634b91768fa30b5c99a45fb8bf62314a3745fb8fa21ce439b812d0d2616643ee87df0bf613c23efc12d0b3251bc3e887dd0e721cdc34987a30bf63e523eec7d1025a4cd439c873702da1a5434991772aca54d400c47d19ae251bc09685990fbe1b5436d8f230fa21f723efcd7128de04b42cc87d1293e3c8c3ef87dd89e61f74a6a47dfa93e04b499a953709b251bcab387df00ae189c3108d710df2303c615803310960b5c3a081ed03c605948888bf717be2e8c6e58b2aaacf527c09693351ae23c94ab35537825a1a540b69536aacf04b43498c0f101a0b5c01b549f8fa204b43498ec92a2a53923e8cd7128de04b434987d1293e3c944045537a2ee00daa4fd46f0fa235c40968693293d35c6a3788c1118a04b4a3787e30b321fbc27986d10db64cd431387f1286a303c615884b05ae0becab38d70a9ef329c5c1546faade007c09686930b3213046078c2b0066545442594e52a86006439c94f728de4c4403a82fd0dee54a4a19953709e61f84a57c6a5098243d687a94aeaa6f258464055299e3e2452a37c7390df21a9416b8c3f28de1624a9454f7aade04b434995150066006439c8c0f29ee1ec4a1954f7aade04b434995150066006439c86db18564cd417d82d709b213843138c0f10961be435294f72aea54dc0118f1d1e5255de6538b8eaaeb51f4a9bd53717f955be096859902da1a5493a8036aadb19849b255438e621cd400c54e58e461c9c00c549b96da1aec5b351ffa3fe53929b2d3650eed522e2c38904825b04b425d8652a7e3116c5c2535d923213749ae528d88ce2dd2767ccf716dd301e1df8c068ca73e8c03885fbaa2a0062096c5fb006e3b3c0968c5d0d361a744d1818d081e0c1c460858d286a15b401b865327e24a32329c58d286a15b404a948b101504b62fd86531d9e00dca6e949b02da00dc096869908a6346c2a0862d037e45e2a4dc16d006e17ec09687e929ba51b434c841b05ae237c8bc81bf19553b3e01b816d29363b3c4d1548b90de522c3e88d1aa93705b401b8e890bf6550c4c99405918628da2fdc5fb006e05b4a4d956f006e05b47449404a7ff55a49f693ff275550162fd949b006e05b448c956d280955bea6e858d2a13537434c8de308360b5c16e807b037e28dca849470aadb528451b54058df2550ca02556ba866550e34c8414a9bb42ec35054a18e72063c6249470a93700dc4d182d70d3a063434d856d0bf605b42098c5d060e28dc7a68f3d002d28e655d8bd7079611ac4c68ae513ba07fc96145fb806e05b477485e30bf636dc51c82df002e063420d4db78fb236da51cc03702da28e43d88919270e2024224858d00f53a362238918947317ec51c87e11a3655aa51cc8c90bf600dc096816d09821ee43ff854114721be43d8940510161634229869905ae01ec31681bf082928e662e8e8c8bf700dc0b685fb0f623d322fdc0370bc6234446487d30faa015c3e78ee9025a17ec86b8913281a111c22483ef134601ec37c875b0ec21c8439384e928e2497c9ce8dc9152a468c51c45fb806e178c46888c91dd205b42fd86f9280a163434c841508360bf403d81bf294207b4a4d54a18df252669d5925f1b9a332aa02c9931012291c54193ff909616222fdc0370bf6268a9f8d44304f6005a9a4c2d304594ac615283389e5752845a24e8d9476))) (q (q (ReplayFast.packedGroup 6 0x1b544aa90f68fbb116469294f3088a4a3c658818f030e331466e8c3f0db60bec3ee4967879e20945138a291312037c829896706f556ae219849cab530774ad3c1b104155696318866707f1568e368926082ab324c2f9865f0da249849b2889503ba06c401b820b0a92055431555a18c2a0dfaa39c3cf185d4e2e03c938aa70b4e14a24942694c70f541eb8b0e875751cc5fd83ab2b0620c453187ad171e08bcab58d3f16c1566e0788630aad7566cad0547397da560c1d588310f5a08bcab5947304aa2d64ac9cd3f170d51ceac183ab10621eb4a39956b2b25568612b8c3f21ad564e41895932b362aa4405959f909656766dd8b86ab370c1c418824f231e159c9885599987e2462acbcdbb16f9564e48c90750daa2582ac8cb7327922cbaab5c3ab1062298aa39c3ab2b0620ec53194730f5a095c1278c3f2622435c2b3918ea8e70eacac1883b0f5a51cc4899075060e30fa1d5c3ab17e1457e36286c31a793a6639086570c990eae1d58bec9817199c6054dd784aa457c3d643ab9bae3a64ac8956b0756564a08ec11d0081564ea1f8bef11a6560c6dd958f21a21eb412b884b1012159c03d824f2aea1be4492943d2982529451b55919d3255ac1d595832b221fb4ac98b86ab2b03cc1c85593a87e2fbcac9953d0b6a24945b8884b06c62bd4aca8813232e20d4713819b2a822fac4278b3f175a0f0c361921915c956561b195750f5a202c404907d04ae093c16580b10ace1074204809500f605bc07680cd071604041d88fcaab27307c5b855919d3255ac1d595830ffa2e1c5f782550f5a563e409855aab17204c78254b7879a2d6274cd56b170e50fc2308e9906ba2d6283fc1b70d4530be8ee8c2f18e93a665ac907f17dd375eab58b8687572fc45f695831d3220a43d682572ad6093c3f38dd7170e095c414824f2622159c03d856f287e1184a5b892b10961be440580b12a9a025434e80ed038603341d5838a9baf2354988856f0ace01ec5c38dd7165e28941b1846d030a03b40668101023e3d241ce4dd787aa4c442b3807b0ade2e1c5b88a371f9606140768dd6aa8303e4aa050ed835a43b274cd56b10521f9cac18b871d32562aac6c42b06ba1002ac5c461296d3a664258e98ab1307ec61955878da2521aac2d4871645560e3cf8648aad7298c3d08833232e560c409956b17e22fbc0c3881311da3a04ac05583830e4a14a5995819dba1062abfc805083155f6abc86f9134555e6abc957b9a4a24aaab5c6a52ad62ff48dd8b60aad7389c5f755098d2a191c31454af85fe104a946d28d17f5524699a869ca8e351c462e53ad88fa11fc0564a63806e298c3d68dcb1d7251ccaba93ad187e435c224807b0ace264caac53ad860e4b949d690d6a8e71f9c44792d89d733ae4489523b88f211dc00b4dcb99ba095c61f4a63806e372c91d8a632aea291ca5780332a124ba40f793aaa7eb4a1420a523ba5120b7cab785670ada202c126807b10de061c9748de294c7372c01b8a630f5a095412b824f005e55d491d86f9006650cc2b386930d324a1493c8ed7082a51c4665845928e548eeaba94af2476268caac809701260254a6093350ace4fd437b4a639b96298c01994330ade542422c92e903de005ca485509806650cc2b786930ace5424ab54a6394c655e64768beea47755d4a5795591506159c2b682df247608b2531cbef006e372c3d69575295e556453185670ada0b7c91dc24d1016268c03d886f25d248eaa57c18f27fe317435192e525d2159c2b6807b295e0052531c0372aea28ec04b809510de202c16b8a63134555d62b784bf10121724a19556fa5120b7c116856d10160cd44375541a66a18c2a94c505097d51de34e869b030e158c03d53ff831e31748bb84150d464cd4a6081c30b1e1bda60bcc17012d15163bd85450ef1372e6e58bf08a832aa42a082589b97372c8ea87e7006e54a43d68257049e0a049ff81ef03da1cd476b83812a814ffe37c91d5286a332c00c801511da51dc22c93ff2aab061c2218414aa534754a1a8e171016203c42586992a5207bc20d55298df2534e2c48ccaa95f07aca57509f802a427a6e5c7e5006e372c3d68257049e534ca94818d13461a8c46a856708f249d2a94d1d5286a332c9ce8019134653049fa915b0e0a4ffaa69c8d329a62fbaa57c1c10199372e8ea94350fce00dc6e587aca823212c8154dcb9552202c407884b296e11642b38aa9295e0634a08869d1b9648ec37b51d590b64752a69c9a329821a94a1a878711da240c48382f7083a49e4a94818d0d4610642b388070bea534aa94c8ed29824cd43528871003200548ad925f27ea283c01a903b1d7e1bdc9f685731096208c7818a2708e62632a60c6d3298152de7818beea95f2aa400b9085a10a0962a1ac56d10b22022a08c18d0a824bda91ac6d10c5143d6314863101ee19e27a3c25725d938be8bb93349b971a7420b8307266936de03c8f469ae31c1454647dda96652da3e8ccb515c917ee18384568a830c1c20b40378c92230c32488c9006d04b600c818d0d4500de324812d006e1b6c2cc85fb09e61f843ec86d50a82233ca5745fb825a00dc36d86d50c92150446786a509821f3c3ea90f48a8304b401b86db187e55d40968037187e1b6c32487d3286905b65d18bdf246a2fda01bc6490bf604b42cc87d102da00dc00e84bb0d46) (ReplayFast.packedGroup 6 0x5814309960eac27024c0c8869cac23091416a830cac1f1be46b4951d146e40acb06c84b29e63c0aa8ec69d2a62062c00a93432a3958163529604ac17012c29556099446375451d56078ade2ac2b02c6132c072fbcaf6cca7170d571e6538b7cab63329c51146138df2184c4178bef1026571aa96c1bb0ef5184e37c83ab018e57e43098be711da56c4140958116ae34d43528c5d0d3a1a6ca968a30ab630eac3098be711da031c37c95b116ae57b4b00d4091a6957ce2b39288abdb2f9c47695f91a6a1a9462e869d2a6228c40c695ecab632f9c47686f92bf25604ad894092816241c20e89a32be60b7c16e8a31031e1a8c652914f2bff159c0e0807a8c271be4afc80c70c260a04ac08bef16b223b469a86a518ba1a7434d8a372a5b06342b695ec8c27031c3f987b92a5a2e6c5d68bef0752134462b89070c2e187c20e80cf0c2608bcafec375071e2d62afdca950d762a328a7d3ff229e0052afcc56f286a475409655f780ee4fb2afac07b250a07041c852fda5fa01eaaf9d2e3254e104c2b3845925122034a498a82abdf061c351545f8bea517aae0d2e30ace203a971d2e300f554b637c80c70fe64ecc5d68b9b17de23b426882d706a630acae08c5d146e40aca96884b04e2349478155c185ae30ac352861711725702af6d1d5002d57066ca830d254e08bc12292b3147956c601b95b12b7f17c4adf55b1ab620ad415d9286ab0311041a99580ab634a149d9958185ae094418655298ab62e2aa54d2852b014ecea6089a2818f031c5f64a8b9e9a4ecc545547f831e4ffc652841b0e6a0b7400a473f91da08d42f0c4690e7d07de0348c31141630442f081f69e4723b41fac45912550a6e23c8477213d031e1d580c717c10a0699a89a282ab15bca9440c787561fec14d95a102aa1b6c4158cf1006e2464af2862921fa18c44aa866707f206fc1fa92430d3a468403d801b018e1d04791844725ce0a041d794a882ab0eac3fd829b0f720554409882f1da6259c59f8bef14e62d624b3d3352a8203e4a3f415582aa0eac3fd829b2b4200dc4b38b3f17de23b4ad8811916b22e1c11e83cf12561164752843521ff43fc1bf55b197de23b4495845924b653ca752c6a5266a241c16b8ea4a4b74a1450c4967806e0eac91a87fa82ab0eac3fd829b2b421be40aa94170ca2259c417933529222c34316496787561fec14d8bef11da1be40aa8bd7167e0f544b38b8729e6109492d496787561fec14d95a117de1ee459f95cf07aa23b437c815517ae29d455d8afb12ce116423495c91432485c9428b58ab4320b42b385ef09c61b642cf5431814a029c250531f8d3a35a4acd863129fa50c2796c4a1250a116450c4967806e0eac3fd829b0df20554494884b12ce35c46b48c5d134640ac51d8235150535c6970933492cf1be494289671ad231744d190fd205635c4ae04967a66a0b5caf6880c82ab197c3688c9324c24d94a988d69112a223c0d881dd006e055410588e50c5603ac022429b87561fec43887b905362bec55d8a75167e2f845d68f2d11f220ac01b95eb2b6e2f5cad0892b116622d447a8f7b170e57bc5ac823d079e471498f8e6109960bdc4b355a188b21f7408c9403170d3cb65d68a7515762bec28f887117de23b47968573105a159c2f780370b3e574c3528bd71c3e386c493892b20765682796cbef175a1ee479655a190420c8cad84f2d91da0f547968b871256116450c841d250a3aa44838b59249a08f4ad0879895b34d7c56c55f1802a42b2af7c82b231e57944888c3f111e0b5c99b95ed8d2e1062af5c82b0ace17bc36f859eabd3159caf3c5ef0b3d500e50c9387280557968c78918abc70dfc06e8202abc3280c2f055df91421522aedc0c9071d286620a8413030e570a14dc3ab0ff6147c43887b90df256ec50c95b7167e2eb45eb83d52bba2e1c47a870b14ea2aec57d86f92bb636ec14d8d2f04764162aeec82b2b720b5c223943524f24f0420c55db88b25754a79429b8e1634bc494833d20b20c848f784a11fb608cc14d8749009a25e44bd8f9b1ef230c2aead3872b71457647a915cab974e1c61f4a19ab760eac3fd851f10e21ee457d8abb14ea2cfc5d68bef11da28645eb83a9282e386c384870b120e207c41095cb2baa575c1e195d991a62dc2aebd0591e060c5418f8296abab08cc3c9861f0c2e06ac6ae55cb95762bec4c695cb15c928661ea8a18aba720b401b95be94331d144768bad14ea2aec57d851f10e21ee433d926f2b9e574c31a88d316e234947818cbb2bae0214760871b1176575450c55d791da44bc4289219145e22ecaead0531861574eae78bad11da49bc53a8abb15f62ef438b87190bfa574461895ad136e27d419e846909423c0c1018321053604f409d861b1f1a027aae8cbad09a61b0c14855cf904210dc75455cd91a62e92ae5ca03034e17843aa55c991da1c243858c1118621b0421c8906ab8f389c35289a2ab8b161c3ca55c385ae01eaae0c2d7205630ac54c55bf905a159c369859e940f10e45038906ab7b234c5b355bb87562f82adccc3f134556de36a95b592aa33c2ad9c46912510dbe2b3859e86870d0c1b7510f887a443aad8c0691862282c60885e100621d4a91ac65f246936be3dc84c11b5e1922ad7c2fb13cd1cfe937873eab5b1c646088c3121ef1b148f48906a0a7134c40f8794944f)) (q (ReplayFast.packedGroup 6 0x58ae61a8b78a57f1b1495f5625845e3982b0ec3730f31442e0348a15942a1b2a29fc0c7075614fc8858be0aba3206cad6c6bf1c4d442e3dc8beb17de2f5c88588ed102a573c713892723ca24ac35f86c1109e11ac572510b97ae2fbc53a8abb15f62054ae78e270e8e1afc43f884f2b9114fe063895b07561fdc885961d0cbe1b44ac391310c5203e429f9164a2171d1406383ab0fee147c3dc910b0e422fac5f08bef2ba256b2885c0c70756442cb0ecbeb17c22fbc5ac88ed1839442e3a280c712b60eac3fb851f0ff21ee45f58be117de2eb44768dd10d4a1b0cad6961d221556b64768815175a29d455d8afb177a17f465a95cf1d5245ac43f8887109e1244ad6892aac3b317432b96250d3a58740c39285280d58a60dc81bb0715442e32b85450eea14d474c910b0d39589e58a8ca7165158961288247298251dc62e8a36ac3b1b4c2f68774a17f22b485f880cac3734d4352862aac2b199c94d55fd905a57caafbc25b04525702063c0c717e1577648b889512310da60038369042e553aadbc40708be05e2aa9c2d7083154b644b952d1989542617e8c3ca9530b3c209545b8db633c27fec5fd16cd34ce00c915a95b33b4c42d8f568fbb3ff445f422392f6582a063c2230fba031ca2d8ad92aa5031e3ee8223018e0eaca2d8d332c362b664158037277a2b6403b807906de22449f653bd987e1a4c1ac4d338fe64ef45cd8ea514ea2bec415803711f221c43dc8cdd29522d645eb9509116e34cc5d689190c6210746bcc3cb1d4534ce4598d791a65550e1e593d89a67315c6988c710d7a34caa84c82b006e24ac22c94030ace167c4508912a95320ac4aa95d328ff4d7c48d53bd90561a9461f86db0d260d649de892710962ac2a2dc7dd0446577475253bd91ea2dec62b8b7c8fbb2fb41d58223018e1f745f05187883e0f2c24d512d905600dc36d869d0d3624646b489130c62159c4478b0d29fa111ca2647dd8fe620ac01b87dd2b6e505a825cb7f06ba2d4275dcb8306ba2d523eec6f910561f7436d869d0d3618a431885670caa57941fc47dd8df218d44158abb14ea2e6c5d684d11d762f5c38487dd11721e0430d86170d4a1d1c34d8e370ace1404af289f5225a2d623eec70b0e12134437c95dd170e23d453a8abb15f620ac43892b31a620bd48c389290fba431c5ac9007046e412a8c3c8f515762bec37c884b124a34bc187831d230e35a434e869b0ace15b4a7e80aca30f08bc35286170c3e22f40678401083a57f2853c16f1fc13aee36a89550911088e5f683ab04462f82752d0d1170d356e4698f288447088cb0e4a39a1a22d2a324c6d10c5218c407c8ed300f64c7c1a9945a84472fbc75d86492c4a57dc11180c7051221c4476892712560c8ca8b8d5b14ea2d645de8bd71a4a45647f58e1f21c20e4c21a83cb08d630c44ca8a3913be16cc9dd90a69ab723b4493884b125611647528f4d28fe28dc2b78d691ab6550a324d5f7018e1fcc1d595812c2a52a499a856726321924a8490f49d7757dc11183ab018e574ca548bef0fe61b4432487450c1e0a24438867b11da249c49583230c52193c3318afb157629d45ac8bbd164645641e88d351e0a161c84193bd1d7622f465a46498c92346c8c38ed2a9535604a545625818e1fcc5cd53bd91da10d49de54a9a66a496c971807b08225504a548648abef2fb411183ab018e1fcc43887b92bee2bec53a8b9b17c22eb45f78b5911da4564887892712560c8cb108d3d12d22144b11c5b30b5238dab10cd65117213329decd3508d6420c04581a92779587e1b9861aabef57dcb0ed43f044653cc495561ba1a22e12ae9c5f12ba557de5f780c72b02088c47689271256212c22c95f724b5586640991dcac2f1afc40f8e26ac2b5604140422384462fb297ac897105e4bd47694d5d8c3e185c06f8d5cab0320bcac054a5840e5132309c4412a2510b6410842d1d51088e1118ed3105e225c44a88130c2650fc37c83ab018e1fcca52933529221a6cb09c1b32c1f346c31854a58df24bd45f7960f12054bd6a608d958ef606c434e42238c261be41d58d95080a088c97a9335294a524297ac2230c26365437c92f4a94b1a6c2b3807b03020614a088a30a5eb0eac5f3840525ea5226a049488a5eb00dcadf94c100f64bd4a528a308447365401b86f92c0a088c5f75605a66a524434d8567161a18c2a56c20900f5088e3098d9504465814a56960fa8be2f5ab06d1591a79581620280370df256fca60807b294a1be451b92f5a5ea5042111cd950c2650fc06382232a3b2e1c5eb8ca728bf1aec5d65411a86a504400b53a1838252cc15b838a880b007c9d04223806e1be4adf94c100f62e1ca5286f9298235a401b95bf00f61fcc1118a37080a223c44887750ef6082433b4405a86a091c3f988e5040a4d9433b80f31935088e0cd94c11ad20544a98869d25ee05bc230855b084a573c6dd881f080a100c425831d04460b3447289db141e27a44c4541190b623926cacbef0df2184c6ca8037018e504434e945f2a3a0324318551d9ad20d4c03a961308a25842a2fc0792c1a4c7aa08c61326871a94af64d958c261be4a088bef1b6e35a4063835300f20eac3f98d950d3a1a6c0c5856d2686517a6cad43f1b2a418cafd9539205536566ca96112b61504630986f92c0a583c5c68d692a3a36eca088a82ac1f) (q (ReplayFast.packedGroup 6 0x279e15787fb2b42279c6d7c96700f5279e05782af10ae43344f34a27ab622a0a4f3c8cd10160bec9a942af815e40fc51388571b5e232c416882f1da6225c44c881313ce1fcc9d08db317de592c20e950f003e1464a538247071e4a04a7c81b3055e2014b1d550faa1e03b4a7c856f25e9576e07994569b6736cc76953a18886496c4a093a11345279e057903f144e36bc40989e72bb5592e484890511e2418ab1dc69d0e72250419c8016abb72fbcb0195bb8ab6418a9b4c6a52c05279e416882f1da6110c0c392e3199a279c940838f01e60fca827c739128936be6d78a27015e40fc42b904f26d201dc03a8405101656ecaa5d2f501da552aaddd4110e7253f434e554b80ea0b84aa680950d3a1be439980cd02022fbcaa58d8b1759552ea5f947b994e2dfa9b4d04f1b5e289c057947b2ad240fc42b902b04a250d440588092a3e0bf49b4547b815e215c01b8daf0ff657a403d902b209e289c81f943510162024a8f82fd05f64da62b792f52bb6005439c869ca60f250446684110d394bd65418a232bf6329a827cdaf015e215c827807700ea061c92d92e3189211fc40482df28e215bc51b504f815e55a4ac0904ea46b0fcc1c5504f9b5e00dc3fd95e900f602bc42b82d727d536be0578daf207f252474c4daf944e02bc6d787fb1b3236ce0e193a08ceb047c02045498cea15226d7c7f3144e02bc6db88571b3207040e1880b13ce0e3a6cccdb72ad1289e0578725129e574c97a894f10ae1c9446688cb128a289c98492e9101615bc208869d0d4a53046cc82d72b8e2eca208d4fd082212126ccc2cb08b2289c35294c105fa0b5c17d838f019e186445a88bd0bfa508420084251785357607a92c898ff205c69e8e1306f63e6c3c9861a95470b5cb238c2b148d14fe06b8af88a6b205c6ae40af815e2fc2297cb8f083e51ea1d6c1cb04050eaea7c8630815f02bcadd4315917a39aa057c0af17d9055661186e1018f310c48b40af8f7214bc5ac93071646031c5f583ab0fee14fc05781551026308c0cd83ad0a6a2eb463f83151166249c37c94170d3a1944b1843158f7222046d78aa321fa0c549b44c7f8a7e031c05787b907561fdc28f852f260e05545ac8b2317d60eb44098bd7207e14d45d68c2303362aec57d884f154622cc45c878118fe2ef4328862d037e58ea63fd27b1b3231fa551cb590f722f5c81f8a75157630946d78795047e43f4318941707f21a748d08741038e3d2c5518ae48a6b2f5c1e88beb14ea2aec57d80dd1c2614d4aa58b86875b308c0cd8b59164629d455d8afb102623e433d87451b662eb432f9131246a0fe40df81b901de130426c8c930d42413c3ce8a370e42201411783ad1bc536ce1e880dd142a22e445d8db2942b30943ca823f142958c61fc862caa97310cb1d4a1589a62be40348a15189d055641c8c3e815f00dc983852f0a7e0eac06387f70a3e1fe41448b5916460f440aa80af177a5034b189235175a32a42fe9361170e0d747c9878d1b5502be1d580c70ff20a243fb851f0a7e4c1c2978b5902aa02ba29ac3d111ea0d748fc91271a8647948fb8dab05e641320aacb2307a229d455d8afb0d4a1b6c61f86d5175a0b8c5eb80dd1a6e384c30f906b1f36134c4bd8d3d009e07f40a340afa81a00dc0aa96310e42195caa5869d2b4e1ddc29a80aeac93368c2fc85bf1011591e16b92a6ac8b1b7c9af8914ac87063c04b4f9391ea3e4ab1fc6670c514c1e9838becac7b1b7c489554985ba1062983c52f0a7e0eac06387f70cf64c1caa4841d2c7e308c62181bf259258f2b1fc0c72c7e258498389130a7d59063829316ac7f552420e852f0a7e0eac06387f70cf619b4b1f8c23188658e4b1e563f8756031c3fb9549083a4c1c297853f0cf600dcb18935f246a58f657d8abb16b22eb4a798b87079623d41ae837901be36ec4958cbb19715526983853f018e5524b1dc961122d5526983852f0a7e0eac06387f70ff22fac9a3820912325524827cb5929e62e1c1e5841f06ba23d41bc80cf209e0712b1cc0f522615526409820900ea066c03b866d00a21ee40c389a3038a1be439087230e4e033c07a954907620f845b8957b16b22eb46928bbd06b64a94459837b047e47c46be87670f2a160c572554982d63724700847714314c1e297853f187e1b84aa48447260d58de1e58b58a60f4c1cace5549818e14fc36a89610dc23b429b4d417125d0d3641c8a41069a4c8440785c510dd4c1e4258b5926422e1c16588f5083e0d749b4507d91ea118420f835d20f93b760c38edd25c514be29f80c7260614fc1d580c70fee14bc32f913101f258da297c3ab0f7214bc06387f90fee14fcb1c86d52c6e01dcaf28813260e552411782470f2e22cca79892b0df235a434e81852081552622694272a921be46b480772bca11341c4838f055e03b40d990410d3e201411653078daa01dcaf2807528064b8c4d1832f05be1c8c3939306ac7358d4b1bc6d5184600dcb19d633123158d633683e501e6082476f56338daa4c048c7890d2c6317b41b755379232515c0798c228a5f14fc1d580c70fee1fe4297930392c23a6698193008a5f1b54390869d2a6e561c91a852f015f3a6446980aeaa6f1b540a884530cae1c8436a869d02a205542b3918f2bca20e46118b0d030a0e3c1239536ac5f094403d562d95620a0229fc53f17e1) (ReplayFast.packedGroup 6 0x44b65f7816717d62f84ab18b86a1ab30f417e8454a17f29c457b8be3170a322c5b7507f83c207ac0b54ef3a61628c42ad4e179206241c2128f369463005400b91ad146131be47889029897159c62548958ab62e223efc59d0d35059e0b380af0fbe225463787370e723bcc056489590762252637c1670fbe02bc42b8829187257e4405943505be02b44b3c47f27fe024a44ac9491d711f7e0b387e5015e31bc392889512921f7a44ac0af18de1c940b387e5112a1f7e42b882912ce1f7ca274895815e31bc0b387e50fce560c44a888f1c2d413e5d683a92bd9385e39287330e721cdc405880911ca15bc349904f25ea005416895692a96385a827d0f51c2d31be0578411015e413c83f8c6ea1370774a26507f82ce560c05788950f5a223c405880905f608a42b795692a9a4da434e504f82ce560c7f880ae93cf2e1c5b8842513cd3fc642b88291b613e065a786bb16a93be6478958c9c7f1a7431881e7289936c69748a8b901602c43d64167815e36c40b3894926aa210e61f884324d1059e6d88167015e2a2c71f8ef3a3aa3b4c0c38c489517059c0578db11de64ffc6378895111e2a2a779c167015e36c423e847f213e15b4717907f1841391e2b6962c9b6336c4057841190561042717ced32869376635d89069b671a943504db182ce2fe45c580af10ae23345ba845b06c61094478855b0802204c82d4d99919602ba6cac017003228c26b9c6951c5d279e1b18402855f18543cc416782ce20bc05789e7055e1c949d942af815e059c4f38ed3030e312442b882f1056204c15788711ae6366439b87391b2a528400c8ccb2102005cafd91ba9b2b1ce439b86a51df21a4c20a8c6b08fa3bcc6ca4d9993461a8c77c957e9ae7059c76989e7030e02bc42b882f0dba0a0461086a10e7252842b780ad1ae311f47a6809493cf059c415897f9026228249dc55b17dd22865f786498ab62e1a315d48104b9114600a930b210253bc856425d9b321a720b3c167015e215c12e945b08a219243f9862b0ca625fc39c94a1282228da315c8570da24cd436c87df06a622b2228c0af055e059c12e88a11276194c39c94110e4a1cdc4b38857006e279c3f99501282211443298095209e18acab449e78ff617d44568351015924ee42b8ac8914302bc12e896710ae059c157912d128a4ba4984880b0ade4c1c35286d1266a0be445687df0fe635c212ec167006e0abc0578857129222844f3845104ba1fec6b987370e7224eca088db10ca60dbc05680951b6601ec07786309b67228c6d982d1256136c639c87370d4a4cd43499535144d35ce4f388a102ce00dc05788571ae635a434e836f1b6135ce057894917de279c9a14a27802a0064513425d815e252415789e708a2253c0b3803710ae1fcc6b987370e72504412e8ac90ca65404ad080951b6601ec315c18501de18ac0e28667041d36ce16890d49ae7059cad089e7006e02bc42b8d731ad21a746d8d4fd1b3351343184d73855e1fcc4f380af12921a946b8cff117dd279e057816710ae279c39c94111ae25284512c653146d279e42b897fa5c20a02324c167055e02bc7b38649266a268ca5086530e72504451d8a31144a2a0c21a8e468fbf1f7c39b85f492cf01dc6d947df90ae251498494352135059e05781670823279c6d84167815e215c6b9897f12ce1fcc157841102ce1cdc39c8bef282257b4352865325ea00541a888ad217e17d416880772ad1059e42b88cb0fe619cc4a288cd2612202c97485670ade4c1c3528d990382059a208c2af015e215c6b988cb12fe21c439295d3128a2334984880b25d215bc20884851f024c1c97b86a52056289c06680cf17de1f7c6be95c69ae725fc0578949129e24d46b946538ade194a6b9c857286a20242b3856f26d21a74a7e952f28224bd24bfc0af10ae25fc4a48dd9128a4ef46b94dd993ce2504adc497f855e02bc42b88711bb2456c7a689450e6e1ce439291d50032332c00a897ea2b711f423f941125de2504a1a95692882268a6ecc85710e2253c97789371e9a376440582dd13461cdc39c94a1003225fc6654dd990ae3d3443886a51df2104c16e8dd90e6e1ce400c8d95802a36526ecc8571e9a21c4afc93ff1b2925feafd897e9b2b2a0c4bfca0f14762a5401a89e912fd259e15780af12ce36546d8cc3f1ae5365615789671b621fec01b80af1bb257a46ca807a9fe35544478945d25b62d2a6cacff10e4a253c2f98d949fe3580c55e90629bb34da46d8c2af12ce1fec01b80af1b622524af58c3f28fd36c61578967015e36c4ab481871bb1391e7238da69bb3215c6ec94351016475434e856f05be0d5437c87390e4a528449a88ad1996456cafd8ff09b6302bca608ef910ae50d440493ad1b61259e057896713cf01d442b932105fa35da4b3c0af0ff6259c3248db713ce413e42b902b00f23764a1a880b2a3e2fbc2b79307209e53c24f3c0af0ff6259c6db864908a2215c815825d00f243541688857126a50d45f78d690d3a53f4a78496790ae253c2f994c48c934bbc05742af815e0abc3248ed3105e232c36e80f9207e259c3168d1b0ff61a8434d81b50e4a576c33c4649855e00dc4f38649207f01d4aa046498fe600dc05786491b6701e4ab4464990ae01ecac086491b6643d4399931e9b67560442b903f0d4a5424128902b10120e3c2b780f1144d))))) (q (q (q (ReplayFast.packedGroup 6 0x550635d949b2a5b4b145da5525819206cc07e547f8162203aa27cca717f940ce9628b628a8b16742a248d99da61bdc2a2c59511610a4614888c10a891f7e4a986d52065151614888d90fbe513c4a986d51af6244ca96830b1caa113c0da81bb0d3e1dec2b685450bed513e14888c528fe513aa87c9532a071b54244544f970e2fc45eb8b711a0a2ef23efd47f052223643ef8b8717e22dc447a846d289e50f45f847df92a61b546bd8913231e16443ef54f591ea32da1b7c36f2bc953c6a05864b16dd426e4a893dd187e4dc246cc291118223645ac909b17e22e1c14894f117c21fac1e654f197de2e1c84d92d717d5236684d829129e253d4ac188d8a9eb426ca7a8b86aa03558c5f554f597de2facab18be0a9e32e1c5f8947f16e211b45f788f105222314a1e4a41a4ba2fda0a2caa505a229040a254ef81365492a71c59d1091536e12b9018a29b45345f4538b8da2198431448d98fd2238446c88df2716530434d94c58eea529e2dc858b0bed52862688ba2a9030c04181838ea8ff231c14853ad8ace1b4c34d4d95802a3652920c8152759426e14888c117e2490484d88c528e7505ca30c8c72a79490692082910fc61fc455ecabd170d490614887e317c21fbc5cd8bad09a223045f887f1167e2e1c02b904f12ae23144638bbd16e211b492083e90cde3604352869d0ef24f94103944d02d149065c3836316460f04920504fa09e2fbaa27c8c50521426e3688c930cc255b484d862ca883538c5be542f8db61222a03c8452c794f6e6b4951b0d3914fe06f853ea77b04441ce429185222fb29d6c6bb12054e8612b87aca6ab2e0c5be8b4b1ade2c52657ccaf12314d0e12a8022a63f1b6c12e530797062d8c5bf8e091629323e04d94609517026c00e856903221a8a148ca8b02ce0a443fc88312b061eb4ab58aa9101e159c64792f5a1ae1a741839235836a01ea647ca8b02ce0a443fc80af1062560c3d6956b1552202c61f830718b10a4654582912b0620c48ad87ad187e095486b844f036a1a72148ca8b015e0a4436a894b09110af605b8310852302bc15e8a8b052224cc2444291815e0af4545829112663a62148ca8b187e0b8c37086db0d4a02bc15e886d10d6212c0b382890f7219ec97a88cb1da210744668e4129b62e1c1489235080610045ac837706f2085c05b819f0623126c24e83110392323a148d4db0cf602b40e38b5922ea22d469f930705223c04800845b0c2e44a45b78a9b23562da2148c379093a4c7c0d28290a60f08dc5f052f5815e24cc15e529596ce2d2469b8b12a3b35794856c56710110a468ba912d16b248c4a1888b306f202dc0bc89af1362270c4ba82431ec62aec5d6853f05213d8e2c195c49ddf0bf417042bd815e2a2c7b181670fee0af45458eef215a2e1c91a91d90d3a05bc7f08b58a3b330fc37088392a12476291ad55b170d47665ac835d1a7e107c8c3822f08020cec8ec4eef815e2a2c7b181670fee0a248568eef057b232c15e869d1ad2308434d85672bca308c4028181030a410400b854984de50ba15ece99015e30fc36f86e11216243c1288037205648d404d85f9252a2ad4049838f071203a415e8548a46b0944a8f92b1002a501a777c0af15163d8c3dc8b8729b64c1c871856d0ace15bc97a869d246a0604777523582de4d0c8408b49061e116c91a534382de556c98fc8b7083e461c91a831107fd4bd6a6d867b0d4a30fc485890f2a3e40ac05681c7012602cc98f8b4908b64bd298fc8b7116a4bd469f8f0108b639ac30b8b6f15362b6c57c5307891230fc37095031da14bd645b9175225a08bc5ac943105c622dc45a9187083e0cec24e8379061a069416583ff02f226c44ba8be1175a3dec5eb5235916e45d48968b59246250c445b88b3230e107c24e837907fe069410b82cd13b6275c4e4898913862774121834b102e1e542698baca25b34fc5ac50ad919a02ba7c0c251284d3d8e36d869d0c5635a434d81810ace3bbe61194fc9d5f17242e284bf012d36664db820295172fbc0578a8b10da36648968eaf2b0602b46d78db10f5a0bec1268c2b0126062c7774dafa32e200436b8dae9ddf4d0c34e4a8b9b3244b45458eef17dd2a2eac18099151620d46d84eef815e36648968eaf2b063bbc324c8130c913bbe3d6880910162a2c2b3856f05f64c24a60869c9d5f21ac2b692b129821a6a71fc86b1ddd36c6a6092f70d3536be0c0869e9b332fbc6d7912d1b321fb46d880af10da21acac188cd27b638fc98387ad016230ac40785671d5e093c12b809300f6062c076869d019a070c08d92349d5f3d8caa89063185e3e0271fc019002e005497a4daf97de02bc89695831b6221ac4368d990fda38fc9ed93070f5a02c440785671d5e095c6d74eafaaa21a9484995a50d3938fe12e930b002a4cd4856901928e6095c8404d99a25a36c45f79583015e21ac43681670ffa38fc6cc851b156a4f6c75793070f5a0954124809303161a743529550a60f204c8cb880112060604352869e9d5f005c00a93072bf6095475789029c7f456cb024db197de44b4ac180af02ce38fc6d8530991ca54bc04a5307802e0054afd96089b6323344b189451b62204cb25841d181253a4a7a86bb2bd938fe0578167225a560c4b189451c7e4bbe36e9335232e406417d880aa56315b455851ada32e36c28adc2532031) (ReplayFast.packedGroup 6 0x3a4c5f89641299a212c41888091016159c16b9598ac8359045eb54cd97de53348e3564197e2590487248838d4a126c250841d0e9a220c48c567b88623d2aaccd35f2b31591623183410941501e2ee8c73110941d60c3841a9ae31f8c8694d6fa0ea210ea03935e828b2d640a28be083fb07f43a84145828a2ef23dfcd6f0ea5078e2b395f313262a620a2cbad108659146b881e317ae051459f87bf047a2fc43829025157629d4922967b109e2134b3e8797103221d4572967f83f21d4ab3ecbf11166231cabd567b8f7e0d24382908f125e22146c1846910323d2a0a2cbd717e21c1481281450bba1ef4922875303f235bc427884d15ca0d1c40c8d6a9adf24bc24a8884828b2f5c5cd8145164635bc08590e483c7210c5f541458fea078c0a256459ae2235c749894702ab055490fd645122535c65ac88431182487c5f7496788fe259a624cd71031e31224b3c18d1bc6026439c89672cdf15bc0964d7190da0b746b8856f1021487e5eb921f241e2eb290fcbd7176a2fa45fb86bb086a487a7d6cdb729c5210e46b8e931f5a254442192669f5b2304b378b5116aa2d7c5b092c51f5959be5f7966f11822fc49078a6d15662bcc56788c716d959e6495892708b2212c7a6566f9182231cb3756778a7e0ddaaf7c56d2bde38bab3ac35b1a7159ce6658d33273a4b1492f56718ade0b7c049566f974a54b65d48bb32a5a2d9a939c9570cd617cc4759273252d51861f387eb24fd196632c872517e21be4a30566d91e223d45fe566b8fda49faac1c25525060c9a1a6c8312ad60d34ac187acacd330fc34e432785920b141938286accf4da459355358d2630fc4859534accb1e0c8e1896d1a7a26bc210966383a218e251cca3916c13a4e7498becacc306140e2565f905219ac4ab87ef11d617cc68988b10f52005c18082b104b10fb647588c707d945fe335917ea27744ec5954d1392ae1fbc2f98d12acab0d44b2a565d9062419cb2dc0b1101558ee4578e5111513a4eb1d8b870df223048688bf08ce358ac59541e38ce201443fa8f530e8207b40f18e92947b005400c80171479596641492e8aba725443f195d2acaf165c2fc56558fe222a2b29c66d040e1de2b28c6d7232d3b9633685f31dc9593e69e898512ca270c06b837906fa0f1c12153dd81be1af430c53cd81be1862711c0271c4510be544842ea697062c9a5529f80364a7a9ddc3e527994e262ff93889a534f5c694537192aa4f7472e9370a42b494c90a4c7f903231fa836c3c920d932e62da8cb883ef3e740fb4e239f3a388a80fc8f3203d17467ce85d08bc323b42f0527d87924eea4f6d25313d946ae410927ca2d700ac8d540a9815245aa217c8f1085d3b7676e807aa29f063c8a74a738f8629ca92bc0a724ad39c69298e70aa5f01d49d9534b9c7e54ba94fd34b032d3b2638b929e953b494c54e47658eca3b22b26c7c71ad54e460e09390a0e32014838406b85be01aa566c36d159928c600c8a309b5f1c9c6d74c5180f2314264cc8f319314f7e3dd93dea71323bc9c4524f8f7a493a7fbc6a71fed3f161ad8fc4a33b0fdc8ce56398cc658e26aec6dd1ab92b6603a8ad89ae321b46b8554d830e5532155c35d0555339e4788ce6a6f71cbc9bd50038be6400aabbc3f72aed592e36d86288c8b171c322528b8c4e4a2aa1fc91d287d488e25d92228c1b0c2c306564985da0bd46a5874b110d409e22f9026ac7b029405384a2ac7719645f6562d8e0e58460fc8750ac1320c474287a8ac0b360435292f4961334d458492daaa1f20a4a1a5473816e367232cc6592a1e2314a39558d90621e9caa0d58d0f5151cea399540ac07107c57e45c191ea55dca1e434d906255ac3d44145828a20c43d387a909ca094c61f92f4828b0fac33888c700a23a7c2e086df0dc230fc487890b069a5844b2481450aa2114c40745c18ce21a6c6d185c0948b13d45224fc9a8462efc59294151f9157ee8fd8b70abd72f145c78b2b26d22de2af4c8b11dd617d2ae9d40710763402747ce8f174919664628658ab8b0954a134d638c12358a941c24f250556c62cc87a68cb319645f74a8f8cde574a32cc8c7170e0a4432c904f151e56c4ae28b7117d63fec59f55b18522571cad855018cde0fa44754a8f918e23045474acf88ce5402547ca7515762bec5ac8bf116e253cca804a49962629245478acf2a01569e3bd95a70d3d425641487a70f5251b484a55d387d623aaae3c9570cd617cc475877d0eea357c10494c118da336418088b0ab8b0f9c93f55b190521e9c3d4946d04ae093c98855a5a8da1e9aac6d46d2adb5454a3f5569838a078410746598cb22fba68cc9570cd623ac68c8d5eaa030ecc11a465997c22e1c32c95009d931da47648550aa971a6c34e845327ca19ac0288e930ee615422e0c4530a8e12f42e0851c8cb323144638b870cb20ec45b88bbd08b60d8c62d8b2307d20fac55e554191822fc268cc9570be634643ba815f23223b262a784b91d91357e4ab85f30efa1dd40de94c10416026c6af9033905e22c232ccb87118e40cc148895711d619643378b2316e22ef49b4c45b26d13c0658c8f0116ce2e949b4c363077a316a819c8c1206548fe1e48234a0674da48198b8317be2f7421288c70d3a2db40b78638a067231491f9033297e231caa05033918e40cca27d44f171d40ce653903316fd)) (q (ReplayFast.packedGroup 6 0x255c3f88a8f00aa231c6888d1f27ce595416183092765344627984eb025a255c3f88a8f00aa49ac1a887f1066259547558d111b5b061c03d909b2951344693a869c8663026404e833118ca106c20982c3030e17ea275c12d09e6255c3f88a8f118e49ac27583e711d6344424693ff1ca6094412394c128ee28da688c18d0d3a53043b18353206513ae09684f312ae1fc454788c724d613ac2468d710bd657e436b94c106a63bac17f909b082513ae09684f309d620bc6d84cd196ee2b6c54d8a55046a2d22275c12d09e613ac22c89570fe22a3c463926b1b620d4c454884b04f22dc4781847a8fd729945758aab16a248fc58d447b978611ec5af44eba4d65a1a16cc12d09e6255c3f188c709d61c8c39387eb1b5a02b416c8d111a3e0ca41978cd1115220fc9714d11a2f2061ca928cd918a201ec2f88d1119a145e620a841b250a0c9466842d98e4e1f8c4ab83ed0eb20b6468f9095865222ba6d6c7eb025a13cc3f189572a02425216cd26b05b2061c63685fb1b590b668bc841b0dae0b64350946d1fd11fae279812d118e13ac393872312ae1f8c54780550fd635c4b49c82923a957e63bd95a90d3913ae09684f32d2613aaad3cc5d05b20b3ca3b80949ae34e749d5925f2492403c84044eb92ae35c4414946d2bf2349c27585f10eea19bcad35693825a49ac6b8966f2d0e51b4693943689e704b42798658ad1b0b5c8cb880e89e7231c09684f30df255bcabc8bf0aadf254c0aa521f9dc22caa421c9531086245a8f0d6890f4e164403d4ffd9ffa2da251dc35b23c123866b48c5d2ab2238434f44f3825a487cb4688c7147613cc36994c105ae3e5468f848d25ca5a2c8388efe9f2b286493a860d0d2e203a279cc5d0d3654c44d184f3002e01ac93c83072add28ee463968d025a487c0968a3b091a4ba441a93b29477574c09693ff1432496c7578a3b1bc6061c8cb85fb1f2928ee51d8a83152227a401a8a0f159e291a757c56f1ad25304306835889e728dc2b78d690da613cc77f8ab51d5e146ab48c43516c15a3e018849cad1b04b40c6869d0da6530493a968ba5ca0b5c3068418ad131eac18487a6ad0f59bc0c693ff1bc6024ab37c099013659ba90fc9530daa35ec90f844926be165c620877b0eea55c4337820aad0b2fdc40a8be8ad030cd44084ab794e22adc57b8c32876f0edc6d5567d86a209d416356739162229c1958354abfb1b84662558386a20b1aa96c54f0a9a164c2fc54d588ce0e723f5c7eb07ce560aa66cb7b1c562cc2a38cbeb167e1f2c5cd543587660eec596541b9232167c9af52fd8766351a953c6e1187e328476d412d918a04b284dc30b08ad3c961839278951b373c35088e1830e465a096c12d177905161b3896c825b235c74981451e4a2364460812c91b30b7caaa93eb10b2005c0c684192bfa4a12096c1451e4a426c54688d71d26231caaa92a7025a063c97e94cd013657dcb3980ed28362374a6a88e12c8e10541aa88d925cd506eaaa92fd0136063cafb9673019e4a1c2b389930d4a35f45d652a791ae3a4c0a28f252aaa231c84d83e72b0204b40c792fd013657dc953967328364a1c067882d0ace53743528d7d2a594bf60c7848d002a51c420a860d28694a9e0c7809b2bee59cc1c392a71dae4bf2b39c18f019a3ccc8a755f781d2046c066412d91ae3a4c0a28f252aaa231c84d95f7025a22d42fe80cb175233e45b3555590b60b749f5412d8ade051479288d71d26555404d8fa3025a1be476b92850b32367c55a564184022caaaaac019091a555471755f7948e025404b80932ce53c964608f24a9ab063c94283830ace033479986a2a99b56bc12d8307254d087e22294cd2c8e4e1c04a8093043d3c9654688d71d260514a6a82df2bee55bc1168f25118e0a1419983351ce93c9646b8e9328361104221860d1e4a30f2afbc8d71d26051454694d52c820b7c123824b2bee4b8ca71859118d63c9679289a2ac830b7c00d8445251e507420c81871846053497295f6a9ab235c7498145118e5904b3e968107120e3c1f495250832105416b82dd091a535404d809325ce21bc0769683989601eab40d2850882159ca6a8a37031e31543518033286559f646b8e932cfa096cad78309060e4b94209567d91ae3a4c1f3825129aa28dc0c78c552b824bf4019874128663b5c2b3928498ab2124a718c54a5fb063c4d193ff0d46102c2b392fca9ab15bca6a884929c6166c6b48fa31e6a1d02a6ac56f1b9e55d4a8a94d51b1959062228e992c8223741c45641ac82096c18492e5270d590612894cd987e337441b8edca90b20f473c4a8d91822a32987c24f269d46f603a825718d92a3646b8e93028a372c463930f0fc6543c6b8882923aa1ea41278257151a496c942807b237a123476b809301da453a546c56709be16644c98a83151a2a449628a46a61f051446b8e9328c2372c46394cd2ba6496c22c96412cfa4c3ca428baeacfb3064a1e8bdea61f17f45f8930f164559061f49598aba720cc2b395152866373ca6a8ae90d46063caac5599a50a4a1c1c5825701e601eaa66cb6d16f21c14abc4eb990664b8a6e5c8311b96078e3d680370f51051646094cd16a22f140a294bf238e2f0a0a2d4cd028a235c74995d31062078c75c890f187e0b5c1ac92e50d2e105a0f1c83121ae194c0f1935ea99b05145ac88c111ae) (q (ReplayFast.packedGroup 6 0x2dc2547d18b2c952a36434881095171a8c34d81b71515291ead78418946f119c5bb4a2596d23ff431e499396ae23865dd8b6f1dc22c8246fc24b1619225e5fb8b471cde2fa2421c2d7105e202a3f5c0771ded1fa62b6886718d51f7e16984188ec755248a746598a1e3052279cb5706b62dba277c8c304dd0fb6272935e84df2304137432f92ae1fc454742b980f21b4c4d1426f918a03fe0968659025a03fc335826f12ae1fbc47582b924e654043918d5e857304b407f826f0fde255c46385f305720cbc68c87270663347c84a848c865f1fbcae38727065d0ae609680ff0cd609bc3f78957118e23ac93585f309e60cbc68c8723252e0ae41f6815f22fe1b4c34a927485731fbc74f82b91ae2216c457432faa1e597a137c331118e09bc096956f0ec61f7c1979285109201d4b2384ee865f1b4c2b395711a3e123419788108ec7574c3ef883529824b8c16e88052ae21232137c763066204b43f4826f083a111494286d317de159c4c987eb10263aa45fb8be9168e39bc4258f4d148e35a43b594e48fd7159c4c995f314491fa619895d324b51d8e198812d01fe19ac3fa88c707ce23aca3089530ec61f7c3f4833706520ccc19782c1102209442b388488fd31234393818d22825a2c6d847dfa5d24b9424694c10ecb1c9c4d14763866203fc463812d0cd61fd43b18b7124b601e436985ed0ace268ca9894330df2166c2a384f51b9a2f14065863c8ec71fd433583e711d6254c5fe925b00f21b4cabe4331825a0cc4463956f17de2fc447695790ec61d9460d8b588ecb204c97447638df22fc4246809b10de450435294c105ae39cc7134503978a2de490f8b6088f72ff423d8b768663231c198812d01fe1f7c5d68b710a062ff45b08b2b086a28ea281c331118e2ef45b88b2308ce3b845ac43318662026404e88c701fe04b4281876517e255e437c82dd08260b743b186d31f291d8e9ff8d69012a1d8c79e8f4c8ecb19ac3fa8051151e0fac94b87731b91140eab7812c88f7119c23d4331825a03fc19887df09e602b4391856d27fe140c51b8e891bc61fac9444503825a1c8c6b48eaf0da62862198c8c7066203fc096956f16e21d941428bef17e2119c27980ad0e464ffc2818e8905be1d8c11645038bce1c8c4768a370a0635d47714765825a1fd40288a8f07d61d949ca954b2a0a0a1a3efc66b12a61b5448b844926be17b48b24331825a03fc3f488430fbe0cc404c88de8fbf04b407f833105ba1f7c44b8cdb0129225e2b784db2aea594454647dfa5e63d32198c12d118e0cc442184f3112e35c2198c12d108603fc3f4833109e61f7c46fc09d05ba1dac19a88df19b6238246fc8df1d1123867f484db0129237e3b194428fbf210c27987de90871b5442147df8fbe574c0568a190e4615b4a988eaf0c1a4ffcaac48978e4615b447086d72d1a53023b1caa920ea17ea279c7272d0d0cc646387e9025a19ac0288a8f07d6254c19880991b921d849ff813328490cc69ca828704923a5491082c881ff04b407f865885b30b2c19c40ff89e603fcaaa833084df10542098187031e56bc0a640ff866213cc42d833104de13cc096926b05b203fc3b1845908ee2fbc6d3812d24d6525c5f7476b85ba39d23b1c33109e60b7440590751da503fe19884f3025a255c07f8763065e1dac44b880a8ed7344495a476381fe0cc404e851b09e604b493582d927fe1d8ca258cd08ec7255c6d694c1059e0d3c456860d082503fe198826f00ae13cc096895701fe0ca468888a881ff04b446f85f1118e0264935895727fe04cc72986d70ed61d8c07f816507d9394ead3869d030e01ec1a788a90672426c74a828299a33d3455a809491bf255c457834f298236b23f5c187213513be1849566866304b427984ef0662255c3f58cd11122231c24681e111be1df2668c7eb025a13cc2778331118e12340c681e11ca646dc66894c106060be420c4e5389e604b42778331118e1fac246889722824b84a604cd19ca604b23f5c12d09e649ac2778cd109e609bc3f58a491d55369e5f48b7916c22d1c21a943506b6369a755c12d1d5617ac0564eab825a13bc729c9571a2222b26d6d5f90cde1dd2688d52f1da51fae279812d24d65a1c277c7230e4e02b2198c2d909e604b419888c70fd61234b3788d909de4b9c04995bf29824a14b2347eb825a13cc4ab833104de49ac52487eb19a35a1c42c80ac8fd73aac92d433184de13cc096926b12ae1fac1f688c7066212340c6869d0d4653043b193a72066201c181841886632924b4380ad0bd63bac19895f88fd709bc02b84f3025a49ac4ab866f118e2fbc3f58459091a063410381eb0d3a059436b94c101fe591c76983031152212c78182788fd71fac524c35505f20c0c20947ebad0e02b42f58eeb0eea0cc6a60860d295d09be279812d24d6255c3f888c7151e015413786f90e461c9ca4c835106620f9c47582c70eb20cd4457433189e604b49358957118e1fc4547826f0df21c8c393949906a2015419884591a3e4f9cb2a82c710260ec4aa387eb17663c145a747eb99a211ec3f591a314922c42198d26b12ae0cc212fc30904bd0cc61a887f1066259547558dad1e1113ae476892a84df04b427989570fe22a3c02a88c724d613ac04c83511a220f9c16382c927ce09bc12893ff012a5304a3b4d1189e613ac1a88099025a) (ReplayFast.packedGroup 6 0x1ccc3338d5d1846244c01b89391aea239401f48a181e209446df8023083a548cb138ee3171917e6306932e855b17e415688c90db64cd435288a105225a245f78be117d6205463748a18db631244504e09845e4bb26d1cd5f12ce00526b8d4cf17f122866af92f28ff3026c2b68f5c8a3b0fc416042ad8bf209944608c211ad21a6c34e85671b461fe4b0a903f2b3643f4318807b019e28c4450825d0126232412582d505221474466942b045a152c15692812bca45e474f48a191820634450909e9463026462481908ff317e49ca82648bf3099439b8739260e4b9c70493350db21a4c2fc92ef1462302c7798d71002e005402288c90ff14bbe99a86dd25de465c80c886d28fd28c69838e0925ce3bcc5184f2fa8a6300c5ae4a318e721cdc665930b210228c48ee4ef390da2b22704d2e7260e1ccc13288c91c12585481f959b0c6253e42b785671b463cbc03d94db0ff31ce439b826511821fe4a478ef31995523e04a82d1293d518603b80751dfe21242b79520a6f31fb49bc4e09919a1ccc9738631019e0994314866711823822a12cbef16b247745c353078e66099446086db2c96482c33393d729f2159c983903f18465792983c0cf119a38267048e9f97162dd4b338bc09c13300c9838e9f16aa2c445a48e0916a14f5e49a8154a7831f4cb445395ac7e19a29a2c24f0f59382610083bd1b792286699939d249222841e28e089e5f12f479752e58b0615f43a752d7a5ae2fba8a0c507097d23865b793f111c11fe63fc80530a953fae3f082c09cdb0a249a94265918209944648bec92c7259c84f426584ca232446089630da2324c6108d690d36159c736885702ce52bc8a0946110524c24a124e6d84ca258c3688d69192623247368feb272a0a4497286d1272a2334132869b0ace35a46108c9304ba4d1443693c0a68b1b4461082651ad23aac460801526894f0698491970f4a06148ff539584ca1a6c2b3828124b620d4a4752e59b62062c41a921f01253fae4b1826525ca23241488eab119a3faa972c26512c61b446108c93119231249e04e6d92c61b4461082651d562324736896725c94b5e5f58b59170e4b5c5f04e6d84ca258c36894611192258c3688c2124e5258e13288c91182258c42b8167272a39b4a4c93d71052543c86991bd1db21ea4405956529224c240585499813652bc36e93350db23b4c81585f511560be41818301185636fc04953d79cda258c9ca885704ca518436e93351da65264545d02b013a15b45458097101a03c47f3c0b1299539b6465896310ae23244608167272a3f9c1328e6d013652bc36e93350db23b4c2fa93d7101552be6b4869b0d3a159c0c08ed329f93f9e414950f1fce1ea440588ab01620d44554549992c64e54132841110ae518435286dd266a3b4c815951f144d51866b494c904b939b6a3088c104ca258c9ca88c916b22e1c6ea91dd0d4a204c6108d69015a5324736546192c61044a25c8c917dd5096b2d87a8a72b099491fc8572283210c1404feb97d62d645c38bef22822dc447890b9120a08bc40988150f522f824b1c9631fd62324972517997d62e1c8bc8b709fd7232413282910db650bc34e8d690d363fac2b38e478302308c49994fc92c709941408e8d247e23044b1826505023a344648e4710d64bce4b380ac9c8f0994464894508fe391c0564e8d8db620e47464c6f970e31bc5f7523f84ca026462488c905223fac9725105931a44127f5c6db263e35a4a6484e925ea419a728c2cb2a9d279e45e840284cb2304464826517d90da6192880a84cb48fc74a88c917de230439987250e6e215c0b39425272a4ad45c388f10e7202b45eb8e5106d21be433d8e1f0ab6204ca088095016603c4316867925e62cfc1ea92e3170e1094478839308b60d8c7ac826513ce2bd418884009ca323244608725247e1cdc42b8167284a15bc3298d71102239441928935115d2286466925e86d31cdc392923f10ae23244608167284a3a5439987390df24ad4a25867b14ea2aec57d8b9b177a2f5c5ac8bef170e450405688a111e2204c70f9411012a34fc5568feb01660bd469e89ab06d22592a25c97f0ca54e5639b8725247e215c46488c102ce5094399873921ea49cc9ca54258dba4cd436c86931da617d49ffc80d27af0be44554e6da82202547368630a72b2d6474f8b86a47f2304464923f17d94bce07b94571936512412a84eca5cf1ce439b88c924e548fe91f88c9256a4b965f58b8722f24b8e4668b70a56b1ce439b9273989202b291fc6db126a4f5c4898917184606d40df86a11a36482a910c35304a20b2290fc24d0f5146de650807b12320c1c3d44c61881e318448c51a383f231ca8c5c3e524fd45e653a8afb19162fba8a0cb5908562fba74fc35d083e550a47ed18d122d123e74f9551091e23c447e8fb51cc142565f38b5f238a2d1283ac7c717313f0e3de8be49f2b2fd43dd8be69def3d9c1bc4eeb97ea360c5a24ee397864da45bb4eaf8f3e00da755c94b285d3a7e2ad8b85166229cc5a54e959292516a739ce4f16d9196632c80189cdb3f0c3144e538f821f0c5994dcd84ee1eda6d6d2ed08820bec20c4d119a222fd26d3c201162935d68c0952c9ae31cdc39c80189abf1cdc4358e46857b085c15e4d19a9224cd4b184d11964a2dcc5ec8e6d1711334668d8810982b2c8c5de8b8726d2)))) (q (q (ReplayFast.packedGroup 6 0x11fc8214c21a08221ac71f8c210c1a312c50c5041a0820d34b43904382ce4fda820c34d02aa56e47e1c937270d3b8e4c28d3d12da3b8c088914a9ebb05e42034f578d762c2278cc0cf28ad3bd612a83e507113bce8948cad110221fc8f68c729dc726344b281110b610b9e7e782e70801357e1b1845b0bfa3b046c38d5e807b00f401c809f15553aae9f88b6e96671f1c3e48b32962f080458b4e9f845e3a56067903491c339cc5f988e117c539ce78c90a5168516de27c85b69aa7354c5f98be30f822e726a9cd531f862e7a723cb9f09a22f920b3c8c102cd37361b18da3884a410a0b3c8cb02ce35d64648bbc9ae32e0c22d8b6c9aa71eec83a41679192312401b8167209d218e1798796891331b4129807a880b1c1c901416791920d34202886302ce1222202c8c9069a31241488d530132027443688311db2547c20293092cd1354e4648beb0cf60c3c01b88c9146231241a682911d2630044668bd71aa61ce62fe911715f62e1c5f08b711ef60efc22d836326d239341ce8b2304c2044c08887390c7a357c2ea84f90b6645c44428b9b167e0cec02883e5058d357e6568c6f1821354e6568d11980639042fe8afb17ae2e1c5b88b5908b639343b39021277a1ce4688863c891325246a98329115257f42444d5da1c625126a9c86312922512637d1eb12791ce638187070bfa0efc656911723d650c44c38c11131a26c40bc873906c63d6468c936918de34f268cc42109360b941ff4c6f930e267c03386b90c3238f407082151a7d24f6a188c731862108424d473997122e143dd8f7b1bca30c4b2488190f2d1cde2108c30869b0d3446487370e7202b249ac0391c750d36460803711920d34624904e869b1044464886d069a1ee46008ed9106224d468047339062419c75787ac869b232451888cd18de2fac3998bbd006e1be46248e932a2e2e1c5eb86f9204a362c65685fd007a21b4624830f16e20efc22d83631eb204440898d1116b23a641a6953517c247647bd8813126624f42ea85b310fd344601e841f24663f3c0098d53209931be37c87331fb22ef2518c0371f2d289e2ad8b7c93372e6c3e08be092cf0d245a2493d8bfa18fc0888113186a445c7ec8c111322266c4fb80e109fa43c430d49338bba13e46b591a30ea514f67398b8285b30cec16c448f8fc23732143cb9d1a622f8a132cb9b0f8e2faa01bc265006e0a1c392894f2b450a1e49e9335006e215c36e8ed32056581c29e8e95050e28c4513809321aa202c0588dbe850f24f499a803710ae1b74769902b2c0e1a9429e89671182099409495a11d2a24cc513809329fa23246b888cd19a6202c1438c0301620be405083f10582123c5f74a279182099401b812912ce14f449e89331d2a215c99a86dd1da631bc81586a5144d31be2f4856d27fd24f64b3803710ae52bc29e8c2104ca2304094893c9463259c499d23f006d14f613280372b4214f436e89328a7b099451880371d2a259c34e8d6910ae23246248099289a5684316853d030a02544bf94109463312404c896704b914f6769807b069e14f24b3c96704ca230401b87390e6e04a442b893c92cf00dc13288c10252568442b89351462357446689670e662a2e4648c1494633b4c03d834f11510da644e836892cf099439c8737118200dc0948857189224f699c80ac92673b4c88148a180a248aa156c277041f014416141298fb2059a01fc3e100a259f201bc0370e4a0994649865f007e0324898403f806e1c94368869b0ace09948838eab192635a4610865f007e259c0ee88c90ef224cc4bf94fc807f4fdc04c886d28c228c201bc265055a139c27180371abe232463780f1041e34641488d11007e2a2c04d818b127a1a74afb80cd0d4a18840948d751142014a545c0151dea21ac5459334807f099415684e709c600dc6378d5f041e00fc688ce471091083e00d86db27b6083a637c8c104ca0ab42738d5f119200dc27184d918de368c74f8ee312ce024c49e88cd05aa092ca158e191a2245e45c58be52ac62fe2771c2ad006e357c74f8c6f27ed3a7e13284d909c6368c63784e701323124436809511ca2124185830923fe0e3c313869c9b47099446086db2bca463cb0a8c23208203e4466838f0716091c1f94d5f806e099415684e30e661cdc39c8d5f01e2005443688cd1b464d0479980cd0d32061403d8f571c8f0c2c1848dbe9b474cd434985f91ead083e07882650db657948c79341041e59846114d5f8e721cdc46480ad04ca0ab426c84e3006e357c39c873709ce2304436809511ca2334424830b06124a04a4793509abf24d474c40a18236028201fd34b2a3e524201bc265055a139c01f88c9006e4b5c68ccc491b4500fe01f803704ca0ab427186db0d3a0614611934a91c31f0c5a0403f919a1cdc01b8739002a3124399803f1192238201fc2650e6e00dc39c801510da2b249a04037806e00fc637cd5f0ff100fe13282ad18de00fc4b388c91a3124f649e94909a33139c96b4c6f84ca0ab4273803f119249cc96b403f84ca0ab401b84e309b21b6ca17869d1c8e00dc36d869d055a232413284e3007e01d40c38d5d1a32194446688e1977a2c8c5ac8b71170e042c7e2419191c22d5a01fc07b1d1a064201bc2ad04ca139c4648037256a4b5a01bc733055a23249eb8037119a305201bc6db04ca136446487390e6e) (ReplayFast.packedGroup 6 0x2a0ca698a83291f247400c8017002a5444493892f11e61164510940300ee20dc36f856729ba523a541c91d0032005c00a86f90e0a1bfc9ce8a2111a6497c24684671e062a0c6dd95d514455256204863905d20b32a47d5cb268d51fe2f987f30a9d30a63ed8c28a2e7310c8b949a38db63a344d14971821625c2529c5ff14a551de46180ac94a713445295461845e2bf2676c7e319d9460e3359182a85f25543728cf0a3071fbc8c1542b8032005400b925f2756192c511848d19ee23b44798a8328062882884c65f2211504603a82d726414b8641a92e08b131be42c453ff91a202b2983c85510853a2e3a293071785143632b850d0c9919760e186f48a13198c84541238dc63a2a08fc65d00a20f94091811f0a1201129fbcbb50d762ff29f8c0db0c31498e07c9262a7b716641c794b30c4e1bc20ded29701363d4c3ba877d037a082a9ebcd3d22da118c1ad83650742099c80651fd8c1a070c8fe53bd8c1a070c3d691fd8b3212ec8fe807aa72b18343d64d9b95de00dc585437191de17fc0ef89030c2e0bdc0d585851a7a25d4034899f13e228ac9ca8d9b01c20dc488188be9b37002405c8d9aa72b17fc30b858509a2208a9c4c8ef001202dc9c4913f0b5b16b42ab535191de4d429aac7050df64d465bc803716d54d2e757938aa6831984898473788461cda99cc8d116d14c1e9838b289a8b2f4c3028d44a65f2db458f936917054c1e9838b769e8b3d145fe530b97722f0c3558bb695332a645dc5309a9362dda54cc6a517861aac5db947718ba2a62983cbfd28324c4c67b4ea19d421a12979ccf716d1291e0db8a46a5df2ee42fe8ba88197032c01b8e7ca5234a445bb52e78832104c0f38d1e9cfb39f46418ba49f3f3e7cabb94faa5af3d64a5883a0a56b3c4c5db52b180e6186c94acba109a22f9a939c46716d539f66418e7ca47f2c6c6c78bb8a14b42945e1522baaee3d62903c09d06a9355e8bb8d57082908360dd81dd0419480e5b08b79253a2ff2823cb6d16922c4c8238b62a3ff376c5ad92fd16e5468ea89807aa33f245448b88391cbd1ece40b87b2a2e7245c41c8e5ca2bf095c03d41fd8d5a07f26fccdf917a22f743538bb2a253245448984471cb9440e8e18822a1f718349be50e389c618ca852c55b16fd41d624d849d067a5622827c2632d01410e0f6873c9c7725dc4fc85fd1b1618f471d800909f941065da80cb0c353f3628384db0a951d0603d8ca11cf11cf639e80370e81343e2ce86f0815f00dc0574c838bfe17f45db4509803e091c9418d0f002e3f342848c829f9b010409982c5848e09c41624fb18fa61e9a522cd811bd61d3c2608a449e1716fc2e5877c9c5338a43cb4e9389ce3c3a726c5ff17a536c6374918e9b470e2c94380f9061201ea6a2c7450c6a3d6c61a4d1995f2186a674c26b1396273c6a8808b0c0e1c0c27d863c98932d8c8ee8b489463465c3d68257049e4c442c7807a86df18940d983f918460dba4b1c95524c11ce68f483788e4b09843db4559839a072c1ce431183f233a46a24291976a52845f44037918200dc3928da30522156439c83108ab30a4401b894b06232fe41888b8b11e223345ba845b06c628c2242c3bd164d0c461488c4912c50a4601b87251b46156418888cd006e1c944648d1905221ce45f58857128a38fc6d8848512ff25fc9744e3f905e3c2c45443118ab20c426e6c2570f510c4639c8d19119219ec46683109a331ce468c4559806e1c942ac8da3813a21ac115856d10d600dc3928c6b27661a8cb0396428ab323342ac4d61a3da357c43f4559806e252c4a78d19119235845c48bf511e215626b0c0371296346433d831197de2dc41888363170d0c461df8b8711e2109422d8a891c9a358450384010806087405e83109abf16142c38d809abb1f548b94d19989223249794d118392067487d4c218b9e38c251dcb1514762d2a518c0370e4a368a50ac81b240d02a60548e30927f080c25048839cd628523fcc34904ce43ec2504739806e1c94a8145599712400401b8725171237345b9442f8fca17d201bc8c1006d0536a59814c88233f34070434d907e22aa01ecbb3175e37445d54037919600dc49f803d11923a4a13fd6770c2d08ae2b692b110221fe400d82e083172a248af842e807b00dc01e893f1192413a0b3c22b04fd00f61a6893f007a21ac2b68d5d119a323a044c22f2c0500f66ba88cd069a24fc01b816710ca0a4401e883120ce56343d384c109ca58145d6403d869a10440b38865180224fc0c5803d0522212c33d8b71195a2f5c5c383630bfa10141df845b1c9a50c48f58beb17c23dec39c808904d21564441473997d61ce46884559995a3bcc2ac88191f61062e01b88651759059e49f8167069a062c51888c9052259745b8893f069a059c8cf803d0d46154c22c83bf170e3d642088beb195a059c24281c70cf624dc4418e9904d23442602c74b1109062e1a68411127e00dc0b3867b119225146ae82910aa615bc05681c70316084c5d6965d007a220e6568afb17ae2e1c5f58b712ab62f841df91eb0bfa3dec6af8c050f02132c6c084b7110613ec6394c0586c60e74088896f1dc626c40bc8d188317024c9ed818b0d4a1b844879321016230145d685fd1afa033c066838f0202046c7209355252a556c1ce493f869a308449f8e3f0ada52544084e3f9842)) (q (ReplayFast.packedGroup 6 0x30444bb8c31146a207c42889031eff15fc7184eef8c7e18f408a808709f93a3e47a88f7178a00dc5db4e7d97561eec5d7451d841e1472702cb7f06c62da2700c0f900f536fe32586371f95365672a84ec9ac319b4028947e9a67448c8b24d0181ee332e331911c952b081c3bb411f8a0a047a548c237000e384c1bb81ab1f4d2a0e1ed86131cbe337251ec7ed23150eae99a83aa944700e401d92b7153525c649383231255251e3f68cd291d344a465086eb0892245a46ecb79245e2da23ffc83112261e9c2cc8d008907120c00a462b922e1bac76843df8b3618a210fc09d091903f64628f7f07be087c07e87ff088a03c46df838b04ae23a472f862c843f111431587ff12a6251c10f8f5b20ca23741c59525082a11644b843df8ffe254c4a3821f1eb603f43158445147a11645118bdf17a62cac302820107be2ed4353875087bf03c41c583df2c55087e07e801d00361ffc4a3821e947b03f400d84451962032462891a494473d6c5118971918e39f44b88b1f186a2db24b8c601163a2e9c4b88b6a9447007400d80f11b7e0e2c8d283df00f20c2417d8dad25ce0624246809d0ae22032510c8d116d5283e5d689a391a22d9a07ec7ff128e254c315844501fa23741c59525082a231c22c84ef118623144d18bb9176e2da468a8bc493473d6c73e8bd70ce2268c5d38b671d1e28fa4d1c9a30c022daa4d1c9710c022c7246ec8dd0ffd03f63ff80fd19ba111446e82b891cf18a4316859b161903f63ff862b088a242c4f4911501fa053616b8e5e81fb053411482fb01fa070483d40fd81fa01ec1c591a50b32239c3d347ff888a245c4d187ff13d31b6c27749a3888a245c056801b1da201d48e947ff888a245448b859d015a445417f8e5f00f605340e08229234918ae22283e9232a0e241c584ef01e603a41e182fb00f618ac48a859d122d18ae22283e9071603cc8ca84ef01d20f0c1c4822905f6251c463862b0132308ca02807b013625442b28e05101118ae0c9954927e50f0e22283c288a3308c66e43c3a6c64a3a15cc8371b4502b62228c80808b205474840359c4a411480b40218dfe434200ad3f9123a02b454895f128ee427c00b8019002a283c4f480350042332c47683d5299608d449580452942420437c88cf1a664e743878a2111a2123415c408f942a30c2022c019002a005c5119477213e008466588ed015a2a44af88045141e27a401a808f125232ec495884b0f6e233c9ce87050e1e1c646998a2108a24204468925f07860d8c7608c5b131a34bc924818b2b0e2a52228c019002a005c5119477213e008466580ad15220db41e687cf08a1008648e80ad002e006400a94cb00423654418862b10962344467880b091a4e743008a210e6642b4a0180b08c5700846ca80ad1522006400b8015299e36eca4788f314462a0c5108dcb1a661ccc12c86d5088e435a010c015002e006470080ad299651dc84f8a912be20f5450789e90f861ffc51e862b152a268ca67948f11e61be45418a211a6614349ce91eb0e2e3bbc42a80211b0645c46b092af22253bbea478a83299234ca4d1c017003200543158a950ffe28f4a3b909f015a023ca658a912be20f5448e8045141e00d442588d10f6e233c92f848d0fb24e74010860123d6213451090ad2856500c3828719144648ac9b487f88c571e1c0568015011e005c00c94cb123a01144d188cf10964e7446887b70c02123451090ad0db650aca0186f90c551ffe3c380ad002a023c00b8019299651dc548891d008a147c7778a951346212c46887b7119e12343ff939d105618044048a210ace346ca1594030df24c7a4d1c0ad0032005c00a94cf1b76523c4798a230df2268c5104eef8a3e51dc84f8a912be21f0c47c80ad0032005c00a8a0f13d21344777884b10aa533ca478021116a23cc62b8a831b06205c40c8c9722153bbea3b8a910f0e02b400a808f002e0064a65891d008a23443db88cf091a1ffc9ce882b0c023604405880914421a942b395dd28063bbaa67c9292997119ca9f54aba5ca185a865c8312195527e4a58df095232a449fc5499846e182c45f53ff860a0d5a9f7c11119d145ce2ff88ef23a137c68b991289b4b1a3c2bd89029523006400b80151522119c9ff46c7941a161c69e86c705ea3692637c6050e1e3db46f8863c952331bc66588ed152234cca3b909f123a005c00c8015141e27a401a892b0df2557484093ef015a233c468939d091a1804a558a2105730ae492d53efa7de02b2637c017002a00649ff80ad123a0e4c2468a911a66006400b801527de0084a4c87e10faa28f4a4f9477213e006400b80150f7224741c9848d08ce0efc50789e9006a233c9ce8ec90c02288436a94c9109e42b4a1594030df21c64511862b18223f2c54a863b224231ba856c8372159532600c8017002a36eca478a230df250449d9549f923a0e4c24687b12933005c00c8015008a023c3db884b119e36eca47939d14461be43879387276628829f7c01700320054022808f18512a46a4c884b0e8a247400c8017002a5284a649511293e23cc5108a9107261234a088e75285656e49f7873c9523527c00a8017003223cc5109499123a5324a8894a110961d1454888d328221cf4adc549fa992527aa50cccb29425326382939d119e02b2a50c8ed293f006400b801519ee4ffe9ff8a90a933) (q (ReplayFast.packedGroup 6 0xcec453820517be21c45858acb101620242dc9143002a05fc1078415083a110c0df81c309462d8490182011eae2cac5da8667014218ccb389222841f11640f581e10936128421a820116c22cac1f280f31d2d046e42a87db008622a41a988a7040a23445fd88090b16450c03d88cf0979010e154882b10aa202410288d10fb62fec1078ba3228622ac18c833b06a6010c03b82b116c2143c9af8919036e49d4246809b02350ac603b918f2bca52cc0e082b10715046e03b882b0a1e4d7c76b811b2b722fa491190d28a1f2e3c7cf9186823701dc9af8ed7123256e435286ef17a639145da4043855220ac42a87db040a2024107914311560d4c19d8319119e2f144688b7917f60efc405807b27da163c2b2856117a63d6c39d89190a2a0054302841d185209cc131804318c2102c25181f303e2046c338420f840a233c5e288d116f22fec15483bf105621544058bdf0fb612f42878b2b00a216ec1a9941105f62e3c7cf820f06c6341a2ddcbc51056202403d93ed0b1a162c5e98f5b0a9618146cf450f9056202c287891905fa4fb46a2450f905620242c7807b28224da45c744bd978a2de403a84bd1656042c28789191cbe30fc5da8f5b1b15143e03b844d26be3e7c28144bd80ea01dc5e28b79077e2f7c1448b0b15962a1402884bd16c21d9c2878919083a4d7c5c7922b258e004400993ee8a1f2f145ef86a51cbe30fc5da8bd31eb6291225ec077231e576a154c20512b90a7e1489412840b1f6c42a8bfb0b760a7c102882d0be222aa153c1810d4108162dd895517fa1f6c42a88cf040a1da43af876f113617ac2f9880b10120a9ca578d6911ca1a74aa6801505a201ea153cbd32446434c3148bb505221ac49e9420597f616ec4aa829f17fa1f6c42a88ab10263b4c4178e810ab62e3c153817f040a1d945fe8bd325fe241460d8903083a2d8435881c501f22ed2153c5bb12aa2ff45fd829f10aa1f6c455881311a22de41df88cf105e156c5c78e81054e005413b8c2905ba2a3497c84bd1dba14545b0851d06b610d474242a791a20274246882f1da620a440988cf178a23445fe88551d02156ca988b8f17a64bfc73a8605120a306c4818805083a2d8435895db082a2ed433881b3263a1be428785cc853f23445bc83bf12aa2ff4452889d06a60d4414f876d0ee20a9c03d8205041206ec0d8848d1656233c5e2810b258e10545c742a786a20d4c4688b790fb621545858acb150a01dc9f68bd3119e3b644048bc517d216342b086050c5200545da82070d621864595919b22e6036c05c93d306ca469a14fc35106a621546d5807b053e3b2c00a429f86a621546d593ed17a601ec4688b790fb6026c14f8c2909ea233c4048bc50b1a159430285151cca1904028917a853f0d4c42a8dab27da2f4c03d88d104e60a9c14f82a9101215946a680429ccb13d45e285150c0a1544336917b0c8135361308b79077e2ff44678bc51a9a0e3406780f100e62ed26d5c35311a22de41df8bfd10aa01dc732809b213e05fc4048dab04c20a9c14f928725ee2d845e992ff24460d6c21a924708b249d469a93d90d622ed26d5cdab1851427e19d88d11dd33ba45bc4e65867623445bc83bf17fa3994774cf51171d39961a880151dd24bfc5e988d1091a01dc5fe88551e9a202497c856b1852010c153829f03064a1c80a92751aae2d8498e8bb50e531ac469a45bb91a22de43ed885517f616ec19d835306a20efc634807b0e52005424685eb114e204c4158bfd1ea22e3c732909f0ef61c8c2e392ff1852306c153829f250e2d8284fc209273e56a420a4e659d022ff2394c5bb06a621543ed8c6900f623445bc8bfb077e0cec3948c291b56081440488131056227c5fe8f51171e3a043bd8e65083a3b5a740c6a529824bfc4814e65aae24bfc4824c69905a17c4453472991a216ec1a883530fb6215413982a7053e0aa4394882b1cba202c40488a71236098c2c5935e8e532fec19d8b79077e09845fe8f51171e31a4409882d1da6227c1028e6516c235348dd8bc50d4a1ca43bd4e65840a110cafa8ed70ef535365bc8b6124064adc06781010216058c5954c6997fa071c04d885516162b2c5428809114e162c03d819b119e4a1c80a92f7178a2d845f48bd325fe15c4302835b1a6a45648ab84a50d6a3b8a2ddc7db10aa2fec45488af102620a44158ed30b9e17ac2f98be917fa31a400a85bb105220ac5fe882f1da6204c42a8cd110224bdc5e992ff120a240c20e86a50d622ed431880f903662d8420c93e08b771f6c42a88af0bd622a44098ed30b9e17cc4148be910562ff46348015174620bc4688b79100a35347328c29119e16ea732c20517fa09841398263008605fc1df8e651a622ed498d80ef2ae2071497f8e809a9b21543ed88a9100a3b4c45785eb1026173c2f9882917d220ac5fe8c69002a2e8c3e0882f11a22de400f82e102fe0efc84f82611cca34c43ca8797176a1304117931b097e55c427a851117a64bfc5e28605183635345b08e191655399645988bb120a39941cd509f91a22de41df8c2909ea12e471b8bb5263618c406780f9240531a65d182771852233c27a851528b212f463482dd171e3c744818e3723ba1a945da8b6101f218c26d5d2f725f10ed611e83b506b636aa840cbb50d622f4a83dcbb10d622f3a822c86110be00527d3c8ed0f86) (ReplayFast.packedGroup 6 0x170c76e8b77182f518465291a117861a940e08d8b1b0236a408084c11742033460b4edd960e2b1c01b8bfd1502066c76e5461830e3c2400a8ed708f2070c20d8805054d3b761e5846706b62bf4952924719aa1274919821503f241322e1cde305be4ea40f788110b8648ec048944328c22dda3b1d197030e1d8c68381c30d391d8e8cb8187192a20d44188c5d295e024c30681c10ec53ae68cb8187106a3ae440286a3106a465c0c38833250a552476b8edd00293ae675c95c09dbb00dc0198833232e4a1492d8edd03820e2c1d3821ea95f31742b686a3036e063c03d8ae90125516e2fe8cb48787070472f86db01e20bec1e154158c6a1d1437d945b282952862398ec1125d523e0d381af0ea152164698bbe8e5b1de43bf872d0bed51fe07a86dd0c5951de20e93469bef2fd44778df728b700dc5e6543981ee50e2a20cd1b1e0e48e44045437977e2fdc6ed8600a8570eec11a5405a33e111c6218e5f1225500e042808710a1500607b91b0a70307fc3a95355848a0b22934d0450f6d3a2e7458bdca4cf119c5b04fbd96da4d545b44f2197be2d1c7de8ba29ccb06fc1838387089d39169ad8e5f108e49a2199c33305092bc6233849a957b21ac436801492a305fc20d47e3845e419a3ebc17f1dae10540f5864c81fb39943eb8951157a03f49c08bac829f053c1d740fd918239943f780fd0fae2e6a07ecf21157a03f43f18bd327f23d7c4629371176e32dc5e347e3957a1f8c73287d726e22bc45eb47e39cca1f5c3f18be09a5b51045da4abd918a39146968abc9c8b39943eb8bad1cca1fbc3eb8b9b1cca1f5c3f18be112a22af493386a51e42391255ece650fae1fc43f18abc9f232d845f48f91171d3c8673287d712a2516c1374d2d92a23c846964e65905639929fcc46117014fce3008b50a7df03340495047a08e2de251dcb6314762df2093cb8f06ba2d82020c127008139367268bb49ccb254448993ef0dd21bb473253ef918a231c46188c112a2244c48a81c300f64d7c1818f9f1152212c9f786d504f23d7c4988bbd0e1e2f2a9f7c9511152212c46388c11f3e23149f78f5b04f23d7c49853ef91862544a2d812c8fc71f8c4a887fea7db111481a8419019206cc1e153eb95be2a7c04553e18fca5212518c8311f721ccc51853d387ca56529dac359282217149114d0f922e343c48a4f7596a23dd4382803716c142be07990aea73b07bc39e539386aa22aa9bcd379089611346509362a6f3252c97c533b81e64cea9b1ce5d1f494cee1ee838a94634f6c48c40ad81da0e3a007c0ad10624c04640800f038628c298fc84b26414be648a8917108e397295bc0ed0125497e4238dcc9a5734acb39452d8a5a5002397c72d0e5d49262e5873ca2bf457c1c451d398821664865472f8e5e00528d2c3e1276945ee0218bf0a2e7216442d8014a29f4bdc7d1512994ce0dec709837f06c210cc8d35123aada1eb288ac9531225444e3c1826a811f4a4c937808ea15b18045df421f8136087a6ffcd51099230c2444c8571056200442d8859002a22246ff880303ce10642434dff88b2212c23c8dff215a11e478e884b08b224a45c750ad88f21164409884b0ab637fe5fe943f215922260f081ef1096204c3069437111237fa856c92917f937fe97f841d120a4bfc5fe8bd11bfe2f7284fc80b0b8a203a7abc80b102216442b84f0988ee3c22790d35f12a21bb49334ee99a6a2d82765c09b013a122a01ac3490f9638c440980349d2f4c046d8862a86e70dcc30e4e818832104c0f3848c9ccb39944618bd69ccb13bc46188c121ca2fc468a8bca9c8b13449e94df588fe11f400a4dc997be37d45fb4db38dba09ba6d5c661129a18b48458d4d81de024a1dbc35b076d3516385910498bb35a462e80929a0f0b7c20c4cdbaa1e20a4b4988431012202c00a93ed2ce23174adc81c1229d31862739378948b141c2a3c4d90a8d0ce600a827b26da21a419c494da6364e4a452d197113f1ea43d3825709d201ea44dc0f90dce18b23b6c30904b51d963ea927e812b02545e445bb92062ff2287d25314e112f67868904866307b46e4431990ce0ac6434801485533d7c49340958f762f32049c0930129025e3008f130c81025604b80950029083e3878ddc81434bfc481933b1785010e050881310562ff402182058ab62e3a08dc3bf16f1010e050882b17fa3b4c4168813040a2f7c4688b7910aa0a247488bd3030e010c08d881105ba0aa421a8b6124b60ac4246411b90562ff44098bdf105221545f48bfb077e3a445e98ed3033621c45858a85100a4fac5b0835b237629bc75386bf1299010e0508ed310562ff4409820517be21544688b7917f60efc7488bd3030e20b402187db063222bc10788052286046c9f582772a922d8428e841d06b63a12107cbfd17be3a445e9818710220b74154843516c2496c246820f013658ea18cc0a11da620ac5fe8813040a2f7c4688b7917f60efc7488bd3030e20b402187db06a2227c08d82a9086a2d8492d8331056307bc35142a99b66242208dc85510562ff47698813100a046c2b6856f030e4fac00a8b61086a46ec24d86a508b21a747a68cdb0e6a3c8208dcbdf1d222f4a050c04311a22de43ed885517f6229c454833b077e046c5fe8ee90142162c40440a190aa1f6c02188a906a601ec08d8bfd11a22de45fd83bf06a2))))))) (q (q (q (q (q (ReplayFast.packedGroup 6 0x1fe61dd87f89bbf00e4b324dcf87a641d265cd021197136ce47c95ba8007000c8814cf5a8e233d21b7c6db06dd36be1b68ef6954700dc5514dab806e373a1b4c393245503061b180c086570cac1b4496390aa3ce20cbc6e512c503fe01b80fe81e32194404409381e2024a0c1c183012505f60be80928313062404940e781ce024a075c0eb012503a60748092831f063c04940c98192024a059c0b30125007600e8196832700740c94199803a0662097c01d025d006e00d81929ad323d452c88f314d21c844768a810daa4ecc223869d031a54c400a883924f133d659f8b23173633d45f54d4587a646fa684c6b11669341659893c917112c3e5928b0f1f9e2c5266acb5917da2eb4591937f296a2e1a624c6a72c2130d62ff910c986717fc357857d0c2d305e07a86e71a1130360288c0c98131c44578c1131b1528de5e88bdd0df62f0a471c0cf00e51e8651b8bfc8ec7499c5a446c996e22cfc8da8b868cd32f741008b2882671b9c6d5412d90da1cba077d3e3175903b68cb822b01da03bc099812d1b6640fc07c87a511c618b2099c8c301df03bc46881328c934fdc5ef40ef81de0c444099529006e20a4188867b0c922fdc5c78d9b150a1b22324c0ed006e20c41158311015a20d48cb88130c922e0c4828e1b083a2df499a92628c9300dc418882904560c440568649077e19a2324c037106220a41158311015a1924334cb7316da2b6c54d8a5523ca449c8fc91048c93204c01b8831105208ac18880ad12061a94482841d01da465c1b1846d0c96307c90c8fcb19763b0401c926303ca19245368af3175226340c546499c3629845738d4481df00dc418822b06222ff45c68b770ec62fba076c037106208ac188864911a22bc43d083110456204c0768b8323ba2d52076c8310c9219a418888d1006e02b48cb881301da51fc32a80ef23ba2d845a88d05169103be60d8b4a81db00dc324831111a220c4414822b015a465c0cd881301da530c08c925d14b22b7c54f8b4b16c6241421d89031d7e479482f86bf186503b641a8669266a19241158311106620c492a80ed049209cc46787ab045a139c40286792a4d03b641a83110cd203b499a86490456465c04980ef0c6218b427388cf0cf12bc646186488cd32bc43248831181219a44618bf89813230c5ae4af18c9220c4414831115e22d6c5af8b4b14a22b5c4688c8b16912bc601b822b10621924188866911a21e865c68bfd16ee1d8e32588cf283119a601b822b10620c44056961920c634d2324c8310622204ca124537a982453a16dc3bf16e506160c280928457005c099c83117de0c4432440cda5064adc1c540adacda3c745c64017906220a441a8311232e20cc05680cd045615b4402880105b6233c00b827b003e006c01b94c1102623441168133049e09243d0946b29721edca3385fd09ea145460b86410df21a7458681b11892042c334866d0eee14dc0b24669a9622c441e68b2a85b708ac41a92f6845702b441a94c106220b6c33487630e4608aa3b1cfa3002d19a605688671b5e005a16dc2db1519033605688352982465ca9880cd054e0eae3b18016819b20d4a609531232e58e488380ad003e4bdc4028801002e09ec0668629207e19a432287b70f4208b2066c7a5045902b641a94c10622465c056963901da024c0c280ef192646644688f33019903b62b784e1075502b62e1883529820c448cb80ad012635a42b794e50df21c84350904f10d206d457888d101d92bc655a8eaf0f6d03b61888037106220a427a80ed17f62e2c3258b7481db204c60490a51fb253a45d940ad906a5304a989197030a1a743508801106220a418888331026377c92a87a111a200dc39086f9030a2bc407680ad19aa0332578d46b29723c745788c490bfa241461a841d1d7208247734eb99e62551a6efc18529821a743938015006e1c8437c88d11bbe03b406681310412071466ac41d0e4e1c8437c803719aa3c744824ddf982e1edc13b8fe92972519c26085fd1b16040489580cc982f13d460b8d2d97863f645d94c1795e23f645da8d2d09d52bc65e28b6916fe11b427545c38b8620d44198b0d12cf4d042774763a6da2a322e1c83529821a7437c88c7062200dc461953d20c90c4641a9197030e3ae418884ef266a170cb1c93411b5603bc9218d0686231d8c37c8eb9232e061c01b883506221c84a6087270e46005416e86a10ade2004aa48e751e124fec20e809112ce2fec5b08bc516f22bc404980cd020204c46c58c1717692bc6a218ac7845e42e24b3c76306221c9c3919197030e20d4a6080150d4215bc16e88011cea0244aa4841d27f63c243908eb9106220a437c8ac717ea2d7c5bb945319aa033404994430492259c5784cd5978604040988d8b1766305e33191308623170c188803710623ae43b191971026305c0c3841d1026377c0f78cd51e47468476ed5490029335635280371c4e5a4260bc9051d5224249fb8c18960f378c9d48c6a958f2014791841a8b871d8c8cb8187106a170a188ceb9106220a43b19197030e20d45fa8bdd17f20c445d985c3a66a1a848d08805083610649fd81ef1956191c39e4311960e2b1c01b8bfd16be2a0437c819b0b86305c5bb83b9254a3b742338431262e3354803831118213b761ad87510e9e1564b3d4c17830e170c20e8d070df2305a2e1c6f9030e) (ReplayFast.packedGroup 6 0x2c4445b8c5b24cf233c5a8526384a60b0a930d56317d1497635b8984a4ab2dac3588b6691170cdc44552438d62329a91bc9570cc223aa8ecc6050e22042431f43718d620dc28e5c3e528013af62358ebc9dcb014416285f30cda3b942a884b901d204740b445478a0a151a8d4c35f04854456235968ea19f0f748ca43fb8df61aac48382f70c0a18fca478751219e22fc34681cb017e34f41fd93bea1f74c6c9304ec38d6e3b0a866c605117d40fe82280910f6d3c3639a873100293bbe2608f349d6f1c6491b4e878e5e25126bfc7d90bd2229a6a7c74f0ea216046a74d7b9a7a1ecc11f879c98ff07240bb422380ce161c2bf8dff2016088a633c4d10f8222e43cc8d31047a08fc11b8f9b12f234f42c385810c3e14ac06e804a981b1f540574adf96961ce45c58b631c8254ca54fc3b906b6486221ec43d1d6e241a53bc4672ab9295e38a846b1255282621a81de92d71e348e549679afa185c62791a89107177c44347dd8f52227c12b824f02651f2e4678b7e8f7b1f2c7184227844e096239cc8c3170d1cce385967e8b7b1ef42ee87051d923f643df87531266213c0fc898d0f650dbe8cf90fb260109769898cf8845717dc04d85bd281d054611b87dd22ad005e00b8b8d015a00dc7864017802e2e3c4a5873910ca2e1a00bc0171ebe1b5488a8b8b04562554087891906de2d2c0a88b852ad61cca0a8cf5f0daa005c88a8b8b04562554087891906de2d2caf2856702a22dfc5be825d1b021304268859f0bda2dea1b7c36d1caa0dba115c01714ae3d7a00bc017119a2e3c7af822b1716254c53584ee8457005c4668b8f1ebe20c45c2882b171220dc40988b51166043c5be825d04562d2c8c78c2518ce1862115c3cb0456234c5bf401796c6259c5c583bf10622e1441587451026308c0cd8c7f002e252c441401791662e243ca8c2516c622dc56f8a9f171e3e7c087801729aa48c45be81d9123e0a4c2698d832429220e4098831170a259c5c58c7f16c60efc41588f912222d2c9868b89116e22cc52c8adf153e1d14479810f11062df24b3cc2312a618ac0df88c1171e259c7af4739806e3c345c6862b083a1bac4888739102620c4611860d037e2e145c48b4b116e22cc56f8a9f118223344648b8b1806300461283790f2a130429f863116f91ce631590cd26c51bae42b8cf10dd63974a84862a84bb25ac12e8b7f0e723d7c4658b8e8e7300dc39c496b98fe22cc7b1473992d62e3a12ecc7f0d4a23e452c8adf0e8a22d4459825d192e1e643ca881305ea442c4798fa5171d097663f84c109a2185439c8b4b0796097239ccb7b0d4a23e452c8adf0e8a4c049b8894b17122e3c7af88f30e72066c61196328e73442c3658819068e284c4438881141229da12ec8f9116e09741bc88f3083a2e3c4a5862a84bb2e3439c8a5915be1d1445b88b317021b546068b8518fe33ec115910b047e472c3cc422b916e00dc36a8c0d170a31fc5c7873915be2a7c45a88b31afa313c30b827f15f210743cb8813123609749d6822a99f722d44598f631ef131fe3dc87bb0f822e245c38b7b12aa20ac67d4c0d8e663a1c86b4739916e037c39c496b91ea1d864678b8686df23d45be822ba87e3d7c36a88f5222a2e2caf28b4b079608ac5c288b712aa2e2473591030f761d1452c8adf153e23cc47688b51166220c40b8c7f221635fc13f425d91ea50fc1e588b712aa2e2473591030f761d1452c8adf153e23cc7af88ed116a22cc37c87610e421d6c00b8b7f16c6362c4418101102e31fc88590a301ba315c58a8eef16f63034598422b8daa1ccc86b822f083a3982087c8f517123d7ca1f88b711661b6c0878b8304562464489825d06de1ccc27492f51cca1d6c88e436f8db6246420e89130ca635eca7c896b0ace0f2c1b74d7b8db64c7488e875b275925ae06794f906f2159c1b7d5e51695097636d920b2c961d5c331876f06de1a72115c6db102608ac41c8c23170a14dc3dd87950982482cb25825d037e1d6c6bd410f9ebe50fc47a891d11ae1d14087920b12d6308c0df8961233d25ae36d940c821f1b6c5c488b311ae1304a06881301da2e143dd8794802f2e0ca1f8f5f0daa56d4233892f002e2d2c5c1943f1ebe1b541df88b711660e4c5c492a5021e2e144b591030f7621342338a5915be2a7c81f89cb139e4fac955810d039656ac6ff410f8e66435c117810ea07f119c3dd8d932556446c8e2826a802f2e0ca1f8f5f0daa24741df88b711660e4c52c8adf153e4dc45c48f9f2a7a4c5c425884d23b2204c00b8c23170a066c3dd8c250f2a53546c992310982446c81f8b7d234e134c081810d0ff24852202c405116a3afa8ffc5b523fd48ae2ee8d49110e0a4c8ffc317131946fe3de8819047640e28a7c565016544c62ff88ef0d1a1a249c48177010e155a895c2531cb9443636293f0a20f033c9f751058d8636042c28e26a2072064218823f22ce3092733c46b1ccd429642795b2a0eb01145c450638e1600c43a8437186e201ca827c36101ae0dea777c23d0f76471495987990f66132c4ca89f31ddd1f7645a88b9117a1f72798c9cf04d537fe6f287970f2a08dc6ff4ef796de1eec5b9496b980624747cf8e4123fe53545b18a9b16de2d2447a8d3f230e449c20f9233046e1274200896b24ad3b9e32892fa82fb01040be93ee9d73198c316908b01d5)) (q (ReplayFast.packedGroup 6 0x306c12089c7146905564b08bdf02da05541b487871b822ed41488d491d322f4a6e0c96106de05b26b7ca2325a935263538d6682ab05b44b0815506d3003c5f4415582da25840aa836f176905560aa8b8f06d20d8c624cd2716f1225e3808c4886d305545c783691f162f7c5e986a70bfe186428f88bf17e2233c5e98bdf150a2f147ad8deb21460034344487d8f0649b21b4d30302db05545c7896117f62fdc5ef8b612986557c093841f02da2ed41bc80cf233e34a472a8be910fa225c36d92c906d2349e4688bf0912f2fec5ef8d3f083e0de47c588971eb6343e4678bf0912f2f4c28f80cf16162a145658295112e2f14328862d0c5e1a948fe8e5f0c1a1d446c782fd03e62cac9bf86751141225e3dd86051bd6428c45f800d23861e3434486a91af521f65d1896117be05545b094c317f6557c093816d176a2e3c5fb8d2917d2467c72a841f06f2033c8148b0b159621f444b863124161a946e48da9165619547ad48978bba1eec26086210a4a244c409964d1a920d042d990dc90fb18b431791fd09d905b65c7841f17f6183c69f8379045e035c0b68be90a6b20c464087ff1f72244c9de87ed1a4d05b65c78bfb204234fc5fb8b0b150a2b2c3dd9103046e2be40b686a50d7234f48e1887c82db14d4758415597f62fdc0b68be912c24fac5858acb02aa50145da8e4d0c2e343c30c8897116e24445b0827f0a7e10746e09314912f25840aa94051c9a2ed45ef93eb17f605b45fb8be90f76186493880cf1a1e2f4c5858acb1ade02e406b80d3016e47245b08b2b0d1a11141c583dd07ca1c0437e8b79112e478c86e5271a80a2ed40cd80df1da211145b04d0f8762557c1eb844507162cac0798d0e9adf0554a028e4d17d21eec5da8bdf0c2e2f4c06383f716162a145658f7b0c32033c6b7841d122a343c0db8d0724e2440c0a893bea4e310741fb88f916162a145b0843f206a32c4177876d08b21284a2b96409adf39345da8619019e185c5858a85159635bc5b08445206a2454687822f102606dc6128cb10f06116493891a69adf440c13f88bd06be469c30b416d92c24fac1fb8bfb17ee2c2c5428acb26b635bc4188d2919021ffc0078bd3176a393420e935f0f722d84aaf85731882166430b8c4f0c3220248658fb901be212c3f6822f02da39841bb834706be4efa9f5c6a5018f031c48953e3902a29ca9dfc975130a26c44b684a903a94ede97f8f45120e2ff2153c1c3037e0a9c2b793eea75b1b440c693a78e4e1a720d3c1a70356051a9bfc01f11194dbe18381bf00f54db6124825300f60614a485313964a2dcc9b48bbe870b0e1495b91970f514646058809d244540ce2988164a007419c418956d0f4e488c27284db013a02c44464f5389ce434a785cf0908f20052776c24d00f5344e316862901ea308c9ae4a8f82321ce252dc0f7161d29265ef8ce517ed24ee3d684e1012524c60af92e691d730f4683488d9016203c2e285708fdf282c2ef46f5a05619ae79e886e8cbb2f2c69285c78c022ef21f1ca8f04dd06f6409884900ea0c2417f830b071e06f420992e71d021064a228ab1013203248388192837b24ec39c415f882611e423b801482b31fbc4ab85f30b8e056403c859b2ce505662e38159037a19ac3f7895711d617cc1f1917f0eea057c10382091ea6460c00a84b91a26336427843e38b8e056433587ef12ae23ac0de83e32a0217cc07e88c111862314137865d0dea01d410496730efa20a497f84f1111a007c52d809d1dda087c524488d8df21d0c04c8ed7274e3e44425888c8b8f400c4ab85f30cd61fbc47581bd2322057c3be85c70df21dfc0ac83e301fa230446188c504de09e497f8743013207bc0f493a710962234989882d24e922367cf893082b306f433587ef12ae23ac2f9888d0c5e05648c8488d92ae1fbc46288c3037a19ac47585f311821364271936d230605640af9341271e1df4446809d01321d0a446d3a71e1615c4819888d05f2203a9b6d181013a17249d341bd8be6255c3f7866b00a6230c46281bca62717cc4ab8d13149222c2986cbf71a922f7a084c109020a304a97bc09d28b14bd674d8640a59703a49f740e581ca36f2941c10102de4fba8bdcabb15f629d45b88d25285537266e48ba2a0d32154405504789961e627f5d2b727dd3c8e3c388d722f63d0a62fcf23031a317a7e2c43b20d2459a655c3f91aad300e4688bea961f0e3412b8cab07152b5e071800728e504e627b84ad229204e429342b19bc63d343f4818d05612a5e479936e9447397c2258e5f04ae0e3c72f82570dde328431387ac908b2064612436991ae0fc460183f7108a00dc69f8f9f208e04641b4822f230e098419d92cb1fd602bc1604845883e300c1fb8e4122ea34fc1bc8a232c7a21145b58b1316da2dcc06c8efb2052080422e84a31a963d2c3a987550dfa1aa463948459a7e08bc60183f71c82107c1bc88d707e2116c7e28d411c9e461c09b826106762c3c16092cb0fc24eda046c079108a0232094cb590252233c5a888c916c21d8c3004129a5ea2d24a1a8b2d16a6499c5a48b11021600dc5b0928310961d8c56b8a51152e1a1495083a1116e22ec45e836704c20c8465a8e690c8230444c684f51aa21edc25391490f722d3409487d316b62d5c1a4879523de1eca97ac8c316b14a0e48e876312522d2448e876316b2) (ReplayFast.packedGroup 6 0x2b9c478842b0cf6366c8ee89070d4a18b431884c115a631d4383879115e6197c0514ad3810201fc03e805d00b2016c1dc8adb11a22b92383cc750f22028c7ce86510e0a2baa25ec4bd15de477440983cb0e0e31d2551c0cf06fa1c1e11781e2897b10ac1fb867b097a204c38348d7a05a4662383c3cb09de2b9c63a8c2f045e130427387a90f72028a277cdd50c1e1ac4577870709de2c0a383c42b06ba1c1c2fe861115d60de446983b915b51c1e3838ad306ba10ac35891dd1026235c57788f1117e2a8c06b837d045e1e2c57b8c0d1f0a1eba551c8f106ba22fc8ee807f00fa016455189af13ae05e411282aa954723c41ae88bf00b6270c69f89c78f163f8a383c6b11b36477403f807d00b223c4215835d079e11841bc8ef919ce035c3088179117e26c463b82248e03139c32f862e8dfb1f3429344ab89564152256c4ad0d123f642bb800d1f11125e627861727ba469a057c497118e02ba321c6430c2d02be057803717fa125c3528701006a1bf445a8f1d2d26543c9d58479031a5a1c6f186f90d2635cc7869043176a2f14a0986191fb2130406784f5097e4fba37ec037015e2ff43808035092e1a94483841d289e5a4ca8793ab08f21bf2380c037015e2ff43528701015a271c3834a498f922fda383c0371dd11c0624b86d729825a3416b86970ada3c2c20d40af892e1c1c46880ae899b063c20c40af806e41940574497806e2fc401b8b790e021a9433d8d9b11862fec24b8bdf006a21c43e7870717fa29245b084cd06b610d45da86dd1d0a31b2266cb6117fa2b2c5849202892f00dc5bc88c317f61c043c386a5150a2b2c33d8d9b29821b5436889c705c62ff45da8b61092e2d1c2668ba3119e4f045e284c11b01133621a835b1a6a378485c88b501be08c426686170986593a24bd4c104a6125a524c037138e2ff401a87cf237a4cd407687a70982233ca0949c7a982095c24b48478bc60052380c0ed006e1c045b0890903c6094c99a84ef108e2fea484d065168e0f3c5fd4701876200dc5518a4904ae30fca609065006a1c0448489c70c1a56c2524ca4907212a8e01b8aa3181741945fd4aa3838200dc46b8aa304ae01eca60859d0b3200d438087a695470ec41c48a498c1a078a4e3c909250a183499581e292130ec41c54847806e0db4aaf4707987e211c90f80370daa078c953925f060e2a8ca6147018f9e02ba37eced72d0d0da62ea86fd0e9d05b69b681e282ab3e8c39e869a806b055401a8ba302da0da45f487070e02139c3248bb51c0e16ea380cbe917fa1c045ef470797462fa45ef8bfd09821c067488bd30a5203b43d3436997ee055401a8ba302da2ff45fd8bdf0f76156c7488b8f17a60da43808dd11c5246ec48488b5045e2d8420e84390e0e2ed4a2a86188e0f13045858a851596302c1c48b2b071e0ec41008d8f019e1d5437c8293028215f414081d900f231cc796470189822e8c5fe8bdf16162a1456586a50c921aec36086bf0e022d84aaf843527c6307488188b5116e26146f0897d133a27bc067804f09aa18cc004865101c62f141008efb1cb2128c85a8c728e031afc36086bb0d4a13043dd8ba316162a146058b2b21fa18c41eb8201178a033c8d58147130a25f44f7804f09aa38c43a390f086d32ff45fd8bdf0f762c2c54283690f2a1e741b688b30f062fc411789051ba210740d782f30c921afc80688d11cd90da63dd8b6125a230720b6c03502aa2fdc5fe881517d2207440d8813174605b41b485290f4e130468794128a531f4c05743698c922ed45fe8b0b150a2f4c97f8e4d120e185c21284391a7a261403989ab13de075425484d682db2ff440a8be9102637f45f8403582aa2ff45fd8bf717be147c0b68be906d2204c40d881d0a522d8401a81e30f5a2f4c7a293b7098236a46e4841d1a923d6c5958bb527b64f3a01ac81317be1f1c2ee8b0b159608bc12a8257168e0f541a48e2b006a0a5c42583211656098438087070c9236a43aa81cf0b6a4372380cbdf16162b2c5e98f451b521c0437e90dc8e0f03dc28f8809266a15b431893cf28b23abc3db8bf08a532fec5ef851f17fa2c2c54283cb086a14a4117837f06ee2bf476692db019e0d845bc89850d4a192435d899d01c618b446981350cf114a65fe843503c64eda1b4c16d17d22fec5ef815517fa3a445e9836916c2557c21a8c1b1cc208bc24bc0ed03c50da60b68be917f62f7c0aa8bf70f8e147c7908bfd1d222f4c606918b02da2fa45fd8bdf02aa2fdc3e3851f1e4209545fe8e9117a630346b5833b16162a14565805516560b0c16482011b9209841ed8a490d821afc5bc829318e607640ed907882db2fec5ef815517ee1f1c2ee851f17fa1e1c02288152ac62f4c6b5930d1e423efc5c78341068e05b42608291098a133c1b488b3116a22dc9ef8497068e20547df85dd0f8e2c2c5428acb079610d48dd8de1046e1a9436080cf1a7a2614319896512fa451c05a8b2b009619542948bc50b6618fc3838c72892f08bc28f8bdf16162a145b08e19165608046e48a490d4a1b0437c900d042631721b4cbdf17f605545fb87c717fa147c3c385dd102a4c347df8d6b06820d1c0b68291099e13045858a851596306c4828dd116c2125c0d784990d4a34f452490f50c6248ac9e380cf03b20504595416d902a1f1c29287950f3a16cc459878310a6))) (q (q (ReplayFast.packedGroup 6 0x439c478842b120e47742c383c901460d744cc899f135625d48ac82eb15ea2fa420384710d0205e2053c35d08560df44788907035a47742c380271c7209e405188bf014e0f440688ac317ca470cb0640a786ba10ac1be8e3904f20db40538be520c20e92053c8f10856241c0d691dd0b0e009c051835d22b2455c4ba89891362267c4ed8ad71b3a1ac405341a3879209e405188f108560d748ee89072426161c112860f034619ec35b82ab1c720df401380cf186225d44c4899f13b62b5c1e88ac317f63d545558bc11966431c30042ab834610ac13c83c910e223c4909890723ba161c05186b7005226244ed831b02ea1a044e28975133e0894307881506ba0db41fb88bf138e0a24566943b02322b2c4848be90f9242441bc84b30956033c56b87011c1e2e8a0d1c2250c1e23c421583c9120e47742c3921301460db4155846f0052068c14483cf023210a43a2908283470aac23791dd102a23c421589072426068a155c3f706da09e41e4887123ba204c40a88f10856241c35282250c1e161c90980a306ba29f45e78be52876194c4a38c0d0f521e9c551822f09d2425c1be816d035a25d44c49083133e276c3a28ad7026a191c33c4225814609e41558a7d079221c45d8818b139226ac478910f17f616dc215890723ba0d7456685d306fa184406b80a7117e089420142ab8b6e0f2443891dd102a23c4909842b120e11bc33f8bb5159a068e2e981a305560c6c10b91c113ad174e01491dd102a23c421589070b0e484c051835d12ea262424f89b1138a276c45f82430636030c2e9467f88de00a48ee881511e210ac48385872426028c1ae910f031626244d589c9138a0c6c0538379079e090c00385d3842e542a053c8f1221e10ac48391dd06ba184406b88bf02f2074c053446f91e210ac1e4890723ba161c90980a306ba0db471c837d07a2009c0d68975131226c44cf89db15ae184406b88bf014e557c112c46f08e208947ae40a79df2339c05382248b6f23c42158279079221c448391dd0b0e484c051835d0cf6077c35b907b176a29845538975131226144cf89db159a12f471c837d07a22b5a25ec8f10856241c35b91dd0b0e028c1ae86fd15650f2613c80a311e210ac1ae836d07ee1c1c8ee89070b0e0f241e58c8518ea0de421482f512ea26244d8899f13b612f418d816f016e174c0bc81df18fa04d42db8ba529d2233c66a45d3810a117c277d0a91df112f61ae84ef0e0e0f241e58c8511e210ac4838429014647742c38c7505ea01a451589850e8a183c84185d3157e12f441145d391e210ac48383c9079610a4051835d190a47742c38c7505ea26244ed85d3063723c4215835d08060aac18d90a88ba723c48ee84ef07920f2c63a82f50856241c214835d190a161c051860f0e8a420c34088bf08560f241e588f123ba31d417a890708520d746428587014625d44cf898913b60de43078ad7138a271c3e48c311396322c1a48fcf0946117409e826c8b6f10ac1e483cb228e23c4483842923ba161c051835d190a31d417a898913b6271430288bf138e086c6ce91170cfe256484843c9879223c4215870704f2241c8ee858714fa00dc5e786b701462fcc9098c3110da117c561845d1822168483d881517ca26244ed881309de0d7463a8379185e42a406784e71542101c5558b9f10961a0c33f8bc10ba616da1e4c27910da116c5ba88f108561c1c4838037179e1adc8ee8587014629f45f992131312276c4ba899f03be0d741e383c915ae234c1be88d71567127c45f486d8e0e09e401b91dd17e620545f2881309de3be467382cb02de202c407886b10da488c00a8c2f0792514c9bd8b2695571a948cc907a93bf2ebc40a8baa8e0f277c8ee881310ae233438349df93be23c4215890723ba161c43880a306ba0f2c45f8c8508523f14926903c93bf23c4215890723ba161c2778745006e09e4051835d13be41ec1e58d3f190a0de421482f50c22420c4c28aa70df9277e30788cb11af13bc3a2803704f2235c478842b120e47742c380a306ba0f2c69f8c8508520bd484189850c0a2aac37e48d7979e18145e0478b958629f4609470784f22dd422d905b1df11bf6340860b042e0aaa277c42b07ee1c1c6468a6d11e2241c8ee85870d6e028c3c58c7505ea26144ce898913b60d741bc8ab311f200dc6fc84ef1e2e183c13c8f5510262b5c8a38c2f098213a427084e7111a2e5c16584070d0222fc24f9091009212cc37e478b885623c4483803704f20f2c7aa4707806e23c4215890704f23d541e588f1006e2f1c7628a6911f210ac4838df909de3c5c30791dd0b0e204c051835d18ea0de417a8989130a34f44ed899d13562b5c8a38c2f09d21384728888c89df00dc13c80a311e210ac1ae84ef179e29a45e394ed1d8a477448391590b0e1aec6188989130a277c4ed899d07960de493e8ad689df00dc13c80a311e210ac1fb91dd120e456464685871eaa1adc5598a6d130a12f6478842b06ba0f2c69f924d2931127e17a93a5138d09e60528278814f02140bc40a59e0a204c83e40a381462c0c05288c11615029605380a50856118424f40a388560d746bc83cb07ee10ac0518aef191a2bcc02e805900fe020402d807d097a2adc2778ae711e20d7463a8707117e181446b8aea8e0f1e2c8ee40a380ba016403f808100b601f425e8ab709de) (ReplayFast.packedGroup 6 0xe44b6424d8072259211cc03900b230420f1c03900b226420dec059007226320b6c03900b225da0acc03900b2261a045c03900b2022a0aac05912e904ce02c898880d3016403440ff80b22612061c0591861029e02c8d3c814b230c05288c120ca05640b68b59014e055483e8738814f030c0528133118623143be953101fe19849c5826f1182166c424830b014e21bc40083371432549a053c0a50266230c13780c3118a03fc9c5859b10920c1418588c102b205b49a086610efa419446394411e0e029c1fc8c9318be1be4a9e416d918a230c07f86612716226c1f3816d0b3658bc940416d87ce231446180ff0cc2226c099877d2a624d0413788c10ca636ac0498567048e5074943866b21a9056606180a50266230c462877d2a6203fc330938b268209bc4608159113605b43298dab0126159c03d824b0de905b646088c71186166c0de41598186029409988c3118a1df4a9880ff27164d0413788c120ca2d641e68739275a005416e93fb02aa166c03d830b0472286483883371dfd055646188c50efa54c407f93ad002a0b74099934104de23043298dab25d249e440585671aae4dbc33580c88187029409988c3118a1df4a9880ff27164d0446090650b864d2c27480c303c61f74554936f101621bc93c94b70e7104ce46288c301fe19849c5877d0266170c9a5908b09d233b406187dd055504ce46288c301fe1984099832f0fe248dc4a383e7158104ce46288c301fe19849c5813328fe05641f48cc28267231446180ff27161df4a9891810cc2014c8c18ac11a36226c7d180fda2e63ce2052c8c5118603fc052866501fa43944609065118e055409985c10e7104ce46288c301fe04cc4444155977a2f5c9628bee81fb1b6465f40a5814a231446180ff01da078c07e93350ca601c40aa856700f605b407c824f11e20614821949082db231446180ff014a03b407e933500e205542b3865303c605b403d88c104b22a3c1408187273a378a07ec0a501da078c460825304ae0bec12683071856133454740a5814a230c5eb88c5177a230483287051186231cabc40a5918a230c07f80fd0db6029446d964b1a3636ac350883911cd04ce22489e902652226746807a8a6f203c4088ed3111225448b9416d82da094c12490430d3201ec6a693ee85572aa446288c3111a202c3be91730556487c29b43e9918e230c1f4917282b30cbc0ac466f8b961d0a1f4c05707d219ba3bec6d101fd19be07e88c120ca2d6459f917b17dd0fa610389570cde0fa4a80816b112207b43be4aa39b66240a550ce531f762cf254dd31b1c024c72535d31b2331150e2a18b8a8b6b54f45f840bd80b200e41b18c1f0c9611b47e591d7243216d47c1808b017a276ca4a4a5f93f213f2512cb370f922efa0e8cbc31afa2eca0d0c401081206840e849c7966a1f245d7495991da4d4201dc5ff1fa900e64e38acb12b22b0c55d803b0072234454d846720f1271e4648aba92b3230c55d49538ca243ca1f1cc3d05be4352137c26f0cc2254c1f1494792ae09bc36893410cc217cc8bf81b922c905161b28144921312a47b4439780b2362c088945b125625c41cb913291e306149f748d788fe104c20a817f0856308c62c880890db05fc9a348239eea2d523fac7b90f4e3002215c2df05ae06240bf856500f50f2604c809b02be3a02040cfbd144901fe552825f101501f640a8bd480bb1b0c7bc405b80b200947e0804e80b3016c02c805d00fa01fc0408ae508560f22383c6511d251bf6511863109d2463c1c7450d820214322dbc9550dd510ae21585b728611a0e0c1807a8857020403f807d00ba016402d842b1616232457246818d623602294cc4126bd10ae294842a8cff198c9c780f51299174e1ed966a8b6f14a41df8ada8a53234457d44ef81ee3864128938e897b3104404446f89b218a2215c46715b510a6414906887d7419c1f5925f10621e9cab690030b1a51b472f95e487d7372cab543c991862c0a1d2c80b115238fc192835486fb0bf472e431b9e461eec5fb42eb845e4f7a155d51b274d09e652f8750847303b420c82ff18a908c62b7865306b25302112c0ed0a52334a10bc2170d6e1ad44c44217920e240c21c881f1311074e32f8cc0834701ec98d8cbe8267061c62f40c38f4e1ea4274824904a604cc03d40bb9c5a18a2053c7f507d651fc02880eb26aa01ea052d40514d5028e66c883f2859000e0148989145234f41188f9b01ae22fc0018238800b09e41e480a517f60014215835d12120de40538b47200a53b401481a3014623c48ee90ed120d00161e48279014a2fec1b6828903a602ecaaf80048177074c14483c9014a029c01480a311e210ac1ae83f717be32348ee890705ea161c4ba849f136222fc06180bb000e085cadb41d38792029413c8bfb11e210ac1b689072abe10a2061c8f10856241c0538ef919ce085c34080bb814e477417a88f10856241c2c380a3005226244ed897513620d746ce80c302f202140e984ee800b23c41ae80a3014e00a4215890723ba161c24f88bf05ea26244ed874506f2184484180bb0d0200146ce40bb814e477417a88f10856241c2c38029014612f492e40a786ba10ac1be80270346028c47891dd120e161c0d680a70f0e40f469f835d15ea0f2413c846117f5029e1ae842b06fa23c448381ad004e38e405386110176)) (q (ReplayFast.packedGroup 6 0xb647685e1014e030c4948b09136e24fa012c3d51d5a1f241a480251efe3eec47d849b25261284016890111fe030c92a8d831c6226dc50285a90bbe3ea401888cd210123ee1ea83491f761f247bf80251d5a3edc87791711b06030c48089b70946073410188fb140a251c2d3831f1f3a177a47dc3d506921f247dd8fb71b0623ec47c892712dd3eee21c94789f6f1f241ea8f7f069200947db846b08ca420446692549eff206c7bf4025804a00a414e4fb786463edc0de80a7103a10dc7548b009f6f23e4426896f81de2324840402d87aa0d243e48ead09364a4c8f784a1120223fc6c18e310afe16a40168a610152029c0618969136e3ea4042803110a500b61ea87c90692126c4808d831c6216a42bf843511fe12848f792930d6229a405480c301fe26dc4ce8fa903ea156445e836712de03840164fa986921f241018fa706423e726ccc0c31b313e9e43a85a9120a06f421b80a69f47080c2514f9d87b24072060cb1d17020f14060846d06c648446064f9b877e119c92c8cf69f1302945f646a986b6452a2edc5db0d5237a27c1c08b13c93de63f284e70cbe17cc7b6855104a6014a7b6c65f2636424a7b4c8d918b93d769af90d72256419a7a5c6512125318e655862d18c618ba7a2c2532131318e2cc86f3036e318a772cee510193cc62338b669e5b09bc4ff4335816a0e72199c80b219222b2142c70f196a3bc434689ad02ed0a0e141828506660cd47a64f2381c20aac4cf4f218056009c30e4f1d8aae07524c1c4c113053c5e05b819f02ed3c2e68a8b649dff0d1c54e4efb85ee30c2699c1b9042108ae699859304553be64688b489de7134c3578d809de3295c4b882389dd309c49a74a0b9416080a772c56d00293b8e6638edf837a5782505c15913750cb62ef80691415059e19681669d5f59140de44bb89761e9a74cc8750ea935ae6b58bd89183035c06f88c09d270cbc7984e8da76a456a742cf8b1ebe2e3a0a2c6e5037e0c2c0a247df8dda397c36d935f253e1f7a729c6ed1cbe1b6c16a937e879f0f3c90e4e518fe617bc2a84e4d80a20f9485791ca9c7b142c2f4854e9c7710d41bf916706ee033c3cc88b70982586a716c3e11dbd38ae3c28bb69c532c242504e0f8fe63b92703c76b1d0d380642682389bff0b5c973447388e644926fecaa921093796194963a9bbf0fa47184dd591f24bfc4778f709b9f027404c873c9b97034c4b24db1a60236c47684165840e447c0b24dc99612029a6e0c6f90d3e3d6a245c9f703c51206245886b0901122ea77848a8047091c0114db387ca4f2a6d5c0930c59366e49e82389af7242ca738c229af324641868e5e9ae7447c9f74d6ba82a2efa6b1d2df29512106376884109c6579a6a8c0f707ca09541c645f5ace657a490385f49a9f4abc61847af89d21eba6a4c30524c531b603a834d060231b269ec67502c934be7608b009a331f9c241c3db24fd120624084829a2303e49d0807a8e5706f43954ced968e00845984ce98fca4262673cbd51b1e2c8266ac2ef087d330e333863299834f2459e4cb99786193c5ee47af907a1eba649d2852a91322e0d785c0990b1e844958bfc854f06348bb8415054e115a63bc18f0d4131d68a893ee98e72f6c5e08ef10df600dc5e74c6f84de078a633d32f177131661c383830591231e15589b0918b16649ca48c39dc22c72460c24d014d19762688c710f2a0bd456940a5918a02944609065118e230c32e4c55837a029a61fca6517862acc5a84397a63605161ef807a807300e40a2421780720e5a02cc059042d000e01c805900051e2e02c878a893f016424f4c3180b240f224bc03900b2125a617c03900b24efa615c03900b2319a53bc03900b229da111c03900b2088a609c05927f90dc601c805906e1042601c80590211304602c8d7a981b00e402c922897f700e402c8d4e92cf016401c89668b7b016401c85bc9617016401c8dfe9613016401c91fe8e6f016439b47b380b21eca548c0591521023e02c808e960b016401c9128960700e402c8fa69603016401c90dc95f7016401c955c95f3016401c8c6e95ef00e402c8e3a95e700e402c93d695df00e402c91a695d700e402c8ce895cf016401c8d188d8f01643634adb807201646e74ad7807201646884ad380b24032567c03900b23b8a49ec03912791fe602c80390ff109fe02c803904fd24ce02c803912652b2e01c8ef2831701640c5493580b224d2561c0391ac52b0601c8059280d2afe02c8dde957701647ff482780b2209a559c05900722b3a555c03900b231ca29fc059007214fa553c05922152a9601c805920d91cfe01c80590e7d07de01c81f6951f016401c912e8bc300e402c85e093d3016401c95c8932f016401c8d2e932300e402c8fa8846b016401c8234931b00e48e1498980b2322a4c3c05900723eda4c2c059264525de02c8039242925d601c8059203d10fe02c843e92e700e402c8f6c8c1700e4305496f80722c122e8c0390ba125b601c925692cb00e402c8b0092af00e402c8af892a3016401c916a928f00e44cb48db80b200e48b6489180b24382444c05922a91fc601c906a8fbb00e47cd477d80b2401a37ac0391bc9198602c80391971170e01c80592099170602c9082899b00e402c8e3c87d300e47a543e7807201647c1432f807225ca155c03912dd0a0601c8d5084df) (q (ReplayFast.packedGroup 6 0x412249cd37116a504b65e88f7117a604b437c90d112710b6622d82d8825b04b4154cf7117a50856956936b0cbe051488e412d979608547268bd1025a2f3210ac0a5179e0efc510412d814a2f3c3c28bb7025a1be43a282a9174e3f646c584f511a22dac93992a519ee4c5c95c811323e247ac45988b703c605646c989cd137609843fc82030f6e2ce413584a10faa085443b8c2517910aa637c90d1170204b4a088e5d05523d343c28bb71be223443ad8b6b24e6447495c8b1d1cdb344c0754e4d91da1be4716c92b1b63395c939475f91521d7c45542d986c610947278f510802098416c4939a4d62e02154c1ef055202744a087850e851cbe5c0817916a62edc0128bd126d22c74b1a8db0855307bc3978e57091904b6154812d17a519be9bc88e916a605e45c042a990961be4154884b0df219bc7e889268cdf37c449c8e2d25fe25545e9884b0df24c5c5b588d311a253bc3374e2d92722f4c4258c9e99a7570c4464ca3866e07bc2e580148d070d6c8eb442b85ba0b5c21580150ac215ac3414c27814a2f3c3e687c3172a2f2c1128bc89607207c06140c1970202945e780c1146b0d8c8eb43978dc601e41cb93770c51286e0d485c093c7328c6d549d7a24e062e0de818a93a3395c5b549a9814a2f3c72b83bf16d523ee3338e4d2c291246a438b1c857b119411c4025804a22cc47d4025814a2f3c3dd88151796009424891371ba215fc15e48fb814a2f3c3dd881517960094248913711f21e542be82bd11924bfa248c0a5179e0efc88d83651b260ffa012cbcb004a21341ffc8c917a50af653480a5179e1eec40a8905086e0efc6e881af057a478c06189cb07fe09ac1cd849108ca22047d3888687ff02945e787bb102a39bc71885a900490af60528bcf0f760e4c40a8a69116e22ec1ad8dd1120a1e5c7b18b53035e107421b822f07fe2b4c7368c26804b02945e787bb14d20efc1c98815057a10d421c843716a6009447690a524e633dc713855911f622ec3cb8f6313d20ffa47dc8ed077e0e6c90c8b030e37489c0f14559a2360d941cd40258f760efc40a80251ba222dc8f18853160228d42ac846513a212841cd8349099100963dd83bf057a10dc21c8435083a0e4c40a871b11760d943cb8f6315a608bc144935300491c6e40a91e310a62c045178a3508ca030c4e8839b1efe132688d826a87ff02945e782f3102a1eec53488b7117608641b38dd10f2a2bbc7b18c8a857b20544828ea9116e478c4b58b0083931fb497d417987ee05e49fc8bd308b623ea0bcc0a5179e34fc117800517a20f2c1ae841f06f21c6c919849d09363f3c59c82bd068222cc0bc8bc920ce1f545e5417983e6069420f835d014a2f3c53482370f7626a485483ff039202dc0bc89af136226ac13781550f6613243ca49a9814a2f3c3dd80cf079629a44ed89d7139204cc3d9879509a613242678ba704de2e5405a80d1258e2c745b586671c590af620f80a5179e0f2c24e835d06f206949198d3f08020af47f0471b883e0d741fb80a5179e0f2c5e689a917a63a149fc8dbb21a232ec24e849b00622c2418b899902b2286c4f1871b06f219847f081ff040242aa4d4cbcd083e0d741fb80a5179e0f2c66988cd16d6116c4f1896b1a7e0de472792c72466126c008828b016a04dc4d44cd39a8223ea575c88511020bd42c080c293c7278c7b880a5179e0f2c5c0835d083e0de45e98e8527f21c6424d849d1fc206944b680b72161278e5c0800517a2278c8688bc70b6e2f4a4f1cb8113c62bac8688cd293c718d40528bcf1702107c1e5835d10e234fc1bc90d120522f4c4668b6b08b6393c963923309363f4c1458011016a26a608b834b13c626a2575c0a5179e107c5b5845b06c60efc5348bb7204e34fc1bc8e4f0936428c10a828b00222baa72bc8d11795334e4668bd298c30efc3dd813312ee271454e87aa8527361c1498e5710fd23ee4668b6a91132fc401b8bca8f6b2f2401b8be88f57044c1ce866583b6362a2a5c61b192e0382146c8ed196a441462a422786b623b48eb88bf1f8a443c1cf839d044e2c6c88286411112362a113c35b01ba0edc30c8143051a23ea112c7d319a6204c773822518c220c48cb82271a9a337c33284591192152a332c22711a21f4c6698225232e20cc4188ee71026232433242278fa6334c41484e72282200411346658cca31846a68cdf0a9649d47cf4227844a1f4c27387ab0a0e089c15187b68ccb06dc0d98cde8a971a9436e80a0844b1f4c66988290fa64bec333866509ce334c11288a501f218c4306838b11a20fca113d3c309ce1f4c6698fcd228216e4b2b42258fa64bec333805309ce4f043d582271fd22aa400f87d325f619949e184e719a608942a587b70a163d5a2a5c8672cae1ed42a54c65901e202ca7785c518c93f8e2f987d910aa197c522884310160b7c161c6290c5a138c6a6807a855b014416182ad04e6005407581649fab1bf431287ac9f831eb411790fe9b4b1ad46d24fbf91922dc27ddc62d0c5203d427491b69adf13a46b74fb7935a3c5a7d4cb39006e2d1a756c903120e49bc17b8585186136964778da492df25bc35a86b114c2030a4b7ca69174e1b0c061496b88ca156424e494788ce3c0a0e6c49b039a128a47fcba70d8a1b0c53488bf093e241247dc6c50d86186c1bd837912d6086c21d91c101fd) (ReplayFast.packedGroup 6 0x2f446418871123a252c3378bc9012a205c1498b0110fd18e601280a5179e000c5db83cb08de0d6c9198ee10ece47ac3a28a69018626dc10184a1155647c415446159ee2000c23789a9004a2edc94988f917a64bfc73390a51dcd18460eb86648a274e1c72e44918fda1e9a237cdb105510ffe64b80df0f262c12001c00313a10c16b0e861a858722dc73588b5116633ec15c82c31afa254413f879708622aea161c61514ce2a9a15cc6170f3208fc553402d9afa299c30d85830996029c13783611cd5000e5e6800316a600b49b88bd0805b0aa423380a5179e0efc012860f0e8a29a46ea926f1e0633dc65d82b9086e38ac31a8e69220a3b9c01683211c190ae624e8ea90936241c957896f12d9000e5e681791702000c9358bd08007375421a835b014a2f3c1df80250c1e34d448286c50d864a7457e861105ea000c47f4025804a0aa20cecdd517a1065e94284e90f5a0e1c31841458c9e2532096c66307ba296a012c02513a103061a4900b047a380c3de407f888a0f6c15c4025814a2f3c5d38a69077e119c0a280c1179200945e88a93025a2d4c03f8c23268e3374af2841d17023d7c2b9849d093618e41b18cbb24320674555407f825a2d4c0528bcf077e05140608bc9004a2f441c9807f172a2e9c534819b01f2145c5db819717023d7c7b083631f9636fc31d8111117e493c3c08abe832f05140608bc9004a2f445d3812d16a603e428b8bb7014a2f3c54980772bca204c03f81e1206a2c74117868511763092096c0a5179e119c0a283bf01822f245d3802517a22a4c438839300fe04b43a28a6902f2440c97e8b810202065c9a381e1256a193c8cc864d1796144c9c841e180ee198c07a86331a2613b209bd2fd06b612741bc896b026e02d41018b0b136d065e97e835b083a4d7c24e837912d615cc09b81a51b3103060528bcf08ce0efc5d38a6901822d4c0bc835b17022bec5e88a931062435c20e935f06ee13a461640c1814a2f3c0a2846707262e9c53480c1131223b45c081e117961074781884b032e465c41a80f900dd065e03f8b95014a2f3c3e38ba71aba202c59c935305ae0d24117931b1c4a1242060c0a5179e0efc5d3874517a22a4c680883119ba3d7c0604145979a05145e8926b170205e449c4145979a119c0528bcf077e01fc5ca8ba714d237540cb8a0715f63c0c67b8b53109607841828e27102605143e082c3179240545e54145814a2f3c5d3807f172a0efc5e68197263637540a28467140e33dc5348afb16a63c0c42581e1060a389c4098437083a32ec1ff8bc9103e029c07f846f23320e3c5db822f1cd2293c0de80391d8111be98d80f900f63cec2f880930aca303c2cf43ff87260294534878700de03e403d8573186101be1c7838b04aa01ba182c437083a2e9c98d807f172a1d140528bcf14d224046458c130ae6160c03d80f923320e3c5db822f05861e742928bc909ea18ec5e590790f9e1c92161c0a5179e1f046138bc904aa2ce20f0c0a5179e119c1df874514d2241c16192af120905160528bcf08ce0efc3a28a69170205141b1842515ea0b0a0cbc1e1084a065c5c041e183c20b8c6ea80a5179e119c1df874514d20b0e503948b0b81065e1c9891d032d07866ea8393123a05144838197883a37fc4214145994e2e0203fc07f1795048e4658bb6814311bc16140978fda3d1203fc8d1174e08945e48b6b00fe1f643f08bcd167200941ff8bd080ff02945e78b6b174e08945e4865f00fe116404b8bcd004a2f4409180a116721dcc9e48bd3083a4ab2091c22517922dac0128bd11526197c0968fa5090e24642f1935f091a078409140a1844a2f245b58bcd004a2f4422c88cf176e197c050891d090e37c4611889b1af6230c5a940a1844a2f240128a9317a2233c32f8bd3255a252c0a2872f11fa18ca04bc07f174e04b42f9819717a2028404b8bd3129e217445390fb060a22ba050c12d174e065c5e88459044a2f2446788c917a6121c0508f031026212c7f1813b90864c6a03fc0a5179e2dac1df8ba7044a2f244678bb70e8a29a403f8b39184e0ffc5e88025179a17cc6ea88c917a649cc73489292b9e281c65d884b0142204c40f88ab02aa265c19d89bb20b241cc250820302762bca050c0a5179e2ce45b58bd114d22f4c53b8b532b9e49cc5d38c270e8a02847548c8b083a160cab9935287ff197c0968197179a0ffc3b9c349014a2f3c3728c2716d60efc09692732792128420e81f312321ddc4098c2080ff02945e78b6b077e08945e488cf1c5a17cc5e6802517a223245e9927300fe04049f292c725fa2e046588b5280ff08945e48b6b1c5a17cc5e6802517a2233c03f94050e5d01fe0528bcf1c5a17cc5e69273044a2f245b583bf004a2f4454980950bda179c2e7812d119e197c3b98dbd09360cec4368f99067209dc4348e4d00fe1472436c1f102de18e45c0935f10d936f620e89191026221c24c80a5179e0efc5db911d1af6033c6de8b1c9c5b02945e78b6b077e197c0968e2d17a22a4c3bb877503e6252c5e99273093a10749a381b9223938b65b58225179200945e6809717a6253c42e8e491d0d025e5b58dd5014a233c5db8bcf14d249cc53b892916a6212c2778b1d256a1a1483c88bd04c23a6c04b412d8df23dc45e9812d1baa38b2773cbb714d2320c937828c9c9b11bc6d54a2182da))))) (q (q (q (ReplayFast.packedGroup 6 0xdb453483db07ba2ce458e820101b6363c3aa89230afa3f6c66a849c80b70294001807f174e06745e882a9116a033c02d8e8512222584415833f19b9016e06780a5179e000c5e3807f174e06745e882a9116a22cc04a86a50d721af44668b6b077e186c26081e7179213441c188130732245c4a48bcd184a08bc091838905120f9458e8201028e352c02d4399906e463a1c1c07f174e0aa406780a5179e000c5e388b5119a2dac30d819d17a2025435284c103ce2f242688b95077e337448c8b81083a0e0c7328e4f08b6048c130849d0936080419d92a91639079e4188cae824702945e78003178e23345b583bf019e0254352819d17a22ce40918451122e0e240f38949045e03cc5e68b1d26ea1f246a28201073111460ce8bd1055210742228b81236a24444a48bcc83cf06749a38bd08247029446680cf012a1a940ce8bd107060fcc0799346812b01fc5d392bb055101fe0ce8bd1055202945e780951446048c07b8b1d07ae230c0f388cb256a01fc61041e7824606745e880951cbe0aa474283c305ae4fb2091c19d17a2025472f86ed0dde0aa47b88e8518a236b416b8c2303ce064c44640f1a0b22c0204ac19d17a20aa45fd8bb7024618c431686fd0982194404a8d1b19ba03c47424123833a2f4415480f902461144742412382462fee0ce8bd1055202945e78bfb01ee03e458e83d711863c4c2288c21919a3a125fdc19d17a20aa431884c10dfa025466e95e51d0a1634078409597920aa445980a5179e204c5fd80950f292fee0ce882b17a11bf631886fd09d21e94af24b059e9a39d44148197101210ac20a4afd8186365a57ac7cf21a5067615488f903392bce3a7863d0b4a2fea55fc82910163624549c80922864f52533ce1f19fe029a50eca1d2b590e861d08999066a03840d5920c866b02e419a43a1932a06f47e38321074126a630c8e210c060f9a154c2a91cae49cc4d44a5ba31e4cec8d1449988c225b424c89ad01860b948614a1187ba463c99d915e93c332ec1b180bd000e0f9a4d4c92b000624743c2c7851eb525be3c0850092cb118492c90d092a3199c879429d8f920a7249cc8b9239923fe07f8aef133a152a3e2c7c504f2013424c829c81e303c45e548fd81ee515a03fc44522c6333403f95af206a235c925407f80fe2a0a461c003178e033c07b89e1163922be03c8e5f09d221b648c841d27b11f8648c814d829a104a3efc857129220ac6bb935f0892310479c47bd86c209ba397c70b2806249a332c6a51cbe125c5d346398b1e202230ac0a5179e1be4491864d11a6040470e8b6a89871bbc3ef4141838a4d1a09ec8311ca6093caf284e91f71041e1e58063086639ac06f837f117a0d7c1b0861b0c32134426181a9049a128c4df8349048503161e5910309a230ac8c2861b0c2e035c1118aa6804b07d4083814080071e1431c8b530c2a2f440018bc9018a15cc8c780250cde2eda001c63916a618545e880c50ae6463c03380a5179e00945db8c8300061eec40b84d31b02186c352857f019e38c443f87950f3a2ce46c388bb0f0608bc1209347284e0e444df93d316d60ec478988da818b18e45a9861517a202945e78025176e04f406283d507ae2ce458e872f106e05ee8c79536818b04f440980a5179e00945db800310e2199404a8bc90c2a18e45a9846f0e8a29a48f5817b16721f840628797045e48c45538d591af903160528bcf004a2edc00188710cca02540bd8b390f7a320c09e8813052611bc8f58bc90c722d4c30a8bd10e8a29a445988bb0f061e04932894b17a64294733815903c608e455589b1137609bc49e80c5094105ee0528bcf004a2edc00188710cca0254641813d10260a4c23791eb179218545e8874514d20d249e48d831c62128420e885d116622ec3c187810c56252c5e9884f1cce05640f18239136226ec137893d018b080c069810502f6031242ec7971a6248c419647e1814a2f3c0128bb7000621c43328095190604f4409829308de47ac5e4863916a629a414483db07ca2dac58e8c5b18c222ec9188844827b26a409e477386d609ba09ec0a5179e00945db800310e2199404a8bc90c7218545e8846f0e8a29a48f587730d4a39746c08d7d05c6132c06180ff136e26743de8b390692128450880d3027a259414e47bd804a2edc3528d7d019e18545e8863916a6397422586e90e5e0944a1392ed16d63c4c9638b808ee700945db800308de47ac30a8bd10c722d4c5348fa519ba2f4c7428b8123e2449c7338d9a8e5f1a9472e8d7d0896033c6d946658c2a2f4431c8b53014a2f3c0128c830cca0efc1ea83d716d62ce458e934304aa033c0798ca10e4b3e143d646658c722d4c30a8bd126f22f4c2378025176e000c53491f123d620c43328aab09361074337d0d70d4a39746c084c129b51996733908f1d0a212c66e94111cb918e64e880a5179e0f2c012846f00062edc8f5861517a205e45c0874525fa1d9c770835b248e044491986390ae647b49af8665075a26d44db866f25f2252c5e991f10ff206f459c8341109e3d743dc88848ccb02945e7800302f22e0430a8bd10c7215cc9af8025176e0f2c237835b24664bf4088876723d61284b228349167219945e991f1047219bc86b88311d1a3972337c871014a2f3c5348bc9012a205c5854665804a02945e78003176e18e48f687670c2a) (ReplayFast.packedGroup 6 0x200420d841925d211644458ca3083a4a1400a84791e5e1a740e185d70bf614449f780cf0b3a23b41bc8b5e8b3b00dc1bc8b608a2300dc05693490a2202941308f2f116e2ff46c98b768a23029479788b711da25645b08c3b1cc103f63518037015a03f445a85cb160e31dc35294c1266a328c20d82dd1e1a410c9f780cf16a623b430c8bb481fb0b5c20c830b101d00ce2b780330d41024601b80ad030e1a5c04880fd031d024634b8037015a06340c382df101e1674306807b14320c249a480910fd22fba118c033006e02b4118818f0d2e31aa118c037015a00cc352823100ee070c36b81c12a9228646838bdd11e2005410f8ca5023a50646c78b28846300dc056823105be23aa118c0330d4a22d4118856d194a1a8c5e186f90e462f746c78b290a22379c9f7451181d62d4a118c037015a005416e8c3d2a9100ce01b80ad0ade00cc0c380fd831a03f401b80ad00662c7434a85110ade1a9445a82310da22ecc30b84c1252a45045f74231806e2fd45e188b517ba50646d4863d174213d455a84d91b1900ce2888bc30ade00dc05688b5192a1be401981ef082a47f46cf84be8067325401b80ad0462581c56494c100661cf2118d2492982539411882d706160cdc20b45118ade00dc0568511192a1cd478682dd1e125454408860d0c2a105a288c56f006e02b40c3818d163a03f42884b1d831a061c2b783112d1a545403d8ae90029144605280370ade02b44598bf917ce3e542888ab5098216643ca807b10260d62288c51117dd00ce64a8037163a1c8c01980ed1f592d4e5d980cf25752c7642c92ff2342312c97f91a11c5e070c58e809d0ada1a8c0568cbd14312ce678695ee963b23445f740db8c2e186406d8aee962f4f1c2cc88fd1c324eec942932a95eb033c07a947706f12bb6052895b045529a60818280945300dc7b849d1a3de128465d8a571415248e02b91b0918737745dc48af8e9e1d442ee8b16911b200c973478582221bd22dfc5cb0b7e1dda3a4cbbb23be2e621efc59d07bd1ce64048c0f0aca3c3c03d46398c523c442ce86388ccb16742c7880c8c2b2af468f45d78386115a2e2c5cd002914969428da288df3a44482843516a911460fc846b09390f86013802906fd0e6655583b3094659142188c5487071ce45c542a98d221d24347419d847a33b40ce88d11f3e3264021419d97e205e6a798c988247397c050405b9cda18b2001c2a91ee206745e8805b16a602945e7800302f22e041e588b702462f24418838312c25034640841d26be0ddc2cc8fdc87070aa40528bcf00b62d4c0bc8b8102462f240ce8bd110620f2c45b8383083a4d7c1bb93e1115e08bc8338fb90b3251b478f935a87070aa402d8b5302f22e040918bc907060b5c0ce8bd1106222d464090d70d4a397c5d38aed0c2e2aa426087e70f4d0e0e0ce8bd105523dc4418805b16a602945e783cb116e000c407880b0b8a488c7dc87a7045e0ddc20e8c81111e2582091c003178e02945e782a900b62d4c0ce8bd11ee205e45c088b7116a29a40f3812312c20e0c11b839907c250145d343e1846e125c352940c873302947b8800312c206745e8805b16a605e45c088391886245c0528bcf055222dc02d8b53033a2f440f388b500062f1c5348664870702945e78f71000625845e682a9116e016c5a9819d17a20f2c45983771b86309214ad279101e202c74085c502bd048e0528bcf055222dc02d8b53033a2f440f38003178e05e45c088b51056048c2b98f7b26be2e9c48c8e5f05ae06745e8882b20d22f2a0f3c3cb23b5048e4388123172a000c5e380a5179e0aa402d8b53079606747b88bd3028e22d44598a691576029c09991c513ca079c14a838308d649cc24981bd11a639645db438380062f1c0528bcf0552016c5a983cb1ee22f4c0a38a69014e21c414a838315fa1ccc0de43839ee22f4c15488b500062f1c384892f1b0e38aa14ac9d11ee22f4c02d8b53014a2f3c1e582a9116e000c3c294a083cf2ce43f9887100b62d4c0528bcf07960aa445b8003178e0ddc961822f04022c74028846f09360cec1a582c91d4e0f845b54147916e10cc916837912460a52091c2a91ee22f4c0ce8bd100b62d4c0528bcf00062f1c0bc8b81079622dc5348123174e50144b088711056079c26084cf10da397c1c182e3028d0e0e1548f71014a2f3c0018bc700b62d4c0bc8b81033a2f445348123174e22dc1e5940512c220ac0f384c110da397c16b890f0f8222cc3cb91c5045e2ce41a9830c83cf3dc400180a5055206745e88a69179e2f1c02d8b5317a6048c5d38179170250144b088710f820f2c45987990f2a08fc0a38f630bae37a481b874f0a4a2c745db84f50caa18520a3cabb104a48b40ff8a2908d611a44c7808a82471f0445a88b327ba3dec69884d12566315c17a9185047a1df455d897b0bba582a04accff0ea2029c0d6843306f101fe11e91c5079e0ddc0d587b280b73dc402d80a500062f1c03f8ba7033a2f4415488b514d22f4c7428911088a40d44b0838b10e220ac1d88cdd0d4a186430b84c1012a49cc091945704aa2c745e4820101b6363c62b8f7b0eaa1274250870905de2bf2091c19d17a20aa44158e851796178c7408af52b5d025615488b5014a000c5e3807f174e06745e88e8517a624444b0882b19ba1a9402d844507160ec430b86191f16)) (q (ReplayFast.packedGroup 6 0x27a41878b39002a5a1c0c6966f07c503be0528037181633dc8184091814a2f6c5fc8bb10d7600dc6058019178231cc65383830122000c6ec80ef00ee159c4b18bec854f3af44b881bc81df0294a9583f524b502462fe86bb006e302c43880719d7a25d201bc8cb119203bc0388091006e0a9c7b842b18c62585427642a780322f5c53a8bef17c22ef435586050df6240c4838821103e10e405383fb0d1a42344c6427d971a3ebc5f340fd8ab63a445c140ef905635dc4a48cf101de1f7c42b81c32a0d03be415894910ae245425e918e81cb2c5c9e7407190ae23342db80e500e22324052894f1d0e00645f68bef16e22e1c1df82d881cb029422c894f1196233401b8f71003203f44648df512822fb453a8bef16e22ef42f583bf04fa4944153835b06ce24144818b59086e1a9407786b10d6a521c0aa877b1646267c0f980e4854f02945f683bf17de006460d890318b62d64352958501dd09f601b8f7110ae253c46580fd11922ef430288431bea17ac0488be1119a2dc45f78a7508fa00644098821103e4b4c4058809115a0ccc453840b0ad6158415d82b5016601ec1c4819b16b2029c1ad898d117d03f605280371ee2232c4668c8f11922ef43028b8716e20d8c5f6809117c22fbc53a801908b210941df80fd002a071c4828a071042207c45f81ed8f021e0c56740fd919225fa076c0a5270612145ba40918122253c42b8829101203b401b93d50bd6488c07e9659002a11fc7f840fd8122253c42b882901da4f542f58809006e17c42b888cb1192154c4a28e870dd61be43ac82d10e7224740658019006e3dc40778688812307b407682dd10ae20a4404809108fe00542dc893727a9024605281ed01fa03b442b882925a6202421588cb0122434c3d687e50fce015c2a0841507024a1422183870b1e46c45828672812307b407e87df003203b442b882925a6202421588cb006e3dc4ab2858d19a6105407388c9083a4fbc080827d120e02445ee427d83da1f7c46580371ee24c2c6f682318df62f5a07ec1ed0fbe006407e88cb10ae20a440485530f0e00dc7b8891d10e223349c18231019637e43449465146e3dcc7568616846302940768857105207b4969880908561f7c46580371b122afc33c89370c721054631858d250907b642b8829101203b401b81ed0fca1ea48c890d283db215c4148809119623248a1855301da4f544a481ed003200dc7b882310d121814a3d8bc2846300dc7b881ef17dd07b601b8f71146e07b40f7c6ab17ad07b6a7b8ca71eed03f646588571052202401b80fd0b1616e48a185710fca12ea07ec857105220242a980fd01da20a442b894927a903f605280371ee22f043028c7300322fe47aa868881db20a44a140af901610ac40440ad81ce4fba048c313178501c64a78e06806722dc1df839a8033006400188ef28964bfa00cc037015a00cc0c68019031e0b7c03888111cea4b4c838856d24761232038c037015a00cc00c818f05be01c434b80ed101d01c60528037015a00cc0c691731bee024433d8019031e23b403880fd006a07b44599531002a0bac79e4071831a061c057831100e102460198091006e02b40c68019031e061c03888010d364ea41588bee80e357cc038807b002a3c9479e41ed814a302c4768bf881db03b401b80ad006606348b98019031e024430694e311da3a24184861504fa4d3a00cc037015a00cc0c681870cf622cc2b78b1d01fa00646058bfd063607b434d81ef22e637dc40a879511121304434865883df581cb4141ed814a00dc00c80ad006615bc0c386950ca63b4c01a94e505ba2a345f84019814a19ec01b80ad00662c7407e856f003e06340c388b311da2fe40488c5d0ca6204c7698f950f2a130479a801905ba2a345f740fd97ce23b43da403383da00dc07e803311da15bc3508c950df202b445a841b082a0b748fe8f0d097e367c5e241ed806e03f401988ed0ade1a843528c95015a22d465181ef10222b2416e8bb500323bbc30b40fd806e02b407e81ed082a106468382d718be0f8c153823087c707bc0f586a32bfe4fba153c0a5006e02b40f6841905ae341c62f94c118324cd435284152a9222d447680af006a2ed45f488710c2e134426986192336033c9f781eb002a16842b6840d1c4507b607e8037015a1fa401b80ad01fa14444768c0b083a2d840f683e30b96070c4ac8ac70bf507b601b80ad01fa14443f5859d18ba46842eb8f09002a07bc0f682a68baf468462e803711da2d844ac85d700f606fc9f7810103da005416e841b08b24bf22ebc2d70616202a2cec0370a2223b45b080ad01fa222c605841d116e175c306859d05ae45dc067880d08b24fbc2b6810127d200547848e1d12b1222e01b851111da302caaf803701fa02b43f4d2850886159c1f18c4b18ed144605280fd006e02b45fc851107ae0f2c1df8b2916be2ddc2e587e92595144601b80fd015a22d428892850886159c98c83e318ee2ecc35286a3046218640f691068a2303f401b80ad0a223c242e587e927de06fc6ab909b081611e477247e9806e02b407e85cb1e12010400a82312341172e6358de30ada48ea288cb5f083a03f401b80ad0f422ddc28885cb07c6070cb1285fb806e02b46f19445197a1a722e5d3ef0202351a288c1bf1aae426c205880a81fb029401b80ad116e03f42b3856d100e) (q (ReplayFast.packedGroup 6 0x584a366c6cd197f0554509430b9226245c185869b0d3a310491a4caf803e3cec63580770ae1329607c8d5d0faa37ec27484e100f6024c1398d4885830afc16087f300a9328e9b98092993b159c4074c95830e323c79d818e991f15bc4044c838ace50ca1d5cc3b0ace4c44001869b03d20eaa628cc512b4a1a6a124c24918ef09cc9a74c73aa2a0054393869a8e7715b439d8c2c98c7213c7004c6188e63afc70089269877219c61d4c5f98b6202262ec8091086316e2b3807a98a32f2472583289897516c73482388f171e543ce878305e62562089c11302221e2a073c1871a0e0714073856f0005311e0c0869c8b2f165c2fb4c3b8ada2022617c81b018530b65e98c278ada3086391869a982f253407a8a6a9803159c34d433182d60cc43bc4bfb830e000a245c60511e648bc4b88eb724f6361c2454bf988fa0f4458d4bf3a6c2043a5f6d35f08292f9636a869a866f1a948f986d48653063c34e416186520cdc3af414f8ef61dd49cf8161029d2f6e1ee959897a71b4c36b807a8b93153c2e4929697a351b48f04bcf8f9e49a25e6c6d519b90be617c834f1d0102b69e384e10caa4f1c94d85990de652cc0db824f01592f2e1c5838f04aa0fca430c7d510c209dc1a887b7115614b43d3434d86a60d3248ad35b122a1b7c9af4bc989c21e9a5e3c7d51db52f060c793ee976f063c0014bb19ade28425d3c4e925da1e8c12b85f4973f11149478cb12a4a0e2c1c783db2b5d1cc639a873100292e560f4819497171a6ca6f800297030fd42ce87f51b092cce3338cbe9583111486749e783fe07e462a465991a219620b9c40108121cdc0b98238934312d40b889e692832ccc5a087cd173924ce3e38ce503f236a435285dd270228a47f6891d1bd613e44998ac116020c8c95544fd89fa03844d089f8921323245ac474d8afa07e43a6874b04722424344483f907e250466c8d88907f3de47b6883f19d12dd632f81c896d71e9c3d687ed15512d768518fde8b4f447c00a43bb980e16741dd85d68613169c8f68c33151d0ab64408581110909166b0850b00a217cc5228353055a0c2412288ab01d605948224b5384121b5c3bb48ef8ada1a6a111c2dd02bd07b645c81ec80c30184111405991de0162341c35f0d052d0e3609022967317fc9584b2791aa480a01ec019007902be96980ae8e8713bc47d473b80ea5a3233dc67b0e851bce33d86f28de319ec378401d8cf6007200dc67b0035064e33d8192833319ec0cc45718cf615c20cac67b03291a8633d873a80071a84001469b8d36000a34ec69d00052c76a8d8002831f063c0014185830a000a349c693000515a62b480028db31b6400146dd8dba000a370c6e100051a5e34b80028d331a6400141818302000a0c3c187000506360c680028db71b6c00145638ac6000a36fc6df00051cd639a80028e4f1c9c00147238e46000a390c72100051b5e36b80028dab1b5400146d38da6000a368c6d1000515b62b680028e631cc4001455f8abe000a2b7c56f0005159e2b38002962f23e400c8c1c961723e400c8ec4960f23e400c8906960b23e400c8dd095f323e400c8d3495df21c407741ed917607b2575c8f315f12b4e0138c2e8447160c1114a918d6244c2363c3e10d8d1a0e0008a9084ff09fc1bc446f91de11ba1dcc3b90d052b3e4798ef0959300a4575422ba51608aa55ac8b31f892a369298b0a94fb34141c141078d624e2202fc05f020d120619b848094b70f2c88145bb803216ea143c2870a81295e8bc8f88946f425425e4a25a17e0b6250cd5910b39068e32f81a289131f9c24446fd94461bf24ecc7cd1f390ef61ec8d1c804b0ef401248c1804e23024bfc7cd202d04264ec810892c323cc52b495d87ba383a4adc02b15dd25660148ad2929f01e46d64949879637824a2c3dd14b5250e3ec8e3c87670ecc94e449f8052127a2a3c6510a8d217e42f8d7e858b0f6c16249418cce305a01fc7f3007d10ae16f842a926f32742db42db85b61502488c6ed228923c6512847c906b20d46e6431b8636302a476cef70b39010e01b804291d739f41fd48e1ac6e3e2246ccf9509792356aaf8c0a915b311c25e488b9e86302a296c4b90a59215e7b285d6901b244400c469f8d3e000a3fec7f511a258da3fdc8d10fe91a8e35180028fef2d446dc8b4e833b4ecc00140ad8cea02b2052c0a5033901be052806e8feb029479747eb814a23823f4c0a518e51f7e052953a806b029401a4543814a150a3c5c0a50f151d6605287f48a3b029428e4043814a010a375c0a51aa51a560528e468cf30294739429b814a0a6a33bc0a5251919ce05290f48cb30294a294653814a4d4a31cc0a526cd1836052867287e702941f945fb814a256a2ebc0a51685172e0528bda8b6f029453e45a1814a25821f8c0a507e10fbe05283ee8b3b02945ba4541814a2fca288c0a512b912f60528bf8890b02945cf447f814a19e223ec0a517811036052867687f702945d843f5814a2d721f1c0a5164d0e0605288d4862302943fe42eb814a1fda16cc0a517c90ad605287fa81df02946004091814a02445ed8bf917621aec01b8c0b003203bc37c86ff00060ad442591732aae5a1c22c8f02856b006404880ef014a2f6c01b8c0b0dfe000c37c809117f22ec435d8a7d003234d4653890716ba0e0c21b8f6911b2336c6db8be52c2e) (ReplayFast.packedGroup 6 0xe345d88e5f003a23241ef88cb182900765d8836f1216394c04986230c4e033c51186db0dca04bc0d985a1003a233c1e1850518b2011caef854c98b33e7c5eb8c9919c22caa5d8cbb1268e03e448c882b1026435c31884c1071e232411780ef18431e745f04bb1a68e03e448c882b06de04bc2d0865f22392b0622c928f1f3d2a0e91789270dfe2ee21abc91706ae2462446c53b096915fe5ef8b2b0542363a29dc60511e621043879208896b2ee4150923e85170a843a7412f851604bc9e286e511961b6c35288c917362fac5de91df17ad0f7e46b8abd28210f4e45b88bd0d1d04be1458e5f10720dbc1718a230dda1bbc36d86e50d4a06cc2d0812f01ee433c1ac83d3278e346cab692cc87a73e7c4208bdf150a2e8c5f48bc516f22e3c15086052c5a23dc1b18fed096a07b48664359a70e0b5c4a783c9043e064c2b8820c825f0a2c097835911a60a2c0978a23071a397a1acce5f1072288c372847f0c5e346c1ac956d071d04be145812f11a60a2c09786e506de168451186db0d4a0f0c4678f9f17ae0f4c64c90b6825f397c377836f0dca168441c8e53012614ec04d928b10e21b6c35283df05420074468851b097e154c91f86050d1223cc5f8401d8dca1b6c3508e5f0dde0dbc2d0853b0422288c1e1812f090e00740f8453ba2e63ce4990856b05a200521efcbdf22c22ee4302870f1cce25d21c6c38f04960e321e9c6ff17e10e361c782510fbd0a8637d86ff17890a2e14582a121ae0f7a176c6fb12650ade97688fd0ed90a8695683d28517435c48c882b268e03e403b836f0b420a2c1c7838b07b614ec3b6428ba1ae24641b7882b0b4234049a380f90a2e204c03a819b00ee06cc1b6838d0c5a18c498e87710eb6346c25c81c50d360a2c1508380851705bc26086eb1f3e228c0cc809905c23344425914d11ba220443f879d0ab24b5c17687950516256445988b90aea15fc34742a18a4a4bb43ef82a1056e22343db45698ad23082451d3131711210664c860117710afe2c682be8cd703dc661458d91a23e222afc6311a3655b229dc01f263914e64f1807a857f14e468085390dca0afc32f8e4d071a112c22681a2871b4d1c07c838f0716091c1f942bf86de14e44a5867718161b941c682bf0a7603e49a38c23088a463c732820b08fa18042aec5671715082e327862913c6346c40488cf0cd653bc10585be8a77252c60586e50a2e11f4300911d0c621d6c68d869a8a730e341b785a107fb23247c443df92324d1c03a80f711fa4b3412d801f247218c21e9d34701f218b4465847e871b1674a1793c51056172c605838d07a603dc2e58cdd1ed635221c6d3c5181650bc2e5882b0b3a06cc1f1838d07a7345436d43c39056394c1b7890f1cbe560432983c30fbd0e3666e8919070610741fe42bf9446435c09ec8310dfa04f4222918f1cca3f544f141b3871a23341c681b311a60afa106d173266d06ce0d9820d14c60f4c3768bb100ee0e342228a83122e0d5e66285a0857f0ec41c681b3041a298c5d883d30dda163415f84e30c5201dc1088079114611641ef83af277209c4049855d108212fc2d083570a7214ec62c89168abb01dc2b1855d003a1a840f8801487bf01dc79383df1716157c821869c91470f5c58f8b15165653d458d43df87ae0b1658a8b1b150e2caa15fc6ed00aa11fc33989e307be13a41388247058a0afc46882eb11464df22c6cd45054711fc316420d87a61bb45d88077071a0ec4a1c80f71582433c9e78d1f048e18c42c684dd023a4fbc106816305460ebc466949d1d96065439e869a9a3f0f4c37681b317624f3c1c68ac11a3e4f146a583d516762cdc7d58b309a970f545a34cc389c6330a68fc38d176223342d0836e976334040d983d7071a234459143d383660e341d8918f219e0e2c1c480f900f60944531439580aa0bac16441b3871a06cc5d883e307a6175c9a182552b8a03e479f918e83670e341ca81b30bae0f4c1f1943901ee433c3338307231e397c87141b3872a0e341d88d1f1cbe233460588d31a8a11f407c81a300f606cc6a585a10ace21026a5c917188211145c54d45871618c4271918e872b0e34466838d072a234c23e4d1f88963e021cacc0b07620e540d9c60108b211841c18445082a0e2c1c481b307864d1a1cac63507621b6c1ca80f901ee0f8c1e985d71a3e35145c593470ace463a6a2c0f90db611143098bcd122e328c03d859109ba1d5c34d4d1f81ee1b6c23f86731a362e2c001861311ce33721cac6db0c6a0ec41c5862d0c62463c68d859b00061a6c48981e90eb64924404438d872a0e346a58c0a871b0e541c680ed07764eec23e8d011a8a37b4514439581da0eec68093bb0762347c6a38d52871b03b41dd80f71aae397c3188d59231e137408083b1071a091c9f7816f083a347c2ce854307060e546a58c0b145223dc2014d5981da0ec48ca4d57889636ca6a9c3bf1f7e2de26a5c0ed07764eec68083b11a3e351c1d880ed1a3e0eec68093bb0b96352623e919d0705351e1df8b6916da46745b14d458fd20efc7de4d1f888a465268ecc0b168e2aa46e3917083b7076c7054d0583f62aaa674cce507f2000c34e858d0ead339631686310eb6163434d4cdb8f5a08bc1bf40e3866a038a15ec4630579335603d8e5f0c5a06fc48c41c98ca20722669c4d92281333636d934721ae)))) (q (q (ReplayFast.packedGroup 6 0x339494480ea808f18a47dd84e90f3e4d82009c6e50026197c02389550be6224c8b240478022011c2ce8c0b026e04ac23e413787ea0d6c34283e2808f004c32f80110dca011c28b80cf01f604da0c8c8cf01dd04de72087f5119e2d641bc841f170d011e00991090026197c00886e5008e048caf540478022011c009865f0fea1b943a288f3024639047cf88a3032244648ba820b0c021eec5a88b6916fe296c955841f1a8604da091c62d01f70fe415f81bf088e03ec09142bfa68e341c03a8122808f004c32f86e5002244741fc80030d3a15b437c8727002a011caf5810f1e51011e0979548802750bc0098677008e04ae4678f88808f00441fa859d07c63b8423e40138dca011c00985170c9e18a409590d71062422c27481bf00f60bf4407909f0ae104ae067805500220fc43fa812b083a06fc07d9333119e0bac19381291b5e0dfc1ad94e109e504ae37580110c5201541f887f5268e24644099239003e12e412f88cf05d60c9c094812b17d22e8c5fb80c181822d1a095c8f32af60f3437c8b870c9a1f5c0954013808e00443fa86e528ca0afc86b841d06b22d845958ba317ee2de45e28503228e042c1ad8195073e452415e801305010d6620e883100220d644798e411f3e4464300884b20122dfa1acc7f528ca0e3215fc0110fea51940238745057e0d645b08be916562fdc5bc8bc52bd6140c52d91d9032a042c231935f037a35542b980a686b3107437587f528ca0e347cf8191114618041ac8b5116d2019c0328817026d0e3620e935f188615cc1ac8ddb032a4d642b983f711e61814917870f1d6e212c1918c632cf22754575914f10110d66479820b02e632ec0ee42bf8dd600443fa9465008e1b9447c9347233e24640cd8813071a0d6415f8f9e871b1bac3fa8b6117d22cac5d18bf716f22f1428180c114b647640ca846312ee2c041b7c5d910fd0afe0cd87450c1e0afc1ac8ddb0c5a1dc40e2816f26b223cc302922f0e1e3adc3468c630af227f4367435991e6264c105860102e624ac4948b5116d21c546318a5b1c3a040c54642bf819e0fe46838d4d094a462447987f51326082c3008173125624a45a88b690e2a318c7098a691c39011e00886e5008e0afc86b8831025e57ac0878f2922321be4425869d101606d417e844e857f004402386e5057e04bcaf5810f1e521be434e869b05cb0fe4b0742bf8022011c3728917268e06ccaf5810f1e521be434e8ccd0d3506ce5fd81871a3604f63ab869c825f1b949af8ce9188246342588002808f1b9428b8721003b0fe434e4011808e233415f81b3003a463c37680110cd6011c9e293cf1a02111409e8d71025e0b945b4845b16fd0b9651486fb0426116c52a893316c904f600e841d057e463c376813d002219ac02393c51a02111441b82e527924f3c07b86731a3655b44648c9b167d0b964648bea842728a437d8a59171224cc5bd4047803a463c37680110cd603dc09e8445008e50e441b855e82e32f7c2308b82808f00748c786ed00224f3c023813d0ae6111420e81b31f3e0dbc2d0817103d3210424d8a8517d22de45c78bc517be0d8c4b588f70802181415089a1117e0b940f64171906e1bb42b3869b000607a48b98808808f3404008c011119a084c023801d231e05c4488851f0ae6111420e81b306b20b141b784070b422e3c5e28bdf10e2117481386050542080472c8edf0ea5084e00e918f02e2138c37684450aba18c20b8c01111a6011c00e918f0dda15cc222841d036611fc4f1821302e20d64162838d080f23cc54184610a0a16cc75a8b7e871b2e3c5d18bc517be117437d8deb06262ab427c810886b30b1442093af093905c6376855d0c59011e00e844d0896068ca17801d231e1bb409e8573088a10740d9836d071a0d6402386eb28ca0f0c16281950a0a2fa45c78ba3178a23dc22f845d0c0a06f404581e310fa26fc4ed849509460d1c1a48aab04820b340b88a4f0ee6101a24ac1bd092a07ec3d98b0111011416235846908c208e45bf89d5147e12d60828aea87872fdc2308b88808f011c00e438d91a600421acc01d231e15cc20e81b328ca011c0b9820b032a077624d81dd0939082e58d8601165507760fa8d04832b2a5c5d18bc509f21c347594173a15a2fda008c011119600740088445151504be8008b8880230dbc0b985a110e200742228f9f083a0afc0d98195002204bc5ef40119f3e23cc64c8f290a7a1c540088996832b05cc1b785a1003a463c2228f9f0dda107415f81b30ace1a6c00186f903d205bc10682cb216604bc5718da7093905ce00e844d0896068c00e8047285e463c41b86ed027a15cc2268445036605cc28b8e65041505ce7cf88a328ca57ac479892919761804425884f16fe381461e82cb02e5011e8c786ed088a159c5c58046825f480459540478dda18c4672859b26f90076097801d01ee199c37e838f11fa08bc02393c5255a2ec43528e5f049618bc46484c109b2232c3f58a2907be2f5c5de831302024fbc0b78ce3116623dc3cc8b84808f007409788fd01ee1bf41c795af0cce433c1b78ac117621b9436d8e5f0dde1bb448585a1049618bc1ac84d920d2011c33a93ef172a065432681dd2065011e4208bf0803b00744668bb10dca00741b786db0d4a168446984b50afe1814479870f15061a244258553235d00765d88a231cbe) (ReplayFast.packedGroup 6 0xb92023c01100260264075815b008e2d8446a8b8f17d22f7c20f80a51c71011e075801300ea0264415815b11e603ac00980110ffa011c6438a8310823e7ca6b94d1064624940b88fed042a02941bb837b083a06ac48c86a51cbe40ec83182e318a908561ae815d91a22e1a0adc6db01d60264009801119e220ac48c841d0416113c72182fd060e0e343188629019e11fc0ad815d187a223c164811928ba0e0c5a587fd06fd03ae04c80eb1cbe06fc9838bf0837f1b6c72f84470026210422c814c833333dc5b640eb8132004c008882b12324d7c224814f0d4206645ef8bc5054218145f8885511a2258c96981b30ce2346c07586308333053c4798841150611644258f4d03660664316863108fe346c2c98cd112c60b74207851927de17342d341999e9a03ac0cc41b38aca20220ccc47f1a660fe478d90f90c5207c468d859319a2258c16e85190b89053e2b38003027332540c69172825f3c2c5cb40c18fb609cc3db4099802600d42d080990db6397c377919f05fa23cc98f8a828133026400985a1006a467c4898c23041606fc0da88f30c62346c6e080c081f743441c140c1806a24ac7cf88d11d49026600985a1280901d61c1801d8fd24342009c013119a50bc00e404796a229ec5a5401d8026234c0088013003a011c372865f0c52136488e80cf04be01d407a80eb034623449a38c2305aa3994632822c80eb447406780110026085488e801107f2004c372869d11a21be475240478dca197c88e81e101f5007600e858d0025007600e80130dca011c331850919963eec31480eb01ea1e7c3d18639129a08b417e8918808f011c008807501322d8454288d517ee2f145d18b2b024e2e3c3e3860523b2107c47b8d3f032a22fc8a38379043604e41408239068211748c3409980260e544688ea5124a171a03ac0750026234444440758026007437280471a5223440088ce921ae20c40878ea50df21a740da807b05fa202c42594f31251011e00e86e500ea198c02340758026007437280111062435c223935f089213a44a681b30c61007600e86630dca0044665862901ea01d46119347089e0bf41c640758dca0d6400ec0c10dd6004400986e5003a01d420e8e55025e18c498e84a50132212c1ca8b61150a23545fb8ba317d22cac0938b8f06ee079c99882371a8609bc12687b306de03fa04cc01f1a3633446078ab104c64c14170890d013a02642fb867b029d04be00880c100ea39540df8f1b09da04ba03ac0c1003a1bac372919f268e246403b819b00ea204c28782eb019e18c4316931d0ee2007c0e281990132071c1708cd110960e545fb8ba3032a21fc44085d915550e56087922f12520c9e2308b7e85d7030400e80110026085412fcb6111aa14ba10ac21511a21c3c7524215a0962d445fc8ff316fd04be06086e5002208545b088d5024e04bc5c7421580221b940608215003a180412f94f2842b412c10a425f91a2004a10acb5117f22dfc097c41f27b100763728011025e082c2278c2305fa244c1c686310eae0072105c1bf036a04f63188d1b000504be372919f025e346c666813c825f2e2c34d875b0c59030600880130dca2344060812f07f23c240d986291a3644d497580150b7e20220d9d4050dca1dc43b7875b02fd04be0088013025e234437280c112322fc4224863126ba346c94481b327de040451f8bbc8367346c85d417f923211249af83f90c4a43e4784941b0ac2005409bc47903e1030600988d1002204bca0286e51072308c621883701820fe40bf8631263a346c25c8bf111e604dc473880305ba1dbc3ad85c4826f334450f84128183204c37588d116b23c24683841527fe097c22c820b02e60e9c1e883950b8e2e8c0608be8825f5014372812f03664d1a009c013119650bc00982150dca004c7d2894b255a23246118c43106e06ec39686631829038e47b801680271b94009866301c604dc4aa85f30efe082466291f4826f038c00981370dca3dac87e84d901d603d4488807b0cc6078461182d5101e202c84f85710e42233c34e94ef289904de09b801107ea038c00986630dca332c0f080cf0706107c5c04137802600443fa813716c22de41ad82ea826f038c009866300221fd4372813703c23904175c6e515ea332a0f0d405166635ec9b041378026038c09a80110fea1b943a28b5b0ec62d448f88ccb1666033c07a9347184610749af8bf3093a2b7c72090a515ae100a071d42f0022038c009867718161fd42ce813707ea0e0c20f835b1d46332a09bc6630dca344c09b847d1ed63fbc02380f501d60bac27641378cc61b9402394050cc61b9468981e1268e308c9af8601026d038e00986630dca00440718f6b1fde03d49a38c23064e395422782fd071a1424407909f0ae217dc3908777294a1a721c6cd1b101d038e009866300221fd437280e321ae10740238e41071a421c5b0438d8dca004c33180e3008e043c00886e521ae395441885090cc6332c66a80eb05aa202c425911881c7004c09a80110fea1d14307838d16c22de41ad83cd1f3e2e3c97e841f1a820de40d283ad264a038a1e6c6630dca07849a3841d210d0e3600887f50026198c09a86e5071a3e7c0878f2912521be41cb86010e2a2da44f08b7e872f3ecc34d438d8dca0d660f083278dca4d1c9af866300b60bae16f8396857f1d8c9f941378ace)) (q (ReplayFast.packedGroup 6 0x2e0c20f80830fce5822091c05b03c2003402380110026048c0dacb8f298634fc3f387e282470044009809900b61b6c00680471076246410881231caa06d439a873122e6202c168864719a906d672a841d0d3a1a6c0da813f1e4e1934469865509123e7c08c92011629048e0918ea48423004402d800d008e20ec36d89191caa078400987fd17be3aec5c1886d0106138471a90d1236e1be4075c1b50d39016e04c8bf100220034023805b042220ec47986ff1256249c075967908b2212c223935f08923d0476c87e71bf908561af87bc84272fc46928d16842302640098bd683fb48cc1a541e180222d6404cc013001a011c828822f013206fc0b58d3f171e2e0c47986ff03b7234479441bf801a1f3c41d8bc920a22b54112801111a24d7c48c8e5f09862f1c18082fb119e37f41e48e63043e40fa04cc00d008e20ec6f78ad50022004c5b08b5501322d2c2308c9902d71f3c41d8bc920a22b5411286db123246dc18381b519aa41a442a869d0c8a098c3db4099801a0894009801111a24d7c48c8e5f0dde18843138bc702520fbc4914047802600342d08d28801b00340238f88803b117489e400d808e2f8400e88cd003a232c04c80111c82011c00987fd003a2424514803717ae2fac00681278c0a2ef2006cb87083e0de451488f7001a292c5de4095865e262a006c8bf0f02455c0f389371452183c4c6832f1332276c006841f1b3a0de44c885db18f9003645f8781126e455c15589b1131a079c01b8a2916fe2d8c10986fb1bd602943b3851f012a00340bb82a8821f0a4c3ca92e512ed026600e88cb003a0ff400e80991ae9036611b87988133011c5f0801d119a00749ab804701de004400987fd024e22dc4598a290132242406c8c53280a181431e84f506260404afd86671af607847fa8db50d4a397c487810f167d049e0238be1003a011c009801114ea036404c8c5314520c4c302863d119a28a4302851f024e22fc5b891fb0222199c0068c7b03c1049e484835b1f7d043e1178d0b0e9e0b5c02881f30b9e35e40b582bb0a9d036600e83fd0022004c00e93570ffa0264629804714ea2ef45f58933173502960ff86ad1a15026600e8a2901321bec6ba409980262f5c023c8c9003b011c06c801d17d2004409388d516c22e3c20f801306f2033c6058d3f006a2f7c04c86510c5a029436d40998022049c46a8b61171e107c0098379019e302c0f38d3f006a21c4a61828917be2f140529029083e2a1430788f90db618b43338b2b04023f4c6a18099258611743818f82803b0364009810f0b96007410a8047003a043c06c838308c223d4a3a86db21fa1364328862d12221a74a2680c9161a06046dd82d5263d007608780d90706004c00e415b91a21672087c01301b2056c08781fd11e6356a087c04702b6194400887fd01b21b6c31680cf037e22dc08788f510562d2c86d8918837f06fc0ad80d90df2356a0dfc04702b61b6c87e84d90ca218b406c8911119e1a74a2680c9161a060416a959f2641056e00980d9008e147c0ad88f310822a0c0b88323124a23cc8688b7f1bd618146c3817f8012122a0adc01100261ff406c80470c1e23e436d81231472321c0ad88b5116e043c8ae88f510562dfc5c289190c7e051c0f3841d02020264730837903e608047da80cf11422c520adc0110026036436d812312563ca446894f2825f15bc6694123aac223d437c88232ac21a7423090a681b303646878011002603645f4803510e22f7c5b0804700b6349c18d82a1178a302c6f58605150a147c5bc867106b6199c0f081e70d4a342c14581ff0b4a2bf497285750b024b4434440eb925611643f040d98026011c06c891126be1944a0285a11056335416b9411079245ca06cc05b0022004c02386a101d650140df85a101b2048c415891926be112427185ef042205fc3184009801212bc4b940eb802621044798a8306462494979860503b632d40458a33280a1684438885080b7004c02d40d98cce2ccc316935f01ea0d5a03ac1870829016e36d94050b4220ac48c814f26bd011e0088013008e016c0758b61181623540938b8f17d200d45ef841f06f234fc0f380a517be2a145b0860f11f21b6c097807516561be410080d9013103ae02d804701d6056c00985cb042b234c37f821482b7011c008801300b603ac469815b042b23cc794415b8ffa23cc37f8a6d1d762f545c18b5502e2107c2019187093a05d4343896d0dea3e4a075c04711a603aa097c6db1ed63fbc68d8b8a81d7004402386db00ea1be402d80fb0022016c02386db00ea1be43fa8f9f1c821cd4495810f147245cc4158c8f12323654436405b808e343c02380eb00b6004c2e588d302b5016e00994050b4220ac07588f3008e04bc32a81fd00b505365ea87c1172d016ea02892710964b4c495805b08b2243c0a641fd8dfe4042097c011002650142d0882b01d623cc02382151256249cb3c845910961f849af8573036602cc12f88d30ffa23cc49594650ec63b3c09781fd1a2a2c4a0fec1fd0f8223cc100898f054e2b3c05386f5047e33ac3cb425f91e6234c0cc42158022004ca0285a110e203ac02386ff0e2a234c5aa88f316da119c106c3b9132d056e68a859c81d7011c00880130db601d439a87310db6501416e85a1041a20ac2b3936081331d4467f86cc80eb0e5c34e869b0caa) (q (ReplayFast.packedGroup 6 0x35636a80bd2822050205ec86910ce00540c6869f0ace20049b0404b91a22dba000c075001a0a1c06a8001119e2f82000c6eb036a234c17383f912c202642b386d511f23ca40ec804b00022dec7e58b64809703b41dd817b0fe900061fc80310c6a21343a28001094202f44fa89f300950fe647a8016817b21ec43b8e3712de34c2000c635000229546b4909d017a2962025c97912c2012c25091ef00621ecc45a83f88097134443d8877069214ac69891b90096034c37a41b591a606d21b7c745151e0dbc606445d8bfe0d6439b893d093a1acc0d28618888f1ecc1ab43598bfe3fe21abc5df1556221a0dac1b5077e06fe4678b70836b213442781bd18c618d4375874511f206d44678b9a836b27f426883570bfe31e461a8c9701861ecc918903881ab003403a82870dd606fc83080750dd6003414381bf109603540da8359080f1c64733836fa1a2005a0dac961055903560df800d109e2134425874511f2318c0f189fd12fa27dc1b781b507aa0f5c025821109a214ac29388750bb2143c69891b91d621e0437a80d50d961804280421191a22e6a0dac21113a606f466785fd0c0247ac3d983f916f623d443e893d00ce134c166861b036a1e521fcc9fd138231140628d3120721b2c3c192310bb238c4120436f855a18041acc8d1177908461ac8b92837f0034426874511f20dbc1f78c63037e29c45c28b9917762dbc1b190d1077e0844a6a43ef87de0efc1e643ef96d22d8c1e8c8f51ccd0f361bc8b7f1c0a23d490c41bf909e213463181e3139a06fc5bd8b9316ca23d41b19369077e393c69c91eb0ff2444a0dfc3cd077e2da45b18a5511ea06fa1e6c4d113fa06f41ac8d81199e18041a591eb0d962d8c67d81be86df212c1b78bbb16de1804a0886d502820b2437c84491d42039c590436f90960dbc4b081c72822050416483958e4611240c38edc86f31c64578436f909e2134425874518c606f41b78a5d17262d9430083bf282247ac0a086f9125622cc67d832e86df0dbc1d883bf0fea3ff4222838b019e41721b7c4d113fa06f447c8359199e17f48f58d810c020d2c82e80c50f661b2c5a480cf207215cc704435989a227f40de8a6506ae17fc61a8c971556030c60887b3093646fc3c5435789a2303445a8c5719f6325c365434b999e17f48f5905d0f660cd419bc6f51a610a1e1438a0e865f1ecc061923118490bae4688bac8593308c62f42ada82205043938723002a0b7423b8e74850f2eb45d588cf050d0a963908140850f0efc5d68a6110962e94300828716fa23d41b18fcb1b7e399c45f81110dea318a143c6d52822050437c87270e463a8400a8b1905ba178c9908c4301cf082407341418daa2f942b3856f26be01ec19481871a0d01d6006807517120f0c0a088312b1a36ec425880b101251b47dc822f05f634fc72e8b5b04aa57941888567119e05ca0a0c07507862e2400688f91b76212c152814107aa0f5c1e58b41164a2d6c469894502e620dc2b38808828323e4006807517120f0c15288d311ea2e745d78cbb1b762f8c268892b11f22efca11817323d6360438c905d0daa0a1c06788bb14420c5c18e84a1093610240f9841d02de0502152c8f5175e32ec6dd892b05b62dcc7e582c903b2288203ac00d055a11642358ddb08d20cbc9c382a500ea0c04917948480eb2e745d7874517c613444698baf11f22efca1191cf1b0248bc64b815914261b2c2b9935f00ea01ea152c459270e39745d7884b1e9a0bac418876b21ae3374404841d26be2d6ca368cdb1db202342b08fb901ba0a9400a91a516490bae5ce82eb17c50ab660182ac865f0f541eb83cb16822c945ad844505db25143749536855b003416d8b73055a0c04479892910960bb2180c8310e761b540bc8c730ace4d7a176c8312822202472e946d21ae33747dc841d158e2d6a156cb9d175e23e45f184d1055a0bb449488b3116a315c64b828685db2f8c5ce88f905920b9c175d62314410b9e4b082e58e420b8636a80990d3a159c0c3935f268d0b265f18b9d062e3b048f788bb117a0a1c62242ad973a2ebc5f184d1177e508c8e791eb1b020a1c45988bb055624a2143cbe30dd62e7453c92b3050e3d8c9188aba85571eac154cec11441097e45d835b06ca3d8c32e4211a3d618ec890893c83c31bd445f41bf89a232ec85287c70bfa399c64b861b011608e40de87b313b640e469890a9036b22ec86f86f482f31b5448c416b8e22072c6c541238d664fc204cc72117c9011e38a82ad22e2429439540139cba0cdc12b8e9480230ffc553400d80220ff40088c0b0026172c0238383004200440238013001a34a42d0816b1f11011e0098011001a34a42d081bf1f11004600880471212003404c812309ce08947dc822f2b25048e04c8011008e24243fe8179024607844658c87173606d45de41e19192011a091c179008e00dc00887fd1192232c0914179808e0264008890900261ff475d8b83083e0ddc5eb800d0026011c01b8bd91452458400880991d7624243fe878711a205e2091cb9d02462efa0dac2ed145105e65c1841f1ae20b9c29e412394521bec53a893317d5026602380110ffa0034722890901323f0c72f40999062246420e935f09d23f0202dcdd325b1011e00680471076362402d81e1001a011c04c80110026048c0da8011002600340bc87fd1d76) (ReplayFast.packedGroup 6 0x11f4418854118160964ac687d50bae0d24300828e852f23441dd428f870605e420e8ab902b50966300830080bf000402f8f888453337472e816b85ae0a5202fc8cf00bd03164798cbb214a258438d8cd680bf000402f858d0ced01d645f961f18e1017e0008f89000211f4605860100020034605854107f61bac34a82d908fa017c1c180c507ea2b3403a8817103200341fd847d07ea17f42db874511f2186c06f8aa70c2d01d63ca8c0b08fa017c46883f9196601d42ce40c588fa017c1c180c5089a112ca9c82c8818b00342a083fb0dd61a5416c847d00be0fe40bc8813018a23441c19127196616741dd87950f061e040898fca818b234414483f9196616743ca80758f021e0c1c183f9080e42940f18113139a444c1d1405f8c02004e36a805e8003004c0008d0e802701d40008bf717e2004c1148bc5001a2ed45d180130c22032c41887c7150a1d141808c35018a410430b8c970d4a435c66e841d16c2235465480d7032a2aac2518203136a26dc4dc8995037a118c19181151592452410a8376818b2f140068bb51746184441887c709823ee46e9822f1a962d1c0ca8349052e0a7418f852316022212009cbc5001a2ed4009958d171e1f545a393c91f9e10743378b6080272f1400680cb10622ed45d18a85060230d40098617192e1a9486b8cdd083a235424e849b032a05ac5554013906200345da84c11f72374c1178d4b168e0d249e4829d083a148c86b80131a3901d60008bf100ea0314114c8d11f3d031600080c517e1026636a80990ace57920dac3bf1c9d031600080750e8a233c5c7800d05222fa45da8bf717462a1447c80cb178a4104114950d0f8e325c1df836326d20cd43d580c506b223dc0ca8aab10fa2b2c8c3881911fd03163e38c97036a031445f854b131a2662114cba317d22ed45e28b8f2c465434108c3bf06c63b043d58b0080eb00045fb8bf1119e084403a800d05222fa45da8ba30f8e2a140658bc5188a325c30886a500be5434231819506590846467807507ee00341488be9176a2e8c54288f901962f148208c45192e1a945f8805f2a1a0d643e383bf032a30245558acb0936206421f81ed06ea4aca02fc49500bd01d60068be9176a2e8cb1180751a1e0c8c5da8bc50c222c0203acbf11746003414888d1001a2de4687807481ab25a4429407597d22ed40658bc5188a325c5f883bf2c46212c1fb87c7150a23e402f835918122aac580849b1d820c841ad825f051e10fa02fd41101aa0b243938394802f17f410b40018002084400b88d31f3d005e10880171062000403a800d060208a446988f308ce11a42358745001a2d9c5b28a55124e1c4c0ac8239037a26ec02f801319b9017e3e38c350fea1d8c02f80a715562b242188258845320c44258809282251b472e8fb921ae08bc1144211802e00042308075042205747cf428785120c42108c00d106211a4230846b08b21d1418088f3042248bc4938b9314ca2e9438987c7186a4e1c0ac82391cba26ec86b8cdd083a2d441e5805f15562b2412cd5e309450846180883108b2212c4268c631e9a2024057941113aa51b46588e5d1f721e9c86b825926be1f542b981b3177a02cc57540178002118403a801704221d842338017050e1bac469846708d211ac5b78b6509a2117c39080d51a490a1e00695bc842301d4000801708c21d840068075000211ac2338017109a318cade892512424224143821116c90a1e4ea89ad08d211ac0de846108b213449c382a50bfe31e41ac905d192e3c5c3d986911ede34c200bc6eb08ce11a4230846b08b2003400b8287055a2e145bf8a59066e2dea156c00d055a10ac5c9922f0daa12545cd44af888a2e7c99d934688570ab49c38e5d08562eec9178be1092b21a4433817b017910ae3a288f909a2117c0da89270df2035453a8bbd066f13442fe8336855b10ac5c982ad16c9122e7848014885710ac9c3848b17760ab691782ac89171d1447c84d108be06d464f814088bf23cc2ff8c7906b2249c64b8713037a2aac3d9888088572dbc5b48a551ffa134419bcec9192e0cb60de82e78f662b2a143c00d141d05ee3938014802f212c4268921124a318c0de89ad13aa283c0bd8287170a2dfc52c8b7b2842005a143c459055a0a1c5cc8b9305c30d6457b84b51b150a1e2ff8f4d186a0a1c40485530d22418478b905c850f308c621841502de060c9cc869082f72dbc5b48b6514aa3ff400bc4d120ba325c85187b3066d000603a800d000205ec6dd892911e60c0400b417b9062212c404880b28da3ee43d3822f05f6397486b817b0452233c5c3831104aa44b2114c41d19ba234c4678b7121722d620bdc8311096202c404946d1f720bec72e90d7083a1e9c11493c902f60fe449586f9050e18045de8dd3166d0a1e4188c8f0592061434e417b9cba20c41808cdd0c0209643ea8bbc800300040bd8dbb125224bc5c288f30df203545f0417b80ea00040bd86eb050e36ec494892f11e6005c37c86d501321a7447785670ade10ac0c3818f26be308c49892d2850f1d1447c8dbb125223cc67d80170daa06d452e8b9323e2423c0ec819b23d6308c1e58cdd169907665658aab10320cb444241b599f622d445984d118ae34c49598c970d9620640148cbe82f705ec0069597125224bc47986f905c105ee0068ba52b2e24bc9178bad0df2)))))) (q (q (q (q (ReplayFast.packedGroup 6 0x3ca488c86f9010e2e145b78be10a1a4b1a043c3f91976429431a8745119e2e1c53a8bad16e20d8c90c8c0d08ba318a027c04f010e2fc2027c01305ca00040c881130a3e1d1404388d30c6a2f8400688f32af6013c6928928809f29d454b88f3214a25840f189f704722eb449284ff16e2013c5ac835b02a20b9c73592fd19ae031437a81030ff1013e4928a7511e6429454b8961037a11140278b3f069247bc3d98394809f2a5c47990a512c2078c4be8289009e0db42ff823913820ab435990770c323c64591411397d6021e46780138226302c00983bf1891004e0098113181600345f48bf70f762f145da80cb0e8a23e408a8087052616c440c88171a4e2e3c5428f9f16f247ac1b19369022207b406180ff1a7226dc4ce88f7075a2a9c6a080e11af904560898be9002604540068bf7178a2ed4000851f0e8a349c5c78c0b0f762a147cf8b7923d60d8c3d581d983b2205c5654115801a2f145da80cb1b0e349c5c78c0b04222de2009c1131816004c46a8d4b07ae0efc2228b2b05da2de2009c113189200340898bf717d204545e280cb17e20fdc605800d17ee1eec5da8a850002147c3a2801318120d6412c81d90e1a0a4c2d88fd9102620643d981110b5613ec11481ed135609345b08177046e384c157868a84b3004c0068bb503361acc6118d7d0452037c5b04115978a2ed40658d871892302c5428bf107ee23e40098c0906b22c041a0846306423b0424d91ef248e22ec21f82f31089044e08a8259070636ec12c847d022a3e24425838308c2000430086d5022619641fa837311a203b4b1a83ba82271504427884d001a0fec2fe82d907f216342ce8543070621f445f94d50f02044a12cc11504b256741fc82a484b30454000800d04b22eac5dd8be10bfa2f8c427884d170a53441fc851f0e8a101c8688c63037a05b44da89f9057221e44688b6f077e0d8c69c90e90c8247ac34283ad09410ae604589cf17c229c415c88d116de0efc8f5893c85732f842fe8d5f061238c44688b6f06c606d445f822104d5096608a800104b203bc5de800d175a17f466783f90a3e1d142038ea50e1e1c5c36a8beb109e318c4e0828f079623841ea83d7077e0ab459f8b2316e2066c64b894518461304223428f98c6270438b884f037a24948f587b3005a0ab212cc115001a09645df8ba5051e0efc99c428f96fe1184427884d14ca0a3c631845d06dd0a3e46883ee84b30fe4203828f0f7609644688b8907862dcc51a8996851f101c1fc80010a3e0034147870f0c0243444b883c316fa213463189d505c10a3e0068ccf080e0fe4147884d109e318c0de82c307960ae42fe83ff00590ae615c8b7c8587101c0068001051e318c4e0884f109a1b54667884b0a3e1d14161835707ae0efc57b82ad03360dcc3fd42ad837a280c3d982ac86e7308c16480792bc90d5e14782c3080e1b541fc80010a3e1d14468884f109a06f45018c63138200346678f9f1e5247ac95582ad86ae134c184879d0f2a1e0c15642c3880e318c1fc800d16fa0b0c1df89a28587333c15cc9a306c636fc9638785117d0a3e20383f917120f0c4cb8321036a05064688b72822b045423e8f8900263e241478600822b0ae408a8bbb245e004c5f0411582820dd415c82c30002147c08a8b5107960dcc479801317790dce5328927125242942358bbd14b61eec00985ff152e08e40b681e313f213fc17388bb0dea39ac82780d701861e34357861c85cf17fc45f8215099612dc3cc867d06e504563dd80010a3e1d140068ccf245e423c00982e7116e33ec4708013001a333c000851f0e8a23e408a8b58888f17b41d1c5670b3d04562fe87bb14b639ac07f81d9154e269c38b85b11a6e313c98b811485cf423c2fe87bb28b642940de81e314060b9c0328c970bbe132c43f8789117e08545ac4141857200340a088f312521164233938711ba39742574375857200345d2922f00262eb215cc2c307ee000428f884d109e0dd41d182b917762f842fe801311e61c3c7ec89610c0210ae0b6800914bd0ae6426851f0e8a23e43dd842b116622d4479891f1242004c5de8a7516b223848f58a5b1fb233ec15c80ff09964812215c84f109a10ac5de8a7516b223842fe8e67005a06f41ffc3ff0f6510ae3dd884f109a0fdc28f80130bfe2584631808b13aa273c1708a6516a20f2c8ab842b166e08f482786f5208e0a02215c28911a209ac66b8b6885c32584300870f08ce0b821d1c00d174a2eb400988f30e1e33dc4d14375801a05046f888f306ea2eec3878229121624ac22c8467095e2dba1bac2c306ea0504000851f0e8a08a44098c230336213c4268961037a0e563dd85ff0a1e017c26986af0f3a3a7c30e43759be205040068ba50452242c38788f30c0233dc22c84af16cd0b0e0068baf177e508c1d18b5b07960b0c917801317d50b0e5df8be31b0e0b0c077801312c20dd2161cbbf14f21d1447c839511e60b0a1d1cbbf074648bc0a043a3801a508c0a088f30729050622286d5179a4d1c41c81870282552476b872300290e565df8d871cce2fac1bac013144211a40b942ad910e38c41a38240854b234488c425991a20b6a016c7bb14b617f4427884d02a2399c63181e3037a00b406f80d71519017e50184468003000402f8f8884531114114405f919e017c000800d04b20a3e468867684b3) (ReplayFast.packedGroup 6 0x21cacb8b8914b22d2c22781d905c60bf4183909f0a6a21bc53e830f07d2479a147c831122632040e1880b10120bf4620807a83b30c549ee410f801a000401a8067021e1ff45eb8a750b422eb45ac81d917c2027447988f5018e2e1a0ecc06717d5031e06381158dc21b7c9af8ed0821f019c00085a1006a00340878bad26021a94406903b051d043e0008bd700cf00042d08035001a0454033800f0ffe1ee43e987d5023202044258d21010e53345c440819062202c4048aa928da3ee203fd4110549019e4678081022a019c0ec88d1000200d403f8b6f28164c5a03fc0010b4200d43dd8d21021e1ff403f87090baa1efa03fd013021a01fc98b892f204a2da42358469065901fe3858fbd1eea119c03f408191a20202014c02b004e00a494c8a50854b0b243708449030e2fecabf891a851f4c04406810f0d4a3af401086ff007644fc7db8ace8103233c0404259926e2942040c1d9000200d4427884d022a019c2d0808116de2eec2338d15077e33e4202924523d6043c45b8ab724662d5a040c10d000200d4427884d022a020440c881710ea1ccc63189e7028f1df43aa410d995a2992040c7bb000200d442681150b420034929810d16d202047de919d248a40945b185bd028e1ff45a4802d14b622cc089879513e63e320a3d301021e1114352853a821b1eec929884f109a119c68a83bf0ab2043c0a38cf7204a22cc45b93150f2a0e74918895b022604340de4147923e02747ba410fa6021b8436f918f1da1019e0ec81150002168401a800d175623ac03388cf14c22e94382908f124e24bc3df880d08d2404c2ea87fd169e08e452d8147018501fe916839915563012033c00d11d62eac0ec8001006a168408a88cf174a268c425870521a22df4a08884f109a29842338d15077e33e420282c9116622d445b880d18c606f40cd832f169e1ecc033807f021d076600081d9119e00d46b5892f042323446ed41d9919e00345d78001006a35ac5df88d11bb62dcc16d892b1fb222dc2d982aa822b00042d08035022a20c40078c810ffe244c5aa87d501062e0c8e9935e822b000401a915d17b200345d48bd5022a24a40b888cf22ba24a422c9387124e1be423590a50f7629b45dc8a83066e516c0ec819b059201ec36f80bc822b23440008bd9006a2f548ae800d16da066446787bb077e119c427884d22ba2ea453692ef17723adc1478c4b037a0d2a089d025014e1ae482b409d8f76296c8528ebd23ca054411c85c30fe24f72043d35b122a1b8465040018002044c04e8d27010d0276000811524d60fe49b88871013a2584108422986ba107c57f8d3e842353cc5c38b59132e24a418b9186837f03749988ae706fd06ee4698bbc82f317fc35993cc82572df45438ba4810f0004043811382263e22043c115010e2fc204cc80f0ae20c1c9de40878002021c08a809926e21fd4438926b1f3e39045b8810391e6040a08ac001022720ac42a880b12aa33c41be862a82072584062d1d7132d02664aa86d50e420c2a043c00112aa20ac9b8808724d632044898e551cba1b5417e8307213e203c9de8570810f021c04c8bf100023e7c2e3809d92aa1b546784099a4d60002043c00126e220ac438800d10aa202c16580871f3e02640218f9081330fe488c8cbb1c821fd404683ef14420c5c8eb849b1692107c5b1408d96fa32245a7408790aa20ac4aa85e31086397448d935f0be231a4023c7db066500be3bd801bab521a72009c18d0e4e1a72000c001008e3e22000c00111a600ba000c01b005e233c0469429011a006c7208001002600bc46788310cae00343f68e4b010e419c3ff87a7083a39544878e6509b646dc0dd8099175a2d648fb8b228133014469e408d8002004c017801b119e20c47cf8635001a0fac04c87ed07762fc45f583f922322a5c75286c9109e2eb438a8b71170e29d459f842308422b9495089e11f961abc08184cc803700bc00980011062044c11480c529de006c469861480370274180801b0a26435a00dd35f08921394046801b1bc5021e48c912b0f51011e467802f810e23447c480010026021c08a804711a258dc46888310762174c5318a1100ee1ba42f684e5268a167c0178565023a0ebc24091ac822b011c00980011062027411488571ece0f1c1fa4047810e163404380471a4d027641887ed1cf23d72023c087008e027446885c71d4a1c3c193409d808e0fe40098831010e000436a8179013a10748c7811511a23a94ace892516b219845c34115801a0baa023c0131062000428f8745060208a447980c5109603ac917892908b2011c9c387ed0e8201dc7ae40eba45e2efa023c8f311e22cdc4938a970692011a04ec5ed09ca0e8a043c0130002021c04e8b7901121f4c5f84089971e0fac833808916c1027604383f91f3e004c418800122323ca442586f91012202c07585c70fa6419c76c84bb016202742b840eb9062202c40486d502f2159c17e80eb00f5021e089808717e103164189411101639745b583ed21ad021e009830102260fdc000851f001a021ca1b80c51779044e0098831045200043e98fb120ce13949af8f5d15520a52062c5ff11e61c3c7ec945b1cce24ac852842a810f0c04027c8f3174a131c5b34013809e04ac009404f8026234c02783bf037e004a027c0131a1e013c0008013001a044c46983f91f3e)) (q (ReplayFast.packedGroup 6 0x22ec42e407f801a3e5c0004067919a0002010c45d2392478c11c400f8002252c74b400786c600748da840302ea3a4a000c00d0002019c003807f001e172c1fd8c0b01020b6447986ff00420e0c41589271256212c22c808d018d020660583f50b9616dc04183f70d4e23cc37f8961189e02fa007c07f0002003c00380671056003447c8087176a2f7c2ff86a70c2e130407d87a71f721f943f38aa92986432c040909f111e14a40af40fb976a2f7c5b085ff0d4e185c01d80d702f2225c542887117d20c6c1ac853f1a7e03ec05f88b3116e1e5c0f38aba817f17fc30b84cb22ae231c05f40fb97be234c15040c7815e2fb2046d3e11db21f9c0404087801a00040338007001e0aa4438807105d5020e010838280ff001c0068083176a00045ef86a70bfe019c415861709820234003800d01062ed40008bdf0d4e17fc30b803b150a2fa47bd84cb010e2e3c47b887d00fe1a2489f874f0b46155c05b8f2c810f00340008083000e2ed45ef803b019e1a9c007844507160f74469857e80e31a9c37f85ff11e601c2041c00f000e019c4158871000200344b080830bfe021c006800100ce20ac003800f0106031c0b888d31081031e00385ff0002003c033882b088a33743528619019e0e2c1ee88d311190316ad78294810723cc5d48c99004211645be8cdd19621a940b78ce32b99003e033800f000e20ac000800d01062ed45ef85ff0d4e185c260808d9bde2fc2041c067000e21c4000800d038625842ff808316da021e37f86a712e9020e003800108ce34548088840801f001c0338001001a23e4043800f0106172c0108c0a810723dcabb83f701062ed45ef8be916f217fc35383bf0c32185c43e84d3066a03145f8895b119e10840f4408381060efc0108b6c810721c404486ff16da0d8c04140878fea21c40438a85176a2f7c5f48b7916c217fc01d86a706360d6c06f80d704fe185c4ab843109a62aec053898d0f2d021e4388087011323cc0e181990bfe1a9c03840878fea21c437f8b6d16aa0d6c041c4670205003e0038001001e3e7c5c78c991705003e003806710560004006844519ba1a940078083176a2f7c2ff8d8f0c322cac067903528ae56bc20c92e7036e19943784083801e019c4158cdd0d4a111400380010106233c109408391e614ec979400f800e00040078bdf00ff343c150400f800e000437f870f20222ee2003c067000200340038083018e003c03f8119010d01fe46980c710561f9c725958d20ce1e9c9f0956d04a6136c244856d0dc2061448c807f26de05f439e408780ce0574041c00700ce000400681f1001e021c1fa87f518160e0c20f80830fce419c1178e38810f0034033882b000e07c40078001010e04643f390671c96094cac687a709b64f84244818500fe1be4571808916f1021e00087fd1f3e019c438800d171e2d8c5be8b83022a1d845bf400f9056003c1f587e51e3e159ca3695e529b60232003c007010e000415780071816019c04380c701f50abe46987e8810f001c6058677010e07c4875838283e3019c41581f100ce20ac09c82af05724ba465e42b9a6be105c16b808d1231021e0038001010d0abe415813926be554c03f4007800e0abc693415d818e0572157c067000e031c00088d1170e43444699416855323445eb40c7905604e406381f18dbe053a063cf0926be105420c847905ae005403d856d0dc22fea03fc07f0d3a0236370807a800f001c0468bf0818b07fc211849c811b019c000804303e20abca61400780ce21c4000808d000e3e7c5eb82b90189001e0468d2500020b0c60c88b7116a22cc033882b0272023415487fd10e223e4164825917c22dc45ac8f7b022a0e6c1ce81d92466030c55d89a5139628bc8e280c705a224bca509403000e09aa168c6f90e161a747e3833e859302340068bac8587019c0468d25105624a4495884b0df2323c96983290dc23172046c00d00020aa43fe8067105621c442a880b05960abc0468f9f058621c48ae88f516c604543e542c39c821ff488c82c31d7a265c760831716c6461c5a442c3970632245aa408d96ce2d3c233835b16fa23d404642af80ce20ac42a88090ace323c09c85e325a631749af8415197a1b8419442a980ce0aa40f882af057323d45c342af8002019c43881f105523e7c0628bd6855b22f453f8038818b2dc45c383bf06c6192c38580c4855320ac09c844519ba106437086df2b8507c6033882b0002215461d91af191e202c2b3918f2bca1b8434986970592317416a82fb05a2121c1c7801501d2551469981f0854b1ae4a5540bf8bfe02fa0e1cba91a2a2d9a08ac5fd0e0a32dc1bc892f116e361c154410f96aa3dd467b8b48800f001c08b40c781ba417455240bf8c323c5c89f40bd9d7a22fc77180bf0ea6080449a407f8dbe3002033c0671f12019c08780010b4200d405e892f125a11641c1892711e601fc4348867002a063420a841b26be201c36f8002817b043c03380010b96168401a86f90dfe031c49488f500fe0e0c08a80bc818f000403385cb006a1bfc2d08461018e0e0a0adc8cf08f9043e00080350b42019c425807f010e043a03fc8f311ea01fc1c1410f80ce000401a8f8919ee056a043cf89119e1fa2033c0010b42043c147884b0ffe1ee4006800f0ffa20c448986a51902070c20e8067006a2f5c2288d211b76) (ReplayFast.packedGroup 6 0x18601b800100c22ecc5da81e1169d07c60008bb303c3298446881d794ee2d9a030c8cf003207841e5806111a2075c5f48bbb16de4414b3a837928b643dc55a83b9156d075e00c88d100c207841e5825922b2443c0f88bc501962de402e81d683e300648ac80dc83d3006475b828c83af1d9c0eb40dd81ba037e53b8b6881bb006406bd10528b61cfa030c001003207841e580dd026a2f0c5f394bd11a22ddc1ad81e917424a543e08d8122ae22fc30d878101be035c03088c1047e459c17b879c83d300040f083cb17fa23445bb885501ba04d428f87d90cda17cc0f480511ac2154428384531cf613c20f4c00100320d6c5f38a81115a2d1479588bf209e263437a8979009a0a641338c4a83c32d5c06e88cf000200644388a51026a2d7c5b0837116a2016c87b8eb700ba07c414488d10fea2d2400b86f903c22d343e084d103d220843c58ea883e32cb47b3800100321f0c5af805d16c22d4475b90f710e2294409a837111a22d2400b86f903c22d3426881e9104208ec3ce41e9803203fc0f6899d0a66152a0f0c01916922d8442a88710cda17cc5a987631da6317449489971c823b020dfc25906e1037601b80dc836b1a6c0b7c56f0651037646788d101ba0fd41f18c0b025311f4807859c81bb234409480dd176a2c645d2900f16cd0376000812911a21fd406e8a7117ce06d45f440dd8252234406e8b2b00862d1c1da8b7881bb000400c812911a21fd40df8259221e45640f080dd02de0d6c1db8c3f127234e20b7c019221e3ff40b741e180322c6c589910506f2075e0f69674837f00045e18b771652042c3d08e1c825323445888b5100b62d24085864109ea04a43b18c2904c241e20dacb2117762dbc2fe810b044d05d607f8a4f04dd05be21a81be82bf45dc5e94019800200620aec8f31505045e3988110822b17f475f821682272db44618b1e822323bc34e818d002903ee5c28b7d1a622dea075c64b28c502fe34d869d027e4ec204cc6f50f29021e18f89d880ff26340534067977e1c3c5d780eb0c023f646c583230b66075c510405b969e17f45a8400d8bfe3b52003d127243211b43258c1f1f96303463181110c6e0782000c001000e28a400683fb0bfe026435386170982016c7c4400f818604cc15e8239138a0e6c1338242800f000401b8067001e000448483cb013228a403f85ff0d4e185c260889703b2044c8ba8087000e1e1c48e88311f721d6411783770862045435383690bfe185c01d80d71fae2dc405f8d2f01f644040614115810e2faa089c00f00022424043835b25c502660438bd7001e00040038a29129623a497c8e5510620a3c7d2936310d60bf404c40fb934a08e408b86a880b7001c00780011062219402d8fb881c70a4c6978aca818f357c41384311d8d020e0bb8690800f001c04140b594b60252003c001119a001a04ac179012a455c019c8bf06c2256c1824007801e001c000800d11f200dc3fe8909145209644648be1175a0d640bc85ff01de02d445988b722c2079c353803b112e01a430b84970a7e28ac3cb882506d22b945b8846304d200ca05fc6a706d2185c37d8deb23be43c415289ea816b455c04a88bf06b62db45b986a714b6125a04ac8bb06b2079c8ab8781011b230449c837a800f00041fe8001119a021c007800112120f2c514891d001a00dca4f8e4101c6232c53a80cb17d622fc5f087830f022dc45c3841f08b6001c727400f801e020e0438f88801f0004466800e80430f6c3b2400f8002232c0008a2900fe17fc007883111924de401b878700420fac5eb86a70076185c26091231f72154c12a8311177a147c6f583131fee1bec68584a7039602d461986890d16069426b88f702ee26cc4f84021800228a403f85ff001e20c4464937906da0fdc2228cdd18720f7c46b8a310d4a2af400a824f0c3220242b585610166033c2a9807b1796066c09a80e1133226ac0ea916100421d4463f868a80431bec5de400f80ce003c0008a29001a020c0108a7117aa2eac5b78eab170a17fc35383bf11ee0d8c01d88bf066a185c7ac84ab04420252010c083001e00041b6800d011a3e5c0008037145217fc05f8c790c2e1864265802116c623dc43e88cb1f7a2da46c7902521463c8a010c001145200dc05f88cb077e17fc30b84cb112e186463c8c45018e1eec1b480fb16fe3a3c702845b004103ee9128deb0626029408884fc818f17fc5c48d6b177e23dc1b190a3095a34e205fc5ff14da2f648b08b6d170635c41df83630c2e186445f84d309961e0c0da8335000e26342118421014d0236041800f000200dc514800d0d4a3e5c2ff86a70d661abc5368bd922c22db45c18d710f760efc1b188bf0f061e040da8007083a108448c8991014e204c20489c923c60b32041c00f000200dc1b68a29001a020c5ea8be317562dbc46586a70bfe185c01d87491776147c37d9225014a43c41528b5c81070004465807f000200dc51485ff0106111448e808d0c32033c81a838b045e0ec40438b710bfe185c2658c79017e17fc6228beb177a0da440c86fb1bd63e1c08940bf81de225c3cb88bb177a2fac8f180a506d22c04565408d801e2f5c043c8c90001020e03f8001001e00dc514891d0d4a1a9c35986af19ba29b45ec8b6d1026020c4658bb881071eec2ff8c0905262b2c5558887160202061df84631d82))) (q (q (ReplayFast.packedGroup 6 0x69653b8b64810700643ed91591d8617cc32f8a451836207c468813302aa28cc4d880830e1e037a041c019124e25c479492f32cf2500c4288605016616bc041419f977e05e600c86050e1e48bc65a8eb712e2288206bc00102da00040cf8600811b02f406b808d17d1035e0008019017a004406b8bfd1116306c00c800117fa2d1c8ac8a85242e3b0c07f823d086a38ec57c924d06ee1aac3cc821517be131432f8ba281af006405e80d71836000406b80bd0022183c54088ad168a3cac51b879d117222ec1e79169035605e40f380ff13de39c404a816c82f3006400085830aee1a24387816d919e2f0a06bc0bd01ae05b43e18a4d15662344597416d8032207c41080051d8600a409980c3014e27944db89ab086a08d457c896114ee11a435582390e26249c2d7816d165e4b0c101914702ee234c3488605166d05b600c823d1b220ddc78b88bd0d21035e00080bd0022183c54088ad168a3cac13e83f702f206940b680d703fe04546d041a580024abc0cfc8d10f4105e600c80650b0a161c2bd8799253222e43c1878103aa1a3c4d780b704dd035e000801912c22a0406b816d086649346c883770f3202e40cf81a5117a0d7c1e9849d0d1a12a4234871318dd05b60008a811575035e0008a8101ae04560d681af06fd035e65f86ce817b000400c8b5f14a22d5c5b088d11692045414480d7102a2c1435289050066119c67b948d12521be4425869b0d3a04442b3856f030e063c057806b00f500ce00c8b05102a24140d7905f0f762a5c35a80bd00322c1435a905f102a1eec17982ef184a220445c88bb0f02486401981e313aa1bd44e6855722260e6c1cf89251f41054632f85f30fb60144122855109c6528a0a6c55904d50456000801911a22d245b08b5714a22d7c008860f165a1f0c06b8815160a02d448281af2b9e38c467b87471825035e000801916ae23445a48b6114a22d7c5ad80d70ec6573c67b89291976281c37c884b022a240c48286a5291a1a740c38ed3015d045600c884b0022204c40f80a712d2214418791d71c82317436e811081af23445b088cf057d02f64b080c3006502d600c8b05102a24140d78a97008a1ad404e80a7214a25840de409d8f760bcc1a2879d110e0a7429189ec812b00643028601245e3adc8e78323144101862f987d9114d004603080110a820fd416c8001162e12f203ac019222900ce00c823918c6331c89b40118032000403080950002006400880750ffa000404e8061002202d401987bb03ca2be204ec7fd00320004030801111b22f745fa8a81016a02f4514809d006902f600c81510bfe1a9c01d817906b20da46278617092e14fc265884522ce09bc21389af13fe3c7205ac00100322d7c5aa924116b50046000801900c2004404acb4f17562ecc60e8bae802300445ab8be1000200645f3808d0e521ed2046c00117ce29c453b804a80230184008801916b2085c016cc1d17d5004600c8061002228a448483cb0e5200640008a290bfe236405a8bf4802301840468011005a1eec53c8bf711a229dc5b9402d879600ca008c001003202341e58061150223645fa8bfd02a2296c852801116ee1e841ad8cd7153e32ec73581bd0116029c4e78ad104d500460008061079623645fa87450022233c0008019214a2a045e1802d28b6399c19b892710fe05b418487ee8023000403083cb11b22fd452d8745102e234c000801902a22a045e194bd012a00444b3408d800200645af806116b62d845288b050d861b14ae790a5018623445a48c4b24cd01b600c905f1d520de4a2d81e9037a0bbc501888280c300040368061012101b600080bd0ffa000400c806100da01d65f394091a6a2d5a036c06100da035c03a8033029a1aec57c4075800200645408ba1252a2f743e081d902a230ac82e8f7b00ea22ec3c081e7118100ce537808d005200ca046c8bb01190426000801917ba2ff475f8a812832005c5e140d78002006401b8b5f14a22d545b08b4d0d76386c2688c4520c6208440f8907117a187c81d81ab01862d6411c91d71df101b63fe800100da02f65d98b4f14c200dc5da8a77141d01b6000801900c2035c036960117cd01b601b806101ae01b410b8a6f022a45d404680330636483c5eb406d8032000403080d700da29bc467810d017a02340198d39063652fc8e340bd919e043453788bb00660c6c46880dc80db000403080d70a3e2a0403688cf021101b60008bdd0a3e21c445d88bd06b63dec467800100322f745fe9419178601b44b8945b017900ce00c8032822b0064000910f14de22f41af836112b60ea430b408d91721e0c0464109800200645ee8bfd283252f45e1806d1a5a25c48ab88bf022a516c75b84b302122bda046c78100ba023206bc001006e2d7c5aa8b611b7241ba030c0d700c23e2211fc019117d035e06b806117590366303860901b1089e00c843c81b301a405389f1049a135406c40d7806e035a110c6a50d3a04e60c38ed30271084e35281b481af018406b8be08037006c3bb4075803201d206bc0610426035c10b8bf100c229d431a81bb14ee2dc206bc2130796018411080d717e100ce0a8803281af006453a91590032035c5de4221800201845f74033803245648879053014e1f74019421780022fba109cb5900c300dc000806118160fd425e85b711a21fd40f0c6770469) (ReplayFast.packedGroup 6 0x115a121c00108a908de0008848845300045f342158032240a0fbc019120907360008b4482ef00045c6416d80020fd425e8005070500a64108b02802300a40088be081b307347d1409d8da21a6a016c6ab218900460008029005a00445148bef17ae1aac582807f806e2faa008c001005200445ac809d17dd0046000802d00520044307887117de2f5c5ac8bf100fe000400c8bef086a001457c8b870d4a1aac7cd80d916e1053600c881f0d7e240a0a0c6d9105a053a099c56d0d45036608b81391e1101fe00c8a7517ae505c5de8e1f2c2e45644b880ff014e27bc03f88b9117a181c56182370d060ddc06c87c103ee135481d89010f35036600c88bd1c3e4564b0b80a7158608dc1bb88b9026628cc4b880d901061cbc48085d080ff006475b87d0805b00a403f8909000200645f78037005901fe014807f028202745ac414180fe00a45f8801900522d6453a87450022183c00291591e0a471c5c38813103e1a940a085c10026066c8b98c5c828300a45ac8f0510e200440bc8bbd0c9e05043c888d31a1a2dc20a0c01922b229d4782881f1d8605544d88059146603fc0618435249a001471d823715f6182c03a8469117e2b941b082150e260064493940302ee2b3c2aa869081a3006441088631209027658b8bea80ff00045f780299192000400c80bd005201fc5fe8c1d17d101fe00c802910e202f4008814100fe02740688a7117aa05b4467814d177638cc4398e1f11a2389c90988ed0d7e030c630416d80322f54002921316162e148f2822917321774121816d1835090e00c8520813b0064068801102821b4403f80bd000a02720b6c813103605b2114c01917aa04bc0a68971125659e422c818f082a107448389050d7e204c0b6cab7038e05420a6c8cf2815034600c80bd0052307403f409d970a004c0a88813183501fe000816d0032000403f8bdd0e0a09a203fc019000201fc144801102821b440148be710e2236405e88cf178632cc8528e670116273c4ed809d002623440a88b770f42204c0a68cd6813b000400c8b8d298e08a203fc019000200440a086d10e8a00a45f3887111b22a0405e860f168a3caca34801302a2204c51b900b22d2090c45c88bb1972198c32f83cf196a2ca45d081ab01a2133c04e807e848700045a28be7002228dc80588bb09823a741e7417f8032326437f860502fe37aa11ec01910361ad44814141805202f406b8b17119e511c5388029017a2eec046c0190e1e3b0c9098905196630bc5674029800202f40468bfd17ee00a45ef814117462c2c021800100322ff45f491590f822a145a3823d242e293c07f821522f905060468bf70a3e010c00c8001011a00a45ef8a8517d22fdc5fe80bd0022183c5a3888b047a4564585921701fe27bc1218e70805302345fb8043000200a40468be917ee2ff405e8b47048a29ca046c0bd011a099c000801917b22fd421a8d351f360502133c00100322fd405e8435002200a43688005120a2e24409820d8026054661d8846811b00040468029017a00443ed820d02a2144413388552b1607660ec88a684ff3e7c13ec25915f5099e00c88cf000a076c13388131da6241436e8bfb030e1074abf4267825e215442f8c5d015e4b4c36e869d1a9a410c9f7421196da119c11a41db803255840ed41518fb600443688267002641140a88211119e3b4c5fd856d205e005481f876a82a300443688013208a1f6c0a8865f0be6006c391801504ee0d442478d2311a20fc416385310ead099e00880bd291a099c4688f9f1c82525c368869b1a364f62133c1510cbe17cc4688f9f292e006e368801a841b0834133426b80020064135426780320004467826a841b02f4014808d002209f410687210c9e099a106c00100322f0c4688e6716ee1e84106427d82a2233c46881fd800211ea08ac001171a531c1ae841f1b7643448c38075062e2c244ee81fc811b000400c8029017a00440468be717c6306c000811504871444137411580022f9c40986d1042200145c2408d8002006401480bd0022183c04687eb17ea29e45208b41047a10d453989071026208440f86a5022a178c8b383772bae170407f81170f3208544f490f1177d02360008029017a090c288808d010609be4098855101620241d287d9228653aa046c0010052090c08c8011017a22b45a28f2b171a09bc13f8a37201622ec260837b011a09f213fc001048604645c68011102609f642a85e318ba1b7408b426f80020064014824304d75064134c8d11909099e3688396829305249b24243803202f41218c1b048b006400886d10e8a183c4098821103e0844a4688d11c82241c6d78227004e1702030c85510161f642f9806111560cac86442438002004436880bd115a2d14795827d048628dc8b4879d1176107426083cf0422033c7698633030e07143ae869c8487000405e827d00221b44409821190aa30ec64785e325a605ec19441e78ade2042046c0cf1da61b7431840838032306a014c02917d2233c5dd870f003223447674029811a00a40218bf68053000406b808d017a020c3ed80290a2211bc40988d110aa229c2e788cf034907668a18808834b00645418841124a4b740cc408394f2084411a4029919e001400880290f82020c52e88d10349020e4688083004e0ecc52a4029800a0044014808311a2037e0d2809501bd)) (q (ReplayFast.packedGroup 6 0x2f4a0a4c30305f104fe34e869b030e2f4208ad045119e1f3c08a801504ee21849348cd9205e1b5c5fd41158f9e17ac3918115069a2f4a08ac7cf18a21a740c38cd881bb028c08c866d0be61f3c4688d6100a2142c2a8801504ee21841a887a50a39001609f80bf005a1d14279878710e2001452882c71696233ca46846101ba183c0fb83b928fa4abc07ac5870b8103762308b51058e29445a7910503ee0ee46a7400590e20524002828f02ee0dfc08a844d230e0cf41bd4005829200b405f874509e6523406e80f503ee204c002947d190e2dfc5bd8b1515f640542268469045e3b341bb86c7117a473c0de40f5a91a13cc112800511a228ea06ec7cf03e20374051cad50da2198c051862d202a3ae407a8eec83e31f3c2f982250cda20a461d80611c2221841a9801517a61c9c54a41b9888e1cfa0a4c8cf017d04de2ce882902721cec8ea829b002a45dc5e98012817f2d6405f802d09e620a439d91d5002a085c57c86a50025048678480150e4e081c0908136817f02fc09fc2a5012e2d8205fc0bf09e61e1c4388217291a094c5288b4f169611841dc8ca703ee1b0c6a740dd9052550486940bf805a13cc06e80bf02d9037601684f301ba0a945b08005017e2e3a06ec02d09e607c405fc0bf09160e0205fc6d1107e234c32791990e4202fc06e869b0372305c09f921f0292193205fc6d111a6193c39080be83e307c41298a51058e2d2c5a8948d28fa07dc2268461093a161c1dc826b8932126a129c217000a2e1a0f0c0a303c23ae20f8c8d31f3e2d6413e821683c31f9c72541b999b206e497840dd8da2193c3908eb9017d025e0028b8e805b00b460583f50b6e0b2404b88d103c100b60168bdf012e0aa45aa8a6d11a20842016c0dd03e20a940168b6083e3025c06e81f11a2a234416841f181ba21c420441db90aa0e9206ec4ff03b6037412982a481bb076c04b80dd04d6233c04b40dd919e1fdc46881f104b21aec06e843b160d076e04b804309e6025c56a84890dba0a2443881db058e04540c388d10d3a0b4437c830883b713cc04b88cf09f20e5400281da89ff13cc08c809688131aac37f82ed085612cc1958a20823310a4554901a812f025c08c82a517be094e2048af916c104665eb8097175a085c9078b58812f3e245f882e1012e0464279825317ae13e61708abf1096216c17682eb0df21bfc22c8111028204e493a425389e605dca468b83160e12bc5b181d991a613fa0bec6dd00f5025e27c809709e60e0417087e71052434c3d481d91c962f24274825322e601ec6a6817c89ff0e6427ec84b157d025e17084f30fce13f45b08097072b2d541638b4b291a25941ca44fd89fa085a04bc09721a513f6279878710e2234c27e8bdf150a2de41ad84352172089c57c81f705ea1afc61844fd89e60b84469827f09fa025e04b84e909c21f9c41481d90912392c8b981831a9a31d204bc7e709ce19447a5870719b2025c84c807b1ca20acc2a244fd8fce434a27dc6dd0db201ea27cc4f30fce3d4a279c0370022302c1fa847511a200447c444f18d4a2c1a0c4c18927dd122e36880130272309c2454475859216dc559859c87371c54875404790aa178c40481d92286011a00cc84f18c6132423a839a800f0064003410f8032043a26bc019189511ce00c84728013006400440178032005a269c01925e5066600c8ce2815b00640cc4001800202b2267c0190e99133600c8d3a898f0004379409180020242153c019054d130e0008aec897b00644e844bb8032299a24cc019093112d600c8ee28967006483144b180323e9a257c0191f3512b600c8cb289570004655428580320a1224bc0192479125600c887c891f0064569448180322a8a0d0c019034111ee00c90f683a300040e8446f8032475a054c0190151117e00c8c0c88bb006475b445b80024caa22bc0191d79115600c90cc88a30064920444f80021922226c0191ccd112e00c90a488930004a2044478032516a222c0010cd110f60008e8a886700043d0408f8032023a218c0010b7510ae00c8970884f000459c442380022c9a210c0012529107e00094bc882f0004948440980024fda202c0011531100e00093088803006488c43ff8032285201ec00100790ff600c967487f3000452b43ef80023baa1f6c00111b10fae000932887d30064b3c43df8002589a1e9c0191c2d0f3e00090d4878f006476743b98032281a1dbc00127090ed6000957887670004a0c41e5800207921d7c00129b10ea600083a8873f00646ce439d803250f21ccc00122210e5600c955086ff0004a63437d800251221bdc019132d0de600088ac83ab00640ea4375803247921b9c01912e50dbe00c926e86c3006470a435f803232d21aec01924ed0d5e00c896c86970064299434180324862018c01900610cfe00c9212866f0064448433380324742197c019155d0cb600c8cba8657006481d432780023c1a18fc0191e510c5600c8ebe861f0064734430b803232da184c01919ed0c1600c8cc68603006467c42fb80323322177c00115010bb600c892685d7006449442e7800217ea172c0190d110b8e00c892a85c3000428842d180022dda164c00109790b1e0008b5e8587000459442b980022eca157c00117e90aa60008bdc854b00045fe429980022e82147c001178509a600086f684cf006420042458002) (q (ReplayFast.packedGroup 6 0x16002805b0106302a02dc129000a11d41fa4005811a1fec002401186de003e22581e8800b003c0468005121202f45b08b5b058e294422580c7165a0d240088b51089a12b40ac89bb00b608940948b4d0ec6021c1dc830b127d016e007801116a200145ad890916c2112c1638a51169e016c1b7836103d10046007800516b6031c596834912122d8422582c714a218d4469876307724a4c19682e3094200c400840c7800a003c5ad890916c2112c04680bd058e294411a8b51089a12b411c81290ec62d2408782bf1e060b8c047898510961be45a78b4b25c2092404e931b02dd00460f081d7151d003e046800f012e003c00282af00221f2408a82b9046a0a3c09482d1026e0ff2008c00f022a0ae41e58005046a0a3c157812905a20d6c1fe87671cd6004425684670d0a0c0466b87f9026d00461e5800f022a0ae40028235051e04a4168835b1cd61d9c20f82af05de00443c380c701c504de3b384ad0896335c7be81e2822b003c11a83cb002202341128129012e0a3c1688005123a119c18482e703fa180437c83b3013a1b4433194c4812f2324152408391920232007c08d119200140418813086a2c1c3528115001e04a404682e7006a025c5da813716f20d6c0a88c3b22761c9c1038c732ca6529c3bd400f811a23240df8115046a0f2c008808d044a183c09484350f0e00145428035178a2de43a2835b160e089c85c896b06c207dc40d85c108aa065410d800e837f04540468005035323245fb4115837e06a409484350796023458381150d4a020c67e80750896204c0f8820d042109f65fb8a8516f226245c741a9923a04a41e581a8846b233c04641bf923a09fc094c8d10119045621a83cb160e1adc19f83e100ea037622581d6811b3e2408a808d16b203745144115842e02345ac811516e20d6c09484350fea00445148005047a2c1c85c8949044e1a94355822f019e2f5c04191990e02204c5de84550f520a1c0df4129811a2d64002811516e60d6c53c84350fea00443c38a29160e089c35a8083025230c20dcc6b50d6e029c4c8827c822b2334046cf8917e202343fa8217022a2d620d4c00514f20a8a08aca75022902365f8821711c202344698b5905ea0cfc53a8bad177a0ffc0dc408d842e2d6430781a90e8a0f2c4698235086a0bd419f8af901060f842c38bbd1e2a023450d423591a60f2c0088787035200141448b75086a2be4041807507c2161c11a846917d60cfc5cd8bbd1d9208e457289c1044e46a476641a99f12085c00280350ffa06a45ac8beb067e33f41da821116161c2c22581e0854700146ed82348353085c1a28b59000a234c01a821703522f5c19b87fd00220e7422c87051d4a2be425586a519be0a8a0d4c8d3042e0d145ac82a70ffa00440d48af8868b2d645eb945f15f10cde0028345177d0a9e0028035042e2d6417a833f068a12b45cd8a7517ae505c1538336868b0cfc5dc8a651616112c22b81e085eb00145f5427d93920e7a129c6d31066159c39d8c72835b552409f419d8e4206720d4c6a52181069e238839a810f0bd40248087034e2c1c0d481ad0779021e256804904fa094c0618c6304723c0c1ae808684a71c641294325977e2c941078b728607030c63142f988f607a217ac81d068a07dc1798a4284fb206c2ec82150b0625fa12cc5ad1521094e85a82e2848b3a4410a86b1175107c619f8b0b03c30dd411c95d10185075e54b823d18a906fe85c849f03ed05b616b8bd2827f004c6138014825310ec85c82f503ed04660cc83131f1e342a05fcb8520ea2e0a051c6d909d2159c960859e800b00143fa88d11f121ff4002c037000900b63558ba8800b001401680a3054a04dc5b040a3805a001405182c907ea1c7c1fd40a382da00b409f800510e2037c05f80a281bf0a3c2198600817f04d443881bf017e2d3a051c179001a0a3c5a88b1b174a1ac469b402d89e6028c08c816d09e6028c1128ad5027e0014016887109121b9c0f0804301be0fd409483e281bf096415f80df03f905b646880a2827f233c051c00501462fc44388179177904de5048bb481470014016813f16b2028c06e80048147028c01684f30c9e234c0b682c70ec63c0c425882925a6210c09b416d91a629d408a821682c3161421b8c308293204c10a413f854a2d8421a8b070d4a1ac45da864f11a618b40678422826f29ac4a687391a990456692823481bb085c5048bac817f29840eb40a384a62d6204bc0970549001601684f3017e00141fa8c0b01ba233c051847d07c6403c09b40dd82da001627980bf0f9e00b400280dd0e4e063408a80130d461b440a4411589e617cc00986d717a6336403087cf06a6384206ec0a30f9e411406e81150da21b5c5e98cd904fa058400a411581ba015482287cf022a005446883f1023209dcac141158f9e17ac391813f0d3a2b540c38c6d00f5037682287cf0be607c408c822501ba0054414886081bb4cf4391856904e60ca2051c7cf01460374393818d022a004c35181498dae2f4208ac207031a1c9c3e785f30cda2d4c3bb8cd917a645dc23c81491c21037605187cf208a037413e8015022a1b5c5e98cd902c30d3c45487691155045682287cf002a234408a88cf027e05840c38bfb205e1edc81f8167083505863e78cd90ebe05841a78325048a104a13ec7cf0bd61c8c09f81f198da) (ReplayFast.packedGroup 6 0x1be406088131da607dc36b841d0d3a576c0d8840d25e1030642a87db187620244058c8f205e0304614827704c600541a98e3f163a38443b4869c826f001442a81371da620bc07c86dd0c6248e466884b904c630a209bc005119e2154404880b191e40bc0608c29012609dc7f3826281d701b4a3180eb05c60bb42158b65165e2c4c238832f144104ae1b1846d08de0d041bd406d810a2324042806d044a04dc1a6800d025608544098fb109820c8209bc005010a01b43e98835044a08b446788d11f3e04dc086821b05ea204c8cb819b0ab6062a17ac005010a01b43e98fb10f52139426d824f00f64adc0c2819b27de062c0808d6c8437105c50c418b810a01b4112822d171e0ef45c44137800a021403688d11f3e233c112822d1aba28f44099197033607dc20b810d09022254af58745065a0ef482f813707a2062c780417391920212036c085119205cc1a6822d021a0d3c0368a25102a086a036c173069a04341a784810e8a156c0364173800a08b41ad834d05ea0d3c7cf822d02e657ac3008a6507350d6e0028085069e08b409788cf06b628941e986a52c2a0fcc45195eb102a0c7c0fb86f9083a1a6c34e86530716159c46f80c886b70014042812f119e0d3c116874307a6228caf586a506b60d441bb855a86b70d6c0f843bd96fa2dfca108361001d086e1168b89045a2fdc5f18bbf0786086a1d5d489073f12041cec81503c9067e0cf8bf684e72ed41398b7c8737261c58a8b63041e2dfa036c22d0a3e2e3c5c48b7d1e6e2d8c5bf8b852842441423d87bb00d90dde79b881529e10d0e03c86d90755019e0338bf684e7261c5d7422d806e00141bb8813010a08b41a182150d4a0d3c0fb8417083a09cc1f988cf025657ac075827f8df209fc1c5434386ee0214139822d069e0d0c2f988cf0cda204c1cd812b04290e6e0028ed301e608244148813090e02145a986d70e4e1c8c3bf889d06721db41cad19303ed0dde042827300c20d0a1b6d1bd00090c8630b94bb084a2df2139c00504e6204c116834f1f3e0d0c4388085119e010c769963503ee100420b92d706420dec18783cd174905963588a26822b00142f987d90cda0f940288d61217a250c283811501d20592139c22d069e0d0c2f980850fb221c446780431c220d4c18f86f905fe2f4c13942ff82f204aca3d42739c220d4c42a8c3b101204542b38c4700f508b61a18085045a09ca178c005263619ac03d4273800a197c44d8ed300c108b6042835d0685045682282f10029006e00285f30fb2197c27786d10036226c0f88727022a068c1399045045a0d4c17f875e86bb00142f987d90cbe29141ad81f101264c6ca4085f91c210d6e002822504e6091c0e9822d05aa2a6a095c6b102562ed21a1c037010a1f641a78343069a0cee240881306a23e7c170808510aa22a419d8f4e868700141a7834d06a202141128f9f06ae23ec0218c6728ca0c2c1a1435786a20b84042826f0ab50d465c79561063d0d3e4688084869b233c0424345963e386c58c4343978a2ee45dd8b691c0a10b48fc961715ba11b423780c3065a08e20ddc05b03be1ac410a82f70bfe0dbc30c815500d2267c500810701c1047608681ba810b021408e83f8867f13048a94337a90e001217ac3d30d4a5852042c8cd010909ae6b58bbf16e637745924227800a03dc4a842078bfe190a0ecca7903770dc45d740bf87a602fc3558bd92ac62f5203ec07d17b101165f08beb008a2f5a08ec037010903d631884e10239038e9e88004810b085c5f880e3010a29d45c3898717d5038e5f8808501c63e7c5c38b7106c621c408140e3810a2e1c54381ba810b2fc407a83f901ea29d45c394f317d6038c54488d3177a07645d685fd07720d7c0f4808513ad07663a28a89084a183c65381f70772206c2e0416fab521dea07acbf1170e081c5b8836301ea2eb47cf81d90e8a21c40b78401065a0aaa103c0f514ea2e1ca798bad084a234c5de9105093a081c1e8826a83b303d40ec8b8f089e329a0ecc22701ea0b840ec88d309021004409884b05ea2a4c40542f999de001217ac22701ea0b840ec88d30802212c24088130fca0e940028cef044d076600284810732204c4258cef101620241d293d50fca450a07acbf1000a07643689487044e183c67794650e8a2e1ca798b3f2bda156c103834301e907665f881d91f3e0b8411384fd05d5038e0718b8683b3089c17081d8849b0014327889b114a0b1c1268310858f13a403c88330346001444f87ad04aa0c42086c10d14c10afe0748168854f2e6c3e68b3e854729544c38b72850f32645eb427faa4a1a72126c00509ce3d2c1268952818f00142738f4b12a6031c126cd110d4a0522113c227042d027600286d1013a15bc2b38a9b263a20bc8158092844f089c5f8423586d60932113cbe114ea2e1ca798425093a07dc103802906ae126a10dc425194e01d41038965085a156c300881f0b8108465bf942105f22df2103c461077107f609b8b6883e3001432f8e4c837f2ee45d492ef05f104de2368363026e192a0b7cb8716e211b41b185b5026f11bc1968341151d01d62128ca707721b0c21690d11b7601d46e4849a825315b42e64115800a0944123931b0a71043e21c8b0681c710945eb8965194d031e36c9144817b27a40de84ba811b1b643988c00810707bc583405b86da))))) (q (q (q (ReplayFast.packedGroup 6 0x3dc8679439060e116c1219629003e089c9c6805701ea058a00fc005000e298c867943908b60df407b83b1158a007c158418b83160a94154837f11a60c2c147418baa3a062c0ddc00503762f5c9d190ce8317062ca8e41bb800e06861eb8b22831700140038d1911a606041eb8b2b162a2c7c7d58b1a8303001447d90cf28720df422d8251041601ea072c0e5000905ee086817786e22eb2045cb3d07b22c82042c72302f501b63f28e8280c717a442c88aa800f0214464800700da0abc1528177010a449c1a782d1075e0d8c5708fcb06820cb40ac808b1362276c09583630342087416682e900c6598a09bc8cf01bd04ae300809d919e0a3a036c007054a21c40bb808511a204ac168401d83d20012003c0851192007409b806d0302077ca378005010a001c00e813700da0604358821510263574a7f881b03be0bdc2ff8f21038a06ea036c08500da001c00e813705ce02742408215040a1a9446788d1063e1be434d80050ace529ca36877b0eea536ca56840c813b00140428007003a04dc4098d5d11a23e7c13e809d119e100410d881d021a213c4c4821082cb059410a40c985c234ac2fa401d800a0324003801d042a1a9407e81f7083a062c0f4c0f7145a3ae20c5c06d003a04dc042800702de085435280c901fa01d42ad818a82df00143ea8255114a03e41ca401d800a04dc0648007010a204c6ae801d1f3e09f404e821b05c63c0c40e905f0e2a21dc24d842514b247bc0eb401d800a04dc003808510263574064816f025a519400e890105ee53fc1ef946f038b261c598844b069245bc0b8c96103ad0076002806d026e001c04288131aba25040b7812d28ca0e4c06494bb0d4a161c35b8075033e062c162881d130e03fc5a38ba3139a01241a4801d04d905be002806d026e001c04288131aba032401a816f02e2107448090cf29fe53dc37f88ae82e332345ec8171279106e617085f48193001409b8007010a23447cf827d0192204c8cb80f90dba18c43d2839481930014042800711a201b46ae8343187605cc27088cf1e060c7c28a884b0df2202c0b387b70f46194c06482fd07d61a720d8ca170e39069e2fe81e883370c945fb418b80da51945c78b8916f62cc458a808716fd05ce00294db1a2205f43184137800e01b404a808481d72e443e68b34817f2d1c3e68ba28167204c10340b184c213d45e740958f9e0db442a84292036434c13180b1119e4bdc3db402daac62eaa003c173005a001c09b8b8e800f01b401680070dd602fc1e986a50d62060403a809501f6261c05980eb166102ce042802d00da001c05f83d30d4a1ac40c08075012a0a2446880b2812b2e7404a8bbe830329841394075800a193c9e79199098618a2016c00700da21c401b834d005a0bfc03a402d869a00dc003806d005a2a145c78be917462f1465384250ab61814410849503021e0426284f7155a19f425b41818d6e1ad40538235037100b601b806d000e0d3401688710022062c65381a70d4a1ad419b82c528ca05e45dd8b3708c210940c0418b96f602545bf401188120042016c03710e2021446880431f3e18040168b7e830b2dec5be8a531709060619695cf15b505be6768b3a81f7324428740eb94b202d45c240b381660a8c4c3846d0c022992059ca59170a00cc5b1409d97ee02cc5c44075976a0a443408bc4805f2e445da8095174900b60958b6880232ee45cb809517bd003e358802c800f01b40428a29013a1bac1e986a50022204c44a850f03ee06bc4678007005e01d45c78b7d16fe2e14a1095cf001d00be0028a2905ce234413e8401063e212c37c8449072e23bc34e802f0ce5001e042806d013a28a437583d30022204c0fb850f112a0a244688a25082e09f407583ab01f61d1400340eb945202740368011102602141e988cf11a2289444a86a505ce0c7c37c9563072e23bc34e8351005f198c2cb816e80230274514806d07a61a9404280eb119e00bc0868075171e2e245be8b7f170a5084ae7801080eb01d409bd26117ed01d6086855b084a01d45f194d1198101d640a8baf078601d2017c8d1005d03ae04e8a2900da0f4c35280850512233c4688a25005e04341cf874501f603ac13e40fb9e6e03ea017c005187628a417383430bee04dca4395eb063e1be40174137800a00d41cc867310960c9c27640fb80b608540fb81af0dd62e245bd8b7d170a0ffc268878a81d707f41e880b3095a275c5d58b67000f0d8c00340b382562dca04ec005145201b44388137013a02140c5834d0166204c76981f701f6121c20e86d7030257ac1f9827f01d506060028ed30dae309c10480f3038a060400f876d071d06067698181002a215428a818504f60ce444c87b681f7001420e819b154210945bd8b7d170a03ec598933b2c4246e481c87811b962c52059c005010a04dc04e818b10aa30ec4058c8f2b5e0d3c06480b30d3a52cc5e983cf05aa0e241c780e907e502ce02d8a29069e3e7c0428855191e30ec09b809d069a04340c586f90e4e0c7c4728b8f17d22ed4aa380cb01660ee42ad92af103e04d424a88fe8193001464788090ace202c0d8807b079e0b54064838e8363323c0c088e50309062e51482e104de120204ec005026e021442a8a29119e23441ab86d1013a521c37c831f2bd504de0028085145201b446887db008604dc467833b063e) (ReplayFast.packedGroup 6 0x1a94409838d0c6102b601f80a5154221c40568177030a21c401f80a5154202b40a78177826a2fa45a38d4b02ed02b60028007014a03dc05693cf0ce6346c09c8002815b001436e86d900f604e44a740a5807e21c409a80070a3e02b45428be911162d1c6a58bdf029a05dc02e82730d562f14150919b0516181405282e50b462bf20bbcbdf029a2a142278bb50862466c583836f0052029c4bd8a050f8a1e4c11987dd0c2d02b6170803f10e2058c0bb80ad02fe1f64122881303b505fe09a8a7506e2070a056c1770a3e001c1fb827b119e21040ae81a5124a0c8c18280ad02fe134a13dc00714ea09cc420815d0646249405684d31d220f1c35586052b9e2bca139c00501ee3dac9e384e3250a131c52392ec82ef21c40bb88d1001e097e09a827a82ef001400390cf083a4a14278866a82c7053c0c2411f82c62cda02ec00501ee199cb0a862f0dba1b6426c807b25da092c0c7894e807f001409a8289007e01741778229054a05dc27782b90bfe047c14c84210f82311464b861b12c209c4102843305a21804175832d066a097c1f3411f800a001c0bb84ef00ba0a9401f83e500a225743f9866d0be658d46b092210aa201ec25c80df08a6166c944811f057d05de02e82a9054a00fc138843319310176002803f10e204d402e84ef04f200142778871026a09cc0bb8291053f1ac41214291800a13bc13ecb6708ce180413bc8cf174909ce00284ef04e505de09a8a7502ed0176002803f07ca21c409a805d17be1aac5838243083a46545da405d80ba00fc13b827d001e0b844388135000e09fe12282431026011c5d6427d800a0f9400380e51c32465430986a1048e10740038b070d56101438780ac84ef00fc438813511a209dc007827b84862eb213bc00511a2433c20e808280bb001401f8871026a23ec13b805d04f32a141b88bb480bb21c402e408997ae1bfc044405d800a23ec007813500ba090e2ff824284ef001401f88fb04e721c409a88d10443234c0bd403f800e00fc114826d00b60a941778135000e0fdc15482210532115c138820508660b44171830b05d60cb41d983a101ca0ae48dc89a90b0e4abc35e843f095d0886002805b05520a94003813511f60ae4138820508660b44184831506160bac19686f9074208844d4427191a2085a01fc007007e09b6002958102722f4c131c003027e159c64941f98e421a6a01fc03f030a010c5f84185800e059401641498292011a0b2c00502720592016c007027200b420c9549082a116465e848d1e061a8c0f5884b030900fe01f800703f2053c469829e83fb00141238ee8829f001c09c8f09029d07e600290cf02824a1201fc005000e21c409a851f11f600fc0fe8a8517d2113c5bc8bb517be046c218836f23362c1c40f802901fe107409c89a5140a0ab420a8279066611640fc85fd0c0644e20fec03f0fe60b8405cc005000e04e40b28007027202e420c9549082a32f424686a303d6201c0c2c56f100a08b462e416585be341c942882d1939017600288fb17522d9c5d688cf06022e9201fc00511f6234c468803f00ba2eb205cc005000e4a142f78007027220b42b388a70d46212c2c4405d80b604d453a814f178a2fa422780cb086211ec41083331afa017407f80b92545053e01680fb800e04e420a845908f20b8c00a86f9026500b60028007083a4a14583882d0d4a053a00fc0fb14f1001e003801f005a233407640fd92760012016c00701fa0014016801f1452001c12a8d5102ca081415c9343076e17fc067872482cb00140168d5104aa098c0b28005003e28a4358800707622c1c20e88e307210596a288006805b00b400380fd84c6301a016c135000e098c102816503fa00b40028263000e08140fe82db144a20542778007040a007c07e8a2882cb001c1318205003e28a40fe82db144a20540c2820702c906160028007040a007c51488fb048900b600f8a2903b20614921802c84c7233400f42438c2e00ac1b8420ba72e2faa0fec037003d060600281f713021e5a079c41d03ed007e003801f03fa234460340c187aa2d0200fc007003e03b446881a0803f001400383b101e61d9400380c1040a007c0c082da83770efc4764181944a20540fb83bf082d03ce003820b018323440c0801f170e2eb44698bbd018203cc1524181800a354427782170376060210dcb3507b22c62108cb2f09ae2cda08ac8670ada2ac2060c0c1042d03ce5f880c194ea111c1e889d717d5007e00280070436007c7cf811b0486233c60380ed040a081c08a83d70762084417186f90182204c7698ea901e6428208ac0052c6a3b4c08a4243800e086c08d801f119e351a11ac0050b2a164c339422d9fd6001210ec2d1078a0b0a10dc8d1003d0846438810d06e200ba00fc01f000e082e1df8b70840f13bc0024205877e0b4200fc01f000e07f61ea8b3e83d3001407b90cf28720c1c9c7401f842e001c0d0800511a607a400f8007076204d44ae80e31336016c0868b8717e22f845cd8bad177a53cc2128dbb085a58842fe844708f6101c572849511fe0c741b5826683d3001400f800709de06820c5c00509de197c726889b04e2091c0d183530581007e003818b003e07161ea81cc803f001c0c58d4b11a64d3400f83d502c72cec6dc8b3481eb202440583a50ace15b421793d4803f00140038a630762)) (q (ReplayFast.packedGroup 6 0x1d9400243259aa20012011c02300090c8e3ef800486433e04002431f945a001218ec8fb00090c1e2e98004860b566400240cd819a001217fc83500090bf6867800485eb0e1400242f1961e0012174c8a500090b9695b80048127024c00242d5a8720012074c0e900090b362418004858b226c00242c1913e001215fcd5d00090ade9fa8004856b149400242b180b62562156ce1900090a8e9a1800485435204002429f929e0012148d18b00090a2e987800484f7560400242798ce60012131cdd70009097ea59800484af326c0024255a8ae0012128d4270009093e97680048497194c0024247a17a0012121cdc50009090699380048443016c21f421fa50a00120e8d195000907169438004838737ec00240f981f2001207bc0f70009064e1c4800482f7016c120416d871e00120b4c38b0009038602d80e082671104002412588860012080c387000903ce12b800481c7092c00240d7849e0012064c251000902de12a8004814b091c002407787b60012030c3e50009015e00280f311f900fe00280f71ed61a9410a402f80ae0a9401780d7014900be002803f005e001c05287cf237a048201fc057005e038c10b87cf06da01dc02b802f000e018410b82a5007e04da030c007005e038c0308829014a1f3c1b680c8814b085c02bc007005e21c409a8057150a029405b8371176a04045f840b7814a015c017800717e21f3c09240a5805e038c05b81330f9e0292099c05717e103d6170813923aa03d414a8731100e1a8a096c7b9014b0db403bc8290191015e003802f10e204d402b8077014a234408088cf053e013a080c00511a21f3c8de80f715aa4a1403740a5800a00bc03b87cf237a015c05b800701c60324409883d17b60914139821480ef015c003802f0f0e21c403b80a502660e0407dc0050cb603dc9e38c1709d23d1a052c00500ee015c0178871026a04b41104077800a015c017887105c201dc052800109fa0572052c135001e029203bc005000e21c409a8bdb107a234c0bd90cf083a13c40cb4057800a02dc003802f01c6015c3e791bd105204840644057805e040402b8381000a001c1298bda80af04041c08005020202dc003802f01c6015c1ee8bdb00ee20f40b4860d236204e47848c9d02da102c07d416d800a059409c856701d210540018387277905a60028bdb219e1b640cb4101800e04040b482eb1096210c0ce4169800e116409c91770339040601780e311a602dc170810102d20bac425882901e905a6798846908d6119c1b78a5516da100c70d832b160e06f417b8493143a029a080c005000e038c07b93c7279e2e9c36e8cd881c700141f280e2816f00bc4388135044e040405b82788293001441491d5106a4e4a05bc101005e001c01f82270f0e21c40a480b7009d05260178101044e1e1c43888cf02672eb405bc05b026a001c1fb85ff0d623c844de81df05ee0dbc6188da50b0a15ec30e81d5016e1042080c101000e00bc3f2812586da04865e98132820300bc003822710e204d40308279005e089c0038061001e00fc4388135014b090c0e14061800a0b8451e882902ca04e403680f501d235cc8b9403f800a4f845ed402f805e0184114803f054a029413884330202037c084c8cf042d040602d81c5039a09c416892a105720bbc09a8217119e0a3c8f5814903a2360419a84cb1e45029602d802f00c20ae4114803f038a0a9409a82a908ae029421982d106160cb41758109074226a446783a8814b00bc1384061800a00bc01f82a5000e03dc03080570242198c02680a5000a0f740b48101024a28fc1474121800a00bc03080f7054a001c15482710866326418582eb051e212c9e393cf1a361b7436c8c6b18ba4a1415b4061800a03dc01782a5000e0174030827b014b10cc30082eb051e212c4218a6a80c30014003805d01ee00bc01f82a505521bfc64c843307ba0fa4562402f90e204d400380a500c200bc5428bb506e204cc36b8bf11da6215462e402f80c200fc0178c07014a1d144388135000e04840b68b07042a1074409825f10aa02bc20a84590c02233c1218ba482db04d435886b70d6a29845d58b672b9e25840aa80a708ce0c244dd82eb040638a2090c007029205b45834061800a029400380f7290e001498d84410bf205aa026c0050da2521a017c04d014a21c409081e9026a018412188d3005d01860f488d104fd0136052803f10e204d4131828b032609e428f8871009a233c10f80610429087e358804e809b4cfc13f821514ea2f846038b07026a258421c802912f6349459f837b009a41cc1754193800a0a2c13180a50cda03dc00280070c5a4c6c37386e308820b5c2098e810792106410f8ad9032615c2145c263014a21c400388d104f6234c09a817a84ff1ac45d6427b800a50e4867830708860bc2131c005014a001c09c81330da62f4c942955282db1074056c139015a04ca0a4c16d000d04ce0a480048243001c052813902421c8c0994061902601820bfcb350f862eaa0b6c0050d4a052609c8262815b05b420c40a590e204d400382e1014a02b40a4800f04fd0526056803f014a0b84003817702fe05243558bdf04e7001435286ab279e08ce5b68467108105fe002803f014a0ad4056817705c2001c0f78b07083a4b34ad784131d024b9c10f8de482ef001407b9439219e56bc20e8b0703ee) (q (ReplayFast.packedGroup 6 0x4d453c8b73265a0b6c5df942317c60ee44108029051a26dc1018d0305d500fe468801d807e007407d403f803a009c062401d807e000400380f70cc604f410a86a5003a18cc274821e827b000433180f7005e00fc10a86a50c6613040fb841d06a208bc61040c5818a055a07dc03f010503165de8bad199e009c5de8889007e01160fb91e90bfa11742258437051900be010802f01dd00fe013803f029604f408680fb001a0574062881b103a2c1c022814b175903ee0a5813d02ae20744448027021a0ed45d68bbd08f61c642fe80fa82af00845f5413d829604f400383570ae6055c0ae881d175a1ac4013800d160e0434022415d804204d40ec4157800e04f41ab82530001052e01f813d00020084113831105fe19fa01fc13d1026001c0308325007d04f601080ab17d5041e0f4800081f7112c14640e3937624fa055c81517c1009e4678026805f099419c820a804f001c0108001004e234c05580fb042a1a940fb841d04fe196c5148721005e07e434e82e70ef216440c3830500f6055c079816c8157233c05540dd8d62240459a8bb51e624f22055c135000e008400080271026234c01780fb03b2206c05580c5160e0bdc5d685ff1e42011206cc96101b9031660380010e8a008409a86b10d6a1adc4808a61175e2cd440e834902aa26ec06c40ab800e0004013881301f6018401fc0b706720c140628256805f196c514872105ce00bc3698bd3043e0c140798d63049e3a040a582d30c9a1eb425c80e8805f1c8432d81f90d3a004c3bc8775030e162c2dc821f060a01ec00a815701e60b3c150830c804f233c01f8027005e020e13f8214807f00bc013802113be1ac42ff813503b2205440d881d14e200f60228b06804f001c0008017042a008400088d314520b9c39080070cb61a940fc80130ef21dd4104858b0b72087c03d8015059e104c9f381b50047038c9a740179452204c0ce82d702660a52000c001002e09140008017007e003400780270046008409a811d021a2c1c40d881d008a013c0554017802e00f410a407d80c20c9a01ec03d002e008c4678021145200d40008027069e2c1c17b810d20be06fc259843903c100f601188cf004228a401a8001175e2f646dc8bbe802f008c00b88cf004228a401a800103ca00f43dc87c90522047a01ec03d0002008c00b88cf2906009ca4d802103ca28a401a81f7199e10740d7834d20be047c041807c807b00040038023119e520c013949b0042079451480351026161c40e8151038e333c82f84ad037a06fc36080a6802f00f410a803d004228a401a8001004e50240f2949b007e520c0fb8ccf20be005c382807d886e06fa00bc30f199e0b8c00b8f30807f233c011403d804228a401a80070002008c03e803b038e015c4678001004200f40138db9065600fc5b44057873a5022000c027004600840838001027a0852000c021004e015c08380010046232401a884102ba069443a8dda827b09cc055c8c90069015e083802700ae301c01180210fd6007c46780ab1d2207dc10a8b3b17b22ee420e86b5035e09cc6c184370c0a0a4c1a880c3045e28bc82c88528157001c0108023004e015c083881300fa178c3558b07083a0d44ad780ab1d01041e07b8007020e054c318813d09d21e9412741538db21b7412780f300f504f607b862d0c62065c27081d1063e054c5e041078042009c02b800700ba28a401a80f70046233c070818d007607dc713841d0d4a0d4431895af1a363a046e7869a81c30a7c27d813c80af008c010800700c20c9c1a0841d043e015c583807d0d4a1aac01d8567031a000a041c705061610ac23584371bbd00ee4098150804f2344011c021026a009c011803b001e0034122811d021a2c1c40d881d175a011609a8619035601a407f8a01133a041c070403b9452008401a8023004e507a011c027004600ec041804517ae0084113831101ee1aac7488b07102610745e4831f177a0c4c9418198808b00840138023008a020e5148380807703dc0138021000e0c9402b8255063a0ab40528813043e011411a85670db200ec1d1402385fa1074011808302ed075e40981f682ef001c17e821f01ee1b6402e863109d205da011c00705fa087c20e82d501ee008405b8057004601f458386a50d5618c42b3803b89ba2eda013c021004e232c01a402791a600ec013834f08ce0a1a013c007004e075c4698283051600845148035007618d41da86f9069e06d43528bad17ae0c54384803e869f008452a8b6d16e62d9c20184b306c2112c1b781e083af00ec013800700c20d3405b8339060a107412b81f7102603163d6946d09be4a24074403b804e008419280f7044e00047b583110dba1a9410a88130581009e01780c51196003c0108135006a2eb45eb86ff00760b8c5a181d9096609140138469103a075a062c02f004218d45148035175a2f5c35d84b30656576401fc135077e119c175834f135100be00380f701ca3dac90d803f0b32204c10f824f11960312010c037005d0016010800480b7016c3c5437d99e600121bbd5c500090dae651800486c73294002435b979600121abcbdb00090006000800486a715240024351a59a00121a7c05b07410d3677a80048687016c47f434191fa00120cbc19700090cee4f18004867328f400243359c9a0012197cdab000901be0378004864f) (ReplayFast.packedGroup 6 0x401381cd00c20c9c10b4027800200841578349001a081409a8a29042e233c1478433054a0cb401f401980020034168820500420abc09a8229003207341a4802707de38c42d48031051e00fc48e8a2900a2025c15c8ef3181200f411d80f0812f008400082af00320734006820505a208a401383ef1c6216a409a834900620a3c01f8a290c0a01449e4841d094247bc3078351045e1e7414e90590afa148c26789ec80a324742318465160100fe16882a50866112c226830123de282c2504031800200841578349040a04d431a803111960b4415284330896345425e403185a228a4152843308960c2425080310e962a3a013c00100320734010800d040a08a41578817103200f40138432807b000401082af06920bbc00383f7279247bc1104019800200341688019003b007414791b3012e085a013c8c9042d0066144802100020034102822905a20abc09a800714520a94219844b06120bac19682171096006400e828f07661134180820703c6056415c89c3139a26ec8f584c90406364c77f84a0803b00040844019902600ec64792d3015e447c07493ee801b09c4000c021026a009c00c80010f72014400e800d0522047410a87c91a11003600e80510002006401084cd11d5000600c802700021d1409a801d007e0144006815d007a13346678b67077e085411e86b703ee107421b8155018626ec0628bab069a030459a40c580320074028803d099a00fc5b383bf042a1adc667815d047a07dc21b8155137603fc4e689c30186029c013800d00021d1409a808101834af41a48e310b520af4250820303961c4431f408183ee10dc1df8a9d047e478c4c69113259d014600e8001042a1a9419b403d803a006401384cd174900a605a8b34803b00740138001000e204c014803f00a2020406082bf018a333c4648019004e00740408605103a206c5da80dd0079031607b806f00f203cc127406f80de4c6c0cb40c18042007402888c92d0902064648bc480a300fc014881d1026006400e8027123a03040408ccf0e1e031415f8c0705da0144427836f02e1031600c80810e1e00fc0148815078d020601f8029102a204c00c801d004e00043a2813517762da415f83bf0101030601f8029102a006401380010e8a04d400380f7040e301c0228081245e212c970938e81032cdc5b4844b0692119c25e404597761c3c1e34029803200740138021177e05740838b73236606a200cc0010042001c00c80290f721fac4a08045102608540fb86a5083a039c8cb40458f4e1ea427280f3043e2f4c073807a80530064000804d1452009c3a28135007e301c0868029008a08540fb81af01020ffc0608fa916f22f140658437257a0d240aa80c31b0e26ec15e84a104060eb40e78d8a8183000400c803f180e011410a804d004e07dc0148745021a02041ff81af089610dc0618211257a0d2442680c118c502060d78b351efe10dc2e04045805201140138001009a006401f810d180e001c514801d0e8a04d4409881b103a01440408fa906de0d24129815102aa087c0e3818d137610541018c4c8103009c5148001009a00fc00c8c070052014440e810d018a204c0148001004e00fc00e8745000e2da4233844b02a2071c22f4051903a206c0868ba5176a2d9c233844b095a11341dc8c54805301143c38027000201340108019007e04346038a2917ee2ebc5b9932d177e00a488292af06de30c2022c0270002013400c803f021a28a43a280e301f60144022821503ee0ffc3da8fa916f22f1406586c5086e39bc71880a71b0e020406a40fb804e00040268021021a28a44ef9685102a20745dd80c586de0312071c027000201340108019007e04346038a29026a2fdc5d78b4116e64cb45df942317c600a4882845d255e0dbc95081ed06960d0a022c05100520064000804d008a009c5dd8a65269a2cdc58283490d861b14ae792bd1c62112c42684b10183178401884a080a300a400c8001009a28a43a28a61166a2eac5da821503ee573c7bf8c8a80530064000804d1452009c3a28021026a2fdc5d78b41018229e45df8215220a07dc3628437088e069c0aa85e1089a0cf4071401980020074010800700c20c9c01f80190f721bac3368051048e00a410a86a501f61eec3da83c70df206d207dc021003a001c030832700321bac0288a2905ce0004013803f0cda01340dd8029042a1a9419881f311d61b140fb810d11da2fdc9968bbf086e12841758317034d00a6409803b041a063483f815e803300fc00e8061064e0a24000804d1452009c014813d029600643da811b16f22f1454280cb042a1b0c36281f706c20a4c02d80ff12ee132c01c87aa80330064022cccf008900660138bbb14ca2da41df8467042a0ee4361808f03ee573c17589cb00b603fc07d8018829704f4014803f003a018419382890002013451480270e8a29845d28bab176a2d9c79883bf042a15640fb95cf05d611346458c630b0627040bd879c827b00a401f801d00c20c9c1448001009a28a4013802117ee2ebc53c8b73265a0b6c5df8be305c60ee488281f70e2e10dc07f805b05d60aac07dc4cb007100a601f801d00c20c9c000804d1452009c01089df2d0a00a440a881d14e22eec5b783bf08ce0ee4062c44b034d00a60038021003a0184193803b038e28a4b428001009a277c01f80270e8a)))) (q (q (ReplayFast.packedGroup 6 0x15e37c8ed70632015c09f82dd2a921a644084057806a520c2018ea10689012e00380170062004400e88d1102600ec2f1818d00662c1c20e8e811dae105416b81b50d4607ac5e985670ade08b413440338d4a04fc02b4031814a31da016c8cf002d00763078011002e0004467801d005a012c4688f49006208545a38be9150a2cac5e28bf716f21adc35a860503ee0a4c8ec803303da0fcc0c0403385e603c45ff40318022000400f819b006600c4590403380023d2405a8033165d012e00880012d0a067c40d8815103a022c5908bbb152e48bc8ec884f10ee45bc55b402d803a005c467801100020a2401688d101da085435b86b5003e07dc0cd843701b22fa45958bc516f2181414991d912ed00b6008801700025a140cf881516422eec107804a803b001c00b88d100ca00740fb841d000e00041f9824b2b5e4b9c14a88110ace0ad200ec01711a2001c4678001003a1b44009813f063204c416e835303ce024c5e0401d802e234400080070512004403288cf006a007c7138ea90d4a1074016801d0a3e09e423f8449072e3b5c18c401d9d5210dc71381af00020074b0b8f63163e2ee45b688bb0d09007630780ff00b6257c00e406591a2204c01d85e3031a018436c86dd043e05ac03d40618222000c65e8567056d00b6a0583c6802321c400b8011005a00ac5da817904ed016635b810e805b016400b8011000e2154421816502420b841378215089e053c0164059802e0044468804300b200ac13e4059802e008e02188d103090046003801710aa210c000801111a20fcc030800107e6001c40492d30646096c04985650389006642a88432636197c0f88943195d00460068017119e21c4000828911a2010c076804500220d740bc946516d22e4cae7846700b20ee408189c511760d941b38d6502f605d2008c011007a069442089610a3e053423484b4801b001c006803e802f008c00b8a290032020c017c02b13bd00660118017145200643078a75005e08540fb86b50d6e1074028822f17c2000421b80ff13de39c428f8cf480a32334125402f97c25464011c037002f005c03e801700022c8c0118bbd17e200268ec8605000e0fdc2e38a3f0e1e3ad41af8469020a2b3c004837313aa155c03286b50509008e01780190002298c53a800700fe193c16288d305060144352807503e2008c0d1401797e200bc00c801700022c8c5de8a7514c601fc3a28beb167e2f8440a84ad010e02a200bc001005e001c00c8a7514c601fc0ce8721002e04cc16b82150d4a0a5408b81f900d606d203fc00116462f5c01a820108ae125c17d806908962faa034ca1d017900be017806900fb00ac5d6406982c62fc2017c871000e00640178027007d018641682b4807f050409c821f08321054ad7824b074e064a017c007003200fc32782c51da6234c14180510d4a4664314802f269e0b7c8ea81011d0100fe003803f11a607bc028c019000e08545838813083a49e474095af049500fe0a08139043e552420c811705ae05f201ec00102262ee43878bde805f0cec19a807b05ae0e3200cc02f14520064015c5ff0d62001c1fb8b070c2e10e421b802b00e608542c2806902aa28044d881d50952096200cc019175900be00c8289000200f453a802f16462ef40d08bad0bfa11ec02886b10d8600fc5b8810b0b6201840fb843701fe029c4e188db153a2f82030c00116465a14480846703ba2faa028cbad08f617f453a8215160e5a146af82f706be17840d38beb109e3c0a01fc00703fa01dc35286bb036a2f5c37c813f1b1611dc13a8e76805f00f40038871004e0594017814f17e100f600c8001000e0fdc01e8b23175a29d4469803f0d6217fc03981df042a359c88680d3086e5a142c2806902aa34942478a0113620cb4005c00b0aae075201fc8d3007a00645d68007007e085435286bb022e2f5c16e872106a606d201fcb7100022c8c0039685002e119c5eb80571e06080474c8bea807b0064438803d007e29d45d686b10bfe077c10a82f706e201cc6b3836f01a6161461880db06660d945b8403f807a006403b8bad00e6077c067841d02d100f6003816511a600be0168bf0803300f40178019051200dc4668be1000229d451480ed042a1adc35a803f177a2c8c5f58b7123b20d840f6403f9452085435b86b50f2e03441588219024e08fa00ec21503ee06bc307800101a2016c3cb801d01fe0ac423f89ef0016147c26a403d805e00641448001007a2c8c5de82e7042a07dc35281af083a29d401f86050d561ad421b8bd701fe029c4e189cd00a22dc40cd820f01022fa2028c001000e01dc0fe832102d207c407c836b00f613742b284bf0a36026c79a85e525d61dea01fc007070201dc0fe832102d206d407c836b1dae01ec26e85651e6a12fc39e81f10a3500f60178871004e0032018cbbb041e2dba017c8cb17c2006446982150d4a07dc0d78289005e1aac35a8bd7067e016a017c1f7083a1a9400381172a920b74973881106a61a640da401d842a1a9405d4019815601fc5f58019003a009e5de817917e1008698d818a803b001c13d80191026234c5b88bf108ce34547818bd71096193c98d92d30e720cba00ccbeb001b001c000826d04f6050409c821f00f6105407c86dd2ad100060108001055e00341f6802f0f9201f40e6400d80020034168801d0032) (ReplayFast.packedGroup 6 0x445b48bb9004a1aac10083691d5d0026000800707ee2c6c58f86ab0231000e0088001000e000c17782c3054a00bc004800f05a2087400982af08e610cc01282eb065a212c0f192e1119e0a3c21e80df0d0a00ec129803907e6087c03d84a504860b940b440138006003c00482a5026e0044001802f0012003c00082c3057210cc3e7836d05a2001c467828f087a042c5e99079013e004c058402f80060a9400082c305de004400482250532003c168821d001610cc1578473065a00940f188cf051e042c34291490071003e4688009842e000e0178009076200440008a6301da000c02482e700220ddc20e82a30002234c1318307081a08ac0078b068093004400082f914c5000e00080ed14c60a8c00383772a4a0ec405b81c50ace2314001402f80120ec40088001000e298c07680b706ee071420e84e903ae1eb2014c84b04c24bd2005c001000e1f3c0178ad506da0fcc10f807b01f205a2004c00100220024a328787000e0fdc467802916562f14033860500b201245da86b103be13340398d67086e204c6af80d30982029c618848f1f6226ac4fd8195001501264678bc500022cac003822511a2017c5d18b7907e62d1c02492250216015c0a1803d019e0d6c0378833043d019e0088009119e00a45e2800116565194003801700e2234401a8bf7176a032c5bc867106c200943a2836f07fe042c05385b1036100a60088009119e001c03c802900fa019c21487cf05f22154468816721a6052429687b680fb0004a32805900f900a6008800900f2233c0009465000e234402f83f300b2015c014819b00fb0d8406c402991a2001c3e7882900520ba407c806e80f3233c0008007002e01c4468807507e6015c034825317a6087c03d8187035901a600094651f92112c1b081bf06ea115c03481ff03c101d646880b7057e20cc8cb821f030e097c030d54900c101c6003800111a2017c1f9805700e2049407c835a80e3465c174807b0f62028a02fc16f10260afa00bc7cf05f220a401682e103b500260048381002e017c01a800900220004003807500f201c45da4079802e0b9c02f803500220004003824d0c9e016c05b81c902664064115816c80eb067409982d725ce4b8202fc0090702002400b80110f0e017c1da87150e2601d403c8001164a29e45d792bf0d62077c4de81611acd01d602f801700120ed438987150dfe004403a8079847a01642258d2525262b9203ac0071bb62f64781805b10964b8202fc009002e0044000800700be0ed437c8beb28ca01d40138459011e0cb42258b2316e2009411c40758ace20cc64192890d462ba40c7405f975a0044000800700be0b7403a821f06b649e407c919680eb20cc64e405f800e045c35282151026004400080c7011a054c945817280132fc44698009002e00045918bbd17d64afc2239105089a112c1b08ae480971b642b1869a80132fc40048bac804f087c20a8413030e570a004c01111a6005c0008007164629d45de8beb001211342258361004e505c5eb8b4303c1009e12986d1043e012a00bc01717e20e0400b8871004e053a00bc01700be0042012c00103ea1194012849d083a033c1ad405f8002001c469805f00e3077c20e88e306b5017e41491d505f204e401680f5022e1cc4351858f043d016e32782c50289015e03c80f3038900be05b87e706fa1ebc66c80f9049d00ae3558df2802f005c5d68381002e00444388007004e04e4016814105c22afc15b847922e5005e5d6801110520be4000800711a60fcc141828b002e00a45f840178c9e0b1400b82f08053001c17084f9157e2db44258946802f03f40798144802300444648016803b17fc09140118022007415c800105860a9411482ef00560abc225802f0e8a015c4b085ff152e0d640de82390052147c091805e80af004400082c30452007415c83d70056085c0178745054a0abc22582ef007607341a488cf051e107c223844d037a283402b87b31c6247b43658c4500bd015e0fd91e9094500ee00382a5003e00c417582e310961be40da8bd3006704cc16b8ab10d2e1062017c011054a007415c8001058600ac15783d705de0aa42228217003e112c1ba845704720bac250834710f6051a015c0110056001c016821710e20a940bc809c805b048409980ac805721c40038011003a0ae400082c307ae0a94154844500e2115c09c82170056116420a821f024a159c4b1402b85d6340c1bd40298022007415c85ff00020b0c11482ef0842109c64b80d30f66026200ec017119200441528017003a0abc114800105860bbc00388d1119e0b44219828f0d0a042c1b2836705d6180418788bb117a190463180650502129c3ca401f91a210ca00ec00100220b0c01b82a5001a005c46888cf05a2083c1474017842e004600888c9002d004601780110002007400f802d0056086c5da8bab00522eba016c02f0002005c00e8011005a016c1f9803303ee085420e86a5000e000402b800700021a74088869b2a4a178c2b38241046d00ce01780010022007402d83f3002e001c409803b0bc606340198b07083a3a0476b8d0705ae06d40b486a30382316a02dc8d1002d012e6138223027d00be00080170022007401688d1003e012c017819b005607dc02c843701b22ed2025c007002e00c4008801d000200b4468804b03ee085420e86a5036a)) (q (ReplayFast.packedGroup 6 0x11f4468859d0062302c00e83e304ba172c3688011027e0b740f3401d81ee0d040708125081e30f2004c001000600640044017800600340008c0b11a219dc781800d0002234460580170062006c1fd88cf08fa167416c80078006001c005836f2b9e0ffc1878302803700340978093031e004414f84fa8033002c001800d0002204c40a82bf05b1005e000800300160b64ab18382801700140008540800b00dc00080150b3a00146058013236611f2002c00100060014514800d002a19dc42a802d0706002c165958f1015002e0018001070610942a182668013156c1c140058002024400688c90002002400687cf06da001402d847d0016302c007c01523661672005ca290015001600688c90002172c60580050b3a3454005c00d0012089400b8094800b002400687cf06da2b541128005105206e2004c0370002302c00580150cee004c004400b801600b40074011800219dc6058011031e0182008c003043e13ac37c804b0651002e0008c0b00160f8c00685cb002a167412e815a801f000400583e3070600542ce801326d211f2005c0370022003c00688550015004e467800c80230004007804d181600341c18461119e0022007c00300020044605800d0b960b8400780130d56389c40980470fb2076a00ac8d10019004e007803f0023081c00180011816003446880e50cee1fa4275400f8002302c1c184610b960034185815a801b00047c4400b82760cda004c60108f9001e00085b680070b24000c0030012001c00082af07da1f243e381cd00420a62000c037000200240068007054a0b0c00187b9119e0a3c00882d10866002c007400d800e0a94004801f02560034003800900060de411487c105322344168801f054a000416187b90036233c147800f883e042c175802920f10036004800711a20004467843c800f000c3dc800d000e004c514800e80271ac40598214801f00040078a630012003403c8013001e000c5248fa8800f004c003800f138e000a009c0091192004c001800f017e00040088f49002a21c400e800f001a004c0968002802b001c00780eb0005004e006800f0029001e006800f0012000c3dc8001000e08944a08ad50026087c0b483f300232344004400d801e000c3f58037001e000c44586790fd6002400088cf001a05fc531801d023e1f0ca04940b19cd003600780030fd62a8400488cf111619e40008053000e234400680190049003e00788c90011003e0048001000e003c00280b7057e070c40984c10b36087c12780cf042a1a94008952500c2233c039804f208100860e184db000e02dc00482bf0386166c127832700061ee412482f48023001c05b8009057e070c2cd824f0002089402a8362801f003c001800911a223b400888eb0376008401189bd0d62359c3c781910089008e00488d1000e00c400788cf00d20c2437c81b50d4a1b4c5e98215043e009c16b80c910264b7c740402186362fa2008c009001e000c4688001119e00840cd87bb002100860038009119e00c400780030dd623440008065025e063c04993ef1e66084c10a400f85f200dc0118009001e010c46888cf10e200040bc80ed009e2c6c72d801d0041008e0118008804b102401e400f801a003c00488cf0049003e00680010012234402188cf06ba2104007846700562c4a012c8710012000c468804302f201143e08b92804308cc5ef400f80122344021835d0465002610b80210006002401b820a801300845148009016e003c0178bac8043085c0048003001e00841058bad016e0094017c5ff0d62000c3dc80071dfa30dc12740258042000c10580250012000c3dc800705fe0b340ce8380804b00240018021041602dc0078bad04ca2f5c01a86bb160e386c20e881302da260c24840218012000c01082a7002b000c3dc8001000e0bfc41493e100da47543d48355043e01ec06b80630306033400a841508f20fca010c2f90011004e07c8cd90581003e00480030f72000400382e9024a03e41ad82cd041643641534009800603bc01b800f0006085c0048bad15de03bc5f88013003b0004a328003000e00b435883711ace077c4de801d0b0a1e3c77d40138002003c10b946517e2000c0048bad15de0ea4583821500260bdc5de91051b0211ec3c78c3080272fc4001821700122bbc4cd80ef0f720b8446980890171002600180ef006e0022007c00103410026001899b267e03bc004800f070100460228be8801f000c077933f13360024003827b0f7201dc0fe802105c2003c128816901f2024c769807b09b206cc2b285ef0b3e22c431182b30b91003e00187b9000e087c271882d0bde229c8b9800f012601040c4400f800e087c20e856509e2167a004c00704f6234c00482df06a614dc740821f09c6163c87e40098ca2000c3dc80070142002410f807b036e3c3caa4841509b212340f5822c8013194427185ef0c5e151c04940038006232410b8009000628a40088001001e004c1ad80cf00e62eb2009c003001228a420e81df1759003e46680028013000c0088001000e00dc004800f119a0d6c07c82c705d2465c03d80f305ae015c18682bb00a1003e10f8125058d00260018037119628a400088cd01da09aca328361047a01640aa89b10012003c1188003145200049cd8112801f000c514800101da08f402c836128ca05544d88009014e) (q (ReplayFast.packedGroup 4 0x1600688c9001a00040018015000a302c467847d0e1e19dc27540058002002c001800905b2001c2eb80050036116458286a5002e0a6c1dd813f1fca107400f4005801a00040058005000600442428c0b05b2172c22885dd07f6233c23e8e331096112413c86a5206d0046000800d0032004460540198002002c00480070bae006400d8459003a0eec7f2841d003e021474082d705be00865e981b4803f0034434800d000a178c16e954903ce20440c7856700d608da00ec001001a11dc14d80850a16219c2f3812880370014000800b0006001c2eb83490fd60b6400d884b1cfd006e01386d31cea0b7409f401980060004005801907f6302c16c88151c36172a00cc00d001600040048c0b000e175c46788d100ba11f42ce83e30782006c33b83f304ba3f9416f85cb083a4b9c40581d305690026005800d0002000c1c18c0b000e175c2308425052e3f92003c00d1192003400080030032302c00387d5057e02dc77e9197001201d412780f9137a0fea003c00d0002302c0038011802a233c23e86770c01001e00080031816002400883fb002a19dc781800d0006002c00082d908a2172c018884b000e11f4390819d006606d2003c00105b20054003859c802f003408a8c2c8023000400680031816234433b9493001a000400b8009119e) (ReplayFast.packedGroup 2 0x1a23240008c0b002611f4007800d0006001446880071066465c10f8027030e552420c8cbd100a1a8a003c00d0002001400188d10b3a004c60581510bc606340038253010a087c7408d0705ae0082003c00108fa0c042e540038016000c0008383000e175c00a8ffb0b39))))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok2471393 : (runProg 6 (evenMask 217) (s2471393,get4 s2471393 0) p2471393).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit123444.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H3_R1_H4_R1_H4_R1_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1_H2_R1_H4_R1.H1 := by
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
  have Z7 := (m.upC 0 0 [1, 32] (by decide))
  have Z10 := (m.upC 0 0 [2, 16] (by decide))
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
  have Z255 := (m.upC 5 0 [7, 13] (by decide))
  have Z256 := (m.upC 5 0 [7, 21] (by decide))
  have Z257 := (m.upC 5 0 [7, 37] (by decide))
  have Z258 := (m.upC 5 0 [1, 13] (by decide))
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
  have Z293 := (m.upC 6 0 [2, 22] (by decide))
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
  have Z382 := (m.upC 8 0 [10, 0, 24] (by decide))
  have Z383 := (m.upC 8 0 [10, 0, 40] (by decide))
  have Z386 := (m.upC 8 0 [12, 0, 40] (by decide))
  have Z391 := (m.lowC 8 0 [9, 10, 12, 24, 40] (by decide))
  have Z396 := (m.upC 8 1 [9, 10, 0] (by decide))
  have Z399 := (m.upC 8 1 [9, 12, 0] (by decide))
  have Z405 := (m.upC 8 1 [10, 12, 0] (by decide))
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
  have Z446 := (m.lowC 9 0 [8, 13, 1, 25, 41] (by decide))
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
  have Z477 := (m.upC 10 0 [11, 8, 26] (by decide))
  have Z478 := (m.upC 10 0 [11, 8, 42] (by decide))
  have Z480 := (m.upC 10 0 [11, 14, 26] (by decide))
  have Z481 := (m.upC 10 0 [11, 14, 42] (by decide))
  have Z484 := (m.upC 10 0 [11, 26, 42] (by decide))
  have Z486 := (m.upC 10 0 [8, 14, 26] (by decide))
  have Z487 := (m.upC 10 0 [8, 14, 42] (by decide))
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
  have Z521 := (m.lowC 10 1 [11, 8, 14, 2, 26] (by decide))
  have Z522 := (m.lowC 10 1 [11, 8, 14, 2, 42] (by decide))
  have Z524 := (m.lowC 10 1 [11, 8, 2, 26, 42] (by decide))
  have Z525 := (m.lowC 10 1 [11, 14, 2, 26, 42] (by decide))
  have Z526 := (m.lowC 10 1 [8, 14, 2, 26, 42] (by decide))
  have Z527 := (m.sepC 11 (by decide))
  have Z528 := (m.upC 11 0 [10, 9, 15] (by decide))
  have Z529 := (m.upC 11 0 [10, 9, 3] (by decide))
  have Z532 := (m.upC 11 0 [10, 15, 3] (by decide))
  have Z538 := (m.upC 11 0 [9, 15, 3] (by decide))
  have Z539 := (m.upC 11 0 [9, 15, 27] (by decide))
  have Z550 := (m.lowC 11 0 [10, 9, 15, 27, 43] (by decide))
  have Z551 := (m.lowC 11 0 [10, 9, 3, 27, 43] (by decide))
  have Z552 := (m.lowC 11 0 [10, 15, 3, 27, 43] (by decide))
  have Z553 := (m.lowC 11 0 [9, 15, 3, 27, 43] (by decide))
  have Z554 := (m.upC 11 1 [10, 9, 15] (by decide))
  have Z556 := (m.upC 11 1 [10, 9, 27] (by decide))
  have Z559 := (m.upC 11 1 [10, 15, 27] (by decide))
  have Z560 := (m.upC 11 1 [10, 15, 43] (by decide))
  have Z562 := (m.upC 11 1 [10, 3, 43] (by decide))
  have Z563 := (m.upC 11 1 [10, 27, 43] (by decide))
  have Z564 := (m.upC 11 1 [9, 15, 3] (by decide))
  have Z565 := (m.upC 11 1 [9, 15, 27] (by decide))
  have Z567 := (m.upC 11 1 [9, 3, 27] (by decide))
  have Z568 := (m.upC 11 1 [9, 3, 43] (by decide))
  have Z569 := (m.upC 11 1 [9, 27, 43] (by decide))
  have Z570 := (m.upC 11 1 [15, 3, 27] (by decide))
  have Z572 := (m.upC 11 1 [15, 27, 43] (by decide))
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
  have Z604 := (m.lowC 12 0 [13, 14, 4, 28, 44] (by decide))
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
  have Z632 := (m.lowC 12 1 [14, 8, 4, 28, 44] (by decide))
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
  have Z745 := (m.upC 15 0 [14, 11, 31] (by decide))
  have Z746 := (m.upC 15 0 [14, 11, 47] (by decide))
  have Z749 := (m.upC 15 0 [14, 31, 47] (by decide))
  have Z751 := (m.upC 15 0 [13, 11, 31] (by decide))
  have Z752 := (m.upC 15 0 [13, 11, 47] (by decide))
  have Z755 := (m.upC 15 0 [13, 31, 47] (by decide))
  have Z758 := (m.upC 15 0 [11, 31, 47] (by decide))
  have Z761 := (m.lowC 15 0 [14, 13, 11, 7, 47] (by decide))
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
  have Z808 := (m.upC 16 0 [18, 0, 48] (by decide))
  have Z809 := (m.upC 16 0 [20, 24, 0] (by decide))
  have Z811 := (m.upC 16 0 [20, 0, 48] (by decide))
  have Z821 := (m.upC 16 1 [17, 18, 0] (by decide))
  have Z824 := (m.upC 16 1 [17, 20, 0] (by decide))
  have Z830 := (m.upC 16 1 [18, 20, 0] (by decide))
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
  have Z898 := (m.sepC 18 (by decide))
  have Z899 := (m.upC 18 0 [19, 16, 22] (by decide))
  have Z900 := (m.upC 18 0 [19, 16, 26] (by decide))
  have Z903 := (m.upC 18 0 [19, 22, 26] (by decide))
  have Z909 := (m.upC 18 0 [16, 22, 26] (by decide))
  have Z921 := (m.lowC 18 0 [19, 16, 22, 2, 50] (by decide))
  have Z924 := (m.lowC 18 0 [16, 22, 26, 2, 50] (by decide))
  have Z925 := (m.upC 18 1 [19, 16, 22] (by decide))
  have Z926 := (m.upC 18 1 [19, 16, 26] (by decide))
  have Z928 := (m.upC 18 1 [19, 16, 50] (by decide))
  have Z929 := (m.upC 18 1 [19, 22, 26] (by decide))
  have Z931 := (m.upC 18 1 [19, 22, 50] (by decide))
  have Z933 := (m.upC 18 1 [19, 26, 50] (by decide))
  have Z937 := (m.upC 18 1 [16, 22, 50] (by decide))
  have Z939 := (m.upC 18 1 [16, 26, 50] (by decide))
  have Z945 := (m.lowC 18 1 [19, 16, 22, 26, 2] (by decide))
  have Z947 := (m.lowC 18 1 [19, 16, 22, 2, 50] (by decide))
  have Z948 := (m.lowC 18 1 [19, 16, 26, 2, 50] (by decide))
  have Z949 := (m.lowC 18 1 [19, 22, 26, 2, 50] (by decide))
  have Z950 := (m.lowC 18 1 [16, 22, 26, 2, 50] (by decide))
  have Z951 := (m.sepC 19 (by decide))
  have Z952 := (m.upC 19 0 [18, 17, 23] (by decide))
  have Z954 := (m.upC 19 0 [18, 17, 3] (by decide))
  have Z957 := (m.upC 19 0 [18, 23, 3] (by decide))
  have Z958 := (m.upC 19 0 [18, 23, 51] (by decide))
  have Z963 := (m.upC 19 0 [17, 23, 3] (by decide))
  have Z964 := (m.upC 19 0 [17, 23, 51] (by decide))
  have Z973 := (m.lowC 19 0 [18, 17, 23, 27, 51] (by decide))
  have Z975 := (m.lowC 19 0 [18, 17, 27, 3, 51] (by decide))
  have Z976 := (m.lowC 19 0 [18, 23, 27, 3, 51] (by decide))
  have Z977 := (m.lowC 19 0 [17, 23, 27, 3, 51] (by decide))
  have Z978 := (m.upC 19 1 [18, 17, 23] (by decide))
  have Z979 := (m.upC 19 1 [18, 17, 27] (by decide))
  have Z980 := (m.upC 19 1 [18, 17, 3] (by decide))
  have Z981 := (m.upC 19 1 [18, 17, 51] (by decide))
  have Z982 := (m.upC 19 1 [18, 23, 27] (by decide))
  have Z983 := (m.upC 19 1 [18, 23, 3] (by decide))
  have Z984 := (m.upC 19 1 [18, 23, 51] (by decide))
  have Z985 := (m.upC 19 1 [18, 27, 3] (by decide))
  have Z986 := (m.upC 19 1 [18, 27, 51] (by decide))
  have Z988 := (m.upC 19 1 [17, 23, 27] (by decide))
  have Z989 := (m.upC 19 1 [17, 23, 3] (by decide))
  have Z990 := (m.upC 19 1 [17, 23, 51] (by decide))
  have Z992 := (m.upC 19 1 [17, 27, 51] (by decide))
  have Z994 := (m.upC 19 1 [23, 27, 3] (by decide))
  have Z995 := (m.upC 19 1 [23, 27, 51] (by decide))
  have Z997 := (m.upC 19 1 [27, 3, 51] (by decide))
  have Z998 := (m.lowC 19 1 [18, 17, 23, 27, 3] (by decide))
  have Z999 := (m.lowC 19 1 [18, 17, 23, 27, 51] (by decide))
  have Z1000 := (m.lowC 19 1 [18, 17, 23, 3, 51] (by decide))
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
  have Z1041 := (m.upC 20 1 [22, 16, 28] (by decide))
  have Z1043 := (m.upC 20 1 [22, 16, 52] (by decide))
  have Z1045 := (m.upC 20 1 [22, 28, 52] (by decide))
  have Z1048 := (m.upC 20 1 [16, 28, 52] (by decide))
  have Z1051 := (m.lowC 20 1 [21, 22, 16, 28, 4] (by decide))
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
  have Z1168 := (m.upC 23 0 [22, 19, 31] (by decide))
  have Z1170 := (m.upC 23 0 [22, 19, 55] (by decide))
  have Z1172 := (m.upC 23 0 [22, 31, 55] (by decide))
  have Z1174 := (m.upC 23 0 [21, 19, 31] (by decide))
  have Z1176 := (m.upC 23 0 [21, 19, 55] (by decide))
  have Z1178 := (m.upC 23 0 [21, 31, 55] (by decide))
  have Z1181 := (m.upC 23 0 [19, 31, 55] (by decide))
  have Z1186 := (m.lowC 23 0 [22, 21, 19, 7, 55] (by decide))
  have Z1190 := (m.upC 23 1 [22, 21, 19] (by decide))
  have Z1193 := (m.upC 23 1 [22, 21, 55] (by decide))
  have Z1196 := (m.upC 23 1 [22, 19, 55] (by decide))
  have Z1202 := (m.upC 23 1 [21, 19, 55] (by decide))
  have Z1210 := (m.lowC 23 1 [22, 21, 19, 31, 7] (by decide))
  have Z1213 := (m.lowC 23 1 [22, 21, 31, 7, 55] (by decide))
  have Z1214 := (m.lowC 23 1 [22, 19, 31, 7, 55] (by decide))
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
  have Z1274 := (m.upC 25 0 [24, 29, 17] (by decide))
  have Z1275 := (m.upC 25 0 [24, 29, 9] (by decide))
  have Z1277 := (m.upC 25 0 [24, 17, 9] (by decide))
  have Z1286 := (m.upC 25 0 [29, 17, 9] (by decide))
  have Z1291 := (m.lowC 25 0 [24, 27, 29, 17, 57] (by decide))
  have Z1292 := (m.lowC 25 0 [24, 27, 29, 9, 57] (by decide))
  have Z1293 := (m.lowC 25 0 [24, 27, 17, 9, 57] (by decide))
  have Z1294 := (m.lowC 25 0 [24, 29, 17, 9, 57] (by decide))
  have Z1295 := (m.lowC 25 0 [27, 29, 17, 9, 57] (by decide))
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
  have Z1328 := (m.upC 26 0 [27, 30, 10] (by decide))
  have Z1334 := (m.upC 26 0 [24, 30, 10] (by decide))
  have Z1339 := (m.upC 26 0 [30, 18, 10] (by decide))
  have Z1344 := (m.lowC 26 0 [27, 24, 30, 18, 58] (by decide))
  have Z1345 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1346 := (m.lowC 26 0 [27, 24, 18, 10, 58] (by decide))
  have Z1347 := (m.lowC 26 0 [27, 30, 18, 10, 58] (by decide))
  have Z1348 := (m.lowC 26 0 [24, 30, 18, 10, 58] (by decide))
  have Z1354 := (m.upC 26 1 [27, 30, 10] (by decide))
  have Z1355 := (m.upC 26 1 [27, 30, 58] (by decide))
  have Z1357 := (m.upC 26 1 [27, 18, 58] (by decide))
  have Z1358 := (m.upC 26 1 [27, 10, 58] (by decide))
  have Z1366 := (m.upC 26 1 [30, 18, 58] (by decide))
  have Z1369 := (m.lowC 26 1 [27, 24, 30, 18, 10] (by decide))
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
  have Z1431 := (m.upC 28 0 [29, 30, 12] (by decide))
  have Z1434 := (m.upC 28 0 [29, 24, 12] (by decide))
  have Z1440 := (m.upC 28 0 [30, 24, 12] (by decide))
  have Z1449 := (m.lowC 28 0 [29, 30, 24, 20, 12] (by decide))
  have Z1450 := (m.lowC 28 0 [29, 30, 24, 20, 60] (by decide))
  have Z1451 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
  have Z1452 := (m.lowC 28 0 [29, 30, 20, 12, 60] (by decide))
  have Z1453 := (m.lowC 28 0 [29, 24, 20, 12, 60] (by decide))
  have Z1454 := (m.lowC 28 0 [30, 24, 20, 12, 60] (by decide))
  have Z1456 := (m.upC 28 1 [29, 30, 20] (by decide))
  have Z1457 := (m.upC 28 1 [29, 30, 12] (by decide))
  have Z1462 := (m.upC 28 1 [29, 20, 12] (by decide))
  have Z1468 := (m.upC 28 1 [30, 20, 12] (by decide))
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
  have Z1506 := (m.lowC 29 0 [28, 25, 21, 13, 61] (by decide))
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
  have Z1547 := (m.upC 30 0 [28, 26, 62] (by decide))
  have Z1549 := (m.upC 30 0 [28, 22, 62] (by decide))
  have Z1550 := (m.upC 30 0 [28, 14, 62] (by decide))
  have Z1552 := (m.upC 30 0 [26, 22, 62] (by decide))
  have Z1553 := (m.upC 30 0 [26, 14, 62] (by decide))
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
  have Z1587 := (m.sepC 31 (by decide))
  have Z1589 := (m.upC 31 0 [30, 29, 23] (by decide))
  have Z1590 := (m.upC 31 0 [30, 29, 15] (by decide))
  have Z1595 := (m.upC 31 0 [30, 23, 15] (by decide))
  have Z1598 := (m.upC 31 0 [29, 27, 23] (by decide))
  have Z1601 := (m.upC 31 0 [29, 23, 15] (by decide))
  have Z1609 := (m.lowC 31 0 [30, 29, 27, 23, 63] (by decide))
  have Z1610 := (m.lowC 31 0 [30, 29, 27, 15, 63] (by decide))
  have Z1611 := (m.lowC 31 0 [30, 29, 23, 15, 63] (by decide))
  have Z1612 := (m.lowC 31 0 [30, 27, 23, 15, 63] (by decide))
  have Z1613 := (m.lowC 31 0 [29, 27, 23, 15, 63] (by decide))
  have Z1640 := (m.sepC 32 (by decide))
  have Z1644 := (m.upC 32 0 [33, 34, 0] (by decide))
  have Z1647 := (m.upC 32 0 [33, 36, 0] (by decide))
  have Z1649 := (m.upC 32 0 [33, 40, 0] (by decide))
  have Z1650 := (m.upC 32 0 [33, 48, 0] (by decide))
  have Z1653 := (m.upC 32 0 [34, 36, 0] (by decide))
  have Z1655 := (m.upC 32 0 [34, 40, 0] (by decide))
  have Z1656 := (m.upC 32 0 [34, 48, 0] (by decide))
  have Z1659 := (m.upC 32 0 [36, 48, 0] (by decide))
  have Z1661 := (m.lowC 32 0 [33, 34, 36, 40, 48] (by decide))
  have Z1670 := (m.upC 32 1 [33, 34, 0] (by decide))
  have Z1673 := (m.upC 32 1 [33, 36, 0] (by decide))
  have Z1679 := (m.upC 32 1 [34, 36, 0] (by decide))
  have Z1687 := (m.lowC 32 1 [33, 34, 36, 40, 48] (by decide))
  have Z1693 := (m.sepC 33 (by decide))
  have Z1695 := (m.upC 33 0 [32, 35, 41] (by decide))
  have Z1696 := (m.upC 33 0 [32, 35, 49] (by decide))
  have Z1698 := (m.upC 33 0 [32, 37, 41] (by decide))
  have Z1699 := (m.upC 33 0 [32, 37, 49] (by decide))
  have Z1701 := (m.upC 33 0 [32, 41, 49] (by decide))
  have Z1704 := (m.upC 33 0 [35, 37, 41] (by decide))
  have Z1705 := (m.upC 33 0 [35, 37, 49] (by decide))
  have Z1707 := (m.upC 33 0 [35, 41, 49] (by decide))
  have Z1710 := (m.upC 33 0 [37, 41, 49] (by decide))
  have Z1715 := (m.lowC 33 0 [32, 35, 37, 41, 1] (by decide))
  have Z1716 := (m.lowC 33 0 [32, 35, 37, 49, 1] (by decide))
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
  have Z1743 := (m.lowC 33 1 [32, 35, 41, 49, 1] (by decide))
  have Z1744 := (m.lowC 33 1 [32, 37, 41, 49, 1] (by decide))
  have Z1745 := (m.lowC 33 1 [35, 37, 41, 49, 1] (by decide))
  have Z1746 := (m.sepC 34 (by decide))
  have Z1748 := (m.upC 34 0 [35, 32, 42] (by decide))
  have Z1751 := (m.upC 34 0 [35, 38, 42] (by decide))
  have Z1757 := (m.upC 34 0 [32, 38, 42] (by decide))
  have Z1769 := (m.lowC 34 0 [35, 32, 38, 50, 2] (by decide))
  have Z1771 := (m.lowC 34 0 [35, 38, 42, 50, 2] (by decide))
  have Z1772 := (m.lowC 34 0 [32, 38, 42, 50, 2] (by decide))
  have Z1773 := (m.upC 34 1 [35, 32, 38] (by decide))
  have Z1774 := (m.upC 34 1 [35, 32, 42] (by decide))
  have Z1775 := (m.upC 34 1 [35, 32, 50] (by decide))
  have Z1777 := (m.upC 34 1 [35, 38, 42] (by decide))
  have Z1778 := (m.upC 34 1 [35, 38, 50] (by decide))
  have Z1780 := (m.upC 34 1 [35, 42, 50] (by decide))
  have Z1784 := (m.upC 34 1 [32, 38, 50] (by decide))
  have Z1786 := (m.upC 34 1 [32, 42, 50] (by decide))
  have Z1789 := (m.upC 34 1 [38, 42, 50] (by decide))
  have Z1794 := (m.lowC 34 1 [35, 32, 38, 42, 2] (by decide))
  have Z1795 := (m.lowC 34 1 [35, 32, 38, 50, 2] (by decide))
  have Z1796 := (m.lowC 34 1 [35, 32, 42, 50, 2] (by decide))
  have Z1797 := (m.lowC 34 1 [35, 38, 42, 50, 2] (by decide))
  have Z1798 := (m.lowC 34 1 [32, 38, 42, 50, 2] (by decide))
  have Z1799 := (m.sepC 35 (by decide))
  have Z1800 := (m.upC 35 0 [34, 33, 39] (by decide))
  have Z1812 := (m.upC 35 0 [33, 39, 3] (by decide))
  have Z1820 := (m.lowC 35 0 [34, 33, 39, 43, 51] (by decide))
  have Z1823 := (m.lowC 35 0 [34, 33, 43, 51, 3] (by decide))
  have Z1824 := (m.lowC 35 0 [34, 39, 43, 51, 3] (by decide))
  have Z1825 := (m.lowC 35 0 [33, 39, 43, 51, 3] (by decide))
  have Z1826 := (m.upC 35 1 [34, 33, 39] (by decide))
  have Z1828 := (m.upC 35 1 [34, 33, 51] (by decide))
  have Z1829 := (m.upC 35 1 [34, 33, 3] (by decide))
  have Z1830 := (m.upC 35 1 [34, 39, 43] (by decide))
  have Z1831 := (m.upC 35 1 [34, 39, 51] (by decide))
  have Z1832 := (m.upC 35 1 [34, 39, 3] (by decide))
  have Z1833 := (m.upC 35 1 [34, 43, 51] (by decide))
  have Z1834 := (m.upC 35 1 [34, 43, 3] (by decide))
  have Z1836 := (m.upC 35 1 [33, 39, 43] (by decide))
  have Z1837 := (m.upC 35 1 [33, 39, 51] (by decide))
  have Z1839 := (m.upC 35 1 [33, 43, 51] (by decide))
  have Z1841 := (m.upC 35 1 [33, 51, 3] (by decide))
  have Z1842 := (m.upC 35 1 [39, 43, 51] (by decide))
  have Z1846 := (m.lowC 35 1 [34, 33, 39, 43, 51] (by decide))
  have Z1847 := (m.lowC 35 1 [34, 33, 39, 43, 3] (by decide))
  have Z1848 := (m.lowC 35 1 [34, 33, 39, 51, 3] (by decide))
  have Z1849 := (m.lowC 35 1 [34, 33, 43, 51, 3] (by decide))
  have Z1850 := (m.lowC 35 1 [34, 39, 43, 51, 3] (by decide))
  have Z1851 := (m.lowC 35 1 [33, 39, 43, 51, 3] (by decide))
  have Z1852 := (m.sepC 36 (by decide))
  have Z1863 := (m.upC 36 0 [38, 32, 44] (by decide))
  have Z1875 := (m.lowC 36 0 [37, 38, 32, 52, 4] (by decide))
  have Z1876 := (m.lowC 36 0 [37, 38, 44, 52, 4] (by decide))
  have Z1878 := (m.lowC 36 0 [38, 32, 44, 52, 4] (by decide))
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
  have Z1900 := (m.lowC 36 1 [37, 38, 32, 44, 4] (by decide))
  have Z1905 := (m.sepC 37 (by decide))
  have Z1909 := (m.upC 37 0 [36, 39, 5] (by decide))
  have Z1912 := (m.upC 37 0 [36, 33, 5] (by decide))
  have Z1914 := (m.upC 37 0 [36, 45, 5] (by decide))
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
  have Z2063 := (m.lowC 39 1 [37, 35, 47, 55, 7] (by decide))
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
  have Z2126 := (m.upC 41 0 [40, 33, 9] (by decide))
  have Z2135 := (m.upC 41 0 [45, 33, 9] (by decide))
  have Z2138 := (m.lowC 41 0 [40, 43, 45, 33, 57] (by decide))
  have Z2140 := (m.lowC 41 0 [40, 43, 45, 57, 9] (by decide))
  have Z2141 := (m.lowC 41 0 [40, 43, 33, 57, 9] (by decide))
  have Z2142 := (m.lowC 41 0 [40, 45, 33, 57, 9] (by decide))
  have Z2143 := (m.lowC 41 0 [43, 45, 33, 57, 9] (by decide))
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
  have Z2183 := (m.upC 42 0 [40, 46, 10] (by decide))
  have Z2185 := (m.upC 42 0 [40, 34, 10] (by decide))
  have Z2188 := (m.upC 42 0 [46, 34, 10] (by decide))
  have Z2191 := (m.lowC 42 0 [43, 40, 46, 34, 58] (by decide))
  have Z2193 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
  have Z2194 := (m.lowC 42 0 [43, 40, 34, 58, 10] (by decide))
  have Z2195 := (m.lowC 42 0 [43, 46, 34, 58, 10] (by decide))
  have Z2201 := (m.upC 42 1 [43, 46, 34] (by decide))
  have Z2202 := (m.upC 42 1 [43, 46, 58] (by decide))
  have Z2215 := (m.upC 42 1 [46, 58, 10] (by decide))
  have Z2216 := (m.upC 42 1 [34, 58, 10] (by decide))
  have Z2218 := (m.lowC 42 1 [43, 40, 46, 34, 10] (by decide))
  have Z2250 := (m.upC 43 1 [42, 41, 47] (by decide))
  have Z2251 := (m.upC 43 1 [42, 41, 35] (by decide))
  have Z2252 := (m.upC 43 1 [42, 41, 59] (by decide))
  have Z2253 := (m.upC 43 1 [42, 41, 11] (by decide))
  have Z2254 := (m.upC 43 1 [42, 47, 35] (by decide))
  have Z2255 := (m.upC 43 1 [42, 47, 59] (by decide))
  have Z2256 := (m.upC 43 1 [42, 47, 11] (by decide))
  have Z2258 := (m.upC 43 1 [42, 35, 11] (by decide))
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
  have Z2276 := (m.sepC 44 (by decide))
  have Z2278 := (m.upC 44 0 [45, 46, 36] (by decide))
  have Z2280 := (m.upC 44 0 [45, 46, 12] (by decide))
  have Z2283 := (m.upC 44 0 [45, 40, 12] (by decide))
  have Z2285 := (m.upC 44 0 [45, 36, 12] (by decide))
  have Z2286 := (m.upC 44 0 [45, 60, 12] (by decide))
  have Z2289 := (m.upC 44 0 [46, 40, 12] (by decide))
  have Z2297 := (m.lowC 44 0 [45, 46, 40, 36, 60] (by decide))
  have Z2298 := (m.lowC 44 0 [45, 46, 40, 36, 12] (by decide))
  have Z2299 := (m.lowC 44 0 [45, 46, 40, 60, 12] (by decide))
  have Z2301 := (m.lowC 44 0 [45, 40, 36, 60, 12] (by decide))
  have Z2302 := (m.lowC 44 0 [46, 40, 36, 60, 12] (by decide))
  have Z2304 := (m.upC 44 1 [45, 46, 36] (by decide))
  have Z2306 := (m.upC 44 1 [45, 46, 12] (by decide))
  have Z2311 := (m.upC 44 1 [45, 36, 12] (by decide))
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
  have Z2352 := (m.lowC 45 0 [44, 47, 41, 61, 13] (by decide))
  have Z2353 := (m.lowC 45 0 [44, 47, 37, 61, 13] (by decide))
  have Z2354 := (m.lowC 45 0 [44, 41, 37, 61, 13] (by decide))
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
  have Z2377 := (m.lowC 45 1 [44, 47, 41, 37, 13] (by decide))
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
  have Z2406 := (m.lowC 46 0 [47, 44, 38, 62, 14] (by decide))
  have Z2408 := (m.lowC 46 0 [44, 42, 38, 62, 14] (by decide))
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
  have Z2437 := (m.upC 47 0 [46, 45, 39] (by decide))
  have Z2439 := (m.upC 47 0 [46, 45, 15] (by decide))
  have Z2444 := (m.upC 47 0 [46, 39, 15] (by decide))
  have Z2450 := (m.upC 47 0 [45, 39, 15] (by decide))
  have Z2456 := (m.lowC 47 0 [46, 45, 43, 39, 63] (by decide))
  have Z2458 := (m.lowC 47 0 [46, 45, 43, 63, 15] (by decide))
  have Z2460 := (m.lowC 47 0 [46, 43, 39, 63, 15] (by decide))
  have Z2461 := (m.lowC 47 0 [45, 43, 39, 63, 15] (by decide))
  have Z2464 := (m.upC 47 1 [46, 45, 63] (by decide))
  have Z2466 := (m.upC 47 1 [46, 43, 39] (by decide))
  have Z2467 := (m.upC 47 1 [46, 43, 63] (by decide))
  have Z2468 := (m.upC 47 1 [46, 43, 15] (by decide))
  have Z2469 := (m.upC 47 1 [46, 39, 63] (by decide))
  have Z2471 := (m.upC 47 1 [46, 63, 15] (by decide))
  have Z2472 := (m.upC 47 1 [45, 43, 39] (by decide))
  have Z2473 := (m.upC 47 1 [45, 43, 63] (by decide))
  have Z2474 := (m.upC 47 1 [45, 43, 15] (by decide))
  have Z2475 := (m.upC 47 1 [45, 39, 63] (by decide))
  have Z2476 := (m.upC 47 1 [45, 39, 15] (by decide))
  have Z2477 := (m.upC 47 1 [45, 63, 15] (by decide))
  have Z2478 := (m.upC 47 1 [43, 39, 63] (by decide))
  have Z2480 := (m.upC 47 1 [43, 63, 15] (by decide))
  have Z2481 := (m.upC 47 1 [39, 63, 15] (by decide))
  have Z2482 := (m.lowC 47 1 [46, 45, 43, 39, 63] (by decide))
  have Z2483 := (m.lowC 47 1 [46, 45, 43, 39, 15] (by decide))
  have Z2484 := (m.lowC 47 1 [46, 45, 43, 63, 15] (by decide))
  have Z2485 := (m.lowC 47 1 [46, 45, 39, 63, 15] (by decide))
  have Z2486 := (m.lowC 47 1 [46, 43, 39, 63, 15] (by decide))
  have Z2487 := (m.lowC 47 1 [45, 43, 39, 63, 15] (by decide))
  have Z2496 := (m.upC 48 0 [49, 56, 32] (by decide))
  have Z2497 := (m.upC 48 0 [49, 56, 16] (by decide))
  have Z2511 := (m.lowC 48 0 [49, 50, 52, 32, 16] (by decide))
  have Z2541 := (m.sepC 49 (by decide))
  have Z2547 := (m.upC 49 0 [48, 53, 33] (by decide))
  have Z2548 := (m.upC 49 0 [48, 53, 17] (by decide))
  have Z2551 := (m.upC 49 0 [48, 33, 17] (by decide))
  have Z2553 := (m.upC 49 0 [51, 53, 33] (by decide))
  have Z2554 := (m.upC 49 0 [51, 53, 17] (by decide))
  have Z2560 := (m.upC 49 0 [53, 33, 17] (by decide))
  have Z2562 := (m.lowC 49 0 [48, 51, 53, 57, 33] (by decide))
  have Z2563 := (m.lowC 49 0 [48, 51, 53, 57, 17] (by decide))
  have Z2565 := (m.lowC 49 0 [48, 51, 57, 33, 17] (by decide))
  have Z2566 := (m.lowC 49 0 [48, 53, 57, 33, 17] (by decide))
  have Z2567 := (m.lowC 49 0 [51, 53, 57, 33, 17] (by decide))
  have Z2579 := (m.upC 49 1 [51, 53, 33] (by decide))
  have Z2580 := (m.upC 49 1 [51, 53, 17] (by decide))
  have Z2583 := (m.upC 49 1 [51, 33, 17] (by decide))
  have Z2586 := (m.upC 49 1 [53, 33, 17] (by decide))
  have Z2588 := (m.lowC 49 1 [48, 51, 53, 57, 33] (by decide))
  have Z2589 := (m.lowC 49 1 [48, 51, 53, 57, 17] (by decide))
  have Z2591 := (m.lowC 49 1 [48, 51, 57, 33, 17] (by decide))
  have Z2592 := (m.lowC 49 1 [48, 53, 57, 33, 17] (by decide))
  have Z2593 := (m.lowC 49 1 [51, 53, 57, 33, 17] (by decide))
  have Z2625 := (m.upC 50 1 [51, 54, 58] (by decide))
  have Z2628 := (m.upC 50 1 [51, 58, 34] (by decide))
  have Z2637 := (m.upC 50 1 [54, 58, 34] (by decide))
  have Z2643 := (m.lowC 50 1 [51, 48, 54, 34, 18] (by decide))
  have Z2647 := (m.sepC 51 (by decide))
  have Z2658 := (m.upC 51 0 [49, 55, 59] (by decide))
  have Z2659 := (m.upC 51 0 [49, 55, 35] (by decide))
  have Z2660 := (m.upC 51 0 [49, 55, 19] (by decide))
  have Z2661 := (m.upC 51 0 [49, 59, 35] (by decide))
  have Z2662 := (m.upC 51 0 [49, 59, 19] (by decide))
  have Z2663 := (m.upC 51 0 [49, 35, 19] (by decide))
  have Z2664 := (m.upC 51 0 [55, 59, 35] (by decide))
  have Z2665 := (m.upC 51 0 [55, 59, 19] (by decide))
  have Z2666 := (m.upC 51 0 [55, 35, 19] (by decide))
  have Z2667 := (m.upC 51 0 [59, 35, 19] (by decide))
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
  have Z2694 := (m.lowC 51 1 [50, 49, 55, 59, 35] (by decide))
  have Z2695 := (m.lowC 51 1 [50, 49, 55, 59, 19] (by decide))
  have Z2697 := (m.lowC 51 1 [50, 49, 59, 35, 19] (by decide))
  have Z2698 := (m.lowC 51 1 [50, 55, 59, 35, 19] (by decide))
  have Z2699 := (m.lowC 51 1 [49, 55, 59, 35, 19] (by decide))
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
  have Z2765 := (m.upC 53 0 [55, 49, 37] (by decide))
  have Z2766 := (m.upC 53 0 [55, 49, 21] (by decide))
  have Z2767 := (m.upC 53 0 [55, 61, 37] (by decide))
  have Z2768 := (m.upC 53 0 [55, 61, 21] (by decide))
  have Z2770 := (m.upC 53 0 [49, 61, 37] (by decide))
  have Z2771 := (m.upC 53 0 [49, 61, 21] (by decide))
  have Z2776 := (m.lowC 53 0 [52, 55, 49, 37, 21] (by decide))
  have Z2777 := (m.lowC 53 0 [52, 55, 61, 37, 21] (by decide))
  have Z2778 := (m.lowC 53 0 [52, 49, 61, 37, 21] (by decide))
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
  have Z2814 := (m.upC 54 0 [55, 62, 38] (by decide))
  have Z2815 := (m.upC 54 0 [55, 62, 22] (by decide))
  have Z2829 := (m.lowC 54 0 [55, 52, 50, 38, 22] (by decide))
  have Z2832 := (m.lowC 54 0 [52, 50, 62, 38, 22] (by decide))
  have Z2833 := (m.upC 54 1 [55, 52, 50] (by decide))
  have Z2834 := (m.upC 54 1 [55, 52, 62] (by decide))
  have Z2835 := (m.upC 54 1 [55, 52, 38] (by decide))
  have Z2836 := (m.upC 54 1 [55, 52, 22] (by decide))
  have Z2837 := (m.upC 54 1 [55, 50, 62] (by decide))
  have Z2838 := (m.upC 54 1 [55, 50, 38] (by decide))
  have Z2839 := (m.upC 54 1 [55, 50, 22] (by decide))
  have Z2841 := (m.upC 54 1 [55, 62, 22] (by decide))
  have Z2843 := (m.upC 54 1 [52, 50, 62] (by decide))
  have Z2844 := (m.upC 54 1 [52, 50, 38] (by decide))
  have Z2845 := (m.upC 54 1 [52, 50, 22] (by decide))
  have Z2846 := (m.upC 54 1 [52, 62, 38] (by decide))
  have Z2847 := (m.upC 54 1 [52, 62, 22] (by decide))
  have Z2857 := (m.lowC 54 1 [55, 50, 62, 38, 22] (by decide))
  have Z2859 := (m.sepC 55 (by decide))
  have Z2860 := (m.upC 55 0 [54, 53, 51] (by decide))
  have Z2862 := (m.upC 55 0 [54, 53, 39] (by decide))
  have Z2863 := (m.upC 55 0 [54, 53, 23] (by decide))
  have Z2866 := (m.upC 55 0 [54, 51, 23] (by decide))
  have Z2869 := (m.upC 55 0 [54, 39, 23] (by decide))
  have Z2875 := (m.upC 55 0 [53, 39, 23] (by decide))
  have Z2880 := (m.lowC 55 0 [54, 53, 51, 63, 39] (by decide))
  have Z2881 := (m.lowC 55 0 [54, 53, 51, 63, 23] (by decide))
  have Z2883 := (m.lowC 55 0 [54, 53, 63, 39, 23] (by decide))
  have Z2884 := (m.lowC 55 0 [54, 51, 63, 39, 23] (by decide))
  have Z2885 := (m.lowC 55 0 [53, 51, 63, 39, 23] (by decide))
  have Z2887 := (m.upC 55 1 [54, 53, 63] (by decide))
  have Z2888 := (m.upC 55 1 [54, 53, 39] (by decide))
  have Z2889 := (m.upC 55 1 [54, 53, 23] (by decide))
  have Z2890 := (m.upC 55 1 [54, 51, 63] (by decide))
  have Z2891 := (m.upC 55 1 [54, 51, 39] (by decide))
  have Z2892 := (m.upC 55 1 [54, 51, 23] (by decide))
  have Z2896 := (m.upC 55 1 [53, 51, 63] (by decide))
  have Z2897 := (m.upC 55 1 [53, 51, 39] (by decide))
  have Z2898 := (m.upC 55 1 [53, 51, 23] (by decide))
  have Z2899 := (m.upC 55 1 [53, 63, 39] (by decide))
  have Z2900 := (m.upC 55 1 [53, 63, 23] (by decide))
  have Z2901 := (m.upC 55 1 [53, 39, 23] (by decide))
  have Z2902 := (m.upC 55 1 [51, 63, 39] (by decide))
  have Z2903 := (m.upC 55 1 [51, 63, 23] (by decide))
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
  have Z2935 := (m.upC 56 1 [58, 60] (by decide))
  have Z2936 := (m.upC 56 1 [58, 48] (by decide))
  have Z2937 := (m.upC 56 1 [58, 40] (by decide))
  have Z2938 := (m.upC 56 1 [58, 24] (by decide))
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
  have Z3083 := (m.upC 59 1 [58, 63, 51] (by decide))
  have Z3084 := (m.upC 59 1 [58, 63, 43] (by decide))
  have Z3085 := (m.upC 59 1 [58, 63, 27] (by decide))
  have Z3086 := (m.upC 59 1 [58, 51, 43] (by decide))
  have Z3087 := (m.upC 59 1 [58, 51, 27] (by decide))
  have Z3088 := (m.upC 59 1 [58, 43, 27] (by decide))
  have Z3095 := (m.upC 59 1 [63, 51, 43] (by decide))
  have Z3096 := (m.upC 59 1 [63, 51, 27] (by decide))
  have Z3097 := (m.upC 59 1 [63, 43, 27] (by decide))
  have Z3104 := (m.lowC 59 1 [57, 63, 51, 43, 27] (by decide))
  have Z3106 := (m.upC 60 0 [61, 62, 56] (by decide))
  have Z3111 := (m.upC 60 0 [61, 56, 44] (by decide))
  have Z3112 := (m.upC 60 0 [61, 56, 28] (by decide))
  have Z3117 := (m.upC 60 0 [62, 56, 44] (by decide))
  have Z3118 := (m.upC 60 0 [62, 56, 28] (by decide))
  have Z3124 := (m.upC 60 0 [56, 44, 28] (by decide))
  have Z3158 := (m.sepC 61 (by decide))
  have Z3166 := (m.upC 61 0 [60, 53, 45] (by decide))
  have Z3167 := (m.upC 61 0 [60, 53, 29] (by decide))
  have Z3168 := (m.upC 61 0 [60, 45, 29] (by decide))
  have Z3178 := (m.upC 61 0 [53, 45, 29] (by decide))
  have Z3179 := (m.lowC 61 0 [60, 63, 57, 53, 45] (by decide))
  have Z3180 := (m.lowC 61 0 [60, 63, 57, 53, 29] (by decide))
  have Z3181 := (m.lowC 61 0 [60, 63, 57, 45, 29] (by decide))
  have Z3184 := (m.lowC 61 0 [63, 57, 53, 45, 29] (by decide))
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
  have Z3225 := (m.upC 62 0 [60, 54, 46] (by decide))
  have Z3226 := (m.upC 62 0 [60, 54, 30] (by decide))
  have Z3227 := (m.upC 62 0 [60, 46, 30] (by decide))
  have Z3231 := (m.upC 62 0 [54, 46, 30] (by decide))
  have Z3232 := (m.lowC 62 0 [63, 60, 58, 54, 46] (by decide))
  have Z3233 := (m.lowC 62 0 [63, 60, 58, 54, 30] (by decide))
  have Z3234 := (m.lowC 62 0 [63, 60, 58, 46, 30] (by decide))
  have Z3235 := (m.lowC 62 0 [63, 60, 54, 46, 30] (by decide))
  have Z3236 := (m.lowC 62 0 [63, 58, 54, 46, 30] (by decide))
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
  have Z3261 := (m.lowC 62 1 [63, 60, 54, 46, 30] (by decide))
  have Z3291 := (m.upC 63 1 [62, 61, 59] (by decide))
  have Z3292 := (m.upC 63 1 [62, 61, 55] (by decide))
  have Z3293 := (m.upC 63 1 [62, 61, 47] (by decide))
  have Z3296 := (m.upC 63 1 [62, 59, 47] (by decide))
  have Z3298 := (m.upC 63 1 [62, 55, 47] (by decide))
  have Z3301 := (m.upC 63 1 [61, 59, 55] (by decide))
  have Z3302 := (m.upC 63 1 [61, 59, 47] (by decide))
  have Z3304 := (m.upC 63 1 [61, 55, 47] (by decide))
  have Z3307 := (m.upC 63 1 [59, 55, 47] (by decide))
  have Z3311 := (m.lowC 63 1 [62, 61, 59, 55, 47] (by decide))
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
  have Z3323 := (m.bitC 0 3 (by decide))
  have Z3324 := (m.conC 3 (by decide))
  have Z3325 := (m.bitC 0 4 (by decide))
  have Z3327 := (m.bitC 0 5 (by decide))
  have Z3328 := (m.conC 5 (by decide))
  have Z3335 := (m.conC 9 (by decide))
  have Z3337 := (m.conC 10 (by decide))
  have Z3351 := (m.bitC 3 0 (by decide))
  have Z3352 := (m.bitC 3 1 (by decide))
  have Z3353 := (m.bitC 3 2 (by decide))
  have Z3355 := (m.bitC 3 3 (by decide))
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
  have Z3401 := (m.bitC 8 0 (by decide))
  have Z3412 := (m.bitC 9 0 (by decide))
  have Z3413 := (m.bitC 9 1 (by decide))
  have Z3415 := (m.bitC 9 2 (by decide))
  have Z3417 := (m.bitC 9 3 (by decide))
  have Z3420 := (m.bitC 9 5 (by decide))
  have Z3422 := (m.bitC 10 0 (by decide))
  have Z3424 := (m.bitC 10 1 (by decide))
  have Z3425 := (m.bitC 10 2 (by decide))
  have Z3427 := (m.bitC 10 3 (by decide))
  have Z3437 := (m.bitC 11 4 (by decide))
  have Z3441 := (m.bitC 12 0 (by decide))
  have Z3443 := (m.bitC 12 1 (by decide))
  have Z3445 := (m.bitC 12 2 (by decide))
  have Z3446 := (m.bitC 12 3 (by decide))
  have Z3449 := (m.bitC 12 5 (by decide))
  have Z3469 := (m.bitC 15 0 (by decide))
  have Z3470 := (m.bitC 15 1 (by decide))
  have Z3471 := (m.bitC 15 2 (by decide))
  have Z3472 := (m.bitC 15 3 (by decide))
  have Z3473 := (m.bitC 15 4 (by decide))
  have Z3488 := (m.bitC 17 0 (by decide))
  have Z3489 := (m.bitC 17 1 (by decide))
  have Z3491 := (m.bitC 17 2 (by decide))
  have Z3495 := (m.bitC 17 4 (by decide))
  have Z3496 := (m.bitC 17 5 (by decide))
  have Z3498 := (m.bitC 18 0 (by decide))
  have Z3500 := (m.bitC 18 1 (by decide))
  have Z3501 := (m.bitC 18 2 (by decide))
  have Z3505 := (m.bitC 18 4 (by decide))
  have Z3506 := (m.bitC 18 5 (by decide))
  have Z3512 := (m.bitC 19 3 (by decide))
  have Z3517 := (m.bitC 20 0 (by decide))
  have Z3519 := (m.bitC 20 1 (by decide))
  have Z3521 := (m.bitC 20 2 (by decide))
  have Z3522 := (m.bitC 20 3 (by decide))
  have Z3524 := (m.bitC 20 4 (by decide))
  have Z3545 := (m.bitC 23 0 (by decide))
  have Z3546 := (m.bitC 23 1 (by decide))
  have Z3547 := (m.bitC 23 2 (by decide))
  have Z3548 := (m.bitC 23 3 (by decide))
  have Z3550 := (m.bitC 23 4 (by decide))
  have Z3564 := (m.bitC 25 1 (by decide))
  have Z3572 := (m.bitC 26 0 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3602 := (m.bitC 29 3 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3616 := (m.bitC 31 2 (by decide))
  have Z3621 := (m.bitC 32 0 (by decide))
  have Z3632 := (m.bitC 33 0 (by decide))
  have Z3633 := (m.bitC 33 1 (by decide))
  have Z3635 := (m.bitC 33 2 (by decide))
  have Z3641 := (m.bitC 33 5 (by decide))
  have Z3642 := (m.bitC 34 0 (by decide))
  have Z3644 := (m.bitC 34 1 (by decide))
  have Z3645 := (m.bitC 34 2 (by decide))
  have Z3651 := (m.bitC 34 5 (by decide))
  have Z3656 := (m.bitC 35 3 (by decide))
  have Z3661 := (m.bitC 36 0 (by decide))
  have Z3663 := (m.bitC 36 1 (by decide))
  have Z3665 := (m.bitC 36 2 (by decide))
  have Z3670 := (m.bitC 36 5 (by decide))
  have Z3672 := (m.bitC 37 1 (by decide))
  have Z3680 := (m.bitC 38 0 (by decide))
  have Z3689 := (m.bitC 39 0 (by decide))
  have Z3690 := (m.bitC 39 1 (by decide))
  have Z3691 := (m.bitC 39 2 (by decide))
  have Z3692 := (m.bitC 39 3 (by decide))
  have Z3696 := (m.bitC 39 5 (by decide))
  have Z3708 := (m.bitC 41 1 (by decide))
  have Z3716 := (m.bitC 42 0 (by decide))
  have Z3733 := (m.bitC 44 0 (by decide))
  have Z3742 := (m.bitC 45 0 (by decide))
  have Z3743 := (m.bitC 45 1 (by decide))
  have Z3745 := (m.bitC 45 2 (by decide))
  have Z3746 := (m.bitC 45 3 (by decide))
  have Z3749 := (m.bitC 45 5 (by decide))
  have Z3750 := (m.bitC 46 0 (by decide))
  have Z3752 := (m.bitC 46 1 (by decide))
  have Z3754 := (m.bitC 46 3 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3757 := (m.bitC 46 5 (by decide))
  have Z3760 := (m.bitC 47 2 (by decide))
  have Z3767 := (m.bitC 48 1 (by decide))
  have Z3769 := (m.bitC 48 2 (by decide))
  have Z3773 := (m.bitC 48 4 (by decide))
  have Z3776 := (m.bitC 49 1 (by decide))
  have Z3810 := (m.bitC 53 0 (by decide))
  have Z3816 := (m.bitC 53 4 (by decide))
  have Z3817 := (m.bitC 53 5 (by decide))
  have Z3818 := (m.bitC 54 0 (by decide))
  have Z3820 := (m.bitC 54 1 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3824 := (m.bitC 54 4 (by decide))
  have Z3825 := (m.bitC 54 5 (by decide))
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
  have Z3951 := (m.pairC 2 0 28 0 (by decide))
  have Z3952 := (m.pairC 2 1 28 0 (by decide))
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
  have Z4018 := (m.pairC 11 0 28 0 (by decide))
  have Z4020 := (m.pairC 11 0 35 0 (by decide))
  have Z4021 := (m.pairC 11 0 41 0 (by decide))
  have Z4022 := (m.pairC 11 0 42 0 (by decide))
  have Z4023 := (m.pairC 11 0 44 0 (by decide))
  have Z4024 := (m.pairC 11 0 47 0 (by decide))
  have Z4025 := (m.pairC 11 0 49 0 (by decide))
  have Z4026 := (m.pairC 11 0 50 0 (by decide))
  have Z4028 := (m.pairC 11 0 55 0 (by decide))
  have Z4029 := (m.pairC 11 0 59 0 (by decide))
  have Z4030 := (m.pairC 11 0 61 0 (by decide))
  have Z4031 := (m.pairC 11 0 62 0 (by decide))
  have Z4032 := (m.pairC 19 0 25 0 (by decide))
  have Z4033 := (m.pairC 19 0 26 0 (by decide))
  have Z4034 := (m.pairC 19 0 28 0 (by decide))
  have Z4036 := (m.pairC 19 0 35 0 (by decide))
  have Z4037 := (m.pairC 19 0 41 0 (by decide))
  have Z4038 := (m.pairC 19 0 42 0 (by decide))
  have Z4039 := (m.pairC 19 0 44 0 (by decide))
  have Z4040 := (m.pairC 19 0 47 0 (by decide))
  have Z4041 := (m.pairC 19 0 49 0 (by decide))
  have Z4042 := (m.pairC 19 0 50 0 (by decide))
  have Z4044 := (m.pairC 19 0 55 0 (by decide))
  have Z4045 := (m.pairC 19 0 59 0 (by decide))
  have Z4046 := (m.pairC 19 0 61 0 (by decide))
  have Z4047 := (m.pairC 19 0 62 0 (by decide))
  have Z4048 := (m.pairC 25 0 26 0 (by decide))
  have Z4049 := (m.pairC 25 0 28 0 (by decide))
  have Z4051 := (m.pairC 25 0 35 0 (by decide))
  have Z4052 := (m.pairC 25 0 41 0 (by decide))
  have Z4053 := (m.pairC 25 0 42 0 (by decide))
  have Z4054 := (m.pairC 25 0 44 0 (by decide))
  have Z4055 := (m.pairC 25 0 47 0 (by decide))
  have Z4056 := (m.pairC 25 0 49 0 (by decide))
  have Z4057 := (m.pairC 25 0 50 0 (by decide))
  have Z4059 := (m.pairC 25 0 55 0 (by decide))
  have Z4060 := (m.pairC 25 0 59 0 (by decide))
  have Z4061 := (m.pairC 25 0 61 0 (by decide))
  have Z4062 := (m.pairC 25 0 62 0 (by decide))
  have Z4063 := (m.pairC 26 0 28 0 (by decide))
  have Z4065 := (m.pairC 26 0 35 0 (by decide))
  have Z4066 := (m.pairC 26 0 41 0 (by decide))
  have Z4067 := (m.pairC 26 0 42 0 (by decide))
  have Z4068 := (m.pairC 26 0 44 0 (by decide))
  have Z4069 := (m.pairC 26 0 47 0 (by decide))
  have Z4070 := (m.pairC 26 0 49 0 (by decide))
  have Z4071 := (m.pairC 26 0 50 0 (by decide))
  have Z4073 := (m.pairC 26 0 55 0 (by decide))
  have Z4074 := (m.pairC 26 0 59 0 (by decide))
  have Z4075 := (m.pairC 26 0 61 0 (by decide))
  have Z4076 := (m.pairC 26 0 62 0 (by decide))
  have Z4078 := (m.pairC 28 0 35 0 (by decide))
  have Z4079 := (m.pairC 28 0 41 0 (by decide))
  have Z4080 := (m.pairC 28 0 42 0 (by decide))
  have Z4081 := (m.pairC 28 0 44 0 (by decide))
  have Z4082 := (m.pairC 28 0 47 0 (by decide))
  have Z4083 := (m.pairC 28 0 49 0 (by decide))
  have Z4084 := (m.pairC 28 0 50 0 (by decide))
  have Z4086 := (m.pairC 28 0 55 0 (by decide))
  have Z4087 := (m.pairC 28 0 59 0 (by decide))
  have Z4088 := (m.pairC 28 0 61 0 (by decide))
  have Z4089 := (m.pairC 28 0 62 0 (by decide))
  have Z4102 := (m.pairC 35 0 41 0 (by decide))
  have Z4103 := (m.pairC 35 0 42 0 (by decide))
  have Z4104 := (m.pairC 35 0 44 0 (by decide))
  have Z4105 := (m.pairC 35 0 47 0 (by decide))
  have Z4106 := (m.pairC 35 0 49 0 (by decide))
  have Z4107 := (m.pairC 35 0 50 0 (by decide))
  have Z4109 := (m.pairC 35 0 55 0 (by decide))
  have Z4110 := (m.pairC 35 0 59 0 (by decide))
  have Z4111 := (m.pairC 35 0 61 0 (by decide))
  have Z4112 := (m.pairC 35 0 62 0 (by decide))
  have Z4113 := (m.pairC 41 0 42 0 (by decide))
  have Z4114 := (m.pairC 41 0 44 0 (by decide))
  have Z4115 := (m.pairC 41 0 47 0 (by decide))
  have Z4116 := (m.pairC 41 0 49 0 (by decide))
  have Z4117 := (m.pairC 41 0 50 0 (by decide))
  have Z4119 := (m.pairC 41 0 55 0 (by decide))
  have Z4120 := (m.pairC 41 0 59 0 (by decide))
  have Z4121 := (m.pairC 41 0 61 0 (by decide))
  have Z4122 := (m.pairC 41 0 62 0 (by decide))
  have Z4123 := (m.pairC 42 0 44 0 (by decide))
  have Z4124 := (m.pairC 42 0 47 0 (by decide))
  have Z4125 := (m.pairC 42 0 49 0 (by decide))
  have Z4126 := (m.pairC 42 0 50 0 (by decide))
  have Z4128 := (m.pairC 42 0 55 0 (by decide))
  have Z4129 := (m.pairC 42 0 59 0 (by decide))
  have Z4130 := (m.pairC 42 0 61 0 (by decide))
  have Z4131 := (m.pairC 42 0 62 0 (by decide))
  have Z4132 := (m.pairC 44 0 47 0 (by decide))
  have Z4133 := (m.pairC 44 0 49 0 (by decide))
  have Z4134 := (m.pairC 44 0 50 0 (by decide))
  have Z4136 := (m.pairC 44 0 55 0 (by decide))
  have Z4137 := (m.pairC 44 0 59 0 (by decide))
  have Z4138 := (m.pairC 44 0 61 0 (by decide))
  have Z4139 := (m.pairC 44 0 62 0 (by decide))
  have Z4140 := (m.pairC 47 0 49 0 (by decide))
  have Z4141 := (m.pairC 47 0 50 0 (by decide))
  have Z4143 := (m.pairC 47 0 55 0 (by decide))
  have Z4144 := (m.pairC 47 0 59 0 (by decide))
  have Z4145 := (m.pairC 47 0 61 0 (by decide))
  have Z4146 := (m.pairC 47 0 62 0 (by decide))
  have Z4147 := (m.pairC 49 0 50 0 (by decide))
  have Z4149 := (m.pairC 49 0 55 0 (by decide))
  have Z4150 := (m.pairC 49 0 59 0 (by decide))
  have Z4151 := (m.pairC 49 0 61 0 (by decide))
  have Z4152 := (m.pairC 49 0 62 0 (by decide))
  have Z4154 := (m.pairC 50 0 55 0 (by decide))
  have Z4155 := (m.pairC 50 0 59 0 (by decide))
  have Z4156 := (m.pairC 50 0 61 0 (by decide))
  have Z4157 := (m.pairC 50 0 62 0 (by decide))
  have Z4162 := (m.pairC 55 0 59 0 (by decide))
  have Z4163 := (m.pairC 55 0 61 0 (by decide))
  have Z4164 := (m.pairC 55 0 62 0 (by decide))
  have Z4165 := (m.pairC 59 0 61 0 (by decide))
  have Z4166 := (m.pairC 59 0 62 0 (by decide))
  have Z4167 := (m.pairC 61 0 62 0 (by decide))
  intro h32 h44 h51 h58 h59 h64 h117 h122 h123 h188
  have u32 := posOk (f:=f) (i:=32) ((cell (p:=z) (x:=31) (s:=0) (by decide) (by decide)).mpr h32)
  have u44 := negOk (f:=f) (i:=44) (fun eq => h44 ((cell (p:=z) (x:=43) (s:=0) (by decide) (by decide)).mp eq))
  have u51 := negOk (f:=f) (i:=51) (fun eq => h51 ((cell (p:=z) (x:=50) (s:=0) (by decide) (by decide)).mp eq))
  have u58 := negOk (f:=f) (i:=58) (fun eq => h58 ((cell (p:=z) (x:=57) (s:=0) (by decide) (by decide)).mp eq))
  have u59 := negOk (f:=f) (i:=59) (fun eq => h59 ((cell (p:=z) (x:=58) (s:=0) (by decide) (by decide)).mp eq))
  have u64 := negOk (f:=f) (i:=64) (fun eq => h64 ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mp eq))
  have u117 := posOk (f:=f) (i:=117) ((cell (p:=z) (x:=52) (s:=1) (by decide) (by decide)).mpr h117)
  have u122 := negOk (f:=f) (i:=122) (fun eq => h122 ((cell (p:=z) (x:=57) (s:=1) (by decide) (by decide)).mp eq))
  have u123 := posOk (f:=f) (i:=123) ((cell (p:=z) (x:=58) (s:=1) (by decide) (by decide)).mpr h123)
  have u188 := posOk (f:=f) (i:=188) ((endpointIff z 59 (by decide)).mpr h188)
  have u1 := Z1
  have u65 := Z2
  have u6 := Z247
  have u70 := Z248
  have u7 := Z281
  have u71 := Z282
  have u96 := (R u32 Z1587 32)
  have u53 := (R u117 Z2700 117)
  have u57 := Z2912
  have u121 := Z2913
  have u125 := (R u123 (R u121 Z2935 121) 123)
  have u113 := (R u123 (R u121 Z2936 121) 123)
  have u105 := (R u123 (R u121 Z2937 121) 123)
  have u89 := (R u123 (R u121 Z2938 121) 123)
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
  have u211 := (R u212 Z3335 212)
  have u213 := (R u214 Z3337 214)
  have u137 := (R Z3401 u205 205)
  have u140 := (R Z3437 u213 213)
  have u148 := (R Z3512 u211 211)
  have u154 := (R Z3564 u207 207)
  have u155 := (R Z3572 u205 205)
  have u157 := (R Z3589 u205 205)
  have u160 := (R Z3616 u210 210)
  have u161 := (R Z3621 u205 205)
  have u164 := (R Z3656 u211 211)
  have u166 := (R Z3672 u207 207)
  have u167 := (R Z3680 u205 205)
  have u170 := (R Z3708 u207 207)
  have u171 := (R Z3716 u205 205)
  have u173 := (R Z3733 u205 205)
  have u176 := (R Z3760 u210 210)
  have u178 := (R Z3776 u207 207)
  have u184 := (R Z3828 u210 210)
  have u185 := (R Z3833 u205 205)
  have good : Claims4 f s2471393 := ⟨⟨⟨⟨⟨⟨(R u1 Z6 1),(R u117 Z2729 117),(R u1 Z6 1),(R u1 Z6 1)⟩,⟨(R u32 Z758 32),Z3670,(R u32 Z758 32),(R u32 Z758 32)⟩,(R Z1450 u157 157),(R u57 Z2072 57)⟩,⟨⟨(R u7 Z287 7),(R (R Z2881 u64 64) u184 184),(R u7 Z287 7),(R u7 Z287 7)⟩,⟨Z947,Z3935,Z947,Z947⟩,Z1578,Z2283⟩,⟨⟨Z474,Z3178,Z474,Z474⟩,⟨(R u70 Z1095 70),Z4008,(R u70 Z1095 70),(R u70 Z1095 70)⟩,(R Z1772 u51 51),Z2386⟩,⟨⟨Z610,Z3372,Z610,Z610⟩,⟨Z1306,Z4081,Z1306,Z1306⟩,(R u6 Z1921 6),(R u57 Z2496 57)⟩⟩,⟨⟨⟨(R (R u65 Z34 65) u69 69),Z2771,(R (R u65 Z34 65) u69 69),(R (R u65 Z34 65) u69 69)⟩,⟨(R u1 Z808 1),Z3767,(R u1 Z808 1),(R u1 Z808 1)⟩,(R u32 Z1483 32),Z2154⟩,⟨⟨Z315,Z2902,Z315,Z315⟩,⟨Z979,Z3952,Z979,Z979⟩,(R (R (R u32 Z1612 32) u64 64) u160 160),(R (R Z2327 u105 105) u125 125)⟩,⟨⟨Z506,Z3226,Z506,Z506⟩,⟨(R u7 Z1129 7),Z4025,(R u7 Z1129 7),(R u7 Z1129 7)⟩,Z1800,Z2409⟩,⟨⟨(R u6 Z641 6),Z3420,(R u6 Z641 6),(R u6 Z641 6)⟩,⟨(R (R Z1347 u59 59) u155 155),Z4111,(R (R Z1347 u59 59) u155 155),(R (R Z1347 u59 59) u155 155)⟩,Z1958,Z2580⟩⟩,⟨⟨⟨(R u71 (R u65 Z125 65) 71),Z2793,(R u71 (R u65 Z125 65) 71),(R u71 (R u65 Z125 65) 71)⟩,⟨Z866,Z3898,Z866,Z866⟩,Z1512,(R (R (R Z2194 u44 44) u59 59) u171 171)⟩,⟨⟨(R u1 Z383 1),(R u123 (R u121 Z3026 121) 123),(R u1 Z383 1),(R u1 Z383 1)⟩,⟨Z999,Z3972,Z999,Z999⟩,Z1693,Z2345⟩,⟨⟨(R (R Z550 u44 44) u140 140),(R u123 Z3256 123),(R (R Z550 u44 44) u140 140),(R (R Z550 u44 44) u140 140)⟩,⟨(R u32 Z1172 32),Z4044,(R u32 Z1172 32),(R u32 Z1172 32)⟩,Z1839,Z2433⟩,⟨⟨(R u70 Z677 70),Z3489,(R u70 Z677 70),(R u70 Z677 70)⟩,⟨Z1383,Z4129,Z1383,Z1383⟩,(R u71 Z1997 71),Z2661⟩⟩,⟨⟨⟨(R u6 Z260 6),Z2839,(R u6 Z260 6),(R u6 Z260 6)⟩,⟨Z898,Z3917,Z898,Z898⟩,(R u32 Z1538 32),Z2261⟩,⟨⟨Z442,(R u123 Z3087 123),Z442,Z442⟩,⟨(R Z1051 u69 69),Z3988,(R Z1051 u69 69),(R Z1051 u69 69)⟩,Z1727,Z2365⟩,⟨⟨Z572,(R Z3315 u96 96),Z572,Z572⟩,⟨(R u57 Z1226 57),Z4062,(R u57 Z1226 57),(R u57 Z1226 57)⟩,(R u117 Z1881 117),Z2471⟩,⟨⟨(R u71 Z720 71),Z3547,(R u71 Z720 71),(R u71 Z720 71)⟩,⟨Z1409,(R Z4147 u51 51),Z1409,Z1409⟩,Z2034,Z2683⟩⟩⟩,⟨⟨⟨⟨(R u1 Z16 1),(R (R u117 (R Z2747 u113 113) 117) u125 125),(R u1 Z16 1),(R u1 Z16 1)⟩,⟨Z778,Z3692,Z778,Z778⟩,(R Z1454 u157 157),(R u57 Z2080 57)⟩,⟨⟨(R u7 Z297 7),Z2887,(R u7 Z297 7),(R u7 Z297 7)⟩,⟨Z951,Z3940,Z951,Z951⟩,(R Z1583 u96 96),(R Z2297 u173 173)⟩,⟨⟨Z481,(R (R (R Z3184 u58 58) u64 64) u190 190),Z481,Z481⟩,⟨(R u70 Z1102 70),Z4012,(R u70 Z1102 70),(R u70 Z1102 70)⟩,Z1777,Z2390⟩,⟨⟨Z618,Z3378,Z618,Z618⟩,⟨(R (R Z1317 u89 89) u122 122),Z4086,(R (R Z1317 u89 89) u122 122),(R (R Z1317 u89 89) u122 122)⟩,(R Z1926 u166 166),Z2547⟩⟩,⟨⟨⟨(R u6 (R u1 Z41 1) 6),(R u117 Z2780 117),(R u6 (R u1 Z41 1) 6),(R u6 (R u1 Z41 1) 6)⟩,⟨(R u65 Z824 65),Z3816,(R u65 Z824 65),(R u65 Z824 65)⟩,Z1487,(R (R Z2164 u105 105) u122 122)⟩,⟨⟨(R u7 (R u6 Z319 6) 7),Z2907,(R u7 (R u6 Z319 6) 7),(R u7 (R u6 Z319 6) 7)⟩,⟨Z983,Z3958,Z983,Z983⟩,(R u1 Z1647 1),Z2331⟩,⟨⟨Z513,(R (R (R Z3233 u59 59) u64 64) u191 191),Z513,Z513⟩,⟨(R u71 Z1144 71),Z4030,(R u71 Z1144 71),(R u71 Z1144 71)⟩,(R (R Z1824 u44 44) u164 164),Z2413⟩,⟨⟨(R u6 Z648 6),Z3427,(R u6 Z648 6),(R u6 Z648 6)⟩,⟨(R u123 Z1357 123),Z4115,(R u123 Z1357 123),(R u123 Z1357 123)⟩,(R u7 Z1968 7),(R (R Z2589 u113 113) u122 122)⟩⟩,⟨⟨⟨Z161,Z2805,Z161,Z161⟩,⟨Z875,Z3903,Z875,Z875⟩,Z1517,(R u123 Z2215 123)⟩,⟨⟨(R u65 Z399 65),(R u123 (R u121 Z3036 121) 123),(R u65 Z399 65),(R u65 Z399 65)⟩,⟨Z1003,Z3976,Z1003,Z1003⟩,Z1699,Z2352⟩,⟨⟨Z554,Z3292,Z554,Z554⟩,⟨(R u32 Z1181 32),Z4048,(R u32 Z1181 32),(R u32 Z1181 32)⟩,Z1847,Z2439⟩,⟨⟨(R u7 Z688 7),Z3498,(R u7 Z688 7),(R u7 Z688 7)⟩,⟨(R u32 Z1387 32),Z4133,(R u32 Z1387 32),(R u32 Z1387 32)⟩,(R u71 Z2003 71),Z2665⟩⟩,⟨⟨⟨(R u6 (R Z264 u5 5) 6),(R u117 Z2845 117),(R u6 (R Z264 u5 5) 6),(R u6 (R Z264 u5 5) 6)⟩,⟨Z909,Z3921,Z909,Z909⟩,(R u32 Z1543 32),Z2265⟩,⟨⟨Z450,Z3097,Z450,Z450⟩,⟨(R u6 Z1065 6),Z3994,(R u6 Z1065 6),(R u6 Z1065 6)⟩,Z1736,Z2369⟩,⟨⟨Z577,Z3319,Z577,Z577⟩,⟨(R u57 Z1234 57),Z4067,(R u57 Z1234 57),(R u57 Z1234 57)⟩,Z1889,Z2475⟩,⟨⟨(R u71 Z727 71),Z3613,(R u71 Z727 71),(R u71 Z727 71)⟩,⟨Z1417,Z4152,Z1417,Z1417⟩,Z2043,Z2687⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),(R (R u117 (R Z2752 u113 113) 117) u125 125),(R u65 Z22 65),(R u65 Z22 65)⟩,⟨(R Z791 u96 96),Z3745,(R Z791 u96 96),(R Z791 u96 96)⟩,Z1468,Z2124⟩,⟨⟨(R u71 Z303 71),Z2891,(R u71 Z303 71),(R u71 Z303 71)⟩,⟨Z958,Z3944,Z958,Z958⟩,(R u32 Z1589 32),(R Z2302 u173 173)⟩,⟨⟨Z490,Z3204,Z490,Z490⟩,⟨(R u7 Z1113 7),Z4016,(R u7 Z1113 7),(R u7 Z1113 7)⟩,Z1786,Z2395⟩,⟨⟨(R Z627 u69 69),Z3385,(R Z627 u69 69),(R Z627 u69 69)⟩,⟨(R Z1321 u122 122),Z4102,(R Z1321 u122 122),(R Z1321 u122 122)⟩,(R u70 Z1941 70),Z2554⟩⟩,⟨⟨⟨(R u70 (R u65 Z67 65) 70),(R u117 Z2784 117),(R u70 (R u65 Z67 65) 70),(R u70 (R u65 Z67 65) 70)⟩,⟨Z847,Z3823,Z847,Z847⟩,(R u32 Z1492 32),(R (R Z2168 u105 105) u122 122)⟩,⟨⟨(R u71 (R u70 Z345 70) 71),Z2911,(R u71 (R u70 Z345 70) 71),(R u71 (R u70 Z345 70) 71)⟩,⟨Z988,Z3962,Z988,Z988⟩,(R u1 Z1655 1),Z2335⟩,⟨⟨Z525,(R (R Z3237 u59 59) u191 191),Z525,Z525⟩,⟨(R u71 Z1152 71),Z4034,(R u71 Z1152 71),(R u71 Z1152 71)⟩,Z1829,Z2419⟩,⟨⟨(R u70 Z661 70),Z3446,(R u70 Z661 70),(R u70 Z661 70)⟩,⟨Z1375,Z4120,Z1375,Z1375⟩,(R u7 Z1976 7),(R u123 Z2625 123)⟩⟩,⟨⟨⟨Z187,(R (R Z2829 u51 51) u53 53),Z187,Z187⟩,⟨Z882,Z3907,Z882,Z882⟩,(R Z1529 u96 96),Z2251⟩,⟨⟨Z424,(R u123 (R u121 Z3040 121) 123),Z424,Z424⟩,⟨(R u117 Z1034 117),Z3980,(R u117 Z1034 117),(R u117 Z1034 117)⟩,Z1707,Z2356⟩,⟨⟨Z562,Z3301,Z562,Z562⟩,⟨Z1196,Z4053,Z1196,Z1196⟩,Z1851,(R (R (R Z2458 u44 44) u64 64) u176 176)⟩,⟨⟨(R u7 Z697 7),Z3506,(R u7 Z697 7),(R u7 Z697 7)⟩,⟨Z1391,Z4138,Z1391,Z1391⟩,Z2016,Z2675⟩⟩,⟨⟨⟨(R u70 Z274 70),Z2859,(R u70 Z274 70),(R u70 Z274 70)⟩,⟨Z926,Z3925,Z926,Z926⟩,Z1550,Z2269⟩,⟨⟨Z457,(R u57 Z3112 57),Z457,Z457⟩,⟨(R u6 Z1073 6),Z3998,(R u6 Z1073 6),(R u6 Z1073 6)⟩,Z1744,Z2377⟩,⟨⟨Z590,Z3324,Z590,Z590⟩,⟨Z1275,(R Z4071 u51 51),Z1275,Z1275⟩,(R Z1900 u69 69),Z2480⟩,⟨⟨Z735,Z3641,Z735,Z735⟩,⟨(R Z1424 u96 96),(R Z4157 u51 51),(R Z1424 u96 96),(R Z1424 u96 96)⟩,Z2051,Z2691⟩⟩⟩,⟨⟨⟨⟨(R u65 Z27 65),Z2766,(R u65 Z27 65),(R u65 Z27 65)⟩,⟨(R u1 Z800 1),Z3752,(R u1 Z800 1),(R u1 Z800 1)⟩,(R (R Z1479 u89 89) u125 125),(R (R (R Z2140 u44 44) u58 58) u170 170)⟩,⟨⟨(R u71 Z311 71),Z2898,(R u71 Z311 71),(R u71 Z311 71)⟩,⟨(R Z975 u148 148),Z3948,(R Z975 u148 148),(R Z975 u148 148)⟩,(R u32 Z1601 32),Z2317⟩,⟨⟨Z500,(R (R Z3209 u122 122) u125 125),Z500,Z500⟩,⟨(R u7 Z1122 7),Z4021,(R u7 Z1122 7),(R u7 Z1122 7)⟩,Z1796,Z2401⟩,⟨⟨(R Z632 u69 69),Z3412,(R Z632 u69 69),(R Z632 u69 69)⟩,⟨Z1339,Z4106,Z1339,Z1339⟩,(R u70 Z1949 70),(R (R Z2565 u58 58) u178 178)⟩⟩,⟨⟨⟨(R u7 (R u1 Z99 1) 7),(R u117 Z2788 117),(R u7 (R u1 Z99 1) 7),(R u7 (R u1 Z99 1) 7)⟩,⟨Z856,Z3866,Z856,Z856⟩,(R u32 Z1497 32),Z2185⟩,⟨⟨(R u1 Z376 1),(R u57 Z2926 57),(R u1 Z376 1),(R u1 Z376 1)⟩,⟨Z994,Z3966,Z994,Z994⟩,(R u65 Z1670 65),Z2340⟩,⟨⟨Z529,Z3245,Z529,Z529⟩,⟨Z1158,Z4039,Z1158,Z1158⟩,Z1833,Z2424⟩,⟨⟨(R u70 Z670 70),Z3471,(R u70 Z670 70),(R u70 Z670 70)⟩,⟨Z1379,Z4124,Z1379,Z1379⟩,(R u71 Z1988 71),Z2647⟩⟩,⟨⟨⟨(R u6 Z255 6),(R u117 Z2835 117),(R u6 Z255 6),(R u6 Z255 6)⟩,⟨Z892,Z3911,Z892,Z892⟩,Z1534,Z2255⟩,⟨⟨Z433,(R u123 Z3083 123),Z433,Z433⟩,⟨Z1041,Z3984,Z1041,Z1041⟩,Z1721,Z2360⟩,⟨⟨Z567,Z3311,Z567,Z567⟩,⟨(R Z1214 u96 96),(R Z4057 u51 51),(R Z1214 u96 96),(R Z1214 u96 96)⟩,(R (R Z1876 u5 5) u53 53),Z2466⟩,⟨⟨(R u7 Z704 7),Z3522,(R u7 Z704 7),(R u7 Z704 7)⟩,⟨Z1395,Z4143,Z1395,Z1395⟩,Z2023,Z2679⟩⟩,⟨⟨⟨(R u70 Z279 70),Z2866,(R u70 Z279 70),(R u70 Z279 70)⟩,⟨Z933,Z3931,Z933,Z933⟩,Z1572,Z2274⟩,⟨⟨Z466,Z3158,Z466,Z466⟩,⟨(R u70 Z1086 70),Z4002,(R u70 Z1086 70),(R u70 Z1086 70)⟩,Z1751,Z2382⟩,⟨⟨(R Z602 u5 5),Z3351,(R Z602 u5 5),(R Z602 u5 5)⟩,⟨(R (R Z1292 u58 58) u154 154),Z4076,(R (R Z1292 u58 58) u154 154),(R (R Z1292 u58 58) u154 154)⟩,(R u6 Z1914 6),Z2484⟩,⟨⟨(R u32 Z749 32),Z3651,(R u32 Z749 32),(R u32 Z749 32)⟩,⟨Z1431,Z4165,Z1431,Z1431⟩,Z2061,Z2695⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z7 1),(R u117 Z2730 117),(R u1 Z7 1),(R u1 Z7 1)⟩,⟨Z761,Z3689,Z761,Z761⟩,(R Z1451 u157 157),(R u57 Z2074 57)⟩,⟨⟨(R u7 Z293 7),(R (R Z2883 u64 64) u184 184),(R u7 Z293 7),(R u7 Z293 7)⟩,⟨Z948,Z3936,Z948,Z948⟩,Z1579,Z2285⟩,⟨⟨Z477,(R (R (R Z3179 u58 58) u64 64) u190 190),Z477,Z477⟩,⟨(R u70 Z1097 70),Z4009,(R u70 Z1097 70),(R u70 Z1097 70)⟩,Z1773,Z2387⟩,⟨⟨Z612,Z3373,Z612,Z612⟩,⟨Z1307,Z4082,Z1307,Z1307⟩,(R u6 Z1923 6),(R u57 Z2497 57)⟩⟩,⟨⟨⟨Z35,(R Z2776 u53 53),Z35,Z35⟩,⟨(R u1 Z809 1),Z3769,(R u1 Z809 1),(R u1 Z809 1)⟩,(R u32 Z1484 32),Z2156⟩,⟨⟨(R u7 (R u6 Z316 6) 7),Z2903,(R u7 (R u6 Z316 6) 7),(R u7 (R u6 Z316 6) 7)⟩,⟨Z980,Z3955,Z980,Z980⟩,(R (R (R u32 Z1613 32) u64 64) u160 160),(R (R Z2328 u105 105) u125 125)⟩,⟨⟨Z507,Z3227,Z507,Z507⟩,⟨(R u7 Z1130 7),(R Z4026 u51 51),(R u7 Z1130 7),(R u7 Z1130 7)⟩,Z1812,Z2410⟩,⟨⟨(R u6 Z642 6),Z3422,(R u6 Z642 6),(R u6 Z642 6)⟩,⟨(R (R Z1348 u59 59) u155 155),Z4112,(R (R Z1348 u59 59) u155 155),(R (R Z1348 u59 59) u155 155)⟩,(R u7 Z1962 7),Z2583⟩⟩,⟨⟨⟨(R u71 (R u65 Z126 65) 71),Z2794,(R u71 (R u65 Z126 65) 71),(R u71 (R u65 Z126 65) 71)⟩,⟨Z868,Z3900,Z868,Z868⟩,Z1513,(R (R (R Z2195 u44 44) u59 59) u171 171)⟩,⟨⟨(R u1 Z386 1),(R u123 (R u121 Z3027 121) 123),(R u1 Z386 1),(R u1 Z386 1)⟩,⟨Z1000,Z3973,Z1000,Z1000⟩,Z1695,Z2346⟩,⟨⟨(R (R Z551 u44 44) u140 140),Z3257,(R (R Z551 u44 44) u140 140),(R (R Z551 u44 44) u140 140)⟩,⟨(R u32 Z1174 32),Z4045,(R u32 Z1174 32),(R u32 Z1174 32)⟩,Z1841,Z2434⟩,⟨⟨(R u70 Z679 70),Z3491,(R u70 Z679 70),(R u70 Z679 70)⟩,⟨Z1384,Z4130,Z1384,Z1384⟩,(R u71 Z1999 71),Z2662⟩⟩,⟨⟨⟨(R u6 Z261 6),Z2841,(R u6 Z261 6),(R u6 Z261 6)⟩,⟨Z899,Z3918,Z899,Z899⟩,(R u32 Z1539 32),Z2262⟩,⟨⟨Z443,(R u123 Z3088 123),Z443,Z443⟩,⟨Z1057,Z3991,Z1057,Z1057⟩,Z1730,Z2366⟩,⟨⟨Z574,(R Z3316 u96 96),Z574,Z574⟩,⟨(R u57 Z1229 57),Z4063,(R u57 Z1229 57),(R u57 Z1229 57)⟩,Z1883,Z2472⟩,⟨⟨(R u71 Z721 71),Z3548,(R u71 Z721 71),(R u71 Z721 71)⟩,⟨Z1411,Z4149,Z1411,Z1411⟩,Z2035,Z2684⟩⟩⟩,⟨⟨⟨⟨(R u1 Z17 1),(R (R u117 (R Z2748 u113 113) 117) u125 125),(R u1 Z17 1),(R u1 Z17 1)⟩,⟨(R Z786 u96 96),Z3696,(R Z786 u96 96),(R Z786 u96 96)⟩,Z1456,(R u57 Z2081 57)⟩,⟨⟨(R u7 (R Z298 u5 5) 7),Z2888,(R u7 (R Z298 u5 5) 7),(R u7 (R Z298 u5 5) 7)⟩,⟨Z952,Z3941,Z952,Z952⟩,(R Z1584 u96 96),(R Z2298 u173 173)⟩,⟨⟨Z484,Z3198,Z484,Z484⟩,⟨(R u70 Z1103 70),Z4013,(R u70 Z1103 70),(R u70 Z1103 70)⟩,Z1778,Z2392⟩,⟨⟨Z619,Z3380,Z619,Z619⟩,⟨(R (R Z1318 u89 89) u122 122),Z4087,(R (R Z1318 u89 89) u122 122),(R (R Z1318 u89 89) u122 122)⟩,(R u70 Z1935 70),Z2548⟩⟩,⟨⟨⟨(R u6 (R u1 Z42 1) 6),(R u117 Z2781 117),(R u6 (R u1 Z42 1) 6),(R u6 (R u1 Z42 1) 6)⟩,⟨(R u65 Z830 65),Z3817,(R u65 Z830 65),(R u65 Z830 65)⟩,Z1488,(R Z2165 u105 105)⟩,⟨⟨(R u71 (R u70 Z342 70) 71),Z2908,(R u71 (R u70 Z342 70) 71),(R u71 (R u70 Z342 70) 71)⟩,⟨Z984,Z3959,Z984,Z984⟩,(R u1 Z1649 1),Z2332⟩,⟨⟨Z521,(R (R (R Z3234 u59 59) u64 64) u191 191),Z521,Z521⟩,⟨(R u71 Z1146 71),Z4031,(R u71 Z1146 71),(R u71 Z1146 71)⟩,(R (R Z1825 u44 44) u164 164),Z2415⟩,⟨⟨(R u6 Z650 6),Z3441,(R u6 Z650 6),(R u6 Z650 6)⟩,⟨(R u123 Z1358 123),Z4116,(R u123 Z1358 123),(R u123 Z1358 123)⟩,(R u7 Z1971 7),(R (R Z2591 u113 113) u122 122)⟩⟩,⟨⟨⟨Z162,Z2806,Z162,Z162⟩,⟨Z876,Z3904,Z876,Z876⟩,Z1525,(R u123 Z2216 123)⟩,⟨⟨(R u65 Z405 65),(R u123 (R u121 Z3037 121) 123),(R u65 Z405 65),(R u65 Z405 65)⟩,⟨Z1004,Z3977,Z1004,Z1004⟩,Z1701,Z2353⟩,⟨⟨Z556,Z3293,Z556,Z556⟩,⟨Z1186,Z4049,Z1186,Z1186⟩,Z1848,Z2444⟩,⟨⟨(R u7 Z691 7),Z3500,(R u7 Z691 7),(R u7 Z691 7)⟩,⟨(R u32 Z1388 32),(R Z4134 u51 51),(R u32 Z1388 32),(R u32 Z1388 32)⟩,(R u71 Z2004 71),Z2666⟩⟩,⟨⟨⟨(R u70 Z271 70),(R u117 Z2846 117),(R u70 Z271 70),(R u70 Z271 70)⟩,⟨(R Z921 u51 51),Z3922,(R Z921 u51 51),(R Z921 u51 51)⟩,(R u32 Z1544 32),Z2266⟩,⟨⟨Z451,(R Z3104 u122 122),Z451,Z451⟩,⟨(R u6 Z1067 6),Z3995,(R u6 Z1067 6),(R u6 Z1067 6)⟩,Z1741,Z2371⟩,⟨⟨Z578,Z3320,Z578,Z578⟩,⟨(R u57 Z1235 57),Z4068,(R u57 Z1235 57),(R u57 Z1235 57)⟩,(R u117 Z1890 117),Z2476⟩,⟨⟨(R u71 Z729 71),Z3632,(R u71 Z729 71),(R u71 Z729 71)⟩,⟨Z1421,(R Z4154 u51 51),Z1421,Z1421⟩,Z2045,Z2688⟩⟩⟩,⟨⟨⟨⟨(R u65 Z23 65),Z2753,(R u65 Z23 65),(R u65 Z23 65)⟩,⟨Z792,Z3746,Z792,Z792⟩,(R (R Z1476 u89 89) u125 125),Z2126⟩,⟨⟨(R u71 Z308 71),Z2892,(R u71 Z308 71),(R u71 Z308 71)⟩,⟨Z963,Z3945,Z963,Z963⟩,(R u32 Z1590 32),Z2304⟩,⟨⟨Z493,(R (R Z3205 u122 122) u125 125),Z493,Z493⟩,⟨(R u7 Z1116 7),Z4017,(R u7 Z1116 7),(R u7 Z1116 7)⟩,Z1789,Z2396⟩,⟨⟨(R Z628 u69 69),Z3386,(R Z628 u69 69),(R Z628 u69 69)⟩,⟨Z1322,Z4103,Z1322,Z1322⟩,(R u70 Z1944 70),Z2560⟩⟩,⟨⟨⟨(R u70 (R u65 Z68 65) 70),(R u117 Z2785 117),(R u70 (R u65 Z68 65) 70),(R u70 (R u65 Z68 65) 70)⟩,⟨Z849,Z3824,Z849,Z849⟩,(R u32 Z1493 32),(R Z2169 u122 122)⟩,⟨⟨Z368,(R u57 Z2923 57),Z368,Z368⟩,⟨Z989,Z3963,Z989,Z989⟩,(R u1 Z1656 1),Z2336⟩,⟨⟨Z526,(R u123 Z3242 123),Z526,Z526⟩,⟨(R u71 Z1153 71),Z4036,(R u71 Z1153 71),(R u71 Z1153 71)⟩,Z1830,Z2420⟩,⟨⟨(R u70 Z664 70),Z3449,(R u70 Z664 70),(R u70 Z664 70)⟩,⟨(R u32 Z1376 32),Z4121,(R u32 Z1376 32),(R u32 Z1376 32)⟩,(R u7 Z1977 7),(R u123 Z2628 123)⟩⟩,⟨⟨⟨Z188,(R (R Z2832 u51 51) u53 53),Z188,Z188⟩,⟨Z884,Z3908,Z884,Z884⟩,(R Z1530 u96 96),Z2252⟩,⟨⟨Z425,(R u123 (R u121 Z3041 121) 123),Z425,Z425⟩,⟨Z1035,Z3981,Z1035,Z1035⟩,Z1710,Z2357⟩,⟨⟨Z563,Z3302,Z563,Z563⟩,⟨Z1202,Z4054,Z1202,Z1202⟩,Z1852,(R (R (R Z2460 u44 44) u64 64) u176 176)⟩,⟨⟨(R u7 Z700 7),Z3517,(R u7 Z700 7),(R u7 Z700 7)⟩,⟨(R u32 Z1392 32),Z4139,(R u32 Z1392 32),(R u32 Z1392 32)⟩,Z2017,Z2676⟩⟩,⟨⟨⟨(R u70 Z275 70),Z2860,(R u70 Z275 70),(R u70 Z275 70)⟩,⟨Z928,Z3926,Z928,Z928⟩,Z1552,Z2270⟩,⟨⟨Z459,(R u57 Z3117 57),Z459,Z459⟩,⟨(R u6 Z1074 6),Z3999,(R u6 Z1074 6),(R u6 Z1074 6)⟩,Z1745,Z2379⟩,⟨⟨Z596,Z3325,Z596,Z596⟩,⟨Z1277,Z4073,Z1277,Z1277⟩,Z1905,Z2481⟩,⟨⟨Z739,Z3642,Z739,Z739⟩,⟨(R Z1426 u96 96),Z4162,(R Z1426 u96 96),(R Z1426 u96 96)⟩,Z2054,Z2692⟩⟩⟩,⟨⟨⟨⟨(R u65 Z31 65),Z2767,(R u65 Z31 65),(R u65 Z31 65)⟩,⟨(R u1 Z802 1),Z3754,(R u1 Z802 1),(R u1 Z802 1)⟩,(R (R Z1480 u89 89) u125 125),(R (R (R Z2141 u44 44) u58 58) u170 170)⟩,⟨⟨(R u71 Z312 71),Z2899,(R u71 Z312 71),(R u71 Z312 71)⟩,⟨(R Z976 u148 148),Z3949,(R Z976 u148 148),(R Z976 u148 148)⟩,(R (R (R u32 Z1609 32) u64 64) u160 160),(R (R Z2323 u105 105) u125 125)⟩,⟨⟨Z501,(R Z3210 u122 122),Z501,Z501⟩,⟨(R u7 Z1124 7),Z4022,(R u7 Z1124 7),(R u7 Z1124 7)⟩,Z1797,Z2404⟩,⟨⟨Z633,Z3413,Z633,Z633⟩,⟨(R (R Z1344 u59 59) u155 155),(R Z4107 u51 51),(R (R Z1344 u59 59) u155 155),(R (R Z1344 u59 59) u155 155)⟩,(R u70 Z1950 70),(R (R Z2566 u58 58) u178 178)⟩⟩,⟨⟨⟨(R u7 (R u1 Z100 1) 7),Z2790,(R u7 (R u1 Z100 1) 7),(R u7 (R u1 Z100 1) 7)⟩,⟨Z858,Z3868,Z858,Z858⟩,Z1499,Z2188⟩,⟨⟨(R u1 Z377 1),(R u57 Z2927 57),(R u1 Z377 1),(R u1 Z377 1)⟩,⟨Z995,(R Z3967 u51 51),Z995,Z995⟩,(R u65 Z1673 65),Z2341⟩,⟨⟨Z532,Z3247,Z532,Z532⟩,⟨Z1163,Z4040,Z1163,Z1163⟩,Z1834,Z2429⟩,⟨⟨(R u70 Z673 70),Z3472,(R u70 Z673 70),(R u70 Z673 70)⟩,⟨(R u32 Z1380 32),Z4125,(R u32 Z1380 32),(R u32 Z1380 32)⟩,(R u71 Z1991 71),Z2658⟩⟩,⟨⟨⟨(R u6 Z256 6),(R u117 Z2836 117),(R u6 Z256 6),(R u6 Z256 6)⟩,⟨Z894,Z3912,Z894,Z894⟩,(R u32 Z1535 32),Z2256⟩,⟨⟨Z434,(R u123 Z3084 123),Z434,Z434⟩,⟨(R u117 Z1043 117),Z3985,(R u117 Z1043 117),(R u117 Z1043 117)⟩,Z1722,Z2361⟩,⟨⟨Z568,(R Z3312 u96 96),Z568,Z568⟩,⟨(R u57 Z1220 57),Z4059,(R u57 Z1220 57),(R u57 Z1220 57)⟩,(R (R Z1878 u5 5) u53 53),Z2467⟩,⟨⟨(R u7 Z706 7),Z3524,(R u7 Z706 7),(R u7 Z706 7)⟩,⟨Z1403,Z4144,Z1403,Z1403⟩,Z2025,Z2680⟩⟩,⟨⟨⟨(R u70 (R Z280 u69 69) 70),Z2869,(R u70 (R Z280 u69 69) 70),(R u70 (R Z280 u69 69) 70)⟩,⟨Z937,Z3932,Z937,Z937⟩,Z1573,Z2276⟩,⟨⟨Z468,Z3166,Z468,Z468⟩,⟨(R u70 Z1089 70),(R Z4003 u51 51),(R u70 Z1089 70),(R u70 Z1089 70)⟩,Z1757,Z2383⟩,⟨⟨(R Z604 u5 5),Z3352,(R Z604 u5 5),(R Z604 u5 5)⟩,⟨(R (R Z1293 u58 58) u154 154),Z4078,(R (R Z1293 u58 58) u154 154),(R (R Z1293 u58 58) u154 154)⟩,(R u6 Z1915 6),Z2485⟩,⟨⟨(R u32 Z751 32),Z3661,(R u32 Z751 32),(R u32 Z751 32)⟩,⟨Z1434,Z4166,Z1434,Z1434⟩,Z2063,Z2697⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z10 1),(R u117 Z2736 117),(R u1 Z10 1),(R u1 Z10 1)⟩,⟨Z769,Z3690,Z769,Z769⟩,(R Z1452 u157 157),(R u57 Z2076 57)⟩,⟨⟨(R u7 Z295 7),(R (R Z2884 u64 64) u184 184),(R u7 Z295 7),(R u7 Z295 7)⟩,⟨Z949,Z3937,Z949,Z949⟩,(R Z1581 u96 96),Z2286⟩,⟨⟨Z478,(R (R (R Z3180 u58 58) u64 64) u190 190),Z478,Z478⟩,⟨(R u70 Z1099 70),Z4010,(R u70 Z1099 70),(R u70 Z1099 70)⟩,Z1774,Z2388⟩,⟨⟨Z613,Z3375,Z613,Z613⟩,⟨Z1309,Z4083,Z1309,Z1309⟩,(R u6 Z1924 6),(R (R Z2511 u51 51) u53 53)⟩⟩,⟨⟨⟨(R u6 (R u1 Z36 1) 6),(R Z2777 u53 53),(R u6 (R u1 Z36 1) 6),(R u6 (R u1 Z36 1) 6)⟩,⟨(R u1 Z811 1),Z3773,(R u1 Z811 1),(R u1 Z811 1)⟩,(R u32 Z1485 32),Z2158⟩,⟨⟨(R u7 (R u6 Z317 6) 7),Z2905,(R u7 (R u6 Z317 6) 7),(R u7 (R u6 Z317 6) 7)⟩,⟨Z981,Z3956,Z981,Z981⟩,Z1640,Z2329⟩,⟨⟨Z510,Z3231,Z510,Z510⟩,⟨(R u71 Z1139 71),Z4028,(R u71 Z1139 71),(R u71 Z1139 71)⟩,(R (R Z1820 u44 44) u164 164),Z2411⟩,⟨⟨(R u6 Z644 6),Z3424,(R u6 Z644 6),(R u6 Z644 6)⟩,⟨Z1354,Z4113,Z1354,Z1354⟩,(R u7 Z1965 7),Z2586⟩⟩,⟨⟨⟨(R u71 (R u65 Z127 65) 71),Z2796,(R u71 (R u65 Z127 65) 71),(R u71 (R u65 Z127 65) 71)⟩,⟨Z872,Z3901,Z872,Z872⟩,Z1514,Z2201⟩,⟨⟨(R Z391 u137 137),(R u123 (R u121 Z3028 121) 123),(R Z391 u137 137),(R Z391 u137 137)⟩,⟨Z1001,Z3974,Z1001,Z1001⟩,Z1696,Z2348⟩,⟨⟨(R (R Z552 u44 44) u140 140),(R Z3261 u125 125),(R (R Z552 u44 44) u140 140),(R (R Z552 u44 44) u140 140)⟩,⟨Z1176,Z4046,Z1176,Z1176⟩,Z1842,Z2435⟩,⟨⟨Z682,Z3495,Z682,Z682⟩,⟨Z1385,Z4131,Z1385,Z1385⟩,(R u71 Z2000 71),Z2663⟩⟩,⟨⟨⟨(R u6 Z262 6),(R u117 Z2843 117),(R u6 Z262 6),(R u6 Z262 6)⟩,⟨Z900,Z3919,Z900,Z900⟩,(R u32 Z1540 32),Z2263⟩,⟨⟨Z446,Z3095,Z446,Z446⟩,⟨(R u6 Z1060 6),Z3992,(R u6 Z1060 6),(R u6 Z1060 6)⟩,Z1731,Z2367⟩,⟨⟨Z575,Z3317,Z575,Z575⟩,⟨(R u57 Z1231 57),Z4065,(R u57 Z1231 57),(R u57 Z1231 57)⟩,(R u117 Z1884 117),Z2473⟩,⟨⟨(R u71 Z723 71),Z3550,(R u71 Z723 71),(R u71 Z723 71)⟩,⟨Z1415,Z4150,Z1415,Z1415⟩,Z2039,Z2685⟩⟩⟩,⟨⟨⟨⟨(R (R u1 Z18 1) u5 5),(R (R u117 Z2750 117) u125 125),(R (R u1 Z18 1) u5 5),(R (R u1 Z18 1) u5 5)⟩,⟨(R Z789 u96 96),Z3742,(R Z789 u96 96),(R Z789 u96 96)⟩,Z1457,(R u57 Z2083 57)⟩,⟨⟨(R u71 Z301 71),Z2889,(R u71 Z301 71),(R u71 Z301 71)⟩,⟨Z954,Z3942,Z954,Z954⟩,(R Z1585 u96 96),(R Z2299 u173 173)⟩,⟨⟨Z486,Z3199,Z486,Z486⟩,⟨Z1105,Z4014,Z1105,Z1105⟩,Z1780,Z2393⟩,⟨⟨Z622,Z3382,Z622,Z622⟩,⟨(R (R Z1319 u89 89) u122 122),Z4088,(R (R Z1319 u89 89) u122 122),(R (R Z1319 u89 89) u122 122)⟩,(R u70 Z1938 70),Z2551⟩⟩,⟨⟨⟨(R u70 (R u65 Z62 65) 70),(R u117 Z2782 117),(R u70 (R u65 Z62 65) 70),(R u70 (R u65 Z62 65) 70)⟩,⟨(R (R Z840 u89 89) u113 113),Z3818,(R (R Z840 u89 89) u113 113),(R (R Z840 u89 89) u113 113)⟩,Z1490,(R (R Z2166 u105 105) u122 122)⟩,⟨⟨(R u71 (R u70 Z343 70) 71),Z2909,(R u71 (R u70 Z343 70) 71),(R u71 (R u70 Z343 70) 71)⟩,⟨Z985,Z3960,Z985,Z985⟩,(R u1 Z1650 1),Z2333⟩,⟨⟨Z522,(R (R Z3235 u64 64) u191 191),Z522,Z522⟩,⟨(R u71 Z1148 71),Z4032,(R u71 Z1148 71),(R u71 Z1148 71)⟩,Z1826,Z2416⟩,⟨⟨(R u6 Z651 6),Z3443,(R u6 Z651 6),(R u6 Z651 6)⟩,⟨(R u123 Z1366 123),(R Z4117 u51 51),(R u123 Z1366 123),(R u123 Z1366 123)⟩,(R u7 Z1973 7),(R (R Z2592 u113 113) u122 122)⟩⟩,⟨⟨⟨Z163,Z2814,Z163,Z163⟩,⟨Z878,Z3905,Z878,Z878⟩,Z1526,(R Z2218 u105 105)⟩,⟨⟨(R (R Z417 u89 89) u105 105),(R u123 (R u121 Z3038 121) 123),(R (R Z417 u89 89) u105 105),(R (R Z417 u89 89) u105 105)⟩,⟨(R (R Z1027 u5 5) u53 53),Z3978,(R (R Z1027 u5 5) u53 53),(R (R Z1027 u5 5) u53 53)⟩,Z1704,Z2354⟩,⟨⟨Z559,Z3296,Z559,Z559⟩,⟨Z1190,Z4051,Z1190,Z1190⟩,Z1849,Z2450⟩,⟨⟨(R u7 Z694 7),Z3501,(R u7 Z694 7),(R u7 Z694 7)⟩,⟨Z1389,Z4136,Z1389,Z1389⟩,Z2005,Z2667⟩⟩,⟨⟨⟨(R u70 Z272 70),(R u117 Z2847 117),(R u70 Z272 70),(R u70 Z272 70)⟩,⟨(R Z924 u51 51),Z3923,(R Z924 u51 51),(R Z924 u51 51)⟩,Z1547,Z2267⟩,⟨⟨Z453,(R u57 Z3106 57),Z453,Z453⟩,⟨(R u6 Z1069 6),Z3996,(R u6 Z1069 6),(R u6 Z1069 6)⟩,Z1742,Z2372⟩,⟨⟨Z579,Z3321,Z579,Z579⟩,⟨Z1269,Z4069,Z1269,Z1269⟩,(R u117 Z1892 117),Z2477⟩,⟨⟨(R u71 Z730 71),Z3633,(R u71 Z730 71),(R u71 Z730 71)⟩,⟨(R Z1422 u96 96),(R Z4155 u51 51),(R Z1422 u96 96),(R Z1422 u96 96)⟩,Z2048,Z2689⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),Z2764,(R u65 Z25 65),(R u65 Z25 65)⟩,⟨(R u1 Z795 1),Z3749,(R u1 Z795 1),(R u1 Z795 1)⟩,(R (R Z1477 u89 89) u125 125),Z2135⟩,⟨⟨(R u71 Z309 71),Z2896,(R u71 Z309 71),(R u71 Z309 71)⟩,⟨Z964,Z3946,Z964,Z964⟩,(R u32 Z1595 32),Z2306⟩,⟨⟨Z495,(R (R Z3206 u122 122) u125 125),Z495,Z495⟩,⟨(R u7 Z1118 7),Z4018,(R u7 Z1118 7),(R u7 Z1118 7)⟩,Z1794,Z2398⟩,⟨⟨(R Z630 u69 69),Z3388,(R Z630 u69 69),(R Z630 u69 69)⟩,⟨Z1328,Z4104,Z1328,Z1328⟩,(R u70 Z1946 70),(R (R Z2562 u58 58) u178 178)⟩⟩,⟨⟨⟨Z88,(R u117 Z2786 117),Z88,Z88⟩,⟨Z850,Z3825,Z850,Z850⟩,(R u32 Z1494 32),Z2170⟩,⟨⟨(R u1 Z370 1),(R u57 Z2924 57),(R u1 Z370 1),(R u1 Z370 1)⟩,⟨Z990,Z3964,Z990,Z990⟩,(R u1 Z1659 1),Z2337⟩,⟨⟨Z527,(R u123 Z3243 123),Z527,Z527⟩,⟨(R u71 Z1155 71),Z4037,(R u71 Z1155 71),(R u71 Z1155 71)⟩,Z1831,Z2421⟩,⟨⟨(R u70 Z667 70),Z3469,(R u70 Z667 70),(R u70 Z667 70)⟩,⟨Z1377,Z4122,Z1377,Z1377⟩,(R u7 Z1978 7),(R u123 Z2637 123)⟩⟩,⟨⟨⟨Z189,(R u117 Z2833 117),Z189,Z189⟩,⟨Z886,Z3909,Z886,Z886⟩,(R Z1531 u96 96),Z2253⟩,⟨⟨Z428,(R u123 Z3050 123),Z428,Z428⟩,⟨(R u117 Z1037 117),Z3982,(R u117 Z1037 117),(R u117 Z1037 117)⟩,Z1715,Z2358⟩,⟨⟨Z564,Z3304,Z564,Z564⟩,⟨(R Z1210 u96 96),Z4055,(R Z1210 u96 96),(R Z1210 u96 96)⟩,Z1863,(R (R (R Z2461 u44 44) u64 64) u176 176)⟩,⟨⟨(R u7 Z701 7),Z3519,(R u7 Z701 7),(R u7 Z701 7)⟩,⟨(R u32 Z1393 32),Z4140,(R u32 Z1393 32),(R u32 Z1393 32)⟩,Z2019,Z2677⟩⟩,⟨⟨⟨(R u70 Z277 70),Z2862,(R u70 Z277 70),(R u70 Z277 70)⟩,⟨Z929,(R Z3927 u51 51),Z929,Z929⟩,Z1553,Z2272⟩,⟨⟨Z460,(R u57 Z3118 57),Z460,Z460⟩,⟨(R u6 Z1076 6),Z4000,(R u6 Z1076 6),(R u6 Z1076 6)⟩,Z1746,Z2380⟩,⟨⟨Z599,Z3327,Z599,Z599⟩,⟨Z1286,Z4074,Z1286,Z1286⟩,(R u6 Z1909 6),Z2482⟩,⟨⟨(R u32 Z745 32),Z3644,(R u32 Z745 32),(R u32 Z745 32)⟩,⟨(R Z1427 u96 96),Z4163,(R Z1427 u96 96),(R Z1427 u96 96)⟩,Z2059,Z2693⟩⟩⟩,⟨⟨⟨⟨(R u65 Z32 65),Z2768,(R u65 Z32 65),(R u65 Z32 65)⟩,⟨(R u1 Z804 1),Z3756,(R u1 Z804 1),(R u1 Z804 1)⟩,Z1481,(R (R Z2142 u58 58) u170 170)⟩,⟨⟨(R u71 Z313 71),Z2900,(R u71 Z313 71),(R u71 Z313 71)⟩,⟨(R Z977 u148 148),Z3950,(R Z977 u148 148),(R Z977 u148 148)⟩,(R (R (R u32 Z1610 32) u64 64) u160 160),(R (R Z2325 u105 105) u125 125)⟩,⟨⟨Z503,Z3211,Z503,Z503⟩,⟨(R u7 Z1126 7),Z4023,(R u7 Z1126 7),(R u7 Z1126 7)⟩,Z1798,Z2406⟩,⟨⟨(R u6 Z635 6),Z3415,(R u6 Z635 6),(R u6 Z635 6)⟩,⟨(R (R Z1345 u59 59) u155 155),Z4109,(R (R Z1345 u59 59) u155 155),(R (R Z1345 u59 59) u155 155)⟩,(R u70 Z1951 70),(R (R Z2567 u58 58) u178 178)⟩⟩,⟨⟨⟨(R u7 (R u1 Z101 1) 7),Z2791,(R u7 (R u1 Z101 1) 7),(R u7 (R u1 Z101 1) 7)⟩,⟨Z860,Z3896,Z860,Z860⟩,Z1500,(R (R (R Z2191 u44 44) u59 59) u171 171)⟩,⟨⟨(R u1 Z379 1),(R u57 Z2928 57),(R u1 Z379 1),(R u1 Z379 1)⟩,⟨Z997,(R Z3968 u51 51),Z997,Z997⟩,(R u65 Z1679 65),Z2342⟩,⟨⟨Z538,(R u123 Z3254 123),Z538,Z538⟩,⟨(R u32 Z1168 32),Z4041,(R u32 Z1168 32),(R u32 Z1168 32)⟩,Z1836,Z2430⟩,⟨⟨(R u70 Z674 70),Z3473,(R u70 Z674 70),(R u70 Z674 70)⟩,⟨(R u32 Z1381 32),(R Z4126 u51 51),(R u32 Z1381 32),(R u32 Z1381 32)⟩,(R u71 Z1993 71),Z2659⟩⟩,⟨⟨⟨(R u6 Z257 6),Z2837,(R u6 Z257 6),(R u6 Z257 6)⟩,⟨Z895,Z3915,Z895,Z895⟩,(R u32 Z1536 32),Z2258⟩,⟨⟨Z437,(R u123 Z3085 123),Z437,Z437⟩,⟨(R u117 Z1045 117),Z3986,(R u117 Z1045 117),(R u117 Z1045 117)⟩,Z1724,Z2362⟩,⟨⟨Z569,(R Z3313 u96 96),Z569,Z569⟩,⟨(R u57 Z1223 57),Z4060,(R u57 Z1223 57),(R u57 Z1223 57)⟩,Z1879,Z2468⟩,⟨⟨(R u71 Z714 71),Z3545,(R u71 Z714 71),(R u71 Z714 71)⟩,⟨Z1404,Z4145,Z1404,Z1404⟩,Z2028,Z2681⟩⟩,⟨⟨⟨(R u7 Z285 7),Z2875,(R u7 Z285 7),(R u7 Z285 7)⟩,⟨Z939,Z3933,Z939,Z939⟩,Z1575,Z2278⟩,⟨⟨Z469,Z3167,Z469,Z469⟩,⟨(R u70 Z1091 70),(R Z4004 u51 51),(R u70 Z1091 70),(R u70 Z1091 70)⟩,(R Z1769 u51 51),Z2384⟩,⟨⟨Z607,Z3353,Z607,Z607⟩,⟨(R (R Z1294 u58 58) u154 154),Z4079,(R (R Z1294 u58 58) u154 154),(R (R Z1294 u58 58) u154 154)⟩,(R u6 Z1918 6),Z2486⟩,⟨⟨Z752,Z3663,Z752,Z752⟩,⟨Z1440,Z4167,Z1440,Z1440⟩,(R u57 Z2067 57),Z2698⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z15 1),(R u117 Z2742 117),(R u1 Z15 1),(R u1 Z15 1)⟩,⟨Z772,Z3691,Z772,Z772⟩,(R Z1453 u157 157),(R u57 Z2078 57)⟩,⟨⟨(R u7 Z296 7),(R (R Z2885 u64 64) u184 184),(R u7 Z296 7),(R u7 Z296 7)⟩,⟨Z950,Z3938,Z950,Z950⟩,(R Z1582 u96 96),Z2289⟩,⟨⟨Z480,(R (R (R Z3181 u58 58) u64 64) u190 190),Z480,Z480⟩,⟨(R u70 Z1100 70),Z4011,(R u70 Z1100 70),(R u70 Z1100 70)⟩,Z1775,Z2389⟩,⟨⟨Z616,Z3376,Z616,Z616⟩,⟨Z1312,(R Z4084 u51 51),Z1312,Z1312⟩,(R u6 Z1925 6),Z2541⟩⟩,⟨⟨⟨(R u6 (R u1 Z40 1) 6),(R Z2778 u53 53),(R u6 (R u1 Z40 1) 6),(R u6 (R u1 Z40 1) 6)⟩,⟨(R u65 Z821 65),Z3810,(R u65 Z821 65),(R u65 Z821 65)⟩,Z1486,Z2161⟩,⟨⟨(R u7 (R u6 Z318 6) 7),Z2906,(R u7 (R u6 Z318 6) 7),(R u7 (R u6 Z318 6) 7)⟩,⟨Z982,Z3957,Z982,Z982⟩,(R u1 Z1644 1),Z2330⟩,⟨⟨Z512,(R (R (R Z3232 u59 59) u64 64) u191 191),Z512,Z512⟩,⟨(R u71 Z1142 71),Z4029,(R u71 Z1142 71),(R u71 Z1142 71)⟩,(R (R Z1823 u44 44) u164 164),Z2412⟩,⟨⟨(R u6 Z647 6),Z3425,(R u6 Z647 6),(R u6 Z647 6)⟩,⟨(R u123 Z1355 123),Z4114,(R u123 Z1355 123),(R u123 Z1355 123)⟩,(R u7 Z1967 7),(R (R Z2588 u113 113) u122 122)⟩⟩,⟨⟨⟨Z141,Z2797,Z141,Z141⟩,⟨Z873,Z3902,Z873,Z873⟩,Z1516,(R u123 Z2202 123)⟩,⟨⟨(R u65 Z396 65),(R u123 (R u121 Z3029 121) 123),(R u65 Z396 65),(R u65 Z396 65)⟩,⟨Z1002,Z3975,Z1002,Z1002⟩,Z1698,Z2351⟩,⟨⟨(R (R Z553 u44 44) u140 140),Z3291,(R (R Z553 u44 44) u140 140),(R (R Z553 u44 44) u140 140)⟩,⟨(R u32 Z1178 32),Z4047,(R u32 Z1178 32),(R u32 Z1178 32)⟩,Z1846,Z2437⟩,⟨⟨Z686,Z3496,Z686,Z686⟩,⟨(R u32 Z1386 32),Z4132,(R u32 Z1386 32),(R u32 Z1386 32)⟩,(R u71 Z2002 71),Z2664⟩⟩,⟨⟨⟨(R u6 Z263 6),(R u117 Z2844 117),(R u6 Z263 6),(R u6 Z263 6)⟩,⟨Z903,Z3920,Z903,Z903⟩,(R u32 Z1541 32),Z2264⟩,⟨⟨Z448,Z3096,Z448,Z448⟩,⟨(R u6 Z1063 6),Z3993,(R u6 Z1063 6),(R u6 Z1063 6)⟩,Z1733,Z2368⟩,⟨⟨Z576,Z3318,Z576,Z576⟩,⟨(R u57 Z1232 57),Z4066,(R u57 Z1232 57),(R u57 Z1232 57)⟩,(R u117 Z1886 117),Z2474⟩,⟨⟨(R u71 Z726 71),Z3602,(R u71 Z726 71),(R u71 Z726 71)⟩,⟨Z1416,Z4151,Z1416,Z1416⟩,Z2042,Z2686⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),(R (R u117 (R Z2751 u113 113) 117) u125 125),(R u65 Z21 65),(R u65 Z21 65)⟩,⟨(R Z790 u96 96),Z3743,(R Z790 u96 96),(R Z790 u96 96)⟩,Z1462,Z2117⟩,⟨⟨(R u71 Z302 71),Z2890,(R u71 Z302 71),(R u71 Z302 71)⟩,⟨Z957,Z3943,Z957,Z957⟩,Z1586,(R Z2301 u173 173)⟩,⟨⟨Z487,Z3200,Z487,Z487⟩,⟨Z1110,Z4015,Z1110,Z1110⟩,Z1784,Z2394⟩,⟨⟨Z625,Z3384,Z625,Z625⟩,⟨(R (R Z1320 u89 89) u122 122),Z4089,(R (R Z1320 u89 89) u122 122),(R (R Z1320 u89 89) u122 122)⟩,(R u70 Z1940 70),Z2553⟩⟩,⟨⟨⟨(R u70 (R u65 Z66 65) 70),(R u117 Z2783 117),(R u70 (R u65 Z66 65) 70),(R u70 (R u65 Z66 65) 70)⟩,⟨Z845,Z3820,Z845,Z845⟩,Z1491,(R (R Z2167 u105 105) u122 122)⟩,⟨⟨(R u71 (R u70 Z344 70) 71),Z2910,(R u71 (R u70 Z344 70) 71),(R u71 (R u70 Z344 70) 71)⟩,⟨Z986,Z3961,Z986,Z986⟩,(R u1 Z1653 1),Z2334⟩,⟨⟨Z524,(R (R (R Z3236 u59 59) u64 64) u191 191),Z524,Z524⟩,⟨(R u71 Z1150 71),Z4033,(R u71 Z1150 71),(R u71 Z1150 71)⟩,Z1828,Z2418⟩,⟨⟨(R u6 Z653 6),Z3445,(R u6 Z653 6),(R u6 Z653 6)⟩,⟨(R Z1369 u89 89),Z4119,(R Z1369 u89 89),(R Z1369 u89 89)⟩,(R u7 Z1974 7),(R Z2593 u122 122)⟩⟩,⟨⟨⟨Z164,Z2815,Z164,Z164⟩,⟨Z880,Z3906,Z880,Z880⟩,(R Z1528 u96 96),Z2250⟩,⟨⟨Z421,(R u123 (R u121 Z3039 121) 123),Z421,Z421⟩,⟨Z1032,Z3979,Z1032,Z1032⟩,Z1705,Z2355⟩,⟨⟨Z560,Z3298,Z560,Z560⟩,⟨Z1193,Z4052,Z1193,Z1193⟩,Z1850,(R (R (R Z2456 u44 44) u64 64) u176 176)⟩,⟨⟨(R u7 Z695 7),Z3505,(R u7 Z695 7),(R u7 Z695 7)⟩,⟨Z1390,Z4137,Z1390,Z1390⟩,Z2011,Z2674⟩⟩,⟨⟨⟨(R u70 Z273 70),Z2857,(R u70 Z273 70),(R u70 Z273 70)⟩,⟨Z925,Z3924,Z925,Z925⟩,Z1549,Z2268⟩,⟨⟨Z454,(R u57 Z3111 57),Z454,Z454⟩,⟨(R u6 Z1071 6),Z3997,(R u6 Z1071 6),(R u6 Z1071 6)⟩,Z1743,Z2374⟩,⟨⟨Z580,Z3323,Z580,Z580⟩,⟨Z1274,Z4070,Z1274,Z1274⟩,(R u117 Z1895 117),Z2478⟩,⟨⟨(R u71 Z732 71),Z3635,(R u71 Z732 71),(R u71 Z732 71)⟩,⟨(R Z1423 u96 96),(R Z4156 u51 51),(R Z1423 u96 96),(R Z1423 u96 96)⟩,Z2049,Z2690⟩⟩⟩,⟨⟨⟨⟨(R u65 Z26 65),Z2765,(R u65 Z26 65),(R u65 Z26 65)⟩,⟨(R u1 Z798 1),Z3750,(R u1 Z798 1),(R u1 Z798 1)⟩,(R Z1478 u125 125),(R (R (R Z2138 u44 44) u58 58) u170 170)⟩,⟨⟨(R u71 Z310 71),Z2897,(R u71 Z310 71),(R u71 Z310 71)⟩,⟨(R Z973 u148 148),Z3947,(R Z973 u148 148),(R Z973 u148 148)⟩,(R u32 Z1598 32),Z2311⟩,⟨⟨Z496,(R (R Z3207 u122 122) u125 125),Z496,Z496⟩,⟨(R u7 Z1120 7),Z4020,(R u7 Z1120 7),(R u7 Z1120 7)⟩,Z1795,Z2399⟩,⟨⟨(R Z631 u69 69),Z3390,(R Z631 u69 69),(R Z631 u69 69)⟩,⟨Z1334,Z4105,Z1334,Z1334⟩,(R u70 Z1947 70),(R (R Z2563 u58 58) u178 178)⟩⟩,⟨⟨⟨(R u7 (R u1 Z89 1) 7),(R u117 Z2787 117),(R u7 (R u1 Z89 1) 7),(R u7 (R u1 Z89 1) 7)⟩,⟨Z854,Z3854,Z854,Z854⟩,(R u32 Z1496 32),Z2183⟩,⟨⟨(R u1 Z373 1),(R u57 Z2925 57),(R u1 Z373 1),(R u1 Z373 1)⟩,⟨Z992,Z3965,Z992,Z992⟩,(R Z1661 u161 161),Z2339⟩,⟨⟨Z528,(R u123 Z3244 123),Z528,Z528⟩,⟨(R u71 Z1156 71),Z4038,(R u71 Z1156 71),(R u71 Z1156 71)⟩,Z1832,Z2422⟩,⟨⟨(R u70 Z668 70),Z3470,(R u70 Z668 70),(R u70 Z668 70)⟩,⟨Z1378,Z4123,Z1378,Z1378⟩,(R Z1979 u167 167),(R Z2643 u113 113)⟩⟩,⟨⟨⟨Z190,(R u117 Z2834 117),Z190,Z190⟩,⟨Z889,Z3910,Z889,Z889⟩,(R Z1533 u96 96),Z2254⟩,⟨⟨Z431,Z3052,Z431,Z431⟩,⟨(R u117 Z1039 117),Z3983,(R u117 Z1039 117),(R u117 Z1039 117)⟩,Z1716,Z2359⟩,⟨⟨Z565,Z3307,Z565,Z565⟩,⟨(R Z1213 u96 96),Z4056,(R Z1213 u96 96),(R Z1213 u96 96)⟩,(R (R Z1875 u5 5) u53 53),Z2464⟩,⟨⟨(R u7 Z703 7),Z3521,(R u7 Z703 7),(R u7 Z703 7)⟩,⟨(R u32 Z1394 32),(R Z4141 u51 51),(R u32 Z1394 32),(R u32 Z1394 32)⟩,Z2022,Z2678⟩⟩,⟨⟨⟨(R u70 Z278 70),Z2863,(R u70 Z278 70),(R u70 Z278 70)⟩,⟨Z931,(R Z3928 u51 51),Z931,Z931⟩,Z1571,Z2273⟩,⟨⟨Z463,(R u57 Z3124 57),Z463,Z463⟩,⟨(R u6 Z1077 6),Z4001,(R u6 Z1077 6),(R u6 Z1077 6)⟩,Z1748,Z2381⟩,⟨⟨(R Z601 u5 5),Z3328,(R Z601 u5 5),(R Z601 u5 5)⟩,⟨(R (R Z1291 u58 58) u154 154),Z4075,(R (R Z1291 u58 58) u154 154),(R (R Z1291 u58 58) u154 154)⟩,(R u6 Z1912 6),Z2483⟩,⟨⟨Z746,Z3645,Z746,Z746⟩,⟨Z1428,Z4164,Z1428,Z1428⟩,Z2060,Z2694⟩⟩⟩,⟨⟨⟨⟨(R u65 Z33 65),Z2770,(R u65 Z33 65),(R u65 Z33 65)⟩,⟨(R u1 Z806 1),Z3757,(R u1 Z806 1),(R u1 Z806 1)⟩,(R u32 Z1482 32),(R (R (R Z2143 u44 44) u58 58) u170 170)⟩,⟨⟨(R u71 (R Z314 u69 69) 71),Z2901,(R u71 (R Z314 u69 69) 71),(R u71 (R Z314 u69 69) 71)⟩,⟨Z978,Z3951,Z978,Z978⟩,(R (R (R u32 Z1611 32) u64 64) u160 160),(R Z2326 u125 125)⟩,⟨⟨Z504,Z3225,Z504,Z504⟩,⟨(R u7 Z1127 7),Z4024,(R u7 Z1127 7),(R u7 Z1127 7)⟩,Z1799,Z2408⟩,⟨⟨(R u6 Z638 6),Z3417,(R u6 Z638 6),(R u6 Z638 6)⟩,⟨(R (R Z1346 u59 59) u155 155),Z4110,(R (R Z1346 u59 59) u155 155),(R (R Z1346 u59 59) u155 155)⟩,Z1952,Z2579⟩⟩,⟨⟨⟨(R u71 (R u65 Z115 65) 71),Z2792,(R u71 (R u65 Z115 65) 71),(R u71 (R u65 Z115 65) 71)⟩,⟨Z863,Z3897,Z863,Z863⟩,Z1506,(R (R (R Z2193 u44 44) u59 59) u171 171)⟩,⟨⟨(R u1 Z382 1),(R (R (R (R u57 Z2929 57) u58 58) u59 59) u185 185),(R u1 Z382 1),(R u1 Z382 1)⟩,⟨Z998,Z3971,Z998,Z998⟩,(R (R Z1687 u105 105) u113 113),Z2343⟩,⟨⟨Z539,(R u123 Z3255 123),Z539,Z539⟩,⟨Z1170,(R Z4042 u51 51),Z1170,Z1170⟩,Z1837,Z2431⟩,⟨⟨(R u70 Z676 70),Z3488,(R u70 Z676 70),(R u70 Z676 70)⟩,⟨(R u32 Z1382 32),Z4128,(R u32 Z1382 32),(R u32 Z1382 32)⟩,(R u71 Z1994 71),Z2660⟩⟩,⟨⟨⟨(R u6 Z258 6),Z2838,(R u6 Z258 6),(R u6 Z258 6)⟩,⟨Z896,Z3916,Z896,Z896⟩,(R u32 Z1537 32),Z2260⟩,⟨⟨Z440,(R u123 Z3086 123),Z440,Z440⟩,⟨(R u117 Z1048 117),Z3987,(R u117 Z1048 117),(R u117 Z1048 117)⟩,Z1725,Z2363⟩,⟨⟨Z570,(R Z3314 u96 96),Z570,Z570⟩,⟨(R u57 Z1225 57),Z4061,(R u57 Z1225 57),(R u57 Z1225 57)⟩,Z1880,Z2469⟩,⟨⟨(R u71 Z717 71),Z3546,(R u71 Z717 71),(R u71 Z717 71)⟩,⟨Z1405,Z4146,Z1405,Z1405⟩,Z2033,Z2682⟩⟩,⟨⟨⟨(R u7 Z286 7),(R (R Z2880 u64 64) u184 184),(R u7 Z286 7),(R u7 Z286 7)⟩,⟨Z945,Z3934,Z945,Z945⟩,Z1576,Z2280⟩,⟨⟨Z472,Z3168,Z472,Z472⟩,⟨(R u70 Z1093 70),Z4007,(R u70 Z1093 70),(R u70 Z1093 70)⟩,(R Z1771 u51 51),Z2385⟩,⟨⟨Z609,Z3355,Z609,Z609⟩,⟨(R (R Z1295 u58 58) u154 154),Z4080,(R (R Z1295 u58 58) u154 154),(R (R Z1295 u58 58) u154 154)⟩,(R u6 Z1920 6),Z2487⟩,⟨⟨(R u32 Z755 32),Z3665,(R u32 Z755 32),(R u32 Z755 32)⟩,(R Z1449 u157 157),(R u57 Z2070 57),Z2699⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p2471393 ok2471393)
