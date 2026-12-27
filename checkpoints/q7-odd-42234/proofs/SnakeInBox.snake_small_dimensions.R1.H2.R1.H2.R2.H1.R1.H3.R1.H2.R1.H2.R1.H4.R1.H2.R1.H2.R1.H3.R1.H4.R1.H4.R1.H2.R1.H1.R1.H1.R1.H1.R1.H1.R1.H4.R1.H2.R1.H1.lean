import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H3_R1_H4_R1_H4_R1_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1_H4_R1_H2_R1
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
private def s2470466 : Store4 := (node (node (node (node (node (node (lf 155653) (lf 3359031) (lf 155653) (lf 155653)) (node (lf 6715398561535624495238) (lf 12080070708) (lf 6715398561535624495238) (lf 6715398561535624495238)) (lf 7121298999747529801888) (lf 13134568226422340206660)) (node (node (lf 1302673) (lf 3211615) (lf 1302673) (lf 1302673)) (node (lf 7449468967) (lf 15435874394) (lf 7449468967) (lf 7449468967)) (lf 114912455614661) (lf 132506789388457)) (node (node (lf 2214797333) (lf 1089553) (lf 2214797333) (lf 2214797333)) (lf 1499191) (lf 62128917192777) (lf 13577312605488242360368)) (node (node (lf 123708011454621) (lf 1032199) (lf 123708011454621) (lf 123708011454621)) (lf 1548349) (lf 12765570287405265141786) (lf 3416479))) (node (node (node (lf 873787397950718084) (lf 3277119) (lf 873787397950718084) (lf 873787397950718084)) (node (lf 97318121824421) (lf 12214550582) (lf 97318121824421) (lf 97318121824421)) (lf 13624713411) (lf 61029942616103)) (node (node (lf 1712273) (lf 3408231) (lf 1712273) (lf 1712273)) (node (lf 62126769446959) (lf 131956831289446) (lf 62126769446959) (lf 62126769446959)) (lf 5436448843) (lf 130857723052202)) (node (node (lf 1946378261) (lf 14227767301) (lf 1946378261) (lf 1946378261)) (lf 104465886920854) (lf 5704933395) (lf 9445818464106941382832)) (node (node (lf 1351717) (lf 14227767313) (lf 1351717) (lf 1351717)) (lf 95507501207548606221221916) (lf 68725718556701) (lf 3293455))) (node (node (node (lf 1368199) (lf 3227975) (lf 1368199) (lf 1368199)) (node (lf 11745452195) (lf 16643981370) (lf 11745452195) (lf 11745452195)) (lf 117111747289283) (lf 62129454243941)) (node (node (lf 46730922074131) (lf 3391859) (lf 46730922074131) (lf 46730922074131)) (lf 132504104607913) (lf 15906513101) (lf 132507057823949)) (node (node (lf 1302559) (lf 1032197) (lf 1302559) (lf 1302559)) (lf 66524279119913) (lf 14295793812) (lf 68726792364093)) (node (node (lf 125906229436579) (lf 1032209) (lf 125906229436579) (lf 125906229436579)) (lf 69823350956063) (lf 123160269275294) (lf 3277083))) (node (node (node (lf 1417361) (lf 3277139) (lf 1417361) (lf 1417361)) (node (lf 11879686309) (lf 125357748158536) (lf 11879686309) (lf 11879686309)) (lf 127007083520195) (lf 66528037642313)) (node (node (lf 954848892909928580) (lf 3416479) (lf 954848892909928580) (lf 954848892909928580)) (lf 33538661834789) (lf 100949364644900102929465414) (lf 132507192058063)) (node (node (lf 14966579355) (lf 13422362631) (lf 14966579355) (lf 14966579355)) (lf 136901614280873) (lf 6510157849) (lf 141303956119745)) (node (node (lf 56628003266595) (lf 1032216) (lf 56628003266595) (lf 56628003266595)) (lf 105015575691422) (lf 1153045214564942032) (lf 3424553)))) (node (node (node (node (lf 548883) (lf 3522871) (lf 548883) (lf 548883)) (node (lf 26940786663461) (lf 12080332852) (lf 26940786663461) (lf 26940786663461)) (lf 9445602264933327044768) (lf 13134568226422339960868)) (node (node (lf 1433759) (lf 3440993) (lf 1433759) (lf 1433759)) (node (lf 12819243183) (lf 1032282) (lf 12819243183) (lf 12819243183)) (lf 1044945627757707400) (lf 136905372803273)) (node (node (lf 1269787) (lf 11274616837) (lf 1269787) (lf 1269787)) (lf 93694038668630720082395158) (lf 132505178595529) (lf 132507192107185)) (node (node (lf 2617548835) (lf 11274616849) (lf 2617548835) (lf 2617548835)) (lf 33539064504365) (lf 53332555816989) (lf 3383707))) (node (node (node (lf 303109) (lf 3375425) (lf 303109) (lf 303109)) (node (lf 6789194545579406164104) (lf 131953610063926) (lf 6789194545579406164104) (lf 6789194545579406164104)) (lf 42336097181763) (lf 13208337187768711561254)) (node (node (lf 3422724115) (lf 3309933) (lf 3422724115) (lf 3422724115)) (node (lf 62126769446953) (lf 136355548954736) (lf 62126769446953) (lf 62126769446953)) (lf 5436448837) (lf 62129722662957)) (node (node (lf 4093911069) (lf 15033171973) (lf 4093911069) (lf 4093911069)) (lf 31339772813337) (lf 1744981) (lf 679987)) (node (node (lf 29140078370853) (lf 15033171985) (lf 29140078370853) (lf 29140078370853)) (lf 105565801316524) (lf 123160135041180) (lf 3178773))) (node (node (node (lf 756683911430455428) (lf 3457353) (lf 756683911430455428) (lf 756683911430455428)) (node (lf 4094009387) (lf 116561118134336) (lf 4094009387) (lf 4094009387)) (lf 125908377215173) (lf 66528037642343)) (node (node (lf 29139004497941) (lf 3252619) (lf 29139004497941) (lf 29139004497941)) (lf 8855301943827497287824) (lf 8707854109071898132676) (lf 69826572574823)) (node (node (lf 6375612447) (lf 1187975) (lf 6375612447) (lf 6375612447)) (lf 66524816023577) (lf 1818822) (lf 1711436585126035516)) (node (node (lf 125906229502117) (lf 12214255640) (lf 125906229502117) (lf 125906229502117)) (lf 69823216705583) (lf 6510338129) (lf 3277089))) (node (node (node (lf 1679533) (lf 3178841) (lf 1679533) (lf 1679533)) (node (lf 15906218149) (lf 13422788680) (lf 15906218149) (lf 15906218149)) (lf 13893165251) (lf 132506789404901)) (node (node (lf 10256524826167014998022) (lf 3539325) (lf 10256524826167014998022) (lf 10256524826167014998022)) (lf 11363446580124630417428) (lf 16040730831) (lf 1080995317645164718)) (node (node (lf 1318945) (lf 737287) (lf 1318945) (lf 1318945)) (lf 1116994424628740264) (lf 1549291054011318296) (lf 141303889002688)) (node (node (lf 88859811084653856798556166) (lf 105564391079976) (lf 88859811084653856798556166) (lf 88859811084653856798556166)) (lf 11806208975238511067168) (lf 1153045214564843680) (lf 3195179)))) (node (node (node (node (lf 1335429) (lf 3440955) (lf 1335429) (lf 1335429)) (node (lf 57727649128485) (lf 131953475846196) (lf 57727649128485) (lf 57727649128485)) (lf 5033730115) (lf 130307497435301)) (node (node (lf 1187857) (lf 3228003) (lf 1187857) (lf 1187857)) (node (lf 16040452267) (lf 136354475212896) (lf 16040452267) (lf 16040452267)) (lf 50033081278531) (lf 9150666052579048063176)) (node (node (lf 50031738740763) (lf 12214255621) (lf 50031738740763) (lf 50031738740763)) (lf 11437260579666835849238) (lf 132506252353741) (lf 132507191877809)) (node (node (lf 3422871587) (lf 12214255633) (lf 3422871587) (lf 3422871587)) (lf 68723570860061) (lf 68725718605901) (lf 3244301))) (node (node (node (lf 1351813) (lf 3522881) (lf 1351813) (lf 1351813)) (node (lf 8560118009301034123400) (lf 12885426234) (lf 8560118009301034123400) (lf 8560118009301034123400)) (lf 55530505183301) (lf 128108608413863)) (node (node (lf 5570224147) (lf 3342703) (lf 5570224147) (lf 5570224147)) (node (lf 91882494649641645356941328) (lf 16644030584) (lf 91882494649641645356941328) (lf 91882494649641645356941328)) (lf 7315497029) (lf 68726792429613)) (node (node (lf 6241624093) (lf 15435874309) (lf 6241624093) (lf 6241624093)) (lf 66524816023607) (lf 46734814781461) (lf 206716307046456)) (node (node (lf 88253503491431971867082756) (lf 15435874321) (lf 88253503491431971867082756) (lf 88253503491431971867082756)) (lf 1564735) (lf 53332690034719) (lf 3293461))) (node (node (node (lf 630801) (lf 3342667) (lf 630801) (lf 630801)) (node (lf 7315267629) (lf 126456722931776) (lf 7315267629) (lf 7315267629)) (lf 8412670172895966150788) (lf 66527500754985)) (node (node (lf 83417800140907063963435012) (lf 3449251) (lf 83417800140907063963435012) (lf 83417800140907063963435012)) (lf 3557187619) (lf 6376005711) (lf 69826572574767)) (node (node (lf 4228112407) (lf 11275395112) (lf 4228112407) (lf 4228112407)) (lf 106115288719541) (lf 14899789974) (lf 210015244632158)) (node (node (lf 8412526040113556504708) (lf 14227767320) (lf 8412526040113556504708) (lf 8412526040113556504708)) (lf 96111964126363120197550110) (lf 123710025212113) (lf 3227941))) (node (node (node (lf 647185) (lf 3359067) (lf 647185) (lf 647185)) (node (lf 3288719403) (lf 125358553464916) (lf 3288719403) (lf 3288719403)) (lf 1646665) (lf 136905372803303)) (node (node (lf 12282159251) (lf 3441023) (lf 12282159251) (lf 12282159251)) (lf 103916265447573) (lf 14966972615) (lf 62129856946225)) (node (node (lf 35736342732825) (lf 15435874311) (lf 35736342732825) (lf 35736342732825)) (lf 34638710399003) (lf 52233044189267) (lf 3195139)) (node (node (lf 127004935774371) (lf 123156577386536) (lf 127004935774371) (lf 127004935774371)) (lf 141300197744829) (lf 6778806307) (lf 3211569)))) (node (node (node (node (lf 1597575) (lf 3277117) (lf 1597575) (lf 1597575)) (node (lf 89464347790445215167578120) (lf 12214288438) (lf 89464347790445215167578120) (lf 89464347790445215167578120)) (lf 6644359235) (lf 129757741613220)) (node (node (lf 663569) (lf 3424613) (lf 663569) (lf 663569)) (node (lf 8781505959783715651750) (lf 131956697071716) (lf 8781505959783715651750) (lf 8781505959783715651750)) (lf 13758980291) (lf 9150666052578913616040)) (node (node (lf 87421711769747) (lf 12885426181) (lf 87421711769747) (lf 87421711769747)) (lf 104465954168998) (lf 8855446076609906966672) (lf 9445818464107210014928)) (node (node (lf 11208532131) (lf 12885426193) (lf 11208532131) (lf 11208532131)) (lf 68723839311917) (lf 53332555767837) (lf 3162383))) (node (node (node (lf 319495) (lf 3195205) (lf 319495) (lf 319495)) (node (lf 1342097980676988962) (lf 15033172026) (lf 1342097980676988962) (lf 1342097980676988962)) (lf 97926681079912863791333380) (lf 1071984270166769830)) (node (node (lf 10134659219) (lf 3457393) (lf 10134659219) (lf 10134659219)) (lf 132504104607919) (lf 13758980293) (lf 16175177933)) (node (node (lf 14832378013) (lf 16643981317) (lf 14832378013) (lf 14832378013)) (lf 35737953542185) (lf 12544200348022960848916) (lf 17181909176)) (node (node (lf 99517145063587) (lf 16643981329) (lf 99517145063587) (lf 99517145063587)) (lf 35738356211759) (lf 69825364451359) (lf 3490073))) (node (node (node (lf 630813) (lf 3457359) (lf 630813) (lf 630813)) (node (lf 11879686315) (lf 12885934144) (lf 11879686315) (lf 11879686315)) (lf 56630151028807) (lf 62129454227497)) (node (node (lf 117108525670547) (lf 3187075) (lf 117108525670547) (lf 117108525670547)) (lf 3691405331) (lf 7449731147) (lf 13503584176538181550126)) (node (node (lf 10805829783) (lf 475143) (lf 10805829783) (lf 10805829783)) (lf 136902151184567) (lf 8120868937) (lf 1720444884026638398)) (node (node (lf 56627600613411) (lf 15435874328) (lf 56627600613411) (lf 56627600613411)) (lf 106115691372703) (lf 123710025113761) (lf 3227943))) (node (node (node (lf 385055) (lf 3178845) (lf 385055) (lf 385055)) (node (lf 3154468903) (lf 14228095060) (lf 3154468903) (lf 3154468903)) (lf 44535120453641) (lf 136904835915945)) (node (node (lf 13745439023113) (lf 57349) (lf 13745439023113) (lf 13745439023113)) (lf 103366442524820) (lf 62127843434569) (lf 13577312605488510992464)) (node (node (lf 87046200935750735069642768) (lf 16643981319) (lf 87046200935750735069642768) (lf 87046200935750735069642768)) (lf 11584834534455804051482) (lf 12765570287955625001034) (lf 3260675)) (node (node (lf 100617059360931) (lf 136350717116456) (lf 100617059360931) (lf 100617059360931)) (lf 141300197728441) (lf 1876069) (lf 3391797))))) (node (node (node (node (node (lf 286725) (lf 3408183) (lf 286725) (lf 286725)) (node (lf 8486285992611741450374) (lf 105565196386356) (lf 8486285992611741450374) (lf 8486285992611741450374)) (lf 9445602264933595545776) (lf 13134568226422340206628)) (node (node (lf 1433745) (lf 3318163) (lf 1433745) (lf 1433745)) (node (lf 7449600047) (lf 16107044954) (lf 7449600047) (lf 7449600047)) (lf 128106595147973) (lf 136904835899593)) (node (node (lf 1677893641) (lf 1187973) (lf 1677893641) (lf 1677893641)) (lf 34638307680295) (lf 101553310987325458780586000) (lf 13577312604388730732592)) (node (node (lf 864779649745649808) (lf 1106046) (lf 864779649745649808) (lf 864779649745649808)) (lf 35738222026805) (lf 1810525) (lf 3449251))) (node (node (node (lf 1089541) (lf 3309887) (lf 1089541) (lf 1089541)) (node (lf 101716168335525) (lf 123157516910646) (lf 101716168335525) (lf 101716168335525)) (lf 13624729795) (lf 61029808365607)) (node (node (lf 1204243) (lf 3424615) (lf 1204243) (lf 1204243)) (node (lf 35737416605737) (lf 136354877866086) (lf 35737416605737) (lf 35737416605737)) (lf 5167996997) (lf 1941613)) (node (node (lf 4093878299) (lf 14228168788) (lf 4093878299) (lf 4093878299)) (lf 1515577) (lf 6107586627) (lf 9445818463007429755056)) (node (node (lf 29139809902627) (lf 14228267092) (lf 29139809902627) (lf 29139809902627)) (lf 95509714830349899919622172) (lf 105180088500219139439820828) (lf 3326223))) (node (node (node (lf 1630343) (lf 3342663) (lf 1630343) (lf 1630343)) (node (lf 95669055742114) (lf 1015866) (lf 95669055742114) (lf 95669055742114)) (lf 125908377182403) (lf 66527500755045)) (node (node (lf 29139004465171) (lf 3424627) (lf 29139004465171) (lf 29139004465171)) (lf 7084346957107568115856) (lf 14832738501) (lf 132507057823917)) (node (node (lf 2214846491) (lf 1089662) (lf 2214846491) (lf 2214846491)) (lf 66524279119897) (lf 120960574849172) (lf 208915598770268)) (node (node (lf 99517413531813) (lf 1187966) (lf 99517413531813) (lf 99517413531813)) (lf 34638576148527) (lf 1843297) (lf 3522845))) (node (node (node (lf 1679505) (lf 3375445) (lf 1679505) (lf 1679505)) (node (lf 12685025453) (lf 126457259802696) (lf 12685025453) (lf 12685025453)) (lf 13893181639) (lf 66528037642281)) (node (node (lf 1237015) (lf 3441021) (lf 1237015) (lf 1237015)) (lf 33538930286629) (lf 14027448523) (lf 132507192058031)) (node (node (lf 12819095703) (lf 13422878792) (lf 12819095703) (lf 12819095703)) (lf 136902151184553) (lf 8120967193) (lf 141303419248833)) (node (node (lf 56628540137507) (lf 98967321215016) (lf 56628540137507) (lf 56628540137507)) (lf 1581121) (lf 1013431976714698912) (lf 3457321)))) (node (node (node (node (lf 548899) (lf 3211577) (lf 548899) (lf 548899)) (node (lf 31338833174565) (lf 123157382692916) (lf 31338833174565) (lf 31338833174565)) (lf 9445602263833815416992) (lf 130307766132933)) (node (node (lf 1695903) (lf 3490145) (lf 1695903) (lf 1695903)) (node (lf 16040468655) (lf 125359358771296) (lf 16040468655) (lf 16040468655)) (lf 1044949476249747592) (lf 136905372803241)) (node (node (lf 32437673631771) (lf 11275378728) (lf 32437673631771) (lf 32437673631771)) (lf 11437260579666835947558) (lf 132506252353743) (lf 132507192074449)) (node (node (lf 2885984291) (lf 11275477032) (lf 2885984291) (lf 2885984291)) (lf 33539064504349) (lf 51133398294605) (lf 3227913))) (node (node (node (lf 565253) (lf 3408193) (lf 565253) (lf 565253)) (node (lf 8560118009301034123428) (lf 136351656640566) (lf 8560118009301034123428) (lf 8560118009301034123428)) (lf 55530236715075) (lf 13208364209916567142438)) (node (node (lf 5570207763) (lf 3342701) (lf 5570207763) (lf 5570207763)) (node (lf 91880723694654925561987088) (lf 16107143280) (lf 91880723694654925561987088) (lf 91880723694654925561987088)) (lf 6241787981) (lf 68727060930637)) (node (node (lf 6241394717) (lf 15033475168) (lf 6241394717) (lf 6241394717)) (lf 66524279136309) (lf 5704933445) (lf 203416228479026)) (node (node (lf 55528357437477) (lf 15033573472) (lf 55528357437477) (lf 55528357437477)) (lf 105565801316508) (lf 121510263619740) (lf 3195157))) (node (node (node (lf 900799099506311300) (lf 3162443) (lf 900799099506311300) (lf 900799099506311300)) (node (lf 7315234859) (lf 12885639232) (lf 7315234859) (lf 7315234859)) (lf 125908377247941) (lf 62129454243913)) (node (node (lf 46731190542357) (lf 3375481) (lf 46731190542357) (lf 46731190542357)) (lf 8855301943827363070096) (lf 1695823) (lf 62129856897103)) (node (node (lf 2080595991) (lf 196615) (lf 2080595991) (lf 2080595991)) (lf 66524279021593) (lf 1818774) (lf 1711436585126035516)) (node (node (lf 6641602578041397330052) (lf 475160) (lf 6641602578041397330052) (lf 6641602578041397330052)) (lf 69823216705567) (lf 6510338081) (lf 3359011))) (node (node (node (lf 918828892453732484) (lf 3227993) (lf 918828892453732484) (lf 918828892453732484)) (node (lf 15906349229) (lf 13422805064) (lf 15906349229) (lf 15906349229)) (lf 15503777987) (lf 136904835916005)) (node (node (lf 10256632915856606773254) (lf 3359103) (lf 10256632915856606773254) (lf 10256632915856606773254)) (lf 11363464594523139899412) (lf 13893198023) (lf 1974385)) (node (node (lf 35736342749209) (lf 1106010) (lf 35736342749209) (lf 35736342749209)) (lf 1116998273120780456) (lf 1549304248150851608) (lf 141303352131776)) (node (node (lf 88859811120685952352403462) (lf 109962437656616) (lf 88859811120685952352403462) (lf 88859811120685952352403462)) (lf 11806208974138999439392) (lf 1153045214430625952) (lf 3244331)))) (node (node (node (node (lf 1597573) (lf 3522875) (lf 1597573) (lf 1597573)) (node (lf 57728185999397) (lf 136351522422836) (lf 57728185999397) (lf 57728185999397)) (lf 6644342851) (lf 129757943210180)) (node (node (lf 139273) (lf 3260771) (lf 139273) (lf 139273)) (node (lf 12819226791) (lf 15033401440) (lf 12819226791) (lf 12819226791)) (lf 1486230763086635074) (lf 8855486620552901755048)) (node (node (lf 50031738707987) (lf 12214902838) (lf 50031738707987) (lf 50031738707987)) (lf 11437260579116744491030) (lf 132506252353737) (lf 141303419347153)) (node (node (lf 6644097059) (lf 12215001142) (lf 6644097059) (lf 6644097059)) (lf 35738221977645) (lf 68725718605853) (lf 3260685))) (node (node (node (lf 1613957) (lf 3547567) (lf 1613957) (lf 1613957)) (node (lf 8560118009301034107016) (lf 13422362682) (lf 8560118009301034107016) (lf 8560118009301034107016)) (lf 55531042054213) (lf 131407143297191)) (node (node (lf 3422773267) (lf 3375473) (lf 3422773267) (lf 3422773267)) (node (lf 132503030849709) (lf 1032316) (lf 132503030849709) (lf 132503030849709)) (lf 7315628109) (lf 13429734148748914294828)) (node (node (lf 85837127663781805736280084) (lf 15436128358) (lf 85837127663781805736280084) (lf 85837127663781805736280084)) (lf 31339772715033) (lf 6241820741) (lf 141303956185273)) (node (node (lf 88255274378863047984037892) (lf 15436226662) (lf 88255274378863047984037892) (lf 88255274378863047984037892)) (lf 35738356244535) (lf 69825498701903) (lf 3162391))) (node (node (node (lf 368645) (lf 3457357) (lf 368645) (lf 368645)) (node (lf 4094009381) (lf 131954281152576) (lf 4094009381) (lf 4094009381)) (lf 1630279) (lf 57731273269289)) (node (node (lf 83418980732527781374738436) (lf 3473785) (lf 83418980732527781374738436) (lf 83418980732527781374738436)) (lf 3557187603) (lf 7449747535) (lf 69826438291535)) (node (node (lf 6375596055) (lf 12080021511) (lf 6375596055) (lf 6375596055)) (lf 101717107974313) (lf 6510256201) (lf 210015244632126)) (node (node (lf 8412526040113757855876) (lf 737304) (lf 8412526040113757855876) (lf 8412526040113757855876)) (lf 96114251527134608856891438) (lf 141302345490653) (lf 3309861))) (node (node (node (lf 253959) (lf 3391835) (lf 253959) (lf 253959)) (node (lf 3288719399) (lf 126458065109076) (lf 3288719399) (lf 3288719399)) (lf 44535120453701) (lf 132506789404873)) (node (node (lf 12282224791) (lf 3473791) (lf 12282224791) (lf 12282224791)) (lf 101716973625493) (lf 16040714439) (lf 62129856913489)) (node (node (lf 53328528777241) (lf 15436144742) (lf 53328528777241) (lf 53328528777241)) (lf 33539064487963) (lf 52233044189211) (lf 3219847)) (node (node (lf 100617059377319) (lf 125355600674856) (lf 100617059377319) (lf 100617059377319)) (lf 106115691323553) (lf 6913024067) (lf 3244337)))) (node (node (node (node (lf 1335443) (lf 3309885) (lf 1335443) (lf 1335443)) (node (lf 89464347826474012186542088) (lf 105565330604086) (lf 89464347826474012186542088) (lf 89464347826474012186542088)) (lf 6644392003) (lf 1062977070777794724)) (node (node (lf 1187977) (lf 3457381) (lf 1187977) (lf 1187977)) (node (lf 1450033) (lf 136354743648356) (lf 1450033) (lf 1450033)) (lf 13893198019) (lf 1958125)) (node (node (lf 10604478619) (lf 12885991488) (lf 10604478619) (lf 10604478619)) (lf 104465954168982) (lf 8855446076609772716176) (lf 9445818464107210014896)) (node (node (lf 11476967587) (lf 12886089792) (lf 11476967587) (lf 11476967587)) (lf 68723839311901) (lf 68725987057741) (lf 3211535))) (node (node (node (lf 581639) (lf 3227973) (lf 581639) (lf 581639)) (node (lf 96218878664867) (lf 15301640250) (lf 96218878664867) (lf 96218878664867)) (lf 112713432342723) (lf 127558852591782)) (node (node (lf 84672462880915) (lf 3482023) (lf 84672462880915) (lf 84672462880915)) (lf 106114751766697) (lf 14832738507) (lf 16175177901)) (node (node (lf 12684861589) (lf 16644087928) (lf 12684861589) (lf 12684861589)) (lf 35737953542169) (lf 121510330671253) (lf 16712007864)) (node (node (lf 125905424130211) (lf 16644186232) (lf 125905424130211) (lf 125905424130211)) (lf 35738356211743) (lf 12913153249393756454942) (lf 3162395))) (node (node (node (lf 630829) (lf 3178833) (lf 630829) (lf 630829)) (node (lf 11611234469) (lf 116561655005256) (lf 11611234469) (lf 11611234469)) (lf 56630151012419) (lf 66527500738633)) (node (node (lf 117110136283283) (lf 3219847) (lf 117110136283283) (lf 117110136283283)) (lf 3959840803) (lf 6375989319) (lf 16175194343)) (node (node (lf 12819112095) (lf 1105978) (lf 12819112095) (lf 12819112095)) (lf 136901614297257) (lf 5704851481) (lf 1720444884026638398)) (node (node (lf 30239724216359) (lf 16107044888) (lf 30239724216359) (lf 30239724216359)) (lf 105565935550638) (lf 141302345490593) (lf 3309863))) (node (node (node (lf 647199) (lf 3195229) (lf 647199) (lf 647199)) (node (lf 4228243499) (lf 14228111444) (lf 4228243499) (lf 4228243499)) (lf 5436416069) (lf 128108608430249)) (node (node (lf 1677910037) (lf 1105925) (lf 1677910037) (lf 1677910037)) (lf 101167217803412) (lf 62128917192783) (lf 13577312605488510992432)) (node (node (lf 106113677910173) (lf 16644104312) (lf 106113677910173) (lf 106113677910173)) (lf 11584834534455803985946) (lf 12765570287955625000986) (lf 3293443)) (node (node (lf 127005338427555) (lf 11275305000) (lf 127005338427555) (lf 127005338427555)) (lf 106115557105825) (lf 59930430972003) (lf 3424565))))) (node (node (node (node (node (lf 286727) (lf 3424567) (lf 286727) (lf 286727)) (node (lf 8486322024707295297670) (lf 109963242962996) (lf 8486322024707295297670) (lf 8486322024707295297670)) (lf 9445602264933595545760) (lf 13134550210374361710628)) (node (node (lf 1695889) (lf 3342687) (lf 1695889) (lf 1695889)) (node (lf 11879702699) (lf 16643981402) (lf 11879702699) (lf 11879702699)) (lf 1044949476249747652) (lf 136904835899561)) (node (node (lf 3825410069) (lf 196613) (lf 3825410069) (lf 3825410069)) (lf 30239992635415) (lf 101553901283135817486237712) (lf 141303419363565)) (node (node (lf 1008894837821505680) (lf 196625) (lf 1008894837821505680) (lf 1008894837821505680)) (lf 35738222026781) (lf 53332555817045) (lf 3482023))) (node (node (node (lf 73733) (lf 3326271) (lf 73733) (lf 73733)) (node (lf 101716705222823) (lf 125356540198966) (lf 101716705222823) (lf 101716705222823)) (lf 111063963566275) (lf 13208364209916567371846)) (node (node (lf 1543675923) (lf 3457383) (lf 1543675923) (lf 1543675923)) (node (lf 62125695672361) (lf 15436054630) (lf 62125695672361) (lf 62125695672361)) (lf 6241755211) (lf 68727060930661)) (node (node (lf 6241361947) (lf 737285) (lf 6241361947) (lf 6241361947)) (lf 35737953558581) (lf 6107586579) (lf 811091)) (node (node (lf 55528088969251) (lf 737297) (lf 55528088969251) (lf 55528088969251)) (lf 106115557138605) (lf 123709890928845) (lf 3391763))) (node (node (node (lf 40134926082057) (lf 3375433) (lf 40134926082057) (lf 40134926082057)) (node (lf 1417261) (lf 1032250) (lf 1417261) (lf 1417261)) (lf 117111747322053) (lf 57731273498697)) (node (node (lf 46731190509587) (lf 3473779) (lf 46731190509587) (lf 46731190509587)) (lf 8855234388183685070992) (lf 15906480325) (lf 1080994217999302828)) (node (node (lf 2214846487) (lf 139271) (lf 2214846487) (lf 2214846487)) (lf 35737953443865) (lf 120960574849172) (lf 208915598770236)) (node (node (lf 125905692598437) (lf 11274616856) (lf 125905692598437) (lf 125905692598437)) (lf 34638576148511) (lf 6510338141) (lf 3490079))) (node (node (node (lf 1417373) (lf 3391829) (lf 1417373) (lf 1417373)) (node (lf 15906250925) (lf 131954818023496) (lf 15906250925) (lf 15906250925)) (lf 127007486189767) (lf 62129453998121)) (node (node (lf 30238247673875) (lf 3473789) (lf 30238247673875) (lf 30238247673875)) (lf 11363464596172608782372) (lf 14027448519) (lf 16040911055)) (node (node (lf 14966579351) (lf 14227767303) (lf 14966579351) (lf 14966579351)) (lf 864792845495992488) (lf 8120770585) (lf 141303889133792)) (node (node (lf 56628540203047) (lf 100066832859176) (lf 56628540203047) (lf 56628540203047)) (lf 11806208975238779568176) (lf 1153045214564941984) (lf 3522857)))) (node (node (node (node (lf 9518817198302440767492) (lf 3359035) (lf 9518817198302440767492) (lf 9518817198302440767492)) (node (lf 31339370061863) (lf 125356405981236) (lf 31339370061863) (lf 31339370061863)) (lf 1597507) (lf 130307766132901)) (node (node (lf 1695919) (lf 3514795) (lf 1695919) (lf 1695919)) (node (lf 11745452199) (lf 126458870415456) (lf 11745452199) (lf 11745452199)) (lf 1044949476249731208) (lf 132506789159081)) (node (node (lf 50029859676187) (lf 12080021509) (lf 50029859676187) (lf 50029859676187)) (lf 11437260579666835947542) (lf 123709085556937) (lf 141303419363537)) (node (node (lf 6644080675) (lf 12080021521) (lf 6644080675) (lf 6644080675)) (lf 68723570860085) (lf 68725718605909) (lf 3178765))) (node (node (node (lf 1122437) (lf 3440961) (lf 1122437) (lf 1122437)) (node (lf 8560081976655523119240) (lf 12214829110) (lf 8560081976655523119240) (lf 8560081976655523119240)) (lf 55530505150531) (lf 131407277777095)) (node (node (lf 1812127763) (lf 3285391) (lf 1812127763) (lf 1812127763)) (node (lf 91882494582086001678942224) (lf 16107159664) (lf 91882494582086001678942224) (lf 91882494582086001678942224)) (lf 7315529805) (lf 68727060930605)) (node (node (lf 4093878293) (lf 15301640197) (lf 4093878293) (lf 4093878293)) (lf 35737953558569) (lf 5704933397) (lf 2039929)) (node (node (lf 55528894308389) (lf 15301640209) (lf 55528894308389) (lf 55528894308389)) (lf 105565801250972) (lf 1826911) (lf 3227925))) (node (node (node (lf 237585) (lf 3195211) (lf 237585) (lf 237585)) (node (lf 3288703013) (lf 123158187999296) (lf 3288703013) (lf 3288703013)) (lf 7822338331541218279556) (lf 62129454243881)) (node (node (lf 46732801155093) (lf 3408249) (lf 46732801155093) (lf 46732801155093)) (lf 3691421747) (lf 5436465227) (lf 62129856897071)) (node (node (lf 4228112411) (lf 1105944) (lf 4228112411) (lf 4228112411)) (lf 94300641436780481776779288) (lf 1622166) (lf 1711436585126035516)) (node (node (lf 8412490009117514285188) (lf 12885426200) (lf 8412490009117514285188) (lf 8412490009117514285188)) (lf 69823216672815) (lf 6510321697) (lf 3178789))) (node (node (node (lf 253969) (lf 3277145) (lf 253969) (lf 253969)) (node (lf 8707709976289488486564) (lf 14227816532) (lf 8707709976289488486564) (lf 8707709976289488486564)) (lf 15503843527) (lf 128108608659657)) (node (node (lf 100615985488019) (lf 3383707) (lf 100615985488019) (lf 100615985488019)) (lf 11363464596172608667668) (lf 14966972619) (lf 62129856946281)) (node (node (lf 53328528793625) (lf 15033171975) (lf 53328528793625) (lf 53328528793625)) (lf 1116998273120764072) (lf 1549304248956157976) (lf 3162371)) (node (node (lf 96218610196643) (lf 116559507521576) (lf 96218610196643) (lf 96218610196643)) (lf 106115691421881) (lf 6913040483) (lf 3309867)))) (node (node (node (node (lf 1204359) (lf 3178813) (lf 1204359) (lf 1204359)) (node (lf 89462576903014139050622984) (lf 12080611380) (lf 89462576903014139050622984) (lf 89462576903014139050622984)) (lf 5033746499) (lf 129757943210148)) (node (node (lf 270353) (lf 3375461) (lf 270353) (lf 270353)) (node (lf 16040452263) (lf 15033417824) (lf 16040452263) (lf 16040452263)) (lf 113813212455107) (lf 9150634525732254580904)) (node (node (lf 10404224882845128286226) (lf 475141) (lf 10404224882845128286226) (lf 10404224882845128286226)) (lf 101717107859607) (lf 8265082710607389065360) (lf 132507057660081)) (node (node (lf 6644129827) (lf 475153) (lf 6644129827) (lf 6644129827)) (lf 35738221977629) (lf 53332555767885) (lf 3293453))) (node (node (node (lf 73735) (lf 3424579) (lf 73735) (lf 73735)) (node (lf 1400875) (lf 14227767354) (lf 1400875) (lf 1400875)) (lf 55531042086981) (lf 130857454854342)) (node (node (lf 5570256915) (lf 3408241) (lf 5570256915) (lf 5570256915)) (lf 106114751783081) (lf 100344827939109294114947140) (lf 13429788193594314162220)) (node (node (lf 10805813397) (lf 16107044869) (lf 10805813397) (lf 10805813397)) (lf 66524279136297) (lf 6241820693) (lf 17181909224)) (node (node (lf 88255274414894044026257412) (lf 16107044881) (lf 88255274414894044026257412) (lf 88255274414894044026257412)) (lf 35738356244511) (lf 69825498701855) (lf 3227927))) (node (node (node (lf 630789) (lf 3490125) (lf 630789) (lf 630789)) (node (lf 7315234853) (lf 136352327729216) (lf 7315234853) (lf 7315234853)) (lf 43435608825923) (lf 66528037642341)) (node (node (lf 83418980840616371656237060) (lf 3506553) (lf 83418980840616371656237060) (lf 83418980840616371656237060)) (lf 3959873587) (lf 5302214727) (lf 69826438291503)) (node (node (lf 6375858207) (lf 12080701492) (lf 6375858207) (lf 6375858207)) (lf 136901614297269) (lf 8120967253) (lf 210015244501054)) (node (node (lf 1368103) (lf 15033171992) (lf 1368103) (lf 1368103)) (lf 96114251527134608856825886) (lf 123710025212065) (lf 3162407))) (node (node (node (lf 385031) (lf 3440987) (lf 385031) (lf 385031)) (node (lf 4228259887) (lf 131955623329876) (lf 4228259887) (lf 4228259887)) (lf 4899528773) (lf 132506789404841)) (node (node (lf 819742003734659206) (lf 3506559) (lf 819742003734659206) (lf 819742003734659206)) (lf 103915996881045) (lf 16040845519) (lf 62129722695761)) (node (node (lf 53330676293657) (lf 16107044871) (lf 53330676293657) (lf 53330676293657)) (lf 34638576115739) (lf 51133398278171) (lf 3227907)) (node (node (lf 127005338443943) (lf 126455112319016) (lf 127005338443943) (lf 127005338443943)) (lf 141300197744817) (lf 6913024035) (lf 3309873)))) (node (node (node (node (lf 1597587) (lf 3211583) (lf 1597587) (lf 1597587)) (node (lf 89464347826477860678582280) (lf 109963377180726) (lf 89464347826477860678582280) (lf 89464347826477860678582280)) (lf 97322144410151951708749891) (lf 1892455)) (node (node (lf 1319057) (lf 3539301) (lf 1319057) (lf 1319057)) (node (lf 35737416622121) (lf 15301836900) (lf 35737416622121) (lf 35737416622121)) (lf 113263389532354) (lf 1941675)) (node (node (lf 1286173) (lf 13422362629) (lf 1286173) (lf 1286173)) (lf 101167352037526) (lf 6107603027) (lf 8892402629997261095088)) (node (node (lf 11476983971) (lf 13422362641) (lf 11476983971) (lf 11476983971)) (lf 68723570810925) (lf 68725987057693) (lf 3244303))) (node (node (node (lf 1122439) (lf 3162439) (lf 1122439) (lf 1122439)) (node (lf 11745468587) (lf 15435874362) (lf 11745468587) (lf 11745468587)) (lf 117111478853827) (lf 130857387475110)) (node (node (lf 1220629) (lf 3539313) (lf 1220629) (lf 1220629)) (lf 132503030833321) (lf 14027432133) (lf 15906676941)) (node (node (lf 14832345237) (lf 1015813) (lf 14832345237) (lf 14832345237)) (lf 66524816023605) (lf 14765695172) (lf 140754200363192)) (node (node (lf 99517413499043) (lf 1015825) (lf 99517413499043) (lf 99517413499043)) (lf 69823350956087) (lf 15101321423) (lf 3195163))) (node (node (node (lf 9887797121271134814212) (lf 3211601) (lf 9887797121271134814212) (lf 9887797121271134814212)) (node (lf 12684992683) (lf 13422510152) (lf 12684992683) (lf 12684992683)) (lf 12027628456416746422278) (lf 66527500738601)) (node (node (lf 117110136348821) (lf 3375485) (lf 117110136348821) (lf 117110136348821)) (lf 3959840787) (lf 7449731143) (lf 16175194319)) (node (node (lf 14966595743) (lf 12885426183) (lf 14966595743) (lf 14966595743)) (lf 106115288703145) (lf 8120868889) (lf 141303956250849)) (node (node (lf 56628003282983) (lf 16643981336) (lf 56628003282983) (lf 56628003282983)) (lf 105565935550622) (lf 141302345474257) (lf 3375401))) (node (node (node (lf 647215) (lf 3277149) (lf 647215) (lf 647215)) (node (lf 7449468971) (lf 15033172058) (lf 7449468971) (lf 7449468971)) (lf 44535120437257) (lf 136905372803301)) (node (node (lf 2214797335) (lf 1089543) (lf 2214797335) (lf 2214797335)) (lf 103366241058964) (lf 62127843418185) (lf 111225344864161882050265136)) (node (node (lf 123705863954589) (lf 1015815) (lf 123705863954589) (lf 123705863954589)) (lf 11584825526706189451290) (lf 12765570287955624935450) (lf 3326211)) (node (node (lf 127005875298467) (lf 11275321384) (lf 127005875298467) (lf 127005875298467)) (lf 141300197728433) (lf 59930162520101) (lf 3473717))))) (node (node (node (node (node (lf 286739) (lf 3473719) (lf 286739) (lf 286739)) (node (lf 1384489) (lf 116560312827956) (lf 1384489) (lf 1384489)) (lf 9445602264933595480224) (lf 13134568224772871192612)) (node (node (lf 1302663) (lf 3408225) (lf 1302663) (lf 1302663)) (node (lf 11879702695) (lf 1015898) (lf 11879702695) (lf 11879702695)) (lf 936859236700815496) (lf 128108474212521)) (node (node (lf 84626873552489231146975240) (lf 1089560) (lf 84626873552489231146975240) (lf 84626873552489231146975240)) (lf 34638307581975) (lf 123709085573325) (lf 132507192107217)) (node (node (lf 1335331) (lf 1187864) (lf 1335331) (lf 1335331)) (lf 68723839311931) (lf 68725987057755) (lf 3547567))) (node (node (node (lf 172037) (lf 3350935) (lf 172037) (lf 172037)) (node (lf 128104984289417) (lf 126456051843126) (lf 128104984289417) (lf 128104984289417)) (lf 1613893) (lf 13208364209916567371814)) (node (node (lf 1812111379) (lf 3539303) (lf 1812111379) (lf 1812111379)) (node (lf 62126769446957) (lf 15436071014) (lf 62126769446957) (lf 62126769446957)) (lf 7315497035) (lf 62129722662989)) (node (node (lf 2214830101) (lf 1089626) (lf 2214830101) (lf 2214830101)) (lf 31339772813353) (lf 12470404363979179180050) (lf 811059)) (node (node (lf 55528894275619) (lf 1187930) (lf 55528894275619) (lf 55528894275619)) (lf 106115557138589) (lf 123709890928797) (lf 3490067))) (node (node (node (lf 79791760533807327459983364) (lf 3424585) (lf 79791760533807327459983364) (lf 79791760533807327459983364)) (node (lf 3020251173) (lf 109964048269376) (lf 3020251173) (lf 3020251173)) (lf 125907840344261) (lf 57731273498665)) (node (node (lf 46732801122323) (lf 3539315) (lf 46732801122323) (lf 46732801122323)) (lf 8855301943827497320592) (lf 15906611405) (lf 1957999)) (node (node (lf 4228128799) (lf 1187847) (lf 4228128799) (lf 4228128799)) (lf 66524816023593) (lf 14966907031) (lf 208915598639164)) (node (node (lf 125906229469349) (lf 12080021528) (lf 125906229469349) (lf 125906229469349)) (lf 69823216705591) (lf 53332690051153) (lf 3211553))) (node (node (node (lf 1679517) (lf 3424597) (lf 1679517) (lf 1679517)) (node (lf 12684992677) (lf 136352864600136) (lf 12684992677) (lf 12684992677)) (lf 15503794375) (lf 66527500509225)) (node (node (lf 30238650343447) (lf 3506557) (lf 30238650343447) (lf 30238650343447)) (lf 11363464596172608782356) (lf 14966989007) (lf 16040911023)) (node (node (lf 14966841503) (lf 14228185172) (lf 14966841503) (lf 14966841503)) (lf 1116998273120780468) (lf 1549304248956256328) (lf 141303889133760)) (node (node (lf 88858040197222780681601030) (lf 11274764328) (lf 88858040197222780681601030) (lf 88858040197222780681601030)) (lf 11806208975238779568160) (lf 9445746397716005126304) (lf 3162411)))) (node (node (node (node (lf 1204357) (lf 3391803) (lf 1204357) (lf 1204357)) (node (lf 31339370061861) (lf 126455917625396) (lf 31339370061861) (lf 31339370061861)) (lf 4765294659) (lf 128108474179749)) (node (node (lf 927837191354318982) (lf 3162467) (lf 927837191354318982) (lf 927837191354318982)) (node (lf 12819226795) (lf 131956428636256) (lf 12819226795) (lf 12819226795)) (lf 50032947060803) (lf 136904835670185)) (node (node (lf 50031738724379) (lf 12080685108) (lf 50031738724379) (lf 50031738724379)) (lf 11437233557518980268054) (lf 132505178579145) (lf 141303419363505)) (node (node (lf 2886000675) (lf 12080783412) (lf 2886000675) (lf 2886000675)) (lf 68723570860077) (lf 51133398294557) (lf 3195149))) (node (node (node (lf 1220741) (lf 3473729) (lf 1220741) (lf 1220741)) (node (lf 8560118005452542083208) (lf 12214845494) (lf 8560118005452542083208) (lf 8560118005452542083208)) (lf 55531042021443) (lf 131407277777063)) (node (node (lf 3422740499) (lf 3309935) (lf 3422740499) (lf 3422740499)) (node (lf 91882494649641645491191824) (lf 16644014200) (lf 91882494649641645491191824) (lf 91882494649641645491191824)) (lf 6241755205) (lf 68726792429645)) (node (node (lf 6241361941) (lf 15301910628) (lf 6241361941) (lf 6241361941)) (lf 35737953558553) (lf 51132995624981) (lf 8121032761)) (node (node (lf 55528894341157) (lf 15302008932) (lf 55528894341157) (lf 55528894341157)) (lf 103915929829532) (lf 69825498701915) (lf 3277077))) (node (node (node (lf 368657) (lf 3244363) (lf 368657) (lf 368657)) (node (lf 4094042157) (lf 125357211287616) (lf 4094042157) (lf 4094042157)) (lf 8412634141899923931268) (lf 66527500755017)) (node (node (lf 46732801187861) (lf 3424633) (lf 46732801187861) (lf 46732801187861)) (lf 3959857203) (lf 5436465223) (lf 69826572574799)) (node (node (lf 6375596059) (lf 11274616839) (lf 6375596059) (lf 6375596059)) (lf 94300641436780481642561560) (lf 14899789974) (lf 69826438225983)) (node (node (lf 8412526037914533249156) (lf 13422362648) (lf 8412526037914533249156) (lf 8412526037914533249156)) (lf 69823216672799) (lf 12986944728738600452128) (lf 3195173))) (node (node (node (lf 385041) (lf 3293529) (lf 385041) (lf 385041)) (node (lf 1433647) (lf 123159530176596) (lf 1433647) (lf 1433647)) (lf 8486430125394151096454) (lf 128108608659625)) (node (node (lf 10671546515) (lf 3408255) (lf 10671546515) (lf 10671546515)) (lf 103916265447589) (lf 16040714443) (lf 62129856946257)) (node (node (lf 53330676293663) (lf 15301640199) (lf 53330676293663) (lf 53330676293663)) (lf 34638710399019) (lf 12691900407449651839000) (lf 3187075)) (node (node (lf 100616656707747) (lf 11275026472) (lf 100616656707747) (lf 100616656707747)) (lf 106115691421857) (lf 6778806339) (lf 3178801)))) (node (node (node (node (lf 1335431) (lf 3195197) (lf 1335431) (lf 1335431)) (node (lf 89464347826477860678582308) (lf 12080627764) (lf 89464347826477860678582308) (lf 89464347826477860678582308)) (lf 5570617411) (lf 127558718357668)) (node (node (lf 401425) (lf 3391845) (lf 401425) (lf 401425)) (node (lf 16040583343) (lf 126459138850916) (lf 16040583343) (lf 16040583343)) (lf 13893214411) (lf 9150666052579047833768)) (node (node (lf 10404368998033204142098) (lf 1089594) (lf 10404368998033204142098) (lf 10404368998033204142098)) (lf 105015642742935) (lf 8855378520966094717072) (lf 141303419314385)) (node (node (lf 87650737709102135901454371) (lf 1187898) (lf 87650737709102135901454371) (lf 87650737709102135901454371)) (lf 68723839311925) (lf 68725987057749) (lf 3326221))) (node (node (node (lf 188423) (lf 3490115) (lf 188423) (lf 188423)) (node (lf 32438613270563) (lf 737338) (lf 32438613270563) (lf 32438613270563)) (lf 97926090784102505085681668) (lf 130857454854310)) (node (node (lf 82814444134824463330082835) (lf 3441009) (lf 82814444134824463330082835) (lf 82814444134824463330082835)) (lf 132503030849705) (lf 14027432139) (lf 16175177957)) (node (node (lf 12684894365) (lf 16107217008) (lf 12684894365) (lf 12684894365)) (lf 66524279136281) (lf 5704818709) (lf 140754200363192)) (node (node (lf 95119098552483) (lf 16107315312) (lf 95119098552483) (lf 95119098552483)) (lf 69823350956091) (lf 69825364451407) (lf 3424537))) (node (node (node (lf 368669) (lf 3359055) (lf 368669) (lf 368669)) (node (lf 7315365933) (lf 12885917760) (lf 7315365933) (lf 7315365933)) (lf 56629748359235) (lf 62129454227529)) (node (node (lf 99516339626131) (lf 3539321) (lf 99516339626131) (lf 99516339626131)) (lf 3691405347) (lf 6375989323) (lf 13503521126143398363182)) (node (node (lf 86441664369572614550798358) (lf 12214255623) (lf 86441664369572614550798358) (lf 86441664369572614550798358)) (lf 106115288719529) (lf 6510256153) (lf 1720444884026638398)) (node (node (lf 30239321546787) (lf 15301640216) (lf 30239321546787) (lf 30239321546787)) (lf 106115691372719) (lf 141302345490641) (lf 3211559))) (node (node (node (lf 647175) (lf 3490139) (lf 647175) (lf 647175)) (node (lf 7449485359) (lf 136353669906516) (lf 7449485359) (lf 7449485359)) (lf 5436416071) (lf 136904835915977)) (node (node (lf 18143619768341) (lf 3539327) (lf 18143619768341) (lf 18143619768341)) (lf 103366442524836) (lf 1712209) (lf 62129722499121)) (node (node (lf 87045020344130017658339344) (lf 16107233392) (lf 87045020344130017658339344) (lf 87045020344130017658339344)) (lf 11584834534455804051498) (lf 52232909905947) (lf 3252619)) (node (node (lf 127005875314855) (lf 131952670539816) (lf 127005875314855) (lf 127005875314855)) (lf 106115557171361) (lf 13060754226330580041762) (lf 3375413)))) (node (node (node (node (lf 1597603) (lf 3244351) (lf 1597603) (lf 1597603)) (node (lf 89464347826477860678565896) (lf 116560447045686) (lf 89464347826477860678565896) (lf 89464347826477860678565896)) (lf 13356277955) (lf 61029942616163)) (node (node (lf 1450129) (lf 3359079) (lf 1450129) (lf 1450129)) (node (lf 62125695688745) (lf 15301853284) (lf 62125695688745) (lf 62125695688745)) (lf 1679437) (lf 16040681643)) (node (node (lf 2214830107) (lf 13422862408) (lf 2214830107) (lf 2214830107)) (lf 855785096552431766) (lf 5704933443) (lf 9445818464107209818288)) (node (node (lf 93469629776035) (lf 13422960712) (lf 93469629776035) (lf 93469629776035)) (lf 68723570810909) (lf 68725718556749) (lf 3260687))) (node (node (node (lf 1237127) (lf 3211591) (lf 1237127) (lf 1237127)) (node (lf 11611234467) (lf 16107044922) (lf 11611234467) (lf 11611234467)) (lf 125907571876035) (lf 1908841)) (node (node (lf 29138736029715) (lf 3359091) (lf 29138736029715) (lf 29138736029715)) (lf 132504104607917) (lf 14832771277) (lf 15906676909)) (node (node (lf 14832607389) (lf 1089660) (lf 14832607389) (lf 14832607389)) (lf 31339638497305) (lf 14765695124) (lf 140754200363192)) (node (node (lf 125905692565667) (lf 1187964) (lf 125905692565667) (lf 125905692565667)) (lf 69823350956079) (lf 15101321375) (lf 3244315))) (node (node (node (lf 1286289) (lf 3342673) (lf 1286289) (lf 1286289)) (node (lf 15906218155) (lf 123158724870216) (lf 15906218155) (lf 15906218155)) (lf 13490512067) (lf 57731139051561)) (node (node (lf 810733704834072708) (lf 3391869) (lf 810733704834072708) (lf 810733704834072708)) (lf 1482805) (lf 7449862223) (lf 16175194287)) (node (node (lf 12819095707) (lf 12886007872) (lf 12819095707) (lf 12819095707)) (lf 136902151184565) (lf 8120967241) (lf 141303956250817)) (node (node (lf 56628540153895) (lf 1015832) (lf 56628540153895) (lf 56628540153895)) (lf 105565935485086) (lf 123709890896033) (lf 3408169))) (node (node (node (lf 9961593105864873607174) (lf 3342685) (lf 9961593105864873607174) (lf 9961593105864873607174)) (node (lf 4228243495) (lf 15301640282) (lf 4228243495) (lf 4228243495)) (lf 99135754491495030974873608) (lf 132506789388489)) (node (node (lf 3825410071) (lf 1187845) (lf 3825410071) (lf 3825410071)) (lf 846777897163456660) (lf 62128917192781) (lf 13577312605488510795824)) (node (node (lf 123708011454623) (lf 1106044) (lf 123708011454623) (lf 123708011454623)) (lf 11584834533905444192282) (lf 12765561280206010400794) (lf 3350935)) (node (node (lf 127005875364007) (lf 100067638165556) (lf 127005875364007) (lf 127005875364007)) (lf 141300197728417) (lf 59930430971941) (lf 3522869))))))
set_option maxRecDepth 524288 in
private def p2470466 : Prog := (q (q (q (q (q (ReplayFast.packedGroup 6 0x1b043618b61030201aa560c0e31282158c4948565123a03fc3b189350fcb15345e284670d9224c23f1c305127225045bb893d01c625042b2855d124203fc07e891d0a9a152c23385ad12621d5447587891052232c1f38731072e2b0448643078f0e1f92182c0ff01c60c1448c8b31179224345998911059a2ce418387e30fbe1e043fc8b289673038c07f8b31179224341668bc317812cc63b0875f177624a44a08935123a2cc42a684630a9624c422985ad0d921d4447588f10f121e0c3ee88a3167224445d2862b1796193439d836312112ce61ac8b390e7607545e54b278da61d423f0c8d10fc10c16182891101fe038c593894116ef0edc48a4b2792822c9c4868b9d059e2452593cb1b06aa1cec31f81d5005200945f6890904361f743c488eb16da1d52182cb77176a250407f80e3176e0c145934b7781fe03f40718b77176b0ecc48a4bb197ce1d1a5bbc94116ee24341668b9d8052009c2a585ad17392dde014802517da24245bb8931166224a43ae893505520fa4414882d0f121e0c47587e11762087c332891c96ef23ec47f802317da012448483e303be2ddc494876b0ac2155c48e89210d12152c39d85ad0eaa2ed4323892d0892150424682f317df1c4c30d4b7796ee1d7447589350f120aa441483e897db00ac0148b590c7e1a2c3428679126a24b449886c90bda1d4c4758789112a18125f5c02b00522d125f4c4490c252f9e56687fa97cb1b245f1c5ed0c492f862f6862897bf17b436486410c4d2f760fb863697b7119c31a4bd9899a124a5ebc293011d2f5633e873497a719c439a4bd186aa1ce25e7cbc710552f3626987508fc700a40128bcd123a15844948b790e7218fc1b187e2979b1cd45e5c029004a18fc34787e297930d7c39c4bc791c21fe25e2c54d0a96119c2d68931174f2e9c3a84b298052009c5948738978725045e189390ac61594494891d03aa23fc47d854d0a9613c423385ad0b7e24c404781df12120ad43aa88eb0f121fdc4658029004e1cc4174863f0c8624345aa892c978700a4013854b0b5a1ce41af8b9d1219225e4708896978300a401287390e6a0d7c1b1863f121a2424166821b06162efe57187dc974b1534233893103be24245d28bbd86c61cea3dcc88d0f712d4e56586c916a52eee2b0856512521d8449c4bb98d121cd25dbc54b0e721cd42d6863f0eaa2ed6014802511d623c43c487830fba201410d830b12120b341b0890c958318fc3218651125a2b044844bb38892185a598c56116612ec65bb875512622ebe2d68bad88ce153a5d5c5a5172f111429e4801900223b44144b278a961ce439a85ad172e2c9a5d2c1d5162e2e925d4c783119d2e9e5a88aca8f7723643dd4b278052009c3ee87f7164d2e96498868f03be24225d1c68f16b12e863aa84df0ea51e6e03f81170f361ef646d87bc964f2e844848361164d2e8631f8029004a077c10f8931055219c449a4b9f8d4a19045874b9d85d22e6e5cb87f6892b12542124b9996a21d525cbc78911d61d525cac2c108111f8e10d89088f0b1f8c1f28785105d2e4e45286289723071c3438614971f234c4528626971b112c0354b8b86aa0c6a5c4c3870e8d2e1e3c287e2970b110429e4b838cf22e061b1873696ff1d1c5bec8cd16f7238446f4b798ec21cd25bbc75d0ea61b2449a4b758b7e152a5b9cae30fed2dc63c088a096df16bc3aa4b6d8b5a152a5b5c35106352d0e5a187e296d30b042054b678d8e18da5b2c38306ed2d8e3c387fe96c323fc47d80230a261d8c39085e90bd61c8c2de85bf0d821b0c047806b052e04fc2034b5f919a23843fc82e896bb0d4c18e4b5b88a61532432c8e110c92d661b0873a96af226c3fe4b5586ba071c1154b538ea62d464658b4f91da23aa5a6cb1311952d2e46788d1116d2d262c38746968f11643124b458bda18125a1c8bb11a52d063b787e704711f6646487d8967f0d6439b4b3d8db618da59dc377101b1e244064b3991fe23ec1ac831f07b20f5c0474b37859e2cd6014802705d12cce1ac873896632474597c4670a992cb633f8b2b88921232594c35f164f0ba44864b258cd61cd2591c35f0ebe1cda590c5bf0bd12c7e233863a90832324420477380fe1e6c3b987e904712c0658087f8963b14744904b1b86aa0c7258cc75d0e692c5e23386770c752c56167838d05c92c4e476889e962310cc3024b0f8bda180a586c2cd11d623c43c487830fee20a440282e707ce03dc1864b0b8c2e185426286c300d52c2630b8615098a1132583c4f3052e023a582c89f11da1f72581c897160323844664aff93aa03345054afd900e229645d88a495f7068430c4af9817a0ba244dc78511352bde0ef830a95eb1a3c39a4af38c7e1cd2578c4270a812bbe05e854095db1e6c575c05d0f1f1dcc3c7476d8eda0032574c00d00ba1db446c878c95cf0c2c572c8cb15c723b44004ae18caa180a56fc84b11b2216a56ec3c70ea52b6e3528ad9872e1d1256bc4670a912b560f181e515a7003403f877111b61e6a568c79b00fd2b3e3a18acd8f06238a565c6490e612b262338ac783ee18ea562c6550e612b0e2248a5e958311240e38616957f283c3248a10957b0cf450d4abb94e6192453a4ab981ba01ac4c38993065e266a55bc32b0662280a55acab515362a8c3208aa8956b2ad454b864915312ad632186551541) (q (ReplayFast.packedGroup 6 0x1b244d9866b0c6e1cec0ea8323062a0c444c94cb78d061e0a65acb510e6131c6638848a996711ac2a44cb191e61c0445cc8bb117131466288626995f19fc5f44cad838e19bc30b4ca9876e1d4a652c67f0e451e763ce807e993b128c249484b8cd2184a3c6c05d0f1a23644258492991b31841864c1f8696307c4c5488b911a222a645c0811292036c07a4aef83422bbc1744c678d46185262ac38d0e8d2cae4cf87838142026c5954781991a1e0c3c0873913751e066468c8b132626fc4e18c550b5a160c64787808f0732346458993137e270c62a85ad0b060c8c3c1878113751e262af899e8f031e044db88cf18ce26ba3c0c0a1013e327431f8731119623343c4878111d6237c3a887430d8e1a8c38f4c9d8142027c64e48cf958a1a944674c6798ce1e244758755078e265a633c0a1013e026c46588dd0e621d0c31f86a30e4626dc3308b2b133d1e0e4c987350c7e319c2a684530f0626bc33e866b0d0a26dc4d9898b0d92077c640c75118ba18aa3c1c783173a32944cd835f131d1e0e31f88eb11e21e243c188dd11461d0c35289b70d1619c44c589b3185f17b46174c678e6a0c8c4c980e3195226bc640868918de26dc4d986a50d921d0c6338cab96262372654c63f0cfa19ac34289b71366262c36481df0ea223c43c1880511460c3c3938626994f02044a480b901e932961668323013e02743aa8b9d0762266c20383630702262c3a381ad194723a45b182e4991b02140408c8c994323ac64fc8ed116532664d98c6f133d323e19b89869917270c4df85ad0b06322c4dd8c8f064631dc4cd8c99013e0274204840b07620e043aa8c95976a1d1a647cc95191e26dc4df8c8b1376270c2d685830142027c398863f1932327639187210d461b1c64dc743176a1d4264ccc8b1376174c641cc831355325664789b7137e270c2d685830142027c0428081119623343c4878111d6237c3a887430d8e1a8c646871e9927233c3984c8f937e322c4dd89c30b5a160c64785d319260c8c64a899b06a20d5c4c7898b0cc6325e39888cd0f02237c3a3838d132d32566448323119623743988c170cc6263c1a9898a9927027c04e8c9311d61e2446e87470702102c4cd8387132d324e04f809d0eaa0ec44cb8409076e266a648c6610e61323e04280810b81322e042808119161ce4646c5d30b81322e4e189bf0b5a160c1ac83551336263c1cb874711ba32263c488eb0eaa321e1db8996990b2dec4434c838ac6261a640c0811292018c48180f5003a02e4227854096b7038c5ad4c7f859a0b9263ec0bd15e131ee2b0898698f3036c17e4c778692261a63ac1ad161d31ce10486fa98e3119c4d94c6f8142026c636c4670cee122a635c557130d31a606682e898cf18fc341868f135e262c2f68c6583be189a5b8c1df0e56189c5b888c098c70c2c630c8f118bf23444024c5d91e2316e46888a298b30d0c4c34c578aba261a62ac06300be16aa629c355131d31460ef898a989f0ec43aa4c4d835a0bb25a2c1ad1689312e154821c98930aa437d4c4796e60c32622c09f01360d6c6064c4386c21cda60fc09f01360c8c19b8c1e96072c0c3014c4183fa18f2418c1fd0c751e1e3c38830987f0b541864acd959a226261ec35505ed30ee28086f8987314043814c37813e026c1ad8232986b1b1c3134c3388621802618c3b3061930be0ef8628985b0e0417b477191b61dc2576caed00fd30ae166830c985303241734c2787060f9a612c33d059e0e0c1724c238cf6267a610c67b0c692b3e3c6805c919f2b3c4674c1f846207dc4c94c1d8cf60d2c4c54c1b8cb61dbe21986008edb1dbc3b64c1987620e042034c17872e1d1a60ac0cd05cd22be03f86d70f42220c4574757876e1d5a1d5c8d910950ea61d580650751304e3a388dd0f1223ac56e4c118702102a607c357181b07dc1184c0b898212f43094c098dc607ec31b4c0786ae0c62602c6650c9a299c2338aa2978b11b45e24c0389861132600c46b17fe18d42a886e30dc203cc0474bff803e11ac31a863b0dc608025fccbf917fe27ac32c8a6097ff199432b89f297fb1b8c3904bf997f22a625fdc63f006200cc48f865f0c2e24ba5fcca650cbe27da5fbcbf714c6197c4fa4bf78c8a191c4f54bf58b5e2a125f9c15902c6101a5d2c4650c691fe65d287f897e316f42f04bed8db618d23ffc8d30e611e8e3ff87a30e612f360fb831c909322ec4244bcb8b7a118c2a74bc58dc218d25e1c1d50c6d2f06191873897772ed43a14bb786461cea5dacb4f11b92e9647087de966f2cdc48a4b9d877a1d525cac2a9043d2dde589889496c32d844984b69800224125b0cbeb12592ce603f83d110431e7c4568820902f236c40b4b31838e1a04594c6b70c292b062688bcc91f70d745ca48f988ce122a40fc35d16d11e8e3c388d68eff01fc3bf87a28fcb0e341bc47e3883e11ba3bbc2cd05d10c161aa873a800303fc18289390ac61594494891d12821f8c48c80010fc903ae360806a800323fc47d80e30a96153427885bf011e09bc233893102a20ec448c800111f22b0448880eb16d60c843da890d03e61ddc484881f0ca20f443988b01166d2b061e389148fcb2b0407189410ac624a42b2891d01fe23fc47d854b0a9a13c42df808f08ce24c42d680230fca1d5449a88eb0a260ae43c488cb0e6218fc3218723125a) (ReplayFast.packedGroup 6 0x22fc39547c5918a1caa2fbc88f0bed1f0e44985f68f4f22442fb452790c2149a270c85909c11e9642b84e0896b214c25a47a190aa12d220ec83508391e7e41b841c832f1f2c0cb41578f8a055a099c7c3026502de3d280b68f2f1e9c05b407f8f4201fa3c9c79f00fd01763cb805c8f231e4402e477d8f260172006c77d00191dee3bd800c8ef31de400647758eea0032670c6490c7e19444fb81c70c9e2ecc5324c8f8c82323a586c32916190f5636483d496ef17b45bb4c01803230025ffc01917fd2b5601c8ad48edf192c3b74ab9805e2ae263ac5ed19c12e063428b80980b191c63a45038cc63012074c03701d10abe04b82ae855b025c15642b1812e0ac20bbc09502ed05e604a817881a7009c06942ab812e0aaa0dac029036906c601481b0836700a40d941e9807207a20f3c03903cd07ae01c81ea88bb00ec22e4439805610e221bc02b086d011e04c8502804b009402340d5804e0352282c0990a09034601380d09aab1a0c39d4d1584b6345266dc09f1aa931160508cda8fc7010c3f14c038066300a28dc679188911be021846e8a33028428d45158142145228bc0a10a310b2e050851681bf00bc06f40e1805e0382162c09f05890b0e04f82c28593027c1644183813e0b2a024c09d030500f601e8048809700f40254185813a0612583c043160d03d601f80f484030104100444d80661132163c09f058d074e01881d2840b010410242038082080a228c03308a1113e019844e83a300c40e841cd806207320e7c031039d072e01881ca9aab09641634d538d7a18526a8c17506760f9a6a7c75f1a113536236863c9a9732843a94d498e3613a4391447388e61be26a3c6790e75351617287fb91a21fea6a1c3630e79350621f84249a7f18fc39d4d3d8d721aec03547998f3201fa69dc59d1a730e7c3a34d3785060a041854d35879e34ce2da87549a6303241cf82e69a5f04bc173479580ba220c3ca4d2d97521cc2695c6a30c3134a652d855f14dd349e2c38a6c9a4b0d8c39c4cfd99fa1be2691c6850e7534860c084069a3f17b45384d1d88ce30823b8c7710019346e155878f80ba1e3c3f8483b919220ea68cc27504e60c2a68bc0bd05cd20e646d88389a2b066c0e84d1399421bea688c5870e85343e071854c9a1b078c2fa8626904314342f143d58d961b3403f882107a9342e26084869a131a2c39b4d078d0a1cda64fc6a519fd227e64f889e8e7b1a3c39e4d058d1e1cea681c49b084934063b185130e4133fe37d8cfd8e8a33ee5bd88b499f3111c3094cf78d461c0a075c6c301d520f646c883c99eb180c30485ef086d33ce0fb831891472344451862699e319646244cef85aa0f1c1bc4ced95ba1d4c675c3b714350f760fe832087b70f7404483da99d31c9c595875299cf228c46888f10ea5339615483b707c9338e58082e487f30fe41f8831899c3190c3988b4d0c51337e17d82f702760382584cb0919bb00cc30b4cdb8982145266cc32d05aa335e1d9830a99ab1a2c62148c191821caa669c1bb0c292f5e0208bd699a300bc0198540999f19f430d4ccd859e0b3450c4ccb835a332c63a479991b21e62665cb5705c92dde3128b770c01332616782e4998f0aa43814cc58c821802433c8d110cd226646888988f6f23443db4b2b965623ca655c3bd195533063af8bd2997b0d9439d4cb58ebe2f22655c2cd182e0c946454c998cfa1cea647c6a517ca32ac3a1484791a2211a645c8e318be0c32404c83310112cae45286248f07190c59589ae8edf17b4352876e80bf017c03187830b5531c65a8875098a332d43aa4c23917220ba607c63f0d16314246fc0e30a951e0e3c189af0f02028404e805f00c6160c4df85a90bd2237c1918c71136e1a943a188e311a2228c60789bb0ec2322c4e1899b0a921cec2298be5136619e44c58345130d303e4df87810142027402f80630b5217a43c189af0b06237c63889b70d4a1d0c47188d11146027c04d865518ee323c4cd8993138615244c3845306962f944c585651366308c6074c718ec61d744cd8c771375237e3c080a1013a017c03185a90bd21e0c46f8c8b18e226ea645c9af0eba26dc32b8641193131c646f863f01421e0c4d7809b1293196c3218c71133d240e050809f0d4623ae36d871c91bf1e04050809d00be018c2d485e9137e1e0c4d789031292160c64589bb0eba1d842a589b71386266c2a486a508a61d0c47188dd11be234447688e1114623ac4158be5136631bc235844f132e15041db838701721d4c1f280210d8e0aa44c58679192f07c431b4c8b8f02017c03185a90f0626bc4df8583014202742f48731119e23344db88e10ec6237c660899a8f071e0c4e14c59971220165be87308f07017c03185a90b5626fc3c08583100a26ec66289b316561e0c4c78c59192d1e0e2c187810f052cae31f864f16551e0e66289bb014202742f489bf129202142a4854b19161d9c65e846f0cfe1e0a645c763136e322c65ec45f1979322e4d989031292021423784490f06150434380db1916262c010898706a207041a582f715960e045bf4cc58a92119c65f899e997b32f44cf4cc391c2237c660cb89132d32fe4dd8cbd8aca261a402c0a1013a17a43ae87610a9620144cd4cbb87620c62402c9b7100a265a65cc66b0c6d201607183b71712238c46e88d111da201447587530d8e))) (q (ReplayFast.packedGroup 6 0x374c7028e13173516562cc859515d538561a08dd7859e375a709c55514f1384617485318e4a14c43024b9b94f22a1c55785af17361d546b28dfb876e37ea5cdc5af0b0a147449e897d059e23c447788f511ee20d4429888b0f0e155c2bc857b021e044c0888b9b153a1cd439c8e0b0cfa0c8c1db838307ca0aa45554e0f8aae274a5ecc6c915b910e620984389737106c5cd85f10ee200343e3885102ee173c2508bd89c1b147c290876c9c171cd46d489d7139219ac6e489d89c13293c3358a509c0b27b42ab89c49bfb03344e24dd39ba62a4a46fc5ad11bd374e6e98a149bdb14943ba4c51876e0d1c6284dd39566374c4fd8dfd153a37b40d68341059e197439888cd178e0b944658b4f0eaa0dc47028a869c0f181456884b115d538165e382e9017a214c29f8df10b061c942bd4e03835a17b46f84e018d6a01744554dfd953a37b46fe8aaf154a269c5348dff8ac2277a6fecb9b1b922abc6fdca57166628b26fcc9b112e22bb26fbc1ad1be137d63338a609be715844f04df1912e2f1c3028c7d05d1374e5498dd31bdf2acc6f6c5af150d37ae29188549bd307740ec8ad29ba7374c5594de787060b9a6e9cdd3152531c663887309ba7374c50a89fb155e0d046f38aa50ca21cc44658b4f0ea21b2455586b7195e37926f3cde71bd223c45d487310cce198c5348aab15ae2cbc5e28de09bd31d443638bdb1bc9379e3368de58abe29a26f1cad7165e2f6c27a8de182ca17026efc6170c26377613481ca8a2b302c28a4ddb85520f926ecc3410e61375e1c481a905c9375610f821d031207aa6e9c7350e7219f43358a87152628544fd8ab315562a942d78dc90d9228b43a8835911ee295c4ef878707060aa44684dd18a4a148c0888ad29b9f291c1ac8a1c8f1b20d42bc857b0be61284266810f0f19373621381a10c2d372e3c388f69b9335941e3832703be371e6308d909b8b0f1c57b4dc385520ce41f24dc18cd61a0c5314dbf864e2bda6dec2e706f235441f3811f014e050c6ddc11701a61eb43df4db9878e0c326dbc67d0c2936d633586349b6711245354db1853a034c5a087a89b5f139428a4dad87960f245764dab8ce21cda6d4c73906b227326d3c11315d136963d687909b4702b42c049a78cee1cd2413c9a70032005400b88269b430aa44634d9f859e21526cec7b50f39366e6b28d9990aa23ba427c4930eea213a6cbc5ef1b2d2e6e1db8b9b11b5365e2f88ad29b2b21342494d939b260d1c19e89e29b2727a41a08a0291b70e0c46d4d9185aa0c2a6c7c541083e15326c6ca910b0e2a126c5c4e709e2122a6c4c3b3070e0f9227dc4ff09f62bb26c3c0dd074e0be26c2cd8513ca0d2c4e44d85866e0cd44e24d838696011410f4d81952a161c5444d7f953e19744fe4d7d82ba06126bdc44b0c3135e61488295033d35de27884ed084935d6021803f0a9935ce4e58d65139135c60ba85ce9adb276c66389c499d733ac6b64d6f876e0f1c50d4ceb8eaa35946754d6d94622e7450c4cdd806233726b5ca231ad327246b3c561143935961e387549ac728e45198561139535864f08a951abf15845354c2f953e27f45538c2f145d357627a85c101120594374862d0a99356e018802f05f535666ac8d5b0abe15944ea4d5b94be158c4e74d59952227742b08a669aaf11142434d15887a121a66dc6590cc62a6a665cbe513ca0cbc4e24be5868a0cb44e4498393f22904509895b153525fe545856313ad25ae512894d13fd23b6476896b0e8525ee4bb85a90a7925de2a0813d0a7925ce078831a92d71d141c689679416258e2c38a0892bf31543a186a51419256e1c686a5129a2f9c3a249558086010431e48c9833623224a8c6630e6125360d68b14924f0bec17c8267039923b6461874291c319dc39d48db859e0ce40d682e491b30ecc19683e491a305d41a283ea9193096c0e548c785aa0ecc19681df0616231640083e4918728e42c38a36918306ac58748bf8c8e332a45dc64117c9008649b80209127248c449489192362242447c93f111d223649d888c9107250c441487b923e21ea43bc90f10ed21ce483887290e324cc438486f921621ba435c91710d5209e4938826915b00c468a408f850a336a01ec02d0079012e016804a804b024c01a8024803300640474017802e023a00ac015011d00864bb80209127259c010489192be0082447c97f004122364bd80209107260c010487b92c6008243bc955004121ce4a6802090e325cc010486f92a20082435c95b0041209e4b58020810f021c010404380860082020c041004100fe01f802080bb209c02e400d904e0032412c827104901fe441807e8ef7220c3bd4861910621ba3d8c8830f611f0e45687c28f2722b43c9477d915a1df23bcc8ad0ef11e9e46487a68eeb23243ba4859919221aa3e8c8c90fa11ed646487b48f5b23243d6478b91921e2a42bc8db10f5213646d884c8fd3236c3f447cf91b61f3a3d5c8db0f5517de46c85f68fcf23643f347d591b21f523d9c8d90f6520d64688834883b234420e485591c2230205bc8e1016d214e4708872901f238440747cb91da1f2a3d2c8ed0f49065e4768196906723b44384133906604ca409c83310251e8644687a08f3f22343cf4157911a055a3cbc88d0f2d20de446887689c322ec27044b5917612d2395c8c70e5520d6461872a8f97) (q (ReplayFast.packedGroup 6 0x29bc4a2c58d18aa39a4471478d8b321e3471b8ec9124a25a44d289450fee2d8c5a788e91d5e1d524a2cec9134a25a44928e37059e0e346648dd70346274c6e9875511de2dec40788ed18aa0de41bb84b31d691e361e383b7128a1e345b188e918aa161c76a478d928a0edc1e483c707960b3c1c68b351992375c173894d03463b5c2c385af18aa238c46e88e710662d3c4458ed91d6202fc2b081011d3a173c04c8ac109f62b4474d87710a461e3276cc94d1c153b5e1db83c71dab28845998a4a928b2514167838d1d9a161c62a88e30ff60b9c4a680bd1da23b3c54d4ed388921502768c56313ae3b3e2a084491ab13b36542856313a53b2e31f8614928b0b3c1c689451d9224944b489a514da165c62a88dd101a2d3c1bb87530eaa2e8413e85b51cf53b262c385af18aa2ed43aa4bf58b2e315446e8b4f0aaa2fd43aa4945878e0edc761894514da287c52485870b5e315447188dd0ff62d3c4a6875114e22cfc335867d1d8f29cc3648a74928b0edc1e382cf071a165c62a88e30ff60b9c0668e74801b124c428805d128a0032761cec31d8b29b453b85870b5e315447188dd17522d3c39887510abe18fc32886c714b62f6c5394ec387920f2c167838d0b2e31542aa88e311ba2a1449c897913721fec4198b4f0b5e147466482e70ea215e441a81a3018e3b0626c841b15a53afe0a580ad022d3af662a8ebb8b0614fa75cc5ed0c8e181275bc14d1d1136ce53d82cf071a1e8c54f8eb711c61fec17380bd0abe36cc2a04eb7871a1e8c54f8a7b18aa160c2af8e8f14d52b0e053837d0f8709ec11c479b935224a44b682cf071a1f0c548887f11c623743fd880d169e0b9c1bc87530eaa2e8409080a71d06053c3cd487f859e0e3462a874509662cec43c8125025e0de443ec2e70ff620423e1ca6f135224a4167838d0f8621f446e880d169e0de40a7875490fb0b3c1c68c550e8a160c2598b3b1c4221e4408812506f121e62d1877d10f91fe60d48dd704a21fe410f47c394de0b3c1c687a315161f0c47187fb17520b9c39880bd0cce2b0c2a047c394de0e343d18a8b135224a41678c550e8a160c71088110f8604bc1738b6311ae1cc43338e8f14bd1f0e25982cf071a168c43c887f10fa1eec02e8dd704961fdc5b1837d11ae045c3988007001202d432887c30f953ace39c89f89c470b3c1c68c550b063acc71187549d6b1e5475a4c4796d22cd462389109c6f0b3c1c68e369d6b3a243f6807904713ace2e28c549c6f34ec47188dd0ff6203471b4eb19a762f9c6984dd38b6616d4167838d1d5e238c46e87fb101a2d3c173837906ee1d4c05f8dd29d5f16cc2da82cf071a31543a2859b16762bac3ca8ad111523abc3a988f111de1fec4078e8906f13abe167838d04fa1b441bb86b310221fec4a64b3b859e2cea6d2cda501a53ab659989f89d57062c12382389d53158c4e24ea7959a1d12752c6b10d5a29c453a8ea38cfa2cfa748c7931d221ebc00380d29d430afc3914e9f83520baa74ec95d12ae258474b896e8f4f0e343fd8cc90346253416782e71bae2cd41e483cb18aa34ec2cd8e890efa1e4456787af0fce1e640698009015620d411c837d102623dc59387a69d373a6c39c83591b9e2ee45294e9b94522f4c5134e99834608e274bc3591aa93a56224861a9d270f241e582cf071a16cc748ce3515a13a3e224853c9d1b068c5744e8b888614f2744c2cf1bae0b9c3be80a70f82045a293c0070016149a742ce851d0f0cfc4f04e858b2e315447187fb059e0e3417380cd13c139a63fd8e6905cd3a0e167838d0da21b5413e8a8f151a0ddc338881110261fec4748cc9129a1d140d08c6715153a0619f89d49cff0b3c47188dd0ff620d4406837906ee065411c80570352045c73ec0c705d539de167838d1cf62e8447888ef0ff62dec4078e3f1bae31541bc859f1cee1eec5674e7b859e0e343c987990f8239ec62a87450b3e16845678b3b9bae092c59d87f69cf70b3c47188dd0ff6203473b83789cf3033c1754e77859e38fc17380c7022d39d66d489c89ce708e41be4e7194221b245074e6f8ce62f6a736c24b06f939ae2f885ef0ee139a606689d49ccf0e0c1db82cf0fee20345a7837906ee1d4c3aa814f04fa137c442c77f110a16ea732c55713bd398e28f85210ee1398633e866b15562a9472fc6c91b8f077c6e387529cbb06741214e5b900623bc18688df0ea9396652c83b3145d395e0fe846d1c7139560498097043d394e13b8281042d36761868d371b3a03a2728c4270c31172e2e583e69c9f10cc3044e4d8d922942725c557139939261ac89c89c8f1a0c39a4e459b52286a108c6f904221bfa721c6fb0df20a7c27d4e41979e0b9a71fc2cf071638f606782e69c7705742034e39803200540204e3785ce04841bc4ddd8c2e184c0cc8ddc9c6b1ef43f4823906fa029c08b4e338d6e38aa718c4491bc938be35f86189c5b03ac715c6690c2938a635384ff0df1381e0d685ed180a1b547034e2782ee173a3d1c1ad0cba1e8c6644e25835a1822711c8f11c431fec70fc2e71c3b02f429f4dbd91ee1e1c477880f11e21fec16783b7070636f270dc56114d1374e13e879a9b77029c6dd45999ba616645058a071c33155c4e345998b322a4a70bc4670ce62fb2709c66b0cfa381654686c9151d16666e98599173729ec2ab89e08b33) (ReplayFast.packedGroup 6 0x3ac41e4838d18aa1d142cd85970b0e24844d0896514ea1ab46d687950d9e1fb43a888f111de1fec4078dbb962a3adc74c456b97ea0e3416785290ad636f42d785b51e36374c7948e371c46238c46e87fb101a0b9c6dd83789e530ce44e64dd3867e388c167833f1d6216bc1c688e311d21fec3c38f1f1dba26644ae8dd29e370edc5254dbd8a523c6c6de83b7139931f663e82ea96571b4c22c8b2b164d3c6e2948f1b1b7b3b243aa8dbd14953c6e167833f071a0edc525858718aa238c3fd82e7129a02f452785611da6291a2b5c94517ea16643af856b0b5e2a0c4e985af134a25a449285b30b6a0b3c19f8eb11ba60f1c3a78f1b1dce288447188e506b21fec45c8d3f1e22375c3558e429e4f001c0538e9f04713c965bd8e5a9e470a9435686fa9e3f009c01482ea9e2f3b9c6d68f11054a1ab43fe88b90dfd37060d18e928ad72fd44a285991b8215ac4778b7b1e3e31522b5c599128a2fd46e0894b1e2e1d44367875507920f2c4a28bf50b3237041f18529071a1cb478d88e311ba239c3fd880d11163c7c790811f8f263b9c43687e90ad6047c77f4f21813202542e74f1f8b0e274a78dcc551a7623b42cd85870d5a24944d28dac9e2f16644a28bf51b821d7c4ed4dc18ebe0e34167833f1e2e256c78d8ed7067e256c1678eb10eaa1d443648dc09e370f8c1c682cf0e660d6478d8ed791e223bc3fd8b7b1dad3c7605e8eba9e3735945108a250b0e315447187fb162a15840d08bb31b9d3c5e167833f1d622a0c2c38ec918aa0f1c46e8a29169e0d6478b875089f7026427d4f1591521aca08fc057059e049c08f8e9905d515ae2e785010ad5370678a8dc09e3319ac39d4dc18ac21cec6e08a609e2f3c542b08a649e2b23846aa8f1712ea3c5278bc95b0d922a5a78ac38d059e24d44da8aa115322c9c45f8ee70d5e1ac45754bf593f62fd47328a789e27140436486f89d3b19dc5ed4e279c7203b418d4e03907e11726d8c1d5162d165656887930b2a1f247134bf5859e14a454385af17ea295c1db838306721d5447888ef11ee1fec407878719920b9c6eb837706f23c2c1f281a3021e044c6d84bf5950e25142cc89df0b5e3a7447888ef1c36317c19f82cf17ea0f1c1868dc901c62cbc5524bf597ea34fc7014e9d8ebe2aac2d78d650ea22fd474e4f11867e30a46eb8aea9def0edc6e1c3831b853b462f688349d9f0edc3aa4e03867e386c4708d55154a380c54e4ec38ac2291a74fc2cf07123a7a74ec6c9154a238470d4bf586b228b24a2c94513f23bdc7548bf49cd31adc3094bf5952227e47348ec317ea29da734c9f9071a0b3c6c68c5511c61fec173894d153602f476749459dee25144f883411cd23a724a2c9451d8b0d0c1a089c4928b251477b85551da23b12787cec914d93c1e5be8c549da33bdc1c687a3059e3b342c38c5511c61fec17380bd1da116262c48f069e1b2bac5678ad10eda1b3c24884e09e170edc784c3831aa11ec63d887f4968b14f47478427168a2a6a6dec3391b793bde77b8a929e0f043c2bd44a58af612942c04f05859e2f1c42982eb01a600240898f0389261602780c1610175389e27d8e269dff05dc77ec7930f913bee0ff863c9df307e418c4ef79de22aba77ac80f10553bce5e38e5a9cdb0b3c1c482a51bae1ff43fb88b9101a39b437d45038a061522778c56313bd2b9632881df0e622b946c84eed859e3bb274cce9906f93bbe3368bda9ddb0e2c6974ee589662baa614c2cf071630a2771c8d3114a18aa3c6c005047116662cc878d142e278c5058a090b0e3bac77188f111de317c7724ee3941628242d78ee29dd7282c76f8a129dd30e3c3a2824b06ed3b9e1e583c915a13b965bd8b8914061cd439c832306b227fc1e38d9103be283c5e9866b12be2842771cd650eaa27fc1db8b331405230635888c09b730b546dc4ee1876e3b7276fc563138d2b9e32881df15ce1cc26cbc8e311ba20cc2bd857902260dd426c8d9710693b761c3817507cd3b6e16a8e5a9d67263c00a8019002e21da6d9cd9113fd1e362cc878d1b653abe24785789d0b1cc42af863f176629aa6d9c9fd1d0e27f47428d8118aa238c3fd8a95129a2a7c6d98ab113c215847238a6a9d0b3a1454a478d8f1a0c8c7578eb31d830d0c4e24eb596f63152757c78d06461ce43c68ead86823aa619f89dc9a4f165c693478d8b321e344f889ef1d920f1c1db89e513d225147564e9b8a3a031c41a8579031a3b024a2cea913e11e361678599071a1e3453e8e9b128a1fdc5b1880d169e23a41bc87550ae631524a2ce9b1d3a251453782cf071a0b9c4a680bd15163af446e8b4f0ea6384c39a494594fa0b3c1c689449d3b29f4167838d15223abc74e8c551db21fdc4068eb49d3b238c46e8ba9169e1cc43a9863f0ca2199c74e4ed9871a0b3c76bc2e7017a3af276ac8cd1196203c75acb4f06f215cc3aa4eaf952229bc2c68c5511c623745d48b4f0e621d4c2ac863f0ca23a763638a5f17b62a3274dc3c7076e288c5268b331cd329f41c68a910f462a2c7348e9b16c623a446b88ed0e621a8c31f866717d2297a74dc38d15221e8c5458a7d1cd233240d08e9b11c62ea4398863f0cce2ecc52f4e9b871a375c54887a314fa0f241e589a9125225b44768c550966164c575879515a222a42db86b30cc61b3c6384ac3901e2b0a734c2cf071a)))) (q (q (ReplayFast.packedGroup 6 0x1d1274cca130e623a4e1a589c69d0b3b7c5054e83843a086c12682ae9cff0f241e588ae9cfb22c436b4e6d95de2852658ccb10ea5399e1a2817507d139462fa81d90c4d392629e8e37884212e42274e2390722bac0d58cf49ba7157c5024af98cda2fa2577c11f15de27f47438af89b83154c54a4c85990a173a57cc9fd15f22a7c6e0894c95f32be46e0cb6311d2360462a4af993fa0e341678af914f605dc4f04af993fa2be45588b15034236546b04dbd9be62a526ddc88b0b9d36563418bb295f30e3454a83410f46155454f8a7b1b02315447187fb17522c540d08e8495df047c55949458aaa29ea3e3c1a11ca103a605280e88f3711245778e2e88ab068457c414384ea087208fc2cf0b32251408f896d125226a44f88a93071a11543af8a4d076e0ce43cd8a6f02861d545d087531d0636543e388e311ba23a43fd880d0f0e38fc1bc83e7029e31f677e81788f8f26a419c838d12da31543a2858d0d46399c46d8b15151606846db414386720e3416788f111de23dc3fd8b7b101e1e1c71f8c5506f20f9c2c6859f02863a223cdc339076e0e3416785290f8e1e6c4288c5511c623a43fd878705ce0f9c08089d48f8f0ce41db838d059e3b5c3aa4455823e16644a28a9313e226a4494896d0ed62a3c22a87c714de31f43aa8ba10ea61b444ea8d95871a0b3c19f81770fee2d8c40688e906f231540a7858d1cf531f653788ef16f631545fac58d14f92f9e0ca82388f8f3a043e38529071a0b3c4ad879b1516214462a88dd16f62d3c72d87531446384c43ec3590e75214616785830ae614fc1bc80bd10f9211e3fd82e68f8f14a41c689a9125225b4167875511e223bc3fd8b7b101e31543a28ee906f20ddc35186ab0d4a049443c87910f2a01745458acf022615d43d687ed10a220d40ca82390eda01f42f98a8d0cd618540d08b15067e3c1222ac599128a047c3b58a8f152627c41e38a2306b2115453789d5067e256c5458d550ab6297a3d3c1ad1cfa39aa379c7950fda0e341678dba8b2b0e343fb8b63169e23a43a88c550e8a1b3c2cf85a10d5a36b222ac599128a047c3b583c714460d645478a9313e211542ca8c5511c623943fd8847117227543a7838d135224a44b682cf067e34c44ad82e71bae2a2c05e8d5514be199402286f31b5a13f437fc6ab0df11bce26d84d115e211fa2cac9d50e9e26a4494896d067e256c5458d5514be199453e85b70ae6164c2c88ee71cda2baa22ac9450a52166408f876b078e288c1ac8a8f15260e344f889a9125225b42ca88f111de23cc3fd8b7b18aa1d1435586ad0d4a2a2c6aa8a5f13aa0f241e5838d059e0cfc7888d31162a0b9c77388790f22068c05f84f90eea11547864595871a27c416787510d922a344708a5f0cca1cec7098a8b035a1a943a288e311321fec63e8e2489f72e843a981a3029e09f43b9411f823e2fd427d8ec913dd16265bd880289f7047c4e2811f128a16641db89e90ebe2fd427d856b8b5e27ba27dc9f7076e27a41e389e506b213ec62a88dd169e1d442b086c913d623844fa44fb8b0e27ba08fcbf5128a16642b5811f1d920e3427d85b50b663c3c2cb8c5511ba2d3c3a98969134a0b3c46e880d06ee09f41bc88e30ff63c7c03f879315a21fb43e08e7f0a42398c08b81a31cf113ee3aa88ef16f6349c62a441b8c2a1864341844c841b2f9c62a411f871a0b3c1db811f1492165c62a88e30ff627340bbc33f1829047e1e3875f023e16bc0bb8e491a4e29b44d289690b5e2a0c167838d18aa238c3fd88dd101a239445c874f041a106c27d86ad054a172437f44fb859e315446e880d071a0f2c06785b31dce1ef42d780c7022e0df44718e93032a14b441a441b85d6084c10781ad0b92154c38087a6841b0b3c1c685af162a0b9c6eb8e3f1b8105de1c682cf067e08340bb89650b2e033462a823797ce0b9a106c557134105de167833f1d6216bc1c6817718aa238c46e87fb101a2c541738dd71b8105de167833f1d621d3c2d9859b0b2e171c4908f1714e9047e1e3838d1b7a392410688dd11ce2d3c44587511c4605dc2c38e3711ba2d3c3a882cf11c61fec78f88e7111620cc40683b707920f2c396811f0a3a154c2c48d97106a15e42ca8dd30836016c6ca8ee6823f1d443fd83b707920f2c53a86cf023d05de10688dd169e1d4471b820d11ce222c71188dd169e1d4440688e30ff61f841db83c9078e0f2c1c682cf02ee015c02d81a91d3e349c53680c70aa610e4773877f0f3a3bfc3de885f0f161f642e78117004a14141be86c9054a1bcc11b81eb043110e63678a8282ef0834473888b1c4623745a78751059e0e3447187fb1e3e13ec536817700b2033c17581a3035a154c21c8dd31dcd10e643388391cc620d421c853882ef1d44167838d0ff63c7c1db83c90796154c2ca81ad05d6031c29688351cd61f1c773817709a6173a2cacdd30b2a1e9a27dc59d09f538de4b289750d92154c4b888e112c1388e4d085971e41374e36787a79532355453244fb8b36165c6d686cf14e908361e483cb071a315469d87450b36165c2c389211342259453a86ad0d4a13ec6d68a710d9e1d4447888f318b61e9c45c8d3f0e763554380866b14b6083453984590c5536f61e3838d059e0cfc6de88e311ba1fec5a7894d05ce1d440668a1f14ea29c41ac86c91e3229ca6dec2cf067e) (q (ReplayFast.packedGroup 6 0x375c1bb8f3703461dca409c5b90b6e0e341678c551c4e15cc2c8859306f22bac4098ad111ee3cda756ce5f1ce62a1273dc38d059e20345a783791e6e2e840a78e7a8a07397c7398ea90a05260e35286f88a07397c73989b912f224e44c1850316c623a462a8e27150a16dc7a745039ce61d3c4dc89790b5a0e3416782e7017a3ab447288b9150a16dc7738ebd137224e428189dd0a823c4422486ab14ce13f437c4ebd94ee05dc4ee4ead9bae26e44bc8939071a31543a28eed0d5636b42db8a849ce70e3416783410cc6254446688d311962dec5e3880f11722d3c62a87451c4e3c7c1728f371dda1aac0d18e7306f23b540a789a51d1139ce77682cf071a3c7c3a78f39159e1bcc3f385731ce5397e72f8aa89cff0b3c1c68e618a6a0b9a72fc3410b5a397c5b188d70e62199c3288a6515ae2a8272fc38d059e398472f8a749cc30d04167838d05ce02f43d18a9913b61504224856514c932c677687a1896610e63ca8f1488531e6c1c682cf0b32170c21c84290eaa23c447787e10ff62ea45bd880f18aa1d14713837706f21a8c3558ead024a0b3c1c68f1f162a0b9c4a881a1034626e44c18aeb159e1df442e87e70f5e185411c863f00f201f414f8cb104f23a24023821d0b1a011469644299d5a0f241c682cf1cfe2cd41738dd7017a10a447888ef17522dec407895118aa1d144dc85831dda1aac379858d0a7e29da214c2cf071a39fc17380bd07920f1c1e587510d9210a44dc8e6112a23c1c4668b7b1d7910a636786c90d8e0b3c1c682e7017a2c540d18b351eaa25e44c18aa31dce3bbc53389dd019a02fc7888a770ee21aac27e84290e8a14fc54288e70b06123c3d04f558d9e1b246eb82cf166a0f241e3838d0cc6254446688d316f62e1c62a87451dda1aac37887911b5a3d4e3ec80351ba93d462d0859f1b593d3e2c885931b593c1e4dc89a112a216347834ed791ba20cc2bc4e61962a068c6eb89b91cc225440f588cd1dae1f5a7a6c81311d13b5e167838d05ce2dec4078c551dda38d273fc38d0fee2d8c5a788e911ae1d543a88c550e8a389c4a886cf0d5624e44bc89b91b5a164c5424e618126025c4dc866312a22d0c10e4d2d8226043c0694439955225d44da83411a5a29d473087f716c62d3c47488d70eaa1d4462a87310b1a194421c8e7e9cc30e341678e5f82ee276a696c341071a1e8c54c82cf1cbe0b9c05e853f0a82160c2248c5514ca238c3338d2c9cbf0d043fb8b63169e235c3a887310d8e199c3288a651e422a823cdc79b13f5305619d8c148f371e6c16785991cc2397c4be89bd1556295c1db838306723b5a779c3b71cd9397e3b08aab1cbe2a740d687610b5a0b3c5998b790e7228b44ef8323078e3d3477982e89e9b02f40668a790a923d2e29f85410b4a3d262418f47883e113a7a2cad11dce32c272fcb33164a28b455283c7064e397a730ce6115563c5c52b4f438bca17ac27382ca9e2f0ce478b4e618f3616647308a9d035a1d841678b33145a0f1c1938d651b9223c455287fb18be269c174830d017a038c4ef80cd14f214fc2a08d8f0b4a113a730c761166628b41e383271cc21cd23cdc79b13f53d0642d80469e7f16fc2de8e389daf3b5c7364f3d91361f1279dc035007225bc0d6821a9e73026404b87009e6f0f2479ac6d10ea53cce72a81ad13593cc609a85ea9e5f156453047819e5e027405087810bd51e5e28e82cf018e044c3cb4f2f813a02842f44f2d843e086c13982ae9e57011c02e885e9cf30b3c1c58e789e5310d43538e249e43112433686171bbe066431b4f0f8aba29d23cdc79b1e1d3c6e2ac8a489e2f0edc7368dcb0ea93c3e5348aaf15df15944ef479b8f362bba786c3410672295276bc82d105620a43fd880f169e375c66484fb86f213ec1bb4e6d8706376a6d8cad714a1258e46d8a7e8f372abc5558db1119a232c5a7879b0ea61b2475b8aa4927f063c11c479b93be2f1c70a88970cc60d044df893d127e26f44be82cf185239b47738dad093e258c54e879b0aba29e23cdc4490f3625dc0354eb78b5a2b5a736c5b7150d2bbe5778e6d0ea92bbe5778e6d91e22ea46d8caaf15560d044a84aef8ea21b1c4be89bd155e2aac1a086630d921b3c3988aa51dce23344ef8bc7112e198c1a0893d137a25f41678f1112c63bbc54e4963835a1a9c1748603017e39aa2ccc59915de285c5058e6d1dae36c475b875f14060edc505875511de2dec4b18b889e0b19c439d45cd8b9a0f9a77fc3451dc136c65778a1714163adc6d84cb18da20a7c6584efd9c4e3b7c5678eeb8b361aac3a14edf8b3a0e443a34db195de285c4f18a0b1cda3b5c2cc876b142236c42b089c69c4f0e3c6d9c6ad0e8936c65028e270eaa23c4479889918be316c45c8efd1dd63bfc4ff8db1141e077c6398db31dbd36c64708db11b653bfe7758e270eaa23c462f8efd11e622e462d889906b223845078edf18e72f7c3528c73161d3bae713875511e2317c31f864d141e3bac6d981d5163d3bf636386c9141e19dc31b81d511c236ce19183591b65389e4c68953121a0ec41e583c713fe0d647758e270ea223bc4798b7b11723c8c77e859d1c861a9476f4efd9aaa257a713c98f121e1b1c3648a0f0cee18dc31a81fd03fe11842328e2700813bae32c8edf9aaa283276bcaef1dd53ade2d78a089d630abc1288e9f871e) (ReplayFast.packedGroup 6 0x82c4fb8ec10421084e32a89f284230e341678211096a238c3fd841284230e3416789ed0422253c4848989071a170c62a87451c4e1aac109859313dd12d662a858d13dd10a60c681b2841727e44fb8ec1129e24244c4838d059e082c4f68595082737f4173420b871a0b3c105821191c61fec5d482e50e622b140d0863f0cc227cc5d989ea8417253c4848989071a0b3c62a87451c4e1a8c35289f304161d4447887fb17520b9439881a11d95082e35586cf0dda36b43988b011dd9030e3cd85990852030c105821108260ce419384b489c30e341678b7b101e31543a28e2710260de4355812510f1104e27084130ace0e34167856d09f2104c2b386f30fee17da379cc550b42389c2cf87950fda0e342c682cf101a2d3c73d83771e6e1e322fbc4131cfe31522b6c07b00ee01f42db8e768827159c27084128acf0b3c6238b3506022f1c783882b1de513864ad838d135a13844d88b250cd61d844cc8ef3105a20ac3fd8b7b162a1d1427dc1a118cd138632686c91a963ce2209c38d059e170c20984e109f3238c46e88e90ff6317c4068b4f0f0e2c546eb837706f23cdc77981a3029e08e43f6807f006e0c3475e44e1871a315443f881310a22592209c5b717422ed443f42118186082c20984e10e9e0edc1e483c70e5a0e3416785c31e0e3af420c84f911c6239446e87fb117220345a781771c7e2c546eb84fb04221aac6d685b70de513ee1e483cb15821e646d6886909fa15b227cc3b7078e31542c685f68827104c270c3b7078e12d619f84fa8827030c1db83c9078e0f2c105872d071a0b3c2e18f071d7a106427088e311ca1fec45c8b1505ce068c27c85f70b6e3b9c3cc886909f63c4435580bf0ee2123c29188350ace104c27e84b48bef292c2b7c503144113e66eb8b150e9e3bb410986ab09560842270c3c7076e13e420c8ebd1e0e16b41c685c318aa1d1471385830d56084c08e84e089f727343b08e7489f329242818a1e89c314fc2a582198172037a109c8790b6e36b2105c0c31ce626d449a89750416397c1c682cf04260e341678c550e8a167c2d08b3b0f2a2bac45486b3129a1fdc4068b4f06ee0de43a98ba1029e09f4568420b9cbe26d44ba838d059e170c105821391c623743fd880d169e2c546eb84fa841729d44da8935071a3154428887e81870e3416785c31d523c5c061875511e223bc47987fb18b62dec40788b91e3e31543a28e2706ee0de435186ab0d4a049410c877d0f2a2bac567820b0f821fb442e83271d7a084c2c684e109f208e470680790da209e441a8117001217dc326862b1e8a11dc02344f98ff6068c0ca82eb0a5e20d2270c07b00fa3c9c08b42139e2e0c9c75e812504322b3c62d82cf0b86138443c864d0d923944109421980da01bc0388999083226b43b08dc9164a37e2105c7fb059e0e341738b15034606840928f1f0fc2170c3be879515d61ebc3f6885d047201e403e86d1053e09e4744858d1a5a082c31f8701043a0114023420b8c2a1cd43b08a4e81873aa478b83c70832030a081c6a50e05030e75483c71e2e3af410580c311ba2d3c3a886cf059e0e3447187fb1e3e22641e483cb15a2040c0d686590d4a1e9c3014103841623745a787510d92040c78b84e0818723745a787510d9e1b2447288b902060cfc1e483c707963c5c1c684e10cb21a944a580c30132025c38140c391c6226432c81ad0c0617bc3928e250ff60b3c1758f1f11ba20cc40688e511722b4406187ab109a365c69684af1e05030e44c8659035a180c2f785f11c4a1fec16782eb1e3e1f84568879d107239ac3ec80c303d63a4402d82a5086e1c0c23e82188417040c19183c9078e3c5c1c682cf18aa1d1471386ab0d4a3af478384190416164c7a78795159e1b3c3f687511a7e138447888ef18b6203c728823906fa084e08985750eda083e2f9883484173c5c1e3838d0e8a1a9420c8f071d7a1aac7138c5502060f241e582130b423d442ca877d0f2a1f043f686cf0ea223cc45c88ef101e23c462d83231e2e0b3c69f84e11ca208e41be8117018e0bac105820f0c56133c38042139e2e10647838ebd06460b3c2e18879025e049469f84e10d921d4447888ef0ff6316c40782eb1ca20df4109877289c30cfc19184e11c15084e10781a304260cfc39682cf0b861b3c3a888ef11e6203c45c837d0e0208e427c87ed10c215ba270c73b0ec23822081c3c9078e0f2c78b838d059e3af478384190206238c46e87fb101a20cc5a78b1505ce375c3a881a30d9e2b443f4823906fa04840538aeb1c6a1dc42c88dd11d5d10664cc85031321040e1c687450d5631547138f17078e3c1c75e83c9059e3ab46d6877d0f221e5436787af0fb21fb43a888f111de23cc3f087fb101e2c5417386f303462b0c2c6877501a6148c2488835083217cc27081eb0dea1bdc081821c9e0f244428189189d7b257428189569d5b0f241e383cb059e3bb409287fd0fee2e1c4068b4f06fa1d4436486cf0de21bb475682390fda1fac7a9807e9d5b068c0c782169d530e341678935136a39cc3aa88f111de2dec4078c550e8a3ba41bc8ea91cbf0ce41938e5e9d530494259879511521fec4a686b29ce70f1c1db8e5f9452294c281c761166510a63cd84291cbe39cc75485031cbe39cc4dc897912720e341678ead0b6e16e440988e311ba1fec4068b4f162a))) (q (ReplayFast.packedGroup 6 0x2d8c47485d5127d10760ca8599032e082c1d487630f0200f419f838d059e1c5449c893b12f226e453b836f14ce1e3447188dd0ff62d3c6148b151bae0b9c0d081a3017a02fc542853f0a82169c21380eb1c562a8c5a28ee71b5a1dc4291848f08ae17cc20e4b458b6e2c9a3c6c3a90ec61e0401e8a7706de2d1238ac33f032a16640cb820b07521d8c3c0838d059e1c542b2891f14b62d1447187fb1752388458a878d0b4e06847164b45871a31543a285830d4614fc29e813b01be0ebc05c82670a96153471585bd0fc51c560ca85990ec61e0401e833f0a2619fc1b7848b0baa238c5d487310ca2119c53945d5871a06542cc8c550e8a160c3518714841717540cb838d04161fe459dc38d059e15740bb8b6311d23154561c58d1509082e2ea8ac313ba082c596c559139d082e1db89cd0682065c1c683c907960ec40ca82cf0b322c0447188dd0ff620cc5a78f1f162a0b9c73081a10ec61e0433f85130c2a337410580eb027217a42d687511296261474d89d2960316640ca87630f020e3462a87450b061a8c01e8714958717540cb838d076e065416785990aba05dc4dd8a5516c600f44748c550e8a160c3518715127f156c53347a386821e8a2eac197071a0edc0ca86eb0b321754786891b1336266452a8a4912321e8c527893f148e204c4668b7b178e31543a28dd7196124fe33f84491d1e160c2d38c5501d6238c30d87fb03422c522eac197071a175443f87f993ae1fe43d189dc90ff16640ca87630f02065c1c683b707921bac19f803d160221fc561833f071a0b3c3fe87f716c62e1c40688e911ae31543a284b3165a24e44dc8a67153601140d6865f0d62086c10f8eb10fde1fc43f38aeb024a24fc1be4b2d871a1e8c4098a6095870cfc4a68a9b0aca298243fc51310fe2b0c2c188e318a92c0653b87a314e12b0e19f87fb1752253454d87310c7e19442458467152d21fe289833f0ec60e342f085ad10fe1ff43fb8b6311362d3c47488d70ea21d1436386a30e3218fc3398731168a2a8a43fc33f0f4d17de1678e1e8bab06542cc81970baa27442fb89cf0ff2277440988cd16f62f1c76c48138cce1cc23fcc34113b91e9e167838d1c3d1bde01780330a8917de3b18781007a0dba2eac599032a1d8c3c08197067e00f42ea802f006624ec491854506de160c5fd880518a917562cc81950ec61e0401e8197071a17545b188e918aa1d142c186a30e2a1bdc2cc81950ec61e0401e81970baa2d8c4748c550b060e343a286a30e2a235c19f85f90dd617dc022853d0886112c3d3863f0e621fe449c89b9150a164c3d047a7808a0e345b188e90e8a1a8c62a833f0bf21bac30a88c90aca24e44dc8a850b261e843fc87a70ca62a8a2fbc78d0bee38ac33488c90c26110c40948618a162fc2428c6c70d41204e3c687a7978a127436d86a08f37153427887e28f1b299c53187738ca21cc238ac7630f02144c33f848b0bd61c8c38c861509e605fc15c82bf002e072a2eac599032a1d8c3c0833f032e0e341d882cf162a0b9c0d080bd0de61bdc38a8e2b0a7e15042d385a500d60afc20385d50bbe1c7c2a484f30fc51c563b1878101d6169c10546f794ee1bd62b28a5a8de719fc5944197832a16640cb875d078e37ea376c2e916ae3ae22fbc44b1095065e0cb85958ace2aba2b6c5110bd5159e2ae89de84171d8c0758181041512d628e857a832f2abc0ca8599032e29e41a082cf12fa24f425a81ad0cba1cc446688d3178e2e1c1748e5513be02fc1678a870b6e3b9c7358df0896b26fc54e84b513bd065e4de819689f323343984197832a065c53c81950b32277c1a087a3137e2a7425ac03d06de12962b28a6888270afc38f436f8a262cb20cbc34112fa24f40cb8ba90e62199c328865d06de1b6c552436f954a2a747778a688417101c38a85ea832f277c47887510682065c39885650ca2197453c86c70415065e478875110ea0dbc1b8838907160f241e586eb059e23344658bc7150e104c7738dad0efe22c425287250a4a148c3b881a3032e37a436b441391e21d44363887506e21b4c26c857d0b06104c05e853f14f1104e1a082cf05d206b42b28a7904172a9454e8f2114d106562cc879b018627dc105819484233aac1bb4195929e24244c4838d059e065425a89f904221d5479b875317421b244fa841311c623743fd880d06ee0de40a7879300fe2b443e087ed1d562c541758e790646031c08b851d106a39ac78c89f2896b253c4c4838d059e12d420988e311ba1fec5d4880d169e0ddc1bc8f37174213e2270cb0105cd12d60ca8755042323bc5bd84b4832b253c4848989071a0b3c2e1821113f2065427088ef1e6e2e8420988e311ba1fec406837706f2053c3c9807f0f5e1fb47558b1505d60c8c053812101a61ce419d876113d106564848989071a0b3c3aa88f111de1fec5bd880f18aa1d14713837706f2049435586a510f21df43ca85750f5e1f4c41a819503662c5417581051a5908464a7890913120e3416785c304221d5479b8ba109c2233420988e311ba1fec406837706f213e60a7879d0fa23b0456282e50316091c0d94413929e24244c4881313dd08461c682cf11e223bc3fd8b7b101e31543a28e2706ee0de435586a5024a1df43ca88790f5e1f4c2ba8835032a06cc17282eb068634b2105c3c7076e27944f4850313f2) (q (ReplayFast.packedGroup 6 0x11cc4a14031829600b401886790e2921be0a381490ea90a4e1498202805f004400780131cfe24ec01788771286224c66e868510de030c4354e7b852a080a731c2a9072e33fa017c14b005e00c41aa82fa9ab70f943a28bfb96f620aa58bc17f0bc524de1a982fa84e709fc139491f83220624172427384e60f92489c0a515d1224e01980311cf5052e00780110026244c0a582d510d5052e0a5891b1226004c008800f11260ecc435489391263d4c48783231ab5224e7a9890f0296246c01780130022003c018891f1006201c62f889710ca22944168e7f12760bec17e8361070221bc43983e707ca0a7415482a302d605d40b8893712563dac3ae8bfb17a621c45ea892f0bda224c48088fd004618a431384dd15a22bac21a8eb90c0206942598e63020214e248fc0130022003c48f89339cfe223248fc913061607547a9890f005e004c008800f00620bec1b0886f10e6077c4998b1719a2247c2ad89229edb16343a34f6b9ea6243c0a5891b122600bc0098011001e00c417d82fd06c20e0443783e503be0aa449989371ed31d745e94f67855214043804f6587260b94126c24d07c93d8e3e881b29ec3136c3124f5f90562dec60b4f539ea6241a7aec7d903d13d6e1cb83bd059a0c9447888f70ff6317c3c382e5061608247acc39707c93a360d48e8c9c7b0e5471e4c27864a0ecc6134e91806600b43468e909eaf1d545d088849eab1a2c1b24f5399a2248c0668913059a052c48d83251d7a0b9c5e38943077a396a75ec0130022003c1cb888e8e9b004c008800f0ab621ec3a689370d123af23a6c6a50e993d463af86890e7d3d1611b87449e7b160c3a34f2789b216021e7c3cf061a054c3aa4f218d5e389478fc4af0e853c5605381149b670e746d94f11879e039c1864ebd806600b4748481987461df440c4bfb806600b431f8e9117f5245e008800f0026224a0a5c00f0022004c0a5888e91273344449414b922e244c0a5890f1cfe3af449d4f078b3e1d0a781c1d7047139fe0098011001e334473f89228def0f1c16a8b4f15c6359446f830c8297250c1e382d5120223f4011838d1e06052c17387f70ff62d3c571880d11c61d4c6b28ba1061a34dc1bc8ee918aa1d140a9879909660494567414b871a0f1c16a890111fa1bdc62a8c1311c6237462f8b4f101a0c345d08379014a03ec0a58d9c8def004c008800f0b0614d437b88929e070ca448343ed85f60fb417e4ef38efa20641d04ebd805e00c475e4ed98e621f2c4654b8f83be0cd45c789509d97356c4874ebd86be0bea699c3cb1a653ac61f4812907c93abe36785b30ea13ab61a189069d5306bc1c982e49d470f3469b87529d370ef41854e918a261232744c65d035a2c0e58187309cff15744394e7b8d6e186273bc63b0dc6080273ac5ef0be21db2376c1ad0dd939ce31f80130022003c3b0875d1236250c01084730d4a2b6449988e30cf232c44374e618d9233fa72fc1690bc538d615488d89c5b18d4711c63b0dce0802710c7611791382e0678e09886a10bc5744e038f9623726fdc6bf0d7a01aa6f8c6890919375e404872a9b931adc38c4da1859a19042f68c05117e077c44a839716262b8c313830f07ab0c2c0a883d49b2f0e1c6d04d4b838e185269fc2a90cc61c02658c397067206b45f84c8b877a0b346458ad8991f225c45a4c73808e388c42e4c47873605c41f54bf191321fec5d9c603171b1c9c172415d82ba01225bbc4330a3a2cee79e86009603071c35f86bd05ee0bec09d806a8edf075465d447b873a1ac43a244778be20b4442a44738d4a17b432086c908ee1d44239862516ee323c4508c5b005612bc44b8b7b116e2c3c3a28f390df204c4129805d1582171c42f847b008d11ce36484770ea219042f686a508e6136c3b788b7116a22645bd86010e86103c70184af107214cc21b48f986aa0c6243fc03b11f11dbe36484770ea2136c239803b0ea621fc0aa86410bda1a9479c86f90f321dfc42d88430ede180444d88e50e8612ac2e380468edf136c207845c88ef1b2432085ed0d4a23c447788f31132316c5bd88b9161e18045f58bdf18e61d0c3a28f390df6094c0c484af04e604c457587950fe21f4c1558ad9036111ce36486410bda1a9423b875111e223cc44c88b908e6180223bc6c90ede1b2432086a5160211dc37c4b0180761b2432085ed0d4a22dc45a88b311322dec5a78b0f0c022fac3a187450ea6094c218813110fe23e657587f88edf19042f686a51e7222dc45a889916f618043b78743084e268444fc5830a7921fe36486410d4a09fc13a8bdf113e1bea3fcc4db0f1b0554568471583ee0d6c117461b817e0b4c17345f7872e0cec3fd889905da0b9406480bf0e4e0b4430186050d5e1ac42158ae88bab1d7c751441d8a7e150409f8b8c86df1974398420b802e006401f419786de065c1c687f906de065c10583a9167621fa1b7c41d13ba10740cb820b06de2cb41a081950b320ea43b187810a2619fc58088e317521cc4328803d11f227621b7c341083a065c105836f13a217544718ba90bed17561a085d516c6235c2fbc813139d175662a838d0b060d042fb436f832a16641d487630f020e341678b0111c61fec58a82e7034202f44e8867f06de112401685450c36169c075441d832a16640cb820b07521d8c3c0838d059e00f420e855d02ee) (ReplayFast.packedGroup 6 0x17b432381df19ce189a02fc99300be262c19683bd013a26ac1f180a1013e020c0408085137e314462b86a5136e115438e871f0c7e1da433886891366267c2f681df181e1b4c36a809111e23072048c3bd128e024447f8c5f18b63a6c188862905ae0b6422b8775130e039c3ce4c0f8ce2303c4d94c578102020c042809d1356315c4c94c51937e264c351809d13560204041808518a1115636386db0ea626cc47885ed0c8e018e0ef88a280bf264c04e89ab0142027c0418081010a018c4db805f0d8e11544dd868b0e3a1a8c62bc9bf18a3209c2c38bbb1291307e04f809b0466066411844558102020c042809d1356264c03189b700be1b1c198845511962d3c60ec827129316bc5ce4789884611ba22ac7310c86196c4d98e6f133d017e4c980a10136017c4dd833108aa23c45d487310c7e252222ac993077a1d4a02fc993077a1d4c03189b70d16264c1de88f100be2d644c7405f98be1fec02f809f01360c94166890b0f1207544d1822d08aa14fa55cc68b16b11e2662f87fb013e026c19282cd1216075411681a118d2261a031c99300c626ec1988ac511962d3c1de8753013a26ac3c486c70d9234744d94063930e17e403189a3013a155c4d547838da21c02031c6eb0f06017c031853d0a7e113c20f8ca70a991e0e1f1809d0d1e1e063b58734813b26fc62b89a30f022ae44cf809d13761d7465b89c3136e26bc2398c6f1365027602f8c5713462ae44cf878113863a3c4d7809d18ee266c76589b3130e307460f409d98ae268c55c899f00be027405085e3138616b43c08cbf136e1d8c4cd8c5108ce26cc3c187311912232a628c781197e26dc3b1899b1572267c02f809d0142178c4e185ad0136122c31f868d131631444cb4cbf98ae268c55c899f00be027405085e3010a270c74789af137e16b404d808300c2018c3758473158a1b144d988cb08ce2d3c68a8751093a1b1c3508e5d0c792bee3518afa95732ae465f4eb382560f9a55cc9bf1f36265c1c3805f18ae268c050809d0bc6270c2d683b70a7e3d4c4c98d6505aa23c447b8c5f0f0e2ae44c3830d01fb03f41f34ab993260f8c041808100c202140318ab9064a3aca7a9c9971f361e044e183b7013a017c05085e30b5a1d744db89bf070e3d4c4c3898b1f120aa47bd4f538f021d744db851b06b626cc6918f529f133e2419789929ea73d4c4d74f9d872e0b341734f9b8f02266c3b08cbe9f33164c2c88aea9f2f01146254f9587363e4e2d087469f23109c29c4f8f86620c42483c2a1120d3e3636d87209f1719ac39b4f89813e026c19183450676262c4c7851b136611cc4d781c70d0a08ca7c3c6d1079a1d4a7c2c0cd05d93e0e1ab8cf29f031b543a94cc38cca2e5602283451729315e4c389bf014202740418081010a017c62b89bb0f02178c3b0875d0b5a270c4cd89b7104e16342ad899f18de26cc3648751198623ba7bfc3870e893df61cc83e489a3134426f86f897330edc5cc4ac78cde2b1a7bdce730ea93de617d80b910e13dde12883e49eeb05ac1f34f7390ba14127b8c6a51e7e18027b7c58d0e853dae5fd83e69ea726fc23989c2981f339c6074f3f913623943a14f35864e22fa77ac6050e4e0ba2765c7631d7b26fc23989b69d5b0d4417c4e91870e286273fc2c10e3539ce47b8e578f0e0f92149c31d05260c6a71cc13d180637ee00e80e091b30ecc16a88d91dea0dda6d0c2fb05ee04ec6d04ded85f60bdc30a8617027613146d0c26b00d535d63bf88b09a7b09d479a4d098cf22d62671c7430e8e1aac1c88ace99bf0d8401e4cd78bfa1aca41bc83711e93346263813f00d530ce2918dec961722643fd8b8d0c092c0628985e092ab19d449dc1f50c6d24ce3578c32925f2b5c597816501e9172e2e585c50e8d172e47487870b9524ae3a98ba110de09dc568492394ae290c66b8a2c9237144c3b185ea922f00ac0148608921f24144c2879492170b34192830a920f0a9c576400f801e3cfa105c00f041524060078dfa9123003c580441d801e1072447c00f1cad22360078e38810f003c043403f801e00fa020c00f0081010e007804290f7003c4aa40eb801e03aa439c00f1a7921c60078cde8f1b003c585406b801e01aa3a6c3271b411c56262844e863f12e424e414b84b6090a018c32b059a338c398402f89a21e32016c00f1ae9008e0d581a515d100860d382d105d1004e1ab831e80230d6c684400f8296004c008800f0042243c01183551265008e765802180423ab449d8323002600440078cd1124621cc017802d067e0cec43d892b121622443b0873c8043004c008800f122e0084446855d120d008648b80130022003c016892b0046242c0188871005e21ec7488715004100b62ab89068047008c016402f8ab6241a016c02f125e004c008800f0e761ce4739888e804700bc49781ad122e052c0098011001e0d64439891b0ab6033443d802d10e2191c4808eb90a66008c3fd88e31d7a1d344474901913a2d8c75e82ec91271a2c58c420d841a2c52019c67517b900b633b8033005a119c2444023805e24bc0998b0f05da008c1744133872606bc1764023872a008a065c171019604ca011c02f125e240401184b1085e224c5674cdd8b721d524a1c29b0e3923f621585ef0c09224e47e802305a60b443b6487787822bb238ac02f125e004c008800f111e))))) (q (q (q (ReplayFast.packedGroup 6 0x188e1de86230be6244a772c397105a238c4788f5907ce2b6460b8251125604ac772502387ca2f3c172502186b600f280fc68f203b0d6c39d501b86a6368280cd019139a0cc44e4501986920cdc50d415d8bd605742f04913872e0c94166875311e223bc47b87fb18be2dec3c3830b061a305c56c8f6505ce247c09784b31225405e2d38872a02b2dec5c4501396f62d22808c1b905ed403e0e086189f330e1c1db8b891efe0f9c1f285910b263ddc575892a9e9f23344658b7b169e3cdc7cc8f4f0d9e16dc3a84f4f8796389c7a7879919c53e664658b4f1e6e23345bd8e270eaa2e842dc879915a23e64671500d8b262bb2805c03d090d2d061d98b408483090400b47178bc61c5c2f250098a16178a803c66d10f540161b582f6915f1d4c5d088ae9eef095c7bb424d84a60932801c32d05ae075c74d5001a00227cc3288a96a003190c32e89f499a32a7432e89fa80bf017c6684cdf80be337a6d0c05f1b4137b602f8dec801f017c007490180be2402448c05f1121107602f841c911f017c447401780be005a00ac05f0029006602f801881d7017c075487380be21ca600c05f18011e3602f878c807b017c01e404b80be012a583c05f160d01ae02f806a8a43095c779451f8a3e148456a4fff8c8606bc587825705c93ff62f686430c013fee19e8aca9ff309a417e4ff780be071c6a58617098a36827facaad077a294a7f9cb1315c63f6c7f8c727061d3fbe51181df15192d061988b409fdb17942f484bf05952d065a087309fd71d745dc4fe984ce04fc1d64fe797f63dfa65fc05f063a18ec65f863699f733ec37c4fe58a963f8e05c80f49fc3017c2d285a700d53f7e62e894696071954581486b80be005c00a801910d5090e14782429fbb017c2248e8f0c26185c4bb84c704d201aa7e4c3631a8e283c50b8d4f1422348c7e44fdb83be194c3144d4f86c6353a7ecc4eb0846127258fc67b163d3f5e07883209fab06ec6bc4fd3826a01227e8c6690c6d3f3e09a85e29f9b16f47e5c4630a913f26506847314293f1e19b89fe9f8b1d8c73f47d58faa1f327e1c399054e0f927e0c7e7159d2d0646b878711962b8c466880f16f60e1c16a8b891efe389c6c8837906ee12cc0928acf04e6063c5a04f158afe15e40a78f149f7f1a343914fbd81de021a7ddc8551cb53ee64778adc9f6f0f1c16a83129f6b0b2c2f04fb38b3228027d8c47314213ebe02f85d9030221cc38f4c0783e6301a7d6c0b302290036090800c9f5732a45da8f7e9f5307c41174fa783fe18da7d2c3c71f472154477875a9f4313c45eb4f9f8ec2282a7cdcf7f1f132ed47674f7b969e20cc3aa87510af20a0c26c88ae9ea7280416a89fe98630c946184f299c061d0a765ca3b035a279a4b5c96b13c93af651f86a514753a2650189ff138e2804736c32f07663b7272eca35019a272a105c05f002a082a693c5ed1a4d33162f68cc49bf32a346f4c55713b1349e31286470c8227da5facd2717ea29ba6c1c1f3063135d646d8bcf1cd932fe0b18b06911b0a544464cb781e6152a658c5571391223602f888c832f0b7c0cb40c3840e030a08fc2df023d31ce04c8c72832f081c0cb40238052008a5c7c651171d065616f8194994f00e46f44c8b864a322a644c3411d11321e4988df8990719647944be78cce360a460c647118125563718954805f026401747f980761fe25d2c24b17cd1e261468e5c833713ac3c4414b8336052a43dcba500be005400c801710f52f5e02f8bd6911b005c4464c7f878e364263dc01b038221c263bc397064a31fa637c2e505da0b4c0694c6b817e0ba23c1cd3d0f0526ae00d80de934721c47bc801b0525027633e8b2280bf017c4d1809d18d626aa62bc38d1e89314e066832905cd31461c38e34986f0ef45868b9c983f16cc5934b678b061d0a4e1c397194526be1c687448a370ef4485405f80be146a4cfc1d516cd017e04e89ab00be26bc65b8c7b133d017e02f89c2983b0e1c7bf8c0f97f638d25abc327035a38945ab8cc8981b066c0e64bbf88ce2fb25d9c39719622b2647187448fff226c3ff49bf83de0c624ddc3b3187d26de44b8bc717651d36352874c93670f9c1f582750559266e1b08738932f006c0cc88709327007c228498f859a0c3a4c5c5f10312180a36ccd750db1017e02f851a930f1b543a9827f128d017e02f899f013a31ec4d548ff861e2efc10d4827803a037a02fc05f133631bc4d98ebd010b1d7c5dc4081992a1d4a030c68b0e75017e02f80610102146a041cbc705d9020604e89ab0106020404289870ac2267c63789b30d9226dc4df8689132e209c39d83b71d92314a28dc9bb013a320a04fc24f0559026e07880ba80c3017c47f863f0bf2018404d809f1376146c4d9864713160d6c61b8c1f03a1146e04f89bb0a3631bc4c5865f133d027e31f865d0c86196c4c589b31592267a04dc63f013e026c4c789bb0cba190c4c589b306a630324c7c63f060923fe64388fe928f17b431348ff928e26ec47f89b30bda017c4c3875311e223dc62d87870c4e075404e89ab07c6020c040899707be3c2c47c898e91ff017c47f898b0a3626ec4a3c75311e22ea463b873091ff017c3a988f111de23cc5d48b7b117211544dd89bf11fe2b64678898f136e240e1aa8f0491ff1a944db8671120511561a3836e81431aa45674091877a) (q (ReplayFast.packedGroup 6 0xe7c7c9425b84b6303243bcf9510ed465621a86af0c01464e20b845c9c0f1b4c70346f5965a1bd44e85191a09a0c6a815c0692055406e80d90ad2251463e1a383491389463651a8ca9149144ee89d8a00a31728fc56e8a28a31316842cf8acea0770e1c81d5187838e224430c51858c1a1af46d051838d92289a57dcbc716f626bc57d8b14a3030b5457347a1825e1e828bfc38d059e0dda749c3411d2545f62b289c6a2f715944e5414383ba050a8bcc17115d945de3aa875122b61b248ac5163a2c62ac28bacc5f121545ce5dd875287ff17841ff85e2a2bf1e643f782ae9a53457c6945089866a42228b8ca55072e284a6b7cd6f1cb145be5588a41228a29528b6c9ed03be287a87ad0f5148545ae4fb8aab153228fc50889db035a0cfc1064401880e1ccc2005169946627ac5318a1d19b2291a732ca791cca2a4a8b3ca6114e2156c4eb5165940e06b44f6516394560ef452a5161949e2e74512515f8aaa156452f515d89ce13d438f50e7a1ce27ea8adcff51451456652883bd144d455e3648090a2ab11cc51d4d979b2e2aca8a9c1ff0631454687b8292a29f3d4c5218aa5155627ec50a8a2d21da077c3648add064e318a8a6c1951422283c4f189c713fe077c364833322970f1c6318adca2931b243154d97948a2a9c55689fd14b2365c5174b578d4a2d5a8a3ca9713ea294446d8a0e983b1a9460e4f899f122e228a2cb89176a32a28a1c6c9195133660ef8cd8a2831d1c8678a01182e28c2890d0cf2242280289fcdcb195144f67678e4d0ea144ee6548a02a27328cc1db8a46a26f04ac1f5513589e211ba899cfd30bc944c651f81951421396672c8a44a25f28f41db8a50a25b0ef45185111a2221d42009c03f0082004a895ca17067a2962726ce4d14a544a61a982f6a24f00e4315512586561382891c3770df3053408b42518e02094437c47c386fa1f0c1bc5121872e28c288fca4113f22a8c5548a551b2e28aa88ecc5f1021446e82381b0a233294c1d98a28a14f429c4f9511785aa28aa270c4e10e61445619583431391444e51d8add1449444688786c91452359451f510f947a3594513510d83da067a778cef11525442e0db819ea2131a944d7510783860bda882ca2508e628a2881c47314a544064d78a0aa1ff28c41de8a18a1fb05fc48d50fb871a0df287cc54d21ef02e40164c5d98ba32a287ac3b314593d4e6668f52a1e70c6c18c803f03f2082a878c3c7143d43be54889dd0aae29da876ca43078e28b2875ca3b076e293a874ca43076e295a873c1ad14292b965218aaf13f628b452b833507662b92872ca431526295c50a8f0913bd438e7448a0aa1c30d7c17c50df8cfa1a2422750dd944a0cac50650db82c6082a86cca4118aa284a573c33515cd435e2b089d0a1ab16645224b9b97362a52869ca3514f6065450350d18d8e18f21f0c08b07c1057e0b1815f0176021a867c38d070e280a572ca43145a2a945578ae513f5433651d8b89149d432e3b58bd087c302341f0474d8e9a2ab2864c3310e6142c654d8ab1155e42c455150c7923e244a63cd02518f141be167906ea13b2904558909d13f142fe85f8a42a18b12e4210844ca18728f43648a3ea183290c55990bf93f6030c50a50bda04a0bf285dc0d7017542e6167838306f13b2e7658a00a16f0d4449350b58ebe2cca859c019002a00b277fc54b0a92082c078846900852af677f8ece956f2adc515832514a92ade55b8abca16311cc55450af94f2155454950ad80ce01a41d650ab949e0e5c50650a9837a09b2853c2a9149d42963b58738a147158c4f04eff9b963bfa850d0190e61427e51a855d139542760618a12a1371d8c38f5099a12a425e2cc8a42a12b16645228a3b147a11cc51f5093a11e03740de806a8fcb0b3c3f24b57871a2d5a848ca8d147a29445078f0913b13fbe7f789f0a11f4094846c35105ed120e24185488e9b27044c089fd153e2a9c50b874d145d422e2ab89d6a1130b345735087897a1132842c4ab10f1420e552858d150142060338069075d41fe0d6833904352d363218947169a1cc21e1c3c3078a2b42441c5bf0b7a005c441456d8ec615b283ec4bd098617aa15ac2b507ae102283dc4bd059541e63408ff6a0bb07c482e507781de154283ac1bb161141ce33786369b4f043c6d34c7d828e31f2838c66d1fb941be1c689af20db3d341bc506b82ea0e5c56d89b2a0d315044bb80dea0cf174c29e50659fc214fc43880dea0c70ad41144b2d8aba2cb2830d0490c6d417e1cb83e6a0bb19bc31d504b88da0f641eb904aa0b711ac31e5059859617aa82bccbf1f0541560799048a0a72b5c2738d1498371c7c3518c1a9107005400c8882a0a30594824504f849a0a8c10f504d87b22f5c1a883d704160c72825c0172071412637386e50415411e3e88790a08b2e1c10e504381d61c72820c2a91caf395c474503f86a633ca81ec16b15d940ee1548cfea07311ac236801500852f361a98bcca06f07fc4478550a0270e1c76e90131055360e1a98d82a06b01ac225853c90e3019c09a82cb0bc5038643880e100ca0732819cb7b1a2140c631b81ff10f540be7f0853ea05b070417d502b8392368430c47d58dbe0adc38e4279831209e412387d4a0530a1c16250278b1a15fa812c3a7074a01aa489c39704e60f941728f6504121f560f487d50365) (ReplayFast.packedGroup 6 0x223431a44ef8dca21ea275c4ef09d618d295fc63709e618ea927ce39249d440e88190aaa57b4a7c4ef52bb88e602444fb52b98c9a3122462caa7155a29645178a1713fa0e5c15481df11894ade15489e4a56b2a945598a57145a28544fd921b24ea0b34959c1df18c5440e8818a50a563077c957c6c918c5489e5fb922714c1348669080eaa44f489c54b52ad8eaa4aae5da8744a55329e4953ca690ab6277a952c26903a14a8e3458734a54328ec51e8a45147e11cc5214c53859a314a94fc9d913b611cc4eb529da2b2456c1de929ca4cf499c528529d88e6293a94dc86f07cd4a6630b82690c254a5e5179105144d482e1668325046d3ec65078a17142a3ec450651a7a1a6166490591a6a52b24b44b789ad15d931a650a8a2d059a285451689df065231a215bc3631a4508c615b81f304614a4e0ef89e8a5232acc9478c6119d53b7676e8a44a51f290c52b89fb19b228b2946c68b20394a2e94592850ab62752945d28514bd082e079820aa513274453c8a07250f0e5c5865285a50a296c2ab89cea50b154c86b5225859a4892941c48b091212f428b5203a40628fa940ca4f144a33644f9527f861a36e4896527d8d0a0d84931527b949230ac50352798aa6299293bcb1b17ae2e2a923d247154227d43328a629a0f0d6c683473d86b61cf293ac325065a278a615c325185549ce01f80410639318e6318752846f08dc3a351d9a3b229ca67cc6c119f149c603281c90f1949be3938e9aa4db0d6c69152558cfa39a2917c2cd064a49549174c238df6308c1f5522f859a0ef4192922ea20b441451651d9a3b229ea935c873213549a638086a7008d499e8818a4e9b370b546cd52658d0e3fda931c1c7248208cc1178287040949861af873aa4bf3afc677525d86c2348a92dc1d511f149663b182b90d6e1b7c38d52579a86065292ac6231d3531163908c450e35494e4778ecea4a32ed46b2524f86762722260c4c10a2d48ee1da90b8a45b1aa40d78b0e9c0f191c7035225872e48b2671ce2719c5473e00d9224a04f1474813506b867641aa639c91718e5390e79c8e428c4700e4311492b812e24aa67ac91719e90ff61a883fc918b0c94462500b8bb2402a150c6410541457e04b915e90e304f44384ff383be3fca7d7c643130d030e16f80c283c317d40f045db8bb63eba8cfc647233d414e231905298af0b3c62b4c31859a30c215dc2bb239d43ee16790fa856b0d5c15a488f83fe223a71cc3e32475301e1eb8c06956f0b7c55b44218a7638e218fc421063d017e135805ea49b025404b83ea83c31b340f08626a4971b2c5685249814e1f0a907cb8917f63b8276eca59152a278472c8a2f13fa483c76e43fd838e44a41fe8232a48f491c329864b13ed491e532864d13d549163b0873ea487071c8945241838237b291fc557147148f60e383611bd948de1db9236a47748c419789c6a47307045844c5d94ae2acc555921b18ba22ea91bc387059e48b291ac5e90bc204e4919c159009148c61928329139947865498a8b151a478454a51d9a3b229c2917c8351dc948b619d80cd108f211c772522b864a396a914ca470ab62732913c65313e548960788292a4470e0c58652218b3228f290fc327067e2722462c8c5121548768988aaca4372aac3648ab2a4332a643648a9e9e6b1a9479a5217839238ba889d113153d485604483d92427080c47c5211a1ee249a131c26104c60bf267dccfb0e8545565229155147d483e4008cd8a41b3184188520b8aa628ca878c01d01e941b68788a34993f0b541c38f7f076641b2150c2a10d9a327a904c1c90c31481e51f89e7189228c2902ca49140631a44e652039542294c5148cd913ed48060e38936a33b12bc8ce51ff941a17b4507469f8d3e067a8fec92d135a2a6451d8a4f168228928fdd0cd23f31d0c3a38ebd0d4a0e1c52951f5a3ea2a8a57eccd915fa3f6a8fbca3522da364450f4f3585aa0e3479a51f599b228aa8f9c3411299179e0c085e6a19f433c3a251f195c60c428f7ca4d171228e28f6c55d14f530a66148aeaa3d747ac4e8855513a947ae2b1855d14dd47a650083431395479e146819d040947961338263045146ce8d98a8ca3c72a3c2b189daa3c311cc54751df8aba27628a1caab14ae450c52151dd826a04dc17c51db939627345c489dea3b329d42398a78a3af02ac06951d58aca27828e9c55d13c147462ac8a6a928b251454a4e3b82ce38ea7d7c2b90dbe3eba708c897178e384442a51cf86ba070c114401386ae26fc4b98012a39b0e0c19e83e4a39728e41678a0a936704ac4d951c9834e1f0a8d2ce9f2349471e160835d0ec6409420151c58b361abc3a14e9f8d623a7a78dcf1b148d470e23d8acea3831d8c40f51bf8ab2281a8deca3d1712294217fc13d05fd46ee43785cea373238c7728877877e21da8dbc351063146d64608acd234142a611f90a8a367158c4ec51aba35629328d8d1ad147146be2b18984a35b158c4e551ab8ac627328d4c095012e0fa28d3c5991471469676f8daca347216c282427fa04a101213ace530ea609d413f8216a3431ac41cc8744a1e70d44231845f209a25cc879519f83ba1b544a3519d89661802759c8d70f0e23345bd839b1d661d1a78fcb7b112e1abc78f8ffca33700ec01c8628a33315744e651978aba271a7bec2a31ef93e4e2ae89d6981b))) (q (ReplayFast.packedGroup 6 0x2c8c7b48a4d14460ef4549858523de23745a787530d8e39bc748d28b14dd396650d8e91145935be72c8d6f21fd1c162c691728a2b28841de8a4a81df03bc0e08e3281df19c418280ef217619c499487050a2942ee20f9254a0ef295c2c68a489cef35bc6c84bfda58e2ff228ace77265103be3388041178a41dc077887b002a223423392c70d6e1452821c3870e91352e67688f118be0c447db912c8a2b1c7438d875d0a2903be3388bc524ba49c4591808901de0b0c6a58b7521763bbc28a9042a0ef19c402086370c761b8c81c80ef16ea42ec0759076a177046485d50778ce24b8c7824d4b81de18cc100907702ce2e2a382ccd50e0a352a971ce2b178a070417980411e0221ec00a84670dc64b1c9844f0181de3c042a552cf8f361f8c0458fe29c830b3472050e59566486c3a8506b8e861d1c25381230a41379e5ce83bd259e23c25b9cf531bce16b42a580e320d645042c1853f017a2dcc9b990e3944616bc5104b73a6da2dcc871506b91c64dc44744de79bce02f429f8583268d363e5598a9313be28b450a8a5714864dcc78540df81be358629f85410986113c00e841f1b1e1e3e07a81650a91037e3c785ad0a92152c05c906901be107c033844e8f1f1cec1b1832321ca1e3c5598a9313be28b450a8a5702ea0ef49ba83e68f1f4dfc3fd88e30fee2d3c39d832306c643946b0873b06c6081c971916126f211ec5ce8ad9182e24444c889c914461abc2ce878f20d54dfe39d836326fe2734526873b06c63b0a9bfc73b064602f4971937526fe0b9a9bdc5611415439605e882d10521fec5a790e526f6280c5ce89fea6f74dec9bfc2cd1ad54df62b08a22a6f702f441687fb05ce4dd49bcc9cd26ef291c2b08a4ca6eb0e5c6ff50e594b2285c5178f9d1565379e7a990e5105a4dcc3fd89ff1436379c50c50e599d623c43fd90e321d24392871cf5321c60b9c1cb838d14614dce4148b4f105a317c67588df24fd4dc662f878726d94da69b48fe29c830e0c7208c26a6db3d4c9b6536f82ca3f8a676cced21fe1d4a9b6d36d24fe27fc4e48a1b1e1628629b6ca0b149a288c1de8c2aa6d7441c035479b8f36152a9b4c08b02ca4d9e3f18548a26b150483480b9003a152c89a854c81431a9c05043d5954e193451781df064e0b344e089810e8633ec4718c5f07aa28bc55381df131d4d960e4806aa6c707dc58f5361835a19643528bf0a6bf1fec53d8c15059e29129aec45708b22b4a9adc489091a13946058516a147428c54a458597ea2a1c549858514f14d665e3885508ee0bb4169876d072a2b3a423c397108d1cde33c8736a5ab19e496a517998923284676429d87ca0f9c14e917897bb2f74563935787b22c1a9aac47315050aee15d806a845f06e40f7822e99e733cc0fb8cbe98d70d0c1698c6aa6a713a427a85e8a6a34d442248976a6a303740328a6b269f278429f8fe10ac22a529a6c0dd06aa0c1417d82f90c1e04fc2a2534b86be361a9a4c51d1511482e1b08a1714f60d6c51789e1019a0d8c52c8a8915660e5c2c6920aa68f33ac5da91409ebf0e5c1548f5f07c94d1662f8ee4a68728dc4d78a08a68328644d789fea67f290462b8a12a67b28dc2d78a38828b051c0a2830ca677157c5325321a64229da99cc32f13b94cde0e48614a66b352c4c653338ab229a2998c66f1a954cbe4e58c5314014cb64f4834b13993c1e3558f0697872f0c185532b83fa20c4399831886130ecc1928308a65319a431a527ba4f6287a8c4c11703160df2671ce272312338a0cec19d04014c9e0ef821ca64b045c1be532383ee41ca989c6610cc627aa66dc21315524c4c54c421399b6084c4fc52f3a5e22aa454c865b14c94bc697992f114cd4c86533843315354c7e51c8a2307662932979c65525e54c763c681c500d51f3e3e781b0981f0e1c60743af8cf224ea135c403081240941358137075d4c6e97d8a632633196c54b531787061e8a973c67b25cd4c569828a630cc22a82043c08701de152a159d0010e6107b6159868d03da06dc1154f33931a3ccc4c453138cba27da468ca991516275c4f990a711a2293a988ca9d1d7227ea7fcc05f1ff14c3e54e8be315493f1e88a8fc7138d4c36336929896bf2d7c3984285850a052a77ec7991df94c2e35186a08df31be41be53098a2a1c72983d2fb0c9e194435b8d4b13d52fee7138bfb1f854c16324864f14c94c0e3e78ad0a6034bac50a52ff89f62c5297ec1bf0c294bee321864f14c14be6324866114c54bde81c8634a5eb2a7450a8c8913f54bce3308a60a5e3195c54d52ef9556195454e52ed955627ec6248a56a203440451c52eb948642e452b52e98cb619744f552e783ea18e26baca5713f62a745218d7514294b964ad89e8a5c7282c4e3856114094b8619c89c4a5bf0e5c90552dd91322e7a96dc6591ee14b66186880120bd451e8a38a3ca5af110c6ef493b8dce24ea0e5cb091bbe072c034844ca5ab07dc1ad92d3997e33ca275ca33147e19944f3442389d6108c43d40e181c2249a968ca3f1b2228a26ffca691bfe2a4a967cc5f18554b366048016992b32543a852cb94ae0ef451652c989e213d431a50ab8e8e1a9485552c785160a1c31b4291851a0a4431b404390f62f5c583863680830104021863aa58b11b42a452c3941a0b3451252c194f629ac2ad89e09c97392c526487b8c76) (q (ReplayFast.packedGroup 6 0x31e478082fb06d6046c04d478f805a08fc3c750359fc240d2877cfd71e1f16fc2a581590bc51e3e0cf81fd0c621e3c2a64d0b803a41c46ac893f898a176648085178c2a184c0e4844b00d5131606e85a70a7d11464e2855d13d90bbe78789da803b02e449f854d0a9205942de801d1fae03d4100c6e71df502e68f590ee803b1bd49de867b127e1534078801d0172131400d82010a9a03c401e854902ca007405c93b70036342c90882fd06d6096c0e6806904c2114424384e70a2e175c2ec8fd7093a101c14b86a0840300f42a4854d02ca342c908836b05de42f41d290490c7a08043c4808d0d4212dc18f8486a77b24fc6afcd5f0a914ede33993b8898b24fc2a686f50a9205942628d0b8cda4ee2262c4c5127e153400d93b501e2006c1b580e0898b006c49f854d0a92059437a93b7007a4ee433693bb277a131468553bd817242f29ddc26903994ee6964887aa76f006c9dac93f0a9a15240b290490c6a18f433d81f5001e356249fc4670deb1bd44ee893f14ed462e8c58aaca7434e8453f52518b5e49429d9c5af1ac94ec633c835d0e754ebe2d78a6ea75b2a7c54585af14fd4eae48b892ca7531b949d3c6e71fad4e8e4f08337145d4e8632a8a82a6d72d9c88ec4c5098e14f2737d04d207d2d9e1ae8d87204a4daa0bec17d0db62a54558855f1cdd200636d80690d721c7425b93a082fb19d436d8ab1274620040be86b90a221c720becab127464e7c517876314b20cc455986750db6447435186b7153e05f45b388e31752432432d8e6f9cde29aa0bed39f145e1d8c52c83310cea2cf44aa81f1223a21cc38986db0c6a05f481c539d9cee16247bf417d82fa07c49ce511d8ec62cf40ea86db0c6a2acc52c8a2f1fb21a845228d6f046a0b541c38e77223a0dda400c76310014e869d086a0a73b003c2f14801a73e28bc52c833115660a6c52c939f145e291440081d527394e8e36d86750c6e4e7c9d182c115620a6c5178a59066207549d2ca59145e2acc52288019b12200473b53a38cea1b6c55887210a2647568ea8a6aa7431e2459e539f83ee4e7633a8b3c95872b0c53b539b8dc61b847eb5399801e15429cbcb7b0cba2b443bf8aeb11621abc78f86d70e8612ae2558cc6a72b2abc64a8ab0a0bb2a7432c89fa9b6314f429f844501ba01aa648ca311922291c6d88a5320324e545628acb0e6225445278a510c7e27a48388a4917b6119c58f855520ba152414a800f14994e569ca8a58992329646d88a532032324451893959b62294c4cc895d1232295c7a78a4a9db307546314db19b622c1e5838a469b6336c470b8a509b63286c51882d51b6240649ca8a4f0bda190c76c53958d6e32bc8ccd199149136c65188a592032286c6d886f711954e4e9c98d649b634064398863f160e291c9ca8a491fba293c3218a511b622cbc5e28de0a72b1474525539391be36e2834c46f0fc600748344f319e6205729c8d1dd00914e3e0cc82009b4b14747944b078aca2732010c1a7000e0084172812d1b492b1e991804103ee2b1c583816306394e3601b8039131e255a141c75105061d529c5c6710cf206529c4ca2f143639646b78e7319d94e1e3418d550892391c66f848d0bba3a3a9c2c6f107d54e0e60a8c531435258e525896313dd4e062ad8a32a6ff131429e537586aa0be29b8c4670cee2b5c6c5cd8b25054db63528d10a61316bc767481985d20b94096825710310cd619a81df18fd4b8e59386d309b618aa948c72705a20b4c3ba8ca70f3a1b5431342c784ca0b1a945c57f094e1d0a939c33d1dc9096612c822ca1770dfc677824904712ca6160868d1a01018e0ef875318c623c439380628033355434190bb0e69005e33e8b28802b006400b801524e544b61de8325059a211a85dc7330bae122a859c50d1aad3f9e28984869faf005c8594d8f889219fc7344bbf9fce1ce2497ce651b1e3f5c85d86711e0a2efc497853ea1771dac4d38dfe9b1f363c1b08ab921493f9e39d868b0ed5363e5168a1514ae0c946c74fd7954a2a4c6f7929097ff130c29f4bbf8e763f5c7f3836517fe150407784c3177e113a7ebc6711fad3f9e338892f1faf0d846a783231632363e5168a15059a363a497c92f01b63f5a497c9df1ed224bc5494fd786ca1d7c39a413f827e16aa7eac8ad011e08a2410c5a51041388e53d85971565248e4918a4305aa28b26f0c54702ca21ea6afd2c910f605942a64d4386be23e45b581fd01c12fc6782835521752dfe7f38d8887bb388c6da4041958e11ac0fb866f257e4c8c7eb804107ba3f541054b238bc217a409c8048959b1d846a144d796fe1cc2004c009014e409c25a84d709252b263a18acd1c49240e5f88ac8910f3da46f08a95225a221c2d68de115ae357a443cde11e0a337c4818671164644b452c81752516221c5bd8b8914894a2e2e7856109ee31b4535512d93c23786782912d19be3da46368ad7165e14246f0512d9e0a0d543388b231ade0c8c4818f69225a47bc51c8a231db72dec76d512da25a27344e989cb24e316bc7c4512d8ac2291c9078a329b0323745a78cea924f36045594903920644b2070c92701720382896c67116b244b2497c92f1c3544b62c190bb0ce22c8c0778bff0a7e14f406d802d125e302438a844f00d212f416188eaa17742ec3388bed08ce4a1287fc55714f142ee7b48a950ce2) (ReplayFast.packedGroup 6 0x41b68b6906ca2f32a0c4f78a3714961b248bc541da10629ca947c74322e6238c4748e4d18be1e1c90186c9147a289c62889f498c32a949478c6127ed506e1af8f18a833388c54a5415a1825054a0bca4514f627844fe8a17067e033462b5415a1a6155c9f2497392e626fc0164d139e6e0a7c68952af899e18aa836ca3514ea29ec8368a1f14e60b54957510d837644329f2d3e5138d504e06c8a1689df13bc7eb4139898e1014201813904ca01aa64dc587193537de16685ed064e191c6fb54118c8e077c3ef8803114223bc10b83cf233e4b8c8af5345a68a242a8fcc32d059a47e2705ce0b05d92ba62bd857902421044574540f98c22bdaa06c3c11ef547e60d68d449db72a6451f8edb23f12ec65d882e49a8b3b941cb8d44a81711ac3c75409982e3c7489649c39386305aa03c67708ce2f6c76cc63b0d8e3b6281bc043257e4b2481b53b9a0960f6431d93b9206f0c5c81b540582ce010a94ec67709e9440e94e91032559500e39a873b06c61daaa00c9d50652288a71cce39139227fc19d8a1aa49f280c1de8a1689eb13d45ed4ca395b20e5c9278ca2a7ff11ac31a53fd8aa649ba031c61d1406278c50b8e71077a018a564c66508662b229b0c33915b60e5c9b088e295931a9456453fb86c6351a83ac68520e94fe61e38ec89cbb3d4c7d985991cba08da82cc08b02fe16fc7f643f7a1020fdc09f9058a4cf499c52b53f7a2862a929fac9c50ab627aa6bacd7515554fce14b8fd6a7e3156c93752bda57a27829f7c0cd248e305c47188670ff614e47c2855b084e06845318a6514d627ac364926f1a56398a9f6ca0727d7156c50253e78d5a0e6473053e3a182434c91893e727c6450447188dd0ff62d3c9f48a17140239c465453e9872e30541679380a5c34fa44e692e1138d4fa69f4833f067627a29f4ca03068a278a9f3c9c713c24f960ca89caa7c716344928969134a28245449237146d48c69148a489eab1cd47aa87389d234a147484e399c7248c450153e183e22c7a9eed3dd14c54f7e2ad89d2a7bb156c4ec53db8ab6271a9ecc55313a94ebe9d78a6ca7af2a0428e8a72a7ab29fc28e8a70a7a727bc28e89eca7a3274428e89d2a0db41b453d53cf943e4f364e493cb8ab628729a4ca4b076e28da997c9e70cbe28ca05dc0bb00594c0e50c932f146903b652282cf142d00fe076803ea2c34d2453d44f58cee119c56b84f50f1d3d6e4ca895900fd13c634c8bf90d2629842788a9c985341f47a444f193ae2a6454f8a4f068a011415489ad125a18742a58b750a9a16b427886311fae09bc7ad86ad0d5628ec875838707ca20b441487e10ff62d3c6b291611baa2c6c3eb8c2914193d6e5278345008a0aa47ad8b1b141a398c56c86cf11c6239447487e111721e1c10f8703188e3d640d484fd07824a527adca4f068a0aa44d6896f144a45841de88f111e623dc7ad87e118be22e43c3821f209e400c37d83e9036a1b3c0b593029f6b3fb403381391f6933e633f8cf89d833b044f153c9832a279a6e5c3b72612372c7334f2b86664aca266c4cd1e554f1e372904c9b17362c2a452838d0631b42338eef09d24a0a41bc8370af53d9e3328f66a473007c91c50878d0a310a06bc0d7005912062409086a78b107c1ee47858cca0d141548387076e1e145ca53c3880a102c14482c49ecf3d9c6508ca8a69f052c35052d383ee19d496940d99fba29ac52282cf01b227f49e186a30d7e2acc1c689af11c61fec9a78e87817a3a1c17353c395662784522838d0c2a068406c89fd0e6a3f7453582cf05be0cfc17287fd170e1664736c75d0ec22ab46618a5881b329149368a2f1cda184c30a844b088606840e281bb00d600b406c853f0b062acc9e1820c9cdb291435186bf156626bc47188e90f0e39b29e1c32913c139b63fd8ab31a462784522838d059e0c8c1ad836305ce28bc52c80bd1cda14fc7f08a9487ab14041ea53598e761ce4344876a850b1c6438d850b063e0a1435046df8dba1b7c7eb4133867206b432385ed112e2f1c602860502660ba4258842f0e524d6276bced70e854f062f685f103d110b63b8842d15d5375e16a8dd71b2135363728d4c9f0b0e5c7c253bf8552196410b53bd88da4b242a453b7811602341ef484f8bda10bc21a802b18b614745ef86c9117620d48cd8751032223bc42984b50af202cc26a884ea4df29945348a6108e6298a90acd0514b9326e2d78c9aa42740d429f8e8b23d703640164efd8b6a3bf2881c397220543968728aa4a39f2a9c52c8a2f13fa3364522502986aa0a4c04481632425384e8148408830b47740c24d7b8cd6081c3328c5b152a384c8f5835f179249bc5118d7b03aa0c7418c83f9209a0bdc17c81c10c1e43dc681c4691a0535ee335835f239e2a3454a8e130c5646142298d7b0382183c90a802d084a152424d85c09af7268c6bd908ea4df19945468a9518b63194393926f06662752937cc5f15ee0f1c51c51eb952a384c3358a8d0cca081c62d8c5f0dd629348658a231fde0cb49378c64a2171b541e487528bcf1d8c2f34deb9fb21a8212cc5f31bd506de0db825922151186230916f887a1212780d16f155d0a667eb81fb04821b9c14c4b178b7e2c5a6f0c1fb1af218da685c46b18f315242de878f8a9a37842a4409b803a342c336866f1ab2131481a8069039238bc221878f01b6)))) (q (q (ReplayFast.packedGroup 6 0x27444e98f6d13bd3a5e4f7858d13d9398683b8a4a9cbb276c4e689c51b86272a721d1df14e537e60dd822904561a1c0254dc195961cc432889f69b7f2acc90d924f0ea532861a489de9877328461d4cfd8b4e14fc09a8f428b2b0fdc55789010b2a33f42d38e8f15df2bbc5344cfd8b2a0fdc4808a93155e38c44bb459594f20fdc2ca4ca38ace29e24e1ca89145e29ec52c858d059a0c944e14c7d961a1d4a5ddcdef21c90fde5b683f7026e1adc5dd83631aaa3a425ddc76b15ea3a421fbc1370d0a49b45b686b716f21cec905906d1ade0fdc52193f7142a28b452b922313bd0fde836813724da1a147a98b6d0d6e2de439d920b06461a8c5dd802907ee35bc89092cb255a1d142d688e311d22dec2a587fb18be1e1c72d80e3260649ec9c691a9246e27225ddc6a30d6e41b45b681370d0a2de4936873b24160fdc7a98d6f19464b2a1fbd22507ed2db609b868520da240435b8589226a49b43cd94030b4e14fc9678fe30b7e1522462ca5d104715844e947058ac227222c4c6851fb904de48085890e0a169c74781370d6e0f54351924710462a9490d914319424bb2411c6b712021624382906d0d7e50ac41188c492132824483c195146d231600d85a70a7e1524832813509ca178a411c6b7026e0f5483686a30b5a44849558751227a430a382c1370d6e2404a0f8588826f240409b858906b225dc305873a8b1341b435b90c107aa04dc83686bd0d6e1a8c2c48a111412283c73889e3140e16347b791730c9a239446e83b111722d3c95c86fb0ea2280c14d85af06b23e7c135458987aa04dc35b86a30b121a0c3828909104606544fb89db15062314066833f0b1a3dbc47188670ff6355429c8359084e294c483861692134f5c54089f5283a27647b780cd067e238c43387fb0a7237e421385030c2e2944483c1a11f09208e3418901023a1adc3518195118a35541918359104619344f79423138a27a42c688e3019a0e5c43387fb05da23b66e6853890471b2401e882315b20e5c73188e311ba33fc67e89891212253c4f789c510ce2d3c2c680cd0a722d143a984a90782241a462c51d146d208e36486831aaa0d644e68a4b019a16347b78cfb11c613dc4338f9109191c1609b858907aa1adc3518a7514e627b4364864d1cc63a5c5244589a0da1adc86986b7248e0f5409b86a31d221624382858d1ede238c47288dd18b622e45a789d9032a276c4f386c90602398c79c86fb053e208c2818a5090472d140ca91730ea205541e8882300fe00ec8934705950627bc54086c91cc6140c52545898d461adc09b83d51d22491c2ad850314ca298c4f59439148d15ae9ec89ce87ab04dc8368901023a1adc3518a1701b20f548b08a7b15122acc2c68a6b142e3704559874311d21e1c47288b9155a2a9c4fe864d138226042e1850314b250841cb8e6306720aa47af84d30d9a4fbc63e83ea87ab2404947941281b32a24351868301b227845598a7b0b1a3a5c52c8743072e0b169af88e2826f04dca1786a30d6e41b4462813711da1a0c5bc413f93de4ac45404137826e231483689010d7a1adc351813f256a0b141ea8aa7142e2a244fe8a2f14f6163416683270e86162457b43d5858a4ad41fb819507aa28f21fbca091ce21c1450343d5858a4ad41ea86c913ee28a453a8a83243e0b347928f6e87ab1d848b9858316d904fe09b906d0d6e04fc162cab3142a2a9451689fb243650ea09fc6b7248e04dc46283e320da1a8c2cc813f267a1d5447888ef11e6317c5bd88b9058a282c5468a2313e20b346df42c59a222a0c5408f1314b904de2b58e43026e3a4209fc3d5156504de09b8b79118904de721856b118a41b435f89010d7a1adc35183b1229e04dc8d3818108020b1404682cb1f6a17ac2d6858322f2505c5dd9110826f453c1c0813f026e3984204832307ee161472e917887ef0fdc2f584e70bc93986923829b058a023416585eb21aa488490e8e6122f1453e3b091a69c8715ac462906d0d061adc35187350ec223b62cc9415147115aea1788c520da240408e86bd0d6e1a8c92392b521aa453c47688e511ba22e45a7911121c605543a7856b078e462c791891512b2390c51c52b58ec2169c5b6c1811e850f565568a1713fa29ac49383d51529231683686b70d4650dc9238d6f256a23145b68e4d14a2280c4f48a1b28770b3419392b296db23145b6893512ea26d45508a1113ee28a497081df26892db64628b6d13fe279451394398d92398a5b6d27516da018c5074b6d99160e5c0718b6d25594b2e7268a4b20ee45ca927d2cb1565489692789fe9feb24d44ba89b515562ab450889db14523fd49125437a0da50da912ca53244a29d2a1bc3651aa950d651389f514a238d451e54339496147452454319412315c51b542f8d063f72a16c5830a8950ae2d39212a85348fc4e554278766404a665cccb139a27a41998a1aa2332aac5478a3f13b6294c88c9013150550960e0819ea84727ec4f68f6f13dd50863268cc719f6393452c506d920241b49a5906d12021adc262941f8ed61cd4947c60b12ed15ae2b589f081f3317c3f08333043603e4187506d8d6e1a8c92e906d230a1cea8bccab314862a944fd89df21da28b416a921b1e5545b654189ef1512274c51b8a4b0f0a2972836c32306be0d546b78d9718c24a3ca0e906d0b1a2a0c4f7864d22f1) (q (ReplayFast.packedGroup 6 0x3da42c189a725ee4c0e710853d098a057425e90e4a5ef00546bc8a3511861cd433c89e70e720c8c5928a3b0c7e3da451f858314023d4c765853f0a7a02f421382e90ffa226c71286a514854ab633c9402a48f199466348c39186290a91fc6770f0145569b08a429af3290c2c68a3698fb005407880f303fa4182574c761134d005600a8a35146e455400a8a35139648fc9568a311396491c5748d790d0628f452286c918fa0c1450c8d6f19da0cbc4788c5f18b64ad45ac89e6a56b193457b872718c931f69568a3115d235e45228a3d248e1b244e58015146a24544ca8a01019a0cec6aa8c7d14860d6c8908c1713ce3254040823711c623a432682a91cc60efc3938c5b0f0e311c9f386ab10fe1892956cae91af21a0c5bc8015285228d2923ca3f002a28d44e5923f1fd635e28aac58d148531f657492d9147e272c51e8a01255a31f2806c1a1002d35e65198015251e28d200acae922aa00542818359256900565748b6d002a04d63418be8802b28cc80689e714624c0c5008339248e4bdc521912107522ba45b6915525b228fc4e591350896110c3cd90e524aa03cc00a861525fa06847f08cc30a7e1f7c05e8082802b4b64399860f05923f8481a853f026a178c2de8015063e09046bc86a0859308fc136819f050e0b22981cae9248e455496c8355270e4d3481a8069039240ac8728c3d05f6110c3cd825d0a7600b4079819f272207e42f185bd10d54bde9238ae922aa1cd4723873917a24b6489a844b0886183c3cd8cfd00d6495418a92ed847e067a96cc67d16314b2e2219254a48f491c6b1525581e21e6a923d00d15d21124341803d091a12242729255098313045f4515595d2455492392cb1ac63554224868319be4d6a965d155147e40344f392cb14620aa450c832d248e28f432681df15d24e1c51989cb008a312c3ee8b4f274a1b2467652cba48e3884574924706be4ad66aa8d62a48f2ba4a178d63147a40344f38a1922aa28fc5008a45248e28c44e586c9064e3d4c32681df15d224544ca89590ec2391c5198045226a4164221879b003628dc07180a3131e23fc401880718be068c12c8b87114a23c43b88c63043a18ac8888d3d0ff1491e3649246a2ab2ba48aa92b3889249528aad1550eba358a8aacbd515d140368068a4322aa28fc5b98a44a2ab45541b08a0114860d8c890900d139628f463eca31143229146b786c918f945566918ae8a01b49b4574d2a1148628f45228a3b122a26544ac8a3722aa42d45188ae90eba3fac5e880111466489c5008ecb13964b844f385f7176646d447188f11dca1abc60b8b4507820efc8064ae995d2279c958c35b177d2ba65218a39148a16bc5188a3b0c8e46d4574835526b2358a574c207148628e42c38a31147626544ac8a011d9644848a08bb306722ec447188dd0d5e1ca416982d10ff62c2c4198ae905d9455651d92a1148629148aa8a3d16e6279c32392b096e72ae46a7868b1c722c645b952b1943228dc8aa92a1147a291451d81df256216b42d785490a9628e422980e30eba2f8439c88a1114e0c8c6fb880914020c447108d6ea56328f450c81df22aa4a845228a3b2562038c2a6845317c222844528df711e6280465a8ceaa5634a8451e8a3b148a28640ef92b10d1228cc10392b30ebe2f2439c89cb1ea63b2c191804511fd4ace51e8a1903be29145188d6f19d60cb490652b18e761cd4191875f1ade4ac45f084530a9215342d680e3241a33aa958c8a7114a2024479831111be33aa8aac9cb146a28f42ad8557146628e47f59154a55b448452152ab8eba1cfa947c55b139549ee3428614a2670b2c04584e72265491e19c82cd077a4aca708c1a71c2211da916c4df04ee1e62911c6570d5206ac72752219746482e01e918b934e31b433b84671b16175c2a45155a2aa290a576c6d523152b8678f8faf15d90e4e3548393035e2e3457051a78da2462e1df875296fb0cf45628b7d15b545e675e8742a29f4db451f4bdd8cde2f747c1513d85a6031c1744e118e4a1ca4708442d9cd6180c30081a7085941d647188dd18be2d3c56e899f1f6d3d364d78d0f9e9a45fa0b0cab10c7e2904554816125e62ad4109846717b64d8c58f86c71456075456e88f118be343c7db469d88ce31e20b0c69d155227e43268aa302c2007484e469d82c229dc520893912f22aa44dc869d15461b243258a67155e2a14561851d1e02449c5099075059e0e3447188e7182632540408835145616dc1d885f30bea0d5c773831b0ee2038c3cb512786ba499283acaaf1586436234ec1610c7e1a749da41619552449c53392f3148218fc3258aa30cca27e434e8a85155e24ec89e854d0a9611ac81c85bf02c2059c54880bb20ea00b451593f9142544f689e904925ed44f6045940b1f791a760dd81f10c2a1a740cf51278c7e3f7455a9051965e2b5c8288bda81eb00fc07a80baa1cb0b2c27285bd0a91430e22985ad0a9141d63258665154601044fc4ae9804e2ba214ec345053941b61809372a0cb0c949a24d4b8602352a7dac2cd25b12e569238b949f3f428c5584f5f86723d7a720c3251c813e4639681969cef0c0473b4f85803e41d27a1c33b1f090c26167830882334c1c98240db8c8248b2016c0db005903d608c802c81e303c401640a3814600b200dc01b01e92e564fa89d914c62a845ca8a509e27) (ReplayFast.packedGroup 6 0x11ba97bc6a51efd4a6e0bf8fd68597302c165521f868a376a672c58d1711259e90f89c7066627fa4afc9d3019a29b205bcfb1141a28444f186590d4a26344a9890d19ca3a7c867874512be0e4494d89671ea64d041e385990ec2269c39c89c7140a0c8c72d80b725db156c50340b7912e160c29e853f113e109c05e87250be217bc30494310b22369c01180e5016d4a6e5088a0d1426278c32c929b131a254c4868f4f14113a662ac8a0499cb238c5d48a0d1422278c32c8ce51d314a6e749873099cb23a43c38b7b1422278c6728f5313fe31441e3859914061d8439c83231cb5339647487871422278c2cc85032242280c9708ce492cf28343528015219e257c2818966a51f06545014d0f9a1e315244fc89716f618043a18427113d49ce53089eb148e2ecc502516f88be45ba65bc5bf196d491e31482810c4949161e0929a9ed73dac3a3520780ce1444261815ca2f30d5489a40df8d162ae406f5155859a06b46fb941086070c0c42a4fbf8ec60b042898fbe9a73164c69c512588263f825c9cb93100d0c5e18b863c9bab01146ea507ba5f64c6224acb67180e0d5c5b589bf01e603c47eb84690882125280ed01d16e5413e2d2853ea07b1d8c2de85bf27363f5c15c871a9ec303cc96680f09ebf0f5c1ec8fd6880b1d8c81284050806060415f806a9e1f287c7b78a209d97130c2274b27964e1b4c7b04cbf997e0c626caca01002a290450c8f532249362e19582cd079d2d1e3698b469a5f0b34195839f1a5e135a6bcc3bd24e535762dc83c10ea931f61cb8f6c8e9316b42f447138a7237347a1426786b24912021ca35251e28ca00ac267002a19dc02146d9934e119c3b08d8b27f600f2275cd5525060d8c01e4267802a13d4021c9cb00864e0451a40f9939600547b48a390086155c51a40439aba00540218f69007a1b646b18bd308922be43898df08087005436c87491472010c2248e8f261a3f82021cd5d13ce03e45188a3f002a1b6433587491472272c1338a010676290c0218c1711c61f847af83b11e320d9451984eb008a312c0ea8d0b18fa0c823a4cd5d007a005436c85c30e9135761338a011486005407c8a310086357236cc0f91462099c5008043002a1b645218d5da5aa291450c934711be32aa36cca3704ce3b2c4f38a011476272c07c8a310676005448a899512b21b640ea8d79060e2d8c3c393bf1486357489088e311ba0b943948d95134e28cc99785f69b2b28fc4e58267140203e45188043002a18744ca89590eba28e45228d510b5e50326bcc8e91abb03e451882671402010c60b8a428db3099c50080f9146200548aa8a3f0ce22cf207cc0f9056e1b6400a80f90cd62de401e87499ac619ac2248489091a119426046d99982005207cc01501f2330451f40f9802a4fec51d826713ce3b2c36c8a191ea619644e5826714020cfc52186a50086005448a899512b21d0c5d888e3073a0e7c44c87fb0c12180c17480bf01f239d40ea8acf095210c467d8a330d8e19dc31b46d9802a0d6428188e11ac50a3e0d08d9484cf00543a48f69051e0d7c1b08cdf0646099c52186d90cd62ffc35f8267051e0c8c66f836106be1d2400a8f6914861b643358bff1aba185c22584c500d5357617981c90c223f842a24bff8c2a145c0e481c128551b664f38a31147e0aa42e189cb143214a40218915132a256451d8ebd0cb247ec47188e511d222643f088b90f0e481c6638c4709a6230c36c8f7d17fe31cc575804515a2076c6254bff89ee005427e8c6d14651b662698a311432005430e899512b20ef41dc86d891870eec0b583e88e930a3c66f80150e9228fc4438a428e93005437593711ac50a3e00a88e11ac600544708a331e0a28fc4e58267008624544ca89591c42342478c8a451ade28c466589e709d60aa40228a431d7a45cc8bc86cf0da2238c47288e90fc222e43c3904f248e0fa475884fd2079099e021801506aa3c14470828f04ce03746848f1909d638dc4618c3d0702290c75e874911ca22e46b18503215a0eb49038da104ba2142461c01506aa3c644708f051a12279c4e581a11ac600544708a33147e010c2818a311486330c3ef8b7b22f1099e00a828f06aa0bec17c826711c2342478c81cd003e2ffc227428f802a0d54470853d0a820a3c01681fd1ac621ae7f081bd25d90a3e00a83551e3214f41828a4300863c1475e874311c61f844bb89cb11c228cc68489e7008a13ac51f828f03aa18c421284bb0b52140c518834518950a3e5e8830506aa3c1423585490c7a174c6ae4043918635e451a907b008600542c1853d051e107c2a4854d0b7a16fc8248efb10d50a3e182866b0cee14f471b853f06aa140c016844f0e2a07f425e831916363c3c1ef828f20921a82021c0151af228d4461907b25aa279c2818a311ed228fc2c18a0114864d8451d853d0cd63a2c838844b277a31e48728c7d1e1e010c93fc88f064141ee4618d79146a160c48a899512b2286497b876114862914518907b14023874896507b918600546bc8a35098a41ec33585d8a0f700546bc8a35118634247b48583260a13ac4e5853d084e286497b87611462279c1968a45148626544ac8a3b1d7a28dc2c9859120f623c444c8c5f0c02182439385ef0046039493f507b8a7a14fc7b48ceb0b5a3f94962907b1e1d4c167b49220a5ef00546bc8a351186))) (q (q (ReplayFast.packedGroup 6 0x33f41ed8fe085432c943758d968517156c53d410b821604d606c92c082171bac06c85f903a103662e189fd138225044c0847101b22a9c09a8a9f05161d843ae8ab314b22ab415486a50c8e17b400a83871efe40ec15088e311ca23743658899117220345cf88c10c021c0c0d284a9008e216c42e87e70f322bac11c83b502160dea162c5a502b90a2e1458a170e6a1a245e880d91c42365a145c7350d1204d414587350d12140c5178aad026a2a7c06c8aa713fa2acc79a874c826b1a0c39a80d90ec21d745598a5907aa04d453d8a890b1a365c3418305142e27841cb82c5182d03664e180d91649270e4e18f690cee2de414549c39ed2488450b40d993fa3da4556876114b20aa433b8ab31e320c8c06c8a17060a28bc4e186a316fe00524e1c6770c2a070427dc46707b903663b08a5915660e5c27d80d913c204d49af8a7b11c63db454444fb8cee2acc3b08a59072e3c6419189fd1ed22ab41548a2f059a00546b78b7f09f6408a3a6cab305be1d341ea86831c8e2fa430a87610342270a7f9c7610b31376e1db8ca9032a23dc4f187871bb53fb63b08b808913391c6aa876b06c600f42444fe58ed62c927eacb7b1ed937866f08fd69f3303dc82f4f978cca0a943568c389e8f486c5524edb94a225c44d88931144e45648fc4d758a9215342df90f098530e346294c1d8cd6184a5e7c42f0c092d5e5bd8f3c918719ac3419134883b0bec0e4841d05f113060698007249112262248683091a122427284c08e1b2cbc233848b062a1c3431c46c58d9e16dc638454788861862247c9e30d8a284c2478a0f0ca227fc50190a111962b8c66c8a00891f1b1450989ff140649d44f1898d121a254c50488c3142a151c46688cb11ae2dec4298b4f0f0e285c91290031f322e746ae8ba11d663df42d6854b01c60c34188872905b2076c3c98ad10f822bac3b881150b22123c2bf48c38d8a284c40488d70a8e278a362c3650d8a271c4618f051421230e4708a050dd6230c78c81d126f5230e47093ec8d8b0d9446186c51aaa2812362c9c70d8a4bb2461c6c5140e271c9f58a0f06ca27fc5018b5713c51b164f189ff141e0d9450192750d8a230c5abca0d0e761a245089157142d230e4ff89e3140649d41b286c5141e077c89a879b0e761ce407186930eba282c50b9225141221ae90689488d8b283c0ef89c7131a24344a98d55140a194c02291350e761e6c33e80e314220aa462587dd170e2b8c7f9882f06220c3c46183b905b20b5c9ae4547938e280c2ae8a0708aa28344ff90c90cce41c45024063941e278c508864d00c5113e2ab89da87b706fc1d4890105910ebe025801b01161f8c3358f1906ca07c40db4299838a08b2100c23d0d410746047829903a2174c2d285a70a96152410c8f470a810746047853d0a7e074420f844f00ce26ac87b879b16ea40e41d7808f05321d84100828b142d0806860933d00290746047853f017a14f471b82990ec215242a682f10b7a16fc03380651fae3f8c362844f003e0744100873b0f1e0d6c7d892bd05164304933854713e62a6415483db0029151e89884f188e64d844fa428b9566296454f8aad26c227f2100c04b0e6608040f982291faa0a2c35043db859e499c1c183b706760b9c5e783e485330a642a4854d0b7e0f6c1028fe3209d0f6e14c85490b7e16f47eb87350e720d6c100c2010d250bc641389ab21f10b1e29e853f1fa617ac83e90e485331ce41918735011e3d2c05e82c70a060d6c65b86931fa611b43188fed0a8e0c841d88015053230a429e42998b0635d41ed916b0d4a0a62163c7350c7e023c1638427259e19e400a90c1267a27f45598a9f145e285c5ab8aac858f02f439c83230e6a023c89a853d0cf211b4316846b0b4a3f841b2849d20b23f5c00a823d0d421a8c860829998ae02dc50b408f811e1cd439c930317a20d842d28693040a3d24235863105321502102c5490a9a16fc0c1cfe321e2113c2a0408f898a012c04785490a9a16f42df85d320ce3f5c29f8fe306aa0c140c1869303fe454c86d863c830707cc6c182890452070c0dc806b088203c2047ce21011e0c1439d8b590646060c1028583252e00546b78d9718c20b5493390151cb5081629e92cf0a7d060e047873b1a1611b40c1853d0a7e113c179802d097a378487741839a162d645fc873b06460c1471085830ba616947f0854b089e038c2a082f105e600b400a8d6f10d6075416486a3030613c460e82051392277c83a8f7e840b0b1c10292b6983b2aac76d8a2889e3286c52b907523f50b1e1028a2d1cb2356a102c31120ea201c8218b8714d23e5c4fd4183983a2ab2047c04b0e66060c83385410a7a3f840478cb7040a13c43494205a20e47940f981ef1dfd023e2d28fd91fc21ccc710804b1fca022c04484f10d2611bc0e1801f040a08a437482c7011e1a82278c46b0c620a66435802c830738847a4841f00d2169425e853f005a48cc2de85bf0a8e11bc93b867903060a621edc4f113e50a661ed8298a4671314710854b2466178a9a2c0811eda3a5c7308c5114414d062c68f70983b2acc52c8a9f145e30744fe533d832a02da031ca03141e27fc93a8062a52745dc4788c5f061e0c341de929322b14cbe00a8d97032a283c03189fea633164c3c8524b8d9a492a986c06b1fc2178425e853ca1b70a5c86d5307a1e2) (ReplayFast.packedGroup 6 0x4f5c84189f5150224c44d88971152e1a94121832c87ab4764057926715062aac2c68f89002906ae06b91d9015e003493381ab12ea24d44da89f71532276c5418aab1542191c8da85ed068a16e42db858d089e12843cc8acf07aa1d3c20d44a1a33e1b541df8ce6889f1abc79f919487ab05c41cd8f6a835716b406b91d9015e003493385c308e20f54227908313ea2a0449889b112e22a5c32c85b90b6e1a9419688e311ca237443388b91066312466386d10f322b4442d8047086a128481393d70355113e06b91d9015e0034364847314fe163420dd267082b451400a43d581ae00345528015153a31741e9c4530a910036710800c865b11cc35290830e85003606b80af24c218fc33b91d923c2161409b800d089e0f8c16f832d135a29fc54b89f312de24b49ea86c9192a1d441c088f111de23cc870886718b62dec42988b9017a3944783857b0af23c8c29c906b0822369a196c4730d4a4f5c4fa8a81126226c44b882d98e86090e76b88dd106615ec352874311ba2d3c47188670ea21d5414186cf029a2b4442681ab094610bc24941aba5b614e40538e6a801b24f44fd8a9d15562a1c5528f47177614742f688f111de23cc44c886718b620d4427885311724c449878e510a7215ec2bc8e290356105426a80a9001904de8f093ad026e16bc6f78473150104de54185af151d035e0c182430d060d7c920941b026e185430981c9088e10fc81280d700d5090e0c1824303061a0c36c4243815e005412182c59ea64532121c6831fe62cfa0c1c683015e00f400c92e11c8e1dac12184f5026e430430a88c90306005489891211bd61b1c0ca8ddb140503665da8f6e80331a0c3c08683060a0364665803d015e35bc16281c10c2a1a8c233863b1b6a00642a781d50d8e038c6a58a29145a286c4f28e5920823c3a162c683060a13ec06c42438a1a111c24640d9826e1a0c30a86130392070406c8447007a090c16286a11bd6138c24542c589e613a424540d9815e0c7c00a80d904861a843638295052e23e46658c611ade33b416388f111de23dc1c3914518be2dec3c3941d24064d148fb4243802a02bc11a8789048623e46658c611ade0b1c1c382c5240629d45418fd510050b1e4f48a1b14a239346e342c5870e0b144fa8e970d924512162c2a911b2460c9c441838032152206cc6e9269d02be06c8183015e0b142448b9a858b060c0578683058a285c16384491aaa4d4466f80eb091a333c2879364858f03645cd42c583060b140428a58858b2acc057818301b20e5c9599419182e0a86471935f13c10a2e2248e68816706b419c8397182e2ecc5d888e30d620b4c16887fb1c162c2a057c0d921aa060c0579221110e2aca057c0af14b22a9c06c89fd016628bc1968edd156502ce1aa80af030603649ac40af816602ba0abc4bf090d02be05789fd01b2060c54f8085007a2ab45538ab30d4a17b43238a951512249c9b692db1e52238c213916118b614f44bb86290b52114c25f8d56815f27f406c8a9503062a7c04289e1155a2acc35283e3154e17b43238471016602bc4508b7b113e388c3a140b383062acc0428aad17922a9c54f80d9152a27f40ea81df145e0fe45448c3d26da068496e88e2815f2a7c2f689fd0c8e18a44a384dd0d9a2acc2f68a95138225044c08a89124e4db496d88e311ce103c44c845d173e20fc42181a50ee220943bf82dd016602bc16c83d302da16c40ab41cb8b3200520c1ca6b01b236f206bc0d721c104d61af876a8217330465a913481f315242a68165030503b66fb88a081b327f406c8a6b01da2ab43ae81351ed22a9c0858bd1145e32d496c8a59098a2a7c2f681cb040a114c57e80f883971444162410b93fa285c0768aad026a2c6433e8a9f035a2acc7b48aa70eba036439c8323226a109c75c889d16c6253407c40ed85421d8452c810b153e2acc06c8a6b13fa19940e5801f0516285c07682c70d460f5435e866b089a377473186c719710b1e076828b0396007c0858a9f01b20b1c3358c1d0c2a300c862844d119206643508c0b257e1b9c87742c785161bac07682a10ec203649f140ed8dd6042c54f8ab305421d8452c828b142e0e5c4fe833903960aa41ed83d5058e06840cc80ed1b2e504c811873319750f6e54f866b28250b1e0e582a10ec2042c54f86eb0c2a19ac6cb828b075203b400a87331566296450b839713fa0ce406c8a6b0cca0b247f0853f1d0e27843fe8bc7008a2e1c4158c4b0ede370a145c1cb05421d84375810b153e036414581c10c2a18643358733205a0bdc09d82c7089614ec81a8d97047e50940fc90e5110648ca163c01f215a106a0e5c2a102162a7c0e5828b026a4d445ff90350e66072420e8619088600b2145c10b153e0364535890126a20a2c4f041cb93fa0a843b08a590552042c54f8ab301b229ac3328a17072e0b1c35183d512021afc335942b0396377c67f841f0d8e18d2163c10b153e2acc150876114b2285c4fe833901b229ac4f082c70c32068473687df15f60052163c9e101b229ac14589fd01b229ac150876114b2285c19c86eb02162a7c3328443282619ac92a932e8543042c54f8135164a2a9c3758ab301b227f439c8323058e28bc15081df1c42416450b9135059a1e6c0718fe3002a0c3c29f838d16ae200a163c739164a140c8bc8bd1196e110c2259255058e)) (q (ReplayFast.packedGroup 6 0x29ec49089650efa1e543c887af0fda030c3a68cc905d60d0c260474d96f60e343a38593135e12cc31a880f059e1d344b1496b9d5645fa13dc38d059e0de487d827b1d55258e1218854928f100c840826a904b29c42c68a7e8ffb25e449c8ad28f4f1adc6a442338d020b041ab82328e9b15d4619818b21f5090e12a904708510436121806116f60e3454f80af135e0434352889315591cde0308b7b071a2a247b68a7a8bab4b24a024243978e2dec121873b06464bfc4d7424380c21a1405740618baa01843b082430e720d8c0ca4061848601845e38b7b14a626bc35286a3149e1cdc1918d2303291cde16f8b1503421854342928e8487175403082430e6e4b6452747378baa0184121875d178e224c4f4894d067e0c9c72242438baa090c7b48635101e2f1c1c682cf05be140c6a786cb162a068439b894d25b229fc3d3896f12d61d3467747a784b2005c54b474d978e140c6a786cb05ce029c09080bd03422cd45bd8e8d093e16443a586a31b6e140c5bc80851e9603e239bcbc7071a0b3c36582e7162a2cd431a880f16f627944e2894f13ea27bc67783c7017e09648bf82470316369c3b685910f9a1d2c35781b28d970b7c4b389e5065227122eac061178e0e342ea86cb149a1d7c39b8a8b0e9a332474089f1002250023a6c1ad1a9e27c239bc5d500c21b2c526875f17a91b2e2ea86cb201a1754365867d071a2f1c5db8cc88d972dec1c68b4914fe2dec4d7838d0e8e12cc69d8b490baa090c030863508f6249452587950efa1d7c3f687af0d9606b46a789ee8d9714a44078bc7071a0b3c66482eb09820ca419f8a21002227ba2eacb7b071a17548848a8f16922a0a2fec079022d17565bd838d0e8e160c4d786a304862f1c16785d51516047c34286150342387417545d58baa047c34294028bab2dec1c68b4914fd14c63358b78896f2744298833f13d9090e0308b7b0486398462a424396f617f425b8bc7071a1d842ea824306460d8c1ac8b15034214c4365866b0c2e269c584801f278914c61c682cf05ce2c5416f894d1bfa4592121cb7b096e17543b0838d1f161b2c8848dab16f60e3453a8243126a25d42c685310e951b2e5bd8f6d14e117563b08bc714da0e3416789d312be05dc17389ef06461cda25bc061178e2dec1c682cf096e17545368a7f149617f43b089d3185205dc5108d0713dd17f62c28c548bab12dc0308bc716f60e3416f85fd149229c436585d5143e274419487fc8d971d1c8698fed0b0917f65bd838d1ed912de5bd838d096e29cc7b68a808a631abc3588635101e2f1c1c682cf1b3e11dc2f785fd1b4e1f0c73c8fc0896f01841c682cf08e617b442a9433048629b454184b71a9e4f4a25bcbc7112e06b4323853105d5090e5bd851d14ea315428e8bc7071a0b7c6a791651d2e332419f89d080c3203c5bd82cf15b20edc60b86a322fe1f9411a824300c21b2c25b874d14e617b43748a6c8eaf1cec29f83231a2d1d365bd8c1715b21a8c40783b722fe08d41218061096e1f941f187570bf22f1c16782df12c61d348a3475784861a2c80e44b787c619c436d8b3d17da1a846f58069100212dc143871905861d749cf8b730b091b2e5e3838d059e14a460a8b7b071a3c4a030c2430dd62dec60b880f076e1f940928ad909660b3c7748635178e018459a843880c3090c191833900c232644f9406184860c8c030424396f6305c40783b70fca049456c84b322fe0b3c7748635178e0e341218027014e1e543c88acf0fa61fb43d687bb0d961e9c56d875719920cec0698ce50a5e045c03c8ba510a91d5e0c5875703651e9e53a8c1513b51d5e60b8125076e0b7c10391311b863aac41480790da22d3c08b85730ead1b2e5bd8ad9182e12cc40783b70fca04941678ee90c6a0e345e3917f1e3a090e17382eb06720cec014818b13b61e5456d82428c6b2f1c5bd838d059e18d44d086cb13721e9c4cc8ad9182e20943518583136a2b6c4d6853f017a0b9c1758339034249ec4c448258f4e266431a89a10d9626e404a8bc716f60e341678c170b0620944c4868b0a7e02f41738e410646264495592b0904b236c19c89ad0ffb403458a47a78d9626e45e387a70ebe1ff458a8d4f131206b45ea89ac8f4f1b2c4dc8b7b104a26444da86cb13722f1c5bd89af0d461a944d687a7162a068430a8685032a2702441c4731a4626b2412c38d0a0626a45a489a48ffb27043fe8d4f023d1ff628189910f4f0ca44c2476f8fd61f0a3a6c5ed0dd315d442a46cd8d4626ba365ceb50b061b2c1a189848d9718d44d08bc70f4d18d65bd8c550b1a2692214c5fd085116c6a168c16895f12c4257874a89f7164c26b44f380d201942d544e98ec22e0a271c0af13fa0d0455844cd8a76107225fc38b0f8512a656b8b2f02ca006a0abc53d0a8225dc01e802d00d6117c0ab441b96961c0a1eac45d09aa136c2bc432d8be20b6c3e542438fa606ca086c9270e8e2aca006c00d01ae04343b589a723b247842ab92bc835736048fd410da442170c00680d708e202bc93391d903560f54121875111e223bc4798c5b16f6214c45c832d127a25f44de89fb153a2a1c552905d261e0aa462484a10e021a9c35484cf008e216c42e879915d6163c08684b4865b3e54783832d135a29fc54b89f3125a429c9ea858d0c9a4f9c38084cd0af1090e8ec8f470d92) (ReplayFast.packedGroup 6 0x34a123c285021a27745e3838d059e0b9c066861b1a6225e411881090b8600fc0148635101e2dec5158cef078e45fc0c58247063e1d2c22c879110f21f443ba8575036617bc42a445996f60e341678635021a00fc0848231050a2f1c4ee8d310c36203c5158cef078e45fc0c58247063e0d363a5859115090c7e4fc82c112f21d8c0d086a31cfe3efc025822d111a050418f86af0c2a2a6a18fc0290efa1e4412187c10eea21542918116850b08c40848bc716f60e343a38233050a0bae7768270850b1d8c16f8323222a034c7604271859e18d401f802916f60e343a389af0966090c42a82550f2a1fb42e1880f178e0b9c2978879049615d400287c2846700fc5bd89af04aa0e343a384b3005209ec31a8bc704e108c62e1803f005209ec31a8bc716f60e3411889af0e8e12cc12a823304e347cc1a08eed087108ce119894b13a6092e01f8b7b135e09541c68747096600a431a874d263108ce01f8b7b135e09541c68747096600a431a8bc7059e0d0c2ae8d31046621e43c880770e9908c631f8109007e00a40868635101e225c1c682cf12f22774542823113f21a0434686751536299c55181af034e09642f68855126630cc6d3876e8463043401f8a850c7e18d45e38b7b071a0b3c0d6833f153634c430d867f0cd208c45338aa3095e1644022874b095a129c12584590b6e1b4c3d2884508fd092e086803f178e0b3c1c681ad15362dec5428635067e34c430d82310b221d2c35181a10c320c7c0d4802912f2068c3348aa304b21dd43f5880f0f8604443b8867f14ce011431f87631dce329c3fe917f04de09c436a82351fae0874350817f0fba1c2c5a787490eb508c64bc8029035a3a3454d866904b22a8a084c7630a1604242e18231021a022c01f802904f618d45bd838d135e1d1c35184b304aa2a142c984390dbe06b438f82c113f108c631f84cb007e00a413d863516f60e344d787470966095411885290466252c4e9859308721e440d6874c846700fc5bd89af04aa0e343a384b30c7e00a40868635178e0b3c1a18d310e6221e44698ed5114a0f2c0cb8dad0792090c8cd894f0cea321a118c03f16f626bc12a838d0e8e12cc0148635178e0b3c78983430aba34c4398896514da36b476a41098a161d8c5bd89af0d461b7438c40d385823d7c204894702fe3efc7eb80ab809608c201fcbc7059e0e34175802704f618d45bd89af0e8e12cc09784c10bf210e45e382cf071a0bac5bd87470a6a2f1c167838d05d6203c5bd89af04960df405381091dd205342608747025e1a8c56180bd19920b7c0558341184a0d0c76080d30f521eec08b8b49222a274434086150c2606ec22180bb007e27544e686df0ec60a12055cbc7059e0e34175880f16f626bc125837d014e3ba43a3812f199204345588a77078e0edc05580d30f56202c0cb834c81572b0c5bd89af0d4613040868caf059e203c7748ab1076e29541e38a2b07922f1c1c682eb04960df40538109029a02ac05e8cc9064618d419f804b13f208cc340939f0376184c1188aa3088621542fa85f30ffa02ec265803f1fad02ae2608bc7059e0e341758b7b0e8e04bc4d78cc904f6043431a880f0a5e02ac2fe824b1dd20df40a68575022e1efc3d680d306862a122fec5f9025e12cc013843889832f1c167838d05d62dec3a3812f004e3324260852f015617f408280d28bfb2dec1c68747135e12cc31a880f059e1ea43d787bb0efa11ec1258ee9153e0df41e58575022d13065e382cf071a0bac5bd8747025e26bc25980271992043431a885509820d0c05f8979153639d48e144c1859e21545bd89af178e0e341758747025e12cc5618027199209ec0868635101e0b7c2608a9b12de2a7c21c834121ba092c7748ec1273e0df454b80a70bea17cc3bc877b0f821ebc3f689c31eda034a260cb7b071a1d1c09789af0966009c31a880f059e11ec23b877d0f2a1f043d787ed09821f0c2c685fc958709ec1c68bc71992043455489638686276a13dc635101e2f1c5bd838d059e26bc3a38db30966258c2948ac30b2609ec66482eb004e1df43ca87af0fda0414260427b9586203c5bd838d0dd636cc3a389af096618d42c980290f2a1fb413d85750fa6258c2c18bc7059e215421482070186138c70f4ac392c614a45bd838d0e8e26bc2598db30c6a2f1c16f8ad3158600a457d82070682166477685c310f12bee5698ac316f626bc352838d0e8e36cc4078b0a95a70434542496396f618d40868afb12721bac53b8ce30fce1eec6068ab112c60e343a389af101e2f1c16780c315a60bac29780c70bfa21544e1837895f7258c5bd86eb135e1a946d9838d0e8e203c5618afb14f6030c585cad3024a43ec13d818b1ec61faa569c02916f626bc352838d0e8e12cc6d98635101e0b3c3be879504861f043e987ed10aa06cc13d80b515a52bee561802916f626bc352838d0e8e12cc6d98635101e2f1c1678c0d19c61e543dd87e70fa609ec2fe82e7068206cc0038ad38316448a2fecb7b181a0e343a389af101e0b3c29780c710aa045c0a685fc95872dec1c68747135e12cc6d98635101e2f1c1678cc905d60d0c013812f0efa1e543e087af0fda130429780c710aa17f454489c387920f2c5d293248bfb45fc3f285fd1749258e5bd838d021a1bac3a389af096636cc31a880f178e0b3c7b685931586)))))) (q (q (q (q (ReplayFast.packedGroup 6 0x25c4cc801913720d1c049865d07b611fc22a40199332073c4de809700e201bc0368051009a02640278019110e26d42c484af252a1a9438188b516f64bdc4ca44af803226f40e78207095e177e271899c895f221c2574589937a073c44389b5040e196433289ad133a12be01e92828033073c1ed82071ed226d45db84af0cb219944d6899d270e0062257cf69136a26644de84af03a749341c38994839f073c4c682070bbe27020e7c1cf03a638cc4d6426986820dba0e9c98d137a074c0ea82690fbe18d44ca4269835a025c0498215067e26120e9c3db1679073e4c683db040e01c4037806d00a2013402781a1119217f494a81cf03a6066403482690b1226d436d8deb0c7116264de83db012e026435286590b1226e431b86c70dfa22d408689948c371adc25c8e688bfb081c464898d07b617f430d8e691369186e4c68207119217f40d083db0b1226e460e8ddd0d3618da2fec1a10c220f6c25c89b50b1226e410380af0bbf06544ca4589868214ba25cc6db0d4212e47ec8bec8a5f198c29789508a6b1cc4297cb431ca912be1ed8097012620b441787e111723ce44cf821c88ff234c5c3821d03aa2cf21edc47f009e0144036806f00e201341ed92950c7e025c4de84af135211644dc86710cee26d44ce86a5187222d45bd936d134912be4de847f095e11644dc44af809e0144036806f00e201341ed929508fe0c8c31f8097013219c44da86a50e0622d45bd8739095e1d844c68339133112be71089991efe265223fc04f00a201b40378071009a0f6c94a863f012e025404c847f137219c433b89b5133a12bc4de86a509c638844cc80af0e0622dc45a88bd0fc22dec3c38e550e8a0fa40d08381077a30f44c844e3935215844c244af840e11fc4dc8671136a013c028806d00de01c402683db252a18fc79987e1116e26f404b8099020511fe1ed863f040e025c049872d095e234c5c3821d08fe07544c884e30d32119c31e90550a99138e33984c1933a15944c244af809e0144036806f00e201341ed836f252911fe1ed863f040e3ccc72a81a108fe18fc17e8381132a270416a89a5137a0f1c3988ed509ad11fe18089850aca2674597936f15ad0f6e1ed866d0cd626e431f847f131a0d044ce89b9012e024c2af89a90a9215342df90490e6218f446981d5208911fe335809a87b7114c336899d0cd219ac31f89b907b611661a5898487b726d44dc80970126026440988d311722e1c42487031caa11fc35187c6869b34f4155431f93c202bc8f68ab085d700fc1a084f8854300b429f42859ca207645f084dd08b9092e0bf85df0dbe426a119c2330b2616443ca42338e8e1d0c1cd86af0f29045e0358fe1172d02be08b8233049602bc5668a5915660a141cb8a7b15120a847b6424b8466092c94e8aa684970a14057811704662b3452c8ab304962ab42c48a9f0d4a2b644718899203e28bc1668325072e3d1405e8af119890a1605782330d1e2d6450b423384664b02138c6130c2a112c0dd81c5285601aa119c117050a1d8452c8ab304962ab4057827116b2285c1198adb28262a7a119c0af022e09c439d835b145e2d6450b82850ec22964559824b0466238c3fd8c770342185408b824b03a109c608b824b04e202ba142c117049602bc39a82718d0a0742125c117112602ba119c2330bf2074408b4233953e24041fb935107b505de0dd81c52425045e08b8a95015e500c3478df314d5045e0578d4f14b22acc54a892713c2045c0ba8a1706764a341cb8d6f1ed5045e55c80ae816b0ff49d89262807f04340848ab1016a2f1c1c682cf09c60b9c01f89fd1c2a47cc014827b0c6a2dec4d787a10e8d02d6086810915620b7c1038177016a08cc8958270816b05dc1038109007e00a431a880f16f60e341678a95169226bc3a3825509661df412187c110aa045c05a800703161be2119c109021a2ac40928232848f169c3c6423382122784167810d021209ec5568bc7071a0b9c44b8b7b156206a405e8fbf16521a8c3a589e10b06033453d8ed3153e151487e842727363ff455342319f7e017c48d41a98aca29aa0bbc109021a2ac45e38b7b071a1d1c776812586862782084c12502122dec1c680d30e8e2f1c16f8d93023e08cc175412582122dec1c680d30e8e2f1c10381251dda05361a1833d139904965bd80d3135e0e343a384b3007e09540148635101e0b3c3be82430f82215408b83cb076e257412580b5000e462208bcb7b071a1d1c01f880f22fe1f940c5811682132dec08680d3135e0e343a384b3007e0954014827b0c6a203c1678a55076e45fc3f2818b024a1e54454810910aa045e2ba80b48213095466b40b5807e2dec4d78255071a1d1c259863500521e543f6877d0f82203c16787c3016a045c03c814d12d5034e13d810d01a62aa44ba89db0186092c2ae817681a72dec1c680d30212047c10381a9169225b412541a996f60e343a385850a52274c0bbcb7b135e0e343a384b3007e09540148635178e0b3c1a18d310ac621e2084cb7b021a034c1c68d8d0e8d034e01f827b021a18d41c682cf04620a1406989dd16f606840d68a9b178e05dc19f861b1a620424633834c821306b454d81a912f2170c01481a116f63a34084887908721d2a084c2591c662a8a069c10d050a2774118810905be27e40698a2b0652091a069c76306ae) (q (ReplayFast.packedGroup 6 0x2eba20cc763080e1c840bf85888133006439888cb15c611fc0ea80931322265463f89c0812f0064038806f00da0144026804f098226d404b8c870c922b2c46988b908323ce204bc097098226d423f81d50126264400c8017131207d40f89331131a0b3404c899d0cc21cc44658ae3061e038c2af89a9001e152a04bc4c1136a025c330899d0133177c4c240978d4613044da8019012e026420d87308bbf005c4c486870aba3f744d044c18d6e27042608999002e262434085fd266913064e085df0c6a268400b89890d0218e436180eb1fc2060448d84c08dfb23344658b7b169e1d1460c87528df31c1c2f546398ec6005c4c4847f03aa024c4c880191cfe1b1c4ca82d5229518d62ae89848bfb11fc0ea8093132202541de91751059177e4d4801713121a042aa89a10abe3f744ce45898a163f5a29ac03f1cb514be2d2856c88ff11fc26040958126264400c8097012a0ef41f4447f802e262423f8b1f136111fe2978017131211fc3468999137a006429a882d1052317c5d48b4f0e62270432189ad0126264400b8989077a1d4c31086b712164cd229ac0931322006404b8d89132911fe4de89b508fe2652297c995002e26244de847f136a1a3429a852f0ec6040a29ac017131226f423f89b505821a34049899100321cc48d78643135226b47df8b550d4626344c28c570c6a03ec4018db9138114be00b89890582024c4c8807100de01b4028804d009e23344658897007e2d3c4c6835d16aa08ac94a81a10c862c3c3518e7f0d8e2b744e0447f8032005c4c480970132192456588cd11a600fc45c898d0e061a8c3528b911359074e0e382f6812726540e989990126263400c8383249a11fc41541d3820601b4037804f00e2013402881d3002e26241ab8ac7190e14bc0e98019002e26241d88f5f13822d4c4da868105821d8c3d3452f802e262418d8319137e03cc257c1f3001e3bfa0e9c04f00a201b40378071009a4a54049898d003226540e98c870c8613e423fc03f1379074e027805100da01bc038804d252a005c4c48459136a074c4de445986ae4b4a0e9c019012e02640e98ac50d4a106a083c35324c9024e00b898906a600640498095130a158c2ae8565135226844ce8cb71f9a3f5c6c181f307623d7c5ae899901c646a441687b7020e02f429f82fb1fd20be222ac095013216bc2c38c850e8d006600c810287db1b8473742158ec6232c5a78753076223ec0bf86de83a7005c4c486550c9226b45ee89b0803300644cc8349130900662608985002e26241a1855d131a26845d58b66802f005c4dc845900da01bc0278071009a014400c8c87002e26e432889bd0e62235c3c3821503a6266210ac06d00de013c038804d00a2006464380970126005c4dc8651137a1cc44698b87043a077c4c883ed06a208521f6c98500da01bc0278071009a014400c8c87012e024c00b89b90ca226f439888d3170e08740ef899103aa23543dc8535034202544ca82eb131a0c6418e80e3020e02f41f64215931a0bac4ca4017937a08544c68017136a01b4037804f00e201340288019190e193404b809308aa1f8423f8e21138226643648f3911662d3c3a9898507620ef41a2899124b6087223fc4550fc211fc00b89b500da01bc0278071009a014400c8c87138211cc4d68d550bbd11fe10a898d00da01bc0278071009a014400c8c87002e26d4326809701260c8c1aa821d03be264222ac017136a01b4037804f00e201340288019190e193404b809908a9085600b89b500da01bc0278071009a014400c8c870c9a025c04c821508ab22dc38084198d92270210ac06d00de013c038804d00a200646438017136a193410a87e108fe267416f8207130a0cfc2b089a9083227041cb86c91bb6265210ac017136a08544d6868300da01bc0278071009a014400c8c870c9a11540d084af116e22f43f0878708fe26446aa832306b22664271c397249912be4da80970132319c3814455802e26d410a89ad0d0601b4037804f00e201340288019190e193422a87df1586265222acbb71ca90856036806f009e01c402680510032321c3268097013206b43528b9f191e1c0a00bc0171332085422a447f80da01bc0278071009a014400c8c87012e024c193932688ab0214036806f009e01c402680510032321c85a899103be263416683270ebe025c049899d0ca608743ee8b1315c60c3c071854d0e6a114c33e8be12529085600b8999042a267471084e2842b0d7c7a84017802e0d144c2401783a611544c6806d00de013c038804d00a200646438097012620b43f0847f0c7e191c4d68017060a06844c881df042911fe3f087b7131a01b4037804f00e201340288019190e025c04980951caa08740d081d503be26441aa8b1b05f6038c05e810713091156036806f009e01c402680510032321c10382df06720e5c926882d0fc2115494a86471e6511561cb8339249a20ac5bd882d0fc201b4037804f00e201340288019190e005c0d08e550ca6267460b85831fd63a3c2c243db887a14f20e7c46b1ae900661ed81cf003249844dc810313721a742604103a35e26a200cc3db133200644dc8347020626b422a89b50d6e38ac0d085350cce385c4ce4455812e0264331852f12a206844698615117233da081c019137226644de80970132115432e88d3117211fc08189b488ff) (ReplayFast.packedGroup 6 0xee00289710cd600ec038896d196e31e403ad037111e18dc824832080e300144b8894b0cd613d404c403b92fa25a44ab803b064600144b8866b00e2254c4c0938d1006317c5bd8bc711e21cd403a809312ba1d84275896d129602662b089608127305c63e8f9d0b0638744b240758ebe1d744ae894912d901c64c0803b06c2253c002897101de25d41af895d0552252c1918039006a00dc1de8311100e317c5c3882d1896399c332896d260a258201dc0051e3225c2002c075000a2bcc03a8005007200ec03885ed12de024c31589810d922f544ba4071a336229c1838093013201c404c919b114e202403a847f06460d6c9c6447f80ea001439c409980ea00144a9899b00ea254c8cd88a7000a253c04c8bd112ad026603a894b101200e401b833308fd024e453880900ea001401c80370126254c04c8bd112ae11fe187841b85aa005204cc005178201d2049c093114d02562ad894a812720241838075000a00e401a87350e7219f4342832312ea253c9c68c4b06b2257203ac979130200e401b809312ae01d44ba8099114e202420d40758126255c4a58337012a253c3288074812b0cdc04a896f00ea193c4b086811fba15744b2441b9f6e256204ac03b007231d2049c0390076252c049894f0ca20d2c04a89530ac615942ae896d12c2259420d8c7512dd106e26284491d1e40d44be8583039234ac649409592960d2c328894b0aba25942b28961007200ec63a873112de23347478b7b12fa160c62a89588127252c01c803b0126254c1a18c7512de15942ae896101a62592049c093007200ec2b1856512da25840838fcd12de413463a834912b9024e1a9831b1b0626fc0798fd701e211a42b185490b7a25b2002c039006e024c4bc809512a6001423f89810d92026420d88a7114a0c8c40488f30ea61d441d885ad0aaa253c4ac8fb712ae2dac6c189bf01e63bfa2aac34b129511fe002809312f225d43b1896d08ab158c4a5409786ba074c34081c7074e1e32002c97d000a2594049897900ef15744a54075807200dc39888d3119622945718ff123350016049897912ba00e401b803b08aa31d44b7809711962b8c002895700e726ec4ac4005812625e401d803918ea25bc04b88d3114a2e1c23f8811012a254c03b8075006a00140398555129e194410e821b23360a8c39381b50f9a1f4c3f38f5b13023aac1db838706ed155608384e392c213062b2894a88ab257422a897888ff024c4bc80390076316c5d4847f12de190c5f0447f812625e404b84558692252a04bc09312f21cc431f864f012d02564c0809312f202541a1894a81a71a1c7ee4099807200ec3249148812b02544ae841b12ea1d8c4b6897d013223340698958813300ec01c809312f231d44b787310aaa157c31f8965012f3f744b04095812a25b404c80968837024c4bc8039007619243648ee3159502660498979067a0f8c4be87670132233401f8958813300ec01c809312f231d44b786b70e6218fc32786511cd218544b0894f0376144c21f87d501e232dc5e58fd6812f00ec01c809312f20cf463a896f12ae4e344018809178e235c8648ffb0c7e25d435b861512fa068463b409581260f8c2e187688127024c4b78981012a025c4ba40958132024c4b7875f0eba25b44ae897d130200e401a803b012a2f844538307101241fc28d894f2562255a04ac0370c7e191c4a7873b06b6252c4ab8175077a025204cc09312de00e401d8953013225d43af875d12ba25b420d8be10c8a191c4b08ba3129d106e4c088a511e62564984896881332604049896f012f11cc4be40939302025c049809902073fcc00a409992a6253c4ae8339013225d433e8b190395026601c803500761b24326862b160a312a04bc9810126253c01c80350076025c4b6875d0ec225d44ae86c90c9a18ac453830718960d144a5409792d200e401b85af012e1cec182832306be255c4ae83bd10d5025e01c803b0c7e19f44ba86c91901024e3428093247a254a049c97d13021a14049896512d2163404b895d16f20d8c4b68d550aa6258204bc97d006e32ac9368956812725f434280370e7649b415b832312ae4e344ae82cd1956200c1cb8583178e1d5a038c94f1e760cfc4a5406f954a50748de406d949a2a3c4f88fef189501460288e6115b62092028d0ab0e85013e30b841f161101369b68a60803302bc7d88ba324dd005e4de8017131200644dc804d06c226341ad8991059a2614191809713320e5c271882d10561fec5bd82e7182a02f44d08f3d0a7d013604b80191372005c4c48bbf013200644dc806d00de013c038804d00a2024c643801713121d744e089bd136a348c23992948133006439c89b8812f27044de8017131200644dc8363012e353c4da4097803226e4036806f009e01c402680510126321c00b88831311024e4e089bd002e262400c89b90cf2024c4d492d516b226444c682cd16f238e44cc906d09c502561928fb4812700644dc80171312024c9fd8998812727044de8017131200644dc867916b226341cb845513490066081804f00a201b40378071009a025c94a80990caa26d432189b10cb6267400b89890a2600644cc876316524e6c0bf8b2080332704027805100da01bc038804d012e4a5404c86431362196c4ce847f03aa024c4c88019012a0ef4416882918be2d3c1888b9d01c6))) (q (ReplayFast.packedGroup 6 0x316c95a89ef210e4a1c5044b099442341c0578bd517a22422579caf3160b2f545414af397922c245048b8115e602bc4f7850314420c9c5824b0994fa274c7238aea95e71cb45794b05802a0b541e3813e95f729742a98a6c95e72c945424af195ea2312575c56114b92b863b887d903cd186e334861a95ab0ccc57b462f8f121a843178e7a95a73f4c0ad815906352b465528a8d13b227d455e8a50826b3c6409a8b24959f038c94985ad24690bc69b4879a801f4ef40f881f5001e021c7eb421985e2086493f846e82cf152c58d8b8b0a9a059c7d04ac78eba2f42561c0f1052503e62618f4901f123661c388d8938717049b349c1837224da4dec015076e3c2c72e49bb9eee10e24dcc6c7264526d603f87f5055921c62a5887104310ff61b18d5500962e0468483fd24f926c652f8653151926b64f18a050cca284214cc7350eba24ba132c265053126a634089a586a63fda4d0d365211d26765b3835d0896461a4cdc1ef23c926665a88adc932b0374904806a93272f149cd8fa71fad264633f8e94931b28144d78a3293132ac454f8b4d154d261607a888e9303122406b497d8eea1dc24bccd1f14e50b16162801492eb1a1493748a990ea238c478857b0af235944544971864a1efc62f887892df1db431a496d8e9a18d227ac4f5152d228e4788727114508ce4fa847313e5005e00b82328ffb005c3fe4243802e090a21cc0170871001600280171af125ae00b908492d3001400b8f568167005c00280b292cb00148aa4961800a005c925442d802e0014216495d802e00149164959800a50424abc005002e2ce24a9c017000a2b824a7c005002e41924a5c017000a35124a3c005002e5022050c0170141008600b80209257001400b8efc8267001400b8132924f001400b935c9217001400b9396917b005c00292909167001400b8e08915f001400b912c908f001400b8846853b001400b829c9153005c8354819802e2062453c0172235221600b8ce29107005c68d487f802e380243cc005002e48ba43bc005002e48da435c017000a4692424c0171de52116002915e904b001400b91b88ff3005c00288848fbb001400b88768c47005c31147d5802e001445743c3802e00141e147c7800a005c6d347bf802e001477247b9800a39d23dbc01716811eae00b80051e9d148600b85208a3f005c28f47a9800a005c7bd47a7800a30ca3d2c0051255008e0028017004500be002802e8bef001400b85f68f43005c3fc479d802e21fa3ccc0051c191e560028e6a8f27005c0028e068f23005c0028dac8eff005c43c477d800a005c6ce477b800a005c6e84775800a1dd23b6c0050ed91de6002801715a11dc600280170f391d3600b80050f311d2e00280170efd1d2600280170f2501fe002801700fd1c2e00b877c8cb3005c3ca405d802e017231cc0170f2118de00b8aea8c6b005c56745fd802e329a2efc01715a915564fa89f308e627da27aca0f13ea3b6c55244eba5d237d44f944e38d4212ec6f544c19fc236c222ad11714810c1e8878aa685b31a342424231956229045518a9b145617b46cd41ff9a9a4e9a0e6c3c716a502b64c981cc812b005c002880f05aa2b746b283c71b723a8c1e784df1b3a01fc05687ed217501de541858d14e901ce2c688ce80770ddc1bf81231d7d00e600b80050b1a147435282d8806f119c31e40358b7a16fc7eb4005800a0c1c01d897912960d2c19b894f012a255a002c97d046223345bd803512da00146888968800b0c1c0ff896f12fa00144b886a51c2e25d201ac30703fe11544a7896f0462234c5c38035007200ec4bc865d0436068403b807312a60c1c01b895d000a25c401e8467165e2b5c85985bf204a423c7f182fc88ab0c1c00289710cf60c1c002869d12e108c6183803b12f201dc00289710982138c4a7845512da08c44ba865520e225ba118c307006e2574002897105821d8c2898b29273605fc1188e3b0bd1138e2608307007625e432e81ff12dd130601d873112f112a60e484cd0c310cc62de92c4860f258401d84c112f107fe03b800520e225c2039c96f007625e432e8f3a806f25f403b803b12f207fc4a5856312da0f8c002897100e600dc40488d7214218fc2b2853f12c212a42338d0b21f100de01d897903fe255c01c80371f1e0ef44c04073807625e40ff8957066200dc2c1807310062dec5c4895883ff260401d8979060e253c1a3845512da252c2718077196e00144b8803b12f2119c56b8fcd20e216b47eb896f03fe19748688c7088ab00ec22a897889c715944b04307807625e42718095800a4d8c4b84077807625e403b896480e34e6c818403b800a25c403889a712c2252c04a894b000a25c403889a712c200ec5e981d1060d02562ad896480e325f40028971012a25d43af8887130225744a9896900e225b401d896f000a25c401c8035006e161c2d78c171bce238c47389570fc2222c96a894b007a253c6b8907f09ee197c636896088ff19e43759402812b1bac0028971012a257404c894b12c201c4183c56112d9026633b86d8812b1bac038809387c61daa038c03b12de00144b8875d0ec226044ba897d12ba1a94049894f0cb24d8403889530cee023c4b0809512c9024e0028971006e4b5468489571916254a038c03b12de00e401a803726c2254c1828be512ae312c1de91f10fb9) (q (ReplayFast.packedGroup 6 0x3bc52b8aab15662854461844b21ca086429f8ad30bc616b478b8a4284330634461860f0c161a147f083a9059106fe0c6868506aa43020c6c0ef14ae2aac559873b0e6a063410c835b06aa27ec50a81bf0ba6005487482cf0706370c41687fb0ead06fe39d8355196e152c2a4831520c245e4834844b09ca06fc7f0806b1f9e40ba0dfc1bf25fa097c0cf4219831a03bc0fd854b0a92006c04581590596178c7f0929925fa0ebc29d8ff883f71cd439d85d30b7a16fc1788fd7052207eca12910d06c9063607787350e76012c0c685d30b7a16fc29f8e8b24263f5c01690f923d611bc96385d504320d940e2800f0459063639d854b031a0d6c1aa92d701e106362a484530a96038c39d832314ae2acc516924f031a342c7de90f7207214fc81782910b4a169c2c588f118be30ac50a8ff917fd162e3a986c7120237aa0c6cab3155603bc5348aa51e8e192c6748c8d0ea503be3418fdd0406260452b86830e760c8c2fc8ab3127a29e406b820706b60d84516924f142a0b3407788630a3a163c2c58aeb10521fdc7b28c690c721f440d9818d1f75218e341873b1302035c1ad8361142a2acc53c89df019a080c52b80ef0a3a2bac43187f70a7237346344aeb9566493c5a78dbf0ea62a943638bda93031a0c58c8a9313be50bc87f42038d062de404282b713010676146819c833306641014ab9803643c4908496f8ac22a4a4afc0c7019e25ba4accf7f193e238c2bb88348bbb0d5c0fb90568a2b0d0428a45b18d8e2f8a2b7c6590fe9119623285090915145632e81ad16bd04fe1cb82ed171a02f430284270b61024e00a80af012627bc09f8a7f124a2a1c2b78a4b2692145450481ad059e0ce44a545158a2a29f40498959150615bc7f58a5d149600544f7813f14fe3da454085ed0bba29b45638a2115fa0bc422985a5040917764ac8a830a2a29f44e98feb160915be28a8a7d0ade3884504456f92b22a0c28a8a7d0bba00544ac8a87071a024c4f7813f14fe0f8c28a8a7d015e208c2b749598dd6145453e895f1c4225624afc0af012624224acc9d3002a02bc04989ef027e29fc5259349068a2a1c1c3873e918b1b446894823835a0b3419382e5117e2f1c35889588e7f1a941548d5a8bbb3da454045158b86024c00a859913a602bc09f8a7f0a2a2a1c54188871502005404989ef124a17745258abd236a12841a2873da41e16cc2da859b0b3a25b22eec515196a2a0a28ac5c3015e04fc53f86eb150e11cc54085150ed6269c4624515815e024c3758909015e04fc53f8a8708e62a041af88e1118913a636787788127145404985850bba2a0427485dd15021cf46848a088e7b292c39e8a83027e29fc543851505be1a944e9895f067650c239ec5dd1502145404985850eba19e439a45dd8a2a024c2c280af150e29b409f8a7f124a11cc541868b0eba310c4e98a09019a353c39f8a4b06b6208a28ac9d30a2a177455c42f18a7a0bc429f45dd8bba28241b092150ac214522eec5150b86024c2c189250a7e2a1c05e85dd15021cf4541875f149602bc9588823915e28822eec92525aa351c5108363149622bc0574515827e29fc53e80af0bba1d743b08a83150e292c35284731502342496a8a09144214541cb8c8b161a039c8d389688bbb04fc57a87350d160742049c13f0bba29b40498af510462bac0e88a7c95d7024c5784ab995ea2baa411d2a301272ae450480930ebe1d745438a4b015e29f41cb8c1711d21e1c4e98d5125621452049ca87150604fc55c8a0914fe24943528af3150219e44e9882311d21e1c0498a7d16f202bc52592d50676288428a88af1f32322a049c9d30126292c1b185612429024e2e1809295e72a0c39ec13f0e7a29fa55cc13f14fe0d8455c8a871506351c540873d88e602ba2eec9d30e7a177450449079fbe1d4a2eec55b0bb91cf609f8a7f124a03342ad855714ba29f456680af14962a1c4578a210e7a4b543ae93551501208e09f8a7f15061a943a1413f827e292c15b882315e604fc525876114fa1d7c06b8afa816b0d7c6aa8685009602d2451c1c71aa64092411caf3027e292c3af8761091229744118a7c8bbb2e8c52e413f815e03be57980ef15f21d745418a810d9204fc147cca90029060e3ae81830d06112424685dd0a7904fe57983e3051e27bc4e9834501de1d745418af9027e2a04364864d05522a1c49288f111e623dc3f08c5b11721e1c72892b91e46311c35586590fa6241c579875d150617e450481b506aa330c6aa8a5c827f2a0436489ef0c9a288428a81df027e228c3a94af9851e2bcc077875d13a62be453680d7160b156c52e4af98cd62bcc077875d051e2a1c1f18b050c2a2be40d0916c960b03bc78c866b051e0f8c3518b05161324fc1b24b0581de3c6414789ef15e61d745418a8706aa282456c88e90f0e3bdc00a40ef851e0f8c579876b160a1adc0778e2b1192186a582c9d3051e072c54083e315e61dac33e8a7d060a288414789ef160a317c66c8014960b0a3c4f78345150e20b47708014851f2c14536828f27be2972582d26d051e012c5438b051412342493e4b0593a6288419783e30a2a249416689479e4a251a147ca8707c624944e9925d14120cec5828a210a2a0b34457894b051e257a582c35b1aa92bce58280af15e6292c5438b2515022c244e9832f077a1b243a988f118be) (ReplayFast.packedGroup 6 0x42d40e98137037e0d542a9855726b2273a0dfc1371c3204dc2cb80af1c96024c2d78f890b5e14742cb8c17072e238c46e8c9510ce2d3c41982831aba15e42bd84d90ef21ef442684010a72104464e40a3856e1662026c1d3026e02bc294841b06aa01340518d0524ba4ff2051c355001a0c145e886930ed631ec4d181c90c1a183c1aa8ac320520c146818f5f0b8223e42a4819b0c5d01360e9841b026e02bc29492d5037e0d6404980a317a201343b58c4f1a850d6609b8359015d106e20d81ca8147028c7f2441b83a604dc1ad8d050aae15aa200c0a7024204520e9c13703a614a4942404d91de2dec93c855300990fe64778b7b0e8e23c41b991bd1da24332164c2cb0b9d074e09b8cb107f2080c0e98137059202bc04985af0b2e00546758d6f15a23e2416a88f1139a27a462f8ad487f304dc8458137059237a409b80af012616bc28e85ed07f2366c00a43f9996204da1d7c68f17790b2670b81be83a7074c09b80af0a52005439b88ef05920d662d78e0e859302bc14c8d4f19d50a6605781bf2221074e09b8ba31c3106360e98cad088e409209bc929026e0b241ac8a0b015e2bfc0c68a23115e080c526418d859204dc14c852901ae06346834359859204dc14c8529001a421c0c6c18d0ed50b2614c91e1053206fc09b4299826e1a240428299256227c439d835514162bfc4ea9021149a1cd4294809317ea147463e88e310ce1fec29c8f43084e06840d68df117de2a2a14cca23083614a409b86890532282c5f88bf50e760d844f88a8d13aa02bc0428a4d14460ef456a880316f647ba14cc137015e02145268a2312520b7c57f88ae83b73b3c52641a39e6e25a20c6c203026f14a474841339e6212f4899401b815e15242a685ad01c632343ad4019831a006c7f580191cc9006e0c6801914f2006c54e8ab3155604cc54981bf154a2eec09b81a30c82024c2c288f113f600348738899109e3ae20dfc099247d068e0c68ba3142a068c51682cd02662a4c00c8a7900362a745528bbb0bda024c478851d1069068e80f818c82670634099901f031a04cc5d18a15159a295c00c8a790126147400d8a9d156628b492782cd064a068ca038aa4834717b46cc8dbe8267006453c818d01261474555801b153a27ec006905d142a04cc5168327059a068c5528f470bda2dc20d1ca2d031a2acc4d394070ec2493a099c18d253a0c0400c818d001a285400d8a9d21ce2aac82e89fb14f2024c28e85c308e22acc49e8aa51e8e06540d1889708ee4c4406d8c83085e257c099850314ad068e2f688a1116a23bc593919f0ea21d4c2dc89570e9a33c4154885b24d105e60d18178831b006495440ef8da2076c6314019831a03bc00c80850d120a620c6c0ef037e006400d82f102160a64345801b01de00640df82f1021628b44fd818d05aa290a085c75f021603e439a418d81de28b40df8aa503be277c1998a6905e2006c54e85ed1566295c4978e9b0b4a201c10288a508a63f6a077c019031a2a4c3ae801113f6006c54e81bf1772140c52b8ac721ce28545529135084e3ae444e8b6301dd063600c89df0b86158485a92b114d21a245dc8305031906fe16481bf13f50b2600c8d4f25aa0b220dfc0191ed22a4c33889df040e00f40df8a2d0e6a1cec3868e1a85972b0416543158f721812165c74d234506fe18081bf059300643388298837f330400cc01b003206fc33c9403253a07420dfc019007a462c00d81bf13bd097e1ac803d04be07440b380f3030a0b2416593c7062d0b2e07982c90a924d2c1ac873b1666454c9958fd701e235dc220908f204a01ac13084008593412c44788f8853f15242a681651571097e574937083471d243e440ed886e181200cc01b04be00644fd8a9d15562a943208f470346140c7108a2d01da28520d1cab30036068c937825f003200f44fd8a9d15562a9432085ed1e8e2a4c5dd88f118b6349c6328bdf08a628b40ea854d0a922ccc07990990b82139c1fc8d151aae4dd4148d09301e1068e4ef801b08e2068a12fc0190036097c238869303a21e0212fc01913f6006c54e8aa514ae024c7a3829104be349a148cab3154a128455582a90c823d1c4528c5b11e622dc5dd8b451aba33c4380874d0d4e3d0212fcab30036277c00c89fb14ae0d1455582a901262a7455286411e8e24f422985490b5a1d4447988f711721e1c67887010d521a9c267801521d2372c758805d808e017442f401980362a745558aa50c823d1c12f8a57052211c480f8019145a493c6df88f118be316c6158b5b17c50a4612f801b03a24ac4497425f8036277c1b18d05037f29a40d1c1d112dd03b62f680ed18c90636860875d212d03be46d8a42814719ac43e401b803619f458c81be8037006c53c80ef254d006e55580ef14d22acc49e818d056e27ec33281bf1c422de42818761142a230c3358a2d12ce277c82c84430f362a947a3809303be0b3402280e3003623fc4c780a30346201c62f8b87114a23c410e862b053e249c87685b90eb506fe0778dfe831b2aac0778a691566295c0c68a930ed61cd459286851e8e27ec7b38a42831b2acc0c6866b0d0a31840c686850cd603bc0df82192596230a10cc4c506aa40d45618443205506fe52b89df031a1a144fd834515560aa43358aa5156606fc0e08c3d070243a47399142837f06fc0c6868513f6)))) (q (q (ReplayFast.packedGroup 6 0x1dc933406f815e0b7c03780b3152e02dc27a8a2711262a843528c8b11be440a05bc06f01662a5c05780b7203e13c47f58aa0816f02cc498806f015e013c16f912f03a21d740088739228e0c8c3fd87be816702cc3ae804f0e6a3fac057806f05be44d49038f490a9200542d6810d24a502ce22380af00de0e5c02782df112602cc80f9297253e38e416683bd161a1d4c3648935128d02ce027889303a201be027806f00ef1a145b6827080df4b64223404f801a29cc027807700dd02961de894e80ef00345248077001a029496c8a74814b003416f86eb21a501de00680af25b201dc36480a524da287a052c00d05be0ef4944875280df00348ec8893001a47645388a6d009e16442c980af14e629241cb892105be27b48b28feb17ee0ce425091b514b61c2c31a87af00a223c43fd85f718dd01466ae8b450e99013e057800d14e629b4524839712420b7c60b88e311ba226462d8b4f1aba2d1402785f923b21d747f58a5b0c8a014400889ed22ca0ce45d888fd117901460578c1711d21e1c4718c5f001a248450f887919564b7c1de83251f324f42027c00d14e202bc53992d914ea1b2420a404d854e4f9a006c051009a3884049800d009e14a405988e311ca23a443388b90f0e459c0069229001a01bc028804d015e14742c681ff1a122fe40df85c3014a273c53289eb0d4a0aa41a28cf1198e311c36886cf016e10d4023885b10ba1d3431b83c11f8502de1a282a90b1a14740df85391ee20304080879507d200bc01c40a580de02942ad89da81671634037804f23f50296219858d0a3a01bc02880af0d4a195c2ad8f6f1ee2241495e88e311ca2374684889910ce22e45a789c50a7235b48d38d5d244633c427e84d30e9a1de431a80c50f290226052830c809f013c03789db001a15aa027c051001a02dc059866b0a52497491c83dd009e068466580af012600546b7808905aa396c5bd8ce5245102de02883551e3200340378585001a48a404980b716f6339400a40b780a214a41aa800d00de49744d181a1015e1f7c4778b950d920a3a059c00d00de48a42c280930b1a014492e80af002a33941c3914511d21b243c39434811328744e489e50f0a286a037c04d25b2014465a804d00a21d745e880b30112142c7eb814100de317c028804d1ed2024c2c6875d19aa00348b480b711de2dec2ad91da816f35bc0578ba119da0054028804d0eba33547b480af016e1b5413b827d13ea294446c8a26816f01bc02680510eba33547b486eb0e9622c436b8c5f01261474006801522d24a042f6855b106a0b544e4406f809a3da429480930b1a02bc47188f11ede3db412b80151ade01bc8668ced070e0e445d086af0daa24644b640b3811201343ae80b30b7e17a40ac854a81673f5c2de8b228113014465a8089011a01440268f690eba00345e880b30b5a1524983854a816702bc67580930b1a147447788530af60fe400a4051801a14a405b91670836024c2c6851d04460144026875d0022003413388e310ce1fec9fa81ad0166273c7a18503245102ce0df865f0ab602cc6d442678126163462a8014844702dc006822317f20144026826714ca2984352850324e5099e049858d044602dc006852922ce156c4e389c51592276a111c00d00a202dc05792d503ff4fc494f4051809a01443b08d2503fe02bc1ac841a83ff01446a781ff12ce1b2c4f141ff8126003405b8529009a099c47181ff0a3a14a441a93cf059a088a133c0b700a200340268d4f012614740578f6f1eda095c1338f69044614a460683f7279e0b3441a87cb0f8a1cac4788895114a20241e793f5244e4f745f5879318c90fde294916684cf013429480b7001a07fe7b493dd0bda459a028c04d03fe106c05b85291fea003429480af00a22dec9148411279907fe3ae8f54816f02dc133804d0aa63fb471c86850126163405783f70c2a00548a08f531ade06841068b7b09c902de02685290aa6348c0068f850d0a342c63c80b70c6607fc7de8b748aa7013413385530a620d9478c4553809a4b6413382c5015d099e1338093001a01342948503083648c433e800d0aa616164ed856b8ab629922a9cc7d11d21e1c47187fb0d0a0034057801527d23bdc4e2441b801a088a133c0930b1a0134057826716321cec93683230836278c5018a11055200548a09121076e395a20dc04d163249b42234359832a0052111d3db140902de33590731b6a088c027400d8126013405b820325b214a4006858d228201340578529016e1a0c96c80d70406407c006858d06b214747fa8d550646238c43387fb0836154c16683bd139a481406688ec8aa7013405b92d90a52035c0578203203e0034341858d06b2238c3fd88670a3a286c4e480cd0e25106e46e8b4f11c61fec3aa87530b5a1b2456b8a51144e27641cb8c5286b348948a088dd169e1d543a985ad15ae39c205bc04d1fd600540268529015e003405b8761159a065420d40b7802a02bc05b8195016e14a4049800d22423db446e8b4f11c61fec1ac8015059e02bc56b92d50b5a4e0c6b940b78a52024c0069121015e3db45bd8015016e3ec450192d5076e38e47a984e59cb627fa223c015086f0654057441b934e3ec2006cba30019104616683bd24550d6680f929718a64af20e9cba31fd600320dfc02b004e14e209bc9c5284e27a2026c04d03a6) (q (ReplayFast.packedGroup 6 0x232c2e1832684c328dc0498a85150e2a2427a83191502063439888cb169e0f243a986c7062e40fc130801c862f0f5c7af904b1a9a310418b9398831b1bac0498a85031a4e821e4c35101262a1427a892507620f2c81f915316d627bc130895114da23344658b7b169e1614265820a86332a1c5448093150a13d42e18b530b1628841a88a37079213d40498a851596232c5a788d3114a0c622c5c093150a2a2454384f51596232c5a78bd9146d06360498a850cc619844f78a5d06ba06322b6cad7165e14fc2df8fe2863313d40498a8516a61b2432483b107961d4418c87f903aa4b8a193ca3715c62d3c0498a85064e0b54751456b84c20fdc536426184c2274a277c4ef14f909860498a8504c2158c53e426186a2361c27a8093150a15b475682f713a600f42b59093134201ac01693bb14fe09842c58a5d087a14f42c188cf1506088c84d8fe726ae10122c5c0930aca2a122b5c5a513a6024c2b58a848adb024c54283a5204a3f844e9856b8a7a11142a9c56514b913d60498a850aa6024c54284f514420cdc4e944f589ca0fdc536856b149626742728093150a13d42b58a4b1512274c2b68a8314fe11cc54085651cde3f3452e456d89ca13d41fb8a6d0ad6292c1918093150a274c19b834b144227bc1f7cb670b4a088c3b1856d0bc2162c1f789bf0b9b2e1415042f585ea14fa2c5cb670582100c7af937f22b915ae049856b1509161679b874d1109085636382148ad70d244e9455393de0d2c4e944f581263b3453e44f18bda2c9c4a944ef8126158c54244e581262a14504834313a50b8e30182e30e89134e2398a8888ff3d743b842d793160b5c185442b898a485c81a4425870e28da211d349151110863f782ac883717d43ba44118c8629fa1fbc093150a15744e943bba0e20c7a179d39b200d0b16336846701e603c421f8423084906ee0dd866f1f51095e0338cfc82930b044008b66821717b45f0924715c1037e2c883ba811f28bc51682f3011e289c16291050eba2ee41fb810b04ae037a085c2f3011e289c16291050eba2ee41fb810b05e1037e179808f144e0b14882875d1772287439c8323144a037c4f286470bda27244888a1b236a28646b78f89228a39645c48f6b0da6238c474814911321e1c499829c85e70b140478a27220a289406f89e513922444511847f143a021450d8ccb236a128400a873d15790b160478a2f144e037c4f282f30cfa28a436482c51436332c6768e591ade0aa473942c587ee0b14a178a1d139238849be42c585e619f404780df058a28ba179c3f701be50bc50e89c90e760bcc1b28b7926f90bce1fb808f285e0bcc178842108223fe499b441187ee50bc50e89c91fc24df2179c73b226a15041798616811f0fdc047866b0856287420889c903a24df2047c4110856106c2698a1f09ca288c49f808e89cb10ac6b444d3939210ac9e5441b81be106c65e442b8836037c33b873b06ca10ac4438a2c8837106c255c677010a1b6220dc41b1ad62de43b08ae90ce2416220dc3f70836104406f84ab11c20d7c22389fe895710442558d6903a2288a255c41b143a2724298937c88ff1c14511441b8822037c20d8019001a287c21581d10cd62c2478c442b81be482a20dcd6b0cee13bc3738e9c8823037c3388a2d110e330465e40df83f6288c20889c9083628a4516800d143e037c8388d6681bf28b40068a1f03f6104470b80de883707ec23f841083f710447b481fb253a006400681d1143d1056215860083f7104400c800d143e342433c8b791ed241c40258271039e0cc400782651fc240bc90981fb10e110462088a230032224c94b82b724ba00444ff4411882235a45168ba3009e27fa208c3630e761a2c342929687f3003400c43f7943e003451643eba31e4cb21ddc87511c64a2a1dccb1d0f4d0aee0f283b90615051646b878711962b8c1dd814507cd051e378896107ca051c1f5415b8a1614443b191c7204a207c0ad818117ae0aea1eec39b226d0d6635584aa84f7233413d87ab14110c9e4e98a37066e0f1c16a8f1112d10a9e47b87870b9901be0378018851f01fc3fa41c58cfe11242898267091a071401e42679fc23a3a111c3510a22142c7af840483ff232c5718b4f119a31fc0eb809483071d8c34082c11a4239fa027c0af0022013c1cb800d256207fc0c182230b5a152c17880e30b0632ac8714223801a00440278397015e07fc11188ef16f6305c12bc58305e1088e008804f015e2e746b541ff93a2287c9d78c368307004434787350ed64ac40accb73015d02de0e28e94809f00440068a49016e02bc0ac8b73009d056616f92b10395013e008804f015d04365238011149a03062b089cc816f296400892670ed61cd4342804f823e0052008c0af00de013c008926724da0d62059d26d1aaa391c81081828023013c0378a5112324b643ae80111fd6293c6d489e9148e489c02280b30eba1ce419181ad0bda02bc0498015021a0b3c4a687df11421fdc10d8b47233e20343e581d90ef61f92059c0b30eba00447f58a4713d236a4022873906464b6452781ad0bda1bac05786b1002a04341e483cb0fbe228410f8b47108902ce3ae801113d21ce419192d9149e301444e8b63129a0052027c0af00de29440278a1b016627a419380b70dd64b645278823073a259205bc447016701bc02780af1126) (ReplayFast.packedGroup 6 0x2cc0314205840a02bc00a81d10ad6131481a806921ca07e42ec9217011e19ac3cd82d505e22b3c39984cc83f3131481a81c9196e0d541828f19230a4e4410c84a9047e067c2f181f9006915ae00a80af0032065489089e3140a280c9f28a11135a011415483b707ca20b441487e1169e312c65481d50d8e32e47384205802a00640578f6916323fac96c875d1126004431f8739040a023c8bc8bd10106481c7a489c7141e47fc506912113c624345028a030a9246d41db85ad0eaa3e2459588f70b221e1c7ba829c840b2c6431f889325b23fac7b48015003202bc18082d5078e396c1788b7b0b0616941028453237a005416a8b89219a476c4f485ed03be2e4c56a45538602332c057801505aa0f1c72d8b7b06020bc42c191db26ee00645c4801489ff1ce439a836105e21a1407c913489eb011474144ef80324aec05744e58fe63cb225dc4c709761a82269c00d0eba3da45e88011140d0bb6013802905d911762b08a8e884b00545204423815e2ac2208c33d1d510a4e0d68c890a2a0b9409680a081530c744cb8292812b18dc7b9408981520222003cba105aa0254003877c854f0edc15385c51d9d0fee1c385cb0eaa0a9c7c443f78cc6087a169c2d30ee90fd60d6827487db07dc6a68f5f1f050f6e313862b0be61172146c4ff0dfd09ee8618c708107274c04184ee83071adc36d8fd10c360a34049c14b1c55020e1fb89d301262a142a9827b07b6020c05bca7f15022a0c2698a86810709ec1ed8a8314da020c35f826714d9020e13384491502060c5258093150a02dc4f783470c32060c5258093150a06840e48a091da63fec54380bd119a0e5c04140b78d0e02da1edca6d07b6363c53f43db950e13d40498a85030609ec5408a4b0b8624943218731119a2dec1ed874509ae1ac4357877f08463aca1edc183150e1094525427b84f62b5a1b6c02d06d90c9e1ed82a086331d2c73e43178e36175c38e427b950e13d40498a850306292c54485ad0b86249451b93491d9e0e1c7c48f9b11ee12cc3c383e71eee274c2ae81710efd08565cc8730831b0e5c4a782cd218d060e544818d03061b1c10a8a8709ea2a0c0498a851412249451b8909007e09ec477873115962b7431f8a810bba288210ac183042a1c1c54383190b060c5c2f38872862f16b45448183042a2a1c18c858309ea1d8c3638093150a1be418b8c70863313d40c182150e0e1c24351876301262a1464983170bd64d4c2f4805f1c764fcc2034317842a060c0498a85030205fc075939b0bed08560498a850306085452e8fbf13de162c543818d14120fb40498a85031a282410a8a5d1f7e37644f742f39b723c4407285de84c30b3475142158306024c542818d14121b6c5438a8109ea193c1f68730830706345048093150a08541308a83150e0c5c193818313de1adc1798a810ca20c62179c21504c22a0c18b8327030627bc5438763031a28240498a850cd21c642898a5d0cce0bca193c18d14122a1c53f832706330c641f6c8cd007e28da193c2611506024c542865b0cba297459489ee863313d4049873115090c5e1308a83062e144c2c24317870209845418763062e1a8c02f831914fe03ac0c085ea863309845418093150a0c644f78b290aa6274a18cca8709ea024c542818d141219740d68902862f0e041308a83150e13d43b18093150a1c6438f863f07f6135c2c185ea84c32a1c0c68925151209840498a8509ea1bac5658318842b063427283b1031a28242e18093150a2a245438215062e2a0c2858f5f144228dc666803f100623bc6c58ea312d10c5e0498a8515122a1c1d8818d124a1bac193421587da2a241d88093150a08545418b53062e0c6618c8a8087db024c5428a89150e0ec40c689250ec62a0c193cb531502098418cca8301262a143988661064e4e8218bca87031a2494130c27b146d08560498a85150e08540c6909b0e421a8c31f8731119a2dec9a142159512024c5428215062e2a0c13084f705360ec40c68a09124a2a1c5a98a8112124c8c51083190cc20c9e7778a5c86330b3439888cd11a6232c5bd8bc711722d3c5718db31a5e1c0c7c38ba1079e1aac4b64317831a28240498a850582144c4f78a5d0cce0c5a130c21509ee024c542818d14120984160851313de13ac18bca8705e70bac51b426194fe0a6c0498a8515064e8439888d311721c0c3528a86842b08541448034842b0fcc1fa85e8831b2a240c68a83150e13d40498a85062e288411182f30e6223345bd83190582085484d832704c2470218cca87062e15ac51042f3831a2a0c11183510ec6024c542863f063227bc33386510cba29745408a7f19f22ff417983d908090c660c68a8301262a14160831907da2a0404b8410862f06345418a8709ea024c542831711e22ea439883f714da17544f789d30aca2974305d36b1f7d17de53f8643150117560498a850cce194432e8a5d150241c453f45d385820d74201458b8ca21b6c5404317862e1b1c56e8a36864f0e0481287450a221a8c84d431781262a1454384f5064e0c5a2c2ca5d01262a142b289d287931abc31b4327831a2a0c3b18093150a18fc18c82c113de199c32e8a5d14fe144c6e443198c7e0634541876301262a143908d0114ba199c025815b13dd09860c08872831b09845108093150a2a1c54484f506322a040c683178e62))) (q (ReplayFast.packedGroup 6 0x1bc0478325002a0ecc0088f530e5a030400c40b38022003c00a8599009e003c347940280df04dc07b80af016644bc0088a0f001e005403790908167003c057804f002201b400a92d525c200643b59121164a02cc01f882b11a226f4972413781ee013c0088aa125aa44c405740f7801e4ac4008861d01ee0064027800f212903de008800f002a49b42cc404f802a00440078599015e00640068015002201b40278a0714920edc7648082809f013c96a80af16e60062027c019002201b4057807701ee023c7a98e3920da013c74440f7801e4ac203bc00f039600460088ba300ee03dc6b7800f015e006400a808f05aa332c03680830b5e2b44675940f026d03de008800f06aa4d62008c0f7002a01dc39c8bd106460d8400880af1ade0b1c0ac808281ef01dc007876b02ce03dc008416780ee0d8400840b7802a023c16a823504b630b41bb407780ee003c86580b70cd601dc00c80af00da020c2c385af035502de03b80b682b3006403685871996023c0078015223204dc6078b88816f003c3c0406d816e01b40078a0b13e229340ac8a8f002a02bc77b806f80c620aa036c72d084601b41aa808f0032005416a800f016e27c45268159151e0aa4037834520da36220acc06d00de003c52680b713e20d144948015003200341c38a6f015e0edc0ac8a8d002216641aa808f285e3fbc16a88c720da2a2c63182a307ce4e74369816b0d5e0a720acc015001e293405b8019015e0edc036806f13e20d1433880772396282c1b2803f11de05643ac85ad180215242a5846d1ec105663388019002a0e1c36393ff02b21fec46d82e7162a2a2c05e81a11fa24ca43c681fd130905663388015076e00640068a6f070e2044471837715b2305c11a86a30b0612e429e4077910e0062036c1591e32003c05b89f100de05646aa8a5f008a02bc5268345002a2a340b389b1151e381403b8ca9141623c43f08d7b060a01b20acc015001e293405783b700de02dc4f8834512522a2c0ac8a8d0c8e12840b38a8f1c0a0aa465488f111e623dc62d88b90f0e22ec95c870107d23ac405084cf02d61d320b3c00f26b200420acc00f1e0a429205bc0b701ef003c5df40b78032003c1ad800d14de0564007801506c2282c01f882b10060d6c047832301ee2a2c0378a4d151e1a9461380b718ad03de00780150e5a1a1400c873b24da2d64191808f263e472c50580c1807e396c21140b781ee30c2048c03f11dd01de10c8ef680df003c4ea4063807e0062030c56113b1004600d80110cfa005439d800f00c6166200dc00f1d21004600c800d001e004453790d714b50046007801b00222a3200dc00f0036005400c806f0e7602bc0308091105623bc0418077168a02dc49489f1149a27540ed91b5070e0edc6ae85ad053a152424f8f4912f502de0578015261203045234091815e489c00a8019001e225c5bd809121d60edc89c85ed17d62934499886b0b662caa048cb7b015e003c91380150032059c04180f300ee02442c38b891d86476a048c0150bda227c35780af16f63a7c44b8beb0106203c00789f1149a47bc2508387002e160c2c987ed0a7a18d421389c30c0a132c755874d02220dea03bca4f151627cc4eb93ad15790186007806080df006c007806386aa01862a9808e8037003c0e5401193b21584531400f8032003400780110036281c6848019001a224c92e91d88037004400c800d001e2484524806f13a2006400a80af00c220ac4018387076e0cec1f3801b25aa07ea00dc33b1b7203dc4574011803200340078015149227b40088a07015e01844158ef714ea3da40374011801e006400689ed002a29241c380af076e248416f81d314b627441a28045002229d439f82a917f619943c283e5105a20ac41787e116f622e46258b8906b206240da87d30106164c32c4011801e006400689ed149227441a28015070e02bc1db8921110e4b642698a7314e2023c04191f70122077c8da8c5f0da64e7441688f10d5e357414e400f801e1d745dc88930e720c8c102400f802a00640578063016e00449368685011e35bc7a98e3920da396c0308a031b120a6c069804b0036073c138800f04ca08b47f081768037018c03b801180c602dc00892d51a8e19e40478d6f1ea60c8c0e8846717b61b1c00d40b7974649740e84063816e018c9708204816f02dc031818703f10866364913e83f3332c0318204830f131481a806921ca07e205bc1d100c700640578063016e0c8c4709267030e08cc1a292bc830f276c1a289f6816f08640318015015e111c470873b24ce0edc05b87530eaa1b1c2d685490a96120c22f92110a7a3f842d281bd047e36846f540b7803202bc031844711c2499c00a84a913ee2a6455091b5094217b449a89db070e0edc39d863f043223c447788f718b62dec40787871efe47ec1f380b70966160c0b58017064e0a743f681870da608e4312837b08b61f1a254c387076e08cc39f82a9152e0f9490c913e888f111c00a821906aa023c16a8d6f19be018c00c80af13b624d44fb8a9914a60e1c8c5906d1cb62a841f38f7d16f613bc0b58f7f23f61b4c259829c888f005410c8355011e0b5466f8063003202bc8c5906d24ce3144119421980c600640578015224244c400888e10646111c059c9e3140628341db873e802300640088fb080c700649c390710022) (q (ReplayFast.packedGroup 6 0x262214fc00d08a90a6600687fc846300341184161801a0582148c00d1e0105f6006817c851b00349ca4271801a4bca00ec00d0039099600686f48137003404d425f801a3e7a119c00d267d086e0069320843300349784213801a084a102c00d23e9080e006916283f700348b841f9801a2ada0edc00d2161074e0068ae483a3003486c41cf801a447a0e5c00d200906d6006909c835700347864197801a065a0d1c00d06d5067e0068766833300344fc4189801a2a420c3c00d127105de0068a5482df00341b3416b801a0da20b3c00d145505660068aa8826f00343b24135801a1da2099c00d155d047e0068a66821b003453b4103801a284a07cc00d13b903de006869681af003455140c1801a1a4205cc00d153502de0068698816b003434a40b3801a2ad2057c53d084e3ff2051c04b045902760068a91155e29dc2118597148249c404140998af215fc0a78fac811f28542c38a0a811b00b41508ecb0a8102160068aaf14862a7498b89fa80c71cc4030c6432365013e0068a91155e290480989dc8037003405c4019801a4064515933914a900560068d5880230d244f0400f801a1d9c099400d801e00347108063002a2a340308010802b003c006801b015e0d7c39d8019009e004423880151e32342412f808f1ac20a7c1e38d6501ba18b4235863111de00b440780b7033e06f4035911d097601de72486a08033006403780ae80331cb4211801b0b5a152c0718015001a003c7108063151a01dc0278d0904be023c4f889d5066636e462f88f1100e22e400884711ac23f8c0a083c705aa2a3c54580190d4a195c49488c51cb62dec74f874309a2068c2c8859312d901de007941b0019018e027800f001a006c710835f002211c400a861d00c6081c0428693015e01dc2d6806f0a922a3c7028d7b0336107447880dd17b21d4c04783b1134223e4034844b0d7a403c317407780ee013c007800d1c42004422e804f002211c403182070c3a0214349800d001e388405780770d921d4447885611af502160079261001901de027801100c602bc4ed800f001a38844ea89050d92194c03b801880c71874042804f001a003c4e2806325790216007800d1c420044042856113e10216007800d06be187439c804f1c42004405a856123c1018e34283fc809f003c65a800c803700442388e91001e3884006c0850032013c0068063001e1d8400d8b8321a50216027801108e23a42031c01b1982003a027c04f002211c4007801b1982074400a8599001e3304956404f8036003c00a866b0a62013c3af94030b31013e592801b8036003c02790b50b860054051801b0022158495e404f8036170c0578083001e0054047801927f23f247d9401b87f21cb400d8a6f0846003c00a804f166642d48f082b71fe5013e00a808f078e472c505801108e2275489a83290f36038c18680631005006e1fc801b009e29ca00dc00f07f20044238804f003629d496c8d4f244e021200dc00f0ec21bac00d8b8121a502161fc89d1002a0064503803f0fbe0e3416780af001e1d84041801107c629d496c8d4f12f229c44f684b722ca011419f88230fee086c45f808f0f96076475283b909c9013e057800f0ec2004423880150e721cd428182f106c644d47a985a501f2110c86f914c8023004402783f914b5013e008800f002a013c3418b79010a035c04e8598810b0adc007404f8022003c00a804f1a9e32d47f58598809f003c255801b803200348ec4011801e0044042801b0166013c710803d01320234059800f007a2f247af83f11f96118c27390e10a9a355c68a8290811b23e45c580f321e615242e0808d09ce06646ab908e8133003c02780850036388424492bd0032478405980af002a023c16a83c701322a8454b89f50666396c5bd936d010502660578015011e0f1c16a800f010a006c0278e2109124af400c80b3013208cc3648f2a813302bc00a808f078e0b5400780850036013c1af873b0c7e388424492bd016627dc54c81df15aa201c62f88a511e22f848618298809f02cc00780850036003c1018fb1015e026402740b3875e003a04cc103001d013e00792570029006e04c800e8023247400780af0036297c0278cb506be299439d80190c7e0044531926f0d920adc4f5807780de1d4447888ef11e6316c45c8e51051a020c2c3885316f600547138edf0c722d243d3857b06e609643e3406f8b5e020a008c00f015e013c1af873b196a006c00c8a6514be005409a867914c227ac12f89cf0d4a023c19982d5078e004472d406d8b6624aa027c01b001e2814027875f00da1cec00a811f271625d2036c015140a003c00c803f11de200c1f183232726373a027c015140a006c007873906c6047a00dc00f002a00642818e21011e3d4c50289cf078e0ca429a4011a066020a007c00f0166006a007c04f001e01b40378a51255a00440368a03002a013c21b406f816601b40088a030c3a043400c406d816601bc027800f00da187403b876b09fd01b607b80c10bf2020c00c801500de023c1928383076600447a9804f00da00fc2c394271ed6200c41592df1762343c4ed816f1c6a3f0c0c5827903660c243e687b301d103de0608011141e2c94027800f0ed503060278011001e030450792ad002228340278a1100de023c93a89e3003201bc047801507660044890873e8183) (ReplayFast.packedGroup 6 0x1b5e1cf84d7025e1382134c2691f2514b629688ae8d971b2c54e46d1919a1b2e01f8a3a84d309a413246c3807e010a35fc7310cef23342b3c03f1489100e2e5885485c717b449e89fb21ce19da134d1970d2a0b8c19484030ace474c1348731119a234c465889716f622945a78ae316c211ec6068d8b0aba13c44ec42e3a3a6159c17184038c86477a171c3010a2609a4191814d0a3e0d0c3b18fbf05822ca44ec86a30d8e17b417188ef0ea61d441d885ad080604e41ff42698e62233446988cb1752225c5bd8e11114a2d3c5b0847b181a09a42ae89d9138a17b45938f1f1f5e243c41287db139a079c61a8b288bd7144c58085eb0bb600d22c4c76305820d5c204822b0dbe07cc2c4909a82f71d8c7df82c116521a8c43986c70dbe05ec37e46a985821a6659484090dbd1a5e398841f919a0c5601f8a3484d319740d68269119a225c5bd8bc71c2211ec6068f21227a18d420f831487eb09841fa89e48d2b385c13243098ec60b041ab840906111a4e323865f01ae385c08f4691834a085a204c17f07b21022347ca0b032a28e2345cf5f06351a263b887a70ff11a164e88343140d1a0e2af8a608a031404128467d8b5e288c51c8e0515b919e633d8de28a3f3a4c19043e987d209c220dc25908362152282cadf0a090c0e28f8302805700ac01380291dea243233bcbcf11790846167838304223092338d12f147a283c3ea875304ee47321a3c3470ee519ae5a78ae31aba199675187d48caf3d4c1948e5a8c9b19b434e4641a2b628a44fb9089154118c60bb8579867603e226acd5d168a469c570449f8b6e13542bc447788ee127c3738034893f11dc82a8bac88ef119c77d863087d318fc34e80b2813f0fa404f83e6886b19ec679405d893e0172050c7790e9a18dc050843519890ce619c81ad119a234c23b8b8703d64efa1cacac5119a2f1c44b874d05262b844c58395123d18ce23392e70c6300d456b405d80ba1c02316c30b10aa2f0c9e08207016d16c63ca84e885a70b441694491822248ea22dc45b09221e7a25fc2cf0f4e1f1c3f584bf0c71150e22985b0872b0e5405044118d8e08665978ad708ce03cc6208c210b8203c401e9052842b05342a182151ea635bc67588f111de23dc3fd8c5f1752203c3c393790ac61cc46b1855f043213ac5028a61143a081c2088383217247341738d2d1a321ec41564543829a16bc49491cb149a2a2c51c8a0b0a8618b41c18731119a232c46b880f169e1e1c1bc91cd07ce044c2bb87a50f2a367a10aca4d14720854316ca8b0cb6297a20ac36d0829150e2a18a4c8c4f45f45024543952a0edc51c43df8ffe1822144c643153d057e25e8392823703e42b0818880d7173403540bb83720a22033c0671382150c22080f112e602ec0af811a851307bc4df831d0452058c14483de8af716bc63843758e520dd42bd462382ce109414f8fa48917119c37186730a264b9c01e848a87e706041f9926a845708a4115868d0095185e808802c8c2716346d2460d879a1b540f289068bef2fb44008daf11d5179e01f8fb88bbb163404144578c96044408781130c6e18e44b08d0d0eea17cc22b8624841f1e9c10787748bab0f1c7a642ab9f0e1d44017875280f31fc444082ab00f216ee03e85ba89d31b44274414f829e1de44b481130aee1e5441a45858c0218242f8825308390ca62c28fc70652040a2e5c51d0105171636882aa85c7225c5bd82e28b2f1c5429e458b849e220c158893308621fc42f887cf0c110a3e01f842484a316d42d9874f0e02094469e828f056116167e381668aff193432481988ad704cc5528aab060a2e9a11dc02d098a509411d90348637454c105831a88df071429f8cb71d1615247e9900908dd154e7eb939b1df514d633489928a6311bc3f185470a820724413451982fe4e6a14ac2b9052a1c7a10ec04506660872281c55b01f113fe2898ca489df029c29c4329865203e2006c00d22a113b617c82fd038e068a051c2c10145139609985970521134e221861289a3112429e900f12ee055c03485a8899f1ca42d788370ea107e62ab80f883570cfc07c4033820607e40d580330331132e2c68c5889734c4c4fb866714c9099e276849c838b071413386c3132112de16f834306ce00fc4ef44ad8a3a380c7b644ab8ce632fa254c1fd197d127e37d84ad0e010d3601a8fcb1fad0ac61a682b08043191c010400385a2000a04cc7290131007e00f846b1c590cae37580b2850b0ef44b8402180160a12001c00300410986195826081df0f34077442d922e10b2004c58d001112268e2886a8907161c938432f865e509a1f7c35d07dd0e4e8728518867b0cf41c9448195de04ca232d2f5026511768fe80b888ab188c052444786c230ba21bc681263910a68d980d6883f00ac459441d8052229a1fec0351dfd0fe6339846487e319ec2ee42438052090a1dcc351232108be1a9822e8273017c09c41198c7e04621d9cef102650ebe12a842886f71afc99b436d88e241ea1b5c2ef02b10da6977813286cf47a421243659d0a040a1b1ccd102650d866bf842286bf25fc05c435b957604321accabf02050d5620f8480864b32440bb43219d820662184d39b006505360a68a030692271a182ca1502660cf452b42f18c92189a163c289064104266b2810911dd0036006836c856f003466d42a1801a))))) (q (q (q (ReplayFast.packedGroup 6 0xb241718253107233d20c8c8cf0d4a2b144668b7b0e8a04c44658b4f1f0e234c45c86550d8a16440c88637059235741714191919e164456288cb169e3e1c57188d31172233442986a50caa094c1278b030df61c9439385ef079e0b8c3b8884d0f2a1f6424993c106160c3c3a78da2811f020c50880d5040e01b4506808f0322196c70b8a048323489450189ff142e243450a861d0e6223344658b7b169e2b8c8d08b9d0ea6005c2d687db0a96038c7c7830d050206440f4408f81aa19d4103806d13fe285c506808f04d2196c502836516524f84685836f965e3ef49cd42e992361464594426987c6243450a861d0e62324c46685910b262dec3a2826905931cc44658ae3169e233444b863710921f5c16a83c718fe3a8c16b81e8811f035416083e30cea01b44ff8a17141a243450a86a30d5e23ac36d84f71f8a282c04785af0592196c33c8a0485931cc426b88cb11aa2d3c4458d650b9e04a429040d580da27fc50b8a0d121a285403c852913c619741b788cd11a6232c5bd88b9169e035435288cf054a1d1409882c92342331c5ce85c712d50b2650a88cf13c60dbc4668b7b0d4a1d14098890d142e0a944658b4f1f0e2b8c46988b9101e225c32e805b0b86166c7578d350b321dc4424883b04a63e5c67a405b82621a9420f87270be20f3c17187bd0fd2205c42b85a300b608e41d083c7007636e206ac0d5010507fe1e383cf0cc90356036848f142228344f1836f119a2dec32e806d13fe285c4868a1507c6035464987450b06023c2c8859307f228140ff82699d3e28020ffc1ff109103561f18a0d13c60dbc46a888b11962d3c32e806d13fe285c4868a1500f21ac435780d509ae09a42cc8a0b0a4216bc69a81290506157c164426994221b6c35183e3121a28543b18269140a0ba41c88a0085d314840ffc56503fd035650889e313fe243450a85290b061d04047859307f218e450287ad0aca03540ff8d9480db285c5068a1500f214a417486a5119e2b1446688d31196225c5bd88b9169e1d141fb847d2242285435287450caa24345008f3709aa01b475784890ea913565008f37142a0e3c1f1820702621a94486896b0e060fc42c58a0488fb243450a87ab14010fde50b82e900f228344f18529142a243404182a5919e1a9456288cd16f61d1409888cb169e195436287ab26da164415288490c6a469c6ae874c854b2b144698b871172233444b865504a60a94304870307ee11f463942e9941a2844174865d273e278a174ca11273e3ecc17487311196020c5a78a03142e18746ae8331196e3f5c13787d5086b0edc50042e99422283422c89e30cba3ecc5088a1505d2324c2c183f90c4d107e0988603233a094c3bf43f98ce643f401e939b07f2340419ec2b91fad0ba650887630d461b6c31382698a2619cc38c407984d201e40ed82e9067a01e43188102867b01e4194826907da06d2181d1a7248a0b8a174c0790172040c086826902b204cc3528233019a03e2171c77909d22b044c1428f82660a3c08141e78a3a106a03cc01b00f229c41348a750d0a29e4503841f1589028628a8493014e16e42c0407980f23e4a03ec7dd0c6e2c9c56092e30fae17d469f81e680f309a403c85c300fa02cc7d8814d0e62233446988cb1752225c4528b4f16c202841718b7d24ce2962171cb7b08f6294c5568aa11e3e17b45938824814302cc7d8814d0e62233444b8b6111962d3c46988a51c223d1c5558ab3154a02842b58b4d0ea617b45768b27077a0f043fc839509aa081c171407d84d201e403e82e9060619541b54303829a1cc44668b7b06062df473088ce8607294c63e808285d301e403e814d0c3a09a449e836915562acc52b8731119a232c44b8bc71c222d3c571833d234e0ba4516924f059a146c6c58ba11c7a1d3403f86350fb6320c0f442e988ee4cca03ec079029a0ba203cc0791e5e10d48cb826909b60c0a03cc269086a02cc8cb83e30b8611c429587310606233446988cb125a2a7454c8a9f152e2dec45c88a5169e00fc6068db31e0e48645a986370ea2055440e805d07a21e8401792950c561c045a281df00f1017603e8d3d00b914ae1348435232e136e1a192bc860702cc1f18731119a028406dc03f254102860598731119a225c5b088cb169e234c4528bc71e8e2aac5598aa5169a1d4c98787510bda036c4c3815509b602841818e3f12ad10d68cb843506520fb4762443584d210d413891970e6223343619332886b465c21a852b1f2510d61918329086a3b12295c2690aba020c4ef858d119e0daa174ca1504d228442ee88ce84d3006c13282e904d2040c31882e904d2040c29581ab033114ae3b182e906520c8c354444f82663a9c30342e984ca184c17482690d2a035c05c810d0b96191c0cc85ed089d07ce1608b290ec60d5c204822b03e6223401a8fca85d3184c28982690d2a02e406b85ed021a040c0998697084e14ac29b853310aa1f2c45088dd0fee305c1748177035a0664594854305b11a5e30982690d2a02e406b85ed021a040c09980f9019a1bb40cc869703f612b404146978bda3efc35185cb1675184e1348103059e1092227c10d020604cc3e588dd0fee113c0fd87450bfe0b92227cfbf0d46184c041439f8b3e113a067c39f0b42033c11b439d873a06bc481426984d229c434a8a73140e1a14321869714f1) (q (ReplayFast.packedGroup 6 0x189c0bec7630bd6405c096c513224a17aa012c003154a17b455990e713f6285449e90010566119446688d31196225c5e388a5169e3ae44c38b27004a2aac0618f471a4e2d4c5ef8b8f18e2103c0aa88bd072a255a012caa513f6439c75c84b1142a1bac521893d004a385443f40a183aa028a02fc67300bd01d61678b64804b0e2c3d1400380b6000c0128ab3153e19dc5624025804a020a023ca57148643a410840258006016c03c8529004a01d402380a11516157c33c8a6081431a944678ac50b0e05f2023c2130e621b1410b88cd112e2dec69c8db3025a1a9448b936d008e18d405089f0825b1cc446a888b11962d3c4668217125a2a2c31b85870b5e15ec81984e90dde46ea023d36d008d01d601280030dd60da4549857b0d8e04b468e8de4804b000c375805b004a09c439888cd03d600fc51d8075040e000c375802504e207ac10b805b0e6223345bd8db31a7200fc4658ae3169e234c45c889716fa1a9448b86370fe20ac437d84e91b1628c41f68a1880eb07ac00186eb004a09c402d8079016e01d45be821480eb000c3758025016e09c40f5821700b61cc44668b7b1b6634e44658ae3169e1b1449689f30c6a0cc43c78075144a4b0c07783cf0e99085e35585911925085639888cd16f636cc69c88cb15c62d3c46988b9112e1b142e185290d4a233c02389170b2218dc31a87f101420ac437d83310f1e13a403a8d8b13c902861d58731119a225c48b88cb169e234c5c38853035a322413a88fd0e4a1c9c3dc80a10e9907ae0128aee83d328b437b8a42825b1bac85f4075996e01d2023c655008d0096012867b0d3903b63d38854804b11c42e180030dd6016c03c8529042606540128a3b008f1cc44668b7b1b6634e446988b9112e1b145be86a5119e245c2c886590c6e18e43fa885d1076011c67a89830e0606b42e240258006084c39888cb169e234c5c388cd178e1b14238805b0c3a24f454e89fb21ce03b48d382a91aba1dc410f874d0ef21e2c3ec802518d61e541498729059a0ce2076ca9d0006084c39888cd112e016c4fd90e711962d3c429880f178e1bac0ca807903d2119471289b70e4a1c9c2f885ef084e145405e812d0a8a160c7f08245074603b440a84a30f763c520f4c93d0d4e20641668477145906465268a23077a1efa0a9cb4f077a2e743a98ba102a61df20c6c3bd031905f64668b7b220100ae1e38c7f17420b5c23f400b8e62233401f8a3e8007020c001800b1532021c5458e170d05002e001800b02fa2ab2005c00b000600ac8f180d59c2e0052015c731010e0fa2005c00b0006016c03c8529119a00fc0158a3f010e4e7c70b8214810f19d468586db17da24ec64b9039006a021a047ca47000a2872015c00b00b6000c015808f151e19e499d408f858219d401588cd16f6385c0428d112201021635185f6805723345bd802b0cb60fa404287430b060ba44c6402b919a2dec23d8d39119600fc5e38897005628fc5a782c10ec602143a187450b0616441c082e90c6e0cc404785ad0b6e16e42a5877917e609bc7eb408f858219d463887550d8e0ec47e28c9708324a940fa80a2810b19d435186db1f89002e00180791556002c04287310cb629a403683b2810b295c55588cb169e021454993091485002e555800308b228b403c83b31556002c80b8aab0cea0ba46858596810b2bbc036c6750a2611849f0836f0c65002e33a8fbf1f8a29a4363865b0e622664521400380b6000c54c808f153a27cc1758a3a8007016c0018361156627f41758a448007016c03c800b010a0354001405f87f201b47f0805f057e34049cd8bf3165d000e30e85290e62233401f89e71926164c39888cd112e245c2c88b7b08f618e441d86590fea1f6c31a863715b2232c5718b4f11a62e1c4298bc7035a322400182750e4a1ee46c587770ef2029c2db8f2718e10216005805b15560d8c4fd90e708ca1cc41ef87270be217bc4668515136e07a404283630e62232c5a788cd101e27ec1f1819101d907a62188e1714d106461c48a4281db04b449e86590c6a1fb440d876d0746029c7c8837f0ea609f411c400b80b601e4294800b01da035435786b10c3a1cc446688cb1752225c5bd8bc710a600fc5a78d39005618dc31a87bb03220e5c3df8d5d077e1de42db8c7109b2279c0d68c4d05ca1004394858083231ac43578731119a2dec69c8639107619643fa87db11962b8c5a788d3170e2f1c44b89e9000609840c840ed8016016c042c08514ad002e02d861d00f214a41f180d50e62002c46688d31196225c5e38b87169e2b8c01580ed007e0fd44f381918d621cc44668b7b1a721abc32c87f5055e18e441d87db0c6e232c5718b4f11a62e1c5e38897035a000c10b80311b16075c3a087790f4e16dc3d440ed945a1cc44658b4f15c6362c130861d21da1f5206ac2b7011f385c275400b86020f8c02d861d00f214a439888cd11a6232c44b8b7b178e2e1c5a7802b011e34e435886af007e196431c87db0fea20ec4f38003835a09d4157821703d6002c00185f117ce03b2047d09715561a8c577806d8ec619cc1fc85131d423f8202dc61d00f214a450a890d141a285c03689ff01aa081c04786a5158a23345bd874500b60f8c890405b8322233c3528ac5119a2dec3a2813111962d3c7c38ae311a622e440788970caa016c2af859b1a6a) (ReplayFast.packedGroup 6 0x8e47a64197804a061c09980b90206108c05f817703f61bac0b6c42501930b3c01f83b7105623bc3aa8f590ea6252c922895d04ee06b40d78420814700940998103007e200c03c802b0cea116403681671b7231fc07181d50a96028c01a903d18124a9205fc025084602e405f81db02b2108c0818133084a06d488483ed11ba1bdc0b340bf819200ac01281030172020c2128133030e0e3405f890301ae06b40438198817f17b4167803f071a26bc45088ef1206238c46e8b27130e06bc0d38899106a203405f919d04dd03260158025020602e409981870d4a056404180c9010e066421281ad007e08340cb87df11de164c3aa87531742018c2dc8e530ef1032601281330172020c35786b10206035c2f680c9020604cc0c3842503a20b3c10688e311ba069c41a880d04dd032605c80d702661abc35881870b26018c21285ed007e22844778b27130e1e4466e8778817f0b3c79487a70ef61dba015c025031200ac0bb84230143040c042c425026600fc1db882b1e1203e202cc47b238a34ec31b402b804a01640ed802b056e19e4138402b804a02e402c81db02060624212813302b2442401f895b11c6200c477819911320fb4211813308e61a940b38d331e6e00aa02cc0250172032402c80d7084618fc0428425004a040c05c8133007e200c4d788e30ff62c544a681a1033211640b38c7f1c2e0282042c0b91c2e1a4c042819880b3108c0c480f90206016407c85ed020604cc2128233059e00fc4d780bf11de238c60f8d330ff620d458a81a7010616bc29182830531048601f88030bce188463f4095826600fc477875502120ec4009816680b304cc0c38059084901ee03d816d012a173a06dc88911e2307c141809523761de202cc6af0d6200fc02c88ef00c6307c69987911f021de2064c02500f202e406480d70846040c0998425007e200c2cc867508b22cf40b381d518fd021616086750109032621181890a5217b40818133030e1094167803f071a22844778b27130e34cc3b8807f0ef21eb43f680c901b61d14119890311c623747558835101a43ec09091d681b70e3416786b100c634ec2ce88dd046e2ec44068121239103260998103084a0e340c3805900c61d14119890311c602fc0d788990859018e35883c880b30e34167859d019208da012c025153a28340018a9700b22a643688aca80b301e40128059149e018c2e18a9f00062a5c506852901b620ac46688ef0e622bb41b6808300a221a42b48a4f153a24b451d90eb059e0406423810120bd036e01286cb141901660318003004a2a5c03c80592002047497d4063804a0d7a02cc025153a1cc43688a0c804b0164031802501b5079669b81e505410856357859b1925009601286430e62233401f91ad0c861cc40f5c8cd007e28e209fc59d0b5e148c2be85cf0926157c28240db804a282c031864300061cc4466889716c22dec02c80db1dbe280206dca0b142e190c2f68731119a225c5bd825311962d3c46988a509e234cc500406380b2000c0128a0f042a23340314059876600960018059004a3ec4059873101b62332012c059004a000c0f5813f0c861cc4466889716c209ec2b38a1684f7190c39888cd0dd6081c04f8a0304eb00fc518409f8c861cc44658b4f11a622944c388cd1e3e17b444b8b7b04a6235c3c3827510de0f04759856f013d09d632185ed164e261c278807f07361fd44d984d6827f000c0f58059154e04fc528882b141e0e5c47792450dd619c20f5c1eb004a01e408e91d484df148c25f41eb83d6190c012805900061cc4466889716c2020c321873102f609a4135d17b1465094e358874504a6180a134c6430e62232c5a788d3114a2334127839109f5093e5bd8e9f0c8617b45938f1f12a61e4466e41eb804a093c0f588cc849f000c03c8731023a4c6a0f5c059027f000c10a8a0e81db01e408e82c106ae0264115819b034222b49858b0e8133152401a85db056901660018aa515662854012807900b2190c39888cb169e234c45288cd0106295c2f68643164e261c4078bc7142a011e6ae807f0fda011a02ccaa50c861cc455988d3114a01645558f4704f622ea02cc11d14d2020c3758aa50bda190c39888cb169e234c4528b27130e2b8c4668bc7112e0164587860511fa12c404c85b90eaa0f2c5214099927a1d2c3b888ab05a603b202cc6eb10a6225c55285ed0c8624f40d081a703d61d243b8813f0f821e9c02c8431233a21546cf8099094e18020f5c2c10ec6362c2dc8a2d0eaa0d5c2c483b10d7209aa09fc1af034e225c55285ed127a1d2c3b888ab0f4e1ad442a841505a504763b185eb202e3efa076cfff0d6900960f58025000603b433b82b281db000c01281eb0566233406d800305662334800803f00f203b44f38b7b007e2f1c44b81ad027e28c2076c2b3119a2dec23d9001112e2d844658b4f11a622942e18529049e17b45938f1f04d21b7c0be80b504c21a8c4398c93161e1d1408e877f034e0b84076863884d32dec23d814112a634e404142618ec61b7c38c871b0a160cf2127c2b3119a085601f8a3c83d707ac50042118e62232c5a780510c6a0e6c27d41eb804a285c00191ff2002283c39888d3114a232c5a78b271f5e278c46688971182235c3c38ae3117224347d8833513fe07ac501912122760edc9228eb3121507ae03c8cb70dbe))) (q (ReplayFast.packedGroup 6 0x32dc29785e502ce169c6e28437033101d604280a300ea2a9c5598a17148a00fc46687310c9e29ac0e2831e80eb033c0238141010605a4074893d142a2a9452b90e9059e0404534864f0e6223344658bc7101e09645a78c2500ea4bac8858b450316044c4be410181d2021405181c5194503a60b480cf0106021405185f90dd64484074890d141e280c1db8101140a193c3988c59119a235c759859116f61e1c4dd90ce82030edc05185130cfe0714503858d1eda451447486c70f0e1adc4a183e481d305a406780470282020c04280a30bf203a465b803f105635bc080893114a2289c3df87fb0319040601f88cd02421cc2074d1210b86028c3758471038a0404074803f11de20ac3388a5081d300fc47782cf22162d143a4886d0ad216347b6823711c6239c01380e882d3033c02380851486280448a8a31046609f43988ba9196e35bc3df40cf808e0214067812723a9033e0238085019e28040b48a07024e3a620b4ca0f02fe1d8c05181c5140a193c39888cb0b7e32dc571852f0bca27fc2d38335086e278a067c047010a028c067816904ca049e0bf8763024d05a60e28aef007e2334398863f071a0714167817f0ec616fc2f28583046e02f413d40cf82fe1d8c0678043024f144c59040cf948605fc3b1808b0146071413e87310b7e23342f28b7b0b06169c7f0874701d60afc1c08bf30a62153a023c083010a170c05180470266061c081842301ae1094167803f071a20ac4778169075205dc06783b71d9e3574654810d108e252c82f83e5049a02f40d081270536257431a86b7205e09b42c882351a1d05a60518085020605a413280850ec6028c081816903f6169c0758fe10ec61b7c209850b0ba23f5c11e84e30a9105a606b84230b8619fc0e2810d034e033a023c083010a028c0b4820f02d62acc50a8aa514d2193c5218731119a232c5e3880f169e442c5a2820d008e295a106caa514d2193c39888cd041a15640a7420d8ec62a94534864f0e62232c5a78a430b4e3f8407581a70d0227ec7c887530eaa1b1c2d684130a92142c298416b841e189c10781690b060214051816b2242135c31f827d041a0684123826484fb28f43278a3282d7160c051816b059e0e3411b84d7017a18fc13d82648243193c090427b8ec6169c7f0854101d60afc3918d490ba24d9a0b5c7630b06028c51e8a330086193c2d285a71fc2135c07582bf07021b7c12584372136102c203850b1ebe05aa107c085014607146518085014607140b48583041e09be8cb8a06841f028c119820d03421bca074c03f11de442c07487708203157408040e990b21ed41c682cf01d215a43cb84ad0bea083a119c0a3038a427a0b4c1690106028c2fc86eb046609bc4868a17142a283c5008a051406193c1db873118b2233446b8eb30b222dec3c389bb1efd09be0b4826f154e2acc5228a6b007e193c27c426f846605a4041826f127a2a9452b8a4321d229a4167864f0e622334465880f169e4c042488b4522163b3c2bb811308361dc2137c23302d209948908083010a028c29f80bd03a23d4c6b782e7046e1fdc5b18b4f101a33ac2b985710fca1cac51e89151462115450c41d18a7a112c745853f08de16f43f181d0846705a404280a30ec608cc50281fb237d08ce0b48085014608cc534826f0ab229e2137c76303f508ce0428169014608cc021803f119a1cc431f81a684671d8c05181fb8a7e14f474588610fc6112c0e8c49d0d6e1b7c350824121f1060633f81a682d3021405181c50a26020c0c08169142e28545008a07140644842c683b71f1207447b54169814602140c081c501060c7c05181c5213e0b3c0b49121007e390c4668731020216342ae84ad139a187c8a24101807e20ac1678a49124227441db810082d30b3c0e2867f0a262a9452b90e914f20e0c28e81fb239a0f9c14d81690bc61adc36f831683f720b44148ba9106a2d3c398861f195106062898763123617840c0803501d60ae427f41d18b5a397a049c0a30cd2186c35b9259012505e63b18681058210240d340cf826600fc477882b071a0b3c0c38177019e21dc1db8ca9248a0f9c5d086d502f106be5188a3d068e279a0d6c6510c9e27aa0d3c6b704c1065e30d88c91c6505b62968284829f0c5453c40858036028c0a78103010a166421240858312108c0b6808502ed05b62118189084a01be34086b709a601bc04a414f829e166405186b7195e358a0a7c14f1416374c6c780a2829f053c0518681152638c4734414f829e028a090c1211439053e08486810d6e39a430a8cd309a6112c0d0843723d6358c75d820c82131a0414540c9859a1a94884803f0baa179c08483c711c623bc13e86cf029e41ba051c0c90dd602fc0128423020602e40998187014605dc0fd816c814700ac01280b900f2065c0518424832f1d8c0cc805f0cbe047a064c02501ae02fc2118103017204cc0c380c902ce0b340cb8177040602944a586210bfe1d4c5da8ad8832f009405f80d7005601e405c8645023e191c08e8198819300ac01280bf0172035c322811f0c8e040c2118199084a144c3758133030e00fc1c688ef019205dc3b18b291f7e0d5c36387510ea616b41d881390bc102fe0128423017e065c0128133020605dc0ac80b90d4a0e740fd8903034e2b6c46e8b4f11d21e1c47288b906061fa421291a7076e) (q (ReplayFast.packedGroup 6 0xcc00181b50026006a015c2cf071a08da009c1690055000e0d4803301de430401980ef1556004c05580030c9a29a4330873111962acc5ee81e883570f2c66e40ef81de06a61918329002602ac0c0c3310d1503be0778013000602ac326862681df020c0c080ef0026000c0d589e1077606a20d5c013000602ac0d5864d032e19840a1c1431465065e16687310dae23344658b7b178e2d3c5718db30052065a0d5c0031392157450f90710aca28720cdca6b0cc21afa0cbcf871b1604920c9c58d0a3a1cc436288cd119621945bd8b4f15c606fc0a88f871b161de20c0c03301de2ab40198a29142205e60a18a3e81df004c0018bdd02f206044868a1713c603bc4a841818026000c0bc8bdd006606040c9855d21a5064e5ee89c50cc60bac4e541818026000c5ee803320e212e439888cd007e09aa0bcc01300062f74019921c82df3bbc0c086c70b5a31c2055c1790b3202ac0b7418188ce19b441882c50aa105e6009816f07da0ca20b7c01300060054838801a82ab3abc3bc8eeb0c6d050e166803f078e396a092c6c5042e25b2009c013024a00cc8604125802628544ef8343004a328c06984a481db04842a4401381da004c507834313b103b607680331f62004c28f89c70c4e15740698a0681db004c092808300260d0c1a080ed06521b243248301139600fc45088ef0ea2442c5a285ad0b721524229862b0c4a064c5704029804e00a43bb891080bb207402e409996a619243648c7102aa2b2c4668b7b1b66232c5a788d3114a22e45e38f07181a050c16683cd166a1fe404c81df25c5050e488814302a336cc7838c0d0c6d050e0aa881d110216ec1e84013802603b450b803306b21cc4084c90d01df28043d58082802703b4084801302d6233446988cb16f62f1c01f88b9170e22945a78ae31b662cdc51e89e70c92020c69c82170c6e050c7a98a1903be2b9c4c78a4502a22d1407787788287192410b8637103a170c1f18301148a017632486c916a631c42dc83d10f06077402e814308f218aa0b5c951159627d2009c02501da081c041801302d63d4c1f186491596085c36b88cd11a6232c5bd8bc7007e22e45a78db3166e286452280998c921b247c380988027020c01280ed002605ae51e803f119a1cc497c811d81a6390a009c6491596085c4668b7b007e34e45228acb119a2f1c59b8b7b1b6618dc3f888cb169e234c45288b9007e192410380250bf20f8c3648b53056231c41d887011396004c017840d03c20472076c033142203b4019816b12c628420b5c033004a053e4ed836b0aca034c532410982120eca08ec6590c721f4c0d98c6b0ee904261b2814f0066097c347814f023a166412f83e30852147c084414f8066097c0a78343253e006c0b4c0d30029053e12f811d029e2a340f58aca829f047421486490d9215ec041411d8066478a084c0330afe37043648b5311a6232c63888b9114a2d3c2d985b50d92157c2e4878304a21dc44ab81df020321041ed40ed954228fc4fb865105d502ae7628a00813318dc44182ab0e010256552806f96a62aaa02cc033141e27fc50881cd1401011e51d914f147100ce0238059006601bc02c804706520c2419080799d2601e2037c059008e01bc019c14d0db600ca037c06f008e01641948459064201e60d5810280df011c02c832908b23b147d94059808e016404a81030c62040c0238329064603e419f819902f2035c05c8047020603e419f819900f2047408f86450266011c191832900f20d9c01f88a1023a012c037409580b2011c1948323029a147c04a8179008e147c03c811d0c4d0256023832300b205343b183290a3e0b042048095029e026413285131f7e04840f9861105b1026634081c501560ff204ac04700b2053428f8079023a011c1918329029a012c28f84b711420d9c1a189d913ae190c4ef806f8ec60b0420486df0132114c0cd8be103aa03b4114889b115a239436686a080b301642118189012a040c02380f9067605dc19f819906ce155c037810c812b01640c484230206011c194807901f20cfc19d819902ee020c2d78095002a1a34090916f0a9a15242848100812b0254212405986ca0164084801a829f07bc6fc412188be118c7af80128213011c1a189d50a3e04242af89ce80b30d9402c804700f20d0c4ef89d513c2147c0a6832906ce3b241d88013002a117c21e8d030a9a1524080c0f30b81016602c8e8481d32dec76f8d3309e1016603c80470686275c4f089d513b20054023852908e2190c2f68343120a277c749832906020d9c25b82cf114223bc7d78c1f1a661dc43bc87491082016447188350a4e464c085408596f63db404240a38cfe3b4c2248e8f027a123428785a88127117c6a04085829e281a023c0a3008e021404980e9020216fc56b82648203028c3348bc527363f5c43d92cd1dde4ffc4aa92c7014619a408086c1089a377a080c0a30cd21c741aa884a81d319a48388d0b01d216fc65b854b009605bc7de81bb032d03a63348bc51fae25540cb4093810a024c02340d981b21d42067c6a3192501d60938180808f020c04286eb008e01d409981870206108c06b8425059e00fc1c68803105623bc067817719520edc4a586d507ca093402887ef055a32dc10240cf80ea10940818047010a028c0938133007e200c16782650b7e05fc3b180d70846) (ReplayFast.packedGroup 6 0x295c2fc861d148643d449183831c6a309413c8376804f002c001814d004a00cc555800520e229a4330873111962d3c55980138006295c0028033148642fc4dc8ca88017009c0058012804f0014001814d004a19b4828400b805e00a40058003029a009400280271ade198400d864d143a28cc01f8656805f00cc0178aac805300a40028003029a009483880138016004c0198aad128229ac5178a450cc21eda014c003029a00940029071005100be0058013072e000c0a680250bf2001430e8033126a456c51487bf059a22bc05287fb18be247c4898c2b011220a407d81528053002c001814d0052009c33081431439009e0058f53000635bc0098397029a1cc42708ba9004e1efa014c03302f228a2005c02f0006053400983970106002c0148731010a2332017c00b00660bba005c003029a00940029071005e066c005402f80060534012800520e2020c019800b005e12e4330932300821b1c1d88753012228ca017c013072e000c0a6873109ae233446588d70b262dec5e38b4f0f0e36cc1769245234e0492005c003029a009400290710066002c0a784b8801700cc001814d001500a63318661005200c401789fc806300149b18b2c805f00cc9e44029800a00cc869936314b5004e001814d004a00140198a530026198452390712331004e001814d0e6209d4466400d8b22164c31a87c70199001600284230066056406b86c9000605dc14788ef19521092002c0330006003471c80250bf200145598a17154e2ab44a08a59145e19247fd8397059a233446988cb11ae051426b80310dae2dec45c88a515c61e1c6d98ad905761aac02e86390c6e34343e887790366077c9578d3e800b000c0068e390026170c02c808f00f201f404a807d00f200340018e39011e016401285f90026170c014893114e6289c8ac82cd000a22bc2ae87fb18be031c0c68c2b02a620a2014c397000638e436486491ff601345a9802918e2135c46688d3077a0efc2cf85a116f62f1c45c88a5122218e431b879d15b21f4401786251a7e0ebc5c64095800638e40198a511436393452486490bce064c04c407d80f200340018e39011e01640198aa1126a294c53a816d145101e603c8529001a000c71c808f00b2009400985c300fa00a44988a27000a22bc5d480bd0e623b4c97c4029872e000c71c86491ff601345a984d7119a234c46588d7077a2dec4528b4f0f0e244401486ab15b101e600680031c72023c02c8025006624d4320807901a62ea498a873080fb00340018e39011e01640198a5114a6286c3248197010500360198003001a2acc50b8aa7155a296433b8ffa80bb4e140a3812b0c6d00360068aa500060c140198094801b000c0a6800d060201740198003121a0d645078a03142239c45038731009a2d4c1df88cd11a6232c5bd88b9114a2d3c7838f9500f90176006801300060284055816b119a234c46588d717522dec45c8b4f0f0e36cc02e893114a229cc4fa87bf072e491478381510552198c3ee84e915821c0202ec8cd16f636cc46b878711962d3c46988a511722f1c18085c30d9219245a9805d072e305c56c82ed096600a43ee8f9515822c9c69f80c280bb00cc00188cd16f636cc4658b4f11a622945c388b9032a0c042e1891913d22924606815100ba020a055c0a1001a00cc05587311596477c1ad40ab8142003400988cd007e28f44668b7b1b66235c3c388cb169e234c4528bc7040e0c042e1864916a602ac1cb8c1715b20bb425980290fba3e5459380c384862e32055c00323310286006803306d500360198003001a0c145528095955643a45a9400d80060534019800d1422283c0018a03086a2d4a014c397248a469c3648649042200a43bf82a907b900a6108877f0dae1c9c16882f1164e2b82006c003029a00940098033033e32dc04a800d005102560098cb7000605340128033033e034c014d31504ae1cc481a88cd00d22dec1c9815d1646160c2d68c171c9a31c2009c25f0026062400180a102ed004e12f8003029a004c04780290035023e0018033249e0252014c08f0066097c001814d00260164320816b119a232c5d48b7b178e2d3c6d9802922ee064469d85b502aa3e1c8d38a1a811f097c001814d0026016401280d30006004c019825f029a4c5439888cd178e2ea401481910abe023a03cc0030066456c3df8a528027006c001814d004a004c00a800d80063a3c769813d104e26ac0064013800605340b480248007004c194800301860c8c0c040038006032406b803302b2108c364801300f2066407680c301560992076c0130652000c081813301a6020c212810d0b1a0e3414685ad01d90326001803303b5030e00180c300260ca403c80c88187000c06b803303b6000c061810d03f20622061c0330006056421186c90312040c09983e3084a06d401f80c301a622d4477811f0ea21d4c3258500819b1f9c3e140c987da0662015c6ab09fa33ea009c013005600cc0018423020606d42128133007e200c3378bdd02ce179c4cf8c7e8027000c0c381330066056405f82130026108c015810304e24d8c0b385c301720324212402b800603bc08681030266109407c80cd0bba00aa077c0130157000c01981db0846056406b86c9020604cc0da842501a600fc2f388ef02ce1d443a983570b5a0ec42a4897308d2110c43885408027)))) (q (q (ReplayFast.packedGroup 6 0x50409389cb108a087451940238006004c8008731119a225c5b08b7b0016131465b808300522a9c5228a9f13fa278401f85ed11822ab40178a5918b23dfc2c185930b221a8c36f853f0a7a18e42138eb9034a1e9c42a82dd00461034016856514d6045c2228fcd047e1274350402f800632dc262802e8053020c00990010e62233444b8b6111ae1e1c4658b4f16f6016402d8031070e00a462c405ba002233444b8b6111962d3c46988a5147a279c51d8a311e3e3ebc460821080b3000c0058083196e004c8008731119a225c5b084c500821eac02c802f1541016600190010e62232c5a781ab119a225c5b087ab11a62e1c262826922162d144f98a9913ae1d343b182230fde01641d88f5f0ea616f436383f30bd101660018a9906a20f8c8db840503aa01a47418117008a2982020c003098a4a84017c76310e61b7c130812d0169004e0058013154a2acc54e85ed0c86290c49e85c30e62233446988cb114a2d3c571910b164e00bc51682d51aca31fc1e7885503c61a22017c003153a190c39888d3114a17b44658b4f164e290c88588d70f0e1314013820722520e040178a5721d20eb49228b5307ca09144da40278006070c0dc8fe100d5009600182c106ba471c2e988fb0a22169488e82f502fe218484d888d0455004e00180270016009404184c500264c6c08b824500d22d9c6b7804105122a9a020c32b0062010454b8a2500b2238c46e8c5f169e31fc3108cec80b324b45c48f7f0b26164421c4041870e190c51389d905aa0104401882b01fa36e2020c38716f6203c5c48f7f06f217ec3744031923229441348a4e8027009c005802501061cc446688cb112e2dec4078ae316c200c45538a2f153e0b542f6825904a600fc55680131cee29640f18387001a2e2201fc8cf0d4a160c057401380060b0400940318e62233444b8b6111962b8c5a78027001600940418031006706ac1348b45144a444c16a83c718fe001c12c82f280631bdc51340278006002c0128083098a32dc1a9802f004e18fc059931b022e144c7e681c322de3f5c49b81ed0059009e00282070e622334465889716f6203c5b08027154e2a7c2f6825314b20e1c5c485830b26164429e84270c0a107416d832d031615d41be402f80060d4c65b8c0716ce00d47eb85a500ce1524283846907fe185a013c8d70f0e232c5a788cd16f61eac0138387171200a67bf83b707ca0f9c2c985911eee18dc3d240278006009c1348a4f07de2a62013c00314a20fbc55040258006081c9508a3d122a291451d86eb013e190c51882c107de004e009853d0b063f8464983a50d46092c8e040138006190c39888cd112e0b041ae85ed084e3ff430286a303423efc1158e3703aa479c4288b4c80170014005802700260acc80088cd11a6232c46a8ba9112e2dec42988a5169e222c5b0802f00524a8451e8a19148a279c51c8a3b0dd62d1478f88c11a6a2d244a485870b5e254c0948123004900be80082b3119a225c5b088cb15c6234c4528b7b236200bc5538a2f152a29fc4fe84470bda0b5410a8edf1182319457b863709ba0f0a017d0010566233444b8b6111962b8c5a788d3114a00bc54b89f3066a2892017cb7b1d3e00bc5468a27060e085476f8d3305aa3a8c2d9896c805f2dec74f80e913e20cd45114027954a290c5598a9d152628b487686430e6223344658b4f15c61d4c6998563000d004e1038027002600bc4bf8643154e0e1c54689d9054e483a017c38700160f8c6b7873118b2233446588d71d66225c5bd8b4f0f0e2d847bf83e507ce3ddc25986370f4a097a013c00b004e020c014806106bd00a639888cb169e00a454f8a8b27662892014c731119a225c5b088cb169e097c1348a8d0b5e0c1a013c005254228f448a8a19148a28e451d86eb0bda190c3988215119a234c46588d51752225c5bd8853114a2d3c4458253164e34d44a9859d09ae04a409180830b5e009609f88a880173bc400590010566233444b8b61010646c41af90a304d246ca005c20700164c6c0138013070e009404140278006002c98d83530106358c012838105f246ac30b800316ce11046818f5f0929002e103800b2356004c1c38083004a009c3218aa7151a27648979012804f2a7c2418a8a804b1cc426b88cd11a6232c2c38593114a2d3c5468929152a093c5454013a54228f448a8a4514761bac04f400b80060d4c5b38d87024211142a685490a7a03cc2e084e71afa160c16c8487090a02cc09b82271822135a002c2df0007000c005810302ee15e40058423001600cc0b080330016056400181770206061c09980050c3a004c0b38203017e0b3445787bf0bf21fec62f818d105620a45bd8b4f15b2305c6d991a717420f3c355812f12d9004e05f8033001606d400581030266001499180410d8e0ec421280910ea5002e001814d00160014019805b1422004c3308a0520e209ba009c0330e62002c50b8a1102122852005c00b156600cc0058aab00060534012800500261984534864d0765004e0058013145a000c52b83bd000a009c53c814d004a1cc44658b4f0ea61b1c77793328027002c0198aab000a00a40098ab28053198c33089fb26c629a2009c00b00060534012873111962d3c00940278016009c51682cd000605340198aab004a00148388a690cc21cc446b878711962b8c466880f178e) (q (ReplayFast.packedGroup 6 0xcc4988a3d15421eac398816b023a4c52019c0030046020c018800b0bf200cc02283b716a624d401f8ce106d5011648a8a3f0c922d4c10b804d077e0842019ca311232294c3d58aca8047000c04180310016008c5538a45012a29640228a7b0b1a316431f8651006627f2022c00312821bac2fc89a913fa19441a38c59119a234c2c385910b262dec5c38a951efe07144f08a6b008a10e41518255043d008e37580830062002c0298d6f004628f45288a2700920e1c16a805514e63db433588dc80ab0b540e28a6300061bac598866b13ea232c40940538062002c0118a3d0092390c0018a511352071402d8c590b0632dc0e84033934a000a011c0030dd6020c018800b0bf22cc402980550132008c1a3845080470edc1c388cd11ae008c5bd87871eda3dfc5c48921006502660418031122a28d40d789e70b1a147446688cb1752194426b8c9310ca2d3c1cc839b168a357457682110e92037c25887c109de045202aca31123229244f490770a3a194426b8c930e620e3c1c888cd11962ea421c8b4f01be2d140d5910b02260dcc0f3877080a7000c00586b70dd6020c2fc8caf02321cc446688cb16f62d3c5a280991aba2bb43a588ab013e00fc7bf805300aa1aca04fc6b7195e09aa04cc031160d02565178d6f05aa2b9c59889fc80cf0ed47ba40659662000a01fc3b7007d012651e8a51225e0fec54640318006002c0188aa51566020c0248f47155619240328b530af643b4549835118f60224240406580622a940248f471566290c0058065145a43b416a8c6303be27ec0698aee80cb002c0188049010a0eca024c0310016012453c90af0ab201d45344049801601f403340318016012404a8031154e2ab4324825f00ba016600184c50bb2019402c80f6812b01240058095128a29ec03a91d0812b0124005807d2145021600183511b0e2684032c44b00d21af408b80030a2e18640e380f68093002c024863f010a4c547ee8064810b000c024863f0016025c02d8fdd00ea006a032ce430c920daa02dc1ad14c6199c4fa404980921cc446688cb16f62d3c571805b010606ac0428065222216dc04982d515ba3a8c6dc80071d8e1d343b8800101ca1474442841b0631024e48887ab1451019600580490e62232c5a7805b01060214032800306a231ec048c2650113000c1a88107196e00f456190f3087e024c2a484871a06126480585d71ebe09fa032c13701120ec403283c72222023e2d78a2280cb000c1a88065134201a48db8b6b01e63de40c281c71c2502263a98b6f1c09021602d800b003601d413240798006025c1a8822318f602a44d18ac301e61adc0d386df0c1e426c681833c80cb000c1a88065074e477492193c2800f232c5718b4f119a0f1c0038adc80b7000c398800b010601e4262903500d201f402c800300ba016a02cc00308923a3c02c8ed280fb000c262903500d226841d281c90ec603ac15f854704da479c85e823b132a00d43c6853b10c24a6c38b407991962d3c005806700f219f4888407980060d446c389a100ba016c035c0031d1e131c26840678006002c04b803d01460052030c003012e0d446c389a101d601a4225900f1586134c24c8d030c5e3d7c8db405d933a000a024d09f0092002a02dc0f70bb101664ca8583019d012600191b1098a40d44e585651466112490b404185ba1db201fcb530e62316446688d700462dec3c38f7f00673ddc259843880470edc7594013864e000a005c03f001600cc011800b00262a9c53d8a45145e17b432182d50e62100c46640138016390c02086430e62233444b8b6100250106005909e8047008c01fc00b1945008e00580330046002c01f8aa714f6291452c86430bba316201fc00b1c86190c39888cd112e2d8400980230bda190c39888d3114a232c5a78faf119a225c5bd825316c23c7c51882110105008e005802300673e4c53840238016390c00580230063474c53d402f8d461b7c38f40238c861cc4466889716c2008c005802f0026000c2f68351254228d44f380a9134600f407981a116223ae4519842721e63f9a017c6430e62233444b8b610046002c00980030bda233444b8351254228d43b18223058210240bd86df183628ca011c00b0035004e13480828017002c009900100462a945218ab3153a27ec0178a2d21da4602017c9fb1486020c00189df196e2a942f68ab3127a131439888cd11a6232c4528b4f130e2c9c0d58771005e00a452b80491d9e32a42d686c70a92152c43984530c5207643d3885505ba17f420680f1094a045c410823f1bd500be4658b4f11a622945598aa51e8e2f8c861875080531d8c00184c5196e00a47af83d70b7a218477f930d0b4a06f484740298006088c1a884c5236e1014034911d261a0a5401a40238026400439888cd11a6232c44b8b87114a2b8c5b0802300522a9c8e78a2f148a2a7c4fe8447007e0f8c16a85ed03be230457b81e5061e319442a83c509ba105c05888450ee21a443ba40298046004c8008731119a225c5b088cb15c62d3c4078b7b005233ac041805b006600c451391bd070e15cc67740298046004c8008731119a225c5b088cb15c62d3c005808300521eac0d58033144e0c1c16a8add0b6e3a8c18c402981060f8c4658b4f11a622945c388cd112e40049508a3d13ce28ec0208a190dd63ebc5a281df1182) (ReplayFast.packedGroup 6 0x161c2d7803b112a23744608edf1692471431a86370c720e0441e80db211a316c0d0825b004218143d38427106a14f41b984cf0b521b1c25d403b8b5e161c2f68b4f162620cc7d78b4503562dbc3a5877106ea210c3e580210f4d00de1a5856313e1002e001868d0242006c5b3850f088a1212000c0010082002a000c001008a2aac01b8a690cc22acc521893d00162a7439888cd1196203c5a78ae31e6e01bc51690ed05aa359456e8c7f1b720f3c5d086c70e9201fc3b887c10fb61fb401d862d0aee1e9c0c7837e80770b5401d818f0472092402b925e80df00045598a43008a2aac01b8a690cc21cc44658b4f1e6e234c5c3800b0c3a0c0404186c5035601fc3ed806f14ae32a4363805513f6277c1548dd480df011401b800b00b301bc1f680b680ab000c1a981f7179a416c02580bb01e100de0008ab31486002c01b866d013e28b487682d508ce3b647774037800201145558ab31486002c54e8ac511962d3c571809f145a2b7463f86c703aa00da022c00100aa1202021c76300b1010604d8002804710ac00140018006000404d800a802f000c1a8831d16d615441ec888e800302640008017010609c439888cd16f601148fd85830b1a003c4908070801f14fc007853c801b164c2c886350082003200bc0010106026400b807309d6010c0118a59099629ea011c0830002026403984eb0e6223345bd80170086008c46b878711962d3c375800b0c3a021c5c48f1a810f06ac2c690770e8246341db8ecf07ca137c13b831880e7005c00580870161005e00580010dd6020c04c861d00e635bc04984eb0e62233446588d716f6203c5a78ae30f0e0c940508941148a2a7c4fe8a2f1efe0e1c358801705aa36443f6837704e63c0a050cced19d62e846ae85ad0632152c140827701c60c4472c83e48127000c36d8675010e2f1459e8c9727fe04d4622802d044a088417d40738132002c05f800780061b6c19884c5196e21cc2a9846b011a090427180768003002c0508099000202dc03782710e6223345bd8083000e01cc055406f80060d4425493b916d60c6c04980f0800f002c00080a1013202dc138873111962b8c5a780830a52028c00391d5000a0264138873100de245451d82a513cd028e001835109524ee485b831b005a024e37293fe8003002c04c80a104e21cc44668b7b112e081c1f68001015e01ce04c82710e62232c5718b4f0106001c0378073153d01be4658ae30151000604c80a104e21cc44658ae3169e002c1f680830002001c0238583119e324c496806e808f000c262802706620d7429e804b02be2c5c7eb81f520c5001e005861d155a028c51f4001813209c439888cb15c62d3c4668b7b0106002c30e825f008e024c0d580a31b72001c00087aa8187000c33a81488143002c05080bd803a000a058c0991a51028600180a110e61aec06e902f017d02860058099016213ac40280a08167000c05e80c30b4a4092050c00b013202cc050874707020054061c0030db61d8c05e8fe1057e104c85485d11966023205fc0990029028604c800b016213ac37580830b06161c05e8a950e62232c5a78ae3014102f600180b10db60cc429f853d1c6e1a840ce8b3d0c7a416c7a4802d097a2c5c12040a18016187451180a1147102ce04c8029002902c633a82c1010e17da057cebd000a1d0c3a2813104e228fc5198a3514763c1c2198584814728a4050c2d503fd0266001800b014219b404c84671dde18ec37380a3015e4e3c0d18dec815f000c777869b2661028e00580a120e201549b1864d05de114412f866302dd02860058099014235bc02a846715ae2cbc6af80e302ca18fc19293a908ba1cc401b88cd119607545bd8ae31f1e4b4497b8a188143020c02a809900164d8c15b8731119a2dec23b80448133000c005809b0006002c00e80030132020c05086a300aa002c9b582b70146324c2c1856c8133002c02a80a101061a8c1f882b70e62324c466858d112e4eac04c807194f601c451a40a18006002c050801c80e701cc53d40ab946a3af47b740a18106027c02a800b20e2028401e82b7014a028a054c0930f562da46dc40a58006119c56b8b2f1f9a42cc01a85bf098a045c878849d0dce0802051c0550e6223345bd88cb001641c412f80470dee024a050c00b0142000c33d835d16ce361c2d284450a1a173401384c903e21a7c64b40a18cf2002a04fc0030016007404cc00b012b2cbc23b80f327520862038c7ab14e901be75e86a50f562a7a02fc00303ee0d4c25540138006144c3398461167a01c40fe8013005a03d47f0887304c623aa02dcad7091600d202cc0030c16017a02ace170015014e087858f070a032a026cb91000501168fd80470b0e2a3c52692f7151500ce16a8d91061a039c2ef4031a0f2000a011cc931efe41da005c03100462a9455990e900de000c01180311486002c0228033156629e452b8aa500ca27ec1a390af11962d3c65486c70b2a4ccc024c0030cfe144c734837b0c2a1c7421f81c105860a1c07882c6808b000c0418023156600c452b8a43154a002c0198003135227ec1a388cb169e277c9848a93038a1292019cb3103a5008e018800b0106008c0198aa71282291452c825f155a192456587b718b2233451785830b1a2dec53d8f7f0d46016401fc003038e041c900800f0c3100ce01180830016))) (q (q (ReplayFast.packedGroup 6 0x35c000810d0ec6108c01480310b5a09945948fbf1602131c03940318002033c068851d017217b414f883510ea16342128623096a1b1c36986d5021e04445948779023e018c3228b7680530b04008876300ad0096000802101f210943b180d7017217b4211802902ce0a7c05583c7004a066432381df15aa201c5c388a518ca1b1c439817d023e02d410e829b0e35009601480110049008600d8001084a108c041818901ae1bac01081990062059c14f80d501f100c600081990846062406b80f90002033c06880b90c8e10942d785870bda00d464d8751192a1ac435788f111de0e041c8889918b6214c0588639233e394431281a10f4e127c75c8475006100d600080cf084a16bc2c386d30daa00d42b08030806b000406780d10daa1b4c05c86470b5e161c2f68d112066238c46e88ef113220cc6998755161e0dd401a87708063000406780d101721ac4357804511de23d45bd888b1dbe01ec0184045819e034435786b11a661d5416584890f22239c0b98dba8043033c0688001084a02e40418189084616bc1f180d7040e00840b3829f04620f1c6b285250a4623c44778c5f16f640cc8e28edf1d3e018c31a880b0eda078c6c8831301fe016a010c0a30d7201a400882c1180e008436e84970d42052c02240d58002033c06880b90c8e18340ef83c706662b54631880318be1b4c44b8b7b11e223048e28edf1a6625b2068c001030d033e0008132819b02ac81a4035834a1e9c3e540278cea342c055808d004e07c464b8c09036e08b401a8fe10e1e1c442f0401780d6005a018c0630ef1002600480308007403c00140cb89a2000a064c4ed000502360468002818f485c00140c1820e000a05fc1570005025e04b80028177133400140b1a11a000a057c37b000502b62608002805b00b400140ab898a000a054d3310005028e5b3800281433fe40014005800a212204fd1870005026e85b80028133072c0014091a11e000a047cbcd0005022e81f8002810331ec00140799122000a037cd87000501ae1a8800280b700141a7403b800a06c201bc2fd000500c600280d0805f0724001401d838e000a008c35d0005002e1a98002800300740478003003a000419180190022002c9009243215a04ec6fd802f089a461a017c0030002007400c8107001500460018001003a0064191800b038e480408392432036151c06e804b005a266c1d6400b8006000400e80190016004481f8bcd26c60262008c01124ce0d2495e401d8006007404d8003007600dc0008323003a31ec01880911b09007600180370062002c000806f003a00ba01dc01b006f000c0188001064636146c380371342112c0118037000200c400183231b0a361c4d0806b002900de01880011b0a01bc0058323005e060401b8014805f00bc94f834b0aa900de01d80791b0a00bc03791e3010600dc23986a513b2104464d4031800600c400e803100b6002c00083230102011e00180471fc20e9488340818102016c01880030ada16945b34081800600c4737833100b500c60458031010e0992018c03100160204000408b8062002c04580008063000c050809f038e016c0008323180e3de401840a1813e016c0058084813f002c95e809f0aba476204fc0030002002c02d83231b0e2d9c03485a5022e0304025822f0b99016e00a86790016000402d8081010e0052045c05d0101021e893800281034a5c19b92bc80b70054001805b24861a1c451405b801647842b192bc8017002c04580808017022c0008d850006002c33a82c1010e1d8c02d804b02b63e32045c08b001600041f5805f8006017c81f8bcd013301549db90da8117002c0008323010e005e001802908b21a2c04586e108da16f429a8c4101c2005a043c0d5001500be4fd834b13bd002e005802f01030064000402f8016000401783ea806300d42a5402f801600040438001064600c4000800b0132027c000800b013200bc04180010022081c18091990692272c4eb89d1076e0e1c2f6858d01021d1c2568f890da6238c16d85ad0b72316c1e9810a813f190c4eb8349149d00be005802f00020c8c04940118022296204cc9d906922942049c003196e131401382f7075a0af411581ef095d023e1f58000805f002c000802f010f328452b402f8106002c00091ab069227844e5848313a9002e00589df094a002c00089df069627ec19b8a2d05820c8c017800b076501e64f9834b13ad01ce0019025238e47041f08297253500be3b18698801700040178d85005e002c0008323005201e4038c265000600f4014812721e63f9c03884f3098640942d580ad05fd01c6001812721e600f47f387631602218401a8f5f1df2101421d8ac280df27f41a589e0805f002c000832300de020c9d1802500e22cb42c682c10ec6144c59481271f7e00bc36380d922e616b41d88139160101c650f833713a1009600182c10ec61314013802504560f845eb817f0a5e2d9a037c2c100161d8c00083230052015e2048c07069a0992022c789045500ee4f8834b13a90086001820b0771002e8d880010016361400d8001002a000c16083230d1a4e8c5b380830a1e111488e916f0e3a14f42a086c70b06185c1c08c13011e3252005d1b10dd6005400580210cfe3f7400d40218006000401b8323002a020c238872f06be006c6c389d913c224144ea89c50bda) (ReplayFast.packedGroup 6 0x33c00680d11f56327c7cd8111022616c44ac400b800619ec34e86788013000c9b1808f0116058c9d480550006001c9b18058800b0034067800300021a8c35280a90171000e0078007019e00040018005039e000400680d1019e0064351801d0c32109c35586ad01ae005408f864b001604340018167000a05dc21182030d921d4c47888ef10ce316c5bd88531a1a3e5431a863907561e643d680830b1a156c0048538802b001c00080cf000600140e78019009a1a8c007c00d019e0004002817701ae108c3648fab0849002e06780070002000c00281cf001a001c0678001001600640698015000600140bb80d70846080c364875311de2dec00785832086109200ac001023e0624000800d01ae192c00180050846080c3648c3b0ea5002e00080cf000e000c00281cf0d46006400e804d0c32002c0678007000203440068019023e1aac356800302ce001406b842304061b243a988f111de316c407800f010614ec0648381084a115c677400b80321a8c026801480070034000842301ae0014001810d0d92005a001c001084a033c006800101ae108c3648019000a05dc1c383b7195223dc3c3800301f200840cc800b00f2006a010c001001a487c0bb401b800e002c01f80bb013d000e00a8001001a000c08680d708461b240028017819e0004041858d0521000e00180170031000e001800d0002035c21186c903120014272810c8007003406780010312035c21186c9003200140bb80c1033215fc07c82a902ea0d140018c23070e1092001c4490d46000c06380be8033001c00081da80270004067800d0172043410d9340800b001c00081db000a047c00980f7015e099400080cd0235004e000805d0a060432002c00d000e000406780d70026059c0ed80870332077c2bf8083000a005c086858d08e2108c36480191ede03648b988e30b6e16e41e68c5b02021dc200cc0cf001a0004003800501ae076c043857f0332020c00b810d0b1a147400984710846000400680cf01a21aac356816703be1b24212829f17b2304c5b888f111de0e442f98c5b10a618dc315883f07a9005e22480228027001c000800503b6001c042806b01020222002c007001a033c00080d708461b240ed83e30312020c2d7858719361d4435186ad0d5623c44778c5b10a601340cc857f192a394400280cb0219001600680d10d92147425a8123000a0dc43e383730be63e8a006c00700020562003c007017a0032003c00d0306000421180f9084a006c0cc801702ee0d14003829f0002033c0b38177076e0e1c0068e171cb62dec4078f7f17120ddc35186db0b0608d403b4007801a00640098006802f005c00c80ab001a010c43980b2802f006400b800c80370064006806d0096009a00cc001084a108c07c80190332006c0bb83b7068a013c041401b800200640cc8189084a108c07c80b90036059c14f8083019e034419983c70b5e359447888ef18be2dec1858c3f238a3a7c76f81d701ca18d431c87a70f72366a00dc019001a01ac037868b0dc211b4620809b005a21cc681849b08821a8412d80908033033c0008189084a03e400c81770036059c19780828037017c00640198186003600080cf010600342128019021a163400d817705222e2436386b700ca0274471819918be08140248264803700040068019021a006c03a811f0002140a00dc01b003300042128423004a00640bb8ca911e2317c0008177010600342118065033208140108029196e1b7a012c001084600640bb800d00ca066435b86c7084a020c01080cd00d200bc2a38029013209743508deb004900a600686b7019a00bc2a38e2f00d232bc65b81d10a7600dc12e84e30d42009613385488043033c00081890b5e2af407c401980021094006806100fa059c14f818901f20004006809703320ccc06b81df07c6108c37583c71b22318c4038c5f0da61b545c388f10d6e34cc657807f023e1fd432984f4801b000406780d101f202e421180d7004205dc00c8199236a191c21283b7070e17b4006810d073e020c2c68f6d05223e2447486d30b721e1c14e400d8002033c068817701f20d1405c84230942191c21283b7070e17b4041800d05223e245c48f6b0da616b42dc88e311d205c42a487791132316c3c3806308a60f9430182090c51003606880cf068a12848da83b7070e17b42c185930b2214f431a8639084e014447888ef11ea23dc44c880f0f0e3ae403381a5053a1e9c22d800c8033000406b80b90042081c00c80f90106033c0688001021a108c0bb8425076e0e1c2f684ad0b1a14747b682dd05b60a447c488e311d21b4c36a85b910ce1e1c02987710ef20a643e88063085e113c29c803b020a093200cc00101a2033c041802102ee109401280f908460edc1c380d7017217b405588730052059c14f80190062047c322860d006625642dc85b70ef2018c2c981711ed500ce00080d101ae02e43228167084605dc21283b70bda33ac1188b2b11e214942918c5f006500c600080d1019e0a7c0b3842302ee10941db83870a261a3408b8245057a1c74363829119da318c47781e3101e096400640298016024a012c0210002033c212817708460624241808280430004014819901060094086851d084a008406b80b90bda108c0188167078e077c6eb833301f100c603580708053000404180250042)) (q (ReplayFast.packedGroup 3 0x2d3c212800b02ce3adc6b2400b8006000400680d1019e043405c8005033211dc0c485af00710026067800d0002109421180b9000a06640048177076e0e1c39f834501f100260068001019e001c0018083000a002405b8425084602e435282b70332016400f8167002a03e40c4833306621bdc046889511ba1d0c2c1853d084e057c3048b1703423782004c0010106109421180b90012059c00a81890006001456b8b2f0b7e00f42b680ad1fc602840524009812a000a002c0030082001405e8002800b000c0038001084a020c05c8423000a00240b3829f001e05dc008800b002a011c0c44015801a033c928936c801f) (ReplayFast.packedGroup 2 0x18041000e000406880cf001a108c05c86a5000a0adc0cc842500120434005811f0436020c28e858d1ede004c47188dd0e4e17bc2f88039118a2264433880d0b6e16e49118e4f0a721d3403f8299014e031431a87ed00563aac3a7837e8017003400080cf0006108c004810d01721a940418f6f11ba)))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok2470466 : (runProg 6 (evenMask 217) (s2470466,get4 s2470466 0) p2470466).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit123444.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H3_R1_H4_R1_H4_R1_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1_H4_R1_H2_R1.H1 := by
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
  have Z6 := (m.upC 0 0 [1, 16] (by decide))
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
  have Z189 := (m.lowC 3 1 [2, 1, 7, 11, 35] (by decide))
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
  have Z293 := (m.upC 6 0 [2, 22] (by decide))
  have Z294 := (m.upC 6 0 [2, 38] (by decide))
  have Z295 := (m.upC 6 0 [14, 22] (by decide))
  have Z296 := (m.upC 6 0 [14, 38] (by decide))
  have Z297 := (m.upC 6 0 [22, 38] (by decide))
  have Z298 := (m.lowC 6 0 [7, 4, 2, 14, 22, 38] (by decide))
  have Z301 := (m.upC 6 1 [7, 14] (by decide))
  have Z302 := (m.upC 6 1 [7, 22] (by decide))
  have Z303 := (m.upC 6 1 [7, 38] (by decide))
  have Z308 := (m.upC 6 1 [2, 14] (by decide))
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
  have Z385 := (m.upC 8 0 [12, 0, 24] (by decide))
  have Z386 := (m.upC 8 0 [12, 0, 40] (by decide))
  have Z391 := (m.lowC 8 0 [9, 10, 12, 24, 40] (by decide))
  have Z396 := (m.upC 8 1 [9, 10, 0] (by decide))
  have Z417 := (m.lowC 8 1 [9, 10, 12, 24, 40] (by decide))
  have Z421 := (m.sepC 9 (by decide))
  have Z424 := (m.upC 9 0 [8, 11, 25] (by decide))
  have Z425 := (m.upC 9 0 [8, 11, 41] (by decide))
  have Z427 := (m.upC 9 0 [8, 13, 25] (by decide))
  have Z428 := (m.upC 9 0 [8, 13, 41] (by decide))
  have Z431 := (m.upC 9 0 [8, 25, 41] (by decide))
  have Z433 := (m.upC 9 0 [11, 13, 25] (by decide))
  have Z434 := (m.upC 9 0 [11, 13, 41] (by decide))
  have Z437 := (m.upC 9 0 [11, 25, 41] (by decide))
  have Z440 := (m.upC 9 0 [13, 25, 41] (by decide))
  have Z442 := (m.lowC 9 0 [8, 11, 13, 1, 25] (by decide))
  have Z443 := (m.lowC 9 0 [8, 11, 13, 1, 41] (by decide))
  have Z447 := (m.lowC 9 0 [11, 13, 1, 25, 41] (by decide))
  have Z453 := (m.upC 9 1 [8, 13, 25] (by decide))
  have Z454 := (m.upC 9 1 [8, 13, 41] (by decide))
  have Z457 := (m.upC 9 1 [8, 25, 41] (by decide))
  have Z466 := (m.upC 9 1 [13, 25, 41] (by decide))
  have Z468 := (m.lowC 9 1 [8, 11, 13, 1, 25] (by decide))
  have Z469 := (m.lowC 9 1 [8, 11, 13, 1, 41] (by decide))
  have Z474 := (m.sepC 10 (by decide))
  have Z477 := (m.upC 10 0 [11, 8, 26] (by decide))
  have Z480 := (m.upC 10 0 [11, 14, 26] (by decide))
  have Z496 := (m.lowC 10 0 [11, 8, 14, 2, 42] (by decide))
  have Z500 := (m.lowC 10 0 [8, 14, 2, 26, 42] (by decide))
  have Z512 := (m.upC 10 1 [8, 14, 26] (by decide))
  have Z513 := (m.upC 10 1 [8, 14, 42] (by decide))
  have Z516 := (m.upC 10 1 [8, 26, 42] (by decide))
  have Z519 := (m.upC 10 1 [14, 26, 42] (by decide))
  have Z521 := (m.lowC 10 1 [11, 8, 14, 2, 26] (by decide))
  have Z528 := (m.upC 11 0 [10, 9, 15] (by decide))
  have Z529 := (m.upC 11 0 [10, 9, 3] (by decide))
  have Z531 := (m.upC 11 0 [10, 9, 43] (by decide))
  have Z534 := (m.upC 11 0 [10, 15, 43] (by decide))
  have Z537 := (m.upC 11 0 [10, 27, 43] (by decide))
  have Z540 := (m.upC 11 0 [9, 15, 43] (by decide))
  have Z542 := (m.upC 11 0 [9, 3, 43] (by decide))
  have Z543 := (m.upC 11 0 [9, 27, 43] (by decide))
  have Z548 := (m.lowC 11 0 [10, 9, 15, 3, 27] (by decide))
  have Z580 := (m.sepC 12 (by decide))
  have Z583 := (m.upC 12 0 [13, 14, 28] (by decide))
  have Z584 := (m.upC 12 0 [13, 14, 44] (by decide))
  have Z590 := (m.upC 12 0 [13, 28, 44] (by decide))
  have Z596 := (m.upC 12 0 [14, 28, 44] (by decide))
  have Z599 := (m.upC 12 0 [8, 28, 44] (by decide))
  have Z601 := (m.lowC 12 0 [13, 14, 8, 4, 28] (by decide))
  have Z602 := (m.lowC 12 0 [13, 14, 8, 4, 44] (by decide))
  have Z607 := (m.upC 12 1 [13, 14, 8] (by decide))
  have Z630 := (m.lowC 12 1 [13, 14, 4, 28, 44] (by decide))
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
  have Z656 := (m.lowC 13 0 [12, 15, 9, 29, 45] (by decide))
  have Z670 := (m.upC 13 1 [15, 9, 5] (by decide))
  have Z673 := (m.upC 13 1 [15, 5, 29] (by decide))
  have Z674 := (m.upC 13 1 [15, 5, 45] (by decide))
  have Z676 := (m.upC 13 1 [9, 5, 29] (by decide))
  have Z677 := (m.upC 13 1 [9, 5, 45] (by decide))
  have Z679 := (m.upC 13 1 [5, 29, 45] (by decide))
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
  have Z717 := (m.upC 14 1 [15, 10, 6] (by decide))
  have Z720 := (m.upC 14 1 [15, 6, 30] (by decide))
  have Z721 := (m.upC 14 1 [15, 6, 46] (by decide))
  have Z726 := (m.upC 14 1 [12, 6, 30] (by decide))
  have Z727 := (m.upC 14 1 [12, 6, 46] (by decide))
  have Z729 := (m.upC 14 1 [10, 6, 30] (by decide))
  have Z730 := (m.upC 14 1 [10, 6, 46] (by decide))
  have Z732 := (m.upC 14 1 [6, 30, 46] (by decide))
  have Z739 := (m.sepC 15 (by decide))
  have Z745 := (m.upC 15 0 [14, 11, 31] (by decide))
  have Z746 := (m.upC 15 0 [14, 11, 47] (by decide))
  have Z749 := (m.upC 15 0 [14, 31, 47] (by decide))
  have Z751 := (m.upC 15 0 [13, 11, 31] (by decide))
  have Z752 := (m.upC 15 0 [13, 11, 47] (by decide))
  have Z758 := (m.upC 15 0 [11, 31, 47] (by decide))
  have Z760 := (m.lowC 15 0 [14, 13, 11, 7, 31] (by decide))
  have Z761 := (m.lowC 15 0 [14, 13, 11, 7, 47] (by decide))
  have Z768 := (m.upC 15 1 [14, 13, 31] (by decide))
  have Z769 := (m.upC 15 1 [14, 13, 47] (by decide))
  have Z775 := (m.upC 15 1 [14, 31, 47] (by decide))
  have Z781 := (m.upC 15 1 [13, 31, 47] (by decide))
  have Z786 := (m.lowC 15 1 [14, 13, 11, 7, 31] (by decide))
  have Z787 := (m.lowC 15 1 [14, 13, 11, 7, 47] (by decide))
  have Z792 := (m.sepC 16 (by decide))
  have Z795 := (m.upC 16 0 [17, 18, 0] (by decide))
  have Z798 := (m.upC 16 0 [17, 20, 0] (by decide))
  have Z802 := (m.upC 16 0 [17, 0, 48] (by decide))
  have Z804 := (m.upC 16 0 [18, 20, 0] (by decide))
  have Z806 := (m.upC 16 0 [18, 24, 0] (by decide))
  have Z808 := (m.upC 16 0 [18, 0, 48] (by decide))
  have Z811 := (m.upC 16 0 [20, 0, 48] (by decide))
  have Z814 := (m.lowC 16 0 [17, 18, 20, 24, 48] (by decide))
  have Z821 := (m.upC 16 1 [17, 18, 0] (by decide))
  have Z824 := (m.upC 16 1 [17, 20, 0] (by decide))
  have Z830 := (m.upC 16 1 [18, 20, 0] (by decide))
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
  have Z870 := (m.lowC 17 0 [16, 21, 25, 1, 49] (by decide))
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
  have Z911 := (m.upC 18 0 [16, 22, 50] (by decide))
  have Z913 := (m.upC 18 0 [16, 26, 50] (by decide))
  have Z916 := (m.upC 18 0 [22, 26, 50] (by decide))
  have Z919 := (m.lowC 18 0 [19, 16, 22, 26, 2] (by decide))
  have Z921 := (m.lowC 18 0 [19, 16, 22, 2, 50] (by decide))
  have Z924 := (m.lowC 18 0 [16, 22, 26, 2, 50] (by decide))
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
  have Z956 := (m.upC 19 0 [18, 23, 27] (by decide))
  have Z962 := (m.upC 19 0 [17, 23, 27] (by decide))
  have Z964 := (m.upC 19 0 [17, 23, 51] (by decide))
  have Z966 := (m.upC 19 0 [17, 27, 51] (by decide))
  have Z972 := (m.lowC 19 0 [18, 17, 23, 27, 3] (by decide))
  have Z973 := (m.lowC 19 0 [18, 17, 23, 27, 51] (by decide))
  have Z974 := (m.lowC 19 0 [18, 17, 23, 3, 51] (by decide))
  have Z975 := (m.lowC 19 0 [18, 17, 27, 3, 51] (by decide))
  have Z976 := (m.lowC 19 0 [18, 23, 27, 3, 51] (by decide))
  have Z977 := (m.lowC 19 0 [17, 23, 27, 3, 51] (by decide))
  have Z978 := (m.upC 19 1 [18, 17, 23] (by decide))
  have Z979 := (m.upC 19 1 [18, 17, 27] (by decide))
  have Z982 := (m.upC 19 1 [18, 23, 27] (by decide))
  have Z996 := (m.upC 19 1 [23, 3, 51] (by decide))
  have Z998 := (m.lowC 19 1 [18, 17, 23, 27, 3] (by decide))
  have Z999 := (m.lowC 19 1 [18, 17, 23, 27, 51] (by decide))
  have Z1000 := (m.lowC 19 1 [18, 17, 23, 3, 51] (by decide))
  have Z1001 := (m.lowC 19 1 [18, 17, 27, 3, 51] (by decide))
  have Z1002 := (m.lowC 19 1 [18, 23, 27, 3, 51] (by decide))
  have Z1003 := (m.lowC 19 1 [17, 23, 27, 3, 51] (by decide))
  have Z1004 := (m.sepC 20 (by decide))
  have Z1009 := (m.upC 20 0 [21, 16, 28] (by decide))
  have Z1027 := (m.lowC 20 0 [21, 22, 16, 4, 52] (by decide))
  have Z1031 := (m.upC 20 1 [21, 22, 16] (by decide))
  have Z1034 := (m.upC 20 1 [21, 22, 52] (by decide))
  have Z1037 := (m.upC 20 1 [21, 16, 52] (by decide))
  have Z1043 := (m.upC 20 1 [22, 16, 52] (by decide))
  have Z1051 := (m.lowC 20 1 [21, 22, 16, 28, 4] (by decide))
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
  have Z1184 := (m.lowC 23 0 [22, 21, 19, 31, 7] (by decide))
  have Z1186 := (m.lowC 23 0 [22, 21, 19, 7, 55] (by decide))
  have Z1187 := (m.lowC 23 0 [22, 21, 31, 7, 55] (by decide))
  have Z1189 := (m.lowC 23 0 [21, 19, 31, 7, 55] (by decide))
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
  have Z1214 := (m.lowC 23 1 [22, 19, 31, 7, 55] (by decide))
  have Z1215 := (m.lowC 23 1 [21, 19, 31, 7, 55] (by decide))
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
  have Z1280 := (m.upC 25 0 [27, 29, 17] (by decide))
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
  have Z1333 := (m.upC 26 0 [24, 30, 18] (by decide))
  have Z1336 := (m.upC 26 0 [24, 18, 10] (by decide))
  have Z1339 := (m.upC 26 0 [30, 18, 10] (by decide))
  have Z1343 := (m.lowC 26 0 [27, 24, 30, 18, 10] (by decide))
  have Z1344 := (m.lowC 26 0 [27, 24, 30, 18, 58] (by decide))
  have Z1345 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1346 := (m.lowC 26 0 [27, 24, 18, 10, 58] (by decide))
  have Z1347 := (m.lowC 26 0 [27, 30, 18, 10, 58] (by decide))
  have Z1348 := (m.lowC 26 0 [24, 30, 18, 10, 58] (by decide))
  have Z1356 := (m.upC 26 1 [27, 18, 10] (by decide))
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
  have Z1400 := (m.lowC 27 0 [26, 31, 19, 11, 59] (by decide))
  have Z1401 := (m.lowC 27 0 [25, 31, 19, 11, 59] (by decide))
  have Z1402 := (m.upC 27 1 [26, 25, 31] (by decide))
  have Z1403 := (m.upC 27 1 [26, 25, 19] (by decide))
  have Z1405 := (m.upC 27 1 [26, 25, 59] (by decide))
  have Z1406 := (m.upC 27 1 [26, 31, 19] (by decide))
  have Z1408 := (m.upC 27 1 [26, 31, 59] (by decide))
  have Z1410 := (m.upC 27 1 [26, 19, 59] (by decide))
  have Z1412 := (m.upC 27 1 [25, 31, 19] (by decide))
  have Z1414 := (m.upC 27 1 [25, 31, 59] (by decide))
  have Z1416 := (m.upC 27 1 [25, 19, 59] (by decide))
  have Z1419 := (m.upC 27 1 [31, 19, 59] (by decide))
  have Z1422 := (m.lowC 27 1 [26, 25, 31, 19, 11] (by decide))
  have Z1424 := (m.lowC 27 1 [26, 25, 31, 11, 59] (by decide))
  have Z1425 := (m.lowC 27 1 [26, 25, 19, 11, 59] (by decide))
  have Z1426 := (m.lowC 27 1 [26, 31, 19, 11, 59] (by decide))
  have Z1427 := (m.lowC 27 1 [25, 31, 19, 11, 59] (by decide))
  have Z1430 := (m.upC 28 0 [29, 30, 20] (by decide))
  have Z1431 := (m.upC 28 0 [29, 30, 12] (by decide))
  have Z1434 := (m.upC 28 0 [29, 24, 12] (by decide))
  have Z1440 := (m.upC 28 0 [30, 24, 12] (by decide))
  have Z1450 := (m.lowC 28 0 [29, 30, 24, 20, 60] (by decide))
  have Z1451 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
  have Z1452 := (m.lowC 28 0 [29, 30, 20, 12, 60] (by decide))
  have Z1453 := (m.lowC 28 0 [29, 24, 20, 12, 60] (by decide))
  have Z1454 := (m.lowC 28 0 [30, 24, 20, 12, 60] (by decide))
  have Z1481 := (m.sepC 29 (by decide))
  have Z1482 := (m.upC 29 0 [28, 31, 25] (by decide))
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
  have Z1502 := (m.lowC 29 0 [28, 31, 25, 21, 13] (by decide))
  have Z1505 := (m.lowC 29 0 [28, 31, 21, 13, 61] (by decide))
  have Z1518 := (m.upC 29 1 [31, 25, 21] (by decide))
  have Z1519 := (m.upC 29 1 [31, 25, 13] (by decide))
  have Z1529 := (m.lowC 29 1 [28, 31, 25, 21, 61] (by decide))
  have Z1530 := (m.lowC 29 1 [28, 31, 25, 13, 61] (by decide))
  have Z1531 := (m.lowC 29 1 [28, 31, 21, 13, 61] (by decide))
  have Z1532 := (m.lowC 29 1 [28, 25, 21, 13, 61] (by decide))
  have Z1534 := (m.sepC 30 (by decide))
  have Z1535 := (m.upC 30 0 [31, 28, 26] (by decide))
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
  have Z1555 := (m.lowC 30 0 [31, 28, 26, 22, 14] (by decide))
  have Z1556 := (m.lowC 30 0 [31, 28, 26, 22, 62] (by decide))
  have Z1558 := (m.lowC 30 0 [31, 28, 22, 14, 62] (by decide))
  have Z1565 := (m.upC 30 1 [31, 26, 22] (by decide))
  have Z1566 := (m.upC 30 1 [31, 26, 14] (by decide))
  have Z1582 := (m.lowC 30 1 [31, 28, 26, 22, 62] (by decide))
  have Z1583 := (m.lowC 30 1 [31, 28, 26, 14, 62] (by decide))
  have Z1584 := (m.lowC 30 1 [31, 28, 22, 14, 62] (by decide))
  have Z1586 := (m.lowC 30 1 [28, 26, 22, 14, 62] (by decide))
  have Z1587 := (m.sepC 31 (by decide))
  have Z1609 := (m.lowC 31 0 [30, 29, 27, 23, 63] (by decide))
  have Z1610 := (m.lowC 31 0 [30, 29, 27, 15, 63] (by decide))
  have Z1612 := (m.lowC 31 0 [30, 27, 23, 15, 63] (by decide))
  have Z1613 := (m.lowC 31 0 [29, 27, 23, 15, 63] (by decide))
  have Z1614 := (m.upC 31 1 [30, 29, 27] (by decide))
  have Z1616 := (m.upC 31 1 [30, 29, 15] (by decide))
  have Z1617 := (m.upC 31 1 [30, 29, 63] (by decide))
  have Z1621 := (m.upC 31 1 [30, 23, 15] (by decide))
  have Z1622 := (m.upC 31 1 [30, 23, 63] (by decide))
  have Z1625 := (m.upC 31 1 [29, 27, 15] (by decide))
  have Z1626 := (m.upC 31 1 [29, 27, 63] (by decide))
  have Z1627 := (m.upC 31 1 [29, 23, 15] (by decide))
  have Z1628 := (m.upC 31 1 [29, 23, 63] (by decide))
  have Z1629 := (m.upC 31 1 [29, 15, 63] (by decide))
  have Z1634 := (m.lowC 31 1 [30, 29, 27, 23, 15] (by decide))
  have Z1635 := (m.lowC 31 1 [30, 29, 27, 23, 63] (by decide))
  have Z1636 := (m.lowC 31 1 [30, 29, 27, 15, 63] (by decide))
  have Z1637 := (m.lowC 31 1 [30, 29, 23, 15, 63] (by decide))
  have Z1638 := (m.lowC 31 1 [30, 27, 23, 15, 63] (by decide))
  have Z1639 := (m.lowC 31 1 [29, 27, 23, 15, 63] (by decide))
  have Z1640 := (m.sepC 32 (by decide))
  have Z1644 := (m.upC 32 0 [33, 34, 0] (by decide))
  have Z1647 := (m.upC 32 0 [33, 36, 0] (by decide))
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
  have Z1694 := (m.upC 33 0 [32, 35, 37] (by decide))
  have Z1696 := (m.upC 33 0 [32, 35, 49] (by decide))
  have Z1699 := (m.upC 33 0 [32, 37, 49] (by decide))
  have Z1701 := (m.upC 33 0 [32, 41, 49] (by decide))
  have Z1705 := (m.upC 33 0 [35, 37, 49] (by decide))
  have Z1707 := (m.upC 33 0 [35, 41, 49] (by decide))
  have Z1710 := (m.upC 33 0 [37, 41, 49] (by decide))
  have Z1715 := (m.lowC 33 0 [32, 35, 37, 41, 1] (by decide))
  have Z1716 := (m.lowC 33 0 [32, 35, 37, 49, 1] (by decide))
  have Z1720 := (m.upC 33 1 [32, 35, 37] (by decide))
  have Z1721 := (m.upC 33 1 [32, 35, 41] (by decide))
  have Z1722 := (m.upC 33 1 [32, 35, 49] (by decide))
  have Z1724 := (m.upC 33 1 [32, 37, 41] (by decide))
  have Z1727 := (m.upC 33 1 [32, 41, 49] (by decide))
  have Z1730 := (m.upC 33 1 [35, 37, 41] (by decide))
  have Z1731 := (m.upC 33 1 [35, 37, 49] (by decide))
  have Z1733 := (m.upC 33 1 [35, 41, 49] (by decide))
  have Z1736 := (m.upC 33 1 [37, 41, 49] (by decide))
  have Z1741 := (m.lowC 33 1 [32, 35, 37, 41, 1] (by decide))
  have Z1742 := (m.lowC 33 1 [32, 35, 37, 49, 1] (by decide))
  have Z1744 := (m.lowC 33 1 [32, 37, 41, 49, 1] (by decide))
  have Z1746 := (m.sepC 34 (by decide))
  have Z1747 := (m.upC 34 0 [35, 32, 38] (by decide))
  have Z1749 := (m.upC 34 0 [35, 32, 50] (by decide))
  have Z1752 := (m.upC 34 0 [35, 38, 50] (by decide))
  have Z1758 := (m.upC 34 0 [32, 38, 50] (by decide))
  have Z1768 := (m.lowC 34 0 [35, 32, 38, 42, 2] (by decide))
  have Z1774 := (m.upC 34 1 [35, 32, 42] (by decide))
  have Z1775 := (m.upC 34 1 [35, 32, 50] (by decide))
  have Z1777 := (m.upC 34 1 [35, 38, 42] (by decide))
  have Z1778 := (m.upC 34 1 [35, 38, 50] (by decide))
  have Z1780 := (m.upC 34 1 [35, 42, 50] (by decide))
  have Z1783 := (m.upC 34 1 [32, 38, 42] (by decide))
  have Z1786 := (m.upC 34 1 [32, 42, 50] (by decide))
  have Z1789 := (m.upC 34 1 [38, 42, 50] (by decide))
  have Z1795 := (m.lowC 34 1 [35, 32, 38, 50, 2] (by decide))
  have Z1799 := (m.sepC 35 (by decide))
  have Z1800 := (m.upC 35 0 [34, 33, 39] (by decide))
  have Z1801 := (m.upC 35 0 [34, 33, 43] (by decide))
  have Z1804 := (m.upC 35 0 [34, 39, 43] (by decide))
  have Z1806 := (m.upC 35 0 [34, 39, 3] (by decide))
  have Z1810 := (m.upC 35 0 [33, 39, 43] (by decide))
  have Z1812 := (m.upC 35 0 [33, 39, 3] (by decide))
  have Z1822 := (m.lowC 35 0 [34, 33, 39, 51, 3] (by decide))
  have Z1826 := (m.upC 35 1 [34, 33, 39] (by decide))
  have Z1828 := (m.upC 35 1 [34, 33, 51] (by decide))
  have Z1846 := (m.lowC 35 1 [34, 33, 39, 43, 51] (by decide))
  have Z1847 := (m.lowC 35 1 [34, 33, 39, 43, 3] (by decide))
  have Z1849 := (m.lowC 35 1 [34, 33, 43, 51, 3] (by decide))
  have Z1850 := (m.lowC 35 1 [34, 39, 43, 51, 3] (by decide))
  have Z1851 := (m.lowC 35 1 [33, 39, 43, 51, 3] (by decide))
  have Z1857 := (m.upC 36 0 [37, 32, 44] (by decide))
  have Z1863 := (m.upC 36 0 [38, 32, 44] (by decide))
  have Z1875 := (m.lowC 36 0 [37, 38, 32, 52, 4] (by decide))
  have Z1879 := (m.upC 36 1 [37, 38, 32] (by decide))
  have Z1881 := (m.upC 36 1 [37, 38, 52] (by decide))
  have Z1884 := (m.upC 36 1 [37, 32, 52] (by decide))
  have Z1890 := (m.upC 36 1 [38, 32, 52] (by decide))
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
  have Z2011 := (m.sepC 39 (by decide))
  have Z2017 := (m.upC 39 0 [38, 35, 55] (by decide))
  have Z2019 := (m.upC 39 0 [38, 47, 55] (by decide))
  have Z2023 := (m.upC 39 0 [37, 35, 55] (by decide))
  have Z2025 := (m.upC 39 0 [37, 47, 55] (by decide))
  have Z2028 := (m.upC 39 0 [35, 47, 55] (by decide))
  have Z2033 := (m.lowC 39 0 [38, 37, 35, 47, 7] (by decide))
  have Z2034 := (m.lowC 39 0 [38, 37, 35, 55, 7] (by decide))
  have Z2039 := (m.upC 39 1 [38, 37, 47] (by decide))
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
  have Z2070 := (m.upC 40 0 [41, 44, 56] (by decide))
  have Z2072 := (m.upC 40 0 [41, 32, 56] (by decide))
  have Z2074 := (m.upC 40 0 [41, 56, 8] (by decide))
  have Z2081 := (m.upC 40 0 [44, 32, 56] (by decide))
  have Z2083 := (m.upC 40 0 [44, 56, 8] (by decide))
  have Z2086 := (m.lowC 40 0 [41, 42, 44, 32, 8] (by decide))
  have Z2117 := (m.sepC 41 (by decide))
  have Z2119 := (m.upC 41 0 [40, 43, 33] (by decide))
  have Z2121 := (m.upC 41 0 [40, 43, 9] (by decide))
  have Z2124 := (m.upC 41 0 [40, 45, 9] (by decide))
  have Z2126 := (m.upC 41 0 [40, 33, 9] (by decide))
  have Z2128 := (m.upC 41 0 [43, 45, 33] (by decide))
  have Z2130 := (m.upC 41 0 [43, 45, 9] (by decide))
  have Z2132 := (m.upC 41 0 [43, 33, 9] (by decide))
  have Z2142 := (m.lowC 41 0 [40, 45, 33, 57, 9] (by decide))
  have Z2161 := (m.upC 41 1 [45, 33, 9] (by decide))
  have Z2164 := (m.lowC 41 1 [40, 43, 45, 33, 57] (by decide))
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
  have Z2244 := (m.lowC 43 0 [42, 41, 47, 35, 59] (by decide))
  have Z2245 := (m.lowC 43 0 [42, 41, 47, 35, 11] (by decide))
  have Z2247 := (m.lowC 43 0 [42, 41, 35, 59, 11] (by decide))
  have Z2248 := (m.lowC 43 0 [42, 47, 35, 59, 11] (by decide))
  have Z2249 := (m.lowC 43 0 [41, 47, 35, 59, 11] (by decide))
  have Z2277 := (m.upC 44 0 [45, 46, 40] (by decide))
  have Z2280 := (m.upC 44 0 [45, 46, 12] (by decide))
  have Z2283 := (m.upC 44 0 [45, 40, 12] (by decide))
  have Z2289 := (m.upC 44 0 [46, 40, 12] (by decide))
  have Z2297 := (m.lowC 44 0 [45, 46, 40, 36, 60] (by decide))
  have Z2299 := (m.lowC 44 0 [45, 46, 40, 60, 12] (by decide))
  have Z2300 := (m.lowC 44 0 [45, 46, 36, 60, 12] (by decide))
  have Z2301 := (m.lowC 44 0 [45, 40, 36, 60, 12] (by decide))
  have Z2302 := (m.lowC 44 0 [46, 40, 36, 60, 12] (by decide))
  have Z2329 := (m.sepC 45 (by decide))
  have Z2330 := (m.upC 45 0 [44, 47, 41] (by decide))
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
  have Z2366 := (m.upC 45 1 [47, 41, 37] (by decide))
  have Z2368 := (m.upC 45 1 [47, 41, 13] (by decide))
  have Z2379 := (m.lowC 45 1 [44, 47, 37, 61, 13] (by decide))
  have Z2380 := (m.lowC 45 1 [44, 41, 37, 61, 13] (by decide))
  have Z2382 := (m.sepC 46 (by decide))
  have Z2385 := (m.upC 46 0 [47, 44, 62] (by decide))
  have Z2386 := (m.upC 46 0 [47, 44, 14] (by decide))
  have Z2390 := (m.upC 46 0 [47, 38, 62] (by decide))
  have Z2392 := (m.upC 46 0 [47, 62, 14] (by decide))
  have Z2396 := (m.upC 46 0 [44, 38, 62] (by decide))
  have Z2398 := (m.upC 46 0 [44, 62, 14] (by decide))
  have Z2404 := (m.lowC 46 0 [47, 44, 42, 38, 14] (by decide))
  have Z2413 := (m.upC 46 1 [47, 42, 38] (by decide))
  have Z2415 := (m.upC 46 1 [47, 42, 14] (by decide))
  have Z2432 := (m.lowC 46 1 [47, 44, 38, 62, 14] (by decide))
  have Z2435 := (m.sepC 47 (by decide))
  have Z2436 := (m.upC 47 0 [46, 45, 43] (by decide))
  have Z2437 := (m.upC 47 0 [46, 45, 39] (by decide))
  have Z2440 := (m.upC 47 0 [46, 43, 39] (by decide))
  have Z2442 := (m.upC 47 0 [46, 43, 15] (by decide))
  have Z2448 := (m.upC 47 0 [45, 43, 15] (by decide))
  have Z2459 := (m.lowC 47 0 [46, 45, 39, 63, 15] (by decide))
  have Z2463 := (m.upC 47 1 [46, 45, 39] (by decide))
  have Z2464 := (m.upC 47 1 [46, 45, 63] (by decide))
  have Z2465 := (m.upC 47 1 [46, 45, 15] (by decide))
  have Z2469 := (m.upC 47 1 [46, 39, 63] (by decide))
  have Z2470 := (m.upC 47 1 [46, 39, 15] (by decide))
  have Z2471 := (m.upC 47 1 [46, 63, 15] (by decide))
  have Z2475 := (m.upC 47 1 [45, 39, 63] (by decide))
  have Z2476 := (m.upC 47 1 [45, 39, 15] (by decide))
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
  have Z2511 := (m.lowC 48 0 [49, 50, 52, 32, 16] (by decide))
  have Z2541 := (m.sepC 49 (by decide))
  have Z2542 := (m.upC 49 0 [48, 51, 53] (by decide))
  have Z2548 := (m.upC 49 0 [48, 53, 17] (by decide))
  have Z2554 := (m.upC 49 0 [51, 53, 17] (by decide))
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
  have Z2594 := (m.sepC 50 (by decide))
  have Z2595 := (m.upC 50 0 [51, 48, 54] (by decide))
  have Z2601 := (m.upC 50 0 [51, 54, 18] (by decide))
  have Z2607 := (m.upC 50 0 [48, 54, 18] (by decide))
  have Z2615 := (m.lowC 50 0 [51, 48, 54, 58, 34] (by decide))
  have Z2616 := (m.lowC 50 0 [51, 48, 54, 58, 18] (by decide))
  have Z2618 := (m.lowC 50 0 [51, 48, 58, 34, 18] (by decide))
  have Z2619 := (m.lowC 50 0 [51, 54, 58, 34, 18] (by decide))
  have Z2626 := (m.upC 50 1 [51, 54, 34] (by decide))
  have Z2627 := (m.upC 50 1 [51, 54, 18] (by decide))
  have Z2630 := (m.upC 50 1 [51, 34, 18] (by decide))
  have Z2639 := (m.upC 50 1 [54, 34, 18] (by decide))
  have Z2641 := (m.lowC 50 1 [51, 48, 54, 58, 34] (by decide))
  have Z2642 := (m.lowC 50 1 [51, 48, 54, 58, 18] (by decide))
  have Z2643 := (m.lowC 50 1 [51, 48, 54, 34, 18] (by decide))
  have Z2644 := (m.lowC 50 1 [51, 48, 58, 34, 18] (by decide))
  have Z2646 := (m.lowC 50 1 [48, 54, 58, 34, 18] (by decide))
  have Z2647 := (m.sepC 51 (by decide))
  have Z2648 := (m.upC 51 0 [50, 49, 55] (by decide))
  have Z2649 := (m.upC 51 0 [50, 49, 59] (by decide))
  have Z2650 := (m.upC 51 0 [50, 49, 35] (by decide))
  have Z2651 := (m.upC 51 0 [50, 49, 19] (by decide))
  have Z2652 := (m.upC 51 0 [50, 55, 59] (by decide))
  have Z2653 := (m.upC 51 0 [50, 55, 35] (by decide))
  have Z2654 := (m.upC 51 0 [50, 55, 19] (by decide))
  have Z2655 := (m.upC 51 0 [50, 59, 35] (by decide))
  have Z2656 := (m.upC 51 0 [50, 59, 19] (by decide))
  have Z2657 := (m.upC 51 0 [50, 35, 19] (by decide))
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
  have Z2696 := (m.lowC 51 1 [50, 49, 55, 35, 19] (by decide))
  have Z2697 := (m.lowC 51 1 [50, 49, 59, 35, 19] (by decide))
  have Z2698 := (m.lowC 51 1 [50, 55, 59, 35, 19] (by decide))
  have Z2699 := (m.lowC 51 1 [49, 55, 59, 35, 19] (by decide))
  have Z2700 := (m.sepC 52 (by decide))
  have Z2728 := (m.upC 52 1 [53, 54, 60] (by decide))
  have Z2735 := (m.upC 52 1 [53, 60, 20] (by decide))
  have Z2742 := (m.upC 52 1 [54, 36, 20] (by decide))
  have Z2749 := (m.lowC 52 1 [53, 54, 48, 36, 20] (by decide))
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
  have Z2780 := (m.upC 53 1 [52, 55, 49] (by decide))
  have Z2782 := (m.upC 53 1 [52, 55, 37] (by decide))
  have Z2783 := (m.upC 53 1 [52, 55, 21] (by decide))
  have Z2785 := (m.upC 53 1 [52, 49, 37] (by decide))
  have Z2786 := (m.upC 53 1 [52, 49, 21] (by decide))
  have Z2791 := (m.upC 53 1 [55, 49, 37] (by decide))
  have Z2792 := (m.upC 53 1 [55, 49, 21] (by decide))
  have Z2805 := (m.lowC 53 1 [55, 49, 61, 37, 21] (by decide))
  have Z2806 := (m.sepC 54 (by decide))
  have Z2811 := (m.upC 54 0 [55, 50, 62] (by decide))
  have Z2812 := (m.upC 54 0 [55, 50, 38] (by decide))
  have Z2813 := (m.upC 54 0 [55, 50, 22] (by decide))
  have Z2814 := (m.upC 54 0 [55, 62, 38] (by decide))
  have Z2815 := (m.upC 54 0 [55, 62, 22] (by decide))
  have Z2823 := (m.upC 54 0 [50, 62, 38] (by decide))
  have Z2824 := (m.upC 54 0 [50, 62, 22] (by decide))
  have Z2829 := (m.lowC 54 0 [55, 52, 50, 38, 22] (by decide))
  have Z2832 := (m.lowC 54 0 [52, 50, 62, 38, 22] (by decide))
  have Z2833 := (m.upC 54 1 [55, 52, 50] (by decide))
  have Z2835 := (m.upC 54 1 [55, 52, 38] (by decide))
  have Z2836 := (m.upC 54 1 [55, 52, 22] (by decide))
  have Z2838 := (m.upC 54 1 [55, 50, 38] (by decide))
  have Z2839 := (m.upC 54 1 [55, 50, 22] (by decide))
  have Z2844 := (m.upC 54 1 [52, 50, 38] (by decide))
  have Z2845 := (m.upC 54 1 [52, 50, 22] (by decide))
  have Z2857 := (m.lowC 54 1 [55, 50, 62, 38, 22] (by decide))
  have Z2859 := (m.sepC 55 (by decide))
  have Z2860 := (m.upC 55 0 [54, 53, 51] (by decide))
  have Z2862 := (m.upC 55 0 [54, 53, 39] (by decide))
  have Z2863 := (m.upC 55 0 [54, 53, 23] (by decide))
  have Z2865 := (m.upC 55 0 [54, 51, 39] (by decide))
  have Z2871 := (m.upC 55 0 [53, 51, 39] (by decide))
  have Z2875 := (m.upC 55 0 [53, 39, 23] (by decide))
  have Z2880 := (m.lowC 55 0 [54, 53, 51, 63, 39] (by decide))
  have Z2881 := (m.lowC 55 0 [54, 53, 51, 63, 23] (by decide))
  have Z2882 := (m.lowC 55 0 [54, 53, 51, 39, 23] (by decide))
  have Z2883 := (m.lowC 55 0 [54, 53, 63, 39, 23] (by decide))
  have Z2884 := (m.lowC 55 0 [54, 51, 63, 39, 23] (by decide))
  have Z2885 := (m.lowC 55 0 [53, 51, 63, 39, 23] (by decide))
  have Z2887 := (m.upC 55 1 [54, 53, 63] (by decide))
  have Z2888 := (m.upC 55 1 [54, 53, 39] (by decide))
  have Z2889 := (m.upC 55 1 [54, 53, 23] (by decide))
  have Z2891 := (m.upC 55 1 [54, 51, 39] (by decide))
  have Z2893 := (m.upC 55 1 [54, 63, 39] (by decide))
  have Z2894 := (m.upC 55 1 [54, 63, 23] (by decide))
  have Z2895 := (m.upC 55 1 [54, 39, 23] (by decide))
  have Z2899 := (m.upC 55 1 [53, 63, 39] (by decide))
  have Z2901 := (m.upC 55 1 [53, 39, 23] (by decide))
  have Z2902 := (m.upC 55 1 [51, 63, 39] (by decide))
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
  have Z2939 := (m.upC 56 1 [60, 48] (by decide))
  have Z2940 := (m.upC 56 1 [60, 40] (by decide))
  have Z2941 := (m.upC 56 1 [60, 24] (by decide))
  have Z3052 := (m.sepC 59 (by decide))
  have Z3072 := (m.upC 59 0 [51, 43, 27] (by decide))
  have Z3074 := (m.lowC 59 0 [58, 57, 63, 51, 27] (by decide))
  have Z3096 := (m.upC 59 1 [63, 51, 27] (by decide))
  have Z3099 := (m.lowC 59 1 [58, 57, 63, 51, 43] (by decide))
  have Z3100 := (m.lowC 59 1 [58, 57, 63, 51, 27] (by decide))
  have Z3101 := (m.lowC 59 1 [58, 57, 63, 43, 27] (by decide))
  have Z3102 := (m.lowC 59 1 [58, 57, 51, 43, 27] (by decide))
  have Z3103 := (m.lowC 59 1 [58, 63, 51, 43, 27] (by decide))
  have Z3104 := (m.lowC 59 1 [57, 63, 51, 43, 27] (by decide))
  have Z3105 := (m.sepC 60 (by decide))
  have Z3136 := (m.upC 60 1 [61, 56, 52] (by decide))
  have Z3142 := (m.upC 60 1 [62, 56, 52] (by decide))
  have Z3148 := (m.upC 60 1 [56, 52, 44] (by decide))
  have Z3149 := (m.upC 60 1 [56, 52, 28] (by decide))
  have Z3178 := (m.upC 61 0 [53, 45, 29] (by decide))
  have Z3179 := (m.lowC 61 0 [60, 63, 57, 53, 45] (by decide))
  have Z3180 := (m.lowC 61 0 [60, 63, 57, 53, 29] (by decide))
  have Z3181 := (m.lowC 61 0 [60, 63, 57, 45, 29] (by decide))
  have Z3182 := (m.lowC 61 0 [60, 63, 53, 45, 29] (by decide))
  have Z3183 := (m.lowC 61 0 [60, 57, 53, 45, 29] (by decide))
  have Z3184 := (m.lowC 61 0 [63, 57, 53, 45, 29] (by decide))
  have Z3231 := (m.upC 62 0 [54, 46, 30] (by decide))
  have Z3232 := (m.lowC 62 0 [63, 60, 58, 54, 46] (by decide))
  have Z3233 := (m.lowC 62 0 [63, 60, 58, 54, 30] (by decide))
  have Z3234 := (m.lowC 62 0 [63, 60, 58, 46, 30] (by decide))
  have Z3235 := (m.lowC 62 0 [63, 60, 54, 46, 30] (by decide))
  have Z3236 := (m.lowC 62 0 [63, 58, 54, 46, 30] (by decide))
  have Z3237 := (m.lowC 62 0 [60, 58, 54, 46, 30] (by decide))
  have Z3307 := (m.upC 63 1 [59, 55, 47] (by decide))
  have Z3308 := (m.upC 63 1 [59, 55, 31] (by decide))
  have Z3309 := (m.upC 63 1 [59, 47, 31] (by decide))
  have Z3310 := (m.upC 63 1 [55, 47, 31] (by decide))
  have Z3311 := (m.lowC 63 1 [62, 61, 59, 55, 47] (by decide))
  have Z3312 := (m.lowC 63 1 [62, 61, 59, 55, 31] (by decide))
  have Z3313 := (m.lowC 63 1 [62, 61, 59, 47, 31] (by decide))
  have Z3314 := (m.lowC 63 1 [62, 61, 55, 47, 31] (by decide))
  have Z3317 := (m.bitC 0 0 (by decide))
  have Z3318 := (m.conC 0 (by decide))
  have Z3319 := (m.bitC 0 1 (by decide))
  have Z3320 := (m.conC 1 (by decide))
  have Z3321 := (m.bitC 0 2 (by decide))
  have Z3322 := (m.conC 2 (by decide))
  have Z3323 := (m.bitC 0 3 (by decide))
  have Z3325 := (m.bitC 0 4 (by decide))
  have Z3327 := (m.bitC 0 5 (by decide))
  have Z3328 := (m.conC 5 (by decide))
  have Z3331 := (m.conC 7 (by decide))
  have Z3333 := (m.conC 8 (by decide))
  have Z3335 := (m.conC 9 (by decide))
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
  have Z3403 := (m.bitC 8 1 (by decide))
  have Z3408 := (m.bitC 8 4 (by decide))
  have Z3412 := (m.bitC 9 0 (by decide))
  have Z3413 := (m.bitC 9 1 (by decide))
  have Z3415 := (m.bitC 9 2 (by decide))
  have Z3417 := (m.bitC 9 3 (by decide))
  have Z3418 := (m.bitC 9 4 (by decide))
  have Z3422 := (m.bitC 10 0 (by decide))
  have Z3425 := (m.bitC 10 2 (by decide))
  have Z3434 := (m.bitC 11 2 (by decide))
  have Z3437 := (m.bitC 11 4 (by decide))
  have Z3441 := (m.bitC 12 0 (by decide))
  have Z3443 := (m.bitC 12 1 (by decide))
  have Z3445 := (m.bitC 12 2 (by decide))
  have Z3446 := (m.bitC 12 3 (by decide))
  have Z3458 := (m.bitC 13 5 (by decide))
  have Z3465 := (m.bitC 14 4 (by decide))
  have Z3470 := (m.bitC 15 1 (by decide))
  have Z3472 := (m.bitC 15 3 (by decide))
  have Z3477 := (m.bitC 16 0 (by decide))
  have Z3488 := (m.bitC 17 0 (by decide))
  have Z3489 := (m.bitC 17 1 (by decide))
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
  have Z3524 := (m.bitC 20 4 (by decide))
  have Z3545 := (m.bitC 23 0 (by decide))
  have Z3546 := (m.bitC 23 1 (by decide))
  have Z3547 := (m.bitC 23 2 (by decide))
  have Z3550 := (m.bitC 23 4 (by decide))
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
  have Z3582 := (m.bitC 27 1 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3591 := (m.bitC 28 1 (by decide))
  have Z3593 := (m.bitC 28 2 (by decide))
  have Z3596 := (m.bitC 28 5 (by decide))
  have Z3598 := (m.bitC 29 0 (by decide))
  have Z3599 := (m.bitC 29 1 (by decide))
  have Z3602 := (m.bitC 29 3 (by decide))
  have Z3603 := (m.bitC 29 4 (by decide))
  have Z3608 := (m.bitC 30 1 (by decide))
  have Z3609 := (m.bitC 30 2 (by decide))
  have Z3610 := (m.bitC 30 3 (by decide))
  have Z3611 := (m.bitC 30 4 (by decide))
  have Z3612 := (m.bitC 30 5 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3614 := (m.bitC 31 0 (by decide))
  have Z3615 := (m.bitC 31 1 (by decide))
  have Z3616 := (m.bitC 31 2 (by decide))
  have Z3617 := (m.bitC 31 3 (by decide))
  have Z3619 := (m.bitC 31 5 (by decide))
  have Z3620 := (m.conC 11 (by decide))
  have Z3625 := (m.bitC 32 2 (by decide))
  have Z3629 := (m.bitC 32 4 (by decide))
  have Z3633 := (m.bitC 33 1 (by decide))
  have Z3635 := (m.bitC 33 2 (by decide))
  have Z3642 := (m.bitC 34 0 (by decide))
  have Z3644 := (m.bitC 34 1 (by decide))
  have Z3645 := (m.bitC 34 2 (by decide))
  have Z3651 := (m.bitC 34 5 (by decide))
  have Z3652 := (m.bitC 35 0 (by decide))
  have Z3654 := (m.bitC 35 2 (by decide))
  have Z3656 := (m.bitC 35 3 (by decide))
  have Z3661 := (m.bitC 36 0 (by decide))
  have Z3663 := (m.bitC 36 1 (by decide))
  have Z3665 := (m.bitC 36 2 (by decide))
  have Z3670 := (m.bitC 36 5 (by decide))
  have Z3675 := (m.bitC 37 3 (by decide))
  have Z3677 := (m.bitC 37 4 (by decide))
  have Z3680 := (m.bitC 38 0 (by decide))
  have Z3684 := (m.bitC 38 3 (by decide))
  have Z3689 := (m.bitC 39 0 (by decide))
  have Z3690 := (m.bitC 39 1 (by decide))
  have Z3696 := (m.bitC 39 5 (by decide))
  have Z3703 := (m.bitC 40 3 (by decide))
  have Z3707 := (m.bitC 41 0 (by decide))
  have Z3708 := (m.bitC 41 1 (by decide))
  have Z3710 := (m.bitC 41 2 (by decide))
  have Z3725 := (m.bitC 43 0 (by decide))
  have Z3727 := (m.bitC 43 2 (by decide))
  have Z3729 := (m.bitC 43 3 (by decide))
  have Z3730 := (m.bitC 43 4 (by decide))
  have Z3733 := (m.bitC 44 0 (by decide))
  have Z3735 := (m.bitC 44 1 (by decide))
  have Z3737 := (m.bitC 44 2 (by decide))
  have Z3739 := (m.bitC 44 4 (by decide))
  have Z3742 := (m.bitC 45 0 (by decide))
  have Z3743 := (m.bitC 45 1 (by decide))
  have Z3746 := (m.bitC 45 3 (by decide))
  have Z3749 := (m.bitC 45 5 (by decide))
  have Z3752 := (m.bitC 46 1 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3757 := (m.bitC 46 5 (by decide))
  have Z3759 := (m.bitC 47 1 (by decide))
  have Z3760 := (m.bitC 47 2 (by decide))
  have Z3762 := (m.bitC 47 4 (by decide))
  have Z3763 := (m.conC 10 (by decide))
  have Z3765 := (m.bitC 48 0 (by decide))
  have Z3769 := (m.bitC 48 2 (by decide))
  have Z3771 := (m.bitC 48 3 (by decide))
  have Z3775 := (m.bitC 49 0 (by decide))
  have Z3776 := (m.bitC 49 1 (by decide))
  have Z3778 := (m.bitC 49 2 (by decide))
  have Z3780 := (m.bitC 49 3 (by decide))
  have Z3783 := (m.bitC 49 5 (by decide))
  have Z3784 := (m.bitC 50 0 (by decide))
  have Z3786 := (m.bitC 50 1 (by decide))
  have Z3787 := (m.bitC 50 2 (by decide))
  have Z3789 := (m.bitC 50 3 (by decide))
  have Z3792 := (m.bitC 50 5 (by decide))
  have Z3816 := (m.bitC 53 4 (by decide))
  have Z3817 := (m.bitC 53 5 (by decide))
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
  have Z3839 := (m.bitC 56 3 (by decide))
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
  have Z3895 := (m.pairC 1 0 2 0 (by decide))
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
  have Z3911 := (m.pairC 1 0 28 0 (by decide))
  have Z3912 := (m.pairC 1 1 28 0 (by decide))
  have Z3913 := (m.pairC 1 0 31 0 (by decide))
  have Z3914 := (m.pairC 1 1 31 0 (by decide))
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
  have Z3931 := (m.pairC 1 0 55 0 (by decide))
  have Z3932 := (m.pairC 1 1 55 0 (by decide))
  have Z3933 := (m.pairC 1 0 59 0 (by decide))
  have Z3934 := (m.pairC 1 1 59 0 (by decide))
  have Z3935 := (m.pairC 1 0 61 0 (by decide))
  have Z3936 := (m.pairC 1 1 61 0 (by decide))
  have Z3937 := (m.pairC 1 0 62 0 (by decide))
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
  have Z3951 := (m.pairC 2 0 28 0 (by decide))
  have Z3952 := (m.pairC 2 1 28 0 (by decide))
  have Z3953 := (m.pairC 2 0 31 0 (by decide))
  have Z3954 := (m.pairC 2 1 31 0 (by decide))
  have Z3955 := (m.pairC 2 0 35 0 (by decide))
  have Z3956 := (m.pairC 2 1 35 0 (by decide))
  have Z3957 := (m.pairC 2 0 41 0 (by decide))
  have Z3958 := (m.pairC 2 1 41 0 (by decide))
  have Z3961 := (m.pairC 2 0 44 0 (by decide))
  have Z3962 := (m.pairC 2 1 44 0 (by decide))
  have Z3963 := (m.pairC 2 0 47 0 (by decide))
  have Z3965 := (m.pairC 2 0 49 0 (by decide))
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
  have Z3989 := (m.pairC 7 0 31 0 (by decide))
  have Z3990 := (m.pairC 7 1 31 0 (by decide))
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
  have Z4019 := (m.pairC 11 0 31 0 (by decide))
  have Z4020 := (m.pairC 11 0 35 0 (by decide))
  have Z4021 := (m.pairC 11 0 41 0 (by decide))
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
  have Z4035 := (m.pairC 19 0 31 0 (by decide))
  have Z4036 := (m.pairC 19 0 35 0 (by decide))
  have Z4037 := (m.pairC 19 0 41 0 (by decide))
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
  have Z4050 := (m.pairC 25 0 31 0 (by decide))
  have Z4051 := (m.pairC 25 0 35 0 (by decide))
  have Z4052 := (m.pairC 25 0 41 0 (by decide))
  have Z4054 := (m.pairC 25 0 44 0 (by decide))
  have Z4055 := (m.pairC 25 0 47 0 (by decide))
  have Z4056 := (m.pairC 25 0 49 0 (by decide))
  have Z4057 := (m.pairC 25 0 50 0 (by decide))
  have Z4059 := (m.pairC 25 0 55 0 (by decide))
  have Z4060 := (m.pairC 25 0 59 0 (by decide))
  have Z4061 := (m.pairC 25 0 61 0 (by decide))
  have Z4062 := (m.pairC 25 0 62 0 (by decide))
  have Z4063 := (m.pairC 26 0 28 0 (by decide))
  have Z4064 := (m.pairC 26 0 31 0 (by decide))
  have Z4065 := (m.pairC 26 0 35 0 (by decide))
  have Z4066 := (m.pairC 26 0 41 0 (by decide))
  have Z4068 := (m.pairC 26 0 44 0 (by decide))
  have Z4069 := (m.pairC 26 0 47 0 (by decide))
  have Z4070 := (m.pairC 26 0 49 0 (by decide))
  have Z4071 := (m.pairC 26 0 50 0 (by decide))
  have Z4073 := (m.pairC 26 0 55 0 (by decide))
  have Z4074 := (m.pairC 26 0 59 0 (by decide))
  have Z4075 := (m.pairC 26 0 61 0 (by decide))
  have Z4076 := (m.pairC 26 0 62 0 (by decide))
  have Z4077 := (m.pairC 28 0 31 0 (by decide))
  have Z4078 := (m.pairC 28 0 35 0 (by decide))
  have Z4079 := (m.pairC 28 0 41 0 (by decide))
  have Z4081 := (m.pairC 28 0 44 0 (by decide))
  have Z4082 := (m.pairC 28 0 47 0 (by decide))
  have Z4083 := (m.pairC 28 0 49 0 (by decide))
  have Z4084 := (m.pairC 28 0 50 0 (by decide))
  have Z4086 := (m.pairC 28 0 55 0 (by decide))
  have Z4087 := (m.pairC 28 0 59 0 (by decide))
  have Z4088 := (m.pairC 28 0 61 0 (by decide))
  have Z4089 := (m.pairC 28 0 62 0 (by decide))
  have Z4090 := (m.pairC 31 0 35 0 (by decide))
  have Z4091 := (m.pairC 31 0 41 0 (by decide))
  have Z4093 := (m.pairC 31 0 44 0 (by decide))
  have Z4094 := (m.pairC 31 0 47 0 (by decide))
  have Z4095 := (m.pairC 31 0 49 0 (by decide))
  have Z4096 := (m.pairC 31 0 50 0 (by decide))
  have Z4098 := (m.pairC 31 0 55 0 (by decide))
  have Z4099 := (m.pairC 31 0 59 0 (by decide))
  have Z4100 := (m.pairC 31 0 61 0 (by decide))
  have Z4101 := (m.pairC 31 0 62 0 (by decide))
  have Z4102 := (m.pairC 35 0 41 0 (by decide))
  have Z4104 := (m.pairC 35 0 44 0 (by decide))
  have Z4105 := (m.pairC 35 0 47 0 (by decide))
  have Z4106 := (m.pairC 35 0 49 0 (by decide))
  have Z4107 := (m.pairC 35 0 50 0 (by decide))
  have Z4109 := (m.pairC 35 0 55 0 (by decide))
  have Z4110 := (m.pairC 35 0 59 0 (by decide))
  have Z4111 := (m.pairC 35 0 61 0 (by decide))
  have Z4112 := (m.pairC 35 0 62 0 (by decide))
  have Z4114 := (m.pairC 41 0 44 0 (by decide))
  have Z4115 := (m.pairC 41 0 47 0 (by decide))
  have Z4116 := (m.pairC 41 0 49 0 (by decide))
  have Z4117 := (m.pairC 41 0 50 0 (by decide))
  have Z4119 := (m.pairC 41 0 55 0 (by decide))
  have Z4120 := (m.pairC 41 0 59 0 (by decide))
  have Z4121 := (m.pairC 41 0 61 0 (by decide))
  have Z4122 := (m.pairC 41 0 62 0 (by decide))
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
  intro h44 h58 h59 h64 h76 h107 h117 h122 h123 h125
  have u44 := posOk (f:=f) (i:=44) ((cell (p:=z) (x:=43) (s:=0) (by decide) (by decide)).mpr h44)
  have u58 := negOk (f:=f) (i:=58) (fun eq => h58 ((cell (p:=z) (x:=57) (s:=0) (by decide) (by decide)).mp eq))
  have u59 := negOk (f:=f) (i:=59) (fun eq => h59 ((cell (p:=z) (x:=58) (s:=0) (by decide) (by decide)).mp eq))
  have u64 := negOk (f:=f) (i:=64) (fun eq => h64 ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mp eq))
  have u76 := negOk (f:=f) (i:=76) (fun eq => h76 ((cell (p:=z) (x:=11) (s:=1) (by decide) (by decide)).mp eq))
  have u107 := posOk (f:=f) (i:=107) ((cell (p:=z) (x:=42) (s:=1) (by decide) (by decide)).mpr h107)
  have u117 := posOk (f:=f) (i:=117) ((cell (p:=z) (x:=52) (s:=1) (by decide) (by decide)).mpr h117)
  have u122 := negOk (f:=f) (i:=122) (fun eq => h122 ((cell (p:=z) (x:=57) (s:=1) (by decide) (by decide)).mp eq))
  have u123 := negOk (f:=f) (i:=123) (fun eq => h123 ((cell (p:=z) (x:=58) (s:=1) (by decide) (by decide)).mp eq))
  have u125 := posOk (f:=f) (i:=125) ((cell (p:=z) (x:=60) (s:=1) (by decide) (by decide)).mpr h125)
  have u1 := Z1
  have u65 := Z2
  have u6 := Z247
  have u70 := Z248
  have u7 := Z281
  have u71 := Z282
  have u43 := (R u107 Z2170 107)
  have u108 := (R u44 Z2223 44)
  have u53 := (R u117 Z2700 117)
  have u57 := Z2912
  have u121 := Z2913
  have u113 := (R u125 (R u121 Z2939 121) 125)
  have u105 := (R u125 (R u121 Z2940 121) 125)
  have u89 := (R u125 (R u121 Z2941 121) 125)
  have u61 := (R u125 Z3105 125)
  have u126 := (R u125 (R u121 (R u117 Z3136 117) 121) 125)
  have u127 := (R u125 (R u121 (R u117 Z3142 117) 121) 125)
  have u109 := (R u125 (R u121 (R u117 Z3148 117) 121) 125)
  have u93 := (R u125 (R u121 (R u117 Z3149 117) 121) 125)
  have u5 := Z3893
  have u69 := Z3894
  have good : Claims4 f s2470466 := ⟨⟨⟨⟨⟨⟨(R u1 Z5 1),Z3572,(R u1 Z5 1),(R u1 Z5 1)⟩,⟨Z945,(R Z4049 u93 93),Z945,Z945⟩,Z1634,(R Z2562 u58 58)⟩,⟨⟨(R u71 Z301 71),Z3752,(R u71 Z301 71),(R u71 Z301 71)⟩,⟨(R u7 Z1129 7),(R Z4134 u109 109),(R u7 Z1129 7),(R u7 Z1129 7)⟩,Z1826,Z2686⟩,⟨⟨(R u44 Z540 44),Z3901,(R u44 Z540 44),(R u44 Z540 44)⟩,Z1322,Z2028,(R Z2884 u64 64)⟩,⟨⟨Z781,(R Z3977 u127 127),Z781,Z781⟩,Z1481,(R Z2302 u61 61),Z3331⟩⟩,⟨⟨⟨(R (R u65 Z34 65) u69 69),Z3610,(R (R u65 Z34 65) u69 69),(R (R u65 Z34 65) u69 69)⟩,⟨Z978,(R Z4068 u109 109),Z978,Z978⟩,(R u65 Z1673 65),Z2601⟩,⟨⟨(R u71 (R u70 Z345 70) 71),Z3786,(R u71 (R u70 Z345 70) 71),(R u71 (R u70 Z345 70) 71)⟩,⟨Z1172,Z4154,Z1172,Z1172⟩,(R u6 Z1909 6),(R u117 (R Z2749 u113 113) 117)⟩,⟨⟨(R u6 Z638 6),Z3917,(R u6 Z638 6),(R u6 Z638 6)⟩,(R (R Z1374 u89 89) u123 123),(R u57 Z2074 57),Z2910⟩,⟨⟨Z845,Z3993,Z845,Z845⟩,Z1502,Z2348,Z3388⟩⟩,⟨⟨⟨(R u71 (R u65 Z126 65) 71),Z3645,(R u71 (R u65 Z126 65) 71),(R u71 (R u65 Z126 65) 71)⟩,⟨(R u117 Z1043 117),(R Z4087 u93 93),(R u117 Z1043 117),(R u117 Z1043 117)⟩,Z1724,Z2648⟩,⟨⟨Z425,Z3835,Z425,Z425⟩,Z1207,(R u70 Z1947 70),Z2791⟩,⟨⟨Z686,(R Z3937 u127 127),Z686,Z686⟩,Z1390,(R (R (R Z2167 u105 105) u108 108) u122 122),Z3178⟩,⟨⟨Z880,(R Z4013 u127 127),Z880,Z880⟩,Z1544,(R (R Z2432 u109 109) u127 127),Z3446⟩⟩,⟨⟨⟨(R u70 Z272 70),Z3703,(R u70 Z272 70),(R u70 Z272 70)⟩,⟨(R u70 Z1095 70),Z4106,(R u70 Z1095 70),(R u70 Z1095 70)⟩,Z1775,Z2664⟩,⟨⟨(R Z469 u76 76),Z3875,(R Z469 u76 76),(R Z469 u76 76)⟩,Z1274,Z1979,Z2838⟩,⟨⟨(R u71 Z727 71),Z3955,(R u71 Z727 71),(R u71 Z727 71)⟩,Z1416,(R u44 Z2241 44),Z3309⟩,⟨⟨Z911,(R (R Z4031 u76 76) u127 127),Z911,Z911⟩,(R (R Z1586 u93 93) u127 127),(R Z2482 u108 108),Z3510⟩⟩⟩,⟨⟨⟨⟨(R u1 Z16 1),Z3579,(R u1 Z16 1),(R u1 Z16 1)⟩,⟨Z952,(R Z4054 u109 109),Z952,Z952⟩,Z1638,(R Z2567 u58 58)⟩,⟨⟨(R u71 Z311 71),Z3760,(R u71 Z311 71),(R u71 Z311 71)⟩,⟨(R u71 Z1144 71),(R (R Z4139 u109 109) u127 127),(R u71 Z1144 71),(R u71 Z1144 71)⟩,(R Z1849 u108 108),Z2690⟩,⟨⟨Z580,Z3905,Z580,Z580⟩,Z1343,Z2043,Z2889⟩,⟨⟨(R u1 Z795 1),Z3981,(R u1 Z795 1),(R u1 Z795 1)⟩,Z1486,Z2333,Z3341⟩⟩,⟨⟨⟨(R u6 (R u1 Z41 1) 6),Z3614,(R u6 (R u1 Z41 1) 6),(R u6 (R u1 Z41 1) 6)⟩,⟨Z998,Z4073,Z998,Z998⟩,Z1694,(R Z2618 u59 59)⟩,⟨⟨(R u1 Z376 1),Z3816,(R u1 Z376 1),(R u1 Z376 1)⟩,⟨Z1181,Z4162,Z1181,Z1181⟩,(R u6 Z1918 6),Z2766⟩,⟨⟨(R u6 Z647 6),Z3923,(R u6 Z647 6),(R u6 Z647 6)⟩,Z1378,Z2117,(R u57 Z2928 57)⟩,⟨⟨Z856,Z3999,Z856,Z856⟩,(R (R Z1529 u93 93) u126 126),(R (R Z2379 u109 109) u126 126),Z3412⟩⟩,⟨⟨⟨(R Z188 u76 76),Z3656,(R Z188 u76 76),(R Z188 u76 76)⟩,⟨(R u6 Z1065 6),Z4091,(R u6 Z1065 6),(R u6 Z1065 6)⟩,Z1733,Z2652⟩,⟨⟨Z433,Z3854,Z433,Z433⟩,Z1214,Z1952,Z2811⟩,⟨⟨(R u7 Z695 7),Z3942,(R u7 Z695 7),(R u7 Z695 7)⟩,Z1394,(R (R (R u107 (R Z2217 u105 105) 107) u108 108) u123 123),(R (R Z3182 u61 61) u64 64)⟩,⟨⟨Z889,(R Z4017 u76 76),Z889,Z889⟩,Z1549,(R u44 Z2440 44),Z3472⟩⟩,⟨⟨⟨(R u70 Z279 70),Z3725,(R u70 Z279 70),(R u70 Z279 70)⟩,⟨(R u70 Z1102 70),(R Z4111 u126 126),(R u70 Z1102 70),(R u70 Z1102 70)⟩,(R u107 Z1783 107),Z2674⟩,⟨⟨(R Z496 u43 43),Z3879,(R Z496 u43 43),(R Z496 u43 43)⟩,(R Z1293 u58 58),(R u71 Z1994 71),(R Z2857 u127 127)⟩,⟨⟨Z739,(R Z3961 u109 109),Z739,Z739⟩,(R Z1425 u76 76),(R u44 (R Z2245 u43 43) 44),(R (R Z3313 u126 126) u127 127)⟩,⟨⟨Z921,Z4035,Z921,Z921⟩,(R Z1612 u64 64),(R Z2486 u108 108),Z3519⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),Z3593,(R u65 Z22 65),(R u65 Z22 65)⟩,⟨Z964,Z4059,Z964,Z964⟩,(R u1 Z1647 1),Z2586⟩,⟨⟨Z315,Z3769,Z315,Z315⟩,⟨(R u71 Z1152 71),Z4144,(R u71 Z1152 71),(R u71 Z1152 71)⟩,Z1863,Z2694⟩,⟨⟨Z596,Z3909,Z596,Z596⟩,(R Z1347 u59 59),Z2051,Z2895⟩,⟨⟨(R u1 Z806 1),Z3985,(R u1 Z806 1),(R u1 Z806 1)⟩,Z1491,Z2337,Z3375⟩⟩,⟨⟨⟨(R u70 (R u65 Z67 65) 70),Z3619,(R u70 (R u65 Z67 65) 70),(R u70 (R u65 Z67 65) 70)⟩,⟨Z1002,(R Z4077 u93 93),Z1002,Z1002⟩,Z1705,Z2630⟩,⟨⟨(R u1 Z383 1),Z3825,(R u1 Z383 1),(R u1 Z383 1)⟩,⟨Z1189,(R Z4166 u127 127),Z1189,Z1189⟩,(R u6 Z1924 6),Z2771⟩,⟨⟨(R u6 Z653 6),Z3927,(R u6 Z653 6),(R u6 Z653 6)⟩,Z1382,Z2126,(R (R (R Z3074 u58 58) u59 59) u64 64)⟩,⟨⟨Z866,Z4003,Z866,Z866⟩,Z1534,Z2386,Z3418⟩⟩,⟨⟨⟨(R u6 Z257 6),Z3670,(R u6 Z257 6),(R u6 Z257 6)⟩,⟨(R u6 Z1073 6),Z4096,(R u6 Z1073 6),(R u6 Z1073 6)⟩,Z1744,Z2656⟩,⟨⟨Z442,Z3861,Z442,Z442⟩,(R u57 Z1225 57),(R u7 Z1967 7),Z2815⟩,⟨⟨(R u7 Z703 7),Z3946,(R u7 Z703 7),(R u7 Z703 7)⟩,Z1402,(R (R u107 (R Z2222 u105 105) 107) u123 123),(R (R (R Z3232 u59 59) u61 61) u64 64)⟩,⟨⟨Z896,(R Z4021 u76 76),Z896,Z896⟩,Z1555,Z2463,Z3491⟩⟩,⟨⟨⟨(R u7 Z287 7),Z3733,(R u7 Z287 7),(R u7 Z287 7)⟩,⟨(R u7 Z1113 7),Z4116,(R u7 Z1113 7),(R u7 Z1113 7)⟩,Z1799,Z2678⟩,⟨⟨(R u107 Z516 107),Z3883,(R u107 Z516 107),(R u107 Z516 107)⟩,Z1307,(R u71 Z2002 71),Z2863⟩,⟨⟨Z751,Z3967,Z751,Z751⟩,Z1431,Z2277,Z3319⟩,⟨⟨Z928,Z4040,Z928,Z928⟩,Z1617,(R u57 Z2497 57),Z3546⟩⟩⟩,⟨⟨⟨⟨(R u65 Z27 65),Z3602,(R u65 Z27 65),(R u65 Z27 65)⟩,⟨Z974,(R Z4063 u93 93),Z974,Z974⟩,(R u1 Z1656 1),(R (R Z2592 u113 113) u122 122)⟩,⟨⟨(R u7 (R u6 Z319 6) 7),Z3778,(R u7 (R u6 Z319 6) 7),(R u7 (R u6 Z319 6) 7)⟩,⟨Z1158,Z4149,Z1158,Z1158⟩,(R u117 Z1884 117),Z2699⟩,⟨⟨Z607,Z3913,Z607,Z607⟩,(R (R Z1370 u89 89) u123 123),Z2061,Z2906⟩,⟨⟨(R u65 Z821 65),Z3989,(R u65 Z821 65),(R u65 Z821 65)⟩,Z1496,Z2342,Z3382⟩⟩,⟨⟨⟨(R u7 (R u1 Z100 1) 7),Z3633,(R u7 (R u1 Z100 1) 7),(R u7 (R u1 Z100 1) 7)⟩,⟨(R (R Z1027 u5 5) u53 53),(R Z4082 u93 93),(R (R Z1027 u5 5) u53 53),(R (R Z1027 u5 5) u53 53)⟩,Z1716,(R Z2643 u113 113)⟩,⟨⟨(R u65 Z396 65),Z3829,(R u65 Z396 65),(R u65 Z396 65)⟩,Z1198,(R u70 Z1938 70),(R u117 Z2782 117)⟩,⟨⟨(R u70 Z674 70),Z3933,(R u70 Z674 70),(R u70 Z674 70)⟩,Z1386,(R Z2142 u58 58),(R (R (R Z3101 u108 108) u122 122) u123 123)⟩,⟨⟨Z873,Z4009,Z873,Z873⟩,Z1539,Z2398,Z3437⟩⟩,⟨⟨⟨(R u6 Z262 6),Z3684,(R u6 Z262 6),(R u6 Z262 6)⟩,⟨(R u70 Z1086 70),(R Z4101 u127 127),(R u70 Z1086 70),(R u70 Z1086 70)⟩,Z1752,Z2660⟩,⟨⟨Z454,Z3866,Z454,Z454⟩,(R u57 Z1232 57),(R u7 Z1974 7),(R Z2832 u53 53)⟩,⟨⟨(R u71 Z717 71),(R Z3951 u93 93),(R u71 Z717 71),(R u71 Z717 71)⟩,Z1408,(R u44 Z2237 44),(R (R Z3236 u59 59) u64 64)⟩,⟨⟨Z902,(R Z4026 u76 76),Z902,Z902⟩,Z1566,Z2470,Z3501⟩⟩,⟨⟨⟨(R u7 Z295 7),Z3742,(R u7 Z295 7),(R u7 Z295 7)⟩,⟨(R u7 Z1122 7),(R Z4121 u126 126),(R u7 Z1122 7),(R u7 Z1122 7)⟩,Z1806,Z2682⟩,⟨⟨Z529,Z3895,Z529,Z529⟩,(R (R Z1318 u89 89) u122 122),Z2017,(R Z2880 u64 64)⟩,⟨⟨Z761,Z3973,Z761,Z761⟩,(R Z1451 u61 61),(R Z2297 u61 61),Z3323⟩,⟨⟨Z935,Z4045,Z935,Z935⟩,Z1626,Z2541,Z3564⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z6 1),Z3574,(R u1 Z6 1),(R u1 Z6 1)⟩,⟨Z947,Z4050,Z947,Z947⟩,Z1635,(R Z2563 u58 58)⟩,⟨⟨(R u71 Z302 71),Z3756,(R u71 Z302 71),(R u71 Z302 71)⟩,⟨(R u7 Z1130 7),(R Z4136 u109 109),(R u7 Z1130 7),(R u7 Z1130 7)⟩,Z1828,Z2687⟩,⟨⟨(R u44 Z542 44),Z3902,(R u44 Z542 44),(R u44 Z542 44)⟩,Z1333,Z2033,(R Z2885 u64 64)⟩,⟨⟨(R Z786 u76 76),(R Z3978 u127 127),(R Z786 u76 76),(R Z786 u76 76)⟩,Z1482,Z2329,Z3333⟩⟩,⟨⟨⟨Z35,Z3611,Z35,Z35⟩,⟨Z979,Z4069,Z979,Z979⟩,(R u65 Z1679 65),Z2607⟩,⟨⟨Z368,Z3787,Z368,Z368⟩,⟨Z1174,Z4155,Z1174,Z1174⟩,(R u6 Z1912 6),Z2753⟩,⟨⟨(R u6 Z641 6),Z3918,(R u6 Z641 6),(R u6 Z641 6)⟩,Z1375,(R u57 Z2081 57),Z2911⟩,⟨⟨Z847,Z3994,Z847,Z847⟩,Z1505,Z2351,Z3390⟩⟩,⟨⟨⟨(R u71 (R u65 Z127 65) 71),Z3651,(R u71 (R u65 Z127 65) 71),(R u71 (R u65 Z127 65) 71)⟩,⟨(R (R Z1051 u69 69) u93 93),(R (R Z4088 u93 93) u126 126),(R (R Z1051 u69 69) u93 93),(R (R Z1051 u69 69) u93 93)⟩,Z1727,Z2649⟩,⟨⟨Z427,Z3837,Z427,Z427⟩,Z1210,(R u70 Z1949 70),Z2792⟩,⟨⟨(R u7 Z688 7),(R Z3938 u127 127),(R u7 Z688 7),(R u7 Z688 7)⟩,Z1391,(R (R Z2168 u105 105) u122 122),(R (R (R Z3179 u58 58) u61 61) u64 64)⟩,⟨⟨Z882,(R Z4014 u127 127),Z882,Z882⟩,Z1545,Z2435,Z3458⟩⟩,⟨⟨⟨(R u70 Z273 70),Z3707,(R u70 Z273 70),(R u70 Z273 70)⟩,⟨(R u70 Z1097 70),Z4107,(R u70 Z1097 70),(R u70 Z1097 70)⟩,(R u107 Z1777 107),Z2665⟩,⟨⟨Z474,Z3876,Z474,Z474⟩,Z1280,(R u71 Z1988 71),Z2839⟩,⟨⟨(R u71 Z729 71),Z3956,(R u71 Z729 71),(R u71 Z729 71)⟩,Z1419,(R u44 Z2242 44),Z3310⟩,⟨⟨Z913,Z4032,Z913,Z913⟩,Z1587,(R Z2483 u108 108),Z3512⟩⟩⟩,⟨⟨⟨⟨(R u1 Z17 1),Z3582,(R u1 Z17 1),(R u1 Z17 1)⟩,⟨Z953,Z4055,Z953,Z953⟩,Z1639,Z2579⟩,⟨⟨(R u71 Z312 71),Z3762,(R u71 Z312 71),(R u71 Z312 71)⟩,⟨(R u71 Z1146 71),Z4140,(R u71 Z1146 71),(R u71 Z1146 71)⟩,(R Z1850 u108 108),Z2691⟩,⟨⟨Z583,Z3906,Z583,Z583⟩,(R Z1344 u59 59),Z2045,Z2891⟩,⟨⟨(R u1 Z798 1),Z3982,(R u1 Z798 1),(R u1 Z798 1)⟩,Z1487,Z2334,Z3353⟩⟩,⟨⟨⟨(R u6 (R u1 Z42 1) 6),Z3615,(R u6 (R u1 Z42 1) 6),(R u6 (R u1 Z42 1) 6)⟩,⟨Z999,Z4074,Z999,Z999⟩,Z1696,(R Z2619 u59 59)⟩,⟨⟨(R u1 Z377 1),Z3817,(R u1 Z377 1),(R u1 Z377 1)⟩,⟨Z1184,(R Z4163 u126 126),Z1184,Z1184⟩,(R u6 Z1920 6),Z2767⟩,⟨⟨(R u6 Z648 6),Z3924,(R u6 Z648 6),(R u6 Z648 6)⟩,Z1379,(R u44 Z2119 44),(R (R (R (R u57 Z2929 57) u58 58) u59 59) u61 61)⟩,⟨⟨Z858,Z4000,Z858,Z858⟩,(R (R Z1530 u93 93) u126 126),(R (R Z2380 u109 109) u126 126),Z3413⟩⟩,⟨⟨⟨(R Z189 u76 76),Z3661,(R Z189 u76 76),(R Z189 u76 76)⟩,⟨(R u6 Z1067 6),(R Z4093 u109 109),(R u6 Z1067 6),(R u6 Z1067 6)⟩,Z1736,Z2653⟩,⟨⟨Z434,Z3858,Z434,Z434⟩,Z1215,Z1958,Z2812⟩,⟨⟨(R u7 Z697 7),(R Z3943 u76 76),(R u7 Z697 7),(R u7 Z697 7)⟩,Z1395,(R (R (R u107 (R Z2219 u105 105) 107) u108 108) u123 123),(R (R Z3183 u58 58) u61 61)⟩,⟨⟨Z892,(R (R Z4018 u76 76) u93 93),Z892,Z892⟩,Z1550,(R u44 Z2442 44),Z3477⟩⟩,⟨⟨⟨(R u70 (R Z280 u69 69) 70),Z3727,(R u70 (R Z280 u69 69) 70),(R u70 (R Z280 u69 69) 70)⟩,⟨(R u70 Z1103 70),(R Z4112 u127 127),(R u70 Z1103 70),(R u70 Z1103 70)⟩,(R u107 Z1786 107),Z2675⟩,⟨⟨(R Z500 u43 43),Z3880,(R Z500 u43 43),(R Z500 u43 43)⟩,(R Z1294 u58 58),(R u71 Z1997 71),Z2859⟩,⟨⟨Z745,(R Z3962 u109 109),Z745,Z745⟩,(R Z1426 u76 76),(R u44 (R Z2247 u43 43) 44),(R (R Z3314 u126 126) u127 127)⟩,⟨⟨Z924,Z4036,Z924,Z924⟩,(R Z1613 u64 64),(R Z2487 u108 108),Z3521⟩⟩⟩,⟨⟨⟨⟨(R u65 Z23 65),Z3596,(R u65 Z23 65),(R u65 Z23 65)⟩,⟨Z966,Z4060,Z966,Z966⟩,(R u1 Z1650 1),(R (R Z2588 u113 113) u122 122)⟩,⟨⟨(R u7 (R u6 Z316 6) 7),Z3771,(R u7 (R u6 Z316 6) 7),(R u7 (R u6 Z316 6) 7)⟩,⟨(R u71 Z1153 71),(R Z4145 u126 126),(R u71 Z1153 71),(R u71 Z1153 71)⟩,(R (R Z1875 u5 5) u53 53),Z2696⟩,⟨⟨Z599,Z3910,Z599,Z599⟩,(R Z1348 u59 59),Z2054,Z2899⟩,⟨⟨(R u1 Z808 1),Z3986,(R u1 Z808 1),(R u1 Z808 1)⟩,Z1492,Z2339,Z3376⟩⟩,⟨⟨⟨(R u70 (R u65 Z68 65) 70),Z3620,(R u70 (R u65 Z68 65) 70),(R u70 (R u65 Z68 65) 70)⟩,⟨Z1003,(R Z4078 u93 93),Z1003,Z1003⟩,Z1707,Z2639⟩,⟨⟨(R u1 Z385 1),Z3826,(R u1 Z385 1),(R u1 Z385 1)⟩,⟨Z1193,(R (R Z4167 u126 126) u127 127),Z1193,Z1193⟩,(R u6 Z1925 6),(R Z2776 u53 53)⟩,⟨⟨Z656,Z3928,Z656,Z656⟩,Z1383,(R u44 Z2128 44),Z3096⟩,⟨⟨Z868,Z4004,Z868,Z868⟩,Z1535,Z2390,Z3422⟩⟩,⟨⟨⟨(R u6 Z259 6),Z3675,(R u6 Z259 6),(R u6 Z259 6)⟩,⟨(R u6 Z1074 6),Z4098,(R u6 Z1074 6),(R u6 Z1074 6)⟩,Z1746,Z2657⟩,⟨⟨Z443,Z3862,Z443,Z443⟩,(R u57 Z1226 57),(R u7 Z1968 7),Z2823⟩,⟨⟨(R u7 Z704 7),Z3947,(R u7 Z704 7),(R u7 Z704 7)⟩,Z1403,(R u44 Z2234 44),(R (R (R Z3233 u59 59) u61 61) u64 64)⟩,⟨⟨Z897,(R (R Z4023 u76 76) u109 109),Z897,Z897⟩,Z1556,Z2464,Z3495⟩⟩,⟨⟨⟨(R u7 Z292 7),Z3735,(R u7 Z292 7),(R u7 Z292 7)⟩,⟨(R u7 Z1116 7),Z4117,(R u7 Z1116 7),(R u7 Z1116 7)⟩,Z1800,Z2679⟩,⟨⟨(R u107 Z519 107),Z3884,(R u107 Z519 107),(R u107 Z519 107)⟩,Z1309,(R u71 Z2003 71),Z2865⟩,⟨⟨Z752,Z3968,Z752,Z752⟩,Z1434,Z2280,Z3320⟩,⟨⟨Z929,Z4041,Z929,Z929⟩,Z1621,(R u57 Z2502 57),Z3547⟩⟩⟩,⟨⟨⟨⟨(R u65 Z31 65),Z3603,(R u65 Z31 65),(R u65 Z31 65)⟩,⟨Z975,Z4064,Z975,Z975⟩,(R u1 Z1659 1),(R Z2593 u122 122)⟩,⟨⟨(R u71 (R u70 Z342 70) 71),Z3780,(R u71 (R u70 Z342 70) 71),(R u71 (R u70 Z342 70) 71)⟩,⟨Z1163,Z4150,Z1163,Z1163⟩,(R u117 Z1890 117),(R u125 (R u117 Z2728 117) 125)⟩,⟨⟨(R (R (R Z630 u69 69) u93 93) u109 109),Z3914,(R (R (R Z630 u69 69) u93 93) u109 109),(R (R (R Z630 u69 69) u93 93) u109 109)⟩,(R (R Z1371 u89 89) u123 123),Z2063,Z2907⟩,⟨⟨(R u65 Z824 65),Z3990,(R u65 Z824 65),(R u65 Z824 65)⟩,Z1497,Z2343,Z3384⟩⟩,⟨⟨⟨(R u7 (R u1 Z101 1) 7),Z3635,(R u7 (R u1 Z101 1) 7),(R u7 (R u1 Z101 1) 7)⟩,⟨Z1031,(R Z4083 u93 93),Z1031,Z1031⟩,Z1720,(R (R Z2644 u113 113) u123 123)⟩,⟨⟨(R (R Z417 u89 89) u105 105),Z3830,(R (R Z417 u89 89) u105 105),(R (R Z417 u89 89) u105 105)⟩,Z1200,(R u70 Z1940 70),(R u117 Z2783 117)⟩,⟨⟨(R u70 Z676 70),Z3934,(R u70 Z676 70),(R u70 Z676 70)⟩,Z1387,Z2161,(R (R (R Z3102 u108 108) u122 122) u123 123)⟩,⟨⟨Z875,Z4010,Z875,Z875⟩,Z1540,(R Z2404 u43 43),Z3441⟩⟩,⟨⟨⟨(R u6 Z263 6),Z3689,(R u6 Z263 6),(R u6 Z263 6)⟩,⟨(R u70 Z1089 70),Z4102,(R u70 Z1089 70),(R u70 Z1089 70)⟩,Z1758,Z2661⟩,⟨⟨Z457,Z3868,Z457,Z457⟩,(R u57 Z1234 57),(R u7 Z1976 7),(R u117 Z2833 117)⟩,⟨⟨(R u71 Z720 71),(R Z3952 u93 93),(R u71 Z720 71),(R u71 Z720 71)⟩,Z1410,(R u44 Z2238 44),(R (R Z3237 u59 59) u61 61)⟩,⟨⟨Z903,(R Z4028 u76 76),Z903,Z903⟩,(R (R Z1582 u93 93) u127 127),Z2471,Z3505⟩⟩,⟨⟨⟨(R u7 Z296 7),Z3743,(R u7 Z296 7),(R u7 Z296 7)⟩,⟨(R u7 Z1124 7),(R Z4122 u127 127),(R u7 Z1124 7),(R u7 Z1124 7)⟩,(R u44 Z1810 44),Z2683⟩,⟨⟨(R u44 Z531 44),Z3896,(R u44 Z531 44),(R u44 Z531 44)⟩,(R (R Z1319 u89 89) u122 122),Z2019,(R Z2881 u64 64)⟩,⟨⟨Z768,Z3974,Z768,Z768⟩,(R Z1452 u61 61),(R Z2299 u61 61),Z3325⟩,⟨⟨Z937,(R Z4046 u126 126),Z937,Z937⟩,Z1627,Z2542,Z3566⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z10 1),Z3575,(R u1 Z10 1),(R u1 Z10 1)⟩,⟨Z950,Z4051,Z950,Z950⟩,Z1636,(R Z2565 u58 58)⟩,⟨⟨(R u71 Z303 71),Z3757,(R u71 Z303 71),(R u71 Z303 71)⟩,⟨(R u71 Z1139 71),(R Z4137 u109 109),(R u71 Z1139 71),(R u71 Z1139 71)⟩,(R Z1846 u108 108),Z2688⟩,⟨⟨(R u44 Z543 44),(R Z3903 u76 76),(R u44 Z543 44),(R u44 Z543 44)⟩,Z1336,Z2034,Z2887⟩,⟨⟨(R Z787 u76 76),(R Z3979 u76 76),(R Z787 u76 76),(R Z787 u76 76)⟩,Z1484,Z2330,Z3335⟩⟩,⟨⟨⟨(R u6 (R u1 Z36 1) 6),Z3612,(R u6 (R u1 Z36 1) 6),(R u6 (R u1 Z36 1) 6)⟩,⟨Z982,Z4070,Z982,Z982⟩,(R (R Z1687 u105 105) u113 113),(R Z2615 u59 59)⟩,⟨⟨(R u1 Z370 1),Z3789,(R u1 Z370 1),(R u1 Z370 1)⟩,⟨Z1176,(R Z4156 u126 126),Z1176,Z1176⟩,(R u6 Z1914 6),Z2764⟩,⟨⟨(R u6 Z642 6),(R Z3921 u109 109),(R u6 Z642 6),(R u6 Z642 6)⟩,Z1376,(R u57 Z2083 57),(R u57 Z2926 57)⟩,⟨⟨Z849,(R Z3997 u109 109),Z849,Z849⟩,Z1518,Z2366,Z3403⟩⟩,⟨⟨⟨Z161,Z3652,Z161,Z161⟩,⟨Z1057,(R (R Z4089 u93 93) u127 127),Z1057,Z1057⟩,Z1730,Z2650⟩,⟨⟨Z428,Z3839,Z428,Z428⟩,Z1212,(R u70 Z1950 70),(R Z2805 u126 126)⟩,⟨⟨(R u7 Z691 7),Z3939,(R u7 Z691 7),(R u7 Z691 7)⟩,Z1392,(R (R Z2169 u108 108) u122 122),(R (R (R Z3180 u58 58) u61 61) u64 64)⟩,⟨⟨Z884,(R Z4015 u76 76),Z884,Z884⟩,Z1546,(R u44 Z2436 44),Z3465⟩⟩,⟨⟨⟨(R u70 Z277 70),Z3708,(R u70 Z277 70),(R u70 Z277 70)⟩,⟨(R u70 Z1099 70),Z4109,(R u70 Z1099 70),(R u70 Z1099 70)⟩,Z1778,Z2666⟩,⟨⟨Z477,Z3877,Z477,Z477⟩,(R Z1291 u58 58),(R u71 Z1991 71),(R u117 Z2844 117)⟩,⟨⟨(R u71 Z730 71),Z3957,(R u71 Z730 71),(R u71 Z730 71)⟩,(R Z1422 u76 76),(R u44 Z2243 44),(R (R Z3311 u126 126) u127 127)⟩,⟨⟨Z916,Z4033,Z916,Z916⟩,(R Z1609 u64 64),(R Z2484 u108 108),Z3515⟩⟩⟩,⟨⟨⟨⟨(R (R u1 Z18 1) u5 5),Z3589,(R (R u1 Z18 1) u5 5),(R (R u1 Z18 1) u5 5)⟩,⟨Z956,Z4056,Z956,Z956⟩,Z1640,Z2580⟩,⟨⟨(R u71 Z313 71),Z3763,(R u71 Z313 71),(R u71 Z313 71)⟩,⟨(R u71 Z1148 71),Z4141,(R u71 Z1148 71),(R u71 Z1148 71)⟩,(R Z1851 u108 108),Z2692⟩,⟨⟨Z584,Z3907,Z584,Z584⟩,(R Z1345 u59 59),Z2048,Z2893⟩,⟨⟨(R u1 Z802 1),Z3983,(R u1 Z802 1),(R u1 Z802 1)⟩,Z1488,Z2335,Z3372⟩⟩,⟨⟨⟨(R u70 (R u65 Z62 65) 70),Z3616,(R u70 (R u65 Z62 65) 70),(R u70 (R u65 Z62 65) 70)⟩,⟨Z1000,(R Z4075 u126 126),Z1000,Z1000⟩,Z1699,Z2626⟩,⟨⟨(R u1 Z379 1),Z3823,(R u1 Z379 1),(R u1 Z379 1)⟩,⟨Z1186,(R Z4164 u127 127),Z1186,Z1186⟩,(R u6 Z1921 6),Z2768⟩,⟨⟨(R u6 Z650 6),Z3925,(R u6 Z650 6),(R u6 Z650 6)⟩,Z1380,(R u44 Z2121 44),Z3052⟩,⟨⟨Z860,Z4001,Z860,Z860⟩,(R (R Z1531 u93 93) u126 126),Z2382,Z3415⟩⟩,⟨⟨⟨(R u6 Z255 6),Z3663,(R u6 Z255 6),(R u6 Z255 6)⟩,⟨(R u6 Z1069 6),Z4094,(R u6 Z1069 6),(R u6 Z1069 6)⟩,Z1741,Z2654⟩,⟨⟨Z437,Z3859,Z437,Z437⟩,(R u57 Z1220 57),(R u7 Z1962 7),Z2813⟩,⟨⟨(R u7 Z700 7),(R Z3944 u76 76),(R u7 Z700 7),(R u7 Z700 7)⟩,Z1400,(R (R (R u107 (R Z2220 u105 105) 107) u108 108) u123 123),(R (R Z3184 u58 58) u64 64)⟩,⟨⟨Z894,(R Z4019 u76 76),Z894,Z894⟩,Z1552,(R u44 Z2448 44),Z3488⟩⟩,⟨⟨⟨(R u7 Z285 7),Z3729,(R u7 Z285 7),(R u7 Z285 7)⟩,⟨Z1105,(R Z4114 u109 109),Z1105,Z1105⟩,(R u107 Z1789 107),Z2676⟩,⟨⟨Z512,Z3881,Z512,Z512⟩,(R Z1295 u58 58),(R u71 Z1999 71),Z2860⟩,⟨⟨Z746,Z3963,Z746,Z746⟩,(R Z1427 u76 76),(R u44 (R Z2248 u43 43) 44),Z3317⟩,⟨⟨Z925,Z4037,Z925,Z925⟩,Z1614,(R u57 Z2490 57),Z3524⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),Z3598,(R u65 Z25 65),(R u65 Z25 65)⟩,⟨Z972,(R Z4061 u126 126),Z972,Z972⟩,(R u1 Z1653 1),(R (R Z2589 u113 113) u122 122)⟩,⟨⟨(R u7 (R u6 Z317 6) 7),Z3775,(R u7 (R u6 Z317 6) 7),(R u7 (R u6 Z317 6) 7)⟩,⟨(R u71 Z1155 71),(R Z4146 u127 127),(R u71 Z1155 71),(R u71 Z1155 71)⟩,Z1879,Z2697⟩,⟨⟨(R Z601 u5 5),(R Z3911 u93 93),(R Z601 u5 5),(R Z601 u5 5)⟩,Z1356,Z2059,Z2901⟩,⟨⟨(R u1 Z811 1),(R Z3987 u93 93),(R u1 Z811 1),(R u1 Z811 1)⟩,Z1493,Z2340,Z3378⟩⟩,⟨⟨⟨(R u7 (R u1 Z89 1) 7),Z3625,(R u7 (R u1 Z89 1) 7),(R u7 (R u1 Z89 1) 7)⟩,⟨Z1004,(R Z4079 u93 93),Z1004,Z1004⟩,Z1710,(R (R Z2641 u113 113) u123 123)⟩,⟨⟨(R u1 Z386 1),Z3827,(R u1 Z386 1),(R u1 Z386 1)⟩,Z1194,Z1926,(R Z2777 u53 53)⟩,⟨⟨(R u70 Z670 70),Z3931,(R u70 Z670 70),(R u70 Z670 70)⟩,Z1384,(R u44 Z2130 44),(R (R (R Z3099 u108 108) u122 122) u123 123)⟩,⟨⟨Z870,Z4007,Z870,Z870⟩,Z1537,Z2392,Z3425⟩⟩,⟨⟨⟨(R u6 Z260 6),Z3677,(R u6 Z260 6),(R u6 Z260 6)⟩,⟨(R u6 Z1076 6),Z4099,(R u6 Z1076 6),(R u6 Z1076 6)⟩,Z1747,Z2658⟩,⟨⟨Z447,Z3863,Z447,Z447⟩,(R u57 Z1229 57),(R u7 Z1971 7),Z2824⟩,⟨⟨(R u7 Z706 7),Z3948,(R u7 Z706 7),(R u7 Z706 7)⟩,Z1405,(R u44 Z2235 44),(R (R (R Z3234 u59 59) u61 61) u64 64)⟩,⟨⟨Z898,(R Z4024 u76 76),Z898,Z898⟩,Z1558,Z2465,Z3498⟩⟩,⟨⟨⟨(R u7 Z293 7),Z3737,(R u7 Z293 7),(R u7 Z293 7)⟩,⟨(R u7 Z1118 7),Z4119,(R u7 Z1118 7),(R u7 Z1118 7)⟩,(R u44 Z1801 44),Z2680⟩,⟨⟨(R Z521 u76 76),Z3885,(R Z521 u76 76),(R Z521 u76 76)⟩,Z1312,(R u71 Z2004 71),Z2871⟩,⟨⟨Z758,Z3971,Z758,Z758⟩,Z1440,Z2283,Z3321⟩,⟨⟨Z931,Z4042,Z931,Z931⟩,Z1622,(R u57 Z2503 57),Z3550⟩⟩⟩,⟨⟨⟨⟨(R u65 Z32 65),Z3608,(R u65 Z32 65),(R u65 Z32 65)⟩,⟨Z976,Z4065,Z976,Z976⟩,Z1661,Z2594⟩,⟨⟨(R u71 (R u70 Z343 70) 71),Z3783,(R u71 (R u70 Z343 70) 71),(R u71 (R u70 Z343 70) 71)⟩,⟨Z1168,(R Z4151 u126 126),Z1168,Z1168⟩,(R (R Z1900 u69 69) u109 109),(R u125 (R u117 Z2735 117) 125)⟩,⟨⟨Z633,Z3915,Z633,Z633⟩,(R (R Z1372 u89 89) u123 123),(R u57 Z2070 57),Z2908⟩,⟨⟨(R u65 Z830 65),Z3991,(R u65 Z830 65),(R u65 Z830 65)⟩,Z1499,Z2345,Z3385⟩⟩,⟨⟨⟨(R u71 (R u65 Z115 65) 71),Z3642,(R u71 (R u65 Z115 65) 71),(R u71 (R u65 Z115 65) 71)⟩,⟨(R u117 Z1034 117),(R Z4084 u93 93),(R u117 Z1034 117),(R u117 Z1034 117)⟩,Z1721,(R (R Z2646 u113 113) u123 123)⟩,⟨⟨Z421,Z3832,Z421,Z421⟩,Z1202,(R u70 Z1944 70),(R u117 Z2785 117)⟩,⟨⟨(R u70 Z677 70),(R Z3935 u126 126),(R u70 Z677 70),(R u70 Z677 70)⟩,Z1388,(R (R (R Z2164 u105 105) u108 108) u122 122),(R (R Z3103 u108 108) u123 123)⟩,⟨⟨Z876,(R Z4011 u126 126),Z876,Z876⟩,Z1541,(R u107 Z2413 107),Z3443⟩⟩,⟨⟨⟨(R u6 (R Z264 u5 5) 6),Z3690,(R u6 (R Z264 u5 5) 6),(R u6 (R Z264 u5 5) 6)⟩,⟨(R u70 Z1091 70),(R Z4104 u109 109),(R u70 Z1091 70),(R u70 Z1091 70)⟩,(R Z1768 u43 43),Z2662⟩,⟨⟨Z466,Z3873,Z466,Z466⟩,(R u57 Z1235 57),(R u7 Z1977 7),(R u117 Z2835 117)⟩,⟨⟨(R u71 Z721 71),Z3953,(R u71 Z721 71),(R u71 Z721 71)⟩,Z1412,(R u44 Z2239 44),Z3307⟩,⟨⟨Z905,(R Z4029 u76 76),Z905,Z905⟩,(R (R Z1583 u93 93) u127 127),Z2475,Z3508⟩⟩,⟨⟨⟨(R u7 Z297 7),Z3746,(R u7 Z297 7),(R u7 Z297 7)⟩,⟨(R u7 Z1126 7),(R Z4132 u109 109),(R u7 Z1126 7),(R u7 Z1126 7)⟩,Z1812,Z2684⟩,⟨⟨(R u44 Z534 44),Z3897,(R u44 Z534 44),(R u44 Z534 44)⟩,(R (R Z1320 u89 89) u122 122),Z2023,Z2882⟩,⟨⟨Z769,(R Z3975 u126 126),Z769,Z769⟩,(R Z1453 u61 61),(R Z2300 u61 61),Z3327⟩,⟨⟨Z939,(R Z4047 u127 127),Z939,Z939⟩,Z1628,Z2548,Z3568⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z15 1),Z3577,(R u1 Z15 1),(R u1 Z15 1)⟩,⟨Z951,Z4052,Z951,Z951⟩,Z1637,(R Z2566 u58 58)⟩,⟨⟨(R u71 Z308 71),Z3759,(R u71 Z308 71),(R u71 Z308 71)⟩,⟨(R u71 Z1142 71),(R (R Z4138 u109 109) u126 126),(R u71 Z1142 71),(R u71 Z1142 71)⟩,(R Z1847 u108 108),Z2689⟩,⟨⟨Z548,(R Z3904 u76 76),Z548,Z548⟩,Z1339,Z2039,Z2888⟩,⟨⟨Z792,(R Z3980 u76 76),Z792,Z792⟩,Z1485,Z2332,Z3339⟩⟩,⟨⟨⟨(R u6 (R u1 Z40 1) 6),Z3613,(R u6 (R u1 Z40 1) 6),(R u6 (R u1 Z40 1) 6)⟩,⟨Z996,Z4071,Z996,Z996⟩,Z1693,(R Z2616 u59 59)⟩,⟨⟨(R u1 Z373 1),Z3792,(R u1 Z373 1),(R u1 Z373 1)⟩,⟨Z1178,(R Z4157 u127 127),Z1178,Z1178⟩,(R u6 Z1915 6),Z2765⟩,⟨⟨(R u6 Z644 6),(R Z3922 u109 109),(R u6 Z644 6),(R u6 Z644 6)⟩,Z1377,(R Z2086 u43 43),(R u57 Z2927 57)⟩,⟨⟨Z854,(R Z3998 u109 109),Z854,Z854⟩,Z1519,Z2368,Z3408⟩⟩,⟨⟨⟨Z163,Z3654,Z163,Z163⟩,⟨(R u6 Z1063 6),Z4090,(R u6 Z1063 6),(R u6 Z1063 6)⟩,Z1731,Z2651⟩,⟨⟨Z431,Z3841,Z431,Z431⟩,Z1213,(R u70 Z1951 70),Z2806⟩,⟨⟨(R u7 Z694 7),Z3940,(R u7 Z694 7),(R u7 Z694 7)⟩,Z1393,(R u107 Z2214 107),(R (R (R Z3181 u58 58) u61 61) u64 64)⟩,⟨⟨Z886,(R Z4016 u76 76),Z886,Z886⟩,Z1547,Z2437,Z3470⟩⟩,⟨⟨⟨(R u70 Z278 70),Z3710,(R u70 Z278 70),(R u70 Z278 70)⟩,⟨(R u70 Z1100 70),Z4110,(R u70 Z1100 70),(R u70 Z1100 70)⟩,(R u107 Z1780 107),Z2667⟩,⟨⟨Z480,Z3878,Z480,Z480⟩,(R Z1292 u58 58),(R u71 Z1993 71),(R u117 Z2845 117)⟩,⟨⟨(R u71 Z732 71),Z3958,(R u71 Z732 71),(R u71 Z732 71)⟩,(R Z1424 u76 76),(R u44 (R Z2244 u43 43) 44),(R (R Z3312 u126 126) u127 127)⟩,⟨⟨Z919,(R Z4034 u93 93),Z919,Z919⟩,(R Z1610 u64 64),Z2485,Z3517⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),Z3591,(R u65 Z21 65),(R u65 Z21 65)⟩,⟨Z962,Z4057,Z962,Z962⟩,(R u1 Z1644 1),Z2583⟩,⟨⟨(R u71 (R Z314 u69 69) 71),Z3765,(R u71 (R Z314 u69 69) 71),(R u71 (R Z314 u69 69) 71)⟩,⟨(R u71 Z1150 71),Z4143,(R u71 Z1150 71),(R u71 Z1150 71)⟩,Z1857,Z2693⟩,⟨⟨Z590,Z3908,Z590,Z590⟩,(R Z1346 u59 59),Z2049,Z2894⟩,⟨⟨(R u1 Z804 1),Z3984,(R u1 Z804 1),(R u1 Z804 1)⟩,Z1490,Z2336,Z3373⟩⟩,⟨⟨⟨(R u70 (R u65 Z66 65) 70),Z3617,(R u70 (R u65 Z66 65) 70),(R u70 (R u65 Z66 65) 70)⟩,⟨Z1001,(R Z4076 u127 127),Z1001,Z1001⟩,Z1701,Z2627⟩,⟨⟨(R u1 Z382 1),Z3824,(R u1 Z382 1),(R u1 Z382 1)⟩,⟨Z1187,(R Z4165 u126 126),Z1187,Z1187⟩,(R u6 Z1923 6),Z2770⟩,⟨⟨(R u6 Z651 6),Z3926,(R u6 Z651 6),(R u6 Z651 6)⟩,Z1381,Z2124,(R u44 Z3072 44)⟩,⟨⟨Z863,Z4002,Z863,Z863⟩,(R (R Z1532 u93 93) u126 126),Z2385,Z3417⟩⟩,⟨⟨⟨(R u6 Z256 6),Z3665,(R u6 Z256 6),(R u6 Z256 6)⟩,⟨(R u6 Z1071 6),Z4095,(R u6 Z1071 6),(R u6 Z1071 6)⟩,Z1742,Z2655⟩,⟨⟨Z440,Z3860,Z440,Z440⟩,(R u57 Z1223 57),(R u7 Z1965 7),Z2814⟩,⟨⟨(R u7 Z701 7),Z3945,(R u7 Z701 7),(R u7 Z701 7)⟩,Z1401,(R (R (R u107 Z2221 107) u108 108) u123 123),Z3231⟩,⟨⟨Z895,(R Z4020 u76 76),Z895,Z895⟩,Z1553,(R Z2459 u64 64),Z3489⟩⟩,⟨⟨⟨(R u7 Z286 7),Z3730,(R u7 Z286 7),(R u7 Z286 7)⟩,⟨Z1110,Z4115,Z1110,Z1110⟩,Z1795,Z2677⟩,⟨⟨(R u107 Z513 107),Z3882,(R u107 Z513 107),(R u107 Z513 107)⟩,Z1306,(R u71 Z2000 71),Z2862⟩,⟨⟨Z749,Z3965,Z749,Z749⟩,Z1430,(R u44 Z2249 44),Z3318⟩,⟨⟨Z926,(R Z4039 u109 109),Z926,Z926⟩,Z1616,(R u57 Z2496 57),Z3545⟩⟩⟩,⟨⟨⟨⟨(R u65 Z26 65),Z3599,(R u65 Z26 65),(R u65 Z26 65)⟩,⟨Z973,(R Z4062 u127 127),Z973,Z973⟩,(R u1 Z1655 1),(R (R Z2591 u113 113) u122 122)⟩,⟨⟨(R u7 (R u6 Z318 6) 7),Z3776,(R u7 (R u6 Z318 6) 7),(R u7 (R u6 Z318 6) 7)⟩,⟨(R u71 Z1156 71),Z4147,(R u71 Z1156 71),(R u71 Z1156 71)⟩,(R u117 Z1881 117),Z2698⟩,⟨⟨(R Z602 u5 5),(R Z3912 u93 93),(R Z602 u5 5),(R Z602 u5 5)⟩,Z1365,Z2060,Z2902⟩,⟨⟨Z814,(R Z3988 u93 93),Z814,Z814⟩,Z1494,Z2341,Z3380⟩⟩,⟨⟨⟨(R u7 (R u1 Z99 1) 7),Z3629,(R u7 (R u1 Z99 1) 7),(R u7 (R u1 Z99 1) 7)⟩,⟨Z1009,(R (R Z4081 u93 93) u109 109),Z1009,Z1009⟩,Z1715,(R (R Z2642 u113 113) u123 123)⟩,⟨⟨Z391,Z3828,Z391,Z391⟩,Z1196,(R u70 Z1935 70),(R u117 Z2780 117)⟩,⟨⟨(R u70 Z673 70),Z3932,(R u70 Z673 70),(R u70 Z673 70)⟩,Z1385,(R u44 Z2132 44),(R (R Z3100 u122 122) u123 123)⟩,⟨⟨Z872,Z4008,Z872,Z872⟩,Z1538,Z2396,Z3434⟩⟩,⟨⟨⟨(R u6 Z261 6),Z3680,(R u6 Z261 6),(R u6 Z261 6)⟩,⟨(R u6 Z1077 6),(R Z4100 u126 126),(R u6 Z1077 6),(R u6 Z1077 6)⟩,Z1749,Z2659⟩,⟨⟨Z453,Z3864,Z453,Z453⟩,(R u57 Z1231 57),(R u7 Z1973 7),(R Z2829 u53 53)⟩,⟨⟨Z709,Z3949,Z709,Z709⟩,Z1406,(R u44 Z2236 44),(R (R Z3235 u61 61) u64 64)⟩,⟨⟨Z900,(R Z4025 u76 76),Z900,Z900⟩,Z1565,Z2469,Z3500⟩⟩,⟨⟨⟨(R u7 Z294 7),Z3739,(R u7 Z294 7),(R u7 Z294 7)⟩,⟨(R u7 Z1120 7),Z4120,(R u7 Z1120 7),(R u7 Z1120 7)⟩,(R u44 Z1804 44),Z2681⟩,⟨⟨Z528,Z3886,Z528,Z528⟩,(R (R Z1317 u89 89) u122 122),Z2011,Z2875⟩,⟨⟨Z760,Z3972,Z760,Z760⟩,(R Z1450 u61 61),Z2289,Z3322⟩,⟨⟨Z933,Z4044,Z933,Z933⟩,Z1625,(R Z2511 u53 53),Z3563⟩⟩⟩,⟨⟨⟨⟨(R u65 Z33 65),Z3609,(R u65 Z33 65),(R u65 Z33 65)⟩,⟨Z977,Z4066,Z977,Z977⟩,(R u65 Z1670 65),Z2595⟩,⟨⟨(R u71 (R u70 Z344 70) 71),Z3784,(R u71 (R u70 Z344 70) 71),(R u71 (R u70 Z344 70) 71)⟩,⟨Z1170,(R Z4152 u127 127),Z1170,Z1170⟩,Z1905,(R u117 Z2742 117)⟩,⟨⟨(R u6 Z635 6),Z3916,(R u6 Z635 6),(R u6 Z635 6)⟩,(R Z1373 u123 123),(R u57 Z2072 57),Z2909⟩,⟨⟨(R (R Z840 u89 89) u113 113),Z3992,(R (R Z840 u89 89) u113 113),(R (R Z840 u89 89) u113 113)⟩,Z1500,Z2346,Z3386⟩⟩,⟨⟨⟨(R u71 (R u65 Z125 65) 71),Z3644,(R u71 (R u65 Z125 65) 71),(R u71 (R u65 Z125 65) 71)⟩,⟨(R u117 Z1037 117),(R Z4086 u93 93),(R u117 Z1037 117),(R u117 Z1037 117)⟩,Z1722,Z2647⟩,⟨⟨Z424,Z3833,Z424,Z424⟩,Z1204,(R u70 Z1946 70),(R u117 Z2786 117)⟩,⟨⟨(R u70 Z679 70),(R Z3936 u126 126),(R u70 Z679 70),(R u70 Z679 70)⟩,Z1389,(R (R (R Z2166 u105 105) u108 108) u122 122),(R (R Z3104 u108 108) u122 122)⟩,⟨⟨Z878,(R Z4012 u126 126),Z878,Z878⟩,Z1543,(R u107 Z2415 107),Z3445⟩⟩,⟨⟨⟨(R u70 Z271 70),Z3696,(R u70 Z271 70),(R u70 Z271 70)⟩,⟨(R u70 Z1093 70),Z4105,(R u70 Z1093 70),(R u70 Z1093 70)⟩,(R u107 Z1774 107),Z2663⟩,⟨⟨(R Z468 u76 76),Z3874,(R Z468 u76 76),(R Z468 u76 76)⟩,Z1269,(R u7 Z1978 7),(R u117 Z2836 117)⟩,⟨⟨(R u71 Z726 71),Z3954,(R u71 Z726 71),(R u71 Z726 71)⟩,Z1414,(R u44 Z2240 44),Z3308⟩,⟨⟨Z907,(R (R Z4030 u76 76) u126 126),Z907,Z907⟩,(R (R Z1584 u93 93) u127 127),Z2476,Z3509⟩⟩,⟨⟨⟨(R u7 (R Z298 u5 5) 7),Z3749,(R u7 (R Z298 u5 5) 7),(R u7 (R Z298 u5 5) 7)⟩,⟨(R u7 Z1127 7),(R Z4133 u109 109),(R u7 Z1127 7),(R u7 Z1127 7)⟩,Z1822,Z2685⟩,⟨⟨(R u44 Z537 44),Z3900,(R u44 Z537 44),(R u44 Z537 44)⟩,(R Z1321 u122 122),Z2025,(R Z2883 u64 64)⟩,⟨⟨Z775,(R Z3976 u126 126),Z775,Z775⟩,(R Z1454 u61 61),(R Z2301 u61 61),Z3328⟩,⟨⟨Z942,Z4048,Z942,Z942⟩,Z1629,Z2554,Z3570⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p2470466 ok2470466)
